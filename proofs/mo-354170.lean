import OMAStatements.S_mo_354170
import Mathlib
noncomputable section
namespace MO354170
open MeasureTheory Set Filter Topology BigOperators OMA.S_mo_354170
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
open ENNReal (ofReal)
open Real (cos sin)
abbrev Av:=Real.pi
abbrev J:=ℝ
abbrev Z:=ℝ≥0∞
abbrev O:=Space
abbrev o{α:Type*}[MeasureSpace α](s:Set α):=volume.restrict s
abbrev A4{d:ℕ}(i:Fin d)(a:ℝ):=EuclideanSpace.single i a
abbrev A5{d:ℕ}(x:Fin d → ℝ):=WithLp.toLp 2 x
abbrev A6{d:ℕ}(x:Space d)(r:ℝ):=Metric.ball x r
abbrev A7{d:ℕ}(x:Space d)(r:ℝ):=Metric.closedBall x r
abbrev A8{d:ℕ}:=@approximationNumber d
abbrev A9{d:ℕ}:=@HasWeakGradient d
abbrev Aa{d:ℕ}:=@boundedOnSobolev d
abbrev Ab:=SobolevRep
abbrev Ac{α E:Type*}[MeasurableSpace α][TopologicalSpace E](f:α → E)(μ:Measure α):=AEStronglyMeasurable f μ
abbrev Ad{α:Type*}[Fintype α]:=@Finset.univ α _
abbrev Ar{α:Type*}[Fintype α][DecidableEq α](a:α):=Finset.univ.erase a
abbrev Au:=ContinuousLinearMap.id
abbrev Ae{α E:Type*}[MeasurableSpace α][NormedAddCommGroup E](f:α → E)(p:ℝ≥0∞)(μ:Measure α):=MemLp f p μ
abbrev Af{α E:Type*}[MeasurableSpace α][NormedAddCommGroup E](f:α → E)(μ:Measure α):=Integrable f μ
abbrev Ag{α E:Type*}[MeasurableSpace α][NormedAddCommGroup E](f:α → E)(s:Set α)(μ:Measure α):=IntegrableOn f s μ
abbrev Ah{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f:X → Y):=Continuous f
abbrev Ai{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f:X → Y)(s:Set X):=ContinuousOn f s
abbrev Aj{α:Type*}[MeasurableSpace α](s:Set α):=MeasurableSet s
abbrev Ak{E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F](f:E → F):=ContDiff ℝ ∞ f
abbrev Al{X α:Type*}[TopologicalSpace X][Zero α](f:X → α):=HasCompactSupport f
abbrev Am{X E:Type*}[MeasurableSpace X][TopologicalSpace X][NormedAddCommGroup E](f:X → E)(μ:Measure X):=LocallyIntegrable f μ
abbrev An{α:Type*}[PartialOrder α][OrderBot α](a b:α):=Disjoint a b
abbrev Ao{α:Type*}(r:α → α → Prop):=Pairwise r
abbrev Ap{α:Type*}[Preorder α]:=@Filter.atTop α _
abbrev Aq{α:Type*}:=@Filter.Eventually α
theorem Aw{d:ℕ}{x:Space d}{r:ℝ}:MeasurableSet (Metric.ball x r):=Metric.isOpen_ball.measurableSet
theorem Ax{d:ℕ}{x:Space d}{r:ℝ}:MeasurableSet (Metric.closedBall x r):=Metric.isClosed_closedBall.measurableSet
theorem Ay{X:Type*}[TopologicalSpace X]{c:ℝ}{f:X → ℝ}(hf:Continuous f):Continuous (fun x=>c*f x):=continuous_const.mul hf
theorem Az{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]{y:Y}:Continuous (fun _:X=>y):=continuous_const
alias B0:=ENNReal.ofReal_rpow_of_nonneg
alias B2:=eLpNorm_eq_lintegral_rpow_enorm
alias B4:=Eventually.of_forall
alias B5:=mul_le_mul_of_nonneg_left
alias B6:=Set.indicator_of_notMem
alias B7:=ENNReal.ofReal_le_ofReal
alias B8:=Measure.restrict_univ
alias B9:=ofReal_norm_eq_enorm
alias Ba:=Set.indicator_of_mem
alias Bb:=Real.norm_eq_abs
alias Bc:=Real.rpow_nonneg
alias Bd:=Real.norm_of_nonneg
alias Be:=ENNReal.toReal_ofReal
alias Bf:=ENNReal.rpow_le_rpow
alias Bg:=ENNReal.toReal_ofNat
alias Bh:=isCompact_closedBall
alias Bi:=mul_le_mul_of_nonneg_right
alias Bj:=Finset.mem_univ
alias Bl:=sq_nonneg
alias Bm:=ofReal_integral_eq_lintegral_ofReal
alias Bn:=dist_zero_right
alias Bo:=ENNReal.ofReal_ne_top
alias Bp:=ENNReal.ofReal_mul
alias Bq:=ENNReal.mul_rpow_of_nonneg
alias Br:=Finset.sum_congr
alias Bs:=norm_nonneg
alias Bt:=ENNReal.rpow_mul
alias Bu:=Real.rpow_natCast
alias Bv:=EuclideanSpace.single_apply
alias Bw:=smul_eq_mul
alias Bx:=Fin.insertNth_apply_succAbove
alias Bz:=tendsto_one_div_add_atTop_nhds_zero_nat
alias C4:=Metric.mem_ball
alias C5:=Finset.sum_le_sum
alias C6:=abs_nonneg
alias C7:=Real.rpow_mul
alias C8:=Measure.restrict_apply_univ
alias C9:=le_max_left
alias Ca:=mul_le_mul_right
alias Cb:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
alias Cc:=Measure.restrict_le_self
alias Cd:=Real.sqrt_nonneg
alias Ce:=Finset.aestronglyMeasurable_fun_sum
alias Cf:=integral_indicator
alias Cg:=WithLp.ofLp_smul
alias Ch:=ENNReal.rpow_one
alias Cj:=add_le_add
alias Ck:=HasCompactSupport.of_support_subset_isCompact
alias Cl:=Finset.sum_nonneg
alias Cm:=Fin.insertNth_apply_same
alias Cn:=lintegral_congr
alias Co:=EuclideanSpace.norm_sq_eq
alias Cp:=ENNReal.lintegral_mul_le_Lp_mul_Lq
alias Cq:=Real.rpow_two
alias Cr:=memLp_indicator_iff_restrict
alias Cs:=Real.sq_sqrt
alias Ct:=Pi.smul_apply
alias Cu:=measurable_pi_apply
alias Cv:=ENNReal.toReal_mono
alias Cw:=setIntegral_nonneg
alias Cx:=ENNReal.ofReal_add
alias Cy:=mul_assoc
alias Cz:=ENNReal.zero_rpow_of_pos
alias D0:=Measure.QuasiMeasurePreserving.ae
alias D1:=Finset.mul_sum
alias D2:=WithLp.ofLp_add
alias D3:=Real.rpow_pos_of_pos
alias D4:=eLpNorm_add_le
alias D5:=Pi.single_apply
alias D6:=lintegral_congr_ae
alias D7:=Finset.sum_eq_zero
alias D8:=Real.sqrt_eq_rpow
alias D9:=abs_of_nonneg
alias Da:=setIntegral_congr_fun
alias Db:=min_le_left
alias Dc:=integral_finset_sum
alias Dd:=ae_restrict_mem
alias De:=Nat.cast_nonneg
alias Df:=eLpNorm_mono_measure
alias Dg:=MeasurableSet.univ_pi
alias Dh:=ENNReal.toReal_nonneg
alias Di:=Fintype.card_fin
alias Dj:=PiLp.norm_apply_le
alias Dk:=ENNReal.rpow_lt_top_of_nonneg
alias Dl:=mul_zero
alias Dm:=Finset.card_univ
alias Dn:=Finset.prod_mul_distrib
alias Dp:=Measure.restrict_mono
alias Dq:=ENNReal.toReal_mul
alias Dr:=lintegral_indicator
alias Ds:=Measure.restrict_apply
alias Dt:=ContinuousLinearMap.smul_apply
alias Du:=Real.sqrt_le_sqrt
alias Dv:=lt_of_le_of_lt
alias Dw:=Finset.sum_ite_eq'
alias Dx:=ENNReal.ofReal_one
alias Dy:=ENNReal.ofReal_toReal
alias Dz:=Fin.exists_succAbove_eq
alias F0:=Metric.ball_subset_closedBall
alias F1:=ContinuousLinearMap.le_opNorm
alias F2:=EuclideanSpace.inner_eq_star_dotProduct
alias F3:=pow_nonneg
alias F4:=Finset.prod_congr
alias F5:=measurable_pi_lambda
alias F6:=Real.rpow_one
alias F7:=one_div_mul_cancel
alias F8:=setIntegral_indicator
alias F9:=mul_one
alias Fa:=mul_comm
alias Fb:=pow_le_pow_left₀
alias Fd:=measurableSet_Ico
alias Fe:=Finset.sum_eq_single
alias Ff:=Set.subset_biUnion_of_mem
alias Fg:=mul_le_mul_left
alias Fh:=ContinuousLinearMap.id_apply
alias Fi:=one_mul
alias Fk:=Finset.sum_const
alias Fl:=zero_le_one
alias Fm:=Real.le_sqrt_of_sq_le
alias Fo:=Real.rpow_le_rpow
alias Fp:=volume_preserving_piFinSuccAbove
alias Fq:=Set.Ico_subset_Icc_self
alias Fr:=ENNReal.top_rpow_of_pos
alias Fs:=Real.zero_rpow
alias Ft:=integrableOn_const
alias Fu:=ENNReal.mul_ne_top
alias Fv:=EuclideanSpace.norm_single
alias Fw:=abs_mul
alias Fx:=EuclideanSpace.norm_eq
alias Fy:=norm_integral_le_integral_norm
alias Fz:=ENNReal.toReal_rpow
alias G0:=mul_pow
alias G1:=norm_smul
alias G2:=setIntegral_congr_set
alias G3:=lintegral_mono
alias G4:=Real.sqrt_sq
alias G5:=Real.dist_eq
alias G6:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias G7:=mul_le_mul
alias G8:=abs_of_pos
alias G9:=ENNReal.mul_lt_top
alias Ga:=aestronglyMeasurable_indicator_iff
alias Gb:=Measure.measurePreserving_sub_left
alias Gc:=lpNorm_nonneg
alias Gd:=measure_mono
alias Ge:=Finset.sum_mul
alias Gf:=setLIntegral_congr_fun
alias Gg:=Finset.sum_add_distrib
alias Gh:=isOpen_lt
alias Gi:=innerSL_apply_apply
alias Gj:=integral_nonneg
alias Gk:=ae_restrict_of_forall_mem
alias Gl:=mul_le_of_le_one_left
alias Gm:=integrable_finset_sum
alias Gn:=setLIntegral_const
alias Go:=mul_one_div_cancel
alias Gp:=hasDerivAt_id
alias Gq:=max_eq_left
alias Gr:=hasFDerivAt_id
alias Gs:=setIntegral_mono_set
alias Gt:=Set.indicator_nonneg
alias Gu:=Finset.single_le_sum
alias Gv:=Fin.ext
alias Gw:=setIntegral_const
alias Gx:=Metric.measure_ball_pos
alias Gy:=inv_mul_cancel₀
alias Gz:=half_pos
alias H0:=ENNReal.ofReal_zero
alias H1:=nsmul_eq_mul
alias H2:=dist_eq_norm
alias H3:=Finset.measurable_prod
alias H4:=Real.rpow_add
alias H5:=ContinuousLinearMap.smulRight_apply
alias H6:=Finset.sum_apply
alias H7:=add_zero
alias H8:=enorm_zero
alias H9:=lt_or_gt_of_ne
alias Ha:=Set.uIcc_of_le
alias Hb:=fderiv_const_apply
alias Hc:=continuous_finset_sum
alias Hd:=tendsto_atTop_of_eventually_const
alias He:=eLpNorm_mono_ae
alias Hf:=Real.volume_Ico
alias Hg:=Finset.prod_const
alias Hh:=Fin.snoc_castSucc
alias Hi:=exists_nat_gt
alias Hj:=Measure.pi_pi
alias Hk:=setIntegral_mono_on
alias Hl:=add_sub_cancel_left
alias Hm:=Finset.prod_eq_zero
alias Hn:=lt_of_le_of_ne
alias Ho:=Real.rpow_zero
alias Hp:=memLp_finset_sum
alias Hq:=ContinuousLinearMap.ext
alias Hr:=ContinuousLinearMap.comp_apply
alias Hs:=ENNReal.rpow_ne_top_of_nonneg
alias Ht:=ContinuousLinearMap.sub_apply
alias Hu:=sq_abs
alias Hv:=Or.inr
alias Hw:=Or.inl
alias Hx:=add_nonneg
alias Hy:=tsum_fintype
alias Hz:=Pi.sub_apply
alias I0:=setLIntegral_mono'
alias I3:=lintegral_mono_set
alias I4:=eLpNorm_const_smul
alias I5:=Measure.volume_eq_prod
alias I6:=tendsto_of_tendsto_of_tendsto_of_le_of_le'
alias I7:=tendsto_lintegral_of_dominated_convergence
alias I8:=zero_mul
alias I9:=zero_add
alias Ia:=Finset.mul_prod_erase
alias Ib:=Finset.sum_filter
alias Ic:=eLpNorm_neg
alias Ie:=Finset.sum_div
alias Ig:=lintegral_const_mul'
alias Ih:=Nat.lt_floor_add_one
alias Ii:=Fintype.card_fun
alias Ij:=Finset.sum_le_sum_of_subset_of_nonneg
alias Il:=setLIntegral_le_lintegral
alias Im:=Finset.abs_sum_le_sum_abs
alias Io:=lintegral_const_mul
alias Ip:=le_trans
alias Iq:=Real.rpow_neg
alias Ir:=Metric.closedBall_subset_closedBall
alias It:=ContinuousLinearMap.opNorm_le_bound
alias Iu:=div_mul_cancel₀
alias Iv:=WithLp.ofLp_sub
alias Iw:=Set.mem_biUnion
alias Ix:=Real.pi_ne_zero
alias Iy:=div_mul_eq_mul_div
alias Iz:=Real.mul_self_sqrt
alias L0:=ENNReal.toReal_add
alias L3:=Bool.false_eq_true
alias L4:=div_le_iff₀
alias L5:=Finset.sum_sq_le_sq_sum_of_nonneg
alias L6:=Nat.cast_sub
alias L7:=Nat.cast_one
alias L8:=MemLp.of_bound
alias L9:=hasFDerivAt_const
alias La:=abs_real_inner_le_norm
alias Lb:=Fin.prod_univ_castSucc
alias Ld:=ENNReal.ofReal_natCast
alias Le:=integrable_const
alias Lg:=hasDerivAt_const
alias Lh:=eLpNorm_congr_ae
alias Li:=WithLp.ofLp_zero
alias Lj:=ENNReal.one_rpow
alias Lk:=div_pow
alias Ll:=isCompact_Icc
alias Ln:=Real.sqrt_mul
alias Lo:=Real.mul_rpow
alias Lq:=Ioo_ae_eq_Ioc
alias Lr:=sub_zero
alias Ls:=le_div_iff₀
alias Lt:=div_lt_iff₀
alias Lu:=Fin.zero_le
alias Lv:=Set.uIcc_subset_uIcc
alias Lw:=MeasurableSet.iInter
alias Lx:=ContinuousLinearMap.add_apply
alias Ly:=bot_le
alias Lz:=Real.continuousAt_rpow_const
alias M2:=Function.comp_apply
alias M3:=pow_pos
alias M4:=mem_setOf_eq
alias M5:=abs_sub_comm
alias M6:=Nat.floor_le
alias M7:=ContinuousLinearMap.coe_coe
alias M8:=enorm_mul
alias M9:=one_lt_div
alias Ma:=div_eq_inv_mul
alias Mb:=Real.sqrt_zero
alias Mc:=Measurable.ite
alias Md:=Finset.min'_le
alias Me:=LinearMap.id_apply
alias Mf:=ENNReal.toReal_pos
alias Mg:=real_inner_self_eq_norm_sq
alias Mh:=finrank_euclideanSpace_fin
alias Mi:=div_le_div_of_nonneg_right
alias Mj:=ENNReal.rpow_add_of_nonneg
alias Mk:=LinearMap.smulRight_apply
alias Ml:=Finset.mem_singleton_self
alias Mm:=ENNReal.Tendsto.const_mul
alias Mn:=le_refl
alias Mo:=exists_prop
alias Mp:=Subtype.ext
alias Mq:=measurableSet_Ioo
alias Mr:=Measurable.prodMk
alias Ms:=lintegral_image_eq_lintegral_abs_det_fderiv_mul
alias Mt:=Real.rpow_sub
alias Mu:=Finset.card_erase_of_mem
alias Mv:=sub_self
alias Mw:=map_smul
alias Mx:=congrArg
alias My:=lt_irrefl
alias Mz:=LinearMap.coe_mk
alias O0:=Fin.succAbove_ne
alias O1:=dif_pos
alias O2:=add_mul
alias O3:=abs_add_le
alias O4:=star_trivial
alias O5:=Nat.succ_pos
alias O6:=Nat.cast_add
alias O7:=mul_le_of_le_one_right
alias O8:=le_add_of_nonneg_right
alias O9:=Finset.sum_sub_distrib
alias Oa:=Finset.mem_insert_self
alias Ob:=ENNReal.div_pos
alias Oc:=tendsto_of_tendsto_of_tendsto_of_le_of_le
alias Od:=tendsto_integral_of_dominated_convergence
alias Oe:=continuous_const_smul
alias Og:=Submodule.subset_span
alias Oh:=norm_one
alias Oi:=ite_true
alias Oj:=add_comm
alias Ok:=abs_zero
alias Ol:=pow_ne_zero
alias Om:=min_eq_left
alias On:=memLp_const
alias Oo:=real_inner_smul_left
alias Op:=List.pairwise_append
alias Oq:=List.mem_cons_of_mem
alias Os:=LinearMap.smul_apply
alias Ot:=ENNReal.rpow_lt_rpow
alias Ou:=mul_sub
alias Ov:=mul_add
alias Ow:=lintegral_prod_symm
alias Ox:=lintegral_iUnion_le
alias Oy:=LinearMap.sub_apply
alias Oz:=Finset.nodup_toList
alias P0:=Finset.sum_filter_add_sum_filter_not
alias P1:=integral_prod
alias P2:=dist_triangle
alias P3:=Real.inv_rpow
alias P4:=Real.div_rpow
alias P5:=AddHom.coe_mk
alias P6:=tendstoInMeasure_of_tendsto_eLpNorm
alias P7:=abs_of_neg
alias P8:=setLIntegral_congr
alias P9:=nhdsWithin_le_nhds
alias Pa:=integral_mul_const
alias Pb:=Submodule.smul_mem
alias Pc:=Nat.one_le_two_pow
alias Pd:=Nat.floor_le_of_le
alias Pe:=List.pairwise_cons
alias Pf:=Finset.prod_nonneg
alias Pg:=ENNReal.toReal_one
alias Ph:=ENNReal.ofReal_pow
alias Pj:=Ne.symm
alias Pk:=norm_mul
alias Pl:=le_csInf
alias Pm:=congrFun
alias Pn:=Prod.ext
alias Po:=min_eq_right
alias Pp:=Set.mem_univ
alias Pq:=setIntegral_union
alias Pr:=measure_mono_null
alias Ps:=measurableSet_Ioc
alias Pt:=Submodule.sum_mem
alias Pu:=Set.iUnion_subset
alias Pv:=Real.rpow_lt_rpow
alias Pw:=Nat.lt_succ_of_le
alias Px:=Metric.mem_sphere
alias Py:=Measure.prod_prod
alias Pz:=Measure.map_apply
alias T0:=image_eq_zero_of_notMem_tsupport
alias T4:=Real.rpow_le_rpow_of_exponent_le
alias T5:=Measure.AbsolutelyContinuous.mk
alias T6:=Measurable.lintegral_prod_left'
alias T7:=ContinuousOn.intervalIntegrable
alias T8:=lintegral_iUnion
alias T9:=Set.mem_preimage
alias Ta:=RingHom.id_apply
alias Tb:=mul_nonpos_of_nonneg_of_nonpos
alias Tc:=eLpNorm_one_eq_lintegral_enorm
alias Td:=Finset.sum_mul_sq_le_sq_mul_sq
alias Te:=Finset.card_image_of_injective
alias Tf:=ENNReal.toReal_lt_of_lt_ofReal
alias Tg:=norm_add_le
alias Th:=gt_mem_nhds
alias Ti:=Real.sum_mul_le_sqrt_mul_sqrt
alias Tj:=inv_mul_lt_iff₀
alias Tk:=inv_le_one_iff₀
alias Tl:=integral_Icc_eq_integral_Ioc
alias Tm:=Metric.uniformContinuous_iff
alias Tn:=ENNReal.ofReal_sum_of_nonneg
alias Tp:=ENNReal.ofReal_lt_ofReal_iff
alias Tq:=one_pow
alias Tr:=mem_Ico
alias Ts:=map_sum
alias Tt:=abs_neg
alias Tu:=true_and
alias Tv:=one_smul
alias Tw:=div_lt_one
alias Tx:=abs_sub_le
alias Ty:=sub_sub_cancel
alias Tz:=sub_add_cancel
alias E0:=div_eq_mul_inv
alias E1:=Set.Subset.rfl
alias E2:=Finset.sum_bij
alias E3:=Continuous.mul
alias E4:=Real.hasDerivAt_rpow_const
alias E5:=Real.continuous_rpow_const
alias E6:=Finset.filter_mem_eq_inter
alias E7:=Filter.eventually_ge_atTop
alias E8:=integral_sub_left_eq_self
alias E9:=Measure.restrict_restrict
alias Ea:=ENNReal.ofReal_div_of_pos
alias Eb:=sq_pos_of_pos
alias Ec:=Nat.cast_zero
alias Ed:=Measure.pi_eq
alias Ee:=Fin.snoc_last
alias Ef:=Finset.mem_insert_of_mem
alias Eg:=ContinuousMap.smul_apply
alias Eh:=Sigma.ext
alias Ei:=le_of_forall_pos_le_add
alias Ej:=eLpNorm_indicator_const
alias Ek:=Set.Ioc_subset_Icc_self
alias El:=Finset.mem_image_of_mem
alias Em:=abs_le
alias En:=inv_div
alias Eo:=integral_neg
alias Ep:=eLpNorm_norm
alias Er:=Real.cos_sub
alias Es:=Real.cos_add
alias Et:=Prod.fst_sum
alias Eu:=Pi.mul_apply
alias Ev:=Ioi_mem_nhds
alias Ew:=mul_lt_mul_of_pos_left
alias Ex:=Finset.insert_nonempty
alias Ey:=ENNReal.toReal_natCast
alias Ez:=lintegral_finset_sum'
alias N0:=le_mul_of_one_le_left
alias N1:=Function.update_of_ne
alias N2:=Fintype.prod_sum_type
alias N3:=Finset.measurable_sum
alias N4:=ContinuousMap.coe_sum
alias N5:=le_total
alias N6:=lt_mem_nhds
alias N7:=lt_div_iff₀
alias N8:=le_abs_self
alias N9:=inv_ne_zero
alias Na:=smul_right_injective
alias Nb:=lintegral_liminf_le'
alias Nc:=Finset.sum_range_sub
alias Nd:=Finset.mem_singleton
alias Nf:=ENNReal.rpow_natCast
alias Ng:=ENNReal.ofReal_ofNat
alias Nh:=ENNReal.half_lt_self
alias Ni:=measure_iUnion_null
alias Nj:=lintegral_mul_const
alias Nk:=Set.indicator_apply
alias Nl:=Real.hasDerivAt_sin
alias Nm:=Metric.tendsto_nhds
alias Nn:=Finset.sum_coe_sort
alias Np:=Finset.induction_on
lemma Zm {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
 (f:α->E) (p:Z) (μ:Measure α):0≤lpNorm f p μ:=by
 unfold lpNorm;split_ifs
 · exact Dh
 · exact le_rfl
lemma Z0 {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
 {f:α->E} {p:Z} {μ:Measure α} (hf:Ac f μ) :
 lpNorm f p μ=(eLpNorm f p μ).toReal:=by
 simp[lpNorm,hf]
lemma Qm {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
 {f g:α->E} {p:Z} {μ:Measure α} (h:f =ᵐ[μ] g) :
 lpNorm f p μ=lpNorm g p μ:=by
 unfold lpNorm;have h1:Ac f μ ↔ Ac g μ:=⟨fun hf=>hf.congr h,fun hg=>hg.congr h.symm⟩;by_cases hf:Ac f μ
 · rw[if_pos hf,if_pos (h1.1 hf),Lh h]
 · rw[if_neg hf,if_neg (mt h1.2 hf)]
lemma Qx {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
 (p:Z) (μ:Measure α):lpNorm (fun _:α=>(0:E)) p μ=0:=by
 simp[lpNorm]
lemma Xv {α:Type*} [MeasurableSpace α]
 {f g:α->J} {p:Z} {μ:Measure α}
 (hf:Ac f μ) (hg:Ae g p μ)
 (a:∀ᵐ x ∂μ,‖f x‖≤‖g x‖) :
 lpNorm f p μ≤lpNorm g p μ:=by
 rw[Z0 hf,Z0 hg.aestronglyMeasurable];exact Cv hg.eLpNorm_lt_top.ne (He a)
lemma W6 {d:ℕ} (Ω:Set (O d)) (u:Ab d):0≤ sobolevNorm Ω u:=Cd _
lemma Zu {d:ℕ} {φ:O d->J}
 (a:Al φ) (v:O d) :
 Al (fun x=>fderiv J φ x v):=by
 refine Ck a.isCompact ?_
 intro x hx;by_contra b;have e:φ =ᶠ[𝓝 x] 0:=by
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds b] with y hy
  exact T0 hy
 have c:fderiv J φ x=0:=by
  rw[e.fderiv_eq];exact Hb (0:J)
 exact hx (by simp[c])
lemma HasWeakGradient.zero {d:ℕ} (Ω:Set (O d)):A9 Ω 0:=by
 refine⟨MemLp.zero,MemLp.zero,fun φ _ _ _ i=>?_⟩
 simp
lemma HasWeakGradient.add {d:ℕ} {Ω:Set (O d)} {u v:Ab d}
 (hu:A9 Ω u) (hv:A9 Ω v) :
 A9 Ω (u+v):=by
 refine⟨hu.1.add hv.1,hu.2.1.add hv.2.1,fun φ hφ b j i=>?_⟩
 have c:Ae φ 2 (o Ω):=(hφ.continuous.memLp_of_hasCompactSupport b).restrict Ω;have f:Al (fun x=>fderiv J φ x (A4 i 1)):=Zu b (A4 i 1);have g:Ah (fun x=>fderiv J φ x (A4 i 1)):=((hφ.continuous_fderiv (by simp)).clm_apply Az)
 have a:Ae (fun x=>fderiv J φ x (A4 i 1)) 2 (o Ω):=(g.memLp_of_hasCompactSupport f).restrict Ω;have q:Af (fun x=>u.1 x*fderiv J φ x (A4 i 1)) (o Ω):=hu.1.integrable_mul a;have p:Af (fun x=>v.1 x*fderiv J φ x (A4 i 1)) (o Ω):=hv.1.integrable_mul a;have n:Af (fun x=>u.2 x i*φ x) (o Ω):=by
  have e:Ae (fun x=>u.2 x i) 2 (o Ω):=hu.2.1.mono (((EuclideanSpace.proj (𝕜:=J) i).continuous.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable)) (B4 fun x=>Dj (u.2 x) i);exact e.integrable_mul c
 have m:Af (fun x=>v.2 x i*φ x) (o Ω):=by
  have e:Ae (fun x=>v.2 x i) 2 (o Ω):=hv.2.1.mono (((EuclideanSpace.proj (𝕜:=J) i).continuous.comp_aestronglyMeasurable hv.2.1.aestronglyMeasurable)) (B4 fun x=>Dj (v.2 x) i);exact e.integrable_mul c
 have l:(fun x=>(u+v).1 x*fderiv J φ x (A4 i 1))=fun x=>u.1 x*fderiv J φ x (A4 i 1)+v.1 x*fderiv J φ x (A4 i 1):=by ext x;simp[O2]
 have k:(fun x=>(u+v).2 x i*φ x)=fun x=>u.2 x i*φ x+v.2 x i*φ x:=by ext x;simp[O2]
 rw[l,k,integral_add q p,integral_add n m,hu.2.2 φ hφ b j i,hv.2.2 φ hφ b j i];ring
lemma HasWeakGradient.smul {d:ℕ} {Ω:Set (O d)} (c:J) {u:Ab d}
 (hu:A9 Ω u):A9 Ω (c•u):=by
 refine⟨hu.1.const_smul c,hu.2.1.const_smul c,fun φ hφ a b i=>?_⟩
 have hl:(fun x=>(c•u).1 x*fderiv J φ x (A4 i 1))=fun x=>c*(u.1 x*fderiv J φ x (A4 i 1)):=by ext x;simp[Bw,Cy]
 have hr:(fun x=>(c•u).2 x i*φ x)=fun x=>c*(u.2 x i*φ x):=by ext x;simp[Bw,Cy]
 rw[hl,hr,integral_const_mul,integral_const_mul,hu.2.2 φ hφ a b i];ring
def Zv {d:ℕ} (Ω:Set (O d)):Submodule J (Ab d) where
 carrier:={u | A9 Ω u}
 add_mem':=HasWeakGradient.add
 zero_mem':=HasWeakGradient.zero Ω
 smul_mem':=fun c _ hu=>HasWeakGradient.smul c hu
lemma Xj {d:ℕ} {Ω:Set (O d)} {u:Ab d}:u∈Zv Ω ↔ A9 Ω u:=Iff.rfl
lemma Yt {d:ℕ} (Ω:Set (O d))
 (f:Zv Ω →ₗ[J] J) {C:J} (hC:0≤C)
 (hf:∀u:Zv Ω,|f u|≤C*sobolevNorm Ω u.1) :
 ∃L:Ab d →ₗ[J] J,Aa Ω L/\∀(u:Ab d) (hu:A9 Ω u),L u=f ⟨u,hu⟩:=by
 obtain⟨L,hL⟩:=f.exists_extend;refine⟨L,⟨C,hC,fun u hu=>?_⟩,fun u hu=>?_⟩
 · have a:L u=f ⟨u,hu⟩:=congr_arg (fun g=>g ⟨u,hu⟩) hL
   rw[a];exact hf ⟨u,hu⟩
 · exact congr_arg (fun g=>g ⟨u,hu⟩) hL
def Yk {d:ℕ} (Ω:Set (O d)) (V:O d->J) (k:ℕ):Set J :=
 {a:J | 0≤a/\∃(r:ℕ),r<k /\
  ∃(v:Fin r->O d->J) (L:Fin r->Ab d →ₗ[J] J),(∀i,Ae (v i) 2 (volume.restrict Ω)/\Aa Ω (L i))/\∀u,A9 Ω u->lpNorm (fun x=>multiply V u x-∑i,L i u*v i x)
   2 (volume.restrict Ω)≤a*sobolevNorm Ω u}
lemma Zk {d:ℕ} (Ω:Set (O d)) (V:O d->J) (k:ℕ):A8 Ω V k=sInf (Yk Ω V k):=rfl
lemma Zr {d:ℕ} {Ω:Set (O d)} {V:O d->J}
 {k:ℕ} (hk:0<k) {C:J} (hC:0≤C)
 (a:∀u,A9 Ω u->lpNorm (multiply V u) 2 (volume.restrict Ω)≤C*sobolevNorm Ω u) :
 (Yk Ω V k).Nonempty :=
 ⟨C,hC,0,hk,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun u hu=>by simpa using a u hu⟩
lemma Zp {d:ℕ} (Ω:Set (O d)) (V:O d->J) (k:ℕ):0≤A8 Ω V k:=by
 rw[Zk];exact Real.sInf_nonneg fun a ha=>ha.1
lemma Zl {d:ℕ} {Ω:Set (O d)} {V:O d->J}
 {k r:ℕ} (hr:r<k) {a:J} (ha:0≤a)
 (v:Fin r->O d->J) (L:Fin r->Ab d →ₗ[J] J)
 (c:∀i,Ae (v i) 2 (volume.restrict Ω)/\Aa Ω (L i))
 (b:∀u,A9 Ω u->lpNorm (fun x=>multiply V u x-∑i,L i u*v i x) 2 (volume.restrict Ω)≤a*sobolevNorm Ω u) :
 A8 Ω V k≤a:=by
 rw[Zk];exact csInf_le ⟨0,fun _ h=>h.1⟩ ⟨ha,r,hr,v,L,c,b⟩
lemma Y3 {d:ℕ} {Ω:Set (O d)} {V:O d->J}
 {k:ℕ} (hk:0<k) {C:J} (hC:0≤C)
 (a:∀u,A9 Ω u->lpNorm (multiply V u) 2 (volume.restrict Ω)≤C*sobolevNorm Ω u) :
 A8 Ω V k≤C:=by
 refine Zl hk hC Fin.elim0 Fin.elim0 (fun i=>Fin.elim0 i) ?_
 intro u hu;simpa using a u hu
lemma Wo {r:ℕ} (L:(Fin (r+1)->J) →ₗ[J] (Fin r->J)):∃c:Fin (r+1)->J,c≠0/\L c=0:=by
 by_contra h
 push_neg at h;have a:Function.Injective L:=by
  rw[injective_iff_map_eq_zero];intro c hc;by_contra b;exact h c b hc
 have d:=LinearMap.finrank_le_finrank_of_injective a;simp[Module.finrank_pi] at d
lemma Xc {d:ℕ} {Ω:Set (O d)} {V:O d->J}
 {k:ℕ} {lam:J} (b:(Yk Ω V k).Nonempty)
 (u:Fin k->Ab d) (hu:∀j,A9 Ω (u j))
 (y:∀c:Fin k->J,c≠0->0 < sobolevNorm Ω (∑j,c j•u j))
 (g:∀c:Fin k->J,lam*sobolevNorm Ω (∑j,c j•u j)≤lpNorm (multiply V (∑j,c j•u j)) 2 (volume.restrict Ω)) :
 lam≤A8 Ω V k:=by
 rw[Zk];refine Pl b ?_;rintro a ⟨_,r,hr,v,L,_,m⟩;let f:(Fin (r+1)->J) →ₗ[J] (Fin r->J) :=
  { toFun:=fun c i=>L i (∑j:Fin (r+1),c j•u ⟨j.1,lt_of_lt_of_le j.2 hr⟩)
    map_add':=fun c₁ c₂=>by ext i;simp only[Pi.add_apply,add_smul,Gg,map_add]
    map_smul':=fun s c=>by
     ext i;simp only[Ct,Bw,Ta,mul_smul,<-Finset.smul_sum,Mw] }
 obtain⟨c0,l,h2⟩:=Wo f;let c:Fin k->J:=fun j=>if h:j.1<r+1 then c0 ⟨j.1,h⟩ else 0
 have t:c≠0:=by
  intro h0;apply l;ext j;have hj:=congr_fun h0 ⟨j.1,lt_of_lt_of_le j.2 hr⟩;dsimp only[c,Pi.zero_apply] at hj;rwa [O1 j.2] at hj
 let w:Ab d:=∑j:Fin k,c j•u j
 have p:w=∑j:Fin (r+1),c0 j•u ⟨j.1,lt_of_lt_of_le j.2 hr⟩:=by
  dsimp only[w];rw[<- P0 Ad (fun j:Fin k=>j.1<r+1)];have n:∑j∈Finset.univ.filter (fun j:Fin k=>¬ j.1<r+1),c j•u j=0:=by
   refine D7 fun j hj=>?_
   have z:¬ j.1<r+1:=(Finset.mem_filter.1 hj).2;dsimp only[c];rw[dif_neg z,zero_smul]
  rw[n,H7];refine E2 (fun (j:Fin k) hj=>(⟨j.1,(Finset.mem_filter.1 hj).2⟩:Fin (r+1)))
   (fun _ _=>Bj _)
   (fun j₁ _ j₂ _ heq=>Gv (congr_arg (Fin.val:Fin (r+1)->ℕ) heq))
   (fun j _=>⟨⟨j.1,lt_of_lt_of_le j.2 hr⟩,Finset.mem_filter.2 ⟨Bj _,j.2⟩,rfl⟩)
   (fun j hj=>by
    have h3:j.1<r+1:=(Finset.mem_filter.1 hj).2;dsimp only[c];rw[O1 h3])
 have e:A9 Ω w:=by
  have h1:w∈Zv Ω:=(Zv Ω).sum_mem fun j _=>(Zv Ω).smul_mem (c j) (Xj.2 (hu j));exact Xj.1 h1
 have h4:∀i:Fin r,L i w=0:=by
  intro i;rw[p];exact congr_fun h2 i
 have hb:=m w e;have q:(fun x=>multiply V w x-∑i:Fin r,L i w*v i x)=multiply V w:=by ext x;simp[h4]
 rw[q] at hb;exact le_of_mul_le_mul_right ((g c).trans hb) (y c t)
lemma Wf {d:ℕ} {Ω:Set (O d)} {V W:O d->J}
 (g:Ac V (volume.restrict Ω))
 (f:Ac W (volume.restrict Ω))
 (y:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (w:∀ᵐ x ∂(volume.restrict Ω),V x≤W x)
 (n:∀u,A9 Ω u->Ae (multiply W u) 2 (volume.restrict Ω))
 {k:ℕ} (h1:(Yk Ω W k).Nonempty) :
 A8 Ω V k≤A8 Ω W k:=by
 rw[Zk,Zk];refine Pl h1 ?_;rintro a ⟨ha,r,hr,v,L,hvL,hb⟩;let V':O d->J:=g.mk V
 let W':O d->J:=f.mk W
 let θ:O d->J:=fun x=>if 0<W' x then √ (V' x)/√ (W' x) else 0
 have b:Measurable θ:=by
  refine Mc (measurableSet_lt measurable_const f.measurable_mk) ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp g.measurable_mk).div
   (Real.continuous_sqrt.measurable.comp f.measurable_mk)
 have c:∀ᵐ x ∂(o Ω),|θ x|≤1:=by
  filter_upwards [g.ae_eq_mk,f.ae_eq_mk,y,w] with x s q h0 hle
  simp only[θ,V',W',<-s,<-q];split_ifs with e
  · rw[abs_div,D9 (Cd _),G8 (Real.sqrt_pos.2 e)]
    exact (div_le_one (Real.sqrt_pos.2 e)).2 (Du hle)
  · norm_num
 have m:∀ᵐ x ∂(o Ω),θ x*√ (W x)=√ (V x):=by
  filter_upwards [g.ae_eq_mk,f.ae_eq_mk,y,w] with x s q h0 hle
  simp only[θ,V',W',<-s,<-q];split_ifs with e
  · exact Iu _ (Real.sqrt_pos.2 e).ne'
  · have h3:W x≤0:=not_lt.1 e
    have t:V x=0:=le_antisymm (hle.trans h3) h0;simp[t]
 refine csInf_le ⟨0,fun _ h=>h.1⟩ ⟨ha,r,hr,fun i x=>θ x*v i x,L,fun i=>?_,fun u hu=>?_⟩
 · refine⟨?_,(hvL i).2⟩
   refine (hvL i).1.mono (b.aestronglyMeasurable.mul (hvL i).1.aestronglyMeasurable) ?_
   filter_upwards [c] with x hx
   rw[Bb,Bb,Fw];exact Gl (C6 _) hx
 · have l:Ae (fun x=>multiply W u x-∑i,L i u*v i x) 2 (o Ω):=(n u hu).sub (Hp _ fun i _=>(hvL i).1.const_mul (L i u))
   have j:Ac (fun x=>multiply V u x-∑i,L i u*(θ x*v i x))
    (o Ω):=by
    have p:Ac (multiply V u) (o Ω):=(Real.continuous_sqrt.comp_aestronglyMeasurable g).mul hu.1.aestronglyMeasurable;refine p.sub (Ce _ fun i _=>?_);exact aestronglyMeasurable_const.mul (b.aestronglyMeasurable.mul (hvL i).1.aestronglyMeasurable)
   have z:∀ᵐ x ∂(o Ω),‖multiply V u x-∑i,L i u*(θ x*v i x)‖≤‖multiply W u x-∑i,L i u*v i x‖:=by
    filter_upwards [c,m] with x hx_abs hx_mul
    have h2:multiply V u x-∑i,L i u*(θ x*v i x)=θ x*(multiply W u x-∑i,L i u*v i x):=by
     unfold multiply;rw[<- hx_mul,Ou,Cy,D1];congr 1;refine Br rfl fun i _=>by ring
    rw[h2,Bb,Bb,Fw];exact Gl (C6 _) hx_abs
   exact (Xv j l z).trans (hb u hu)
lemma Ww {a b:J} (ha:0≤a) (hb:0≤b) :
 |√ a-√ b|≤√ |a-b|:=by
 have hsq : |√ a-√ b|^2≤(√ |a-b|)^2:=by
  rw[Hu,Cs (C6 _)];have h1:(√ a-√ b)^2=a+b-2*√ a*√ b:=by rw[sub_sq,Cs ha,Cs hb];ring
  rw[h1];by_cases h:b≤a
  · rw[D9 (sub_nonneg.2 h)]
    have c:√ b≤√ a:=Du h;have d:b≤√ a*√ b:=by
     calc
      b=√ b*√ b:=(Iz hb).symm
      _ ≤ √ a*√ b:=Bi c (Cd _)
    linarith
  · push_neg at h
    rw[P7 (sub_neg.2 h)];have c:√ a≤√ b:=Du h.le;have d:a≤√ a*√ b:=by
     calc
      a=√ a*√ a:=(Iz ha).symm
      _ ≤ √ a*√ b:=B5 c (Cd _)
    linarith
 nlinarith [C6 (√ a-√ b),Cd |a-b|]
lemma Ya {d:ℕ} {Ω:Set (O d)} {V W:O d->J}
 (c:Ac V (volume.restrict Ω))
 (b:Ac W (volume.restrict Ω))
 (ha:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (h9:∀ᵐ x ∂(volume.restrict Ω),0≤W x)
 (h3:∀u,A9 Ω u->Ae (multiply W u) 2 (volume.restrict Ω))
 (h4:∀u,A9 Ω u->Ae (multiply (fun x=>|V x-W x|) u) 2 (volume.restrict Ω))
 {k₁ k₂:ℕ} (h0:(Yk Ω W (k₁+1)).Nonempty)
 (z:(Yk Ω (fun x=>|V x-W x|) (k₂+1)).Nonempty) :
 A8 Ω V (k₁+k₂+1)≤A8 Ω W (k₁+1)+A8 Ω (fun x=>|V x-W x|) (k₂+1):=by
 have w:∀a₁∈Yk Ω W (k₁+1),∀a₂∈Yk Ω (fun x=>|V x-W x|) (k₂+1),A8 Ω V (k₁+k₂+1)≤a₁+a₂:=by
  rintro a₁ ⟨ha₁,r₁,hr₁,v₁,L₁,hvL₁,hb₁⟩ a₂ ⟨ha₂,r₂,hr₂,v₂,L₂,hvL₂,hb₂⟩
  let V':O d->J:=c.mk V
  let W':O d->J:=b.mk W
  let θ:O d->J:=fun x=>if V' x=W' x then 0 else (√ (V' x)-√ (W' x))/√ |V' x-W' x|
  have f:Measurable θ:=by
   refine Mc (measurableSet_eq_fun c.measurable_mk b.measurable_mk)
    measurable_const ?_
   exact ((Real.continuous_sqrt.measurable.comp c.measurable_mk).sub (Real.continuous_sqrt.measurable.comp b.measurable_mk)).div
    (Real.continuous_sqrt.measurable.comp (c.measurable_mk.sub b.measurable_mk).abs)
  have m:∀ᵐ x ∂(o Ω),|θ x|≤1:=by
   filter_upwards [c.ae_eq_mk,b.ae_eq_mk,ha,h9] with x h6 h5 hc hb
   simp only[θ,V',W',<-h6,<-h5];split_ifs with q
   · norm_num
   · have p:0<√ |V x-W x|:=Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 q))
     rw[abs_div,G8 p,div_le_one p];exact Ww hc hb
  have r:∀ᵐ x ∂(o Ω),θ x*√ |V x-W x|=√ (V x)-√ (W x):=by
   filter_upwards [c.ae_eq_mk,b.ae_eq_mk] with x h6 h5
   simp only[θ,V',W',<-h6,<-h5];split_ifs with q
   · simp[q]
   · have p:0<√ |V x-W x|:=Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 q))
     exact Iu _ p.ne'
  let v:Fin (r₁+r₂)->O d->J:=Fin.append v₁ (fun j x=>θ x*v₂ j x)
  let L:Fin (r₁+r₂)->Ab d →ₗ[J] J:=Fin.append L₁ L₂
  have hr:r₁+r₂<k₁+k₂+1:=by omega
  refine Zl hr (Hx ha₁ ha₂) v L ?_ ?_
  · intro i
    refine Fin.addCases (fun i₁=>?_) (fun i₂=>?_) i
    · simpa [v,L] using hvL₁ i₁
    · refine⟨?_,by simpa [L] using (hvL₂ i₂).2⟩
      have h8:Ae (fun x=>θ x*v₂ i₂ x) 2 (o Ω):=by
       refine (hvL₂ i₂).1.mono (f.aestronglyMeasurable.mul (hvL₂ i₂).1.aestronglyMeasurable) ?_
       filter_upwards [m] with x hx
       rw[Bb,Bb,Fw];exact Gl (C6 _) hx
      simpa [v] using h8
  · intro u hu
    let l:O d->J:=fun x=>multiply W u x-∑i:Fin r₁,L₁ i u*v₁ i x
    let a:O d->J:=fun x=>(√ (V x)-√ (W x))*u.1 x-∑j:Fin r₂,L₂ j u*(θ x*v₂ j x)
    let e:O d->J:=fun x=>multiply (fun y=>|V y-W y|) u x-∑j:Fin r₂,L₂ j u*v₂ j x
    have t:Ae l 2 (o Ω):=(h3 u hu).sub (Hp _ fun i _=>(hvL₁ i).1.const_mul (L₁ i u));have g:Ae e 2 (o Ω):=(h4 u hu).sub (Hp _ fun j _=>(hvL₂ j).1.const_mul (L₂ j u));have k:Ac a (o Ω):=by
     have h1:Ac (fun x=>(√ (V x)-√ (W x))*u.1 x)
      (o Ω) :=
      ((Real.continuous_sqrt.comp_aestronglyMeasurable c).sub (Real.continuous_sqrt.comp_aestronglyMeasurable b)).mul hu.1.aestronglyMeasurable
     exact h1.sub (Ce _ fun j _=>aestronglyMeasurable_const.mul (f.aestronglyMeasurable.mul (hvL₂ j).1.aestronglyMeasurable))
    have n:∀ᵐ x ∂(o Ω),‖a x‖≤‖e x‖:=by
     filter_upwards [m,r] with x hx_abs hx_mul
     have q:a x=θ x*e x:=by
      dsimp only[a,e,multiply];rw[<- hx_mul,Ou,Cy,D1];congr 1;refine Br rfl fun j _=>by ring
     rw[q,Bb,Bb,Fw];exact Gl (C6 _) hx_abs
    have h7:Ae a 2 (o Ω):=g.mono k n;have s:(fun x=>multiply V u x-∑i:Fin (r₁+r₂),L i u*v i x)=l+a:=by
     ext x
     simp only[Pi.add_apply,l,a,v,L,multiply];rw[Fin.sum_univ_add];simp only[Fin.append_left,Fin.append_right];ring
    rw[s]
    calc
     lpNorm (l+a) 2 (o Ω)≤lpNorm l 2 (o Ω)+lpNorm a 2 (o Ω):=lpNorm_add_le t one_le_two
     _ ≤ lpNorm l 2 (o Ω)+lpNorm e 2 (o Ω):=Cj le_rfl (Xv k g n)
     _ ≤ a₁*sobolevNorm Ω u+a₂*sobolevNorm Ω u:=Cj (hb₁ u hu) (hb₂ u hu)
     _ = (a₁+a₂)*sobolevNorm Ω u:=by ring
 have h1:∀a₂∈Yk Ω (fun x=>|V x-W x|) (k₂+1),A8 Ω V (k₁+k₂+1)-a₂≤A8 Ω W (k₁+1):=by
  intro a₂ ha₂;rw[Zk Ω W (k₁+1)];refine Pl h0 fun a₁ ha₁=>?_;linarith [w a₁ ha₁ a₂ ha₂]
 have h2:A8 Ω V (k₁+k₂+1)-A8 Ω W (k₁+1)≤A8 Ω (fun x=>|V x-W x|) (k₂+1):=by
  rw[Zk Ω (fun x=>|V x-W x|) (k₂+1)];refine Pl z fun a₂ ha₂=>?_;linarith [h1 a₂ ha₂]
 linarith
lemma Yj {ι:Type*} (s:Finset ι) (g:ι->Z) {r:J} (hr:0≤r):(∏i∈s,g i)^r=∏i∈s,(g i)^r:=by
 classical
 induction s using Np with
 | empty=>simp[Lj]
 | @insert a s ha ih =>
  rw[Finset.prod_insert ha,Finset.prod_insert ha,Bq _ _ hr,ih]
lemma Xe {α:Type*} [MeasurableSpace α] (μ:Measure α):∀(k:ℕ),1≤k->∀(f:Fin k->α->Z),(∀i,Measurable (f i))->∫⁻ x,(∏i:Fin k,f i x)^((1:J)/(k:J)) ∂μ≤∏i:Fin k,(∫⁻ x,f i x ∂μ)^((1:J)/(k:J))
 | 0,hk,_,_=>absurd hk (by omega)
 | 1,_,f,_=>by simp[Fin.prod_univ_one]
 | k+2,_,f,hf=>by
  let p:J:=((k+2:ℕ):J)
  let q:J:=((k+2:ℕ):J)/((k+1:ℕ):J)
  have c:(0:J)<p:=by dsimp only[p];positivity
  have a:(0:J)≤1/q:=by dsimp only[q];positivity
  have g:p.HolderConjugate q:=by
   rw[Real.holderConjugate_iff];refine⟨by dsimp only[p];push_cast;linarith,?_⟩
   dsimp only[p,q];push_cast;field_simp;ring
  have b:(fun x=>(∏i:Fin (k+2),f i x)^((1:J)/p))=fun x=>(f (Fin.last (k+1)) x)^((1:J)/p)*(∏i:Fin (k+1),f i.castSucc x)^((1:J)/p):=by
   ext x
   rw[Lb,Fa,Bq _ _ (by positivity)]
  change ∫⁻ x,(∏i:Fin (k+2),f i x)^((1:J)/p) ∂μ≤∏i:Fin (k+2),(∫⁻ x,f i x ∂μ)^((1:J)/p);rw[b];have h1:∫⁻ x,(f (Fin.last (k+1)) x)^((1:J)/p)*(∏i:Fin (k+1),f i.castSucc x)^((1:J)/p) ∂μ≤(∫⁻ x,((f (Fin.last (k+1)) x)^((1:J)/p))^p ∂μ)^(1/p)*(∫⁻ x,((∏i:Fin (k+1),f i.castSucc x)^((1:J)/p))^q ∂μ)^(1/q):=Cp μ g
   ((hf _).pow_const _).aemeasurable
   ((H3 _ fun i _=>hf i.castSucc).pow_const _).aemeasurable
  have e:∀x,((f (Fin.last (k+1)) x)^((1:J)/p))^p=f (Fin.last (k+1)) x:=by
   intro x;rw[<- Bt,F7 c.ne',Ch]
  have d:∀x,((∏i:Fin (k+1),f i.castSucc x)^((1:J)/p))^q=(∏i:Fin (k+1),f i.castSucc x)^((1:J)/((k+1:ℕ):J)):=by
   intro x;rw[<- Bt];congr 1;dsimp only[p,q];push_cast;field_simp
  simp_rw[e,d] at h1;have ih:=Xe μ (k+1) (by omega) (fun i=>f i.castSucc) (fun i=>hf i.castSucc)
  have h2:(∫⁻ x,(∏i:Fin (k+1),f i.castSucc x)^((1:J)/((k+1:ℕ):J)) ∂μ)^(1/q)≤∏i:Fin (k+1),(∫⁻ x,f i.castSucc x ∂μ)^((1:J)/p):=by
   calc
    _ ≤ (∏i:Fin (k+1),(∫⁻ x,f i.castSucc x ∂μ)^((1:J)/((k+1:ℕ):J)))^(1/q):=Bf ih a
    _ = ∏i:Fin (k+1),((∫⁻ x,f i.castSucc x ∂μ)^((1:J)/((k+1:ℕ):J)))^(1/q):=Yj _ _ a
    _ = ∏i:Fin (k+1),(∫⁻ x,f i.castSucc x ∂μ)^((1:J)/p):=by
     refine F4 rfl fun i _=>?_
     rw[<- Bt];congr 1;dsimp only[p,q];push_cast;field_simp
  calc
   ∫⁻ x,(f (Fin.last (k+1)) x)^((1:J)/p)*(∏i:Fin (k+1),f i.castSucc x)^((1:J)/p) ∂μ≤(∫⁻ x,f (Fin.last (k+1)) x ∂μ)^(1/p)*∏i:Fin (k+1),(∫⁻ x,f i.castSucc x ∂μ)^((1:J)/p):=h1.trans (Ca h2 _)
   _ = ∏i:Fin (k+2),(∫⁻ x,f i x ∂μ)^((1:J)/p):=by
    symm
    rw[Lb,Fa]
lemma Zj {α:Type*} [MeasurableSpace α] {n:ℕ} (i:Fin (n+1))
 {f:α->J} {g:α->Fin n->J} (hf:Measurable f) (hg:Measurable g) :
 Measurable (fun a=>i.insertNth (α:=fun _=>J) (f a) (g a)):=by
 refine F5 _ fun j=>?_
 refine Fin.succAboveCases i ?_ (fun j'=>?_) j
 · simpa [Cm] using hf
 · have hm:Measurable (fun a=>g a j'):=(Cu j').comp hg
   simpa [Bx] using hm
lemma Wx:∀(k:ℕ) (F:Fin (k+2)->(Fin (k+2)->J)->Z),(∀i,Measurable (F i))->(∀i x t,F i (Function.update x i t)=F i x)->∫⁻ x:Fin (k+2)->J,(∏i:Fin (k+2),F i x)^((1:J)/((k+1:ℕ):J))≤∏i:Fin (k+2),(∫⁻ y:Fin (k+1)->J,F i (i.insertNth 0 y))^((1:J)/((k+1:ℕ):J))
 | 0,F,hFm,hFind=>by
  have hg:(1:J)/((0+1:ℕ):J)=1:=by norm_num
  simp only[hg,Ch];let e0:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 2=>J) 0
  have hj:=Fp (fun _:Fin 2=>J) 0;have c:∫⁻ x:Fin 2->J,∏i:Fin 2,F i x=∫⁻ p:J × (Fin 1->J),F 0 ((0:Fin 2).insertNth p.1 p.2)*F 1 ((0:Fin 2).insertNth p.1 p.2) ∂(volume.prod volume):=by
   have h:=hj.symm.lintegral_comp (f:=fun x:Fin 2->J=>∏i:Fin 2,F i x)
    (H3 _ fun i _=>hFm i)
   rw[<- h,I5];congr 1;ext p;simp[Fin.prod_univ_two,e0,MeasurableEquiv.piFinSuccAbove,Fin.consEquiv]
  rw[c,lintegral_prod]
  · have hv:∀(t:J) (y:Fin 1->J),F 0 ((0:Fin 2).insertNth t y)=F 0 ((0:Fin 2).insertNth 0 y):=by
     intro t y;let x0:Fin 2->J:=(0:Fin 2).insertNth 0 y
     have b:(0:Fin 2).insertNth t y=Function.update x0 0 t:=by ext j;refine Fin.cases ?_ (fun j'=>?_) j <;> simp[x0]
     rw[b,hFind 0]
    have ht:∀(t:J) (y:Fin 1->J),F 1 ((0:Fin 2).insertNth t y)=F 1 ((1:Fin 2).insertNth 0 (fun _:Fin 1=>t)):=by
     intro t y;let x1:Fin 2->J:=(1:Fin 2).insertNth 0 (fun _:Fin 1=>t)
     have hq:(0:Fin 2).insertNth t y=Function.update x1 1 (y 0):=by
      ext j
      fin_cases j
      · change ((0:Fin 2).insertNth (α:=fun _=>J) t y) 0=x1 0
        rw[Cm (α:=fun _=>J)];have h0:(0:Fin 2)=(1:Fin 2).succAbove 0:=rfl;rw[h0];exact (Bx (α:=fun _=>J) (1:Fin 2) 0 (fun _:Fin 1=>t) 0).symm
      · simp[x1,Fin.insertNth]
     rw[hq,hFind 1]
    simp_rw[hv,ht];have h6:∀t:J,∫⁻ y:Fin 1->J,F 0 ((0:Fin 2).insertNth 0 y)*F 1 ((1:Fin 2).insertNth 0 (fun _:Fin 1=>t))=(∫⁻ y:Fin 1->J,F 0 ((0:Fin 2).insertNth 0 y))*F 1 ((1:Fin 2).insertNth 0 (fun _:Fin 1=>t)):=by
     intro t;have hp:Measurable (fun y:Fin 1->J=>F 0 ((0:Fin 2).insertNth 0 y)):=(hFm 0).comp (Zj 0 measurable_const measurable_id);exact Nj _ hp
    simp_rw[h6];have ho:Measurable (fun t:J=>F 1 ((1:Fin 2).insertNth 0 (fun _:Fin 1=>t))):=(hFm 1).comp (Zj 1 measurable_const (F5 _ fun _=>measurable_id));rw[Io _ ho,Fin.prod_univ_two];refine le_of_eq ?_;congr 1;have hi:MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) J).symm volume volume:=(volume_preserving_funUnique (Fin 1) J).symm;have h1:=hi.lintegral_comp
     (f:=fun y:Fin 1->J=>F 1 ((1:Fin 2).insertNth 0 y))
     ((hFm 1).comp (Zj 1 measurable_const measurable_id))
    have hu:∀a:J,uniqueElim a=(fun _:Fin 1=>a):=fun a=>by ext i;fin_cases i;rfl
    simpa [MeasurableEquiv.funUnique,Equiv.funUnique,hu] using h1
  · exact (((hFm 0).comp (Zj 0 measurable_fst measurable_snd)).mul ((hFm 1).comp (Zj 0 measurable_fst measurable_snd))).aemeasurable
 | k+1,F,hFm,hFind=>by
  let d:ℕ:=k+2
  have h5:(0:J)<(d:J):=by dsimp only[d];positivity
  let hf:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>J) (Fin.last d)
  have l:=Fp (fun _:Fin (d+1)=>J) (Fin.last d);have c:∫⁻ x:Fin (d+1)->J,(∏i:Fin (d+1),F i x)^((1:J)/(d:J))=∫⁻ y:Fin d->J,∫⁻ t:J,(∏i:Fin (d+1),F i ((Fin.last d).insertNth t y))^((1:J)/(d:J)):=by
   have h:=l.symm.lintegral_comp
    (f:=fun x:Fin (d+1)->J=>(∏i:Fin (d+1),F i x)^((1:J)/(d:J)))
    ((H3 _ fun i _=>hFm i).pow_const _)
   rw[<- h,I5,Ow]
   · rfl
   · exact (((H3 _ fun i _=>hFm i).pow_const _).comp hf.symm.measurable).aemeasurable
  change ∫⁻ x:Fin (d+1)->J,(∏i:Fin (d+1),F i x)^((1:J)/(d:J))≤∏i:Fin (d+1),(∫⁻ y:Fin d->J,F i (i.insertNth 0 y))^((1:J)/(d:J));rw[c];let G:Fin d->(Fin d->J)->Z:=fun j y=>∫⁻ t:J,F j.castSucc ((Fin.last d).insertNth t y)
  have hl:∀j:Fin d,Measurable (G j):=by
   intro j;exact T6
    ((hFm j.castSucc).comp (Zj (Fin.last d) measurable_fst measurable_snd))
  have he:∀(j:Fin d) (y:Fin d->J) (s:J),G j (Function.update y j s)=G j y:=by
   intro j y s;dsimp only[G];congr 1;ext t;let x0:Fin (d+1)->J:=(Fin.last d).insertNth t y
   have b:(Fin.last d).insertNth t (Function.update y j s)=Function.update x0 j.castSucc s:=by
    ext m
    refine Fin.lastCases ?_ (fun m'=>?_) m
    · simp[x0,Cm,(Fin.castSucc_lt_last j).ne']
    · by_cases hm:m'=j
      · subst hm;simp[x0,Bx]
      · simp[x0,Bx,hm,Fin.castSucc_inj]
   rw[b,hFind j.castSucc]
  have h3:∀y:Fin d->J,∫⁻ t:J,(∏i:Fin (d+1),F i ((Fin.last d).insertNth t y))^((1:J)/(d:J))≤(F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*∏j:Fin d,(G j y)^((1:J)/(d:J)):=by
   intro y;have hs:∀t:J,F (Fin.last d) ((Fin.last d).insertNth t y)=F (Fin.last d) ((Fin.last d).insertNth 0 y):=by
    intro t;let x0:Fin (d+1)->J:=(Fin.last d).insertNth 0 y
    have b:(Fin.last d).insertNth t y=Function.update x0 (Fin.last d) t:=by ext m;refine Fin.lastCases ?_ (fun m'=>?_) m <;> simp[x0]
    rw[b,hFind (Fin.last d)]
   have v:(fun t:J=>(∏i:Fin (d+1),F i ((Fin.last d).insertNth t y))^((1:J)/(d:J)))=fun t:J=>(F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*(∏j:Fin d,F j.castSucc ((Fin.last d).insertNth t y))^((1:J)/(d:J)):=by
    ext t
    rw[Lb,Fa,hs t,Bq _ _ (by positivity)]
   rw[v,Io _ ((H3 _ fun j _=>(hFm j.castSucc).comp (Zj (Fin.last d) measurable_id measurable_const)).pow_const _)];exact Ca (Xe volume d (by dsimp only[d];omega)
    (fun j t=>F j.castSucc ((Fin.last d).insertNth t y))
    (fun j=>(hFm j.castSucc).comp (Zj (Fin.last d) measurable_id measurable_const))) _
  let q:J:=(d:J)/((k+1:ℕ):J)
  have e:0≤1/q:=by dsimp only[q];positivity
  have hn:(d:J).HolderConjugate q:=by
   rw[Real.holderConjugate_iff];refine⟨by dsimp only[d];push_cast;linarith,?_⟩
   dsimp only[d,q];push_cast;field_simp;ring
  have u:∫⁻ y:Fin d->J,(F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*(∏j:Fin d,(G j y)^((1:J)/(d:J)))≤(∫⁻ y:Fin d->J,F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*(∫⁻ y:Fin d->J,(∏j:Fin d,G j y)^((1:J)/((k+1:ℕ):J)))^(1/q):=by
   have n:=Cp volume hn
    (f:=fun y:Fin d->J=>(F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J)))
    (g:=fun y:Fin d->J=>∏j:Fin d,(G j y)^((1:J)/(d:J)))
    (((hFm (Fin.last d)).comp (Zj (Fin.last d) measurable_const measurable_id)).pow_const _).aemeasurable
    (H3 Ad fun j _=>(hl j).pow_const _).aemeasurable
   have h9:∀y,((F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J)))^(d:J)=F (Fin.last d) ((Fin.last d).insertNth 0 y):=by
    intro y;rw[<- Bt,F7 h5.ne',Ch]
   have h8:∀y,(∏j:Fin d,(G j y)^((1:J)/(d:J)))^q=(∏j:Fin d,G j y)^((1:J)/((k+1:ℕ):J)):=by
    intro y;rw[<- Yj _ _ (by positivity),<-Bt]
    congr 1
    dsimp only[d,q];push_cast;field_simp
   simp_rw[h9,h8] at n;exact n
  have ih:=Wx k G hl he;have r:(∫⁻ y:Fin d->J,(∏j:Fin d,G j y)^((1:J)/((k+1:ℕ):J)))^(1/q)≤∏j:Fin d,(∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z))^((1:J)/(d:J)):=by
   calc
    _ ≤ (∏j:Fin d,(∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z))^((1:J)/((k+1:ℕ):J)))^(1/q):=Bf ih e
    _ = ∏j:Fin d,((∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z))^((1:J)/((k+1:ℕ):J)))^(1/q):=Yj _ _ e
    _ = ∏j:Fin d,(∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z))^((1:J)/(d:J)):=by
     refine F4 rfl fun j _=>?_
     rw[<- Bt];congr 1;dsimp only[d,q];push_cast;field_simp
  have h4:∀j:Fin d,∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z)=∫⁻ w:Fin d->J,F j.castSucc (j.castSucc.insertNth 0 w):=by
   intro j;dsimp only[G];let eD:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+2)=>J) (Fin.last (k+1))
   have hh:=Fp (fun _:Fin (k+2)=>J) (Fin.last (k+1));have h:=hh.symm.lintegral_comp
    (f:=fun w:Fin (k+2)->J=>F j.castSucc (j.castSucc.insertNth 0 w))
    ((hFm j.castSucc).comp (Zj j.castSucc measurable_const measurable_id))
   rw[<- h,I5,Ow]
   · congr 1;ext z;congr 1;ext t
     congr 1
     have hr:eD.symm (t,z)=(Fin.last (k+1)).insertNth (α:=fun _=>J) t z:=rfl;rw[show (MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+2)=>J) (Fin.last (k+1))).symm (t,z)=(Fin.last (k+1)).insertNth (α:=fun _=>J) t z from hr];ext m;refine Fin.lastCases ?_ (fun m'=>?_) m
     · have h7:Fin.last d=j.castSucc.succAbove (Fin.last (k+1)):=by
        ext
        simp only[Fin.succAbove,Fin.val_last,d];rw[if_neg (not_lt.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)))];rfl
       rw[Cm,h7,Bx,Cm]
     · refine Fin.succAboveCases j ?_ (fun m''=>?_) m'
       · have hk:j.castSucc=(Fin.last d).succAbove j:=by
          ext;simp[Fin.succAbove]
         rw[hk,Bx,Cm,<-hk,Cm]
       · have h1:(j.succAbove m'').castSucc=(Fin.last d).succAbove (j.succAbove m''):=by
          ext;simp[Fin.succAbove]
         have h2:(j.succAbove m'').castSucc=j.castSucc.succAbove ((Fin.last (k+1)).succAbove m''):=by
          ext
          simp only[Fin.coe_castSucc,Fin.succAbove];split_ifs with ha hb hc hd <;> simp_all [Fin.lt_def] <;> omega
         rw[h1,Bx,Bx,<-h1,h2,Bx,Bx]
   · exact (((hFm j.castSucc).comp (Zj j.castSucc measurable_const measurable_id)).comp eD.symm.measurable).aemeasurable
  calc
   ∫⁻ y:Fin d->J,∫⁻ t:J,(∏i:Fin (d+1),F i ((Fin.last d).insertNth t y))^((1:J)/(d:J))≤∫⁻ y:Fin d->J,(F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*∏j:Fin d,(G j y)^((1:J)/(d:J)):=G3 h3
   _ ≤ (∫⁻ y:Fin d->J,F (Fin.last d) ((Fin.last d).insertNth 0 y))^((1:J)/(d:J))*∏j:Fin d,(∫⁻ z:Fin (k+1)->J,G j (j.insertNth 0 z))^((1:J)/(d:J)):=u.trans (Ca r _)
   _ = ∏i:Fin (d+1),(∫⁻ y:Fin d->J,F i (i.insertNth 0 y))^((1:J)/(d:J)):=by
    simp_rw[h4];symm;rw[Lb,Fa]
lemma Xk {d:ℕ} (f:O d->Z) (hf:Measurable f):∫⁻ x:O d,f x=∫⁻ x:Fin d->J,f (A5 x):=by
 have a:=Cb (Fin d);exact (a.symm.lintegral_comp hf).symm
lemma Qv {d:ℕ} (hd:2≤d)
 {w:O d->Z} {G:Fin d->O d->Z}
 (hw:Measurable w) (hG:∀i,Measurable (G i))
 (l:∀(x:O d) (i:Fin d),w x≤∫⁻ t:J,G i (A5 (Function.update x.ofLp i t))) :
 (∫⁻ x:O d,(w x)^((d:J)/((d:J)-1)))^(((d:J)-1)/(d:J))≤∏i:Fin d,(∫⁻ x:O d,G i x)^((1:J)/(d:J)):=by
 obtain⟨k,rfl⟩:∃k,d=k+2:=⟨d-2,by omega⟩
 have m:((k+2:ℕ):J)-1=((k+1:ℕ):J):=by push_cast;ring
 have r:(0:J)<((k+1:ℕ):J):=by positivity
 have q:(0:J)<((k+2:ℕ):J):=by positivity
 let F:Fin (k+2)->(Fin (k+2)->J)->Z:=fun i x=>∫⁻ t:J,G i (A5 (Function.update x i t))
 have z:∀i,Measurable (F i):=by
  intro i;have g:Measurable (fun p:J × (Fin (k+2)->J)=>A5 (Function.update p.2 i p.1)):=by
   refine (MeasurableEquiv.toLp 2 (Fin (k+2)->J)).measurable.comp ?_
   refine F5 _ fun j=>?_
   by_cases hj:j=i
   · subst hj;simpa [Function.update] using measurable_fst
   · have a:Measurable (fun p:J × (Fin (k+2)->J)=>p.2 j):=(Cu j).comp measurable_snd
     simpa [Function.update,hj] using a
  exact T6 ((hG i).comp g)
 have e:∀i x t,F i (Function.update x i t)=F i x:=by
  intro i x t;dsimp only[F];congr 1;ext s;simp[Function.update_idem]
 have n:∀x:Fin (k+2)->J,(w (A5 x))^(((k+2:ℕ):J)/((k+1:ℕ):J))≤(∏i:Fin (k+2),F i x)^((1:J)/((k+1:ℕ):J)):=by
  intro x;have h1:(w (A5 x))^((k+2:ℕ):J)≤∏i:Fin (k+2),F i x:=by
   rw[Nf]
   calc
    (w (A5 x))^(k+2)=∏_i:Fin (k+2),w (A5 x):=by simp
    _ ≤ ∏i:Fin (k+2),F i x:=Finset.prod_le_prod' fun i _=>l (A5 x) i
  calc
   (w (A5 x))^(((k+2:ℕ):J)/((k+1:ℕ):J))=((w (A5 x))^((k+2:ℕ):J))^((1:J)/((k+1:ℕ):J)):=by rw[<- Bt,mul_one_div]
   _ ≤ (∏i:Fin (k+2),F i x)^((1:J)/((k+1:ℕ):J)):=Bf h1 (by positivity)
 have c:∀i:Fin (k+2),∫⁻ y:Fin (k+1)->J,F i (i.insertNth 0 y)=∫⁻ x:O (k+2),G i x:=by
  intro i;rw[Xk (G i) (hG i)];dsimp only[F];have u:=Fp (fun _:Fin (k+2)=>J) i;have h:=u.symm.lintegral_comp
   (f:=fun x:Fin (k+2)->J=>G i (A5 x))
   ((hG i).comp (MeasurableEquiv.toLp 2 (Fin (k+2)->J)).measurable)
  rw[<- h,I5,Ow]
  · congr 1;ext y;congr 1;ext t
    congr 2
    have he:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+2)=>J) i).symm (t,y)=i.insertNth (α:=fun _=>J) t y:=rfl;rw[he];ext j;refine Fin.succAboveCases i ?_ (fun j'=>?_) j
    · simp[Function.update,Cm]
    · simp[Function.update,O0,Bx]
  · exact (((hG i).comp (MeasurableEquiv.toLp 2 (Fin (k+2)->J)).measurable).comp (MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+2)=>J) i).symm.measurable).aemeasurable
 have v:=Wx k F z e;rw[m];have b:∫⁻ x:O (k+2),(w x)^(((k+2:ℕ):J)/((k+1:ℕ):J))≤∏i:Fin (k+2),(∫⁻ x:O (k+2),G i x)^((1:J)/((k+1:ℕ):J)):=by
  rw[Xk _ (hw.pow_const _)]
  calc
   ∫⁻ x:Fin (k+2)->J,(w (A5 x))^(((k+2:ℕ):J)/((k+1:ℕ):J))≤∫⁻ x:Fin (k+2)->J,(∏i:Fin (k+2),F i x)^((1:J)/((k+1:ℕ):J)):=G3 n
   _ ≤ ∏i:Fin (k+2),(∫⁻ y:Fin (k+1)->J,F i (i.insertNth 0 y))^((1:J)/((k+1:ℕ):J)):=v
   _ = ∏i:Fin (k+2),(∫⁻ x:O (k+2),G i x)^((1:J)/((k+1:ℕ):J)):=by simp_rw[c]
 calc
  (∫⁻ x:O (k+2),(w x)^(((k+2:ℕ):J)/((k+1:ℕ):J)))^(((k+1:ℕ):J)/((k+2:ℕ):J))≤(∏i:Fin (k+2),(∫⁻ x:O (k+2),G i x)^((1:J)/((k+1:ℕ):J)))^(((k+1:ℕ):J)/((k+2:ℕ):J)):=Bf b (by positivity)
  _ = ∏i:Fin (k+2),((∫⁻ x:O (k+2),G i x)^((1:J)/((k+1:ℕ):J)))^(((k+1:ℕ):J)/((k+2:ℕ):J)):=Yj _ _ (by positivity)
  _ = ∏i:Fin (k+2),(∫⁻ x:O (k+2),G i x)^((1:J)/((k+2:ℕ):J)):=by
   refine F4 rfl fun i _=>?_
   rw[<- Bt];congr 1;field_simp
lemma Qh {d:ℕ} (hd:3≤d)
 {u:O d->J} {g:O d->Z}
 (hu:Measurable u) (hg:Measurable g)
 (l:∫⁻ x:O d,‖u x‖ₑ^((2*(d:J))/((d:J)-2))<⊤)
 (h0:∀(x:O d) (i:Fin d),‖u x‖ₑ^((2*(d:J)-2)/((d:J)-2))≤ofReal ((2*(d:J)-2)/((d:J)-2))*∫⁻ t:J,‖u (A5 (Function.update x.ofLp i t))‖ₑ^((d:J)/((d:J)-2))*g (A5 (Function.update x.ofLp i t))) :
 (∫⁻ x:O d,‖u x‖ₑ^((2*(d:J))/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal ((2*(d:J)-2)/((d:J)-2))*(∫⁻ x:O d,g x^(2:J))^((1:J)/2):=by
 have h1:(3:J)≤(d:J):=by exact_mod_cast hd
 have m:(0:J)<(d:J)-2:=by linarith
 have h2:(0:J)<(d:J)-1:=by linarith
 have p:(0:J)<(d:J):=by linarith
 let γ:J:=(2*(d:J)-2)/((d:J)-2)
 let a:J:=(2*(d:J))/((d:J)-2)
 have z:0<γ:=div_pos (by linarith) m
 let I:Z:=∫⁻ x:O d,‖u x‖ₑ^a
 by_cases y:I=0
 · change I ^(((d:J)-2)/(2*(d:J)))≤_
   rw[y,Cz (by positivity)]
   exact Ly
 have v:=Qv (by omega:2≤d)
  (w:=fun x=>‖u x‖ₑ^γ)
  (G:=fun _ x=>ofReal γ*(‖u x‖ₑ^((d:J)/((d:J)-2))*g x))
  (hu.enorm.pow_const γ)
  (fun _=>measurable_const.mul ((hu.enorm.pow_const _).mul hg))
  (fun x i=>by
   have hm:Measurable (fun t:J=>‖u (A5 (Function.update x.ofLp i t))‖ₑ^((d:J)/((d:J)-2))*g (A5 (Function.update x.ofLp i t))):=by
    have q:Measurable (fun t:J=>A5 (Function.update x.ofLp i t)):=by
     refine (MeasurableEquiv.toLp 2 (Fin d->J)).measurable.comp ?_
     refine F5 _ fun j=>?_
     by_cases hj:j=i
     · subst hj
       have h5:Measurable (fun t:J=>t):=measurable_id;simpa [Function.update] using h5
     · simpa [Function.update,hj] using measurable_const
    exact ((hu.comp q).enorm.pow_const _).mul (hg.comp q)
   rw[Io _ hm];exact h0 x i)
 have s:∀x:O d,(‖u x‖ₑ^γ)^((d:J)/((d:J)-1))=‖u x‖ₑ^a:=by
  intro x;rw[<- Bt];congr 1;dsimp only[γ,a];field_simp
 simp_rw[s] at v;have k:∏_i:Fin d,(∫⁻ x:O d,ofReal γ*(‖u x‖ₑ^((d:J)/((d:J)-2))*g x))^((1:J)/(d:J))=ofReal γ*∫⁻ x:O d,‖u x‖ₑ^((d:J)/((d:J)-2))*g x:=by
  have r:Measurable (fun x:O d=>‖u x‖ₑ^((d:J)/((d:J)-2))*g x):=(hu.enorm.pow_const _).mul hg;rw[Hg,Dm,Di,<-Nf,<-Bt,F7 p.ne',Ch,Io _ r]
 rw[k] at v;have h6:∫⁻ x:O d,‖u x‖ₑ^((d:J)/((d:J)-2))*g x≤I ^((1:J)/2)*(∫⁻ x:O d,g x^(2:J))^((1:J)/2):=by
  have h4:(2:J).HolderConjugate 2:=by rw[Real.holderConjugate_iff];norm_num
  have h:=Cp volume h4
   (f:=fun x:O d=>‖u x‖ₑ^((d:J)/((d:J)-2)))
   (g:=g)
   (hu.enorm.pow_const ((d:J)/((d:J)-2))).aemeasurable hg.aemeasurable
  have h3:∀x:O d,(‖u x‖ₑ^((d:J)/((d:J)-2)))^(2:J)=‖u x‖ₑ^a:=by intro x;rw[<- Bt];congr 1;dsimp only[a];ring
  simp_rw[h3] at h;exact h
 have n:I ^(((d:J)-1)/(d:J))≤I ^((1:J)/2)*(ofReal γ*(∫⁻ x:O d,g x^(2:J))^((1:J)/2)):=by
  calc
   I ^(((d:J)-1)/(d:J))≤ofReal γ*(I ^((1:J)/2)*(∫⁻ x:O d,g x^(2:J))^((1:J)/2)):=v.trans (Ca h6 _)
   _ = I ^((1:J)/2)*(ofReal γ*(∫⁻ x:O d,g x^(2:J))^((1:J)/2)):=by ring
 have e:I ^(((d:J)-1)/(d:J))=I ^((1:J)/2)*I ^(((d:J)-2)/(2*(d:J))):=by
  rw[<- ENNReal.rpow_add _ _ y l.ne];congr 1;field_simp;ring
 rw[e] at n;have c:I ^((1:J)/2)≠0:=(ENNReal.rpow_pos (pos_iff_ne_zero.2 y) l.ne).ne';have b:I ^((1:J)/2)≠⊤:=(Dk (by positivity) l.ne).ne
 exact (ENNReal.mul_le_mul_iff_right c b).1 n
lemma Xy {γ:J} (hγ:1<γ) (t:J):HasDerivAt (fun x:J=>|x|^γ)
 (γ*|t|^(γ-1)*(if 0≤t then 1 else -1)) t:=by
 by_cases g:t=0
 · subst g
   have d:γ-1>0:=by linarith
   simp only[Ok,Fs d.ne',Dl,I8];rw[hasDerivAt_iff_tendsto_slope_zero];have k:Tendsto (fun h:J=>|h|^(γ-1)) (𝓝[≠] 0) (𝓝 0):=by
    have hc:ContinuousAt (fun h:J=>|h|^(γ-1)) 0:=((continuous_abs.rpow_const fun _=>Hv d.le).continuousAt);simpa [Fs d.ne'] using hc.tendsto.mono_left P9
   refine squeeze_zero_norm' (a:=fun h:J=>|h|^(γ-1)) ?_ k
   filter_upwards [self_mem_nhdsWithin] with h hh
   have e:0 < |h|:=abs_pos.2 hh;rw[Bw,I9,Ok,Fs (by linarith),Lr,Bb,
    Fw,abs_inv,D9 (Bc (C6 h) _)]
   have l : |h|⁻¹*|h|^γ=|h|^(γ-1):=by rw[Mt e,F6,Ma]
   exact l.le
 · rcases H9 g with c | b
   · have j:¬ (0:J)≤t:=not_le.2 c
     rw[if_neg j];have h1:HasDerivAt (fun x:J=>(-x)^γ) (γ*(-t)^(γ-1)*(-1)) t:=(E4 (Hw (neg_pos.2 c).ne')).comp t (hasDerivAt_neg t);have f:(fun x:J=>|x|^γ) =ᶠ[𝓝 t] (fun x:J=>(-x)^γ):=by
      filter_upwards [Iio_mem_nhds c] with x hx
      rw[P7 hx]
     rw[P7 c];exact h1.congr_of_eventuallyEq f
   · rw[if_pos b.le,F9]
     have h1:HasDerivAt (fun x:J=>x^γ) (γ*t^(γ-1)) t:=E4 (Hw b.ne');have f:(fun x:J=>|x|^γ) =ᶠ[𝓝 t] (fun x:J=>x^γ):=by
      filter_upwards [Ev b] with x hx
      rw[G8 hx]
     rw[G8 b];exact h1.congr_of_eventuallyEq f
lemma Qj {d:ℕ} (hd:3≤d) {u:O d->J}
 (hu:Ak u) (y:Al u) :
 (∫⁻ x:O d,‖u x‖ₑ^((2*(d:J))/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal ((2*(d:J)-2)/((d:J)-2))*(∫⁻ x:O d,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
 have hm:(3:J)≤(d:J):=by exact_mod_cast hd
 have h4:(0:J)<(d:J)-2:=by linarith
 let γ:J:=(2*(d:J)-2)/((d:J)-2)
 have w:1<γ:=by dsimp only[γ];rw[M9 h4];linarith
 have c:0<γ:=by linarith
 have h5:γ-1=(d:J)/((d:J)-2):=by dsimp only[γ];field_simp;ring
 have hl:∫⁻ x:O d,‖u x‖ₑ^((2*(d:J))/((d:J)-2))<⊤:=by
  have q:(0:J)<(2*(d:J))/((d:J)-2):=by positivity
  have z:=hu.continuous.memLp_of_hasCompactSupport y
   (p:=ofReal ((2*(d:J))/((d:J)-2))) (μ:=volume)
  have hi:=z.eLpNorm_lt_top;rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 q).ne' Bo,Be q.le] at hi;exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 hi
 refine Qh hd hu.continuous.measurable (hu.continuous_fderiv (by simp)).measurable.enorm hl ?_
 intro x i;obtain⟨R,hR⟩:=y.isCompact.isBounded.subset_ball (0:O d);let M:J:=max (|x.ofLp i|) R+1
 have v:x.ofLp i<M:=by dsimp only[M];linarith [N8 (x.ofLp i),C9 |x.ofLp i| R]
 have hn:R<M:=by dsimp only[M];linarith [le_max_right |x.ofLp i| R]
 let a:J->O d:=fun t=>A5 (Function.update x.ofLp i t)
 have f:a=fun t=>a 0+t•A4 i (1:J):=by
  ext s j
  by_cases hj:j=i
  · subst hj;simp[a,Function.update,Bv]
  · simp[a,Function.update,hj,Bv]
 have m:Ah a:=by rw[f];exact continuous_const.add (continuous_id.smul Az)
 have h1:u (a M)=0:=by
  apply T0
  intro z;have he:=hR z;rw[C4,Bn] at he;have ho : |M|≤‖a M‖:=by simpa [a,Function.update] using Dj (a M) i
  have h9:0<M:=by
   dsimp only[M];have:0≤ max |x.ofLp i| R:=Ip (C6 _) (C9 _ _);linarith
  rw[G8 h9] at ho;linarith
 have h0:a (x.ofLp i)=x:=by
  ext j
  by_cases hj:j=i
  · subst hj;simp[a,Function.update]
  · simp[a,Function.update,hj]
 have l:∀t:J,HasDerivAt a (A4 i 1) t:=by
  intro t;rw[f];simpa using ((Gp t).smul_const (A4 i (1:J))).const_add (a 0)
 have r:∀t:J,HasDerivAt (fun s=>|u (a s)|^γ)
  (γ*|u (a t)|^(γ-1)*(if 0≤u (a t) then 1 else -1)*fderiv J u (a t) (A4 i 1)) t:=by
  intro t;have hf:HasDerivAt (fun s=>u (a s)) (fderiv J u (a t) (A4 i 1)) t:=(hu.differentiable (by simp) (a t)).hasFDerivAt.comp_hasDerivAt t (l t)
  exact (Xy w (u (a t))).comp t hf
 let b:J->J:=fun t=>γ*|u (a t)|^(γ-1)*(if 0≤u (a t) then 1 else -1)*fderiv J u (a t) (A4 i 1)
 have h6:Ah (fun t=>u (a t)):=hu.continuous.comp m;have h2:Ah (fun t=>fderiv J u (a t)):=(hu.continuous_fderiv (by simp)).comp m
 have n:Ah (fun t=>|b t|):=by
  have hg:(fun t=>|b t|)=fun t=>γ*|u (a t)|^(γ-1)*|fderiv J u (a t) (A4 i 1)|:=by
   ext t;dsimp only[b]
   rw[Fw,Fw,Fw,G8 c,D9 (Bc (C6 _) _)];split_ifs <;> simp
  rw[hg];exact (Ay (h6.abs.rpow_const fun _=>Hv (by linarith))).mul
   (h2.clm_apply Az).abs
 have h8:IntervalIntegrable b volume (x.ofLp i) M:=by
  have h3:Measurable (fun t=>if 0≤u (a t) then (1:J) else -1):=Mc (measurableSet_le measurable_const h6.measurable) measurable_const measurable_const;have hc:Ac b (volume.restrict (uIoc (x.ofLp i) M)):=(((measurable_const.mul (h6.measurable.abs.pow_const _)).mul h3).mul (h2.clm_apply Az).measurable).aestronglyMeasurable;exact (n.intervalIntegrable (x.ofLp i) M).mono_fun' hc (B4 fun _=>le_rfl)
 have ha:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>r t) h8;rw[h1,h0,Ok,Fs c.ne',zero_sub] at ha;have g:Ag
  (fun t=>|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖)
  (Icc (x.ofLp i) M) volume :=
  ((h6.abs.rpow_const fun _=>Hv (by positivity)).mul h2.norm).continuousOn.integrableOn_Icc
 have k : |u x|^γ≤γ*∫ t in Icc (x.ofLp i) M,|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖:=by
  calc
   |u x|^γ=|-(|u x|^γ)|:=by rw[Tt,D9 (Bc (C6 _) _)]
   _ = |∫ t in (x.ofLp i)..M,b t|:=by rw[ha]
   _ = |∫ t in Icc (x.ofLp i) M,b t|:=by rw[intervalIntegral.integral_of_le v.le,<-Tl]
   _ ≤ ∫ t in Icc (x.ofLp i) M,|b t|:=abs_integral_le_integral_abs
   _ ≤ ∫ t in Icc (x.ofLp i) M,γ*(|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖):=by
    refine integral_mono (n.continuousOn.integrableOn_Icc) (g.const_mul γ) fun t=>?_
    dsimp only[b];rw[Fw,Fw,Fw,G8 c,D9 (Bc (C6 _) _),h5];have hb : |if 0≤u (a t) then (1:J) else -1|=1:=by split_ifs <;> norm_num
    rw[hb,F9,Cy];refine B5 (B5 ?_ (Bc (C6 _) _)) c.le;have h7:‖A4 i (1:J)‖=1:=by rw[Fv,Oh]
    have hh:=F1 (fderiv J u (a t)) (A4 i 1);rw[h7,F9,Bb] at hh;exact hh
   _ = γ*∫ t in Icc (x.ofLp i) M,|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖:=integral_const_mul γ _
 have e:=B7 k;rw[Bp c.le] at e;have hk:ofReal (|u x|^γ)=‖u x‖ₑ^γ:=by rw[<- B0 (C6 _) c.le,<-Bb,B9]
 rw[hk] at e;refine e.trans (Ca ?_ _);rw[Bm g (B4 fun t=>mul_nonneg (Bc (C6 _) _) (Bs _))]
 calc
  ∫⁻ t in Icc (x.ofLp i) M,ofReal (|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖)≤∫⁻ t:J,ofReal (|u (a t)|^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖):=by
   simpa [B8] using
    (I3 (μ:=(volume:Measure J)) (subset_univ (Icc (x.ofLp i) M)))
  _ = ∫⁻ t:J,‖u (a t)‖ₑ^((d:J)/((d:J)-2))*‖fderiv J u (a t)‖ₑ:=by
   congr 1;ext t
   rw[Bp (Bc (C6 _) _),<-B0 (C6 _) (by positivity),
    <- Bb,B9,B9]
noncomputable def Q5 (d:ℕ) (ε:J) (hε:0<ε):ContDiffBump (0:O d) where
 rIn:=ε/2
 rOut:=ε
 rIn_pos:=Gz hε
 rIn_lt_rOut:=half_lt_self hε
noncomputable def Z4 (d:ℕ) (ε:J) (hε:0<ε):O d->J:=(Q5 d ε hε).normed volume
noncomputable def mol (d:ℕ) (ε:J) (hε:0<ε) (w:O d->J):O d->J:=convolution (Z4 d ε hε) w (ContinuousLinearMap.mul J J) volume
lemma Zf {d:ℕ} {ε:J} (hε:0<ε):Ak (Z4 d ε hε):=(Q5 d ε hε).contDiff_normed
lemma Zg {d:ℕ} {ε:J} (hε:0<ε):Al (Z4 d ε hε):=(Q5 d ε hε).hasCompactSupport_normed
lemma Y6 {d:ℕ} {ε:J} (hε:0<ε) (x:O d):0≤Z4 d ε hε x:=(Q5 d ε hε).nonneg_normed x
lemma X0 {d:ℕ} {ε:J} (hε:0<ε):∫ x:O d,Z4 d ε hε x=1:=(Q5 d ε hε).integral_normed
lemma Wc {d:ℕ} {ε:J} (hε:0<ε):Function.support (Z4 d ε hε)=A6 (0:O d) ε:=(Q5 d ε hε).support_normed_eq
lemma Zz {d:ℕ} {ε:J} (hε:0<ε) {x:O d} (hx:ε≤‖x‖):Z4 d ε hε x=0:=by
 by_contra b
 have a:x∈Function.support (Z4 d ε hε):=b;rw[Wc hε,C4,Bn] at a;linarith
lemma Xz {d:ℕ} {ε:J} (hε:0<ε):∫⁻ x:O d,ofReal (Z4 d ε hε x)=1:=by
 have a:Af (Z4 d ε hε) volume:=(Zf hε).continuous.integrable_of_hasCompactSupport (Zg hε);rw[<- Bm a (B4 (Y6 hε)),X0 hε,Dx]
lemma Yf {d:ℕ} {ε:J} (hε:0<ε) (w:O d->J) (x:O d):mol d ε hε w x=∫ t:O d,Z4 d ε hε t*w (x-t):=by simp[mol,convolution_def]
lemma Q6 {d:ℕ} {ε:J} (hε:0<ε) (w:O d->J) (x:O d):mol d ε hε w x=∫ y:O d,Z4 d ε hε (x-y)*w y:=by
 rw[Yf];have h:=E8
  (fun y:O d=>Z4 d ε hε (x-y)*w y) volume x
 simpa [Ty] using h
lemma X9 {d:ℕ} {ε:J} (hε:0<ε) {w:O d->J}
 (hw:Am w volume) :
 Ak (mol d ε hε w) :=
 (Zg hε).contDiff_convolution_left
  (ContinuousLinearMap.mul J J) (Zf hε) hw
lemma Qo {d:ℕ} {ε:J} (hε:0<ε) {w:O d->J}
 (hw:Ae w 2 volume) (x v:O d) :
 fderiv J (mol d ε hε w) x v=∫ y:O d,fderiv J (Z4 d ε hε) (x-y) v*w y:=by
 have n:=(Zg hε).hasFDerivAt_convolution_left
  (ContinuousLinearMap.mul J J) ((Zf hε).of_le (by simp))
  (hw.locallyIntegrable (by norm_num)) x
 unfold mol;rw[n.fderiv];simp only[convolution_def];have g:(fun t:O d=>((ContinuousLinearMap.mul J J).precompL (O d) (fderiv J (Z4 d ε hε) t)) (w (x-t)))=(fun t:O d=>w (x-t)•fderiv J (Z4 d ε hε) t):=by
  ext t u
  simp[ContinuousLinearMap.precompL_apply,Fa]
 rw[g];have c:Ae (fun t:O d=>w (x-t)) 2 volume:=hw.comp_measurePreserving (Gb volume x);have b:Ah (fderiv J (Z4 d ε hε)):=(Zf hε).continuous_fderiv (by simp)
 have a:∀t:O d,t∉A7 (0:O d) ε->fderiv J (Z4 d ε hε) t=0:=by
  intro t ht;have p:Z4 d ε hε =ᶠ[𝓝 t] fun _=>(0:J):=by
   filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds ht] with y hy
   have m:ε<‖y‖:=by simpa [mem_compl_iff,Metric.mem_closedBall,Bn] using hy
   exact Zz hε m.le
  rw[p.fderiv_eq,Hb]
 have e:Al (fderiv J (Z4 d ε hε)):=Ck (Bh (0:O d) ε) fun t ht=>by by_contra k;exact ht (a t k)
 obtain⟨C,hC⟩:=e.exists_bound_of_continuous b;have l:Af (fun t:O d=>(A7 (0:O d) ε).indicator (fun s=>C*‖w (x-s)‖) t) volume:=(((c.norm.const_mul C).locallyIntegrable (by norm_num)).integrableOn_isCompact
  (Bh 0 ε)).integrable_indicator
  Ax
 have f:Af (fun t:O d=>w (x-t)•fderiv J (Z4 d ε hε) t) volume:=by
  refine l.mono' (c.aestronglyMeasurable.smul b.aestronglyMeasurable)
   (B4 fun t=>?_)
  rw[G1];by_cases ht:t∈A7 (0:O d) ε
  · rw[Ba ht,Fa]
    exact Bi (hC t) (Bs _)
  · rw[B6 ht,a t ht,norm_zero,Dl]
 rw[ContinuousLinearMap.integral_apply f v];have j:=E8
  (fun y:O d=>fderiv J (Z4 d ε hε) (x-y) v*w y) volume x
 simpa [Dt,Bw,Fa,Ty] using j
lemma Zc {d:ℕ} {ε:J} (hε:0<ε) {w:O d->J}
 (hw:Ae w 2 volume) :
 Ae (mol d ε hε w) 2 volume/\eLpNorm (mol d ε hε w) 2 volume≤eLpNorm w 2 volume:=by
 have k:Am w volume:=hw.locallyIntegrable (by norm_num)
 have m:Ah (mol d ε hε w):=(X9 hε k).continuous;have n:Ah (Z4 d ε hε):=(Zf hε).continuous;have a:Measurable (fun t:O d=>ofReal (Z4 d ε hε t)):=n.measurable.ennreal_ofReal;obtain⟨w',b,c⟩:=hw.aestronglyMeasurable.aemeasurable;have u:∀x:O d,‖mol d ε hε w x‖ₑ^(2:J)≤∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J):=by
  intro x;have p:‖mol d ε hε w x‖ₑ≤∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ:=by
   rw[Yf]
   calc
    ‖∫ t:O d,Z4 d ε hε t*w (x-t)‖ₑ≤∫⁻ t:O d,‖Z4 d ε hε t*w (x-t)‖ₑ:=enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ:=by
     refine D6 ?_
     have l:∀ᵐ t:O d,w (x-t)=w' (x-t):=(Gb volume x).quasiMeasurePreserving.ae c;filter_upwards [l] with t ht;rw[ht,M8,<-B9,Bd (Y6 hε t)]
  have s:∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ≤(∫⁻ t:O d,ofReal (Z4 d ε hε t))^((1:J)/2)*(∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J))^((1:J)/2):=by
   have v:(2:J).HolderConjugate 2:=by rw[Real.holderConjugate_iff];norm_num
   have r:∀t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ=(ofReal (Z4 d ε hε t)^((1:J)/2))*(ofReal (Z4 d ε hε t)^((1:J)/2)*‖w' (x-t)‖ₑ):=by
    intro t;rw[<- Cy,<-Mj (x:=ofReal (Z4 d ε hε t)) (y:=(1:J)/2) (z:=(1:J)/2) (by norm_num) (by norm_num)]
    norm_num
   simp_rw[r];have q:=Cp volume v
    (f:=fun t:O d=>ofReal (Z4 d ε hε t)^((1:J)/2))
    (g:=fun t:O d=>ofReal (Z4 d ε hε t)^((1:J)/2)*‖w' (x-t)‖ₑ)
    (a.pow_const _).aemeasurable
    ((a.pow_const _).mul ((b.comp (measurable_const.sub measurable_id)).enorm)).aemeasurable
   refine q.trans_eq ?_
   congr 1
   · congr 1;apply Cn;intro t
     rw[<- Bt];norm_num
   · congr 1;apply Cn;intro t
     rw[Bq _ _ (by positivity),<-Bt];norm_num
  rw[Xz hε,Lj,Fi] at s
  calc
   ‖mol d ε hε w x‖ₑ^(2:J)≤((∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J))^((1:J)/2))^(2:J):=Bf (p.trans s) (by positivity)
   _ = ∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J):=by rw[<- Bt];norm_num
 have j:∫⁻ x:O d,‖mol d ε hε w x‖ₑ^(2:J)≤∫⁻ x:O d,‖w x‖ₑ^(2:J):=by
  calc
   ∫⁻ x:O d,‖mol d ε hε w x‖ₑ^(2:J)≤∫⁻ x:O d,∫⁻ t:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J):=G3 u
   _ = ∫⁻ t:O d,∫⁻ x:O d,ofReal (Z4 d ε hε t)*‖w' (x-t)‖ₑ^(2:J):=by
    refine lintegral_lintegral_swap ?_
    exact ((a.comp measurable_snd).mul (((b.comp (measurable_fst.sub measurable_snd)).enorm).pow_const _)).aemeasurable
   _ = ∫⁻ t:O d,ofReal (Z4 d ε hε t)*(∫⁻ x:O d,‖w' (x-t)‖ₑ^(2:J)):=by
    congr 1;ext t
    exact Io _ (((b.comp (measurable_id.sub measurable_const)).enorm).pow_const _)
   _ = ∫⁻ t:O d,ofReal (Z4 d ε hε t)*(∫⁻ x:O d,‖w' x‖ₑ^(2:J)):=by
    congr 1;ext t;congr 1
    exact lintegral_sub_right_eq_self (fun x=>‖w' x‖ₑ^(2:J)) t
   _ = (∫⁻ t:O d,ofReal (Z4 d ε hε t))*(∫⁻ x:O d,‖w' x‖ₑ^(2:J)):=Nj _ a
   _ = ∫⁻ x:O d,‖w x‖ₑ^(2:J):=by
    rw[Xz hε,Fi];refine D6 ?_;filter_upwards [c] with x hx;rw[hx]
 have e:eLpNorm (mol d ε hε w) 2 volume≤eLpNorm w 2 volume:=by
  rw[B2 (by norm_num) (by norm_num),
   B2 (by norm_num) (by norm_num)]
  simp only[Bg];exact Bf j (by positivity)
 exact⟨⟨m.aestronglyMeasurable,e.trans_lt hw.eLpNorm_lt_top⟩,e⟩
lemma J1 {d:ℕ} {ε:J} (hε:0<ε) {w₁ w₂:O d->J}
 (e:Ae w₁ 2 volume) (c:Ae w₂ 2 volume) (x:O d) :
 mol d ε hε (w₁-w₂) x=mol d ε hε w₁ x-mol d ε hε w₂ x:=by
 have b:∀ {w:O d->J},Ae w 2 volume->Af (fun t:O d=>Z4 d ε hε t*w (x-t)) volume:=by
  intro w hw;have a:Ae (fun t:O d=>w (x-t)) 2 volume:=hw.comp_measurePreserving (Gb volume x);have f:Am (fun t:O d=>w (x-t)) volume:=a.locallyIntegrable (by norm_num)
  obtain⟨C,hC⟩:=(Zg hε).exists_bound_of_continuous
   (Zf hε).continuous
  have g:Af (fun t:O d=>(A7 (0:O d) ε).indicator (fun s=>C*‖w (x-s)‖) t) volume:=(((a.norm.const_mul C).locallyIntegrable (by norm_num)).integrableOn_isCompact
   (Bh 0 ε)).integrable_indicator
   Ax
  refine g.mono'
   (((Zf hε).continuous.aestronglyMeasurable).mul f.aestronglyMeasurable)
   (B4 fun t=>?_)
  rw[Pk];by_cases ht:t∈A7 (0:O d) ε
  · rw[Ba ht]
    exact Bi (hC t) (Bs _)
  · rw[B6 ht]
    have j:ε<‖t‖:=by simpa [Metric.mem_closedBall,Bn] using ht
    simp[Zz hε j.le]
 rw[Yf,Yf,Yf,<-integral_sub (b e) (b c)];congr 1;ext t;simp[Ou]
lemma Y7 {d:ℕ} {w:O d->J} (hw:Ae w 2 volume):∀ δ:J,0<δ->∃ ε₀:J,0<ε₀/\∀ ε:J,(hε:0<ε)->ε<ε₀->eLpNorm (fun x=>mol d ε hε w x-w x) 2 volume≤ofReal δ:=by
 intro δ hδ;have g:0<δ/3:=by positivity
 obtain⟨ψ,c,e,f,a⟩:=hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num:(2:ENNReal)≠⊤)
  (ENNReal.ofReal_pos.mpr g).ne'
 obtain⟨R,hR⟩:=c.isBounded.subset_ball (0:O d);let B:Set (O d):=A7 (0:O d) (max R 0+1)
 have v:volume B<⊤:=(Bh _ _).measure_lt_top;have hd:0≤(volume B).toReal:=Dh;let τ:J:=(δ/3)/√ ((volume B).toReal+1)
 have b:0<τ:=div_pos g (Real.sqrt_pos.mpr (by linarith))
 have n:=c.uniformContinuous_of_continuous f;rw[Tm] at n;obtain⟨γ,q,hf⟩:=n τ b;refine⟨min 1 γ,lt_min zero_lt_one q,fun ε hε p=>?_⟩;have h8:ε≤1:=(p.trans_le (Db _ _)).le;have m:ε<γ:=p.trans_le (min_le_right _ _);have s:∀x:O d,
  |mol d ε hε ψ x-ψ x|≤B.indicator (fun _=>τ) x:=by
  intro x;have l:mol d ε hε ψ x-ψ x=∫ t:O d,Z4 d ε hε t*(ψ (x-t)-ψ x):=by
   have h1:Af (fun t:O d=>Z4 d ε hε t*ψ (x-t)) volume:=(((Zf hε).continuous).mul (f.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    ((Zg hε).mul_right)
   have h2:Af (fun t:O d=>Z4 d ε hε t*ψ x) volume:=((Zf hε).continuous.integrable_of_hasCompactSupport (Zg hε)).mul_const _;rw[Yf];have hb:∫ t:O d,Z4 d ε hε t*ψ x=ψ x:=by rw[Pa,X0 hε,Fi]
   conv_lhs=>rhs;rw[<- hb]
   rw[<- integral_sub h1 h2];congr 1;ext t;ring
  by_cases h0:x∈B
  · rw[Ba h0,l]
    have h1:Af (fun t:O d=>Z4 d ε hε t*τ) volume:=((Zf hε).continuous.integrable_of_hasCompactSupport (Zg hε)).mul_const _
    calc
     |∫ t:O d,Z4 d ε hε t*(ψ (x-t)-ψ x)|≤∫ t:O d,‖Z4 d ε hε t*(ψ (x-t)-ψ x)‖:=by rw[<- Bb];exact Fy _
     _ ≤ ∫ t:O d,Z4 d ε hε t*τ:=by
      refine integral_mono_of_nonneg (B4 fun _=>Bs _) h1
       (B4 fun t=>?_)
      dsimp only;rw[Pk,Bd (Y6 hε t),Bb];by_cases ht:‖t‖<ε
      · refine B5 ?_ (Y6 hε t)
        have h6:dist (x-t) x<γ:=by rw[H2,sub_sub_cancel_left,norm_neg];exact ht.trans m
        have hc:=hf h6;rw[G5] at hc;exact hc.le
      · push_neg at ht
        rw[Zz hε ht,I8,I8]
     _ = τ:=by rw[Pa,X0 hε,Fi]
  · rw[B6 h0,l]
    have he:max R 0+1<‖x‖:=by simpa [B,Metric.mem_closedBall,Bn] using h0
    have h7:ψ x=0:=by
     by_contra h5
     have hm:x∈A6 (0:O d) R:=hR (subset_tsupport _ h5);rw[C4,Bn] at hm;linarith [C9 R 0]
    have z:∀t:O d,Z4 d ε hε t*(ψ (x-t)-ψ x)=0:=by
     intro t;by_cases ht:‖t‖<ε
     · have h4:R<‖x-t‖:=by
        have hi:=norm_sub_norm_le x t;linarith [C9 R 0]
       have y:ψ (x-t)=0:=by
        by_contra h5
        have hm:x-t∈A6 (0:O d) R:=hR (subset_tsupport _ h5);rw[C4,Bn] at hm;linarith
       simp[y,h7]
     · push_neg at ht
       rw[Zz hε ht,I8]
    simp[z]
 have k:eLpNorm (fun x=>mol d ε hε ψ x-ψ x) 2 volume≤ofReal (δ/3):=by
  calc
   eLpNorm (fun x=>mol d ε hε ψ x-ψ x) 2 volume≤eLpNorm (B.indicator (fun _=>τ)) 2 volume:=by
    refine He (B4 fun x=>?_)
    have hg:0≤B.indicator (fun _=>τ) x:=Gt (fun _ _=>b.le) x;rw[Bb,Bd hg];exact s x
   _ = ofReal τ*volume B^((1:J)/2):=by
    rw[Ej Ax (by norm_num) (by norm_num),
     <- B9,Bd b.le]
    simp[Bg,B]
   _ ≤ ofReal (δ/3):=by
    rw[<- Dy v.ne,B0 hd (by norm_num:(0:J)≤1/2),
     <- Bp b.le]
    refine B7 ?_
    rw[<- D8];have u:√ (volume B).toReal≤√ ((volume B).toReal+1):=Du (by linarith)
    dsimp only[τ];rw[Iy,L4 (Real.sqrt_pos.mpr (by linarith))]
    exact B5 u g.le
 have r:(fun x=>mol d ε hε w x-w x)=(fun x=>mol d ε hε (w-ψ) x)+((fun x=>mol d ε hε ψ x-ψ x)+(fun x=>ψ x-w x)):=by
  ext x
  have h9:=J1 hε hw a x;simp only[Pi.add_apply,h9];ring
 rw[r];have j:Ae (w-ψ) 2 volume:=hw.sub a;have h1:eLpNorm (mol d ε hε (w-ψ)) 2 volume≤ofReal (δ/3):=(Zc hε j).2.trans e;have h3:eLpNorm (fun x=>ψ x-w x) 2 volume≤ofReal (δ/3):=by
  have ha:(fun x=>ψ x-w x)=-(w-ψ):=by ext x;simp
  rw[ha,Ic];exact e
 have hh:eLpNorm ((fun x=>mol d ε hε ψ x-ψ x)+(fun x=>ψ x-w x)) 2 volume≤ofReal (δ/3)+ofReal (δ/3):=(D4 (((Zc hε a).1.sub a).aestronglyMeasurable) ((a.sub hw).aestronglyMeasurable) (by norm_num)).trans (Cj k h3)
 calc
  eLpNorm ((fun x=>mol d ε hε (w-ψ) x)+((fun x=>mol d ε hε ψ x-ψ x)+(fun x=>ψ x-w x))) 2 volume≤eLpNorm (mol d ε hε (w-ψ)) 2 volume+eLpNorm ((fun x=>mol d ε hε ψ x-ψ x)+(fun x=>ψ x-w x)) 2 volume:=D4 (Zc hε j).1.aestronglyMeasurable
   ((((Zc hε a).1.sub a).add (a.sub hw)).aestronglyMeasurable)
   (by norm_num)
  _ ≤ ofReal (δ/3)+(ofReal (δ/3)+ofReal (δ/3)):=Cj h1 hh
  _ = ofReal δ:=by
   rw[<- Cx g.le g.le,<-Cx g.le (by positivity)]
   congr 1;ring
lemma Ws {d:ℕ} {Ω:Set (O d)} (hΩ:Aj Ω)
 {u:Ab d} (hu:A9 Ω u)
 {ε:J} (hε:0<ε) {x:O d} (hx:A7 x ε⊆Ω) (i:Fin d) :
 fderiv J (mol d ε hε (Ω.indicator u.1)) x (A4 i 1)=mol d ε hε (Ω.indicator (fun y=>u.2 y i)) x:=by
 have j:Ae (Ω.indicator u.1) 2 volume:=(Cr hΩ).mpr hu.1;have n:=Qo hε j x (A4 i 1);rw[n,Q6];let φ:O d->J:=fun y=>Z4 d ε hε (x-y)
 have g:Ak φ:=(Zf hε).comp (contDiff_const.sub contDiff_id);have a:tsupport φ⊆A7 x ε:=by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy;have k:x-y∈A6 (0:O d) ε:=by rw[<- Wc hε];exact hy
  rw[Metric.mem_closedBall,H2,<-norm_neg,neg_sub];rw[C4,Bn] at k;exact k.le
 have c:Al φ:=Ck (Bh x ε)
  (subset_tsupport _ |>.trans a)
 have f:tsupport φ⊆Ω:=a.trans hx;have b:∀y:O d,fderiv J φ y (A4 i 1)=-(fderiv J (Z4 d ε hε) (x-y) (A4 i 1)):=by
  intro y;have h1:HasFDerivAt (fun z:O d=>x-z) (-Au J (O d)) y:=by
   change HasFDerivAt ((fun _:O d=>x)-id) (-Au J (O d)) y;simpa using (L9 x y).sub (Gr y)
  have h2:HasFDerivAt (Z4 d ε hε) (fderiv J (Z4 d ε hε) (x-y)) (x-y):=((Zf hε).differentiable (by simp) (x-y)).hasFDerivAt
  have h3:=h2.comp y h1;change fderiv J (Z4 d ε hε ∘ fun z=>x-z) y (A4 i 1)=_;rw[h3.fderiv];simp
 have p:=hu.2.2 φ g c f i;have e:∫ y in Ω,fderiv J (Z4 d ε hε) (x-y) (A4 i 1)*u.1 y=∫ y in Ω,Z4 d ε hε (x-y)*u.2 y i:=by
  have hL:∫ y in Ω,u.1 y*fderiv J φ y (A4 i 1)=-(∫ y in Ω,fderiv J (Z4 d ε hε) (x-y) (A4 i 1)*u.1 y):=by
   rw[<- Eo];refine Da hΩ fun y _=>?_;rw[b y];ring
  have hR:∫ y in Ω,u.2 y i*φ y=∫ y in Ω,Z4 d ε hε (x-y)*u.2 y i:=by refine Da hΩ fun y _=>by dsimp only[φ];ring
  linarith
 have m:∫ y:O d,fderiv J (Z4 d ε hε) (x-y) (A4 i 1)*Ω.indicator u.1 y=∫ y in Ω,fderiv J (Z4 d ε hε) (x-y) (A4 i 1)*u.1 y:=by
  rw[<- Cf hΩ];congr 1;ext y;by_cases hy:y∈Ω <;> simp[hy]
 have l:∫ y:O d,Z4 d ε hε (x-y)*Ω.indicator (fun z=>u.2 z i) y=∫ y in Ω,Z4 d ε hε (x-y)*u.2 y i:=by
  rw[<- Cf hΩ];congr 1;ext y;by_cases hy:y∈Ω <;> simp[hy]
 rw[m,l,e]
lemma Y9 {d:ℕ} {u:Ab d}
 (hu:A9 univ u) :
 ∀ δ:J,0<δ->∃v:O d->J,Ak v/\Al v/\eLpNorm (fun x=>v x-u.1 x) 2 volume≤ofReal δ/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J v x (A4 i 1))-u.2 x)
  2 volume≤ofReal δ:=by
 intro δ hδ;have e:Ae u.1 2 volume:=by simpa [B8] using hu.1
 have h5:Ae u.2 2 volume:=by simpa [B8] using hu.2.1
 have h4:∀i:Fin d,Ae (fun x=>u.2 x i) 2 volume:=fun i=>h5.norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable h5.aestronglyMeasurable)
  (B4 fun x=>Dj (u.2 x) i)
 let c:ContDiffBump (0:O d):=⟨1,2,by norm_num,by norm_num⟩
 have h2:Ak (c:O d->J):=c.contDiff;have gg:Al (c:O d->J):=c.hasCompactSupport;have h7:Al (fderiv J (c:O d->J)):=by
  refine Ck (Bh (0:O d) 2) ?_
  intro x hx;by_contra gd;have wm:(c:O d->J) =ᶠ[𝓝 x] fun _=>(0:J):=by
   filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds gd] with y hy
   have w8:(2:J)<‖y‖:=by simpa [mem_compl_iff,Metric.mem_closedBall,Bn] using hy
   exact c.zero_of_le_dist (by simpa [Bn] using w8.le)
  exact hx (by rw[wm.fderiv_eq,Hb])
 obtain⟨q,gn⟩:=h7.exists_bound_of_continuous (h2.continuous_fderiv (by simp))
 have t:0≤q:=(Bs _).trans (gn 0);let b:J->O d->J:=fun R x=>c (R⁻¹•x)
 have g7:∀ {E:Type} [NormedAddCommGroup E] [NormedSpace J E] [MeasurableSpace E] [BorelSpace E]
  {f:O d->E},
  Ae f 2 volume ->
  Tendsto (fun n:ℕ=>∫⁻ x:O d,‖(1-b ((n:J)+1) x)•f x‖ₑ^(2:J))
   atTop (𝓝 0):=by
  intro E _ _ _ _ f hf;obtain⟨f',gt,hp⟩:=hf.aestronglyMeasurable.aemeasurable;have wd:∫⁻ x:O d,‖f' x‖ₑ^(2:J)≠⊤:=by
   have hw:=hf.eLpNorm_lt_top;rw[B2 (by norm_num) (by norm_num)] at hw
   simp only[Bg] at hw;have gu:∫⁻ x:O d,‖f' x‖ₑ^(2:J)=∫⁻ x:O d,‖f x‖ₑ^(2:J):=D6 (hp.mono fun x hx=>by dsimp only;rw[hx])
   rw[gu];intro w2;rw[w2,Fr (by positivity)] at hw
   exact My ⊤ hw
  have h0:=I7
   (fun x:O d=>‖f' x‖ₑ^(2:J))
   (F:=fun n x=>‖(1-b ((n:J)+1) x)•f' x‖ₑ^(2:J))
   (f:=fun _=>0)
   (fun n=>by
    have hc:Ah (fun x:O d=>1-b ((n:J)+1) x):=continuous_const.sub (c.continuous.comp (Oe (((n:J)+1)⁻¹)));exact (hc.measurable.smul gt).enorm.pow_const _)
   (fun n=>B4 fun x=>by
    refine Bf ?_ (by positivity)
    rw[enorm_smul];have gf:‖1-b ((n:J)+1) x‖ₑ≤1:=by
     rw[<- B9,Bd (sub_nonneg.mpr (c.le_one))];exact ENNReal.ofReal_le_one.mpr (by linarith [c.nonneg (x:=((n:J)+1)⁻¹•x)])
    simpa using Fg gf ‖f' x‖ₑ)
   wd
   (B4 fun x=>by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [E7 (Nat.ceil ‖x‖)] with n hn
    have gc:(0:J)<(n:J)+1:=by positivity
    have wj:‖((n:J)+1)⁻¹•x‖≤1:=by
     rw[G1,Bd (inv_nonneg.mpr gc.le),inv_mul_le_iff₀ gc,F9];have h1:‖x‖≤(n:J):=(Nat.le_ceil ‖x‖).trans (by exact_mod_cast hn)
     linarith
    have w3:b ((n:J)+1) x=1:=c.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Bn] using wj)
    simp[w3])
  have gj:∀n:ℕ,(∫⁻ x:O d,‖(1-b ((n:J)+1) x)•f' x‖ₑ^(2:J))=(∫⁻ x:O d,‖(1-b ((n:J)+1) x)•f x‖ₑ^(2:J)):=fun n=>D6 (hp.mono fun x hx=>by dsimp only;rw[hx])
  simp_rw[gj] at h0;simpa using h0
 have hv:=g7 e;have ht:=g7 h5;have z:0<δ/4:=by positivity
 have gb:(0:Z)<ofReal ((δ/4)^2):=ENNReal.ofReal_pos.mpr (Eb z);have wc:=(tendsto_order.mp hv).2 _ gb;have wb:=(tendsto_order.mp ht).2 _ gb;let g2:J:=(eLpNorm u.1 2 volume).toReal
 have wa:∀ᶠ n:ℕ in atTop,((n:J)+1)⁻¹*(q*(g2+1))<δ/4:=by
  have w6:Tendsto (fun n:ℕ=>((n:J)+1)⁻¹*(q*(g2+1))) atTop (𝓝 0):=by simpa using (Bz (𝕜:=J)).mul_const (q*(g2+1))
  exact (tendsto_order.mp w6).2 (δ/4) z
 obtain⟨N,⟨wo,wn⟩,hN3⟩:=((wc.and wb).and wa).exists;let R:J:=(N:J)+1
 have k:0<R:=by dsimp only[R];positivity
 have hi:0 < min (min (δ/4) 1) ((δ/4)/((d:J)+1)):=lt_min (lt_min z zero_lt_one) (div_pos z (by positivity))
 let η:J:=min (min (δ/4) 1) ((δ/4)/((d:J)+1))
 obtain⟨g1,hl,gh⟩:=Y7 e η hi;have hk:∀i:Fin d,∃ εi:J,0<εi/\∀ ε:J,(hε:0<ε)->ε<εi->eLpNorm (fun x=>mol d ε hε (fun y=>u.2 y i) x-u.2 x i) 2 volume≤ofReal η:=fun i=>Y7 (h4 i) η hi;choose εi hεi_pos hεi using hk;let Sε:Finset J:=insert g1 (Finset.univ.image εi)
 have hb:Sε.Nonempty:=Ex _ _;have hh:0<Sε.min' hb:=by
  rw[Finset.lt_min'_iff];intro r hr;rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact hl
  · rcases Finset.mem_image.mp hr' with ⟨i,_,rfl⟩
    exact hεi_pos i
 let ε:J:=(Sε.min' hb)/2
 have a:0<ε:=Gz hh;have h6:ε<Sε.min' hb:=half_lt_self hh;have g5:ε < g1:=h6.trans_le (Md _ _ (Oa _ _));have g4:∀i:Fin d,ε<εi i:=fun i=>h6.trans_le (Md _ _ (Ef (El _ (Bj i))));let g:O d->J:=mol d ε a u.1
 let v:O d->J:=fun x=>b R x*g x
 have h8:Ak g:=X9 a (e.locallyIntegrable (by norm_num))
 have l:Ak (b R):=h2.comp (show Ak (fun x:O d=>R⁻¹•x) from (R⁻¹•Au J (O d)).contDiff);have gq:Ak v:=l.mul h8;have hm:Al (b R):=by
  refine Ck (Bh (0:O d) (2*R)) ?_
  intro x hx;by_contra gd;have w8:2*R<‖x‖:=by simpa [Metric.mem_closedBall,Bn] using gd
  have w7:(2:J)≤‖R⁻¹•x‖:=by
   rw[G1,Bd (inv_nonneg.mpr k.le),inv_mul_eq_div,Ls k];linarith
  exact hx (c.zero_of_le_dist (by simpa [Bn] using w7))
 have g6:Al v:=hm.mul_right;have h3:∀x,0≤b R x:=fun x=>c.nonneg;have w:∀x,b R x≤1:=fun x=>c.le_one;have g3:∀x,‖fderiv J (b R) x‖≤R⁻¹*q:=by
  intro x;have w5:HasFDerivAt (fun y:O d=>R⁻¹•y)
   (R⁻¹•Au J (O d)) x :=
   (Gr x).const_smul R⁻¹
  have gv:=((h2.differentiable (by simp) (R⁻¹•x)).hasFDerivAt).comp x w5
  change ‖fderiv J ((c:O d->J) ∘ fun y:O d=>R⁻¹•y) x‖≤R⁻¹*q;rw[gv.fderiv]
  calc
   ‖(fderiv J (c:O d->J) (R⁻¹•x)).comp (R⁻¹•Au J (O d))‖≤‖fderiv J (c:O d->J) (R⁻¹•x)‖*‖R⁻¹•Au J (O d)‖:=ContinuousLinearMap.opNorm_comp_le _ _
   _ ≤ q*(R⁻¹*1):=by
    refine G7 (gn _) ?_ (Bs _) t
    rw[G1,Bd (inv_nonneg.mpr k.le)];exact B5 ContinuousLinearMap.norm_id_le (inv_nonneg.mpr k.le)
   _ = R⁻¹*q:=by ring
 have hs:∀x (i:Fin d),fderiv J v x (A4 i 1)=fderiv J (b R) x (A4 i 1)*g x+b R x*mol d ε a (fun y=>u.2 y i) x:=by
  intro x i;have wl:=(l.differentiable (by simp) x).hasFDerivAt
  have wk:=(h8.differentiable (by simp) x).hasFDerivAt
  have w4:=wl.mul wk;change fderiv J (b R*g) x (A4 i 1)=_;rw[w4.fderiv];have w0:=Ws MeasurableSet.univ hu a (x:=x) (subset_univ _) i;simp only[Set.indicator_univ] at w0;simp only[Lx,Dt,Bw,g,w0];ring
 have h9:∀ {E:Type} [NormedAddCommGroup E] [NormedSpace J E] {f:O d->E},(∫⁻ x:O d,‖(1-b R x)•f x‖ₑ^(2:J))<ofReal ((δ/4)^2)->eLpNorm (fun x:O d=>(1-b R x)•f x) 2 volume≤ofReal (δ/4):=by
  intro E _ _ f hw;rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg]
  calc
   (∫⁻ x:O d,‖(1-b R x)•f x‖ₑ^(2:J))^((1:J)/2)≤(ofReal ((δ/4)^2))^((1:J)/2):=Bf hw.le (by positivity)
   _ = ofReal (δ/4):=by
    rw[B0 (Bl _) (by positivity),
     <- Bu,<-C7 z.le]
    norm_num
 have wf:eLpNorm (fun x:O d=>(1-b R x)*u.1 x) 2 volume≤ofReal (δ/4):=by simpa [Bw] using h9 wo
 have we:eLpNorm (fun x:O d=>(1-b R x)•u.2 x) 2 volume≤ofReal (δ/4):=h9 wn;have ho:eLpNorm (fun x=>g x-u.1 x) 2 volume≤ofReal η:=gh ε a g5;have hj:η≤δ/4:=(Db _ _).trans (Db _ _);have gz:η≤1:=(Db _ _).trans (min_le_right _ _);have hq:η≤(δ/4)/((d:J)+1):=min_le_right _ _;have gp:eLpNorm (fun x=>v x-u.1 x) 2 volume≤ofReal δ:=by
  have g9:(fun x=>v x-u.1 x)=(fun x=>b R x*(g x-u.1 x))+(fun x=>-((1-b R x)*u.1 x)):=by ext x;simp only[Pi.add_apply,v];ring
  rw[g9];have gy:Ae (fun x=>b R x*(g x-u.1 x)) 2 volume:=(((Zc a e).1.sub e).norm).mono'
   (l.continuous.aestronglyMeasurable.mul ((Zc a e).1.sub e).aestronglyMeasurable)
   (B4 fun x=>by
    rw[Pk,Bd (h3 x)];exact Gl (Bs _) (w x))
  have gx:Ae (fun x=>-((1-b R x)*u.1 x)) 2 volume:=(e.norm.mono' ((continuous_const.sub l.continuous).aestronglyMeasurable.mul e.aestronglyMeasurable) (B4 fun x=>by
   simp only[Eu,Hz];rw[Pk,Bd (sub_nonneg.mpr (w x))];exact Gl (Bs _) (by linarith [h3 x]))).neg
  have hA:eLpNorm (fun x=>b R x*(g x-u.1 x)) 2 volume≤ofReal (δ/4):=by
   calc
    eLpNorm (fun x=>b R x*(g x-u.1 x)) 2 volume≤eLpNorm (fun x=>g x-u.1 x) 2 volume:=by
     refine He (B4 fun x=>?_)
     rw[Pk,Bd (h3 x)];exact Gl (Bs _) (w x)
    _ ≤ ofReal η:=ho
    _ ≤ ofReal (δ/4):=B7 hj
  have hB:eLpNorm (fun x=>-((1-b R x)*u.1 x)) 2 volume≤ofReal (δ/4):=by
   have ge:(fun x=>-((1-b R x)*u.1 x))=-(fun x=>(1-b R x)*u.1 x):=rfl;rw[ge,Ic];exact wf
  calc
   eLpNorm ((fun x=>b R x*(g x-u.1 x))+(fun x=>-((1-b R x)*u.1 x))) 2 volume≤eLpNorm (fun x=>b R x*(g x-u.1 x)) 2 volume+eLpNorm (fun x=>-((1-b R x)*u.1 x)) 2 volume:=D4 gy.aestronglyMeasurable gx.aestronglyMeasurable (by norm_num)
   _ ≤ ofReal (δ/4)+ofReal (δ/4):=Cj hA hB
   _ ≤ ofReal δ:=by
    rw[<- Cx z.le z.le];exact B7 (by linarith)
 have go:eLpNorm
  (fun x=>(A5 fun i:Fin d=>fderiv J v x (A4 i 1))-u.2 x)
  2 volume≤ofReal δ:=by
  let T1:O d->O d:=fun x=>A5 fun i:Fin d=>fderiv J (b R) x (A4 i 1)*g x
  let T2:O d->O d:=fun x=>b R x•((A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x)
  let T3:O d->O d:=fun x=>-((1-b R x)•u.2 x)
  have g9:(fun x=>(A5 fun i:Fin d=>fderiv J v x (A4 i 1))-u.2 x)=T1+(T2+T3):=by
   ext x i
   simp only[Pi.add_apply,Hz,Ct,Pi.neg_apply,T1,T2,T3,hs,D2,Iv,Cg,WithLp.ofLp_neg,Bw];ring
  rw[g9];have g0:∀x:O d,‖T1 x‖≤(R⁻¹*q)*‖g x‖:=by
   intro x;have wg:‖T1 x‖^2≤((R⁻¹*q)*‖g x‖)^2:=by
    rw[Co];have hz:∑i:Fin d,‖fderiv J (b R) x (A4 i 1)‖^2≤‖fderiv J (b R) x‖^2:=by
     let m:O d:=A5 fun i:Fin d=>fderiv J (b R) x (A4 i 1)
     have w1:fderiv J (b R) x m=∑i:Fin d,(fderiv J (b R) x (A4 i 1))^2:=by
      have gs:m=∑i:Fin d,(m.ofLp i)•A4 i (1:J):=by ext j;simp[m,Bv,D5,Dw]
      conv_lhs=>rw[gs]
      simp[Ts,Mw,Bw,m,sq]
     have ha:‖m‖^2=∑i:Fin d,‖fderiv J (b R) x (A4 i 1)‖^2:=Co m;have hd:∑i:Fin d,‖fderiv J (b R) x (A4 i 1)‖^2=fderiv J (b R) x m:=by rw[w1];congr 1;ext i;rw[Bb,Hu]
     by_cases w9:‖m‖=0
     · rw[<- ha,w9];simp
     · have wh:=F1 (fderiv J (b R) x) m
       have wi:0≤fderiv J (b R) x m:=by rw[<- hd];exact Cl fun _ _=>Bl _
       rw[Bd wi,<-hd,<-ha] at wh;have gr:‖m‖≤‖fderiv J (b R) x‖:=by
        have gc:0<‖m‖:=Hn (Bs _) (Pj w9);nlinarith
       rw[<- ha];exact Fb (Bs _) gr 2
    calc
     ∑i:Fin d,‖(T1 x).ofLp i‖^2=(∑i:Fin d,‖fderiv J (b R) x (A4 i 1)‖^2)*‖g x‖^2:=by rw[Ge];congr 1;ext i;simp[T1,G0]
     _ ≤ ‖fderiv J (b R) x‖^2*‖g x‖^2:=Bi hz (Bl _)
     _ ≤ (R⁻¹*q)^2*‖g x‖^2:=Bi (Fb (Bs _) (g3 x) 2) (Bl _)
     _ = ((R⁻¹*q)*‖g x‖)^2:=by ring
   nlinarith [Bs (T1 x),mul_nonneg (mul_nonneg (inv_nonneg.mpr k.le) t) (Bs (g x))]
  have gw:Ah T1:=by
   have h1:Ah (fun x=>fun i:Fin d=>fderiv J (b R) x (A4 i 1)*g x):=continuous_pi fun i=>(((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (l.continuous_fderiv (by simp))).mul h8.continuous
   exact (EuclideanSpace.equiv (Fin d) J).symm.continuous.comp h1
  have gm:eLpNorm T1 2 volume≤ofReal (δ/4):=by
   calc
    eLpNorm T1 2 volume≤eLpNorm (fun x=>(R⁻¹*q)*‖g x‖) 2 volume:=by
     refine He (B4 fun x=>?_)
     rw[Bd (mul_nonneg (mul_nonneg (inv_nonneg.mpr k.le) t) (Bs _))];exact g0 x
    _ = ofReal (R⁻¹*q)*eLpNorm g 2 volume:=by
     have hc:(fun x=>(R⁻¹*q)*‖g x‖)=(R⁻¹*q)•(fun x=>‖g x‖):=rfl;rw[hc,I4,Ep,<-B9,Bd (mul_nonneg (inv_nonneg.mpr k.le) t)]
    _ ≤ ofReal (R⁻¹*q)*eLpNorm u.1 2 volume:=Ca (Zc a e).2 _
    _ ≤ ofReal (δ/4):=by
     rw[<- Dy e.eLpNorm_lt_top.ne,<-Bp (mul_nonneg (inv_nonneg.mpr k.le) t)];refine B7 ?_;have gf:R⁻¹*q*g2≤R⁻¹*(q*(g2+1)):=by
      rw[Cy];exact B5 (by nlinarith) (inv_nonneg.mpr k.le)
     exact gf.trans hN3.le
  have hg:Ac T2 volume:=by
   have gi:Ah (fun x:O d=>A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x):=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
    (continuous_pi fun i=>(X9 a ((h4 i).locallyIntegrable (by norm_num))).continuous)
   exact l.continuous.aestronglyMeasurable.smul
    (gi.aestronglyMeasurable.sub h5.aestronglyMeasurable)
  have gl:eLpNorm T2 2 volume≤ofReal (δ/4):=by
   have ga:∀x:O d,‖T2 x‖≤∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖:=by
    intro x
    calc
     ‖T2 x‖=|b R x| * ‖(A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x‖:=by rw[G1,Bb]
     _ ≤ 1*‖(A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x‖:=Bi (by rw[D9 (h3 x)];exact w x) (Bs _)
     _ = ‖(A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x‖:=Fi _
     _ ≤ ∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖:=by
      have wg:‖(A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x‖^2≤(∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖)^2:=by
       rw[Co];exact L5 (fun i _=>Bs _)
      nlinarith [Bs ((A5 fun i:Fin d=>mol d ε a (fun y=>u.2 y i) x)-u.2 x),Cl (s:=Ad) (fun i _=>Bs (mol d ε a (fun y=>u.2 y i) x-u.2 x i))]
   have g8:eLpNorm (fun x:O d=>∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖)
    2 volume≤∑i:Fin d,eLpNorm (fun x=>‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖) 2 volume:=by
    have h:=eLpNorm_sum_le (p:=2) (s:=Ad)
     (f:=fun (i:Fin d) (x:O d)=>‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖)
     (fun i _=>(((Zc a (h4 i)).1.sub (h4 i)).aestronglyMeasurable).norm)
     (by norm_num)
    have gu:(∑i:Fin d,fun x:O d=>‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖)=(fun x:O d=>∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖):=by ext x;simp[H6]
    rwa [gu] at h
   calc
    eLpNorm T2 2 volume≤eLpNorm (fun x:O d=>∑i:Fin d,‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖) 2 volume:=by
     refine He (B4 fun x=>?_)
     rw[Bd (Cl fun _ _=>Bs _)];exact ga x
    _ ≤ ∑i:Fin d,eLpNorm (fun x=>‖mol d ε a (fun y=>u.2 y i) x-u.2 x i‖) 2 volume:=g8
    _ = ∑i:Fin d,eLpNorm (fun x=>mol d ε a (fun y=>u.2 y i) x-u.2 x i) 2 volume:=by congr 1;ext i;exact Ep _
    _ ≤ ∑_i:Fin d,ofReal η:=C5 fun i _=>hεi i ε a (g4 i)
    _ = ofReal ((d:J)*η):=by rw[Fk,Dm,Di,H1,Bp (De d),Ld]
    _ ≤ ofReal (δ/4):=by
     refine B7 ?_
     calc
      (d:J)*η≤(d:J)*((δ/4)/((d:J)+1)):=B5 hq (De d)
      _ ≤ ((d:J)+1)*((δ/4)/((d:J)+1)):=Bi (by linarith) (by positivity)
      _ = δ/4:=by field_simp
  have he:Ac T3 volume:=((continuous_const.sub l.continuous).aestronglyMeasurable.smul h5.aestronglyMeasurable).neg;have gk:eLpNorm T3 2 volume≤ofReal (δ/4):=by
   have ge:T3=-(fun x:O d=>(1-b R x)•u.2 x):=rfl;rw[ge,Ic];exact we
  calc
   eLpNorm (T1+(T2+T3)) 2 volume≤eLpNorm T1 2 volume+eLpNorm (T2+T3) 2 volume:=D4 gw.aestronglyMeasurable (hg.add he) (by norm_num)
   _ ≤ eLpNorm T1 2 volume+(eLpNorm T2 2 volume+eLpNorm T3 2 volume):=Cj le_rfl (D4 hg he (by norm_num))
   _ ≤ ofReal (δ/4)+(ofReal (δ/4)+ofReal (δ/4)):=Cj gm (Cj gl gk)
   _ ≤ ofReal δ:=by
    rw[<- Cx z.le z.le,<-Cx z.le (by positivity)]
    exact B7 (by linarith)
 exact⟨v,gq,g6,gp,go⟩
theorem Qy {d:ℕ} (hd:3≤d) {u:Ab d}
 (hu:A9 univ u) :
 (∫⁻ x:O d,‖u.1 x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal ((2*(d:J)-2)/((d:J)-2))*(∫⁻ x:O d,‖u.2 x‖ₑ^(2:J))^((1:J)/2):=by
 have h8:(3:J)≤(d:J):=by exact_mod_cast hd
 have h9:0<(d:J)-2:=by linarith
 have b:0<2*(d:J)/((d:J)-2):=by positivity
 let a:J:=2*(d:J)/((d:J)-2)
 have y:Ae u.1 2 volume:=by simpa [B8] using hu.1
 have l:Ae u.2 2 volume:=by simpa [B8] using hu.2.1
 have ha:∀n:ℕ,∃v:O d->J,Ak v/\Al v/\eLpNorm (fun x=>v x-u.1 x) 2 volume≤ofReal (1/((n:J)+1))/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J v x (A4 i 1))-u.2 x)
  2 volume≤ofReal (1/((n:J)+1)) :=
  fun n=>Y9 hu (1/((n:J)+1)) (by positivity)
 choose v hv_cd hv_supp hv1 hv2 using ha
 have f:Tendsto (fun n:ℕ=>eLpNorm (v n-u.1) 2 volume) atTop (𝓝 0):=by
  refine Oc tendsto_const_nhds
   (show Tendsto (fun n:ℕ=>ofReal (1/((n:J)+1))) atTop (𝓝 0) by
    rw[<- H0];exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
     (Bz (𝕜:=J)))
   (fun _=>Ly) (fun n=>hv1 n)
 have h5:TendstoInMeasure volume v atTop u.1:=P6 (by norm_num)
  (fun n=>(hv_cd n).continuous.aestronglyMeasurable) y.aestronglyMeasurable f
 obtain⟨ns,p,z⟩:=h5.exists_seq_tendsto_ae;have e:∀n (x:O d),‖fderiv J (v n) x‖≤‖A5 fun i:Fin d=>fderiv J (v n) x (A4 i 1)‖:=by
  intro n x;refine It _ (Bs _) fun w=>?_;have hw:w=∑i:Fin d,(w.ofLp i)•A4 i (1:J):=by ext j;simp[Bv,D5,Dw]
  conv_lhs=>rw[hw]
  simp only[Ts,Mw,Bw];have hb:=Ti Ad
   (fun i:Fin d=>|fderiv J (v n) x (A4 i 1)|) (fun i:Fin d=>|w.ofLp i|)
  calc
   ‖∑i:Fin d,w.ofLp i*fderiv J (v n) x (A4 i 1)‖≤∑i:Fin d,|fderiv J (v n) x (A4 i 1)| * |w.ofLp i|:=by
    rw[Bb];refine (Im _ _).trans (C5 fun i _=>?_);rw[Fw,Fa]
   _ ≤ √ (∑i:Fin d,|fderiv J (v n) x (A4 i 1)|^2)*√ (∑i:Fin d,|w.ofLp i|^2):=hb
   _ = ‖A5 fun i:Fin d=>fderiv J (v n) x (A4 i 1)‖*‖w‖:=by
    rw[Fx,Fx];simp[Bb]
 have c:∫⁻ x:O d,‖u.1 x‖ₑ^a≤liminf (fun k:ℕ=>∫⁻ x:O d,‖v (ns k) x‖ₑ^a) atTop:=by
  have h2:∀ᵐ x:O d,‖u.1 x‖ₑ^a=liminf (fun k:ℕ=>‖v (ns k) x‖ₑ^a) atTop:=by
   filter_upwards [z] with x hx
   have ht:Tendsto (fun k:ℕ=>‖v (ns k) x‖ₑ^a) atTop (𝓝 (‖u.1 x‖ₑ^a)):=((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_enorm.tendsto _ |>.comp hx));exact ht.liminf_eq.symm
  calc
   ∫⁻ x:O d,‖u.1 x‖ₑ^a=∫⁻ x:O d,liminf (fun k:ℕ=>‖v (ns k) x‖ₑ^a) atTop:=D6 h2
   _ ≤ liminf (fun k:ℕ=>∫⁻ x:O d,‖v (ns k) x‖ₑ^a) atTop:=Nb fun k=>((hv_cd (ns k)).continuous.measurable.enorm.pow_const a).aemeasurable
 have r:∀k:ℕ,(∫⁻ x:O d,‖v (ns k) x‖ₑ^a)^(((d:J)-2)/(2*(d:J)))≤ofReal ((2*(d:J)-2)/((d:J)-2))*(eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1))):=by
  intro k;let t:O d->O d:=fun x=>A5 fun i:Fin d=>fderiv J (v (ns k)) x (A4 i 1)
  have h0:Ah t:=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
   (continuous_pi fun i=>((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp ((hv_cd (ns k)).continuous_fderiv (by simp)))
  have h4:(∫⁻ x:O d,‖fderiv J (v (ns k)) x‖ₑ^(2:J))^((1:J)/2)≤eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1)):=by
   calc
    (∫⁻ x:O d,‖fderiv J (v (ns k)) x‖ₑ^(2:J))^((1:J)/2)≤(∫⁻ x:O d,‖t x‖ₑ^(2:J))^((1:J)/2):=by
     refine Bf (G3 fun x=>Bf ?_ (by positivity))
      (by positivity)
     rw[<- B9,<-B9];exact B7 (e (ns k) x)
    _ = eLpNorm t 2 volume:=by
     rw[B2 (by norm_num) (by norm_num)]
     simp only[Bg]
    _ = eLpNorm ((t-u.2)+u.2) 2 volume:=by congr 1;ext x;simp
    _ ≤ eLpNorm (t-u.2) 2 volume+eLpNorm u.2 2 volume:=D4 (h0.aestronglyMeasurable.sub l.aestronglyMeasurable)
     l.aestronglyMeasurable (by norm_num)
    _ ≤ ofReal (1/((ns k:J)+1))+eLpNorm u.2 2 volume:=Cj (hv2 (ns k)) le_rfl
    _ = eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1)):=Oj _ _
  exact (Qj hd (hv_cd (ns k)) (hv_supp (ns k))).trans (Ca h4 _)
 have q:Tendsto
  (fun k:ℕ=>(ofReal ((2*(d:J)-2)/((d:J)-2))*(eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1))))^a)
  atTop
  (𝓝 ((ofReal ((2*(d:J)-2)/((d:J)-2))*eLpNorm u.2 2 volume)^a)):=by
  have m:Tendsto (fun k:ℕ=>ofReal (1/((ns k:J)+1))) atTop (𝓝 0):=by
   rw[<- H0];exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Bz (𝕜:=J)).comp p.tendsto_atTop)
  have h6:Tendsto (fun k:ℕ=>eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1)))
   atTop (𝓝 (eLpNorm u.2 2 volume)):=by
   simpa using tendsto_const_nhds.add m
  have h7:Tendsto (fun k:ℕ=>ofReal ((2*(d:J)-2)/((d:J)-2))*(eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1))))
   atTop (𝓝 (ofReal ((2*(d:J)-2)/((d:J)-2))*eLpNorm u.2 2 volume)) :=
   Mm h6 (Hv Bo)
  exact (ENNReal.continuous_rpow_const.tendsto _).comp h7
 have s:∫⁻ x:O d,‖u.1 x‖ₑ^a≤(ofReal ((2*(d:J)-2)/((d:J)-2))*eLpNorm u.2 2 volume)^a:=by
  have h3:∀k:ℕ,∫⁻ x:O d,‖v (ns k) x‖ₑ^a≤(ofReal ((2*(d:J)-2)/((d:J)-2))*(eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1))))^a:=by
   intro k;have h1:=Bf (r k) b.le;rw[<- Bt] at h1;have g:(((d:J)-2)/(2*(d:J)))*a=1:=by dsimp only[a];field_simp
   rw[g,Ch] at h1;exact h1
  calc
   ∫⁻ x:O d,‖u.1 x‖ₑ^a≤liminf (fun k:ℕ=>∫⁻ x:O d,‖v (ns k) x‖ₑ^a) atTop:=c
   _ ≤ liminf (fun k:ℕ=>(ofReal ((2*(d:J)-2)/((d:J)-2))*(eLpNorm u.2 2 volume+ofReal (1/((ns k:J)+1))))^a) atTop:=Filter.liminf_le_liminf (B4 h3)
   _ = (ofReal ((2*(d:J)-2)/((d:J)-2))*eLpNorm u.2 2 volume)^a:=q.liminf_eq
 calc
  (∫⁻ x:O d,‖u.1 x‖ₑ^a)^(((d:J)-2)/(2*(d:J)))≤((ofReal ((2*(d:J)-2)/((d:J)-2))*eLpNorm u.2 2 volume)^a)^(((d:J)-2)/(2*(d:J))):=Bf s (by positivity)
  _ = ofReal ((2*(d:J)-2)/((d:J)-2))*(∫⁻ x:O d,‖u.2 x‖ₑ^(2:J))^((1:J)/2):=by
   rw[<- Bt];have g:a*(((d:J)-2)/(2*(d:J)))=1:=by dsimp only[a];field_simp
   rw[g,Ch,B2 (by norm_num) (by norm_num)]
   simp only[Bg]
lemma Wd (d:ℕ) (r:J):(r•Au J (O d)).det=r^d:=by
 change LinearMap.det (r•LinearMap.id (R:=J) (M:=O d))=r^d;rw[LinearMap.det_smul,LinearMap.det_id,F9,Mh]
lemma Yh {d:ℕ} (x₀:O d) {r:J} (hr:0<r)
 {s:Set (O d)} (hs:Aj s) (g:O d->Z) :
 ∫⁻ x in (fun y:O d=>x₀+r•y) '' s,g x=ofReal (r^d)*∫⁻ y in s,g (x₀+r•y):=by
 have e:∀y∈s,HasFDerivWithinAt (fun z:O d=>x₀+r•z)
  (r•Au J (O d)) s y:=fun y _=>by
  have h1:HasFDerivAt (fun z:O d=>x₀+r•z) (r•Au J (O d)) y:=by
   change HasFDerivAt ((fun _:O d=>x₀)+r•id)
    (r•Au J (O d)) y
   simpa using (L9 x₀ y).add ((Gr y).const_smul r)
  exact h1.hasFDerivWithinAt
 have c:Set.InjOn (fun z:O d=>x₀+r•z) s:=fun a _ b _ hab=>Na (O d) hr.ne' (add_left_cancel hab);rw[Ms volume hs e c g];simp only[Wd,G8 (M3 hr d)];rw[Ig _ _ Bo]
lemma X7 {d:ℕ} (x₀:O d) {r:J} (hr:0<r)
 {s:Set (O d)} (hs:Aj s) (g:O d->J) :
 ∫ x in (fun y:O d=>x₀+r•y) '' s,g x=(r^d)*∫ y in s,g (x₀+r•y):=by
 have e:∀y∈s,HasFDerivWithinAt (fun z:O d=>x₀+r•z)
  (r•Au J (O d)) s y:=fun y _=>by
  have h1:HasFDerivAt (fun z:O d=>x₀+r•z) (r•Au J (O d)) y:=by
   change HasFDerivAt ((fun _:O d=>x₀)+r•id)
    (r•Au J (O d)) y
   simpa using (L9 x₀ y).add ((Gr y).const_smul r)
  exact h1.hasFDerivWithinAt
 have c:Set.InjOn (fun z:O d=>x₀+r•z) s:=fun a _ b _ hab=>Na (O d) hr.ne' (add_left_cancel hab);rw[integral_image_eq_integral_abs_det_fderiv_smul volume hs e c g];simp only[Wd,G8 (M3 hr d),Bw,integral_const_mul]
lemma Xf {d:ℕ} (x₀:O d) {r R:J} (hr:0<r):(fun y:O d=>x₀+r•y) '' A6 (0:O d) R=A6 x₀ (r*R):=by
 ext x
 constructor
 · rintro ⟨y,hy,rfl⟩
   dsimp only;rw[C4,H2,Hl,G1,Bd hr.le];rw[C4,Bn] at hy;exact Ew hy hr
 · intro hx
   refine⟨r⁻¹•(x-x₀),?_,?_⟩
   · rw[C4,Bn,G1,Bd (inv_nonneg.mpr hr.le)]
     rw[C4,H2] at hx;rwa [Tj hr]
   · simp[smul_smul,mul_inv_cancel₀ hr.ne']
lemma Yu {d:ℕ} (x₀:O d) {r:J} (hr:0<r):(fun y:O d=>x₀+r•y) '' (univ:Set (O d))=univ:=by
 ext x;simp only[Set.mem_image,Pp,Tu,iff_true]
 exact⟨r⁻¹•(x-x₀),by simp[smul_smul,mul_inv_cancel₀ hr.ne']⟩
noncomputable def Ze {d:ℕ} (x₀:O d) (r:J):Ab d →ₗ[J] Ab d where
 toFun u:=(fun y=>u.1 (x₀+r•y),fun y=>r•u.2 (x₀+r•y))
 map_add' u v:=by ext y <;> simp[smul_add]
 map_smul' c u:=by ext y <;> simp[smul_smul,Fa]
lemma Y0 {d:ℕ} {E:Type} [NormedAddCommGroup E] [NormedSpace J E]
 (x₀:O d) {r:J} (hr:0<r) {s:Set (O d)} (hs:Aj s)
 {f:O d->E} (hf:Ae f 2 (volume.restrict ((fun y=>x₀+r•y) '' s))) :
 Ae (fun y=>f (x₀+r•y)) 2 (volume.restrict s)/\eLpNorm (fun y=>f (x₀+r•y)) 2 (volume.restrict s)=ofReal (r^(-(d:J)/2))*eLpNorm f 2 (volume.restrict ((fun y=>x₀+r•y) '' s)):=by
 let T:O d->O d:=fun y=>x₀+r•y
 have a:Ah T:=continuous_const.add (Oe r);have k:∫⁻ x in T '' s,‖f x‖ₑ^(2:J)=ofReal (r^d)*∫⁻ y in s,‖f (T y)‖ₑ^(2:J):=Yh x₀ hr hs (fun x=>‖f x‖ₑ^(2:J));have n:∫⁻ y in s,‖f (T y)‖ₑ^(2:J)=ofReal ((r^d)⁻¹)*∫⁻ x in T '' s,‖f x‖ₑ^(2:J):=by rw[k,<-Cy,<-Bp (inv_nonneg.mpr (M3 hr d).le),Gy (M3 hr d).ne',Dx,Fi]
 have e:eLpNorm (fun y=>f (T y)) 2 (o s)=ofReal (r^(-(d:J)/2))*eLpNorm f 2 (o (T '' s)):=by
  rw[B2 (by norm_num) (by norm_num),
   B2 (by norm_num) (by norm_num)]
  simp only[Bg];rw[n,Bq _ _ (by positivity)]
  congr 1
  rw[B0 (inv_nonneg.mpr (M3 hr d).le) (by positivity)]
  congr 1
  rw[<- Bu,<-Iq hr.le,<-C7 hr.le];congr 1;ring
 have j:Ac (fun y=>f (T y)) (o s):=by
  have m:Measure.QuasiMeasurePreserving T (o s) (o (T '' s)):=by
   refine⟨a.measurable,T5 fun t ht b=>?_⟩
   rw[Pz a.measurable ht,Ds (a.measurable ht)];rw[Ds ht] at b;have l:T '' (T ⁻¹' t∩s)⊆t∩T '' s:=by rintro _ ⟨y,⟨hyt,hys⟩,rfl⟩;exact⟨hyt,⟨y,hys,rfl⟩⟩
   have q:volume (T '' (T ⁻¹' t∩s))=0:=Pr l b;have g:Aj (T ⁻¹' t∩s):=(a.measurable ht).inter hs;have c:=Yh x₀ hr g (fun _=>(1:Z));simp only[lintegral_one,C8] at c;rw[q] at c;have p:ofReal (r^d)≠0:=(ENNReal.ofReal_pos.mpr (M3 hr d)).ne';exact (mul_eq_zero.mp c.symm).resolve_left p
  exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving m
 refine⟨⟨j,?_⟩,e⟩
 rw[e];exact G9 ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
lemma Yb {d:ℕ} (x₀:O d) {r:J} (hr:0<r)
 {s:Set (O d)} (hs:Aj s) {u:Ab d}
 (hu:A9 ((fun y=>x₀+r•y) '' s) u) :
 A9 s (Ze x₀ r u):=by
 let T:O d->O d:=fun y=>x₀+r•y
 let a:O d->O d:=fun x=>r⁻¹•(x-x₀)
 have h1:=(Y0 x₀ hr hs hu.1).1;have w:=(Y0 x₀ hr hs hu.2.1).1;have h2:Ae (fun y=>r•u.2 (T y)) 2 (o s):=w.const_smul r;refine⟨h1,h2,fun φ j c m i=>?_⟩;let ψ:O d->J:=fun x=>φ (a x)
 have e:Ak a:=(r⁻¹•Au J (O d)).contDiff.comp (contDiff_id.sub contDiff_const);have q:Ak ψ:=j.comp e;have h4:Ah T:=continuous_const.add (Oe r);have ha:Ah a:=e.continuous;have p:∀x,T (a x)=x:=fun x=>by simp[T,a,smul_smul,mul_inv_cancel₀ hr.ne']
 have f:∀y,a (T y)=y:=fun y=>by simp[T,a,smul_smul,Gy hr.ne']
 have b:tsupport ψ⊆T '' tsupport φ:=by
  have n:IsClosed (T '' tsupport φ):=(c.image h4).isClosed;refine closure_minimal ?_ n;intro x hx;refine⟨a x,subset_tsupport φ hx,p x⟩
 have k:Al ψ:=Ck (c.image h4)
  ((subset_tsupport ψ).trans b)
 have l:tsupport ψ⊆T '' s:=b.trans (Set.image_mono m);have g:∀y:O d,fderiv J ψ (T y) (A4 i 1)=r⁻¹*fderiv J φ y (A4 i 1):=by
  intro y;have h8:HasFDerivAt a (r⁻¹•Au J (O d)) (T y):=by
   have h6:HasFDerivAt (fun x:O d=>x-x₀) (Au J (O d)) (T y):=by
    change HasFDerivAt (id-fun _:O d=>x₀) (Au J (O d)) (T y);simpa using (Gr (T y)).sub (L9 x₀ (T y))
   exact h6.const_smul r⁻¹
  have t:HasFDerivAt φ (fderiv J φ (a (T y))) (a (T y)):=(j.differentiable (by simp) _).hasFDerivAt
  have h5:=t.comp (T y) h8;change fderiv J (φ ∘ a) (T y) (A4 i 1)=_;rw[h5.fderiv];simp[f]
 have h0:=hu.2.2 ψ q k l i;have hL:=X7 x₀ hr hs (fun x=>u.1 x*fderiv J ψ x (A4 i 1));have hR:=X7 x₀ hr hs (fun x=>u.2 x i*ψ x);rw[hL,hR] at h0;have hc:∫ y in s,u.1 (T y)*fderiv J ψ (T y) (A4 i 1)=r⁻¹*∫ y in s,u.1 (T y)*fderiv J φ y (A4 i 1):=by
  rw[<- integral_const_mul];refine Da hs fun y _=>by rw[g y];ring
 have hb:∫ y in s,u.2 (T y) i*ψ (T y)=∫ y in s,u.2 (T y) i*φ y:=Da hs fun y _=>by simp[ψ,f]
 rw[hc,hb] at h0;have h7:∫ y in s,(r•u.2 (T y)).ofLp i*φ y=r*∫ y in s,u.2 (T y) i*φ y:=by
  rw[<- integral_const_mul];refine Da hs fun y _=>by simp[Cg,Bw,Cy]
 rw[show (Ze x₀ r u).1=fun y=>u.1 (T y) from rfl,show (Ze x₀ r u).2=fun y=>r•u.2 (T y) from rfl,h7];have v:r^d≠0:=(M3 hr d).ne';have h9:r⁻¹*∫ y in s,u.1 (T y)*fderiv J φ y (A4 i 1)=-(∫ y in s,u.2 (T y) i*φ y):=by
  have:=mul_left_cancel₀ v (by linarith:r^d*(r⁻¹*∫ y in s,u.1 (T y)*fderiv J φ y (A4 i 1)) =
   r^d*(-(∫ y in s,u.2 (T y) i*φ y)))
  exact this
 have h3:=Mx (fun z=>r*z) h9;simp only[<- Cy,mul_inv_cancel₀ hr.ne',Fi,mul_neg] at h3;exact h3
lemma Xa {d:ℕ} (x₀:O d) {r:J} (hr:0<r)
 {s:Set (O d)} (hs:Aj s) {u:Ab d}
 (hu:A9 ((fun y=>x₀+r•y) '' s) u) :
 sobolevNorm s (Ze x₀ r u)≤ max 1 r*r^(-(d:J)/2)*sobolevNorm ((fun y=>x₀+r•y) '' s) u:=by
 have h1:=Y0 x₀ hr hs hu.1;have h2:=Y0 x₀ hr hs hu.2.1;have c:lpNorm (Ze x₀ r u).1 2 (o s)=r^(-(d:J)/2)*lpNorm u.1 2 (o ((fun y=>x₀+r•y) '' s)):=by
  change lpNorm (fun y=>u.1 (x₀+r•y)) 2 (o s)=_;rw[Z0 h1.1.aestronglyMeasurable,Z0 hu.1.aestronglyMeasurable,h1.2,Dq,Be (Bc hr.le _)]
 have b:lpNorm (Ze x₀ r u).2 2 (o s)=r*r^(-(d:J)/2)*lpNorm u.2 2 (o ((fun y=>x₀+r•y) '' s)):=by
  have e:eLpNorm (Ze x₀ r u).2 2 (o s)=ofReal r*eLpNorm (fun y=>u.2 (x₀+r•y)) 2 (o s):=by
   have h:(Ze x₀ r u).2=r•(fun y=>u.2 (x₀+r•y)):=rfl;rw[h,I4,<-B9,Bd hr.le]
  change lpNorm (r•fun y=>u.2 (x₀+r•y)) 2 (o s)=_;rw[Z0 (h2.1.const_smul r).aestronglyMeasurable,Z0 hu.2.1.aestronglyMeasurable];change (eLpNorm (Ze x₀ r u).2 2 (o s)).toReal=_;rw[e,h2.2,Dq,Dq,Be hr.le,Be (Bc hr.le _),Cy]
 unfold sobolevNorm;rw[c,b];have a:0≤ max 1 r*r^(-(d:J)/2):=mul_nonneg (Ip Fl (C9 1 r)) (Bc hr.le _);rw[<- G4 a,<-Ln (Bl _)];refine Du ?_;have g:(r^(-(d:J)/2))^2≤(max 1 r*r^(-(d:J)/2))^2:=by
  rw[G0];exact N0 (Bl _) (by nlinarith [C9 1 r])
 have f:(r*r^(-(d:J)/2))^2≤(max 1 r*r^(-(d:J)/2))^2:=by
  rw[G0,G0];exact Bi
   (Fb hr.le (le_max_right 1 r) 2) (Bl _)
 nlinarith [Bl (lpNorm u.1 2 (o ((fun y=>x₀+r•y) '' s))),Bl (lpNorm u.2 2 (o ((fun y=>x₀+r•y) '' s)))]
lemma X8 {d:ℕ} {E:Type} [NormedAddCommGroup E] [NormedSpace J E]
 {w:O d->E} (hw:Ae w 2 volume) :
 ∀ δ:J,0<δ->∃ ρ:J,0<ρ/\ρ<1/2/\∀lam:J,|lam-1|<ρ->eLpNorm (fun x=>w (lam•x)-w x) 2 volume≤ofReal δ:=by
 intro δ hδ;have hr:0<δ/4:=by positivity
 let c:J:=(2:J)^((d:J)/2)
 have r:0<c:=by positivity
 let η:J:=(δ/3)/(c+1)
 have g:0<η:=div_pos (by positivity) (by positivity)
 obtain⟨ψ,k,l,t,b⟩:=hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num:(2:ENNReal)≠⊤)
  (ENNReal.ofReal_pos.mpr g).ne'
 obtain⟨R,hR⟩:=k.isBounded.subset_ball (0:O d);let R':J:=max R 0+1
 let B:Set (O d):=A7 (0:O d) (2*R')
 have h9:volume B<⊤:=(Bh _ _).measure_lt_top;have hk:0≤(volume B).toReal:=Dh;let τ:J:=(δ/3)/√ ((volume B).toReal+1)
 have e:0<τ:=div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
 have q:=k.uniformContinuous_of_continuous t;rw[Tm] at q;obtain⟨γ,v,hn⟩:=q τ e;let ρ:J:=min (1/4) (γ/(2*R'+1))
 have u:0<ρ:=lt_min (by norm_num) (div_pos v (by dsimp only[R'];positivity))
 have h5:ρ<1/2:=(Db _ _).trans_lt (by norm_num)
 refine⟨ρ,u,h5,fun lam ha=>?_⟩
 have hj:1/2<lam:=by
  have h1 : |lam-1|<1/4:=ha.trans_le (Db _ _);linarith [(abs_lt.mp h1).1]
 have a:0<lam:=by linarith
 have n : |lam-1| * (2*R')<γ:=by
  have h1 : |lam-1|<γ/(2*R'+1):=ha.trans_le (min_le_right _ _);have hg:0<2*R'+1:=by dsimp only[R'];positivity
  have h2 : |lam-1| * (2*R'+1)<γ:=(N7 hg).mp h1;nlinarith [C6 (lam-1)]
 have j:∀ {f:O d->E},Ae f 2 volume->Ae (fun x=>f (lam•x)) 2 volume/\eLpNorm (fun x=>f (lam•x)) 2 volume≤ofReal c*eLpNorm f 2 volume:=by
  intro f hf;have ho:Ae f 2 (volume.restrict ((fun y:O d=>(0:O d)+lam•y) '' univ)):=by
   rw[Yu (0:O d) a,B8];exact hf
  have m:=Y0 (0:O d) a MeasurableSet.univ ho;rw[Yu (0:O d) a,B8] at m;simp only[I9] at m;refine⟨m.1,?_⟩;rw[m.2];refine Fg (B7 ?_) _;have h1:lam^(-(d:J)/2)=(lam⁻¹)^((d:J)/2):=by rw[P3 a.le,<-Iq a.le];congr 1;ring
  rw[h1];exact Fo (inv_nonneg.mpr a.le)
   (by rw[inv_le_iff_one_le_mul₀ a];linarith) (by positivity)
 have h4:∀x:O d,‖ψ (lam•x)-ψ x‖≤B.indicator (fun _=>τ) x:=by
  intro x;by_cases h6:x∈B
  · rw[Ba h6]
    have h8:‖x‖≤2*R':=by simpa [B,Metric.mem_closedBall,Bn] using h6
    have hd:dist (lam•x) x<γ:=by
     rw[H2,show lam•x-x=(lam-1)•x by rw[sub_smul,Tv],G1,Bb]
     exact (B5 h8 (C6 _)).trans_lt n
    have hi:=hn hd;rw[H2] at hi;exact hi.le
  · rw[B6 h6]
    have hgt:2*R'<‖x‖:=by simpa [B,Metric.mem_closedBall,Bn] using h6
    have he:ψ x=0:=by
     by_contra hc
     have hm:x∈A6 (0:O d) R:=hR (subset_tsupport _ hc);rw[C4,Bn] at hm;have:R<2*R':=by dsimp only[R'];linarith [C9 R 0,le_max_right R 0]
     linarith
    have hb:ψ (lam•x)=0:=by
     by_contra hc
     have hm:lam•x∈A6 (0:O d) R:=hR (subset_tsupport _ hc);rw[C4,Bn,G1,Bd a.le] at hm;have:R<lam*‖x‖:=by
      have hl:0≤R':=by dsimp only[R'];linarith [le_max_right R 0]
      have:R'<lam*‖x‖:=by nlinarith
      dsimp only[R'] at this;linarith [C9 R 0]
     linarith
    simp[he,hb]
 have s:eLpNorm (fun x=>ψ (lam•x)-ψ x) 2 volume≤ofReal (δ/3):=by
  calc
   eLpNorm (fun x=>ψ (lam•x)-ψ x) 2 volume≤eLpNorm (B.indicator (fun _=>τ)) 2 volume:=by
    refine He (B4 fun x=>?_)
    rw[Bd (Gt (fun _ _=>e.le) x)];exact h4 x
   _ = ofReal τ*volume B^((1:J)/2):=by
    rw[Ej Ax (by norm_num) (by norm_num),
     <- B9,Bd e.le]
    simp[Bg,B]
   _ ≤ ofReal (δ/3):=by
    rw[<- Dy h9.ne,B0 hk (by norm_num:(0:J)≤1/2),
     <- Bp e.le]
    refine B7 ?_
    rw[<- D8];have h7:√ (volume B).toReal≤√ ((volume B).toReal+1):=Du (by linarith)
    dsimp only[τ];rw[Iy,L4 (Real.sqrt_pos.mpr (by linarith))]
    exact B5 h7 (by positivity)
 have z:(fun x=>w (lam•x)-w x)=(fun x=>(w-ψ) (lam•x))+((fun x=>ψ (lam•x)-ψ x)+(fun x=>ψ x-w x)):=by ext x;simp only[Pi.add_apply,Hz];abel
 rw[z];have p:=j (hw.sub b);have h0:=j b;have h1:eLpNorm (fun x=>(w-ψ) (lam•x)) 2 volume≤ofReal (c*η):=by
  calc
   eLpNorm (fun x=>(w-ψ) (lam•x)) 2 volume≤ofReal c*eLpNorm (w-ψ) 2 volume:=p.2
   _ ≤ ofReal c*ofReal η:=Ca l _
   _ = ofReal (c*η):=(Bp r.le).symm
 have h3:eLpNorm (fun x=>ψ x-w x) 2 volume≤ofReal η:=by
  have hh:(fun x=>ψ x-w x)=-(w-ψ):=by ext x;simp
  rw[hh,Ic];exact l
 have hq:c*η+η=δ/3:=by dsimp only[η];field_simp
 have hp:eLpNorm ((fun x=>ψ (lam•x)-ψ x)+(fun x=>ψ x-w x)) 2 volume≤ofReal (δ/3)+ofReal η:=(D4 (h0.1.sub b).aestronglyMeasurable (b.sub hw).aestronglyMeasurable (by norm_num)).trans (Cj s h3)
 calc
  eLpNorm ((fun x=>(w-ψ) (lam•x))+((fun x=>ψ (lam•x)-ψ x)+(fun x=>ψ x-w x))) 2 volume≤eLpNorm (fun x=>(w-ψ) (lam•x)) 2 volume+eLpNorm ((fun x=>ψ (lam•x)-ψ x)+(fun x=>ψ x-w x)) 2 volume:=D4 p.1.aestronglyMeasurable
   ((h0.1.sub b).add (b.sub hw)).aestronglyMeasurable (by norm_num)
  _ ≤ ofReal (c*η)+(ofReal (δ/3)+ofReal η):=Cj h1 hp
  _ = ofReal ((c*η+η)+δ/3):=by rw[<- add_assoc,Oj (ofReal (c*η)) (ofReal (δ/3)),add_assoc,<-Cx (mul_nonneg r.le g.le) g.le,Oj,<-Cx (by positivity) (by positivity)]
  _ ≤ ofReal δ:=by rw[hq];exact B7 (by linarith)
lemma Yz {d:ℕ} {u:Ab d}
 (hu:A9 (A6 (0:O d) 1) u) :
 ∀ δ:J,0<δ->∃w:O d->J,Ak w/\eLpNorm (fun x=>w x-u.1 x) 2 (volume.restrict (A6 (0:O d) 1))≤ofReal δ/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)
  2 (volume.restrict (A6 (0:O d) 1))≤ofReal δ:=by
 intro δ hδ;let B1:Set (O d):=A6 (0:O d) 1
 have hc:Aj B1:=Aw;have h3:Ae (B1.indicator u.1) 2 volume:=(Cr hc).mpr hu.1;have h2:Ae (B1.indicator u.2) 2 volume:=(Cr hc).mpr hu.2.1;have t:0<δ/4:=by positivity
 obtain⟨ga,he,gc,g3⟩:=X8 h3 (δ/4) t;obtain⟨g9,hd,gb,g2⟩:=X8 h2 (δ/4) t;let hl:J:=(eLpNorm u.2 2 (volume.restrict B1)).toReal
 let h0:J:=(δ/4)/(hl+1)
 have h1:0<h0:=div_pos t (by linarith [Dh (a:=eLpNorm u.2 2 (volume.restrict B1))])
 let ρ:J:=min (min ga g9) (min h0 (1/4))
 have hf:0<ρ:=lt_min (lt_min he hd) (lt_min h1 (by norm_num))
 let e:J:=1-ρ/2
 have h7:e<1:=by dsimp only[e];linarith
 have g1:1/2<e:=by
  have:ρ≤1/4:=(min_le_right _ _).trans (min_le_right _ _)
  dsimp only[e];linarith
 have g:0<e:=by linarith
 have z : |e-1|<ρ:=by
  rw[show e-1=-(ρ/2) by dsimp only[e];ring,Tt,G8 (Gz hf)]
  exact half_lt_self hf
 let B_big:Set (O d):=A6 (0:O d) e⁻¹
 have q:Aj B_big:=Aw;have gi:(fun y:O d=>(0:O d)+e•y) '' B_big=B1:=by rw[Xf (0:O d) g,mul_inv_cancel₀ g.ne']
 have hb:A9 B_big (Ze (0:O d) e u):=by
  refine Yb (0:O d) g q ?_
  rwa [gi]
 let j:O d->J:=B_big.indicator (Ze (0:O d) e u).1
 let b:O d->O d:=B_big.indicator (Ze (0:O d) e u).2
 have l:Ae j 2 volume:=(Cr q).mpr hb.1;have n:Ae b 2 volume:=(Cr q).mpr hb.2.1;have k:∀i:Fin d,Ae (fun x=>b x i) 2 volume:=fun i=>n.norm.mono'
  ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable n.aestronglyMeasurable)
  (B4 fun x=>Dj (b x) i)
 have hg:0 < min (δ/4) ((δ/4)/((d:J)+1)):=lt_min t (div_pos t (by positivity))
 let η:J:=min (δ/4) ((δ/4)/((d:J)+1))
 obtain⟨hq,hi,g4⟩:=Y7 l η hg;have hh:∀i:Fin d,∃ εi:J,0<εi/\∀ ε:J,(hε:0<ε)->ε<εi->eLpNorm (fun x=>mol d ε hε (fun y=>b y i) x-b x i) 2 volume≤ofReal η:=fun i=>Y7 (k i) η hg;choose εi hεi_pos hεi using hh;have ho:0<e⁻¹-1:=by rw[sub_pos,one_lt_inv₀ g];exact h7
 let Sε:Finset J:=insert (min hq (e⁻¹-1)) (Finset.univ.image εi)
 have h6:Sε.Nonempty:=Ex _ _;have h8:0<Sε.min' h6:=by
  rw[Finset.lt_min'_iff];intro r hr;rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact lt_min hi ho
  · rcases Finset.mem_image.mp hr' with ⟨i,_,rfl⟩
    exact hεi_pos i
 let ε:J:=(Sε.min' h6)/2
 have c:0<ε:=Gz h8;have m:ε<Sε.min' h6:=half_lt_self h8;have ht:ε<hq:=m.trans_le ((Md _ _ (Oa _ _)).trans (Db _ _));have g8:ε<e⁻¹-1:=m.trans_le ((Md _ _ (Oa _ _)).trans (min_le_right _ _));have hs:∀i:Fin d,ε<εi i:=fun i=>m.trans_le (Md _ _ (Ef (El _ (Bj i))));let w:O d->J:=mol d ε c j
 have ge:Ak w:=X9 c (l.locallyIntegrable (by norm_num))
 have h5:∀x∈B1,A7 x ε⊆B_big:=by
  intro x hx y hy;rw[C4,Bn] at hx ⊢;rw[Metric.mem_closedBall,H2] at hy
  calc
   ‖y‖=‖(y-x)+x‖:=by abel_nf
   _ ≤ ‖y-x‖+‖x‖:=Tg _ _
   _ < ε+1:=by linarith
   _ < e⁻¹:=by linarith
 have hj:∀x∈B1,∀i:Fin d,fderiv J w x (A4 i 1)=mol d ε c (fun y=>b y i) x:=by
  intro x hx i;have gj:=Ws q hb c (x:=x) (h5 x hx) i;have g0:B_big.indicator (fun y=>(Ze 0 e u).2 y i)=fun y=>b y i:=by ext y;by_cases hy:y∈B_big <;> simp[b,hy]
  rwa [g0] at gj
 have v:B1⊆B_big:=fun x hx=>h5 x hx (Metric.mem_closedBall_self c.le);have hn:eLpNorm (fun x=>w x-u.1 x) 2 (volume.restrict B1)≤ofReal δ:=by
  have hw:(fun x=>w x-u.1 x) =ᵐ[volume.restrict B1]
   (fun x=>(w x-j x)+(B1.indicator u.1 (e•x)-B1.indicator u.1 x)):=by
   filter_upwards [Dd hc] with x hx
   have gd:x∈B_big:=v hx;have hk:e•x∈B1:=by
    rw[C4,Bn] at hx ⊢;rw[G1,Bd g.le];nlinarith
   simp[j,Ze,hx,gd,hk]
  rw[Lh hw];have gh:Ae (fun x=>w x-j x) 2 (volume.restrict B1):=((Zc c l).1.sub l).restrict B1;have gg:Ae (fun x=>B1.indicator u.1 (e•x)-B1.indicator u.1 x) 2 (volume.restrict B1):=by
   have gf:Ae (fun x=>B1.indicator u.1 (e•x)) 2 volume:=by
    have h':Ae (B1.indicator u.1) 2
     (volume.restrict ((fun y:O d=>(0:O d)+e•y) '' univ)):=by
     rw[Yu (0:O d) g,B8];exact h3
    have h4:=(Y0 (0:O d) g MeasurableSet.univ h').1;rw[B8] at h4;simpa only[I9] using h4
   exact (gf.sub h3).restrict B1
  have hA:eLpNorm (fun x=>w x-j x) 2 (volume.restrict B1)≤ofReal (δ/4):=by
   calc
    eLpNorm (fun x=>w x-j x) 2 (volume.restrict B1)≤eLpNorm (fun x=>w x-j x) 2 volume:=Df _ Cc
    _ ≤ ofReal η:=g4 ε c ht
    _ ≤ ofReal (δ/4):=B7 (Db _ _)
  have hB:eLpNorm (fun x=>B1.indicator u.1 (e•x)-B1.indicator u.1 x) 2 (volume.restrict B1)≤ofReal (δ/4):=(Df _ Cc).trans
   (g3 e (z.trans_le ((Db _ _).trans (Db _ _))))
  calc
   eLpNorm (fun x=>(w x-j x)+(B1.indicator u.1 (e•x)-B1.indicator u.1 x)) 2 (volume.restrict B1)≤eLpNorm (fun x=>w x-j x) 2 (volume.restrict B1)+eLpNorm (fun x=>B1.indicator u.1 (e•x)-B1.indicator u.1 x) 2 (volume.restrict B1):=D4 gh.aestronglyMeasurable gg.aestronglyMeasurable (by norm_num)
   _ ≤ ofReal (δ/4)+ofReal (δ/4):=Cj hA hB
   _ ≤ ofReal δ:=by rw[<- Cx t.le t.le];exact B7 (by linarith)
 have hm:eLpNorm
  (fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)
  2 (volume.restrict B1)≤ofReal δ:=by
  let A1:O d->O d:=fun x=>(A5 fun i:Fin d=>mol d ε c (fun y=>b y i) x)-b x
  let A2:O d->O d:=fun x=>e•(B1.indicator u.2 (e•x)-B1.indicator u.2 x)
  let A3:O d->O d:=fun x=>(e-1)•u.2 x
  have hw:(fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)
   =ᵐ[volume.restrict B1] (fun x=>A1 x+(A2 x+A3 x)):=by
   filter_upwards [Dd hc] with x hx
   have gd:x∈B_big:=v hx;have hk:e•x∈B1:=by
    rw[C4,Bn] at hx ⊢;rw[G1,Bd g.le];nlinarith
   ext i
   simp only[A1,A2,A3,b,Ze,hx,gd,hk,Ba,hj x hx,D2,Iv,Cg,Pi.add_apply,Hz,Ct,Bw,I9,Mz,P5];ring
  rw[Lh hw];have hp:Ac A1 (volume.restrict B1):=by
   have gm:Ah (fun x:O d=>A5 fun i:Fin d=>mol d ε c (fun y=>b y i) x):=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
    (continuous_pi fun i=>(X9 c ((k i).locallyIntegrable (by norm_num))).continuous)
   exact (gm.aestronglyMeasurable.sub n.aestronglyMeasurable).restrict
  have ha:Ac A2 (volume.restrict B1):=by
   have gf:Ae (fun x=>B1.indicator u.2 (e•x)) 2 volume:=by
    have h':Ae (B1.indicator u.2) 2
     (volume.restrict ((fun y:O d=>(0:O d)+e•y) '' univ)):=by
     rw[Yu (0:O d) g,B8];exact h2
    have h4:=(Y0 (0:O d) g MeasurableSet.univ h').1;rw[B8] at h4;simpa only[I9] using h4
   exact ((gf.sub h2).const_smul e).aestronglyMeasurable.restrict
  have h9:Ac A3 (volume.restrict B1):=(hu.2.1.const_smul (e-1)).aestronglyMeasurable;have g7:eLpNorm A1 2 (volume.restrict B1)≤ofReal (δ/4):=by
   have gk:∀x:O d,‖A1 x‖≤∑i:Fin d,‖mol d ε c (fun y=>b y i) x-b x i‖:=by
    intro x;have hsq:‖A1 x‖^2≤(∑i:Fin d,‖mol d ε c (fun y=>b y i) x-b x i‖)^2:=by
     rw[Co];exact L5 (fun i _=>Bs _)
    nlinarith [Bs (A1 x),Cl (s:=Ad) (fun i _=>Bs (mol d ε c (fun y=>b y i) x-b x i))]
   have hv:eLpNorm (fun x:O d=>∑i:Fin d,‖mol d ε c (fun y=>b y i) x-b x i‖)
    2 volume≤∑i:Fin d,eLpNorm (fun x=>‖mol d ε c (fun y=>b y i) x-b x i‖) 2 volume:=by
    have h:=eLpNorm_sum_le (p:=2) (s:=Ad)
     (f:=fun (i:Fin d) (x:O d)=>‖mol d ε c (fun y=>b y i) x-b x i‖)
     (fun i _=>(((Zc c (k i)).1.sub (k i)).aestronglyMeasurable).norm)
     (by norm_num)
    have gn:(∑i:Fin d,fun x:O d=>‖mol d ε c (fun y=>b y i) x-b x i‖)=(fun x:O d=>∑i:Fin d,‖mol d ε c (fun y=>b y i) x-b x i‖):=by ext x;simp[H6]
    rwa [gn] at h
   calc
    eLpNorm A1 2 (volume.restrict B1)≤eLpNorm A1 2 volume:=Df _ Cc
    _ ≤ eLpNorm (fun x:O d=>∑i:Fin d,‖mol d ε c (fun y=>b y i) x-b x i‖) 2 volume:=by
     refine He (B4 fun x=>?_)
     rw[Bd (Cl fun _ _=>Bs _)];exact gk x
    _ ≤ ∑i:Fin d,eLpNorm (fun x=>‖mol d ε c (fun y=>b y i) x-b x i‖) 2 volume:=hv
    _ = ∑i:Fin d,eLpNorm (fun x=>mol d ε c (fun y=>b y i) x-b x i) 2 volume:=by congr 1;ext i;exact Ep _
    _ ≤ ∑_i:Fin d,ofReal η:=C5 fun i _=>hεi i ε c (hs i)
    _ = ofReal ((d:J)*η):=by rw[Fk,Dm,Di,H1,Bp (De d),Ld]
    _ ≤ ofReal (δ/4):=by
     refine B7 ?_
     calc
      (d:J)*η≤(d:J)*((δ/4)/((d:J)+1)):=B5 (min_le_right _ _) (De d)
      _ ≤ ((d:J)+1)*((δ/4)/((d:J)+1)):=Bi (by linarith) (by positivity)
      _ = δ/4:=by field_simp
  have g6:eLpNorm A2 2 (volume.restrict B1)≤ofReal (δ/4):=by
   calc
    eLpNorm A2 2 (volume.restrict B1)≤eLpNorm A2 2 volume:=Df _ Cc
    _ = ofReal e*eLpNorm (fun x=>B1.indicator u.2 (e•x)-B1.indicator u.2 x) 2 volume:=by
     have h:A2=e•(fun x=>B1.indicator u.2 (e•x)-B1.indicator u.2 x):=rfl;rw[h,I4,<-B9,Bd g.le]
    _ ≤ 1*ofReal (δ/4):=G7 (ENNReal.ofReal_le_one.mpr h7.le)
     (g2 e (z.trans_le ((Db _ _).trans (min_le_right _ _))))
     Ly Fl
    _ = ofReal (δ/4):=Fi _
  have g5:eLpNorm A3 2 (volume.restrict B1)≤ofReal (δ/4):=by
   have h:A3=(e-1)•u.2:=rfl;rw[h,I4,<-B9,Bb,<-Dy hu.2.1.eLpNorm_lt_top.ne,<-Bp (C6 _)];refine B7 ?_;have hz : |e-1|≤h0:=z.le.trans ((min_le_right _ _).trans (Db _ _))
   calc
    |e-1| * hl≤h0*hl:=Bi hz Dh
    _ ≤ h0*(hl+1):=B5 (by linarith) h1.le
    _ = δ/4:=by
     have gl:hl+1≠0:=by
      have:0≤hl:=Dh
      linarith
     dsimp only[h0];field_simp [gl]
  calc
   eLpNorm (fun x=>A1 x+(A2 x+A3 x)) 2 (volume.restrict B1)≤eLpNorm A1 2 (volume.restrict B1)+eLpNorm (fun x=>A2 x+A3 x) 2 (volume.restrict B1):=D4 hp (ha.add h9) (by norm_num)
   _ ≤ eLpNorm A1 2 (volume.restrict B1)+(eLpNorm A2 2 (volume.restrict B1)+eLpNorm A3 2 (volume.restrict B1)):=Cj le_rfl (D4 ha h9 (by norm_num))
   _ ≤ ofReal (δ/4)+(ofReal (δ/4)+ofReal (δ/4)):=Cj g7 (Cj g6 g5)
   _ ≤ ofReal δ:=by
    rw[<- Cx t.le t.le,<-Cx t.le (by positivity)]
    exact B7 (by linarith)
 exact⟨w,ge,hn,hm⟩
noncomputable def Z5 {d:ℕ} (x:O d):O d:=(‖x‖^2)⁻¹•x
noncomputable def Z6 {d:ℕ} (x:O d):O d →L[J] O d:=(‖x‖^2)⁻¹•Au J (O d)-(2*(‖x‖^4)⁻¹)•((innerSL J x).smulRight x)
lemma Wy {d:ℕ} {x:O d} (hx:x≠0):‖Z5 x‖=‖x‖⁻¹:=by
 have a:0<‖x‖:=norm_pos_iff.mpr hx;unfold Z5;rw[G1,Bd (inv_nonneg.mpr (Bl _))];field_simp [a.ne']
lemma X5 {d:ℕ} {x:O d} (hx:x≠0):Z5 (Z5 x)=x:=by
 have b:0<‖x‖:=norm_pos_iff.mpr hx;unfold Z5;rw[G1,Bd (inv_nonneg.mpr (Bl _)),smul_smul];have a:(((‖x‖^2)⁻¹*‖x‖)^2)⁻¹*(‖x‖^2)⁻¹=1:=by field_simp [b.ne']
 rw[a,Tv]
lemma Xs {d:ℕ} {x:O d} (hx:‖x‖=1):Z5 x=x:=by simp[Z5,hx]
lemma W0 {d:ℕ}:Ai (Z5 (d:=d)) {x:O d | x≠0}:=by
 have h1:Ai (fun x:O d=>(‖x‖^2)⁻¹) {x:O d | x≠0}:=((show Ah (fun x:O d=>‖x‖^2) from continuous_norm.pow 2).continuousOn).inv₀
  fun x hx=>Ol 2 (norm_ne_zero_iff.mpr hx)
 exact h1.smul continuousOn_id
lemma W7 {d:ℕ} {x:O d} (hx:x≠0):HasFDerivAt (Z5 (d:=d)) (Z6 x) x:=by
 have g:‖x‖^2≠0:=Ol 2 (norm_ne_zero_iff.mpr hx);have e:HasFDerivAt (fun y:O d=>‖y‖^2) (2•innerSL J x) x:=by
  have h1:=(Gr x).inner J (Gr x);have c:(fun y:O d=>‖y‖^2)=fun t:O d=>inner J (id t) (id t):=by ext y;exact (Mg y).symm
  have a:fderivInnerCLM J (id x,id x) ∘SL
   (Au J (O d)).prod (Au J (O d)) =
   2•innerSL J x:=by
   refine Hq fun v=>?_
   simp[two_smul,real_inner_comm]
  rw[c,<-a];exact h1
 have f:HasFDerivAt (fun y:O d=>(‖y‖^2)⁻¹)
  (-((‖x‖^2)^2)⁻¹•(2•innerSL J x)) x:=by
  change HasFDerivAt ((fun y:J=>y⁻¹) ∘ fun y:O d=>‖y‖^2) _ x;simpa [smul_smul] using (hasDerivAt_inv g).comp_hasFDerivAt x e
 have b:=f.smul (Gr x);have a:(‖x‖^2)⁻¹•Au J (O d)+(-((‖x‖^2)^2)⁻¹•(2•innerSL J x)).smulRight (id x)=Z6 x:=by
  refine Hq fun v=>?_
  simp only[Z6,Lx,Ht,Dt,ContinuousLinearMap.neg_apply,Fh,H5,id_eq,Bw];rw[sub_eq_add_neg];congr 1;rw[<- neg_smul,smul_smul];congr 1;ring
 rw[<- a];exact b
lemma Q7 {d:ℕ} {x:O d} (hx:x≠0) :
 |(Z6 x).det|=((‖x‖^2)⁻¹)^d:=by
 have g:‖x‖^2≠0:=Ol 2 (norm_ne_zero_iff.mpr hx);let R:O d →ₗ[J] O d:=LinearMap.id-(2*(‖x‖^2)⁻¹)•((innerSL J x).toLinearMap.smulRight x)
 have f:R.comp R=LinearMap.id:=by
  refine LinearMap.ext fun v=>?_
  have a:inner J x (R v)=-(inner J x v):=by
   simp only[R,Oy,Me,Os,Mk,M7,Gi,inner_sub_right,inner_smul_right,Mg];field_simp [g];ring
  simp only[LinearMap.comp_apply,Me];nth_rw 1 [show R (R v)=R v-(2*(‖x‖^2)⁻¹*inner J x (R v))•x by simp[R,smul_smul]]
  rw[a];simp only[R,Oy,Me,Os,Mk,M7,Gi,smul_smul];rw[mul_neg,neg_smul,sub_neg_eq_add,Tz]
 have b:R.det*R.det=1:=by rw[<- LinearMap.det_comp,f,LinearMap.det_id]
 have e : |R.det|=1:=by rcases mul_self_eq_one_iff.mp b with h1 | h1 <;> simp[h1]
 have c:(Z6 x).toLinearMap=(‖x‖^2)⁻¹•R:=by
  refine LinearMap.ext fun v=>?_
  change Z6 x v=(‖x‖^2)⁻¹•R v;simp only[Z6,R,Ht,Dt,Fh,H5,Oy,Os,Me,Mk,M7,Gi,smul_sub,smul_smul];congr 1;congr 1;ring
 change |(Z6 x).toLinearMap.det|=((‖x‖^2)⁻¹)^d;rw[c,LinearMap.det_smul,Mh,Fw,e,F9,D9 (F3 (inv_nonneg.mpr (Bl _)) d)]
lemma Xl {d:ℕ} {x:O d} (hx:x≠0):‖Z6 x‖≤3*(‖x‖^2)⁻¹:=by
 have a:0<‖x‖:=norm_pos_iff.mpr hx;refine It _ (by positivity) fun v=>?_
 simp only[Z6,Ht,Dt,Fh,H5,Gi];have h1:‖(‖x‖^2)⁻¹•v‖=(‖x‖^2)⁻¹*‖v‖:=by rw[G1,Bd (inv_nonneg.mpr (Bl _))]
 have h2:‖(2*(‖x‖^4)⁻¹)•(inner J x v•x)‖≤2*(‖x‖^2)⁻¹*‖v‖:=by
  rw[smul_smul,G1,Bb,Fw,D9 (by positivity:0≤2*(‖x‖^4)⁻¹)]
  have b : |inner J x v|≤‖x‖*‖v‖:=La x v
  calc
   (2*(‖x‖^4)⁻¹*|inner J x v|)*‖x‖≤(2*(‖x‖^4)⁻¹*(‖x‖*‖v‖))*‖x‖:=Bi (B5 b (by positivity)) (Bs _)
   _ = 2*(‖x‖^2)⁻¹*‖v‖:=by field_simp [a.ne']
 calc
  ‖(‖x‖^2)⁻¹•v-(2*(‖x‖^4)⁻¹)•(inner J x v•x)‖≤‖(‖x‖^2)⁻¹•v‖+‖(2*(‖x‖^4)⁻¹)•(inner J x v•x)‖:=norm_sub_le _ _
  _ ≤ (‖x‖^2)⁻¹*‖v‖+2*(‖x‖^2)⁻¹*‖v‖:=by linarith
  _ = 3*(‖x‖^2)⁻¹*‖v‖:=by ring
noncomputable def χExt (d:ℕ):ContDiffBump (0:O d) where
 rIn:=5/4
 rOut:=3/2
 rIn_pos:=by norm_num
 rIn_lt_rOut:=by norm_num
noncomputable def Z9 {d:ℕ} (u:O d->J) (x:O d):J:=if ‖x‖≤1 then u x
 else if ‖x‖<2 then χExt d x*u (Z5 x)
 else 0
noncomputable def Z8 {d:ℕ} (u:Ab d) (x:O d):O d:=if ‖x‖≤1 then u.2 x
 else if ‖x‖<2 then
  u.1 (Z5 x)•(A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1)) +
  χExt d x•(A5 fun i:Fin d=>inner J (u.2 (Z5 x)) (Z6 x (A4 i 1)))
 else 0
noncomputable def Z3 (d:ℕ):Ab d →ₗ[J] Ab d where
 toFun u:=(Z9 u.1,Z8 u)
 map_add' u v:=by
  ext x
  · simp only[Z9,Prod.fst_add,Pi.add_apply]
    split_ifs <;> ring
  · simp only[Z8,Prod.snd_add,Prod.fst_add,Pi.add_apply,D2,Cg,inner_add_left,Bw]
    split_ifs <;> simp <;> ring
 map_smul' c u:=by
  ext x
  · simp only[Z9,Prod.smul_fst,Ct,Bw,Ta]
    split_ifs <;> ring
  · simp only[Z8,Prod.smul_snd,Prod.smul_fst,Ct,Cg,D2,Oo,Bw,Ta]
    split_ifs <;> simp <;> ring
lemma Yg {d:ℕ} (u:O d->J) {x:O d}
 (hx:x∈A6 (0:O d) 1) :
 Z9 u x=u x:=by
 have a:‖x‖≤1:=by rw[C4,Bn] at hx;exact hx.le
 simp[Z9,a]
lemma Yl {d:ℕ} (u:O d->J) {x:O d} (hx:1<‖x‖):Z9 u x=χExt d x*u (Z5 x):=by
 unfold Z9;rw[if_neg (not_le.mpr hx)];split_ifs with h2
 · rfl
 · push_neg at h2
   have h0:χExt d x=0:=(χExt d).zero_of_le_dist (by
    rw[Bn];change (3/2:J)≤‖x‖;linarith)
   simp[h0]
lemma Yw {d:ℕ} (u:Ab d) {x:O d} (hx:1<‖x‖):Z8 u x=u.1 (Z5 x)•(A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1))+χExt d x•(A5 fun i:Fin d=>inner J (u.2 (Z5 x)) (Z6 x (A4 i 1))):=by
 unfold Z8;rw[if_neg (not_le.mpr hx)];split_ifs with h2
 · rfl
 · push_neg at h2
   have h0:χExt d x=0:=(χExt d).zero_of_le_dist (by
    rw[Bn];change (3/2:J)≤‖x‖;linarith)
   have c:fderiv J (χExt d:O d->J) x=0:=by
    have e:(χExt d:O d->J) =ᶠ[𝓝 x] fun _=>(0:J):=by
     have b:IsOpen {z:O d | (3/2:J)<‖z‖}:=Gh Az continuous_norm;filter_upwards [b.mem_nhds (show (3/2:J)<‖x‖ by linarith)] with y hy
     exact (χExt d).zero_of_le_dist (by rw[Bn];change (3/2:J)≤‖y‖;exact hy.le)
    rw[e.fderiv_eq,Hb]
   have a:(A5 fun _:Fin d=>(0:J))=(0:O d):=by ext i;rfl
   simp[h0,c,a]
lemma Yo
 {F F':J->J} (e:Ah F)
 (m:∃M:J,0<M/\∀t:J,M≤|t|->F t=0/\F' t=0)
 (k:∃a b:J,a≤b/\∀t:J,t≠a->t≠b->HasDerivAt F (F' t) t)
 (j:Ac F' volume)
 (n:∃C:J,∀t:J,|F' t|≤C) :
 ∫ t:J,F' t=0:=by
 obtain⟨M,y,hM⟩:=m;obtain⟨a,b,q,f⟩:=k;obtain⟨C,hC⟩:=n;let R:J:=max M (max |a| |b|)+1
 have d:M<R:=by dsimp only[R];linarith [C9 M (max |a| |b|)]
 have g:-R<a:=by
  have ha : |a|<R:=by dsimp only[R];linarith [le_max_right M (max |a| |b|),C9 |a| |b|]
  linarith [(abs_lt.mp ha).1]
 have l:b<R:=by
  have hb : |b|<R:=by dsimp only[R];linarith [le_max_right M (max |a| |b|),le_max_right |a| |b|]
  exact (abs_lt.mp hb).2
 have c:∀u v:J,IntervalIntegrable F' volume u v:=by
  intro u v;have x:IntervalIntegrable (fun _:J=>max C 0) volume u v:=intervalIntegrable_const;refine x.mono_fun' j.restrict (B4 fun t=>?_);dsimp only;rw[Bb];exact (hC t).trans (C9 C 0)
 have h1:∫ t in (-R)..a,F' t=F a-F (-R):=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le g.le e.continuousOn
  (fun t ht=>f t ht.2.ne (ht.2.trans_le q).ne) (c (-R) a)
 have h2:∫ t in a..b,F' t=F b-F a:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le q e.continuousOn
  (fun t ht=>f t ht.1.ne' ht.2.ne) (c a b)
 have h3:∫ t in b..R,F' t=F R-F b:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l.le e.continuousOn
  (fun t ht=>f t (q.trans_lt ht.1).ne' ht.1.ne') (c b R)
 have w:∫ t in (-R)..R,F' t=F R-F (-R):=by
  have h12:=intervalIntegral.integral_add_adjacent_intervals (c (-R) a) (c a b);have h4:=intervalIntegral.integral_add_adjacent_intervals (c (-R) b) (c b R);linarith
 have h0:F R=0:=(hM R (by rw[G8 (by linarith)];exact d.le)).1
 have p:F (-R)=0:=(hM (-R) (by rw[Tt,G8 (by linarith)];exact d.le)).1
 have r:∫ t in Ioc (-R) R,F' t=0:=by rw[<- intervalIntegral.integral_of_le (by linarith:-R≤R),w,h0,p,Mv]
 rw[<- setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc (-R) R)]
 · exact r
 · intro t ht
   have z:R≤|t|:=by
    simp only[mem_Ioc,not_and_or,not_lt,not_le] at ht;rcases ht with hle | hgt
    · rw[abs_of_nonpos (by linarith)];linarith
    · rw[G8 (by linarith)];exact hgt.le
   exact (hM t (d.le.trans z)).2
lemma Yn {d:ℕ} (hd:1≤d):∃k:J,0<k/\(∀v:Ab d,Ae v.1 2 (volume.restrict (A6 (0:O d) 1))->Ae v.2 2 (volume.restrict (A6 (0:O d) 1))->Ae (Z3 d v).1 2 volume/\Ae (Z3 d v).2 2 volume/\sobolevNorm univ (Z3 d v)≤k*sobolevNorm (A6 (0:O d) 1) v):=by
 haveI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
 haveI:Nontrivial (O d):=by
  refine⟨⟨0,A4 ⟨0,hd⟩ 1,?_⟩⟩
  intro g7;have:=Mx (fun z:O d=>z.ofLp ⟨0,hd⟩) g7;simp at this
 have hh:Al (fderiv J (χExt d:O d->J)):=by
  refine Ck (Bh (0:O d) 2) ?_
  intro x hx;by_contra gx;have hgt:(2:J)<‖x‖:=by simpa [Metric.mem_closedBall,Bn] using gx
  have wb:(χExt d:O d->J) =ᶠ[𝓝 x] fun _=>(0:J):=by
   have gp:IsOpen {z:O d | (3/2:J)<‖z‖}:=Gh Az continuous_norm;filter_upwards [gp.mem_nhds (show (3/2:J)<‖x‖ by linarith)] with y hy
   exact (χExt d).zero_of_le_dist (by rw[Bn];change (3/2:J)≤‖y‖;exact hy.le)
  exact hx (by rw[wb.fderiv_eq,Hb])
 obtain⟨hc,gl⟩:=hh.exists_bound_of_continuous
  (((χExt d).contDiff (n:=(⊤:ℕ∞))).continuous_fderiv (by simp))
 have w5:0≤hc:=(Bs _).trans (gl 0);let K0:J:=2^d
 let K1:J:=(2:J)^(2*d)*(2*(d:J)*(hc^2+9))
 let k:J:=√ (1+(2:J)^(2*d)+K1)+1
 have hv:0<k:=by dsimp only[k];positivity
 refine⟨k,hv,fun v hv1 hv2=>?_⟩
 let B1:Set (O d):=A6 (0:O d) 1
 let A:Set (O d):={x:O d | 1<‖x‖/\‖x‖<2}
 let u:Set (O d):={y:O d | (1/2:J)<‖y‖/\‖y‖<1}
 have hb:Aj A:=(Gh Az continuous_norm).measurableSet.inter
  (Gh continuous_norm Az).measurableSet
 have hw:Aj u:=(Gh Az continuous_norm).measurableSet.inter
  (Gh continuous_norm Az).measurableSet
 have hk:u⊆B1:=fun y hy=>by rw[C4,Bn];exact hy.2
 have ge:Z5 '' u=A:=by
  ext x
  constructor
  · rintro ⟨y,⟨gt,gm⟩,rfl⟩
    have h8:y≠0:=norm_pos_iff.mp (by linarith)
    rw[M4,Wy h8];refine⟨(one_lt_inv₀ (by linarith)).mpr gm,?_⟩
    rw[inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  · rintro ⟨w9,hx2⟩
    have g9:x≠0:=norm_pos_iff.mp (by linarith)
    refine⟨Z5 x,?_,X5 g9⟩
    rw[M4,Wy g9];refine⟨?_,(inv_lt_one_iff₀.mpr (Hv w9))⟩;rw[lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
 have w:volume (Metric.sphere (0:O d) 1)=0:=Measure.addHaar_sphere volume 0 1;have m:∀g:O d->Z,∫⁻ x in A,g x≤ofReal ((2:J)^(2*d))*∫⁻ y in B1,g (Z5 y):=by
  intro g;have wa:∀y∈u,HasFDerivWithinAt Z5 (Z6 y) u y:=fun y hy=>(W7 (norm_pos_iff.mp (by linarith [hy.1]))).hasFDerivWithinAt
  have w2:Set.InjOn Z5 u:=fun y1 gt y2 gm h=>by
   have h1:y1≠0:=norm_pos_iff.mp (by linarith [gt.1])
   have h2:y2≠0:=norm_pos_iff.mp (by linarith [gm.1])
   have:=Mx Z5 h
   rwa [X5 h1,X5 h2] at this
  rw[<- ge,Ms volume hw wa w2 g]
  calc
   ∫⁻ y in u,ofReal |(Z6 y).det| * g (Z5 y)≤∫⁻ y in u,ofReal ((2:J)^(2*d))*g (Z5 y):=by
    refine I0 hw fun y hy=>?_
    refine Fg (B7 ?_) _
    have h8:y≠0:=norm_pos_iff.mp (by linarith [hy.1])
    rw[Q7 h8];have gy:(‖y‖^2)⁻¹≤4:=by
     have h1:(1/4:J)<‖y‖^2:=by nlinarith [hy.1]
     rw[inv_le_comm₀ (by positivity) (by norm_num)]
     linarith
    calc
     ((‖y‖^2)⁻¹)^d≤(4:J)^d:=Fb (by positivity) gy d
     _ = (2:J)^(2*d):=by rw[pow_mul];norm_num
   _ = ofReal ((2:J)^(2*d))*∫⁻ y in u,g (Z5 y):=Ig _ _ Bo
   _ ≤ ofReal ((2:J)^(2*d))*∫⁻ y in B1,g (Z5 y):=Ca (I3 hk) _
 have h3:Measure.QuasiMeasurePreserving Z5 (volume.restrict A) (volume.restrict B1):=by
  have a:Measurable (Z5 (d:=d)):=((continuous_norm.measurable.pow_const 2).inv).smul measurable_id;refine⟨a,T5 fun t ht g2=>?_⟩;rw[Pz a ht,Ds (a ht)];rw[Ds ht] at g2;have h1:=m ((Z5 ⁻¹' t).indicator fun _=>(1:Z));have w6:∫⁻ x in A,(Z5 ⁻¹' t).indicator (fun _=>(1:Z)) x=volume (Z5 ⁻¹' t∩A):=by rw[Dr (a ht),setLIntegral_one,Ds (a ht)]
  have g8:∫⁻ y in B1,(Z5 ⁻¹' t).indicator (fun _=>(1:Z)) (Z5 y)≤volume (t∩B1):=by
   calc
    ∫⁻ y in B1,(Z5 ⁻¹' t).indicator (fun _=>(1:Z)) (Z5 y)≤∫⁻ y in B1,t.indicator (fun _=>(1:Z)) y:=by
     refine I0 Aw fun y _=>?_
     by_cases h8:y=0
     · subst h8
       have h0:Z5 (0:O d)=0:=by simp[Z5]
       by_cases wd:(0:O d)∈t <;> simp[Nk,h0,wd]
     · by_cases w8:y∈t <;> simp[Nk,X5 h8,w8]
    _ = volume (t∩B1):=by rw[Dr ht,setLIntegral_one,Ds ht]
  rw[w6] at h1;have w0:volume (Z5 ⁻¹' t∩A)≤0:=by
   calc
    volume (Z5 ⁻¹' t∩A)≤ofReal ((2:J)^(2*d))*volume (t∩B1):=h1.trans (Ca g8 _)
    _ = 0:=by rw[g2,Dl]
  exact le_antisymm w0 Ly
 have g0:Ac (Z3 d v).1 volume:=by
  have gf:Ac (fun x=>χExt d x*v.1 (Z5 x)) (volume.restrict A):=(χExt d).continuous.aestronglyMeasurable.restrict.mul
   (hv1.aestronglyMeasurable.comp_quasiMeasurePreserving h3)
  have hi:Ac
   (B1.indicator v.1+A.indicator (fun x=>χExt d x*v.1 (Z5 x))) volume :=
   ((Ga Aw).mpr hv1.aestronglyMeasurable).add
    ((Ga hb).mpr gf)
  refine hi.congr ?_
  have g3:∀ᵐ x:O d,x∉Metric.sphere (0:O d) 1:=by
   rw[ae_iff,show {x:O d | ¬ x∉Metric.sphere (0:O d) 1}=Metric.sphere (0:O d) 1 by ext x;simp]
   exact w
  filter_upwards [g3] with x hx
  have ho:‖x‖≠1:=by simpa [Px,Bn] using hx
  simp only[Pi.add_apply,Z3,Mz,P5,Z9];by_cases e:‖x‖<1
  · have hB:x∈B1:=by simpa [B1,C4,Bn] using e
    have hq:x∉A:=fun h=>not_lt_of_ge e.le h.1;simp[hB,hq,e.le]
  · have ha:1<‖x‖:=Hn (not_lt.mp e) ho.symm
    have g4:x∉B1:=by simpa [B1,C4,Bn] using not_lt.mp e
    by_cases c:‖x‖<2
    · have hA:x∈A:=⟨ha,c⟩
      simp[g4,hA,not_le.mpr ha,c]
    · have hq:x∉A:=fun h=>c h.2
      simp[g4,hq,not_le.mpr ha,c]
 have hz:Ac (Z3 d v).2 volume:=by
  let hg:O d->O d:=fun x=>v.1 (Z5 x)•(A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1))+χExt d x•(A5 fun i:Fin d=>inner J (v.2 (Z5 x)) (Z6 x (A4 i 1)))
  have he:Ac hg (volume.restrict A):=by
   have wc:Ah (fun x:O d=>A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1)):=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
    (continuous_pi fun i=>((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (((χExt d).contDiff (n:=(⊤:ℕ∞))).continuous_fderiv (by simp)))
   have ga:=(hv1.aestronglyMeasurable.comp_quasiMeasurePreserving h3).smul wc.aestronglyMeasurable.restrict;have g5:Ai (fun x:O d=>Z6 x) A:=by
    unfold Z6;have gj:∀x∈A,‖x‖≠0:=fun x hx=>(by linarith [hx.1]:0<‖x‖).ne'
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuous_norm.pow 2).continuousOn.inv₀ (fun x hx=>Ol 2 (gj x hx))).smul continuousOn_const
    · refine (continuousOn_const.mul ((continuous_norm.pow 4).continuousOn.inv₀ (fun x hx=>Ol 4 (gj x hx)))).smul ?_
      have h1:Ah (fun x:O d=>(innerSL J x).smulRight x):=by
       have gh:Ah (fun p:(O d →L[J] J) × O d=>p.1.smulRight p.2):=(ContinuousLinearMap.smulRightL J (O d) (O d)).isBoundedBilinearMap.continuous;exact gh.comp ((innerSL J).continuous.prodMk continuous_id)
      exact h1.continuousOn
   have hn:Ac
    (fun x:O d=>A5 fun i:Fin d=>inner J (v.2 (Z5 x)) (Z6 x (A4 i 1)))
    (volume.restrict A):=by
    have g6:(fun x:O d=>A5 fun i:Fin d=>inner J (v.2 (Z5 x)) (Z6 x (A4 i 1)))=fun x:O d=>∑i:Fin d,(inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))) •
     A4 i (1:J):=by
     ext x j
     simp[Bv,D5,Dw]
    rw[g6];refine Ce Ad fun i _=>?_;have gc:Ac
     (fun x:O d=>Z6 x (A4 i 1)) (volume.restrict A) :=
     (((ContinuousLinearMap.apply J (O d) (A4 i (1:J))).continuous.comp_continuousOn g5).aestronglyMeasurable hb)
    exact ((continuous_inner (𝕜:=J)).comp_aestronglyMeasurable ((hv2.aestronglyMeasurable.comp_quasiMeasurePreserving h3).prodMk gc)).smul
     (aestronglyMeasurable_const (b:=A4 i (1:J)))
   exact ga.add ((χExt d).continuous.aestronglyMeasurable.restrict.smul hn)
  have hi:Ac (B1.indicator v.2+A.indicator hg) volume:=((Ga Aw).mpr hv2.aestronglyMeasurable).add
   ((Ga hb).mpr he)
  refine hi.congr ?_
  have g3:∀ᵐ x:O d,x∉Metric.sphere (0:O d) 1:=by
   rw[ae_iff,show {x:O d | ¬ x∉Metric.sphere (0:O d) 1}=Metric.sphere (0:O d) 1 by ext x;simp]
   exact w
  filter_upwards [g3] with x hx
  have ho:‖x‖≠1:=by simpa [Px,Bn] using hx
  simp only[Pi.add_apply,Z3,Mz,P5,Z8,hg];by_cases e:‖x‖<1
  · have hB:x∈B1:=by simpa [B1,C4,Bn] using e
    have hq:x∉A:=fun h=>not_lt_of_ge e.le h.1;simp[hB,hq,e.le]
  · have ha:1<‖x‖:=Hn (not_lt.mp e) ho.symm
    have g4:x∉B1:=by simpa [B1,C4,Bn] using not_lt.mp e
    by_cases c:‖x‖<2
    · have hA:x∈A:=⟨ha,c⟩
      simp[g4,hA,not_le.mpr ha,c]
    · have hq:x∉A:=fun h=>c h.2
      simp[g4,hq,not_le.mpr ha,c]
 have s:∀f:O d->Z,(∀x,2≤‖x‖->f x=0)->∫⁻ x:O d,f x=(∫⁻ x in B1,f x)+(∫⁻ x in A,f x):=by
  intro f hf0;have gr:Disjoint B1 A:=Set.disjoint_left.mpr fun x h1 h2=>by rw[C4,Bn] at h1;linarith [h2.1]
  rw[<- lintegral_union hb gr];have gg:∀ᵐ x:O d,x∈(B1∪A)ᶜ->f x=0:=by
   have g3:∀ᵐ x:O d,x∉Metric.sphere (0:O d) 1:=by
    rw[ae_iff,show {x:O d | ¬ x∉Metric.sphere (0:O d) 1}=Metric.sphere (0:O d) 1 by ext x;simp]
    exact w
   filter_upwards [g3] with x hx gk
   have ho:‖x‖≠1:=by simpa [Px,Bn] using hx
   have w3:2≤‖x‖:=by
    by_contra c
    push_neg at c;rcases H9 ho with h1 | h1
    · exact gk (Hw (by simpa [B1,C4,Bn] using h1))
    · exact gk (Hv ⟨h1,c⟩)
   exact hf0 x w3
  rw[<- Dr (Metric.isOpen_ball.measurableSet.union hb)];refine D6 ?_;filter_upwards [gg] with x hx;by_cases hm:x∈B1∪A
  · rw[Ba hm]
  · rw[B6 hm,hx hm]
 have h7:∫⁻ x:O d,‖(Z3 d v).1 x‖ₑ^(2:J)≤ofReal (1+(2:J)^(2*d))*∫⁻ y in B1,‖v.1 y‖ₑ^(2:J):=by
  rw[s _ (fun x hx=>by simp[Z3,Z9,show ¬‖x‖≤1 by linarith,show ¬‖x‖<2 by linarith])]
  have hu:∫⁻ x in B1,‖(Z3 d v).1 x‖ₑ^(2:J)=∫⁻ y in B1,‖v.1 y‖ₑ^(2:J):=Gf Aw fun x hx=>by simp[Z3,Yg v.1 hx]
  have gs:∫⁻ x in A,‖(Z3 d v).1 x‖ₑ^(2:J)≤ofReal ((2:J)^(2*d))*∫⁻ y in B1,‖v.1 y‖ₑ^(2:J):=by
   have gb:∫⁻ x in A,‖(Z3 d v).1 x‖ₑ^(2:J)≤∫⁻ x in A,‖v.1 (Z5 x)‖ₑ^(2:J):=by
    refine I0 hb fun x hx=>?_
    refine Bf ?_ (by positivity)
    have g7:(Z3 d v).1 x=χExt d x*v.1 (Z5 x):=Yl v.1 hx.1;rw[g7,M8];have gz:‖χExt d x‖ₑ≤1:=by
     rw[<- B9,Bd (χExt d).nonneg];exact ENNReal.ofReal_le_one.mpr (χExt d).le_one
    simpa using Fg gz ‖v.1 (Z5 x)‖ₑ
   refine gb.trans ((m _).trans (Ca ?_ _))
   refine I0 Aw fun y _=>?_
   by_cases h8:y=0
   · subst h8;simp[Z5]
   · simp[X5 h8]
  rw[hu,Cx Fl (by positivity),Dx,O2,Fi]
  exact Cj le_rfl gs
 have h6:∫⁻ x:O d,‖(Z3 d v).2 x‖ₑ^(2:J)≤(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))+ofReal K1*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))):=by
  rw[s _ (fun x hx=>by simp[Z3,Z8,show ¬‖x‖≤1 by linarith,show ¬‖x‖<2 by linarith])]
  have hu:∫⁻ x in B1,‖(Z3 d v).2 x‖ₑ^(2:J)=∫⁻ y in B1,‖v.2 y‖ₑ^(2:J):=Gf Aw fun x hx=>by
   have gq:‖x‖≤1:=by rw[C4,Bn] at hx;exact hx.le
   simp[Z3,Z8,gq]
  rw[hu];refine Cj le_rfl ?_;have go:∀x∈A,‖(Z3 d v).2 x‖ₑ^(2:J)≤ofReal (2*(d:J)*(hc^2+9))*(‖v.1 (Z5 x)‖ₑ^(2:J)+‖v.2 (Z5 x)‖ₑ^(2:J)):=by
   intro x hx;have g9:x≠0:=norm_pos_iff.mp (by linarith [hx.1])
   have g7:(Z3 d v).2 x=v.1 (Z5 x)•(A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1))+χExt d x•(A5 fun i:Fin d=>inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))):=Yw v hx.1;have gn:‖(Z3 d v).2 x‖^2≤(2*(d:J)*(hc^2+9))*(‖v.1 (Z5 x)‖^2+‖v.2 (Z5 x)‖^2):=by
    rw[g7];set a1:=v.1 (Z5 x)•(A5 fun i:Fin d=>fderiv J (χExt d:O d->J) x (A4 i 1));set a2:=χExt d x•(A5 fun i:Fin d=>inner J (v.2 (Z5 x)) (Z6 x (A4 i 1)));have wf:‖a1+a2‖^2≤2*‖a1‖^2+2*‖a2‖^2:=by
     have:=Tg a1 a2
     nlinarith [Bl (‖a1‖-‖a2‖),Bs (a1+a2)]
    have ha1:‖a1‖^2≤(d:J)*hc^2*‖v.1 (Z5 x)‖^2:=by
     dsimp only[a1];rw[G1,G0,Co];have gv:∑i:Fin d,‖fderiv J (χExt d:O d->J) x (A4 i 1)‖^2≤(d:J)*hc^2:=by
      calc
       ∑i:Fin d,‖fderiv J (χExt d:O d->J) x (A4 i 1)‖^2≤∑_i:Fin d,hc^2:=C5 fun i _=>by
        have gd:=F1 (fderiv J (χExt d:O d->J) x) (A4 i 1);rw[Fv,Oh,F9] at gd;exact Fb (Bs _) (gd.trans (gl x)) 2
       _ = (d:J)*hc^2:=by simp[Fk,Dm,Di]
     nlinarith [Bl ‖v.1 (Z5 x)‖]
    have ha2:‖a2‖^2≤(d:J)*9*‖v.2 (Z5 x)‖^2:=by
     dsimp only[a2];rw[G1,G0,Co];have we:‖χExt d x‖^2≤1:=by
      rw[Bd (χExt d).nonneg];nlinarith [(χExt d).nonneg (x:=x),(χExt d).le_one (x:=x)]
     have w1:‖Z6 x‖≤3:=by
      have h1:=Xl g9;have h2:(‖x‖^2)⁻¹≤1:=by rw[Tk];right;nlinarith [hx.1]
      linarith
     have gv:∑i:Fin d,‖inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))‖^2≤(d:J)*9*‖v.2 (Z5 x)‖^2:=by
      calc
       ∑i:Fin d,‖inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))‖^2≤∑_i:Fin d,(3*‖v.2 (Z5 x)‖)^2:=C5 fun i _=>by
        have hcs:‖inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))‖≤‖v.2 (Z5 x)‖*‖Z6 x (A4 i 1)‖:=by rw[Bb];exact La _ _
        have gd:=F1 (Z6 x) (A4 i 1);rw[Fv,Oh,F9] at gd;have gq:‖inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))‖≤3*‖v.2 (Z5 x)‖:=by nlinarith [Bs (v.2 (Z5 x))]
        exact Fb (Bs _) gq 2
       _ = (d:J)*9*‖v.2 (Z5 x)‖^2:=by simp only[Fk,Dm,Di,H1];ring
     have hnn:0≤∑i:Fin d,‖inner J (v.2 (Z5 x)) (Z6 x (A4 i 1))‖^2:=Cl fun _ _=>Bl _;nlinarith
    nlinarith [Bl ‖v.1 (Z5 x)‖,Bl ‖v.2 (Z5 x)‖]
   have gw:=B7 gn;rw[Bp (by positivity),
    Cx (Bl _) (Bl _)] at gw
   have l:∀ {E:Type} [NormedAddCommGroup E] (z:E),ofReal (‖z‖^2)=‖z‖ₑ^(2:J):=fun z=>by
    rw[<- Bu,<-B0 (Bs z) (by positivity),
     B9]
    norm_cast
   rwa [l,l,l] at gw
  calc
   ∫⁻ x in A,‖(Z3 d v).2 x‖ₑ^(2:J)≤∫⁻ x in A,ofReal (2*(d:J)*(hc^2+9))*(‖v.1 (Z5 x)‖ₑ^(2:J)+‖v.2 (Z5 x)‖ₑ^(2:J)):=I0 hb go
   _ ≤ ofReal ((2:J)^(2*d))*∫⁻ y in B1,ofReal (2*(d:J)*(hc^2+9))*(‖v.1 (Z5 (Z5 y))‖ₑ^(2:J)+‖v.2 (Z5 (Z5 y))‖ₑ^(2:J)):=m _
   _ ≤ ofReal ((2:J)^(2*d))*(ofReal (2*(d:J)*(hc^2+9))*∫⁻ y in B1,(‖v.1 y‖ₑ^(2:J)+‖v.2 y‖ₑ^(2:J))):=by
    rw[Ig _ _ Bo];refine Ca (Ca ?_ _) _;refine I0 Aw fun y _=>?_;by_cases h8:y=0
    · subst h8;simp[Z5]
    · simp[X5 h8]
   _ = ofReal K1*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))):=by
    rw[<- Cy,<-Bp (by positivity),
     lintegral_add_left' (hv1.aestronglyMeasurable.enorm.pow_const _)]
 have h5:∫⁻ y in B1,‖v.1 y‖ₑ^(2:J)<⊤:=by
  have hj:=hv1.eLpNorm_lt_top;rw[B2 (by norm_num) (by norm_num)] at hj
  simp only[Bg] at hj;by_contra hl;rw[not_lt,top_le_iff] at hl;rw[hl,Fr (by positivity)] at hj;exact My ⊤ hj
 have h4:∫⁻ y in B1,‖v.2 y‖ₑ^(2:J)<⊤:=by
  have hj:=hv2.eLpNorm_lt_top;rw[B2 (by norm_num) (by norm_num)] at hj
  simp only[Bg] at hj;by_contra hl;rw[not_lt,top_le_iff] at hl;rw[hl,Fr (by positivity)] at hj;exact My ⊤ hj
 have r:Ae (Z3 d v).1 2 volume:=by
  refine⟨g0,?_⟩
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];exact Dk (by positivity)
   (h7.trans_lt (G9 ENNReal.ofReal_lt_top h5)).ne
 have q:Ae (Z3 d v).2 2 volume:=by
  refine⟨hz,?_⟩
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];exact Dk (by positivity)
   (h6.trans_lt (ENNReal.add_lt_top.mpr ⟨h4,G9 ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h5,h4⟩)⟩)).ne
 refine⟨r,q,?_⟩
 have h9:∀ {E:Type} [NormedAddCommGroup E] {μ:Measure (O d)} {f:O d->E},Ae f 2 μ->lpNorm f 2 μ^2=(∫⁻ x,‖f x‖ₑ^(2:J) ∂μ).toReal:=by
  intro E _ μ f hf;rw[Z0 hf.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
  simp only[Bg];rw[<- Fz,<-Bu,<-C7 Dh];norm_num
 have g1:(∫⁻ x:O d,‖(Z3 d v).1 x‖ₑ^(2:J))+(∫⁻ x:O d,‖(Z3 d v).2 x‖ₑ^(2:J))≤ofReal (1+(2:J)^(2*d)+K1)*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))):=by
  have gi:0≤K1:=by dsimp only[K1];positivity
  have w4:=Cj h7 h6;refine w4.trans ?_;have w7:(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))≤ofReal (1+(2:J)^(2*d))*(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J)):=N0 Ly (ENNReal.one_le_ofReal.mpr (by linarith [F3 (by norm_num:(0:J)≤2) (2*d)]))
  calc
   ofReal (1+(2:J)^(2*d))*(∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+((∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))+ofReal K1*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))))≤ofReal (1+(2:J)^(2*d))*(∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(ofReal (1+(2:J)^(2*d))*(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))+ofReal K1*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J)))):=Cj le_rfl (Cj w7 le_rfl)
   _ = ofReal (1+(2:J)^(2*d))*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J)))+ofReal K1*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))):=by rw[<- add_assoc,<-Ov]
   _ = ofReal (1+(2:J)^(2*d)+K1)*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J))+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J))):=by rw[Cx (by positivity) gi,O2]
 unfold sobolevNorm;rw[B8,h9 r,h9 q,h9 hv1,h9 hv2];have hp:(∫⁻ x:O d,‖(Z3 d v).1 x‖ₑ^(2:J)).toReal+(∫⁻ x:O d,‖(Z3 d v).2 x‖ₑ^(2:J)).toReal≤k^2*((∫⁻ y in B1,‖v.1 y‖ₑ^(2:J)).toReal+(∫⁻ y in B1,‖v.2 y‖ₑ^(2:J)).toReal):=by
  have hs:(∫⁻ x:O d,‖(Z3 d v).1 x‖ₑ^(2:J))≠⊤:=(h7.trans_lt (G9 ENNReal.ofReal_lt_top h5)).ne;have hr:(∫⁻ x:O d,‖(Z3 d v).2 x‖ₑ^(2:J))≠⊤:=(h6.trans_lt (ENNReal.add_lt_top.mpr ⟨h4,G9 ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h5,h4⟩)⟩)).ne;have gu:=Cv
   (Fu Bo (ENNReal.add_ne_top.mpr ⟨h5.ne,h4.ne⟩)) g1
  rw[L0 hs hr,Dq,Be (by positivity),L0 h5.ne h4.ne] at gu
  refine gu.trans (Bi ?_ (Hx Dh Dh))
  dsimp only[k];have hsq:=Cs (show (0:J)≤1+(2:J)^(2*d)+K1 by positivity)
  nlinarith [Cd (1+(2:J)^(2*d)+K1)]
 rw[<- G4 hv.le,<-Ln (Bl _)];exact Du hp
lemma X6 {d:ℕ} (hd:1≤d) {w:O d->J}
 (hw:Ak w) :
 A9 univ
  (Z3 d (w,fun x=>A5 fun i:Fin d=>fderiv J w x (A4 i 1))):=by
 let uw:Ab d:=(w,fun x=>A5 fun i:Fin d=>fderiv J w x (A4 i 1))
 have h0:Continuous w:=hw.continuous;have h6:Continuous uw.2:=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
  (continuous_pi fun i=>((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (hw.continuous_fderiv (by simp)))
 have wh:Ae uw.1 2 (volume.restrict (A6 (0:O d) 1)):=by
  have ha:IsCompact (A7 (0:O d) 1):=Bh 0 1;obtain⟨C,hC⟩:=ha.exists_bound_of_continuousOn h0.continuousOn;have gg:volume (A6 (0:O d) 1)<⊤:=(Gd F0).trans_lt ha.measure_lt_top;have gi:Ae (fun _:O d=>max C 0) 2 (volume.restrict (A6 (0:O d) 1)):=by
   haveI:IsFiniteMeasure (volume.restrict (A6 (0:O d) 1)):=⟨by simpa using gg⟩
   exact On _
  refine gi.mono' h0.aestronglyMeasurable.restrict ?_
  filter_upwards [Dd Aw] with x hx
  exact (hC x (F0 hx)).trans (C9 C 0)
 have wg:Ae uw.2 2 (volume.restrict (A6 (0:O d) 1)):=by
  have ha:IsCompact (A7 (0:O d) 1):=Bh 0 1;obtain⟨C,hC⟩:=ha.exists_bound_of_continuousOn h6.continuousOn;have gg:volume (A6 (0:O d) 1)<⊤:=(Gd F0).trans_lt ha.measure_lt_top;have gi:Ae (fun _:O d=>max C 0) 2 (volume.restrict (A6 (0:O d) 1)):=by
   haveI:IsFiniteMeasure (volume.restrict (A6 (0:O d) 1)):=⟨by simpa using gg⟩
   exact On _
  refine gi.mono' h6.aestronglyMeasurable.restrict ?_
  filter_upwards [Dd Aw] with x hx
  exact (hC x (F0 hx)).trans (C9 C 0)
 obtain⟨_,_,ga⟩:=Yn hd;obtain⟨g1,h7,_⟩:=ga uw wh wg;refine⟨by
  simpa [B8] using g1,
  by simpa [B8] using h7,
  fun φ g f _ i=>?_⟩
 rw[B8];have r:Continuous (Z9 w):=by
  rw[continuous_iff_continuousAt];intro x;by_cases hn:‖x‖<1
  · have l:IsOpen (A6 (0:O d) 1):=Metric.isOpen_ball
    have h8:Z9 w =ᶠ[𝓝 x] w:=by
     filter_upwards [l.mem_nhds (by simpa [C4,Bn] using hn)] with y hy
     exact Yg w hy
    exact (h0.continuousAt).congr h8.symm
  · by_cases hp:1<‖x‖
    · have l:IsOpen {z:O d | (1:J)<‖z‖}:=Gh Az continuous_norm
      have h8:Z9 w =ᶠ[𝓝 x] fun z=>χExt d z*w (Z5 z):=by
       filter_upwards [l.mem_nhds hp] with y hy
       exact Yl w hy
      have g3:ContinuousAt (fun z:O d=>χExt d z*w (Z5 z)) x:=by
       have hl:x≠0:=norm_pos_iff.mp (by linarith)
       have h5:ContinuousAt Z5 x:=W0.continuousAt (isOpen_ne.mem_nhds hl);exact ((χExt d).continuous.continuousAt).mul (h0.continuousAt.comp h5)
      exact g3.congr h8.symm
    · have g6:‖x‖=1:=le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      have hl:x≠0:=norm_pos_iff.mp (by linarith)
      have wd:χExt d x=1:=(χExt d).one_of_mem_closedBall (by
       rw[Metric.mem_closedBall,Bn];change ‖x‖≤(5/4:J);linarith)
      have gq:Z9 w x=w x:=by simp[Z9,g6]
      have w1:ContinuousAt w x:=h0.continuousAt;have w0:ContinuousAt (fun z:O d=>χExt d z*w (Z5 z)) x:=by
       have h5:ContinuousAt Z5 x:=W0.continuousAt (isOpen_ne.mem_nhds hl);exact ((χExt d).continuous.continuousAt).mul (h0.continuousAt.comp h5)
      rw[ContinuousAt,gq,Nm];intro ε hε;rw[ContinuousAt,Nm] at w1 w0;have h1:=w1 ε hε;have h2:=w0 ε hε;have w4:χExt d x*w (Z5 x)=w x:=by rw[wd,Fi,Xs g6]
      rw[w4] at h2;filter_upwards [h1,h2] with y hy1 hy2;by_cases hy:‖y‖≤1
      · simpa [Z9,hy] using hy1
      · rw[Yl w (not_le.mp hy)]
        exact hy2
 have hq:∀x:O d,‖x‖≠1->HasFDerivAt (Z9 w)
  (ContinuousLinearMap.comp (innerSL J (Z8 uw x)) (Au J (O d))) x:=by
  intro x hne1;rcases H9 hne1 with hn | hp
  · have l:IsOpen (A6 (0:O d) 1):=Metric.isOpen_ball
    have h8:Z9 w =ᶠ[𝓝 x] w:=by
     filter_upwards [l.mem_nhds (by simpa [C4,Bn] using hn)] with y hy
     exact Yg w hy
    have wz:=(hw.differentiable (by simp) x).hasFDerivAt
    have wa:fderiv J w x=(innerSL J (Z8 uw x)).comp (Au J (O d)):=by
     refine Hq fun v=>?_
     have hv:v=∑j:Fin d,(v.ofLp j)•A4 j (1:J):=by ext k;simp[Bv,D5,Dw]
     conv_lhs=>rw[hv]
     simp only[Ts,Mw,Bw,Hr,Fh,Gi,F2,dotProduct,O4,Z8,hn.le,Oi,uw]
    rw[<- wa];exact wz.congr_of_eventuallyEq h8
  · have hl:x≠0:=norm_pos_iff.mp (by linarith)
    have l:IsOpen {z:O d | (1:J)<‖z‖}:=Gh Az continuous_norm;have h8:Z9 w =ᶠ[𝓝 x] fun z=>χExt d z*w (Z5 z):=by
     filter_upwards [l.mem_nhds hp] with y hy
     exact Yl w hy
    have gp:=(((χExt d).contDiff (n:=(⊤:ℕ∞))).differentiable (by simp) x).hasFDerivAt
    have gb:=((hw.differentiable (by simp) (Z5 x)).hasFDerivAt).comp x (W7 hl)
    have w5:=gp.mul gb;have w9:χExt d x•((fderiv J w (Z5 x)).comp (Z6 x))+w (Z5 x)•fderiv J (χExt d:O d->J) x=(innerSL J (Z8 uw x)).comp (Au J (O d)):=by
     refine Hq fun v=>?_
     have hv:v=∑j:Fin d,(v.ofLp j)•A4 j (1:J):=by ext k;simp[Bv,D5,Dw]
     have g0:∀y (z:O d),fderiv J w y z=inner J (uw.2 y) z:=by
      intro y z;have hz:z=∑j:Fin d,(z.ofLp j)•A4 j (1:J):=by ext k;simp[Bv,D5,Dw]
      conv_lhs=>rw[hz]
      simp only[Ts,Mw,Bw,F2,dotProduct,O4,uw]
     conv_lhs=>rw[hv]
     simp only[Ts,Mw,Lx,Dt,Hr,Fh,Gi,Bw,Yw uw hp,inner_add_left,Oo,F2,dotProduct,O4];simp_rw[g0];rw[<- Gg];congr 1;ext j;simp only[Cg,Ct,Bw,F2,dotProduct,O4,uw];ring
    rw[<- w9];exact w5.congr_of_eventuallyEq h8
 let G:O d->J:=fun x=>(Z8 uw x).ofLp i*φ x+Z9 w x*fderiv J φ x (A4 i 1)
 have gy:Af G volume:=by
  have hg:Ae φ 2 volume:=g.continuous.memLp_of_hasCompactSupport f;have hi:Continuous (fun x:O d=>fderiv J φ x (A4 i 1)):=((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp
   (g.continuous_fderiv (by simp))
  have g2:Al (fun x:O d=>fderiv J φ x (A4 i 1)):=Zu f (A4 i 1);have h9:Ae (fun x:O d=>fderiv J φ x (A4 i 1)) 2 volume:=hi.memLp_of_hasCompactSupport g2;have hh:Ae (fun x:O d=>(Z8 uw x).ofLp i) 2 volume:=h7.norm.mono'
   ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable h7.aestronglyMeasurable)
   (B4 fun x=>Dj (Z8 uw x) i)
  exact (hh.integrable_mul hg).add (g1.integrable_mul h9)
 have gk:∫ x:O d,G x=0:=by
  obtain⟨M,hr⟩:=f.isBounded.subset_ball (0:O d);have gx:0 < max M 0+1:=by positivity
  let M':J:=max M 0+1
  have gz:∃C:J,∀x:O d,|G x|≤C:=by
   have wr:IsCompact (A7 (0:O d) M'):=Bh 0 M';obtain⟨C1,q2⟩:=f.exists_bound_of_continuous g.continuous;obtain⟨C2,q1⟩:=(Zu f (A4 i 1)).exists_bound_of_continuous
    (((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (g.continuous_fderiv (by simp)))
   obtain⟨C3,q0⟩:=(Bh (0:O d) 2).exists_bound_of_continuousOn r.continuousOn;obtain⟨g5,wp⟩:=(Bh (0:O d) 1).exists_bound_of_continuousOn h0.continuousOn;obtain⟨u,w2⟩:=(Bh (0:O d) 1).exists_bound_of_continuousOn h6.continuousOn;have hf:Al (fderiv J (χExt d:O d->J)):=by
    refine Ck (Bh (0:O d) 2) ?_
    intro x hx;by_contra wj;have hgt:(2:J)<‖x‖:=by simpa [Metric.mem_closedBall,Bn] using wj
    have h8:(χExt d:O d->J) =ᶠ[𝓝 x] fun _=>(0:J):=by
     have l:IsOpen {z:O d | (3/2:J)<‖z‖}:=Gh Az continuous_norm;filter_upwards [l.mem_nhds (show (3/2:J)<‖x‖ by linarith)] with y hy
     exact (χExt d).zero_of_le_dist (by rw[Bn];change (3/2:J)≤‖y‖;exact hy.le)
    exact hx (by rw[h8.fderiv_eq,Hb])
   obtain⟨g4,wo⟩:=hf.exists_bound_of_continuous
    (((χExt d).contDiff (n:=(⊤:ℕ∞))).continuous_fderiv (by simp))
   have wt:0≤ max C1 0:=le_max_right _ _;have ws:0≤ max C2 0:=le_max_right _ _;have g8:0≤ max C3 0:=le_max_right _ _;have go:0≤ max g5 0:=le_max_right _ _;have gn:0≤ max u 0:=le_max_right _ _;have wn:0≤ max g4 0:=le_max_right _ _;refine⟨(max u 0+max g5 0*max g4 0+3*max u 0)*max C1 0+max C3 0*max C2 0,fun x=>?_⟩;have we : |φ x|≤ max C1 0:=Ip (by simpa [Bb] using q2 x) (C9 _ _)
   have wb : |fderiv J φ x (A4 i 1)|≤ max C2 0:=Ip (by simpa [Bb] using q1 x) (C9 _ _)
   have w3 : |Z9 w x|≤ max C3 0:=by
    by_cases wu:‖x‖≤2
    · exact Ip (by simpa [Bb] using q0 x (by simpa [Metric.mem_closedBall,Bn] using wu)) (C9 _ _)
    · have:Z9 w x=0:=by
       simp[Z9,show ¬‖x‖≤1 by linarith,show ¬‖x‖<2 by linarith]
      rw[this,Ok];exact g8
   have gw : |(Z8 uw x).ofLp i|≤ max u 0+max g5 0*max g4 0+3*max u 0:=by
    by_cases gd:‖x‖≤1
    · simp only[Z8,gd,Oi]
      have h1 : |(uw.2 x).ofLp i|≤‖uw.2 x‖:=Dj (uw.2 x) i;have h2:‖uw.2 x‖≤ max u 0:=(w2 x (by simpa [Metric.mem_closedBall,Bn] using gd)).trans (C9 _ _)
      nlinarith
    · push_neg at gd
      rw[Yw uw gd];have hl:x≠0:=norm_pos_iff.mp (by linarith)
      have he:‖Z5 x‖≤1:=by rw[Wy hl,Tk];exact Hv gd.le
      have ww : |w (Z5 x)|≤ max g5 0:=Ip (by simpa [Bb] using wp (Z5 x) (by simpa [Metric.mem_closedBall,Bn] using he)) (C9 _ _)
      have wv:‖uw.2 (Z5 x)‖≤ max u 0:=(w2 (Z5 x) (by simpa [Metric.mem_closedBall,Bn] using he)).trans (C9 _ _)
      have w7 : |fderiv J (χExt d:O d->J) x (A4 i 1)|≤ max g4 0:=by
       have gr:=F1 (fderiv J (χExt d:O d->J) x) (A4 i 1);rw[Fv,Oh,F9,Bb] at gr;exact (gr.trans (wo x)).trans (C9 _ _)
      have gf:‖Z6 x (A4 i 1)‖≤3:=by
       have gr:=F1 (Z6 x) (A4 i 1);rw[Fv,Oh,F9] at gr;have h3:=Xl hl;have q3:(‖x‖^2)⁻¹≤1:=by rw[Tk];right;nlinarith
       linarith
      have gv : |inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))|≤3*max u 0:=by
       calc
        |inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))|≤‖uw.2 (Z5 x)‖*‖Z6 x (A4 i 1)‖:=La _ _
        _ ≤ max u 0*3:=G7 wv gf (Bs _) gn
        _ = 3*max u 0:=by ring
      simp only[D2,Cg,Bw,uw]
      calc
       |w (Z5 x)*fderiv J (χExt d:O d->J) x (A4 i 1)+χExt d x*inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))|≤|w (Z5 x)*fderiv J (χExt d:O d->J) x (A4 i 1)| +
        |χExt d x*inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))| :=
        O3 _ _
       _ = |w (Z5 x)| * |fderiv J (χExt d:O d->J) x (A4 i 1)| +
        |χExt d x| * |inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))|:=by
        rw[Fw,Fw]
       _ ≤ max g5 0*max g4 0+1*(3*max u 0):=Cj (G7 ww w7 (C6 _) go)
        (G7 (by rw[D9 (χExt d).nonneg];exact (χExt d).le_one) gv (C6 _) Fl)
       _ ≤ max u 0+max g5 0*max g4 0+3*max u 0:=by linarith
   calc
    |G x|≤|(Z8 uw x).ofLp i*φ x|+|Z9 w x*fderiv J φ x (A4 i 1)|:=O3 _ _
    _ = |(Z8 uw x).ofLp i| * |φ x|+|Z9 w x| * |fderiv J φ x (A4 i 1)|:=by rw[Fw,Fw]
    _ ≤ (max u 0+max g5 0*max g4 0+3*max u 0)*max C1 0+max C3 0*max C2 0:=Cj (G7 gw we (C6 _) (by positivity))
     (G7 w3 wb (C6 _) g8)
  obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le' hd;have gt:=(Cb (Fin (n+1))).symm;have gs:=(Fp (fun _:Fin (n+1)=>J) i).symm;let e:J × (Fin n->J) ≃ᵐ O (n+1):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>J) i).symm.trans
   (MeasurableEquiv.toLp 2 (Fin (n+1)->J))
  have hc:MeasurePreserving e (volume.prod volume) volume:=by
   rw[<- I5];exact gt.comp gs
  have gh:∫ x:O (n+1),G x=∫ p:J × (Fin n->J),G (A5 (i.insertNth (α:=fun _=>J) p.1 p.2)) ∂(volume.prod volume):=(hc.integral_comp' G).symm;have hk:Af
   (fun p:J × (Fin n->J)=>G (A5 (i.insertNth (α:=fun _=>J) p.1 p.2)))
   (volume.prod volume) :=
   (hc.integrable_comp_emb e.measurableEmbedding).mpr gy
  rw[gh,integral_prod_symm _ hk];have ho:∀y:Fin n->J,∫ t:J,G (A5 (i.insertNth (α:=fun _=>J) t y))=0:=by
   intro y;let c:J->O (n+1):=fun t=>A5 (i.insertNth (α:=fun _=>J) t y)
   have hu:∀t:J,c t=c 0+t•A4 i 1:=by
    intro t;ext j;simp only[c,D2,Cg,Bv,D5,Bw];by_cases hj:j=i
    · subst hj;simp
    · obtain⟨k,rfl⟩:=Dz hj
      simp[O0]
   have m:∀t:J,HasDerivAt c (A4 i 1) t:=by
    intro t;have h1:HasDerivAt (fun s:J=>c 0+s•A4 i (1:J))
     (A4 i 1) t:=by
     change HasDerivAt ((fun _:J=>c 0)+(fun s:J=>s•A4 i (1:J)))
      (A4 i 1) t
     simpa using (Lg t (c 0)).add ((Gp t).smul_const (A4 i 1))
    have wa:c=fun s:J=>c 0+s•A4 i 1:=funext hu;rwa [<- wa] at h1
   have h4:Continuous c:=continuous_iff_continuousAt.mpr fun t=>(m t).continuousAt;let F:J->J:=fun t=>Z9 w (c t)*φ (c t)
   let F':J->J:=fun t=>G (c t)
   have gm:Continuous F:=(r.comp h4).mul (g.continuous.comp h4);have gl:∃M0:J,0<M0/\∀t:J,M0≤|t|->F t=0/\F' t=0:=by
    refine⟨M',gx,fun t ht=>?_⟩
    have g9:M<‖c t‖:=by
     have wq : |t|≤‖c t‖:=by
      have h1:=Dj (c t) i;simpa [c,Bb] using h1
     dsimp only[M'] at ht;linarith [C9 M 0]
    have hs:c t∉A6 (0:O (n+1)) M:=by rw[C4,Bn];linarith
    have wf:φ (c t)=0:=by by_contra w6;exact hs (hr (subset_tsupport _ w6))
    have wc:fderiv J φ (c t) (A4 i 1)=0:=by
     have h8:φ =ᶠ[𝓝 (c t)] fun _=>(0:J):=by
      have l:IsOpen {z:O (n+1) | M<‖z‖}:=Gh Az continuous_norm;filter_upwards [l.mem_nhds g9] with z hz;by_contra w6;have hm:=hr (subset_tsupport _ w6);rw[C4,Bn] at hm;linarith
     rw[h8.fderiv_eq,Hb];rfl
    simp[F,F',G,wf,wc]
   have hb:∀t:J,‖c t‖^2=t^2+∑k:Fin n,(y k)^2:=by
    intro t;rw[Co];have h1:∑j:Fin (n+1),‖(c t).ofLp j‖^2=‖(c t).ofLp i‖^2+∑k:Fin n,‖(c t).ofLp (i.succAbove k)‖^2:=Fin.sum_univ_succAbove (fun j=>‖(c t).ofLp j‖^2) i;rw[h1];simp[c,Bb,Hu]
   let r2:J:=∑k:Fin n,(y k)^2
   have gj:∃a b:J,a≤b/\∀t:J,t≠a->t≠b->HasDerivAt F (F' t) t:=by
    have q:∀t:J,‖c t‖≠1->HasDerivAt F (F' t) t:=by
     intro t hne1;have h1:=(hq (c t) hne1).comp_hasDerivAt t (m t);have h2:=((g.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t (m t)
     have wk:=h1.mul h2;refine wk.congr_deriv ?_;simp only[F',G,M2,Hr,Fh,Gi,F2,dotProduct,O4,Bv,D5,ite_mul,Fi,I8,mul_ite,F9,Dl,Dw,Bj,Oi]
    by_cases wi:r2≤1
    · let s:J:=√ (1-r2)
      refine⟨-s,s,by linarith [Cd (1-r2)],fun t hta htb=>q t ?_⟩
      intro h1;have hsq:t^2=1-r2:=by have:=hb t;rw[h1,Tq] at this;dsimp only[r2];linarith
      have hs2:s^2=1-r2:=Cs (by linarith)
      have wx:t=s\/t=-s:=sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      rcases wx with rfl | rfl
      · exact htb rfl
      · exact hta rfl
    · push_neg at wi
      refine⟨0,0,le_rfl,fun t _ _=>q t ?_⟩
      intro h1;have:=hb t;rw[h1,Tq] at this;dsimp only[r2] at wi;nlinarith [Bl t]
   have gc:Ac F' volume:=by
    have ge:Measurable (fun x:O (n+1)=>(Z8 uw x).ofLp i):=by
     have wy:Measurable (fun x:O (n+1)=>(uw.2 x).ofLp i):=((EuclideanSpace.proj i).continuous.comp h6).measurable;have g7:Measurable (Z5 (d:=n+1)):=((continuous_norm.measurable.pow_const 2).inv).smul measurable_id;have gu:Measurable (fun x:O (n+1)=>w (Z5 x)*fderiv J (χExt (n+1):O (n+1)->J) x (A4 i 1)+χExt (n+1) x*inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))):=by
      have h1:Measurable (fun x:O (n+1)=>w (Z5 x)):=h0.measurable.comp g7;have h2:Measurable (fun x:O (n+1)=>fderiv J (χExt (n+1):O (n+1)->J) x (A4 i 1)):=(((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (((χExt (n+1)).contDiff (n:=(⊤:ℕ∞))).continuous_fderiv (by simp))).measurable
      have h3:Measurable (fun x:O (n+1)=>Z6 x (A4 i 1)):=by
       unfold Z6;simp only[Ht,Dt,Fh,H5,Gi];refine (((continuous_norm.measurable.pow_const 2).inv).smul measurable_const).sub ?_;refine ((measurable_const.mul ((continuous_norm.measurable.pow_const 4).inv)).smul ?_);exact ((continuous_inner (𝕜:=J)).comp (continuous_id.prodMk (Az (y:=A4 i (1:J))))).measurable.smul
        measurable_id
      exact (h1.mul h2).add ((χExt (n+1)).continuous.measurable.mul (continuous_inner.measurable.comp ((h6.measurable.comp g7).prodMk h3)))
     have w8:(fun x:O (n+1)=>(Z8 uw x).ofLp i)=fun x=>if ‖x‖≤1 then (uw.2 x).ofLp i
      else if ‖x‖<2 then
       w (Z5 x)*fderiv J (χExt (n+1):O (n+1)->J) x (A4 i 1) +
       χExt (n+1) x*inner J (uw.2 (Z5 x)) (Z6 x (A4 i 1))
      else 0:=by
      ext x;unfold Z8;split_ifs <;> simp[uw]
     rw[w8];exact Mc (isClosed_le continuous_norm Az).measurableSet wy
      (Mc (Gh continuous_norm Az).measurableSet gu measurable_const)
    have wl:Measurable G:=(ge.mul g.continuous.measurable).add
     (r.measurable.mul (((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp (g.continuous_fderiv (by simp))).measurable)
    exact (wl.comp h4.measurable).aestronglyMeasurable
   obtain⟨C,hC⟩:=gz;exact Yo gm gl gj gc ⟨C,fun t=>hC (c t)⟩
  simp[ho]
 have h1:Af (fun x:O d=>(Z8 uw x).ofLp i*φ x) volume:=by
  have hg:Ae φ 2 volume:=g.continuous.memLp_of_hasCompactSupport f;have hh:Ae (fun x:O d=>(Z8 uw x).ofLp i) 2 volume:=h7.norm.mono'
   ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable h7.aestronglyMeasurable)
   (B4 fun x=>Dj (Z8 uw x) i)
  exact hh.integrable_mul hg
 have h2:Af (fun x:O d=>Z9 w x*fderiv J φ x (A4 i 1)) volume:=by
  have hi:Continuous (fun x:O d=>fderiv J φ x (A4 i 1)):=((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp
   (g.continuous_fderiv (by simp))
  have h9:Ae (fun x:O d=>fderiv J φ x (A4 i 1)) 2 volume:=hi.memLp_of_hasCompactSupport (Zu f (A4 i 1));exact g1.integrable_mul h9
 have wm:∫ x:O d,G x=(∫ x:O d,(Z8 uw x).ofLp i*φ x)+(∫ x:O d,Z9 w x*fderiv J φ x (A4 i 1)):=integral_add h1 h2;rw[gk] at wm;change ∫ x:O d,Z9 w x*fderiv J φ x (A4 i 1)=-(∫ x:O d,(Z8 uw x).ofLp i*φ x);linarith
lemma W1 {d:ℕ} (hd:1≤d) {u:Ab d}
 (hu:A9 (A6 (0:O d) 1) u) :
 A9 univ (Z3 d u):=by
 obtain⟨r,hp,hb⟩:=Yn hd;obtain⟨hj,h6,_⟩:=hb u hu.1 hu.2.1;refine⟨by
  simpa [B8] using hj,
  by simpa [B8] using h6,
  fun φ v k _ i=>?_⟩
 rw[B8];have t:Ae φ 2 volume:=v.continuous.memLp_of_hasCompactSupport k;have ho:Ah (fun x:O d=>fderiv J φ x (A4 i 1)):=((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp
  (v.continuous_fderiv (by simp))
 have n:Ae (fun x:O d=>fderiv J φ x (A4 i 1)) 2 volume:=ho.memLp_of_hasCompactSupport (Zu k (A4 i 1));let h7:J:=lpNorm φ 2 volume+lpNorm (fun x=>fderiv J φ x (A4 i 1)) 2 volume+1
 have g0:0<h7:=by
  dsimp only[h7];linarith [Zm (f:=φ) (p:=2) (μ:=volume),Zm (f:=fun x=>fderiv J φ x (A4 i 1)) (p:=2) (μ:=volume)]
 have hr:(∫ x:O d,(Z3 d u).1 x*fderiv J φ x (A4 i 1))+(∫ x:O d,((Z3 d u).2 x).ofLp i*φ x)=0:=by
  refine abs_eq_zero.mp (le_antisymm (Ei fun ε hε=>?_) (C6 _))
  rw[I9];let δ:J:=ε/(2*r*h7)
  have l:0<δ:=div_pos hε (by positivity)
  obtain⟨w,z,g6,g5⟩:=Yz hu δ l;let uw:Ab d:=(w,fun x=>A5 fun j:Fin d=>fderiv J w x (A4 j 1))
  have m:A9 univ (Z3 d uw):=X6 hd z;have hm:=m.2.2 φ v k (subset_univ _) i;rw[B8] at hm;have hq:Ah w:=z.continuous;have hi:Ah uw.2:=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
   (continuous_pi fun j=>((ContinuousLinearMap.apply J J (A4 j (1:J))).continuous).comp (z.continuous_fderiv (by simp)))
  have h9:Ae uw.1 2 (volume.restrict (A6 (0:O d) 1)):=by
   have q:=Bh (0:O d) 1;obtain⟨C,hC⟩:=q.exists_bound_of_continuousOn hq.continuousOn;have y:volume (A6 (0:O d) 1)<⊤:=(Gd F0).trans_lt q.measure_lt_top;haveI:IsFiniteMeasure (volume.restrict (A6 (0:O d) 1)):=⟨by simpa using y⟩
   refine (On (max C 0)).mono' hq.aestronglyMeasurable.restrict ?_
   filter_upwards [Dd Aw] with x hx
   exact (hC x (F0 hx)).trans (C9 C 0)
  have h8:Ae uw.2 2 (volume.restrict (A6 (0:O d) 1)):=by
   have q:=Bh (0:O d) 1;obtain⟨C,hC⟩:=q.exists_bound_of_continuousOn hi.continuousOn;have y:volume (A6 (0:O d) 1)<⊤:=(Gd F0).trans_lt q.measure_lt_top;haveI:IsFiniteMeasure (volume.restrict (A6 (0:O d) 1)):=⟨by simpa using y⟩
   refine (On (max C 0)).mono' hi.aestronglyMeasurable.restrict ?_
   filter_upwards [Dd Aw] with x hx
   exact (hC x (F0 hx)).trans (C9 C 0)
  let a:Ab d:=u-uw
  have b:=hb a (hu.1.sub h9) (hu.2.1.sub h8);have h5:sobolevNorm (A6 (0:O d) 1) a≤√ 2*δ:=by
   have gb:lpNorm a.1 2 (volume.restrict (A6 (0:O d) 1))≤δ:=by
    change lpNorm (u.1-uw.1) 2 (volume.restrict (A6 (0:O d) 1))≤δ;rw[Z0 (hu.1.sub h9).aestronglyMeasurable];have hh:u.1-uw.1=-(fun x=>w x-u.1 x):=by ext x;simp[uw]
    rw[hh,Ic];have hs:=Cv Bo g6;rwa [Be l.le] at hs
   have ga:lpNorm a.2 2 (volume.restrict (A6 (0:O d) 1))≤δ:=by
    change lpNorm (u.2-uw.2) 2 (volume.restrict (A6 (0:O d) 1))≤δ;rw[Z0 (hu.2.1.sub h8).aestronglyMeasurable];have hh:u.2-uw.2=-(fun x=>uw.2 x-u.2 x):=by ext x j;simp
    rw[hh,Ic];have hs:=Cv Bo g5;rwa [Be l.le] at hs
   unfold sobolevNorm;have g7:lpNorm a.1 2 (volume.restrict (A6 (0:O d) 1))^2+lpNorm a.2 2 (volume.restrict (A6 (0:O d) 1))^2≤(√ 2*δ)^2:=by
    rw[G0,Cs (by norm_num)]
    nlinarith [Zm (f:=a.1) (p:=2) (μ:=volume.restrict (A6 (0:O d) 1)),Zm (f:=a.2) (p:=2) (μ:=volume.restrict (A6 (0:O d) 1))]
   calc
    √ (lpNorm a.1 2 (volume.restrict (A6 (0:O d) 1))^2+lpNorm a.2 2 (volume.restrict (A6 (0:O d) 1))^2)≤√ ((√ 2*δ)^2):=Du g7
    _ = √ 2*δ:=G4 (by positivity)
  have ha:∀ {f g:O d->J},Ae f 2 volume->Ae g 2 volume ->
   |∫ x:O d,f x*g x|≤lpNorm f 2 volume*lpNorm g 2 volume:=by
   intro f g hf hg;have h1 : |∫ x:O d,f x*g x|≤∫ x:O d,‖f x*g x‖:=by rw[<- Bb];exact Fy _
   have h2:∫ x:O d,‖f x*g x‖=(∫⁻ x:O d,‖f x‖ₑ*‖g x‖ₑ).toReal:=by
    have g2:Af (fun x=>‖f x*g x‖) volume:=(hf.integrable_mul hg).norm;rw[integral_eq_lintegral_of_nonneg_ae (B4 fun _=>Bs _) g2.aestronglyMeasurable];congr 1;apply Cn;intro x;rw[B9,M8]
   have g8:(2:J).HolderConjugate 2:=by rw[Real.holderConjugate_iff];norm_num
   have hw:=Cp volume g8
    hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
   have y:(∫⁻ x:O d,‖f x‖ₑ^(2:J))^((1:J)/2)*(∫⁻ x:O d,‖g x‖ₑ^(2:J))^((1:J)/2)≠⊤:=by
    have hz:(∫⁻ x:O d,‖f x‖ₑ^(2:J))^((1:J)/2)=eLpNorm f 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
    have hy:(∫⁻ x:O d,‖g x‖ₑ^(2:J))^((1:J)/2)=eLpNorm g 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
    rw[hz,hy];exact Fu hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne
   have h3:=Cv y hw;rw[Dq] at h3;have hz:(∫⁻ x:O d,‖f x‖ₑ^(2:J))^((1:J)/2)=eLpNorm f 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
   have hy:(∫⁻ x:O d,‖g x‖ₑ^(2:J))^((1:J)/2)=eLpNorm g 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
   rw[hz,hy,<-Z0 hf.aestronglyMeasurable,<-Z0 hg.aestronglyMeasurable] at h3;exact h1.trans (h2.trans_le (by simpa [Eu] using h3))
  have c:Z3 d a=Z3 d u-Z3 d uw:=map_sub _ _ _;have g4:(∫ x:O d,(Z3 d u).1 x*fderiv J φ x (A4 i 1))-(∫ x:O d,(Z3 d uw).1 x*fderiv J φ x (A4 i 1))=∫ x:O d,(Z3 d a).1 x*fderiv J φ x (A4 i 1):=by
   have h4:Ae (Z3 d uw).1 2 volume:=by simpa [B8] using m.1
   have hv:Af (fun x:O d=>(Z3 d u).1 x*fderiv J φ x (A4 i 1)) volume:=hj.integrable_mul n;have ht:Af (fun x:O d=>(Z3 d uw).1 x*fderiv J φ x (A4 i 1)) volume:=h4.integrable_mul n;rw[<- integral_sub hv ht];congr 1;ext x;rw[c];simp[sub_mul]
  have hn:Ae (fun x:O d=>((Z3 d u).2 x).ofLp i) 2 volume:=h6.norm.mono'
   ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable h6.aestronglyMeasurable)
   (B4 fun x=>Dj _ i)
  have s:Ae (Z3 d uw).2 2 volume:=by simpa [B8] using m.2.1
  have h0:Ae (fun x:O d=>((Z3 d uw).2 x).ofLp i) 2 volume:=s.norm.mono'
   ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable s.aestronglyMeasurable)
   (B4 fun x=>Dj _ i)
  have e:Ae (fun x:O d=>((Z3 d a).2 x).ofLp i) 2 volume:=b.2.1.norm.mono'
   ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable b.2.1.aestronglyMeasurable)
   (B4 fun x=>Dj _ i)
  have g3:(∫ x:O d,((Z3 d u).2 x).ofLp i*φ x)-(∫ x:O d,((Z3 d uw).2 x).ofLp i*φ x)=∫ x:O d,((Z3 d a).2 x).ofLp i*φ x:=by
   have hv:Af (fun x:O d=>((Z3 d u).2 x).ofLp i*φ x) volume:=hn.integrable_mul t;have ht:Af (fun x:O d=>((Z3 d uw).2 x).ofLp i*φ x) volume:=h0.integrable_mul t;rw[<- integral_sub hv ht];congr 1;ext x;rw[c];simp[sub_mul]
  have he:(∫ x:O d,(Z3 d u).1 x*fderiv J φ x (A4 i 1))+(∫ x:O d,((Z3 d u).2 x).ofLp i*φ x)=(∫ x:O d,(Z3 d a).1 x*fderiv J φ x (A4 i 1))+(∫ x:O d,((Z3 d a).2 x).ofLp i*φ x):=by linarith
  rw[he];have hb1:=ha b.1 n;have hb2:=ha e t;have hl:lpNorm (Z3 d a).1 2 volume≤ sobolevNorm univ (Z3 d a):=by
   unfold sobolevNorm;rw[B8];exact Fm (by linarith [Bl (lpNorm (Z3 d a).2 2 volume)])
  have hk:lpNorm (fun x=>((Z3 d a).2 x).ofLp i) 2 volume≤ sobolevNorm univ (Z3 d a):=by
   have g1:lpNorm (fun x=>((Z3 d a).2 x).ofLp i) 2 volume≤lpNorm (Z3 d a).2 2 volume:=by
    rw[Z0 e.aestronglyMeasurable,Z0 b.2.1.aestronglyMeasurable];exact Cv b.2.1.eLpNorm_lt_top.ne
     (He (B4 fun x=>Dj _ i))
   unfold sobolevNorm;rw[B8];exact g1.trans (Fm (by linarith [Bl (lpNorm (Z3 d a).1 2 volume)]))
  have hc:sobolevNorm univ (Z3 d a)≤r*(√ 2*δ):=b.2.2.trans (B5 h5 hp.le)
  calc
   |(∫ x:O d,(Z3 d a).1 x*fderiv J φ x (A4 i 1))+(∫ x:O d,((Z3 d a).2 x).ofLp i*φ x)|≤|∫ x:O d,(Z3 d a).1 x*fderiv J φ x (A4 i 1)| +
    |∫ x:O d,((Z3 d a).2 x).ofLp i*φ x|:=O3 _ _
   _ ≤ sobolevNorm univ (Z3 d a)*(lpNorm (fun x=>fderiv J φ x (A4 i 1)) 2 volume+lpNorm φ 2 volume):=by
    have h1':lpNorm (Z3 d a).1 2 volume*lpNorm (fun x=>fderiv J φ x (A4 i 1)) 2 volume≤ sobolevNorm univ (Z3 d a)*lpNorm (fun x=>fderiv J φ x (A4 i 1)) 2 volume:=Bi hl (Zm _ _ _);have h2':lpNorm (fun x=>((Z3 d a).2 x).ofLp i) 2 volume*lpNorm φ 2 volume≤ sobolevNorm univ (Z3 d a)*lpNorm φ 2 volume:=Bi hk (Zm _ _ _);linarith
   _ ≤ (r*(√ 2*δ))*h7:=by
    refine G7 hc (by dsimp only[h7];linarith)
     (Hx (Zm _ _ _) (Zm _ _ _)) (by positivity)
   _ ≤ ε:=by
    have g9:√ 2≤2:=by
     calc
      √ 2≤√ 4:=Du (by norm_num)
      _ = 2:=by norm_num
    have heq:(r*(2*δ))*h7=ε:=by dsimp only[δ];field_simp
    have hnn:0≤r*h7*δ:=by positivity
    nlinarith
 linarith
lemma Xm {d:ℕ} (hd:1≤d) (x₀:O d) {r:J} (hr:0<r):∃(E:Ab d →ₗ[J] Ab d) (C_ext:J),0<C_ext/\∀u:Ab d,A9 (A6 x₀ r) u->A9 univ (E u)/\(∀x∈A6 x₀ r,(E u).1 x=u.1 x)/\sobolevNorm univ (E u)≤C_ext*sobolevNorm (A6 x₀ r) u:=by
 obtain⟨C0,j,f⟩:=Yn hd;let E:Ab d →ₗ[J] Ab d:=(Ze (-(r⁻¹•x₀)) r⁻¹).comp ((Z3 d).comp (Ze x₀ r))
 let C1:J:=max 1 r⁻¹*(r⁻¹)^(-(d:J)/2)
 let C2:J:=max 1 r*r^(-(d:J)/2)
 have g:0<C1:=mul_pos (lt_of_lt_of_le zero_lt_one (C9 _ _)) (D3 (inv_pos.mpr hr) _);have s:0<C2:=mul_pos (lt_of_lt_of_le zero_lt_one (C9 _ _)) (D3 hr _);refine⟨E,C1*C0*C2,by positivity,fun u hu=>?_⟩
 have b:(fun y:O d=>x₀+r•y) '' A6 (0:O d) 1=A6 x₀ r:=by rw[Xf x₀ hr,F9]
 have c:A9 (A6 (0:O d) 1) (Ze x₀ r u):=by
  refine Yb x₀ hr Aw ?_
  rwa [b]
 have t:A9 univ (Z3 d (Ze x₀ r u)):=W1 hd c;have a:(fun y:O d=>-(r⁻¹•x₀)+r⁻¹•y) '' univ=univ:=Yu _ (inv_pos.mpr hr);have p:A9 univ (E u):=by
  refine Yb (-(r⁻¹•x₀)) (inv_pos.mpr hr) MeasurableSet.univ ?_
  rwa [a]
 have q:∀x∈A6 x₀ r,(E u).1 x=u.1 x:=by
  intro x hx;have k:-(r⁻¹•x₀)+r⁻¹•x∈A6 (0:O d) 1:=by
   rw[C4,H2] at hx;rw[C4,Bn,show -(r⁻¹•x₀)+r⁻¹•x=r⁻¹•(x-x₀) by rw[smul_sub];abel,G1,Bd (inv_nonneg.mpr hr.le),Tj hr,F9]
   exact hx
  change (Z9 (Ze x₀ r u).1) (-(r⁻¹•x₀)+r⁻¹•x)=u.1 x;rw[Yg _ k];change u.1 (x₀+r•(-(r⁻¹•x₀)+r⁻¹•x))=u.1 x;rw[smul_add,smul_neg,smul_smul,smul_smul,mul_inv_cancel₀ hr.ne',Tv,Tv];simp
 have e:sobolevNorm univ (E u)≤C1*C0*C2*sobolevNorm (A6 x₀ r) u:=by
  have n:sobolevNorm univ (E u)≤C1*sobolevNorm univ (Z3 d (Ze x₀ r u)):=by
   have h:=Xa (-(r⁻¹•x₀)) (inv_pos.mpr hr) MeasurableSet.univ
    (by rwa [a]:A9 _ (Z3 d (Ze x₀ r u)))
   rwa [a] at h
  have m:sobolevNorm univ (Z3 d (Ze x₀ r u))≤C0*sobolevNorm (A6 (0:O d) 1) (Ze x₀ r u):=(f _ c.1 c.2.1).2.2;have l:sobolevNorm (A6 (0:O d) 1) (Ze x₀ r u)≤C2*sobolevNorm (A6 x₀ r) u:=by
   have h:=Xa x₀ hr Aw
    (by rwa [b]:A9 _ u)
   rwa [b] at h
  calc
   sobolevNorm univ (E u)≤C1*(C0*(C2*sobolevNorm (A6 x₀ r) u)):=n.trans (B5 (m.trans (B5 l j.le)) g.le)
   _ = C1*C0*C2*sobolevNorm (A6 x₀ r) u:=by ring
 exact⟨p,q,e⟩
theorem Qz {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r) :
 ∃C_sob:J,1≤C_sob/\∀u:Ab d,A9 Ω u->(∫⁻ x in Ω,‖u.1 x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal C_sob*ofReal (sobolevNorm Ω u):=by
 have q:(3:J)≤(d:J):=by exact_mod_cast hd
 have j:0<(d:J)-2:=by linarith
 let γ:J:=(2*(d:J)-2)/((d:J)-2)
 have g:0<γ:=div_pos (by linarith) j
 rcases hΩ with rfl | ⟨x₀,r,hr,rfl⟩
 · refine⟨max γ 1,le_max_right _ _,fun u hu=>?_⟩
   rw[B8];have h1:=Qy hd hu;have h2:(∫⁻ x:O d,‖u.2 x‖ₑ^(2:J))^((1:J)/2)≤ofReal (sobolevNorm univ u):=by
    have p:(∫⁻ x:O d,‖u.2 x‖ₑ^(2:J))^((1:J)/2)=eLpNorm u.2 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
    have c:eLpNorm u.2 2 volume≠⊤:=by simpa [B8] using hu.2.1.eLpNorm_lt_top.ne
    rw[p,<-Dy c];refine B7 ?_;have n:(eLpNorm u.2 2 volume).toReal=lpNorm u.2 2 (volume.restrict univ):=by rw[B8,Z0 (by simpa [B8] using hu.2.1.aestronglyMeasurable)]
    rw[n];unfold sobolevNorm;exact Fm (by linarith [Bl (lpNorm u.1 2 (volume.restrict univ))])
   exact h1.trans (G7 (B7 (C9 _ _)) h2 Ly Ly)
 · obtain⟨E,b,l,hE⟩:=Xm (by omega:1≤d) x₀ hr
   refine⟨max (γ*b) 1,le_max_right _ _,fun u hu=>?_⟩
   obtain⟨a,k,f⟩:=hE u hu;have m:∫⁻ x in A6 x₀ r,‖u.1 x‖ₑ^(2*(d:J)/((d:J)-2))≤∫⁻ x:O d,‖(E u).1 x‖ₑ^(2*(d:J)/((d:J)-2)):=by
    calc
     ∫⁻ x in A6 x₀ r,‖u.1 x‖ₑ^(2*(d:J)/((d:J)-2))=∫⁻ x in A6 x₀ r,‖(E u).1 x‖ₑ^(2*(d:J)/((d:J)-2)):=Gf Aw fun x hx=>by rw[k x hx]
     _ ≤ ∫⁻ x:O d,‖(E u).1 x‖ₑ^(2*(d:J)/((d:J)-2)):=Il _ _
   have hg:=Qy hd a;have e:(∫⁻ x:O d,‖(E u).2 x‖ₑ^(2:J))^((1:J)/2)≤ofReal (sobolevNorm univ (E u)):=by
    have p:(∫⁻ x:O d,‖(E u).2 x‖ₑ^(2:J))^((1:J)/2)=eLpNorm (E u).2 2 volume:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
    have c:eLpNorm (E u).2 2 volume≠⊤:=by simpa [B8] using a.2.1.eLpNorm_lt_top.ne
    rw[p,<-Dy c];refine B7 ?_;have n:(eLpNorm (E u).2 2 volume).toReal=lpNorm (E u).2 2 (volume.restrict univ):=by rw[B8,Z0 (by simpa [B8] using a.2.1.aestronglyMeasurable)]
    rw[n];unfold sobolevNorm;exact Fm (by linarith [Bl (lpNorm (E u).1 2 (volume.restrict univ))])
   calc
    (∫⁻ x in A6 x₀ r,‖u.1 x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤(∫⁻ x:O d,‖(E u).1 x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J))):=Bf m (by positivity)
    _ ≤ ofReal γ*ofReal (sobolevNorm univ (E u)):=hg.trans (Ca e _)
    _ ≤ ofReal γ*(ofReal b*ofReal (sobolevNorm (A6 x₀ r) u)):=Ca ((B7 f).trans_eq (Bp l.le)) _
    _ = ofReal (γ*b)*ofReal (sobolevNorm (A6 x₀ r) u):=by rw[<- Cy,<-Bp g.le]
    _ ≤ ofReal (max (γ*b) 1)*ofReal (sobolevNorm (A6 x₀ r) u):=Fg (B7 (C9 _ _)) _
theorem Y5 {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r) :
 ∃C_dom:J,0<C_dom/\∀(V:O d->J) (p:J),(d:J)/2≤p->(∀ᵐ x ∂(volume.restrict Ω),0≤V x)->Ae V (ofReal p) (volume.restrict Ω)->∀u:Ab d,A9 Ω u->Ae (multiply V u) 2 (volume.restrict Ω)/\lpNorm (multiply V u) 2 (volume.restrict Ω)≤C_dom*(lpNorm V (ofReal p) (volume.restrict Ω))^((1:J)/2)*sobolevNorm Ω u:=by
 obtain⟨b,k,hs⟩:=Qz hd hΩ;have c:0<b:=lt_of_lt_of_le zero_lt_one k;have hr:(3:J)≤(d:J):=by exact_mod_cast hd
 have h9:0<(d:J)-2:=by linarith
 let a:J:=2*(d:J)/((d:J)-2)
 refine⟨b,c,fun V p hp hk s u hu=>?_⟩
 have hb:1<p:=by linarith
 have l:0<p:=by linarith
 let μ:Measure (O d):=o Ω
 let q:J:=2*p/(p-1)
 have hl:0<p-1:=by linarith
 have ht:0<q:=by dsimp only[q];positivity
 have h3:p.HolderConjugate (q/2):=by
  rw[Real.holderConjugate_iff];refine⟨hb,?_⟩;dsimp only[q];have hh:p-1≠0:=by linarith
  field_simp [l.ne',hh];ring
 have he:(∫⁻ x,‖u.1 x‖ₑ^q ∂μ)^(1/q)≤ofReal b*ofReal (sobolevNorm Ω u):=by
  have ha:(∫⁻ x,‖u.1 x‖ₑ^(2:J) ∂μ)^((1:J)/2)≤ofReal (sobolevNorm Ω u):=by
   have hz:(∫⁻ x,‖u.1 x‖ₑ^(2:J) ∂μ)^((1:J)/2)=eLpNorm u.1 2 μ:=by rw[B2 (by norm_num) (by norm_num)];simp[Bg]
   rw[hz,<-Dy hu.1.eLpNorm_lt_top.ne];refine B7 ?_;rw[<- Z0 hu.1.aestronglyMeasurable];unfold sobolevNorm;exact Fm (by linarith [Bl (lpNorm u.2 2 μ)])
  have v:(∫⁻ x,‖u.1 x‖ₑ^a ∂μ)^(1/a)≤ofReal b*ofReal (sobolevNorm Ω u):=by
   have hn:1/a=((d:J)-2)/(2*(d:J)):=by dsimp only[a];field_simp
   rw[hn];exact hs u hu
  rcases eq_or_lt_of_le hp with hp_eq | hp_gt
  · have hf:q=a:=by
     subst hp_eq;dsimp only[q,a];field_simp
    rw[hf];exact v
  · let θ:J:=(d:J)/(2*p)
    have e:0<θ:=by dsimp only[θ];positivity
    have h6:θ<1:=by dsimp only[θ];rw[Tw (by positivity)];linarith
    have t:0<1-θ:=by linarith
    let r1:J:=2/((1-θ)*q)
    let r2:J:=a/(θ*q)
    have h2:(1-θ)*q/2+θ*q/a=1:=by
     dsimp only[θ,q,a];have hh:p-1≠0:=by linarith
     field_simp [l.ne',hh,h9.ne'];ring
    have h8:1<r1:=by
     have hy:0<θ*q/a:=by positivity
     have g0:(1-θ)*q/2<1:=by linarith
     dsimp only[r1];rw[M9 (by positivity)]
     linarith
    have h7:r1.HolderConjugate r2:=by
     rw[Real.holderConjugate_iff];refine⟨h8,?_⟩;dsimp only[r1,r2];rw[En,En];exact h2
    have h1:∀x:O d,‖u.1 x‖ₑ^q=‖u.1 x‖ₑ^((1-θ)*q)*‖u.1 x‖ₑ^(θ*q):=fun x=>by
     rw[<- Mj (x:=‖u.1 x‖ₑ) (y:=(1-θ)*q) (z:=θ*q) (by positivity) (by positivity)]
     congr 1;ring
    have n:=Cp μ h7
     (f:=fun x=>‖u.1 x‖ₑ^((1-θ)*q))
     (g:=fun x=>‖u.1 x‖ₑ^(θ*q))
     (hu.1.aestronglyMeasurable.enorm.pow_const _)
     (hu.1.aestronglyMeasurable.enorm.pow_const _)
    have hq:∀x,(‖u.1 x‖ₑ^((1-θ)*q))^r1=‖u.1 x‖ₑ^(2:J):=fun x=>by rw[<- Bt];congr 1;dsimp only[r1];field_simp
    have ho:∀x,(‖u.1 x‖ₑ^(θ*q))^r2=‖u.1 x‖ₑ^a:=fun x=>by rw[<- Bt];congr 1;dsimp only[r2];field_simp
    simp_rw[hq,ho] at n;have hc:∫⁻ x,‖u.1 x‖ₑ^q ∂μ≤(∫⁻ x,‖u.1 x‖ₑ^(2:J) ∂μ)^(1/r1)*(∫⁻ x,‖u.1 x‖ₑ^a ∂μ)^(1/r2):=by simpa only[Eu,<-h1] using n
    have w:=Bf hc (show (0:J)≤1/q by positivity)
    rw[Bq _ _ (by positivity),<-Bt,<-Bt] at w
    have hj:(1/r1)*(1/q)=((1:J)/2)*(1-θ):=by dsimp only[r1];field_simp
    have hi:(1/r2)*(1/q)=(1/a)*θ:=by dsimp only[r2];field_simp
    rw[hj,hi,Bt,Bt] at w
    calc
     (∫⁻ x,‖u.1 x‖ₑ^q ∂μ)^(1/q)≤(ofReal (sobolevNorm Ω u))^(1-θ)*(ofReal b*ofReal (sobolevNorm Ω u))^θ:=w.trans (G7 (Bf ha t.le) (Bf v e.le) Ly Ly)
     _ = (ofReal b)^θ*ofReal (sobolevNorm Ω u):=by rw[Bq _ _ e.le,mul_left_comm,<-Mj (x:=ofReal (sobolevNorm Ω u)) (y:=1-θ) (z:=θ) t.le e.le,Tz,Ch]
     _ ≤ ofReal b*ofReal (sobolevNorm Ω u):=by
      refine Fg ?_ _
      rw[B0 c.le e.le];exact B7 (Real.rpow_le_self_of_one_le k h6.le)
 have m:Ac (multiply V u) μ:=(Real.continuous_sqrt.comp_aestronglyMeasurable s.aestronglyMeasurable).mul
  hu.1.aestronglyMeasurable
 have h4:∫⁻ x,‖multiply V u x‖ₑ^(2:J) ∂μ≤(∫⁻ x,‖V x‖ₑ^p ∂μ)^(1/p)*((∫⁻ x,‖u.1 x‖ₑ^q ∂μ)^(1/q))^(2:J):=by
  have hw:∀ᵐ x ∂μ,‖multiply V u x‖ₑ^(2:J)=‖V x‖ₑ*‖u.1 x‖ₑ^(2:J):=by
   filter_upwards [hk] with x hx
   unfold multiply;rw[M8,Bq _ _ (by positivity)]
   congr 1
   rw[<- B9,<-B9,Bd (Cd _),Bd hx,B0 (Cd _) (by positivity),
    Cq,Cs hx]
  rw[D6 hw];have n:=Cp μ h3
   (f:=fun x=>‖V x‖ₑ)
   (g:=fun x=>‖u.1 x‖ₑ^(2:J))
   s.aestronglyMeasurable.enorm (hu.1.aestronglyMeasurable.enorm.pow_const _)
  have hg:∀x,(‖u.1 x‖ₑ^(2:J))^(q/2)=‖u.1 x‖ₑ^q:=fun x=>by rw[<- Bt];congr 1;ring
  simp_rw[hg] at n;refine n.trans_eq ?_;congr 1;rw[<- Bt];congr 1;field_simp
 have h0:(∫⁻ x,‖V x‖ₑ^p ∂μ)^(1/p)=eLpNorm V (ofReal p) μ:=by rw[B2 (ENNReal.ofReal_pos.mpr l).ne' Bo,Be l.le]
 have j:eLpNorm (multiply V u) 2 μ≤(eLpNorm V (ofReal p) μ)^((1:J)/2)*(ofReal b*ofReal (sobolevNorm Ω u)):=by
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg]
  calc
   (∫⁻ x,‖multiply V u x‖ₑ^(2:J) ∂μ)^((1:J)/2)≤((∫⁻ x,‖V x‖ₑ^p ∂μ)^(1/p)*((∫⁻ x,‖u.1 x‖ₑ^q ∂μ)^(1/q))^(2:J))^((1:J)/2):=Bf h4 (by positivity)
   _ = (eLpNorm V (ofReal p) μ)^((1:J)/2)*((∫⁻ x,‖u.1 x‖ₑ^q ∂μ)^(1/q)):=by
    rw[Bq _ _ (by positivity),h0,<-Bt]
    norm_num
   _ ≤ (eLpNorm V (ofReal p) μ)^((1:J)/2)*(ofReal b*ofReal (sobolevNorm Ω u)):=Ca he _
 have hm:Ae (multiply V u) 2 μ:=⟨m,j.trans_lt (G9 (Dk (by positivity) s.eLpNorm_lt_top.ne)
  (G9 ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
 refine⟨hm,?_⟩
 rw[Z0 m];have h5:(eLpNorm V (ofReal p) μ)^((1:J)/2)*(ofReal b*ofReal (sobolevNorm Ω u))≠⊤:=Fu (Dk (by positivity) s.eLpNorm_lt_top.ne).ne
  (Fu Bo Bo)
 have hv:=Cv h5 j;rw[Dq,Dq,<-Fz,Be c.le,Be (W6 Ω u),<-Z0 s.aestronglyMeasurable] at hv;linarith
theorem Xg {d:ℕ} (hd:3≤d) (x₀:O d) {r:J} (hr:0<r):∃b:J,0<b/\∀(W:O d->J) (k:ℕ),1≤k->(∀ᵐ x ∂(volume.restrict (A6 x₀ r)),0≤W x)->Ae W (ofReal ((d:J)/2)) (volume.restrict (A6 x₀ r))->A8 (A6 x₀ r) W k≤b*A8 univ ((A6 x₀ r).indicator W) k:=by
 obtain⟨E,b,f,hE⟩:=Xm (by omega:1≤d) x₀ hr
 obtain⟨h6,p,c⟩:=Y5 hd (Ω:=univ) (Hw rfl);refine⟨b,f,fun W k hk h4 h5=>?_⟩;let B:Set (O d):=A6 x₀ r
 have w:Aj B:=Aw;have l:∀ᵐ x ∂(volume.restrict univ),0≤B.indicator W x:=by
  rw[B8];have h1:∀ᵐ x,x∈B->0≤W x:=(ae_restrict_iff' w).mp h4;filter_upwards [h1] with x hx;by_cases h2:x∈B
  · rw[Ba h2];exact hx h2
  · rw[B6 h2]
 have n:Ae (B.indicator W) (ofReal ((d:J)/2)) (volume.restrict univ):=by
  rw[B8];exact (Cr w).mpr h5
 let S_univ:Set J:={a:J | 0≤a/\∃(m:ℕ),m<k /\
  ∃(v:Fin m->O d->J) (L:Fin m->Ab d →ₗ[J] J),(∀i,Ae (v i) 2 (volume.restrict univ)/\Aa univ (L i))/\∀u,A9 univ u->lpNorm (fun x=>multiply (B.indicator W) u x-∑i,L i u*v i x)
   2 (volume.restrict univ)≤a*sobolevNorm univ u}
 have hb:S_univ.Nonempty:=by
  let a0:J:=h6*(lpNorm (B.indicator W) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2)
  refine⟨a0,mul_nonneg p.le (Bc (Zm _ _ _) _),0,by omega,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun u hu=>?_⟩
  simpa [Finset.sum_empty,a0] using (c (B.indicator W) ((d:J)/2) le_rfl l n u hu).2
 have t:∀a∈S_univ,A8 B W k≤b*a:=by
  intro a ⟨ha0,m,hmk,v,L,hvL,h9⟩;have hc:∀i:Fin m,Aa B ((L i).comp E):=fun i=>by
   obtain⟨Ci,h0,he⟩:=(hvL i).2;refine⟨Ci*b,mul_nonneg h0 f.le,fun u hu=>?_⟩;obtain⟨j,_,g⟩:=hE u hu
   calc
    |L i (E u)|≤Ci*sobolevNorm univ (E u):=he (E u) j
    _ ≤ Ci*(b*sobolevNorm B u):=B5 g h0
    _ = Ci*b*sobolevNorm B u:=by ring
  refine Zl hmk (mul_nonneg f.le ha0) v
   (fun i=>(L i).comp E)
   (fun i=>by
    have h7:Ae (v i) 2 volume:=by simpa [B8] using (hvL i).1
    exact⟨h7.restrict B,hc i⟩)
   fun u hu=>?_
  obtain⟨j,z,g⟩:=hE u hu;have y:(fun x=>multiply W u x-∑i,((L i).comp E) u*v i x) =ᵐ[volume.restrict B]
   (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x):=by
   filter_upwards [Dd w] with x hx
   simp[multiply,Ba hx,z x hx]
  rw[Qm y];have e:Ae (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x)
   2 (volume.restrict univ):=by
   have s:=(c (B.indicator W) ((d:J)/2) le_rfl l n (E u) j).1;have q:Ae (fun x=>∑i,L i (E u)*v i x) 2 (volume.restrict univ):=Hp Ad fun i _=>(hvL i).1.const_mul (L i (E u));exact s.sub q
  have h3:lpNorm (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x)
   2 (volume.restrict B) ≤
   lpNorm (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x)
    2 (volume.restrict univ):=by
   rw[Z0 (e.aestronglyMeasurable.mono_measure (Dp (subset_univ B) le_rfl)),Z0 e.aestronglyMeasurable];exact Cv e.eLpNorm_lt_top.ne
    (Df _ (Dp (subset_univ B) le_rfl))
  calc
   lpNorm (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x) 2 (volume.restrict B)≤lpNorm (fun x=>multiply (B.indicator W) (E u) x-∑i,L i (E u)*v i x)
    2 (volume.restrict univ):=h3
   _ ≤ a*sobolevNorm univ (E u):=h9 (E u) j
   _ ≤ a*(b*sobolevNorm B u):=B5 g ha0
   _ = b*a*sobolevNorm B u:=by ring
 have h8:A8 B W k/b≤ sInf S_univ:=Pl hb fun a ha=>(L4 f).mpr (by linarith [t a ha])
 exact (L4 f).mp h8 |>.trans_eq (Fa _ _)
def box {d:ℕ} (a L:Fin d->J):Set (O d) :=
 {x:O d | ∀i:Fin d,a i≤x.ofLp i/\x.ofLp i<a i+L i}
def Zo {d:ℕ} (a:O d) (L:J):Set (O d):=box a.ofLp (fun _=>L)
noncomputable def Z2 {d:ℕ} (S:Set (O d)) (f:O d->J):J:=(volume S).toReal⁻¹*∫ x in S,f x
lemma Zw {d:ℕ} (a L:Fin d->J):Aj (box a L):=by
 have b:box a L=⋂ i:Fin d,{x:O d | a i≤x.ofLp i/\x.ofLp i<a i+L i}:=by ext x;simp[box]
 rw[b];refine Lw fun i=>?_;have hc:Ah (fun x:O d=>x.ofLp i):=(EuclideanSpace.proj i).continuous;exact (isClosed_le Az hc).measurableSet.inter
  (Gh hc Az).measurableSet
lemma Za {d:ℕ} (a:O d) (L:J):Aj (Zo a L):=Zw a.ofLp (fun _=>L)
lemma Wp {d:ℕ} (a L:Fin d->J) (hL:∀i,0≤L i):volume (box a L)=ofReal (∏i:Fin d,L i):=by
 have f:=Cb (Fin d);let b:Set (Fin d->J):=Set.univ.pi fun i=>Ico (a i) (a i+L i)
 have e:(MeasurableEquiv.toLp 2 (Fin d->J)).symm ⁻¹' b=box a L:=by ext x;simp[b,box,Tr]
 rw[<- e,f.measure_preimage (Dg fun i=>Fd).nullMeasurableSet];change (Measure.pi fun _:Fin d=>(volume:Measure J)) b=ofReal (∏i:Fin d,L i);rw[Hj];have c:∏i:Fin d,volume (Ico (a i) (a i+L i))=∏i:Fin d,ofReal (L i):=by congr 1;ext i;rw[Hf,Hl]
 rw[c,ENNReal.ofReal_prod_of_nonneg (fun i _=>hL i)]
lemma Zy {d:ℕ} (a:O d) {L:J} (hL:0≤L):volume (Zo a L)=ofReal (L^d):=by rw[Zo,Wp _ _ (fun _=>hL),Hg,Dm,Di]
lemma Yv {d:ℕ} (a L:Fin d->J) (hL:∀i,0≤L i):volume (box a L)<⊤:=by rw[Wp a L hL];exact ENNReal.ofReal_lt_top
lemma Qt {d:ℕ} (a L:Fin d->J) (hL:∀i,0<L i):0<(volume (box a L)).toReal:=by
 rw[Wp a L (fun i=>(hL i).le),Be (Pf fun i _=>(hL i).le)];exact Finset.prod_pos fun i _=>hL i
lemma Zb {d:ℕ} (a L:Fin d->J) (hL:∀i,0≤L i):∃R:J,box a L⊆A7 (0:O d) R:=by
 let M:J:=∑i:Fin d,(|a i|+L i)
 refine⟨M,fun x hx=>?_⟩
 rw[Metric.mem_closedBall,Bn];have hsq:‖x‖^2≤M^2:=by
  rw[Co];have b:∀i:Fin d,‖x.ofLp i‖≤|a i|+L i:=fun i=>by
   have ⟨h1,h2⟩:=hx i;rw[Bb,Em];constructor <;> linarith [neg_abs_le (a i),N8 (a i),hL i]
  calc
   ∑i:Fin d,‖x.ofLp i‖^2≤∑i:Fin d,(|a i|+L i)^2:=C5 fun i _=>Fb (Bs _) (b i) 2
   _ ≤ (∑i:Fin d,(|a i|+L i))^2:=L5 fun i _=>Hx (C6 _) (hL i)
 nlinarith [Bs x,show 0≤M from Cl fun i _=>Hx (C6 _) (hL i)]
lemma Ym {d:ℕ} (a:O d) {L:J} (hL:0<L):Zo a L=(fun y:O d=>a+L•y) '' Zo (0:O d) 1:=by
 ext x
 constructor
 · intro hx
   refine⟨L⁻¹•(x-a),fun i=>?_,by simp[smul_smul,mul_inv_cancel₀ hL.ne']⟩
   have ⟨h1,h2⟩:=hx i;simp only[Cg,Iv,Ct,Hz,Bw,Li,Pi.zero_apply,I9];refine⟨mul_nonneg (inv_nonneg.mpr hL.le) (by linarith),?_⟩
   rw[Tj hL,F9];linarith
 · rintro ⟨y,hy,rfl⟩ i
   have ⟨h1,h2⟩:=hy i;simp only[Li,Pi.zero_apply,I9] at h1 h2;simp only[D2,Cg,Pi.add_apply,Ct,Bw];exact⟨by nlinarith,by nlinarith⟩
lemma Q8 {d:ℕ} (a L:Fin d->J) (hL:∀i,0<L i)
 {f:O d->J} (g1:Ah f) (k:Fin d) :
 ∫ x in box a L,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),f (A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x.ofLp j else y.ofLp j)) =
 (volume (box a L)).toReal*∫ z in box a L,f z:=by
 have hr:Aj (box a L):=Zw a L;let b:(Fin d->J)->J:=fun z=>f (A5 z)
 let l:Set (Fin d->J):=Set.univ.pi fun i=>Ico (a i) (a i+L i)
 let n:Measure (Fin d->J):=Measure.pi fun i=>o (Ico (a i) (a i+L i))
 have r:∀i:Fin d,IsFiniteMeasure (o (Ico (a i) (a i+L i))):=fun i=>⟨by rw[C8,Hf];exact ENNReal.ofReal_lt_top⟩
 haveI:IsFiniteMeasure n:=⟨by
  rw[show (univ:Set (Fin d->J))=Set.univ.pi fun _=>univ by ext;simp,Hj]
  exact ENNReal.prod_lt_top fun i _=>by rw[C8,Hf];exact ENNReal.ofReal_lt_top⟩
 have v:n=(volume:Measure (Fin d->J)).restrict l:=by
  refine Ed fun s hs=>?_
  rw[Ds (Dg hs)];have hn:Set.univ.pi s∩l=Set.univ.pi fun i=>s i∩Ico (a i) (a i+L i):=by ext z;simp[l,Set.mem_pi,forall_and]
  rw[hn];change (Measure.pi fun _:Fin d=>(volume:Measure J)) _ = _;rw[Hj];congr 1;ext i;rw[Ds (hs i)]
 have m:MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d->J)) n (o (box a L)):=by
  have g0:=(Cb (Fin d)).symm;have hj:(MeasurableEquiv.toLp 2 (Fin d->J)) ⁻¹' (box a L)=l:=by ext z;simp[box,l,Tr]
  rw[v,<-hj];exact g0.restrict_preimage hr
 let h9:Measure J:=o (Ico (a k) (a k+L k))
 haveI:IsFiniteMeasure h9:=r k
 let Φ:(Fin d->J) × (Fin d->J) × J->(Fin d->J) × (Fin d->J) × J:=fun ⟨x,y,t⟩=>(fun j=>if j<k then x j else if j=k then t else y j,fun j=>if j<k then y j else if j=k then x k else x j,y k)
 let Ψ:(Fin d->J) × (Fin d->J) × J->(Fin d->J) × (Fin d->J) × J:=fun ⟨z,w,s⟩=>(fun j=>if j<k then z j else w j,fun j=>if j<k then w j else if j=k then s else z j,z k)
 have hw:∀p,Φ (Ψ p)=p:=by
  rintro ⟨z,w,s⟩
  refine Pn (funext fun j=>?_) (Pn (funext fun j=>?_) ?_)
  · dsimp only[Φ,Ψ]
    by_cases h1:j<k
    · simp[h1]
    · by_cases h2:j=k
      · subst h2;simp
      · simp[h1,h2]
  · dsimp only[Φ,Ψ]
    by_cases h1:j<k
    · simp[h1]
    · by_cases h2:j=k
      · subst h2;simp
      · simp[h1,h2]
  · dsimp only[Φ,Ψ];simp
 have hv:∀p,Ψ (Φ p)=p:=by
  rintro ⟨x,y,t⟩
  refine Pn (funext fun j=>?_) (Pn (funext fun j=>?_) ?_)
  · dsimp only[Φ,Ψ]
    by_cases h1:j<k
    · simp[h1]
    · by_cases h2:j=k
      · subst h2;simp
      · simp[h1,h2]
  · dsimp only[Φ,Ψ]
    by_cases h1:j<k
    · simp[h1]
    · by_cases h2:j=k
      · subst h2;simp
      · simp[h1,h2]
  · dsimp only[Φ,Ψ];simp
 have h5:Measurable Φ:=by
  refine Mr (F5 _ fun j=>?_)
   (Mr (F5 _ fun j=>?_) ((Cu k).comp (measurable_fst.comp measurable_snd)))
  · split_ifs
    · exact (Cu j).comp measurable_fst
    · exact measurable_snd.comp measurable_snd
    · exact (Cu j).comp (measurable_fst.comp measurable_snd)
  · split_ifs
    · exact (Cu j).comp (measurable_fst.comp measurable_snd)
    · exact (Cu k).comp measurable_fst
    · exact (Cu j).comp measurable_fst
 have hf:Measurable Ψ:=by
  refine Mr (F5 _ fun j=>?_)
   (Mr (F5 _ fun j=>?_) ((Cu k).comp measurable_fst))
  · split_ifs
    · exact (Cu j).comp measurable_fst
    · exact (Cu j).comp (measurable_fst.comp measurable_snd)
  · split_ifs
    · exact (Cu j).comp (measurable_fst.comp measurable_snd)
    · exact measurable_snd.comp measurable_snd
    · exact (Cu j).comp measurable_fst
 let h0:((Fin d->J) × (Fin d->J) × J) ≃ᵐ ((Fin d->J) × (Fin d->J) × J):=⟨⟨Φ,Ψ,hv,hw⟩,h5,hf⟩
 let h7:Measure ((Fin d->J) × (Fin d->J) × J):=n.prod (n.prod h9)
 have hc:MeasurePreserving h0 h7 h7:=by
  refine⟨h5,?_⟩
  let ν:Fin d ⊕ Fin d ⊕ Unit->Measure J:=fun c=>match c with
   | Sum.inl j=>o (Ico (a j) (a j+L j))
   | Sum.inr (Sum.inl j)=>o (Ico (a j) (a j+L j))
   | Sum.inr (Sum.inr ())=>o (Ico (a k) (a k+L k))
  haveI:∀c,IsFiniteMeasure (ν c):=fun c=>match c with
   | Sum.inl j=>r j
   | Sum.inr (Sum.inl j)=>r j
   | Sum.inr (Sum.inr ())=>r k
  let σ:(Fin d ⊕ Fin d ⊕ Unit) ≃ (Fin d ⊕ Fin d ⊕ Unit) :=
   { toFun:=fun c=>match c with
      | Sum.inl j=>if j<k then Sum.inl j else if j=k then Sum.inr (Sum.inl k) else Sum.inr (Sum.inl j)
      | Sum.inr (Sum.inl j)=>if j<k then Sum.inr (Sum.inl j) else if j=k then Sum.inr (Sum.inr ()) else Sum.inl j
      | Sum.inr (Sum.inr ())=>Sum.inl k
     invFun:=fun c=>match c with
      | Sum.inl j=>if j<k then Sum.inl j else if j=k then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl j)
      | Sum.inr (Sum.inl j)=>if j<k then Sum.inr (Sum.inl j) else if j=k then Sum.inl k else Sum.inl j
      | Sum.inr (Sum.inr ())=>Sum.inr (Sum.inl k)
     left_inv:=fun c=>by
      cases c with
      | inl j =>
       dsimp only;by_cases h1:j<k
       · simp[h1]
       · by_cases h2:j=k
         · subst h2;simp
         · simp[h1,h2]
      | inr c' =>
       cases c' with
       | inl j =>
        dsimp only;by_cases h1:j<k
        · simp[h1]
        · by_cases h2:j=k
          · subst h2;simp
          · simp[h1,h2]
       | inr u=>cases u;simp
     right_inv:=fun c=>by
      cases c with
      | inl j =>
       dsimp only;by_cases h1:j<k
       · simp[h1]
       · by_cases h2:j=k
         · subst h2;simp
         · simp[h1,h2]
      | inr c' =>
       cases c' with
       | inl j =>
        dsimp only;by_cases h1:j<k
        · simp[h1]
        · by_cases h2:j=k
          · subst h2;simp
          · simp[h1,h2]
       | inr u=>cases u;simp }
  have hu:(fun c=>ν (σ c))=ν:=by
   funext c
   cases c with
   | inl j =>
    dsimp only[σ,ν,Equiv.coe_fn_mk];by_cases h1:j<k
    · rw[if_pos h1]
    · rw[if_neg h1]
      by_cases h2:j=k
      · subst h2;rw[if_pos rfl]
      · rw[if_neg h2]
   | inr c' =>
    cases c' with
    | inl j =>
     dsimp only[σ,ν,Equiv.coe_fn_mk];by_cases h1:j<k
     · rw[if_pos h1]
     · rw[if_neg h1]
       by_cases h2:j=k
       · subst h2;rw[if_pos rfl]
       · rw[if_neg h2]
    | inr u=>cases u;rfl
  have hm:MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _=>J) σ)
   (Measure.pi ν) (Measure.pi ν):=by
   have h:=measurePreserving_piCongrLeft ν σ;rwa [hu] at h
  let e:((Fin d->J) × (Fin d->J) × J) ≃ᵐ (Fin d ⊕ Fin d ⊕ Unit->J) :=
   { toFun:=fun p c=>match c with
      | Sum.inl j=>p.1 j
      | Sum.inr (Sum.inl j)=>p.2.1 j
      | Sum.inr (Sum.inr ())=>p.2.2
     invFun:=fun g=>(fun j=>g (Sum.inl j),fun j=>g (Sum.inr (Sum.inl j)),g (Sum.inr (Sum.inr ())))
     left_inv:=fun ⟨x,y,t⟩=>rfl
     right_inv:=fun g=>by funext c;rcases c with j | (j | ⟨⟩) <;> rfl
     measurable_toFun:=F5 _ fun c=>by
      rcases c with j | (j | ⟨⟩)
      · exact (Cu j).comp measurable_fst
      · exact (Cu j).comp (measurable_fst.comp measurable_snd)
      · exact measurable_snd.comp measurable_snd
     measurable_invFun:=(F5 _ fun j=>Cu _).prodMk
      ((F5 _ fun j=>Cu _).prodMk (Cu _)) }
  have h6:MeasurePreserving e h7 (Measure.pi ν):=by
   refine⟨e.measurable,?_⟩
   symm
   refine Ed fun s hs=>?_
   rw[Pz e.measurable (Dg hs)];have hj:e ⁻¹' (Set.univ.pi s)=(Set.univ.pi fun j=>s (Sum.inl j)) ×ˢ
    ((Set.univ.pi fun j=>s (Sum.inr (Sum.inl j))) ×ˢ s (Sum.inr (Sum.inr ()))):=by
    ext ⟨x,y,t⟩
    simp only[T9,Set.mem_pi,Pp,forall_true_left,Set.mem_prod,e];constructor
    · intro h;exact⟨fun j=>h (Sum.inl j),fun j=>h (Sum.inr (Sum.inl j)),h (Sum.inr (Sum.inr ()))⟩
    · rintro ⟨h1,h2,h3⟩ c;rcases c with j | (j | ⟨⟩)
      · exact h1 j
      · exact h2 j
      · exact h3
   rw[hj,Py,Py,Hj,Hj];rw[N2,N2];simp[Fintype.prod_unique,ν,n,h9]
  have hl:(h0:_->_)=e.symm ∘ (MeasurableEquiv.piCongrLeft (fun _=>J) σ) ∘ e:=by
   have hx:∀g c,MeasurableEquiv.piCongrLeft (fun _=>J) σ g c=g (σ.symm c):=fun g c=>by simp[MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
   funext ⟨x,y,t⟩
   refine Pn (funext fun j=>?_) (Pn (funext fun j=>?_) ?_)
   · simp only[M2,h0,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
     change (Φ (x,y,t)).1 j=(MeasurableEquiv.piCongrLeft (fun _=>J) σ (e (x,y,t))) (Sum.inl j);rw[hx];dsimp only[Φ,σ,e,Equiv.coe_fn_symm_mk,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk];by_cases h1:j<k
     · rw[if_pos h1,if_pos h1]
     · rw[if_neg h1,if_neg h1]
       by_cases h2:j=k
       · subst h2;rw[if_pos rfl,if_pos rfl]
       · rw[if_neg h2,if_neg h2]
   · simp only[M2,h0,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
     change (Φ (x,y,t)).2.1 j=(MeasurableEquiv.piCongrLeft (fun _=>J) σ (e (x,y,t))) (Sum.inr (Sum.inl j));rw[hx];dsimp only[Φ,σ,e,Equiv.coe_fn_symm_mk,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk];by_cases h1:j<k
     · rw[if_pos h1,if_pos h1]
     · rw[if_neg h1,if_neg h1]
       by_cases h2:j=k
       · subst h2;rw[if_pos rfl,if_pos rfl]
       · rw[if_neg h2,if_neg h2]
   · simp only[M2,h0,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
     change (Φ (x,y,t)).2.2=(MeasurableEquiv.piCongrLeft (fun _=>J) σ (e (x,y,t))) (Sum.inr (Sum.inr ()));rw[hx];rfl
  have hh:=(h6.symm.comp (hm.comp h6)).map_eq;change Measure.map (h0:_->_) h7=h7;rw[hl];exact hh
 have hg:∀(x y:Fin d->J) (t:J),b (Φ (x,y,t)).1=f (A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x j else y j):=by
  intro x y t;dsimp only[b,Φ];congr 2;ext j;by_cases h1:j<k
  · have g4:j≠k:=ne_of_lt h1
    have hy:j.1<k.1:=h1;rw[if_pos h1,if_neg g4,if_pos hy]
  · by_cases h2:j=k
    · subst h2;rw[if_neg h1,if_pos rfl,if_pos rfl]
    · have hy:¬j.1<k.1:=h1
      rw[if_neg h1,if_neg h2,if_neg h2,if_neg hy]
 have ha:Ah b:=g1.comp (EuclideanSpace.equiv (Fin d) J).symm.continuous;have h8:Af (fun p:(Fin d->J) × (Fin d->J) × J=>b p.1) h7:=by
  have hb:IsCompact (Set.univ.pi fun i:Fin d=>Icc (a i) (a i+L i)):=isCompact_univ_pi fun i=>Ll;obtain⟨C,hC⟩:=hb.exists_bound_of_continuousOn ha.continuousOn;refine (Le (max C 0)).mono' (ha.comp continuous_fst).aestronglyMeasurable ?_;have ht:∀ᵐ z:Fin d->J ∂n,z∈l:=by rw[v];exact Dd (Dg fun _=>Fd)
  filter_upwards [D0 Measure.quasiMeasurePreserving_fst ht] with p hp
  exact (hC p.1 fun i _=>Fq (hp i (Pp i))).trans (C9 C 0)
 have h4:Af (fun p:(Fin d->J) × (Fin d->J) × J=>b (h0 p).1) h7:=(hc.integrable_comp_emb h0.measurableEmbedding).mpr h8;have hi:∫ x in box a L,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),f (A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x.ofLp j else y.ofLp j))=(L k)⁻¹*∫ p:(Fin d->J) × (Fin d->J) × J,b (h0 p).1 ∂h7:=by
  have h1:∀x:O d,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),f (A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x.ofLp j else y.ofLp j))=(L k)⁻¹*∫ y in box a L,∫ t in Ico (a k) (a k+L k),f (A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x.ofLp j else y.ofLp j)
   := fun x=>integral_const_mul _ _
  simp_rw[h1,integral_const_mul];congr 1;rw[<- m.integral_comp'];simp_rw[<- m.integral_comp'];rw[P1 _ h4];congr 1;ext x;have ho:Af (fun q:(Fin d->J) × J=>b (h0 (x,q)).1) (n.prod h9):=by
   have hk:Ah (fun q:(Fin d->J) × J=>b (h0 (x,q)).1):=by
    have hz:Ah (fun q:(Fin d->J) × J=>(Φ (x,q)).1):=continuous_pi fun j=>by
     dsimp only[Φ];split_ifs
     · exact Az
     · exact continuous_snd
     · exact (continuous_apply j).comp continuous_fst
    exact ha.comp hz
   have hb:IsCompact ((Set.univ.pi fun i:Fin d=>Icc (a i) (a i+L i)) ×ˢ Icc (a k) (a k+L k)):=(isCompact_univ_pi fun _=>Ll).prod Ll;obtain⟨C,hC⟩:=hb.exists_bound_of_continuousOn hk.continuousOn;refine (Le (max C 0)).mono' hk.aestronglyMeasurable ?_;have g3:∀ᵐ y:Fin d->J ∂n,y∈l:=by rw[v];exact Dd (Dg fun _=>Fd)
   have g2:∀ᵐ t:J ∂h9,t∈Ico (a k) (a k+L k):=Dd Fd;filter_upwards [D0 Measure.quasiMeasurePreserving_fst g3,D0 Measure.quasiMeasurePreserving_snd g2] with q hq1 hq2;exact (hC q ⟨fun i _=>Fq (hq1 i (Pp i)),Fq hq2⟩).trans (C9 C 0)
  rw[P1 _ ho];congr 1;ext y;congr 1;ext t;exact (hg x y t).symm
 rw[hi,hc.integral_comp' (fun p=>b p.1),P1 _ h8];have hq:∀z:Fin d->J,∫ _q:(Fin d->J) × J,b z ∂(n.prod h9)=(volume (box a L)).toReal*L k*b z:=by
  intro z;rw[integral_const,Bw,Measure.real,<-Set.univ_prod_univ,Py];have he:n univ=volume (box a L):=by
   have h:=m.measure_preimage MeasurableSet.univ.nullMeasurableSet;simpa [C8] using h
  have hd:h9 univ=ofReal (L k):=by rw[C8,Hf,Hl]
  rw[he,hd,Dq,Be (hL k).le]
 simp_rw[hq,integral_const_mul];rw[<- m.integral_comp'];change (L k)⁻¹*((volume (box a L)).toReal*L k*∫ z:Fin d->J,b z ∂n)=(volume (box a L)).toReal*∫ z:Fin d->J,b z ∂n;field_simp [(hL k).ne']
lemma Q9 {d:ℕ} (a L:Fin d->J) (hL:∀i,0<L i)
 {u:O d->J} (hu:Ak u) :
 ∫ x in box a L,∫ y in box a L,(u x-u y)^2≤(d:J)*(volume (box a L)).toReal*(∑k:Fin d,(L k)^2)*∫ z in box a L,‖fderiv J u z‖^2:=by
 have n:Aj (box a L):=Zw a L;obtain⟨R,hR⟩:=Zb a L (fun i=>(hL i).le);have r:IsCompact (A7 (0:O d) R):=Bh 0 R;have hm:volume (box a L)<⊤:=Yv a L (fun i=>(hL i).le);have hn:Continuous u:=hu.continuous;have h3:Continuous (fun z:O d=>‖fderiv J u z‖):=(hu.continuous_fderiv (by simp)).norm
 let f:O d->O d->ℕ->O d:=fun x y m=>A5 fun j:Fin d=>if (j:ℕ) < m then x.ofLp j else y.ofLp j
 have hv:∀x y,f x y 0=y:=fun x y=>by ext j;simp[f]
 have hs:∀x y,f x y d=x:=fun x y=>by ext j;simp[f,j.isLt]
 let e:O d->O d->Fin d->J->O d:=fun x y k t=>A5 fun j:Fin d=>if j=k then t else if j.1<k.1 then x.ofLp j else y.ofLp j
 have h4:∀x y (k:Fin d),e x y k (y.ofLp k)=f x y k:=by
  intro x y k;ext j;dsimp only[e,f];by_cases h6:j=k
  · subst h6;simp
  · simp[h6]
 have hb:∀x y (k:Fin d),e x y k (x.ofLp k)=f x y (k.1+1):=by
  intro x y k;ext j;dsimp only[e,f];by_cases h6:j=k
  · subst h6;simp
  · have hne:j.1≠k.1:=fun h=>h6 (Gv h)
    have ga:(j.1<k.1+1) ↔ (j.1<k.1):=by omega
    simp[h6,ga]
 have hd:∀x y (k:Fin d) (t:J),e x y k t=e x y k 0+t•A4 k 1:=by
  intro x y k t;ext j;simp only[e,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];by_cases h6:j=k
  · subst h6;simp
  · simp[h6]
 have l:∀x y (k:Fin d) (t:J),HasDerivAt (e x y k) (A4 k 1) t:=by
  intro x y k t;have h1:HasDerivAt (fun s:J=>e x y k 0+s•A4 k (1:J))
   (A4 k 1) t:=by
   change HasDerivAt ((fun _:J=>e x y k 0)+(fun s:J=>s•A4 k (1:J)))
    (A4 k 1) t
   simpa using (Lg t (e x y k 0)).add
    ((Gp t).smul_const (A4 k 1))
  have gh:e x y k=fun s=>e x y k 0+s•A4 k 1:=funext (hd x y k);rwa [<- gh] at h1
 have gf:∀x∈box a L,∀y∈box a L,(u x-u y)^2≤(∑k:Fin d,(L k)^2)*∑k:Fin d,(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2:=by
  intro x hx y hy;have g5:u x-u y=∑k:Fin d,(u (f x y (k.1+1))-u (f x y k.1)):=by
   have h:=Fin.sum_univ_eq_sum_range (fun m=>u (f x y (m+1))-u (f x y m)) d;rw[h,Nc (fun m=>u (f x y m)),hs,hv]
  have h5:∀k:Fin d,
   |u (f x y (k.1+1))-u (f x y k.1)| ≤
    ∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖:=by
   intro k;have g:Continuous (e x y k):=continuous_iff_continuousAt.mpr fun t=>(l x y k t).continuousAt;have g0:∀t:J,HasDerivAt (fun s=>u (e x y k s))
    (fderiv J u (e x y k t) (A4 k 1)) t:=fun t =>
    ((hu.differentiable (by simp) (e x y k t)).hasFDerivAt).comp_hasDerivAt t (l x y k t)
   have g2:Continuous (fun t:J=>fderiv J u (e x y k t) (A4 k 1)):=(((ContinuousLinearMap.apply J J (A4 k (1:J))).continuous).comp (hu.continuous_fderiv (by simp))).comp g
   have g3:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=y.ofLp k) (b:=x.ofLp k)
    (fun t _=>g0 t) (g2.intervalIntegrable _ _)
   rw[hb,h4] at g3;rw[<- g3];have h8:Continuous (fun t:J=>‖fderiv J u (e x y k t)‖):=h3.comp g;have hw : |∫ t in (y.ofLp k)..(x.ofLp k),fderiv J u (e x y k t) (A4 k 1)|≤∫ t in Set.uIoc (y.ofLp k) (x.ofLp k),‖fderiv J u (e x y k t)‖:=by
    have he : |∫ t in (y.ofLp k)..(x.ofLp k),fderiv J u (e x y k t) (A4 k 1)|≤∫ t in Set.uIoc (y.ofLp k) (x.ofLp k),‖fderiv J u (e x y k t) (A4 k 1)‖:=by
     rcases N5 (y.ofLp k) (x.ofLp k) with hle | hle
     · rw[Set.uIoc_of_le hle,<-intervalIntegral.integral_of_le hle]
       simpa only[Bb] using intervalIntegral.abs_integral_le_integral_abs hle
     · rw[Set.uIoc_of_ge hle,intervalIntegral.integral_symm,Tt,<-intervalIntegral.integral_of_le hle]
       simpa only[Bb] using intervalIntegral.abs_integral_le_integral_abs hle
    refine he.trans ?_
    refine Hk (g2.norm.continuousOn.integrableOn_Icc.mono_set Ek)
     (h8.continuousOn.integrableOn_Icc.mono_set Ek)
     Ps fun t _=>?_
    have gg:=F1 (fderiv J u (e x y k t)) (A4 k 1);rwa [Fv,Oh,F9] at gg
   refine hw.trans ?_
   refine Gs (h8.continuousOn.integrableOn_Icc.mono_set Fq)
    (B4 fun _=>Bs _)
    (B4 fun t ht=>?_)
   have ⟨hx1,hx2⟩:=hx k;have ⟨hy1,hy2⟩:=hy k;change t∈Set.uIoc (y.ofLp k) (x.ofLp k) at ht;rw[Set.mem_uIoc] at ht;rcases ht with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact⟨hy1.trans h1.le,h2.trans_lt hx2⟩
   · exact⟨hx1.trans h1.le,h2.trans_lt hy2⟩
  have g1:∀k:Fin d,(∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖)^2≤L k*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2:=by
   intro k;have g:Continuous (e x y k):=continuous_iff_continuousAt.mpr fun t=>(l x y k t).continuousAt;have g4:Continuous (fun t:J=>‖fderiv J u (e x y k t)‖):=h3.comp g;have hi:Ag (fun t:J=>‖fderiv J u (e x y k t)‖) (Ico (a k) (a k+L k)) volume:=g4.continuousOn.integrableOn_Icc.mono_set Fq;have h9:Ag (fun t:J=>‖fderiv J u (e x y k t)‖^2) (Ico (a k) (a k+L k)) volume:=(g4.pow 2).continuousOn.integrableOn_Icc.mono_set Fq;let I1:J:=∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖
   let I2:J:=∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2
   let c:J:=I1/L k
   have ho:0≤∫ t in Ico (a k) (a k+L k),(‖fderiv J u (e x y k t)‖-c)^2:=Cw Fd fun _ _=>Bl _;have gb:∫ t in Ico (a k) (a k+L k),(‖fderiv J u (e x y k t)‖-c)^2=I2-2*c*I1+c^2*L k:=by
    have hr:(volume (Ico (a k) (a k+L k))).toReal=L k:=by rw[Hf,Hl,Be (hL k).le]
    have h1:Ag (fun t:J=>‖fderiv J u (e x y k t)‖^2-2*c*‖fderiv J u (e x y k t)‖)
     (Ico (a k) (a k+L k)) volume :=
     h9.sub (hi.const_mul (2*c))
    have h2:Ag (fun _:J=>c^2) (Ico (a k) (a k+L k)) volume:=Ft (by rw[Hf];exact Bo)
    have g8:(fun t:J=>(‖fderiv J u (e x y k t)‖-c)^2)=(fun t:J=>(‖fderiv J u (e x y k t)‖^2-2*c*‖fderiv J u (e x y k t)‖)+c^2):=by ext t;ring
    rw[g8,integral_add h1 h2,integral_sub h9 (hi.const_mul (2*c)),integral_const_mul,Gw,Bw,Measure.real,hr,Fa (L k) (c^2)]
   rw[gb] at ho;have ge:0<L k:=hL k;have gd:I2-2*c*I1+c^2*L k=I2-I1^2/L k:=by dsimp only[c];field_simp [ge.ne'];ring
   rw[gd] at ho;have gc:I1^2/L k≤I2:=by linarith
   rwa [L4 ge,Fa] at gc
  have hl : |u x-u y|≤∑k:Fin d,L k*((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖):=by
   rw[g5];refine (Im _ _).trans (C5 fun k _=>?_);rw[<- Cy,mul_inv_cancel₀ (hL k).ne',Fi];exact h5 k
  have hq:=Td Ad
   (fun k:Fin d=>L k)
   (fun k:Fin d=>(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖)
  calc
   (u x-u y)^2=|u x-u y|^2:=(Hu _).symm
   _ ≤ (∑k:Fin d,L k*((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖))^2:=Fb (C6 _) hl 2
   _ ≤ (∑k:Fin d,(L k)^2)*∑k:Fin d,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖)^2:=hq
   _ ≤ (∑k:Fin d,(L k)^2)*∑k:Fin d,(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2:=by
    refine B5 (C5 fun k _=>?_) (Cl fun _ _=>Bl _)
    rw[G0];have h1:=g1 k;have g9:(L k)⁻¹^2*(L k*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2)=(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2:=by field_simp [(hL k).ne']
    rw[<- g9];exact B5 h1 (Bl _)
 have hh:∀k:Fin d,∫ x in box a L,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2)=(volume (box a L)).toReal*∫ z in box a L,‖fderiv J u z‖^2:=fun k=>Q8 a L hL (h3.pow 2) k;haveI:IsFiniteMeasure (o (box a L)):=⟨by simpa using hm⟩
 have v:∀k:Fin d,∀x:O d,Ag (fun y:O d=>(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2)
  (box a L) volume:=by
  intro k x;have g:Continuous (fun q:O d × J=>e x q.1 k q.2):=by
   refine (EuclideanSpace.equiv (Fin d) J).symm.continuous.comp (continuous_pi fun j=>?_)
   dsimp only[e];split_ifs
   · exact continuous_snd
   · exact Az
   · exact ((EuclideanSpace.proj j).continuous).comp continuous_fst
  have h0:Continuous (fun q:O d × J=>‖fderiv J u (e x q.1 k q.2)‖^2):=(h3.comp g).pow 2;have h7:IsCompact (A7 (0:O d) R ×ˢ Icc (a k) (a k+L k)):=r.prod Ll;obtain⟨C,hC⟩:=h7.exists_bound_of_continuousOn h0.continuousOn;haveI:IsFiniteMeasure (o (Ico (a k) (a k+L k))):=⟨by rw[C8,Hf];exact ENNReal.ofReal_lt_top⟩
  have hf:Af (fun q:O d × J=>‖fderiv J u (e x q.1 k q.2)‖^2)
   ((o (box a L)).prod (o (Ico (a k) (a k+L k)))):=by
   refine (Le (max C 0)).mono' h0.aestronglyMeasurable ?_
   filter_upwards [D0 Measure.quasiMeasurePreserving_fst (Dd n),D0 Measure.quasiMeasurePreserving_snd (Dd Fd)]
    with q hq1 hq2
   exact (hC q ⟨hR hq1,Fq hq2⟩).trans (C9 C 0)
  exact (hf.integral_prod_left).const_mul (L k)⁻¹
 have w:∀k:Fin d,Ag (fun x:O d=>∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2))
  (box a L) volume:=by
  intro k;have g:Continuous (fun q:O d × O d × J=>e q.1 q.2.1 k q.2.2):=by
   refine (EuclideanSpace.equiv (Fin d) J).symm.continuous.comp (continuous_pi fun j=>?_)
   dsimp only[e];split_ifs
   · exact continuous_snd.comp continuous_snd
   · exact ((EuclideanSpace.proj j).continuous).comp continuous_fst
   · exact ((EuclideanSpace.proj j).continuous).comp (continuous_fst.comp continuous_snd)
  have h0:Continuous (fun q:O d × O d × J=>(L k)⁻¹*‖fderiv J u (e q.1 q.2.1 k q.2.2)‖^2):=Ay ((h3.comp g).pow 2);have h7:IsCompact (A7 (0:O d) R ×ˢ (A7 (0:O d) R ×ˢ Icc (a k) (a k+L k))):=r.prod (r.prod Ll);obtain⟨C,hC⟩:=h7.exists_bound_of_continuousOn h0.continuousOn;haveI:IsFiniteMeasure (o (Ico (a k) (a k+L k))):=⟨by rw[C8,Hf];exact ENNReal.ofReal_lt_top⟩
  have hp:Af (fun q:O d × O d × J=>(L k)⁻¹*‖fderiv J u (e q.1 q.2.1 k q.2.2)‖^2)
   ((o (box a L)).prod ((o (box a L)).prod (o (Ico (a k) (a k+L k))))):=by
   refine (Le (max C 0)).mono' h0.aestronglyMeasurable ?_
   filter_upwards [D0 Measure.quasiMeasurePreserving_fst (Dd n),D0 (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd) (Dd n),D0 (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd) (Dd Fd)]
    with q hq1 hq2 hq3
   exact (hC q ⟨hR hq1,hR hq2,Fq hq3⟩).trans (C9 C 0)
  have g7:Af (fun x:O d=>∫ q:O d × J,(L k)⁻¹*‖fderiv J u (e x q.1 k q.2)‖^2 ∂((o (box a L)).prod (o (Ico (a k) (a k+L k)))))
   (o (box a L)):=hp.integral_prod_left
  refine g7.congr ?_
  filter_upwards [hp.prod_right_ae] with x hz
  rw[P1 _ hz];congr 1;ext y;exact integral_const_mul _ _
 have ha:∀x:O d,Ag (fun y:O d=>(u x-u y)^2) (box a L) volume:=by
  intro x;exact ((continuous_const.sub hn).pow 2).continuousOn.integrableOn_compact r |>.mono_set hR
 have hj:Ag (fun x:O d=>∫ y in box a L,(u x-u y)^2) (box a L) volume:=by
  have hc:Continuous (fun p:O d × O d=>(u p.1-u p.2)^2):=((hn.comp continuous_fst).sub (hn.comp continuous_snd)).pow 2;obtain⟨C,hC⟩:=(r.prod r).exists_bound_of_continuousOn hc.continuousOn;have g6:Af (fun p:O d × O d=>(u p.1-u p.2)^2)
   ((o (box a L)).prod (o (box a L))):=by
   refine (Le (max C 0)).mono' hc.aestronglyMeasurable ?_
   filter_upwards [D0 Measure.quasiMeasurePreserving_fst (Dd n),D0 Measure.quasiMeasurePreserving_snd (Dd n)]
    with p hp1 hp2
   exact (hC p ⟨hR hp1,hR hp2⟩).trans (C9 C 0)
  exact g6.integral_prod_left
 have hg:∀x∈box a L,∫ y in box a L,(u x-u y)^2≤(∑k:Fin d,(L k)^2)*∑k:Fin d,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2):=by
  intro x hx;have hk:Ag (fun y:O d=>(∑k:Fin d,(L k)^2)*∑k:Fin d,(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2)
   (box a L) volume :=
   (Gm Ad fun k _=>v k x).const_mul _
  calc
   ∫ y in box a L,(u x-u y)^2≤∫ y in box a L,(∑k:Fin d,(L k)^2)*∑k:Fin d,(L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2:=Hk (ha x) hk n (gf x hx)
   _ = (∑k:Fin d,(L k)^2)*∑k:Fin d,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2):=by rw[integral_const_mul,Dc Ad fun k _=>v k x]
 calc
  ∫ x in box a L,∫ y in box a L,(u x-u y)^2≤∫ x in box a L,(∑k:Fin d,(L k)^2)*∑k:Fin d,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2):=Hk hj
   (show Ag _ (box a L) volume from (Gm Ad fun k _=>w k).const_mul (∑k:Fin d,(L k)^2))
   n hg
  _ = (∑k:Fin d,(L k)^2)*∑k:Fin d,∫ x in box a L,∫ y in box a L,((L k)⁻¹*∫ t in Ico (a k) (a k+L k),‖fderiv J u (e x y k t)‖^2):=by rw[integral_const_mul,Dc Ad fun k _=>w k]
  _ = (∑k:Fin d,(L k)^2)*∑_k:Fin d,(volume (box a L)).toReal*∫ z in box a L,‖fderiv J u z‖^2:=by simp_rw[hh]
  _ = (d:J)*(volume (box a L)).toReal*(∑k:Fin d,(L k)^2)*∫ z in box a L,‖fderiv J u z‖^2:=by simp only[Fk,Dm,Di,H1];ring
lemma Qk {d:ℕ} (a L:Fin d->J) (hL:∀i,0<L i)
 {u:O d->J} (hu:Ak u) :
 ∫ x in box a L,(u x-Z2 (box a L) u)^2≤(d:J)*(∑k:Fin d,(L k)^2)*∫ z in box a L,‖fderiv J u z‖^2:=by
 have j:Aj (box a L):=Zw a L;have l:0<(volume (box a L)).toReal:=Qt a L hL;obtain⟨R,hR⟩:=Zb a L (fun i=>(hL i).le);have b:IsCompact (A7 (0:O d) R):=Bh 0 R;have e:Ag u (box a L) volume:=hu.continuous.continuousOn.integrableOn_compact b |>.mono_set hR;have p:Ag (fun x=>(u x)^2) (box a L) volume:=(hu.continuous.pow 2).continuousOn.integrableOn_compact b |>.mono_set hR;have c:volume (box a L)≠⊤:=(Yv a L (fun i=>(hL i).le)).ne;let m:J:=Z2 (box a L) u
 have n:∫ y in box a L,u y=(volume (box a L)).toReal*m:=by dsimp only[m,Z2];field_simp [l.ne']
 have g:∫ x in box a L,∫ y in box a L,(u x-u y)^2=2*(volume (box a L)).toReal*∫ x in box a L,(u x-m)^2:=by
  have f:∀x:O d,∫ y in box a L,(u x-u y)^2=(volume (box a L)).toReal*(u x-m)^2+∫ y in box a L,(u y-m)^2:=by
   intro x;have q:(fun y:O d=>(u x-u y)^2)=(fun y:O d=>((u x-m)^2-2*(u x-m)*(u y-m))+(u y-m)^2):=by ext y;ring
   have h1:Ag (fun _:O d=>(u x-m)^2) (box a L) volume:=Ft c;have h2:Ag (fun y:O d=>2*(u x-m)*(u y-m)) (box a L) volume:=(e.sub (Ft c)).const_mul _;have t:Ag (fun y:O d=>(u x-m)^2-2*(u x-m)*(u y-m)) (box a L) volume:=h1.sub h2;have h3:Ag (fun y:O d=>(u y-m)^2) (box a L) volume:=((hu.continuous.sub Az).pow 2).continuousOn.integrableOn_compact b |>.mono_set hR;rw[q,integral_add t h3,integral_sub h1 h2,Gw,Bw,Measure.real,integral_const_mul,integral_sub e (Ft c),Gw,Bw,Measure.real,n,Mv,Dl,Lr]
  simp_rw[f];have h3:Ag (fun x:O d=>(u x-m)^2) (box a L) volume:=((hu.continuous.sub Az).pow 2).continuousOn.integrableOn_compact b |>.mono_set hR;rw[integral_add (h3.const_mul _) (Ft c),integral_const_mul,Gw,Bw,Measure.real];ring
 have s:=Q9 a L hL hu;rw[g] at s;have r:0≤∫ x in box a L,(u x-m)^2:=Cw j fun _ _=>Bl _;nlinarith
lemma Qi {d:ℕ} (a:O d) {L:J} (hL:0<L)
 {u:O d->J} (hu:Ak u) :
 ∫ x in Zo a L,(u x-Z2 (Zo a L) u)^2≤(d:J)^2*L^2*∫ z in Zo a L,‖fderiv J u z‖^2:=by
 have h:=Qk a.ofLp (fun _=>L) (fun _=>hL) hu;simp only[Fk,Dm,Di,H1] at h;unfold Zo;linarith
lemma Yx {d:ℕ} {S T:Set (O d)}
 (hS:Aj S) (hT:Aj T) (p:S⊆T)
 (a:0<(volume S).toReal) (n:volume T<⊤)
 {u:O d->J} (hu:Ag u T volume)
 (r:Ag (fun x=>(u x-Z2 T u)^2) T volume) :
 |Z2 S u-Z2 T u|^2 ≤
  (volume S).toReal⁻¹*∫ x in T,(u x-Z2 T u)^2:=by
 have b:volume S<⊤:=(Gd p).trans_lt n;have f:Ag u S volume:=hu.mono_set p;have e:Ag (fun x=>u x-Z2 T u) S volume:=f.sub (Ft b.ne);have m:Ag (fun x=>(u x-Z2 T u)^2) S volume:=r.mono_set p;have k:Z2 S u-Z2 T u=(volume S).toReal⁻¹*∫ x in S,(u x-Z2 T u):=by
  rw[integral_sub f (Ft b.ne),Gw,Bw,Measure.real,Ou,<-Cy,Gy a.ne',Fi];rfl
 let g:O d->J:=fun x=>u x-Z2 T u
 let c:J:=(volume S).toReal⁻¹*∫ x in S,g x
 have l:0≤∫ x in S,(g x-c)^2:=Cw hS fun _ _=>Bl _;have t:∫ x in S,(g x-c)^2=(∫ x in S,(g x)^2)-2*c*(∫ x in S,g x)+c^2*(volume S).toReal:=by
  have s:(fun x:O d=>(g x-c)^2)=(fun x:O d=>((g x)^2-2*c*g x)+c^2):=by ext x;ring
  have w:Ag (fun x:O d=>(g x)^2-2*c*g x) S volume:=m.sub (e.const_mul (2*c));rw[s,integral_add w (Ft b.ne),integral_sub m (e.const_mul (2*c)),integral_const_mul,Gw,Bw,Measure.real,Fa (volume S).toReal (c^2)]
 rw[t] at l;have v:c^2*(volume S).toReal≤∫ x in S,(g x)^2:=by
  have hI:∫ x in S,g x=(volume S).toReal*c:=by dsimp only[c];field_simp [a.ne']
  rw[hI] at l;nlinarith
 have q:c^2≤(volume S).toReal⁻¹*∫ x in S,(g x)^2:=by
  have h1:c^2≤(∫ x in S,(g x)^2)/(volume S).toReal:=(Ls a).mpr v;rwa [Ma] at h1
 have j:∫ x in S,(g x)^2≤∫ x in T,(g x)^2:=Gs r (B4 fun _=>Bl _)
  (B4 p)
 rw[Hu,k];exact q.trans (B5 j (inv_nonneg.mpr a.le))
lemma Ys {d:ℕ} (a:O d) {L:J} (hL:0<L) (j:Fin d)
 {u:O d->J} (hu:Ak u) :
 |Z2 (Zo a L) u-Z2 (Zo (a+L•A4 j 1) L) u|^2 ≤
  4*(d:J)*((d:J)+3)*L^(2-(d:J))*(∫ z in Zo a L,‖fderiv J u z‖^2 ∂volume+∫ z in Zo (a+L•A4 j 1) L,‖fderiv J u z‖^2):=by
 let K1:Set (O d):=Zo a L
 let K2:Set (O d):=Zo (a+L•A4 j 1) L
 let b:Fin d->J:=fun i=>if i=j then 2*L else L
 let B:Set (O d):=box a.ofLp b
 have c:∀i:Fin d,0<b i:=fun i=>by dsimp only[b];split_ifs <;> positivity
 have r:K1⊆B:=fun x hx i=>by
  have ⟨h1,h2⟩:=hx i;dsimp only[b];split_ifs <;> exact⟨h1,by linarith⟩
 have q:K2⊆B:=fun x hx i=>by
  have ⟨h1,h2⟩:=hx i;simp only[D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw] at h1 h2;dsimp only[b];split_ifs with hij
  · subst hij;simp only[Oi,F9] at h1 h2;exact⟨by linarith,by linarith⟩
  · simp only[if_neg hij,Dl,H7] at h1 h2;exact⟨h1,h2⟩
 have h3:Disjoint K1 K2:=Set.disjoint_left.mpr fun x h1 h2=>by
  have h1j:=(h1 j).2;have h8:=(h2 j).1;simp only[D2,Cg,Pi.add_apply,Ct,Bv,D5,Oi,F9,Bw] at h8;linarith
 have f:K1∪K2=B:=by
  ext x
  constructor
  · rintro (h | h);exact r h;exact q h
  · intro hx
    by_cases hj:x.ofLp j<a.ofLp j+L
    · left;intro i
      have hi:=hx i;dsimp only[b] at hi;split_ifs at hi with hij
      · subst hij;exact⟨hi.1,hj⟩
      · exact hi
    · right;push_neg at hj;intro i
      have hi:=hx i;dsimp only[b] at hi;simp only[D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];split_ifs at hi with hij
      · subst hij;simp only[Oi,F9];exact⟨hj,by linarith [hi.2]⟩
      · simp only[if_neg hij,Dl,H7];exact hi
 obtain⟨R,hR⟩:=Zb a.ofLp b (fun i=>(c i).le);have l:IsCompact (A7 (0:O d) R):=Bh 0 R;have t:Ag u B volume:=hu.continuous.continuousOn.integrableOn_compact l |>.mono_set hR;have p:Ag (fun x=>(u x-Z2 B u)^2) B volume:=((hu.continuous.sub Az).pow 2).continuousOn.integrableOn_compact l |>.mono_set hR;have e:Ag (fun z=>‖fderiv J u z‖^2) B volume:=((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact l |>.mono_set hR
 have n:(volume K1).toReal=L^d:=by rw[Zy a hL.le,Be (F3 hL.le d)]
 have m:(volume K2).toReal=L^d:=by rw[Zy _ hL.le,Be (F3 hL.le d)]
 have h6:=Yx (Za a L) (Zw _ _) r
  (by rw[n];positivity) (Yv _ _ (fun i=>(c i).le)) t p
 have h5:=Yx (Za _ L) (Zw _ _) q
  (by rw[m];positivity) (Yv _ _ (fun i=>(c i).le)) t p
 have h9 : |Z2 K1 u-Z2 K2 u|^2≤2*|Z2 K1 u-Z2 B u|^2+2*|Z2 K2 u-Z2 B u|^2:=by
  have h:=Tx (Z2 K1 u) (Z2 B u) (Z2 K2 u);rw[M5 (Z2 B u) (Z2 K2 u)] at h;nlinarith [Bl (|Z2 K1 u-Z2 B u|-|Z2 K2 u-Z2 B u|),C6 (Z2 K1 u-Z2 K2 u)]
 have v:=Qk a.ofLp b c hu;have s:∑k:Fin d,(b k)^2=((d:J)+3)*L^2:=by
  have w:∑k:Fin d,(b k)^2=(b j)^2+∑k∈Ar j,(b k)^2:=(Finset.add_sum_erase Ad (fun k=>(b k)^2) (Bj j)).symm;rw[w];have y:∑k∈Ar j,(b k)^2=((d:J)-1)*L^2:=by
   have h0:∑k∈Ar j,(b k)^2=∑_k∈Ar j,L^2:=Br rfl fun k hk=>by simp[b,(Finset.mem_erase.mp hk).1]
   rw[h0,Fk,Mu (Bj j),Dm,Di,H1];have h7:1≤d:=Fin.pos j;rw[L6 h7,L7]
  rw[y];simp only[b,Oi];ring
 rw[s] at v;have g:∫ z in B,‖fderiv J u z‖^2=(∫ z in K1,‖fderiv J u z‖^2)+(∫ z in K2,‖fderiv J u z‖^2):=by
  rw[<- f,Pq h3 (Za _ L) (e.mono_set (by rw[<- f];exact Set.subset_union_left))
   (e.mono_set (by rw[<- f];exact Set.subset_union_right))]
 have h4:(L^d)⁻¹*L^2=L^(2-(d:J)):=by rw[Mt hL,Cq,Bu,Ma,Fa]
 rw[n] at h6;rw[m] at h5
 calc
  |Z2 K1 u-Z2 K2 u|^2≤2*((L^d)⁻¹*∫ x in B,(u x-Z2 B u)^2)+2*((L^d)⁻¹*∫ x in B,(u x-Z2 B u)^2):=by linarith
  _ = 4*(L^d)⁻¹*∫ x in B,(u x-Z2 B u)^2:=by ring
  _ ≤ 4*(L^d)⁻¹*((d:J)*(((d:J)+3)*L^2)*∫ z in B,‖fderiv J u z‖^2):=B5 v (by positivity)
  _ = 4*(d:J)*((d:J)+3)*((L^d)⁻¹*L^2)*∫ z in B,‖fderiv J u z‖^2:=by ring
  _ = 4*(d:J)*((d:J)+3)*L^(2-(d:J))*(∫ z in K1,‖fderiv J u z‖^2 ∂volume+∫ z in K2,‖fderiv J u z‖^2):=by rw[h4,g]
def Yy (t:J):J:=if t<0 then -t else if t≤1 then t else 2-t
noncomputable def Y1 {d:ℕ} (x:O d):O d:=A5 fun i:Fin d=>Yy (x.ofLp i)
lemma Qw {t:J} (b:0≤t) (a:t≤1):Yy t=t:=by simp[Yy,not_lt.mpr b,a]
lemma Qp:Ah Yy:=by
 have h1:Ah (fun t:J=>if t≤1 then t else 2-t):=Continuous.if_le continuous_id (continuous_const.sub continuous_id) continuous_id Az
  (fun t ht=>by linarith)
 have h2:Ah (fun t:J=>if 0≤t then (if t≤1 then t else 2-t) else -t):=Continuous.if_le h1 continuous_neg Az continuous_id
  (fun t ht=>by subst ht;norm_num)
 refine h2.congr fun t=>?_
 dsimp only[Yy];by_cases ht:t<0
 · rw[if_neg (not_le.mpr ht),if_pos ht]
 · rw[if_pos (not_lt.mp ht),if_neg ht]
lemma Xq {d:ℕ}:Ah (Y1 (d:=d)):=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
 (continuous_pi fun i=>Qp.comp (EuclideanSpace.proj i).continuous)
lemma Wz {t:J} (ht:t<0):HasDerivAt Yy (-1) t:=by
 have a:Yy =ᶠ[𝓝 t] fun s=>-s:=by
  filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
  simp[Yy,Set.mem_Iio.mp hs]
 exact (Gp t).neg.congr_of_eventuallyEq a
lemma Q2 {t:J} (b:0<t) (a:t<1):HasDerivAt Yy 1 t:=by
 have c:Yy =ᶠ[𝓝 t] fun s=>s:=by
  filter_upwards [isOpen_Ioo.mem_nhds ⟨b,a⟩] with s hs
  simp[Yy,not_lt.mpr hs.1.le,hs.2.le]
 exact (Gp t).congr_of_eventuallyEq c
lemma Q3 {t:J} (ht:1<t):HasDerivAt Yy (-1) t:=by
 have a:Yy =ᶠ[𝓝 t] fun s=>2-s:=by
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  have hs1:1 < s:=hs;simp[Yy,show ¬s<0 by linarith,show ¬s≤1 by linarith]
 have h1:HasDerivAt (fun s:J=>2-s) (-1) t:=by
  change HasDerivAt ((fun _:J=>(2:J))-id) (-1) t;simpa using (Lg t (2:J)).sub (Gp t)
 exact h1.congr_of_eventuallyEq a
lemma Q4 {d:ℕ} (f:O d->Z):∫⁻ x in box (fun _:Fin d=>(-1:J)) (fun _=>(3:J)),f (Y1 x)≤ofReal ((3:J)^d)*∫⁻ y in Zo (0:O d) 1,f y:=by
 let B3:Set (O d):=box (fun _:Fin d=>(-1:J)) (fun _=>(3:J))
 let c:(Fin d->Fin 3)->Set (O d):=fun s=>box (fun i=>((s i:ℕ):J)-1) (fun _=>1)
 have hp:B3⊆⋃ s:Fin d->Fin 3,c s:=by
  intro x hx;have ho:∀i:Fin d,∃m:Fin 3,((m:ℕ):J)-1≤x.ofLp i/\x.ofLp i<(((m:ℕ):J)-1)+1:=by
   intro i;have ⟨h1,h2⟩:=hx i;by_cases hu:x.ofLp i<0
   · exact⟨0,by norm_num;linarith,by norm_num;linarith⟩
   · by_cases ht:x.ofLp i<1
     · exact⟨1,by norm_num;linarith,by norm_num;linarith⟩
     · exact⟨2,by norm_num;linarith,by norm_num;linarith⟩
  choose s hs using ho
  exact Set.mem_iUnion.mpr ⟨s,hs⟩
 have hj:∀s:Fin d->Fin 3,∫⁻ x in c s,f (Y1 x)=∫⁻ y in Zo (0:O d) 1,f y:=by
  intro s;let j:Fin 3->J->J:=fun m t=>match m.1 with
   | 0=>-t
   | 1=>t
   | _=>2-t
  let p:(Fin d->J)->(Fin d->J):=fun z i=>j (s i) (z i)
  have ha:∀m:Fin 3,MeasurePreserving (j m) volume volume:=fun m=>by
   fin_cases m
   · exact Measure.measurePreserving_neg volume
   · exact MeasurePreserving.id volume
   · exact Gb volume (2:J)
  have hk:MeasurePreserving p volume volume:=by
   change MeasurePreserving (fun z:Fin d->J=>fun i=>j (s i) (z i))
    (Measure.pi fun _=>volume) (Measure.pi fun _=>volume)
   exact measurePreserving_pi (fun _=>volume) (fun _=>volume)
    (fun i=>ha (s i))
  have h5:∀m:Fin 3,∀t:J,j m (j m t)=t:=fun m t=>by fin_cases m <;> simp[j]
  have u:∀x∈c s,Y1 x=A5 (p x.ofLp):=by
   intro x hx;ext i;have ⟨h1,h2⟩:=hx i;dsimp only[Y1,p];have hf:(s i).1=0\/(s i).1=1\/(s i).1=2:=by omega
   rcases hf with h0 | hq | hn
   · simp only[h0,Ec,zero_sub,neg_add_cancel] at h1 h2
     simp[j,h0,Yy,h2]
   · simp only[hq,L7,Mv,I9] at h1 h2
     simp[j,hq,Yy,not_lt.mpr h1,h2.le]
   · simp only[hn,Nat.cast_ofNat] at h1 h2
     have hr:1≤x.ofLp i:=by linarith
     by_cases hc:x.ofLp i=1
     · simp[j,hn,Yy,hc];norm_num
     · have hv:1<x.ofLp i:=Hn hr (Pj hc)
       simp[j,hn,Yy,show ¬x.ofLp i<0 by linarith,show ¬x.ofLp i≤1 by linarith]
  let hb:=(MeasurableEquiv.toLp 2 (Fin d->J)).symm
  have l:=Cb (Fin d);have k:MeasurePreserving (fun x:O d=>A5 (p x.ofLp)) volume volume:=l.symm.comp (hk.comp l);let e:Set (O d):={x:O d | ∀i:Fin d,((s i:ℕ):J)-1<x.ofLp i/\x.ofLp i<(((s i:ℕ):J)-1)+1}
  let g:Set (O d):={y:O d | ∀i:Fin d,(0:J)<y.ofLp i/\y.ofLp i<1}
  have w:Aj e:=by
   have hi:e=⋂ i:Fin d,{x:O d | ((s i:ℕ):J)-1<x.ofLp i/\x.ofLp i<(((s i:ℕ):J)-1)+1}:=by ext x;simp[e]
   rw[hi];refine Lw fun i=>?_;exact (Gh Az (EuclideanSpace.proj i).continuous).measurableSet.inter
    (Gh (EuclideanSpace.proj i).continuous Az).measurableSet
  have n:Aj g:=by
   have hi:g=⋂ i:Fin d,{y:O d | (0:J)<y.ofLp i/\y.ofLp i<1}:=by ext y;simp[g]
   rw[hi];refine Lw fun i=>?_;exact (Gh Az (EuclideanSpace.proj i).continuous).measurableSet.inter
    (Gh (EuclideanSpace.proj i).continuous Az).measurableSet
  have v:(fun x:O d=>A5 (p x.ofLp)) ⁻¹' g=e:=by
   ext x
   simp only[T9,g,e,M4,p];refine forall_congr' fun i=>?_;have hf:(s i).1=0\/(s i).1=1\/(s i).1=2:=by omega
   rcases hf with h0 | h1 | h2
   · simp only[j,h0,Ec,zero_sub,neg_add_cancel];constructor <;> intro ⟨a,b⟩ <;> exact⟨by linarith,by linarith⟩
   · simp only[j,h1,L7,Mv,I9]
   · simp only[j,h2,Nat.cast_ofNat];constructor <;> intro ⟨a,b⟩ <;> exact⟨by linarith,by linarith⟩
  have hl:e =ᵐ[volume] c s:=by
   have r:e⊆c s:=fun x hx i=>⟨(hx i).1.le,(hx i).2⟩;have q:volume (c s \ e)=0:=by
    have h3:volume e=1:=by
     have h7:hb ⁻¹' (Set.univ.pi fun i=>Ioo (((s i:ℕ):J)-1) ((((s i:ℕ):J)-1)+1))=e:=by ext x;simp[hb,e,mem_Ioo]
     rw[<- h7,l.measure_preimage (Dg fun _=>Mq).nullMeasurableSet];change (Measure.pi fun _:Fin d=>(volume:Measure J)) _ = 1;rw[Hj];simp[Real.volume_Ioo]
    have h6:volume (c s)=1:=by dsimp only[c];rw[Wp _ _ (fun _=>Fl)];simp
    rw[measure_diff r w.nullMeasurableSet (by rw[h3];exact ENNReal.one_ne_top),
     h6,h3,tsub_self]
   exact (ae_eq_set.mpr ⟨by simp[Set.diff_eq_empty.mpr r],q⟩)
  have hm:g =ᵐ[volume] Zo (0:O d) 1:=by
   have r:g⊆Zo (0:O d) 1:=fun y hy i=>by simp only[Li,Pi.zero_apply,I9];exact⟨(hy i).1.le,(hy i).2⟩
   have q:volume (Zo (0:O d) 1 \ g)=0:=by
    have h4:volume g=1:=by
     have h7:hb ⁻¹' (Set.univ.pi fun _:Fin d=>Ioo (0:J) 1)=g:=by ext y;simp[hb,g,mem_Ioo]
     rw[<- h7,l.measure_preimage (Dg fun _=>Mq).nullMeasurableSet];change (Measure.pi fun _:Fin d=>(volume:Measure J)) _ = 1;rw[Hj];simp[Real.volume_Ioo]
    have h9:volume (Zo (0:O d) 1)=1:=by rw[Zy _ Fl];simp
    rw[measure_diff r n.nullMeasurableSet (by rw[h4];exact ENNReal.one_ne_top),
     h9,h4,tsub_self]
   exact (ae_eq_set.mpr ⟨by simp[Set.diff_eq_empty.mpr r],q⟩)
  have hh:∫⁻ x in c s,f (Y1 x)=∫⁻ x in e,f (A5 (p x.ofLp)):=by
   rw[Gf (Zw _ _) fun x hx=>Mx f (u x hx)];exact (P8 hl).symm
  have hg:∫⁻ x in e,f (A5 (p x.ofLp))=∫⁻ y in g,f y:=by
   let hd:MeasurableEquiv (O d) (O d) :=
    { toFun:=fun x=>A5 (p x.ofLp)
      invFun:=fun x=>A5 (p x.ofLp)
      left_inv:=fun x=>by ext i;exact h5 (s i) (x.ofLp i)
      right_inv:=fun x=>by ext i;exact h5 (s i) (x.ofLp i)
      measurable_toFun:=k.measurable
      measurable_invFun:=k.measurable }
   have h8:MeasurePreserving hd (o e) (o g):=by
    have h:=k.restrict_preimage n;rwa [v] at h
   exact h8.lintegral_comp_emb hd.measurableEmbedding f
  rw[hh,hg,P8 hm]
 have he:∫⁻ x in ⋃ s:Fin d->Fin 3,c s,f (Y1 x)≤∑s:Fin d->Fin 3,∫⁻ x in c s,f (Y1 x):=by
  have h:=Ox (μ:=(volume:Measure (O d))) c (fun x=>f (Y1 x));rwa [Hy] at h
 calc
  ∫⁻ x in B3,f (Y1 x)≤∫⁻ x in ⋃ s:Fin d->Fin 3,c s,f (Y1 x):=I3 hp
  _ ≤ ∑s:Fin d->Fin 3,∫⁻ x in c s,f (Y1 x):=he
  _ = ∑_s:Fin d->Fin 3,∫⁻ y in Zo (0:O d) 1,f y:=by simp_rw[hj]
  _ = ofReal ((3:J)^d)*∫⁻ y in Zo (0:O d) 1,f y:=by
   rw[Fk,Dm,Ii,Di,Di,H1,Ph (by norm_num:(0:J)≤3),Ng]
   norm_cast
lemma Xt {a b:J} (m:a≤b)
 {F g:J->J} (h0:Ai F (Icc a b)) (hs:F b=0)
 (z:∀t,0≤ g t) (j:IntervalIntegrable g volume a b)
 (h4:∀t∈Ioo a b,t≠0->t≠1->∃F':J,HasDerivAt F F' t/\|F'|≤ g t) :
 |F a|≤∫ t in Icc a b,g t:=by
 have k:∀ {p q:J},p≤q->Icc p q⊆Icc a b->(∀t∈Ioo p q,t≠0/\t≠1) ->
  |F q-F p|≤∫ t in Ioc p q,g t:=by
  intro p q hpq l hno;have hr:∀t:J,∃F':J,(t∈Ioo p q->HasDerivAt F F' t/\|F'|≤ g t):=fun t=>by
   by_cases ht:t∈Ioo p q
   · have h8:t∈Ioo a b:=by
      have ha:a≤p:=(l (Set.left_mem_Icc.mpr hpq)).1;have h9:q≤b:=(l (Set.right_mem_Icc.mpr hpq)).2;exact⟨ha.trans_lt ht.1,ht.2.trans_le h9⟩
     obtain⟨F',h1,h2⟩:=h4 t h8 (hno t ht).1 (hno t ht).2;exact⟨F',fun _=>⟨h1,h2⟩⟩
   · exact⟨0,fun h=>absurd h ht⟩
  choose F' hF' using hr
  let c:J->J:=(Ioo p q).indicator F'
  have u:∀t∈Ioo p q,HasDerivAt F (c t) t:=fun t ht=>by simpa [c,ht] using (hF' t ht).1
  have y:IntervalIntegrable g volume p q:=j.mono_set (Lv (by rw[Ha m];exact l (Set.left_mem_Icc.mpr hpq))
   (by rw[Ha m];exact l (Set.right_mem_Icc.mpr hpq)))
  have v:Ac c (o (Ioc p q)):=by
   have s:c=(Ioo p q).indicator (deriv F):=by
    ext t
    by_cases ht:t∈Ioo p q
    · simp[c,ht,(hF' t ht).1.deriv]
    · simp[c,ht]
   rw[s];exact (measurable_deriv F).aestronglyMeasurable.indicator Mq |>.restrict
  have n:IntervalIntegrable c volume p q:=by
   rw[G6 hpq];refine (G6 hpq |>.mp y).mono' v ?_;filter_upwards [Dd Ps] with t ht;rw[Bb];by_cases r:t∈Ioo p q
   · simp only[c,Ba r]
     exact (hF' t r).2
   · simp only[c,B6 r,Ok]
     exact z t
  have hj:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
   (h0.mono l) u n
  rw[<- hj,intervalIntegral.integral_of_le hpq]
  calc
   |∫ t in Ioc p q,c t|≤∫ t in Ioc p q,‖c t‖:=by rw[<- Bb];exact Fy _
   _ ≤ ∫ t in Ioc p q,g t:=by
    refine Hk (G6 hpq |>.mp n).norm
     (G6 hpq |>.mp y) Ps fun t _=>?_
    rw[Bb];by_cases r:t∈Ioo p q
    · simp only[c,Ba r];exact (hF' t r).2
    · simp only[c,B6 r,Ok];exact z t
 let p1:J:=max a (min 0 b)
 let p2:J:=max a (min 1 b)
 have f:a≤p1:=C9 _ _;have d:p1≤p2:=max_le_max_left a (min_le_min_right b (by norm_num))
 have e:p2≤b:=max_le m (min_le_right _ _);have ho:Icc a p1⊆Icc a b:=Set.Icc_subset_Icc_right (d.trans e);have hn:Icc p1 p2⊆Icc a b:=Set.Icc_subset_Icc f e;have hm:Icc p2 b⊆Icc a b:=Set.Icc_subset_Icc_left (f.trans d);have h1:=k f ho fun t ht=>by
  have h6:t<0:=by
   have x:p1≤0:=max_le (by
    by_contra h;push_neg at h
    have:p1=a:=Gq (Ip (Db _ _) h.le)
    linarith [ht.1,ht.2]) (Db _ _)
   exact ht.2.trans_le x
  exact⟨h6.ne,(h6.trans zero_lt_one).ne⟩
 have h2:=k d hn fun t ht=>by
  have hi:0<t:=by
   have hd:0≤p1:=by
    by_contra h;push_neg at h
    have hb:b<0:=by
     have:min 0 b≤p1:=le_max_right _ _
     rcases N5 0 b with hw | hb0
     · rw[Om hw] at this;linarith
     · rw[Po hb0] at this;linarith
    have hl:p1=b:=le_antisymm (d.trans e)
     (Ip (by rw[Po hb.le]) (le_max_right _ _))
    linarith [ht.1,ht.2,e]
   exact hd.trans_lt ht.1
  have hf:t<1:=by
   have w:p2≤1:=max_le (by
    by_contra h;push_neg at h
    have h1:p1=a:=Gq ((Db _ _).trans (by linarith))
    have h2':p2=a:=Gq ((Db _ _).trans h.le);linarith [ht.1,ht.2]) (Db _ _)
   exact ht.2.trans_le w
  exact⟨hi.ne',hf.ne⟩
 have h3:=k e hm fun t ht=>by
  have h7:1<t:=by
   have hc:1≤p2:=by
    by_contra h;push_neg at h
    have h5:b<1:=by
     have:min 1 b≤p2:=le_max_right _ _
     rcases N5 1 b with hu | hb1
     · rw[Om hu] at this;linarith
     · rw[Po hb1] at this;linarith
    have:p2=b:=le_antisymm e (Ip (by rw[Po h5.le]) (le_max_right _ _))
    linarith [ht.1,ht.2]
   exact hc.trans_lt ht.1
  exact⟨(zero_lt_one.trans h7).ne',h7.ne'⟩
 have hx : |F a|≤|F p1-F a|+|F p2-F p1|+|F b-F p2|:=by
  have hq:-F a=(F p1-F a)+(F p2-F p1)+(F b-F p2):=by rw[hs];ring
  rw[<- Tt,hq];exact (O3 _ _).trans (Cj (O3 _ _) le_rfl)
 have he:(∫ t in Ioc a p1,g t)+(∫ t in Ioc p1 p2,g t)+(∫ t in Ioc p2 b,g t)=∫ t in Icc a b,g t:=by
  have hh:IntervalIntegrable g volume a p1:=j.mono_set (Lv Set.left_mem_uIcc (by rw[Ha m];exact⟨f,d.trans e⟩))
  have hg:IntervalIntegrable g volume p1 p2:=j.mono_set (Lv (by rw[Ha m];exact⟨f,d.trans e⟩) (by rw[Ha m];exact⟨f.trans d,e⟩))
  have hp:IntervalIntegrable g volume p2 b:=j.mono_set (Lv (by rw[Ha m];exact⟨f.trans d,e⟩) Set.right_mem_uIcc)
  have hv:(∫ t in Ioc a p1,g t)+(∫ t in Ioc p1 p2,g t)=∫ t in Ioc a p2,g t:=by
   rw[<- intervalIntegral.integral_of_le f,<-intervalIntegral.integral_of_le d,<-intervalIntegral.integral_of_le (f.trans d)];exact intervalIntegral.integral_add_adjacent_intervals hh hg
  have hk:(∫ t in Ioc a p2,g t)+(∫ t in Ioc p2 b,g t)=∫ t in Ioc a b,g t:=by
   rw[<- intervalIntegral.integral_of_le (f.trans d),<-intervalIntegral.integral_of_le e,<-intervalIntegral.integral_of_le m];exact intervalIntegral.integral_add_adjacent_intervals (hh.trans hg) hp
  rw[hv,hk,Tl]
 linarith
lemma W8 {d:ℕ} (hd:3≤d):∃hg:J,0<hg/\∀u:O d->J,Ak u->(∫⁻ x in Zo (0:O d) 1,‖u x-Z2 (Zo (0:O d) 1) u‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal hg*(∫⁻ x in Zo (0:O d) 1,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
 have w2:(3:J)≤(d:J):=by exact_mod_cast hd
 have g9:0<(d:J)-2:=by linarith
 let γ:J:=(2*(d:J)-2)/((d:J)-2)
 have g0:1<γ:=by dsimp only[γ];rw[M9 g9];linarith
 have k:0<γ:=by linarith
 have gb:γ-1=(d:J)/((d:J)-2):=by dsimp only[γ];field_simp;ring
 let e:ContDiffBump ((1/2:J)):=⟨1/2,1,by norm_num,by norm_num⟩
 have hc:Ak (e:J->J):=e.contDiff;have h4:Al (deriv (e:J->J)):=by
  refine Ck (Ll (a:=-1) (b:=2)) ?_
  intro t ht;by_contra gi;have gv:(1:J) < |t-1/2|:=by
   simp only[mem_Icc,not_and_or,not_le] at gi;rcases gi with hlt | gv
   · rw[P7 (by linarith)];linarith
   · rw[G8 (by linarith)];linarith
  have wa:(e:J->J) =ᶠ[𝓝 t] fun _=>(0:J):=by
   have go:IsOpen {s:J | (1:J) < |s-1/2|}:=Gh Az ((continuous_id.sub Az).abs);filter_upwards [go.mem_nhds gv] with s hs;exact e.zero_of_le_dist (by rw[G5];exact hs.le)
  exact ht (by rw[wa.deriv_eq,deriv_const])
 obtain⟨M1,w5⟩:=h4.exists_bound_of_continuous (hc.continuous_deriv (by simp))
 have ha:0≤M1:=(Bs _).trans (w5 0);let hg:J:=γ*√ ((3:J)^d*(2*M1^2*(d:J)^2+2))+1
 have gg:0<hg:=by dsimp only[hg];positivity
 refine⟨hg,gg,fun u hu=>?_⟩
 let Q0:Set (O d):=Zo (0:O d) 1
 let B3:Set (O d):=box (fun _:Fin d=>(-1:J)) (fun _=>(3:J))
 let v:O d->J:=fun x=>u x-Z2 Q0 u
 let l:O d->J:=fun x=>∏j:Fin d,e (x.ofLp j)
 let w:O d->J:=fun x=>l x*v (Y1 x)
 let f:O d->J:=fun x=>M1*|v (Y1 x)|+‖fderiv J u (Y1 x)‖
 let g:O d->Z:=B3.indicator (fun x=>ofReal (f x))
 have ho:Continuous l:=continuous_finset_prod Ad fun j _=>e.continuous.comp (EuclideanSpace.proj j).continuous;have g2:Continuous v:=hu.continuous.sub Az;have he:Continuous w:=ho.mul (g2.comp Xq);have p:Continuous f:=(Ay (g2.comp Xq).abs).add
  ((hu.continuous_fderiv (by simp)).norm.comp Xq)
 have gy:Measurable g:=(p.measurable.ennreal_ofReal).indicator (Zw _ _);have h5:∀x:O d,x∉B3->l x=0:=by
  intro x hx;simp only[B3,box,M4,not_forall,not_and_or,not_lt,not_le] at hx;obtain⟨j,hj⟩:=hx;have gx:(1:J)≤|x.ofLp j-1/2|:=by
   rcases hj with hlt | hge
   · rw[P7 (by linarith)];linarith
   · rw[G8 (by linarith)];linarith
  have h0:e (x.ofLp j)=0:=e.zero_of_le_dist (by rw[G5];exact gx)
  exact Hm (Bj j) h0
 have q:∀x:O d,x∉B3->w x=0:=fun x hx=>by simp[w,h5 x hx]
 have h6:∀x∈Q0,w x=v x:=by
  intro x hx;have gs:l x=1:=by
   refine Finset.prod_eq_one fun j _=>e.one_of_mem_closedBall ?_
   have ⟨h1,h2⟩:=hx j;simp only[Li,Pi.zero_apply,I9] at h1 h2;rw[Metric.mem_closedBall,G5];change |x.ofLp j-1/2|≤1/2;rw[Em];constructor <;> linarith
  have gq:Y1 x=x:=by
   ext j
   have ⟨h1,h2⟩:=hx j;simp only[Li,Pi.zero_apply,I9] at h1 h2;exact Qw h1 h2.le
  simp[w,gs,gq]
 have w0:∫⁻ x:O d,‖w x‖ₑ^(2*(d:J)/((d:J)-2))<⊤:=by
  obtain⟨R,hR⟩:=Zb (fun _:Fin d=>(-1:J)) (fun _=>(3:J)) (fun _=>by norm_num)
  obtain⟨C,hC⟩:=(Bh (0:O d) R).exists_bound_of_continuousOn he.continuousOn;have w9:∫⁻ x:O d,‖w x‖ₑ^(2*(d:J)/((d:J)-2))≤∫⁻ _x in B3,ofReal ((max C 0)^(2*(d:J)/((d:J)-2))):=by
   rw[<- Dr (Zw _ _)];refine G3 fun x=>?_;by_cases hx:x∈B3
   · rw[Ba hx,<-B0 (le_max_right C 0) (by positivity)]
     refine Bf ?_ (by positivity)
     rw[<- B9];exact B7 ((hC x (hR hx)).trans (C9 C 0))
   · rw[B6 hx,q x hx,H8,Cz (by positivity)]
  refine w9.trans_lt ?_
  rw[Gn];exact G9 ENNReal.ofReal_lt_top (Yv _ _ (fun _=>by norm_num))
 have gz:∀(x:O d) (i:Fin d),‖w x‖ₑ^γ≤ofReal γ*∫⁻ t:J,‖w (A5 (Function.update x.ofLp i t))‖ₑ^((d:J)/((d:J)-2))*g (A5 (Function.update x.ofLp i t)):=by
  intro x i;by_cases gc:x∈B3
  · let c:J->O d:=fun t=>A5 (Function.update x.ofLp i t)
    have hk:∀t:J,c t=c 0+t•A4 i 1:=by
     intro t;ext j;simp only[c,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];by_cases hj:j=i
     · subst hj;simp
     · simp[hj]
    have h7:∀t:J,HasDerivAt c (A4 i 1) t:=by
     intro t;have h1:HasDerivAt (fun s:J=>c 0+s•A4 i (1:J))
      (A4 i 1) t:=by
      change HasDerivAt ((fun _:J=>c 0)+(fun s:J=>s•A4 i (1:J)))
       (A4 i 1) t
      simpa using (Lg t (c 0)).add ((Gp t).smul_const (A4 i 1))
     have g8:c=fun s=>c 0+s•A4 i 1:=funext hk;rwa [<- g8] at h1
    have m:Continuous c:=continuous_iff_continuousAt.mpr fun t=>(h7 t).continuousAt;have g1:x.ofLp i<2:=by have:=(gc i).2;linarith
    have hr:∀t∈Ioo (x.ofLp i) 2,c t∈B3:=by
     intro t ht j;by_cases hj:j=i
     · subst hj;simp only[c,Function.update_self]
       exact⟨(gc j).1.trans ht.1.le,by linarith [ht.2]⟩
     · simpa [c,N1 hj] using gc j
    have r:∀t:J,l (c t)=(∏j∈Ar i,e (x.ofLp j))*e t:=by
     intro t;dsimp only[l];rw[<- Ia Ad (fun j=>e ((c t).ofLp j)) (Bj i),Fa];congr 1
     · refine F4 rfl fun j hj=>?_
       simp[c,N1 (Finset.mem_erase.mp hj).1]
     · simp[c]
    have hi : |∏j∈Ar i,e (x.ofLp j)|≤1:=by
     rw[D9 (Pf fun _ _=>e.nonneg)];exact Finset.prod_le_one (fun _ _=>e.nonneg) (fun _ _=>e.le_one)
    let F:J->J:=fun t=>|w (c t)|^γ
    let hb:J->J:=fun t=>γ*(|w (c t)|^((d:J)/((d:J)-2))*f (c t))
    have ga:Ai F (Icc (x.ofLp i) 2):=(((he.comp m).abs).rpow_const fun _=>Hv k.le).continuousOn;have wc:F 2=0:=by
     have gr:e (2:J)=0:=e.zero_of_le_dist (by rw[G5];norm_num)
     simp[F,w,r,gr,Fs k.ne']
    have w6:Continuous hb:=Ay ((((he.comp m).abs).rpow_const fun _=>Hv (by positivity)).mul
     (p.comp m))
    have hy:∀t∈Ioo (x.ofLp i) 2,t≠0->t≠1->∃F':J,HasDerivAt F F' t/\|F'|≤hb t:=by
     intro t ht ht0 ht1;have g7:∃n:J,|n|=1/\HasDerivAt (fun s=>Y1 (c s)) (n•A4 i 1) t:=by
      have wd:∃n:J,|n|=1/\HasDerivAt Yy n t:=by
       rcases H9 ht0 with hlt0 | hgt0
       · exact⟨-1,by norm_num,Wz hlt0⟩
       · rcases H9 ht1 with hlt1 | hgt1
         · exact⟨1,by norm_num,Q2 hgt0 hlt1⟩
         · exact⟨-1,by norm_num,Q3 hgt1⟩
      obtain⟨n,g3,w1⟩:=wd;refine⟨n,g3,?_⟩;have w3:∀s:J,Y1 (c s)=Y1 (c 0)+(Yy s-Yy 0)•A4 i 1:=by
       intro s;ext j;simp only[Y1,c,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];by_cases hj:j=i
       · subst hj;simp
       · simp[hj]
      have h1:HasDerivAt (fun s:J=>Y1 (c 0)+(Yy s-Yy 0)•A4 i (1:J))
       (n•A4 i 1) t:=by
       change HasDerivAt ((fun _:J=>Y1 (c 0))+(fun s:J=>(Yy s-Yy 0)•A4 i (1:J)))
        (n•A4 i 1) t
       simpa using (Lg t (Y1 (c 0))).add
        ((w1.sub_const (Yy 0)).smul_const (A4 i 1))
      have g8:(fun s=>Y1 (c s))=fun s=>Y1 (c 0)+(Yy s-Yy 0)•A4 i 1:=funext w3;rwa [<- g8] at h1
     obtain⟨n,g3,h8⟩:=g7;have hh:HasDerivAt (fun s=>l (c s))
      ((∏j∈Ar i,e (x.ofLp j))*deriv (e:J->J) t) t:=by
      have h1:=((hc.differentiable (by simp) t).hasDerivAt).const_mul (∏j∈Ar i,e (x.ofLp j))
      have g8:(fun s=>l (c s))=fun s=>(∏j∈Ar i,e (x.ofLp j))*e s:=funext r;rwa [<- g8] at h1
     have hq:HasDerivAt (fun s=>v (Y1 (c s)))
      (fderiv J u (Y1 (c t)) (n•A4 i 1)) t:=by
      have gj:=((hu.differentiable (by simp) (Y1 (c t))).hasFDerivAt).comp_hasDerivAt t h8
      simpa [v] using gj.sub_const (Z2 Q0 u)
     have hp:=hh.mul hq;let w':J:=((∏j∈Ar i,e (x.ofLp j))*deriv (e:J->J) t)*v (Y1 (c t))+l (c t)*fderiv J u (Y1 (c t)) (n•A4 i 1)
     have gd : |w'|≤f (c t):=by
      have h1 : |((∏j∈Ar i,e (x.ofLp j))*deriv (e:J->J) t)*v (Y1 (c t))|≤M1*|v (Y1 (c t))|:=by
       rw[Fw,Fw];have wb : |deriv (e:J->J) t|≤M1:=by simpa [Bb] using w5 t
       calc
        |∏j∈Ar i,e (x.ofLp j)| * |deriv (e:J->J) t| * |v (Y1 (c t))|≤1*M1*|v (Y1 (c t))|:=Bi (G7 hi wb (C6 _) Fl) (C6 _)
        _ = M1*|v (Y1 (c t))|:=by ring
      have h2 : |l (c t)*fderiv J u (Y1 (c t)) (n•A4 i 1)|≤‖fderiv J u (Y1 (c t))‖:=by
       rw[Fw];have hz : |l (c t)|≤1:=by
        rw[D9 (Pf fun _ _=>e.nonneg)];exact Finset.prod_le_one (fun _ _=>e.nonneg) (fun _ _=>e.le_one)
       have gt:=F1 (fderiv J u (Y1 (c t))) (n•A4 i 1);rw[Bb,G1,Bb,g3,Fv,Oh,F9,F9] at gt
       calc
        |l (c t)| * |fderiv J u (Y1 (c t)) (n•A4 i 1)|≤1*‖fderiv J u (Y1 (c t))‖:=G7 hz gt (C6 _) Fl
        _ = ‖fderiv J u (Y1 (c t))‖:=Fi _
      exact (O3 _ _).trans (Cj h1 h2)
     have w7:=(Xy g0 (w (c t))).comp t hp;refine⟨(γ*|w (c t)|^(γ-1)*(if 0≤w (c t) then 1 else -1))*w',w7,?_⟩;rw[Fw,Fw,Fw,G8 k,D9 (Bc (C6 _) _),gb];have gk : |if 0≤w (c t) then (1:J) else -1|=1:=by split_ifs <;> norm_num
     rw[gk,F9,Cy];exact B5
      (B5 gd (Bc (C6 _) _)) k.le
    have g4:=Xt g1.le ga wc
     (fun t=>mul_nonneg k.le (mul_nonneg (Bc (C6 _) _) (Hx (mul_nonneg ha (C6 _)) (Bs _))))
     (w6.intervalIntegrable _ _) hy
    have g5:c (x.ofLp i)=x:=by ext j;simp[c]
    rw[show F (x.ofLp i)=|w x|^γ by simp[F,g5],D9 (Bc (C6 _) _)] at g4
    have gf:Ag (fun t:J=>|w (c t)|^((d:J)/((d:J)-2))*f (c t))
     (Icc (x.ofLp i) 2) volume :=
     ((((he.comp m).abs).rpow_const fun _=>Hv (by positivity)).mul
      (p.comp m)).continuousOn.integrableOn_Icc
    have ge : |w x|^γ≤γ*∫ t in Icc (x.ofLp i) 2,
     |w (c t)|^((d:J)/((d:J)-2))*f (c t):=by
     simpa [hb,integral_const_mul] using g4
    have gu:=B7 ge;rw[Bp k.le,<-B0 (C6 _) k.le,<-Bb,B9,Bm gf (B4 fun t=>mul_nonneg (Bc (C6 _) _) (Hx (mul_nonneg ha (C6 _)) (Bs _)))] at gu;refine gu.trans (Ca ?_ _);have hw:∫⁻ t in Icc (x.ofLp i) 2,ofReal (|w (c t)|^((d:J)/((d:J)-2))*f (c t))=∫⁻ t in Ioo (x.ofLp i) 2,ofReal (|w (c t)|^((d:J)/((d:J)-2))*f (c t)):=P8 Ioo_ae_eq_Icc.symm;rw[hw]
    calc
     ∫⁻ t in Ioo (x.ofLp i) 2,ofReal (|w (c t)|^((d:J)/((d:J)-2))*f (c t))=∫⁻ t in Ioo (x.ofLp i) 2,‖w (c t)‖ₑ^((d:J)/((d:J)-2))*g (c t):=by
      refine Gf Mq fun t ht=>?_
      rw[Bp (Bc (C6 _) _),<-B0 (C6 _) (by positivity),
       <- Bb,B9]
      simp[g,hr t ht]
     _ ≤ ∫⁻ t:J,‖w (c t)‖ₑ^((d:J)/((d:J)-2))*g (c t):=Il _ _
  · rw[q x gc,H8,Cz k]
    exact Ly
 have gw:=Qh hd he.measurable gy w0 gz;have gh:∫⁻ x in Q0,‖v x‖ₑ^(2*(d:J)/((d:J)-2))≤∫⁻ x:O d,‖w x‖ₑ^(2*(d:J)/((d:J)-2)):=by
  calc
   ∫⁻ x in Q0,‖v x‖ₑ^(2*(d:J)/((d:J)-2))=∫⁻ x in Q0,‖w x‖ₑ^(2*(d:J)/((d:J)-2)):=Gf (Za _ _) fun x hx=>by rw[h6 x hx]
   _ ≤ ∫⁻ x:O d,‖w x‖ₑ^(2*(d:J)/((d:J)-2)):=Il _ _
 have gp:∫⁻ x:O d,g x^(2:J)≤ofReal ((3:J)^d*(2*M1^2*(d:J)^2+2))*∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J):=by
  have gm:∀x:O d,g x^(2:J)=B3.indicator (fun z=>ofReal ((f z)^2)) x:=fun x=>by
   by_cases hx:x∈B3
   · simp only[g,Ba hx]
     rw[B0 (Hx (mul_nonneg ha (C6 _)) (Bs _)) (by positivity),
      Cq]
   · simp[g,hx]
  simp_rw[gm];rw[Dr (Zw _ _)];have h9:∫⁻ x in B3,ofReal ((f x)^2)≤ofReal ((3:J)^d)*∫⁻ y in Q0,ofReal (2*M1^2*(v y)^2+2*‖fderiv J u y‖^2):=by
   have gl:∀x:O d,ofReal ((f x)^2)≤ofReal (2*M1^2*(v (Y1 x))^2+2*‖fderiv J u (Y1 x)‖^2):=fun x=>by
    refine B7 ?_
    dsimp only[f];have h1:(M1*|v (Y1 x)|+‖fderiv J u (Y1 x)‖)^2≤2*(M1*|v (Y1 x)|)^2+2*‖fderiv J u (Y1 x)‖^2:=by nlinarith [Bl (M1*|v (Y1 x)|-‖fderiv J u (Y1 x)‖)]
    rw[G0,Hu] at h1;linarith
   exact (G3 gl).trans (Q4 _)
  refine h9.trans ?_
  have gn:=Qi (0:O d) zero_lt_one hu;rw[Tq,F9] at gn;obtain⟨R0,w4⟩:=Zb (fun _:Fin d=>(0:J)) (fun _=>1) (fun _=>Fl);have hn:=Bh (0:O d) R0;have hf:Ag (fun y=>(v y)^2) Q0 volume:=(g2.pow 2).continuousOn.integrableOn_compact hn |>.mono_set w4;have h3:Ag (fun y=>‖fderiv J u y‖^2) Q0 volume:=((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hn |>.mono_set w4
  have g6:∫⁻ y in Q0,ofReal (2*M1^2*(v y)^2+2*‖fderiv J u y‖^2)≤ofReal (2*M1^2*(d:J)^2+2)*∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J):=by
   have hv:Ag (fun y=>2*M1^2*(v y)^2+2*‖fderiv J u y‖^2) Q0 volume:=(hf.const_mul (2*M1^2)).add (h3.const_mul 2);have hm:∫⁻ y in Q0,ofReal (2*M1^2*(v y)^2+2*‖fderiv J u y‖^2)=ofReal (∫ y in Q0,(2*M1^2*(v y)^2+2*‖fderiv J u y‖^2)):=(Bm hv (B4 fun _=>by positivity)).symm
   have hl:∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J)=ofReal (∫ y in Q0,‖fderiv J u y‖^2):=by
    rw[Bm h3 (B4 fun _=>Bl _)];refine Cn fun y=>?_;rw[<- Cq,<-B0 (Bs _) (by positivity),
     B9]
   rw[hm,hl,<-Bp (by positivity)]
   refine B7 ?_
   rw[integral_add (hf.const_mul _) (h3.const_mul _),integral_const_mul,integral_const_mul];have w8:0≤∫ y in Q0,‖fderiv J u y‖^2:=Cw (Za _ _) fun _ _=>Bl _;nlinarith
  calc
   ofReal ((3:J)^d)*∫⁻ y in Q0,ofReal (2*M1^2*(v y)^2+2*‖fderiv J u y‖^2)≤ofReal ((3:J)^d)*(ofReal (2*M1^2*(d:J)^2+2)*∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J)):=Ca g6 _
   _ = ofReal ((3:J)^d*(2*M1^2*(d:J)^2+2))*∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J):=by rw[<- Cy,<-Bp (by positivity)]
 calc
  (∫⁻ x in Q0,‖v x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤(∫⁻ x:O d,‖w x‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J))):=Bf gh (by positivity)
  _ ≤ ofReal γ*(∫⁻ x:O d,g x^(2:J))^((1:J)/2):=gw
  _ ≤ ofReal γ*(ofReal ((3:J)^d*(2*M1^2*(d:J)^2+2))*∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J))^((1:J)/2):=Ca (Bf gp (by positivity)) _
  _ = ofReal (γ*√ ((3:J)^d*(2*M1^2*(d:J)^2+2)))*(∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J))^((1:J)/2):=by
   rw[Bq _ _ (by positivity),<-Cy,
    B0 (by positivity) (by positivity),
    <- D8,<-Bp k.le]
  _ ≤ ofReal hg*(∫⁻ y in Q0,‖fderiv J u y‖ₑ^(2:J))^((1:J)/2):=Fg (B7 (by dsimp only[hg];linarith)) _
theorem Xn {d:ℕ} (hd:3≤d):∃e:J,0<e/\∀(a:O d) {L:J},0<L->∀u:O d->J,Ak u->(∫⁻ x in Zo a L,‖u x-Z2 (Zo a L) u‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal e*(∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
 obtain⟨e,l,m⟩:=W8 hd;have q:(3:J)≤(d:J):=by exact_mod_cast hd
 have r:0<(d:J)-2:=by linarith
 refine⟨e,l,fun a L hL u hu=>?_⟩
 let uS:O d->J:=fun y=>u (a+L•y)
 have g:Ak uS:=hu.comp (contDiff_const.add ((L•Au J (O d)).contDiff));have f:Z2 (Zo a L) u=Z2 (Zo (0:O d) 1) uS:=by
  unfold Z2;rw[Ym a hL,X7 a hL (Za _ _),<-Ym a hL,Zy a hL.le,Zy _ Fl,Tq,Dx,Be (F3 hL.le d),Pg,inv_one,Fi,<-Cy,Gy (M3 hL d).ne',Fi]
 have c:∀y:O d,‖fderiv J uS y‖=L*‖fderiv J u (a+L•y)‖:=by
  intro y;have p:HasFDerivAt (fun z:O d=>a+L•z) (L•Au J (O d)) y:=by
   change HasFDerivAt ((fun _:O d=>a)+L•id) (L•Au J (O d)) y;simpa using (L9 a y).add ((Gr y).const_smul L)
  have n:=((hu.differentiable (by simp) (a+L•y)).hasFDerivAt).comp y p
  change ‖fderiv J (u ∘ fun z=>a+L•z) y‖=_;rw[n.fderiv];have w:(fderiv J u (a+L•y)).comp (L•Au J (O d))=L•fderiv J u (a+L•y):=by refine Hq fun v=>?_;simp
  rw[w,G1,Bd hL.le]
 have t:(∫⁻ x in Zo a L,‖u x-Z2 (Zo a L) u‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))=ofReal (L^(((d:J)-2)/2))*(∫⁻ y in Zo (0:O d) 1,‖uS y-Z2 (Zo (0:O d) 1) uS‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J))):=by
  rw[Ym a hL,Yh a hL (Za _ _),<-Ym a hL,f,Bq _ _ (by positivity)]
  congr 1
  rw[B0 (F3 hL.le d) (by positivity),
   <- Bu,<-C7 hL.le]
  congr 1;field_simp
 have s:(∫⁻ y in Zo (0:O d) 1,‖fderiv J uS y‖ₑ^(2:J))^((1:J)/2)=ofReal (L^(1-(d:J)/2))*(∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
  have b:∫⁻ y in Zo (0:O d) 1,‖fderiv J uS y‖ₑ^(2:J)=ofReal (L^2)*∫⁻ y in Zo (0:O d) 1,‖fderiv J u (a+L•y)‖ₑ^(2:J):=by
   rw[<- Ig _ _ Bo];refine Gf (Za _ _) fun y _=>?_;rw[<- B9,c y,Bp hL.le,Bq _ _ (by positivity),
    B0 hL.le (by positivity),Cq,B9]
  have k:∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J)=ofReal (L^d)*∫⁻ y in Zo (0:O d) 1,‖fderiv J u (a+L•y)‖ₑ^(2:J):=by rw[Ym a hL,Yh a hL (Za _ _)]
  have j:∫⁻ y in Zo (0:O d) 1,‖fderiv J u (a+L•y)‖ₑ^(2:J)=ofReal ((L^d)⁻¹)*∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J):=by rw[k,<-Cy,<-Bp (inv_nonneg.mpr (M3 hL d).le),Gy (M3 hL d).ne',Dx,Fi]
  rw[b,j,<-Cy,<-Bp (Bl L),Bq _ _ (by positivity)]
  congr 1
  rw[B0 (by positivity) (by positivity)]
  congr 1
  have h1:L^2*(L^d)⁻¹=L^(2-(d:J)):=by rw[Mt hL,Cq,Bu,E0]
  rw[h1,<-C7 hL.le];congr 1;ring
 rw[t]
 calc
  ofReal (L^(((d:J)-2)/2))*(∫⁻ y in Zo (0:O d) 1,‖uS y-Z2 (Zo (0:O d) 1) uS‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal (L^(((d:J)-2)/2))*(ofReal e*(∫⁻ y in Zo (0:O d) 1,‖fderiv J uS y‖ₑ^(2:J))^((1:J)/2)):=Ca (m uS g) _
  _ = ofReal e*(ofReal (L^(((d:J)-2)/2))*ofReal (L^(1-(d:J)/2)))*(∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by rw[s];ring
  _ = ofReal e*(∫⁻ x in Zo a L,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by rw[<- Bp (Bc hL.le _),<-H4 hL,show ((d:J)-2)/2+(1-(d:J)/2)=0 by ring,Ho,Dx,F9]
structure DyadicCube (d:ℕ) where
 c:O d
 s:J
 p:0 < s
def DyadicCube.S {d:ℕ} (Q:DyadicCube d):Set (O d):=Zo Q.c Q.s
noncomputable def DyadicCube.ch {d:ℕ} (Q:DyadicCube d) (b:Fin d->Bool):DyadicCube d where
 c:=Q.c+(Q.s/2)•A5 (fun i=>if b i then (1:J) else 0)
 s:=Q.s/2
 p:=Gz Q.p
def Zq {d:ℕ} (b:Fin d->Bool) (j:Fin d):Fin d->Bool:=fun i=>if i=j then !(b i) else b i
def Yr {d:ℕ} (hd:1≤d) (b:Fin d->Bool):Fin d->Bool:=Zq b ⟨0,hd⟩
lemma Qq {d:ℕ} (hd:1≤d) (b:Fin d->Bool):Yr hd b≠b:=by
 intro h;have:=Pm h ⟨0,hd⟩;simp[Yr,Zq] at this
lemma DyadicCube.ms {d:ℕ} (Q:DyadicCube d):Aj Q.S:=Za Q.c Q.s
lemma DyadicCube.cs {d:ℕ} (Q:DyadicCube d) (b:Fin d->Bool):(Q.ch b).S⊆Q.S:=by
 intro x hx i;have ⟨h1,h2⟩:=hx i;simp only[DyadicCube.ch,D2,Cg,Pi.add_apply,Ct,Bw] at h1 h2;have a:=Q.p;cases hb:b i <;> simp only[hb,L3,↓reduceIte,Dl,F9,H7] at h1 h2
 · exact⟨h1,by linarith⟩
 · exact⟨by linarith,by linarith⟩
lemma DyadicCube.dj {d:ℕ} (Q:DyadicCube d) {b₁ b₂:Fin d->Bool} (a:b₁≠b₂):Disjoint (Q.ch b₁).S (Q.ch b₂).S:=by
 have b:∃i:Fin d,b₁ i≠b₂ i:=by by_contra h;push_neg at h;exact a (funext h)
 obtain⟨i,hi⟩:=b;refine Set.disjoint_left.mpr fun x h1 h2=>?_;have ⟨a1,b1⟩:=h1 i;have ⟨a2,b2⟩:=h2 i;simp only[DyadicCube.ch,D2,Cg,Pi.add_apply,Ct,Bw] at a1 b1 a2 b2;cases hb1:b₁ i <;> cases hb2:b₂ i
 · exact hi (by rw[hb1,hb2])
 · simp only[hb1,hb2,L3,↓reduceIte,Dl,F9,H7] at a1 b1 a2 b2
   linarith
 · simp only[hb1,hb2,L3,↓reduceIte,Dl,F9,H7] at a1 b1 a2 b2
   linarith
 · exact hi (by rw[hb1,hb2])
lemma DyadicCube.iUnion_child {d:ℕ} (Q:DyadicCube d):(⋃ b:Fin d->Bool,(Q.ch b).S)=Q.S:=by
 ext x
 constructor
 · rintro ⟨_,⟨b,rfl⟩,hx⟩;exact Q.cs b hx
 · intro hx
   let b:Fin d->Bool:=fun i=>decide (Q.c.ofLp i+Q.s/2≤x.ofLp i)
   refine Set.mem_iUnion.mpr ⟨b,fun i=>?_⟩
   have ⟨h1,h2⟩:=hx i;simp only[DyadicCube.ch,D2,Cg,Pi.add_apply,Ct,Bw,b];by_cases a:Q.c.ofLp i+Q.s/2≤x.ofLp i
   · simp only[decide_eq_true_eq.mpr a,↓reduceIte,F9]
     exact⟨a,by linarith⟩
   · simp only[decide_eq_false_iff_not.mpr a,L3,↓reduceIte,Dl,H7]
     exact⟨h1,not_le.mp a⟩
lemma DyadicCube.cf {d:ℕ} (Q:DyadicCube d) (b:Fin d->Bool) (j:Fin d):(b j=false->(Q.ch (Zq b j)).c=(Q.ch b).c+(Q.s/2)•A4 j 1)/\(b j=true->(Q.ch b).c=(Q.ch (Zq b j)).c+(Q.s/2)•A4 j 1):=by
 constructor <;> intro hbj <;> ext i
 · simp only[DyadicCube.ch,Zq,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw]
   by_cases a:i=j
   · subst a;simp[hbj]
   · simp[a]
 · simp only[DyadicCube.ch,Zq,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw]
   by_cases a:i=j
   · subst a;simp[hbj]
   · simp[a]
lemma Qa {d:ℕ} (Q:DyadicCube d) (b:Fin d->Bool) (j:Fin d)
 {u:O d->J} (hu:Ak u) :
 |Z2 (Q.ch b).S u-Z2 (Q.ch (Zq b j)).S u|^2 ≤
  4*(d:J)*((d:J)+3)*(Q.s/2)^(2-(d:J))*(∫ z in (Q.ch b).S,‖fderiv J u z‖^2 ∂volume+∫ z in (Q.ch (Zq b j)).S,‖fderiv J u z‖^2):=by
 have a:=Q.cf b j;cases hbj:b j
 · have h:=Ys (Q.ch b).c (Gz Q.p) j hu
   rw[<- a.1 hbj] at h;exact h
 · have h:=Ys (Q.ch (Zq b j)).c (Gz Q.p) j hu
   rw[<- a.2 hbj] at h;rw[M5];change |Z2 (Q.ch (Zq b j)).S u-Z2 (Q.ch b).S u|^2≤4*(d:J)*((d:J)+3)*(Q.s/2)^(2-(d:J))*(∫ z in (Q.ch (Zq b j)).S,‖fderiv J u z‖^2 ∂volume+∫ z in (Q.ch b).S,‖fderiv J u z‖^2) at h;linarith [h]
lemma Xb {d:ℕ} (hd:2≤d) (Q:DyadicCube d)
 (bstar:Fin d->Bool) {u:O d->J} (hu:Ak u) :
 ∀(b₁ b₂:Fin d->Bool),b₁≠bstar->b₂≠bstar ->
  |Z2 (Q.ch b₁).S u-Z2 (Q.ch b₂).S u| ≤
   (d:J)*√ (4*(d:J)*((d:J)+3))*(Q.s/2)^(1-(d:J)/2)*√ (∫ z in Q.S \ (Q.ch bstar).S,‖fderiv J u z‖^2):=by
 have hs:0<Q.s:=Q.p;let A:Set (O d):=Q.S \ (Q.ch bstar).S
 have ho:Aj A:=Q.ms.diff (Q.ch bstar).ms;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>Q.p.le);have f:Ag (fun z=>‖fderiv J u z‖^2) Q.S volume:=((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
  (Bh 0 R) |>.mono_set hR
 have b:Ag (fun z=>‖fderiv J u z‖^2) A volume:=f.mono_set Set.diff_subset;let a:J:=√ (4*(d:J)*((d:J)+3))*(Q.s/2)^(1-(d:J)/2)*√ (∫ z in A,‖fderiv J u z‖^2)
 have l:0≤a:=by dsimp only[a];positivity
 have h5:∀(v:Fin d->Bool) (j:Fin d),v≠bstar->Zq v j≠bstar ->
  |Z2 (Q.ch v).S u-Z2 (Q.ch (Zq v j)).S u|≤a:=by
  intro v j hv hfv;have h1:=Qa Q v j hu;have h4:(Q.ch v).S⊆A:=fun x hx=>⟨Q.cs v hx,Set.disjoint_left.mp (Q.dj hv) hx⟩;have h3:(Q.ch (Zq v j)).S⊆A:=fun x hx=>⟨Q.cs _ hx,Set.disjoint_left.mp (Q.dj hfv) hx⟩;have he:Disjoint (Q.ch v).S (Q.ch (Zq v j)).S:=Q.dj (fun n=>by have:=Pm n j;simp[Zq] at this)
  have h0:(∫ z in (Q.ch v).S,‖fderiv J u z‖^2)+(∫ z in (Q.ch (Zq v j)).S,‖fderiv J u z‖^2)≤∫ z in A,‖fderiv J u z‖^2:=by
   rw[<- Pq he (Q.ch (Zq v j)).ms (b.mono_set h4) (b.mono_set h3)];exact Gs b (B4 fun _=>Bl _)
    (B4 (Set.union_subset h4 h3))
  have hsq : |Z2 (Q.ch v).S u-Z2 (Q.ch (Zq v j)).S u|^2≤a^2:=by
   have hf:((Q.s/2)^(1-(d:J)/2))^2=(Q.s/2)^(2-(d:J)):=by rw[<- Bu,<-C7 (Gz Q.p).le];congr 1;push_cast;ring
   have h7:0≤∫ z in A,‖fderiv J u z‖^2:=Cw ho fun _ _=>Bl _;have g:a^2=4*(d:J)*((d:J)+3)*(Q.s/2)^(2-(d:J))*∫ z in A,‖fderiv J u z‖^2:=by
    dsimp only[a];rw[G0,G0,Cs (by positivity),hf,Cs h7]
   rw[g];exact h1.trans (B5 h0 (by positivity))
  nlinarith [C6 (Z2 (Q.ch v).S u-Z2 (Q.ch (Zq v j)).S u)]
 have hk:∀(m:ℕ) (b₁ b₂:Fin d->Bool),(Finset.univ.filter fun i:Fin d=>b₁ i≠b₂ i).card=m->b₁≠bstar->b₂≠bstar ->
  |Z2 (Q.ch b₁).S u-Z2 (Q.ch b₂).S u|≤(m:J)*a:=by
  intro m;induction m with
  | zero =>
   intro b₁ b₂ q _ _;have n:b₁=b₂:=funext fun i=>by
    by_contra h6
    have hm:i∈Finset.univ.filter (fun j:Fin d=>b₁ j≠b₂ j):=Finset.mem_filter.mpr ⟨Bj i,h6⟩;have hw:0<(Finset.univ.filter (fun j:Fin d=>b₁ j≠b₂ j)).card:=Finset.card_pos.mpr ⟨i,hm⟩;omega
   subst n;simp
  | succ m ih =>
   intro b₁ b₂ q hb1 hb2;let S:=Finset.univ.filter fun i:Fin d=>b₁ i≠b₂ i
   by_cases hq:m=0
   · subst hq
     obtain⟨j,hj⟩:=Finset.card_eq_one.mp q;have hn:Zq b₁ j=b₂:=funext fun i=>by
      by_cases w:i=j
      · subst w
        have hh:i∈Finset.univ.filter (fun k:Fin d=>b₁ k≠b₂ k):=by rw[hj];exact Ml i
        have h6:b₁ i≠b₂ i:=(Finset.mem_filter.mp hh).2;cases h1:b₁ i <;> cases h2:b₂ i <;> simp_all [Zq]
      · have hg:i∉S:=by dsimp only[S];rw[hj];exact Finset.notMem_singleton.mpr w
        have n:b₁ i=b₂ i:=by by_contra h6;exact hg (Finset.mem_filter.mpr ⟨Bj i,h6⟩)
        simp[Zq,w,n]
     rw[<- hn];simpa using h5 b₁ j hb1 (hn.symm ▸ hb2)
   · have hl:1<S.card:=by dsimp only[S];omega
     obtain⟨r,hc,h9,hb,hi⟩:=Finset.one_lt_card.mp hl;have e:Zq b₁ r≠Zq b₁ h9:=fun n=>by
      have:=Pm n r
      simp[Zq,hi] at this
     have y:∃j∈S,Zq b₁ j≠bstar:=by
      by_cases h1:Zq b₁ r≠bstar
      · exact⟨r,hc,h1⟩
      · push_neg at h1
        exact⟨h9,hb,fun h2=>e (h1.trans h2.symm)⟩
     obtain⟨j,hj,t⟩:=y;have h8:(Finset.univ.filter fun i:Fin d=>Zq b₁ j i≠b₂ i).card=m:=by
      have hr:(Finset.univ.filter fun i:Fin d=>Zq b₁ j i≠b₂ i)=S.erase j:=by
       ext i
       simp only[Finset.mem_filter,Bj,Tu,Finset.mem_erase,S];by_cases w:i=j
       · subst w
         have h6:b₁ i≠b₂ i:=(Finset.mem_filter.mp hj).2;cases h1:b₁ i <;> cases h2:b₂ i <;> simp_all [Zq]
       · simp[Zq,w]
      rw[hr,Mu hj,q];omega
     have hp:=ih (Zq b₁ j) b₂ h8 t hb2;have hy:=h5 b₁ j hb1 t;have ht:=Tx (Z2 (Q.ch b₁).S u) (Z2 (Q.ch (Zq b₁ j)).S u)
      (Z2 (Q.ch b₂).S u)
     push_cast
     linarith
 intro b₁ b₂ hb1 hb2;have ha:((Finset.univ.filter fun i:Fin d=>b₁ i≠b₂ i).card:J)≤(d:J):=by exact_mod_cast (Finset.card_filter_le Ad _).trans (by simp)
 calc
  |Z2 (Q.ch b₁).S u-Z2 (Q.ch b₂).S u|≤((Finset.univ.filter fun i:Fin d=>b₁ i≠b₂ i).card:J)*a:=hk _ b₁ b₂ rfl hb1 hb2
  _ ≤ (d:J)*a:=Bi ha l
  _ = (d:J)*√ (4*(d:J)*((d:J)+3))*(Q.s/2)^(1-(d:J)/2)*√ (∫ z in Q.S \ (Q.ch bstar).S,‖fderiv J u z‖^2):=by dsimp only[a,A];ring
lemma Wq {d:ℕ} (hd:3≤d):∃j:J,0<j/\∀(Q:DyadicCube d) (bstar:Fin d->Bool) (u:O d->J),Ak u->(∫⁻ x in Q.S \ (Q.ch bstar).S,‖u x-Z2 (Q.ch (Yr (by omega) bstar)).S u‖ₑ ^
 (2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J))) ≤
 ofReal j*(∫⁻ x in Q.S \ (Q.ch bstar).S,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
 obtain⟨n,h8,hf⟩:=Xn hd;have hn:(3:J)≤(d:J):=by exact_mod_cast hd
 have h3:0<(d:J)-2:=by linarith
 let a:J:=2*(d:J)/((d:J)-2)
 have e:0<a:=by dsimp only[a];positivity
 have k:1≤a:=by dsimp only[a];rw[Ls h3];linarith
 let g:J:=(d:J)*√ (4*(d:J)*((d:J)+3))
 let j:J:=((2:J)^d)*(n+g)
 have h9:0<j:=by dsimp only[j,g];positivity
 refine⟨j,h9,fun Q bstar u hu=>?_⟩
 have hs:0<Q.s:=Q.p;let A:Set (O d):=Q.S \ (Q.ch bstar).S
 let cA:J:=Z2 (Q.ch (Yr (by omega) bstar)).S u
 have ha:A=⋃ b∈(Ar bstar),(Q.ch b).S:=by
  ext x
  constructor
  · rintro ⟨hh,hp⟩
    rw[<- Q.iUnion_child] at hh;obtain⟨b,hb⟩:=Set.mem_iUnion.mp hh;have v:b≠bstar:=fun h=>hp (h ▸ hb);exact Set.mem_iUnion₂.mpr ⟨b,Finset.mem_erase.mpr ⟨v,Bj b⟩,hb⟩
  · intro hx
    obtain⟨b,hb,hg⟩:=Set.mem_iUnion₂.mp hx;have v:b≠bstar:=(Finset.mem_erase.mp hb).1;exact⟨Q.cs b hg,Set.disjoint_left.mp (Q.dj v) hg⟩
 have l:ofReal (√ (∫ z in A,‖fderiv J u z‖^2))=(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
  obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>Q.p.le);have w:Ag (fun z=>‖fderiv J u z‖^2) A volume:=(((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
   (Bh 0 R)).mono_set (Set.diff_subset.trans hR)
  have hq:0≤∫ z in A,‖fderiv J u z‖^2:=Cw (Q.ms.diff (Q.ch bstar).ms) fun _ _=>Bl _;rw[D8,<-B0 hq (by positivity),
   Bm w (B4 fun _=>Bl _)]
  congr 1;refine Cn fun z=>?_
  rw[<- Cq,<-B0 (Bs _) (by positivity),
   B9]
 have he:∀b∈Ar bstar,(∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a)^(1/a)≤ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
  intro b hb;have v:b≠bstar:=(Finset.mem_erase.mp hb).1;have hc:(Q.ch b).S⊆A:=fun x hx=>⟨Q.cs b hx,Set.disjoint_left.mp (Q.dj v) hx⟩;let ho:Measure (O d):=o (Q.ch b).S
  have hl:(fun x:O d=>u x-cA)=(fun x=>u x-Z2 (Q.ch b).S u)+(fun _=>Z2 (Q.ch b).S u-cA):=by ext x;simp only[Pi.add_apply];ring
  have m:∀f:O d->J,(∫⁻ x in (Q.ch b).S,‖f x‖ₑ^a)^(1/a)=eLpNorm f (ofReal a) ho:=fun f=>by rw[B2 (ENNReal.ofReal_pos.mpr e).ne' Bo,Be e.le]
  have hi:(∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a)^(1/a)≤(∫⁻ x in (Q.ch b).S,‖u x-Z2 (Q.ch b).S u‖ₑ^a)^(1/a)+(∫⁻ _x in (Q.ch b).S,‖Z2 (Q.ch b).S u-cA‖ₑ^a)^(1/a):=by
   rw[m,m,m,hl];exact D4 (hu.continuous.sub Az).aestronglyMeasurable
    aestronglyMeasurable_const (ENNReal.one_le_ofReal.mpr k)
  have h7:(∫⁻ x in (Q.ch b).S,‖u x-Z2 (Q.ch b).S u‖ₑ^a)^(1/a)≤ofReal n*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
   have h0:1/a=((d:J)-2)/(2*(d:J)):=by dsimp only[a];field_simp
   rw[h0];exact (hf (Q.ch b).c (Gz Q.p) u hu).trans
    (Ca (Bf (I3 hc) (by positivity)) _)
  have h6:(∫⁻ _x in (Q.ch b).S,‖Z2 (Q.ch b).S u-cA‖ₑ^a)^(1/a)≤ofReal g*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
   rw[Gn,Bq _ _ (by positivity),
    <- Bt,Go e.ne',Ch]
   have r:volume (Q.ch b).S^(1/a)=ofReal ((Q.s/2)^(((d:J)-2)/2)):=by
    change volume (Zo (Q.ch b).c (Q.s/2))^(1/a)=_;rw[Zy _ (Gz Q.p).le,B0 (F3 (Gz Q.p).le d) (by positivity),
     <- Bu,<-C7 (Gz Q.p).le]
    congr 1;dsimp only[a];field_simp
   rw[r,<-B9,Bb,<-Bp (C6 _)];have hr:=Xb (by omega:2≤d) Q bstar hu b (Yr (by omega) bstar) v
    (Qq (by omega) bstar)
   have h4:(Q.s/2)^(1-(d:J)/2)*(Q.s/2)^(((d:J)-2)/2)=1:=by rw[<- H4 (Gz Q.p),show (1-(d:J)/2)+(((d:J)-2)/2)=0 by ring,Ho]
   have t : |Z2 (Q.ch b).S u-cA| * (Q.s/2)^(((d:J)-2)/2)≤ g*√ (∫ z in A,‖fderiv J u z‖^2):=by
    calc
     |Z2 (Q.ch b).S u-cA| * (Q.s/2)^(((d:J)-2)/2)≤(g*(Q.s/2)^(1-(d:J)/2)*√ (∫ z in A,‖fderiv J u z‖^2))*(Q.s/2)^(((d:J)-2)/2):=Bi hr (Bc (Gz Q.p).le _)
     _ = g*((Q.s/2)^(1-(d:J)/2)*(Q.s/2)^(((d:J)-2)/2))*√ (∫ z in A,‖fderiv J u z‖^2):=by ring
     _ = g*√ (∫ z in A,‖fderiv J u z‖^2):=by rw[h4,F9]
   calc
    ofReal (|Z2 (Q.ch b).S u-cA| * (Q.s/2)^(((d:J)-2)/2))≤ofReal (g*√ (∫ z in A,‖fderiv J u z‖^2)):=B7 t
    _ = ofReal g*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by rw[Bp (by dsimp only[g];positivity),l]
  calc
   (∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a)^(1/a)≤ofReal n*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2)+ofReal g*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=hi.trans (Cj h7 h6)
   _ = ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by rw[<- O2,<-Cx h8.le (by dsimp only[g];positivity)]
 have hk:∫⁻ x in A,‖u x-cA‖ₑ^a≤∑b∈Ar bstar,∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a:=by
  have h5:A=⋃ b:{x // x∈Ar bstar},(Q.ch b.1).S:=by rw[ha];ext x;simp
  rw[h5];have h:=Ox (μ:=(volume:Measure (O d)))
   (fun b:{x // x∈Ar bstar}=>(Q.ch b.1).S) (fun x=>‖u x-cA‖ₑ^a)
  rw[Hy,Nn (Ar bstar) (fun b=>∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a)] at h;exact h
 have q:∀b∈Ar bstar,∫⁻ x in (Q.ch b).S,‖u x-cA‖ₑ^a≤(ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=by
  intro b hb;have h1:=Bf (he b hb) e.le;rwa [<- Bt,F7 e.ne',Ch] at h1
 have y:((Ar bstar).card:Z)≤ofReal (((2:J)^d)^a):=by
  have h1:(Ar bstar).card≤2^d:=by
   calc
    (Ar bstar).card≤(Ad:Finset (Fin d->Bool)).card:=Finset.card_erase_le
    _ = 2^d:=by simp[Ii]
  have hm:(1:J)≤(2:J)^d:=by exact_mod_cast Pc
  have h2:((Ar bstar).card:J)≤((2:J)^d)^a:=by
   calc
    ((Ar bstar).card:J)≤(2:J)^d:=by exact_mod_cast h1
    _ = ((2:J)^d)^(1:J):=(F6 _).symm
    _ ≤ ((2:J)^d)^a:=T4 hm k
  calc
   ((Ar bstar).card:Z)=ofReal ((Ar bstar).card:J):=(Ld _).symm
   _ ≤ ofReal (((2:J)^d)^a):=B7 h2
 have hj:∫⁻ x in A,‖u x-cA‖ₑ^a≤(ofReal j*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=by
  calc
   ∫⁻ x in A,‖u x-cA‖ₑ^a≤∑_b∈Ar bstar,(ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=hk.trans (C5 q)
   _ = ((Ar bstar).card:Z)*(ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=by rw[Fk,H1]
   _ ≤ ofReal (((2:J)^d)^a)*(ofReal (n+g)*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=Fg y _
   _ = (ofReal j*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a:=by
    rw[<- B0 (by positivity) e.le,
     <- Bq _ _ e.le,<-Cy,
     <- Bp (by positivity)]
 have h0:((d:J)-2)/(2*(d:J))=1/a:=by dsimp only[a];field_simp
 rw[h0]
 calc
  (∫⁻ x in A,‖u x-cA‖ₑ^a)^(1/a)≤((ofReal j*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2))^a)^(1/a):=Bf hj (by positivity)
  _ = ofReal j*(∫⁻ z in A,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by rw[<- Bt,Go e.ne',Ch]
lemma W2 {d:ℕ} (hd:3≤d):∃f:J,0<f/\∀(Q:DyadicCube d) (b₀ b₁:Fin d->Bool) (u:O d->J),Ak u ->
 |Z2 (Q.ch (Yr (by omega) b₀)).S u -
  Z2 ((Q.ch b₀).ch (Yr (by omega) b₁)).S u| ≤
  f*Q.s^(1-(d:J)/2)*(√ (∫ z in Q.S \ (Q.ch b₀).S,‖fderiv J u z‖^2)+√ (∫ z in (Q.ch b₀).S \ ((Q.ch b₀).ch b₁).S,‖fderiv J u z‖^2)):=by
 have hh:(3:J)≤(d:J):=by exact_mod_cast hd
 let i0:Fin d:=⟨0,by omega⟩
 let i1:Fin d:=⟨1,by omega⟩
 have hg:i0≠i1:=by intro h;have:=Mx Fin.val h;norm_num [i0,i1] at this
 let K1:J:=(d:J)*(2:J)^((d:J)-1)
 let K2:J:=√ (4*(d:J)*((d:J)+3))*(4:J)^((d:J)/2-1)
 let K3:J:=(d:J)*√ (4*(d:J)*((d:J)+3))*(4:J)^((d:J)/2-1)
 let f:J:=K1+K2+K3+1
 refine⟨f,by dsimp only[f,K1,K2,K3];positivity,fun Q b₀ b₁ u hu=>?_⟩
 have ho:0<Q.s:=Q.p;let Q1:DyadicCube d:=Q.ch b₀
 let A0:Set (O d):=Q.S \ Q1.S
 let A1:Set (O d):=Q1.S \ (Q1.ch b₁).S
 let Kout_parent:DyadicCube d:=Q.ch (Yr (by omega) b₀)
 let c:Fin d->Bool:=fun i=>if i=i0 then !(b₀ i0) else if i=i1 then !(b₁ i1) else b₁ i
 have h5:c≠b₁:=fun h=>by
  have:=Pm h i1
  simp[c,hg.symm] at this
 let c':Fin d->Bool:=Zq c i0
 let Kout_sub:DyadicCube d:=Kout_parent.ch c'
 let Kin_sub:DyadicCube d:=Q1.ch c
 have b:Kout_sub.s=Q.s/4/\Kin_sub.s=Q.s/4:=by simp only[Kout_sub,Kin_sub,Kout_parent,Q1,DyadicCube.ch];constructor <;> ring
 have e:(b₀ i0=true->Kin_sub.c=Kout_sub.c+(Q.s/4)•A4 i0 1)/\(b₀ i0=false->Kout_sub.c=Kin_sub.c+(Q.s/4)•A4 i0 1):=by
  constructor <;> intro hb0 <;> ext i
  · simp only[Kin_sub,Kout_sub,Kout_parent,Q1,DyadicCube.ch,Yr,Zq,c',c,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw]
    by_cases hi:i=i0
    · subst hi;simp[i0,hb0];ring
    · have h3:i≠⟨0,by omega⟩:=hi
      simp[hi,h3]
  · simp only[Kin_sub,Kout_sub,Kout_parent,Q1,DyadicCube.ch,Yr,Zq,c',c,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw]
    by_cases hi:i=i0
    · subst hi;simp[i0,hb0];ring
    · have h3:i≠⟨0,by omega⟩:=hi
      simp[hi,h3]
 have a:Kout_parent.S⊆A0:=fun x hx=>⟨Q.cs _ hx,Set.disjoint_left.mp (Q.dj (Qq (by omega) b₀)) hx⟩
 have j:Kout_sub.S⊆A0:=(Kout_parent.cs c').trans a;have l:Kin_sub.S⊆A1:=fun x hx=>⟨Q1.cs c hx,Set.disjoint_left.mp (Q1.dj h5) hx⟩;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>Q.p.le);have g:Ag (fun z=>‖fderiv J u z‖^2) Q.S volume:=((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
  (Bh 0 R) |>.mono_set hR
 have n:Ag (fun z=>‖fderiv J u z‖^2) A0 volume:=g.mono_set Set.diff_subset;have h6:Ag (fun z=>‖fderiv J u z‖^2) A1 volume:=g.mono_set (Set.diff_subset.trans (Q.cs b₀));have t:0≤∫ z in A0,‖fderiv J u z‖^2:=Cw (Q.ms.diff Q1.ms) fun _ _=>Bl _;have hb:0≤∫ z in A1,‖fderiv J u z‖^2:=Cw (Q1.ms.diff (Q1.ch b₁).ms) fun _ _=>Bl _;have hl : |Z2 Kout_parent.S u-Z2 Kout_sub.S u|≤K1*Q.s^(1-(d:J)/2)*√ (∫ z in A0,‖fderiv J u z‖^2):=by
  rw[M5];have h7:Ag u Kout_parent.S volume:=hu.continuous.continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set
   ((Q.cs _).trans hR)
  have v:Ag (fun x=>(u x-Z2 Kout_parent.S u)^2) Kout_parent.S volume:=((hu.continuous.sub Az).pow 2).continuousOn.integrableOn_compact
   (Bh 0 R) |>.mono_set ((Q.cs _).trans hR)
  have k:(volume Kout_sub.S).toReal=(Q.s/4)^d:=by
   change (volume (Zo Kout_sub.c Kout_sub.s)).toReal=_;rw[b.1,Zy _ (by linarith [Q.p]),Be (by positivity)]
  have m:=Yx Kout_sub.ms Kout_parent.ms
   (Kout_parent.cs c') (by rw[k];positivity)
   (by change volume (Zo Kout_parent.c Kout_parent.s)<⊤;rw[Zy _ Kout_parent.p.le];exact ENNReal.ofReal_lt_top)
   h7 v
  have h0:=Qi Kout_parent.c Kout_parent.p hu;have hc:∫ z in Kout_parent.S,‖fderiv J u z‖^2≤∫ z in A0,‖fderiv J u z‖^2:=Gs n (B4 fun _=>Bl _)
   (B4 a)
  have hm : |Z2 Kout_sub.S u-Z2 Kout_parent.S u|^2≤(K1*Q.s^(1-(d:J)/2)*√ (∫ z in A0,‖fderiv J u z‖^2))^2:=by
   have hf:((Q.s/4)^d)⁻¹*((d:J)^2*(Q.s/2)^2)=K1^2*(Q.s^(1-(d:J)/2))^2:=by
    dsimp only[K1];have h4:(Q.s/4)^d=Q.s^d/(4:J)^d:=Lk _ _ _;have hq:(Q.s^(1-(d:J)/2))^2=Q.s^(2-(d:J)):=by rw[<- Bu,<-C7 Q.p.le];congr 1;push_cast;ring
    have hn:Q.s^(2-(d:J))=Q.s^2/Q.s^d:=by rw[Mt Q.p,Cq,Bu]
    have hp:((2:J)^((d:J)-1))^2=(4:J)^d/4:=by
     rw[<- Bu,<-C7 (by norm_num:(0:J)≤2),
      show ((d:J)-1)*(2:ℕ)=2*(d:J)-2 by push_cast;ring,
      Mt (by norm_num:(0:J)<2),Cq,C7 (by norm_num:(0:J)≤2),
      Cq,Bu,show (2:J)^2=4 by norm_num]
    rw[h4,hq,hn,G0,hp];field_simp [Q.p.ne'];ring
   rw[G0,G0,Cs t,<-hf,Cy];rw[k] at m;change |Z2 Kout_sub.S u-Z2 Kout_parent.S u|^2≤_;have y:Kout_parent.s=Q.s/2:=rfl;rw[y] at h0;exact m.trans ((B5 h0 (by positivity)).trans
    (B5 (B5 hc (by positivity)) (by positivity)))
  nlinarith [C6 (Z2 Kout_sub.S u-Z2 Kout_parent.S u),show 0≤K1*Q.s^(1-(d:J)/2)*√ (∫ z in A0,‖fderiv J u z‖^2) by dsimp only[K1];positivity]
 have hk : |Z2 Kout_sub.S u-Z2 Kin_sub.S u|≤K2*Q.s^(1-(d:J)/2)*(√ (∫ z in A0,‖fderiv J u z‖^2)+√ (∫ z in A1,‖fderiv J u z‖^2)):=by
  have r : |Z2 Kout_sub.S u-Z2 Kin_sub.S u|^2≤4*(d:J)*((d:J)+3)*(Q.s/4)^(2-(d:J))*(∫ z in Kout_sub.S,‖fderiv J u z‖^2 ∂volume+∫ z in Kin_sub.S,‖fderiv J u z‖^2):=by
   cases hb0:b₀ i0
   · have h:=Ys Kin_sub.c (by linarith [Q.p]:0<Q.s/4) i0 hu
     rw[<- e.2 hb0] at h;rw[M5];have h' : |Z2 Kin_sub.S u-Z2 Kout_sub.S u|^2≤4*(d:J)*((d:J)+3)*(Q.s/4)^(2-(d:J))*(∫ z in Kin_sub.S,‖fderiv J u z‖^2 ∂volume+∫ z in Kout_sub.S,‖fderiv J u z‖^2):=by simpa only[DyadicCube.S,b.1,b.2] using h
     linarith [h']
   · have h:=Ys Kout_sub.c (by linarith [Q.p]:0<Q.s/4) i0 hu
     rw[<- e.1 hb0] at h;simpa only[DyadicCube.S,b.1,b.2] using h
  have h9:∫ z in Kout_sub.S,‖fderiv J u z‖^2≤∫ z in A0,‖fderiv J u z‖^2:=Gs n (B4 fun _=>Bl _)
   (B4 j)
  have he:∫ z in Kin_sub.S,‖fderiv J u z‖^2≤∫ z in A1,‖fderiv J u z‖^2:=Gs h6 (B4 fun _=>Bl _)
   (B4 l)
  have q:(Q.s/4)^(2-(d:J))=((4:J)^((d:J)/2-1)*Q.s^(1-(d:J)/2))^2:=by
   rw[P4 Q.p.le (by norm_num:(0:J)≤4),G0,
    <- Bu,<-C7 (by norm_num:(0:J)≤4),
    <- Bu,<-C7 Q.p.le]
   have h1:((d:J)/2-1)*(2:ℕ)=-((2:J)-(d:J)):=by push_cast;ring
   have h2:(1-(d:J)/2)*(2:ℕ)=2-(d:J):=by push_cast;ring
   rw[h1,h2,Iq (by norm_num:(0:J)≤4),Ma]
  have w:(∫ z in A0,‖fderiv J u z‖^2)+(∫ z in A1,‖fderiv J u z‖^2)≤(√ (∫ z in A0,‖fderiv J u z‖^2)+√ (∫ z in A1,‖fderiv J u z‖^2))^2:=by
   rw[add_sq,Cs t,Cs hb];nlinarith [Cd (∫ z in A0,‖fderiv J u z‖^2),Cd (∫ z in A1,‖fderiv J u z‖^2)]
  have hm : |Z2 Kout_sub.S u-Z2 Kin_sub.S u|^2≤(K2*Q.s^(1-(d:J)/2)*(√ (∫ z in A0,‖fderiv J u z‖^2)+√ (∫ z in A1,‖fderiv J u z‖^2)))^2:=by
   have ha:(K2*Q.s^(1-(d:J)/2))^2=4*(d:J)*((d:J)+3)*(Q.s/4)^(2-(d:J)):=by
    dsimp only[K2];rw[Cy,G0,Cs (by positivity),q]
   rw[G0,ha];exact r.trans (B5 ((Cj h9 he).trans w) (by positivity))
  nlinarith [C6 (Z2 Kout_sub.S u-Z2 Kin_sub.S u),show 0≤K2*Q.s^(1-(d:J)/2)*(√ (∫ z in A0,‖fderiv J u z‖^2)+√ (∫ z in A1,‖fderiv J u z‖^2)) by dsimp only[K2];positivity]
 have hj : |Z2 Kin_sub.S u-Z2 (Q1.ch (Yr (by omega) b₁)).S u|≤K3*Q.s^(1-(d:J)/2)*√ (∫ z in A1,‖fderiv J u z‖^2):=by
  have h:=Xb (by omega:2≤d) Q1 b₁ hu c (Yr (by omega) b₁)
   h5 (Qq (by omega) b₁)
  have h8:Q1.s/2=Q.s/4:=by dsimp only[Q1,DyadicCube.ch];ring
  rw[h8] at h;have q:(Q.s/4)^(1-(d:J)/2)=(4:J)^((d:J)/2-1)*Q.s^(1-(d:J)/2):=by
   rw[P4 Q.p.le (by norm_num:(0:J)≤4),
    show (d:J)/2-1=-(1-(d:J)/2) by ring,
    Iq (by norm_num:(0:J)≤4),Ma]
  rw[q] at h;dsimp only[K3];linarith
 have hr : |Z2 Kout_parent.S u-Z2 (Q1.ch (Yr (by omega) b₁)).S u| ≤
  |Z2 Kout_parent.S u-Z2 Kout_sub.S u| +
  |Z2 Kout_sub.S u-Z2 Kin_sub.S u| +
  |Z2 Kin_sub.S u-Z2 (Q1.ch (Yr (by omega) b₁)).S u|:=by
  have h1:=Tx (Z2 Kout_parent.S u) (Z2 Kout_sub.S u)
   (Z2 (Q1.ch (Yr (by omega) b₁)).S u)
  have h2:=Tx (Z2 Kout_sub.S u) (Z2 Kin_sub.S u)
   (Z2 (Q1.ch (Yr (by omega) b₁)).S u)
  linarith
 have ht:0≤Q.s^(1-(d:J)/2)*√ (∫ z in A0,‖fderiv J u z‖^2):=by positivity
 have hs:0≤Q.s^(1-(d:J)/2)*√ (∫ z in A1,‖fderiv J u z‖^2):=by positivity
 dsimp only[f];nlinarith [show 0≤K1 by dsimp only[K1];positivity,show 0≤K2 by dsimp only[K2];positivity,show 0≤K3 by dsimp only[K3];positivity]
lemma Qb {m:ℕ} {α:J} (a:0≤α) (d:α<1)
 (g:Fin m->J) (hg:∀j,0≤ g j) :
 ∑k:Fin m,(∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*g j else 0)^2≤(1/(1-α))^2*∑j:Fin m,(g j)^2:=by
 have c:0<1-α:=by linarith
 have b:∀n:ℕ,∑t∈Finset.range n,α^t≤1/(1-α):=by
  intro n;rw[geom_sum_eq d.ne];have h1:(α^n-1)/(α-1)=(1-α^n)/(1-α):=by rw[<- neg_div_neg_eq];congr 1 <;> ring
  rw[h1];exact Mi (by linarith [F3 a n]) c.le
 have e:∀k:Fin m,(∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*g j else 0)^2≤(1/(1-α))*∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*(g j)^2 else 0:=by
  intro k;have p:=Td Ad
   (fun j:Fin m=>if j.1≤k.1 then √ (α^(k.1-j.1)) else 0)
   (fun j:Fin m=>if j.1≤k.1 then √ (α^(k.1-j.1))*g j else 0)
  have r:∑j:Fin m,(if j.1≤k.1 then √ (α^(k.1-j.1)) else 0)*(if j.1≤k.1 then √ (α^(k.1-j.1))*g j else 0)=∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*g j else 0:=by
   refine Br rfl fun j _=>?_
   split_ifs
   · rw[<- Cy,Iz (F3 a _)]
   · simp
  have u:∑j:Fin m,(if j.1≤k.1 then √ (α^(k.1-j.1)) else 0)^2≤1/(1-α):=by
   have f:∑j:Fin m,(if j.1≤k.1 then √ (α^(k.1-j.1)) else 0)^2=∑j∈Finset.univ.filter (fun j:Fin m=>j.1≤k.1),α^(k.1-j.1):=by
    rw[Ib];refine Br rfl fun j _=>?_;split_ifs
    · exact Cs (F3 a _)
    · simp
   rw[f];have l:∑j∈Finset.univ.filter (fun j:Fin m=>j.1≤k.1),α^(k.1-j.1)≤∑t∈Finset.range (k.1+1),α^t:=by
    calc
     ∑j∈Finset.univ.filter (fun j:Fin m=>j.1≤k.1),α^(k.1-j.1)=∑t∈(Finset.univ.filter (fun j:Fin m=>j.1≤k.1)).image (fun j:Fin m=>k.1-j.1),α^t:=by
      rw[Finset.sum_image];intro j₁ hj₁ j₂ hj₂ heq;have h1:j₁.1≤k.1:=(Finset.mem_filter.mp hj₁).2;have h2:j₂.1≤k.1:=(Finset.mem_filter.mp hj₂).2;dsimp only at heq;exact Gv (by omega)
     _ ≤ ∑t∈Finset.range (k.1+1),α^t:=by
      refine Ij ?_ fun _ _ _=>F3 a _
      intro t ht;obtain⟨j,hj,rfl⟩:=Finset.mem_image.mp ht;exact Finset.mem_range.mpr (by omega)
   exact l.trans (b (k.1+1))
  have s:∑j:Fin m,(if j.1≤k.1 then √ (α^(k.1-j.1))*g j else 0)^2=∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*(g j)^2 else 0:=by
   refine Br rfl fun j _=>?_
   split_ifs
   · rw[G0,Cs (F3 a _)]
   · simp
  rw[r,s] at p;exact p.trans (Bi u (Cl fun j _=>by split_ifs <;> positivity))
 have q:∀j:Fin m,∑k:Fin m,(if j.1≤k.1 then α^(k.1-j.1) else 0)≤1/(1-α):=by
  intro j;rw[<- Ib]
  calc
   ∑k∈Finset.univ.filter (fun k:Fin m=>j.1≤k.1),α^(k.1-j.1)=∑t∈(Finset.univ.filter (fun k:Fin m=>j.1≤k.1)).image (fun k:Fin m=>k.1-j.1),α^t:=by
    rw[Finset.sum_image];intro k₁ hk₁ k₂ hk₂ heq;have h1:j.1≤k₁.1:=(Finset.mem_filter.mp hk₁).2;have h2:j.1≤k₂.1:=(Finset.mem_filter.mp hk₂).2;dsimp only at heq;exact Gv (by omega)
   _ ≤ ∑t∈Finset.range m,α^t:=by
    refine Ij ?_ fun _ _ _=>F3 a _
    intro t ht;obtain⟨k,hk,rfl⟩:=Finset.mem_image.mp ht;exact Finset.mem_range.mpr (by omega)
   _ ≤ 1/(1-α):=b m
 calc
  ∑k:Fin m,(∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*g j else 0)^2≤∑k:Fin m,(1/(1-α))*∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*(g j)^2 else 0:=C5 fun k _=>e k
  _ = (1/(1-α))*∑j:Fin m,∑k:Fin m,if j.1≤k.1 then α^(k.1-j.1)*(g j)^2 else 0:=by rw[<- D1,Finset.sum_comm]
  _ = (1/(1-α))*∑j:Fin m,(∑k:Fin m,if j.1≤k.1 then α^(k.1-j.1) else 0)*(g j)^2:=by
   congr 1;refine Br rfl fun j _=>?_
   rw[Ge];refine Br rfl fun k _=>by split_ifs <;> ring
  _ ≤ (1/(1-α))*∑j:Fin m,(1/(1-α))*(g j)^2:=B5 (C5 fun j _=>Bi (q j) (Bl _)) (by positivity)
  _ = (1/(1-α))^2*∑j:Fin m,(g j)^2:=by rw[<- D1,<-Cy,sq]
theorem Wg {d:ℕ} (hd:3≤d):∃g7:J,0 < g7/\∀(m:ℕ) (hm:1≤ m)
 (Q:Fin (m+1)->DyadicCube d) (b:Fin m->Fin d->Bool),
 (∀k:Fin m,Q k.succ=(Q k.castSucc).ch (b k)) ->
 ∀u:O d->J,Ak u->(∫⁻ x in (Q 0).S \ (Q (Fin.last m)).S,‖u x-Z2 ((Q 0).ch (Yr (by omega) (b ⟨0,hm⟩))).S u‖ₑ ^
  (2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J))) ≤
  ofReal g7*(∫⁻ x in (Q 0).S \ (Q (Fin.last m)).S,‖fderiv J u x‖ₑ^(2:J))^((1:J)/2):=by
 obtain⟨ho,h5,gw⟩:=Wq hd;obtain⟨v,h6,wb⟩:=W2 hd;have wp:(3:J)≤(d:J):=by exact_mod_cast hd
 have gl:0<(d:J)-2:=by linarith
 let e:J:=2*(d:J)/((d:J)-2)
 have t:0<e:=by dsimp only[e];positivity
 have gz:2<e:=by dsimp only[e];rw[N7 gl];linarith
 let α:J:=1/√ 2
 have g0:0≤α:=by dsimp only[α];positivity
 have hz:α<1:=by
  dsimp only[α];rw[Tw (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)
 let l:J:=ho+3*v
 let g7:J:=l*(1/(1-α))+1
 refine⟨g7,by dsimp only[g7,l];positivity,fun m hm Q b h4 u hu=>?_⟩
 let A:Fin m->Set (O d):=fun k=>(Q k.castSucc).S \ (Q k.succ).S
 let c:Fin m->J:=fun k=>Z2 ((Q k.castSucc).ch (Yr (by omega) (b k))).S u
 let Ω:Set (O d):=(Q 0).S \ (Q (Fin.last m)).S
 have hr:∀k:Fin m,(Q k.succ).S⊆(Q k.castSucc).S:=fun k=>by rw[h4 k];exact (Q k.castSucc).cs (b k)
 have y:∀ {i j:Fin (m+1)},i≤j->(Q j).S⊆(Q i).S:=by
  intro i j hij;have hw:∀n:ℕ,∀(a:Fin (m+1)),(ha:a.1+n < m+1)->(Q ⟨a.1+n,ha⟩).S⊆(Q a).S:=by
   intro n;induction n with
   | zero=>intro a ha;exact E1
   | succ n ih =>
    intro a ha;have r:a.1+n < m:=by omega
    have h1:=hr ⟨a.1+n,r⟩;exact h1.trans (ih a (by omega))
  have wd:i.1+(j.1-i.1)=j.1:=by omega
  have h:=hw (j.1-i.1) i (by omega)
  have gk:(⟨i.1+(j.1-i.1),by omega⟩:Fin (m+1))=j:=Gv wd
  rwa [gk] at h
 have h9:∀k:Fin (m+1),(Q k).s=(Q 0).s/(2:J)^k.1:=by
  intro ⟨k,hk⟩;induction k with
  | zero=>simp
  | succ k ih =>
   have r:k < m:=by omega
   have h1:=h4 ⟨k,r⟩;have gq:(Q ⟨k+1,hk⟩).s=(Q ⟨k,by omega⟩).s/2:=by change (Q (Fin.succ ⟨k,r⟩)).s=_;rw[h1];rfl
   rw[gq,ih (by omega),div_div,pow_succ]
 have hh:Ω=⋃ k:Fin m,A k:=by
  ext x
  constructor
  · rintro ⟨ws,w1⟩
    classical
    let S:Finset (Fin (m+1)):=Finset.univ.filter fun j:Fin (m+1)=>x∈(Q j).S
    have wr:(0:Fin (m+1))∈S:=Finset.mem_filter.mpr ⟨Bj (0:Fin (m+1)),ws⟩;let h8:=S.max' ⟨0,wr⟩
    have hf:x∈(Q h8).S:=(Finset.mem_filter.mp (S.max'_mem ⟨0,wr⟩)).2;have g5:h8.1 < m:=by
     by_contra hge
     have r:=h8.isLt;have gk:h8=Fin.last m:=Gv (by simp only[Fin.val_last];omega)
     exact w1 (gk ▸ hf)
    refine Set.mem_iUnion.mpr ⟨⟨h8.1,g5⟩,hf,fun w9=>?_⟩
    have g2:(⟨h8.1+1,by omega⟩:Fin (m+1))∈S:=Finset.mem_filter.mpr ⟨Bj _,w9⟩
    have wa:=S.le_max' _ g2;exact Nat.not_succ_le_self h8.1 wa
  · intro hx
    obtain⟨k,wi,wh⟩:=Set.mem_iUnion.mp hx;refine⟨y (Lu k.castSucc) wi,fun w1=>?_⟩;exact wh (y (Fin.le_last k.succ) w1)
 have gm:Ao (fun k₁ k₂:Fin m=>Disjoint (A k₁) (A k₂)):=by
  intro k₁ k₂ hne;rcases H9 hne with r | r
  · refine Set.disjoint_left.mpr fun x h1 h2=>?_
    exact h1.2 (y (show k₁.succ≤k₂.castSucc from r) h2.1)
  · refine Set.disjoint_left.mpr fun x h1 h2=>?_
    exact h2.2 (y (show k₂.succ≤k₁.castSucc from r) h1.1)
 have hc:∀k:Fin m,Aj (A k):=fun k=>(Q k.castSucc).ms.diff (Q k.succ).ms;obtain⟨R,hR⟩:=Zb (Q 0).c.ofLp (fun _=>(Q 0).s) (fun _=>(Q 0).p.le);have h0:Ag (fun z=>‖fderiv J u z‖^2) (Q 0).S volume:=((hu.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
  (Bh 0 R) |>.mono_set hR
 let g:Fin m->J:=fun k=>√ (∫ z in A k,‖fderiv J u z‖^2)
 have h7:∀k,0≤ g k:=fun k=>Cd _;have hq:∀k:Fin m,ofReal (g k)=(∫⁻ z in A k,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
  intro k;have gd:A k⊆(Q 0).S:=Set.diff_subset.trans (y (Lu _));have wo:Ag (fun z=>‖fderiv J u z‖^2) (A k) volume:=h0.mono_set gd;have gf:0≤∫ z in A k,‖fderiv J u z‖^2:=Cw (hc k) fun _ _=>Bl _;rw[show g k=√ (∫ z in A k,‖fderiv J u z‖^2) from rfl,D8,<-B0 gf (by positivity),
   Bm wo (B4 fun _=>Bl _)]
  congr 1;refine Cn fun z=>?_
  rw[<- Cq,<-B0 (Bs _) (by positivity),
   B9]
 let q:Fin m->J:=fun k=>∑j:Fin m,if j.1≤k.1 then α^(k.1-j.1)*g j else 0
 have w:∀k,0≤q k:=fun k=>Cl fun j _=>by split_ifs <;> positivity
 have he:∀k:Fin m,(∫⁻ x in A k,‖u x-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤ofReal (l*q k):=by
  intro k;have hb:∀f:O d->J,(∫⁻ x in A k,‖f x‖ₑ^e)^(1/e)=eLpNorm f (ofReal e) (o (A k)):=fun f=>by rw[B2 (ENNReal.ofReal_pos.mpr t).ne' Bo,Be t.le]
  have wj:(∫⁻ x in A k,‖u x-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤(∫⁻ x in A k,‖u x-c k‖ₑ^e)^(1/e)+(∫⁻ _x in A k,‖c k-c ⟨0,hm⟩‖ₑ^e)^(1/e):=by
   rw[hb,hb,hb,show (fun x=>u x-c ⟨0,hm⟩)=(fun x=>u x-c k)+(fun _=>c k-c ⟨0,hm⟩) by ext x;simp only[Pi.add_apply];ring]
   exact D4 (hu.continuous.sub Az).aestronglyMeasurable
    aestronglyMeasurable_const (ENNReal.one_le_ofReal.mpr (by linarith))
  have h1:(∫⁻ x in A k,‖u x-c k‖ₑ^e)^(1/e)≤ofReal (ho*g k):=by
   have gi:1/e=((d:J)-2)/(2*(d:J)):=by dsimp only[e];field_simp
   rw[gi,Bp h5.le,hq k];have hl:=gw (Q k.castSucc) (b k) u hu;simpa only[A,c,<-h4 k] using hl
  have h2:(∫⁻ _x in A k,‖c k-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤ofReal (3*v*q k):=by
   rw[Gn,Bq _ _ (by positivity),
    <- Bt,Go t.ne',Ch]
   have g8:volume (A k)^(1/e)≤ofReal ((Q k.castSucc).s^(((d:J)-2)/2)):=by
    have gd:A k⊆(Q k.castSucc).S:=Set.diff_subset
    calc
     volume (A k)^(1/e)≤volume (Q k.castSucc).S^(1/e):=Bf (Gd gd) (by positivity)
     _ = ofReal ((Q k.castSucc).s^(((d:J)-2)/2)):=by
      change volume (Zo (Q k.castSucc).c (Q k.castSucc).s)^(1/e)=_;rw[Zy _ (Q k.castSucc).p.le,B0 (F3 (Q k.castSucc).p.le d) (by positivity),
       <- Bu,<-C7 (Q k.castSucc).p.le]
      congr 1;dsimp only[e];field_simp
   have w4 : |c k-c ⟨0,hm⟩| * (Q k.castSucc).s^(((d:J)-2)/2)≤3*v*q k:=by
    have hv : |c k-c ⟨0,hm⟩|≤∑j∈Finset.range k.1,if r:j+1 < m then |c ⟨j+1,r⟩-c ⟨j,by omega⟩| else 0:=by
     have gc:c k-c ⟨0,hm⟩=∑j∈Finset.range k.1,if r:j+1 < m then (c ⟨j+1,r⟩-c ⟨j,by omega⟩) else 0:=by
      let hg:ℕ->J:=fun n=>if hn:n < m then c ⟨n,hn⟩ else 0
      have h1:=Nc hg k.1;have h2:hg k.1=c k:=by simp[hg,k.isLt]
      have h3:hg 0=c ⟨0,hm⟩:=by dsimp only[hg];rw[O1 (by omega)]
      rw[h2,h3] at h1;rw[<- h1];refine Br rfl fun j hj=>?_;have r:j+1 < m:=by have:=Finset.mem_range.mp hj;omega
      simp[hg,r,show j < m by omega]
     rw[gc];refine (Im _ _).trans (C5 fun j _=>?_);split_ifs <;> simp
    have g9:∀j∈Finset.range k.1,(if r:j+1 < m then |c ⟨j+1,r⟩-c ⟨j,by omega⟩| else 0)*(Q k.castSucc).s^(((d:J)-2)/2)≤v*(if r:j+1 < m then α^(k.1-j)*g ⟨j,by omega⟩+α^(k.1-j)*g ⟨j+1,r⟩ else 0):=by
     intro j hj;have gx:j<k.1:=Finset.mem_range.mp hj;have r:j+1 < m:=by omega
     rw[O1 r,O1 r];have w0:=wb (Q (Fin.castSucc ⟨j,by omega⟩)) (b ⟨j,by omega⟩) (b ⟨j+1,r⟩) u hu
     have gs:c ⟨j,by omega⟩=Z2 ((Q (Fin.castSucc ⟨j,by omega⟩)).ch (Yr (by omega) (b ⟨j,by omega⟩))).S u:=rfl
     have ge:c ⟨j+1,r⟩=Z2 (((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).ch (Yr (by omega) (b ⟨j+1,r⟩))).S u:=by
      dsimp only[c];have gk:Q (Fin.castSucc ⟨j+1,r⟩)=(Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩):=by rw[<- h4 ⟨j,by omega⟩];rfl
      rw[gk]
     have wq:A ⟨j,by omega⟩=(Q (Fin.castSucc ⟨j,by omega⟩)).S \ ((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).S:=by dsimp only[A];rw[h4 ⟨j,by omega⟩]
     have wg:A ⟨j+1,r⟩=((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).S \
      (((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).ch (b ⟨j+1,r⟩)).S:=by
      dsimp only[A];have g1:Q (Fin.castSucc ⟨j+1,r⟩)=(Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩):=by rw[<- h4 ⟨j,by omega⟩];rfl
      have gj:Q (Fin.succ ⟨j+1,r⟩)=((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).ch (b ⟨j+1,r⟩):=by rw[h4 ⟨j+1,r⟩,g1]
      rw[g1,gj]
     rw[M5,gs,ge];rw[<- wq,<-wg] at w0;have gt:(Q (Fin.castSucc ⟨j,by omega⟩)).s^(1-(d:J)/2)*(Q k.castSucc).s^(((d:J)-2)/2)≤α^(k.1-j):=by
      have wv:=h9 (Fin.castSucc ⟨j,by omega⟩)
      have wu:=h9 k.castSucc;have g4:(Q k.castSucc).s/(Q (Fin.castSucc ⟨j,by omega⟩)).s=((2:J)^(k.1-j))⁻¹:=by
       rw[wu,wv];have wl:(2:J)^k.1=(2:J)^j*(2:J)^(k.1-j):=by rw[<- pow_add];congr 1;omega
       change ((Q 0).s/(2:J)^k.1)/((Q 0).s/(2:J)^j)=_;rw[wl];field_simp [(Q 0).p.ne']
      have gr:(Q (Fin.castSucc ⟨j,by omega⟩)).s^(1-(d:J)/2)*(Q k.castSucc).s^(((d:J)-2)/2)=((Q k.castSucc).s/(Q (Fin.castSucc ⟨j,by omega⟩)).s)^(((d:J)-2)/2):=by rw[P4 (Q k.castSucc).p.le (Q (Fin.castSucc ⟨j,by omega⟩)).p.le,show (1:J)-(d:J)/2=-(((d:J)-2)/2) by ring,Iq (Q (Fin.castSucc ⟨j,by omega⟩)).p.le,inv_mul_eq_div]
      rw[gr,g4,P3 (F3 (by norm_num:(0:J)≤2) _),
       <- Bu,<-C7 (by norm_num:(0:J)≤2)]
      have gn:α^(k.1-j)=((2:J)^(((k.1-j:ℕ):J)*(1/2)))⁻¹:=by
       dsimp only[α];rw[one_div,inv_pow,D8,<-Bu,<-C7 (by norm_num:(0:J)≤2),Fa]
      rw[gn];refine inv_anti₀ (D3 (by norm_num) _) ?_
      refine T4 (by norm_num:(1:J)≤2) ?_
      have g6:(1/2:J)≤((d:J)-2)/2:=by linarith
      exact B5 g6 (De _)
     calc
      |Z2 ((Q (Fin.castSucc ⟨j,by omega⟩)).ch (Yr (by omega) (b ⟨j,by omega⟩))).S u-Z2 (((Q (Fin.castSucc ⟨j,by omega⟩)).ch (b ⟨j,by omega⟩)).ch
       (Yr (by omega) (b ⟨j+1,r⟩))).S u| *
       (Q k.castSucc).s^(((d:J)-2)/2)
       ≤ (v*(Q (Fin.castSucc ⟨j,by omega⟩)).s^(1-(d:J)/2)*(g ⟨j,by omega⟩+g ⟨j+1,r⟩))*(Q k.castSucc).s^(((d:J)-2)/2):=Bi w0 (Bc (Q k.castSucc).p.le _)
      _ = v*((Q (Fin.castSucc ⟨j,by omega⟩)).s^(1-(d:J)/2)*(Q k.castSucc).s^(((d:J)-2)/2))*(g ⟨j,by omega⟩+g ⟨j+1,r⟩):=by ring
      _ ≤ v*α^(k.1-j)*(g ⟨j,by omega⟩+g ⟨j+1,r⟩):=Bi (B5 gt h6.le) (Hx (h7 _) (h7 _))
      _ = v*(α^(k.1-j)*g ⟨j,by omega⟩+α^(k.1-j)*g ⟨j+1,r⟩):=by ring
    have w6:∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-j)*g ⟨j,by omega⟩ else 0)≤q k:=by
     have wn:=k.isLt;have g1:∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-j)*g ⟨j,by omega⟩ else 0)=∑j∈Finset.univ.filter (fun j:Fin m=>j.1<k.1),α^(k.1-j.1)*g j:=by
      refine E2 (fun j hj=>⟨j,by have:=Finset.mem_range.mp hj;omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Bj _,Finset.mem_range.mp hj⟩
      · intro j1 _ j2 _ h
        exact Mx Fin.val h
      · intro j hj
        exact⟨j.1,Finset.mem_range.mpr (Finset.mem_filter.mp hj).2,Gv rfl⟩
      · intro j hj
        have gx:j<k.1:=Finset.mem_range.mp hj;rw[O1 (by omega)]
     rw[g1,Ib];refine C5 fun j _=>?_;split_ifs with h1 h2
     · exact le_rfl
     · omega
     · exact mul_nonneg (F3 g0 _) (h7 j)
     · exact le_rfl
    have w5:∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-j)*g ⟨j+1,r⟩ else 0)≤q k:=by
     have wn:=k.isLt;have hw:∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-j)*g ⟨j+1,r⟩ else 0)≤∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-(j+1))*g ⟨j+1,r⟩ else 0):=by
      refine C5 fun j hj=>?_
      have gx:j<k.1:=Finset.mem_range.mp hj;rw[O1 (by omega),O1 (by omega)]
      exact Bi (pow_le_pow_of_le_one g0 hz.le (by omega)) (h7 _)
     have gj:∑j∈Finset.range k.1,(if r:j+1 < m then α^(k.1-(j+1))*g ⟨j+1,r⟩ else 0)=∑i∈Finset.univ.filter (fun i:Fin m=>0 < i.1/\i.1≤k.1),α^(k.1-i.1)*g i:=by
      refine E2 (fun j hj=>⟨j+1,by have:=Finset.mem_range.mp hj;omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have gx:j<k.1:=Finset.mem_range.mp hj;exact Finset.mem_filter.mpr ⟨Bj _,by dsimp;omega,by dsimp;omega⟩
      · intro j1 _ j2 _ h
        have:=Mx Fin.val h;dsimp at this;omega
      · intro i hi
        obtain⟨hi0,hik⟩:=(Finset.mem_filter.mp hi).2;refine⟨i.1-1,Finset.mem_range.mpr (by omega),Gv (by dsimp;omega)⟩
      · intro j hj
        have gx:j<k.1:=Finset.mem_range.mp hj;rw[O1 (by omega)]
     refine hw.trans ?_
     rw[gj,Ib];refine C5 fun i _=>?_;split_ifs with h1 h2
     · exact le_rfl
     · omega
     · exact mul_nonneg (F3 g0 _) (h7 i)
     · exact le_rfl
    calc
     |c k-c ⟨0,hm⟩| * (Q k.castSucc).s^(((d:J)-2)/2)≤(∑j∈Finset.range k.1,if r:j+1 < m then |c ⟨j+1,r⟩-c ⟨j,by omega⟩| else 0)*(Q k.castSucc).s^(((d:J)-2)/2):=Bi hv (Bc (Q k.castSucc).p.le _)
     _ = ∑j∈Finset.range k.1,(if r:j+1 < m then |c ⟨j+1,r⟩-c ⟨j,by omega⟩| else 0)*(Q k.castSucc).s^(((d:J)-2)/2):=Ge _ _ _
     _ ≤ ∑j∈Finset.range k.1,v*(if r:j+1 < m then α^(k.1-j)*g ⟨j,by omega⟩+α^(k.1-j)*g ⟨j+1,r⟩ else 0):=C5 g9
     _ = v*((∑j∈Finset.range k.1,if r:j+1 < m then α^(k.1-j)*g ⟨j,by omega⟩ else 0)+(∑j∈Finset.range k.1,if r:j+1 < m then α^(k.1-j)*g ⟨j+1,r⟩ else 0)):=by
      rw[<- D1,<-Gg];congr 1;refine Br rfl fun j _=>?_;split_ifs <;> ring
     _ ≤ v*(q k+q k):=B5 (Cj w6 w5) h6.le
     _ ≤ 3*v*q k:=by
      have gf:=w k;nlinarith [h6]
   calc
    ‖c k-c ⟨0,hm⟩‖ₑ*volume (A k)^(1/e)≤‖c k-c ⟨0,hm⟩‖ₑ*ofReal ((Q k.castSucc).s^(((d:J)-2)/2)):=Ca g8 _
    _ = ofReal (|c k-c ⟨0,hm⟩| * (Q k.castSucc).s^(((d:J)-2)/2)):=by rw[<- B9,Bb,<-Bp (C6 _)]
    _ ≤ ofReal (3*v*q k):=B7 w4
  calc
   (∫⁻ x in A k,‖u x-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤ofReal (ho*g k)+ofReal (3*v*q k):=wj.trans (Cj h1 h2)
   _ ≤ ofReal (ho*q k)+ofReal (3*v*q k):=by
    refine Cj (B7 (B5 ?_ h5.le)) le_rfl
    have ww:g k=(if k.1≤k.1 then α^(k.1-k.1)*g k else 0):=by simp
    rw[ww];exact Gu (f:=fun j:Fin m=>if j.1≤k.1 then α^(k.1-j.1)*g j else 0)
     (fun j _=>by split_ifs <;> positivity) (Bj k)
   _ = ofReal (l*q k):=by
    rw[<- Cx (mul_nonneg h5.le (w k)) (mul_nonneg (by positivity) (w k))]
    congr 1;dsimp only[l];ring
 have hp:(∫⁻ x in Ω,‖u x-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤ofReal (l*(1/(1-α))*√ (∑j:Fin m,(g j)^2)):=by
  have gp:∫⁻ x in Ω,‖u x-c ⟨0,hm⟩‖ₑ^e≤∑k:Fin m,ofReal ((l*q k)^e):=by
   rw[hh];have w2:∫⁻ x in ⋃ k:Fin m,A k,‖u x-c ⟨0,hm⟩‖ₑ^e≤∑k:Fin m,∫⁻ x in A k,‖u x-c ⟨0,hm⟩‖ₑ^e:=by
    have h:=Ox (μ:=(volume:Measure (O d))) A (fun x=>‖u x-c ⟨0,hm⟩‖ₑ^e);rwa [Hy] at h
   refine w2.trans (C5 fun k _=>?_)
   have h1:=Bf (he k) t.le;rw[<- Bt,F7 t.ne',Ch,B0 (mul_nonneg (by dsimp only[l];positivity) (w k)) t.le] at h1
   exact h1
  have gg:(∑k:Fin m,(l*q k)^e)^(1/e)≤√ (∑k:Fin m,(l*q k)^2):=by
   let S2:J:=√ (∑k:Fin m,(l*q k)^2)
   by_cases gy:S2=0
   · have we:∀k:Fin m,l*q k=0:=fun k=>by
      have w7:∑j:Fin m,(l*q j)^2=0:=by
       have:=Cs (Cl (s:=(Ad:Finset (Fin m))) fun j _=>Bl (l*q j))
       dsimp only[S2] at gy;rw[gy] at this;linarith
      have wm:=Gu (f:=fun j:Fin m=>(l*q j)^2)
       (fun j _=>Bl _) (Bj k)
      have wk:(l*q k)^2=0:=le_antisymm (wm.trans w7.le) (Bl _);exact sq_eq_zero_iff.mp wk
     simp[we,Fs t.ne',Fs (N9 t.ne'),S2,gy]
   · have hs:0<S2:=Hn (Cd _) (Pj gy)
     have gv:∀k:Fin m,l*q k≤S2:=fun k=>by
      have wa:=Gu (f:=fun j:Fin m=>(l*q j)^2)
       (fun j _=>Bl _) (Bj k)
      exact Fm wa
     have w3:∀k:Fin m,(l*q k)^e≤(l*q k)^2*S2^(e-2):=fun k=>by
      have gf:0≤l*q k:=mul_nonneg (by dsimp only[l];positivity) (w k)
      have g3:(l*q k)^e=(l*q k)^2*(l*q k)^(e-2):=by
       rw[<- Cq,<-Real.rpow_add' gf (by linarith)]
       congr 1;ring
      rw[g3];exact B5 (Fo gf (gv k) (by linarith)) (Bl _)
     have gb:∑k:Fin m,(l*q k)^e≤S2^e:=by
      calc
       ∑k:Fin m,(l*q k)^e≤∑k:Fin m,(l*q k)^2*S2^(e-2):=C5 fun k _=>w3 k
       _ = (∑k:Fin m,(l*q k)^2)*S2^(e-2):=(Ge _ _ _).symm
       _ = S2^(2:J)*S2^(e-2):=by rw[Cq,Cs (Cl fun _ _=>Bl _)]
       _ = S2^e:=by rw[<- H4 hs];congr 1;ring
     calc
      (∑k:Fin m,(l*q k)^e)^(1/e)≤(S2^e)^(1/e):=Fo (Cl fun _ _=>Bc (mul_nonneg (by dsimp only[l];positivity) (w _)) _)
       gb (by positivity)
      _ = S2:=by rw[<- C7 hs.le,Go t.ne',F6]
  have go:√ (∑k:Fin m,(l*q k)^2)≤l*(1/(1-α))*√ (∑j:Fin m,(g j)^2):=by
   have wf:0≤l:=by dsimp only[l];positivity
   have hy:=Qb g0 hz g h7;have wt:∑k:Fin m,(l*q k)^2≤(l*(1/(1-α)))^2*∑j:Fin m,(g j)^2:=by
    have wc:∑k:Fin m,(l*q k)^2=l^2*∑k:Fin m,(q k)^2:=by rw[D1];refine Br rfl fun k _=>G0 _ _ _
    rw[wc,G0,Cy];exact B5 hy (Bl _)
   calc
    √ (∑k:Fin m,(l*q k)^2)≤√ ((l*(1/(1-α)))^2*∑j:Fin m,(g j)^2):=Du wt
    _ = l*(1/(1-α))*√ (∑j:Fin m,(g j)^2):=by rw[Ln (Bl _),G4 (mul_nonneg wf (div_nonneg Fl (sub_nonneg.mpr hz.le)))]
  calc
   (∫⁻ x in Ω,‖u x-c ⟨0,hm⟩‖ₑ^e)^(1/e)≤(∑k:Fin m,ofReal ((l*q k)^e))^(1/e):=Bf gp (by positivity)
   _ = ofReal ((∑k:Fin m,(l*q k)^e)^(1/e)):=by
    rw[<- Tn fun k _=>Bc (mul_nonneg (by dsimp only[l];positivity) (w k)) _,
     B0 (Cl fun k _=>Bc (mul_nonneg (by dsimp only[l];positivity) (w k)) _) (by positivity)]
   _ ≤ ofReal (l*(1/(1-α))*√ (∑j:Fin m,(g j)^2)):=B7 (gg.trans go)
 have ht:ofReal (√ (∑j:Fin m,(g j)^2))=(∫⁻ z in Ω,‖fderiv J u z‖ₑ^(2:J))^((1:J)/2):=by
  have ga:∑j:Fin m,(g j)^2=∫ z in Ω,‖fderiv J u z‖^2:=by
   have w8:∀j:Fin m,(g j)^2=∫ z in A j,‖fderiv J u z‖^2:=fun j=>Cs (Cw (hc j) fun _ _=>Bl _);simp_rw[w8];rw[hh,integral_iUnion hc gm (h0.mono_set (by rw[<- hh];exact Set.diff_subset)),Hy]
  have gh:Ag (fun z=>‖fderiv J u z‖^2) Ω volume:=h0.mono_set Set.diff_subset;have gu:0≤∫ z in Ω,‖fderiv J u z‖^2:=Cw ((Q 0).ms.diff (Q (Fin.last m)).ms) fun _ _=>Bl _;rw[ga,D8,<-B0 gu (by positivity),
   Bm gh (B4 fun _=>Bl _)]
  congr 1;refine Cn fun z=>?_
  rw[<- Cq,<-B0 (Bs _) (by positivity),
   B9]
 have gi:((d:J)-2)/(2*(d:J))=1/e:=by dsimp only[e];field_simp
 rw[gi];refine hp.trans ?_;rw[Bp (mul_nonneg (by dsimp only[l];positivity) (div_nonneg Fl (sub_nonneg.mpr hz.le))),
  ht]
 exact Fg (B7 (by dsimp only[g7];linarith)) _
inductive CubeOrAnnulus (d:ℕ)
 | ofCube (Q:DyadicCube d)
 | ofAnnulus (m:ℕ) (hm:1≤ m) (Q:Fin (m+1)->DyadicCube d)
  (b:Fin m->Fin d->Bool)
  (a:∀k:Fin m,Q k.succ=(Q k.castSucc).ch (b k))
def CubeOrAnnulus.S {d:ℕ}:CubeOrAnnulus d->Set (O d)
 | .ofCube Q=>Q.S
 | .ofAnnulus m _ Q _ _=>(Q 0).S \ (Q (Fin.last m)).S
@[simp] lemma CubeOrAnnulus.toSet_ofCube {d:ℕ} (Q:DyadicCube d):(CubeOrAnnulus.ofCube Q).S=Q.S:=rfl
@[simp] lemma CubeOrAnnulus.toSet_ofAnnulus {d:ℕ} (m:ℕ) (hm:1≤ m)
 (Q:Fin (m+1)->DyadicCube d) (b:Fin m->Fin d->Bool)
 (a:∀k:Fin m,Q k.succ=(Q k.castSucc).ch (b k)) :
 (CubeOrAnnulus.ofAnnulus m hm Q b a).S=(Q 0).S \ (Q (Fin.last m)).S:=rfl
lemma CubeOrAnnulus.ms {d:ℕ} (P:CubeOrAnnulus d):Aj P.S:=by
 cases P with
 | ofCube Q=>exact Q.ms
 | ofAnnulus m _ Q _ _=>exact (Q 0).ms.diff (Q (Fin.last m)).ms
def CubeOrAnnulus.anchor {d:ℕ} (hd:3≤d):CubeOrAnnulus d->DyadicCube d
 | .ofCube Q=>Q
 | .ofAnnulus _ hm Q b _=>(Q 0).ch (Yr (by omega) (b ⟨0,hm⟩))
lemma Zh {d:ℕ} (K:DyadicCube d):0<(volume K.S).toReal/\volume K.S<⊤:=by
 have a:0<K.s:=K.p;have hv:volume K.S=ofReal (K.s^d):=Zy K.c a.le;rw[hv,Be (by positivity)]
 exact⟨by positivity,ENNReal.ofReal_lt_top⟩
lemma Y2 {d:ℕ} (K:DyadicCube d) {f:O d->J}
 (hf:Ae f 2 volume) :
 Ag f K.S volume /\
 |Z2 K.S f|≤(volume K.S).toReal^(-(1/2:J))*(eLpNorm f 2 volume).toReal:=by
 obtain⟨a,b⟩:=Zh K;have q:Ae f 2 (o K.S):=hf.restrict K.S;haveI:IsFiniteMeasure (o K.S):=⟨by rw[C8];exact b⟩
 have p:Ae f 1 (o K.S):=q.mono_exponent (by norm_num)
 have e:Ag f K.S volume:=(memLp_one_iff_integrable).mp p;refine⟨e,?_⟩;have j:∫ x in K.S,|f x|≤(volume K.S).toReal^((1:J)/2)*(eLpNorm f 2 volume).toReal:=by
  have k:(∫⁻ x in K.S,‖f x‖ₑ).toReal=∫ x in K.S,|f x|:=by
   have l:(∫⁻ x in K.S,‖f x‖ₑ)=∫⁻ x in K.S,ofReal ‖f x‖:=Cn fun x=>(B9 (f x)).symm;rw[l,<-Bm e.norm (B4 fun _=>Bs _),Be (Cw K.ms fun _ _=>Bs _)];congr 1
  have s:Real.HolderConjugate (2:J) (2:J):=⟨by norm_num,by norm_num,by norm_num⟩
  have m:=Cp (o K.S) s
   (f:=fun _:O d=>(1:Z)) (g:=fun x:O d=>‖f x‖ₑ)
   aemeasurable_const q.aestronglyMeasurable.enorm
  have c:(∫⁻ x in K.S,‖f x‖ₑ)≤(volume K.S)^((1:J)/2)*eLpNorm f 2 volume:=by
   calc
    ∫⁻ x in K.S,‖f x‖ₑ=∫⁻ x in K.S,(1:Z)*‖f x‖ₑ:=by simp
    _ ≤ (∫⁻ _x in K.S,(1:Z)^(2:J))^((1:J)/2)*(∫⁻ x in K.S,‖f x‖ₑ^(2:J))^((1:J)/2):=m
    _ = (volume K.S)^((1:J)/2)*eLpNorm f 2 (o K.S):=by
     rw[Lj,Gn,Fi,B2 (by norm_num) (by norm_num)]
     simp only[Bg]
    _ ≤ (volume K.S)^((1:J)/2)*eLpNorm f 2 volume:=Ca (Df f Cc) _
  have n:(volume K.S)^((1:J)/2)*eLpNorm f 2 volume≠⊤:=Fu (Hs (by norm_num) b.ne) hf.eLpNorm_lt_top.ne
  have r:=Cv n c;rwa [k,Dq,<-Fz] at r
 dsimp only[Z2];rw[Fw,D9 (inv_nonneg.mpr a.le)]
 calc
  (volume K.S).toReal⁻¹*|∫ x in K.S,f x|≤(volume K.S).toReal⁻¹*∫ x in K.S,|f x|:=by
   refine B5 ?_ (inv_nonneg.mpr a.le)
   simpa [Bb] using Fy (f:=f) (μ:=o K.S)
  _ ≤ (volume K.S).toReal⁻¹*((volume K.S).toReal^((1:J)/2)*(eLpNorm f 2 volume).toReal):=B5 j (inv_nonneg.mpr a.le)
  _ = ((volume K.S).toReal⁻¹*(volume K.S).toReal^((1:J)/2))*(eLpNorm f 2 volume).toReal:=by ring
  _ = (volume K.S).toReal^(-(1/2:J))*(eLpNorm f 2 volume).toReal:=by
   congr 1
   rw[<- Real.rpow_neg_one,<-H4 a];congr 1;norm_num
lemma W3 {d:ℕ} (K:DyadicCube d) {f g:O d->J}
 (hf:Ae f 2 volume) (hg:Ae g 2 volume) :
 |Z2 K.S f-Z2 K.S g| ≤
  (volume K.S).toReal^(-(1/2:J))*(eLpNorm (fun x=>f x-g x) 2 volume).toReal:=by
 have c:=(Y2 K hf).1;have b:=(Y2 K hg).1;have a:Z2 K.S f-Z2 K.S g=Z2 K.S (fun x=>f x-g x):=by
  dsimp only[Z2];rw[<- Ou,<-integral_sub c b]
 rw[a];exact (Y2 K (hf.sub hg)).2
lemma Wh {d:ℕ} (K:DyadicCube d):∃L:Ab d →ₗ[J] J,Aa univ L/\∀(u:Ab d),A9 univ u->L u=Z2 K.S u.1:=by
 obtain⟨a,_⟩:=Zh K;let f:Zv (univ:Set (O d)) →ₗ[J] J :=
  { toFun:=fun u=>Z2 K.S u.1.1
    map_add':=fun u v=>by
     have e:Ae u.1.1 2 volume:=by simpa [B8] using u.2.1
     have k:Ae v.1.1 2 volume:=by simpa [B8] using v.2.1
     have l:=(Y2 K e).1;have j:=(Y2 K k).1;change Z2 K.S (fun x=>u.1.1 x+v.1.1 x)=Z2 K.S u.1.1+Z2 K.S v.1.1;dsimp only[Z2];rw[integral_add l j,Ov]
    map_smul':=fun c u=>by
     change Z2 K.S (fun x=>c*u.1.1 x)=c*Z2 K.S u.1.1;dsimp only[Z2]
     rw[integral_const_mul];ring }
 refine Yt univ f (C:=(volume K.S).toReal^(-(1/2:J)))
  (Bc a.le _) (fun u=>?_)
 have e:Ae u.1.1 2 volume:=by simpa [B8] using u.2.1
 have h1:=(Y2 K e).2;have g:(eLpNorm u.1.1 2 volume).toReal=lpNorm u.1.1 2 (volume.restrict univ):=by rw[B8,Z0 e.aestronglyMeasurable]
 have b:lpNorm u.1.1 2 (volume.restrict univ)≤ sobolevNorm univ u.1:=by
  unfold sobolevNorm;have hnn:0≤lpNorm u.1.1 2 (volume.restrict univ):=Zm _ _ _;exact Fm (O8 (Bl _))
 exact h1.trans (B5 (g ▸ b) (Bc a.le _))
theorem Xh {d:ℕ} (hd:3≤d):∃f:J,0<f/\∀P:CubeOrAnnulus d,∃L:Ab d →ₗ[J] J,Aa univ L/\∀u:Ab d,A9 univ u->(∫⁻ x in P.S,‖u.1 x-L u‖ₑ^(2*(d:J)/((d:J)-2)))^(((d:J)-2)/(2*(d:J)))≤ofReal f*(∫⁻ x in P.S,‖u.2 x‖ₑ^(2:J))^((1:J)/2):=by
 obtain⟨ga,hf,hn⟩:=Xn hd;obtain⟨hr,ho,g3⟩:=Wg hd;let f:J:=max ga hr
 have hg:0<f:=lt_of_lt_of_le hf (C9 _ _);have g1:(3:J)≤(d:J):=by exact_mod_cast hd
 have g2:0<(d:J)-2:=by linarith
 let a:J:=2*(d:J)/((d:J)-2)
 have l:0<a:=by dsimp only[a];positivity
 refine⟨f,hg,fun P=>?_⟩
 let K:DyadicCube d:=P.anchor hd
 obtain⟨L,hq,hp⟩:=Wh K;have h9:∀w:O d->J,Ak w->(∫⁻ x in P.S,‖w x-Z2 K.S w‖ₑ^a)^(((d:J)-2)/(2*(d:J)))≤ofReal f*(∫⁻ x in P.S,‖fderiv J w x‖ₑ^(2:J))^((1:J)/2):=by
  intro w hw;cases P with
  | ofCube Q =>
   exact (hn Q.c Q.p w hw).trans
    (Fg (B7 (C9 _ _)) _)
  | ofAnnulus m hm Q b hchain =>
   exact (g3 m hm Q b hchain w hw).trans
    (Fg (B7 (le_max_right _ _)) _)
 refine⟨L,hq,fun u hu=>?_⟩
 rw[hp u hu];have h3:Ae u.1 2 volume:=by simpa [B8] using hu.1
 have h2:Ae u.2 2 volume:=by simpa [B8] using hu.2.1
 have g7:∀n:ℕ,∃v:O d->J,Ak v/\Al v/\eLpNorm (fun x=>v x-u.1 x) 2 volume≤ofReal (1/((n:J)+1))/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J v x (A4 i 1))-u.2 x)
  2 volume≤ofReal (1/((n:J)+1)) :=
  fun n=>Y9 hu (1/((n:J)+1)) (by positivity)
 choose v hv_cd hv_supp hv1 hv2 using g7
 have y:Tendsto (fun n:ℕ=>eLpNorm (v n-u.1) 2 volume) atTop (𝓝 0):=by
  refine Oc tendsto_const_nhds
   (show Tendsto (fun n:ℕ=>ofReal (1/((n:J)+1))) atTop (𝓝 0) by
    rw[<- H0];exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
     (Bz (𝕜:=J)))
   (fun _=>Ly) (fun n=>hv1 n)
 have hs:TendstoInMeasure volume v atTop u.1:=P6 (by norm_num)
  (fun n=>(hv_cd n).continuous.aestronglyMeasurable) h3.aestronglyMeasurable y
 obtain⟨ns,g,hb⟩:=hs.exists_seq_tendsto_ae;have r:Tendsto (fun k:ℕ=>Z2 K.S (v (ns k))) atTop (𝓝 (Z2 K.S u.1)):=by
  obtain⟨z,_⟩:=Zh K;rw[Metric.tendsto_atTop];intro ε hε;have h1:Tendsto (fun k:ℕ=>(volume K.S).toReal^(-(1/2:J))*(1/((ns k:J)+1)))
   atTop (𝓝 0):=by
   have h0:Tendsto (fun k:ℕ=>(1:J)/((ns k:J)+1)) atTop (𝓝 0):=(Bz (𝕜:=J)).comp g.tendsto_atTop;simpa using tendsto_const_nhds.mul h0
  obtain⟨N,hN⟩:=(Metric.tendsto_atTop.mp h1) ε hε;refine⟨N,fun k hk=>?_⟩;rw[G5];have hh:Ae (v (ns k)) 2 volume:=(hv_cd (ns k)).continuous.memLp_of_hasCompactSupport (hv_supp (ns k));have g9:=W3 K hh h3;have g4:(eLpNorm (fun x=>v (ns k) x-u.1 x) 2 volume).toReal≤1/((ns k:J)+1):=by
   calc
    (eLpNorm (fun x=>v (ns k) x-u.1 x) 2 volume).toReal≤(ofReal (1/((ns k:J)+1))).toReal:=Cv Bo (hv1 (ns k))
    _ = 1/((ns k:J)+1):=Be (by positivity)
  have hz:=hN k hk;rw[G5,Lr,D9 (mul_nonneg (Bc z.le _) (by positivity))] at hz
  exact (g9.trans (B5 g4 (Bc z.le _))).trans_lt hz
 have s:∫⁻ x in P.S,‖u.1 x-Z2 K.S u.1‖ₑ^a≤liminf (fun k:ℕ=>∫⁻ x in P.S,‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop:=by
  have h5:∀ᵐ x ∂(volume.restrict P.S),Tendsto (fun k=>v (ns k) x) atTop (𝓝 (u.1 x)):=ae_restrict_of_ae hb;have he:∀ᵐ x ∂(volume.restrict P.S),‖u.1 x-Z2 K.S u.1‖ₑ^a=liminf (fun k:ℕ=>‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop:=by
   filter_upwards [h5] with x hx
   have ht:Tendsto (fun k:ℕ=>‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop
    (𝓝 (‖u.1 x-Z2 K.S u.1‖ₑ^a)) :=
    ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_enorm.tendsto _ |>.comp (hx.sub r)))
   exact ht.liminf_eq.symm
  calc
   ∫⁻ x in P.S,‖u.1 x-Z2 K.S u.1‖ₑ^a=∫⁻ x in P.S,liminf (fun k:ℕ=>‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop:=D6 he
   _ ≤ liminf (fun k:ℕ=>∫⁻ x in P.S,‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop:=Nb fun k=>(((hv_cd (ns k)).continuous.sub Az).measurable.enorm.pow_const a).aemeasurable
 have t:∀n (x:O d),‖fderiv J (v n) x‖≤‖A5 fun i:Fin d=>fderiv J (v n) x (A4 i 1)‖:=by
  intro n x;refine It _ (Bs _) fun w=>?_;have hw:w=∑i:Fin d,(w.ofLp i)•A4 i (1:J):=by ext j;simp[Bv,D5,Dw]
  conv_lhs=>rw[hw]
  simp only[Ts,Mw,Bw];have g8:=Ti Ad
   (fun i:Fin d=>|fderiv J (v n) x (A4 i 1)|) (fun i:Fin d=>|w.ofLp i|)
  calc
   ‖∑i:Fin d,w.ofLp i*fderiv J (v n) x (A4 i 1)‖≤∑i:Fin d,|fderiv J (v n) x (A4 i 1)| * |w.ofLp i|:=by
    rw[Bb];refine (Im _ _).trans (C5 fun i _=>?_);rw[Fw,Fa]
   _ ≤ √ (∑i:Fin d,|fderiv J (v n) x (A4 i 1)|^2)*√ (∑i:Fin d,|w.ofLp i|^2):=g8
   _ = ‖A5 fun i:Fin d=>fderiv J (v n) x (A4 i 1)‖*‖w‖:=by
    rw[Fx,Fx];simp[Bb]
 let e:Measure (O d):=volume.restrict P.S
 have h7:∀k:ℕ,(∫⁻ x in P.S,‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a)≤(ofReal f*(eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1))))^a:=by
  intro k;let h8:O d->O d:=fun x=>A5 fun i:Fin d=>fderiv J (v (ns k)) x (A4 i 1)
  have hc:Ah h8:=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp
   (continuous_pi fun i=>((ContinuousLinearMap.apply J J (A4 i (1:J))).continuous).comp ((hv_cd (ns k)).continuous_fderiv (by simp)))
  have hl:(∫⁻ x in P.S,‖fderiv J (v (ns k)) x‖ₑ^(2:J))^((1:J)/2)≤eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1)):=by
   calc
    (∫⁻ x in P.S,‖fderiv J (v (ns k)) x‖ₑ^(2:J))^((1:J)/2)≤(∫⁻ x in P.S,‖h8 x‖ₑ^(2:J))^((1:J)/2):=by
     refine Bf (G3 fun x=>Bf ?_ (by positivity))
      (by positivity)
     rw[<- B9,<-B9];exact B7 (t (ns k) x)
    _ = eLpNorm h8 2 e:=by
     rw[B2 (by norm_num) (by norm_num)]
     simp only[Bg];rfl
    _ = eLpNorm ((h8-u.2)+u.2) 2 e:=by congr 1;ext x;simp
    _ ≤ eLpNorm (h8-u.2) 2 e+eLpNorm u.2 2 e:=D4 (hc.aestronglyMeasurable.sub (h2.restrict P.S).aestronglyMeasurable)
     (h2.restrict P.S).aestronglyMeasurable (by norm_num)
    _ ≤ eLpNorm (h8-u.2) 2 volume+eLpNorm u.2 2 e:=Cj (Df _ Cc) le_rfl
    _ ≤ ofReal (1/((ns k:J)+1))+eLpNorm u.2 2 e:=Cj (hv2 (ns k)) le_rfl
    _ = eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1)):=Oj _ _
  have g6:=(h9 (v (ns k)) (hv_cd (ns k))).trans (Ca hl _);have g5:=Bf g6 l.le;have hj:(((d:J)-2)/(2*(d:J)))*a=1:=by dsimp only[a];field_simp
  rwa [<- Bt,hj,Ch] at g5
 have h6:Tendsto
  (fun k:ℕ=>(ofReal f*(eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1))))^a)
  atTop
  (𝓝 ((ofReal f*eLpNorm u.2 2 e)^a)):=by
  have h4:Tendsto (fun k:ℕ=>ofReal (1/((ns k:J)+1))) atTop (𝓝 0):=by
   rw[<- H0];exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Bz (𝕜:=J)).comp g.tendsto_atTop)
  have hv:Tendsto (fun k:ℕ=>eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1)))
   atTop (𝓝 (eLpNorm u.2 2 e)):=by
   simpa using tendsto_const_nhds.add h4
  have hy:Tendsto (fun k:ℕ=>ofReal f*(eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1))))
   atTop (𝓝 (ofReal f*eLpNorm u.2 2 e)) :=
   Mm hv (Hv Bo)
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hy
 have q:∫⁻ x in P.S,‖u.1 x-Z2 K.S u.1‖ₑ^a≤(ofReal f*eLpNorm u.2 2 e)^a:=by
  calc
   ∫⁻ x in P.S,‖u.1 x-Z2 K.S u.1‖ₑ^a≤liminf (fun k:ℕ=>∫⁻ x in P.S,‖v (ns k) x-Z2 K.S (v (ns k))‖ₑ^a) atTop:=s
   _ ≤ liminf (fun k:ℕ=>(ofReal f*(eLpNorm u.2 2 e+ofReal (1/((ns k:J)+1))))^a) atTop:=liminf_le_liminf (B4 h7)
   _ = (ofReal f*eLpNorm u.2 2 e)^a:=h6.liminf_eq
 have ha:eLpNorm u.2 2 e=(∫⁻ x in P.S,‖u.2 x‖ₑ^(2:J))^((1:J)/2):=by
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];rfl
 rw[ha] at q;have g0:=Bf q (show 0≤((d:J)-2)/(2*(d:J)) by positivity)
 have hi:a*(((d:J)-2)/(2*(d:J)))=1:=by dsimp only[a];field_simp
 rwa [<- Bt,hi,Ch] at g0
lemma Xr {d:ℕ} (hd:1≤d) {f:O d->J}
 (b:Af f volume) (w:∀x,0≤f x)
 {L₀ τ:J} (h8:0<L₀) (hτ:0<τ) :
 ∃D:ℕ,∀(a:O d),∫ x in Zo a (L₀/(2:J)^D),f x≤τ:=by
 let g:ℕ->O d->J:=fun n x=>f x-min (f x) (n:J)
 have k:∀n,Ac (g n) volume:=fun n=>b.aestronglyMeasurable.sub (b.aestronglyMeasurable.inf aestronglyMeasurable_const);have j:∀n,∀ᵐ x,‖g n x‖≤f x:=fun n=>B4 fun x=>by
  dsimp only[g];have h7:0≤f x-min (f x) (n:J):=sub_nonneg.mpr (Db _ _);have h5:0≤ min (f x) (n:J):=le_min (w x) (De n);rw[Bd h7];linarith
 have t:∀ᵐ x,Tendsto (fun n:ℕ=>g n x) atTop (𝓝 0):=B4 fun x=>by
  obtain⟨N,hN⟩:=exists_nat_ge (f x);refine Hd (i₀:=N) fun n hn=>?_;dsimp only[g];have h6:f x≤(n:J):=hN.trans (by exact_mod_cast hn)
  rw[Om h6,Mv]
 have p:Tendsto (fun n:ℕ=>∫ x,g n x) atTop (𝓝 0):=by simpa using Od f k b j t
 obtain⟨M,hM⟩:=(Metric.tendsto_atTop.mp p) (τ/2) (Gz hτ);have z:∫ x,g M x≤τ/2:=by
  have s:=hM M le_rfl;have v:0≤∫ x,g M x:=Gj fun x=>sub_nonneg.mpr (Db _ _);rw[G5,Lr,D9 v] at s;exact s.le
 have r:Tendsto (fun D:ℕ=>(M:J)*(L₀/(2:J)^D)^d) atTop (𝓝 0):=by
  have h1:Tendsto (fun D:ℕ=>((1/2:J)^D)) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2:Tendsto (fun D:ℕ=>L₀/(2:J)^D) atTop (𝓝 0):=by
   have h4:(fun D:ℕ=>L₀/(2:J)^D)=fun D=>L₀*(1/2:J)^D:=by ext D;rw[one_div,inv_pow,E0]
   rw[h4];simpa using tendsto_const_nhds.mul h1
  have h3:Tendsto (fun D:ℕ=>(L₀/(2:J)^D)^d) atTop (𝓝 0):=by
   have h:=h2.pow d;simpa [zero_pow (by omega:d≠0)] using h
  simpa using tendsto_const_nhds.mul h3
 obtain⟨D,hD⟩:=(Metric.tendsto_atTop.mp r) (τ/2) (Gz hτ);have h0:(M:J)*(L₀/(2:J)^D)^d≤τ/2:=by
  have s:=hD D le_rfl;have v:0≤(M:J)*(L₀/(2:J)^D)^d:=by positivity
  rw[G5,Lr,D9 v] at s;exact s.le
 refine⟨D,fun a=>?_⟩
 let K:Set (O d):=Zo a (L₀/(2:J)^D)
 have u:0<L₀/(2:J)^D:=by positivity
 have q:volume K=ofReal ((L₀/(2:J)^D)^d):=Zy a u.le;have m:Aj K:=Za a (L₀/(2:J)^D);have c:Af (g M) volume:=b.mono' (k M) (j M);have e:Ag (fun x=>min (f x) (M:J)) K volume:=(b.sub c).integrableOn.congr_fun (fun x _=>by simp only[Hz,g];ring) m
 have l:Ag (fun _:O d=>(M:J)) K volume:=Ft (hs:=by rw[q];exact ENNReal.ofReal_lt_top.ne)
 have y:∀x,f x=min (f x) (M:J)+g M x:=fun x=>by dsimp only[g];ring
 calc
  ∫ x in K,f x=∫ x in K,(min (f x) (M:J)+g M x):=by congr 1;ext x;exact y x
  _ = (∫ x in K,min (f x) (M:J))+(∫ x in K,g M x):=integral_add e c.integrableOn
  _ ≤ (∫ _x in K,(M:J))+(∫ x,g M x):=by
   refine Cj ?_ ?_
   · exact Hk e l m fun x _=>min_le_right _ _
   · exact setIntegral_le_integral c (B4 fun x=>sub_nonneg.mpr (Db _ _))
  _ = (M:J)*(L₀/(2:J)^D)^d+(∫ x,g M x):=by rw[Gw,Bw,Measure.real_def,q,Be (by positivity),Fa]
  _ ≤ τ/2+τ/2:=Cj h0 z
  _ = τ:=add_halves τ
def Yc {d:ℕ} (f:O d->J) (τ:J) (n:ℕ) (Q:DyadicCube d):Prop:=∀(Q':DyadicCube d),Q'.S⊆Q.S->Q'.s=Q.s/(2:J)^n->∫ x in Q'.S,f x≤τ
lemma Yc.zero_le {d:ℕ} {f:O d->J} {τ:J} {Q:DyadicCube d}
 (h:Yc f τ 0 Q):∫ x in Q.S,f x≤τ :=
 h Q E1 (by simp)
lemma Yc.ch {d:ℕ} {f:O d->J} {τ:J} {n:ℕ} {Q:DyadicCube d}
 (h:Yc f τ (n+1) Q) (b:Fin d->Bool) :
 Yc f τ n (Q.ch b):=by
 intro Q' c a;refine h Q' (c.trans (Q.cs b)) ?_;rw[a];change Q.s/2/(2:J)^n=Q.s/(2:J)^(n+1);rw[div_div,pow_succ']
lemma Xi {d:ℕ} {f:O d->J} (a:Af f volume)
 (Q:DyadicCube d) :
 ∫ x in Q.S,f x=∑b:Fin d->Bool,∫ x in (Q.ch b).S,f x:=by
 rw[<- Q.iUnion_child,integral_iUnion (fun b=>(Q.ch b).ms) (fun b₁ b₂ hne=>Q.dj hne) (by rw[Q.iUnion_child];exact a.integrableOn),
  Hy]
lemma Qd {d:ℕ} {f:O d->J} (a:Af f volume)
 {S T:Set (O d)} (hS:Aj S) (hT:Aj T) (b:T⊆S) :
 ∫ x in S \ T,f x ∂volume+∫ x in T,f x=∫ x in S,f x:=by
 rw[<- Pq disjoint_sdiff_self_left hT a.integrableOn a.integrableOn,Set.diff_union_of_subset b]
lemma Qr {d:ℕ} {f:O d->J} (hd:Af f volume)
 (hf:∀x,0≤f x) {τ:J} :
 ∀(r:ℕ) (k:ℕ) (hk:1≤k) (Q:Fin (k+1)->DyadicCube d)
  (b:Fin k->Fin d->Bool)
  (_hchain:∀j:Fin k,Q j.succ=(Q j.castSucc).ch (b j))
  (_hlight:∀j:Fin k,∀c:Fin d->Bool,c≠b j->∫ x in ((Q j.castSucc).ch c).S,f x≤τ)
  (_hprev:∫ x in (Q 0).S \ (Q ⟨k-1,by omega⟩).S,f x≤τ)
  (_hlast:τ<∫ x in (Q (Fin.last k)).S,f x)
  (_hdepth:Yc f τ r (Q (Fin.last k))),
  ∃(m:ℕ) (hm:1≤ m) (Q':Fin (m+1)->DyadicCube d) (b':Fin m->Fin d->Bool)
   (r':ℕ),
   (∀j:Fin m,Q' j.succ=(Q' j.castSucc).ch (b' j)) /\
   (∀j:Fin m,∀c:Fin d->Bool,c≠b' j->∫ x in ((Q' j.castSucc).ch c).S,f x≤τ) /\
   Q' 0=Q 0 /\
   r'≤r /\
   Yc f τ r' (Q' (Fin.last m)) /\
   τ<∫ x in (Q' (Fin.last m)).S,f x /\
   ((τ<∫ x in (Q' 0).S \ (Q' (Fin.last m)).S,f x/\∫ x in (Q' 0).S \ (Q' ⟨m-1,by omega⟩).S,f x≤τ)\/(∫ x in (Q' 0).S \ (Q' (Fin.last m)).S,f x≤τ/\(Finset.univ.filter fun c:Fin d->Bool=>τ<∫ x in ((Q' (Fin.last m)).ch c).S,f x).card≠1)):=by
 intro r;induction r with
 | zero =>
  intro k _ Q _ _ _ _ s a;exfalso;linarith [a.zero_le]
 | succ r ih =>
  intro k hk Q b q n h5 s a;by_cases t:τ<∫ x in (Q 0).S \ (Q (Fin.last k)).S,f x
  · exact⟨k,hk,Q,b,r+1,q,n,rfl,le_rfl,a,s,Hw ⟨t,h5⟩⟩
  · push_neg at t
    classical
    let H:=Finset.univ.filter fun c:Fin d->Bool=>τ<∫ x in ((Q (Fin.last k)).ch c).S,f x
    by_cases z:H.card=1
    · obtain⟨l,w⟩:=Finset.card_eq_one.mp z
      have p:τ<∫ x in ((Q (Fin.last k)).ch l).S,f x:=by
       have hm:l∈H:=by rw[w];exact Ml l
       exact (Finset.mem_filter.mp hm).2
      let Q1:Fin (k+2)->DyadicCube d:=Fin.snoc Q ((Q (Fin.last k)).ch l)
      let b1:Fin (k+1)->Fin d->Bool:=Fin.snoc b l
      have h0:Q1 0=Q 0:=by
       dsimp only[Q1];have:(0:Fin (k+2))=(0:Fin (k+1)).castSucc:=rfl;rw[this,Hh]
      have g:Q1 (Fin.last (k+1))=(Q (Fin.last k)).ch l:=by dsimp only[Q1];exact Ee _ _
      have e:Q1 ⟨k,by omega⟩=Q (Fin.last k):=by
       dsimp only[Q1];have:(⟨k,by omega⟩:Fin (k+2))=(Fin.last k).castSucc:=Gv rfl
       rw[this,Hh]
      have y:∀j:Fin (k+1),Q1 j.succ=(Q1 j.castSucc).ch (b1 j):=by
       intro j;refine Fin.lastCases ?_ ?_ j
       · rw[Fin.succ_last,g,show (Fin.last k).castSucc=⟨k,by omega⟩ from Gv rfl,e]
         dsimp only[b1];rw[Ee]
       · intro i
         dsimp only[Q1,b1];rw[Hh,Hh];have hs:i.castSucc.succ=i.succ.castSucc:=Gv rfl;rw[hs,Hh];exact q i
      have u:∀j:Fin (k+1),∀c:Fin d->Bool,c≠b1 j->∫ x in ((Q1 j.castSucc).ch c).S,f x≤τ:=by
       intro j;refine Fin.lastCases ?_ ?_ j
       · intro c hc
         dsimp only[b1] at hc;rw[Ee] at hc;rw[show (Fin.last k).castSucc=⟨k,by omega⟩ from Gv rfl,e]
         by_contra h9;push_neg at h9
         have h4:c∈H:=Finset.mem_filter.mpr ⟨Bj c,h9⟩;rw[w,Nd] at h4;exact hc h4
       · intro i c hc
         dsimp only[Q1,b1] at hc ⊢;rw[Hh] at hc;rw[Hh];exact n i c hc
      have h1:∫ x in (Q1 0).S \ (Q1 ⟨(k+1)-1,by omega⟩).S,f x≤τ:=by
       have hg:(⟨(k+1)-1,by omega⟩:Fin (k+2))=⟨k,by omega⟩:=Gv (by simp)
       rw[h0,hg,e];exact t
      have h2:τ<∫ x in (Q1 (Fin.last (k+1))).S,f x:=by rw[g];exact p
      have v:Yc f τ r (Q1 (Fin.last (k+1))):=by rw[g];exact a.ch l
      obtain⟨m,hm,Q',b',r',ha,h8,hb,he,h7,h6,h3⟩:=ih (k+1) (by omega) Q1 b1 y u h1 h2 v
      exact⟨m,hm,Q',b',r',ha,h8,hb.trans h0,he.trans (Nat.le_succ r),h7,h6,h3⟩
    · exact⟨k,hk,Q,b,r+1,q,n,rfl,le_rfl,a,s,Hv ⟨t,z⟩⟩
lemma Wa {d:ℕ} {α:Type*} (l:List α)
 (F:α->List (CubeOrAnnulus d)) (U:α->Set (O d))
 (hl:l.Pairwise fun a b=>An (U a) (U b))
 (e:∀a∈l,(F a).Pairwise fun P₁ P₂=>An P₁.S P₂.S)
 (c:∀a∈l,∀P∈F a,P.S⊆U a) :
 (l.flatMap F).Pairwise fun P₁ P₂=>An P₁.S P₂.S:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  rw[List.flatMap_cons,Op];rw[Pe] at hl;refine⟨e a List.mem_cons_self,ih hl.2 (fun x hx=>e x (Oq a hx)) (fun x hx=>c x (Oq a hx)),fun P₁ j P₂ g=>?_⟩;obtain⟨b,hb,f⟩:=List.mem_flatMap.mp g;exact (hl.1 b hb).mono (c a List.mem_cons_self P₁ j)
   (c b (Oq a hb) P₂ f)
lemma Xw {d:ℕ} {f:O d->J} (hd:Af f volume)
 (hz:∀x,0≤f x) {τ:J} (hτ:0<τ) :
 ∀(n:ℕ) (Q:DyadicCube d),Yc f τ n Q->τ<∫ x in Q.S,f x->∃L:List (CubeOrAnnulus d),L.Pairwise (fun P₁ P₂=>Disjoint P₁.S P₂.S)/\(⋃ P∈L,P.S)=Q.S/\(∀P∈L,∫ x in P.S,f x≤τ)/\(L.length:J)≤(2*(2:J)^d+1)*((∫ x in Q.S,f x)/τ)-(2:J)^d:=by
 intro n;induction n using Nat.strong_induction_on with
 | h n ih =>
  intro Q hl hk;have we:1≤n:=by
   by_contra h0
   have wo:n=0:=by omega
   subst wo;linarith [hl.zero_le]
  obtain⟨n',rfl⟩:∃n',n=n'+1:=⟨n-1,by omega⟩
  classical
  let b:J:=2*(2:J)^d+1
  let k:J:=(2:J)^d
  have q:∀(r:ℕ),r≤n'->∀(K:DyadicCube d),Yc f τ (r+1) K->τ<∫ x in K.S,f x->(Finset.univ.filter fun c:Fin d->Bool=>τ<∫ x in (K.ch c).S,f x).card≠1->∃L:List (CubeOrAnnulus d),L.Pairwise (fun P₁ P₂=>Disjoint P₁.S P₂.S)/\(⋃ P∈L,P.S)=K.S/\(∀P∈L,∫ x in P.S,f x≤τ)/\((L.length:J)≤b*((∫ x in K.S,f x)/τ)-k-1\/L.length=2^d):=by
   intro r hr K gt wh wg;let HK:=Finset.univ.filter fun c:Fin d->Bool=>τ<∫ x in (K.ch c).S,f x
   by_cases wp:HK.card=0
   ·
    let h5:List (Fin d->Bool):=(Ad:Finset (Fin d->Bool)).toList
    let L:List (CubeOrAnnulus d):=h5.map (fun c=>CubeOrAnnulus.ofCube (K.ch c))
    have he:h5.Nodup:=Oz _;refine⟨L,?_,?_,?_,Hv ?_⟩
    · exact (he.pairwise_of_forall_ne fun c₁ _ c₂ _ hi=>K.dj hi).map _
       (fun _ _ h=>h)
    · ext x
      simp only[L,List.mem_map,mem_iUnion,Mo,h5,Finset.mem_toList,Bj,Tu];constructor
      · rintro ⟨_,⟨c,rfl⟩,hb⟩;exact K.cs c hb
      · intro hx
        rw[<- K.iUnion_child] at hx;obtain⟨c,hb⟩:=Set.mem_iUnion.mp hx;exact⟨CubeOrAnnulus.ofCube (K.ch c),⟨c,rfl⟩,hb⟩
    · intro P hP
      obtain⟨c,_,rfl⟩:=List.mem_map.mp hP;by_contra hv;push_neg at hv;have g5:c∈HK:=Finset.mem_filter.mpr ⟨Bj c,hv⟩;have wt:0<HK.card:=Finset.card_pos.mpr ⟨c,g5⟩;omega
    · simp[L,h5,Ii]
   ·
    have w8:2≤HK.card:=by dsimp only[HK] at wp ⊢;omega
    have gs:∀c:Fin d->Bool,∃Lc:List (CubeOrAnnulus d),Lc.Pairwise (fun P₁ P₂=>Disjoint P₁.S P₂.S)/\(⋃ P∈Lc,P.S)=(K.ch c).S/\(∀P∈Lc,∫ x in P.S,f x≤τ)/\(if c∈HK then (Lc.length:J)≤b*((∫ x in (K.ch c).S,f x)/τ)-k
     else Lc.length=1):=by
     intro c;by_cases hc:c∈HK
     · have w0:τ<∫ x in (K.ch c).S,f x:=(Finset.mem_filter.mp hc).2
       obtain⟨Lc,h1,h2,h3,h4⟩:=ih r (Pw hr) (K.ch c) (gt.ch c) w0;exact⟨Lc,h1,h2,h3,by rw[if_pos hc];exact h4⟩
     · have gi:∫ x in (K.ch c).S,f x≤τ:=by
        by_contra hv;push_neg at hv
        exact hc (Finset.mem_filter.mpr ⟨Bj c,hv⟩)
       refine⟨[CubeOrAnnulus.ofCube (K.ch c)],by simp,by simp,by simpa using gi,by rw[if_neg hc];rfl⟩
    choose Fc hFc_disj hFc_cov hFc_mass hFc_len using gs
    let h5:List (Fin d->Bool):=(Ad:Finset (Fin d->Bool)).toList
    have he:h5.Nodup:=Oz _;let L:List (CubeOrAnnulus d):=h5.flatMap Fc
    refine⟨L,?_,?_,?_,Hw ?_⟩
    · refine Wa h5 Fc (fun c=>(K.ch c).S)
       (he.pairwise_of_forall_ne fun c₁ _ c₂ _ hi=>K.dj hi)
       (fun c _=>hFc_disj c)
       (fun c _ P hP=>by rw[<- hFc_cov c];exact Ff hP)
    · ext x
      simp only[L,List.mem_flatMap,mem_iUnion,Mo,h5,Finset.mem_toList,Bj,Tu];constructor
      · rintro ⟨P,⟨c,gm⟩,p⟩
        have w3:x∈(K.ch c).S:=by rw[<- hFc_cov c];exact Iw gm p
        exact K.cs c w3
      · intro hx
        rw[<- K.iUnion_child] at hx;obtain⟨c,hb⟩:=Set.mem_iUnion.mp hx;rw[<- hFc_cov c] at hb;obtain⟨P,gm,p⟩:=Set.mem_iUnion₂.mp hb;exact⟨P,⟨c,gm⟩,p⟩
    · intro P hP
      obtain⟨c,_,gm⟩:=List.mem_flatMap.mp hP;exact hFc_mass c P gm
    ·
     have gd:(L.length:J)=∑c:Fin d->Bool,((Fc c).length:J):=by
      have h1:L.length=(h5.map fun c=>(Fc c).length).sum:=List.length_flatMap;rw[h1,Nat.cast_list_sum,List.map_map];have wn:((Ad:Finset (Fin d->Bool)).toList.map (fun c=>((Fc c).length:J))).sum=∑c∈(Ad:Finset (Fin d->Bool)),((Fc c).length:J):=by rw[<- Multiset.sum_coe,<-Multiset.map_coe,Finset.coe_toList];rfl
      exact wn
     rw[gd];have ht:∑c:Fin d->Bool,((Fc c).length:J)=(∑c∈HK,((Fc c).length:J))+(∑c∈Ad \ HK,((Fc c).length:J)):=by rw[<- Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (Finset.subset_univ _)]
     have wd:∑c∈HK,((Fc c).length:J)≤b*((∑c∈HK,∫ x in (K.ch c).S,f x)/τ)-(HK.card:J)*k:=by
      calc
       ∑c∈HK,((Fc c).length:J)≤∑c∈HK,(b*((∫ x in (K.ch c).S,f x)/τ)-k):=C5 fun c hc=>by have:=hFc_len c;rwa [if_pos hc] at this
       _ = (∑c∈HK,b*((∫ x in (K.ch c).S,f x)/τ))-∑_c∈HK,k:=O9 _ _
       _ = b*((∑c∈HK,∫ x in (K.ch c).S,f x)/τ)-(HK.card:J)*k:=by rw[<- D1,<-Ie,Fk,H1]
     have gp:∑c∈Ad \ HK,((Fc c).length:J)=(2:J)^d-(HK.card:J):=by
      have h1:∀c∈Ad \ HK,((Fc c).length:J)=1:=fun c hc=>by
       have w5:c∉HK:=(Finset.mem_sdiff.mp hc).2;have:=hFc_len c;rw[if_neg w5] at this;exact_mod_cast this
      rw[Br rfl h1,Fk,H1,F9,Finset.card_sdiff,Finset.inter_univ,L6 (Finset.card_le_card (Finset.subset_univ _))];simp[Ii]
     have g8:∑c∈HK,∫ x in (K.ch c).S,f x≤∫ x in K.S,f x:=by
      rw[Xi hd K];exact Finset.sum_le_univ_sum_of_nonneg fun c=>Cw (K.ch c).ms fun x _=>hz x
     have g3:0≤b:=by dsimp only[b];positivity
     have wb:(2:J)≤(HK.card:J):=by exact_mod_cast w8
     have wq:k=(2:J)^d:=rfl;have wi:(1:J)≤k:=by dsimp only[k];exact_mod_cast Pc
     rw[ht,gp];have w6:b*((∑c∈HK,∫ x in (K.ch c).S,f x)/τ)≤b*((∫ x in K.S,f x)/τ):=B5 (Mi g8 hτ.le) g3;nlinarith
  let HQ:=Finset.univ.filter fun c:Fin d->Bool=>τ<∫ x in (Q.ch c).S,f x
  by_cases w9:HQ.card=1
  ·
   obtain⟨hf,gh⟩:=Finset.card_eq_one.mp w9;have hn:τ<∫ x in (Q.ch hf).S,f x:=by
    have hm:hf∈HQ:=by rw[gh];exact Ml hf
    exact (Finset.mem_filter.mp hm).2
   let h6:Fin 2->DyadicCube d:=![Q,Q.ch hf]
   let g4:Fin 1->Fin d->Bool:=![hf]
   have ga:∀j:Fin 1,h6 j.succ=(h6 j.castSucc).ch (g4 j):=fun j=>by fin_cases j;rfl
   have hj:∀j:Fin 1,∀c:Fin d->Bool,c≠g4 j->∫ x in ((h6 j.castSucc).ch c).S,f x≤τ:=fun j c hc=>by
    fin_cases j
    change c≠hf at hc;change ∫ x in (Q.ch c).S,f x≤τ;by_contra hv;push_neg at hv;have g5:c∈HQ:=Finset.mem_filter.mpr ⟨Bj c,hv⟩;rw[gh,Nd] at g5;exact hc g5
   have hu:∫ x in (h6 0).S \ (h6 ⟨1-1,by omega⟩).S,f x≤τ:=by simp[h6,hτ.le]
   obtain⟨m,hm,Qc,bc,r',g6,w7,wa,hr',g0,hy,gr⟩:=Qr hd hz n' 1 le_rfl h6 g4 ga hj hu hn (hl.ch hf);have h7:Qc 0=Q:=wa;have l:∀ {i j:Fin (m+1)},i≤j->(Qc j).S⊆(Qc i).S:=by
    intro i j hij;have gy:∀t:ℕ,∀(a:Fin (m+1)),(ha:a.1+t < m+1)->(Qc ⟨a.1+t,ha⟩).S⊆(Qc a).S:=by
     intro t;induction t with
     | zero=>intro a _;exact E1
     | succ t iht =>
      intro a ha;have h1:(Qc (Fin.succ ⟨a.1+t,by omega⟩)).S⊆(Qc (Fin.castSucc ⟨a.1+t,by omega⟩)).S:=by rw[g6 ⟨a.1+t,by omega⟩];exact (Qc _).cs _
      exact h1.trans (iht a (by omega))
    have gz:i.1+(j.1-i.1)=j.1:=by omega
    have h:=gy (j.1-i.1) i (by omega)
    have gg:(⟨i.1+(j.1-i.1),by omega⟩:Fin (m+1))=j:=Gv gz
    rwa [gg] at h
   rcases gr with ⟨gl,g7⟩ | ⟨gk,hne1⟩
   ·
    obtain⟨Lm,v,g,u,hw⟩:=ih r' (by omega) (Qc (Fin.last m)) g0 hy
    let hq:Fin d->Bool:=bc ⟨m-1,by omega⟩
    have g9:Qc (Fin.last m)=(Qc ⟨m-1,by omega⟩).ch hq:=by
     have hs:(⟨m-1,by omega⟩:Fin m).succ=Fin.last m:=Gv (by dsimp;omega)
     have hc:(⟨m-1,by omega⟩:Fin m).castSucc=⟨m-1,by omega⟩:=Gv rfl
     rw[<- hs,g6 ⟨m-1,by omega⟩,hc]
    let h8:List (Fin d->Bool):=(Ar hq).toList
    let Llayer:List (CubeOrAnnulus d):=h8.map fun c=>CubeOrAnnulus.ofCube ((Qc ⟨m-1,by omega⟩).ch c)
    have y:Llayer.Pairwise (fun P₁ P₂=>Disjoint P₁.S P₂.S):=((Oz _).pairwise_of_forall_ne fun c₁ _ c₂ _ hi=>(Qc ⟨m-1,by omega⟩).dj hi).map _ (fun _ _ h=>h)
    have e:(⋃ P∈Llayer,P.S)=(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by
     rw[g9];ext x;simp only[Llayer,List.mem_map,mem_iUnion,Mo,h8,Finset.mem_toList,Finset.mem_erase,Bj,and_true];constructor
     · rintro ⟨_,⟨c,hi,rfl⟩,hb⟩
       exact⟨(Qc ⟨m-1,by omega⟩).cs c hb,Set.disjoint_left.mp ((Qc ⟨m-1,by omega⟩).dj hi) hb⟩
     · rintro ⟨hx,wk⟩
       rw[<- (Qc ⟨m-1,by omega⟩).iUnion_child] at hx
       obtain⟨c,hb⟩:=Set.mem_iUnion.mp hx;exact⟨_,⟨c,fun h=>wk (h ▸ hb),rfl⟩,hb⟩
    have w:∀P∈Llayer,∫ x in P.S,f x≤τ:=by
     intro P hP;obtain⟨c,hc,rfl⟩:=List.mem_map.mp hP;have hi:c≠hq:=(Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1;have w1:(⟨m-1,by omega⟩:Fin m).castSucc=⟨m-1,by omega⟩:=Gv rfl
     simpa only[CubeOrAnnulus.toSet_ofCube,w1] using w7 ⟨m-1,by omega⟩ c hi
    have hp:Llayer.length=2^d-1:=by simp[Llayer,h8,Mu (Bj _),Ii]
    have hh:∫ x in (Qc 0).S \ (Qc (Fin.last m)).S,f x ∂volume+∫ x in (Qc (Fin.last m)).S,f x=∫ x in Q.S,f x:=by
     rw[<- h7];exact Qd hd (Qc 0).ms (Qc (Fin.last m)).ms
      (l (Lu _))
    have z:∀k_extra:ℕ,k_extra≤1->((k_extra+Llayer.length+Lm.length:ℕ):J)≤b*((∫ x in Q.S,f x)/τ)-k:=by
     intro k_extra hk_le;have wc:1≤2^d:=Pc;have wf:(k_extra+Llayer.length:J)≤(2:J)^d:=by
      rw[hp];have gf:k_extra+(2^d-1)≤2^d:=by omega
      exact_mod_cast gf
     have gv:1<(∫ x in (Qc 0).S \ (Qc (Fin.last m)).S,f x)/τ:=(M9 hτ).mpr gl;have w2:(∫ x in Q.S,f x)/τ=(∫ x in (Qc 0).S \ (Qc (Fin.last m)).S,f x)/τ+(∫ x in (Qc (Fin.last m)).S,f x)/τ:=by rw[<- hh,add_div]
     have wr:(2:J)^d<b:=by dsimp only[b];linarith [show (0:J)<(2:J)^d by positivity]
     push_cast
     dsimp only[b,k] at *;nlinarith
    by_cases hm1:m=1
    ·
     let L:List (CubeOrAnnulus d):=Llayer ++ Lm
     have go:(⟨m-1,by omega⟩:Fin (m+1))=0:=Gv (by dsimp;omega)
     refine⟨L,?_,?_,?_,?_⟩
     · rw[Op]
       refine⟨y,v,fun P₁ g2 P₂ g1=>?_⟩
       have h1:P₁.S⊆(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by rw[<- e];exact Ff g2
       have h2:P₂.S⊆(Qc (Fin.last m)).S:=by rw[<- g];exact Ff g1
       exact disjoint_sdiff_self_left.mono h1 h2
     · rw[<- h7,<-go]
       ext x
       simp only[L,List.mem_append,mem_iUnion,Mo];constructor
       · rintro ⟨P,hP | hP,p⟩
         · have wm:x∈(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by
            rw[<- e];exact Iw hP p
           exact wm.1
         · have wl:x∈(Qc (Fin.last m)).S:=by
            rw[<- g];exact Iw hP p
           exact l (by simp[Fin.le_def]) wl
       · intro hx
         by_cases h9:x∈(Qc (Fin.last m)).S
         · rw[<- g] at h9
           obtain⟨P,hP,p⟩:=Set.mem_iUnion₂.mp h9;exact⟨P,Hv hP,p⟩
         · have gb:x∈(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=⟨hx,h9⟩
           rw[<- e] at gb;obtain⟨P,hP,p⟩:=Set.mem_iUnion₂.mp gb;exact⟨P,Hw hP,p⟩
     · intro P hP
       rcases List.mem_append.mp hP with hP | hP
       · exact w P hP
       · exact u P hP
     · have ge:L.length=0+Llayer.length+Lm.length:=by simp[L]
       rw[ge];exact z 0 (by omega)
    ·
     have hm2:2≤ m:=by omega
     let hg:Fin ((m-1)+1)->DyadicCube d:=fun j=>Qc ⟨j.1,by omega⟩
     let gn:Fin (m-1)->Fin d->Bool:=fun j=>bc ⟨j.1,by omega⟩
     have gj:∀j:Fin (m-1),hg j.succ=(hg j.castSucc).ch (gn j):=fun j=>by
      dsimp only[hg,gn];have h1:(⟨j.succ.1,by omega⟩:Fin (m+1))=(⟨j.1,by omega⟩:Fin m).succ:=Gv rfl
      have h2:(⟨j.castSucc.1,by omega⟩:Fin (m+1))=(⟨j.1,by omega⟩:Fin m).castSucc:=Gv rfl
      rw[h1,h2,g6 ⟨j.1,by omega⟩]
     let Ppre:CubeOrAnnulus d:=CubeOrAnnulus.ofAnnulus (m-1) (by omega) hg gn gj
     have s:Ppre.S=(Qc 0).S \ (Qc ⟨m-1,by omega⟩).S:=by
      change (hg 0).S \ (hg (Fin.last (m-1))).S=_;dsimp only[hg];congr 2
     let L:List (CubeOrAnnulus d):=Ppre :: (Llayer ++ Lm)
     refine⟨L,?_,?_,?_,?_⟩
     · rw[Pe,Op]
       refine⟨fun P hP=>?_,y,v,fun P₁ g2 P₂ g1=>?_⟩
       · rw[s]
         have ho:P.S⊆(Qc ⟨m-1,by omega⟩).S:=by
          rcases List.mem_append.mp hP with hP | hP
          · have h1:P.S⊆(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by
             rw[<- e];exact Ff hP
            exact h1.trans Set.diff_subset
          · have h2:P.S⊆(Qc (Fin.last m)).S:=by
             rw[<- g];exact Ff hP
            exact h2.trans (l (by simp[Fin.le_def]))
         exact disjoint_sdiff_self_left.mono_right ho
       · have h1:P₁.S⊆(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by
          rw[<- e];exact Ff g2
         have h2:P₂.S⊆(Qc (Fin.last m)).S:=by rw[<- g];exact Ff g1
         exact disjoint_sdiff_self_left.mono h1 h2
     · rw[<- h7]
       ext x
       simp only[L,List.mem_cons,List.mem_append,mem_iUnion,Mo];constructor
       · rintro ⟨P,rfl | hP | hP,p⟩
         · rw[s] at p;exact p.1
         · have h1:x∈(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=by
            rw[<- e];exact Iw hP p
           exact l (Lu _) h1.1
         · have h2:x∈(Qc (Fin.last m)).S:=by
            rw[<- g];exact Iw hP p
           exact l (Lu _) h2
       · intro hx0
         by_cases gu:x∈(Qc ⟨m-1,by omega⟩).S
         · by_cases h9:x∈(Qc (Fin.last m)).S
           · rw[<- g] at h9
             obtain⟨P,hP,p⟩:=Set.mem_iUnion₂.mp h9;exact⟨P,Hv (Hv hP),p⟩
           · have gb:x∈(Qc ⟨m-1,by omega⟩).S \ (Qc (Fin.last m)).S:=⟨gu,h9⟩
             rw[<- e] at gb;obtain⟨P,hP,p⟩:=Set.mem_iUnion₂.mp gb;exact⟨P,Hv (Hw hP),p⟩
         · exact⟨Ppre,Hw rfl,by rw[s];exact⟨hx0,gu⟩⟩
     · intro P hP
       rcases List.mem_cons.mp hP with rfl | hP
       · rw[s];exact g7
       · rcases List.mem_append.mp hP with hP | hP
         · exact w P hP
         · exact u P hP
     · have ge:L.length=1+Llayer.length+Lm.length:=by simp[L];omega
       rw[ge];exact z 1 le_rfl
   ·
    have w4:1≤r':=by
     rcases r' with _ | r'
     · exfalso;linarith [g0.zero_le,hy]
     · omega
    obtain⟨gx,rfl⟩:∃gx,r'=gx+1:=⟨r'-1,by omega⟩
    obtain⟨Lm,v,g,u,hw⟩:=q gx (by omega) (Qc (Fin.last m)) g0 hy hne1
    let gw:CubeOrAnnulus d:=CubeOrAnnulus.ofAnnulus m hm Qc bc g6
    let L:List (CubeOrAnnulus d):=gw :: Lm
    refine⟨L,?_,?_,?_,?_⟩
    · rw[Pe]
      refine⟨fun P hP=>?_,v⟩
      have ho:P.S⊆(Qc (Fin.last m)).S:=by rw[<- g];exact Ff hP
      exact disjoint_sdiff_self_left.mono_right ho
    · rw[<- h7]
      ext x
      simp only[L,List.mem_cons,mem_iUnion,Mo];constructor
      · rintro ⟨P,rfl | hP,p⟩
        · exact p.1
        · have h9:x∈(Qc (Fin.last m)).S:=by rw[<- g];exact Iw hP p
          exact l (Lu _) h9
      · intro hx0
        by_cases h9:x∈(Qc (Fin.last m)).S
        · rw[<- g] at h9
          obtain⟨P,hP,p⟩:=Set.mem_iUnion₂.mp h9;exact⟨P,Hv hP,p⟩
        · exact⟨gw,Hw rfl,⟨hx0,h9⟩⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP
      · exact gk
      · exact u P hP
    · have gq:(L.length:J)=(Lm.length:J)+1:=by simp[L]
      rw[gq];rcases hw with hle | gg
      · have gc:∫ x in (Qc (Fin.last m)).S,f x≤∫ x in Q.S,f x:=by
         rw[<- h7];exact Gs hd.integrableOn (B4 hz)
          (B4 (l (Lu _)))
        have g3:0≤b:=by dsimp only[b];positivity
        have w6:b*((∫ x in (Qc (Fin.last m)).S,f x)/τ)≤b*((∫ x in Q.S,f x)/τ):=B5 (Mi gc hτ.le) g3;linarith
      · rw[gg]
        have gv:1<(∫ x in Q.S,f x)/τ:=(M9 hτ).mpr hk;have wj:0<b:=by dsimp only[b];positivity
        dsimp only[b,k] at *;push_cast;nlinarith
  ·
   obtain⟨L,h1,h2,h3,h4⟩:=q n' le_rfl Q hl hk w9;refine⟨L,h1,h2,h3,?_⟩;rcases h4 with hle | gg
   · linarith
   · rw[gg]
     have gv:1<(∫ x in Q.S,f x)/τ:=(M9 hτ).mpr hk;have ws:(0:J)<(2:J)^d:=by positivity
     dsimp only[b,k] at *;push_cast;nlinarith
theorem Wr {d:ℕ} (hd:1≤d) {f:O d->J}
 (e:Af f volume) (b:∀x,0≤f x)
 (Q₀:DyadicCube d) {τ:J} (hτ:0<τ) :
 ∃L:List (CubeOrAnnulus d),L.Pairwise (fun P₁ P₂=>An P₁.S P₂.S)/\(⋃ P∈L,P.S)=Q₀.S/\(∀P∈L,∫ x in P.S,f x≤τ)/\(L.length:J)≤(2*(2:J)^d+1)*((∫ x in Q₀.S,f x)/τ)+1:=by
 by_cases a:τ<∫ x in Q₀.S,f x
 · obtain⟨D,hD⟩:=Xr hd e b Q₀.p hτ
   have g:Yc f τ D Q₀:=fun Q' _ j=>by
    change ∫ x in Zo Q'.c Q'.s,f x≤τ;rw[j];exact hD Q'.c
   obtain⟨L,h1,h2,h3,h4⟩:=Xw e b hτ D Q₀ g a;refine⟨L,h1,h2,h3,?_⟩;have l:(0:J)≤(2:J)^d:=by positivity
   linarith
 · push_neg at a
   refine⟨[CubeOrAnnulus.ofCube Q₀],by simp,by simp,by simpa using a,?_⟩
   have hnn:0≤(∫ x in Q₀.S,f x)/τ:=div_nonneg (Cw Q₀.ms fun x _=>b x) hτ.le;have k:0≤2*(2:J)^d+1:=by positivity
   simp only[List.length_singleton,L7];nlinarith
lemma Wb {d:ℕ} (hd:3≤d):∃p:J,0<p/\∀(Q₀:DyadicCube d) (W:O d->J) (k:ℕ),1≤k->(∀x,x∉Q₀.S->W x=0)->(∀ᵐ x,0≤W x)->Ae W (ofReal ((d:J)/2)) volume->((k:J)^(1/(d:J)))*A8 univ W k≤p*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2):=by
 obtain⟨t,hv,go⟩:=Xh hd;obtain⟨h4,w0,h0⟩:=Y5 hd (Ω:=univ) (Hw rfl);have wj:(3:J)≤(d:J):=by exact_mod_cast hd
 have wn:(0:J)<(d:J):=by linarith
 have wk:0<(d:J)-2:=by linarith
 let l:J:=2*(2:J)^d+1
 have w:0<l:=by dsimp only[l];positivity
 let p:J:=max ((2:J)^(1/(d:J))*h4) (t*(2*l)^(1/(d:J)))
 have hl:0<p:=lt_of_lt_of_le (by positivity) (C9 _ _)
 refine⟨p,hl,fun Q₀ W k hk hg gg gh=>?_⟩
 have h3:Ae W (ofReal ((d:J)/2)) (volume.restrict univ):=by rwa [B8]
 have h2:∀ᵐ x ∂(volume.restrict univ),0≤W x:=by rwa [B8]
 let M:J:=lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ)
 have s:0≤M:=Zm _ _ _;by_cases wf:k<3
 · have wr:A8 univ W k≤h4*M^((1:J)/2):=by
    refine Y3 (by omega) (by positivity) fun u hu=>?_
    exact (h0 W ((d:J)/2) le_rfl h2 h3 u hu).2
   have gs:(k:J)≤2:=by exact_mod_cast (by omega:k≤2)
   have gc:(k:J)^(1/(d:J))≤(2:J)^(1/(d:J)):=Fo (De k) gs (by positivity)
   calc
    (k:J)^(1/(d:J))*A8 univ W k≤(2:J)^(1/(d:J))*(h4*M^((1:J)/2)):=G7 gc wr (Zp _ _ _) (by positivity)
    _ = ((2:J)^(1/(d:J))*h4)*M^((1:J)/2):=by ring
    _ ≤ p*M^((1:J)/2):=Bi (C9 _ _) (Bc s _)
 · push_neg at wf
   by_cases wm:M=0
   · have wl:A8 univ W k≤0:=by
      refine Y3 (by omega) le_rfl fun u hu=>?_
      have h:=(h0 W ((d:J)/2) le_rfl h2 h3 u hu).2;change lpNorm (multiply W u) 2 (volume.restrict univ)≤h4*M^((1:J)/2)*sobolevNorm univ u at h;rw[wm,Fs (by norm_num),Dl,I8] at h
      simpa using h
     have wh:0≤A8 univ W k:=Zp _ _ _;have wi:A8 univ W k=0:=le_antisymm wl wh;rw[wi,Dl];positivity
   · have gw:0<M:=Hn s (Pj wm)
     let b:O d->J:=fun x=>max (W x) 0
     let f:O d->J:=fun x=>(b x)^((d:J)/2)
     have h9:∀x,0≤f x:=fun x=>Bc (le_max_right _ _) _;have h7:b =ᵐ[volume] W:=by
      filter_upwards [gg] with x hx
      exact Gq hx
     have m:Ae b (ofReal ((d:J)/2)) volume:=gh.ae_eq h7.symm;have ha:Af f volume:=by
      have h1:=m.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne' Bo
      rw[Be (by positivity)] at h1
      refine h1.congr (B4 fun x=>?_)
      dsimp only[f];rw[Bd (le_max_right _ _)]
     have hq:∫ x in Q₀.S,f x=M^((d:J)/2):=by
      have g6:∀x,x∉Q₀.S->f x=0:=fun x hx=>by dsimp only[f,b];rw[hg x hx,max_self,Fs (by positivity)]
      have gb:∫ x in Q₀.S,f x=∫ x,f x:=by
       rw[<- Cf Q₀.ms];congr 1;ext x;by_cases hx:x∈Q₀.S
       · rw[Ba hx]
       · rw[B6 hx,g6 x hx]
      rw[gb];have gx:M=(eLpNorm b (ofReal ((d:J)/2)) volume).toReal:=by
       dsimp only[M];rw[B8,Z0 gh.aestronglyMeasurable,Lh h7.symm]
      have hw:ofReal (M^((d:J)/2))=∫⁻ x,‖b x‖ₑ^((d:J)/2):=by
       rw[gx,Fz,Dy (Hs (by positivity) m.eLpNorm_lt_top.ne),
        B2 (ENNReal.ofReal_pos.mpr (by positivity)).ne' Bo,
        Be (by positivity),<-Bt,F7 (by positivity),
        Ch]
      have g3:∫⁻ x,‖b x‖ₑ^((d:J)/2)=ofReal (∫ x,f x):=by
       rw[Bm ha (B4 h9)];refine Cn fun x=>?_;dsimp only[f];rw[<- B9,Bd (le_max_right _ _),B0 (le_max_right _ _) (by positivity)]
      rw[g3] at hw;exact (ENNReal.ofReal_eq_ofReal_iff (Gj h9) (Bc s _)).mp hw.symm
     let τ:J:=M^((d:J)/2)*(2*l)/(k:J)
     have n:0<τ:=by dsimp only[τ];positivity
     obtain⟨L,gl,gz,gk,hy⟩:=Wr (by omega:1≤d) ha h9 Q₀ n
     have w4:L.length<k:=by
      have gn:(∫ x in Q₀.S,f x)/τ=(k:J)/(2*l):=by
       rw[hq];dsimp only[τ];field_simp [gw.ne',w.ne',(show (k:J)≠0 by positivity)]
      rw[gn] at hy;have g2:(L.length:J)<(k:J):=by
       have ws:(3:J)≤(k:J):=by exact_mod_cast wf
       have h1:l*((k:J)/(2*l))=(k:J)/2:=by field_simp [w.ne']
       change (L.length:J)≤l*((k:J)/(2*l))+1 at hy;linarith
      exact_mod_cast g2
     let r:ℕ:=L.length
     let P:Fin r->CubeOrAnnulus d:=fun i=>L.get i
     have hj:Ao fun i j:Fin r=>Disjoint (P i).S (P j).S:=by
      intro i j hne;have wd:=List.pairwise_iff_get.mp gl;rcases H9 hne with hlt | hlt
      · exact wd i j hlt
      · exact (wd j i hlt).symm
     have hb:(⋃ i:Fin r,(P i).S)=Q₀.S:=by
      rw[<- gz];ext x;simp only[mem_iUnion,P];constructor
      · rintro ⟨i,hi⟩;exact⟨L.get i,List.get_mem L i,hi⟩
      · rintro ⟨Q,hQ,hz⟩
        obtain⟨i,rfl⟩:=List.mem_iff_get.mp hQ;exact⟨i,hz⟩
     have gj:∀i:Fin r,∫ x in (P i).S,f x≤τ:=fun i=>gk (L.get i) (List.get_mem L i);choose Lf gy hLf_sp using fun i:Fin r=>go (P i);let v:Fin r->O d->J:=fun i=>(P i).S.indicator (fun y=>√ (b y))
     have h5:∀i:Fin r,Ae (v i) 2 (volume.restrict univ):=by
      intro i;rw[B8];have wc:Aj (P i).S:=(P i).ms;have gi:(P i).S⊆Q₀.S:=by rw[<- hb];exact Set.subset_iUnion (fun j:Fin r=>(P j).S) i
      have hh:volume (P i).S<⊤:=(Gd gi).trans_lt (Zh Q₀).2;have h6:Ae b (ofReal ((d:J)/2)) (volume.restrict (P i).S):=m.restrict (P i).S;haveI:IsFiniteMeasure (volume.restrict (P i).S):=⟨by rw[C8];exact hh⟩
      have gf:Ae b 1 (volume.restrict (P i).S):=h6.mono_exponent (ENNReal.one_le_ofReal.mpr (by linarith))
      have he:Ac (fun y=>√ (b y)) (volume.restrict (P i).S):=Real.continuous_sqrt.comp_aestronglyMeasurable h6.aestronglyMeasurable;have hm:Ae (fun y=>√ (b y)) 2 (volume.restrict (P i).S):=by
       refine⟨he,?_⟩
       rw[B2 (by norm_num) (by norm_num)]
       simp only[Bg];have ge:(∫⁻ y in (P i).S,‖√ (b y)‖ₑ^(2:J))<⊤:=by
        have wq:(∫⁻ y in (P i).S,‖√ (b y)‖ₑ^(2:J))=∫⁻ y in (P i).S,‖b y‖ₑ:=by
         refine Cn fun y=>?_
         rw[<- B9,<-B9,Bd (Cd _),Bd (le_max_right _ _),B0 (Cd _) (by positivity),
          Cq,Cs (le_max_right _ _)]
        rw[wq];simpa [Tc] using gf.eLpNorm_lt_top
       exact Dk (by positivity) ge.ne
      exact (Cr wc).mpr hm
     let a:J:=t*τ^(1/(d:J))
     have hp:0≤a:=by dsimp only[a];positivity
     have gu:A8 univ W k≤a:=by
      refine Zl w4 hp v Lf (fun i=>⟨h5 i,gy i⟩) ?_
      intro u hu;have hs:Ae u.1 2 volume:=by simpa [B8] using hu.1
      have gp:Ae (multiply W u) 2 (volume.restrict univ):=(h0 W ((d:J)/2) le_rfl h2 h3 u hu).1;have g8:Ae (fun x=>∑i:Fin r,Lf i u*v i x) 2 (volume.restrict univ):=by
       have w3:∀i:Fin r,Ae (fun x=>Lf i u*v i x) 2 (volume.restrict univ):=fun i=>(h5 i).const_smul (Lf i u);simpa using Hp Ad fun i _=>w3 i
      have g4:Ae (fun x=>multiply W u x-∑i:Fin r,Lf i u*v i x) 2 (volume.restrict univ):=gp.sub g8;have gv:∀ᵐ x,‖multiply W u x-∑i:Fin r,Lf i u*v i x‖ₑ^(2:J)=∑i:Fin r,(P i).S.indicator (fun y=>‖√ (b y)*(u.1 y-Lf i u)‖ₑ^(2:J)) x:=by
       filter_upwards [gg] with x hx_nn
       have wa:b x=W x:=Gq hx_nn;by_cases hz:x∈Q₀.S
       · rw[<- hb] at hz
         obtain⟨z,ho⟩:=Set.mem_iUnion.mp hz;have hf:∀i:Fin r,i≠z->x∉(P i).S:=fun i hne hi=>Set.disjoint_left.mp (hj hne) hi ho;have h8:∑i:Fin r,Lf i u*v i x=Lf z u*√ (b x):=by
          rw[Fe z]
          · dsimp only[v];rw[Ba ho]
          · intro i _ hne;dsimp only[v];rw[B6 (hf i hne),Dl]
          · intro h;exact absurd (Bj z) h
         have q:∑i:Fin r,(P i).S.indicator
          (fun y=>‖√ (b y)*(u.1 y-Lf i u)‖ₑ^(2:J)) x =
          ‖√ (b x)*(u.1 x-Lf z u)‖ₑ^(2:J):=by
          rw[Fe z]
          · rw[Ba ho]
          · intro i _ hne;rw[B6 (hf i hne)]
          · intro h;exact absurd (Bj z) h
         rw[h8,q];congr 2;dsimp only[multiply];rw[wa];ring
       · have hf:∀i:Fin r,x∉(P i).S:=fun i hi=>hz (hb ▸ Set.mem_iUnion.mpr ⟨i,hi⟩)
         have h8:∑i:Fin r,Lf i u*v i x=0:=D7 fun i _=>by dsimp only[v];rw[B6 (hf i),Dl]
         have q:∑i:Fin r,(P i).S.indicator
          (fun y=>‖√ (b y)*(u.1 y-Lf i u)‖ₑ^(2:J)) x=0 :=
          D7 fun i _=>B6 (hf i) _
         rw[h8,q,Lr];dsimp only[multiply];rw[hg x hz,Mb,I8,H8,Cz (by positivity)]
      let e:J:=(d:J)/2
      let c:J:=(d:J)/((d:J)-2)
      have wp:Real.HolderConjugate e c:=Real.holderConjugate_iff.mpr ⟨by
       dsimp only[e];linarith,
       by dsimp only[e,c];field_simp;ring⟩
      have g1:∀i:Fin r,∫⁻ x in (P i).S,‖√ (b x)*(u.1 x-Lf i u)‖ₑ^(2:J)≤ofReal (t^2*τ^((2:J)/(d:J)))*∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=by
       intro i;have hn:∀x,‖√ (b x)*(u.1 x-Lf i u)‖ₑ^(2:J)=‖b x‖ₑ*‖u.1 x-Lf i u‖ₑ^(2:J):=fun x=>by
        rw[M8,Bq _ _ (by positivity)]
        congr 1
        rw[<- B9,<-B9,Bd (Cd _),Bd (le_max_right _ _),B0 (Cd _) (by positivity),
         Cq,Cs (le_max_right _ _)]
       simp_rw[hn];have wg:=Cp (volume.restrict (P i).S) wp
        (f:=fun x=>‖b x‖ₑ) (g:=fun x=>‖u.1 x-Lf i u‖ₑ^(2:J))
        (m.restrict _).aestronglyMeasurable.enorm
        (((hs.restrict (P i).S).aestronglyMeasurable.sub aestronglyMeasurable_const).enorm.pow_const (2:J))
       have wb:(∫⁻ x in (P i).S,‖b x‖ₑ^e)^(1/e)≤ofReal (τ^((2:J)/(d:J))):=by
        have we:∫⁻ x in (P i).S,‖b x‖ₑ^e=ofReal (∫ x in (P i).S,f x):=by
         rw[Bm ha.integrableOn (B4 h9)];refine Cn fun x=>?_;dsimp only[f,e];rw[<- B9,Bd (le_max_right _ _),B0 (le_max_right _ _) (by positivity)]
        rw[we,show 1/e=(2:J)/(d:J) by dsimp only[e];field_simp,<-B0 n.le (by positivity)]
        exact Bf (B7 (gj i)) (by positivity)
       have w1:(∫⁻ x in (P i).S,(‖u.1 x-Lf i u‖ₑ^(2:J))^c)^(1/c)≤ofReal (t^2)*∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=by
        have wo:=hLf_sp i u hu;have g9:=Bf wo (by norm_num:(0:J)≤2)
        rw[<- Bt,Bq _ _ (by norm_num),
         <- Bt,B0 hv.le (by norm_num),
         Cq] at g9
        have w8:((d:J)-2)/(2*(d:J))*2=1/c:=by dsimp only[c];field_simp
        have w7:(1:J)/2*2=1:=by norm_num
        have w6:2*c=2*(d:J)/((d:J)-2):=by dsimp only[c];ring
        rw[w8,w7,Ch] at g9;have gm:∀x,(‖u.1 x-Lf i u‖ₑ^(2:J))^c=‖u.1 x-Lf i u‖ₑ^(2*(d:J)/((d:J)-2)):=fun x=>by rw[<- Bt,w6]
        simp_rw[gm];exact g9
       calc
        ∫⁻ x in (P i).S,‖b x‖ₑ*‖u.1 x-Lf i u‖ₑ^(2:J)≤(∫⁻ x in (P i).S,‖b x‖ₑ^e)^(1/e)*(∫⁻ x in (P i).S,(‖u.1 x-Lf i u‖ₑ^(2:J))^c)^(1/c):=wg
        _ ≤ ofReal (τ^((2:J)/(d:J)))*(ofReal (t^2)*∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J)):=G7 wb w1 Ly Ly
        _ = ofReal (t^2*τ^((2:J)/(d:J)))*∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=by rw[<- Cy,<-Bp (Bc n.le _),Fa (τ^_)]
      have g5:∫⁻ x,‖multiply W u x-∑i:Fin r,Lf i u*v i x‖ₑ^(2:J)≤ofReal (t^2*τ^((2:J)/(d:J)))*∫⁻ x,‖u.2 x‖ₑ^(2:J):=by
       rw[D6 gv,Ez (f:=fun i x=>(P i).S.indicator (fun y=>‖√ (b y)*(u.1 y-Lf i u)‖ₑ^(2:J)) x) _ fun i _=>(((Real.continuous_sqrt.comp_aestronglyMeasurable m.aestronglyMeasurable).mul (hs.aestronglyMeasurable.sub aestronglyMeasurable_const)).enorm.pow_const (2:J)).indicator (P i).ms];have gd:∀i:Fin r,∫⁻ x,(P i).S.indicator (fun y=>‖√ (b y)*(u.1 y-Lf i u)‖ₑ^(2:J)) x=∫⁻ x in (P i).S,‖√ (b x)*(u.1 x-Lf i u)‖ₑ^(2:J):=fun i=>Dr (P i).ms _;simp_rw[gd];have g7:∑i:Fin r,∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J)≤∫⁻ x,‖u.2 x‖ₑ^(2:J):=by
        have gt:∫⁻ x in ⋃ i:Fin r,(P i).S,‖u.2 x‖ₑ^(2:J)=∑i:Fin r,∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=by rw[T8 (fun i=>(P i).ms) hj,Hy]
        rw[<- gt];exact Il _ _
       calc
        ∑i:Fin r,∫⁻ x in (P i).S,‖√ (b x)*(u.1 x-Lf i u)‖ₑ^(2:J)≤∑i:Fin r,ofReal (t^2*τ^((2:J)/(d:J)))*∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=C5 fun i _=>g1 i
        _ = ofReal (t^2*τ^((2:J)/(d:J)))*∑i:Fin r,∫⁻ x in (P i).S,‖u.2 x‖ₑ^(2:J):=(D1 _ _ _).symm
        _ ≤ ofReal (t^2*τ^((2:J)/(d:J)))*∫⁻ x,‖u.2 x‖ₑ^(2:J):=Ca g7 _
      have g0:eLpNorm (fun x=>multiply W u x-∑i:Fin r,Lf i u*v i x) 2 volume≤ofReal a*eLpNorm u.2 2 volume:=by
       rw[B2 (by norm_num) (by norm_num),
        B2 (by norm_num) (by norm_num)]
       simp only[Bg];have h1:=Bf g5 (by positivity:(0:J)≤(1:J)/2)
       rw[Bq _ _ (by positivity),
        B0 (by positivity) (by positivity)] at h1
       have w9:(t^2*τ^((2:J)/(d:J)))^((1:J)/2)=a:=by
        dsimp only[a];rw[Lo (Bl _) (Bc n.le _),<-Bu,<-C7 hv.le,<-C7 n.le,show ((2:ℕ):J)*((1:J)/2)=1 by norm_num,F6,show ((2:J)/(d:J))*((1:J)/2)=1/(d:J) by ring]
       rwa [w9] at h1
      have hr:Ae u.2 2 volume:=by simpa [B8] using hu.2.1
      have ge:ofReal a*eLpNorm u.2 2 volume≠⊤:=Fu Bo hr.eLpNorm_lt_top.ne;have w2:=Cv ge g0;rw[Dq,Be hp] at w2;have w5:lpNorm (fun x=>multiply W u x-∑i:Fin r,Lf i u*v i x) 2 (volume.restrict univ)=(eLpNorm (fun x=>multiply W u x-∑i:Fin r,Lf i u*v i x) 2 volume).toReal:=by rw[B8,Z0 (by simpa [B8] using g4.aestronglyMeasurable)]
      have gq:(eLpNorm u.2 2 volume).toReal=lpNorm u.2 2 (volume.restrict univ):=by rw[B8,Z0 hr.aestronglyMeasurable]
      have hc:lpNorm u.2 2 (volume.restrict univ)≤ sobolevNorm univ u:=by
       unfold sobolevNorm;exact Fm (le_add_of_nonneg_left (Bl _))
      rw[w5];rw[gq] at w2;exact w2.trans (B5 hc hp)
     have ga:(k:J)^(1/(d:J))*a=t*(2*l)^(1/(d:J))*M^((1:J)/2):=by
      dsimp only[a,τ];have ht:(0:J)<(k:J):=by positivity
      rw[P4 (by positivity) ht.le,
       Lo (Bc s _) (by positivity),
       <- C7 s,
       show (d:J)/2*(1/(d:J))=(1:J)/2 by field_simp]
      have gr:(k:J)^(1/(d:J))≠0:=(D3 ht _).ne';field_simp [gr]
     calc
      (k:J)^(1/(d:J))*A8 univ W k≤(k:J)^(1/(d:J))*a:=B5 gu (by positivity)
      _ = t*(2*l)^(1/(d:J))*M^((1:J)/2):=ga
      _ ≤ p*M^((1:J)/2):=Bi (le_max_right _ _) (Bc s _)
theorem Qu {d:ℕ} (hd:3≤d):∃b:J,0<b/\∀(W:O d->J) (k:ℕ),1≤k->(∀ᵐ x,0≤W x)->Ae W (ofReal ((d:J)/2)) volume->((k:J)^(1/(d:J)))*A8 univ W k≤b*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2):=by
 obtain⟨b,h0,hg⟩:=Wb hd;obtain⟨j,c,f⟩:=Y5 hd (Ω:=univ) (Hw rfl);have hs:(3:J)≤(d:J):=by exact_mod_cast hd
 refine⟨b,h0,fun W k hk h6 p=>?_⟩
 let Qn:ℕ->DyadicCube d:=fun n=>⟨A5 fun _=>-((n:J)+1),2*((n:J)+1),by positivity⟩
 let Wn:ℕ->O d->J:=fun n=>(Qn n).S.indicator W
 let Rn:ℕ->O d->J:=fun n=>((Qn n).S)ᶜ.indicator W
 have m:∀n,∀ᵐ x,0≤Wn n x:=fun n=>by
  filter_upwards [h6] with x hx
  dsimp only[Wn];by_cases h:x∈(Qn n).S <;> simp[h,hx]
 have he:∀n,∀ᵐ x,0≤Rn n x:=fun n=>by
  filter_upwards [h6] with x hx
  dsimp only[Rn];by_cases h:x∈(Qn n).S <;> simp[h,hx]
 have e:∀n,Ae (Wn n) (ofReal ((d:J)/2)) volume:=fun n=>p.indicator (Qn n).ms;have z:∀n,Ae (Rn n) (ofReal ((d:J)/2)) volume:=fun n=>p.indicator (Qn n).ms.compl;have h9:∀n:ℕ,A8 univ W k≤A8 univ (Wn n) k+j*(lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2):=by
  intro n;set tail:=j*(lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2);have h2:0≤tail:=by dsimp only[tail];exact mul_nonneg c.le (Bc (Zm _ _ _) _)
  have y:(Yk univ (Wn n) k).Nonempty:=by
   refine⟨j*(lpNorm (Wn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2),mul_nonneg c.le (Bc (Zm _ _ _) _),0,by omega,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun u hu=>?_⟩
   simpa using (f (Wn n) ((d:J)/2) le_rfl (by simpa [B8] using m n)
    (by simpa [B8] using e n) u hu).2
  rw[<- sub_le_iff_le_add,Zk];refine Pl y fun a ha=>?_;rw[sub_le_iff_le_add];obtain⟨g1,r,hr,v,L,hm,hb⟩:=ha;refine Zl hr (Hx g1 h2) v L hm fun u hu=>?_;have hy:(fun x=>multiply W u x-∑i,L i u*v i x)=(fun x=>(multiply (Wn n) u x-∑i,L i u*v i x)+multiply (Rn n) u x):=by
   ext x
   have hw:√ (W x)=√ (Wn n x)+√ (Rn n x):=by
    dsimp only[Wn,Rn];by_cases hx:x∈(Qn n).S
    · rw[Ba hx,B6 (Set.notMem_compl_iff.mpr hx),Mb,H7]
    · rw[B6 hx,Ba hx,Mb,I9]
   dsimp only[multiply];rw[hw];ring
  rw[hy];have hz:=(f (Wn n) ((d:J)/2) le_rfl (by simpa [B8] using m n)
   (by simpa [B8] using e n) u hu).1
  have h5:Ae (fun x=>∑i,L i u*v i x) 2 (volume.restrict univ):=by simpa using Hp Ad fun i _=>(hm i).1.const_smul (L i u)
  have ho:=lpNorm_add_le (g:=multiply (Rn n) u) (hz.sub h5) (by norm_num:(1:Z)≤2)
  have hh:=(f (Rn n) ((d:J)/2) le_rfl (by simpa [B8] using he n)
   (by simpa [B8] using z n) u hu).2
  calc
   lpNorm (fun x=>(multiply (Wn n) u x-∑i,L i u*v i x)+multiply (Rn n) u x) 2 (volume.restrict univ)≤lpNorm (fun x=>multiply (Wn n) u x-∑i,L i u*v i x) 2 (volume.restrict univ)+lpNorm (multiply (Rn n) u) 2 (volume.restrict univ):=ho
   _ ≤ a*sobolevNorm univ u+tail*sobolevNorm univ u:=Cj (hb u hu) hh
   _ = (a+tail)*sobolevNorm univ u:=by ring
 have h3:Tendsto (fun n:ℕ=>lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))
  atTop (𝓝 0):=by
  let G:O d->J:=fun x=>‖W x‖^((d:J)/2)
  have q:Af G volume:=by
   have h:=p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne' Bo
   rwa [Be (by positivity)] at h
  let Fn:ℕ->O d->J:=fun n x=>((Qn n).S)ᶜ.indicator G x
  have h7:∀ᵐ x,Tendsto (fun n:ℕ=>Fn n x) atTop (𝓝 0):=B4 fun x=>by
   obtain⟨N,hN⟩:=Hi ‖x‖;refine Hd (i₀:=N) fun n hn=>?_;have hl:x∈(Qn n).S:=by
    intro i;have hv : |x.ofLp i|≤‖x‖:=by simpa [Bb] using Dj x i
    have g0 : |x.ofLp i|<(n:J)+1:=by
     have hn':(N:J)≤(n:J):=by exact_mod_cast hn
     linarith
    have g2:=abs_lt.mp g0;dsimp only[Qn];constructor <;> linarith
   exact B6 (Set.notMem_compl_iff.mpr hl) _
  have h4:Tendsto (fun n:ℕ=>∫ x,Fn n x) atTop (𝓝 0):=by
   simpa using Od G
    (fun n=>q.aestronglyMeasurable.indicator (Qn n).ms.compl)
    q
    (fun n=>B4 fun x=>by
     dsimp only[Fn,G];by_cases hx:x∈((Qn n).S)ᶜ
     · rw[Ba hx,Bd (Bc (Bs _) _)]
     · rw[B6 hx,norm_zero];exact Bc (Bs _) _)
    h7
  have hf:∀n:ℕ,lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ)=(∫ x,Fn n x)^((2:J)/(d:J)):=by
   intro n;rw[B8,Z0 (z n).aestronglyMeasurable,B2 (ENNReal.ofReal_pos.mpr (by positivity)).ne' Bo,
    Be (by positivity),
    show 1/((d:J)/2)=(2:J)/(d:J) by field_simp]
   have h8:Af (Fn n) volume:=q.indicator (Qn n).ms.compl;have s:∀x,0≤Fn n x:=fun x=>Gt (fun _ _=>Bc (Bs _) _) x;have hq:∫⁻ x,‖Rn n x‖ₑ^((d:J)/2)=ofReal (∫ x,Fn n x):=by
    rw[Bm h8 (B4 s)];refine Cn fun x=>?_;dsimp only[Rn,Fn,G];by_cases hx:x∈((Qn n).S)ᶜ
    · rw[Ba hx,Ba hx,<-B9,B0 (Bs _) (by positivity)]
    · rw[B6 hx,B6 hx,H8,Cz (by positivity),H0]
   rw[hq,B0 (Gj s) (by positivity),
    Be (Bc (Gj s) _)]
  simp_rw[hf];have hj:Ah fun t:J=>t^((2:J)/(d:J)):=E5 (by positivity)
  rw[<- Fs (by positivity:(2:J)/(d:J)≠0)]
  exact (hj.tendsto 0).comp h4
 have hi:∀n:ℕ,((k:J)^(1/(d:J)))*A8 univ W k≤b*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2)+((k:J)^(1/(d:J)))*j*(lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2):=by
  intro n;have hc:=hg (Qn n) (Wn n) k hk (fun x hx=>B6 hx W) (m n) (e n);have l:lpNorm (Wn n) (ofReal ((d:J)/2)) (volume.restrict univ)≤lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ):=by
   refine Xv (by simpa [B8] using (e n).aestronglyMeasurable)
    (by simpa [B8] using p) (B4 fun x=>?_)
   dsimp only[Wn];by_cases hx:x∈(Qn n).S
   · rw[Ba hx]
   · rw[B6 hx,norm_zero];exact Bs _
  have ht:((k:J)^(1/(d:J)))*A8 univ (Wn n) k≤b*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2):=hc.trans (B5 (Fo (Zm _ _ _) l (by positivity)) h0.le)
  have h1:=B5 (h9 n) (by positivity:0≤(k:J)^(1/(d:J)))
  rw[Ov] at h1;linarith
 have w:Tendsto (fun n:ℕ=>b*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2)+((k:J)^(1/(d:J)))*j*(lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2))
  atTop
  (𝓝 (b*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2))):=by
  have hp:Tendsto (fun n:ℕ=>(lpNorm (Rn n) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2))
   atTop (𝓝 0):=by
   rw[<- Fs (by norm_num:((1:J)/2)≠0)]
   exact ((E5 (by positivity:(0:J)≤(1:J)/2)).tendsto 0).comp h3
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
 exact ge_of_tendsto' w hi
theorem Wk {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r) :
 ∃C_CLR:J,0<C_CLR/\∀(W:O d->J) (k:ℕ),1≤k->(∀ᵐ x ∂(volume.restrict Ω),0≤W x)->Ae W (ofReal ((d:J)/2)) (volume.restrict Ω)->((k:J)^(1/(d:J)))*A8 Ω W k≤C_CLR*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict Ω))^((1:J)/2):=by
 obtain⟨m,e,g⟩:=Qu hd;rcases hΩ with rfl | ⟨x₀,r,hr,rfl⟩
 · exact⟨m,e,fun W k hk hnn hlp=>g W k hk (by simpa [B8] using hnn)
    (by simpa [B8] using hlp)⟩
 · obtain⟨c,a,p⟩:=Xg hd x₀ hr
   refine⟨c*m,mul_pos a e,fun W k hk hnn hlp=>?_⟩
   let B:Set (O d):=A6 x₀ r
   have j:Aj B:=Aw;have f:∀ᵐ x,0≤B.indicator W x:=by
    have h1:∀ᵐ x,x∈B->0≤W x:=(ae_restrict_iff' j).mp hnn;filter_upwards [h1] with x hx;by_cases n:x∈B
    · rw[Ba n];exact hx n
    · rw[B6 n]
   have b:Ae (B.indicator W) (ofReal ((d:J)/2)) volume:=(Cr j).mpr hlp;have l:lpNorm (B.indicator W) (ofReal ((d:J)/2)) (volume.restrict univ)=lpNorm W (ofReal ((d:J)/2)) (volume.restrict B):=by rw[B8,Z0 b.aestronglyMeasurable,Z0 hlp.aestronglyMeasurable,eLpNorm_indicator_eq_eLpNorm_restrict j]
   calc
    ((k:J)^(1/(d:J)))*A8 B W k≤((k:J)^(1/(d:J)))*(c*A8 univ (B.indicator W) k):=B5 (p W k hk hnn hlp) (by positivity)
    _ = c*(((k:J)^(1/(d:J)))*A8 univ (B.indicator W) k):=by ring
    _ ≤ c*(m*(lpNorm (B.indicator W) (ofReal ((d:J)/2)) (volume.restrict univ))^((1:J)/2)):=B5 (g (B.indicator W) k hk f b) a.le
    _ = (c*m)*(lpNorm W (ofReal ((d:J)/2)) (volume.restrict B))^((1:J)/2):=by rw[l];ring
def Yi (d:ℕ):Set (O d):={x | ∀i:Fin d,0≤x.ofLp i}
def Z7 (d:ℕ):Set (O d):={x | ∀i:Fin d,0<x.ofLp i}
def Zn {d:ℕ} (s:Fin d->Bool):O d ≃ₗᵢ[J] O d :=
 { toFun:=fun x=>A5 fun i=>if s i then -(x.ofLp i) else x.ofLp i
   invFun:=fun x=>A5 fun i=>if s i then -(x.ofLp i) else x.ofLp i
   left_inv:=fun x=>by ext i;dsimp;cases s i <;> simp
   right_inv:=fun x=>by ext i;dsimp;cases s i <;> simp
   map_add':=fun x y=>by ext i;dsimp;cases s i <;> simp;ring
   map_smul':=fun c x=>by ext i;dsimp;cases s i <;> simp[mul_neg]
   norm_map':=fun x=>by
    simp only[Fx];congr 1;refine Br rfl fun i _=>?_
    cases s i <;> simp }
lemma X4 {d:ℕ} (hd:1≤d) {R:J} (hR:0≤R):volume (A6 (0:O d) R∩Yi d)=ofReal ((R/2)^d)*volume (A6 (0:O d) 1):=by
 haveI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
 have c:∀i:Fin d,volume {x:O d | x.ofLp i=0}=0:=by
  intro i;let e:=(MeasurableEquiv.toLp 2 (Fin d->J)).symm
  have hm:MeasurePreserving e volume volume:=Cb (Fin d);have hf:{x:O d | x.ofLp i=0}=e ⁻¹' {y:Fin d->J | y i=0}:=rfl;rw[hf,hm.measure_preimage (MeasurableSet.nullMeasurableSet (isClosed_eq (continuous_apply i) Az).measurableSet)];have hl:(volume:Measure (Fin d->J)) {y:Fin d->J | y i=0}=0:=by
   have ha:{y:Fin d->J | y i=0}=Set.univ.pi (fun j:Fin d=>if j=i then ({0}:Set J) else univ):=by
    ext y;simp only[M4,Set.mem_univ_pi]
    constructor
    · intro hy j;split_ifs with hj
      · subst hj;exact Set.mem_singleton_iff.mpr hy
      · trivial
    · intro h;simpa using h i
   rw[ha];change (Measure.pi fun _:Fin d=>(volume:Measure J)) _ = 0;rw[Hj];exact Hm (Bj i) (by simp)
  exact hl
 have g:volume (A6 (0:O d) R \ ⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d))=0:=by
  refine Pr ?_ (Ni c)
  intro x hx;obtain⟨h6,h5⟩:=hx;by_contra f;simp only[mem_iUnion,M4,not_exists] at f;let s:Fin d->Bool:=fun i=>decide (x.ofLp i<0)
  have h4:Zn s x∈A6 (0:O d) R∩Z7 d:=by
   refine⟨?_,fun i=>?_⟩
   · simpa [C4,Bn,(Zn s).norm_map] using h6
   · dsimp only[Zn,s]
     by_cases n:x.ofLp i<0
     · simp[n]
     · simp[n]
       have h8:x.ofLp i≠0:=f i;exact Hn (not_lt.mp n) h8.symm
  have hk:x=Zn s (Zn s x):=((Zn s).symm_apply_apply x).symm;exact h5 (Set.mem_iUnion.mpr ⟨s,⟨Zn s x,h4,hk.symm⟩⟩)
 have b:Aj (A6 (0:O d) R∩Z7 d):=by
  refine Metric.isOpen_ball.measurableSet.inter ?_
  have ha:Z7 d=⋂ i:Fin d,{x:O d | 0<x.ofLp i}:=by ext x;simp[Z7]
  rw[ha];exact Lw fun i=>(Gh Az (EuclideanSpace.proj (𝕜:=J) i).continuous).measurableSet
 have hb:Ao fun s₁ s₂:Fin d->Bool=>Disjoint (Zn s₁ '' (A6 (0:O d) R∩Z7 d))
  (Zn s₂ '' (A6 (0:O d) R∩Z7 d)):=by
  intro s₁ s₂ h8;refine Set.disjoint_left.mpr fun x h1 h2=>?_;obtain⟨hp,⟨_,h3⟩,rfl⟩:=h1;obtain⟨ho,⟨_,h0⟩,hEq⟩:=h2;have hn:∃i,s₁ i≠s₂ i:=by by_contra w;push_neg at w;exact h8 (funext w)
  obtain⟨i,hi⟩:=hn;have v:=Mx (fun z:O d=>z.ofLp i) hEq;dsimp only[Zn] at v;have h1p:=h3 i;have h2p:=h0 i;cases hs1:s₁ i <;> cases hs2:s₂ i <;> simp_all <;> linarith
 have h9:∀s:Fin d->Bool,MeasurePreserving (Zn s) volume volume:=fun s=>(Zn s).measurePreserving;have k:∀s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d)=(Zn s) ⁻¹' (A6 (0:O d) R∩Z7 d):=fun s=>by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩
    have:Zn s (Zn s y)=y:=(Zn s).symm_apply_apply y
    simpa [this] using hy
  · intro hx
    exact⟨Zn s x,hx,(Zn s).symm_apply_apply x⟩
 have r:∀s:Fin d->Bool,volume (Zn s '' (A6 (0:O d) R∩Z7 d))=volume (A6 (0:O d) R∩Z7 d):=fun s=>by rw[k s,(h9 s).measure_preimage b.nullMeasurableSet]
 have l:volume (A6 (0:O d) R)=((2:Z)^d)*volume (A6 (0:O d) R∩Z7 d):=by
  have m:(⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d)) ⊆
   A6 (0:O d) R:=by
   refine Pu fun s x hx=>?_
   obtain⟨y,⟨hh,_⟩,rfl⟩:=hx;simpa [C4,Bn,(Zn s).norm_map] using hh
  have p:∀s:Fin d->Bool,Aj (Zn s '' (A6 (0:O d) R∩Z7 d)):=fun s=>by rw[k s];exact (Zn s).continuous.measurable b
  have t:volume (A6 (0:O d) R)=volume (⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d)):=by
   refine le_antisymm ?_ (Gd m)
   calc
    volume (A6 (0:O d) R)≤volume ((⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d))∪(A6 (0:O d) R \ ⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d))):=Gd (fun x hx=>by by_cases h:x∈⋃ s,Zn s '' (A6 0 R∩Z7 d);exact Hw h;exact Hv ⟨hx,h⟩)
    _ ≤ volume (⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d))+volume (A6 (0:O d) R \ ⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d)):=measure_union_le _ _
    _ = volume (⋃ s:Fin d->Bool,Zn s '' (A6 (0:O d) R∩Z7 d)):=by rw[g,H7]
  rw[t,measure_iUnion hb p,Hy];simp_rw[r];rw[Fk,Dm,Ii,Fintype.card_bool,Di,H1];simp
 have a:volume (A6 (0:O d) R∩Yi d)=volume (A6 (0:O d) R∩Z7 d):=by
  have m:A6 (0:O d) R∩Z7 d⊆A6 (0:O d) R∩Yi d:=fun x ⟨h1,h2⟩=>⟨h1,fun i=>(h2 i).le⟩;have h7:volume ((A6 (0:O d) R∩Yi d) \ (A6 (0:O d) R∩Z7 d))=0:=by
   refine Pr ?_ (Ni c)
   intro x ⟨⟨h6,he⟩,h5⟩;have f:¬ ∀i:Fin d,0<x.ofLp i:=fun h=>h5 ⟨h6,h⟩;push_neg at f;obtain⟨i,hi⟩:=f;exact Set.mem_iUnion.mpr ⟨i,le_antisymm hi (he i)⟩
  refine le_antisymm ?_ (Gd m)
  calc
   volume (A6 (0:O d) R∩Yi d)≤volume ((A6 (0:O d) R∩Z7 d)∪((A6 (0:O d) R∩Yi d) \ (A6 (0:O d) R∩Z7 d))):=Gd (fun x hx=>by by_cases h:x∈A6 0 R∩Z7 d;exact Hw h;exact Hv ⟨hx,h⟩)
   _ ≤ volume (A6 (0:O d) R∩Z7 d)+volume ((A6 (0:O d) R∩Yi d) \ (A6 (0:O d) R∩Z7 d)):=measure_union_le _ _
   _ = volume (A6 (0:O d) R∩Z7 d):=by rw[h7,H7]
 have q:volume (A6 (0:O d) R)=ofReal (R^d)*volume (A6 (0:O d) 1):=by rw[Measure.addHaar_ball volume (0:O d) hR,Mh,Ph hR d]
 rw[a];have hg:((2:Z)^d)≠0:=by positivity
 have hc:((2:Z)^d)≠⊤:=ENNReal.pow_ne_top ENNReal.ofNat_ne_top;have u:volume (A6 (0:O d) R∩Z7 d)=((2:Z)^d)⁻¹*volume (A6 (0:O d) R):=by rw[l,<-Cy,ENNReal.inv_mul_cancel hg hc,Fi]
 rw[u,q,<-Cy,Lk,Ea (by positivity:(0:J)<(2:J)^d),
  E0,Fa (ofReal (R^d))]
 congr 2
 rw[Ph (by norm_num:(0:J)≤2),Ng]
lemma Qe {d:ℕ} (hd:1≤d) {R:J} (hR:√ d≤R):((R-√ d)/2)^d*(volume (A6 (0:O d) 1)).toReal≤((Finset.univ.filter fun m:Fin d->Fin (Nat.floor R+1)=>(∀i,1≤(m i).1)/\∑i:Fin d,((m i).1:J)^2≤R^2).card:J):=by
 let S:=Finset.univ.filter fun m:Fin d->Fin (Nat.floor R+1)=>(∀i,1≤(m i).1)/\∑i:Fin d,((m i).1:J)^2≤R^2
 let U:(Fin d->Fin (Nat.floor R+1))->Set (O d):=fun m=>Zo (A5 fun i=>((m i).1:J)-1) 1
 have q:∀m,volume (U m)=1:=fun m=>by dsimp only[U];rw[Zy _ Fl,Tq,Dx]
 have h0:A6 (0:O d) (R-√ d)∩Yi d ⊆
  ⋃ m∈S,U m:=by
  intro x ⟨hxB,hxP⟩;have t:‖x‖<R-√ d:=by simpa [C4,Bn] using hxB
  have hR0:0≤R:=(Cd d).trans hR;let a:Fin d->ℕ:=fun i=>Nat.floor (x.ofLp i)+1
  have l:∀i,1≤a i:=fun i=>Nat.succ_le_succ (Nat.zero_le _);have p:∀i,(a i:J)≤x.ofLp i+1:=fun i=>by
   dsimp only[a];push_cast;linarith [M6 (hxP i)]
  have e:∑i:Fin d,(a i:J)^2≤R^2:=by
   let c:O d:=A5 fun i=>(a i:J)
   let b:O d:=A5 fun _=>(1:J)
   have y:‖c‖≤‖x‖+‖b‖:=by
    have u:=Tg x b;have hpt:‖c‖^2≤‖x+b‖^2:=by
     rw[Co,Co];refine C5 fun i _=>?_;have h1:0≤(a i:J):=De _;have h2:(a i:J)≤(x+b).ofLp i:=by simpa [b] using p i
     rw[Bd h1,Bd (h1.trans h2)];exact Fb h1 h2 2
    have z:‖c‖≤‖x+b‖:=by nlinarith [Bs c,Bs (x+b)]
    exact z.trans u
   have r:‖b‖=√ d:=by rw[Fx];simp[b]
   have k:‖c‖≤R:=by linarith
   have w:‖c‖^2≤R^2:=Fb (Bs _) k 2;rw[Co] at w;simpa [c,Bd (De _)] using w
  have n:∀i,a i<Nat.floor R+1:=fun i=>by
   have h3:(a i:J)^2≤R^2:=(Gu (f:=fun j:Fin d=>(a j:J)^2) (fun _ _=>Bl _) (Bj i)).trans e;have s:(a i:J)≤R:=by nlinarith [De (α:=J) (a i)]
   exact Pw (Nat.le_floor s)
  let m:Fin d->Fin (Nat.floor R+1):=fun i=>⟨a i,n i⟩
  refine Set.mem_iUnion₂.mpr ⟨m,Finset.mem_filter.mpr ⟨Bj m,l,e⟩,?_⟩
  intro i;dsimp only[U,Zo,box,m,a];push_cast;constructor
  · linarith [M6 (hxP i)]
  · linarith [Ih (x.ofLp i)]
 have g:volume (A6 (0:O d) (R-√ d)∩Yi d)≤(S.card:Z):=by
  calc
   volume (A6 (0:O d) (R-√ d)∩Yi d)≤volume (⋃ m∈S,U m):=Gd h0
   _ ≤ ∑m∈S,volume (U m):=measure_biUnion_finset_le S U
   _ = (S.card:Z):=by simp[q]
 rw[X4 hd (sub_nonneg.mpr hR)] at g;have v:=Cv (ENNReal.natCast_ne_top S.card) g;rw[Dq,Be (by positivity),Ey] at v
 exact v
lemma Qf {d:ℕ} (hd:1≤d) {R:J} (hR:0≤R):((Finset.univ.filter fun m:Fin d->Fin (Nat.floor R+1)=>∑i:Fin d,((m i).1:J)^2≤R^2).card:J)≤((R+√ d+1)/2)^d*(volume (A6 (0:O d) 1)).toReal:=by
 let S:=Finset.univ.filter fun m:Fin d->Fin (Nat.floor R+1)=>∑i:Fin d,((m i).1:J)^2≤R^2
 let V:(Fin d->Fin (Nat.floor R+1))->Set (O d):=fun m=>Zo (A5 fun i=>((m i).1:J)) 1
 have j:∀m,volume (V m)=1:=fun m=>by dsimp only[V];rw[Zy _ Fl,Tq,Dx]
 have g:Set.PairwiseDisjoint (↑S:Set (Fin d->Fin (Nat.floor R+1))) V:=by
  intro m₁ _ m₂ _ hne;refine Set.disjoint_left.mpr fun x h1 h2=>?_;have y:∃i,m₁ i≠m₂ i:=by by_contra l;push_neg at l;exact hne (funext l)
  obtain⟨i,hi⟩:=y;have h0:=h1 i;have z:=h2 i;dsimp only[V,Zo,box] at h0 z;have e:(m₁ i).1≠(m₂ i).1:=fun h=>hi (Gv h);rcases H9 e with f | f
  · have:((m₁ i).1:J)+1≤((m₂ i).1:J):=by exact_mod_cast f
    linarith
  · have:((m₂ i).1:J)+1≤((m₁ i).1:J):=by exact_mod_cast f
    linarith
 have s:(⋃ m∈S,V m)⊆A6 (0:O d) (R+√ d+1)∩Yi d:=by
  intro x hx;obtain⟨m,hm,n⟩:=Set.mem_iUnion₂.mp hx;have q:∑i:Fin d,((m i).1:J)^2≤R^2:=(Finset.mem_filter.mp hm).2;refine⟨?_,fun i=>(De _).trans (n i).1⟩;have p:∀i,x.ofLp i<((m i).1:J)+1:=fun i=>(n i).2;let a:O d:=A5 fun i=>((m i).1:J)
  let b:O d:=A5 fun _=>(1:J)
  have t:‖a‖≤R:=by
   have w:‖a‖^2≤R^2:=by
    rw[Co];simpa [a,Bd (De _)] using q
   nlinarith [Bs a]
  have k:‖b‖=√ d:=by rw[Fx];simp[b]
  have v:‖x‖≤‖a+b‖:=by
   have w:‖x‖^2≤‖a+b‖^2:=by
    rw[Co,Co];refine C5 fun i _=>?_;have h1:0≤x.ofLp i:=(De _).trans (n i).1;have h2:x.ofLp i≤(a+b).ofLp i:=by simpa [a,b] using (p i).le
    rw[Bd h1,Bd (h1.trans h2)];exact Fb h1 h2 2
   nlinarith [Bs x,Bs (a+b)]
  have f:‖x‖<R+√ d+1:=by
   have h3:=Tg a b;linarith
  simpa [C4,Bn] using f
 have c:(S.card:Z)≤volume (A6 (0:O d) (R+√ d+1)∩Yi d):=by
  calc
   (S.card:Z)=∑m∈S,volume (V m):=by simp[j]
   _ = volume (⋃ m∈S,V m):=(measure_biUnion_finset g fun m _=>Za _ 1).symm
   _ ≤ volume (A6 (0:O d) (R+√ d+1)∩Yi d):=Gd s
 rw[X4 hd (by positivity)] at c
 have u:ofReal (((R+√ d+1)/2)^d)*volume (A6 (0:O d) 1)≠⊤:=Fu Bo (measure_ball_lt_top.ne);have r:=Cv u c;rw[Ey,Dq,Be (by positivity)] at r
 exact r
def Y4 (m:ℕ) (t:J):J:=√ 2*sin (Av*(m:J)*t)
def Ye (m:ℕ) (t:J):J:=if m=0 then 1 else √ 2*cos (Av*(m:J)*t)
lemma Zt {k:ℤ} (hk:k≠0):∫ t in (0:J)..1,cos (Av*(k:J)*t)=0:=by
 have b:Av*(k:J)≠0:=mul_ne_zero Ix (Int.cast_ne_zero.mpr hk);have a:∀t∈Set.uIcc (0:J) 1,HasDerivAt (fun s=>sin (Av*(k:J)*s)/(Av*(k:J)))
  (cos (Av*(k:J)*t)) t:=by
  intro t _;have h1:HasDerivAt (fun s:J=>Av*(k:J)*s) (Av*(k:J)) t:=by simpa using (Gp t).const_mul (Av*(k:J))
  have h2:=(Nl (Av*(k:J)*t)).comp t h1;have h3:=h2.div_const (Av*(k:J));have h4:cos (Av*(k:J)*t)*(Av*(k:J))/(Av*(k:J))=cos (Av*(k:J)*t):=mul_div_cancel_right₀ _ b;rwa [h4] at h3
 have d:IntervalIntegrable (fun t=>cos (Av*(k:J)*t)) volume 0 1:=(Real.continuous_cos.comp (Ay continuous_id)).intervalIntegrable _ _;rw[intervalIntegral.integral_eq_sub_of_hasDerivAt a d];have c:sin (Av*(k:J))=0:=by rw[Fa];exact Real.sin_int_mul_pi k
 simp[c]
lemma X1 {m n:ℕ} (hm:1≤ m) (hn:1≤n):∫ t in Ioo (0:J) 1,Y4 m t*Y4 n t=if m=n then 1 else 0:=by
 rw[G2 Lq,<-intervalIntegral.integral_of_le Fl];have a:∀t:J,Y4 m t*Y4 n t=cos (Av*((m:ℤ)-(n:ℤ):ℤ)*t)-cos (Av*((m:ℤ)+(n:ℤ):ℤ)*t):=by
  intro t;dsimp only[Y4];have e:√ 2*√ 2=2:=Iz (by norm_num)
  have h1:√ 2*sin (Av*(m:J)*t)*(√ 2*sin (Av*(n:J)*t))=2*sin (Av*(m:J)*t)*sin (Av*(n:J)*t):=by
   calc
    √ 2*sin (Av*(m:J)*t)*(√ 2*sin (Av*(n:J)*t))=(√ 2*√ 2)*sin (Av*(m:J)*t)*sin (Av*(n:J)*t):=by ring
    _ = 2*sin (Av*(m:J)*t)*sin (Av*(n:J)*t):=by rw[e]
  rw[h1];have b:=Er (Av*(m:J)*t) (Av*(n:J)*t);have d:=Es (Av*(m:J)*t) (Av*(n:J)*t);have hA:Av*(m:J)*t-Av*(n:J)*t=Av*((m:ℤ)-(n:ℤ):ℤ)*t:=by push_cast;ring
  have hB:Av*(m:J)*t+Av*(n:J)*t=Av*((m:ℤ)+(n:ℤ):ℤ)*t:=by push_cast;ring
  rw[<- hA,<-hB,b,d];ring
 simp_rw[a];have g:IntervalIntegrable (fun t=>cos (Av*((m:ℤ)-(n:ℤ):ℤ)*t)) volume 0 1:=(Real.continuous_cos.comp (Ay continuous_id)).intervalIntegrable _ _;have f:IntervalIntegrable (fun t=>cos (Av*((m:ℤ)+(n:ℤ):ℤ)*t)) volume 0 1:=(Real.continuous_cos.comp (Ay continuous_id)).intervalIntegrable _ _;rw[intervalIntegral.integral_sub g f,Zt (show ((m:ℤ)+(n:ℤ))≠0 by omega),Lr]
 by_cases c:m=n
 · subst c;simp
 · rw[if_neg c]
   exact Zt (show ((m:ℤ)-(n:ℤ))≠0 by omega)
lemma X2 (m n:ℕ):∫ t in Ioo (0:J) 1,Ye m t*Ye n t=if m=n then 1 else 0:=by
 rw[G2 Lq,<-intervalIntegral.integral_of_le Fl];by_cases hm:m=0 <;> by_cases hn:n=0
 · subst hm;subst hn;simp[Ye]
 · subst hm
   have a:(fun t:J=>Ye 0 t*Ye n t)=fun t=>√ 2*cos (Av*((n:ℤ):J)*t):=by ext t;simp[Ye,hn]
   rw[a,intervalIntegral.integral_const_mul,Zt (show (n:ℤ)≠0 by omega),Dl,if_neg (Pj hn)]
 · subst hn
   have a:(fun t:J=>Ye m t*Ye 0 t)=fun t=>√ 2*cos (Av*((m:ℤ):J)*t):=by ext t;simp[Ye,hm]
   rw[a,intervalIntegral.integral_const_mul,Zt (show (m:ℤ)≠0 by omega),Dl,if_neg hm]
 · have b:∀t:J,Ye m t*Ye n t=cos (Av*((m:ℤ)-(n:ℤ):ℤ)*t)+cos (Av*((m:ℤ)+(n:ℤ):ℤ)*t):=by
    intro t;simp only[Ye,hm,hn,↓reduceIte];have f:√ 2*√ 2=2:=Iz (by norm_num)
    have h1:√ 2*cos (Av*(m:J)*t)*(√ 2*cos (Av*(n:J)*t))=2*cos (Av*(m:J)*t)*cos (Av*(n:J)*t):=by
     calc
      √ 2*cos (Av*(m:J)*t)*(√ 2*cos (Av*(n:J)*t))=(√ 2*√ 2)*cos (Av*(m:J)*t)*cos (Av*(n:J)*t):=by ring
      _ = 2*cos (Av*(m:J)*t)*cos (Av*(n:J)*t):=by rw[f]
    rw[h1];have c:=Er (Av*(m:J)*t) (Av*(n:J)*t);have e:=Es (Av*(m:J)*t) (Av*(n:J)*t);have hA:Av*(m:J)*t-Av*(n:J)*t=Av*((m:ℤ)-(n:ℤ):ℤ)*t:=by push_cast;ring
    have hB:Av*(m:J)*t+Av*(n:J)*t=Av*((m:ℤ)+(n:ℤ):ℤ)*t:=by push_cast;ring
    rw[<- hA,<-hB,c,e];ring
   simp_rw[b];have j:IntervalIntegrable (fun t=>cos (Av*((m:ℤ)-(n:ℤ):ℤ)*t)) volume 0 1:=(Real.continuous_cos.comp (Ay continuous_id)).intervalIntegrable _ _;have g:IntervalIntegrable (fun t=>cos (Av*((m:ℤ)+(n:ℤ):ℤ)*t)) volume 0 1:=(Real.continuous_cos.comp (Ay continuous_id)).intervalIntegrable _ _;rw[intervalIntegral.integral_add j g,Zt (show ((m:ℤ)+(n:ℤ))≠0 by omega),H7]
   by_cases d:m=n
   · subst d;simp
   · rw[if_neg d]
     exact Zt (show ((m:ℤ)-(n:ℤ))≠0 by omega)
lemma We {a L:J} (hL:0<L) (m:ℕ) {g g':J->J}
 (hg:∀t∈Icc a (a+L),HasDerivAt g (g' t) t)
 (p:Ai g (Icc a (a+L)))
 (f:Ai g' (Icc a (a+L))) :
 ∫ t in Ioo a (a+L),Y4 m ((t-a)/L)*g' t=-(Av*(m:J)/L)*∫ t in Ioo a (a+L),(√ 2*cos (Av*(m:J)*((t-a)/L)))*g t:=by
 have c:a≤a+L:=by linarith
 rw[G2 Lq,G2 Lq,<-intervalIntegral.integral_of_le c,<-intervalIntegral.integral_of_le c];let F:J->J:=fun t=>Y4 m ((t-a)/L)*g t
 have b:∀t∈Set.uIcc a (a+L),HasDerivAt F
  ((Av*(m:J)/L)*(√ 2*cos (Av*(m:J)*((t-a)/L)))*g t+Y4 m ((t-a)/L)*g' t) t:=by
  intro t ht;rw[Ha c] at ht;have k:HasDerivAt (fun s:J=>Av*(m:J)*((s-a)/L)) (Av*(m:J)/L) t:=by
   have h1:HasDerivAt (fun s:J=>(s-a)/L) (1/L) t:=by simpa using ((Gp t).sub_const a).div_const L
   have h2:=h1.const_mul (Av*(m:J));rwa [show Av*(m:J)*(1/L)=Av*(m:J)/L by ring] at h2
  have j:HasDerivAt (fun s:J=>Y4 m ((s-a)/L))
   ((Av*(m:J)/L)*(√ 2*cos (Av*(m:J)*((t-a)/L)))) t:=by
   have h1:=((Nl _).comp t k).const_mul (√ 2);rwa [show √ 2*(cos (Av*(m:J)*((t-a)/L))*(Av*(m:J)/L))=Av*(m:J)/L*(√ 2*cos (Av*(m:J)*((t-a)/L))) by ring] at h1
  exact j.mul (hg t ht)
 have n:IntervalIntegrable
  (fun t=>(Av*(m:J)/L)*(√ 2*cos (Av*(m:J)*((t-a)/L)))*g t)
  volume a (a+L):=by
  refine T7 ?_
  rw[Ha c];exact (((Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const L))).continuousOn.const_mul _).const_mul _).mul p
 have l:IntervalIntegrable (fun t=>Y4 m ((t-a)/L)*g' t) volume a (a+L):=by
  refine T7 ?_
  rw[Ha c];exact ((Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const L))).continuousOn.const_mul _).mul f
 have d:=intervalIntegral.integral_eq_sub_of_hasDerivAt b (n.add l);have r:F a=0:=by simp[F,Y4]
 have q:F (a+L)=0:=by
  dsimp only[F,Y4];rw[Hl,div_self hL.ne',F9,Fa Av (m:J),Real.sin_nat_mul_pi,Dl,I8]
 rw[r,q,Lr,intervalIntegral.integral_add n l] at d;have e:∫ t in a..(a+L),(Av*(m:J)/L)*(√ 2*cos (Av*(m:J)*((t-a)/L)))*g t=(Av*(m:J)/L)*∫ t in a..(a+L),(√ 2*cos (Av*(m:J)*((t-a)/L)))*g t:=by
  rw[<- intervalIntegral.integral_const_mul];congr 1;ext t;ring
 rw[e] at d;linarith
lemma Y8 {a L:J} (hL:0<L) (h:J->J):∫ t in Ioo a (a+L),h ((t-a)/L)=L*∫ s in Ioo (0:J) 1,h s:=by
 rw[G2 Lq,G2 Lq,<-intervalIntegral.integral_of_le (by linarith:a≤a+L),
  <- intervalIntegral.integral_of_le Fl]
 have b:(fun t:J=>h ((t-a)/L))=fun t=>h (L⁻¹*t+(-a/L)):=by ext t;congr 1;ring
 rw[b,intervalIntegral.integral_comp_mul_add h (N9 hL.ne')];have h1:L⁻¹*a+-a/L=0:=by field_simp [hL.ne'];ring
 have h2:L⁻¹*(a+L)+-a/L=1:=by field_simp [hL.ne'];ring
 rw[h1,h2,inv_inv,Bw]
lemma X3 {d:ℕ} (a:O d) {L:J} (hL:0<L)
 (f:Fin d->J->J) (_hf:∀i,Ah (f i)) :
 ∫ x in Zo a L,(∏i:Fin d,f i (x.ofLp i))=∏i:Fin d,∫ t in Ioo (a.ofLp i) (a.ofLp i+L),f i t:=by
 let e:=(MeasurableEquiv.toLp 2 (Fin d->J)).symm
 have l:MeasurePreserving e volume volume:=Cb (Fin d);let c:Set (Fin d->J):=Set.univ.pi fun i=>Ico (a.ofLp i) (a.ofLp i+L)
 have k:Aj c:=Dg fun _=>Fd;have b:Zo a L=e ⁻¹' c:=by ext x;simp[Zo,box,c,e]
 have j:MeasurePreserving e (o (Zo a L)) ((volume:Measure (Fin d->J)).restrict c):=by rw[b];exact l.restrict_preimage k
 have g:(volume:Measure (Fin d->J)).restrict c=Measure.pi fun i:Fin d=>(volume:Measure J).restrict (Ico (a.ofLp i) (a.ofLp i+L)):=by
  symm
  refine Ed fun s hs=>?_
  rw[Ds (Dg hs)];dsimp only[c];rw[<- Set.pi_inter_distrib];change (Measure.pi fun _:Fin d=>(volume:Measure J)) _ = _;rw[Hj];refine F4 rfl fun i _=>?_;rw[Ds (hs i)]
 have m:∫ x in Zo a L,(∏i:Fin d,f i (x.ofLp i))=∫ y in c,(∏i:Fin d,f i (y i)) ∂(volume:Measure (Fin d->J)):=j.integral_comp e.measurableEmbedding (fun y:Fin d->J=>∏i:Fin d,f i (y i));rw[m,g,integral_fintype_prod_eq_prod (μ:=fun i:Fin d=>o (Ico (a.ofLp i) (a.ofLp i+L))) f];refine F4 rfl fun i _=>?_;exact G2 Ioo_ae_eq_Ico.symm
lemma Yd {n:ℕ} (a:O (n+1)) {L:J} (hL:0<L)
 (k:Fin (n+1)) {F:O (n+1)->J} (hF:Ag F (Zo a L) volume) :
 ∫ x in Zo a L,F x=∫ y in Set.univ.pi (fun j:Fin n=>Ico (a.ofLp (k.succAbove j)) (a.ofLp (k.succAbove j)+L)),(∫ t in Ioo (a.ofLp k) (a.ofLp k+L),F (A5 (k.insertNth t y))) ∂(volume:Measure (Fin n->J)):=by
 let e:=(MeasurableEquiv.toLp 2 (Fin (n+1)->J)).symm
 have u:MeasurePreserving e volume volume:=Cb (Fin (n+1));let f:Set (Fin (n+1)->J):=Set.univ.pi fun i=>Ico (a.ofLp i) (a.ofLp i+L)
 have q:Aj f:=Dg fun _=>Fd;have l:Zo a L=e ⁻¹' f:=by ext x;simp[Zo,box,f,e]
 have g:MeasurePreserving e (o (Zo a L)) ((volume:Measure (Fin (n+1)->J)).restrict f):=by rw[l];exact u.restrict_preimage q
 have h1:∫ x in Zo a L,F x=∫ z in f,F (A5 z) ∂(volume:Measure (Fin (n+1)->J)):=g.integral_comp e.measurableEmbedding (fun z=>F (A5 z));rw[h1];let φ:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>J) k).symm
 have s:MeasurePreserving φ (volume.prod volume) (volume:Measure (Fin (n+1)->J)):=(Fp (fun _:Fin (n+1)=>J) k).symm;let Ik:Set J:=Ico (a.ofLp k) (a.ofLp k+L)
 let b:Set (Fin n->J):=Set.univ.pi fun j:Fin n=>Ico (a.ofLp (k.succAbove j)) (a.ofLp (k.succAbove j)+L)
 have r:φ ⁻¹' f=Ik ×ˢ b:=by
  ext ⟨t,y⟩
  simp only[T9,Set.mem_prod,f,Ik,b,Set.mem_univ_pi,φ,MeasurableEquiv.piFinSuccAbove_symm_apply];constructor
  · intro h
    refine⟨by simpa using h k,fun j=>by simpa using h (k.succAbove j)⟩
  · rintro ⟨ht,hy⟩ i
    by_cases v:i=k
    · subst v;simpa using ht
    · obtain⟨j,rfl⟩:=Dz v
      simpa [Bx] using hy j
 have c:MeasurePreserving φ ((o Ik).prod (o b))
  ((volume:Measure (Fin (n+1)->J)).restrict f):=by
  rw[Measure.prod_restrict,<-r];exact s.restrict_preimage q
 have m:Af (fun z=>F (A5 z)) ((volume:Measure (Fin (n+1)->J)).restrict f):=(g.integrable_comp_emb e.measurableEmbedding).mp hF;have d:Af (fun p:J × (Fin n->J)=>F (A5 (k.insertNth p.1 p.2)))
  ((o Ik).prod (o b)) :=
  (c.integrable_comp_emb φ.measurableEmbedding).mpr m
 rw[<- c.integral_comp φ.measurableEmbedding (fun z=>F (A5 z))];change ∫ p:J × (Fin n->J),F (A5 (k.insertNth p.1 p.2))
  ∂((o Ik).prod (o b))=_
 rw[integral_prod_symm _ d];refine Da (Dg fun _=>Fd) fun y _=>?_;exact G2 Ioo_ae_eq_Ico.symm
def Zi {d:ℕ} (Q:DyadicCube d) (m:Fin d->ℕ) (x:O d):J:=Q.S.indicator (fun y=>Q.s^(-(d:J)/2)*∏i:Fin d,Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s)) x
def Zx {d:ℕ} (Q:DyadicCube d) (m:Fin d->ℕ) (x:O d):O d:=Q.S.indicator (fun y=>A5 fun k:Fin d=>Q.s^(-(d:J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((y.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s)) x
lemma Wl {d:ℕ} (hd:1≤d) {Ω:Set (O d)}
 (Q:DyadicCube d) (hQ:Q.S⊆Ω) (m:Fin d->ℕ) :
 A9 Ω (Zi Q m,Zx Q m):=by
 obtain⟨n,rfl⟩:∃n,d=n+1:=⟨d-1,by omega⟩
 have u:0<Q.s:=Q.p;have l:Aj Q.S:=Q.ms;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>u.le);have f:Ah (fun y:O (n+1)=>Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s)):=Ay (continuous_finset_prod _ fun i _=>Ay (Real.continuous_sin.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const Q.s))));have g:Ah (fun y:O (n+1)=>A5 fun k:Fin (n+1)=>Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((y.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s)):=(EuclideanSpace.equiv (Fin (n+1)) J).symm.continuous.comp (continuous_pi fun k=>((Ay (Ay (Real.continuous_cos.comp (Ay (((EuclideanSpace.proj (𝕜:=J) k).continuous.sub Az).div_const Q.s))))).mul (continuous_finset_prod _ fun i _=>Ay (Real.continuous_sin.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const Q.s))))));have h0:Ae (Zi Q m) 2 (o Ω):=by
  have h1:Ae (Zi Q m) 2 volume:=by
   refine (Cr l).mpr ?_
   obtain⟨C,hC⟩:=(Bh (0:O (n+1)) R).exists_bound_of_continuousOn f.continuousOn;haveI:IsFiniteMeasure (o Q.S):=⟨by rw[C8];exact (Zh Q).2⟩
   exact L8 f.aestronglyMeasurable.restrict C
    (Gk l fun x hx=>hC x (hR hx))
  exact h1.restrict Ω
 have h2:Ae (Zx Q m) 2 (o Ω):=by
  have h1:Ae (Zx Q m) 2 volume:=by
   refine (Cr l).mpr ?_
   obtain⟨C,hC⟩:=(Bh (0:O (n+1)) R).exists_bound_of_continuousOn g.continuousOn;haveI:IsFiniteMeasure (o Q.S):=⟨by rw[C8];exact (Zh Q).2⟩
   exact L8 g.aestronglyMeasurable.restrict C
    (Gk l fun x hx=>hC x (hR hx))
  exact h1.restrict Ω
 refine⟨h0,h2,fun φ hφ _ _ k=>?_⟩
 have hc:∫ x in Ω,Zi Q m x*fderiv J φ x (A4 k 1)=∫ x in Q.S,(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ x (A4 k 1):=by
  rw[<- Cf l];have h1:∫ x in Ω,Zi Q m x*fderiv J φ x (A4 k 1)=∫ x in Ω,Q.S.indicator (fun y=>(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ y (A4 k 1)) x:=by
   congr 1;ext x;dsimp only[Zi]
   by_cases hx:x∈Q.S <;> simp[hx]
  rw[h1,F8 l,Set.inter_eq_right.mpr hQ,Cf l]
 have hb:∫ x in Ω,(Zx Q m x).ofLp k*φ x=∫ x in Q.S,(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((x.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*φ x:=by
  rw[<- Cf l];have h1:∫ x in Ω,(Zx Q m x).ofLp k*φ x=∫ x in Ω,Q.S.indicator (fun y=>(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((y.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((y.ofLp i-Q.c.ofLp i)/Q.s))*φ y) x:=by
   congr 1;ext x;dsimp only[Zx]
   by_cases hx:x∈Q.S <;> simp[hx]
  rw[h1,F8 l,Set.inter_eq_right.mpr hQ,Cf l]
 rw[hc,hb];have z:Ah (fun x:O (n+1)=>fderiv J φ x (A4 k 1)):=(hφ.continuous_fderiv (by simp)).clm_apply Az
 have h8:Ag (fun x:O (n+1)=>(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ x (A4 k 1)) Q.S volume:=(f.mul z).continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR;have h7:Ag (fun x:O (n+1)=>(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((x.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*φ x) Q.S volume:=(((EuclideanSpace.proj (𝕜:=J) k).continuous.comp g).mul hφ.continuous).continuousOn.integrableOn_compact
  (Bh 0 R) |>.mono_set hR
 change ∫ x in Zo Q.c Q.s,(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ x (A4 k 1)=-(∫ x in Zo Q.c Q.s,(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*((x.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*φ x);rw[Yd Q.c u k h8,Yd Q.c u k h7,<-Eo];refine Da (Dg fun _=>Fd) fun y _=>?_;let b:J->O (n+1):=fun t=>A5 (k.insertNth t y)
 have w:Ah b:=by
  refine (EuclideanSpace.equiv (Fin (n+1)) J).symm.continuous.comp (continuous_pi fun i=>?_)
  by_cases h6:i=k
  · subst h6
    have hh:(fun t:J=>(i.insertNth (α:=fun _=>J) t y) i)=fun t=>t:=by ext t;simp[Cm]
    change Ah (fun t:J=>(i.insertNth (α:=fun _=>J) t y) i);rw[hh];exact continuous_id'
  · obtain⟨j,rfl⟩:=Dz h6
    simpa [Bx] using Az
 have v:∀t:J,HasDerivAt (fun s=>φ (b s)) (fderiv J φ (b t) (A4 k 1)) t:=by
  intro t;have ha:HasDerivAt b (A4 k (1:J)) t:=by
   have hf:∀s:J,b s=b 0+s•A4 k (1:J):=by
    intro s;ext i;simp only[b,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];by_cases h6:i=k
    · subst h6;simp[Cm]
    · obtain⟨j,rfl⟩:=Dz h6
      simp[Bx,O0]
   have h1:HasDerivAt (fun s:J=>b 0+s•A4 k (1:J))
    (A4 k (1:J)) t:=by
    simpa using ((Gp t).smul_const (A4 k (1:J))).const_add (b 0)
   exact h1.congr_of_eventuallyEq (B4 hf)
  have he:=(hφ.differentiable (by simp) (b t)).hasFDerivAt
  exact he.comp_hasDerivAt t ha
 have q:∀t:J,∏i:Fin (n+1),Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s)=Y4 (m k) ((t-Q.c.ofLp k)/Q.s)*∏i∈Ar k,Y4 (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s):=by
  intro t;rw[<- Ia Ad _ (Bj k)];have r:(b t).ofLp k=t:=by simp[b,Cm]
  rw[r];congr 1;refine F4 rfl fun i hi=>?_;have h9:i≠k:=(Finset.mem_erase.mp hi).1;obtain⟨j,rfl⟩:=Dz h9;simp[b,Bx]
 let e:J:=Q.s^(-((n+1:ℕ):J)/2)*∏i∈Ar k,Y4 (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s)
 have h4:∀t:J,(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ (b t) (A4 k 1)=e*(Y4 (m k) ((t-Q.c.ofLp k)/Q.s)*fderiv J φ (b t) (A4 k 1)):=by intro t;rw[q t];dsimp only[e];ring
 have h3:∀t:J,(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*(((b t).ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s))*φ (b t)=e*((Av*(m k:J)/Q.s)*((√ 2*cos (Av*(m k:J)*((t-Q.c.ofLp k)/Q.s)))*φ (b t))):=by
  intro t;have r:(b t).ofLp k=t:=by simp[b,Cm]
  have h5:∏i∈Ar k,Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s)=∏i∈Ar k,Y4 (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s):=by
   refine F4 rfl fun i hi=>?_
   have h9:i≠k:=(Finset.mem_erase.mp hi).1;obtain⟨j,rfl⟩:=Dz h9;simp[b,Bx]
  rw[r,h5];dsimp only[e];ring
 change ∫ t in Ioo (Q.c.ofLp k) (Q.c.ofLp k+Q.s),(Q.s^(-((n+1:ℕ):J)/2)*∏i:Fin (n+1),Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s))*fderiv J φ (b t) (A4 k 1)=-(∫ t in Ioo (Q.c.ofLp k) (Q.c.ofLp k+Q.s),(Q.s^(-((n+1:ℕ):J)/2)*(Av*(m k:J)/Q.s)*(√ 2*cos (Av*(m k:J)*(((b t).ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s))*φ (b t));simp_rw[h4,h3,integral_const_mul];have hg:=We (a:=Q.c.ofLp k) u (m k) (fun t _=>v t)
  (hφ.continuous.comp w).continuousOn (z.comp w).continuousOn
 rw[hg];ring
lemma Yp {d:ℕ} (Q:DyadicCube d) (m₁ m₂:Fin d->ℕ)
 (j:∀i,1≤ m₁ i) (g:∀i,1≤ m₂ i) :
 ∫ x in Q.S,Zi Q m₁ x*Zi Q m₂ x=if m₁=m₂ then 1 else 0:=by
 have a:0<Q.s:=Q.p;let f:Fin d->J->J:=fun i t=>Y4 (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Y4 (m₂ i) ((t-Q.c.ofLp i)/Q.s)
 have b:∫ x in Q.S,Zi Q m₁ x*Zi Q m₂ x=(Q.s^(-(d:J)/2))^2*∫ x in Zo Q.c Q.s,(∏i:Fin d,f i (x.ofLp i)):=by
  rw[<- integral_const_mul];refine Da Q.ms fun x hx=>?_;dsimp only[Zi,f];rw[Ba hx,Ba hx,Dn];ring
 rw[b,X3 Q.c a f (fun i=>(Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _)))).mul (Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _)))))];have m:∀i:Fin d,∫ t in Ioo (Q.c.ofLp i) (Q.c.ofLp i+Q.s),f i t=Q.s*(if m₁ i=m₂ i then 1 else 0):=fun i=>by
  dsimp only[f];rw[Y8 a (fun s=>Y4 (m₁ i) s*Y4 (m₂ i) s),X1 (j i) (g i)]
 simp_rw[m,Dn,Hg,Dm,Di];have l:(Q.s^(-(d:J)/2))^2*Q.s^d=1:=by
  rw[<- Bu,<-Bu,<-C7 a.le,<-H4 a];have n:-(d:J)/2*(2:ℕ)+(d:J)=0:=by push_cast;ring
  rw[n,Ho]
 rw[<- Cy,l,Fi];by_cases k:m₁=m₂
 · subst k;simp
 · rw[if_neg k]
   have q:∃i,m₁ i≠m₂ i:=by by_contra e;push_neg at e;exact k (funext e)
   obtain⟨i,hi⟩:=q;exact Hm (Bj i) (by simp[hi])
lemma Wm {d:ℕ} (Q:DyadicCube d) (m₁ m₂:Fin d->ℕ)
 (g:∀i,1≤ m₁ i) (e:∀i,1≤ m₂ i) :
 ∫ x in Q.S,inner J (Zx Q m₁ x) (Zx Q m₂ x)=if m₁=m₂ then (Av/Q.s)^2*∑k:Fin d,((m₁ k:J)^2) else 0:=by
 have a:0<Q.s:=Q.p;have b:∀x∈Q.S,inner J (Zx Q m₁ x) (Zx Q m₂ x)=∑k:Fin d,(Zx Q m₁ x).ofLp k*(Zx Q m₂ x).ofLp k:=fun x _=>by
  rw[F2];simp[dotProduct,Fa]
 rw[Da Q.ms b];obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>a.le);have q:∀k:Fin d,Ag (fun x=>(Zx Q m₁ x).ofLp k*(Zx Q m₂ x).ofLp k) Q.S volume:=by
  intro k;have hc:Ah (fun y:O d=>(Q.s^(-(d:J)/2)*(Av*(m₁ k:J)/Q.s)*(√ 2*cos (Av*(m₁ k:J)*((y.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m₁ i) ((y.ofLp i-Q.c.ofLp i)/Q.s))*(Q.s^(-(d:J)/2)*(Av*(m₂ k:J)/Q.s)*(√ 2*cos (Av*(m₂ k:J)*((y.ofLp k-Q.c.ofLp k)/Q.s)))*∏i∈Ar k,Y4 (m₂ i) ((y.ofLp i-Q.c.ofLp i)/Q.s))):=by
   refine E3 ?_ ?_
   · exact (Ay (Ay (Real.continuous_cos.comp (Ay (((EuclideanSpace.proj (𝕜:=J) k).continuous.sub Az).div_const _))))).mul
      (continuous_finset_prod _ fun i _=>Ay (Real.continuous_sin.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const _))))
   · exact (Ay (Ay (Real.continuous_cos.comp (Ay (((EuclideanSpace.proj (𝕜:=J) k).continuous.sub Az).div_const _))))).mul
      (continuous_finset_prod _ fun i _=>Ay (Real.continuous_sin.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const _))))
  refine (hc.continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR).congr_fun ?_ Q.ms
  intro x hx;simp[Zx,DyadicCube.S,Zo,hx]
 rw[Dc _ fun k _=>q k];have n:∀k:Fin d,∫ x in Q.S,(Zx Q m₁ x).ofLp k*(Zx Q m₂ x).ofLp k=if m₁=m₂ then (Av/Q.s)^2*((m₁ k:J)^2) else 0:=by
  intro k;let f:Fin d->J->J:=fun i t=>if i=k then Ye (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Ye (m₂ i) ((t-Q.c.ofLp i)/Q.s)
   else Y4 (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Y4 (m₂ i) ((t-Q.c.ofLp i)/Q.s)
  have m:∫ x in Q.S,(Zx Q m₁ x).ofLp k*(Zx Q m₂ x).ofLp k=((Q.s^(-(d:J)/2))^2*(Av*(m₁ k:J)/Q.s)*(Av*(m₂ k:J)/Q.s))*∫ x in Zo Q.c Q.s,(∏i:Fin d,f i (x.ofLp i)):=by
   rw[<- integral_const_mul];refine Da Q.ms fun x hx=>?_;dsimp only[Zx];rw[Ba hx,Ba hx];have u:∏i:Fin d,f i (x.ofLp i)=(√ 2*cos (Av*(m₁ k:J)*((x.ofLp k-Q.c.ofLp k)/Q.s)))*(√ 2*cos (Av*(m₂ k:J)*((x.ofLp k-Q.c.ofLp k)/Q.s)))*((∏i∈Ar k,Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*(∏i∈Ar k,Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))):=by
    rw[<- Ia Ad _ (Bj k),<-Dn];congr 1
    · dsimp only[f];rw[if_pos rfl]
      have h1:m₁ k≠0:=by have:=g k;omega
      have h2:m₂ k≠0:=by have:=e k;omega
      simp[Ye,h1,h2]
    · refine F4 rfl fun i hi=>?_
      dsimp only[f];rw[if_neg (Finset.mem_erase.mp hi).1]
   rw[u];ring
  have h0:∀i,Ah (f i):=fun i=>by
   dsimp only[f];split_ifs
   · have h1:m₁ i≠0:=by have:=g i;omega
     have h2:m₂ i≠0:=by have:=e i;omega
     simp only[Ye,h1,h2,↓reduceIte];exact (Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _)))).mul
      (Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _))))
   · exact (Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _)))).mul
      (Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _))))
  rw[m,X3 Q.c a f h0];have z:∀i:Fin d,∫ t in Ioo (Q.c.ofLp i) (Q.c.ofLp i+Q.s),f i t=Q.s*(if m₁ i=m₂ i then 1 else 0):=fun i=>by
   by_cases w:i=k
   · simp only[f,w,↓reduceIte]
     rw[Y8 a (fun s=>Ye (m₁ k) s*Ye (m₂ k) s),X2]
   · simp only[f,w,↓reduceIte]
     rw[Y8 a (fun s=>Y4 (m₁ i) s*Y4 (m₂ i) s),X1 (g i) (e i)]
  simp_rw[z,Dn,Hg,Dm,Di];have v:(Q.s^(-(d:J)/2))^2*Q.s^d=1:=by
   rw[<- Bu,<-Bu,<-C7 a.le,<-H4 a];have h3:-(d:J)/2*(2:ℕ)+(d:J)=0:=by push_cast;ring
   rw[h3,Ho]
  by_cases l:m₁=m₂
  · subst l;simp only[↓reduceIte,Finset.prod_const_one,F9]
    have hr:(Q.s^(-(d:J)/2))^2*(Av*(m₁ k:J)/Q.s)*(Av*(m₁ k:J)/Q.s)*Q.s^d=((Q.s^(-(d:J)/2))^2*Q.s^d)*((Av/Q.s)^2*(m₁ k:J)^2):=by ring
    rw[hr,v,Fi]
  · rw[if_neg l]
    have h5:∃i,m₁ i≠m₂ i:=by by_contra r;push_neg at r;exact l (funext r)
    obtain⟨i,hi⟩:=h5;have h4:(∏j:Fin d,if m₁ j=m₂ j then (1:J) else 0)=0:=Hm (Bj i) (by simp[hi])
    rw[h4,Dl,Dl]
 simp_rw[n];by_cases l:m₁=m₂
 · subst l;simp[D1]
 · simp[l]
theorem Wt {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {V:O d->J} {p:J} (hp:(d:J)/2≤p)
 (g8:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (gy:Ae V (ofReal p) (volume.restrict Ω))
 {M:ℕ} (Q:Fin M->DyadicCube d) (c:Fin M->J)
 (h9:∀j,(Q j).S⊆Ω)
 (hf:Ao fun j₁ j₂=>Disjoint (Q j₁).S (Q j₂).S)
 (h8:∀j,0<c j)
 (wo:∀ᵐ x ∂(volume.restrict Ω),∑j:Fin M,(Q j).S.indicator (fun _=>c j) x≤V x) :
 let h4:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)^(1/(d:J))
 ∀ ε:J,0<ε->∀ᶠ k:ℕ in atTop,h4-ε≤((k:J)+1)^(1/(d:J))*A8 Ω V (k+1):=by
 intro h4 ε hε;by_cases wm:h4≤0
 · refine B4 fun k=>?_
   have wy:0≤((k:J)+1)^(1/(d:J))*A8 Ω V (k+1):=mul_nonneg (by positivity) (Zp _ _ _)
   linarith
 push_neg at wm;obtain⟨wq,g2,hz⟩:=Y5 hd hΩ;have q8:(3:J)≤(d:J):=by exact_mod_cast hd
 have gc:(0:J)<(d:J):=by linarith
 have gl:0<(volume (A6 (0:O d) 1)).toReal:=by
  haveI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  have wz:volume (A6 (0:O d) 1)≠0:=(Gx volume (0:O d) zero_lt_one).ne';exact Mf wz measure_ball_lt_top.ne
 let n:J:=max (h4/2) (h4-ε/2)
 have he:0<n:=lt_of_lt_of_le (Gz wm) (C9 _ _);have gh:n<h4:=max_lt (half_lt_self wm) (by linarith)
 have ws:h4-ε≤n:=Ip (by linarith) (le_max_right _ _)
 let α:Fin M->J:=fun j=>(Q j).s*√ (c j)/Av
 have wt:∀j,0<α j:=fun j=>by dsimp only[α];have:=(Q j).p;have:=h8 j;positivity
 let Rj:ℕ->Fin M->J:=fun k j=>let t:=n/((k:J)+1)^(1/(d:J))
  (Q j).s/Av*√ (max (c j/t^2-1) 0)
 have hv:∀j:Fin M,Tendsto (fun k:ℕ=>((Rj k j-√ d)/2)^d/((k:J)+1))
  atTop (𝓝 ((c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d)):=by
  intro j;have w1:∀k:ℕ,(((k:J)+1)^(1/(d:J)))^d=(k:J)+1:=fun k=>by rw[<- Bu,<-C7 (by positivity),F7 gc.ne',F6]
  have w0:Tendsto (fun k:ℕ=>(Rj k j-√ d)/(((k:J)+1)^(1/(d:J))))
   atTop (𝓝 (α j/n)):=by
   have h1:Tendsto (fun k:ℕ=>1/(((k:J)+1)^(1/(d:J)))) atTop (𝓝 0):=by
    have gt:Tendsto (fun k:ℕ=>((k:J)+1)^(1/(d:J))) atTop atTop:=(tendsto_rpow_atTop (by positivity:(0:J)<1/(d:J))).comp
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop gt
   have h2:Tendsto (fun k:ℕ=>c j/n^2-1/(((k:J)+1)^(1/(d:J)))^2)
    atTop (𝓝 (c j/n^2)):=by
    have qh:Tendsto (fun k:ℕ=>(1/(((k:J)+1)^(1/(d:J))))^2) atTop (𝓝 0):=by simpa using h1.pow 2
    have ww:Tendsto (fun k:ℕ=>1/(((k:J)+1)^(1/(d:J)))^2) atTop (𝓝 0):=qh.congr fun k=>by ring
    simpa using tendsto_const_nhds.sub ww
   have h3:Tendsto (fun k:ℕ=>√ (max (c j/n^2-1/(((k:J)+1)^(1/(d:J)))^2) 0))
    atTop (𝓝 (√ (c j)/n)):=by
    have wc:Tendsto (fun k:ℕ=>max (c j/n^2-1/(((k:J)+1)^(1/(d:J)))^2) 0)
     atTop (𝓝 (max (c j/n^2) 0)):=h2.max tendsto_const_nhds
    have w2:max (c j/n^2) 0=c j/n^2:=Gq (by have:=h8 j;positivity)
    rw[w2] at wc;have gf:√ (c j/n^2)=√ (c j)/n:=by rw[Real.sqrt_div (h8 j).le,G4 he.le]
    rw[<- gf];exact (Real.continuous_sqrt.tendsto _).comp wc
   have wg:Tendsto (fun k:ℕ=>(Q j).s/Av*√ (max (c j/n^2-1/(((k:J)+1)^(1/(d:J)))^2) 0)-√ d*(1/(((k:J)+1)^(1/(d:J)))))
    atTop (𝓝 (α j/n)):=by
    have q2:(Q j).s/Av*(√ (c j)/n)-√ d*0=α j/n:=by dsimp only[α];ring
    rw[<- q2];exact (tendsto_const_nhds.mul h3).sub (tendsto_const_nhds.mul h1)
   refine wg.congr fun k=>?_
   have wh:0<((k:J)+1)^(1/(d:J)):=by positivity
   dsimp only[Rj];have go:(c j/(n/((k:J)+1)^(1/(d:J)))^2-1)=(((k:J)+1)^(1/(d:J)))^2*(c j/n^2-1/(((k:J)+1)^(1/(d:J)))^2):=by field_simp [he.ne',wh.ne']
   rw[go,<-Dl ((((k:J)+1)^(1/(d:J)))^2),<-mul_max_of_nonneg _ _ (Bl _),Dl,Ln (Bl _),G4 wh.le];field_simp [wh.ne']
  have hs:=(w0.div_const 2).pow d;have gs:(α j/n/2)^d=(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d:=by
   dsimp only[α];have qm:(√ (c j))^d=(c j)^((d:J)/2):=by
    rw[D8,<-Bu,<-C7 (h8 j).le];congr 1;ring
   rw[Lk,Lk,Lk,G0,qm,G0];field_simp [Ix,he.ne']
  rw[gs] at hs;refine hs.congr fun k=>?_;have h1:(Rj k j-√ d)/((k:J)+1)^(1/(d:J))/2=((Rj k j-√ d)/2)/((k:J)+1)^(1/(d:J)):=by ring
  rw[h1,Lk,w1 k]
 have g3:Tendsto (fun k:ℕ=>(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j-√ d)/2)^d/((k:J)+1))
  atTop (𝓝 ((h4/n)^d)):=by
  have gg:(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d=(h4/n)^d:=by
   have w5:h4^d=(volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d:=by
    dsimp only[h4];have gj:0≤(volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d:=mul_nonneg (div_nonneg gl.le (by positivity))
     (Cl fun j _=>mul_nonneg (Bc (h8 j).le _) (F3 (Q j).p.le _))
    rw[<- Bu,<-C7 gj,F7 gc.ne',F6]
   rw[Lk,w5];have h1:∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d=(∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)/(2*Av)^d/n^d:=by rw[Ie,Ie]
   rw[h1];ring
  rw[<- gg];exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _=>hv j)
 have q5:1<(h4/n)^d:=by
  have h1:1<h4/n:=(M9 he).mpr gh;exact one_lt_pow₀ h1 (by omega)
 have gv:∀ᶠ k:ℕ in atTop,1<(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j-√ d)/2)^d/((k:J)+1):=g3.eventually (Ev q5);have w4:∀ᶠ k:ℕ in atTop,∀j:Fin M,√ d≤Rj k j:=by
  have wj:∀j:Fin M,∀ᶠ k:ℕ in atTop,√ d≤Rj k j:=fun j=>by
   have gt:Tendsto (fun k:ℕ=>Rj k j) atTop atTop:=by
    have h1:Tendsto (fun k:ℕ=>((Rj k j-√ d)/2)^d/((k:J)+1)) atTop
     (𝓝 ((c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d)):=hv j
    have hu:0<(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d:=by have:=(Q j).p;have:=h8 j;positivity
    rw[Filter.tendsto_atTop];intro B;let B':=max B (2*√ d)+1
    have hB':√ d<B'-√ d:=by dsimp only[B'];linarith [le_max_right B (2*√ d)]
    have qa:0<(B'-√ d)/2:=by linarith [Cd d]
    have q7:=h1.eventually (Ev (half_lt_self hu));have q6:∀ᶠ k:ℕ in atTop,((B'-√ d)/2)^d<((c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d/2)*((k:J)+1):=by
     set coeff:=(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/n^d/2
     have g0:0<coeff:=Gz hu;obtain⟨N,hN⟩:=Hi (((B'-√ d)/2)^d/coeff);refine Filter.eventually_atTop.mpr ⟨N,fun k hk=>?_⟩;have hk':(N:J)≤(k:J):=by exact_mod_cast hk
     have h1:((B'-√ d)/2)^d/coeff<(k:J)+1:=by linarith
     exact (Lt g0).mp h1 |> fun h=>by linarith
    filter_upwards [q7,q6] with k hk1 hk2
    have q1:((B'-√ d)/2)^d<((Rj k j-√ d)/2)^d:=by
     have hr:(0:J)<(k:J)+1:=by positivity
     have hm:=(N7 hr).mp hk1;linarith
    have qe:B'≤Rj k j:=by
     by_contra qi;push_neg at qi
     have qd:0≤Rj k j:=by dsimp only[Rj];have:=(Q j).p;positivity
     have gw : |(Rj k j-√ d)/2|≤(B'-√ d)/2:=by rw[Em];constructor <;> linarith
     have wx:((Rj k j-√ d)/2)^d≤((B'-√ d)/2)^d:=by
      calc
       ((Rj k j-√ d)/2)^d≤|((Rj k j-√ d)/2)^d|:=N8 _
       _ = |(Rj k j-√ d)/2|^d:=abs_pow _ d
       _ ≤ ((B'-√ d)/2)^d:=Fb (C6 _) gw d
     linarith
    linarith [C9 B (2*√ d)]
   exact gt.eventually (E7 _)
  exact Filter.eventually_all.mpr wj
 filter_upwards [gv,w4] with k hk_gt1 hk_Rj
 let t:J:=n/((k:J)+1)^(1/(d:J))
 have ga:0<t:=by dsimp only[t];positivity
 let Sj:∀j:Fin M,Finset (Fin d->Fin (Nat.floor (Rj k j)+1)):=fun j=>Finset.univ.filter fun m=>(∀i,1≤(m i).1)/\∑i:Fin d,((m i).1:J)^2≤(Rj k j)^2
 have gi:k+1≤∑j:Fin M,(Sj j).card:=by
  have wf:((k:J)+1)<∑j:Fin M,((Sj j).card:J):=by
   have h1:∀j:Fin M,((Rj k j-√ d)/2)^d*(volume (A6 (0:O d) 1)).toReal≤((Sj j).card:J):=fun j=>Qe (by omega) (hk_Rj j)
   have wv:=C5 fun j (_:j∈Ad)=>h1 j;rw[<- Ge,Fa] at wv;have hr:(0:J)<(k:J)+1:=by positivity
   have q0:=(lt_mul_iff_one_lt_left hr).mpr hk_gt1;have h7:((volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j-√ d)/2)^d/((k:J)+1))*((k:J)+1)=(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j-√ d)/2)^d:=by rw[<- Ie];field_simp [hr.ne']
   rw[h7] at q0;linarith
  have wl:((k+1:ℕ):J)<((∑j:Fin M,(Sj j).card:ℕ):J):=by push_cast;exact wf
  exact le_of_lt (Nat.cast_lt.mp wl)
 let hq:Finset (Σ j:Fin M,(Fin d->ℕ)):=Finset.univ.sigma fun j=>(Sj j).image fun m i=>(m i).1
 have g7:k+1≤hq.card:=by
  rw[Finset.card_sigma];refine gi.trans (C5 fun j _=>?_);rw[Te];intro m₁ m₂ wi;ext i;exact Pm wi i
 obtain⟨qb,gk,g1⟩:=Finset.exists_subset_card_eq g7;let e:Fin (k+1) ≃ qb:=(Fintype.equivFinOfCardEq (by simp[g1])).symm
 let u:Fin (k+1)->Ab d:=fun a=>let jm:=(e a).1
  (Zi (Q jm.1) jm.2,Zx (Q jm.1) jm.2)
 have gz:∀a:Fin (k+1),(e a).1∈hq:=fun a=>gk (e a).2;have g:∀a:Fin (k+1),(∀i,1≤(e a).1.2 i)/\∑i:Fin d,(((e a).1.2 i:J)^2)≤(Rj k (e a).1.1)^2:=by
  intro a;have wb:=gz a;simp only[hq,Finset.mem_sigma,Bj,Tu,Finset.mem_image] at wb;obtain⟨m,hm,wi⟩:=wb;rw[<- wi];exact (Finset.mem_filter.mp hm).2
 have h5:∀a,A9 Ω (u a):=fun a=>Wl (by omega) (Q (e a).1.1) (h9 _) (e a).1.2
 have g6:(Yk Ω V (k+1)).Nonempty:=by
  refine⟨wq*(lpNorm V (ofReal p) (o Ω))^((1:J)/2),mul_nonneg g2.le (Bc (Zm _ _ _) _),0,Nat.zero_lt_succ k,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun w hw=>?_⟩
  simpa using (hz V p hp g8 gy w hw).2
 have we:t≤A8 Ω V (k+1):=by
  refine Xc g6 u h5 ?_ ?_
  ·
   intro coef wk;have wa:(lpNorm (∑a:Fin (k+1),coef a•u a).1 2 (o Ω))^2=∑a:Fin (k+1),(coef a)^2:=by
    have gn:A9 Ω (∑a:Fin (k+1),coef a•u a):=by
     have:(∑a:Fin (k+1),coef a•u a)∈Zv Ω:=Pt _ fun a _=>Pb _ _ (h5 a)
     exact this
    have wd:=gn.1;rw[Z0 wd.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
    simp only[Bg];have h6:Af (fun x=>((∑a:Fin (k+1),coef a•u a).1 x)^2) (o Ω):=by simpa [Bb,Hu] using wd.integrable_sq
    have hb:(∫⁻ x in Ω,‖(∑a:Fin (k+1),coef a•u a).1 x‖ₑ^(2:J))=ofReal (∫ x in Ω,((∑a:Fin (k+1),coef a•u a).1 x)^2):=by
     rw[Bm h6 (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
      Cq,Bb,Hu]
    have v:0≤∫ x in Ω,((∑a:Fin (k+1),coef a•u a).1 x)^2:=Gj fun _=>Bl _;rw[hb,B0 v (by positivity),
     Be (Bc v _),<-Bu,
     <- C7 v,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
    have g5:∀x:O d,((∑a:Fin (k+1),coef a•u a).1 x)^2=∑i:Fin (k+1),∑j:Fin (k+1),(coef i*coef j)*((u i).1 x*(u j).1 x):=by
     intro x;have gu:(∑a:Fin (k+1),coef a•u a).1 x=∑a:Fin (k+1),coef a*(u a).1 x:=by simp[Et,H6,Ct,Bw]
     rw[gu,sq,Ge];refine Br rfl fun i _=>?_;rw[D1];refine Br rfl fun j _=>by ring
    simp_rw[g5];have z:∀i j:Fin (k+1),Af (fun x=>(coef i*coef j)*((u i).1 x*(u j).1 x)) (o Ω):=fun i j=>((h5 i).1.integrable_mul (h5 j).1).const_mul _;rw[Dc _ fun i _=>Gm _ fun j _=>z i j];refine Br rfl fun i _=>?_;rw[Dc _ fun j _=>z i j];have hj:∀j:Fin (k+1),∫ x in Ω,(coef i*coef j)*((u i).1 x*(u j).1 x)=if j=i then (coef i)^2 else 0:=by
     intro j;rw[integral_const_mul];by_cases hn:j=i
     · subst hn;rw[if_pos rfl]
       have h1:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in (Q (e j).1.1).S,Zi (Q (e j).1.1) (e j).1.2 x*Zi (Q (e j).1.1) (e j).1.2 x:=by
        have ha:=h9 (e j).1.1;have hm:=(Q (e j).1.1).ms;rw[<- Cf hm];have h7:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in Ω,(Q (e j).1.1).S.indicator (fun y=>Zi (Q (e j).1.1) (e j).1.2 y*Zi (Q (e j).1.1) (e j).1.2 y) x:=by
         congr 1;ext x;dsimp only[u,Zi]
         by_cases hx:x∈(Q (e j).1.1).S <;> simp[hx]
        rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
       rw[h1,Yp _ _ _ (g j).1 (g j).1,if_pos rfl];ring
     · rw[if_neg hn]
       have h0:∫ x in Ω,(u i).1 x*(u j).1 x=0:=by
        by_cases q:(e i).1.1=(e j).1.1
        · have hl:(e i).1.2≠(e j).1.2:=fun hm=>hn (e.injective (Mp (Eh q.symm (by simp[hm]))))
          have ha:=h9 (e i).1.1;have hm:=(Q (e i).1.1).ms;have h1:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in (Q (e i).1.1).S,Zi (Q (e i).1.1) (e i).1.2 x*Zi (Q (e i).1.1) (e j).1.2 x:=by
           rw[<- Cf hm];have h7:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in Ω,(Q (e i).1.1).S.indicator (fun y=>Zi (Q (e i).1.1) (e i).1.2 y*Zi (Q (e i).1.1) (e j).1.2 y) x:=by
            congr 1;ext x;dsimp only[u,Zi];rw[<- q]
            by_cases hx:x∈(Q (e i).1.1).S <;> simp[hx]
           rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
          rw[h1,Yp _ _ _ (g i).1 (g j).1,if_neg hl]
        · have ho:=hf q
          have hg:∀x,(u i).1 x*(u j).1 x=0:=fun x=>by
           dsimp only[u,Zi];by_cases hh:x∈(Q (e i).1.1).S
           · rw[B6 (Set.disjoint_left.mp ho hh),Dl]
           · rw[B6 hh,I8]
          simp[hg]
       rw[h0,Dl]
    simp only[hj,Dw,Bj,↓reduceIte]
   have wr:0<∑a:Fin (k+1),(coef a)^2:=by
    have ql:∃a,coef a≠0:=by by_contra h;push_neg at h;exact wk (funext h)
    obtain⟨a,q4⟩:=ql;exact lt_of_lt_of_le (sq_pos_of_ne_zero q4)
     (Gu (f:=fun i=>(coef i)^2) (fun _ _=>Bl _) (Bj a))
   unfold sobolevNorm;rw[wa];exact Real.sqrt_pos.mpr (by linarith [Bl (lpNorm (∑a:Fin (k+1),coef a•u a).2 2 (o Ω))])
  ·
   intro coef;let w:Ab d:=∑a:Fin (k+1),coef a•u a
   have hi:A9 Ω w:=by
    have:w∈Zv Ω:=Pt _ fun a _=>Pb _ _ (h5 a)
    exact this
   have gq:(sobolevNorm Ω w)^2=∑a:Fin (k+1),(coef a)^2*(1+(Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2)):=by
    have w9:(lpNorm w.1 2 (o Ω))^2=∑a:Fin (k+1),(coef a)^2:=by
     rw[Z0 hi.1.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
     simp only[Bg];have h6:Af (fun x=>(w.1 x)^2) (o Ω):=by simpa [Bb,Hu] using hi.1.integrable_sq
     have hb:(∫⁻ x in Ω,‖w.1 x‖ₑ^(2:J))=ofReal (∫ x in Ω,(w.1 x)^2):=by
      rw[Bm h6 (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
       Cq,Bb,Hu]
     have v:0≤∫ x in Ω,(w.1 x)^2:=Gj fun _=>Bl _;rw[hb,B0 v (by positivity),
      Be (Bc v _),<-Bu,
      <- C7 v,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
     have g5:∀x:O d,(w.1 x)^2=∑i:Fin (k+1),∑j:Fin (k+1),(coef i*coef j)*((u i).1 x*(u j).1 x):=by
      intro x;have gu:w.1 x=∑a:Fin (k+1),coef a*(u a).1 x:=by simp[w,Et,H6,Ct,Bw]
      rw[gu,sq,Ge];refine Br rfl fun i _=>?_;rw[D1];refine Br rfl fun j _=>by ring
     simp_rw[g5];have z:∀i j:Fin (k+1),Af (fun x=>(coef i*coef j)*((u i).1 x*(u j).1 x)) (o Ω):=fun i j=>((h5 i).1.integrable_mul (h5 j).1).const_mul _;rw[Dc _ fun i _=>Gm _ fun j _=>z i j];refine Br rfl fun i _=>?_;rw[Dc _ fun j _=>z i j];have hj:∀j:Fin (k+1),∫ x in Ω,(coef i*coef j)*((u i).1 x*(u j).1 x)=if j=i then (coef i)^2 else 0:=by
      intro j;rw[integral_const_mul];by_cases hn:j=i
      · subst hn;rw[if_pos rfl]
        have ha:=h9 (e j).1.1;have hm:=(Q (e j).1.1).ms;have h1:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in (Q (e j).1.1).S,Zi (Q (e j).1.1) (e j).1.2 x*Zi (Q (e j).1.1) (e j).1.2 x:=by
         rw[<- Cf hm];have h7:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in Ω,(Q (e j).1.1).S.indicator (fun y=>Zi (Q (e j).1.1) (e j).1.2 y*Zi (Q (e j).1.1) (e j).1.2 y) x:=by congr 1;ext x;dsimp only[u,Zi];by_cases hx:x∈(Q (e j).1.1).S <;> simp[hx]
         rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
        rw[h1,Yp _ _ _ (g j).1 (g j).1,if_pos rfl];ring
      · rw[if_neg hn]
        have h0:∫ x in Ω,(u i).1 x*(u j).1 x=0:=by
         by_cases q:(e i).1.1=(e j).1.1
         · have hl:(e i).1.2≠(e j).1.2:=fun hm=>hn (e.injective (Mp (Eh q.symm (by simp[hm]))))
           have ha:=h9 (e i).1.1;have hm:=(Q (e i).1.1).ms;have h1:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in (Q (e i).1.1).S,Zi (Q (e i).1.1) (e i).1.2 x*Zi (Q (e i).1.1) (e j).1.2 x:=by
            rw[<- Cf hm];have h7:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in Ω,(Q (e i).1.1).S.indicator (fun y=>Zi (Q (e i).1.1) (e i).1.2 y*Zi (Q (e i).1.1) (e j).1.2 y) x:=by
             congr 1;ext x;dsimp only[u,Zi];rw[<- q]
             by_cases hx:x∈(Q (e i).1.1).S <;> simp[hx]
            rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
           rw[h1,Yp _ _ _ (g i).1 (g j).1,if_neg hl]
         · have ho:=hf q
           have hg:∀x,(u i).1 x*(u j).1 x=0:=fun x=>by
            dsimp only[u,Zi];by_cases hh:x∈(Q (e i).1.1).S
            · rw[B6 (Set.disjoint_left.mp ho hh),Dl]
            · rw[B6 hh,I8]
           simp[hg]
        rw[h0,Dl]
     simp only[hj,Dw,Bj,↓reduceIte]
    have w8:(lpNorm w.2 2 (o Ω))^2=∑a:Fin (k+1),(coef a)^2*((Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2)):=by
     rw[Z0 hi.2.1.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
     simp only[Bg];have h6:Af (fun x=>‖w.2 x‖^2) (o Ω):=hi.2.1.norm.integrable_sq;have hb:(∫⁻ x in Ω,‖w.2 x‖ₑ^(2:J))=ofReal (∫ x in Ω,‖w.2 x‖^2):=by
      rw[Bm h6 (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
       Cq]
     have v:0≤∫ x in Ω,‖w.2 x‖^2:=Gj fun _=>Bl _;rw[hb,B0 v (by positivity),
      Be (Bc v _),<-Bu,
      <- C7 v,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
     have g5:∀x:O d,‖w.2 x‖^2=∑i:Fin (k+1),∑j:Fin (k+1),(coef i*coef j)*inner J ((u i).2 x) ((u j).2 x):=by
      intro x;have qk:w.2 x=∑a:Fin (k+1),coef a•(u a).2 x:=by simp[w,Prod.snd_sum,H6,Ct]
      rw[qk,<-Mg,sum_inner];refine Br rfl fun i _=>?_;rw[inner_sum];refine Br rfl fun j _=>by rw[Oo,real_inner_smul_right];ring
     simp_rw[g5];have z:∀i j:Fin (k+1),Af (fun x=>(coef i*coef j)*inner J ((u i).2 x) ((u j).2 x)) (o Ω):=fun i j=>by
      have h1:Af (fun x=>‖(u i).2 x‖*‖(u j).2 x‖) (o Ω):=(h5 i).2.1.norm.integrable_mul (h5 j).2.1.norm;refine (h1.const_mul |coef i*coef j|).mono'
       (((h5 i).2.1.aestronglyMeasurable.inner (h5 j).2.1.aestronglyMeasurable).const_mul _)
       (B4 fun x=>?_)
      rw[Bb,Fw];exact B5 (La _ _) (C6 _)
     rw[Dc _ fun i _=>Gm _ fun j _=>z i j];refine Br rfl fun i _=>?_;rw[Dc _ fun j _=>z i j];have hj:∀j:Fin (k+1),∫ x in Ω,(coef i*coef j)*inner J ((u i).2 x) ((u j).2 x)=if j=i then (coef i)^2*((Av/(Q (e i).1.1).s)^2*∑l:Fin d,(((e i).1.2 l:J)^2)) else 0:=by
      intro j;rw[integral_const_mul];by_cases hn:j=i
      · subst hn;rw[if_pos rfl]
        have ha:=h9 (e j).1.1;have hm:=(Q (e j).1.1).ms;have h1:∫ x in Ω,inner J ((u j).2 x) ((u j).2 x)=∫ x in (Q (e j).1.1).S,inner J (Zx (Q (e j).1.1) (e j).1.2 x) (Zx (Q (e j).1.1) (e j).1.2 x):=by
         rw[<- Cf hm];have h7:∫ x in Ω,inner J ((u j).2 x) ((u j).2 x)=∫ x in Ω,(Q (e j).1.1).S.indicator (fun y=>inner J (Zx (Q (e j).1.1) (e j).1.2 y) (Zx (Q (e j).1.1) (e j).1.2 y)) x:=by congr 1;ext x;dsimp only[u,Zx];by_cases hx:x∈(Q (e j).1.1).S <;> simp[hx]
         rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
        rw[h1,Wm _ _ _ (g j).1 (g j).1,if_pos rfl];ring
      · rw[if_neg hn]
        have h0:∫ x in Ω,inner J ((u i).2 x) ((u j).2 x)=0:=by
         by_cases q:(e i).1.1=(e j).1.1
         · have hl:(e i).1.2≠(e j).1.2:=fun hm=>hn (e.injective (Mp (Eh q.symm (by simp[hm]))))
           have ha:=h9 (e i).1.1;have hm:=(Q (e i).1.1).ms;have h1:∫ x in Ω,inner J ((u i).2 x) ((u j).2 x)=∫ x in (Q (e i).1.1).S,inner J (Zx (Q (e i).1.1) (e i).1.2 x) (Zx (Q (e i).1.1) (e j).1.2 x):=by
            rw[<- Cf hm];have h7:∫ x in Ω,inner J ((u i).2 x) ((u j).2 x)=∫ x in Ω,(Q (e i).1.1).S.indicator (fun y=>inner J (Zx (Q (e i).1.1) (e i).1.2 y) (Zx (Q (e i).1.1) (e j).1.2 y)) x:=by
             congr 1;ext x;dsimp only[u,Zx];rw[<- q]
             by_cases hx:x∈(Q (e i).1.1).S <;> simp[hx]
            rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
           rw[h1,Wm _ _ _ (g i).1 (g j).1,if_neg hl]
         · have ho:=hf q
           have hg:∀x,inner J ((u i).2 x) ((u j).2 x)=0:=fun x=>by
            dsimp only[u,Zx];by_cases hh:x∈(Q (e i).1.1).S
            · rw[B6 (Set.disjoint_left.mp ho hh),inner_zero_right]
            · rw[B6 hh,inner_zero_left]
           simp[hg]
        rw[h0,Dl]
     simp only[hj,Dw,Bj,↓reduceIte]
    unfold sobolevNorm;rw[Cs (Hx (Bl _) (Bl _)),w9,w8,<-Gg];refine Br rfl fun a _=>by ring
   have gr:∑a:Fin (k+1),c (e a).1.1*(coef a)^2≤(lpNorm (multiply V w) 2 (o Ω))^2:=by
    have gb:Ae (multiply V w) 2 (o Ω):=(hz V p hp g8 gy w hi).1;rw[Z0 gb.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
    simp only[Bg];have h6:Af (fun x=>(multiply V w x)^2) (o Ω):=by simpa [Bb,Hu] using gb.integrable_sq
    have hb:(∫⁻ x in Ω,‖multiply V w x‖ₑ^(2:J))=ofReal (∫ x in Ω,(multiply V w x)^2):=by
     rw[Bm h6 (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
      Cq,Bb,Hu]
    have v:0≤∫ x in Ω,(multiply V w x)^2:=Gj fun _=>Bl _;rw[hb,B0 v (by positivity),
     Be (Bc v _),<-Bu,
     <- C7 v,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
    let hc:O d->J:=fun x=>∑j:Fin M,(Q j).S.indicator (fun _=>c j) x
    have hy:∀ᵐ x ∂(o Ω),hc x*(w.1 x)^2≤(multiply V w x)^2:=by
     filter_upwards [g8,wo] with x qn hge
     dsimp only[multiply,hc];rw[G0,Cs qn];exact Bi hge (Bl _)
    have g4:Af (fun x=>hc x*(w.1 x)^2) (o Ω):=by
     have q9:∃C0:J,0≤C0/\∀x,|hc x|≤C0:=by
      refine⟨∑j:Fin M,c j,Cl fun j _=>(h8 j).le,fun x=>?_⟩
      have wy:0≤hc x:=Cl fun j _=>Gt (fun _ _=>(h8 j).le) x;rw[D9 wy];exact C5 fun j _=>by by_cases hx:x∈(Q j).S <;> simp[hx,(h8 j).le]
     obtain⟨C0,qg,qo⟩:=q9;have gm:Af (fun x=>(w.1 x)^2) (o Ω):=by simpa [Bb,Hu] using hi.1.integrable_sq
     have wn:Measurable hc:=N3 _ fun j _=>measurable_const.indicator (Q j).ms;refine (gm.const_mul C0).mono'
      (wn.aestronglyMeasurable.mul (hi.1.aestronglyMeasurable.pow 2))
      (B4 fun x=>?_)
     rw[Bb,Fw,D9 (Bl (w.1 x))];exact Bi (qo x) (Bl _)
    have ge:∫ x in Ω,hc x*(w.1 x)^2=∑a:Fin (k+1),c (e a).1.1*(coef a)^2:=by
     have g5:∀x:O d,hc x*(w.1 x)^2=∑i:Fin (k+1),∑j:Fin (k+1),(c (e i).1.1*coef i*coef j)*((u i).1 x*(u j).1 x):=by
      intro x;have gu:w.1 x=∑a:Fin (k+1),coef a*(u a).1 x:=by simp[w,Et,H6,Ct,Bw]
      have gp:(w.1 x)^2=∑i:Fin (k+1),∑j:Fin (k+1),(coef i*coef j)*((u i).1 x*(u j).1 x):=by
       rw[gu,sq,Ge];refine Br rfl fun i _=>?_;rw[D1];refine Br rfl fun j _=>by ring
      rw[gp,D1];refine Br rfl fun i _=>?_;rw[D1];refine Br rfl fun j _=>?_;by_cases hh:x∈(Q (e i).1.1).S
      · have gx:hc x=c (e i).1.1:=by
         dsimp only[hc];rw[Fe (e i).1.1]
         · exact Ba hh _
         · intro b _ hne
           exact B6 (Set.disjoint_left.mp (hf hne.symm) hh) _
         · intro h;exact absurd (Bj _) h
        rw[gx];ring
      · have wu:(u i).1 x=0:=by
         show Zi (Q (e i).1.1) (e i).1.2 x=0
         exact B6 hh _
        rw[wu];ring
     simp_rw[g5];have z:∀i j:Fin (k+1),Af (fun x=>(c (e i).1.1*coef i*coef j)*((u i).1 x*(u j).1 x)) (o Ω):=fun i j=>((h5 i).1.integrable_mul (h5 j).1).const_mul _;rw[Dc _ fun i _=>Gm _ fun j _=>z i j];refine Br rfl fun i _=>?_;rw[Dc _ fun j _=>z i j];have hj:∀j:Fin (k+1),∫ x in Ω,(c (e i).1.1*coef i*coef j)*((u i).1 x*(u j).1 x)=if j=i then c (e i).1.1*(coef i)^2 else 0:=by
      intro j;rw[integral_const_mul];by_cases hn:j=i
      · subst hn;rw[if_pos rfl]
        have ha:=h9 (e j).1.1;have hm:=(Q (e j).1.1).ms;have h1:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in (Q (e j).1.1).S,Zi (Q (e j).1.1) (e j).1.2 x*Zi (Q (e j).1.1) (e j).1.2 x:=by
         rw[<- Cf hm];have h7:∫ x in Ω,(u j).1 x*(u j).1 x=∫ x in Ω,(Q (e j).1.1).S.indicator (fun y=>Zi (Q (e j).1.1) (e j).1.2 y*Zi (Q (e j).1.1) (e j).1.2 y) x:=by congr 1;ext x;dsimp only[u,Zi];by_cases hx:x∈(Q (e j).1.1).S <;> simp[hx]
         rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
        rw[h1,Yp _ _ _ (g j).1 (g j).1,if_pos rfl];ring
      · rw[if_neg hn]
        have h0:∫ x in Ω,(u i).1 x*(u j).1 x=0:=by
         by_cases q:(e i).1.1=(e j).1.1
         · have hl:(e i).1.2≠(e j).1.2:=fun hm=>hn (e.injective (Mp (Eh q.symm (by simp[hm]))))
           have ha:=h9 (e i).1.1;have hm:=(Q (e i).1.1).ms;have h1:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in (Q (e i).1.1).S,Zi (Q (e i).1.1) (e i).1.2 x*Zi (Q (e i).1.1) (e j).1.2 x:=by
            rw[<- Cf hm];have h7:∫ x in Ω,(u i).1 x*(u j).1 x=∫ x in Ω,(Q (e i).1.1).S.indicator (fun y=>Zi (Q (e i).1.1) (e i).1.2 y*Zi (Q (e i).1.1) (e j).1.2 y) x:=by
             congr 1;ext x;dsimp only[u,Zi];rw[<- q]
             by_cases hx:x∈(Q (e i).1.1).S <;> simp[hx]
            rw[h7,F8 hm,Set.inter_eq_right.mpr ha,Cf hm]
           rw[h1,Yp _ _ _ (g i).1 (g j).1,if_neg hl]
         · have ho:=hf q
           have hg:∀x,(u i).1 x*(u j).1 x=0:=fun x=>by
            dsimp only[u,Zi];by_cases hh:x∈(Q (e i).1.1).S
            · rw[B6 (Set.disjoint_left.mp ho hh),Dl]
            · rw[B6 hh,I8]
           simp[hg]
        rw[h0,Dl]
     simp only[hj,Dw,Bj,↓reduceIte]
    rw[<- ge];exact integral_mono_ae g4 h6 hy
   have gd:∀a:Fin (k+1),t^2*(1+(Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2))≤c (e a).1.1:=by
    intro a;have w6:=(g a).2;have wp:=(Q (e a).1.1).p;have w7:√ d≤Rj k (e a).1.1:=hk_Rj (e a).1.1;have qf:0<Rj k (e a).1.1:=lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) w7
    have ht:0<c (e a).1.1/t^2-1:=by
     by_contra q3;push_neg at q3
     have h0:Rj k (e a).1.1=0:=by dsimp only[Rj];rw[max_eq_right q3,Mb,Dl]
     linarith
    have g9:(Rj k (e a).1.1)^2=((Q (e a).1.1).s/Av)^2*(c (e a).1.1/t^2-1):=by dsimp only[Rj];rw[G0,Gq ht.le,Cs ht.le]
    have h1:(Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2)≤c (e a).1.1/t^2-1:=by
     calc
      (Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2)≤(Av/(Q (e a).1.1).s)^2*(Rj k (e a).1.1)^2:=B5 w6 (Bl _)
      _ = c (e a).1.1/t^2-1:=by rw[g9];field_simp [Ix,wp.ne']
    have h2:1+(Av/(Q (e a).1.1).s)^2*∑i:Fin d,(((e a).1.2 i:J)^2)≤c (e a).1.1/t^2:=by linarith
    have h3:=B5 h2 (Bl t);rwa [mul_div_cancel₀ _ (Eb ga).ne'] at h3
   have qc:(t*sobolevNorm Ω w)^2≤(lpNorm (multiply V w) 2 (o Ω))^2:=by
    rw[G0,gq,D1];refine (C5 fun a _=>?_).trans gr;have h1:=B5 (gd a) (Bl (coef a));linarith
   nlinarith [mul_nonneg ga.le (W6 Ω w),Zm (multiply V w) 2 (o Ω)]
 have w3:=B5 we (by positivity:0≤((k:J)+1)^(1/(d:J)))
 have qj:((k:J)+1)^(1/(d:J))*t=n:=by dsimp only[t];field_simp [(show 0<((k:J)+1)^(1/(d:J)) by positivity).ne']
 rw[qj] at w3;linarith
def Z1 {d:ℕ} (Q:DyadicCube d) (m:Fin d->ℕ) (x:O d):J:=Q.s^(-(d:J)/2)*∏i:Fin d,Ye (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s)
def Zs {d:ℕ} (Q:DyadicCube d) (k:Fin d) (m:Fin d->ℕ) (x:O d):J:=Q.s^(-(d:J)/2)*∏i:Fin d,if i=k then Y4 (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s)
 else Ye (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s)
lemma Zd {d:ℕ} (Q:DyadicCube d) (m:Fin d->ℕ):Ah (Z1 Q m):=by
 refine Ay (continuous_finset_prod _ fun i _=>?_)
 by_cases hm:m i=0
 · simp only[Ye,hm,↓reduceIte];exact Az
 · simp only[Ye,hm,↓reduceIte]
   exact Ay (Real.continuous_cos.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const Q.s)))
lemma Xo {d:ℕ} (Q:DyadicCube d) (k:Fin d) (m:Fin d->ℕ):Ah (Zs Q k m):=by
 refine Ay (continuous_finset_prod _ fun i _=>?_)
 by_cases a:i=k
 · subst a;simp only[↓reduceIte,Y4]
   exact Ay (Real.continuous_sin.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const Q.s)))
 · simp only[a,↓reduceIte]
   by_cases hm:m i=0
   · simp only[Ye,hm,↓reduceIte];exact Az
   · simp only[Ye,hm,↓reduceIte]
     exact Ay (Real.continuous_cos.comp (Ay (((EuclideanSpace.proj (𝕜:=J) i).continuous.sub Az).div_const Q.s)))
lemma Yq {d:ℕ} (Q:DyadicCube d) (m₁ m₂:Fin d->ℕ):∫ x in Q.S,Z1 Q m₁ x*Z1 Q m₂ x=if m₁=m₂ then 1 else 0:=by
 have a:0<Q.s:=Q.p;let f:Fin d->J->J:=fun i t=>Ye (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Ye (m₂ i) ((t-Q.c.ofLp i)/Q.s)
 have b:∫ x in Q.S,Z1 Q m₁ x*Z1 Q m₂ x=(Q.s^(-(d:J)/2))^2*∫ x in Zo Q.c Q.s,(∏i:Fin d,f i (x.ofLp i)):=by
  rw[<- integral_const_mul];refine Da Q.ms fun x _=>?_;dsimp only[Z1,f];rw[Dn];ring
 have l:∀i,Ah (f i):=fun i=>by
  dsimp only[f];refine E3 ?_ ?_
  · by_cases h:m₁ i=0 <;> simp only[Ye,h,↓reduceIte]
    · exact Az
    · exact Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _)))
  · by_cases h:m₂ i=0 <;> simp only[Ye,h,↓reduceIte]
    · exact Az
    · exact Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _)))
 rw[b,X3 Q.c a f l];have k:∀i:Fin d,∫ t in Ioo (Q.c.ofLp i) (Q.c.ofLp i+Q.s),f i t=Q.s*(if m₁ i=m₂ i then 1 else 0):=fun i=>by
  dsimp only[f];rw[Y8 a (fun s=>Ye (m₁ i) s*Ye (m₂ i) s),X2]
 simp_rw[k,Dn,Hg,Dm,Di];have j:(Q.s^(-(d:J)/2))^2*Q.s^d=1:=by
  rw[<- Bu,<-Bu,<-C7 a.le,<-H4 a];have m:-(d:J)/2*(2:ℕ)+(d:J)=0:=by push_cast;ring
  rw[m,Ho]
 rw[<- Cy,j,Fi];by_cases g:m₁=m₂
 · subst g;simp
 · rw[if_neg g]
   have n:∃i,m₁ i≠m₂ i:=by by_contra e;push_neg at e;exact g (funext e)
   obtain⟨i,hi⟩:=n;exact Hm (Bj i) (by simp[hi])
lemma Qg {d:ℕ} (Q:DyadicCube d) (k:Fin d) (m₁ m₂:Fin d->ℕ)
 (l:1≤ m₁ k) (j:1≤ m₂ k) :
 ∫ x in Q.S,Zs Q k m₁ x*Zs Q k m₂ x=if m₁=m₂ then 1 else 0:=by
 have a:0<Q.s:=Q.p;let f:Fin d->J->J:=fun i t=>if i=k then Y4 (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Y4 (m₂ i) ((t-Q.c.ofLp i)/Q.s)
  else Ye (m₁ i) ((t-Q.c.ofLp i)/Q.s)*Ye (m₂ i) ((t-Q.c.ofLp i)/Q.s)
 have e:∫ x in Q.S,Zs Q k m₁ x*Zs Q k m₂ x=(Q.s^(-(d:J)/2))^2*∫ x in Zo Q.c Q.s,(∏i:Fin d,f i (x.ofLp i)):=by
  rw[<- integral_const_mul];refine Da Q.ms fun x _=>?_;dsimp only[Zs,f];have q:(∏i:Fin d,if i=k then Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*(∏i:Fin d,if i=k then Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))=∏i:Fin d,if i=k then Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)*Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)
   else Ye (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)*Ye (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s):=by
   rw[<- Dn];refine F4 rfl fun i _=>by split_ifs <;> rfl
  calc
   Q.s^(-(d:J)/2)*(∏i,if i=k then Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*(Q.s^(-(d:J)/2)*∏i,if i=k then Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))=(Q.s^(-(d:J)/2))^2*((∏i,if i=k then Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))*(∏i,if i=k then Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s) else Ye (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s))):=by ring
   _ = (Q.s^(-(d:J)/2))^2*∏i,if i=k then Y4 (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)*Y4 (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)
    else Ye (m₁ i) ((x.ofLp i-Q.c.ofLp i)/Q.s)*Ye (m₂ i) ((x.ofLp i-Q.c.ofLp i)/Q.s):=by rw[q]
 have u:∀i,Ah (f i):=fun i=>by
  by_cases b:i=k
  · simp only[f,b,↓reduceIte,Y4]
    exact (Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _)))).mul
     (Ay (Real.continuous_sin.comp (Ay ((continuous_id.sub Az).div_const _))))
  · simp only[f,b,↓reduceIte]
    refine E3 ?_ ?_
    · by_cases h:m₁ i=0 <;> simp only[Ye,h,↓reduceIte]
      · exact Az
      · exact Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _)))
    · by_cases h:m₂ i=0 <;> simp only[Ye,h,↓reduceIte]
      · exact Az
      · exact Ay (Real.continuous_cos.comp (Ay ((continuous_id.sub Az).div_const _)))
 rw[e,X3 Q.c a f u];have r:∀i:Fin d,∫ t in Ioo (Q.c.ofLp i) (Q.c.ofLp i+Q.s),f i t=Q.s*(if m₁ i=m₂ i then 1 else 0):=fun i=>by
  by_cases b:i=k
  · subst b;simp only[f,↓reduceIte]
    rw[Y8 a (fun s=>Y4 (m₁ i) s*Y4 (m₂ i) s),X1 l j]
  · simp only[f,b,↓reduceIte]
    rw[Y8 a (fun s=>Ye (m₁ i) s*Ye (m₂ i) s),X2]
 simp_rw[r,Dn,Hg,Dm,Di];have n:(Q.s^(-(d:J)/2))^2*Q.s^d=1:=by
  rw[<- Bu,<-Bu,<-C7 a.le,<-H4 a];have v:-(d:J)/2*(2:ℕ)+(d:J)=0:=by push_cast;ring
  rw[v,Ho]
 rw[<- Cy,n,Fi];by_cases m:m₁=m₂
 · subst m;simp
 · rw[if_neg m]
   have w:∃i,m₁ i≠m₂ i:=by by_contra g;push_neg at g;exact m (funext g)
   obtain⟨i,hi⟩:=w;exact Hm (Bj i) (by simp[hi])
lemma Qs {d:ℕ} (hd:1≤d) (Q:DyadicCube d) (k:Fin d) (m:Fin d->ℕ)
 (hmk:1≤ m k) {u:O d->J} (hu:Ak u) :
 (Av*(m k:J)/Q.s)*∫ x in Q.S,u x*Z1 Q m x=-(∫ x in Q.S,fderiv J u x (A4 k 1)*Zs Q k m x):=by
 obtain⟨n,rfl⟩:∃n,d=n+1:=⟨d-1,by omega⟩
 have l:0<Q.s:=Q.p;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>l.le);have w:Ah (fun x:O (n+1)=>fderiv J u x (A4 k 1)):=(hu.continuous_fderiv (by simp)).clm_apply Az
 have h5:Ag (fun x=>u x*Z1 Q m x) (Zo Q.c Q.s) volume:=(hu.continuous.mul (Zd Q m)).continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR;have h4:Ag (fun x=>fderiv J u x (A4 k 1)*Zs Q k m x)
  (Zo Q.c Q.s) volume :=
  (w.mul (Xo Q k m)).continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR
 change (Av*(m k:J)/Q.s)*∫ x in Zo Q.c Q.s,u x*Z1 Q m x=-(∫ x in Zo Q.c Q.s,fderiv J u x (A4 k 1)*Zs Q k m x);rw[Yd Q.c l k h5,Yd Q.c l k h4,<-integral_const_mul,<-Eo];refine Da (Dg fun _=>Fd) fun y _=>?_;let b:J->O (n+1):=fun t=>A5 (k.insertNth t y)
 have r:Ah b:=by
  refine (EuclideanSpace.equiv (Fin (n+1)) J).symm.continuous.comp (continuous_pi fun i=>?_)
  by_cases v:i=k
  · subst v
    have ha:(fun t:J=>(i.insertNth (α:=fun _=>J) t y) i)=fun t=>t:=by ext t;simp[Cm]
    change Ah (fun t:J=>(i.insertNth (α:=fun _=>J) t y) i);rw[ha];exact continuous_id'
  · obtain⟨j,rfl⟩:=Dz v
    simpa [Bx] using Az
 have q:∀t:J,HasDerivAt (fun s=>u (b s)) (fderiv J u (b t) (A4 k 1)) t:=by
  intro t;have h3:HasDerivAt b (A4 k (1:J)) t:=by
   have h7:∀s:J,b s=b 0+s•A4 k (1:J):=by
    intro s;ext i;simp only[b,D2,Cg,Pi.add_apply,Ct,Bv,D5,Bw];by_cases v:i=k
    · subst v;simp[Cm]
    · obtain⟨j,rfl⟩:=Dz v
      simp[Bx,O0]
   have h1:HasDerivAt (fun s:J=>b 0+s•A4 k (1:J))
    (A4 k (1:J)) t:=by
    simpa using ((Gp t).smul_const (A4 k (1:J))).const_add (b 0)
   exact h1.congr_of_eventuallyEq (B4 h7)
  exact ((hu.differentiable (by simp) (b t)).hasFDerivAt).comp_hasDerivAt t h3
 let e:J:=Q.s^(-((n+1:ℕ):J)/2)*∏i∈Ar k,Ye (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s)
 have z:m k≠0:=by omega
 have h2:∀t:J,u (b t)*Z1 Q m (b t)=e*((√ 2*cos (Av*(m k:J)*((t-Q.c.ofLp k)/Q.s)))*u (b t)):=by
  intro t;dsimp only[Z1];rw[<- Ia Ad _ (Bj k)];have g:(b t).ofLp k=t:=by simp[b,Cm]
  have f:∏i∈Ar k,Ye (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s)=∏i∈Ar k,Ye (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s):=by
   refine F4 rfl fun i hi=>?_
   obtain⟨j,rfl⟩:=Dz (Finset.mem_erase.mp hi).1;simp[b,Bx]
  have h6:Ye (m k) ((t-Q.c.ofLp k)/Q.s)=√ 2*cos (Av*(m k:J)*((t-Q.c.ofLp k)/Q.s)):=by simp[Ye,z]
  rw[g,f,h6];dsimp only[e];ring
 have h0:∀t:J,fderiv J u (b t) (A4 k 1)*Zs Q k m (b t)=e*(Y4 (m k) ((t-Q.c.ofLp k)/Q.s)*fderiv J u (b t) (A4 k 1)):=by
  intro t;dsimp only[Zs];rw[<- Ia Ad _ (Bj k),if_pos rfl];have g:(b t).ofLp k=t:=by simp[b,Cm]
  have f:∏i∈Ar k,(if i=k then Y4 (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s)
   else Ye (m i) (((b t).ofLp i-Q.c.ofLp i)/Q.s)) =
   ∏i∈Ar k,Ye (m i) (((b 0).ofLp i-Q.c.ofLp i)/Q.s):=by
   refine F4 rfl fun i hi=>?_
   have h8:=(Finset.mem_erase.mp hi).1;rw[if_neg h8];obtain⟨j,rfl⟩:=Dz h8;simp[b,Bx]
  rw[g,f];dsimp only[e];ring
 change (Av*(m k:J)/Q.s)*∫ t in Ioo (Q.c.ofLp k) (Q.c.ofLp k+Q.s),u (b t)*Z1 Q m (b t)=-(∫ t in Ioo (Q.c.ofLp k) (Q.c.ofLp k+Q.s),fderiv J u (b t) (A4 k 1)*Zs Q k m (b t));simp_rw[h2,h0,integral_const_mul];have h9:=We (a:=Q.c.ofLp k) l (m k) (fun t _=>q t)
  (hu.continuous.comp r).continuousOn (w.comp r).continuousOn
 rw[h9];ring
lemma Xu {d:ℕ} (Q:DyadicCube d) {u:O d->J}
 (hu:Ah u) {ε:J} (hε:0<ε) :
 ∃(S:Finset (Fin d->ℕ)) (coef:(Fin d->ℕ)->J),∀x∈Q.S,|u x-∑m∈S,coef m*Z1 Q m x|<ε:=by
 let K:=Fin d->Icc (0:J) 1
 let e:(Fin d->ℕ)->C(K,J):=fun m=>⟨fun t=>∏i:Fin d,cos (Av*(m i:J)*(t i:J)),continuous_finset_prod _ fun i _=>Real.continuous_cos.comp (Ay (continuous_subtype_val.comp (continuous_apply i)))⟩
 let M_span:Submodule J C(K,J):=Submodule.span J (Set.range e)
 have l:(1:C(K,J))∈M_span:=by
  refine Og ⟨0,?_⟩
  ext t;simp[e]
 have v:∀m₁ m₂:Fin d->ℕ,e m₁*e m₂∈M_span:=by
  intro m₁ m₂;let k:(Fin d->Bool)->(Fin d->ℕ):=fun s i=>if s i then m₁ i+m₂ i else if m₁ i≤ m₂ i then m₂ i-m₁ i else m₁ i-m₂ i
  have hm:e m₁*e m₂=∑s:Fin d->Bool,((1/2:J)^d)•e (k s):=by
   ext t
   simp only[ContinuousMap.mul_apply,N4,H6,Eg,Bw,e,ContinuousMap.coe_mk];rw[<- Dn];have hq:∀i:Fin d,cos (Av*(m₁ i:J)*(t i:J))*cos (Av*(m₂ i:J)*(t i:J))=∑b:Bool,(1/2:J)*cos (Av*(k (fun _=>b) i:J)*(t i:J)):=by
    intro i;rw[Fintype.sum_bool];dsimp only[k];simp only[↓reduceIte,L3];have hs:=Es (Av*(m₁ i:J)*(t i:J)) (Av*(m₂ i:J)*(t i:J));have hr:=Er (Av*(m₁ i:J)*(t i:J)) (Av*(m₂ i:J)*(t i:J));have hA:Av*((m₁ i+m₂ i:ℕ):J)*(t i:J)=Av*(m₁ i:J)*(t i:J)+Av*(m₂ i:J)*(t i:J):=by push_cast;ring
    rw[hA];by_cases hd:m₁ i≤ m₂ i
    · rw[if_pos hd]
      have hB:Av*((m₂ i-m₁ i:ℕ):J)*(t i:J)=-(Av*(m₁ i:J)*(t i:J)-Av*(m₂ i:J)*(t i:J)):=by rw[L6 hd];ring
      rw[hB,Real.cos_neg];linarith
    · rw[if_neg hd]
      have hn:m₂ i≤ m₁ i:=by omega
      have hB:Av*((m₁ i-m₂ i:ℕ):J)*(t i:J)=Av*(m₁ i:J)*(t i:J)-Av*(m₂ i:J)*(t i:J):=by rw[L6 hn];ring
      rw[hB];linarith
   simp_rw[hq];rw[Fintype.prod_sum];refine Br rfl fun s _=>?_;rw[Dn,Hg,Dm,Di]
  rw[hm];exact Pt _ fun s _=>Pb _ _ (Og ⟨k s,rfl⟩)
 have h3:∀f∈M_span,∀g∈M_span,f*g∈M_span:=by
  intro f hf g hg;refine Submodule.span_induction (p:=fun x _=>x*g∈M_span) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m₁,rfl⟩
    refine Submodule.span_induction (p:=fun y _=>e m₁*y∈M_span) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m₂,rfl⟩;exact v m₁ m₂
    · simp
    · intro y₁ y₂ _ _ h1 h2;rw[Ov];exact M_span.add_mem h1 h2
    · intro a y _ h1;rw[mul_smul_comm];exact M_span.smul_mem a h1
  · simp
  · intro x₁ x₂ _ _ h1 h2;rw[O2];exact M_span.add_mem h1 h2
  · intro a x _ h1;rw[smul_mul_assoc];exact M_span.smul_mem a h1
 let A:Subalgebra J C(K,J) :=
  { M_span with
    one_mem':=l
    mul_mem':=fun {x y} hx hy=>h3 x hx y hy
    algebraMap_mem':=fun r=>by
     rw[Algebra.algebraMap_eq_smul_one];exact M_span.smul_mem r l }
 have he:A.SeparatesPoints:=by
  intro t₁ t₂ hne;have hp:∃i:Fin d,(t₁ i:J)≠(t₂ i:J):=by
   by_contra ha;push_neg at ha
   exact hne (funext fun i=>Mp (ha i))
  obtain⟨i,hi⟩:=hp;let m:Fin d->ℕ:=fun j=>if j=i then 1 else 0
  refine⟨e m,⟨e m,Og ⟨m,rfl⟩,rfl⟩,?_⟩
  have h9:∀t:K,e m t=cos (Av*(t i:J)):=fun t=>by
   dsimp only[e,ContinuousMap.coe_mk];rw[Finset.prod_eq_single i]
   · simp[m]
   · intro j _ hji;simp[m,hji]
   · intro h;exact absurd (Bj i) h
  rw[h9 t₁,h9 t₂];intro hl;have h0:∀t:K,Av*(t i:J)∈Icc (0:J) Av:=fun t=>⟨mul_nonneg Real.pi_pos.le (t i).2.1,by nlinarith [(t i).2.2,Real.pi_pos]⟩
  have h7:Av*(t₁ i:J)=Av*(t₂ i:J):=Real.injOn_cos (h0 t₁) (h0 t₂) hl;exact hi (mul_left_cancel₀ Ix h7)
 have h8:=ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A he;let uK:C(K,J):=⟨fun t=>u (A5 fun i=>Q.c.ofLp i+Q.s*(t i:J)),hu.comp ((EuclideanSpace.equiv (Fin d) J).symm.continuous.comp (continuous_pi fun i=>continuous_const.add (Ay (continuous_subtype_val.comp (continuous_apply i)))))⟩
 have h4:uK∈A.topologicalClosure:=by rw[h8];trivial
 have w:uK∈closure (A:Set C(K,J)):=h4;rw[Metric.mem_closure_iff] at w;obtain⟨g,ho,h6⟩:=w ε hε;have q:g∈Submodule.span J (Set.range e):=ho;rw[Finsupp.mem_span_range_iff_exists_finsupp] at q;obtain⟨cF,rfl⟩:=q;let n:(Fin d->ℕ)->J:=fun m=>Q.s^((d:J)/2)*∏i:Fin d,(if m i=0 then (1:J) else (√ 2)⁻¹)
 refine⟨cF.support,fun m=>cF m*n m,fun x hx=>?_⟩
 let t:K:=fun i=>⟨(x.ofLp i-Q.c.ofLp i)/Q.s,div_nonneg (sub_nonneg.mpr (hx i).1) Q.p.le,(div_le_one Q.p).mpr (by linarith [(hx i).2])⟩
 have hb:uK t=u x:=by
  dsimp only[uK,ContinuousMap.coe_mk];congr 1;ext i;dsimp only[t];field_simp [Q.p.ne'];ring
 have hk:(cF.sum fun m r=>r•e m) t=∑m∈cF.support,(cF m*n m)*Z1 Q m x:=by
  rw[Finsupp.sum];simp only[N4,H6,Eg,Bw];refine Br rfl fun m _=>?_;have h5:n m*Z1 Q m x=e m t:=by
   dsimp only[n,Z1,e,ContinuousMap.coe_mk,t];have hh:Q.s^((d:J)/2)*Q.s^(-(d:J)/2)=1:=by rw[<- H4 Q.p,show (d:J)/2+-(d:J)/2=0 by ring,Ho]
   have hc:(∏i:Fin d,if m i=0 then (1:J) else (√ 2)⁻¹)*(∏i:Fin d,Ye (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))=∏i:Fin d,cos (Av*(m i:J)*((x.ofLp i-Q.c.ofLp i)/Q.s)):=by
    rw[<- Dn];refine F4 rfl fun i _=>?_;by_cases hj:m i=0
    · simp[hj,Ye]
    · simp only[hj,↓reduceIte,Ye]
      rw[<- Cy,Gy (Real.sqrt_pos.mpr (by norm_num)).ne',Fi]
   calc
    Q.s^((d:J)/2)*(∏i,if m i=0 then 1 else (√ 2)⁻¹)*(Q.s^(-(d:J)/2)*∏i,Ye (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s))=(Q.s^((d:J)/2)*Q.s^(-(d:J)/2))*((∏i,if m i=0 then 1 else (√ 2)⁻¹)*∏i,Ye (m i) ((x.ofLp i-Q.c.ofLp i)/Q.s)):=by ring
    _ = ∏i,cos (Av*(m i:J)*((x.ofLp i-Q.c.ofLp i)/Q.s)):=by rw[hh,Fi,hc]
  rw[Cy,h5]
 have z : |uK t-(cF.sum fun m r=>r•e m) t|≤dist uK (cF.sum fun m r=>r•e m):=by
  rw[<- G5];exact ContinuousMap.dist_apply_le_dist t
 rw[hb,hk] at z;exact z.trans_lt h6
lemma Wi {d:ℕ} (hd:1≤d) (Q:DyadicCube d)
 {c t:J} (hc:0<c) (ht:0<t)
 (F:Finset (Fin d->ℕ))
 (hF:∀m:Fin d->ℕ,m∉F->c≤t^2*(1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2)))
 {u:O d->J} (hu:Ak u) :
 c*∫ x in Q.S,(u x-∑m∈F,(∫ y in Q.S,u y*Z1 Q m y)*Z1 Q m x)^2≤t^2*(∫ x in Q.S,(u x)^2 ∂volume+∫ x in Q.S,∑k:Fin d,(fderiv J u x (A4 k 1))^2):=by
 have h4:0<Q.s:=Q.p;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>h4.le);let a:(Fin d->ℕ)->J:=fun m=>∫ y in Q.S,u y*Z1 Q m y
 have e:∀f:O d->J,Ah f->Ag f Q.S volume:=fun f hf=>hf.continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR;have b:∀(B:Finset (Fin d->ℕ)) (g:O d->J) (ψ:(Fin d->ℕ)->O d->J),Ah g->(∀m∈B,Ah (ψ m))->(∀m₁∈B,∀m₂∈B,∫ x in Q.S,ψ m₁ x*ψ m₂ x=if m₁=m₂ then 1 else 0)->∀(coef:(Fin d->ℕ)->J),∫ x in Q.S,(g x-∑m∈B,coef m*ψ m x)^2=(∫ x in Q.S,(g x)^2 ∂volume-∑m∈B,(∫ y in Q.S,g y*ψ m y)^2)+∑m∈B,(coef m-∫ y in Q.S,g y*ψ m y)^2:=by
  intro B g ψ hg hψ hw coef;have h1:∀x,(g x-∑m∈B,coef m*ψ m x)^2=(g x)^2-2*∑m∈B,coef m*(g x*ψ m x)+∑m₁∈B,∑m₂∈B,(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x):=by
   intro x;have g3:(∑m∈B,coef m*ψ m x)^2=∑m₁∈B,∑m₂∈B,(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x):=by
    rw[sq,Ge];refine Br rfl fun m₁ _=>?_;rw[D1];refine Br rfl fun m₂ _=>by ring
   have g8:2*g x*(∑m∈B,coef m*ψ m x)=2*∑m∈B,coef m*(g x*ψ m x):=by rw[D1,D1];refine Br rfl fun m _=>by ring
   linarith [sub_sq (g x) (∑m∈B,coef m*ψ m x)]
  have hz:∫ x in Q.S,(g x-∑m∈B,coef m*ψ m x)^2=∫ x in Q.S,(g x)^2 ∂volume-2*∑m∈B,coef m*(∫ y in Q.S,g y*ψ m y)+∑m∈B,(coef m)^2:=by
   rw[Da Q.ms fun x _=>h1 x];have hq:Ag (fun x=>(g x)^2) Q.S volume:=e _ (hg.pow 2);have ho:Ag (fun x=>2*∑m∈B,coef m*(g x*ψ m x)) Q.S volume:=e _ (Ay (Hc _ fun m hm=>Ay (hg.mul (hψ m hm))));have ge:Ag (fun x=>∑m₁∈B,∑m₂∈B,(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x)) Q.S volume:=e _ (Hc _ fun m₁ hm₁=>Hc _ fun m₂ hm₂=>Ay ((hψ m₁ hm₁).mul (hψ m₂ hm₂)));have g7:Ag (fun x=>(g x)^2-2*∑m∈B,coef m*(g x*ψ m x)) Q.S volume:=hq.sub ho;rw[integral_add g7 ge,integral_sub hq ho,integral_const_mul,Dc _ fun m hm=>e (fun x=>coef m*(g x*ψ m x)) (Ay (hg.mul (hψ m hm))),Dc _ fun m₁ hm₁=>Gm _ fun m₂ hm₂=>e (fun x=>(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x)) (Ay ((hψ m₁ hm₁).mul (hψ m₂ hm₂)))];have gd:∑m∈B,∫ x in Q.S,coef m*(g x*ψ m x)=∑m∈B,coef m*∫ y in Q.S,g y*ψ m y:=Br rfl fun m _=>integral_const_mul _ _;have gc:∑m₁∈B,∫ x in Q.S,∑m₂∈B,(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x)=∑m∈B,(coef m)^2:=by
    refine Br rfl fun m₁ hm₁=>?_
    rw[Dc _ fun m₂ hm₂=>e (fun x=>(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x)) (Ay ((hψ m₁ hm₁).mul (hψ m₂ hm₂)))];have hp:∀m₂∈B,∫ x in Q.S,(coef m₁*coef m₂)*(ψ m₁ x*ψ m₂ x)=if m₂=m₁ then (coef m₁)^2 else 0:=fun m₂ hm₂=>by
     rw[integral_const_mul,hw m₁ hm₁ m₂ hm₂];by_cases h:m₂=m₁
     · subst h;simp[sq]
     · simp[h,Pj h]
    rw[Br rfl hp,Dw B m₁,if_pos hm₁]
   rw[gd,gc]
  rw[hz];have g2:∑m∈B,(coef m-∫ y in Q.S,g y*ψ m y)^2=∑m∈B,(coef m)^2-2*∑m∈B,coef m*(∫ y in Q.S,g y*ψ m y)+∑m∈B,(∫ y in Q.S,g y*ψ m y)^2:=by
   have g6:∀m∈B,(coef m-∫ y in Q.S,g y*ψ m y)^2=(coef m)^2-2*(coef m*(∫ y in Q.S,g y*ψ m y))+(∫ y in Q.S,g y*ψ m y)^2:=fun m _=>by ring
   rw[Br rfl g6,Gg,O9,<-D1]
  linarith
 refine Ei fun δ hδ=>?_
 let ε:J:=√ (δ/(c*Q.s^d))
 have h9:0<ε:=by dsimp only[ε];positivity
 obtain⟨S,q,hi⟩:=Xu Q hu.continuous h9
 classical
 let B:Finset (Fin d->ℕ):=F∪S
 let j:(Fin d->ℕ)->J:=fun m=>if m∈S then q m else 0
 have h5:∫ x in Q.S,(u x-∑m∈B,a m*Z1 Q m x)^2≤ε^2*Q.s^d:=by
  have r:=b B u (Z1 Q) hu.continuous (fun m _=>Zd Q m)
   (fun m₁ _ m₂ _=>Yq Q m₁ m₂) a
  have he:=b B u (Z1 Q) hu.continuous (fun m _=>Zd Q m)
   (fun m₁ _ m₂ _=>Yq Q m₁ m₂) j
  have h6:∫ x in Q.S,(u x-∑m∈B,a m*Z1 Q m x)^2≤∫ x in Q.S,(u x-∑m∈B,j m*Z1 Q m x)^2:=by
   rw[r,he];have h0:∑m∈B,(a m-∫ y in Q.S,u y*Z1 Q m y)^2=0:=D7 fun m _=>by dsimp only[a];simp
   rw[h0,H7];exact O8 (Cl fun _ _=>Bl _)
  have ha:∀x,∑m∈B,j m*Z1 Q m x=∑m∈S,q m*Z1 Q m x:=fun x=>by
   dsimp only[j];have g4:∑m∈B,(if m∈S then q m else 0)*Z1 Q m x=∑m∈B,if m∈S then q m*Z1 Q m x else 0:=Br rfl fun m _=>by split_ifs <;> ring
   rw[g4,<-Ib,E6,Finset.inter_eq_right.mpr Finset.subset_union_right]
  have h7:∫ x in Q.S,(u x-∑m∈B,j m*Z1 Q m x)^2≤ε^2*Q.s^d:=by
   have g9:∀x∈Q.S,(u x-∑m∈B,j m*Z1 Q m x)^2≤ε^2:=fun x hx=>by
    rw[ha x,<-Hu];exact Fb (C6 _) (hi x hx).le 2
   have hq:Ag (fun x=>(u x-∑m∈B,j m*Z1 Q m x)^2) Q.S volume:=e _ ((hu.continuous.sub (Hc B fun m _=>Ay (Zd Q m))).pow 2);have ho:Ag (fun _:O d=>ε^2) Q.S volume:=Ft (hs:=(Zh Q).2.ne)
   calc
    ∫ x in Q.S,(u x-∑m∈B,j m*Z1 Q m x)^2≤∫ _x in Q.S,ε^2:=Hk hq ho Q.ms g9
    _ = ε^2*Q.s^d:=by
     rw[Gw,Bw,Measure.real_def];change (volume (Zo Q.c Q.s)).toReal*ε^2=_;rw[Zy Q.c h4.le,Be (by positivity),Fa]
  exact h6.trans h7
 have h8:F⊆B:=Finset.subset_union_left;have v:=b B u (Z1 Q) hu.continuous (fun m _=>Zd Q m)
  (fun m₁ _ m₂ _=>Yq Q m₁ m₂) (fun m=>if m∈F then a m else 0)
 have l:=b B u (Z1 Q) hu.continuous (fun m _=>Zd Q m)
  (fun m₁ _ m₂ _=>Yq Q m₁ m₂) a
 have g0:∫ x in Q.S,(u x-∑m∈F,a m*Z1 Q m x)^2=∫ x in Q.S,(u x-∑m∈B,a m*Z1 Q m x)^2 ∂volume+∑m∈B \ F,(a m)^2:=by
  have hk:∀x,∑m∈B,(if m∈F then a m else 0)*Z1 Q m x=∑m∈F,a m*Z1 Q m x:=fun x=>by
   have h1:∑m∈B,(if m∈F then a m else 0)*Z1 Q m x=∑m∈B,if m∈F then a m*Z1 Q m x else 0:=Br rfl fun m _=>by split_ifs <;> ring
   rw[h1,<-Ib,E6,Finset.inter_eq_right.mpr h8]
  simp_rw[hk] at v;have h0:∑m∈B,(a m-∫ y in Q.S,u y*Z1 Q m y)^2=0:=D7 fun m _=>by dsimp only[a];simp
  rw[h0,H7] at l;have z:∑m∈B,((if m∈F then a m else 0)-∫ y in Q.S,u y*Z1 Q m y)^2=∑m∈B \ F,(a m)^2:=by
   have h1:∀m∈B,((if m∈F then a m else 0)-∫ y in Q.S,u y*Z1 Q m y)^2=if m∈F then 0 else (a m)^2:=fun m _=>by dsimp only[a];split_ifs <;> simp
   rw[Br rfl h1,<-Finset.sum_filter_not_add_sum_filter B (fun m=>m∈F)];have h2:∑m∈B.filter (fun m=>m∈F),(if m∈F then (0:J) else (a m)^2)=0:=D7 fun m hm=>by rw[if_pos (Finset.mem_filter.mp hm).2]
   rw[h2,H7,show B.filter (fun m=>¬m∈F)=B \ F by ext m;simp[Finset.mem_sdiff]]
   exact Br rfl fun m hm=>by rw[if_neg (Finset.mem_sdiff.mp hm).2]
  rw[v,<-l,z]
 have h3:∑m∈B,(a m)^2≤∫ x in Q.S,(u x)^2:=by
  have ga:0≤∫ x in Q.S,(u x-∑m∈B,a m*Z1 Q m x)^2:=Cw Q.ms fun _ _=>Bl _;have h0:∑m∈B,(a m-∫ y in Q.S,u y*Z1 Q m y)^2=0:=D7 fun m _=>by dsimp only[a];simp
  rw[h0,H7] at l;linarith
 have n:∀k:Fin d,∑m∈B,(Av/Q.s)^2*((m k:J)^2)*(a m)^2≤∫ x in Q.S,(fderiv J u x (A4 k 1))^2:=by
  intro k;let Bk:Finset (Fin d->ℕ):=B.filter fun m=>1≤ m k
  have hy:Ah (fun x=>fderiv J u x (A4 k 1)):=(hu.continuous_fderiv (by simp)).clm_apply Az
  have hb:=b Bk (fun x=>fderiv J u x (A4 k 1))
   (Zs Q k) hy (fun m _=>Xo Q k m)
   (fun m₁ hm₁ m₂ hm₂=>Qg Q k m₁ m₂ (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2)
   (fun m=>∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)
  have ga:0≤∫ x in Q.S,(fderiv J u x (A4 k 1)-∑m∈Bk,(∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)*Zs Q k m x)^2:=Cw Q.ms fun _ _=>Bl _;have h0:∑m∈Bk,((∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)-∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)^2=0:=D7 fun _ _=>by simp
  rw[h0,H7] at hb;have hr:∑m∈Bk,(∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)^2≤∫ x in Q.S,(fderiv J u x (A4 k 1))^2:=by linarith
  have hh:∑m∈B,(Av/Q.s)^2*((m k:J)^2)*(a m)^2=∑m∈Bk,(∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)^2:=by
   rw[<- P0 B (fun m=>1≤ m k)];have hv:∑m∈B.filter (fun m=>¬1≤ m k),(Av/Q.s)^2*((m k:J)^2)*(a m)^2=0:=D7 fun m hm=>by
    have h0:m k=0:=by have:=(Finset.mem_filter.mp hm).2;omega
    simp[h0]
   rw[hv,H7];refine Br rfl fun m hm=>?_;have gb:1≤ m k:=(Finset.mem_filter.mp hm).2;have g5:=Qs hd Q k m gb hu;have g3:((Av*(m k:J)/Q.s)*a m)^2=(∫ y in Q.S,fderiv J u y (A4 k 1)*Zs Q k m y)^2:=by dsimp only[a];rw[g5,neg_sq]
   rw[<- g3];ring
  rw[hh];exact hr
 have g1:c*∑m∈B \ F,(a m)^2≤t^2*(∫ x in Q.S,(u x)^2 ∂volume+∫ x in Q.S,∑k:Fin d,(fderiv J u x (A4 k 1))^2):=by
  have hn:c*∑m∈B \ F,(a m)^2≤t^2*∑m∈B,(1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2))*(a m)^2:=by
   rw[D1,D1]
   calc
    ∑m∈B \ F,c*(a m)^2≤∑m∈B \ F,t^2*((1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2))*(a m)^2):=by
     refine C5 fun m hm=>?_
     rw[<- Cy];exact Bi (hF m (Finset.mem_sdiff.mp hm).2) (Bl _)
    _ ≤ ∑m∈B,t^2*((1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2))*(a m)^2):=Ij Finset.sdiff_subset fun _ _ _=>by positivity
  have hl:∑m∈B,(1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2))*(a m)^2=(∑m∈B,(a m)^2)+∑k:Fin d,∑m∈B,(Av/Q.s)^2*((m k:J)^2)*(a m)^2:=by
   have h1:∀m∈B,(1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2))*(a m)^2=(a m)^2+∑k:Fin d,(Av/Q.s)^2*((m k:J)^2)*(a m)^2:=fun m _=>by rw[O2,Fi,D1,Ge]
   rw[Br rfl h1,Gg,Finset.sum_comm]
  have w:∑k:Fin d,∫ x in Q.S,(fderiv J u x (A4 k 1))^2=∫ x in Q.S,∑k:Fin d,(fderiv J u x (A4 k 1))^2:=(Dc _ fun k _=>e (fun x=>(fderiv J u x (A4 k 1))^2) (((hu.continuous_fderiv (by simp)).clm_apply Az).pow 2)).symm
  refine hn.trans (B5 ?_ (Bl t))
  rw[hl,<-w];exact Cj h3 (C5 fun k _=>n k)
 have hj:c*(ε^2*Q.s^d)=δ:=by dsimp only[ε];rw[Cs (by positivity)];field_simp [hc.ne',h4.ne']
 rw[g0,Ov];have h1:=B5 h5 hc.le;rw[hj] at h1;linarith
lemma W4 {d:ℕ} {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {u:Ab d} (hu:A9 Ω u) :
 ∀ δ:J,0<δ->∃w:O d->J,Ak w/\eLpNorm (fun x=>w x-u.1 x) 2 (volume.restrict Ω)≤ofReal δ/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)
  2 (volume.restrict Ω)≤ofReal δ:=by
 intro δ hδ;rcases hΩ with rfl | ⟨x₀,r,hr,rfl⟩
 · obtain⟨w,h0,_,h1,h2⟩:=Y9 hu δ hδ
   exact⟨w,h0,by simpa [B8] using h1,by simpa [B8] using h2⟩
 · have c:(fun y:O d=>x₀+r•y) '' A6 (0:O d) 1=A6 x₀ r:=by
    simpa [F9] using Xf x₀ (R:=1) hr
   have v:A9 (A6 (0:O d) 1) (Ze x₀ r u):=by
    refine Yb x₀ hr Aw ?_
    rwa [c]
   let a:J:=r^((d:J)/2)*max 1 r⁻¹
   have f:0<a:=mul_pos (D3 hr _) (lt_of_lt_of_le zero_lt_one (C9 _ _));obtain⟨b,e,k,j⟩:=Yz v (δ/a) (div_pos hδ f);let w:O d->J:=fun x=>b (r⁻¹•(x-x₀))
   have p:Ak w:=e.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹);have g:∀x (i:Fin d),fderiv J w x (A4 i 1)=r⁻¹*fderiv J b (r⁻¹•(x-x₀)) (A4 i 1):=by
    intro x i;have t:HasFDerivAt (fun z:O d=>r⁻¹•(z-x₀))
     (r⁻¹•Au J (O d)) x :=
     ((Gr x).sub_const x₀).const_smul r⁻¹
    have q:=((e.differentiable (by simp) (r⁻¹•(x-x₀))).hasFDerivAt).comp x t
    change fderiv J (b ∘ fun z:O d=>r⁻¹•(z-x₀)) x (A4 i 1)=_;rw[q.fderiv];simp[Hr,Dt,Mw,Bw]
   have n:∀ {E:Type} [NormedAddCommGroup E] (F:O d->E),eLpNorm F 2 (volume.restrict (A6 x₀ r))=ofReal (r^((d:J)/2))*eLpNorm (fun y=>F (x₀+r•y)) 2 (volume.restrict (A6 (0:O d) 1)):=by
    intro E _ F;rw[B2 (by norm_num) (by norm_num),
     B2 (by norm_num) (by norm_num)]
    simp only[Bg];rw[<- c,Yh x₀ hr Aw,Bq _ _ (by positivity),
     B0 (F3 hr.le d) (by positivity),
     <- Bu,<-C7 hr.le]
    congr 2;ring
   refine⟨w,p,?_,?_⟩
   · rw[n (fun x=>w x-u.1 x)]
     have m:(fun y:O d=>w (x₀+r•y)-u.1 (x₀+r•y))=fun y=>b y-(Ze x₀ r u).1 y:=by ext y;simp[w,Ze,smul_smul,Gy hr.ne']
     rw[m]
     calc
      ofReal (r^((d:J)/2))*eLpNorm (fun y=>b y-(Ze x₀ r u).1 y) 2 (volume.restrict (A6 (0:O d) 1))≤ofReal (r^((d:J)/2))*ofReal (δ/a):=Ca k _
      _ = ofReal (r^((d:J)/2)*(δ/a)):=(Bp (Bc hr.le _)).symm
      _ ≤ ofReal δ:=B7 (by
       dsimp only[a];have h1:r^((d:J)/2)*(δ/(r^((d:J)/2)*max 1 r⁻¹))=δ/max 1 r⁻¹:=by field_simp [(D3 hr _).ne',(lt_of_lt_of_le zero_lt_one (C9 (1:J) r⁻¹)).ne']
       rw[h1];exact div_le_self hδ.le (C9 _ _))
   · rw[n (fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)]
     have l:(fun y:O d=>(A5 fun i:Fin d=>fderiv J w (x₀+r•y) (A4 i 1))-u.2 (x₀+r•y))=r⁻¹•(fun y:O d=>(A5 fun i:Fin d=>fderiv J b y (A4 i 1))-(Ze x₀ r u).2 y):=by
      ext y i
      simp only[g,Hl,smul_smul,Gy hr.ne',Tv,Hz,Ct,Iv,Cg,Ze,Mz,P5,Bw];rw[Ou,<-Cy,Gy hr.ne',Fi]
     rw[l,I4,<-B9,Bd (inv_nonneg.mpr hr.le),<-Cy,<-Bp (Bc hr.le _)]
     calc
      ofReal (r^((d:J)/2)*r⁻¹)*eLpNorm (fun y=>(A5 fun i:Fin d=>fderiv J b y (A4 i 1))-(Ze x₀ r u).2 y) 2 (volume.restrict (A6 (0:O d) 1))≤ofReal (r^((d:J)/2)*r⁻¹)*ofReal (δ/a):=Ca j _
      _ = ofReal ((r^((d:J)/2)*r⁻¹)*(δ/a)):=(Bp (by positivity)).symm
      _ ≤ ofReal δ:=B7 (by
       dsimp only[a];have s:r⁻¹≤ max (1:J) r⁻¹:=le_max_right _ _;have h1:(r^((d:J)/2)*r⁻¹)*(δ/(r^((d:J)/2)*max 1 r⁻¹))=δ*(r⁻¹/max 1 r⁻¹):=by field_simp [(D3 hr _).ne',(lt_of_lt_of_le zero_lt_one (C9 (1:J) r⁻¹)).ne']
       rw[h1];have h3:r⁻¹/max (1:J) r⁻¹≤1:=(div_le_one (lt_of_lt_of_le zero_lt_one (C9 _ _))).mpr s;nlinarith)
lemma Xx {d:ℕ} {Ω:Set (O d)}
 (Q:DyadicCube d) (hQ:Q.S⊆Ω) (m:Fin d->ℕ) :
 ∃L:Ab d →ₗ[J] J,Aa Ω L/\∀(u:Ab d),A9 Ω u->L u=∫ y in Q.S,u.1 y*Z1 Q m y:=by
 have z:0<Q.s:=Q.p;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>z.le);have a:Ae (Z1 Q m) 2 (o Q.S):=by
  obtain⟨C,hC⟩:=(Bh (0:O d) R).exists_bound_of_continuousOn (Zd Q m).continuousOn;haveI:IsFiniteMeasure (o Q.S):=⟨by rw[C8];exact (Zh Q).2⟩
  exact L8 (Zd Q m).aestronglyMeasurable.restrict C
   (Gk Q.ms fun x hx=>hC x (hR hx))
 have b:(eLpNorm (Z1 Q m) 2 (o Q.S)).toReal=1:=by
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];have j:Af (fun x=>(Z1 Q m x)^2) (o Q.S):=by simpa [Bb,Hu] using a.integrable_sq
  have h0:(∫⁻ x in Q.S,‖Z1 Q m x‖ₑ^(2:J))=ofReal (∫ x in Q.S,(Z1 Q m x)^2):=by
   rw[Bm j (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
    Cq,Bb,Hu]
  have h1:∫ x in Q.S,(Z1 Q m x)^2=1:=by
   have:=Yq Q m m
   simpa [sq] using this
  rw[h0,h1,Dx,Lj,Pg]
 let f:Zv Ω →ₗ[J] J :=
  { toFun:=fun u=>∫ y in Q.S,u.1.1 y*Z1 Q m y
    map_add':=fun u v=>by
     have r:Ae u.1.1 2 (o Q.S):=u.2.1.mono_measure (Dp hQ le_rfl);have h3:Ae v.1.1 2 (o Q.S):=v.2.1.mono_measure (Dp hQ le_rfl);have k:(fun y=>(u.1.1 y+v.1.1 y)*Z1 Q m y)=fun y=>u.1.1 y*Z1 Q m y+v.1.1 y*Z1 Q m y:=by ext y;ring
     change ∫ y in Q.S,(u.1.1 y+v.1.1 y)*Z1 Q m y=_;have h5:Af (fun y=>u.1.1 y*Z1 Q m y) (o Q.S):=r.integrable_mul a;have h4:Af (fun y=>v.1.1 y*Z1 Q m y) (o Q.S):=h3.integrable_mul a;rw[k,integral_add h5 h4]
    map_smul':=fun c u=>by
     change ∫ y in Q.S,(c*u.1.1 y)*Z1 Q m y=c*_
     rw[<- integral_const_mul];congr 1;ext y;ring }
 refine Yt Ω f (C:=1) Fl fun u=>?_
 have r:Ae u.1.1 2 (o Q.S):=u.2.1.mono_measure (Dp hQ le_rfl);have h6:=Cp (o Q.S)
  (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩:Real.HolderConjugate (2:J) (2:J))
  (f:=fun y=>‖u.1.1 y‖ₑ) (g:=fun y=>‖Z1 Q m y‖ₑ)
  r.aestronglyMeasurable.enorm a.aestronglyMeasurable.enorm
 have e:Af (fun y=>u.1.1 y*Z1 Q m y) (o Q.S):=r.integrable_mul a;have q:∫⁻ y in Q.S,‖u.1.1 y*Z1 Q m y‖ₑ≤eLpNorm u.1.1 2 (o Ω)*eLpNorm (Z1 Q m) 2 (o Q.S):=by
  calc
   ∫⁻ y in Q.S,‖u.1.1 y*Z1 Q m y‖ₑ=∫⁻ y in Q.S,‖u.1.1 y‖ₑ*‖Z1 Q m y‖ₑ:=Cn fun y=>M8 _ _
   _ ≤ (∫⁻ y in Q.S,‖u.1.1 y‖ₑ^(2:J))^((1:J)/2)*(∫⁻ y in Q.S,‖Z1 Q m y‖ₑ^(2:J))^((1:J)/2):=h6
   _ = eLpNorm u.1.1 2 (o Q.S)*eLpNorm (Z1 Q m) 2 (o Q.S):=by
    rw[B2 (by norm_num) (by norm_num),
     B2 (by norm_num) (by norm_num)]
    simp only[Bg]
   _ ≤ eLpNorm u.1.1 2 (o Ω)*eLpNorm (Z1 Q m) 2 (o Q.S):=Fg (Df _ (Dp hQ le_rfl)) _
 have h2:eLpNorm u.1.1 2 (o Ω)*eLpNorm (Z1 Q m) 2 (o Q.S)≠⊤:=Fu u.2.1.eLpNorm_lt_top.ne a.eLpNorm_lt_top.ne;have w:=Cv h2 q;rw[Dq,b,F9] at w;have l:(∫⁻ y in Q.S,‖u.1.1 y*Z1 Q m y‖ₑ).toReal=∫ y in Q.S,|u.1.1 y*Z1 Q m y|:=by
  have k:(∫⁻ y in Q.S,‖u.1.1 y*Z1 Q m y‖ₑ)=∫⁻ y in Q.S,ofReal ‖u.1.1 y*Z1 Q m y‖:=Cn fun y=>(B9 _).symm;rw[k,<-Bm e.norm (B4 fun _=>Bs _),Be (Cw Q.ms fun _ _=>Bs _)];congr 1
 rw[l] at w;have t:(eLpNorm u.1.1 2 (o Ω)).toReal=lpNorm u.1.1 2 (o Ω):=(Z0 u.2.1.aestronglyMeasurable).symm;have n:lpNorm u.1.1 2 (o Ω)≤ sobolevNorm Ω u.1:=by
  unfold sobolevNorm;exact Fm (O8 (Bl _))
 calc
  |f u|≤∫ y in Q.S,|u.1.1 y*Z1 Q m y|:=by simpa [f,Bb] using Fy (f:=fun y=>u.1.1 y*Z1 Q m y) (μ:=o Q.S)
  _ ≤ (eLpNorm u.1.1 2 (o Ω)).toReal:=w
  _ = lpNorm u.1.1 2 (o Ω):=t
  _ ≤ 1*sobolevNorm Ω u.1:=by rw[Fi];exact n
lemma Wj {d:ℕ} (hd:1≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 (Q:DyadicCube d) (hQ:Q.S⊆Ω)
 {c t:J} (hc:0<c) (ht:0<t)
 (F:Finset (Fin d->ℕ))
 (hF:∀m:Fin d->ℕ,m∉F->c≤t^2*(1+(Av/Q.s)^2*∑k:Fin d,((m k:J)^2)))
 {u:Ab d} (hu:A9 Ω u) :
 ofReal c*∫⁻ x in Q.S,‖u.1 x-∑m∈F,(∫ y in Q.S,u.1 y*Z1 Q m y)*Z1 Q m x‖ₑ^(2:J)≤ofReal (t^2)*(∫⁻ x in Q.S,‖u.1 x‖ₑ^(2:J) ∂volume+∫⁻ x in Q.S,‖u.2 x‖ₑ^(2:J)):=by
 have hy:0<Q.s:=Q.p;obtain⟨R,hR⟩:=Zb Q.c.ofLp (fun _=>Q.s) (fun _=>hy.le);let a:Measure (O d):=o Q.S
 have e:∀m,Ae (Z1 Q m) 2 a:=fun m=>by
  obtain⟨C,hC⟩:=(Bh (0:O d) R).exists_bound_of_continuousOn (Zd Q m).continuousOn;haveI:IsFiniteMeasure a:=⟨by rw[C8];exact (Zh Q).2⟩
  exact L8 (Zd Q m).aestronglyMeasurable.restrict C
   (Gk Q.ms fun x hx=>hC x (hR hx))
 have z:∀m,eLpNorm (Z1 Q m) 2 a=1:=fun m=>by
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];have hh:Af (fun x=>(Z1 Q m x)^2) a:=by simpa [Bb,Hu] using (e m).integrable_sq
  have g3:(∫⁻ x in Q.S,‖Z1 Q m x‖ₑ^(2:J))=ofReal (∫ x in Q.S,(Z1 Q m x)^2):=by
   rw[Bm hh (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
    Cq,Bb,Hu]
  have h1:∫ x in Q.S,(Z1 Q m x)^2=1:=by have:=Yq Q m m;simpa [sq] using this
  change (∫⁻ x in Q.S,‖Z1 Q m x‖ₑ^(2:J))^((1:J)/2)=1;rw[g3,h1,Dx,Lj]
 have ge:∀n:ℕ,∃w:O d->J,Ak w/\eLpNorm (fun x=>w x-u.1 x) 2 (o Ω)≤ofReal (1/((n:J)+1))/\eLpNorm (fun x=>(A5 fun i:Fin d=>fderiv J w x (A4 i 1))-u.2 x)
  2 (o Ω)≤ofReal (1/((n:J)+1)) :=
  fun n=>W4 hΩ hu (1/((n:J)+1)) (by positivity)
 choose w hw_cd hw1 hw2 using ge
 let j:O d->J:=fun x=>u.1 x-∑m∈F,(∫ y in Q.S,u.1 y*Z1 Q m y)*Z1 Q m x
 let b:ℕ->O d->J:=fun n x=>w n x-∑m∈F,(∫ y in Q.S,w n y*Z1 Q m y)*Z1 Q m x
 have q:Ae u.1 2 a:=hu.1.mono_measure (Dp hQ le_rfl);have hr:Ae u.2 2 a:=hu.2.1.mono_measure (Dp hQ le_rfl);have h7:∀n,Ae (w n) 2 a:=fun n=>by
  obtain⟨C,hC⟩:=(Bh (0:O d) R).exists_bound_of_continuousOn (hw_cd n).continuous.continuousOn;haveI:IsFiniteMeasure a:=⟨by rw[C8];exact (Zh Q).2⟩
  exact L8 (hw_cd n).continuous.aestronglyMeasurable.restrict C
   (Gk Q.ms fun x hx=>hC x (hR hx))
 have h6:∀n:ℕ,eLpNorm (fun x=>b n x-j x) 2 a≤ofReal ((1+(F.card:J))/((n:J)+1)):=by
  intro n;have h2:∀m:Fin d->ℕ,
   |(∫ y in Q.S,w n y*Z1 Q m y)-(∫ y in Q.S,u.1 y*Z1 Q m y)| ≤
    1/((n:J)+1):=by
   intro m;have gd:Af (fun y=>w n y*Z1 Q m y) a:=(h7 n).integrable_mul (e m);have gc:Af (fun y=>u.1 y*Z1 Q m y) a:=q.integrable_mul (e m);have g0:(∫ y in Q.S,w n y*Z1 Q m y)-(∫ y in Q.S,u.1 y*Z1 Q m y)=∫ y in Q.S,(w n y-u.1 y)*Z1 Q m y:=by
    change (∫ y,w n y*Z1 Q m y ∂a)-(∫ y,u.1 y*Z1 Q m y ∂a)=_;rw[<- integral_sub gd gc];congr 1;ext y;ring
   rw[g0];have gf:=Cp a
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩:Real.HolderConjugate (2:J) (2:J))
    (f:=fun y=>‖w n y-u.1 y‖ₑ) (g:=fun y=>‖Z1 Q m y‖ₑ)
    ((h7 n).sub q).aestronglyMeasurable.enorm (e m).aestronglyMeasurable.enorm
   have hk:∫⁻ y in Q.S,‖(w n y-u.1 y)*Z1 Q m y‖ₑ≤ofReal (1/((n:J)+1)):=by
    calc
     ∫⁻ y in Q.S,‖(w n y-u.1 y)*Z1 Q m y‖ₑ=∫⁻ y in Q.S,‖w n y-u.1 y‖ₑ*‖Z1 Q m y‖ₑ:=Cn fun y=>M8 _ _
     _ ≤ eLpNorm (fun y=>w n y-u.1 y) 2 a*eLpNorm (Z1 Q m) 2 a:=by
      rw[B2 (by norm_num) (by norm_num),
       B2 (by norm_num) (by norm_num)]
      simp only[Bg];exact gf
     _ = eLpNorm (fun y=>w n y-u.1 y) 2 a:=by rw[z m,F9]
     _ ≤ eLpNorm (fun y=>w n y-u.1 y) 2 (o Ω):=Df _ (Dp hQ le_rfl)
     _ ≤ ofReal (1/((n:J)+1)):=hw1 n
   have hs:=Cv Bo hk;rw[Be (by positivity)] at hs
   have h5:Af (fun y=>‖(w n y-u.1 y)*Z1 Q m y‖) a:=(((h7 n).sub q).integrable_mul (e m)).norm;have g4:(∫⁻ y in Q.S,‖(w n y-u.1 y)*Z1 Q m y‖ₑ).toReal=∫ y in Q.S,|(w n y-u.1 y)*Z1 Q m y|:=by
    have v:(∫⁻ y in Q.S,‖(w n y-u.1 y)*Z1 Q m y‖ₑ)=∫⁻ y in Q.S,ofReal ‖(w n y-u.1 y)*Z1 Q m y‖:=Cn fun y=>(B9 _).symm;rw[v,<-Bm h5 (B4 fun _=>Bs _),Be (Gj fun _=>Bs _)];congr 1
   rw[g4] at hs;have g9:=Fy (μ:=a) (fun y=>(w n y-u.1 y)*Z1 Q m y);have g2 : |∫ y in Q.S,(w n y-u.1 y)*Z1 Q m y|≤∫ y in Q.S,|(w n y-u.1 y)*Z1 Q m y|:=by simpa [Bb] using g9
   exact g2.trans hs
  let dC:(Fin d->ℕ)->J:=fun m=>-((∫ y in Q.S,w n y*Z1 Q m y)-(∫ y in Q.S,u.1 y*Z1 Q m y))
  have hp:(fun x=>b n x-j x)=(fun x=>w n x-u.1 x)+fun x=>∑m∈F,dC m*Z1 Q m x:=by
   ext x;dsimp only[b,j,dC,Pi.add_apply]
   have hz:∑m∈F,(-((∫ y in Q.S,w n y*Z1 Q m y)-(∫ y in Q.S,u.1 y*Z1 Q m y)))*Z1 Q m x=(∑m∈F,(∫ y in Q.S,u.1 y*Z1 Q m y)*Z1 Q m x)-(∑m∈F,(∫ y in Q.S,w n y*Z1 Q m y)*Z1 Q m x):=by rw[<- O9];refine Br rfl fun _ _=>by ring
   rw[hz];ring
  rw[hp];have h3:∀m∈F,Ac (fun x=>dC m*Z1 Q m x) a:=fun m _=>(Zd Q m).aestronglyMeasurable.const_mul _;have hf:eLpNorm (fun x=>∑m∈F,dC m*Z1 Q m x) 2 a≤ofReal ((F.card:J)/((n:J)+1)):=by
   have hq:∀S:Finset (Fin d->ℕ),eLpNorm (fun x=>∑m∈S,dC m*Z1 Q m x) 2 a≤(S.card:Z)*ofReal (1/((n:J)+1)):=by
    intro S;induction S using Np with
    | empty=>simp
    | @insert m₀ S' hm₀ ih =>
     have ha:(fun x=>∑m∈insert m₀ S',dC m*Z1 Q m x)=(fun x=>dC m₀*Z1 Q m₀ x)+fun x=>∑m∈S',dC m*Z1 Q m x:=by ext x;simp[Finset.sum_insert hm₀]
     rw[ha];have ho:eLpNorm (fun x=>dC m₀*Z1 Q m₀ x) 2 a≤ofReal (1/((n:J)+1)):=by
      change eLpNorm (dC m₀•Z1 Q m₀) 2 a≤_;rw[I4,z m₀,F9,<-B9,Bb];dsimp only[dC];rw[Tt];exact B7 (h2 m₀)
     have gb:Ac (fun x=>dC m₀*Z1 Q m₀ x) a:=(Zd Q m₀).aestronglyMeasurable.const_mul _;have ga:Ac (fun x=>∑m∈S',dC m*Z1 Q m x) a:=Ce S' fun m _=>(Zd Q m).aestronglyMeasurable.const_mul _
     calc
      eLpNorm ((fun x=>dC m₀*Z1 Q m₀ x)+fun x=>∑m∈S',dC m*Z1 Q m x) 2 a≤eLpNorm (fun x=>dC m₀*Z1 Q m₀ x) 2 a+eLpNorm (fun x=>∑m∈S',dC m*Z1 Q m x) 2 a:=D4 gb ga (by norm_num)
      _ ≤ ofReal (1/((n:J)+1))+(S'.card:Z)*ofReal (1/((n:J)+1)):=Cj ho ih
      _ = ((insert m₀ S').card:Z)*ofReal (1/((n:J)+1)):=by rw[Finset.card_insert_of_notMem hm₀,O6,L7,O2,Fi,Oj]
   calc
    eLpNorm (fun x=>∑m∈F,dC m*Z1 Q m x) 2 a≤(F.card:Z)*ofReal (1/((n:J)+1)):=hq F
    _ = ofReal ((F.card:J)/((n:J)+1)):=by rw[<- Ld,<-Bp (De _),mul_one_div]
  calc
   eLpNorm ((fun x=>w n x-u.1 x)+fun x=>∑m∈F,dC m*Z1 Q m x) 2 a≤eLpNorm (fun x=>w n x-u.1 x) 2 a+eLpNorm (fun x=>∑m∈F,dC m*Z1 Q m x) 2 a:=D4 ((h7 n).sub q).aestronglyMeasurable
    (Ce F h3) (by norm_num)
   _ ≤ ofReal (1/((n:J)+1))+ofReal ((F.card:J)/((n:J)+1)):=Cj ((Df _ (Dp hQ le_rfl)).trans (hw1 n)) hf
   _ = ofReal ((1+(F.card:J))/((n:J)+1)):=by rw[<- Cx (by positivity) (by positivity),add_div]
 have h4:∀n:ℕ,ofReal c*(eLpNorm (b n) 2 a)^(2:J)≤ofReal (t^2)*((eLpNorm (w n) 2 a)^(2:J)+(eLpNorm (fun x=>A5 fun k:Fin d=>fderiv J (w n) x (A4 k 1)) 2 a)^(2:J)):=by
  intro n;have g6:=Wi hd Q hc ht F hF (hw_cd n);have gi:(eLpNorm (b n) 2 a)^(2:J)=ofReal (∫ x in Q.S,(b n x)^2):=by
   rw[B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Bt,show ((1:J)/2)*2=1 by norm_num,Ch]
   have hi:Ag (fun x=>(b n x)^2) Q.S volume:=(((hw_cd n).continuous.sub (Hc _ fun m _=>Ay (Zd Q m))).pow 2).continuousOn.integrableOn_compact
    (Bh 0 R) |>.mono_set hR
   rw[Bm hi (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
    Cq,Bb,Hu]
  have gh:(eLpNorm (w n) 2 a)^(2:J)=ofReal (∫ x in Q.S,(w n x)^2):=by
   rw[B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Bt,show ((1:J)/2)*2=1 by norm_num,Ch]
   have hi:Ag (fun x=>(w n x)^2) Q.S volume:=((hw_cd n).continuous.pow 2).continuousOn.integrableOn_compact (Bh 0 R) |>.mono_set hR;rw[Bm hi (B4 fun _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
    Cq,Bb,Hu]
  have gg:(eLpNorm (fun x=>A5 fun k:Fin d=>fderiv J (w n) x (A4 k 1)) 2 a)^(2:J)=ofReal (∫ x in Q.S,∑k:Fin d,(fderiv J (w n) x (A4 k 1))^2):=by
   rw[B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Bt,show ((1:J)/2)*2=1 by norm_num,Ch]
   have hi:Ag (fun x=>∑k:Fin d,(fderiv J (w n) x (A4 k 1))^2) Q.S volume:=(Hc _ fun k _=>(((hw_cd n).continuous_fderiv (by simp)).clm_apply Az).pow 2).continuousOn.integrableOn_compact
    (Bh 0 R) |>.mono_set hR
   rw[Bm hi (B4 fun _=>Cl fun _ _=>Bl _)];refine Cn fun x=>?_;rw[<- B9,B0 (Bs _) (by norm_num:(0:J)≤2),
    Cq,Co]
   congr 1;refine Br rfl fun k _=>by simp[Bb]
  rw[gi,gh,gg,<-Cx (Cw Q.ms fun _ _=>Bl _) (Cw Q.ms fun _ _=>Cl fun _ _=>Bl _),<-Bp hc.le,<-Bp (Bl t)];exact B7 g6
 have h8:∀n:ℕ,ofReal (√ c)*eLpNorm j 2 a≤ofReal t*((eLpNorm u.1 2 a+ofReal (1/((n:J)+1)))^(2:J)+(eLpNorm u.2 2 a+ofReal (1/((n:J)+1)))^(2:J))^((1:J)/2)+ofReal (√ c*((1+(F.card:J))/((n:J)+1))):=by
  intro n;have hm:eLpNorm (w n) 2 a≤eLpNorm u.1 2 a+ofReal (1/((n:J)+1)):=by
   have v:w n=(fun x=>w n x-u.1 x)+u.1:=by ext x;simp
   rw[v]
   calc
    eLpNorm ((fun x=>w n x-u.1 x)+u.1) 2 a≤eLpNorm (fun x=>w n x-u.1 x) 2 a+eLpNorm u.1 2 a:=D4 ((h7 n).sub q).aestronglyMeasurable q.aestronglyMeasurable (by norm_num)
    _ ≤ ofReal (1/((n:J)+1))+eLpNorm u.1 2 a:=Cj ((Df _ (Dp hQ le_rfl)).trans (hw1 n)) le_rfl
    _ = eLpNorm u.1 2 a+ofReal (1/((n:J)+1)):=Oj _ _
  have hl:eLpNorm (fun x=>A5 fun k:Fin d=>fderiv J (w n) x (A4 k 1)) 2 a≤eLpNorm u.2 2 a+ofReal (1/((n:J)+1)):=by
   let gn:O d->O d:=fun x=>A5 fun k:Fin d=>fderiv J (w n) x (A4 k 1)
   have hw:Ah gn:=(EuclideanSpace.equiv (Fin d) J).symm.continuous.comp (continuous_pi fun k=>((hw_cd n).continuous_fderiv (by simp)).clm_apply Az)
   have v:gn=(fun x=>gn x-u.2 x)+u.2:=by ext x;simp
   change eLpNorm gn 2 a≤_;rw[v]
   calc
    eLpNorm ((fun x=>gn x-u.2 x)+u.2) 2 a≤eLpNorm (fun x=>gn x-u.2 x) 2 a+eLpNorm u.2 2 a:=D4 (hw.aestronglyMeasurable.sub hr.aestronglyMeasurable) hr.aestronglyMeasurable (by norm_num)
    _ ≤ ofReal (1/((n:J)+1))+eLpNorm u.2 2 a:=Cj ((Df _ (Dp hQ le_rfl)).trans (hw2 n)) le_rfl
    _ = eLpNorm u.2 2 a+ofReal (1/((n:J)+1)):=Oj _ _
  have h9:ofReal (√ c)*eLpNorm (b n) 2 a≤ofReal t*((eLpNorm u.1 2 a+ofReal (1/((n:J)+1)))^(2:J)+(eLpNorm u.2 2 a+ofReal (1/((n:J)+1)))^(2:J))^((1:J)/2):=by
   have h1:=Bf (h4 n) (by positivity:(0:J)≤(1:J)/2)
   rw[Bq _ _ (by positivity),Bq _ _ (by positivity),
    <- Bt,show (2:J)*((1:J)/2)=1 by norm_num,Ch,
    B0 hc.le (by positivity),<-D8,
    B0 (Bl t) (by positivity),<-D8,
    G4 ht.le] at h1
   refine h1.trans (Ca (Bf (Cj (Bf hm (by norm_num)) (Bf hl (by norm_num)))
    (by positivity)) _)
  have hn:eLpNorm j 2 a≤eLpNorm (b n) 2 a+ofReal ((1+(F.card:J))/((n:J)+1)):=by
   have h0:Ac (b n) a:=(h7 n).aestronglyMeasurable.sub (Ce F fun m _=>(e m).aestronglyMeasurable.const_mul _);have he:Ac j a:=q.aestronglyMeasurable.sub (Ce F fun m _=>(e m).aestronglyMeasurable.const_mul _);have v:j=b n+fun x=>-(b n x-j x):=by ext x;simp
   rw[v]
   calc
    eLpNorm (b n+fun x=>-(b n x-j x)) 2 a≤eLpNorm (b n) 2 a+eLpNorm (fun x=>-(b n x-j x)) 2 a:=D4 h0 (h0.sub he).neg (by norm_num)
    _ = eLpNorm (b n) 2 a+eLpNorm (fun x=>b n x-j x) 2 a:=by congr 1;exact Ic (fun x=>b n x-j x) 2 a
    _ ≤ eLpNorm (b n) 2 a+ofReal ((1+(F.card:J))/((n:J)+1)):=Cj le_rfl (h6 n)
  calc
   ofReal (√ c)*eLpNorm j 2 a≤ofReal (√ c)*(eLpNorm (b n) 2 a+ofReal ((1+(F.card:J))/((n:J)+1))):=Ca hn _
   _ = ofReal (√ c)*eLpNorm (b n) 2 a+ofReal (√ c*((1+(F.card:J))/((n:J)+1))):=by rw[Ov,<-Bp (Cd c)]
   _ ≤ _:=Cj h9 le_rfl
 have hb:Tendsto (fun n:ℕ=>ofReal t*((eLpNorm u.1 2 a+ofReal (1/((n:J)+1)))^(2:J)+(eLpNorm u.2 2 a+ofReal (1/((n:J)+1)))^(2:J))^((1:J)/2)+ofReal (√ c*((1+(F.card:J))/((n:J)+1))))
  atTop
  (𝓝 (ofReal t*((eLpNorm u.1 2 a)^(2:J)+(eLpNorm u.2 2 a)^(2:J))^((1:J)/2))):=by
  have g5:Tendsto (fun n:ℕ=>ofReal (1/((n:J)+1))) atTop (𝓝 0):=by
   rw[<- H0];exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Bz (𝕜:=J))
  have gj:Tendsto (fun n:ℕ=>ofReal (√ c*((1+(F.card:J))/((n:J)+1)))) atTop (𝓝 0):=by
   rw[<- H0];have hv:Tendsto (fun n:ℕ=>√ c*((1+(F.card:J))/((n:J)+1))) atTop (𝓝 0):=by
    have h1:(fun n:ℕ=>√ c*((1+(F.card:J))/((n:J)+1)))=fun n:ℕ=>(√ c*(1+(F.card:J)))*(1/((n:J)+1)):=by ext n;ring
    rw[h1];simpa using tendsto_const_nhds.mul (Bz (𝕜:=J))
   exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv
  have g8:Tendsto (fun n:ℕ=>(eLpNorm u.1 2 a+ofReal (1/((n:J)+1)))^(2:J))
   atTop (𝓝 ((eLpNorm u.1 2 a)^(2:J))) :=
   (ENNReal.continuous_rpow_const.tendsto _).comp (by simpa using tendsto_const_nhds.add g5)
  have g7:Tendsto (fun n:ℕ=>(eLpNorm u.2 2 a+ofReal (1/((n:J)+1)))^(2:J))
   atTop (𝓝 ((eLpNorm u.2 2 a)^(2:J))) :=
   (ENNReal.continuous_rpow_const.tendsto _).comp (by simpa using tendsto_const_nhds.add g5)
  have hg:Tendsto (fun n:ℕ=>ofReal t*((eLpNorm u.1 2 a+ofReal (1/((n:J)+1)))^(2:J)+(eLpNorm u.2 2 a+ofReal (1/((n:J)+1)))^(2:J))^((1:J)/2))
   atTop (𝓝 (ofReal t*((eLpNorm u.1 2 a)^(2:J)+(eLpNorm u.2 2 a)^(2:J))^((1:J)/2))) :=
   Mm ((ENNReal.continuous_rpow_const.tendsto _).comp (g8.add g7)) (Hv Bo)
  simpa using hg.add gj
 have hj:=ge_of_tendsto' hb h8;have g1:=Bf hj (by norm_num:(0:J)≤2)
 rw[Bq _ _ (by norm_num),Bq _ _ (by norm_num),
  <- Bt,show ((1:J)/2)*2=1 by norm_num,Ch,
  B0 (Cd c) (by norm_num),Cq,Cs hc.le,
  B0 ht.le (by norm_num),Cq] at g1
 have l:∀ {E:Type} [NormedAddCommGroup E] (f:O d->E),(eLpNorm f 2 a)^(2:J)=∫⁻ x in Q.S,‖f x‖ₑ^(2:J):=fun f=>by
  rw[B2 (by norm_num) (by norm_num)]
  simp only[Bg];rw[<- Bt,show ((1:J)/2)*2=1 by norm_num,Ch]
 rwa [l j,l u.1,l u.2] at g1
theorem Wu {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {M:ℕ} (Q:Fin M->DyadicCube d) (c:Fin M->J)
 (h5:∀j,(Q j).S⊆Ω)
 (h6:Ao fun j₁ j₂=>Disjoint (Q j₁).S (Q j₂).S)
 (w:∀j,0<c j) :
 let g:O d->J:=fun x=>∑j:Fin M,(Q j).S.indicator (fun _=>c j) x
 let b:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)^(1/(d:J))
 ∀ ε:J,0<ε->∀ᶠ k:ℕ in atTop,((k:J)+1)^(1/(d:J))*A8 Ω g (k+1)≤b+ε:=by
 intro g b ε hε;by_cases wk:M=0
 · subst wk
   refine B4 fun k=>?_
   have wj:g=0:=by ext x;simp[g]
   have wh:A8 Ω g (k+1)≤0:=by
    refine Y3 (Nat.zero_lt_succ k) le_rfl fun u _=>?_
    have we:multiply g u=fun _=>0:=by ext x;simp[multiply,wj]
    rw[we,Qx,I8]
   have wi:0≤b:=by dsimp only[b];positivity
   have wl:((k:J)+1)^(1/(d:J))*A8 Ω g (k+1)≤0:=Tb (by positivity) wh
   linarith
 have wa:(3:J)≤(d:J):=by exact_mod_cast hd
 have hk:(0:J)<(d:J):=by linarith
 have ha:0<(volume (A6 (0:O d) 1)).toReal:=by
  haveI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  exact Mf (Gx volume (0:O d) zero_lt_one).ne' measure_ball_lt_top.ne
 have gk:0<b:=by
  dsimp only[b];have gx:Fin M:=⟨0,by omega⟩
  have hm:0<∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d:=lt_of_lt_of_le (mul_pos (D3 (w gx) _) (M3 (Q gx).p d))
   (Gu (f:=fun j:Fin M=>(c j)^((d:J)/2)*(Q j).s^d) (fun j _=>mul_nonneg (Bc (w j).le _) (F3 (Q j).p.le _)) (Bj gx))
  exact D3 (mul_pos (div_pos ha (by positivity)) hm) _
 let a:J:=b+ε
 have q:0<a:=by linarith
 have hq:b<a:=by linarith
 let α:Fin M->J:=fun j=>(Q j).s*√ (c j)/Av
 let Rj:ℕ->Fin M->J:=fun k j=>let t:=a/((k:J)+1)^(1/(d:J))
  (Q j).s/Av*√ (max (c j/t^2-1) 0)
 have hl:∀k j,0≤Rj k j:=fun k j=>by dsimp only[Rj];have:=(Q j).p;positivity
 have hv:∀j:Fin M,Tendsto (fun k:ℕ=>((Rj k j+√ d+1)/2)^d/((k:J)+1))
  atTop (𝓝 ((c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/a^d)):=by
  intro j;have gg:∀k:ℕ,(((k:J)+1)^(1/(d:J)))^d=(k:J)+1:=fun k=>by rw[<- Bu,<-C7 (by positivity),F7 hk.ne',F6]
  have gf:Tendsto (fun k:ℕ=>(Rj k j+√ d+1)/(((k:J)+1)^(1/(d:J))))
   atTop (𝓝 (α j/a)):=by
   have h1:Tendsto (fun k:ℕ=>1/(((k:J)+1)^(1/(d:J)))) atTop (𝓝 0):=by
    have w9:Tendsto (fun k:ℕ=>((k:J)+1)^(1/(d:J))) atTop atTop:=(tendsto_rpow_atTop (by positivity:(0:J)<1/(d:J))).comp
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop w9
   have h2:Tendsto (fun k:ℕ=>c j/a^2-1/(((k:J)+1)^(1/(d:J)))^2)
    atTop (𝓝 (c j/a^2)):=by
    have wc:Tendsto (fun k:ℕ=>(1/(((k:J)+1)^(1/(d:J))))^2) atTop (𝓝 0):=by simpa using h1.pow 2
    have g5:Tendsto (fun k:ℕ=>1/(((k:J)+1)^(1/(d:J)))^2) atTop (𝓝 0):=wc.congr fun k=>by ring
    simpa using tendsto_const_nhds.sub g5
   have h3:Tendsto (fun k:ℕ=>√ (max (c j/a^2-1/(((k:J)+1)^(1/(d:J)))^2) 0))
    atTop (𝓝 (√ (c j)/a)):=by
    have go:Tendsto (fun k:ℕ=>max (c j/a^2-1/(((k:J)+1)^(1/(d:J)))^2) 0)
     atTop (𝓝 (max (c j/a^2) 0)):=h2.max tendsto_const_nhds
    have gh:max (c j/a^2) 0=c j/a^2:=Gq (by have:=w j;positivity)
    rw[gh] at go;have hn:√ (c j/a^2)=√ (c j)/a:=by rw[Real.sqrt_div (w j).le,G4 q.le]
    rw[<- hn];exact (Real.continuous_sqrt.tendsto _).comp go
   have gs:Tendsto (fun k:ℕ=>(Q j).s/Av*√ (max (c j/a^2-1/(((k:J)+1)^(1/(d:J)))^2) 0)+(√ d+1)*(1/(((k:J)+1)^(1/(d:J)))))
    atTop (𝓝 (α j/a)):=by
    have w8:(Q j).s/Av*(√ (c j)/a)+(√ d+1)*0=α j/a:=by dsimp only[α];ring
    rw[<- w8];exact (tendsto_const_nhds.mul h3).add (tendsto_const_nhds.mul h1)
   refine gs.congr fun k=>?_
   have gw:0<((k:J)+1)^(1/(d:J)):=by positivity
   dsimp only[Rj];have g4:(c j/(a/((k:J)+1)^(1/(d:J)))^2-1)=(((k:J)+1)^(1/(d:J)))^2*(c j/a^2-1/(((k:J)+1)^(1/(d:J)))^2):=by field_simp [q.ne',gw.ne']
   rw[g4,<-Dl ((((k:J)+1)^(1/(d:J)))^2),<-mul_max_of_nonneg _ _ (Bl _),Dl,Ln (Bl _),G4 gw.le];field_simp [gw.ne'];ring
  have h7:=(gf.div_const 2).pow d;have g7:(α j/a/2)^d=(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/a^d:=by
   dsimp only[α];have wg:(√ (c j))^d=(c j)^((d:J)/2):=by
    rw[D8,<-Bu,<-C7 (w j).le];congr 1;ring
   rw[Lk,Lk,Lk,G0,wg,G0];field_simp [Ix,q.ne']
  rw[g7] at h7;refine h7.congr fun k=>?_;have h1:(Rj k j+√ d+1)/((k:J)+1)^(1/(d:J))/2=((Rj k j+√ d+1)/2)/((k:J)+1)^(1/(d:J)):=by ring
  rw[h1,Lk,gg k]
 have hf:Tendsto (fun k:ℕ=>(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j+√ d+1)/2)^d/((k:J)+1))
  atTop (𝓝 ((b/a)^d)):=by
  have hp:(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/a^d=(b/a)^d:=by
   have gj:b^d=(volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d:=by
    dsimp only[b];have ht:0≤(volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d:=mul_nonneg (div_nonneg ha.le (by positivity))
     (Cl fun j _=>mul_nonneg (Bc (w j).le _) (F3 (Q j).p.le _))
    rw[<- Bu,<-C7 ht,F7 hk.ne',F6]
   rw[Lk,gj];have h1:∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d/(2*Av)^d/a^d=(∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)/(2*Av)^d/a^d:=by rw[Ie,Ie]
   rw[h1];ring
  rw[<- hp];exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _=>hv j)
 have w7:(b/a)^d<1:=by
  have h1:b/a<1:=(Tw q).mpr hq;exact pow_lt_one₀ (div_nonneg gk.le q.le) h1 (by omega)
 have ga:∀ᶠ k:ℕ in atTop,(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j+√ d+1)/2)^d/((k:J)+1)<1:=hf.eventually (Iio_mem_nhds w7);filter_upwards [ga] with k hk_lt1;let t:J:=a/((k:J)+1)^(1/(d:J))
 have h4:0<t:=by dsimp only[t];positivity
 let Sj:∀j:Fin M,Finset (Fin d->Fin (Nat.floor (Rj k j)+1)):=fun j=>Finset.univ.filter fun m=>∑i:Fin d,((m i).1:J)^2≤(Rj k j)^2
 let Fj:Fin M->Finset (Fin d->ℕ):=fun j=>(Sj j).image fun m i=>(m i).1
 have hy:∀j,(Fj j).card=(Sj j).card:=fun j=>Te _ fun m₁ m₂ gb=>funext fun i=>Gv (Pm gb i);have hs:(∑j:Fin M,(Fj j).card)<k+1:=by
  have gq:(∑j:Fin M,((Fj j).card:J))<(k:J)+1:=by
   have h1:∀j:Fin M,((Fj j).card:J)≤((Rj k j+√ d+1)/2)^d*(volume (A6 (0:O d) 1)).toReal:=fun j=>by rw[hy j];exact Qf (by omega) (hl k j)
   have w3:=C5 fun j (_:j∈Ad)=>h1 j;rw[<- Ge,Fa] at w3;have hi:(0:J)<(k:J)+1:=by positivity
   have w6:=(mul_lt_iff_lt_one_left hi).mpr hk_lt1;have w5:((volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j+√ d+1)/2)^d/((k:J)+1))*((k:J)+1)=(volume (A6 (0:O d) 1)).toReal*∑j:Fin M,((Rj k j+√ d+1)/2)^d:=by rw[<- Ie];field_simp [hi.ne']
   rw[w5] at w6;linarith
  have gz:((∑j:Fin M,(Fj j).card:ℕ):J)<((k+1:ℕ):J):=by push_cast;exact gq
  exact Nat.cast_lt.mp gz
 have hw:∀(j:Fin M) (m:Fin d->ℕ),m∉Fj j->c j≤t^2*(1+(Av/(Q j).s)^2*∑i:Fin d,((m i:J)^2)):=by
  intro j m hm_not;have gy:(Rj k j)^2<∑i:Fin d,((m i:J)^2):=by
   by_contra gv;push_neg at gv
   have hg:∀i:Fin d,m i<Nat.floor (Rj k j)+1:=fun i=>by
    have wb:((m i:J)^2)≤(Rj k j)^2:=(Gu (f:=fun l:Fin d=>((m l:J)^2)) (fun _ _=>Bl _) (Bj i)).trans gv;have gu:(m i:J)≤Rj k j:=by nlinarith [De (α:=J) (m i),hl k j]
    exact Pw (Nat.le_floor gu)
   let gn:Fin d->Fin (Nat.floor (Rj k j)+1):=fun i=>⟨m i,hg i⟩
   have ho:gn∈Sj j:=Finset.mem_filter.mpr ⟨Bj _,gv⟩;exact hm_not (Finset.mem_image.mpr ⟨gn,ho,rfl⟩)
  have w2:=(Q j).p;have gl:((Q j).s/Av)^2*(c j/t^2-1)≤(Rj k j)^2:=by
   dsimp only[Rj];rw[G0,Cs (le_max_right _ _)];exact B5 (C9 _ _) (Bl _)
  have h1:c j/t^2-1≤(Av/(Q j).s)^2*∑i:Fin d,((m i:J)^2):=by
   have h2:=B5 (gl.trans gy.le) (Bl (Av/(Q j).s));have gd:(Av/(Q j).s)^2*(((Q j).s/Av)^2*(c j/t^2-1))=c j/t^2-1:=by field_simp [Ix,w2.ne']
   rwa [gd] at h2
  have h2:c j/t^2≤1+(Av/(Q j).s)^2*∑i:Fin d,((m i:J)^2):=by linarith
  have h3:=B5 h2 (Bl t);rwa [mul_div_cancel₀ _ (Eb h4).ne'] at h3
 let h0:Finset (Σ j:Fin M,(Fin d->ℕ)):=Finset.univ.sigma Fj
 let r:ℕ:=h0.card
 have gr:r<k+1:=by simpa [r,h0,Finset.card_sigma] using hs
 let e:Fin r ≃ h0:=(Fintype.equivFinOfCardEq (by simp[r])).symm
 let v:Fin r->O d->J:=fun idx=>let jm:=(e idx).1
  (Q jm.1).S.indicator (fun x=>√ (c jm.1)*Z1 (Q jm.1) jm.2 x)
 choose Lf gm hLf_eq using fun idx:Fin r=>Xx (Q (e idx).1.1) (h5 _) (e idx).1.2
 have hz:∀idx:Fin r,Ae (v idx) 2 (o Ω):=by
  intro idx;let j:=(e idx).1.1;let m:=(e idx).1.2
  obtain⟨R,hR⟩:=Zb (Q j).c.ofLp (fun _=>(Q j).s) (fun _=>(Q j).p.le);have gc:Ah (fun x=>√ (c j)*Z1 (Q j) m x):=Ay (Zd (Q j) m);obtain⟨C,hC⟩:=(Bh (0:O d) R).exists_bound_of_continuousOn gc.continuousOn;haveI:IsFiniteMeasure (o (Q j).S):=⟨by rw[C8];exact (Zh (Q j)).2⟩
  have h1:Ae (v idx) 2 volume:=(Cr (Q j).ms).mpr
   (L8 gc.aestronglyMeasurable.restrict C (Gk (Q j).ms fun x hx=>hC x (hR hx)))
  exact h1.restrict Ω
 have gi:A8 Ω g (k+1)≤t:=by
  refine Zl gr h4.le v Lf (fun idx=>⟨hz idx,gm idx⟩) ?_
  intro u hu;have wd:∀x:O d,‖multiply g u x-∑idx:Fin r,Lf idx u*v idx x‖ₑ^(2:J)=∑j:Fin M,(Q j).S.indicator (fun y=>ofReal (c j)*‖u.1 y-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m y‖ₑ^(2:J)) x:=by
   intro x;by_cases g9:∃n:Fin M,x∈(Q n).S
   · obtain⟨n,h9⟩:=g9
     have g6:∀j:Fin M,j≠n->x∉(Q j).S:=fun j hne hj=>Set.disjoint_left.mp (h6 hne) hj h9;have w1:g x=c n:=by
      dsimp only[g];rw[Fe n]
      · exact Ba h9 _
      · intro j _ hne;exact B6 (g6 j hne) _
      · intro h;exact absurd (Bj n) h
     have ge:∑j:Fin M,(Q j).S.indicator (fun y=>ofReal (c j)*‖u.1 y-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m y‖ₑ^(2:J)) x=ofReal (c n)*‖u.1 x-∑m∈Fj n,(∫ z in (Q n).S,u.1 z*Z1 (Q n) m z)*Z1 (Q n) m x‖ₑ^(2:J):=by
      rw[Fe n]
      · exact Ba h9 _
      · intro j _ hne;exact B6 (g6 j hne) _
      · intro h;exact absurd (Bj n) h
     have h8:∑idx:Fin r,Lf idx u*v idx x=√ (c n)*∑m∈Fj n,(∫ z in (Q n).S,u.1 z*Z1 (Q n) m z)*Z1 (Q n) m x:=by
      have h1:∑idx:Fin r,Lf idx u*v idx x=∑jm∈h0,(∫ z in (Q jm.1).S,u.1 z*Z1 (Q jm.1) jm.2 z)*(Q jm.1).S.indicator (fun y=>√ (c jm.1)*Z1 (Q jm.1) jm.2 y) x:=by
       have h2:=Equiv.sum_comp e (fun jm:h0=>(∫ z in (Q jm.1.1).S,u.1 z*Z1 (Q jm.1.1) jm.1.2 z)*(Q jm.1.1).S.indicator (fun y=>√ (c jm.1.1)*Z1 (Q jm.1.1) jm.1.2 y) x);rw[<- Nn h0];rw[<- h2];refine Br rfl fun idx _=>by rw[hLf_eq idx u hu]
      rw[h1,Finset.sum_sigma,Fe n]
      · rw[D1];refine Br rfl fun m _=>by rw[Ba h9];ring
      · intro j _ hne
        exact D7 fun m _=>by rw[B6 (g6 j hne),Dl]
      · intro h;exact absurd (Bj n) h
     rw[ge,h8,multiply,w1,<-Ou,M8,Bq _ _ (by positivity)]
     congr 1
     rw[<- B9,Bd (Cd _),B0 (Cd _) (by norm_num:(0:J)≤2),
      Cq,Cs (w n).le]
   · push_neg at g9
     have w1:g x=0:=D7 fun j _=>B6 (g9 j) _;have h8:∑idx:Fin r,Lf idx u*v idx x=0:=D7 fun idx _=>by dsimp only[v];rw[B6 (g9 _),Dl]
     have ge:∑j:Fin M,(Q j).S.indicator (fun y=>ofReal (c j)*‖u.1 y-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m y‖ₑ^(2:J)) x=0:=D7 fun j _=>B6 (g9 j) _;rw[ge,h8,multiply,w1,Mb,I8,Lr,H8,Cz (by norm_num)]
  have he:Ac (fun x=>multiply g u x-∑idx:Fin r,Lf idx u*v idx x)
   (o Ω):=by
   have w0:Measurable g:=N3 _ fun j _=>measurable_const.indicator (Q j).ms;exact ((Real.continuous_sqrt.measurable.comp w0).aestronglyMeasurable.mul hu.1.aestronglyMeasurable).sub
    (Ce _ fun idx _=>(hz idx).aestronglyMeasurable.const_mul _)
  have g0:∫⁻ x in Ω,‖multiply g u x-∑idx:Fin r,Lf idx u*v idx x‖ₑ^(2:J)≤ofReal (t^2)*(∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J) ∂volume+∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J)):=by
   simp_rw[wd];rw[Ez (f:=fun j x=>(Q j).S.indicator (fun y=>ofReal (c j)*‖u.1 y-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m y‖ₑ^(2:J)) x) _ fun j _=>(aemeasurable_const.mul ((hu.1.aestronglyMeasurable.sub (Ce _ fun m _=>(Zd (Q j) m).aestronglyMeasurable.const_mul _)).enorm.pow_const (2:J))).indicator (Q j).ms];have g8:∀j:Fin M,∫⁻ x in Ω,(Q j).S.indicator (fun y=>ofReal (c j)*‖u.1 y-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m y‖ₑ^(2:J)) x=ofReal (c j)*∫⁻ x in (Q j).S,‖u.1 x-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m x‖ₑ^(2:J):=by
    intro j;rw[Dr (Q j).ms,E9 (Q j).ms,Set.inter_eq_left.mpr (h5 j),Ig _ _ Bo]
   simp_rw[g8];have g3:∑j:Fin M,∫⁻ x in (Q j).S,‖u.1 x‖ₑ^(2:J)≤∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J):=by
    have gb:∫⁻ x in ⋃ j:Fin M,(Q j).S,‖u.1 x‖ₑ^(2:J)=∑j:Fin M,∫⁻ x in (Q j).S,‖u.1 x‖ₑ^(2:J):=by rw[T8 (fun j=>(Q j).ms) h6,Hy]
    rw[<- gb];exact I3 (Pu h5)
   have g2:∑j:Fin M,∫⁻ x in (Q j).S,‖u.2 x‖ₑ^(2:J)≤∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J):=by
    have gb:∫⁻ x in ⋃ j:Fin M,(Q j).S,‖u.2 x‖ₑ^(2:J)=∑j:Fin M,∫⁻ x in (Q j).S,‖u.2 x‖ₑ^(2:J):=by rw[T8 (fun j=>(Q j).ms) h6,Hy]
    rw[<- gb];exact I3 (Pu h5)
   calc
    ∑j:Fin M,ofReal (c j)*∫⁻ x in (Q j).S,‖u.1 x-∑m∈Fj j,(∫ z in (Q j).S,u.1 z*Z1 (Q j) m z)*Z1 (Q j) m x‖ₑ^(2:J)≤∑j:Fin M,ofReal (t^2)*(∫⁻ x in (Q j).S,‖u.1 x‖ₑ^(2:J) ∂volume+∫⁻ x in (Q j).S,‖u.2 x‖ₑ^(2:J)):=C5 fun j _=>Wj (by omega) hΩ (Q j) (h5 j) (w j) h4 (Fj j) (hw j) hu
    _ = ofReal (t^2)*((∑j:Fin M,∫⁻ x in (Q j).S,‖u.1 x‖ₑ^(2:J))+(∑j:Fin M,∫⁻ x in (Q j).S,‖u.2 x‖ₑ^(2:J))):=by rw[<- D1,Gg]
    _ ≤ ofReal (t^2)*(∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J) ∂volume+∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J)):=Ca (Cj g3 g2) _
  have h1:=Bf g0 (by positivity:(0:J)≤(1:J)/2)
  rw[Bq _ _ (by positivity),
   B0 (Bl t) (by positivity),<-D8,G4 h4.le] at h1
  have hc:∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J)≠⊤:=by
   have h:=hu.1.eLpNorm_lt_top;rw[B2 (by norm_num) (by norm_num)] at h
   simp only[Bg] at h;intro g1;rw[g1,Fr (by positivity)] at h;exact My ⊤ h
  have hb:∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J)≠⊤:=by
   have h:=hu.2.1.eLpNorm_lt_top;rw[B2 (by norm_num) (by norm_num)] at h
   simp only[Bg] at h;intro g1;rw[g1,Fr (by positivity)] at h;exact My ⊤ h
  have hr:ofReal t*(∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J) ∂volume+∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J))^((1:J)/2)≠⊤:=Fu Bo
   (Hs (by positivity) (ENNReal.add_ne_top.mpr ⟨hc,hb⟩))
  have gp:=Cv hr h1;rw[Dq,Be h4.le,<-Fz,<-Fz,L0 hc hb] at gp;have gt:lpNorm (fun x=>multiply g u x-∑idx:Fin r,Lf idx u*v idx x) 2 (o Ω)=(∫⁻ x in Ω,‖multiply g u x-∑idx:Fin r,Lf idx u*v idx x‖ₑ^(2:J)).toReal^((1:J)/2):=by
   rw[Z0 he,B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Fz]
  have w4:(∫⁻ x in Ω,‖u.1 x‖ₑ^(2:J)).toReal=(lpNorm u.1 2 (o Ω))^2:=by
   rw[Z0 hu.1.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Fz,<-Bu,<-C7 Dh,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
  have g5:(∫⁻ x in Ω,‖u.2 x‖ₑ^(2:J)).toReal=(lpNorm u.2 2 (o Ω))^2:=by
   rw[Z0 hu.2.1.aestronglyMeasurable,B2 (by norm_num) (by norm_num)]
   simp only[Bg];rw[<- Fz,<-Bu,<-C7 Dh,show ((1:J)/2)*(2:ℕ)=1 by norm_num,F6]
  rw[gt];unfold sobolevNorm;rw[D8];rw[w4,g5] at gp;exact gp
 have hh:=B5 gi (by positivity:0≤((k:J)+1)^(1/(d:J)))
 have wf:((k:J)+1)^(1/(d:J))*t=a:=by dsimp only[t];field_simp [(show 0<((k:J)+1)^(1/(d:J)) by positivity).ne']
 rw[wf] at hh;exact hh
lemma W5 {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(e:O d) (r:J),0<r/\Ω=A6 e r)
 {V:O d->J}
 (ww:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (hv:Ae V (ofReal ((d:J)/2)) (volume.restrict Ω))
 {ε:J} (hε:0<ε) :
 ∃(M:ℕ) (Q:Fin M->DyadicCube d) (c:Fin M->J),(∀j,(Q j).S⊆Ω)/\(Ao fun j₁ j₂=>Disjoint (Q j₁).S (Q j₂).S)/\(∀j,0<c j)/\lpNorm (fun x=>V x-∑j:Fin M,(Q j).S.indicator (fun _=>c j) x)
  (ofReal ((d:J)/2)) (volume.restrict Ω)<ε:=by
 have q8:(0:J)<(d:J):=by positivity
 have v7:(3:J)≤(d:J):=by exact_mod_cast hd
 let q:J:=(d:J)/2
 have ve:(3:J)/2≤q:=by dsimp only[q];linarith
 have z:0<q:=by linarith
 have q7:(1:J)≤q:=by linarith
 let qE:Z:=ofReal q
 have hw:qE≠0:=(ENNReal.ofReal_pos.mpr z).ne';have hb:qE≠⊤:=Bo;have gu:(1:Z)≤qE:=by rw[<- Dx];exact B7 q7
 have ha:qE.toReal=q:=Be z.le;let μ:Measure (O d):=volume.restrict Ω
 have wj:Aj Ω:=by
  rcases hΩ with rfl | ⟨e,r,_,rfl⟩
  · exact MeasurableSet.univ
  · exact Aw
 have we:∃(e:O d) (Rn q3:ℕ->J),(∀n,0<Rn n/\0<q3 n/\A7 e (Rn n+q3 n)⊆Ω)/\(∀x∈Ω,∀ᶠ n:ℕ in atTop,x∈A7 e (Rn n)):=by
  rcases hΩ with rfl | ⟨e,r,hr,rfl⟩
  · refine⟨0,fun n=>(n:J)+1,fun _=>1,fun n=>⟨by
     positivity,zero_lt_one,subset_univ _⟩,
     fun x _=>?_⟩
    obtain⟨N,hN⟩:=Hi (dist x (0:O d));refine Filter.eventually_atTop.mpr ⟨N,fun n hn=>?_⟩;rw[Metric.mem_closedBall];have vh:(N:J)≤(n:J):=by exact_mod_cast hn
    linarith
  · refine⟨e,fun n=>r*(1-1/((n:J)+2)),fun n=>r/(2*((n:J)+2)),fun n=>?_,fun x hx=>?_⟩
    · have v1:(2:J)≤(n:J)+2:=by linarith [De (α:=J) n]
      refine⟨by
       have ga:1/((n:J)+2)<1:=by rw[Tw (by linarith)];linarith
       exact mul_pos hr (by linarith),
       by positivity,?_⟩
      intro y hy;rw[Metric.mem_closedBall] at hy;rw[C4];have gt:r*(1-1/((n:J)+2))+r/(2*((n:J)+2))=r-r/(2*((n:J)+2)):=by
       field_simp [(show (n:J)+2≠0 by positivity)]
       ring
      have vg:0<r/(2*((n:J)+2)):=by positivity
      linarith
    · rw[C4] at hx
      have v5:0<r-dist x e:=by linarith
      obtain⟨N,hN⟩:=Hi (r/(r-dist x e));refine Filter.eventually_atTop.mpr ⟨N,fun n hn=>?_⟩;rw[Metric.mem_closedBall];have vh:(N:J)≤(n:J):=by exact_mod_cast hn
      have v1:0<(n:J)+2:=by positivity
      have vn:r/((n:J)+2)<r-dist x e:=by
       rw[Lt v1];have h1:r/(r-dist x e)<(n:J)+2:=by linarith
       have h2:=(Lt v5).mp h1;linarith
      have gb:r*(1-1/((n:J)+2))=r-r/((n:J)+2):=by ring
      linarith
 obtain⟨e,Rn,q3,qp,wy⟩:=we;let Vn:ℕ->O d->J:=fun n=>(A7 e (Rn n)).indicator (fun x=>min (max (V x) 0) ((n:J)+1))
 have hm:∀n,Ac (Vn n) μ:=fun n=>((hv.aestronglyMeasurable.sup aestronglyMeasurable_const).inf aestronglyMeasurable_const).indicator
  Ax
 have gw:Tendsto (fun n:ℕ=>∫⁻ x,‖V x-Vn n x‖ₑ^q ∂μ) atTop (𝓝 0):=by
  let V':O d->J:=hv.aestronglyMeasurable.mk V
  have wx:Measurable V':=hv.aestronglyMeasurable.measurable_mk;have g6:V =ᵐ[μ] V':=hv.aestronglyMeasurable.ae_eq_mk;let gp:ℕ->O d->J:=fun n=>(A7 e (Rn n)).indicator (fun x=>min (max (V' x) 0) ((n:J)+1))
  have qb:∀n,Measurable (gp n):=fun n=>((wx.sup measurable_const).inf measurable_const).indicator Ax;have qa:∀n,(∫⁻ x,‖V x-Vn n x‖ₑ^q ∂μ)=∫⁻ x,‖V' x-gp n x‖ₑ^q ∂μ:=fun n=>by
   refine D6 ?_
   filter_upwards [g6] with x hx
   dsimp only[Vn,gp];by_cases hh:x∈A7 e (Rn n) <;> simp[hh,hx]
  simp_rw[qa];have wf:∫⁻ x,‖V' x‖ₑ^q ∂μ≠⊤:=by
   have ga:=hv.eLpNorm_lt_top;rw[B2 hw hb,ha] at ga;have gb:∫⁻ x,‖V x‖ₑ^q ∂μ=∫⁻ x,‖V' x‖ₑ^q ∂μ:=D6 (g6.mono fun x hx=>by simp[hx])
   rw[gb] at ga;intro qx;rw[qx,Fr (by positivity)] at ga
   exact My ⊤ ga
  have qv:(0:Z)=∫⁻ _:O d,(0:Z) ∂μ:=by simp
  rw[qv];refine I7 (fun x=>‖V' x‖ₑ^q)
   (fun n=>(wx.sub (qb n)).enorm.pow_const q)
   (fun n=>?_) wf ?_
  · filter_upwards [ww,g6] with x hx wk
    have wl:0≤V' x:=wk ▸ hx;have vo:0≤ gp n x:=by
     dsimp only[gp];by_cases hh:x∈A7 e (Rn n)
     · rw[Ba hh];exact le_min (le_max_right _ _) (by positivity)
     · rw[B6 hh]
    have v3:gp n x≤V' x:=by
     dsimp only[gp];by_cases hh:x∈A7 e (Rn n)
     · rw[Ba hh,Gq wl];exact Db _ _
     · rw[B6 hh];exact wl
    refine Bf ?_ z.le
    rw[<- B9,<-B9,Bd (sub_nonneg.mpr v3),Bd wl];exact B7 (by linarith)
  · filter_upwards [ww,g6,Dd wj] with x hx wk w7
    have wl:0≤V' x:=wk ▸ hx;obtain⟨v9,qq⟩:=Filter.eventually_atTop.mp (wy x w7);obtain⟨qi,vk⟩:=Hi (V' x);refine Hd (i₀:=max v9 qi) fun n hn=>?_;have hh:x∈A7 e (Rn n):=qq n (Ip (C9 _ _) hn);have qk:V' x≤(n:J)+1:=by
     have h1:(qi:J)≤(n:J):=by exact_mod_cast Ip (le_max_right _ _) hn
     linarith
    have gb:gp n x=V' x:=by
     dsimp only[gp];rw[Ba hh,Gq wl,Om qk]
    rw[gb,Mv,H8,Cz z]
 have w:0<ε/3:=by positivity
 have gg:(0:Z)<ofReal ((ε/3)^q):=ENNReal.ofReal_pos.mpr (D3 w q);obtain⟨hj,qr⟩:=(ENNReal.tendsto_atTop_zero.mp gw)
  (ofReal ((ε/3)^q)/2) (Ob gg.ne' (by norm_num))
 let R:J:=Rn hj
 let η:J:=q3 hj
 let H:J:=(hj:J)+1
 have vb:0<R:=(qp hj).1;have gs:0<η:=(qp hj).2.1;have g7:0<H:=by positivity
 have g1:A7 e (R+η)⊆Ω:=(qp hj).2.2;have q2:A7 e R⊆Ω:=(Ir (by linarith:R≤R+η)).trans g1
 let b:O d->J:=Vn hj
 have m:∀x,0≤b x/\b x≤H:=fun x=>by
  dsimp only[b,Vn];by_cases hh:x∈A7 e R
  · rw[Ba hh]
    exact⟨le_min (le_max_right _ _) g7.le,min_le_right _ _⟩
  · rw[B6 hh];exact⟨le_rfl,g7.le⟩
 have h4:∀x,x∉A7 e R->b x=0:=fun x hx=>by dsimp only[b,Vn];exact B6 hx _
 have g5:eLpNorm (fun x=>V x-b x) qE μ<ofReal (ε/3):=by
  rw[B2 hw hb,ha];have wb:∫⁻ x,‖V x-b x‖ₑ^q ∂μ<ofReal ((ε/3)^q):=by
   refine Dv (qr hj le_rfl) ?_
   exact Nh gg.ne' Bo
  calc
   (∫⁻ x,‖V x-b x‖ₑ^q ∂μ)^(1/q)<(ofReal ((ε/3)^q))^(1/q):=Ot wb (by positivity)
   _ = ofReal (ε/3):=by
    rw[B0 (Bc w.le _) (by positivity),
     <- C7 w.le,Go z.ne',F6]
 have h5:Ac b volume:=by
  have h1:Ac b (volume.restrict (A7 e R)):=by
   have wn:Measure.restrict volume (A7 e R)=Measure.restrict μ (A7 e R):=by
    dsimp only[μ];rw[E9 Ax,Set.inter_eq_left.mpr q2]
   rw[wn];exact (hm hj).mono_measure Cc
  have h2:b=(A7 e R).indicator b:=by
   ext x
   by_cases hx:x∈A7 e R
   · rw[Ba hx]
   · rw[B6 hx,h4 x hx]
  rw[h2];exact (Ga Ax).mpr h1
 have gc:Ae b 2 volume:=by
  refine⟨h5,?_⟩
  have ga:eLpNorm b 2 volume≤ofReal H*(volume (A7 e R))^((1:J)/2):=by
   rw[B2 (by norm_num) (by norm_num)]
   simp only[Bg];have w1:∫⁻ x,‖b x‖ₑ^(2:J)≤∫⁻ x in A7 e R,ofReal H^(2:J):=by
    rw[<- Dr Ax];refine G3 fun x=>?_;by_cases hx:x∈A7 e R
    · rw[Ba hx]
      refine Bf ?_ (by norm_num)
      rw[<- B9,Bd (m x).1];exact B7 (m x).2
    · rw[B6 hx,h4 x hx,H8,Cz (by norm_num)]
   calc
    (∫⁻ x,‖b x‖ₑ^(2:J))^((1:J)/2)≤(∫⁻ x in A7 e R,ofReal H^(2:J))^((1:J)/2):=Bf w1 (by positivity)
    _ = (ofReal H^(2:J)*volume (A7 e R))^((1:J)/2):=by rw[Gn]
    _ = ofReal H*(volume (A7 e R))^((1:J)/2):=by
     rw[Bq _ _ (by positivity),<-Bt,
      show (2:J)*((1:J)/2)=1 by norm_num,Ch]
  exact Dv ga (G9 ENNReal.ofReal_lt_top (Dk (by positivity) (measure_closedBall_lt_top.ne)))
 have w6:Am b volume:=gc.locallyIntegrable (by norm_num)
 let h6:Set (O d):=A7 e (R+η)
 have wh:volume h6<⊤:=measure_closedBall_lt_top;let τ:J:=((ε/4)^q)/(H^(q-1)*(volume h6).toReal^((1:J)/2)+1)
 have gq:0<τ:=by
  have h1:0<(ε/4)^q:=D3 (by positivity) q
  have h2:0≤H^(q-1)*(volume h6).toReal^((1:J)/2):=by positivity
  exact div_pos h1 (by linarith)
 obtain⟨wi,qe,q4⟩:=Y7 gc τ gq;let δ:J:=min (wi/2) (η/4)
 have k:0<δ:=lt_min (by positivity) (by positivity)
 have ge:δ<wi:=Dv (Db _ _) (by linarith)
 have qf:δ≤η/4:=min_le_right _ _;let g:O d->J:=mol d δ k b
 have h9:Ah g:=(X9 k w6).continuous;have hq:∀x,0≤ g x/\g x≤H:=fun x=>by
  dsimp only[g];rw[Yf k b x];have qm:Af (fun t:O d=>Z4 d δ k t*b (x-t)) volume:=by
   have wg:∀t,‖Z4 d δ k t*b (x-t)‖≤H*Z4 d δ k t:=fun t=>by
    rw[Pk,Bd (Y6 k t),Bd (m _).1,Fa];exact Bi (m _).2 (Y6 k t)
   refine Integrable.mono'
    (((Zf k).continuous.integrable_of_hasCompactSupport (Zg k)).const_mul H)
    (((Zf k).continuous.aestronglyMeasurable).mul (h5.comp_quasiMeasurePreserving (Gb volume x).quasiMeasurePreserving))
    (B4 wg)
  have ql:Af (fun t:O d=>Z4 d δ k t*H) volume:=((Zf k).continuous.integrable_of_hasCompactSupport (Zg k)).mul_const H;constructor
  · exact Gj fun t=>mul_nonneg (Y6 k t) (m _).1
  · calc ∫ t:O d,Z4 d δ k t*b (x-t)
     ≤ ∫ t:O d,Z4 d δ k t*H:=integral_mono qm ql fun t=>B5 (m _).2 (Y6 k t)
     _ = H:=by rw[Pa,X0 k,Fi]
 have hc:∀x,x∉A7 e (R+η/2)->g x=0:=fun x hx=>by
  dsimp only[g];rw[Yf k b x];have h0:∀t:O d,Z4 d δ k t*b (x-t)=0:=fun t=>by
   by_cases ht:δ≤‖t‖
   · rw[Zz k ht,I8]
   · push_neg at ht
     rw[Metric.mem_closedBall] at hx;push_neg at hx;have v6:x-t∉A7 e R:=by
      rw[Metric.mem_closedBall];push_neg;have qg:=P2 x (x-t) e;have vj:dist x (x-t)=‖t‖:=by rw[H2,Ty]
      linarith
     rw[h4 (x-t) v6,Dl]
  simp[h0]
 have gk:eLpNorm (fun x=>g x-b x) qE μ<ofReal (ε/3):=by
  have w3:∀x,x∉h6->g x-b x=0:=fun x hx=>by
   have vd:x∉A7 e (R+η/2):=fun h=>hx (Ir (by linarith) h)
   have vc:x∉A7 e R:=fun h=>hx (Ir (by linarith) h)
   rw[hc x vd,h4 x vc,Mv]
  have w4:∀x,‖g x-b x‖≤H:=fun x=>by
   rw[Bb,Em];exact⟨by linarith [(hq x).1,(m x).2],by linarith [(hq x).2,(m x).1]⟩
  have qt:eLpNorm (fun x=>g x-b x) 2 (volume.restrict h6)≤ofReal τ:=(Df _ Cc).trans (q4 δ k ge);have qu:∫⁻ x in h6,‖g x-b x‖ₑ≤ofReal τ*(volume h6)^((1:J)/2):=by
   have q9:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=2) (by norm_num)
    (f:=fun x=>g x-b x) (μ:=volume.restrict h6)
    (h9.aestronglyMeasurable.sub (h5.mono_measure Cc))
   rw[Tc,C8] at q9;simp only[Pg,Bg,one_div] at q9;have qn:(1:J)⁻¹-(2:J)⁻¹=(1:J)/2:=by norm_num
   rw[qn] at q9;exact q9.trans (Fg qt _)
  have wc:∫⁻ x in Ω,‖g x-b x‖ₑ^q≤ofReal (H^(q-1))*(ofReal τ*(volume h6)^((1:J)/2)):=by
   have wn:∫⁻ x in Ω,‖g x-b x‖ₑ^q≤∫⁻ x in h6,‖g x-b x‖ₑ^q:=by
    rw[<- Dr wj,<-Dr Ax];refine G3 fun x=>?_;by_cases hx:x∈h6
    · rw[Ba hx,Ba (g1 hx)]
    · rw[B6 hx]
      by_cases w7:x∈Ω
      · rw[Ba w7,w3 x hx,H8,Cz z]
      · rw[B6 w7]
   refine wn.trans ?_
   have vf:∀x,‖g x-b x‖ₑ^q≤ofReal (H^(q-1))*‖g x-b x‖ₑ:=fun x=>by
    rw[<- B9,B0 (Bs _) z.le,<-Bp (Bc g7.le _)];refine B7 ?_;by_cases hz:‖g x-b x‖=0
    · rw[hz,Fs z.ne',Dl]
    · have gv:0<‖g x-b x‖:=Hn (Bs _) (Pj hz)
      have qz:‖g x-b x‖^q=‖g x-b x‖^(q-1)*‖g x-b x‖:=by rw[<- Real.rpow_add_one gv.ne',Tz]
      rw[qz];exact Bi (Fo gv.le (w4 x) (by linarith)) gv.le
   calc
    ∫⁻ x in h6,‖g x-b x‖ₑ^q≤∫⁻ x in h6,ofReal (H^(q-1))*‖g x-b x‖ₑ:=G3 vf
    _ = ofReal (H^(q-1))*∫⁻ x in h6,‖g x-b x‖ₑ:=lintegral_const_mul'' _ (h9.aestronglyMeasurable.sub (h5.mono_measure Cc)).enorm
    _ ≤ ofReal (H^(q-1))*(ofReal τ*(volume h6)^((1:J)/2)):=Ca qu _
  have wa:ofReal (H^(q-1))*(ofReal τ*(volume h6)^((1:J)/2))<ofReal ((ε/3)^q):=by
   have wm:(volume h6)^((1:J)/2)=ofReal ((volume h6).toReal^((1:J)/2)):=by
    rw[<- B0 Dh (by positivity),
     Dy wh.ne]
   rw[wm,<-Bp gq.le,<-Bp (Bc g7.le _)];refine (Tp (D3 w q)).mpr ?_;have gy:0<H^(q-1)*(volume h6).toReal^((1:J)/2)+1:=by positivity
   have wd:H^(q-1)*(τ*(volume h6).toReal^((1:J)/2))≤(ε/4)^q:=by
    dsimp only[τ];have gb:H^(q-1)*((ε/4)^q/(H^(q-1)*(volume h6).toReal^((1:J)/2)+1)*(volume h6).toReal^((1:J)/2))=(ε/4)^q*((H^(q-1)*(volume h6).toReal^((1:J)/2))/(H^(q-1)*(volume h6).toReal^((1:J)/2)+1)):=by ring
    rw[gb];refine O7 (Bc (by positivity) q) ?_
    rw[div_le_one gy];linarith
   exact Dv wd (Pv (by positivity) (by linarith) z)
  rw[B2 hw hb,ha]
  calc
   (∫⁻ x in Ω,‖g x-b x‖ₑ^q)^(1/q)<(ofReal ((ε/3)^q))^(1/q):=Ot (Dv wc wa) (by positivity)
   _ = ofReal (ε/3):=by
    rw[B0 (Bc w.le _) (by positivity),
     <- C7 w.le,Go z.ne',F6]
 let S:J:=R+3*η/5
 have va:0<S:=by positivity
 let a:O d:=A5 fun i=>e.ofLp i-S
 let γ:J:=(ε/4)/((2*S)^2)
 have g8:0<γ:=by positivity
 have qo:UniformContinuousOn g h6:=(Bh e (R+η)).uniformContinuousOn_of_continuous h9.continuousOn;obtain⟨ρ,gr,qw⟩:=Metric.uniformContinuousOn_iff.mp qo γ g8;let ho:J:=min (ρ/2) (η/4)
 have w5:0<ho:=lt_min (by positivity) (by positivity)
 obtain⟨N,q1⟩:=Hi (2*S*√ (d:J)/ho);have go:0<N:=by
  by_contra h0;push_neg at h0
  have vm:N=0:=Nat.eq_zero_of_le_zero h0;subst vm;simp only[Ec] at q1;have:(0:J)<2*S*√ (d:J)/ho:=by positivity
  linarith
 let L:J:=2*S/(N:J)
 have h8:0<L:=by positivity
 have hk:L*√ (d:J)<ho:=by
  dsimp only[L];have q0:(0:J)<(N:J):=by exact_mod_cast go
  rw[Iy,Lt q0];have h1:=(Lt w5).mp q1;linarith
 let l:(Fin d->Fin N)->DyadicCube d:=fun u =>
  { c:=A5 fun i=>a.ofLp i+(u i:J)*L
    s:=L
    p:=h8 }
 have g2:Ao fun idx₁ idx₂=>Disjoint (l idx₁).S (l idx₂).S:=by
  intro idx₁ idx₂ hne;rw[disjoint_left];intro x hx₁ hx₂;have vi:∃i:Fin d,idx₁ i≠idx₂ i:=by by_contra qh;push_neg at qh;exact hne (funext qh)
  obtain⟨i,hi⟩:=vi;have h1:=hx₁ i;have h2:=hx₂ i;simp only[l,DyadicCube.S,Zo,Tr] at h1 h2;rcases H9 hi with ga | hgt
  · have w1:((idx₁ i:ℕ):J)+1≤((idx₂ i:ℕ):J):=by exact_mod_cast Nat.succ_le_of_lt ga
    nlinarith
  · have w1:((idx₂ i:ℕ):J)+1≤((idx₁ i:ℕ):J):=by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith
 have h7:∀(u:Fin d->Fin N) (x:O d),x∈(l u).S->dist x (l u).c≤L*√ (d:J):=by
  intro u x hx;rw[H2,Fx];have gt:∑i:Fin d,‖(x-(l u).c).ofLp i‖^2≤(d:J)*L^2:=by
   calc
    ∑i:Fin d,‖(x-(l u).c).ofLp i‖^2≤∑_i:Fin d,L^2:=by
     refine C5 fun i _=>?_
     have hi:=hx i;simp only[l,DyadicCube.S,Zo,Tr] at hi;rw[Iv,Hz,Bb,D9 (by linarith)]
     nlinarith
    _ = (d:J)*L^2:=by simp
  calc
   √ (∑i:Fin d,‖(x-(l u).c).ofLp i‖^2)≤√ ((d:J)*L^2):=Du gt
   _ = L*√ (d:J):=by rw[Ln (by positivity),G4 h8.le,Fa]
 have g9:∀u:Fin d->Fin N,(∃y∈(l u).S,y∈A7 e (R+η/2))->(l u).S⊆h6/\(l u).c∈h6:=by
  intro u ⟨y,hyQ,hyB⟩;rw[Metric.mem_closedBall] at hyB;have hdc:dist (l u).c e≤R+3*η/4:=by
   have h1:=P2 (l u).c y e;have h2:dist (l u).c y≤L*√ (d:J):=by rw[dist_comm];exact h7 u y hyQ
   have h3:L*√ (d:J)<η/4:=lt_of_lt_of_le hk (min_le_right _ _);linarith
  refine⟨fun x hx=>?_,Metric.mem_closedBall.mpr (by linarith)⟩
  rw[Metric.mem_closedBall];have h1:=P2 x (l u).c e;have h2:=h7 u x hx;have h3:L*√ (d:J)<η/4:=lt_of_lt_of_le hk (min_le_right _ _);linarith
 have gj:∀x∈A7 e (R+η/2),∃u:Fin d->Fin N,x∈(l u).S:=by
  intro x hx;rw[Metric.mem_closedBall,H2] at hx;have gm:∀i:Fin d,0≤x.ofLp i-a.ofLp i/\x.ofLp i-a.ofLp i<2*S:=fun i=>by
   have v8 : |x.ofLp i-e.ofLp i|≤R+η/2:=by
    have h1:=Dj (x-e) i;rw[Iv,Hz,Bb] at h1;exact h1.trans hx
   rw[Em] at v8;simp only[a,S];constructor <;> linarith
  refine⟨fun i=>⟨Nat.floor ((x.ofLp i-a.ofLp i)/L),?_⟩,fun i=>?_⟩
  · have wu:(x.ofLp i-a.ofLp i)/L<(N:J):=by
     rw[Lt h8];dsimp only[L];have qs:(N:J)≠0:=by exact_mod_cast go.ne'
     have gb:(N:J)*(2*S/(N:J))=2*S:=by field_simp [qs]
     linarith [(gm i).2]
    exact (Nat.floor_lt (div_nonneg (gm i).1 h8.le)).mpr wu
  · simp only[l,DyadicCube.S,Zo,Tr]
    have wt:0≤(x.ofLp i-a.ofLp i)/L:=div_nonneg (gm i).1 h8.le;constructor
    · have w1:=M6 wt
      have:=(Ls h8).mp w1
      linarith
    · have ga:=Ih ((x.ofLp i-a.ofLp i)/L)
      have:=(Lt h8).mp ga
      linarith
 classical
 let G:Finset (Fin d->Fin N):=Finset.univ.filter fun u=>(l u).S⊆Ω/\0 < g ((l u).c)
 let M:ℕ:=G.card
 let Q:Fin M->DyadicCube d:=fun j=>l (G.equivFin.symm j).1
 let c:Fin M->J:=fun j=>g ((Q j).c)
 let v:O d->J:=fun x=>∑j:Fin M,(Q j).S.indicator (fun _=>c j) x
 have qc:∀j,(Q j).S⊆Ω:=fun j=>(Finset.mem_filter.mp (G.equivFin.symm j).2).2.1;have gd:Ao fun j₁ j₂=>Disjoint (Q j₁).S (Q j₂).S:=fun j₁ j₂ hne=>by
  refine g2 ?_
  intro gb;apply hne;exact G.equivFin.symm.injective (Mp gb)
 have w8:∀j,0<c j:=fun j=>(Finset.mem_filter.mp (G.equivFin.symm j).2).2.2;have hu:∀x:O d,
  |g x-v x|≤(Zo a (2*S)).indicator (fun _=>γ) x:=by
  intro x;have gf:∀u:Fin d->Fin N,(l u).S⊆Zo a (2*S):=fun u y hy i=>by
   have hi:=hy i;simp only[l,DyadicCube.S,Zo,Tr] at hi ⊢;have wr:((u i:ℕ):J)+1≤(N:J):=by exact_mod_cast (u i).isLt
   have vl:(N:J)*L=2*S:=by dsimp only[L];field_simp [(show (N:J)≠0 by exact_mod_cast go.ne')]
   constructor
   · linarith only[hi.1,mul_nonneg (De (α:=J) (u i:ℕ)) h8.le]
   · have v2:(((u i:ℕ):J)+1)*L≤(N:J)*L:=Bi wr h8.le
     linarith only[hi.2,v2,vl]
  by_cases w0:x∈A7 e (R+η/2)
  · obtain⟨u,hp⟩:=gj x w0
    have g0:x∈Zo a (2*S):=gf u hp;rw[Ba g0];have ⟨gh,gl⟩:=g9 u ⟨x,hp,w0⟩;have he:dist x (l u).c<ρ:=lt_trans (Dv (h7 u x hp) hk)
     (Dv (Db _ _) (by linarith only[gr]:ρ/2<ρ))
    have hl : |g x-g ((l u).c)|<γ:=by simpa [G5] using qw x (gh hp) (l u).c gl he
    by_cases w2:u∈G
    · let j0:Fin M:=G.equivFin ⟨u,w2⟩
      have wz:Q j0=l u:=by
       dsimp only[Q,j0];rw[Equiv.symm_apply_apply]
      have hs:v x=g ((l u).c):=by
       dsimp only[v];rw[Fe j0]
       · rw[Ba (by rw[wz];exact hp)];dsimp only[c];rw[wz]
       · intro j _ wq
         refine B6 ?_ _
         intro gi;exact Set.disjoint_left.mp (gd wq) gi (by rw[wz];exact hp)
       · intro h;exact absurd (Bj j0) h
      rw[hs];exact hl.le
    · have gn:v x=0:=by
       dsimp only[v];refine D7 fun j _=>B6 ?_ _;intro gi;have wp:(G.equivFin.symm j).1≠u:=fun gb=>w2 (gb ▸ (G.equivFin.symm j).2);exact Set.disjoint_left.mp (g2 wp) gi hp
      have g4:g ((l u).c)=0:=by
       have q5:(l u).S⊆Ω:=gh.trans g1;have wo:¬ (0 < g ((l u).c)):=fun gv=>w2 (Finset.mem_filter.mpr ⟨Bj _,q5,gv⟩);linarith only[wo,(hq ((l u).c)).1]
      rw[gn,<-g4];exact hl.le
  · have v4:g x=0:=hc x w0
    by_cases ws:∃j:Fin M,x∈(Q j).S
    · obtain⟨j,gi⟩:=ws
      have g0:x∈Zo a (2*S):=gf _ gi;rw[Ba g0];have hs:v x=c j:=by
       dsimp only[v];rw[Fe j]
       · rw[Ba gi]
       · intro j' _ wq
         exact B6 (fun hxj'=>Set.disjoint_left.mp (gd wq) hxj' gi) _
       · intro h;exact absurd (Bj j) h
      rw[hs];have hf:(Q j).c∈A7 e (R+η/2):=by
       by_contra v0
       have:=hc ((Q j).c) v0
       linarith only[this,w8 j]
      have gz:x∈h6/\(Q j).c∈h6:=by
       rw[Metric.mem_closedBall] at hf;have h1:=P2 x (Q j).c e;have h2:=h7 _ x gi;have h3:L*√ (d:J)<η/4:=lt_of_lt_of_le hk (min_le_right _ _);exact⟨Metric.mem_closedBall.mpr (by linarith only[h1,h2,h3,hf,gs]),Metric.mem_closedBall.mpr (by linarith only[hf,gs])⟩
      have he:dist x (Q j).c<ρ:=lt_trans (Dv (h7 _ x gi) hk)
       (Dv (Db _ _) (by linarith only[gr]:ρ/2<ρ))
      have hl : |g x-g ((Q j).c)|<γ:=by simpa [G5] using qw x gz.1 (Q j).c gz.2 he
      exact hl.le
    · push_neg at ws
      have wv:v x=0:=D7 fun j _=>B6 (ws j) _;rw[v4,wv,Mv,Ok];by_cases g0:x∈Zo a (2*S)
      · rw[Ba g0];exact g8.le
      · rw[B6 g0]
 have g3:eLpNorm (fun x=>g x-v x) qE μ<ofReal (ε/3):=by
  have w9:volume (Zo a (2*S))=ofReal ((2*S)^d):=Zy a (by positivity)
  have w1:eLpNorm (fun x=>g x-v x) qE μ≤ofReal (γ*(2*S)^2):=by
   refine (Df _ Cc).trans ?_
   rw[B2 hw hb,ha];have qj:∫⁻ x,‖g x-v x‖ₑ^q≤∫⁻ x in Zo a (2*S),ofReal γ^q:=by
    rw[<- Dr (Za a (2*S))];refine G3 fun x=>?_;have wg:=hu x;by_cases hx:x∈Zo a (2*S)
    · rw[Ba hx] at wg ⊢
      refine Bf ?_ z.le
      rw[<- B9,Bb];exact B7 wg
    · rw[B6 hx] at wg ⊢
      have h0:g x-v x=0:=abs_nonpos_iff.mp wg;rw[h0,H8,Cz z]
   calc
    (∫⁻ x,‖g x-v x‖ₑ^q)^(1/q)≤(∫⁻ x in Zo a (2*S),ofReal γ^q)^(1/q):=Bf qj (by positivity)
    _ = (ofReal γ^q*ofReal ((2*S)^d))^(1/q):=by rw[Gn,w9]
    _ = ofReal γ*ofReal ((2*S)^d)^(1/q):=by
     rw[Bq _ _ (by positivity),<-Bt,
      Go z.ne',Ch]
    _ = ofReal (γ*(2*S)^2):=by
     rw[B0 (F3 (by positivity) d) (by positivity),
      <- Bu (2*S) d,<-C7 (by positivity),
      show (d:J)*(1/q)=2 by dsimp only[q];field_simp [q8.ne'],
      Cq,<-Bp g8.le]
  refine Dv w1 ((Tp w).mpr ?_)
  dsimp only[γ];have qd:(2*S)^2≠0:=by positivity
  rw[Iu _ qd];linarith only[hε]
 have hg:Ac v μ:=Ce Ad fun j _=>aestronglyMeasurable_const.indicator (Za _ _);have qg:eLpNorm (fun x=>V x-v x) qE μ<ofReal ε:=by
  have q6:(fun x=>V x-v x)=(fun x=>(V x-b x)+((b x-g x)+(g x-v x))):=by ext x;ring
  rw[q6];have h1:=D4
   (hv.aestronglyMeasurable.sub (hm hj))
   (((hm hj).sub (h9.aestronglyMeasurable.mono_measure Cc)).add ((h9.aestronglyMeasurable.mono_measure Cc).sub hg))
   gu
  have h2:=D4
   ((hm hj).sub (h9.aestronglyMeasurable.mono_measure Cc))
   ((h9.aestronglyMeasurable.mono_measure Cc).sub hg)
   gu
  have qy:eLpNorm (fun x=>b x-g x) qE μ=eLpNorm (fun x=>g x-b x) qE μ:=by
   have:(fun x=>b x-g x)=-(fun x=>g x-b x):=by ext x;simp
   rw[this,Ic]
  have gt:eLpNorm (fun x=>V x-b x) qE μ+(eLpNorm (fun x=>g x-b x) qE μ+eLpNorm (fun x=>g x-v x) qE μ)<ofReal (ε/3)+(ofReal (ε/3)+ofReal (ε/3)):=ENNReal.add_lt_add g5 (ENNReal.add_lt_add gk g3);have h3:ofReal (ε/3)+(ofReal (ε/3)+ofReal (ε/3))=ofReal ε:=by
   rw[<- Cx w.le w.le,<-Cx w.le (by positivity)]
   congr 1;ring
  rw[h3] at gt;exact Dv (h1.trans (Cj le_rfl (by rw[<- qy];exact h2))) gt
 refine⟨M,Q,c,qc,gd,w8,?_⟩
 have gx:Ac (fun x=>V x-v x) μ:=hv.aestronglyMeasurable.sub hg;change lpNorm (fun x=>V x-v x) qE μ<ε;rw[Z0 gx];exact Tf qg
lemma Xd {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 {V:O d->J}
 (n:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (k:Ae V (ofReal ((d:J)/2)) (volume.restrict Ω)) :
 weylCoefficient Ω V=ofReal ((((volume (A6 (0:O d) 1)).toReal/(2*Av)^d)^(1/(d:J)))*(lpNorm V (ofReal ((d:J)/2)) (volume.restrict Ω))^((1:J)/2)):=by
 have m:(0:J)<(d:J):=by positivity
 let q:J:=(d:J)/2
 have a:0<q:=by positivity
 have g:ofReal q≠0:=(ENNReal.ofReal_pos.mpr a).ne';have e:ofReal q≠⊤:=Bo;have c:(ofReal q).toReal=q:=Be a.le;have f:∫⁻ x in Ω,ofReal ((V x)^q)=(eLpNorm V (ofReal q) (o Ω))^q:=by
  rw[B2 g e,c,<-Bt,F7 a.ne',Ch];refine D6 ?_;filter_upwards [n] with x hx;rw[<- B9,Bd hx,B0 hx a.le]
 have b:volume (A6 (0:O d) 1)≠⊤:=measure_ball_lt_top.ne;have j:volume (A6 (0:O d) 1)/ofReal ((2*Av)^d)=ofReal ((volume (A6 (0:O d) 1)).toReal/(2*Av)^d):=by rw[Ea (by positivity),Dy b]
 have l:(eLpNorm V (ofReal q) (o Ω))^((1:J)/2)=ofReal ((lpNorm V (ofReal q) (o Ω))^((1:J)/2)):=by
  rw[Z0 k.aestronglyMeasurable,<-B0 Dh (by positivity),
   Dy k.eLpNorm_lt_top.ne]
 unfold weylCoefficient;rw[f,j,Bq _ _ (by positivity),
  <- Bt,show q*(1/(d:J))=(1:J)/2 by dsimp only[q];field_simp [m.ne'],
  l,B0 (by positivity) (by positivity),
  <- Bp (Bc (by positivity) _)]
lemma W9 {θ:J} (e:0<θ) (l:θ<1/2):Tendsto (fun k:ℕ=>((k:J)+1)/(((k-Nat.floor (θ*(k:J)):ℕ):J)+1))
 atTop (𝓝 ((1-θ)⁻¹)) /\
 Tendsto (fun k:ℕ=>((k:J)+1)/((Nat.floor (θ*(k:J)):J)+1))
  atTop (𝓝 (θ⁻¹)) /\
 Tendsto (fun k:ℕ=>((k:J)+1)/(((k+Nat.floor (θ*(k:J)):ℕ):J)+1))
  atTop (𝓝 ((1+θ)⁻¹)):=by
 refine⟨?_,?_,?_⟩
 · have d:∀k:ℕ,Nat.floor (θ*(k:J))≤k:=fun k=>Pd (by nlinarith [De (α:=J) k])
   have c:Tendsto (fun k:ℕ=>(((k-Nat.floor (θ*(k:J)):ℕ):J)+1)/((k:J)+1))
    atTop (𝓝 (1-θ)):=by
    refine I6
     (g:=fun k:ℕ=>(1-θ)+θ*(1/((k:J)+1)))
     (h:=fun k:ℕ=>(1-θ)+(θ+1)*(1/((k:J)+1))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · refine B4 fun k=>?_
      have j:=M6 (by positivity:0≤θ*(k:J))
      have f:((k-Nat.floor (θ*(k:J)):ℕ):J)=(k:J)-(Nat.floor (θ*(k:J)):J):=L6 (d k);rw[f];have a:(0:J)<(k:J)+1:=by positivity
      rw[Ls a];have b:((1-θ)+θ*(1/((k:J)+1)))*((k:J)+1)=(k:J)+1-θ*(k:J):=by field_simp [a.ne'];ring
      rw[b];linarith
    · refine B4 fun k=>?_
      have j:=Ih (θ*(k:J));have f:((k-Nat.floor (θ*(k:J)):ℕ):J)=(k:J)-(Nat.floor (θ*(k:J)):J):=L6 (d k);rw[f];have a:(0:J)<(k:J)+1:=by positivity
      rw[L4 a];have b:((1-θ)+(θ+1)*(1/((k:J)+1)))*((k:J)+1)=(k:J)+2-θ*(k:J):=by field_simp [a.ne'];ring
      rw[b];linarith
   exact (c.inv₀ (by linarith:(1-θ)≠0)).congr fun k=>En _ _
 · have c:Tendsto (fun k:ℕ=>((Nat.floor (θ*(k:J)):J)+1)/((k:J)+1))
    atTop (𝓝 θ):=by
    refine I6
     (g:=fun k:ℕ=>θ-θ*(1/((k:J)+1)))
     (h:=fun k:ℕ=>θ+(1-θ)*(1/((k:J)+1))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · refine B4 fun k=>?_
      have j:=Ih (θ*(k:J));have a:(0:J)<(k:J)+1:=by positivity
      rw[Ls a];have b:(θ-θ*(1/((k:J)+1)))*((k:J)+1)=θ*(k:J):=by field_simp [a.ne'];ring
      rw[b];linarith
    · refine B4 fun k=>?_
      have j:=M6 (by positivity:0≤θ*(k:J))
      have a:(0:J)<(k:J)+1:=by positivity
      rw[L4 a];have b:(θ+(1-θ)*(1/((k:J)+1)))*((k:J)+1)=θ*(k:J)+1:=by field_simp [a.ne'];ring
      rw[b];linarith
   exact (c.inv₀ e.ne').congr fun k=>En _ _
 · have c:Tendsto (fun k:ℕ=>(((k+Nat.floor (θ*(k:J)):ℕ):J)+1)/((k:J)+1))
    atTop (𝓝 (1+θ)):=by
    refine I6
     (g:=fun k:ℕ=>(1+θ)-(1+θ)*(1/((k:J)+1)))
     (h:=fun k:ℕ=>(1+θ)-θ*(1/((k:J)+1))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (Bz (𝕜:=J)))
    · refine B4 fun k=>?_
      have j:=Ih (θ*(k:J));have a:(0:J)<(k:J)+1:=by positivity
      rw[O6,Ls a];have b:((1+θ)-(1+θ)*(1/((k:J)+1)))*((k:J)+1)=(1+θ)*(k:J):=by field_simp [a.ne'];ring
      rw[b];linarith
    · refine B4 fun k=>?_
      have j:=M6 (by positivity:0≤θ*(k:J))
      have a:(0:J)<(k:J)+1:=by positivity
      rw[O6,L4 a];have b:((1+θ)-θ*(1/((k:J)+1)))*((k:J)+1)=(k:J)+θ*(k:J)+1:=by field_simp [a.ne'];ring
      rw[b];linarith
   exact (c.inv₀ (by positivity:(1+θ)≠0)).congr fun k=>En _ _
lemma Wv {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 {V:O d->J}
 (n:Ae V (ofReal ((d:J)/2)) (volume.restrict Ω))
 {M:ℕ} (Q:Fin M->DyadicCube d) (c:Fin M->J)
 (ho:∀j,(Q j).S⊆Ω)
 (h7:Ao fun j₁ j₂=>Disjoint (Q j₁).S (Q j₂).S)
 (t:∀j,0<c j) {δ:J}
 (v:lpNorm (fun x=>V x-∑j:Fin M,(Q j).S.indicator (fun _=>c j) x) (ofReal ((d:J)/2)) (volume.restrict Ω)<δ) :
 let e:O d->J:=fun x=>∑j:Fin M,(Q j).S.indicator (fun _=>c j) x
 let h9:J:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d)^(1/(d:J))
 let u:J:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)^(1/(d:J))
 Ae e (ofReal ((d:J)/2)) (volume.restrict Ω) /\
 |u-h9*(lpNorm V (ofReal ((d:J)/2)) (volume.restrict Ω))^((1:J)/2)| ≤
  h9*δ^((1:J)/2) /\
 lpNorm (fun x=>|V x-e x|) (ofReal ((d:J)/2)) (volume.restrict Ω)<δ:=by
 intro e h9 u;have hn:(0:J)<(d:J):=by positivity
 have hs:(3:J)≤(d:J):=by exact_mod_cast hd
 let q:J:=(d:J)/2
 have w:0<q:=by positivity
 have hm:(1:J)≤q:=by dsimp only[q];linarith
 let qE:Z:=ofReal q
 have y:qE≠0:=(ENNReal.ofReal_pos.mpr w).ne';have m:qE≠⊤:=Bo;have h4:(1:Z)≤qE:=by rw[<- Dx];exact B7 hm
 have h3:qE.toReal=q:=Be w.le;let μ:Measure (O d):=o Ω
 have h6:0<h9:=by
  refine D3 (div_pos ?_ (by positivity)) _
  exact Mf (Gx volume (0:O d) zero_lt_one).ne' measure_ball_lt_top.ne
 have g:Ac e μ:=Ce Ad fun j _=>aestronglyMeasurable_const.indicator (Za _ _);have k:Ae e qE μ:=by
  have hg:Ae e qE volume:=by
   refine Hp Ad fun j _=>?_
   have h1:Ae (fun _:O d=>c j) qE (o (Q j).S):=by
    haveI:IsFiniteMeasure (o (Q j).S):=by
     constructor;rw[C8,DyadicCube.S,Zy _ (Q j).p.le]
     exact ENNReal.ofReal_lt_top
    exact On (c j)
   exact (Cr (Za (Q j).c (Q j).s)).mpr h1
  exact hg.mono_measure Cc
 have hc:u=h9*(lpNorm e qE μ)^((1:J)/2):=by
  have h5:∫⁻ x in Ω,‖e x‖ₑ^q=ofReal (∑j:Fin M,(c j)^q*(Q j).s^d):=by
   have hw:∀x:O d,‖e x‖ₑ^q=∑j:Fin M,(Q j).S.indicator (fun _=>ofReal ((c j)^q)) x:=fun x=>by
    by_cases he:∃j:Fin M,x∈(Q j).S
    · obtain⟨j,hl⟩:=he
      have h1:e x=c j:=by
       dsimp only[e];rw[Fe j]
       · exact Ba hl _
       · intro j' _ hj;exact B6
          (fun hxj'=>Set.disjoint_left.mp (h7 hj) hxj' hl) _
       · intro h;exact absurd (Bj j) h
      have h2:∑j':Fin M,(Q j').S.indicator (fun _=>ofReal ((c j')^q)) x=ofReal ((c j)^q):=by
       rw[Fe j]
       · exact Ba hl _
       · intro j' _ hj;exact B6
          (fun hxj'=>Set.disjoint_left.mp (h7 hj) hxj' hl) _
       · intro h;exact absurd (Bj j) h
      rw[h1,h2,<-B9,Bd (t j).le,B0 (t j).le w.le]
    · push_neg at he
      have h1:e x=0:=D7 fun j _=>B6 (he j) _;have h2:∑j':Fin M,(Q j').S.indicator (fun _=>ofReal ((c j')^q)) x=0:=D7 fun j _=>B6 (he j) _;rw[h1,h2,H8,Cz w]
   simp_rw[hw];have hf:∀j:Fin M,0≤(c j)^q*(Q j).s^d:=fun j=>mul_nonneg (Bc (t j).le _) (F3 (Q j).p.le _);rw[lintegral_finset_sum _ fun j _=>measurable_const.indicator (show Aj (Q j).S from Za _ _)];rw[Tn fun j _=>hf j];refine Br rfl fun j _=>?_;rw[Dr (show Aj (Q j).S from Za _ _),Gn,Ds (show Aj (Q j).S from Za _ _),Set.inter_eq_left.mpr (ho j),DyadicCube.S,Zy _ (Q j).p.le,<-Bp (Bc (t j).le _)]
  have r:0≤∑j:Fin M,(c j)^q*(Q j).s^d:=Cl fun j _=>mul_nonneg (Bc (t j).le _) (F3 (Q j).p.le _);have hh:lpNorm e qE μ=(∑j:Fin M,(c j)^q*(Q j).s^d)^(1/q):=by
   rw[Z0 g,B2 y m,h3,h5,B0 r (by positivity),
    Be (Bc r _)]
  dsimp only[u,h9];rw[Lo (by positivity) r,hh,
   <- C7 r,
   show (1/q)*((1:J)/2)=1/(d:J) by dsimp only[q];field_simp [hn.ne']]
 have l:Ac (fun x=>V x-e x) μ:=n.aestronglyMeasurable.sub g;have z : |u-h9*(lpNorm V qE μ)^((1:J)/2)|≤h9*δ^((1:J)/2):=by
  rw[hc,<-Ou,Fw,G8 h6];refine B5 ?_ h6.le;have h0 : |lpNorm e qE μ-lpNorm V qE μ|≤δ:=by
   have hq:eLpNorm e qE μ≤eLpNorm V qE μ+eLpNorm (fun x=>V x-e x) qE μ:=by
    have hi:e=V+-(fun x=>V x-e x):=by ext x;simp
    calc
     eLpNorm e qE μ=eLpNorm (V+-(fun x=>V x-e x)) qE μ:=by conv_lhs=>rw[hi]
     _ ≤ eLpNorm V qE μ+eLpNorm (-(fun x=>V x-e x)) qE μ:=D4 n.aestronglyMeasurable l.neg h4
     _ = eLpNorm V qE μ+eLpNorm (fun x=>V x-e x) qE μ:=by rw[Ic]
   have hp:eLpNorm V qE μ≤eLpNorm e qE μ+eLpNorm (fun x=>V x-e x) qE μ:=by
    have hi:V=e+(fun x=>V x-e x):=by ext x;simp
    calc
     eLpNorm V qE μ=eLpNorm (e+(fun x=>V x-e x)) qE μ:=by conv_lhs=>rw[hi]
     _ ≤ eLpNorm e qE μ+eLpNorm (fun x=>V x-e x) qE μ:=D4 g l h4
   have f:eLpNorm (fun x=>V x-e x) qE μ≠⊤:=(n.sub k).eLpNorm_lt_top.ne;have hu:=Cv (ENNReal.add_ne_top.mpr ⟨n.eLpNorm_lt_top.ne,f⟩) hq;have ht:=Cv (ENNReal.add_ne_top.mpr ⟨k.eLpNorm_lt_top.ne,f⟩) hp;rw[L0 n.eLpNorm_lt_top.ne f] at hu;rw[L0 k.eLpNorm_lt_top.ne f] at ht;have hk:(eLpNorm (fun x=>V x-e x) qE μ).toReal<δ:=by rw[<- Z0 l];exact v
   rw[Z0 g,Z0 n.aestronglyMeasurable];rw[Em];constructor <;> linarith
  have hz:∀a b:J,0≤a->0≤b->|a^((1:J)/2)-b^((1:J)/2)|≤|a-b|^((1:J)/2):=by
   intro a b ha hb;rw[<- D8,<-D8,<-D8];have hv : |√ a-√ b|^2≤|a-b|:=by
    rw[Hu];rcases N5 a b with h | h
    · rw[abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      have hx:√ a≤√ b:=Du h;nlinarith [Cs ha,Cs hb,Cd a,Cd b]
    · rw[D9 (sub_nonneg.mpr h)]
      have hx:√ b≤√ a:=Du h;nlinarith [Cs ha,Cs hb,Cd a,Cd b]
   calc
    |√ a-√ b|=√ (|√ a-√ b|^2):=(G4 (C6 _)).symm
    _ ≤ √ |a-b|:=Du hv
  exact (hz _ _ Gc Gc).trans (Fo (C6 _) h0 (by positivity))
 have h8:lpNorm (fun x=>|V x-e x|) qE μ<δ:=by
  have hr:Ae (fun x=>|V x-e x|) qE μ:=(n.sub k).abs;have hy:lpNorm (fun x=>|V x-e x|) qE μ=lpNorm (fun x=>V x-e x) qE μ:=by
   rw[Z0 hr.aestronglyMeasurable,Z0 l,B2 y m,B2 y m];congr 2;refine Cn fun x=>?_;rw[<- B9,<-B9,Bb,Bb,abs_abs]
  rw[hy];exact v
 exact⟨k,z,h8⟩
theorem Xp {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {V:O d->J}
 (h7:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (v:Ae V (ofReal ((d:J)/2)) (volume.restrict Ω)) :
 Tendsto (fun k:ℕ=>ofReal (((k:J)+1)^(1/(d:J))*A8 Ω V (k+1)))
  atTop (𝓝 (weylCoefficient Ω V)):=by
 have wi:(0:J)<(d:J):=by positivity
 have wf:(3:J)≤(d:J):=by exact_mod_cast hd
 let q:J:=(d:J)/2
 have g8:0<q:=by positivity
 have gu:(1:J)≤q:=by dsimp only[q];linarith
 let qE:Z:=ofReal q
 have wd:qE≠0:=(ENNReal.ofReal_pos.mpr g8).ne';have w0:qE≠⊤:=Bo;have we:(1:Z)≤qE:=by rw[<- Dx];exact B7 gu
 have gz:qE.toReal=q:=Be g8.le;let μ:Measure (O d):=o Ω
 let g0:J:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d)^(1/(d:J))
 have gp:0 < g0:=by
  refine D3 (div_pos ?_ (by positivity)) _
  exact Mf (Gx volume (0:O d) zero_lt_one).ne' measure_ball_lt_top.ne
 let W:J:=g0*(lpNorm V qE μ)^((1:J)/2)
 have w8:0≤W:=mul_nonneg gp.le (Bc Gc _);rw[Xd hd h7 v];refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_;obtain⟨y,hl,wg⟩:=Wk hd hΩ;obtain⟨wj,w,l⟩:=Y5 hd hΩ;rw[Metric.tendsto_atTop];intro ε hε;have ge:Tendsto (fun θ:J=>(1-θ)^(-(1/(d:J)))) (𝓝[>] 0) (𝓝 1):=by
  have hc:ContinuousAt (fun θ:J=>(1-θ)^(-(1/(d:J)))) 0:=(continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Hw (by norm_num))
  simpa using hc.tendsto.mono_left P9
 have gf:Tendsto (fun θ:J=>(1+θ)^(-(1/(d:J)))) (𝓝[>] 0) (𝓝 1):=by
  have hc:ContinuousAt (fun θ:J=>(1+θ)^(-(1/(d:J)))) 0:=(continuousAt_const.add continuousAt_id).rpow continuousAt_const (Hw (by norm_num))
  simpa using hc.tendsto.mono_left P9
 let a:J:=min (ε/(16*(W+ε+1))) (1/4)
 have h9:0<a:=lt_min (by positivity) (by norm_num)
 have gx:∀ᶠ θ:J in 𝓝[>] 0,0<θ/\θ<1/2/\(1-θ)^(-(1/(d:J)))<1+a/\1-a<(1+θ)^(-(1/(d:J))):=by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:J)<1/2),
   ge.eventually (Th (by linarith:(1:J)<1+a)),
   gf.eventually (N6 (by linarith:1-a<(1:J)))] with θ h1 h2 h3
  exact⟨h1.1,h1.2,h2,h3⟩
 obtain⟨θ,hs,hm,gr,gs⟩:=gx.exists;let g:J:=(2/θ)^(1/(d:J))*y+2*g0+1
 have hg:0 < g:=by positivity
 let δ:J:=(ε/(16*g))^2
 have gi:0<δ:=by positivity
 have hj:δ^((1:J)/2)=ε/(16*g):=by dsimp only[δ];rw[<- D8,G4 (by positivity)]
 obtain⟨M,Q,c,ho,hf,h8,ht⟩:=W5 hd hΩ h7 v gi;let t:O d->J:=fun x=>∑j:Fin M,(Q j).S.indicator (fun _=>c j) x
 have b:∀x,0≤t x:=fun x=>Cl fun j _=>Gt (fun _ _=>(h8 j).le) x;have z:Ac t μ:=Ce Ad fun j _=>aestronglyMeasurable_const.indicator (Za _ _);let e:J:=((volume (A6 (0:O d) 1)).toReal/(2*Av)^d*∑j:Fin M,(c j)^((d:J)/2)*(Q j).s^d)^(1/(d:J))
 let D:O d->J:=fun x=>|V x-t x|
 have hq:∀ᵐ x ∂μ,0≤D x:=B4 fun x=>C6 _;obtain⟨p,hh,hz⟩:=Wv hd v Q c ho hf h8 ht;have hr:Ae D qE μ:=(v.sub p).abs;have n : |e-W|<ε/8:=by
  have h1:g0*δ^((1:J)/2)<ε/8:=by
   rw[hj];have gv:g0/g≤1:=(div_le_one hg).mpr (by
    dsimp only[g];linarith [mul_nonneg (Bc (by positivity:(0:J)≤2/θ) (1/(d:J))) hl.le])
   have g5:g0*(ε/(16*g))=(ε/16)*(g0/g):=by ring
   rw[g5];have h2:(ε/16)*(g0/g)≤ε/16:=O7 (by positivity) gv
   linarith
  exact Dv hh h1
 have hp:(fun x=>|t x-V x|)=D:=by ext x;dsimp only[D];exact M5 _ _
 have g9:=Wu hd hΩ Q c ho hf h8 (ε/16) (by positivity)
 have ga:=Wt hd hΩ (Mn ((d:J)/2))
  (B4 b) p Q c ho hf h8
  (B4 fun _=>le_rfl) (ε/16) (by positivity)
 obtain⟨g1,wa⟩:=Filter.eventually_atTop.mp g9;obtain⟨gq,wb⟩:=Filter.eventually_atTop.mp ga;obtain⟨g2,hv,g3⟩:=W9 hs hm;have gj:Tendsto (fun k:ℕ=>(((k:J)+1)/(((k-Nat.floor (θ*(k:J)):ℕ):J)+1))^(1/(d:J)))
  atTop (𝓝 ((1-θ)^(-(1/(d:J))))):=by
  have g5:(1-θ)⁻¹^(1/(d:J))=(1-θ)^(-(1/(d:J))):=by rw[P3 (by linarith),Iq (by linarith)]
  rw[<- g5];exact (Lz _ _ (Hw (N9 (by linarith)))).tendsto.comp g2
 have gk:Tendsto (fun k:ℕ=>(((k:J)+1)/(((k+Nat.floor (θ*(k:J)):ℕ):J)+1))^(1/(d:J)))
  atTop (𝓝 ((1+θ)^(-(1/(d:J))))):=by
  have g5:(1+θ)⁻¹^(1/(d:J))=(1+θ)^(-(1/(d:J))):=by rw[P3 (by positivity),Iq (by positivity)]
  rw[<- g5];exact (Lz _ _ (Hw (by positivity))).tendsto.comp g3
 have gb:Tendsto (fun k:ℕ=>(((k:J)+1)/((Nat.floor (θ*(k:J)):J)+1))^(1/(d:J)))
  atTop (𝓝 (θ⁻¹^(1/(d:J)))) :=
  (Lz _ _ (Hw (by positivity))).tendsto.comp hv
 have hx:∀ᶠ k:ℕ in atTop,g1≤k-Nat.floor (θ*(k:J)):=by
  refine Filter.eventually_atTop.mpr ⟨2*g1+2,fun k hk=>?_⟩
  have gv:Nat.floor (θ*(k:J))≤k-g1:=by
   refine Pd ?_
   rw[L6 (by omega)]
   have hk':(2*g1+2:J)≤(k:J):=by exact_mod_cast hk
   nlinarith
  omega
 have hy:∀ᶠ k:ℕ in atTop,gq≤k+Nat.floor (θ*(k:J)):=Filter.eventually_atTop.mpr ⟨gq,fun k hk=>by omega⟩
 have gg:θ⁻¹^(1/(d:J))<(2/θ)^(1/(d:J)):=by
  refine Pv (by positivity) ?_ (by positivity)
  rw[inv_eq_one_div];exact div_lt_div_of_pos_right (by norm_num) hs
 have go:∀ᶠ k:ℕ in atTop,g1≤k-Nat.floor (θ*(k:J))/\gq≤k+Nat.floor (θ*(k:J))/\(((k:J)+1)/(((k-Nat.floor (θ*(k:J)):ℕ):J)+1))^(1/(d:J))<1+a/\1-a<(((k:J)+1)/(((k+Nat.floor (θ*(k:J)):ℕ):J)+1))^(1/(d:J))/\(((k:J)+1)/((Nat.floor (θ*(k:J)):J)+1))^(1/(d:J))<(2/θ)^(1/(d:J)):=by
  filter_upwards [hx,hy,gj.eventually (Th gr),gk.eventually (N6 gs),gb.eventually (Th gg)] with k h1 h2 h3 h4 h5
  exact⟨h1,h2,h3,h4,h5⟩
 obtain⟨wh,w9⟩:=Filter.eventually_atTop.mp go;refine⟨wh,fun k hk=>?_⟩;obtain⟨w6,w7,w2,w3,gt⟩:=w9 k hk;let f:ℕ:=Nat.floor (θ*(k:J))
 have wc:f≤k:=Pd (by nlinarith [De (α:=J) k])
 let hi:ℕ:=k-f
 have gw:hi+f+1=k+1:=by omega
 have gy:((f:J)+1)^(1/(d:J))*A8 Ω D (f+1)≤y*δ^((1:J)/2):=by
  have h1:=wg D (f+1) (by omega) hq hr
  rw[O6,L7] at h1;exact h1.trans (B5 (Fo Gc hz.le (by positivity)) hl.le)
 have he:((k:J)+1)^(1/(d:J))*A8 Ω D (f+1)<ε/8:=by
  have hb:((k:J)+1)^(1/(d:J))=(((k:J)+1)/((f:J)+1))^(1/(d:J))*((f:J)+1)^(1/(d:J)):=by rw[<- Lo (by positivity) (by positivity),Iu _ (by positivity)]
  rw[hb,Cy];have h1:(((k:J)+1)/((f:J)+1))^(1/(d:J))*(((f:J)+1)^(1/(d:J))*A8 Ω D (f+1))≤(2/θ)^(1/(d:J))*(y*δ^((1:J)/2)):=by
   refine G7 gt.le gy
    (mul_nonneg (by positivity) (Zp _ _ _)) (by positivity)
  refine Dv h1 ?_
  rw[<- Cy,hj];have gv:((2/θ)^(1/(d:J))*y)/g≤1:=(div_le_one hg).mpr (by dsimp only[g];linarith)
  have g5:(2/θ)^(1/(d:J))*y*(ε/(16*g))=(ε/16)*(((2/θ)^(1/(d:J))*y)/g):=by ring
  rw[g5];have h2:(ε/16)*(((2/θ)^(1/(d:J))*y)/g)≤ε/16:=O7 (by positivity) gv
  linarith
 have w4:∀m,(Yk Ω V (m+1)).Nonempty:=fun m=>Zr (O5 m)
  (mul_nonneg w.le (Bc Gc _)) fun u hu =>
  (l V q (Mn q) h7 v u hu).2
 have gc:∀m,(Yk Ω t (m+1)).Nonempty:=fun m=>Zr (O5 m)
  (mul_nonneg w.le (Bc Gc _)) fun u hu =>
  (l t q (Mn q) (B4 b) p u hu).2
 have gm:∀m,(Yk Ω D (m+1)).Nonempty:=fun m=>Zr (O5 m)
  (mul_nonneg w.le (Bc Gc _)) fun u hu =>
  (l D q (Mn q) hq hr u hu).2
 have w1:((k:J)+1)^(1/(d:J))*A8 Ω V (k+1)<W+ε:=by
  have ha:=Ya
   v.aestronglyMeasurable z h7 (B4 b)
   (fun u hu=>(l t q (Mn q) (B4 b) p u hu).1)
   (fun u hu=>(l D q (Mn q) hq hr u hu).1)
   (gc hi) (gm f)
  rw[gw] at ha;have hb:=B5 ha (by positivity:0≤((k:J)+1)^(1/(d:J)))
  rw[Ov] at hb;have hn:((k:J)+1)^(1/(d:J))*A8 Ω t (hi+1)≤(1+a)*(e+ε/16):=by
   have gn:((k:J)+1)^(1/(d:J))=(((k:J)+1)/((hi:J)+1))^(1/(d:J))*((hi:J)+1)^(1/(d:J)):=by rw[<- Lo (by positivity) (by positivity),Iu _ (by positivity)]
   rw[gn,Cy];exact G7 w2.le (wa hi w6)
    (mul_nonneg (by positivity) (Zp _ _ _)) (by positivity)
  have g6:e≤W+ε/8:=by linarith [(abs_lt.mp n).2]
  have gh:a*(W+ε+1)≤ε/16:=by
   have h1:a≤ε/(16*(W+ε+1)):=Db _ _;have hw:0<W+ε+1:=by linarith
   calc
    a*(W+ε+1)≤(ε/(16*(W+ε+1)))*(W+ε+1):=Bi h1 hw.le
    _ = ε/16:=by rw[Iy,mul_div_mul_right _ _ hw.ne']
  have g4:(1+a)*(e+ε/16)≤W+3*ε/4:=by
   have h1:e+ε/16≤W+3*ε/16:=by linarith only[g6]
   have h2:a*(e+ε/16)≤a*(W+ε+1):=B5 (by linarith only[h1,hε]) h9.le
   rw[O2,Fi];linarith only[h1,h2,gh,hε]
  linarith only[hb,hn,g4,he,hε]
 have w5:W-ε<((k:J)+1)^(1/(d:J))*A8 Ω V (k+1):=by
  have ha:=Ya
   z v.aestronglyMeasurable (B4 b) h7
   (fun u hu=>(l V q (Mn q) h7 v u hu).1)
   (by rw[hp];exact fun u hu=>(l D q (Mn q) hq hr u hu).1)
   (w4 k) (by rw[hp];exact gm f)
  rw[hp] at ha;have hb:=B5 ha (by positivity:0≤((k:J)+1)^(1/(d:J)))
  rw[Ov] at hb;have hn:(1-a)*(e-ε/16)≤((k:J)+1)^(1/(d:J))*A8 Ω t (k+f+1):=by
   have gn:((k:J)+1)^(1/(d:J))=(((k:J)+1)/(((k+f:ℕ):J)+1))^(1/(d:J))*(((k+f:ℕ):J)+1)^(1/(d:J)):=by rw[<- Lo (by positivity) (by positivity),Iu _ (by positivity)]
   rw[gn,Cy];by_cases gl:e-ε/16≤0
   · have h0:(1-a)*(e-ε/16)≤0:=by
      have:a≤1/4:=min_le_right _ _
      exact Tb (by linarith only[this]) gl
     exact h0.trans (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Zp _ _ _)))
   · push_neg at gl
     have gd:=wb (k+f) w7;exact G7 w3.le gd gl.le (by positivity)
  have g7:W-ε/8≤e:=by linarith [(abs_lt.mp n).1]
  have gh:a*(W+ε+1)≤ε/16:=by
   have h1:a≤ε/(16*(W+ε+1)):=Db _ _;have hw:0<W+ε+1:=by linarith only[w8,hε]
   calc
    a*(W+ε+1)≤(ε/(16*(W+ε+1)))*(W+ε+1):=Bi h1 hw.le
    _ = ε/16:=by rw[Iy,mul_div_mul_right _ _ hw.ne']
  have g4:W-3*ε/4≤(1-a)*(e-ε/16):=by
   have h1:W-3*ε/16≤e-ε/16:=by linarith only[g7]
   have h2:0≤1-a:=by have:a≤1/4:=min_le_right _ _;linarith only[this]
   have h3:(1-a)*(W-3*ε/16)≤(1-a)*(e-ε/16):=B5 h1 h2;have h4:a*W≤a*(W+ε+1):=B5 (by linarith only[hε]) h9.le
   have h5:(1-a)*(W-3*ε/16)=W-3*ε/16-a*W+a*(3*ε/16):=by ring
   have h6:0≤a*(3*ε/16):=by positivity
   linarith only[h3,h4,h5,h6,gh,hε]
  linarith only[hb,hn,g4,he,hε]
 rw[G5,abs_lt];exact⟨by linarith only[w5],by linarith only[w1]⟩
theorem J0 {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {V:O d->J} {p:J} (hp:(d:J)/2≤p)
 (e:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (b:Ae V (ofReal p) (volume.restrict Ω)) :
 Tendsto (fun k:ℕ=>ofReal (((k:J)+1)^(1/(d:J))*A8 Ω V (k+1)))
  atTop (𝓝 (weylCoefficient Ω V)):=by
 have s:(0:J)<(d:J):=by positivity
 let q:J:=(d:J)/2
 have a:0<q:=by positivity
 let qE:Z:=ofReal q
 have y:qE≠0:=(ENNReal.ofReal_pos.mpr a).ne';have g:qE≠⊤:=Bo;have f:qE.toReal=q:=Be a.le;let μ:Measure (O d):=o Ω
 by_cases h5:∫⁻ x in Ω,ofReal ((V x)^q)≠⊤
 ·
  have ho:Ae V qE μ:=by
   refine⟨b.aestronglyMeasurable,?_⟩
   rw[B2 y g,f];have g1:∫⁻ x in Ω,‖V x‖ₑ^q=∫⁻ x in Ω,ofReal ((V x)^q):=by
    refine D6 ?_
    filter_upwards [e] with x hx
    rw[<- B9,Bd hx,B0 hx a.le]
   rw[g1];exact Dk (by positivity) h5
  exact Xp hd hΩ e ho
 ·
  push_neg at h5;have h0:weylCoefficient Ω V=⊤:=by
   unfold weylCoefficient;rw[h5];have hv:0<volume (A6 (0:O d) 1)/ofReal ((2*Av)^d):=Ob (Gx volume (0:O d) zero_lt_one).ne' Bo;rw[ENNReal.mul_top hv.ne',Fr (by positivity)]
  rw[h0];obtain⟨g4,h4,z⟩:=Y5 hd hΩ;let Vn:ℕ->O d->J:=fun n=>(A6 (0:O d) ((n:J)+1)).indicator (fun x=>min (max (V x) 0) ((n:J)+1))
  have h6:∀n,∀ᵐ x ∂μ,0≤Vn n x:=fun n=>B4 fun x=>by
   dsimp only[Vn];by_cases hx:x∈A6 (0:O d) ((n:J)+1)
   · rw[Ba hx];exact le_min (le_max_right _ _) (by positivity)
   · rw[B6 hx]
  have hl:∀n,∀ᵐ x ∂μ,Vn n x≤V x:=fun n=>by
   filter_upwards [e] with x hx
   dsimp only[Vn];by_cases c:x∈A6 (0:O d) ((n:J)+1)
   · rw[Ba c,Gq hx];exact Db _ _
   · rw[B6 c];exact hx
  have l:∀n,Ac (Vn n) μ:=fun n=>((b.aestronglyMeasurable.sup aestronglyMeasurable_const).inf aestronglyMeasurable_const).indicator
   Aw
  have hj:∀n,Ae (Vn n) qE μ:=fun n=>by
   refine⟨l n,?_⟩
   rw[B2 y g,f];have g0:∫⁻ x in Ω,‖Vn n x‖ₑ^q≤ofReal (((n:J)+1)^q)*volume (A6 (0:O d) ((n:J)+1)):=by
    rw[<- Gn]
    calc
     ∫⁻ x in Ω,‖Vn n x‖ₑ^q≤∫⁻ x,‖Vn n x‖ₑ^q:=lintegral_mono' Cc le_rfl
     _ ≤ ∫⁻ x in A6 (0:O d) ((n:J)+1),ofReal (((n:J)+1)^q):=by
      rw[<- Dr Aw];refine G3 fun x=>?_;by_cases hx:x∈A6 (0:O d) ((n:J)+1)
      · rw[Ba hx]
        dsimp only[Vn];rw[Ba hx];rw[<- B9,Bd (le_min (le_max_right _ _) (by positivity)),
         B0 (le_min (le_max_right _ _) (by positivity)) a.le]
        exact B7 (Fo (le_min (le_max_right _ _) (by positivity))
         (min_le_right _ _) a.le)
      · rw[B6 hx]
        dsimp only[Vn];rw[B6 hx,H8,Cz a]
   exact Dv (Bf g0 (by positivity))
    (Dk (by positivity)
     (Fu Bo measure_ball_lt_top.ne))
  have ha:(⨆ n:ℕ,∫⁻ x in Ω,ofReal ((Vn n x)^q))=⊤:=by
   let V':O d->J:=b.aestronglyMeasurable.mk V
   have hs:Measurable V':=b.aestronglyMeasurable.measurable_mk;have h7:V =ᵐ[μ] V':=b.aestronglyMeasurable.ae_eq_mk;let t:ℕ->O d->J:=fun n=>(A6 (0:O d) ((n:J)+1)).indicator (fun x=>min (max (V' x) 0) ((n:J)+1))
   have hf:∀n,(∫⁻ x in Ω,ofReal ((Vn n x)^q))=∫⁻ x in Ω,ofReal ((t n x)^q):=fun n=>by
    refine D6 ?_
    filter_upwards [h7] with x hx
    dsimp only[Vn,t];by_cases c:x∈A6 (0:O d) ((n:J)+1) <;> simp[c,hx]
   simp_rw[hf];have hm:∀n:ℕ,Measurable (fun x:O d=>ofReal ((t n x)^q)):=fun n=>ENNReal.measurable_ofReal.comp
    ((((hs.sup measurable_const).inf measurable_const).indicator Aw).pow_const q)
   have h3:Monotone (fun n:ℕ=>fun x:O d=>ofReal ((t n x)^q)):=by
    intro n m hnm x;refine B7 (Fo ?_ ?_ a.le)
    · dsimp only[t]
      by_cases hx:x∈A6 (0:O d) ((n:J)+1)
      · rw[Ba hx];exact le_min (le_max_right _ _) (by positivity)
      · rw[B6 hx]
    · dsimp only[t]
      by_cases hx:x∈A6 (0:O d) ((n:J)+1)
      · have g5:(n:J)≤(m:J):=by exact_mod_cast hnm
        have hh:x∈A6 (0:O d) ((m:J)+1):=Metric.ball_subset_ball (by linarith) hx
        rw[Ba hx,Ba hh];exact min_le_min_left _ (by linarith)
      · rw[B6 hx]
        by_cases hh:x∈A6 (0:O d) ((m:J)+1)
        · rw[Ba hh];exact le_min (le_max_right _ _) (by positivity)
        · rw[B6 hh]
   rw[<- lintegral_iSup hm h3];have he:(fun x=>⨆ n:ℕ,ofReal ((t n x)^q)) =ᵐ[μ]
    fun x=>ofReal ((V x)^q):=by
    filter_upwards [e,h7] with x hx hq
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n=>B7 ?_
      dsimp only[t];by_cases c:x∈A6 (0:O d) ((n:J)+1)
      · rw[Ba c,<-hq,Gq hx]
        exact Fo (le_min hx (by positivity)) (Db _ _) a.le
      · rw[B6 c,Fs a.ne']
        exact Bc hx q
    · obtain⟨h9,g3⟩:=Hi (dist x (0:O d))
      obtain⟨h8,g2⟩:=Hi (V x);let N:=max h9 h8
      refine le_iSup_of_le N ?_
      have c:x∈A6 (0:O d) ((N:J)+1):=by
       rw[C4];have h1:(h9:J)≤(N:J):=by exact_mod_cast C9 h9 h8
       linarith
      have hy:V x≤(N:J)+1:=by
       have h1:(h8:J)≤(N:J):=by exact_mod_cast le_max_right h9 h8
       linarith
      dsimp only[t];rw[Ba c,<-hq,Gq hx,Om hy]
   rw[D6 he,h5]
  rw[ENNReal.tendsto_nhds_top_iff_nnreal];intro B;have j:0<volume (A6 (0:O d) 1)/ofReal ((2*Av)^d):=Ob (Gx volume (0:O d) zero_lt_one).ne' Bo;have w:(⨆ n:ℕ,weylCoefficient Ω (Vn n))=⊤:=by
   refine top_unique ?_
   by_contra hz
   have hw:(⨆ n:ℕ,weylCoefficient Ω (Vn n))<⊤:=lt_top_iff_ne_top.mpr (fun h=>hz h.symm.le);let hg:Z:=⨆ n:ℕ,weylCoefficient Ω (Vn n)
   have hc:∀n:ℕ,∫⁻ x in Ω,ofReal ((Vn n x)^q)≤hg^(d:J)/(volume (A6 (0:O d) 1)/ofReal ((2*Av)^d)):=fun n=>by
    have h1:weylCoefficient Ω (Vn n)≤hg:=le_iSup (fun n=>weylCoefficient Ω (Vn n)) n;have h2:=Bf h1 s.le;unfold weylCoefficient at h2;rw[<- Bt,F7 s.ne',Ch] at h2;rw[ENNReal.le_div_iff_mul_le (Hw j.ne') (Hw (ENNReal.div_ne_top measure_ball_lt_top.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne')),
     Fa]
    exact h2
   have v:=iSup_le hc;rw[ha] at v;have hb:hg^(d:J)/(volume (A6 (0:O d) 1)/ofReal ((2*Av)^d))≠⊤:=ENNReal.div_ne_top (Hs s.le hw.ne) j.ne';exact hb (top_unique v)
  have ht:(B:Z)<⨆ n:ℕ,weylCoefficient Ω (Vn n):=by rw[w];exact ENNReal.coe_lt_top
  obtain⟨n,hn⟩:=lt_iSup_iff.mp ht;have hi:=Xp hd hΩ (h6 n) (hj n);filter_upwards [hi.eventually (N6 hn)] with k hk;have hr:A8 Ω (Vn n) (k+1)≤A8 Ω V (k+1):=Wf (l n) b.aestronglyMeasurable (h6 n) (hl n)
   (fun u hu=>(z V p hp e b u hu).1)
   (Zr (O5 k) (mul_nonneg h4.le (Bc Gc _)) fun u hu=>(z V p hp e b u hu).2)
  exact lt_of_lt_of_le hk (B7 (B5 hr (by positivity)))
theorem Ql {d:ℕ} (hd:3≤d) {Ω:Set (O d)}
 (hΩ:Ω=univ\/∃(x₀:O d) (r:J),0<r/\Ω=A6 x₀ r)
 {V:O d->J} {p:J} (hp:(d:J)/2≤p)
 (w:∀ᵐ x ∂(volume.restrict Ω),0≤V x)
 (b:Ae V (ofReal p) (volume.restrict Ω)) :
 Tendsto (fun k:ℕ=>A8 Ω V (k+1)) atTop (𝓝 0):=by
 have g7:(0:J)<(d:J):=by positivity
 have f:0<p:=by linarith
 let pE:Z:=ofReal p
 have z:pE≠0:=(ENNReal.ofReal_pos.mpr f).ne';have n:pE≠⊤:=Bo;have m:pE.toReal=p:=Be f.le;let q:J:=(d:J)/2
 have g5:0<q:=by positivity
 let qE:Z:=ofReal q
 let μ:Measure (O d):=o Ω
 obtain⟨l,a,c⟩:=Y5 hd hΩ;obtain⟨hr,hv,g3⟩:=Wk hd hΩ;rw[Metric.tendsto_atTop];intro ε hε;let WR:ℕ->O d->J:=fun R=>(A6 (0:O d) (R:J))ᶜ.indicator V
 have ht:∀R,Ac (WR R) μ:=fun R=>b.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl;have h2:Tendsto (fun R:ℕ=>∫⁻ x,‖WR R x‖ₑ^p ∂μ) atTop (𝓝 0):=by
  let V':O d->J:=b.aestronglyMeasurable.mk V
  have hm:Measurable V':=b.aestronglyMeasurable.measurable_mk;have h4:V =ᵐ[μ] V':=b.aestronglyMeasurable.ae_eq_mk;let hc:ℕ->O d->J:=fun R=>(A6 (0:O d) (R:J))ᶜ.indicator V'
  have hf:∀R,Measurable (hc R):=fun R=>hm.indicator Metric.isOpen_ball.measurableSet.compl;have he:∀R,(∫⁻ x,‖WR R x‖ₑ^p ∂μ)=∫⁻ x,‖hc R x‖ₑ^p ∂μ:=fun R=>by
   refine D6 ?_
   filter_upwards [h4] with x hx
   dsimp only[WR,hc];by_cases ha:x∈(A6 (0:O d) (R:J))ᶜ <;> simp[ha,hx]
  simp_rw[he];have h7:∫⁻ x,‖V' x‖ₑ^p ∂μ≠⊤:=by
   have h6:=b.eLpNorm_lt_top;rw[B2 z n,m] at h6;have g8:∫⁻ x,‖V x‖ₑ^p ∂μ=∫⁻ x,‖V' x‖ₑ^p ∂μ:=D6 (h4.mono fun x hx=>by simp[hx])
   rw[g8] at h6;intro hy;rw[hy,Fr (by positivity)] at h6;exact My ⊤ h6
  have hq:(0:Z)=∫⁻ _:O d,(0:Z) ∂μ:=by simp
  rw[hq];refine I7 (fun x=>‖V' x‖ₑ^p)
   (fun R=>(hf R).enorm.pow_const p)
   (fun R=>B4 fun x=>by
    dsimp only[hc];by_cases hx:x∈(A6 (0:O d) (R:J))ᶜ
    · rw[Ba hx]
    · rw[B6 hx,H8,Cz f];exact Ly)
   h7
   (B4 fun x=>by
    obtain⟨N,hN⟩:=Hi (dist x (0:O d));refine Hd (i₀:=N) fun R hR=>?_;have ha:x∈A6 (0:O d) (R:J):=by
     rw[C4];have hNR:(N:J)≤(R:J):=by exact_mod_cast hR
     linarith
    dsimp only[hc];rw[B6 (Set.notMem_compl_iff.mpr ha),H8,Cz f])
 let τ:J:=(ε/(3*l))^2
 have e:0<τ:=by positivity
 obtain⟨hi,hn⟩:=(ENNReal.tendsto_atTop_zero.mp h2)
  (ofReal (τ^p)/2)
  (Ob (ENNReal.ofReal_pos.mpr (D3 e p)).ne' (by norm_num))
 let B₀:Set (O d):=A6 (0:O d) (hi:J)
 let VR:O d->J:=B₀.indicator V
 let W:O d->J:=B₀ᶜ.indicator V
 have s:∀ᵐ x ∂μ,0≤VR x:=by
  filter_upwards [w] with x hx
  exact Gt (fun _ _=>hx) x
 have g9:∀ᵐ x ∂μ,0≤W x:=by
  filter_upwards [w] with x hx
  exact Gt (fun _ _=>hx) x
 have h3:Ae W pE μ:=b.indicator Metric.isOpen_ball.measurableSet.compl;have j:Ae VR pE μ:=b.indicator Aw;have g:Ae VR qE μ:=by
  have h9:Ae VR pE (μ.restrict B₀):=j.restrict B₀;haveI:IsFiniteMeasure (μ.restrict B₀):=by
   constructor
   rw[C8];exact Dv (Cc B₀) measure_ball_lt_top
  have hl:Ae VR qE (μ.restrict B₀):=h9.mono_exponent (B7 hp);have hz:VR=B₀.indicator VR:=by ext x;by_cases hx:x∈B₀ <;> simp[VR,hx]
  rw[hz];exact (Cr Aw).mpr hl
 have h1:lpNorm W pE μ<τ:=by
  rw[Z0 h3.aestronglyMeasurable,B2 z n,m];have h6:∫⁻ x,‖W x‖ₑ^p ∂μ<ofReal (τ^p):=Dv (hn hi le_rfl)
   (Nh (ENNReal.ofReal_pos.mpr (D3 e p)).ne' Bo)
  have g1:(∫⁻ x,‖W x‖ₑ^p ∂μ)^(1/p)<ofReal τ:=by
   calc
    (∫⁻ x,‖W x‖ₑ^p ∂μ)^(1/p)<(ofReal (τ^p))^(1/p):=Ot h6 (by positivity)
    _ = ofReal τ:=by
     rw[B0 (Bc e.le _) (by positivity),
      <- C7 e.le,Go f.ne',F6]
  exact Tf g1
 have hs:A8 Ω (fun x=>|V x-VR x|) 1<ε/2:=by
  have v:(fun x=>|V x-VR x|) =ᵐ[μ] W:=by
   filter_upwards [w] with x hx
   by_cases hw:x∈B₀
   · simp[VR,W,hw]
   · simp[VR,W,hw,D9 hx]
  have h8:∀ᵐ x ∂μ,0≤|V x-VR x|:=B4 fun _=>C6 _;have t:Ae (fun x=>|V x-VR x|) pE μ:=h3.ae_eq v.symm;have h0:lpNorm (fun x=>|V x-VR x|) pE μ=lpNorm W pE μ:=by rw[Z0 t.aestronglyMeasurable,Z0 h3.aestronglyMeasurable,Lh v]
  have g2:=Y3 (Ω:=Ω) (V:=fun x=>|V x-VR x|) (k:=1)
   zero_lt_one (mul_nonneg a.le (Bc Gc _)) fun u hu=>(c (fun x=>|V x-VR x|) p hp h8 t u hu).2
  rw[h0] at g2;have h5:(lpNorm W pE μ)^((1:J)/2)<ε/(3*l):=by
   calc
    (lpNorm W pE μ)^((1:J)/2)<τ^((1:J)/2):=Pv Gc h1 (by positivity)
    _ = ε/(3*l):=by dsimp only[τ];rw[<- D8,G4 (by positivity)]
  calc
   A8 Ω (fun x=>|V x-VR x|) 1≤l*(lpNorm W pE μ)^((1:J)/2):=g2
   _ < l*(ε/(3*l)):=Ew h5 a
   _ = ε/3:=by field_simp [a.ne']
   _ < ε/2:=by linarith
 have y:Tendsto (fun k:ℕ=>hr*(lpNorm VR qE μ)^((1:J)/2)*((k:J)+1)^(-(1/(d:J)))) atTop (𝓝 0):=by
  have g0:Tendsto (fun k:ℕ=>((k:J)+1)^(-(1/(d:J)))) atTop (𝓝 0):=(tendsto_rpow_neg_atTop (by positivity:(0:J)<1/(d:J))).comp
   ((tendsto_natCast_atTop_atTop (R:=J)).atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.mul g0
 obtain⟨g4,ho⟩:=Filter.eventually_atTop.mp (y.eventually (Th (by positivity:(0:J)<ε/2)))
 refine⟨g4,fun k hk=>?_⟩
 have hj:=Ya
  b.aestronglyMeasurable g.aestronglyMeasurable w s
  (fun u hu=>(c VR q (Mn q) s g u hu).1)
  (fun u hu=>(c (fun x=>|V x-VR x|) p hp (B4 fun _=>C6 _) (b.sub j).abs u hu).1)
  (Zr (O5 k) (mul_nonneg a.le (Bc Gc _)) fun u hu=>(c VR q (Mn q) s g u hu).2)
  (Zr zero_lt_one (mul_nonneg a.le (Bc Gc _)) fun u hu=>(c (fun x=>|V x-VR x|) p hp (B4 fun _=>C6 _) (b.sub j).abs u hu).2)
 have g6:A8 Ω V (k+1)≤A8 Ω VR (k+1)+A8 Ω (fun x=>|V x-VR x|) 1:=by simpa using hj
 have ga:A8 Ω VR (k+1)<ε/2:=by
  have hh:=g3 VR (k+1) (by omega) s g
  rw[O6,L7] at hh;have hg:=Bi hh (Bc (by positivity:(0:J)≤(k:J)+1) (-(1/(d:J))))
  have hb:((k:J)+1)^(1/(d:J))*A8 Ω VR (k+1)*((k:J)+1)^(-(1/(d:J)))=A8 Ω VR (k+1):=by rw[mul_right_comm,<-H4 (by positivity),add_neg_cancel,Ho,Fi]
  rw[hb] at hg;exact Dv hg (ho k hk)
 rw[G5,Lr,D9 (Zp _ _ _)];linarith
end MO354170
theorem OMA.solution : type_of% @OMA.S_mo_354170.main := by
 intro d hd Ω V p hΩ hp hV_nn hV_lp
 obtain ⟨C_dom, hCdom_pos, hholder⟩ := MO354170.Y5 hd hΩ
 refine ⟨fun u hu => (hholder V p hp hV_nn hV_lp u hu).1, ⟨C_dom * (MeasureTheory.lpNorm V (ENNReal.ofReal p) (MeasureTheory.volume.restrict Ω)) ^ ((1 : ℝ) / 2), mul_nonneg hCdom_pos.le (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _), fun u hu => (hholder V p hp hV_nn hV_lp u hu).2⟩, MO354170.Ql hd hΩ hp hV_nn hV_lp, MO354170.J0 hd hΩ hp hV_nn hV_lp⟩
end
