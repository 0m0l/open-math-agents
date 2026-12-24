import OMAStatements.S_mo_386664
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators
universe u
namespace M0
noncomputable section
section PA
open OMA.S_mo_386664 AlgebraicGeometry CategoryTheory ContDiff Filter Manifold MeasureTheory Metric
  MvPolynomial Topology TopologicalSpace
open Finset Complex Polynomial Set Metric Filter Matrix Int Ideal Submonoid IsLocalization
  PrimeSpectrum Limits CommRingCat EuclideanSpace PiLp Pi intervalIntegral circleIntegral
   HomogeneousLocalization
private lemma se{E:Type*}[PseudoMetricSpace E]{x y:E}{r:ℝ}(h:y∈Metric.ball x r):Metric.ball x r∈nhds
  y:=Metric.isOpen_ball.mem_nhds h
private alias oi:=Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
private alias o2:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
private alias lM:=continuous_parametric_intervalIntegral_of_continuous'
private abbrev ku{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](e:OpenPartialHomeomorph X Y):=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans e
private alias qw:=MeasureTheory.integral_Icc_eq_integral_Ioc
private alias qD:=Polynomial.coeff_eq_zero_of_natDegree_lt
private alias kL:=TopologicalSpace.isOpen_iUnion_countable
private alias qF:=continuousOn_iff_continuous_domRestrict
private alias mX:=HomogeneousLocalization.val_injective
private alias rj:=IsLocalization.Away.algebraMap_isUnit
private alias rr:=contDiffOn_succ_iff_fderiv_of_isOpen
private alias oy:=intervalIntegral.integral_const_mul
private alias ow:=ofReal_integral_eq_lintegral_ofReal
private alias jR:=analyticOnNhd_iff_differentiableOn
private alias rC:=norm_sub_le_norm_sub_add_norm_sub
private alias lT:=HomogeneousLocalization.val_zero
private alias rI:=degree_pos_of_ne_zero_of_nonunit
private alias rQ:=volume_preserving_piFinSuccAbove
private alias lv:=Algebra.TensorProduct.lift_tmul
private alias rU:=Complex.differentiableOn_dslope
private alias lu:=HomogeneousLocalization.val_add
private alias mI:=HomogeneousLocalization.val_mul
private alias mJ:=HomogeneousLocalization.val_one
private alias oG:=HomogeneousLocalization.val_pow
private alias rW:=HomogeneousLocalization.val_sub
private alias oD:=IntermediateField.subset_adjoin
private alias oF:=IsLocalization.Away.mul_invSelf
private alias nA:=Metric.sphere_subset_closedBall
private alias jJ:=intervalIntegral.integral_congr
private alias k8:=Ideal.Quotient.eq_zero_iff_mem
private alias l2:=Limits.pullback.lift_fst_assoc
private alias oE:=Polynomial.eval₂_eq_sum_range
private alias mS:=circleIntegral.integral_congr
private alias ms:=integral_eq_sub_of_hasDerivAt
private alias nM:=intervalIntegral.integral_add
private alias oU:=intervalIntegral.integral_sub
private abbrev l5{ι R A:Type*}[DecidableEq ι][AddCommMonoid ι][CommRing R][CommRing A][Algebra R A](
  𝒜:ι→Submodule R A)(x:A):=HomogeneousLocalization.Away 𝒜 x
private alias mZ:=Ideal.Quotient.mk_surjective
private alias my:=Matrix.isUnit_iff_isUnit_det
private alias od:=Cardinal.not_countable_real
private alias pp:=Polynomial.coeff_derivative
private alias pq:=continuous_iff_continuousAt
private alias pu:=measurePreserving_add_right
private abbrev mh{R A B C:Type*}[CommSemiring R][Semiring A][Semiring B][Semiring C][Algebra R A][
  Algebra R B][Algebra R C](f:A→ₐ[R] C)(g:B→ₐ[R] C)(h):=Algebra.TensorProduct.lift f g h
private alias p9:=Ideal.Quotient.ringHom_ext
private alias pw:=Set.nonempty_of_not_subset
private alias nr:=div_le_div_of_nonneg_right
private alias l3:=mul_le_mul_of_nonneg_right
private alias kr:=Classical.byContradiction
private alias oq:=Fin.sum_univ_eq_sum_range
private alias nz:=Limits.pullback.condition
private alias lh:=MorphismProperty.comp_mem
private alias pG:=Set.subset_preimage_image
private alias mm:=eventually_nhdsWithin_iff
private alias jQ:=mul_le_mul_of_nonneg_left
private alias n7:=ENNReal.ofReal_le_ofReal
private alias pT:=Finset.mem_insert_of_mem
private alias lI:=Ideal.mem_span_singleton
private alias ls:=Limits.pullback.lift_fst
private alias kZ:=Limits.pullback.lift_snd
private alias pX:=MvPolynomial.ringHom_ext
private alias n6:=Polynomial.map_injective
private alias ko:=mem_sphere_zero_iff_norm
private alias qb:=modelWithCornersSelf_coe
private alias n9:=pi_norm_le_iff_of_nonneg
private alias pV:=sphere_subset_closedBall
private alias qd:=Finset.mem_image_of_mem
private alias nI:=Limits.pullback.hom_ext
private alias qf:=Polynomial.map_monomial
private alias qh:=Set.Ioo_subset_Icc_self
private alias kP:=continuous_quotient_mk'
private alias o3:=mem_closedBall_zero_iff
private alias nD:=natDegree_prod_of_monic
private alias qz:=CommRingCat.comp_apply
private alias qy:=Complex.hasDerivAt_log
private alias mD:=EuclideanSpace.norm_eq
private alias qr:=Finset.mem_insert_self
private alias o5:=Finset.ne_of_mem_erase
private alias qx:=Nat.eq_zero_of_le_zero
private alias kt:=ball_subset_closedBall
private alias mi:=closedBall_subset_ball
private alias k7:=continuous_subtype_val
private alias kV:=differentiableAt_const
private alias kM:=differentiableOn_const
private alias oC:=fderivWithin_eq_fderiv
private alias qq:=isAlgebraic_algebraMap
private alias k6:=isOpen_compl_singleton
private alias nN:=le_add_of_nonneg_right
private alias q5:=setLIntegral_congr_fun
private alias nw:=Algebra.subset_adjoin
private alias oJ:=ENNReal.ofReal_lt_top
private alias oI:=Function.update_of_ne
private alias mP:=Measure.prod_restrict
private alias mO:=Multiset.mem_toFinset
private abbrev oP:=OpenPartialHomeomorph
private alias qB:=Set.mem_insert_of_mem
private alias qC:=continuousOn_open_iff
private alias ob:=exists_surjective_nat
private alias oH:=mul_le_of_le_one_left
private alias oK:=setIntegral_congr_fun
private alias kx:=Eventually.of_forall
private alias qG:=Finset.add_sum_erase
private alias qS:=Finset.coe_singleton
private alias oV:=Finset.mem_singleton
private alias qT:=Finsupp.weight_apply
private alias qV:=Ideal.pow_mem_of_mem
private alias qN:=Int.lt_floor_add_one
private alias ky:=Matrix.cons_val_zero
private alias oX:=Matrix.mulVec_mulVec
private alias ma:=continuous_circleMap
private alias qM:=continuous_finsetSum
private alias qL:=continuous_quot_lift
private alias qZ:=continuous_uliftDown
private alias mT:=differentiableAt_snd
private alias oj:=differentiable_const
private alias qX:=integrable_finsetSum
private alias l6:=isCompact_closedBall
private alias qP:=mul_eq_zero_of_right
private alias lP:=CommRingCat.hom_ext
private alias ph:=Complex.exp_ne_zero
private abbrev mz{ι:Type*}[Fintype ι]:=EuclideanSpace.proj (𝕜:=ℂ) (ι:=ι)
private alias pj:=Fin.prod_univ_three
private alias rt:=Finset.card_le_card
private alias rs:=Finset.card_product
private abbrev kC{α β:Sort*}:=@Function.Surjective α β
private abbrev kz{X Y Z:Scheme.{u}}(f:X⟶Z)(g:Y⟶Z):=CategoryTheory.Limits.pullback.fst f g
private abbrev lQ{X Y Z:Scheme.{u}}(f:X⟶Z)(g:Y⟶Z):=CategoryTheory.Limits.pullback.snd f g
private alias kB:=Matrix.cons_val_one
private alias jM:=Metric.mem_nhds_iff
private alias rx:=Polynomial.eval_add
private alias lL:=Polynomial.eval_mul
private alias ry:=Polynomial.eval_sub
private abbrev oQ{G:Type*}[AddGroup G]{N:AddSubgroup G}:=@QuotientAddGroup.mk G _ N
private alias lN:=Real.norm_of_nonneg
private alias na:=Set.countable_empty
private alias ly:=Set.countable_range
private alias lO:=add_sub_cancel_left
private alias jX:=differentiableAt_id
private alias os:=differentiableOn_id
private alias pn:=eventually_cofinite
private alias ro:=left_ne_zero_of_mul
private alias po:=lintegral_const_mul
private alias nb:=mem_closedBall_self
private alias pl:=monic_prod_of_monic
private alias pm:=norm_circleMap_zero
private alias rq:=tendsto_nhds_unique
private alias kl:=Bool.false_eq_true
private alias m3:=Bool.false_ne_true
private alias p8:=Complex.norm_ofNat
private alias kS:=DFunLike.congr_fun
private abbrev jV{E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedAddCommGroup F][
  NormedSpace ℂ F]:=DifferentiableAt ℂ (E:=E) (F:=F)
private abbrev j7{E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedAddCommGroup F][
  NormedSpace ℂ F]:=DifferentiableOn ℂ (E:=E) (F:=F)
private alias pA:=ENNReal.add_lt_top
private alias nP:=ENNReal.mul_lt_top
private alias lr:=ENNReal.ofReal_mul
private alias nS:=Fin.sum_univ_three
private abbrev kT{α β:Sort*}:=@Function.Injective α β
private alias lZ:=Ideal.mul_mem_left
private alias p7:=Measure.smul_apply
private alias r4:=Nat.add_sub_cancel
private alias pF:=Nat.cast_injective
private alias r3:=Polynomial.aeval_C
private alias nn:=Polynomial.map_add
private alias p6:=Polynomial.map_map
private alias k0:=Polynomial.map_mul
private alias p5:=Polynomial.map_sum
private alias k4:=continuousAt_const
private alias lq:=continuousOn_const
private alias r8:=lintegral_add_left
private alias r7:=lintegral_mono_set
private alias nO:=measurableSet_ball
private alias p4:=nhdsWithin_le_nhds
private alias ln:=Classical.not_not
private abbrev jI{R S:Type u}[CommRing R][CommRing S]:=@CommRingCat.ofHom.{u} R S _ _
private abbrev oc:=Complex.ofRealCLM
private alias rG:=Fin.snoc_castSucc
private alias rM:=Finset.coe_insert
private alias pK:=Finset.mem_insert
private abbrev li{R:Type*}[CommRing R]:=@Ideal.Quotient.mk R _
private alias mr:=Ideal.subset_span
private alias pS:=Matrix.one_mulVec
private alias n4:=Matrix.smul_apply
private alias rK:=Measure.map_apply
private abbrev k9{X:Type*}[PseudoMetricSpace X]:=@Metric.closedBall X _
private alias jW:=Metric.isOpen_iff
private alias pH:=Nat.lt_succ_of_le
private alias rE:=Real.sqrt_le_sqrt
private alias lk:=continuous_ofReal
private alias mY:=differentiable_id
private alias jU:=eventually_of_mem
private alias rT:=fderivWithin_univ
private alias pL:=hasFDerivAt_const
private alias rN:=measurableSet_Icc
private alias mA:=measure_mono_null
private alias kg:=mem_ball_iff_norm
private alias jN:=mem_ball_zero_iff
private alias k2:=mul_right_cancel₀
private alias o8:=normSq_eq_norm_sq
private alias nj:=Complex.coe_smul
private alias oL:=Complex.mul_conj
private alias qn:=Matrix.add_apply
private alias lJ:=Polynomial.map_C
private alias m4:=Real.norm_eq_abs
private alias mQ:=Set.mem_preimage
private abbrev kY{M:Type*}[Monoid M]:=@Submonoid.powers M _
private alias oM:=WithLp.ofLp_toLp
private alias jG:=ball_subset_ball
private alias nl:=contDiffOn_const
private alias oo:=continuous_apply
private alias jD:=continuous_const
private alias qg:=hasDerivAt_const
private alias nE:=isCompact_sphere
private alias oN:=leadingCoeff_mul
private alias ql:=measurable_const
private alias kJ:=mem_chart_source
private alias nJ:=mem_chart_target
private alias k1:=mul_left_cancel₀
private alias qi:=natDegree_map_le
private alias md:=pow_le_pow_left₀
private abbrev lU{E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedAddCommGroup F][
  NormedSpace ℂ F]:=AnalyticOnNhd ℂ (E:=E) (F:=F)
private alias kD:=Finset.mem_univ
private alias nW:=Matrix.of_apply
private alias lj:=Real.pi_ne_zero
private abbrev lX:=AlgebraicGeometry.Scheme.ΓSpecIso.{u}
private alias n2:=Set.mem_biUnion
private alias nU:=contMDiffAt_iff
private alias nV:=continuousAt_id
private alias o0:=deriv_circleMap
private alias n0:=dist_le_pi_dist
private alias lS:=div_mul_cancel₀
private alias kG:=inv_mul_cancel₀
private alias pf:=isHomogeneous_C
private alias nT:=isHomogeneous_X
private alias kA:=mem_of_superset
private alias mB:=mul_inv_cancel₀
private alias pe:=norm_le_pi_norm
private alias mg:=sum_add_distrib
private alias pc:=sum_neg_distrib
private alias mH:=sum_sub_distrib
private alias km:=Category.assoc
private abbrev kq(R:Type u)[CommRing R]:=@CommRingCat.of.{u} R _
private alias pB:=Complex.add_im
private alias qI:=Complex.im_sum
private abbrev jL:=Complex.normSq
private abbrev jH:=ENNReal.ofReal
private alias qK:=Equiv.sum_comp
private alias qY:=Int.one_le_abs
private alias mx:=Quotient.exact
private alias nH:=Quotient.sound
private alias kF:=Set.uIcc_of_le
private alias mU:=abs_im_le_norm
private alias qW:=abs_re_le_norm
private alias lE:=add_sub_cancel
private alias o6:=contDiff_const
private alias kO:=continuous_fst
private alias lb:=continuous_snd
private alias pz:=dist_pi_le_iff
private alias lD:=div_eq_mul_inv
private alias qR:=hasDerivAt_pow
private alias o7:=hasFDerivAt_id
private alias np:=integral_of_le
private alias qQ:=leadingCoeff_C
private alias qO:=lintegral_mono
private alias lG:=lt_of_le_of_lt
private alias lz:=lt_of_le_of_ne
private alias nu:=lt_of_lt_of_le
private alias ol:=mem_closedBall
private alias rg:=ofReal_intCast
private alias nq:=ofReal_ne_zero
private alias ns:=sub_add_cancel
private alias mc:=sub_eq_add_neg
private abbrev rV:=Complex.imCLM
private alias oR:=Set.prod_mono
private alias me:=Spec.map_comp
private alias oT:=abs_of_nonneg
private alias qa:=contDiffAt_id
private alias kK:=continuous_id
private alias nY:=continuous_im
private alias pY:=continuous_re
private alias ni:=dist_triangle
private alias rz:=div_ofReal_im
private alias oS:=exists_nat_gt
private alias m8:=hasDerivAt_id
private alias lH:=isCompact_Icc
private alias jB:=mem_ball_self
private alias mv:=monic_X_sub_C
private alias n8:=normSq_nonneg
private alias pW:=sq_pos_of_pos
private alias qc:=sum_eq_single
private abbrev mF{Y:Scheme.{u}}:=@ComplexPoint.{u} Y
private abbrev j8:=ComplexSpace
private abbrev kp{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]:=@ContinuousAt X Y _ _
private abbrev kd{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]:=@ContinuousOn X Y _ _
private abbrev kQ:=Finset.range
private abbrev nB(R:Type*)[CommRing R]:=FractionRing R
private alias oA:=Int.cast_neg
private abbrev jS:=MvPolynomial
private alias nR:=Pi.add_apply
private abbrev jK{R:Type*}[Semiring R]:=@Polynomial.C R _
private abbrev kH{R:Type*}[Semiring R]:=@Polynomial.X R _
private alias nd:=Prod.dist_eq
private alias nf:=Real.dist_eq
private alias rH:=Set.mem_univ
private abbrev j9:=complexModel
private alias kc:=dist_eq_norm
private alias n3:=half_lt_self
private alias kW:=le_max_right
private alias qs:=le_of_not_ge
private alias rP:=measure_mono
private alias oB:=mfderiv_comp
private alias ke:=min_le_right
private alias lR:=norm_pos_iff
private alias q7:=norm_sub_rev
private alias l9:=Commute.all
private alias pM:=Complex.ext
private abbrev ka{X:Type*}[PseudoMetricSpace X]:=@Metric.ball X _
private abbrev nx{α:Sort*}:=@Quotient.mk α
private alias o4:=Real.pi_pos
private alias mV:=RingHom.ext
private alias qU:=Spec.map_id
private alias jP:=Subtype.ext
private abbrev kR{p:ENNReal}{V:Type*}:=@WithLp.ofLp p V
private abbrev mn(p:ENNReal){V:Type*}:=@WithLp.toLp p V
private alias mb:=convex_ball
private alias nZ:=div_le_iff₀
private alias ox:=div_lt_iff₀
private alias og:=div_ne_zero
private alias pJ:=inv_ne_zero
private alias j6:=isOpen_ball
private alias pZ:=le_div_iff₀
private alias l7:=le_max_left
private alias qJ:=lt_inf'_iff
private alias ng:=mem_iUnion₂
private alias kb:=min_le_left
private alias m6:=mul_eq_zero
private alias kE:=mul_ne_zero
private alias mq:=norm_add_le
private alias k3:=norm_nonneg
private alias pa:=norm_sub_le
private alias pI:=norm_sum_le
private alias lx:=one_ne_zero
private alias lg:=pow_ne_zero
private alias kh:=smul_eq_mul
private alias jY:=sub_eq_zero
private alias lo:=sub_ne_zero
private alias pQ:=sum_eq_zero
private alias mG:=two_ne_zero
private alias l8:=zero_le_one
private alias m5:=zero_lt_one
private abbrev lV{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]:=@Continuous X Y _ _
private abbrev jZ{𝕜:Type*}[NontriviallyNormedField 𝕜]{F:Type*}[NormedAddCommGroup F][NormedSpace 𝕜
  F]:=@HasDerivAt 𝕜 _ F _ _
private abbrev lC{R:Type*}[Semiring R]:=@Ideal.span R _
private abbrev kn:=Polynomial
private alias q8:=abs_nonneg
private alias kX:=abs_of_pos
private alias oh:=add_le_add
private abbrev k5(R A:Type*)[CommSemiring R][Semiring A][Algebra R A]:=@algebraMap R A _ _ _
private abbrev nC{X:Type*}[PseudoMetricSpace X]:=@Metric.closedBall X _
private alias rA:=div_eq_iff
private alias jT:=mem_iUnion
private alias rB:=mem_sphere
private alias mo:=mul_le_mul
private alias q6:=mul_nonneg
private alias r5:=sum_insert
private alias nQ:=sum_le_sum
private alias r9:=tsum_congr
private abbrev jA:=Complex.I
private abbrev nX{X:Type*}[TopologicalSpace X]:=@IsCompact X _
private abbrev mR{m n α:Type*}:=@Matrix.of m n α
private abbrev m0{X:Type*}{ι:Sort*}:=@Set.range X ι
private alias l4:=ULift.ext
private abbrev jC:=ULift.{u,0}
private alias oa:=add_assoc
private alias kI:=inter_mem
private alias lK:=map_ofNat
private alias qj:=mem_roots
private alias kU:=mul_assoc
private alias mu:=norm_real
private alias nm:=norm_smul
private alias rl:=ofReal_re
private alias nF:=real_smul
private alias mj:=sq_nonneg
private alias ks:=sum_congr
private alias rc:=Eq.trans
private alias mW:=Prod.ext
private alias oY:=ULift.up
private alias oz:=add_smul
private alias nt:=add_zero
private abbrev jF{α β:Sort*}{a1 a2:α}:=@congrArg α β a1 a2
private alias mN:=half_pos
private alias nK:=map_zero
private alias ki:=mem_ball
private alias lw:=mul_comm
private alias pE:=mul_smul
private alias lc:=mul_zero
private alias oZ:=ne_of_gt
private alias rb:=norm_div
private alias oW:=norm_inv
private alias mw:=norm_mul
private alias qp:=norm_neg
private alias pC:=norm_pow
private alias n5:=one_smul
private alias qo:=pow_zero
private alias qe:=smul_add
private alias o9:=sub_self
private alias ov:=sub_zero
private alias qH:=sum_comm
private alias ok:=zero_add
private alias nG:=zero_mul
private alias q9:=Fin.ext
private abbrev jO:=Real.pi
private abbrev kv{X:Type*}[Preorder X]:=@Set.Icc X _
private abbrev pb{X:Type*}[Preorder X]:=@Set.Ioc X _
private abbrev nL{X:Type*}[Preorder X]:=@Set.Ioo X _
private alias pv:=abs_mul
private abbrev m7(H:Type*)[TopologicalSpace H]{M:Type*}[TopologicalSpace M][ChartedSpace H M]:=
  @chartAt H _ M _ _
private alias pP:=dif_neg
private alias kf:=dif_pos
private alias pN:=div_pos
private alias rD:=inf'_le
private alias rh:=inv_div
private alias kN:=map_add
private alias kk:=map_mul
private alias mL:=map_one
private alias lf:=map_pow
private alias ml:=map_sub
private alias oe:=map_sum
private alias pO:=mul_add
private alias lY:=mul_one
private alias rn:=mul_pos
private alias rJ:=mul_pow
private alias mK:=mul_sum
private alias la:=one_mul
private alias rF:=one_pos
private alias ri:=one_pow
private alias rO:=sub_pos
private alias rR:=sum_div
private alias ou:=abs_le
private alias lF:=if_neg
private alias mC:=if_pos
private alias mE:=le_rfl
private alias qt:=le_top
private alias ot:=lt_min
private abbrev o1{X:Type*}[PseudoMetricSpace X]:=@Metric.sphere X _
private abbrev jE{X:Type*}[PseudoMetricSpace X]:=@Metric.ball X _
end PA
open Finset Complex Set Metric Filter intervalIntegral circleIntegral
section OP
open Polynomial
section P1
open MeasureTheory TopologicalSpace
open OMA.S_mo_386664
private lemma eP:¬(nL (0:ℝ) (1/32)).Countable:=fun h=>od (by
  let φ:ℝ→ℝ:=fun t=>1/64+t/(128*(1+ |t|))
  have hm:∀t,φ t∈nL (0:ℝ) (1/32):=fun t=>by
   have :0<128*(1+ |t|):=by positivity
   dsimp[φ];constructor<;>rw[←rO]<;>field_simp<;>linarith[le_abs_self t,neg_le_abs t]
  have hi:kT φ:=fun x y he=>by
   have e:x/(128*(1+ |x|))=y/(128*(1+ |y|)):=by dsimp[φ] at he;linarith
   have i:=jF abs e;have j:0<128*(1+ |x|):=by positivity
   have d:0<128*(1+ |y|):=by positivity
   rw[abs_div,abs_div,kX j,kX d] at i;have hs: |x| = |y| :=by field_simp at i;linarith
   rw[hs] at e;exact (div_left_inj' d.ne').mp e
  exact Set.Countable.mono (fun t _=>hm t) (h.preimage hi))
private lemma cd:
 ∀k:ℕ,∃f:Fin k→ℝ,(∀i,f i∈nL (0:ℝ) (1/32))∧AlgebraicIndependent ℚ (fun i=>(f i:ℂ))
 | 0=>⟨Fin.elim0,fun i=>i.elim0,algebraicIndependent_empty_type⟩
 | k+1=>by
   obtain⟨f,hf,ak⟩:=cd k;let S:Set ℂ:=m0 fun i=>(f i:ℂ);let A:Subalgebra ℚ ℂ:=Algebra.adjoin ℚ S
   have o:∀(R:Type) [Semiring R] [Countable R],Countable (kn R):=fun R _ _=>
    let _ :Countable (ℕ→₀ R):=by
     have hs:(Set.univ:Set (ℕ→₀ R))=⋃ d:ℕ,{p | ∀n≥d,p n=0}:=by
      ext p;refine⟨fun _=>jT.mpr ⟨p.support.sup id+1,fun n hn=>
       Finsupp.notMem_support_iff.mp fun hm=>by
         have :n≤p.support.sup id:=Finset.le_sup (f:=id) hm;omega⟩,fun _=>trivial⟩
     exact Set.countable_univ_iff.mp (hs▸Set.countable_iUnion fun d=>
      Set.countable_coe_iff.mp<| @Function.Injective.countable {p:ℕ→₀ R | ∀n≥d,p n=0} (Fin d→R)
        inferInstance (fun p i=>p.1 i.1)
       (fun p q he=>jP (Finsupp.ext fun n=>if h:n<d then congrFun he ⟨n,h⟩ else (p.2 n (by
         omega)).trans (q.2 n (by omega)).symm)))
    @Function.Injective.countable (kn R) (ℕ→₀ R) ‹_› (fun p=>⟨p.support,p.coeff,fun _=>
      Polynomial.mem_support_iff⟩) fun a b h=>Polynomial.ext fun n=>congrFun (jF DFunLike.coe h) n
   have bZ:Countable A:=by
    suffices ∀m (v:Fin m→ℂ),(Algebra.adjoin ℚ (m0 v):Set ℂ).Countable from Set.Countable.to_subtype
      (this k _)
    intro m;induction m with
    | zero=>intro v;rw[show m0 v=∅ by ext;simp,Algebra.adjoin_empty];exact ly (k5 ℚ ℂ)
    | succ m ih=>
      intro v;let B:Subalgebra ℚ ℂ:=Algebra.adjoin ℚ (m0 (Fin.init v))
      have b2:Countable B:=Set.Countable.to_subtype (ih (Fin.init v));have _ :Countable (kn B):=o B
      have hs:m0 v⊆m0 (Polynomial.aeval (R:=B) (v (Fin.last m))):=by
       rintro _ ⟨i,rfl⟩
       exact i.lastCases ⟨kH,by simp⟩ fun j=>⟨jK ⟨v j.castSucc,nw ⟨j,rfl⟩⟩,by simp⟩
      refine (ly (Polynomial.aeval (R:=B) (v (Fin.last m)))).mono fun z hz=>
       @Algebra.adjoin_induction ℚ ℂ _ _ _ (m0 v)
        (fun y _=>y∈m0 (Polynomial.aeval (R:=B) (v (Fin.last m))))
        (fun y hy=>hs hy) (fun q=>⟨jK (k5 ℚ B q),by rw[r3];rfl⟩)
        (fun _ _ _ _ ⟨p1,e1⟩ ⟨p2,e2⟩=>⟨p1+p2,by rw[kN,e1,e2]⟩)
        (fun _ _ _ _ ⟨p1,e1⟩ ⟨p2,e2⟩=>⟨p1*p2,by rw[kk,e1,e2]⟩) z hz
   have _ :Countable (kn A):=o A;let bp:Set ℝ:={x | ∃p:kn A,p≠0∧Polynomial.aeval (x:ℂ) p=0}
   have ac:bp.Countable:=by
    have _ :Countable {p:kn A//p≠0}:=Subtype.countable
    have hu:(⋃ p:{p:kn A//p≠0},((p.1.map (k5 A ℂ)).roots.toFinset:Set ℂ)).Countable:=
     Set.countable_iUnion fun p=>Finset.countable_toSet _
    refine Set.Countable.mono (fun x ⟨p,hp,hx⟩=>show (x:ℂ)∈_ from
     jT.mpr ⟨⟨p,hp⟩,mO.mpr ((qj
      ((Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hp)).mpr (by
        rw[Polynomial.IsRoot,eval_map];exact hx))⟩)
     (hu.preimage ofReal_injective)
   obtain⟨x,ab,t⟩:=pw fun hs=>eP (Set.Countable.mono hs ac)
   refine⟨Fin.snoc f x,fun i=>i.lastCases (by simpa using ab) (fun j=>by
    simpa using hf j),
    algebraicIndependent_iff.mpr fun q hq=> ?_⟩
   let e:jS (Fin k) ℚ→+*A:=(MvPolynomial.aeval (fun i:Fin k=>(⟨(f i:ℂ),nw ⟨i,rfl⟩⟩:A))).toRingHom
   let Q:kn A:=(MvPolynomial.optionEquivLeft ℚ (Fin k)
    (MvPolynomial.rename (finSuccEquivLast (n:=k)) q)).map e
   have a2:Polynomial.aeval (x:ℂ) Q=0:=by
    have h1:∀r:jS (Option (Fin k)) ℚ,
     Polynomial.aeval (x:ℂ) ((MvPolynomial.optionEquivLeft ℚ (Fin k) r).map e)=
     MvPolynomial.aeval (Option.elim' (x:ℂ) fun i=>(f i:ℂ)) r:=fun r=>by
     induction r using MvPolynomial.induction_on with
     | C c=>
       rw[←MvPolynomial.algebraMap_eq,AlgEquiv.commutes,AlgHom.commutes]
       change Polynomial.aeval (x:ℂ) (Polynomial.map e (jK (MvPolynomial.C c)))=k5 ℚ ℂ c;rw[lJ,r3]
       change ((MvPolynomial.aeval _) (MvPolynomial.C c):A).1=_;rw[MvPolynomial.aeval_C];rfl
     | add a b ha hb=>simp[map_add,Polynomial.map_add,ha,hb]
     | mul_X a idx ha=>
       cases idx with
       | none=>simp[map_mul,Polynomial.map_mul,ha]
       | some j=>
         simp only[kk,k0,ha,MvPolynomial.optionEquivLeft_X_some,lJ,r3]
         exact jF (MvPolynomial.aeval _ a* ·) (by change (e (MvPolynomial.X j)).1=_;simp[e])
    rw[h1,MvPolynomial.aeval_rename];refine rc ?_ hq
    have ef:(Option.elim' (x:ℂ) fun i=>(f i:ℂ))∘(finSuccEquivLast (n:=k))=
     fun i=>(@Fin.snoc k (fun _=>ℝ) f x i:ℂ):=funext fun i=>by
     refine Fin.lastCases ?_ (fun j=> ?_) i
     · simp[Function.comp,@Fin.snoc_last k (fun _=>ℝ)]
     · simp[Function.comp,@Fin.snoc_castSucc k (fun _=>ℝ)]
    rw[ef]
   have bc:Q=0:=kr fun hn=>t ⟨Q,hn,a2⟩
   have l:kT e:=fun a b a1=>jY.mp<| algebraicIndependent_iff.mp ak (a - b) (by
     have ev:∀r,(e r).1=MvPolynomial.aeval (fun i=>(f i:ℂ)) r:=fun r=>by
      let g1:jS (Fin k) ℚ →ₐ[ℚ] ℂ:=A.val.comp (MvPolynomial.aeval fun i:Fin k=>(⟨(f i:ℂ),nw ⟨i,
        rfl⟩⟩:A))
      have hg:g1=MvPolynomial.aeval (fun i:Fin k=>(f i:ℂ)):=MvPolynomial.algHom_ext fun i=>by
        simp[g1]
      exact AlgHom.congr_fun hg r
     rw[←ev,ml,a1,o9];rfl)
   have:=(Polynomial.map_eq_zero_iff l).mp bc
   exact MvPolynomial.rename_injective _ (finSuccEquivLast (n:=k)).injective
    ((MvPolynomial.optionEquivLeft ℚ (Fin k)).injective this)
private def jr (p:Fin 3 × Fin 3):Fin 9:=⟨3*p.1.1+p.2.1,by omega⟩
private lemma gG:kT jr:=fun p q h=>by
 have hv:3*p.1.1+p.2.1=3*q.1.1+q.2.1:=jF Fin.val h
 have:=p.2.2;have:=q.2.2
 exact mW (q9 (by omega)) (q9 (by omega))
private def ag:Fin 3→Fin 3→ℝ:=fun i j=>(cd 9).choose (jr (i,j))
private lemma gB (i j:Fin 3):ag i j∈nL (0:ℝ) (1/32):=(cd 9).choose_spec.1 (jr (i,j))
private lemma ai (i j:Fin 3): |ag i j| <1/32:=by
 rw[kX (gB i j).1];exact (gB i j).2
private lemma gy:
 AlgebraicIndependent ℚ (fun p:Fin 3 × Fin 3=>(ag p.1 p.2:ℂ)):=
 (cd 9).choose_spec.2.comp jr gG
private def bn (f:Fin 3 × Fin 3→ℂ) (s:ℂ)
 (a b:Fin 3 × Fin 3):IntermediateField ℚ ℂ:=
 IntermediateField.adjoin ℚ
  (insert jA (insert s (f '' ({a,b}ᶜ:Set (Fin 3 × Fin 3)))))
private lemma cx (f:Fin 3 × Fin 3→ℂ) (s:ℂ) (a b:Fin 3 × Fin 3):
 jA∈bn f s a b:=
 oD ℚ _ (Set.mem_insert _ _)
private lemma bU (f:Fin 3 × Fin 3→ℂ) (s:ℂ) (a b:Fin 3 × Fin 3):
 s∈bn f s a b:=
 oD ℚ _ (qB _ (Set.mem_insert _ _))
private lemma bP (f:Fin 3 × Fin 3→ℂ) (s:ℂ)
 (a b p:Fin 3 × Fin 3) (e:p≠a) (d:p≠b):
 f p∈bn f s a b:=
 oD ℚ _
  (qB _ (qB _ ⟨p,by simp[e,d],rfl⟩))
private lemma cq {f:Fin 3 × Fin 3→ℂ}
 (hf:AlgebraicIndependent ℚ f) (s:ℂ) (a b:Fin 3 × Fin 3) (bc:a≠b)
 (ha:f a∈bn f s a b) (hb:f b∈bn f s a b):False:=by
 classical
 let L:=bn f s a b
 have t:∀p:Fin 3 × Fin 3,f p∈L:=fun p=>by
  by_cases o:p=a
  · exact o▸ha
  · by_cases l:p=b
    · exact l▸hb
    · exact bP f s a b p o l
 let g:Fin 3 × Fin 3→ L:=fun p=>⟨f p,t p⟩
 have hg:AlgebraicIndependent ℚ g:=by
  rw[algebraicIndependent_iff] at hf ⊢;intro p hp;apply hf p;have h:=jF L.val.toRingHom hp
  rw[nK,MvPolynomial.aeval_def,MvPolynomial.hom_eval₂] at h
  have i:L.val.toRingHom.comp (k5 ℚ L)=k5 ℚ ℂ:=mV fun _=>rfl
  rwa [i,←MvPolynomial.aeval_def] at h
 have h9:(9:Cardinal)≤Algebra.trdeg ℚ L:=by
  simpa using hg.cardinalMk_le_trdeg
 let S:Finset (Fin 3 × Fin 3):=(Finset.univ.erase a).erase b
 let T:Finset L:=insert ⟨s,bU f s a b⟩ (S.image g);let A:Subalgebra ℚ L:=Algebra.adjoin ℚ (T:Set L)
 have bp:IsAlgebraic A (⟨jA,cx f s a b⟩:L):=by
  refine⟨kH^2+1, ?_, ?_⟩
  · intro h0
    have h2:((kH^2+1:kn A).coeff 2)=0:=by rw[h0];simp
    rw[Polynomial.coeff_add,coeff_X_pow,mC rfl,
     ←Polynomial.C_1,Polynomial.coeff_C,lF (by omega),nt] at h2
    exact lx h2
  · apply jP
    simp[map_add,map_pow,I_sq]
 have ab:Algebra.IsAlgebraic A L:=by
  constructor
  intro x
  let F:IntermediateField ℚ L:=
   {carrier:={y:L | IsAlgebraic A y}
    add_mem':=fun{y z} hy hz=>IsAlgebraic.add hy hz
    zero_mem':=isAlgebraic_zero
    mul_mem':=fun{y z} hy hz=>IsAlgebraic.mul hy hz
    one_mem':=isAlgebraic_one
    inv_mem':=fun{y} hy=>IsAlgebraic.inv hy
    algebraMap_mem':=fun r=>by
     change IsAlgebraic A (k5 A L (k5 ℚ A r));exact qq (k5 ℚ A r)}
  let F':IntermediateField ℚ ℂ:=F.map L.val
  have j:bn f s a b≤F':=by
   unfold bn;rw[IntermediateField.adjoin_le_iff];intro z hz
   rcases Set.mem_insert_iff.mp hz with d | hz
   · exact d▸⟨⟨jA,cx f s a b⟩,bp,rfl⟩
   · rcases Set.mem_insert_iff.mp hz with d | ⟨p,hp,rfl⟩
     · exact d▸⟨⟨s,bU f s a b⟩,
        qq (⟨⟨s,bU f s a b⟩,nw (Finset.mem_coe.mpr (qr _ _))⟩:A),rfl⟩
     · simp only[mem_compl_iff,Set.mem_insert_iff,mem_singleton_iff,not_or] at hp
       have a1:p∈S:=Finset.mem_erase.mpr
        ⟨hp.2,Finset.mem_erase.mpr ⟨hp.1,kD p⟩⟩
       have a2:g p∈(T:Set L):=Finset.mem_coe.mpr
        (pT (qd g a1))
       exact⟨g p,qq (⟨g p,nw a2⟩:A),rfl⟩
  obtain⟨y,hy,ak⟩:=j x.2;exact (show y=x from jP ak)▸hy
 have ac:S.card=7:=by
  rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨bc.symm,kD b⟩),Finset.card_erase_of_mem (kD a)]
  norm_num
 have e:T.card≤8:=by
  calc T.card≤(S.image g).card+1:=Finset.card_insert_le _ _
       _ ≤S.card+1:=Nat.add_le_add_right Finset.card_image_le 1
       _ =8:=by omega
 have h8:Algebra.trdeg ℚ L≤(8:Cardinal):=by
  calc Algebra.trdeg ℚ L≤Cardinal.mk (T:Set L):=
        by
          have _ :Algebra.IsAlgebraic (Algebra.adjoin ℚ (T:Set L)) L:=ab;exact
           Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (T:Set L)
       _ =(T.card:Cardinal):=by simp
       _ ≤8:=by exact_mod_cast e
 exact not_lt_of_ge (h9.trans h8) (by norm_num)
private lemma eQ {K:IntermediateField ℚ ℂ} {c x d:ℂ}
 (i:c∈K) (h:c≠0) (hd:d∈K) (e:c*x+d=0):x∈K:=by
 have hx:x= -(d/c):=by
  field_simp[h];linear_combination e
 rw[hx];exact K.neg_mem (K.div_mem hd i)
private lemma fy (K:IntermediateField ℚ ℂ) (d:jA∈K) (a b:ℤ):
 (a:ℂ)+jA*(b:ℂ)∈K:=
 K.add_mem (K.intCast_mem a) (K.mul_mem d (K.intCast_mem b))
private lemma gc {M:Fin 3→Fin 3→ℝ}
 (hM:AlgebraicIndependent ℚ (fun p:Fin 3 × Fin 3=>(M p.1 p.2:ℂ)))
 {s:ℂ} (hs:s≠0) (P Q R:Fin 3→Fin 3→ℤ) (hP:∀i j,P j i= -P i j)
 (eb:(∃i j,P i j≠0)∨(∃i j,R i j≠0)∨(∃i j,Q i j≠0))
 (ds:∀a b:Fin 3,((P a b:ℂ) - (Q a b:ℂ))+jA*((R b a:ℂ) - (R a b:ℂ))+
   s*(∑ k:Fin 3,((M k a:ℂ)*((R k b:ℂ)+jA*(P k b:ℂ)) -
    ((R k a:ℂ)+jA*(P k a:ℂ))*(M k b:ℂ))) -
   s^2*(∑ j:Fin 3,∑ k:Fin 3,(M j a:ℂ)*(P j k:ℂ)*(M k b:ℂ))=0):
 False:=by
 let f:Fin 3 × Fin 3→ℂ:=fun p=>(M p.1 p.2:ℂ);let B:Fin 3→Fin 3→ℂ:=fun k a=>(R k a:ℂ)+jA*(P k a:ℂ)
 have ch:∀p q k a,B k a∈bn f s p q:=fun p q k a=>fy _ (cx f s p q) (R k a) (P k a)
 have er:∀p q a b,((P a b:ℂ) - (Q a b:ℂ))+jA*((R b a:ℂ) - (R a b:ℂ))∈bn f s p q:=fun p q a b=>by
  simpa[Int.cast_sub] using fy _ (cx f s p q) (P a b - Q a b) (R b a - R a b)
 have dj:∀i,(P i i:ℂ)=0:=fun i=>by exact_mod_cast (show P i i=0 by have:=hP i i;omega)
 have cp:∀(a b l:Fin 3) (p q:Fin 3 × Fin 3),(∀k,p≠(k,a))→(∀k≠l,p≠(k,b))→(∀k,q≠(k,a))→(∀k≠l,q≠(k,b))→
  B l a+s*(∑ k:Fin 3,f (k,a)*(P k l:ℂ))=0∨f (l,b)∈bn f s p q:=by
  let _:=dj;intro a b l p q ea dP d2 d1;let K:=bn f s p q;have z:s∈K:=bU f s p q
  have ct:∀k,f (k,a)∈K:=fun k=>bP f s p q _ (fun e=>ea k e.symm) (fun e=>d2 k e.symm)
  have cM:∀k,k≠l→f (k,b)∈K:=fun k hk=>bP f s p q _ (fun e=>dP k hk e.symm) (fun e=>d1 k hk e.symm)
  let c:ℂ:= -s*(B l a+s*∑ k:Fin 3,f (k,a)*(P k l:ℂ))
  by_cases df:B l a+s*∑ k:Fin 3,f (k,a)*(P k l:ℂ)=0
  · exact Or.inl df
  · right
    have c1:c∈K:=mul_mem (neg_mem z) (add_mem (ch p q l a)
     (mul_mem z (sum_mem fun k _=>mul_mem (ct k) (K.intCast_mem _))))
    let d:ℂ:=((P a b:ℂ) - (Q a b:ℂ))+jA*((R b a:ℂ) - (R a b:ℂ))+
     s*((∑ k:Fin 3,f (k,a)*B k b) - ∑ k∈Finset.univ.erase l,B k a*f (k,b)) -
     s^2*∑ k∈Finset.univ.erase l,(∑ j:Fin 3,f (j,a)*(P j k:ℂ))*f (k,b)
    have c0:d∈K:=sub_mem (add_mem (er p q a b) (mul_mem z
     (sub_mem (sum_mem fun k _=>mul_mem (ct k) (ch p q k b))
      (sum_mem fun k hk=>mul_mem (ch p q k a) (cM k (o5 hk))))))
     (mul_mem (pow_mem z 2) (sum_mem fun k hk=>mul_mem
      (sum_mem fun j _=>mul_mem (ct j) (K.intCast_mem _)) (cM k (o5 hk))))
    have ef:c*f (l,b)+d=0:=by
     have h1:(∑ k:Fin 3,B k a*f (k,b))=B l a*f (l,b)+∑ k∈Finset.univ.erase l,B k a*f (k,b):=
      (qG _ _ (kD l)).symm
     have h2:(∑ j:Fin 3,∑ k:Fin 3,f (j,a)*(P j k:ℂ)*f (k,b))=(∑ j:Fin 3,f (j,a)*(P j l:ℂ))*f (l,b)+
       ∑ k∈Finset.univ.erase l,(∑ j:Fin 3,f (j,a)*(P j k:ℂ))*f (k,b):=by
      rw[qH];simp_rw[←sum_mul];exact (qG _ _ (kD l)).symm
     have h0:=ds a b;simp only[mH] at h0
     change _ +s*((∑ k,f (k,a)*B k b) - ∑ k,B k a*f (k,b)) -
      s^2*∑ j,∑ k,f (j,a)*(P j k:ℂ)*f (k,b)=0 at h0
     rw[h1,h2] at h0;dsimp only[c,d];linear_combination h0
    exact eQ c1 (kE (neg_ne_zero.mpr hs) df) c0 ef
 have p1:∀{bp a2 a1 ak:Fin 3},bp≠a2→(bp,a1)≠(a2,ak):=fun h e=>h (Prod.mk.inj e).1
 have p2:∀{bp a2 a1 ak:Fin 3},a1≠ak→(bp,a1)≠(a2,ak):=fun h e=>h (Prod.mk.inj e).2
 have o:∀a b c j:Fin 3,a≠b→ a≠c→b≠c→
  B j a+s*(∑ k:Fin 3,f (k,a)*(P k j:ℂ))≠0→False:=fun a b c j ab ac bc bZ=>
  cq hM s (j,b) (j,c) (p2 bc)
   ((cp a b j (j,b) (j,c) (fun _=>p2 ab.symm) (fun _ hk=>p1 hk.symm)
    (fun _=>p2 ac.symm) (fun _ _=>p2 bc.symm)).resolve_left bZ)
   ((cp a c j (j,b) (j,c) (fun _=>p2 ab.symm) (fun _ _=>p2 bc)
    (fun _=>p2 ac.symm) (fun _ hk=>p1 hk.symm)).resolve_left bZ)
 have bq:∀(a l t:Fin 3) (p q:Fin 3 × Fin 3),P t l≠0→(∀k≠t,p≠(k,a)∧q≠(k,a))→
  B l a+s*(∑ k:Fin 3,f (k,a)*(P k l:ℂ))=0→f (t,a)∈bn f s p q:=by
  intro a l t p q eh ho h0;let K:=bn f s p q;have z:s∈K:=bU f s p q
  have c1:s*(P t l:ℂ)∈K:=mul_mem z (K.intCast_mem _)
  have c0:B l a+s*∑ k∈Finset.univ.erase t,f (k,a)*(P k l:ℂ)∈K:=
   add_mem (ch p q l a) (mul_mem z (sum_mem fun k hk=>mul_mem
    (bP f s p q _ (fun e=>(ho k (o5 hk)).1 e.symm)
     (fun e=>(ho k (o5 hk)).2 e.symm)) (K.intCast_mem _)))
  have dv:=(qG Finset.univ (fun k=>f (k,a)*(P k l:ℂ)) (kD t)).symm;rw[dv] at h0
  exact eQ c1 (kE hs (Int.cast_ne_zero.mpr eh)) c0 (by linear_combination h0)
 by_cases b2:∃i j,P i j≠0
 · obtain⟨i,j,c2⟩:=b2
   by_cases cX:B j 0+s*∑ k:Fin 3,f (k,0)*(P k j:ℂ)=0
   · by_cases cT:B i 1+s*∑ k:Fin 3,f (k,1)*(P k i:ℂ)=0
     · exact cq hM s (i,0) (j,1) (p2 (by simp))
        (bq 0 j i (i,0) (j,1) c2 (fun _ hk=>⟨p1 hk.symm,p2 (by simp)⟩) cX)
        (bq 1 i j (i,0) (j,1) (by
         rw[hP];exact neg_ne_zero.mpr c2)
         (fun _ hk=>⟨p2 (by simp),p1 hk.symm⟩) cT)
     · exact o 1 0 2 i (by simp) (by simp) (by simp) cT
   · exact o 0 1 2 j (by simp) (by simp) (by simp) cX
 · push Not at b2
   have dr:∀i j,(P i j:ℂ)=0:=fun i j=>by simp[b2 i j]
   by_cases b1:∃i j,R i j≠0
   · obtain⟨j,a,ed⟩:=b1
     have bZ:B j a+s*∑ k:Fin 3,f (k,a)*(P k j:ℂ)≠0:=by simp[B,dr,ed]
     fin_cases a
     · exact o 0 1 2 j (by simp) (by simp) (by simp) bZ
     · exact o 1 0 2 j (by simp) (by simp) (by simp) bZ
     · exact o 2 0 1 j (by simp) (by simp) (by simp) bZ
   · push Not at b1
     rcases eb with ⟨i,j,h⟩ | ⟨i,j,h⟩ | ⟨i,j,h⟩
     · exact h (b2 i j)
     · exact h (b1 i j)
     · exact h (by exact_mod_cast (by simpa[dr,b1] using ds i j:(Q i j:ℂ)=0))
private def bM (t:ℂ) (i j:Fin 3):ℂ:=(if i=j then jA else 0)+t*(ag i j:ℂ)
private def bI (y:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=1+y•mR ag
private lemma gH {y:ℝ} (hy: |y| ≤1):0<(bI y).det:=by
 have hb:∀i j:Fin 3, |y*ag i j| ≤1/32:=fun i j=>by
  rw[pv]
  calc |y| * |ag i j| ≤1*(1/32):=mo hy (le_of_lt (ai i j)) (q8 _) l8
       _ =1/32:=la _
 have hd:∀i:Fin 3,31/32≤bI y i i∧bI y i i≤33/32:=fun i=>by
  have h:=ou.mp (hb i i)
  simp only[bI,qn,Matrix.one_apply_eq,n4,nW,kh];exact⟨by linarith,by linarith⟩
 have l:∀i j:Fin 3,i≠j→ |bI y i j| ≤1/32:=fun i j o=>by
  simpa[bI,Matrix.one_apply_ne o] using hb i j
 rw[Matrix.det_fin_three]
 have hmain:(31/32:ℝ)^3≤bI y 0 0*bI y 1 1*bI y 2 2:=by
  have h1:(31/32:ℝ)*(31/32)≤bI y 0 0*bI y 1 1:=
   mo (hd 0).1 (hd 1).1 (by norm_num) (by linarith[(hd 0).1])
  calc (31/32:ℝ)^3=(31/32*(31/32))*(31/32):=by ring
       _ ≤(bI y 0 0*bI y 1 1)*bI y 2 2:=mo h1 (hd 2).1 (by norm_num) (by linarith)
 have d:∀(a b c:ℝ), |a| ≤1/32→ |b| ≤1/32→ |c| ≤33/32→ |a*b*c| ≤33/32768:=fun a b c ha t hc=>by
  rw[pv,pv]
  calc |a| * |b| * |c| ≤(1/32)*(1/32)*(33/32):=mo (mo ha t (q8 _) (by norm_num)) hc
         (q8 _) (by norm_num)
       _ =33/32768:=by norm_num
 have e:∀i, |bI y i i| ≤33/32:=fun i=>ou.mpr ⟨by linarith[(hd i).1],(hd i).2⟩
 have a1:=(ou.mp (d _ _ _ (l 0 1 (by simp)) (l 1 2 (by
  simp))
  (le_trans (l 2 0 (by simp)) (by norm_num)))).1
 have ak:=(ou.mp (d _ _ _ (l 0 2 (by simp)) (l 1 0 (by
  simp))
  (le_trans (l 2 1 (by simp)) (by norm_num)))).1
 have ac:=(ou.mp (d _ _ _ (l 0 2 (by simp)) (l 2 0 (by simp)) (e 1))).2
 have ab:=(ou.mp (d _ _ _ (l 1 2 (by simp)) (l 2 1 (by simp)) (e 0))).2
 have z:=(ou.mp (d _ _ _ (l 0 1 (by simp)) (l 1 0 (by simp)) (e 2))).2
 linarith
private lemma cf {y:ℝ} (hy: |y| ≤1):IsUnit (bI y):=(my _).mpr (isUnit_iff_ne_zero.mpr (oZ (gH hy)))
private def cB (t:ℂ) (v:Fin 3→ℂ):Prop:=∃a b:Fin 3→ℤ,∀i:Fin 3,v i=(a i:ℂ)+∑ j:Fin 3,bM t i j*(b j:ℂ)
private theorem gI {t:ℂ} (cp:t≠0) (ch:‖t‖<1)
 (H:Matrix (Fin 3) (Fin 3) ℂ) (a1:H.conjTranspose=H) (b2:H≠0)
 (d:∀u v:Fin 3→ℂ,cB t u→cB t v→∃k:ℤ,(∑ i:Fin 3,∑ j:Fin 3,u i*H i j*star (v j)).im=(k:ℝ)):
 False:=by
 let e:Fin 3→Fin 3→ℂ:=fun a i=>if i=a then 1 else 0;let w:Fin 3→Fin 3→ℂ:=fun a i=>bM t i a
 have he:∀a,cB t (e a):=fun a=>⟨fun i=>if i=a then 1 else 0,0,fun i=>by simp[e]⟩
 have hw:∀a,cB t (w a):=fun a=>⟨0,fun j=>if j=a then 1 else 0,fun i=>by simp[w]⟩
 let P:Fin 3→Fin 3→ℤ:=fun a b=>(d (e a) (e b) (he a) (he b)).choose
 let R:Fin 3→Fin 3→ℤ:=fun a b=>(d (e a) (w b) (he a) (hw b)).choose
 let Q:Fin 3→Fin 3→ℤ:=fun a b=>(d (w a) (w b) (hw a) (hw b)).choose
 have l:∀i j,star (H i j)=H j i:=fun i j=>congrFun (congrFun a1 j) i
 have o:∀z:ℂ,(2*jA)*(z.im:ℂ)=z - star z:=fun z=>by
  apply pM<;>simp[Complex.mul_re,Complex.mul_im];ring
 have ak:∀a b,(2*jA)*(P a b:ℂ)=H a b - star (H a b):=fun a b=>by
  rw[←rg,←(d (e a) (e b) (he a) (he b)).choose_spec,o];simp[e]
 have bq:∀a b,(2*jA)*(R a b:ℂ)=∑ j,(H a j*star (w b j) - star (H a j)*w b j):=fun a b=>by
  rw[←rg,←(d (e a) (w b) (he a) (hw b)).choose_spec,o];simp[e,sum_sub_distrib,mul_comm]
 have c1:∀a b,(2*jA)*(Q a b:ℂ)=
  ∑ i,∑ j,(w a i*H i j*star (w b j) - star (w a i)*star (H i j)*w b j):=fun a b=>by
  rw[←rg,←(d (w a) (w b) (hw a) (hw b)).choose_spec,o]
  simp[sum_sub_distrib,mul_assoc,mul_comm,mul_left_comm]
 have ac:∀a b,P b a= -P a b:=fun a b=>by
  have :(2*jA)*((P b a:ℂ)+(P a b:ℂ))=0:=by
   rw[pO,ak,ak,l a b,l b a];ring
  exact_mod_cast add_eq_zero_iff_eq_neg.mp ((m6.mp this).resolve_left (kE mG I_ne_zero))
 have bp:∀a b:Fin 3, -(∑ i,∑ j,w a i*(P i j:ℂ)*w b j)+(∑ i,w a i*(R i b:ℂ)) -
   (∑ j,(R j a:ℂ)*w b j) - (Q a b:ℂ)=0:=fun a b=>
  k1 (kE mG I_ne_zero) (by
   have t1:(2*jA)*∑ i,∑ j,w a i*(P i j:ℂ)*w b j=
    ∑ i,∑ j,(w a i*H i j*w b j - w a i*star (H i j)*w b j):=by
    simp_rw[mK,show ∀i j,(2*jA)*(w a i*(P i j:ℂ)*w b j)=
     w a i*((2*jA)*(P i j:ℂ))*w b j by intros;ring,ak];simp only[mul_sub,sub_mul]
   have t2:(2*jA)*∑ i,w a i*(R i b:ℂ)=
    ∑ i,∑ j,(w a i*H i j*star (w b j) - w a i*star (H i j)*w b j):=by
    simp_rw[mK,show ∀i,(2*jA)*(w a i*(R i b:ℂ))=w a i*((2*jA)*(R i b:ℂ)) by
      intros;ring,bq,mK,mul_sub,kU]
   have t3:(2*jA)*∑ j,(R j a:ℂ)*w b j=
    ∑ i,∑ j,(star (w a i)*star (H i j)*w b j - w a i*H i j*w b j):=by
    rw[qH];simp_rw[mK,←kU,bq,sum_mul,sub_mul];refine ks rfl fun j _=>ks rfl fun i _=> ?_
    rw[show star (H j i)=H i j from l j i,show H j i=star (H i j) from (l i j).symm];ring
   simp only[mH] at t1 t2 t3 ⊢;have hq:=c1 a b;simp only[mH] at hq;linear_combination -t1+t2 - t3 -
     hq)
 refine gc gy (star_ne_zero.mpr cp) P Q R ac ?_ fun a b=> ?_
 · by_contra h0;push Not at h0;obtain⟨b1,c0,_⟩:=h0;apply b2;ext a b
   have bZ:(H a b).im=0:=by
    have h:=(d (e a) (e b) (he a) (he b)).choose_spec;change _ =((P a b:ℤ):ℝ) at h;rw[b1 a b,
      Int.cast_zero] at h;simpa[e] using h
   have hV:Matrix.mulVec (bI t.im).transpose (fun j=>(H a j).re)=0:=by
    ext k;have hk:=(d (e a) (w k) (he a) (hw k)).choose_spec
    have a2:∀j,(H a j).im=0:=fun j=>by
     have h:=(d (e a) (e j) (he a) (he j)).choose_spec;change _ =((P a j:ℤ):ℝ) at h;rw[b1 a j,
       Int.cast_zero] at h;simpa[e] using h
    have dr:(∑ i,∑ j,(if i=a then (1:ℂ) else 0)*H i j*star ((if j=k then jA else 0)+t*(ag j
      k:ℂ))).im=0:=by change _ =((R a k:ℤ):ℝ) at hk;rw[c0 a k,Int.cast_zero] at hk;exact hk
    have h1:(∑ i,∑ j,(if i=a then (1:ℂ) else 0)*H i j*
     star ((if j=k then jA else 0)+t*(ag j k:ℂ))).im=
     -(∑ j:Fin 3,((if j=k then (1:ℝ) else 0)+t.im*ag j k)*(H a j).re):=by
     rw[qc a (fun i _ hi=>by simp[hi]) (fun h=>absurd (kD a) h),mC rfl]
     simp only[la,qI];rw[←pc];refine ks rfl fun j _=> ?_
     by_cases bc:j=k
     · subst bc;simp[Complex.mul_im,a2 j];ring
     · simp[bc,Complex.mul_im,a2 j];ring
    change ∑ j:Fin 3,((if j=k then (1:ℝ) else 0)+t.im*ag j k)*(H a j).re=0;linarith
   obtain⟨u,hu⟩:=(my (Matrix.transpose (bI t.im))).mpr (by
     rw[Matrix.det_transpose];exact (my (bI t.im)).mp (cf ((mU t).trans ch.le)))
   have:=jF (Matrix.mulVec (↑u⁻¹:Matrix (Fin 3) (Fin 3) ℝ)) hV
   rw[oX,←hu,Units.inv_mul,pS,Matrix.mulVec_zero] at this;exact pM (congrFun this b) bZ
 · have h:=jF (starRingEnd ℂ) (bp a b)
   have ct:∀i j,(starRingEnd ℂ) (w i j)=(if j=i then -jA else 0)+star t*(ag j i:ℂ):=
    fun i j=>by simp[w,bM,apply_ite (starRingEnd ℂ),conj_I,conj_ofReal]
   simp only[ml,kN,map_neg,oe,kk,map_intCast,nK,ct] at h
   have s1:∑ i,∑ j,((if i=a then -jA else 0)+star t*(ag i a:ℂ))*(P i j:ℂ)*
    ((if j=b then -jA else 0)+star t*(ag j b:ℂ))=
    -(P a b:ℂ) - jA*star t*(∑ k,((ag k a:ℂ)*(P k b:ℂ) - (P k a:ℂ)*(ag k b:ℂ)))+
    star t^2*∑ i,∑ j,(ag i a:ℂ)*(P i j:ℂ)*(ag j b:ℂ):=by
    have ab:∀i j,((if i=a then -jA else 0)+star t*(ag i a:ℂ))*(P i j:ℂ)*
     ((if j=b then -jA else 0)+star t*(ag j b:ℂ))=
     (if i=a then if j=b then -(P i j:ℂ) else 0 else 0)+
     (-jA*star t*(if j=b then (ag i a:ℂ)*(P i j:ℂ) else 0)+
      -jA*star t*(if i=a then (P i j:ℂ)*(ag j b:ℂ) else 0))+
     star t^2*((ag i a:ℂ)*(P i j:ℂ)*(ag j b:ℂ)):=fun i j=>by
     by_cases hi:i=a<;>by_cases hj:j=b<;>simp[hi,hj]
     · linear_combination (P a b:ℂ)*I_sq
     all_goals ring
    simp_rw[ab,mg,←mK];simp only[sum_ite_eq',sum_ite_irrel,sum_const_zero,kD,↓reduceIte]
    have hp:∑ x,(P a x:ℂ)*(ag x b:ℂ)= -(∑ x,(P x a:ℂ)*(ag x b:ℂ)):=by
     rw[←pc];exact ks rfl fun k _=>by rw[ac a k];push_cast;ring
    rw[hp,mH];ring
   have s2:(∑ i,((if i=a then -jA else 0)+star t*(ag i a:ℂ))*(R i b:ℂ))=
    -jA*(R a b:ℂ)+star t*∑ k,(ag k a:ℂ)*(R k b:ℂ):=by
    simp_rw[add_mul,ite_mul,nG,mg,kU,←mK]
    simp
   have s3:(∑ j,(R j a:ℂ)*((if j=b then -jA else 0)+star t*(ag j b:ℂ)))=
    -jA*(R b a:ℂ)+star t*∑ k,(R k a:ℂ)*(ag k b:ℂ):=by
    have hr:∀k,(R k a:ℂ)*(star t*(ag k b:ℂ))=star t*((R k a:ℂ)*(ag k b:ℂ)):=fun _=>by ring
    simp_rw[pO,mul_ite,lc,mg,hr,←mK];simp only[sum_ite_eq',kD,↓reduceIte];ring
   rw[s1,s2,s3] at h
   have hm:star t*(∑ k,((ag k a:ℂ)*((R k b:ℂ)+jA*(P k b:ℂ)) -
    ((R k a:ℂ)+jA*(P k a:ℂ))*(ag k b:ℂ)))=
    jA*star t*(∑ k,((ag k a:ℂ)*(P k b:ℂ) - (P k a:ℂ)*(ag k b:ℂ)))+
    star t*(∑ k,(ag k a:ℂ)*(R k b:ℂ)) - star t*(∑ k,(R k a:ℂ)*(ag k b:ℂ)):=by
    rw[mK,mK,mK,mK,←mg,←mH];exact ks rfl fun k _=>by ring
   linear_combination h+hm
private def aR (w dw:ℂ):ℝ:=(star w*dw).im/(2*jO*(1+jL w))
private def d7 (w dw:ℂ):ℝ:= -(star w*dw).im/(2*jO*jL w*(1+jL w))
private def bo (w ws wr:ℂ):ℝ:=(star ws*wr).im/(jO*(1+jL w)^2)
private lemma fW {w ws wr:ℂ} (hw:w≠0):
 bo w⁻¹ (-(ws/w^2)) (-(wr/w^2))=bo w ws wr:=by
 have i:0<jL w:=normSq_pos.mpr hw
 have d:(star (-(ws/w^2))* -(wr/w^2)).im=(star ws*wr).im/(jL w)^2:=by
  have h1:star (-(ws/w^2))* -(wr/w^2)=(star ws*wr)/((jL w)^2:ℝ):=by
   have j:(((jL w)^2:ℝ):ℂ)=(w*star w)^2:=by
    rw[ofReal_pow,←oL w];rfl
   rw[j];have h:star w≠0:=star_ne_zero.mpr hw;have e:star w≠0:=h
   rw[star_neg,neg_mul_neg,star_div₀,star_pow];field_simp[hw,e]
  rw[h1,rz]
 unfold bo;rw[d,normSq_inv];field_simp[oZ i,lj];ring
private lemma eS {w dw:ℂ} (hw:w≠0):
 aR w⁻¹ (-(dw/w^2))=d7 w dw:=by
 have h:0<jL w:=normSq_pos.mpr hw
 have h1:(star w⁻¹* -(dw/w^2)).im= -(star w*dw).im/(jL w)^2:=by
  have hz:star w⁻¹* -(dw/w^2)=(-(star w*dw))/((jL w)^2:ℝ):=by
   have i:(((jL w)^2:ℝ):ℂ)=(w*star w)^2:=by
    rw[ofReal_pow,←oL w];rfl
   rw[i];have e:star w≠0:=star_ne_zero.mpr hw;have d:star w≠0:=e;rw[star_inv₀];field_simp[hw,d]
  rw[hz,rz,Complex.neg_im]
 unfold aR d7;rw[h1,normSq_inv];field_simp[oZ h,lj];ring
private lemma jj {w dw:ℂ} (hw:w≠0):
 aR w dw - d7 w dw=(dw/w).im/(2*jO):=by
 have h:0<jL w:=normSq_pos.mpr hw
 have d:(dw/w).im=(star w*dw).im/jL w:=by
  have hz:dw/w=(star w*dw)/(jL w:ℝ):=by
   have i:((jL w:ℝ):ℂ)=w*star w:=by rw[←oL w];rfl
   rw[i];have e:star w≠0:=star_ne_zero.mpr hw;field_simp[hw,e]
  rw[hz,rz]
 unfold aR d7;rw[d];field_simp[oZ h,lj];ring
private def bg (g dg e d:ℂ):ℝ:=(((g.re*d.im - g.im*d.re+(e.re*dg.im - e.im*dg.re))*(2*jO*(1+jL g)) -
  (g.re*dg.im - g.im*dg.re)*
  (2*jO*(2*g.re*e.re+2*g.im*e.im)))/
  (2*jO*(1+jL g))^2)
private lemma en {g dg:ℝ→ℂ} {d:ℝ} {h e:ℂ}
 (hg:jZ g h d) (ak:jZ dg e d):
 jZ (fun t=>aR (g t) (dg t))
  (bg (g d) (dg d) h e) d:=by
 have i:jZ (fun t=>(g t).re) h.re d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt d hg
 have j:jZ (fun t=>(g t).im) h.im d:=rV.hasFDerivAt.comp_hasDerivAt d hg
 have l:jZ (fun t=>(dg t).re) e.re d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt d ak
 have o:jZ (fun t=>(dg t).im) e.im d:=rV.hasFDerivAt.comp_hasDerivAt d ak
 have ab:jZ (fun t=>(g t).re*(dg t).im - (g t).im*(dg t).re)
  (h.re*(dg d).im+(g d).re*e.im - (h.im*(dg d).re+(g d).im*e.re)) d:=
  (i.mul o).sub (j.mul l)
 have a1:jZ (fun t=>2*jO*(1+((g t).re*(g t).re+(g t).im*(g t).im)))
  (2*jO*((h.re*(g d).re+(g d).re*h.re)+(h.im*(g d).im+(g d).im*h.im))) d:=
  (((i.mul i).add (j.mul j)).const_add (1:ℝ)).const_mul (2*jO)
 have ac:2*jO*(1+((g d).re*(g d).re+(g d).im*(g d).im))≠0:=kE (kE mG lj)
   (oZ (by linarith[mul_self_nonneg (g d).re,mul_self_nonneg (g d).im]))
 have a2:(fun t=>aR (g t) (dg t))=fun t=>((g t).re*(dg t).im - (g t).im*(dg t).re)/
  (2*jO*(1+((g t).re*(g t).re+(g t).im*(g t).im))):=by
  ext t;simp[aR,normSq_apply,Complex.mul_im];ring
 have z:((h.re*(dg d).im+(g d).re*e.im -
  (h.im*(dg d).re+(g d).im*e.re))*
  (2*jO*(1+((g d).re*(g d).re+(g d).im*(g d).im))) -
  ((g d).re*(dg d).im - (g d).im*(dg d).re)*
  (2*jO*((h.re*(g d).re+(g d).re*h.re)+(h.im*(g d).im+(g d).im*h.im))))/
  (2*jO*(1+((g d).re*(g d).re+(g d).im*(g d).im)))^2=
  bg (g d) (dg d) h e:=by
  unfold bg;simp only[normSq_apply];ring
 rw[a2,←z];exact ab.div a1 ac
private lemma cm:lV (fun q:ℂ × ℂ=>aR q.1 q.2):=by
 unfold aR
 refine Continuous.div ?_ ?_ (fun q=>kE (kE mG lj)
  (oZ (by linarith[n8 q.1])))
 · exact nY.comp ((continuous_star.comp kO).mul lb)
 · exact jD.mul (jD.add (continuous_normSq.comp kO))
private lemma f7:
 lV (fun q:ℂ × ℂ × ℂ=>bo q.1 q.2.1 q.2.2):=by
 unfold bo
 refine Continuous.div ?_ ?_ (fun q=>kE lj
  (lg 2 (oZ (by linarith[n8 q.1]))))
 · exact nY.comp
    ((continuous_star.comp (kO.comp lb)).mul
     (lb.comp lb))
 · exact jD.mul
    ((jD.add (continuous_normSq.comp kO)).pow 2)
private lemma bV (t r:ℝ):
 jZ (fun x:ℝ=>(x,r)) ((1:ℝ),(0:ℝ)) t:=by
 simpa using ((o7 t).prodMk (pL r t)).hasDerivAt
private lemma bQ (s t:ℝ):
 jZ (fun x:ℝ=>(s,x)) ((0:ℝ),(1:ℝ)) t:=by
 simpa using ((pL s t).prodMk (o7 t)).hasDerivAt
private lemma d5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f:ℝ × ℝ→E} {p:ℝ × ℝ} (d:DifferentiableAt ℝ f p):
 jZ (fun t:ℝ=>f (t,p.2)) (fderiv ℝ f p (1,0)) p.1:=
 d.hasFDerivAt.comp_hasDerivAt p.1 (bV p.1 p.2)
private lemma di {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f:ℝ × ℝ→E} {p:ℝ × ℝ} (d:DifferentiableAt ℝ f p):
 jZ (fun t:ℝ=>f (p.1,t)) (fderiv ℝ f p (0,1)) p.2:=
 d.hasFDerivAt.comp_hasDerivAt p.2 (bQ p.1 p.2)
private lemma gJ {A B dAdr dBds:ℝ × ℝ→ℝ} {e a2 d b2:ℝ}
 (ha:e≤a2) (hb:d≤b2)
 (hA:kd A (kv e a2×ˢ kv d b2))
 (hB:kd B (kv e a2×ˢ kv d b2))
 (l:kd dAdr (kv e a2×ˢ kv d b2))
 (j:kd dBds (kv e a2×ˢ kv d b2))
 (bc:∀p∈kv e a2×ˢ kv d b2,jZ (fun t=>A (p.1,t)) (dAdr p) p.2)
 (ac:∀p∈kv e a2×ˢ kv d b2,jZ (fun t=>B (t,p.2)) (dBds p) p.1):
 (∫ s in e..a2,∫ r in d..b2,(dBds (s,r) - dAdr (s,r)))=
  (∫ s in e..a2,A (s,d))+(∫ r in d..b2,B (a2,r)) -
  (∫ s in e..a2,A (s,b2)) - (∫ r in d..b2,B (e,r)):=by
 have h:∀s∈kv e a2,∀g:ℝ × ℝ→ℝ,kd g (kv e a2×ˢ kv d b2)→
  IntervalIntegrable (fun r=>g (s,r)) volume d b2:=fun s hs g hg=>
  (hg.comp (jD.prodMk kK).continuousOn fun _ hr=>⟨hs,(kF hb).subset hr⟩).intervalIntegrable
 have i:∀r∈kv d b2,∀g:ℝ × ℝ→ℝ,kd g (kv e a2×ˢ kv d b2)→
  IntervalIntegrable (fun s=>g (s,r)) volume e a2:=fun r hr g hg=>
  (hg.comp (kK.prodMk jD).continuousOn fun _ hs=>⟨(kF ha).subset hs,hr⟩).intervalIntegrable
 let o:Set (ℝ × ℝ):=pb e a2×ˢ pb d b2
 have hi:∀{g:ℝ × ℝ→ℝ},kd g (kv e a2×ˢ kv d b2)→IntegrableOn g o:=fun hg=>
  (hg.integrableOn_compact (lH.prod lH)).mono_set (oR Set.Ioc_subset_Icc_self
    Set.Ioc_subset_Icc_self)
 have hP:∀g:ℝ × ℝ→ℝ,IntegrableOn g o→(∫ s in e..a2,∫ r in d..b2,g (s,r))=∫ z in o,g z:=fun g hg=>by
  simp only[np ha,np hb];exact (setIntegral_prod g hg).symm
 have ak:(∫ z in o,dAdr z)=(∫ s in e..a2,A (s,b2)) - ∫ s in e..a2,A (s,d):=by
  rw[←hP _ (hi l),jJ fun s hs=>ms
   (f:=fun r=>A (s,r)) (fun r hr=>bc (s,r) ⟨(kF ha).subset hs,(kF hb).subset hr⟩)
   (h s ((kF ha).subset hs) _ l),
   oU (i b2 ⟨hb,mE⟩ A hA) (i d ⟨mE,hb⟩ A hA)]
 have ab:(∫ z in o,dBds z)=(∫ r in d..b2,B (a2,r)) - ∫ r in d..b2,B (e,r):=by
  rw[show (∫ z in o,dBds z)=∫ r in pb d b2,∫ s in pb e a2,dBds (s,r) from by
    change ∫ z,dBds z ∂(Measure.prod volume volume).restrict (pb e a2×ˢ pb d b2)=_;rw[←mP];exact
     MeasureTheory.integral_prod_symm dBds (by
   rw[mP];exact hi j),
   ←np hb,jJ fun r hr=>(np ha).symm.trans (ms
     (f:=fun s=>B (s,r)) (fun s hs=>ac (s,r) ⟨(kF ha).subset hs,(kF hb).subset hr⟩)
     (i r ((kF hb).subset hr) _ j)),
   oU (h a2 ⟨ha,mE⟩ B hB) (h e ⟨mE,ha⟩ B hB)]
 rw[hP (fun z=>dBds z - dAdr z) ((hi j).sub (hi l)),integral_sub (hi j) (hi l),ab,ak];ring
private lemma f8 (g ws wr h:ℂ):
 bo g ws wr=bg g wr ws h - bg g ws wr h:=by
 dsimp only[bg,bo];have d:0<1+jL g:=by linarith[n8 g]
 have e:(star ws*wr).im=ws.re*wr.im - ws.im*wr.re:=by simp[Complex.mul_im];ring
 rw[e];field_simp[oZ d,lj];simp only[normSq_apply];ring
private lemma eJ {w:ℝ × ℝ→ℂ} {K U:Set (ℝ × ℝ)}
 (hU:IsOpen U) (d:K⊆U) (hw:ContDiffOn ℝ 2 w U):
 let ws:ℝ × ℝ→ℂ:=fun p=>fderiv ℝ w p (1,0);let wr:ℝ × ℝ→ℂ:=fun p=>fderiv ℝ w p (0,1)
 let d12:ℝ × ℝ→ℂ:=fun p=>(fderiv ℝ (fderiv ℝ w) p (1,0)) (0,1)
 let d21:ℝ × ℝ→ℂ:=fun p=>(fderiv ℝ (fderiv ℝ w) p (0,1)) (1,0)
 (∀p∈U,jZ (fun t=>w (t,p.2)) (ws p) p.1)∧
 (∀p∈U,jZ (fun t=>w (p.1,t)) (wr p) p.2)∧
 (∀p∈U,jZ (fun t=>wr (t,p.2)) (d12 p) p.1)∧
 (∀p∈U,jZ (fun t=>ws (p.1,t)) (d21 p) p.2)∧
 (∀p∈U,d12 p=d21 p)∧
 kd w K∧kd ws K∧kd wr K∧
 kd d12 K∧kd d21 K:=by
 let i:(ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=ContinuousLinearMap.apply ℝ ℂ (1,0)
 let h:(ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=ContinuousLinearMap.apply ℝ ℂ (0,1)
 have l:∀p∈U,ContDiffAt ℝ 2 w p:=fun p hp=>hw.contDiffAt (hU.mem_nhds hp)
 have ab:∀p∈U,DifferentiableAt ℝ w p:=fun p hp=>(l p hp).differentiableAt (by norm_num)
 have ac:∀p∈U,DifferentiableAt ℝ (fderiv ℝ w) p:=fun p hp=>
  ((l p hp).fderiv_right (m:=1) (by norm_num)).differentiableAt lx
 have j:kd (fderiv ℝ w) K:=(hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono d
 have e:kd (fderiv ℝ (fderiv ℝ w)) K:=
  ((hw.fderiv_of_isOpen hU (m:=1) (by norm_num)).continuousOn_fderiv_of_isOpen hU mE).mono
   d
 let z:(ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=
  h.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℂ) (1,0))
 let o:(ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=
  i.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℂ) (0,1))
 refine⟨fun p hp=>d5 (ab p hp),fun p hp=>di (ab p hp),fun p hp=>h.hasFDerivAt.comp_hasDerivAt p.1
   ((ac p hp).hasFDerivAt.comp_hasDerivAt p.1 (bV p.1 p.2)),
  fun p hp=>i.hasFDerivAt.comp_hasDerivAt p.2
   ((ac p hp).hasFDerivAt.comp_hasDerivAt p.2 (bQ p.1 p.2)),
  fun p hp=>((l p hp).isSymmSndFDerivAt (n:=2)
   (by simp[minSmoothness_of_isRCLikeNormedField])).eq (1,0) (0,1),
  hw.continuousOn.mono d,
  i.continuous.comp_continuousOn j,
  h.continuous.comp_continuousOn j,
  z.continuous.comp_continuousOn e,
  o.continuous.comp_continuousOn e⟩
private lemma dk {K:Set (ℝ × ℝ)} {g dg t j:ℝ × ℝ→ℂ}
 (hg:kd g K) (i:kd dg K)
 (h:kd t K) (l:kd j K):
 kd (fun p=>bg (g p) (dg p) (t p) (j p)) K:=by
 have d:∀{f:ℝ × ℝ→ℂ},kd f K→kd (fun p=>(f p).re) K:=fun hf=>pY.comp_continuousOn hf
 have e:∀{f:ℝ × ℝ→ℂ},kd f K→kd (fun p=>(f p).im) K:=fun hf=>nY.comp_continuousOn hf
 have ak:kd (fun p=>jL (g p)) K:=continuous_normSq.comp_continuousOn hg
 have o:kd (fun p=>2*jO*(1+jL (g p))) K:=lq.mul (lq.add ak)
 have ac:kd (fun p=>(g p).re*(j p).im - (g p).im*(j p).re+
  ((t p).re*(dg p).im - (t p).im*(dg p).re)) K:=
  (((d hg).mul (e l)).sub ((e hg).mul (d l))).add
   (((d h).mul (e i)).sub ((e h).mul (d i)))
 have ab:kd (fun p=>(g p).re*(dg p).im - (g p).im*(dg p).re) K:=
  ((d hg).mul (e i)).sub ((e hg).mul (d i))
 have z:kd (fun p=>2*jO*(2*(g p).re*(t p).re+2*(g p).im*(t p).im)) K:=
  lq.mul (((lq.mul (d hg)).mul (d h)).add
   ((lq.mul (e hg)).mul (e h)))
 unfold bg
 exact ((ac.mul o).sub (ab.mul z)).div (o.pow 2) fun p _=>lg 2 (kE (kE mG lj)
   (oZ (by linarith[n8 (g p)])))
private lemma gr {w:ℝ × ℝ→ℂ} {h a2 e b2:ℝ} (ha:h≤a2) (hb:e≤b2)
 {U:Set (ℝ × ℝ)} (hU:IsOpen U) (d:kv h a2×ˢ kv e b2⊆U)
 (hw:ContDiffOn ℝ 2 w U):
 (∫ s in h..a2,∫ r in e..b2,bo (w (s,r)) (deriv (fun t=>w (t,r)) s) (deriv (fun t=>w (s,t)) r))=
  (∫ s in h..a2,aR (w (s,e)) (deriv (fun t=>w (t,e)) s))+
  (∫ r in e..b2,aR (w (a2,r)) (deriv (fun t=>w (a2,t)) r)) -
  (∫ s in h..a2,aR (w (s,b2)) (deriv (fun t=>w (t,b2)) s)) -
  (∫ r in e..b2,aR (w (h,r)) (deriv (fun t=>w (h,t)) r)):=by
 let K:Set (ℝ × ℝ):=kv h a2×ˢ kv e b2
 obtain⟨i,j,bc,ak,bp,l,o,z,ac,ab⟩:=eJ hU d hw
 set ws:ℝ × ℝ→ℂ:=fun p=>fderiv ℝ w p (1,0)
 set wr:ℝ × ℝ→ℂ:=fun p=>fderiv ℝ w p (0,1)
 set d12:ℝ × ℝ→ℂ:=fun p=>(fderiv ℝ (fderiv ℝ w) p (1,0)) (0,1)
 set d21:ℝ × ℝ→ℂ:=fun p=>(fderiv ℝ (fderiv ℝ w) p (0,1)) (1,0)
 let A:ℝ × ℝ→ℝ:=fun p=>aR (w p) (ws p);let B:ℝ × ℝ→ℝ:=fun p=>aR (w p) (wr p)
 let dBds:ℝ × ℝ→ℝ:=fun p=>bg (w p) (wr p) (ws p) (d12 p)
 let dAdr:ℝ × ℝ→ℝ:=fun p=>bg (w p) (ws p) (wr p) (d21 p)
 have bZ:∀p∈U,bo (w p) (ws p) (wr p)=dBds p - dAdr p:=fun p hp=>by
  have hs:d12 p=d21 p:=bp p hp;dsimp only[dBds,dAdr];rw[hs];exact f8 _ _ _ _
 have cp:Set.uIcc h a2=kv h a2:=kF ha;have ch:Set.uIcc e b2=kv e b2:=kF hb
 have hmain:(∫ s in h..a2,∫ r in e..b2,(dBds (s,r) - dAdr (s,r)))=
  (∫ s in h..a2,A (s,e))+(∫ r in e..b2,B (a2,r)) -
  (∫ s in h..a2,A (s,b2)) - (∫ r in e..b2,B (h,r)):=
  gJ (A:=A) (B:=B) (dAdr:=dAdr) (dBds:=dBds) ha hb
   (cm.comp_continuousOn (l.prodMk o))
   (cm.comp_continuousOn (l.prodMk z))
   (dk l o z ab)
   (dk l z o ac)
   (fun p hp=>en (g:=fun t=>w (p.1,t)) (dg:=fun t=>ws (p.1,t))
    (j p (d hp)) (ak p (d hp)))
   (fun p hp=>en (g:=fun t=>w (t,p.2)) (dg:=fun t=>wr (t,p.2))
    (i p (d hp)) (bc p (d hp)))
 have ct:(∫ s in h..a2,∫ r in e..b2,
  bo (w (s,r)) (deriv (fun t=>w (t,r)) s) (deriv (fun t=>w (s,t)) r))=
  ∫ s in h..a2,∫ r in e..b2,(dBds (s,r) - dAdr (s,r)):=
  jJ fun s hs=>jJ fun r hr=>by
   have bq:(s,r)∈U:=d ⟨by rwa [←cp],by rwa [←ch]⟩
   have c0:deriv (fun t=>w (t,r)) s=ws (s,r):=(i (s,r) bq).deriv
   have c1:deriv (fun t=>w (s,t)) r=wr (s,r):=(j (s,r) bq).deriv;rw[c0,c1,bZ (s,r) bq]
 rw[ct,hmain]
 have cM:(∫ s in h..a2,A (s,e))=∫ s in h..a2,aR (w (s,e)) (deriv (fun t=>w (t,e)) s):=
  jJ fun s hs=>(jF (aR (w (s,e)))
   (i (s,e) (d ⟨cp▸hs,Set.left_mem_Icc.mpr hb⟩)).deriv).symm
 have c2:(∫ s in h..a2,A (s,b2))=∫ s in h..a2,aR (w (s,b2)) (deriv (fun t=>w (t,b2)) s):=
  jJ fun s hs=>(jF (aR (w (s,b2)))
   (i (s,b2) (d ⟨cp▸hs,Set.right_mem_Icc.mpr hb⟩)).deriv).symm
 have cX:(∫ r in e..b2,B (h,r))=∫ r in e..b2,aR (w (h,r)) (deriv (fun t=>w (h,t)) r):=
  jJ fun r hr=>(jF (aR (w (h,r)))
   (j (h,r) (d ⟨Set.left_mem_Icc.mpr ha,ch▸hr⟩)).deriv).symm
 have cT:(∫ r in e..b2,B (a2,r))=∫ r in e..b2,aR (w (a2,r)) (deriv (fun t=>w (a2,t)) r):=
  jJ fun r hr=>(jF (aR (w (a2,r)))
   (j (a2,r) (d ⟨Set.right_mem_Icc.mpr ha,ch▸hr⟩)).deriv).symm
 rw[cM,c2,cX,cT]
private lemma gz {g:ℝ→ℂ} {d t1:ℝ} (ht:d≤t1)
 (bq:kd (deriv g) (kv d t1))
 {U:Set ℝ} (hU:IsOpen U) (o:kv d t1⊆U)
 (bc:DifferentiableOn ℝ g U)
 (h0:g d≠0) (h:∀t∈kv d t1,‖g t - g d‖<‖g d‖):
 ∃l l1:ℂ,Complex.exp l=g d∧Complex.exp l1=g t1∧
  (∫ t in d..t1,(aR (g t) (deriv g t) - d7 (g t) (deriv g t)))=(l1 - l).im/(2*jO):=by
 have ac:∀t∈kv d t1,g t≠0:=fun t e ak=>by
  have:=h t e;rw[ak,zero_sub,qp] at this;exact lt_irrefl _ this
 have ab:∀t∈kv d t1,g t/g d∈slitPlane:=fun t e=>by
  rw[Complex.mem_slitPlane_iff]
  left
  have b2:‖g t/g d - 1‖<1:=by
   have :g t/g d - 1=(g t - g d)/g d:=by field_simp[h0]
   rw[this,rb];exact (div_lt_one (lR.mpr h0)).mpr (h t e)
  have:=(ou.mp (qW (g t/g d - 1))).1
  simp only[Complex.sub_re,Complex.one_re] at this;linarith
 let l:ℂ:=Complex.log (g d);let L:ℝ→ℂ:=fun t=>l+Complex.log (g t/g d)
 have i:Complex.exp l=g d:=Complex.exp_log h0
 have a1:Complex.exp (L t1)=g t1:=by
  rw[Complex.exp_add,i,
   Complex.exp_log (og (ac t1 (Set.right_mem_Icc.mpr ht)) h0),mul_div_cancel₀ _ h0]
 refine⟨l,L t1,i,a1, ?_⟩
 have j:Set.uIcc d t1=kv d t1:=kF ht
 have bp:∀t∈Set.uIcc d t1,jZ (fun x=>(L x).im/(2*jO))
  ((deriv g t/g t).im/(2*jO)) t:=fun t e=>by
  rw[j] at e;have ak:=(bc.differentiableAt (hU.mem_nhds (o e))).hasDerivAt
  have z:jZ (fun x=>Complex.log (g x/g d)) ((deriv g t/g d)/(g t/g d)) t:=
   HasDerivAt.clog_real (ak.div_const (g d)) (ab t e)
  rw[div_div_div_cancel_right₀ h0] at z
  have hL:jZ L (deriv g t/g t) t:=by simpa[L] using z.const_add l
  exact (rV.hasFDerivAt.comp_hasDerivAt t hL).div_const (2*jO)
 have a2:IntervalIntegrable (fun t=>(deriv g t/g t).im/(2*jO)) volume d t1:=by
  refine ContinuousOn.intervalIntegrable ?_;rw[j]
  exact (nY.comp_continuousOn
   (bq.div (bc.continuousOn.mono o) ac)).div_const (2*jO)
 have b1:L d=l:=by simp[L,div_self h0]
 rw[jJ (fun t e=>jj (ac t (j▸e))),ms bp a2,b1,Complex.sub_im];ring
private structure bD where
 u:ℝ × ℝ→ℂ
 v:ℝ × ℝ→ℂ
 ne_zero:∀p:ℝ × ℝ,u p≠0∨v p≠0
 ll:∀p:ℝ × ℝ,∃U:Set (ℝ × ℝ),IsOpen U∧p∈U∧∃u' v':ℝ × ℝ→ℂ,ContDiffOn ℝ 2 u' U∧ContDiffOn ℝ 2 v' U∧
   (∀q∈U,u' q≠0∨v' q≠0)∧
   (∀q∈U,u' q*v q=v' q*u q)
 ps:∀s r:ℝ,u (s+1,r)*v (s,r)=u (s,r)*v (s+1,r)
 pr:∀s r:ℝ,u (s,r+1)*v (s,r)=u (s,r)*v (s,r+1)
private def bd (F:bD) (p:ℝ × ℝ):ℝ:=
 open Classical in
 if F.v p≠0 then
  bo (F.u p/F.v p)
   (deriv (fun t=>F.u (t,p.2)/F.v (t,p.2)) p.1)
   (deriv (fun t=>F.u (p.1,t)/F.v (p.1,t)) p.2)
 else
  bo (F.v p/F.u p)
   (deriv (fun t=>F.v (t,p.2)/F.u (t,p.2)) p.1)
   (deriv (fun t=>F.v (p.1,t)/F.u (p.1,t)) p.2)
private lemma d8 (F:bD) {p:ℝ × ℝ} (hv:F.v p≠0):
 ∃U:Set (ℝ × ℝ),IsOpen U∧p∈U∧(∀q∈U,F.v q≠0)∧ContDiffOn ℝ 2 (fun q=>F.u q/F.v q) U:=by
 obtain⟨U,hU,j,u',v',bp,t,bq,d⟩:=F.ll p
 have o:v' p≠0:=fun h0=>by
  have:=d p j;rw[h0,nG,m6] at this
  exact this.elim (fun ab=>(bq p j).elim (fun h=>h ab) (fun h=>h h0)) hv
 let V:Set (ℝ × ℝ):={q∈U | v' q≠0}
 have hV:IsOpen V:=by
  rw[isOpen_iff_mem_nhds];intro q ⟨hqU,hqv'⟩
  have hc:kp v' q:=t.continuousOn.continuousAt (hU.mem_nhds hqU)
  have e:∀ᶠ z in nhds q,v' z≠0:=hc.preimage_mem_nhds (k6.mem_nhds hqv')
  filter_upwards [hU.mem_nhds hqU,e] with z ak l
  exact⟨ak,l⟩
 have i:∀q∈V,F.v q≠0:=fun q ⟨hqU,hqv'⟩ hvq=>by
  have:=d q hqU;rw[hvq,lc,eq_comm,m6] at this
  exact this.elim hqv' fun a2=>(F.ne_zero q).elim (fun h=>h a2) (fun h=>h hvq)
 have bc:ContDiffOn ℝ 2 u' V:=bp.mono fun _ h=>h.1
 have a1:ContDiffOn ℝ 2 (fun q=>(v' q)⁻¹) V:=fun q hq=>
  ((contDiffAt_inv ℝ hq.2).comp q (t.contDiffAt (hU.mem_nhds hq.1))).contDiffWithinAt
 have ac:ContDiffOn ℝ 2 (fun q=>u' q/v' q) V:=(bc.mul a1).congr fun _ _=>(lD _ _).symm
 refine⟨V,hV,⟨j,o⟩,i,ac.congr fun q hq=> ?_⟩
 exact (div_eq_div_iff (i q hq) hq.2).mpr (by linear_combination -(d q hq.1))
private lemma fj (F:bD) {p:ℝ × ℝ} (hu:F.u p≠0):
 ∃U:Set (ℝ × ℝ),IsOpen U∧p∈U∧(∀q∈U,F.u q≠0)∧ContDiffOn ℝ 2 (fun q=>F.v q/F.u q) U:=by
 let d:bD:=
  {
   u:=F.v,v:=F.u
   ne_zero:=fun q=>(F.ne_zero q).symm
   ll:=fun q=>by
    obtain⟨U,o,j,u',v',i,h,l,e⟩:=F.ll q
    exact⟨U,o,j,v',u',h,i,fun z hz=>(l z hz).symm,fun z hz=>(e z hz).symm⟩
   ps:=fun s r=>by linear_combination -(F.ps s r)
   pr:=fun s r=>by linear_combination -(F.pr s r)}
 exact d8 d hu
private lemma c3 (F:bD) {p:ℝ × ℝ} (hv:F.v p≠0):
 bd F p=bo (F.u p/F.v p)
  (deriv (fun t=>F.u (t,p.2)/F.v (t,p.2)) p.1)
  (deriv (fun t=>F.u (p.1,t)/F.v (p.1,t)) p.2):=by
 simp[bd,hv]
private lemma dl (F:bD) {p:ℝ × ℝ} (hu:F.u p≠0):
 bd F p=bo (F.v p/F.u p)
  (deriv (fun t=>F.v (t,p.2)/F.u (t,p.2)) p.1)
  (deriv (fun t=>F.v (p.1,t)/F.u (p.1,t)) p.2):=by
 by_cases hv:F.v p=0
 · simp[bd,hv]
 · obtain⟨U,o,i,_,j⟩:=d8 F hv
   have d:F.u p/F.v p≠0:=og hu hv
   have e:=(j.contDiffAt (o.mem_nhds i)).differentiableAt (by norm_num)
   have h:∀(f:ℝ→ℂ) (t:ℝ),f t=F.u p/F.v p→DifferentiableAt ℝ f t→
    deriv (fun s=>(f s)⁻¹) t= -(deriv f t/(F.u p/F.v p)^2):=fun f t ht l=>by
    change deriv f⁻¹ t=_;rw[(l.hasDerivAt.inv (ht▸d)).deriv,ht,neg_div]
   simp_rw[show ∀q,F.v q/F.u q=(F.u q/F.v q)⁻¹ from fun _=>(rh _ _).symm]
   rw[c3 F hv,h _ p.1 rfl (d5 e).differentiableAt,h _ p.2 rfl (di e).differentiableAt,fW d]
private theorem eo (F:bD):
 ∃k:ℤ,(∫ s in (0:ℝ)..1,∫ r in (0:ℝ)..1,bd F (s,r))=(k:ℝ):=by
 classical
 let W0:Set (ℝ × ℝ):={p | F.v p≠0∧‖F.u p/F.v p‖<2};let W1:Set (ℝ × ℝ):={p | F.u p≠0∧‖F.v p/F.u p‖<2}
 have hQ:∀p:ℝ × ℝ,∃ δ>(0:ℝ),(ka p (3*δ)⊆W0∧∀d∈ka p (3*δ),∀z∈ka p (3*δ),
   ‖F.u d/F.v d - F.u z/F.v z‖<1/4)∨ka p (3*δ)⊆W1:=fun p=>by
  by_cases h0:p∈W0
  · obtain⟨U,hU,ea,it,cp⟩:=d8 F h0.1
    have hc:=cp.continuousOn.continuousAt (hU.mem_nhds ea)
    obtain⟨δ,hδ,hs⟩:=jM.mp (kI (hU.mem_nhds ea)
     (kI ((continuous_norm.continuousAt.comp hc).eventually (gt_mem_nhds h0.2))
      (continuousAt_iff'.mp hc (1/8) (by norm_num))))
    refine⟨δ/3,by linarith,Or.inl ⟨fun q hq=>⟨it q (hs (by
     rw[ki] at hq ⊢;linarith)).1,
     (hs (by rw[ki] at hq ⊢;linarith)).2.1⟩,fun d h1 z h2=> ?_⟩⟩
    have d1:‖F.u d/F.v d - F.u p/F.v p‖<1/8:=by
     simpa[dist_eq_norm] using (hs (by rw[ki] at h1 ⊢;linarith)).2.2
    have d2:‖F.u z/F.v z - F.u p/F.v p‖<1/8:=by
     simpa[dist_eq_norm] using (hs (by rw[ki] at h2 ⊢;linarith)).2.2
    calc ‖F.u d/F.v d - F.u z/F.v z‖
          ≤‖F.u d/F.v d - F.u p/F.v p‖+‖F.u z/F.v z - F.u p/F.v p‖:=by
           simpa[norm_sub_rev] using rC (F.u d/F.v d) (F.u p/F.v p) (F.u z/F.v z)
         _ <1/4:=by linarith
  · have hR:p∈W1:=by
     by_cases hv:F.v p=0
     · exact⟨(F.ne_zero p).resolve_right (not_not.mpr hv),by simp[hv]⟩
     · have hH:2≤‖F.u p/F.v p‖:=not_lt.mp fun h=>h0 ⟨hv,h⟩
       exact⟨fun hu=>by
        simp[hu] at hH;linarith,by
        rw[←rh,oW];exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)⟩
    obtain⟨U,hU,ea,iu,cp⟩:=fj F hR.1
    obtain⟨δ,hδ,hs⟩:=jM.mp (kI (hU.mem_nhds ea)
     ((continuous_norm.continuousAt.comp (cp.continuousOn.continuousAt (hU.mem_nhds ea))).eventually
       (gt_mem_nhds hR.2)))
    exact⟨δ/3,by
     linarith,Or.inr fun q hq=>
     ⟨iu q (hs (by rw[ki] at hq ⊢;linarith)).1,(hs (by rw[ki] at hq ⊢;linarith)).2⟩⟩
 choose hx gf hδ using hQ
 obtain⟨hL,hB⟩:=(lH.prod lH).elim_finite_subcover
  (fun p=>ka p (hx p)) (fun _=>j6)
  fun p _=>jT.mpr ⟨p,jB (gf p)⟩
 have hS:hL.Nonempty:=by
  obtain⟨p,hp⟩:=jT.mp (hB (show ((0:ℝ),(0:ℝ))∈kv 0 1×ˢ kv 0 1 from⟨⟨mE,l8⟩,mE,l8⟩))
  exact⟨p,(jT.mp hp).choose⟩
 let hE:=hL.inf' hS hx;have hδ0:0<hE:=(qJ hS).mpr fun p _=>gf p;obtain⟨N,hN⟩:=oS (1/hE)
 have hJ:0<N:=Nat.pos_of_ne_zero fun h=>by subst h;simp at hN;linarith[one_div_pos.mpr hδ0]
 have _ :NeZero N:=⟨hJ.ne'⟩
 have ii:(1:ℝ)/N<hE:=(ox (Nat.cast_pos.mpr hJ)).mpr (by linarith[(ox hδ0).mp hN])
 let a:ℕ→ℝ:=fun k=>(k:ℝ)/N
 have a1:∀k,a k≤a (k+1):=fun k=>nr (by exact_mod_cast k.le_succ) N.cast_nonneg
 let ct:Fin N→Fin N→Set (ℝ × ℝ):=fun i j=>kv (a i.1) (a (i.1+1))×ˢ kv (a j.1) (a (j.1+1))
 have ic:∀i j:Fin N,(ct i j⊆W0∧∀d∈ct i j,∀z∈ct i j,
  ‖F.u d/F.v d - F.u z/F.v z‖<1/4)∨ct i j⊆W1:=fun i j=>by
  have hm:(a i.1,a j.1)∈kv (0:ℝ) 1×ˢ kv (0:ℝ) 1:=⟨⟨by positivity,div_le_one_of_le₀ (by
    exact_mod_cast i.2.le) N.cast_nonneg⟩,
    ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast j.2.le) N.cast_nonneg⟩⟩
  obtain⟨p,iw⟩:=jT.mp (hB hm);obtain⟨iv,i1⟩:=jT.mp iw
  have eM:ct i j⊆ka p (3*hx p):=fun q ⟨hq1,hq2⟩=>by
   have iD:dist q (a i.1,a j.1)≤1/N:=by
    have ig:∀k:ℕ,a (k+1) - a k=1/N:=fun k=>by simp[a,add_div]
    rw[nd];exact max_le (by rw[nf,oT (by linarith[hq1.1])];linarith[hq1.2,ig i.1])
     (by rw[nf,oT (by linarith[hq2.1])];linarith[hq2.2,ig j.1])
   exact ki.mpr ((ni q _ p).trans_lt
    (by linarith[ki.mp i1,ii,rD hx iv,gf p]))
  exact (hδ p).imp (fun⟨h1,h2⟩=>⟨eM.trans h1,fun d i6 z i4=>h2 d (eM i6) z (eM i4)⟩) eM.trans
 have hA:∀(K:Set (ℝ × ℝ)),nX K→∀(w:ℝ × ℝ→ℂ),(∀p∈K,∃U,IsOpen U∧p∈U∧ContDiffOn ℝ 2 w U)→
  ∃U,IsOpen U∧K⊆U∧ContDiffOn ℝ 2 w U:=fun K _ w h=>by
  refine⟨⋃ p:K,(h p.1 p.2).choose,isOpen_iUnion fun p=>(h p.1 p.2).choose_spec.1,
   fun p hp=>jT.mpr ⟨⟨p,hp⟩,(h p hp).choose_spec.2.1⟩,fun q hq=> ?_⟩
  obtain⟨p,hp⟩:=jT.mp hq
  exact (((h p.1 p.2).choose_spec.2.2 q hp).contDiffAt
   ((h p.1 p.2).choose_spec.1.mem_nhds hp)).contDiffWithinAt
 let g0:ℝ × ℝ→ℂ:=fun p=>F.u p/F.v p;let g1:ℝ × ℝ→ℂ:=fun p=>F.v p/F.u p
 have a2:∀d z,F.u d*F.v z=F.u z*F.v d→
  (F.v d=0↔F.v z=0)∧(F.u d=0↔F.u z=0)∧g0 d=g0 z∧g1 d=g1 z:=fun d z e=>by
  have hv:F.v d=0↔F.v z=0:=⟨fun h=>kr fun h'=>
   (F.ne_zero d).elim (fun hu=>hu (k2 h' (by simpa[h] using e))) (fun k=>k h),
   fun h=>kr fun h'=>
   (F.ne_zero z).elim (fun hu=>hu (k2 h' (by simpa[h] using e.symm))) (fun k=>k h)⟩
  have hu:F.u d=0↔F.u z=0:=⟨fun h=>kr fun h'=>
   (F.ne_zero d).elim (fun k=>k h) (fun k=>k (k1 h' (by simpa[h] using e.symm))),
   fun h=>kr fun h'=>
   (F.ne_zero z).elim (fun k=>k h) (fun k=>k (k1 h' (by simpa[h] using e)))⟩
  have hg:g0 d=g0 z:=if h:F.v d=0 then by simp[g0,h,hv.mp h]
   else (div_eq_div_iff h (hv.not.mp h)).mpr e
  exact⟨hv,hu,hg,by rw[show g1 d=(g0 d)⁻¹ from (rh _ _).symm,hg,rh]⟩
 have ed:∀s r,g0 (s+1,r)=g0 (s,r)∧g0 (s,r+1)=g0 (s,r):=
  fun s r=>⟨(a2 _ _ (F.ps s r)).2.2.1,(a2 _ _ (F.pr s r)).2.2.1⟩
 have eb:∀s r,g1 (s+1,r)=g1 (s,r)∧g1 (s,r+1)=g1 (s,r):=
  fun s r=>⟨(a2 _ _ (F.ps s r)).2.2.2,(a2 _ _ (F.pr s r)).2.2.2⟩
 let gb:Bool→ℝ × ℝ→ℂ:=fun b=>if b then g1 else g0
 let ch:Fin N→Fin N→Bool:=fun i j=>
  if ct i j⊆W0∧∀d∈ct i j,∀z∈ct i j,‖g0 d - g0 z‖<1/4 then false else true
 let eH:Bool→Fin N→ℕ→ℝ:=fun b i k=>
  ∫ s in a i.1..a (i.1+1),aR (gb b (s,a k)) (deriv (fun t=>gb b (t,a k)) s)
 let eV:Bool→ℕ→Fin N→ℝ:=fun b k j=>
  ∫ r in a j.1..a (j.1+1),aR (gb b (a k,r)) (deriv (fun t=>gb b (a k,t)) r)
 have eh:∀i j,ch i j=false→∀d∈ct i j,∀z∈ct i j,d∈W0∧‖g0 d - g0 z‖<1/4:=fun i j h=>
  have hp:ct i j⊆W0∧∀d∈ct i j,∀z∈ct i j,‖g0 d - g0 z‖<1/4:=ln.mp fun hn=>m3 (h.symm.trans (lF hn))
  fun d m1 z m2=>⟨hp.1 m1,hp.2 d m1 z m2⟩
 have ef:∀i j,ch i j=true→ct i j⊆W1:=
  fun i j h=>(ic i j).resolve_left fun h0=>m3 ((mC h0).symm.trans h)
 have fa:∀b p,(if b then p∈W1 else p∈W0)→(∃V,IsOpen V∧p∈V∧ContDiffOn ℝ 2 (gb b) V)∧
  bd F p=bo (gb b p) (deriv (fun t=>gb b (t,p.2)) p.1) (deriv (fun t=>gb b (p.1,t)) p.2):=by
  rintro (_ | _) p hp
  · obtain⟨V,hV,g2,_,hc⟩:=d8 F hp.1;exact⟨⟨V,hV,g2,hc⟩,c3 F hp.1⟩
  · obtain⟨V,hV,g2,_,hc⟩:=fj F hp.1;exact⟨⟨V,hV,g2,hc⟩,dl F hp.1⟩
 have h5:∀i j:Fin N,(∫ s in a i.1..a (i.1+1),∫ r in a j.1..a (j.1+1),bd F (s,r))=
  eH (ch i j) i j.1+eV (ch i j) (i.1+1) j - eH (ch i j) i (j.1+1) - eV (ch i j) i.1 j:=fun i j=>by
  have ie:∀p∈ct i j,if ch i j then p∈W1 else p∈W0:=fun p hp=>by
   cases hb:ch i j;exact (eh i j hb p hp p hp).1;exact ef i j hb hp
  obtain⟨U,hU,hG,cp⟩:=hA (ct i j) (lH.prod lH) (gb (ch i j))
   fun p hp=>(fa (ch i j) p (ie p hp)).1
  exact (jJ fun s hs=>jJ fun r hr=>(fa (ch i j) (s,r) (ie _ ⟨by
    rwa [kF (a1 _)] at hs,
    by rwa [kF (a1 _)] at hr⟩)).2).trans (gr (a1 _) (a1 _) hU hG cp)
 have ew:a 0=0:=by simp[a]
 have ev:a N=1:=div_self (Nat.cast_ne_zero.mpr hJ.ne')
 have hl:∀b i,eH b i N=eH b i 0:=fun b i=>jJ fun s _=>by
  have e:(fun t=>gb b (t,a N))=fun t=>gb b (t,a 0):=funext fun t=>by
   cases b; · simpa[gb,ev,ew] using (ed t 0).2
   · simpa[gb,ev,ew] using (eb t 0).2
  rw[congrFun e s,e]
 have hj:∀b j,eV b N j=eV b 0 j:=fun b j=>jJ fun r _=>by
  have e:(fun t=>gb b (a N,t))=fun t=>gb b (a 0,t):=funext fun t=>by
   cases b; · simpa[gb,ev,ew] using (ed 0 t).1
   · simpa[gb,ev,ew] using (eb 0 t).1
  rw[congrFun e r,e]
 have dj:lV (bd F):=pq.mpr fun p=>by
  have ib:∀(w:ℝ × ℝ→ℂ) U,IsOpen U→ p∈U→ContDiffOn ℝ 2 w U→
   (∀q∈U,bd F q=bo (w q) (deriv (fun t=>w (t,q.2)) q.1) (deriv (fun t=>w (q.1,t)) q.2))→
   kp (bd F) p:=fun w U hU ea cp he=>
   have df:=cp.fderivWithin hU.uniqueDiffOn (m:=1) (by norm_num)
   ((f7.comp_continuousOn (cp.continuousOn.prodMk
    ((df.clm_apply (nl (c:=((1:ℝ),(0:ℝ))))).continuousOn.prodMk
     (df.clm_apply (nl (c:=((0:ℝ),(1:ℝ))))).continuousOn))).continuousAt
    (hU.mem_nhds ea)).congr (jU (hU.mem_nhds ea) fun q hq=>by
     have hd:=(cp.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hq)
     have ds:deriv (fun t=>w (t,q.2)) q.1=_:=(hd.hasFDerivAt.comp_hasDerivAt q.1 (bV q.1 q.2)).deriv
     have dr:deriv (fun t=>w (q.1,t)) q.2=_:=(hd.hasFDerivAt.comp_hasDerivAt q.2 (bQ q.1 q.2)).deriv
     exact ((he q hq).trans (by rw[ds,dr,←oC (hU.uniqueDiffWithinAt hq) hd];rfl)).symm)
  exact (F.ne_zero p).elim
   (fun hu=>let ⟨U,hU,hp,h,hc⟩:=fj F hu;ib g1 U hU hp hc fun q hq=>dl F (h q hq))
   (fun hv=>let ⟨U,hU,hp,h,hc⟩:=d8 F hv;ib g0 U hU hp hc fun q hq=>c3 F (h q hq))
 have eR:∀(h:ℝ→ℝ),lV h→(∫ t in (0:ℝ)..1,h t)=∑ k:Fin N,∫ t in a k.1..a (k.1+1),h t:=fun h hc=>by
  rw[←ew,←ev,←intervalIntegral.sum_integral_adjacent_intervals fun k _=>(hc.intervalIntegrable _ _),
   sum_range]
 have hF:(∫ s in (0:ℝ)..1,∫ r in (0:ℝ)..1,bd F (s,r))=
  ∑ i:Fin N,∑ j:Fin N,(eH (ch i j) i j.1+eV (ch i j) (i.1+1) j -
   eH (ch i j) i (j.1+1) - eV (ch i j) i.1 j):=by
  rw[eR _ (lM (f:=fun s r=>bd F (s,r)) (dj.comp (kO.prodMk lb)) 0 1)];refine ks rfl fun i _=> ?_
  have :∀k:Fin N,IntervalIntegrable (fun s=>∫ r in a k.1..a (k.1+1),bd F (s,r))
   volume (a i.1) (a (i.1+1)):=fun k=>
   (lM (f:=fun s r=>bd F (s,r)) (dj.comp (kO.prodMk lb)) _ _).intervalIntegrable _ _
  calc (∫ s in a i.1..a (i.1+1),∫ r in (0:ℝ)..1,bd F (s,r))
        =∫ s in a i.1..a (i.1+1),∑ j:Fin N,∫ r in a j.1..a (j.1+1),bd F (s,r):=
         jJ fun s _=>eR _ (dj.comp (jD.prodMk kK))
       _ =∑ j:Fin N,_:=by
        rw[intervalIntegral.integral_finsetSum fun j _=>this j];exact ks rfl fun j _=>h5 i j
 let pr:Equiv.Perm (Fin N):=
  {
   toFun:=fun k=>⟨if k.1=0 then N - 1 else k.1 - 1,by split_ifs<;>omega⟩
   invFun:=fun k=>⟨if k.1+1=N then 0 else k.1+1,by split_ifs<;>omega⟩
   left_inv:=fun⟨k,hk⟩=>q9 (by
     dsimp only;by_cases h:k=0<;>simp only[h,↓reduceIte]<;> (try split_ifs)<;>omega)
   right_inv:=fun⟨k,hk⟩=>q9 (by dsimp only;by_cases h:k+1=N;(simp[h];omega);simp[h])}
 have gj:∀k:Fin N,(pr k).1+1=if k.1=0 then N else k.1:=fun k=>by
  change (if k.1=0 then N - 1 else k.1 - 1)+1=_;split_ifs<;>omega
 have h7:∀(f:Fin N→Bool) i,∑ j:Fin N,eH (f j) i (j.1+1)=∑ j:Fin N,eH (f (pr j)) i j.1:=
  fun f i=>(qK pr fun j=>eH (f j) i (j.1+1)).symm.trans (ks rfl fun j _=>by
   rw[gj];split_ifs with h0;rw[h0,hl];rfl)
 have h6:∀(f:Fin N→Bool) j,∑ i:Fin N,eV (f i) (i.1+1) j=∑ i:Fin N,eV (f (pr i)) i.1 j:=
  fun f j=>(qK pr fun i=>eV (f i) (i.1+1) j).symm.trans (ks rfl fun i _=>by
   rw[gj];split_ifs with h0;rw[h0,hj];rfl)
 have c0:∀(t0 t1:ℝ),t0≤t1→∀(γ:ℝ→ℝ × ℝ) (v:ℝ × ℝ),(∀t,jZ γ v t)→
  (∀t∈kv t0 t1,γ t∈W0∧γ t∈W1∧‖g0 (γ t) - g0 (γ t0)‖<1/4)→
  ∃l0 l1:ℂ,Complex.exp l0=g0 (γ t0)∧Complex.exp l1=g0 (γ t1)∧
   (∫ t in t0..t1,aR (g0 (γ t)) (deriv (g0∘γ) t)) -
   (∫ t in t0..t1,aR (g1 (γ t)) (deriv (g1∘γ) t))=(l1 - l0).im/(2*jO):=by
  intro t0 t1 ht γ v hγ bp;have hcγ:lV γ:=pq.mpr fun t=>(hγ t).continuousAt
  obtain⟨U,hU,hG,cp⟩:=hA (γ '' kv t0 t1) (lH.image hcγ) g0
   fun _ ⟨t,ak,he⟩=>by subst he;obtain⟨V,hV,g2,_,hc⟩:=d8 F (bp t ak).1.1;exact⟨V,hV,g2,hc⟩
  have cM:kv t0 t1⊆γ ⁻¹' U:=fun t ak=>hG ⟨t,ak,rfl⟩
  have h8:∀t∈γ ⁻¹' U,jZ (g0∘γ) (fderiv ℝ g0 (γ t) v) t:=fun t ak=>
   ((cp.differentiableOn (by
     norm_num)).differentiableAt (hU.mem_nhds ak)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have ho:kd (deriv (g0∘γ)) (kv t0 t1):=(((cp.fderivWithin hU.uniqueDiffOn (m:=1) (by
    norm_num)).clm_apply (nl (c:=v))).continuousOn.comp
    hcγ.continuousOn cM).congr fun t ak=>by
     dsimp only[Function.comp]
     rw[oC (hU.uniqueDiffWithinAt (cM ak))
      ((cp.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (cM ak)))]
     exact (h8 t (cM ak)).deriv
  have hK:=bp t0 ⟨mE,ht⟩
  have hH:(1/2:ℝ)≤‖g0 (γ t0)‖:=by
   have h2:‖g1 (γ t0)‖<2:=hK.2.1.2;have h0:g0 (γ t0)≠0:=og hK.2.1.1 hK.1.1
   rw[show g1 (γ t0)=(g0 (γ t0))⁻¹ from (rh _ _).symm,oW] at h2
   have:=(inv_lt_comm₀ (lR.mpr h0) (by norm_num:(0:ℝ)<2)).mp h2;linarith
  obtain⟨l0,l1,i0,hI,hX⟩:=gz (g:=g0∘γ) ht ho (hU.preimage hcγ) cM
   (fun t ak=>(h8 t ak).differentiableAt.differentiableWithinAt)
   (fun e=>by
     dsimp[Function.comp] at e;rw[e,norm_zero] at hH;linarith) (fun t ak=>by
      dsimp[Function.comp];exact nu (bp t ak).2.2 (by linarith))
  have ha:∀t∈Set.uIcc t0 t1,d7 (g0 (γ t)) (deriv (g0∘γ) t)=
   aR (g1 (γ t)) (deriv (g1∘γ) t):=fun t ak=>by
   rw[kF ht] at ak;have cX:g0 (γ t)≠0:=og (bp t ak).2.1.1 (bp t ak).1.1
   have i2:jZ (g1∘γ) (-(deriv (g0∘γ) t)/g0 (γ t)^2) t:=by
    have h1:=(h8 t (cM ak)).inv cX;rw[←(h8 t (cM ak)).deriv] at h1;exact h1.congr_of_eventuallyEq (
      kx fun u=>(rh (F.u (γ u)) (F.v (γ u))).symm)
   have hY:=(eS (w:=g0 (γ t)) (dw:=deriv (g0∘γ) t) cX).symm;rw[←neg_div,show -(deriv (g0∘γ) t)/g0 (γ
     t)^2=deriv (g1∘γ) t from i2.deriv.symm,show (g0 (γ t))⁻¹=g1 (γ t) from rh _ _] at hY;exact hY
  have ia:IntervalIntegrable (fun t=>aR (g0 (γ t)) (deriv (g0∘γ) t)) volume t0 t1:=
   (cm.comp_continuousOn ((cp.continuousOn.comp hcγ.continuousOn cM).prodMk
     ho)).intervalIntegrable_of_Icc ht
  have hZ:IntervalIntegrable (fun t=>d7 (g0 (γ t)) (deriv (g0∘γ) t)) volume t0 t1:=
   (cm.comp_continuousOn (((cp.continuousOn.comp hcγ.continuousOn cM).inv₀ fun t ak=>
    og (bp t ak).2.1.1 (bp t ak).1.1).prodMk
    ((ho.div ((cp.continuousOn.comp hcγ.continuousOn cM).pow 2) fun t ak=>
     lg 2 (og (bp t ak).2.1.1 (bp t ak).1.1)).neg))).intervalIntegrable_of_Icc ht
    |>.congr fun t ak=>by
     rw[Set.uIoc_of_le ht] at ak
     exact eS (og (bp t (Set.Ioc_subset_Icc_self ak)).2.1.1 (bp t (Set.Ioc_subset_Icc_self ak)).1.1)
  rw[←jJ ha,←oU ia hZ];exact⟨l0,l1,i0,hI,hX⟩
 let bZ:Bool→ℤ:=fun b=>if b then 1 else 0
 have hO:∀(b1 b2:Bool) (t0 t1:ℝ),t0≤t1→∀(γ:ℝ→ℝ × ℝ) (v:ℝ × ℝ),(∀t,jZ γ v t)→
  (b1=false→∀t∈kv t0 t1,γ t∈W0∧‖g0 (γ t) - g0 (γ t0)‖<1/4)→
  (b2=false→∀t∈kv t0 t1,γ t∈W0∧‖g0 (γ t) - g0 (γ t0)‖<1/4)→
  (b1=true→∀t∈kv t0 t1,γ t∈W1)→(b2=true→∀t∈kv t0 t1,γ t∈W1)→
  ∃l0 l1:ℂ,(bZ b2 - bZ b1≠0→Complex.exp l0=g0 (γ t0)∧Complex.exp l1=g0 (γ t1))∧
   ((∫ t in t0..t1,aR (gb b1 (γ t)) (deriv (gb b1∘γ) t)) -
    (∫ t in t0..t1,aR (gb b2 (γ t)) (deriv (gb b2∘γ) t)))=
   ((bZ b2 - bZ b1:ℤ):ℝ)*((l1 - l0).im/(2*jO)):=by
  intro b1 b2 t0 t1 ht γ v hγ ik ij i5 i3
  cases b1<;>cases b2
  · exact⟨0,0,fun h=>absurd rfl h,by simp[bZ]⟩
  · obtain⟨l0,l1,e0,e1,hi⟩:=c0 t0 t1 ht γ v hγ fun t hm=>⟨(ik rfl t hm).1,i3 rfl t hm,(ik rfl t
      hm).2⟩
    exact⟨l0,l1,fun _=>⟨e0,e1⟩,by simpa[gb,bZ] using hi⟩
  · obtain⟨l0,l1,e0,e1,hi⟩:=c0 t0 t1 ht γ v hγ fun t hm=>⟨(ij rfl t hm).1,i5 rfl t hm,(ij rfl t
      hm).2⟩
    exact⟨l0,l1,fun _=>⟨e0,e1⟩,by
      simp only[gb,↓reduceIte,kl,bZ,Int.reduceSub,oA,Int.cast_one];linarith⟩
  · exact⟨0,0,fun h=>absurd rfl h,by simp[bZ]⟩
 have cT:∀k:Fin N,a ((pr k).1+1)∈kv (a (pr k).1) (a ((pr k).1+1)):=fun _=>⟨a1 _,mE⟩
 have e2:∀d z,F.u d*F.v z=F.u z*F.v d→(d∈W0→z∈W0)∧(d∈W1→z∈W1):=fun d z e=>
  let ⟨hv,hu,e0,e1⟩:=a2 d z e
  ⟨fun⟨h,l⟩=>⟨hv.not.mp h,by
    change ‖g0 z‖<2;rwa [←e0]⟩,fun⟨h,l⟩=>⟨hu.not.mp h,by change ‖g1 z‖<2;rwa [←e1]⟩⟩
 have ac:∀(k:Fin N) t,(F.u (t,a ((pr k).1+1))*F.v (t,a k.1)=F.u (t,a k.1)*F.v (t,a ((pr k).1+1)))∧
  (F.u (a ((pr k).1+1),t)*F.v (a k.1,t)=F.u (a k.1,t)*F.v (a ((pr k).1+1),t)):=fun k t=>by
  rw[gj];split_ifs with h
  · exact⟨by simpa[h,ev,ew] using F.pr t 0,by simpa[h,ev,ew] using F.ps 0 t⟩
  · exact⟨rfl,rfl⟩
 let sH:Fin N→Fin N→ℤ:=fun i j=>bZ (ch i (pr j)) - bZ (ch i j)
 let sV:Fin N→Fin N→ℤ:=fun i j=>bZ (ch i j) - bZ (ch (pr i) j)
 have iz:∀i j,∃l0 l1:ℂ,
  (sH i j≠0→Complex.exp l0=g0 (a i.1,a j.1)∧Complex.exp l1=g0 (a (i.1+1),a j.1))∧
  eH (ch i j) i j.1 - eH (ch i (pr j)) i j.1=(sH i j:ℝ)*((l1 - l0).im/(2*jO)):=fun i j=>
  hO (ch i j) (ch i (pr j)) _ _ (a1 _) (fun t=>(t,a j.1)) (1,0) (fun t=>bV t (a j.1))
   (fun h t hm=>eh i j h _ ⟨hm,mE,a1 _⟩ _ ⟨⟨mE,a1 _⟩,mE,a1 _⟩)
   (fun h t hm=>let ⟨w,o⟩:=eh i (pr j) h _ ⟨hm,cT j⟩ (a i.1,a ((pr j).1+1)) ⟨⟨mE,a1 _⟩,cT j⟩
    ⟨(e2 _ _ (ac j t).1).1 w,by rwa [←(a2 _ _ (ac j t).1).2.2.1,←(a2 _ _ (ac j (a i.1)).1).2.2.1]⟩)
   (fun h t hm=>ef i j h ⟨hm,mE,a1 _⟩)
   (fun h t hm=>(e2 _ _ (ac j t).1).2 (ef i (pr j) h ⟨hm,cT j⟩))
 have iy:∀i j,∃l0 l1:ℂ,
  (sV i j≠0→Complex.exp l0=g0 (a i.1,a j.1)∧Complex.exp l1=g0 (a i.1,a (j.1+1)))∧
  eV (ch (pr i) j) i.1 j - eV (ch i j) i.1 j=(sV i j:ℝ)*((l1 - l0).im/(2*jO)):=fun i j=>
  hO (ch (pr i) j) (ch i j) _ _ (a1 _) (fun t=>(a i.1,t)) (0,1) (fun t=>bQ (a i.1) t)
   (fun h t hm=>let ⟨w,o⟩:=eh (pr i) j h _ ⟨cT i,hm⟩ (a ((pr i).1+1),a j.1) ⟨cT i,mE,a1 _⟩
    ⟨(e2 _ _ (ac i t).2).1 w,by rwa [←(a2 _ _ (ac i t).2).2.2.1,←(a2 _ _ (ac i (a j.1)).2).2.2.1]⟩)
   (fun h t hm=>eh i j h _ ⟨⟨mE,a1 _⟩,hm⟩ _ ⟨⟨mE,a1 _⟩,mE,a1 _⟩)
   (fun h t hm=>(e2 _ _ (ac i t).2).2 (ef (pr i) j h ⟨cT i,hm⟩))
   (fun h t hm=>ef i j h ⟨⟨mE,a1 _⟩,hm⟩)
 choose ir hz eU hW using iz
 choose iq hy eT hT using iy
 have hh:∀i j:Fin N,g0 (a ((pr i).1+1),a j.1)=g0 (a i.1,a j.1):=fun i j=>(a2 _ _ (ac i (a
   j.1)).2).2.2.1
 have hf:∀i j:Fin N,g0 (a i.1,a ((pr j).1+1))=g0 (a i.1,a j.1):=fun i j=>(a2 _ _ (ac j (a
   i.1)).1).2.2.1
 let f3:Fin N→Fin N→ℂ:=fun i j=>(sH (pr i) j:ℂ)*hz (pr i) j - (sH i j:ℂ)*ir i j+
  (sV i (pr j):ℂ)*hy i (pr j) - (sV i j:ℂ)*iq i j
 have hM:∀i j,∃n:ℤ,(f3 i j).im/(2*jO)=n:=fun i j=>by
  by_cases h0:sH (pr i) j=0∧sH i j=0∧sV i (pr j)=0∧sV i j=0
  · exact⟨0,by simp[f3,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2]⟩
  · have cX:g0 (a i.1,a j.1)≠0:=by
     by_cases h1:sH (pr i) j≠0
     · exact ((eU (pr i) j h1).2.trans (hh i j))▸ph _
     · by_cases h2:sH i j≠0
       · exact (eU i j h2).1▸ph _
       · by_cases h3:sV i (pr j)≠0
         · exact ((eT i (pr j) h3).2.trans (hf i j))▸ph _
         · push Not at h1 h2 h3
           exact (eT i j fun h4=>h0 ⟨h1,h2,h3,h4⟩).1▸ph _
    have tm:∀(c:ℤ) (l:ℂ),(c≠0→Complex.exp l=g0 (a i.1,a j.1))→
     Complex.exp ((c:ℂ)*l)=g0 (a i.1,a j.1)^c:=fun c l h=>by
     by_cases hc:c=0
     · simp[hc]
     · rw[Complex.exp_int_mul,h hc]
    have hI:Complex.exp (f3 i j)=1:=by
     dsimp only[f3];simp only[mc,←neg_mul,←oA,Complex.exp_add]
     rw[tm _ _ fun h=>(eU (pr i) j h).2.trans (hh i j),tm _ _ fun h=>(eU i j (neg_ne_zero.mp h)).1,
      tm _ _ fun h=>(eT i (pr j) h).2.trans (hf i j),
      tm _ _ fun h=>(eT i j (neg_ne_zero.mp h)).1,
      ←zpow_add₀ cX,←zpow_add₀ cX,←zpow_add₀ cX,
      show sH (pr i) j+ -sH i j+sV i (pr j)+ -sV i j=0 by dsimp[sH,sV];ring,zpow_zero]
    obtain⟨n,hn⟩:=Complex.exp_eq_one_iff.mp hI
    exact⟨n,by rw[hn];simp[Complex.mul_im,Real.pi_ne_zero]⟩
 choose nv ix using hM
 refine⟨∑ i,∑ j,nv i j, ?_⟩
 have hP:(∑ i,∑ j,(eH (ch i j) i j.1+eV (ch i j) (i.1+1) j - eH (ch i j) i (j.1+1) - eV (ch i j) i.1
   j))=
  (∑ i,∑ j,(eH (ch i j) i j.1 - eH (ch i (pr j)) i j.1))+
  (∑ i,∑ j,(eV (ch (pr i) j) i.1 j - eV (ch i j) i.1 j)):=by
  have s1:(∑ i,∑ j,eH (ch i j) i (j.1+1))=∑ i,∑ j,eH (ch i (pr j)) i j.1:=
   ks rfl fun i _=>h7 (ch i) i
  have s2:(∑ i,∑ j,eV (ch i j) (i.1+1) j)=∑ i,∑ j,eV (ch (pr i) j) i.1 j:=by
   rw[qH,ks rfl fun j _=>h6 (fun i=>ch i j) j,qH]
  simp only[mc,mg,pc] at*;linarith
 rw[hF,hP];simp_rw[hW,hT,Int.cast_sum,←ix]
 have t1:(∑ i,∑ j,(sH (pr i) j:ℝ)*(hz (pr i) j).im)=∑ i,∑ j,(sH i j:ℝ)*(hz i j).im:=
  qK pr fun i=>∑ j,(sH i j:ℝ)*(hz i j).im
 have t2:(∑ i,∑ j,(sV i (pr j):ℝ)*(hy i (pr j)).im)=∑ i,∑ j,(sV i j:ℝ)*(hy i j).im:=
  ks rfl fun i _=>qK pr fun j=>(sV i j:ℝ)*(hy i j).im
 simp only[f3,Complex.sub_im,pB,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
  nG,nt,mul_div_assoc',←rR,mH,mg,
  mul_sub,t1,t2];ring
end P1
section P2
open ContDiff Manifold Topology TopologicalSpace OMA.S_mo_386664
section Family
variable (M:Fin 3→Fin 3→ℝ)
private lemma b5 {k:ℕ} (i:Fin k) (z:j8 k):‖z i‖≤‖z‖:=by
 rw[mD]
 have h1:‖z i‖^2≤∑ j:Fin k,‖z j‖^2:=single_le_sum (fun j _=>mj ‖z j‖) (kD i)
 simpa[Real.sqrt_sq (norm_nonneg _)] using rE h1
private lemma cy {n:ℕ} (p:ComplexUnitBall n):‖p.1‖<1:=by
 simpa[ComplexUnitBall] using p.2
private def ep (t:ℂ) (i j:Fin 3):ℂ:=(if i=j then jA else 0)+t*(M i j:ℂ)
private abbrev cv:Type:=(Fin 3→ℤ) ×(Fin 3→ℤ)
private def ao (t:ℂ) (n:cv):j8 3:=mn 2 fun i:Fin 3=>(n.1 i:ℂ)+∑ j:Fin 3,ep M t i j*(n.2 j:ℂ)
private lemma bY (t:ℂ):ao M t 0=0:=by
 ext i;simp[ao]
private lemma dm (t:ℂ) (n m:cv):
 ao M t (n+m)=ao M t n+ao M t m:=by
 ext i
 simp only[ao,WithLp.ofLp_add,nR,Prod.fst_add,Prod.snd_add,Int.cast_add,pO,mg];ring
private lemma cC (t:ℂ) (n:cv):
 ao M t (-n)= -ao M t n:=by
 ext i
 simp only[ao,WithLp.ofLp_neg,Pi.neg_apply,Prod.fst_neg,Prod.snd_neg,oA,mul_neg,pc];ring
private lemma cg (hM:∀i j, |M i j| <1/32) {t:ℂ} (ht:‖t‖<1)
 {n:cv} (hn:n≠0):(1/4:ℝ)≤‖ao M t n‖:=by
 by_cases h2:n.2=0
 · have h1:n.1≠0:=fun h=>hn (mW h h2)
   obtain⟨k,hk⟩:∃k:Fin 3,n.1 k≠0:=Function.ne_iff.mp h1
   have bp:(1:ℝ)≤ |(n.1 k:ℝ)| :=by exact_mod_cast qY hk
   have d:‖(ao M t n) k‖≤‖ao M t n‖:=b5 k _;have o:(ao M t n) k=(n.1 k:ℂ):=by simp[ao,h2]
   rw[o,Complex.norm_intCast] at d;linarith
 · let a1:Finset ℝ:=Finset.univ.image fun j:Fin 3=> |(n.2 j:ℝ)|
   obtain⟨k,_,e⟩:=Finset.exists_max_image Finset.univ
    (fun j:Fin 3=> |(n.2 j:ℝ)|) Finset.univ_nonempty
   let K:ℝ:= |(n.2 k:ℝ)|
   have b2:(1:ℝ)≤K:=by
    obtain⟨j,hj⟩:=Function.ne_iff.mp h2;have ac:(1:ℝ)≤ |(n.2 j:ℝ)| :=by exact_mod_cast qY hj
    exact ac.trans (e j (kD j))
   have hy: |t.im| ≤1:=(mU t).trans ht.le
   have ak:((ao M t n) k).im=(n.2 k:ℝ)+t.im*∑ j:Fin 3,M k j*(n.2 j:ℝ):=by
    simp only[ao,ep,pB,Complex.intCast_im,ok,nS];fin_cases k<;>simp[Complex.mul_im]<;>ring
   have bc: |t.im*∑ j:Fin 3,M k j*(n.2 j:ℝ)| ≤(3/32)*K:=by
    rw[pv]
    have z: |∑ j:Fin 3,M k j*(n.2 j:ℝ)| ≤∑ j:Fin 3,(1/32)*K:=by
     refine (Finset.abs_sum_le_sum_abs _ _).trans (nQ fun j _=> ?_)
     rw[pv];exact mo (hM k j).le (e j (kD j)) (q8 _) (by norm_num)
    have l: |∑ j:Fin 3,M k j*(n.2 j:ℝ)| ≤(3/32)*K:=by
     simpa using z.trans_eq (by simp;ring)
    calc |t.im| * |∑ j,M k j*(n.2 j:ℝ)| ≤1*((3/32)*K):=mo hy l (q8 _) l8
         _ =(3/32)*K:=la _
   have ab:(29/32)*K≤ |((ao M t n) k).im| :=by
    rw[ak]
    have a2:K≤ |(n.2 k:ℝ)+t.im*∑ j,M k j*(n.2 j:ℝ)| + |t.im*∑ j,M k j*(n.2 j:ℝ)| :=by
     simpa[K] using abs_sub_le ((n.2 k:ℝ))
      (-t.im*∑ j,M k j*(n.2 j:ℝ)) (0:ℝ)
    linarith
   have d: |((ao M t n) k).im| ≤‖ao M t n‖:=(mU _).trans (b5 k _);linarith
private def au (t:ℂ):Setoid (j8 3) where
 r z₁ z₂:=∃n:cv,z₂=z₁+ao M t n
 iseqv:=
  {
   refl:=fun z=>⟨0,by simp[bY]⟩
   symm:=fun⟨n,hn⟩=>⟨-n,by rw[hn,cC];abel⟩
   trans:=fun⟨n,hn⟩ ⟨m,hm⟩=>⟨n+m,by rw[hm,hn,dm,oa]⟩}
private abbrev d9 (t:ℂ):Type:=Quotient (au M t)
private def b8 (t:ℂ):j8 3→d9 M t:=nx (au M t)
private lemma dn (t:ℂ):IsOpenMap (b8 M t):=by
 intro U h;change IsOpen (b8 M t ⁻¹' (b8 M t '' U))
 have d:b8 M t ⁻¹' (b8 M t '' U)=⋃ n:cv,(fun z=>z+ao M t n) ⁻¹' U:=by
  ext z;simp only[mQ,jT]
  constructor
  · rintro⟨w,hw,e⟩
    obtain⟨n,rfl⟩:=mx e;exact⟨-n,by simpa[cC] using hw⟩
  · rintro⟨n,hn⟩
    exact⟨z+ao M t n,hn,nH ⟨-n,by simp[cC]⟩⟩
 rw[d];exact isOpen_iUnion fun n=>h.preimage (kK.add jD)
private lemma gd (hM:∀i j, |M i j| <1/32) {t:ℂ} (ht:‖t‖<1)
 (e:j8 3):InjOn (b8 M t) (ka e (1/16)):=by
 intro d o z l ab;obtain⟨n,rfl⟩:∃n:cv,z=d+ao M t n:=mx ab;by_contra hn0
 have hn:n≠0:=fun h=>hn0 (by simp[h,bY])
 have ak:=cg M hM ht hn
 have ac:‖ao M t n‖<1/8:=by
  calc ‖ao M t n‖=dist (d+ao M t n) d:=by simp[dist_eq_norm]
       _ ≤dist (d+ao M t n) e+dist e d:=ni _ _ _
       _ <1/16+1/16:=add_lt_add (ki.mp l) (mem_ball'.mp o)
       _ =1/8:=by norm_num
 linarith
private def am (hM:∀i j, |M i j| <1/32) {t:ℂ} (ht:‖t‖<1)
 (d:j8 3):oP (d9 M t) (j8 3):=
 let B:Set (j8 3):=ka d (1/16);let S:Set (d9 M t):=b8 M t '' B;let e:InjOn (b8 M t) B:=gd M hM ht d
 let inv:d9 M t→j8 3:=fun x=>
  open Classical in if hx:x∈S then hx.choose else d
 {
  toFun:=inv
  invFun:=b8 M t
  source:=S
  target:=B
  map_source':=fun x hx=>by simp only[inv,kf hx];exact hx.choose_spec.1
  map_target':=fun z hz=>⟨z,hz,rfl⟩
  left_inv':=fun x hx=>by simp only[inv,kf hx];exact hx.choose_spec.2
  right_inv':=fun z hz=>by
   have hx:b8 M t z∈S:=⟨z,hz,rfl⟩;simp only[inv,kf hx];exact e hx.choose_spec.1 hz hx.choose_spec.2
  open_source:=dn M t B j6
  open_target:=j6
  continuousOn_toFun:=by
   refine qC (dn M t B j6) |>.mpr fun V hV=> ?_
   have o:S∩inv ⁻¹' V=b8 M t '' (B∩V):=by
    ext x;constructor
    · rintro⟨hx,l⟩
      refine⟨inv x,⟨by simp only[inv,kf hx];exact hx.choose_spec.1,l⟩, ?_⟩
      simp only[inv,kf hx];exact hx.choose_spec.2
    · rintro⟨z,⟨h,ab⟩,rfl⟩
      have hx:b8 M t z∈S:=⟨z,h,rfl⟩;refine⟨hx, ?_⟩
      have :inv (b8 M t z)=z:=by
       simp only[inv,kf hx];exact e hx.choose_spec.1 h hx.choose_spec.2
      change inv (b8 M t z)∈V;rwa [this]
   rw[o];exact dn M t _ (j6.inter hV)
  continuousOn_invFun:=kP.continuousOn}
private abbrev aC (d:∀i j, |M i j| <1/32) {t:ℂ}
 (ht:‖t‖<1):ChartedSpace (j8 3) (d9 M t) where
 atlas:=m0 (am M d ht)
 chartAt x:=am M d ht x.out
 mem_chart_source x:=⟨x.out,jB (by norm_num),Quotient.out_eq x⟩
 chart_mem_atlas x:=⟨x.out,rfl⟩
private lemma dX (e:∀i j, |M i j| <1/32) {t:ℂ} (ht:‖t‖<1):
 let _:=aC M e ht
 IsManifold (j9 3) ω (d9 M t):=by
 let _ :ChartedSpace (j8 3) (d9 M t):=aC M e ht
 have d:∀za o:j8 3,ContDiffOn ℂ ω ((am M e ht za).symm≫ₕ am M e ht o)
   ((am M e ht za).symm≫ₕ am M e ht o).source:=by
  intro za o z hz;let ea:=am M e ht za;let h:=am M e ht o
  obtain⟨n,hn⟩:∃n:cv,h (b8 M t z)=z+ao M t n:=mx (h.left_inv hz.2).symm
  have l:kp (fun w=>h (b8 M t w) - w) z:=
   ((h.continuousOn.continuousAt (h.open_source.mem_nhds hz.2)).comp
    kP.continuousAt).sub nV
  have ak:∀ᶠ w in nhds z,h (b8 M t w)=w+ao M t n:=by
   filter_upwards [(ea.symm≫ₕ h).open_source.mem_nhds hz,
    Metric.tendsto_nhds.mp l (1/8) (by norm_num)] with w hw hdist
   obtain⟨m,hm⟩:∃m:cv,h (b8 M t w)=w+ao M t m:=mx (h.left_inv hw.2).symm
   have ac:m=n:=by
    by_contra hne;have a2:=cg M e ht (lo.mpr hne)
    have a1:‖ao M t (m - n)‖<1/8:=by
     simpa[dist_eq_norm,hm,hn,sub_eq_add_neg,dm,cC] using hdist
    linarith
   rw[hm,ac]
  exact ((qa.add contDiffAt_const).congr_of_eventuallyEq ak).contDiffWithinAt
 have _ :HasGroupoid (d9 M t) (contDiffGroupoid ω (j9 3)):=⟨by
   rintro _ _ ⟨z₁,rfl⟩ ⟨z₂,rfl⟩
   exact⟨by
    simpa[contDiffPregroupoid] using d z₁ z₂,
    by simpa[contDiffPregroupoid] using d z₂ z₁⟩⟩
 exact⟨⟩
private def aH (d:∀y:ℝ, |y| ≤1→IsUnit (1+y•mR M)) (t:ℂ) (z:j8 3):Fin 6→ℝ:=
 let V:Matrix (Fin 3) (Fin 3) ℝ:=1+t.im•mR M;let U:Matrix (Fin 3) (Fin 3) ℝ:=t.re•mR M
 let b:Fin 3→ℝ:=(V.det⁻¹•V.adjugate).mulVec (fun i=>(z i).im)
 let a:Fin 3→ℝ:=(fun i=>(z i).re) - U.mulVec b;let _:=d
 fun k=>if hk:k.1<3 then a ⟨k.1,hk⟩ else b ⟨k.1 - 3,by omega⟩
private def bh (t:ℂ) (r:Fin 6→ℝ):j8 3:=mn 2 fun i:Fin 3=>
  (r ⟨i.1,by omega⟩:ℂ)+∑ j:Fin 3,ep M t i j*(r ⟨j.1+3,by omega⟩:ℂ)
private lemma et (z:∀y:ℝ, |y| ≤1→IsUnit (1+y•mR M))
 {t:ℂ} (ht:‖t‖<1) (r:Fin 6→ℝ):
 aH M z t (bh M t r)=r:=by
 let V:Matrix (Fin 3) (Fin 3) ℝ:=1+t.im•mR M
 have o:IsUnit V.det:=(my V).mp
  (z t.im ((mU t).trans ht.le))
 let a:Fin 3→ℝ:=fun i=>r ⟨i.1,by omega⟩;let b:Fin 3→ℝ:=fun j=>r ⟨j.1+3,by omega⟩
 have l:(fun i=>((bh M t r) i).im)=V.mulVec b:=by
  ext i
  simp only[bh,ep,V,Matrix.mulVec,dotProduct,qn,Matrix.one_apply,n4,nW,kh,pB,ofReal_im,ok,qI,b]
  refine ks rfl fun j _=> ?_
  by_cases h:i=j<;>simp[h,Complex.mul_im]
 have e:(fun i=>((bh M t r) i).re)=a+(t.re•mR M).mulVec b:=by
  ext i
  simp only[bh,ep,Matrix.mulVec,dotProduct,n4,nW,kh,Complex.add_re,rl,Complex.re_sum,nR,a,b];congr 1
  refine ks rfl fun j _=> ?_
  by_cases h:i=j<;>simp[h,Complex.mul_re]
 have hb:(V.det⁻¹•V.adjugate).mulVec (fun i=>((bh M t r) i).im)=b:=by
  have d:V.det≠0:=o.ne_zero
  rw[l,oX,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,kG d,n5,pS]
 ext k;simp only[aH,V,hb,e,add_sub_cancel_right];split_ifs with hk
 · rfl
 · dsimp only[b];congr 1;ext;dsimp;omega
private lemma cJ (hV:∀y:ℝ, |y| ≤1→IsUnit (1+y•mR M))
 {t:ℂ} (ht:‖t‖<1) (z:j8 3):
 bh M t (aH M hV t z)=z:=by
 let V:Matrix (Fin 3) (Fin 3) ℝ:=1+t.im•mR M
 have ak:IsUnit V.det:=(my V).mp
  (hV t.im ((mU t).trans ht.le))
 let b:Fin 3→ℝ:=(V.det⁻¹•V.adjugate).mulVec (fun i=>(z i).im)
 let a:Fin 3→ℝ:=(fun i=>(z i).re) - (t.re•mR M).mulVec b
 have a1:V.mulVec b=fun i=>(z i).im:=by
  have e:V.det≠0:=ak.ne_zero;dsimp only[b]
  rw[oX,Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,kG e,n5,pS]
 have o:∀i:Fin 3,aH M hV t z ⟨i.1,by omega⟩=a i:=fun i=>by
  simp[aH,a,b,V,i.2]
 have l:∀j:Fin 3,aH M hV t z ⟨j.1+3,by omega⟩=b j:=fun j=>by
  have ac:¬(j.1+3<3):=by omega
  simp[aH,b,V,ac]
 ext i;apply pM
 · simp only[bh,o,l,ep,Complex.add_re,rl,Complex.re_sum]
   have d:∑ j:Fin 3,(((if i=j then jA else 0)+t*(M i j:ℂ))*(b j:ℂ)).re=((t.re•mR M).mulVec b) i:=by
    simp only[Matrix.mulVec,dotProduct,n4,nW,kh];refine ks rfl fun j _=> ?_
    by_cases h:i=j<;>simp[h,Complex.mul_re]
   rw[d];simp[a]
 · simp only[bh,o,l,ep,pB,ofReal_im,ok,
    qI]
   have d:∑ j:Fin 3,(((if i=j then jA else 0)+t*(M i j:ℂ))*(b j:ℂ)).im=(V.mulVec b) i:=by
    simp only[V,Matrix.mulVec,dotProduct,qn,Matrix.one_apply,n4,nW,kh];refine ks rfl fun j _=> ?_
    by_cases h:i=j<;>simp[h,Complex.mul_im]
   rw[d,congrFun a1 i]
private def bl (w:j8 5):j8 2:=mn 2 fun i:Fin 2=>w ⟨i.1,by omega⟩
private def aV (w:j8 5):j8 3:=mn 2 fun i:Fin 3=>w ⟨i.1+2,by omega⟩
private def g3 (p:j8 2) (z:j8 3):j8 5:=mn 2 fun k:Fin 5=>
  if hk:k.1<2 then p ⟨k.1,hk⟩ else z ⟨k.1 - 2,by omega⟩
private lemma bS (p:j8 2) (z:j8 3):bl (g3 p z)=p:=by
 ext i;change (if hk:i.1<2 then p ⟨i.1,hk⟩ else _)=p i;rw[kf i.2]
private lemma ci (p:j8 2) (z:j8 3):aV (g3 p z)=z:=by
 ext i;have d:¬i.1+2<2:=by omega
 change (if hk:i.1+2<2 then p ⟨i.1+2,hk⟩ else z ⟨i.1+2 - 2,by omega⟩)=z i;rw[pP d];rfl
private lemma dp (w:j8 5):g3 (bl w) (aV w)=w:=by
 ext k;change (if hk:k.1<2 then w ⟨k.1,by omega⟩ else w ⟨k.1 - 2+2,by omega⟩)=w k;split_ifs with hk
 · rfl
 · exact jF w.ofLp (q9 (by dsimp;omega))
private lemma jb (w:j8 5):‖bl w‖≤‖w‖:=by
 rw[mD,mD];refine rE ?_;simp only[bl,oM,Fin.sum_univ_two,Fin.sum_univ_five,Fin.isValue]
 have h0:(⟨(0:Fin 2).1,by omega⟩:Fin 5)=0:=rfl;have h1:(⟨(1:Fin 2).1,by omega⟩:Fin 5)=1:=rfl
 rw[h0,h1];linarith[mj ‖w.ofLp 2‖,mj ‖w.ofLp 3‖,mj ‖w.ofLp 4‖]
private lemma fX (w:j8 5):‖aV w‖≤‖w‖:=by
 rw[mD,mD];refine rE ?_;simp only[aV,oM,nS,Fin.sum_univ_five,Fin.isValue]
 have h0:(⟨(0:Fin 3).1+2,by omega⟩:Fin 5)=2:=rfl;have h1:(⟨(1:Fin 3).1+2,by omega⟩:Fin 5)=3:=rfl
 have h2:(⟨(2:Fin 3).1+2,by omega⟩:Fin 5)=4:=rfl;rw[h0,h1,h2];linarith[mj ‖w.ofLp 0‖,mj ‖w.ofLp 1‖]
private def dN:j8 5 →L[ℂ] j8 2:=LinearMap.toContinuousLinearMap
  {
   toFun:=bl
   map_add':=fun x y=>by ext i;simp[bl]
   map_smul':=fun c x=>by ext i;simp[bl]}
private def ex:j8 5 →L[ℂ] j8 3:=LinearMap.toContinuousLinearMap
  {
   toFun:=aV
   map_add':=fun x y=>by ext i;simp[aV]
   map_smul':=fun c x=>by ext i;simp[aV]}
private lemma ej:ContDiff ℂ ω (fun q:j8 2 × j8 3=>g3 q.1 q.2):=by
 let L:j8 2 × j8 3 →L[ℂ] j8 5:=LinearMap.toContinuousLinearMap
   {
    toFun:=fun q=>g3 q.1 q.2
    map_add':=fun a b=>by
     ext k;simp only[g3,WithLp.ofLp_add,oM,nR];split_ifs<;>rfl
    map_smul':=fun c a=>by
     ext k;simp only[g3,WithLp.ofLp_smul,oM,Pi.smul_apply];split_ifs<;>rfl}
 exact L.contDiff
private abbrev dq:Type:={w:j8 5//‖bl w‖<1}
private def bN (n:cv) (w:dq):dq:=⟨g3 (bl w.1) (aV w.1+ao M (w.1 1) n),by simpa[bS] using w.2⟩
private lemma cK (n:cv):
 ContDiff ℂ ω (fun w:j8 5=>g3 (bl w) (aV w+ao M (w 1) n)):=by
 have d:ContDiff ℂ ω (fun w:j8 5=>ao M (w 1) n):=by
  refine (EuclideanSpace.equiv (Fin 3) ℂ).symm.contDiff.comp (contDiff_pi.mpr fun i=> ?_)
  have e:ContDiff ℂ ω (fun w:j8 5=>w 1):=(mz (1:Fin 5):j8 5 →L[ℂ] ℂ).contDiff;simp only[ep]
  refine contDiff_const.add (ContDiff.sum fun j _=> ?_)
  exact (contDiff_const.add (e.mul o6)).mul o6
 exact ej.comp (dN.contDiff.prodMk (ex.contDiff.add d))
private lemma fk (n m:cv) (w:dq):
 bN M n (bN M m w)=bN M (m+n) w:=by
 apply jP;have h1:(g3 (bl w.1) (aV w.1+ao M (w.1 1) m)) 1=w.1 1:=rfl;simp only[bN,bS,ci,h1,dm,oa]
private def f9:Setoid dq where
 r w₁ w₂:=∃n:cv,w₂=bN M n w₁
 iseqv:=
  {
   refl:=fun w=>⟨0,jP (by simp[bN,bY,dp])⟩
   symm:=fun{w₁ w₂} ⟨n,hn⟩=>⟨-n,by rw[hn,fk];apply jP;simp[bN,bY,dp]⟩
   trans:=fun⟨n,hn⟩ ⟨m,hm⟩=>⟨n+m,by rw[hm,hn,fk]⟩}
private abbrev aW:Type:=Quotient (f9 M)
private def aS:dq→ aW M:=nx (f9 M)
private lemma dt:IsOpenMap (aS M):=by
 intro U i;change IsOpen (aS M ⁻¹' (aS M '' U))
 have d:aS M ⁻¹' (aS M '' U)=⋃ n:cv,bN M n ⁻¹' U:=by
  ext w;simp only[mQ,jT]
  constructor
  · rintro⟨v,hv,h⟩
    obtain⟨n,rfl⟩:=mx h;refine⟨-n, ?_⟩
    have e:bN M (-n) (bN M n v)=v:=by
     rw[fk];apply jP;simp[bN,bY,dp]
    change bN M (-n) (bN M n v)∈U;rwa [e]
  · rintro⟨n,hn⟩
    refine⟨bN M n w,hn,nH ⟨-n, ?_⟩⟩
    rw[fk];apply jP;simp[bN,bY,dp]
 rw[d];refine isOpen_iUnion fun n=>i.preimage ?_;exact ((cK M n).continuous.comp k7).subtype_mk _
private def bW (d:dq):ℝ:=min ((1 - ‖bl d.1‖)/2) (1/16)
private lemma gK (d:dq):0<bW d:=ot (by linarith[d.2]) (by norm_num)
private lemma aG (d:dq) {w:j8 5}
 (hw:w∈ka d.1 (bW d)):‖bl w‖<1:=by
 have hd:‖w - d.1‖<(1 - ‖bl d.1‖)/2:=by
  rw[←kc];exact (ki.mp hw).trans_le (kb _ _)
 have hp:‖bl w - bl d.1‖≤‖w - d.1‖:=by
  have :bl w - bl d.1=bl (w - d.1):=(dN.map_sub w d.1).symm;rw[this];exact jb (w - d.1)
 have e:‖bl w‖≤‖bl d.1‖+‖bl w - bl d.1‖:=norm_le_insert' (bl w) (bl d.1);linarith[d.2]
private lemma c4 (w:dq):‖w.1 1‖<1:=(show ‖(bl w.1) 1‖≤‖bl w.1‖ from b5 1 (bl w.1)).trans_lt w.2
private lemma ey (hM:∀i j, |M i j| <1/32) (h:dq)
 {d e:j8 5} (l:d∈ka h.1 (bW h))
 (o:e∈ka h.1 (bW h))
 (a1:aS M ⟨d,aG h l⟩=aS M ⟨e,aG h o⟩):
 d=e:=by
 obtain⟨n,hn⟩:=mx a1;have z:=jF Subtype.val hn;dsimp only[bN] at z
 have ak:bl e=bl d:=by
  have:=jF bl z;simpa[bS] using this
 have t:aV e=aV d+ao M (d 1) n:=by
  have:=jF aV z;simpa[ci] using this
 by_cases ab:n=0
 · rw[ab,bY,nt] at t
   rw[←dp d,←dp e,ak,t]
 · have ac:‖d 1‖<1:=c4 ⟨d,aG h l⟩
   have bc:=cg M hM ac ab
   have a2:‖ao M (d 1) n‖<1/8:=by
    have h1:‖ao M (d 1) n‖=‖aV (e - d)‖:=by
     have :aV (e - d)=aV e - aV d:=ex.map_sub e d;rw[this,t,lO]
    rw[h1]
    calc ‖aV (e - d)‖≤‖e - d‖:=fX _
         _ ≤dist e h.1+dist h.1 d:=by simpa[dist_eq_norm] using ni e h.1 d
         _ <1/16+1/16:=add_lt_add
          ((ki.mp o).trans_le (ke _ _))
          ((mem_ball'.mp l).trans_le (ke _ _))
         _ =1/8:=by norm_num
   linarith
private def bi (hM:∀i j, |M i j| <1/32) (d:dq):
 oP (aW M) (j8 5):=
 let B:Set (j8 5):=ka d.1 (bW d);let Bd:Set dq:={w:dq | w.1∈B}
 let g:j8 5→ aW M:=fun w=>
  open Classical in if hw:w∈B then aS M ⟨w,aG d hw⟩ else aS M d
 let S:Set (aW M):=aS M '' Bd
 let inv:aW M→j8 5:=fun x=>
  open Classical in if hx:x∈S then hx.choose.1 else d.1
 have e:IsOpen Bd:=j6.preimage k7
 {
  toFun:=inv
  invFun:=g
  source:=S
  target:=B
  map_source':=fun x hx=>by simp only[inv,kf hx];exact hx.choose_spec.1
  map_target':=fun w hw=>by
   simp only[g,kf hw];exact⟨⟨w,aG d hw⟩,hw,rfl⟩
  left_inv':=fun x hx=>by
   have bc:hx.choose.1∈B:=hx.choose_spec.1;change g (inv x)=x;have hi:inv x=hx.choose.1:=kf hx
   rw[hi];dsimp only[g];rw[kf bc];exact hx.choose_spec.2
  right_inv':=fun w hw=>by
   simp only[g,kf hw];have hx:aS M ⟨w,aG d hw⟩∈S:=⟨⟨w,aG d hw⟩,hw,rfl⟩;simp only[inv,kf hx]
   exact ey M hM d hx.choose_spec.1 hw hx.choose_spec.2
  open_source:=dt M Bd e
  open_target:=j6
  continuousOn_toFun:=by
   refine qC (dt M Bd e) |>.mpr fun V hV=> ?_
   have o:S∩inv ⁻¹' V=aS M '' {w:dq | w.1∈B∩V}:=by
    ext x;constructor
    · rintro⟨hx,a2⟩
      refine⟨hx.choose,⟨hx.choose_spec.1,by
       simpa[inv,dif_pos hx] using a2⟩,
       hx.choose_spec.2⟩
    · rintro⟨w,⟨ab,b1⟩,rfl⟩
      have hx:aS M w∈S:=⟨w,ab,rfl⟩;refine⟨hx, ?_⟩
      have :inv (aS M w)=w.1:=by
       simp only[inv,kf hx];exact ey M hM d hx.choose_spec.1 ab hx.choose_spec.2
      change inv (aS M w)∈V;rwa [this]
   rw[o];exact dt M _ ((j6.inter hV).preimage k7)
  continuousOn_invFun:=by
   refine (qC j6).mpr fun V hV=> ?_
   let U:Set dq:=aS M ⁻¹' V;have hU:IsOpen U:=hV.preimage kP
   obtain⟨W,hW,ac⟩:=isOpen_induced_iff.mp hU
   have o:B∩g ⁻¹' V=B∩W:=by
    ext z;constructor
    · rintro⟨h,t⟩
      simp only[mQ,g,kf h] at t;have l:(⟨z,aG d h⟩:dq)∈U:=t;rw[←ac] at l;exact⟨h,l⟩
    · rintro⟨h,a1⟩
      refine⟨h, ?_⟩
      simp only[mQ,g,kf h];have l:(⟨z,aG d h⟩:dq)∈U:=ac▸a1;exact l
   rw[o];exact j6.inter hW}
private lemma aD (e:∀i j, |M i j| <1/32) (d:dq)
 {w:j8 5} (hw:w∈ka d.1 (bW d)):
 (bi M e d).symm w=aS M ⟨w,aG d hw⟩:=by
 classical
 dsimp[bi];exact kf hw
private abbrev b0 (d:∀i j, |M i j| <1/32):
 ChartedSpace (j8 5) (aW M) where
 atlas:=m0 (bi M d)
 chartAt x:=bi M d x.out
 mem_chart_source x:=⟨x.out,jB (gK x.out),Quotient.out_eq x⟩
 chart_mem_atlas x:=⟨x.out,rfl⟩
private lemma dY (l:∀i j, |M i j| <1/32):
 let _:=b0 M l
 IsManifold (j9 5) ω (aW M):=by
 let _:=b0 M l
 have h:∀t o:dq,ContDiffOn ℂ ω ((bi M l t).symm≫ₕ bi M l o)
   ((bi M l t).symm≫ₕ bi M l o).source:=by
  intro t o w hw;let e:=bi M l t;let d:=bi M l o;have ac:=(e.symm≫ₕ d).open_source
  have a2:w∈ka t.1 (bW t):=hw.1;have ab:d (e.symm w)∈ka o.1 (bW o):=d.map_source hw.2
  have bp:aS M ⟨d (e.symm w),aG o ab⟩=aS M ⟨w,aG t a2⟩:=by
   rw[←aD M l o ab];exact (d.left_inv hw.2).trans (aD M l t a2)
  obtain⟨n,hn⟩:=mx bp.symm
  have bc:d (e.symm w)=g3 (bl w) (aV w+ao M (w 1) n):=jF Subtype.val hn
  have ak:kp
   (fun z=>d (e.symm z) - g3 (bl z) (aV z+ao M (z 1) n)) w:=
   ((d.continuousOn.continuousAt (d.open_source.mem_nhds hw.2)).comp
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw.1))).sub
    (cK M n).continuous.continuousAt
  have h0:d (e.symm w) - g3 (bl w) (aV w+ao M (w 1) n)=0:=jY.mpr bc
  have cp:∀ᶠ z in nhds w,d (e.symm z)=g3 (bl z) (aV z+ao M (z 1) n):=by
   filter_upwards [ac.mem_nhds hw,Metric.tendsto_nhds.mp ak (1/8) (by norm_num)] with z hz hdist
   rw[h0,dist_zero_right] at hdist;have a1:d (e.symm z)∈ka o.1 (bW o):=d.map_source hz.2
   have b2:aS M ⟨d (e.symm z),aG o a1⟩=aS M ⟨z,aG t hz.1⟩:=by
    rw[←aD M l o a1];exact (d.left_inv hz.2).trans (aD M l t hz.1)
   obtain⟨m,hm⟩:=mx b2.symm
   have bq:d (e.symm z)=g3 (bl z) (aV z+ao M (z 1) m):=jF Subtype.val hm
   have ch:m=n:=by
    by_contra hne
    have c0:=cg M l (c4 ⟨z,aG t hz.1⟩)
     (lo.mpr hne)
    have bZ:aV (d (e.symm z) - g3 (bl z) (aV z+ao M (z 1) n))=ao M (z 1) (m - n):=by
     have b1:aV (d (e.symm z) - g3 (bl z) (aV z+ao M (z 1) n))=
      aV (d (e.symm z)) - aV (g3 (bl z) (aV z+ao M (z 1) n)):=
      ex.map_sub _ _
     rw[b1,bq,ci,ci,show m - n=m+ -n from mc m n,dm,cC];abel
    have ct:‖ao M (z 1) (m - n)‖<1/8:=(bZ▸fX _).trans_lt hdist;linarith
   rw[bq,ch]
  exact ((cK M n).contDiffAt.congr_of_eventuallyEq cp).contDiffWithinAt
 have _ :HasGroupoid (aW M) (contDiffGroupoid ω (j9 5)):=⟨by
   rintro _ _ ⟨w₁,rfl⟩ ⟨w₂,rfl⟩
   exact⟨by
    simpa[contDiffPregroupoid] using h w₁ w₂,
    by simpa[contDiffPregroupoid] using h w₂ w₁⟩⟩
 exact⟨⟩
private def bm:aW M→ComplexUnitBall 2:=
 Quotient.lift (fun w:dq=>⟨bl w.1,by simpa[ComplexUnitBall] using w.2⟩) fun a b ⟨n,hn⟩=>by
  subst hn;apply jP;simp[bN,bS]
private def e3 (o:∀y:ℝ, |y| ≤1→IsUnit (1+y•mR M)):
 aW M≃ₜ ComplexUnitBall 2 ×(Fin 6→ AddCircle (1:ℝ)):=by
 let t:dq→ComplexUnitBall 2 ×(Fin 6→ AddCircle (1:ℝ)):=fun w=>(⟨bl w.1,by
   simpa[ComplexUnitBall] using w.2⟩,
   fun k=>oQ (aH M o (w.1 1) (aV w.1) k))
 let fr:ComplexUnitBall 2 ×(Fin 6→ℝ)→dq:=fun⟨p,r⟩=>⟨g3 p.1 (bh M (p.1 1) r),by rw[bS];exact cy p⟩
 have bq:∀(w:dq) (n:cv),aH M o (w.1 1) (aV w.1+ao M (w.1 1) n)=fun k=>aH M o (w.1 1) (aV w.1) k+
    if hk:k.1<3 then (n.1 ⟨k.1,hk⟩:ℝ) else (n.2 ⟨k.1 - 3,by omega⟩:ℝ):=fun w n=>by
  have ht:=c4 w;let r:=aH M o (w.1 1) (aV w.1)
  suffices bh M (w.1 1) (fun k=>r k+if hk:k.1<3 then (n.1 ⟨k.1,hk⟩:ℝ) else (n.2 ⟨k.1 - 3,by
    omega⟩:ℝ))=
   aV w.1+ao M (w.1 1) n by rw[←this,et M o ht]
  conv_rhs=>rw[←cJ M o ht (aV w.1)]
  ext i;have h2:∀j:Fin 3,¬j.1+3<3:=fun _=>by omega
  simp only[bh,ao,WithLp.ofLp_add,nR,oM,i.2,h2,↓reduceDIte,ofReal_add,rg,pO,mg]
  have h3:(∑ x:Fin 3,ep M (w.1 1) i x*((n.2 ⟨x.1+3 - 3,by
    omega⟩:ℤ):ℂ))=∑ x,ep M (w.1 1) i x*(n.2 x:ℂ):=
   ks rfl fun x _=>by congr 3
  rw[h3];dsimp only[r];ring
 have ab:∀d l:dq,(f9 M).r d l↔t d=t l:=fun d l=>by
  refine⟨?_,fun b2=> ?_⟩
  · rintro⟨n,rfl⟩
    refine mW (jP (bS _ _).symm) (funext fun k=> ?_)
    dsimp only[t]
    rw[show (bN M n d).1 1=d.1 1 from rfl,show aV (bN M n d).1=_ from ci _ _,bq,QuotientAddGroup.eq]
    dsimp only;split_ifs with hk
    · exact⟨n.1 ⟨k.1,hk⟩,by simp[zsmul_eq_mul]⟩
    · exact⟨n.2 ⟨k.1 - 3,by omega⟩,by simp[zsmul_eq_mul]⟩
  · have b1:bl d.1=bl l.1:=jF (Subtype.val∘Prod.fst) b2
    have c0:d.1 1=l.1 1:=congrFun (jF kR b1) 1
    choose mf cX using show ∀k:Fin 6,∃m:ℤ,aH M o (d.1 1) (aV l.1) k=
     aH M o (d.1 1) (aV d.1) k+m from fun k=>by
     have hk:=congrFun (jF Prod.snd b2) k;dsimp only[t] at hk;rw[←c0] at hk
     obtain⟨m,hm⟩:=QuotientAddGroup.eq.mp hk
     exact⟨m,by linarith[show (m:ℝ)=_ by simpa[zsmul_eq_mul] using hm]⟩
    let n:cv:=(fun i=>mf ⟨i.1,by omega⟩,fun j=>mf ⟨j.1+3,by omega⟩);refine⟨n,jP ?_⟩;have ht:=c4 d
    have z:aV l.1=aV d.1+ao M (d.1 1) n:=by
     rw[←cJ M o ht (aV l.1),←cJ M o ht (aV d.1+_)]
     congr 1;ext k;rw[cX k,bq];dsimp only[n];split_ifs with hk
     · rfl
     · exact jF (fun x:ℤ=>_ +(x:ℝ)) (jF mf (q9 (by dsimp;omega)).symm)
    dsimp only[bN];rw[b1,←z,dp]
 let f:aW M→_:=Quotient.lift t fun a b h=>(ab a b).mp h
 have dj:lV f:=qL _ (by
  refine Continuous.prodMk ((dN.continuous.comp k7).subtype_mk _)
   (continuous_pi fun k=>kP.comp ?_)
  have hm:lV fun s:ℝ=>(1:Matrix (Fin 3) (Fin 3) ℝ)+s•mR M:=by fun_prop
  have ch:lV fun w:dq=>w.1 1:=(mz (1:Fin 5)).continuous.comp k7
  have ds:lV fun w:dq=>((1+(w.1 1).im•mR M).det)⁻¹•(1+(w.1 1).im•mR M).adjugate:=
   ((hm.matrix_det.continuousOn.inv₀ fun y hy=>((my _).mp (o y (ou.mpr hy))).ne_zero).smul
    hm.matrix_adjugate.continuousOn).comp_continuous (nY.comp ch)
    fun w=>ou.mp ((mU _).trans (c4 w).le)
  have z:lV fun w:dq=>aV w.1:=ex.continuous.comp k7
  have cp:∀j,lV fun w:dq=>((((1+(w.1 1).im•mR M).det)⁻¹•
   (1+(w.1 1).im•mR M).adjugate).mulVec (fun i=>((aV w.1) i).im)) j:=fun j=>by
   simp only[Matrix.mulVec,dotProduct]
   exact qM _ fun i _=>(((oo i).comp ((oo j).comp ds)).mul
    (nY.comp ((mz i).continuous.comp z)))
  simp only[aH];split_ifs with hk
  · simp only[Pi.sub_apply,Matrix.mulVec,dotProduct,n4,nW,kh]
    exact (pY.comp ((mz ⟨k.1,hk⟩).continuous.comp z)).sub
     (qM _ fun j _=>(((pY.comp ch).mul jD).mul (cp j)))
  · exact cp ⟨k.1 - 3,by omega⟩)
 have ac:kT f:=fun x y h=>Quotient.inductionOn₂ x y (fun a b h=>nH ((ab a b).mpr h)) h
 have ak:∀p r,f (aS M (fr (p,r)))=(p,fun k=>oQ (r k)):=fun p r=>mW (jP (bS _ _)) (funext fun k=>by
   change oQ (aH M o (p.1 1) (aV (fr (p,r)).1) k)=_;rw[ci,et M o ((b5 1 p.1).trans_lt (cy p))])
 have a2:kC f:=fun⟨p,c⟩=>by
  choose rf c2 using fun k=>QuotientAddGroup.mk_surjective (c k)
  exact⟨aS M (fr (p,rf)),(ak p rf).trans (by simp[c2])⟩
 have bZ:lV fr:=(ej.continuous.comp ((k7.comp kO).prodMk
  ((EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp (continuous_pi fun i=>
   (lk.comp ((oo _).comp lb)).add
   (qM _ fun j _=>(jD.add (((mz 1).continuous.comp
    (k7.comp kO)).mul jD)).mul
    (lk.comp ((oo _).comp lb))))))).subtype_mk _
 let ef:=Equiv.ofBijective f ⟨ac,a2⟩;refine⟨ef,dj,continuous_def.mpr fun U hU=> ?_⟩
 let qm:ComplexUnitBall 2 ×(Fin 6→ℝ)→ComplexUnitBall 2 ×(Fin 6→ AddCircle (1:ℝ)):=
  Prod.map id fun r k=>oQ (r k)
 have cT:IsOpenMap qm:=IsOpenMap.id.prodMap fun W hW=>isOpen_pi_iff.mpr fun c ⟨r,hr,hrc⟩=>by
  obtain⟨I,u,hu,c1⟩:=isOpen_pi_iff.mp hW r hr
  refine⟨I,fun k=>oQ '' u k,fun k hk=>⟨QuotientAddGroup.isOpenMap_coe _ (hu k hk).1,hrc▸⟨_,(hu k
    hk).2,rfl⟩⟩,fun c' dr=> ?_⟩
  choose g hg using fun k:Fin 6=>show ∃x,(k∈I→x∈u k)∧oQ x=c' k from
   if h:k∈I then let ⟨x,hx,he⟩:=dr k h;⟨x,fun _=>hx,he⟩ else
     let ⟨x,he⟩:=QuotientAddGroup.mk_surjective (c' k);⟨x,fun h'=>(h h').elim,he⟩
  exact⟨g,c1 fun k hk=>(hg k).1 hk,funext fun k=>(hg k).2⟩
 have cM:kC qm:=fun⟨p,c⟩=>by
  choose r hr using fun k=>QuotientAddGroup.mk_surjective (c k);exact⟨(p,r),mW rfl (funext hr)⟩
 have df:ef.symm ⁻¹' U=qm '' ((aS M∘fr) ⁻¹' U):=by
  rw[show (aS M∘fr) ⁻¹' U=qm ⁻¹' (f '' U) from Set.ext fun⟨p,r⟩=>by
   simp only[mQ,Function.comp_apply,qm,Prod.map_apply,id_eq,←ak p r,ac.mem_set_image],
   Set.image_preimage_eq _ cM]
  ext y;exact⟨fun h=>⟨ef.symm y,h,ef.apply_symm_apply y⟩,fun⟨x,hx,e⟩=>by
    rw[←e];change ef.symm (ef x)∈U;rwa [ef.symm_apply_apply]⟩
 change IsOpen (ef.symm ⁻¹' U);rw[df];exact cT _ (hU.preimage (kP.comp bZ))
private lemma jf (d:∀y:ℝ, |y| ≤1→IsUnit (1+y•mR M)):
 IsProperMap (bm M):=
 (show bm M=Prod.fst∘e3 M d from funext fun x=>Quotient.inductionOn x fun _=>jP rfl)▸
  isProperMap_fst_of_compactSpace.comp (e3 M d).isProperMap
private lemma bG (o:∀i j, |M i j| <1/32):
 let _:=b0 M o
 ContMDiff (j9 5) (j9 2) ω (bm M)∧
 ∀x:aW M,kC (mfderiv (j9 5) (j9 2) (bm M) x):=by
 let _ :ChartedSpace (j8 5) (aW M):=b0 M o;have _ :IsManifold (j9 5) ω (aW M):=dY M o
 have l:∀(x:aW M),∀z∈(m7 (j8 5) x).target,(bm M ((m7 (j8 5) x).symm z)).1=dN z:=fun x z hz=>
  jF (fun q=>(bm M q).1) (aD M o x.out hz)
 have t:lV (bm M):=qL _ ((dN.continuous.comp k7).subtype_mk _)
 have h:ContMDiff (j9 5) (j9 2) ω (bm M):=fun x=>
  nU.mpr ⟨t.continuousAt,(dN.contDiff.contDiffAt.congr_of_eventuallyEq
   (jU ((m7 (j8 5) x).open_target.mem_nhds (nJ _ x)) (l x))).contDiffWithinAt⟩
 refine⟨h,fun x v=> ?_⟩
 let d:=m7 (j8 5) x;have e:d x∈d.target:=nJ _ x;have hx:d.symm (d x)=x:=d.left_inv (kJ _ x)
 have hs:MDifferentiableAt (j9 5) (j9 5) d.symm (d x):=
  mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) e
 have hp:MDifferentiableAt (j9 5) (j9 2) (bm M) (d.symm (d x)):=
  hx.symm▸(h x).mdifferentiableAt (by simp)
 have ab:mfderiv (j9 5) (j9 2) (bm M∘d.symm) (d x)=dN:=by
  rw[show mfderiv (j9 5) (j9 2) (bm M∘d.symm) (d x)=_ from kf (hp.comp (d x) hs),qb,Set.range_id,rT]
  exact (dN.hasFDerivAt.congr_of_eventuallyEq (jU (d.open_target.mem_nhds e) (l x))).fderiv
 have ha:=jF (fun L=>L (g3 v 0)) ((oB (d x) hp hs).symm.trans ab)
 exact⟨mfderiv (j9 5) (j9 5) d.symm (d x) (g3 v 0),
  (jF (fun y=>mfderiv (j9 5) (j9 2) (bm M) y _) hx).symm.trans (ha.trans (bS v 0))⟩
private lemma eC (hM:∀i j, |M i j| <1/32) (p:ComplexUnitBall 2):
 let _:=b0 M hM;let _:=aC M hM ((b5 1 p.1).trans_lt (cy p))
 ∃e:d9 M (p.1 1)≃{x:aW M//bm M x=p},ContMDiff (j9 3) (j9 5) ω (fun z=>(e z).1)∧
  ∀x:{x:aW M//bm M x=p},∃U:Set (aW M),IsOpen U∧x.1∈U∧
   ∃r:aW M→d9 M (p.1 1),ContMDiffOn (j9 5) (j9 3) ω r U∧
    ∀y:{x:aW M//bm M x=p},y.1∈U→ r y.1=e.symm y:=by
 have hp:‖p.1‖<1:=cy p;have ht:‖p.1 1‖<1:=(b5 1 p.1).trans_lt hp
 let _ :ChartedSpace (j8 3) (d9 M (p.1 1)):=aC M hM ht
 have _ :IsManifold (j9 3) ω (d9 M (p.1 1)):=dX M hM ht;let _ :ChartedSpace (j8 5) (aW M):=b0 M hM
 have _ :IsManifold (j9 5) ω (aW M):=dY M hM;let ed:j8 3→dq:=fun z=>⟨g3 p.1 z,by simpa[bS] using hp⟩
 let tf:d9 M (p.1 1)→{x:aW M//bm M x=p}:=
  Quotient.lift (fun z=>⟨aS M (ed z),jP (bS p.1 z)⟩) fun ab bp ⟨n,hn⟩=>
   jP<| nH ⟨n,jP<| by simp[ed,bN,bS,ci,show (g3 p.1 ab) 1=p.1 1 from rfl,hn]⟩
 have hi:kT tf:=fun a b h=>Quotient.inductionOn₂ a b (fun ab bp h=>by
  obtain⟨n,hn⟩:=mx (jF Subtype.val h)
  exact nH ⟨n,by simpa[ed,bN,ci,show (g3 p.1 ab) 1=p.1 1 from rfl] using jF (aV∘Subtype.val) hn⟩) h
 have hs:kC tf:=fun⟨x,hx⟩=>Quotient.inductionOn x (fun w (hx:bm M (aS M w)=p)=>
  ⟨b8 M (p.1 1) (aV w.1),jP<| jF (aS M)<| jP<| by
   exact (dp w.1).symm.trans (by rw[show bl w.1=p.1 from jF Subtype.val hx]) |>.symm⟩) hx
 let e:=Equiv.ofBijective tf ⟨hi,hs⟩
 have a1:∀{A:Type} [NormedAddCommGroup A] [NormedSpace ℂ A] (f:A→j8 3) {t:A}
  (hf:kp f t) {g:A→j8 3} (hg:kp g t)
  (o:∀ᶠ z in nhds t,∃n:cv,g z=f z+ao M (p.1 1) n),
  ∃n:cv,∀ᶠ z in nhds t,g z=f z+ao M (p.1 1) n:=by
  intro A _ _ f t hf g hg o;obtain⟨n,hn⟩:=o.self_of_nhds;refine⟨n, ?_⟩
  filter_upwards [o,Metric.tendsto_nhds.mp (hg.sub hf) (1/8) (by norm_num)] with z ⟨m,hm⟩ hd
  obtain rfl:m=n:=ln.mp fun bZ=>by
   have:=cg M hM ht (lo.mpr bZ)
   have h2:‖ao M (p.1 1) (m - n)‖<1/8:=by
    simpa[dist_eq_norm,hm,hn,sub_eq_add_neg,dm,cC] using hd
   linarith
  exact hm
 have bc:lV (fun z=>(e z).1):=k7.comp (qL _
  ((kP.comp ((ej.continuous.comp (jD.prodMk kK)).subtype_mk _)).subtype_mk _))
 refine⟨e,fun q=>nU.mpr ⟨bc.continuousAt, ?_⟩,fun x=> ?_⟩
 · let l:=m7 (j8 3) q;let d:=m7 (j8 5) (e q).1
   have bq:∀ᶠ z in nhds (l q),(e (l.symm z)).1∈d.source:=
    (bc.continuousAt.comp (l.continuousOn_symm.continuousAt (l.open_target.mem_nhds (nJ _
      q)))).preimage_mem_nhds
     (d.open_source.mem_nhds (by
       change (e (l.symm (l q))).1∈_;rw[l.left_inv (kJ _ q)];exact kJ _ (e q).1))
   have cp:kp (fun z=>d (e (l.symm z)).1) (l q):=
    (d.continuousOn.continuousAt (d.open_source.mem_nhds (by
      rw[l.left_inv (kJ _ q)];exact kJ _ (e q).1))).comp
     (bc.continuousAt.comp (l.continuousOn_symm.continuousAt (l.open_target.mem_nhds (nJ _ q))))
   have o:∀ᶠ z in nhds (l q),∃m,d (e (l.symm z)).1=g3 p.1 (z+ao M (p.1 1) m):=bq.mono fun z hz=>by
     have h1:aS M ⟨d (e (l.symm z)).1,aG (e q).1.out (d.map_source hz)⟩=aS M (ed z):=by
      rw[←aD M hM (e q).1.out (d.map_source hz)];exact d.left_inv hz
     obtain⟨m,hm⟩:=mx h1.symm
     exact⟨m,by simpa[ed,bN,bS,ci,show (g3 p.1 z) 1=p.1 1 from rfl] using jF Subtype.val hm⟩
   obtain⟨n,hn⟩:=a1 id nV (ex.continuous.continuousAt.comp cp)
    (o.mono fun z ⟨m,hm⟩=>⟨m,by change aV (d (e (l.symm z)).1)=_;rw[hm,ci];rfl⟩)
   refine ((ej.comp ((o6 (c:=p.1)).prodMk (contDiff_id.add (o6 (c:=ao M (p.1 1)
     n))))).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [o,hn] with z ⟨m,hm⟩ h3;change aV (d (e (l.symm z)).1)=z+_ at h3;rw[hm,ci] at h3;
     exact hm.trans (jF (g3 p.1) h3)
 · let d:=m7 (j8 5) x.1
   have ch:ContMDiff (j9 3) (j9 3) ω (b8 M (p.1 1)):=fun z=>by
    let l:=m7 (j8 3) (b8 M (p.1 1) z);have hz:=l.open_source.mem_nhds (kJ _ _)
    obtain⟨n,hn⟩:=a1 id nV ((l.continuousOn.continuousAt hz).comp kP.continuousAt)
     (kA (kP.continuousAt.preimage_mem_nhds hz) fun w hw=>mx (l.left_inv hw).symm)
    exact nU.mpr ⟨kP.continuousAt,((qa.add contDiffAt_const).congr_of_eventuallyEq
      hn).contDiffWithinAt⟩
   refine⟨d.source,d.open_source,kJ _ x.1,fun y=>b8 M (p.1 1) (ex (d y)),
    fun y hy=>(ch.contMDiffAt.comp y (ex.contDiff.contMDiff.contMDiffAt.comp y
     (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x.1)
       hy))).contMDiffWithinAt,fun y hy=>e.injective ?_⟩
   rw[e.apply_symm_apply];apply jP;have ak:=d.map_source hy
   have b2:bl (d y.1)=p.1:=jF Subtype.val (show bm M (aS M ⟨d y.1,aG x.1.out ak⟩)=p by
    rw[←aD M hM x.1.out ak];exact (jF (bm M) (d.left_inv hy)).trans y.2)
   change aS M (ed (aV (d y.1)))=y.1
   rw[show ed (aV (d y.1))=⟨d y.1,aG x.1.out ak⟩ from jP (by
    simp[ed,←b2,dp]),
    ←aD M hM x.1.out ak];exact d.left_inv hy
end Family
end P2
section P3A
open MeasureTheory Topology TopologicalSpace
private abbrev C3:Type:=Fin 3→ℂ
private def an (d:ℕ):Set (Fin d→ℝ):=Set.pi Set.univ fun _=>kv (0:ℝ) 1
private lemma cO (c:ℂ) {R:ℝ} (hR:0≤R):
 volume {z:ℂ | |z.re - c.re| ≤R∧ |z.im - c.im| ≤R}=jH ((2*R)^2):=by
 let S:Set (ℝ × ℝ):=kv (c.re - R) (c.re+R)×ˢ kv (c.im - R) (c.im+R)
 have h:Complex.equivRealProd ⁻¹' S={z:ℂ | |z.re - c.re| ≤R∧ |z.im - c.im| ≤R}:=by
  ext z
  simp only[S,mQ,mem_prod,Set.mem_Icc,Complex.equivRealProd_apply,Set.mem_ofPred,ou]
  constructor<;>rintro⟨⟨h1,h2⟩,⟨h3,h4⟩⟩<;>exact⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have i:=Complex.volume_preserving_equiv_real_prod.measure_preimage
  (s:=S) (rN.prod rN).nullMeasurableSet
 change volume (Complex.equivRealProd ⁻¹' S)=volume S at i
 rw[←h,i,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
 have j:0≤2*R:=by linarith
 have e:c.re+R - (c.re - R)=2*R:=by ring
 have d:c.im+R - (c.im - R)=2*R:=by ring
 rw[e,d,←lr j,sq]
private lemma eW (c:C3) {R:ℝ} (e:0≤R):
 volume (k9 c R)≤jH ((2*R)^6):=by
 let B:Set C3:=Set.pi Set.univ fun i=>
  {z:ℂ | |z.re - (c i).re| ≤R∧ |z.im - (c i).im| ≤R}
 have d:k9 c R⊆B:=fun z hz i _=>by
  have hi:‖z i - c i‖≤R:=by
   rw[ol,pz e] at hz;simpa[dist_eq_norm] using hz i
  exact⟨(qW (z i - c i)).trans hi,(mU (z i - c i)).trans hi⟩
 calc volume (k9 c R)≤volume B:=rP d
      _ =∏ i:Fin 3,volume {z:ℂ | |z.re - (c i).re| ≤R∧ |z.im - (c i).im| ≤R}:=
       MeasureTheory.volume_pi_pi _
      _ =∏ _i:Fin 3,jH ((2*R)^2):=prod_congr rfl fun i _=>cO (c i) e
      _ =jH ((2*R)^6):=by
       have h2:0≤(2*R)^2:=mj _;rw[pj,←lr h2,←lr (q6 h2 h2)];congr 1;ring
private lemma bX {g:(Fin 5→ℝ)→C3} {K:NNReal}
 (hg:LipschitzOnWith K g (an 5)):volume (g '' an 5)=0:=by
 refine le_antisymm (le_of_forall_pos_le_add fun ε hε=> ?_) bot_le
 rw[ok];let C:ℝ:=(2*(K:ℝ))^6;have hC:0≤C:=by positivity
 obtain⟨ab,j,o⟩:∃r:ℝ,0<r∧jH r≤ε:=by
  by_cases t:ε=⊤
  · exact⟨1,rF,by simp[t]⟩
  · exact⟨ε.toReal,ENNReal.toReal_pos (pos_iff_ne_zero.mp hε) t,(ENNReal.ofReal_toReal t).le⟩
 obtain⟨m,ak⟩:=oS (C/ab);let N:ℕ:=m+1;have d:(0:ℝ)<(N:ℝ):=by exact_mod_cast Nat.succ_pos m
 have c0:C/(N:ℝ)≤ab:=by
  have b2:C/ab<(N:ℝ):=ak.trans (by exact_mod_cast Nat.lt_succ_self m)
  rw[nZ d];nlinarith[(ox j).mp b2]
 let e:(Fin 5→Fin N)→(Fin 5→ℝ):=fun a i=>((a i:ℝ)+1/2)/(N:ℝ)
 have l:∀a,e a∈an 5:=fun a i _=>by
  have c2:(0:ℝ)≤(a i:ℝ):=(a i).1.cast_nonneg;have c1:(a i:ℝ)+1≤(N:ℝ):=by exact_mod_cast (a i).2
  exact⟨div_nonneg (by linarith) d.le,(div_le_one d).mpr (by linarith)⟩
 let R:ℝ:=(K:ℝ)/(N:ℝ);have hR:0≤R:=div_nonneg K.2 d.le
 have bc:g '' an 5⊆⋃ a:Fin 5→Fin N,k9 (g (e a)) R:=by
  rintro _ ⟨x,hx,rfl⟩
  let idx:Fin 5→Fin N:=fun i=>⟨min m ⌊x i*(N:ℝ)⌋.toNat,pH (kb _ _)⟩;refine jT.mpr ⟨idx, ?_⟩
  have ct:dist x (e idx)≤1/(N:ℝ):=by
   refine (pz (div_nonneg l8 d.le)).mpr fun i=> ?_
   have b1:0≤x i:=(hx i trivial).1;have bq:x i≤1:=(hx i trivial).2;have h:0≤x i*(N:ℝ):=q6 b1 d.le
   have bp:x i*(N:ℝ)≤(N:ℝ):=oH d.le bq;let k:ℕ:=min m ⌊x i*(N:ℝ)⌋.toNat
   have bZ:(k:ℝ)≤x i*(N:ℝ):=by
    have cp:(⌊x i*(N:ℝ)⌋.toNat:ℝ)≤x i*(N:ℝ):=by
     have ac:0≤⌊x i*(N:ℝ)⌋:=Int.floor_nonneg.mpr h
     have a1:(⌊x i*(N:ℝ)⌋.toNat:ℝ)=(⌊x i*(N:ℝ)⌋:ℝ):=by
      exact_mod_cast Int.toNat_of_nonneg ac
     rw[a1];exact Int.floor_le _
    exact (by exact_mod_cast ke m ⌊x i*(N:ℝ)⌋.toNat:(k:ℝ)≤_).trans cp
   have ch:x i*(N:ℝ)≤(k:ℝ)+1:=by
    by_cases a2:⌊x i*(N:ℝ)⌋.toNat≤m
    · have z:k=⌊x i*(N:ℝ)⌋.toNat:=min_eq_right a2
      have ac:0≤⌊x i*(N:ℝ)⌋:=Int.floor_nonneg.mpr h
      have a1:(k:ℝ)=(⌊x i*(N:ℝ)⌋:ℝ):=by
       rw[z];exact_mod_cast Int.toNat_of_nonneg ac
      rw[a1];exact (qN _).le
    · have z:k=m:=min_eq_left (qs a2)
      have cT:(k:ℝ)+1=(N:ℝ):=by simp[z,N]
      linarith
   rw[nf,ou]
   change -(1/(N:ℝ))≤x i - ((k:ℝ)+1/2)/(N:ℝ)∧x i - ((k:ℝ)+1/2)/(N:ℝ)≤1/(N:ℝ)
   have h1:x i - ((k:ℝ)+1/2)/(N:ℝ)=(x i*(N:ℝ) - (k:ℝ) - 1/2)/(N:ℝ):=by
    field_simp[d.ne'];ring
   rw[h1,←neg_div,div_le_div_iff_of_pos_right d,div_le_div_iff_of_pos_right d]
   exact⟨by linarith,by linarith⟩
  rw[ol]
  exact (hg.dist_le_mul x hx (e idx) (l idx)).trans
   (by simpa[R,div_eq_mul_inv] using jQ ct K.2)
 calc volume (g '' an 5)
       ≤volume (⋃ a:Fin 5→Fin N,k9 (g (e a)) R):=rP bc
      _ ≤∑ a:Fin 5→Fin N,volume (k9 (g (e a)) R):=measure_iUnion_fintype_le _ _
      _ ≤∑ _a:Fin 5→Fin N,jH ((2*R)^6):=nQ fun a _=>eW (g (e a)) hR
      _ =jH (C/(N:ℝ)):=by
       simp only[sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
       rw[←ENNReal.ofReal_natCast,←lr (Nat.cast_nonneg _)];congr 1;simp only[Nat.cast_pow,R,C]
       field_simp[d.ne']
      _ ≤jH ab:=n7 c0
      _ ≤ε:=o
private def fA (S:Set C3):Prop:=∃f:ℕ→(Fin 4→ℝ)→C3,∃K:ℕ→NNReal,
  (∀n,LipschitzOnWith (K n) (f n) (an 4))∧
  S⊆⋃ n:ℕ,f n '' an 4
private lemma dO {S:Set C3} (t:fA S):volume S=0:=by
 rcases t with ⟨f,K,e,d⟩;have o:fA S:=⟨f,K,e,d⟩;refine mA d (measure_iUnion_null fun n=> ?_)
 let g:(Fin 5→ℝ)→C3:=fun u=>f n (fun i=>u i.castSucc)
 have h:LipschitzOnWith (K n) g (an 5):=fun x hx y hy=>by
  refine (e n (x:=fun i=>x i.castSucc) (fun i _=>hx i.castSucc trivial) (y:=fun i=>y i.castSucc) (
    fun i _=>hy i.castSucc trivial)).trans ?_
  refine jQ ?_ bot_le
  rw[edist_pi_def,edist_pi_def]
  exact Finset.sup_le fun i _=>Finset.le_sup (f:=fun j=>edist (x j) (y j))
   (kD i.castSucc)
 have l:f n '' an 4⊆g '' an 5:=by
  rintro _ ⟨x,hx,rfl⟩;refine⟨Fin.snoc x 0,fun j _=> ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i=> ?_) j
    · change 0≤(@Fin.snoc 4 (fun _=>ℝ) x 0) (Fin.last 4)∧
       (@Fin.snoc 4 (fun _=>ℝ) x 0) (Fin.last 4)≤1
      rw[Fin.snoc_last];exact⟨mE,l8⟩
    · change 0≤(@Fin.snoc 4 (fun _=>ℝ) x 0) i.castSucc∧
       (@Fin.snoc 4 (fun _=>ℝ) x 0) i.castSucc≤1
      rw[rG];exact hx i trivial
  · dsimp only[g];congr 1;funext i;exact rG (α:=fun _ :Fin 5=>ℝ) 0 x i
 exact mA l (bX h)
private lemma dZ {S:Set C3} (hS:fA S):
 IsPathConnected Sᶜ:=by
 rcases hS with ⟨f,K,b1,ct⟩;have a2:fA S:=⟨f,K,b1,ct⟩
 have e:∀p:C3,volume {w:C3 | ∃t∈pb (0:ℝ) 1,p+(t:ℂ)•(w - p)∈S}=0:=fun p=>by
  let g:ℕ × ℕ→(Fin 5→ℝ)→C3:=fun⟨n,k⟩ u=>let a:ℝ:=1/((k:ℝ)+1)
   let t:ℝ:=a+(1 - a)*u 4
   p+((t⁻¹:ℝ):ℂ)•(f n (fun i=>u i.castSucc) - p)
  have d2:{w:C3 | ∃t∈pb (0:ℝ) 1,p+(t:ℂ)•(w - p)∈S}⊆⋃ nk:ℕ × ℕ,g nk '' an 5:=by
   rintro w ⟨t,⟨ht0,ht1⟩,hmem⟩;obtain⟨n,x,hx,ew⟩:=jT.mp (ct hmem);obtain⟨k,hk⟩:=oS (1/t)
   have ha:1/((k:ℝ)+1)≤t:=by
    have eu:1/t<(k:ℝ)+1:=hk.trans (lt_add_one _);rw[nZ (by positivity)]
    linarith[(ox ht0).mp eu]
   let a:ℝ:=1/((k:ℝ)+1)
   have e1:a<1:=by
    by_cases ev:k=0
    · subst ev;simp at hk;linarith
    · exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<k+1 by omega))
   let s:ℝ:=(t - a)/(1 - a)
   have es:s∈kv (0:ℝ) 1:=
    ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
   refine jT.mpr ⟨(n,k),Fin.snoc x s,fun j _=> ?_, ?_⟩
   · exact Fin.lastCases (by simpa only[Fin.snoc_last] using es)
      (fun i=>by simpa only[rG] using hx i trivial) j
   · have dv:a+(1 - a)*s=t:=by dsimp[s];field_simp[show 1 - a≠0 by linarith];ring
     have df:(fun i:Fin 4=>(@Fin.snoc 4 (fun _=>ℝ) x s) i.castSucc)=x:=by
      ext i;simp
     have h4:(@Fin.snoc 4 (fun _=>ℝ) x s) (Fin.last 4)=s:=Fin.snoc_last (α:=fun _ :Fin 5=>ℝ) s x
     dsimp only[g]
     change p+(((a+(1 - a)*(@Fin.snoc 4 (fun _=>ℝ) x s) (Fin.last 4))⁻¹:ℝ):ℂ)•
      (f n (fun i=>(@Fin.snoc 4 (fun _=>ℝ) x s) i.castSucc) - p)=w
     rw[h4,dv,df,ew,lO,ofReal_inv,inv_smul_smul₀ (nq.mpr ht0.ne'),lE]
  refine mA d2 (measure_iUnion_null fun⟨n,k⟩=> ?_)
  let a:ℝ:=1/((k:ℝ)+1);have h:0<a:=by positivity
  have ea:a≤1:=(div_le_one (by positivity)).mpr (by linarith[k.cast_nonneg (α:=ℝ)])
  let M0:ℝ:=‖f n 0 - p‖+(K n:ℝ);let L:ℝ:=((k:ℝ)+1)*(K n:ℝ)+((k:ℝ)+1)^2*M0
  have cX:0≤ L:=by positivity
  have cp:(0:Fin 4→ℝ)∈an 4:=fun _ _=>⟨mE,l8⟩
  have c1:LipschitzOnWith ⟨L,cX⟩ (g (n,k)) (an 5):=LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
    let x':Fin 4→ℝ:=fun i=>x i.castSucc;let y':Fin 4→ℝ:=fun i=>y i.castSucc
    have ef:x'∈an 4:=fun i _=>hx i.castSucc trivial;have bZ:y'∈an 4:=fun i _=>hy i.castSucc trivial
    let tx:ℝ:=a+(1 - a)*x 4;let ty:ℝ:=a+(1 - a)*y 4
    have ds:a≤tx:=nN (q6 (by linarith) (hx 4 trivial).1)
    have dr:a≤ty:=nN (q6 (by linarith) (hy 4 trivial).1)
    have o:0<tx:=h.trans_le ds;have ab:0<ty:=h.trans_le dr
    have ac:tx⁻¹≤(k:ℝ)+1:=by simpa[a] using inv_anti₀ h ds
    have bp:ty⁻¹≤(k:ℝ)+1:=by simpa[a] using inv_anti₀ h dr
    have cM:dist x' y'≤dist x y:=(pz dist_nonneg).mpr fun i=>n0 x y i.castSucc
    have ez: |x 4 - y 4| ≤dist x y:=by simpa[Real.dist_eq] using n0 x y 4
    have a1: |tx⁻¹ - ty⁻¹| ≤((k:ℝ)+1)^2*dist x y:=by
     have h1:tx⁻¹ - ty⁻¹=(ty - tx)*(tx⁻¹*ty⁻¹):=by
      field_simp[o.ne',ab.ne']
     rw[h1,pv,kX (rn (inv_pos.mpr o) (inv_pos.mpr ab))]
     have er: |ty - tx| ≤dist x y:=by
      have :ty - tx=(1 - a)*(y 4 - x 4):=by dsimp[tx,ty];ring
      rw[this,pv,oT (by linarith),abs_sub_comm]
      exact (oH (q8 _) (by linarith)).trans ez
     calc |ty - tx| *(tx⁻¹*ty⁻¹)
           ≤dist x y*(((k:ℝ)+1)*((k:ℝ)+1)):=mo er (mo ac bp (by positivity) (by positivity))
             (by positivity) dist_nonneg
          _ =((k:ℝ)+1)^2*dist x y:=by ring
    have bc:‖f n y' - p‖≤M0:=by
     have e0:dist y' 0≤1:=(pz l8).mpr fun i=>by
      simpa[Real.dist_eq,abs_of_nonneg (bZ i trivial).1] using (bZ i trivial).2
     calc ‖f n y' - p‖≤‖f n 0 - p‖+dist (f n y') (f n 0):=by
           rw[kc,add_comm];exact rC (f n y') (f n 0) p
          _ ≤‖f n 0 - p‖+(K n:ℝ)*1:=add_le_add_right
           (((b1 n).dist_le_mul y' bZ 0 cp).trans
            (jQ e0 (K n).2)) _
          _ =M0:=by simp[M0]
    have ch:g (n,k) x - g (n,k) y=((tx⁻¹:ℝ):ℂ)•(f n x' - f n y')+
     (((tx⁻¹ - ty⁻¹:ℝ)):ℂ)•(f n y' - p):=by
     dsimp only[g,tx,ty,x',y',a]
     funext i;simp only[Pi.sub_apply,nR,Pi.smul_apply,kh,ofReal_sub];ring
    rw[kc,ch]
    calc ‖((tx⁻¹:ℝ):ℂ)•(f n x' - f n y')+(((tx⁻¹ - ty⁻¹:ℝ)):ℂ)•(f n y' - p)‖
          ≤ |tx⁻¹| *dist (f n x') (f n y')+ |tx⁻¹ - ty⁻¹| *‖f n y' - p‖:=by
           refine (mq _ _).trans (oh ?_ ?_)
           · rw[nm,mu,m4,kc]
           · rw[nm,mu,m4]
         _ ≤((k:ℝ)+1)*((K n:ℝ)*dist x y)+(((k:ℝ)+1)^2*dist x y)*M0:=by
          refine oh ?_ (mo a1 bc (k3 _) (by positivity))
          rw[kX (inv_pos.mpr o)]
          exact mo ac (((b1 n).dist_le_mul x' ef y' bZ).trans
           (jQ cM (K n).2)) dist_nonneg (by positivity)
         _ =L*dist x y:=by dsimp[L];ring
  exact bX c1
 have l:volume (Set.univ:Set C3)≠0:=by
  intro h0
  let U0:Set C3:=Set.pi Set.univ fun _=>
   {z:ℂ | |z.re - 0| ≤1∧ |z.im - 0| ≤1}
  have e2:volume U0=jH (2^6):=by
   rw[MeasureTheory.volume_pi_pi];simp only[ov] at*
   have h1:=cO (0:ℂ) l8;simp only[Complex.zero_re,Complex.zero_im,ov,lY] at h1
   rw[pj,h1,←lr (by
    positivity),
    ←lr (by positivity)]
   congr 1;ring
  have d1:volume U0≤0:=h0▸rP (subset_univ U0);rw[e2] at d1
  exact (ENNReal.ofReal_pos.mpr (by norm_num:(0:ℝ)<2^6)).ne' (le_bot_iff.mp d1)
 have b2:∃d:C3,d∈Sᶜ:=by
  by_contra hall;have :Set.univ⊆S:=fun x _=>ln.mp fun hx=>hall ⟨x,hx⟩;exact l (mA this (dO a2))
 obtain⟨d,bq⟩:=b2;refine⟨d,bq,fun q hq=> ?_⟩
 let dP:={w:C3 | ∃t∈pb (0:ℝ) 1,d+(t:ℂ)•(w - d)∈S}∪
  {w:C3 | ∃t∈pb (0:ℝ) 1,q+(t:ℂ)•(w - q)∈S}
 have cT:volume dP=0:=measure_union_null (e d) (e q)
 have c2:∃w:C3,w∉dP:=by
  by_contra hall
  exact l (mA (fun w _=>ln.mp fun hw=>hall ⟨w,hw⟩)
   cT)
 obtain⟨w,hw⟩:=c2
 have dj:∀t∈kv (0:ℝ) 1,d+(t:ℂ)•(w - d)∈Sᶜ:=fun t ⟨ht0,ht1⟩ a2=>by
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · exact bq (by simpa using a2)
  · exact hw (Or.inl ⟨t,⟨htp,ht1⟩,a2⟩)
 have eh:∀t∈kv (0:ℝ) 1,q+(t:ℂ)•(w - q)∈Sᶜ:=fun t ⟨ht0,ht1⟩ a2=>by
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · exact hq (by simpa using a2)
  · exact hw (Or.inr ⟨t,⟨htp,ht1⟩,a2⟩)
 have eM:w∈Sᶜ:=by simpa using dj 1 ⟨l8,mE⟩
 let ed:Path d w:=
  {
   toFun:=fun t=>d+((t:ℝ):ℂ)•(w - d)
   continuous_toFun:=by fun_prop
   source':=by simp
   target':=by simp}
 let eb:Path w q:=
  {
   toFun:=fun t=>q+((1 - (t:ℝ):ℝ):ℂ)•(w - q)
   continuous_toFun:=by fun_prop
   source':=by simp
   target':=by simp}
 exact JoinedIn.trans ⟨ed,fun t=>dj t.1 t.2⟩
  ⟨eb,fun t=>eh (1 - t.1) ⟨sub_nonneg.mpr t.2.2,sub_le_self _ t.2.1⟩⟩
private def bw (Z:Set C3):Prop:=∃f:ℕ→(Fin 2→ℝ)→C3,∃K:ℕ→NNReal,
  (∀n,LipschitzOnWith (K n) (f n) (an 2))∧
  Z⊆⋃ n:ℕ,f n '' an 2
private lemma fB:bw ∅:=
 ⟨fun _ _=>0,fun _=>0,fun _=>LipschitzWith.const 0 |>.lipschitzOnWith,Set.empty_subset _⟩
private lemma gg (p:C3):bw {p}:=
 ⟨fun _ _=>p,fun _=>0,fun _=>LipschitzWith.const p |>.lipschitzOnWith,
  Set.singleton_subset_iff.mpr (jT.mpr ⟨0,0,fun _ _=>⟨mE,l8⟩,rfl⟩)⟩
private lemma b6 {j:Type*} [Countable j] {Z:j→Set C3}
 (o:∀i,bw (Z i)):bw (⋃ i,Z i):=by
 by_cases l:Nonempty j
 · obtain⟨e,he⟩:=ob j
   choose f K h d using fun n:ℕ=>o (e n)
   refine⟨fun p=>f (Nat.unpair p).1 (Nat.unpair p).2,
    fun p=>K (Nat.unpair p).1 (Nat.unpair p).2,fun p=>h _ _, ?_⟩
   rintro z hz;obtain⟨i,hi⟩:=jT.mp hz;obtain⟨n,rfl⟩:=he i;obtain⟨m,hm⟩:=jT.mp (d n hi)
   exact jT.mpr ⟨Nat.pair n m,by simpa[Nat.unpair_pair] using hm⟩
 · have :(⋃ i,Z i)=∅:=iUnion_eq_empty.mpr fun i=>(l ⟨i⟩).elim
   rw[this];exact fB
private lemma gh {S:Set C3} (e:S.Countable):bw S:=by
 have _ :Countable S:=e.to_subtype;have d:S=⋃ x:S,{x.1}:=by ext z;simp
 rw[d];exact b6 fun x=>gg x.1
private lemma eD {c:ℂ} {r:ℝ} (hr:0<r) {γ:ℂ→C3}
 (hγ:j7 γ (ka c r)):
 bw (γ '' ka c r):=by
 let Rn:ℕ→ℝ:=fun n=>(1 - 1/((n:ℝ)+2))*(r/2)
 have a1:∀n,0<Rn n:=fun n=>rn
  (rO.mpr ((div_lt_one (by positivity)).mpr (by linarith[n.cast_nonneg (α:=ℝ)])))
  (mN hr)
 have a2:∀n,2*Rn n<r:=fun n=>by
  have :0<1/((n:ℝ)+2):=by positivity
  dsimp[Rn];nlinarith
 have b2:∀(R:ℝ),0<R→2*R<r→∀d∈ka c r,2*R<r - dist d c→bw (γ '' ka d R):=by
  intro R hR _ d h df
  have l:k9 d (2*R)⊆ka c r:=fun z hz=>ki.mpr (calc dist z c≤dist z d+dist d c:=ni z d c
    _ ≤2*R+dist d c:=add_le_add_left (ol.mp hz) _
    _ <r:=by linarith)
  have dj:ContDiffOn ℝ 1 γ (ka c r):=fun z hz=>((jR j6).mpr hγ z hz
    |>.restrictScalars.contDiffAt.of_le qt).contDiffWithinAt
  obtain⟨M,hM⟩:=(l6 d (2*R)).exists_bound_of_continuousOn
   ((dj.continuousOn_fderiv_of_isOpen j6 mE).mono l)
  let Mn:NNReal:=⟨max M 0,kW _ _⟩
  have ac:LipschitzOnWith Mn γ (k9 d (2*R)):=
   (convex_closedBall d (2*R)).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz=>(hγ.differentiableAt (se (l hz))).restrictScalars ℝ)
    fun z hz=>by change ‖fderiv ℝ γ z‖≤max M 0;exact (hM z hz).trans (l7 _ _)
  let e:(Fin 2→ℝ)→ℂ:=fun u=>d+(((2*u 0 - 1)*R:ℝ):ℂ)+jA*(((2*u 1 - 1)*R:ℝ):ℂ)
  have t:∀u∈an 2,e u∈k9 d (2*R):=fun u hu=>by
   have h0: |2*u 0 - 1| ≤1:=ou.mpr
    ⟨by linarith[(hu 0 trivial).1],by linarith[(hu 0 trivial).2]⟩
   have h1: |2*u 1 - 1| ≤1:=ou.mpr
    ⟨by linarith[(hu 1 trivial).1],by linarith[(hu 1 trivial).2]⟩
   rw[ol,kc,show e u - d=(((2*u 0 - 1)*R:ℝ):ℂ)+jA*(((2*u 1 - 1)*R:ℝ):ℂ) by
    dsimp[e];ring]
   calc ‖(((2*u 0 - 1)*R:ℝ):ℂ)+jA*(((2*u 1 - 1)*R:ℝ):ℂ)‖
         ≤ |(2*u 0 - 1)*R| + |(2*u 1 - 1)*R| :=
          (mq _ _).trans (by rw[mw,Complex.norm_I,la,mu,mu,m4,m4])
        _ ≤R+R:=by
         simp only[pv,kX hR];exact oh (oH hR.le h0) (oH hR.le h1)
        _ =2*R:=by ring
  let cp:NNReal:=⟨4*R,by positivity⟩
  have ab:LipschitzWith cp e:=LipschitzWith.of_dist_le_mul fun u v=>by
   have bZ:e u - e v=(((2*R)*(u 0 - v 0):ℝ):ℂ)+
    jA*(((2*R)*(u 1 - v 1):ℝ):ℂ):=by dsimp[e];push_cast;ring
   rw[kc,bZ]
   calc ‖(((2*R)*(u 0 - v 0):ℝ):ℂ)+jA*(((2*R)*(u 1 - v 1):ℝ):ℂ)‖
         ≤(2*R)* |u 0 - v 0| +(2*R)* |u 1 - v 1| :=(mq _ _).trans (oh
           (by rw[mu,m4,pv,kX (by positivity)])
           (by
            rw[mw,Complex.norm_I,la,mu,m4,
            pv,kX (by positivity)]))
        _ ≤(2*R)*dist u v+(2*R)*dist u v:=oh
         (jQ (by
          simpa[Real.dist_eq] using n0 u v 0)
          (by positivity))
         (jQ (by
          simpa[Real.dist_eq] using n0 u v 1)
          (by positivity))
        _ =(cp:ℝ)*dist u v:=by change _ =(4*R)*dist u v;ring
  refine⟨fun _=>γ∘e,fun _=>Mn*cp,fun _=>ac.comp ab.lipschitzOnWith t, ?_⟩
  rintro _ ⟨z,hz,rfl⟩;have c0:‖z - d‖≤R:=(kg.mp hz).le
  have cT: |z.re - d.re| ≤R:=(qW (z - d)).trans c0;have cX: |z.im - d.im| ≤R:=(mU (z - d)).trans c0
  let u:Fin 2→ℝ:= ![(z.re - d.re)/(2*R)+1/2,(z.im - d.im)/(2*R)+1/2]
  have hu:u∈an 2:=fun i _=>by
   fin_cases i
   · dsimp[u];rw[ou] at cT
     have bc:0<2*R:=by positivity
     exact⟨by linarith[(pZ bc).mpr (show (-1/2)*(2*R)≤z.re - d.re by
      linarith)],
      by linarith[(nZ bc).mpr (show z.re - d.re≤(1/2)*(2*R) by linarith)]⟩
   · dsimp[u];rw[ou] at cX
     have bc:0<2*R:=by positivity
     exact⟨by linarith[(pZ bc).mpr (show (-1/2)*(2*R)≤z.im - d.im by
      linarith)],
      by linarith[(nZ bc).mpr (show z.im - d.im≤(1/2)*(2*R) by linarith)]⟩
  have c1:e u=z:=by
   have h1:(2*(u 0) - 1)*R=z.re - d.re:=by
    change (2*((z.re - d.re)/(2*R)+1/2) - 1)*R=_;field_simp[hR.ne'];ring
   have h2:(2*(u 1) - 1)*R=z.im - d.im:=by
    change (2*((z.im - d.im)/(2*R)+1/2) - 1)*R=_;field_simp[hR.ne'];ring
   dsimp only[e];rw[h1,h2];apply pM<;>simp
  exact jT.mpr ⟨0,u,hu,by simp[c1]⟩
 let _:=a1;let _:=a2
 let ch:Set (Set ℂ):={B | ∃d∈ka c r,∃R>(0:ℝ),2*R<r - dist d c∧B=ka d R}
 have c2:ka c r=⋃ B∈ch,B:=by
  ext z;simp only[jT,exists_prop];constructor
  · intro hz
    let R:=(r - dist z c)/3;have hR:0<R:=by dsimp[R];linarith[ki.mp hz]
    exact⟨ka z R,⟨z,hz,R,hR,by
     dsimp[R];linarith[ki.mp hz],rfl⟩,
     jB hR⟩
  · rintro⟨_,⟨d,_,R,_,d1,rfl⟩,hz⟩
    exact ki.mpr (calc dist z c≤dist z d+dist d c:=ni z d c
     _ <R+dist d c:=add_lt_add_left (ki.mp hz) _
     _ <r:=by linarith)
 have cM:∀d:ℂ,d∈ka c r→0<(r - dist d c)/3:=fun d h=>by linarith[ki.mp h]
 obtain⟨ct,j,ak,bp⟩:=TopologicalSpace.isOpen_biUnion_countable
  (ka c r) (fun d=>ka d ((r - dist d c)/3))
  (fun _ _=>j6)
 have _:=c2;have _ :Countable ct:=ak.to_subtype
 have o:ka c r=⋃ d:ct,ka d.1 ((r - dist d.1 c)/3):=by
  have h1:(⋃ d∈ka c r,ka d ((r - dist d c)/3))=ka c r:=by
   ext z;simp only[jT,exists_prop];constructor
   · rintro⟨d,h,hz⟩
     exact ki.mpr (calc dist z c≤dist z d+dist d c:=ni z d c
      _ <(r - dist d c)/3+dist d c:=add_lt_add_left (ki.mp hz) _
      _ <r:=by linarith[ki.mp h])
   · intro hz;exact⟨z,hz,jB (cM z hz)⟩
  rw[←h1,←bp];ext z;simp
 rw[o,image_iUnion]
 exact b6 fun⟨d,h⟩=>b2 ((r - dist d c)/3) (cM d (j h))
   (by linarith[ki.mp (j h),@dist_nonneg _ _ d c])
   d (j h) (by linarith[ki.mp (j h)])
private lemma gi {Z:Set C3} (hZ:bw Z) (u v:C3):
 fA {z:C3 | ∃s r:ℝ,z+(s:ℂ)•u+(r:ℂ)•v∈Z}:=by
 obtain⟨f,K,t,o⟩:=hZ
 let g:ℕ × ℕ→(Fin 4→ℝ)→C3:=fun⟨n,m⟩ x=>let M:ℝ:=(m:ℝ)+1
  let s:ℝ:=(2*x 2 - 1)*M;let r:ℝ:=(2*x 3 - 1)*M
  f n ![x 0,x 1] - (s:ℂ)•u - (r:ℂ)•v
 let Kg:ℕ × ℕ→NNReal:=fun⟨n,m⟩=>let M:ℝ:=(m:ℝ)+1
  ⟨(K n:ℝ)+2*M*‖u‖+2*M*‖v‖,by positivity⟩
 have h:∀p:ℕ × ℕ,LipschitzOnWith (Kg p) (g p) (an 4):=fun⟨n,m⟩=>
  LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
   let M:ℝ:=(m:ℝ)+1;have l:0≤2*M:=by positivity
   let x2:Fin 2→ℝ:= ![x 0,x 1];let y2:Fin 2→ℝ:= ![y 0,y 1]
   have ac:x2∈an 2:=fun i _=>by fin_cases i<;> [exact hx 0 trivial;exact hx 1 trivial]
   have ab:y2∈an 2:=fun i _=>by fin_cases i<;> [exact hy 0 trivial;exact hy 1 trivial]
   have b1:dist x2 y2≤dist x y:=(pz dist_nonneg).mpr fun i=>by
    fin_cases i<;> [exact n0 x y 0;exact n0 x y 1]
   have j:g (n,m) x - g (n,m) y=(f n x2 - f n y2) -
    (((2*M)*(x 2 - y 2):ℝ):ℂ)•u -
    (((2*M)*(x 3 - y 3):ℝ):ℂ)•v:=by
    dsimp only[g,M,x2,y2];funext i;simp only[Pi.sub_apply,Pi.smul_apply,kh,ofReal_sub,ofReal_mul];
      ring
   rw[kc,j]
   calc ‖(f n x2 - f n y2) - (((2*M)*(x 2 - y 2):ℝ):ℂ)•u -
         (((2*M)*(x 3 - y 3):ℝ):ℂ)•v‖
         ≤dist (f n x2) (f n y2)+(2*M)* |x 2 - y 2| *‖u‖+(2*M)* |x 3 - y 3| *‖v‖:=by
          have h1:=pa ((f n x2 - f n y2) - (((2*M)*(x 2 - y 2):ℝ):ℂ)•u)
           ((((2*M)*(x 3 - y 3):ℝ):ℂ)•v)
          have h2:=pa (f n x2 - f n y2) ((((2*M)*(x 2 - y 2):ℝ):ℂ)•u);rw[nm,mu,m4,pv,oT l] at h1 h2
          rw[←kc (f n x2) (f n y2)] at h2;linarith
        _ ≤(K n:ℝ)*dist x y+(2*M)*dist x y*‖u‖+(2*M)*dist x y*‖v‖:=by
         refine oh (oh (((t n).dist_le_mul x2 ac y2 ab).trans
          (jQ b1 (K n).2)) ?_) ?_
         · exact l3 (jQ
            (by simpa[Real.dist_eq] using n0 x y 2) l) (k3 u)
         · exact l3 (jQ
            (by simpa[Real.dist_eq] using n0 x y 3) l) (k3 v)
        _ =(Kg (n,m):ℝ)*dist x y:=by
         change _ =((K n:ℝ)+2*M*‖u‖+2*M*‖v‖)*dist x y;ring
 obtain⟨e,he⟩:=ob (ℕ × ℕ);refine⟨fun k=>g (e k),fun k=>Kg (e k),fun k=>h (e k), ?_⟩
 rintro z ⟨s,r,hz⟩;obtain⟨n,w,hw,bq⟩:=jT.mp (o hz);obtain⟨m,hm⟩:=oS (max |s| |r|);let M:ℝ:=(m:ℝ)+1
 have l:0<M:=by positivity
 have a1: |s| ≤M:=((l7 |s| |r|).trans hm.le).trans (by dsimp[M];linarith)
 have bc: |r| ≤M:=((kW |s| |r|).trans hm.le).trans (by dsimp[M];linarith)
 obtain⟨k,hk⟩:=he (n,m);let x:Fin 4→ℝ:= ![w 0,w 1,s/(2*M)+1/2,r/(2*M)+1/2]
 have hx:x∈an 4:=fun i _=>by
  fin_cases i
  · exact hw 0 trivial
  · exact hw 1 trivial
  · dsimp[x];rw[ou] at a1
    have d:0<2*M:=by positivity
    exact⟨by linarith[(pZ d).mpr (show (-1/2)*(2*M)≤s by
     linarith)],
     by linarith[(nZ d).mpr (show s≤(1/2)*(2*M) by linarith)]⟩
  · dsimp[x];rw[ou] at bc
    have d:0<2*M:=by positivity
    exact⟨by linarith[(pZ d).mpr (show (-1/2)*(2*M)≤r by
     linarith)],
     by linarith[(nZ d).mpr (show r≤(1/2)*(2*M) by linarith)]⟩
 refine jT.mpr ⟨k,x,hx, ?_⟩
 dsimp only;rw[hk];dsimp only[g,x,M];have ak: ![w 0,w 1]=w:=by ext i;fin_cases i<;>rfl
 have a2:(2*(s/(2*M)+1/2) - 1)*M=s:=by field_simp[l.ne'];ring
 have bp:(2*(r/(2*M)+1/2) - 1)*M=r:=by field_simp[l.ne'];ring
 change f n ![w 0,w 1] - (((2*(s/(2*M)+1/2) - 1)*M:ℝ):ℂ)•u -
  (((2*(r/(2*M)+1/2) - 1)*M:ℝ):ℂ)•v=z
 rw[ak,bq,a2,bp];abel
private lemma gU {m:ℕ} (o:Fin m→ℂ):
 let P:kn ℂ:=∏ j:Fin m,(kH - jK (o j));let e:ℕ→ℂ:=fun k=>∑ j:Fin m,o j^k
 ∀d:ℕ,1≤d→d≤m→(d:ℂ)*((-1:ℂ)^d*P.coeff (m - d))=∑ i:Fin d,(-1:ℂ)^i.1*((-1:ℂ)^(d - 1 - i.1)*
    P.coeff (m - (d - 1 - i.1)))*e (i.1+1):=by
 intro P e d eb ea
 let Q:Fin m→kn ℂ:=fun j=>∏ l∈Finset.univ.erase j,(kH - jK (o l))
 have d1:∀j:Fin m,(kH - jK (o j))*Q j=P:=fun j=>
  Finset.mul_prod_erase Finset.univ (fun l=>kH - jK (o l))
   (kD j)
 have dr:P.derivative=∑ j:Fin m,Q j:=by
  dsimp only[P];rw[Polynomial.derivative_prod_finset];refine ks rfl fun j _=> ?_;simp[Q]
 have ab:∀(j:Fin m) (t:ℕ),t≤m - 1→(Q j).coeff (m - 1 - t)=∑ i∈kQ (t+1),
   P.coeff (m - (t - i))*o j^i:=by
  intro j t ht
  induction t with
  | zero=>
    have ch:P.Monic:=pl _ _ fun l _=>mv _
    have c0:P.natDegree=m:=by
     dsimp only[P];rw[nD _ _ fun l _=>mv _]
     simp
    have bZ:(Q j).Monic:=pl _ _ fun l _=>mv _
    have ct:(Q j).natDegree=m - 1:=by
     dsimp only[Q];rw[nD _ _ fun l _=>mv _];simp[Finset.card_erase_of_mem (Finset.mem_univ j)]
    have h1:P.coeff m=1:=by rw[←c0];exact ch.leadingCoeff
    have h2:(Q j).coeff (m - 1)=1:=by rw[←ct];exact bZ.leadingCoeff
    simp[h1,h2]
  | succ t ih=>
    have z:=jF (fun q=>Polynomial.coeff q (m - 1 - t)) (d1 j)
    have cT:((kH - jK (o j))*Q j).coeff (m - 1 - t)=
     (Q j).coeff (m - 1 - (t+1)) - o j*(Q j).coeff (m - 1 - t):=by
     have ds:m - 1 - (t+1)+1=m - 1 - t:=by omega
     rw[sub_mul,Polynomial.coeff_sub,C_mul',Polynomial.coeff_smul,kh];congr 1;rw[←ds,coeff_X_mul]
    rw[cT,ih (by omega)] at z
    have b2:(Q j).coeff (m - 1 - (t+1))=P.coeff (m - 1 - t)+o j*∑ i∈kQ (t+1),
      P.coeff (m - (t - i))*o j^i:=by linear_combination z
    rw[b2,sum_range_succ' (fun i=>P.coeff (m - (t+1 - i))*o j^i),
     qo,lY,tsub_zero,show m - (t+1)=m - 1 - t by omega,mK,
     add_comm]
    congr 1;refine ks rfl fun i _=> ?_;have :t+1 - (i+1)=t - i:=by omega
    rw[this,pow_succ'];ring
 have bc:(P.derivative).coeff (m - d)=∑ i∈kQ d,P.coeff (m - (d - 1 - i))*e i:=by
  rw[dr,Polynomial.finsetSum_coeff,show m - d=m - 1 - (d - 1) by omega]
  have h1:∑ j:Fin m,(Q j).coeff (m - 1 - (d - 1))=
   ∑ j:Fin m,∑ i∈kQ d,P.coeff (m - (d - 1 - i))*o j^i:=
   ks rfl fun j _=>by
    simpa[show d - 1+1=d by omega] using ab j (d - 1) (by omega)
  rw[h1,qH];exact ks rfl fun i _=>by simp[e,mul_sum]
 have cM:(P.derivative).coeff (m - d)=((m - d+1:ℕ):ℂ)*P.coeff (m - d+1):=by
  rw[pp];push_cast;ring
 have ac:∑ i∈kQ d,P.coeff (m - (d - 1 - i))*e i=(m:ℂ)*P.coeff (m - d+1)+
  ∑ i:Fin (d - 1),P.coeff (m - (d - 2 - i.1))*e (i.1+1):=by
  rcases d with _ | d'
  · omega
  simp only[r4]
  rw[sum_range_succ',show e 0=(m:ℂ) by
   simp[e],
   tsub_zero,show m - d'=m - (d'+1)+1 by omega,lw (P.coeff _),add_comm]
  congr 1
  calc ∑ k∈kQ d',P.coeff (m - (d' - (k+1)))*e (k+1)
        =∑ k∈kQ d',P.coeff (m - (d'+1 - 2 - k))*e (k+1):=ks rfl fun i _=>by congr 3;omega
       _ =∑ i:Fin d',P.coeff (m - (d'+1 - 2 - i.1))*e (i.1+1):=(oq
         (fun k=>P.coeff (m - (d'+1 - 2 - k))*e (k+1)) d').symm
 have cp:(d:ℂ)*P.coeff (m - d)+∑ i:Fin d,P.coeff (m - (d - 1 - i.1))*e (i.1+1)=0:=by
  by_cases dP:d<m
  · have h:(P.derivative).coeff (m - 1 - d)=
     ∑ i∈kQ (d+1),P.coeff (m - (d - i))*e i:=by
     rw[dr,Polynomial.finsetSum_coeff]
     have h1:∑ j:Fin m,(Q j).coeff (m - 1 - d)=∑ j:Fin m,∑ i∈kQ (d+1),P.coeff (m - (d - i))*o j^i:=
      ks rfl fun j _=>ab j d (by omega)
     rw[h1,qH];exact ks rfl fun i _=>by simp[e,mul_sum]
    rw[pp,show m - 1 - d+1=m - d by
     omega,
     sum_range_succ',show e 0=(m:ℂ) by simp[e],tsub_zero] at h
    have c2:((m - 1 - d:ℕ):ℂ)+1=(m:ℂ) - (d:ℂ):=by
     have :(m - 1 - d)+1+d=m:=by omega
     have hc:(((m - 1 - d)+1+d:ℕ):ℂ)=(m:ℂ):=by exact_mod_cast this
     push_cast at hc;linear_combination hc
    have bp:∑ i∈kQ d,P.coeff (m - (d - (i+1)))*e (i+1)=
     ∑ i:Fin d,P.coeff (m - (d - 1 - i.1))*e (i.1+1):=
     (ks rfl fun i _=>by congr 3;omega).trans
      (oq
       (fun k=>P.coeff (m - (d - 1 - k))*e (k+1)) d).symm
    rw[c2,bp] at h;linear_combination -h
  · have a2:d=m:=by omega
    subst a2
    have bq:∀j:Fin d,∑ k∈kQ (d+1),P.coeff k*o j^k=0:=fun j=>by
     have dj:P.natDegree=d:=by
      dsimp only[P];rw[nD _ _ fun l _=>mv _];simp
     have dv:P.eval (o j)=0:=by
      dsimp only[P];rw[eval_prod];exact prod_eq_zero (kD j) (by simp)
     rwa [Polynomial.eval_eq_sum_range,dj] at dv
    have ak:∑ j:Fin d,∑ k∈kQ (d+1),P.coeff k*o j^k=0:=pQ fun j _=>bq j;rw[qH] at ak
    have b1:∑ k∈kQ (d+1),P.coeff k*e k=0:=by
     simpa[e,mul_sum] using ak
    rw[sum_range_succ',show e 0=(d:ℂ) by simp[e]] at b1
    have c1:∑ k∈kQ d,P.coeff (k+1)*e (k+1)=∑ i:Fin d,P.coeff (d - (d - 1 - i.1))*e (i.1+1):=
     (ks rfl fun i hi=>by
      have:=mem_range.mp hi;congr 2;omega).trans
      (oq
       (fun k=>P.coeff (d - (d - 1 - k))*e (k+1)) d).symm
    rw[c1] at b1;rw[Nat.sub_self];linear_combination b1
 let _:=bc;let _:=cM;let _:=ac;have a1:=jF ((-1:ℂ)^d* ·) cp;simp only[lc,pO,mK] at a1
 have cX:∑ i:Fin d,(-1:ℂ)^d*(P.coeff (m - (d - 1 - i.1))*e (i.1+1))=
  -(∑ i:Fin d,(-1:ℂ)^i.1*((-1:ℂ)^(d - 1 - i.1)*P.coeff (m - (d - 1 - i.1)))*e (i.1+1)):=by
  rw[←pc];refine ks rfl fun i _=> ?_
  have df:(-1:ℂ)^d= -((-1:ℂ)^i.1*(-1:ℂ)^(d - 1 - i.1)):=by
   have :i.1+(d - 1 - i.1)+1=d:=by have:=i.2;omega
   conv_lhs=>rw[←this,pow_succ,pow_add]
   ring
  rw[df];ring
 rw[cX] at a1;linear_combination a1
private def cD (e:ℕ→ℂ):ℕ→ℂ
 | 0=>1
 | d+1=>((d+1:ℂ))⁻¹*
   ∑ i:Fin (d+1),(-1:ℂ)^i.1*cD e (d - i.1)*e (i.1+1)
private lemma gk {m:ℕ} (e:Fin m→ℂ):
 ∀d≤m,cD (fun k=>∑ j:Fin m,e j^k) d=(-1:ℂ)^d*(∏ j:Fin m,(kH - jK (e j))).coeff (m - d):=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih=>
   intro ak
   rcases d with _ | d
   · have o:(∏ j:Fin m,(kH - jK (e j))).Monic:=
      pl _ _ fun _ _=>mv _
     have z:(∏ j:Fin m,(kH - jK (e j))).natDegree=m:=by
      rw[nD _ _ fun _ _=>mv _];simp
     have h1:(∏ j:Fin m,(kH - jK (e j))).coeff m=1:=by
      have ac:(∏ j:Fin m,(kH - jK (e j))).coeff
       (∏ j:Fin m,(kH - jK (e j))).natDegree=1:=o.leadingCoeff
      rwa [z] at ac
     simp[cD,h1]
   · have hn:=gU e (d+1) (by omega) ak
     have t:((d+1:ℂ))≠0:=by exact_mod_cast Nat.succ_ne_zero d
     simp only[cD,r4] at hn ⊢
     have l:(∑ i:Fin (d+1),(-1:ℂ)^i.1*
      cD (fun k=>∑ j:Fin m,e j^k) (d - i.1)*(∑ j:Fin m,e j^(i.1+1)))=
      ((d:ℂ)+1)*((-1:ℂ)^(d+1)*(∏ j:Fin m,(kH - jK (e j))).coeff (m - (d+1))):=by
      have ab:((d:ℂ)+1)*((-1:ℂ)^(d+1)*(∏ j:Fin m,(kH - jK (e j))).coeff (m - (d+1)))=
       ∑ i:Fin (d+1),(-1:ℂ)^i.1*((-1:ℂ)^(d - i.1)*
        (∏ j:Fin m,(kH - jK (e j))).coeff (m - (d - i.1)))*
        (∑ j:Fin m,e j^(i.1+1)):=by push_cast at hn;exact hn
      rw[ab]
      exact ks rfl fun i _=>by
       rw[ih (d - i.1) (by omega) (by omega)]
     rw[l,inv_mul_cancel_left₀ t]
private lemma fC {f:ℂ→ℂ} {r r0:ℝ} (hr:0<r) (ac:r<r0)
 (hf:j7 f (ka 0 r0))
 (b1:∀w∈Metric.sphere (0:ℂ) r,f w≠0):
 ∃(n:ℕ) (ρ:Fin n→ℂ) (u:ℂ→ℂ),(∀j,‖ρ j‖<r)∧j7 u (ka 0 r0)∧(∀w∈k9 (0:ℂ) r,u w≠0)∧
  (∀w∈ka (0:ℂ) r0,f w=(∏ j:Fin n,(w - ρ j))*u w):=by
 have eh:lU f (ka 0 r0):=(jR j6).mpr hf
 have l:k9 (0:ℂ) r⊆ka 0 r0:=Metric.closedBall_subset_ball ac
 have ct:{w∈k9 (0:ℂ) r | f w=0}.Finite:=by
  by_contra hinf
  obtain⟨d,a2,cX⟩:∃d∈k9 (0:ℂ) r,AccPt d (Filter.principal {w∈k9 (0:ℂ) r | f w=0}):=by
   have _ :Infinite {w∈k9 (0:ℂ) r | f w=0}:=(Set.not_finite.mp hinf).to_subtype
   let u:=Infinite.natEmbedding {w∈k9 (0:ℂ) r | f w=0};have c1:kT u:=u.injective
   obtain⟨d,df,φ,hφ,ef⟩:=(l6 (0:ℂ) r).tendsto_subseq
    fun n=>(u n).2.1
   refine⟨d,df,accPt_iff_frequently.mpr ?_⟩
   rw[frequently_iff];intro V hV;obtain⟨N,hN⟩:=eventually_atTop.mp (ef.eventually hV)
   by_cases h1:(u (φ N)).1=d
   · have ew:(u (φ (N+1))).1≠d:=fun he=>
      Nat.succ_ne_self N (hφ.injective (c1 (jP (he.trans h1.symm))))
     exact⟨(u (φ (N+1))).1,hN (N+1) (Nat.le_succ N),ew,(u (φ (N+1))).2⟩
   · exact⟨(u (φ N)).1,hN N mE,h1,(u (φ N)).2⟩
  have d1:∃ᶠ w in nhdsWithin d {d}ᶜ,f w=0:=by
   rw[accPt_iff_frequently_nhdsNE] at cX;exact cX.mono fun _ hw=>hw.2
  have dj:Set.EqOn f 0 (ka 0 r0):=
   eh.eqOn_zero_of_preconnected_of_frequently_eq_zero (mb 0 r0).isPreconnected
    (l a2) d1
  exact b1 (r:ℂ) (by simp[abs_of_pos hr]) (dj (by simp[abs_of_pos hr,ac]))
 let Z:Finset ℂ:=ct.toFinset
 have h:∀(S:Finset ℂ) (g:ℂ→ℂ),(∀z∈S,z∈ka (0:ℂ) r)→j7 g (ka 0 r0)→(∀w∈Metric.sphere (0:ℂ) r,g w≠0)→
  (∀w∈k9 (0:ℂ) r,g w=0→w∈S)→
  ∃(n:ℕ) (ρ:Fin n→ℂ) (u:ℂ→ℂ),(∀j,‖ρ j‖<r)∧j7 u (ka 0 r0)∧(∀w∈k9 (0:ℂ) r,u w≠0)∧
   (∀w∈ka (0:ℂ) r0,g w=(∏ j:Fin n,(w - ρ j))*u w):=by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty=>
    intro g _ hg _ ds
    exact⟨0,Fin.elim0,g,fun j=>j.elim0,hg,
     fun w hw dv=>(Finset.notMem_empty w (ds w hw dv)).elim,fun w _=>by simp⟩
  | insert d S hz₀S ih=>
    intro g es hg ch ds;have t:d∈ka (0:ℂ) r:=es d (qr d S)
    have er:lU g (ka 0 r0):=(jR j6).mpr hg
    have e2:AnalyticAt ℂ g d:=er d (Metric.ball_subset_ball ac.le t)
    have b2:analyticOrderAt g d≠⊤:=fun eb=>ch (r:ℂ) (by simp[abs_of_pos hr])
      (er.eqOn_zero_of_preconnected_of_eventuallyEq_zero (mb 0 r0).isPreconnected
       (Metric.ball_subset_ball ac.le t) (analyticOrderAt_eq_top.mp eb)
       (by simp[abs_of_pos hr,ac]))
    obtain⟨bZ,a1,bc,o⟩:=e2.analyticOrderAt_ne_top.mp b2;let m:ℕ:=analyticOrderNatAt g d
    let g1:ℂ→ℂ:=Function.update (fun w=>g w/(w - d)^m) d (bZ d)
    have cT:g1 =ᶠ[𝓝 d] bZ:=by
     filter_upwards [o] with w hw
     by_cases e:w=d
     · subst e;simp[g1]
     · have ed:(w - d)^m≠0:=lg m (lo.mpr e)
       dsimp only[g1];rw[oI e,hw,kh,mul_div_cancel_left₀ _ ed]
    have bp:j7 g1 (ka 0 r0):=fun w hw=>by
     by_cases e:w=d
     · subst e
       exact (a1.differentiableAt.congr_of_eventuallyEq cT).differentiableWithinAt
     · have hd:jV (fun ζ=>g ζ/(ζ - d)^m) w:=
        (hg.differentiableAt (se hw)).div
         ((jX.sub (kV d)).pow m)
         (lg m (lo.mpr e))
       exact (hd.congr_of_eventuallyEq (jU
        (k6.mem_nhds e) fun ζ hζ=>oI hζ _ _)).differentiableWithinAt
    have ab:∀w∈ka (0:ℂ) r0,g w=(w - d)^m*g1 w:=fun w hw=>by
     by_cases e:w=d
     · subst e
       have h0:g w=(w - w)^m*bZ w:=by
        simpa[smul_eq_mul] using o.self_of_nhds
       simpa[g1] using h0
     · simp only[g1,oI e,
        mul_div_cancel₀ _ (lg m (lo.mpr e))]
    have cp:∀w∈Metric.sphere (0:ℂ) r,g1 w≠0:=fun w hw h0=>ch w hw (by rw[ab w (l (nA hw)),h0,lc])
    have cM:∀w∈k9 (0:ℂ) r,g1 w=0→w∈S:=fun w hw h0=>by
     by_cases e:w=d
     · subst e;simp[g1,bc] at h0
     · have dv:g w=0:=by rw[ab w (l hw),h0,lc]
       exact (Finset.mem_insert.mp (ds w hw dv)).resolve_left e
    obtain⟨n1,eu,u,dP,bq,dr,c2⟩:=ih g1 (fun z hz=>es z (pT hz)) bp cp cM
    refine⟨m+n1,Fin.append (fun _ :Fin m=>d) eu,u,fun j=> ?_,bq,dr,fun w hw=> ?_⟩
    · refine Fin.addCases (fun _=>by simpa using t) (fun i=>by simpa using dP i) j
    · rw[ab w hw,c2 w hw,Fin.prod_univ_add]
      simp[Fin.append_left,Fin.append_right,mul_assoc]
 refine h Z f (fun z hz=> ?_) hf b1
  (fun w hw e0=>ct.mem_toFinset.mpr ⟨hw,e0⟩)
 obtain⟨ea,ez⟩:=ct.mem_toFinset.mp hz;rw[ki]
 exact lz (by simpa using ea) fun e1=>b1 z (rB.mpr e1) ez
private lemma g4 {f:ℂ→ℂ} {r r0:ℝ} (hr:0<r) (cT:r<r0)
 (_hf:j7 f (ka 0 r0))
 {n:ℕ} {d:Fin n→ℂ} {u:ℂ→ℂ} (hρ:∀j,‖d j‖<r)
 (hu:j7 u (ka 0 r0))
 (ak:∀w∈k9 (0:ℂ) r,u w≠0)
 (ct:∀w∈ka (0:ℂ) r0,f w=(∏ j:Fin n,(w - d j))*u w) (k:ℕ):
 (2*(jO:ℂ)*jA)⁻¹*(∮ w in C(0,r),w^k*(deriv f w/f w))=∑ j:Fin n,d j^k:=by
 have e:k9 (0:ℂ) r⊆ka 0 r0:=Metric.closedBall_subset_ball cT
 have c1:∀w∈Metric.sphere (0:ℂ) r,w^k*(deriv f w/f w)=
   (∑ j:Fin n,w^k/(w - d j))+w^k*(deriv u w/u w):=fun w hw=>by
  have ac:w∈ka (0:ℂ) r0:=e (nA hw)
  have ab:∀j:Fin n,w - d j≠0:=fun j h0=>by
   have :‖w‖=‖d j‖:=by rw[jY.mp h0]
   have c2:‖w‖=r:=by simpa using hw
   linarith[hρ j]
  have bp:(∏ j:Fin n,(w - d j))≠0:=prod_ne_zero_iff.mpr fun j _=>ab j;have dr:u w≠0:=ak w (nA hw)
  have dP:jZ (fun ζ=>∏ j:Fin n,(ζ - d j))
   (∑ j:Fin n,∏ l∈Finset.univ.erase j,(w - d l)) w:=by
   have:=HasDerivAt.finsetProd (u:=Finset.univ) (f:=fun j (ζ:ℂ)=>ζ - d j)
    (f':=fun _=>(1:ℂ)) (x:=w) fun j _=>(m8 w).sub_const (d j)
   have dv:(∏ i:Fin n,fun ζ:ℂ=>ζ - d i)=fun ζ=>∏ j:Fin n,(ζ - d j):=
    funext fun ζ=>prod_apply ζ Finset.univ fun j=>fun z=>z - d j
   have cM:(∑ i:Fin n,(∏ j∈Finset.univ.erase i,(w - d j))•(1:ℂ))=
    ∑ j:Fin n,∏ l∈Finset.univ.erase j,(w - d l):=by simp
   rwa [dv,cM] at this
  have d2:jZ u (deriv u w) w:=(hu.differentiableAt (se ac)).hasDerivAt
  have ea:jZ f ((∑ j:Fin n,∏ l∈Finset.univ.erase j,(w - d l))*u w+
   (∏ j:Fin n,(w - d j))*deriv u w) w:=
   (dP.mul d2).congr_of_eventuallyEq
    (jU (se ac) fun ζ hζ=>ct ζ hζ)
  rw[ea.deriv,ct w ac,add_div,mul_div_mul_right _ _ dr,mul_div_mul_left _ _ bp,rR,pO,mK];congr 1
  refine ks rfl fun j _=> ?_
  have d1:∏ j_1:Fin n,(w - d j_1)=(w - d j)*∏ l∈Finset.univ.erase j,(w - d l):=
   (Finset.mul_prod_erase Finset.univ (fun l=>w - d l) (kD j)).symm
  have ds:(∏ l∈Finset.univ.erase j,(w - d l))≠0:=prod_ne_zero_iff.mpr fun l _=>ab l
  rw[d1,div_mul_eq_div_div_swap,div_self ds,mul_one_div]
 have t:∀j:Fin n,CircleIntegrable (fun w=>w^k/(w - d j)) 0 r:=fun j=>
  ContinuousOn.circleIntegrable hr.le<| (continuousOn_pow k).div
   (continuousOn_id.sub lq) fun w hw h0=>by
    have c2:‖w‖=r:=by simpa using hw
    rw[jY.mp h0] at c2;linarith[hρ j]
 have a2:lU u (ka 0 r0):=(jR j6).mpr hu
 have o:j7 (fun w=>w^k*(deriv u w/u w))
  (k9 0 r):=fun w hw=>by
  have ac:=e hw;have b2:=a2 w ac
  exact ((jX.pow k).mul
   (b2.deriv.differentiableAt.div b2.differentiableAt (ak w hw))).differentiableWithinAt
 have cp:CircleIntegrable (fun w=>w^k*(deriv u w/u w)) 0 r:=
  (o.continuousOn.mono nA).circleIntegrable hr.le
 have ch:∀j:Fin n,(∮ w in C(0,r),w^k/(w - d j))=2*(jO:ℂ)*jA*d j^k:=fun j=>by
  have:=o2
   (R:=r) (c:=0) (w:=d j) (s:=∅) na
   (by simp[hρ j]) (continuousOn_pow k) (fun w _=>jX.pow k)
  simpa using this
 have bZ:(∮ w in C(0,r),w^k*(deriv u w/u w))=0:=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le na
   o.continuousOn fun w hw=>by
    have ac:=e (Metric.ball_subset_closedBall hw.1);have b2:=a2 w ac
    exact (jX.pow k).mul
     (b2.deriv.differentiableAt.div b2.differentiableAt
      (ak w (Metric.ball_subset_closedBall hw.1)))
 have b1:CircleIntegrable (fun w=>∑ j:Fin n,w^k/(w - d j)) 0 r:=by
  have eb:=CircleIntegrable.sum Finset.univ
   (f:=fun j (w:ℂ)=>w^k/(w - d j)) fun j _=>t j
  exact (show (∑ i:Fin n,fun w:ℂ=>w^k/(w - d i))=fun w=>∑ j:Fin n,w^k/(w - d j) by ext w;simp)▸eb
 have bc:(∮ w in C(0,r),∑ j:Fin n,w^k/(w - d j))=∑ j:Fin n,∮ w in C(0,r),w^k/(w - d j):=by
  have cX:∀(S:Finset (Fin n)),(∮ w in C(0,r),∑ j∈S,w^k/(w - d j))=
    ∑ j∈S,∮ w in C(0,r),w^k/(w - d j):=by
   intro S;induction S using Finset.induction_on with
   | empty=>simp[circleIntegral]
   | insert a S ha ih=>
     have df:CircleIntegrable (fun w=>∑ j∈S,w^k/(w - d j)) 0 r:=by
      have h:=CircleIntegrable.sum S (f:=fun j (w:ℂ)=>w^k/(w - d j))
       fun j _=>t j
      exact (show (∑ j∈S,fun w:ℂ=>w^k/(w - d j))=fun w=>∑ j∈S,w^k/(w - d j) by ext w;simp)▸h
     have dj:(∮ w in C(0,r),(w^k/(w - d a))+∑ j∈S,w^k/(w - d j))=
      (∮ w in C(0,r),w^k/(w - d a))+∮ w in C(0,r),∑ j∈S,w^k/(w - d j):=
      circleIntegral.integral_add (t a) df
     have ed:(∮ w in C(0,r),∑ j∈insert a S,w^k/(w - d j))=
      ∮ w in C(0,r),(w^k/(w - d a))+∑ j∈S,w^k/(w - d j):=
      mS hr.le fun w _=>r5 ha
     rw[ed,dj,ih,r5 ha]
  exact cX Finset.univ
 have a1:=circleIntegral.integral_add b1 cp
 change (∮ w in C(0,r),(∑ j:Fin n,w^k/(w - d j))+w^k*(deriv u w/u w))=_ at a1
 rw[mS hr.le c1,a1,bZ,nt,bc];simp_rw[ch];rw[←mK]
 exact inv_mul_cancel_left₀ (kE (kE mG
  (nq.mpr lj)) I_ne_zero) _
private lemma bz {S T:Set C3} (h:S⊆T):bw T→bw S:=fun⟨f,K,hL,hT⟩=>⟨f,K,hL,h.trans hT⟩
private lemma eK {Z:Set C3} {g:C3→C3} {d:NNReal}
 (e:bw Z) (hg:LipschitzWith d g):bw (g '' Z):=
 let ⟨f,K,hL,hsub⟩:=e
 ⟨fun n=>g∘f n,fun n=>d*K n,fun n=>hg.comp_lipschitzOnWith (hL n),
  (image_mono hsub).trans (by rw[image_iUnion];exact iUnion_mono fun n=>by rw[image_comp])⟩
end P3A
section P3Pre
open MeasureTheory Topology
private lemma gs {g:ℂ→ℂ} {d:ℝ} (hρ:0<d)
 (hg:j7 g (jE 0 (2*d))):
 deriv g 0=(2*(jO:ℂ)*jA)⁻¹*(∮ z in C(0,d),g z/z^2):=by
 have hd:∀z∈nC (0:ℂ) d,jV g z:=fun z hz=>hg.differentiableAt (se (jN.mpr
   (by linarith[o3.mp hz])))
 have e:=oi
  j6 (mi (by linarith:d<2*d)) hg (jB hρ)
 rw[←e,kh];congr 1;refine mS hρ.le fun z _=> ?_;simp[sub_zero,smul_eq_mul,div_eq_inv_mul]
private lemma b9 {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
 [FiniteDimensional ℂ F] [ProperSpace F] {U:Set F} (hU:IsOpen U) {f:F→ℂ}
 (hf:j7 f U):kd (fderiv ℂ f) U:=by
 intro d l;apply ContinuousAt.continuousWithinAt;obtain⟨R,hR,bZ⟩:=jW.mp hU d l;let r:=R/4
 have hr:0<r:=by positivity
 let b:=Module.finBasis ℂ F
 have ac:∀i,kp (fun x=>fderiv ℂ f x (b i)) d:=fun i=>by
  let e:ℝ:=r/(‖b i‖+1);have hρ:0<e:=pN hr (by positivity)
  have hρb:e*‖b i‖≤r:=by
   rw[div_mul_eq_mul_div,nZ (by positivity)];nlinarith[k3 (b i)]
  have j:∀x∈nC d r,∀z:ℂ,‖z‖≤2*e→x+z•b i∈U:=fun x hx z hz=>bZ (kg.mpr (by
    rw[show x+z•b i - d=(x - d)+z•b i by abel]
    refine (mq _ _).trans_lt ?_
    rw[nm];have :‖z‖*‖b i‖≤2*(e*‖b i‖):=by nlinarith[k3 (b i)]
    dsimp[r] at*;linarith[mem_closedBall_iff_norm.mp hx]))
  have bp:∀x∈jE d r,fderiv ℂ f x (b i)=(2*(jO:ℂ)*jA)⁻¹*∫ h in (0:ℝ)..2*jO,
    deriv (circleMap 0 e) h•(f (x+circleMap 0 e h•b i)/(circleMap 0 e h)^2):=by
   intro x hx
   have h1:jZ (fun z:ℂ=>f (x+z•b i)) (fderiv ℂ f x (b i)) 0:=by
    have hd:=hf.differentiableAt (hU.mem_nhds (j x (kt hx) 0 (by simp[hρ.le])))
    have hh:jZ (fun z:ℂ=>x+z•b i) (b i) 0:=by
     simpa using ((m8 (0:ℂ)).smul_const (b i)).const_add x
    have bq:HasFDerivAt f (fderiv ℂ f x) (x+(0:ℂ)•b i):=by simpa using hd.hasFDerivAt
    exact bq.comp_hasDerivAt (0:ℂ) hh
   have h2:=gs (g:=fun z:ℂ=>f (x+z•b i)) hρ fun z hz=>
    ((hf.differentiableAt (hU.mem_nhds (j x (kt hx) z
     (jN.mp hz).le))).comp z
     ((jX.smul_const (b i)).const_add x)).differentiableWithinAt
   exact h1.deriv.symm.trans h2
  obtain⟨M,hM⟩:=((l6 d r).prod
   (nE (0:ℂ) e)).exists_bound_of_continuousOn
   (hf.continuousOn.comp (kO.add (lb.smul jD)).continuousOn
    fun p hp=>j p.1 hp.1 p.2 (by rw[ko.mp hp.2];linarith))
  have b1:kp (fun x=>∫ h in (0:ℝ)..2*jO,
   deriv (circleMap 0 e) h•(f (x+circleMap 0 e h•b i)/(circleMap 0 e h)^2)) d:=by
   refine intervalIntegral.continuousAt_of_dominated_interval
    (bound:=fun _=>e*(max M 0/e^2))
    (jU (se (jB hr)) fun x hx=>Continuous.aestronglyMeasurable ?_)
    (jU (se (jB hr)) fun x hx=>kx fun h _=> ?_)
    intervalIntegrable_const (kx fun h _=> ?_)
   · have hdθ:lV (deriv (circleMap 0 e)):=by
      rw[show deriv (circleMap 0 e)=fun h=>circleMap 0 e h*jA from
       funext (o0 0 e)]
      exact (ma 0 e).mul jD
     exact hdθ.smul ((hf.continuousOn.comp_continuous
      (jD.add ((ma 0 e).smul jD)) fun h=>j x (kt hx) _
        (by rw[pm,kX hρ];linarith)).div
      ((ma 0 e).pow 2) fun h=>lg 2 (circleMap_ne_center hρ.ne'))
   · rw[nm,o0,mw,Complex.norm_I,lY,rb,pC,
      pm,kX hρ]
     exact jQ (nr
      ((hM (x,circleMap 0 e h) ⟨kt hx,
       circleMap_mem_sphere 0 hρ.le h⟩).trans (l7 _ _)) (by positivity)) hρ.le
   · have b2:kp (fun x:F=>f (x+circleMap 0 e h•b i)) d:=
      ContinuousAt.comp (g:=f) (f:=fun x=>x+circleMap 0 e h•b i)
       (hf.continuousOn.continuousAt (hU.mem_nhds (j d (nb hr.le) _
        (by rw[pm,kX hρ];linarith))))
       (nV.add k4)
     exact ContinuousAt.mul k4 (b2.div_const _)
  exact (b1.const_mul _).congr (jU (se (jB hr))
   fun x hx=>(bp x hx).symm)
 rw[continuousAt_iff];intro ε hε;let C:ℝ:=1+∑ i,‖(b.coord i:F →ₗ[ℂ] ℂ).toContinuousLinearMap‖
 have hC:0<C:=nu rF
  (nN (sum_nonneg fun i _=>k3 (LinearMap.toContinuousLinearMap (b.coord i))))
 have bc:∀ᶠ x in 𝓝 d,∀i,‖(fderiv ℂ f x - fderiv ℂ f d) (b i)‖<ε/C:=eventually_all.mpr fun i=>by
   simpa[dist_eq_norm,sub_apply] using
    Metric.tendsto_nhds.mp (ac i) (ε/C) (pN hε hC)
 obtain⟨δ,hδ,o⟩:=jM.mp bc;refine⟨δ,hδ,fun x hx=> ?_⟩;rw[kc]
 have t:(0:ℝ)≤∑ i:Fin (Module.finrank ℂ F),‖(b.coord i:F →ₗ[ℂ] ℂ).toContinuousLinearMap‖:=
  sum_nonneg fun _ _=>k3 _
 refine lG (ContinuousLinearMap.opNorm_le_bound (fderiv ℂ f x - fderiv ℂ f d)
  (q6 (pN hε hC).le t) fun v=> ?_) ?_
 · conv_lhs=>rw[←b.sum_repr v,oe]
   have a2:‖∑ i,(fderiv ℂ f x - fderiv ℂ f d) (b.repr v i•b i)‖≤
    ∑ i,‖(fderiv ℂ f x - fderiv ℂ f d) (b.repr v i•b i)‖:=pI _ _
   refine a2.trans ?_
   rw[mK,sum_mul]
   exact nQ (f:=fun i=>‖(fderiv ℂ f x - fderiv ℂ f d) (b.repr v i•b i)‖)
    (g:=fun i=>ε/C*‖(b.coord i:F →ₗ[ℂ] ℂ).toContinuousLinearMap‖*‖v‖) fun i _=>by
    rw[map_smul,nm,lw ‖b.repr v i‖,kU]
    exact mo (o hx i).le ((b.coord i:F →ₗ[ℂ] ℂ).toContinuousLinearMap.le_opNorm v)
     (k3 _) (pN hε hC).le
 · calc ε/C*∑ i,‖(b.coord i:F →ₗ[ℂ] ℂ).toContinuousLinearMap‖
    <ε/C*C:=mul_lt_mul_of_pos_left (by dsimp[C];linarith) (pN hε hC)
    _ =ε:=lS ε hC.ne'
end P3Pre
section P3B
open MeasureTheory Topology TopologicalSpace
private lemma bF {E:Type*}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ProperSpace E]
 {r s:ℝ} (hr:0<r) {F:ℂ × E→ℂ}
 (l:kd F (o1 (0:ℂ) r×ˢ jE (0:E) s))
 (t:∀w∈o1 (0:ℂ) r,j7 (fun y=>F (w,y)) (jE 0 s))
 (j:kd (fun p:ℂ × E=>fderiv ℂ (fun y=>F (p.1,y)) p.2)
  (o1 (0:ℂ) r×ˢ jE (0:E) s)):
 j7 (fun y=>∮ w in C(0,r),F (w,y)) (jE 0 s):=by
 intro e i
 obtain⟨ε,hε,bc⟩:∃ ε>(0:ℝ),nC e ε⊆jE (0:E) s:=by
  obtain⟨δ,hδ,h⟩:=jW.mp j6 e i;exact⟨δ/2,mN hδ,(mi (n3 hδ)).trans h⟩
 let K:Set (ℂ × E):=o1 (0:ℂ) r×ˢ nC e ε;have hK:nX K:=(nE 0 r).prod (l6 e ε)
 have ab:K⊆o1 (0:ℂ) r×ˢ jE (0:E) s:=oR Set.Subset.rfl bc
 obtain⟨M,hM⟩:=hK.exists_bound_of_continuousOn (j.mono ab);let B:ℝ:=r*max M 0
 let G:E→ℝ→ℂ:=fun y d=>deriv (circleMap 0 r) d•F (circleMap 0 r d,y)
 let G':E→ℝ→(E →L[ℂ] ℂ):=fun y d=>deriv (circleMap 0 r) d•fderiv ℂ (fun z=>F (circleMap 0 r d,z)) y
 have o:∀d:ℝ,circleMap 0 r d∈o1 (0:ℂ) r:=fun d=>circleMap_mem_sphere 0 hr.le d
 have a2:∀d:ℝ,‖deriv (circleMap 0 r) d‖=r:=fun d=>by
  simp[deriv_circleMap,norm_circleMap_zero,abs_of_pos hr]
 have ak:HasFDerivAt (fun y=>∫ d in (0:ℝ)..2*jO,G y d)
  (∫ d in (0:ℝ)..2*jO,G' e d) e:=by
  have h1:∀ᶠ y in 𝓝 e,AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 (2*jO))):=
   jU (se i) fun y hy=>by
    refine Continuous.aestronglyMeasurable ?_
    have hFθ:lV (fun d:ℝ=>F (circleMap 0 r d,y)):=l.comp_continuous ((ma 0 r).prodMk jD)
      fun d=>⟨o d,hy⟩
    have hdθ:lV (deriv (circleMap 0 r)):=by
     have :deriv (circleMap 0 r)=fun d=>circleMap 0 r d*jA:=funext (o0 0 r)
     rw[this];exact (ma 0 r).mul jD
    exact hdθ.smul hFθ
  have h2:Integrable (G e) (volume.restrict (Set.uIoc 0 (2*jO))):=by
   have hFθ:lV (fun d:ℝ=>G e d):=by
    have hdθ:lV (deriv (circleMap 0 r)):=by
     rw[show deriv (circleMap 0 r)=fun d=>circleMap 0 r d*jA from
      funext (o0 0 r)]
     exact (ma 0 r).mul jD
    exact hdθ.smul (l.comp_continuous ((ma 0 r).prodMk jD)
     fun d=>⟨o d,i⟩)
   exact hFθ.integrableOn_uIoc
  have h3:AEStronglyMeasurable (G' e) (volume.restrict (Set.uIoc 0 (2*jO))):=by
   refine Continuous.aestronglyMeasurable ?_
   have hdθ:lV (deriv (circleMap 0 r)):=by
    rw[show deriv (circleMap 0 r)=fun d=>circleMap 0 r d*jA from
     funext (o0 0 r)]
    exact (ma 0 r).mul jD
   exact hdθ.smul (j.comp_continuous ((ma 0 r).prodMk jD)
    fun d=>⟨o d,i⟩)
  have h4:∀ᵐ d ∂volume.restrict (Set.uIoc 0 (2*jO)),∀y∈jE e ε,‖G' y d‖≤B:=ae_of_all _ fun d y hy=>by
    dsimp only[G',B];rw[nm,a2 d]
    exact jQ
     ((hM (circleMap 0 r d,y) ⟨o d,kt hy⟩).trans (l7 _ _))
     hr.le
  have h5:Integrable (fun _ :ℝ=>B) (volume.restrict (Set.uIoc 0 (2*jO))):=
   (jD (y:=B)).integrableOn_uIoc
  have h6:∀ᵐ d ∂volume.restrict (Set.uIoc 0 (2*jO)),
   ∀y∈jE e ε,HasFDerivAt (fun z=>G z d) (G' y d) y:=
   ae_of_all _ fun d y hy=>(((t (circleMap 0 r d) (o d)).differentiableAt
     (se (bc (kt hy)))).hasFDerivAt).const_smul
     (deriv (circleMap 0 r) d)
  have hf:=hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds e hε)
   h1 h2 h3 h4 h5 h6
  have bp:(fun y=>∫ d in (0:ℝ)..2*jO,G y d)=fun y=>∫ d in Set.uIoc 0 (2*jO),G y d:=by
   funext y
   rw[np (by
    positivity:(0:ℝ)≤2*jO),
    Set.uIoc_of_le (by positivity:(0:ℝ)≤2*jO)]
  have a1:(∫ d in (0:ℝ)..2*jO,G' e d)=∫ d in Set.uIoc 0 (2*jO),G' e d:=by
   rw[np (by
    positivity:(0:ℝ)≤2*jO),
    Set.uIoc_of_le (by positivity:(0:ℝ)≤2*jO)]
  rwa [bp,a1]
 exact ak.differentiableAt.differentiableWithinAt
private lemma gl {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] {s:ℝ} (hs:0<s) {f g:E→ℂ}
 (hf:j7 f (jE 0 s)) (hg:j7 g (jE 0 s))
 {U:Set E} (hU:IsOpen U) (ch:(U∩jE 0 s).Nonempty)
 (cp:∀y∈U∩jE 0 s,f y=g y):
 ∀y∈jE (0:E) s,f y=g y:=by
 obtain⟨d,ak,l⟩:=ch;intro e ac;let seg:ℂ→E:=fun t=>d+t•(e - d);let Ω:Set ℂ:={t:ℂ | seg t∈jE 0 s}
 have o:lV seg:=jD.add (kK.smul jD);have hΩ_open:IsOpen Ω:=j6.preimage o
 have hΩ_conv:Convex ℝ Ω:=by
  intro j bc i a2 a b ha hb bZ
  have b1:seg (a•j+b•i)=a•seg j+b•seg i:=by
   dsimp only[seg];have h1:a•d+b•d=d:=by rw[←oz,bZ,n5]
   have c0:(a•j)•(e - d)=a•(j•(e - d)):=by
    rw[nF,pE,←nj]
   have ct:(b•i)•(e - d)=b•(i•(e - d)):=by
    rw[nF,pE,←nj]
   rw[oz,c0,ct,qe,qe]
   nth_rw 1 [←h1];abel
  change seg (a•j+b•i)∈jE 0 s;rw[b1];exact (mb (0:E) s) bc a2 ha hb bZ
 have h0Ω:(0:ℂ)∈Ω:=by simpa[Ω,seg] using l
 have h1Ω:(1:ℂ)∈Ω:=by simpa[Ω,seg] using ac
 let h:ℂ→ℂ:=fun t=>f (seg t) - g (seg t)
 have z:j7 h Ω:=fun t ht=>by
  have bq:jV seg t:=(jX.smul_const (e - d)).const_add d
  exact (((hf.differentiableAt (se ht)).comp t bq).sub
   ((hg.differentiableAt (se ht)).comp t bq)).differentiableWithinAt
 have a1:lU h Ω:=(jR hΩ_open).mpr z
 have b2:h =ᶠ[𝓝 (0:ℂ)] 0:=by
  have bp:(0:ℂ)∈seg ⁻¹' (U∩jE 0 s):=by
   change seg 0∈U∩jE 0 s;simpa[seg] using And.intro ak l
  filter_upwards [((hU.inter j6).preimage o).mem_nhds bp] with t ht
  exact jY.mpr (cp (seg t) ht)
 have _:=hs
 have ab:h 1=0:=a1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
  hΩ_conv.isPreconnected h0Ω b2 h1Ω
 dsimp only[h,seg] at ab;rw[n5,lE] at ab;exact jY.mp ab
private lemma fR {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] {s:ℝ} (hs:0<s) {f g:E→ℂ}
 (l:j7 f (jE 0 s)) (hg:j7 g (jE 0 s))
 (j:∀y∈jE (0:E) s,f y*g y=0):
 (∀y∈jE (0:E) s,f y=0)∨(∀y∈jE (0:E) s,g y=0):=by
 by_cases h:∀y∈jE (0:E) s,f y=0
 · exact Or.inl h
 · push Not at h
   obtain⟨i,d,e⟩:=h;refine Or.inr ?_;let U:Set E:={y∈jE (0:E) s | f y≠0}
   have o:IsOpen U:=by
    rw[isOpen_iff_mem_nhds];intro y ⟨hyB,hfy⟩
    filter_upwards [se hyB,(l.continuousOn.continuousAt (se hyB)).preimage_mem_nhds
      (k6.mem_nhds hfy)] with z hzB hfz
    exact⟨hzB,hfz⟩
   exact gl hs hg (kM 0) o
    ⟨i,⟨d,e⟩,d⟩ fun y ⟨⟨hyB,hfy⟩,_⟩=>(m6.mp (j y hyB)).resolve_left hfy
private def ay (E:Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (s:ℝ):Type _:=
 {f:jE (0:E) s→ℂ//j7 (fun y=>open Classical in
  if hy:y∈jE (0:E) s then f ⟨y,hy⟩ else 0) (jE 0 s)}
private def aa {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (a:ay E s) (y:E):ℂ:=
 open Classical in if hy:y∈jE (0:E) s then a.1 ⟨y,hy⟩ else 0
private lemma ax {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (a:ay E s) {y:E} (hy:y∈jE (0:E) s):
 aa a y=a.1 ⟨y,hy⟩:=kf hy
private def cE {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (f:E→ℂ) (d:j7 f (jE 0 s)):ay E s:=
 ⟨fun z=>f z.1,d.congr fun _ hz=>kf hz⟩
private def gV (E:Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (s:ℝ):
 Subring (jE (0:E) s→ℂ) where
 carrier:={f | j7 (fun z=>open Classical in
  if hz:z∈jE (0:E) s then f ⟨z,hz⟩ else 0) (jE 0 s)}
 mul_mem' {a b} ha hb:=(ha.mul hb).congr fun z hz=>by
  classical
  change (if h:z∈jE 0 s then a ⟨z,h⟩*b ⟨z,h⟩ else 0)=
   (if h:z∈jE 0 s then a ⟨z,h⟩ else 0)*(if h:z∈jE 0 s then b ⟨z,h⟩ else 0)
  rw[kf hz,kf hz,kf hz]
 one_mem':=(kM 1).congr fun z hz=>by
  classical
  change (if _ :z∈jE 0 s then (1:ℂ) else 0)=1;rw[kf hz]
 add_mem' {a b} ha hb:=(ha.add hb).congr fun z hz=>by
  classical
  change (if h:z∈jE 0 s then a ⟨z,h⟩+b ⟨z,h⟩ else 0)=
   (if h:z∈jE 0 s then a ⟨z,h⟩ else 0)+(if h:z∈jE 0 s then b ⟨z,h⟩ else 0)
  rw[kf hz,kf hz,kf hz]
 zero_mem':=(kM 0).congr fun z hz=>by
  classical
  change (if _ :z∈jE 0 s then (0:ℂ) else 0)=0;rw[kf hz]
 neg_mem' {a} ha:=ha.neg.congr fun z hz=>by
  classical
  change (if h:z∈jE 0 s then -a ⟨z,h⟩ else 0)= -(if h:z∈jE 0 s then a ⟨z,h⟩ else 0);rw[kf hz,kf hz]
private instance {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s:ℝ):
 CommRing (ay E s):=
 (gV E s).toCommRing
private def af {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (y:jE (0:E) s):ay E s→+*ℂ where
 toFun a:=a.1 y
 map_one':=rfl
 map_mul' _ _:=rfl
 map_zero':=rfl
 map_add' _ _:=rfl
private lemma dA {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] {s:ℝ} (hs:0<s):IsDomain (ay E s):=by
 have _ :Nontrivial (ay E s):=⟨⟨0,1,fun h=>zero_ne_one
  (jF (af ⟨0,jB hs⟩) h)⟩⟩
 have _ :NoZeroDivisors (ay E s):=⟨fun{a b} hab=>by
  have d:∀y∈jE (0:E) s,aa a y*aa b y=0:=fun y hy=>
   by
    rw[ax a hy,ax b hy];exact jF (af ⟨y,hy⟩) hab
  exact (fR hs a.2 b.2 d).imp
   (fun ha=>jP<| funext fun y=>(ax a y.2).symm.trans (ha y.1 y.2))
   (fun hb=>jP<| funext fun y=>(ax b y.2).symm.trans (hb y.1 y.2))⟩
 exact NoZeroDivisors.to_isDomain _
private lemma g5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (hs:0<s):CharZero (ay E s):=
 ⟨fun _ _ h=>pF (R:=ℂ)
  (by simpa using jF (af ⟨0,jB hs⟩) h)⟩
private lemma fl {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (a:ay E s) (ha:a≠0) (d:E) (j:d∈jE 0 s):
 ∃ᶠ y in 𝓝 d,y∈jE (0:E) s∧aa a y≠0:=by
 obtain⟨l,ak,b2⟩:∃l∈jE (0:E) s,aa a l≠0:=by
  by_contra H;push Not at H;exact ha (jP<| funext fun y=>(ax a y.2).symm.trans (H y.1 y.2))
 by_cases h0:aa a d≠0
 · exact Eventually.frequently (kI (se j)
    ((a.2.continuousOn.continuousAt (se j)).eventually_ne h0))
 · push Not at h0
   let h:=l - d;let Ω:Set ℂ:={w | d+w•h∈jE 0 s};have hΩo:IsOpen Ω:=j6.preimage (jD.add (kK.smul jD))
   have hΩc:Convex ℝ Ω:=fun u hu v hv p q hp hq hpq=>by
    have :d+(p•u+q•v)•h=p•(d+u•h)+q•(d+v•h):=by
     have hy:d=p•d+q•d:=by rw[←oz,hpq,n5]
     have b1:(p•u)•h=p•(u•h):=by rw[nF,pE,←nj]
     have bq:(q•v)•h=q•(v•h):=by rw[nF,pE,←nj]
     rw[oz,b1,bq,qe,qe];nth_rw 1 [hy];abel
    change d+(p•u+q•v)•h∈jE 0 s;rw[this];exact (mb 0 s) hu hv hp hq hpq
   have ac:lU (fun w=>aa a (d+w•h)) Ω:=(jR hΩo).mpr fun w hw=>((a.2.differentiableAt (se hw)).comp w
      ((jX.smul_const h).const_add d)).differentiableWithinAt
   have h0Ω:(0:ℂ)∈Ω:=by simpa[Ω] using j
   have h1Ω:(1:ℂ)∈Ω:=by simpa[Ω,h] using ak
   have bZ:∀ᶠ w in 𝓝[≠] (0:ℂ),aa a (d+w•h)≠0:=
    (ac 0 h0Ω).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz=>
     b2 (by
       simpa[h] using ac.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected h0Ω hz
        h1Ω)
   rw[frequently_iff];intro U hU;obtain⟨e,bp,o⟩:=jM.mp (kI hU (se j))
   obtain⟨i,z,ab⟩:=jM.mp (mm.mp bZ);let t:ℂ:=((min (i/2) (e/(2*(‖h‖+1))):ℝ):ℂ)
   have bc:0<(min (i/2) (e/(2*(‖h‖+1))):ℝ):=ot (mN z) (by positivity)
   have a2:‖t‖=min (i/2) (e/(2*(‖h‖+1))):=by
    rw[mu,lN bc.le]
   have a1:d+t•h∈jE d e:=by
    rw[kg,lO,nm,a2];have h1:min (i/2) (e/(2*(‖h‖+1)))≤e/(2*(‖h‖+1)):=ke _ _
    have h2:e/(2*(‖h‖+1))*‖h‖<e:=by
     rw[div_mul_eq_mul_div,ox (by positivity)];nlinarith[k3 h]
    exact (l3 h1 (k3 h)).trans_lt h2
   exact⟨d+t•h,(o a1).1,(o a1).2,ab (by rw[jN,a2];linarith[kb (i/2) (e/(2*(‖h‖+1)))])
     (nq.mpr bc.ne')⟩
private lemma g6 {f g:ℂ→ℂ} {r C:ℝ} (hr:0<r)
 (hf:j7 f (jE 0 (2*r))) (hg:j7 g (jE 0 (2*r)))
 (a2:g 0≠0) (b2:∀w∈o1 (0:ℂ) r,g w≠0)
 (hb:∀w∈jE (0:ℂ) (2*r),‖f w‖≤C*‖g w‖):
 (2*jO*jA)⁻¹*(∮ w in C(0,r),(f w/g w)/w)=f 0/g 0:=by
 have a1:lU g (jE 0 (2*r)):=(jR j6).mpr hg
 have ak:∀w∈jE (0:ℂ) (2*r),∀ᶠ d in 𝓝[≠] w,g d≠0:=fun w hw=>
  (a1 w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0=>
   a2 (a1.eqOn_zero_of_preconnected_of_eventuallyEq_zero (mb 0 _).isPreconnected
    hw h0 (jB (by linarith)))
 let Q:ℂ→ℂ:=fun w=>limUnder (𝓝[≠] w) (fun d=>f d/g d)
 have h:∀w∈jE (0:ℂ) (2*r),g w≠0→Q w=f w/g w:=fun w hw b1=>(((hf.differentiableAt (se hw)).div
   (hg.differentiableAt (se hw)) b1).continuousAt.tendsto.mono_left
   p4).limUnder_eq
 have bp:∀w∈nC (0:ℂ) r,jV Q w:=fun w hw=>by
  have ab:w∈jE (0:ℂ) (2*r):=by rw[jN];linarith[o3.mp hw]
  obtain⟨t,j,e⟩:=jW.mp j6 w ab;obtain⟨o,i,z⟩:=jM.mp (mm.mp (ak w ab))
  let δ:=min t o;have hδ:0<δ:=ot j i
  have bZ:j7 (fun d=>f d/g d) (jE w δ \ {w}):=fun d ⟨hζ,hζw⟩=>
   ((hf.differentiableAt (se (e (jG (kb _ _) hζ)))).div
    (hg.differentiableAt (se (e (jG (kb _ _) hζ))))
    (z (jG (ke _ _) hζ) hζw)).differentiableWithinAt
  have bc:BddAbove ((norm∘fun d=>f d/g d) '' (jE w δ \ {w})):=⟨C,by
    rintro _ ⟨d,⟨hζ,hζw⟩,rfl⟩;simp only[Function.comp_apply,rb]
    exact (nZ (lR.mpr (z (jG (ke _ _) hζ) hζw))).mpr
     (hb d (e (jG (kb _ _) hζ)))⟩
  have ac:=(Complex.differentiableOn_update_limUnder_of_bddAbove (se (jB hδ))
   bZ bc).differentiableAt (se (jB hδ))
  refine ac.congr_of_eventuallyEq (jU (se (jB hδ)) fun d hζ=> ?_)
  by_cases he:d=w
  · subst he;simp[Q]
  · rw[oI he,h d (e (jG (kb _ _) hζ))
     (z (jG (ke _ _) hζ) he)]
 have ch:=o2 (s:=∅)
  na (jB hr) (fun w hw=>(bp w hw).continuousAt.continuousWithinAt)
  (fun w ⟨hw,_⟩=>bp w (kt hw))
 have l:(∮ w in C(0,r),(f w/g w)/w)=∮ w in C(0,r),Q w/(w - 0):=mS hr.le fun w hw=>by
   rw[ov,h w (by rw[jN,ko.mp hw];linarith) (b2 w hw)]
 rw[l,ch,h 0 (jB (by
  linarith)) a2,←kU,
  kG (kE (kE mG (nq.mpr lj))
   I_ne_zero),la]
private lemma fD {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E]
 {s:ℝ} (_hs:0<s)
 (a h:ay E s) (hh:h≠0) {C:ℝ} (_hC:0≤C)
 (ez:∀y:jE (0:E) s,‖a.1 y‖≤C*‖h.1 y‖):
 ∃c:ay E s,a=h*c:=by
 obtain⟨c0,cM,cX⟩:∃c0∈jE (0:E) s,aa h c0≠0:=by
  by_contra H;push Not at H;exact hh (jP<| funext fun y=>(ax h y.2).symm.trans (H y.1 y.2))
 have e0:∀y∈jE (0:E) s,‖aa a y‖≤C*‖aa h y‖:=fun y hy=>by
  rw[ax a hy,ax h hy];exact ez ⟨y,hy⟩
 have ev:∀d:jE (0:E) s,∃ δ>(0:ℝ),jE d.1 δ⊆jE 0 s∧∃g:E→ℂ,j7 g (jE d.1 δ)∧
   ∀y∈jE d.1 δ,aa a y=aa h y*g y:=fun⟨d,i⟩=>by
  by_cases cp:aa h d≠0
  · obtain⟨δ,hδ,o⟩:=jM.mp (kI (se i)
     ((h.2.continuousOn.continuousAt (se i)).eventually_ne cp))
    refine⟨δ,hδ,fun y hy=>(o hy).1,fun y=>aa a y*(aa h y)⁻¹,
     fun y hy=>((a.2.differentiableAt (se (o hy).1)).mul
      ((h.2.differentiableAt (se (o hy).1)).inv (o hy).2)).differentiableWithinAt,
     fun y hy=>by
      have er:aa h y*(aa h y)⁻¹=1:=mB (o hy).2;change aa a y=aa h y*(aa a y*(aa h y)⁻¹)
      linear_combination -aa a y*er⟩
  · push Not at cp;let e:=c0 - d
    let Ω:Set ℂ:={w | d+w•e∈jE 0 s};have hΩo:IsOpen Ω:=j6.preimage (jD.add (kK.smul jD))
    have hΩc:Convex ℝ Ω:=fun u hu v hv p q hp hq hpq=>by
     have :d+(p•u+q•v)•e=p•(d+u•e)+q•(d+v•e):=by
      have hy:d=p•d+q•d:=by rw[←oz,hpq,n5]
      have b1:(p•u)•e=p•(u•e):=by rw[nF,pE,←nj]
      have eV:(q•v)•e=q•(v•e):=by rw[nF,pE,←nj]
      rw[oz,b1,eV,qe,qe];nth_rw 1 [hy];abel
     change d+(p•u+q•v)•e∈jE 0 s;rw[this];exact (mb 0 s) hu hv hp hq hpq
    have dr:lU (fun w=>aa h (d+w•e)) Ω:=(jR hΩo).mpr fun w hw=>
      ((h.2.differentiableAt (se hw)).comp w
       ((jX.smul_const e).const_add d)).differentiableWithinAt
    have h0Ω:(0:ℂ)∈Ω:=by simpa[Ω] using i
    have h1Ω:(1:ℂ)∈Ω:=by simpa[Ω,e] using cM
    have f3:=(dr 0 h0Ω).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz=>cX (by
      simpa[e] using
      dr.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected h0Ω hz h1Ω)
    obtain⟨ak,eU,d1⟩:=jW.mp hΩo 0 h0Ω;obtain⟨bq,eT,dv⟩:=jM.mp (mm.mp f3)
    let ρ:=min ak bq/3;have hρ:0<ρ:=by positivity
    have hρ1:2*ρ<ak:=by dsimp only[ρ];linarith[kb ak bq]
    have hρ2:ρ<bq:=by dsimp only[ρ];linarith[ke ak bq]
    have c2:∀w:ℂ,‖w‖≤2*ρ→d+w•e∈jE 0 s:=fun w hw=>d1 (by rw[jN];linarith)
    have eb:∀w∈o1 (0:ℂ) ρ,aa h (d+w•e)≠0:=fun w hw=>dv (by rw[jN,ko.mp hw];linarith)
      (by rintro rfl;exact hρ.ne' (by simpa using (ko.mp hw).symm))
    obtain⟨bp,ds,es⟩:=(nE (0:ℂ) ρ).exists_isMinOn
     ⟨(ρ:ℂ),by
      simp[abs_of_pos hρ]⟩ (continuous_norm.comp_continuousOn (h.2.continuousOn.comp
      (jD.add (kK.smul jD)).continuousOn
      fun w hw=>c2 w (by rw[ko.mp hw];linarith)))
    have hm:0<‖aa h (d+bp•e)‖:=lR.mpr (eb bp ds);let e2:=(s - (‖d‖+2*ρ*‖e‖))/2
    have ha:‖d+((2*ρ:ℝ):ℂ)•e‖<s:=by
     simpa[mem_ball_zero_iff] using c2 (2*ρ) (by simp[abs_of_pos hρ])
    obtain⟨a1,j,cT⟩:∃a1>(0:ℝ),∀y∈jE d a1,∀w:ℂ,‖w‖≤2*ρ→y+w•e∈jE 0 s:=by
     have :2*ρ<ak:=by dsimp[ρ];linarith[kb ak bq]
     have hK:nX (nC (0:ℂ) (2*ρ)):=l6 0 _
     obtain⟨_,hM⟩:=hK.exists_isMaxOn ⟨0,by simp[hρ.le]⟩
      (continuous_norm.comp (jD.add (kK.smul (jD (y:=e))))).continuousOn
     rename_i wm
     obtain⟨eH,eu⟩:=hM;have hg:‖d+wm•e‖<s:=jN.mp (c2 wm (o3.mp eH))
     refine⟨(s - ‖d+wm•e‖)/2,by linarith,fun y hy w hw=> ?_⟩
     rw[jN,show y+w•e=(y - d)+(d+w•e) by abel]
     have :‖d+w•e‖≤‖d+wm•e‖:=eu (o3.mpr hw);linarith[mq (y - d) (d+w•e),kg.mp hy]
    have eM:=((l6 d (a1/2)).prod (nE (0:ℂ) ρ)).uniformContinuousOn_of_continuous
     (h.2.continuousOn.comp (kO.add (lb.smul jD)).continuousOn
      fun p hp=>cT p.1 (mi (n3 j) hp.1) p.2
       (by rw[ko.mp hp.2];linarith))
    obtain⟨η,hη,ea⟩:=Metric.uniformContinuousOn_iff.mp eM (‖aa h (d+bp•e)‖/2) (mN hm)
    let δ:=min (a1/2) η;have hδ:0<δ:=ot (mN j) hη
    have o:jE d δ⊆jE 0 s:=fun y hy=>by
     simpa using cT y (jG ((kb _ _).trans (n3 j).le) hy) 0 (by simp[hρ.le])
    have eh:∀w∈o1 (0:ℂ) ρ,∀y∈jE d δ,aa h (y+w•e)≠0:=fun w hw y hy h0=>by
     have hd:=ea (y,w) ⟨kt (jG (kb _ _) hy),hw⟩
      (d,w) ⟨nb (mN j).le,hw⟩
      (by simpa[Prod.dist_eq] using (ki.mp hy).trans_le (ke _ _))
     have g0:‖aa h (y+w•e) - aa h (d+w•e)‖<‖aa h (d+bp•e)‖/2:=by rwa [kc] at hd
     rw[h0,zero_sub,qp] at g0;have hf:‖aa h (d+bp•e)‖≤‖aa h (d+w•e)‖:=es hw;linarith
    have fr:∀w∈o1 (0:ℂ) ρ,∀y∈jE d δ,y+w•e∈jE 0 s:=fun w hw y hy=>
     cT y (jG ((kb _ _).trans (n3 j).le) hy) w
      (by rw[ko.mp hw];linarith)
    let F:ℂ × E→ℂ:=fun p=>(aa a (d+p.2+p.1•e)/aa h (d+p.2+p.1•e))/p.1
    have hφ:lV (fun p:ℂ × E=>d+p.2+p.1•e):=(jD.add lb).add (kO.smul jD)
    have t:∀p∈o1 (0:ℂ) ρ×ˢ jE (0:E) δ,d+p.2+p.1•e∈jE 0 s∧
     aa h (d+p.2+p.1•e)≠0∧p.1≠0:=fun p ⟨b1,hp2⟩=>
     ⟨fr p.1 b1 _ (by
      rw[kg,lO];exact jN.mp hp2),
      eh p.1 b1 _ (by rw[kg,lO];exact jN.mp hp2),
      fun h0=>hρ.ne' (by simpa[h0] using (ko.mp b1).symm)⟩
    have e1:∀w∈o1 (0:ℂ) ρ,∀u∈jE (0:E) δ,HasFDerivAt (fun u=>F (w,u))
      (w⁻¹•((aa h (d+u+w•e)^2)⁻¹•(aa h (d+u+w•e)•fderiv ℂ (aa a) (d+u+w•e) -
        aa a (d+u+w•e)•fderiv ℂ (aa h) (d+u+w•e)))) u:=by
     intro w hw u hu;obtain⟨h1,h2,_⟩:=t (w,u) ⟨hw,hu⟩
     have ed:HasFDerivAt (fun u:E=>d+u+w•e) (ContinuousLinearMap.id ℂ E) u:=
      ((o7 u).const_add d).add_const (w•e)
     have gj:HasFDerivAt (aa a∘fun u=>d+u+w•e)
      (fderiv ℂ (aa a) (d+u+w•e)) u:=
      (HasFDerivAt.comp u (a.2.differentiableAt (se h1)).hasFDerivAt ed).congr_fderiv
       (ContinuousLinearMap.comp_id _)
     have gb:HasFDerivAt (aa h∘fun u=>d+u+w•e)
      (fderiv ℂ (aa h) (d+u+w•e)) u:=
      (HasFDerivAt.comp u (h.2.differentiableAt (se h1)).hasFDerivAt ed).congr_fderiv
       (ContinuousLinearMap.comp_id _)
     have ew:=(hasDerivAt_inv h2).comp_hasFDerivAt u gb;have hq:=(gj.mul ew).mul_const w⁻¹
     refine hq.congr_fderiv ?_;ext v
     simp only[add_apply,Function.comp_apply,smul_apply,sub_apply,kh];field_simp[h2];ring
    have dj:j7 (fun u=>∮ w in C(0,ρ),F (w,u)) (jE 0 δ):=bF hρ
      (((a.2.continuousOn.comp hφ.continuousOn fun p hp=>(t p hp).1).div
       (h.2.continuousOn.comp hφ.continuousOn fun p hp=>(t p hp).1)
       fun p hp=>(t p hp).2.1).div kO.continuousOn fun p hp=>(t p hp).2.2)
      (fun w hw u hu=>(e1 w hw u hu).differentiableAt.differentiableWithinAt)
      (ContinuousOn.congr (ContinuousOn.smul (kO.continuousOn.inv₀ fun p hp=>(t p hp).2.2)
       (ContinuousOn.smul (((h.2.continuousOn.comp hφ.continuousOn fun p hp=>(t p hp).1).pow 2).inv₀
        fun p hp=>lg 2 (t p hp).2.1)
        (((h.2.continuousOn.comp hφ.continuousOn fun p hp=>(t p hp).1).smul
         ((b9 j6 a.2).comp hφ.continuousOn fun p hp=>(t p hp).1)).sub
         ((a.2.continuousOn.comp hφ.continuousOn fun p hp=>(t p hp).1).smul
          ((b9 j6 h.2).comp hφ.continuousOn fun p hp=>(t p hp).1)))))
       fun p ⟨b1,hp2⟩=>(e1 p.1 b1 p.2 hp2).fderiv)
    let g:E→ℂ:=fun y=>(2*jO*jA)⁻¹*∮ w in C(0,ρ),F (w,y - d)
    refine⟨δ,hδ,o,g,((dj.comp (mY.sub (oj d)).differentiableOn
     fun y hy=>by simpa[mem_ball,dist_eq_norm] using hy).const_mul _),fun y hy=> ?_⟩
    by_cases df:aa h y=0
    · have:=e0 y (o hy);rw[df,norm_zero,lc,norm_le_zero_iff] at this
      simp[this,df]
    · have c1:∀w∈jE (0:ℂ) (2*ρ),y+w•e∈jE 0 s:=fun w hw=>
       cT y (jG ((kb _ _).trans (n3 j).le) hy) w
        (jN.mp hw).le
      have ef:=g6 (f:=fun w=>aa a (y+w•e))
       (g:=fun w=>aa h (y+w•e)) hρ
       (fun w hw=>((a.2.differentiableAt (se (c1 w hw))).comp w
        ((jX.smul_const e).const_add y)).differentiableWithinAt)
       (fun w hw=>((h.2.differentiableAt (se (c1 w hw))).comp w
        ((jX.smul_const e).const_add y)).differentiableWithinAt)
       (by simpa only[zero_smul,nt] using df)
       (fun w hw=>eh w hw y hy) (fun w hw=>e0 _ (c1 w hw))
      have f2:g y=aa a y/aa h y:=by
       have eR:d+(y - d)=y:=lE d y;simpa only[g,F,eR,zero_smul,nt] using ef
      rw[f2,mul_div_cancel₀ _ df]
 choose dP ch a2 gf b2 bc using ev
 let ct:E→ℂ:=fun y=>by classical exact if hy:y∈jE (0:E) s then gf ⟨y,hy⟩ y else 0
 have g2:∀(l ac:jE (0:E) s) y,y∈jE l.1 (dP l)∩jE ac.1 (dP ac)→
  gf l y=gf ac y:=fun l ac y ⟨h1,h2⟩=>by
  have hc:kp (fun z=>gf l z - gf ac z) y:=((b2 l).continuousOn.continuousAt (se h1)).sub
    ((b2 ac).continuousOn.continuousAt (se h2))
  refine jY.mp (kr fun fb=> ?_)
  obtain⟨w,⟨_,fa⟩,hw1,hw2,hwn⟩:=((fl h hh y (a2 l h1)).and_eventually
   (kI (se h1)
    (kI (se h2) (hc.eventually_ne fb)))).exists
  exact hwn (jY.mpr (k1 fa ((bc l w hw1).symm.trans (bc ac w hw2))))
 have dj:j7 ct (jE 0 s):=fun d i=>
  (((b2 ⟨d,i⟩).differentiableAt (se (jB (ch ⟨d,i⟩)))).congr_of_eventuallyEq
   (jU (se (jB (ch ⟨d,i⟩))) fun y hy=>by
    simp only[ct,kf (a2 ⟨d,i⟩ hy)]
    exact g2 ⟨y,a2 ⟨d,i⟩ hy⟩ ⟨d,i⟩ y ⟨jB (ch _),hy⟩)).differentiableWithinAt
 refine⟨cE ct dj,jP<| funext fun y=> ?_⟩
 have he:=bc y y.1 (jB (ch y));rw[ax a y.2,ax h y.2] at he;have hc:(cE ct dj).1 y=gf y y.1:=kf y.2
 exact he.trans (jF (h.1 y* ·) hc.symm)
private lemma dQ {P:kn ℂ} (hP:P.Monic) {r:ℝ}
 (hr:0<r) (d:∀w:ℂ,P.eval w=0→‖w‖≤r) (k:ℕ):
 ‖P.coeff k‖≤(1+r)^P.natDegree:=by
 classical
 obtain⟨s,hs⟩:∃s:Multiset ℂ,P=(s.map fun a=>kH - jK a).prod:=by
  suffices bc:∀(n:ℕ) (Q:kn ℂ),Q.Monic→Q.natDegree=n→
   ∃s:Multiset ℂ,Q=(s.map fun a=>kH - jK a).prod from
   bc P.natDegree P hP rfl
  intro n;induction n with
  | zero=>
    intro Q ab ak;exact⟨0,by simp[Polynomial.eq_one_of_monic_natDegree_zero ab ak]⟩
  | succ n ihn=>
    intro Q ab ak
    obtain⟨a,ha⟩:=IsAlgClosed.exists_root Q (by
      rw[degree_eq_natDegree ab.ne_zero,ak];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    obtain⟨h,e⟩:=Polynomial.dvd_iff_isRoot.mpr ha;have i:h≠0:=fun h0=>ab.ne_zero (by simp[e,h0])
    have o:h.Monic:=by
     have bq:=jF Polynomial.leadingCoeff e
     rwa [ab.leadingCoeff,oN,(mv a).leadingCoeff,la,eq_comm] at bq
    have z:h.natDegree=n:=by
     have hd:=jF Polynomial.natDegree e
     rw[ak,natDegree_mul (mv a).ne_zero i,natDegree_X_sub_C] at hd;omega
    obtain⟨t,ht⟩:=ihn h o z;exact⟨a::ₘ t,by simp[e,ht]⟩
 have l:s.card=P.natDegree:=by
  have bp:∀u:Multiset ℂ,(Multiset.map (fun b=>kH - jK b) u).prod.Monic:=by
   intro u;induction u using Multiset.induction_on with
   | empty=>simp
   | cons b u ihu=>simp[(monic_X_sub_C b).mul ihu]
  rw[hs];clear hs d hP P
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a t iht=>
    have hm:=bp t
    rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
     natDegree_mul (mv a).ne_zero hm.ne_zero,natDegree_X_sub_C,iht,add_comm]
 have a2:∀a∈s,‖a‖≤r:=fun a ha=>d a (by
  rw[hs,Polynomial.eval_multiset_prod,Multiset.map_map]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a,ha,by simp⟩))
 rw[←l,hs];clear hs l d hP P
 induction s using Multiset.induction_on generalizing k with
 | empty=>
   simp only[Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,qo,Polynomial.coeff_one]
   split_ifs<;>simp
 | cons a s ih=>
   simp only[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
   have ha:‖a‖≤r:=a2 a (Multiset.mem_cons_self a s)
   have a1:∀j,‖(Multiset.map (fun b=>kH - jK b) s).prod.coeff j‖≤
    (1+r)^s.card:=fun j=>ih j (fun b hb=>a2 b (Multiset.mem_cons_of_mem hb))
   let Q:=(Multiset.map (fun b=>kH - jK b) s).prod
   change ‖((kH - jK a)*Q).coeff k‖≤(1+r)*(1+r)^s.card
   rw[sub_mul,Polynomial.coeff_sub,C_mul',Polynomial.coeff_smul,kh]
   rcases k with _ | k'
   · simp only[coeff_X_mul_zero,zero_sub,qp,mw]
     calc ‖a‖*‖Q.coeff 0‖≤r*(1+r)^s.card:=mo ha (a1 0) (k3 _) (by positivity)
          _ ≤(1+r)*(1+r)^s.card:=l3 (by linarith) (by positivity)
   · rw[coeff_X_mul]
     have ac:‖a‖*‖Q.coeff (k'+1)‖≤r*(1+r)^s.card:=mo ha (a1 (k'+1)) (k3 _) (by positivity)
     calc ‖Q.coeff k' - a*Q.coeff (k'+1)‖
           ≤‖Q.coeff k'‖+‖a‖*‖Q.coeff (k'+1)‖:=(pa _ _).trans (by rw[mw])
          _ ≤1*(1+r)^s.card+r*(1+r)^s.card:=oh (by rw[la];exact a1 k') ac
          _ =(1+r)*(1+r)^s.card:=by ring
private lemma eX {A:Type*} [CommRing A] [IsDomain A] (Q:kn (nB A)):
 ∃d:A,d≠0∧∃e:kn A,e.map (k5 A (nB A))=jK (k5 A (nB A) d)*Q:=by
 classical
 induction Q using Polynomial.induction_on' with
 | add p q hp hq=>
   obtain⟨i,l,z,t⟩:=hp;obtain⟨h,j,e,o⟩:=hq;refine⟨i*h,kE l j,jK h*z+jK i*e, ?_⟩
   simp only[nn,k0,lJ,t,o,kk];ring
 | monomial n x=>
   obtain⟨⟨a,s0⟩,hs0⟩:=IsLocalization.surj (M:=nonZeroDivisors A) x
   have hd:(s0:A)≠0:=mem_nonZeroDivisors_iff_ne_zero.mp s0.2
   refine⟨s0,hd,Polynomial.monomial n a, ?_⟩
   rw[qf,←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial,←kU,←C_mul,lw _ x,hs0]
private lemma aX {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E]
 {s r:ℝ} (hs:0<s) (hr:0<r)
 (P:kn (ay E s))
 (bc:∀(y:jE (0:E) s) (w:ℂ),(P.map (af y)).eval w=0→‖w‖≤r):
 ∀(G:kn (nB (ay E s))),G.Monic→G ∣ P.map (k5 (ay E s) (nB (ay E s)))→
  ∃i:kn (ay E s),i.Monic∧i.natDegree=G.natDegree∧i.map (k5 (ay E s) (nB (ay E s)))=G∧
   (∀(y:jE (0:E) s) (w:ℂ),(i.map (af y)).eval w=0→‖w‖≤r):=by
 let _ :IsDomain (ay E s):=dA hs;let A:=ay E s;let K:=nB A
 have ab:kT (k5 A K):=IsFractionRing.injective A K;rintro G e1 ⟨H,hGH⟩;obtain⟨d,hd,j,a1⟩:=eX G
 obtain⟨e,he,bq,eb⟩:=eX H
 have dr:jK (d*e)*P=j*bq:=n6 _ ab (by
   rw[k0,lJ,kk,k0,a1,eb,hGH,C_mul];ring)
 have eH:∀k,k5 A K (j.coeff k)=k5 A K d*G.coeff k:=fun k=>by
  simpa[coeff_map,Polynomial.coeff_C_mul] using jF (fun q=>Polynomial.coeff q k) a1
 have e2:j.coeff G.natDegree=d:=ab (by rw[eH,e1.coeff_natDegree,lY])
 have d1:∀k,G.natDegree<k→j.coeff k=0:=fun k hk=>ab (by rw[eH,qD hk,lc,nK])
 have ew:∀k (y:jE (0:E) s),‖(j.coeff k).1 y‖≤(1+r)^G.natDegree*‖d.1 y‖:=by
  intro k y
  have ea:∀z:jE (0:E) s,(d*e).1 z≠0→‖(j.coeff k).1 z‖≤(1+r)^G.natDegree*‖d.1 z‖:=fun z es=>by
   have cM:d.1 z≠0:=ro es;let Q:kn ℂ:=jK (d.1 z)⁻¹*j.map (af z)
   have ez:Q.natDegree=G.natDegree:=natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun m hm=>by
     simp[Q,coeff_map,d1 m hm,show af z 0=0 from map_zero _])
    (by
     simp only[Q,Polynomial.coeff_C_mul,coeff_map,e2];change (d.1 z)⁻¹*d.1 z≠0;rw[kG cM];exact lx)
   have f3:Q.Monic:=by
    rw[Polynomial.Monic,Polynomial.leadingCoeff,ez];simp only[Q,Polynomial.coeff_C_mul,coeff_map,e2]
    exact kG cM
   have f2:∀w:ℂ,Q.eval w=0→‖w‖≤r:=fun w hw=>by
    have h1:(j.map (af z)).eval w=0:=by
     simpa[Q,inv_ne_zero cM] using hw
    have h2:=jF (fun q:kn A=>(q.map (af z)).eval w) dr
    simp only[k0,lJ,lL,eval_C,h1,nG] at h2;exact bc z w ((m6.mp h2).resolve_left es)
   have hv:=dQ f3 hr f2 k;rw[ez] at hv
   have eR:‖Q.coeff k‖=‖d.1 z‖⁻¹*‖(j.coeff k).1 z‖:=by
    simp only[Q,Polynomial.coeff_C_mul,coeff_map,mw,oW];rfl
   rw[eR,inv_mul_le_iff₀ (lR.mpr cM),lw] at hv;exact hv
  have hc:kp (fun z:E=>(1+r)^G.natDegree*‖aa d z‖ -
   ‖aa (j.coeff k) z‖) y.1:=
   (k4.mul (continuous_norm.continuousAt.comp
    (d.2.continuousOn.continuousAt (se y.2)))).sub
    (continuous_norm.continuousAt.comp
     ((j.coeff k).2.continuousOn.continuousAt (se y.2)))
  suffices 0≤(1+r)^G.natDegree*‖aa d y.1‖ - ‖aa (j.coeff k) y.1‖ by
   rw[ax d y.2,ax (j.coeff k) y.2] at this;linarith
  by_contra hlt;push Not at hlt
  obtain⟨z,⟨o,cX⟩,hzl⟩:=((fl (d*e) (kE hd he) y.1 y.2).and_eventually
   (hc.eventually (gt_mem_nhds hlt))).exists
  rw[ax (d*e) o] at cX
  have:=ea ⟨z,o⟩ cX
  rw[←ax d o,←ax (j.coeff k) o] at this;linarith
 choose c hc using fun k=>fD hs (j.coeff k) d hd (by positivity) (ew k)
 let i:kn A:=∑ k∈kQ (G.natDegree+1),jK (c k)*kH^k
 have cT:∀k,k≤G.natDegree→ i.coeff k=c k:=fun k hk=>by
  simp[i,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,coeff_X_pow,pH hk]
 have cp:∀k,G.natDegree<k→ i.coeff k=0:=fun k hk=>by
  simp[i,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,coeff_X_pow,
   show ¬k<G.natDegree+1 by omega]
 have bp:jK d*i=j:=Polynomial.ext fun k=>by
  rw[Polynomial.coeff_C_mul]
  by_cases hk:k≤G.natDegree
  · rw[cT k hk,←hc k]
  · rw[cp k (by omega),lc,d1 k (by omega)]
 have b2:i.map (k5 A K)=G:=by
  have:=jF (Polynomial.map (k5 A K)) bp
  rw[k0,lJ,a1] at this;exact k1 (Polynomial.C_ne_zero.mpr ((map_ne_zero_iff _ ab).mpr hd)) this
 have ds:i.natDegree=G.natDegree:=by
  rw[←b2];exact (natDegree_map_eq_of_injective ab i).symm
 have dj:i.Monic:=by
  rw[Polynomial.Monic,Polynomial.leadingCoeff,ds]
  exact ab (by rw[←coeff_map,b2,e1.coeff_natDegree,mL])
 have fa:jK e*P=i*bq:=k1 (Polynomial.C_ne_zero.mpr hd) (by
   calc jK d*(jK e*P)=jK (d*e)*P:=by rw[←kU,C_mul]
        _ =j*bq:=dr
        _ =jK d*(i*bq):=by rw[←bp,kU])
 refine⟨i,dj,ds,b2,fun y w hw=> ?_⟩
 have dP:∀z:jE (0:E) s,e.1 z≠0→∀l,(i.map (af z)).eval l=0→‖l‖≤r:=by
  intro z c2 l hζ;have h1:=jF (fun q:kn A=>(q.map (af z)).eval l) fa
  simp only[k0,lJ,lL,eval_C,hζ,nG] at h1;exact bc z l ((m6.mp h1).resolve_left c2)
 by_contra hgt;push Not at hgt;let Gy:=i.map (af y);have e0:Gy.Monic:=dj.map _
 have dv:lU (fun l=>Gy.eval l) Set.univ:=(jR isOpen_univ).mpr Gy.differentiable.differentiableOn
 obtain⟨ak,ct,c1⟩:=jM.mp (mm.mp
  ((dv w trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0=>
   e0.ne_zero (Polynomial.funext fun l=>by
    simpa using dv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
     (rH w) h0 (rH l))))
 let ρ:=min (ak/2) ((‖w‖ - r)/2);have hρ:0<ρ:=ot (mN ct) (by linarith)
 have eM:∀l∈o1 w ρ,Gy.eval l≠0:=fun l hζ=>c1 (by rw[ki,rB.mp hζ];linarith[kb (ak/2) ((‖w‖ - r)/2)])
   (by rintro rfl;exact hρ.ne' (by simpa using (rB.mp hζ).symm))
 obtain⟨b1,c0,eh⟩:=(nE w ρ).exists_isMinOn ⟨w+ρ,by simp[abs_of_pos hρ]⟩
  (continuous_norm.comp Gy.continuous).continuousOn
 let μ:=‖Gy.eval b1‖;have hμ:0<μ:=lR.mpr (eM b1 c0);let R:=‖w‖+ρ+1
 have ch:∀k∈kQ (i.natDegree+1),∀ᶠ z in 𝓝 y.1,∃hz:z∈jE 0 s,
   ‖(i.coeff k).1 ⟨z,hz⟩ - (i.coeff k).1 y‖<μ/(3*(i.natDegree+1)*R^k):=fun k _=>by
  have hc:=(i.coeff k).2.continuousOn.continuousAt (se y.2)
  filter_upwards [se y.2,
   Metric.tendsto_nhds.mp hc (μ/(3*(i.natDegree+1)*R^k)) (by positivity)] with z hz hd
  refine⟨hz, ?_⟩
  simpa only[kc,kf hz,kf y.2] using hd
 obtain⟨z,⟨o,c2⟩,hall⟩:=((fl e he y.1 y.2).and_eventually
  ((eventually_all_finset (kQ (i.natDegree+1))).mpr ch)).exists
 rw[ax e o] at c2;let Gz:=i.map (af ⟨z,o⟩)
 have bZ:∀l∈nC w ρ,‖Gz.eval l - Gy.eval l‖<μ/3:=fun l hζ=>by
  have hζR:‖l‖≤R:=by
   have:=ol.mp hζ;rw[kc] at this
   linarith[norm_sub_norm_le l w]
  have eU:Gz.eval l - Gy.eval l=∑ k∈kQ (i.natDegree+1),
   ((i.coeff k).1 ⟨z,o⟩ - (i.coeff k).1 y)*l^k:=by
   simp only[Gz,Gy,Polynomial.eval_eq_sum_range' (pH (qi (f:=af ⟨z,o⟩) (p:=i))),
    Polynomial.eval_eq_sum_range' (pH (qi (f:=af y) (p:=i))),
    ←mH,coeff_map,sub_mul];rfl
  rw[eU];refine (pI _ _).trans_lt ?_
  calc ∑ k∈kQ (i.natDegree+1),‖((i.coeff k).1 ⟨z,o⟩ - (i.coeff k).1 y)*l^k‖
        <∑ _k∈kQ (i.natDegree+1),μ/(3*(i.natDegree+1)):=
         sum_lt_sum_of_nonempty (by simp) fun k hk=>by
          obtain⟨_,fb⟩:=hall k hk;rw[mw,pC]
          calc ‖(i.coeff k).1 ⟨z,o⟩ - (i.coeff k).1 y‖*‖l‖^k
                ≤‖(i.coeff k).1 ⟨z,o⟩ - (i.coeff k).1 y‖*R^k:=jQ (md (k3 _) hζR k) (k3 _)
               _ <(μ/(3*(i.natDegree+1)*R^k))*R^k:=mul_lt_mul_of_pos_right fb (by positivity)
               _ =μ/(3*(i.natDegree+1)):=by
                have fr:(R^k:ℝ)≠0:=lg k (by positivity)
                field_simp[fr]
       _ =μ/3:=by simp;field_simp
 have ed:∀l∈nC w ρ,Gz.eval l≠0:=fun l hζ h0=>by
  have:=dP ⟨z,o⟩ c2 l h0
  have hd:=ol.mp hζ;rw[kc,q7] at hd;linarith[norm_sub_norm_le w l,ke (ak/2) ((‖w‖ - r)/2)]
 obtain⟨t,a2,ef⟩:=(l6 w ρ).exists_isMinOn ⟨w,nb hρ.le⟩
  (continuous_norm.comp Gz.continuous).continuousOn
 have gb:‖Gz.eval t‖<μ/3:=(ef (nb hρ.le)).trans_lt
  (by have h:=bZ w (nb hρ.le);change ‖Gz.eval w - Gy.eval w‖<_ at h;rwa [hw,ov] at h)
 have df:∀l∈o1 w ρ,2*μ/3≤‖Gz.eval l‖:=fun l hζ=>by
  have h1:μ≤‖Gy.eval l‖:=eh hζ;have h2:=bZ l (pV hζ);have h3:=mq (Gz.eval l) (Gy.eval l - Gz.eval l)
  rw[lE,q7] at h3;linarith
 have hζ₀b:t∈jE w ρ:=ki.mpr ((ol.mp a2).lt_of_ne fun he=>
  not_lt_of_ge (df t (rB.mpr he)) (by linarith))
 have er:j7 (fun l=>(Gz.eval l)⁻¹) (nC w ρ):=fun l hζ=>
  (Gz.differentiableAt.inv (ed l hζ)).differentiableWithinAt
 have eu:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (mb w ρ).isPreconnected
  j6 (er.mono kt) hζ₀b fun u hu=>show ‖(Gz.eval u)⁻¹‖≤‖(Gz.eval t)⁻¹‖ by
    rw[oW,oW];exact inv_anti₀ (lR.mpr (ed t a2)) (ef (kt hu))
 have d2:w+(ρ:ℂ)∈o1 w ρ:=by
  rw[rB,dist_self_add_left,mu,lN hρ.le]
 have _ :Filter.NeBot (𝓝[jE w ρ] (w+(ρ:ℂ))):=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw[closure_ball w hρ.ne'];exact pV d2)
 have eV:=inv_injective (rq
  ((er.continuousOn _ (pV d2)).mono kt)
  (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu=>(eu hu).symm)))
 have eT:=df (w+(ρ:ℂ)) d2;rw[eV] at eT;linarith
private lemma ek:
 (∫⁻ c:ℂ,jH (1/(jO*(1+jL c)^2)))≤jH jO:=by
 have z:(∫⁻ c:ℂ,jH (1/(jO*(1+jL c)^2)))=∫⁻ p:ℝ × ℝ,jH (1/(jO*(1+p.1^2+p.2^2)^2)):=by
  rw[←Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
   Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  exact lintegral_congr fun c=>by simp[normSq_apply,sq,add_assoc]
 have o:(∫⁻ x:ℝ,jH ((1+x^2)⁻¹))=jH jO:=by
  rw[←ow integrable_inv_one_add_sq
   (ae_of_all _ fun x=>inv_nonneg.mpr (by linarith[mj x])),integral_univ_inv_one_add_sq]
 have t:(∫⁻ p:ℝ × ℝ,jH (1/(jO*(1+p.1^2+p.2^2)^2)))≤∫⁻ p:ℝ × ℝ,jH (jO⁻¹)*
   jH ((1+p.1^2)⁻¹)*jH ((1+p.2^2)⁻¹):=by
  refine qO fun p=> ?_
  rw[←lr (by positivity),←lr (by positivity)]
  refine n7 ?_
  have h:(1+p.1^2)*(1+p.2^2)≤(1+p.1^2+p.2^2)^2:=by
   nlinarith[mj p.1,mj p.2,mj (p.1*p.2)]
  have l:((1+p.1^2+p.2^2)^2)⁻¹≤(1+p.1^2)⁻¹*(1+p.2^2)⁻¹:=by
   rw[←mul_inv];exact inv_anti₀ (by positivity) h
  rw[one_div,mul_inv,kU];exact jQ l (inv_nonneg.mpr o4.le)
 rw[z];refine t.trans ?_
 have d:=MeasureTheory.lintegral_prod (μ:=(volume:Measure ℝ))
  (ν:=(volume:Measure ℝ))
  (fun p:ℝ × ℝ=>jH jO⁻¹*jH ((1+p.1^2)⁻¹)*jH ((1+p.2^2)⁻¹)) (by fun_prop)
 change (∫⁻ p:ℝ × ℝ,jH jO⁻¹*jH ((1+p.1^2)⁻¹)*jH ((1+p.2^2)⁻¹) ∂(volume.prod volume))≤_;rw[d]
 have i:∀x:ℝ,(∫⁻ y:ℝ,jH jO⁻¹*jH ((1+x^2)⁻¹)*jH ((1+y^2)⁻¹))=
  (jH jO⁻¹*jH jO)*jH ((1+x^2)⁻¹):=fun x=>by
  have ab:(∫⁻ y:ℝ,(jH jO⁻¹*jH ((1+x^2)⁻¹))*jH ((1+y^2)⁻¹))=(jH jO⁻¹*jH ((1+x^2)⁻¹))*
    ∫⁻ y:ℝ,jH ((1+y^2)⁻¹):=
   po _ (by fun_prop)
  rw[ab,o,kU,lw (jH ((1+x^2)⁻¹)),←kU]
 have j:jH jO⁻¹*jH jO=1:=by
  rw[←lr (inv_nonneg.mpr o4.le),kG lj,ENNReal.ofReal_one]
 have e:∀x:ℝ,(∫⁻ y:ℝ,jH jO⁻¹*jH ((1+x^2)⁻¹)*jH ((1+y^2)⁻¹))=jH ((1+x^2)⁻¹):=fun x=>by
  rw[i x,j,la]
 exact (lintegral_congr e).trans_le o.le
private lemma fm {f:ℂ→ℂ} {w:ℂ} (hf:jV f w):
 |(fderiv ℝ f w).det| =‖deriv f w‖^2:=by
 let a:ℂ:=deriv f w
 have ab:fderiv ℝ f w=(LinearMap.mulLeft ℝ a).toContinuousLinearMap:=HasFDerivAt.fderiv (by
   have h:=hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
   refine h.congr_fderiv (ContinuousLinearMap.ext fun z=> ?_)
   simp[a,mul_comm])
 let e:ℂ ≃ₗ[ℝ] (Fin 2→ℝ):=
  {
   toFun:=fun z=> ![z.re,z.im]
   invFun:=fun v=>⟨v 0,v 1⟩
   left_inv:=fun z=>by cases z;rfl
   right_inv:=fun v=>by ext i;fin_cases i<;>rfl
   map_add':=fun x y=>by ext i;fin_cases i<;>simp
   map_smul':=fun r x=>by ext i;fin_cases i<;>simp}
 have l:(fderiv ℝ f w).toLinearMap.det=a.re^2+a.im^2:=by
  rw[ab,←LinearMap.det_conj _ e];let M:Matrix (Fin 2) (Fin 2) ℝ:= ![![a.re, -a.im], ![a.im,a.re]]
  have d:LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
   (e.conj (LinearMap.mulLeft ℝ a))=M:=by
   ext i j;fin_cases i<;>fin_cases j
   · change (a*⟨1,0⟩).re=a.re;simp
   · change (a*⟨0,1⟩).re= -a.im;simp
   · change (a*⟨1,0⟩).im=a.im;simp
   · change (a*⟨0,1⟩).im=a.re;simp
  have t:=LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) (e.conj (LinearMap.mulLeft ℝ a))
  change (e.conj (LinearMap.mulLeft ℝ a)).det=a.re^2+a.im^2;rw[←t,d,Matrix.det_fin_two]
  simp only[M,ky,kB];ring
 change |(fderiv ℝ f w).toLinearMap.det| =‖a‖^2
 have o:a.re^2+a.im^2=‖a‖^2:=by
  rw[←o8,normSq_apply];ring
 rw[l,o];exact oT (mj ‖a‖)
private lemma eY (P Q:kn ℂ) (d:ℕ)
 (hu:P.natDegree≤d) (ht:Q.natDegree≤d) (hQ:Q≠0) (U:Set ℂ) (hU:IsOpen U):
 let R:ℂ→ℂ:=fun w=>P.eval w/Q.eval w
 (∫⁻ w in U,jH
  (‖deriv R w‖^2/(jO*(1+jL (R w))^2)))≤
  (d:ENNReal)*jH jO:=by
 intro R;let D:kn ℂ:=P.derivative*Q - P*Q.derivative
 by_cases hD:D=0
 · refine (le_of_eq ?_).trans bot_le
   have h0:∀w:ℂ,Q.eval w≠0→deriv R w=0:=fun w f3=>by
    have hd:jZ R ((P.derivative.eval w*Q.eval w - P.eval w*Q.derivative.eval w)/
     Q.eval w^2) w:=(P.hasDerivAt w).div (Q.hasDerivAt w) f3
    rw[hd.deriv];have hg:D.eval w=0:=by simp[hD]
    simp only[D,ry,lL] at hg;simp[hg]
   have gb:{w:ℂ | Q.eval w=0}.Finite:=Q.roots.toFinset.finite_toSet.subset fun w hw=>
     mO.mpr ((qj hQ).mpr hw)
   have hy:∀ᵐ w ∂volume.restrict U,jH (‖deriv R w‖^2/(jO*(1+jL (R w))^2))=0:=by
    have fa:volume {w:ℂ | Q.eval w=0}=0:=gb.countable.measure_zero volume
    refine ae_restrict_of_ae (kA (compl_mem_ae_iff.mpr fa) fun w hw=> ?_)
    simp[h0 w hw]
   exact (lintegral_congr_ae hy).trans lintegral_zero
 · let gf:Set ℂ:={w:ℂ | Q.eval w=0∨D.eval w=0}
   have bq:gf.Finite:=(Q.roots.toFinset.finite_toSet.subset fun w hw=>mO.mpr ((qj hQ).mpr hw)).union
    (D.roots.toFinset.finite_toSet.subset fun w hw=>mO.mpr ((qj hD).mpr hw))
   let V:Set ℂ:=U \ gf;have eb:IsOpen V:=hU.sdiff bq.isClosed
   have c0:volume gf=0:=bq.countable.measure_zero volume
   have bZ:(∫⁻ w in U,jH
    (‖deriv R w‖^2/(jO*(1+jL (R w))^2)))=
    ∫⁻ w in V,jH
     (‖deriv R w‖^2/(jO*(1+jL (R w))^2)):=by
    refine setLIntegral_congr (ae_eq_set.mpr ⟨mA
     (fun w ⟨hwU,hnv⟩=>kr fun hm=>hnv ⟨hwU,hm⟩) c0,
     mA (fun w ⟨hwV,hnU⟩=>(hnU hwV.1).elim) measure_empty⟩)
   have i:∀w∈V,HasStrictDerivAt R (D.eval w/Q.eval w^2) w∧deriv R w≠0:=by
    intro w ⟨_,hnot⟩;have ch:Q.eval w≠0∧D.eval w≠0:=not_or.mp hnot
    have bp:HasStrictDerivAt R
     ((P.derivative.eval w*Q.eval w - P.eval w*Q.derivative.eval w)/Q.eval w^2) w:=by
     have h7:lU (fun x=>P.eval x) Set.univ:=(jR isOpen_univ).mpr P.differentiable.differentiableOn
     have h6:lU (fun x=>Q.eval x) Set.univ:=(jR isOpen_univ).mpr Q.differentiable.differentiableOn
     have h1:=(h7 w trivial).hasStrictDerivAt;have h2:=(h6 w trivial).hasStrictDerivAt
     have hx:deriv (fun x=>P.eval x) w=P.derivative.eval w:=(P.hasDerivAt w).deriv
     have hv:deriv (fun x=>Q.eval x) w=Q.derivative.eval w:=(Q.hasDerivAt w).deriv
     exact (hx▸h1:HasStrictDerivAt _ (P.derivative.eval w) w).div
      (hv▸h2:HasStrictDerivAt _ (Q.derivative.eval w) w) ch.1
    have hh:P.derivative.eval w*Q.eval w - P.eval w*Q.derivative.eval w=D.eval w:=by
     dsimp only[D];simp only[ry,lL]
    rw[hh] at bp;exact⟨bp,by rw[bp.hasDerivAt.deriv];exact og ch.2 (lg 2 ch.1)⟩
   have cM:∀w∈V,∃ ε>(0:ℝ),jE w ε⊆V∧InjOn R (jE w ε):=by
    intro w hw;obtain⟨bp,d1⟩:=i w hw
    let L:ℂ ≃L[ℂ] ℂ:=ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv R w) d1)
    have ew:HasStrictFDerivAt R (L:ℂ →L[ℂ] ℂ) w:=by
     rw[←bp.hasDerivAt.deriv] at bp
     exact bp.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun z=>by simp[L])
    let pR:=ew.toOpenPartialHomeomorph R;have eu:w∈pR.source:=ew.mem_toOpenPartialHomeomorph_source
    obtain⟨ε,hε,eU⟩:=jW.mp (eb.inter pR.open_source) w ⟨hw,eu⟩
    exact⟨ε,hε,fun z hz=>(eU hz).1,pR.injOn.mono fun z hz=>(eU hz).2⟩
   choose t g0 a1 c1 using fun w:V=>cM w.1 w.2
   obtain⟨ct,dP,e0⟩:=kL
    (fun w:V=>jE w.1 (t w)) (fun _=>j6)
   have f2:(⋃ w∈ct,jE w.1 (t w))=V:=by
    rw[e0];ext z;simp only[jT];constructor
    · rintro⟨w,hz⟩;exact a1 w hz
    · intro hz;exact⟨⟨z,hz⟩,jB (g0 ⟨z,hz⟩)⟩
   have _ :Countable ct:=dP.to_subtype
   let j:ℕ→Set ℂ:=fun n=>
    open Classical in
    if _ :Nonempty ct then
     let w:=((ob ct).choose n).1
     jE w.1 (t w)
    else ∅
   have ab:∀n,(∃w:V,j n=jE w.1 (t w))∨j n=∅:=fun n=>by
    classical
    dsimp only[j];split_ifs
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr rfl
   have eh:∀n,MeasurableSet (j n):=fun n=>
    (ab n).elim (fun⟨_,hw⟩=>hw▸nO) (fun h=>h▸MeasurableSet.empty)
   have a2:∀n,j n⊆V:=fun n=>(ab n).elim (fun⟨w,hw⟩=>hw▸a1 w) (fun h=>h▸Set.empty_subset _)
   have e2:∀n,InjOn R (j n):=fun n=>(ab n).elim (fun⟨w,hw⟩=>hw▸c1 w) (fun h=>h▸Set.injOn_empty R)
   have cX:⋃ n,j n=V:=by
    classical
    ext z;simp only[jT];constructor
    · rintro⟨n,hn⟩;exact a2 n hn
    · intro hz
      rw[←f2,ng] at hz;obtain⟨w,eT,hk⟩:=hz;have d1:Nonempty ct:=⟨⟨w,eT⟩⟩
      obtain⟨n,hn⟩:=(ob ct).choose_spec ⟨w,eT⟩;exact⟨n,by dsimp only[j];rw[kf d1,hn];exact hk⟩
   let e:ℕ→Set ℂ:=disjointed j;have ac:∀n,MeasurableSet (e n):=MeasurableSet.disjointed eh
   have b2:Pairwise (Function.onFun Disjoint e):=disjoint_disjointed j
   have df:⋃ n,e n=V:=by rw[iUnion_disjointed,cX]
   have l:∀n,e n⊆j n:=fun n=>disjointed_subset j n
   let o:ℂ→ENNReal:=fun c=>jH (1/(jO*(1+jL c)^2))
   have ak:∀n,MeasurableSet (R '' e n):=fun n=>by
    rcases ab n with ⟨w0,hi⟩ | hB0
    · have ev:e n⊆jE w0.1 (t w0):=hi▸l n
      have b1:∀U'⊆jE w0.1 (t w0),IsOpen U'→IsOpen (R '' U'):=fun U' h4 h5=>
       isOpen_iff_mem_nhds.mpr fun c hc=>by
        obtain⟨z,eR,rfl⟩:=hc;obtain⟨bp,g1⟩:=i z (a1 w0 (h4 eR))
        let Lz:ℂ ≃L[ℂ] ℂ:=ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv R z) g1)
        have ew:HasStrictFDerivAt R (Lz:ℂ →L[ℂ] ℂ) z:=by
         rw[←bp.hasDerivAt.deriv] at bp
         exact bp.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u=>by
          simp[Lz])
        rw[←ew.map_nhds_eq_of_equiv];exact Filter.image_mem_map (h5.mem_nhds eR)
      have ea:kd R (jE w0.1 (t w0)):=fun z hz=>
       (i z (a1 w0 hz)).1.hasDerivAt.differentiableAt.continuousAt.continuousWithinAt
      let dr:jE w0.1 (t w0)≃R '' jE w0.1 (t w0):=Equiv.Set.imageOfInjOn R (jE w0.1 (t w0)) (c1 w0)
      let eH:jE w0.1 (t w0)≃ₜ R '' jE w0.1 (t w0):=
       {
        toEquiv:=dr
        continuous_toFun:=continuous_induced_rng.mpr
         (qF.mp ea)
        continuous_invFun:=continuous_def.mpr fun W hW=>by
         obtain⟨W',h3,rfl⟩:=isOpen_induced_iff.mp hW
         refine isOpen_induced_iff.mpr
          ⟨R '' (jE w0.1 (t w0)∩W'),b1 _ inter_subset_left (j6.inter h3), ?_⟩
         ext ⟨c,hc⟩;simp only[mQ,Set.mem_image,mem_inter_iff]
         constructor
         · rintro⟨z,⟨er,hH⟩,rfl⟩
           have hr:(dr.symm ⟨R z,⟨z,er,rfl⟩⟩).1=z:=jF Subtype.val (dr.symm_apply_apply ⟨z,er⟩)
           change (dr.symm ⟨R z,⟨z,er,rfl⟩⟩).1∈W'
           rwa [hr]
         · intro ha
           let z:=dr.symm ⟨c,hc⟩;have ds:R z.1=c:=jF Subtype.val (dr.apply_symm_apply ⟨c,hc⟩)
           exact⟨z.1,⟨z.2,ha⟩,ds⟩}
      have ho:MeasurableEmbedding (Subtype.val∘eH:jE w0.1 (t w0)→ℂ):=
       (MeasurableEmbedding.subtype_coe
        (b1 _ Set.Subset.rfl j6).measurableSet).comp eH.measurableEmbedding
      have d2:(Subtype.val∘eH) '' (Subtype.val ⁻¹' e n)=R '' e n:=by
       ext c;simp only[Set.mem_image,Function.comp_apply,mQ,Subtype.exists];refine⟨?_, ?_⟩
       · rintro⟨z,er,es,ds⟩;exact⟨z,es,ds⟩
       · rintro⟨z,es,ds⟩;exact⟨z,ev es,es,ds⟩
      exact d2▸ho.measurableSet_image.mpr (measurable_subtype_coe (ac n))
    · have hA:e n=∅:=Set.subset_eq_empty (by simpa only[hB0] using l n) rfl
      rw[hA,Set.image_empty];exact MeasurableSet.empty
   have eM:∀n,(∫⁻ w in e n,jH
    (‖deriv R w‖^2/(jO*(1+jL (R w))^2)))=
    ∫⁻ c,(R '' e n).indicator o c:=fun n=>by
    have hq:∀w∈e n,HasFDerivWithinAt R (fderiv ℝ R w) (e n) w:=fun w hw=>
     (((i w (a2 n (l n hw))).1.hasDerivAt.differentiableAt.restrictScalars
      ℝ).hasFDerivAt).hasFDerivWithinAt
    have hb:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ac n) hq
     ((e2 n).mono (l n)) o
    rw[lintegral_indicator (ak n),hb];refine q5 (ac n) fun w hw=> ?_
    have he:=fm
     (i w (a2 n (l n hw))).1.hasDerivAt.differentiableAt
    rw[he,←lr (mj _)];congr 1;ring
   have cT:∀c:ℂ,(∑' n,(R '' e n).indicator o c)≤(d:ENNReal)*o c:=by
    intro c;let Pc:kn ℂ:=P - jK c*Q
    have e1:Pc≠0:=fun h0=>by
     have h8:P=jK c*Q:=jY.mp h0;apply hD
     simp[D,h8,Polynomial.derivative_mul,Polynomial.derivative_C];ring
    have ef:Pc.natDegree≤d:=(natDegree_sub_le _ _).trans
      (max_le hu ((natDegree_C_mul_le c Q).trans ht))
    let dj:Finset ℂ:=Pc.roots.toFinset
    have cp:dj.card≤d:=
     Multiset.toFinset_card_le Pc.roots |>.trans ((Polynomial.card_roots' Pc).trans ef)
    have c2:∀n,c∈R '' e n→∃w∈dj,w∈e n∧R w=c:=by
     rintro n ⟨w,dv,rfl⟩;have f3:Q.eval w≠0:=fun h0=>(a2 n (l n dv)).2 (Or.inl h0)
     have hf:Pc.eval w=0:=by simp[Pc,R,div_mul_cancel₀ _ f3]
     exact⟨w,mO.mpr ((qj e1).mpr hf),dv,rfl⟩
    classical
    let S:Finset ℕ:=dj.biUnion fun w=>if h:∃n,w∈e n then {h.choose} else ∅
    have ed:S.card≤d:=(Finset.card_biUnion_le.trans (by
     calc ∑ w∈dj,(if h:∃n,w∈e n then ({h.choose}:Finset ℕ) else ∅).card
           ≤∑ _w∈dj,1:=nQ fun w _=>by split_ifs<;>simp
          _ =dj.card:=by simp)).trans cp
    have eV:∀n,n∉S→(R '' e n).indicator o c=0:=fun n hn=>Set.indicator_of_notMem (fun hc=>by
      obtain⟨w,hl,dv,_⟩:=c2 n hc;have fb:∃m,w∈e m:=⟨n,dv⟩
      have g2:fb.choose=n:=by
       by_contra d1;exact Set.disjoint_left.mp (b2 d1) fb.choose_spec dv
      exact hn (Finset.mem_biUnion.mpr ⟨w,hl,by simp[dif_pos fb,g2]⟩)) _
    rw[tsum_eq_sum eV]
    calc ∑ n∈S,(R '' e n).indicator o c
          ≤∑ _n∈S,o c:=nQ fun n _=>Set.indicator_le_self _ _ c
         _ =(S.card:ENNReal)*o c:=by simp
         _ ≤(d:ENNReal)*o c:=by have hc:(S.card:ENNReal)≤(d:ENNReal):=Nat.cast_le.mpr ed;gcongr
   rw[bZ,←df,lintegral_iUnion ac b2];simp_rw[eM];have ez:Measurable o:=by dsimp[o];fun_prop
   rw[←lintegral_tsum fun n=>(ez.indicator (ak n)).aemeasurable]
   calc (∫⁻ c,∑' n,(R '' e n).indicator o c)
         ≤∫⁻ c,(d:ENNReal)*o c:=qO cT
        _ =(d:ENNReal)*∫⁻ c,o c:=po _ (by dsimp[o];fun_prop)
        _ ≤(d:ENNReal)*jH jO:=
         by have hp:=ek;gcongr
end P3B
section P3C1A
open MeasureTheory Topology
private def fo {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (c:ℂ):ay E s:=
 cE (fun _=>c) (kM c)
private lemma ec {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E] {r:ℝ} (hr:0<r) {U:Set E} (hU:IsOpen U)
 {F:ℂ × E→ℂ} {i:ℝ} (hδ:0< i)
 (hF:j7 F ({w:ℂ | |‖w‖ - r| < i}×ˢ U)):
 j7 (fun y=>∮ w in C(0,r),F (w,y)) U:=by
 have hV:IsOpen ({w:ℂ | |‖w‖ - r| < i}×ˢ U):=
  (isOpen_lt (continuous_abs.comp (continuous_norm.sub jD))
   jD).prod hU
 have ak:=b9 hV hF;intro d h;obtain⟨ε,hε,j⟩:=jW.mp hU d h
 have ab:∀w∈o1 (0:ℂ) r, |‖w‖ - r| < i:=fun w hw=>by
  simp[mem_sphere_zero_iff_norm.mp hw,hδ]
 let G:ℂ × E→ℂ:=fun p=>F (p.1,d+p.2)
 have e:∀p∈o1 (0:ℂ) r×ˢ jE (0:E) ε,(p.1,d+p.2)∈{w:ℂ | |‖w‖ - r| < i}×ˢ U:=fun p hp=>
  ⟨ab p.1 hp.1,j (by simpa[mem_ball_iff_norm] using jN.mp hp.2)⟩
 have t:∀p∈o1 (0:ℂ) r×ˢ jE (0:E) ε,HasFDerivAt (fun y=>G (p.1,y))
   ((fderiv ℂ F (p.1,d+p.2)).comp (ContinuousLinearMap.inr ℂ ℂ E)) p.2:=fun p hp=>
  (hF.differentiableAt (hV.mem_nhds (e p hp))).hasFDerivAt.comp p.2
   ((pL p.1 p.2).prodMk ((o7 p.2).const_add d))
 have ac:=bF hr (s:=ε) (F:=G)
  (hF.continuousOn.comp (kO.prodMk (jD.add lb)).continuousOn e)
  (fun w hw y hy=>(t (w,y) ⟨hw,hy⟩).differentiableAt.differentiableWithinAt)
  (((ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip (ContinuousLinearMap.inr ℂ ℂ
    E)).continuous.comp_continuousOn
   (ak.comp (kO.prodMk (jD.add lb)).continuousOn e)
   |>.congr fun p hp=>(t p hp).fderiv)
 have o:jV (fun z=>∮ w in C(0,r),G (w,z)) (d - d):=by
  rw[o9];exact ac.differentiableAt (se (jB hε))
 have l:jV (fun y:E=>y - d) d:=jX.sub_const d
 exact ((DifferentiableAt.comp (g:=fun z=>∮ w in C(0,r),G (w,z))
  (f:=fun y:E=>y - d) d o l).congr_of_eventuallyEq
  (kx fun y=>by
   dsimp only[Function.comp_def,G];simp)).differentiableWithinAt
private lemma e4 {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E] {U:Set (ℂ × E)} (hU:IsOpen U)
 {f:ℂ × E→ℂ} (hf:j7 f U):
 j7 (fun p=>deriv (fun w=>f (w,p.2)) p.1) U:=by
 intro d ab;obtain⟨R,hR,ak⟩:=jW.mp hU d ab;let e:=R/4;have hρ:0<e:=by positivity
 have bc:∀z:ℂ, |‖z‖ - e| <e/2→∀p∈jE d (e/2),(d.1+z,p.2)∈U:=by
  intro z hz p hp;apply ak;rw[ki,nd];have a1:‖z‖<3*e/2:=by linarith[(abs_lt.mp hz).2]
  have h:=ki.mp hp;rw[nd] at h;have hρ1:3*e/2<R:=by dsimp[e];linarith
  have hρ2:e<R:=by dsimp[e];linarith
  exact max_lt (by simpa[dist_eq_norm] using a1.trans hρ1)
   (((kW _ _).trans_lt h).trans (by dsimp[e];linarith))
 have hd:=ec (E:=ℂ × E) hρ (j6 (x:=d) (ε:=e/2))
  (F:=fun q:ℂ ×(ℂ × E)=>f (d.1+q.1,q.2.2)/(d.1+q.1 - q.2.1)^2)
  (mN hρ) fun q hq=>by
   have a2:d.1+q.1 - q.2.1≠0:=fun h0=>by
    have h1:‖q.1‖=‖q.2.1 - d.1‖:=by
     rw[show q.1=q.2.1 - d.1 by linear_combination h0]
    have i:=ki.mp hq.2;rw[nd] at i
    have h2:‖q.2.1 - d.1‖<e/2:=by simpa[dist_eq_norm] using (l7 _ _).trans_lt i
    have t: |‖q.1‖ - e| <e/2:=hq.1;have h3:e/2<‖q.1‖:=by linarith[(abs_lt.mp t).1]
    rw[h1] at h3;linarith
   have j:jV (fun q:ℂ ×(ℂ × E)=>f (d.1+q.1,q.2.2)) q:=
    (hf.differentiableAt (hU.mem_nhds (bc q.1 hq.1 q.2 hq.2))).comp q
     ((differentiableAt_fst.const_add d.1).prodMk (differentiableAt_snd.comp q mT))
   have t:jV (fun q:ℂ ×(ℂ × E)=>d.1+q.1) q:=differentiableAt_fst.const_add d.1
   have i:jV (fun q:ℂ ×(ℂ × E)=>q.2.1) q:=differentiableAt_fst.comp q mT
   have o:jV (fun q:ℂ ×(ℂ × E)=>(d.1+q.1 - q.2.1)^2) q:=(t.sub i).pow 2
   have l:jV (fun q:ℂ ×(ℂ × E)=>((d.1+q.1 - q.2.1)^2)⁻¹) q:=o.inv (lg 2 a2)
   exact ((j.mul l).differentiableWithinAt).congr
    (fun _ _=>(lD _ _).symm) (lD _ _).symm
 have bq:∀p∈jE d (e/2),deriv (fun w=>f (w,p.2)) p.1=(2*(jO:ℂ)*jA)⁻¹*
   ∮ z in C(0,e),f (d.1+z,p.2)/(d.1+z - p.1)^2:=fun p hp=>by
  have ac:nC d.1 e⊆jE d.1 (3*e/2):=mi (by linarith)
  have h:=ki.mp hp;rw[nd] at h
  have bp:j7 (fun w=>f (w,p.2)) (jE d.1 (3*e/2)):=
   fun w hw=>((hf.differentiableAt (hU.mem_nhds (ak (by
    rw[ki,nd]
    exact max_lt ((ki.mp hw).trans (by dsimp[e];linarith))
     (((kW _ _).trans_lt h).trans (by dsimp[e];linarith)))))).comp w
    (jX.prodMk (kV _))).differentiableWithinAt
  have hc:=oi
   j6 ac bp (ki.mpr (((l7 _ _).trans_lt h).trans (by linarith)))
  rw[←hc,kh];congr 1
  simp only[circleIntegral,circleMap,ok,kh,div_eq_inv_mul];congr 1;ext θ;simp[add_comm d.1]
 exact (((hd.differentiableAt (se (jB (mN hρ)))).const_mul _).congr_of_eventuallyEq
  (jU (se (jB (mN hρ)))
   fun p hp=>bq p hp)).differentiableWithinAt
private def eZ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (e:ℕ→ ay E s):ℕ→ ay E s
 | 0=>1
 | d+1=>cE (fun _=>((d+1:ℂ))⁻¹) (kM _)*
   ∑ i:Fin (d+1),cE (fun _=>(-1:ℂ)^i.1) (kM _)*eZ e (d - i.1)*e (i.1+1)
private lemma fE {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (e:ℕ→ ay E s) (y:jE (0:E) s):
 ∀d,af y (eZ e d)=cD (fun k=>af y (e k)) d
 | 0=>by simp[eZ,cD]
 | d+1=>by
   simp only[eZ,cD,kk,oe];congr 1;refine ks rfl fun i _=> ?_;rw[fE e y (d - i.1)];rfl
private lemma fF {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s:ℝ} (pk:ℕ→ ay E s) (m:ℕ) (ny:jE (0:E) s→ℕ)
 (l:∀y,Fin (ny y)→ℂ) (t:∀y,ny y=m)
 (ak:∀k y,(pk k).1 y=∑ j,l y j^k):
 ∃(P:kn (ay E s)) (z:ℂ × E→ℂ),P.Monic∧j7 z (Set.univ×ˢ jE 0 s)∧
  (∀w (y:jE (0:E) s),z (w,y.1)=(P.map (af y)).eval w)∧
  ∀y:jE (0:E) s,P.map (af y)=∏ j,(kH - jK (l y j)):=by
 let o:ℕ→ ay E s:=eZ pk
 have a1:∀d (y:jE (0:E) s),(o d).1 y=cD (fun k=>(pk k).1 y) d:=fun d y=>fE pk y d
 let P:kn (ay E s):=kH^m+∑ i:Fin m,jK (fo ((-1:ℂ)^(i.1+1))*o (i.1+1))*kH^(m - 1 - i.1)
 have b1:P.Monic:=monic_X_pow_add ((degree_sum_le _ _).trans_lt
  ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _=>
   (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by
     have:=i.2;omega)))))
 let z:ℂ × E→ℂ:=fun p=>p.1^m+∑ i:Fin m,(-1:ℂ)^(i.1+1)*aa (o (i.1+1)) p.2*p.1^(m - 1 - i.1)
 have bc:j7 z (Set.univ×ˢ jE 0 s):=fun p hp=>
  ((differentiableAt_fst.pow m).add (DifferentiableAt.fun_sum fun i _=>
   ((((o (i.1+1)).2.differentiableAt (se hp.2)).comp p mT).const_mul _).mul
    (differentiableAt_fst.pow _))).differentiableWithinAt
 have a2:∀w (y:jE (0:E) s),z (w,y.1)=(P.map (af y)).eval w:=fun w y=>by
  simp only[P,nn,Polynomial.map_pow,Polynomial.map_X,p5,k0,lJ,rx,Polynomial.eval_pow,eval_X,
   Polynomial.eval_finsetSum,lL,eval_C,z]
  refine jF (w^m+ ·) (ks rfl fun i _=> ?_)
  rw[kk,show af y (fo ((-1:ℂ)^(i.1+1)))=(-1:ℂ)^(i.1+1) from rfl,
   show af y (o (i.1+1))=aa (o (i.1+1)) y.1 by
    change (o (i.1+1)).1 y=_;rw[aa,kf y.2]]
 refine⟨P,z,b1,bc,a2,fun y=> ?_⟩
 have hd:(∏ j:Fin (ny y),(kH - jK (l y j))).natDegree=m:=by
  rw[nD _ _ fun _ _=>mv _];simp[t y]
 have bp:(∏ j:Fin (ny y),(kH - jK (l y j))).Monic:=pl _ _ fun _ _=>mv _
 ext k;simp only[P,nn,Polynomial.map_pow,Polynomial.map_X,p5,k0,lJ,Polynomial.coeff_add,coeff_X_pow,
  Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
 rcases lt_trichotomy k m with bq | rfl | hgt
 · rw[lF bq.ne,ok,qc ⟨m - 1 - k,by
    omega⟩
    (fun b _ hb=>qP _ (lF fun e=>hb (q9 (show b.1=m - 1 - k by have:=b.2;omega))))
    (fun h=>absurd (kD _) h),
    mC (show k=m - 1 - (m - 1 - k) by omega),lY]
   rw[kk,show af y (fo ((-1:ℂ)^(m - 1 - k+1)))=(-1:ℂ)^(m - 1 - k+1) from rfl,
    show af y (o (m - 1 - k+1))=(o (m - 1 - k+1)).1 y from rfl,
    a1,show (fun d=>(pk d).1 y)=fun d=>∑ j,l y j^d from funext fun d=>ak d y,
    gk (l y) _ (by rw[t y];omega),←kU,←pow_add,
    show (m - 1 - k+1)+(m - 1 - k+1)=2*(m - k) by omega,pow_mul,neg_one_sq,ri,la,
    show ny y - (m - 1 - k+1)=k by have:=t y;omega]
 · rw[mC rfl,pQ fun b _=>qP _ (lF (show k≠k - 1 - b.1 by
     omega)),nt,←hd,←Polynomial.leadingCoeff,bp.leadingCoeff]
 · rw[lF hgt.ne',pQ fun b _=>qP _ (lF (show k≠m - 1 - b.1 by
    omega)),nt,
    qD (hd.trans_lt hgt)]
private lemma g7 {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [
  ProperSpace E]
 {f Pf:ℂ × E→ℂ} {r s R S:ℝ} (hr:0<r) (hs:0<s) (ed:s<r/3)
 (hf:j7 f (jE 0 R×ˢ jE 0 S))
 (ch:∀w:ℂ, |‖w‖ - r| <s→∀y∈jE (0:E) s,(w,y)∈jE 0 R×ˢ jE 0 S∧f (w,y)≠0)
 (o:j7 Pf (Set.univ×ˢ jE 0 s))
 (ct:∀y∈jE (0:E) s,∀j∈o1 (0:ℂ) r,Pf (j,y)≠0) (c0:ℂ):
 j7 (fun p:ℂ × E=>c0*∮ j in C(0,r),(f (j,p.2)/Pf (j,p.2))/(j - p.1))
  (jE 0 r×ˢ jE 0 s):=fun p₀ ⟨hw0,hy0⟩=>by
 have hηx:∀j:ℂ,∃d:ℝ,j∈o1 (0:ℂ) r→0<d∧∀p∈jE j (2*d)×ˢ jE p₀.2 (2*d),p.2∈jE 0 s∧Pf p≠0:=fun j=>by
  by_cases hζ:j∈o1 (0:ℂ) r
  · obtain⟨d1,bZ,cX⟩:=jM.mp ((o.continuousOn.continuousAt
     ((isOpen_univ.prod j6).mem_nhds (x:=(j,p₀.2)) ⟨trivial,hy0⟩)).eventually_ne (ct p₀.2 hy0 j hζ))
    obtain⟨d2,eh,cT⟩:=jW.mp j6 p₀.2 hy0
    refine⟨min (d1/3) (d2/3),fun _=>⟨by positivity,fun p hp=> ?_⟩⟩
    have r1:2*min (d1/3) (d2/3)<d1:=by linarith[kb (d1/3) (d2/3)]
    have r2:2*min (d1/3) (d2/3)<d2:=by linarith[ke (d1/3) (d2/3)]
    exact⟨cT (ki.mpr ((ki.mp hp.2).trans r2)),cX (ki.mpr (by
      rw[nd];exact max_lt ((ki.mp hp.1).trans r1) ((ki.mp hp.2).trans r1)))⟩
  · exact⟨1,fun h=>(hζ h).elim⟩
 choose dP l using hηx
 obtain⟨H,ac,c1⟩:=(nE (0:ℂ) r).elim_nhds_subcover (fun j=>jE j (dP j))
  fun j hζ=>se (jB (l j hζ).1)
 have t:H.Nonempty:=by
   obtain⟨j,h1⟩:=jT.mp (c1 (show (r:ℂ)∈o1 0 r by simp[hr.le]));exact⟨j,(jT.mp h1).choose⟩
 let z:=min (H.inf' t dP) (min (s/2) ((r - ‖p₀.1‖)/3))
 have hη:0<z:=ot ((qJ t).mpr fun j hζ=>(l j (ac j hζ)).1)
  (ot (mN hs) (by linarith[jN.mp hw0]))
 have hW:=(ec hr (j6.prod j6) hη
  (F:=fun v:ℂ ×(ℂ × E)=>(f (v.1,v.2.2)/Pf (v.1,v.2.2))/(v.1 - v.2.1))
   fun u hu=>by
    have cp: |‖u.1‖ - r| <s:=hu.1.trans (by have :z≤s/2:=(ke _ _).trans (kb _ _);linarith)
    have ab:u.1≠0:=fun e=>by simp[e,abs_of_pos hr] at cp;linarith
    let us:ℂ:=((r/‖u.1‖:ℝ):ℂ)*u.1
    obtain⟨i,h1⟩:=jT.mp (c1 (show us∈o1 0 r by
      simp[us,norm_real,abs_of_pos hr,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ab)]))
    obtain⟨ak,bZ⟩:=jT.mp h1
    have cM:dist u.1 us= |‖u.1‖ - r| :=by
     rw[kc,show u.1 - us=(((‖u.1‖ - r)/‖u.1‖:ℝ):ℂ)*u.1 by
      dsimp[us];push_cast;field_simp[norm_ne_zero_iff.mpr ab],
      mw,mu,m4,abs_div,abs_norm,lS _ (norm_ne_zero_iff.mpr ab)]
    have hηd:z≤dP i:=(kb _ _).trans (rD dP ak)
    have b2:dist u.1 i<2*dP i:=(ni u.1 us i).trans_lt (by
      have h1: |‖u.1‖ - r| <z:=hu.1;have h2:=ki.mp bZ;rw[cM];linarith)
    obtain⟨bq,dj⟩:=(l i (ac i ak)).2 (p:=(u.1,u.2.2)) ⟨ki.mpr b2,jG (by
      linarith[hηd,(l i (ac i ak)).1]) hu.2.2⟩
    have b1:u.1 - u.2.1≠0:=fun e=>by
     have h0:z≤(r - ‖p₀.1‖)/3:=(ke _ _).trans (ke _ _)
     have h1:=(abs_lt.mp (show |‖u.1‖ - r| <z from hu.1)).1;rw[jY.mp e] at h1
     have h2:‖u.2.1 - p₀.1‖<z:=kg.mp hu.2.1;linarith[norm_sub_norm_le u.2.1 p₀.1]
    have pr:jV (fun v:ℂ ×(ℂ × E)=>(v.1,v.2.2)) u:=
     differentiableAt_fst.prodMk (differentiableAt_snd.comp u mT)
    have df:jV (fun v:ℂ ×(ℂ × E)=>f (v.1,v.2.2)) u:=(hf.differentiableAt ((j6.prod j6).mem_nhds (ch
      u.1 cp u.2.2 bq).1)).comp u pr
    have dr:jV (fun v:ℂ ×(ℂ × E)=>Pf (v.1,v.2.2)) u:=(o.differentiableAt ((isOpen_univ.prod
      j6).mem_nhds ⟨trivial,bq⟩)).comp u pr
    have ds:jV (fun v:ℂ ×(ℂ × E)=>v.1 - v.2.1) u:=differentiableAt_fst.sub (
      differentiableAt_fst.comp u mT)
    exact (((df.mul (dr.inv dj)).mul (ds.inv b1)).congr_of_eventuallyEq (kx fun _=>by
      simp only[lD];rfl)).differentiableWithinAt).const_mul c0
 exact (hW.differentiableAt ((j6.prod j6).mem_nhds ⟨jB hη,jB hη⟩)).differentiableWithinAt
private lemma gL {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [
  ProperSpace E]
 {f:ℂ × E→ℂ} {r s R S:ℝ} (hr:0<r) (hs:0<s)
 (e:j7 f (jE 0 R×ˢ jE 0 S))
 (d:∀w:ℂ, |‖w‖ - r| <s→∀y∈jE (0:E) s,(w,y)∈jE 0 R×ˢ jE 0 S∧f (w,y)≠0)
 (h:ℂ) (k:ℕ):
 j7 (fun y=>h*∮ w in C(0,r),w^k*(deriv (fun z=>f (z,y)) w/f (w,y)))
  (jE 0 s):=
 (ec hr j6 hs (F:=fun q:ℂ × E=>q.1^k*(deriv (fun z=>f (z,q.2)) q.1/f q)) fun p hp=>by
  have ha:=(j6.prod j6).mem_nhds (d p.1 hp.1 p.2 hp.2).1
  have h1:jV (fun q:ℂ × E=>q.1^k) p:=differentiableAt_fst.pow k;have hd:=e4 (j6.prod j6) e
  have h2:jV (fun q:ℂ × E=>deriv (fun z=>f (z,q.2)) q.1) p:=hd.differentiableAt ha
  have h3:jV f p:=e.differentiableAt ha
  exact ((h1.mul (h2.mul (h3.inv (d p.1 hp.1 p.2 hp.2).2))).congr_of_eventuallyEq (kx fun _=>by
    simp only[lD];rfl)).differentiableWithinAt).const_mul h
private lemma dB {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E] {R S:ℝ} (hR:0<R) (hS:0<S)
 {f:ℂ × E→ℂ} (hf:j7 f (jE (0:ℂ) R×ˢ jE (0:E) S))
 (e0:∃w∈jE (0:ℂ) R,f (w,0)≠0):
 ∃(r s:ℝ),0<r∧0<s∧r<R∧s<S∧∃(P:kn (ay E s)) (q:ℂ × E→ℂ),P.Monic∧
   (∀(y:jE (0:E) s) (w:ℂ),(P.map (af y)).eval w=0→‖w‖<r)∧
   j7 q (jE (0:ℂ) r×ˢ jE (0:E) s)∧
   (∀w∈jE (0:ℂ) r,∀y∈jE (0:E) s,q (w,y)≠0)∧
   (∀w∈jE (0:ℂ) r,∀(y:jE (0:E) s),f (w,y.1)=(P.map (af y)).eval w*q (w,y.1)):=by
 have cT:lU (fun w=>f (w,0)) (jE 0 R):=(jR j6).mpr fun w hw=>
   ((hf.differentiableAt ((j6.prod j6).mem_nhds ⟨hw,jB hS⟩)).comp w
    (jX.prodMk (kV 0))).differentiableWithinAt
 obtain⟨ab,fr,eh⟩:=jM.mp (mm.mp
  ((cT 0 (jB hR)).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0=>
   e0.choose_spec.2 (cT.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (mb 0 R).isPreconnected (jB hR) h0 e0.choose_spec.1)))
 let r:=min ab R/2;have hr:0<r:=by positivity
 have gf:r<R:=by dsimp[r];linarith[ke ab R]
 have ds:∀w∈o1 (0:ℂ) r,f (w,0)≠0:=fun w hw=>eh (jN.mpr (by rw[ko.mp hw];dsimp[r];linarith[kb ab R]))
   (by rintro rfl;exact hr.ne' (by simpa using (ko.mp hw).symm))
 have es:∀w:ℂ,∃d:ℝ,w∈o1 (0:ℂ) r→0<d∧d<min (r/3) ((R - r)/3)∧
  d<S∧∀p∈jE w (2*d)×ˢ jE (0:E) (2*d),f p≠0:=fun w=>by
  by_cases hw:w∈o1 (0:ℂ) r
  · obtain⟨η,hη,hb⟩:=jM.mp ((hf.continuousOn.continuousAt
     ((j6.prod j6).mem_nhds ⟨jN.mpr (by
      rwa [ko.mp hw]),
      jB hS⟩)).eventually_ne (ds w hw))
    let d:=min (η/3) (min (min (r/4) ((R - r)/4)) (S/2))
    refine⟨d,fun _=>⟨by
     positivity,lG ((ke _ _).trans (kb _ _))
     (ot (by linarith[kb (r/4) ((R - r)/4)]) (by linarith[ke (r/4) ((R - r)/4)])),
     lG ((ke _ _).trans (ke _ _)) (by linarith),fun p hp=>hb (ki.mpr ?_)⟩⟩
    have hdη:2*d<η:=by linarith[kb (η/3) (min (min (r/4) ((R - r)/4)) (S/2))]
    rw[nd];exact max_lt ((ki.mp hp.1).trans hdη) ((ki.mp hp.2).trans hdη)
  · exact⟨1,fun h=>(hw h).elim⟩
 choose dv bq using es
 obtain⟨G,cp,fb⟩:=(nE (0:ℂ) r).elim_nhds_subcover (fun w=>jE w (dv w))
  fun w hw=>se (jB (bq w hw).1)
 have t:G.Nonempty:=by
  obtain⟨w,dj⟩:=jT.mp (fb (show (r:ℂ)∈o1 0 r by simp[hr.le]))
  exact⟨w,(jT.mp dj).choose⟩
 let s:=G.inf' t dv;have hs:0<s:=(qJ t).mpr fun w hw=>(bq w (cp w hw)).1
 have bp:s<min (r/3) ((R - r)/3):=(rD dv t.choose_spec).trans_lt (bq _ (cp _ t.choose_spec)).2.1
 have dP:s<S:=(rD dv t.choose_spec).trans_lt (bq _ (cp _ t.choose_spec)).2.2.1
 have bZ:∀w:ℂ, |‖w‖ - r| <s→∀y∈jE (0:E) s,(w,y)∈jE (0:ℂ) R×ˢ jE (0:E) S∧f (w,y)≠0:=by
  intro w hw y hy;have dr:w≠0:=fun e=>by simp[e,abs_of_pos hr] at hw;linarith[(lt_min_iff.mp bp).1]
  let ws:ℂ:=((r/‖w‖:ℝ):ℂ)*w
  have gb:ws∈o1 (0:ℂ) r:=by
   simp[ws,norm_real,abs_of_pos hr,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr dr)]
  obtain⟨i,dj⟩:=jT.mp (fb gb);obtain⟨df,eb⟩:=jT.mp dj;have eT:s≤dv i:=rD dv df
  have eR:dist w ws= |‖w‖ - r| :=by
   rw[kc,show w - ws=(((‖w‖ - r)/‖w‖:ℝ):ℂ)*w by
    dsimp[ws];push_cast;field_simp[norm_ne_zero_iff.mpr dr],
    mw,mu,m4,abs_div,abs_norm,lS _ (norm_ne_zero_iff.mpr dr)]
  exact⟨⟨jN.mpr (by
   linarith[(abs_lt.mp hw).2,(lt_min_iff.mp bp).2]),jG dP.le hy⟩,
   (bq i (cp i df)).2.2.2 (p:=(w,y)) ⟨ki.mpr ((ni w ws i).trans_lt
    (by rw[eR];linarith[ki.mp eb,hw,eT])),
    jG (by linarith[eT,(bq i (cp i df)).1]) hy⟩⟩
 let r0:=r+s/2;have l:r<r0:=by dsimp[r0];linarith
 have eu:r0<R:=by dsimp[r0];linarith[(lt_min_iff.mp bp).2]
 have e2:∀y:jE (0:E) s,j7 (fun w=>f (w,y.1)) (jE 0 r0):=fun y w hw=>
  ((hf.differentiableAt ((j6.prod j6).mem_nhds
   ⟨jG eu.le hw,jG dP.le y.2⟩)).comp w
   (jX.prodMk (kV y.1))).differentiableWithinAt
 have eH:∀y:jE (0:E) s,∃(n:ℕ) (ρ:Fin n→ℂ) (u:ℂ→ℂ),(∀j,‖ρ j‖<r)∧j7 u (jE 0 r0)∧(∀w∈nC (0:ℂ) r,u w≠0)∧
  ∀w∈jE (0:ℂ) r0,f (w,y.1)=(∏ j,(w - ρ j))*u w:=fun y=>
  fC hr l (e2 y) fun w hw=>(bZ w (by simp[mem_sphere_zero_iff_norm.mp hw,hs]) y.1 y.2).2
 choose ny c1 uy cM a1 bc ak using eH
 let c0:ℂ:=(2*jO*jA)⁻¹;have ea:=gL hr hs hf bZ c0
 obtain⟨pk,o⟩:∃pk:ℕ→ ay E s,∀(k:ℕ) (y:jE (0:E) s),(pk k).1 y=∑ j:Fin (ny y),c1 y j^k:=
  ⟨fun k=>cE _ (ea k),fun k y=>
  g4 hr l (e2 y) (cM y) (a1 y) (bc y) (ak y) k⟩
 let y0:jE (0:E) s:=⟨0,jB hs⟩;let m:=ny y0
 have g0:∀y:jE (0:E) s,ny y=m:=fun y=>by
  have ez:∀n:ℕ,IsOpen {z:E | ∃hz:z∈jE 0 s,(pk 0).1 ⟨z,hz⟩=(n:ℂ)}:=fun n=>jW.mpr fun z ⟨hz,he⟩=>by
    obtain⟨d1,eb,b1⟩:=jW.mp j6 z hz
    obtain⟨d2,g2,b2⟩:=jM.mp (Metric.tendsto_nhds.mp ((pk 0).2.continuousOn.continuousAt (se hz)) (
      1/2) (by norm_num))
    refine⟨min d1 d2,ot eb g2,fun z' er=> ?_⟩
    have ac:=b1 (jG (kb _ _) er);have h1:=b2 (jG (ke _ _) er)
    have e1:∀u:jE (0:E) s,(pk 0).1 u=(ny u:ℂ):=fun u=>by simpa using o 0 u
    change dist (aa (pk 0) z') (aa (pk 0) z)<1/2 at h1
    rw[kc,aa,kf ac,aa,kf hz,e1 ⟨z',ac⟩,he,←ofReal_natCast,←ofReal_natCast,←ofReal_sub,mu,m4] at h1
    have :ny ⟨z',ac⟩=n:=kr fun hn=>by
     linarith[show (1:ℝ)≤ |(ny ⟨z',ac⟩:ℝ) - n| by
       exact_mod_cast qY (lo.mpr (show (ny ⟨z',ac⟩:ℤ)≠n by omega))]
    exact⟨ac,(e1 ⟨z',ac⟩).trans (by rw[this])⟩
  let S0:={z:E | ∃hz:z∈jE 0 s,(pk 0).1 ⟨z,hz⟩=(m:ℂ)}
  let S1:=⋃ n∈({m}ᶜ:Set ℕ),{z:E | ∃hz:z∈jE 0 s,(pk 0).1 ⟨z,hz⟩=(n:ℂ)};by_contra hne
  obtain⟨z,_,⟨hz,h0⟩,h1⟩:=(mb (0:E) s).isPreconnected S0 S1 (ez m)
   (isOpen_biUnion fun n _=>ez n)
   (fun z hz=>if h:ny ⟨z,hz⟩=m then Or.inl ⟨hz,by
    simpa[h] using o 0 ⟨z,hz⟩⟩
    else Or.inr (n2 h ⟨hz,by simpa using o 0 ⟨z,hz⟩⟩))
   ⟨0,y0.2,y0.2,by simpa[m] using o 0 y0⟩
   ⟨y.1,y.2,n2 hne ⟨y.2,by simpa using o 0 y⟩⟩
  obtain⟨n,g1,_,hn⟩:=ng.mp h1;exact g1 (pF (R:=ℂ) (hn.symm.trans h0))
 obtain⟨P,Pf,ha,eU,ch,a2⟩:=fF pk m ny c1 g0 o
 have ed:∀(y:jE (0:E) s) w,(P.map (af y)).eval w=0→‖w‖<r:=fun y w h0=>by
  rw[a2 y,eval_prod] at h0;obtain⟨j,_,hj⟩:=prod_eq_zero_iff.mp h0;have ew:w=c1 y j:=jY.mp (by
    simpa using hj);rw[ew];exact cM y j
 let q:ℂ × E→ℂ:=fun p=>c0*∮ ζ in C(0,r),(f (ζ,p.2)/Pf (ζ,p.2))/(ζ - p.1)
 have ev:∀w∈jE (0:ℂ) r,∀y:jE (0:E) s,q (w,y.1)=uy y w:=fun w hw y=>by
  have hc:=Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
   na hw ((a1 y).continuousOn.mono (mi l))
   fun z hz=>(a1 y).differentiableAt (se (jG l.le hz.1))
  rw[←hc,kh];dsimp only[q,c0];congr 1;refine mS hr.le fun ζ hζ=> ?_
  have fa:Pf (ζ,y.1)≠0:=fun h0=>(ko.mp hζ).not_lt (ed y ζ (ch ζ y▸h0))
  have hfζ:=ak y ζ (jN.mpr ((ko.mp hζ).trans_lt l))
  have eV:Pf (ζ,y.1)=∏ j,(ζ - c1 y j):=by
    rw[ch ζ y,a2 y,eval_prod];exact prod_congr rfl fun _ _=>by simp
  rw[eV] at fa;rw[eV,hfζ,mul_div_cancel_left₀ _ fa];simp only[kh,div_eq_inv_mul]
 have gj:j7 q (jE 0 r×ˢ jE 0 s):=g7 hr hs (lt_min_iff.mp bp).1 hf bZ eU
   (fun y hy ζ hζ h0=>(ko.mp hζ).not_lt (ed ⟨y,hy⟩ ζ (ch ζ ⟨y,hy⟩▸h0))) c0
 exact⟨r,s,hr,hs,gf,dP,P,q,ha,ed,gj,fun w hw y hy=>by rw[ev w hw ⟨y,hy⟩];exact bc ⟨y,hy⟩ w (kt hw),
  fun w hw y=>by rw[ev w hw y,a2 y,eval_prod];simp_rw[ry,eval_X,eval_C];exact ak y w (jG l.le hw)⟩
private lemma e5 {R:Type*} [CommRing R] [IsDomain R]
 {P Q:kn R}
 (l:IsCoprime (P.map (k5 R (nB R)))
  (Q.map (k5 R (nB R)))):
 ∃(Δ:R) (A B:kn R),Δ≠0∧A*P+B*Q=jK Δ:=by
 classical
 let K:=nB R;let i:=k5 R K;obtain⟨a,b,z⟩:=l
 let S:Finset K:=a.support.image a.coeff∪b.support.image b.coeff
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) S
 have ha:∀k,∃r:R,i d.1*a.coeff k=i r:=fun k=>by
  by_cases hk:k∈a.support
  · obtain⟨r,hr⟩:=hd _ (Finset.mem_union_left _ (qd _ hk));exact⟨r,by
      simpa[Algebra.smul_def] using hr.symm⟩
  · rw[Polynomial.notMem_support_iff.mp hk,lc];exact⟨0,(nK i).symm⟩
 have hb:∀k,∃r:R,i d.1*b.coeff k=i r:=fun k=>by
  by_cases hk:k∈b.support
  · obtain⟨r,hr⟩:=hd _ (Finset.mem_union_right _ (qd _ hk));exact⟨r,by
      simpa[Algebra.smul_def] using hr.symm⟩
  · rw[Polynomial.notMem_support_iff.mp hk,lc];exact⟨0,(nK i).symm⟩
 choose fa t using ha;choose fb o using hb
 let A:kn R:=∑ k∈a.support,Polynomial.monomial k (fa k)
 let B:kn R:=∑ k∈b.support,Polynomial.monomial k (fb k)
 have ac:A.map i=jK (i d.1)*a:=by
  ext k;simp only[A,p5,qf,Polynomial.finsetSum_coeff,
   Polynomial.coeff_monomial,Polynomial.coeff_C_mul]
  by_cases hk:k∈a.support
  · rw[qc k (fun j _ h=>lF h) (fun h=>(h hk).elim),mC rfl,t k]
  · rw[pQ fun j hj=>lF fun e=>hk (by
     rwa [←e]),
     Polynomial.notMem_support_iff.mp hk,lc]
 have ab:B.map i=jK (i d.1)*b:=by
  ext k;simp only[B,p5,qf,Polynomial.finsetSum_coeff,
   Polynomial.coeff_monomial,Polynomial.coeff_C_mul]
  by_cases hk:k∈b.support
  · rw[qc k (fun j _ h=>lF h) (fun h=>(h hk).elim),mC rfl,o k]
  · rw[pQ fun j hj=>lF fun e=>hk (by
     rwa [←e]),
     Polynomial.notMem_support_iff.mp hk,lc]
 refine⟨d.1,A,B,mem_nonZeroDivisors_iff_ne_zero.mp d.2,n6 i (IsFractionRing.injective R K) ?_⟩
 rw[nn,k0,k0,lJ,ac,ab,kU,kU,←pO,z,lY]
private lemma fS {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [FiniteDimensional ℂ E] [ProperSpace E] {s r:ℝ} (hs:0<s) (hr:0<r)
 (P Q:kn (ay E s)) (hP:P.Monic) (hQ:Q.Monic)
 (b2:∀(y:jE (0:E) s) (w:ℂ),(P.map (af y)).eval w=0→‖w‖<r)
 (c2:∀(y:jE (0:E) s) (w:ℂ),(Q.map (af y)).eval w=0→‖w‖<r):
 ∃(D Pu Pv:kn (ay E s)) (Δ:ay E s),D.Monic∧Pu.Monic∧Pv.Monic∧P=D*Pu∧Q=D*Pv∧Δ≠0∧
  ∀(y:jE (0:E) s) (w:ℂ),(Pu.map (af y)).eval w=0→(Pv.map (af y)).eval w=0→Δ.1 y=0:=by
 classical
 have _ :IsDomain (ay E s):=dA hs;let K:=nB (ay E s);let o:=k5 (ay E s) K
 have ab:kT o:=IsFractionRing.injective _ _;let PK:=P.map o;let QK:=Q.map o
 have bZ:PK.Monic:=hP.map o;have cM:QK.Monic:=hQ.map o;let g:=EuclideanDomain.gcd PK QK
 have c0:g≠0:=fun h=>bZ.ne_zero (zero_dvd_iff.mp (h▸EuclideanDomain.gcd_dvd_left PK QK))
 let c:=g.leadingCoeff;have a1:c≠0:=leadingCoeff_ne_zero.mpr c0;let DK:kn K:=jK c⁻¹*g
 have z:DK.Monic:=by
  rw[Polynomial.Monic,oN,qQ,kG a1]
 have d:g=jK c*DK:=by
  rw[←kU,←C_mul,mB a1,Polynomial.C_1,la]
 obtain⟨q1,ct⟩:=EuclideanDomain.gcd_dvd_left PK QK
 obtain⟨uK,j⟩:DK ∣ PK:=⟨jK c*q1,by rw[ct];change g*q1=_;rw[d];ring⟩
 obtain⟨q2,cp⟩:=EuclideanDomain.gcd_dvd_right PK QK
 obtain⟨vK,t⟩:DK ∣ QK:=⟨jK c*q2,by rw[cp];change g*q2=_;rw[d];ring⟩
 have ak:uK.Monic:=Polynomial.Monic.of_mul_monic_left z (show (DK*uK).Monic from j▸bZ)
 have ac:vK.Monic:=Polynomial.Monic.of_mul_monic_left z (show (DK*vK).Monic from t▸cM)
 obtain⟨D,cT,_,l,_⟩:=aX hs hr P
  (fun y w h=>(b2 y w h).le) DK z ⟨uK,j⟩
 obtain⟨Pu,b1,_,i,_⟩:=aX hs hr P
  (fun y w h=>(b2 y w h).le) uK ak ⟨DK,j.trans (lw _ _)⟩
 obtain⟨Pv,bq,_,e,_⟩:=aX hs hr Q
  (fun y w h=>(c2 y w h).le) vK ac ⟨DK,t.trans (lw _ _)⟩
 have bp:IsCoprime (Pu.map o) (Pv.map o):=by
  rw[i,e]
  refine⟨jK c⁻¹*EuclideanDomain.gcdA PK QK,jK c⁻¹*EuclideanDomain.gcdB PK QK,k1 z.ne_zero ?_⟩
  have c1:jK c*DK=PK*EuclideanDomain.gcdA PK QK+QK*EuclideanDomain.gcdB PK QK:=
   d.symm.trans (EuclideanDomain.gcd_eq_gcd_ab PK QK)
  have h1:jK c⁻¹*g=DK:=rfl
  calc DK*(jK c⁻¹*EuclideanDomain.gcdA PK QK*uK+jK c⁻¹*EuclideanDomain.gcdB PK QK*vK)
        =jK c⁻¹*(PK*EuclideanDomain.gcdA PK QK+QK*EuclideanDomain.gcdB PK QK):=by
         have e1:PK=DK*uK:=j;have e2:QK=DK*vK:=t;rw[e1,e2];ring
       _ =jK c⁻¹*(jK c*DK):=by rw[←c1]
       _ =DK*1:=by rw[←kU,←C_mul,kG a1,Polynomial.C_1,la,lY]
 obtain⟨Δ,A,B,hΔ,ch⟩:=e5 bp
 refine⟨D,Pu,Pv,Δ,cT,b1,bq,n6 o ab (by rw[k0,l,i,←j]),n6 o ab (by rw[k0,l,e,←t]),
  hΔ,fun y w hu hv=> ?_⟩
 have h:=jF (fun F:kn (ay E s)=>(F.map (af y)).eval w) ch
 have he:=jF (fun F:kn (ay E s)=>(F.map (af y)).eval w) ch
 simp only[nn,k0,lJ,rx,lL,eval_C,hu,hv,lc,nt] at he;exact he.symm
private def b7 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 {s d:ℝ} (h:d≤s):ay E s→+*ay E d where
 toFun a:=cE (aa a) (a.2.mono (jG h))
 map_one':=jP (funext fun y=>kf (jG h y.2))
 map_mul' a b:=jP (funext fun y=>show aa (a*b) y.1=aa a y.1*aa b y.1 by
   simp only[aa,kf (jG h y.2)];rfl)
 map_zero':=jP (funext fun y=>kf (jG h y.2))
 map_add' a b:=jP (funext fun y=>show aa (a+b) y.1=aa a y.1+aa b y.1 by
   simp only[aa,kf (jG h y.2)];rfl)
private def dd (S:Set (ℂ × ℂ)):Prop:=
 ∃(c:ℕ→ℂ) (d:ℕ→ℝ) (φ:ℕ→ℂ→ℂ),(∀n,0<d n∧j7 (φ n) (jE (c n) (d n)))∧
  S⊆⋃ n,(fun z=>(φ n z,z)) '' jE (c n) (d n)
private lemma cL {S:Set (ℂ × ℂ)} (d:S.Countable):dd S:=by
 rcases S.eq_empty_or_nonempty with rfl | hne
 · exact⟨fun _=>0,fun _=>1,fun _ _=>0,fun _=>⟨rF,kM 0⟩,Set.empty_subset _⟩
 · obtain⟨p,hp⟩:=d.exists_eq_range hne
   exact⟨fun n=>(p n).2,fun _=>1,fun n _=>(p n).1,fun _=>⟨rF,kM _⟩,
    fun x hx=>let ⟨n,hn⟩:=hp▸hx;jT.mpr ⟨n,(p n).2,jB rF,hn⟩⟩
private lemma dC {d:Type*} [Countable d] {S:d→Set (ℂ × ℂ)}
 (h:∀i,dd (S i)):dd (⋃ i,S i):=by
 rcases isEmpty_or_nonempty d with he | hne
 · simpa[iUnion_of_empty] using cL na
 · obtain⟨g,hg⟩:=ob d
   choose c l φ hp hs using fun k=>h (g k)
   let e:=Nat.unpair
   refine⟨fun m=>c (e m).1 (e m).2,fun m=>l (e m).1 (e m).2,fun m=>φ (e m).1 (e m).2,
    fun m=>hp (e m).1 (e m).2,iUnion_subset fun i x hx=> ?_⟩
   obtain⟨k,rfl⟩:=hg i;obtain⟨j,o⟩:=jT.mp (hs k hx)
   exact jT.mpr ⟨Nat.pair k j,by simpa[e,Nat.unpair_pair] using o⟩
private lemma fz {s:ℝ} (hs:0<s) (M:kn (ay ℂ s)) (hM:M.Monic):
 dd {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,(M.map (af ⟨p.2,hz⟩)).eval p.1=0}:=by
 suffices hL:∀(d:ℕ) {s r:ℝ} (hs:0<s) (hr:0<r) (M:kn (ay ℂ s)),
  M.Monic→ M.natDegree=d→(∀(z:jE (0:ℂ) s) t,(M.map (af z)).eval t=0→‖t‖≤r)→
  dd {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,(M.map (af ⟨p.2,hz⟩)).eval p.1=0} by
  let sk:ℕ→ℝ:=fun k=>(1 - ((k:ℝ)+2)⁻¹)*s
  have b2:∀k,0<sk k∧sk k<s:=fun k=>⟨rn (rO.mpr (inv_lt_one_of_one_lt₀ (by
    linarith[k.cast_nonneg (α:=ℝ)]))) hs,
    mul_lt_of_lt_one_left hs (by linarith[show (0:ℝ)<((k:ℝ)+2)⁻¹ by positivity])⟩
  have eV:dd (⋃ k,{p:ℂ × ℂ | ∃hz:p.2∈jE 0 (sk k),
   ((M.map (b7 (b2 k).2.le)).map (af ⟨p.2,hz⟩)).eval p.1=0}):=
   dC fun k=>by
    choose B hB using fun j:Fin M.natDegree=>(l6 (0:ℂ) (sk k)).exists_bound_of_continuousOn
     ((M.coeff j.1).2.continuousOn.mono (mi (b2 k).2))
    let rk:=1+∑ j:Fin M.natDegree,max (B j) 0
    refine hL _ (b2 k).1 (r:=rk) (nu rF (nN (sum_nonneg fun _ _=>kW _ _))) _ (hM.map _) rfl fun z t
      ht=> ?_
    by_contra hgt;push Not at hgt;have eu:1<‖t‖:=lG (nN (sum_nonneg fun _ _=>kW _ _)) hgt
    rw[p6,eval_map,oE,sum_range_succ,←Polynomial.leadingCoeff,hM.leadingCoeff,mL,la,←oq] at ht
    have hn:‖t‖^M.natDegree≤(∑ j:Fin M.natDegree,max (B j) 0)*‖t‖^(M.natDegree - 1):=by
     have he:t^M.natDegree= -(∑ j:Fin M.natDegree,aa (M.coeff j.1) z.1*t^j.1):=by
      simp only[RingHom.comp_apply,af,b7,cE,
       RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk] at ht;linear_combination ht
     calc ‖t‖^M.natDegree=‖-(∑ j:Fin M.natDegree,aa (M.coeff j.1) z.1*t^j.1)‖:=by rw[←he,pC]
          _ ≤∑ j:Fin M.natDegree,max (B j) 0*‖t‖^(M.natDegree - 1):=by
           rw[qp];refine (pI _ _).trans (nQ fun j _=> ?_);rw[mw,pC]
           exact mo ((hB j z.1 (kt z.2)).trans (l7 _ _))
            (pow_le_pow_right₀ eu.le (by have:=j.2;omega)) (by positivity) (kW _ _)
          _ =_:=by rw[←sum_mul]
    rcases Nat.eq_zero_or_pos M.natDegree with h0 | hdp
    · have hS:IsEmpty (Fin M.natDegree):=h0▸Fin.isEmpty
      rw[Finset.univ_eq_empty,sum_empty,nG,h0,qo] at hn;linarith
    · have df:‖t‖^M.natDegree=‖t‖*‖t‖^(M.natDegree - 1):=by
       conv_lhs=>rw[show M.natDegree=M.natDegree - 1+1 by omega,pow_succ']
      rw[df] at hn;linarith[le_of_mul_le_mul_right hn (pow_pos (m5.trans eu) _)]
  refine let ⟨c,δ,φ,hp,hs'⟩:=eV;⟨c,δ,φ,hp,fun⟨t,z⟩ ⟨hz,h0⟩=>hs' ?_⟩
  obtain⟨k,hk⟩:=oS (s/(s - ‖z‖))
  have eh:z∈jE (0:ℂ) (sk k):=jN.mpr (by
   have df:0<s - ‖z‖:=rO.mpr (jN.mp hz);have :s<((k:ℝ)+2)*(s - ‖z‖):=by linarith[(ox df).mp hk]
   have :((k:ℝ)+2)⁻¹*s<s - ‖z‖:=(inv_mul_lt_iff₀ (by positivity)).mpr this
   dsimp[sk];linarith)
  refine jT.mpr ⟨k,eh, ?_⟩
  rw[p6,show (af ⟨z,eh⟩).comp (b7 (b2 k).2.le)=af ⟨z,hz⟩ from mV fun a=>kf hz];exact h0
 intro d;induction d using Nat.strong_induction_on with
 | h d ih=>
   intro s r hs hr M hM a1 ch
   by_cases dr:d=0
   · exact cL (by
      rw[show {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,(M.map (af ⟨p.2,hz⟩)).eval p.1=0}=∅ by
       ext p;simp[Polynomial.eq_one_of_monic_natDegree_zero hM (a1.trans dr)]];exact na)
   classical
   have _ :IsDomain (ay ℂ s):=dA hs;have _ :CharZero (ay ℂ s):=g5 hs
   let K:=nB (ay ℂ s);let ι:=k5 (ay ℂ s) K
   have _ :CharZero K:=⟨fun a b h=>pF (R:=ay ℂ s)
    (IsFractionRing.injective (ay ℂ s) K (by simpa only[map_natCast] using h))⟩
   by_cases bc:Irreducible (M.map ι)
   · have hD:(M.map ι).derivative≠0:=fun h0=>by
      have hc:=jF (fun P:kn K=>P.coeff (d - 1)) h0
      have h5:(M.map ι).natDegree=d:=(hM.natDegree_map ι).trans a1
      rw[Polynomial.coeff_zero,pp,show d - 1+1=d by
       omega,
       ←h5,←Polynomial.leadingCoeff,(hM.map ι).leadingCoeff,la] at hc
      exact (Nat.cast_ne_zero (R:=K)).mpr (show (M.map ι).natDegree - 1+1≠0 by
        omega) (by push_cast;exact hc)
     have fa:IsCoprime (M.map ι) (M.derivative.map ι):=Polynomial.derivative_map M ι▸
      bc.coprime_iff_not_dvd.mpr fun hv=>(natDegree_derivative_lt
       (by rw[(hM.natDegree_map ι).trans a1];omega)).not_ge (natDegree_le_of_dvd hv hD)
     obtain⟨Δ,A,B,hΔ,ab⟩:=e5 fa
     have hZ:{z:ℂ | ∃hz:z∈jE 0 s,Δ.1 ⟨z,hz⟩=0}.Countable:=by
      obtain⟨ct,c2,h3⟩:∃ct∈jE (0:ℂ) s,aa Δ ct≠0:=by
       by_contra H;push Not at H;exact hΔ (jP (funext fun y=>by
         have:=H y.1 y.2;rwa [aa,kf y.2] at this))
      have ha:lU (aa Δ) (jE 0 s):=Δ.2.analyticOnNhd j6;let Z:={z:ℂ | ∃hz:z∈jE 0 s,Δ.1 ⟨z,hz⟩=0}
      have b1:∀z:Z,∃ ε>(0:ℝ),jE z.1 ε∩Z={z.1}:=fun⟨z,hz,h0⟩=>by
       obtain⟨ε,hε,h⟩:=jM.mp (mm.mp
        ((ha z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he=>
         h3 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (mb 0 s).isPreconnected hz he c2)))
       exact⟨ε,hε,Set.Subset.antisymm (fun w ⟨hw,cM,hw0⟩=>kr fun h4=>
        h hw h4 (by simpa[aa,cM] using hw0)) (Set.singleton_subset_iff.mpr ⟨jB hε,hz,h0⟩)⟩
      choose ε hε b1 using b1
      obtain⟨T,dv,ds⟩:=kL (fun z:Z=>jE z.1 (ε z)) fun _=>j6
      refine Set.Countable.mono (fun w hw=> ?_) (dv.image Subtype.val)
      have hm:w∈⋃ z∈T,jE z.1 (ε z):=ds▸jT.mpr ⟨⟨w,hw⟩,jB (hε ⟨w,hw⟩)⟩;obtain⟨z,hf,cM⟩:=ng.mp hm
      exact⟨z,hf,(mem_singleton_iff.mp (b1 z▸⟨cM,hw⟩)).symm⟩
     have hC:{p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,Δ.1 ⟨p.2,hz⟩=0∧(M.map (af ⟨p.2,hz⟩)).eval
       p.1=0}.Countable:=by
      have _ :Countable {z:ℂ | ∃hz:z∈jE 0 s,Δ.1 ⟨z,hz⟩=0}:=hZ.to_subtype
      refine (Set.countable_iUnion fun z:{z:ℂ | ∃hz:z∈jE 0 s,Δ.1 ⟨z,hz⟩=0}=>
       (((M.map (af ⟨z.1,z.2.choose⟩)).roots.toFinset.countable_toSet).image fun t=>(t,z.1))).mono
         ?_
      rintro⟨t,z⟩ ⟨hz,h1,h2⟩
      exact jT.mpr ⟨⟨z,hz,h1⟩,t,mO.mpr
       ((qj (hM.map _).ne_zero).mpr h2),rfl⟩
     let F:ℂ × ℂ→ℂ:=fun p=>∑ k∈kQ (d+1),aa (M.coeff k) p.2*p.1^k
     have d1:∀t (z:jE (0:ℂ) s),F (t,z.1)=(M.map (af z)).eval t:=fun t z=>by
      rw[eval_map,oE,a1];exact ks rfl fun k _=>by dsimp[af];rw[aa,kf z.2]
     have d2:∀p:ℂ × ℂ,p.2∈jE 0 s→ AnalyticAt ℂ F p:=fun p hp=>Finset.analyticAt_fun_sum _ fun k _=>
       (((M.coeff k).2.analyticOnNhd j6 p.2 hp).comp analyticAt_snd).mul (analyticAt_fst.pow k)
     let Sr:={p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,Δ.1 ⟨p.2,hz⟩≠0∧(M.map (af ⟨p.2,hz⟩)).eval p.1=0}
     have e2:∀p:Sr,∃(U:Set (ℂ × ℂ)) (δ:ℝ) (φ:ℂ→ℂ),IsOpen U∧p.1∈U∧0<δ∧j7 φ (jE p.1.2 δ)∧
      Sr∩U⊆(fun z=>(φ z,z)) '' jE p.1.2 δ:=by
      rintro⟨⟨o,l⟩,hz₀,hΔ0,hM0⟩
      have hI:(M.map (af ⟨l,hz₀⟩)).derivative.eval o≠0:=fun h0=>hΔ0 (by
       have:=jF (fun P:kn (ay ℂ s)=>(P.map (af ⟨l,hz₀⟩)).eval o) ab
       rw[lJ,eval_C,nn,k0,k0,←Polynomial.derivative_map,rx,lL,lL,hM0,h0,lc,lc,nt] at this;exact
         this.symm)
      have hh:HasStrictFDerivAt F (fderiv ℂ F (o,l)) (o,l):=(d2 (o,l) hz₀).hasStrictFDerivAt
      have hA:jZ (fun t=>F (t,l)) ((M.map (af ⟨l,hz₀⟩)).derivative.eval o) o:=by
       simpa[funext fun t=>d1 t ⟨l,hz₀⟩] using (M.map (af ⟨l,hz₀⟩)).hasDerivAt o
      let L:=fderiv ℂ F (o,l)
      have fr:L (1,0)≠0:=by
       have hg:jZ (fun t:ℂ=>(t,l)) ((1:ℂ),(0:ℂ)) o:=(m8 o).prodMk (qg o l)
       have hc:=(hh.hasFDerivAt.comp_hasDerivAt o hg).unique (show jZ (F∘fun t=>(t,l)) _ o from hA)
       exact hc▸hI
      have e1:∀{p:ℂ × ℂ},p.2∈jE 0 s→fderiv ℂ F p (1,0)≠0→
       ∃g:(ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),HasStrictFDerivAt (fun q:ℂ × ℂ=>(F q,q.2)) (g:(ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
         p:=
       fun{p} hp h1=>by
        have hj:=(d2 p hp).hasStrictFDerivAt
        let lp:(ℂ × ℂ) →L[ℂ] (ℂ × ℂ):=(fderiv ℂ F p).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
        have hi:kT lp:=fun u v h=>by
         have e0:(fderiv ℂ F p u,u.2)=(fderiv ℂ F p v,v.2):=h;have h2:u.2=v.2:=(Prod.mk.inj e0).2
         have e:fderiv ℂ F p u - fderiv ℂ F p v=0:=jY.mpr (Prod.mk.inj e0).1
         rw[←ml,show u - v=(u.1 - v.1)•((1:ℂ),(0:ℂ)) from mW (by
           simp) (by simp[h2]),map_smul,kh] at e
         exact mW (jY.mp ((m6.mp e).resolve_right h1)) h2
        let lm:(ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ):=lp.toLinearMap
        let g:(ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ):=(LinearEquiv.ofBijective lm ⟨hi,
          LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
        exact⟨g,hj.prodMk (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt⟩
      obtain⟨_,ak⟩:=e1 hz₀ fr;let e:=ak.toOpenPartialHomeomorph (fun p=>(F p,p.2))
      have dj:e (o,l)=(0,l):=mW ((d1 o ⟨l,hz₀⟩).trans hM0) rfl
      have cT:(0,l)∈e.target:=dj▸e.map_source ak.mem_toOpenPartialHomeomorph_source
      have cp:∀ᶠ p in 𝓝 (o,l),p.2∈jE 0 s∧fderiv ℂ F p (1,0)≠0:=by
       have hE:kp (fun p=>fderiv ℂ F p (1,0)) (o,l):=
        ((ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:ℂ))).continuous.continuousAt).comp
         (((d2 (o,l) hz₀).contDiffAt.of_le (qt:(2:WithTop ℕ∞)≤_)).continuousAt_fderiv (by norm_num))
       exact kI (kA ((isOpen_univ.prod j6).mem_nhds ⟨trivial,hz₀⟩) fun _ h=>h.2)
        (hE.eventually_ne fr)
      have bp:∀ᶠ q in 𝓝 ((0:ℂ),l),jV e.symm q:=by
       have ew:=kI (e.open_target.mem_nhds cT)
         ((e.continuousAt_symm cT).preimage_mem_nhds (by
          have es:e.symm (0,l)=(o,l):=by
            have:=e.left_inv ak.mem_toOpenPartialHomeomorph_source;rwa [dj] at this
          rw[es];exact kI (e.open_source.mem_nhds ak.mem_toOpenPartialHomeomorph_source) cp))
       refine kA ew fun q ⟨hqt,_,hqb,hqn⟩=> ?_
       obtain⟨g,bZ⟩:=e1 hqb hqn;have ho:(F (e.symm q),(e.symm q).2)=q:=e.right_inv hqt
       have dr:jV (bZ.localInverse _ g (e.symm q)) q:=by
        simpa only[ho] using bZ.to_localInverse.differentiableAt
       exact dr.congr_of_eventuallyEq (kA (kI
        ((e.continuousAt_symm hqt).preimage_mem_nhds bZ.eventually_left_inverse)
        (e.open_target.mem_nhds hqt)) fun r ⟨hl,ch⟩=>by
         have er:(F (e.symm r),(e.symm r).2)=r:=e.right_inv ch
         have eR:bZ.localInverse _ g (e.symm q) (F (e.symm r),(e.symm r).2)=e.symm r:=hl
         rw[er] at eR;exact eR.symm)
      obtain⟨δ,hδ,ef⟩:=jM.mp (kI (e.open_target.mem_nhds cT) bp)
      have eT:∀z∈jE l δ,(0,z)∈jE ((0:ℂ),l) δ:=fun z hz=>by
       simpa[Prod.dist_eq] using hz
      refine⟨e.source∩{p | e p∈jE ((0:ℂ),l) δ},δ,fun z=>(e.symm (0,z)).1,
       e.isOpen_inter_preimage j6,⟨ak.mem_toOpenPartialHomeomorph_source,dj▸jB hδ⟩,
       hδ,fun z hz=>(differentiableAt_fst.comp z ((ef (eT z hz)).2.comp z
        ((kV 0).prodMk jX))).differentiableWithinAt, ?_⟩
      rintro⟨t,z⟩ ⟨⟨hz,_,hMz⟩,hps,hx⟩;have eU:e (t,z)=(0,z):=mW ((d1 t ⟨z,hz⟩).trans hMz) rfl
      have ez:(0,z)∈jE ((0:ℂ),l) δ:=eU▸(hx:e (t,z)∈_)
      have hd:z∈jE l δ:=ki.mpr (lG (kW _ _) (by have:=ki.mp ez;rwa [nd] at this))
      have eH:=e.left_inv hps;rw[eU] at eH
      exact⟨z,hd,mW (show (e.symm (0,z)).1=t from jF Prod.fst eH) rfl⟩
     choose U δ φ hF hy hδ ed ev using e2
     obtain⟨T,dv,ds⟩:=kL U hF;have _ :Countable T:=dv.to_subtype
     have hG:dd (⋃ i:Option T,Option.elim i
      {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,Δ.1 ⟨p.2,hz⟩=0∧(M.map (af ⟨p.2,hz⟩)).eval p.1=0}
      fun q=>(fun z=>(φ q.1 z,z)) '' jE q.1.1.2 (δ q.1)):=
      dC fun i=>Option.casesOn i (cL hC) fun q=>
       ⟨fun _=>q.1.1.2,fun _=>δ q.1,fun _=>φ q.1,fun _=>⟨hδ q.1,ed q.1⟩,fun _ h=>jT.mpr ⟨0,h⟩⟩
     refine let ⟨c,d',g,hp,hs'⟩:=hG;⟨c,d',g,hp,fun p ⟨hz,h0⟩=>hs' ?_⟩
     by_cases hΔz:Δ.1 ⟨p.2,hz⟩=0
     · exact jT.mpr ⟨none,hz,hΔz,h0⟩
     · have cX:p∈Sr:=⟨hz,hΔz,h0⟩
       have hm:p∈⋃ q∈T,U q:=ds▸jT.mpr ⟨⟨p,cX⟩,hy ⟨p,cX⟩⟩;obtain⟨q,hq,hu⟩:=ng.mp hm
       exact jT.mpr ⟨some ⟨q,hq⟩,ev q ⟨cX,hu⟩⟩
   · have hH:(M.map ι).natDegree=d:=(hM.natDegree_map ι).trans a1
     rw[irreducible_iff] at bc;push Not at bc
     obtain⟨A,B,ab,h7,h6⟩:=bc (Polynomial.not_isUnit_of_natDegree_pos _ (by omega))
     have ea:A≠0:=fun h=>(hM.map ι).ne_zero (by simp[h] at ab;exact ab)
     have dP:B≠0:=fun h=>(hM.map ι).ne_zero (by simp[h] at ab;exact ab)
     have hV:0<A.natDegree:=natDegree_pos_iff_degree_pos.mpr
      (rI ea h7)
     have hT:0<B.natDegree:=natDegree_pos_iff_degree_pos.mpr
      (rI dP h6)
     have hP:A.natDegree+B.natDegree=d:=(natDegree_mul ea dP).symm.trans (ab▸hH)
     have lA:=leadingCoeff_ne_zero.mpr ea;have lB:=leadingCoeff_ne_zero.mpr dP
     let A1:=jK A.leadingCoeff⁻¹*A;let B1:=jK B.leadingCoeff⁻¹*B
     have h9:A1.Monic:=by rw[Polynomial.Monic,oN,qQ,kG lA]
     have h8:B1.Monic:=by rw[Polynomial.Monic,oN,qQ,kG lB]
     obtain⟨A0,c1,g0,gj,gf⟩:=aX hs hr M ch A1 h9
      ⟨jK A.leadingCoeff*B,by
        rw[ab];dsimp[A1];rw[show A*B=(jK A.leadingCoeff⁻¹*jK A.leadingCoeff)*(A*B) from by
         rw[←C_mul,kG lA,Polynomial.C_1,la]];ring⟩
     obtain⟨B0,c0,gb,f3,f2⟩:=aX hs hr M ch B1 h8
      ⟨jK B.leadingCoeff*A,by
        rw[ab];dsimp[B1];rw[show A*B=(jK B.leadingCoeff⁻¹*jK B.leadingCoeff)*(A*B) from by
         rw[←C_mul,kG lB,Polynomial.C_1,la]];ring⟩
     have fb:M=A0*B0:=n6 ι (IsFractionRing.injective _ _) (by
      have h1:(A0*B0).map ι=jK (A.leadingCoeff⁻¹*B.leadingCoeff⁻¹)*M.map ι:=by
       rw[k0,gj,f3,ab];dsimp[A1,B1];rw[C_mul];ring
      have eM:=jF Polynomial.leadingCoeff h1
      rw[((c1.mul c0).map ι).leadingCoeff,oN,qQ,(hM.map ι).leadingCoeff,lY] at eM
      rw[h1,←eM,Polynomial.C_1,la])
     have hK:A0.natDegree<d:=by rw[g0,natDegree_C_mul (pJ lA)];omega
     have hJ:B0.natDegree<d:=by rw[gb,natDegree_C_mul (pJ lB)];omega
     have hU:dd (⋃ b:Bool,if b then {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,(A0.map (af ⟨p.2,hz⟩)).eval p.1=0}
      else {p:ℂ × ℂ | ∃hz:p.2∈jE 0 s,(B0.map (af ⟨p.2,hz⟩)).eval p.1=0}):=
      dC fun b=>by cases b<;> [exact ih _ hJ hs hr B0 c0 rfl f2;exact ih _ hK hs hr A0 c1 rfl gf]
     refine let ⟨c,d',g,hp,hs'⟩:=hU;⟨c,d',g,hp,fun p ⟨hz,h0⟩=>hs' ?_⟩
     rw[fb,k0,lL] at h0
     exact (m6.mp h0).elim (fun h=>jT.mpr ⟨true,hz,h⟩) (fun h=>jT.mpr ⟨false,hz,h⟩)
private lemma fp {s:ℝ} (hs:0<s)
 (Pu:kn (ay (Fin 2→ℂ) s)) (g2:Pu.Monic)
 (Δ:ay (Fin 2→ℂ) s) (hΔ:Δ≠0):
 bw {z:C3 | ∃hy:(fun i:Fin 2=>z i.succ)∈jE (0:Fin 2→ℂ) s,
  Δ.1 ⟨_,hy⟩=0∧(Pu.map (af ⟨_,hy⟩)).eval (z 0)=0}:=by
 let _:=hs
 have bZ:∀{c:ℂ} {δ:ℝ},0<δ→∀{γ:ℂ→Fin 2→ℂ},j7 γ (jE c δ)→(∀u∈jE c δ,γ u∈jE 0 s)→
  bw {z:C3 | ∃u∈jE c δ,(fun i:Fin 2=>z i.succ)=γ u∧
   ∃hy:γ u∈jE 0 s,(Pu.map (af ⟨γ u,hy⟩)).eval (z 0)=0}:=by
  intro c δ hδ γ hγ ac
  have ak:∀u∈jE (0:ℂ) δ,c+u∈jE c δ:=fun u hu=>by
   rw[ki,kc,lO];exact jN.mp hu
  let sh:ay (Fin 2→ℂ) s→+*ay ℂ δ:=
   {
    toFun:=fun a=>cE (fun u=>aa a (γ (c+u)))
     (a.2.comp (hγ.comp (mY.const_add c).differentiableOn ak) fun u hu=>ac _ (ak u hu))
    map_one':=jP (funext fun u=>kf (ac _ (ak u.1 u.2)))
    map_mul':=fun a b=>jP (funext fun u=>show aa (a*b) _ =aa a _ *aa b _ by
      simp only[aa,kf (ac _ (ak u.1 u.2))];rfl)
    map_zero':=jP (funext fun u=>kf (ac _ (ak u.1 u.2)))
    map_add':=fun a b=>jP (funext fun u=>show aa (a+b) _ =aa a _ +aa b _ by
      simp only[aa,kf (ac _ (ak u.1 u.2))];rfl)}
  obtain⟨c',es,ψ,hψ,dr⟩:=fz hδ (Pu.map sh) (g2.map sh)
  have bq:∀{V:Set ℂ},IsOpen V→∀{g:ℂ→C3},j7 g V→bw (g '' V):=by
   intro V hV g hg;choose r hr bp using fun v:V=>jW.mp hV v.1 v.2
   obtain⟨T,c2,c1⟩:=kL (fun v:V=>jE v.1 (r v)) fun _=>j6;have _ :Countable T:=c2.to_subtype
   refine bz (T:=⋃ v:T,g '' jE v.1.1 (r v.1)) (fun z ⟨w,hwV,hwz⟩=> ?_)
    (b6 fun v=>eD (hr v.1) (hg.mono (bp v.1)))
   have hm:w∈⋃ v∈T,jE v.1 (r v):=c1▸jT.mpr ⟨⟨w,hwV⟩,jB (hr ⟨w,hwV⟩)⟩;obtain⟨v,e2,ez⟩:=ng.mp hm
   exact jT.mpr ⟨⟨v,e2⟩,w,ez,hwz⟩
  let cM:ℕ→ℂ→C3:=fun n v=>Fin.cases (ψ n v) (γ (c+v))
  refine bz (T:=⋃ n,cM n '' (jE (c' n) (es n)∩jE 0 δ)) ?_
   (b6 fun n=>bq (j6.inter j6) (differentiableOn_pi.mpr fun i=>
    Fin.cases (motive:=fun i=>j7 (fun v=>cM n v i) _) ((hψ n).2.mono inter_subset_left)
     (fun j=>((differentiable_apply j:Differentiable ℂ fun y:Fin 2→ℂ=>y j).comp_differentiableOn
      ((hγ.comp (mY.const_add c).differentiableOn ak).mono inter_subset_right))) i))
  rintro z ⟨u,hu,hzy,hy,h0⟩;have ch:u - c∈jE (0:ℂ) δ:=by rw[jN,←kc];exact ki.mp hu
  have eU:((Pu.map sh).map (af ⟨u - c,ch⟩)).eval (z 0)=0:=by
   have er:(af ⟨u - c,ch⟩).comp sh=af ⟨γ u,hy⟩:=mV fun a=>by
     change aa a (γ (c+(u - c)))=a.1 ⟨γ u,hy⟩;rw[lE];exact kf hy
   rw[p6,er];exact h0
  obtain⟨n,v,hv,e1⟩:=jT.mp (dr (a:=(z 0,u - c)) ⟨ch,eU⟩)
  rcases Prod.mk.inj e1 with ⟨h1,rfl⟩
  refine jT.mpr ⟨n,u - c,⟨hv,ch⟩,funext fun i=>Fin.cases (motive:=fun i=>cM n (u - c) i=z i) h1 (fun
    j=> ?_) i⟩
  show γ (c+(u - c)) j=z j.succ;rw[lE,←hzy]
 obtain⟨cT,c0,cp⟩:∃p∈jE (0:Fin 2→ℂ) s,aa Δ p≠0:=by
  by_contra H;push Not at H;exact hΔ (jP (funext fun y=>by have:=H y.1 y.2;rwa [aa,kf y.2] at this))
 let Z:Set C3:={z | ∃hy:(fun i:Fin 2=>z i.succ)∈jE (0:Fin 2→ℂ) s,
  Δ.1 ⟨_,hy⟩=0∧(Pu.map (af ⟨_,hy⟩)).eval (z 0)=0}
 have dP:∀d:jE (0:Fin 2→ℂ) s,∃ ε>(0:ℝ),bw {z∈Z | (fun i:Fin 2=>z i.succ)∈jE d.1 ε}:=fun d=>by
  by_cases h0:aa Δ d.1≠0
  · obtain⟨ε,hε,hn⟩:=jM.mp ((Δ.2.continuousOn.continuousAt (se d.2)).eventually_ne h0)
    exact⟨ε,hε,bz (fun z ⟨⟨hy,hz,_⟩,hb⟩=>(hn hb (show aa Δ _ =0 by
     simp only[aa,kf hy];exact hz)).elim)
     (gh na)⟩
  · push Not at h0
    let v:Fin 2→ℂ:=cT - d.1;have hv:v≠0:=lo.mpr fun e=>cp (e▸h0);let o:Fin 2:=if v 0≠0 then 0 else 1
    have ct:v o≠0:=by
     by_cases h:v 0≠0
     · simp[o,h]
     · push Not at h;simp only[o,h,ne_eq,not_true_eq_false,↓reduceIte]
       exact fun h1=>hv (funext fun i=>if hi:i=0 then hi▸h else (show i=1 by omega)▸h1)
    let l:Fin 2:=if v 0≠0 then 1 else 0;have eR:l≠o:=by by_cases h:v 0=0<;>simp[l,o,h]
    let u:Fin 2→ℂ:=Pi.single l 1;let R:=(s - ‖d.1‖)/(2*(‖v‖+1))
    have hR:0<R:=pN (rO.mpr (jN.mp d.2)) (by positivity)
    have ea:∀t∈jE (0:ℂ) R,∀w∈jE (0:ℂ) R,d.1+t•v+w•u∈jE (0:Fin 2→ℂ) s:=by
     intro t ht w hw;rw[jN] at ht hw ⊢
     have hk:‖u‖≤1:=(n9 l8).mpr fun i=>by by_cases h:i=l<;>simp[u,h]
     have h1:R*‖v‖+R*1<s - ‖d.1‖:=by
      have :R*(‖v‖+1)=(s - ‖d.1‖)/2:=by dsimp[R];field_simp
      linarith[rO.mpr (jN.mp d.2)]
     calc ‖d.1+t•v+w•u‖≤‖d.1‖+‖t‖*‖v‖+‖w‖*‖u‖:=by
           linarith[mq (d.1+t•v) (w•u),mq d.1 (t•v),nm t v,nm w u]
          _ ≤‖d.1‖+R*‖v‖+R*1:=by nlinarith[k3 v,k3 w]
          _ <s:=by linarith
    have dv:∃t∈jE (0:ℂ) R,aa Δ (d.1+t•v)≠0:=by
     by_contra H;push Not at H;let Ω:Set ℂ:={t | d.1+t•v∈jE 0 s}
     have hΩo:IsOpen Ω:=j6.preimage (jD.add (kK.smul jD))
     have hΩc:Convex ℝ Ω:=fun a ha b hb p q hp hq hpq=>show d.1+(p•a+q•b)•v∈jE 0 s by
      have :d.1+(p•a+q•b)•v=p•(d.1+a•v)+q•(d.1+b•v):=funext fun i=>by
        have e:d.1 i=(p:ℂ)*d.1 i+(q:ℂ)*d.1 i:=by
         rw[←add_mul,←ofReal_add,hpq,ofReal_one,la]
        simp only[nR,Pi.smul_apply,nF,kh];linear_combination e
      rw[this];exact (mb 0 s) ha hb hp hq hpq
     have eM:j7 (fun t:ℂ=>d.1+t•v) Ω:=((mY.smul_const v).const_add d.1).differentiableOn
     have hΔd:j7 (aa Δ) (jE 0 s):=Δ.2
     have ha:lU (aa Δ∘fun t:ℂ=>d.1+t•v) Ω:=(hΔd.comp eM (fun _ h=>h)).analyticOnNhd hΩo
     have h1:=ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected
      (show d.1+(0:ℂ)•v∈jE 0 s by simp[d.2])
      (jU (se (jB hR)) H)
      (show d.1+(1:ℂ)•v∈jE 0 s by simpa[v] using c0)
     dsimp only[Function.comp] at h1;simp only[n5,v,lE] at h1;exact cp h1
    have hΔd:j7 (aa Δ) (jE 0 s):=Δ.2
    have eH:j7 (fun p:ℂ × ℂ=>d.1+p.1•v+p.2•u) (jE 0 R×ˢ jE 0 R):=
     (((differentiable_fst.smul_const v).const_add d.1).add (differentiable_snd.smul_const
       u)).differentiableOn
    have eT:j7 (fun p:ℂ × ℂ=>aa Δ (d.1+p.1•v+p.2•u))
     (jE 0 R×ˢ jE 0 R):=hΔd.comp eH fun p hp=>ea p.1 hp.1 p.2 hp.2
    obtain⟨ρ,σ,hρ,hσ,df,cX,Q,q,gj,_,_,ds,g0⟩:=dB
     hR hR eT (let ⟨t,ht,hn⟩:=dv;⟨t,ht,by simpa using hn⟩)
    obtain⟨c,δ,φ,hφ,gf⟩:=fz hσ Q gj;let ε:=min (ρ*‖v o‖) (σ/(1+‖v l‖/‖v o‖))
    have hε:0<ε:=ot (rn hρ (lR.mpr ct)) (pN hσ (by positivity))
    let V:ℕ→Set ℂ:=fun n=>{w∈jE (c n) (δ n) | w∈jE 0 σ∧φ n w∈jE 0 ρ}
    have f3:∀n,IsOpen (V n):=fun n=>by
     refine jW.mpr fun w ⟨hw1,hw2,hw3⟩=> ?_
     obtain⟨d1,eb,b1⟩:=jM.mp (kI (se hw1) (se hw2))
     obtain⟨d2,fa,b2⟩:=jM.mp (((hφ n).2.continuousOn.continuousAt (se hw1)).eventually (se hw3))
     exact⟨min d1 d2,ot eb fa,fun w' bc=>⟨(b1 (jG (kb _ _) bc)).1,
      (b1 (jG (kb _ _) bc)).2,b2 (jG (ke _ _) bc)⟩⟩
    refine⟨ε,hε,bz (T:=⋃ n,{z:C3 | ∃w∈V n,(fun i:Fin 2=>z i.succ)=d.1+φ n w•v+w•u∧
     ∃hy:d.1+φ n w•v+w•u∈jE 0 s,(Pu.map (af ⟨_,hy⟩)).eval (z 0)=0}) ?_
     (b6 fun n=>by
      choose r hr bp using fun w:V n=>jW.mp (f3 n) w.1 w.2
      obtain⟨T,c2,c1⟩:=kL (fun w:V n=>jE w.1 (r w)) fun _=>j6;have _ :Countable T:=c2.to_subtype
      refine bz (T:=⋃ w:T,{z:C3 | ∃x∈jE w.1.1 (r w.1),(fun i:Fin 2=>z i.succ)=d.1+φ n x•v+x•u∧
       ∃hy:d.1+φ n x•v+x•u∈jE 0 s,(Pu.map (af ⟨_,hy⟩)).eval (z 0)=0})
       (fun z ⟨x,hxV,h1,h2⟩=>by
         have hm:x∈⋃ w∈T,jE w.1 (r w):=c1▸jT.mpr ⟨⟨x,hxV⟩,jB (hr ⟨x,hxV⟩)⟩;obtain⟨w,e0,ew⟩:=ng.mp
          hm;exact jT.mpr ⟨⟨w,e0⟩,x,ew,h1,h2⟩)
       (b6 fun w=>bZ (hr w.1)
        (((kM d.1).add (((hφ n).2.mono fun x hx=>(bp w.1 hx).1).smul_const v)).add
         (os.smul_const u))
        fun x hx=>ea _ (jG df.le (bp w.1 hx).2.2) _ (jG cX.le (bp w.1 hx).2.1)))⟩
    rintro z ⟨⟨hy,hΔz,hPz⟩,hyε⟩;let y:Fin 2→ℂ:=fun i=>z i.succ;let t:ℂ:=(y o - d.1 o)/v o
    let w:ℂ:=(y l - d.1 l) - t*v l
    have ab:y=d.1+t•v+w•u:=funext fun i=>by
     have :i=o∨i=l:=if hi:i=0 then by
       rw[hi];by_cases h:v 0=0<;>simp[o,l,h] else by
        rw[show i=1 by omega];by_cases h:v 0=0<;>simp[o,l,h]
     rcases this with rfl | rfl
     · simp[u,eR.symm,t,div_mul_cancel₀ _ ct]
     · simp[u,w]
    have fb:‖y o - d.1 o‖<ε:=(pe (y - d.1) o).trans_lt (kg.mp hyε)
    have eb:‖y l - d.1 l‖<ε:=(pe (y - d.1) l).trans_lt (kg.mp hyε)
    have htρ:t∈jE (0:ℂ) ρ:=jN.mpr (by
     rw[rb,ox (lR.mpr ct)];exact fb.trans_le (kb _ _))
    have hwσ:w∈jE (0:ℂ) σ:=jN.mpr (by
     have h1:‖w‖≤‖y l - d.1 l‖+‖y o - d.1 o‖*(‖v l‖/‖v o‖):=by
      simpa[w,t,norm_mul,norm_div,div_mul_eq_mul_div,←mul_div_assoc] using pa (y l - d.1 l) (t*v l)
     have h2:ε*(1+‖v l‖/‖v o‖)≤σ:=(pZ (by positivity)).mp (ke _ _)
     have :‖y l - d.1 l‖+‖y o - d.1 o‖*(‖v l‖/‖v o‖)<ε*(1+‖v l‖/‖v o‖):=by
      have :0≤‖v l‖/‖v o‖:=by positivity
      nlinarith
     linarith)
    have g1:(Q.map (af ⟨w,hwσ⟩)).eval t=0:=by
     have hf:=g0 t htρ ⟨w,hwσ⟩;rw[←ab,show aa Δ y=0 by rwa [aa,kf hy]] at hf
     exact (m6.mp hf.symm).resolve_right (ds t htρ w hwσ)
    obtain⟨n,w',bc,he⟩:=jT.mp (gf (a:=(t,w)) ⟨hwσ,g1⟩)
    rw[Prod.ext_iff] at he;dsimp at he;rcases he with ⟨eV,rfl⟩;rw[←eV] at htρ ab
    refine jT.mpr ⟨n,w,⟨bc,hwσ,htρ⟩,ab,ab▸hy, ?_⟩
    have :(⟨y,hy⟩:jE (0:Fin 2→ℂ) s)=⟨d.1+φ n w•v+w•u,ab▸hy⟩:=jP ab;rwa [←this]
 choose ε hε dj using dP
 obtain⟨Y,f2,fr⟩:=kL (fun y:jE (0:Fin 2→ℂ) s=>jE y.1 (ε y)) fun _=>j6
 have _ :Countable Y:=f2.to_subtype
 refine bz (T:=⋃ y:Y,{z∈Z | (fun i:Fin 2=>z i.succ)∈jE y.1.1 (ε y.1)})
  (fun z ⟨hy,h1,h2⟩=>by
    have hm:(fun i:Fin 2=>z i.succ)∈⋃ y∈Y,jE y.1 (ε y):=fr▸jT.mpr ⟨⟨_,hy⟩,jB (hε ⟨_,hy⟩)⟩;obtain⟨y,
     ev,eu⟩:=ng.mp hm;exact jT.mpr ⟨⟨y,ev⟩,⟨hy,h1,h2⟩,eu⟩)
  (b6 fun y=>dj y.1)
end P3C1A
section P3C2
open AlgebraicGeometry CategoryTheory ContDiff Manifold Topology TopologicalSpace
open OMA.S_mo_386664
private lemma cw:Subsingleton baseSpec.{u}:=⟨by
  have d:∀z:baseSpec.{u},z=basePoint.{u}:=fun z=>
   PrimeSpectrum.ext ((Submodule.eq_bot_iff z.asIdeal).mpr fun a ha=>kr fun e=>
     z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal ha
      ⟨⟨a,⟨a.down⁻¹⟩,l4 _ _ (mB fun h0=>e (l4 _ _ h0)),l4 _ _ (kG fun h0=>e (l4 _ _ h0))⟩,rfl⟩))
  exact fun x y=>(d x).trans (d y).symm⟩
private lemma bB {Y:Scheme.{u}} (y:baseSpec.{u}⟶Y)
 {U:Y.Opens} (h:y.base basePoint.{u}∈U):
 (⊤:baseSpec.{u}.Opens)≤y ⁻¹ᵁ U:=fun z _=>
 (@Subsingleton.elim _ cw z basePoint.{u}).symm▸h
private def fG {Y:Scheme.{u}} {π:Y⟶baseSpec.{u}}
 (U:Y.Opens) (y:mF π) (h:pointOf y∈U):Γ(Y,U)→+*ℂ:=
 ((ULift.ringEquiv (R:=ℂ)).toRingHom).comp
  (((lX (kq (jC ℂ))).hom.hom).comp
   (((baseSpec.{u}.presheaf.map (homOfLE (bB y.1 h)).op).hom).comp
    (y.1.app U).hom))
private lemma a0 {Y:Scheme.{u}} {π:Y⟶baseSpec.{u}}
 (U:Y.Opens) (f:Γ(Y,U)) (y:mF π) (h:pointOf y∈U):
 evalRegular U f y=fG U y h f:=by
 unfold evalRegular fG;rw[kf h];rfl
private lemma bT {Y:Scheme.{u}} {π:Y⟶baseSpec.{u}}
 {U V:Y.Opens} (d:V≤U) (f:Γ(Y,U)) (y:mF π) (h:pointOf y∈V):
 evalRegular V (Y.presheaf.map (homOfLE d).op f) y=evalRegular U f y:=by
 rw[a0 V _ y h,a0 U f y (d h)]
 have e:y.1.app U≫baseSpec.{u}.presheaf.map
  (homOfLE (bB y.1 (d h))).op=
  Y.presheaf.map (homOfLE d).op≫y.1.app V≫baseSpec.{u}.presheaf.map (homOfLE (bB y.1 h)).op:=by
  rw[y.1.naturality_assoc,←Functor.map_comp];rfl
 exact jF (fun g=>((lX (kq (jC ℂ))).hom g).down)
  (jF (fun k=>k f) e).symm
private lemma aE {Y:Scheme.{u}} {π:Y⟶baseSpec.{u}}
 (U:Y.Opens) (f:Γ(Y,U)) (y:mF π) (hU:pointOf y∈U):
 evalRegular U f y≠0↔pointOf y∈Y.basicOpen f:=by
 have l:y.1 ⁻¹ᵁ Y.basicOpen f=baseSpec.{u}.basicOpen (y.1.app U f):=y.1.preimage_basicOpen f
 have o:pointOf y∈Y.basicOpen f↔basePoint.{u}∈baseSpec.{u}.basicOpen (y.1.app U f):=
  Iff.of_eq (jF (fun W:baseSpec.{u}.Opens=>basePoint.{u}∈W) l)
 rw[o]
 let d:Γ(baseSpec.{u},⊤):=baseSpec.{u}.presheaf.map (homOfLE (bB y.1 hU)).op (y.1.app U f)
 have j:basePoint.{u}∈baseSpec.{u}.basicOpen d↔
  basePoint.{u}∈baseSpec.{u}.basicOpen (y.1.app U f):=by
  rw[Scheme.basicOpen_res];exact⟨fun h=>h.2,fun h=>⟨trivial,h⟩⟩
 rw[←j];let c:jC ℂ:=(lX (kq (jC ℂ))).hom d
 have ab:evalRegular U f y=c.down:=by
  unfold evalRegular;rw[kf hU]
 have e:d=(lX (kq (jC ℂ))).inv c:=by
  change d=((lX (kq (jC ℂ))).hom≫(lX (kq (jC ℂ))).inv) d;rw[Iso.hom_inv_id];rfl
 rw[ab]
 constructor
 · intro hc
   have hu:IsUnit d:=by
    rw[e]
    exact RingHom.isUnit_map (lX (kq (jC ℂ))).inv.hom
     ⟨⟨c,⟨c.down⁻¹⟩,l4 _ _ (mB hc),l4 _ _ (kG hc)⟩,rfl⟩
   have i:baseSpec.{u}.basicOpen d=⊤:=RingedSpace.basicOpen_of_isUnit baseSpec.{u}.toRingedSpace hu
   exact i.symm▸trivial
 · intro t ac
   have z:d=0:=by
    rw[e,show c=0 from l4 _ _ ac];exact nK (lX (kq (jC ℂ))).inv.hom
   rw[z,Scheme.basicOpen_zero] at t;exact t
private structure al (isLat:(Fin 3→ℂ)→Prop) where
 rad:(Fin 3→ℂ)→ℝ
 rp:∀z,0<rad z
 u:(Fin 3→ℂ)→(Fin 3→ℂ)→ℂ
 v:(Fin 3→ℂ)→(Fin 3→ℂ)→ℂ
 uh:∀z,j7 (u z) (jE z (rad z))
 vh:∀z,j7 (v z) (jE z (rad z))
 vz:∀z,∃w∈jE z (rad z),v z w≠0
 cp:∀z₁ z₂ w,w∈jE z₁ (rad z₁)→w∈jE z₂ (rad z₂)→u z₁ w*v z₂ w=u z₂ w*v z₁ w
 pd:∀z w γ,isLat γ→w∈jE z (rad z)→∀z',w+γ∈jE z' (rad z')→u z' (w+γ)*v z w=u z w*v z' (w+γ)
 nc:∃z₀ w₁ w₂,w₁∈jE z₀ (rad z₀)∧w₂∈jE z₀ (rad z₀)∧
  v z₀ w₁≠0∧v z₀ w₂≠0∧u z₀ w₁/v z₀ w₁≠u z₀ w₂/v z₀ w₂
private lemma a7 {c:Fin 3→ℂ} {r:ℝ} {f:(Fin 3→ℂ)→ℂ}
 (hf:j7 f (jE c r)) (bc:∃p∈jE c r,f p≠0)
 {z:Fin 3→ℂ} {ε:ℝ} (hε:0<ε) (hz:z∈jE c r):
 ∃w∈jE z ε,f w≠0:=by
 by_contra hall;push Not at hall;obtain⟨p,hp,bq⟩:=bc
 suffices h:∀w∈jE c r,f w=0 from bq (h p hp)
 have bp:(jE z ε∩jE c r).Nonempty:=⟨z,jB hε,hz⟩;obtain⟨d,o,j⟩:=bp;intro i l
 let e:ℂ→Fin 3→ℂ:=fun t=>d+t•(i - d);have ak:lV e:=jD.add (kK.smul jD);let Ω:Set ℂ:=e ⁻¹' jE c r
 have hΩ:IsOpen Ω:=j6.preimage ak
 have ac:Convex ℝ Ω:=fun t₁ ht₁ t₂ ht₂ a b ha hb hab=>by
  change e (a•t₁+b•t₂)∈jE c r
  have a1:e (a•t₁+b•t₂)=a•e t₁+b•e t₂:=by
   dsimp only[e];have h1:a•d+b•d=d:=by rw[←oz,hab,n5]
   have bZ:(a•t₁)•(i - d)=a•(t₁•(i - d)):=by
    rw[nF,pE,←nj]
   have b2:(b•t₂)•(i - d)=b•(t₂•(i - d)):=by
    rw[nF,pE,←nj]
   rw[oz,bZ,b2,qe,qe]
   nth_rw 1 [←h1];abel
  rw[a1];exact (mb c r) ht₁ ht₂ ha hb hab
 have h0Ω:(0:ℂ)∈Ω:=by simpa[Ω,e] using j
 have h1Ω:(1:ℂ)∈Ω:=by simpa[Ω,e] using l
 have a2:lU (f∘e) Ω:=(jR hΩ).mpr fun t ht=>((hf.differentiableAt (se ht)).comp t
    ((jX.smul_const (i - d)).const_add d)).differentiableWithinAt
 have b1:f∘e =ᶠ[𝓝 (0:ℂ)] (0:ℂ→ℂ):=by
  have cp:(0:ℂ)∈e ⁻¹' (jE z ε∩jE c r):=by
   change e 0∈jE z ε∩jE c r;simpa[e] using And.intro o j
  filter_upwards [((j6.inter j6).preimage ak).mem_nhds cp] with t ht
  exact hall (e t) ht.1
 have ab:Set.EqOn (f∘e) 0 Ω:=
  AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero a2 ac.isPreconnected h0Ω b1
 have ch:f (d+(1:ℂ)•(i - d))=0:=ab h1Ω
 rwa [n5,lE] at ch
private lemma fH {c2:(Fin 3→ℂ)→Prop}
 (bp:(Fin 3→ℂ)→ℂ) (Ω₀:Set (Fin 3→ℂ)) (hΩ₀:IsOpen Ω₀)
 (h0Ω₀:(0:Fin 3→ℂ)∈Ω₀) (c0:j7 bp Ω₀)
 (cX:∀x γ,c2 γ→bp (x+γ)=bp x)
 (df:fderiv ℂ bp 0≠0)
 (eh:∀z:Fin 3→ℂ,∃r>(0:ℝ),∃u v:(Fin 3→ℂ)→ℂ,j7 u (jE z r)∧j7 v (jE z r)∧(∃w∈jE z r,v w≠0)∧
  (∀w∈jE z r,v w≠0→w∈Ω₀∧u w=v w*bp w)):
 Nonempty (al c2):=by
 choose rad er uf vf ds ab b2 bZ using eh
 let z0:Fin 3→ℂ:=0
 have ea:∀h i w,w∈jE h (rad h)→w∈jE i (rad i)→uf h w*vf i w=uf i w*vf h w:=by
  intro h i w j cM
  have dj:kp (fun x=>uf h x*vf i x - uf i x*vf h x) w:=
   (((ds h).continuousOn.continuousAt (se j)).mul
    ((ab i).continuousOn.continuousAt (se cM))).sub
   (((ds i).continuousOn.continuousAt (se cM)).mul
    ((ab h).continuousOn.continuousAt (se j)))
  by_contra hne
  obtain⟨ε,hε,d⟩:=jM.mp (kI
   ((j6.inter j6).mem_nhds ⟨j,cM⟩)
   (dj.preimage_mem_nhds (k6.mem_nhds (lo.mpr hne))))
  obtain⟨b1,o,ch⟩:=a7 (ab h) (b2 h) hε j
  have cp:kp (vf h) b1:=(ab h).continuousOn.continuousAt (se (d o).1.1)
  obtain⟨δ,hδ,t⟩:=jM.mp (kI
   (se o) (cp.preimage_mem_nhds (k6.mem_nhds ch)))
  obtain⟨e,a2,ed⟩:=a7 (ab i) (b2 i) hδ (d o).1.2;have hx₂ε:e∈jE w ε:=(t a2).1
  have ez:=(bZ h e (d hx₂ε).1.1 (t a2).2).2;have ef:=(bZ i e (d hx₂ε).1.2 ed).2
  exact (d hx₂ε).2 (jY.mpr (by linear_combination vf i e*ez - vf h e*ef))
 have e2:∀z w γ,c2 γ→w∈jE z (rad z)→∀z',w+γ∈jE z' (rad z')→uf z' (w+γ)*vf z w=uf z w*vf z' (w+γ):=by
  intro z w γ hγ hw z' eu
  have ev:kp (fun x:Fin 3→ℂ=>x+γ) w:=(kK.add jD).continuousAt
  have e1:kp (fun x=>uf z' (x+γ)) w:=ContinuousAt.comp (f:=fun x=>x+γ)
    ((ds z').continuousOn.continuousAt (se eu)) ev
  have e0:kp (fun x=>vf z' (x+γ)) w:=ContinuousAt.comp (f:=fun x=>x+γ)
    ((ab z').continuousOn.continuousAt (se eu)) ev
  have dj:kp
   (fun x=>uf z' (x+γ)*vf z x - uf z x*vf z' (x+γ)) w:=
   (e1.mul ((ab z).continuousOn.continuousAt (se hw))).sub
    (((ds z).continuousOn.continuousAt (se hw)).mul e0)
  by_contra hne
  have ew:{x:Fin 3→ℂ | x+γ∈jE z' (rad z')}∈𝓝 w:=ev.preimage_mem_nhds (se eu)
  obtain⟨ε,hε,d⟩:=jM.mp (kI
   (kI (se hw) ew)
   (dj.preimage_mem_nhds (k6.mem_nhds (lo.mpr hne))))
  obtain⟨b1,o,ch⟩:=a7 (ab z) (b2 z) hε hw
  have cp:kp (vf z) b1:=(ab z).continuousOn.continuousAt (se (d o).1.1)
  obtain⟨δ,hδ,t⟩:=jM.mp (kI
   (se o) (cp.preimage_mem_nhds (k6.mem_nhds ch)))
  obtain⟨dr,es,eb⟩:=a7 (ab z') (b2 z') hδ (d o).1.2;let e:Fin 3→ℂ:=dr - γ
  have a2:e∈jE b1 δ:=by
   have hd:dist e b1=dist dr (b1+γ):=by
    rw[kc,kc];congr 1;dsimp only[e];abel
   rw[ki,hd];exact ki.mp es
  have eH:e+γ=dr:=ns dr γ;have hx₂ε:e∈jE w ε:=(t a2).1;have d1:e∈jE z (rad z):=(d hx₂ε).1.1
  have dv:e+γ∈jE z' (rad z'):=(d hx₂ε).1.2;have ez:=(bZ z e d1 (t a2).2).2
  have ef:=(bZ z' (e+γ) dv (eH.symm▸eb)).2;rw[cX e γ hγ] at ef
  exact (d hx₂ε).2 (jY.mpr
   (by linear_combination vf z e*ef - vf z' (e+γ)*ez))
 have cT:∃z₀ l w₂,l∈jE z₀ (rad z₀)∧w₂∈jE z₀ (rad z₀)∧
  vf z₀ l≠0∧vf z₀ w₂≠0∧uf z₀ l/vf z₀ l≠uf z₀ w₂/vf z₀ w₂:=by
  obtain⟨l,j,a1⟩:=b2 z0;by_contra hall;push Not at hall;let c:ℂ:=uf z0 l/vf z0 l
  have bc:∀w∈jE z0 (rad z0),uf z0 w=c*vf z0 w:=fun w hw=>by
   by_cases dP:vf z0 w≠0
   · exact (rA dP).mp (hall z0 w l hw j dP a1)
   · have hc:kp (fun x=>uf z0 x - c*vf z0 x) w:=
      ((ds z0).continuousOn.continuousAt (se hw)).sub
       (k4.mul ((ab z0).continuousOn.continuousAt (se hw)))
     by_contra hne
     obtain⟨ε,hε,d⟩:=jM.mp (kI
      (se hw)
      (hc.preimage_mem_nhds (k6.mem_nhds (lo.mpr hne))))
     obtain⟨x,hx,d2⟩:=a7 (ab z0) ⟨l,j,a1⟩ hε hw
     exact (d hx).2 (jY.mpr
      ((rA d2).mp (hall z0 x l (d hx).1 j d2 a1)))
  have ct:bp =ᶠ[𝓝 z0] fun _=>c:=by
   filter_upwards [se (jB (er z0)),hΩ₀.mem_nhds h0Ω₀] with w hwB hwU
   by_cases dP:vf z0 w≠0
   · exact k1 dP (by linear_combination (bc w hwB) - (bZ z0 w hwB dP).2)
   · have hc:kp bp w:=c0.continuousOn.continuousAt (hΩ₀.mem_nhds hwU)
     by_contra hne
     obtain⟨ε,hε,d⟩:=jM.mp (kI
      (se hwB)
      (hc.preimage_mem_nhds (k6.mem_nhds hne)))
     obtain⟨x,hx,d2⟩:=a7 (ab z0) ⟨l,j,a1⟩ hε hwB
     exact (d hx).2 (k1 d2
      (by linear_combination (bc x (d hx).1) - (bZ z0 x (d hx).1 d2).2))
  exact df ((pL c z0).congr_of_eventuallyEq ct).fderiv
 exact⟨⟨rad,er,uf,vf,ds,ab,b2,ea,e2,cT⟩⟩
private theorem c5 {n m:ℕ}
 {X:Type u} [TopologicalSpace X] [ChartedSpace (j8 m) X]
 [IsManifold (j9 m) ω X]
 {φ:X→ComplexUnitBall n} {p:ComplexUnitBall n}
 {T:Type u} [TopologicalSpace T] [ChartedSpace (j8 3) T]
 [IsManifold (j9 3) ω T]
 {dv:(Fin 3→ℂ)→Prop} (q:(Fin 3→ℂ)→T)
 (ea:kC q)
 (eU:∀z γ,dv γ→q (z+γ)=q z)
 (bq:ContMDiff (j9 3) (j9 3) ω
  (fun z:j8 3=>q (kR z)))
 (eb:∀z:j8 3,kC
  (mfderiv (j9 3) (j9 3) (fun w:j8 3=>q (kR w)) z))
 (hg:IsBiholomorphicToFiber m 3 φ p T)
 (h9:IsAlgebraicFiber m φ p):
 Nonempty (al dv):=by
 obtain⟨d,M,tM,_,_,cM,mM,hh,Y,π,_,_,h8⟩:=h9;obtain⟨eT,ct,er⟩:=hg;obtain⟨eM,c0,es⟩:=hh
 obtain⟨α,o,c2⟩:=h8;let β:T≃ M:=eT.trans eM.symm
 have hβ_holo:ContMDiff (j9 3) (j9 d) ω β:=fun x=>by
  obtain⟨U,hU,hq,r,cp,dj⟩:=es (eT x)
  have ac:ContMDiffAt (j9 3) (j9 d) ω (fun z=>r (eT z).1) x:=
   (cp.contMDiffAt (hU.mem_nhds hq)).comp x (ct.contMDiffAt)
  refine ac.congr_of_eventuallyEq ?_
  filter_upwards [ct.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with z hz
  exact (dj (eT z) hz).symm
 have hβinv_holo:ContMDiff (j9 d) (j9 3) ω β.symm:=fun y=>by
  obtain⟨U,hU,hp,r,cp,dj⟩:=er (eM y)
  have ac:ContMDiffAt (j9 d) (j9 3) ω (fun z=>r (eM z).1) y:=
   (cp.contMDiffAt (hU.mem_nhds hp)).comp y (c0.contMDiffAt)
  refine ac.congr_of_eventuallyEq ?_
  filter_upwards [c0.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with z hz
  exact (dj (eM z) hz).symm
 let t:(Fin 3→ℂ)→ mF π:=fun z=>α (β (q z))
 let e:(Fin 3→ℂ) ≃L[ℂ] j8 3:=(WithLp.linearEquiv 2 ℂ (Fin 3→ℂ)).symm.toContinuousLinearEquiv
 have ed:lV q:=by
  have :q=(fun z:j8 3=>q (kR z))∘e:=rfl;rw[this];exact bq.continuous.comp e.continuous
 have hψ_open:∀U:Y.Opens,IsOpen {z:Fin 3→ℂ | pointOf (t z)∈U}:=fun U=>
  (o U).1.preimage (hβ_holo.continuous.comp ed)
 have hψ_diff:∀(U:Y.Opens) (f:Γ(Y,U)),j7 (fun z=>evalRegular U f (t z))
   {z:Fin 3→ℂ | pointOf (t z)∈U}:=by
  intro U f z hz
  have h1:ContMDiffAt (j9 3) 𝓘(ℂ,ℂ) ω
   (fun w:j8 3=>evalRegular U f (α (β (q (kR w))))) (e z):=
   (((o U).2 f).contMDiffAt ((o U).1.mem_nhds hz)).comp (e z)
    ((hβ_holo.contMDiffAt).comp (e z) bq.contMDiffAt)
  have hM:jV
   (fun w:j8 3=>evalRegular U f (α (β (q (kR w))))) (e z):=
   ((contMDiffAt_iff_contDiffAt.mp h1).of_le (qt:(1:ℕ∞ω)≤ω)).differentiableAt lx
  exact (hM.comp z e.differentiableAt).differentiableWithinAt
 let ab:M:=β (q 0)
 have eV:0<d:=by
  by_contra hd0;have hi:d=0:=Nat.eq_zero_of_not_pos hd0;subst hi
  have hJ:(β.symm∘β)=id:=funext β.symm_apply_apply
  have eh:MDifferentiableAt (j9 3) (j9 0) β (q 0):=
   ((hβ_holo.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
  have ef:MDifferentiableAt (j9 0) (j9 3) β.symm ab:=
   ((hβinv_holo.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
  have ac:=oB (I':=j9 0) (q 0) ef eh;rw[hJ,mfderiv_id] at ac;let v0:j8 3:=mn 2 fun _=>(1:ℂ)
  have hG:v0≠0:=fun h=>lx (congrFun (jF (fun x:j8 3=>kR x) h) 0)
  have hd:mfderiv (j9 3) (j9 0) β (q 0) v0=0:=
   (WithLp.linearEquiv 2 ℂ (Fin 0→ℂ)).injective (funext fun i=>Fin.elim0 i)
  have hF:=kS ac v0
  have gf:v0=mfderiv (j9 0) (j9 3) β.symm ab
   (mfderiv (j9 3) (j9 0) β (q 0) v0):=hF
  rw[hd,nK] at gf;exact hG gf
 obtain⟨j,bp,a2,c1⟩:=c2 ab;let ch:Fin d:=⟨0,eV⟩;let a1:Γ(Y,j):=a2 ch
 let Ω₀:Set (Fin 3→ℂ):={z | pointOf (t z)∈j};have h0Ω₀:(0:Fin 3→ℂ)∈Ω₀:=bp
 have bZ:fderiv ℂ (fun z:Fin 3→ℂ=>evalRegular j a1 (t z)) 0≠0:=by
  let F:M→j8 d:=fun y=>mn 2 fun i=>evalRegular j (a2 i) (α y)
  have e1:MDifferentiableAt (j9 d) (j9 d) F ab:=by
   have hN:ContMDiffAt (j9 d) (j9 d) ω F ab:=by
    have hf:ContMDiffAt (j9 d) 𝓘(ℂ,Fin d→ℂ) ω
     (fun y i=>evalRegular j (a2 i) (α y)) ab:=
     contMDiffAt_pi_space.mpr fun i=>((o j).2 (a2 i)).contMDiffAt ((o j).1.mem_nhds bp)
    exact ((WithLp.linearEquiv 2 ℂ (Fin d→
      ℂ)).symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp
     ab hf
   exact (hN.of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
  have hβ_surj:kC (mfderiv (j9 3) (j9 d) β (q 0)):=by
   intro w
   have eh:MDifferentiableAt (j9 d) (j9 3) β.symm ab:=
    ((hβinv_holo.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
   have ef:MDifferentiableAt (j9 3) (j9 d) β (q 0):=
    ((hβ_holo.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
   have h7:β.symm ab=q 0:=β.symm_apply_apply (q 0);have ac:=oB (I':=j9 3) ab (h7.symm▸ef) eh
   rw[show β∘β.symm=id from funext β.apply_symm_apply,mfderiv_id] at ac
   refine⟨mfderiv (j9 d) (j9 3) β.symm ab w, ?_⟩
   have hE:=kS ac w
   have gb:w=mfderiv (j9 3) (j9 d) β (β.symm ab)
    (mfderiv (j9 d) (j9 3) β.symm ab w):=hE
   rw[h7] at gb;exact gb.symm
  let G:j8 3→j8 d:=fun z=>F (β (q (kR z)))
  have e0:kC
   (mfderiv (j9 3) (j9 d) G (e 0)):=by
   have hβm:MDifferentiableAt (j9 3) (j9 d) β (q 0):=
    ((hβ_holo.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
   have hH:MDifferentiableAt (j9 3) (j9 3)
    (fun z:j8 3=>q (kR z)) (e 0):=
    ((bq.contMDiffAt).of_le (qt:(1:ℕ∞ω)≤ω)).mdifferentiableAt lx
   have h1:=oB (I':=j9 d) (q 0) e1 hβm
   have h2:=oB (I':=j9 3) (e 0)
    (show MDifferentiableAt (j9 3) (j9 d) (F∘β) (q (kR (e 0)))
     from e1.comp (q 0) hβm) hH
   have hc:q (kR (e 0))=q 0:=rfl
   change kC (mfderiv (j9 3) (j9 d)
    ((F∘β)∘fun z:j8 3=>q (kR z)) (e 0))
   rw[h2,hc,h1];exact (c1.surjective.comp hβ_surj).comp (eb (e 0))
  obtain⟨v,hv⟩:=e0 (mn 2 (Pi.single ch (1:ℂ)))
  have hB:jV G (e 0):=by
   have hf:ContMDiffAt (j9 d) 𝓘(ℂ,Fin d→ℂ) ω
    (fun y i=>evalRegular j (a2 i) (α y)) ab:=
    contMDiffAt_pi_space.mpr fun i=>((o j).2 (a2 i)).contMDiffAt ((o j).1.mem_nhds bp)
   have h6:ContMDiffAt (j9 d) (j9 d) ω F ab:=
    ((WithLp.linearEquiv 2 ℂ (Fin d→
      ℂ)).symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp
     ab hf
   let FB:T→j8 d:=F∘β;let qE:j8 3→T:=fun z=>q (kR z)
   have hj:ContMDiffAt (j9 3) (j9 d) ω FB (qE (e 0)):=h6.comp (q 0) hβ_holo.contMDiffAt
   have h4:ContMDiffAt (j9 3) (j9 3) ω qE (e 0):=bq.contMDiffAt
   have h5:ContMDiffAt (j9 3) (j9 d) ω G (e 0):=hj.comp (e 0) h4
   exact ((contMDiffAt_iff_contDiffAt.mp h5).of_le (qt:(1:ℕ∞ω)≤ω)).differentiableAt lx
  have hk:fderiv ℂ G (e 0) v=mn 2 (Pi.single ch (1:ℂ)):=by
   have hI:mfderiv (j9 3) (j9 d) G (e 0)=fderiv ℂ G (e 0):=mfderiv_eq_fderiv
   rwa [hI] at hv
  let b1:j8 d →L[ℂ] ℂ:=(ContinuousLinearMap.proj ch).comp
    (WithLp.linearEquiv 2 ℂ (Fin d→ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hK:(fun z:Fin 3→ℂ=>evalRegular j a1 (t z))=b1∘G∘e:=rfl;intro h0
  have gj:fderiv ℂ (b1∘G∘e) 0 (e.symm v)=1:=by
   have hL:HasFDerivAt (b1∘G∘e)
    (b1.comp ((fderiv ℂ G (e 0)).comp e.toContinuousLinearMap)) 0:=
    b1.hasFDerivAt.comp (0:Fin 3→ℂ)
     (hB.hasFDerivAt.comp (0:Fin 3→ℂ) e.hasFDerivAt)
   rw[hL.fderiv];simp only[ContinuousLinearMap.comp_apply]
   have h1:e (e.symm v)=v:=e.apply_symm_apply v;change b1 (fderiv ℂ G (e 0) (e (e.symm v)))=1
   rw[h1,hk];change (Pi.single ch (1:ℂ):Fin d→ℂ) ch=1
   exact Pi.single_eq_same (M:=fun _ :Fin d=>ℂ) ch (1:ℂ)
  rw[←hK,h0,zero_apply] at gj;exact zero_ne_one gj
 let S:Set (Fin 3→ℂ):={z | ∃(V:Y.Opens),IsAffineOpen V∧∃r>(0:ℝ),(∀w∈jE z r,pointOf (t w)∈V)∧
   ∃b:Γ(Y,V),Y.basicOpen b≤j∧∃w∈jE z r,evalRegular V b (t w)≠0}
 have ez:IsOpen S:=isOpen_iff_mem_nhds.mpr fun z ⟨V,hV,r,hr,l,b,hbU,w,hw,hbw⟩=>by
  filter_upwards [se (jB hr)] with z' eH
  obtain⟨ε,hε,hn⟩:=jW.mp j6 z' eH;have hy:=a7 ((hψ_diff V b).mono l) ⟨w,hw,hbw⟩ hε eH
  exact⟨V,hV,ε,hε,fun u hu=>l u (hn hu),b,hbU,hy⟩
 have dr:IsClosed S:=by
  rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro z hz
  obtain⟨_,⟨V,hV,rfl⟩,hzV,_⟩:=
   Y.isBasis_affineOpens.exists_subset_of_mem_open (rH (pointOf (t z))) isOpen_univ
  obtain⟨r,hr,l⟩:=jW.mp (hψ_open V) z hzV;filter_upwards [se (jB hr)] with z' eH ho
  obtain⟨g2,_,hQ,dP,cT,g1,fa,hl,ha,fr⟩:=ho
  obtain⟨ε,hε,e2⟩:=jW.mp (j6.inter j6) z'
   ⟨eH,jB dP⟩
  obtain⟨b2,d1,fb⟩:=a7 ((hψ_diff g2 g1).mono cT)
   ⟨hl,ha,fr⟩ hε (jB dP)
  have ⟨hw₂r,hw₂r₁⟩:=e2 d1
  have cX:pointOf (t b2)∈j:=fa ((aE g2 g1 (t b2) (cT b2 hw₂r₁)).mp fb)
  have ds:pointOf (t b2)∈V:=l hw₂r
  obtain⟨b,ak,eR⟩:=hV.exists_basicOpen_le (V:=j) ⟨pointOf (t b2),cX⟩ ds
  have ev:evalRegular V b (t b2)≠0:=(aE V b (t b2) ds).mpr eR;exact hz ⟨V,hV,r,hr,l,b,ak,b2,hw₂r,ev⟩
 have hP:(0:Fin 3→ℂ)∈S:=by
  obtain⟨_,⟨V,hV,rfl⟩,h0V,hVU₀⟩:=Y.isBasis_affineOpens.exists_subset_of_mem_open h0Ω₀ j.2
  obtain⟨r,hr,l⟩:=jW.mp (hψ_open V) 0 h0V
  refine⟨V,hV,r,hr,l,(1:Γ(Y,V)),fun x hx=>hVU₀ ((Y.basicOpen_le (1:Γ(Y,V))) hx),
   (0:Fin 3→ℂ),jB hr, ?_⟩
  rw[a0 V (1:Γ(Y,V)) (t 0) h0V,mL];exact lx
 have ew:∀z:Fin 3→ℂ,z∈S:=fun z=>(IsClopen.eq_univ ⟨dr,ez⟩ ⟨0,hP⟩)▸rH z
 have eu:∀z:Fin 3→ℂ,∃r>(0:ℝ),∃u v:(Fin 3→ℂ)→ℂ,j7 u (jE z r)∧j7 v (jE z r)∧(∃w∈jE z r,v w≠0)∧
  (∀w∈jE z r,v w≠0→ pointOf (t w)∈j∧u w=v w*evalRegular j a1 (t w)):=by
  intro z;obtain⟨V,hV,r,hr,l,b,ak,f3,d2,f2⟩:=ew z;have _:=hV.isLocalization_basicOpen b
  obtain⟨⟨a,⟨_,k,rfl⟩⟩,hsec⟩:=IsLocalization.surj (M:=kY b) (Y.presheaf.map (homOfLE ak).op a1)
  let u:(Fin 3→ℂ)→ℂ:=fun w=>evalRegular V (b*a) (t w)
  let v:(Fin 3→ℂ)→ℂ:=fun w=>evalRegular V (b^(k+1)) (t w)
  have hb:∀w∈jE z r,v w=(evalRegular V b (t w))^(k+1):=fun w hw=>by
   dsimp only[v]
   rw[a0 V (b^(k+1)) (t w) (l w hw),lf,←a0 V b (t w) (l w hw)]
  refine⟨r,hr,u,v,(hψ_diff V (b*a)).mono l,(hψ_diff V (b^(k+1))).mono l,
   ⟨f3,d2,by rw[hb f3 d2];exact lg (k+1) f2⟩,fun w hw ht=> ?_⟩
  have ev:evalRegular V b (t w)≠0:=fun h0=>ht (by rw[hb w hw,h0,zero_pow (Nat.succ_ne_zero k)])
  have df:pointOf (t w)∈Y.basicOpen b:=(aE V b (t w) (l w hw)).mp ev;refine⟨ak df, ?_⟩
  have he:Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b^k)*Y.presheaf.map (homOfLE ak).op a1=
   Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a:=by
   have h1:Y.presheaf.map (homOfLE ak).op a1*Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op (b^k)=
    Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a:=hsec
   rw[lw,h1]
  have h3:=jF (fun s=>evalRegular (Y.basicOpen b) s (t w)) he
  rw[a0 (Y.basicOpen b) _ (t w) df,kk,←a0 (Y.basicOpen b) _ (t w) df,←a0 (Y.basicOpen b) _ (t w) df,
   bT (Y.basicOpen_le b) (b^k) (t w) df,
   bT ak a1 (t w) df,
   bT (Y.basicOpen_le b) a (t w) df,
   a0 V (b^k) (t w) (l w hw),lf,
   ←a0 V b (t w) (l w hw)] at h3
  have hO:evalRegular V (b*a) (t w)=evalRegular V b (t w)*evalRegular V a (t w):=by
   rw[a0 V (b*a) (t w) (l w hw),a0 V b (t w) (l w hw),a0 V a (t w) (l w hw),kk]
  calc u w=evalRegular V b (t w)*evalRegular V a (t w):=hO
       _ =evalRegular V b (t w)*(evalRegular V b (t w)^k*evalRegular j a1 (t w)):=by
        rw[←h3]
       _ =evalRegular V b (t w)^(k+1)*evalRegular j a1 (t w):=by rw[pow_succ'];ring
       _ =v w*evalRegular j a1 (t w):=by rw[hb w hw]
 let _:=ea
 exact fH (fun z=>evalRegular j a1 (t z)) Ω₀ (hψ_open j) h0Ω₀
  (hψ_diff j a1) (fun x γ hγ=>by dsimp only[t];rw[eU x γ hγ]) bZ eu
end P3C2
section P3C1B
open MeasureTheory Topology
private lemma gM {U:Set C3} (e:IsOpen U) {h:C3→ℂ}
 (hh:j7 h U) (i:Fin 3):
 j7 (fun z=>fderiv ℂ h z (Pi.single i 1)) U:=by
 let L:ℂ × C3→C3:=fun p=>p.2+p.1•Pi.single i (1:ℂ)
 have hL:Differentiable ℂ L:=differentiable_snd.add (differentiable_fst.smul_const _)
 have j:IsOpen (L ⁻¹' U):=e.preimage hL.continuous
 have hd:=e4 j (hh.comp hL.differentiableOn fun _ hp=>hp);intro z hz
 have h1:=(hd.differentiableAt (j.mem_nhds (by change z+(0:ℂ)•_ ∈U;simpa using hz))).comp z
  ((kV (0:ℂ)).prodMk jX)
 refine (h1.congr_of_eventuallyEq (jU (e.mem_nhds hz) fun w hw=> ?_)).differentiableWithinAt
 have d:jZ (fun t:ℂ=>h (w+t•Pi.single i 1)) (fderiv ℂ h w (Pi.single i 1)) 0:=by
  have l:HasFDerivAt h (fderiv ℂ h w) (w+(0:ℂ)•Pi.single i 1):=by
   simpa using (hh.differentiableAt (e.mem_nhds hw)).hasFDerivAt
  exact l.comp_hasDerivAt 0 (by simpa using ((m8 (0:ℂ)).smul_const _).const_add w)
 exact d.deriv.symm
private lemma eE {U:Set C3} (o:IsOpen U) {h:C3→ℂ}
 (hh:j7 h U):ContDiffOn ℝ 2 h U:=by
 have h1:∀{g:C3→ℂ},j7 g U→ContDiffOn ℝ 1 g U:=fun{g} hg=>by
  rw[show (1:WithTop ℕ∞)=(0:ℕ)+1 from rfl,rr o]
  exact⟨fun z hz=>((hg.differentiableAt (o.mem_nhds hz)).restrictScalars ℝ).differentiableWithinAt,
   by
    simp,contDiffOn_zero.mpr
    (by
     let t:(C3 →L[ℂ] ℂ) →ₗ[ℝ] (C3 →L[ℝ] ℂ):=
      {toFun:=fun L=>L.restrictScalars ℝ,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
     exact (t.toContinuousLinearMap.continuous.comp_continuousOn (b9 o hg)).congr fun z hz=>
      ((hg.differentiableAt (o.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ).fderiv)⟩
 rw[show (2:WithTop ℕ∞)=(1:ℕ)+1 from rfl,rr o]
 refine⟨fun z hz=>((hh.differentiableAt (o.mem_nhds hz)).restrictScalars ℝ).differentiableWithinAt,
  by simp, ?_⟩
 let l:C3 →ₗ[ℝ] (C3 →L[ℝ] ℂ):=
  {
   toFun:=fun a=>∑ i:Fin 3,
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 3=>ℂ) i).smulRight (a i)).restrictScalars ℝ
   map_add':=fun a b=>by ext v;simp[sum_add_distrib,mul_add]
   map_smul':=fun r a=>by ext v;simp[real_smul,mul_sum,mul_left_comm]}
 let d:C3 →L[ℝ] (C3 →L[ℝ] ℂ):=l.toContinuousLinearMap
 have e:∀z∈U,fderiv ℝ h z=d (fun i=>fderiv ℂ h z (Pi.single i 1)):=fun z hz=>by
  ext v;rw[((hh.differentiableAt (o.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ h z v=∑ i:Fin 3,v i*fderiv ℂ h z (Pi.single i 1)
  conv_lhs=>rw[show v=∑ i:Fin 3,v i•Pi.single i (1:ℂ) from
   funext fun j=>by simp[Finset.sum_apply,Pi.single_apply]]
  simp only[oe,map_smul,kh]
 exact (d.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i=>h1 (gM o hh i))).congr e
private def bL {d:C3→Prop} (G:al d)
 (z:C3) (e:ℝ) (b:Bool) (h:C3→ℂ):Prop:=
 0<e∧j7 h (jE z e)∧∀z₀ w,w∈jE z e→w∈jE z₀ (G.rad z₀)→
   if b then G.v z₀ w=h w*G.u z₀ w else G.u z₀ w=h w*G.v z₀ w
private def ca {d:C3→Prop} (G:al d):Set C3:=
 {z | ∃ ρ b h,bL G z ρ b h}
private lemma dL {e:C3→Prop} (G:al e):
 IsOpen (ca G):=by
 rw[jW];rintro z ⟨ρ,b,h,hρ,hh,heq⟩;refine⟨ρ,hρ,fun z' j=> ?_⟩;obtain⟨l,hδ,d⟩:=jW.mp j6 z' j
 exact⟨l,b,h,hδ,hh.mono d,fun i w hw=>heq i w (d hw)⟩
private lemma b3 {d:C3→Prop} (G:al d)
 {w x:C3} {g:C3→ℂ} (hx:x∈jE w (G.rad w)) (hg:kp g x)
 (e:∀ᶠ y in 𝓝 x,G.v w y≠0→ g y=0):g x=0:=by
 by_contra hne;obtain⟨δ,hδ,hb⟩:=jM.mp (kI e (hg.eventually_ne hne))
 obtain⟨y,hy,hv⟩:=a7 (G.vh w) (G.vz w) hδ hx;exact (hb hy).2 ((hb hy).1 hv)
private lemma du {i:C3→Prop} (G:al i)
 {z e:C3} {o:ℝ} {b:Bool} {f:C3→ℂ} (hγ:i e) (h:bL G z o b f):
 bL G (z+e) o b (fun w=>f (w - e)):=by
 have ab:∀w∈jE (z+e) o,w - e∈jE z o:=fun w hw=>by
  rw[kg,show w - e - z=w - (z+e) by abel];exact kg.mp hw
 refine⟨h.1,h.2.1.comp (os.sub_const e) ab,fun d w hw j=> ?_⟩
 let x:=w - e;have t:x∈jE z o:=ab w hw
 have bc:∀ᶠ y in 𝓝 x,y+e∈jE d (G.rad d):=(nV.add k4).eventually (se (by simpa[x] using j))
 have ak:kp (fun y=>G.u d (y+e)) x:=
  ContinuousAt.comp (g:=G.u d) ((G.uh d).continuousOn.continuousAt (se (by
    simpa[x] using j))) (nV.add k4)
 have ac:kp (fun y=>G.v d (y+e)) x:=
  ContinuousAt.comp (g:=G.v d) ((G.vh d).continuousOn.continuousAt (se (by
    simpa[x] using j))) (nV.add k4)
 have a1:kp f x:=h.2.1.continuousOn.continuousAt (se t)
 have a2:=kI (kI (se t) (se (jB (G.rp x)))) bc
 cases b<;>simp only[kl,↓reduceIte]
 · simpa[x,sub_eq_zero] using b3 G (jB (G.rp x)) (g:=fun y=>G.u d (y+e) - f y*G.v d (y+e))
    (ak.sub (a1.mul ac)) (kA a2 fun y ⟨⟨y1,y2⟩,y3⟩ (hv:G.v x y≠0)=>by
     refine jY.mpr (k2 hv ?_)
     have l:=h.2.2 x y y1 y2;simp only[kl,↓reduceIte] at l;rw[G.pd x y e hγ y2 d y3,l];ring)
 · have h0:=b3 G (jB (G.rp x)) (g:=fun y=>G.v d (y+e) - f y*G.u d (y+e))
    (ac.sub (a1.mul ak)) (kA a2 fun y ⟨⟨y1,y2⟩,y3⟩ hv=>by
     have l:=h.2.2 x y y1 y2;simp only[↓reduceIte] at l
     exact jY.mpr (k2 (fun h0:G.u x y=0=>hv (by
      rw[l,h0,lc]))
      (by linear_combination -(G.pd x y e hγ y2 d y3)+G.u d (y+e)*l)))
   simpa[x,sub_eq_zero] using h0
private def cP (h:C3→ℂ) (z:C3) (i j:Fin 3):ℂ:=
 fderiv ℂ h z (Pi.single i 1)*star (fderiv ℂ h z (Pi.single j 1))/((jO:ℂ)*(((1+jL (h z))^2:ℝ):ℂ))
private lemma gu {d e:C3→ℂ} {w:C3} (l:jV d w)
 (h:∀ᶠ x in 𝓝 w,d x*e x=1) (i j:Fin 3):
 cP e w i j=cP d w i j:=by
 have h1:d w≠0:=ro (h.self_of_nhds.trans_ne lx)
 have o:e =ᶠ[𝓝 w] fun x=>(d x)⁻¹:=
  (h.and (l.continuousAt.eventually_ne h1)).mono fun x ⟨hp,hn⟩=>eq_inv_of_mul_eq_one_right hp
 have z:fderiv ℂ e w= -((d w^2)⁻¹)•fderiv ℂ d w:=
  (((hasDerivAt_inv h1).comp_hasFDerivAt w l.hasFDerivAt).congr_of_eventuallyEq o).fderiv.trans (by
    ext;simp[smul_eq_mul])
 have t:0<jL (d w):=normSq_pos.mpr h1
 have hm:(d w^2)⁻¹*star ((d w^2)⁻¹)=(((jL (d w)^2)⁻¹:ℝ):ℂ):=by
  rw[star_inv₀,←mul_inv,star_pow,←rJ,Complex.star_def,oL];push_cast;rfl
 have hd:(((jL (d w)^2)⁻¹:ℝ):ℂ)*((1+jL (d w))^2:ℝ)=((1+jL (d w)⁻¹)^2:ℝ):=by
  exact_mod_cast (inv_mul_eq_iff_eq_mul₀ (by
    positivity)).mpr (by rw[map_inv₀];field_simp[t.ne'];ring)
 dsimp only[cP];rw[z,o.self_of_nhds]
 have ha:∀k,(-(d w^2)⁻¹•fderiv ℂ d w) (Pi.single k 1)= -((d w^2)⁻¹*fderiv ℂ d w (Pi.single k 1)):=
   fun _=>by simp[smul_eq_mul]
 rw[ha i,ha j,star_neg,star_mul',neg_mul_neg,
  show (d w^2)⁻¹*fderiv ℂ d w (Pi.single i 1)*(star (d w^2)⁻¹*star (fderiv ℂ d w (Pi.single j 1)))=
   ((d w^2)⁻¹*star (d w^2)⁻¹)*(fderiv ℂ d w (Pi.single i 1)*star (fderiv ℂ d w (Pi.single j 1))) by
     ring,hm,
  div_eq_div_iff (by exact_mod_cast (rn o4 (pW (by linarith[n8 (d w)⁻¹]))).ne')
   (by exact_mod_cast (rn o4 (pW (by linarith[n8 (d w)]))).ne')]
 linear_combination (fderiv ℂ d w (Pi.single i 1)*star (fderiv ℂ d w (Pi.single j 1))*(jO:ℂ))*hd
private lemma f5 {ac:C3→Prop} (G:al ac)
 {ab bp w l:C3} {j z:ℝ} {e d:Bool} {i h:C3→ℂ}
 (hγ:ac l) (b1:bL G ab j e i) (a1:bL G bp z d h)
 (bq:w∈jE ab j) (ak:w+l∈jE bp z):
 (if d then 1 else h (w+l))*(if e then i w else 1)=
  (if e then 1 else i w)*(if d then h (w+l) else 1):=by
 have t:=du G hγ b1;have o:w+l∈jE (ab+l) j:=by rw[kg];simpa using kg.mp bq
 have bc:=t.2.1.continuousOn.continuousAt (se o);have a2:=a1.2.1.continuousOn.continuousAt (se ak)
 let f:C3→ℂ:=fun x=>(if d then 1 else h x)*(if e then i (x - l) else 1) -
  (if e then 1 else i (x - l))*(if d then h x else 1)
 have b2:kp f (w+l):=by
  cases e<;>cases d<;>simp only[f,kl,↓reduceIte,la,lY]
  · exact a2.sub bc
  · exact k4.sub (bc.mul a2)
  · exact (a2.mul bc).sub k4
  · exact bc.sub a2
 have bZ:=kI (kI (se o) (se ak))
  (se (jB (G.rp (w+l))))
 have h0:=b3 G (jB (G.rp (w+l))) b2
  (kA bZ fun x ⟨⟨x1,x2⟩,x0⟩ hv=>by
   have e1:=t.2.2 (w+l) x x1 x0;have e2:=a1.2.2 (w+l) x x2 x0
   dsimp only[f];cases e<;>cases d<;>simp only[kl,↓reduceIte,la,lY] at e1 e2 ⊢
   · exact jY.mpr (k2 hv (e2.symm.trans e1))
   · exact jY.mpr (k2 hv (by linear_combination e2+h x*e1))
   · exact jY.mpr (k2 hv (by linear_combination -(e1+i (x - l)*e2)))
   · exact jY.mpr (k2 (fun h0=>hv (by rw[e1,h0,lc])) (e1.symm.trans e2)))
 simpa[f,sub_eq_zero] using h0
private lemma gN {a2:C3→Prop} (G:al a2)
 {ch bZ w:C3} {a1 ak:ℝ} {ac ab:Bool} {l d:C3→ℂ}
 (t:bL G ch a1 ac l) (o:bL G bZ ak ab d)
 (bp:w∈jE ch a1) (bc:w∈jE bZ ak) (i j:Fin 3):
 cP l w i j=cP d w i j:=by
 have cp:=kI (kI (se bp) (se bc))
  (se (jB (G.rp w)))
 have b2:=t.2.1.continuousOn;have b1:=o.2.1.continuousOn
 have z:∀ᶠ x in 𝓝 w,(if ab then 1 else d x)*(if ac then l x else 1)=
  (if ac then 1 else l x)*(if ab then d x else 1):=
  kA cp fun x ⟨⟨x1,x2⟩,x0⟩=>by
   have h0:a2 0∨True:=Or.inr trivial;have e1:=t.2.2 w x x1 x0;have e2:=o.2.2 w x x2 x0
   have bq:=kI (kI (se x1) (se x2)) (se x0)
   cases ac<;>cases ab<;>simp only[kl,↓reduceIte,la,lY]
   · exact jY.mp (b3 G x0 (g:=fun y=>d y - l y)
      ((b1.continuousAt (se x2)).sub (b2.continuousAt (se x1)))
      (kA bq fun y ⟨⟨y1,y2⟩,y0⟩ hv=>jY.mpr (k2 hv (by
       have a:=t.2.2 w y y1 y0;have b:=o.2.2 w y y2 y0;simp at a b;exact b.symm.trans a))))
   · exact (jY.mp (b3 G x0 (g:=fun y=>l y*d y - 1)
      (((b2.continuousAt (se x1)).mul (b1.continuousAt (se x2))).sub k4)
      (kA bq fun y ⟨⟨y1,y2⟩,y0⟩ hv=>jY.mpr (k2 hv (by
       have a:=t.2.2 w y y1 y0;have b:=o.2.2 w y y2 y0;simp at a b;linear_combination -(b+d
         y*a)))))).symm
   · exact jY.mp (b3 G x0 (g:=fun y=>d y*l y - 1)
      (((b1.continuousAt (se x2)).mul (b2.continuousAt (se x1))).sub k4)
      (kA bq fun y ⟨⟨y1,y2⟩,y0⟩ hv=>jY.mpr (k2 hv (by
       have a:=t.2.2 w y y1 y0;have b:=o.2.2 w y y2 y0;simp at a b;linear_combination -(a+l y*b)))))
   · exact jY.mp (b3 G x0 (g:=fun y=>l y - d y)
      ((b2.continuousAt (se x1)).sub (b1.continuousAt (se x2)))
      (kA bq fun y ⟨⟨y1,y2⟩,y0⟩ hv=>jY.mpr (by
       have a:=t.2.2 w y y1 y0;have b:=o.2.2 w y y2 y0;simp at a b
       exact k2 (fun h0=>hv (by rw[a,h0,lc])) (a.symm.trans b))))
 cases ac<;>cases ab<;>simp only[kl,↓reduceIte,la,lY] at z
 · have e:l =ᶠ[𝓝 w] d:=z.mono fun _ h=>h.symm;simp only[cP,e.self_of_nhds,e.fderiv_eq]
 · exact (gu (t.2.1.differentiableAt (se bp)) (z.mono fun _ h=>h.symm) i j).symm
 · exact gu (o.2.1.differentiableAt (se bc)) z i j
 · have e:l =ᶠ[𝓝 w] d:=z;simp only[cP,e.self_of_nhds,e.fderiv_eq]
private def aI {d:C3→Prop} (G:al d)
 (i j:Fin 3) (z:C3):ℂ:=
 open Classical in
 if hz:z∈ca G then cP hz.choose_spec.choose_spec.choose z i j else 0
private lemma be {l:C3→Prop} (G:al l)
 {z w:C3} {ρ:ℝ} {b:Bool} {h:C3→ℂ} (hc:bL G z ρ b h)
 (hw:w∈jE z ρ) (i j:Fin 3):aI G i j w=cP h w i j:=by
 obtain⟨δ,hδ,e⟩:=jW.mp j6 w hw;have t:bL G w δ b h:=⟨hδ,hc.2.1.mono e,fun o x hx=>hc.2.2 o x (e hx)⟩
 have d:w∈ca G:=⟨δ,b,h,t⟩;unfold aI;rw[kf d]
 exact gN G d.choose_spec.choose_spec.choose_spec
  hc (jB d.choose_spec.choose_spec.choose_spec.1) hw i j
private lemma eL {d:C3→Prop} (G:al d) (i j:Fin 3):
 kd (aI G i j) (ca G):=by
 intro z hz;rcases hz with ⟨ρ,b,h,e⟩
 refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_
  (jU (se (jB e.1)) fun w hw=>(be G e hw i j).symm))
 have ab:kp (fderiv ℂ h) z:=(b9 j6 e.2.1).continuousAt (se (jB e.1))
 have l:∀k:Fin 3,kp (fun w=>fderiv ℂ h w (Pi.single k 1)) z:=fun k=>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1:ℂ):C3)).continuous.continuousAt).comp ab
 have t:kp h z:=e.2.1.continuousOn.continuousAt (se (jB e.1))
 have o:kp (fun w=>(jO:ℂ)*(((1+jL (h w))^2:ℝ):ℂ)) z:=k4.mul (lk.continuousAt.comp
   ((k4.add (continuous_normSq.continuousAt.comp t)).pow 2))
 exact ((l i).mul (continuous_star.continuousAt.comp (l j))).div o
  (kE (nq.mpr lj) (nq.mpr (lg 2 (by linarith[n8 (h z)]))))
private lemma f0 {d:C3→Prop} (G:al d)
 (o:∀{e},d e→d (-e)) {e:C3} (hγ:d e) (i j:Fin 3) (z:C3):
 aI G i j (z+e)=aI G i j z:=by
 by_cases hz:z∈ca G
 · rcases hz with ⟨ρ,b,h,l⟩
   have t:=du G hγ l
   rw[be G l (jB l.1) i j,be G t (jB t.1) i j]
   have ac:fderiv ℂ (fun w=>h (w - e)) (z+e)=fderiv ℂ h z:=by
    have hd:HasFDerivAt h (fderiv ℂ h z) (z+e - e):=by
     simpa[add_sub_cancel_right] using
      (l.2.1.differentiableAt (se (jB l.1))).hasFDerivAt
    exact (hd.comp (z+e) ((o7 (z+e)).sub_const e)).fderiv.trans (by ext v;simp)
   simp only[cP,ac,add_sub_cancel_right]
 · have ab:z+e∉ca G:=fun⟨ρ,b,h,l⟩=>hz ⟨ρ,b,_,by
    simpa[add_neg_cancel_right] using du G (o hγ) l⟩
   simp[aI,dif_neg hz,dif_neg ab]
private lemma jk {d:C3→Prop} (G:al d)
 (i j:Fin 3) (z:C3):star (aI G j i z)=aI G i j z:=by
 unfold aI;split_ifs with hz
 · dsimp only[cP];rw[star_div₀,star_mul',star_star,star_mul',
    show star (jO:ℂ)=(jO:ℂ) from conj_ofReal _,
    show star (((1+jL (hz.choose_spec.choose_spec.choose z))^2:ℝ):ℂ)=_ from conj_ofReal _,lw (star
      _)]
 · simp
private lemma cQ (h:C3→ℂ) (z:C3) (i:Fin 3):
 (cP h z i i).re=‖fderiv ℂ h z (Pi.single i 1)‖^2/(jO*(1+jL (h z))^2):=by
 dsimp only[cP]
 have hn:fderiv ℂ h z (Pi.single i 1)*star (fderiv ℂ h z (Pi.single i 1))=((‖fderiv ℂ h z (Pi.single
   i 1)‖^2:ℝ):ℂ):=by rw[←o8];exact oL _
 rw[hn,show (jO:ℂ)*(((1+jL (h z))^2:ℝ):ℂ)=((jO*(1+jL (h z))^2:ℝ):ℂ) from (ofReal_mul _ _).symm,
   ←ofReal_div,rl]
private lemma cY {d:C3→Prop} (G:al d)
 (i:Fin 3) (z:C3):0≤(aI G i i z).re:=by
 unfold aI;split_ifs with hz
 · rw[cQ];positivity
 · simp
private lemma gW {d:C3→Prop} (G:al d)
 (i j:Fin 3) (z:C3):‖aI G i j z‖≤(aI G i i z).re+(aI G j j z).re:=by
 unfold aI;split_ifs with hz
 · rw[cQ,cQ];dsimp only[cP]
   rw[rb,mw,norm_star,mw,mu,mu,lN o4.le,lN (by positivity),←add_div]
   exact nr
    (by
     nlinarith[mj (‖(fderiv ℂ hz.choose_spec.choose_spec.choose z) (Pi.single i 1)‖ -
     ‖(fderiv ℂ hz.choose_spec.choose_spec.choose z) (Pi.single j 1)‖),
     k3 ((fderiv ℂ hz.choose_spec.choose_spec.choose z) (Pi.single i 1)),
     k3 ((fderiv ℂ hz.choose_spec.choose_spec.choose z) (Pi.single j 1))])
    (by positivity)
 · simp
private lemma gO {c1:C3→Prop} (G:al c1):
 ∃(o:C3) (ak c₀:ℝ) (l:Fin 3),0<ak∧0<c₀∧∀w∈jE o ak,c₀≤(aI G l l w).re:=by
 obtain⟨d,e,h,ab,c2,cT,cM,ed⟩:=G.nc
 have eh:∃(w:C3) (i:Fin 3),w∈jE d (G.rad d)∧G.v d w≠0∧
  fderiv ℂ (fun x=>G.u d x/G.v d x) w (Pi.single i 1)≠0:=by
  by_contra hall;push Not at hall;let c:ℂ:=G.u d e/G.v d e;let g:C3→ℂ:=fun x=>G.u d x - c*G.v d x
  have hg:j7 g (jE d (G.rad d)):=(G.uh d).sub ((G.vh d).const_mul c);obtain⟨c0,b2,ac⟩:=jW.mp j6 e ab
  obtain⟨ct,b1,a1⟩:=jM.mp
   (((G.vh d).continuousOn.continuousAt (se ab)).eventually_ne cT)
  let δ:=min c0 ct;have hδ:0<δ:=ot b2 b1
  have eb:∀x∈jE e δ,fderiv ℂ (fun y=>G.u d y/G.v d y) x=0:=fun x hx=>by
   ext v
   rw[show v=∑ i:Fin 3,v i•Pi.single i (1:ℂ) from
    funext fun j=>by simp[Finset.sum_apply,Pi.single_apply],oe]
   exact pQ fun i _=>by
    rw[map_smul,hall x i (ac (jG (kb _ _) hx))
     (a1 (jG (ke _ _) hx)),smul_zero]
  have z:j7 (fun y=>G.u d y/G.v d y) (jE e δ):=(((G.uh d).mono ((jG (kb _ _)).trans ac)).mul
    (((G.vh d).mono ((jG (kb _ _)).trans ac)).inv
     fun x hx=>a1 (jG (ke _ _) hx))).congr
    fun _ _=>(lD _ _).symm
  have bc:∀x∈jE e δ,g x=0:=fun x hx=>by
   have es:=(mb e δ).is_const_of_fderivWithin_eq_zero z
    (fun y hy=>by
     rw[oC (j6.uniqueDiffWithinAt hy)
     (z.differentiableAt (se hy))];exact eb y hy)
    hx (jB hδ)
   dsimp only[g,c];rw[←es,lS _ (a1 (jG (ke _ _) hx)),o9]
  have df:g h=0:=by
   let Ω:Set ℂ:={t | e+t•(h - e)∈jE d (G.rad d)};have hΩ:IsOpen Ω:=j6.preimage (jD.add (kK.smul jD))
   have hΩc:Convex ℝ Ω:=fun t₁ h₁ t₂ h₂ a b ha hb hab=>by
    change e+(a•t₁+b•t₂)•(h - e)∈jE d (G.rad d);have d1:(a:ℂ)+(b:ℂ)=1:=by exact_mod_cast hab
    rw[show e+(a•t₁+b•t₂)•(h - e)=a•(e+t₁•(h - e))+b•(e+t₂•(h - e)) from
     funext fun j=>by simp only[nR,Pi.smul_apply,nF,kh];linear_combination -e j*d1]
    exact (mb _ _) h₁ h₂ ha hb hab
   have dv:lU (fun t=>g (e+t•(h - e))) Ω:=(jR hΩ).mpr fun t ht=>
     ((hg.differentiableAt (se ht)).comp t
      ((jX.smul_const _).const_add e)).differentiableWithinAt
   have ev:kp (fun t:ℂ=>e+t•(h - e)) 0:=(jD.add (kK.smul jD)).continuousAt
   have ef:jE e δ∈𝓝 (e+(0:ℂ)•(h - e)):=by simpa using se (jB hδ)
   have er:(fun t:ℂ=>g (e+t•(h - e))) =ᶠ[𝓝 (0:ℂ)] 0:=
    jU (ev.preimage_mem_nhds ef) fun t ht=>bc (e+t•(h - e)) ht
   have ez:=dv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected
    (show e+(0:ℂ)•(h - e)∈jE d (G.rad d) by simpa using ab) er
    (show e+(1:ℂ)•(h - e)∈jE d (G.rad d) by simpa using c2)
   simpa only[n5,lE,Pi.zero_apply] using ez
  exact ed ((rA cM).mpr (jY.mp df)).symm
 obtain⟨o,l,a2,dP,eu⟩:=eh;obtain⟨cp,bq,ac⟩:=jW.mp j6 o a2
 obtain⟨ch,bp,a1⟩:=jM.mp
  (((G.vh d).continuousOn.continuousAt (se a2)).eventually_ne dP)
 let ρ:=min cp ch
 have hc:bL G o ρ false (fun x=>G.u d x/G.v d x):=⟨ot bq bp,
   (((G.uh d).mono ((jG (kb _ _)).trans ac)).mul
    (((G.vh d).mono ((jG (kb _ _)).trans ac)).inv
     (fun x hx=>a1 (jG (ke _ _) hx)))).congr (fun _ _=>(lD _ _).symm),
   fun z' x hx d2=>by
    simp only[kl,↓reduceIte];have ds:=a1 (jG (ke _ _) hx)
    exact k2 ds (by
     rw[kU,lw (G.v z' x),←kU,lS _ ds];exact G.cp z' d x d2 (ac (jG (kb _ _) hx)))⟩
 have bZ:0<(aI G l l o).re:=by
  rw[be G hc (jB hc.1),cQ]
  exact pN (pW (lR.mpr eu)) (rn o4 (pW (by linarith[n8 (G.u d o/G.v d o)])))
 have dj:kp (fun w=>(aI G l l w).re) o:=pY.continuousAt.comp
   ((eL G l l).continuousAt
    ((dL G).mem_nhds ⟨ρ,false,_,hc⟩))
 obtain⟨ak,cX,ea⟩:=jM.mp
  (dj.preimage_mem_nhds (isOpen_Ioi.mem_nhds (n3 bZ)))
 exact⟨o,ak,(aI G l l o).re/2,l,cX,mN bZ,fun w hw=>le_of_lt (ea hw)⟩
private lemma jc {R d q h m M C:ℝ} (hm:0<m) (_hM:0≤M) (_hC:0≤C)
 (j:m≤q) (i:q≤M) (l:h≤C) (hR:0≤R) (o:0≤d)
 {e:ℝ} (ab:e≤d*q+R*h) (t:0≤e):
 e^2/(jO*(1+(R*q)^2)^2)≤(2*M^2/(min 1 (m^2))^2)*(d^2/(jO*(1+R^2)^2))+2*C ^2/(jO*(min 1 (m^2))^2):=by
 set c:=min 1 (m^2)
 have hc:0<c:=ot rF (pW hm)
 have h1:e^2≤2*M^2*d^2+2*C ^2*R^2:=by
  have ha:d*q≤d*M:=jQ i o;have hb:R*h≤R*C:=jQ l hR
  have hs:e^2≤(d*M+R*C)^2:=sq_le_sq' (by linarith) (by linarith)
  nlinarith[mj (d*M - R*C)]
 have h2:c*(1+R^2)≤1+(R*q)^2:=by
  have z:m^2*R^2≤(R*q)^2:=by rw[rJ,lw (R^2)];exact l3 (md hm.le j 2) (mj R)
  have ak:c≤1:=kb _ _;have ac:c≤m^2:=ke _ _;nlinarith[mj R]
 have h3:c^2*(1+R^2)^2≤(1+(R*q)^2)^2:=by
  rw[←rJ];exact md (by positivity) h2 2
 calc e^2/(jO*(1+(R*q)^2)^2)
       ≤(2*M^2*d^2+2*C ^2*R^2)/(jO*(c^2*(1+R^2)^2)):=(nr h1 (by positivity)).trans
         (div_le_div_of_nonneg_left (by positivity) (by
          positivity)
          (jQ h3 o4.le))
      _ =(2*M^2/c^2)*(d^2/(jO*(1+R^2)^2))+(2*C ^2/(jO*c^2))*(R^2/(1+R^2)^2):=by
       field_simp[o4.ne',hc.ne']
      _ ≤_:=add_le_add_right (mul_le_of_le_one_right (by
       positivity)
       ((div_le_one (by positivity)).mpr (by nlinarith[mj R]))) _
private def e6 {d:C3→Prop} (G:al d)
 (e:C3) (z:C3):ℝ:=
 open Classical in
 if hz:z∈ca G then
  ‖fderiv ℂ hz.choose_spec.choose_spec.choose z e‖^2/
   (jO*(1+jL (hz.choose_spec.choose_spec.choose z))^2)
 else 0
private lemma cI {α e:Type*} [TopologicalSpace α] [MeasurableSpace α]
 [OpensMeasurableSpace α] [TopologicalSpace e] [MeasurableSpace e] [BorelSpace e] [Zero e]
 {U:Set α} (j:IsOpen U) {f:α→e} (l:kd f U) (h0:∀x,x∉U→f x=0):
 Measurable f:=by
 refine measurable_of_isOpen fun V t=> ?_
 obtain⟨W,h,o⟩:=continuousOn_iff'.mp l V t
 have d:∀x∈U,f x∈V↔x∈W:=fun x hx=>by
  have h1:=Set.ext_iff.mp o x;simp only[mem_inter_iff,mQ,hx,and_true] at h1;exact h1
 by_cases i:(0:e)∈V
 · rw[show f ⁻¹' V=(W∩U)∪Uᶜ from Set.ext fun x=>by
    by_cases hx:x∈U<;>simp[hx,d,h0,i]]
   exact (h.inter j).measurableSet.union j.measurableSet.compl
 · rw[show f ⁻¹' V=W∩U from Set.ext fun x=>by
    by_cases hx:x∈U<;>simp[hx,d,h0,i]]
   exact (h.inter j).measurableSet
private lemma dx {t:C3→Prop} (G:al t)
 {z w:C3} {ρ:ℝ} {b:Bool} {h:C3→ℂ} (hc:bL G z ρ b h)
 (hw:w∈jE z ρ) (d:C3):
 e6 G d w=‖fderiv ℂ h w d‖^2/(jO*(1+jL (h w))^2):=by
 have ac:∀i j,aI G i j w=cP h w i j:=be G hc hw
 have o:w∈ca G:=by
  obtain⟨δ,hδ,l⟩:=jW.mp j6 w hw;exact⟨δ,b,h,hδ,hc.2.1.mono l,fun ab x hx=>hc.2.2 ab x (l hx)⟩
 have e:∀f:C3→ℂ,‖fderiv ℂ f w d‖^2/(jO*(1+jL (f w))^2)=
  (∑ i:Fin 3,∑ j:Fin 3,d i*cP f w i j*star (d j)).re:=fun f=>by
  have hv:fderiv ℂ f w d=∑ i:Fin 3,d i*fderiv ℂ f w (Pi.single i 1):=by
   conv_lhs=>rw[show d=∑ i:Fin 3,d i•Pi.single i (1:ℂ) from
    funext fun k=>by simp[Finset.sum_apply,Pi.single_apply]]
   simp[map_sum,map_smul,smul_eq_mul]
  have hn:((‖fderiv ℂ f w d‖^2:ℝ):ℂ)=∑ i:Fin 3,∑ j:Fin 3,d i*(fderiv ℂ f w (Pi.single i 1)*
    star (fderiv ℂ f w (Pi.single j 1)))*star (d j):=by
   rw[←o8,normSq_eq_conj_mul_self,lw,hv,oe,sum_mul];refine ks rfl fun i _=> ?_
   rw[mK];refine ks rfl fun j _=> ?_;simp[map_mul];ring
  have hd:(((‖fderiv ℂ f w d‖^2/(jO*(1+jL (f w))^2):ℝ)):ℂ)=
   ∑ i:Fin 3,∑ j:Fin 3,d i*cP f w i j*star (d j):=by
   rw[ofReal_div,hn,ofReal_mul,ofReal_pow,rR];refine ks rfl fun i _=> ?_
   rw[rR];refine ks rfl fun j _=> ?_;dsimp only[cP];push_cast;ring
  have hr:=jF Complex.re hd;rwa [rl] at hr
 unfold e6;rw[kf o,e,e];congr 1;refine ks rfl fun i _=>ks rfl fun j _=> ?_
 have:=ac i j;unfold aI at this;rw[kf o] at this;rw[this]
private lemma dD {d:C3→Prop} (G:al d) (j:C3):
 Measurable (e6 G j):=by
 have e:kd (e6 G j) (ca G):=by
  intro z hz;rcases hz with ⟨ρ,b,h,i⟩
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_
   (jU (se (jB i.1)) fun w hw=>(dx G i hw j).symm))
  have o:=((ContinuousLinearMap.apply ℂ ℂ j).continuous.continuousAt).comp
   ((b9 j6 i.2.1).continuousAt (se (jB i.1)))
  have l:=i.2.1.continuousOn.continuousAt (se (jB i.1))
  exact (continuous_norm.continuousAt.comp o |>.pow 2).div
   (k4.mul ((k4.add (continuous_normSq.continuousAt.comp l)).pow 2))
   (kE lj (lg 2 (by linarith[n8 (h z)])))
 exact cI (f:=e6 G j) (dL G) e fun z hz=>by unfold e6;exact pP hz
private lemma gC {d h:Type*} [NormedAddCommGroup d] [NormedSpace ℝ d]
 [FiniteDimensional ℝ d] [MeasureSpace d] [BorelSpace d] [Measure.IsAddHaarMeasure (volume:Measure
   d)]
 [NormedAddCommGroup h] [NormedSpace ℝ h] [FiniteDimensional ℝ h]
 [MeasureSpace h] [BorelSpace h] [Measure.IsAddHaarMeasure (volume:Measure h)] (e:d ≃L[ℝ] h):
 ∃c:ENNReal,0<c∧c<⊤∧Measure.map e (volume:Measure d)=c•(volume:Measure h):=by
 let _ :Measure.IsAddHaarMeasure (Measure.map e (volume:Measure d)):=
  e.toLinearEquiv.isAddHaarMeasure_map volume e.continuous e.symm.continuous
 let c:=Measure.addHaarScalarFactor (Measure.map e (volume:Measure d)) (volume:Measure h)
 refine⟨ENNReal.ofNNReal c,ENNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
   _ _),
  ENNReal.coe_lt_top, ?_⟩
 ext S _;change _ =ENNReal.ofNNReal c*_;rw[Measure.isAddLeftInvariant_eq_smul (Measure.map e (
   volume:Measure d)) volume,p7];rfl
private lemma dR {i d:Type*} [NormedAddCommGroup i] [NormedSpace ℝ i]
 [FiniteDimensional ℝ i] [MeasureSpace i] [BorelSpace i] [Measure.IsAddHaarMeasure (volume:Measure
   i)]
 [NormedAddCommGroup d] [NormedSpace ℝ d] [FiniteDimensional ℝ d]
 [MeasureSpace d] [BorelSpace d] [Measure.IsAddHaarMeasure (volume:Measure d)] (e:i ≃L[ℝ] d):
 ∃c:ENNReal,0<c∧c<⊤∧∀(S:Set i) (f:d→ENNReal),
  MeasurableSet S→ Measurable f→(∫⁻ x in S,f (e x))=c*∫⁻ y in e '' S,f y:=by
 obtain⟨c,z,t,l⟩:=gC e;refine⟨c,z,t,fun S f hS hf=> ?_⟩
 have j:Measure.map e (volume.restrict S)=c•volume.restrict (e '' S):=by
  ext T hT
  have o:MeasurableSet (e '' S):=e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  rw[rK e.continuous.measurable hT,Measure.restrict_apply (e.continuous.measurable hT),
   p7,Measure.restrict_apply hT,kh,
   show e ⁻¹' T∩S=e ⁻¹' (T∩e '' S) by ext;simp[e.injective.eq_iff],
   ←rK e.continuous.measurable (hT.inter o),l,p7,kh]
 have h:=(lintegral_map hf e.continuous.measurable (μ:=volume.restrict S)).symm
 rwa [j,lintegral_smul_measure,kh] at h
private lemma fc {j:C3→Prop} (G:al j)
 {d p:C3} {o:ℝ} (hδ:0<o) (b:Bool) {h:C3→ℂ}
 (hh:j7 h (jE p o)) (e:jE p o⊆jE d (G.rad d))
 (i:∀x∈jE p o,if b then G.v d x=h x*G.u d x else G.u d x=h x*G.v d x):
 bL G p o b h:=by
 refine⟨hδ,hh,fun z' z hz l=> ?_⟩
 have ak:=kI (se hz) (se l);have ac:=hh.continuousOn.continuousAt (se hz)
 have ab:=(G.uh z').continuousOn.continuousAt (se l)
 have t:=(G.vh z').continuousOn.continuousAt (se l)
 cases b<;>simp only[kl,↓reduceIte] at i ⊢
 · exact jY.mp (b3 G (e hz) (g:=fun x=>G.u z' x - h x*G.v z' x) (ab.sub (ac.mul t))
    (kA ak fun x ⟨x1,x2⟩ hv=>jY.mpr (k2 hv
     (by rw[G.cp z' d x x2 (e x1),i x x1];ring))))
 · exact jY.mp (b3 G (e hz) (g:=fun x=>G.v z' x - h x*G.u z' x) (t.sub (ac.mul ab))
    (kA ak fun x ⟨x1,x2⟩ hv=>jY.mpr (k2
     (fun h0:G.u d x=0=>hv (by rw[i x x1,h0,lc]))
     (by linear_combination -(G.cp z' d x x2 (e x1))+G.u z' x*i x x1))))
private lemma dE {fr:C3→Prop} (G:al fr)
 (l:C3) (L:C3 ≃L[ℂ] C3) {R:ℝ} (hR:0<R)
 (gj:∀p:ℂ ×(Fin 2→ℂ),p∈jE 0 R×ˢ jE 0 R→ l+L (Fin.cons p.1 p.2)∈jE l (G.rad l))
 (f3:∃w∈jE (0:ℂ) R,G.u l (l+L (Fin.cons w 0))≠0)
 (f2:∃w∈jE (0:ℂ) R,G.v l (l+L (Fin.cons w 0))≠0):
 ∃ ε>0,bw ((ca G)ᶜ∩jE l ε)∧(∫⁻ z in jE l ε,jH (e6 G (L (Pi.single 0 1)) z))<⊤:=by
 let E2:=Fin 2→ℂ;let t:ℂ × E2→C3:=fun p=>l+L (Fin.cons p.1 p.2)
 have dP:Differentiable ℂ t:=fun p=>(L.toContinuousLinearMap.differentiableAt.comp p
   (differentiableAt_pi.mpr (Fin.cases differentiableAt_fst fun j=>
    ((differentiable_apply j:Differentiable ℂ fun y:E2=>y j).differentiableAt.comp p
      mT)))).const_add l
 obtain⟨ru,su,hl,hF,hk,hi,Pu0,qu,hb,ha,hL,eh,hS⟩:=dB hR hR ((G.uh l).comp dP.differentiableOn gj) f3
 obtain⟨rv,sv,hI,hE,ir,iq,Pv0,qv,g2,g1,hJ,ef,hQ⟩:=dB hR hR ((G.vh l).comp dP.differentiableOn gj) f2
 let s:=min su sv;have hs:0<s:=ot hF hE;let rm:=min ru rv;have hm:0<rm:=ot hl hI
 have ch:∀{s0:ℝ} (es:s≤s0) (P:kn (ay E2 s0)) (y:jE (0:E2) s),
  (P.map (b7 es)).map (af y)=P.map (af ⟨y.1,jG es y.2⟩):=
  fun es P y=>by rw[p6];congr 1;ext a;exact kf (jG es y.2)
 obtain⟨D,Pu,Pv,Δ,_,h5,h4,ez,ew,hΔ,h2⟩:=fS hs (lt_max_of_lt_left hl)
   (Pu0.map (b7 (kb su sv))) (Pv0.map (b7 (ke su sv)))
   (hb.map _) (g2.map _)
   (fun y w h=>(ha _ w (by rwa [←ch (kb _ _) Pu0 y])).trans_le (l7 _ _))
   (fun y w h=>(g1 _ w (by rwa [←ch (ke _ _) Pv0 y])).trans_le (kW _ _))
 let r':=rm/2;let s':=s/2;have ht:0<r':=mN hm;have hj:0<s':=mN hs
 have eM:j7 qu (jE 0 rm×ˢ jE 0 s):=hL.mono (oR (jG (kb _ _)) (jG (kb _ _)))
 have eH:j7 qv (jE 0 rm×ˢ jE 0 s):=hJ.mono (oR (jG (ke _ _)) (jG (ke _ _)))
 have dj:∀p∈jE (0:ℂ) rm×ˢ jE (0:E2) s,qu p≠0:=fun p hp=>
  eh p.1 (jG (kb _ _) hp.1) p.2 (jG (kb _ _) hp.2)
 have df:∀p∈jE (0:ℂ) rm×ˢ jE (0:E2) s,qv p≠0:=fun p hp=>
  ef p.1 (jG (ke _ _) hp.1) p.2 (jG (ke _ _) hp.2)
 let Q:ℂ × E2→ℂ:=fun p=>qu p/qv p
 have a2:j7 Q (jE 0 rm×ˢ jE 0 s):=(eM.mul (eH.inv df)).congr fun _ _=>(lD _ _).symm
 have hK:nX (nC (0:ℂ) r'×ˢ nC (0:E2) s'):=(l6 0 r').prod (l6 0 s')
 have ds:nC (0:ℂ) r'×ˢ nC (0:E2) s'⊆jE 0 rm×ˢ jE 0 s:=oR (mi (n3 hm)) (mi (n3 hs))
 have bp:jE (0:ℂ) r'×ˢ jE (0:E2) s'⊆jE 0 rm×ˢ jE 0 s:=(oR kt kt).trans ds
 obtain⟨e1,dv,gf⟩:=hK.exists_isMinOn ⟨(0,0),nb ht.le,nb hj.le⟩
  (continuous_norm.comp_continuousOn (a2.continuousOn.mono ds))
 have er:0<‖Q e1‖:=lR.mpr (og (dj _ (ds dv)) (df _ (ds dv)))
 obtain⟨ij,h6⟩:=hK.exists_bound_of_continuousOn (a2.continuousOn.mono ds)
 obtain⟨ik,h7⟩:=hK.exists_bound_of_continuousOn
  ((e4 (j6.prod j6) a2).continuousOn.mono ds)
 let MQ:=max ij 0;let CQ:=max ik 0;let c0:=min 1 (‖Q e1‖^2)
 let o:C3→ℂ × E2:=fun z=>(L.symm (z - l) 0,fun i=>L.symm (z - l) i.succ)
 have dr:Differentiable ℂ o:=fun z=>let d:=L.symm.differentiableAt.comp z (jX.sub_const l)
  ((((differentiable_apply (0:Fin 3):Differentiable ℂ fun y:C3=>y 0).differentiableAt.comp z
    d).prodMk
   (differentiableAt_pi.mpr fun i=>(differentiable_apply i.succ:Differentiable ℂ fun y:C3=>y
     i.succ).differentiableAt.comp z d)))
 have bc:∀z,t (o z)=z:=fun z=>by
  dsimp[t,o];rw[show Fin.cons (L.symm (z - l) 0) (fun i:Fin 2=>L.symm (z - l) i.succ)=L.symm (z - l)
   from funext (Fin.cases rfl fun _=>rfl),L.apply_symm_apply,lE]
 have ak:∀p,o (t p)=p:=fun p=>by
  dsimp[t,o];rw[lO,L.symm_apply_apply];ext<;>simp
 let ab:kn (ay E2 s)→ℂ × E2→ℂ:=fun F q=>∑ k∈kQ (F.natDegree+1),aa (F.coeff k) q.2*q.1^k
 have ac:∀F (q:ℂ × E2) (hq:q.2∈jE 0 s),ab F q=(F.map (af ⟨q.2,hq⟩)).eval q.1:=
  fun F q hq=>by rw[eval_map,oE];exact ks rfl fun k _=>by dsimp[af];unfold aa;rw[kf hq]
 have bq:∀F,j7 (ab F) (jE 0 rm×ˢ jE 0 s):=fun F q hq=>(DifferentiableAt.fun_sum fun k _=>
   (((F.coeff k).2.differentiableAt (se hq.2)).comp q mT).mul
    (differentiableAt_fst.pow k)).differentiableWithinAt
 have ho:∀q∈jE (0:ℂ) r'×ˢ jE (0:E2) s',
  G.u l (t q)*(ab Pv q*qv q)=G.v l (t q)*(ab Pu q*qu q):=fun q hq=>by
  obtain⟨hu,c1⟩:=bp hq;have eu:=hS q.1 (jG (kb _ _) hu) ⟨q.2,jG (kb _ _) c1⟩
  have ev:=hQ q.1 (jG (ke _ _) hu) ⟨q.2,jG (ke _ _) c1⟩
  rw[show G.u l (t q)=_ from eu,show G.v l (t q)=_ from ev,←ch (kb _ _) Pu0 ⟨q.2,c1⟩,←ch (ke _ _)
    Pv0 ⟨q.2,c1⟩,
   ac Pv q c1,ac Pu q c1]
  change ((Pu0.map (b7 (kb su sv))).map (af ⟨q.2,c1⟩)).eval q.1*_ *_ =
   ((Pv0.map (b7 (ke su sv))).map (af ⟨q.2,c1⟩)).eval q.1*_ *_
  rw[ez,ew];simp only[k0,lL];ring
 have hx:∀p∈jE (0:ℂ) r'×ˢ jE (0:E2) s',∀b:Bool,(if b then ab Pu p else ab Pv p)≠0→
  ∃ δ>0,bL G (t p) δ b ((if b then fun q=>ab Pv q/ab Pu q*(qv q/qu q)
   else fun q=>ab Pu q/ab Pv q*Q q)∘o):=fun p hp b hO=>by
  have hM:kp (fun z=>(if b then ab Pu else ab Pv) (o z)) (t p):=
   ContinuousAt.comp (g:=if b then ab Pu else ab Pv)
    ((by
     cases b<;>exact bq _ :j7 _ _).continuousOn.continuousAt
     ((j6.prod j6).mem_nhds (by rw[ak];exact bp hp))) dr.continuous.continuousAt
  obtain⟨δ,hδ,cX⟩:=jM.mp (kI
   (((j6.prod j6).preimage dr.continuous).mem_nhds (show o (t p)∈_ by rwa [ak]))
   (hM.eventually_ne (show (if b then ab Pu else ab Pv) (o (t p))≠0 by
     rw[ak];cases b<;>simpa using hO)))
  refine⟨δ,hδ,fc G hδ b (fun z hz=> ?_)
   (fun z hz=>by
    rw[←bc z];obtain⟨h1,_⟩:=bp (cX hz).1
    exact gj _ ⟨jG ((kb _ _).trans hk.le) h1,jG ((kb _ _).trans hi.le) (bp (cX hz).1).2⟩)
   (fun z hz=> ?_)⟩
  · obtain⟨ct,bZ⟩:=cX hz;have cT:=(j6.prod j6).mem_nhds (bp ct)
    refine (DifferentiableAt.comp z ?_ (dr z)).differentiableWithinAt
    cases b<;>simp only[kl,↓reduceIte] at bZ ⊢
    · have d1:jV (fun q=>ab Pu q/ab Pv q) (o z):=(((bq Pu).differentiableAt cT).mul (((bq
        Pv).differentiableAt cT).inv bZ)).congr_of_eventuallyEq (kx fun _=>(lD _ _).symm)
      exact d1.mul (a2.differentiableAt cT)
    · have d1:jV (fun q=>ab Pv q/ab Pu q) (o z):=(((bq Pv).differentiableAt cT).mul (((bq
        Pu).differentiableAt cT).inv bZ)).congr_of_eventuallyEq (kx fun _=>(lD _ _).symm)
      have d2:jV (fun q=>qv q/qu q) (o z):=((eH.differentiableAt cT).mul ((eM.differentiableAt
        cT).inv (dj _ (bp ct)))).congr_of_eventuallyEq (kx fun _=>(lD _ _).symm)
      exact d1.mul d2
  · obtain⟨ct,bZ⟩:=cX hz;have hr:=bc z▸ho (o z) ct
    cases b<;>simp only[Function.comp_apply,Q,kl,↓reduceIte] at bZ ⊢
    · exact k2 (kE bZ (df _ (bp ct)))
       (hr.trans (show _ *_ =G.v l z*(ab Pu (o z)*qu (o z)) by
         rw[div_mul_div_comm,lw _ (G.v l z),kU,lS _ (kE bZ (df _ (bp ct)))]).symm)
    · exact k2 (kE bZ (dj _ (bp ct)))
       (hr.symm.trans (show _ *_ =G.u l z*(ab Pv (o z)*qv (o z)) by
         rw[div_mul_div_comm,lw _ (G.u l z),kU,lS _ (kE bZ (dj _ (bp ct)))]).symm)
 let K1:=2*MQ^2/c0^2;let K2:=2*CQ^2/(jO*c0^2)
 have h3:∀(p:ℂ × E2) (hp:p∈jE (0:ℂ) r'×ˢ jE (0:E2) s'),let y:jE (0:E2) s:=⟨p.2,(bp hp).2⟩
  ((Pv.map (af y)).eval p.1≠0→ t p∈ca G∧
   let a1:ℂ→ℂ:=fun w=>(Pu.map (af y)).eval w/(Pv.map (af y)).eval w
   e6 G (L (Pi.single 0 1)) (t p)≤K1*(‖deriv a1 p.1‖^2/(jO*(1+jL (a1 p.1))^2))+K2)∧
  ((Pu.map (af y)).eval p.1≠0→ t p∈ca G):=by
  intro p hp y
  refine⟨fun hf=> ?_,fun hC=>let ⟨δ,_,hc⟩:=hx p hp true (by
    simpa[ac Pu p y.2] using hC);⟨δ,true,_,hc⟩⟩
  obtain⟨δ,hδ,hc⟩:=hx p hp false (by simpa[ac Pv p y.2] using hf)
  refine⟨⟨δ,false,_,hc⟩, ?_⟩
  let a1:ℂ→ℂ:=fun w=>(Pu.map (af y)).eval w/(Pv.map (af y)).eval w;rw[dx G hc (jB hδ)]
  let c2:ℂ × E2→ℂ:=fun q=>ab Pu q/ab Pv q*Q q
  have hγ:jZ (fun w:ℂ=>t (w,p.2)) (L (Pi.single 0 1)) p.1:=by
   have e:(fun w:ℂ=>t (w,p.2))=fun w=>t (0,p.2)+w•L (Pi.single 0 1):=
    funext fun w=>by
      dsimp[t];rw[oa,←map_smul,←kN];congr 2;ext i;exact Fin.cases (by simp) (fun _=>by simp) i
   rw[e];simpa using ((m8 p.1).smul_const (L (Pi.single 0 1))).const_add (t (0,p.2))
  have hG:jZ (fun w=>a1 w*Q (w,p.2)) (fderiv ℂ (c2∘o) (t p) (L (Pi.single 0 1))) p.1:=
   (((hc.2.1.differentiableAt (se (jB hδ))).hasFDerivAt.comp_hasDerivAt p.1
     hγ)).congr_of_eventuallyEq
    (jU (se hp.1) fun w _=>by
     dsimp[Function.comp,c2,a1];rw[ak,ac Pu (w,p.2) y.2,ac Pv (w,p.2) y.2])
  have hZ:=((Pu.map (af y)).differentiableAt.div (Pv.map (af y)).differentiableAt hf).hasDerivAt
  have ia:=(((a2.differentiableAt ((j6.prod j6).mem_nhds (bp hp))).hasFDerivAt.comp_hasDerivAt p.1
   ((m8 p.1).prodMk (qg p.1 p.2)))).differentiableAt.hasDerivAt
  have gb:p∈nC 0 r'×ˢ nC 0 s':=⟨kt hp.1,kt hp.2⟩
  have hB:(c2∘o) (t p)=a1 p.1*Q p:=by
   dsimp[Function.comp,c2,a1];rw[ak,ac Pu p y.2,ac Pv p y.2]
  have hT:=jc er (kW _ _) (kW _ _) (gf gb)
   ((h6 p gb).trans (l7 _ _)) ((h7 p gb).trans (l7 _ _)) (k3 _) (k3 _)
   (show ‖fderiv ℂ (c2∘o) (t p) (L (Pi.single 0 1))‖≤‖deriv a1 p.1‖*‖Q p‖+‖a1 p.1‖*‖deriv (fun w=>Q
     (w,p.2)) p.1‖ from (hG.unique (hZ.mul ia))▸(mq _ _).trans_eq (by rw[mw,mw];rfl)) (k3 _)
  have ih:jL ((c2∘o) (t p))=(‖a1 p.1‖*‖Q p‖)^2:=by rw[hB,o8,mw]
  have ig:jL (a1 p.1)=‖a1 p.1‖^2:=o8 _
  have h0:‖fderiv ℂ (c2∘o) (t p) (L (Pi.single 0 1))‖^2/(jO*(1+jL ((c2∘o) (t p)))^2)≤K1*(‖deriv a1
    p.1‖^2/(jO*(1+jL (a1 p.1))^2))+K2:=by rw[ih,ig];exact hT
  exact h0
 obtain⟨ε,hε,e2⟩:=jW.mp
  ((j6.prod j6:IsOpen (jE (0:ℂ) r'×ˢ jE (0:E2) s')).preimage dr.continuous)
  l ⟨by
    simp[o,ht],by
     change (fun i:Fin 2=>L.symm (l - l) i.succ)∈jE 0 s';simp[sub_self,show (fun _ :Fin 2=>(0:ℂ))=0
     from rfl,hj]⟩
 refine⟨ε,hε,bz (fun z ⟨hn,hzb⟩=> ?_) (eK
  (fp hs Pu h5 Δ hΔ) ((LipschitzWith.of_dist_le_mul fun a b=>by
    simp[dist_eq_norm]:LipschitzWith 1 fun x=>l+x).comp L.lipschitz)), ?_⟩
 · have hp:=e2 hzb;have hc:=bc z▸h3 (o z) hp
   have hg:=ln.mp fun h=>hn (hc.2 h)
   exact⟨L.symm (z - l),⟨(bp hp).2,h2 _ _ hg (ln.mp fun h=>hn (hc.1 h).1),hg⟩,by simp⟩
 · let eR:C3 ≃L[ℝ] C3:=L.restrictScalars ℝ
   let b1:Set C3:={x | x 0∈jE (0:ℂ) r'∧(fun i:Fin 2=>x i.succ)∈jE (0:E2) s'}
   have ie:IsOpen {x:C3 | x 0∈jE (0:ℂ) r'}:=j6.preimage (oo 0)
   have ic:IsOpen {x:C3 | (fun i:Fin 2=>x i.succ)∈jE (0:E2) s'}:=j6.preimage (continuous_pi fun i=>
     oo i.succ)
   have hV:MeasurableSet b1:=(ie.inter ic).measurableSet
   let b2:C3→ENNReal:=fun z=>jH (e6 G (L (Pi.single 0 1)) z)
   have hv:Measurable b2:=(dD G _).ennreal_ofReal;obtain⟨c,hU,_,hH⟩:=dR eR
   have hh:jE l ε⊆(fun x=>l+eR x) '' b1:=fun z hz=>⟨L.symm (z - l),e2 hz,by simp[eR]⟩
   have hD:(∫⁻ z in (fun x=>l+eR x) '' b1,b2 z)=∫⁻ y in eR '' b1,b2 (l+y):=by
    rw[show (fun x=>l+eR x) '' b1=(fun y=>l+y) '' (eR '' b1) from (Set.image_image (fun y=>l+y) eR
      b1).symm]
    exact ((measurePreserving_add_left volume l).setLIntegral_comp_emb (MeasurableEquiv.addLeft
      l).measurableEmbedding b2 (eR '' b1)).symm
   refine lG (r7 hh) ?_;rw[hD]
   suffices ea:(∫⁻ x in b1,b2 (l+eR x))<⊤ by
    rw[hH b1 (fun y=>b2 (l+y)) hV (hv.comp (measurable_const_add l))] at ea
    by_contra h;rw[top_unique (not_lt.mp h),ENNReal.mul_top hU.ne'] at ea;exact lt_irrefl _ ea
   let e0:=(MeasurableEquiv.piFinSuccAbove (fun _ :Fin 3=>ℂ) 0).symm
   have g0:∀p:ℂ × E2,e0 p=Fin.cons p.1 p.2:=fun _=>funext (Fin.cases rfl fun _=>rfl)
   have hW:e0 '' (jE (0:ℂ) r'×ˢ jE (0:E2) s')=b1:=Set.ext fun x=>⟨by
     rintro⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩;simp only[g0];exact⟨hw,hy⟩,
     fun h=>⟨(x 0,fun i=>x i.succ),h,(g0 _).trans (funext (Fin.cases rfl fun _=>rfl))⟩⟩
   rw[←hW,←(rQ (fun _ :Fin 3=>ℂ) 0).symm.setLIntegral_comp_emb e0.measurableEmbedding]
   have h1:(∫⁻ p in jE (0:ℂ) r'×ˢ jE (0:E2) s',b2 ((fun x=>l+eR x) (e0 p)))=
    ∫⁻ p,b2 (t p) ∂((volume.prod volume).restrict (jE (0:ℂ) r'×ˢ jE (0:E2) s')):=
    q5 (nO.prod nO) fun p _=>by dsimp[t];rw[g0];rfl
   rw[h1,←mP,lintegral_prod_symm (fun p=>b2 (t p)) (hv.comp dP.continuous.measurable).aemeasurable]
   let d:=max Pu.natDegree Pv.natDegree;let Ms:ENNReal:=jH K1*(d*jH jO)+jH K2*volume (jE (0:ℂ) r')
   refine lG ((setLIntegral_mono_ae' nO (kx fun y hy=>show _ ≤Ms from ?_)).trans
    (by
     rw[setLIntegral_const])) (nP (pA.mpr
     ⟨nP oJ (nP (ENNReal.natCast_lt_top d) oJ),nP oJ measure_ball_lt_top⟩) measure_ball_lt_top)
   let ys:jE (0:E2) s:=⟨y,jG (n3 hs).le hy⟩;let Puy:=Pu.map (af ys);let Pvy:=Pv.map (af ys)
   have eU:Pvy≠0:=(h4.map _).ne_zero;let a1:ℂ→ℂ:=fun w=>Puy.eval w/Pvy.eval w
   have hY:volume {w:ℂ | Pvy.eval w=0}=0:=Set.Finite.measure_zero
    (Pvy.roots.toFinset.finite_toSet.subset fun w hw=>mO.mpr ((qj eU).mpr hw)) _
   have hX:(fun w=>b2 (t (w,y))) ≤ᵐ[volume.restrict (jE 0 r')] fun w=>
    jH K1*jH (‖deriv a1 w‖^2/(jO*(1+jL (a1 w))^2))+jH K2:=
    (ae_restrict_iff' nO).mpr (mA (fun w h=>kr fun hN=>h (fun hA=>by
     refine (n7 ((h3 (w,y) ⟨hA,hy⟩).1 hN).2).trans ?_
     rw[ENNReal.ofReal_add (by positivity) (by positivity),lr (by positivity)])) hY)
   have hP:Measurable fun w=>jH (‖deriv a1 w‖^2/(jO*(1+jL (a1 w))^2)):=
    (((measurable_deriv a1).norm.pow_const 2).div (ql.mul ((ql.add
     (continuous_normSq.measurable.comp (Puy.continuous.measurable.div
       Pvy.continuous.measurable))).pow_const 2))).ennreal_ofReal
   refine (lintegral_mono_ae hX).trans ?_
   rw[lintegral_add_right _ ql,po _ hP,lintegral_const,Measure.restrict_apply_univ]
   exact oh (jQ (eY Puy Pvy d
    (qi.trans (l7 _ _)) (qi.trans (kW _ _))
    eU _ j6) bot_le) mE
private lemma cz {d:C3→Prop} (G:al d)
 (i j:Fin 3):Measurable (aI G i j):=by
 exact cI (f:=aI G i j) (dL G)
  (eL G i j)
  fun z hz=>by unfold aI;exact pP hz
private def gm (h:Fin 3→C3)
 (hξ:∀l:Fin 3,‖h l - Pi.single l 1‖<(1/4:ℝ)):C3 ≃L[ℂ] C3:=by
 let A:C3 →ₗ[ℂ] C3:=
  {
   toFun:=fun x=>∑ m:Fin 3,x m•h m
   map_add':=fun x y=>by simp[add_smul,sum_add_distrib]
   map_smul':=fun c x=>by simp[mul_smul,Finset.smul_sum]}
 have d:kT A:=by
  intro x y i;have h0:A (x - y)=0:=by rw[ml,i,o9]
  by_contra hne;have o:0<‖x - y‖:=lR.mpr (lo.mpr hne)
  have e:A (x - y) - (x - y)=∑ m:Fin 3,(x - y) m•(h m - Pi.single m 1):=by
   ext j;simp[A,Finset.sum_apply,Pi.single_apply,mul_sub,sum_sub_distrib]
  have t:‖x - y‖≤(3/4:ℝ)*‖x - y‖:=by
   calc ‖x - y‖=‖A (x - y) - (x - y)‖:=by rw[h0,zero_sub,qp]
        _ ≤∑ m:Fin 3,‖(x - y) m•(h m - Pi.single m 1)‖:=by rw[e];exact pI _ _
        _ ≤∑ _m:Fin 3,‖x - y‖*(1/4:ℝ):=nQ fun m _=>by
         rw[nm];exact mo (pe (x - y) m) (hξ m).le (k3 _) (k3 _)
        _ =(3/4:ℝ)*‖x - y‖:=by simp;ring
  linarith
 exact (LinearEquiv.ofBijective A ⟨d,LinearMap.injective_iff_surjective.mp
   d⟩).toContinuousLinearEquiv
private lemma gv (d:Fin 3→C3)
 (hξ:∀l:Fin 3,‖d l - Pi.single l 1‖<(1/4:ℝ)) (l:Fin 3):
 gm d hξ (Pi.single l 1)=d l:=by
 change ∑ m:Fin 3,(Pi.single l (1:ℂ):C3) m•d m=d l
 rw[qc l (fun m _ hm=>by
  simp[Pi.single_eq_of_ne hm])
  (fun h=>(h (kD l)).elim),Pi.single_eq_same,n5]
private lemma gn (d:Fin 3→C3)
 (hξ:∀l:Fin 3,‖d l - Pi.single l 1‖<(1/4:ℝ)) (x:C3):
 ‖gm d hξ x‖≤4*‖x‖:=by
 have e:∀m:Fin 3,‖d m‖≤(5/4:ℝ):=fun m=>by
  have h1:=mq (Pi.single m (1:ℂ):C3) (d m - Pi.single m 1)
  have h2:‖(Pi.single m (1:ℂ):C3)‖≤1:=(n9 l8).mpr fun j=>by by_cases h:j=m<;>simp[h]
  simp only[lE] at h1;linarith[hξ m]
 change ‖∑ m:Fin 3,x m•d m‖≤4*‖x‖
 calc ‖∑ m:Fin 3,x m•d m‖≤∑ m:Fin 3,‖x m•d m‖:=pI _ _
      _ ≤∑ _m:Fin 3,‖x‖*(5/4:ℝ):=nQ fun m _=>by
       rw[nm];exact mo (pe x m) (e m) (k3 _) (k3 _)
      _ =(15/4:ℝ)*‖x‖:=by simp;ring
      _ ≤4*‖x‖:=by linarith[k3 x]
private lemma ee {ac:C3→Prop} (G:al ac):
 bw (ca G)ᶜ∧∀(K:Set C3),nX K→∀i j:Fin 3,IntegrableOn (aI G i j) K volume:=by
 have c1:∀d:C3,∃ ε>0,bw ((ca G)ᶜ∩jE d ε)∧∀i j:Fin 3,(∫⁻ z in jE d ε,jH ‖aI G i j z‖)<⊤:=fun d=>by
  by_cases a1:∀w∈jE d (G.rad d),G.u d w=0
  · have dj:=fc G (G.rp d) false (kM 0)
     Set.Subset.rfl fun x hx=>by simp[a1 x hx]
    refine⟨G.rad d,G.rp d,bz (fun w ⟨hn,hw⟩=>(hn (by
      obtain⟨δ,hδ,hs⟩:=jW.mp j6 w hw;exact⟨δ,false,0,hδ,kM 0,fun bp x hx=>dj.2.2 bp x (hs
       hx)⟩)).elim) fB,fun i j=> ?_⟩
    rw[q5 nO fun w hw=>show jH ‖aI G i j w‖=0 by
     rw[be G dj hw];simp[cP],lintegral_zero]
    exact ENNReal.zero_lt_top
  push Not at a1;obtain⟨wu,ak,cp⟩:=a1
  have ea:∃w∈jE d (G.rad d),G.u d w*G.v d w≠0:=by
   obtain⟨δ,hδ,hb⟩:=jM.mp (kI (se ak)
    (((G.uh d).continuousOn.continuousAt (se ak)).eventually_ne cp))
   obtain⟨w,hw,hv⟩:=a7 (G.vh d) (G.vz d) hδ ak;exact⟨w,(hb hw).1,kE (hb hw).2 hv⟩
  let c:=G.rad d/20;let R:=G.rad d/16;have hc:0<c:=pN (G.rp d) (by norm_num)
  have hR:0<R:=pN (G.rp d) (by norm_num)
  have hξe:∀l:Fin 3,∃o:C3,‖o - Pi.single l 1‖<1/4∧G.u d (d+(c:ℂ)•o)≠0∧G.v d (d+(c:ℂ)•o)≠0:=fun l=>by
   have ed:‖(Pi.single l (1:ℂ):C3)‖≤1:=(n9 l8).mpr fun j=>by by_cases h:j=l<;>simp[h]
   have ev:d+(c:ℂ)•(Pi.single l 1:C3)∈jE d (G.rad d):=by
    rw[kg,lO,nm,mu,lN hc.le];have :c<G.rad d:=by dsimp[c];linarith[G.rp d]
    nlinarith[mul_le_of_le_one_right hc.le ed]
   obtain⟨p,hp,c0⟩:=a7 ((G.uh d).mul (G.vh d)) ea (by linarith:0<c/4) ev
   have cX:(c:ℂ)≠0:=nq.mpr hc.ne'
   have ct:d+(c:ℂ)•((c:ℂ)⁻¹•(p - d))=p:=by simp[smul_smul,mul_inv_cancel₀ cX]
   refine⟨(c:ℂ)⁻¹•(p - d), ?_,by rw[ct];exact ro c0,by rw[ct];exact right_ne_zero_of_mul c0⟩
   have he:(c:ℂ)⁻¹•(p - d) - (Pi.single l 1:C3)=(c:ℂ)⁻¹•(p - (d+(c:ℂ)•Pi.single l 1)):=by
    have :p - (d+(c:ℂ)•(Pi.single l 1:C3))=(p - d) - (c:ℂ)•Pi.single l 1:=by abel
    simp only[this,smul_sub,smul_smul,kG cX,n5]
   rw[he,nm,oW,mu,lN hc.le,inv_mul_lt_iff₀ hc]
   have:=kg.mp hp;linarith
  choose o hξ bZ bq using hξe
  let EA:=gm o hξ
  have eu:∀l:Fin 3,∃ ε>0,bw ((ca G)ᶜ∩jE d ε)∧(∫⁻ z in jE d ε,jH (e6 G (o l) z))<⊤:=fun l=>by
   let sw:C3 ≃L[ℂ] C3:=(LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0:Fin 3)
     l)).toContinuousLinearEquiv
   let Ll:=sw.trans EA
   have ds:Ll (Pi.single 0 1)=o l:=by
    change EA (fun j=>(Pi.single (0:Fin 3) (1:ℂ):C3) (Equiv.swap 0 l j))=o l
    have es:(fun j=>(Pi.single (0:Fin 3) (1:ℂ):C3) (Equiv.swap 0 l j))=Pi.single l 1:=funext fun
      j=>by
     by_cases hj:j=l
     · subst hj;simp
     · have hn:Equiv.swap 0 l j≠0:=fun e=>hj (by have:=jF (Equiv.swap 0 l) e;simpa using this)
       simp[Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hn]
    rw[es];exact gv o hξ l
   have dr:Ll (Fin.cons (c:ℂ) 0)=(c:ℂ)•o l:=by
    rw[show (Fin.cons (c:ℂ) (0:Fin 2→ℂ):C3)=(c:ℂ)•Pi.single 0 1 from funext (Fin.cases (by
      simp) fun _=>by simp),map_smul,ds]
   have df:(c:ℂ)∈jE (0:ℂ) R:=by
    rw[jN,mu,lN hc.le];dsimp[c,R];linarith[G.rp d]
   obtain⟨ε,hε,h4,a2⟩:=dE G d Ll hR (fun p hp=>by
    rw[kg,lO]
    have hn:‖sw (Fin.cons p.1 p.2)‖≤R:=(n9 hR.le).mpr fun j=>
     Fin.cases (motive:=fun m=>‖(Fin.cons p.1 p.2:C3) m‖≤R) (jN.mp hp.1).le (fun k=>(pe p.2 k).trans
       (jN.mp hp.2).le) (Equiv.swap 0 l j)
    have b1:‖Ll (Fin.cons p.1 p.2)‖≤4*R:=(gn o hξ _).trans (jQ hn (by norm_num))
    have b2:4*R<G.rad d:=by dsimp[R];linarith[G.rp d]
    linarith)
    ⟨c,df,by rw[dr];exact bZ l⟩ ⟨c,df,by rw[dr];exact bq l⟩
   exact⟨ε,hε,h4,by rwa [ds] at a2⟩
  choose ab ch e2 c2 using eu
  let ε:=(Finset.univ:Finset (Fin 3)).inf' Finset.univ_nonempty ab
  have hε:0<ε:=(qJ _).mpr fun l _=>ch l;have cM:∀l,ε≤ab l:=fun l=>rD ab (kD l)
  have cT:∀i,(∫⁻ z in jE d ε,jH (aI G i i z).re)<⊤:=fun i=>by
   let a:=EA.symm (Pi.single i 1)
   have ef:∀z,jH (aI G i i z).re≤∑ l:Fin 3,jH (3*‖a l‖^2)*jH (e6 G (o l) z):=fun z=>by
    rw[←ks rfl fun l (_ :l∈Finset.univ)=>lr (by
     positivity:0≤3*‖a l‖^2),
     ←ENNReal.ofReal_sum_of_nonneg fun l _=>q6 (by
       positivity) (by unfold e6;split_ifs<;>positivity)]
    refine n7 ?_
    by_cases hz:z∈ca G
    · rcases hz with ⟨ρ,b,h,t⟩
      simp only[be G t (jB t.1),cQ,dx G t (jB t.1),←mul_div_assoc,←rR];refine nr ?_ (by positivity)
      have er:‖fderiv ℂ h z (Pi.single i 1)‖≤∑ l:Fin 3,‖a l‖*‖fderiv ℂ h z (o l)‖:=by
       conv_lhs=>rw[←EA.apply_symm_apply (Pi.single i 1),show EA a=∑ l,a l•o l from rfl,oe]
       exact (pI _ _).trans (nQ fun l _=>by rw[map_smul,nm])
      have eb:=md (k3 _) er 2;rw[nS] at eb ⊢
      nlinarith[mj (‖a 0‖*‖fderiv ℂ h z (o 0)‖ - ‖a 1‖*‖fderiv ℂ h z (o 1)‖),
       mj (‖a 1‖*‖fderiv ℂ h z (o 1)‖ - ‖a 2‖*‖fderiv ℂ h z (o 2)‖),
       mj (‖a 0‖*‖fderiv ℂ h z (o 0)‖ - ‖a 2‖*‖fderiv ℂ h z (o 2)‖)]
    · simp[aI,e6,hz]
   refine lG (qO ef) ?_
   have hm:∀l,Measurable fun z=>jH (3*‖a l‖^2)*jH (e6 G (o l) z):=
    fun l=>ql.mul (dD G (o l)).ennreal_ofReal
   have hl:∀l,(∫⁻ z in jE d ε,jH (3*‖a l‖^2)*jH (e6 G (o l) z))<⊤:=fun l=>by
    rw[po _ (dD G _).ennreal_ofReal];exact nP oJ (lG (r7 (jG (cM l))) (c2 l))
   simp_rw[nS]
   exact ((r8 ((hm 0).add (hm 1)) _).trans (jF (· +_) (r8 (hm 0) _))).trans_lt
    (pA.mpr ⟨pA.mpr ⟨hl 0,hl 1⟩,hl 2⟩)
  refine⟨ε,hε,bz (inter_subset_inter_right _ (jG (cM 0))) (e2 0),fun i j=> ?_⟩
  refine lG (qO fun z=>(n7 (gW G i j z)).trans_eq
   (ENNReal.ofReal_add (cY G i z) (cY G j z))) ?_
  rw[r8 (f:=fun z=>jH (aI G i i z).re) (pY.measurable.comp (cz G i i)).ennreal_ofReal]
  exact pA.mpr ⟨cT i,cT j⟩
 choose ε hε h4 a2 using c1
 refine⟨?_,fun K hK i j=>⟨(cz G i j).aestronglyMeasurable, ?_⟩⟩
 · obtain⟨T,e0,ez⟩:=kL (fun z=>jE z (ε z)) fun _=>j6
   have _ :Countable T:=e0.to_subtype;refine bz (S:=(ca G)ᶜ) (fun w hw=> ?_) (b6 fun z:T=>h4 z.1)
   have dP:w∈⋃ z∈T,jE z (ε z):=ez▸jT.mpr ⟨w,jB (hε w)⟩;obtain⟨z,d1,d2⟩:=ng.mp dP
   exact jT.mpr ⟨⟨z,d1⟩,hw,d2⟩
 · obtain⟨F,e1⟩:=hK.elim_finite_subcover (fun z=>jE z (ε z)) (fun _=>j6)
    fun z _=>jT.mpr ⟨z,jB (hε z)⟩
   have ew:∀S:Finset C3,(∫⁻ z in ⋃ w∈S,jE w (ε w),‖aI G i j z‖ₑ)≤∑ w∈S,∫⁻ z in jE w (ε w),‖aI G i j
     z‖ₑ:=fun S=>by
    classical
    exact Finset.induction_on S (by simp) fun a S ha ih=>by
     simp only[Finset.set_biUnion_insert,r5 ha];exact (lintegral_union_le _ _ _).trans (oh mE ih)
   exact lG ((r7 e1).trans (ew F)) (ENNReal.sum_lt_top.mpr fun z _=>by
     simpa only[←ofReal_norm] using a2 z i j)
private lemma dy (k:ℕ):
 an k=Set.univ.pi fun _ :Fin k=>kv (0:ℝ) 1:=by
 rfl
private lemma f1 (k:ℕ):volume (an k)=1:=by
 rw[dy,MeasureTheory.volume_pi,Measure.pi_pi];simp[Real.volume_Icc]
private lemma el {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [CompleteSpace E] {g:(Fin 6→ℝ)→E}
 (ac:∀x:Fin 6→ℝ,∀a:Fin 6,g (x+Pi.single a 1)=g x)
 (a1:∀K:Set (Fin 6→ℝ),nX K→IntegrableOn g K volume)
 (a:Fin 6) (c:ℝ):
 (∫ x in an 6,g (x+c•Pi.single a 1))=∫ x in an 6,g x:=by
 let e:=MeasurableEquiv.piFinSuccAbove (fun _ :Fin 6=>ℝ) a
 have ak:MeasurePreserving e.symm (volume.prod volume) volume:=(rQ (fun _ :Fin 6=>ℝ) a).symm
 have z:e.symm ⁻¹' an 6=kv (0:ℝ) 1×ˢ an 5:=by
  ext ⟨t,y⟩;constructor
  · intro h;refine⟨by simpa[e] using h a,fun j=>by simpa[e] using h (a.succAbove j)⟩
  · rintro⟨ht,hy⟩ i
    exact Fin.succAboveCases a (by simpa[e] using ht) (fun j=>by simpa[e] using hy j) i
 have l:∀t:ℝ,∀y:Fin 5→ℝ,∀d:ℝ,e.symm (t,y)+d•Pi.single a 1=e.symm (t+d,y):=fun t y d=>by
  ext i;exact Fin.succAboveCases a (by simp[e]) (fun j=>by simp[e]) i
 have hK:∀d:ℝ,IntegrableOn (fun p:ℝ ×(Fin 5→ℝ)=>g (e.symm p+d•Pi.single a 1))
  (kv 0 1×ˢ an 5) (volume.prod volume):=fun d=>by
  have hc:nX (an 6):=by
   rw[dy];exact isCompact_univ_pi fun _=>lH
  have bp:nX ((fun x=>x+d•Pi.single a 1) '' an 6):=hc.image (kK.add jD)
  have hi:IntegrableOn (fun x=>g (x+d•Pi.single a 1)) (an 6) volume:=by
   have o:MeasurePreserving (fun x:Fin 6→ℝ=>x+d•Pi.single a 1) volume volume:=pu volume _
   exact ((o.integrableOn_comp_preimage (MeasurableEquiv.addRight _).measurableEmbedding).mpr (a1 _
     bp)).mono_set (pG _ _)
  rw[←z];exact (ak.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hi
 have ab:∀d:ℝ,(∫ x in an 6,g (x+d•Pi.single a 1))=
  ∫ y in an 5,∫ t in kv (0:ℝ) 1,g (e.symm (t+d,y)):=fun d=>by
  have bc:Integrable (fun p:ℝ ×(Fin 5→ℝ)=>g (e.symm p+d•Pi.single a 1)) ((volume.restrict (kv 0
    1)).prod (volume.restrict (an 5))):=by rw[mP];exact hK d
  rw[←ak.setIntegral_preimage_emb e.symm.measurableEmbedding _ (an 6),z,←mP,integral_prod_symm _ bc]
  simp_rw[l]
 have h0:=ab 0;simp only[nt,zero_smul] at h0;rw[ab c,h0]
 refine oK (by rw[dy];exact MeasurableSet.univ_pi fun _=>rN)
  fun y _=> ?_
 rw[qw,qw,←np l8,←np l8]
 have a2:Function.Periodic (fun t:ℝ=>g (e.symm (t,y))) 1:=fun t=>by
  dsimp only;rw[←l t y 1,n5];exact ac _ a
 rw[integral_comp_add_right (fun t=>g (e.symm (t,y))) c,ok,add_comm 1 c]
 exact (a2.intervalIntegral_add_eq c 0).trans (by rw[ok])
private lemma cR {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [CompleteSpace E] {g:(Fin 6→ℝ)→E}
 (i:∀x:Fin 6→ℝ,∀a:Fin 6,g (x+Pi.single a 1)=g x)
 (j:∀K:Set (Fin 6→ℝ),nX K→IntegrableOn g K volume)
 (y:Fin 6→ℝ):
 (∫ x in an 6,g (x+y))=∫ x in an 6,g x:=by
 have h:∀(k:ℕ) (hk:k≤6) (v:Fin 6→ℝ),(∀a:Fin 6,k≤a.1→v a=0)→(∫ x in an 6,g (x+v))=∫ x in an 6,g x:=by
  intro k;induction k with
  | zero=>
    intro _ v hv;have :v=0:=funext fun a=>hv a (Nat.zero_le _);simp[this]
  | succ k ih=>
    intro hk v hv;let d:Fin 6:=⟨k,hk⟩;let v':Fin 6→ℝ:=v - v d•Pi.single d 1
    have o:∀a:Fin 6,k≤a.1→v' a=0:=fun a ha=>by
     rcases eq_or_lt_of_le ha with he | hlt
     · have :a=d:=q9 he.symm;subst this;simp[v']
     · have t:a≠d:=fun e=>(ne_of_lt hlt) (show k=a.1 from (jF Fin.val e).symm)
       simp[v',hv a hlt,Pi.single_eq_of_ne t]
    have l:∀x,x+v=(x+v d•Pi.single d 1)+v':=fun x=>by simp[v']
    simp_rw[l]
    have h1:=el (g:=fun x=>g (x+v'))
     (fun x a=>by rw[add_right_comm];exact i _ a)
     (fun K hK=>by
      have z:MeasurePreserving (fun x:Fin 6→ℝ=>x+v') volume volume:=pu volume v'
      exact ((z.integrableOn_comp_preimage (MeasurableEquiv.addRight v').measurableEmbedding).mpr (j
        _ (hK.image (kK.add jD)))).mono_set (pG _ _))
     d (v d)
    exact h1.trans (ih (Nat.le_of_succ_le hk) v' o)
 exact h 6 mE y fun a ha=>absurd a.2 (not_lt_of_ge ha)
private lemma gp {o:C3→Prop} (G:al o)
 {u v:C3} (hu:o u) (hv:o v) (ab:o 0) {z:C3}
 (hz:∀s r:ℝ,z+(s:ℂ)•u+(r:ℂ)•v∈ca G):
 ∃k:ℤ,(∫ s in (0:ℝ)..1,∫ r in (0:ℝ)..1, -(∑ i:Fin 3,∑ j:Fin 3,
   u i*aI G i j (z+(s:ℂ)•u+(r:ℂ)•v)*star (v j)).im)=(k:ℝ):=by
 let φ:ℝ × ℝ→C3:=fun p=>z+(p.1:ℂ)•u+(p.2:ℂ)•v
 have hφ2:ContDiff ℝ 2 φ:=(contDiff_const.add ((oc.contDiff.comp contDiff_fst).smul o6)).add
   ((oc.contDiff.comp contDiff_snd).smul o6)
 choose ρ b h l using fun p:ℝ × ℝ=>hz p.1 p.2
 have bc:∀{p q:ℝ × ℝ} {γ:C3},o γ→φ q+γ∈jE (φ p) (ρ p)→
  (if b p then 1 else h p (φ q+γ))*(if b q then h q (φ q) else 1)=
   (if b q then 1 else h q (φ q))*(if b p then h p (φ q+γ) else 1):=
  fun hγ hq=>f5 G hγ (l _) (l _) (jB (l _).1) hq
 let F:bD:=
  {
   u:=fun p=>if b p then 1 else h p (φ p)
   v:=fun p=>if b p then h p (φ p) else 1
   ne_zero:=fun p=>by cases b p<;>simp
   ll:=fun d=>by
    have cT:ContDiffOn ℝ 2 (fun q=>h d (φ q)) (φ ⁻¹' jE (φ d) (ρ d)):=
     (eE j6 (l d).2.1).comp hφ2.contDiffOn fun _ h=>h
    exact⟨_,j6.preimage hφ2.continuous,jB (l d).1,
     fun q=>if b d then 1 else h d (φ q),fun q=>if b d then h d (φ q) else 1,
     by cases b d<;> [exact cT;exact nl],
     by cases b d<;> [exact nl;exact cT],
     fun _ _=>by cases b d<;>simp,
     fun q hq=>by simpa only[nt] using (bc ab (p:=d) (q:=q) (by simpa using hq)).trans (lw _ _)⟩
   ps:=fun s r=>by
    have e:φ (s,r)+u=φ (s+1,r):=by dsimp[φ];rw[oz,n5];abel
    simpa only[e] using bc hu (p:=(s+1,r)) (q:=(s,r)) (e.symm▸jB (l _).1)
   pr:=fun s r=>by
    have e:φ (s,r)+v=φ (s,r+1):=by dsimp[φ];rw[oz,n5];abel
    simpa only[e] using bc hv (p:=(s,r+1)) (q:=(s,r)) (e.symm▸jB (l _).1)}
 obtain⟨k,hk⟩:=eo F;refine⟨k,hk▸jJ fun s _=>jJ fun r _=> ?_⟩;let p:ℝ × ℝ:=(s,r)
 have a1:∀w:C3,fderiv ℂ (h p) (φ p) w=∑ i:Fin 3,w i*fderiv ℂ (h p) (φ p) (Pi.single i 1):=fun w=>by
  conv_lhs=>rw[show w=∑ i,w i•Pi.single i (1:ℂ) from funext fun j=>by
    simp[Finset.sum_apply,Pi.single_apply]]
  simp only[oe,map_smul,kh]
 have cM:=((l p).2.1.differentiableAt (se (jB (l p).1))).hasFDerivAt.restrictScalars ℝ
 have c1:jZ (fun t:ℝ=>h p (φ (t,r))) (fderiv ℂ (h p) (φ p) u) s:=by
  have hg:jZ (fun t:ℝ=>φ (t,r)) u s:=by
    simpa[φ] using ((oc.hasDerivAt.smul_const u).const_add z).add_const ((r:ℂ)•v)
  exact cM.comp_hasDerivAt s hg
 have c2:jZ (fun t:ℝ=>h p (φ (s,t))) (fderiv ℂ (h p) (φ p) v) r:=by
  have hg:jZ (fun t:ℝ=>φ (s,t)) v r:=by
    simpa[φ] using (oc.hasDerivAt.smul_const v).const_add (z+(s:ℂ)•u)
  exact cM.comp_hasDerivAt r hg
 have cp:∀ᶠ t in 𝓝 s,φ (t,r)∈jE (φ p) (ρ p):=
  (hφ2.continuous.comp (kK.prodMk jD)).continuousAt.eventually (se (jB (l p).1))
 have ct:∀ᶠ t in 𝓝 r,φ (s,t)∈jE (φ p) (ρ p):=
  (hφ2.continuous.comp (jD.prodMk kK)).continuousAt.eventually (se (jB (l p).1))
 have ac:∀q,φ q∈jE (φ p) (ρ p)→(if b p then F.v q/F.u q else F.u q/F.v q)=h p (φ q):=fun q hq=>by
  have c:=bc ab (p:=p) (q:=q) (by simpa using hq);rw[nt] at c;dsimp[F]
  cases bp:b p<;>cases bq:b q<;>simp only[bp,bq,kl,↓reduceIte,la,lY,div_one] at c ⊢
  · exact c.symm
  · exact (rA fun h0=>lx (by rw[h0,lc] at c;exact c.symm)).mpr c.symm
  · exact (rA fun h0=>lx (by rw[h0,nG] at c;exact c)).mpr (by rw[lw];exact c)
  · exact c
 have dj:bo (h p (φ p)) (fderiv ℂ (h p) (φ p) u) (fderiv ℂ (h p) (φ p) v)=
  -(∑ i,∑ j,u i*aI G i j (φ p)*star (v j)).im:=by
  have df:∀i j,aI G i j (φ p)=cP (h p) (φ p) i j:=be G (l p) (jB (l p).1)
  rw[a1 u,a1 v];simp only[df,bo,cP];rw[←conj_im,←rz];congr 1
  rw[star_sum,oe,sum_mul,rR];refine ks rfl fun i _=> ?_;rw[mK,oe,rR];refine ks rfl fun j _=> ?_
  simp only[←Complex.star_def,star_mul',star_div₀,star_star]
  push_cast;simp only[Complex.star_def,kN,lf,mL,conj_ofReal];ring
 rw[←dj];dsimp only[bd]
 cases a2:b p
 · have ch:∀q,φ q∈jE (φ p) (ρ p)→F.u q/F.v q=h p (φ q):=fun q hq=>by simpa[a2] using ac q hq
   rw[mC (show F.v p≠0 by
    simp[F,a2]),ch p (jB (l p).1),
    (c1.congr_of_eventuallyEq (kA cp fun t ht=>ch (t,r) ht)).deriv,
    (c2.congr_of_eventuallyEq (kA ct fun t ht=>ch (s,t) ht)).deriv]
 · by_cases b2:F.v p≠0
   · have c0:h p (φ p)≠0:=by simpa[F,a2] using b2
     have ak:∀q,φ q∈jE (φ p) (ρ p)→F.u q/F.v q=(h p (φ q))⁻¹:=fun q hq=>by
      rw[←rh];simpa[a2] using jF Inv.inv (ac q hq)
     rw[mC b2,ak p (jB (l p).1),
      ((c1.inv c0).congr_of_eventuallyEq (kA cp fun t ht=>ak (t,r) ht)).deriv,
      ((c2.inv c0).congr_of_eventuallyEq (kA ct fun t ht=>ak (s,t) ht)).deriv,
      neg_div,neg_div,fW c0]
   · have bZ:∀q,φ q∈jE (φ p) (ρ p)→F.v q/F.u q=h p (φ q):=fun q hq=>by simpa[a2] using ac q hq
     rw[lF b2,bZ p (jB (l p).1),(c1.congr_of_eventuallyEq (kA cp fun t ht=>bZ (t,r) ht)).deriv,
      (c2.congr_of_eventuallyEq (kA ct fun t ht=>bZ (s,t) ht)).deriv]
private lemma cZ (e:(Fin 6→ℝ) ≃L[ℝ] C3)
 {ab:C3→Prop}
 (cp:∀ γ,ab γ↔∃n:Fin 6→ℤ,e (fun a=>(n a:ℝ))=γ)
 (G:al ab):
 ∃H:Matrix (Fin 3) (Fin 3) ℂ,H.conjTranspose=H∧H≠0∧∀b2 b1:Fin 6→ℤ,∃k:ℤ,(∑ i:Fin 3,∑ j:Fin 3,
    e (fun a=>(b2 a:ℝ)) i*H i j*star (e (fun a=>(b1 a:ℝ)) j)).im=(k:ℝ):=by
 obtain⟨cX,cT⟩:=ee G;have cM:∀n:Fin 6→ℤ,ab (e fun a=>(n a:ℝ)):=fun n=>(cp _).mpr ⟨n,rfl⟩
 have ht:ab 0:=by simpa[show (fun _ :Fin 6=>(0:ℝ))=0 from rfl] using cM 0
 have e2:∀{a},ab a→ ab (-a):=fun ha=>
  let ⟨n,hn⟩:=(cp _).mp ha;(cp _).mpr ⟨-n,by rw[←hn,←map_neg];congr 1;ext;simp⟩
 obtain⟨hC,_,eM,hj⟩:=dR e
 have a1:∀i j (K:Set (Fin 6→ℝ)),nX K→IntegrableOn (fun x=>aI G i j (e x)) K volume:=fun i j K hK=>by
  have hm:=cz G i j;refine⟨(hm.comp e.continuous.measurable).aestronglyMeasurable, ?_⟩
  change (∫⁻ x in K,‖aI G i j (e x)‖ₑ)<⊤;rw[hj K _ hK.measurableSet hm.enorm]
  exact nP eM (cT _ (hK.image e.continuous) i j).2
 have bq:nX (an 6):=dy 6▸isCompact_univ_pi fun _=>lH
 have e0:∀i j x (a:Fin 6),aI G i j (e (x+Pi.single a 1))=aI G i j (e x):=fun i j x a=>by
   rw[kN];exact f0 G e2
    ((cp _).mpr ⟨Pi.single a 1,by congr 1;ext b;by_cases h:b=a<;>simp[h]⟩) i j _
 let H:Matrix (Fin 3) (Fin 3) ℂ:=fun i j=>∫ x in an 6,aI G i j (e x)
 have h6:H≠0:=by
  obtain⟨ct,h9,c₀,l,dv,d2,hu⟩:=gO G;let ch:=e.symm ct;let bp:Fin 6→ℤ:=fun a=> -Int.floor (ch a)
  let ac:Fin 6→ℝ:=fun a=>Int.fract (ch a)
  have ds:e ac=ct+e fun a=>(bp a:ℝ):=by
   rw[show ac=ch+fun a=>(bp a:ℝ) from funext fun a=>by
    simp[ac,bp,Int.fract,sub_eq_add_neg],
    kN,e.apply_symm_apply]
  obtain⟨δ,hδ,eh⟩:=jM.mp
   ((e.continuous.continuousAt (x:=ac)).preimage_mem_nhds (se (jB (x:=e ac) dv)))
  let η:=min (δ/2) (1/4);have hη:0<η:=ot (mN hδ) (by norm_num)
  let W:=jE ac δ∩Set.univ.pi fun _=>nL (0:ℝ) 1
  have fa:IsOpen W:=j6.inter (isOpen_set_pi finite_univ fun _ _=>isOpen_Ioo)
  have fb:W.Nonempty:=⟨fun a=>if ac a<1/2 then ac a+η else ac a - η,
   kg.mpr (lG ((n9 hη.le).mpr fun a=>by
    dsimp;split_ifs<;>simp[kX hη])
    (lG (kb _ _) (n3 hδ))),
   fun a _=>by
     dsimp;split_ifs<;>constructor<;>linarith[Int.fract_nonneg (ch a),Int.fract_lt_one (ch a),ke (
      δ/2) (1/4)]⟩
  have ea:W⊆an 6:=fun _ ⟨_,hx⟩ a _=>qh (hx a trivial)
  have fr:volume W<⊤:=lG (rP ea) (by rw[f1];exact ENNReal.one_lt_top)
  have ew:IntegrableOn (fun x=>(aI G l l (e x)).re) (an 6) volume:=Complex.reCLM.integrable_comp (a1
    l l _ bq)
  have hp:0<(H l l).re:=by
   rw[show (H l l).re=∫ x in an 6,(aI G l l (e x)).re from (Complex.reCLM.integral_comp_comm (a1 l l
     _ bq)).symm]
   calc 0<c₀*(volume W).toReal:=rn d2 (ENNReal.toReal_pos (fa.measure_pos volume fb).ne' fr.ne)
        _ =∫ _ in W,c₀:=by simp[Measure.real,mul_comm]
        _ ≤∫ x in W,(aI G l l (e x)).re:=setIntegral_mono_on (integrableOn_const (hs:=fr.ne))
         (ew.mono_set ea) fa.measurableSet fun x ⟨hxb,_⟩=>by
          have hp:=f0 G e2 (cM bp) l l (e x - e fun a=>(bp a:ℝ));rw[ns] at hp;rw[hp];apply hu;rw[kg]
          have h1:=kg.mp (eh hxb)
          rw[ds,show e x - (ct+e fun a=>(bp a:ℝ))=e x - (e fun a=>(bp a:ℝ)) - ct by
            abel] at h1;exact h1
        _ ≤∫ x in an 6,(aI G l l (e x)).re:=setIntegral_mono_set ew (kx fun x=>cY G l (e x)) (kx ea)
  exact fun h0=>by simp[h0] at hp
 refine⟨H,Matrix.ext fun i j=>(integral_conj.symm.trans (oK bq.measurableSet
  fun x _=>jk G i j _)),h6,fun b2 b1=> ?_⟩
 let v1:Fin 6→ℝ:=fun a=>(b2 a:ℝ);let v2:Fin 6→ℝ:=fun a=>(b1 a:ℝ);let u:=e v1;let v:=e v2
 let o:C3→ℝ:=fun z=> -(∑ i,∑ j,u i*aI G i j z*star (v j)).im
 have hv:kd o (ca G):=(nY.comp_continuousOn
  (continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>
   ((eL G i j).const_mul _).mul lq)).neg
 let a2:Set C3:={z | ∃s r:ℝ,z+(s:ℂ)•u+(r:ℂ)•v∈(ca G)ᶜ}
 have eb:IsOpen a2ᶜ:=jW.mpr fun c0 dj=>by
  let Q:=kv (0:ℝ) 1×ˢ kv (0:ℝ) 1;let ψ:ℝ × ℝ→C3:=fun p=>c0+(p.1:ℂ)•u+(p.2:ℂ)•v
  have hψ:lV ψ:=(jD.add ((lk.comp kO).smul jD)).add
   ((lk.comp lb).smul jD)
  choose d hd hy using fun p:Q=>jW.mp (dL G) (ψ p.1)
   (ln.mp fun hn=>dj ⟨p.1.1,p.1.2,hn⟩)
  obtain⟨F,gj⟩:=(lH.prod lH:nX Q).elim_finite_subcover
   (fun q:Q=>ψ ⁻¹' jE (ψ q.1) (d q/2)) (fun _=>j6.preimage hψ)
   fun p hp=>jT.mpr ⟨⟨p,hp⟩,jB (mN (hd ⟨p,hp⟩))⟩
  have gf:F.Nonempty:=let ⟨q,hq,_⟩:=ng.mp (gj (⟨⟨mE,l8⟩,mE,l8⟩:(0,0)∈Q));⟨q,hq⟩
  refine⟨F.inf' gf d/2,mN ((qJ gf).mpr fun q _=>hd q),fun z hz ⟨s,r,hsr⟩=>hsr ?_⟩
  obtain⟨q,hk,hl⟩:=ng.mp (gj (show (Int.fract s,Int.fract r)∈Q from
   ⟨⟨Int.fract_nonneg s,(Int.fract_lt_one s).le⟩,Int.fract_nonneg r,(Int.fract_lt_one r).le⟩))
  have ez:z+((Int.fract s:ℝ):ℂ)•u+((Int.fract r:ℝ):ℂ)•v∈ca G:=hy q (kg.mpr (by
   have:=mq (z - c0) (ψ (Int.fract s,Int.fract r) - ψ q.1)
   rw[show z - c0+(ψ (Int.fract s,Int.fract r) - ψ q.1)=z+((Int.fract s:ℝ):ℂ)•u+((Int.fract
     r:ℝ):ℂ)•v - ψ q.1 by dsimp[ψ];abel] at this
   linarith[kg.mp hz,kg.mp hl,rD d hk]))
  rcases ez with ⟨g1,bc,hc,eU⟩
  have hγ:ab ((Int.floor s:ℂ)•u+(Int.floor r:ℂ)•v):=(cp _).mpr ⟨Int.floor s•b2+Int.floor r•b1,by
    have :(fun a=>((Int.floor s•b2+Int.floor r•b1) a:ℝ))=(Int.floor s:ℝ)•v1+(Int.floor r:ℝ)•v2:=by
      ext;simp[v1,v2]
    rw[this,kN,map_smul,map_smul];ext;simp[u,v,real_smul]⟩
  have he:z+((Int.fract s:ℝ):ℂ)•u+((Int.fract r:ℝ):ℂ)•v+((Int.floor s:ℂ)•u+(Int.floor r:ℂ)•v)=
   z+(s:ℂ)•u+(r:ℂ)•v:=by
   have es:((Int.fract s:ℝ):ℂ)+(Int.floor s:ℂ)=s:=by exact_mod_cast Int.fract_add_floor s
   have er:((Int.fract r:ℝ):ℂ)+(Int.floor r:ℂ)=r:=by exact_mod_cast Int.fract_add_floor r
   simp only[←es,←er,oz];abel
  exact⟨g1,bc,_,he▸du G hγ eU⟩
 let Ifn:C3→ℝ:=fun z=>∫ s in (0:ℝ)..1,∫ r in (0:ℝ)..1,o (z+(s:ℂ)•u+(r:ℂ)•v)
 have f3:∀z∈a2ᶜ,∃k:ℤ,Ifn z=k:=fun z hz=>gp G (cM b2) (cM b1) ht fun s r=>ln.mp fun hn=>hz ⟨s,r,hn⟩
 have gb:kd Ifn a2ᶜ:=by
  have h1:lV (fun p:↥(a2ᶜ) × ℝ=>∫ r in (0:ℝ)..1,o (p.1.1+(p.2:ℂ)•u+(r:ℂ)•v)):=lM
    (f:=fun (p:↥(a2ᶜ) × ℝ) (r:ℝ)=>o (p.1.1+(p.2:ℂ)•u+(r:ℂ)•v))
    (hv.comp_continuous (((k7.comp kO.fst).add
     ((lk.comp kO.snd).smul jD)).add
     ((lk.comp lb).smul jD))
     fun q=>ln.mp fun hn=>q.1.1.2 ⟨q.1.2,q.2,hn⟩) 0 1
  exact qF.mpr (lM
   (f:=fun (z:↥(a2ᶜ)) s=>∫ r in (0:ℝ)..1,o (z.1+(s:ℂ)•u+(r:ℂ)•v)) h1 0 1)
 have g0:=gi cX u v;have e1:=dZ g0;obtain⟨zb,dr⟩:=e1.nonempty;obtain⟨ak,d1⟩:=f3 zb dr
 have h5:∀z∈a2ᶜ,Ifn z=ak:=fun z hz=>by
  by_contra hne;have hr:IsOpen {w∈a2ᶜ | Ifn w∈jE (ak:ℝ) (1/2)}:=gb.isOpen_inter_preimage eb j6
  have ho:IsOpen {w∈a2ᶜ | Ifn w≠ak}:=gb.isOpen_inter_preimage eb k6
  obtain⟨w,_,⟨hw,hb⟩,_,hn⟩:=e1.isConnected.isPreconnected _ _ hr ho
   (fun w hw=>if h:Ifn w=ak then Or.inl ⟨hw,by simp[h]⟩ else Or.inr ⟨hw,h⟩)
   ⟨zb,dr,dr,by simp[d1]⟩ ⟨z,hz,hz,hne⟩
  obtain⟨kw,eH⟩:=f3 w hw;apply hn;rw[eH]
  have hD: |(kw:ℝ) - ak| <1/2:=by simpa[Real.dist_eq,eH] using hb
  exact jF Int.cast (kr fun h=>by
   linarith[show (1:ℝ)≤ |(kw:ℝ) - ak| by exact_mod_cast qY (lo.mpr h)])
 have h7:volume (e ⁻¹' a2)=0:=by
  obtain⟨c,h3,_,hm⟩:=gC e.symm;have h0:=jF (· (e ⁻¹' a2)) hm
  rw[rK e.symm.continuous.measurable (e.continuous.measurable eb.measurableSet.of_compl),
   show e.symm ⁻¹' (e ⁻¹' a2)=a2 by ext;simp,dO g0,
   p7,kh] at h0
  exact (m6.mp h0.symm).resolve_left h3.ne'
 have bZ:(∫ x in an 6,Ifn (e x))=ak:=by
  rw[integral_congr_ae (ae_restrict_of_ae (mA
   (fun x (hx:Ifn (e x)≠ak)=>ln.mp fun hc=>hx (h5 _ hc)) h7)),
   setIntegral_const,Measure.real,f1];simp
 have ev:∀K,nX K→IntegrableOn (fun x=>∑ i,∑ j,u i*aI G i j (e x)*star (v j)) K volume:=
  fun K hK=>qX _ fun i _=>qX _ fun j _=>((a1 i j K hK).const_mul _).mul_const _
 have c1:∀K,nX K→IntegrableOn (fun x=>o (e x)) K volume:=
  fun K hK=>(rV.integrable_comp (ev K hK)).neg
 have eT:∀x a,o (e (x+Pi.single a 1))=o (e x):=fun x a=>by simp only[o,e0 _ _ x a]
 let Q2:Set (ℝ × ℝ):=pb 0 1×ˢ pb 0 1
 have f2:(volume:Measure (ℝ × ℝ)) Q2=1:=by
  change (volume.prod volume) Q2=1;rw[Measure.prod_prod,Real.volume_Ioc];norm_num
 let t:(Fin 6→ℝ) ×(ℝ × ℝ)→ℝ:=fun q=>o (e (q.1+q.2.1•v1+q.2.2•v2))
 have eV:Measurable t:=(nY.measurable.comp (Finset.measurable_sum _ fun i _=>
  Finset.measurable_sum _ fun j _=>(((cz G i j).comp
   (e.continuous.comp ((kO.add (lb.fst.smul jD)).add
    (lb.snd.smul jD))).measurable).const_mul _).mul_const _)).neg
 have dP:Integrable t ((volume.restrict (an 6)).prod ((volume:Measure (ℝ × ℝ)).restrict Q2)):=by
  refine⟨eV.aestronglyMeasurable, ?_⟩
  change ∫⁻ q,‖t q‖ₑ ∂_ <⊤;rw[lintegral_prod_symm _ eV.enorm.aemeasurable]
  have hh:∀p:ℝ × ℝ,(∫⁻ x in an 6,‖t (x,p)‖ₑ)=∫⁻ x in an 6,‖o (e x)‖ₑ:=fun p=>by
   let y:=p.1•v1+p.2•v2
   have hi:IntegrableOn (fun x=>‖t (x,p)‖) (an 6) volume:=IntegrableOn.congr_fun
    ((((pu volume y).integrableOn_comp_preimage (MeasurableEquiv.addRight
      y).measurableEmbedding).mpr
     (c1 _ (bq.image (kK.add jD)))).mono_set (pG _ _)).norm
     (fun x _=>by simp[t,y,add_assoc]) bq.measurableSet
   simp_rw[←ofReal_norm]
   rw[←ow hi (kx fun _=>k3 _),←ow (c1 _ bq).norm (kx fun _=>k3 _)];refine jF jH ?_
   simpa only[t,y,oa] using cR (g:=fun x=>‖o (e x)‖) (fun x a=>by
     rw[eT]) (fun K hK=>(c1 K hK).norm) y
  simp_rw[hh];rw[lintegral_const,Measure.restrict_apply_univ,f2,lY];exact (c1 _ bq).2
 have h4:∀ᵐ x ∂(volume.restrict (an 6)),Ifn (e x)=∫ p in Q2,t (x,p):=by
  filter_upwards [dP.prod_right_ae] with x hx
  have hg:Integrable (fun p=>t (x,p)) ((volume.restrict (pb 0 1)).prod (volume.restrict (pb 0
    1))):=by
   rwa [mP]
  dsimp only[Ifn];simp_rw[np l8]
  refine (oK measurableSet_Ioc fun s _=>oK measurableSet_Ioc fun r _=> ?_).trans
   (by
     change _ =∫ p,t (x,p) ∂(volume.prod volume).restrict Q2;rw[←mP];exact (integral_prod _
      hg).symm)
  dsimp[t];congr 1;simp only[kN,map_smul,u,v]
 have eR:(∫ x in an 6,∫ p in Q2,t (x,p))=∫ p in Q2,∫ x in an 6,t (x,p):=(integral_prod t
   dP).symm.trans (integral_prod_symm t dP)
 rw[integral_congr_ae h4,eR] at bZ
 have h2:∀p,(∫ x in an 6,t (x,p))=∫ x in an 6,o (e x):=fun p=>by
  simpa[t,add_assoc] using cR eT c1 (p.1•v1+p.2•v2)
 simp_rw[h2] at bZ;rw[setIntegral_const,Measure.real,f2,ENNReal.toReal_one,n5] at bZ
 dsimp only[o] at bZ
 rw[MeasureTheory.integral_neg,show (∫ x in an 6,(∑ i,∑ j,u i*aI G i j (e x)*star (v j)).im)=
  (∫ x in an 6,∑ i,∑ j,u i*aI G i j (e x)*star (v j)).im from rV.integral_comp_comm (ev _ bq),
  integral_finsetSum _ (fun i _=>qX _ fun j _=>((a1 i j _ bq).const_mul _).mul_const _)] at bZ
 have eu:(∑ i,∫ x in an 6,∑ j,u i*aI G i j (e x)*star (v j))=
  ∑ i,∑ j,u i*H i j*star (v j):=ks rfl fun i _=>by
  rw[integral_finsetSum _ fun j _=>((a1 i j _ bq).const_mul _).mul_const _]
  exact ks rfl fun j _=>by rw[MeasureTheory.integral_mul_const,MeasureTheory.integral_const_mul]
 exact⟨-ak,by rw[eu] at bZ;push_cast;linarith⟩
end P3C1B
section P4A
open MeasureTheory Topology
private def aj (om:ℤ × ℤ):ℂ:=(om.1:ℂ)+jA*(om.2:ℂ)
private def av (d:ℂ):Prop:=∃om:ℤ × ℤ,aj om=d
private abbrev aJ:Type:={om:ℤ × ℤ//om≠0}
private lemma cr (e d:ℤ × ℤ):aj (e+d)=aj e+aj d:=by
 simp only[aj,Prod.fst_add,Prod.snd_add,Int.cast_add];ring
private lemma cS (om:ℤ × ℤ):aj (-om)= -aj om:=by
 simp only[aj,Prod.fst_neg,Prod.snd_neg,oA];ring
private lemma bb:aj 0=0:=by simp[aj]
private lemma js (om:ℤ × ℤ):(aj om).re=(om.1:ℝ):=by simp[aj]
private lemma jt (om:ℤ × ℤ):(aj om).im=(om.2:ℝ):=by simp[aj]
private lemma br (a:ℤ) (m:ℕ):
 a.natAbs≤m↔a∈Finset.Icc (-(m:ℤ)) (m:ℤ):=by
 rw[Finset.mem_Icc];omega
private def bx (om:ℤ × ℤ):ℕ:=max om.1.natAbs om.2.natAbs
private lemma fI (om:aJ):1≤bx om.1:=by
 by_contra h;have h0:max om.1.1.natAbs om.1.2.natAbs=0:=by dsimp[bx] at h;omega
 have h1:om.1.1.natAbs=0:=qx ((l7 _ _).trans h0.le)
 have h2:om.1.2.natAbs=0:=qx ((kW _ _).trans h0.le)
 exact om.2 (mW (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
private lemma eg (om:ℤ × ℤ):(bx om:ℝ)≤‖aj om‖:=by
 dsimp only[bx];rw[Nat.cast_max];refine max_le ?_ ?_
 · have he:(om.1.natAbs:ℝ)= |(om.1:ℝ)| :=by
    rw[←Int.cast_abs,←Int.cast_natCast,Int.natCast_natAbs]
   rw[he,←js];exact qW (aj om)
 · have he:(om.2.natAbs:ℝ)= |(om.2:ℝ)| :=by
    rw[←Int.cast_abs,←Int.cast_natCast,Int.natCast_natAbs]
   rw[he,←jt];exact mU (aj om)
private lemma cj (om:aJ):(1:ℝ)≤‖aj om.1‖:=
 (by exact_mod_cast fI om:(1:ℝ)≤(bx om.1:ℝ)).trans (eg om.1)
private lemma gP (m:ℕ) (hm:1≤m):
 ((Finset.Icc (-(m:ℤ)) (m:ℤ)×ˢ Finset.Icc (-(m:ℤ)) (m:ℤ)).filter
  (fun om:ℤ × ℤ=>bx om=m)).card≤8*m:=by
 let I:=Finset.Icc (-(m:ℤ)) (m:ℤ);let P:Finset ℤ:={(m:ℤ), -(m:ℤ)}
 let S:=(I×ˢ I).filter (fun om:ℤ × ℤ=>bx om=m);have z:(m:ℤ)≠ -(m:ℤ):=by omega
 have j:S⊆(P×ˢ I)∪(I×ˢ P):=fun om hω=>by
  have d:max om.1.natAbs om.2.natAbs=m:=(Finset.mem_filter.mp hω).2
  have e:=Finset.mem_product.mp (Finset.mem_filter.mp hω).1;rw[Finset.mem_union]
  rcases max_choice om.1.natAbs om.2.natAbs with h1 | h2
  · left;refine Finset.mem_product.mpr ⟨?_,e.2⟩
    have ha:om.1=(m:ℤ)∨om.1= -(m:ℤ):=by have:=h1.symm.trans d;omega
    simpa only[P,pK,oV] using ha
  · right;refine Finset.mem_product.mpr ⟨e.1, ?_⟩
    have ha:om.2=(m:ℤ)∨om.2= -(m:ℤ):=by have:=h2.symm.trans d;omega
    simpa only[P,pK,oV] using ha
 have l:I.card=2*m+1:=by simp only[I,Int.card_Icc];omega
 have i:P.card=2:=Finset.card_pair z;have ak:(P×ˢ I).card=4*m+2:=by rw[rs,i,l];omega
 have ac:(I×ˢ P).card=4*m+2:=by rw[rs,l,i];omega
 have o:P⊆I:=fun x hx=>by
  simp only[P,I,pK,oV,Finset.mem_Icc] at hx ⊢;omega
 have h4:((P×ˢ I)∩(I×ˢ P)).card=4:=by
  have ab:(P×ˢ I)∩(I×ˢ P)=P×ˢ P:=by
   ext ⟨a,b⟩;simp only[Finset.mem_inter,Finset.mem_product]
   exact⟨fun h=>⟨h.1.1,h.2.2⟩,fun h=>⟨⟨h.1,o h.2⟩,⟨o h.1,h.2⟩⟩⟩
  rw[ab,rs,i]
 have t:=Finset.card_union_add_card_inter (P×ˢ I) (I×ˢ P);rw[h4,ak,ac] at t
 exact (rt j).trans (by omega)
private lemma bR {k:ℕ} (hk:3≤k):
 Summable (fun om:aJ=>‖aj om.1‖⁻¹^k):=by
 have hp:Summable (fun m:ℕ=>((m:ℝ)^(k - 1))⁻¹):=by
  simpa using (Real.summable_nat_pow_inv.mpr (show 1<k - 1 by omega))
 refine summable_of_sum_le (fun _=>by positivity) (c:=8*∑' m:ℕ,((m:ℝ)^(k - 1))⁻¹)
  fun F=> ?_
 classical
 let M:ℕ:=F.sup fun om=>bx om.1;let F':Finset (ℤ × ℤ):=F.image Subtype.val
 have ac:∑ om∈F,‖aj om.1‖⁻¹^k=∑ om∈F',‖aj om‖⁻¹^k:=
  (sum_image (f:=fun u:ℤ × ℤ=>‖aj u‖⁻¹^k) fun _ _ _ _ h=>jP h).symm
 have ab:∑ om∈F',‖aj om‖⁻¹^k≤∑ om∈F',((bx om:ℝ)^k)⁻¹:=nQ fun om hω=>by
   obtain⟨d,_,rfl⟩:=Finset.mem_image.mp hω;have l:(0:ℝ)<(bx d.1:ℝ):=by exact_mod_cast fI d
   rw[inv_pow];exact inv_anti₀ (pow_pos l k) (md l.le (eg d.1) k)
 let B:Finset (ℤ × ℤ):=(Finset.Icc (-(M:ℤ)) (M:ℤ)×ˢ Finset.Icc (-(M:ℤ)) (M:ℤ)).filter
  fun om=>1≤bx om∧bx om≤M
 have a2:F'⊆B:=fun om hω=>by
  obtain⟨d,o,rfl⟩:=Finset.mem_image.mp hω;have e:bx d.1≤M:=Finset.le_sup (f:=fun u:aJ=>bx u.1) o
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
   ⟨(br _ _).mp ((l7 _ _).trans e),(br _ _).mp ((kW _ _).trans e)⟩,fI d,e⟩
 have j:∑ om∈B,((bx om:ℝ)^k)⁻¹≤8*∑ m∈Finset.Icc 1 M,((m:ℝ)^(k - 1))⁻¹:=by
  rw[←sum_fiberwise_of_maps_to (fun om hω=>Finset.mem_Icc.mpr (Finset.mem_filter.mp hω).2) _,mK]
  refine nQ fun m hm=> ?_
  obtain⟨a1,_⟩:=Finset.mem_Icc.mp hm
  have ak:B.filter (fun u=>bx u=m)⊆(Finset.Icc (-(m:ℤ)) (m:ℤ)×ˢ Finset.Icc (-(m:ℤ)) (m:ℤ)).filter
    (fun u=>bx u=m):=fun u hu=>by
   have t:bx u=m:=(Finset.mem_filter.mp hu).2
   exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(br _ _).mp ((l7 _ _).trans t.le),(br _ _).mp ((kW _ _).trans t.le)⟩,t⟩
  have z:((B.filter (fun u=>bx u=m)).card:ℝ)≤8*(m:ℝ):=by
   exact_mod_cast (rt ak).trans (gP m a1)
  have i:(0:ℝ)<(m:ℝ):=by exact_mod_cast a1
  calc ∑ om∈B.filter (fun u=>bx u=m),((bx om:ℝ)^k)⁻¹
        =((B.filter (fun u=>bx u=m)).card:ℝ)*((m:ℝ)^k)⁻¹:=by
         rw[ks rfl fun om hω=>by rw[(Finset.mem_filter.mp hω).2]];simp
       _ ≤(8*(m:ℝ))*((m:ℝ)^k)⁻¹:=l3 z (by positivity)
       _ =8*((m:ℝ)^(k - 1))⁻¹:=by
        have bp:(m:ℝ)^k=(m:ℝ)*(m:ℝ)^(k - 1):=by
         conv_lhs=>rw[show k=(k - 1)+1 by omega,pow_succ']
        rw[bp,mul_inv,kU,←kU (m:ℝ),mB i.ne',la]
 calc ∑ om∈F,‖aj om.1‖⁻¹^k
       ≤∑ om∈B,((bx om:ℝ)^k)⁻¹:=
        ac▸ab.trans (sum_le_sum_of_subset_of_nonneg a2 fun _ _ _=>by positivity)
      _ ≤8*∑ m∈Finset.Icc 1 M,((m:ℝ)^(k - 1))⁻¹:=j
      _ ≤8*∑' m:ℕ,((m:ℝ)^(k - 1))⁻¹:=jQ (hp.sum_le_tsum _ fun _ _=>by positivity) (by norm_num)
private lemma c6 (R:ℝ):{om:aJ | ‖aj om.1‖≤R}.Finite:=by
 obtain⟨M,h⟩:=oS (max 0 R)
 let B:Finset (ℤ × ℤ):=Finset.Icc (-(M:ℤ)) (M:ℤ)×ˢ Finset.Icc (-(M:ℤ)) (M:ℤ)
 have e:Subtype.val '' {om:aJ | ‖aj om.1‖≤R}⊆(B:Set (ℤ × ℤ)):=by
  rintro _ ⟨om,hω,rfl⟩
  have d:bx om.1≤M:=(Nat.cast_lt.mp
   (((eg om.1).trans hω).trans_lt ((kW 0 R).trans_lt h))).le
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
   ⟨(br _ _).mp ((l7 _ _).trans d),(br _ _).mp ((kW _ _).trans d)⟩)
 exact (B.finite_toSet.subset e).of_finite_image Subtype.val_injective.injOn
private lemma dF {z w:ℂ} (h:2*‖z‖≤‖w‖):‖w‖/2≤‖z - w‖:=by
 have ht:=pa w z;rw[q7] at ht;have d:=mq (w - z) z;rw[ns,q7] at d;linarith
private def fq (z:ℂ) (om:aJ):ℂ:=((z - aj om.1)^2)⁻¹ - ((aj om.1)^2)⁻¹
private def dS (z:ℂ):ℂ:=∑' om:aJ,fq z om
private def wp (z:ℂ):ℂ:=(z^2)⁻¹+dS z
private def dM (z:ℂ) (om:aJ):ℂ:= -2*((z - aj om.1)^3)⁻¹
private def fs (z:ℂ):ℂ:=∑' om:aJ,dM z om
private def d4 (z:ℂ):ℂ:= -2*(z^3)⁻¹+fs z
private lemma jg {z:ℂ} {R:ℝ} (o:0<R) (hz:‖z‖≤R) {om:aJ}
 (hω:2*R≤‖aj om.1‖):‖fq z om‖≤12*R*‖aj om.1‖⁻¹^3:=by
 have hL:0<‖aj om.1‖:=by linarith
 have d:‖aj om.1‖/2≤‖z - aj om.1‖:=dF (by linarith)
 have e:z - aj om.1≠0:=lR.mp (by linarith)
 have i:aj om.1≠0:=lR.mp hL
 have l:fq z om=(z*(2*aj om.1 - z))/((z - aj om.1)^2*(aj om.1)^2):=by
  unfold fq;field_simp[e,i];ring
 have h:‖z*(2*aj om.1 - z)‖≤3*R*‖aj om.1‖:=by
  rw[mw]
  have h2:‖2*aj om.1 - z‖≤3*‖aj om.1‖:=(pa _ _).trans (by rw[mw,p8];linarith)
  exact (mo hz h2 (k3 _) o.le).trans_eq (by ring)
 have j:‖aj om.1‖^4/4≤‖(z - aj om.1)^2*(aj om.1)^2‖:=by
  rw[mw,pC,pC]
  calc ‖aj om.1‖^4/4=(‖aj om.1‖/2)^2*‖aj om.1‖^2:=by ring
       _ ≤_:=l3 (md (by positivity) d 2) (by positivity)
 rw[l,rb]
 exact (div_le_div₀ (by positivity) h (by positivity) j).trans_eq
  (by rw[inv_pow];field_simp[hL.ne'];ring)
private lemma fY {z:ℂ} {R:ℝ} (hR:0<R) (hz:‖z‖≤R) {om:aJ}
 (hω:2*R≤‖aj om.1‖):‖dM z om‖≤16*‖aj om.1‖⁻¹^3:=by
 have hL:0<‖aj om.1‖:=by linarith
 have d:‖aj om.1‖/2≤‖z - aj om.1‖:=dF (by linarith)
 unfold dM;rw[mw,qp,p8,oW,pC,inv_pow]
 calc 2*(‖z - aj om.1‖^3)⁻¹≤2*((‖aj om.1‖/2)^3)⁻¹:=jQ
        (inv_anti₀ (by positivity) (md (by positivity) d 3)) (by norm_num)
      _ =16*(‖aj om.1‖^3)⁻¹:=by field_simp[hL.ne'];ring
private lemma gQ (z:ℂ):Summable (fun om:aJ=>fq z om):=by
 let R:=max 1 ‖z‖
 refine Summable.of_norm_bounded_eventually
  ((bR (k:=3) (by omega)).mul_left (12*R)) ?_
 rw[pn]
 exact (c6 (2*R)).subset fun om hω=>qs fun d=>hω (jg (nu m5 (l7 _ _)) (kW _ _) d)
private lemma fd (z:ℂ):Summable (fun om:aJ=>dM z om):=by
 let R:=max 1 ‖z‖
 refine Summable.of_norm_bounded_eventually
  ((bR (k:=3) (by omega)).mul_left 16) ?_
 rw[pn]
 exact (c6 (2*R)).subset fun om hω=>qs fun d=>hω (fY (nu m5 (l7 _ _)) (kW _ _) d)
private lemma cn {z w:ℂ} (h:z - w≠0) (n:ℕ):
 jZ (fun d=>((d - w)^n)⁻¹) (-(n:ℂ)*((z - w)^(n+1))⁻¹) z:=by
 rcases n with _ | m
 · simpa using qg z (1:ℂ)
 · have hp:jZ (fun d=>(d - w)^(m+1))
    (((m+1:ℕ):ℂ)*(z - w)^m*1) z:=
    ((m8 z).sub_const w).pow (m+1)
   refine (hp.inv (lg (m+1) h)).congr_deriv ?_
   push_cast;field_simp[h];ring
private lemma dT {f f':ℂ→ aJ→ℂ} {d:ℂ} {r:ℝ} (hr:0<r)
 (i:∀z∈jE d r,Summable (f z))
 (o:∀om:aJ,∀z∈jE d r,jZ (fun ζ=>f ζ om) (f' z om) z)
 {u:aJ→ℝ} (hu:Summable u)
 (ab:∀om:aJ,∀z∈jE d r,‖f' z om‖≤u om):
 jZ (fun z=>∑' om:aJ,f z om) (∑' om:aJ,f' d om) d:=by
 have l:∀z∈jE d r,Summable (f' z):=fun z hz=>Summable.of_norm_bounded hu fun om=>ab om z hz
 refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr ?_)
 intro c hc
 obtain⟨F,hF⟩:∃F:Finset aJ,∑' om:{om:aJ//om∉F},u om.1≤c/4:=by
  classical
  obtain⟨F,hF⟩:=tendsto_atTop.mp hu.hasSum (c/4) (by linarith)
  refine⟨F, ?_⟩
  have c1:(∑ x∈F,u x)+∑' om:{om:aJ//om∉F},u om.1=∑' x,u x:=hu.sum_add_tsum_compl (s:=F)
  have ct:dist (∑ om∈F,u om) (∑' om,u om)<c/4:=hF F mE;rw[nf,abs_lt] at ct;linarith
 have ac:jZ (fun z=>∑ om∈F,f z om) (∑ om∈F,f' d om) d:=
  HasDerivAt.fun_sum fun om (_ :om∈F)=>o om d (jB hr)
 have bZ:=Asymptotics.isLittleO_iff.mp
  (hasDerivAt_iff_isLittleO_nhds_zero.mp ac) (mN hc)
 filter_upwards [se (jB hr:(0:ℂ)∈jE 0 r),bZ] with h hh cM
 have hz:d+h∈jE d r:=by simpa[mem_ball,dist_eq_norm] using hh
 have j:d∈jE d r:=jB hr
 have b2:∀om:aJ,‖f (d+h) om - f d om‖≤u om*‖h‖:=fun om=>by
  simpa only[lO] using Convex.norm_image_sub_le_of_norm_deriv_le
   (fun ζ hζ=>(o om ζ hζ).differentiableAt)
   (fun ζ hζ=>by rw[(o om ζ hζ).deriv];exact ab om ζ hζ) (mb d r) j hz
 classical
 have a2:=(i (d+h) hz).sum_add_tsum_compl (s:=F);have bc:=(i d j).sum_add_tsum_compl (s:=F)
 have bp:=(l d j).sum_add_tsum_compl (s:=F)
 have t:(∑' om,f (d+h) om) - (∑' om,f d om) - h•(∑' om,f' d om)=
  ((∑ om∈F,f (d+h) om) - (∑ om∈F,f d om) - h•(∑ om∈F,f' d om))+
  (∑' om:{om:aJ//om∉F},(f (d+h) om.1 - f d om.1 - h*f' d om.1)):=by
  have bq:Summable (fun om:{om:aJ//om∉F}=>f (d+h) om.1):=(i (d+h) hz).subtype _
  have b1:Summable (fun om:{om:aJ//om∉F}=>f d om.1):=(i d j).subtype _
  have cp:Summable (fun om:{om:aJ//om∉F}=>h*f' d om.1):=((l d j).subtype _).mul_left h
  rw[Summable.tsum_sub (bq.sub b1) cp,Summable.tsum_sub bq b1,tsum_mul_left];simp only[kh]
  have e1:(∑ x∈F,f (d+h) x)+∑' om:{om:aJ//om∉F},f (d+h) om.1=∑' x,f (d+h) x:=a2
  have e0:(∑ x∈F,f d x)+∑' om:{om:aJ//om∉F},f d om.1=∑' x,f d x:=bc
  have e':(∑ x∈F,f' d x)+∑' om:{om:aJ//om∉F},f' d om.1=∑' x,f' d x:=bp;rw[←e1,←e0,←e'];ring
 have ak:Summable (fun om:{om:aJ//om∉F}=>(2*u om.1)*‖h‖):=((hu.subtype _).mul_left 2).mul_right ‖h‖
 have e:∀om:{om:aJ//om∉F},‖f (d+h) om.1 - f d om.1 - h*f' d om.1‖≤(2*u om.1)*‖h‖:=fun om=>
  (pa _ _).trans (by
   rw[mw];have h2:=jQ (ab om.1 d j) (k3 h);linarith[b2 om.1])
 have ch:‖∑' om:{om:aJ//om∉F},(f (d+h) om.1 - f d om.1 - h*f' d om.1)‖≤(c/2)*‖h‖:=
  (norm_tsum_le_tsum_norm (Summable.of_norm_bounded ak e).norm).trans
   (((Summable.of_norm_bounded ak e).norm.tsum_le_tsum e ak).trans
    (by
     rw[tsum_mul_right,tsum_mul_left];exact l3 (by linarith) (k3 h)))
 rw[t];exact (mq _ _).trans (by linarith)
private lemma cV:IsClosed (m0 fun om:aJ=>aj om.1):=by
 rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro z hz;let S:={om:aJ | ‖aj om.1‖≤‖z‖+1}
 have e:IsClosed ((fun om:aJ=>aj om.1) '' S):=((c6 (‖z‖+1)).image _).isClosed
 filter_upwards [se (jB m5),e.isOpen_compl.mem_nhds fun⟨om,_,h⟩=>hz ⟨om,h⟩] with w hw1 hw2 ⟨om,hω⟩
 have d:‖aj om.1‖≤‖z‖+1:=by
  have hω':aj om.1=w:=hω;rw[hω'];have ht:=mq z (w - z);rw[lE] at ht;linarith[kg.mp hw1]
 exact hw2 ⟨om,d,hω⟩
private lemma bJ:IsClosed {z:ℂ | av z}:=by
 have d:{z:ℂ | av z}={(0:ℂ)}∪m0 (fun om:aJ=>aj om.1):=by
  ext z;refine⟨?_, ?_⟩
  · rintro⟨om,rfl⟩
    exact if h0:om=0 then Or.inl (h0▸bb) else Or.inr ⟨⟨om,h0⟩,rfl⟩
  · rintro (rfl | ⟨om,rfl⟩);exacts [⟨0,bb⟩,⟨om.1,rfl⟩]
 rw[d];exact isClosed_singleton.union cV
private lemma dG {d:ℂ} (i:∀om:aJ,d≠aj om.1):
 jZ dS (fs d) d:=by
 obtain⟨o,j,l⟩:=jW.mp cV.isOpen_compl d
  fun⟨om,h⟩=>i om h.symm
 let r:=o/2;have hr:0<r:=mN j
 have e:∀om:aJ,∀z∈jE d r,r≤‖z - aj om.1‖:=fun om z hz=>by
  by_contra hlt;have h1:dist (aj om.1) z<r:=by rw[dist_comm,kc];linarith
  have h2:dist z d<r:=ki.mp hz
  exact l ((ni (aj om.1) z d).trans_lt (by dsimp[r] at h1 h2;linarith)) ⟨om,rfl⟩
 let R:=max 1 (‖d‖+r);have hR:0<R:=nu m5 (l7 _ _)
 classical
 let u:aJ→ℝ:=fun om=>if 2*R≤‖aj om.1‖ then 16*‖aj om.1‖⁻¹^3 else 2*(r^3)⁻¹
 have hu:Summable u:=by
  refine Summable.of_norm_bounded_eventually
   ((bR (k:=3) (by omega)).mul_left 16) ?_
  rw[pn]
  exact (c6 (2*R)).subset fun om hω=>qs fun h=>hω (by dsimp only[u];rw[mC h,lN (by positivity)])
 refine dT hr (fun z _=>gQ z)
  (fun om z hz=>by
   have ab:z - aj om.1≠0:=lR.mp (nu hr (e om z hz));have hd:=(cn ab 2).sub_const ((aj om.1^2)⁻¹)
   exact hd.congr_deriv (by unfold dM;push_cast;ring))
  hu fun om z hz=> ?_
 dsimp only[u];split_ifs with h
 · have t:‖z‖≤R:=(by
    have ht:=mq d (z - d);rw[lE] at ht;linarith[kg.mp hz]:‖z‖≤‖d‖+r).trans (kW _ _)
   exact fY hR t h
 · unfold dM
   rw[mw,qp,p8,oW,pC]
   exact jQ
    (inv_anti₀ (by positivity) (md hr.le (e om z hz) 3)) (by norm_num)
private lemma fe {d:ℂ} (i:∀om:aJ,d≠aj om.1):
 jV fs d:=by
 obtain⟨t,j,l⟩:=jW.mp cV.isOpen_compl d
  fun⟨om,h⟩=>i om h.symm
 let r:=t/2;have hr:0<r:=mN j
 have e:∀om:aJ,∀z∈jE d r,r≤‖z - aj om.1‖:=fun om z hz=>by
  by_contra hlt;have h1:dist (aj om.1) z<r:=by rw[dist_comm,kc];linarith
  have h2:dist z d<r:=ki.mp hz
  exact l ((ni (aj om.1) z d).trans_lt (by dsimp[r] at h1 h2;linarith)) ⟨om,rfl⟩
 let R:=max 1 (‖d‖+r)
 classical
 let u:aJ→ℝ:=fun om=>if 2*R≤‖aj om.1‖ then 96*‖aj om.1‖⁻¹^4 else 6*(r^4)⁻¹
 have hu:Summable u:=by
  refine Summable.of_norm_bounded_eventually
   ((bR (k:=4) (by omega)).mul_left 96) ?_
  rw[pn]
  exact (c6 (2*R)).subset fun om hω=>qs fun h=>hω (by dsimp only[u];rw[mC h,lN (by positivity)])
 have ab:∀om:aJ,∀z∈jE d r,jZ (fun ζ=>dM ζ om) (6*((z - aj om.1)^4)⁻¹) z:=fun om z hz=>by
  have ac:z - aj om.1≠0:=lR.mp (nu hr (e om z hz))
  exact ((cn ac 3).const_mul (-2:ℂ)).congr_deriv (by push_cast;ring)
 refine (dT hr (fun z _=>fd z) ab hu fun om z hz=> ?_).differentiableAt
 dsimp only[u];rw[mw,p8,oW,pC];split_ifs with h
 · have a1:‖z‖≤R:=(by
    have ht:=mq d (z - d);rw[lE] at ht;linarith[kg.mp hz]:‖z‖≤‖d‖+r).trans (kW _ _)
   have hR:0<R:=nu m5 (l7 _ _);have hL:0<‖aj om.1‖:=by linarith
   have o:‖aj om.1‖/2≤‖z - aj om.1‖:=dF (by linarith)
   calc 6*(‖z - aj om.1‖^4)⁻¹≤6*((‖aj om.1‖/2)^4)⁻¹:=jQ
          (inv_anti₀ (by positivity) (md (by positivity) o 4)) (by norm_num)
        _ =96*‖aj om.1‖⁻¹^4:=by rw[inv_pow];field_simp[hL.ne'];ring
 · exact jQ
    (inv_anti₀ (by positivity) (md hr.le (e om z hz) 4)) (by norm_num)
private lemma aN {z:ℂ} (hz:¬av z):jZ wp (d4 z) z:=by
 have d:z≠0:=fun h=>hz ⟨0,h▸bb⟩
 have h0:jZ (fun e:ℂ=>(e^2)⁻¹) (-2*(z^3)⁻¹) z:=by
  simpa using cn (w:=0) (by simpa using d) 2
 exact h0.add (dG fun om h=>hz ⟨om.1,h.symm⟩)
private lemma aT {z:ℂ} (hz:¬av z):jV d4 z:=by
 have d:z≠0:=fun h=>hz ⟨0,h▸bb⟩
 have h1:jV (fun e:ℂ=> -2*(e^3)⁻¹) z:=((cn (w:=0) (by
   simpa using d) 3).differentiableAt.congr_of_eventuallyEq
   (kx fun e=>by simp)).const_mul (-2)
 exact h1.add (fe fun om h=>hz ⟨om.1,h.symm⟩)
private def gw:Equiv.Perm aJ where
 toFun om:=⟨-om.1,neg_ne_zero.mpr om.2⟩
 invFun om:=⟨-om.1,neg_ne_zero.mpr om.2⟩
 left_inv om:=jP (neg_neg om.1)
 right_inv om:=jP (neg_neg om.1)
private def jh:Equiv.Perm aJ where
 toFun om:=⟨(-om.1.2,om.1.1),fun h=>om.2 (mW
  (by simpa using jF Prod.snd h) (neg_eq_zero.mp (jF Prod.fst h)))⟩
 invFun om:=⟨(om.1.2, -om.1.1),fun h=>om.2 (mW
  (neg_eq_zero.mp (jF Prod.snd h)) (by simpa using jF Prod.fst h))⟩
 left_inv om:=jP (mW (by simp) (by simp))
 right_inv om:=jP (mW (by simp) (by simp))
private lemma jx (om:ℤ × ℤ):aj (-om.2,om.1)=jA*aj om:=by
 simp only[aj,oA]
 calc -(om.2:ℂ)+jA*(om.1:ℂ)
       =jA^2*(om.2:ℂ)+jA*(om.1:ℂ):=by rw[I_sq];ring
      _ =jA*((om.1:ℂ)+jA*(om.2:ℂ)):=by ring
private lemma jw (z:ℂ):dS (-z)=dS z:=by
 unfold dS;rw[←Equiv.tsum_eq gw];refine r9 fun om=> ?_;change fq (-z) ⟨-om.1,_⟩=fq z om
 unfold fq;rw[cS];congr 1<;>congr 1<;>ring
private lemma jn (z:ℂ):wp (-z)=wp z:=by unfold wp;rw[jw,neg_sq]
private lemma gT (z:ℂ):d4 (-z)= -d4 z:=by
 have d:fs (-z)= -fs z:=by
  unfold fs;rw[←Equiv.tsum_eq gw,←tsum_neg];refine r9 fun om=> ?_;change dM (-z) ⟨-om.1,_⟩= -dM z om
  unfold dM;rw[cS,show (-z - -aj om.1)^3= -((z - aj om.1)^3) by
   ring,
   inv_neg,mul_neg]
 unfold d4;rw[d,show (-z)^3= -(z^3) by ring,inv_neg,mul_neg];ring
private lemma aQ (z:ℂ) (e:ℤ × ℤ):d4 (z+aj e)=d4 z:=by
 have j:∀w:ℂ,Summable (fun om:ℤ × ℤ=> -2*((w - aj om)^3)⁻¹):=fun w=>by
  have h1:Summable (Set.indicator {om:ℤ × ℤ | om≠0}
   (fun om:ℤ × ℤ=> -2*((w - aj om)^3)⁻¹)):=
   summable_subtype_iff_indicator.mp (fd w)
  exact (summable_congr_cofinite (f:=Set.indicator {om:ℤ × ℤ | om≠0} _)
   (g:=fun om:ℤ × ℤ=> -2*((w - aj om)^3)⁻¹)
   (eventually_cofinite.mpr ((Set.finite_singleton (0:ℤ × ℤ)).subset fun om hω=>
    kr fun t=>hω (Set.indicator_of_mem t _)))) |>.mp h1
 have d:∀w:ℂ,d4 w=∑' om:ℤ × ℤ,(-2*((w - aj om)^3)⁻¹):=fun w=>by
  have l:=Summable.tsum_eq_add_tsum_ite (j w) (0:ℤ × ℤ);rw[bb,ov] at l
  have i:fs w=∑' om:ℤ × ℤ,if om=0 then 0 else -2*((w - aj om)^3)⁻¹:=by
   have o:=tsum_subtype ({om:ℤ × ℤ | om≠0}) (fun om:ℤ × ℤ=> -2*((w - aj om)^3)⁻¹)
   refine o.trans (r9 fun om=> ?_)
   by_cases h:om=0
   · rw[mC h,Set.indicator_of_notMem (by simp[h])]
   · rw[lF h,Set.indicator_of_mem h]
  rw[l,←i];rfl
 rw[d (z+aj e),d z,←Equiv.tsum_eq (Equiv.addRight e)];refine r9 fun om=> ?_
 change -2*((z+aj e - aj (om+e))^3)⁻¹= -2*((z - aj om)^3)⁻¹
 rw[cr,show z+aj e - (aj om+aj e)=z - aj om by ring]
private lemma bj (S:Set ℂ) (hS:S.Countable):
 IsPreconnected Sᶜ:=by
 refine (IsPathConnected.isConnected ?_).isPreconnected
 have bq:∃p:ℂ,p∈Sᶜ:=by
  by_contra hall;push Not at hall
  exact od
   ((hS.image Complex.re).mono (by intro x _;exact⟨(x:ℂ),ln.mp (hall (x:ℂ)),rl x⟩))
 obtain⟨d,i⟩:=bq;refine⟨d,i,fun q hq=> ?_⟩
 by_cases l:q=d
 · subst l;exact JoinedIn.refl i
 let m:ℝ→ℂ:=fun y=>(d+q)/2+(y:ℂ)*(jA*(q - d))
 have j:∀(a b:ℂ) (e:ℝ),a≠b→e^2=1→(∀y:ℝ,m y - a=(1/2:ℂ)*(b - a)+((e*y:ℝ):ℂ)*(jA*(b - a)))→
  {y:ℝ | ∃t∈pb (0:ℝ) 1,a+(t:ℂ)*(m y - a)∈S}.Countable:=by
  intro a b e ch ac a1;have _ :Countable S:=hS.to_subtype
  let g:S→ℝ:=fun z=>let w:=(z.1 - a)/(b - a)
   if w.re=0 then 0 else e*(w.im/(2*w.re))
  refine (ly g).mono fun y ⟨t,⟨h,_⟩,hmem⟩=> ?_
  refine Set.mem_range.mpr ⟨⟨a+(t:ℂ)*(m y - a),hmem⟩, ?_⟩
  have b1:b - a≠0:=lo.mpr (Ne.symm ch)
  have hw:(a+(t:ℂ)*(m y - a) - a)/(b - a)=((t/2:ℝ):ℂ)+jA*((t*e*y:ℝ):ℂ):=by
   rw[a1 y];push_cast;field_simp[b1];ring
  dsimp only[g];rw[hw];have ak:(((t/2:ℝ):ℂ)+jA*((t*e*y:ℝ):ℂ)).re=t/2:=by simp
  have bp:(((t/2:ℝ):ℂ)+jA*((t*e*y:ℝ):ℂ)).im=t*e*y:=by simp
  rw[ak,bp,lF (by positivity)]
  have :e*(t*e*y/(2*(t/2)))=e^2*y:=by field_simp[h.ne']
  rw[this,ac,la]
 have bZ:=j d q 1 (Ne.symm l) (by norm_num) fun y=>by dsimp[m];push_cast;ring
 have b2:=j q d (-1) l (by norm_num) fun y=>by dsimp[m];push_cast;ring
 have o:∃y:ℝ,y∉{y | ∃t∈pb (0:ℝ) 1,d+(t:ℂ)*(m y - d)∈S}∪
   {y | ∃t∈pb (0:ℝ) 1,q+(t:ℂ)*(m y - q)∈S}:=by
  by_contra hall;push Not at hall;exact od ((bZ.union b2).mono fun y _=>hall y)
 obtain⟨y,hy⟩:=o;have ab:=not_or.mp hy
 have bc:JoinedIn Sᶜ d (m y):=⟨{
   toFun:=fun t=>d+((t:ℝ):ℂ)*(m y - d),continuous_toFun:=by fun_prop,
   source':=by simp,target':=by simp},fun t=>by
   by_cases h:(t:ℝ)=0
   · simpa[h] using i
   · exact fun hm=>ab.1 ⟨t.1,⟨lz t.2.1 (Ne.symm h),t.2.2⟩,hm⟩⟩
 have a2:JoinedIn Sᶜ q (m y):=⟨{
   toFun:=fun t=>q+((t:ℝ):ℂ)*(m y - q),continuous_toFun:=by fun_prop,
   source':=by simp,target':=by simp},fun t=>by
   by_cases h:(t:ℝ)=0
   · simpa[h] using hq
   · exact fun hm=>ab.2 ⟨t.1,⟨lz t.2.1 (Ne.symm h),t.2.2⟩,hm⟩⟩
 exact bc.trans a2.symm
private lemma aY (w:ℂ) (v:ℤ × ℤ):av (w+aj v)↔av w:=⟨fun⟨om,hω⟩=>⟨om - v,by
  rw[mc,cr,cS];linear_combination hω⟩,
  fun⟨om,hω⟩=>⟨om+v,by rw[cr,hω]⟩⟩
private lemma a4 {z:ℂ} (hz:¬av z) (γ:ℤ × ℤ):
 wp (z+aj γ)=wp z:=by
 have j:∀(e:ℤ × ℤ),(e=(1,0)∨e=(0,1))→∀w,¬av w→wp (w+aj e)=wp w:=fun e he=>by
  let U:Set ℂ:={w | av w}ᶜ;have l:IsOpen U:=bJ.isOpen_compl;have ab:IsPreconnected U:=bj _ (ly aj)
  let d:ℂ→ℂ:=fun w=>wp (w+aj e) - wp w
  have a2:∀w∈U,jZ d 0 w:=fun w hw=>by
   have h1:jZ (fun ζ=>wp (ζ+aj e)) (d4 (w+aj e)) w:=HasDerivAt.comp w (aN (mt (aY w e).mp hw))
     ((m8 w).add_const (aj e)) |> fun hd=>hd.congr_deriv (lY _)
   exact (h1.sub (aN hw)).congr_deriv (by rw[aQ w e,o9])
  let i:ℂ:= -(aj e)/2
  have o:i∈U:=by
   rintro⟨om,hω⟩
   rcases he with rfl | rfl
   · have h:=jF Complex.re hω;simp[i,aj] at h
     have :2*om.1= -1:=by exact_mod_cast (show (2*(om.1:ℝ))= -1 by linarith)
     omega
   · have h:=jF Complex.im hω;simp[i,aj] at h
     have :2*om.2= -1:=by exact_mod_cast (show (2*(om.2:ℝ))= -1 by linarith)
     omega
  have a1:d i=0:=by
   dsimp only[d,i];rw[show -aj e/2+aj e= -(-aj e/2) by ring,jn,o9]
  have bq:lU d U:=(jR l).mpr
   fun u hu=>(a2 u hu).differentiableAt.differentiableWithinAt
  have bp:d =ᶠ[𝓝 i] 0:=by
   obtain⟨ε,hε,t⟩:=jW.mp l i o;filter_upwards [se (jB hε)] with v hv
   have b2:d v=d i:=Convex.is_const_of_fderivWithin_eq_zero (mb i ε)
    (fun u hu=>(a2 u (t hu)).differentiableAt.differentiableWithinAt)
    (fun u hu=>by
     rw[oC (j6.uniqueDiffWithinAt hu)
      (a2 u (t hu)).differentiableAt,(a2 u (t hu)).hasFDerivAt.fderiv]
     ext;simp) hv (jB hε)
   exact b2.trans a1
  exact fun w hw=>jY.mp (bq.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   ab o bp hw)
 have ak:∀(a:ℤ) (w:ℂ),¬av w→wp (w+aj (a,0))=wp w:=fun a=>by
  induction a using Int.induction_on with
  | zero=>intro w _;rw[show aj (0,0)=0 from bb,nt]
  | succ k ih=>
    intro w hw
    have h1:aj ((k:ℤ)+1,(0:ℤ))=aj ((k:ℤ),0)+aj (1,0):=by
     rw[←cr];rfl
    rw[h1,←oa,j (1,0) (Or.inl rfl) _ (mt (aY w _).mp hw),ih w hw]
  | pred k ih=>
    intro w hw
    have h1:aj (-(k:ℤ) - 1,(0:ℤ))+aj (1,0)=aj (-(k:ℤ),0):=by
     rw[←cr];congr 1;ext<;>simp
    rw[←j (1,0) (Or.inl rfl) _ (mt (aY w _).mp hw),oa,h1,ih w hw]
 have ac:∀(b:ℤ) (w:ℂ),¬av w→wp (w+aj (0,b))=wp w:=fun b=>by
  induction b using Int.induction_on with
  | zero=>intro w _;rw[show aj (0,0)=0 from bb,nt]
  | succ k ih=>
    intro w hw
    have h1:aj ((0:ℤ),(k:ℤ)+1)=aj (0,(k:ℤ))+aj (0,1):=by
     rw[←cr];rfl
    rw[h1,←oa,j (0,1) (Or.inr rfl) _ (mt (aY w _).mp hw),ih w hw]
  | pred k ih=>
    intro w hw
    have h1:aj ((0:ℤ), -(k:ℤ) - 1)+aj (0,1)=aj (0, -(k:ℤ)):=by
     rw[←cr];congr 1;ext<;>simp
    rw[←j (0,1) (Or.inr rfl) _ (mt (aY w _).mp hw),oa,h1,ih w hw]
 have b1:aj γ=aj (γ.1,0)+aj (0,γ.2):=by
  rw[←cr];congr 1;ext<;>simp
 rw[b1,←oa,ac γ.2 _ (mt (aY z _).mp hz),ak γ.1 z hz]
private lemma fJ (z:ℂ):dS (jA*z)= -dS z:=by
 unfold dS;rw[←jh.tsum_eq (fun om=>fq (jA*z) om),←tsum_neg];refine r9 fun om=> ?_
 change ((jA*z - aj (-om.1.2,om.1.1))^2)⁻¹ - ((aj (-om.1.2,om.1.1))^2)⁻¹=
  -(((z - aj om.1)^2)⁻¹ - ((aj om.1)^2)⁻¹)
 rw[jx,show jA*z - jA*aj om.1=jA*(z - aj om.1) by
  ring,
  rJ,rJ,I_sq];rw[neg_one_mul,neg_one_mul,inv_neg,inv_neg];ring
private lemma jy (z:ℂ):wp (jA*z)= -wp z:=by
 simp only[wp,fJ,rJ,I_sq,neg_one_mul,inv_neg];ring
private lemma cF {z:ℂ} (hz:z∈jE (0:ℂ) 1) (d:z≠0):¬av z:=fun⟨om,hω⟩=>by
  rcases eq_or_ne om 0 with rfl | hn
  · exact d (by simpa[bb] using hω.symm)
  · linarith[cj ⟨om,hn⟩,hω▸jN.mp hz]
private lemma eF:j7 dS (jE 0 (1/2)):=fun z hz=>(dG fun om h=>by
  linarith[cj om,h▸jN.mp hz]).differentiableAt.differentiableWithinAt
private lemma dH {f:ℂ→ℂ} {c:ℂ} (h0:f 0=0)
 (hd:j7 f (jE 0 (1/2)))
 (hr:∀z∈jE (0:ℂ) (1/2),f (jA*z)=c*f z):
 j7 (dslope f 0) (jE 0 (1/2))∧(∀z,f z=z*dslope f 0 z)∧
  ∀z∈jE (0:ℂ) (1/2),dslope f 0 (jA*z)=(c* -jA)*dslope f 0 z:=by
 have j:j7 (dslope f 0) (jE 0 (1/2)):=(rU (se (by norm_num:(0:ℂ)∈jE 0 (1/2)))).mpr hd
 have i:∀z∈jE (0:ℂ) (1/2),z≠0→dslope f 0 (jA*z)=(c* -jA)*dslope f 0 z:=fun z hz d=>by
  rw[dslope_of_ne f (kE I_ne_zero d),dslope_of_ne f d,slope_def_field,
   slope_def_field,h0,ov,ov,hr z hz,lD,lD,mul_inv,
   Complex.inv_I];ring
 refine⟨j,fun z=>by simpa[h0,smul_eq_mul] using (sub_smul_dslope f 0 z).symm,fun z hz=> ?_⟩
 by_cases d:z=0
 · subst d
   have l:=j.continuousOn.continuousAt (se (by norm_num:(0:ℂ)∈jE 0 (1/2)))
   have o:kp (fun w=>dslope f 0 (jA*w)) 0:=
    ContinuousAt.comp (g:=dslope f 0) (f:=fun w=>jA*w) (by simpa using l) (jD.mul kK).continuousAt
   let u:ℕ→ℝ:=fun n=>(4*((n:ℝ)+1))⁻¹
   have h:Tendsto (fun n=>(u n:ℂ)) atTop (𝓝 0):=by
    have hr:Tendsto u atTop (𝓝 0):=by
     simpa[u,one_div,mul_inv,mul_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=
       ℝ)).const_mul (4⁻¹:ℝ)
    exact (lk.tendsto 0).comp hr
   have e:∀n,(u n:ℂ)∈jE (0:ℂ) (1/2)∧(u n:ℂ)≠0:=fun n=>
    ⟨by rw[jN,mu,lN (by positivity)];exact inv_lt_of_inv_lt₀ (by norm_num) (by
     linarith[Nat.cast_nonneg (α:=ℝ) n]),
     nq.mpr (pJ (by positivity))⟩
   exact rq (o.tendsto.comp h)
    (((k4.mul l).tendsto.comp h).congr fun n=>(i _ (e n).1 (e n).2).symm)
 · exact i z hz d
private def ad:ℂ:=20*dslope (dslope dS 0) 0 0
private lemma fZ:
 ∃h k:ℂ→ℂ,j7 h (jE 0 (1/2))∧j7 k (jE 0 (1/2))∧(∀z∈jE (0:ℂ) (1/2),dS z=(ad/20)*z^2+z^6*h z)∧
  (∀z∈jE (0:ℂ) (1/2),fs z=(ad/10)*z+z^5*k z):=by
 have zc:∀{f:ℂ→ℂ} {c:ℂ},c≠1→f (jA*0)=c*f 0→f 0=0:=fun hc h=>
  k1 (lo.mpr hc) (by rw[lc] at h;linear_combination -h)
 have a2:(jA:ℂ)≠1:=fun h=>by simpa using jF Complex.im h
 have ac:(-jA:ℂ)≠1:=fun h=>by simpa using jF Complex.im h
 obtain⟨cX,c0,b2⟩:=dH (c:= -1) (zc (c:= -1) (by norm_num) (by simpa using fJ 0))
  eF fun z _=>by simpa using fJ z
 have o:∀z∈jE (0:ℂ) (1/2),dslope dS 0 (jA*z)=jA*dslope dS 0 z:=fun z hz=>by simpa using b2 z hz
 obtain⟨cT,ct,b1⟩:=dH (zc a2 (o 0 (by norm_num))) cX o
 let d:=dslope (dslope dS 0) 0;let g0:ℂ→ℂ:=fun z=>d z - d 0
 obtain⟨cM,cp,bq⟩:=dH (c:=1) (by simp[g0]:g0 0=0) (cT.sub (kM _))
  fun z hz=>by simp only[g0,la];rw[show d (jA*z)=d z by simpa[d] using b1 z hz]
 have l:∀z∈jE (0:ℂ) (1/2),dslope g0 0 (jA*z)= -jA*dslope g0 0 z:=fun z hz=>by simpa using bq z hz
 obtain⟨c2,ch,bp⟩:=dH (zc ac (l 0 (by norm_num))) cM l
 let t:=dslope (dslope g0 0) 0
 have j:∀z∈jE (0:ℂ) (1/2),t (jA*z)=(-1:ℂ)*t z:=fun z hz=>by simpa[t,mul_assoc] using bp z hz
 obtain⟨c1,a1,bc⟩:=dH (zc (by norm_num) (j 0 (by norm_num))) c2 j
 have i:∀z∈jE (0:ℂ) (1/2),dslope t 0 (jA*z)=jA*dslope t 0 z:=fun z hz=>by
   simpa[mul_assoc] using bc z hz
 obtain⟨e,bZ,_⟩:=dH (zc a2 (i 0 (by norm_num))) c1 i
 let h:=dslope (dslope (dslope (dslope g0 0) 0) 0) 0
 have ak:∀z∈jE (0:ℂ) (1/2),dS z=(ad/20)*z^2+z^6*h z:=fun z _=>by
  have :d z - d 0=z^4*h z:=by change g0 z=_;rw[cp z,ch z];dsimp only[t] at a1;rw[a1 z,bZ z];ring
  rw[c0 z,ct z];change z*(z*d z)=_
  rw[show d z=ad/20+z^4*h z by dsimp[ad,d];linear_combination this];ring
 refine⟨h,fun z=>6*h z+z*deriv h z,e,
  (e.const_mul 6).add (os.mul (e.analyticOnNhd j6).deriv.differentiableOn),
  ak,fun z hz=> ?_⟩
 have h1:jZ dS (fs z) z:=dG fun om hw=>by linarith[cj om,hw▸jN.mp hz]
 have h2:jZ (fun w=>(ad/20)*w^2+w^6*h w)
  ((ad/10)*z+z^5*(6*h z+z*deriv h z)) z:=by
  exact ((((qR 2 z).const_mul (ad/20)).add
   ((qR 6 z).mul (e.differentiableAt (se hz)).hasDerivAt))).congr_deriv (by push_cast;ring)
 exact (h1.congr_of_eventuallyEq (jU (se hz) fun u hu=>(ak u hu).symm)).unique h2
private def jl (a b:ℝ):Set ℂ:=
 {z | z.re∈kv a (a+1)∧z.im∈kv b (b+1)}
private lemma fK (a b:ℝ):nX (jl a b):=by
 have :jl a b=(fun p:ℝ × ℝ=>(p.1:ℂ)+jA*(p.2:ℂ)) ''
  (kv a (a+1)×ˢ kv b (b+1)):=by
  ext w;exact⟨fun h=>⟨(w.re,w.im),h,pM (by simp) (by
   simp)⟩,
   fun⟨_,⟨ha,hb⟩,hw⟩=>hw▸⟨by simpa using ha,by simpa using hb⟩⟩
 rw[this];exact (lH.prod lH).image (by fun_prop)
private lemma dz (a b:ℝ) (w:ℂ):∃ γ:ℤ × ℤ,w+aj γ∈jl a b:=⟨(-⌊w.re - a⌋, -⌊w.im - b⌋),⟨by
   have:=Int.floor_le (w.re - a);simp[aj];linarith,
   by have:=qN (w.re - a);simp[aj];linarith⟩,
  ⟨by
   have:=Int.floor_le (w.im - b);simp[aj];linarith,
   by have:=qN (w.im - b);simp[aj];linarith⟩⟩
private theorem ft {z:ℂ} (hz:¬av z):d4 z^2=4*wp z^3 - ad*wp z:=by
 classical
 let Δ:ℂ→ℂ:=fun w=>if av w then 0 else d4 w^2 - 4*wp w^3+ad*wp w
 have i:∀w l,Δ (w+aj l)=Δ w:=fun w l=>by
  by_cases hw:av w
  · simp[Δ,hw,(aY w l).mpr hw]
  · simp[Δ,hw,mt (aY w l).mp hw,aQ,a4 hw]
 obtain⟨h,k,d,j,a1,ak⟩:=fZ;let g:=ad/20
 let Q:ℂ→ℂ:=fun w=> -4*k w+4*g^2+4*g*k w*w^4+k w^2*w^8 -
  12*g^2 - 12*h w - 4*g^3*w^4 - 24*g*h w*w^4 - 12*g^2*h w*w^8 -
  12*h w^2*w^8 - 12*g*h w^2*w^12 - 4*h w^3*w^16+20*g^2+
  20*g*h w*w^4
 have hΔQ:∀w∈jE (0:ℂ) (1/2),Δ w=w^2*Q w:=fun w hw=>by
  by_cases e:w=0
  · simp[Δ,e,show av 0 from⟨0,bb⟩]
  · have ac:=cF (jG (by norm_num) hw) e
    have h1:=a1 w hw;have h2:=ak w hw
    have ab:w^6*Δ w=w^8*Q w:=by
     dsimp only[Δ];rw[lF ac];simp only[wp,d4,h1,h2,Q,g]
     have e1:w^3*(-2*(w^3)⁻¹+(ad/10*w+w^5*k w))= -2+ad/10*w^4+w^8*k w:=by field_simp[e];ring
     have e2:w^2*((w^2)⁻¹+(ad/20*w^2+w^6*h w))=1+ad/20*w^4+w^8*h w:=by field_simp[e];ring
     calc w^6*((-2*(w^3)⁻¹+(ad/10*w+w^5*k w))^2 -
           4*((w^2)⁻¹+(ad/20*w^2+w^6*h w))^3+
           ad*((w^2)⁻¹+(ad/20*w^2+w^6*h w)))
           =(w^3*(-2*(w^3)⁻¹+(ad/10*w+w^5*k w)))^2 -
            4*(w^2*((w^2)⁻¹+(ad/20*w^2+w^6*h w)))^3+
            ad*w^4*(w^2*((w^2)⁻¹+(ad/20*w^2+w^6*h w))):=by ring
          _ =_:=by rw[e1,e2];ring
    exact k1 (lg 6 e) (by linear_combination ab)
 have a2:j7 Q (jE 0 (1/2)):=by
  have p:∀n:ℕ,j7 (fun w:ℂ=>w^n) (jE 0 (1/2)):=fun n=>os.pow n
  have q1:j7 (fun w=> -4*k w+4*g^2+4*g*k w*w^4+k w^2*w^8) (jE 0 (1/2)):=
   (((j.const_mul _).add_const _).add ((j.const_mul _).mul (p 4))).add ((j.pow 2).mul (p 8))
  have q2:j7 (fun w=>12*g^2+12*h w+4*g^3*w^4+24*g*h w*w^4+12*g^2*h w*w^8) (jE 0 (1/2)):=
   (((((d.const_mul _).const_add _).add ((p 4).const_mul _)).add ((d.const_mul _).mul (p 4))).add ((
     d.const_mul _).mul (p 8)))
  have q3:j7 (fun w=>12*h w^2*w^8+12*g*h w^2*w^12+4*h w^3*w^16 - 20*g^2 - 20*g*h w*w^4) (jE 0 (
    1/2)):=
   ((((((d.pow 2).const_mul _).mul (p 8)).add (((d.pow 2).const_mul _).mul (p 12))).add (((d.pow
     3).const_mul _).mul (p 16))).sub_const _).sub ((d.const_mul _).mul (p 4))
  exact ((q1.sub q2).sub q3).congr fun u _=>by dsimp only[Q];simp only[Pi.sub_apply];ring
 have hΔ0:j7 Δ (jE 0 (1/2)):=((os.pow 2).mul a2).congr hΔQ
 have hΔe:Differentiable ℂ Δ:=fun w=>by
  by_cases hw:av w
  · obtain⟨om,rfl⟩:=hw
    have h0:jV Δ (aj om - aj om):=by rw[o9];exact hΔ0.differentiableAt (se (by norm_num))
    exact (DifferentiableAt.comp (g:=Δ) (f:=fun v=>v - aj om) (aj om) h0 (jX.sub_const (aj
      om))).congr_of_eventuallyEq
     (kx fun u=>show Δ u=Δ (u - aj om) by rw[mc,←cS];exact (i u (-om)).symm)
  · exact ((((aT hw).pow 2).sub
     (((aN hw).differentiableAt.pow 3).const_mul 4)).add
     ((aN hw).differentiableAt.const_mul ad)).congr_of_eventuallyEq
     (jU (bJ.isOpen_compl.mem_nhds hw) fun u hu=>lF hu)
 obtain⟨o,_,t⟩:=(fK 0 0).exists_isMaxOn ⟨0,by simp[jl]⟩
  (continuous_norm.comp hΔe.continuous).continuousOn
 have :Δ z=0:=(hΔe.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨‖Δ o‖,by
  rintro _ ⟨u,rfl⟩;obtain⟨l,hγ⟩:=dz 0 0 u
  rw[←i u l];exact t hγ⟩) z 0).trans (by simp[hΔQ 0 (by norm_num)])
 simp only[Δ,lF hz] at this;linear_combination this
private def f6 (f:ℂ→ℂ) (a b:ℝ):ℂ:=((∫ x in a..a+1,f ((x:ℂ)+(b:ℂ)*jA)) -
  ∫ x in a..a+1,f ((x:ℂ)+((b+1:ℝ):ℂ)*jA))+
 jA*(∫ y in b..b+1,f (((a+1:ℝ):ℂ)+(y:ℂ)*jA)) -
 jA*(∫ y in b..b+1,f ((a:ℂ)+(y:ℂ)*jA))
private def eG (a b:ℝ):Set ℂ:=
 {z∈jl a b | z.re=a∨z.re=a+1∨z.im=b∨z.im=b+1}
private lemma gX {f g:ℂ→ℂ} {a b:ℝ}
 (d:kd f (eG a b)) (hg:kd g (eG a b)):
 f6 (fun z=>f z+g z) a b=f6 f a b+f6 g a b:=by
 have l:∀{y:ℝ},y=b∨y=b+1→∀x∈Set.uIcc a (a+1),(x:ℂ)+(y:ℂ)*jA∈eG a b:=fun hy x hx=>by
  rw[kF (by linarith)] at hx
  rcases hy with rfl | rfl<;>exact⟨⟨by simpa using hx,by simp⟩,by simp⟩
 have j:∀{x:ℝ},x=a∨x=a+1→∀y∈Set.uIcc b (b+1),(x:ℂ)+(y:ℂ)*jA∈eG a b:=fun hx y hy=>by
  rw[kF (by linarith)] at hy
  rcases hx with rfl | rfl<;>exact⟨⟨by simp,by simpa using hy⟩,by simp⟩
 have i:∀{h:ℂ→ℂ},kd h (eG a b)→∀{y:ℝ},y=b∨y=b+1→
  IntervalIntegrable (fun x:ℝ=>h ((x:ℂ)+(y:ℂ)*jA)) volume a (a+1):=
  fun{h} hh {y} hy=>(hh.comp (g:=h) (f:=fun x:ℝ=>(x:ℂ)+(y:ℂ)*jA) (lk.add jD).continuousOn (l
    hy)).intervalIntegrable
 have e:∀{h:ℂ→ℂ},kd h (eG a b)→∀{x:ℝ},x=a∨x=a+1→
  IntervalIntegrable (fun y:ℝ=>h ((x:ℂ)+(y:ℂ)*jA)) volume b (b+1):=
  fun{h} hh {x} hx=>(hh.comp (g:=h) (f:=fun y:ℝ=>(x:ℂ)+(y:ℂ)*jA) (jD.add (lk.mul jD)).continuousOn (
    j hx)).intervalIntegrable
 unfold f6
 rw[nM (i d (Or.inl rfl)) (i hg (Or.inl rfl)),nM (i d (Or.inr rfl)) (i hg (Or.inr rfl)),
  nM (e d (Or.inr rfl)) (e hg (Or.inr rfl)),
  nM (e d (Or.inl rfl)) (e hg (Or.inl rfl))];ring
private lemma jo {f g:ℂ→ℂ} {a b:ℝ} (h:∀z∈eG a b,f z=g z):
 f6 f a b=f6 g a b:=by
 have e1:∀{y:ℝ},y=b∨y=b+1→∀x∈Set.uIcc a (a+1),f ((x:ℂ)+(y:ℂ)*jA)=g ((x:ℂ)+(y:ℂ)*jA):=fun hy x hx=>by
  rw[kF (by linarith)] at hx
  exact h _ (by rcases hy with rfl | rfl<;>exact⟨⟨by simpa using hx,by simp⟩,by simp⟩)
 have e2:∀{x:ℝ},x=a∨x=a+1→∀y∈Set.uIcc b (b+1),f ((x:ℂ)+(y:ℂ)*jA)=g ((x:ℂ)+(y:ℂ)*jA):=fun hx y hy=>by
  rw[kF (by linarith)] at hy
  exact h _ (by rcases hx with rfl | rfl<;>exact⟨⟨by simp,by simpa using hy⟩,by simp⟩)
 unfold f6
 rw[jJ (e1 (Or.inl rfl)),jJ (e1 (Or.inr rfl)),jJ (e2 (Or.inr rfl)),jJ (e2 (Or.inl rfl))]
private lemma gx {a b:ℝ} {w:ℂ} (d:w.re∈nL a (a+1))
 (e:w.im∈nL b (b+1)):
 f6 (fun z=>(z - w)⁻¹) a b=2*jO*jA:=by
 have hh:∀(y:ℝ),y≠w.im→∫ x in a..a+1,((x:ℂ)+(y:ℂ)*jA - w)⁻¹=Complex.log (((a+1:ℝ):ℂ)+(y:ℂ)*jA - w) -
  Complex.log ((a:ℂ)+(y:ℂ)*jA - w):=fun y hy=>by
  exact ms
   (f:=fun x:ℝ=>Complex.log ((x:ℂ)+(y:ℂ)*jA - w))
   (fun x _=>by
    have hs:=Complex.mem_slitPlane_iff.mpr (Or.inr (show ((x:ℂ)+(y:ℂ)*jA - w).im≠0 by
     simpa using lo.mpr hy))
    have hd:jZ (fun x:ℝ=>(x:ℂ)+(y:ℂ)*jA - w) 1 x:=by
     simpa using ((oc.hasDerivAt (x:=x)).add_const ((y:ℂ)*jA)).sub_const w
    have j:=(qy hs).comp x hd;rw[lY] at j;exact j)
   (((lk.add jD |>.sub jD).continuousOn.inv₀ fun x _ h=>hy (by
    have h0:=jF Complex.im h;simp at h0;linarith)).intervalIntegrable)
 have l:jA*(∫ y in b..b+1,(((a+1:ℝ):ℂ)+(y:ℂ)*jA - w)⁻¹)=
  Complex.log (((a+1:ℝ):ℂ)+((b+1:ℝ):ℂ)*jA - w) -
  Complex.log (((a+1:ℝ):ℂ)+(b:ℂ)*jA - w):=by
  rw[←oy]
  exact ms
   (f:=fun y:ℝ=>Complex.log (((a+1:ℝ):ℂ)+(y:ℂ)*jA - w))
   (fun y _=>by
    have hs:=Complex.mem_slitPlane_iff.mpr (Or.inl (show (((a+1:ℝ):ℂ)+(y:ℂ)*jA - w).re>0 by
     have:=d.2;simp;linarith))
    have hd:jZ (fun y:ℝ=>((a+1:ℝ):ℂ)+(y:ℂ)*jA - w) jA y:=by
     simpa using (((oc.hasDerivAt (x:=y)).mul_const jA).const_add ((a+1:ℝ):ℂ)).sub_const w
    have j:=(qy hs).comp y hd;rw[lw] at j;exact j)
   ((lq.mul ((jD.add (lk.mul jD) |>.sub jD).continuousOn.inv₀ fun y _ h=>by
    have h0:=jF Complex.re h;simp at h0;linarith[d.2])).intervalIntegrable)
 have o:jA*(∫ y in b..b+1,((a:ℂ)+(y:ℂ)*jA - w)⁻¹)=Complex.log (w - ((a:ℂ)+((b+1:ℝ):ℂ)*jA)) -
  Complex.log (w - ((a:ℂ)+(b:ℂ)*jA)):=by
  rw[←oy]
  exact ms
   (f:=fun y:ℝ=>Complex.log (w - ((a:ℂ)+(y:ℂ)*jA)))
   (fun y _=>by
    have hs:=Complex.mem_slitPlane_iff.mpr (Or.inl (show (w - ((a:ℂ)+(y:ℂ)*jA)).re>0 by
     have:=d.1;simp;linarith))
    have hd:jZ (fun y:ℝ=>w - ((a:ℂ)+(y:ℂ)*jA)) (-jA) y:=by
     simpa using (((oc.hasDerivAt (x:=y)).mul_const jA).const_add (a:ℂ)).const_sub w
    have j:=(qy hs).comp y hd
    rw[show (w - ((a:ℂ)+(y:ℂ)*jA))⁻¹* -jA=jA*((a:ℂ)+(y:ℂ)*jA - w)⁻¹ by
     rw[←neg_sub w,inv_neg];ring] at j;exact j)
   ((lq.mul ((jD.add (lk.mul jD) |>.sub jD).continuousOn.inv₀ fun y _ h=>by
    have h0:=jF Complex.re h;simp at h0;linarith[d.1])).intervalIntegrable)
 have i:∀{u:ℂ},u.im<0→Complex.log (-u)=Complex.log u+jO*jA:=fun{u} hu=>by
  rw[Complex.log,Complex.log,qp,arg_neg_eq_arg_add_pi_of_im_neg hu];push_cast;ring
 have h1:=i (u:=w - ((a:ℂ)+((b+1:ℝ):ℂ)*jA)) (by simp;linarith[e.2])
 have h2:=i (u:=(a:ℂ)+(b:ℂ)*jA - w) (by simp;linarith[e.1])
 rw[neg_sub] at h1 h2;unfold f6;rw[hh b (ne_of_lt e.1),hh (b+1) (oZ e.2),l,o,h2,h1];ring
private lemma dU {K U:Set ℂ} (hK:nX K) (hU:IsOpen U) (ab:K⊆U)
 (c2:IsPreconnected U) {f:ℂ→ℂ} (hf:j7 f U)
 (cT:∃z₀∈U,f z₀≠0):
 ∃(L:List ℂ) (g:ℂ→ℂ),(∀w∈L,w∈K)∧j7 g U∧(∀z∈K,g z≠0)∧∀z∈U,f z=(L.map (fun w=>z - w)).prod*g z:=by
 have ch:lU f U:=hf.analyticOnNhd hU
 have bZ:∀z∈U,analyticOrderAt f z≠⊤:=fun z hz ht=>
  cT.choose_spec.2 (ch.eqOn_zero_of_preconnected_of_eventuallyEq_zero c2 hz
   (analyticOrderAt_eq_top.mp ht) cT.choose_spec.1)
 have o:{z∈K | f z=0}.Finite:=by
  have hc:∀z∈K,∃r>(0:ℝ),∀w∈jE z r,w≠z→f w≠0:=fun z hz=>by
   obtain⟨r,hr,h⟩:=jM.mp (mm.mp
    ((ch z (ab hz)).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0=>
     bZ z (ab hz) (analyticOrderAt_eq_top.mpr h0)))
   exact⟨r,hr,fun w hw bp=>h hw bp⟩
  choose r hr bp using hc
  obtain⟨t,d1⟩:=hK.elim_nhds_subcover' (fun z hz=>jE z (r z hz))
   fun z hz=>se (jB (hr z hz))
  refine (t.image Subtype.val).finite_toSet.subset fun w ⟨a1,c0⟩=> ?_
  obtain⟨z,dr⟩:=jT.mp (d1 a1);obtain⟨i,dv⟩:=jT.mp dr
  by_contra h';exact bp z.1 z.2 w dv (fun e=>h' (Finset.mem_image.mpr ⟨z,i,e.symm⟩)) c0
 let T:=o.toFinset
 suffices ∀N (d:ℂ→ℂ),j7 d U→(∑ z∈T,(analyticOrderAt d z).toNat)=N→
  (∀z∈K,z∉T→d z≠0)→(∀z∈T,analyticOrderAt d z≠⊤)→
  ∃(L:List ℂ) (g:ℂ→ℂ),(∀w∈L,w∈K)∧j7 g U∧(∀z∈K,g z≠0)∧∀z∈U,d z=(L.map (fun w=>z - w)).prod*g z from
  this _ f hf rfl (fun z hz hn h0=>hn (o.mem_toFinset.mpr ⟨hz,h0⟩))
   fun z hz=>bZ z (ab (o.mem_toFinset.mp hz).1)
 intro N;induction N with
 | zero=>
   intro d l ac bc c1;refine⟨[],d,by simp,l,fun z hz=> ?_,by simp⟩
   by_cases i:z∈T
   · have ds:=qx ((single_le_sum (fun _ _=>Nat.zero_le _) i).trans ac.le)
     exact ((l.analyticOnNhd hU z (ab hz)).analyticOrderAt_eq_zero).mp
      ((ENat.toNat_eq_zero.mp ds).resolve_right (c1 z i))
   · exact bc z hz i
 | succ N ih=>
   intro d l ac bc c1
   obtain⟨w,cM,ct⟩:=Finset.exists_ne_zero_of_sum_ne_zero (ac.trans_ne N.succ_ne_zero)
   have a1:w∈K:=(o.mem_toFinset.mp cM).1
   have c0:d w=0:=by
    by_contra bp;exact ct (by simp[((l.analyticOnNhd hU w (ab a1)).analyticOrderAt_eq_zero).mpr bp])
   let j:=dslope d w
   have bq:j7 j U:=(rU (hU.mem_nhds (ab a1))).mpr l
   have b1:∀z,d z=(z - w)*j z:=fun z=>by
    simpa[c0,smul_eq_mul] using (sub_smul_dslope d w z).symm
   have b2:∀z∈T,analyticOrderAt d z=(if z=w then 1 else 0)+analyticOrderAt j z:=by
    intro z i;have dj:=ab (o.mem_toFinset.mp i).1
    have hl:AnalyticAt ℂ (fun u=>u - w) z:=analyticAt_id.sub analyticAt_const
    have dP:analyticOrderAt d z=analyticOrderAt ((fun u=>u - w)*j) z:=
     analyticOrderAt_congr (kx fun u=>b1 u)
    rw[dP,analyticOrderAt_mul hl (bq.analyticOnNhd hU z dj)]
    by_cases cp:z=w
    · subst cp;rw[mC rfl,show analyticOrderAt (fun u=>u - z) z=((1:ℕ):ENat) from (
        hl.analyticOrderAt_eq_natCast).mpr ⟨fun _=>1,analyticAt_const,lx,kx fun _=>by simp⟩];rfl
    · simp[cp,hl.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr cp)]
   have ak:∀z∈T,analyticOrderAt j z≠⊤:=fun z i ht=>c1 z i (by rw[b2 z i,ht,add_top])
   have a2:(∑ z∈T,(analyticOrderAt j z).toNat)=N:=by
    have he:∀z∈T,(analyticOrderAt d z).toNat=
     (if z=w then 1 else 0)+(analyticOrderAt j z).toNat:=fun z i=>by
     obtain⟨m,hm⟩:=ENat.ne_top_iff_exists.mp (ak z i)
     have h:=b2 z i;rw[←hm] at h ⊢;rw[h];split_ifs<;>simp
    have hs:=(ks rfl he).symm.trans ac;rw[mg,sum_ite_eq' T w (fun _=>(1:ℕ)),mC cM] at hs;omega
   obtain⟨L,g,ea,hg,cX,d2⟩:=ih j bq a2
    (fun z hz hn h0=>bc z hz hn (by rw[b1 z,h0,lc])) ak
   exact⟨w::L,g,fun u hu=>(List.mem_cons.mp hu).elim (· ▸a1) (ea u),hg,cX,
    fun z hz=>by rw[b1 z,d2 z hz];simp[mul_assoc]⟩
private lemma e7 (L:List ℂ) {z:ℂ} (hz:∀w∈L,z≠w):
 jZ (fun u=>(L.map (fun w=>u - w)).prod)
  ((L.map (fun w=>z - w)).prod*(L.map (fun w=>(z - w)⁻¹)).sum) z:=by
 induction L with
 | nil=>simpa using qg z (1:ℂ)
 | cons w L ih=>
   have d:z - w≠0:=lo.mpr (hz w List.mem_cons_self)
   have hd:=((m8 z).sub_const w).mul (ih fun u hu=>hz u (List.mem_cons_of_mem w hu))
   simp only[List.map_cons,List.prod_cons,List.sum_cons]
   refine hd.congr_deriv ?_;have hi:(z - w)*(z - w)⁻¹=1:=mB d;dsimp;linear_combination -(L.map (fun
     u=>z - u)).prod*hi
private lemma fu (c:ℂ) (S:Finset ℂ):
 ∃(a b:ℝ) (L:List ℂ),a∈nL (-1:ℝ) 0∧b∈nL (-1:ℝ) 0∧(∀s∈S,∀k:ℤ,s.re+k≠a∧s.im+k≠b)∧
  (∀w∈L,¬av w∧wp w=c)∧L.length=2∧
  (∀z,z.re∈nL a (a+1)→z.im∈nL b (b+1)→¬av z→wp z=c→z∈L∧(d4 z=0→2≤ L.count z)):=by
 classical
 let U:Set ℂ:={z | ∀om:aJ,z≠aj om.1}
 have ak:IsOpen U:=by
   convert cV.isOpen_compl using 1;ext z;exact⟨fun h ⟨om,he⟩=>h om he.symm,fun h om he=>h ⟨om,
    he.symm⟩⟩
 let F:ℂ→ℂ:=fun z=>if z=0 then 1 else z^2*(wp z - c)
 have hB:∀z∈jE (0:ℂ) 1,F z=1+z^2*(dS z - c):=fun z hz=>by
  by_cases h0:z=0
  · simp[F,h0]
  · simp only[F,lF h0,wp];field_simp[h0];ring
 have f3:j7 F U:=fun z hz=>by
  by_cases h0:z=0
  · subst h0
    exact (((kV (1:ℂ)).add ((jX.pow 2).mul
     ((eF.differentiableAt (se (by
      norm_num:(0:ℂ)∈jE 0 (1/2)))).sub
      (kV c)))).congr_of_eventuallyEq
     (jU (se (by
      norm_num:(0:ℂ)∈jE 0 (1/2))) fun w hw=>
      (hB w (jG (by norm_num) hw)))).differentiableWithinAt
  · have l:¬av z:=fun⟨om,hω⟩=>
     (eq_or_ne om 0).elim (fun e=>h0 (by simpa[e,bb] using hω.symm)) (fun e=>hz ⟨om,e⟩ hω.symm)
    exact (((jX.pow 2).mul (((aN l).differentiableAt).sub
     (kV c))).congr_of_eventuallyEq
     (jU (k6.mem_nhds h0) fun w hw=>lF hw)).differentiableWithinAt
 have a2:IsPreconnected U:=by
  convert bj _ (ly fun om:aJ=>aj om.1) using 1
  ext z;exact⟨fun h ⟨om,he⟩=>h om he.symm,fun h om he=>h ⟨om,he.symm⟩⟩
 have gb:(0:ℂ)∈U:=fun om h=>by have:=jF norm h;rw[norm_zero] at this;linarith[cj om]
 let K0:Set ℂ:={z | z.re∈kv (-3/4:ℝ) (3/4)∧z.im∈kv (-3/4:ℝ) (3/4)}
 have f2:nX K0:=by
  have :K0=(fun p:ℝ × ℝ=>(p.1:ℂ)+jA*(p.2:ℂ)) ''
   (kv (-3/4:ℝ) (3/4)×ˢ kv (-3/4:ℝ) (3/4)):=by
   ext w;exact⟨fun h=>⟨(w.re,w.im),h,pM (by simp) (by
    simp)⟩,
    fun⟨_,⟨ha,hb⟩,hw⟩=>hw▸⟨by simpa using ha,by simpa using hb⟩⟩
  rw[this];exact (lH.prod lH).image (by fun_prop)
 have bp:K0⊆U:=fun z ⟨hr,hi⟩ ⟨om,hne⟩ h=>by
  have h1:(aj om).re=z.re:=jF Complex.re h.symm;have h2:(aj om).im=z.im:=jF Complex.im h.symm
  rw[js] at h1;rw[jt] at h2;have hJ:(-1:ℤ)<om.1:=by exact_mod_cast (by linarith[hr.1]:(-1:ℝ)<om.1)
  have hI:om.1<1:=by exact_mod_cast (by linarith[hr.2]:(om.1:ℝ)<1)
  have hH:(-1:ℤ)<om.2:=by exact_mod_cast (by linarith[hi.1]:(-1:ℝ)<om.2)
  have hG:om.2<1:=by exact_mod_cast (by linarith[hi.2]:(om.2:ℝ)<1)
  exact hne (mW (by omega:om.1=0) (by omega:om.2=0))
 obtain⟨L0,_,_,_,eh,dj⟩:=dU f2 ak bp a2 f3
  ⟨0,gb,by simp[F]⟩
 let gf:Set ℝ:=(⋃ s∈(S:Set ℂ),m0 fun k:ℤ=>s.re+k)∪
  (⋃ w∈({w | w∈L0}:Set ℂ),m0 fun k:ℤ=>w.re+k)
 let gj:Set ℝ:=(⋃ s∈(S:Set ℂ),m0 fun k:ℤ=>s.im+k)∪
  (⋃ w∈({w | w∈L0}:Set ℂ),m0 fun k:ℤ=>w.im+k)
 have er:gf.Countable:=(S.countable_toSet.biUnion fun _ _=>ly _).union
  (L0.finite_toSet.countable.biUnion fun _ _=>ly _)
 have es:gj.Countable:=(S.countable_toSet.biUnion fun _ _=>ly _).union
  (L0.finite_toSet.countable.biUnion fun _ _=>ly _)
 have dr:¬(nL (-3/4:ℝ) (-1/4)).Countable:=fun h=>od (by
   let φ:ℝ→ℝ:=fun t=> -1/2+t/(8*(1+ |t|))
   have hφm:∀t,φ t∈nL (-3/4:ℝ) (-1/4):=fun t=>by
    have :0<8*(1+ |t|):=by positivity
    dsimp[φ];constructor<;>rw[←rO]<;>field_simp<;>linarith[le_abs_self t,neg_le_abs t]
   have hφi:kT φ:=fun x y he=>by
    have e:x/(8*(1+ |x|))=y/(8*(1+ |y|)):=by dsimp[φ] at he;linarith
    have ea:=jF abs e;have px:0<8*(1+ |x|):=by positivity
    have py:0<8*(1+ |y|):=by positivity
    rw[abs_div,abs_div,kX px,kX py] at ea;have hs: |x| = |y| :=by field_simp at ea;linarith
    rw[hs] at e;exact (div_left_inj' py.ne').mp e
   exact Set.Countable.mono (fun t _=>hφm t) (h.preimage hφi))
 obtain⟨a,bZ,ev⟩:=pw fun hs=>dr (er.mono hs);obtain⟨b,b2,eu⟩:=pw fun hs=>dr (es.mono hs)
 have ct:a∈nL (-1:ℝ) 0:=⟨by linarith[bZ.1],by linarith[bZ.2]⟩
 have cp:b∈nL (-1:ℝ) 0:=⟨by linarith[b2.1],by linarith[b2.2]⟩
 have d:jl a b⊆U:=fun z ⟨hr,hi⟩=>bp ⟨⟨by linarith[hr.1,bZ.1],by
   linarith[hr.2,bZ.2]⟩,
   ⟨by linarith[hi.1,b2.1],by linarith[hi.2,b2.2]⟩⟩
 have i:∀z∈eG a b,¬av z∧F z≠0∧wp z≠c:=fun z ⟨j,hside⟩=>by
  have d2:z∈K0:=⟨⟨by linarith[j.1.1,bZ.1],by
   linarith[j.1.2,bZ.2]⟩,
   ⟨by linarith[j.2.1,b2.1],by linarith[j.2.2,b2.2]⟩⟩
  have o:z≠0:=by
   rintro rfl;simp at hside;rcases hside with h | h | h | h<;>linarith[ct.1,ct.2,cp.1,cp.2]
  have l:¬av z:=fun⟨om,hω⟩=>(eq_or_ne om 0).elim (fun e=>o (by simpa[e,bb] using hω.symm))
    (fun e=>bp d2 ⟨om,e⟩ hω.symm)
  have c0:F z≠0:=fun h0=>by
   rw[dj z (bp d2)] at h0
   rcases m6.mp h0 with hp | hg
   · have :∃w∈L0,z - w=0:=by simpa[List.prod_eq_zero_iff] using hp
     obtain⟨w,cT,c2⟩:=this;rw[jY.mp c2] at hside
     rcases hside with h | h | h | h
     · exact ev (Or.inr (n2 cT ⟨0,by simpa using h⟩))
     · exact ev (Or.inr (n2 cT ⟨-1,by simp;linarith⟩))
     · exact eu (Or.inr (n2 cT ⟨0,by simpa using h⟩))
     · exact eu (Or.inr (n2 cT ⟨-1,by simp;linarith⟩))
   · exact eh z d2 hg
  exact⟨l,c0,fun hc=>c0 (by simp[F,o,hc])⟩
 obtain⟨L,g,h8,b1,a1,ab⟩:=dU (fK a b) ak d
  a2 f3 ⟨0,gb,by simp[F]⟩
 have bc:∀w∈L,¬av w∧wp w=c∧w.re∈nL a (a+1)∧w.im∈nL b (b+1):=by
  intro w hw;have ac:=h8 w hw
  have e0:F w=0:=by
   rw[ab w (d ac)];exact mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.mpr ⟨w,hw,o9 w⟩)) _
  have ed:w≠0:=fun e=>by simp[F,e] at e0
  have cX:w∉eG a b:=fun hb=>(i w hb).2.1 e0
  have l:¬av w:=fun⟨om,hω⟩=>(eq_or_ne om 0).elim (fun e=>ed (by simpa[e,bb] using hω.symm))
    (fun e=>d ac ⟨om,e⟩ hω.symm)
  have cM:wp w=c:=jY.mp ((m6.mp (by
   simpa[F,ed] using e0)).resolve_left
   (lg 2 ed))
  refine⟨l,cM,⟨lz ac.1.1 fun e=>cX ⟨ac,Or.inl e.symm⟩,lz ac.1.2 fun e=>cX ⟨ac,Or.inr (Or.inl e)⟩⟩,
   ⟨lz ac.2.1 fun e=>cX ⟨ac,Or.inr (Or.inr (Or.inl e.symm))⟩,
    lz ac.2.2 fun e=>cX ⟨ac,Or.inr (Or.inr (Or.inr e))⟩⟩⟩
 let ld:ℂ→ℂ:=fun z=>d4 z/(wp z - c)
 have bq:f6 ld a b=0:=by
  have h1:∫ x in a..a+1,ld ((x:ℂ)+((b+1:ℝ):ℂ)*jA)=∫ x in a..a+1,ld ((x:ℂ)+(b:ℂ)*jA):=jJ fun x hx=>by
    rw[kF (by linarith)] at hx
    have l:=(i ((x:ℂ)+(b:ℂ)*jA)
     ⟨⟨by simpa using hx,by simp⟩,by simp⟩).1
    have he:((x:ℂ)+((b+1:ℝ):ℂ)*jA)=((x:ℂ)+(b:ℂ)*jA)+aj (0,1):=by
     simp[aj];ring
    rw[he];simp only[ld,aQ,a4 l]
  have h2:∫ y in b..b+1,ld (((a+1:ℝ):ℂ)+(y:ℂ)*jA)=∫ y in b..b+1,ld ((a:ℂ)+(y:ℂ)*jA):=jJ fun y hy=>by
    rw[kF (by linarith)] at hy
    have l:=(i ((a:ℂ)+(y:ℂ)*jA)
     ⟨⟨by simp,by simpa using hy⟩,by simp⟩).1
    have he:(((a+1:ℝ):ℂ)+(y:ℂ)*jA)=((a:ℂ)+(y:ℂ)*jA)+aj (1,0):=by
     simp[aj];ring
    rw[he];simp only[ld,aQ,a4 l]
  unfold f6;rw[h1,h2];ring
 have df:∀z∈eG a b,ld z=(-2:ℂ)*z⁻¹+(L.map (fun w=>(z - w)⁻¹)).sum+deriv g z/g z:=fun z j=>by
  obtain⟨l,c0,cM⟩:=i z j;have o:z≠0:=fun e=>l (e▸⟨0,bb⟩)
  have c2:∀w∈L,z≠w:=fun w hw e=>cM (e▸(bc w hw).2.1)
  have hl:(L.map (fun w=>z - w)).prod≠0:=List.prod_ne_zero fun h=>by
    obtain⟨w,hw,he⟩:=List.mem_map.mp h;exact c2 w hw (jY.mp he)
  have ef:g z≠0:=a1 z j.1
  have h5:jZ F (2*z*(wp z - c)+z^2*d4 z) z:=by
   exact (((qR 2 z).mul ((aN l).sub_const c)).congr_of_eventuallyEq
    (jU (k6.mem_nhds o) fun u (hu:u≠0)=>lF hu)).congr_deriv (by simp)
  have h4:jZ F
   ((L.map (fun w=>z - w)).prod*(L.map (fun w=>(z - w)⁻¹)).sum*g z+
    (L.map (fun w=>z - w)).prod*deriv g z) z:=
   ((e7 L c2).mul
    (b1.differentiableAt (ak.mem_nhds (d j.1))).hasDerivAt).congr_of_eventuallyEq
    (jU (ak.mem_nhds (d j.1)) ab)
  have he:=h5.unique h4
  have hA:z^2*(wp z - c)=(L.map (fun w=>z - w)).prod*g z:=by
   simpa[F,o] using ab z (d j.1)
  have eH:wp z - c≠0:=lo.mpr cM
  have h1:z^2*d4 z=(L.map (fun w=>z - w)).prod*g z*(L.map (fun w=>(z - w)⁻¹)).sum+
   (L.map (fun w=>z - w)).prod*deriv g z - 2*z*(wp z - c):=by linear_combination he
  dsimp only[ld];apply k1 (lg 2 o)
  rw[←mul_div_assoc,h1,sub_div,add_div,mul_div_cancel_right₀ _ eH,
   show wp z - c=(L.map (fun w=>z - w)).prod*g z/z^2 from (eq_div_iff (lg 2 o)).mpr (by
     linear_combination hA)]
  field_simp[o,hl,ef];ring
 have hh:f6 (fun z=>deriv g z/g z) a b=0:=by
  have hd:j7 (fun z=>deriv g z/g z) {z∈U | g z≠0}:=fun z ⟨hzU,ef⟩=>
   ((((b1.analyticOnNhd ak).deriv.differentiableOn.differentiableAt (ak.mem_nhds hzU)).div
    (b1.differentiableAt (ak.mem_nhds hzU)) ef)).differentiableWithinAt
  have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun z=>deriv g z/g z)
   ((a:ℂ)+(b:ℂ)*jA) (((a+1:ℝ):ℂ)+((b+1:ℝ):ℂ)*jA)
   (hd.mono fun z hz=>by
    have j:z∈jl a b:=⟨by simpa[Set.uIcc_of_le (by
     linarith:a≤a+1)] using hz.1,
     by simpa[Set.uIcc_of_le (by linarith:b≤b+1)] using hz.2⟩
    exact⟨d j,a1 z j⟩)
  simpa[f6] using h
 have hk:f6 (fun z=>(-2:ℂ)*z⁻¹) a b=(-2:ℂ)*(2*jO*jA):=by
  have:=gx (a:=a) (b:=b) (w:=0)
   ⟨by simpa using ct.2,by simp;linarith[ct.1]⟩ ⟨by simpa using cp.2,by simp;linarith[cp.1]⟩
  simp only[ov] at this;simp only[f6,oy] at this ⊢;rw[←this];ring
 have hj:∀M:List ℂ,(∀w∈M,w.re∈nL a (a+1)∧w.im∈nL b (b+1))→
  kd (fun z=>(M.map (fun w=>(z - w)⁻¹)).sum) (eG a b)∧
  f6 (fun z=>(M.map (fun w=>(z - w)⁻¹)).sum) a b=(M.length:ℂ)*(2*jO*jA):=by
  intro M;induction M with
  | nil=>exact fun _=>⟨by simpa using lq,by simp[f6]⟩
  | cons w M ih=>
    intro hM;obtain⟨eb,dP⟩:=hM w List.mem_cons_self
    obtain⟨fa,hv⟩:=ih fun u hu=>hM u (List.mem_cons_of_mem w hu)
    have eV:kd (fun z:ℂ=>(z - w)⁻¹) (eG a b):=(continuousOn_id.sub lq).inv₀ fun z ⟨_,hs⟩ h=>by
      have ez:z=w:=jY.mp h;rw[ez] at hs;rcases hs with e | e | e | e<;>linarith[eb.1,eb.2,dP.1,dP.2]
    refine⟨(eV.add fa).congr fun z _=>by simp, ?_⟩
    simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw[gX eV fa,gx eb dP,hv];ring
 obtain⟨fb,h3⟩:=hj L fun w hw=>(bc w hw).2.2
 have fr:kd (fun z:ℂ=>(-2:ℂ)*z⁻¹) (eG a b):=
  lq.mul (continuousOn_id.inv₀ fun z hz (e:z=0)=>(i z hz).1 (by rw[e];exact⟨0,bb⟩))
 have h6:kd (fun z=>deriv g z/g z) (eG a b):=
  (((b1.analyticOnNhd ak).deriv.differentiableOn.continuousOn.mono fun z hz=>d hz.1).div
   (b1.continuousOn.mono fun z hz=>d hz.1) fun z hz=>a1 z hz.1)
 have ds:f6 ld a b=((L.length:ℂ) - 2)*(2*jO*jA):=by
  rw[jo df,gX (f:=fun z=>(-2:ℂ)*z⁻¹+(L.map (fun w=>(z - w)⁻¹)).sum) (fr.add fb) h6,gX (f:=fun z=>(
    -2:ℂ)*z⁻¹) fr fb,hk,h3,hh];ring
 rw[bq] at ds
 have hn:(2:ℂ)*jO*jA≠0:=kE (kE mG (nq.mpr lj)) I_ne_zero
 have eM:L.length=2:=by
  have :(L.length:ℂ)=2:=jY.mp ((m6.mp ds.symm).resolve_right hn);exact_mod_cast this
 refine⟨a,b,L,ct,cp,fun s hs k=>⟨fun e=>ev (Or.inl (n2 hs ⟨k,e⟩)),fun e=>eu (Or.inl (n2 hs ⟨k,e⟩))⟩,
  fun w hw=>⟨(bc w hw).1,(bc w hw).2.1⟩,eM,fun z g2 hf l e1=> ?_⟩
 have j:z∈jl a b:=⟨qh g2,qh hf⟩;have o:z≠0:=fun e=>l (e▸⟨0,bb⟩);have h9:F z=0:=by simp[F,o,e1]
 have d1:z∈L:=by
  have:=ab z (d j);rw[h9] at this
  obtain⟨w,hw,he⟩:=List.mem_map.mp (List.prod_eq_zero_iff.mp
   ((m6.mp this.symm).resolve_right (a1 z j)))
  exact (jY.mp he).symm▸hw
 refine⟨d1,fun e2=> ?_⟩
 by_contra hlt;have h7:L.count z=1:=by have:=List.count_pos_iff.mpr d1;omega
 have ch:=List.perm_cons_erase d1
 have dv:z∉L.erase z:=fun hm=>by
  have ho:=ch.count_eq (a:=z);rw[List.count_cons_self,h7] at ho;have hp:=List.count_pos_iff.mpr hm;
    omega
 have eU:jZ F 0 z:=(((qR 2 z).mul ((aN l).sub_const c)).congr_of_eventuallyEq
   (jU (k6.mem_nhds o) fun u hu=>lF hu)).congr_deriv
   (by rw[e1,e2];simp)
 let M:=L.erase z
 have eR:∀u∈U,F u=(u - z)*((M.map (fun w=>u - w)).prod*g u):=fun u hu=>by
  rw[ab u hu,(ch.map (fun w=>u - w)).prod_eq];simp[M,mul_assoc]
 have eT:jZ F ((M.map (fun w=>z - w)).prod*g z) z:=by
  have hM:jV (fun u=>(M.map (fun w=>u - w)).prod*g u) z:=
   (e7 M fun w hw (e:z=w)=>dv (by subst e;exact hw)).differentiableAt.mul
    (b1.differentiableAt (ak.mem_nhds (d j)))
  have hq:jZ (fun u=>(u - z)*((M.map (fun w=>u - w)).prod*g u))
   ((M.map (fun w=>z - w)).prod*g z) z:=
   (((m8 z).sub_const z).mul hM.hasDerivAt).congr_deriv (by simp)
  exact hq.congr_of_eventuallyEq ((jU (ak.mem_nhds (d j)) eR))
 have ht:(M.map (fun w=>z - w)).prod≠0:=List.prod_ne_zero fun hm=>by
   obtain⟨w,hw,he⟩:=List.mem_map.mp hm;have ew:=(jY.mp he).symm;rw[ew] at hw;exact dv hw
 exact kE ht (a1 z j) (eU.unique eT).symm
private lemma g8 {d i:ℂ} (h1:¬av d) (h2:¬av i) (he:wp d=wp i):
 av (d - i)∨av (d+i):=by
 classical
 by_contra h;push Not at h;obtain⟨b1,ch⟩:=h;obtain⟨a,b,L,_,_,hS,_,dv,a1⟩:=fu (wp d) {d, -d,i}
 have sh:∀z∈({d, -d,i}:Finset ℂ),¬av z→wp z=wp d→
  ∃t:ℤ × ℤ,z+aj t∈L∧(d4 z=0→2≤ L.count (z+aj t)):=fun z ab bc bq=>by
  obtain⟨t,hγ⟩:=dz a b z;have ds:=(hS z ab t.1).1;have dr:=(hS z ab (t.1 - 1)).1
  have dj:=(hS z ab t.2).2;have df:=(hS z ab (t.2 - 1)).2
  have b2:(z+aj t).re∈nL a (a+1):=⟨lz hγ.1.1 fun e=>ds (by
    simp[aj] at e;linarith),
    lz hγ.1.2 fun e=>dr (by simp[aj] at e;push_cast;linarith)⟩
  have bZ:(z+aj t).im∈nL b (b+1):=⟨lz hγ.2.1 fun e=>dj (by
    simp[aj] at e;linarith),
    lz hγ.2.2 fun e=>df (by simp[aj] at e;push_cast;linarith)⟩
  have ak:=mt (aY z t).mp bc
  exact⟨t,(a1 _ b2 bZ ak ((a4 bc t).trans bq)).1,fun hy=>(a1 _ b2 bZ ak ((a4 bc t).trans bq)).2
    ((aQ z t).trans hy)⟩
 have c2:¬av (-d):=fun⟨om,hω⟩=>h1 ⟨-om,by rw[cS];linear_combination -hω⟩
 obtain⟨j,d2,cX⟩:=sh d (by simp) h1 rfl
 obtain⟨o,d1,_⟩:=sh (-d) (by simp) c2 (jn d)
 obtain⟨l,cM,_⟩:=sh i (by simp) h2 he.symm
 have ac:d+aj j≠i+aj l:=fun e=>b1 ⟨l - j,by simp[sub_eq_add_neg,cr,cS];linear_combination -e⟩
 have bp: -d+aj o≠i+aj l:=fun e=>ch ⟨o - l,by simp[sub_eq_add_neg,cr,cS];linear_combination e⟩
 by_cases cp:d+aj j= -d+aj o
 · have c1:d4 d=0:=by
    have :d4 (d+aj j)=d4 (-d+aj o):=jF d4 cp;rw[aQ,aQ,gT] at this
    exact k1 mG (by linear_combination this)
   have dP:=cX c1;have ea:=List.count_pos_iff.mpr cM
   have :L.count (d+aj j)+L.count (i+aj l)≤ L.length:=by
    have cT:∀M:List ℂ,M.count (d+aj j)+M.count (i+aj l)≤M.length:=fun M=>by
     induction M with
     | nil=>simp
     | cons u M ih=>
       simp only[List.count_cons,List.length_cons,beq_iff_eq]
       by_cases a2:u=d+aj j
       · rw[mC a2,lF (fun e=>ac (a2.symm.trans e))];omega
       · rw[lF a2];split_ifs<;>omega
    exact cT L
   omega
 · have :({d+aj j, -d+aj o,i+aj l}:Finset ℂ).card≤ L.toFinset.card:=
    rt fun u hu=>List.mem_toFinset.mpr (by
     simp only[pK,oV] at hu
     rcases hu with rfl | rfl | rfl<;>assumption)
   rw[Finset.card_insert_of_notMem (by
    simp[cp,ac]),
    Finset.card_insert_of_notMem (by simp[bp]),Finset.card_singleton] at this
   exact absurd (this.trans L.toFinset_card_le) (by omega)
private lemma cW:ad≠0:=by
 have h1:¬av (1/2:ℂ):=cF (by norm_num) (by norm_num)
 have h3:¬av ((1+jA)/2):=fun⟨om,hω⟩=>by
  have h0:=jF Complex.re hω;simp[aj,add_div] at h0;have :(2*om.1:ℝ)=1:=by linarith
  have :2*om.1=1:=by exact_mod_cast this
  omega
 have l:wp ((1+jA)/2)=0:=by
  have e:jA*((1+jA)/2)=(1+jA)/2+aj (-1,0):=by
   simp[aj];ring_nf;rw[I_sq];ring
  have:=jy ((1+jA)/2)
  rw[e,a4 h3] at this;exact k1 mG (by linear_combination this)
 have i:wp (1/2)≠0:=fun h0=>by
  rcases g8 h1 h3 (h0.trans l.symm) with ⟨om,hω⟩ | ⟨om,hω⟩
  · have :(2*om.2:ℝ)= -1:=by have:=jF Complex.im hω;simp[aj] at this;linarith
    have :2*om.2= -1:=by exact_mod_cast this
    omega
  · have :(2*om.2:ℝ)=1:=by have:=jF Complex.im hω;simp[aj] at this;linarith
    have :2*om.2=1:=by exact_mod_cast this
    omega
 have h:d4 (1/2)=0:=by
  have:=aQ (-1/2:ℂ) (1,0)
  rw[show (-1/2:ℂ)+aj (1,0)=1/2 by
   simp[aj];ring,
   show (-1/2:ℂ)= -(1/2:ℂ) by ring,gT] at this
  exact k1 mG (by linear_combination this)
 intro j;have d:=ft h1;rw[h,j] at d
 exact i (eq_zero_of_pow_eq_zero (n:=3) (k1 (by norm_num:(4:ℂ)≠0) (by linear_combination -d)))
private lemma em {z:ℂ} (e:¬av z) (h0:d4 z=0):
 deriv d4 z≠0:=by
 have a1:∀ᶠ w in 𝓝 z,2*d4 w*deriv d4 w=(12*wp w^2 - ad)*d4 w:=
  jU (bJ.isOpen_compl.mem_nhds e) fun w hw=>by
   have h1:jZ (fun u=>d4 u^2) (2*d4 w*deriv d4 w) w:=
    ((aT hw).hasDerivAt.pow 2).congr_deriv (by push_cast;ring)
   have h2:jZ (fun u=>4*wp u^3 - ad*wp u)
    ((12*wp w^2 - ad)*d4 w) w:=by
    have p:=(((aN hw).pow 3).const_mul 4).sub ((aN hw).const_mul ad)
    exact p.congr_deriv (by push_cast;ring)
   exact (h1.congr_of_eventuallyEq (jU
    (bJ.isOpen_compl.mem_nhds hw) fun u hu=>(ft hu).symm)).unique h2
 have i:lU d4 {w | ¬av w}:=
  DifferentiableOn.analyticOnNhd (fun w hw=>(aT hw).differentiableWithinAt) bJ.isOpen_compl
 have ak:=(i z e).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun ab=>by
  have hc:=i.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   (bj _ (ly _)) e ab
  have h4:¬av (1/4:ℂ):=cF (by norm_num) (by norm_num)
  have d:∀w,¬av w→wp w=wp (1/4):=fun w hw=>IsOpen.is_const_of_deriv_eq_zero bJ.isOpen_compl
    (bj _ (ly _))
    (fun u hu=>(aN hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>(aN hu).deriv.trans (hc hu)) hw h4
  have t:¬av (1/2:ℂ):=cF (by norm_num) (by norm_num)
  rcases g8 t h4 ((d _ t).trans (d _ h4).symm) with ⟨om,hω⟩ | ⟨om,hω⟩
  · have :(4*om.1:ℝ)=1:=by have:=jF Complex.re hω;simp[aj] at this;linarith
    have :4*om.1=1:=by exact_mod_cast this
    omega
  · have :(4*om.1:ℝ)=3:=by have:=jF Complex.re hω;simp[aj] at this;linarith
    have :4*om.1=3:=by exact_mod_cast this
    omega
 have o:∀ᶠ w in 𝓝[≠] z,2*deriv d4 w=12*wp w^2 - ad:=
  (ak.and (a1.filter_mono p4)).mono fun w ⟨hwn,he⟩=>k2 hwn (by linear_combination he)
 have bp:kp (fun w=>2*deriv d4 w) z:=k4.mul (i.deriv z e).continuousAt
 have bc:kp (fun w=>12*wp w^2 - ad) z:=(k4.mul ((aN e).continuousAt.pow 2)).sub k4
 have _ :(𝓝[≠] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by
  rw[closure_compl,interior_singleton,Set.compl_empty];trivial)
 have j:2*deriv d4 z=12*wp z^2 - ad:=rq (bp.tendsto.mono_left p4)
   ((bc.tendsto.mono_left p4).congr' (o.mono fun w (h:2*deriv d4 w=12*wp w^2 - ad)=>h.symm))
 have l:=ft e;rw[h0,zero_pow mG] at l;intro a2;rw[a2,lc] at j
 have :wp z*(2*ad)=0:=by
   have e1:4*wp z^3 - ad*wp z=0:=l.symm;have e2:12*wp z^2 - ad=0:=j.symm;linear_combination wp z*e2
    - 3*e1
 rcases m6.mp this with ac | hg
 · exact cW (by rw[ac] at j;exact neg_eq_zero.mp (by simpa using j.symm))
 · exact cW (k1 mG (by linear_combination hg))
private abbrev jp:Type:=Option {p:ℂ × ℂ//p.2^2=4*p.1^3 - ad*p.1}
private def aL (z:ℂ):jp:=
 open Classical in if h:av z then none else some ⟨(wp z,d4 z),ft h⟩
private lemma ff:kC aL:=fun j=>by
 cases j with
 | none=>exact⟨0,kf ⟨0,bb⟩⟩
 | some p=>
   obtain⟨_,_,L,_,_,_,hL,h,_⟩:=fu p.1.1 ∅
   obtain⟨z,i⟩:∃z,z∈L:=by cases L with | nil=>simp at h | cons z _=>exact⟨z,by simp⟩
   obtain⟨e,d⟩:=hL z i
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ft e).trans (d.symm▸p.2.symm)) with hy | hy
   · exact⟨z,by simp[aL,e,d,hy]⟩
   · have hn:¬av (-z):=fun⟨om,hω⟩=>e ⟨-om,by rw[cS];linear_combination -hω⟩
     exact⟨-z,by simp[aL,hn,jn,d,gT,hy]⟩
private lemma ei (d i:ℂ):aL d=aL i↔av (d - i):=by
 refine⟨fun h=> ?_,fun⟨om,hω⟩=> ?_⟩
 · by_cases h1:av d<;>by_cases h2:av i
   · obtain⟨ac,rfl⟩:=h1;obtain⟨ab,rfl⟩:=h2
     exact⟨ac - ab,by simp[sub_eq_add_neg,cr,cS]⟩
   · simp[aL,h1,h2] at h
   · simp[aL,h1,h2] at h
   · simp only[aL,pP h1,pP h2,Option.some.injEq,Subtype.ext_iff,
      Prod.ext_iff] at h
     by_contra hsub;have bc:=(g8 h1 h2 h.1).resolve_left hsub;obtain⟨om,hω⟩:=bc
     have bq:d4 d=0:=by
      have e:=aQ (-d) om;rw[show -d+aj om=i by linear_combination hω,gT,←h.2] at e
      exact k1 mG (by linear_combination e)
     obtain⟨a,b,L,_,_,hS,_,ct,t⟩:=fu (wp d) {d,i}
     have sh:∀z∈({d,i}:Finset ℂ),¬av z→wp z=wp d→
      ∃o:ℤ × ℤ,z+aj o∈L∧(d4 z=0→2≤ L.count (z+aj o)):=fun z hs hn hc=>by
      obtain⟨o,hγ⟩:=dz a b z
      have ak:(z+aj o).re∈nL a (a+1):=⟨lz hγ.1.1 fun e=>(hS z hs o.1).1 (by
        simp[aj] at e;linarith),
        lz hγ.1.2 fun e=>(hS z hs (o.1 - 1)).1 (by simp[aj] at e;push_cast;linarith)⟩
      have a2:(z+aj o).im∈nL b (b+1):=⟨lz hγ.2.1 fun e=>(hS z hs o.2).2 (by
        simp[aj] at e;linarith),
        lz hγ.2.2 fun e=>(hS z hs (o.2 - 1)).2 (by simp[aj] at e;push_cast;linarith)⟩
      have a1:=mt (aY z o).mp hn
      exact⟨o,(t _ ak a2 a1 ((a4 hn o).trans hc)).1,
       fun hy=>(t _ ak a2 a1 ((a4 hn o).trans hc)).2 ((aQ z o).trans hy)⟩
     obtain⟨j,_,ch⟩:=sh d (by simp) h1 rfl
     obtain⟨l,b2,_⟩:=sh i (by simp) h2 h.1.symm
     have b1:d+aj j≠i+aj l:=fun e=>hsub ⟨l - j,by simp[sub_eq_add_neg,cr,cS];linear_combination -e⟩
     have bZ:∀M:List ℂ,M.count (d+aj j)+M.count (i+aj l)≤M.length:=fun M=>by
      induction M with
      | nil=>simp
      | cons u M ih=>
        simp only[List.count_cons,List.length_cons,beq_iff_eq]
        by_cases hu:u=d+aj j
        · rw[mC hu,lF (fun e=>b1 (hu.symm.trans e))];omega
        · rw[lF hu];split_ifs<;>omega
     have:=ch bq;have:=List.count_pos_iff.mpr b2;have:=bZ L;omega
 · rw[show d=i+aj om by linear_combination -hω]
   by_cases h2:av i
   · simp[aL,h2,(aY i om).mpr h2]
   · simp[aL,h2,mt (aY i om).mp h2,a4 h2,aQ]
private def aP (z:ℂ):ℂ:=open Classical in if av z then 0 else wp z/d4 z
private def b4 (z:ℂ):ℂ:=open Classical in if av z then 0 else (d4 z)⁻¹
private lemma cU:
 (∃ δ>(0:ℝ),j7 aP (jE 0 δ)∧j7 b4 (jE 0 δ)∧deriv aP 0= -1/2∧(∀z∈jE (0:ℂ) δ,z≠0→¬av z∧d4 z≠0)∧
  (∀z∈jE (0:ℂ) δ,b4 z=4*aP z^3 - ad*aP z*b4 z^2))∧
 (∀z:ℂ,¬av z→d4 z=0→deriv d4 z≠0):=by
 refine⟨?_,fun z a2 h0=>em a2 h0⟩
 obtain⟨h,k,c1,c0,bZ,ac⟩:=fZ;let i:ℂ→ℂ:=fun z=>1+(ad/20)*z^4+z^8*h z
 let e:ℂ→ℂ:=fun z=> -2+(ad/10)*z^4+z^8*k z
 have a1:j7 i (jE 0 (1/2)):=fun z hz=>(((kV _).add ((jX.pow 4).const_mul _)).add
   ((jX.pow 8).mul
    (c1.differentiableAt (se hz)))).differentiableWithinAt
 have o:j7 e (jE 0 (1/2)):=fun z hz=>(((kV _).add ((jX.pow 4).const_mul _)).add
   ((jX.pow 8).mul
    (c0.differentiableAt (se hz)))).differentiableWithinAt
 have bc:e 0= -2:=by simp[e]
 have df:kp e 0:=(o.differentiableAt (se (jB (by norm_num)))).continuousAt
 obtain⟨b2,bq,ab⟩:=jM.mp
  (df.preimage_mem_nhds (k6.mem_nhds (show e 0≠0 by simp[bc])))
 let δ:ℝ:=min b2 (1/2);have hδ:0<δ:=ot bq (by norm_num)
 have t:∀z∈jE (0:ℂ) δ,e z≠0:=fun z hz=>ab (jG (kb _ _) hz)
 have d:∀z∈jE (0:ℂ) δ,z∈jE (0:ℂ) (1/2):=jG (ke _ _)
 have l:∀z∈jE (0:ℂ) δ,z≠0→¬av z∧d4 z≠0:=fun z hz j=>by
  have a2:¬av z:=fun⟨om,hω⟩=>by
   have cX:om≠0:=fun h0=>j (by rw[←hω,h0,bb])
   have h1:=cj ⟨om,cX⟩;rw[hω] at h1;linarith[jN.mp (d z hz)]
  refine⟨a2, ?_⟩
  rw[show d4 z=(z^3)⁻¹*e z by
   rw[d4,ac z (d z hz)];dsimp only[e];field_simp[j];ring]
  exact kE (pJ (lg 3 j)) (t z hz)
 have bp:∀z∈jE (0:ℂ) δ,aP z=z*i z*(e z)⁻¹:=fun z hz=>by
  by_cases j:z=0
  · subst j;simp[aP,show av 0 from⟨0,bb⟩]
  · simp only[aP,lF (l z hz j).1,wp,d4,bZ z (d z hz),
     ac z (d z hz),i,e]
    have ch:=t z hz;field_simp[j,ch];ring
 have cp:∀z∈jE (0:ℂ) δ,b4 z=z^3*(e z)⁻¹:=fun z hz=>by
  by_cases j:z=0
  · subst j;simp[b4,show av 0 from⟨0,bb⟩]
  · simp only[b4,lF (l z hz j).1,d4,ac z (d z hz),e]
    have ch:=t z hz;field_simp[j,ch];ring
 have cM:j7 aP (jE 0 δ):=DifferentiableOn.congr (fun z hz=>((jX.mul
   (a1.differentiableAt (se (d z hz)))).mul
   ((o.differentiableAt (se (d z hz))).inv
    (t z hz))).differentiableWithinAt) bp
 have c2:j7 b4 (jE 0 δ):=DifferentiableOn.congr (fun z hz=>((jX.pow 3).mul
   ((o.differentiableAt (se (d z hz))).inv
    (t z hz))).differentiableWithinAt) cp
 have b1:deriv aP 0= -1/2:=by
  have hf:jV (fun z=>i z*(e z)⁻¹) 0:=(a1.differentiableAt (se (jB (by norm_num)))).mul
    ((o.differentiableAt (se (jB (by
     norm_num)))).inv
     (t 0 (jB hδ)))
  have hd:jZ (fun z=>z*(i z*(e z)⁻¹))
   ((1:ℂ)*(i 0*(e 0)⁻¹)+(0:ℂ)*deriv (fun z=>i z*(e z)⁻¹) 0) 0:=
   (m8 (0:ℂ)).mul hf.hasDerivAt
  rw[(hd.congr_of_eventuallyEq (jU (se (jB hδ))
   fun z hz=>by rw[bp z hz,kU])).deriv,
   show i 0=1 by simp[i],bc]
  norm_num
 refine⟨δ,hδ,cM,c2,b1,l,fun z hz=> ?_⟩
 by_cases j:z=0
 · subst j;simp[aP,b4,show av 0 from⟨0,bb⟩]
 · obtain⟨a2,cT⟩:=l z hz j
   simp only[aP,b4,lF a2];have ct:=ft a2;field_simp[cT];linear_combination ct
end P4A
end OP
section P4B
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped Manifold ContDiff TensorProduct
private lemma e8 {α:Type*} (a b c:α):(![a,b,c]:Fin 3→α) 2=c:=rfl
private def fg {A:Type u} (Q:Type u) [CommRing A] [CommRing Q] (p:A)
 (T:Type u) [CommRing T] [Algebra A T] [IsLocalization.Away p T]
 (g:A→+*Q) (hg:IsUnit (g p)):T→+*Q:=
 IsLocalization.Away.lift (S:=T) (g:=g) p hg
private lemma fL {A Q:Type u} [CommRing A] [CommRing Q] (p:A)
 (T:Type u) [CommRing T] [Algebra A T] [IsLocalization.Away p T]
 (g:A→+*Q) (hg:IsUnit (g p)) (a:A):
 fg Q p T g hg (k5 A T a)=g a:=
 IsLocalization.Away.lift_eq (S:=T) (g:=g) p hg a
private lemma gD {A Q:Type u} [CommRing A] [CommRing Q] (p:A)
 (g:A→+*Q) (hg:IsUnit (g p)) (a:A) (s:kY p) (v:Q)
 (hv:g s.1*v=g a):
 fg Q p (Localization.Away p) g hg (Localization.mk a s)=v:=by
 let L:=fg Q p (Localization.Away p) g hg
 have d:(Localization.mk s.1 1*Localization.mk a s:Localization.Away p)=Localization.mk a 1:=by
  rw[Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp[mul_comm]))
 have hL:=jF L d;rw[kk] at hL
 change L (k5 A (Localization.Away p) s.1)*L (Localization.mk a s)=
  L (k5 A (Localization.Away p) a) at hL
 rw[fL,fL,←hv] at hL;obtain⟨k,hk⟩:=s.2;have e:IsUnit (g s.1):=by rw[←hk,lf];exact hg.pow k
 exact e.mul_left_cancel hL
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
open OMA.S_mo_386664 MvPolynomial
private lemma ji {c:jC ℂ} (d:c.down≠0):IsUnit c:=⟨⟨c,⟨c.down⁻¹⟩,l4 _ _ (mB d),l4 _ _ (kG d)⟩,rfl⟩
private lemma gR {A:Type u} [CommRing A] {S:Submonoid A}
 (x y:A) (s:S):
 (Localization.mk x s+Localization.mk y s:Localization S)=Localization.mk (x+y) s:=
 Localization.add_mk_self x s y
private lemma dI {d:Type u} [CommRing d]
 (f:jS (Fin 2) d) (i:Fin 2) (T:Type u) [CommRing T] [Algebra d T]
 [Algebra (jS (Fin 2) d⧸lC ({f}:Set _)) T]
 [IsScalarTower d (jS (Fin 2) d⧸lC ({f}:Set _)) T]
 [IsLocalization.Away (li (lC ({f}:Set _)) (pderiv i f)) T]:
 Algebra.IsStandardSmooth d T:=by
 let A:=jS (Fin 2) d⧸lC ({f}:Set _);let p:A:=li (lC ({f}:Set _)) (pderiv i f)
 let z:jS (Fin 2) d →ₐ[d] A:=Ideal.Quotient.mkₐ d (lC {f})
 let l:A →ₐ[d] T:=IsScalarTower.toAlgHom d A T;let f3:jS (Fin 3) d:=rename Fin.castSucc f
 let p3:jS (Fin 3) d:=rename Fin.castSucc (pderiv i f)
 let val:Fin 3→T:= ![l (z (X 0)),l (z (X 1)),IsLocalization.Away.invSelf (S:=T) p]
 have e:∀q:jS (Fin 2) d,aeval val (rename Fin.castSucc q)=l (z q):=fun q=>by
  rw[aeval_rename]
  have he:aeval (val∘Fin.castSucc)=l.comp z:=algHom_ext fun j=>by
   fin_cases j<;>simp[val,l,z]
  exact kS he q
 have b2:kC (aeval (R:=d) val):=fun t=>by
  obtain⟨⟨a,⟨_,k,rfl⟩⟩,ht⟩:=IsLocalization.surj (M:=kY p) t;obtain⟨q,rfl⟩:=mZ a
  refine⟨rename Fin.castSucc q*X 2^k, ?_⟩
  rw[kk,lf,e,aeval_X]
  have dr:l p*IsLocalization.Away.invSelf (S:=T) p=1:=oF p
  have cM:IsLocalization.Away.invSelf (S:=T) p^k*l (p^k)=1:=by
   rw[lf,←rJ,lw,dr,ri]
  have df:t*l (p^k)=l (z q):=ht
  calc l (z q)*val 2^k=(t*l (p^k))*IsLocalization.Away.invSelf (S:=T) p^k:=by rw[df];rfl
       _ =t*(IsLocalization.Away.invSelf (S:=T) p^k*l (p^k)):=by ring
       _ =t:=by rw[cM,lY]
 let bq:Fin 2→jS (Fin 3) d:= ![f3,p3*X 2 - 1]
 have c1:lC (m0 bq)=RingHom.ker (aeval val).toRingHom:=by
  refine le_antisymm ?_ ?_
  · rw[Ideal.span_le]
    rintro _ ⟨j,rfl⟩;change aeval val (bq j)=0;fin_cases j
    · show aeval val f3=0
      rw[e];have h0:z f=0:=k8.mpr (mr rfl);rw[h0,nK]
    · show aeval val (p3*X 2 - 1)=0
      rw[ml,kk,mL,e,aeval_X];change k5 A T p*IsLocalization.Away.invSelf (S:=T) p - 1=0;rw[oF,o9]
  · intro g hg
    let J:Ideal (jS (Fin 3) d):=lC (m0 bq);let Q:=jS (Fin 3) d⧸J
    let o:jS (Fin 3) d →ₐ[d] Q:=Ideal.Quotient.mkₐ d J
    have ds:o f3=0:=k8.mpr (mr ⟨0,rfl⟩)
    have bZ:o p3*o (X 2)=1:=jY.mp
     (show o (p3*X 2 - 1)=0 from
      k8.mpr (mr ⟨1,rfl⟩))
    let bc:jS (Fin 2) d →ₐ[d] Q:=aeval fun j=>o (X j.castSucc)
    have hφ2_eq:∀q,bc q=o (rename Fin.castSucc q):=fun q=>by
     have he:bc=o.comp (rename Fin.castSucc):=algHom_ext fun j=>by
      simp only[bc,aeval_X,AlgHom.comp_apply,rename_X]
     exact kS he q
    let a1:A →ₐ[d] Q:=Ideal.Quotient.liftₐ (lC {f}) bc fun q hq=>by
     rw[lI] at hq;obtain⟨c,rfl⟩:=hq;rw[kk,hφ2_eq f,ds,nG]
    have c0:IsUnit (a1 p):=by
     have he:a1 p=o p3:=hφ2_eq (pderiv i f)
     exact⟨⟨a1 p,o (X 2),he▸bZ,lw (o (X 2)) (a1 p)▸he▸bZ⟩,rfl⟩
    have ch:∀(B:Type u) [CommRing B] (φ:A→+*B),IsUnit (φ p)→∃ ψ:T→+*B,∀a,ψ (l a)=φ a:=
     fun B _ φ hφ=>⟨fg B p T φ hφ,fL (Q:=B) p T φ hφ⟩
    obtain⟨ψ,ab⟩:=ch Q a1.toRingHom c0
    have hψ_inv:ψ (IsLocalization.Away.invSelf (S:=T) p)=o (X 2):=c0.mul_left_cancel (by
      have hm:a1 p*ψ (IsLocalization.Away.invSelf (S:=T) p)=1:=by
       change a1.toRingHom p*_ =1;rw[←ab p,←kk,show l p*IsLocalization.Away.invSelf (S:=T) p=1 from
         oF p,mL]
      rw[hm];change 1=bc (pderiv i f)*o (X 2);rw[hφ2_eq];exact bZ.symm)
    have d1:∀h:jS (Fin 3) d,ψ (aeval val h)=o h:=fun h=>by
     induction h using MvPolynomial.induction_on with
     | C c=>rw[aeval_C,IsScalarTower.algebraMap_apply d A T c];exact (ab _).trans (a1.commutes c)
     | add h₁ h₂ i₁ i₂=>rw[kN,kN,i₁,i₂,kN]
     | mul_X h j ih=>
       rw[kk,kk,ih,kk,aeval_X];congr 1;fin_cases j
       · change ψ (l (z (X 0)))=o (X 0);exact (ab (z (X 0))).trans ((hφ2_eq (X 0)).trans (by
           simp[rename_X]))
       · change ψ (l (z (X 1)))=o (X 1);exact (ab (z (X 1))).trans ((hφ2_eq (X 1)).trans (by
           simp[rename_X]))
       · exact hψ_inv
    have h0:o g=0:=by rw[←d1 g,show aeval val g=0 from hg,nK]
    exact k8.mp h0
 let cX:Algebra.Generators d T (Fin 3):=Algebra.Generators.ofSurjective val b2
 let ct:Algebra.Presentation d T (Fin 3) (Fin 2):=
  {
   toGenerators:=cX
   relation:=bq
   span_range_relation_eq_ker:=by rw[cX.ker_eq_ker_aeval_val];exact c1}
 let a2:Algebra.PreSubmersivePresentation d T (Fin 3) (Fin 2):=
  {
   toPresentation:=ct
   map:= ![i.castSucc,2]
   map_inj:=fun a b cT=>by
    fin_cases a<;>fin_cases b
    · rfl
    · exfalso;have:=jF Fin.val cT;simp at this;omega
    · exfalso;have:=jF Fin.val cT;simp at this;omega
    · rfl}
 have ak:∀q:jS (Fin 2) d,
  pderiv i.castSucc (rename Fin.castSucc q)=rename Fin.castSucc (pderiv i q):=
  MvPolynomial.pderiv_rename (Fin.castSucc_injective 2) i
 have ac:∀q:jS (Fin 2) d,pderiv (2:Fin 3) (rename Fin.castSucc q)=0:=fun q=>by
  induction q using MvPolynomial.induction_on with
  | C c=>simp
  | add q₁ q₂ h₁ h₂=>simp[map_add,h₁,h₂]
  | mul_X q j hq=>
    simp only[kk,rename_X,Derivation.leibniz,hq,smul_zero]
    have dj:j.castSucc≠(2:Fin 3):=fun h=>by
     have:=jF Fin.val h;simp at this;omega
    simp[dj]
 have c2:IsUnit a2.jacobian:=by
  rw[Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,Matrix.det_fin_two]
  have ea:a2.jacobiMatrix 0 0=p3:=by
   rw[Algebra.PreSubmersivePresentation.jacobiMatrix_apply];exact ak f
  have dP:a2.jacobiMatrix 1 0=0:=by
   rw[Algebra.PreSubmersivePresentation.jacobiMatrix_apply];exact ac f
  have d2:a2.jacobiMatrix 1 1=p3:=by
   rw[Algebra.PreSubmersivePresentation.jacobiMatrix_apply];change pderiv (2:Fin 3) (p3*X 2 - 1)=p3
   simp[p3,ac (pderiv i f)]
  rw[ea,dP,d2,lc,ov,kk];have dv:k5 a2.Ring T p3=k5 A T p:=e (pderiv i f);rw[dv]
  exact (rj (S:=T) p).mul
   (rj (S:=T) p)
 let cp:Algebra.SubmersivePresentation d T (Fin 3) (Fin 2):=
  {toPreSubmersivePresentation:=a2,jacobian_isUnit:=c2}
 exact cp.isStandardSmooth
private lemma c7 (f:jS (Fin 2) (jC ℂ)) (i:Fin 2):
 Algebra.IsStandardSmooth (jC ℂ)
  (Localization.Away (li (lC ({f}:Set _)) (pderiv i f))):=
 dI f i _
private lemma j4 {R:Type u} [CommRing R]:
 pderiv (0:Fin 2) (X 0:jS (Fin 2) R)=1:=by simp[pderiv_X]
private lemma j5 {R:Type u} [CommRing R]:
 pderiv (1:Fin 2) (X 1:jS (Fin 2) R)=1:=by simp[pderiv_X]
private lemma jz {R:Type u} [CommRing R]:
 pderiv (0:Fin 2) (X 1:jS (Fin 2) R)=0:=by simp[pderiv_X]
private lemma j0 {R:Type u} [CommRing R]:
 pderiv (1:Fin 2) (X 0:jS (Fin 2) R)=0:=by simp[pderiv_X]
private lemma fM (g:jC ℂ) (hg:g.down≠0) (b:Bool):
 RingHom.Smooth (k5 (jC ℂ)
  (jS (Fin 2) (jC ℂ)⧸lC
   ({if b then (X 1:jS (Fin 2) (jC ℂ)) - 4*X 0^3+C g*X 0*X 1^2
    else X 1^2 - 4*X 0^3+C g*X 0}:Set _))):=by
 classical
 set f:jS (Fin 2) (jC ℂ):=if b then X 1 - 4*X 0^3+C g*X 0*X 1^2
  else X 1^2 - 4*X 0^3+C g*X 0
 let d:=jC ℂ;let A:=jS (Fin 2) d⧸lC ({f}:Set _);let mk:jS (Fin 2) d→+*A:=li (lC ({f}:Set _))
 rw[RingHom.smooth_iff_locally_isStandardSmooth];refine⟨{mk (pderiv 0 f),mk (pderiv 1 f)}, ?_, ?_⟩
 · have h:(4:jS (Fin 2) d)=C ⟨4⟩:=by rw[←lK C 4];rfl
   rw[Ideal.eq_top_iff_one];have ac:mk f=0:=k8.mpr (mr rfl)
   have o:mk (pderiv 0 f)∈lC (↑({mk (pderiv 0 f),mk (pderiv 1 f)}:Finset A)):=mr (by simp)
   have z:mk (pderiv 1 f)∈lC (↑({mk (pderiv 0 f),mk (pderiv 1 f)}:Finset A)):=mr (by simp)
   cases b
   · have e:f=X 1^2 - C (⟨4⟩:d)*X 0^3+C g*X 0:=by
      simp only[f,kl,↓reduceIte,h]
     have l:pderiv 0 f= -12*X 0^2+C g:=by
      rw[e];simp only[pow_two,pow_three,kN,ml,Derivation.leibniz,pderiv_C,j4,jz,kh];simp only[←h];
        ring
     have j:pderiv 1 f=2*X 1:=by
      rw[e];simp only[pow_two,pow_three,kN,ml,Derivation.leibniz,pderiv_C,j5,j0,kh];simp only[←h];
        ring
     have t:(C (g^3):jS (Fin 2) d)=C (g^2)*pderiv 0 f+
      C (⟨3⟩:d)*(3*f - X 0*pderiv 0 f - C (⟨3/4⟩:d)*pderiv 1 f^2)^2:=by
      rw[l,j];simp only[f,kl,↓reduceIte]
      have a1:(C (⟨3/4⟩:d):jS (Fin 2) d)*4=3:=by
       rw[h,←kk,show (⟨3/4⟩:d)*⟨4⟩=3 from l4 _ _ (by norm_num),lK]
      have h3:(C (⟨3⟩:d):jS (Fin 2) d)=3:=by
       rw[show (⟨3⟩:d)=3 from l4 _ _ (by norm_num),lK]
      calc (C (g^3):jS (Fin 2) d)
            =C (g^2)*(-12*X 0^2+C g)+3*(2*C g*X 0)^2:=by
             simp only[lf];ring
           _ =C (g^2)*(-12*X 0^2+C g)+C (⟨3⟩:d)*(3*(X 1^2 - 4*X 0^3+C g*X 0) - X 0*(-12*X 0^2+C g) -
             (C (⟨3/4⟩:d)*4)*X 1^2)^2:=by rw[a1,h3];ring
           _ =_:=by ring
     have i:mk (C (g^3))∈lC (↑({mk (pderiv 0 f),mk (pderiv 1 f)}:Finset A)):=by
      have he:=jF mk t;rw[he];simp only[kN,kk,ml,lf,lK,ac,lc,zero_sub]
      refine Ideal.add_mem _ (lZ _ _ o) (lZ _ _ ?_)
      rw[sq]
      refine lZ _ _ (Ideal.sub_mem _ (Submodule.neg_mem _ (lZ _ _ o))
       (lZ _ _ ?_))
      rw[sq];exact lZ _ _ z
     have ab:mk (C (⟨(g.down^3)⁻¹⟩:d))*mk (C (g^3))=1:=by
      rw[←kk,←kk,show (⟨(g.down^3)⁻¹⟩:d)*g^3=1 from
       l4 _ _ (kG (lg 3 hg)),mL,mL]
     rw[←ab];exact lZ _ _ (by simpa only[rM,qS] using i)
   · have e:f=X 1 - C (⟨4⟩:d)*X 0^3+C g*X 0*X 1^2:=by
      simp only[f,↓reduceIte,h]
     have l:pderiv 0 f= -12*X 0^2+C g*X 1^2:=by
      rw[e];simp only[pow_two,pow_three,kN,ml,Derivation.leibniz,pderiv_C,j4,jz,kh];simp only[←h];
        ring
     have j:pderiv 1 f=1+2*C g*X 0*X 1:=by
      rw[e];simp only[pow_two,pow_three,kN,ml,Derivation.leibniz,pderiv_C,j5,j0,kh];simp only[←h];
        ring
     have t:(1:jS (Fin 2) d)=(1+C g*X 0*X 1)*pderiv 1 f+(C g*X 0^2)*pderiv 0 f -
       (3*C g*X 0)*f:=by
      rw[l,j];simp only[f,↓reduceIte];ring
     have he:=jF mk t;simp only[ml,kN,kk,ac,lc,ov,mL] at he;rw[he]
     exact Submodule.add_mem _
      (lZ _ _ (by simpa only[rM,qS] using z))
      (lZ _ _ (by simpa only[rM,qS] using o))
 · intro r hr
   have ak:r=mk (pderiv 0 f)∨r=mk (pderiv 1 f):=by simpa using hr
   rcases ak with rfl | rfl
   · have _:=c7 f 0
     exact RingHom.isStandardSmooth_algebraMap.mpr inferInstance
   · have _:=c7 f 1
     exact RingHom.isStandardSmooth_algebraMap.mpr inferInstance
section EllipticScheme
variable (g0:ℂ)
private def bs:jS (Fin 3) (jC ℂ):=X 1^2*X 2 - 4*X 0^3+C (⟨g0⟩:jC ℂ)*X 0*X 2^2
private lemma ga:(bs.{u} g0).IsHomogeneous 3:=by
 have h1:((X 1:jS (Fin 3) (jC ℂ))^2*X 2).IsHomogeneous 3:=((nT _ (1:Fin 3)).pow 2).mul (nT _ 2)
 have h2:((4:jS (Fin 3) (jC ℂ))*X 0^3).IsHomogeneous 3:=by
  rw[←lK C 4];exact (pf (Fin 3) (4:jC ℂ)).mul ((nT _ (0:Fin 3)).pow 3)
 have h3:((C (⟨g0⟩:jC ℂ):jS (Fin 3) (jC ℂ))*X 0*X 2^2).IsHomogeneous 3:=
  ((pf (Fin 3) (⟨g0⟩:jC ℂ)).mul (nT _ (0:Fin 3))).mul
   ((nT _ (2:Fin 3)).pow 2)
 exact (h1.sub h2).add h3
private abbrev dJ:Ideal (jS (Fin 3) (jC ℂ)):=
 lC {bs.{u} g0}
private instance mvGraded:
 GradedAlgebra (homogeneousSubmodule (Fin 3) (jC ℂ)):=
 MvPolynomial.gradedAlgebra
private lemma gY:
 (dJ.{u} g0).IsHomogeneous (homogeneousSubmodule (Fin 3) (jC ℂ)):=
 Ideal.homogeneous_span (homogeneousSubmodule (Fin 3) (jC ℂ)) {bs.{u} g0}
  fun x hx=>by rw[mem_singleton_iff.mp hx];exact⟨3,ga g0⟩
private abbrev aZ:Type u:=
 jS (Fin 3) (jC ℂ)⧸dJ.{u} g0
private def aw:jS (Fin 3) (jC ℂ) →ₐ[jC ℂ] aZ.{u} g0:=Ideal.Quotient.mkₐ (jC ℂ) (dJ.{u} g0)
private def a5 (n:ℕ):Submodule (jC ℂ) (aZ.{u} g0):=
 (homogeneousSubmodule (Fin 3) (jC ℂ) n).map (aw.{u} g0).toLinearMap
private def fP:aZ.{u} g0→+DirectSum ℕ fun n=>a5.{u} g0 n:=
 QuotientAddGroup.lift (dJ.{u} g0).toAddSubgroup
  ((DirectSum.map fun n=>((aw.{u} g0).toLinearMap.restrict
    (p:=homogeneousSubmodule (Fin 3) (jC ℂ) n)
    (q:=a5.{u} g0 n) fun _ hx=>⟨_,hx,rfl⟩).toAddMonoidHom).comp
   (DirectSum.decomposeAddEquiv (homogeneousSubmodule (Fin 3) (jC ℂ))).toAddMonoidHom)
  fun r hr=>DirectSum.ext fun n=>jP (by
   simp only[AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,DirectSum.map_apply,
    DirectSum.zero_apply]
   exact k8.mpr (gY g0 n hr))
private instance ellGradedRing:GradedRing (a5.{u} g0) where
 one_mem:=⟨1,isHomogeneous_one _ _,mL (aw.{u} g0)⟩
 mul_mem:=fun{_ _ _ _} ⟨a,ha,e1⟩ ⟨b,hb,e2⟩=>⟨a*b,MvPolynomial.IsHomogeneous.mul ha hb,
   by change aw.{u} g0 (a*b)=_;rw[kk];exact congrArg₂ (· * ·) e1 e2⟩
 decompose':=fP.{u} g0
 left_inv s:=by
  obtain⟨r,rfl⟩:=mZ s
  change DirectSum.coeAddMonoidHom (a5.{u} g0) (fP.{u} g0 (aw.{u} g0 r))=aw.{u} g0 r
  have h:=(DirectSum.decompose (homogeneousSubmodule (Fin 3) (jC ℂ))).left_inv r
  conv_rhs=>rw[←h]
  change DirectSum.coeAddMonoidHom (a5.{u} g0)
   (DirectSum.map _ (DirectSum.decompose (homogeneousSubmodule (Fin 3) (jC ℂ)) r))=
   (aw.{u} g0).toAddMonoidHom
    (DirectSum.coeAddMonoidHom _ (DirectSum.decompose _ r))
  generalize DirectSum.decompose (homogeneousSubmodule (Fin 3) (jC ℂ)) r=d
  induction d using DirectSum.induction_on with
  | zero=>simp
  | of i x=>simp only[DirectSum.map_of,DirectSum.coeAddMonoidHom_of];rfl
  | add x y hx hy=>simp[map_add,hx,hy]
 right_inv d:=by
  induction d using DirectSum.induction_on with
  | zero=>exact nK (fP.{u} g0)
  | of i x=>
    obtain⟨r,hr,e⟩:=x.2;have hx:x=⟨aw.{u} g0 r,⟨r,hr,rfl⟩⟩:=jP e.symm
    rw[hx,DirectSum.coeAddMonoidHom_of]
    change DirectSum.map _ (DirectSum.decompose (homogeneousSubmodule (Fin 3) (jC ℂ)) r)=_
    rw[DirectSum.decompose_of_mem _ hr,DirectSum.map_of];rfl
  | add x y hx hy=>
    change fP.{u} g0 _ =_;rw[kN,kN,hx,hy]
private def aK:jC ℂ≃+*a5.{u} g0 0 where
 toFun c:=⟨aw.{u} g0 (C c),⟨C c,pf _ c,rfl⟩⟩
 invFun x:=coeff 0 (Classical.choose x.2)
 left_inv c:=by
  let r:=Classical.choose (⟨C c,pf _ c,rfl⟩:
   aw.{u} g0 (C c)∈a5.{u} g0 0)
  have e:=Classical.choose_spec (⟨C c,pf _ c,rfl⟩:
   aw.{u} g0 (C c)∈a5.{u} g0 0)
  have j:r - C c∈dJ.{u} g0:=k8.mp (by change aw.{u} g0 (r - C c)=0;rw[ml,jY];exact e.2)
  obtain⟨q,hq⟩:=Ideal.mem_span_singleton'.mp j
  have o:coeff 0 (q*bs.{u} g0)=0:=by
   have h0:coeff 0 (bs.{u} g0)=0:=by
    exact kr fun i=>by have hd:=ga g0 i;simp at hd
   simp[coeff_mul,h0]
  have l:coeff 0 r - c=0:=by
   simpa[coeff_C] using (jF (coeff 0) hq).symm.trans o
  exact jY.mp l
 right_inv x:=by
  have e:=Classical.choose_spec x.2;let r:=Classical.choose x.2
  have h:r=C (coeff 0 r):=by
   rw[←homogeneousComponent_zero,(show homogeneousComponent 0 r=r from by
     ext d;rw[coeff_homogeneousComponent];split_ifs with hd
     · rfl
     · symm;refine kr fun i=>hd ?_
       have hw:=e.1 (fun h0=>i (jF ULift.down h0));rw[qT,Finsupp.sum] at hw
       simp only[Pi.one_apply,kh,lY] at hw;exact hw)]
  exact jP (by change aw.{u} g0 (C (coeff 0 r))=x.1;rw[←h];exact e.2)
 map_mul' a b:=jP (by change aw.{u} g0 (C (a*b))=aw.{u} g0 (C a)*aw.{u} g0 (C b);rw[kk,kk])
 map_add' a b:=jP (by change aw.{u} g0 (C (a+b))=aw.{u} g0 (C a)+aw.{u} g0 (C b);rw[kN,kN])
private instance ellFiniteType:Algebra.FiniteType (a5.{u} g0 0) (aZ.{u} g0):=by
 classical
 refine⟨⟨Finset.univ.image (fun i:Fin 3=>aw.{u} g0 (X i)),le_antisymm (fun _ _=>trivial) ?_⟩⟩
 have d:∀r:jS (Fin 3) (jC ℂ),aw.{u} g0 r∈Algebra.adjoin (a5.{u} g0 0)
   (Finset.univ.image (fun i:Fin 3=>aw.{u} g0 (X i)):Set _):=fun r=>by
  induction r using MvPolynomial.induction_on with
  | C c=>exact Subalgebra.algebraMap_mem _ (aK.{u} g0 c)
  | add p q hp hq=>rw[kN];exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp=>
    rw[kk];refine Subalgebra.mul_mem _ hp (nw ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,kD i,rfl⟩)
 intro s _;obtain⟨r,rfl⟩:=mZ s;exact d r
private abbrev fQ:Scheme.{u}:=AlgebraicGeometry.Proj (a5.{u} g0)
private def ar:fQ.{u} g0⟶baseSpec.{u}:=AlgebraicGeometry.Proj.toSpecZero (a5.{u} g0)≫
  Spec.map (jI (aK.{u} g0).toRingHom)
private lemma cN (R S:Type u) [CommRing R] [CommRing S] (e:R≃+*S):
 IsIso (Spec.map (jI e.toRingHom)):=
 ⟨⟨Spec.map (jI e.symm.toRingHom),
  by rw[←me];exact (jF Spec.map (lP (mV fun x=>e.right_inv x))).trans (qU _),
  by rw[←me];exact (jF Spec.map (lP (mV fun x=>e.left_inv x))).trans (qU _)⟩⟩
private lemma fh:IsProper (ar.{u} g0):=by
 have _:=cN (jC ℂ) (a5.{u} g0 0) (aK.{u} g0)
 exact lh @IsProper
  (AlgebraicGeometry.Proj.toSpecZero (a5.{u} g0))
  (Spec.map (jI (aK.{u} g0).toRingHom))
  inferInstance inferInstance
private def ah (b:Bool):aZ.{u} g0:=aw.{u} g0 (X (if b then 1 else 2))
private lemma a6 (b:Bool):ah.{u} g0 b∈a5.{u} g0 1:=⟨X (if b then 1 else 2),nT _ _,rfl⟩
private def aF (b:Bool):jS (Fin 2) (jC ℂ):=if b then X 1 - 4*X 0^3+C (⟨g0⟩:jC ℂ)*X 0*X 1^2
 else X 1^2 - 4*X 0^3+C (⟨g0⟩:jC ℂ)*X 0
private def aq (b:Bool):Type u:=jS (Fin 2) (jC ℂ)⧸lC {aF.{u} g0 b}
private instance chartRingCommRing (b:Bool):CommRing (aq.{u} g0 b):=Ideal.Quotient.commRing _
private instance chartRingAlgebra (b:Bool):Algebra (jC ℂ) (aq.{u} g0 b):=Ideal.Quotient.algebra _
private def az (b:Bool):
 jS (Fin 2) (jC ℂ) →ₐ[jC ℂ] aq.{u} g0 b:=
 Ideal.Quotient.mkₐ (jC ℂ) (lC {aF.{u} g0 b})
private def bt (b:Bool):aZ.{u} g0 →ₐ[jC ℂ] aq.{u} g0 b:=Ideal.Quotient.liftₐ (dJ.{u} g0)
  (aeval (if b then ![az.{u} g0 b (X 0),1,az.{u} g0 b (X 1)]
   else ![az.{u} g0 b (X 0),az.{u} g0 b (X 1),1]))
  fun r hr=>by
   obtain⟨q,rfl⟩:=lI.mp hr
   have h0:(aeval (if b then ![az.{u} g0 b (X 0),1,az.{u} g0 b (X 1)]
    else ![az.{u} g0 b (X 0),az.{u} g0 b (X 1),1])) (bs.{u} g0)=0:=by
    have d:az.{u} g0 b (aF.{u} g0 b)=0:=k8.mpr (mr rfl);rw[←d];cases b
    · simp only[kl,↓reduceIte,bs,aF,kN,ml,
       kk,lf,lK,aeval_X,aeval_C,Fin.isValue,ky,
       kB,show (![az.{u} g0 false (X 0),az.{u} g0 false (X 1),1]:Fin 3→_) 2=1 from rfl]
      have e:k5 (jC ℂ) (aq.{u} g0 false) ⟨g0⟩=az.{u} g0 false (C ⟨g0⟩):=((az.{u} g0 false).commutes
        ⟨g0⟩).symm;rw[e];ring
    · simp only[↓reduceIte,bs,aF,kN,ml,kk,lf,
       lK,aeval_X,aeval_C,Fin.isValue,ky,kB,
       show (![az.{u} g0 true (X 0),1,az.{u} g0 true (X 1)]:Fin 3→_) 2=az.{u} g0 true (X 1) from
         rfl]
      have e:k5 (jC ℂ) (aq.{u} g0 true) ⟨g0⟩=az.{u} g0 true (C ⟨g0⟩):=((az.{u} g0 true).commutes ⟨
        g0⟩).symm;rw[e];ring
   rw[kk,h0,nG]
private lemma fi (b:Bool):bt.{u} g0 b (ah.{u} g0 b)=1:=by
 cases b
 · change aeval (![az.{u} g0 false (X 0),az.{u} g0 false (X 1),1]) (X 2)=1;rw[aeval_X];rfl
 · change aeval (![az.{u} g0 true (X 0),1,az.{u} g0 true (X 1)]) (X 1)=1;rw[aeval_X];rfl
private lemma de (b:Bool):
 IsUnit ((bt.{u} g0 b).toRingHom (ah.{u} g0 b)):=by
 change IsUnit (bt.{u} g0 b _);rw[fi];exact isUnit_one
private def bC (b:Bool):
 l5 (a5.{u} g0) (ah.{u} g0 b)→+*aq.{u} g0 b:=
 (fg (aq.{u} g0 b) (ah.{u} g0 b) (Localization.Away (ah.{u} g0 b))
  (bt.{u} g0 b).toRingHom (de g0 b)).comp
  {
   toFun:=HomogeneousLocalization.val
   map_one':=mJ
   map_mul':=fun _ _=>mI _ _
   map_zero':=lT
   map_add':=fun _ _=>lu _ _}
private lemma bH (b:Bool)
 (d:HomogeneousLocalization.NumDenSameDeg (a5.{u} g0) (.powers (ah.{u} g0 b))):
 bC.{u} g0 b (HomogeneousLocalization.mk d)=bt.{u} g0 b d.num.1:=by
 obtain⟨k,hk⟩:=d.den_mem
 exact gD (Q:=aq.{u} g0 b) (ah.{u} g0 b) (bt.{u} g0 b).toRingHom
  (de g0 b) d.num.1 ⟨d.den.1,d.den_mem⟩ (bt.{u} g0 b d.num.1) (by
   change bt.{u} g0 b d.den.1*_ =_;rw[←hk,lf,fi,ri,la];rfl)
private def bu (b:Bool) (j:Fin 2):
 l5 (a5.{u} g0) (ah.{u} g0 b):=
 HomogeneousLocalization.mk ⟨1,
  ⟨aw.{u} g0 (X (if j=0 then 0 else if b then 2 else 1)),⟨_,nT _ _,rfl⟩⟩,
  ⟨ah.{u} g0 b,a6 g0 b⟩,⟨1,pow_one _⟩⟩
private def aM (b:Bool) (k:ℕ):kY (ah.{u} g0 b):=⟨ah.{u} g0 b^k,⟨k,rfl⟩⟩
private lemma da (b:Bool) (x y:aZ.{u} g0) (k l:ℕ)
 (h:ah.{u} g0 b^l*x=ah.{u} g0 b^k*y):
 (Localization.mk x (aM.{u} g0 b (k)):Localization.Away (ah.{u} g0 b))=
  Localization.mk y (aM.{u} g0 b (l)):=
 Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq h)
private lemma dh (b:Bool) (x y:aZ.{u} g0) (k:ℕ):
 (Localization.mk x (aM.{u} g0 b (k))+
  Localization.mk y (aM.{u} g0 b (k)):Localization.Away (ah.{u} g0 b))=
  Localization.mk (x+y) (aM.{u} g0 b (k)):=
 gR x y (aM.{u} g0 b k)
private lemma bK (b:Bool) (x y:aZ.{u} g0) (k l:ℕ):
 (Localization.mk x (aM.{u} g0 b (k))*
  Localization.mk y (aM.{u} g0 b (l)):Localization.Away (ah.{u} g0 b))=
  Localization.mk (x*y) (aM.{u} g0 b (k+l)):=
 (Localization.mk_mul x y (aM.{u} g0 b k) (aM.{u} g0 b l)).trans
  (jF (Localization.mk (x*y)) (jP (by
    change ah.{u} g0 b^k*ah.{u} g0 b^l=ah.{u} g0 b^(k+l);exact (pow_add _ k l).symm)))
private lemma gE (b:Bool) (x y:aZ.{u} g0) (k:ℕ):
 (Localization.mk x (aM.{u} g0 b (k)) -
  Localization.mk y (aM.{u} g0 b (k)):Localization.Away (ah.{u} g0 b))=
  Localization.mk (x - y) (aM.{u} g0 b (k)):=
 sub_eq_of_eq_add ((dh g0 b (x - y) y k).trans (by rw[ns])).symm
private lemma c8 (b:Bool) (x:aZ.{u} g0) (n:ℕ):
 (Localization.mk x (aM.{u} g0 b (1)):Localization.Away (ah.{u} g0 b))^n=
  Localization.mk (x^n) (aM.{u} g0 b (n)):=by
 induction n with
 | zero=>simp only[qo];exact Localization.mk_one.symm.trans (jF (Localization.mk 1) (jP (show (
     1:aZ.{u} g0)=ah.{u} g0 b^0 from (qo _).symm)))
 | succ n ih=>rw[pow_succ,ih,bK,←pow_succ]
private lemma j1 (b:Bool):(1:Localization.Away (ah.{u} g0 b))=Localization.mk 1 (aM.{u} g0 b 0):=
 Localization.mk_one.symm.trans (jF (Localization.mk 1) (jP (show (1:aZ.{u} g0)=ah.{u} g0 b^0 from (
   qo _).symm)))
private lemma je (b:Bool) (k:ℕ):(0:Localization.Away (ah.{u} g0 b))=Localization.mk 0 (aM.{u} g0 b
  k):=
 (@Localization.mk_zero (aZ.{u} g0) _ (kY (ah.{u} g0 b)) (aM.{u} g0 b k)).symm
private lemma jm (b:Bool) (x:aZ.{u} g0):(Localization.mk x (1:kY (ah.{u} g0 b)):Localization.Away (
  ah.{u} g0 b))=Localization.mk x (aM.{u} g0 b 0):=
 jF (Localization.mk x) (jP (show (1:aZ.{u} g0)=ah.{u} g0 b^0 from (qo _).symm))
private lemma e9 (b:Bool) (x:aZ.{u} g0) (h:ah.{u} g0 b∈kY (ah.{u} g0 b)):
 (Localization.mk x ⟨ah.{u} g0 b,h⟩:Localization.Away (ah.{u} g0 b))=Localization.mk x (aM.{u} g0 b
   1):=
 jF (Localization.mk x) (jP (show ah.{u} g0 b=ah.{u} g0 b^1 from (pow_one _).symm))
private lemma fT (b:Bool):
 MvPolynomial.eval₂Hom
  ((HomogeneousLocalization.fromZeroRingHom (a5.{u} g0)
   (kY (ah.{u} g0 b))).comp (aK.{u} g0).toRingHom)
  ![bu.{u} g0 b 0,bu.{u} g0 b 1] (aF.{u} g0 b)=0:=by
 have j:(4:l5 (a5.{u} g0) (ah.{u} g0 b)).val=Localization.mk 4 (aM.{u} g0 b (0)):=by
  have h2:(2:l5 (a5.{u} g0) (ah.{u} g0 b)).val=Localization.mk 2 (aM.{u} g0 b (0)):=by
   rw[←one_add_one_eq_two,lu,mJ,j1 g0 b,dh,one_add_one_eq_two]
  rw[show (4:l5 (a5.{u} g0) (ah.{u} g0 b))=2+2 by
   norm_num,
   lu,h2,dh];norm_num
 have d:(((HomogeneousLocalization.fromZeroRingHom (a5.{u} g0)
  (kY (ah.{u} g0 b))).comp (aK.{u} g0).toRingHom) ⟨g0⟩).val=
  Localization.mk (aw.{u} g0 (C ⟨g0⟩)) (aM.{u} g0 b (0)):=by
  change Localization.mk (aw.{u} g0 (C ⟨g0⟩)) 1=_;exact jm g0 b _
 have l:(0:Localization.Away (ah.{u} g0 b))=Localization.mk 0 (aM.{u} g0 b 0):=je g0 b 0
 have i:aw.{u} g0 (bs.{u} g0)=0:=k8.mpr (mr rfl);apply mX
 cases b
 · have h:(bu.{u} g0 false 0).val=Localization.mk (aw.{u} g0 (X 0)) (aM.{u} g0 false (1)):=by
    exact e9 g0 _ _ _
   have e:(bu.{u} g0 false 1).val=Localization.mk (aw.{u} g0 (X 1)) (aM.{u} g0 false (1)):=by
    exact e9 g0 _ _ _
   dsimp only[aF];simp only[kl,↓reduceIte,kN,ml,kk,lf,lK,eval₂Hom_X',eval₂Hom_C,Fin.isValue,ky,
    kB,lu,rW,
    mI,oG,lT]
   rw[j,d,h,e,l,c8,c8,bK,bK];simp only[ok]
   rw[da g0 false (aw.{u} g0 (X 1)^2) (aw.{u} g0 (X 1)^2*aw.{u} g0 (X 2)) 2 3 (by
    dsimp[ah];ring),
    da g0 false (aw.{u} g0 (C ⟨g0⟩)*aw.{u} g0 (X 0)) (aw.{u} g0 (C ⟨g0⟩)*aw.{u} g0 (X 0)*aw.{u} g0 (
      X 2)^2) 1 3 (by dsimp[ah];ring),
    gE,dh]
   refine da g0 false _ 0 3 0 ?_
   rw[show aw.{u} g0 (X 1)^2*aw.{u} g0 (X 2) - 4*aw.{u} g0 (X 0)^3+
    aw.{u} g0 (C ⟨g0⟩)*aw.{u} g0 (X 0)*aw.{u} g0 (X 2)^2=
    aw.{u} g0 (bs.{u} g0) by simp[bs,map_ofNat],i,lc,lc]
 · have h:(bu.{u} g0 true 0).val=Localization.mk (aw.{u} g0 (X 0)) (aM.{u} g0 true (1)):=by
    exact e9 g0 _ _ _
   have e:(bu.{u} g0 true 1).val=Localization.mk (aw.{u} g0 (X 2)) (aM.{u} g0 true (1)):=by
    exact e9 g0 _ _ _
   dsimp only[aF];simp only[↓reduceIte,kN,ml,kk,lf,lK,eval₂Hom_X',eval₂Hom_C,Fin.isValue,ky,kB,
    lu,rW,
    mI,oG,lT]
   rw[j,d,h,e,l,c8,c8,bK,bK,bK];simp only[ok]
   rw[da g0 true (aw.{u} g0 (X 2)) (aw.{u} g0 (X 1)^2*aw.{u} g0 (X 2)) 1 3 (by
    dsimp[ah];ring),
    gE,dh]
   refine da g0 true _ 0 3 0 ?_
   rw[show aw.{u} g0 (X 1)^2*aw.{u} g0 (X 2) - 4*aw.{u} g0 (X 0)^3+
    aw.{u} g0 (C ⟨g0⟩)*aw.{u} g0 (X 0)*aw.{u} g0 (X 2)^2=
    aw.{u} g0 (bs.{u} g0) by simp[bs,map_ofNat],i,lc,lc]
private def ap (b:Bool):
 aq.{u} g0 b→+*l5 (a5.{u} g0) (ah.{u} g0 b):=
 Ideal.Quotient.lift (lC {aF.{u} g0 b})
  (MvPolynomial.eval₂Hom
   ((HomogeneousLocalization.fromZeroRingHom (a5.{u} g0)
    (kY (ah.{u} g0 b))).comp (aK.{u} g0).toRingHom)
   ![bu.{u} g0 b 0,bu.{u} g0 b 1])
  fun _ hq=>by obtain⟨r,rfl⟩:=lI.mp hq;rw[kk,fT g0 b,nG]
private lemma d0 (b:Bool) (c:jC ℂ):
 ap.{u} g0 b (az.{u} g0 b (C c))=HomogeneousLocalization.fromZeroRingHom (a5.{u} g0)
   (kY (ah.{u} g0 b)) (aK.{u} g0 c):=
 eval₂Hom_C _ _ c
private lemma ck (b:Bool) (j:Fin 2):
 ap.{u} g0 b (az.{u} g0 b (X j))= ![bu.{u} g0 b 0,bu.{u} g0 b 1] j:=
 eval₂Hom_X' _ _ j
private lemma cG (b:Bool) (i:Fin 3):
 bt.{u} g0 b (aw.{u} g0 (X i))=(if b then ![az.{u} g0 b (X 0),1,az.{u} g0 b (X 1)]
   else ![az.{u} g0 b (X 0),az.{u} g0 b (X 1),1]) i:=
 aeval_X _ i
private lemma fU (b:Bool):
 (bC.{u} g0 b).comp (ap.{u} g0 b)=RingHom.id _:=by
 apply p9;apply pX
 · intro c
   change bC.{u} g0 b (ap.{u} g0 b (az.{u} g0 b (C c)))=az.{u} g0 b (C c)
   rw[d0];exact (bH g0 b ⟨0,aK.{u} g0 c,1,Submonoid.one_mem _⟩).trans ((bt.{u} g0 b).commutes c)
 · intro j
   change bC.{u} g0 b (ap.{u} g0 b (az.{u} g0 b (X j)))=az.{u} g0 b (X j);rw[ck];fin_cases j
   · change bC.{u} g0 b (bu.{u} g0 b 0)=az.{u} g0 b (X 0)
     cases b<;> (refine (bH g0 _ _).trans ?_;exact cG g0 _ 0)
   · change bC.{u} g0 b (bu.{u} g0 b 1)=az.{u} g0 b (X 1)
     cases b
     · exact (bH g0 false _).trans (cG g0 false 1)
     · exact (bH g0 true _).trans ((cG g0 true 2).trans (e8 _ _ _))
private lemma jd (b:Bool) (k:ℕ) (m:Fin 3→₀ ℕ) (c:jC ℂ)
 (hm:m 0+m 1+m 2=k):
 (ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 (monomial m c)))).val=
  Localization.mk (aw.{u} g0 (monomial m c)) (aM.{u} g0 b (k)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),pj]
 simp only[kk,lf,mI,oG]
 have h:(ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 (C c)))).val=
  Localization.mk (aw.{u} g0 (C c)) (aM.{u} g0 b (0)):=by
  rw[show bt.{u} g0 b (aw.{u} g0 (C c))=az.{u} g0 b (C c) from (bt.{u} g0 b).commutes c,d0];exact jm
    g0 b _
 have h0:(ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 (X 0)))).val=
  Localization.mk (aw.{u} g0 (X 0)) (aM.{u} g0 b (1)):=by
  rw[cG];cases b<;> (simp only[kl,↓reduceIte,Fin.isValue,ky,ck];exact e9 g0 _ _ _)
 rw[h,h0,c8]
 cases b
 · have e:(ap.{u} g0 false (bt.{u} g0 false (aw.{u} g0 (X 1)))).val=
    Localization.mk (aw.{u} g0 (X 1)) (aM.{u} g0 false (1)):=by
    rw[cG,lF m3];change (ap.{u} g0 false (az.{u} g0 false (X 1))).val=_;rw[ck];exact e9 g0 _ _ _
   have d:(ap.{u} g0 false (bt.{u} g0 false (aw.{u} g0 (X 2)))).val=1:=by
    rw[cG,lF m3,e8,mL,mJ]
   rw[e,d,ri,lY,c8,bK,bK,ok];exact da g0 false _ _ (m 0+m 1) k (by rw[←hm];dsimp[ah];ring)
 · have e:(ap.{u} g0 true (bt.{u} g0 true (aw.{u} g0 (X 1)))).val=1:=by
    rw[cG,mC rfl];change (ap.{u} g0 true 1).val=1;rw[mL,mJ]
   have d:(ap.{u} g0 true (bt.{u} g0 true (aw.{u} g0 (X 2)))).val=
    Localization.mk (aw.{u} g0 (X 2)) (aM.{u} g0 true (1)):=by
    rw[cG,mC rfl,e8,ck];exact e9 g0 _ _ _
   rw[e,d,ri,lY,c8,bK,bK,ok];exact da g0 true _ _ (m 0+m 2) k (by rw[←hm];dsimp[ah];ring)
private lemma eA (b:Bool)
 (z:l5 (a5.{u} g0) (ah.{u} g0 b)):
 ap.{u} g0 b (bC.{u} g0 b z)=z:=by
 obtain⟨d,rfl⟩:=HomogeneousLocalization.mk_surjective z;obtain⟨k,hk⟩:=d.den_mem
 obtain⟨r,hr,h⟩:=d.num.2
 by_cases e:d.den.1=0
 · have o:HomogeneousLocalization.mk d=0:=by
    apply mX
    rw[HomogeneousLocalization.val_mk,lT,←@Localization.mk_zero (aZ.{u} g0) _ (kY (ah.{u} g0 b)) 1]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
     ⟨⟨d.den.1,d.den_mem⟩,by change d.den.1*(1*d.num.1)=d.den.1*(d.den.1*0);simp[e]⟩)
   rw[o,nK,nK]
 have i:d.den.1∈a5.{u} g0 k:=by
  have hp:ah.{u} g0 b^k∈a5.{u} g0 (k•1):=SetLike.pow_mem_graded k (a6 g0 b)
  change ah.{u} g0 b^k=d.den.1 at hk;rwa [nsmul_one,hk] at hp
 have ac:d.deg=k:=DirectSum.degree_eq_of_mem_mem (a5.{u} g0) d.den.2 i e;subst ac;apply mX;rw[bH,←h]
 have j:∀S:Finset (Fin 3→₀ ℕ),(∀m∈S,m 0+m 1+m 2=d.deg)→
  (∑ m∈S,ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 (monomial m (coeff m r))))).val=
   Localization.mk (∑ m∈S,aw.{u} g0 (monomial m (coeff m r))) (aM.{u} g0 b (d.deg)):=by
  classical
  intro S;induction S using Finset.induction_on with
  | empty=>intro _;simp only[sum_empty,lT];exact je g0 b d.deg
  | insert m S hmS ih=>
    intro hS;rw[r5 hmS,lu,jd g0 b d.deg m _ (hS m (qr m S)),ih (fun m' t=>hS m' (pT t)),dh,r5 hmS]
 have l:r=∑ m∈r.support,monomial m (coeff m r):=r.as_sum
 have ab:ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 r))=
  ∑ m∈r.support,ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 (monomial m (coeff m r)))):=by
  conv_lhs=>rw[l]
  rw[oe,oe,oe]
 change (ap.{u} g0 b (bt.{u} g0 b (aw.{u} g0 r))).val=_
 rw[ab,j r.support fun m hm=>by
  have hw:=hr (mem_support_iff.mp hm);rw[qT,Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa[Fin.sum_univ_three] using hw];rw[←oe (aw.{u} g0),←l,show aw.{u} g0 r=d.num.1 from h]
 change _ =Localization.mk d.num.1 ⟨d.den.1,d.den_mem⟩
 exact jF (Localization.mk d.num.1) (jP (show ah.{u} g0 b^d.deg=d.den.1 from hk))
private def bO (b:Bool):
 l5 (a5.{u} g0) (ah.{u} g0 b)≃+*aq.{u} g0 b:=
 {bC.{u} g0 b with
  invFun:=ap.{u} g0 b
  left_inv:=eA g0 b
  right_inv:=fun z=>kS (fU g0 b) z}
private lemma dV (b:Bool) (c:jC ℂ):
 bO.{u} g0 b
  (HomogeneousLocalization.fromZeroRingHom (a5.{u} g0) _ (aK.{u} g0 c))=
  k5 (jC ℂ) (aq.{u} g0 b) c:=
 (bH g0 b ⟨0,aK.{u} g0 c,1,Submonoid.one_mem _⟩).trans
  ((bt.{u} g0 b).commutes c)
private def cH (b:Bool):(fQ.{u} g0).Opens:=
 AlgebraicGeometry.Proj.basicOpen (a5.{u} g0) (ah.{u} g0 b)
private lemma f4 (x:fQ.{u} g0):
 x∈cH.{u} g0 false∨x∈cH.{u} g0 true:=by
 by_contra h;obtain⟨h2,h1⟩:=not_or.mp h;change ah.{u} g0 false∉x.asHomogeneousIdeal→False at h2
 change ah.{u} g0 true∉x.asHomogeneousIdeal→False at h1
 have t:aw.{u} g0 (X 1)∈x.asHomogeneousIdeal.toIdeal:=ln.mp h1
 have e:aw.{u} g0 (X 2)∈x.asHomogeneousIdeal.toIdeal:=ln.mp h2
 have h0:aw.{u} g0 (X 0)∈x.asHomogeneousIdeal.toIdeal:=by
  have hc:aw.{u} g0 (bs.{u} g0)=0:=k8.mpr (mr rfl)
  have o:aw.{u} g0 (C (⟨4⟩:jC ℂ))*aw.{u} g0 (X 0)^3=aw.{u} g0 (X 1)^2*aw.{u} g0 (X 2)+
    aw.{u} g0 (C ⟨g0⟩*X 0*X 2)*aw.{u} g0 (X 2) -
    aw.{u} g0 (bs.{u} g0):=by
   rw[←lf,←kk,←lf,←kk,←kk,←kN,←ml]
   congr 1;unfold bs;rw[show (C (⟨4⟩:jC ℂ):jS (Fin 3) _)=4 from by rw[←lK C 4];rfl];ring
  have i:aw.{u} g0 (C (⟨4⟩:jC ℂ))*aw.{u} g0 (X 0)^3∈x.asHomogeneousIdeal.toIdeal:=by
   rw[o,hc,ov]
   exact x.asHomogeneousIdeal.toIdeal.add_mem (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ e) (
     x.asHomogeneousIdeal.toIdeal.mul_mem_left _ e)
  have j:aw.{u} g0 (C (⟨(4:ℂ)⁻¹⟩:jC ℂ))*aw.{u} g0 (C (⟨4⟩:jC ℂ))=1:=by
   rw[←kk,←kk,show (⟨(4:ℂ)⁻¹⟩:jC ℂ)*⟨4⟩=1 from
    l4 _ _ (by norm_num),mL,mL]
  have l:aw.{u} g0 (X 0)^3∈x.asHomogeneousIdeal.toIdeal:=by
   simpa only[←kU,j,la] using
    lZ x.asHomogeneousIdeal.toIdeal
     (aw.{u} g0 (C (⟨(4:ℂ)⁻¹⟩:jC ℂ))) i
  exact x.isPrime.mem_of_pow_mem 3 l
 refine x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun n hn s hs=> ?_)
 obtain⟨r,hr,rfl⟩:=hs;rw[r.as_sum,oe];refine Ideal.sum_mem _ fun m hm=> ?_
 have d:=hr (mem_support_iff.mp hm)
 have z:0<m 0+m 1+m 2:=by
  rw[qT,Finsupp.sum_fintype _ _ (by simp)] at d
  simp only[Pi.one_apply,kh,lY,nS] at d;omega
 rw[monomial_eq,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>qo _),pj]
 change aw.{u} g0 _ ∈x.asHomogeneousIdeal.toIdeal;simp only[kk,lf]
 rcases (show 0<m 0∨0<m 1∨0<m 2 by omega) with p0 | p1 | p2
 · exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _
    (x.asHomogeneousIdeal.toIdeal.mul_mem_right _
     (x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (qV _ h0 _ p0)))
 · exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _
    (x.asHomogeneousIdeal.toIdeal.mul_mem_right _
     (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (qV _ t _ p1)))
 · exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _
    (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (qV _ e _ p2))
private def aB (b:Bool):
 Spec (kq (aq.{u} g0 b))⟶fQ.{u} g0:=
 Spec.map (jI (bO.{u} g0 b).toRingHom)≫
  AlgebraicGeometry.Proj.awayι (a5.{u} g0) (ah.{u} g0 b) (a6 g0 b) m5
private instance chartImm_isOpenImmersion (b:Bool):IsOpenImmersion (aB.{u} g0 b):=by
 have _:=cN (l5 (a5.{u} g0) (ah.{u} g0 b)) (aq.{u} g0 b) (bO.{u} g0 b)
 exact lh @IsOpenImmersion _ _
  (MorphismProperty.of_isIso @IsOpenImmersion _) inferInstance
private lemma ce (b:Bool):(aB.{u} g0 b).opensRange=cH.{u} g0 b:=by
 have _:=cN (l5 (a5.{u} g0) (ah.{u} g0 b)) (aq.{u} g0 b) (bO.{u} g0 b)
 exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
  (AlgebraicGeometry.Proj.opensRange_awayι _ _ _ _)
private lemma aU (b:Bool):
 aB.{u} g0 b≫ar.{u} g0=Spec.map (jI
   (k5 (jC ℂ) (aq.{u} g0 b))):=by
 have d:=AlgebraicGeometry.Proj.awayι_toSpecZero (a5.{u} g0) (ah.{u} g0 b) (a6 g0 b) m5
 have h1:AlgebraicGeometry.Proj.awayι (a5.{u} g0) (ah.{u} g0 b) (a6 g0 b) m5≫ar.{u} g0=
  Spec.map (jI ((HomogeneousLocalization.fromZeroRingHom (a5.{u} g0) (kY (ah.{u} g0 b))).comp (
    aK.{u} g0).toRingHom)):=by
  refine (km _ _ _).symm.trans ?_;rw[d];exact (me _ _).symm
 dsimp only[aB];refine (km _ _ _).trans ?_;rw[h1];refine (me _ _).symm.trans ?_
 exact jF Spec.map (lP (mV fun c=>dV g0 b c))
private lemma gF {X Y:Scheme.{u}} (d:X⟶Y) [IsOpenImmersion d]:
 (IsOpenImmersion.ΓIsoTop d).inv=d.appLE d.opensRange ⊤ (fun z _=>⟨z,rfl⟩):=by
 simp only[IsOpenImmersion.ΓIsoTop,CategoryTheory.Iso.trans_inv,Functor.mapIso_inv,
  CategoryTheory.Iso.symm_inv,Scheme.Hom.appIso_hom']
 have he:∀{U V:Y.Opens} (h:U=V),(eqToIso h).op.inv=(homOfLE (le_of_eq h.symm)).op:=
  fun h=>by subst h;rfl
 rw[he,Scheme.Hom.map_appLE]
private lemma fN (j:g0≠0):Smooth (ar.{u} g0):=by
 have h:⨆ b:Bool,(aB.{u} g0 b).opensRange=⊤:=
  top_unique fun x _=>TopologicalSpace.Opens.mem_iSup.mpr (by
   rcases f4 g0 x with hx | hx
   · exact⟨false,(ce g0 false).symm▸hx⟩
   · exact⟨true,(ce g0 true).symm▸hx⟩)
 let _ :IsAffine baseSpec.{u}:=by unfold baseSpec;infer_instance
 refine (HasRingHomProperty.iff_of_iSup_eq_top (P:= @AlgebraicGeometry.Smooth.{u})
  (fun b:Bool=>⟨(aB.{u} g0 b).opensRange,isAffineOpen_opensRange (aB.{u} g0 b)⟩) h).mpr fun b=> ?_
 have e:Smooth (Spec.map (jI (k5 (jC ℂ) (aq.{u} g0 b)))):=
  (HasRingHomProperty.Spec_iff (P:= @AlgebraicGeometry.Smooth)).mpr (fM (⟨g0⟩:jC ℂ) j b)
 rw[←aU g0 b] at e
 have i:(ar.{u} g0).appLE ⊤ (aB.{u} g0 b).opensRange (fun _ _=>trivial)≫
  (IsOpenImmersion.ΓIsoTop (aB.{u} g0 b)).inv=
  (aB.{u} g0 b≫ar.{u} g0).appTop:=by
  rw[gF (aB.{u} g0 b)];exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
 have d:((aB.{u} g0 b≫ar.{u} g0).appTop).hom.Smooth:=by
  let _ :IsAffine (Spec (kq (aq.{u} g0 b))):=inferInstance
  exact (HasRingHomProperty.iff_of_isAffine (P:= @AlgebraicGeometry.Smooth)).mp e
 have l:(ar.{u} g0).appLE ⊤ (aB.{u} g0 b).opensRange (fun _ _=>trivial)=
  (aB.{u} g0 b≫ar.{u} g0).appTop≫(IsOpenImmersion.ΓIsoTop (aB.{u} g0 b)).hom:=
  by rw[←i,km,CategoryTheory.Iso.inv_hom_id,Category.comp_id]
 dsimp only;rw[l];exact (RingHom.Smooth.respectsIso.cancel_right_isIso _ _).mpr d
private def db:Scheme.{u}:=Limits.pullback (ar.{u} g0) (ar.{u} g0)
private def ba:db.{u} g0⟶baseSpec.{u}:=kz (ar.{u} g0) (ar.{u} g0)≫ar.{u} g0
private def a8:Scheme.{u}:=Limits.pullback (ba.{u} g0) (ar.{u} g0)
private def cl:a8.{u} g0⟶baseSpec.{u}:=kz (ba.{u} g0) (ar.{u} g0)≫ba.{u} g0
private lemma cs (h:g0≠0):
 IsProper (cl.{u} g0)∧Smooth (cl.{u} g0):=by
 have _ :IsProper (ar.{u} g0):=fh g0;have _ :Smooth (ar.{u} g0):=fN g0 h
 have _ :IsProper (ar.{u} g0):=fh g0;have _ :Smooth (ar.{u} g0):=fN g0 h
 have o:IsProper (kz (ar.{u} g0) (ar.{u} g0)):=inferInstance
 have j:Smooth (kz (ar.{u} g0) (ar.{u} g0)):=inferInstance
 have e:IsProper (ba.{u} g0):=lh @IsProper _ _ o inferInstance
 have d:Smooth (ba.{u} g0):=lh @Smooth _ _ j inferInstance
 have l:IsProper (kz (ba.{u} g0) (ar.{u} g0)):=inferInstance
 have i:Smooth (kz (ba.{u} g0) (ar.{u} g0)):=inferInstance
 exact⟨lh @IsProper _ _ l e,lh @Smooth _ _ i d⟩
private def bf:
 mF (cl.{u} g0)≃(Fin 3→ mF (ar.{u} g0)) where
 toFun s i:=match i with
  | 0=>⟨s.1≫kz _ _ ≫kz _ _,by
    dsimp only[a8,db,cl,ba] at s ⊢;simpa only[km] using s.2⟩
  | 1=>⟨s.1≫kz _ _ ≫lQ _ _,by
    have h:=s.2;dsimp only[a8,db,cl,ba] at h ⊢
    have j:lQ (ar.{u} g0) (ar.{u} g0)≫ar.{u} g0=kz (ar.{u} g0) (ar.{u} g0)≫ar.{u} g0:=nz.symm
    simpa only[km,j] using h⟩
  | 2=>⟨s.1≫lQ _ _,by
    have h:=s.2;dsimp only[a8,db,cl] at h ⊢
    have j:lQ (ba.{u} g0) (ar.{u} g0)≫ar.{u} g0=kz (ba.{u} g0) (ar.{u} g0)≫ba.{u} g0:=nz.symm
    exact (km s.1 _ _).trans ((jF (s.1≫ ·) j).trans ((km s.1 _ _).symm.trans h))⟩
 invFun v:=let e:baseSpec.{u}⟶db.{u} g0:=
   Limits.pullback.lift (v 0).1 (v 1).1 ((v 0).2.trans (v 1).2.symm)
  have d:e≫ba.{u} g0=𝟙 _:=by
   dsimp only[e,db,ba];rw[l2,(v 0).2]
  ⟨Limits.pullback.lift e (v 2).1 (d.trans (v 2).2.symm),by
   dsimp only[a8,cl];rw[l2,d]⟩
 left_inv s:=jP (by
  apply nI
  · apply nI
    · exact (l2 (f:=ba.{u} g0) (g:=ar.{u} g0) _ _ _ _).trans (ls (f:=ar.{u} g0) (g:=ar.{u} g0) _ _
        _)
    · exact (l2 (f:=ba.{u} g0) (g:=ar.{u} g0) _ _ _ _).trans (kZ (f:=ar.{u} g0) (g:=ar.{u} g0) _ _
        _)
  · exact kZ (f:=ba.{u} g0) (g:=ar.{u} g0) _ _ _)
 right_inv v:=funext fun i=>jP (by
  fin_cases i
  · exact (l2 _ _ _ _).trans (ls _ _ _)
  · exact (l2 _ _ _ _).trans (kZ _ _ _)
  · exact kZ _ _ _)
private def a9 (b:Bool) (p:ℂ × ℂ)
 (hp:if b then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1):
 aq.{u} g0 b →ₐ[jC ℂ] jC ℂ:=
 Ideal.Quotient.liftₐ (lC {aF.{u} g0 b}) (aeval ![⟨p.1⟩,⟨p.2⟩]) fun r hr=>by
  obtain⟨q,rfl⟩:=lI.mp hr
  rw[kk,show aeval (![(⟨p.1⟩:jC ℂ),⟨p.2⟩]) (aF.{u} g0 b)=0 from by
   cases b
   · rw[lF m3] at hp
     simp only[aF,kl,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
     apply l4 _ _;change p.2^2 - 4*p.1^3+g0*p.1=0;linear_combination hp
   · rw[mC rfl] at hp
     simp only[aF,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
     apply l4 _ _;change p.2 - 4*p.1^3+g0*p.1*p.2^2=0;linear_combination hp,
   nG]
private def aA (b:Bool) (p:ℂ × ℂ)
 (hp:if b then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1):
 mF (ar.{u} g0):=
 ⟨Spec.map (jI (a9.{u} g0 b p hp).toRingHom)≫aB.{u} g0 b,by
  refine (km _ _ _).trans ?_
  rw[aU g0 b]
  refine (me (jI (k5 (jC ℂ) (aq.{u} g0 b))) (jI (a9.{u} g0 b p hp).toRingHom)).symm.trans ?_
  exact (jF Spec.map (lP (mV fun c=>(a9.{u} g0 b p hp).commutes c))).trans (qU _)⟩
private lemma eI (b:Bool) (y:mF (ar.{u} g0))
 (hy:pointOf y∈cH.{u} g0 b):
 ∃(p:ℂ × ℂ) (hp:if b then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1),
  y=aA.{u} g0 b p hp:=by
 have e:m0 y.1.base⊆(aB.{u} g0 b).opensRange:=by
  rintro _ ⟨z,rfl⟩;rw[cw.elim z,ce];exact hy
 let d:baseSpec.{u}⟶Spec (kq (aq.{u} g0 b)):=IsOpenImmersion.lift (aB.{u} g0 b) y.1 e
 have h:d≫aB.{u} g0 b=y.1:=IsOpenImmersion.lift_fac (aB.{u} g0 b) y.1 e
 obtain⟨o,hψ⟩:=Spec.map_surjective d
 have l:∀c:jC ℂ,o.hom (k5 _ _ c)=c:=by
  have he:Spec.map (jI (k5 (jC ℂ) _)≫o)=Spec.map (𝟙 (kq (jC ℂ))):=by
   rw[me,hψ,←aU g0 b];exact ((km _ _ _).symm.trans ((jF (· ≫ar.{u} g0) h).trans y.2)).trans (qU
     _).symm
  exact fun c=>kS (jF CommRingCat.Hom.hom (Spec.map_injective he)) c
 let p:ℂ × ℂ:=((o.hom (az.{u} g0 b (X 0))).down,(o.hom (az.{u} g0 b (X 1))).down)
 have hψ_aeval:∀r:jS (Fin 2) (jC ℂ),o.hom (az.{u} g0 b r)=aeval (![(⟨p.1⟩:jC ℂ),⟨p.2⟩]) r:=fun r=>by
  induction r using MvPolynomial.induction_on with
  | C c=>simpa using l c
  | add r₁ r₂ h₁ h₂=>simp[map_add,h₁,h₂]
  | mul_X r j hr=>
    rw[kk,kk,hr,kk];congr 1;fin_cases j<;>simp[p]
 have h0:aeval (![(⟨p.1⟩:jC ℂ),⟨p.2⟩]) (aF.{u} g0 b)=0:=by
  rw[←hψ_aeval,show az.{u} g0 b (aF.{u} g0 b)=0 from
   k8.mpr (mr rfl),nK]
 have hp:if b then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1:=by
  cases b
  · simp only[aF,kl,↓reduceIte,kN,ml,kk,lf,
     lK,aeval_X,aeval_C,Fin.isValue,ky,kB] at h0
    have i:p.2^2 - 4*p.1^3+g0*p.1=0:=jF ULift.down h0;rw[lF m3];linear_combination i
  · simp only[aF,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,
     aeval_C,Fin.isValue,ky,kB] at h0
    have i:p.2 - 4*p.1^3+g0*p.1*p.2^2=0:=jF ULift.down h0;rw[mC rfl];linear_combination i
 refine⟨p,hp,jP ?_⟩
 rw[←h,←hψ];dsimp only[aA];congr 1
 exact jF Spec.map ((lP (mV fun a=>by
  obtain⟨r,rfl⟩:=mZ a;exact hψ_aeval r)))
private def bk (p:ℂ × ℂ) (hp:p.2^2=4*p.1^3 - g0*p.1):
 aZ.{u} g0 →ₐ[jC ℂ] jC ℂ:=
 Ideal.Quotient.liftₐ _ (aeval ![(⟨p.1⟩:jC ℂ),⟨p.2⟩,1]) fun r hr=>by
  obtain⟨q,rfl⟩:=lI.mp hr
  rw[kk,show aeval (![(⟨p.1⟩:jC ℂ),⟨p.2⟩,1]) (bs.{u} g0)=0 from by
   simp only[bs,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,e8,Fin.isValue]
   exact l4 _ _ (by change p.2^2*1 - 4*p.1^3+g0*p.1*1^2=0;linear_combination hp),nG]
private lemma gZ (p:ℂ × ℂ) (hp:p.2^2=4*p.1^3 - g0*p.1) (hy:p.2≠0):
 IsUnit ((bk.{u} g0 p hp).toRingHom (ah.{u} g0 false*ah.{u} g0 true)):=by
 change IsUnit (bk.{u} g0 p hp _);rw[kk]
 have e1:bk.{u} g0 p hp (ah.{u} g0 false)=1:=(aeval_X _ 2).trans (e8 _ _ _)
 have e2:bk.{u} g0 p hp (ah.{u} g0 true)=⟨p.2⟩:=aeval_X _ 1;rw[e1,e2,la];exact ji hy
private def dc (p:ℂ × ℂ) (hp:p.2^2=4*p.1^3 - g0*p.1) (hy:p.2≠0):
 l5 (a5.{u} g0)
  (ah.{u} g0 false*ah.{u} g0 true)→+*jC ℂ:=
 (fg (jC ℂ) (ah.{u} g0 false*ah.{u} g0 true) _
  (bk.{u} g0 p hp).toRingHom (gZ g0 p hp hy)).comp
  {
   toFun:=HomogeneousLocalization.val,map_one':=mJ,
   map_mul':=fun _ _=>mI _ _,
   map_zero':=lT,
   map_add':=fun _ _=>lu _ _}
private lemma bA (p:ℂ × ℂ) (hp:p.2^2=4*p.1^3 - g0*p.1) (hy:p.2≠0)
 {f g:aZ.{u} g0} {m:ℕ} (hg:g∈a5.{u} g0 m)
 (l:ah.{u} g0 false*ah.{u} g0 true=f*g)
 (d:HomogeneousLocalization.NumDenSameDeg (a5.{u} g0) (kY f)) (y:jC ℂ)
 (h:∀k:ℕ,f^k=d.den.1→bk.{u} g0 p hp ((ah.{u} g0 false*ah.{u} g0 true)^k)*y=bk.{u} g0 p hp (
   d.num.1*g^k)):
 dc.{u} g0 p hp hy (HomogeneousLocalization.awayMap (a5.{u} g0) hg l (HomogeneousLocalization.mk
   d))=y:=by
 obtain⟨k,i⟩:=d.den_mem;have e:f^k∈a5.{u} g0 d.deg:=by rw[show f^k=d.den.1 from i];exact d.den.2
 let d':HomogeneousLocalization.NumDenSameDeg (a5.{u} g0) (kY f):=⟨d.deg,d.num,⟨f^k,e⟩,⟨k,rfl⟩⟩
 have o:HomogeneousLocalization.mk d=HomogeneousLocalization.mk d':=mX _
   (jF (Localization.mk d.num.1) (jP i.symm))
 have j:(HomogeneousLocalization.awayMap (a5.{u} g0) hg l (HomogeneousLocalization.mk d)).val=
  Localization.mk (d.num.1*g^k) (⟨(ah.{u} g0 false*ah.{u} g0 true)^k,⟨k,rfl⟩⟩:kY (ah.{u} g0
    false*ah.{u} g0 true)):=by
  rw[o,HomogeneousLocalization.val_awayMap_mk]
 unfold dc;dsimp only[RingHom.comp_apply,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
 rw[j];exact gD (Q:=jC ℂ) _ _ _ _ _ y (h k i)
private lemma fv (p:ℂ × ℂ)
 (hp:p.2^2=4*p.1^3 - g0*p.1) (hy:p.2≠0)
 (e:p.2⁻¹=4*(p.1/p.2)^3 - g0*(p.1/p.2)*(p.2⁻¹)^2):
 ∃toK:l5 (a5.{u} g0)
  (ah.{u} g0 false*ah.{u} g0 true)→+*jC ℂ,
  toK.comp ((HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 true) rfl).comp
   (ap.{u} g0 false))=(a9.{u} g0 false p hp).toRingHom∧
  toK.comp ((HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 false)
   (lw (ah.{u} g0 false) (ah.{u} g0 true))).comp (ap.{u} g0 true))=
   (a9.{u} g0 true (p.1/p.2,p.2⁻¹) (mC rfl▸e)).toRingHom:=by
 have e1:bk.{u} g0 p hp (ah.{u} g0 false)=1:=(aeval_X _ 2).trans (e8 _ _ _)
 have e2:bk.{u} g0 p hp (ah.{u} g0 true)=⟨p.2⟩:=aeval_X _ 1
 have h:bk.{u} g0 p hp (aw.{u} g0 (X 0))=⟨p.1⟩:=aeval_X _ 0;refine⟨dc.{u} g0 p hp hy, ?_, ?_⟩
 · apply p9;apply pX
   · intro c
     refine rc ?_ ((a9.{u} g0 false p hp).commutes c).symm
     change dc.{u} g0 p hp hy (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 true) rfl (ap.{u}
       g0 false (az.{u} g0 false (C c))))=c
     rw[d0];refine bA g0 p hp hy _ _ _ c fun k _=> ?_
     simp only[kk,lf,e1,e2,la,show bk.{u} g0 p hp (aK.{u} g0 c).1=c from (bk.{u} g0 p hp).commutes
       c];ring
   · intro j
     change dc.{u} g0 p hp hy (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 true) rfl (ap.{u}
       g0 false (az.{u} g0 false (X j))))=
      aeval (![(⟨p.1⟩:jC ℂ),⟨p.2⟩]) (X j)
     rw[ck,aeval_X];fin_cases j
     · refine bA g0 p hp hy _ _ _ ⟨p.1⟩ fun k _=> ?_
       dsimp only;simp only[Fin.isValue,↓reduceIte,kk,lf,h,e1,e2,la];ring
     · refine bA g0 p hp hy _ _ _ ⟨p.2⟩ fun k _=> ?_
       dsimp only;simp only[Fin.isValue,lx,kl,↓reduceIte,kk,lf,e1,e2,la]
       change (⟨p.2⟩:jC ℂ)^k*⟨p.2⟩=bk.{u} g0 p hp (ah.{u} g0 true)*⟨p.2⟩^k;rw[e2];ring
 · apply p9;apply pX
   · intro c
     refine rc ?_ ((a9.{u} g0 true (p.1/p.2,p.2⁻¹) (mC rfl▸e)).commutes c).symm
     change dc.{u} g0 p hp hy (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 false) (lw (ah.{u}
       g0 false) (ah.{u} g0 true)) (ap.{u} g0 true (az.{u} g0 true (C c))))=c
     rw[d0];refine bA g0 p hp hy _ _ _ c fun k _=> ?_
     simp only[kk,lf,e1,e2,la,ri,lY,show bk.{u} g0 p hp (aK.{u} g0 c).1=c from (bk.{u} g0 p
       hp).commutes c]
     have hk:bk.{u} g0 p hp (ah.{u} g0 true^k)=1:=by
      have :ah.{u} g0 true^k=(1:aZ.{u} g0):=by assumption
      rw[this,mL]
     rw[lf,e2] at hk;rw[hk,la]
   · intro j
     change dc.{u} g0 p hp hy (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 false) (lw (ah.{u}
       g0 false) (ah.{u} g0 true)) (ap.{u} g0 true (az.{u} g0 true (X j))))=
      aeval (![(⟨p.1/p.2⟩:jC ℂ),⟨p.2⁻¹⟩]) (X j)
     rw[ck,aeval_X];fin_cases j
     · refine bA g0 p hp hy _ _ _ ⟨p.1/p.2⟩ fun k hk=> ?_
       have d:(⟨p.2⟩:jC ℂ)^k=⟨p.2⟩:=by
        have:=jF (bk.{u} g0 p hp) hk;simpa only[lf,e2] using this
       dsimp only;simp only[Fin.isValue,↓reduceIte,kk,lf,h,e1,e2,la,ri,lY,d]
       exact l4 _ _ (by change p.2*(p.1/p.2)=p.1;field_simp[hy])
     · refine bA g0 p hp hy _ _ _ ⟨p.2⁻¹⟩ fun k hk=> ?_
       have d:(⟨p.2⟩:jC ℂ)^k=⟨p.2⟩:=by
        have:=jF (bk.{u} g0 p hp) hk;simpa only[lf,e2] using this
       dsimp only;simp only[Fin.isValue,lx,↓reduceIte,kk,lf,e1,e2,la,ri,lY,d]
       change (⟨p.2⟩:jC ℂ)*⟨p.2⁻¹⟩=bk.{u} g0 p hp (ah.{u} g0 false);rw[e1];exact l4 _ _ (mB hy)
private lemma dW (p:ℂ × ℂ)
 (hp:if false then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1)
 (hy:p.2≠0):
 aA.{u} g0 false p hp=aA.{u} g0 true (p.1/p.2,p.2⁻¹) (by
   have h:p.2^2=4*p.1^3 - g0*p.1:=by simpa using hp
   simp only[↓reduceIte];field_simp[hy];linear_combination h):=by
 have t:p.2^2=4*p.1^3 - g0*p.1:=by simpa using hp
 have i:p.2⁻¹=4*(p.1/p.2)^3 - g0*(p.1/p.2)*(p.2⁻¹)^2:=by
  field_simp[hy];linear_combination t
 obtain⟨toK,hL,hR⟩:=fv.{u} g0 p t hy i;apply jP
 let d:=AlgebraicGeometry.Proj.awayι (a5.{u} g0)
  (ah.{u} g0 false*ah.{u} g0 true)
  (SetLike.mul_mem_graded (a6 g0 false) (a6 g0 true)) (by omega)
 have z:∀b:Bool,Spec.map (jI (ap.{u} g0 b))≫Spec.map (jI (bO.{u} g0 b).toRingHom)=𝟙 _:=fun b=>by
  rw[←me];exact (jF Spec.map (lP (mV (eA g0 b)))).trans (qU _)
 have l:Spec.map (jI toK)≫d=Spec.map (jI (a9.{u} g0 false p hp).toRingHom)≫aB.{u} g0 false:=by
  have e:=AlgebraicGeometry.Proj.SpecMap_awayMap_awayι (a5.{u} g0) (a6 g0 false) m5 (a6 g0 true) rfl
  have o:Spec.map (jI (a9.{u} g0 false p hp).toRingHom)=
   Spec.map (jI toK)≫Spec.map (jI (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 true)
     rfl))≫Spec.map (jI (ap.{u} g0 false)):=by
   rw[←hL,←me,←me];rfl
  dsimp only[aB,d];rw[o,km,km,←km (Spec.map (jI (ap.{u} g0 false))),z false,Category.id_comp,e]
 have j:Spec.map (jI toK)≫d=
  Spec.map (jI (a9.{u} g0 true (p.1/p.2,p.2⁻¹) (mC rfl▸i)).toRingHom)≫aB.{u} g0 true:=by
  have e:=AlgebraicGeometry.Proj.SpecMap_awayMap_awayι (a5.{u} g0) (a6 g0 true) m5 (a6 g0 false) (lw
    (ah.{u} g0 false) (ah.{u} g0 true))
  have o:Spec.map (jI (a9.{u} g0 true (p.1/p.2,p.2⁻¹) (mC rfl▸i)).toRingHom)=
   Spec.map (jI toK)≫Spec.map (jI (HomogeneousLocalization.awayMap (a5.{u} g0) (a6 g0 false) (lw (
     ah.{u} g0 false) (ah.{u} g0 true))))≫Spec.map (jI (ap.{u} g0 true)):=by
   rw[←hR,←me,←me];rfl
  dsimp only[aB,d];rw[o,km,km,←km (Spec.map (jI (ap.{u} g0 true))),z true,Category.id_comp,e]
 exact l.symm.trans j
private lemma d6 (b:Bool) (p:ℂ × ℂ)
 (hp:if b then p.2=4*p.1^3 - g0*p.1*p.2^2
  else p.2^2=4*p.1^3 - g0*p.1):
 pointOf (aA.{u} g0 b p hp)∈cH.{u} g0 b:=by
 rw[←ce]
 have d:pointOf (aA.{u} g0 b p hp)=
  (aB.{u} g0 b).base ((Spec.map (jI (a9.{u} g0 b p hp).toRingHom)).base basePoint.{u}):=
  Scheme.Hom.comp_apply _ _ _
 rw[d];exact⟨_,rfl⟩
private lemma g9 (b:Bool) (e d:ℂ × ℂ)
 (i:if b then e.2=4*e.1^3 - g0*e.1*e.2^2
  else e.2^2=4*e.1^3 - g0*e.1)
 (h:if b then d.2=4*d.1^3 - g0*d.1*d.2^2
  else d.2^2=4*d.1^3 - g0*d.1)
 (j:aA.{u} g0 b e i=aA.{u} g0 b d h):
 e=d:=by
 have hm:=(cancel_mono (aB.{u} g0 b)).mp (jF Subtype.val j)
 have hh:=jF CommRingCat.Hom.hom (Spec.map_injective hm)
 exact mW
  (by
    have h0:(⟨e.1⟩:jC ℂ)=⟨d.1⟩:=(aeval_X _ 0).symm.trans ((kS hh (az.{u} g0 b (X 0)):a9.{u} g0 b e i
     _ =a9.{u} g0 b d h _).trans (aeval_X _ 0));exact jF ULift.down h0)
  (by
    have h0:(⟨e.2⟩:jC ℂ)=⟨d.2⟩:=(aeval_X _ 1).symm.trans ((kS hh (az.{u} g0 b (X 1)):a9.{u} g0 b e i
     _ =a9.{u} g0 b d h _).trans (aeval_X _ 1));exact jF ULift.down h0)
private lemma cu:
 pointOf (aA.{u} g0 true (0,0) (by simp))∉cH.{u} g0 false:=by
 intro e
 have d:aB.{u} g0 true ⁻¹ᵁ cH.{u} g0 false=PrimeSpectrum.basicOpen (az.{u} g0 true (X 1)):=by
  dsimp only[aB,cH]
  change Spec.map _ ⁻¹ᵁ (AlgebraicGeometry.Proj.awayι (a5.{u} g0) (ah.{u} g0 true)
   (a6 g0 true) m5 ⁻¹ᵁ
   AlgebraicGeometry.Proj.basicOpen (a5.{u} g0) (ah.{u} g0 false))=_
  rw[AlgebraicGeometry.Proj.awayι_preimage_basicOpen (a5.{u} g0)
   (a6 g0 true) m5 (a6 g0 false) m5]
  have he:bC.{u} g0 true (HomogeneousLocalization.Away.isLocalizationElem (𝒜:=a5.{u} g0) (a6 g0
    true) (a6 g0 false))=az.{u} g0 true (X 1):=by
   dsimp only[HomogeneousLocalization.Away.isLocalizationElem,HomogeneousLocalization.Away.mk]
   rw[bH];change bt.{u} g0 true (ah.{u} g0 false^1)=_;rw[pow_one];exact (cG g0 true 2).trans (e8 _ _
     _)
  ext q;change bC.{u} g0 true _ ∉q.asIdeal↔az.{u} g0 true (X 1)∉q.asIdeal;rw[he]
 have h1:(Spec.map (jI (a9.{u} g0 true (0,0) (by simp)).toRingHom)).base
  basePoint.{u}∈aB.{u} g0 true ⁻¹ᵁ cH.{u} g0 false:=e
 rw[d] at h1
 have h2:az.{u} g0 true (X 1)∉
  Ideal.comap _ basePoint.{u}.asIdeal:=h1
 apply h2;rw[Ideal.mem_comap]
 have h0:a9.{u} g0 true (0,0) (by
   simp) (az.{u} g0 true (X 1))=0:=l4 _ _ (by
    change (aeval (![(⟨(0:ℂ)⟩:jC ℂ),⟨0⟩]) (X (1:Fin 2))).down=0;simp)
 change a9.{u} g0 true (0,0) (by simp) (az.{u} g0 true (X 1))∈(⊥:Ideal (jC ℂ))
 rw[h0];exact Submodule.zero_mem ⊥
private def cb:
 Option {p:ℂ × ℂ//p.2^2=4*p.1^3 - g0*p.1}≃
  mF (ar.{u} g0):=by
 let d:Option {p:ℂ × ℂ//p.2^2=4*p.1^3 - g0*p.1}→ mF (ar.{u} g0)
  | none=>aA.{u} g0 true (0,0) (by simp)
  | some p=>aA.{u} g0 false p.1 p.2
 have j:kT d:=by
  rintro (_ | p₁) (_ | p₂) h
  · rfl
  · exfalso;exact cu g0
     (by change pointOf (d none)∈_;rw[h];exact d6 g0 false p₂.1 p₂.2)
  · exfalso;exact cu g0
     (by change pointOf (d none)∈_;rw[←h];exact d6 g0 false p₁.1 p₁.2)
  · exact jF some (jP (g9 g0 false p₁.1 p₂.1 p₁.2 p₂.2 h))
 have e:kC d:=fun y=>by
  rcases f4 g0 (pointOf y) with o | ht
  · obtain⟨p,hp,rfl⟩:=eI g0 false y o
    exact⟨some ⟨p,hp⟩,rfl⟩
  · obtain⟨⟨u,v⟩,hp,rfl⟩:=eI g0 true y ht
    rw[mC rfl] at hp
    by_cases hv:v=0
    · have l:u=0:=eq_zero_of_pow_eq_zero (n:=3) (k1 (by
       norm_num:(4:ℂ)≠0)
       (by rw[hv] at hp;linear_combination -hp))
      refine⟨none, ?_⟩
      dsimp only[d];congr 1;exact mW l.symm hv.symm
    · have i:(v⁻¹)^2=4*(u/v)^3 - g0*(u/v):=by
       field_simp[hv];linear_combination hp
      refine⟨some ⟨(u/v,v⁻¹),i⟩, ?_⟩
      dsimp only[d];rw[dW g0 (u/v,v⁻¹) i (pJ hv)];congr 1;exact mW (by field_simp[hv]) (inv_inv v)
 exact Equiv.ofBijective d ⟨j,e⟩
private abbrev bE (d:Fin 3→Bool):Type u:=
 (aq.{u} g0 (d 0) ⊗[jC ℂ] aq.{u} g0 (d 1)) ⊗[jC ℂ]
  aq.{u} g0 (d 2)
private def eN {A B C D S:Scheme.{u}}
 {a:A⟶S} {b:B⟶S} {c:C⟶S} {d:D⟶S}
 (i:A⟶C) (j:B⟶D) (ha:a=i≫c) (hb:b=j≫d):
 Limits.pullback a b⟶Limits.pullback c d:=
 Limits.pullback.lift (kz a b≫i) (lQ a b≫j)
  (by rw[km,←ha,km,←hb,nz])
private instance pbLift_isOpenImm {A B C D S:Scheme.{u}}
 {a:A⟶S} {b:B⟶S} {c:C⟶S} {d:D⟶S}
 (i:A⟶C) (j:B⟶D) [IsOpenImmersion i] [IsOpenImmersion j]
 (ha:a=i≫c) (hb:b=j≫d):
 IsOpenImmersion (eN i j ha hb):=by
 let h:Limits.pullback a b⟶Limits.pullback c b:=Limits.pullback.lift (kz a b≫i) (lQ a b)
   (by rw[km,←ha,nz])
 let e:Limits.pullback c b⟶Limits.pullback c d:=Limits.pullback.lift (kz c b) (lQ c b≫j)
   (by rw[km,←hb,nz])
 have o:IsPullback h (kz a b) (kz c b) i:=IsPullback.of_right
   (by dsimp only[h];rw[kZ,←ha];exact (IsPullback.of_hasPullback a b).flip)
   (ls _ _ _) (IsPullback.of_hasPullback c b).flip
 have l:IsPullback e (lQ c b) (lQ c d) j:=IsPullback.of_right
   (by dsimp only[e];rw[ls,←hb];exact IsPullback.of_hasPullback c b)
   (kZ _ _ _) (IsPullback.of_hasPullback c d)
 have z:IsOpenImmersion h:=MorphismProperty.of_isPullback o.flip inferInstance
 have t:IsOpenImmersion e:=MorphismProperty.of_isPullback l.flip inferInstance
 have ab:eN i j ha hb=h≫e:=by
  apply nI<;>simp only[eN,h,e,km,ls,kZ,Limits.pullback.lift_snd_assoc]
 rw[ab];exact lh @IsOpenImmersion _ _ z t
private def c9 (d:Fin 3→Bool):
 Spec (kq
  (aq.{u} g0 (d 0) ⊗[jC ℂ] aq.{u} g0 (d 1)))⟶db.{u} g0:=
 (pullbackSpecIso (jC ℂ) (aq.{u} g0 (d 0)) (aq.{u} g0 (d 1))).inv≫
  eN (aB.{u} g0 (d 0)) (aB.{u} g0 (d 1))
   (aU g0 (d 0)).symm (aU g0 (d 1)).symm
private lemma gA (d:Fin 3→Bool):
 c9.{u} g0 d≫ba.{u} g0=Spec.map (jI (k5 (jC ℂ) _)):=by
 have hl:eN (aB.{u} g0 (d 0)) (aB.{u} g0 (d 1))
  (aU g0 (d 0)).symm (aU g0 (d 1)).symm≫ba.{u} g0=
  kz _ _ ≫Spec.map (jI (k5 (jC ℂ) (aq.{u} g0 (d 0)))):=
  (l2 _ _ _ _).trans
   (by rw[km,aU g0 (d 0)];rfl)
 exact (km _ _ _).trans ((jF _ hl).trans
  ((pullbackSpecIso_inv_fst_assoc (jC ℂ) (aq.{u} g0 (d 0))
   (aq.{u} g0 (d 1)) _).trans (me _ _).symm))
private def bv (d:Fin 3→Bool):
 Spec (kq (bE.{u} g0 d))⟶a8.{u} g0:=
 (pullbackSpecIso (jC ℂ) _ (aq.{u} g0 (d 2))).inv≫eN (c9.{u} g0 d) (aB.{u} g0 (d 2))
   (gA g0 d).symm (aU g0 (d 2)).symm
private instance prodChart01_isOpenImmersion (d:Fin 3→Bool):
 IsOpenImmersion (c9.{u} g0 d):=
 lh @IsOpenImmersion _ _ inferInstance (pbLift_isOpenImm _ _ _ _)
private instance prodChartImm_isOpenImmersion (d:Fin 3→Bool):
 IsOpenImmersion (bv.{u} g0 d):=
 lh @IsOpenImmersion _ _ inferInstance (pbLift_isOpenImm _ _ _ _)
private def a3 (d:Fin 3→Bool):(a8.{u} g0).Opens:=(bv.{u} g0 d).opensRange
private lemma cA (d:Fin 3→Bool):
 IsAffineOpen (a3.{u} g0 d):=
 isAffineOpen_opensRange (bv.{u} g0 d)
private lemma ju {R A B:Type u} [CommRing R] [CommRing A] [CommRing B]
 [Algebra R A] [Algebra R B] {C D:Scheme.{u}}
 {c:C⟶Spec (kq R)} {d:D⟶Spec (kq R)}
 {f:A ⊗[R] B→+*jC ℂ} (i:Spec (kq A)⟶C)
 (j:Spec (kq B)⟶D)
 (ha:Spec.map (jI (k5 R A))=i≫c)
 (hb:Spec.map (jI (k5 R B))=j≫d):
 Spec.map (jI f)≫((pullbackSpecIso R A B).inv≫eN i j ha hb)≫kz c d=
 Spec.map (jI (f.comp Algebra.TensorProduct.includeLeftRingHom))≫i:=by
 rw[km,show eN i j ha hb≫_ =_ from ls _ _ _,pullbackSpecIso_inv_fst_assoc,←km,←me];rfl
private lemma jv {R A B:Type u} [CommRing R] [CommRing A] [CommRing B]
 [Algebra R A] [Algebra R B] {C D:Scheme.{u}}
 {c:C⟶Spec (kq R)} {d:D⟶Spec (kq R)}
 {f:A ⊗[R] B→+*jC ℂ} (i:Spec (kq A)⟶C)
 (j:Spec (kq B)⟶D)
 (ha:Spec.map (jI (k5 R A))=i≫c)
 (hb:Spec.map (jI (k5 R B))=j≫d):
 Spec.map (jI f)≫((pullbackSpecIso R A B).inv≫eN i j ha hb)≫lQ c d=
 Spec.map (jI
  (f.comp (Algebra.TensorProduct.includeRight (R:=R)).toRingHom))≫j:=by
 rw[km,show eN i j ha hb≫_ =_ from kZ _ _ _,pullbackSpecIso_inv_snd_assoc,←km,←me];rfl
private lemma cc (d:Fin 3→Bool) (p:Fin 3→ℂ × ℂ)
 (hp:∀j,if d j then (p j).2=4*(p j).1^3 - g0*(p j).1*(p j).2^2
  else (p j).2^2=4*(p j).1^3 - g0*(p j).1):
 let y:mF (cl.{u} g0):=(bf.{u} g0).symm fun j=>aA.{u} g0 (d j) (p j) (hp j)
 let φ:∀j,aq.{u} g0 (d j) →ₐ[jC ℂ] jC ℂ:=fun j=>Ideal.Quotient.liftₐ (lC {aF.{u} g0 (d j)})
   (aeval ![(⟨(p j).1⟩:jC ℂ),⟨(p j).2⟩]) fun r hr=>by
    obtain⟨q,rfl⟩:=lI.mp hr;have h:=hp j
    rw[kk,show aeval (![(⟨(p j).1⟩:jC ℂ),⟨(p j).2⟩])
     (aF.{u} g0 (d j))=0 from by
     cases hb:d j
     · rw[hb,lF m3] at h
       simp only[aF,kl,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
       apply l4 _ _;change (p j).2^2 - 4*(p j).1^3+g0*(p j).1=0;linear_combination h
     · rw[hb,mC rfl] at h
       simp only[aF,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
       apply l4 _ _;change (p j).2 - 4*(p j).1^3+g0*(p j).1*(p j).2^2=0;linear_combination h,nG]
 let Φ:bE.{u} g0 d →ₐ[jC ℂ] jC ℂ:=mh
   (mh (φ 0) (φ 1) fun _ _=>l9 _ _)
   (φ 2) fun _ _=>l9 _ _
 pointOf y∈a3.{u} g0 d∧∀f:Γ(a8.{u} g0,a3.{u} g0 d),evalRegular (a3.{u} g0 d) f y=
    (Φ ((lX (kq (bE.{u} g0 d))).hom.hom
     ((IsOpenImmersion.ΓIsoTop (bv.{u} g0 d)).inv.hom f))).down:=by
 intro y φ Φ
 have ak:Spec.map (jI Φ.toRingHom)≫bv.{u} g0 d=y.1:=by
  let i:=mh (φ 0) (φ 1) fun _ _=>l9 _ _
  have bp:Spec.map (jI i.toRingHom)≫c9.{u} g0 d≫kz (ar.{u} g0) (ar.{u} g0)=
   (aA.{u} g0 (d 0) (p 0) (hp 0)).1:=
   (ju _ _ _ _).trans (jF (fun k=>Spec.map k≫aB.{u} g0 (d 0))
    (lP (mV fun x=>by
     change φ 0 x*(φ 1) 1=a9.{u} g0 (d 0) (p 0) (hp 0) x;rw[mL,lY];rfl)))
  have bc:Spec.map (jI i.toRingHom)≫c9.{u} g0 d≫lQ (ar.{u} g0) (ar.{u} g0)=
   (aA.{u} g0 (d 1) (p 1) (hp 1)).1:=
   (jv _ _ _ _).trans (jF (fun k=>Spec.map k≫aB.{u} g0 (d 1))
    (lP (mV fun x=>by
     change (φ 0) 1*φ 1 x=a9.{u} g0 (d 1) (p 1) (hp 1) x;rw[mL,la];rfl)))
  have a2:(Spec.map (jI Φ.toRingHom)≫bv.{u} g0 d)≫kz (ba.{u} g0) (ar.{u} g0)=
   Spec.map (jI i.toRingHom)≫c9.{u} g0 d:=
   (km _ _ _).trans ((ju _ _ _ _).trans
    (jF (fun k=>Spec.map k≫c9.{u} g0 d)
     (lP (mV fun x=>by
      change i x*(φ 2) 1=i x;rw[mL,lY]))))
  have b2:(Spec.map (jI Φ.toRingHom)≫bv.{u} g0 d)≫lQ (ba.{u} g0) (ar.{u} g0)=
   (aA.{u} g0 (d 2) (p 2) (hp 2)).1:=
   (km _ _ _).trans ((jv _ _ _ _).trans
    (jF (fun k=>Spec.map k≫aB.{u} g0 (d 2))
     (lP (mV fun x=>by
      change i 1*φ 2 x=a9.{u} g0 (d 2) (p 2) (hp 2) x;rw[mL,la];rfl))))
  have b1:(y.1≫kz (ba.{u} g0) (ar.{u} g0))≫kz (ar.{u} g0) (ar.{u} g0)=
   (aA.{u} g0 (d 0) (p 0) (hp 0)).1:=by
   rw[show y.1≫_ =_ from ls _ _ _];exact ls _ _ _
  have bq:(y.1≫kz (ba.{u} g0) (ar.{u} g0))≫lQ (ar.{u} g0) (ar.{u} g0)=
   (aA.{u} g0 (d 1) (p 1) (hp 1)).1:=by
   rw[show y.1≫_ =_ from ls _ _ _];exact kZ _ _ _
  have y2:y.1≫lQ (ba.{u} g0) (ar.{u} g0)=(aA.{u} g0 (d 2) (p 2) (hp 2)).1:=kZ _ _ _
  refine nI (nI ?_ ?_) (b2.trans y2.symm)
  · exact (CategoryTheory.eq_whisker a2 _).trans
     ((km _ _ _).trans (bp.trans b1.symm))
  · exact (CategoryTheory.eq_whisker a2 _).trans
     ((km _ _ _).trans (bc.trans bq.symm))
 have l:pointOf y∈a3.{u} g0 d:=by
  dsimp only[pointOf,a3];rw[←ak];exact⟨_,rfl⟩
 refine⟨l,fun f=> ?_⟩
 unfold evalRegular;rw[kf l];congr 1;let s:=Spec.map (jI Φ.toRingHom);let ι:=bv.{u} g0 d
 let W:=a3.{u} g0 d
 let t:Γ(Spec (kq (bE.{u} g0 d)),⊤):=(IsOpenImmersion.ΓIsoTop ι).inv.hom f
 have htop_ι:(⊤:(Spec (kq (bE.{u} g0 d))).Opens)≤ι ⁻¹ᵁ W:=fun z _=>⟨z,rfl⟩
 have o:(⊤:baseSpec.{u}.Opens)≤y.1 ⁻¹ᵁ W:=fun z _=>by
  change y.1.base z∈W;rw[cw.elim z];exact l
 have a1:t=((Spec (kq (bE.{u} g0 d))).presheaf.map
  (homOfLE htop_ι).op).hom ((ι.app W).hom f):=by
  have ch:(IsOpenImmersion.ΓIsoTop ι).inv=ι.appLE W ⊤ htop_ι:=by
   exact gF ι
  change (IsOpenImmersion.ΓIsoTop ι).inv.hom f=_;rw[ch,Scheme.Hom.appLE.eq_1];rfl
 have e:=kS (jF CommRingCat.Hom.hom
  (Scheme.Hom.congr_app ak.symm W)) f
 have bZ:(s.app ⊤).hom t=(baseSpec.{u}.presheaf.map (homOfLE o).op).hom ((y.1.app W).hom f):=by
  rw[a1]
  have ac:=kS (jF CommRingCat.Hom.hom
   (s.naturality (homOfLE htop_ι).op)) ((ι.app W).hom f)
  simp only[qz] at ac e;rw[ac,e]
  simp only[Scheme.Hom.comp_app,←qz
   (baseSpec.{u}.presheaf.map _) (baseSpec.{u}.presheaf.map _),←Functor.map_comp]
  rfl
 rw[←bZ]
 exact kS (jF CommRingCat.Hom.hom
  (Scheme.ΓSpecIso_naturality (jI Φ.toRingHom))) t
private def fw (d:Fin 3→Bool) (a:bE.{u} g0 d):
 Γ(a8.{u} g0,a3.{u} g0 d):=
 (IsOpenImmersion.ΓIsoTop (bv.{u} g0 d)).hom.hom
  ((lX (kq (bE.{u} g0 d))).inv.hom a)
private lemma fV (d:Fin 3→Bool) (a:bE.{u} g0 d):
 (lX (kq (bE.{u} g0 d))).hom.hom
  ((IsOpenImmersion.ΓIsoTop (bv.{u} g0 d)).inv.hom
   (fw.{u} g0 d a))=a:=by
 dsimp only[fw]
 have h1:=kS (jF CommRingCat.Hom.hom
  (IsOpenImmersion.ΓIsoTop (bv.{u} g0 d)).hom_inv_id)
  ((lX (kq (bE.{u} g0 d))).inv.hom a)
 simp only[qz,CommRingCat.id_apply] at h1;rw[h1]
 exact kS (jF CommRingCat.Hom.hom (lX (kq (bE.{u} g0 d))).inv_hom_id) a
private def ja (d:Fin 3→Bool) (j:Fin 3) (k:Fin 2):
 bE.{u} g0 d:=
 match j with
 | 0=>(az.{u} g0 (d 0) (X k) ⊗ₜ[jC ℂ] 1) ⊗ₜ[jC ℂ] 1
 | 1=>(1 ⊗ₜ[jC ℂ] az.{u} g0 (d 1) (X k)) ⊗ₜ[jC ℂ] 1
 | 2=>1 ⊗ₜ[jC ℂ] az.{u} g0 (d 2) (X k)
end EllipticScheme
end P4B
section PGlue
open AlgebraicGeometry CategoryTheory ContDiff Manifold Topology TopologicalSpace
open scoped TensorProduct
open OMA.S_mo_386664 MvPolynomial
private def j3 (d:Fin 3→Bool)
 (f:↑((a8.{u} ad).presheaf.obj (Opposite.op (a3.{u} ad d)))):
 bE.{u} ad d:=
 (lX (kq (bE.{u} ad d))).hom.hom
  ((IsOpenImmersion.ΓIsoTop (bv.{u} ad d)).inv.hom f)
private abbrev co (d:ℕ) (T:Type) [TopologicalSpace T]
 [ChartedSpace (j8 d) T]:ChartedSpace (j8 d) (jC T) where
 atlas:={e | ∃c∈atlas (j8 d) T,e=ku c}
 chartAt x:=ku (chartAt (j8 d) x.down)
 mem_chart_source x:=⟨trivial,mem_chart_source _ x.down⟩
 chart_mem_atlas x:=⟨_,chart_mem_atlas _ x.down,rfl⟩
private lemma eO (d:ℕ) (T:Type) [TopologicalSpace T]
 [ChartedSpace (j8 d) T] [IsManifold (j9 d) ω T]:
 let _:=co.{u} d T
 IsManifold (j9 d) ω (jC T):=by
 let _:=co.{u} d T
 have _ :HasGroupoid (jC T) (contDiffGroupoid ω (j9 d)):=⟨by
   rintro _ _ ⟨c₁,h₁,rfl⟩ ⟨c₂,h₂,rfl⟩
   have h:=StructureGroupoid.compatible (contDiffGroupoid ω (j9 d)) h₁ h₂
   have e:(ku c₁).symm.trans
    (ku c₂)=c₁.symm.trans c₂:=
    OpenPartialHomeomorph.ext _ _ (fun _=>rfl) (fun _=>rfl) (Set.ext fun z=>⟨fun⟨h1,h2⟩=>⟨by
      simpa using h1,h2.2⟩,
      fun⟨h1,h2⟩=>⟨by simpa using h1,trivial,h2⟩⟩)
   rwa [e]⟩
 exact⟨⟩
private lemma d3 (d:ℕ) (T:Type) [TopologicalSpace T]
 [ChartedSpace (j8 d) T]:
 let _:=co.{u} d T
 ContMDiff (j9 d) (j9 d) ω (ULift.down:jC T→T):=by
 let _ :ChartedSpace (j8 d) (jC T):=co.{u} d T;intro _ x;rw[nU]
 refine⟨qZ.continuousAt,(qa.congr_of_eventuallyEq ?_).contDiffWithinAt⟩
 filter_upwards [(m7 (j8 d) x.down).open_target.mem_nhds
  (nJ (j8 d) x.down)] with z hz
 exact (m7 (j8 d) x.down).right_inv hz
private lemma fx (d:ℕ) (T:Type) [TopologicalSpace T]
 [ChartedSpace (j8 d) T]:
 let _:=co.{u} d T
 ContMDiff (j9 d) (j9 d) ω (oY:T→jC T):=by
 let _ :ChartedSpace (j8 d) (jC T):=co.{u} d T;intro _ x;rw[nU]
 refine⟨continuous_uliftUp.continuousAt,(qa.congr_of_eventuallyEq ?_).contDiffWithinAt⟩
 filter_upwards [(m7 (j8 d) x).open_target.mem_nhds
  (nJ (j8 d) x)] with z hz
 exact (m7 (j8 d) x).right_inv hz
private lemma gS {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
 [T2Space B] [SecondCountableTopology B] (h:A≃ₜ B):
 T2Space A∧SecondCountableTopology A:=
 ⟨⟨fun _ _ d=>separated_by_continuous h.continuous (h.injective.ne d)⟩,
  h.isInducing.secondCountableTopology⟩
private lemma jq (z:ℂ) (d:ℤ × ℤ):av (z+aj d)↔av z:=⟨fun⟨v,h⟩=>⟨v - d,by
  simp only[aj,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,mul_sub] at h ⊢;linear_combination h⟩,
  fun⟨v,h⟩=>⟨v+d,by
    simp only[aj,Prod.fst_add,Prod.snd_add,Int.cast_add,pO] at h ⊢;linear_combination h⟩⟩
private lemma dK (z:ℂ) (d:ℤ × ℤ):av (z - aj d)↔av z:=by
 have:=jq z (-d)
 rwa [show aj (-d)= -aj d by simp[aj,mul_neg];ring,←mc] at this
private def gq (b:Bool):Set ℂ:=if b then {z | av z∨d4 z≠0} else {z | ¬av z}
private def aO (b:Bool) (z:ℂ):ℂ × ℂ:=if b then (aP z,b4 z) else (wp z,d4 z)
private lemma eB (b:Bool):
 IsOpen (gq b)∧
 j7 (fun z=>(aO b z).1) (gq b)∧
 j7 (fun z=>(aO b z).2) (gq b)∧
 (∀z∈gq b,if b then (aO b z).2=4*(aO b z).1^3 - ad*(aO b z).1*(aO b z).2^2
  else (aO b z).2^2=4*(aO b z).1^3 - ad*(aO b z).1):=by
 cases b
 · simp only[gq,aO]
   exact⟨bJ.isOpen_compl,fun z hz=>(aN hz).differentiableAt.differentiableWithinAt,
    fun z hz=>(aT hz).differentiableWithinAt,fun z hz=>ft hz⟩
 · obtain⟨⟨δ,hδ,a1,ak,_,hnz,_⟩,_⟩:=cU
   have o:∀z (d:ℤ × ℤ),aP (z - aj d)=aP z:=fun z d=>by
    by_cases hz:av z
    · simp[aP,hz,(dK z d).mpr hz]
    · have t:¬av (z - aj d):=mt (dK z d).mp hz
      have ac:=a4 t d;have j:=aQ (z - aj d) d;rw[ns] at ac j;simp[aP,hz,t,ac,j]
   have l:∀z (d:ℤ × ℤ),b4 (z - aj d)=b4 z:=fun z d=>by
    by_cases hz:av z
    · simp[b4,hz,(dK z d).mpr hz]
    · have t:¬av (z - aj d):=mt (dK z d).mp hz
      have j:=aQ (z - aj d) d;rw[ns] at j;simp[b4,hz,t,j]
   have i:∀e∈gq true,∃r>(0:ℝ),jE e r⊆gq true∧j7 (aP) (jE e r)∧j7 (b4) (jE e r):=by
    rintro e (⟨d,rfl⟩ | hnz₀)
    · refine⟨δ,hδ,fun z hz=> ?_, ?_, ?_⟩
      · have ab:z - aj d∈jE (0:ℂ) δ:=by simpa[mem_ball,dist_eq_norm] using hz
        by_cases he:z=aj d
        · exact Or.inl ⟨d,he.symm⟩
        · right;have:=(hnz _ ab (lo.mpr he)).2
          rwa [←aQ (z - aj d) d,ns] at this
      · exact (a1.comp (mY.sub (oj _)).differentiableOn
         fun z hz=>by simpa[mem_ball,dist_eq_norm] using hz).congr fun z _=>(o z d).symm
      · exact (ak.comp (mY.sub (oj _)).differentiableOn
         fun z hz=>by simpa[mem_ball,dist_eq_norm] using hz).congr fun z _=>(l z d).symm
    · by_cases hl:av e
      · obtain⟨d,rfl⟩:=hl
        refine⟨δ,hδ,fun z hz=> ?_, ?_, ?_⟩
        · have ab:z - aj d∈jE (0:ℂ) δ:=by simpa[mem_ball,dist_eq_norm] using hz
          by_cases he:z=aj d
          · exact Or.inl ⟨d,he.symm⟩
          · right;have:=(hnz _ ab (lo.mpr he)).2
            rwa [←aQ (z - aj d) d,ns] at this
        · exact (a1.comp (mY.sub (oj _)).differentiableOn
           fun z hz=>by simpa[mem_ball,dist_eq_norm] using hz).congr fun z _=>(o z d).symm
        · exact (ak.comp (mY.sub (oj _)).differentiableOn
           fun z hz=>by simpa[mem_ball,dist_eq_norm] using hz).congr fun z _=>(l z d).symm
      · obtain⟨r,hr,h⟩:=jM.mp (kI
         (bJ.isOpen_compl.mem_nhds hl) ((aT hl).continuousAt.eventually_ne hnz₀))
        refine⟨r,hr,fun z hz=>Or.inr (h hz).2, ?_, ?_⟩
        · exact (DifferentiableOn.div
           (fun z hz=>(aN (h hz).1).differentiableAt.differentiableWithinAt)
           (fun z hz=>(aT (h hz).1).differentiableWithinAt)
           fun z hz=>(h hz).2).congr fun z hz=>lF (h hz).1
        · exact (DifferentiableOn.inv
           (fun z hz=>(aT (h hz).1).differentiableWithinAt)
           fun z hz=>(h hz).2).congr fun z hz=>lF (h hz).1
   refine⟨jW.mpr fun z hz=>let ⟨r,hr,hs,_,_⟩:=i z hz;⟨r,hr,hs⟩,fun z hz=>let ⟨r,hr,_,h1,_⟩:=i z hz
     (h1.differentiableAt (se (jB hr))).differentiableWithinAt,
    fun z hz=>let ⟨r,hr,_,_,h2⟩:=i z hz
     (h2.differentiableAt (se (jB hr))).differentiableWithinAt,
    fun z hz=> ?_⟩
   simp only[aO,↓reduceIte]
   by_cases hl:av z
   · simp[aP,b4,hl]
   · have hy:d4 z≠0:=hz.resolve_left hl
     simp only[aP,b4,lF hl];have ho:=ft hl;field_simp[hy];linear_combination ho
private lemma fO (bq:‖(0:ℂ)‖<1):
 let _:=(aC ag ai) bq;let _:=co.{u} 3 (Quotient ((au ag) 0))
 IsComplexAnalytification 3 (jC (Quotient ((au ag) 0))) (cl.{u} ad):=by
 let _:=(aC ag ai) bq;let T0:=jC (Quotient ((au ag) 0))
 let _ :ChartedSpace (j8 3) T0:=co.{u} 3 (Quotient ((au ag) 0))
 let q0:j8 3→T0:=fun z=>⟨nx ((au ag) 0) z⟩
 have eb:∀bc b1:j8 3,@Setoid.r _ ((au ag) 0) bc b1↔∀j:Fin 3,av (bc j - b1 j):=fun bc b1=>by
  have eM:∀(b:Fin 3→ℤ) (j:Fin 3),(∑ k:Fin 3,bM 0 j k*(b k:ℂ))=jA*(b j:ℂ):=fun b j=>by
   simp[bM,ite_mul,sum_ite_eq]
  constructor
  · rintro⟨⟨a,b⟩,rfl⟩ j
    refine⟨(-a j, -b j), ?_⟩
    change (-(a j):ℤ)+jA*(-(b j):ℤ)=bc j - (bc j+((a j:ℂ)+∑ k:Fin 3,bM 0 j k*(b k:ℂ)))
    rw[eM];push_cast;ring
  · intro h;choose v hv using h
    refine⟨(fun j=> -(v j).1,fun j=> -(v j).2), ?_⟩
    ext j;have hj:((v j).1:ℂ)+jA*((v j).2:ℂ)=bc j - b1 j:=hv j
    have eR:(bc+mn 2 fun i=>((-(v i).1:ℤ):ℂ)+∑ k:Fin 3,bM 0 i k*((-(v k).2:ℤ):ℂ)) j=
     bc j+(-((v j).1:ℂ)+jA* -((v j).2:ℂ)):=by
     change bc j+(((-(v j).1:ℤ):ℂ)+∑ k:Fin 3,bM 0 j k*((-(v k).2:ℤ):ℂ))=_
     rw[eM (fun k=> -(v k).2) j,oA,oA]
    change b1 j=bc j+(((-(v j).1:ℤ):ℂ)+∑ k:Fin 3,bM 0 j k*((-(v k).2:ℤ):ℂ));change bc j+(((-(v
      j).1:ℤ):ℂ)+∑ k:Fin 3,bM 0 j k*((-(v k).2:ℤ):ℂ))=_ at eR;rw[eR];linear_combination hj
 let hh:j8 3→ mF (cl.{u} ad):=fun z=>(bf.{u} ad).symm fun j=>(cb.{u} ad) (aL (z j))
 let d2:T0→ mF (cl.{u} ad):=fun x=>
  Quotient.lift hh (fun bc b1 hr=>jF (bf.{u} ad).symm (funext fun j=>
   jF (cb.{u} ad) ((ei _ _).mpr ((eb bc b1).mp hr j)))) x.down
 have ht:kT d2:=by
  rintro⟨hg⟩ ⟨x₂⟩ h;congr 1
  induction hg using Quotient.inductionOn with | h bc=>
  induction x₂ using Quotient.inductionOn with | h b1=>
  refine nH ((eb bc b1).mpr fun j=>(ei _ _).mp ?_)
  exact (cb.{u} ad).injective (congrFun ((bf.{u} ad).symm.injective h) j)
 have fa:kC d2:=fun y=>by
  choose z hz using fun j:Fin 3=>ff ((cb.{u} ad).symm ((bf.{u} ad) y j))
  refine⟨q0 (mn 2 z), ?_⟩
  change (bf.{u} ad).symm (fun j=>(cb.{u} ad) (aL (z j)))=y
  simp_rw[hz,Equiv.apply_symm_apply];exact (bf.{u} ad).symm_apply_apply y
 let α:T0≃ mF (cl.{u} ad):=Equiv.ofBijective d2 ⟨ht,fa⟩;have hα:∀z:j8 3,α (q0 z)=hh z:=fun _=>rfl
 let a1:(Fin 3→Bool)→Set (j8 3):=fun l=>{z | ∀j,z j∈gq (l j)}
 have bp:∀l,IsOpen (a1 l):=fun l=>by
  have :a1 l=⋂ j:Fin 3,(mz j) ⁻¹' gq (l j):=by ext z;simp[a1]
  rw[this];exact isOpen_iInter_of_finite fun j=>(eB (l j)).1.preimage (mz j).continuous
 have cT:∀l (z:j8 3) (hz:z∈a1 l) (j:Fin 3),(cb.{u} ad) (aL (z j))=(aA.{u} ad) (l j) (aO (l j) (z j))
    ((eB (l j)).2.2.2 (z j) (hz j)):=by
  intro l z hz j
  have h1:∀(b:Bool) (dP:z j∈gq b)
   (ev:if b then (aO b (z j)).2=4*(aO b (z j)).1^3 -
     ad*(aO b (z j)).1*(aO b (z j)).2^2
   else (aO b (z j)).2^2=4*(aO b (z j)).1^3 - ad*(aO b (z j)).1),
   (cb.{u} ad) (aL (z j))=(aA.{u} ad) b (aO b (z j)) ev:=by
   rintro (_ | _) dP ev
   · simp only[gq,aO] at dP ⊢
     simp only[aL,pP dP];rfl
   · simp only[gq,aO,↓reduceIte] at dP ⊢
     by_cases hl:av (z j)
     · simp only[aL,kf hl,aP,b4,mC hl];rfl
     · have hy:d4 (z j)≠0:=dP.resolve_left hl
       simp only[aL,pP hl,aP,b4,lF hl];exact dW.{u} ad (wp (z j),d4 (z j)) (ft hl) hy
  exact h1 (l j) (hz j) _
 have ac:∀l,(∀z∈a1 l,pointOf (α (q0 z))∈(a3.{u} ad) l)∧∀f:Γ((a8.{u} ad),(a3.{u} ad) l),
   ContDiffOn ℂ ω (fun z=>evalRegular ((a3.{u} ad) l) f (α (q0 z))) (a1 l):=by
  intro l;have ct:=fun j=>eB (l j)
  have c2:∀z (hz:z∈a1 l),α (q0 z)=(bf.{u} ad).symm fun j=>
   (aA.{u} ad) (l j) (aO (l j) (z j)) ((ct j).2.2.2 (z j) (hz j)):=fun z hz=>
   by rw[hα];exact jF (bf.{u} ad).symm (funext fun j=>cT l z hz j)
  refine⟨fun z hz=>c2 z hz▸((cc.{u} ad) l _ fun j=>(ct j).2.2.2 (z j) (hz j)).1,fun f=> ?_⟩
  have h2:∀b:Bool,ContDiffOn ℂ ω (fun w=>(aO b w).1) (gq b)∧
   ContDiffOn ℂ ω (fun w=>(aO b w).2) (gq b):=fun b=>by
   have d:=eB b
   exact⟨fun w hw=>((jR d.1).mpr d.2.1 w hw).contDiffAt.contDiffWithinAt,
    fun w hw=>((jR d.1).mpr d.2.2.1 w hw).contDiffAt.contDiffWithinAt⟩
  let a2:∀(z:j8 3) (hz:z∈a1 l) (j:Fin 3),aq.{u} ad (l j) →ₐ[jC ℂ] jC ℂ:=fun z hz j=>
   Ideal.Quotient.liftₐ (lC {aF.{u} ad (l j)})
    (aeval ![(⟨(aO (l j) (z j)).1⟩:jC ℂ),⟨(aO (l j) (z j)).2⟩]) (fun r hr=>by
     obtain⟨q,rfl⟩:=lI.mp hr;let q0:=aO (l j) (z j)
     have h:if l j then q0.2=4*q0.1^3 - ad*q0.1*q0.2^2
      else q0.2^2=4*q0.1^3 - ad*q0.1:=(ct j).2.2.2 (z j) (hz j)
     rw[kk,show aeval (![(⟨q0.1⟩:jC ℂ),⟨q0.2⟩]) (aF.{u} ad (l j))=0
      from by
      cases hb:l j
      · rw[hb,lF m3] at h
        simp only[aF,kl,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
        apply l4 _ _;change q0.2^2 - 4*q0.1^3+ad*q0.1=0;linear_combination h
      · rw[hb,mC rfl] at h
        simp only[aF,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
        apply l4 _ _;change q0.2 - 4*q0.1^3+ad*q0.1*q0.2^2=0;linear_combination h,nG])
  classical
  let ch:bE.{u} ad l→j8 3→ℂ:=fun t z=>if hz:z∈a1 l then
    (mh
     (mh (a2 z hz 0) (a2 z hz 1) fun _ _=>l9 _ _)
     (a2 z hz 2) (fun _ _=>l9 _ _) t).down
   else 0
  have gb:∀(j:Fin 3) (r:aq.{u} ad (l j)),ContDiffOn ℂ ω (fun z=>
    if hz:z∈a1 l then (a2 z hz j r).down else 0) (a1 l):=by
   intro j r;obtain⟨P,rfl⟩:=mZ r
   induction P using MvPolynomial.induction_on with
   | C c=>
     exact (nl (c:=c.down)).congr fun z hz=>by
      rw[kf hz];exact jF ULift.down ((a2 z hz j).commutes c)
   | add p q hp hq=>
     exact (hp.add hq).congr fun z hz=>by
       simp only[kf hz];exact jF ULift.down ((a2 z hz j).map_add (li _ p) (li _ q))
   | mul_X p k hp=>
     have ed:ContDiff ℂ ω (fun z:j8 3=>z j):=(mz j).contDiff
     have hk:ContDiffOn ℂ ω (fun z:j8 3=>(![(aO (l j) (z j)).1,(aO (l j) (z j)).2] k:ℂ)) (a1 l):=by
      fin_cases k
      · exact (h2 (l j)).1.comp ed.contDiffOn fun z hz=>hz j
      · exact (h2 (l j)).2.comp ed.contDiffOn fun z hz=>hz j
     exact (hp.mul hk).congr fun z hz=>by
      rw[kf hz,show (a2 z hz j) (li _ (p*X k))=(a2 z hz j) (li _ p)*(a2 z hz j) (li _ (X k)) from kk
        (a2 z hz j) (li _ p) (li _ (X k)),ULift.mul_down];dsimp only
      rw[kf hz];congr 1;change (aeval _ (X k):jC ℂ).down=_;rw[aeval_X];fin_cases k<;>rfl
  have fb:∀ds:aq.{u} ad (l 0) ⊗[jC ℂ] aq.{u} ad (l 1),ContDiffOn ℂ ω (fun z=>if hz:z∈a1 l then
    (mh (a2 z hz 0) (a2 z hz 1)
     (fun _ _=>l9 _ _) ds).down else 0) (a1 l):=fun ds=>
   TensorProduct.induction_on ds
    ((nl (c:=(0:ℂ))).congr fun z hz=>by simp[hz])
    (fun r0 r1=>(ContDiffOn.mul (gb 0 r0) (gb 1 r1)).congr fun z hz=>by
     simp only[kf hz,lv,ULift.mul_down])
    (fun a b ha hb=>(ContDiffOn.add ha hb).congr fun z hz=>by
     have e:=jF ULift.down (kN (mh (a2 z hz 0)
      (a2 z hz 1) fun _ _=>l9 _ _) a b)
     simpa only[nR,kf hz,ULift.add_down] using e)
  have ev:∀t:bE.{u} ad l,ContDiffOn ℂ ω (ch t) (a1 l):=fun t=>TensorProduct.induction_on t
    ((nl (c:=(0:ℂ))).congr fun z hz=>by
     have e:=jF ULift.down (nK (mh
      (mh (a2 z hz 0) (a2 z hz 1) fun _ _=>l9 _ _)
      (a2 z hz 2) fun _ _=>l9 _ _))
     dsimp only[ch];rw[kf hz];exact e)
    (fun ds r2=>(ContDiffOn.mul (fb ds) (gb 2 r2)).congr fun z hz=>by
     have e:=jF ULift.down (lv
      (mh (a2 z hz 0) (a2 z hz 1) fun _ _=>l9 _ _)
      (a2 z hz 2) (fun _ _=>l9 _ _) ds r2)
     dsimp only[ch,Pi.mul_apply];simp only[kf hz];exact e)
    (fun a b ha hb=>(ContDiffOn.add ha hb).congr fun z hz=>by
     have e:=jF ULift.down (kN (mh
      (mh (a2 z hz 0) (a2 z hz 1) fun _ _=>l9 _ _)
      (a2 z hz 2) fun _ _=>l9 _ _) a b)
     dsimp only[ch,Pi.add_apply];simp only[kf hz];exact e)
  exact (ev (j3 l f)).congr fun z hz=>by
   simp only[ch,kf hz,c2 z hz];exact ((cc.{u} ad) l _ fun j=>(ct j).2.2.2 (z j) (hz j)).2 f
 classical
 let c1:j8 3→(Fin 3→Bool):=fun z j=>if av (z j) then true else false
 have hmem_σOf:∀z,z∈a1 (c1 z):=fun z j=>by
  by_cases hl:av (z j)<;>simp[c1,gq,hl]
 have cX:∀(U:(a8.{u} ad).Opens) (o:j8 3),pointOf (α (q0 o))∈U→∃V:Set (j8 3),IsOpen V∧o∈V∧
   (∀z∈V,pointOf (α (q0 z))∈U)∧
   ∀f:Γ((a8.{u} ad),U),ContDiffOn ℂ ω (fun z=>evalRegular U f (α (q0 z))) V:=by
  intro U o eU;let l:=c1 o;have ea:o∈a1 l:=hmem_σOf o
  have hi:pointOf (α (q0 o))∈(a3.{u} ad) l:=(ac l).1 o ea
  obtain⟨b,e0,es⟩:=((cA.{u} ad) l).exists_basicOpen_le ⟨_,eU⟩ hi
  let V:Set (j8 3):={z∈a1 l | evalRegular ((a3.{u} ad) l) b (α (q0 z))≠0}
  have eh:IsOpen V:=by
   rw[jW];rintro z ⟨hz1,hz2⟩;have hc:=((ac l).2 b).continuousOn.continuousAt ((bp l).mem_nhds hz1)
   exact jM.mp (kI ((bp l).mem_nhds hz1)
    (hc.eventually_ne hz2))
  have h3:∀z∈V,pointOf (α (q0 z))∈(a8.{u} ad).basicOpen b:=fun z ⟨hz1,hz2⟩=>
   ((fun{Y π U} _ f y h=>aE (Y:=Y) (π:=π) U f y h) ((a3.{u} ad) l) b (α (q0 z)) ((ac l).1 z hz1)).mp
     hz2
  refine⟨V,eh,⟨ea,((fun{Y π U} _ f y h=>aE (Y:=Y) (π:=π) U f y h) ((a3.{u} ad) l) b (α (q0 o))
    hi).mpr es⟩,
   fun z hz=>e0 (h3 z hz),fun f=> ?_⟩
  have _:=((cA.{u} ad) l).isLocalization_basicOpen b
  obtain⟨⟨a,⟨_,k,rfl⟩⟩,hsec⟩:=
   IsLocalization.surj (M:=kY b) ((a8.{u} ad).presheaf.map (homOfLE e0).op f)
  have dr:∀z∈V,evalRegular ((a3.{u} ad) l) (b^k) (α (q0 z))≠0:=fun z hz=>by
   have eT:=fun g=>a0 ((a3.{u} ad) l) g (α (q0 z)) ((ac l).1 z hz.1)
   rw[eT (b^k),lf,←eT b];exact lg k hz.2
  refine (ContDiffOn.mul (((ac l).2 a).mono fun z (hz:z∈V)=>hz.1)
   (fun z (hz:z∈V)=>((((ac l).2 (b^k)).contDiffAt
    ((bp l).mem_nhds hz.1)).inv (dr z hz)).contDiffWithinAt)).congr
   fun z (hz:z∈V)=> ?_
  have eu:=h3 z hz;have f2:=fun g=>a0 ((a8.{u} ad).basicOpen b) g (α (q0 z)) eu
  have he:evalRegular ((a8.{u} ad).basicOpen b)
   ((a8.{u} ad).presheaf.map (homOfLE e0).op f*
    (a8.{u} ad).presheaf.map (homOfLE ((a8.{u} ad).basicOpen_le b)).op (b^k)) (α (q0 z))=
   evalRegular ((a8.{u} ad).basicOpen b)
    ((a8.{u} ad).presheaf.map (homOfLE ((a8.{u} ad).basicOpen_le b)).op a) (α (q0 z)):=
   jF (fun s=>evalRegular ((a8.{u} ad).basicOpen b) s (α (q0 z))) hsec
  rw[f2,kk,←f2,←f2,bT e0 f _ eu,bT ((a8.{u} ad).basicOpen_le b) (b^k) _ eu,
   bT ((a8.{u} ad).basicOpen_le b) a _ eu] at he
  exact (eq_mul_inv_iff_mul_eq₀ (dr z hz)).mpr he
 refine⟨α,fun U=> ?_,fun ab=> ?_⟩
 · have cM:IsOpen {z:j8 3 | pointOf (α (q0 z))∈U}:=
    isOpen_iff_mem_nhds.mpr fun z hz=>let ⟨V,eh,hzV,hVU,_⟩:=cX U z hz;kA (eh.mem_nhds hzV) hVU
   have hF:IsOpen {x:T0 | pointOf (α x)∈U}:=by
    have h1:IsOpen {y:Quotient ((au ag) 0) | pointOf (α ⟨y⟩)∈U}:=isOpen_coinduced.mpr cM
    exact h1.preimage qZ
   refine⟨hF,fun f x hx=> ?_⟩
   have h7:ContDiffOn ℂ ω (fun z=>evalRegular U f (α (q0 z)))
    {z | pointOf (α (q0 z))∈U}:=fun z hz=>
    let ⟨V,eh,hzV,_,hd⟩:=cX U z hz
    ((hd f).contDiffAt (eh.mem_nhds hzV)).contDiffWithinAt
   refine ContMDiffAt.contMDiffWithinAt ?_
   rw[nU]
   have gf:((am ag ai) bq x.down.out).symm=nx ((au ag) 0)∧((am ag ai) bq x.down.out).target=jE
     x.down.out (1/16)∧∀z∈jE x.down.out (1/16),(am ag ai) bq x.down.out (nx ((au ag) 0) z)=z:=⟨rfl,
      rfl,fun z hz=>((am ag ai) bq x.down.out).right_inv hz⟩
   have f3:m7 (j8 3) x=ku ((am ag ai) bq x.down.out):=by
    change ku
     (@chartAt _ _ _ _ ((aC ag ai) bq) x.down)=_
    rfl
   have cp:∀z,(m7 (j8 3) x).symm z=q0 z:=fun z=>by
    rw[f3];change oY (((am ag ai) bq x.down.out).symm z)=q0 z;rw[gf.1];rfl
   have eV:q0 (m7 (j8 3) x x)=x:=by
    rw[←cp];exact (m7 (j8 3) x).left_inv (kJ _ x)
   have h5:m7 (j8 3) x x∈{z | pointOf (α (q0 z))∈U}:=by
    change pointOf (α (q0 _))∈U;rwa [eV]
   have hu:ContDiffAt ℂ ω (fun z=>evalRegular U f (α (q0 z)))
    (m7 (j8 3) x x):=h7.contDiffAt (cM.mem_nhds h5)
   refine⟨?_, ?_⟩
   · have ef:kp (m7 (j8 3) x) x:=
      (m7 (j8 3) x).continuousOn.continuousAt
       ((m7 (j8 3) x).open_source.mem_nhds (kJ _ x))
     exact (hu.continuousAt.comp_of_eq ef rfl).congr
      (jU ((m7 (j8 3) x).open_source.mem_nhds
       (kJ _ x)) fun y hy=>by
       dsimp only[Function.comp_apply];rw[←cp,(m7 (j8 3) x).left_inv hy])
   · have h8:(fun z=>evalRegular U f (α ((m7 (j8 3) x).symm z)))=
      (fun z=>evalRegular U f (α (q0 z))):=funext fun z=>by rw[cp]
     change ContDiffWithinAt ℂ ω (fun z=>evalRegular U f (α ((m7 _ x).symm z))) _
      (m7 (j8 3) x x)
     rw[h8];exact hu.contDiffWithinAt
 · have gf:((am ag ai) bq ab.down.out).symm=nx ((au ag) 0)∧((am ag ai) bq ab.down.out).target=jE
     ab.down.out (1/16)∧∀z∈jE ab.down.out (1/16),(am ag ai) bq ab.down.out (nx ((au ag) 0) z)=z:=⟨
      rfl,rfl,fun z hz=>((am ag ai) bq ab.down.out).right_inv hz⟩
   have f3:m7 (j8 3) ab=ku ((am ag ai) bq ab.down.out):=by
    change ku
     (@chartAt _ _ _ _ ((aC ag ai) bq) ab.down)=_
    rfl
   have cp:∀z,(m7 (j8 3) ab).symm z=q0 z:=fun z=>by
    rw[f3];change oY (((am ag ai) bq ab.down.out).symm z)=q0 z;rw[gf.1];rfl
   let o:j8 3:=m7 (j8 3) ab ab
   have eV:q0 o=ab:=by
    rw[←cp];exact (m7 (j8 3) ab).left_inv (kJ _ ab)
   let l:=c1 o;have ea:o∈a1 l:=hmem_σOf o
   let kj:Fin 3→Fin 2:=fun j=>if av (o j) then 0 else if d4 (o j)≠0 then 0 else 1
   let bZ:Fin 3→Γ((a8.{u} ad),(a3.{u} ad) l):=fun j=>(fw.{u} ad) l (ja.{u} ad l j (kj j))
   refine⟨(a3.{u} ad) l,eV▸(ac l).1 o ea,bZ, ?_⟩
   let gj:Fin 3→ℂ→ℂ:=fun j w=> ![(aO (l j) w).1,(aO (l j) w).2] (kj j)
   have ez:∀z∈a1 l,∀j:Fin 3,evalRegular ((a3.{u} ad) l) (bZ j) (α (q0 z))=gj j (z j):=fun z hz j=>by
    have ct:=fun i=>eB (l i)
    have c2:α (q0 z)=(bf.{u} ad).symm fun i=>
     (aA.{u} ad) (l i) (aO (l i) (z i)) ((ct i).2.2.2 (z i) (hz i)):=
     by rw[hα];exact jF (bf.{u} ad).symm (funext fun i=>cT l z hz i)
    rw[c2,((cc.{u} ad) l _ fun i=>(ct i).2.2.2 (z i) (hz i)).2 (bZ j),(fV.{u} ad)]
    let b2:∀i:Fin 3,aq.{u} ad (l i) →ₐ[jC ℂ] jC ℂ:=fun i=>
     Ideal.Quotient.liftₐ (lC {aF.{u} ad (l i)})
      (aeval ![(⟨(aO (l i) (z i)).1⟩:jC ℂ),⟨(aO (l i) (z i)).2⟩])
      (by
       intro r hr;obtain⟨q,rfl⟩:=lI.mp hr;let q0:=aO (l i) (z i)
       have h:if l i then q0.2=4*q0.1^3 - ad*q0.1*q0.2^2
        else q0.2^2=4*q0.1^3 - ad*q0.1:=(ct i).2.2.2 (z i) (hz i)
       rw[kk]
       suffices aeval (![(⟨q0.1⟩:jC ℂ),⟨q0.2⟩]) (aF.{u} ad (l i))=0 by
        rw[this,nG]
       cases hb:l i
       · rw[hb,lF m3] at h
         simp only[aF,kl,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
         apply l4 _ _;change q0.2^2 - 4*q0.1^3+ad*q0.1=0;linear_combination h
       · rw[hb,mC rfl] at h
         simp only[aF,↓reduceIte,kN,ml,kk,lf,lK,aeval_X,aeval_C,ky,kB,Fin.isValue]
         apply l4 _ _;change q0.2 - 4*q0.1^3+ad*q0.1*q0.2^2=0;linear_combination h)
    have fr:∀(i:Fin 3) (k:Fin 2),(b2 i (li _ (X k))).down=
     ![(aO (l i) (z i)).1,(aO (l i) (z i)).2] k:=fun i k=>by
     change (aeval (![(⟨(aO (l i) (z i)).1⟩:jC ℂ),⟨(aO (l i) (z i)).2⟩]) (X k)).down=_
     rw[aeval_X];fin_cases k<;>rfl
    let d1:=mh (b2 0) (b2 1) fun _ _=>l9 _ _;fin_cases j
    · refine rc ?_ (fr 0 (kj 0));congr 1
      exact (lv d1 (b2 2) (fun _ _=>l9 _ _)
       (li _ (X (kj 0)) ⊗ₜ[jC ℂ] (1:aq.{u} ad (l 1)))
       (1:aq.{u} ad (l 2))).trans (by
        refine (jF (· *(b2 2) 1) (lv (b2 0) (b2 1) (fun _ _=>l9 _ _) _ _)).trans ?_;rw[mL,mL,lY,lY])
    · refine rc ?_ (fr 1 (kj 1));congr 1
      exact (lv d1 (b2 2) (fun _ _=>l9 _ _)
       ((1:aq.{u} ad (l 0)) ⊗ₜ[jC ℂ] li _ (X (kj 1)))
       (1:aq.{u} ad (l 2))).trans (by
        refine (jF (· *(b2 2) 1) (lv (b2 0) (b2 1) (fun _ _=>l9 _ _) _ _)).trans ?_;rw[mL,mL,la,lY])
    · refine rc ?_ (fr 2 (kj 2));congr 1
      exact (lv d1 (b2 2) (fun _ _=>l9 _ _)
       (1:aq.{u} ad (l 0) ⊗[jC ℂ] aq.{u} ad (l 1))
       (li _ (X (kj 2)))).trans (by rw[mL,la])
   have ew:∀j:Fin 3,∃d:ℂ,d≠0∧jZ (gj j) d (o j):=fun j=>by
    obtain⟨⟨δ,hδ,hG,_,hH,_,_⟩,hwp''⟩:=cU
    by_cases hl:av (o j)
    · have hσ:l j=true:=mC hl
      have hk:kj j=0:=mC hl;obtain⟨γ,hγ⟩:=hl
      have hn:∀w,aP (w - aj γ)=aP w:=fun w=>by
       by_cases hw:av w
       · simp[aP,hw,(dK w γ).mpr hw]
       · have hm:¬av (w - aj γ):=mt (dK w γ).mp hw
         have e1:=a4 hm γ;have e2:=aQ (w - aj γ) γ;rw[ns] at e1 e2;simp[aP,hw,hm,e1,e2]
      have hC:jZ (aP) (-1/2) 0:=hH▸(hG.differentiableAt (se (jB hδ))).hasDerivAt
      have h0:jZ (aP) (-1/2) (o j - aj γ):=by
       rw[←hγ,o9];exact hC
      have hB:jZ (fun w=>aP (w - aj γ)) (-1/2) (o j):=by
       have hc:=HasDerivAt.comp (o j) h0 ((m8 (o j)).sub_const (aj γ))
       rwa [lY] at hc
      refine⟨-1/2,by norm_num, ?_⟩
      simpa[gj,hσ,hk,aO,hn] using hB
    · have hσ:l j=false:=lF hl
      by_cases hy:d4 (o j)≠0
      · have hk:kj j=0:=by simp[kj,hl,hy]
        exact⟨d4 (o j),hy,by simpa[gj,hσ,hk,aO] using aN hl⟩
      · push Not at hy
        have hk:kj j=1:=by simp[kj,hl,hy]
        exact⟨deriv d4 (o j),hwp'' (o j) hl hy,
         by simpa[gj,hσ,hk,aO] using (aT hl).hasDerivAt⟩
   choose dj df hA using ew
   let D:j8 3 →L[ℂ] j8 3:=(WithLp.linearEquiv 2 ℂ (Fin 3→ℂ)).symm.toContinuousLinearMap.comp
     (ContinuousLinearMap.pi fun j=>(ContinuousLinearMap.mul ℂ ℂ (dj j)).comp (mz j))
   have eH:Function.Bijective D:=by
    refine⟨fun u v h=> ?_,fun w=>⟨mn 2 fun j=>(dj j)⁻¹*w j, ?_⟩⟩
    · ext j;exact k1 (df j) (jF (fun x:j8 3=>x j) h)
    · ext j;change dj j*((dj j)⁻¹*w j)=w j;exact mul_inv_cancel_left₀ (df j) (w j)
   let G:j8 3→j8 3:=fun z=>mn 2 fun j=>gj j (z j)
   have g0:HasFDerivAt G D o:=by
    have h6:HasFDerivAt (fun z:j8 3=>fun j:Fin 3=>gj j (z j))
     (ContinuousLinearMap.pi fun j=>(ContinuousLinearMap.mul ℂ ℂ (dj j)).comp (mz j)) o:=
     hasFDerivAt_pi.mpr fun j=>by
      refine (HasDerivAt.comp_hasFDerivAt o (hA j)
       (mz j).hasFDerivAt).congr_fderiv ?_
      ext v;simp only[smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',kh]
    exact (WithLp.linearEquiv 2 ℂ (Fin 3→ℂ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp
     o h6
   let F:T0→j8 3:=fun x=>mn 2 fun j=>evalRegular ((a3.{u} ad) l) (bZ j) (α x)
   have h9:(fun z=>F ((m7 (j8 3) ab).symm z)) =ᶠ[𝓝 o] G:=jU ((bp l).mem_nhds ea) fun z hz=>by
     dsimp only[F,G];rw[cp];exact jF (mn 2) (funext fun j=>ez z hz j)
   have c0:HasFDerivAt (fun z=>F ((m7 (j8 3) ab).symm z)) D o:=g0.congr_of_eventuallyEq h9
   have g1:MDifferentiableAt (j9 3) (j9 3) F ab:=by
    rw[mdifferentiableAt_iff];refine⟨?_,c0.differentiableAt.differentiableWithinAt⟩
    have hD:kp (m7 (j8 3) ab) ab:=(m7 (j8 3) ab).continuousOn.continuousAt
      ((m7 (j8 3) ab).open_source.mem_nhds (kJ _ ab))
    exact (c0.continuousAt.comp_of_eq hD rfl).congr
     (jU ((m7 (j8 3) ab).open_source.mem_nhds
      (kJ _ ab)) fun y hy=>by
      dsimp only[Function.comp_apply];rw[(m7 (j8 3) ab).left_inv hy])
   have ho:mfderiv (j9 3) (j9 3) F ab=D:=by
    have h1:mfderiv (j9 3) (j9 3) F ab=fderivWithin ℂ (writtenInExtChartAt (j9 3) (j9 3) ab F)
      (m0 (j9 3)) (extChartAt (j9 3) ab ab):=kf g1
    rw[h1,qb,show m0 (id:j8 3→_)=Set.univ from Set.range_id,rT];exact c0.fderiv
   exact ho▸eH
private lemma j2:¬(type_of% @OMA.S_mo_386664.main.{u}):=by
 intro hmain
 let _ :ChartedSpace (j8 5) (aW ag):=(b0 ag ai);have _ :IsManifold (j9 5) ω (aW ag):=(dY ag ai)
 let X:Type u:=jC (aW ag);let _ :ChartedSpace (j8 5) X:=co.{u} 5 (aW ag)
 have _ :IsManifold (j9 5) ω X:=eO.{u} 5 (aW ag)
 have ⟨ht2X,hscX⟩:=gS (Homeomorph.ulift.{u,0}.trans (e3 ag fun _ hy=>cf hy))
 have _ :ConnectedSpace (ComplexUnitBall 2):=Subtype.connectedSpace ⟨⟨0,jB m5⟩,
   (mb (0:j8 2) 1).isPreconnected⟩
 have _ :ConnectedSpace (AddCircle (1:ℝ)):=(show kC (oQ:ℝ→ AddCircle (1:ℝ)) from
   fun x=>Quotient.inductionOn' x fun r=>⟨r,rfl⟩).connectedSpace kP
 have _ :ConnectedSpace X:=
  (Homeomorph.ulift.{u,0}.trans (e3 ag fun _ hy=>cf hy)).symm.surjective.connectedSpace
   (Homeomorph.ulift.{u,0}.trans (e3 ag fun _ hy=>cf hy)).symm.continuous
 let φ:X→ComplexUnitBall 2:=fun x=>(bm ag) x.down
 have ew:IsProperHolomorphicSubmersion (m:=5) φ:=by
  refine⟨(jf ag fun _ hy=>cf hy).comp Homeomorph.ulift.isProperMap,
   (bG ag ai).1.comp (d3.{u} 5 (aW ag)),fun x=> ?_⟩
  have h1:MDifferentiableAt (j9 5) (j9 2) (bm ag) x.down:=
   ((bG ag ai).1 x.down).mdifferentiableAt (by simp)
  have h2:MDifferentiableAt (j9 5) (j9 5)
   (ULift.down:X→(aW ag)) x:=(d3.{u} 5 (aW ag) x).mdifferentiableAt (by simp)
  have bp:kC
   (mfderiv (j9 5) (j9 5) (ULift.down:X→(aW ag)) x):=fun v=>by
   have h3:MDifferentiableAt (j9 5) (j9 5)
    (oY:(aW ag)→X) x.down:=
    (fx.{u} 5 (aW ag) x.down).mdifferentiableAt (by simp)
   refine⟨mfderiv (j9 5) (j9 5) oY x.down v, ?_⟩
   have hc:=oB x.down h2 h3
   have gb:mfderiv (j9 5) (j9 5) ((ULift.down:X→(aW ag))∘(oY:(aW ag)→X)) x.down=
    ContinuousLinearMap.id ℂ _:=mfderiv_id
   exact kS (hc.symm.trans gb) v
  change kC (mfderiv _ _ ((bm ag)∘ULift.down) x);rw[oB x h1 h2];exact ((bG ag ai).2 x.down).comp bp
 have c1:∀p:ComplexUnitBall 2,‖p.1 1‖<1:=fun p=>
  (PiLp.norm_apply_le p.1 1).trans_lt (by simpa[ComplexUnitBall] using p.2)
 have b2:∀(p:ComplexUnitBall 2) (ht:‖p.1 1‖<1),let _:=(aC ag ai) ht
  let _:=co.{u} 3 (Quotient ((au ag) (p.1 1)))
  IsBiholomorphicToFiber 5 3 φ p (jC (Quotient ((au ag) (p.1 1)))):=by
  intro p ht;let _:=(aC ag ai) ht;let _:=co.{u} 3 (Quotient ((au ag) (p.1 1)))
  obtain⟨e,he,er⟩:=eC ag ai p
  let eU:jC (Quotient ((au ag) (p.1 1)))≃{x:X//φ x=p}:=Equiv.ulift.trans (e.trans
    {
     toFun:=fun y=>⟨⟨y.1⟩,y.2⟩,invFun:=fun y=>⟨y.1.down,y.2⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl})
  refine⟨eU,(fx.{u} 5 (aW ag)).comp (he.comp (d3.{u} 3 _)),fun x=> ?_⟩
  obtain⟨U,cT,eR,r,hr,es⟩:=er ⟨x.1.down,x.2⟩
  refine⟨ULift.down ⁻¹' U,cT.preimage qZ,eR,fun y=>⟨r y.down⟩,(fx.{u} 3 _).comp_contMDiffOn
    (hr.comp (d3.{u} 5 (aW ag)).contMDiffOn fun _ h=>h),
   fun y hy=>jF oY (es ⟨y.1.down,y.2⟩ hy)⟩
 have e0:{p:ComplexUnitBall 2 | IsAlgebraicFiber 5 φ p}.Infinite:=by
  let ct:ℕ→ComplexUnitBall 2:=fun k=>⟨mn 2 ![(((k:ℝ)+2)⁻¹:ℂ),0],jN.mpr (by
    rw[mD,Fin.sum_univ_two]
    simp only[ky,kB,norm_zero,sq,lc,nt,oW]
    have hk:(2:ℝ)≤(k:ℝ)+2:=by linarith[Nat.cast_nonneg (α:=ℝ) k]
    have hn:‖((k:ℝ):ℂ)+2‖=(k:ℝ)+2:=by
     simpa using Complex.norm_of_nonneg (by linarith:(0:ℝ)≤(k:ℝ)+2)
    rw[hn,Real.sqrt_mul_self (inv_nonneg.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ (by linarith))⟩
  have bc:kT ct:=fun a b h=>by
   have h0:(((a:ℝ)+2)⁻¹:ℂ)=(((b:ℝ)+2)⁻¹:ℂ):=jF (fun p:ComplexUnitBall 2=>p.1 0) h
   have h1:(a:ℝ)+2=(b:ℝ)+2:=by exact_mod_cast inv_injective h0
   exact pF (R:=ℝ) (by linarith)
  refine infinite_of_injective_forall_mem bc fun k=> ?_
  have bZ:let _:=(aC ag ai) (by simp:‖(0:ℂ)‖<1)
   let _:=co.{u} 3 (Quotient ((au ag) 0))
   IsBiholomorphicToFiber 5 3 φ (ct k) (jC (Quotient ((au ag) 0))):=
   b2 (ct k) (by change ‖(0:ℂ)‖<1;simp)
  let _:=(aC ag ai) (by simp:‖(0:ℂ)‖<1)
  have _:=(dX ag ai) (by simp:‖(0:ℂ)‖<1)
  have ⟨ht2M,hscM⟩:T2Space (jC (Quotient ((au ag) 0)))∧
   SecondCountableTopology (jC (Quotient ((au ag) 0))):=by
   let _:=co.{u} 3 (Quotient ((au ag) 0));obtain⟨e,he,hi⟩:=bZ
   have hc:lV e.symm:=pq.mpr fun y=>by
    obtain⟨U,cT,ea,r,hr,fb⟩:=hi y
    exact ((hr.continuousOn.continuousAt (cT.mem_nhds ea)).comp k7.continuousAt).congr
     (jU ((cT.preimage k7).mem_nhds ea) fun z hz=>fb z hz)
   let eh:_≃ₜ{x:X//φ x=ct k}:=⟨e,he.continuous.subtype_mk _,hc⟩
   exact⟨⟨fun a b h=> @separated_by_continuous _ X _ _ ht2X _ (k7.comp eh.continuous) a b fun q=>h (
     eh.injective (jP q))⟩,
    @Topology.IsInducing.secondCountableTopology _ X _ _ _ hscX (Topology.IsInducing.subtypeVal.comp
      eh.isInducing)⟩
  exact⟨3,jC (Quotient ((au ag) 0)),inferInstance,ht2M,hscM,co.{u} 3 _,
   eO.{u} 3 _,bZ,(a8.{u} ad),(cl.{u} ad),(cs.{u} ad cW).1,(cs.{u} ad cW).2,
   fO (by simp:‖(0:ℂ)‖<1)⟩
 have c2:= @hmain 2 5 (by norm_num) X _ ht2X hscX _ _ _ φ ew e0
 let cp:Set (ComplexUnitBall 2):={p | p.1 1≠0}
 have ak:IsOpen cp:=k6.preimage ((mz 1).continuous.comp k7)
 let cX:ComplexUnitBall 2:=⟨mn 2 ![0,(2:ℂ)⁻¹],jN.mpr (by
  rw[mD,Fin.sum_univ_two];simp;norm_num)⟩
 obtain⟨p,fr,dj⟩:=c2.inter_open_nonempty cp ak ⟨cX,by simp[cp,cX]⟩;let t:ℂ:=p.1 1;have eT:t≠0:=fr
 have d:‖t‖<1:=c1 p;let _:=(aC ag ai) d;have _:=(dX ag ai) d;let T:Type u:=jC (Quotient ((au ag) t))
 let _ :ChartedSpace (j8 3) T:=co.{u} 3 (Quotient ((au ag) t))
 have _ :IsManifold (j9 3) ω T:=eO.{u} 3 _;let q:(Fin 3→ℂ)→T:=fun z=>⟨nx ((au ag) t) (mn 2 z)⟩
 have bq:kC q:=fun⟨x⟩=>by
  induction x using Quotient.inductionOn with | h z=>exact⟨kR z,rfl⟩
 have c0:∀z γ,cB t γ→q (z+γ)=q z:=fun z γ ⟨a,b,ds⟩=>by
  symm;exact jF oY (nH (id ⟨(a,b),by
   ext i;simp[ao,ep,bM,ds i]⟩))
 have a1:∀z:j8 3,let c:=m7 (j8 3) (q (kR z))
  ∀ᶠ w in 𝓝 z,q (kR w)∈c.source∧c (q (kR w))=w+(c (q (kR z)) - z):=by
  intro z;let x:=q (kR z);let c:=m7 (j8 3) x
  have ch:((am ag ai) d x.down.out).symm=nx ((au ag) t)∧((am ag ai) d x.down.out).target=jE
    x.down.out (1/16)∧∀z∈jE x.down.out (1/16),(am ag ai) d x.down.out (nx ((au ag) t) z)=z:=⟨rfl,
     rfl,fun z hz=>((am ag ai) d x.down.out).right_inv hz⟩
  have cM:c=ku
   ((am ag ai) d x.down.out):=by
   change ku (@chartAt _ _ _ _ ((aC ag ai) d) _)=_;rfl
  have ed:c x∈jE x.down.out (1/16):=by
   have hm:=nJ (j8 3) x;rw[show c.target=_ from jF (·.target) cM] at hm;exact ch.2.1▸hm.1
  have eu: @Setoid.r _ ((au ag) t) z (c x):=by
   have :nx ((au ag) t) (c x)=nx ((au ag) t) z:=by
    have hl:c.symm (c x)=x:=c.left_inv (kJ _ x)
    have eV:c.symm (c x)=oY (((am ag ai) d x.down.out).symm (c x)):=
     jF (fun e:oP T (j8 3)=>e.symm (c x)) cM
    rw[eV,ch.1] at hl;exact jF ULift.down hl
   exact mx this.symm
  obtain⟨n,hn⟩:=id eu
  have ef:c x - z=mn 2 fun i=>(n.1 i:ℂ)+∑ j:Fin 3,bM t i j*(n.2 j:ℂ):=sub_eq_of_eq_add' hn
  have dr:IsOpen {w:j8 3 | w+(c x - z)∈jE x.down.out (1/16)}:=j6.preimage (kK.add jD)
  filter_upwards [dr.mem_nhds (by simpa using ed)] with w hw
  have ev:q (kR w)=q (kR (w+(c x - z))):=jF oY (nH (id ⟨n,by
    ext i;exact jF (fun v:j8 3=>v i) (jF (w+ ·) ef)⟩))
  refine⟨?_, ?_⟩
  · rw[ev,show c.source=_ from jF (·.source) cM]
    refine⟨trivial, ?_⟩
    change nx ((au ag) t) (w+(c x - z))∈((am ag ai) d x.down.out).source
    exact ch.1▸((am ag ai) d x.down.out).map_target (ch.2.1.symm▸hw)
  · rw[ev]
    exact (jF (fun e:oP T (j8 3)=>e (q (kR (w+(c x - z))))) cM).trans (ch.2.2 _ hw)
 have a2:ContMDiff (j9 3) (j9 3) ω
  (fun z:j8 3=>q (kR z)):=fun z=>by
  rw[nU];refine⟨?_, ?_⟩
  · exact continuous_uliftUp.continuousAt.comp kP.continuousAt
  · exact ((qa.add contDiffAt_const).congr_of_eventuallyEq
     ((a1 z).mono fun w hw=>hw.2)).contDiffWithinAt
 have b1:∀z:j8 3,kC
  (mfderiv (j9 3) (j9 3)
   (fun w:j8 3=>q (kR w)) z):=fun z=>by
  have f2:=(a2 z).mdifferentiableAt (by simp)
  have gj:HasFDerivAt (writtenInExtChartAt (j9 3) (j9 3) z
   (fun w:j8 3=>q (kR w))) (ContinuousLinearMap.id ℂ _) z:=
   ((o7 z).add_const _).congr_of_eventuallyEq ((a1 z).mono fun w hw=>hw.2)
  have ez:mfderiv (j9 3) (j9 3)
   (fun w:j8 3=>q (kR w)) z=
   fderivWithin ℂ (writtenInExtChartAt (j9 3) (j9 3) z
    (fun w:j8 3=>q (kR w)))
    (m0 (j9 3)) (extChartAt (j9 3) z z):=kf f2
  rw[ez,qb,show m0 (id:j8 3→_)=Set.univ from Set.range_id,rT];exact gj.fderiv▸Function.surjective_id
 obtain⟨G⟩:=c5.{u} q bq c0 a2 b1 (b2 p d) dj;let iL:Fin 3→Fin 6:=fun i=>⟨i.1,by omega⟩
 let iR:Fin 3→Fin 6:=fun j=>⟨j.1+3,by omega⟩
 let o:(Fin 6→ℝ) →ₗ[ℝ] (Fin 3→ℂ):=
  {
   toFun:=fun r i=>(r (iL i):ℂ)+∑ j:Fin 3,bM t i j*(r (iR j):ℂ)
   map_add':=fun r s=>funext fun i=>by
    simp[ofReal_add,mul_add,sum_add_distrib];ring
   map_smul':=fun c r=>funext fun i=>by
    simp[real_smul,ofReal_mul,mul_sum,mul_left_comm]}
 have ac:kT o:=fun r s fa=>by
  have h0:o (r - s)=0:=by rw[ml];exact jY.mpr fa
  have eb: |t.im| ≤1:=(mU t).trans d.le
  have hV:Matrix.mulVec (1+t.im•mR ag) (fun j=>(r - s) (iR j))=0:=by
   ext i;have hi:=jF Complex.im (congrFun h0 i)
   simp only[o,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,pB,ofReal_im,ok,qI,Complex.mul_im,rl,lc,
    bM,Matrix.mulVec,dotProduct,qn,Matrix.one_apply,
    n4,nW,kh] at hi ⊢
   refine rc (ks rfl fun j _=> ?_) hi
   by_cases f3:i=j<;>simp[f3]
  have hR:∀j:Fin 3,(r - s) (iR j)=0:=by
   obtain⟨u,hu⟩:=cf eb
   have:=jF (Matrix.mulVec (↑u⁻¹:Matrix (Fin 3) (Fin 3) ℝ)) hV
   rw[oX,show 1+t.im•mR ag=(u:Matrix (Fin 3) (Fin 3) ℝ) from hu.symm,Units.inv_mul,pS,
     Matrix.mulVec_zero] at this
   exact congrFun this
  have hL:∀i:Fin 3,(r - s) (iL i)=0:=fun i=>by
   have hi:=congrFun h0 i
   simp only[o,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,hR,ofReal_zero,
    lc,sum_const_zero,nt,ofReal_eq_zero] at hi
   exact hi
  ext k;by_cases hk:k.1<3
  · exact jY.mp (hL ⟨k.1,hk⟩)
  · have:=jY.mp (hR ⟨k.1 - 3,by omega⟩)
    simpa[iR,show k.1 - 3+3=k.1 by omega] using this
 have gf:Module.finrank ℝ (Fin 6→ℝ)=Module.finrank ℝ (Fin 3→ℂ):=by
  have hc:Module.finrank ℝ ℂ=2:=by
   rw[Module.finrank_eq_card_basis Complex.basisOneI];simp
  rw[Module.finrank_fin_fun,Module.finrank_pi_fintype,hc];simp
 let ab:(Fin 6→ℝ) ≃L[ℝ] (Fin 3→ℂ):=(LinearEquiv.ofBijective o
   ⟨ac,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank gf).mp ac⟩
   ).toContinuousLinearEquiv
 have l:∀ γ,cB t γ↔∃n:Fin 6→ℤ,ab (fun a=>(n a:ℝ))=γ:=fun γ=>by
  constructor
  · rintro⟨a,b,ds⟩
    refine⟨fun k=>if hk:k.1<3 then a ⟨k.1,hk⟩ else b ⟨k.1 - 3,by omega⟩,funext fun i=> ?_⟩
    have h1:(if hk:i.1<3 then a ⟨i.1,hk⟩ else b ⟨i.1 - 3,by omega⟩)=a i:=kf i.2
    have h2:∀j:Fin 3,(if hk:j.1+3<3 then a ⟨j.1+3,hk⟩ else b ⟨j.1+3 - 3,by omega⟩)=b j:=
     fun j=>(pP (by omega)).trans (jF b (q9 (r4 j.1 3)))
    change ((if hk:i.1<3 then a ⟨i.1,hk⟩ else b ⟨i.1 - 3,by omega⟩:ℤ):ℂ)+∑ j:Fin 3,bM t i j*
      ((if hk:j.1+3<3 then a ⟨j.1+3,hk⟩ else b ⟨j.1+3 - 3,by omega⟩:ℤ):ℂ)=_
    simp only[h1,h2];exact (ds i).symm
  · rintro⟨n,rfl⟩;exact⟨fun i=>n (iL i),fun j=>n (iR j),fun _=>rfl⟩
 obtain⟨H,dv,eH,e2⟩:=cZ ab l G
 exact gI eT d H dv eH fun u v hu hv=>by
  obtain⟨d2,rfl⟩:=(l u).mp hu;obtain⟨d1,rfl⟩:=(l v).mp hv;exact e2 d2 d1
end PGlue
end
end M0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386664.main) :=
  M0.j2
