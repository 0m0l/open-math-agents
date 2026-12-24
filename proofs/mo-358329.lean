import OMAStatements.S_mo_358329
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
namespace Mo358329
noncomputable section
open Set Function Metric Bundle Filter MeasureTheory OMA.S_mo_358329
open scoped Bundle Classical ContDiff Manifold RealInnerProductSpace Topology
open Function renaming comp_apply->Z0,comp_assoc->Z1,update_of_ne->Z2,update_self->Z3,update->Z4
open _root_.ContinuousLinearMap renaming comp_apply->Z5,coe_coe->Z6,flip_apply->Z7,id_apply->Z8
open _root_.ContinuousLinearMap renaming le_opNorm->Z9,le_opNorm₂->Za,opNorm_le_bound->Zb
open _root_.ContinuousLinearMap renaming inverse->Zc,inverse_equiv->Zd,smulRightL->Ze
open _root_.ContinuousLinearMap renaming smulRight_apply->Zf,toSpanSingleton_apply->Zg,compL->Zh
open _root_.ContinuousLinearMap renaming id->Zi,ext->Zj
open ContinuousLinearEquiv renaming apply_symm_apply->Zk,symm_apply_apply->Zl
open AlternatingMap renaming compLinearMap_apply->Zm,coe_multilinearMap->Zn,coe_mk->Zo
open AlternatingMap renaming smul_apply->Zp,add_apply->Zq,sub_apply->Zr,neg_apply->Zs
open MultilinearMap renaming map_sum_finset->Zt,map_smul_univ->Zu,coe_mk->Zv
open Finset renaming sum_congr->Zw,mem_univ->Zx,mem_filter->Zy,mem_erase->Zz,add_sum_erase->ZA
open Finset renaming sum_eq_zero->ZB,sum_add_distrib->ZC,sum_apply->ZD,sum_const_zero->ZE
open Finset renaming smul_sum->ZF,mul_sum->ZG,sum_comm->ZH,univ->ZI
open Metric renaming closedBall->ZJ,mem_closedBall->ZK,mem_closedBall_self->ZL,isOpen_ball->ZM
open Metric renaming mem_ball_self->ZN,mem_ball->ZO,ball_mem_nhds->ZP,closedBall_mem_nhds->ZQ
open Metric renaming continuousAt_iff->ZR,ball->ZS,isOpen_iff->ZT,ball_subset_ball->ZU
open Metric renaming ball_subset_closedBall->ZV
open intervalIntegral renaming integral_congr->ZW,integral_add->ZX,integral_sub->ZY
open intervalIntegral renaming integral_const_mul->ZZ,integral_mono_on->Y0
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt->Y1
open intervalIntegral renaming integral_eq_sub_of_hasDeriv_right->Y2
open intervalIntegral renaming integral_add_adjacent_intervals->Y3,integral_nonneg->Y4
open intervalIntegral renaming norm_integral_le_integral_norm->Y5
open intervalIntegral renaming abs_integral_le_integral_abs->Y6,integral_hasDerivAt_right->Y7
open intervalIntegral renaming integral_zero->Y8
open VectorField renaming mpullback->Y9,mlieBracket->Ya,mpullback_mlieBracket->Yb
open VectorField renaming mlieBracketWithin->Yc,mpullbackWithin_univ->Yd,mpullback_id->Ye
open VectorField renaming lieBracketWithin->Yf
open Submodule renaming coe_smul->Yg,coe_zero->Yh,smul_mem->Yi,subset_span->Yj
open Submodule renaming eq_top_of_finrank_eq->Yk,mem_orthogonal_singleton_iff_inner_left->Yl
open Submodule renaming span->Ym
open LinearMap renaming toContinuousLinearMap->Yn,sub_apply->Yo,smul_apply->Yp,toMatrix->Yq
open LinearMap renaming det_toMatrix->Yr,toMatrix_apply->Ys,ker_eq_bot->Yt
open LinearMap renaming isUnit_iff_ker_eq_bot->Yu,det->Yv
open Matrix renaming cons_val_zero->Yw,cons_val_one->Yx,transpose_apply->Yy,det_mul->Yz
open Matrix renaming det_transpose->YA
open Fin renaming sum_univ_succ->YB,sum_univ_three->YC,sum_univ_two->YD,sum_univ_one->YE
open Fin renaming succAbove->YF,succAbove_of_castSucc_lt->YG,succAbove_of_le_castSucc->YH
open Fin renaming exists_succAbove_eq->YI,succAbove_right_injective->YJ,val_zero->YK,val_succ->YL
open Fin renaming succ_ne_zero->YM,succ_inj->YN,elim0->YO,cons->YP,cases->YQ,cons_zero->YR
open Fin renaming cons_succ->YS,ext->YT,val->YU
open Real renaming norm_eq_abs->YV,dist_eq->YW,sq_sqrt->YX,sqrt_pos->YY,sin_arctan->YZ
open Real renaming cos_arctan->Q0,cos->Q1,sin->Q2,exp->Q3,arctan->Q4,pi->Q5
open Set renaming uIcc_of_le->Q6,projIcc->Q7,projIcc_of_mem->Q8
open Bundle renaming contMDiffAt_totalSpace->Q9
open TangentBundle renaming trivializationAt_apply->Qa
open PartialEquiv renaming refl_coe->Qb,refl_symm->Qc
open ModelWithCorners renaming range_eq_univ->Qd
open Module renaming Basis->Qe,finBasis->Qf,finrank->Qg,finrank_eq_card_basis->Qh
open PiLp renaming add_apply->Qi,smul_apply->Qj,inner_apply->Qk
open _root_.Pi renaming add_apply->Ql,sub_apply->Qm,smul_apply->Qn
open AddSubmonoidClass renaming coe_finsetSum->Qo
open Fintype renaming linearIndependent_iff->Qp,piFinset_univ->Qq
open ContinuousMap renaming norm_le->Qr,norm_coe_le_norm->Qs
open ContinuousAt renaming comp->Qt
open ContinuousWithinAt renaming comp->Qu
open ContDiffOn renaming sum->Qv
open Equiv renaming swap_apply_of_ne_of_ne->Qw,swap_apply_right->Qx,swap_apply_left->Qy
open _root_.Prod renaming fst->Qz,snd->QA,ext->QB
open _root_.Subtype renaming ext->QC,val->QD
open _root_.Subsingleton renaming elim->QE
open RCLike renaming conj_to_real->QF
open WithTop renaming coe_le_coe->QG
open WithLp renaming equiv->QH
open LinearEquiv renaming ofInjective->QI
open FiberBundle renaming continuous_proj->QJ
open OMA.S_mo_358329 renaming SmoothRiemannianMetric->QK,IsSmoothVectorField->QL
open OMA.S_mo_358329 renaming IsLeviCivitaConnection->QM,HasPosSectionalCurvature->QN
open OMA.S_mo_358329 renaming IsSmoothForm->QO,IsClosedForm->QP,IsExactForm->QQ
open OMA.S_mo_358329 renaming IsExteriorDeriv->QR,riemannCurvature->QS,dirDeriv->QT
abbrev R:=ℝ
abbrev KK{E H M}[NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H][TopologicalSpace
  M][ChartedSpace H M](I:ModelWithCorners R E H)(x:M):=TangentSpace I x
abbrev KL(E H)[NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]:=ModelWithCorners R E H
abbrev KM{A B}[TopologicalSpace A][TopologicalSpace B](f:A->B)(s:Set A):=ContinuousOn f s
abbrev KO{E F}[NormedAddCommGroup E][NormedSpace R E][NormedAddCommGroup F][NormedSpace R
  F](f:E->F)(s:Set E):=ContDiffOn R ∞ f s
abbrev KP{F}[NormedAddCommGroup F][NormedSpace R F](f:R->F)(d:F)(s:Set R)(x:R):=HasDerivWithinAt f
  d s x
abbrev KQ{F}[NormedAddCommGroup F][NormedSpace R F](f:R->F)(d:F)(x:R):=HasDerivAt f d x
alias QU:=one_pow
alias QV:=mem_ball_self
alias QW:=continuous_projIcc
alias QX:=fderiv_const_apply
alias QY:=contMDiff_neg_sphere
alias QZ:=div_le_div_of_nonneg_right
alias J0:=pow_zero
alias J1:=pow_succ
alias J2:=min_eq_left
alias J3:=mul_inv_cancel₀
alias J4:=mul_div_cancel₀
alias J5:=inv_mul_cancel₀
alias J6:=mfderiv_comp
alias J7:=mfderiv_eq_fderiv
alias J8:=mfderiv_id
alias J9:=fderivWithin_univ
alias Ja:=congrArg
alias Jb:=congrFun
alias Jc:=starRingEnd_apply
alias Jd:=star_trivial
alias Je:=smul_eq_mul
alias Jf:=real_inner_comm
alias Jg:=real_inner_self_eq_norm_sq
alias Jh:=abs_real_inner_le_norm
alias Ji:=inner_add_left
alias Jj:=inner_add_right
alias Jk:=inner_sub_left
alias Jl:=inner_sub_right
alias Jm:=inner_smul_left
alias Jn:=inner_smul_right
alias Jo:=inner_zero_left
alias Jp:=inner_zero_right
alias Jq:=inner_neg_left
alias Jr:=inner_neg_right
alias Js:=contMDiff_fst
alias Jt:=contMDiff_snd
alias Ju:=contMDiff_id
alias Jv:=contMDiff_const
alias Jw:=contMDiff_coe_sphere
alias Jx:=contMDiffOn_chart
alias Jy:=contMDiffOn_chart_symm
alias Jz:=contDiffOn_const
alias JA:=continuousOn_const
alias JB:=continuousOn_snd
alias JC:=continuousOn_id
alias JD:=continuousWithinAt_snd
alias JE:=continuous_const
alias JF:=continuous_id
alias JG:=continuous_subtype_val
alias JH:=continuous_apply
alias JI:=continuousAt_const
alias JJ:=hasDerivAt_const
alias JK:=hasDerivAt_id
alias JL:=hasDerivWithinAt_const
alias JM:=hasFDerivAt_const
alias JN:=hasFDerivAt_id
alias JO:=hasFDerivAt_fst
alias JP:=hasFDerivAt_snd
alias JQ:=mul_le_mul_of_nonneg_left
alias JR:=mul_le_mul_of_nonneg_right
alias JS:=mul_nonneg
alias JT:=mul_le_of_le_one_right
alias JU:=sq_nonneg
alias JV:=abs_of_nonneg
alias JW:=abs_of_pos
alias JX:=pow_le_pow_left₀
alias JY:=norm_sub_le_norm_sub_add_norm_sub
alias JZ:=norm_nonneg
alias K0:=norm_add_le
alias K1:=norm_smul
alias K2:=norm_sub_rev
alias K3:=dist_eq_norm
alias K4:=sub_eq_add_neg
alias K5:=add_zero
alias K7:=zero_add
alias K8:=mul_zero
alias K9:=zero_mul
alias Ka:=mul_one
alias Kb:=one_mul
alias Kc:=mul_comm
alias Kd:=mul_assoc
alias Ke:=add_comm
alias Kf:=zero_smul
alias Kg:=one_smul
alias Kh:=smul_sub
alias Ki:=smul_neg
alias Kj:=smul_smul
alias Kk:=sub_self
alias Kl:=sub_zero
alias Km:=neg_neg
alias Kn:=zero_le_one
alias Ko:=zero_lt_one
alias Kp:=le_rfl
alias Kq:=lt_of_le_of_lt
alias Kr:=le_of_lt
alias Kt:=Icc_mem_nhds
alias Ku:=ne_of_gt
alias Kv:=ne_of_lt
alias Kw:=mem_chart_source
alias Kx:=hasFDerivAt_prodMk_left
alias Ky:=hasFDerivAt_prodMk_right
alias Kz:=min_le_right
alias KA:=min_le_left
alias KB:=lt_min
alias KC:=ext_inner_right
alias KD:=half_pos
alias KE:=minSmoothness_of_isRCLikeNormedField
alias KF:=uniqueDiffOn_Icc
alias KG:=intervalIntegrable_const
alias KH:=isOpen_univ
alias KI:=mem_sphere_zero_iff_norm
alias KJ:=true_and
section
variable {E:Type*} [NormedAddCommGroup E][NormedSpace R E]
 {H:Type*} [TopologicalSpace H] {I:KL E H}
 {M N:Type*} [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
 [TopologicalSpace N][ChartedSpace H N][IsManifold I ∞ N]
lemma o:(∞:ℕ∞ω)≠0:=by intro h;cases h
lemma aS:(∞:ℕ∞ω)+1≤∞:=Kp
lemma ic:(2:ℕ∞ω)≤∞:=QG.2 le_top
lemma bv:minSmoothness R 2≤(∞:ℕ∞ω):=by
 rw[KE];exact ic
omit[IsManifold I ∞ M] in
def ch(I:KL E H) {F:Type*} [NormedAddCommGroup F][NormedSpace R F] (f:M->F) (x:M) (v:KK I x):F :=
 mfderiv I 𝓘(R,F) f x v
omit[IsManifold I ∞ M] in
lemma iB{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {f g:M->F} {x:M}
  (hf:MDifferentiableAt I 𝓘(R,F) f x) (d:MDifferentiableAt I 𝓘(R,F) g x)
  (v:KK I x) :
  ch I (f+g) x v=ch I f x v+ch I g x v:=by
 unfold ch;rw[mfderiv_add hf d];rfl
omit[IsManifold I ∞ M] in
lemma fr{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {f g:M->F} {x:M}
  (hf:MDifferentiableAt I 𝓘(R,F) f x) (d:MDifferentiableAt I 𝓘(R,F) g x)
  (v:KK I x) :
  ch I (fun y=>f y+g y) x v=ch I f x v+ch I g x v :=
 iB hf d v
omit[IsManifold I ∞ M] in lemma fC{F:Type*} [NormedAddCommGroup F][NormedSpace R F] (c:F) (x:M)
  (v:KK I x):ch I (fun _ : M=>c) x v=0:=by
 unfold ch;rw[mfderiv_const];rfl
omit[IsManifold I ∞ M] in lemma cw{F:Type*} [NormedAddCommGroup F][InnerProductSpace R F]
  {f g:M->F} (hf:ContMDiff I 𝓘(R,F) ∞ f) (d:ContMDiff I 𝓘(R,F) ∞ g) :
  ContMDiff I 𝓘(R,R) ∞ (fun x=>⟪f x,g x⟫) :=
 (contDiff_inner (𝕜:=R) (E:=F)).contMDiff.comp (hf.prodMk_space d)
omit[IsManifold I ∞ M] in lemma cq{F:Type*} [NormedAddCommGroup F][InnerProductSpace R F]
  {f g:M->F} {x:M} (hf:MDifferentiableAt I 𝓘(R,F) f x)
  (hg:MDifferentiableAt I 𝓘(R,F) g x) (v:KK I x) :
  ch I (fun y=>⟪f y,g y⟫) x v=⟪ch I f x v,g x⟫ + ⟪f x,ch I g x v⟫:=by
 have hB:=(JO (𝕜:=R) (E:=F) (F:=F) (p:=(f x,g x))).inner R
  (JP (𝕜:=R) (E:=F) (F:=F) (p:=(f x,g x)))
 have hc:=J6 x hB.differentiableAt.mdifferentiableAt (hf.prodMk_space hg)
 have h1:=hB.hasMFDerivAt.mfderiv
 have hv:ch I (fun y=>⟪f y,g y⟫) x v =
   fderivInnerCLM R (f x,g x) (ch I f x v,ch I g x v):=by
  let d:M->F×F:=fun y=>(f y,g y);have k:=(JO (𝕜:=R) (E:=F) (F:=F) (p:=(f x,g x))).hasMFDerivAt
  have aa:=(JP (𝕜:=R) (E:=F) (F:=F) (p:=(f x,g x))).hasMFDerivAt
  have ab:(ch I d x v).1=ch I f x v:=by
   have ht:=Ja (fun L=>L v)
    (J6 x k.mdifferentiableAt (hf.prodMk_space hg))
   rw[k.mfderiv] at ht;exact ht.symm
  have ac:(ch I d x v).2=ch I g x v:=by
   have ht:=Ja (fun L=>L v)
    (J6 x aa.mdifferentiableAt (hf.prodMk_space hg))
   rw[aa.mfderiv] at ht;exact ht.symm
  have hp:ch I d x v=(ch I f x v,ch I g x v):=QB ab ac;have ha:=Ja (fun L=>L v) hc
  have hb:=Ja (fun L=>L (mfderiv I 𝓘(R,F×F) d x v)) h1
  exact ha.trans (hb.trans (Ja (fderivInnerCLM R (f x,g x)) hp))
 rw[hv,fderivInnerCLM_apply];simp[real_inner_comm (g x),add_comm]
omit[IsManifold I ∞ M] in lemma dI{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  {f:M->R} {g:M->F} {x:M} (hf:MDifferentiableAt I 𝓘(R,R) f x)
  (hg:MDifferentiableAt I 𝓘(R,F) g x) (v:KK I x) :
  ch I (fun y=>f y•g y) x v=ch I f x v•g x+f x•ch I g x v:=by
 have hB:=(JO (𝕜:=R) (E:=R) (F:=F) (p:=(f x,g x))).smul
  (JP (𝕜:=R) (E:=R) (F:=F) (p:=(f x,g x)))
 have hc:=J6 x hB.differentiableAt.mdifferentiableAt (hf.prodMk_space hg)
 have h1:=hB.hasMFDerivAt.mfderiv
 have hv:ch I (fun y=>f y•g y) x v =
   f x•ch I g x v+ch I f x v•g x:=by
  let d:M->R×F:=fun y=>(f y,g y);have k:=(JO (𝕜:=R) (E:=R) (F:=F) (p:=(f x,g x))).hasMFDerivAt
  have aa:=(JP (𝕜:=R) (E:=R) (F:=F) (p:=(f x,g x))).hasMFDerivAt
  have ab:(ch I d x v).1=ch I f x v:=by
   have ht:=Ja (fun L=>L v)
    (J6 x k.mdifferentiableAt (hf.prodMk_space hg))
   rw[k.mfderiv] at ht;exact ht.symm
  have ac:(ch I d x v).2=ch I g x v:=by
   have ht:=Ja (fun L=>L v)
    (J6 x aa.mdifferentiableAt (hf.prodMk_space hg))
   rw[aa.mfderiv] at ht;exact ht.symm
  have hp:ch I d x v=(ch I f x v,ch I g x v):=QB ab ac;have ha:=Ja (fun L=>L v) hc
  have hb:=Ja (fun L=>L (mfderiv I 𝓘(R,R×F) d x v)) h1
  exact ha.trans (hb.trans (Ja (fun q:R×F=>f x•q.2+q.1•g x) hp))
 rw[hv,Ke]
lemma cf{F:Type*} [NormedAddCommGroup F][NormedSpace R F] :
  ContMDiff 𝓘(R,F).tangent 𝓘(R,F) ∞ (fun p:TangentBundle 𝓘(R,F) F=>(p.2:F)) :=
 contMDiff_snd_tangentBundle_modelSpace F 𝓘(R,F)
lemma bQ{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {f:M->F} (hf:ContMDiff I 𝓘(R,F) ∞ f)
  {V:∀ x:M,KK I x} (hV:QL I V) :
  ContMDiff I 𝓘(R,F) ∞ (fun x=>ch I f x (V x)) :=
 cf.comp ((hf.contMDiff_tangentMap aS).comp hV)
lemma br{E':Type*} [NormedAddCommGroup E'][NormedSpace R E']
  {H':Type*} [TopologicalSpace H'] {I':KL E' H'}
  {P:Type*} [TopologicalSpace P][ChartedSpace H' P][IsManifold I' ∞ P]
  {g:M->P} {s:Set M} (d:ContMDiffOn I I' ∞ g s) (hs:IsOpen s)
  {x:M} (hx:x∈s) (v:KK I x) :
  ContMDiffAt I.tangent I'.tangent ∞ (tangentMap I I' g) ⟨x,v⟩:=by
 have h1:=(d.contMDiffOn_tangentMapWithin aS (hs.uniqueMDiffOn (I:=I))
  ⟨x,v⟩ hx).contMDiffAt ((hs.preimage (QJ E (KK I))).mem_nhds hx)
 refine h1.congr_of_eventuallyEq ?_
 filter_upwards[(hs.preimage (QJ E (KK I))).mem_nhds hx] with p hp
 rcases p with ⟨y,u⟩
 change (⟨g y,mfderiv I I' g y u⟩:TangentBundle I' P)=⟨g y,mfderivWithin I I' g s y u⟩
 rw[mfderivWithin_eq_mfderiv (hs.uniqueMDiffWithinAt hp) (((d y hp).contMDiffAt (hs.mem_nhds
   hp)).mdifferentiableAt o)]
def eO{E':Type*} [NormedAddCommGroup E'][NormedSpace R E']
  {H':Type*} [TopologicalSpace H'] {I':KL E' H'}
  {P:Type*} [TopologicalSpace P][ChartedSpace H' P][IsManifold I' ∞ P]
  (e:OpenPartialHomeomorph M P)
  (he:ContMDiffOn I I' ∞ e e.source) (ac:ContMDiffOn I' I ∞ e.symm e.target)
  {x:M} (hx:x∈e.source) :
  KK I x ≃L[R] KK I' (e x) :=
 let h1:ContMDiffAt I I' ∞ e x:=(he x hx).contMDiffAt (e.open_source.mem_nhds hx)
 let h2:ContMDiffAt I' I ∞ e.symm (e x) :=
  (ac (e x) (e.map_source hx)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
 let k:e.symm (e x)=x:=e.left_inv hx
 ContinuousLinearEquiv.equivOfInverse
  (mfderiv I I' e x) (k▸mfderiv I' I e.symm (e x))
  (fun v=>by
   have hc:=J6 x (h2.mdifferentiableAt o) (h1.mdifferentiableAt o)
   have aa:e.symm∘e =ᶠ[nhds x] id:=by
    filter_upwards[e.open_source.mem_nhds hx] with y hy;exact e.left_inv hy
   rw[aa.mfderiv_eq,J8] at hc
   have hv:mfderiv I' I e.symm (e x) (mfderiv I I' e x v)=v:=(Ja (fun L=>L v) hc).symm
   have d:∀(z:M) (hz:z=x) (L:KK I' (e x)→L[R]KK I z) (u),
     (hz▸L:KK I' (e x)→L[R]KK I x) u=(hz▸L u):=by rintro z rfl _ _;rfl
   rw[d _ k];have ad:∀(z:M) (hz:z=x) (u:KK I z),(hz▸u:KK I x)=v↔HEq u v:=by rintro z rfl _;simp
   exact (ad _ k _).2 (heq_of_eq hv))
  (fun w=>by
   have h1':MDifferentiableAt I I' e (e.symm (e x)) :=k.symm▸(h1.mdifferentiableAt o)
   have hc:=J6 (e x) h1' (h2.mdifferentiableAt o);have aa:e∘e.symm =ᶠ[nhds (e x)] id:=by
    filter_upwards[e.open_target.mem_nhds (e.map_source hx)] with q hq;exact e.right_inv hq
   rw[aa.mfderiv_eq,J8] at hc;have hw:=(Ja (fun L=>L w) hc).symm;simp only[Z5] at hw
   have d:∀(z:M) (hz:z=x) (L:KK I' (e x)→L[R]KK I z),
     HEq (mfderiv I I' e x ((hz▸L:KK I' (e x)→L[R]KK I x) w))
      (mfderiv I I' e z (L w)):=by rintro z rfl _;rfl
   exact eq_of_heq ((d _ k _).trans (heq_of_eq hw)))
lemma e6{G:Type*} [NormedAddCommGroup G][NormedSpace R G][CompleteSpace G]
  {P:Type*} [TopologicalSpace P][ChartedSpace G P][IsManifold 𝓘(R,G) ∞ P]
  {U V:∀ x:P,KK 𝓘(R,G) x}
  (hU:QL 𝓘(R,G) U) (hV:QL 𝓘(R,G) V)
  {f:P->R} (hf:ContMDiff 𝓘(R,G) 𝓘(R,R) ∞ f) (x:P) :
  QT 𝓘(R,G) (Ya 𝓘(R,G) U V) f x =QT 𝓘(R,G) U (QT 𝓘(R,G) V f) x -
    QT 𝓘(R,G) V (QT 𝓘(R,G) U f) x:=by
 set e:=chartAt G x;have aE:x∈e.source:=Kw G x;have k:e x∈e.target:=e.map_source aE
 have ak:e.symm (e x)=x:=e.left_inv aE;have af:ContMDiffOn 𝓘(R,G) 𝓘(R,G) ∞ e e.source:=Jx
 have ac:ContMDiffOn 𝓘(R,G) 𝓘(R,G) ∞ e.symm e.target:=Jy
 have ad:ContMDiffAt 𝓘(R,G) 𝓘(R,G) ∞ e.symm (e x) :=
  (ac (e x) k).contMDiffAt (e.open_target.mem_nhds k)
 have ab:∀ z (hz:z∈e.target) (W:∀ y:P,KK 𝓘(R,G) y),
   mfderiv 𝓘(R,G) 𝓘(R,G) e.symm z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W z) =
    W (e.symm z):=by
  intro z hz W;let d:=eO e.symm ac af hz
  have an:Zc (d:KK 𝓘(R,G) z→L[R]KK 𝓘(R,G) (e.symm z))=(d.symm : _→L[R]_):=Zd d
  change d (Zc (d : _→L[R]_) (W (e.symm z))) = _
  exact (Ja d (Ja (fun L=>L (W (e.symm z))) an)).trans (d.apply_symm_apply _)
 have aa:∀(W:∀ y:P,KK 𝓘(R,G) y),QL 𝓘(R,G) W →
   ContDiffAt R ∞ (Y9 𝓘(R,G) 𝓘(R,G) e.symm W) (e x):=by
  intro W hW
  have bk:=br af e.open_source (e.map_target k)
   (W (e.symm (e x)))
  have ap:=cf (F:=G)
  refine (ap.contMDiffAt.comp (e x)
   (bk.comp (e x) ((hW _).comp (e x) ad))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards[e.open_target.mem_nhds k] with z hz
  let d:=eO e.symm ac af hz
  show (Y9 𝓘(R,G) 𝓘(R,G) e.symm W z:G)=(mfderiv 𝓘(R,G) 𝓘(R,G) e (e.symm z) (W (e.symm z)):G)
  have h1:(d.symm (W (e.symm z)):G)=(Y9 𝓘(R,G) 𝓘(R,G) e.symm W z:G) :=
   (Ja d.symm (ab z hz W)).symm.trans (d.symm_apply_apply _)
  have h2:(d.symm (W (e.symm z)):G)=(mfderiv 𝓘(R,G) 𝓘(R,G) e (e.symm z) (W (e.symm z)):G):=by
   have bi:=e.right_inv hz
   have ag:∀(w:G) (hw:w=z) (L:KK 𝓘(R,G) (e.symm z)→L[R]KK 𝓘(R,G) w) (u),
     ((hw▸L:KK 𝓘(R,G) (e.symm z)→L[R]KK 𝓘(R,G) z) u:G)=(L u:G):=by
    rintro _ rfl _ _;rfl
   exact ag (e (e.symm z)) bi (mfderiv 𝓘(R,G) 𝓘(R,G) e (e.symm z)) (W (e.symm z))
  exact h1.symm.trans h2
 set g:G->R:=f∘e.symm;have hg:ContDiffAt R ∞ g (e x):=((hf _).comp (e x) ad).contDiffAt
 have aH:=aa U hU;have aI:=aa V hV
 have am:∀(W:∀ y:P,KK 𝓘(R,G) y) z (hz:z∈e.target),
   fderiv R g z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W z) =
    QT 𝓘(R,G) W f (e.symm z):=by
  intro W z hz;have bl:=(ac z hz).contMDiffAt (e.open_target.mem_nhds hz);rw[<-J7]
  change mfderiv 𝓘(R,G) 𝓘(R,R) (f∘e.symm) z _ = mfderiv 𝓘(R,G) 𝓘(R,R) f _ _
  rw[J6 z ((hf _).mdifferentiableAt o) (bl.mdifferentiableAt o),Z5,ab z hz W]
 have ae:∀(W₁ W₂:∀ y:P,KK 𝓘(R,G) y),QL 𝓘(R,G) W₂ →
   QT 𝓘(R,G) W₁ (QT 𝓘(R,G) W₂ f) x =fderiv R (fun z=>fderiv R g z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₂ z))
     (e x) (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₁ (e x)):=by
  intro W₁ W₂ hW₂
  have b3:(fun z=>fderiv R g z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₂ z))
    =ᶠ[nhds (e x)] (QT 𝓘(R,G) W₂ f)∘e.symm:=by
   filter_upwards[e.open_target.mem_nhds k] with z hz;exact am W₂ z hz
  symm
  have aN:fderiv R (fun z=>fderiv R g z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₂ z)) (e x) =
    mfderiv 𝓘(R,G) 𝓘(R,R) (fun z=>fderiv R g z (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₂ z)) (e x) :=
   mfderiv_eq_fderiv.symm
  have hd2:MDifferentiableAt 𝓘(R,G) 𝓘(R,R) (QT 𝓘(R,G) W₂ f) (e.symm (e x)) :=
   (bQ hf hW₂ (e.symm (e x))).mdifferentiableAt o
  have hc:=Ja (fun L=>L (Y9 𝓘(R,G) 𝓘(R,G) e.symm W₁ (e x)))
   (aN.trans (b3.mfderiv_eq.trans (J6 (e x) hd2 (ad.mdifferentiableAt o))))
  refine hc.trans ?_
  change mfderiv 𝓘(R,G) 𝓘(R,R) (QT 𝓘(R,G) W₂ f) (e.symm (e x)) (mfderiv 𝓘(R,G) 𝓘(R,G) e.symm (e x)
    _) = _
  rw[ab (e x) k W₁]
  revert ak;generalize e.symm (e x)=y;rintro rfl;rfl
 have:IsManifold 𝓘(R,G) (minSmoothness R 2) P:=IsManifold.of_le bv
 have aJ:=Yb (I := 𝓘(R,G)) (I' := 𝓘(R,G)) (n:=∞)
  ((hU (e.symm (e x))).mdifferentiableAt o)
  ((hV (e.symm (e x))).mdifferentiableAt o)
  ad bv
 have ao:QT 𝓘(R,G) (Ya 𝓘(R,G) U V) f x =fderiv R g (e x)
    (fderiv R (Y9 𝓘(R,G) 𝓘(R,G) e.symm V) (e x)
     (Y9 𝓘(R,G) 𝓘(R,G) e.symm U (e x)) -
    fderiv R (Y9 𝓘(R,G) 𝓘(R,G) e.symm U) (e x)
     (Y9 𝓘(R,G) 𝓘(R,G) e.symm V (e x))):=by
  have:=am (Ya 𝓘(R,G) U V) (e x) k
  rw[aJ] at this
  have bj:(Ya 𝓘(R,G)
    (Y9 𝓘(R,G) 𝓘(R,G) e.symm U)
    (Y9 𝓘(R,G) 𝓘(R,G) e.symm V) (e x):G) =
    fderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm V z:G)) (e x)
     (Y9 𝓘(R,G) 𝓘(R,G) e.symm U (e x)) -
    fderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm U z:G)) (e x)
     (Y9 𝓘(R,G) 𝓘(R,G) e.symm V (e x)):=by
   simp only[Ya,Yc,extChartAt_model_space_eq_id,Qb,Qc,Qd,preimage_univ,univ_inter,Yd,Ye]
   refine (Jb Ye (e x)).trans ?_;simp only[Yf]
   change fderivWithin R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm V z:G)) univ (e x) _ -
    fderivWithin R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm U z:G)) univ (e x) _ = _
   have bg:=Ja (fun D:G->G→L[R]G=>D (e x) (Y9 𝓘(R,G) 𝓘(R,G) e.symm U (e x))) (J9 (𝕜:=R) (f:=fun
     z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm V z:G)))
   have bh:=Ja (fun D:G->G→L[R]G=>D (e x) (Y9 𝓘(R,G) 𝓘(R,G) e.symm V (e x))) (J9 (𝕜:=R) (f:=fun
     z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm U z:G)))
   exact congrArg₂ HSub.hSub bg bh
  have ah:QT 𝓘(R,G) (Ya 𝓘(R,G) U V) f (e.symm (e x)) = _ :=
   this.symm.trans (Ja (fderiv R g (e x)) bj)
  exact (Ja (QT 𝓘(R,G) (Ya 𝓘(R,G) U V) f) ak).symm.trans ah
 rw[ao,ae U V hV,ae V U hU]
 have al:DifferentiableAt R (fderiv R g) (e x) :=(hg.fderiv_right aS).differentiableAt o
 rw[(al.hasFDerivAt.clm_apply (aI.differentiableAt o).hasFDerivAt).fderiv,
  (al.hasFDerivAt.clm_apply (aH.differentiableAt o).hasFDerivAt).fderiv]
 have aD:=hg.isSymmSndFDerivAt bv
  (Y9 𝓘(R,G) 𝓘(R,G) e.symm U (e x))
  (Y9 𝓘(R,G) 𝓘(R,G) e.symm V (e x))
 set u0:G:=Y9 𝓘(R,G) 𝓘(R,G) e.symm U (e x);set v0:G:=Y9 𝓘(R,G) 𝓘(R,G) e.symm V (e x)
 have h1:(fderiv R g (e x)∘Lfderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm V z:G)) (e x) +
   (fderiv R (fderiv R g) (e x)).flip v0) u0 =
   fderiv R g (e x) (fderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm V z:G)) (e x) u0) +
   fderiv R (fderiv R g) (e x) u0 v0:=rfl
 have h2:(fderiv R g (e x)∘Lfderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm U z:G)) (e x) +
   (fderiv R (fderiv R g) (e x)).flip u0) v0 =
   fderiv R g (e x) (fderiv R (fun z:G=>(Y9 𝓘(R,G) 𝓘(R,G) e.symm U z:G)) (e x) v0) +
   fderiv R (fderiv R g) (e x) v0 u0:=rfl
 rw[map_sub,h1,h2,aD];ring
structure aK (I:KL E H)
  {M N:Type*} [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  [TopologicalSpace N][ChartedSpace H N][IsManifold I ∞ N]
  (p:M->N):Prop where
 surj:Surjective p
 smooth:ContMDiff I I ∞ p
 local_inv:∀ x:M,∃ e:OpenPartialHomeomorph M N,
  x∈e.source∧(∀ y∈e.source,e y=p y)∧ContMDiffOn I I ∞ e.symm e.target
def aK.dEquiv {p:M->N} (hp:aK I p) (x:M) : KK I x ≃L[R] KK I (p x):=by
 choose e hx he hs using hp.local_inv x
 have d:ContMDiffOn I I ∞ e e.source :=hp.smooth.contMDiffOn.congr fun y hy=>he y hy
 exact he x hx▸eO e d hs hx
lemma aK.dEquiv_apply {p:M->N} (hp:aK I p) (x:M) (v:KK I x) : hp.dEquiv x v=mfderiv I I p x v:=by
 unfold aK.dEquiv;set d:=Classical.choose_spec (hp.local_inv x)
 set e:=Classical.choose (hp.local_inv x);have hx:x∈e.source:=d.1
 have he:∀ y∈e.source,e y=p y:=d.2.1;have ac:ContMDiffOn I I ∞ e.symm e.target:=d.2.2
 have ab:ContMDiffOn I I ∞ e e.source:=hp.smooth.contMDiffOn.congr fun y hy=>he y hy
 have heq:e x=p x:=he x hx;have ad:(e:M->N) =ᶠ[nhds x] p:=by
  filter_upwards[e.open_source.mem_nhds hx] with y hy;exact he y hy
 have k:∀(q:N) (hq:e x=q) (L:KK I x ≃L[R] KK I (e x)),
   HEq ((hq▸L:KK I x ≃L[R] KK I q) v) (L v):=by
  rintro q rfl L;rfl
 have hd:HEq (mfderiv I I e x v) (mfderiv I I p x v):=by
  have aa:=ad.mfderiv_eq (I:=I) (I':=I)
  revert aa;generalize e x=q at heq;subst heq;intro aa;rw[aa]
 exact eq_of_heq ((k (p x) heq (eO e ab ac hx)).trans hd)
lemma aK.pullback_eq {p:M->N} (hp:aK I p) (V:∀ q:N,KK I q) (x:M) :
  Y9 I I p V x=(hp.dEquiv x).symm (V (p x)):=by
 simp only[VectorField.mpullback_apply];apply (hp.dEquiv x).injective;rw[Zk]
 have d:(hp.dEquiv x:KK I x→L[R]KK I (p x))=mfderiv I I p x :=Zj (hp.dEquiv_apply x);rw[<-d,Zd]
 exact (hp.dEquiv x).apply_symm_apply _
lemma aK.smooth_pullback {p:M->N} (hp:aK I p) {V:∀ q:N,KK I q} (hV:QL I V) : QL I (Y9 I I p V):=by
 intro x;rcases hp.local_inv x with ⟨e,hx,he,hs⟩;have ae:p x∈e.target:=he x hx▸e.map_source hx
 have ag:=br hs e.open_target ae (V (p x))
 have k:=ag.comp x ((hV (p x)).comp x hp.smooth.contMDiffAt);refine k.congr_of_eventuallyEq ?_
 filter_upwards[e.open_source.mem_nhds hx] with y hy
 have aa:p y∈e.target:=he y hy▸e.map_source hy;have d:e.symm (p y)=y:=he y hy▸e.left_inv hy
 have af:ContMDiffAt I I ∞ e.symm (p y) :=(hs (p y) aa).contMDiffAt (e.open_target.mem_nhds aa)
 have ab:mfderiv I I e.symm (p y) (V (p y)) =
   (d.symm▸(hp.dEquiv y).symm (V (p y))):=by
  have ac:p∘e.symm =ᶠ[nhds (p y)] id:=by
   filter_upwards[e.open_target.mem_nhds aa] with q hq
   change p (e.symm q)=q;rw[<-he _ (e.map_target hq),e.right_inv hq]
  have hc:=J6 (p y) ((hp.smooth (e.symm (p y))).mdifferentiableAt o)
   (af.mdifferentiableAt o)
  rw[ac.mfderiv_eq,J8] at hc
  have hw':mfderiv I I p (e.symm (p y)) (mfderiv I I e.symm (p y) (V (p y)))=V (p y) :=
   (Ja (fun L=>L (V (p y))) hc).symm
  revert hw';generalize e.symm (p y)=z at d ⊢;subst d;intro hw'
  apply (hp.dEquiv z).injective;rw[hp.dEquiv_apply,hw',Zk]
 symm
 change (⟨e.symm (p y),mfderiv I I e.symm (p y) (V (p y))⟩:TangentBundle I M) =⟨y,Y9 I I p V y⟩
 rw[hp.pullback_eq,ab]
 have ad:∀(z:M) (hz:z=y) (u:KK I y),
   (⟨z,hz.symm▸u⟩:TangentBundle I M)=⟨y,u⟩:=by rintro z rfl _;rfl
 exact ad (e.symm (p y)) d _
lemma aK.smooth_fun_iff {p:M->N} (hp:aK I p) {f:N->R} :
  ContMDiff I 𝓘(R,R) ∞ f↔ContMDiff I 𝓘(R,R) ∞ (f∘p):=by
 refine⟨fun hf=>hf.comp hp.smooth,fun hf q => ?_⟩;rcases hp.surj q with ⟨x,rfl⟩
 rcases hp.local_inv x with ⟨e,hx,he,hs⟩;have d:p x∈e.target:=he x hx▸e.map_source hx
 refine ((hf _).comp (p x) ((hs _ d).contMDiffAt
  (e.open_target.mem_nhds d))).congr_of_eventuallyEq ?_
 filter_upwards[e.open_target.mem_nhds d] with r hr
 symm;change f (p (e.symm r))=f r
 rw[<-he _ (e.map_target hr),e.right_inv hr]
lemma aK.smooth_vf_of_pullback {p:M->N} (hp:aK I p) {V:∀ q:N,KK I q} (hV:QL I (Y9 I I p V)) :
  QL I V:=by
 intro q;rcases hp.surj q with ⟨x,rfl⟩;rcases hp.local_inv x with ⟨e,hx,he,hs⟩
 have d:p x∈e.target:=he x hx▸e.map_source hx
 have ab:ContMDiff I.tangent I.tangent ∞ (tangentMap I I p) :=hp.smooth.contMDiff_tangentMap aS
 set W:=Y9 I I p V
 refine ((ab.contMDiffAt.comp _ (hV _)).comp (p x)
  ((hs _ d).contMDiffAt (e.open_target.mem_nhds d))).congr_of_eventuallyEq ?_
 filter_upwards[e.open_target.mem_nhds d] with r hr
 have aa:p (e.symm r)=r:=by rw[<-he _ (e.map_target hr),e.right_inv hr]
 have k:mfderiv I I p (e.symm r) (W (e.symm r))=V (p (e.symm r)):=by
  rw[<-hp.dEquiv_apply];dsimp only[W];rw[hp.pullback_eq,Zk]
 simp only[Z0,tangentMap,k]
 revert aa;generalize p (e.symm r)=r';rintro rfl;rfl
lemma aK.dirDeriv_pullback {p:M->N} (hp:aK I p)
  (V:∀ q:N,KK I q) {f:N->R} (hf:ContMDiff I 𝓘(R,R) ∞ f) (x:M) :
  QT I (Y9 I I p V) (f∘p) x=QT I V f (p x):=by
 simp only[QT]
 rw[J6 x ((hf _).mdifferentiableAt o) ((hp.smooth x).mdifferentiableAt o),
  Z5,hp.pullback_eq,<-hp.dEquiv_apply,
  Zk]
lemma aK.pullback_mlieBracket [CompleteSpace E] {p:M->N} (hp:aK I p) {V W:∀ q:N,KK I q}
  (hV:QL I V) (hW:QL I W) (x:M) :
  Y9 I I p (Ya I V W) x =Ya I (Y9 I I p V)
    (Y9 I I p W) x:=by
 have:IsManifold I (minSmoothness R 2) M:=IsManifold.of_le bv
 have:IsManifold I (minSmoothness R 2) N:=IsManifold.of_le bv
 exact Yb (I:=I) (I':=I) (n:=∞)
  ((hV (p x)).mdifferentiableAt o) ((hW (p x)).mdifferentiableAt o)
  (hp.smooth x) bv
end
abbrev E2:Type:=EuclideanSpace R (Fin 2)
abbrev E3:Type:=EuclideanSpace R (Fin 3)
abbrev S2:Type:=Metric.sphere (0:E3) 1
private instance fact_finrank_E3:Fact (Qg R E3=2+1):=⟨by simp⟩
lemma eH(x:S2):‖(x:E3)‖=1:=by simp
lemma d7(x:S2):(x:E3)≠0:=fun h=>by
 have:=eH x;simp[h] at this
lemma e0(x:S2):⟪(x:E3),(x:E3)⟫ = 1:=by rw[Jg,eH,QU]
lemma i5(x:S2) : -x≠x:=by
 intro h;have h1:(2:R)•(x:E3)=0:=by
  have hx : -(x:E3)=(x:E3):=Ja QD h;rw[two_smul,neg_eq_iff_add_eq_zero.1 hx]
 exact d7 x ((smul_eq_zero.1 h1).resolve_left two_ne_zero)
lemma gv(x:S2):dist (-x) x=2:=by
 change ‖-(x:E3)-(x:E3)‖=2;have heq : -(x:E3)-(x:E3)=(-2:R)•(x:E3):=by module
 rw[heq,K1,eH];norm_num
def bE:S2:=⟨EuclideanSpace.single 2 (1:R),by simp⟩
private instance:Nonempty S2:=⟨bE⟩
private instance:ConnectedSpace S2:=by
 refine Subtype.connectedSpace ⟨⟨bE.1,bE.2⟩,isPreconnected_sphere ?_ 0 1⟩
 have h:Qg R E3=3:=finrank_euclideanSpace_fin;rw[<-Module.finrank_eq_rank,h];norm_num
def e9:Setoid S2 where
 r x y:=x=y∨x = -y
 iseqv :=
  {
   refl:=fun _ => Or.inl rfl
   symm:=by
    rintro x y (rfl | rfl)
    ·exact Or.inl rfl
    ·exact Or.inr (Km y).symm
   trans:=by
    rintro x y z (rfl | rfl) (rfl | rfl)
    ·exact Or.inl rfl
    ·exact Or.inr rfl
    ·exact Or.inr rfl
    ·exact Or.inl (Km z) }
abbrev bb:Type:=Quotient e9
def proj:S2->bb:=Quotient.mk e9
lemma c9:Surjective proj:=Quotient.mk_surjective
lemma continuous_proj:Continuous proj:=continuous_quot_mk
lemma dp{x y:S2}:proj x=proj y↔x=y∨x = -y :=
 Quotient.eq (r:=e9)
lemma cE(x:S2):proj (-x)=proj x :=dp.2 (Or.inr rfl)
lemma dq:IsOpenMap proj:=by
 intro U hU;change IsOpen (proj ⁻¹' (proj '' U));have d:proj ⁻¹' (proj '' U)=U∪Neg.neg ⁻¹' U:=by
  ext x;simp only[mem_preimage,mem_image,mem_union,dp];refine⟨?_,?_⟩
  ·rintro⟨y,hy,rfl | rfl⟩
   ·exact Or.inl hy
   ·exact Or.inr (by simpa using hy)
  ·rintro (hx | hx)
   ·exact⟨x,hx,Or.inl rfl⟩
   ·exact⟨-x,hx,Or.inr rfl⟩
 rw[d];exact hU.union (continuous_neg.isOpen_preimage _ hU)
lemma fc(x:S2):InjOn proj (ZS x 1):=by
 intro y hy z hz h;rcases dp.1 h with rfl | rfl
 ·rfl
 ·exfalso
  have h1:dist (-z) z<2 :=
   calc
    dist (-z) z≤dist (-z) x+dist x z:=dist_triangle _ _ _
    _ = dist (-z) x+dist z x:=by rw[dist_comm x z]
    _ < 1+1:=add_lt_add (mem_ball.1 hy) (mem_ball.1 hz)
    _ = 2:=by norm_num
  rw[gv] at h1;exact lt_irrefl _ h1
def a8(x:S2):OpenPartialHomeomorph S2 bb where
 toFun:=proj
 invFun q:=if h:q∈proj '' ZS x 1 then h.choose else x
 source:=ZS x 1
 target:=proj '' ZS x 1
 map_source' y hy:=mem_image_of_mem proj hy
 map_target' q hq:=by simp only[dif_pos hq];exact hq.choose_spec.1
 left_inv' y hy:=by
  have hq:proj y∈proj '' ZS x 1:=mem_image_of_mem proj hy;simp only[dif_pos hq]
  exact fc x hq.choose_spec.1 hy hq.choose_spec.2
 right_inv' q hq:=by simp only[dif_pos hq];exact hq.choose_spec.2
 open_source:=isOpen_ball
 open_target:=dq _ isOpen_ball
 continuousOn_toFun:=continuous_proj.continuousOn
 continuousOn_invFun:=by
  rw[continuousOn_open_iff (dq _ isOpen_ball)];intro V hV
  refine isOpen_iff_mem_nhds.2 fun q ⟨hq,aa⟩ => ?_;have hqV':hq.choose∈V:=by
   have hm:(if h:q∈proj '' ZS x 1 then h.choose else x)∈V:=aa;rwa[dif_pos hq] at hm
  set y:=hq.choose;have hyb:y∈ZS x 1:=hq.choose_spec.1;have ab:proj y=q:=hq.choose_spec.2
  have hW:IsOpen (proj '' (ZS x 1∩V)) :=dq _ (isOpen_ball.inter hV)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨y,⟨hyb,hqV'⟩,ab⟩) ?_;rintro _ ⟨z,⟨d,ac⟩,rfl⟩
  have hz:proj z∈proj '' ZS x 1:=⟨z,d,rfl⟩;refine⟨hz,?_⟩
  have k:(if h:proj z∈proj '' ZS x 1 then h.choose else x)=z :=
   (dif_pos hz).trans (fc x hz.choose_spec.1 d hz.choose_spec.2)
  show (if h:proj z∈proj '' ZS x 1 then h.choose else x)∈V
  exact k.symm▸ac
lemma dd:IsLocalHomeomorph proj:=fun x =>⟨a8 x,QV Ko,rfl⟩
private instance:Nonempty bb:=⟨proj bE⟩
private instance:CompactSpace bb :=
 isCompact_univ_iff.1 (by
  rw[<-c9.range_eq];exact isCompact_range continuous_proj)
private instance:ConnectedSpace bb :=
 {
  toNonempty:=inferInstance
  isPreconnected_univ:=by
   rw[<-image_univ_of_surjective c9]
   exact isPreconnected_univ.image proj continuous_proj.continuousOn }
private instance:T2Space bb:=by
 refine⟨fun p q k => ?_⟩;rcases c9 p with ⟨x,rfl⟩;rcases c9 q with ⟨y,rfl⟩
 have h1:x≠y:=fun h=>k (by rw[h])
 have h2:x ≠ -y:=fun h=>k (by rw[h,cE])
 set r:R:=min (dist x y) (dist x (-y))/2;have hr:0< r:=KD (KB (dist_pos.2 h1) (dist_pos.2 h2))
 refine⟨proj '' ZS x r,proj '' ZS y r,
  dq _ isOpen_ball,dq _ isOpen_ball,
  ⟨x,QV hr,rfl⟩,⟨y,QV hr,rfl⟩,?_⟩
 rw[disjoint_left];rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩;rw[mem_ball] at ha hb;have hr1:2*r≤dist x y:=by
  dsimp only[r];linarith[KA (dist x y) (dist x (-y))]
 have hr2:2*r≤dist x (-y):=by
  dsimp only[r];linarith[Kz (dist x y) (dist x (-y))]
 have d:dist x a< r:=by rwa[dist_comm]
 rcases dp.1 hab.symm with h | h
 ·rw[h] at d;linarith[dist_triangle x b y]
 ·have hnb:dist (-b) (-y)< r:=by
   change ‖-(b:E3) - -(y:E3)‖< r;have aa : -(b:E3) - -(y:E3) = -((b:E3)-(y:E3)):=by abel
   rw[aa,norm_neg];exact hb
  rw[h] at d;linarith[dist_triangle x (-b) (-y)]
private instance:ChartedSpace E2 bb :=dd.chartedSpace c9
lemma c4(d k:OpenPartialHomeomorph S2 bb)
  (ag:∀ u∈d.source,d u=proj u) (ah:∀ u∈k.source,k u=proj u)
  {p:bb} (ab:p∈d.target) (ac:p∈k.target) :
  (∀ᶠ q in nhds p,k.symm q=d.symm q)∨(∀ᶠ q in nhds p,k.symm q = -d.symm q):=by
 have aa:∀ q∈d.target∩k.target,k.symm q=d.symm q∨k.symm q = -d.symm q:=by
  rintro q ⟨ad,ae⟩;apply dp.1
  rw[<-ah _ (k.map_target ae),k.right_inv ae,<-ag _ (d.map_target ad),d.right_inv ad]
 have hd:0<dist (d.symm p) (-d.symm p):=dist_pos.2 (i5 (d.symm p)).symm
 have hmem:d.target∩k.target∈nhds p :=(d.open_target.inter k.open_target).mem_nhds ⟨ab,ac⟩
 have ak:=(d.continuousAt_symm ab).tendsto;have al:=(k.continuousAt_symm ac).tendsto
 rcases aa p ⟨ab,ac⟩ with h0 | h0
 ·left
  have af:Filter.Tendsto (fun q=>dist (k.symm q) (-d.symm q)) (nhds p)
    (nhds (dist (d.symm p) (-d.symm p))):=by
   simpa[h0] using al.dist ak.neg
  filter_upwards[hmem,af.eventually (lt_mem_nhds hd)] with q hq hq'
  exact (aa q hq).resolve_right fun h=>by simp[h] at hq'
 ·right
  have af:Filter.Tendsto (fun q=>dist (k.symm q) (d.symm q)) (nhds p)
    (nhds (dist (-d.symm p) (d.symm p))):=by
   simpa[h0] using al.dist ak
  filter_upwards[hmem,af.eventually (lt_mem_nhds (by rwa[dist_comm]))] with q hq hq'
  exact (aa q hq).resolve_left fun h=>by simp[h] at hq'
lemma dy{c:OpenPartialHomeomorph bb E2} (d:c∈atlas E2 bb) :
  ∃(x:S2) (e:OpenPartialHomeomorph S2 bb),
   (∀ u∈e.source,e u=proj u)∧c=e.symm.trans (chartAt E2 x):=by
 rcases d with ⟨p,rfl⟩;set f:=c9.hasRightInverse.choose
 exact⟨f p,(dd (f p)).choose,
  fun u _ => (Jb (dd (f p)).choose_spec.2 u).symm,rfl⟩
private instance:IsManifold (𝓡 2) ∞ bb:=by
 refine isManifold_of_contDiffOn (𝓡 2) ∞ bb ?_;intro aF aG ak al;rcases dy ak with ⟨x₁,d,am,rfl⟩
 rcases dy al with ⟨x₂,ab,an,rfl⟩;intro v hv;apply ContDiffAt.contDiffWithinAt
 have hv':v∈((d.symm.trans (chartAt E2 x₁)).symm.trans (ab.symm.trans (chartAt E2 x₂))).source:=by
  simpa using hv
 have af:v∈(chartAt E2 x₁).target:=hv'.1.1;set u₁:S2:=(chartAt E2 x₁).symm v
 have k:u₁∈d.source:=hv'.1.2;set p:bb:=d u₁;have ao:p∈d.target:=d.map_source k
 have ap:p∈ab.target:=hv'.2.1;have ad:ab.symm p∈(chartAt E2 x₂).source:=hv'.2.2
 have ag:d.symm p=u₁:=d.left_inv k
 have aa:ContinuousAt (chartAt E2 x₁).symm v :=(chartAt E2 x₁).continuousAt_symm af
 have ah:ContinuousAt (fun w:E2=>d ((chartAt E2 x₁).symm w)) v :=(d.continuousAt k).comp aa
 have ae:(chartAt E2 x₁).symm ⁻¹' d.source∈nhds v :=aa.preimage_mem_nhds (d.open_source.mem_nhds k)
 have hs':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₁).symm v :=
  (Jy v af).contMDiffAt ((chartAt E2 x₁).open_target.mem_nhds af)
 rcases c4 d ab am an ao ap with hloc | hloc
 ·have ac:u₁∈(chartAt E2 x₂).source:=by rwa[hloc.self_of_nhds,ag] at ad
  have hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂) u₁ :=
   (Jx u₁ ac).contMDiffAt ((chartAt E2 x₂).open_source.mem_nhds ac)
  refine (hc'.comp v hs').contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards[ah.eventually hloc,ae] with w hw hw2
  change chartAt E2 x₂ (ab.symm (d ((chartAt E2 x₁).symm w))) =
   chartAt E2 x₂ ((chartAt E2 x₁).symm w)
  rw[hw,d.left_inv hw2]
 ·have aE : -u₁∈(chartAt E2 x₂).source:=by rwa[hloc.self_of_nhds,ag] at ad
  have hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂) (-u₁) :=
   (Jx (-u₁) aE).contMDiffAt ((chartAt E2 x₂).open_source.mem_nhds aE)
  have aD:ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z:S2 => -z) u₁ :=(QY (E:=E3) (n:=2) (m:=∞)).contMDiffAt
  refine ((hc'.comp u₁ aD).comp v hs').contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards[ah.eventually hloc,ae] with w hw hw2
  change chartAt E2 x₂ (ab.symm (d ((chartAt E2 x₁).symm w))) =
   chartAt E2 x₂ (-((chartAt E2 x₁).symm w))
  rw[hw,d.left_inv hw2]
lemma dN:ContMDiff (𝓡 2) (𝓡 2) ∞ proj:=by
 intro x;rcases dy (chart_mem_atlas E2 (proj x)) with ⟨x₂,k,aD,ac⟩
 have af:proj x∈(k.symm.trans (chartAt E2 x₂)).source :=ac▸Kw E2 (proj x)
 have aF:proj x∈k.target:=af.1;have ab:k.symm (proj x)∈(chartAt E2 x₂).source:=af.2;set d:=a8 x
 have ad:x∈d.source:=QV Ko;have ap:∀ u∈d.source,d u=proj u:=fun _ _ => rfl
 have aE:proj x∈d.target:=d.map_source ad;have an:d.symm (proj x)=x:=d.left_inv ad
 rw[contMDiffAt_iff];refine⟨continuous_proj.continuousAt,?_⟩;apply ContDiffAt.contDiffWithinAt
 set v0:=chartAt E2 x x;have am:v0∈(chartAt E2 x).target:=(chartAt E2 x).map_source (Kw E2 x)
 have aa:(chartAt E2 x).symm v0=x:=(chartAt E2 x).left_inv (Kw E2 x)
 have hs':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x).symm v0 :=
  (Jy v0 am).contMDiffAt ((chartAt E2 x).open_target.mem_nhds am)
 have ah:ContinuousAt (fun w:E2=>proj ((chartAt E2 x).symm w)) v0 :=
  continuous_proj.continuousAt.comp ((chartAt E2 x).continuousAt_symm am)
 have ak:(chartAt E2 x).symm ⁻¹' d.source∈nhds v0 :=
  ((chartAt E2 x).continuousAt_symm am).preimage_mem_nhds
   (aa.symm▸d.open_source.mem_nhds ad)
 rcases c4 d k ap aD aE aF with hloc | hloc
 ·have al:x∈(chartAt E2 x₂).source:=by rwa[hloc.self_of_nhds,an] at ab
  have hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂) x :=
   (Jx x al).contMDiffAt ((chartAt E2 x₂).open_source.mem_nhds al)
  refine ((aa.symm▸hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂)
   ((chartAt E2 x).symm v0)).comp v0 hs').contDiffAt.congr_of_eventuallyEq ?_
  have hloc':∀ᶠ q in nhds (proj ((chartAt E2 x).symm v0)),k.symm q=d.symm q:=by rwa[aa]
  filter_upwards[ah.eventually hloc',ak] with w hw hw1
  change chartAt E2 (proj x) (proj ((chartAt E2 x).symm w)) =chartAt E2 x₂ ((chartAt E2 x).symm w)
  rw[ac];change chartAt E2 x₂ (k.symm (proj ((chartAt E2 x).symm w))) = _
  rw[hw];exact Ja (chartAt E2 x₂) (d.left_inv hw1)
 ·have ae : -x∈(chartAt E2 x₂).source:=by rwa[hloc.self_of_nhds,an] at ab
  have hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂) (-x) :=
   (Jx (-x) ae).contMDiffAt ((chartAt E2 x₂).open_source.mem_nhds ae)
  have aG:ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z:S2 => -z) x :=(QY (E:=E3) (n:=2) (m:=∞)).contMDiffAt
  have ao:ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z:S2=>chartAt E2 x₂ (-z))
    ((chartAt E2 x).symm v0):=aa.symm▸hc'.comp x aG
  refine (ao.comp v0 hs').contDiffAt.congr_of_eventuallyEq ?_
  have hloc':∀ᶠ q in nhds (proj ((chartAt E2 x).symm v0)),k.symm q = -d.symm q:=by rwa[aa]
  filter_upwards[ah.eventually hloc',ak] with w hw hw1
  change chartAt E2 (proj x) (proj ((chartAt E2 x).symm w)) =
   chartAt E2 x₂ (-((chartAt E2 x).symm w))
  rw[ac];change chartAt E2 x₂ (k.symm (proj ((chartAt E2 x).symm w))) = _
  rw[hw];exact Ja (fun z:S2=>chartAt E2 x₂ (-z)) (d.left_inv hw1)
lemma c5(x:S2) : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (a8 x).symm (a8 x).target:=by
 intro p hp;apply ContMDiffAt.contMDiffWithinAt;set aa:=a8 x
 rcases dy (chart_mem_atlas E2 p) with ⟨x₂,d,ap,k⟩
 have ag:p∈(d.symm.trans (chartAt E2 x₂)).source:=k▸Kw E2 p;have aD:p∈d.target:=ag.1
 have ab:d.symm p∈(chartAt E2 x₂).source:=ag.2;have ao:∀ u∈aa.source,aa u=proj u:=fun _ _ => rfl
 set u₁:=aa.symm p;set v0:=chartAt E2 p p
 have al:v0∈(chartAt E2 p).target:=(chartAt E2 p).map_source (Kw E2 p)
 have ah:v0∈(chartAt E2 x₂).target:=by
  have:v0=chartAt E2 x₂ (d.symm p):=by
   change chartAt E2 p p = _;rw[k];rfl
  rw[this];exact (chartAt E2 x₂).map_source ab
 have ak:(chartAt E2 x₂).symm v0=d.symm p:=by
  have:v0=chartAt E2 x₂ (d.symm p):=by
   change chartAt E2 p p = _;rw[k];rfl
  rw[this];exact (chartAt E2 x₂).left_inv ab
 have ac:(chartAt E2 p).symm v0=p:=(chartAt E2 p).left_inv (Kw E2 p)
 have hs':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 x₂).symm v0 :=
  (Jy v0 ah).contMDiffAt ((chartAt E2 x₂).open_target.mem_nhds ah)
 have ad:ContinuousAt (chartAt E2 p).symm v0:=(chartAt E2 p).continuousAt_symm al
 have ae:(chartAt E2 p).target∈nhds v0:=(chartAt E2 p).open_target.mem_nhds al;rw[contMDiffAt_iff]
 refine⟨aa.continuousAt_symm hp,?_⟩;apply ContDiffAt.contDiffWithinAt
 have hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 u₁) u₁ :=(Jx u₁ (Kw E2 u₁)).contMDiffAt
   ((chartAt E2 u₁).open_source.mem_nhds (Kw E2 u₁))
 rcases c4 d aa ap ao aD hp with hloc | hloc
 ·have heq:(chartAt E2 x₂).symm v0=u₁:=ak.trans hloc.self_of_nhds.symm
  refine ((heq.symm▸hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 u₁)
   ((chartAt E2 x₂).symm v0)).comp v0 hs').contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards[ad.eventually (ac.symm▸hloc),ae] with w hw am
  have hw_t':w∈(d.symm.trans (chartAt E2 x₂)).target:=k▸am
  change chartAt E2 u₁ (aa.symm ((chartAt E2 p).symm w)) =chartAt E2 u₁ ((chartAt E2 x₂).symm w)
  rw[hw,k];change chartAt E2 u₁ (d.symm (d ((chartAt E2 x₂).symm w))) = _;rw[d.left_inv hw_t'.2]
 ·have heq:(chartAt E2 x₂).symm v0 = -u₁:=by
   rw[ak];have h0:u₁ = -d.symm p:=hloc.self_of_nhds;rw[h0,Km]
  have aE:ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z:S2 => -z) (-u₁) :=(QY (E:=E3) (n:=2) (m:=∞)).contMDiffAt
  have an:ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z:S2=>chartAt E2 u₁ (-z))
    ((chartAt E2 x₂).symm v0) :=
   heq.symm▸((Km u₁).symm▸hc':ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E2 u₁)
    (- -u₁)).comp (-u₁) aE
  refine (an.comp v0 hs').contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards[ad.eventually (ac.symm▸hloc),ae] with w hw am
  have hw_t':w∈(d.symm.trans (chartAt E2 x₂)).target:=k▸am
  change chartAt E2 u₁ (aa.symm ((chartAt E2 p).symm w)) =chartAt E2 u₁ (-((chartAt E2 x₂).symm w))
  rw[hw,k];change chartAt E2 u₁ (-d.symm (d ((chartAt E2 x₂).symm w))) = _;rw[d.left_inv hw_t'.2]
lemma a0:aK (𝓡 2) proj where
 surj:=c9
 smooth:=dN
 local_inv x:=⟨a8 x,QV Ko,
  fun _ _ => rfl,c5 x⟩
def bC(x:S2):KK (𝓡 2) x→L[R]E3 :=mfderiv (𝓡 2) 𝓘(R,E3) (QD:S2->E3) x
lemma bx(x:S2):Injective (bC x) :=injective_mvfderiv_subtypeVal_sphere x
lemma fQ(x:S2):range (bC x)=((R ∙ (x:E3))ᗮ : Set E3):=by
 have h:=Ja SetLike.coe (range_mvfderiv_subtypeVal (n:=2) x);exact h
lemma ca(x:S2) (u:KK (𝓡 2) x) : ⟪bC x u,(x:E3)⟫ = 0:=by
 have h:bC x u∈(R ∙ (x:E3))ᗮ:=by
  change bC x u∈((R ∙ (x:E3))ᗮ : Set E3);rw[<-fQ];exact mem_range_self u
 rw[Yl] at h;exact h
def bK(x v:E3):E3:=v-⟪v,x⟫ • x
lemma eU(x:S2) (v:E3):bK (x:E3) v∈range (bC x):=by
 rw[fQ];change bK (x:E3) v∈(R ∙ (x:E3))ᗮ;rw[Yl];rw[bK,Jk,Jm,e0,QF,Ka,Kk]
lemma fu(x:S2) {v:E3} (hv:⟪v,(x:E3)⟫ = 0):bK (x:E3) v=v:=by simp[bK,hv]
def aw(V:∀ x:S2,KK (𝓡 2) x) (x:S2):E3:=bC x (V x)
def dt(v:S2->E3) (x:S2):KK (𝓡 2) x :=(QI (bC x).toLinearMap (bx x)).symm
  ⟨bK (x:E3) (v x),eU x (v x)⟩
lemma ea(v:S2->E3) (x:S2) : bC x (dt v x)=bK (x:E3) (v x) :=Ja QD ((QI (bC x).toLinearMap
  (bx x)).apply_symm_apply ⟨bK (x:E3) (v x),eU x (v x)⟩)
lemma fd(V:∀ x:S2,KK (𝓡 2) x) (x:S2) : dt (aw V) x=V x :=bx x ((ea _ x).trans (fu x (ca x (V x))))
lemma be{V:∀ x:S2,KK (𝓡 2) x} (hV:QL (𝓡 2) V):ContMDiff (𝓡 2) 𝓘(R,E3) ∞ (aw V) :=
 bQ (Jw (E:=E3) (n:=2)) hV
def bY(y:E3):S2 :=if hy:y=0 then bE
 else ⟨‖y‖⁻¹ • y,by simp[norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
lemma dJ(x:S2):bY (x:E3)=x:=by
 ext;simp[bY,d7 x,eH x]
lemma fD{y:E3} (hy:y≠0):bY (-y) = -bY y:=by
 ext;simp[bY,hy]
lemma cm:ContMDiffOn 𝓘(R,E3) (𝓡 2) ∞ bY {(0:E3)}ᶜ:=by
 have hg:ContMDiffOn 𝓘(R,E3) 𝓘(R,E3) ∞ (fun y:E3=>‖y‖⁻¹ • y) {(0:E3)}ᶜ:=by
  intro y hy;have ab:y≠0:=mem_compl_singleton_iff.1 hy
  exact (((contDiffAt_norm R ab).inv (norm_ne_zero_iff.2 ab)).smul
   contDiffAt_id).contMDiffAt.contMDiffWithinAt
 intro y hy
 let U:TopologicalSpace.Opens E3:=⟨{(0:E3)}ᶜ,isOpen_compl_singleton⟩
 have ac:ContMDiff 𝓘(R,E3) 𝓘(R,E3) ∞ (fun z:U=>‖(z:E3)‖⁻¹ • (z:E3)):=fun z =>
  ((hg z.1 z.2).contMDiffAt (isOpen_compl_singleton.mem_nhds z.2)).comp z
   (contMDiff_subtype_val z)
 have k:ContMDiff 𝓘(R,E3) (𝓡 2) ∞ (fun z:U=>bY (z:E3)):=by
  refine (ContMDiff.codRestrict_sphere (E:=E3) (n:=2) ac ?_).congr ?_
  ·intro z;simp[norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.2 (mem_compl_singleton_iff.1 z.2))]
  ·intro z;ext;simp[bY,mem_compl_singleton_iff.1 z.2]
 let d:E3->U:=fun w =>
  if hw:w∈({(0:E3)}ᶜ : Set E3) then ⟨w,hw⟩ else ⟨y,hy⟩
 have aa:ContMDiffAt 𝓘(R,E3) 𝓘(R,E3) ∞ d y:=by
  rw[contMDiffAt_iff];refine⟨?_,?_⟩
  ·rw[Topology.IsInducing.subtypeVal.continuousAt_iff];refine continuousAt_id.congr ?_
   filter_upwards[isOpen_compl_singleton.mem_nhds hy] with w hw
   change w=(d w:E3);dsimp only[d];rw[dif_pos hw]
  ·apply ContDiffAt.contDiffWithinAt;refine contDiffAt_id.congr_of_eventuallyEq ?_
   filter_upwards[isOpen_compl_singleton.mem_nhds hy] with w hw
   change (d w:E3)=w;dsimp only[d];rw[dif_pos hw]
 refine (((k (d y)).comp y aa).congr_of_eventuallyEq ?_).contMDiffWithinAt
 filter_upwards[isOpen_compl_singleton.mem_nhds hy] with w hw
 symm;change bY (d w:E3)=bY w;dsimp only[d];rw[dif_pos hw]
lemma dW{v:S2->E3} (hv:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ v) : QL (𝓡 2) (dt v):=by
 have d:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ (QD:S2->E3):=Jw;set w:S2->E3:=fun x=>bK (x:E3) (v x)
 have hw:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ w:=hv.sub ((cw hv d).smul d)
 have ab:ContMDiff (𝓡 2) 𝓘(R,E3).tangent ∞
   (fun x:S2=>(⟨(x:E3),w x⟩:TangentBundle 𝓘(R,E3) E3)) :=
  fun y=>(Q9 (F:=E3) (E:=KK 𝓘(R,E3))).2
   ⟨d y,by simpa using hw y⟩
 intro x
 have ah:(x:E3)∈({(0:E3)}ᶜ : Set E3):=d7 x
 have ag:=br cm isOpen_compl_singleton ah (w x)
 refine (ag.comp x (ab x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
 have ac:(z:E3)∈({(0:E3)}ᶜ : Set E3):=d7 z
 have ad:MDifferentiableAt 𝓘(R,E3) (𝓡 2) bY (z:E3) :=(((cm (z:E3) ac).contMDiffAt
   (isOpen_compl_singleton.mem_nhds ac)).mdifferentiableAt o)
 have aa:=J6 z ad (d.contMDiffAt.mdifferentiableAt o);have ae:bY∘(QD:S2->E3)=id:=funext dJ
 rw[ae,J8] at aa
 have k:mfderiv 𝓘(R,E3) (𝓡 2) bY (z:E3) (bC z (dt v z)) =dt v z:=(Ja (fun L=>L (dt v z)) aa).symm
 rw[ea] at k;have af:bY (z:E3)=z:=dJ z;simp only[Z0,tangentMap]
 symm
 change (⟨bY (z:E3),mfderiv 𝓘(R,E3) (𝓡 2) bY (z:E3) (w z)⟩ :
  TangentBundle (𝓡 2) S2)=⟨z,dt v z⟩
 revert k
 change ∀(_ : mfderiv 𝓘(R,E3) (𝓡 2) bY (z:E3) (w z)=dt v z),_
 generalize mfderiv 𝓘(R,E3) (𝓡 2) bY (z:E3) (w z)=u
 revert u;rw[af];rintro u rfl;rfl
def b8(x:S2):S2 := -x
lemma a7:aK (𝓡 2) b8 where
 surj x:=⟨-x,Km x⟩
 smooth:=QY
 local_inv _ :=
  let e:OpenPartialHomeomorph S2 S2 :=
   {
    toFun:=b8
    invFun:=b8
    source:=univ
    target:=univ
    map_source':=fun _ _ => trivial
    map_target':=fun _ _ => trivial
    left_inv':=fun y _ => Km y
    right_inv':=fun y _ => Km y
    open_source:=KH
    open_target:=KH
    continuousOn_toFun:=continuous_neg.continuousOn
    continuousOn_invFun:=continuous_neg.continuousOn }
  ⟨e,trivial,fun _ _ => rfl,(QY (E:=E3) (n:=2)).contMDiffOn⟩
lemma ei(x:S2) (u:KK (𝓡 2) x) : bC (-x) (mfderiv (𝓡 2) (𝓡 2) b8 x u) = -bC x u:=by
 have k:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ (QD:S2->E3):=Jw
 have hc:=J6 x (k.contMDiffAt.mdifferentiableAt o)
  (a7.smooth.contMDiffAt.mdifferentiableAt o)
 have ac:(QD:S2->E3)∘b8=Neg.neg∘(QD:S2->E3):=rfl;rw[ac] at hc
 have ab:=J6 x ((contDiff_neg:ContDiff R ∞
   (Neg.neg:E3->E3)).contMDiff.contMDiffAt.mdifferentiableAt o)
  (k.contMDiffAt.mdifferentiableAt o)
 have aa:=((JN (𝕜:=R) (x:E3)).neg).hasMFDerivAt.mfderiv
 have ad:mfderiv 𝓘(R,E3) 𝓘(R,E3) (Neg.neg:E3->E3) (x:E3) = -Zi R E3:=aa
 have d:bC (-x) (mfderiv (𝓡 2) (𝓡 2) b8 x u) =
   (mfderiv 𝓘(R,E3) 𝓘(R,E3) (Neg.neg:E3->E3) (x:E3)) (bC x u) :=
  Ja (fun L=>L u) (hc.symm.trans ab)
 rw[ad] at d;exact d
lemma cI(x:S2) (w:KK (𝓡 2) (proj x)) : bC (-x) ((a0.dEquiv (-x)).symm (by rw[cE];exact w)) =
   -bC x ((a0.dEquiv x).symm w):=by
 set u:=(a0.dEquiv x).symm w
 suffices h:(a0.dEquiv (-x)).symm (by rw[cE];exact w) =
   mfderiv (𝓡 2) (𝓡 2) b8 x u by
  rw[h,ei]
 apply (a0.dEquiv (-x)).injective;have hL:=(a0.dEquiv (-x)).apply_symm_apply (by rw[cE];exact w)
 have hR:=a0.dEquiv_apply (-x) (mfderiv (𝓡 2) (𝓡 2) b8 x u);rw[hL,hR]
 have hc:=J6 x (dN.contMDiffAt.mdifferentiableAt o)
  (a7.smooth.contMDiffAt.mdifferentiableAt o)
 have aa:proj∘b8=proj:=funext cE
 have hu:mfderiv (𝓡 2) (𝓡 2) proj x u=w :=(a0.dEquiv_apply x u).symm.trans
   ((a0.dEquiv x).apply_symm_apply w)
 have d:=(Ja (fun L=>L u) hc).symm;simp only[Z5] at d;apply eq_of_heq
 have h1:HEq (mfderiv (𝓡 2) (𝓡 2) (proj∘b8) x u)
   (mfderiv (𝓡 2) (𝓡 2) proj x u):=by
  have k:∀(g:S2->bb),g=proj →
    HEq (mfderiv (𝓡 2) (𝓡 2) g x u) (mfderiv (𝓡 2) (𝓡 2) proj x u):=by rintro _ rfl;rfl
  exact k _ aa
 have h2:HEq (by rw[cE];exact w:KK (𝓡 2) (proj (-x))) w:=by
  generalize (cE x:proj (-x)=proj x)=hp
  revert hp;generalize proj (-x)=q₁;generalize proj x=q₂;rintro rfl;rfl
 exact h2.trans ((heq_of_eq hu.symm).trans (h1.symm.trans (heq_of_eq d.symm)))
lemma cs{f:S2->E3} {x:S2} (hf:MDifferentiableAt (𝓡 2) 𝓘(R,E3) f x) (a:E3) (v:KK (𝓡 2) x) :
  ch (𝓡 2) (fun y=>⟪f y,a⟫) x v=⟪ch (𝓡 2) f x v,a⟫:=by
 rw[cq hf mdifferentiableAt_const v,fC,Jp,K5]
lemma fw{V W:∀ x:S2,KK (𝓡 2) x} (hV:QL (𝓡 2) V) (hW:QL (𝓡 2) W) (x:S2) : aw (Ya (𝓡 2) V W) x =
   ch (𝓡 2) (aw W) x (V x) -
    ch (𝓡 2) (aw V) x (W x):=by
 have k:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ (QD:S2->E3):=Jw;apply KC R;intro a;set f:S2->R:=fun y=>⟪(y:E3),a⟫
 have hf:ContMDiff (𝓡 2) 𝓘(R,R) ∞ f:=cw k Jv
 have aa:∀(U:∀ y:S2,KK (𝓡 2) y) (y:S2),
   QT (𝓡 2) U f y=⟪aw U y,a⟫:=fun U y =>
  cs ((k y).mdifferentiableAt o) a (U y)
 have d:=e6 (G:=E2) hV hW hf x;rw[aa] at d
 rw[show QT (𝓡 2) W f=fun y=>⟪aw W y,a⟫ from funext (aa W),
  show QT (𝓡 2) V f=fun y=>⟪aw V y,a⟫ from funext (aa V)] at d
 rw[Jk,<-cs ((be hW x).mdifferentiableAt o) a (V x),<-cs ((be hV x).mdifferentiableAt o) a (W x)]
 exact d
def bD(V W:∀ x:S2,KK (𝓡 2) x) (x:S2):KK (𝓡 2) x :=dt (fun y=>ch (𝓡 2) (aw W) y (V y)) x
lemma bL(V W:∀ x:S2,KK (𝓡 2) x) (x:S2) : aw (bD V W) x = bK (x:E3) (ch (𝓡 2) (aw W) x (V x)) :=
 ea _ x
def cz:QK (𝓡 2) S2 where
 inner x :=
  {
   toFun u :=
    {
     toFun v:=⟪bC x u,bC x v⟫
     map_add' v₁ v₂:=by rw[map_add,Jj]
     map_smul' c v:=by rw[map_smul,Jn];rfl }
   map_add' u₁ u₂:=by ext v;change ⟪bC x (u₁+u₂),_⟫ = _ + _;rw[map_add,Ji];rfl
   map_smul' c u:=by ext v;change ⟪bC x (c•u),_⟫ = c * _;rw[map_smul,Jm,QF];rfl }
 symm x u v:=Jf (bC x v) (bC x u)
 pos x u hu:=real_inner_self_pos.2 fun h=>hu (bx x (h.trans (map_zero _).symm))
 smooth _ _ hV hW:=cw (be hV) (be hW)
lemma ie:QM (𝓡 2) cz bD:=by
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro V W hV hW;exact dW (bQ (be hW) hV)
 ·intro V₁ V₂ W _ _ _ x;apply bx x;rw[map_add]
  change aw (bD (V₁+V₂) W) x =aw (bD V₁ W) x+aw (bD V₂ W) x
  have hm:ch (𝓡 2) (aw W) x (V₁ x+V₂ x) =
    ch (𝓡 2) (aw W) x (V₁ x)+ch (𝓡 2) (aw W) x (V₂ x):=map_add _ _ _
  simp only[bL,Ql,hm,bK,Ji,add_smul];abel
 ·intro f V W _ _ _ x;apply bx x;rw[map_smul];change aw (bD (fun p=>f p•V p) W) x=f x•aw (bD V W) x
  have hm:ch (𝓡 2) (aw W) x (f x•V x)=f x•ch (𝓡 2) (aw W) x (V x) :=map_smul _ _ _
  simp only[bL,hm,bK,Jm,QF,Kh,mul_smul]
 ·intro V W₁ W₂ _ hW₁ hW₂ x;apply bx x;rw[map_add]
  have d:aw (W₁+W₂)=aw W₁+aw W₂:=funext fun y=>map_add (bC y) _ _
  change aw (bD V (W₁+W₂)) x =aw (bD V W₁) x+aw (bD V W₂) x
  rw[bL,d,iB ((be hW₁ x).mdifferentiableAt o) ((be hW₂ x).mdifferentiableAt o)]
  simp only[bL,bK,Ji,add_smul];abel
 ·intro V f W _ hf hW x;apply bx x;rw[map_add,map_smul,map_smul]
  have ab:aw (fun p=>f p•W p)=fun p=>f p•aw W p :=funext fun y=>map_smul (bC y) _ _
  change aw (bD V (fun p=>f p•W p)) x =QT (𝓡 2) V f x•aw W x+f x•aw (bD V W) x
  rw[bL,ab,dI ((hf x).mdifferentiableAt o) ((be hW x).mdifferentiableAt o) (V x)]
  have ae:⟪aw W x,(x:E3)⟫ = 0:=ca x (W x);simp only[bL,bK,Ji,Jm,QF,ae,K8,K7,Kh,mul_smul]
  change ch (𝓡 2) f x (V x)•aw W x+f x•ch (𝓡 2) (aw W) x (V x) - _ =
   ch (𝓡 2) f x (V x)•aw W x+(f x•ch (𝓡 2) (aw W) x (V x) - _)
  abel
 ·intro V W hV hW x;apply bx x;rw[map_sub];change aw (bD V W) x-aw (bD W V) x =aw (Ya (𝓡 2) V W) x
  rw[bL,bL];have k:∀ a b:E3,bK (x:E3) a-bK (x:E3) b=bK (x:E3) (a-b):=by
   intro a b;simp only[bK,Jk,sub_smul];abel
  rw[k,<-fw hV hW x];exact fu x (ca x _)
 ·intro U V W _ hV hW x
  change ch (𝓡 2) (fun p=>⟪aw V p,aw W p⟫) x (U x) =⟪aw (bD U V) x,aw W x⟫ + ⟪aw V x,aw (bD U W) x⟫
  rw[cq ((be hV x).mdifferentiableAt o) ((be hW x).mdifferentiableAt o) (U x),bL,bL]
  have ac:⟪aw V x,(x:E3)⟫ = 0:=ca x (V x);have ad:⟪(x:E3),aw W x⟫ = 0:=by
   rw[Jf];exact ca x (W x)
  simp only[bK,Jk,Jl,Jm,Jn,QF,ac,ad,K8,Kl]
lemma gg(x:S2) {U V:∀ y:S2,KK (𝓡 2) y} (hU:QL (𝓡 2) U) (hV:QL (𝓡 2) V) :
  cz.inner x (QS (𝓡 2) bD U V V x) (U x) =cz.inner x (U x) (U x)*cz.inner x (V x) (V x) -
    cz.inner x (U x) (V x)^2:=by
 have d:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ (QD:S2->E3):=Jw;set u:=aw U;set v:=aw V
 have hu:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ u:=be hU;have hv:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ v:=be hV
 have ad:∀(W:∀ y:S2,KK (𝓡 2) y) (y:S2),
   ⟪ch (𝓡 2) v y (W y),(y:E3)⟫ = -⟪v y,aw W y⟫:=by
  intro W y;have h0:ch (𝓡 2) (fun z:S2=>⟪v z,(z:E3)⟫) y (W y)=0:=by
   have ak:(fun z:S2=>⟪v z,(z:E3)⟫)=fun _ => (0:R) :=funext fun z=>ca z (V z);rw[ak,fC]
  rw[cq ((hv y).mdifferentiableAt o) ((d y).mdifferentiableAt o) (W y)] at h0
  change ⟪ch (𝓡 2) v y (W y),(y:E3)⟫ + ⟪v y,aw W y⟫ = 0 at h0;linarith
 have af:∀(W:∀ y:S2,KK (𝓡 2) y),
   aw (bD W V)=fun y =>
    ch (𝓡 2) v y (W y)+⟪v y,aw W y⟫ • (y:E3):=fun W=>by
  ext y;rw[bL];simp[bK,v,ad W y,sub_neg_eq_add]
 set a:E3:=u x;have ab:⟪(x:E3),a⟫ = 0:=by rw[Jf];exact ca x (U x)
 set φ:S2->R:=fun z=>⟪v z,a⟫;have al:ContMDiff (𝓡 2) 𝓘(R,R) ∞ φ:=cw hv Jv
 have k:∀(W₁ W₂:∀ y:S2,KK (𝓡 2) y),
   QL (𝓡 2) W₂ →
   ⟪aw (bD W₁ (bD W₂ V)) x,a⟫ =QT (𝓡 2) W₁ (QT (𝓡 2) W₂ φ) x +
     ⟪v x,aw W₂ x⟫ * ⟪aw W₁ x,a⟫:=by
  intro W₁ W₂ hW₂;have ae:=bQ hv hW₂;have hf:=cw hv (be hW₂);rw[bL,af W₂]
  simp only[bK,Jk,Jm,QF,ab,K8,Kl]
  have ah:MDifferentiableAt (𝓡 2) 𝓘(R,E3)
    (fun y:S2=>⟪v y,aw W₂ y⟫ • (y:E3)) x :=
   ((hf.smul d) x).mdifferentiableAt o
  rw[fr ((ae x).mdifferentiableAt o) ah,Ji,
   dI ((hf x).mdifferentiableAt o) ((d x).mdifferentiableAt o) (W₁ x),
   Ji,Jm,Jm]
  simp only[QF,ab,K8,K7];congr 1;rw[<-cs ((ae x).mdifferentiableAt o) a (W₁ x)]
  change QT (𝓡 2) W₁ (fun y=>⟪ch (𝓡 2) v y (W₂ y),a⟫) x = _;congr 2;ext y
  exact (cs ((hv y).mdifferentiableAt o) a (W₂ y)).symm
 have ag:⟪aw (bD (Ya (𝓡 2) U V) V) x,a⟫ =
   QT (𝓡 2) (Ya (𝓡 2) U V) φ x:=by
  rw[bL];simp only[bK,Jk,Jm,QF,ab,K8,Kl];exact (cs ((hv x).mdifferentiableAt o) a _).symm
 have ac:=e6 (G:=E2) hU hV al x
 show ⟪bC x (QS (𝓡 2) bD U V V x),a⟫ =⟪u x,u x⟫ * ⟪v x,v x⟫ - ⟪u x,v x⟫ ^ 2
 unfold QS;rw[map_sub,map_sub]
 change ⟪aw (bD U (bD V V)) x-aw (bD V (bD U V)) x -aw (bD (Ya (𝓡 2) U V) V) x,a⟫ =
  ⟪u x,u x⟫ * ⟪v x,v x⟫ - ⟪u x,v x⟫ ^ 2
 rw[Jk,Jk,k U V hV,k V U hU,ag,ac];have aa:⟪v x,u x⟫ = ⟪u x,v x⟫:=Jf _ _;simp only[a,u,v] at aa ⊢
 rw[aa];ring
lemma fo{V W:∀ x:S2,KK (𝓡 2) x} (hW:QL (𝓡 2) W) (x:S2) : bD (Y9 (𝓡 2) (𝓡 2) b8 V)
   (Y9 (𝓡 2) (𝓡 2) b8 W) x =
   Y9 (𝓡 2) (𝓡 2) b8 (bD V W) x:=by
 have k:∀(U:∀ y:S2,KK (𝓡 2) y) (y:S2),
   aw (Y9 (𝓡 2) (𝓡 2) b8 U) y = -aw U (-y):=by
  intro U y;have h1:=ei y (Y9 (𝓡 2) (𝓡 2) b8 U y);rw[a7.pullback_eq,<-a7.dEquiv_apply,Zk] at h1
  rw[<-a7.pullback_eq] at h1;have h2:aw U (-y) = -aw (Y9 (𝓡 2) (𝓡 2) b8 U) y:=h1
  exact neg_eq_iff_eq_neg.1 h2.symm
 apply bx x;change aw _ x=aw _ x;rw[bL,k (bD V W) x,bL]
 have ac:aw (Y9 (𝓡 2) (𝓡 2) b8 W) =Neg.neg∘aw W∘b8:=funext (k W)
 have ad:ch (𝓡 2) (aw (Y9 (𝓡 2) (𝓡 2) b8 W)) x
   (Y9 (𝓡 2) (𝓡 2) b8 V x) =
   -ch (𝓡 2) (aw W) (-x) (V (-x)):=by
  have d:=((JN (𝕜:=R) (aw W (-x))).neg).hasMFDerivAt.mfderiv
  have aa:=J6 x
   ((contDiff_neg:ContDiff R ∞ (Neg.neg:E3->E3)).contMDiff.contMDiffAt.mdifferentiableAt
    o)
   (((be hW).comp a7.smooth x).mdifferentiableAt o)
  have ab:=J6 x ((be hW (b8 x)).mdifferentiableAt o)
   ((a7.smooth x).mdifferentiableAt o)
  have hv:mfderiv (𝓡 2) (𝓡 2) b8 x (Y9 (𝓡 2) (𝓡 2) b8 V x) =
    V (b8 x):=by
   rw[a7.pullback_eq,<-a7.dEquiv_apply,Zk]
  unfold ch;rw[ac,aa,ab];simp only[Z5,hv]
  exact Ja (fun L=>L (mfderiv (𝓡 2) 𝓘(R,E3) (aw W) (b8 x) (V (b8 x)))) d
 rw[ad]
 change bK (x:E3) (-ch (𝓡 2) (aw W) (-x) (V (-x))) = -bK (-(x:E3)) (ch (𝓡 2) (aw W) (-x) (V (-x)))
 simp only[bK,Jq,Jr,Ki,neg_smul,Km,sub_neg_eq_add];abel
def cj(p:bb):S2:=surjInv c9 p
lemma cl(p:bb):proj (cj p)=p:=surjInv_eq c9 p
def ci(p:bb):KK (𝓡 2) (cj p) ≃L[R] KK (𝓡 2) p :=cl p▸a0.dEquiv (cj p)
lemma eV{x:S2} {p:bb} (h:proj x=p) (u:KK (𝓡 2) p) : (h▸a0.dEquiv x :
   KK (𝓡 2) x ≃L[R] KK (𝓡 2) p).symm u =
  (a0.dEquiv x).symm (by rw[h];exact u):=by
 subst h;rfl
lemma ff(x:S2) (u v:KK (𝓡 2) (proj x)) : cz.inner (cj (proj x)) ((ci (proj x)).symm u)
   ((ci (proj x)).symm v) =
  cz.inner x ((a0.dEquiv x).symm u)
   ((a0.dEquiv x).symm v):=by
 have k:(ci (proj x)).symm u =(a0.dEquiv (cj (proj x))).symm (by rw[cl];exact u) :=
  eV (cl (proj x)) u
 have aa:(ci (proj x)).symm v =(a0.dEquiv (cj (proj x))).symm (by rw[cl];exact v) :=
  eV (cl (proj x)) v
 rw[k,aa]
 have d:∀(y:S2) (heq:proj y=proj x),
   cz.inner y ((a0.dEquiv y).symm (by rw[heq];exact u))
    ((a0.dEquiv y).symm (by rw[heq];exact v)) =
   cz.inner x ((a0.dEquiv x).symm u)
    ((a0.dEquiv x).symm v):=by
  intro y heq;rcases dp.1 heq with rfl | rfl
  ·rfl
  ·change ⟪bC (-x) _,bC (-x) _⟫ = ⟪bC x _,bC x _⟫;rw[cI,cI,Jq,Jr,Km]
 exact d (cj (proj x)) (cl (proj x))
def fq:QK (𝓡 2) bb where
 inner p:=(cz.inner (cj p)).compl₁₂
  (ci p).symm.toLinearMap (ci p).symm.toLinearMap
 symm _ _ _:=cz.symm _ _ _
 pos p u hu:=cz.pos _ _ fun h=>hu ((ci p).symm.injective (by simpa using h))
 smooth V W hV hW:=by
  rw[a0.smooth_fun_iff]
  have d:(fun p=>cz.inner (cj p) ((ci p).symm (V p))
    ((ci p).symm (W p)))∘proj =
    fun x:S2=>cz.inner x (Y9 (𝓡 2) (𝓡 2) proj V x)
     (Y9 (𝓡 2) (𝓡 2) proj W x):=by
   ext x;simp only[Z0,ff,a0.pullback_eq]
  exact (cz.smooth _ _ (a0.smooth_pullback hV)
   (a0.smooth_pullback hW)).congr fun x=>Jb d x
lemma e4(x:S2) (u v:KK (𝓡 2) (proj x)) : fq.inner (proj x) u v = cz.inner x ((a0.dEquiv x).symm u)
    ((a0.dEquiv x).symm v) :=
 ff x u v
def ck(V W:∀ p:bb,KK (𝓡 2) p) (p:bb):KK (𝓡 2) p :=ci p (bD (Y9 (𝓡 2) (𝓡 2) proj V)
  (Y9 (𝓡 2) (𝓡 2) proj W) (cj p))
lemma dK(U:∀ p:bb,KK (𝓡 2) p) : Y9 (𝓡 2) (𝓡 2) b8 (Y9 (𝓡 2) (𝓡 2) proj U) =
   Y9 (𝓡 2) (𝓡 2) proj U:=by
 ext x;apply bx x
 have h1:=ei x (Y9 (𝓡 2) (𝓡 2) b8
  (Y9 (𝓡 2) (𝓡 2) proj U) x)
 rw[a7.pullback_eq,<-a7.dEquiv_apply,Zk] at h1
 change bC (-x) (Y9 (𝓡 2) (𝓡 2) proj U (-x)) = _ at h1;rw[a0.pullback_eq] at h1
 have h2:=cI x (U (proj x));have heq:U (proj (-x))=(by rw[cE];exact U (proj x)):=by
  generalize (cE x:proj (-x)=proj x)=hp
  revert hp;generalize proj (-x)=q₁;generalize proj x=q₂;rintro rfl;rfl
 rw[heq,h2,<-a7.pullback_eq,<-a0.pullback_eq] at h1;exact neg_injective h1.symm
lemma b1{V W:∀ p:bb,KK (𝓡 2) p} (hW:QL (𝓡 2) W) (x:S2) : Y9 (𝓡 2) (𝓡 2) proj (ck V W) x =
   bD (Y9 (𝓡 2) (𝓡 2) proj V)
    (Y9 (𝓡 2) (𝓡 2) proj W) x:=by
 set V':=Y9 (𝓡 2) (𝓡 2) proj V;set W':=Y9 (𝓡 2) (𝓡 2) proj W;rw[a0.pullback_eq]
 have k:∀{y:S2} {q:bb} (hp:proj y=q) (u:KK (𝓡 2) y),
   (hp▸a0.dEquiv y :
    KK (𝓡 2) y ≃L[R] KK (𝓡 2) q) u =
   (by rw[<-hp];exact a0.dEquiv y u):=by
  rintro y _ rfl _;rfl
 have hn:ck V W (proj x) =
   (by
     rw[<-cl (proj x)];
     exact a0.dEquiv (cj (proj x))
      (bD V' W' (cj (proj x)))) :=
  k (cl (proj x)) _
 rw[hn]
 have ab:∀(y:S2) (heq:proj y=proj x),
   (a0.dEquiv x).symm
    (by rw[<-heq];exact a0.dEquiv y (bD V' W' y)) =
   bD V' W' x:=by
  intro y heq;rcases dp.1 heq with rfl | rfl
  ·exact (a0.dEquiv y).symm_apply_apply _
  ·apply bx x;set z:=bD V' W' (-x)
   have ad:bC x ((a0.dEquiv x).symm
     (by rw[<-heq];exact a0.dEquiv (-x) z)) = -bC (-x) z:=by
    set q:=a0.dEquiv (-x) z;have h2:=cI (-x) q
    have hq:(a0.dEquiv (-x)).symm q=z :=(a0.dEquiv (-x)).symm_apply_apply z;rw[hq] at h2
    have ae : - -x=x:=Km x
    have ac:bC (- -x) ((a0.dEquiv (- -x)).symm
      (by rw[cE];exact q)) =
      bC x ((a0.dEquiv x).symm (by rw[<-heq];exact q)):=by
     have aa:∀(a:S2) (ha:a=x) (hp:proj a=proj (-x)),
       bC a ((a0.dEquiv a).symm (by rw[hp];exact q)) =
       bC x ((a0.dEquiv x).symm (by rw[<-heq];exact q)):=by
      rintro a rfl _;rfl
     exact aa (- -x) ae (cE (-x))
    rw[<-ac,h2]
   rw[ad]
   have d:=fo (V:=V') (W:=W')
    (a0.smooth_pullback hW) x
   rw[dK,dK] at d;rw[d];have ha:=ei x (Y9 (𝓡 2) (𝓡 2) b8 (bD V' W') x)
   rw[a7.pullback_eq,<-a7.dEquiv_apply,Zk] at ha;rw[<-a7.pullback_eq] at ha
   change bC (-x) z = _ at ha;rw[ha,Km]
 exact ab (cj (proj x)) (cl (proj x))
lemma d9(f:bb->R) (U:∀ p:bb,KK (𝓡 2) p) : Y9 (𝓡 2) (𝓡 2) proj (fun q=>f q•U q) =
   fun x=>f (proj x)•Y9 (𝓡 2) (𝓡 2) proj U x:=by
 ext x;simp[a0.pullback_eq,map_smul]
lemma gh{W₁ W₂:∀ p:bb,KK (𝓡 2) p} (hW₁:QL (𝓡 2) W₁) (hW₂:QL (𝓡 2) W₂) : QL (𝓡 2) (W₁+W₂):=by
 have d:=a0;apply d.smooth_vf_of_pullback;rw[VectorField.mpullback_add]
 have hs:=dW ((be (d.smooth_pullback hW₁)).add
  (be (d.smooth_pullback hW₂)))
 refine fun y=>(hs y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
 refine Ja (fun u=>(⟨z,u⟩:TangentBundle (𝓡 2) S2)) ?_
 rw[<-fd (Y9 (𝓡 2) (𝓡 2) proj W₁ + Y9 (𝓡 2) (𝓡 2) proj W₂) z];congr 1;ext t;simp[aw]
lemma fY{f:bb->R} (hf:ContMDiff (𝓡 2) 𝓘(R,R) ∞ f) {W:∀ p:bb,KK (𝓡 2) p} (hW:QL (𝓡 2) W) :
  QL (𝓡 2) (fun p=>f p•W p):=by
 have d:=a0;apply d.smooth_vf_of_pullback;rw[d9]
 have hs:=dW ((hf.comp d.smooth).smul
  (be (d.smooth_pullback hW)))
 refine fun y=>(hs y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
 refine Ja (fun u=>(⟨z,u⟩:TangentBundle (𝓡 2) S2)) ?_;change f (proj z)•Y9 (𝓡 2) (𝓡 2) proj W z = _
 rw[<-fd (fun t=>f (proj t)•Y9 (𝓡 2) (𝓡 2) proj W t) z];congr 1;ext t;simp[aw]
lemma hP:QM (𝓡 2) fq ck:=by
 have d:=a0
 have k:∀{A B:∀ p:bb,KK (𝓡 2) p},
   (∀ x:S2,Y9 (𝓡 2) (𝓡 2) proj A x =
    Y9 (𝓡 2) (𝓡 2) proj B x)->∀ p,A p=B p:=by
  intro A B h p;rcases d.surj p with ⟨x,rfl⟩
  exact (d.dEquiv x).symm.injective (by simpa only [d.pullback_eq] using h x)
 rcases ie with ⟨h1,h2,h3,h4,h5,h6,h7⟩;refine⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro V W hV hW;apply d.smooth_vf_of_pullback
  rw[show Y9 (𝓡 2) (𝓡 2) proj (ck V W) = _ from funext (b1 hW)]
  exact h1 _ _ (d.smooth_pullback hV) (d.smooth_pullback hW)
 ·intro V₁ V₂ W hV₁ hV₂ hW;refine k fun x => ?_
  simp only[d.pullback_eq (fun q=>ck V₁ W q+ck V₂ W q),map_add,
   <-d.pullback_eq,b1 hW,VectorField.mpullback_add]
  exact h2 _ _ _ (d.smooth_pullback hV₁) (d.smooth_pullback hV₂)
   (d.smooth_pullback hW) x
 ·intro f V W hf hV hW;refine k fun x => ?_;rw[b1 hW,d9,d9];dsimp only;rw[b1 hW]
  exact h3 (f∘proj) _ _ (hf.comp d.smooth) (d.smooth_pullback hV)
   (d.smooth_pullback hW) x
 ·intro V W₁ W₂ hV hW₁ hW₂;refine k fun x => ?_
  rw[b1 (gh hW₁ hW₂),VectorField.mpullback_add,d.pullback_eq (fun q=>ck V W₁ q+ck V W₂ q),map_add,
   <-d.pullback_eq,<-d.pullback_eq,b1 hW₁,b1 hW₂]
  exact h4 _ _ _ (d.smooth_pullback hV) (d.smooth_pullback hW₁)
   (d.smooth_pullback hW₂) x
 ·intro V f W hV hf hW;refine k fun x => ?_
  rw[b1 (fY hf hW),d9,d.pullback_eq (fun q=>QT (𝓡 2) V f q•W q+f q•ck V W q),
   map_add,map_smul,map_smul,<-d.pullback_eq,<-d.pullback_eq,
   b1 hW,<-d.dirDeriv_pullback V hf x]
  exact h5 _ (f∘proj) _ (d.smooth_pullback hV) (hf.comp d.smooth)
   (d.smooth_pullback hW) x
 ·intro V W hV hW;refine k fun x => ?_
  have aa:Y9 (𝓡 2) (𝓡 2) proj
    (fun q=>ck V W q-ck W V q) x =
    Y9 (𝓡 2) (𝓡 2) proj (ck V W) x -
     Y9 (𝓡 2) (𝓡 2) proj (ck W V) x:=by
   simp[d.pullback_eq,map_sub]
  change Y9 (𝓡 2) (𝓡 2) proj
   (fun q=>ck V W q-ck W V q) x = _
  rw[aa,b1 hW,b1 hV,d.pullback_mlieBracket hV hW]
  exact h6 _ _ (d.smooth_pullback hV) (d.smooth_pullback hW) x
 ·intro U V W hU hV hW p;rcases d.surj p with ⟨x,rfl⟩
  rw[<-d.dirDeriv_pullback U (fq.smooth V W hV hW) x,e4,e4]
  have ab:(fun q=>fq.inner q (V q) (W q))∘proj =fun y=>cz.inner y (Y9 (𝓡 2) (𝓡 2) proj V y)
     (Y9 (𝓡 2) (𝓡 2) proj W y):=by
   ext y;simp[e4,d.pullback_eq]
  rw[ab,h7 _ _ _ (d.smooth_pullback hU) (d.smooth_pullback hV) (d.smooth_pullback hW) x]
  simp[<-b1 hV,<-b1 hW,d.pullback_eq]
lemma g4:QN (𝓡 2) fq:=by
 have d:=a0;have k:=hP;refine⟨ck,k,fun p U V hU hV ad => ?_⟩;rcases d.surj p with ⟨x,rfl⟩
 set U':=Y9 (𝓡 2) (𝓡 2) proj U;set V':=Y9 (𝓡 2) (𝓡 2) proj V;have hU':=d.smooth_pullback hU
 have hV':=d.smooth_pullback hV
 have hR:(d.dEquiv x).symm (QS (𝓡 2) ck U V V (proj x)) =
   QS (𝓡 2) bD U' V' V' x:=by
  unfold QS
  rw[map_sub,map_sub,<-d.pullback_eq,<-d.pullback_eq,<-d.pullback_eq,
   b1 (k.1 V V hV hV),b1 (k.1 U V hU hV),
   b1 hV,
   show Y9 (𝓡 2) (𝓡 2) proj (ck V V)=bD V' V' from
    funext (b1 hV),
   show Y9 (𝓡 2) (𝓡 2) proj (ck U V)=bD U' V' from
    funext (b1 hV),
   show Y9 (𝓡 2) (𝓡 2) proj (Ya (𝓡 2) U V) =
    Ya (𝓡 2) U' V' from funext (d.pullback_mlieBracket hU hV)]
 simp only[e4,hR,<-d.pullback_eq U,<-d.pullback_eq V];rw[gg x hU' hV'];set u:=bC x (U' x)
 set v:=bC x (V' x);have hli':LinearIndependent R ![u,v]:=by
  rw[LinearIndependent.pair_iff] at ad ⊢;intro s t af
  have h1:s•U' x+t•V' x=0 :=bx x (by simpa[u,v,map_add,map_smul] using af)
  have h2:s•U (proj x)+t•V (proj x)=0:=by
   have:=Ja (d.dEquiv x) h1
   simpa[U',V',d.pullback_eq,map_add,map_smul] using this
  exact ad s t h2
 have ab:0<cz.inner x (U' x) (U' x)*cz.inner x (V' x) (V' x) -
   cz.inner x (U' x) (V' x)^2:=by
  show 0<⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ ^ 2
  have aa:v≠0:=fun aa =>one_ne_zero (LinearIndependent.pair_iff.1 hli' 0 1 (by simp[aa])).2
  have ae:0<⟪v,v⟫:=real_inner_self_pos.2 aa;set w:E3:=⟪v,v⟫ • u-⟪u,v⟫ • v
  have ah:w≠0:=fun hw=>Ku ae
   (LinearIndependent.pair_iff.1 hli' ⟪v,v⟫ (-⟪u,v⟫) (by simpa[w,sub_eq_add_neg] using hw)).1
  have ak:0<⟪w,w⟫:=real_inner_self_pos.2 ah;have ac:⟪w,w⟫ = ⟪v,v⟫ * (⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ ^ 2):=by
   have ag:⟪v,u⟫ = ⟪u,v⟫:=Jf _ _;simp only[w,Jk,Jl,Jm,Jn,QF,ag];ring
  exact (mul_pos_iff_of_pos_left ae).1 (ac▸ak)
 rw[div_self (Ku ab)];exact Ko
abbrev de(F:Type*)[NormedAddCommGroup F][NormedSpace R F] (k:ℕ) :=F->(F [⋀^Fin k]→ₗ[R] R)
def aq{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ} (U:Set F) (α:de F k):Prop :=
 ∀ v:Fin k->F,KO (fun x=>α x v) U
lemma aq.mono {F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ}
  {U V:Set F} {α:de F k} (h:aq V α) (d:U⊆V):aq U α :=
 fun v=>(h v).mono d
lemma aq.add {F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ}
 {U:Set F} {α β:de F k} (d:aq U α) (hβ:aq U β) :
 aq U (α+β):=fun v=>(d v).add (hβ v)
lemma aq.sub {F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ}
 {U:Set F} {α β:de F k} (d:aq U α) (hβ:aq U β) :
 aq U (α-β):=fun v=>(d v).sub (hβ v)
lemma aq.smul_fun {F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ}
 {U:Set F} {f:F->R} {α:de F k} (hf:KO f U) (d:aq U α) :
 aq U (fun x=>f x•α x):=fun v=>hf.mul (d v)
lemma aq.eval_smooth {F G:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F][NormedAddCommGroup G][NormedSpace R G] {k:ℕ}
  {U:Set F} {W:Set G} {α:de F k} (ad:aq U α)
  {φ:G->F} (ae:KO φ W) (d:MapsTo φ W U)
  {V:Fin k->G->F} (hV:∀ i,KO (V i) W) :
  KO (fun y=>α (φ y) (fun i=>V i y)) W:=by
 let b:=Qf R F
 have ab:∀ y:G,α (φ y) (fun i=>V i y) =∑ σ:Fin k->Fin (Qg R F),
    (∏ i:Fin k,b.repr (V i y) (σ i))*α (φ y) (fun i=>b (σ i)):=by
  intro y
  have hv:(fun i=>V i y)=fun i=>∑ r,b.repr (V i y) r•b r :=funext fun i=>(b.sum_repr (V i y)).symm
  change α (φ y) (fun i=>V i y) = _;rw[hv];change (α (φ y)).toMultilinearMap _ = _;rw[Zt]
  simp only[Zu,Zn,Je,Qq]
 simp_rw[ab];refine Qv (s:=ZI) fun σ _ => ContDiffOn.mul ?_ ((ad _).comp ae d)
 have ac:(fun y => ∏ i,b.repr (V i y) (σ i)) = ∏ i:Fin k,fun y=>b.repr (V i y) (σ i):=by
  ext y;simp[Finset.prod_apply]
 rw[ac]
 refine Finset.prod_induction _ (fun g=>KO g W) (fun _ _ ha hb=>ha.mul hb)
  (Jz (c:=(1:R))) fun i _ => ?_
 let L:F→L[R]R:=Yn
  ((Finsupp.lapply (σ i):(Fin (Qg R F) →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
 exact L.contDiff.contDiffOn.comp (hV i) (mapsTo_univ _ _)
lemma aq.fderiv_eval {F G:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F][NormedAddCommGroup G][NormedSpace R G] {k:ℕ}
  {U:Set F} (hU:IsOpen U) {α:de F k} (ah:aq U α)
  {φ:G->F} {y:G} (ak:DifferentiableAt R φ y) (hy:φ y∈U)
  {V:Fin k->G->F} (hV:∀ i,DifferentiableAt R (V i) y) (w:G) :
  fderiv R (fun z=>α (φ z) (fun i=>V i z)) y w =
   fderiv R (fun x=>α x (fun i=>V i y)) (φ y) (fderiv R φ y w) +
   ∑ j:Fin k,α (φ y) (Z4 (fun i=>V i y) j (fderiv R (V j) y w)):=by
 let b:=Qf R F
 let c:Fin (Qg R F)->F→L[R]R:=fun r =>Yn
   ((Finsupp.lapply r:(Fin (Qg R F) →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
 have ab:∀(z:G) (W:Fin k->F),α (φ z) W =∑ d:Fin k->Fin (Qg R F),
    (∏ i:Fin k,c (d i) (W i))*α (φ z) (fun i=>b (d i)):=by
  intro z W;have hW:W=fun i=>∑ r,c r (W i)•b r:=funext fun i=>(b.sum_repr (W i)).symm
  conv_lhs=>rw[hW]
  change (α (φ z)).toMultilinearMap _ = _;rw[Zt];simp only[Zu,Zn,Je,Qq]
 have aa:∀ d:Fin k->Fin (Qg R F),
   HasFDerivAt (fun x=>α x (fun i=>b (d i)))
    (fderiv R (fun x=>α x (fun i=>b (d i))) (φ y)) (φ y):=fun d =>
  (((ah _).contDiffAt (hU.mem_nhds hy)).differentiableAt (by intro h;cases h)).hasFDerivAt
 have ad:∀ d:Fin k->Fin (Qg R F),
   HasFDerivAt (fun z => ∏ i:Fin k,c (d i) (V i z))
    (∑ j:Fin k,(∏ i∈Finset.univ.erase j,c (d i) (V i y)) •
     ((c (d j)).comp (fderiv R (V j) y))) y:=fun d =>
  HasFDerivAt.finsetProd (u:=ZI) fun i _ => (c (d i)).hasFDerivAt.comp y (hV i).hasFDerivAt
 have ae:HasFDerivAt (fun z=>α (φ z) (fun i=>V i z))
   (∑ d:Fin k->Fin (Qg R F),
    ((∏ i:Fin k,c (d i) (V i y)) •
     ((fderiv R (fun x=>α x (fun i=>b (d i))) (φ y)).comp (fderiv R φ y)) +
    α (φ y) (fun i=>b (d i)) •(∑ j:Fin k,(∏ i∈Finset.univ.erase j,c (d i) (V i y)) •
      ((c (d j)).comp (fderiv R (V j) y))))) y:=by
  have ac:(fun z=>α (φ z) (fun i=>V i z))=fun z =>∑ d:Fin k->Fin (Qg R F),
     (∏ i:Fin k,c (d i) (V i z))*α (φ z) (fun i=>b (d i)) :=
   funext fun z=>ab z _
  rw[ac];refine HasFDerivAt.fun_sum (u:=ZI) fun d _ => ?_
  have af:HasFDerivAt (fun z=>α (φ z) fun i=>b (d i))
    ((fderiv R (fun x=>α x fun i=>b (d i)) (φ y)).comp (fderiv R φ y)) y :=
   (aa d).comp y ak.hasFDerivAt
  exact ((ad d).mul af).congr_fderiv (by ext u;simp[add_comm])
 have h1:HasFDerivAt (fun x=>α x (fun i=>V i y))
   (∑ d:Fin k->Fin (Qg R F),
    (∏ i:Fin k,c (d i) (V i y)) •
     fderiv R (fun x=>α x (fun i=>b (d i))) (φ y)) (φ y):=by
  have ac:(fun x=>α x (fun i=>V i y))=fun x =>∑ d:Fin k->Fin (Qg R F),
     (∏ i:Fin k,c (d i) (V i y))*α x (fun i=>b (d i)):=by
   ext x
   have hW:(fun i=>V i y)=fun i=>∑ r,c r (V i y)•b r :=funext fun i=>(b.sum_repr (V i y)).symm
   conv_lhs=>rw[hW]
   change (α x).toMultilinearMap _ = _;rw[Zt];simp only[Zu,Zn,Je,Qq]
  rw[ac];exact HasFDerivAt.fun_sum (u:=ZI) fun d _ => (aa d).const_mul _
 rw[ae.fderiv,h1.fderiv];simp only[sum_apply,add_apply,smul_apply,Z5,Je,ZC,ZG];congr 1;rw[ZH]
 refine Zw rfl fun j _ => ?_;rw[ab y (Z4 (fun i=>V i y) j (fderiv R (V j) y w))]
 refine Zw rfl fun d _ => ?_;rw[<-Finset.mul_prod_erase ZI _ (Zx j)];simp only[Z3]
 have ag : ∏ i∈Finset.univ.erase j,
   c (d i) (Z4 (fun i=>V i y) j (fderiv R (V j) y w) i) =
   ∏ i∈Finset.univ.erase j,c (d i) (V i y) :=
  Finset.prod_congr rfl fun i hi=>by rw[Z2 (Finset.ne_of_mem_erase hi)]
 rw[ag];ring
lemma dD{F:Type*} [AddCommGroup F][Module R F] {k:ℕ}
  (A:F [⋀^Fin k]→ₗ[R] R) {v:Fin (k+1)->F} {p q:Fin (k+1)}
  (ap:p<q) (hv:v p=v q) :
  (-1:R)^(p:ℕ)*A (v∘p.succAbove)+(-1:R)^(q:ℕ)*A (v∘q.succAbove)=0:=by
 rcases k with _ | m
 ·exact absurd ap (by omega)
 have aD:∀(d:ℕ) (a b:Fin (m+2)),(b:ℕ)=(a:ℕ)+d+1 →
   ∀ w:Fin (m+2)->F,w a=w b →
   A (w∘b.succAbove)=(-1:R)^d*A (w∘a.succAbove):=by
  intro d
  induction d with
  | zero =>
   intro a b hab w hw;simp only[J0,Kb];congr 1;ext i;simp only[Z0,YF]
   have hic:(i.castSucc:ℕ)=(i:ℕ):=rfl;by_cases h1:(i.castSucc:ℕ)<(a:ℕ)
   ·have h2:i.castSucc<a:=h1;have h3:i.castSucc<b:=by change (i:ℕ)<(b:ℕ);omega
    simp[h2,h3]
   ·by_cases h2:(i:ℕ)=(a:ℕ)
    ·have ha:¬ i.castSucc<a:=by change ¬ (i:ℕ)<(a:ℕ);omega
     have hb:i.castSucc<b:=by change (i:ℕ)<(b:ℕ);omega
     simp only[ha,↓reduceIte,hb];have ah:i.castSucc=a:=YT h2
     have aE:i.succ=b:=YT (by change (i:ℕ)+1=(b:ℕ);omega)
     rw[ah,aE,hw]
    ·have ha:¬ i.castSucc<a:=by change ¬ (i:ℕ)<(a:ℕ);omega
     have hb:¬ i.castSucc<b:=by change ¬ (i:ℕ)<(b:ℕ);omega
     simp[ha,hb]
  | succ d ih =>
   intro a b hab w hw;have hb2:(b:ℕ)<m+2:=b.2;have hab':(b:ℕ)=(a:ℕ)+(d+1)+1:=hab
   let a':Fin (m+2):=⟨(a:ℕ)+1,by omega⟩
   let i0:Fin (m+1):=⟨(a:ℕ),by omega⟩
   let w':Fin (m+2)->F:=w∘Equiv.swap a a';have hw':w' a'=w' b:=by
    have an:b≠a:=fun h=>by have:(b:ℕ)=(a:ℕ):=Ja YU h;omega
    have ao:b≠a':=fun h=>by have:(b:ℕ)=(a:ℕ)+1:=Ja YU h;omega
    simp[w',Qx,Qw an ao,hw]
   have ad:=ih a' b (by show (b:ℕ)=(a:ℕ)+1+d+1;omega) w' hw'
   have hr:w'∘a'.succAbove=w∘a.succAbove:=by
    ext i;simp only[w',Z0,YF];by_cases h1:(i:ℕ)<(a:ℕ)
    ·have ha:i.castSucc<a:=h1;have ha':i.castSucc<a':=by change (i:ℕ)<(a:ℕ)+1;omega
     have ab:i.castSucc≠a:=Fin.ne_of_lt ha;have ac:i.castSucc≠a':=Fin.ne_of_lt ha'
     simp[ha,ha',Qw ab ac]
    ·by_cases h2:(i:ℕ)=(a:ℕ)
     ·have ha:¬ i.castSucc<a:=by change ¬ (i:ℕ)<(a:ℕ);omega
      have ha':i.castSucc<a':=by change (i:ℕ)<(a:ℕ)+1;omega
      have ah:i.castSucc=a:=YT h2;have hia':i.succ=a':=YT (by change (i:ℕ)+1=(a:ℕ)+1;omega)
      rw[if_neg ha,if_pos ha',ah,hia',Qy]
     ·have ha:¬ i.castSucc<a:=by change ¬ (i:ℕ)<(a:ℕ);omega
      have ha':¬ i.castSucc<a':=by change ¬ (i:ℕ)<(a:ℕ)+1;omega
      have ab:i.succ≠a:=Fin.ne_of_gt (by change (a:ℕ)<(i:ℕ)+1;omega)
      have ac:i.succ≠a':=Fin.ne_of_gt (by change (a:ℕ)+1<(i:ℕ)+1;omega)
      simp[ha,ha',Qw ab ac]
   let i1:Fin (m+1):=⟨(a:ℕ)+1,by omega⟩
   have hl:w'∘b.succAbove=(w∘b.succAbove)∘Equiv.swap i0 i1:=by
    ext i;simp only[w',Z0]
    have aa:∀ r:Fin (m+1),(r:ℕ)<(b:ℕ)->b.succAbove r=r.castSucc :=fun r hr=>YG b r hr
    by_cases af:i=i0
    ·subst af;rw[Qy,aa i0 (by change (a:ℕ)<(b:ℕ);omega),aa i1 (by change (a:ℕ)+1<(b:ℕ);omega)]
     have ae:i0.castSucc=a:=YT rfl;have hca':i1.castSucc=a':=YT rfl;rw[ae,hca',Qy]
    ·by_cases ag:i=i1
     ·subst ag;rw[Qx,aa i1 (by change (a:ℕ)+1<(b:ℕ);omega),aa i0 (by change (a:ℕ)<(b:ℕ);omega)]
      have ae:i0.castSucc=a:=YT rfl;have hca':i1.castSucc=a':=YT rfl;rw[ae,hca',Qx]
     ·rw[Qw af ag];have hb2':(b:ℕ)<m+2:=b.2;have ab:b.succAbove i≠a:=by
       intro h;apply af;apply YT;have hv1:(b.succAbove i:ℕ)=(a:ℕ):=Ja YU h
       by_cases hlt:i.castSucc<b
       ·rw[YG b i hlt] at hv1;exact hv1
       ·rw[YH b i (not_lt.1 hlt),YL] at hv1
        have:(b:ℕ)≤(i:ℕ):=not_lt.1 hlt;omega
      have ac:b.succAbove i≠a':=by
       intro h;apply ag;apply YT;have hv1:(b.succAbove i:ℕ)=(a:ℕ)+1:=Ja YU h
       by_cases hlt:i.castSucc<b
       ·rw[YG b i hlt] at hv1;exact hv1
       ·rw[YH b i (not_lt.1 hlt),YL] at hv1
        have:(b:ℕ)≤(i:ℕ):=not_lt.1 hlt;omega
      rw[Qw ab ac]
   have ak:i0≠i1:=Fin.ne_of_lt (by change (a:ℕ)<(a:ℕ)+1;omega)
   rw[hr,hl,A.map_swap (w∘b.succAbove) ak] at ad
   have:A (w∘b.succAbove) = -((-1:R)^d*A (w∘a.succAbove)) :=neg_eq_iff_eq_neg.1 ad
   rw[this,J1];ring
 have hlt:(p:ℕ)<(q:ℕ):=ap;have heq:=aD ((q:ℕ)-(p:ℕ)-1) p q (by omega) v hv
 rw[heq,<-Kd,<-pow_add,show (q:ℕ)+((q:ℕ)-(p:ℕ)-1)=(p:ℕ)+2*((q:ℕ)-(p:ℕ)-1)+1 by omega,
  J1,pow_add,pow_mul]
 norm_num
def cb{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {k:ℕ}
  (α:de F k) (x:F) (v:Fin (k+1)->F):R :=
 ∑ i:Fin (k+1),(-1:R)^(i:ℕ)*fderiv R (fun y=>α y (v∘i.succAbove)) x (v i)
def cU{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F] {k:ℕ}
  (U:Set F) (α:de F k) (x:F):F [⋀^Fin (k+1)]→ₗ[R] R :=
 if hx:x∈U∧IsOpen U∧aq U α then
  AlternatingMap.mk
   {
    toFun:=cb α x
    map_update_add':=by
     intro ac v j a b
     cases QE ac (instDecidableEqFin (k+1))
     simp only[cb];rw[<-ZC];refine Zw rfl fun i _ => ?_;rw[<-mul_add];congr 1;by_cases hij:i=j
     ·subst hij;have d:∀ u:F,Z4 v i u∘i.succAbove=v∘i.succAbove:=by
       intro u;ext r;simp
      rw[d,d,d,Z3,Z3,Z3,map_add]
     ·obtain⟨r,hr⟩:=YI (Ne.symm hij)
      have d:∀ u:F,Z4 v j u∘i.succAbove =
        Z4 (v∘i.succAbove) r u:=by
       intro u;ext s;simp only[Z0];by_cases aa:s=r
       ·subst aa;rw[hr,Z3,Z3]
       ·have hne':i.succAbove s≠j:=fun h =>aa (YJ (h.trans hr.symm));rw[Z2 hne',Z2 aa];rfl
      have ah:(fun y=>α y (Z4 v j (a+b)∘i.succAbove)) =(fun y=>α y (Z4 v j a∘i.succAbove)) +
        (fun y=>α y (Z4 v j b∘i.succAbove)):=by
       ext y;simp only[Ql,d,(α y).map_update_add]
      have ab:DifferentiableAt R (fun y=>α y (Z4 v j a∘i.succAbove)) x :=
       ((hx.2.2 _).contDiffAt (hx.2.1.mem_nhds hx.1)).differentiableAt (by intro h;cases h)
      have af:DifferentiableAt R (fun y=>α y (Z4 v j b∘i.succAbove)) x :=
       ((hx.2.2 _).contDiffAt (hx.2.1.mem_nhds hx.1)).differentiableAt (by intro h;cases h)
      simp only[Z2 hij,ah,fderiv_add ab af,add_apply]
    map_update_smul':=by
     intro ac v j c a
     cases QE ac (instDecidableEqFin (k+1))
     simp only[cb,Je,ZG];refine Zw rfl fun i _ => ?_;by_cases hij:i=j
     ·subst hij;have d:∀ u:F,Z4 v i u∘i.succAbove=v∘i.succAbove:=by
       intro u;ext r;simp
      rw[d,d,Z3,Z3,map_smul,Je];ring
     ·obtain⟨r,hr⟩:=YI (Ne.symm hij)
      have d:∀ u:F,Z4 v j u∘i.succAbove =
        Z4 (v∘i.succAbove) r u:=by
       intro u;ext s;simp only[Z0];by_cases aa:s=r
       ·subst aa;rw[hr,Z3,Z3]
       ·have hne':i.succAbove s≠j:=fun h =>aa (YJ (h.trans hr.symm));rw[Z2 hne',Z2 aa];rfl
      have aF:(fun y=>α y (Z4 v j (c•a)∘i.succAbove)) =
        fun y=>c•α y (Z4 v j a∘i.succAbove):=by
       ext y;simp only[d,(α y).map_update_smul]
      have ab:=((hx.2.2 (Z4 v j a∘i.succAbove)).contDiffAt
       (hx.2.1.mem_nhds hx.1)).differentiableAt (by intro h;cases h)
      have hsm':(fun y=>α y (Z4 v j (c•a)∘i.succAbove)) =fun y=>c*α y (Z4 v j a∘i.succAbove):=aF
      rw[Z2 hij,Z2 hij,hsm',(ab.hasFDerivAt.const_mul c).fderiv]
      change (-1:R)^(i:ℕ)*(c*fderiv R (fun y=>α y (Z4 v j a∘i.succAbove)) x (v i)) = _
      ring }
   (by
    intro v p q hv ad;wlog hlt:p<q generalizing p q
    ·exact this q p hv.symm ad.symm (lt_of_le_of_ne (not_lt.1 hlt) ad.symm)
    dsimp only[Zv,cb]
    have ag:∀ i:Fin (k+1),i≠p->i≠q →
      fderiv R (fun y=>α y (v∘i.succAbove)) x (v i)=0:=by
     intro i aD aE;obtain⟨rp,am⟩:=YI (Ne.symm aD);obtain⟨rq,an⟩:=YI (Ne.symm aE)
     have ao:(fun y=>α y (v∘i.succAbove))=fun _ => 0:=by
      ext y
      exact (α y).map_eq_zero_of_eq _ (by simp[am,an,hv])
       (fun h=>ad (am.symm.trans ((Ja i.succAbove h).trans an)))
     rw[ao,QX];rfl
    rw[<-ZA _ _ (Zx p),<-ZA _ _ (Zz.2 ⟨ad.symm,Zx q⟩),ZB fun i hi=>by
      have al:=Zz.1 hi;have ap:=Zz.1 al.2;rw[ag i ap.1 al.1,K8],K5]
    have ab:DifferentiableAt R (fun y=>α y (v∘p.succAbove)) x :=
     ((hx.2.2 _).contDiffAt (hx.2.1.mem_nhds hx.1)).differentiableAt (by intro h;cases h)
    have af:DifferentiableAt R (fun y=>α y (v∘q.succAbove)) x :=
     ((hx.2.2 _).contDiffAt (hx.2.1.mem_nhds hx.1)).differentiableAt (by intro h;cases h)
    have ae:(fun y=>(-1:R)^(p:ℕ)*α y (v∘p.succAbove) +
      (-1:R)^(q:ℕ)*α y (v∘q.succAbove))=fun _ => 0 :=
     funext fun y=>dD (α y) hlt hv
    have ak:fderiv R (fun y=>(-1:R)^(p:ℕ)*α y (v∘p.succAbove) +
      (-1:R)^(q:ℕ)*α y (v∘q.succAbove)) x (v p)=0:=by
     rw[ae,QX];rfl
    have hd1:=((ab.hasFDerivAt.const_mul ((-1:R)^(p:ℕ))).add
     (af.hasFDerivAt.const_mul ((-1:R)^(q:ℕ)))).fderiv
    have hd2:fderiv R (fun y=>(-1:R)^(p:ℕ)*α y (v∘p.succAbove) +
      (-1:R)^(q:ℕ)*α y (v∘q.succAbove)) x (v p) =
      (-1:R)^(p:ℕ)*fderiv R (fun y=>α y (v∘p.succAbove)) x (v p) +
      (-1:R)^(q:ℕ)*fderiv R (fun y=>α y (v∘q.succAbove)) x (v p) :=
     Ja (fun L=>L (v p)) hd1
    rw[hd2] at ak;rw[<-hv];exact ak)
 else 0
lemma bB{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U:Set F} (hU:IsOpen U) {α:de F k} (d:aq U α)
  {x:F} (hx:x∈U) (v:Fin (k+1)->F) :
  cU U α x v=cb α x v:=by
 have h:x∈U∧IsOpen U∧aq U α:=⟨hx,hU,d⟩;simp only[cU,dif_pos h];rfl
lemma d5{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U V:Set F} (hU:IsOpen U) (hV:IsOpen V) {α d:de F k}
  (ac:aq U α) (hβ:aq V d) {x:F} (aa:x∈U) (ab:x∈V)
  (heq:∀ᶠ y in nhds x,α y=d y) :
  cU U α x=cU V d x:=by
 ext v;rw[bB hU ac aa,bB hV hβ ab];refine Zw rfl fun i _ => Ja _ ?_
 have hf:(fun y=>α y (v∘i.succAbove)) =ᶠ[nhds x] fun y=>d y (v∘i.succAbove) :=
  heq.mono fun y hy=>Ja (fun A:F [⋀^Fin k]→ₗ[R] R=>A (v∘i.succAbove)) hy
 rw[hf.fderiv_eq]
def d6{F₁ F₂:Type*} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [NormedAddCommGroup F₂][NormedSpace R F₂] {k:ℕ}
  (φ:F₁->F₂) (α:de F₂ k) (x:F₁):F₁ [⋀^Fin k]→ₗ[R] R :=
 (α (φ x)).compLinearMap (fderiv R φ x).toLinearMap
lemma e5{F₁ F₂:Type*} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [NormedAddCommGroup F₂][NormedSpace R F₂][FiniteDimensional R F₂] {k:ℕ}
  {U₁:Set F₁} (d:IsOpen U₁) {U₂:Set F₂} {φ:F₁->F₂} (aa:KO φ U₁)
  (hm:MapsTo φ U₁ U₂) {α:de F₂ k} (ab:aq U₂ α) :
  aq U₁ (d6 φ α):=fun v =>
 ab.eval_smooth aa hm fun i =>(aa.fderiv_of_isOpen d (Kp:(∞:ℕ∞ω)+1≤∞)).clm_apply (Jz (c:=v i))
lemma cT{m:ℕ} (a b:Fin (m+1)) (hab:a≤b) :
  a.castSucc.succAbove∘b.succAbove=b.succ.succAbove∘a.succAbove:=by
 ext r;simp only[Z0];have hab':(a:ℕ)≤(b:ℕ):=hab;by_cases h1:(r:ℕ)<(a:ℕ)
 ·rw[YG b r (by show (r:ℕ)<(b:ℕ);omega),YG a.castSucc r.castSucc h1,YG a r h1,
   YG b.succ r.castSucc (by show (r:ℕ)<(b:ℕ)+1;omega)]
 ·by_cases h2:(r:ℕ)<(b:ℕ)
  ·rw[YG b r h2,YH a.castSucc r.castSucc (not_lt.1 h1),YH a r (not_lt.1 h1),
    YG b.succ r.succ (by show (r:ℕ)+1<(b:ℕ)+1;omega)]
   rfl
  ·rw[YH b r (not_lt.1 h2),YH a.castSucc r.succ (by show (a:ℕ)≤(r:ℕ)+1;omega),YH a r (not_lt.1 h1),
    YH b.succ r.succ (by show (b:ℕ)+1≤(r:ℕ)+1;omega)]
lemma d3{F:Type*} [AddCommGroup F][Module R F] :
  ∀(s:ℕ) {k:ℕ} (A:F [⋀^Fin (k+1)]→ₗ[R] R) (w:Fin (k+1)->F)
   (j:Fin (k+1)),(j:ℕ)=s->∀(u:F),
   A (Z4 w j u)=(-1:R)^(j:ℕ)*A (YP u (w∘j.succAbove))
 | 0,_,A,w,j,hj,u=>by
  have af:j=0:=YT hj;subst af;simp only[YK,J0,Kb];congr 1;ext i;refine YQ rfl (fun _ => rfl) i
 | s+1,0,_,_,j,hj,_ => absurd hj (by have:=j.2;omega)
 | s+1,m+1,A,w,j,hj,u=>by
  have hj2:=j.2;let d:Fin (m+1):=⟨s,by omega⟩
  have ag:j=d.succ:=YT (by change (j:ℕ)=s+1;omega)
  rw[ag];have _ : True:=trivial
  ·let σ:=Equiv.swap d.castSucc d.succ;have ad:d.castSucc≠d.succ:=Fin.ne_of_lt d.castSucc_lt_succ
   have h1:Z4 w d.succ u =
     (Z4 (w∘σ) d.castSucc u)∘σ:=by
    ext i;simp only[Z0];by_cases ab:i=d.castSucc
    ·subst ab;rw[Z2 ad,show σ d.castSucc=d.succ from Qy d.castSucc d.succ,Z2 ad.symm]
     exact (Ja w (Qx d.castSucc d.succ)).symm
    ·by_cases ac:i=d.succ
     ·subst ac;simp[σ,Qx]
     ·simp[σ,Z2 ab,Z2 ac,Qw ab ac]
   have h2:(w∘σ)∘d.castSucc.succAbove=w∘d.succ.succAbove:=by
    ext r;simp only[σ,Z0,YF];by_cases ae:(r:ℕ)<(d:ℕ)
    ·have ha:r.castSucc<d.castSucc:=ae;have hb:r.castSucc<d.succ:=lt_trans ha d.castSucc_lt_succ
     simp[ha,hb,Qw (Fin.ne_of_lt ha) (Fin.ne_of_lt hb)]
    ·by_cases al:(r:ℕ)=(d:ℕ)
     ·have ha:¬ r.castSucc<d.castSucc:=ae;have hb:r.castSucc<d.succ:=by change (r:ℕ)<(d:ℕ)+1;omega
      have am:r.castSucc=d.castSucc:=YT al
      have an:r.succ=d.succ:=YT (by change (r:ℕ)+1=(d:ℕ)+1;omega)
      rw[if_neg ha,if_pos hb,am,an,Qx]
     ·have ha:¬ r.castSucc<d.castSucc:=ae
      have hb:¬ r.castSucc<d.succ:=by change ¬ (r:ℕ)<(d:ℕ)+1;omega
      have ah:r.succ≠d.castSucc:=Fin.ne_of_gt (by change (d:ℕ)<(r:ℕ)+1;omega)
      have ak:r.succ≠d.succ:=Fin.ne_of_gt (by change (d:ℕ)+1<(r:ℕ)+1;omega)
      simp[ha,hb,Qw ah ak]
   rw[h1,A.map_swap _ ad,d3 s A (w∘σ) d.castSucc rfl u,h2,YL,J1,Fin.val_castSucc];ring
lemma cR{F:Type*} [AddCommGroup F][Module R F] {k:ℕ}
  (A:F [⋀^Fin (k+1)]→ₗ[R] R) (w:Fin (k+1)->F) (j:Fin (k+1)) (u:F) :
  A (Z4 w j u)=(-1:R)^(j:ℕ)*A (YP u (w∘j.succAbove)) :=
 d3 (j:ℕ) A w j rfl u
lemma dS{F:Type*} [AddCommGroup F][Module R F] {m:ℕ} (A:F [⋀^Fin (m+1)]→ₗ[R] R) (w:Fin (m+2)->F)
  (B:Fin (m+2)->Fin (m+2)->F) :
  (∑ i:Fin (m+2),(-1:R)^(i:ℕ) *∑ j:Fin (m+1),A (Z4 (w∘i.succAbove) j (B i (i.succAbove j)))) =
  ∑ p∈Finset.univ.filter (fun p:Fin (m+1)×Fin (m+1)=>p.1≤p.2),
   (-1:R)^((p.1:ℕ)+(p.2:ℕ)) *A (YP (B p.1.castSucc p.2.succ-B p.2.succ p.1.castSucc)
     (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))):=by
 simp_rw[cR,ZG,<-Kd,<-pow_add];rw[<-Fintype.sum_prod_type']
 change ∑ q∈(ZI:Finset (Fin (m+2)×Fin (m+1))),_ = _
 rw[<-Finset.sum_filter_add_sum_filter_not ZI (fun q:Fin (m+2)×Fin (m+1)=>(q.1:ℕ)≤(q.2:ℕ))]
 set S:=Finset.univ.filter (fun p:Fin (m+1)×Fin (m+1)=>p.1≤p.2)
 have h1:(∑ q∈Finset.univ.filter (fun q:Fin (m+2)×Fin (m+1)=>(q.1:ℕ)≤(q.2:ℕ)),
   (-1:R)^((q.1:ℕ)+(q.2:ℕ)) *
    A (YP (B q.1 (q.1.succAbove q.2)) ((w∘q.1.succAbove)∘q.2.succAbove))) =
   ∑ p∈S,(-1:R)^((p.1:ℕ)+(p.2:ℕ)) *A (YP (B p.1.castSucc p.2.succ)
     (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))):=by
  symm
  refine Finset.sum_bij (fun p _ => (p.1.castSucc,p.2)) ?_ ?_ ?_ ?_
  ·intro p hp;simp only[S,Zy,Zx,KJ] at hp ⊢;exact hp
  ·rintro⟨k,aa⟩ _ ⟨a₂,b₂⟩ _ h;simp only[Prod.mk.injEq,Fin.castSucc_inj] at h;exact QB h.1 h.2
  ·rintro⟨i,j⟩ hq;simp only[Zy,Zx,KJ] at hq;have hi:(i:ℕ)<m+1:=Kq hq j.2
   refine⟨(⟨i,hi⟩,j),by simp[S];exact hq,QB (YT rfl) rfl⟩
  ·rintro⟨a,b⟩ hp;simp only[S,Zy,Zx,KJ] at hp;have hs:a.castSucc.succAbove b=b.succ:=YH _ _ hp
   simp only[Fin.val_castSucc,hs];rfl
 have h2:(∑ q∈Finset.univ.filter (fun q:Fin (m+2)×Fin (m+1)=>¬ (q.1:ℕ)≤(q.2:ℕ)),
   (-1:R)^((q.1:ℕ)+(q.2:ℕ)) *
    A (YP (B q.1 (q.1.succAbove q.2)) ((w∘q.1.succAbove)∘q.2.succAbove))) =
   ∑ p∈S,-((-1:R)^((p.1:ℕ)+(p.2:ℕ)) *A (YP (B p.2.succ p.1.castSucc)
     (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r))))):=by
  symm
  refine Finset.sum_bij (fun p _ => (p.2.succ,p.1)) ?_ ?_ ?_ ?_
  ·intro p hp;simp only[S,Zy,Zx,KJ] at hp ⊢
   change ¬ (p.2:ℕ)+1≤(p.1:ℕ);have:(p.1:ℕ)≤(p.2:ℕ):=hp;omega
  ·rintro⟨k,aa⟩ _ ⟨a₂,b₂⟩ _ h;simp only[Prod.mk.injEq,YN] at h;exact QB h.2 h.1
  ·rintro⟨i,j⟩ hq;simp only[Zy,Zx,KJ,not_le] at hq;have hi:0<(i:ℕ):=Kq (Nat.zero_le _) hq
   refine⟨(j,⟨(i:ℕ)-1,by omega⟩),?_,QB (YT (by show (i:ℕ)-1+1=(i:ℕ);omega)) rfl⟩
   simp only[S,Zy,Zx,KJ,Fin.le_def];omega
  ·rintro⟨a,b⟩ hp;simp only[S,Zy,Zx,KJ] at hp
   have hlt:a.castSucc<b.succ:=Fin.castSucc_lt_succ_iff.2 hp
   have hs:b.succ.succAbove a=a.castSucc:=YG _ _ hlt
   have d:(w∘b.succ.succAbove)∘a.succAbove =
     fun r=>w (a.castSucc.succAbove (b.succAbove r)):=by
    rw[Z1,<-cT a b hp];rfl
   simp only[YL,hs,d,show (b:ℕ)+1+(a:ℕ)=(a:ℕ)+(b:ℕ)+1 by omega,J1];ring
 rw[h1,h2,<-ZC];refine Zw rfl fun p _ => ?_
 have ab:A (YP (B p.1.castSucc p.2.succ-B p.2.succ p.1.castSucc)
   (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))) =
   A (YP (B p.1.castSucc p.2.succ)
    (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))) -
   A (YP (B p.2.succ p.1.castSucc)
    (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))):=by
  simpa[Fin.cons_update] using A.map_update_sub
   (YP 0 (fun r=>w (p.1.castSucc.succAbove (p.2.succAbove r)))) 0
   (B p.1.castSucc p.2.succ) (B p.2.succ p.1.castSucc)
 rw[ab];ring
lemma g8{F₁ F₂:Type*} [NormedAddCommGroup F₁][NormedSpace R F₁][FiniteDimensional R F₁]
  [NormedAddCommGroup F₂][NormedSpace R F₂][FiniteDimensional R F₂] {k:ℕ}
  {U₁:Set F₁} (d:IsOpen U₁) {U₂:Set F₂} (aa:IsOpen U₂)
  {φ:F₁->F₂} (ah:KO φ U₁) (hm:MapsTo φ U₁ U₂)
  {α:de F₂ k} (ae:aq U₂ α) {x:F₁} (hx:x∈U₁) :
  cU U₁ (d6 φ α) x=d6 φ (cU U₂ α) x:=by
 have ao:=e5 d ah hm ae;have ac:ContDiffAt R ∞ φ x:=ah.contDiffAt (d.mem_nhds hx)
 have af:DifferentiableAt R φ x:=ac.differentiableAt (by intro h;cases h)
 have ab:DifferentiableAt R (fderiv R φ) x :=
  (ac.fderiv_right (Kp:(∞:ℕ∞ω)+1≤∞)).differentiableAt (by intro h;cases h)
 have ag:∀ u₁ u₂:F₁,fderiv R (fderiv R φ) x u₁ u₂=fderiv R (fderiv R φ) x u₂ u₁ :=
  ac.isSymmSndFDerivAt (by rw[KE];exact QG.2 le_top)
 ext v;rw[bB d ao hx];change cb (d6 φ α) x v=cU U₂ α (φ x) (fderiv R φ x∘v);rw[bB aa ae (hm hx)]
 simp only[cb,d6,Zm,Z6]
 have ad:∀ i:Fin (k+1),
   fderiv R (fun y=>α (φ y) (fun j=>fderiv R φ y (v (i.succAbove j)))) x (v i) =
   fderiv R (fun z=>α z (fderiv R φ x∘v∘i.succAbove)) (φ x) (fderiv R φ x (v i)) +
   ∑ j:Fin k,α (φ x) (Z4 (fderiv R φ x∘v∘i.succAbove) j
    (fderiv R (fderiv R φ) x (v i) (v (i.succAbove j)))):=by
  intro i
  have hV:∀ j:Fin k,DifferentiableAt R (fun y=>fderiv R φ y (v (i.succAbove j))) x :=
   fun j=>ab.clm_apply (differentiableAt_const _)
  have am:∀ j:Fin k,fderiv R (fun y=>fderiv R φ y (v (i.succAbove j))) x (v i) =
    fderiv R (fderiv R φ) x (v i) (v (i.succAbove j)):=fun j=>by
   rw[(ab.hasFDerivAt.clm_apply (JM (v (i.succAbove j)) x)).fderiv];simp
  refine (ae.fderiv_eval aa af (hm hx) hV (v i)).trans ?_;congr 1;refine Zw rfl fun j _ => ?_
  rw[am j];rfl
 have hterm':∀ i:Fin (k+1),
   (-1:R)^(i:ℕ)*fderiv R (fun y=>α (φ y) fun j=>fderiv R φ y ((v∘i.succAbove) j)) x (v i) =
   (-1:R)^(i:ℕ)*fderiv R (fun z=>α z (fderiv R φ x∘v∘i.succAbove)) (φ x) (fderiv R φ x (v i)) +
   (-1:R)^(i:ℕ)*∑ j:Fin k,α (φ x) (Z4 (fderiv R φ x∘v∘i.succAbove) j
    (fderiv R (fderiv R φ) x (v i) (v (i.succAbove j)))):=fun i=>by
  change (-1:R)^(i:ℕ)*fderiv R (fun y=>α (φ y) fun j=>fderiv R φ y (v (i.succAbove j))) x (v i) = _
  rw[ad i,mul_add]
 rw[Zw rfl fun i _ => hterm' i,ZC];refine (add_eq_left.2 ?_).trans rfl;rcases k with _ | m
 ·exact ZB fun _ _ => by rw[Finset.univ_eq_empty,Finset.sum_empty,K8]
 ·exact (dS (α (φ x)) (fderiv R φ x∘v)
   (fun ak al=>fderiv R (fderiv R φ) x (v ak) (v al))).trans (ZB fun p _ => by
   rw[ag (v p.1.castSucc) (v p.2.succ),Kk]
   have h0:α (φ x) (YP 0 (fun r=>(fderiv R φ x∘v)
     (p.1.castSucc.succAbove (p.2.succAbove r))))=0 :=
    (α (φ x)).map_coord_zero 0 rfl
   rw[h0,K8])
lemma gs{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U:Set F} (hU:IsOpen U) {α β:de F k}
  (d:aq U α) (hβ:aq U β) {x:F} (hx:x∈U) :
  cU U (α+β) x=cU U α x+cU U β x:=by
 ext v;rw[bB hU (d.add hβ) hx,Zq,bB hU d hx,bB hU hβ hx];simp only[cb,<-ZC,<-mul_add]
 refine Zw rfl fun i _ => Ja _ ?_
 have ab:=((d (v∘i.succAbove)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)
 have ac:=((hβ (v∘i.succAbove)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)
 change fderiv R ((fun y=>α y _)+(fun y=>β y _)) x (v i) = _;rw[fderiv_add ab ac];rfl
lemma iE{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U:Set F} (hU:IsOpen U) {α β:de F k}
  (d:aq U α) (hβ:aq U β) {x:F} (hx:x∈U) :
  cU U (α-β) x=cU U α x-cU U β x:=by
 ext v;rw[bB hU (d.sub hβ) hx,Zr,bB hU d hx,bB hU hβ hx]
 simp only[cb,<-Finset.sum_sub_distrib,<-mul_sub];refine Zw rfl fun i _ => Ja _ ?_
 have ab:=((d (v∘i.succAbove)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)
 have ac:=((hβ (v∘i.succAbove)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)
 change fderiv R ((fun y=>α y _)-(fun y=>β y _)) x (v i) = _;rw[fderiv_sub ab ac];rfl
def dl{F:Type*} [AddCommGroup F][Module R F] {k:ℕ}
  (ℓ : F →ₗ[R] R) (A:F [⋀^Fin k]→ₗ[R] R):F [⋀^Fin (k+1)]→ₗ[R] R :=
 AlternatingMap.mk
  {
   toFun v:=∑ i:Fin (k+1),(-1:R)^(i:ℕ)*(ℓ (v i)*A (v∘i.succAbove))
   map_update_add':=by
    intro d v j a b
    cases QE d (instDecidableEqFin (k+1))
    rw[<-ZC];refine Zw rfl fun i _ => ?_;by_cases hij:i=j
    ·subst hij;have hc:∀ u,Z4 v i u∘i.succAbove=v∘i.succAbove:=fun u=>by
      ext r;simp
     rw[hc,hc,hc,Z3,Z3,Z3,map_add];ring
    ·obtain⟨r,hr⟩:=YI (Ne.symm hij)
     have hc:∀ u,Z4 v j u∘i.succAbove =
       Z4 (v∘i.succAbove) r u:=fun u=>by
      ext s;simp only[Z0];by_cases hs:s=r
      ·subst hs;rw[hr,Z3,Z3]
      ·have hne':i.succAbove s≠j:=fun h =>hs (YJ (h.trans hr.symm));rw[Z2 hne',Z2 hs];rfl
     simp only[Z2 hij,hc,A.map_update_add];ring
   map_update_smul':=by
    intro d v j c a
    cases QE d (instDecidableEqFin (k+1))
    simp only[Je,ZG];refine Zw rfl fun i _ => ?_;by_cases hij:i=j
    ·subst hij;have hc:∀ u,Z4 v i u∘i.succAbove=v∘i.succAbove:=fun u=>by
      ext r;simp
     rw[hc,hc,Z3,Z3,map_smul,Je];ring
    ·obtain⟨r,hr⟩:=YI (Ne.symm hij)
     have hc:∀ u,Z4 v j u∘i.succAbove =
       Z4 (v∘i.succAbove) r u:=fun u=>by
      ext s;simp only[Z0];by_cases hs:s=r
      ·subst hs;rw[hr,Z3,Z3]
      ·have hne':i.succAbove s≠j:=fun h =>hs (YJ (h.trans hr.symm));rw[Z2 hne',Z2 hs];rfl
     simp only[Z2 hij,hc,A.map_update_smul,Je];ring }
  (by
   intro v p q hv ab;wlog hlt:p<q generalizing p q
   ·exact this q p hv.symm ab.symm (lt_of_le_of_ne (not_lt.1 hlt) ab.symm)
   dsimp only[Zv];rw[<-ZA _ _ (Zx p),<-ZA _ _ (Zz.2 ⟨ab.symm,Zx q⟩),ZB fun i hi=>by
     have ae:=Zz.1 hi;have ak:=Zz.1 ae.2;obtain⟨rp,ag⟩:=YI (Ne.symm ak.1)
     obtain⟨rq,ah⟩:=YI (Ne.symm ae.1);have ac:rp≠rq:=fun h=>ab (ag.symm.trans (h▸ah))
     have h0:A (v∘i.succAbove)=0 :=A.map_eq_zero_of_eq _ (by simp[ag,ah,hv]) ac
     rw[h0,K8,K8],K5]
   have ad:=dD A hlt hv;rw[hv]
   have af:(-1:R)^(p:ℕ)*(ℓ (v q)*A (v∘p.succAbove)) +(-1:R)^(q:ℕ)*(ℓ (v q)*A (v∘q.succAbove)) =
     ℓ (v q)*((-1:R)^(p:ℕ)*A (v∘p.succAbove) +(-1:R)^(q:ℕ)*A (v∘q.succAbove)):=by ring
   rw[af,ad,K8])
lemma fX{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U:Set F} (hU:IsOpen U) {f:F->R} (hf:KO f U)
  {α:de F k} (d:aq U α) {x:F} (hx:x∈U) :
  cU U (fun y=>f y•α y) x =
   dl (fderiv R f x).toLinearMap (α x)+f x•cU U α x:=by
 ext v;rw[bB hU (d.smul_fun hf) hx,Zq,Zp,bB hU d hx];simp only[cb,dl,Zo,Zv,Z6,Je,ZG,<-ZC]
 refine Zw rfl fun i _ => ?_
 have ac:=(hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)
 have ab:=((d (v∘i.succAbove)).contDiffAt (hU.mem_nhds hx)).differentiableAt
  (by intro h;cases h)
 change (-1:R)^(i:ℕ)*fderiv R (fun y=>f y*α y (v∘i.succAbove)) x (v i) = _
 have aa:fderiv R (fun y=>f y*α y (v∘i.succAbove)) x (v i) =
   f x*fderiv R (fun y=>α y (v∘i.succAbove)) x (v i) +
   α x (v∘i.succAbove)*fderiv R f x (v i) :=
  Ja (fun L=>L (v i)) (ac.hasFDerivAt.mul ab.hasFDerivAt).fderiv
 rw[aa];ring
lemma gO{F:Type*} [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  {k:ℕ} {U:Set F} (hU:IsOpen U) {f:F->R} (hf:KO f U)
  {γ:de F k} (ag:aq U γ) {x:F} (hx:x∈U) :
  cU U (fun y=>dl (fderiv R f y).toLinearMap (γ y)) x =
   -dl (fderiv R f x).toLinearMap (cU U γ x):=by
 have ad:KO (fderiv R f) U :=hf.fderiv_of_isOpen hU (Kp:(∞:ℕ∞ω)+1≤∞)
 have aH:aq U (fun y=>dl (fderiv R f y).toLinearMap (γ y)):=fun v =>
  Qv (s:=ZI) fun i _ => contDiffOn_const.mul
   ((ad.clm_apply (Jz (c:=v i))).mul (ag (v∘i.succAbove)))
 have ao:ContDiffAt R ∞ f x:=hf.contDiffAt (hU.mem_nhds hx)
 have an:DifferentiableAt R (fderiv R f) x :=
  (ao.fderiv_right (Kp:(∞:ℕ∞ω)+1≤∞)).differentiableAt (by intro h;cases h)
 have aE:∀ u₁ u₂:F,fderiv R (fderiv R f) x u₁ u₂=fderiv R (fderiv R f) x u₂ u₁ :=
  ao.isSymmSndFDerivAt
   (by rw[KE];exact QG.2 le_top)
 ext v;rw[bB hU aH hx,Zs];simp only[cb,dl,Zo,Zv,Z6]
 have af:∀ i:Fin (k+2),
   fderiv R (fun y=>∑ j:Fin (k+1),(-1:R)^(j:ℕ) *
    (fderiv R f y (v (i.succAbove j))*γ y ((v∘i.succAbove)∘j.succAbove))) x (v i) =
   ∑ j:Fin (k+1),(-1:R)^(j:ℕ) *(fderiv R (fderiv R f) x (v i) (v (i.succAbove j)) *
     γ x ((v∘i.succAbove)∘j.succAbove) +
    fderiv R f x (v (i.succAbove j)) *
     fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x (v i)):=by
  intro i
  have hd:HasFDerivAt
    (fun y=>∑ j:Fin (k+1),(-1:R)^(j:ℕ) *
     (fderiv R f y (v (i.succAbove j))*γ y ((v∘i.succAbove)∘j.succAbove)))
    (∑ j:Fin (k+1),(-1:R)^(j:ℕ) •(fderiv R f x (v (i.succAbove j)) •
      fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x +
     γ x ((v∘i.succAbove)∘j.succAbove) •
      (fderiv R (fderiv R f) x).flip (v (i.succAbove j)))) x:=by
   refine HasFDerivAt.fun_sum (u:=ZI) fun j _ => ?_
   have h1:HasFDerivAt (fun y=>fderiv R f y (v (i.succAbove j)))
     ((fderiv R (fderiv R f) x).flip (v (i.succAbove j))) x:=by
    simpa only [fderiv_const,Pi.zero_def,ContinuousLinearMap.comp_zero,K7] using
     an.hasFDerivAt.clm_apply (JM (v (i.succAbove j)) x)
   have h2:=(((ag ((v∘i.succAbove)∘j.succAbove)).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by intro h;cases h)).hasFDerivAt
   have hm:HasFDerivAt (fun y=>fderiv R f y (v (i.succAbove j))*γ y ((v∘i.succAbove)∘j.succAbove))
     (fderiv R f x (v (i.succAbove j))•fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x +
      γ x ((v∘i.succAbove)∘j.succAbove)•(fderiv R (fderiv R f) x).flip (v (i.succAbove j)))
        x:=h1.mul h2
   exact hm.const_mul ((-1:R)^(j:ℕ))
  have am:=Ja (fun L=>L (v i)) hd.fderiv;rw[am,FunLike.coe_sum,ZD];refine Zw rfl fun j _ => ?_
  change (-1:R)^(j:ℕ)*(fderiv R f x (v (i.succAbove j)) *
    fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x (v i) +
   γ x ((v∘i.succAbove)∘j.succAbove)*fderiv R (fderiv R f) x (v i) (v (i.succAbove j))) = _
  ring
 have al:∀(a b:ℕ) (u v:R),(-1:R)^a*((-1:R)^b*(u+v)) =
   (-1:R)^(a+b)*u+(-1:R)^(a+b)*v:=fun a b u v=>by rw[pow_add];ring
 have ap:∀ i:Fin (k+2),
   (∑ j:Fin (k+1),(-1:R)^(i:ℕ)*((-1:R)^(j:ℕ) *(fderiv R (fderiv R f) x (v i) (v (i.succAbove j)) *
     γ x ((v∘i.succAbove)∘j.succAbove) +
    fderiv R f x (v (i.succAbove j)) *
     fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x (v i)))) =
   (∑ j:Fin (k+1),(-1:R)^((i:ℕ)+(j:ℕ)) *(fderiv R (fderiv R f) x (v i) (v (i.succAbove j)) *
     γ x ((v∘i.succAbove)∘j.succAbove))) +
   (∑ j:Fin (k+1),(-1:R)^((i:ℕ)+(j:ℕ)) *(fderiv R f x (v (i.succAbove j)) *
     fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x (v i))):=fun i=>by
  rw[<-ZC];exact Zw rfl fun j _ => al _ _ _ _
 have hterm'':∀ i:Fin (k+2),
   (-1:R)^(i:ℕ)*fderiv R (fun y=>∑ j:Fin (k+1),(-1:R)^(j:ℕ) *
    (fderiv R f y (v (i.succAbove j))*γ y ((v∘i.succAbove)∘j.succAbove))) x (v i) =
   (∑ j:Fin (k+1),(-1:R)^((i:ℕ)+(j:ℕ)) *
    (fderiv R (fderiv R f) x (v i) (v (i.succAbove j))*γ x ((v∘i.succAbove)∘j.succAbove))) +
   (∑ j:Fin (k+1),(-1:R)^((i:ℕ)+(j:ℕ)) *(fderiv R f x (v (i.succAbove j)) *
     fderiv R (fun y=>γ y ((v∘i.succAbove)∘j.succAbove)) x (v i))):=fun i=>by
  rw[af i,ZG,ap i]
 have aD:(∑ i:Fin (k+2),(-1:R)^(i:ℕ) *fderiv R (fun y=>∑ j:Fin (k+1),(-1:R)^(j:ℕ) *
    (fderiv R f y ((v∘i.succAbove) j)*γ y ((v∘i.succAbove)∘j.succAbove))) x (v i)) = _ :=
  (Zw rfl fun i _ => hterm'' i).trans ZC
 rw[aD];rw[<-Fintype.sum_prod_type',<-Fintype.sum_prod_type']
 have aF:(∑ q:Fin (k+2)×Fin (k+1),(-1:R)^((q.1:ℕ)+(q.2:ℕ)) *
   (fderiv R (fderiv R f) x (v q.1) (v (q.1.succAbove q.2)) *
    γ x ((v∘q.1.succAbove)∘q.2.succAbove)))=0:=by
  let S:=Finset.univ.filter (fun p:Fin (k+1)×Fin (k+1)=>p.1≤p.2)
  change ∑ q∈(ZI:Finset (Fin (k+2)×Fin (k+1))),_ = 0
  rw[<-Finset.sum_filter_add_sum_filter_not ZI (fun q:Fin (k+2)×Fin (k+1)=>(q.1:ℕ)≤(q.2:ℕ))]
  have hA:(∑ q∈Finset.univ.filter (fun q:Fin (k+2)×Fin (k+1)=>(q.1:ℕ)≤(q.2:ℕ)),
    (-1:R)^((q.1:ℕ)+(q.2:ℕ)) *(fderiv R (fderiv R f) x (v q.1) (v (q.1.succAbove q.2)) *
      γ x ((v∘q.1.succAbove)∘q.2.succAbove))) =
    ∑ p∈S,(-1:R)^((p.1:ℕ)+(p.2:ℕ)) *(fderiv R (fderiv R f) x (v p.1.castSucc) (v p.2.succ) *
      γ x (v∘p.1.castSucc.succAbove∘p.2.succAbove)):=by
   symm;refine Finset.sum_bij (fun p _ => (p.1.castSucc,p.2))
    (fun p hp=>by simpa[S] using hp)
    (fun p₁ _ p₂ _ h=>QB (Fin.castSucc_inj.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun ⟨i,j⟩ hq=>by
     simp only[Zy,Zx,KJ] at hq
     exact⟨(⟨i,Kq hq j.2⟩,j),by simp only[S,Zy,Zx,KJ,Fin.le_def];exact hq,QB (YT rfl) rfl⟩)
    (fun ⟨a,b⟩ hp=>by
     simp only[S,Zy,Zx,KJ] at hp;rw[YH _ _ hp,Fin.val_castSucc,Z1])
  have hB:(∑ q∈Finset.univ.filter (fun q:Fin (k+2)×Fin (k+1)=>¬ (q.1:ℕ)≤(q.2:ℕ)),
    (-1:R)^((q.1:ℕ)+(q.2:ℕ)) *(fderiv R (fderiv R f) x (v q.1) (v (q.1.succAbove q.2)) *
      γ x ((v∘q.1.succAbove)∘q.2.succAbove))) =
    -(∑ p∈S,(-1:R)^((p.1:ℕ)+(p.2:ℕ)) *(fderiv R (fderiv R f) x (v p.1.castSucc) (v p.2.succ) *
      γ x (v∘p.1.castSucc.succAbove∘p.2.succAbove))):=by
   rw[<-Finset.sum_neg_distrib];symm
   refine Finset.sum_bij (fun p _ => (p.2.succ,p.1))
    (fun p hp=>by
     simp only[S,Zy,Zx,KJ] at hp ⊢;change ¬ (p.2:ℕ)+1≤(p.1:ℕ);have:(p.1:ℕ)≤(p.2:ℕ):=hp;omega)
    (fun p₁ _ p₂ _ h=>QB (Ja QA h) (YN.1 (Ja Qz h)))
    (fun ⟨i,j⟩ hq=>by
     simp only[Zy,Zx,KJ,not_le] at hq
     exact⟨(j,⟨(i:ℕ)-1,by omega⟩),
      by
       simp only[S,Zy,Zx,KJ,Fin.le_def];omega,
      QB (YT (by show (i:ℕ)-1+1=(i:ℕ);omega)) rfl⟩)
    (fun ⟨a,b⟩ hp=>by
     simp only[S,Zy,Zx,KJ] at hp
     rw[YG _ _ (Fin.castSucc_lt_succ_iff.2 hp),Z1,<-cT a b hp,aE (v b.succ) (v a.castSucc),
      YL,show (b:ℕ)+1+(a:ℕ)=(a:ℕ)+(b:ℕ)+1 by omega,J1]
     ring)
  rw[hA,hB,add_neg_cancel]
 rw[aF,K7];simp_rw[bB hU ag hx,cb,ZG,<-Kd];simp_rw[<-Finset.sum_neg_distrib]
 rw[<-Fintype.sum_prod_type']
 symm
 refine Finset.sum_bij
  (fun p _ => (p.1.succAbove p.2,
   if hc:(p.1:ℕ)≤(p.2:ℕ) then ⟨(p.1:ℕ),Kq hc p.2.2⟩
   else ⟨(p.1:ℕ)-1,by omega⟩))
  (fun _ _ => Zx _) ?_ ?_ ?_
 ·rintro⟨d,aa⟩ _ ⟨a₂,b₂⟩ _ h;simp only[Prod.mk.injEq] at h;rcases h with ⟨h1,h2⟩;have hv1:=Ja YU h1
  have hv2:=Ja YU h2;by_cases c1:(d:ℕ)≤(aa:ℕ) <;> by_cases c2:(a₂:ℕ)≤(b₂:ℕ)
  ·simp only[c1,c2,↓reduceDIte] at hv2;have ha:d=a₂:=YT hv2;subst ha;exact QB rfl (YJ h1)
  ·simp only[c1,c2,↓reduceDIte] at hv2;rw[YH d aa c1,YG a₂ b₂ (not_le.1 c2)] at hv1
   change (aa:ℕ)+1=(b₂:ℕ) at hv1;omega
  ·simp only[c1,c2,↓reduceDIte] at hv2;rw[YG d aa (not_le.1 c1),YH a₂ b₂ c2] at hv1
   change (aa:ℕ)=(b₂:ℕ)+1 at hv1;omega
  ·simp only[c1,c2,↓reduceDIte] at hv2;have ha:d=a₂:=YT (by omega);subst ha
   exact QB rfl (YJ h1)
 ·rintro⟨i,j⟩ _;by_cases c:(i:ℕ)≤(j:ℕ)
  ·refine⟨(j.succ,⟨(i:ℕ),Kq c j.2⟩),Zx _,?_⟩;have aG:¬ (j:ℕ)+1≤(i:ℕ):=by omega
   have hs:j.succ.succAbove ⟨i,Kq c j.2⟩=i :=YG _ _ (by change (i:ℕ)<(j:ℕ)+1;omega)
   simp only[Prod.mk.injEq,hs,KJ,YL,aG,↓reduceDIte];exact YT (by change (j:ℕ)+1-1=(j:ℕ);omega)
  ·have hlt:(j:ℕ)<(i:ℕ):=not_le.1 c;refine⟨(j.castSucc,⟨(i:ℕ)-1,by omega⟩),Zx _,?_⟩
   have hc':(j:ℕ)≤(i:ℕ)-1:=by omega
   have hs:j.castSucc.succAbove ⟨(i:ℕ)-1,by omega⟩=i:=by
    rw[YH _ _ (by change (j:ℕ)≤(i:ℕ)-1;omega)]
    exact YT (by change (i:ℕ)-1+1=(i:ℕ);omega)
   simp only[hs,Fin.val_castSucc,hc',↓reduceDIte]
 ·rintro⟨a,b⟩ _;by_cases c:(a:ℕ)≤(b:ℕ)
  ·set a':Fin (k+1):=⟨(a:ℕ),Kq c b.2⟩;have ha:a'.castSucc=a:=YT rfl;have hab:a'≤b:=c
   have hs1:a.succAbove b=b.succ:=by rw[<-ha];exact YH _ _ hab
   have hs2:b.succ.succAbove a'=a:=by
    rw[<-ha];exact YG _ _ (Fin.castSucc_lt_succ_iff.2 hab)
   have ab:(v∘b.succ.succAbove)∘a'.succAbove=(v∘a.succAbove)∘b.succAbove:=by
    rw[Z1,Z1,<-ha,cT a' b hab]
   dsimp only;simp only[c,↓reduceDIte];rw[hs1,hs2,ab,YL]
   have ac:(b:ℕ)+1+(a:ℕ)=(a:ℕ)+(b:ℕ)+1:=by omega
   dsimp only[Z0];rw[hs1,ac,J1,pow_add];ring
  ·have hlt:(b:ℕ)<(a:ℕ):=not_le.1 c;set a':Fin (k+1):=⟨(a:ℕ)-1,by omega⟩
   have ha:a'.succ=a:=YT (by change (a:ℕ)-1+1=(a:ℕ);omega)
   have ae:b≤a':=by change (b:ℕ)≤(a:ℕ)-1;omega
   have hs1:a.succAbove b=b.castSucc:=by
    rw[<-ha];exact YG _ _ (Fin.castSucc_lt_succ_iff.2 ae)
   have hs2:b.castSucc.succAbove a'=a:=by
    rw[<-ha];exact YH _ _ ae
   have ab:(v∘b.castSucc.succAbove)∘a'.succAbove=(v∘a.succAbove)∘b.succAbove:=by
    rw[Z1,Z1,<-ha,cT b a' ae]
   have ac:(b:ℕ)+((a:ℕ)-1)+1=(a:ℕ)+(b:ℕ):=by omega
   dsimp only;simp only[c,↓reduceDIte];rw[hs1,hs2,ab,Fin.val_castSucc];dsimp only[Z0];rw[hs1]
   have hp:(-1:R)^(a:ℕ)*(-1:R)^(b:ℕ) =
     -((-1:R)^((b:ℕ)+((a:ℕ)-1))):=by
    rw[<-pow_add,<-ac,J1];ring
   set G1:R:=fderiv R f x (v a)
   set G2:R:=fderiv R (fun y=>γ y ((v∘a.succAbove)∘b.succAbove)) x (v b.castSucc)
   linear_combination -(G1*G2)*hp
lemma cv{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {U:Set F} (hU:IsOpen U) {G:F×R->R}
  (hG:ContDiffOn R 1 G (U ×ˢ univ)) {d:F} (k:d∈U) :
  HasFDerivAt (fun x=>∫ u in (0:R)..1,G (x,u))
   (ContinuousLinearMap.mk
    {
     toFun w:=∫ u in (0:R)..1,fderiv R (fun x=>G (x,u)) d w
     map_add' w₁ w₂:=by
      simp_rw[map_add]
      have ac:∀ w:F,KM (fun u=>fderiv R (fun x=>G (x,u)) d w)
        (uIcc 0 1):=fun w u _ => by
       have heq:∀ s,fderiv R (fun x=>G (x,s)) d w=fderiv R G (d,s) (w,0) :=
        fun s=>by
         have am:(d,s)∈U ×ˢ (univ:Set R):=⟨k,trivial⟩
         have hd:=((hG.contDiffAt ((hU.prod KH).mem_nhds am)).differentiableAt
          one_ne_zero).hasFDerivAt
         exact Ja (fun L=>L w)
          (hd.comp d (Kx (𝕜:=R) d s)).fderiv
       have ak:ContinuousAt (fun s:R=>fderiv R G (d,s) (w,0)) u :=
        (((hG.fderiv_of_isOpen (hU.prod KH) (Kp:(0:ℕ∞ω)+1≤1)).clm_apply
         (Jz (c:=(w,(0:R))))).continuousOn.continuousAt
         ((hU.prod KH).mem_nhds ⟨k,trivial⟩)).comp
         (continuousAt_const.prodMk continuousAt_id)
       exact (ak.congr (Eventually.of_forall fun s=>(heq s).symm)).continuousWithinAt
      exact ZX (ac w₁).intervalIntegrable
       (ac w₂).intervalIntegrable
     map_smul' c w:=by
      change ∫ u in (0:R)..1,fderiv R (fun x=>G (x,u)) d (c•w)=c * _
      simp_rw[map_smul,Je,ZZ] }
    (LinearMap.continuous_of_finiteDimensional _)) d:=by
 obtain⟨r,hr,ad⟩:=ZT.1 hU d k
 have hcb:ZJ d (r/2)⊆U :=(Metric.closedBall_subset_ball (half_lt_self hr)).trans ad
 have hK:IsCompact (ZJ d (r/2) ×ˢ uIcc (0:R) 1) :=
  (ProperSpace.isCompact_closedBall d (r/2)).prod isCompact_uIcc
 have ag:ContDiffOn R 0 (fderiv R G) (U ×ˢ univ) :=
  hG.fderiv_of_isOpen (hU.prod KH) (Kp:(0:ℕ∞ω)+1≤1)
 obtain⟨B,hB⟩:=hK.exists_bound_of_continuousOn
  (ag.continuousOn.mono (Set.prod_mono hcb (subset_univ _)))
 let F':F->R->F→L[R]R:=fun x u =>(fderiv R G (x,u)).comp (ContinuousLinearMap.inl R F R)
 have ah:∀ x∈ZS d (r/2),∀ u:R,
   HasFDerivAt (fun z=>G (z,u)) (F' x u) x:=by
  intro x hx u;have an:(x,u)∈U ×ˢ (univ:Set R):=⟨hcb (ZV hx),trivial⟩
  have hd:=((hG.contDiffAt ((hU.prod KH).mem_nhds an)).differentiableAt
   one_ne_zero).hasFDerivAt
  exact hd.comp x (Kx (𝕜:=R) x u)
 have aa:∀ x∈ZS d (r/2),Continuous (fun u=>G (x,u)):=fun x hx =>
  hG.continuousOn.comp_continuous (continuous_const.prodMk JF)
   fun u=>⟨hcb (ZV hx),trivial⟩
 let ab:((F×R)→L[R]R)→L[R](F→L[R]R) :=(Zh R F (F×R) R).flip (ContinuousLinearMap.inl R F R)
 have hcont_F':Continuous (F' d) :=ab.continuous.comp (ag.continuousOn.comp_continuous
   (continuous_const.prodMk JF) fun u=>⟨k,trivial⟩)
 have af:=intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume)
  (ZP d (KD hr))
  (by
    filter_upwards[ZP d (KD hr)] with x hx
    exact (aa x hx).aestronglyMeasurable)
  ((aa d (ZN (KD hr))).intervalIntegrable 0 1)
  hcont_F'.aestronglyMeasurable
  (ae_of_all _ fun u hu x hx=>by
   have hm:(x,u)∈ZJ d (r/2) ×ˢ uIcc (0:R) 1 :=⟨ZV hx,uIoc_subset_uIcc hu⟩
   calc
    ‖F' x u‖≤‖fderiv R G (x,u)‖*‖ContinuousLinearMap.inl R F R‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv R G (x,u)‖*1 :=JQ (Zb _ Kn
       fun z=>by simp[ContinuousLinearMap.inl_apply,Prod.norm_def]) (JZ _)
    _ = ‖fderiv R G (x,u)‖:=Ka _
    _ ≤ B:=hB (x,u) hm)
  KG
  (ae_of_all _ fun u _ x hx=>ah x hx u)
 refine af.congr_fderiv ?_;ext w;symm
 change ∫ u in (0:R)..1,fderiv R (fun x=>G (x,u)) d w=(∫ u in (0:R)..1,F' d u) w
 have ae:(∫ u in (0:R)..1,F' d u w)=(∫ u in (0:R)..1,F' d u) w :=
  (ContinuousLinearMap.apply R R w:(F→L[R]R)→L[R]R).intervalIntegral_comp_comm
   (hcont_F'.intervalIntegrable (μ:=volume) 0 1)
 refine (ZW fun u _ => ?_).trans ae;rw[(ah d (ZN (KD hr)) u).fderiv]
lemma dE{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {U:Set F} (hU:IsOpen U) :
  ∀(n:ℕ) {G:F×R->R},KO G (U ×ˢ univ) →
   ContDiffOn R n (fun x=>∫ u in (0:R)..1,G (x,u)) U
 | 0,G,hG=>by
  rw[show ((0:ℕ):ℕ∞ω)=0 from rfl,contDiffOn_zero];intro ad k
  exact (cv hU (hG.of_le (QG.2 le_top))
   k).continuousAt.continuousWithinAt
 | n+1,G,hG=>by
  rw[show (((n+1:ℕ):ℕ∞ω))=(n:ℕ∞ω)+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine⟨fun x hx=>(cv hU
   (hG.of_le (QG.2 le_top)) hx).differentiableAt.differentiableWithinAt,
   by simp,?_⟩
  let b:=Qf R F
  let c:Fin (Qg R F)->F→L[R]R:=fun r =>Yn
    ((Finsupp.lapply r:(Fin (Qg R F) →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
  have d:∀ r,KO (fun p:F×R=>fderiv R G p (b r,0)) (U ×ˢ univ) :=
   fun r=>(hG.fderiv_of_isOpen (hU.prod KH)
    (Kp:(∞:ℕ∞ω)+1≤∞)).clm_apply (Jz (c:=(b r,(0:R))))
  refine (Qv (s:=ZI) fun r _ => (dE hU n (d r)).smul
   (Jz (c:=c r))).congr fun x hx => ?_
  ext w
  have ab:fderiv R (fun z=>∫ u in (0:R)..1,G (z,u)) x w =
    ∫ u in (0:R)..1,fderiv R (fun z=>G (z,u)) x w :=
   Ja (fun L=>L w)
    (cv hU (hG.of_le (QG.2 le_top)) hx).fderiv
  have ac:(∑ r,((fun z=>∫ u in (0:R)..1,fderiv R G (z,u) (b r,0)) •fun _ : F=>c r) x) w =
    ∑ r,(∫ u in (0:R)..1,fderiv R G (x,u) (b r,0))*c r w:=by
   rw[FunLike.coe_sum,ZD];rfl
  rw[ab,ac];simp_rw[Kc _ (c _ w),<-ZZ]
  have aa:∀ r,IntervalIntegrable
    (fun u=>c r w*fderiv R G (x,u) (b r,0)) volume 0 1:=fun r =>
   (continuous_const.mul ((d r).continuousOn.comp_continuous
    (continuous_const.prodMk JF) fun u=>⟨hx,trivial⟩)).intervalIntegrable 0 1
  rw[<-intervalIntegral.integral_finsetSum fun r _ => aa r];refine ZW fun u _ => ?_
  have hd:=((hG.contDiffAt ((hU.prod KH).mem_nhds (⟨hx,trivial⟩:(x,u)∈U ×ˢ univ))).differentiableAt
   (by intro h;cases h)).hasFDerivAt
  have h1:=(hd.comp x (Kx (𝕜:=R) x u)).fderiv;change (fderiv R (G∘fun e=>(e,u)) x) w = _;rw[h1,Z5]
  change fderiv R G (x,u) (w,0) = _;have hw:(w,(0:R))=∑ r,c r w•(b r,(0:R)):=by
   ext
   ·change w=(∑ r,c r w•(b r,(0:R))).1;rw[Prod.fst_sum];exact (b.sum_repr w).symm
   ·simp[Prod.snd_sum]
  conv_lhs=>rw[hw]
  simp only[map_sum,map_smul,Je]
lemma dZ{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {U:Set F} (hU:IsOpen U) {G:F×R->R}
  (hG:KO G (U ×ˢ univ)) :
  KO (fun x=>∫ u in (0:R)..1,G (x,u)) U :=
 contDiffOn_infty.2 fun n=>dE hU n hG
def cF{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {m:ℕ}
  (U:Set F) (β:de (F×R) (m+1)) (p:F×R):(F×R)[⋀^Fin m]→ₗ[R] R :=
 if hp:p.1∈U∧IsOpen U∧aq (U ×ˢ univ) β then
  let k:F×R →ₗ[R] F×R :=(LinearMap.inl R F R).comp (LinearMap.fst R F R)
  let d:R->(Fin m->F×R)->R:=fun s v =>β (p.1,s) (YP ((0,1):F×R) (k∘v))
  AlternatingMap.mk
   {
    toFun v:=∫ s in (0:R)..p.2,d s v
    map_update_add':=by
     intro aa v j a b
     cases QE aa (instDecidableEqFin m)
     have hc:∀ w,IntervalIntegrable (fun s=>d s w) volume 0 p.2:=fun w =>
      ((hp.2.2 _).continuousOn.comp_continuous (continuous_const.prodMk JF)
       fun s=>⟨hp.1,trivial⟩).intervalIntegrable 0 p.2
     have ab:∀ s,d s (Z4 v j (a+b)) =
       d s (Z4 v j a)+d s (Z4 v j b):=fun s=>by
      have:=(β (p.1,s)).map_update_add (YP (0,1) (k∘v)) j.succ
       (k a) (k b)
      simpa only [d,map_add,Function.comp_update,Fin.cons_update] using this
     simp_rw[ab];exact ZX (hc _) (hc _)
    map_update_smul':=by
     intro aa v j c a
     cases QE aa (instDecidableEqFin m)
     have ad:∀ s,d s (Z4 v j (c•a)) =
       c*d s (Z4 v j a):=fun s=>by
      have:=(β (p.1,s)).map_update_smul (YP (0,1) (k∘v)) j.succ c (k a)
      simpa only [d,map_smul,Je,Function.comp_update,Fin.cons_update]
       using this
     simp_rw[ad,Je,ZZ] }
   (by
    intro v i j hv hij;dsimp only[Zv]
    have h0:∀ s,d s v=0:=fun s =>
     (β (p.1,s)).map_eq_zero_of_eq _ (by simp[hv]) (Fin.succ_inj.not.2 hij)
    simp[h0])
 else 0
lemma dr{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {m:ℕ}
  {U:Set F} (hU:IsOpen U) {d:de (F×R) (m+1)} (hβ:aq (U ×ˢ univ) d)
  {p:F×R} (hp:p.1∈U) (v:Fin m->F×R) :
  cF U d p v =
   ∫ s in (0:R)..p.2,d (p.1,s) (YP (0,1) (fun j=>((v j).1,0))):=by
 have h:p.1∈U∧IsOpen U∧aq (U ×ˢ univ) d:=⟨hp,hU,hβ⟩;simp only[cF,dif_pos h];rfl
lemma fg{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {m:ℕ} {U:Set F} (hU:IsOpen U)
  {k:de (F×R) (m+1)} (hβ:aq (U ×ˢ univ) k) :
  aq (U ×ˢ univ) (cF U k):=by
 intro v;set w:Fin (m+1)->F×R:=YP (0,1) (fun j=>((v j).1,0))
 let G:(F×R)×R->R:=fun q=>k (q.1.1,q.1.2*q.2) w
 have hG:KO G ((U ×ˢ univ) ×ˢ univ) :=
  (hβ w).comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
   (fun q hq=>⟨hq.1.1,trivial⟩)
 refine (contDiffOn_snd.mul (dZ (hU.prod KH) hG)).congr ?_;intro p hp;rw[dr hU hβ hp.1 v]
 dsimp only[G,w];rcases eq_or_ne p.2 0 with ht | ht
 ·simp[ht]
 ·have d:=intervalIntegral.integral_comp_mul_left (fun s=>k (p.1,s) w) ht (a:=0) (b:=1)
  simp only[K8,Ka,Je] at d;rw[d,<-Kd,J3 ht,Kb]
lemma h8{F:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {m:ℕ} {U:Set F} (hU:IsOpen U)
  {d:de (F×R) (m+1)} (hβ:aq (U ×ˢ univ) d)
  (ah:∀ q∈U ×ˢ univ,cU (U ×ˢ univ) d q=0)
  {p:F×R} (hp:p∈U ×ˢ univ) :
  cU (U ×ˢ univ) (cF U d) p =
   d p-d6 (fun q:F×R=>(q.1,(0:R))) d p:=by
 have hK:=fg hU hβ;have hU':IsOpen (U ×ˢ (univ:Set R)):=hU.prod KH
 set L:(F×R)[⋀^Fin (m+1)]→ₗ[R] R:=cU (U ×ˢ univ) (cF U d) p
 set rR:(F×R)[⋀^Fin (m+1)]→ₗ[R] R:=d p-d6 (fun q:F×R=>(q.1,0)) d p
 have ao:∀ w:Fin (m+1)->F,L (fun i=>(w i,0))=rR (fun i=>(w i,0)):=by
  intro w;set k:Fin (m+1)->F×R:=fun i=>(w i,0)
  have bt:∀ s:R,deriv (fun τ=>d (p.1,τ) k) s =∑ i:Fin (m+1),(-1:R)^(i:ℕ) *
     fderiv R (fun x=>d (x,s) (YP (0,1) (k∘i.succAbove))) p.1 (w i):=by
   intro s;have h0:=Ja (fun A=>A (YP (0,1) k)) (ah (p.1,s) ⟨hp.1,trivial⟩)
   have hp':(p.1,s)∈U ×ˢ (univ:Set R):=⟨hp.1,trivial⟩
   rw[bB hU' hβ hp',AlternatingMap.zero_apply] at h0;simp only[cb,YB,YK,J0,Kb,YR,YL,J1] at h0
   have ht:fderiv R (fun q:F×R=>d q (YP (0,1) k∘YF 0))
     (p.1,s) (0,1)=deriv (fun τ=>d (p.1,τ) k) s:=by
    have aa:YP (α:=fun _ => F×R) (0,1) k∘YF 0=k:=by ext j:1;rfl
    rw[aa];have al:(p.1,s)∈U ×ˢ (univ:Set R):=⟨hp.1,trivial⟩
    have hd:=(((hβ k).contDiffAt (hU'.mem_nhds al)).differentiableAt
     (by intro h;cases h)).hasFDerivAt
    exact ((hd.comp_hasDerivAt s
     (Ky p.1 s).hasDerivAt).deriv).symm
   have hi:∀ i:Fin (m+1),
     fderiv R (fun q:F×R=>d q (YP (0,1) k∘i.succ.succAbove))
      (p.1,s) (YP (α:=fun _ => F×R) (0,1) k i.succ) =
     fderiv R (fun x=>d (x,s) (YP (0,1) (k∘i.succAbove))) p.1 (w i):=by
    intro i;have al:(p.1,s)∈U ×ˢ (univ:Set R):=⟨hp.1,trivial⟩
    have aa:YP (α:=fun _ => F×R) (0,1) k∘i.succ.succAbove =
      YP (0,1) (k∘i.succAbove):=by
     ext j:1;refine YQ rfl (fun r => ?_) j;rw[Z0,Fin.succ_succAbove_succ,YS];rfl
    have c0:YP (α:=fun _ => F×R) (0,1) k i.succ=k i:=rfl;rw[aa,c0]
    have hd:=(((hβ (YP (0,1) (k∘i.succAbove))).contDiffAt (hU'.mem_nhds al)).differentiableAt
     (by intro h;cases h)).hasFDerivAt
    exact (Ja (fun M=>M (w i))
     (hd.comp p.1 (Kx (𝕜:=R) p.1 s)).fderiv).symm
   rw[ht] at h0;simp_rw[hi] at h0
   have h0':deriv (fun τ=>d (p.1,τ) k) s -∑ i:Fin (m+1),(-1:R)^(i:ℕ) *
      fderiv R (fun x=>d (x,s) (YP (0,1) (k∘i.succAbove))) p.1 (w i)=0:=by
    rw[<-h0,K4,<-Finset.sum_neg_distrib];congr 1;rw[YB];simp only[YK,J0,Kb,YL,J1];congr 1
    ·ring
    ·refine Zw rfl fun r _ => by ring
   exact sub_eq_zero.1 h0'
  have bi:∫ s in (0:R)..p.2,deriv (fun τ=>d (p.1,τ) k) s =
    d (p.1,p.2) k-d (p.1,0) k:=by
   have an:ContDiff R ∞ (fun r=>d (p.1,r) k) :=
    (hβ k).comp_contDiff (contDiff_const.prodMk contDiff_id) fun r=>⟨hp.1,trivial⟩
   have bp:∀ τ∈uIcc (0:R) p.2,KQ (fun r=>d (p.1,r) k)
     (deriv (fun r=>d (p.1,r) k) τ) τ:=fun τ _ =>
    (an.contDiffAt.differentiableAt (by intro h;cases h)).hasDerivAt
   have aI:Continuous (deriv (fun r=>d (p.1,r) k)) :=
    (an.of_le (QG.2 le_top):ContDiff R 1 _).continuous_deriv Kp
   exact Y1 bp (aI.intervalIntegrable 0 p.2)
  have aJ:∀ i:Fin (m+1),
    fderiv R (fun q=>cF U d q (k∘i.succAbove)) p (k i) =
    ∫ s in (0:R)..p.2,
     fderiv R (fun x=>d (x,s) (YP (0,1) (k∘i.succAbove))) p.1 (w i):=by
   intro i;set wi:Fin (m+1)->F×R:=YP (0,1) (k∘i.succAbove)
   have ap:fderiv R (fun q=>cF U d q (k∘i.succAbove)) p (k i) =
     fderiv R (fun x=>∫ s in (0:R)..p.2,d (x,s) wi) p.1 (w i):=by
    have hd:=(((hK (k∘i.succAbove)).contDiffAt (hU'.mem_nhds hp)).differentiableAt
     (by intro h;cases h)).hasFDerivAt
    have hc:=(hd.comp p.1 (Kx (𝕜:=R) p.1 p.2)).fderiv
    have ak:(fun x=>cF U d (x,p.2) (k∘i.succAbove)) =ᶠ[nhds p.1]
      fun x=>∫ s in (0:R)..p.2,d (x,s) wi:=by
     filter_upwards[hU.mem_nhds hp.1] with x hx
     exact dr (m:=m) hU hβ (p:=(x,p.2)) hx (k∘i.succAbove)
    rw[<-ak.fderiv_eq];exact (Ja (fun M=>M (w i)) hc).symm
   rw[ap];rcases eq_or_ne p.2 0 with ht | ht
   ·simp[ht]
   ·have bg:∀ x,∫ s in (0:R)..p.2,d (x,s) wi =
      p.2*∫ u in (0:R)..1,d (x,p.2*u) wi:=fun x=>by
     have hs:=intervalIntegral.integral_comp_mul_left (fun s=>d (x,s) wi) ht
      (a:=0) (b:=1)
     simp only[K8,Ka,Je] at hs;rw[hs,<-Kd,J3 ht,Kb]
    simp_rw[bg]
    have hG:ContDiffOn R 1 (fun q:F×R=>d (q.1,p.2*q.2) wi) (U ×ˢ univ) :=
     ((hβ wi).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      fun q hq=>⟨hq.1,trivial⟩).of_le (QG.2 le_top)
    have c1:=(cv hU hG hp.1).const_mul p.2;rw[c1.fderiv]
    change p.2*∫ u in (0:R)..1,fderiv R (fun x=>d (x,p.2*u) wi) p.1 (w i) = _
    have hs:=intervalIntegral.integral_comp_mul_left
     (fun s=>fderiv R (fun x=>d (x,s) wi) p.1 (w i)) ht (a:=0) (b:=1)
    simp only[K8,Ka,Je] at hs;rw[hs,<-Kd,J3 ht,Kb]
  have am:rR k=d (p.1,p.2) k-d (p.1,0) k:=by
   simp only[rR,Zr,d6,Zm,Z6,Prod.mk.eta];congr 2;ext i:1
   have hd:HasFDerivAt (fun q:F×R=>(q.1,(0:R)))
     ((ContinuousLinearMap.fst R F R).prod 0) p :=
    hasFDerivAt_fst.prodMk (JM (0:R) p)
   rw[hd.fderiv];rfl
  rw[am,<-bi];simp_rw[L,bB hU' hK hp,cb,aJ,bt,<-ZZ]
  refine (intervalIntegral.integral_finsetSum fun i _ => ?_).symm
  have aI:Continuous
    (fun s=>fderiv R (fun x=>d (x,s) (YP (0,1) (k∘i.succAbove))) p.1 (w i)):=by
   have h1:=((hβ (YP (0,1) (k∘i.succAbove))).fderiv_of_isOpen hU'
    (Kp:(∞:ℕ∞ω)+1≤∞)).clm_apply (Jz (c:=(w i,(0:R))))
   refine ((h1.comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun s=>⟨hp.1,trivial⟩).continuous).congr fun s => ?_
   have al:(p.1,s)∈U ×ˢ (univ:Set R):=⟨hp.1,trivial⟩
   have hd:=(((hβ (YP (0,1) (k∘i.succAbove))).contDiffAt (hU'.mem_nhds al)).differentiableAt
    (by intro h;cases h)).hasFDerivAt
   exact (Ja (fun M=>M (w i))
    (hd.comp p.1 (Kx (𝕜:=R) p.1 s)).fderiv).symm
  exact (continuous_const.mul aI).intervalIntegrable 0 p.2
 have b3:∀ w:Fin m->F,
   L (YP (0,1) (fun j=>(w j,0)))=rR (YP (0,1) (fun j=>(w j,0))):=by
  intro w;set vv:Fin (m+1)->F×R:=YP (0,1) (fun j=>(w j,0));have bj:L vv=d p vv:=by
   simp only[L,bB hU' hK hp,cb,YB,YK,J0,Kb,vv,YR]
   have ae:∀ j:Fin m,
     fderiv R (fun q=>cF U d q (vv∘j.succ.succAbove)) p (vv j.succ)=0:=by
    intro j;have ak:(fun q=>cF U d q (vv∘j.succ.succAbove)) =ᶠ[nhds p] fun _ => 0:=by
     filter_upwards[hU'.mem_nhds hp] with q hq
     rw[dr hU hβ hq.1]
     have h0:∀ s,d (q.1,s)
       (YP (0,1) (fun r=>((vv (j.succ.succAbove r)).1,0)))=0:=fun s=>by
      let z0:Fin m:=⟨0,Nat.pos_of_ne_zero fun cr=>by subst cr;exact YO j⟩
      have cx:j.succ.succAbove z0=0:=YG _ _ j.succ_pos
      have ct:(vv (j.succ.succAbove z0)).1=0:=by rw[cx];rfl
      exact (d (q.1,s)).map_coord_zero z0.succ (QB ct rfl)
     exact (ZW fun s _ => h0 s).trans Y8
    rw[ak.fderiv_eq,QX];rfl
   rw[ZB fun j _ => by rw[ae j,K8],K5]
   have aa:vv∘YF 0=fun j=>(w j,(0:R)):=by ext j:1;rfl
   rw[aa]
   have hd:=(((hK fun j=>(w j,(0:R))).contDiffAt (hU'.mem_nhds hp)).differentiableAt
    (by intro h;cases h)).hasFDerivAt
   have bh:=(hd.comp_hasDerivAt p.2
    (Ky p.1 p.2).hasDerivAt).deriv
   change fderiv R (fun x=>cF U d x fun j=>(w j,0)) p
    (ContinuousLinearMap.inr R F R 1) = _
   rw[<-bh]
   have ak:(fun τ=>cF U d (p.1,τ) (fun j=>(w j,0))) =ᶠ[nhds p.2]
     fun τ=>∫ s in (0:R)..τ,d (p.1,s) vv :=
    Eventually.of_forall fun τ=>dr (p:=(p.1,τ)) hU hβ hp.1 (fun j=>(w j,0))
   change deriv (fun τ=>cF U d (p.1,τ) fun j=>(w j,0)) p.2 = _;rw[ak.deriv_eq]
   have ad:Continuous (fun s=>d (p.1,s) vv) :=
    (hβ vv).continuousOn.comp_continuous (continuous_const.prodMk JF)
     fun s=>⟨hp.1,trivial⟩
   exact (Y7 (ad.intervalIntegrable 0 p.2)
    (ad.stronglyMeasurableAtFilter volume (nhds p.2)) ad.continuousAt).deriv
  have am:rR vv=d p vv:=by
   simp only[rR,Zr,sub_eq_self,d6,Zm,Z6];have hd:fderiv R (fun q:F×R=>(q.1,(0:R))) p (0,1)=0:=by
    rw[(hasFDerivAt_fst.prodMk (JM (0:R) p)).fderiv];rfl
   exact (d (p.1,0)).map_coord_zero 0 hd
  exact bj.trans am.symm
 ext v
 let e:Fin 2->Fin (m+1)->F×R
  | 0,i=>((v i).1,0)
  | 1,_ => (0,1)
 let c:Fin 2->Fin (m+1)->R
  | 0,_ => 1
  | 1,i=>(v i).2
 have hv:v=fun i=>∑ r:Fin 2,c r i•e r i:=by
  ext i:1;apply QB <;> simp[YD,c,e]
 have aG:∀ A:(F×R)[⋀^Fin (m+1)]→ₗ[R] R,A v =
   ∑ σ:Fin (m+1)->Fin 2,(∏ i,c (σ i) i)*A (fun i=>e (σ i) i):=fun A=>by
  conv_lhs=>rw[hv]
  change A.toMultilinearMap _ = _;rw[Zt];simp only[Zu,Zn,Je,Qq]
 rw[aG L,aG rR];refine Zw rfl fun σ _ => Ja _ ?_;by_cases h0:∀ i,σ i=0
 ·simp only[h0,e];exact ao (fun i=>(v i).1)
 ·push Not at h0
  rcases h0 with ⟨i0,c2⟩
  have aH:σ i0=1:=YT (by have:=(σ i0).2;have:(σ i0:ℕ)≠0:=fun h=>c2 (YT h);omega)
  by_cases h2:∃ i1,i1≠i0∧σ i1=1
  ·rcases h2 with ⟨i1,bk,cc⟩;have aF:e (σ i1) i1=e (σ i0) i0:=by rw[cc,aH]
   rw[L.map_eq_zero_of_eq _ aF bk,rR.map_eq_zero_of_eq _ aF bk]
  ·push Not at h2
   have ae:∀ j:Fin m,σ (i0.succAbove j)=0:=fun j=>by
    have bl:=h2 (i0.succAbove j) (i0.succAbove_ne j)
    exact YT (by
      have:=(σ (i0.succAbove j)).2;have:(σ (i0.succAbove j):ℕ)≠1:=fun h=>bl (YT h);omega)
   have bm:(fun i=>e (σ i) i) =
     Z4 (fun i=>e (σ i) i) i0 (0,1):=by
    ext i:1;by_cases h:i=i0
    ·subst h;rw[Z3,aH]
    ·rw[Z2 h]
   have aN:(fun i=>e (σ i) i)∘i0.succAbove=fun j=>((v (i0.succAbove j)).1,0):=by
    ext j:1;show e (σ (i0.succAbove j)) (i0.succAbove j) = _;rw[ae j]
   rw[bm,cR L,cR rR,aN,b3]
abbrev b2{E H:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H) (M:Type*)[TopologicalSpace M][ChartedSpace H M] (k:ℕ) :=
 ∀ x:M,KK I x [⋀^Fin k]→ₗ[R] R
structure bq {E H:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H) (F:Type*)[NormedAddCommGroup F][NormedSpace R F]
  (M:Type*)[TopologicalSpace M][ChartedSpace H M] where
 e:OpenPartialHomeomorph M F
 smooth_to:ContMDiffOn I 𝓘(R,F) ∞ e e.source
 smooth_inv:ContMDiffOn 𝓘(R,F) I ∞ e.symm e.target
def aO{E H:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H) (F:Type*)[NormedAddCommGroup F][NormedSpace R F]
  (M:Type*)[TopologicalSpace M][ChartedSpace H M]:Prop :=
 ∀ x:M,∃ c:bq I F M,x∈c.e.source
lemma aT{F M:Type*} [NormedAddCommGroup F][NormedSpace R F]
  [TopologicalSpace M][ChartedSpace F M][IsManifold 𝓘(R,F) ∞ M] :
  aO 𝓘(R,F) F M:=fun x =>
 ⟨⟨chartAt F x,Jx,Jy⟩,Kw F x⟩
def ej(F:Type*)[NormedAddCommGroup F][NormedSpace R F] : bq 𝓘(R,F) F F where
 e:=OpenPartialHomeomorph.refl F
 smooth_to:=contMDiff_id.contMDiffOn
 smooth_inv:=contMDiff_id.contMDiffOn
def bq.prod {E₁ H₁ F₁ M₁ E₂ H₂ F₂ M₂:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  {I₁:KL E₁ H₁} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  {I₂:KL E₂ H₂} [NormedAddCommGroup F₂][NormedSpace R F₂]
  [TopologicalSpace M₂][ChartedSpace H₂ M₂]
  (d:bq I₁ F₁ M₁) (k:bq I₂ F₂ M₂) :
  bq (I₁.prod I₂) (F₁×F₂) (M₁×M₂) where
 e:=d.e.prod k.e
 smooth_to:=(contMDiff_fst.prodMk_space Jt).comp_contMDiffOn
  (d.smooth_to.prodMap k.smooth_to)
 smooth_inv:=(d.smooth_inv.prodMap k.smooth_inv).comp
  (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun _ h=>h
lemma aO.prod {E₁ H₁ F₁ M₁ E₂ H₂ F₂ M₂:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  {I₁:KL E₁ H₁} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  {I₂:KL E₂ H₂} [NormedAddCommGroup F₂][NormedSpace R F₂]
  [TopologicalSpace M₂][ChartedSpace H₂ M₂]
  (aa:aO I₁ F₁ M₁) (ab:aO I₂ F₂ M₂) :
  aO (I₁.prod I₂) (F₁×F₂) (M₁×M₂):=fun ⟨x₁,x₂⟩=>by
 obtain⟨d,hx₁⟩:=aa x₁;obtain⟨k,hx₂⟩:=ab x₂;exact⟨d.prod k,⟨hx₁,hx₂⟩⟩
def bq.restrOpen {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {Ω:Set M} (d:IsOpen Ω):bq I F M where
 e:=c.e.restrOpen Ω d
 smooth_to:=c.smooth_to.mono inter_subset_left
 smooth_inv:=c.smooth_inv.mono (fun z hz=>by
  have h1:=c.e.map_source ((c.e.restrOpen Ω d).map_target hz).1
  have h2:c.e ((c.e.restrOpen Ω d).symm z)=z:=(c.e.restrOpen Ω d).right_inv hz;rwa[h2] at h1)
lemma bq.contMDiffAt_to {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {x:M} (hx:x∈c.e.source) :
  ContMDiffAt I 𝓘(R,F) ∞ c.e x :=
 c.smooth_to.contMDiffAt (c.e.open_source.mem_nhds hx)
lemma bq.contMDiffAt_inv {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {z:F} (hz:z∈c.e.target) :
  ContMDiffAt 𝓘(R,F) I ∞ c.e.symm z :=
 c.smooth_inv.contMDiffAt (c.e.open_target.mem_nhds hz)
lemma bq.inv_to_d {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {x:M} (hx:x∈c.e.source) (v:KK I x) :
  mfderiv 𝓘(R,F) I c.e.symm (c.e x) (mfderiv I 𝓘(R,F) c.e x v)=v:=by
 have k:=J6 x ((c.contMDiffAt_inv (c.e.map_source hx)).mdifferentiableAt o)
  ((c.contMDiffAt_to hx).mdifferentiableAt o)
 have d:c.e.symm∘c.e =ᶠ[nhds x] id:=by
  filter_upwards[c.e.open_source.mem_nhds hx] with y hy;exact c.e.left_inv hy
 rw[d.mfderiv_eq,J8] at k;exact (Ja (fun L=>L v) k).symm
lemma bq.to_inv_d {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {z:F} (hz:z∈c.e.target) (u:F) :
  mfderiv I 𝓘(R,F) c.e (c.e.symm z) (mfderiv 𝓘(R,F) I c.e.symm z u)=u:=by
 have k:=J6 z ((c.contMDiffAt_to (c.e.map_target hz)).mdifferentiableAt o)
  ((c.contMDiffAt_inv hz).mdifferentiableAt o)
 have d:c.e∘c.e.symm =ᶠ[nhds z] id:=by
  filter_upwards[c.e.open_target.mem_nhds hz] with w hw;exact c.e.right_inv hw
 rw[d.mfderiv_eq,J8] at k;exact (Ja (fun L=>L u) k).symm
lemma bq.exists_bumpVF {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (c:bq I F M) {d:M} (ag:d∈c.e.source) :
  ∃(r:R),0< r∧ZS (c.e d) r⊆c.e.target ∧∀ u:F,∃ V:∀ x:M,KK I x,
    QL I V ∧
    ∀ z∈ZS (c.e d) r,V (c.e.symm z)=mfderiv 𝓘(R,F) I c.e.symm z u:=by
 obtain⟨rR,hR,aa⟩:=ZT.1 c.e.open_target (c.e d) (c.e.map_source ag)
 refine⟨rR/4,by linarith,(ZU (by linarith)).trans aa,fun u => ?_⟩
 let χ:ContDiffBump (c.e d):=⟨rR/4,rR/2,by linarith,by linarith⟩
 have hcb:ZJ (c.e d) (rR/2)⊆c.e.target :=(Metric.closedBall_subset_ball (by linarith)).trans aa
 let K:Set M:=c.e.symm '' ZJ (c.e d) (rR/2)
 have ae:K⊆c.e.source:=fun _ ⟨z,hz,hzy⟩=>hzy▸c.e.map_target (hcb hz)
 have k:IsClosed K :=((ProperSpace.isCompact_closedBall (c.e d) (rR/2)).image_of_continuousOn
   (c.e.continuousOn_symm.mono hcb)).isClosed
 let V:∀ x:M,KK I x:=fun x =>if hx:x∈c.e.source then cast (Ja (KK I) (c.e.left_inv hx))
   (χ (c.e x)•mfderiv 𝓘(R,F) I c.e.symm (c.e x) u) else 0
 refine⟨V,fun x => ?_,fun z hz => ?_⟩
 ·by_cases hx:x∈c.e.source
  ·
   have ak:ContMDiffAt 𝓘(R,F) 𝓘(R,F).tangent ∞
     (fun z:F=>(⟨z,χ z•u⟩:TangentBundle 𝓘(R,F) F)) (c.e x) :=
    Q9.2 ⟨contMDiffAt_id,by
     have hs:ContMDiffAt 𝓘(R,F) 𝓘(R,F) ∞ (fun z:F=>χ z•u) (c.e x) :=
      ((χ.contDiff.contDiffAt (x:=c.e x)).smul (contDiffAt_const (c:=u))).contMDiffAt
     simpa[Qa] using hs⟩
   have an:ContMDiffAt 𝓘(R,F).tangent I.tangent ∞ (tangentMap 𝓘(R,F) I c.e.symm)
     ⟨c.e x,χ (c.e x)•u⟩ :=
    br c.smooth_inv c.e.open_target (c.e.map_source hx) _
   have af:=(an.comp (c.e x) ak).comp x (c.contMDiffAt_to hx);refine af.congr_of_eventuallyEq ?_
   filter_upwards[c.e.open_source.mem_nhds hx] with y hy
   refine Bundle.TotalSpace.ext (c.e.left_inv hy).symm ?_
   have ab:V y=cast (Ja (KK I) (c.e.left_inv hy))
     (χ (c.e y)•mfderiv 𝓘(R,F) I c.e.symm (c.e y) u):=dif_pos hy
   dsimp only[Z0,tangentMap];rw[ab];refine (cast_heq _ _).trans ?_
   exact heq_of_eq ((mfderiv 𝓘(R,F) I c.e.symm (c.e y)).map_smul _ _).symm
  ·
   have ao:x∈Kᶜ:=fun h=>hx (ae h)
   have hzero:ContMDiffAt I I.tangent ∞
     (fun y:M=>(⟨y,(0:KK I y)⟩:TangentBundle I M)) x :=
    (Bundle.contMDiff_zeroSection R (KK I)).contMDiffAt
   refine hzero.congr_of_eventuallyEq ?_;filter_upwards[k.isOpen_compl.mem_nhds ao] with y hy
   change (⟨y,V y⟩:TangentBundle I M)=⟨y,0⟩;have ab:V y=0:=by
    by_cases ac:y∈c.e.source
    ·have hdist:rR/2<dist (c.e y) (c.e d):=by
      by_contra am;exact hy ⟨c.e y,ZK.2 (not_lt.1 am),c.e.left_inv ac⟩
     have ab:V y = _:=dif_pos ac;rw[ab,χ.zero_of_le_dist (Kr hdist),Kf,cast_eq_iff_heq]
     exact (by rw[c.e.left_inv ac]:HEq (0:KK I (c.e.symm (c.e y))) (0:KK I y))
    ·exact dif_neg ac
   rw[ab]
 ·have hzt:z∈c.e.target:=hcb (ZV
   (ZU (by linarith) hz))
  have ap:c.e.symm z∈c.e.source:=c.e.map_target hzt;have al:V (c.e.symm z) = _:=dif_pos ap
  rw[al,χ.one_of_mem_closedBall (by rw[c.e.right_inv hzt];exact ZV hz),Kg,cast_eq_iff_heq]
  have aD:c.e (c.e.symm z)=z:=c.e.right_inv hzt;rw[aD]
def a5{E H G M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H)[NormedAddCommGroup G][NormedSpace R G]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  (d:G->M) (α:b2 I M k):de G k:=fun z =>
 (α (d z)).compLinearMap (mfderiv 𝓘(R,G) I d z).toLinearMap
lemma du{E H G₁ G₂ M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] (I:KL E H)
  [NormedAddCommGroup G₁][NormedSpace R G₁][NormedAddCommGroup G₂][NormedSpace R G₂]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {φ:G₁->G₂} {d:G₂->M} {z:G₁}
  (aa:DifferentiableAt R φ z) (ab:MDifferentiableAt 𝓘(R,G₂) I d (φ z))
  (α:b2 I M k) :
  a5 I (d∘φ) α z=d6 φ (a5 I d α) z:=by
 ext v
 change α (d (φ z)) (fun i=>mfderiv 𝓘(R,G₁) I (d∘φ) z (v i)) =
  α (d (φ z)) (fun i=>mfderiv 𝓘(R,G₂) I d (φ z) (fderiv R φ z (v i)))
 congr 1;funext i
 have hc:=Ja (fun L=>L (v i)) (J6 z ab aa.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
 exact hc.trans (Ja (mfderiv 𝓘(R,G₂) I d (φ z))
  (Ja (fun L=>L (v i)) aa.hasFDerivAt.hasMFDerivAt.mfderiv))
lemma bq.smooth_coordVF {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F]
  [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  (c:bq I F M) {V:∀ x:M,KK I x} (hV:QL I V) :
  KO (fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V (c.e.symm z))) c.e.target:=by
 apply contMDiffOn_iff_contDiffOn.1;intro z hz
 have h1:ContMDiffAt 𝓘(R,F) I.tangent ∞
   (fun w=>(⟨c.e.symm w,V (c.e.symm w)⟩:TangentBundle I M)) z :=
  (hV (c.e.symm z)).comp z (c.contMDiffAt_inv hz)
 have h2:ContMDiffAt I.tangent 𝓘(R,F).tangent ∞ (tangentMap I 𝓘(R,F) c.e)
   ⟨c.e.symm z,V (c.e.symm z)⟩ :=
  br c.smooth_to c.e.open_source (c.e.map_target hz) _
 exact (cf.contMDiffAt.comp z (h2.comp z h1)).contMDiffWithinAt
lemma bz{E H F G M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [NormedAddCommGroup G][NormedSpace R G]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {k:ℕ} {α:b2 I M k} (aJ:QO I α)
  {W:Set G} (hW:IsOpen W) {ψ:G->M} (af:ContMDiffOn 𝓘(R,G) I ∞ ψ W) :
  aq W (a5 I ψ α):=by
 intro v ad ak;obtain⟨c,ac⟩:=hF (ψ ad);obtain⟨r,hr,aI,ah⟩:=c.exists_bumpVF ac;let b:=Qf R F
 let cr:Fin (Qg R F)->F→L[R]R:=fun j =>Yn
   ((Finsupp.lapply j:(Fin (Qg R F) →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
 choose X hXsm hXeq using fun j=>ah (b j)
 let B:Set M:=c.e.source∩c.e ⁻¹' ZS (c.e (ψ ad)) r
 have ae:IsOpen B:=c.e.continuousOn.isOpen_inter_preimage c.e.open_source ZM
 have ao:ad∈W∩ψ ⁻¹' B :=⟨ak,ac,ZN hr⟩
 have d:IsOpen (W∩ψ ⁻¹' B):=af.continuousOn.isOpen_inter_preimage hW ae;let φ:G->F:=c.e∘ψ
 have ap:KO φ (W∩ψ ⁻¹' B):=by
  apply contMDiffOn_iff_contDiffOn.1
  exact (c.smooth_to.comp (af.mono inter_subset_left) fun _ hz=>hz.2.1)
 have aG:∀ i,KO (fun z=>fderiv R φ z (v i)) (W∩ψ ⁻¹' B):=fun i =>
  (ap.fderiv_of_isOpen d aS).clm_apply (Jz (c:=v i))
 have ab:KO
   (fun z=>∑ σ:Fin k->Fin (Qg R F),
    (∏ i:Fin k,cr (σ i) (fderiv R φ z (v i))) *
     α (ψ z) (fun i=>X (σ i) (ψ z))) (W∩ψ ⁻¹' B):=by
  refine Qv (s:=ZI) fun σ _ => ContDiffOn.mul ?_ ?_
  ·have aH:(fun z => ∏ i,cr (σ i) (fderiv R φ z (v i))) =
     ∏ i:Fin k,fun z=>cr (σ i) (fderiv R φ z (v i)):=by
    ext z;simp[Finset.prod_apply]
   rw[aH]
   exact Finset.prod_induction _ (fun g=>KO g (W∩ψ ⁻¹' B))
    (fun _ _ ha hb=>ha.mul hb) (Jz (c:=(1:R))) fun i _ =>
    (cr (σ i)).contDiff.contDiffOn.comp (aG i) (mapsTo_univ _ _)
  ·apply contMDiffOn_iff_contDiffOn.1
   exact (aJ (fun i=>X (σ i)) fun i=>hXsm (σ i)).comp_contMDiffOn
    (af.mono inter_subset_left)
 refine ((ab.contDiffAt (d.mem_nhds ao)).congr_of_eventuallyEq ?_).contDiffWithinAt
 filter_upwards[d.mem_nhds ao] with z hz
 have aE:ContMDiffAt 𝓘(R,G) I ∞ ψ z:=af.contMDiffAt (hW.mem_nhds hz.1)
 have aD:DifferentiableAt R φ z :=(ap.contDiffAt (d.mem_nhds hz)).differentiableAt o
 have an:(fun i=>mfderiv 𝓘(R,G) I ψ z (v i)) =
   fun i=>∑ j,cr j (fderiv R φ z (v i))•X j (ψ z):=by
  ext i
  have aF:fderiv R φ z (v i)=mfderiv I 𝓘(R,F) c.e (ψ z) (mfderiv 𝓘(R,G) I ψ z (v i)) :=
   (Ja (fun L=>L (v i)) aD.hasFDerivAt.hasMFDerivAt.mfderiv.symm).trans
    (Ja (fun L=>L (v i)) (J6 z
     ((c.contMDiffAt_to hz.2.1).mdifferentiableAt o)
     (aE.mdifferentiableAt o)))
  have am:∀ j,X j (ψ z)=mfderiv 𝓘(R,F) I c.e.symm (c.e (ψ z)) (b j):=fun j=>by
   have h1:=hXeq j (c.e (ψ z)) hz.2.2;rwa[c.e.left_inv hz.2.1] at h1
  have ab:(∑ j,b.repr (fderiv R φ z (v i)) j•X j (ψ z)) =
    mfderiv 𝓘(R,F) I c.e.symm (c.e (ψ z)) (∑ j,b.repr (fderiv R φ z (v i)) j•b j):=by
   symm;refine (_root_.map_sum (mfderiv 𝓘(R,F) I c.e.symm (c.e (ψ z))) _ ZI).trans ?_
   refine Zw rfl fun j _ => ?_;rw[am j];exact (mfderiv 𝓘(R,F) I c.e.symm (c.e (ψ z))).map_smul _ _
  exact ((ab.trans (Ja (mfderiv 𝓘(R,F) I c.e.symm (c.e (ψ z)))
   ((b.sum_repr (fderiv R φ z (v i))).trans aF))).trans (c.inv_to_d hz.2.1 _)).symm
 change α (ψ z) (fun i=>mfderiv 𝓘(R,G) I ψ z (v i)) = _;rw[an]
 change (α (ψ z)).toMultilinearMap _ = _;rw[Zt];simp only[Zu,Zn,Je,Qq]
lemma dT{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  {k:ℕ} {α:b2 I M k}
  (h:∀ x:M,∃ c:bq I F M,x∈c.e.source ∧aq c.e.target (a5 I c.e.symm α)) :
  QO I α:=by
 intro V hV x;obtain⟨c,hx,aa⟩:=h x
 have hloc:KO (fun z=>(a5 I c.e.symm α z)
   (fun i=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V i (c.e.symm z)))) c.e.target :=
  aa.eval_smooth contDiffOn_id (mapsTo_id _) fun i=>c.smooth_coordVF (hV i)
 have d:ContMDiffAt I 𝓘(R,R) ∞
   ((fun z=>(a5 I c.e.symm α z)
    (fun i=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V i (c.e.symm z))))∘c.e) x :=
  (hloc.contDiffAt (c.e.open_target.mem_nhds (c.e.map_source hx))).contMDiffAt.comp x
   (c.contMDiffAt_to hx)
 refine d.congr_of_eventuallyEq ?_;filter_upwards[c.e.open_source.mem_nhds hx] with y hy
 have h1:∀ i,mfderiv 𝓘(R,F) I c.e.symm (c.e y)
   (mfderiv I 𝓘(R,F) c.e (c.e.symm (c.e y)) (V i (c.e.symm (c.e y))))=V i y:=fun i=>by
  have heq:c.e.symm (c.e y)=y:=c.e.left_inv hy;have hi:=c.inv_to_d hy (V i y)
  revert heq hi;generalize c.e.symm (c.e y)=y';intro heq;subst heq;exact id
 simp only[Z0,a5]
 exact ((Ja (α (c.e.symm (c.e y))) (funext h1)).trans
  (Ja (fun p=>α p (fun i=>V i y)) (c.e.left_inv hy))).symm
lemma bq.coord_mlieBracket {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  (c:bq I F M) {U V:∀ x:M,KK I x}
  (hU:QL I U) (hV:QL I V)
  {x:M} (hx:x∈c.e.source) :
  let WU:F->F:=fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (U (c.e.symm z))
  let WV:F->F:=fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V (c.e.symm z))
  mfderiv I 𝓘(R,F) c.e x (Ya I U V x) =
   fderiv R WV (c.e x) (WU (c.e x))-fderiv R WU (c.e x) (WV (c.e x)):=by
 intro WU WV;have hz:c.e x∈c.e.target:=c.e.map_source hx
 have:IsManifold I (minSmoothness R 2) M:=IsManifold.of_le bv
 have d:∀(A:∀ y:M,KK I y) {z:F} (hzt:z∈c.e.target),
   (Y9 𝓘(R,F) I c.e.symm A z:F) =
    mfderiv I 𝓘(R,F) c.e (c.e.symm z) (A (c.e.symm z)):=fun A {z} hzt=>by
  let ac:KK 𝓘(R,F) z ≃L[R] KK I (c.e.symm z) :=ContinuousLinearEquiv.equivOfInverse
    (mfderiv 𝓘(R,F) I c.e.symm z)
    (mfderiv I 𝓘(R,F) c.e (c.e.symm z))
    (c.to_inv_d hzt) (fun v=>by
     have h1:=c.inv_to_d (c.e.map_target hzt) v;have h2:c.e (c.e.symm z)=z:=c.e.right_inv hzt
     revert h1;rw[h2];exact id)
  change Zc (ac:KK 𝓘(R,F) z→L[R]_) (A (c.e.symm z)) =ac.symm (A (c.e.symm z));rw[Zd];rfl
 have ae:∀(A:∀ y:M,KK I y),QL I A →
   MDifferentiableAt I I.tangent (fun y=>(⟨y,A y⟩:TangentBundle I M)) (c.e.symm (c.e x)) :=
  fun A hA=>(hA _).mdifferentiableAt o
 have ab:=Yb (n:=∞) (ae U hU) (ae V hV)
  (c.contMDiffAt_inv hz) bv
 have ad:(Y9 𝓘(R,F) I c.e.symm (Ya I U V) (c.e x):F) =
   mfderiv I 𝓘(R,F) c.e x (Ya I U V x):=by
  rw[d _ hz,c.e.left_inv hx]
 have k:(fun z=>(Y9 𝓘(R,F) I c.e.symm U z:F)) =ᶠ[nhds (c.e x)] WU:=by
  filter_upwards[c.e.open_target.mem_nhds hz] with z hzt;exact d U hzt
 have aa:(fun z=>(Y9 𝓘(R,F) I c.e.symm V z:F)) =ᶠ[nhds (c.e x)] WV:=by
  filter_upwards[c.e.open_target.mem_nhds hz] with z hzt;exact d V hzt
 have af:(Ya 𝓘(R,F) (Y9 𝓘(R,F) I c.e.symm U)
   (Y9 𝓘(R,F) I c.e.symm V) (c.e x):F) =
   fderiv R WV (c.e x) (WU (c.e x))-fderiv R WU (c.e x) (WV (c.e x)):=by
  simp only[Ya,Yc,extChartAt_model_space_eq_id,Qb,Qc,Qd,preimage_univ,univ_inter,Yd]
  refine (Jb Ye (c.e x)).trans ?_;simp only[Yf,Ye]
  have ah:fderivWithin R (fun z:F=>(Y9 𝓘(R,F) I c.e.symm V z:F)) univ (c.e x) =
    fderiv R WV (c.e x):=(Jb J9 (c.e x)).trans aa.fderiv_eq
  have ag:fderivWithin R (fun z:F=>(Y9 𝓘(R,F) I c.e.symm U z:F)) univ (c.e x) =
    fderiv R WU (c.e x):=(Jb J9 (c.e x)).trans k.fderiv_eq
  exact congrArg₂ Sub.sub
   ((Ja (fun L:F→L[R]F=>L (Y9 𝓘(R,F) I c.e.symm U (c.e x):F)) ah).trans
    (Ja (fderiv R WV (c.e x)) k.self_of_nhds))
   ((Ja (fun L:F→L[R]F=>L (Y9 𝓘(R,F) I c.e.symm V (c.e x):F)) ag).trans
    (Ja (fderiv R WU (c.e x)) aa.self_of_nhds))
 exact ad.symm.trans ((Ja (fun v:KK 𝓘(R,F) (c.e x)=>(v:F)) ab).trans af)
lemma cV{E H F K M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [NormedAddCommGroup K][NormedSpace R K]
  [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {U V:∀ x:M,KK I x}
  (hU:QL I U) (hV:QL I V)
  {f:M->K} (hf:ContMDiff I 𝓘(R,K) ∞ f) (x:M) :
  ch I f x (Ya I U V x) =ch I (fun y=>ch I f y (V y)) x (U x) -
   ch I (fun y=>ch I f y (U y)) x (V x):=by
 obtain⟨c,hx⟩:=hF x;have hz:c.e x∈c.e.target:=c.e.map_source hx;let g:F->K:=f∘c.e.symm
 have hg:KO g c.e.target :=contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn c.smooth_inv)
 let WU:F->F:=fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (U (c.e.symm z))
 let WV:F->F:=fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V (c.e.symm z))
 have ag:ContDiffAt R ∞ g (c.e x):=hg.contDiffAt (c.e.open_target.mem_nhds hz)
 have hdg:DifferentiableAt R g (c.e x):=ag.differentiableAt o
 have ac:DifferentiableAt R (fderiv R g) (c.e x) :=
  ((hg.fderiv_of_isOpen c.e.open_target aS).contDiffAt
   (c.e.open_target.mem_nhds hz)).differentiableAt o
 have af:∀{y:M} (hy:y∈c.e.source) (v:KK I y),
   ch I f y v=fderiv R g (c.e y) (mfderiv I 𝓘(R,F) c.e y v):=fun {y} hy v=>by
  have aa:f =ᶠ[nhds y] g∘c.e:=by
   filter_upwards[c.e.open_source.mem_nhds hy] with w hw
   simp only[g,Z0,c.e.left_inv hw]
  have k:=(hg.contDiffAt (c.e.open_target.mem_nhds (c.e.map_source hy))).differentiableAt
   o
  have hc:=Ja (fun L=>L v)
   (J6 y k.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((c.contMDiffAt_to hy).mdifferentiableAt o))
  exact (Ja (fun L=>L v) (aa.mfderiv_eq:mfderiv I 𝓘(R,K) f y = _)).trans
   (hc.trans (Ja (fun L=>L (mfderiv I 𝓘(R,F) c.e y v)) k.hasFDerivAt.hasMFDerivAt.mfderiv))
 have d:∀(A B:∀ y:M,KK I y) (WA WB:F->F),
   (∀ z,WA z=mfderiv I 𝓘(R,F) c.e (c.e.symm z) (A (c.e.symm z))) →
   (∀ z,WB z=mfderiv I 𝓘(R,F) c.e (c.e.symm z) (B (c.e.symm z))) →
   KO WB c.e.target →
   ch I (fun y=>ch I f y (B y)) x (A x) =fderiv R (fderiv R g) (c.e x) (WA (c.e x)) (WB (c.e x)) +
    fderiv R g (c.e x) (fderiv R WB (c.e x) (WA (c.e x))):=by
  intro A B WA WB hWA hWB hWBsm;let h:F->K:=fun z=>fderiv R g z (WB z)
  have ad:=(hWBsm.contDiffAt (c.e.open_target.mem_nhds hz)).differentiableAt o
  have ae:HasFDerivAt h
    ((fderiv R g (c.e x)).comp (fderiv R WB (c.e x)) +
     (fderiv R (fderiv R g) (c.e x)).flip (WB (c.e x))) (c.e x) :=
   ac.hasFDerivAt.clm_apply ad.hasFDerivAt
  have aa:(fun y=>ch I f y (B y)) =ᶠ[nhds x] h∘c.e:=by
   filter_upwards[c.e.open_source.mem_nhds hx] with y hy
   rw[af hy];dsimp only[h,Z0];rw[hWB,c.e.left_inv hy]
  change mfderiv I 𝓘(R,K) _ x (A x) = _
  have h1:=(Ja (fun L=>L (A x)) (aa.mfderiv_eq:mfderiv I 𝓘(R,K) _ x = _)).trans
   ((Ja (fun L=>L (A x)) (J6 x ae.hasMFDerivAt.mdifferentiableAt
    ((c.contMDiffAt_to hx).mdifferentiableAt o))).trans
    (Ja (fun L=>L (mfderiv I 𝓘(R,F) c.e x (A x))) ae.hasMFDerivAt.mfderiv))
  refine h1.trans ?_;have ab:mfderiv I 𝓘(R,F) c.e x (A x)=WA (c.e x):=by rw[hWA,c.e.left_inv hx]
  rw[ab];exact Ke _ _
 have ah:fderiv R (fderiv R g) (c.e x) (WU (c.e x)) (WV (c.e x)) =
   fderiv R (fderiv R g) (c.e x) (WV (c.e x)) (WU (c.e x)) :=
  ag.isSymmSndFDerivAt bv _ _
 rw[af hx,c.coord_mlieBracket hU hV hx,map_sub,
  d U V WU WV (fun _ => rfl) (fun _ => rfl) (c.smooth_coordVF hV),
  d V U WV WU (fun _ => rfl) (fun _ => rfl) (c.smooth_coordVF hU),ah]
 abel
lemma bq.dirDeriv_eq {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M]
  (c:bq I F M) {g:M->R} {x:M} (hx:x∈c.e.source)
  (hg:MDifferentiableAt I 𝓘(R,R) g x) (v:KK I x) :
  mfderiv I 𝓘(R,R) g x v =
   fderiv R (g∘c.e.symm) (c.e x) (mfderiv I 𝓘(R,F) c.e x v):=by
 have hz:c.e x∈c.e.target:=c.e.map_source hx
 have hg':MDifferentiableAt I 𝓘(R,R) g (c.e.symm (c.e x)):=by rwa[c.e.left_inv hx]
 have d:MDifferentiableAt 𝓘(R,F) 𝓘(R,R) (g∘c.e.symm) (c.e x) :=
  hg'.comp (c.e x) ((c.contMDiffAt_inv hz).mdifferentiableAt o)
 have hd:DifferentiableAt R (g∘c.e.symm) (c.e x):=d.differentiableAt
 have k:g =ᶠ[nhds x] (g∘c.e.symm)∘c.e:=by
  filter_upwards[c.e.open_source.mem_nhds hx] with y hy
  simp only[Z0,c.e.left_inv hy]
 exact (Ja (fun L=>L v) (k.mfderiv_eq:mfderiv I 𝓘(R,R) g x = _)).trans
  ((Ja (fun L=>L v) (J6 x d
   ((c.contMDiffAt_to hx).mdifferentiableAt o))).trans
   (Ja (fun L=>L (mfderiv I 𝓘(R,F) c.e x v)) hd.hasFDerivAt.hasMFDerivAt.mfderiv))
lemma cZ{E H F G M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [NormedAddCommGroup G][NormedSpace R G][FiniteDimensional R G]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {k:ℕ} {α:b2 I M k} {β:b2 I M (k+1)}
  (ah:QO I α) (hd:QR I α β)
  {W:Set G} (hW:IsOpen W) {ψ:G->M} (am:ContMDiffOn 𝓘(R,G) I ∞ ψ W) :
  ∀ z∈W,cU W (a5 I ψ α) z=a5 I ψ β z:=by
 have ap:∀(c:bq I F M) (aa:F),aa∈c.e.target →
   cU c.e.target (a5 I c.e.symm α) aa=a5 I c.e.symm β aa:=by
  intro c aa ae;have bt:aq c.e.target (a5 I c.e.symm α) :=bz hF ah c.e.open_target c.smooth_inv
  ext v;rw[bB c.e.open_target bt ae];set d:=c.e.symm aa;have ad:d∈c.e.source:=c.e.map_target ae
  have aJ:c.e d=aa:=c.e.right_inv ae;obtain⟨r,hr,aN,aH⟩:=c.exists_bumpVF ad
  choose V hVsm hVeq using fun i:Fin (k+1)=>aH (v i)
  have af:aa∈ZS (c.e d) r:=by rw[aJ];exact ZN hr
  have ac:∀ i,V i d=mfderiv 𝓘(R,F) I c.e.symm aa (v i):=fun i=>hVeq i aa af
  have aG:∀ i:Fin (k+1),
    QT I (V i) (fun p=>α p (fun j=>V (i.succAbove j) p)) d =
     fderiv R (fun z=>(a5 I c.e.symm α z) (v∘i.succAbove)) aa (v i):=by
   intro i
   have bi:ContMDiff I 𝓘(R,R) ∞ (fun p=>α p (fun j=>V (i.succAbove j) p)) :=
    ah _ fun j=>hVsm (i.succAbove j)
   change mfderiv I 𝓘(R,R) _ d (V i d) = _
   rw[c.dirDeriv_eq ad (bi.contMDiffAt.mdifferentiableAt o),ac i,c.to_inv_d ae,aJ]
   have aI:((fun p=>α p (fun j=>V (i.succAbove j) p))∘c.e.symm) =ᶠ[nhds aa]
     fun z=>(a5 I c.e.symm α z) (v∘i.succAbove):=by
    filter_upwards[Metric.isOpen_ball.mem_nhds af]
     with z hz
    dsimp only[Z0,a5,Zm,Z6];exact Ja (α (c.e.symm z)) (funext fun j=>hVeq _ z hz)
   rw[aI.fderiv_eq]
  rcases k with _ | m
  ·have h0:=hd V hVsm d;dsimp only[cb];rw[YE,YK,J0,Kb,<-aG 0]
   have bh:(fun p=>α p (fun j:Fin 0=>V (YF 0 j) p)) =
     fun p=>α p Fin.elim0:=funext fun p=>Ja (α p) (funext fun j=>YO j)
   have bl:QT I (V 0) (fun p=>α p YO) d=β d (fun i=>V i d):=by
    have bk:β d (fun i=>V i d) = _:=h0
    have bg:(Finset.univ.filter fun p:Fin 0×Fin 0=>p.1≤p.2) = ∅ :=Finset.eq_empty_of_isEmpty _
    simpa only [bg,Finset.sum_empty,K5,YE,YK,J0,Kb,bh] using bk.symm
   rw[bh,bl];exact Ja (β d) (funext fun i=>ac i)
  ·have h0:=hd V hVsm d;have bm:∀ a b:Fin (m+2),Ya I (V a) (V b) d=0:=by
    intro a b;apply (eO c.e c.smooth_to c.smooth_inv ad).injective;rw[map_zero]
    change mfderiv I 𝓘(R,F) c.e d (Ya I (V a) (V b) d)=0
    rw[c.coord_mlieBracket (hVsm a) (hVsm b) ad,aJ]
    have ag:∀ aF:Fin (m+2),
      (fun z=>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V aF (c.e.symm z))) =ᶠ[nhds aa]
       fun _ => v aF:=by
     intro aF
     filter_upwards[Metric.isOpen_ball.mem_nhds af]
      with z hz
     rw[hVeq aF z hz,c.to_inv_d (aN hz)]
    rw[(ag b).fderiv_eq,(ag a).fderiv_eq,QX,QX];exact Kk 0
   have ak:(∑ p∈Finset.univ.filter (fun p:Fin (m+1)×Fin (m+1)=>p.1≤p.2),
     (-1:R)^((p.1:ℕ)+(p.2:ℕ)+1) *α d (YP (Ya I (V p.1.castSucc) (V p.2.succ) d)
       (fun r=>V (p.1.castSucc.succAbove (p.2.succAbove r)) d)))=0 :=
    ZB fun p _ => by rw[bm,(α d).map_coord_zero 0 rfl,K8]
   rw[ak,K5] at h0;rw[cb];simp_rw[<-aG];rw[<-h0];exact Ja (β d) (funext fun i=>ac i)
 intro z hz;obtain⟨c,c0⟩:=hF (ψ z);let W':Set G:=W∩ψ ⁻¹' c.e.source
 have hW':IsOpen W':=am.continuousOn.isOpen_inter_preimage hW c.e.open_source
 have hz':z∈W':=⟨hz,c0⟩;let φ:G->F:=c.e∘ψ;have aE:KO φ W':=by
  apply contMDiffOn_iff_contDiffOn.1
  exact c.smooth_to.comp (am.mono inter_subset_left) fun _ hw=>hw.2
 have hm:MapsTo φ W' c.e.target:=fun _ hw=>c.e.map_source hw.2
 have al:aq c.e.target (a5 I c.e.symm α) :=bz hF ah c.e.open_target c.smooth_inv
 have aD:cU W (a5 I ψ α) z=cU W' (d6 φ (a5 I c.e.symm α)) z:=by
  have aI:a5 I ψ α =ᶠ[nhds z] d6 φ (a5 I c.e.symm α):=by
   filter_upwards[hW'.mem_nhds hz'] with w hw
   have bo:DifferentiableAt R φ w :=(aE.contDiffAt (hW'.mem_nhds hw)).differentiableAt o
   have bn:a5 I (c.e.symm∘φ) α w=d6 φ (a5 I c.e.symm α) w :=
    du I bo ((c.contMDiffAt_inv (hm hw)).mdifferentiableAt o) α
   have ab:c.e.symm∘φ =ᶠ[nhds w] ψ:=by
    filter_upwards[hW'.mem_nhds hw] with u hu
    simp only[φ,Z0,c.e.left_inv hu.2]
   rw[<-bn];ext v;dsimp only[a5,Zm,Z6]
   rw[ab.mfderiv_eq];exact Ja (fun p=>α p _) ab.self_of_nhds.symm
  have h1:=d5 hW hW' (bz hF ah hW am)
   ((bz hF ah hW am).mono inter_subset_left) hz hz' (EventuallyEq.refl _ _)
  have h2:=d5 hW' hW' ((bz hF ah hW am).mono inter_subset_left)
   (e5 hW' aE hm al) hz' hz' aI
  exact h1.trans h2
 rw[aD,g8 hW' c.e.open_target aE hm al hz'];dsimp only[d6];rw[ap c (φ z) (hm hz')]
 have bp:DifferentiableAt R φ z :=(aE.contDiffAt (hW'.mem_nhds hz')).differentiableAt o
 change d6 φ (a5 I c.e.symm β) z = _
 rw[<-du I bp ((c.contMDiffAt_inv (hm hz')).mdifferentiableAt o) β]
 have ab:c.e.symm∘φ =ᶠ[nhds z] ψ:=by
  filter_upwards[hW'.mem_nhds hz'] with u hu
  simp only[φ,Z0,c.e.left_inv hu.2]
 ext v;dsimp only[a5,Zm,Z6];rw[ab.mfderiv_eq];exact Ja (fun p=>β p _) ab.self_of_nhds
lemma eC{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  {k:ℕ} {α:b2 I M k} {β:b2 I M (k+1)}
  (h:∀ x:M,∃ c:bq I F M,x∈c.e.source ∧aq c.e.target (a5 I c.e.symm α) ∧
   ∀ z∈c.e.target,cU c.e.target (a5 I c.e.symm α) z=a5 I c.e.symm β z) :
  QR I α β:=by
 have al:QO I α:=dT fun x=>by
  obtain⟨c,hx,hs,_⟩:=h x;exact⟨c,hx,hs⟩
 rcases k with _ | m
 ·intro V hV x;obtain⟨c,hx,ad,hdc⟩:=h x;have hz:c.e x∈c.e.target:=c.e.map_source hx
  let w0:F:=mfderiv I 𝓘(R,F) c.e x (V 0 x);have h0:=Ja (fun A=>A (fun _ => w0)) (hdc (c.e x) hz)
  rw[bB c.e.open_target ad hz] at h0;simp only[cb,a5,w0] at h0
  have h0':fderiv R (fun z=>a5 I c.e.symm α z YO) (c.e x) w0 =
    β x (fun i=>V i x):=by
   have hl:(fun z=>(a5 I c.e.symm α z) (fun i:Fin 0=>(fun _ : Fin 1=>w0) (YF 0 i))) =
     fun z=>a5 I c.e.symm α z Fin.elim0:=by
    ext z;exact Ja (a5 I c.e.symm α z) (funext fun i=>YO i)
   have hr:(fun _ : Fin 1=>V 0 x)=fun i:Fin 1=>V i x:=by
    ext i;rw[QE i 0]
   have hr':a5 I c.e.symm β (c.e x) (fun _ : Fin 1=>w0)=β x (fun i:Fin 1=>V i x):=by
    dsimp only[a5,Zm,Z6,w0]
    refine (Ja (β (c.e.symm (c.e x))) (funext fun _ => c.inv_to_d hx (V 0 x))).trans ?_
    rw[hr];exact Ja (fun p=>β p (fun i=>V i x)) (c.e.left_inv hx)
   rw[YE,YK,J0,Kb] at h0;exact (Ja (fun fn=>fderiv R fn (c.e x) w0) hl).symm.trans (h0.trans hr')
  rw[<-h0']
  have aa:ContMDiff I 𝓘(R,R) ∞ (fun p=>α p YO) :=(al (fun i=>YO i) (fun i=>YO i)).congr fun p =>
    Ja (α p) (funext fun i=>YO i)
  symm;change mfderiv I 𝓘(R,R) (fun p=>α p YO) x (V 0 x) = _
  rw[c.dirDeriv_eq hx (aa.contMDiffAt.mdifferentiableAt o)]
  exact Ja (fun fn=>fderiv R fn (c.e x) (mfderiv I 𝓘(R,F) c.e x (V 0 x)))
   (funext fun z=>Ja (α (c.e.symm z)) (funext fun i=>YO i))
 ·intro V hV x;obtain⟨c,hx,ad,hdc⟩:=h x;have hz:c.e x∈c.e.target:=c.e.map_source hx
  let d:=a5 I c.e.symm α
  let W:Fin (m+2)->F->F:=fun i z =>mfderiv I 𝓘(R,F) c.e (c.e.symm z) (V i (c.e.symm z))
  have ac:∀ i,DifferentiableAt R (W i) (c.e x):=fun i =>
   ((c.smooth_coordVF (hV i)).contDiffAt (c.e.open_target.mem_nhds hz)).differentiableAt
    o
  have ag:∀ i:Fin (m+2),
    QT I (V i) (fun p=>α p (fun j=>V (i.succAbove j) p)) x =
     fderiv R (fun z=>d z (fun j=>W (i.succAbove j) (c.e x))) (c.e x) (W i (c.e x)) +
     ∑ j:Fin (m+1),d (c.e x) (Z4 (fun j=>W (i.succAbove j) (c.e x)) j
      (fderiv R (W (i.succAbove j)) (c.e x) (W i (c.e x)))):=by
   intro i
   have aa:ContMDiff I 𝓘(R,R) ∞ (fun p=>α p (fun j=>V (i.succAbove j) p)) :=
    al _ fun j=>hV (i.succAbove j)
   change mfderiv I 𝓘(R,R) _ x (V i x) = _
   rw[c.dirDeriv_eq hx (aa.contMDiffAt.mdifferentiableAt o)]
   have aD:((fun p=>α p (fun j=>V (i.succAbove j) p))∘c.e.symm) =ᶠ[nhds (c.e x)]
     fun z=>d z (fun j=>W (i.succAbove j) z):=by
    filter_upwards[c.e.open_target.mem_nhds hz] with z hzt
    dsimp only[Z0,d,a5,Zm,Z6,W];refine Ja (α (c.e.symm z)) (funext fun j => ?_)
    have hi:=c.inv_to_d (c.e.map_target hzt) (V (i.succAbove j) (c.e.symm z))
    rw[c.e.right_inv hzt] at hi;exact hi.symm
   have aE:mfderiv I 𝓘(R,F) c.e x (V i x)=W i (c.e x):=by
    dsimp only[W];rw[c.e.left_inv hx]
   rw[aD.fderiv_eq,aE]
   have ah:=ad.fderiv_eval c.e.open_target (φ:=fun z=>z) differentiableAt_fun_id hz
    (fun j=>ac (i.succAbove j)) (W i (c.e x))
   rw[fderiv_fun_id,Z8] at ah;exact ah
  have ae:(∑ i:Fin (m+2),(-1:R)^(i:ℕ) *QT I (V i) (fun p=>α p (fun j=>V (i.succAbove j) p)) x) =
    β x (fun i=>V i x) +
    ∑ i:Fin (m+2),(-1:R)^(i:ℕ) *∑ j:Fin (m+1),d (c.e x) (Z4 ((fun r=>W r (c.e x))∘i.succAbove) j
      (fderiv R (W (i.succAbove j)) (c.e x) (W i (c.e x)))):=by
   have h0:=Ja (fun A=>A (fun i=>W i (c.e x))) (hdc (c.e x) hz);rw[bB c.e.open_target ad hz] at h0
   have h0':cb d (c.e x) (fun i=>W i (c.e x))=β x (fun i=>V i x):=by
    refine h0.trans ?_;simp only[a5,W]
    have h1:∀ i,mfderiv 𝓘(R,F) I c.e.symm (c.e x)
      (mfderiv I 𝓘(R,F) c.e (c.e.symm (c.e x)) (V i (c.e.symm (c.e x))))=V i x:=fun i=>by
     have heq:c.e.symm (c.e x)=x:=c.e.left_inv hx
     have:=c.inv_to_d hx (V i x)
     revert heq this;generalize c.e.symm (c.e x)=y;intro heq;subst heq;exact id
    exact (Ja (β (c.e.symm (c.e x))) (funext h1)).trans
     (Ja (fun y=>β y (fun i=>V i x)) (c.e.left_inv hx))
   rw[<-h0',cb,<-ZC];refine Zw rfl fun i _ => ?_;rw[ag i,mul_add];rfl
  rw[ae,dS (d (c.e x)) (fun r=>W r (c.e x)) (fun am an=>fderiv R (W an) (c.e x) (W am (c.e x)))]
  suffices hzero:(∑ p:Fin (m+1)×Fin (m+1) with p.1≤p.2,
    (-1:R)^((p.1:ℕ)+(p.2:ℕ)) *
     (d (c.e x)) (YP (fderiv R (W p.2.succ) (c.e x) (W p.1.castSucc (c.e x)) -
      fderiv R (W p.1.castSucc) (c.e x) (W p.2.succ (c.e x)))
      (fun r=>W (p.1.castSucc.succAbove (p.2.succAbove r)) (c.e x)))) +
   (∑ p:Fin (m+1)×Fin (m+1) with p.1≤p.2,
    (-1:R)^((p.1:ℕ)+(p.2:ℕ)+1) *(α x (YP (Ya I (V p.1.castSucc) (V p.2.succ) x)
      (fun j=>V (p.1.castSucc.succAbove (p.2.succAbove j)) x))))=0 by
   linarith
  rw[<-ZC];refine ZB fun p _ => ?_;have ap:=c.coord_mlieBracket (hV p.1.castSucc) (hV p.2.succ) hx
  have ak:d (c.e x) (YP
    (fderiv R (W p.2.succ) (c.e x) (W p.1.castSucc (c.e x)) -
     fderiv R (W p.1.castSucc) (c.e x) (W p.2.succ (c.e x)))
    (fun r=>W (p.1.castSucc.succAbove (p.2.succAbove r)) (c.e x))) =
    α x (YP (Ya I (V p.1.castSucc) (V p.2.succ) x)
     (fun r=>V (p.1.castSucc.succAbove (p.2.succAbove r)) x)):=by
   dsimp only[d,a5,Zm,Z6]
   refine (Ja (α (c.e.symm (c.e x))) (funext fun j=>YQ ?_ (fun r => ?_) j)).trans
    (Ja (fun y=>α y _) (c.e.left_inv hx))
   ·dsimp only[YR];rw[<-ap];exact c.inv_to_d hx _
   ·dsimp only[YS,W];have heq:c.e.symm (c.e x)=x:=c.e.left_inv hx
    have hi:=c.inv_to_d hx (V (p.1.castSucc.succAbove (p.2.succAbove r)) x)
    revert heq hi;generalize c.e.symm (c.e x)=y;intro heq;subst heq;exact id
  rw[ak,J1];ring
def dx{E H:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H) (F:Type*)[NormedAddCommGroup F][NormedSpace R F]
  {M:Type*} [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  (Ω:Set M) (α:b2 I M k):Prop :=
 ∀ x∈Ω,∃ c:bq I F M,x∈c.e.source∧c.e.source⊆Ω ∧aq c.e.target (a5 I c.e.symm α)
def ai{E H:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H) (F:Type*)[NormedAddCommGroup F][NormedSpace R F]
  [FiniteDimensional R F] {M:Type*} [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  (Ω:Set M) (α:b2 I M k) (d:b2 I M (k+1)):Prop :=
 ∀ x∈Ω,∃ c:bq I F M,x∈c.e.source∧c.e.source⊆Ω ∧aq c.e.target (a5 I c.e.symm α) ∧
  ∀ z∈c.e.target,cU c.e.target (a5 I c.e.symm α) z=a5 I c.e.symm d z
lemma ai.smooth {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} {α:b2 I M k} {β:b2 I M (k+1)} (h:ai I F Ω α β) :
  dx I F Ω α:=fun x hx=>by
 obtain⟨c,h1,h2,d,_⟩:=h x hx;exact⟨c,h1,h2,d⟩
lemma dx.mono {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω₁ Ω₂:Set M} (d:IsOpen Ω₁) (aa:Ω₁⊆Ω₂) {α:b2 I M k}
  (h:dx I F Ω₂ α):dx I F Ω₁ α:=fun x hx=>by
 obtain⟨c,ac,_,ab⟩:=h x (aa hx);let c':=c.restrOpen d
 exact⟨c',⟨ac,hx⟩,inter_subset_right,
  ab.mono (fun z hz=>by
   have h1:=c.e.map_source ((c.e.restrOpen Ω₁ d).map_target hz).1
   have h2:c.e ((c.e.restrOpen Ω₁ d).symm z)=z:=(c.e.restrOpen Ω₁ d).right_inv hz;rwa[h2] at h1)⟩
lemma dx.pb {E H F G M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [NormedAddCommGroup G][NormedSpace R G][TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} {α:b2 I M k} (al:dx I F Ω α)
  {W:Set G} (hW:IsOpen W) {ψ:G->M} (ae:ContMDiffOn 𝓘(R,G) I ∞ ψ W)
  (hm:MapsTo ψ W Ω):aq W (a5 I ψ α):=by
 intro v aa d;obtain⟨c,ak,_,ah⟩:=al (ψ aa) (hm d);let W':Set G:=W∩ψ ⁻¹' c.e.source
 have hW':IsOpen W':=ae.continuousOn.isOpen_inter_preimage hW c.e.open_source
 have hz':aa∈W':=⟨d,ak⟩;let φ:G->F:=c.e∘ψ;have ad:KO φ W':=by
  apply contMDiffOn_iff_contDiffOn.1
  exact c.smooth_to.comp (ae.mono inter_subset_left) fun _ hw=>hw.2
 have ac:MapsTo φ W' c.e.target:=fun _ hw=>c.e.map_source hw.2
 have ag:=(e5 hW' ad ac ah v).contDiffAt (hW'.mem_nhds hz')
 refine (ag.congr_of_eventuallyEq ?_).contDiffWithinAt;filter_upwards[hW'.mem_nhds hz'] with z hz
 have af:DifferentiableAt R φ z :=(ad.contDiffAt (hW'.mem_nhds hz)).differentiableAt o
 rw[<-du I af ((c.contMDiffAt_inv (ac hz)).mdifferentiableAt o) α]
 have heq:c.e.symm∘φ =ᶠ[nhds z] ψ:=by
  filter_upwards[hW'.mem_nhds hz] with u hu
  simp only[φ,Z0,c.e.left_inv hu.2]
 dsimp only[a5,Zm,Z6];rw[heq.mfderiv_eq];exact Ja (fun p=>α p _) heq.self_of_nhds.symm
lemma ai.pb {E H F G M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [NormedAddCommGroup G][NormedSpace R G][FiniteDimensional R G]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} {α:b2 I M k} {β:b2 I M (k+1)} (hd:ai I F Ω α β)
  {W:Set G} (hW:IsOpen W) {ψ:G->M} (ad:ContMDiffOn 𝓘(R,G) I ∞ ψ W)
  (hm:MapsTo ψ W Ω) :
  ∀ z∈W,cU W (a5 I ψ α) z=a5 I ψ β z:=by
 intro z hz;obtain⟨c,al,_,ae,hdc⟩:=hd (ψ z) (hm hz);let W':Set G:=W∩ψ ⁻¹' c.e.source
 have hW':IsOpen W':=ad.continuousOn.isOpen_inter_preimage hW c.e.open_source
 have hz':z∈W':=⟨hz,al⟩;let φ:G->F:=c.e∘ψ;have ac:KO φ W':=by
  apply contMDiffOn_iff_contDiffOn.1
  exact c.smooth_to.comp (ad.mono inter_subset_left) fun _ hw=>hw.2
 have d:MapsTo φ W' c.e.target:=fun _ hw=>c.e.map_source hw.2
 have aa:aq W (a5 I ψ α):=hd.smooth.pb hW ad hm
 have ak:a5 I ψ α =ᶠ[nhds z] d6 φ (a5 I c.e.symm α):=by
  filter_upwards[hW'.mem_nhds hz'] with w hw
  have ag:DifferentiableAt R φ w :=(ac.contDiffAt (hW'.mem_nhds hw)).differentiableAt o
  rw[<-du I ag ((c.contMDiffAt_inv (d hw)).mdifferentiableAt o) α]
  have heq:c.e.symm∘φ =ᶠ[nhds w] ψ:=by
   filter_upwards[hW'.mem_nhds hw] with u hu
   simp only[φ,Z0,c.e.left_inv hu.2]
  ext v;dsimp only[a5,Zm,Z6];rw[heq.mfderiv_eq];exact Ja (fun p=>α p _) heq.self_of_nhds.symm
 rw[d5 hW hW' aa (aa.mono inter_subset_left) hz hz' (EventuallyEq.refl _ _),
  d5 hW' hW' (aa.mono inter_subset_left) (e5 hW' ac d ae) hz' hz' ak,
  g8 hW' c.e.open_target ac d ae hz']
 dsimp only[d6];rw[hdc (φ z) (d hz')]
 have ah:DifferentiableAt R φ z :=(ac.contDiffAt (hW'.mem_nhds hz')).differentiableAt o
 change d6 φ (a5 I c.e.symm β) z = _
 rw[<-du I ah ((c.contMDiffAt_inv (d hz')).mdifferentiableAt o) β]
 have heq:c.e.symm∘φ =ᶠ[nhds z] ψ:=by
  filter_upwards[hW'.mem_nhds hz'] with u hu
  simp only[φ,Z0,c.e.left_inv hu.2]
 ext v;dsimp only[a5,Zm,Z6];rw[heq.mfderiv_eq];exact Ja (fun p=>β p _) heq.self_of_nhds
lemma ai.mono {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω₁ Ω₂:Set M} (d:IsOpen Ω₁) (aa:Ω₁⊆Ω₂) {α:b2 I M k} {β:b2 I M (k+1)}
  (hd:ai I F Ω₂ α β):ai I F Ω₁ α β:=fun x hx=>by
 obtain⟨c,ad,_,_⟩:=hd x (aa hx);let c':=c.restrOpen d
 have ab:MapsTo c'.e.symm c'.e.target Ω₂:=fun z hz=>aa (c'.e.map_target hz).2
 exact⟨c',⟨ad,hx⟩,inter_subset_right,
  hd.smooth.pb c'.e.open_target c'.smooth_inv ab,
  hd.pb c'.e.open_target c'.smooth_inv ab⟩
lemma ai.congr {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} {aa d:b2 I M k} {ab ac:b2 I M (k+1)}
  (hd:ai I F Ω aa ab) (am:∀ x∈Ω,aa x=d x) (hβ:∀ x∈Ω,ab x=ac x) :
  ai I F Ω d ac:=fun x hx=>by
 obtain⟨c,al,ae,ah,hdc⟩:=hd x hx
 have ad:∀ z∈c.e.target,a5 I c.e.symm aa z=a5 I c.e.symm d z:=fun z hz=>by
  simp only[a5,am _ (ae (c.e.map_target hz))]
 have ag:∀ z∈c.e.target,a5 I c.e.symm ab z=a5 I c.e.symm ac z:=fun z hz=>by
  simp only[a5,hβ _ (ae (c.e.map_target hz))]
 have af:aq c.e.target (a5 I c.e.symm d):=fun v =>(ah v).congr fun z hz=>by rw[<-ad z hz]
 refine⟨c,al,ae,af,fun z hz => ?_⟩;have ak:a5 I c.e.symm d =ᶠ[nhds z] a5 I c.e.symm aa:=by
  filter_upwards[c.e.open_target.mem_nhds hz] with w hw;exact (ad w hw).symm
 rw[d5 c.e.open_target c.e.open_target af ah hz hz ak,hdc z hz,ag z hz]
lemma ai.add {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} (hF:aO I F M) (ak:IsOpen Ω)
  {d aa:b2 I M k} {ab ac:b2 I M (k+1)}
  (ae:ai I F Ω d ab) (af:ai I F Ω aa ac) :
  ai I F Ω (d+aa) (ab+ac):=fun x hx=>by
 obtain⟨c0,ah⟩:=hF x;let c:=c0.restrOpen ak
 have ad:MapsTo c.e.symm c.e.target Ω:=fun z hz=>(c.e.map_target hz).2
 have hs1:=ae.smooth.pb c.e.open_target c.smooth_inv ad
 have hs2:=af.smooth.pb c.e.open_target c.smooth_inv ad
 have ag:a5 I c.e.symm (d+aa)=a5 I c.e.symm d+a5 I c.e.symm aa:=by
  ext z v;rfl
 refine⟨c,⟨ah,hx⟩,inter_subset_right,ag▸hs1.add hs2,fun z hz => ?_⟩
 rw[ag,gs c.e.open_target hs1 hs2 hz,ae.pb c.e.open_target c.smooth_inv ad z hz,
  af.pb c.e.open_target c.smooth_inv ad z hz];rfl
lemma ai.sub {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} (hF:aO I F M) (ak:IsOpen Ω)
  {d aa:b2 I M k} {ab ac:b2 I M (k+1)}
  (ae:ai I F Ω d ab) (af:ai I F Ω aa ac) :
  ai I F Ω (d-aa) (ab-ac):=fun x hx=>by
 obtain⟨c0,ah⟩:=hF x;let c:=c0.restrOpen ak
 have ad:MapsTo c.e.symm c.e.target Ω:=fun z hz=>(c.e.map_target hz).2
 have hs1:=ae.smooth.pb c.e.open_target c.smooth_inv ad
 have hs2:=af.smooth.pb c.e.open_target c.smooth_inv ad
 have ag:a5 I c.e.symm (d-aa)=a5 I c.e.symm d-a5 I c.e.symm aa:=by
  ext z v;rfl
 refine⟨c,⟨ah,hx⟩,inter_subset_right,ag▸hs1.sub hs2,fun z hz => ?_⟩
 rw[ag,iE c.e.open_target hs1 hs2 hz,ae.pb c.e.open_target c.smooth_inv ad z hz,
  af.pb c.e.open_target c.smooth_inv ad z hz];rfl
lemma ai.const_smul {E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  {Ω:Set M} {α:b2 I M k} {β:b2 I M (k+1)}
  (r:R) (h:ai I F Ω α β) :
  ai I F Ω (r•α) (r•β):=fun x hx=>by
 obtain⟨c,ad,ab,aa,hdc⟩:=h x hx
 have d:a5 I c.e.symm (r•α)=fun z=>r•a5 I c.e.symm α z:=by ext z v;rfl
 refine⟨c,ad,ab,d▸aa.smul_fun Jz,fun z hz => ?_⟩
 rw[d,fX c.e.open_target (Jz (c:=r)) aa hz,QX (r:R),ContinuousLinearMap.toLinearMap_zero]
 have ac:dl (0:F →ₗ[R] R) (a5 I c.e.symm α z)=0:=by
  ext v;simp[dl]
 rw[ac,K7,hdc z hz];rfl
lemma ax{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {k:ℕ} {α:b2 I M k} {β:b2 I M (k+1)}
  (d:QO I α) (hd:QR I α β) :
  ai I F univ α β:=fun x _ => by
 obtain⟨c,ab⟩:=hF x
 exact⟨c,ab,subset_univ _,bz hF d c.e.open_target c.smooth_inv,
  cZ hF d hd c.e.open_target c.smooth_inv⟩
lemma ar{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
   [CompleteSpace E][TopologicalSpace H] {I:KL E H}
   [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
   [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
   {k:ℕ} {α:b2 I M k} {β:b2 I M (k+1)}
   (hd:ai I F univ α β) :
   QO I α∧QR I α β :=
 ⟨dT fun x=>by obtain⟨c,h1,_,d,_⟩:=hd x trivial;exact⟨c,h1,d⟩,
  eC fun x=>by
   obtain⟨c,h1,_,d,h4⟩:=hd x trivial;exact⟨c,h1,d,h4⟩⟩
def a4{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
  {k:ℕ} (f:M₁->M₂) (α:b2 I₂ M₂ k):b2 I₁ M₁ k:=fun x =>
 (α (f x)).compLinearMap (mfderiv I₁ I₂ f x).toLinearMap
lemma c8{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
 (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
 [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
 (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
 {k:ℕ} (f:M₁->M₂):a4 I₁ I₂ f (0:b2 I₂ M₂ k)=0:=by ext x v;rfl
lemma eI{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
 (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
 [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
 (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
 {k:ℕ} (f:M₁->M₂) (α d:b2 I₂ M₂ k) :
 a4 I₁ I₂ f (α-d)=a4 I₁ I₂ f α-a4 I₁ I₂ f d:=by ext x v;rfl
lemma fs{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
 (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
 [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
 (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
 {k:ℕ} (f:M₁->M₂) (α d:b2 I₂ M₂ k) :
 a4 I₁ I₂ f (α+d)=a4 I₁ I₂ f α+a4 I₁ I₂ f d:=by ext x v;rfl
lemma f6{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
 (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
 [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
 (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
 {k:ℕ} (f:M₁->M₂) (r:R) (α:b2 I₂ M₂ k) :
 a4 I₁ I₂ f (r•α)=r•a4 I₁ I₂ f α:=by ext x v;rfl
lemma cP{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H)[TopologicalSpace M][ChartedSpace H M] {k:ℕ}
  (α:b2 I M k):a4 I I id α=α:=by
 ext x v;simp only[a4,id_eq,Zm,Z6,J8,Z8]
lemma dB{E₁ H₁ M₁ E₂ H₂ M₂:Type*} [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
  {k:ℕ} {f g:M₁->M₂} {x:M₁} (h:f =ᶠ[nhds x] g) (α:b2 I₂ M₂ k) :
  a4 I₁ I₂ f α x=a4 I₁ I₂ g α x:=by
 ext v;dsimp only[a4,Zm,Z6];rw[h.mfderiv_eq];exact Ja (fun p=>α p _) h.self_of_nhds
lemma aP{E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  (I₁:KL E₁ H₁)[TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
  [NormedAddCommGroup E₃][NormedSpace R E₃][TopologicalSpace H₃]
  (I₃:KL E₃ H₃)[TopologicalSpace M₃][ChartedSpace H₃ M₃]
  {k:ℕ} {f:M₁->M₂} {g:M₂->M₃} {x:M₁}
  (hf:MDifferentiableAt I₁ I₂ f x) (d:MDifferentiableAt I₂ I₃ g (f x))
  (α:b2 I₃ M₃ k) :
  a4 I₁ I₃ (g∘f) α x=a4 I₁ I₂ f (a4 I₂ I₃ g α) x:=by
 ext v;simp only[a4,Zm,Z6,Z0,J6 x d hf,Z5]
lemma fh{E₁ H₁ F₁ M₁ E₂ H₂ M₂:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  (I₁:KL E₁ H₁)[NormedAddCommGroup F₁][NormedSpace R F₁]
  [TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  (I₂:KL E₂ H₂)[TopologicalSpace M₂][ChartedSpace H₂ M₂]
  {k:ℕ} {d:F₁->M₁} {f:M₁->M₂} {z:F₁}
  (aa:MDifferentiableAt 𝓘(R,F₁) I₁ d z) (hf:MDifferentiableAt I₁ I₂ f (d z))
  (α:b2 I₂ M₂ k) :
  a5 I₁ d (a4 I₁ I₂ f α) z=a5 I₂ (f∘d) α z:=by
 ext v;dsimp only[a5,a4,Zm,Z6,Z0]
 exact Ja (α (f (d z))) (funext fun i=>(Ja (fun L=>L (v i)) (J6 z hf aa)).symm)
lemma ai.pull {E₁ H₁ F₁ M₁ E₂ H₂ F₂ M₂:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  {I₁:KL E₁ H₁} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [FiniteDimensional R F₁][TopologicalSpace M₁][ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  {I₂:KL E₂ H₂} [NormedAddCommGroup F₂][NormedSpace R F₂]
  [FiniteDimensional R F₂][TopologicalSpace M₂][ChartedSpace H₂ M₂]
  (ad:aO I₁ F₁ M₁) {Ω₁:Set M₁} (aa:IsOpen Ω₁) {Ω₂:Set M₂}
  {f:M₁->M₂} (hf:ContMDiffOn I₁ I₂ ∞ f Ω₁) (hm:MapsTo f Ω₁ Ω₂)
  {k:ℕ} {α:b2 I₂ M₂ k} {β:b2 I₂ M₂ (k+1)} (hd:ai I₂ F₂ Ω₂ α β) :
  ai I₁ F₁ Ω₁ (a4 I₁ I₂ f α) (a4 I₁ I₂ f β):=fun x hx=>by
 obtain⟨c0,ag⟩:=ad x;let c:=c0.restrOpen aa
 have ab:MapsTo c.e.symm c.e.target Ω₁:=fun z hz=>(c.e.map_target hz).2
 have ae:ContMDiffOn 𝓘(R,F₁) I₂ ∞ (f∘c.e.symm) c.e.target:=hf.comp c.smooth_inv ab
 have ac:MapsTo (f∘c.e.symm) c.e.target Ω₂:=hm.comp ab
 have heq:∀{j:ℕ} (γ:b2 I₂ M₂ j) (z:F₁),z∈c.e.target →
   a5 I₁ c.e.symm (a4 I₁ I₂ f γ) z=a5 I₂ (f∘c.e.symm) γ z:=fun γ z hz =>
  fh I₁ I₂ ((c.contMDiffAt_inv hz).mdifferentiableAt o)
   ((hf.contMDiffAt (aa.mem_nhds (ab hz))).mdifferentiableAt o) γ
 have d:=hd.smooth.pb c.e.open_target ae ac
 have af:aq c.e.target (a5 I₁ c.e.symm (a4 I₁ I₂ f α)):=fun v =>
  (d v).congr fun z hz=>by rw[heq α z hz]
 refine⟨c,⟨ag,hx⟩,inter_subset_right,af,fun z hz => ?_⟩
 have ah:a5 I₁ c.e.symm (a4 I₁ I₂ f α) =ᶠ[nhds z] a5 I₂ (f∘c.e.symm) α:=by
  filter_upwards[c.e.open_target.mem_nhds hz] with w hw;exact heq α w hw
 rw[d5 c.e.open_target c.e.open_target af d hz hz ah,hd.pb c.e.open_target ae ac z hz,heq β z hz]
lemma fx{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  {Ω₁ Ω₂:Set M} (_hΩ₁:IsOpen Ω₁) (_hΩ₂:IsOpen Ω₂) (d:∀ x,x∈Ω₁∨x∈Ω₂)
  {α:b2 I M 1} {η₁ η₂:b2 I M 0}
  (k:ai I F Ω₁ η₁ α) (aa:ai I F Ω₂ η₂ α)
  (heq:∀ x∈Ω₁∩Ω₂,η₁ x=η₂ x) :
  ∃ η:b2 I M 0,QO I η∧QR I η α:=by
 let η:b2 I M 0:=fun x=>if x∈Ω₁ then η₁ x else η₂ x;refine⟨η,ar (F:=F) fun x _ => ?_⟩
 rcases d x with hx₁ | hx₂
 ·obtain⟨c,hc,_,hs,hd⟩ :=(k.congr (fun y hy=>(if_pos hy).symm) (fun _ _ => rfl)) x hx₁
  exact⟨c,hc,subset_univ _,hs,hd⟩
 ·obtain⟨c,hc,_,hs,hd⟩:=((aa.congr (fun y hy=>by
   dsimp only[η];split_ifs with hy₁
   ·exact (heq y ⟨hy₁,hy⟩).symm
   ·rfl) (fun _ _ => rfl):ai I F Ω₂ η α)) x hx₂
  exact⟨c,hc,subset_univ _,hs,hd⟩
lemma fy{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {l:ℕ}
  {Ω₁ Ω₂ C₁ C₂:Set M} (aJ:IsOpen Ω₁) (aN:IsOpen Ω₂)
  (ak:IsClosed C₁) (al:IsClosed C₂) (aa:C₁⊆Ω₁) (ab:C₂⊆Ω₂)
  (ah:∀ x,x∈C₁∨x∈C₂)
  {ρ:M->R} (cy:ContMDiff I 𝓘(R,R) ∞ ρ)
  (af:∀ x,x ∉ C₁->ρ x=0) (ag:∀ x,x ∉ C₂->ρ x=1)
  {α:b2 I M (l+2)} {η₁ η₂:b2 I M (l+1)} {γ:b2 I M l}
  (aH:ai I F Ω₁ η₁ α) (aI:ai I F Ω₂ η₂ α)
  (ct:ai I F (Ω₁∩Ω₂) γ (η₁-η₂)) :
  ∃ η:b2 I M (l+1),QO I η∧QR I η α:=by
 let η:b2 I M (l+1):=fun x =>(if x∈Ω₁ then ρ x•η₁ x else 0) +(if x∈Ω₂ then (1-ρ x)•η₂ x else 0) +
  (if x∈Ω₁∩Ω₂ then dl (mfderiv I 𝓘(R,R) ρ x).toLinearMap (γ x) else 0)
 have am:ai I F univ η α:=fun x _ => by
  by_cases hx₁:x∈C₁
  ·by_cases hx₂:x∈C₂
   ·
    have cc:x∈Ω₁∩Ω₂:=⟨aa hx₁,ab hx₂⟩;have bl:IsOpen (Ω₁∩Ω₂):=aJ.inter aN;obtain⟨c0,cr⟩:=hF x
    let c:=c0.restrOpen bl
    have ap:MapsTo c.e.symm c.e.target (Ω₁∩Ω₂):=fun z hz=>(c.e.map_target hz).2
    have b3:MapsTo c.e.symm c.e.target Ω₁:=fun z hz=>(ap hz).1
    have bg:MapsTo c.e.symm c.e.target Ω₂:=fun z hz=>(ap hz).2;let d:F->R:=ρ∘c.e.symm
    have k:KO d c.e.target:=by
     exact contMDiffOn_iff_contDiffOn.1 (cy.comp_contMDiffOn c.smooth_inv)
    have ac:KO (fun z=>1-d z) c.e.target:=contDiffOn_const.sub k;let e1:=a5 I c.e.symm η₁
    let e2:=a5 I c.e.symm η₂;let eg:=a5 I c.e.symm γ
    have hs1:aq c.e.target e1:=aH.smooth.pb c.e.open_target c.smooth_inv b3
    have hs2:aq c.e.target e2:=aI.smooth.pb c.e.open_target c.smooth_inv bg
    have c1:aq c.e.target eg:=ct.smooth.pb c.e.open_target c.smooth_inv ap
    let ew:de F (l+1):=fun z=>dl (fderiv R d z).toLinearMap (eg z)
    have c2:aq c.e.target ew:=fun v=>by
     change KO (fun z=>∑ i:Fin (l+1),(-1:R)^(i:ℕ) *
      (fderiv R d z (v i)*eg z (v∘i.succAbove))) c.e.target
     exact Qv (s:=ZI) fun i _ => contDiffOn_const.mul
      (((k.fderiv_of_isOpen c.e.open_target aS).clm_apply
        (Jz (c:=v i))).mul (c1 _))
    let ae:de F (l+1) :=(fun z=>d z•e1 z)+(fun z=>(1-d z)•e2 z)+ew
    have aE:aq c.e.target ae :=((hs1.smul_fun k).add (hs2.smul_fun ac)).add c2
    have an:∀ z∈c.e.target,a5 I c.e.symm η z=ae z:=fun z hz=>by
     have hy:=ap hz
     have dv:∀ u:F,mfderiv I 𝓘(R,R) ρ (c.e.symm z) (mfderiv 𝓘(R,F) I c.e.symm z u) =
        fderiv R d z u:=fun u=>by
      have bj:=(k.contDiffAt (c.e.open_target.mem_nhds hz)).differentiableAt o
      exact ((Ja (fun L=>L u) (J6 z
        (cy.contMDiffAt.mdifferentiableAt o)
        ((c.contMDiffAt_inv hz).mdifferentiableAt o))).symm).trans
        (Ja (fun L=>L u) bj.hasFDerivAt.hasMFDerivAt.mfderiv)
     ext v
     have cx:η (c.e.symm z)=ρ (c.e.symm z)•η₁ (c.e.symm z) +(1-ρ (c.e.symm z))•η₂ (c.e.symm z) +
        dl (mfderiv I 𝓘(R,R) ρ (c.e.symm z)).toLinearMap (γ (c.e.symm z)):=by
      change (if c.e.symm z∈Ω₁ then _ else _)+(if c.e.symm z∈Ω₂ then _ else _) +
        (if c.e.symm z∈Ω₁∩Ω₂ then _ else _) = _
      rw[if_pos hy.1,if_pos hy.2,if_pos hy]
     simp only[a5,ae,ew,e1,e2,eg,d,cx,Zq,Zp,Ql,Z0,Je]
     have hw:(dl (mfderiv I 𝓘(R,R) ρ (c.e.symm z)).toLinearMap (γ (c.e.symm z)))
        (fun i=>mfderiv 𝓘(R,F) I c.e.symm z (v i)) =
        (dl (fderiv R d z).toLinearMap (eg z)) v:=by
      dsimp only[dl,Zo,Zv];refine Zw rfl fun i _ => ?_;dsimp only[eg,a5,Z6];rw[<-dv (v i)];rfl
     exact Ja ((d z*(e1 z) v+(1-d z)*(e2 z) v) + ·) hw
    have aD:aq c.e.target (a5 I c.e.symm η):=fun v =>(aE v).congr fun z hz=>by rw[an z hz]
    refine⟨c,⟨cr,cc⟩,subset_univ _,aD,fun z hz => ?_⟩;have ao:a5 I c.e.symm η =ᶠ[nhds z] ae:=by
     filter_upwards[c.e.open_target.mem_nhds hz] with w hw;exact an w hw
    rw[d5 c.e.open_target c.e.open_target aD aE hz hz ao,
     gs c.e.open_target ((hs1.smul_fun k).add (hs2.smul_fun ac)) c2 hz,
     gs c.e.open_target (hs1.smul_fun k) (hs2.smul_fun ac) hz,
     fX c.e.open_target k hs1 hz,
     fX c.e.open_target ac hs2 hz,
     gO c.e.open_target k c1 hz,
     aH.pb c.e.open_target c.smooth_inv b3 z hz,
     aI.pb c.e.open_target c.smooth_inv bg z hz,
     ct.pb c.e.open_target c.smooth_inv ap z hz]
    have bi:fderiv R (fun w=>1-d w) z = -fderiv R d z:=by
     have bt:=((k.contDiffAt (c.e.open_target.mem_nhds hz)).differentiableAt
      o).hasFDerivAt
     exact (((JM (1:R) z).sub bt).congr_fderiv (zero_sub _)).fderiv
    rw[bi];ext v;simp only[Zq,Zp,Zs,dl,Z6,neg_apply,e1,e2,a5,Je]
    have dw:d z*(α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v) +
      (1-d z)*(α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v) =
      (α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v):=by ring
    have e3:(∑ i:Fin (l+2),(-1:R)^(i:ℕ) *
      (fderiv R d z (v i)*(η₁ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)))) +
      (∑ i:Fin (l+2),(-1:R)^(i:ℕ) *
        (-(fderiv R d z (v i))*(η₂ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)))) +
      (∑ i:Fin (l+2),-((-1:R)^(i:ℕ)*(fderiv R d z (v i) *
        ((η₁ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)) -
         (η₂ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove))))))=0:=by
     rw[<-ZC,<-ZC];exact ZB fun i _ => by ring
    have h3:(∑ i:Fin (l+2),-((-1:R)^(i:ℕ)*(fderiv R d z (v i) *
      (((η₁-η₂) (c.e.symm z)).compLinearMap (mfderiv 𝓘(R,F) I c.e.symm z).toLinearMap
        (v∘i.succAbove))))) =
     (∑ i:Fin (l+2),-((-1:R)^(i:ℕ)*(fderiv R d z (v i) *
      ((η₁ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)) -
       (η₂ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)))))) :=
     Zw rfl fun i _ => rfl
    have h4:((α (c.e.symm z)).compLinearMap (mfderiv 𝓘(R,F) I c.e.symm z).toLinearMap) v =
      (α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v):=rfl
    have h3' : -(∑ i:Fin (l+2),(-1:R)^(i:ℕ)*(fderiv R d z (v i) *
      (((η₁-η₂) (c.e.symm z)).compLinearMap (mfderiv 𝓘(R,F) I c.e.symm z).toLinearMap
        (v∘i.succAbove)))) =
      (∑ i:Fin (l+2),-((-1:R)^(i:ℕ)*(fderiv R d z (v i) *
        ((η₁ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)) -
         (η₂ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘i.succAbove)))))):=by
     rw[<-Finset.sum_neg_distrib];exact h3
    simp only[Zo,Zv]
    change (∑ x:Fin (l+2),(-1:R)^(x:ℕ)*(fderiv R d z (v x) *
        (η₁ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘x.succAbove))) +
      d z*(α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v)) +
     ((∑ x:Fin (l+2),(-1:R)^(x:ℕ)*(-(fderiv R d z (v x)) *
        (η₂ (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘(v∘x.succAbove)))) +
      (1-d z)*(α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v)) +
     (-(∑ i:Fin (l+2),(-1:R)^(i:ℕ)*(fderiv R d z (v i) *
      (((η₁-η₂) (c.e.symm z)).compLinearMap (mfderiv 𝓘(R,F) I c.e.symm z).toLinearMap
        (v∘i.succAbove))))) =
     (α (c.e.symm z)) (mfderiv 𝓘(R,F) I c.e.symm z∘v)
    linarith
   ·
    have aF:C₂ᶜ ⊆ Ω₁:=fun y hy =>aa ((ah y).resolve_right hy)
    have hloc:ai I F C₂ᶜ η α :=
     (aH.mono al.isOpen_compl aF).congr (fun y hy=>by
      have bh:mfderiv I 𝓘(R,R) ρ y=0:=by
        have ao:ρ =ᶠ[nhds y] fun _ => (1:R):=by
          filter_upwards[al.isOpen_compl.mem_nhds hy] with w hw;exact ag w hw
        rw[ao.mfderiv_eq,mfderiv_const];rfl
      have bk:dl (mfderiv I 𝓘(R,R) ρ y).toLinearMap (γ y)=0:=by
        rw[bh];ext v;exact ZB (s:=(ZI:Finset (Fin (l+1)))) fun i _ => by
          change (-1:R)^(i:ℕ)*((0:R)*(γ y) (v∘i.succAbove))=0;ring
      dsimp only[η];rw[if_pos (aF hy),ag y hy]
      split_ifs <;> simp only[Kg,Kk,Kf,K5,bk]) (fun _ _ => rfl)
    obtain⟨c,h1,_,h3,h4⟩:=hloc x hx₂;exact⟨c,h1,subset_univ _,h3,h4⟩
  ·
   have aG:C₁ᶜ ⊆ Ω₂:=fun y hy =>ab ((ah y).resolve_left hy)
   have hloc:ai I F C₁ᶜ η α :=
    (aI.mono ak.isOpen_compl aG).congr (fun y hy=>by
     have bh:mfderiv I 𝓘(R,R) ρ y=0:=by
      have ao:ρ =ᶠ[nhds y] fun _ => (0:R):=by
        filter_upwards[ak.isOpen_compl.mem_nhds hy] with w hw;exact af w hw
      rw[ao.mfderiv_eq,mfderiv_const];rfl
     have bk:dl (mfderiv I 𝓘(R,R) ρ y).toLinearMap (γ y)=0:=by
      rw[bh];ext v;exact ZB (s:=(ZI:Finset (Fin (l+1)))) fun i _ => by
          change (-1:R)^(i:ℕ)*((0:R)*(γ y) (v∘i.succAbove))=0;ring
     dsimp only[η];rw[if_pos (aG hy),af y hy]
     split_ifs <;> simp only[Kl,Kg,Kf,K7,K5,bk]) (fun _ _ => rfl)
   obtain⟨c,h1,_,h3,h4⟩:=hloc x hx₁;exact⟨c,h1,subset_univ _,h3,h4⟩
 exact⟨η,ar (F:=F) am⟩
def bV{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H)[TopologicalSpace M][ChartedSpace H M] (p:M×R) :
  KK (I.prod 𝓘(R,R)) p :=
 mfderiv 𝓘(R,R) (I.prod 𝓘(R,R)) (fun s:R=>(p.1,s)) p.2 (1:R)
def bw{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H)[TopologicalSpace M][ChartedSpace H M] (p:M×R) (s:R) :
  KK (I.prod 𝓘(R,R)) p→L[R]KK (I.prod 𝓘(R,R)) (p.1,s) :=
 mfderiv (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) (fun q:M×R=>(q.1,s)) p
def eL{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H]
  (I:KL E H)[TopologicalSpace M][ChartedSpace H M] {m:ℕ}
  (k:b2 (I.prod 𝓘(R,R)) (M×R) (m+1)):b2 (I.prod 𝓘(R,R)) (M×R) m :=
 fun p =>if hβ:∀ v:Fin m->KK (I.prod 𝓘(R,R)) p,
     Continuous (fun s:R =>k (p.1,s) (YP (bV I (p.1,s)) (fun j=>bw I p s (v j)))) then
   AlternatingMap.mk
    {
     toFun v:=∫ s in (0:R)..p.2,
      k (p.1,s) (YP (bV I (p.1,s)) (fun j=>bw I p s (v j)))
     map_update_add':=by
      intro d v j a b
      cases QE d (instDecidableEqFin m)
      have aa:∀ s,
        k (p.1,s) (YP (bV I (p.1,s))
         (fun r=>bw I p s (Z4 v j (a+b) r))) =
        k (p.1,s) (YP (bV I (p.1,s))
         (fun r=>bw I p s (Z4 v j a r))) +
        k (p.1,s) (YP (bV I (p.1,s))
         (fun r=>bw I p s (Z4 v j b r))):=fun s=>by
       have hu:∀ u,(YP (bV I (p.1,s))
         (fun r=>bw I p s (Z4 v j u r)) :
          Fin (m+1)->KK (I.prod 𝓘(R,R)) (p.1,s)) =
         Z4 (YP (bV I (p.1,s)) (fun r=>bw I p s (v r)) :
          Fin (m+1)->KK (I.prod 𝓘(R,R)) (p.1,s))
          j.succ (bw I p s u):=fun u=>by
        funext r;refine YQ (by rw[Z2 (YM j).symm];rfl) (fun t => ?_) r
        simp only[YS];by_cases h:t=j
        ·subst h;simp
        ·rw[Z2 h,Z2 (Fin.succ_inj.not.2 h),YS]
       rw[hu,hu,hu,map_add,(k (p.1,s)).map_update_add]
      simp_rw[aa]
      exact ZX ((hβ _).intervalIntegrable 0 p.2)
       ((hβ _).intervalIntegrable 0 p.2)
     map_update_smul':=by
      intro d v j r a
      cases QE d (instDecidableEqFin m)
      have ac:∀ s,
        k (p.1,s) (YP (bV I (p.1,s))
         (fun t=>bw I p s (Z4 v j (r•a) t))) =
        r*k (p.1,s) (YP (bV I (p.1,s))
         (fun t=>bw I p s (Z4 v j a t))):=fun s=>by
       have hu:∀ u,(YP (bV I (p.1,s))
         (fun t=>bw I p s (Z4 v j u t)) :
          Fin (m+1)->KK (I.prod 𝓘(R,R)) (p.1,s)) =
         Z4 (YP (bV I (p.1,s)) (fun t=>bw I p s (v t)) :
          Fin (m+1)->KK (I.prod 𝓘(R,R)) (p.1,s))
          j.succ (bw I p s u):=fun u=>by
        funext t;refine YQ (by rw[Z2 (YM j).symm];rfl) (fun q => ?_) t
        simp only[YS];by_cases h:q=j
        ·subst h;simp
        ·rw[Z2 h,Z2 (Fin.succ_inj.not.2 h),YS]
       rw[hu,hu,map_smul,(k (p.1,s)).map_update_smul,Je]
      simp_rw[ac,Je,ZZ] }
    (by
     intro v ad ae hv ab
     have h0:∀ s,k (p.1,s)
       (YP (bV I (p.1,s)) (fun j=>bw I p s (v j)))=0:=fun s =>
      (k (p.1,s)).map_eq_zero_of_eq _ (by simp[hv]) (Fin.succ_inj.not.2 ab)
     exact (ZW fun s _ => h0 s).trans
      Y8)
  else 0
lemma hQ{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {β:b2 (I.prod 𝓘(R,R)) (M×R) (m+1)}
  (hβ:QO (I.prod 𝓘(R,R)) β)
  (c:bq I F M) {q:F×R} (hq:q.1∈c.e.target) :
  let c':=c.prod (ej R)
  a5 (I.prod 𝓘(R,R)) c'.e.symm (eL I β) q =
   cF c.e.target (a5 (I.prod 𝓘(R,R)) c'.e.symm β) q:=by
 intro c';have ad:q∈c'.e.target:=⟨hq,trivial⟩
 have aa:aq (c.e.target ×ˢ (univ:Set R)) (a5 (I.prod 𝓘(R,R)) c'.e.symm β) :=
  bz (hF.prod aT) hβ c'.e.open_target c'.smooth_inv
 have ag:∀ s:R,bV I (c.e.symm q.1,s) =
   mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (q.1,s) (0,1):=fun s=>by
  have k:(fun τ:R=>(c.e.symm q.1,τ))=c'.e.symm∘(fun τ:R=>(q.1,τ)):=rfl
  have af:(q.1,s)∈c'.e.target:=⟨hq,trivial⟩;have hd1:=(Ky (𝕜:=R) q.1 s).hasMFDerivAt
  change mfderiv 𝓘(R,R) (I.prod 𝓘(R,R)) (fun τ:R=>(c.e.symm q.1,τ)) s (1:R) = _;rw[k]
  refine (Ja (fun L=>L (1:R)) (J6 s
   ((c'.contMDiffAt_inv af).mdifferentiableAt o) hd1.mdifferentiableAt)).trans ?_
  exact Ja (mfderiv _ _ c'.e.symm (q.1,s)) (by rw[hd1.mfderiv];rfl)
 have ac:∀(s:R) (u:F×R),
   bw I (c'.e.symm q) s (mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm q u) =
    mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (q.1,s) (u.1,0):=fun s u=>by
  have af:(q.1,s)∈c'.e.target:=⟨hq,trivial⟩
  have k:(fun p:M×R=>(p.1,s))∘c'.e.symm =c'.e.symm∘(fun r:F×R=>(r.1,s)):=rfl
  have ah:ContMDiff (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) ∞ (fun p:M×R=>(p.1,s)) :=
   contMDiff_fst.prodMk Jv
  have hd1:HasFDerivAt (fun r:F×R=>(r.1,s))
    ((ContinuousLinearMap.fst R F R).prod 0) q :=
   hasFDerivAt_fst.prodMk (JM s q)
  refine (Ja (fun L=>L u) (J6 q
   (ah.contMDiffAt.mdifferentiableAt o)
   ((c'.contMDiffAt_inv ad).mdifferentiableAt o))).symm.trans ?_
  rw[k]
  refine (Ja (fun L=>L u) (J6 q
   ((c'.contMDiffAt_inv af).mdifferentiableAt o)
   hd1.hasMFDerivAt.mdifferentiableAt)).trans ?_
  exact Ja (mfderiv _ _ c'.e.symm (q.1,s)) (by rw[hd1.hasMFDerivAt.mfderiv];rfl)
 have d:∀(s:R) (v:Fin m->KK (I.prod 𝓘(R,R)) (c'.e.symm q)),
   β (c.e.symm q.1,s) (YP (bV I (c.e.symm q.1,s))
    (fun j=>bw I (c'.e.symm q) s (v j))) =
   (a5 (I.prod 𝓘(R,R)) c'.e.symm β (q.1,s))
    (YP (0,1) (fun j=>((mfderiv _ 𝓘(R,F×R) c'.e (c'.e.symm q) (v j)).1,0))):=by
  intro s v;simp only[a5];change β (c.e.symm q.1,s) _ = β (c.e.symm q.1,s) _
  congr 1;ext r;refine YQ (ag s) (fun j => ?_) r
  have hi:=c'.inv_to_d (c'.e.map_target ad) (v j);rw[c'.e.right_inv ad] at hi
  exact ((ac s (mfderiv _ 𝓘(R,F×R) c'.e (c'.e.symm q) (v j))).symm.trans
   (Ja (bw I (c'.e.symm q) s) hi)).symm
 have ae:∀ v:Fin m->KK (I.prod 𝓘(R,R)) (c'.e.symm q),
   Continuous (fun s:R=>β ((c'.e.symm q).1,s)
    (YP (bV I ((c'.e.symm q).1,s))
     (fun j=>bw I (c'.e.symm q) s (v j)))):=fun v=>by
  have h1:=(aa (YP (0,1)
   (fun j=>((mfderiv _ 𝓘(R,F×R) c'.e (c'.e.symm q) (v j)).1,0)))).continuousOn.comp_continuous
   (continuous_const.prodMk JF) fun s=>⟨hq,trivial⟩
  exact h1.congr fun s=>(d s v).symm
 ext w;rw[dr c.e.open_target aa hq w];simp only[a5];dsimp only[eL];rw[dif_pos ae]
 change ∫ s in (0:R)..q.2,β (c.e.symm q.1,s) _ = _;refine ZW fun s _ => ?_
 refine (d s (fun j=>mfderiv 𝓘(R,F×R) _ c'.e.symm q (w j))).trans ?_
 refine Ja (a5 (I.prod 𝓘(R,R)) c'.e.symm β (q.1,s)) (funext (YQ rfl fun j => ?_))
 change ((mfderiv _ 𝓘(R,F×R) c'.e (c'.e.symm q)
  (mfderiv 𝓘(R,F×R) _ c'.e.symm q (w j))).1,(0:R))=((w j).1,(0:R))
 rw[c'.to_inv_d ad (w j)]
lemma ex{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {β:b2 (I.prod 𝓘(R,R)) (M×R) (m+1)}
  (hβ:QO (I.prod 𝓘(R,R)) β) (p:M×R)
  (v:Fin m->KK (I.prod 𝓘(R,R)) p) :
  eL I β p v=∫ s in (0:R)..p.2,
   β (p.1,s) (YP (bV I (p.1,s)) (fun j=>bw I p s (v j))):=by
 obtain⟨c,af⟩:=hF p.1;let c':=c.prod (ej R);have ah:p∈c'.e.source:=⟨af,trivial⟩
 have ab:(c'.e p).1∈c.e.target:=c.e.map_source af
 have ad:aq (c.e.target ×ˢ (univ:Set R)) (a5 (I.prod 𝓘(R,R)) c'.e.symm β) :=
  bz (hF.prod aT) hβ c'.e.open_target c'.smooth_inv
 have ac:∀ w:Fin m->KK (I.prod 𝓘(R,R)) p,
   Continuous (fun s:R=>β (p.1,s)
    (YP (bV I (p.1,s)) (fun j=>bw I p s (w j)))):=by
  intro w;let u:Fin m->F×R:=fun j=>mfderiv _ 𝓘(R,F×R) c'.e p (w j)
  refine ((ad (YP (0,1) (fun j=>((u j).1,0)))).continuousOn.comp_continuous
   (continuous_const.prodMk JF) fun s=>⟨ab,trivial⟩).congr fun s => ?_
  simp only[a5];have aa:c.e.symm (c.e p.1)=p.1:=c.e.left_inv af
  have h1:mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (c.e p.1,s) (0,1) =
    bV I (c.e.symm (c.e p.1),s):=by
   have d:(fun τ:R=>(c.e.symm (c.e p.1),τ)) =c'.e.symm∘(fun τ:R=>(c.e p.1,τ)):=rfl
   have ae:(c.e p.1,s)∈c'.e.target:=⟨ab,trivial⟩;have hd1:=(Ky (𝕜:=R) (c.e p.1) s).hasMFDerivAt
   symm
   change mfderiv 𝓘(R,R) (I.prod 𝓘(R,R)) (fun τ:R=>(c.e.symm (c.e p.1),τ)) s (1:R) = _;rw[d]
   refine (Ja (fun L=>L (1:R)) (J6 s
    ((c'.contMDiffAt_inv ae).mdifferentiableAt o) hd1.mdifferentiableAt)).trans ?_
   exact Ja (mfderiv _ _ c'.e.symm (c.e p.1,s)) (by rw[hd1.mfderiv];rfl)
  have h2:∀ j,mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (c.e p.1,s) ((u j).1,0) =
    bw I (c'.e.symm (c'.e p)) s (mfderiv _ _ c'.e.symm (c'.e p) (u j)):=fun j=>by
   have ae:(c.e p.1,s)∈c'.e.target:=⟨ab,trivial⟩
   have d:(fun q:M×R=>(q.1,s))∘c'.e.symm =c'.e.symm∘(fun r:F×R=>(r.1,s)):=rfl
   have am:ContMDiff (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) ∞ (fun q:M×R=>(q.1,s)) :=
    contMDiff_fst.prodMk Jv
   have hd1:HasFDerivAt (fun r:F×R=>(r.1,s))
     ((ContinuousLinearMap.fst R F R).prod 0) (c'.e p) :=
    hasFDerivAt_fst.prodMk (JM s (c'.e p))
   symm
   refine (Ja (fun L=>L (u j)) (J6 (c'.e p)
    (am.contMDiffAt.mdifferentiableAt o)
    ((c'.contMDiffAt_inv ⟨ab,trivial⟩).mdifferentiableAt o))).symm.trans ?_
   rw[d]
   refine (Ja (fun L=>L (u j)) (J6 (c'.e p)
    ((c'.contMDiffAt_inv ae).mdifferentiableAt o)
    hd1.hasMFDerivAt.mdifferentiableAt)).trans ?_
   exact Ja (mfderiv _ _ c'.e.symm (c.e p.1,s)) (by rw[hd1.hasMFDerivAt.mfderiv];rfl)
  have ao:c'.e.symm (c.e p.1,s)=(p.1,s):=QB aa rfl;have k:c'.e.symm (c'.e p)=p:=c'.e.left_inv ah
  have hj:∀ j,mfderiv _ _ c'.e.symm (c'.e p) (u j)=w j:=fun j=>c'.inv_to_d ah (w j)
  have ak:(mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (c.e p.1,s)) ∘YP (0,1) (fun j=>((u j).1,0)) =
    YP (bV I (c.e.symm (c.e p.1),s))
     (fun j=>bw I (c'.e.symm (c'.e p)) s (w j)):=by
   ext r;refine YQ h1 (fun j => ?_) r
   change mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (c.e p.1,s) ((u j).1,0) =
    bw I (c'.e.symm (c'.e p)) s (w j)
   rw[h2 j,hj j]
  change (β (c'.e.symm (c.e p.1,s)))
   ((mfderiv 𝓘(R,F×R) (I.prod 𝓘(R,R)) c'.e.symm (c.e p.1,s)) ∘YP (0,1) (fun j=>((u j).1,0))) = _
  rw[ak];have al:c'.e.symm (c.e p.1,s)=(c.e.symm (c.e p.1),s):=rfl;rw[al];revert aa k
  generalize c.e.symm (c.e p.1)=x1,c'.e.symm (c'.e p)=p1;intro aa k;subst k;subst aa;rfl
 dsimp only[eL];rw[dif_pos ac];rfl
lemma fE{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E][CompleteSpace E]
  [TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {d:b2 (I.prod 𝓘(R,R)) (M×R) (m+1)}
  (hβ:QO (I.prod 𝓘(R,R)) d) (ae:QP (I.prod 𝓘(R,R)) d) :
  QO (I.prod 𝓘(R,R)) (eL I d) ∧
  QR (I.prod 𝓘(R,R)) (eL I d)
   (d-a4 (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) (fun p:M×R=>(p.1,0)) d):=by
 apply ar (F:=F×R);intro p _;obtain⟨c,am⟩:=hF p.1;let c':=c.prod (ej R)
 have k:aq (c.e.target ×ˢ (univ:Set R)) (a5 (I.prod 𝓘(R,R)) c'.e.symm d) :=
  bz (hF.prod aT) hβ c'.e.open_target c'.smooth_inv
 have ac:∀ q∈c.e.target ×ˢ (univ:Set R),
   cU (c.e.target ×ˢ univ) (a5 (I.prod 𝓘(R,R)) c'.e.symm d) q=0 :=
  fun q hq=>cZ (hF.prod aT) hβ ae c'.e.open_target c'.smooth_inv q hq
 have ab:=fg c.e.open_target k
 have aa:∀ q∈c'.e.target,a5 (I.prod 𝓘(R,R)) c'.e.symm (eL I d) q =
   cF c.e.target (a5 (I.prod 𝓘(R,R)) c'.e.symm d) q :=
  fun q hq=>hQ hF hβ c hq.1
 have hsmK':aq c'.e.target (a5 (I.prod 𝓘(R,R)) c'.e.symm (eL I d)) :=
  fun v=>(ab v).congr fun q hq=>Ja (fun A=>A v) (aa q hq)
 refine⟨c',⟨am,trivial⟩,subset_univ _,hsmK',fun q hq => ?_⟩
 have ag:a5 (I.prod 𝓘(R,R)) c'.e.symm (eL I d) =ᶠ[nhds q]
   cF c.e.target (a5 (I.prod 𝓘(R,R)) c'.e.symm d):=by
  filter_upwards[c'.e.open_target.mem_nhds hq] with r hr;exact aa r hr
 rw[d5 c'.e.open_target c'.e.open_target hsmK' ab hq hq ag,
  show cU c'.e.target _ q=cU (c.e.target ×ˢ univ) _ q from rfl,
  h8 c.e.open_target k ac hq]
 have ah:ContMDiff (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) ∞ (fun r:M×R=>(r.1,(0:R))) :=
  contMDiff_fst.prodMk Jv
 have al:(q.1,(0:R))∈c'.e.target:=⟨hq.1,trivial⟩
 have af:DifferentiableAt R (fun r:F×R=>(r.1,(0:R))) q :=
  differentiableAt_fst.prodMk (differentiableAt_const 0)
 have ak:d6 (fun r:F×R=>(r.1,(0:R))) (a5 (I.prod 𝓘(R,R)) c'.e.symm d) q =
   a5 (I.prod 𝓘(R,R)) c'.e.symm
    (a4 (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) (fun r:M×R=>(r.1,0)) d) q:=by
  rw[<-du (I.prod 𝓘(R,R)) af ((c'.contMDiffAt_inv al).mdifferentiableAt o) d,
   fh (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R))
    ((c'.contMDiffAt_inv hq).mdifferentiableAt o)
    (ah.contMDiffAt.mdifferentiableAt o) d]
  rfl
 exact Ja (a5 (I.prod 𝓘(R,R)) c'.e.symm d q - ·) ak
lemma gw{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {k:b2 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((M×R)×R) (m+1)}
  (hβ:QO ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) k)
  (ag:QP ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) k)
  (h0:a4 I ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) (fun x:M=>((x,0),0)) k=0) :
  ∃ γ:b2 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((M×R)×R) m,
   QO ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) γ ∧
   QR ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) γ k:=by
 let I1:=I.prod 𝓘(R,R);let I2:=I1.prod 𝓘(R,R);have aa:aO I1 (F×R) (M×R):=hF.prod aT
 have ab:aO I2 ((F×R)×R) ((M×R)×R):=aa.prod aT;have⟨hK2sm,hK2d⟩:=fE aa hβ ag
 let i2:M×R->(M×R)×R:=fun p=>(p,0);have ac:ContMDiff I1 I2 ∞ i2:=contMDiff_id.prodMk Jv
 let d:b2 I1 (M×R) (m+1):=a4 I1 I2 i2 k;have af:ai I1 (F×R) univ d 0:=by
  simpa only [c8] using (ax ab hβ ag).pull
   aa KH ac.contMDiffOn (mapsTo_univ _ _)
 have⟨hβ1sm,hβ1cl⟩:=ar af;have⟨hK1sm,ad⟩:=fE hF hβ1sm hβ1cl
 have al:a4 I1 I1 (fun p:M×R=>(p.1,0)) d=0:=by
  ext p v;have am:ContMDiff I1 I ∞ (fun q:M×R=>q.1):=Js;let j0:M->M×R:=fun x=>(x,0)
  have ak:ContMDiff I I1 ∞ j0:=contMDiff_id.prodMk Jv
  have aD:=aP I1 I1 I2
   ((ak.comp am).contMDiffAt.mdifferentiableAt o)
   (ac.contMDiffAt.mdifferentiableAt o) k (x:=p)
  have aE:=aP I1 I I2 (am.contMDiffAt.mdifferentiableAt o)
   ((ac.comp ak).contMDiffAt.mdifferentiableAt o) k (x:=p)
  change (a4 I1 I1 (j0∘fun q:M×R=>q.1) (a4 I1 I2 i2 k) p) v=0;rw[<-aD]
  change (a4 I1 I2 ((i2∘j0)∘fun q:M×R=>q.1) k p) v=0
  rw[aE,show i2∘j0=fun x:M=>((x,(0:R)),(0:R)) from rfl,h0,c8];rfl
 have hK1d':QR I1 (eL I d) d:=by change QR I1 _ (d - _) at ad;rwa[al,Kl] at ad
 have ae:ContMDiff I2 I1 ∞ (Qz:(M×R)×R->M×R):=Js
 have hd1:=(ax aa hK1sm hK1d').pull ab KH
  ae.contMDiffOn (mapsTo_univ _ _)
 have hd2:=ax ab hK2sm hK2d
 have an:ai I2 ((F×R)×R) univ
   (eL I1 k+a4 I2 I1 (Qz:(M×R)×R->M×R) (eL I d)) k :=
  (hd2.add ab KH hd1).congr (fun _ _ => rfl) fun q _ => by
   have heq:a4 I2 I1 (Qz:(M×R)×R->M×R) d q =a4 I2 I2 (fun r:(M×R)×R=>(r.1,0)) k q :=
    (aP I2 I1 I2 (ae.contMDiffAt.mdifferentiableAt o)
     (ac.contMDiffAt.mdifferentiableAt o) k).symm
   change (k q-a4 I2 I2 (fun r=>(r.1,0)) k q)+a4 I2 I1 Qz d q=k q;rw[heq,sub_add_cancel]
 have ah:=ar an;exact⟨_,ah.1,ah.2⟩
def bZ{M:Type*} (a:R) (p:M×R):M×R:=(p.1,p.2+a)
lemma b7{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] (I:KL E H)[TopologicalSpace M][ChartedSpace H M]
  (a:R):ContMDiff (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) ∞ (bZ a:M×R->M×R) :=
 contMDiff_fst.prodMk (contMDiff_snd.add Jv)
lemma fH{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {d:b2 (I.prod 𝓘(R,R)) (M×R) (m+1)}
  (hβ:QO (I.prod 𝓘(R,R)) d) (b3:QP (I.prod 𝓘(R,R)) d)
  (ac:a4 (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) (bZ Q5) d = -d) :
  ∃ γ:b2 (I.prod 𝓘(R,R)) (M×R) m,
   QO (I.prod 𝓘(R,R)) γ ∧
   QR (I.prod 𝓘(R,R)) γ d ∧
   a4 (I.prod 𝓘(R,R)) (I.prod 𝓘(R,R)) (bZ (2*Q5)) γ=γ:=by
 let I1:=I.prod 𝓘(R,R);have ak:aO I1 (F×R) (M×R):=hF.prod aT;have⟨hKsm,hKd⟩:=fE hF hβ b3
 have ab:a4 I1 I1 (bZ (2*Q5)) (eL I d)=eL I d:=by
  ext p v;simp only[a4,Zm,Z6];rw[ex hF hβ (bZ (2*Q5) p),ex hF hβ p]
  let g:R->R:=fun s =>d (p.1,s) (YP (bV I (p.1,s)) (fun j=>bw I p s (v j)))
  have bk:∀(a s:R),
    mfderiv I1 I1 (bZ a) (p.1,s) (bV I (p.1,s))=bV I (p.1,s+a):=by
   intro a s;have h1:=(b7 I a).contMDiffAt.mdifferentiableAt o (x:=(p.1,s))
   have h2:=((contMDiff_const.prodMk Ju :
    ContMDiff 𝓘(R,R) I1 ∞ (fun τ:R=>(p.1,τ))).contMDiffAt.mdifferentiableAt
    o (x:=s))
   have h3:(bZ a∘fun τ:R=>(p.1,τ))=(fun τ:R=>(p.1,τ))∘(fun τ=>τ+a):=rfl
   have aF:HasFDerivAt (fun τ:R=>τ+a) (Zi R R) s:=by simpa using (JN s).add_const a
   have h4:=(contMDiff_const.prodMk Ju :
    ContMDiff 𝓘(R,R) I1 ∞ (fun τ:R=>(p.1,τ))).contMDiffAt.mdifferentiableAt
    o (x:=s+a)
   refine (Ja (fun L=>L (1:R)) (J6 s h1 h2)).symm.trans ?_;rw[h3]
   refine (Ja (fun L=>L (1:R)) (J6 s h4 aF.hasMFDerivAt.mdifferentiableAt)).trans ?_
   exact Ja (mfderiv _ _ _ (s+a)) (by rw[aF.hasMFDerivAt.mfderiv];rfl)
  have bh:∀(a s:R) (u:KK I1 p),
    mfderiv I1 I1 (bZ a) (p.1,s) (bw I p s u)=bw I p (s+a) u:=by
   intro a s u;dsimp only[bw]
   rw[<-Z5,<-J6 p ((b7 I a).contMDiffAt.mdifferentiableAt o) (((contMDiff_fst.prodMk Jv :
      ContMDiff I1 I1 ∞ (fun q:M×R=>(q.1,s))).contMDiffAt.mdifferentiableAt
      o))]
   rfl
  have ad:∀ s:R,g (s+Q5) = -g s:=fun s=>by
   have ha:=Ja (fun A=>A (YP (bV I (p.1,s))
    (fun j=>bw I p s (v j)))) (Jb ac (p.1,s))
   simp only[a4,Zm,Z6,Pi.neg_apply,Zs] at ha;rw[<-ha];dsimp only[g,bZ];congr 1;ext r
   exact YQ (bk Q5 s).symm (fun j=>(bh Q5 s (v j)).symm) r
  have ae:∀ s:R,d ((bZ (2*Q5) p).1,s)
    (YP (bV I ((bZ (2*Q5) p).1,s))
     (fun j=>bw I (bZ (2*Q5) p) s
      (mfderiv I1 I1 (bZ (2*Q5)) p (v j))))=g s:=fun s=>by
   dsimp only[g,bZ];congr 1;ext r;refine YQ rfl (fun j => ?_) r;simp only[YS,bw]
   exact (Ja (fun L=>L (v j)) (J6 p
    ((contMDiff_fst.prodMk Jv :
     ContMDiff I1 I1 ∞ (fun q:M×R=>(q.1,s))).contMDiffAt.mdifferentiableAt o)
    ((b7 I (2*Q5)).contMDiffAt.mdifferentiableAt o))).symm
  simp_rw[ae];have k:Continuous g:=by
   obtain⟨c,am⟩:=hF p.1;let c':=c.prod (ej R);have an:=bz ak hβ c'.e.open_target c'.smooth_inv
   have h1:=ex hF hβ p v;let u:Fin m->F×R:=fun j=>mfderiv I1 𝓘(R,F×R) c'.e p (v j)
   refine ((an (YP (0,1) (fun j=>((u j).1,0)))).continuousOn.comp_continuous
    (continuous_const.prodMk JF) fun s=>⟨c.e.map_source am,trivial⟩).congr
    fun s => ?_
   simp only[a5,g];have ao:(c.e p.1,s)∈c'.e.target:=⟨c.e.map_source am,trivial⟩
   have aI:p∈c'.e.source:=⟨am,trivial⟩
   have hv1:mfderiv 𝓘(R,F×R) I1 c'.e.symm (c.e p.1,s) (0,1) =
     bV I (c.e.symm (c.e p.1),s):=by
    have hd1:=(Ky (𝕜:=R) (c.e p.1) s).hasMFDerivAt
    symm;dsimp only[bV]
    change mfderiv 𝓘(R,R) I1 (c'.e.symm∘fun τ:R=>(c.e p.1,τ)) s (1:R) = _
    refine (Ja (fun L=>L (1:R)) (J6 s
     ((c'.contMDiffAt_inv ao).mdifferentiableAt o) hd1.mdifferentiableAt)).trans ?_
    exact Ja (mfderiv _ _ c'.e.symm (c.e p.1,s)) (by rw[hd1.mfderiv];rfl)
   have hv2:∀ j,mfderiv 𝓘(R,F×R) I1 c'.e.symm (c.e p.1,s) ((u j).1,0) =
     bw I p s (v j):=fun j=>by
    have hd1:HasFDerivAt (fun r:F×R=>(r.1,s))
      ((ContinuousLinearMap.fst R F R).prod 0) (c'.e p) :=
     hasFDerivAt_fst.prodMk (JM s (c'.e p))
    have h2:=Ja (fun L=>L (u j)) (J6 (c'.e p)
     ((c'.contMDiffAt_inv ao).mdifferentiableAt o)
     hd1.hasMFDerivAt.mdifferentiableAt)
    have h3:mfderiv I1 I1 (fun q:M×R=>(q.1,s)) p (v j) =
      mfderiv 𝓘(R,F×R) I1 (c'.e.symm∘fun r:F×R=>(r.1,s)) (c'.e p) (u j):=by
     have bg:(fun q:M×R=>(q.1,s)) =ᶠ[nhds p]
       (c'.e.symm∘fun r:F×R=>(r.1,s))∘c'.e:=by
      filter_upwards[c'.e.open_source.mem_nhds aI] with q hq
      exact QB (c.e.left_inv hq.1).symm rfl
     have aN:MDifferentiableAt 𝓘(R,F×R) I1
       (c'.e.symm∘fun r:F×R=>(r.1,s)) (c'.e p) :=
      MDifferentiableAt.comp (I' := 𝓘(R,F×R)) (c'.e p)
       ((c'.contMDiffAt_inv ao).mdifferentiableAt o)
       hd1.hasMFDerivAt.mdifferentiableAt
     have bi:mfderiv I1 I1 ((c'.e.symm∘fun r:F×R=>(r.1,s))∘c'.e) p = _ :=
      J6 (I:=I1) (I' := 𝓘(R,F×R)) (I'':=I1) p aN
       ((c'.contMDiffAt_to aI).mdifferentiableAt o)
     exact (Ja (fun L:KK I1 p→L[R]KK I1 (p.1,s)=>L (v j))
      bg.mfderiv_eq).trans
      (Ja (fun L:KK I1 p→L[R]KK I1 (p.1,s)=>L (v j)) bi)
    exact ((h3.trans h2).trans
     (Ja (mfderiv _ _ c'.e.symm (c.e p.1,s)) (by rw[hd1.hasMFDerivAt.mfderiv];rfl))).symm
   have bj:c.e.symm (c.e p.1)=p.1:=c.e.left_inv am
   have aH:∀(x1:M) (w0:KK I1 (x1,s)),
     x1=p.1->w0=bV I (x1,s) →
     d (x1,s) (YP w0 (fun j=>mfderiv 𝓘(R,F×R) I1 c'.e.symm (c.e p.1,s) ((u j).1,0))) =
     d (p.1,s) (YP (bV I (p.1,s)) (fun j=>bw I p s (v j))):=by
    rintro x1 w0 rfl rfl;exact Ja (d (p.1,s)) (funext fun r=>YQ rfl hv2 r)
   exact (Ja (d (c.e.symm (c.e p.1),s))
    (funext (YQ rfl fun j=>rfl))).trans (aH (c.e.symm (c.e p.1)) _ bj hv1)
  change ∫ s in (0:R)..(p.2+2*Q5),g s=∫ s in (0:R)..p.2,g s
  have ag:=(Y3
   (k.intervalIntegrable (μ:=volume) 0 p.2)
   (k.intervalIntegrable (μ:=volume) p.2 (p.2+2*Q5))).symm
  have ah:=(Y3
   (k.intervalIntegrable (μ:=volume) p.2 (p.2+Q5))
   (k.intervalIntegrable (μ:=volume) (p.2+Q5) (p.2+2*Q5))).symm
  have af:∫ s in (p.2+Q5)..(p.2+2*Q5),g s =
    -(∫ s in p.2..(p.2+Q5),g s):=by
   have hc:=intervalIntegral.integral_comp_add_right g Q5 (a:=p.2) (b:=p.2+Q5)
   rw[show p.2+Q5+Q5=p.2+2*Q5 by ring] at hc
   rw[<-hc,ZW fun s _ => ad s,intervalIntegral.integral_neg]
  rw[ag,ah,af,add_neg_cancel,K5]
 let γ:b2 I1 (M×R) m:=(1/2:R)•(eL I d-a4 I1 I1 (bZ Q5) (eL I d));have aD:=ax ak hKsm hKd
 have aE:=aD.pull ak KH (b7 I Q5).contMDiffOn (mapsTo_univ _ _);have aG:ai I1 (F×R) univ γ d:=by
  refine ((aD.sub ak KH aE).const_smul (1/2:R)).congr (fun _ _ => rfl)
   fun p _ => ?_
  have al:a4 I1 I1 (bZ Q5)
    (a4 I1 I1 (fun q:M×R=>(q.1,0)) d) p =
    a4 I1 I1 (fun q:M×R=>(q.1,0)) d p:=by
   rw[<-aP I1 I1 I1 ((b7 I Q5).contMDiffAt.mdifferentiableAt o)
    (((contMDiff_fst.prodMk (Jv (c:=(0:R))) :
     ContMDiff I1 I1 ∞ (fun q:M×R=>(q.1,(0:R)))).contMDiffAt.mdifferentiableAt
     o))]
   rfl
  ext v
  change (1/2:R)*((d p v-a4 I1 I1 (fun q=>(q.1,0)) d p v) -(a4 I1 I1 (bZ Q5) d p v -
    a4 I1 I1 (bZ Q5) (a4 I1 I1 (fun q=>(q.1,0)) d) p v))=d p v
  rw[al,ac];change (1/2:R)*((d p v - _)-(-d p v - _))=d p v;ring
 have⟨hγsm,hγd⟩:=ar aG;refine⟨γ,hγsm,hγd,?_⟩;ext p v
 have aa:(bZ Q5∘bZ (2*Q5):M×R->M×R) =bZ (2*Q5)∘bZ Real.pi :=funext fun q=>QB rfl (by simp[bZ];ring)
 have h2:a4 I1 I1 (bZ (2*Q5)) (a4 I1 I1 (bZ Q5) (eL I d)) p =
   a4 I1 I1 (bZ Q5) (eL I d) p:=by
  rw[<-aP I1 I1 I1 ((b7 I (2*Q5)).contMDiffAt.mdifferentiableAt o)
   ((b7 I Q5).contMDiffAt.mdifferentiableAt o),
   aa,aP I1 I1 I1
   ((b7 I Q5).contMDiffAt.mdifferentiableAt o)
   ((b7 I (2*Q5)).contMDiffAt.mdifferentiableAt o),
   ab]
 dsimp only[γ];rw[f6,eI];dsimp only[Qn,Qm];rw[Jb ab p,h2]
def dF{M:Type*} (q:(M×R)×R):(M×R)×R:=((q.1.1,q.1.2+Q5),-q.2)
def cA{M:Type*} (q:(M×R)×R):(M×R)×R:=((q.1.1,q.1.2+2*Q5),q.2)
lemma fz{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {m:ℕ}
  {d:b2 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((M×R)×R) (m+1)}
  (hβ:QO ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) d)
  (aD:QP ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) d)
  (k:a4 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((I.prod 𝓘(R,R)).prod 𝓘(R,R))
   dF d = -d) :
  ∃ γ:b2 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((M×R)×R) m,
   QO ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) γ ∧
   QR ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) γ d ∧
   a4 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((I.prod 𝓘(R,R)).prod 𝓘(R,R))
    cA γ=γ:=by
 let I1:=I.prod 𝓘(R,R);let I2:=I1.prod 𝓘(R,R);have aa:aO I1 (F×R) (M×R):=hF.prod aT
 have ae:aO I2 ((F×R)×R) ((M×R)×R):=aa.prod aT
 have ao:ContMDiff I2 I2 ∞ (dF:(M×R)×R->(M×R)×R) :=((b7 I Q5).comp Js).prodMk contMDiff_snd.neg
 have hs2:ContMDiff I2 I2 ∞ (cA:(M×R)×R->(M×R)×R) :=((b7 I (2*Q5)).comp Js).prodMk Jt
 have ah:a4 I2 I2 cA d=d:=by
  have aH:(dF∘dF:(M×R)×R->(M×R)×R)=cA :=funext fun q=>QB (QB rfl (by simp[dF,cA];ring))
    (by simp[dF,cA])
  ext q v
  rw[<-aH,aP I2 I2 I2 (ao.contMDiffAt.mdifferentiableAt o) (ao.contMDiffAt.mdifferentiableAt o),k]
  change -(a4 I2 I2 dF d q v)=d q v;rw[k];simp
 have⟨hKasm,hKad⟩:=fE aa hβ aD;have af:a4 I2 I2 cA (eL I1 d)=eL I1 d:=by
  ext q v;simp only[a4,Zm,Z6];rw[ex aa hβ (cA q),ex aa hβ q];refine ZW fun s _ => ?_
  have hb:=Ja (fun A=>A (YP (bV I1 (q.1,s))
   (fun j=>bw I1 q s (v j)))) (Jb ah (q.1,s))
  simp only[a4,Zm,Z6] at hb;rw[<-hb];dsimp only[cA];congr 1;ext r;refine YQ ?_ (fun j => ?_) r
  ·simp only[YR,bV]
   exact (Ja (fun L=>L (1:R)) (J6 s
    (hs2.contMDiffAt.mdifferentiableAt o)
    ((contMDiff_const.prodMk Ju :
     ContMDiff 𝓘(R,R) I2 ∞ (fun τ:R=>(q.1,τ))).contMDiffAt.mdifferentiableAt
     o)))
  ·simp only[YS,bw];have aF:ContMDiff I2 I2 ∞ (fun r:(M×R)×R=>(r.1,s)) :=contMDiff_fst.prodMk Jv
   exact ((Ja (fun L=>L (v j)) (J6 q
    (aF.contMDiffAt.mdifferentiableAt o)
    (hs2.contMDiffAt.mdifferentiableAt o))).symm).trans
    (Ja (fun L=>L (v j)) (J6 q
     (hs2.contMDiffAt.mdifferentiableAt o)
     (aF.contMDiffAt.mdifferentiableAt o)))
 let i0:M×R->(M×R)×R:=fun p=>(p,0);have ag:ContMDiff I1 I2 ∞ i0:=contMDiff_id.prodMk Jv
 let ad:b2 I1 (M×R) (m+1):=a4 I1 I2 i0 d;have⟨hβ0sm,hβ0cl⟩:=ar (by
  simpa only [c8] using (ax ae hβ aD).pull
   aa KH ag.contMDiffOn (mapsTo_univ _ _):ai I1 (F×R) univ ad 0)
 have ab:a4 I1 I1 (bZ Q5) ad = -ad:=by
  have am:(i0∘bZ Q5:M×R->(M×R)×R)=dF∘i0 :=funext fun p=>QB (QB rfl rfl) (by simp[i0,dF])
  ext p v
  rw[<-aP I1 I1 I2 ((b7 I Q5).contMDiffAt.mdifferentiableAt o)
   (ag.contMDiffAt.mdifferentiableAt o),am,
   aP I1 I2 I2 (ag.contMDiffAt.mdifferentiableAt o)
   (ao.contMDiffAt.mdifferentiableAt o),k]
  rfl
 obtain⟨al,ak,ap,ac⟩:=fH hF hβ0sm hβ0cl ab;let γ:b2 I2 ((M×R)×R) m:=eL I1 d+a4 I2 I1 Qz al
 have an:ai I2 ((F×R)×R) univ γ d :=((ax ae hKasm hKad).add ae KH
   ((ax aa ak ap).pull ae KH
    contMDiff_fst.contMDiffOn (mapsTo_univ _ _))).congr (fun _ _ => rfl) fun q _ => by
   have heq:a4 I2 I1 Qz ad q=a4 I2 I2 (fun r=>(r.1,0)) d q :=
    (aP I2 I1 I2 (contMDiff_fst.contMDiffAt.mdifferentiableAt o)
     (ag.contMDiffAt.mdifferentiableAt o) d).symm
   change (d q-a4 I2 I2 (fun r=>(r.1,0)) d q)+a4 I2 I1 Qz ad q=d q;rw[heq,sub_add_cancel]
 have⟨hγsm,hγd⟩:=ar an;refine⟨γ,hγsm,hγd,?_⟩;ext q v
 have aE:a4 I2 I2 cA (a4 I2 I1 Qz al) q =
   a4 I2 I1 Qz al q:=by
  rw[<-aP I2 I2 I1 (hs2.contMDiffAt.mdifferentiableAt o)
   (contMDiff_fst.contMDiffAt.mdifferentiableAt o)]
  change a4 I2 I1 (bZ (2*Q5)∘Qz) al q = _
  rw[aP I2 I1 I1 (contMDiff_fst.contMDiffAt.mdifferentiableAt o)
   ((b7 I (2*Q5)).contMDiffAt.mdifferentiableAt o),ac]
 dsimp only[γ];rw[fs];dsimp only[Ql];rw[Jb af q,aE]
lemma hh{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] (I:KL E H)[TopologicalSpace M][ChartedSpace H M]
  {m:ℕ} {γ:b2 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((M×R)×R) m}
  (ad:a4 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((I.prod 𝓘(R,R)).prod 𝓘(R,R))
   cA γ=γ) (n:ℤ) :
  a4 ((I.prod 𝓘(R,R)).prod 𝓘(R,R)) ((I.prod 𝓘(R,R)).prod 𝓘(R,R))
   (fun q:(M×R)×R=>((q.1.1,q.1.2+(n:R)*(2*Q5)),q.2)) γ=γ:=by
 let I2:=(I.prod 𝓘(R,R)).prod 𝓘(R,R);let d:R->(M×R)×R->(M×R)×R:=fun a q=>((q.1.1,q.1.2+a),q.2)
 have ab:∀ a,ContMDiff I2 I2 ∞ (d a):=fun a =>((b7 I a).comp Js).prodMk Jt
 have aa:∀ a b,d a∘d b=d (b+a):=by
  intro a b;ext q <;> simp[d];ring
 have ac:∀ k:ℕ,a4 I2 I2 (d ((k:R)*(2*Q5))) γ=γ:=by
  intro k;induction k with
  | zero =>
   have:d (((0:ℕ):R)*(2*Q5))=id:=by ext q <;> simp[d]
   rw[this,cP]
  | succ k ih =>
   have heq:d (((k+1:ℕ):R)*(2*Q5)) =
     d (2*Q5)∘d ((k:R)*(2*Q5)):=by
    rw[aa];congr 1;push_cast;ring
   ext q v;rw[heq,aP I2 I2 I2 ((ab _).contMDiffAt.mdifferentiableAt o)
    ((ab _).contMDiffAt.mdifferentiableAt o)]
   change a4 I2 I2 (d _) (a4 I2 I2 cA γ) q v=γ q v;rw[ad,ih]
 rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
 ·exact ac k
 ·ext q v;have h1:=ac k;set a:R:=((-(k:ℤ):ℤ):R)*(2*Q5);have heq:d ((k:R)*(2*Q5))∘d a=id:=by
   rw[aa];ext r <;> simp[d,a]
  have ae:a4 I2 I2 (d a) (a4 I2 I2 (d ((k:R)*(2*Q5))) γ) q =a4 I2 I2 (d a) γ q:=by rw[h1]
  rw[<-ae,<-aP I2 I2 I2 ((ab _).contMDiffAt.mdifferentiableAt o)
   ((ab _).contMDiffAt.mdifferentiableAt o),heq,cP]
def fW(a b c:R):E3:=(QH 2 (Fin 3->R)).symm ![a,b,c]
lemma ek(a b c:R):fW a b c 0=a:=rfl
lemma el(a b c:R):fW a b c 1=b:=rfl
lemma em(a b c:R):fW a b c 2=c:=rfl
lemma fR{G:Type*} [NormedAddCommGroup G][NormedSpace R G] {f₁ f₂ d:G->R} {W:Set G}
  (k:KO f₁ W) (aa:KO f₂ W) (ab:KO d W) :
  KO (fun z=>fW (f₁ z) (f₂ z) (d z)) W:=by
 have ac:KO (fun z:G=>(![f₁ z,f₂ z,d z]:Fin 3->R)) W :=
  contDiffOn_pi.2 fun i=>by fin_cases i;exacts [k,aa,ab]
 exact (EuclideanSpace.equiv (Fin 3) R).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn ac
def iM(i:Fin 3) (x:S2):R:=(x:E3) i
lemma aY(i:Fin 3):ContMDiff (𝓡 2) 𝓘(R,R) ∞ (iM i) :=
 ((EuclideanSpace.proj i).contDiff.contMDiff).comp (Jw (n:=2))
lemma fF(x:S2):(x:E3) 0^2+(x:E3) 1^2+(x:E3) 2^2=1:=by
 have h:=e0 x;rw[Qk,YC] at h;simp only[RCLike.inner_apply,conj_trivial] at h
 linarith[sq ((x:E3) 0),sq ((x:E3) 1),sq ((x:E3) 2)]
lemma eb{a b c:R} (h:a^2+b^2+c^2=1) : fW a b c∈Metric.sphere (0:E3) 1:=by
 rw[KI,EuclideanSpace.norm_eq,YC];simp only[fW,YV,sq_abs];change √(a^2+b^2+c^2)=1
 rw[h,Real.sqrt_one]
lemma eW{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [TopologicalSpace H] {I:KL E H} [TopologicalSpace M][ChartedSpace H M]
  {Ω:Set M} {f:M->S2} (hf:ContMDiffOn I 𝓘(R,E3) ∞ (fun x=>(f x:E3)) Ω) :
  ContMDiffOn I (𝓡 2) ∞ f Ω:=by
 have heq:f=bY∘fun x=>(f x:E3):=funext fun x=>(dJ (f x)).symm;rw[heq]
 exact cm.comp hf fun x _ => d7 (f x)
def cY:S2 := -bE
lemma eK{x:S2} (hx:x≠cY):0<1+(x:E3) 2:=by
 have k:=fF x;have d : -1≤(x:E3) 2:=by nlinarith[JU ((x:E3) 0),JU ((x:E3) 1)]
 rcases eq_or_lt_of_le d with heq | hlt
 ·exfalso;apply hx;apply QC;ext i
  have h0:(x:E3) 0=0:=by nlinarith[JU ((x:E3) 1)]
  have h1:(x:E3) 1=0:=by nlinarith[JU ((x:E3) 0)]
  fin_cases i
  ·simp[h0,cY,bE]
  ·simp[h1,cY,bE]
  ·simp[<-heq,cY,bE]
 ·linarith
lemma c3{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] {I:KL E H}
  [TopologicalSpace M][ChartedSpace H M] {s:Set M} {f g:M->R}
  (hf:ContMDiffOn I 𝓘(R,R) ∞ f s) (hg:ContMDiffOn I 𝓘(R,R) ∞ g s)
  (d:∀ x∈s,g x≠0):ContMDiffOn I 𝓘(R,R) ∞ (fun x=>f x/g x) s:=fun x hx=>by
 have k:ContDiffAt R ∞ (fun p:R×R=>p.1/p.2) (f x,g x) :=contDiffAt_fst.div contDiffAt_snd (d x hx)
 exact k.contMDiffAt.comp_contMDiffWithinAt x ((hf x hx).prodMk_space (hg x hx))
def f3(u:R×R):S2 :=
 let d:=1+u.1^2+u.2^2
 ⟨fW (2*u.1/d) (2*u.2/d) ((1-u.1^2-u.2^2)/d),
  eb (by dsimp only[d];field_simp;ring)⟩
def ey(x:S2):R×R :=((x:E3) 0/(1+(x:E3) 2),(x:E3) 1/(1+(x:E3) 2))
lemma gi:ContMDiff (𝓘(R,R).prod 𝓘(R,R)) (𝓡 2) ∞ f3:=by
 rw[<-contMDiffOn_univ];apply eW
 have hd:KO (fun u:R×R=>1+u.1^2+u.2^2) univ :=
  (contDiffOn_const.add (contDiffOn_fst.pow 2)).add (contDiffOn_snd.pow 2)
 have d:∀ u∈(univ:Set (R×R)),1+u.1^2+u.2^2≠0:=fun u _ => by positivity
 have k:KO (fun u:R×R=>(f3 u:E3)) univ :=fR ((contDiffOn_const.mul contDiffOn_fst).div hd d)
   ((contDiffOn_const.mul contDiffOn_snd).div hd d)
   (((contDiffOn_const.sub (contDiffOn_fst.pow 2)).sub (contDiffOn_snd.pow 2)).div hd d)
 exact k.contMDiffOn.comp (contMDiff_fst.prodMk_space Jt).contMDiffOn
  (mapsTo_univ _ _)
lemma f7 : ContMDiffOn (𝓡 2) (𝓘(R,R).prod 𝓘(R,R)) ∞ ey {cY}ᶜ:=by
 have k:ContMDiffOn (𝓡 2) 𝓘(R,R) ∞ (fun x:S2=>1+(x:E3) 2) {cY}ᶜ :=
  (contMDiff_const.add (aY 2)).contMDiffOn
 have d:∀ x∈({cY}ᶜ : Set S2),1+(x:E3) 2≠0 :=
  fun x hx=>Ku (eK hx)
 exact ((c3 (aY 0).contMDiffOn k d).prodMk
  (c3 (aY 1).contMDiffOn k d))
lemma ig:f3 (0,0)=bE:=by
 apply QC;ext i;fin_cases i <;> simp[f3,fW,bE]
lemma gj{x:S2} (hx:x≠cY):f3 (ey x)=x:=by
 have hd:1+(x:E3) 2≠0:=Ku (eK hx);have k:=fF x
 have d:1+((x:E3) 0/(1+(x:E3) 2))^2+((x:E3) 1/(1+(x:E3) 2))^2 =
   2/(1+(x:E3) 2):=by
  field_simp;linarith
 apply QC;ext i
 fin_cases i <;>
  ·dsimp only[f3,ey];rw[d];simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,ek,el,em,Fin.isValue]
   field_simp;try linarith
def dj(u:R×R):S2 :=
 let r:=√(1+u.2^2)
 ⟨fW (Q1 u.1/r) (Q2 u.1/r) (u.2/r),
  eb (by
   have d:r^2=1+u.2^2:=YX (by positivity)
   have hr0:r≠0:=Ku (YY.2 (by positivity))
   have k:=Real.cos_sq_add_sin_sq u.1;rw[div_pow,div_pow,div_pow,d];field_simp;linarith)⟩
def ia:Set S2:={x:S2 | x≠bE∧x≠cY}
lemma gP:ContMDiff (𝓘(R,R).prod 𝓘(R,R)) (𝓡 2) ∞ dj:=by
 rw[<-contMDiffOn_univ];apply eW
 have h1:KO (fun u:R×R=>1+u.2^2) univ :=contDiffOn_const.add (contDiffOn_snd.pow 2)
 have hr:KO (fun u:R×R=>√(1+u.2^2)) univ:=fun u _ =>
  ((Real.contDiffAt_sqrt (by
    positivity)).comp u
   (h1.contDiffAt Filter.univ_mem)).contDiffWithinAt
 have d:∀ u∈(univ:Set (R×R)),√(1+u.2^2)≠0 :=fun u _ => Ku (YY.2 (by positivity))
 have k:KO (fun u:R×R=>(dj u:E3)) univ :=
  fR ((Real.contDiff_cos.comp_contDiffOn contDiffOn_fst).div hr d)
   ((Real.contDiff_sin.comp_contDiffOn contDiffOn_fst).div hr d)
   (contDiffOn_snd.div hr d)
 exact k.contMDiffOn.comp (contMDiff_fst.prodMk_space Jt).contMDiffOn
  (mapsTo_univ _ _)
lemma hE(u:R×R):dj u∈ia:=by
 have hr:0<√(1+u.2^2):=YY.2 (by positivity)
 have hlt : |u.2| < √(1+u.2^2):=by
  rw[<-Real.sqrt_sq_eq_abs];exact Real.sqrt_lt_sqrt (JU _) (by linarith)
 refine⟨fun h => ?_,fun h => ?_⟩
 ·have d:u.2/√(1+u.2^2)=1:=by
   simpa[dj,fW,bE,PiLp.single_apply] using
    Ja (fun x:S2=>(x:E3) 2) h
  rw[div_eq_one_iff_eq (Ku hr)] at d;linarith[le_abs_self u.2]
 ·have d:u.2/√(1+u.2^2) = -1:=by
   simpa[dj,fW,cY,bE,PiLp.single_apply] using
    Ja (fun x:S2=>(x:E3) 2) h
  rw[div_eq_iff (Ku hr)] at d;linarith[neg_le_abs u.2]
lemma gJ(u:R×R):dj (u.1+Q5,-u.2)=b8 (dj u):=by
 apply QC;ext i;fin_cases i <;> simp[dj,b8,fW,Real.cos_add_pi,Real.sin_add_pi,neg_div]
lemma g9{u v:R×R} (h:dj u=dj v) : ∃ n:ℤ,u.1=v.1+(n:R)*(2*Q5)∧u.2=v.2:=by
 have h0:Q1 u.1/√(1+u.2^2)=Q1 v.1/√(1+v.2^2) :=Ja (fun x:S2=>(x:E3) 0) h
 have h1:Q2 u.1/√(1+u.2^2)=Q2 v.1/√(1+v.2^2) :=Ja (fun x:S2=>(x:E3) 1) h
 have h2:u.2/√(1+u.2^2)=v.2/√(1+v.2^2) :=Ja (fun x:S2=>(x:E3) 2) h
 have hru:0<√(1+u.2^2):=YY.2 (by positivity)
 have k:0<√(1+v.2^2):=YY.2 (by positivity)
 have af:u.2=v.2:=by
  have ah:u.2^2/(1+u.2^2)=v.2^2/(1+v.2^2):=by
   have:=Ja (· ^ 2) h2
   simpa only [div_pow,YX (show (0:R)≤1+u.2^2 by positivity),
    YX (show (0:R)≤1+v.2^2 by positivity)] using this
  rw[div_eq_div_iff (by positivity) (by positivity)] at ah
  have hsq':u.2^2=v.2^2:=by linarith
  have ag:√(1+u.2^2)=√(1+v.2^2):=by rw[hsq']
  rw[ag] at h2;exact (div_left_inj' (Ku k)).1 h2
 rw[af] at h0 h1;have ab:Q1 u.1=Q1 v.1:=(div_left_inj' (Ku k)).1 h0
 have ae:Q2 u.1=Q2 v.1:=(div_left_inj' (Ku k)).1 h1
 have ac:Complex.exp ((u.1 : ℂ)*Complex.I)=Complex.exp ((v.1 : ℂ)*Complex.I):=by
  rw[Complex.exp_mul_I,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin,
   <-Complex.ofReal_cos,<-Complex.ofReal_sin,ab,ae]
 obtain⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.1 ac;refine⟨n,?_,af⟩;have ad:=Ja Complex.im hn
 simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
  Complex.I_re,Complex.I_im,Ka,K8,K5,K7,
  Complex.intCast_re,Complex.intCast_im] at ad
 have aa:((2 : ℂ) * ↑Q5*Complex.I).im=2*Real.pi:=by simp
 have d:((2 : ℂ) * ↑Q5*Complex.I).re=0:=by simp
 simpa[aa,d] using ad
lemma cp(x:S2) (hx:x∈ia) : ∃(U:Set S2) (σ:S2->R×R),IsOpen U∧x∈U∧U⊆ia ∧
   ContMDiffOn (𝓡 2) (𝓘(R,R).prod 𝓘(R,R)) ∞ σ U ∧
   ∀ y∈U,dj (σ y)=y:=by
 have k:∀ y:S2,(y:E3) 0≠0∨(y:E3) 1≠0 →
   0<(y:E3) 0^2+(y:E3) 1^2:=by
  rintro y (h | h)
  ·exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (JU _)
  ·exact add_pos_of_nonneg_of_pos (JU _) (sq_pos_of_ne_zero h)
 have ah:(x:E3) 0≠0∨(x:E3) 1≠0:=by
  by_contra h;push Not at h;have ak:=fF x;rw[h.1,h.2] at ak
  have ao:(x:E3) 2=1∨(x:E3) 2 = -1:=sq_eq_one_iff.1 (by linarith)
  rcases ao with hc | hc
  ·apply hx.1;apply QC;ext i;fin_cases i <;> simp[h.1,h.2,hc,bE]
  ·apply hx.2;apply QC;ext i;fin_cases i <;> simp[h.1,h.2,hc,cY,bE]
 have ad:∀ U:Set S2,(∀ y∈U,(y:E3) 0≠0∨(y:E3) 1≠0) →
   ContMDiffOn (𝓡 2) 𝓘(R,R) ∞
    (fun y:S2=>(y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2)) U:=by
  intro U hU;have hq:ContMDiff (𝓡 2) 𝓘(R,R) ∞ (fun y:S2=>(y:E3) 0^2+(y:E3) 1^2):=by
   have hm:∀ i:Fin 3,ContMDiff (𝓡 2) 𝓘(R,R) ∞ (fun y:S2=>(y:E3) i*(y:E3) i) :=
    fun i=>contDiff_mul.contMDiff.comp ((aY i).prodMk_space (aY i))
   simpa only [sq] using (show ContMDiff (𝓡 2) 𝓘(R,R) ∞ (fun y:S2=>(y:E3) 0*(y:E3) 0+(y:E3)
     1*(y:E3) 1) from (hm 0).add (hm 1))
  have ak:ContMDiffOn (𝓡 2) 𝓘(R,R) ∞ (fun y:S2=>√((y:E3) 0^2+(y:E3) 1^2)) U :=
   fun y hy=>((Real.contDiffAt_sqrt (Ku (k y (hU y hy)))).contMDiffAt.comp y
    hq.contMDiffAt).contMDiffWithinAt
  exact c3 (aY 2).contMDiffOn ak
   fun y hy=>Ku (YY.2 (k y (hU y hy)))
 have ab:∀(y:S2) (φ:R),(y:E3) 0≠0∨(y:E3) 1≠0 →
   Q1 φ=(y:E3) 0/√((y:E3) 0^2+(y:E3) 1^2) →
   Q2 φ=(y:E3) 1/√((y:E3) 0^2+(y:E3) 1^2) →
   dj (φ,(y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2))=y:=by
  intro y φ hy hc hs;set ρ:=√((y:E3) 0^2+(y:E3) 1^2);have hρ:0<ρ:=YY.2 (k y hy)
  have aE:ρ^2=(y:E3) 0^2+(y:E3) 1^2 :=YX (Kr (k y hy));have aD:=fF y
  have an:√(1+((y:E3) 2/ρ)^2)=1/ρ:=by
   have:1+((y:E3) 2/ρ)^2=(1/ρ)^2:=by field_simp;linarith
   rw[this,Real.sqrt_sq (by positivity)]
  apply QC;ext i
  fin_cases i <;>
   ·dsimp only[dj];rw[hc,hs,an]
    simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,ek,el,em,Fin.isValue];field_simp
 have aa:∀{y:S2},(y:E3) 0≠0∨(y:E3) 1≠0->y∈ia:=by
  intro y hy;refine⟨fun h => ?_,fun h => ?_⟩ <;> subst h <;>
   simp[cY,bE] at hy
 have ac:ContDiff R ∞ Real.arctan:=Real.contDiff_arctan
 have d:∀{a b:R} (ha:0<a),√(1+(b/a)^2)=√(a^2+b^2)/a:=by
  intro a b ha
  have:1+(b/a)^2=(√(a^2+b^2)/a)^2:=by
   rw[div_pow,div_pow,YX (by positivity)];field_simp
  rw[this,Real.sqrt_sq (by positivity)]
 rcases ah with h0 | h1
 ·rcases lt_or_gt_of_ne h0 with hlt | hgt
  ·
   let U:Set S2:={y:S2 | (y:E3) 0<0}
   have hU:IsOpen U:=isOpen_lt (aY 0).continuous JE
   refine⟨U,fun y=>(Q4 ((y:E3) 1/(y:E3) 0)+Q5,
     (y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2)),
    hU,hlt,fun y hy=>aa (Or.inl (Kv hy)),
    (((ac.contMDiff.comp_contMDiffOn
     (c3 (aY 1).contMDiffOn (aY 0).contMDiffOn
      fun y hy=>Kv hy)).add contMDiffOn_const).prodMk
     (ad U fun y hy=>Or.inl (Kv hy))),
    fun y hy=>ab y _ (Or.inl (Kv hy)) ?_ ?_⟩
   ·have af:0 < -(y:E3) 0:=neg_pos.2 hy
    have hq:(y:E3) 1/(y:E3) 0=(-(y:E3) 1)/(-(y:E3) 0):=by field_simp
    rw[Real.cos_add_pi,Q0,hq,d af];simp only[neg_sq];field_simp
   ·have af:0 < -(y:E3) 0:=neg_pos.2 hy
    have hq:(y:E3) 1/(y:E3) 0=(-(y:E3) 1)/(-(y:E3) 0):=by field_simp
    have:(y:E3) 0≠0:=Kv hy
    rw[Real.sin_add_pi,YZ,hq,d af];simp only[neg_sq];field_simp
  ·
   let U:Set S2:={y:S2 | 0<(y:E3) 0}
   have hU:IsOpen U:=isOpen_lt JE (aY 0).continuous
   refine⟨U,fun y=>(Q4 ((y:E3) 1/(y:E3) 0),
     (y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2)),
    hU,hgt,fun y hy=>aa (Or.inl (Ku hy)),
    ((ac.contMDiff.comp_contMDiffOn
     (c3 (aY 1).contMDiffOn (aY 0).contMDiffOn
      fun y hy=>Ku hy)).prodMk
     (ad U fun y hy=>Or.inl (Ku hy))),
    fun y hy=>ab y _ (Or.inl (Ku hy)) ?_ ?_⟩
   ·rw[Q0,d hy];field_simp
   ·have:(y:E3) 0≠0:=Ku hy
    rw[YZ,d hy];field_simp
 ·rcases lt_or_gt_of_ne h1 with hlt | hgt
  ·
   let U:Set S2:={y:S2 | (y:E3) 1<0}
   have hU:IsOpen U:=isOpen_lt (aY 1).continuous JE
   refine⟨U,fun y=>(-(Q5/2)-Q4 ((y:E3) 0/(y:E3) 1),
     (y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2)),
    hU,hlt,fun y hy=>aa (Or.inr (Kv hy)),
    ((contMDiffOn_const.sub (ac.contMDiff.comp_contMDiffOn
     (c3 (aY 0).contMDiffOn (aY 1).contMDiffOn
      fun y hy=>Kv hy))).prodMk
     (ad U fun y hy=>Or.inr (Kv hy))),
    fun y hy=>ab y _ (Or.inr (Kv hy)) ?_ ?_⟩
   ·have ag:0 < -(y:E3) 1:=neg_pos.2 hy
    have:(y:E3) 1≠0:=Kv hy
    have hq:(y:E3) 0/(y:E3) 1=(-(y:E3) 0)/(-(y:E3) 1):=by field_simp
    have ae:∀ t,Q1 (-(Q5/2)-t) = -Q2 t:=fun t=>by
     rw[show -(Q5/2)-t = -(t+Q5/2) by ring,Real.cos_neg,Real.cos_add_pi_div_two]
    rw[ae,YZ,hq,d ag,Ke ((-(y:E3) 1)^2)];simp only[neg_sq];field_simp
   ·have ag:0 < -(y:E3) 1:=neg_pos.2 hy
    have:(y:E3) 1≠0:=Kv hy
    have hq:(y:E3) 0/(y:E3) 1=(-(y:E3) 0)/(-(y:E3) 1):=by field_simp
    have ae:∀ t,Q2 (-(Q5/2)-t) = -Q1 t:=fun t=>by
     rw[show -(Q5/2)-t = -(t+Q5/2) by ring,Real.sin_neg,Real.sin_add_pi_div_two]
    rw[ae,Q0,hq,d ag,Ke ((-(y:E3) 1)^2)];simp only[neg_sq];field_simp
  ·
   let U:Set S2:={y:S2 | 0<(y:E3) 1}
   have hU:IsOpen U:=isOpen_lt JE (aY 1).continuous
   refine⟨U,fun y=>(Q5/2-Q4 ((y:E3) 0/(y:E3) 1),
     (y:E3) 2/√((y:E3) 0^2+(y:E3) 1^2)),
    hU,hgt,fun y hy=>aa (Or.inr (Ku hy)),
    ((contMDiffOn_const.sub (ac.contMDiff.comp_contMDiffOn
     (c3 (aY 0).contMDiffOn (aY 1).contMDiffOn
      fun y hy=>Ku hy))).prodMk
     (ad U fun y hy=>Or.inr (Ku hy))),
    fun y hy=>ab y _ (Or.inr (Ku hy)) ?_ ?_⟩
   ·have:(y:E3) 1≠0:=Ku hy
    rw[Real.cos_pi_div_two_sub,YZ,d hy,Ke ((y:E3) 1^2)];field_simp
   ·rw[Real.sin_pi_div_two_sub,Q0,d hy,Ke ((y:E3) 1^2)];field_simp
lemma eX{E H F M:Type*} [NormedAddCommGroup E][NormedSpace R E]
  [CompleteSpace E][TopologicalSpace H] {I:KL E H}
  [NormedAddCommGroup F][NormedSpace R F][FiniteDimensional R F]
  [TopologicalSpace M][T2Space M][ChartedSpace H M][IsManifold I ∞ M]
  (hF:aO I F M) {k:ℕ}
  {α:b2 (I.prod (𝓡 2)) (M×S2) (k+1)}
  (j7:QO (I.prod (𝓡 2)) α) (iV:QP (I.prod (𝓡 2)) α)
  (ip:a4 (I.prod (𝓡 2)) (I.prod (𝓡 2)) (Prod.map id b8) α=α) :
  ∃ η:b2 (I.prod (𝓡 2)) (M×S2) k,
   QO (I.prod (𝓡 2)) η ∧
   QR (I.prod (𝓡 2)) η
    (α-a4 (I.prod (𝓡 2)) I Qz
     (a4 I (I.prod (𝓡 2)) (fun x:M=>(x,bE)) α)):=by
 let IMS:=I.prod (𝓡 2);let I2:=(I.prod 𝓘(R,R)).prod 𝓘(R,R);have ag:aO IMS (F×E2) (M×S2):=hF.prod aT
 have aD:aO I2 ((F×R)×R) ((M×R)×R) :=(hF.prod aT).prod aT;let iN:M->M×S2:=fun x=>(x,bE)
 have i1:ContMDiff I IMS ∞ iN:=contMDiff_id.prodMk Jv;let aa:M×S2->M×S2:=Prod.map id b8
 have ad:ContMDiff IMS IMS ∞ aa :=contMDiff_id.prodMap a7.smooth;let aG:b2 I M (k+1):=a4 I IMS iN α
 let α':b2 IMS (M×S2) (k+1):=α-a4 IMS I Qz aG;have fe:=ax ag j7 iV
 have hl:ai I F univ aG 0:=by simpa only [c8] using fe.pull hF KH i1.contMDiffOn (mapsTo_univ _ _)
 have hdα':ai IMS (F×E2) univ α' 0:=by
  simpa only [Kl,c8] using fe.sub ag KH
   (hl.pull ag KH contMDiff_fst.contMDiffOn (mapsTo_univ _ _))
 have⟨hα'sm,hα'cl⟩:=ar hdα';have dv:a4 IMS IMS aa α'=α':=by
  ext p v
  have hK:a4 IMS IMS aa (a4 IMS I Qz aG) p =
    a4 IMS I Qz aG p:=by
   rw[<-aP IMS IMS I (ad.contMDiffAt.mdifferentiableAt o)
    (contMDiff_fst.contMDiffAt.mdifferentiableAt o)]
   rfl
  dsimp only[α'];rw[eI];dsimp only[Qm];rw[Jb ip p,hK]
 have hM:a4 I IMS iN α'=0:=by
  ext x v;have hK:a4 I IMS iN (a4 IMS I Qz aG) x=aG x:=by
   rw[<-aP I IMS I (i1.contMDiffAt.mdifferentiableAt o)
    (contMDiff_fst.contMDiffAt.mdifferentiableAt o)]
   exact Jb (cP I aG) x
  have i2:a4 I IMS iN α x=aG x:=rfl;dsimp only[α'];rw[eI];dsimp only[Qm];rw[i2,hK,Kk];rfl
 let Ωp:Set (M×S2):=univ ×ˢ ({cY}ᶜ : Set S2)
 let Ωm:Set (M×S2):=univ ×ˢ ({bE}ᶜ : Set S2)
 have ah:IsOpen Ωp:=isOpen_univ.prod isOpen_ne;have bl:IsOpen Ωm:=isOpen_univ.prod isOpen_ne
 let st:(M×R)×R->M×S2:=fun q=>(q.1.1,f3 (q.1.2,q.2))
 have hL:ContMDiff I2 IMS ∞ st :=(contMDiff_fst.comp Js).prodMk
   (gi.comp ((contMDiff_snd.comp Js).prodMk Jt))
 let bg:M×S2->(M×R)×R:=fun p=>((p.1,(ey p.2).1),(ey p.2).2);have bk:ContMDiffOn IMS I2 ∞ bg Ωp:=by
  have hs:=f7.comp (Jt:ContMDiff IMS (𝓡 2) ∞ QA).contMDiffOn
   (fun (p:M×S2) (hp:p∈Ωp)=>hp.2)
  exact (contMDiff_fst.contMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn hs)).prodMk
   (contMDiff_snd.comp_contMDiffOn hs)
 have⟨hstαsm,hstαcl⟩:=ar (by
  simpa only [c8] using hdα'.pull aD KH hL.contMDiffOn
   (mapsTo_univ _ _):ai I2 ((F×R)×R) univ (a4 I2 IMS st α') 0)
 have en:a4 I I2 (fun x:M=>((x,0),0)) (a4 I2 IMS st α')=0:=by
  have hk:st∘(fun x:M=>((x,(0:R)),(0:R)))=iN:=by
   ext x:1;exact QB rfl ig
  ext x v
  have j2:ContMDiff I I2 ∞ (fun y:M=>((y,(0:R)),(0:R))) :=(contMDiff_id.prodMk Jv).prodMk Jv
  rw[<-aP I I2 IMS (j2.contMDiffAt.mdifferentiableAt o) (hL.contMDiffAt.mdifferentiableAt o),hk,hM]
 obtain⟨iU,e1,eT⟩:=gw hF hstαsm hstαcl en;let bh:b2 IMS (M×S2) k:=a4 IMS I2 bg iU
 have am:ai IMS (F×E2) Ωp bh α':=by
  refine ((ax aD e1 eT).pull ag ah bk
   (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun p hp => ?_
  rw[<-aP IMS I2 IMS ((bk.contMDiffAt (ah.mem_nhds hp)).mdifferentiableAt o)
   (hL.contMDiffAt.mdifferentiableAt o)]
  have hm:st∘bg =ᶠ[nhds p] id:=by
   filter_upwards[ah.mem_nhds hp] with q hq
   exact QB rfl (gj hq.2)
  rw[dB IMS IMS hm α',cP]
 let bt:b2 IMS (M×S2) k:=a4 IMS IMS aa bh
 have ct:MapsTo aa Ωm Ωp:=fun p hp =>
  ⟨trivial,fun h=>hp.2 (by
   apply QC;have h1:=Ja (fun q:S2 => -(q:E3)) h;simpa[aa,b8,cY,bE] using h1)⟩
 have aI:ai IMS (F×E2) Ωm bt α' :=(am.pull ag bl ad.contMDiffOn ct).congr (fun _ _ => rfl)
   fun p _ => Jb dv p
 let Ω0:Set (M×S2):=Ωp∩Ωm;have d2:IsOpen Ω0:=ah.inter bl
 have ae:∀ p:M×S2,p∈Ω0↔p.2∈ia:=fun p =>⟨fun h=>⟨h.2.2,h.1.2⟩,fun h=>⟨⟨trivial,h.2⟩,⟨trivial,h.1⟩⟩⟩
 let θ:b2 IMS (M×S2) k:=bh-bt
 have g3:ai IMS (F×E2) Ω0 θ 0 :=(((am.mono d2 inter_subset_left).sub ag d2
   (aI.mono d2 inter_subset_right))).congr (fun _ _ => rfl) fun _ _ => Kk _
 have aF:∀ p,a4 IMS IMS aa θ p = -θ p:=fun p=>by
  have hC:aa∘aa=id:=by ext q:1;exact QB rfl (Km q.2)
  have h2:a4 IMS IMS aa bt p=bh p:=by
   rw[<-aP IMS IMS IMS (ad.contMDiffAt.mdifferentiableAt o)
    (ad.contMDiffAt.mdifferentiableAt o),hC,cP]
  ext v;simp only[θ,eI,Qm,h2,Zr,Zs];change bt p v-bh p v = -(bh p v-bt p v);ring
 let cy:(M×R)×R->M×S2:=fun q=>(q.1.1,dj (q.1.2,q.2))
 have c2:ContMDiff I2 IMS ∞ cy :=(contMDiff_fst.comp Js).prodMk
   (gP.comp ((contMDiff_snd.comp Js).prodMk Jt))
 have cx:MapsTo cy univ Ω0:=fun q _ => (ae _).2 (hE _);rcases k with _ | l
 ·
  refine fx ah bl (fun p=>by
   by_cases h:p.2=cY
   ·right;refine⟨trivial,fun hN => ?_⟩
    exact i5 bE (h.symm.trans hN)
   ·left;exact⟨trivial,h⟩) am aI ?_
  intro p hp;obtain⟨U,σ,_,hD,_,_,b3⟩:=cp p.2 ((ae p).1 hp);let bi:=a4 I2 IMS cy θ
  have⟨hθcsm,hθccl⟩:=ar (by
   simpa only [c8] using g3.pull aD KH c2.contMDiffOn cx :
   ai I2 ((F×R)×R) univ bi 0)
  let g:R×R->R:=fun u=>θ (p.1,dj u) YO;have j1:∀ u:R×R,fderiv R g u=0:=by
   intro u;let c0:R×R->(M×R)×R:=fun w=>((p.1,w.1),w.2)
   have bj:ContMDiff 𝓘(R,R×R) I2 ∞ c0 :=
    (contMDiff_const.prodMk contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
   have iW:=cZ aD hθcsm hθccl KH bj.contMDiffOn u trivial;have iQ:=bz aD hθcsm KH bj.contMDiffOn
   refine Zj fun w => ?_;have hw:=Ja (fun A=>A (fun _ => w)) iW;rw[bB KH iQ trivial] at hw
   have iZ:(fun y=>a5 I2 c0 bi y (fun j:Fin 0=>(fun _ : Fin 1=>w) (YF 0 j)))=g :=
    funext fun y=>Ja (θ (p.1,dj y)) (funext fun j=>YO j)
   change ∑ i:Fin 1,(-1:R)^(i:ℕ)*fderiv R _ u w=0 at hw;dsimp only[Function.comp_def] at hw
   rw[YE,YK,J0,Kb,iZ] at hw;exact hw
  have eg:Differentiable R g:=fun u=>by
   let c0:R×R->(M×R)×R:=fun w=>((p.1,w.1),w.2)
   have bj:ContMDiff 𝓘(R,R×R) I2 ∞ c0 :=
    (contMDiff_const.prodMk contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
   have hc:=((bz aD hθcsm KH bj.contMDiffOn YO).contDiffAt
    (Filter.univ_mem:univ∈nhds u)).differentiableAt o
   have i0:(fun w=>a5 I2 c0 bi w YO)=g:=funext fun w =>Ja (θ (p.1,dj w)) (funext fun i=>YO i)
   exact i0▸hc
  have cr:∀ u v,g u=g v:=is_const_of_fderiv_eq_zero eg j1;have j0:∀ u,g u=0:=fun u=>by
   have h1:g (u.1+Q5,-u.2) = -g u:=by
    dsimp only[g];rw[gJ];have ha:=Ja (fun A=>A YO) (aF (p.1,dj u))
    have h1:θ (p.1,b8 (dj u)) YO =(a4 IMS IMS aa θ (p.1,dj u)) Fin.elim0 :=
     Ja (θ (p.1,b8 (dj u))) (funext fun i=>YO i)
    exact h1.trans ha
   have h2:=cr (u.1+Q5,-u.2) u;linarith
  have iS:θ p YO=0:=by
   have:θ (p.1,dj (σ p.2)) YO=0:=j0 (σ p.2)
   rwa[b3 p.2 hD] at this
  ext v;have hv:v=Fin.elim0:=funext fun i=>YO i;have iR:bh p YO-bt p YO=0:=iS
  rw[hv];exact sub_eq_zero.1 iR
 ·
  let bi:b2 I2 ((M×R)×R) (l+1):=a4 I2 IMS cy θ;have⟨hθcsm,hθccl⟩:=ar (by
   simpa only [c8] using g3.pull aD KH c2.contMDiffOn cx :
   ai I2 ((F×R)×R) univ bi 0)
  have j6:ContMDiff I2 I2 ∞ (dF:(M×R)×R->(M×R)×R) :=((b7 I Q5).comp Js).prodMk contMDiff_snd.neg
  have bp:a4 I2 I2 dF bi = -bi:=by
   have hi:cy∘dF=aa∘cy:=by
    ext q:1;exact QB rfl (gJ (q.1.2,q.2))
   ext q v
   rw[<-aP I2 I2 IMS (j6.contMDiffAt.mdifferentiableAt o) (c2.contMDiffAt.mdifferentiableAt o),hi,
    aP I2 IMS IMS (c2.contMDiffAt.mdifferentiableAt o)
    (ad.contMDiffAt.mdifferentiableAt o),
    show a4 IMS IMS aa θ = -θ from funext aF]
   rfl
  obtain⟨fb,ew,hR,dw⟩:=fz hF hθcsm hθccl bp
  let e2:∀ y:S2,y∈ia->S2->R×R:=fun y hy =>(cp y hy).choose_spec.choose
  let liftMap (σ:S2->R×R) (p:M×S2):(M×R)×R:=((p.1,(σ p.2).1),(σ p.2).2)
  have af:∀{U:Set S2} {σ:S2->R×R},
    ContMDiffOn (𝓡 2) (𝓘(R,R).prod 𝓘(R,R)) ∞ σ U →
    ContMDiffOn IMS I2 ∞ (liftMap σ) (univ ×ˢ U):=fun {U _} b3=>by
   have hs:=b3.comp (Jt:ContMDiff IMS (𝓡 2) ∞ QA).contMDiffOn
    fun (q:M×S2) (hq:q∈(univ:Set M) ×ˢ U)=>hq.2
   exact (contMDiff_fst.contMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn hs)).prodMk
    (contMDiff_snd.comp_contMDiffOn hs)
  have d1:∀{U₁ U₂:Set S2} {ac ab:S2->R×R}
    (aH:IsOpen U₁) (ak:IsOpen U₂)
    (bm:ContMDiffOn (𝓡 2) (𝓘(R,R).prod 𝓘(R,R)) ∞ ac U₁)
    (ao:ContMDiffOn (𝓡 2) (𝓘(R,R).prod 𝓘(R,R)) ∞ ab U₂)
    (aJ:∀ y∈U₁,dj (ac y)=y) (aN:∀ y∈U₂,dj (ab y)=y)
    (p:M×S2),p.2∈U₁∩U₂ →
    a4 IMS I2 (liftMap ac) fb p=a4 IMS I2 (liftMap ab) fb p:=by
   intro U₁ U₂ ac ab aH ak bm ao aJ aN p hp
   obtain⟨n,hn1,_⟩:=g9 ((aJ p.2 hp.1).trans (aN p.2 hp.2).symm)
   let d:S2->R:=fun y=>(ac y).1-(ab y).1
   have cc:ContinuousAt d p.2 :=(((contMDiff_fst.comp_contMDiffOn bm).continuousOn.continuousAt
     (aH.mem_nhds hp.1)).sub
     ((contMDiff_fst.comp_contMDiffOn ao).continuousOn.continuousAt
      (ak.mem_nhds hp.2)))
   have iY:d p.2=(n:R)*(2*Q5):=by dsimp only[d];linarith
   have aE:0<2*Real.pi:=by positivity
   have hB:∀ᶠ y in nhds p.2,ac y=((ab y).1+(n:R)*(2*Q5),(ab y).2):=by
    filter_upwards[(aH.inter ak).mem_nhds hp,cc.tendsto (ZP _ aE)] with y hy hdist
    obtain⟨m,j3,j4⟩:=g9 ((aJ y hy.1).trans (aN y hy.2).symm)
    have iX:d y=(m:R)*(2*Q5):=by dsimp only[d];linarith
    change d y∈ZS (d p.2) (2*Q5) at hdist
    rw[ZO,YW,iX,iY,<-sub_mul,abs_mul,JW aE,<-Int.cast_sub] at hdist;have iL : |(m-n:ℤ)| < (1:ℤ):=by
     have:(|(m-n:ℤ)| : R)<1:=by nlinarith
     exact_mod_cast this
    have j5:m=n:=by have⟨_,_⟩:=abs_lt.1 iL;omega
    subst j5;exact QB j3 j4
   let hS:(M×R)×R->(M×R)×R:=fun q =>((q.1.1,q.1.2+(n:R)*(2*Q5)),q.2)
   have iP:ContMDiff I2 I2 ∞ hS :=((b7 I _).comp Js).prodMk Jt
   have ho:liftMap ac =ᶠ[nhds p] hS∘liftMap ab:=by
    filter_upwards[continuous_snd.continuousAt.preimage_mem_nhds hB] with q hq
    dsimp only[liftMap,hS,Z0];rw[hq]
   rw[dB IMS I2 ho fb,aP IMS I2 I2
     (((af ao).contMDiffAt ((isOpen_univ.prod ak).mem_nhds ⟨trivial,hp.2⟩)).mdifferentiableAt
      o)
     (iP.contMDiffAt.mdifferentiableAt o),
    hh I dw n]
  let γ:b2 IMS (M×S2) l:=fun p =>if hp:p.2∈ia then a4 IMS I2 (liftMap (e2 p.2 hp)) fb p else 0
  have hZ:ai IMS (F×E2) Ω0 γ θ:=fun p hp=>by
   have iO:p.2∈ia:=(ae p).1 hp;obtain⟨U,σ,hU,hD,c1,b3,h6⟩:=cp p.2 iO
   have hloc:ai IMS (F×E2) (univ ×ˢ U) γ θ:=by
    refine (((ax aD ew hR).pull ag
     (isOpen_univ.prod hU) (af b3) (mapsTo_univ _ _)).congr ?_ ?_)
    ·intro q hq;have h5:q.2∈ia:=c1 hq.2;have an:=(cp q.2 h5).choose_spec.choose_spec
     simp only[γ,dif_pos h5];exact d1 hU an.1 b3 an.2.2.2.1 h6 an.2.2.2.2 q ⟨hq.2,an.2.1⟩
    ·intro q hq
     rw[<-aP IMS I2 IMS (((af b3).contMDiffAt
       ((isOpen_univ.prod hU).mem_nhds hq)).mdifferentiableAt o)
      (c2.contMDiffAt.mdifferentiableAt o)]
     have hm:cy∘liftMap σ =ᶠ[nhds q] id:=by
      filter_upwards[(isOpen_univ.prod hU).mem_nhds hq] with r hr
      exact QB rfl (h6 r.2 hr.2)
     rw[dB IMS IMS hm θ,cP]
   obtain⟨c,h1,h2,h3,h4⟩:=hloc p ⟨trivial,hD⟩
   exact⟨c,h1,h2.trans fun q hq=>(ae q).2 (c1 hq.2),h3,h4⟩
  let C₁:Set (M×S2):={p | (-1/2:R)≤(p.2:E3) 2}
  let C₂:Set (M×S2):={p | (p.2:E3) 2≤(1/2:R)}
  have al:ContMDiff IMS 𝓘(R,R) ∞ (fun p:M×S2=>(p.2:E3) 2) :=(aY 2).comp Jt
  have hd:IsClosed C₁:=isClosed_le JE al.continuous
  have hg:IsClosed C₂:=isClosed_le al.continuous JE
  have bn:C₁⊆Ωp:=fun p (hp:(-1/2:R)≤(p.2:E3) 2) =>
   ⟨trivial,fun h=>by
    have:(p.2:E3) 2 = -1:=by
     rw[h];simp[cY,bE]
    linarith⟩
  have bo:C₂⊆Ωm:=fun p (hp:(p.2:E3) 2≤(1/2:R)) =>
   ⟨trivial,fun h=>by
    have:(p.2:E3) 2=1:=by
     rw[h];simp[bE]
    linarith⟩
  have h9:∀ p:M×S2,p∈C₁∨p∈C₂:=fun p=>by
   by_cases h:(-1/2:R)≤(p.2:E3) 2
   ·exact Or.inl h
   ·exact Or.inr (show (p.2:E3) 2≤1/2 by linarith)
  let ρ:M×S2->R:=fun p=>Real.smoothTransition ((p.2:E3) 2+1/2)
  have j8:ContMDiff IMS 𝓘(R,R) ∞ ρ :=Real.smoothTransition.contDiff.contMDiff.comp (al.add Jv)
  exact fy ag ah bl hd hg bn bo h9 j8
   (fun p hp=>Real.smoothTransition.zero_of_nonpos (by
    change ¬ (-1/2:R)≤(p.2:E3) 2 at hp;linarith))
   (fun p hp=>Real.smoothTransition.one_of_one_le (by
    change ¬ (p.2:E3) 2≤(1/2:R) at hp;linarith))
   am aI hZ
abbrev a9:KL (E2×E2) (ModelProd E2 E2):=(𝓡 2).prod (𝓡 2)
lemma fi:aO (𝓡 2) E2 S2:=aT
lemma eY:aO (𝓡 2) E2 bb:=aT
lemma bc:aO a9 (E2×E2) (S2×S2) :=fi.prod fi
lemma bR:aO a9 (E2×E2) (bb×bb) :=eY.prod eY
lemma ii{k:ℕ} {β:b2 (𝓡 2) S2 (k+1)} (hβ:QO (𝓡 2) β) (al:QP (𝓡 2) β) (ah:a4 (𝓡 2) (𝓡 2) b8 β=β) :
  ∃ η:b2 (𝓡 2) S2 k,QO (𝓡 2) η∧QR (𝓡 2) η β:=by
 let E0:=EuclideanSpace R (Fin 0);let I0S:=(𝓡 0).prod (𝓡 2);have ag:aO (𝓡 0) E0 E0:=aT
 have ae:aO I0S (E0×E2) (E0×S2):=ag.prod aT;let β':b2 I0S (E0×S2) (k+1):=a4 I0S (𝓡 2) QA β
 have⟨hβ'sm,hβ'cl⟩:=ar (by
  simpa only [c8] using
   (ax aT hβ al).pull ae KH
    contMDiff_snd.contMDiffOn (mapsTo_univ _ _):ai I0S (E0×E2) univ β' 0)
 have d:a4 I0S I0S (Prod.map id b8) β'=β':=by
  have ab:ContMDiff I0S I0S ∞ (Prod.map (id:E0->E0) b8) :=contMDiff_id.prodMap a7.smooth;ext p v
  rw[<-aP I0S I0S (𝓡 2) (ab.contMDiffAt.mdifferentiableAt o)
   (contMDiff_snd.contMDiffAt.mdifferentiableAt o)]
  change a4 I0S (𝓡 2) (b8∘QA) β p v=β' p v
  rw[aP I0S (𝓡 2) (𝓡 2) (contMDiff_snd.contMDiffAt.mdifferentiableAt o)
   (a7.smooth.contMDiffAt.mdifferentiableAt o),ah]
 obtain⟨η',ac,aa⟩:=eX ag hβ'sm hβ'cl d;have hzero:a4 (𝓡 0) I0S (fun z:E0=>(z,bE)) β'=0:=by
  ext z v;have am:v 0=0:=QE (α:=E0) (v 0) 0
  exact (a4 (𝓡 0) I0S (fun w:E0=>(w,bE)) β' z).map_coord_zero 0 am
 rw[hzero,c8,Kl] at aa;let ak:S2->E0×S2:=fun y=>(0,y)
 have af:ContMDiff (𝓡 2) I0S ∞ ak:=contMDiff_const.prodMk Ju
 have hd:ai (𝓡 2) E2 univ (a4 (𝓡 2) I0S ak η') β :=((ax ae ac aa).pull aT KH
   af.contMDiffOn (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun y _ => by
   rw[<-aP (𝓡 2) I0S (𝓡 2) (af.contMDiffAt.mdifferentiableAt o)
    (contMDiff_snd.contMDiffAt.mdifferentiableAt o)]
   exact Jb (cP (𝓡 2) β) y
 exact⟨_,ar hd⟩
lemma fI{k:ℕ} {α:b2 a9 (bb×bb) (k+1)} (en:QO a9 α) (e2:QP a9 α) : QQ a9 α:=by
 let ad:S2×S2->bb×bb:=Prod.map proj proj;have ap:ContMDiff a9 a9 ∞ ad:=dN.prodMap dN
 let d1:S2×S2->S2×S2:=Prod.map b8 id;let d2:S2×S2->S2×S2:=Prod.map id b8
 let ac:S2×S2->S2×S2:=Prod.map b8 b8;have hd1:ContMDiff a9 a9 ∞ d1:=a7.smooth.prodMap Ju
 have hd2:ContMDiff a9 a9 ∞ d2:=contMDiff_id.prodMap a7.smooth
 have aF:ContMDiff a9 a9 ∞ ac :=a7.smooth.prodMap a7.smooth
 let aa:b2 a9 (S2×S2) (k+1):=a4 a9 a9 ad α;have⟨hαtsm,hαtcl⟩:=ar (by
  simpa only [c8] using
    (ax bR en e2).pull bc
     KH ap.contMDiffOn (mapsTo_univ _ _):ai a9 (E2×E2) univ aa 0)
 have ae:∀(g:S2×S2->S2×S2),ContMDiff a9 a9 ∞ g →
    ad∘g=ad->a4 a9 a9 g aa=aa:=fun g hg eg=>by
  ext z v
  rw[<-aP a9 a9 a9 (hg.contMDiffAt.mdifferentiableAt o) (ap.contMDiffAt.mdifferentiableAt o),eg]
 have bg:a4 a9 a9 d1 aa=aa :=ae d1 hd1 (by ext z <;> simp[ad,d1,b8,cE])
 have bh:a4 a9 a9 d2 aa=aa :=ae d2 hd2 (by ext z <;> simp[ad,d2,b8,cE])
 have bj:a4 a9 a9 ac aa=aa :=ae ac aF (by ext z <;> simp[ad,ac,b8,cE])
 obtain⟨eT,bl,cc⟩:=eX (F:=E2) aT hαtsm hαtcl bh;let iN:S2->S2×S2:=fun x=>(x,bE)
 have c2:ContMDiff (𝓡 2) a9 ∞ iN:=contMDiff_id.prodMk Jv;let β:b2 (𝓡 2) S2 (k+1):=a4 (𝓡 2) a9 iN aa
 have⟨hβsm,hβcl⟩:=ar (by
  simpa only [c8] using
    (ax bc hαtsm hαtcl).pull aT
     KH c2.contMDiffOn (mapsTo_univ _ _):ai (𝓡 2) E2 univ β 0)
 have bk:a4 (𝓡 2) (𝓡 2) b8 β=β:=by
  have bt:iN∘b8=d1∘iN:=by ext x:1;rfl
  ext x v
  rw[<-aP (𝓡 2) (𝓡 2) a9 (a7.smooth.contMDiffAt.mdifferentiableAt o)
    (c2.contMDiffAt.mdifferentiableAt o),bt,
    aP (𝓡 2) a9 a9 (c2.contMDiffAt.mdifferentiableAt o)
    (hd1.contMDiffAt.mdifferentiableAt o),bg]
 obtain⟨fb,bm,cr⟩:=ii hβsm hβcl bk;let aE:b2 a9 (S2×S2) k:=eT+a4 a9 (𝓡 2) Qz fb
 have b3:ai a9 (E2×E2) univ aE aa :=((ax bc bl cc).add bc
    KH ((ax aT bm cr).pull
     bc KH contMDiff_fst.contMDiffOn (mapsTo_univ _ _))).congr
    (fun _ _ => rfl) fun _ _ => sub_add_cancel _ _
 let d:b2 a9 (S2×S2) k:=(1/4:R) •((aE+a4 a9 a9 d1 aE)+(a4 a9 a9 d2 aE+a4 a9 a9 ac aE))
 have aH:∀(g:S2×S2->S2×S2),ContMDiff a9 a9 ∞ g →
    a4 a9 a9 g aa=aa->ai a9 (E2×E2) univ (a4 a9 a9 g aE) aa :=
  fun g hg e3=>(b3.pull bc KH hg.contMDiffOn
    (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun z _ => Jb e3 z
 have bi:ai a9 (E2×E2) univ d aa :=((((b3.add bc KH (aH d1 hd1 bg)).add bc
    KH ((aH d2 hd2 bh).add bc KH
     (aH ac aF bj))).const_smul (1/4:R))).congr (fun _ _ => rfl)
    fun z _ => by
     ext v;change (1/4:R)*((aa z v+aa z v)+(aa z v+aa z v))=aa z v;ring
 have aN:∀(a b:S2×S2->S2×S2),ContMDiff a9 a9 ∞ a->ContMDiff a9 a9 ∞ b →
    ∀ z,a4 a9 a9 a (a4 a9 a9 b aE) z=a4 a9 a9 (b∘a) aE z :=
  fun a b ha hb z=>(aP a9 a9 a9 (ha.contMDiffAt.mdifferentiableAt o)
    (hb.contMDiffAt.mdifferentiableAt o) aE).symm
 have dw:d1∘d1=id:=by ext z <;> simp[d1,b8]
 have e1:d2∘d2=id:=by ext z <;> simp[d2,b8]
 have bn:d2∘d1=ac:=by ext z <;> simp[d1,d2,ac,b8]
 have ct:d1∘d2=ac:=by ext z <;> simp[d1,d2,ac,b8]
 have bo:ac∘d1=d2:=by ext z <;> simp[d1,d2,ac,b8]
 have bp:ac∘d2=d1:=by ext z <;> simp[d1,d2,ac,b8]
 have am:a4 a9 a9 d1 d=d:=by
  ext z v
  simp only[d,f6,fs,Qn,Ql,aN d1 d1 hd1 hd1,aN d1 d2 hd1 hd2,aN d1 ac hd1 aF,dw,bn,bo,cP,Zp,Zq,Je]
  ring
 have an:a4 a9 a9 d2 d=d:=by
  ext z v
  simp only[d,f6,fs,Qn,Ql,aN d2 d1 hd2 hd1,aN d2 d2 hd2 hd2,aN d2 ac hd2 aF,ct,e1,bp,cP,Zp,Zq,Je]
  ring
 have aI:a4 a9 a9 ac d=d:=by
  ext z v
  rw[<-bn,aP a9 a9 a9 (hd1.contMDiffAt.mdifferentiableAt o)
    (hd2.contMDiffAt.mdifferentiableAt o),an,am]
 let aD (x y:S2):bb×bb->S2×S2 :=Prod.map (a8 x).symm (a8 y).symm
 have ab:∀ x y:S2,
    IsOpen ((a8 x).target ×ˢ (a8 y).target) :=
  fun x y=>(a8 x).open_target.prod (a8 y).open_target
 have ak:∀ x y:S2,ContMDiffOn a9 a9 ∞ (aD x y)
    ((a8 x).target ×ˢ (a8 y).target) :=
  fun x y=>(c5 x).prodMap
    (c5 y)
 have al:∀ p:bb×bb,p∈(a8 (cj p.1)).target ×ˢ
    (a8 (cj p.2)).target:=fun p =>
  ⟨by simpa only [a8,cl p.1] using
      mem_image_of_mem proj (ZN (x:=cj p.1) Ko),
   by
     simpa only [a8,cl p.2] using
      mem_image_of_mem proj (ZN (x:=cj p.2) Ko)⟩
 let η:b2 a9 (bb×bb) k:=fun p =>a4 a9 a9 (aD (cj p.1) (cj p.2)) d p
 have aG:∀(x₁ ao x₂ af:S2) (p:bb×bb),
    p∈((a8 x₁).target ×ˢ (a8 ao).target) ∩
      ((a8 x₂).target ×ˢ (a8 af).target) →
    a4 a9 a9 (aD x₁ ao) d p=a4 a9 a9 (aD x₂ af) d p:=by
  intro x₁ ao x₂ af p hp
  have h1:=c4 (a8 x₁) (a8 x₂)
    (fun _ _ => rfl) (fun _ _ => rfl) hp.1.1 hp.2.1
  have h2:=c4 (a8 ao) (a8 af)
    (fun _ _ => rfl) (fun _ _ => rfl) hp.1.2 hp.2.2
  have cy:=((ak x₂ af).contMDiffAt
    ((ab x₂ af).mem_nhds hp.2)).mdifferentiableAt o
  have aJ:∀(g:S2×S2->S2×S2),ContMDiff a9 a9 ∞ g →
     a4 a9 a9 g d=d->aD x₁ ao =ᶠ[nhds p] g∘aD x₂ af →
     a4 a9 a9 (aD x₁ ao) d p=a4 a9 a9 (aD x₂ af) d p :=
    fun g hg c1 c0=>by rw[dB a9 a9 c0 d,aP a9 a9 a9 cy (hg.contMDiffAt.mdifferentiableAt o),c1]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine aJ id Ju (cP a9 d) ?_
    filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds h1,
     continuous_snd.continuousAt.preimage_mem_nhds h2] with q hq1 hq2
    exact QB hq1.symm hq2.symm
  · refine aJ d2 hd2 an ?_
    filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds h1,
     continuous_snd.continuousAt.preimage_mem_nhds h2] with q hq1 hq2
    exact QB hq1.symm (QC (neg_eq_iff_eq_neg.1 (Ja QD hq2.symm)))
  · refine aJ d1 hd1 am ?_
    filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds h1,
     continuous_snd.continuousAt.preimage_mem_nhds h2] with q hq1 hq2
    exact QB (QC (neg_eq_iff_eq_neg.1 (Ja QD hq1.symm))) hq2.symm
  · refine aJ ac aF aI ?_
    filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds h1,
     continuous_snd.continuousAt.preimage_mem_nhds h2] with q hq1 hq2
    exact QB (QC (neg_eq_iff_eq_neg.1 (Ja QD hq1.symm)))
     (QC (neg_eq_iff_eq_neg.1 (Ja QD hq2.symm)))
 refine⟨η,ar (F:=E2×E2) fun p _ => ?_⟩;let x:=cj p.1;let y:=cj p.2
 have hloc:ai a9 (E2×E2)
    ((a8 x).target ×ˢ (a8 y).target) η α:=by
  refine ((bi.pull bR (ab x y) (ak x y)
    (mapsTo_univ _ _)).congr ?_ ?_)
  · intro q hq
    exact aG x y (cj q.1) (cj q.2) q ⟨hq,al q⟩
  · intro q hq
    rw[<-aP a9 a9 a9 (((ak x y).contMDiffAt ((ab x y).mem_nhds hq)).mdifferentiableAt o)
     (ap.contMDiffAt.mdifferentiableAt o)]
    have c0:ad∘aD x y =ᶠ[nhds q] id:=by
     filter_upwards[(ab x y).mem_nhds hq] with r hr
     exact QB ((a8 x).right_inv hr.1)
      ((a8 y).right_inv hr.2)
    rw[dB a9 a9 c0 α,cP]
 obtain⟨c,h1,_,h3,h4⟩:=hloc p (al p);exact⟨c,h1,subset_univ _,h3,h4⟩
lemma fJ(k:ℕ):deRhamBetti a9 (bb×bb) (k+1)=0:=by
 apply Nat.eq_zero_of_le_zero;apply Nat.sInf_le
 refine⟨YO,fun i=>YO i,fun c _ => funext fun i=>YO i,fun α aa d => ?_⟩;refine⟨YO,?_⟩
 simpa only [Finset.univ_eq_empty,Finset.sum_empty,Kl] using fI aa d
lemma fK:deRhamBetti a9 (bb×bb) 0=1:=by
 let d:b2 a9 (bb×bb) 0:=fun _ => AlternatingMap.constOfIsEmpty R _ (Fin 0) 1
 have aa:QO a9 d:=fun _ _ => Jv;have k:QP a9 d:=fun V _ p=>by
  change (0:R)=mfderiv a9 𝓘(R,R) (fun _ : bb×bb=>(1:R)) p (V 0 p);rw[mfderiv_const];rfl
 have ae:∀ α:b2 a9 (bb×bb) 0,QO a9 α->QP a9 α →
   ∃ a:R,α=a•d:=by
  intro α af ah;let f:bb×bb->R:=fun p=>α p YO;have aH:IsLocallyConstant f:=by
   rw[IsLocallyConstant.iff_eventually_eq];intro p;obtain⟨c,ak⟩:=bR p
   obtain⟨r,hr,ab⟩:=ZT.1 c.e.open_target (c.e p) (c.e.map_source ak);let g:E2×E2->R:=f∘c.e.symm
   have ao:=bz bR af c.e.open_target c.smooth_inv;have aD:=cZ bR af ah c.e.open_target c.smooth_inv
   have am:g=fun z=>a5 a9 c.e.symm α z Fin.elim0:=funext fun z =>
    Ja (α (c.e.symm z)) (funext fun i=>YO i)
   have ac:∀ z,z∈ZS (c.e p) r->DifferentiableAt R g z:=fun z hz=>by
    rw[am]
    exact ((ao YO).contDiffAt
     (c.e.open_target.mem_nhds (ab hz))).differentiableAt o
   have aG:DifferentiableOn R g (ZS (c.e p) r) :=fun z hz=>(ac z hz).differentiableWithinAt
   have aF:∀ z∈ZS (c.e p) r,fderivWithin R g (ZS (c.e p) r) z=0:=by
    intro z hz;rw[fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz) (ac z hz)]
    refine Zj fun w => ?_;have hw:=Ja (fun A=>A (fun _ => w)) (aD z (ab hz))
    rw[bB c.e.open_target ao (ab hz)] at hw
    have aE:(fun y=>a5 a9 c.e.symm α y
      (fun j:Fin 0=>(fun _ : Fin 1=>w) (YF 0 j)))=g :=
     funext fun y=>Ja (α (c.e.symm y)) (funext fun j=>YO j)
    change ∑ i:Fin 1,(-1:R)^(i:ℕ)*fderiv R _ z w=0 at hw;dsimp only[Function.comp_def] at hw
    rw[YE,YK,J0,Kb,aE] at hw;exact hw
   have hB:IsOpen (c.e.source∩c.e ⁻¹' ZS (c.e p) r) :=
    c.e.continuousOn.isOpen_inter_preimage c.e.open_source ZM
   filter_upwards[hB.mem_nhds ⟨ak,ZN hr⟩] with q hq
   have an:=(convex_ball (c.e p) r).is_const_of_fderivWithin_eq_zero aG aF
    hq.2 (ZN hr)
   simpa only [g,Z0,c.e.left_inv hq.1,c.e.left_inv ak] using an
  let p0:bb×bb:=(proj bE,proj bE);refine⟨f p0,?_⟩;ext p v;have hv:v=Fin.elim0:=funext fun i=>YO i
  rw[hv,show α p YO=f p from rfl,aH.apply_eq_of_isPreconnected isPreconnected_univ
   (mem_univ p) (mem_univ p0)]
  simp[d]
 have ad:(1:ℕ)∈{r:ℕ | ∃ B:Fin r->b2 a9 (bb×bb) 0,
   (∀ i,QO a9 (B i)∧QP a9 (B i)) ∧
   (∀ c:Fin r->R,QQ a9 (∑ i,c i•B i)->c=0) ∧
   (∀ α:b2 a9 (bb×bb) 0,QO a9 α->QP a9 α →
    ∃ c:Fin r->R,QQ a9 (α-∑ i,c i•B i))}:=by
  refine⟨fun _ => d,fun _ => ⟨aa,k⟩,fun c hc => ?_,fun α af ah => ?_⟩
  ·ext i;rw[QE i 0]
   have h0:=Ja (fun A=>A YO)
    (Jb hc ((proj bE,proj bE):bb×bb))
   simpa[YE,d] using h0
  ·obtain⟨a,rfl⟩:=ae α af ah;refine⟨fun _ => a,?_⟩;simp[QQ]
 have ag:(0:ℕ) ∉ {r:ℕ | ∃ B:Fin r->b2 a9 (bb×bb) 0,
   (∀ i,QO a9 (B i)∧QP a9 (B i)) ∧
   (∀ c:Fin r->R,QQ a9 (∑ i,c i•B i)->c=0) ∧
   (∀ α:b2 a9 (bb×bb) 0,QO a9 α->QP a9 α →
    ∃ c:Fin r->R,QQ a9 (α-∑ i,c i•B i))}:=by
  rintro⟨B,_,_,al⟩;obtain⟨c,hc⟩:=al d aa k
  simp only[QQ,Finset.univ_eq_empty,Finset.sum_empty,Kl] at hc
  have h0:=Ja (fun A=>A YO)
   (Jb hc ((proj bE,proj bE):bb×bb))
  simp[d] at h0
 have hle:deRhamBetti a9 (bb×bb) 0≤1:=Nat.sInf_le ad;have hne:deRhamBetti a9 (bb×bb) 0≠0:=fun h=>by
  have hm:=Nat.sInf_mem (⟨1,ad⟩:(∃ r,r ∈ _));change deRhamBetti a9 (bb×bb) 0 ∈ _ at hm
  rw[h] at hm;exact ag hm
 omega
lemma io:0<eulerChar ((𝓡 2).prod (𝓡 2)) (bb×bb) (2+2):=by
 change 0<∑ k∈Finset.range 5,(-1:ℤ)^k*(deRhamBetti a9 (bb×bb) k:ℤ)
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,K7,fK,fJ];norm_num
abbrev E6:Type:=EuclideanSpace R (Fin 6)
private noncomputable instance instNACG63:NormedAddCommGroup (E6→L[R]E6→L[R]E6→L[R]E6) :=
 letI:NormedAddCommGroup (E6→L[R]E6→L[R]E6):=inferInstance
 letI:NormedSpace R (E6→L[R]E6→L[R]E6):=inferInstance
 inferInstance
private noncomputable instance instNS63:NormedSpace R (E6→L[R]E6→L[R]E6→L[R]E6) :=
 letI:NormedAddCommGroup (E6→L[R]E6→L[R]E6):=inferInstance
 letI:NormedSpace R (E6→L[R]E6→L[R]E6):=inferInstance
 inferInstance
def aL:E6→L[R]E3 :=Yn
  {
   toFun z:=(QH 2 (Fin 3->R)).symm fun i=>z ⟨i.1,by omega⟩
   map_add' _ _:=by ext i;rfl
   map_smul' _ _:=by ext i;rfl }
def aC:E6→L[R]E3 :=Yn
  {
   toFun z:=(QH 2 (Fin 3->R)).symm fun i=>z ⟨i.1+3,by omega⟩
   map_add' _ _:=by ext i;rfl
   map_smul' _ _:=by ext i;rfl }
def e8:E3→L[R]E6 :=Yn
  {
   toFun a:=WithLp.toLp 2 fun j:Fin 6=>if h:j.1<3 then a.ofLp ⟨j.1,h⟩ else 0
   map_add' x y:=by ext j;by_cases h:j.1<3 <;> simp[h]
   map_smul' r x:=by ext j;by_cases h:j.1<3 <;> simp[h] }
def dV:E3→L[R]E6 :=Yn
  {
   toFun b:=WithLp.toLp 2 fun j:Fin 6 =>if h:j.1<3 then 0 else b.ofLp ⟨j.1-3,by omega⟩
   map_add' x y:=by ext j;by_cases h:j.1<3 <;> simp[h]
   map_smul' r x:=by ext j;by_cases h:j.1<3 <;> simp[h] }
def gI(a b:E3):E6:=e8 a+dV b
lemma eo(a:E3):aL (e8 a)=a:=by ext i;exact dif_pos i.2
lemma ep(b:E3):aL (dV b)=0:=by ext i;exact dif_pos i.2
lemma er(a:E3):aC (e8 a)=0:=by
 ext i;fin_cases i <;> simp[aC,e8]
lemma es(b:E3):aC (dV b)=b:=by
 ext i;fin_cases i <;> simp[aC,dV]
lemma bs(a b:E3):aL (gI a b)=a:=by simp only[gI,map_add,eo,ep,K5]
lemma bu(a b:E3):aC (gI a b)=b:=by simp only[gI,map_add,er,es,K7]
lemma ib(z:E6):gI (aL z) (aC z)=z:=by
 ext j;fin_cases j <;> simp[gI,aL,aC,e8,dV]
lemma eM{z w:E6} (h1:aL z=aL w) (h2:aC z=aC w):z=w:=by rw[<-ib z,<-ib w,h1,h2]
lemma iq(z w:E6):⟪z,w⟫ = ⟪aL z,aL w⟫ + ⟪aC z,aC w⟫:=by
 simp only[Qk,RCLike.inner_apply,conj_trivial,Fin.sum_univ_six,YC]
 change _ = (w.ofLp 0*z.ofLp 0+w.ofLp 1*z.ofLp 1+w.ofLp 2*z.ofLp 2) +
  (w.ofLp 3*z.ofLp 3+w.ofLp 4*z.ofLp 4+w.ofLp 5*z.ofLp 5);ring
lemma d8(z:E6):‖z‖^2=‖aL z‖^2+‖aC z‖^2:=by rw[<-Jg,iq,Jg,Jg]
lemma ga(z:E6):‖aL z‖≤‖z‖:=by
 rw[<-JV (JZ (aL z)),<-JV (JZ z),<-sq_le_sq];linarith[d8 z,JU ‖aC z‖]
lemma gb(z:E6):‖aC z‖≤‖z‖:=by
 rw[<-JV (JZ (aC z)),<-JV (JZ z),<-sq_le_sq];linarith[d8 z,JU ‖aL z‖]
lemma iC(a b:E3) : -gI a b=gI (-a) (-b):=by
 apply eM <;> simp[bs,bu]
lemma iD(d k a₂ b₂:E3):gI (d+a₂) (k+b₂)=gI d k+gI a₂ b₂:=by
 apply eM <;> simp[bs,bu]
lemma ir(r:R) (a b:E3):gI (r•a) (r•b)=r•gI a b:=by
 apply eM <;> simp[bs,bu]
def eP:(E6→L[R]R)→L[R]E6 :=
 let e:=stdOrthonormalBasis R E6
 ∑ i,(ContinuousLinearMap.apply R R (e i)).smulRight (e i)
lemma cB(f:E6→L[R]R) (η:E6):⟪eP f,η⟫ = f η:=by
 let e:=stdOrthonormalBasis R E6
 have d:eP f=∑ i,f (e i)•e i:=by simp only[eP,e,sum_apply,Zf,ContinuousLinearMap.apply_apply]
 rw[d]
 conv_rhs=>rw[<-e.sum_repr' η]
 simp only[sum_inner,Jm,map_sum,map_smul,Jc,Jd,Je];exact Zw rfl fun i _ => Kc _ _
def gq:(E6→L[R]E6→L[R]R)→L[R](E6→L[R]E6) :=(Zh R E6 (E6→L[R]R) E6) eP
lemma ij(B:E6→L[R]E6→L[R]R) (ξ η:E6):⟪gq B ξ,η⟫ = B ξ η :=cB (B ξ) η
def aW:S2×S2->bb×bb:=Prod.map proj proj
def bJ:S2×S2->S2×S2:=Prod.map b8 b8
lemma dU{E₁ H₁ M₁ N₁ E₂ H₂ M₂ N₂:Type*}
  [NormedAddCommGroup E₁][NormedSpace R E₁][TopologicalSpace H₁]
  {I₁:KL E₁ H₁}
  [TopologicalSpace M₁][ChartedSpace H₁ M₁][IsManifold I₁ ∞ M₁]
  [TopologicalSpace N₁][ChartedSpace H₁ N₁][IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup E₂][NormedSpace R E₂][TopologicalSpace H₂]
  {I₂:KL E₂ H₂}
  [TopologicalSpace M₂][ChartedSpace H₂ M₂][IsManifold I₂ ∞ M₂]
  [TopologicalSpace N₂][ChartedSpace H₂ N₂][IsManifold I₂ ∞ N₂]
  {p₁:M₁->N₁} {p₂:M₂->N₂}
  (d:aK I₁ p₁) (k:aK I₂ p₂) :
  aK (I₁.prod I₂) (Prod.map p₁ p₂) where
 smooth:=d.smooth.prodMap k.smooth
 surj:=d.surj.prodMap k.surj
 local_inv:=fun ⟨x₁,x₂⟩=>by
  obtain⟨ae,hx₁,aa,ac⟩:=d.local_inv x₁;obtain⟨af,hx₂,ab,ad⟩:=k.local_inv x₂
  exact⟨ae.prod af,⟨hx₁,hx₂⟩,fun q hq=>QB (aa q.1 hq.1) (ab q.2 hq.2),
   ac.prodMap ad⟩
lemma a1:aK a9 aW :=dU a0 a0
lemma ba:aK a9 bJ :=dU a7 a7
def J(p:S2×S2):E6:=gI (p.1:E3) (p.2:E3)
lemma cd(p:S2×S2):J (bJ p) = -J p:=(iC _ _).symm
lemma df(p:S2×S2):‖aL (J p)‖=1:=by simp[J,bs]
lemma dg(p:S2×S2):‖aC (J p)‖=1:=by simp[J,bu]
lemma ay:ContMDiff a9 𝓘(R,E6) ∞ J :=
 (e8.contDiff.contMDiff.comp ((Jw:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ QD).comp Js)).add
  (dV.contDiff.contMDiff.comp ((Jw:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ QD).comp Jt))
def W6:Set E6:={z:E6 | aL z≠0∧aC z≠0}
lemma aR:IsOpen W6 :=(isOpen_ne.preimage aL.continuous).inter (isOpen_ne.preimage aC.continuous)
lemma aQ(p:S2×S2):J p∈W6:=by simp[W6,J,bs,bu,d7]
lemma iy{z:E6} (hz:z∈W6) : -z∈W6 :=
 ⟨by simp[hz.1],by simp[hz.2]⟩
def a2(z:E6):S2×S2:=(bY (aL z),bY (aC z))
lemma bH(p:S2×S2):a2 (J p)=p:=by simp[a2,J,bs,bu,dJ]
lemma et{z:E6} (hz:z∈W6):a2 (-z)=bJ (a2 z):=by simp[a2,bJ,b8,fD hz.1,fD hz.2]
lemma c7:ContMDiffOn 𝓘(R,E6) a9 ∞ a2 W6 :=
 (cm.comp aL.contDiff.contMDiff.contMDiffOn fun _ hz=>hz.1).prodMk
  (cm.comp aC.contDiff.contMDiff.contMDiffOn fun _ hz=>hz.2)
lemma aM:KO (J∘a2) W6:=by
 exact contMDiffOn_iff_contDiffOn.1 (ay.comp_contMDiffOn c7)
lemma eZ{y:E3} (hy:y≠0) (v:E3) : fderiv R (fun w:E3=>(bY w:E3)) y v = ‖y‖⁻¹ • bK (bY y:E3) v:=by
 have ac:(fun w:E3=>(bY w:E3)) =ᶠ[nhds y] fun w=>‖w‖⁻¹ • w:=by
  filter_upwards[isOpen_ne.mem_nhds hy] with w hw
  simp[bY,hw]
 rw[ac.fderiv_eq];have hn:HasFDerivAt (fun w:E3=>‖w‖) ((innerSL R y).smulRight ‖y‖⁻¹) y:=by
  have ad:0<‖y‖^2:=sq_pos_of_pos (norm_pos_iff.2 hy)
  have d:HasFDerivAt (fun w:E3=>⟪w,w⟫) ((2:R)•innerSL R y) y :=
   ((JN y).inner R (JN y)).congr_fderiv (by
    ext u;simp[two_smul,real_inner_comm u y])
  have hsq':⟪y,y⟫ ≠ 0:=by rw[Jg];exact Ku ad
  have h2:=HasFDerivAt.sqrt d hsq';refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w=>by
   dsimp only;rw[Jg,Real.sqrt_sq (JZ w)])).congr_fderiv ?_
  ext u;simp only[Zf,smul_apply,innerSL_apply_apply,Je,Jg,Real.sqrt_sq (JZ y)]
  have ab:‖y‖≠0:=norm_ne_zero_iff.2 hy;field_simp
 have aa:HasFDerivAt (fun w:E3=>‖w‖⁻¹)
   (-((‖y‖^2)⁻¹ • ((innerSL R y).smulRight ‖y‖⁻¹))) y:=by
  have h:=(hasDerivAt_inv (norm_ne_zero_iff.2 hy)).comp_hasFDerivAt y hn
  exact h.congr_fderiv (by ext u;simp[smul_eq_mul])
 have k:HasFDerivAt (fun w:E3=>‖w‖⁻¹ • w) _ y:=aa.smul (JN y);rw[k.fderiv]
 simp only[add_apply,smul_apply,Z8,neg_apply,Zf,innerSL_apply_apply,Je,bK,bY,dif_neg hy,Jn,Jf y v]
 have ab:‖y‖≠0:=norm_ne_zero_iff.2 hy;ext i;simp only[Qi,PiLp.sub_apply,Qj,Je];field_simp[ab];ring
def eQ(u:E3):E3→L[R]E3 :=Zi R E3-(innerSL R u).smulRight u
lemma gQ(u v:E3):eQ u v=bK u v:=by simp[eQ,bK,real_inner_comm u v]
lemma ez:ContDiff R ∞ eQ:=by
 refine contDiff_const.sub ?_
 let B:E3→L[R](E3→L[R]R)→L[R](E3→L[R]E3) :=LinearMap.mkContinuous₂
   {
    toFun u :=
     {
      toFun f:=f.smulRight u
      map_add' f₁ f₂:=by ext v;simp[add_smul]
      map_smul' r f:=by ext v;simp[mul_smul] }
    map_add' u₁ u₂:=by ext f v;simp[smul_add]
    map_smul' r u:=by ext f v;simp[smul_comm r] }
   1 (fun u f=>Zb _
    (by positivity) fun v=>by
     simp only[LinearMap.coe_mk,AddHom.coe_mk,Zf,K1,YV,Kb]
     calc
      |f v| * ‖u‖≤(‖f‖*‖v‖)*‖u‖ :=
       JR (f.le_opNorm v) (JZ u)
      _ = ‖u‖*‖f‖*‖v‖:=by ring)
 exact B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk (innerSL R).contDiff)
def aZ(z:E6):E6→L[R]E6 :=e8.comp ((eQ (bY (aL z):E3)).comp aL) +
 dV.comp ((eQ (bY (aC z):E3)).comp aC)
lemma cL(z ξ:E6) : aZ z ξ=gI (bK (bY (aL z):E3) (aL ξ)) (bK (bY (aC z):E3) (aC ξ)):=by
 simp[aZ,gI,gQ]
lemma cO:KO aZ W6:=by
 have hu1:KO (fun z:E6=>(bY (aL z):E3)) W6 :=
  aL.contDiff.comp_contDiffOn aM |>.congr fun z _ => by simp[J,a2,bs]
 have hu2:KO (fun z:E6=>(bY (aC z):E3)) W6 :=
  aC.contDiff.comp_contDiffOn aM |>.congr fun z _ => by simp[J,a2,bu]
 let L1:(E3→L[R]E3)→L[R](E6→L[R]E6) :=(Zh R E6 E3 E6 e8).comp
   ((Zh R E6 E3 E3).flip aL)
 let L2:(E3→L[R]E3)→L[R](E6→L[R]E6) :=(Zh R E6 E3 E6 dV).comp
   ((Zh R E6 E3 E3).flip aC)
 exact (L1.contDiff.comp_contDiffOn (ez.comp_contDiffOn hu1)).add
  (L2.contDiff.comp_contDiffOn (ez.comp_contDiffOn hu2))
lemma fG{z:E6} (hz:z∈W6):aZ (-z)=aZ z:=Zj fun ξ=>by
 apply eM <;>
  simp[cL,bs,bu,fD hz.1,fD hz.2,bK]
lemma f5(z ξ:E6):aZ z (aZ z ξ)=aZ z ξ:=by
 apply eM <;>
  simp[cL,bs,bu,bK,inner_sub_left,inner_smul_left]
lemma eJ(z:E6):aZ (J (a2 z))=aZ z:=by
 ext ξ;simp[cL,J,a2,bs,bu,dJ]
def aX(p:S2×S2) (ξ:E6):Prop :=⟪aL ξ,(p.1:E3)⟫ = 0∧⟪aC ξ,(p.2:E3)⟫ = 0
lemma fS(p:S2×S2) (ξ:E6):aX p (aZ (J p) ξ):=by simp[aX,cL,J,bs,bu,dJ,bK,Jk,Jm]
lemma aU{p:S2×S2} {ξ:E6}:aZ (J p) ξ=ξ↔aX p ξ:=by
 refine⟨fun h=>h▸fS p ξ,fun ⟨h1,h2⟩ => ?_⟩;apply eM <;> simp[cL,J,bs,bu,dJ,bK,h1,h2]
lemma fj{p:S2×S2} {ξ:E6}:aX (bJ p) ξ↔aX p ξ:=by simp[aX,bJ,b8]
lemma f0{z:E6} (hz:z∈W6) (ξ:E6) : fderiv R (J∘a2) z ξ = gI (‖aL z‖⁻¹ • bK (bY (aL z):E3) (aL ξ))
    (‖aC z‖⁻¹ • bK (bY (aC z):E3) (aC ξ)):=by
 have h1:DifferentiableAt R (fun w:E3=>(bY w:E3)) (aL z) :=
  ((Jw:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ QD).contMDiffAt.comp (aL z)
   (cm.contMDiffAt (isOpen_ne.mem_nhds hz.1))).mdifferentiableAt
   o |>.differentiableAt
 have h2:DifferentiableAt R (fun w:E3=>(bY w:E3)) (aC z) :=
  ((Jw:ContMDiff (𝓡 2) 𝓘(R,E3) ∞ QD).contMDiffAt.comp (aC z)
   (cm.contMDiffAt (isOpen_ne.mem_nhds hz.2))).mdifferentiableAt
   o |>.differentiableAt
 have k:=e8.hasFDerivAt.comp z (h1.hasFDerivAt.comp z aL.hasFDerivAt)
 have aa:=dV.hasFDerivAt.comp z (h2.hasFDerivAt.comp z aC.hasFDerivAt)
 have d:HasFDerivAt (fun w:E6=>e8 (bY (aL w):E3)+dV (bY (aC w):E3)) _ z :=k.add aa
 change fderiv R (fun w:E6=>e8 (bY (aL w):E3)+dV (bY (aC w):E3)) z ξ = _;rw[d.fderiv]
 simp only[add_apply,Z5,eZ hz.1,eZ hz.2,gI]
lemma bS(p:S2×S2) (ξ:E6) : fderiv R (J∘a2) (J p) ξ=aZ (J p) ξ:=by
 rw[f0 (aQ p),cL,df,dg,inv_one,Kg,Kg]
def a6(p:S2×S2):KK a9 p→L[R]E6:=mfderiv a9 𝓘(R,E6) J p
def ev{p q:S2×S2} (h:p=q):KK a9 p→L[R]KK a9 q :=
 h▸Zi R (KK a9 p)
def b4(p:S2×S2):E6→L[R]KK a9 p :=(ev (bH p)).comp
  ((mfderiv 𝓘(R,E6) a9 a2 (J p)).comp (aZ (J p)))
lemma cn(p:S2×S2) (ξ:E6) : a6 p (b4 p ξ)=aZ (J p) ξ:=by
 have k:MDifferentiableAt 𝓘(R,E6) a9 a2 (J p) :=
  (c7.contMDiffAt (aR.mem_nhds (aQ p))).mdifferentiableAt
   o
 have d:mfderiv 𝓘(R,E6) 𝓘(R,E6) (J∘a2) (J p) =(mfderiv a9 𝓘(R,E6) J (a2 (J p))).comp
    (mfderiv 𝓘(R,E6) a9 a2 (J p)) :=
  J6 (J p) (ay.contMDiffAt.mdifferentiableAt o) k
 have aa:mfderiv 𝓘(R,E6) 𝓘(R,E6) (J∘a2) (J p) (aZ (J p) ξ) =
   aZ (J p) ξ:=by
  rw[J7];exact (bS p _).trans (f5 _ _)
 have h1:mfderiv a9 𝓘(R,E6) J (a2 (J p))
   (mfderiv 𝓘(R,E6) a9 a2 (J p) (aZ (J p) ξ))=aZ (J p) ξ :=
  ((Ja (fun L=>L (aZ (J p) ξ)) d).symm).trans aa
 have ab:∀(q:S2×S2) (hq:q=p) (w:KK a9 q),
   a6 p (ev hq w)=mfderiv a9 𝓘(R,E6) J q w:=by
  rintro _ rfl _;rfl
 exact (ab (a2 (J p)) (bH p) _).trans h1
lemma cC(p:S2×S2) (u:KK a9 p):aX p (a6 p u):=by
 have k:MDifferentiableAt 𝓘(R,E6) 𝓘(R,E6) (J∘a2) (J p) :=
  (ay.contMDiffAt.mdifferentiableAt o).comp (J p)
   ((c7.contMDiffAt (aR.mem_nhds (aQ p))).mdifferentiableAt
    o)
 have d:=Ja (fun L=>L u) (J6 p k
  (ay.contMDiffAt.mdifferentiableAt o))
 have heq:(J∘a2)∘J=J:=funext fun q=>by simp[bH]
 rw[heq] at d;change a6 p u=mfderiv 𝓘(R,E6) 𝓘(R,E6) (J∘a2) (J p) (a6 p u) at d;rw[J7] at d
 exact aU.1 ((bS p (a6 p u)).symm.trans d.symm)
lemma b9(p:S2×S2) (u:KK a9 p) : b4 p (a6 p u)=u:=by
 have hd:MDifferentiableAt 𝓘(R,E6) a9 a2 (J p) :=
  (c7.contMDiffAt (aR.mem_nhds (aQ p))).mdifferentiableAt
   o
 have hc:=Ja (fun L=>L u) (J6 p hd
  (ay.contMDiffAt.mdifferentiableAt o))
 have aa:aZ (J p) (a6 p u)=a6 p u :=aU.2 (cC p u)
 change ev (bH p)
  (mfderiv 𝓘(R,E6) a9 a2 (J p) (aZ (J p) (a6 p u)))=u
 rw[aa]
 change ev (bH p)
  ((mfderiv 𝓘(R,E6) a9 a2 (J p)).comp (mfderiv a9 𝓘(R,E6) J p) u)=u
 rw[<-hc];have k:a2∘J=id:=funext bH
 have d:∀(f:S2×S2->S2×S2) (h:f=id),
   ev (Jb h p) (mfderiv a9 a9 f p u)=u:=by
  rintro _ rfl;simp[ev]
 exact d (a2∘J) k
lemma dP(p:S2×S2):Injective (a6 p) :=LeftInverse.injective (b9 p)
lemma b0{V:∀ p:S2×S2,KK a9 p} (hV:QL a9 V) : ContMDiff a9 𝓘(R,E6) ∞ (fun p=>a6 p (V p)) :=
 bQ ay hV
lemma ce{v:S2×S2->E6} (hv:ContMDiff a9 𝓘(R,E6) ∞ v) : QL a9 (fun p=>b4 p (v p)):=by
 intro p
 have k:ContMDiffAt a9 𝓘(R,E6).tangent ∞
   (fun q:S2×S2 =>
    (⟨J q,aZ (J q) (v q)⟩:TangentBundle 𝓘(R,E6) E6)) p:=by
  rw[Q9];refine⟨ay.contMDiffAt,?_⟩
  have aa:ContMDiffAt a9 𝓘(R,E6→L[R]E6) ∞ (aZ∘J) p :=(cO.contDiffAt
    (aR.mem_nhds (aQ p))).contMDiffAt.comp p ay.contMDiffAt
  simpa[Qa] using aa.clm_apply hv.contMDiffAt
 have ab:ContMDiffAt 𝓘(R,E6).tangent a9.tangent ∞ (tangentMap 𝓘(R,E6) a9 a2)
   ⟨J p,aZ (J p) (v p)⟩ :=
  br c7 aR (aQ p) _
 refine (ab.comp p k).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
 dsimp only[Z0,tangentMap,b4,Z5]
 have d:∀{r:S2×S2} (hr:r=q) (w:KK a9 r),
   (⟨r,w⟩:TangentBundle a9 (S2×S2))=⟨q,ev hr w⟩:=by
  rintro _ rfl _;rfl
 exact (d (bH q)
  (mfderiv 𝓘(R,E6) a9 a2 (J q) (aZ (J q) (v q)))).symm
lemma hT(p:S2×S2) (u:KK a9 p) : a6 (bJ p) (ba.dEquiv p u) = -a6 p u:=by
 dsimp only[a6];rw[ba.dEquiv_apply]
 refine (Ja (fun L=>L u) (J6 p
  (ay.contMDiffAt.mdifferentiableAt o)
  (ba.smooth.contMDiffAt.mdifferentiableAt o))).symm.trans ?_
 have heq:J∘bJ=(fun z:E6 => -z)∘J:=funext cd;rw[heq]
 have d:HasMFDerivAt 𝓘(R,E6) 𝓘(R,E6) (fun z:E6 => -z) (J p) (-Zi R E6) :=
  (JN (J p)).neg.hasMFDerivAt
 refine (Ja (fun L=>L u) (J6 p d.mdifferentiableAt
  (ay.contMDiffAt.mdifferentiableAt o))).trans ?_
 dsimp only[Z5];rw[d.mfderiv];rfl
lemma fk(p:S2×S2) (ξ:E6) : b4 (bJ p) ξ=ba.dEquiv p (b4 p (-ξ)):=by
 apply dP (bJ p);rw[cn,hT,cn,cd,fG (aQ p),map_neg,Km]
lemma ee{U V:∀ p:S2×S2,KK a9 p} (hU:QL a9 U) (hV:QL a9 V) (p:S2×S2) : a6 p (Ya a9 U V p) =
   ch a9 (fun q=>a6 q (V q)) p (U p) -
   ch a9 (fun q=>a6 q (U q)) p (V p) :=
 cV bc hU hV ay p
lemma ef{E H M:Type*} [NormedAddCommGroup E][NormedSpace R E][TopologicalSpace H] (I:KL E H)
  [TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
  {g:QK I M}
  {d:(∀ x:M,KK I x)->(∀ x:M,KK I x) →
   (∀ x:M,KK I x)}
  (ae:QM I g d)
  {X Y Z:∀ x:M,KK I x}
  (hX:QL I X) (hY:QL I Y) (hZ:QL I Z)
  (x:M) :
  2*g.inner x (d X Y x) (Z x) =QT I X (fun y=>g.inner y (Y y) (Z y)) x +
   QT I Y (fun y=>g.inner y (Z y) (X y)) x -
   QT I Z (fun y=>g.inner y (X y) (Y y)) x -
   g.inner x (Y x) (Ya I X Z x) -
   g.inner x (Z x) (Ya I Y X x) +
   g.inner x (X x) (Ya I Z Y x):=by
 rcases ae with ⟨_,_,_,_,_,aa,k⟩;have h1:=k X Y Z hX hY hZ x;have h2:=k Y Z X hY hZ hX x
 have h3:=k Z X Y hZ hX hY x
 have e1:g.inner x (Y x) (d X Z x) =
   g.inner x (d Z X x) (Y x)+g.inner x (Y x) (Ya I X Z x):=by
  have t1:d X Z x=d Z X x+Ya I X Z x:=by
   rw[<-aa X Z hX hZ x];abel
  rw[t1,map_add,g.symm x (Y x) (d Z X x)]
 have e2:g.inner x (Z x) (d Y X x) =
   g.inner x (d X Y x) (Z x)+g.inner x (Z x) (Ya I Y X x):=by
  have t2:d Y X x=d X Y x+Ya I Y X x:=by
   rw[<-aa Y X hY hX x];abel
  rw[t2,map_add,g.symm x (Z x) (d X Y x)]
 have e3:g.inner x (X x) (d Z Y x) =
   g.inner x (d Y Z x) (X x)+g.inner x (X x) (Ya I Z Y x):=by
  have t3:d Z Y x=d Y Z x+Ya I Z Y x:=by
   rw[<-aa Z Y hZ hY x];abel
  rw[t3,map_add,g.symm x (X x) (d Y Z x)]
 linarith[g.symm x (X x) (d Y Z x),g.symm x (Y x) (d Z X x),g.symm x (Z x) (d X Y x)]
def f4(L:E6→L[R]E6):E6→L[R]E6 :=
 let b:=Qf R E6;let M:=Yq b b L.toLinearMap
 Yn (Matrix.toLin b b (M.det⁻¹ • M.adjugate))
lemma gk{L:E6→L[R]E6} (k:Injective L) : L.comp (f4 L)=Zi R E6:=by
 let b:=Qf R E6;let M:=Yq b b L.toLinearMap;have d:M.det≠0:=by
  rw[Yr b L.toLinearMap]
  exact ((Yu L.toLinearMap).2
   (Yt.2 k)).map Yv |>.ne_zero
 refine Zj fun v => ?_;change L.toLinearMap ((Matrix.toLin b b (M.det⁻¹ • M.adjugate)) v)=v
 rw[<-LinearMap.comp_apply]
 conv_lhs=>rw[<-Matrix.toLin_toMatrix b b L.toLinearMap]
 rw[<-Matrix.toLin_mul];change (Matrix.toLin b b (M*(M.det⁻¹ • M.adjugate))) v=v
 rw[Matrix.mul_smul,Matrix.mul_adjugate,Kj,J5 d,Kg,Matrix.toLin_one,LinearMap.id_apply]
lemma fZ{A:E6->E6→L[R]E6} {U:Set E6} (hA:KO A U) (ag:∀ z∈U,Injective (A z)) :
  KO (fun z=>f4 (A z)) U:=by
 let b:=Qf R E6;let n:=Qg R E6
 let cr:Fin n->E6→L[R]R:=fun i =>Yn
   ((Finsupp.lapply i:(Fin n →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
 let M:E6->Matrix (Fin n) (Fin n) R:=fun z=>Yq b b (A z).toLinearMap
 have k:∀ i j:Fin n,KO (fun z=>M z i j) U:=fun i j =>
  (cr i).contDiff.comp_contDiffOn (hA.clm_apply Jz)
 have ad:∀(S:Finset (Equiv.Perm (Fin n))) (f:Equiv.Perm (Fin n)->E6->R),
   (∀ σ∈S,KO (f σ) U)->KO (fun z=>∑ σ∈S,f σ z) U :=
  fun S f hf=>Qv hf
 have aa:∀{ι:Type} (s:Finset ι) (f:ι->E6->R),
   (∀ i∈s,KO (f i) U)->KO (fun z => ∏ i∈s,f i z) U:=by
  intro ι s f hf;have heq:(fun z => ∏ i∈s,f i z) = ∏ i∈s,f i:=by ext z;simp[Finset.prod_apply]
  rw[heq]
  exact Finset.prod_induction f (fun g=>KO g U) (fun _ _ h1 h2=>h1.mul h2)
   (Jz (c:=(1:R))) hf
 have d:∀(N:E6->Matrix (Fin n) (Fin n) R),
   (∀ i j,KO (fun z=>N z i j) U) →
   KO (fun z=>(N z).det) U:=fun N hN=>by
  simp_rw[Matrix.det_apply']
  exact ad ZI _ fun σ _ =>contDiffOn_const.mul (aa ZI _ fun i _ => hN (σ i) i)
 have af:KO (fun z=>(M z).det) U:=d M k
 have ac:∀ z∈U,(M z).det≠0:=fun z hz =>
  by
    rw[Yr b (A z).toLinearMap]
    exact ((Yu (A z).toLinearMap).2
      (Yt.2 (ag z hz))).map Yv |>.ne_zero
 have ae:∀ i j:Fin n,KO (fun z=>(M z).adjugate i j) U:=fun i j=>by
  simp_rw[Matrix.adjugate_apply];refine d _ fun r s => ?_;by_cases hr:r=j
  ·subst hr;simp only[Matrix.updateRow_self];exact Jz
  ·simp only[Matrix.updateRow_ne hr];exact k r s
 let Eij:Fin n->Fin n->E6→L[R]E6:=fun i j=>(cr j).smulRight (b i)
 have ab:∀ z,f4 (A z) =
   ∑ i:Fin n,∑ j:Fin n,((M z).det⁻¹ * (M z).adjugate i j)•Eij i j:=fun z=>Zj fun v=>by
  simp only[f4,FunLike.coe_sum,ZD,smul_apply,Eij,Zf]
  conv_lhs=>rw[<-b.sum_repr v]
  simp only[map_sum,map_smul];rw[ZH];refine Zw rfl fun j _ => ?_
  have ah:(M z).det⁻¹ • (Matrix.toLin b b (M z).adjugate) (b j) =
     ∑ i:Fin n,((M z).det⁻¹ * (M z).adjugate i j)•b i:=by
   rw[Matrix.toLin_self,ZF];exact Zw rfl fun i _ => Kj _ _ _
  change (b.repr v j)•((M z).det⁻¹ • (Matrix.toLin b b (M z).adjugate) (b j)) = _
  rw[ah,ZF];refine Zw rfl fun i _ => ?_;rw[Kj,Kj,Kc];rfl
 simp_rw[ab];exact Qv fun i _ => Qv fun j _ =>((af.inv ac).mul (ae i j)).smul Jz
def av(G:QK a9 (bb×bb)) : QK a9 (S2×S2) where
 inner p :=(G.inner (aW p)).compl₁₂
   (a1.dEquiv p).toLinearMap
   (a1.dEquiv p).toLinearMap
 symm p u v:=G.symm (aW p) _ _
 pos p u hu:=G.pos (aW p) _ fun h =>hu ((a1.dEquiv p).injective (by simpa using h))
 smooth V W hV hW:=by
  intro p;obtain⟨e,hp,al,hes⟩:=a1.local_inv p;obtain⟨c0,ad⟩:=bR (aW p)
  let c:=c0.restrOpen e.open_target;have hq:aW p∈c.e.source:=⟨ad,al p hp▸e.map_source hp⟩
  obtain⟨r,hr,_,ab⟩:=c.exists_bumpVF hq;let b:=Qf R (E2×E2)
  let cr:Fin (Qg R (E2×E2))->(E2×E2)→L[R]R:=fun i =>Yn
    ((Finsupp.lapply i:(Fin _ →₀ R) →ₗ[R] R).comp b.repr.toLinearMap)
  choose X hXsm hXeq using fun i=>ab (b i)
  let U:Set (S2×S2):=e.source∩aW ⁻¹' (c.e.source∩c.e ⁻¹' ZS (c.e (aW p)) r)
  have hU:IsOpen U:=e.open_source.inter
   ((c.e.continuousOn.isOpen_inter_preimage c.e.open_source ZM).preimage
    a1.smooth.continuous)
  have ac:p∈U:=⟨hp,hq,ZN hr⟩
  let d (A:∀ y:S2×S2,KK a9 y) (i) (y:S2×S2):R :=cr i (mfderiv a9 𝓘(R,E2×E2) (c.e∘aW) y (A y))
  have k:∀{A} (hA:QL a9 A) (i),
    ContMDiffAt a9 𝓘(R,R) ∞ (d A i) p:=fun {A} hA i=>by
   have ah:ContMDiffOn a9 𝓘(R,E2×E2) ∞ (c.e∘aW) U :=
    c.smooth_to.comp a1.smooth.contMDiffOn fun _ hy=>hy.2.1
   have am:=br ah hU ac (A p)
   exact (cr i).contDiff.contMDiff.contMDiffAt.comp p
    (cf.contMDiffAt.comp p (am.comp p (hA p)))
  have ae:ContMDiffAt a9 𝓘(R,R) ∞
    (fun y=>∑ i,∑ j,d V i y*d W j y *G.inner (aW y) (X i (aW y)) (X j (aW y))) p :=
   ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>(contDiff_mul.contDiffAt.contMDiffAt.comp p
     ((contDiff_mul.contDiffAt.contMDiffAt.comp p
      ((k hV i).prodMk_space (k hW j))).prodMk_space
      ((G.smooth (X i) (X j) (hXsm i) (hXsm j)).contMDiffAt.comp p
       a1.smooth.contMDiffAt)))
  refine ae.congr_of_eventuallyEq ?_;filter_upwards[hU.mem_nhds ac] with y hy
  have aa:∀ u:KK a9 y,
    a1.dEquiv y u =
     ∑ i,cr i (mfderiv a9 𝓘(R,E2×E2) (c.e∘aW) y u)•X i (aW y):=fun u=>by
   have ak:mfderiv a9 𝓘(R,E2×E2) (c.e∘aW) y u =
     mfderiv a9 𝓘(R,E2×E2) c.e (aW y) (a1.dEquiv y u):=by
    rw[a1.dEquiv_apply]
    exact Ja (fun L=>L u) (J6 y
     ((c.contMDiffAt_to hy.2.1).mdifferentiableAt o)
     (a1.smooth.contMDiffAt.mdifferentiableAt o))
   have ag:∀ i,X i (aW y) =
     mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e (aW y)) (b i):=fun i=>by
    have h1:=hXeq i (c.e (aW y)) hy.2.2;rwa[c.e.left_inv hy.2.1] at h1
   symm
   have hs1:(∑ i,cr i (mfderiv a9 𝓘(R,E2×E2) (c.e∘aW) y u)•X i (aW y)) =
     mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e (aW y))
      (∑ i,b.repr (mfderiv a9 𝓘(R,E2×E2) c.e (aW y)
       (a1.dEquiv y u)) i•b i):=by
    symm;refine (_root_.map_sum (mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e (aW y))) _ ZI).trans ?_
    refine Zw rfl fun i _ => ?_
    rw[ak,ag i];exact (mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e (aW y))).map_smul _ _
   exact hs1.trans ((Ja (mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e (aW y)))
    (b.sum_repr _)).trans (c.inv_to_d hy.2.1 _))
  symm;change (∑ i,∑ j,d V i y*d W j y*G.inner (aW y) (X i (aW y)) (X j (aW y))) =
   G.inner (aW y) (a1.dEquiv y (V y))
    (a1.dEquiv y (W y))
  rw[aa (V y),aa (W y)];simp only[map_sum,map_smul,LinearMap.sum_apply,Yp,Je,ZG,d];rw[ZH]
  exact Zw rfl fun i _ => Zw rfl fun j _ => by ring
lemma gx(G:QK a9 (bb×bb)) (p:S2×S2) (u v:KK a9 p) : (av G).inner (bJ p) (ba.dEquiv p u)
   (ba.dEquiv p v)=(av G).inner p u v:=by
 have d:aW∘bJ=aW:=funext fun q=>QB (cE q.1) (cE q.2)
 have k:∀ w:KK a9 p,
   mfderiv a9 a9 aW (bJ p) (mfderiv a9 a9 bJ p w) =mfderiv a9 a9 (aW∘bJ) p w:=fun w =>
  (Ja (fun L=>L w) (J6 p
   (a1.smooth.contMDiffAt.mdifferentiableAt o)
   (ba.smooth.contMDiffAt.mdifferentiableAt o))).symm
 change G.inner (aW (bJ p))
   (a1.dEquiv (bJ p) (ba.dEquiv p u))
   (a1.dEquiv (bJ p) (ba.dEquiv p v)) =
  G.inner (aW p) (a1.dEquiv p u) (a1.dEquiv p v)
 simp only[a1.dEquiv_apply,ba.dEquiv_apply,k u,k v]
 have aa:∀(f:S2×S2->bb×bb),f=aW →
   G.inner (f p) (mfderiv a9 a9 f p u) (mfderiv a9 a9 f p v) =
    G.inner (aW p) (mfderiv a9 a9 aW p u) (mfderiv a9 a9 aW p v):=by
  rintro _ rfl;rfl
 exact aa (aW∘bJ) d
def gr(G:QK a9 (bb×bb)) (z:E6):E6→L[R]E6→L[R]R :=
 let p:=a2 z;let P:=aZ z;let Q:=Zi R E6-P
 Yn
  {
   toFun ξ:=Yn
    {
     toFun η:=(av G).inner p (b4 p ξ) (b4 p η)+⟪Q ξ,Q η⟫
     map_add' η₁ η₂:=by simp[inner_add_right];ring
     map_smul' r η:=by simp[inner_smul_right];ring }
   map_add' ξ₁ ξ₂:=by ext η;simp[inner_add_left];ring
   map_smul' r ξ:=by ext η;simp[inner_smul_left];ring }
def a3(G:QK a9 (bb×bb)):E6->E6→L[R]E6 :=Classical.choose (⟨fun z=>gq (gr G z),rfl⟩ :
  ∃ f:E6->E6→L[R]E6,f=fun z=>gq (gr G z))
lemma iJ(G:QK a9 (bb×bb)) (z:E6) : a3 G z=gq (gr G z) :=
 Jb (Classical.choose_spec (⟨fun z=>gq (gr G z),rfl⟩ :
  ∃ f:E6->E6→L[R]E6,f=fun z=>gq (gr G z))) z
lemma dn(G:QK a9 (bb×bb)) (z ξ η:E6) : ⟪a3 G z ξ,η⟫ =
   (av G).inner (a2 z) (b4 (a2 z) ξ) (b4 (a2 z) η) +
   ⟪ξ-aZ z ξ,η-aZ z η⟫:=by
 rw[iJ];exact ij (gr G z) ξ η
lemma bX(G:QK a9 (bb×bb)) (z ξ η:E6) : ⟪a3 G z ξ,η⟫ = ⟪ξ,a3 G z η⟫:=by
 conv_rhs=>rw[Jf]
 rw[dn,dn,(av G).symm,Jf (ξ-aZ z ξ)]
lemma dm(G:QK a9 (bb×bb)) (z:E6) {ξ:E6} (hξ:ξ≠0) : 0<⟪a3 G z ξ,ξ⟫:=by
 rw[dn,Jg];have d:0≤‖ξ-aZ z ξ‖^2:=JU _;by_cases h1:b4 (a2 z) ξ=0
 ·rw[h1,map_zero,K7];refine sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun k=>hξ ?_))
  have:=Ja (a6 (a2 z)) h1
  rw[cn,eJ,<-k,map_zero] at this;exact this
 ·exact add_pos_of_pos_of_nonneg ((av G).pos (a2 z) _ h1) d
lemma dO(G:QK a9 (bb×bb)) (z:E6) : Injective (a3 G z):=fun u v k=>by
 by_contra d;have hpos:=dm G z (sub_ne_zero.2 d);rw[map_sub,k,Kk,Jo] at hpos;exact lt_irrefl 0 hpos
lemma eN(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) : a3 G (-z)=a3 G z:=Zj fun ξ=>by
 apply KC R fun η => ?_;rw[dn,dn,et hz,fG hz,fk,fk];simp only[map_neg,LinearMap.neg_apply,Km,gx]
lemma fL(G:QK a9 (bb×bb)) (p:S2×S2) {ξ η:E6} (hξ:aX p ξ) : ⟪a3 G (J p) ξ,η⟫ =
   (av G).inner p (b4 p ξ) (b4 p η):=by
 rw[dn,bH,aU.2 hξ,Kk,Jo,K5]
lemma da(G:QK a9 (bb×bb)) (p:S2×S2) (u v:KK a9 p) :
  ⟪a3 G (J p) (a6 p u),a6 p v⟫ = (av G).inner p u v:=by
 have h:=fL G p (ξ:=a6 p u) (η:=a6 p v) (cC p u);have hu:b4 p (a6 p u)=u:=b9 p u
 have hv:b4 p (a6 p v)=v:=b9 p v;rw[hu,hv] at h;exact h
lemma dG(G:QK a9 (bb×bb)) (z:E6) {ξ η:E6} (hξ:aZ z ξ=0) (k:aZ z η=η) : ⟪a3 G z ξ,η⟫ = 0:=by
 have d:b4 (a2 z) ξ=0:=by
  apply dP (a2 z);rw[cn,eJ,hξ,(a6 (a2 z)).map_zero]
 simp only[dn,d,map_zero,LinearMap.zero_apply,K7,k,Kk,Jp]
lemma dL{F:Type*} [NormedAddCommGroup F][NormedSpace R F] {L:F->E6→L[R]E6} {U:Set F}
  (h:∀ ξ η:E6,KO (fun z=>⟪L z ξ,η⟫) U) :
  KO L U:=by
 let e:=stdOrthonormalBasis R E6;have d:L=fun z=>∑ i,(innerSL R (e i)).smulRight (L z (e i)):=by
  ext z ξ;simp only[sum_apply,Zf,innerSL_apply_apply]
  conv_lhs=>rw[<-e.sum_repr' ξ];simp only[map_sum,map_smul]
 rw[d];refine Qv fun i _ => ?_;have hv:KO (fun z=>L z (e i)) U:=by
  have hv':(fun z=>L z (e i))=fun z=>∑ j,⟪L z (e i),e j⟫ • e j:=by
   funext z;exact (e.sum_repr' (L z (e i))).symm.trans (Zw rfl fun j _=>by rw[Jf])
  rw[hv'];exact Qv fun j _ => (h (e i) (e j)).smul Jz
 exact (Ze R E6 E6 (innerSL R (e i))).contDiff.comp_contDiffOn hv
lemma az(G:QK a9 (bb×bb)) : KO (a3 G) W6:=by
 refine dL fun ξ η => ?_;simp_rw[dn]
 have h1:KO
   (fun z=>(av G).inner (a2 z) (b4 (a2 z) ξ) (b4 (a2 z) η))
   W6:=by
  apply contMDiffOn_iff_contDiffOn.1
  exact ((av G).smooth _ _ (ce Jv)
   (ce Jv)).comp_contMDiffOn c7
 have h2:KO (fun z=>⟪ξ-aZ z ξ,η-aZ z η⟫) W6 :=(contDiffOn_const.sub (cO.clm_apply Jz)).inner R
   (contDiffOn_const.sub (cO.clm_apply Jz))
 exact h1.add h2
lemma cX(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) (u a b:E6) :
  ⟪fderiv R (a3 G) z u a,b⟫ = ⟪a,fderiv R (a3 G) z u b⟫:=by
 have d:=(((az G).contDiffAt (aR.mem_nhds hz)).differentiableAt
  o).hasFDerivAt
 have h1:HasFDerivAt (fun t=>⟪a3 G t a,b⟫)
   ((innerSL R b).comp ((fderiv R (a3 G) z).flip a)) z :=
  (d.clm_apply (JM a z)).inner R (JM b z) |>.congr_fderiv
   (by ext w;simp[real_inner_comm b])
 have h2:HasFDerivAt (fun t=>⟪a,a3 G t b⟫)
   ((innerSL R a).comp ((fderiv R (a3 G) z).flip b)) z :=
  (JM a z).inner R (d.clm_apply (JM b z)) |>.congr_fderiv
   (by ext w;simp)
 have heq:(fun t=>⟪a3 G t a,b⟫)=fun t=>⟪a,a3 G t b⟫ :=funext fun t=>bX G t a b;rw[heq] at h1
 have hu:=Ja (fun L=>L u) (h1.unique h2)
 change ⟪b,fderiv R (a3 G) z u a⟫ = ⟪a,fderiv R (a3 G) z u b⟫ at hu;rwa[Jf] at hu
lemma iu(G:QK a9 (bb×bb)) : ∃ c₀ C₀:R,0<c₀∧c₀≤C₀ ∧ ∀(p:S2×S2) (ξ:E6), c₀*‖ξ‖^2≤⟪a3 G (J p) ξ,ξ⟫ ∧
    ⟪a3 G (J p) ξ,ξ⟫ ≤ C₀*‖ξ‖^2:=by
 let S:Set E6:=Metric.sphere (0:E6) 1
 have hK:IsCompact ((univ:Set (S2×S2)) ×ˢ S):=isCompact_univ.prod (isCompact_sphere 0 1)
 have ah:((univ:Set (S2×S2)) ×ˢ S).Nonempty :=
  ⟨((bE,bE),gI (bE:E3) 0),trivial,by
   rw[KI];have h:=d8 (gI (bE:E3) 0)
   simp only[bs,bu,eH,norm_zero,QU,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,K5] at h
   nlinarith[JZ (gI (bE:E3) 0)]⟩
 let q:(S2×S2)×E6->R:=fun x=>⟪a3 G (J x.1) x.2,x.2⟫;have hq:Continuous q:=by
  have hA:Continuous (fun p:S2×S2=>a3 G (J p)) :=
   (az G).continuousOn.comp_continuous ay.continuous aQ
  exact ((hA.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
 obtain⟨k,d,ag⟩:=hK.exists_isMinOn ah hq.continuousOn
 obtain⟨aa,af,ac⟩:=hK.exists_isMaxOn ah hq.continuousOn;have al:k.2≠0:=fun h=>by
  have:‖k.2‖=1:=mem_sphere_zero_iff_norm.1 d.2
  simp[h] at this
 refine⟨q k,q aa,dm G _ al,ac d,fun p ξ => ?_⟩;by_cases h0:ξ=0
 ·simp[h0]
 ·have hn:0<‖ξ‖:=norm_pos_iff.2 h0;let u:E6:=‖ξ‖⁻¹ • ξ
  have hu:(p,u)∈(univ:Set (S2×S2)) ×ˢ S :=⟨trivial,by rw[KI,K1,norm_inv,norm_norm,J5 (Ku hn)]⟩
  have ak:q (p,u)=(‖ξ‖^2)⁻¹ * ⟪a3 G (J p) ξ,ξ⟫:=by
   simp only[q,u,map_smul,Jm,Jn,Jc,Jd];ring
  have ae:=ag hu;have ad:=ac hu;change q k≤q (p,u) at ae;change q (p,u)≤q aa at ad;rw[ak] at ae ad
  have ab:0<‖ξ‖^2:=sq_pos_of_pos hn;refine⟨?_,?_⟩
  ·have:=JQ ae (Kr ab)
   rwa[<-Kd,J3 (Ku ab),Kb,Kc] at this
  ·have:=JQ ad (Kr ab)
   rwa[<-Kd,J3 (Ku ab),Kb,Kc] at this
def eR(G:QK a9 (bb×bb)) (z:E6) : E6→L[R]E6→L[R]E6 :=
 let P:=aZ z;let DA:=fderiv R (a3 G) z
 Yn
  {
   toFun ξ:=Yn
    {
     toFun η:=eP
      (Yn
       {
        toFun d:=(1/2:R) *(⟪DA (P ξ) (P η),P d⟫ + ⟪DA (P η) (P ξ),P d⟫ - ⟪DA (P d) (P ξ),P η⟫)
        map_add' ζ₁ ζ₂:=by simp[map_add,inner_add_left,inner_add_right];ring
        map_smul' r d:=by simp[map_smul,inner_smul_left,inner_smul_right];ring })
     map_add' η₁ η₂:=by
      apply KC R fun d => ?_;simp[cB _ _,map_add,inner_add_left,inner_add_right];ring
     map_smul' r η:=by
      apply KC R fun d => ?_;simp[cB _ _,map_smul,inner_smul_left,inner_smul_right]
      ring }
   map_add' ξ₁ ξ₂:=Zj fun η=>by
    apply KC R fun d => ?_;simp[cB _ _,map_add,inner_add_left];ring
   map_smul' r ξ:=Zj fun η=>by
    apply KC R fun d => ?_;simp[cB _ _,map_smul,inner_smul_left]
    ring }
def eS(G:QK a9 (bb×bb)) (z:E6) : E6→L[R]E6→L[R]E6 :=((Zh R E6 E6 E6) (f4 (a3 G z))).comp (eR G z)
def cu(G:QK a9 (bb×bb)):E6->E6→L[R]E6→L[R]E6 :=Classical.choose (⟨eS G,rfl⟩:∃ f,f=eS G)
lemma i6(G:QK a9 (bb×bb)):cu G=eS G :=Classical.choose_spec (⟨eS G,rfl⟩:∃ f,f=eS G)
lemma co(G:QK a9 (bb×bb)) (z ξ η k:E6) : ⟪a3 G z (cu G z ξ η),k⟫ = (1/2:R) *
   (⟪fderiv R (a3 G) z (aZ z ξ) (aZ z η),aZ z k⟫ +⟪fderiv R (a3 G) z (aZ z η) (aZ z ξ),aZ z k⟫ -
    ⟪fderiv R (a3 G) z (aZ z k) (aZ z ξ),aZ z η⟫):=by
 have d:a3 G z (cu G z ξ η)=eR G z ξ η:=by
  rw[i6];change (a3 G z).comp (f4 (a3 G z)) (eR G z ξ η) = _;rw[gk (dO G z),Z8]
 rw[d];exact cB _ _
lemma iv(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) (ξ η:E6):cu G z ξ η=cu G z η ξ:=by
 apply (dO G z);apply KC R fun d => ?_
 have hd:=((az G).contDiffAt (aR.mem_nhds hz)).differentiableAt o
 rw[co,co,cX G hz (aZ z d) (aZ z ξ) (aZ z η),Jf (aZ z ξ)];ring
lemma dM(G:QK a9 (bb×bb)) (z ξ η:E6) : aZ z (cu G z ξ η)=cu G z ξ η:=by
 rw[<-sub_eq_zero];apply ext_inner_left R fun w => ?_;rw[Jp];set g:=cu G z ξ η
 have h1:⟪a3 G z (g-aZ z g),g-aZ z g⟫ = 0:=by
  have d:aZ z (g-aZ z g)=0:=by rw[map_sub,f5,Kk]
  have ha:⟪a3 G z g,g-aZ z g⟫ = 0:=by
   rw[co,d,map_zero,Jp];simp
  have hb:⟪a3 G z (aZ z g),g-aZ z g⟫ = 0:=by rw[bX,Jf,dG G z d (f5 z g)]
  rw[map_sub,Jk,ha,hb,Kk]
 have h0:g-aZ z g=0:=by
  by_contra k;exact (Ku (dm G z k)) h1
 rw[show aZ z g-g = -(g-aZ z g) by abel,h0,neg_zero,Jp]
lemma iz(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) : cu G (-z) = -cu G z:=by
 have k:∀ u:E6,fderiv R (a3 G) (-z) u = -fderiv R (a3 G) z u:=fun u=>by
  have hd:=((az G).contDiffAt
   (aR.mem_nhds (iy hz))).differentiableAt o
  have aa:(fun w=>a3 G (-w)) =ᶠ[nhds z] a3 G:=by
   filter_upwards[aR.mem_nhds hz] with w hw;exact eN G hw
  have hd2:HasFDerivAt (fun w=>a3 G (-w))
    ((fderiv R (a3 G) (-z)).comp (-Zi R E6)) z :=
   hd.hasFDerivAt.comp z (JN z).neg
  have d:=Ja (fun L=>L u) (aa.fderiv_eq.symm.trans hd2.fderiv)
  change fderiv R (a3 G) z u=fderiv R (a3 G) (-z) (-u) at d
  rw[map_neg] at d;exact neg_eq_iff_eq_neg.1 d.symm
 refine Zj fun ξ=>Zj fun η => ?_;apply dO G z;apply KC R fun ζ => ?_
 rw[<-eN G hz,co,eN G hz,neg_apply,neg_apply,map_neg,Jq,co,fG hz];simp only[k,neg_apply,Jq];ring
lemma dQ{B:E6->E6→L[R]E6→L[R]E6} {U:Set E6} (h:∀ ξ η ζ:E6,KO (fun z=>⟪B z ξ η,ζ⟫) U) : KO B U:=by
 let e:=stdOrthonormalBasis R E6
 let T:Fin (Qg R E6)->(E6→L[R]E6)→L[R](E6→L[R]E6→L[R]E6):=fun i =>
  Ze R E6 (E6→L[R]E6) (innerSL R (e i))
 have d:B=fun z=>∑ i,T i (B z (e i)):=funext fun z=>Zj fun ξ=>Zj fun η=>by
  have h1:B z ξ η=B z (∑ i,⟪e i,ξ⟫ • e i) η :=Ja (fun v=>B z v η) (e.sum_repr' ξ).symm
  rw[h1,map_sum];have h2:((∑ i,T i (B z (e i))) ξ) η=∑ i,⟪e i,ξ⟫ • (B z (e i) η):=by
   rw[sum_apply,sum_apply];refine Zw rfl fun i _ => ?_;rfl
  rw[h2];simp only[map_smul,FunLike.coe_sum,ZD,smul_apply]
 rw[d];refine Qv fun i _ => ?_
 have k:IsBoundedLinearMap R (fun L:E6→L[R]E6=>T i L) :=
  ⟨⟨fun L₁ L₂=>map_add (T i) L₁ L₂,fun r L=>map_smul (T i) r L⟩,
   1,Ko,fun L=>Zb _
    (by rw[Kb];exact JZ L) fun v=>by
     have hv : |⟪e i,v⟫| ≤ ‖v‖ :=(Jh (e i) v).trans (by rw[e.orthonormal.1 i,Kb])
     change ‖⟪e i,v⟫ • L‖≤1*‖L‖*‖v‖;rw[K1,YV,Kb,Kc];exact JQ hv (JZ L)⟩
 exact k.contDiff.comp_contDiffOn (dL fun η ζ=>h (e i) η ζ)
lemma gl(G:QK a9 (bb×bb)) : KO (cu G) W6:=by
 have aa:KO (fderiv R (a3 G)) W6 :=(az G).fderiv_of_isOpen aR aS;have hK:KO (eR G) W6:=by
  refine dQ fun ξ η d => ?_
  have heq:∀ z,⟪eR G z ξ η,d⟫ = (1/2:R) *(⟪fderiv R (a3 G) z (aZ z ξ) (aZ z η),aZ z d⟫ +
     ⟪fderiv R (a3 G) z (aZ z η) (aZ z ξ),aZ z d⟫ -
     ⟪fderiv R (a3 G) z (aZ z d) (aZ z ξ),aZ z η⟫) :=
   fun _ => cB _ _
  simp_rw[heq]
  have ht:∀ a b c:E6,KO
    (fun z=>⟪fderiv R (a3 G) z (aZ z a) (aZ z b),aZ z c⟫) W6 :=
   fun a b c =>((aa.clm_apply (cO.clm_apply Jz)).clm_apply
      (cO.clm_apply Jz)).inner R
      (cO.clm_apply Jz)
  exact contDiffOn_const.mul (((ht ξ η d).add (ht η ξ d)).sub (ht d ξ η))
 have k:KO (fun z=>f4 (a3 G z)) W6 :=fZ (az G) fun z _ => dO G z;rw[i6]
 exact dQ fun ξ η d =>(k.clm_apply ((hK.clm_apply Jz).clm_apply Jz)).inner R
   Jz
def bG(z:E6):E6→L[R]E6→L[R]E6 :=Yn
  {
   toFun ξ:=Yn
    {
     toFun η:=gI (-⟪aL ξ,aL η⟫ • aL z) (-⟪aC ξ,aC η⟫ • aC z)
     map_add' η₁ η₂:=by simp only[map_add,Jj,neg_add,add_smul,<-iD]
     map_smul' r η:=by
      simp only[map_smul,Jn,RingHom.id_apply,<-ir,Kj]
      congr 2 <;> ring }
   map_add' ξ₁ ξ₂:=by
    ext η;simp only[add_apply,LinearMap.coe_toContinuousLinearMap',
     LinearMap.coe_mk,AddHom.coe_mk,map_add,Ji,neg_add,add_smul,<-iD]
   map_smul' r ξ:=by
    ext η;simp[inner_smul_left,mul_smul,<-neg_mul,<-smul_neg,ir] }
lemma bI(z ξ η:E6) : bG z ξ η=gI (-⟪aL ξ,aL η⟫ • aL z) (-⟪aC ξ,aC η⟫ • aC z):=rfl
lemma g0:ContDiff R ∞ bG:=by
 rw[<-contDiffOn_univ];refine dQ fun ξ η d => ?_
 have heq:∀ z,⟪bG z ξ η,d⟫ =
   -⟪aL ξ,aL η⟫ * ⟪aL z,aL d⟫ + -⟪aC ξ,aC η⟫ * ⟪aC z,aC d⟫:=fun z=>by
  rw[bI,iq,bs,bu];simp[inner_smul_left]
 simp_rw[heq]
 exact (contDiffOn_const.mul (aL.contDiff.contDiffOn.inner R Jz)).add
  (contDiffOn_const.mul (aC.contDiff.contDiffOn.inner R Jz))
lemma dA(p:S2×S2) (ξ η:E6) : aZ (J p) (bG (J p) ξ η)=0:=by
 apply eM <;>
  simp[cL,bI,J,bs,bu,dJ,bK,Jm]
def O(G:QK a9 (bb×bb)) (z:E6) : E6→L[R]E6→L[R]E6 :=bG z-cu G z
lemma aA(G:QK a9 (bb×bb)) : KO (O G) W6 :=g0.contDiffOn.sub (gl G)
lemma cM(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) (ξ η:E6):O G z ξ η=O G z η ξ:=by
 simp only[O,sub_apply,iv G hz ξ η,bI,Jf (aL ξ),Jf (aC ξ)]
lemma gc(G:QK a9 (bb×bb)) {z:E6} (hz:z∈W6) : O G (-z) = -O G z:=by
 ext ξ η;simp only[O,sub_apply,iz G hz,neg_apply,bI,map_neg,Ki,<-iC];abel
lemma dH(G:QK a9 (bb×bb)) (p:S2×S2) {ξ η d:E6} (hξ:aX p ξ) (ag:aX p η) (af:aX p d) :
  ⟪a3 G (J p) (O G (J p) ξ η),d⟫ +⟪a3 G (J p) η,O G (J p) ξ d⟫ =
   -⟪fderiv R (a3 G) (J p) ξ η,d⟫:=by
 have hd:=((az G).contDiffAt
  (aR.mem_nhds (aQ p))).differentiableAt o
 have ab:=aU.2 hξ;have aa:=aU.2 ag;have k:=aU.2 af
 have ad:⟪a3 G (J p) (bG (J p) ξ η),d⟫ = 0 :=dG G (J p) (dA p ξ η) k
 have ae:⟪a3 G (J p) η,bG (J p) ξ d⟫ = 0:=by
  rw[bX,Jf];exact dG G (J p) (dA p ξ d) aa
 have ac:⟪a3 G (J p) η,cu G (J p) ξ d⟫ =
   ⟪a3 G (J p) (cu G (J p) ξ d),η⟫:=by
  rw[bX,Jf]
 simp only[O,sub_apply,map_sub,Jk,Jl,ad,ae,zero_sub,ac,co,ab,aa,k];have hs1:=cX G (aQ p) ξ d η
 have hs2:=cX G (aQ p) η ξ d;have hs3:=cX G (aQ p) d ξ η;rw[Jf _ d] at hs1;rw[Jf _ ξ] at hs2 hs3
 linarith
def b6(G:QK a9 (bb×bb)) (X Y:∀ p:S2×S2,KK a9 p) (p:S2×S2):KK a9 p :=
 b4 p (ch a9 (fun q=>a6 q (Y q)) p (X p) -O G (J p) (a6 p (X p)) (a6 p (Y p)))
lemma bN(G:QK a9 (bb×bb)) {X Y:∀ p:S2×S2,KK a9 p} (hY:QL a9 Y) (p:S2×S2) : a6 p (b6 G X Y p) =
   ch a9 (fun q=>a6 q (Y q)) p (X p) -
   O G (J p) (a6 p (X p)) (a6 p (Y p)):=by
 dsimp only[b6];rw[cn];apply aU.2
 have k:MDifferentiableAt a9 𝓘(R,E6) (fun q=>a6 q (Y q)) p :=
  (b0 hY).contMDiffAt.mdifferentiableAt o
 have aa:MDifferentiableAt a9 𝓘(R,E6) J p :=ay.contMDiffAt.mdifferentiableAt o
 have hd1:⟪aL (ch a9 (fun q=>a6 q (Y q)) p (X p)),(p.1:E3)⟫ +
   ⟪aL (a6 p (Y p)),aL (a6 p (X p))⟫ = 0:=by
  have ab:=aL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p k
  have ac:=aL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p aa;have h0:=cq ab ac (X p)
  have d:(fun q=>⟪(aL∘fun r=>a6 r (Y r)) q,(aL∘J) q⟫) =
    fun _ => (0:R):=funext fun q=>by
   simpa[J,bs] using (cC q (Y q)).1
  rw[d,fC] at h0
  have ad:ch a9 (aL∘fun r=>a6 r (Y r)) p (X p) =
    aL (ch a9 (fun q=>a6 q (Y q)) p (X p)):=by
   change mfderiv _ _ _ p (X p) = _
   rw[J6 p aL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt k,
    Z5,aL.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
  have ae:ch a9 (aL∘J) p (X p)=aL (a6 p (X p)):=by
   change mfderiv _ _ _ p (X p) = _
   rw[J6 p aL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt aa,
    Z5,aL.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
  rw[ad,ae] at h0;simpa[J,bs] using h0.symm
 have hd2:⟪aC (ch a9 (fun q=>a6 q (Y q)) p (X p)),(p.2:E3)⟫ +
   ⟪aC (a6 p (Y p)),aC (a6 p (X p))⟫ = 0:=by
  have ab:=aC.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p k
  have ac:=aC.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p aa;have h0:=cq ab ac (X p)
  have d:(fun q=>⟪(aC∘fun r=>a6 r (Y r)) q,(aC∘J) q⟫) =
    fun _ => (0:R):=funext fun q=>by
   simpa[J,bu] using (cC q (Y q)).2
  rw[d,fC] at h0
  have ad:ch a9 (aC∘fun r=>a6 r (Y r)) p (X p) =
    aC (ch a9 (fun q=>a6 q (Y q)) p (X p)):=by
   change mfderiv _ _ _ p (X p) = _
   rw[J6 p aC.hasFDerivAt.hasMFDerivAt.mdifferentiableAt k,
    Z5,aC.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
  have ae:ch a9 (aC∘J) p (X p)=aC (a6 p (X p)):=by
   change mfderiv _ _ _ p (X p) = _
   rw[J6 p aC.hasFDerivAt.hasMFDerivAt.mdifferentiableAt aa,
    Z5,aC.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
  rw[ad,ae] at h0;simpa[J,bu] using h0.symm
 have hgt:aX p (cu G (J p) (a6 p (X p)) (a6 p (Y p))) :=aU.1 (dM G (J p) _ _);refine⟨?_,?_⟩
 ·have af:⟪aL (cu G (gI p.1 p.2) (a6 p (X p)) (a6 p (Y p))),(p.1:E3)⟫ = 0:=hgt.1
  simp only[O,sub_apply,map_sub,Jk,bI,J,bs,Jm,e0,Jc,Jd,Ka,af]
  linarith[Jf (aL (a6 p (X p))) (aL (a6 p (Y p)))]
 ·have ag:⟪aC (cu G (gI p.1 p.2) (a6 p (X p)) (a6 p (Y p))),(p.2:E3)⟫ = 0:=hgt.2
  simp only[O,sub_apply,map_sub,Jk,bI,J,bu,Jm,e0,Jc,Jd,Ka,ag]
  linarith[Jf (aC (a6 p (X p))) (aC (a6 p (Y p)))]
lemma ec{F₁ F₂:Type} [NormedAddCommGroup F₁][NormedSpace R F₁]
  [NormedAddCommGroup F₂][NormedSpace R F₂]
  {g:S2×S2->F₁→L[R]F₂} {u:S2×S2->F₁} {p:S2×S2}
  (hg:MDifferentiableAt a9 𝓘(R,F₁→L[R]F₂) g p) (hu:MDifferentiableAt a9 𝓘(R,F₁) u p)
  (a:KK a9 p) :
  (show F₂ from mfderiv a9 𝓘(R,F₂) (fun q=>g q (u q)) p a) =
   g p (show F₁ from mfderiv a9 𝓘(R,F₁) u p a) +
    (show F₁→L[R]F₂ from mfderiv a9 𝓘(R,F₁→L[R]F₂) g p a) (u p):=by
 obtain⟨c,hp⟩:=bc p;have ab:=(c.contMDiffAt_inv (c.e.map_source hp)).mdifferentiableAt o
 have heq:c.e.symm (c.e p)=p:=c.e.left_inv hp;let w:E2×E2:=mfderiv a9 𝓘(R,E2×E2) c.e p a
 have d:∀{X:Type} [NormedAddCommGroup X][NormedSpace R X] {f:S2×S2->X},
   MDifferentiableAt a9 𝓘(R,X) f p →
   DifferentiableAt R (f∘c.e.symm) (c.e p) ∧
    fderiv R (f∘c.e.symm) (c.e p) w=(show X from mfderiv a9 𝓘(R,X) f p a):=by
  intro X _ _ f hf;have hf':MDifferentiableAt a9 𝓘(R,X) f (c.e.symm (c.e p)):=by rwa[heq]
  have af:MDifferentiableAt 𝓘(R,E2×E2) 𝓘(R,X) (f∘c.e.symm) (c.e p) :=
   MDifferentiableAt.comp (c.e p) hf' ab
  refine⟨af.differentiableAt,?_⟩;rw[<-J7,J6 (c.e p) hf' ab]
  change (show X from mfderiv a9 𝓘(R,X) f (c.e.symm (c.e p))
   (mfderiv 𝓘(R,E2×E2) a9 c.e.symm (c.e p) w)) = _
  have hi:=c.inv_to_d hp a
  revert heq hi;generalize c.e.symm (c.e p)=p';rintro rfl h;rw[h]
 obtain⟨ad,ag⟩:=d hg;obtain⟨ae,ah⟩:=d hu;have aa:=ad.hasFDerivAt.clm_apply ae.hasFDerivAt
 let k:E2×E2->F₂:=fun y=>(g∘c.e.symm) y ((u∘c.e.symm) y)
 have h1:(fun q=>g q (u q)) =ᶠ[nhds p] (k∘c.e):=by
  filter_upwards[c.e.open_source.mem_nhds hp] with q hq
  simp only[k,Z0,c.e.left_inv hq]
 have ac:(show F₂ from mfderiv a9 𝓘(R,F₂) (fun q=>g q (u q)) p a) =
   fderiv R k (c.e p) w:=by
  have al:=J6 p (aa.hasMFDerivAt.mdifferentiableAt:MDifferentiableAt _ _ k _)
   ((c.contMDiffAt_to hp).mdifferentiableAt o)
  refine (Ja (fun L=>(show F₂ from L a)) (h1.mfderiv_eq.trans al)).trans ?_
  change (show F₂ from mfderiv 𝓘(R,E2×E2) 𝓘(R,F₂) k (c.e p) w) = _;rw[J7];rfl
 have ak:fderiv R k (c.e p) = _:=aa.fderiv;rw[ac,ak,add_apply,Z5,Z7,ag,ah];simp only[Z0,heq]
lemma cN(G:QK a9 (bb×bb)) : QM a9 (av G) (b6 G):=by
 have k:ContMDiff a9 𝓘(R,E6→L[R]E6→L[R]E6) ∞ (O G∘J):=fun p =>((aA G).contDiffAt
   (aR.mem_nhds (aQ p))).contMDiffAt.comp p ay.contMDiffAt
 refine⟨?_,?_,?_,?_,?_,?_⟩
 ·intro V W hV hW;apply ce
  exact (bQ (b0 hW) hV).sub
   ((k.clm_apply (b0 hV)).clm_apply (b0 hW))
 ·intro V₁ V₂ W _ _ _ p;dsimp only[b6,ch,Ql];rw[<-(b4 p).map_add];congr 1
  simp only[map_add,add_apply];exact add_sub_add_comm _ _ _ _
 ·intro f V W _ _ _ p;dsimp only[b6,ch,Qn];rw[<-(b4 p).map_smul];congr 1
  simp only[map_smul,smul_apply];exact (Kh (f p) _ _).symm
 ·intro V W₁ W₂ _ hW₁ hW₂ p;have h1:=(b0 hW₁).contMDiffAt.mdifferentiableAt o (x:=p)
  have h2:=(b0 hW₂).contMDiffAt.mdifferentiableAt o (x:=p)
  have aa:(fun q=>a6 q (W₁ q+W₂ q)) =(fun q=>a6 q (W₁ q)+a6 q (W₂ q)):=funext fun q=>map_add _ _ _
  dsimp only[b6,Ql];change b4 p (ch a9 (fun q=>a6 q (W₁ q+W₂ q)) p (V p) - _) = _
  rw[<-(b4 p).map_add,aa,fr h1 h2,(a6 p).map_add,(O G (J p) (a6 p (V p))).map_add]
  exact Ja (b4 p) (by
       rw[K4,neg_add,K4,K4,
   add_assoc,add_left_comm (ch a9 (fun q=>a6 q (W₂ q)) p (V p)),<-add_assoc])
 ·
  intro V f W _ hf hW p
  have ag:(fun q=>a6 q (f q•W q))=fun q=>f q•a6 q (W q) :=funext fun q=>map_smul _ _ _
  dsimp only[b6,QT]
  have af:=dI (I:=a9) (x:=p) (v:=V p)
   (hf.contMDiffAt.mdifferentiableAt o)
   ((b0 hW).contMDiffAt.mdifferentiableAt o)
  change b4 p (ch a9 (fun q=>a6 q (f q•W q)) p (V p) -O G (J p) (a6 p (V p)) (a6 p (f p•W p))) =
   ch a9 f p (V p)•W p+f p•b4 p (ch a9 (fun q=>a6 q (W q)) p (V p) -
    O G (J p) (a6 p (V p)) (a6 p (W p)))
  rw[ag,af,(a6 p).map_smul,(O G (J p) (a6 p (V p))).map_smul,
   <-b9 p (W p),<-(b4 p).map_smul,<-(b4 p).map_smul,
   <-(b4 p).map_add]
  exact Ja (b4 p) (by rw[b9,Kh,K4,K4,add_assoc])
 ·refine⟨?_,?_⟩
  ·
   intro V W hV hW p;apply dP p;rw[map_sub,bN G hW p,bN G hV p,ee hV hW p,cM G (aQ p)];abel
  ·
   intro U V W hU hV hW p
   have heq:(fun q=>(av G).inner q (V q) (W q)) =fun q=>⟪a3 G (J q) (a6 q (V q)),a6 q (W q)⟫ :=
    funext fun q=>(da G q (V q) (W q)).symm
   have d:ContMDiff a9 𝓘(R,E6→L[R]E6) ∞ (a3 G∘J):=fun q =>((az G).contDiffAt
     (aR.mem_nhds (aQ q))).contMDiffAt.comp q ay.contMDiffAt
   have ae:MDifferentiableAt a9 𝓘(R,E6) (fun q=>a3 G (J q) (a6 q (V q))) p :=
    ((d.clm_apply (b0 hV)).contMDiffAt).mdifferentiableAt o
   have hW':=(b0 hW).contMDiffAt.mdifferentiableAt o (x:=p)
   change ch a9 (fun q=>(av G).inner q (V q) (W q)) p (U p) = _;rw[heq,cq ae hW']
   have ad:ch a9 (fun q=>a3 G (J q) (a6 q (V q))) p (U p) =
     fderiv R (a3 G) (J p) (a6 p (U p)) (a6 p (V p)) +
     a3 G (J p) (ch a9 (fun q=>a6 q (V q)) p (U p)):=by
    have ac:=((az G).contDiffAt
     (aR.mem_nhds (aQ p))).differentiableAt o
    have h1:mfderiv a9 𝓘(R,E6→L[R]E6) (a3 G∘J) p (U p) =
      fderiv R (a3 G) (J p) (a6 p (U p)):=by
     rw[J6 p ac.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (ay.contMDiffAt.mdifferentiableAt o),
      Z5,ac.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
    have ab:=ec
     ((d.contMDiffAt (x:=p)).mdifferentiableAt o)
     (((b0 hV).contMDiffAt (x:=p)).mdifferentiableAt o) (U p)
    exact ab.trans (by rw[h1,Ke];rfl)
   rw[ad,<-da G p (b6 G U V p) (W p),<-da G p (V p) (b6 G U W p),bN G hV p,bN G hW p]
   have hmc:=dH G p (cC p (U p)) (cC p (V p))
    (cC p (W p))
   simp only[map_sub,Ji,Jk,Jl];linarith
def gM(G:QK a9 (bb×bb)) (z ξ η d:E6):E6 :=fderiv R (O G) z η ξ d-fderiv R (O G) z ξ η d +
 O G z ξ (O G z η d)-O G z η (O G z ξ d)
lemma ed(G:QK a9 (bb×bb)) {U V W:∀ p:S2×S2,KK a9 p} (hU:QL a9 U) (hV:QL a9 V)
  (hW:QL a9 W) (p:S2×S2) :
  a6 p (QS a9 (b6 G) U V W p) =
   gM G (J p) (a6 p (U p)) (a6 p (V p)) (a6 p (W p)):=by
 have ac:=cN G;have hbr:QL a9 (Ya a9 U V):=by
  have heq:Ya a9 U V=b6 G U V-b6 G V U :=funext fun q=>(ac.2.2.2.2.2.1 U V hU hV q).symm
  rw[heq];intro q;have h1:=b0 (ac.1 U V hU hV);have h2:=b0 (ac.1 V U hV hU)
  have am:=ce (h1.sub h2) q;refine am.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  refine Ja (fun w:KK a9 r=>(⟨r,w⟩:TangentBundle a9 (S2×S2))) ?_
  dsimp only;rw[map_sub,b9 r _,b9 r _];rfl
 have hS:=aA G
 have ab:ContMDiff a9 𝓘(R,E6→L[R]E6→L[R]E6) ∞ (O G∘J):=fun q =>
  (hS.contDiffAt (aR.mem_nhds (aQ q))).contMDiffAt.comp q
   ay.contMDiffAt
 have ah:∀{b c:S2×S2->E6} (hb:ContMDiff a9 𝓘(R,E6) ∞ b)
   (hc:ContMDiff a9 𝓘(R,E6) ∞ c) (a:KK a9 p),
   ch a9 (fun q=>O G (J q) (b q) (c q)) p a =fderiv R (O G) (J p) (a6 p a) (b p) (c p) +
     O G (J p) (ch a9 b p a) (c p) +
     O G (J p) (b p) (ch a9 c p a):=by
  intro b c hb hc a
  have h1:=ec
   (((ab.clm_apply hb).contMDiffAt (x:=p)).mdifferentiableAt o)
   ((hc.contMDiffAt (x:=p)).mdifferentiableAt o) a
  have h2:=ec
   ((ab.contMDiffAt (x:=p)).mdifferentiableAt o)
   ((hb.contMDiffAt (x:=p)).mdifferentiableAt o) a
  have af:=(hS.contDiffAt (aR.mem_nhds (aQ p))).differentiableAt o
  have h3:(show E6→L[R]E6→L[R]E6 from mfderiv a9 𝓘(R,E6→L[R]E6→L[R]E6) (O G∘J) p a) =
     fderiv R (O G) (J p) (a6 p a):=by
   rw[J6 p af.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (ay.contMDiffAt.mdifferentiableAt o),
     Z5,af.hasFDerivAt.hasMFDerivAt.mfderiv];rfl
  refine h1.trans ?_;rw[h2,add_apply,h3]
  change O G (J p) (b p) (ch a9 c p a) +(O G (J p) (ch a9 b p a) (c p) +
     fderiv R (O G) (J p) (a6 p a) (b p) (c p)) = _
  rw[Ke (O G (J p) (b p) _),Ke (O G (J p) (ch a9 b p a) (c p))]
 let uA:=fun q=>a6 q (U q);let vA:=fun q=>a6 q (V q);let d:=fun q=>a6 q (W q)
 have an:=b0 hU;have ao:=b0 hV;have aa:=b0 hW
 have k:∀{f g:S2×S2->E6} (hf:ContMDiff a9 𝓘(R,E6) ∞ f)
   (hg:ContMDiff a9 𝓘(R,E6) ∞ g) (a:KK a9 p),
   ch a9 (fun q=>f q-g q) p a=ch a9 f p a-ch a9 g p a:=by
  intro f g hf hg a;have h1:=(hf.contMDiffAt (x:=p)).mdifferentiableAt o
  have h2:=(hg.contMDiffAt (x:=p)).mdifferentiableAt o
  have al:ch a9 (fun q => -g q) p a = -ch a9 g p a:=by
   have ak:=(-Zi R E6).hasFDerivAt (x:=g p)
   have hc:=Ja (fun L=>(L a:E6)) (J6 p
     ak.hasMFDerivAt.mdifferentiableAt h2)
   exact hc.trans (by
     change (mfderiv 𝓘(R,E6) 𝓘(R,E6) (-Zi R E6) (g p)
      (mfderiv a9 𝓘(R,E6) g p a):E6) = _
     rw[ak.hasMFDerivAt.mfderiv];rfl)
  have ag:=fr (f:=f) (g:=fun q => -g q) h1 h2.neg a;simpa only [K4,al] using ag
 have h1:a6 p (b6 G U (b6 G V W) p) =ch a9 (fun q=>ch a9 d q (V q)) p (U p) -
   (fderiv R (O G) (J p) (uA p) (vA p) (d p) +O G (J p) (ch a9 vA p (U p)) (d p) +
     O G (J p) (vA p) (ch a9 d p (U p))) -
   O G (J p) (uA p) (ch a9 d p (V p)) +
   O G (J p) (uA p) (O G (J p) (vA p) (d p)):=by
  rw[bN G (ac.1 V W hV hW) p,show (fun q=>a6 q (b6 G V W q)) =
     fun q=>ch a9 d q (V q)-O G (J q) (vA q) (d q) from
     funext fun q=>bN G hW q,
   k (bQ aa hV)
     (show ContMDiff a9 𝓘(R,E6) ∞ (fun q=>O G (J q) (vA q) (d q)) from
      (ab.clm_apply ao).clm_apply aa),
   ah ao aa (U p),bN G hW p,map_sub];ext j;simp;ring
 have h2:a6 p (b6 G V (b6 G U W) p) =ch a9 (fun q=>ch a9 d q (U q)) p (V p) -
   (fderiv R (O G) (J p) (vA p) (uA p) (d p) +O G (J p) (ch a9 uA p (V p)) (d p) +
     O G (J p) (uA p) (ch a9 d p (V p))) -
   O G (J p) (vA p) (ch a9 d p (U p)) +
   O G (J p) (vA p) (O G (J p) (uA p) (d p)):=by
  rw[bN G (ac.1 U W hU hW) p,show (fun q=>a6 q (b6 G U W q)) =
     fun q=>ch a9 d q (U q)-O G (J q) (uA q) (d q) from
     funext fun q=>bN G hW q,
   k (bQ aa hU)
     (show ContMDiff a9 𝓘(R,E6) ∞ (fun q=>O G (J q) (uA q) (d q)) from
      (ab.clm_apply an).clm_apply aa),
   ah an aa (V p),bN G hW p,map_sub];ext j;simp;ring
 have h3:a6 p (b6 G (Ya a9 U V) W p) =(ch a9 (fun q=>ch a9 d q (V q)) p (U p) -
    ch a9 (fun q=>ch a9 d q (U q)) p (V p)) -
   (O G (J p) (ch a9 vA p (U p)) (d p) -
    O G (J p) (ch a9 uA p (V p)) (d p)):=by
  rw[bN G hW p,cV bc hU hV aa p,ee hU hV p,map_sub,sub_apply]
 dsimp only[QS,gM];rw[map_sub,map_sub,h1,h2,h3];abel
lemma gR(G:QK a9 (bb×bb)) (q:bb×bb) {u v:KK a9 q} (k:LinearIndependent R ![u,v]) :
  0<G.inner q u u*G.inner q v v-G.inner q u v^2:=by
 have aa:0<G.inner q v v:=G.pos q v fun h =>one_ne_zero (Qp.1 k ![0,1] (by simp[YD,h]) 1)
 let w:KK a9 q:=G.inner q v v•u-G.inner q u v•v
 have ab:w≠0:=fun h=>Ku aa
  (Qp.1 k ![G.inner q v v,-G.inner q u v]
   (by
     rw[YD];simpa only [Yw,Yx,neg_smul,<-K4] using h) 0)
 have ac:0<G.inner q w w:=G.pos q w ab
 have d:G.inner q w w=G.inner q v v *
   (G.inner q u u*G.inner q v v-G.inner q u v^2):=by
  simp only[w,map_sub,map_smul,Yo,Yp,Je,G.symm q v u];ring
 rw[d] at ac;exact (mul_pos_iff_of_pos_left aa).1 ac
lemma fM{G:QK a9 (bb×bb)} (hpos:QN a9 G) (p:S2×S2) {u v:E6}
  (hu:aX p u) (hv:aX p v) (g3:LinearIndependent R ![u,v]) :
  ⟪a3 G (J p) (gM G (J p) u v u),v⟫ < 0:=by
 obtain⟨k,ad,d2⟩:=hpos;obtain⟨c,b3⟩:=bR (aW p);obtain⟨r,hr,_,aF⟩:=c.exists_bumpVF b3
 let ac:=a1.dEquiv p;let uq:E2×E2:=mfderiv a9 𝓘(R,E2×E2) c.e (aW p) (ac (b4 p u))
 let vq:E2×E2:=mfderiv a9 𝓘(R,E2×E2) c.e (aW p) (ac (b4 p v));obtain⟨U,aa,cc⟩:=aF uq
 obtain⟨V,hVsm,hVeq⟩:=aF vq;have e2:U (aW p)=ac (b4 p u):=by
  have h:=cc (c.e (aW p)) (ZN hr);rw[c.e.left_inv b3] at h;exact h.trans (c.inv_to_d b3 _)
 have eg:V (aW p)=ac (b4 p v):=by
  have h:=hVeq (c.e (aW p)) (ZN hr);rw[c.e.left_inv b3] at h;exact h.trans (c.inv_to_d b3 _)
 let pb:=Y9 a9 a9 aW
 have d:∀{X} (hX:QL a9 X),QL a9 (pb X) :=
  fun hX=>a1.smooth_pullback hX
 have ab:∀{X Y} (hX:QL a9 X) (hY:QL a9 Y),
   b6 G (pb X) (pb Y)=pb (k X Y):=by
  intro X Y hX hY;ext x;by_contra h5;have hw:b6 G (pb X) (pb Y) x-pb (k X Y) x≠0:=sub_ne_zero.2 h5
  obtain⟨cx,c0⟩:=bR (aW x);obtain⟨rx,h7,_,ew⟩:=cx.exists_bumpVF c0
  obtain⟨Z,ag,cr⟩:=ew
   (mfderiv a9 𝓘(R,E2×E2) cx.e (aW x)
    (a1.dEquiv x (b6 G (pb X) (pb Y) x-pb (k X Y) x)))
  have en:pb Z x=b6 G (pb X) (pb Y) x-pb (k X Y) x:=by
   dsimp only[pb];rw[a1.pullback_eq]
   have h1:Z (aW x)=a1.dEquiv x
     (b6 G (pb X) (pb Y) x-pb (k X Y) x):=by
    have h:=cr (cx.e (aW x)) (ZN h7);rw[cx.e.left_inv c0] at h;exact h.trans (cx.inv_to_d c0 _)
   rw[h1,Zl]
  have fb:=ef a9 (cN G) (d hX) (d hY) (d ag) x;have fe:=ef a9 ad hX hY ag (aW x)
  have an:∀(A B:∀ q:bb×bb,KK a9 q) (y:S2×S2),
    (av G).inner y (pb A y) (pb B y)=G.inner (aW y) (A (aW y)) (B (aW y)) :=
   fun A B y=>by
    change G.inner (aW y) (a1.dEquiv y (pb A y))
     (a1.dEquiv y (pb B y)) = _
    simp only[pb,a1.pullback_eq,Zk]
  have bn:∀(A B C:∀ q:bb×bb,KK a9 q)
    (hB:QL a9 B) (hC:QL a9 C),
    QT a9 (pb A) (fun y=>(av G).inner y (pb B y) (pb C y)) x =
     QT a9 A (fun q=>G.inner q (B q) (C q)) (aW x):=fun A B C hB hC=>by
   simp_rw[an B C];exact a1.dirDeriv_pullback A (G.smooth B C hB hC) x
  have ak:∀(A B:∀ q:bb×bb,KK a9 q)
    (hA:QL a9 A) (hB:QL a9 B),
    Ya a9 (pb A) (pb B) x=pb (Ya a9 A B) x :=
   fun A B hA hB=>(a1.pullback_mlieBracket hA hB x).symm
  rw[bn X Y Z hY ag,bn Y Z X ag hX,bn Z X Y hX hY,ak X Z hX ag,ak Y X hY hX,ak Z Y ag hY,
   an Y _,an Z _,an X _,<-fe,<-an (k X Y) Z x] at fb
  have dw:=(av G).pos x _ hw
  have hzero:(av G).inner x
    (b6 G (pb X) (pb Y) x-pb (k X Y) x)
    (b6 G (pb X) (pb Y) x-pb (k X Y) x)=0:=by
   conv_rhs in (av G).inner x _ _ => rw[<-en]
   rw[map_sub,Yo];linarith
  linarith
 have ae:∀(W:∀ y:S2×S2,KK a9 y) (hW:QL a9 W),
   (av G).inner p
    (QS a9 (b6 G) (pb U) (pb V) W p) (W p)=0:=by
  intro W hW;have aD:=cN G;let n:=b6 G;have aI:=aD.2.2.2.2.2.2;have ah:=(av G).symm
  have hA:QT a9 (pb U)
    (fun y=>QT a9 (pb V) (fun z=>(av G).inner z (W z) (W z)) y) p =
    2*(av G).inner p (n (pb U) (n (pb V) W) p) (W p) +
    2*(av G).inner p (n (pb V) W p) (n (pb U) W p):=by
   have heq:(fun y=>QT a9 (pb V) (fun z=>(av G).inner z (W z) (W z)) y) =
     fun y=>2*(av G).inner y (n (pb V) W y) (W y):=funext fun y=>by
    rw[aI (pb V) W W (d hVsm) hW hW y,ah y (W y)];ring
   have hg:=(av G).smooth _ _ (aD.1 _ _ (d hVsm) hW) hW
   have ap:HasFDerivAt (fun s:R=>2*s) ((2:R)•Zi R R)
     ((av G).inner p (n (pb V) W p) (W p)) :=
    (JN _).const_mul (2:R)
   have bp:QT a9 (pb U)
     (fun y=>2*(av G).inner y (n (pb V) W y) (W y)) p =
     2*QT a9 (pb U)
      (fun y=>(av G).inner y (n (pb V) W y) (W y)) p:=by
    have hc:=Ja (fun L=>(show R from L (pb U p))) (J6 p
     ap.hasMFDerivAt.mdifferentiableAt (hg.contMDiffAt.mdifferentiableAt o))
    exact hc.trans (by
     change (show R from mfderiv 𝓘(R,R) 𝓘(R,R) (fun s:R=>2*s) _ _) = _
     rw[ap.hasMFDerivAt.mfderiv];rfl)
   rw[show QT a9 (pb U) (fun y=>QT a9 (pb V) (fun z=>(av G).inner z (W z) (W z)) y) p =
    QT a9 (pb U) (fun y=>2*(av G).inner y (n (pb V) W y) (W y)) p
    from Ja (fun fn=>QT a9 (pb U) fn p) heq,bp]
   have hm:=aI (pb U) (n (pb V) W) W (d aa) (aD.1 _ _ (d hVsm) hW) hW p
   change 2*QT a9 (pb U) _ p = _;rw[hm,ah p (n (pb V) W p)];ring
  have hB:QT a9 (pb V)
    (fun y=>QT a9 (pb U) (fun z=>(av G).inner z (W z) (W z)) y) p =
    2*(av G).inner p (n (pb V) (n (pb U) W) p) (W p) +
    2*(av G).inner p (n (pb U) W p) (n (pb V) W p):=by
   have heq:(fun y=>QT a9 (pb U) (fun z=>(av G).inner z (W z) (W z)) y) =
     fun y=>2*(av G).inner y (n (pb U) W y) (W y):=funext fun y=>by
    rw[aI (pb U) W W (d aa) hW hW y,ah y (W y)];ring
   have hg:=(av G).smooth _ _ (aD.1 _ _ (d aa) hW) hW
   have ap:HasFDerivAt (fun s:R=>2*s) ((2:R)•Zi R R)
     ((av G).inner p (n (pb U) W p) (W p)) :=
    (JN _).const_mul (2:R)
   have bp:QT a9 (pb V)
     (fun y=>2*(av G).inner y (n (pb U) W y) (W y)) p =
     2*QT a9 (pb V)
      (fun y=>(av G).inner y (n (pb U) W y) (W y)) p:=by
    have hc:=Ja (fun L=>(show R from L (pb V p))) (J6 p
     ap.hasMFDerivAt.mdifferentiableAt (hg.contMDiffAt.mdifferentiableAt o))
    exact hc.trans (by
     change (show R from mfderiv 𝓘(R,R) 𝓘(R,R) (fun s:R=>2*s) _ _) = _
     rw[ap.hasMFDerivAt.mfderiv];rfl)
   rw[show QT a9 (pb V) (fun y=>QT a9 (pb U) (fun z=>(av G).inner z (W z) (W z)) y) p =
    QT a9 (pb V) (fun y=>2*(av G).inner y (n (pb U) W y) (W y)) p
    from Ja (fun fn=>QT a9 (pb V) fn p) heq,bp]
   have hm:=aI (pb V) (n (pb U) W) W (d hVsm) (aD.1 _ _ (d aa) hW) hW p
   change 2*QT a9 (pb V) _ p = _;rw[hm,ah p (n (pb U) W p)];ring
  have al:QL a9 (Ya a9 (pb U) (pb V)):=by
   have am:Ya a9 (pb U) (pb V)=pb (Ya a9 U V) :=
    funext fun y=>(a1.pullback_mlieBracket aa hVsm y).symm
   rw[am];apply d
   have heq:Ya a9 U V=k U V-k V U :=funext fun q=>(ad.2.2.2.2.2.1 U V aa hVsm q).symm;rw[heq]
   refine a1.smooth_vf_of_pullback ?_;have bj:pb (k U V-k V U)=pb (k U V)-pb (k V U):=by
    ext y;simp[pb,a1.pullback_eq,map_sub]
   dsimp only[pb] at bj;rw[bj];intro y
   refine (ce
    ((b0 (d (ad.1 U V aa hVsm))).sub
     (b0 (d (ad.1 V U hVsm aa)))) y).congr_of_eventuallyEq
    (Eventually.of_forall fun z=>Ja (fun w:KK a9 z=>(⟨z,w⟩:TangentBundle a9 (S2×S2))) (by
      change pb (k U V) z-pb (k V U) z=b4 z (a6 z (pb (k U V) z)-a6 z (pb (k V U)
      z));rw[map_sub];exact congrArg₂ Sub.sub (b9 z _).symm (b9 z _).symm))
  have hC:QT a9 (Ya a9 (pb U) (pb V))
    (fun z=>(av G).inner z (W z) (W z)) p =
    2*(av G).inner p (n (Ya a9 (pb U) (pb V)) W p) (W p):=by
   rw[aI _ W W al hW hW p,ah p (W p)];ring
  have aG:=cV bc (d aa) (d hVsm)
   ((av G).smooth W W hW hW) p
  change QT a9 _ _ p=QT a9 (pb U) (fun y=>QT a9 (pb V) _ y) p-QT a9 (pb V) (fun y=>QT a9 (pb U) _
    y) p at aG
  rw[hA,hB,hC,ah p (n (pb U) W p) (n (pb V) W p)] at aG;dsimp only[QS]
  simp only[map_sub,Yo];linarith
 have al:QL a9 (Ya a9 (pb U) (pb V)):=by
  have am:Ya a9 (pb U) (pb V)=pb (Ya a9 U V) :=
   funext fun y=>(a1.pullback_mlieBracket aa hVsm y).symm
  have heq:Ya a9 U V=k U V-k V U :=funext fun q=>(ad.2.2.2.2.2.1 U V aa hVsm q).symm
  rw[am,heq];apply d;refine a1.smooth_vf_of_pullback ?_;intro y
  refine (ce ((b0 (d (ad.1 U V aa hVsm))).sub
   (b0 (d (ad.1 V U hVsm aa)))) y).congr_of_eventuallyEq
   (Eventually.of_forall fun z=>Ja (fun w:KK a9 z =>
    (⟨z,w⟩:TangentBundle a9 (S2×S2))) (by
     have h6:pb (k U V-k V U) z=pb (k U V) z-pb (k V U) z:=by
      simp only[pb,a1.pullback_eq]
      exact map_sub (a1.dEquiv z).symm
       (k U V (aW z)) (k V U (aW z))
     exact h6.trans (by symm;dsimp only;rw[map_sub,b9,b9])))
 have bg:QL a9 (pb U+pb V):=by
  have hs:=ce
   ((b0 (d aa)).add (b0 (d hVsm)))
  intro y;refine (hs y).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact Ja (fun w:KK a9 z=>(⟨z,w⟩:TangentBundle a9 (S2×S2))) (by
    change pb U z+pb V z=b4 z (a6 z (pb U z)+a6 z (pb V z));rw[map_add];exact congrArg₂ Add.add (b9
    z _).symm (b9 z _).symm)
 have bi:QS a9 (b6 G) (pb U) (pb V) (pb U+pb V) p =QS a9 (b6 G) (pb U) (pb V) (pb U) p +
   QS a9 (b6 G) (pb U) (pb V) (pb V) p:=by
  have af:=(cN G).2.2.2.1
  have h1:b6 G (pb V) (pb U+pb V) =b6 G (pb V) (pb U)+b6 G (pb V) (pb V) :=
   funext (af (pb V) (pb U) (pb V) (d hVsm) (d aa) (d hVsm))
  have h2:b6 G (pb U) (pb U+pb V) =b6 G (pb U) (pb U)+b6 G (pb U) (pb V) :=
   funext (af (pb U) (pb U) (pb V) (d aa) (d aa) (d hVsm))
  dsimp only[QS]
  rw[h1,h2,af (pb U) _ _ (d aa) ((cN G).1 _ _ (d hVsm) (d aa)) ((cN G).1 _ _ (d hVsm) (d hVsm)) p,
   af (pb V) _ _ (d hVsm) ((cN G).1 _ _ (d aa) (d aa))
    ((cN G).1 _ _ (d aa) (d hVsm)) p,
   af _ (pb U) (pb V) al (d aa) (d hVsm) p]
  abel
 have cy:=ae (pb U+pb V) bg
 simp only[bi,Ql,map_add,LinearMap.add_apply,ae (pb U) (d aa),ae (pb V) (d hVsm)] at cy
 have bt:(av G).inner p
   (QS a9 (b6 G) (pb U) (pb V) (pb U) p) (pb V p) =
   -(av G).inner p
    (QS a9 (b6 G) (pb U) (pb V) (pb V) p) (pb U p):=by linarith
 have aJ:a6 p (pb U p)=u:=by
  dsimp only[pb];rw[a1.pullback_eq,e2,Zl,cn,aU.2 hu]
 have aN:a6 p (pb V p)=v:=by
  dsimp only[pb];rw[a1.pullback_eq,eg,Zl,cn,aU.2 hv]
 have ct:⟪a3 G (J p) (gM G (J p) u v u),v⟫ =(av G).inner p
    (QS a9 (b6 G) (pb U) (pb V) (pb U) p) (pb V p):=by
  rw[<-da G p,ed G (d aa) (d hVsm) (d aa) p,aJ,aN]
 have aE:QL a9 (Ya a9 U V):=by
  have heq:Ya a9 U V=k U V-k V U :=funext fun q=>(ad.2.2.2.2.2.1 U V aa hVsm q).symm
  rw[heq];refine a1.smooth_vf_of_pullback ?_
  have hs:=ce
   ((b0 (d (ad.1 U V aa hVsm))).sub
    (b0 (d (ad.1 V U hVsm aa))))
  intro y;refine (hs y).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact Ja (fun w:KK a9 z=>(⟨z,w⟩:TangentBundle a9 (S2×S2))) (by
   have h1:pb (k U V-k V U) z=pb (k U V) z-pb (k V U) z:=by
    dsimp only[pb,Y9,Qm];rw[map_sub]
   have h2:b4 z (a6 z (pb (k U V) z))=pb (k U V) z:=b9 z _
   have h3:b4 z (a6 z (pb (k V U) z))=pb (k V U) z:=b9 z _
   change pb (k U V-k V U) z=b4 z (a6 z (pb (k U V) z)-a6 z (pb (k V U) z));rw[h1,map_sub,h2,h3])
 have bl:QS a9 (b6 G) (pb U) (pb V) (pb V) p =
   pb (QS a9 k U V V) p:=by
  dsimp only[QS]
  have am:Ya a9 (pb U) (pb V)=pb (Ya a9 U V) :=
   funext fun y=>(a1.pullback_mlieBracket aa hVsm y).symm
  rw[ab hVsm hVsm,ab aa (ad.1 V V hVsm hVsm),ab aa hVsm,ab hVsm (ad.1 U V aa hVsm),am,ab aE hVsm]
  dsimp only[pb];simp only[a1.pullback_eq,QS,map_sub]
 have d1:(av G).inner p
   (QS a9 (b6 G) (pb U) (pb V) (pb V) p) (pb U p) =
   G.inner (aW p) (QS a9 k U V V (aW p)) (U (aW p)):=by
  rw[bl];change G.inner (aW p) (ac (pb _ p)) (ac (pb U p)) = _;simp only[pb,a1.pullback_eq,ac,Zk]
 have aH:LinearIndependent R ![U (aW p),V (aW p)] :=
  Qp.2 fun g hg=>Qp.1 g3 g (by
   rw[YD] at hg ⊢;change g 0•U (aW p)+g 1•V (aW p)=0 at hg;change g 0•u+g 1•v=0
   have e1:ac (pb U p)=U (aW p):=by simp only[pb,a1.pullback_eq,ac,Zk]
   have e3:ac (pb V p)=V (aW p):=by simp only[pb,a1.pullback_eq,ac,Zk]
   have h0:g 0•pb U p+g 1•pb V p=0:=ac.injective (by
    rw[map_add,map_smul,map_smul,map_zero,e1,e3];exact hg)
   have h1:=Ja (a6 p) h0;rwa[map_add,map_smul,map_smul,map_zero,aJ,aN] at h1)
 have ao:=gR G (aW p) aH
 have c1:0<G.inner (aW p)
   (QS a9 k U V V (aW p)) (U (aW p)) :=
  (div_pos_iff_of_pos_right ao).1 (d2 (aW p) U V aa hVsm aH)
 rw[ct,bt,d1];linarith
lemma cG{g:R->R} {B:R} (k:KM g (Icc 0 1)) (d:∀ t∈Icc (0:R) 1,g t≤B):∫ t in (0:R)..1,g t≤B:=by
 simpa using Y0 (zero_le_one' R)
  (k.intervalIntegrable_of_Icc Kn) (KG (μ:=volume)) d
lemma dR{g:R->R} (_hg:KM g (Icc 0 1)) (h0:∀ t∈Icc (0:R) 1,0≤ g t):0≤∫ t in (0:R)..1,g t :=
 Y4 (zero_le_one' R) h0
lemma bT{f:R->E6} {a b B:R} (hab:a≤b) (hf:KM f (Icc a b)) (d:∀ t∈Icc a b,‖f t‖≤B) :
  ‖∫ t in a..b,f t‖≤B*(b-a):=by
 have h1:‖∫ t in a..b,f t‖≤∫ t in a..b,‖f t‖ :=Y5 hab
 have h2:∫ t in a..b,‖f t‖≤∫ _ in a..b,B :=Y0 hab (hf.norm.intervalIntegrable_of_Icc hab) KG d
 simpa[mul_comm] using h1.trans h2
lemma dX{g:R->R} (hg:KM g (Icc 0 1)) : (∫ t in (0:R)..1,g t)^2≤∫ t in (0:R)..1,g t^2:=by
 set μ:R:=∫ t in (0:R)..1,g t
 have ab:0≤∫ t in (0:R)..1,(g t-μ)^2 :=dR ((hg.sub JA).pow 2) fun t _ => JU _
 have d:(fun t=>(g t-μ)^2)=fun t=>(g t^2-2*μ*g t)+μ^2 :=funext fun t=>by ring
 have k:IntervalIntegrable (fun t=>g t^2) volume 0 1:=((hg.pow 2).intervalIntegrable_of_Icc Kn)
 have aa:IntervalIntegrable (fun t=>2*μ*g t) volume 0 1 :=
  ((continuousOn_const.mul hg).intervalIntegrable_of_Icc Kn)
 rw[d,ZX (k.sub aa) KG,ZY k aa,ZZ,intervalIntegral.integral_const] at ab
 simp only[Kl,Kg] at ab;nlinarith
def K6:Set E6 :=
 {z:E6 | ‖aL z‖∈Icc (1/2:R) (3/2)∧‖aC z‖∈Icc (1/2:R) (3/2)}
lemma aV:K6⊆W6:=fun z hz =>
 ⟨norm_ne_zero_iff.1 (by linarith[hz.1.1]),norm_ne_zero_iff.1 (by linarith[hz.2.1])⟩
lemma gd:IsCompact K6:=by
 refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
 ·exact ((isClosed_Icc.preimage (continuous_norm.comp aL.continuous)).inter
   (isClosed_Icc.preimage (continuous_norm.comp aC.continuous)))
 ·refine isBounded_iff_forall_norm_le.2 ⟨3,fun z hz => ?_⟩;have d:=d8 z
  nlinarith[hz.1.1,hz.1.2,hz.2.1,hz.2.2,JZ z]
lemma aj(p:S2×S2) : ZJ (J p) (1/2)⊆K6:=fun z hz=>by
 rw[ZK,K3] at hz;have h1:=ga (z-J p);have h2:=gb (z-J p)
 have d:=abs_norm_sub_norm_le (aL z) (aL (J p));have k:=abs_norm_sub_norm_le (aC z) (aC (J p))
 simp only[map_sub,df,dg,abs_le] at h1 h2 d k
 exact⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
lemma hH(G:QK a9 (bb×bb)) : ∃ M:R,1≤M ∧ (∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M) ∧
   (∀(p:S2×S2) {d k:E6},
    d∈ZJ (J p) (1/2) →
    k∈ZJ (J p) (1/2) →
    ‖O G d-O G k‖≤M*‖d-k‖ ∧
    ‖a3 G d-a3 G k‖≤M*‖d-k‖ ∧
    ‖a3 G k-a3 G d-fderiv R (a3 G) d (k-d)‖≤M*‖k-d‖^2):=by
 have hS:=aA G;have hA:=az G;have aF:=hS.fderiv_of_isOpen aR aS;have ag:=hA.fderiv_of_isOpen aR aS
 have am:=ag.fderiv_of_isOpen aR aS
 let aD:E6->R:=fun z =>1+‖O G z‖+‖fderiv R (O G) z‖ +
  ‖a3 G z‖+‖fderiv R (a3 G) z‖+‖fderiv R (fderiv R (a3 G)) z‖
 have af:KM aD K6:=fun z hz=>by
  have hn:∀{X:Type} [NormedAddCommGroup X][NormedSpace R X] {f:E6->X},
    KO f W6->ContinuousWithinAt (fun w=>‖f w‖) K6 z:=fun hf =>
   continuous_norm.continuousAt.comp_continuousWithinAt ((hf.continuousOn.mono aV) z hz)
  exact (((((continuousWithinAt_const.add (hn hS)).add (hn aF)).add (hn hA)).add (hn ag)).add (hn
    am))
 have an:∃ M:R,1≤M∧∀ z∈K6,
   ‖O G z‖≤M∧‖fderiv R (O G) z‖≤M ∧
   ‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M∧‖fderiv R (fderiv R (a3 G)) z‖≤M:=by
  obtain⟨B,hB⟩:=gd.exists_bound_of_continuousOn af;refine⟨max 1 B,le_max_left 1 B,fun z hz => ?_⟩
  have h:=(hB z hz).trans (le_max_right 1 B);set n1:R:=‖O G z‖;set n2:R:=‖fderiv R (O G) z‖
  set n3:R:=‖a3 G z‖;set n4:R:=‖fderiv R (a3 G) z‖;set n5:R:=‖fderiv R (fderiv R (a3 G)) z‖
  have h1:0≤n1 := @JZ _ _ (O G z);have h2:0≤n2 := @JZ _ _ (fderiv R (O G) z)
  have h3:0≤n3 := @JZ _ _ (a3 G z);have h4:0≤n4 := @JZ _ _ (fderiv R (a3 G) z)
  have h5:0≤n5 := @JZ _ _ (fderiv R (fderiv R (a3 G)) z);change ‖1+n1+n2+n3+n4+n5‖≤max 1 B at h
  rw[YV,JW (by linarith)] at h
  exact⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
 clear af aD;obtain⟨M,al,ab⟩:=an
 have hnn:∀ z:E6,0≤‖O G z‖∧0≤‖fderiv R (O G) z‖ ∧
   0≤‖a3 G z‖∧0≤‖fderiv R (a3 G) z‖∧0≤‖fderiv R (fderiv R (a3 G)) z‖ :=
  fun z=>⟨@JZ _ _ (O G z),@JZ _ _ (fderiv R (O G) z),
   @JZ _ _ (a3 G z),@JZ _ _ (fderiv R (a3 G) z),
   @JZ _ _ (fderiv R (fderiv R (a3 G)) z)⟩
 refine⟨M,al,fun z hz=>by
   exact⟨(ab z hz).1,(ab z hz).2.2.1,(ab z hz).2.2.2.1⟩,
  fun p {d k} h1 h2 => ?_⟩
 have hcb:=aj p;have aa:=convex_closedBall (J p) (1/2)
 have ak:‖O G d-O G k‖≤M*‖d-k‖ :=aa.norm_image_sub_le_of_norm_fderiv_le
   (fun z hz=>(hS.contDiffAt (aR.mem_nhds (aV (hcb hz)))).differentiableAt
    o)
   (fun z hz=>(ab z (hcb hz)).2.1)
   h2 h1
 have ah:‖a3 G d-a3 G k‖≤M*‖d-k‖ :=aa.norm_image_sub_le_of_norm_fderiv_le
   (fun z hz=>(hA.contDiffAt (aR.mem_nhds (aV (hcb hz)))).differentiableAt
    o)
   (fun z hz=>(ab z (hcb hz)).2.2.2.1)
   h2 h1
 have ae:∀ w∈ZJ (J p) (1/2),
   ‖fderiv R (a3 G) w-fderiv R (a3 G) d‖≤M*‖w-d‖:=fun w hw =>
  aa.norm_image_sub_le_of_norm_fderiv_le
   (fun z hz=>(ag.contDiffAt (aR.mem_nhds (aV (hcb hz)))).differentiableAt
    o)
   (fun z hz=>(ab z (hcb hz)).2.2.2.2)
   h1 hw
 have ap:‖a3 G k-a3 G d-fderiv R (a3 G) d (k-d)‖≤M*‖k-d‖^2:=by
  let g:E6->E6→L[R]E6:=fun z=>a3 G z-fderiv R (a3 G) d (z-d)
  have ao:∀ z∈ZJ (J p) (1/2),
    HasFDerivAt g (fderiv R (a3 G) z-fderiv R (a3 G) d) z:=fun z hz=>by
   have ha:=((hA.contDiffAt (aR.mem_nhds (aV (hcb hz)))).differentiableAt
    o).hasFDerivAt
   have hb:HasFDerivAt (fun w=>fderiv R (a3 G) d (w-d)) (fderiv R (a3 G) d) z :=
    ((fderiv R (a3 G) d).hasFDerivAt.comp z
     ((JN z).sub (JM d z))).congr_fderiv (by simp)
   exact ha.sub hb
  have ac:segment R d k⊆ZJ (J p) (1/2) :=aa.segment_subset h1 h2
  have ad:∀ z∈segment R d k,‖z-d‖≤‖k-d‖:=by
   rintro z ⟨a,b,ha,hb,hab,rfl⟩
   have:a•d+b•k-d=b•(k-d):=by
    rw[show a=1-b by linarith,sub_smul,Kg,Kh];abel
   rw[this,K1,YV,JV hb];exact mul_le_of_le_one_left (JZ _) (by linarith)
  have hm:=(convex_segment d k).norm_image_sub_le_of_norm_fderiv_le
   (fun z hz=>(ao z (ac hz)).differentiableAt)
   (fun z hz=>by
    rw[(ao z (ac hz)).fderiv]
    exact (ae z (ac hz)).trans
     (JQ (ad z hz) (by linarith[al])))
   (left_mem_segment R d k) (right_mem_segment R d k)
  have aG:g k-g d=a3 G k-a3 G d-fderiv R (a3 G) d (k-d):=by
   simp only[g,Kk,map_zero,Kl];abel
  rw[<-aG];simpa only [sq,Kd] using hm
 exact⟨ak,ah,ap⟩
abbrev d4:Type:=C(Icc (0:R) 1,E6)
def bd(v:d4) (t:R):E6:=v (Q7 0 1 Kn t)
lemma bF(v:d4):Continuous (bd v) :=v.continuous.comp QW
lemma dh(v:d4) {t:R} (ht:t∈Icc (0:R) 1) : bd v t=v ⟨t,ht⟩:=by simp[bd,Q8 zero_le_one ht]
lemma ds(v:d4) (t:R):‖bd v t‖≤‖v‖ :=Qs v _
def d0(p q:S2×S2) (v:d4) (t:R):E6 :=J p+t•(J q-J p) +
 (∫ s in (0:R)..t,bd v s)-t•(∫ s in (0:R)..1,bd v s)
def bP(p q:S2×S2) (v:d4) (t:R):E6 :=(J q-J p)+bd v t-∫ s in (0:R)..1,bd v s
lemma eu(p q:S2×S2) (v:d4):d0 p q v 0=J p:=by simp[d0]
lemma g7(p q:S2×S2) (v:d4):d0 p q v 1=J q:=by simp[d0]
lemma bA(p q:S2×S2) (v:d4) (t:R) : KQ (d0 p q v) (bP p q v t) t:=by
 have d:=bF v;have h1:KQ (fun τ:R=>J p+τ•(J q-J p)) (J q-J p) t:=by
  simpa using ((JK t).smul_const (J q-J p)).const_add (J p)
 have h2:KQ (fun τ:R=>∫ s in (0:R)..τ,bd v s) (bd v t) t :=Y7 (d.intervalIntegrable 0 t)
   (d.stronglyMeasurableAtFilter volume (nhds t)) d.continuousAt
 have k:KQ (fun τ:R=>τ•∫ s in (0:R)..1,bd v s)
   (∫ s in (0:R)..1,bd v s) t:=by
  simpa using (JK t).smul_const (∫ s in (0:R)..1,bd v s)
 exact (h1.add h2).sub k
lemma au(p q:S2×S2) (v:d4):Continuous (bP p q v) :=(continuous_const.add (bF v)).sub JE
lemma dC(p q:S2×S2) (v:d4) (t:R) : ‖bP p q v t‖≤‖J q-J p‖+2*‖v‖:=by
 have hi:‖∫ s in (0:R)..1,bd v s‖≤‖v‖:=by
  simpa using bT Kn (bF v).continuousOn
   fun s _ => ds v s
 have hv:=ds v t
 calc
  ‖(J q-J p)+bd v t-∫ s in (0:R)..1,bd v s‖
   ≤ ‖J q-J p‖+‖bd v t‖+‖∫ s in (0:R)..1,bd v s‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (K0 _ _) _)
  _ ≤ ‖J q-J p‖+2*‖v‖:=by linarith
lemma cQ(p q:S2×S2) (v:d4) {t:R} (ht:t∈Icc (0:R) 1) : ‖d0 p q v t-J p‖≤‖J q-J p‖+2*‖v‖:=by
 have d:∫ s in (0:R)..t,bP p q v s=d0 p q v t-d0 p q v 0 :=Y1 (fun s _ => bA p q v s)
   ((au p q v).intervalIntegrable 0 t)
 rw[eu] at d;rw[<-d]
 refine (bT ht.1 (au p q v).continuousOn
  fun s _ => dC p q v s).trans ?_
 have k:0≤‖J q-J p‖+2*‖v‖:=by positivity
 nlinarith[ht.1,ht.2]
def cD(G:QK a9 (bb×bb)) (p q:S2×S2) (v:d4):d4 :=if hmem:∀ s∈Icc (0:R) 1,d0 p q v s∈W6 then
  ⟨fun t=>∫ s in (0:R)..(t:R),
    O G (d0 p q v s) (bP p q v s) (bP p q v s),by
   have hg:KM
     (fun s=>O G (d0 p q v s) (bP p q v s) (bP p q v s)) (Icc 0 1) :=
    (((aA G).continuousOn.comp
     (fun s _ => (bA p q v s).continuousAt.continuousWithinAt) hmem).clm_apply
     (au p q v).continuousOn).clm_apply
     (au p q v).continuousOn
   let k:R->E6:=fun s =>
    let u:R:=Q7 0 1 Kn s
    O G (d0 p q v u) (bP p q v u) (bP p q v u)
   have d:Continuous k :=hg.comp_continuous (continuous_subtype_val.comp QW)
     fun s=>(Q7 0 1 Kn s).2
   have aa:Continuous (fun τ:R=>∫ s in (0:R)..τ,k s) :=continuous_iff_continuousAt.2 fun τ =>
     (Y7 (d.intervalIntegrable 0 τ)
      (d.stronglyMeasurableAtFilter volume (nhds τ)) d.continuousAt).continuousAt
   refine (aa.comp JG).congr fun t =>ZW fun s hs => ?_;rw[uIcc_of_le t.2.1] at hs
   have hu:(Q7 0 1 Kn s:R)=s:=by rw[Q8 Kn ⟨hs.1,hs.2.trans t.2.2⟩]
   simp only[hu]⟩
 else 0
lemma eh(G:QK a9 (bb×bb)) {M B:R} (_p:S2×S2) {d k w₁ w₂:E6} (hS1:‖O G d‖≤M)
  (aa:‖O G d-O G k‖≤M*‖d-k‖)
  (hw1:‖w₁‖≤B) (hw2:‖w₂‖≤B) (hM:0≤M) (hB:0≤B) :
  ‖O G d w₁ w₁-O G k w₂ w₂‖ ≤
   M*B^2*‖d-k‖+2*M*B*‖w₁-w₂‖:=by
 have heq:O G d w₁ w₁-O G k w₂ w₂ =(O G d-O G k) w₂ w₂ +
   O G d (w₁-w₂) w₁+O G d w₂ (w₁-w₂):=by
  simp[map_sub,sub_apply];abel
 have h1:‖(O G d-O G k) w₂ w₂‖≤M*B^2*‖d-k‖:=by
  calc
   ‖(O G d-O G k) w₂ w₂‖
    ≤ ‖O G d-O G k‖*‖w₂‖*‖w₂‖ :=Za _ _ _
   _ ≤ (M*‖d-k‖)*B*B:=by gcongr
   _ = M*B^2*‖d-k‖:=by ring
 have h2:‖O G d (w₁-w₂) w₁‖≤M*B*‖w₁-w₂‖:=by
  calc
   ‖O G d (w₁-w₂) w₁‖
    ≤ ‖O G d‖*‖w₁-w₂‖*‖w₁‖:=Za _ _ _
   _ ≤ M*‖w₁-w₂‖*B:=by gcongr
   _ = M*B*‖w₁-w₂‖:=by ring
 have h3:‖O G d w₂ (w₁-w₂)‖≤M*B*‖w₁-w₂‖:=by
  calc
   ‖O G d w₂ (w₁-w₂)‖
    ≤ ‖O G d‖*‖w₂‖*‖w₁-w₂‖:=Za _ _ _
   _ ≤ M*B*‖w₁-w₂‖:=by gcongr
 rw[heq]
 calc
  _ ≤ _ + _:=K0 _ _
  _ ≤ (_ + _) + _:=add_le_add_left (K0 _ _) _
  _ ≤ _:=by linarith
lemma ft(p₁ q₁ p₂ q₂:S2×S2) (v₁ v₂:d4) {t:R} (ht:t∈Icc (0:R) 1) : ‖bP p₁ q₁ v₁ t-bP p₂ q₂ v₂ t‖ ≤
   ‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖ ∧
  ‖d0 p₁ q₁ v₁ t-d0 p₂ q₂ v₂ t‖ ≤
   2*‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖:=by
 have hvi:‖∫ s in (0:R)..1,(bd v₁ s-bd v₂ s)‖≤‖v₁-v₂‖:=by
  simpa using bT Kn
   ((bF v₁).sub (bF v₂)).continuousOn
   fun s _ => ds (v₁-v₂) s
 have hc':‖bP p₁ q₁ v₁ t-bP p₂ q₂ v₂ t‖ ≤
   ‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖:=by
  have hd:bP p₁ q₁ v₁ t-bP p₂ q₂ v₂ t =((J q₁-J q₂)-(J p₁-J p₂)) +
    (bd (v₁-v₂) t-∫ s in (0:R)..1,(bd v₁ s-bd v₂ s)):=by
   rw[ZY ((bF v₁).intervalIntegrable 0 1) ((bF v₂).intervalIntegrable 0 1)]
   dsimp only[bP,bd,ContinuousMap.sub_apply];abel
  rw[hd]
  calc
   _ ≤ ‖(J q₁-J q₂)-(J p₁-J p₂)‖ +‖bd (v₁-v₂) t-∫ s in (0:R)..1,(bd v₁ s-bd v₂ s)‖ :=K0 _ _
   _ ≤ (‖J q₁-J q₂‖+‖J p₁-J p₂‖) +(‖bd (v₁-v₂) t‖+‖∫ s in (0:R)..1,(bd v₁ s-bd v₂ s)‖) :=
     add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
   _ ≤ _:=by linarith[ds (v₁-v₂) t]
 refine⟨hc',?_⟩
 have k:∫ s in (0:R)..t,(bP p₁ q₁ v₁ s-bP p₂ q₂ v₂ s) =
   (d0 p₁ q₁ v₁ t-d0 p₂ q₂ v₂ t)-(J p₁-J p₂):=by
  simpa[eu] using Y1
   (fun s _ => (bA p₁ q₁ v₁ s).sub (bA p₂ q₂ v₂ s))
   (((au p₁ q₁ v₁).sub (au p₂ q₂ v₂)).intervalIntegrable 0 t)
 have heq:d0 p₁ q₁ v₁ t-d0 p₂ q₂ v₂ t =
   (J p₁-J p₂)+∫ s in (0:R)..t,(bP p₁ q₁ v₁ s-bP p₂ q₂ v₂ s):=by
  rw[k];abel
 rw[heq];refine (K0 _ _).trans ?_
 have aa:‖∫ s in (0:R)..t,(bP p₁ q₁ v₁ s-bP p₂ q₂ v₂ s)‖ ≤
   (‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖)*(t-0) :=
  bT ht.1
  ((au p₁ q₁ v₁).sub (au p₂ q₂ v₂)).continuousOn
  fun s _ => by
   have hd:bP p₁ q₁ v₁ s-bP p₂ q₂ v₂ s =((J q₁-J q₂)-(J p₁-J p₂)) +
     (bd (v₁-v₂) s-∫ τ in (0:R)..1,(bd v₁ τ-bd v₂ τ)):=by
    rw[ZY ((bF v₁).intervalIntegrable 0 1) ((bF v₂).intervalIntegrable 0 1)]
    dsimp only[bP,bd,ContinuousMap.sub_apply];abel
   rw[hd]
   calc
    _ ≤ (‖J q₁-J q₂‖+‖J p₁-J p₂‖) +(‖bd (v₁-v₂) s‖+‖∫ τ in (0:R)..1,(bd v₁ τ-bd v₂ τ)‖) :=
      (K0 _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    _ ≤ ‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖:=by linarith[ds (v₁-v₂) s]
 have d:0≤‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖:=by positivity
 have ab:(‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖)*(t-0) ≤‖J p₁-J p₂‖+‖J q₁-J q₂‖+2*‖v₁-v₂‖ :=
  JT d (by linarith[ht.2])
 linarith[aa,ab]
lemma ik(G:QK a9 (bb×bb)) {M r₀ c₀:R} (aG:0<M) (ag:0<c₀) (an:4*r₀^2*(12*M+4*M^2/c₀)≤c₀/2)
  (bn:∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M)
  (aF:∀(p:S2×S2) {aa ab:E6},
   aa∈ZJ (J p) (1/2)->ab∈ZJ (J p) (1/2) →
   ‖O G aa-O G ab‖≤M*‖aa-ab‖ ∧
   ‖a3 G aa-a3 G ab‖≤M*‖aa-ab‖ ∧
   ‖a3 G ab-a3 G aa-fderiv R (a3 G) aa (ab-aa)‖≤M*‖ab-aa‖^2)
  (bl:∀(p:S2×S2) (ξ:E6),c₀*‖ξ‖^2≤⟪a3 G (J p) ξ,ξ⟫)
  {p q:S2×S2} (hpq:‖J q-J p‖≤ r₀)
  {γ γ' η η':R->E6} (hγd:∀ t:R,KQ γ (γ' t) t)
  (ao:∀ t∈Icc (0:R) 1,‖γ' t‖≤2*‖J q-J p‖∧‖γ t-J p‖≤2*‖J q-J p‖)
  (d:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (k:∀ t∈Icc (0:R) 1,J (a2 (γ t))=γ t)
  (am:∀ t∈Icc (0:R) 1,γ t∈ZJ (J p) (1/2))
  (aJ:∀ t∈Icc (0:R) 1,η t∈ZJ (J p) (1/2))
  (ah:∀ t∈Icc (0:R) 1,J (a2 (η t))=η t)
  (ac:∀ t∈Icc (0:R) 1,‖(η t-γ t)-aZ (γ t) (η t-γ t)‖≤‖η t-γ t‖^2)
  {t:R} (ht:t∈Icc (0:R) 1) :
  (3*c₀/4)*‖η' t-γ' t‖^2-(c₀/2)*‖η t-γ t‖^2 ≤⟪a3 G (η t) (η' t),η' t⟫ - ⟪a3 G (γ t) (γ' t),γ' t⟫ -
   2*⟪a3 G (γ t) (γ' t),η' t-γ' t⟫ -
   2*(⟪fderiv R (a3 G) (γ t) (γ' t) (γ' t),η t-γ t⟫ +
    ⟪a3 G (γ t) (O G (γ t) (γ' t) (γ' t)),η t-γ t⟫):=by
 let Kmin:R:=12*M+4*M^2/c₀;let h:R->E6:=fun s=>η s-γ s;let h':R->E6:=fun s=>η' s-γ' s
 let bh:R->R:=fun s=>⟪fderiv R (a3 G) (γ s) (γ' s) (γ' s) +
  a3 G (γ s) (O G (γ s) (γ' s) (γ' s)),h s⟫
 let ak:R->R:=fun s=>⟪a3 G (η s) (η' s),η' s⟫ - ⟪a3 G (γ s) (γ' s),γ' s⟫ -
  2*⟪a3 G (γ s) (γ' s),h' s⟫ - 2*bh s
 rw[<-Ji];change (3*c₀/4)*‖h' t‖^2-(c₀/2)*‖h t‖^2≤ak t;have aD:η' t=γ' t+h' t:=by simp[h']
 have bp:aZ (γ t) (γ' t)=γ' t:=by
  rw[<-k t ht];apply aU.2;have hd1:⟪aL (γ' t),aL (γ t)⟫ = 0:=by
   have hc:=aL.hasFDerivAt.comp_hasDerivAt t (hγd t)
   have hf:=(hc.inner R hc).hasDerivWithinAt (s:=Icc 0 1)
   have af:KP (fun _ : R=>(1:R)) 0 (Icc 0 1) t :=JL t (Icc 0 1) 1
   have heq:=(KF (zero_lt_one' R) t ht).eq_deriv (Icc 0 1) hf (af.congr
    (fun s hs=>by dsimp only[Z0];rw[Jg,(d s hs).1,QU])
    (by dsimp only[Z0];rw[Jg,(d t ht).1,QU]))
   change ⟪aL (γ t),aL (γ' t)⟫ + ⟪aL (γ' t),aL (γ t)⟫ = 0 at heq;rw[Jf] at heq;linarith
  have hd2:⟪aC (γ' t),aC (γ t)⟫ = 0:=by
   have hc:=aC.hasFDerivAt.comp_hasDerivAt t (hγd t)
   have hf:=(hc.inner R hc).hasDerivWithinAt (s:=Icc 0 1)
   have af:KP (fun _ : R=>(1:R)) 0 (Icc 0 1) t :=JL t (Icc 0 1) 1
   have heq:=(KF (zero_lt_one' R) t ht).eq_deriv (Icc 0 1) hf (af.congr
    (fun s hs=>by dsimp only[Z0];rw[Jg,(d s hs).2,QU])
    (by dsimp only[Z0];rw[Jg,(d t ht).2,QU]))
   change ⟪aC (γ t),aC (γ' t)⟫ + ⟪aC (γ' t),aC (γ t)⟫ = 0 at heq;rw[Jf] at heq;linarith
  have bj:((a2 (γ t)).1:E3)=aL (γ t):=by simpa[J,bs] using Ja aL (k t ht)
  have bk:((a2 (γ t)).2:E3)=aC (γ t):=by simpa[J,bu] using Ja aC (k t ht)
  exact⟨by rwa[bj],by rwa[bk]⟩
 have aH:2*⟪a3 G (γ t) (cu G (γ t) (γ' t) (γ' t)),h t⟫ =
   2*⟪fderiv R (a3 G) (γ t) (γ' t) (γ' t),aZ (γ t) (h t)⟫ -
   ⟪fderiv R (a3 G) (γ t) (aZ (γ t) (h t)) (γ' t),γ' t⟫:=by
  rw[co,bp];ring
 have al:⟪a3 G (γ t) (bG (γ t) (γ' t) (γ' t)),h t⟫ =⟪a3 G (γ t) (bG (γ t) (γ' t) (γ' t)),
    h t-aZ (γ t) (h t)⟫:=by
  have h0:⟪a3 G (γ t) (bG (γ t) (γ' t) (γ' t)),
    aZ (γ t) (h t)⟫ = 0 :=
   dG G (γ t)
    (by conv_lhs=>rw[<-k t ht];exact dA _ _ _)
    (f5 _ _)
  symm;rw[Jl,h0,Kl]
 set c:=γ t;set c':=γ' t;set n:=h t-aZ c (h t)
 have ad:ak t =⟪a3 G (η t) (h' t),h' t⟫ +2*⟪(a3 G (η t)-a3 G c) c',h' t⟫ +
   ⟪(a3 G (η t)-a3 G c-fderiv R (a3 G) c (h t)) c',c'⟫ +
   ⟪fderiv R (a3 G) c n c',c'⟫ -
   2*⟪fderiv R (a3 G) c c' c',n⟫ -
   2*⟪a3 G c (bG c c' c'),n⟫:=by
  have ap:⟪a3 G (η t) (h' t),c'⟫ = ⟪a3 G (η t) c',h' t⟫:=by rw[bX,Jf]
  have bi:⟪a3 G c (h' t),c'⟫ = ⟪a3 G c c',h' t⟫:=by rw[bX,Jf]
  have cr:⟪fderiv R (a3 G) c n c',c'⟫ =
    ⟪fderiv R (a3 G) c (h t) c',c'⟫ - ⟪fderiv R (a3 G) c (aZ c (h t)) c',c'⟫:=by
   simp only[n,map_sub,sub_apply,Jk]
  have ct:⟪fderiv R (a3 G) c c' c',n⟫ =
    ⟪fderiv R (a3 G) c c' c',h t⟫ - ⟪fderiv R (a3 G) c c' c',aZ c (h t)⟫:=by
   simp only[n,Jl]
  have hN:⟪a3 G c (bG c c' c'),h t⟫ =⟪a3 G c (bG c c' c'),n⟫:=al
  have hk:2*⟪a3 G c (cu G c c' c'),h t⟫ =2*⟪fderiv R (a3 G) c c' c',aZ c (h t)⟫ -
    ⟪fderiv R (a3 G) c (aZ c (h t)) c',c'⟫:=aH
  have bt:ak t=⟪a3 G (η t) (c'+h' t),c'+h' t⟫ - ⟪a3 G c c',c'⟫ -2*⟪a3 G c c',h' t⟫ -
    2*(⟪fderiv R (a3 G) c c' c',h t⟫ +
     (⟪a3 G c (bG c c' c'),h t⟫ - ⟪a3 G c (cu G c c' c'),h t⟫)):=by
   dsimp only[ak,bh,O,c,c'];rw[aD,sub_apply,sub_apply,map_sub,Ji,Jk]
  have c0:⟪a3 G (η t) (c'+h' t),c'+h' t⟫ =
    ⟪a3 G (η t) c',c'⟫ + 2*⟪a3 G (η t) c',h' t⟫ + ⟪a3 G (η t) (h' t),h' t⟫:=by
   rw[map_add,Ji,Jj,Jj,ap];ring
  have c1:⟪(a3 G (η t)-a3 G c) c',h' t⟫ =
    ⟪a3 G (η t) c',h' t⟫ - ⟪a3 G c c',h' t⟫:=by
   rw[sub_apply,Jk]
  have c2:⟪(a3 G (η t)-a3 G c-fderiv R (a3 G) c (h t)) c',c'⟫ =
    ⟪a3 G (η t) c',c'⟫ - ⟪a3 G c c',c'⟫ - ⟪fderiv R (a3 G) c (h t) c',c'⟫:=by
   rw[sub_apply,sub_apply,Jk,Jk]
  rw[bt,c0,c1,c2,cr,ct,hN]
  linear_combination hk
 have aE:c∈ZJ (J p) (1/2):=am t ht;have⟨_,hAc,hDAc⟩:=bn c (aj p aE)
 have⟨_,aI,htayA⟩:=aF p aE (aJ t ht);have hlipA':‖a3 G (η t)-a3 G c‖≤M*‖h t‖:=by
  rw[K2];exact aI.trans (by rw[K2 (η t)])
 have cx:‖n‖≤‖h t‖^2:=ac t ht;have bo:‖bG c c' c'‖≤2*‖c'‖^2:=by
  have cy:‖bG c c' c'‖^2=(‖aL c'‖^2)^2+(‖aC c'‖^2)^2:=by
   rw[d8,bI,bs,bu,K1,K1,(d t ht).1,(d t ht).2,Ka,Ka,Jg,Jg,YV,YV,abs_neg,abs_neg,
    JV (JU ‖aL c'‖),JV (JU ‖aC c'‖)]
  have h4:‖bG c c' c'‖^2≤(2*‖c'‖^2)^2:=by
   rw[cy,d8 c'];nlinarith[JU ‖aL c'‖,JU ‖aC c'‖,JS (JU ‖aL c'‖) (JU ‖aC c'‖)]
  nlinarith[JZ (bG c c' c'),JU ‖c'‖]
 have t1:c₀*‖h' t‖^2≤⟪a3 G (η t) (h' t),h' t⟫:=by
  rw[<-ah t ht];exact bl (a2 (η t)) (h' t)
 have t2 : |2*⟪(a3 G (η t)-a3 G c) c',h' t⟫| ≤
   (c₀/4)*‖h' t‖^2+(4*M^2/c₀)*‖c'‖^2*‖h t‖^2:=by
  have ha : |⟪(a3 G (η t)-a3 G c) c',h' t⟫| ≤ M*‖h t‖*‖c'‖*‖h' t‖:=by
   calc
    _ ≤ ‖a3 G (η t)-a3 G c‖*‖c'‖*‖h' t‖ :=(Jh _ _).trans
       (JR (Z9 _ _) (JZ _))
    _ ≤ M*‖h t‖*‖c'‖*‖h' t‖:=by gcongr
  have ae:c₀≠0:=Ku ag
  have ham:2*(M*‖h t‖*‖c'‖*‖h' t‖) ≤
    (c₀/4)*‖h' t‖^2+(4*M^2/c₀)*‖c'‖^2*‖h t‖^2:=by
   rw[<-sub_nonneg]
   have cc:(c₀/4)*‖h' t‖^2+(4*M^2/c₀)*‖c'‖^2*‖h t‖^2 -2*(M*‖h t‖*‖c'‖*‖h' t‖) =
     ((c₀/2)*‖h' t‖-2*M*‖c'‖*‖h t‖)^2/c₀:=by
    rw[eq_div_iff ae];have h4:(4*M^2/c₀)*c₀=4*M^2:=div_mul_cancel₀ _ ae
    linear_combination (‖c'‖^2*‖h t‖^2)*h4
   rw[cc];exact div_nonneg (JU _) ag.le
  rw[abs_mul,JW (by norm_num:(0:R)<2)];linarith
 have t3 : |⟪(a3 G (η t)-a3 G c-fderiv R (a3 G) c (h t)) c',c'⟫| ≤
   M*‖c'‖^2*‖h t‖^2:=by
  calc
   _ ≤ ‖a3 G (η t)-a3 G c-fderiv R (a3 G) c (h t)‖*‖c'‖*‖c'‖ :=(Jh _ _).trans
      (JR (Z9 _ _) (JZ _))
   _ ≤ (M*‖h t‖^2)*‖c'‖*‖c'‖:=by gcongr
   _ = M*‖c'‖^2*‖h t‖^2:=by ring
 have t4 : |⟪fderiv R (a3 G) c n c',c'⟫| ≤ M*‖c'‖^2*‖h t‖^2:=by
  calc
   _ ≤ ‖fderiv R (a3 G) c‖*‖n‖*‖c'‖*‖c'‖ :=(Jh _ _).trans
      (JR (Za _ _ _) (JZ _))
   _ ≤ M*‖h t‖^2*‖c'‖*‖c'‖:=by gcongr
   _ = M*‖c'‖^2*‖h t‖^2:=by ring
 have t5 : |2*⟪fderiv R (a3 G) c c' c',n⟫| ≤ 2*M*‖c'‖^2*‖h t‖^2:=by
  rw[abs_mul,JW (by norm_num:(0:R)<2)]
  have hb : |⟪fderiv R (a3 G) c c' c',n⟫| ≤ M*‖c'‖^2*‖h t‖^2:=by
   calc
    _ ≤ ‖fderiv R (a3 G) c‖*‖c'‖*‖c'‖*‖n‖ :=(Jh _ _).trans
       (JR (Za _ _ _) (JZ _))
    _ ≤ M*‖c'‖*‖c'‖*‖h t‖^2:=by gcongr
    _ = M*‖c'‖^2*‖h t‖^2:=by ring
  linarith
 have t6 : |2*⟪a3 G c (bG c c' c'),n⟫| ≤ 4*M*‖c'‖^2*‖h t‖^2:=by
  rw[abs_mul,JW (by norm_num:(0:R)<2)]
  have hb : |⟪a3 G c (bG c c' c'),n⟫| ≤ 2*M*‖c'‖^2*‖h t‖^2:=by
   calc
    _ ≤ ‖a3 G c‖*‖bG c c' c'‖*‖n‖ :=(Jh _ _).trans
       (JR (Z9 _ _) (JZ _))
    _ ≤ M*(2*‖c'‖^2)*‖h t‖^2:=by gcongr
    _ = 2*M*‖c'‖^2*‖h t‖^2:=by ring
  linarith
 have bg:‖c'‖^2≤4*r₀^2:=by
  have h1:‖c'‖≤2*r₀:=(ao t ht).1.trans (by linarith)
  calc
   ‖c'‖^2≤(2*r₀)^2:=JX (JZ _) h1 2
   _ = 4*r₀^2:=by ring
 have bm:Kmin*‖c'‖^2*‖h t‖^2≤(c₀/2)*‖h t‖^2:=by
  refine JR ?_ (JU _)
  calc
   Kmin*‖c'‖^2≤Kmin*(4*r₀^2) :=JQ bg (by positivity)
   _ = 4*r₀^2*Kmin:=by ring
   _ ≤ c₀/2:=an
 have aN:(3*c₀/4)*‖h' t‖^2-Kmin*‖c'‖^2*‖h t‖^2≤ak t:=by
  rw[ad];dsimp only[Kmin]
  linarith[neg_abs_le (2*⟪(a3 G (η t)-a3 G c) c',h' t⟫),
   neg_abs_le ⟪(a3 G (η t)-a3 G c-fderiv R (a3 G) c (h t)) c',c'⟫,
   neg_abs_le ⟪fderiv R (a3 G) c n c',c'⟫,
   le_abs_self (2*⟪fderiv R (a3 G) c c' c',n⟫),
   le_abs_self (2*⟪a3 G c (bG c c' c'),n⟫),
   JS (aG.le) (JS (JU ‖c'‖) (JU ‖h t‖))]
 linarith
lemma gy(G:QK a9 (bb×bb)) {M r₀ c₀:R} (bt:0<M) (c0:0<c₀) (bm:4*r₀^2*(12*M+4*M^2/c₀)≤c₀/2)
  (ew:∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M)
  (bp:∀(p:S2×S2) {aa ab:E6},
   aa∈ZJ (J p) (1/2)->ab∈ZJ (J p) (1/2) →
   ‖O G aa-O G ab‖≤M*‖aa-ab‖ ∧
   ‖a3 G aa-a3 G ab‖≤M*‖aa-ab‖ ∧
   ‖a3 G ab-a3 G aa-fderiv R (a3 G) aa (ab-aa)‖≤M*‖ab-aa‖^2)
  (en:∀(p:S2×S2) (ξ:E6),c₀*‖ξ‖^2≤⟪a3 G (J p) ξ,ξ⟫)
  {p q:S2×S2} (h5:‖J q-J p‖≤ r₀)
  {γ γ':R->E6} (d1:γ 0=J p) (d2:γ 1=J q)
  (hγd:∀ t:R,KQ γ (γ' t) t) (b3:Continuous γ')
  (cy:∀ t∈Icc (0:R) 1,KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t)
  (bn:∀ t∈Icc (0:R) 1,‖γ' t‖≤2*‖J q-J p‖∧‖γ t-J p‖≤2*‖J q-J p‖)
  (d:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (ae:∀ t∈Icc (0:R) 1,J (a2 (γ t))=γ t)
  (ag:∀ t∈Icc (0:R) 1,γ t∈W6)
  (bj:∀ t∈Icc (0:R) 1,γ t∈ZJ (J p) (1/2))
  (cc:KM (fun t=>⟪a3 G (γ t) (γ' t),γ' t⟫) (Icc 0 1))
  (η η':R->E6) (ao:KM η' (Icc 0 1))
  (bo:∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t)
  (dv:η 0=J p) (dw:η 1=J q)
  (ak:∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1)
  (bg:∀ t∈Icc (0:R) 1,‖η t-J p‖≤1/2) :
  (1/2:R)*∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫ ≤
   (1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫:=by
 let Kmin:R:=12*M+4*M^2/c₀;let h:R->E6:=fun t=>η t-γ t;let h':R->E6:=fun t=>η' t-γ' t
 have c1:∀ t∈Icc (0:R) 1,KP h (h' t) (Icc 0 1) t:=fun t ht =>(bo t ht).sub (hγd t).hasDerivWithinAt
 have bk:KM h (Icc 0 1):=fun t ht=>(c1 t ht).continuousWithinAt
 have af:KM h' (Icc 0 1):=ao.sub b3.continuousOn;have ct:h 0=0:=by simp[h,dv,d1]
 have fb:h 1=0:=by simp[h,dw,d2]
 have e2:KM η (Icc 0 1):=fun t ht=>(bo t ht).continuousWithinAt
 have bh:∀ t∈Icc (0:R) 1,η t∈ZJ (J p) (1/2):=fun t ht=>by
  rw[ZK,K3];exact bg t ht
 have e1:∀ t∈Icc (0:R) 1,η t∈W6:=fun t ht =>aV (aj p (bh t ht))
 have aG:∀ t∈Icc (0:R) 1,J (a2 (η t))=η t:=fun t ht=>by
  have⟨s1,s2⟩:=ak t ht;have n1:aL (η t)≠0:=norm_ne_zero_iff.1 (by linarith)
  have n2:aC (η t)≠0:=norm_ne_zero_iff.1 (by linarith)
  apply eM <;> simp[J,a2,bs,bu,bY,n1,n2,s1,s2]
 have am:∀ t∈Icc (0:R) 1,
   ‖h t-aZ (γ t) (h t)‖≤‖h t‖^2:=fun t ht=>by
  have h1:⟪aL (h t),aL (γ t)⟫ = -(1/2:R)*‖aL (h t)‖^2:=by
   have hs:‖aL (γ t)+aL (h t)‖^2=1:=by
    have:aL (γ t)+aL (h t)=aL (η t):=by simp[h]
    rw[this,(ak t ht).1,QU]
   rw[norm_add_sq_real,(d t ht).1,QU,Jf] at hs;linarith
  have h2:⟪aC (h t),aC (γ t)⟫ = -(1/2:R)*‖aC (h t)‖^2:=by
   have hs:‖aC (γ t)+aC (h t)‖^2=1:=by
    have:aC (γ t)+aC (h t)=aC (η t):=by simp[h]
    rw[this,(ak t ht).2,QU]
   rw[norm_add_sq_real,(d t ht).2,QU,Jf] at hs;linarith
  have h6:(bY (aL (γ t)):E3)=aL (γ t):=by simpa[J,a2,bs] using Ja aL (ae t ht)
  have h7:(bY (aC (γ t)):E3)=aC (γ t):=by simpa[J,a2,bu] using Ja aC (ae t ht)
  have h9:‖h t-aZ (γ t) (h t)‖^2 =
    |-(1/2:R)*‖aL (h t)‖^2| ^ 2 + |-(1/2:R)*‖aC (h t)‖^2| ^ 2:=by
   rw[d8];simp only[cL,h6,h7,map_sub,bs,bu,bK,sub_sub_cancel,K1,YV,h1,h2,(d t ht).1,(d t ht).2,Ka]
  have h4:‖h t-aZ (γ t) (h t)‖^2≤(‖h t‖^2)^2:=by
   rw[h9,d8 (h t)]
   nlinarith[JU ‖aL (h t)‖,JU ‖aC (h t)‖,JS (JU ‖aL (h t)‖) (JU ‖aC (h t)‖),
    sq_abs (-(1/2:R)*‖aL (h t)‖^2),
    sq_abs (-(1/2:R)*‖aC (h t)‖^2)]
  nlinarith[JZ (h t-aZ (γ t) (h t)),JU ‖h t‖]
 let al:R->R:=fun t =>⟪fderiv R (a3 G) (γ t) (γ' t) (γ' t) +
   a3 G (γ t) (O G (γ t) (γ' t) (γ' t)),h t⟫
 have aD:∀ t∈Icc (0:R) 1,
   KP (fun s=>⟪a3 G (γ s) (γ' s),h s⟫)
    (al t+⟪a3 G (γ t) (γ' t),h' t⟫) (Icc 0 1) t:=fun t ht=>by
  have eT:=(((az G).contDiffAt
   (aR.mem_nhds (ag t ht))).differentiableAt o).hasFDerivAt
  have hAc:=(eT.comp_hasDerivAt t (hγd t)).hasDerivWithinAt (s:=Icc 0 1)
  have hAc':=(hAc.clm_apply (cy t ht)).inner R (c1 t ht)
  exact hAc'.congr_deriv (by dsimp only[al,Z0];rw[Ke])
 have ah:KM (γ) (Icc 0 1) :=fun t _ => (hγd t).continuousAt.continuousWithinAt
 have k:KM (γ') (Icc 0 1):=b3.continuousOn
 have ad:KM al (Icc 0 1) :=((((((az G).fderiv_of_isOpen aR aS).continuousOn.comp
   ah ag).clm_apply k).clm_apply k).add
   (((az G).continuousOn.comp ah ag).clm_apply
    ((((aA G).continuousOn.comp ah ag).clm_apply k).clm_apply
     k))).inner bk
 have ac:KM (fun t=>⟪a3 G (γ t) (γ' t),h' t⟫) (Icc 0 1) :=
  (((az G).continuousOn.comp ah ag).clm_apply k).inner af
 have aJ:∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),h' t⟫ =
   -(∫ t in (0:R)..1,al t):=by
  have hf:∫ t in (0:R)..1,(al t+⟪a3 G (γ t) (γ' t),h' t⟫) =
    ⟪a3 G (γ 1) (γ' 1),h 1⟫ - ⟪a3 G (γ 0) (γ' 0),h 0⟫ :=
   Y2
    (by rw[uIcc_of_le Kn];exact fun t ht=>(aD t ht).continuousWithinAt)
    (fun t ht=>by
     rw[J2 Kn,max_eq_right Kn] at ht
     exact ((aD t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Kt ht.1 ht.2)).hasDerivWithinAt)
    ((ad.add ac).intervalIntegrable_of_Icc Kn)
  rw[ct,fb,Jp,Jp,Kk,ZX (ad.intervalIntegrable_of_Icc Kn) (ac.intervalIntegrable_of_Icc Kn)] at hf
  linarith
 have ap:KM (fun t=>⟪a3 G (η t) (η' t),η' t⟫) (Icc 0 1) :=
  (((az G).continuousOn.comp e2 e1).clm_apply ao).inner ao
 let bi:R->R:=fun t =>⟪a3 G (η t) (η' t),η' t⟫ - ⟪a3 G (γ t) (γ' t),γ' t⟫ -
  2*⟪a3 G (γ t) (γ' t),h' t⟫ - 2*al t
 have aF:∫ t in (0:R)..1,bi t =(∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫) -
   (∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫):=by
  have an:IntervalIntegrable (fun t=>⟪a3 G (η t) (η' t),η' t⟫) volume 0 1 :=
   ap.intervalIntegrable_of_Icc Kn
  have aI:IntervalIntegrable (fun t=>⟪a3 G (γ t) (γ' t),γ' t⟫) volume 0 1 :=
   cc.intervalIntegrable_of_Icc Kn
  have aH:IntervalIntegrable (fun t=>2*⟪a3 G (γ t) (γ' t),h' t⟫) volume 0 1 :=
   (ac.intervalIntegrable_of_Icc Kn).const_mul 2
  have g3:IntervalIntegrable (fun t=>2*al t) volume 0 1 :=
   (ad.intervalIntegrable_of_Icc Kn).const_mul 2
  change ∫ t in (0:R)..1,
   (((⟪a3 G (η t) (η' t),η' t⟫ - ⟪a3 G (γ t) (γ' t),γ' t⟫) -2*⟪a3 G (γ t) (γ' t),h' t⟫)-2*al t) = _
  rw[ZY ((an.sub aI).sub aH) g3,ZY (an.sub aI) aH,ZY an aI,ZZ,ZZ,aJ];ring
 have aN:∀ t∈Icc (0:R) 1,
   (3*c₀/4)*‖h' t‖^2-(c₀/2)*‖h t‖^2≤bi t:=fun t ht=>by
  have h0:=ik G bt c0 bm ew bp en h5 (η':=η') hγd bn d
   ae bj bh aG am ht
  have he:⟪fderiv R (a3 G) (γ t) (γ' t) (γ' t),h t⟫ +
    ⟪a3 G (γ t) (O G (γ t) (γ' t) (γ' t)),h t⟫ = al t :=
   (Ji _ _ _).symm
  dsimp only[bi,h,h'] at he ⊢;linarith
 have aE:(3*c₀/4)*(∫ t in (0:R)..1,‖h' t‖^2) -
   (c₀/2)*(∫ t in (0:R)..1,‖h t‖^2)≤∫ t in (0:R)..1,bi t:=by
  have cx:IntervalIntegrable (fun t=>(3*c₀/4)*‖h' t‖^2) volume 0 1 :=
   ((af.norm.pow 2).intervalIntegrable_of_Icc Kn).const_mul (3*c₀/4)
  have aH:IntervalIntegrable (fun t=>(c₀/2)*‖h t‖^2) volume 0 1 :=
   ((bk.norm.pow 2).intervalIntegrable_of_Icc Kn).const_mul (c₀/2)
  have bl:IntervalIntegrable bi volume 0 1 :=(((ap.sub cc).sub (continuousOn_const.mul ac)).sub
    (continuousOn_const.mul ad)).intervalIntegrable_of_Icc Kn
  have hm:=Y0 Kn (cx.sub aH) bl aN;rwa[ZY cx aH,ZZ,ZZ] at hm
 have hnn:0≤(3*c₀/4)*(∫ t in (0:R)..1,‖h' t‖^2) -
   (c₀/2)*(∫ t in (0:R)..1,‖h t‖^2):=by
  have c2:∫ t in (0:R)..1,‖h t‖^2≤∫ t in (0:R)..1,‖h' t‖^2:=by
   refine cG (bk.norm.pow 2) fun t ht => ?_
   have cr:∫ s in (0:R)..t,h' s=h t-h 0 :=Y2
     (by rw[uIcc_of_le ht.1];exact bk.mono (Icc_subset_Icc_right ht.2))
     (fun s hs=>by
      rw[J2 ht.1,max_eq_right ht.1] at hs
      exact ((c1 s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt
       (Kt hs.1 (lt_of_lt_of_le hs.2 ht.2))).hasDerivWithinAt)
     ((af.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
   rw[ct,Kl] at cr;have h3:‖h t‖≤∫ s in (0:R)..1,‖h' s‖:=by
    rw[<-cr];refine (Y5 ht.1).trans ?_
    have e3:IntervalIntegrable (fun s=>‖h' s‖) volume 0 t :=
     ((af.norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have eg:IntervalIntegrable (fun s=>‖h' s‖) volume t 1 :=
     ((af.norm.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    rw[<-Y3 e3 eg];linarith[Y4 (μ:=volume) ht.2 fun s (_ : s∈Icc t 1)=>JZ (h' s)]
   exact (JX (JZ _) h3 2).trans (dX af.norm)
  have fe:=dR (af.norm.pow 2) fun _ _ => JU _;have h1:=JQ c2 (show (0:R)≤c₀/2 by positivity)
  have h2:(0:R)≤(c₀/4)*(∫ t in (0:R)..1,‖h' t‖^2) :=JS (by positivity) fe
  linarith
 rw[aF] at aE;linarith
lemma gS(G:QK a9 (bb×bb)) {M δ r₀:R} (ac:0<M) (af:0<δ)
  (ao:∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M)
  (ak:∀(p:S2×S2) {d k:E6},
   d∈ZJ (J p) (1/2)->k∈ZJ (J p) (1/2) →
   ‖O G d-O G k‖≤M*‖d-k‖ ∧
   ‖a3 G d-a3 G k‖≤M*‖d-k‖ ∧
   ‖a3 G k-a3 G d-fderiv R (a3 G) d (k-d)‖≤M*‖k-d‖^2)
  (aa:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t∈Icc (0:R) 1,‖bP p q v t‖≤3*δ∧d0 p q v t∈ZJ (J p) (1/2))
  (ab:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t:Icc (0:R) 1,cD G p q v t=∫ s in (0:R)..(t:R),
    O G (d0 p q v s) (bP p q v s) (bP p q v s))
  {p₁ q₁ p₂ q₂:S2×S2} {v₁:d4}
  (h1:‖J q₁-J p₁‖≤ r₀) (h2':‖J q₂-J p₂‖≤ r₀) (hv1:‖v₁‖≤δ)
  (hdp':‖J p₂-J p₁‖<1/16) (am:r₀≤δ/2) (aG:δ≤1/8) :
  ‖cD G p₂ q₂ v₁-cD G p₁ q₁ v₁‖ ≤
   (2*M*(3*δ)^2+4*M*(3*δ)+1)*(‖J p₂-J p₁‖+‖J q₂-J q₁‖):=by
 let Cpq:R:=2*M*(3*δ)^2+4*M*(3*δ)+1;have al:0<Cpq:=by positivity
 refine (Qr _ (by positivity)).2 fun t => ?_
 change ‖cD G p₂ q₂ (v₁) t-cD G p₁ q₁ (v₁) t‖ ≤ _
 rw[ab p₂ q₂ (v₁) h2' hv1 t,ab p₁ q₁ (v₁) h1 hv1 t]
 have hc:∀(pa qa:S2×S2),‖J qa-J pa‖≤ r₀->KM
   (fun s=>O G (d0 pa qa (v₁) s) (bP pa qa (v₁) s)
    (bP pa qa (v₁) s)) (Icc 0 (t:R)):=fun pa qa aE =>
  ((((aA G).continuousOn.comp
   (fun s _ => (bA pa qa _ s).continuousAt.continuousWithinAt)
   fun s hs=>aV (aj pa
    (aa pa qa _ aE hv1 s hs).2)).clm_apply
   (au pa qa _).continuousOn).clm_apply
   (au pa qa _).continuousOn).mono (Icc_subset_Icc_right t.2.2)
 rw[<-ZY ((hc p₂ q₂ h2').intervalIntegrable_of_Icc t.2.1)
  ((hc p₁ q₁ h1).intervalIntegrable_of_Icc t.2.1)]
 refine (bT (B:=Cpq*(‖J p₂-J p₁‖+‖J q₂-J q₁‖)) t.2.1 ((hc p₂ q₂ h2').sub (hc p₁ q₁ h1)) fun s hs =>
   ?_).trans ?_
 ·have ad:s∈Icc (0:R) 1:=⟨hs.1,hs.2.trans t.2.2⟩;have⟨h2',_⟩:=aa p₂ q₂ _ h2' hv1 s ad
  have⟨h1',h1b⟩:=aa p₁ q₁ _ h1 hv1 s ad;have ah:d0 p₂ q₂ (v₁) s∈ZJ (J p₁) (1/2):=by
   rw[ZK,K3]
   calc
    ‖d0 p₂ q₂ (v₁) s-J p₁‖
     ≤ ‖d0 p₂ q₂ (v₁) s-J p₂‖+‖J p₂-J p₁‖ :=JY _ _ _
    _ ≤ (r₀+2*δ)+1/16 :=add_le_add ((cQ p₂ q₂ _ ad).trans (by linarith))
       hdp'.le
    _ ≤ 1/2:=by linarith
  have⟨hd',hdc⟩:=ft p₂ q₂ p₁ q₁ (v₁) (v₁) ad;simp only[Kk,norm_zero,K8,K5] at hd' hdc
  have ap:=eh G p₁ (ao _ (aj p₁ ah)).1
   (ak p₁ ah h1b).1 h2' h1' (Kr ac) (by positivity)
  calc
   _ ≤ M*(3*δ)^2*(2*‖J p₂-J p₁‖+‖J q₂-J q₁‖) +2*M*(3*δ)*(‖J p₂-J p₁‖+‖J q₂-J q₁‖) :=
     ap.trans (add_le_add (JQ hdc (by
        positivity))
      (JQ hd' (by positivity)))
   _ ≤ Cpq*(‖J p₂-J p₁‖+‖J q₂-J q₁‖):=by
     dsimp only[Cpq]
     nlinarith[JZ (J p₂-J p₁),JZ (J q₂-J q₁),JS (Kr ac) (JU (3*δ)),JS (Kr ac) (Kr af)]
 ·have aF:(t:R)-0≤1:=by linarith[t.2.2]
  have aD:0≤Cpq*(‖J p₂-J p₁‖+‖J q₂-J q₁‖) :=JS al.le (add_nonneg (JZ _) (JZ _))
  exact (JQ aF aD).trans (le_of_eq (Ka _))
lemma hI(G:QK a9 (bb×bb)) {M δ r₀:R} (aD:0<M) (al:0<δ) (aJ:δ≤1/8) (ak:r₀≤δ/2)
  (bj:∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M)
  (ap:∀(p:S2×S2) {d k:E6},
   d∈ZJ (J p) (1/2)->k∈ZJ (J p) (1/2) →
   ‖O G d-O G k‖≤M*‖d-k‖ ∧
   ‖a3 G d-a3 G k‖≤M*‖d-k‖ ∧
   ‖a3 G k-a3 G d-fderiv R (a3 G) d (k-d)‖≤M*‖k-d‖^2)
  {sV:S2×S2->S2×S2->d4}
  (aa:∀{p q:S2×S2},‖J q-J p‖≤ r₀->‖sV p q‖≤δ∧cD G p q (sV p q)=sV p q)
  (ag:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t∈Icc (0:R) 1,‖bP p q v t‖≤3*δ∧d0 p q v t∈ZJ (J p) (1/2))
  (ad:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t:Icc (0:R) 1,cD G p q v t=∫ s in (0:R)..(t:R),
    O G (d0 p q v s) (bP p q v s) (bP p q v s))
  (ah:∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
   ∀{v₁ v₂:d4},‖v₁‖≤δ->‖v₂‖≤δ →
    ‖cD G p q v₁-cD G p q v₂‖≤(1/2:R)*‖v₁-v₂‖) :
  KM (fun pq:(S2×S2)×(S2×S2)=>sV pq.1 pq.2) {pq | ‖J pq.2-J pq.1‖≤ r₀}:=by
 let D:Set ((S2×S2)×(S2×S2)):={pq | ‖J pq.2-J pq.1‖≤ r₀}
 have af:KM (fun pq:(S2×S2)×(S2×S2)=>sV pq.1 pq.2) D:=by
  intro ⟨p₁,q₁⟩ (h1:‖J q₁-J p₁‖≤ r₀);rw[Metric.continuousWithinAt_iff];intro ε hε
  have⟨hv1,hfp1⟩:=aa h1;let Cpq:R:=2*M*(3*δ)^2+4*M*(3*δ)+1;have an:0<Cpq:=by positivity
  let η:R:=min (1/16) (ε/(8*Cpq));have aN:0<η:=KB (by norm_num) (by positivity)
  have ae:Continuous J:=ay.continuous
  have aH:∀ᶠ pq:(S2×S2)×(S2×S2) in nhds (p₁,q₁),
    ‖J pq.1-J p₁‖<η∧‖J pq.2-J q₁‖<η:=by
   obtain⟨b3,aF,h1⟩:=ZR.1 (ae.continuousAt (x:=p₁)) η aN
   obtain⟨bg,aG,h2⟩:=ZR.1 (ae.continuousAt (x:=q₁)) η aN
   refine Metric.eventually_nhds_iff.2 ⟨min b3 bg,KB aF aG,fun pq aE => ?_⟩
   rw[Prod.dist_eq,max_lt_iff] at aE;simp only[<-K3]
   exact⟨h1 (aE.1.trans_le (KA _ _)),h2 (aE.2.trans_le (Kz _ _))⟩
  obtain⟨ρ,bm,am⟩:=Metric.mem_nhds_iff.1 aH;refine⟨ρ,bm,fun pq h2 hdist => ?_⟩
  rcases pq with ⟨p₂,q₂⟩;have h2':‖J q₂-J p₂‖≤ r₀:=h2;obtain⟨bk,hdq⟩:=am hdist
  have⟨hv2,hfp2⟩:=aa h2'
  have bp:‖sV p₂ q₂-sV p₁ q₁‖≤(1/2:R)*‖sV p₂ q₂-sV p₁ q₁‖ +
    ‖cD G p₂ q₂ (sV p₁ q₁)-cD G p₁ q₁ (sV p₁ q₁)‖:=by
   have hl:‖cD G p₂ q₂ (sV p₂ q₂)-cD G p₂ q₂ (sV p₁ q₁)‖ ≤
     (1/2:R)*‖sV p₂ q₂-sV p₁ q₁‖:=ah p₂ q₂ h2' hv2 hv1
   have bi:=JY (cD G p₂ q₂ (sV p₂ q₂))
    (cD G p₂ q₂ (sV p₁ q₁)) (cD G p₁ q₁ (sV p₁ q₁))
   conv_lhs at bi=>rw[hfp2,hfp1]
   linarith
  have bh:‖cD G p₂ q₂ (sV p₁ q₁)-cD G p₁ q₁ (sV p₁ q₁)‖ ≤Cpq*(‖J p₂-J p₁‖+‖J q₂-J q₁‖) :=
   gS G aD al bj ap ag ad h1 h2' hv1
    (lt_of_lt_of_le bk (KA _ _)) ak aJ
  have bo:Cpq*(‖J p₂-J p₁‖+‖J q₂-J q₁‖)<ε/4:=by
   have bt:η≤ε/(8*Cpq):=Kz _ _;have aI:‖J p₂-J p₁‖+‖J q₂-J q₁‖<2*(ε/(8*Cpq)):=by linarith
   have bn:Cpq*(2*(ε/(8*Cpq)))=ε/4:=by
    have bl:Cpq≠0:=Ku an;rw[show 2*(ε/(8*Cpq))=(ε/4)/Cpq by ring,J4 _ bl]
   linarith[mul_lt_mul_of_pos_left aI an]
  rw[K3];linarith
 exact af
lemma i3(G:QK a9 (bb×bb)) {M δ r₀:R} (ao:0<M) (ae:0<δ) (aN:δ≤1/8) (bj:64*M*δ≤1) (aF:r₀≤δ/2)
  (aG:∀ z∈K6,‖O G z‖≤M∧‖a3 G z‖≤M∧‖fderiv R (a3 G) z‖≤M)
  (aE:∀(p:S2×S2) {ab ad:E6},
   ab∈ZJ (J p) (1/2)->ad∈ZJ (J p) (1/2) →
   ‖O G ab-O G ad‖≤M*‖ab-ad‖ ∧
   ‖a3 G ab-a3 G ad‖≤M*‖ab-ad‖ ∧
   ‖a3 G ad-a3 G ab-fderiv R (a3 G) ab (ad-ab)‖≤M*‖ad-ab‖^2) :
  ∃ sV:S2×S2->S2×S2->d4,
   (∀{p q:S2×S2},‖J q-J p‖≤ r₀->‖sV p q‖≤δ∧cD G p q (sV p q)=sV p q) ∧
   (∀{p q:S2×S2},‖J q-J p‖≤ r₀->∀{v:d4},‖v‖≤δ->cD G p q v=v->v=sV p q) ∧
   KM (fun pq:(S2×S2)×(S2×S2)=>sV pq.1 pq.2) {pq | ‖J pq.2-J pq.1‖≤ r₀}:=by
 have d:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t∈Icc (0:R) 1,‖bP p q v t‖≤3*δ ∧
    d0 p q v t∈ZJ (J p) (1/2):=by
  intro p q v aa hv t ht;refine⟨(dC p q v t).trans (by linarith),?_⟩
  rw[ZK,K3];exact (cQ p q v ht).trans (by linarith)
 have k:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t:Icc (0:R) 1,cD G p q v t=∫ s in (0:R)..(t:R),
    O G (d0 p q v s) (bP p q v s) (bP p q v s):=by
  intro p q v aa hv t
  have hmem:∀ s∈Icc (0:R) 1,d0 p q v s∈W6:=fun s hs =>aV (aj p (d p q v aa hv s hs).2)
  simp only[cD,dif_pos hmem];rfl
 have ak:∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
   MapsTo (cD G p q) (ZJ 0 δ) (ZJ 0 δ):=by
  intro p q aa v hv;rw[ZK,dist_zero_right] at hv ⊢;refine (Qr _ (Kr ae)).2 fun t => ?_
  rw[k p q v aa hv t]
  have hmem:∀ s∈Icc (0:R) 1,d0 p q v s∈W6:=fun s hs =>aV (aj p (d p q v aa hv s hs).2)
  have hg:KM
    (fun s=>O G (d0 p q v s) (bP p q v s) (bP p q v s)) (Icc 0 (t:R)) :=
   ((((aA G).continuousOn.comp
    (fun s _ => (bA p q v s).continuousAt.continuousWithinAt) hmem).clm_apply
    (au p q v).continuousOn).clm_apply
    (au p q v).continuousOn).mono (Icc_subset_Icc_right t.2.2)
  refine (bT (B:=9*M*δ^2) t.2.1 hg fun s hs => ?_).trans ?_
  ·have am:s∈Icc (0:R) 1:=⟨hs.1,hs.2.trans t.2.2⟩;have⟨hc',hcb⟩:=d p q v aa hv s am
   have hS:=(aG _ (aj p hcb)).1
   calc
    ‖O G (d0 p q v s) (bP p q v s) (bP p q v s)‖
     ≤ ‖O G (d0 p q v s)‖*‖bP p q v s‖*‖bP p q v s‖ :=Za _ _ _
    _ ≤ M*(3*δ)*(3*δ):=by gcongr
    _ = 9*M*δ^2:=by ring
  ·have h9:9*M*δ≤1:=by linarith
   have bi:(t:R)-0≤1:=by linarith[t.2.2]
   calc
    9*M*δ^2*((t:R)-0)≤9*M*δ^2*1:=by gcongr
    _ = (9*M*δ)*δ:=by ring
    _ ≤ 1*δ:=by gcongr
    _ = δ:=Kb δ
 have af:∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
   ∀ v₁∈ZJ (0:d4) δ,∀ v₂∈ZJ (0:d4) δ,
    ‖cD G p q v₁-cD G p q v₂‖≤(1/2:R)*‖v₁-v₂‖:=by
  intro p q aa v₁ ag v₂ ah;rw[ZK,dist_zero_right] at ag ah
  refine (Qr _ (by positivity)).2 fun t => ?_
  change ‖cD G p q v₁ t-cD G p q v₂ t‖ ≤ _;rw[k p q v₁ aa ag t,k p q v₂ aa ah t]
  have al:∀ v:d4,‖v‖≤δ->KM
    (fun s=>O G (d0 p q v s) (bP p q v s) (bP p q v s)) (Icc 0 (t:R)) :=
   fun v hv=>((((aA G).continuousOn.comp
    (fun s _ => (bA p q v s).continuousAt.continuousWithinAt)
    fun s hs=>aV (aj p
     (d p q v aa hv s hs).2)).clm_apply
    (au p q v).continuousOn).clm_apply
    (au p q v).continuousOn).mono (Icc_subset_Icc_right t.2.2)
  rw[<-ZY ((al v₁ ag).intervalIntegrable_of_Icc t.2.1)
   ((al v₂ ah).intervalIntegrable_of_Icc t.2.1)]
  refine (bT (B:=(1/2:R)*‖v₁-v₂‖) t.2.1
   ((al v₁ ag).sub (al v₂ ah)) fun s hs => ?_).trans ?_
  ·have am:s∈Icc (0:R) 1:=⟨hs.1,hs.2.trans t.2.2⟩;have⟨h1',h1b⟩:=d p q v₁ aa ag s am
   have⟨h2',h2b⟩:=d p q v₂ aa ah s am;have⟨hd',hdc⟩:=ft p q p q v₁ v₂ am
   simp only[Kk,norm_zero,K8,K7] at hd' hdc
   have bg:=eh G p (aG _ (aj p h1b)).1
    (aE p h1b h2b).1 h1' h2' (Kr ao) (by positivity)
   have aH:M*(3*δ)^2*2+2*M*(3*δ)*2≤1/2:=by
    have aJ:δ≤1:=by linarith
    have:M*δ*δ≤M*δ:=JT (JS ao.le ae.le) aJ
    nlinarith
   calc
    _ ≤ M*(3*δ)^2*(2*‖v₁-v₂‖)+2*M*(3*δ)*(2*‖v₁-v₂‖) :=
      bg.trans (add_le_add (JQ hdc (by
        positivity))
       (JQ hd' (by positivity)))
    _ = (M*(3*δ)^2*2+2*M*(3*δ)*2)*‖v₁-v₂‖:=by ring
    _ ≤ (1/2:R)*‖v₁-v₂‖ :=JR aH (JZ _)
  ·have bi:(t:R)-0≤1:=by linarith[t.2.2]
   nlinarith[JZ (v₁-v₂),t.2.1]
 have ap:∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
   ∃ v∈ZJ (0:d4) δ,cD G p q v=v:=by
  intro p q aa
  have hK:ContractingWith (1/2)
    ((ak p q aa).restrict (cD G p q) _ _) :=
   ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y=>by
    rw[Subtype.dist_eq,Subtype.dist_eq,K3,K3]
    push_cast;exact af p q aa x.1 x.2 y.1 y.2⟩
  obtain⟨x,hx,hfp,_⟩:=ContractingWith.exists_fixedPoint' (s:=ZJ (0:d4) δ)
   Metric.isClosed_closedBall.isComplete (ak p q aa) hK
   (ZL ae.le) (edist_ne_top _ _)
  exact⟨x,hx,hfp.eq⟩
 let sV (p q:S2×S2):d4 :=if h:‖J q-J p‖≤ r₀ then (ap p q h).choose else 0
 have ac:∀{p q:S2×S2} (h:‖J q-J p‖≤ r₀),
   ‖sV p q‖≤δ∧cD G p q (sV p q)=sV p q:=fun {p q} h=>by
  simp only[sV,dif_pos h];have hs:=(ap p q h).choose_spec;exact⟨by simpa[ZK] using hs.1,hs.2⟩
 have aD:∀{p q:S2×S2} (h:‖J q-J p‖≤ r₀) {v:d4},
   ‖v‖≤δ->cD G p q v=v->v=sV p q:=by
  intro p q h v hv bh;have⟨hs1,hs2⟩:=ac h
  have aI:=af p q h v (by simpa[ZK] using hv)
   (sV p q) (by simpa[ZK] using hs1)
  rw[bh,hs2] at aI;exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith[JZ (v-sV p q)]))
 let sc (p q:S2×S2):R->E6:=d0 p q (sV p q);let sc' (p q:S2×S2):R->E6:=bP p q (sV p q)
 let sE (p q:S2×S2):R :=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (sc p q t) (sc' p q t),sc' p q t⟫
 exact⟨sV,ac,aD,
  hI G ao ae aN aF aG aE ac d k
   (fun p q aa {_ _} h1 h2=>af p q aa _
    (by rwa[ZK,dist_zero_right]) _
    (by rwa[ZK,dist_zero_right]))⟩
lemma gz(G:QK a9 (bb×bb)) {c c':R->E6} (d:E6→L[R]E3) (ak:∀ t:R,KQ c (c' t) t) (af:Continuous c')
  (aF:∀ t∈Icc (0:R) 1,KP c' (O G (c t) (c' t) (c' t)) (Icc 0 1) t)
  (an:∀ t∈Icc (0:R) 1,c t∈W6)
  (ah:∀ t∈Icc (0:R) 1,‖d (c' t)‖≤1/2)
  (aI:‖d (c 0)‖=1) (aJ:‖d (c 1)‖=1)
  (b3:∀ z ξ,⟪d (bG z ξ ξ),d z⟫ = -‖d ξ‖^2*‖d z‖^2)
  (aN:∀ z∈W6,∀ ξ,⟪d (cu G z ξ ξ),d z⟫ = 0) :
  ∀ t∈Icc (0:R) 1,‖d (c t)‖=1:=by
 let f:R->R:=fun t=>⟪d (c t),d (c t)⟫ - 1;let f':R->R:=fun t=>2*⟪d (c' t),d (c t)⟫
 have aD:f 0=0:=by simp only[f,Jg,aI,QU,Kk]
 have bi:f 1=0:=by simp only[f,Jg,aJ,QU,Kk]
 have al:∀ t:R,KQ f (f' t) t:=fun t=>by
  have hc:=d.hasFDerivAt.comp_hasDerivAt t (ak t)
  refine (hc.inner R hc).sub_const 1 |>.congr_deriv ?_;simp only[f',Z0,Jf (d (c t))];ring
 have hdf':∀ t∈Icc (0:R) 1,
   KP f' (-2*‖d (c' t)‖^2*f t) (Icc 0 1) t:=fun t ht=>by
  have hc:=(d.hasFDerivAt.comp_hasDerivAt t (ak t)).hasDerivWithinAt (s:=Icc 0 1)
  have hc':=d.hasFDerivAt.comp_hasDerivWithinAt t (aF t ht)
  refine ((hc'.inner R hc).const_mul 2).congr_deriv ?_
  simp only[Z0,f,O,sub_apply,map_sub,Jk,b3,aN _ (an t ht),Kl,Jg];ring
 have ao:∀ t∈Icc (0:R) 1,KP (fun s=>f s*f' s)
   (f' t^2-2*‖d (c' t)‖^2*f t^2) (Icc 0 1) t:=fun t ht =>
  ((al t).hasDerivWithinAt.mul (hdf' t ht)).congr_deriv (by ring)
 have bh:Continuous c:=continuous_iff_continuousAt.2 fun t=>(ak t).continuousAt
 have k:Continuous f':=continuous_const.mul
  ((d.continuous.comp af).inner (d.continuous.comp bh))
 have ac:Continuous f:=continuous_iff_continuousAt.2 fun t=>(al t).continuousAt
 have aG:∀ t∈Icc (0:R) 1,f t^2≤∫ s in (0:R)..1,f' s^2:=fun t ht=>by
  have hi:=Y1 (fun s _ => al s)
   (k.intervalIntegrable 0 t)
  rw[aD,Kl] at hi;have ap : |f t| ≤ ∫ s in (0:R)..1,|f' s|:=by
   rw[<-hi];refine (Y6 ht.1).trans ?_
   rw[<-Y3 (k.abs.intervalIntegrable 0 t) (k.abs.intervalIntegrable t 1)]
   have bj:(0:R)≤∫ s in t..1,|f' s| :=Y4 ht.2 fun s (_ : s∈Icc t 1)=>abs_nonneg (f' s);linarith
  have bk:=(JX (abs_nonneg _) ap 2).trans (dX k.abs.continuousOn);simpa only [sq_abs] using bk
 have ab:IntervalIntegrable (fun s=>f' s^2) volume 0 1:=(k.pow 2).intervalIntegrable 0 1
 have aa:IntervalIntegrable (fun s=>2*‖d (c' s)‖^2*f s^2) volume 0 1 :=
  ((continuous_const.mul ((d.continuous.comp af).norm.pow 2)).mul (ac.pow 2)).intervalIntegrable 0
    1
 have ag:∫ s in (0:R)..1,(f' s^2-2*‖d (c' s)‖^2*f s^2) =f 1*f' 1-f 0*f' 0 :=Y2
   (by rw[uIcc_of_le Kn];exact (ac.mul k).continuousOn)
   (fun t ht=>by
    rw[J2 Kn,max_eq_right Kn] at ht
    exact ((ao t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Kt ht.1 ht.2)).hasDerivWithinAt)
   (ab.sub aa)
 rw[aD,bi,K9,K9,Kk,ZY ab aa,sub_eq_zero] at ag
 have ad:∫ s in (0:R)..1,f s^2≤∫ s in (0:R)..1,f' s^2 :=cG (ac.pow 2).continuousOn aG
 have ae:∫ s in (0:R)..1,2*‖d (c' s)‖^2*f s^2 ≤
   (1/2:R)*∫ s in (0:R)..1,f' s^2:=by
  have h1:∫ s in (0:R)..1,2*‖d (c' s)‖^2*f s^2 ≤∫ s in (0:R)..1,(1/2:R)*f s^2 :=Y0 Kn aa
    ((continuous_const.mul (ac.pow 2)).intervalIntegrable 0 1) fun s hs =>
    JR (by have h:=ah s hs;have hn:=JZ (d (c' s));nlinarith)
     (JU _)
  rw[ZZ] at h1;exact h1.trans (JQ ad (by norm_num))
 have am:∫ s in (0:R)..1,f' s^2=0:=by
  have bj:(0:R)≤∫ s in (0:R)..1,f' s^2 :=dR (k.pow 2).continuousOn fun s _ => JU (f' s)
  have hle:∫ s in (0:R)..1,f' s^2≤(1/2:R)*∫ s in (0:R)..1,f' s^2:=by
   refine (le_of_eq ?_).trans ae;exact ag
  linarith
 intro t ht;have aH:f t^2≤0:=by rw[<-am];exact aG t ht
 have aE:f t=0:=sq_eq_zero_iff.1 (le_antisymm aH (JU _));have bm:‖d (c t)‖^2=1:=by
  rw[<-Jg];change ⟪d (c t),d (c t)⟫ - 1=0 at aE;linarith
 have hn:=JZ (d (c t));nlinarith
lemma g1(G:QK a9 (bb×bb)) : ∃(r₀ c₀ C₀:R) (d sc':S2×S2->S2×S2->R->E6) (sE:S2×S2->S2×S2->R),
   0< r₀∧r₀≤1/16∧0<c₀∧c₀≤C₀ ∧
   KM (fun pq:(S2×S2)×(S2×S2)=>sE pq.1 pq.2)
     {pq | ‖J pq.2-J pq.1‖≤ r₀} ∧
   ∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
     d p q 0=J p∧d p q 1=J q ∧
     (∀ t:R,KQ (d p q) (sc' p q t) t) ∧
     Continuous (sc' p q) ∧
     (∀ t∈Icc (0:R) 1,
       KP (sc' p q) (O G (d p q t) (sc' p q t) (sc' p q t)) (Icc 0 1) t) ∧
     (∀ t∈Icc (0:R) 1,‖sc' p q t‖≤2*‖J q-J p‖ ∧‖d p q t-J p‖≤2*‖J q-J p‖) ∧
     (∀ t∈Icc (0:R) 1,‖aL (d p q t)‖=1∧‖aC (d p q t)‖=1) ∧
     (∀ t∈Icc (0:R) 1,d (bJ p) (bJ q) t = -d p q t ∧sc' (bJ p) (bJ q) t = -sc' p q t) ∧
     sE p q=(1/2:R)*∫ t in (0:R)..1,
       ⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫ ∧
     (c₀/2)*‖J q-J p‖^2≤sE p q ∧
     sE p q≤2*C₀*‖J q-J p‖^2 ∧
     (∀(η η':R->E6),KM η' (Icc 0 1) →
       (∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t) →
       η 0=J p->η 1=J q →
       (∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1) →
       (∀ t∈Icc (0:R) 1,‖η t-J p‖≤1/2) →
       sE p q≤(1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫):=by
 obtain⟨c₀,C₀,am,ew,ct⟩:=iu G;obtain⟨M,hM1,bp,aE⟩:=hH G;have ag:0<M:=by linarith
 let δ:R:=min (1/8) (1/(64*M));have aG:0<δ:=KB (by norm_num) (by positivity)
 have h6:δ≤1/8:=KA _ _;have h7:64*M*δ≤1:=by
  have:δ≤1/(64*M):=Kz _ _
  exact (JQ this (by positivity)).trans (by field_simp;rfl)
 let Kmin:R:=12*M+4*M^2/c₀;have aD:0<Kmin:=by positivity
 let r₀:R:=min (δ/2) (√(c₀/(8*Kmin)));have al:0< r₀:=KB (KD aG) (YY.2 (by positivity))
 have ap:r₀≤δ/2:=KA _ _;have bk:r₀≤1/16:=ap.trans (by linarith)
 have bt:4*r₀^2*Kmin≤c₀/2:=by
  have h1:r₀^2≤c₀/(8*Kmin) :=(JX (Kr al) (Kz _ _) 2).trans
     (YX (by positivity)).le
  have h2:=JR (JQ h1 (by norm_num:(0:R)≤4))
   (Kr aD)
  refine h2.trans (le_of_eq ?_);field_simp;ring
 obtain⟨sV,ae,b3,aN⟩ :=i3 G ag aG h6 h7 ap bp aE
 have k:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t∈Icc (0:R) 1,‖bP p q v t‖≤3*δ ∧d0 p q v t∈ZJ (J p) (1/2):=fun p q v ad hv t ht =>
  ⟨(dC p q v t).trans (by linarith),by
   rw[ZK,K3];exact (cQ p q v ht).trans (by linarith)⟩
 have aa:∀(p q:S2×S2) (v:d4),‖J q-J p‖≤ r₀->‖v‖≤δ →
   ∀ t:Icc (0:R) 1,cD G p q v t=∫ s in (0:R)..(t:R),
     O G (d0 p q v s) (bP p q v s) (bP p q v s):=fun p q v ad hv t=>by
  have hmem:∀ s∈Icc (0:R) 1,d0 p q v s∈W6:=fun s hs =>aV (aj p (k p q v ad hv s hs).2)
  simp only[cD,dif_pos hmem];rfl
 let d (p q:S2×S2):R->E6:=d0 p q (sV p q);let sc' (p q:S2×S2):R->E6:=bP p q (sV p q)
 let sE (p q:S2×S2):R :=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫
 let D:Set ((S2×S2)×(S2×S2)):={pq | ‖J pq.2-J pq.1‖≤ r₀}
 have aJ:KM (fun pq:(S2×S2)×(S2×S2)=>sE pq.1 pq.2) D:=by
  intro ⟨p₁,q₁⟩ (h1:‖J q₁-J p₁‖≤ r₀);rw[Metric.continuousWithinAt_iff];intro ε hε;have⟨hv1,_⟩:=ae h1
  let Ce:R:=M*(3*δ)^2+2*M*(3*δ)+1;have hc:0<Ce:=by positivity
  let η:R:=min (1/16) (ε/(6*Ce));have dw:0<η:=KB (by norm_num) (by positivity)
  have hnb1':∀ᶠ pq:(S2×S2)×(S2×S2) in nhdsWithin (p₁,q₁) D,
     sV pq.1 pq.2∈ZS (sV p₁ q₁) η :=
   (aN (p₁,q₁) h1).tendsto (ZP (sV p₁ q₁) dw)
  rw[eventually_nhdsWithin_iff] at hnb1'
  have ha:∀ᶠ pq:(S2×S2)×(S2×S2) in nhds (p₁,q₁),
     J pq.1∈ZS (J p₁) η :=
   ((ay.continuous.comp continuous_fst).continuousAt
     (x:=(p₁,q₁))).tendsto (ZP (J p₁) dw)
  have hb:∀ᶠ pq:(S2×S2)×(S2×S2) in nhds (p₁,q₁),
     J pq.2∈ZS (J q₁) η :=
   ((ay.continuous.comp continuous_snd).continuousAt
     (x:=(p₁,q₁))).tendsto (ZP (J q₁) dw)
  obtain⟨ρ,hL,c0⟩:=Metric.mem_nhds_iff.1 (hnb1'.and (ha.and hb));refine⟨ρ,hL,?_⟩
  rintro⟨p₂,q₂⟩ (h2:‖J q₂-J p₂‖≤ r₀) hdist;rcases c0 hdist with ⟨hl,hd,hk⟩
  have hdv':‖sV p₂ q₂-sV p₁ q₁‖<η:=by simpa[ZO,dist_eq_norm] using hl h2
  have hdp':‖J p₂-J p₁‖<η:=by simpa[ZO,dist_eq_norm] using hd
  have hdq':‖J q₂-J q₁‖<η:=by simpa[ZO,dist_eq_norm] using hk
  have⟨hv2,_⟩:=ae h2
  have aI:∀(pa qa:S2×S2),‖J qa-J pa‖≤ r₀->‖sV pa qa‖≤δ →
     KM (fun t=>⟪a3 G (d pa qa t) (sc' pa qa t),sc' pa qa t⟫) (Icc 0 1) :=
   fun pa qa hB hF =>((((az G).continuousOn.comp
       (fun t _ => (bA pa qa _ t).continuousAt.continuousWithinAt)
       fun t ht=>aV (aj pa
         (k pa qa _ hB hF t ht).2)).clm_apply
       (au pa qa _).continuousOn).inner (au pa qa _).continuousOn)
  rw[YW];dsimp only[sE]
  rw[<-mul_sub,<-ZY ((aI p₂ q₂ h2 hv2).intervalIntegrable_of_Icc Kn)
   ((aI p₁ q₁ h1 hv1).intervalIntegrable_of_Icc Kn),abs_mul,JW (by norm_num:(0:R)<1/2)]
  have en : |∫ t in (0:R)..1,
     (⟪a3 G (d p₂ q₂ t) (sc' p₂ q₂ t),sc' p₂ q₂ t⟫ -
      ⟪a3 G (d p₁ q₁ t) (sc' p₁ q₁ t),sc' p₁ q₁ t⟫)| ≤
     Ce*(2*‖J p₂-J p₁‖+‖J q₂-J q₁‖+2*‖sV p₂ q₂-sV p₁ q₁‖):=by
   refine (Y6 Kn).trans
     (cG ((aI p₂ q₂ h2 hv2).sub (aI p₁ q₁ h1 hv1)).abs fun t ht => ?_)
   have⟨h2',_⟩:=k p₂ q₂ _ h2 hv2 t ht;have⟨h1',h1b⟩:=k p₁ q₁ _ h1 hv1 t ht
   have e2:d p₂ q₂ t∈ZJ (J p₁) (1/2):=by
     rw[ZK,K3]
     calc
       ‖d p₂ q₂ t-J p₁‖
         ≤ ‖d p₂ q₂ t-J p₂‖+‖J p₂-J p₁‖ :=JY _ _ _
       _ ≤ (r₀+2*δ)+1/16 :=add_le_add ((cQ p₂ q₂ _ ht).trans (by linarith))
           ((Kr hdp').trans (KA _ _))
       _ ≤ 1/2:=by linarith
   have⟨hd',hdc⟩:=ft p₂ q₂ p₁ q₁ (sV p₂ q₂) (sV p₁ q₁) ht
   set D0:=2*‖J p₂-J p₁‖+‖J q₂-J q₁‖+2*‖sV p₂ q₂-sV p₁ q₁‖
   have hR:‖sc' p₂ q₂ t-sc' p₁ q₁ t‖≤D0 :=hd'.trans (by dsimp only[D0];linarith[JZ (J p₂-J p₁)])
   have hC:⟪a3 G (d p₂ q₂ t) (sc' p₂ q₂ t),sc' p₂ q₂ t⟫ -
       ⟪a3 G (d p₁ q₁ t) (sc' p₁ q₁ t),sc' p₁ q₁ t⟫ =
       ⟪(a3 G (d p₂ q₂ t)-a3 G (d p₁ q₁ t)) (sc' p₂ q₂ t),sc' p₂ q₂ t⟫ +
       ⟪a3 G (d p₁ q₁ t) (sc' p₂ q₂ t-sc' p₁ q₁ t),sc' p₂ q₂ t⟫ +
       ⟪a3 G (d p₁ q₁ t) (sc' p₁ q₁ t),sc' p₂ q₂ t-sc' p₁ q₁ t⟫:=by
     simp[inner_sub_left,inner_sub_right,map_sub,sub_apply]
   have h4 : |⟪(a3 G (d p₂ q₂ t)-a3 G (d p₁ q₁ t)) (sc' p₂ q₂ t),sc' p₂ q₂ t⟫| ≤
       M*(3*δ)^2*D0:=by
     calc
       _ ≤ ‖(a3 G (d p₂ q₂ t)-a3 G (d p₁ q₁ t)) (sc' p₂ q₂ t)‖*‖sc' p₂ q₂ t‖ :=Jh _ _
       _ ≤ ‖a3 G (d p₂ q₂ t)-a3 G (d p₁ q₁ t)‖*‖sc' p₂ q₂ t‖*‖sc' p₂ q₂ t‖ :=JR (Z9 _ _) (JZ _)
       _ ≤ (M*D0)*(3*δ)*(3*δ):=by
          gcongr;exact (aE p₁ e2 h1b).2.1.trans (JQ hdc (Kr ag))
       _ = M*(3*δ)^2*D0:=by ring
   have hA1:=(bp _ (aj p₁ h1b)).2.1
   have ht2 : |⟪a3 G (d p₁ q₁ t) (sc' p₂ q₂ t-sc' p₁ q₁ t),sc' p₂ q₂ t⟫| ≤
       M*(3*δ)*D0:=by
     calc
       _ ≤ ‖a3 G (d p₁ q₁ t)‖*‖sc' p₂ q₂ t-sc' p₁ q₁ t‖*‖sc' p₂ q₂ t‖ :=(Jh _ _).trans
           (JR (Z9 _ _) (JZ _))
       _ ≤ M*D0*(3*δ):=by gcongr
       _ = M*(3*δ)*D0:=by ring
   have ht3 : |⟪a3 G (d p₁ q₁ t) (sc' p₁ q₁ t),sc' p₂ q₂ t-sc' p₁ q₁ t⟫| ≤
       M*(3*δ)*D0:=by
     calc
       _ ≤ ‖a3 G (d p₁ q₁ t)‖*‖sc' p₁ q₁ t‖*‖sc' p₂ q₂ t-sc' p₁ q₁ t‖ :=(Jh _ _).trans
           (JR (Z9 _ _) (JZ _))
       _ ≤ M*(3*δ)*D0:=by gcongr
   rw[hC];have hM:0≤D0:=by positivity
   refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
   refine (show _ ≤ (M*(3*δ)^2+2*M*(3*δ))*D0 by linarith).trans ?_
   dsimp only[Ce];nlinarith
  have hlt:Ce*(2*‖J p₂-J p₁‖+‖J q₂-J q₁‖ +
     2*‖sV p₂ q₂-sV p₁ q₁‖)<ε:=by
   have hX:η≤ε/(6*Ce):=Kz _ _
   calc
     _ < Ce*(5*(ε/(6*Ce))) :=mul_lt_mul_of_pos_left (by linarith) hc
     _ = (5/6:R)*ε:=by field_simp
     _ < ε:=by linarith
  linarith
 refine⟨r₀,c₀,C₀,d,sc',sE,al,bk,am,ew,aJ,fun p q ad => ?_⟩;have⟨hvδ,hfp⟩:=ae ad
 have ac:∀ s∈Icc (0:R) 1,d p q s∈W6:=fun s hs =>aV (aj p (k p q _ ad hvδ s hs).2)
 have bi:∀ t∈Icc (0:R) 1,
   KP (sc' p q) (O G (d p q t) (sc' p q t) (sc' p q t)) (Icc 0 1) t:=by
  intro t ht
  let g:R->E6:=fun s =>
   let u:R:=Q7 0 1 Kn s
   O G (d p q u) (sc' p q u) (sc' p q u)
  have g3:KM (fun s=>O G (d p q s) (sc' p q s) (sc' p q s)) (Icc 0 1) :=(((aA G).continuousOn.comp
     (fun s _ => (bA p q _ s).continuousAt.continuousWithinAt) ac).clm_apply
     (au p q _).continuousOn).clm_apply (au p q _).continuousOn
  have hg:Continuous g :=g3.comp_continuous (continuous_subtype_val.comp QW)
     fun s=>(Q7 0 1 Kn s).2
  have eT:KQ (fun τ=>(J q-J p)+(∫ s in (0:R)..τ,g s) -
     ∫ s in (0:R)..1,bd (sV p q) s) (g t) t:=by
   simpa using ((Y7 (hg.intervalIntegrable 0 t)
     (hg.stronglyMeasurableAtFilter volume (nhds t)) hg.continuousAt).const_add
     (J q-J p)).sub_const (∫ s in (0:R)..1,bd (sV p q) s)
  have hgt:g t=O G (d p q t) (sc' p q t) (sc' p q t):=by simp only[g,Q8 Kn ht]
  rw[hgt] at eT;refine eT.hasDerivWithinAt.congr (fun τ hτ => ?_) ?_
  ·have aI:∀ r (hr:r∈Icc (0:R) 1),
       sc' p q r=(J q-J p+∫ s in (0:R)..r,g s) -
         ∫ s in (0:R)..1,bd (sV p q) s:=fun r hr=>by
     dsimp only[sc',bP];rw[dh _ hr,<-hfp,aa p q _ ad hvδ ⟨r,hr⟩]
     have hi:(∫ s in (0:R)..r,g s) =∫ s in (0:R)..r,O G (d p q s) (sc' p q s) (sc' p q s) :=
       ZW fun s hs=>by
         rw[uIcc_of_le hr.1] at hs;simp only[g,Q8 Kn ⟨hs.1,hs.2.trans hr.2⟩]
     rw[hi]
   exact aI τ hτ
  ·dsimp only[sc',bP];rw[dh _ ht,<-hfp,aa p q _ ad hvδ ⟨t,ht⟩]
   have hi:(∫ s in (0:R)..t,g s) =∫ s in (0:R)..t,O G (d p q s) (sc' p q s) (sc' p q s) :=
     ZW fun s hs=>by
       rw[uIcc_of_le ht.1] at hs;simp only[g,Q8 Kn ⟨hs.1,hs.2.trans ht.2⟩]
   rw[hi]
 have af:∀ t∈Icc (0:R) 1,‖sc' p q t‖≤2*‖J q-J p‖ ∧
   ‖d p q t-J p‖≤2*‖J q-J p‖:=by
  have hK:‖sV p q‖≤M*(‖J q-J p‖+2*‖sV p q‖)^2:=by
   rw[<-hfp];refine (Qr _ (by positivity)).2 fun t => ?_
   rw[aa p q _ ad hvδ t]
   have hg:KM (fun s=>O G (d p q s) (sc' p q s) (sc' p q s))
       (Icc 0 (t:R)) :=
     ((((aA G).continuousOn.comp
       (fun s _ => (bA p q _ s).continuousAt.continuousWithinAt) ac).clm_apply
       (au p q _).continuousOn).clm_apply
       (au p q _).continuousOn).mono (Icc_subset_Icc_right t.2.2)
   refine (bT (B:=M*(‖J q-J p‖+2*‖sV p q‖)^2) t.2.1 hg fun s hs => ?_).trans ?_
   · have hS:=(bp _ (aj p
       (k p q _ ad hvδ s ⟨hs.1,hs.2.trans t.2.2⟩).2)).1
     have hc':=dC p q (sV p q) s
     calc
       _ ≤ ‖O G (d p q s)‖*‖sc' p q s‖*‖sc' p q s‖ :=Za _ _ _
       _ ≤ M*(‖J q-J p‖+2*‖sV p q‖) *(‖J q-J p‖+2*‖sV p q‖):=by gcongr
       _ = M*(‖J q-J p‖+2*‖sV p q‖)^2:=by ring
   · have h4:(t:R)-0≤1:=by linarith[t.2.2]
     simpa only [hfp] using JT (JS (Kr ag) (JU _)) h4
  have hD:‖sV p q‖≤(1/2:R)*‖J q-J p‖:=by
   have h1:M*(‖J q-J p‖+2*‖sV p q‖)≤3*M*δ:=by
     have:‖J q-J p‖+2*‖sV p q‖≤3*δ:=by linarith
     exact (JQ this (Kr ag)).trans (le_of_eq (by ring))
   have h2:3*M*δ≤1/8:=by linarith
   have h3:‖sV p q‖≤(1/8:R)*(‖J q-J p‖+2*‖sV p q‖):=by
     calc
       ‖sV p q‖≤(M*(‖J q-J p‖+2*‖sV p q‖)) *
          (‖J q-J p‖+2*‖sV p q‖):=by
          refine hK.trans (le_of_eq ?_);ring
       _ ≤ (1/8:R)*(‖J q-J p‖+2*‖sV p q‖) :=JR (h1.trans h2)
           (add_nonneg (JZ _) (JS zero_le_two (JZ _)))
   have d2:=JZ (sV p q);have dv:=JZ (J q-J p);linarith[h3,d2,dv]
  exact fun t ht =>⟨(dC p q _ t).trans (by linarith),
    (cQ p q _ ht).trans (by linarith)⟩
 have ak:∀ t∈Icc (0:R) 1,‖aL (d p q t)‖=1∧‖aC (d p q t)‖=1:=by
  have bh:∀(pr:E6→L[R]E3)
     (c1:‖pr (J p)‖=1) (c2:‖pr (J q)‖=1)
     (cr:∀ z ξ,⟪pr (bG z ξ ξ),pr z⟫ = -‖pr ξ‖^2*‖pr z‖^2)
     (cc:∀ z∈W6,∀ ξ,⟪pr (cu G z ξ ξ),pr z⟫ = 0)
     (bm:∀ ξ,‖pr ξ‖≤‖ξ‖),
     ∀ t∈Icc (0:R) 1,‖pr (d p q t)‖=1:=fun pr c1 c2 cr cc bm =>
   gz G pr (bA p q _) (au p q _) bi ac
     (fun s hs=>(bm _).trans ((af s hs).1.trans (by linarith)))
     (by simpa only [d,eu] using c1) (by simpa only [d,g7] using c2) cr cc
  have h1:=bh aL (df p) (df q)
   (fun z ξ=>by simp[bI,bs,inner_smul_left])
   (fun z hz ξ=>by
     have bj:=Ja aL (dM G z ξ ξ);simp only[cL,bs,bK,sub_eq_self] at bj
     have h0:⟪aL (cu G z ξ ξ),(bY (aL z):E3)⟫ = 0 :=(smul_eq_zero.1 bj).resolve_right (d7 _)
     simp only[bY,dif_neg hz.1,Jn] at h0
     exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hz.1)))
   ga
  have h2:=bh aC (dg p) (dg q)
   (fun z ξ=>by simp[bI,bu,inner_smul_left])
   (fun z hz ξ=>by
     have bj:=Ja aC (dM G z ξ ξ);simp only[cL,bu,bK,sub_eq_self] at bj
     have h0:⟪aC (cu G z ξ ξ),(bY (aC z):E3)⟫ = 0 :=(smul_eq_zero.1 bj).resolve_right (d7 _)
     simp only[bY,dif_neg hz.2,Jn] at h0
     exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hz.2)))
   gb
  exact fun t ht=>⟨h1 t ht,h2 t ht⟩
 have ah:∀ t∈Icc (0:R) 1,J (a2 (d p q t))=d p q t:=fun t ht=>by
  have⟨h1,h2⟩:=ak t ht;have d2:aL (d p q t)≠0:=norm_ne_zero_iff.1 (by linarith)
  have dv:aC (d p q t)≠0:=norm_ne_zero_iff.1 (by linarith)
  apply eM <;> simp[J,a2,bs,bu,bY,d2,dv,h1,h2]
 have h5:∀ t∈Icc (0:R) 1,d (bJ p) (bJ q) t = -d p q t ∧
   sc' (bJ p) (bJ q) t = -sc' p q t:=by
  have hpq':‖J (bJ q)-J (bJ p)‖≤ r₀:=by
   simpa only [cd,show -J q - -J p = -(J q-J p) by abel,norm_neg] using ad
  have aF:∀ s:R,d0 (bJ p) (bJ q) (-sV p q) s = -d p q s:=fun s=>by
   have he:bd (-sV p q) = -bd (sV p q):=rfl
   simp only[d0,d,cd,he,Pi.neg_apply,intervalIntegral.integral_neg,Kh,Ki];abel
  have ao:∀ s:R,bP (bJ p) (bJ q) (-sV p q) s = -sc' p q s:=fun s=>by
   have he:bd (-sV p q) = -bd (sV p q):=rfl
   simp only[bP,sc',cd,he,Pi.neg_apply,intervalIntegral.integral_neg];abel
  have bl : -sV p q=sV (bJ p) (bJ q):=by
   refine b3 hpq' (by simpa only [norm_neg] using hvδ) ?_
   ext t;rw[aa (bJ p) (bJ q) (-sV p q) hpq' (by simpa using hvδ) t]
   simp only[aF,ao,ContinuousMap.neg_apply]
   have heq:∀ s∈uIcc (0:R) (t:R),
       O G (-d p q s) (-sc' p q s) (-sc' p q s) =
         -(O G (d p q s) (sc' p q s) (sc' p q s)):=fun s hs=>by
     rw[uIcc_of_le t.2.1] at hs;rw[gc G (ac s ⟨hs.1,hs.2.trans t.2.2⟩)];simp[map_neg]
   rw[ZW heq,intervalIntegral.integral_neg,<-aa p q (sV p q) ad hvδ t,hfp]
  intro t _
  exact⟨by dsimp only[d];rw[<-bl,aF],
        by
          dsimp only[sc'];rw[<-bl,ao]⟩
 have cx:KM (fun t=>⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫) (Icc 0 1) :=(((az G).continuousOn.comp
   (fun t _ => (bA p q _ t).continuousAt.continuousWithinAt) ac).clm_apply
   (au p q _).continuousOn).inner (au p q _).continuousOn
 have eg:(c₀/2)*‖J q-J p‖^2≤sE p q:=by
  have fb:∫ t in (0:R)..1,sc' p q t=J q-J p:=by
   simpa[d,eu,g7] using Y1
     (fun t _ => bA p q _ t) ((au p q _).intervalIntegrable 0 1)
  have hn:‖J q-J p‖^2≤∫ t in (0:R)..1,‖sc' p q t‖^2:=by
   rw[<-fb]
   exact (JX (JZ _)
     (Y5 Kn) 2).trans
     (dX (au p q _).norm.continuousOn)
  have d1:∫ t in (0:R)..1,c₀*‖sc' p q t‖^2 ≤
     ∫ t in (0:R)..1,⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫ :=
   Y0 Kn
     ((continuous_const.mul ((au p q _).norm.pow 2)).intervalIntegrable 0 1)
     (cx.intervalIntegrable_of_Icc Kn) fun t ht=>by
     rw[<-ah t ht];exact (ct (a2 (d p q t)) (sc' p q t)).1
  rw[ZZ] at d1;dsimp only[sE];linarith[JQ hn (Kr am)]
 have e3:sE p q≤2*C₀*‖J q-J p‖^2:=by
  have h9:0≤C₀:=Kr (lt_of_lt_of_le am ew)
  have h1:∫ t in (0:R)..1,⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫ ≤4*C₀*‖J q-J p‖^2 :=
   cG cx fun t ht=>by
     have hm:⟪a3 G (d p q t) (sc' p q t),sc' p q t⟫ ≤ C₀*‖sc' p q t‖^2:=by
       rw[<-ah t ht];exact (ct (a2 (d p q t)) (sc' p q t)).2
     have hc':=(af t ht).1
     calc
       _ ≤ C₀*(2*‖J q-J p‖)^2 :=hm.trans (JQ
           (JX (JZ _) hc' 2) h9)
       _ = 4*C₀*‖J q-J p‖^2:=by ring
  dsimp only[sE];linarith
 have cy:∀(η η':R->E6),KM η' (Icc 0 1) →
   (∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t) →
   η 0=J p->η 1=J q →
   (∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1) →
   (∀ t∈Icc (0:R) 1,‖η t-J p‖≤1/2) →
   sE p q≤(1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫ :=
  gy G ag am bt bp aE (fun r ξ=>(ct r ξ).1)
   ad (eu p q _) (g7 p q _) (bA p q _) (au p q _) bi af ak ah
   ac (fun t ht=>(k p q _ ad hvδ t ht).2) cx
 exact⟨eu _ _ _,g7 _ _ _,bA _ _ _,au _ _ _,
  bi,af,ak,h5,rfl,eg,e3,cy⟩
lemma aB{z:E6} (h:‖aL z‖=1∧‖aC z‖=1) : J (a2 z)=z:=by
 have h1:aL z≠0:=fun h0=>by simp[h0] at h
 have h2:aC z≠0:=fun h0=>by simp[h0] at h
 apply eM <;> simp[J,a2,bY,h1,h2,h.1,h.2,bs,bu]
lemma c6{z:E6} (h:‖aL z‖=1∧‖aC z‖=1):z∈K6 :=
 ⟨⟨by norm_num [h.1],by norm_num [h.1]⟩,by norm_num [h.2],by norm_num [h.2]⟩
lemma fl{z w:E6} (h:‖aL z‖=1∧‖aC z‖=1) (hw:‖w‖≤1/2) : z+w∈K6:=by
 have hr:=aj (a2 z);rw[aB h] at hr;exact hr (by simpa[ZK,dist_eq_norm] using hw)
lemma bf{c:R->E6} {v:E6} {t:R} (ht:t∈Icc (0:R) 1) (hu:∀ τ∈Icc (0:R) 1,‖aL (c τ)‖=1∧‖aC (c τ)‖=1)
  (hc:KP c v (Icc 0 1) t):aX (a2 (c t)) v:=by
 have aa:=KF (zero_lt_one' R) t ht;have h1:⟪aL v,aL (c t)⟫ = 0:=by
  have hd1:=(aL.hasFDerivAt.comp_hasDerivWithinAt t hc).inner R
   (aL.hasFDerivAt.comp_hasDerivWithinAt t hc)
  have k:KP (fun τ=>⟪aL (c τ),aL (c τ)⟫) 0 (Icc 0 1) t :=(JL t (Icc 0 1) (1:R)).congr
    (fun τ hτ=>by rw[Jg,(hu τ hτ).1,QU])
    (by rw[Jg,(hu t ht).1,QU])
  have heq:=aa.eq_deriv (Icc 0 1) hd1 k;change ⟪aL (c t),aL v⟫ + ⟪aL v,aL (c t)⟫ = 0 at heq
  rw[Jf] at heq;linarith
 have h2:⟪aC v,aC (c t)⟫ = 0:=by
  have hd1:=(aC.hasFDerivAt.comp_hasDerivWithinAt t hc).inner R
   (aC.hasFDerivAt.comp_hasDerivWithinAt t hc)
  have k:KP (fun τ=>⟪aC (c τ),aC (c τ)⟫) 0 (Icc 0 1) t :=(JL t (Icc 0 1) (1:R)).congr
    (fun τ hτ=>by rw[Jg,(hu τ hτ).2,QU])
    (by rw[Jg,(hu t ht).2,QU])
  have heq:=aa.eq_deriv (Icc 0 1) hd1 k;change ⟪aC (c t),aC v⟫ + ⟪aC v,aC (c t)⟫ = 0 at heq
  rw[Jf] at heq;linarith
 have d:=aB (hu t ht);refine⟨?_,?_⟩
 ·have:(a2 (c t)).1.1=aL (c t):=by simpa[J,bs] using Ja aL d
  rwa[this]
 ·have:(a2 (c t)).2.1=aC (c t):=by simpa[J,bu] using Ja aC d
  rwa[this]
lemma cg(G:QK a9 (bb×bb)) {c Y Z:R->E6} {vc vY vZ:E6} {t:R} {s:Set R}
  (hu:‖aL (c t)‖=1∧‖aC (c t)‖=1)
  (hc:KP c vc s t) (hY:KP Y vY s t)
  (hZ:KP Z vZ s t)
  (ad:aX (a2 (c t)) vc) (ab:aX (a2 (c t)) (Y t))
  (ac:aX (a2 (c t)) (Z t)) :
  KP (fun τ=>⟪a3 G (c τ) (Y τ),Z τ⟫)
   (⟪a3 G (c t) (vY-O G (c t) vc (Y t)),Z t⟫ +
    ⟪a3 G (c t) (Y t),vZ-O G (c t) vc (Z t)⟫) s t:=by
 let p:=a2 (c t);have d:J p=c t:=aB hu
 have ae:=(((az G).contDiffAt
  (aR.mem_nhds (d▸aQ p))).differentiableAt o).hasFDerivAt
 have k:=((ae.comp_hasDerivWithinAt t hc).clm_apply hY).inner R hZ;refine k.congr_deriv ?_
 have af:=dH G p ad ab ac;rw[d] at af
 simp only[Z0,map_sub,Ji,Jk,Jl,bX G (c t) (Y t) vZ,Jf (Z t) (a3 G (c t) vY)];linarith
lemma gu{f f':R->R} (hf':KM f' (Icc 0 1)) (d:∀ t∈Icc (0:R) 1,KP f (f' t) (Icc 0 1) t) :
  ∫ t in (0:R)..1,f' t=f 1-f 0:=by
 have k:KM f (Icc 0 1):=fun t ht=>(d t ht).continuousWithinAt
 refine Y2
  (by rwa[Q6 Kn]) (fun t ht => ?_)
  (hf'.intervalIntegrable_of_Icc Kn)
 simp only[J2 (zero_le_one' R),max_eq_right (zero_le_one' R),mem_Ioo] at ht
 exact ((d t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Kt ht.1 ht.2)).hasDerivWithinAt
lemma fT{f:R->R} (d:∀ s∈Icc (0:R) 1,KP f 0 (Icc 0 1) s) {t:R} (ht:t∈Icc (0:R) 1):f t=f 0:=by
 rcases eq_or_lt_of_le ht.1 with rfl | hpos
 ·rfl
 ·have h:=Y2
   (fun s hs=>by
    rw[Q6 ht.1] at hs
    exact (d s ⟨hs.1,hs.2.trans ht.2⟩).continuousWithinAt.mono
     (by rw[Q6 ht.1];exact Icc_subset_Icc_right ht.2))
   (fun s hs=>by
    simp only[J2 ht.1,max_eq_right ht.1,mem_Ioo] at hs
    exact ((d s ⟨hs.1.le,(hs.2.trans_le ht.2).le⟩).hasDerivAt
     (Kt hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
   (KG (μ:=volume))
  rw[Y8] at h;linarith
lemma cJ{Φ Φ':R->R->R} {d δ:R} (k:0<δ) (ac:∀ s∈ZJ d δ,KM (Φ s) (Icc 0 1))
  (aa:KM (fun st:R×R=>Φ' st.1 st.2) (ZJ d δ ×ˢ Icc 0 1))
  (hd:∀ s∈ZJ d δ,∀ t∈Icc (0:R) 1,
   KQ (fun r=>Φ r t) (Φ' s t) s) :
  KQ (fun s=>∫ t in (0:R)..1,Φ s t) (∫ t in (0:R)..1,Φ' d t) d:=by
 have hK:IsCompact (ZJ d δ ×ˢ Icc (0:R) 1) :=(isCompact_closedBall d δ).prod isCompact_Icc
 obtain⟨B,hB⟩:=hK.exists_bound_of_continuousOn aa
 have ad:IntervalIntegrable (fun _ : R=>B) volume 0 1:=KG
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (bound:=fun _ : R=>B) (ZQ d k) ?_ ?_ ?_ ?_ ad ?_).2
 ·filter_upwards[ZQ d k] with s hs
  exact ((ac s hs).mono (by rw[Set.uIoc_of_le Kn];exact Ioc_subset_Icc_self))
   |>.aestronglyMeasurable measurableSet_uIoc
 ·exact (ac d (ZL k.le)).intervalIntegrable_of_Icc Kn
 ·have ab:KM (fun t:R=>Φ' d t) (Icc 0 1) :=aa.comp (continuousOn_const.prodMk JC)
    (fun t ht=>(⟨ZL k.le,ht⟩:(d,t)∈ZJ d δ ×ˢ Icc 0 1))
  exact (ab.mono
   (by rw[Set.uIoc_of_le Kn];exact Ioc_subset_Icc_self)).aestronglyMeasurable
   measurableSet_uIoc
 ·exact ae_of_all _ fun t ht s hs =>hB (s,t) ⟨hs,Kr (by simpa using ht.1),by simpa using ht.2⟩
 ·exact ae_of_all _ fun t ht s hs =>hd s hs t ⟨Kr (by simpa using ht.1),by simpa using ht.2⟩
lemma i7:∀ z∈W6,‖aL ((J∘a2) z)‖=1∧‖aC ((J∘a2) z)‖=1 :=fun z _ => ⟨df (a2 z),dg (a2 z)⟩
lemma fm:∃ LF:R,0<LF ∧ ∀(z w:E6),(‖aL z‖=1∧‖aC z‖=1)->‖w-z‖≤1/2 → ‖(J∘a2) w-(J∘a2) z‖≤LF*‖w-z‖:=by
 have k:KM (fun y=>fderiv R (J∘a2) y) K6 :=(aM.fderiv_of_isOpen aR aS).continuousOn.mono
   aV
 obtain⟨B,hB⟩:=gd.exists_bound_of_continuousOn k;refine⟨max B 1,by positivity,fun z w hz aa => ?_⟩
 have d:ZJ z (1/2)⊆K6:=by
  have:=aj (a2 z);rwa[aB hz] at this
 exact (convex_closedBall z (1/2)).norm_image_sub_le_of_norm_fderiv_le
  (fun y hy=>(aM.contDiffAt
   (aR.mem_nhds (aV (d hy)))).differentiableAt o)
  (fun y hy=>(hB y (d hy)).trans (le_max_left _ _))
  (ZL (by norm_num))
  (by simpa[ZK,dist_eq_norm] using aa)
lemma cH{K:Type*} [NormedAddCommGroup K][NormedSpace R K]
  {g:E6->K} (d:KO g W6) {z:E6} (hz:z∈W6) (u v:E6) :
  fderiv R (fderiv R g) z u v=fderiv R (fderiv R g) z v u :=
 ((d.contDiffAt (aR.mem_nhds hz)).isSymmSndFDerivAt
  bv).eq u v
def bW(c:R->E6) (φ:R->R) (w:E6) (s t:R):E6 :=(J∘a2) (c t+(s*φ t)•w)
def cW(c c':R->E6) (φ φ':R->R) (w:E6) (s t:R):E6 :=
 fderiv R (J∘a2) (c t+(s*φ t)•w) (c' t+(s*φ' t)•w)
def g5(G:QK a9 (bb×bb)) (c c':R->E6) (φ φ':R->R) (w:E6) (s:R):R :=(1/2:R)*∫ t in (0:R)..1,
  ⟪a3 G (bW c φ w s t) (cW c c' φ φ' w s t),cW c c' φ φ' w s t⟫
lemma fp{c c':R->E6} {φ φ':R->R} {w:E6} {δ₁ LF:R} (aa:KM c (Icc 0 1)) (d:KM c' (Icc 0 1))
  (al:∀ t∈Icc (0:R) 1,KP c (c' t) (Icc 0 1) t)
  (af:∀ t∈Icc (0:R) 1,‖aL (c t)‖=1∧‖aC (c t)‖=1)
  (ag:∀ t:R,KQ φ (φ' t) t) (ae:Continuous φ')
  (ac:∀ z w:E6,(‖aL z‖=1∧‖aC z‖=1)->w∈ZJ z (1/2) →
   ‖(J∘a2) w-(J∘a2) z‖≤LF*‖w-z‖)
  (k:∀{s t:R},|s| ≤ δ₁->t∈Icc (0:R) 1 →
   ‖(s*φ t)•w‖≤1/4∧LF*‖(s*φ t)•w‖≤1/4)
  (ad:∀{s t:R},|s| ≤ δ₁->t∈Icc (0:R) 1->c t+(s*φ t)•w∈W6)
  (s:R) (hs : |s| ≤ δ₁) :
  KM (cW c c' φ φ' w s) (Icc 0 1) ∧
  (∀ t∈Icc (0:R) 1,KP (bW c φ w s) (cW c c' φ φ' w s t) (Icc 0 1) t) ∧
  (∀ t∈Icc (0:R) 1,‖aL (bW c φ w s t)‖=1∧‖aC (bW c φ w s t)‖=1) ∧
  (∀ t∈Icc (0:R) 1,‖bW c φ w s t-c t‖≤1/4):=by
 have ah:Continuous φ:=continuous_iff_continuousAt.2 fun t=>(ag t).continuousAt
 have ak:=aM.fderiv_of_isOpen aR aS
 have ao:KM (fun t=>c t+(s*φ t)•w) (Icc 0 1) :=
  aa.add ((continuous_const.mul ah).continuousOn.smul JA)
 have an:KM (fun t=>c' t+(s*φ' t)•w) (Icc 0 1) :=
  d.add ((continuous_const.mul ae).continuousOn.smul JA)
 refine⟨(ak.continuousOn.comp ao fun t ht=>ad hs ht).clm_apply an,
  fun t ht => ?_,fun t ht=>i7 _ (ad hs ht),fun t ht => ?_⟩
 ·exact (((aM.contDiffAt
   (aR.mem_nhds (ad hs ht))).differentiableAt o).hasFDerivAt).comp_hasDerivWithinAt t
   ((al t ht).add (((ag t).const_mul s).hasDerivWithinAt.smul_const w))
 ·have am:(J∘a2) (c t)=c t:=aB (af t ht)
  have ab:=ac (c t) (c t+(s*φ t)•w) (af t ht)
   (by simpa using (k hs ht).1.trans (by norm_num))
  rw[am,add_sub_cancel_left] at ab;exact ab.trans (k hs ht).2
lemma bU:KO (fderiv R (J∘a2)) W6 :=aM.fderiv_of_isOpen aR aS
lemma bO:KO (fderiv R (fderiv R (J∘a2))) W6 :=bU.fderiv_of_isOpen aR aS
lemma dY:KO (fderiv R (fderiv R (fderiv R (J∘a2)))) W6 :=bO.fderiv_of_isOpen aR aS
lemma dz(G:QK a9 (bb×bb)) : KO (fderiv R (a3 G)) W6 :=(az G).fderiv_of_isOpen aR aS
lemma e7(G:QK a9 (bb×bb)) : KO (fderiv R (O G)) W6 :=(aA G).fderiv_of_isOpen aR aS
lemma cS{X:Type*} [NormedAddCommGroup X][NormedSpace R X] {f:E6->X}
  (hf:KO f W6) {z:E6} (hz:z∈W6):HasFDerivAt f (fderiv R f z) z :=
 ((hf.contDiffAt (aR.mem_nhds hz)).differentiableAt o).hasFDerivAt
lemma eA{d a:R} {en k:R->R} (ag:0<d) (al:∀ s∈ZJ (0:R) d,en 0≤en s)
  (af:∀ s,|s| ≤ d/2->KQ en (k s) s) (ad:k 0=0) (ae:KQ k a 0):0≤a:=by
 by_contra hlt;push Not at hlt;obtain⟨δ,aD,an⟩:=Metric.mem_nhdsWithin_iff.1
  (ae.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt))
 let s:R:=min (d/2) (δ/2);have aa:0<s:=KB (KD ag) (KD aD)
 have ab:∀ r∈Icc 0 s,KQ en (k r) r:=fun r hr=>
  af r (by rw[JV hr.1];linarith[KA (d/2) (δ/2),hr.2])
 have hn:∀ r∈Ioo 0 s,k r<0:=fun r hr=>by
  have q:r⁻¹ • (k (0+r)-k 0)<0:=an ⟨ZO.2 (by
   rw[YW,Kl,JW hr.1];linarith[Kz (d/2) (δ/2),hr.2]),hr.1⟩
  simp only[K7,ad,Kl,Je] at q;nlinarith[inv_pos.2 hr.1]
 let c:R:=(en s-en 0)/s;let g:R->R:=fun r=>en r-c*r
 have hd:∀ r∈Ioo 0 s,KQ g (k r-c) r:=fun r hr=>
  (ab r ⟨hr.1.le,hr.2.le⟩).sub (((hasDerivAt_id' r).const_mul c).congr_deriv (mul_one c))
 have hne:∀ r∈Ioo 0 s,k r-c≠0:=fun r hr=>by
  have ap:0≤c:=div_nonneg (sub_nonneg.2 (al s (by
   rw[ZK,YW,Kl,JV aa.le];linarith[KA (d/2) (δ/2)]))) aa.le
  linarith[hn r hr]
 have hc:KM g (Icc 0 s):=fun r hr=>
  ((ab r hr).continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
 have hs:g s=g 0:=by dsimp[g,c];field_simp;ring
 obtain⟨u,hu,hm⟩:=isCompact_Icc.exists_isMinOn ⟨0,⟨le_rfl,aa.le⟩⟩ hc
 obtain⟨v,hv,hM⟩:=isCompact_Icc.exists_isMaxOn ⟨0,⟨le_rfl,aa.le⟩⟩ hc
 have hu0:g u=g 0:=by
  rcases eq_or_lt_of_le hu.1 with rfl|h1;·rfl
  rcases eq_or_lt_of_le hu.2 with rfl|h2;·exact hs
  exact (hne u ⟨h1,h2⟩
   ((hm.isLocalMin (Icc_mem_nhds h1 h2)).hasDerivAt_eq_zero (hd u ⟨h1,h2⟩))).elim
 have hv0:g v=g 0:=by
  rcases eq_or_lt_of_le hv.1 with rfl|h1;·rfl
  rcases eq_or_lt_of_le hv.2 with rfl|h2;·exact hs
  exact (hne v ⟨h1,h2⟩
   ((hM.isLocalMax (Icc_mem_nhds h1 h2)).hasDerivAt_eq_zero (hd v ⟨h1,h2⟩))).elim
 have hc0:∀ w∈Icc 0 s,g w=g 0:=fun w hw=>le_antisymm ((hM hw).trans_eq hv0) (hu0▸hm hw)
 have hp:s/2∈Ioo 0 s:=⟨by linarith,by linarith⟩
 have hl:IsLocalMin g (s/2):=Filter.eventually_of_mem (Icc_mem_nhds hp.1 hp.2) fun w hw=>by
  rw[hc0 w hw,hc0 _ ⟨hp.1.le,hp.2.le⟩]
 exact hne _ hp (hl.hasDerivAt_eq_zero (hd _ hp))
lemma f8(d:E6→L[R]E3) {ab:R} (ae:0<ab) {Sig Sigs:R->E6} {c v W₀ g6 n6:E6}
  (ac:Sig 0=c) (aa:Sigs 0=v)
  (hSig_d:KQ Sig v 0) (k:KQ Sigs W₀ 0)
  (ad:∀ s,|s| ≤ ab->⟪d (Sigs s),d (Sig s)⟫ = 0)
  (ah:d n6 = -⟪d v,d v⟫ • d c) (h1:‖d c‖=1) (hgt:⟪d g6,d c⟫ = 0) :
  ⟪d (W₀-(n6-g6)),d c⟫ = 0:=by
 have hd:=(d.hasFDerivAt.comp_hasDerivAt 0 k).inner R
  (d.hasFDerivAt.comp_hasDerivAt 0 hSig_d)
 have ag:(fun r=>⟪d (Sigs r),d (Sig r)⟫) =ᶠ[nhds (0:R)] fun _ => (0:R):=by
  filter_upwards[ZQ (0:R) ae] with r hr
  exact ad r (by simpa[ZK,YW] using hr)
 have h0:⟪d (Sigs 0),d v⟫ + ⟪d W₀,d (Sig 0)⟫ = 0 :=
  hd.unique ((JJ 0 (0:R)).congr_of_eventuallyEq ag)
 rw[ac,aa] at h0;have af:⟪d c,d c⟫ = 1:=by rw[Jg,h1,QU]
 rw[map_sub,map_sub,Jk,Jk,ah,hgt,Kl,neg_smul,Jq,Jm,Jc,Jd,af,Ka];linarith
lemma cK(G:QK a9 (bb×bb)) {u v w:R->E6} {k v' w':E6} {s:R} (d:u s∈W6)
  (hu:KQ u k s) (hv:KQ v v' s) (hw:KQ w w' s) :
  KQ (fun r=>⟪a3 G (u r) (v r),w r⟫)
   (⟪fderiv R (a3 G) (u s) k (v s)+a3 G (u s) v',w s⟫ + ⟪a3 G (u s) (v s),w'⟫) s :=
 ((((cS (az G) d).comp_hasDerivAt s hu).clm_apply hv).inner R hw).congr_deriv
  (by dsimp only[Z0];rw[Ke ⟪a3 G (u s) (v s),w'⟫])
lemma f1{α:Type} [TopologicalSpace α] (G:QK a9 (bb×bb)) {S:Set α} {u us v vs w ws:α->E6}
  (hu:KM u S) (d:MapsTo u S W6) (k:KM us S)
  (hv:KM v S) (aa:KM vs S)
  (hw:KM w S) (ab:KM ws S) :
  KM (fun p=>⟪fderiv R (a3 G) (u p) (us p) (v p)+a3 G (u p) (vs p),w p⟫ +
   ⟪a3 G (u p) (v p),ws p⟫) S :=
 have hA:=(az G).continuousOn.comp hu d
 (((((dz G).continuousOn.comp hu d).clm_apply k).clm_apply hv).add
  (hA.clm_apply aa)).inner hw |>.add ((hA.clm_apply hv).inner ab)
lemma db{z v:R->E6} {k v':E6} {s:R} (d:z s∈W6) (hz:KQ z k s) (hv:KQ v v' s) :
   KQ (fun r=>(J∘a2) (z r)) (fderiv R (J∘a2) (z s) k) s ∧
   KQ (fun r=>fderiv R (J∘a2) (z r) (v r))
    (fderiv R (fderiv R (J∘a2)) (z s) k (v s)+fderiv R (J∘a2) (z s) v') s :=
 ⟨(cS aM d).comp_hasDerivAt s hz,
  ((cS bU d).comp_hasDerivAt s hz).clm_apply hv⟩
lemma fv{α:Type} [TopologicalSpace α] {S:Set α} {z zs v vs:α->E6}
   (hz:KM z S) (d:MapsTo z S W6) (k:KM zs S)
   (hv:KM v S) (ab:KM vs S) :
   KM (fun p=>(J∘a2) (z p)) S ∧
   KM (fun p=>fderiv R (J∘a2) (z p) (v p)) S ∧
   KM (fun p=>fderiv R (J∘a2) (z p) (zs p)) S ∧
   KM (fun p=>fderiv R (fderiv R (J∘a2)) (z p) (zs p) (v p) +fderiv R (J∘a2) (z p) (vs p)) S :=
 have hd:=bU.continuousOn.comp hz d
 ⟨aM.continuousOn.comp hz d,hd.clm_apply hv,hd.clm_apply k,
  (((bO.continuousOn.comp hz d).clm_apply k).clm_apply hv).add (hd.clm_apply ab)⟩
lemma gT{α:Type} [TopologicalSpace α] {S:Set α} {z v v' vf:α->E6} (hz:KM z S) (d:MapsTo z S W6)
  (hv:KM v S) (hv':KM v' S) (k:KM vf S) :
  KM (fun p=>fderiv R (fderiv R (J∘a2)) (z p) (v p) (v p)) S ∧
  KM (fun p=>fderiv R (fderiv R (fderiv R (J∘a2))) (z p) (v p) (v p) (vf p) +
   fderiv R (fderiv R (J∘a2)) (z p) (v p) (v' p) +
   fderiv R (fderiv R (J∘a2)) (z p) (v p) (v' p)) S :=
 by
 have hd2:=(bO.continuousOn.comp hz d).clm_apply hv
 have h1:KM (fun p=>fderiv R (fderiv R (J∘a2)) (z p) (v p) (v' p)) S :=hd2.clm_apply hv'
 have h3:KM (fun p=>fderiv R (fderiv R (fderiv R (J∘a2))) (z p) (v p) (v p) (vf p)) S :=
  (((dY.continuousOn.comp hz d).clm_apply hv).clm_apply hv).clm_apply k
 exact⟨hd2.clm_apply hv,(h3.add h1).add h1⟩
lemma di{z:R->E6} {w:E6} {s:R} (d:z s∈W6) (hz:KQ z w s) : KQ (fun r=>fderiv R (J∘a2) (z r) w)
   (fderiv R (fderiv R (J∘a2)) (z s) w w) s :=
 (((cS bU d).comp_hasDerivAt s hz).clm_apply (JJ s w)).congr_deriv
  (by dsimp only[Z0];rw[map_zero,K5])
lemma fA{z v:R->E6} {w v':E6} {s:R} (d:z s∈W6) (hz:KQ z w s) (hv:KQ v v' s) :
  KQ (fun r=>fderiv R (fderiv R (J∘a2)) (z r) w (v r) +fderiv R (J∘a2) (z r) v')
   (fderiv R (fderiv R (fderiv R (J∘a2))) (z s) w w (v s) +fderiv R (fderiv R (J∘a2)) (z s) w v' +
    fderiv R (fderiv R (J∘a2)) (z s) w v') s:=by
 have h1:=(((cS bO d).comp_hasDerivAt s hz).clm_apply
  (JJ s w)).clm_apply hv
 have h1':KQ (fun r=>fderiv R (fderiv R (J∘a2)) (z r) w (v r))
   (fderiv R (fderiv R (fderiv R (J∘a2))) (z s) w w (v s) +
    fderiv R (fderiv R (J∘a2)) (z s) w v') s :=
  h1.congr_deriv (by
   simp only[Z0,map_zero,K5])
 exact h1'.add (by
  have:=((cS bU d).comp_hasDerivAt s hz).clm_apply (JJ s v')
  exact this.congr_deriv (by dsimp only[Z0];rw[map_zero,K5]))
lemma eD(G:QK a9 (bb×bb)) {a b c:R->E6} {a' k c':E6} {s:R} (d:a s∈W6)
  (ha:KQ a a' s) (hb:KQ b k s) (hc:KQ c c' s) :
  KQ (fun r=>O G (a r) (b r) (c r))
   (fderiv R (O G) (a s) a' (b s) (c s) +O G (a s) k (c s)+O G (a s) (b s) c') s :=
 ((((cS (aA G) d).comp_hasDerivAt s ha).clm_apply hb).clm_apply hc).congr_deriv
  (by
    dsimp only[Z0];rw[add_apply])
lemma fN(G:QK a9 (bb×bb)) {z v:R->E6} {w v':E6} {s:R} (d:z s∈W6) (hz:KQ z w s) (hv:KQ v v' s) :
  KQ (fun r =>(fderiv R (fderiv R (J∘a2)) (z r) w (v r)+fderiv R (J∘a2) (z r) v') -
   O G ((J∘a2) (z r)) (fderiv R (J∘a2) (z r) w)
     (fderiv R (J∘a2) (z r) (v r)))
   ((fderiv R (fderiv R (fderiv R (J∘a2))) (z s) w w (v s) +fderiv R (fderiv R (J∘a2)) (z s) w v' +
     fderiv R (fderiv R (J∘a2)) (z s) w v') -
    (fderiv R (O G) ((J∘a2) (z s))
      (fderiv R (J∘a2) (z s) w) (fderiv R (J∘a2) (z s) w)
      (fderiv R (J∘a2) (z s) (v s)) +
     O G ((J∘a2) (z s))
      (fderiv R (fderiv R (J∘a2)) (z s) w w)
      (fderiv R (J∘a2) (z s) (v s)) +
     O G ((J∘a2) (z s)) (fderiv R (J∘a2) (z s) w)
      (fderiv R (fderiv R (J∘a2)) (z s) w (v s)+fderiv R (J∘a2) (z s) v'))) s:=by
 have⟨hSig,hSigt⟩:=db d hz hv
 exact (fA d hz hv).sub
  (eD G (aQ _) hSig (di d hz) hSigt)
lemma bM(a b:E6) (s:R):KQ (fun r:R=>a+r•b) b s :=
 ((JJ s a).add (((JK s).smul_const b).congr_deriv (Kg _ _))).congr_deriv (K7 _)
lemma il(G:QK a9 (bb×bb)) {γ V:R->E6} {d:R} (k:0<d) (ac:γ 1 = -γ 0) (af:V 1 = -V 0) (ak:γ 0∈W6)
  (ab:∀{s t},|s| ≤ d->t∈Icc (0:R) 1->γ t+s•V t∈W6) :
  (fderiv R (fderiv R (J∘a2)) (γ 1) (V 1) (V 1)-O G (γ 1) (V 1) (V 1)) =
   -(fderiv R (fderiv R (J∘a2)) (γ 0) (V 0) (V 0)-O G (γ 0) (V 0) (V 0)):=by
 let F:E6->E6:=J∘a2;let zf (s t:R):E6:=γ t+s•V t;let Sigs (s t:R):E6:=fderiv R F (zf s t) (V t)
 have ae : |(0:R)| ≤ d:=by rw[abs_zero];exact k.le
 have ag:fderiv R (fderiv R F) (γ 1) (V 1) (V 1) = -fderiv R (fderiv R F) (γ 0) (V 0) (V 0):=by
  have hd:∀ t∈Icc (0:R) 1,KQ (fun r=>Sigs r t)
    (fderiv R (fderiv R F) (γ t) (V t) (V t)) 0:=fun t ht=>by
   have h:=di (z:=fun r=>zf r t) (w:=V t) (s:=0)
    (ab ae ht) (bM (γ t) (V t) 0)
   have am:zf 0 t=γ t:=by dsimp only[zf];rw[Kf,K5]
   rwa[am] at h
  have heq:∀ s,|s| ≤ d->Sigs s 1 = -Sigs s 0:=fun s hs=>by
   have h1:=(cS aM (ab hs ⟨Kn,Kp⟩)).comp_hasDerivAt s
    (bM (γ 1) (V 1) s)
   have h0:=((cS aM (ab hs ⟨Kp,Kn⟩)).comp_hasDerivAt s
    (bM (γ 0) (V 0) s)).neg
   have ah:(fun r=>F (zf r 1)) =ᶠ[nhds s] fun r => -F (zf r 0):=by
    have ad:IsOpen {r:R | zf r 0∈W6} :=
     aR.preimage (continuous_const.add (continuous_id.smul JE))
    filter_upwards[ad.mem_nhds (ab hs ⟨Kp,Kn⟩)] with r hr
    have an:zf r 1 = -zf r 0:=by simp only[zf,ac,af,Ki,<-neg_add]
    dsimp only[F,Z0];rw[an,et hr,cd]
   exact h1.unique (h0.congr_of_eventuallyEq ah)
  have al:(fun s=>Sigs s 1) =ᶠ[nhds (0:R)] fun s => -Sigs s 0:=by
   filter_upwards[ZQ (0:R) k] with s hs
   exact heq s (by rw[ZK,YW,Kl] at hs;exact hs)
  exact (hd 1 ⟨Kn,Kp⟩).unique
   ((hd 0 ⟨Kp,Kn⟩).neg.congr_of_eventuallyEq al)
 simp only[F] at ag
 rw[ag,ac,af,gc G ak,map_neg,neg_apply,map_neg,Km,neg_sub,sub_neg_eq_add,neg_add_eq_sub]
lemma fB(G:QK a9 (bb×bb)) {ct aa w:E6} {d k s:R} (ac:ct+(s*d)•w∈W6) : KQ (fun r =>
   ⟪a3 G ((J∘a2) (ct+(r*d)•w))
     (fderiv R (J∘a2) (ct+(r*d)•w) (aa+(r*k)•w)),
    fderiv R (J∘a2) (ct+(r*d)•w) (aa+(r*k)•w)⟫)
   (⟪fderiv R (a3 G) ((J∘a2) (ct+(s*d)•w))
      (fderiv R (J∘a2) (ct+(s*d)•w) (d•w))
      (fderiv R (J∘a2) (ct+(s*d)•w) (aa+(s*k)•w)) +
     a3 G ((J∘a2) (ct+(s*d)•w))
      (fderiv R (fderiv R (J∘a2)) (ct+(s*d)•w) (d•w) (aa+(s*k)•w) +
       fderiv R (J∘a2) (ct+(s*d)•w) (k•w)),
     fderiv R (J∘a2) (ct+(s*d)•w) (aa+(s*k)•w)⟫ +
    ⟪a3 G ((J∘a2) (ct+(s*d)•w))
      (fderiv R (J∘a2) (ct+(s*d)•w) (aa+(s*k)•w)),
     fderiv R (fderiv R (J∘a2)) (ct+(s*d)•w) (d•w) (aa+(s*k)•w) +
      fderiv R (J∘a2) (ct+(s*d)•w) (k•w)⟫) s:=by
 have h1:KQ (fun r=>ct+(r*d)•w) (d•w) s:=by simpa only [mul_smul] using bM ct (d•w) s
 have h2:KQ (fun r=>aa+(r*k)•w) (k•w) s:=by simpa only [mul_smul] using bM aa (k•w) s
 have⟨hd1,hd2⟩:=db ac h1 h2;exact cK G (aQ _) hd1 hd2 hd2
noncomputable def iI(F:E6->E6) (A:E6->E6→L[R]E6) (c c':R->E6) (φ φ':R->R) (w:E6) (s t:R):R :=
 let z:=c t+(s*φ t)•w;let u:=fderiv R F z (c' t+(s*φ' t)•w)
 ⟪A (F z) u,u⟫
noncomputable def gX(F:E6->E6) (A:E6->E6→L[R]E6) (c c':R->E6) (φ φ':R->R) (w:E6) (s t:R):R :=
 let z:=c t+(s*φ t)•w;let η:=F z;let η':=fderiv R F z (c' t+(s*φ' t)•w);let k:=fderiv R F z (φ t•w)
 let d:=fderiv R (fderiv R F) z (φ t•w) (c' t+(s*φ' t)•w)+fderiv R F z (φ' t•w)
 ⟪fderiv R A η k η'+A η d,η'⟫ + ⟪A η η',d⟫
lemma iF{F:E6->E6} {A:E6->E6→L[R]E6} (hF:KO F W6) (af:∀ z,F z∈W6) (hA:KO A W6)
  {δ₁:R} {c c':R->E6} {φ φ':R->R} (w:E6)
  (aG:KM c (Icc 0 1)) (an:KM c' (Icc 0 1))
  (ak:Continuous φ) (ae:Continuous φ')
  (aH:∀{s t},|s| ≤ δ₁->t∈Icc (0:R) 1->c t+(s*φ t)•w∈W6) :
  KM (fun p:R×R=>iI F A c c' φ φ' w p.1 p.2)
   (ZJ (0:R) δ₁ ×ˢ Icc (0:R) 1) ∧
  KM (fun p:R×R=>gX F A c c' φ φ' w p.1 p.2)
   (ZJ (0:R) δ₁ ×ˢ Icc (0:R) 1):=by
 let S:Set (R×R):=ZJ (0:R) δ₁ ×ˢ Icc (0:R) 1;have h1:=hF.fderiv_of_isOpen aR aS
 have h2:=h1.fderiv_of_isOpen aR aS;have aE:=hA.fderiv_of_isOpen aR aS
 have ap:MapsTo (QA:R×R->R) S (Icc 0 1):=fun _ h=>h.2;let zf (q:R×R):E6:=c q.2+(q.1*φ q.2)•w
 let k (q:R×R):E6:=F (zf q)
 have d:MapsTo zf S W6:=fun q hq =>aH (by have hs:=hq.1;rwa[ZK,YW,Kl] at hs) hq.2
 have ad:MapsTo k S W6:=fun _ _ => af _
 have ag:∀ p:R×R,ContinuousWithinAt (fun _ : R×R=>w) S p :=fun _ => continuousWithinAt_const
 have ab:∀ p∈S,ContinuousWithinAt zf S p:=fun p hp =>((aG p.2 hp.2).comp JD ap).add
   ((continuousWithinAt_fst.mul (ak.continuousAt.comp_continuousWithinAt JD)).smul (ag p))
 have am:∀ p∈S,ContinuousWithinAt (fun q:R×R=>c' q.2+(q.1*φ' q.2)•w) S p:=fun p hp =>
  ((an p.2 hp.2).comp JD ap).add
   ((continuousWithinAt_fst.mul (ae.continuousAt.comp_continuousWithinAt JD)).smul (ag p))
 refine⟨fun p hp => ?_,fun p hp => ?_⟩
 ·have ah:ContinuousWithinAt k S p :=Qu (f:=zf) (hF.continuousOn (zf p) (d hp)) (ab p hp) d
  have hu:=(Qu (f:=zf) (h1.continuousOn (zf p) (d hp)) (ab p hp) d).clm_apply (am p hp)
  exact ((Qu (f:=k) (hA.continuousOn (k p) (af _)) ah ad).clm_apply hu).inner hu
 ·have hu1:ContinuousWithinAt (fun q:R×R=>φ q.2•w) S p :=
   (ak.continuousAt.comp_continuousWithinAt JD).smul (ag p)
  have hu2:ContinuousWithinAt (fun q:R×R=>φ' q.2•w) S p :=
   (ae.continuousAt.comp_continuousWithinAt JD).smul (ag p)
  have ah:ContinuousWithinAt k S p :=Qu (f:=zf) (hF.continuousOn (zf p) (d hp)) (ab p hp) d
  have al:=Qu (f:=zf) (h1.continuousOn (zf p) (d hp)) (ab p hp) d;have hη':=al.clm_apply (am p hp)
  have aD:=al.clm_apply hu1
  have ac:=(((Qu (f:=zf) (h2.continuousOn (zf p) (d hp))
   (ab p hp) d).clm_apply hu1).clm_apply (am p hp)).add (al.clm_apply hu2)
  have hAc:=Qu (f:=k) (hA.continuousOn (k p) (af _)) ah ad
  have ao:=((Qu (f:=k) (aE.continuousOn (k p) (af _)) ah ad).clm_apply aD).clm_apply hη'
  exact ((ao.add (hAc.clm_apply ac)).inner hη').add ((hAc.clm_apply hη').inner ac)
lemma iw{F:E6->E6} {A:E6->E6→L[R]E6} (hF:KO F W6) (an:∀ z,F z∈W6) (hA:KO A W6)
  (hd:∀{ct ac w:E6} {ab k s:R},ct+(s*ab)•w∈W6 →
   KQ (fun r=>iI F A (fun _ => ct) (fun _ => ac) (fun _ => ab) (fun _ => k) w r 0)
    (gX F A (fun _ => ct) (fun _ => ac) (fun _ => ab) (fun _ => k) w s 0) s)
  {δ₁:R} (d:0<δ₁) {c c':R->E6} {φ φ':R->R} (w:E6)
  (ap:KM c (Icc 0 1)) (ae:KM c' (Icc 0 1))
  (ak:Continuous φ) (aa:Continuous φ')
  (ag:∀{s t},|s| ≤ δ₁->t∈Icc (0:R) 1->c t+(s*φ t)•w∈W6) :
  ∃ a:R,
   KQ (fun s=>(1/2:R)*∫ t in (0:R)..1,iI F A c c' φ φ' w s t)
    ((1/2:R)*a) 0 ∧
   ∃ Φ0:R->R,KM Φ0 (Icc 0 1)∧a=∫ t in (0:R)..1,Φ0 t ∧
    ∀ t∈Icc (0:R) 1,Φ0 t=gX F A c c' φ φ' w 0 t:=by
 obtain⟨ao,af⟩:=iF hF an hA w ap ae ak aa ag
 have ah:∀ s∈ZJ (0:R) δ₁,KM (iI F A c c' φ φ' w s) (Icc 0 1) :=
  fun s hs t ht=>(ao (s,t) ⟨hs,ht⟩).comp (Continuous.prodMk_right s).continuousWithinAt
   fun _ hτ=>⟨hs,hτ⟩
 have ad:(0:R)∈ZJ 0 δ₁:=ZL d.le
 have am:KM (gX F A c c' φ φ' w 0) (Icc 0 1) :=
  fun t ht=>(af (0,t) ⟨ad,ht⟩).comp (Continuous.prodMk_right 0).continuousWithinAt
   fun _ hτ=>⟨ad,hτ⟩
 exact⟨∫ t in (0:R)..1,gX F A c c' φ φ' w 0 t,
  (cJ d ah af fun s hs t ht =>hd (ag (by rwa[ZK,YW,Kl] at hs) ht)).const_mul (1/2:R),
  gX F A c c' φ φ' w 0,am,rfl,fun _ _ => rfl⟩
lemma f9(G:QK a9 (bb×bb)) {p q:S2×S2} {c c':R->E6} (aE:c 0=J p) (aF:c 1=J q)
  (ah:∀ t∈Icc (0:R) 1,KP c (c' t) (Icc 0 1) t)
  (an:∀ t∈Icc (0:R) 1,KP c' (O G (c t) (c' t) (c' t)) (Icc 0 1) t)
  (ab:∀ t∈Icc (0:R) 1,‖aL (c t)‖=1∧‖aC (c t)‖=1)
  {φ φ':R->R} (aJ:∀ t:R,KQ φ (φ' t) t) (w:E6)
  (al:KM (fun t =>⟪fderiv R (a3 G) ((J∘a2) (c t))
       (fderiv R (J∘a2) (c t) (φ t•w)) (fderiv R (J∘a2) (c t) (c' t)) +
      a3 G ((J∘a2) (c t))
       (fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +fderiv R (J∘a2) (c t) (φ' t•w)),
      fderiv R (J∘a2) (c t) (c' t)⟫ +
     ⟪a3 G ((J∘a2) (c t)) (fderiv R (J∘a2) (c t) (c' t)),
      fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +
       fderiv R (J∘a2) (c t) (φ' t•w)⟫) (Icc 0 1)) :
  (1/2:R)*(∫ t in (0:R)..1,
    (⟪fderiv R (a3 G) ((J∘a2) (c t))
       (fderiv R (J∘a2) (c t) (φ t•w)) (fderiv R (J∘a2) (c t) (c' t)) +
      a3 G ((J∘a2) (c t))
       (fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +fderiv R (J∘a2) (c t) (φ' t•w)),
      fderiv R (J∘a2) (c t) (c' t)⟫ +
     ⟪a3 G ((J∘a2) (c t)) (fderiv R (J∘a2) (c t) (c' t)),
      fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +fderiv R (J∘a2) (c t) (φ' t•w)⟫)) =
  φ 1*⟪a3 G (J q) (aZ (J q) w),c' 1⟫ -
    φ 0*⟪a3 G (J p) (aZ (J p) w),c' 0⟫:=by
 let F:E6->E6:=J∘a2;have aD:KO (fderiv R F) W6 :=bU;let zf (s t:R):E6:=c t+(s*φ t)•w
 let η (s t:R):E6:=F (zf s t);let η' (s t:R):E6:=fderiv R F (zf s t) (c' t+(s*φ' t)•w)
 let ae (s t:R):E6:=fderiv R F (zf s t) (φ t•w)
 let aa (s t:R):E6 :=fderiv R (fderiv R F) (zf s t) (φ t•w) (c' t+(s*φ' t)•w) +
  fderiv R F (zf s t) (φ' t•w)
 let Φ' (s t:R):R :=⟪fderiv R (a3 G) (η s t) (ae s t) (η' s t)+a3 G (η s t) (aa s t),η' s t⟫ +
  ⟪a3 G (η s t) (η' s t),aa s t⟫
 have ap:∀ t∈Icc (0:R) 1,η 0 t=c t∧η' 0 t=c' t:=fun t ht=>by
  refine⟨?_,?_⟩
  · simp only[η,F,Z0,zf,K9,Kf,K5]
    exact aB (ab t ht)
  · simp only[η',F,zf,K9,Kf,K5]
    have k:c t=J (a2 (c t)):=(aB (ab t ht)).symm
    conv_lhs=>rw[k]
    rw[bS,aU.2 (bf ht ab (ah t ht))]
 have aG:KM (fun t=>Φ' 0 t) (Icc 0 1) :=
  al.congr fun t _ => by simp only[Φ',η,η',ae,aa,zf,F,K9,Kf,K5]
 change (1/2:R)*(∫ t in (0:R)..1,
  (⟪fderiv R (a3 G) (F (c t)) (fderiv R F (c t) (φ t•w)) (fderiv R F (c t) (c' t)) +
    a3 G (F (c t)) (fderiv R (fderiv R F) (c t) (φ t•w) (c' t)+fderiv R F (c t) (φ' t•w)),
    fderiv R F (c t) (c' t)⟫ +
   ⟪a3 G (F (c t)) (fderiv R F (c t) (c' t)),
    fderiv R (fderiv R F) (c t) (φ t•w) (c' t)+fderiv R F (c t) (φ' t•w)⟫)) = _
 rw[<-ZW fun t _ => (show Φ' 0 t = _ by simp only[Φ',η,η',ae,aa,zf,K9,Kf,K5])]
 let V₀ (t:R):E6:=fderiv R F (c t) (φ t•w)
 let V₀' (t:R):E6 :=fderiv R (fderiv R F) (c t) (c' t) (φ t•w)+fderiv R F (c t) (φ' t•w)
 let g (t:R):R:=⟪a3 G (c t) (V₀ t),c' t⟫
 have d:∀ t∈Icc (0:R) 1,V₀ t=φ t•aZ (c t) w ∧
    aX (a2 (c t)) (V₀ t):=fun t ht=>by
  have k:c t=J (a2 (c t)):=(aB (ab t ht)).symm;have he:V₀ t=aZ (c t) (φ t•w):=by
    dsimp only[V₀];conv_lhs=>rw[k];rw[bS,<-k]
  refine⟨he.trans (map_smul _ _ _),?_⟩
  have hp:aX (a2 (c t)) (aZ (J (a2 (c t))) (φ t•w)) :=fS (a2 (c t)) (φ t•w);rwa[<-k,<-he] at hp
 have af:∀ t∈Icc (0:R) 1,KP V₀ (V₀' t) (Icc 0 1) t:=fun t ht=>by
  have ag:c t∈W6:=aV (c6 (ab t ht))
  exact (((cS aD ag)).comp_hasDerivWithinAt t (ah t ht)).clm_apply
    ((aJ t).hasDerivWithinAt.smul_const w)
 have aH:∀ t∈Icc (0:R) 1,KP g ((1/2:R)*Φ' 0 t) (Icc 0 1) t :=
  fun t ht=>by
    have ag:c t∈W6:=aV (c6 (ab t ht));have k:aX (a2 (c t)) (c' t):=bf ht ab (ah t ht)
    have hd:=cg G (ab t ht) (ah t ht) (af t ht) (an t ht)
      k (d t ht).2 k
    refine hd.congr_deriv ?_;have ac:=ap t ht;have ao:aa 0 t=V₀' t:=by
      simp only[aa,V₀',zf,K9,Kf,K5];rw[cH aM ag (φ t•w) (c' t)]
    have am:ae 0 t=V₀ t:=by simp[ae,V₀,zf]
    have aI:=dH G (a2 (c t)) (d t ht).2 k k;rw[aB (ab t ht),cM G ag (V₀ t) (c' t)] at aI
    have aN:⟪a3 G (c t) (c' t),O G (c t) (c' t) (V₀ t)⟫ =
       ⟪a3 G (c t) (O G (c t) (c' t) (V₀ t)),c' t⟫:=by
      rw[bX,Jf]
    simp only[Φ',ac.1,ac.2,ao,am,Kk,Jp,K5,Ji,Jk,map_sub,bX G (c t) (c' t) (V₀' t),
      Jf (c' t) (a3 G (c t) (V₀' t))]
    linarith
 have ak:KM (fun t=>(1/2:R)*Φ' 0 t) (Icc 0 1) :=continuousOn_const.mul aG;rw[<-ZZ,gu ak aH]
 simp only[g,(d 1 ⟨Kn,Kp⟩).1,(d 0 ⟨Kp,Kn⟩).1,aE,aF,map_smul,Jm,Jc,Jd]
def gW(d:R):S2 :=⟨fW (Q1 d) (Q2 d) 0,
  eb (by have:=Real.cos_sq_add_sin_sq d;linarith)⟩
lemma iK:gW Q5=b8 (gW 0):=by
 apply QC;ext i;change (fW _ _ _) i=(-(fW _ _ _)) i;rw[PiLp.neg_apply]
 fin_cases i <;> simp[ek,el,em]
lemma gA(a b:R):‖(gW b:E3)-(gW a:E3)‖^2≤2*(b-a)^2:=by
 rw[EuclideanSpace.norm_eq,YX (Finset.sum_nonneg fun _ _ => JU _),YC]
 simp only[gW,PiLp.sub_apply,ek,el,em,Kk,YV,sq_abs,zero_pow two_ne_zero,K5]
 have hc:(Q1 b-Q1 a)^2≤(b-a)^2:=sq_le_sq.2 (by
  have h:=convex_univ.norm_image_sub_le_of_norm_deriv_le (fun _ _ => Real.differentiableAt_cos)
   (fun x _ => by rw[Real.deriv_cos,YV,abs_neg];exact Real.abs_sin_le_one x)
   (mem_univ a) (mem_univ b)
  simpa only [YV,Kb] using h)
 have hs:(Q2 b-Q2 a)^2≤(b-a)^2:=sq_le_sq.2 (by
  have h:=convex_univ.norm_image_sub_le_of_norm_deriv_le (fun _ _ => Real.differentiableAt_sin)
   (fun x _ => by rw[Real.deriv_sin,YV];exact Real.abs_cos_le_one x)
   (mem_univ a) (mem_univ b)
  simpa only [YV,Kb] using h)
 linarith
lemma dc(G:QK a9 (bb×bb)) {c c':R->E6} {p q:S2×S2} (b3:c 0=J p) (bg:c 1=J q) (d:KM c' (Icc 0 1))
  (ae:∀ t∈Icc (0:R) 1,KP c (c' t) (Icc 0 1) t)
  (ap:∀ t∈Icc (0:R) 1,
   KP c' (O G (c t) (c' t) (c' t)) (Icc 0 1) t)
  (ab:∀ t∈Icc (0:R) 1,‖aL (c t)‖=1∧‖aC (c t)‖=1)
  {φ φ':R->R} (an:∀ t:R,KQ φ (φ' t) t) (ad:Continuous φ')
  (aG:∀ t∈Icc (0:R) 1,|φ t| ≤ 1) (w:E6) :
  ∃ δ₁:R,0<δ₁ ∧(∀ s,|s| ≤ δ₁ →
    KM (cW c c' φ φ' w s) (Icc 0 1) ∧
    (∀ t∈Icc (0:R) 1,KP (bW c φ w s) (cW c c' φ φ' w s t) (Icc 0 1) t) ∧
    (∀ t∈Icc (0:R) 1,‖aL (bW c φ w s t)‖=1∧‖aC (bW c φ w s t)‖=1) ∧
    (∀ t∈Icc (0:R) 1,‖bW c φ w s t-c t‖≤1/4)) ∧
   g5 G c c' φ φ' w 0=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (c t) (c' t),c' t⟫ ∧
   KQ (g5 G c c' φ φ' w)
    (φ 1*⟪a3 G (J q) (aZ (J q) w),c' 1⟫ -
     φ 0*⟪a3 G (J p) (aZ (J p) w),c' 0⟫) 0:=by
 let F:E6->E6:=J∘a2;let η:R->R->E6:=bW c φ w;let η':R->R->E6:=cW c c' φ φ' w
 let E:R->R:=g5 G c c' φ φ' w;obtain⟨LF,aN,al⟩:=fm
 have k:KM c (Icc 0 1):=fun t ht=>(ae t ht).continuousWithinAt
 have aH:Continuous φ:=continuous_iff_continuousAt.2 fun t=>(an t).continuousAt
 let δ₁:R:=min ((4*(‖w‖+1))⁻¹) ((4*LF*(‖w‖+1))⁻¹);have aa:0<δ₁:=KB (by positivity) (by positivity)
 have ac:∀{s t},|s| ≤ δ₁->t∈Icc (0:R) 1 →
   ‖(s*φ t)•w‖≤1/4∧LF*‖(s*φ t)•w‖≤1/4:=fun {s t} hs ht=>by
  have aE:‖(s*φ t)•w‖ ≤ |s| * (‖w‖+1):=by
   rw[K1,YV,abs_mul]
   calc
    |s| * |φ t| * ‖w‖ ≤ |s| * 1*‖w‖:=by gcongr;exact aG t ht
    _ ≤ |s| * (‖w‖+1):=by rw[Ka];gcongr;linarith
  refine⟨aE.trans ?_,(JQ aE aN.le).trans ?_⟩
  ·have h1 : |s| ≤ (4*(‖w‖+1))⁻¹:=hs.trans (KA _ _);have h2:0<‖w‖+1:=by positivity
   exact (JR h1 h2.le).trans (by field_simp;norm_num)
  ·have h1 : |s| ≤ (4*LF*(‖w‖+1))⁻¹:=hs.trans (Kz _ _);have h2:0<‖w‖+1:=by positivity
   calc
    LF*(|s| * (‖w‖+1)) = |s| * (LF*(‖w‖+1)):=by ring
    _ ≤ (4*LF*(‖w‖+1))⁻¹ * (LF*(‖w‖+1)):=by gcongr
    _ = 1/4:=by field_simp
 have aF:∀{s t},|s| ≤ δ₁->t∈Icc (0:R) 1->c t+(s*φ t)•w∈W6 :=
  fun {_ t} hs ht=>aV (fl (ab t ht) ((ac hs ht).1.trans (by norm_num)))
 have hDF:KO (fderiv R F) W6 :=bU;have bk:KO (fderiv R (fderiv R F)) W6 :=bO
 have hDA:KO (fderiv R (a3 G)) W6 :=dz G;have af:=fp k d ae ab an ad al ac aF
 have ah:∀ t∈Icc (0:R) 1,η 0 t=c t∧η' 0 t=c' t:=fun t ht=>by
  have h1:η 0 t=c t:=by
   simp only[η,bW,K9,Kf,K5];exact aB (ab t ht)
  have h2:η' 0 t=c' t:=by
   simp only[η',cW,K9,Kf,K5];have bh:c t=J (a2 (c t)):=(aB (ab t ht)).symm
   rw[bh,bS,aU.2 (bf ht ab (ae t ht))]
  exact⟨h1,h2⟩
 have aI:E 0=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (c t) (c' t),c' t⟫:=by
  refine Ja ((1/2:R) * ·) (ZW fun t ht => ?_);have ht':t∈Icc (0:R) 1:=by rwa[Q6 Kn] at ht
  change ⟪a3 G (η 0 t) (η' 0 t),η' 0 t⟫ = _;rw[(ah t ht').1,(ah t ht').2]
 let zf (s t:R):E6:=c t+(s*φ t)•w;let bj (s t:R):E6:=fderiv R F (zf s t) (φ t•w)
 let ak (s t:R):E6 :=fderiv R (fderiv R F) (zf s t) (φ t•w) (c' t+(s*φ' t)•w) +
  fderiv R F (zf s t) (φ' t•w)
 let Φ (s t:R):R:=⟪a3 G (η s t) (η' s t),η' s t⟫
 let Φ' (s t:R):R :=⟪fderiv R (a3 G) (η s t) (bj s t) (η' s t)+a3 G (η s t) (ak s t),η' s t⟫ +
  ⟪a3 G (η s t) (η' s t),ak s t⟫
 obtain⟨a,aJ,Φ0,am,ao,ag⟩ :=iw aM (fun _ => aQ _) (az G)
   (fun hz=>fB G hz) aa w k d aH ad aF
 refine⟨δ₁,aa,af,aI,aJ.congr_deriv ?_⟩
 have hΦ0eq':∀ t∈Icc (0:R) 1,Φ0 t =⟪fderiv R (a3 G) ((J∘a2) (c t))
      (fderiv R (J∘a2) (c t) (φ t•w)) (fderiv R (J∘a2) (c t) (c' t)) +
    a3 G ((J∘a2) (c t))
      (fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +fderiv R (J∘a2) (c t) (φ' t•w)),
    fderiv R (J∘a2) (c t) (c' t)⟫ +
   ⟪a3 G ((J∘a2) (c t)) (fderiv R (J∘a2) (c t) (c' t)),
    fderiv R (fderiv R (J∘a2)) (c t) (φ t•w) (c' t) +
      fderiv R (J∘a2) (c t) (φ' t•w)⟫:=fun t ht=>by
  rw[ag t ht];simp only[gX,K9,Kf,K5]
 have aD:=f9 G b3 bg ae ap ab an w (am.congr fun t ht=>(hΦ0eq' t ht).symm)
 rw[ao,ZW fun t ht=>hΦ0eq' t (by rwa[Q6 Kn] at ht)]
 exact aD
lemma fa(G:QK a9 (bb×bb)) {r₀ c₀:R} {sc sc':S2×S2->S2×S2->R->E6} {sE:S2×S2->S2×S2->R}
  (iS:0< r₀) (hC:r₀≤1/16) (_ : 0<c₀)
  (e2:∀(p q:S2×S2),‖J q-J p‖≤ r₀ →
    sc p q 0=J p∧sc p q 1=J q ∧
    (∀ t:R,KQ (sc p q) (sc' p q t) t) ∧
    Continuous (sc' p q) ∧
    (∀ t∈Icc (0:R) 1,
      KP (sc' p q) (O G (sc p q t) (sc' p q t) (sc' p q t)) (Icc 0 1) t) ∧
    (∀ t∈Icc (0:R) 1,‖sc' p q t‖≤2*‖J q-J p‖ ∧‖sc p q t-J p‖≤2*‖J q-J p‖) ∧
    (∀ t∈Icc (0:R) 1,‖aL (sc p q t)‖=1∧‖aC (sc p q t)‖=1) ∧
    (∀ t∈Icc (0:R) 1,sc (bJ p) (bJ q) t = -sc p q t ∧sc' (bJ p) (bJ q) t = -sc' p q t) ∧
    sE p q=(1/2:R)*∫ t in (0:R)..1,
      ⟪a3 G (sc p q t) (sc' p q t),sc' p q t⟫ ∧
    (c₀/2)*‖J q-J p‖^2≤sE p q ∧
    (∀(η η':R->E6),KM η' (Icc 0 1) →
      (∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t) →
      η 0=J p->η 1=J q →
      (∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1) →
      (∀ t∈Icc (0:R) 1,‖η t-J p‖≤1/2) →
      sE p q≤(1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫))
  {N:ℕ} (hN2:2≤N)
  (xs:Fin N->S2×S2)
  (bp:∀ i:Fin N,‖J (if h:(i:ℕ)+1<N then xs ⟨(i:ℕ)+1,h⟩ else bJ (xs ⟨0,by omega⟩))-J (xs i)‖≤ r₀)
  (d2:∀ i:Fin N,‖J (if h:(i:ℕ)+1<N then xs ⟨(i:ℕ)+1,h⟩ else bJ (xs ⟨0,by omega⟩))-J (xs i)‖< r₀/2)
  (d1:IsMinOn (fun x:Fin N->S2×S2=>∑ i:Fin N,sE (x i) (if h:(i:ℕ)+1<N then x ⟨(i:ℕ)+1,h⟩ else bJ (x
     ⟨0,by omega⟩)))
    {x | ∀ i:Fin N,‖J (if h:(i:ℕ)+1<N then x ⟨(i:ℕ)+1,h⟩ else bJ (x ⟨0,by omega⟩))-J (x i)‖≤ r₀} xs)
  (aE:∀(k:ℕ) (hk:k+1<N),
    sc' (xs ⟨k+1,hk⟩) (if h:(k+1)+1<N then xs ⟨(k+1)+1,h⟩ else bJ (xs ⟨0,by omega⟩)) 0 =
    sc' (xs ⟨k,by omega⟩) (if h:k+1<N then xs ⟨k+1,h⟩ else bJ (xs ⟨0,by omega⟩)) 1)
  (aF :
    sc' (xs ⟨0,by omega⟩) (if h:0+1<N then xs ⟨0+1,h⟩ else bJ (xs ⟨0,by omega⟩)) 0 =
    -sc' (xs ⟨N-1,by omega⟩) (if h:(N-1)+1<N then xs ⟨(N-1)+1,h⟩ else bJ (xs ⟨0,by omega⟩)) 1) :
  ∃(ε:R) (γ γ':R->E6),
    0<ε∧γ 1 = -γ 0∧γ' 1 = -γ' 0∧γ' 0≠0 ∧
    KM γ' (Icc 0 1) ∧
    (∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t) ∧
    (∀ t∈Icc (0:R) 1,KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t) ∧
    (∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1) ∧
    (∀(η η':R->E6),KM η' (Icc 0 1) →
      (∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t) →
      η 1 = -η 0 →
      (∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1) →
      (∀ t∈Icc (0:R) 1,‖η t-γ t‖≤ε) →
      (1/2:R)*∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫ ≤
        (1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫):=by
 have aD:0<N:=by omega
 have ab:(0:R)<N:=Nat.cast_pos.2 aD;have af:(N:R)≠0:=Ku ab
 let ae (x:Fin N->S2×S2) (i:Fin N):S2×S2 :=if h:(i:ℕ)+1<N then x ⟨(i:ℕ)+1,h⟩ else bJ (x ⟨0,aD⟩)
 let KN:Set (Fin N->S2×S2):={x | ∀ i:Fin N,‖J (ae x i)-J (x i)‖≤ r₀}
 let Fd (x:Fin N->S2×S2):R:=∑ i:Fin N,sE (x i) (ae x i);let an (i:Fin N):R->E6:=sc (xs i) (ae xs i)
 let ag (i:Fin N):R->E6:=sc' (xs i) (ae xs i);let iZ:Fin N:=⟨0,aD⟩;let iL:Fin N:=⟨N-1,by omega⟩
 have al:=fun i:Fin N=>e2 (xs i) (ae xs i) (bp i)
 let ah (t:R):Fin N:=⟨min (N-1) ⌊(N:R)*t⌋₊,by omega⟩
 let γ (t:R):E6:=an (ah t) ((N:R)*t-(ah t:ℕ));let γ' (t:R):E6:=(N:R)•ag (ah t) ((N:R)*t-(ah t:ℕ))
 have d:∀(i:Fin N) {t:R},t∈Icc ((i:R)/N) (((i:R)+1)/N) →
    γ t=an i ((N:R)*t-(i:R)) ∧
    γ' t=(N:R)•ag i ((N:R)*t-(i:R)):=by
  intro i t ht;have iP:(i:R)≤(N:R)*t:=by
    have:=(div_le_iff₀ ab).1 ht.1;linarith
  have iO:(N:R)*t≤(i:R)+1:=by
    have:=(le_div_iff₀ ab).1 ht.2;linarith
  rcases lt_or_eq_of_le iO with hlt | heq
  · have ct : ⌊(N:R)*t⌋₊ = (i:ℕ) :=
      (Nat.floor_eq_iff (JS ab.le (le_trans (by positivity) ht.1))).2 ⟨iP,hlt⟩
    have bo:ah t=i:=YT (by dsimp[ah];rw[ct];omega)
    simp only[γ,γ',bo,and_self]
  · have h6:(N:R)*t-(i:R)=1:=by linarith
    have ct : ⌊(N:R)*t⌋₊ = (i:ℕ)+1:=by
      rw[heq];exact_mod_cast Nat.floor_natCast ((i:ℕ)+1)
    by_cases aJ:(i:ℕ)+1<N
    · have bo:ah t=⟨(i:ℕ)+1,aJ⟩:=YT (by dsimp[ah];rw[ct];omega)
      have h5:(N:R)*t-(((i:ℕ)+1:ℕ):R)=0:=by push_cast;linarith
      simp only[γ,γ',bo,h5,h6];refine⟨?_,by dsimp only[ag,ae];rw[aE (i:ℕ) aJ]⟩
      dsimp only[an];rw[(al ⟨(i:ℕ)+1,aJ⟩).1,(al i).2.1,show ae xs i=xs ⟨(i:ℕ)+1,aJ⟩ from
        dif_pos aJ]
    · have hiL:(i:ℕ)=N-1:=by omega
      have bo:ah t=i:=YT (by dsimp[ah];rw[ct];omega)
      simp only[γ,γ',bo,and_self]
 have bh:∀(i:Fin N) {t:R},t∈Icc ((i:R)/N) (((i:R)+1)/N) →
    (N:R)*t-(i:R)∈Icc (0:R) 1:=fun i {t} ht=>by
  have h1:=(div_le_iff₀ ab).1 ht.1;have h2:=(le_div_iff₀ ab).1 ht.2;exact⟨by linarith,by linarith⟩
 have bi:∀(i:Fin N) {t:R} (ht:t∈Icc ((i:R)/N) (((i:R)+1)/N)),
    KP γ (γ' t) (Icc ((i:R)/N) (((i:R)+1)/N)) t ∧
    KP γ' (O G (γ t) (γ' t) (γ' t))
      (Icc ((i:R)/N) (((i:R)+1)/N)) t:=fun i {t} ht=>by
  have dw:KQ (fun τ=>(N:R)*τ-(i:R)) (N:R) t:=by
    simpa using ((JK t).const_mul (N:R)).sub_const (i:R)
  have ip:KQ (sc (xs i) (ae xs i)) (sc' (xs i) (ae xs i) ((N:R)*t-(i:R)))
      ((N:R)*t-(i:R)):=(al i).2.2.1 _
  have hd1:=(ip.hasFDerivAt.comp_hasDerivAt t dw).hasDerivWithinAt
    (s:=Icc ((i:R)/N) (((i:R)+1)/N))
  have hd1':KP γ (γ' t) (Icc ((i:R)/N) (((i:R)+1)/N)) t :=
    (hd1.congr (fun τ hτ=>(d i hτ).1) (d i ht).1).congr_deriv
      (by rw[(d i ht).2,Zg])
  have hu:=bh i ht
  have hd2:=((((al i).2.2.2.2.1 _ hu).hasFDerivWithinAt.comp_hasDerivWithinAt t
    dw.hasDerivWithinAt (fun τ hτ=>bh i hτ)).congr_deriv
      (Zg _ _ _)).const_smul (N:R)
  have hd2':KP γ' (O G (γ t) (γ' t) (γ' t))
      (Icc ((i:R)/N) (((i:R)+1)/N)) t :=
    (hd2.congr (fun τ hτ=>(d i hτ).2) (d i ht).2).congr_deriv (by
      rw[(d i ht).1,(d i ht).2];dsimp only[an,ag];rw[map_smul,map_smul,smul_apply])
  exact⟨hd1',hd2'⟩
 have bn:∀(k:ℕ),k≤N->∀ t∈Icc (0:R) ((k:R)/N),
    KP γ (γ' t) (Icc 0 ((k:R)/N)) t ∧
    KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 ((k:R)/N)) t:=by
  intro k hk
  induction k with
  | zero =>
    intro t ht;simp only[Nat.cast_zero,zero_div] at ht ⊢
    have:Icc (0:R) 0={0}:=Icc_self 0
    have iT:t=0:=le_antisymm ht.2 ht.1;subst iT;rw[this]
    have z:∀ g (w:E6),KP g w {0} 0:=fun _ _=>by
      simp[KP,HasDerivWithinAt,hasDerivAtFilter_iff_isLittleO]
    exact⟨z _ _,z _ _⟩
  | succ m ih =>
    intro t ht;let im:Fin N:=⟨m,by omega⟩
    have cy:Icc (0:R) ((m:R)/N)∪Icc ((m:R)/N) (((m+1:ℕ):R)/N) =
        Icc 0 (((m+1:ℕ):R)/N):=by
      refine Icc_union_Icc_eq_Icc (by positivity) ?_
      gcongr;exact_mod_cast Nat.le_succ m
    have aI:(((m+1:ℕ):R)/N)=((im:R)+1)/N:=by simp[im]
    rcases lt_trichotomy t ((m:R)/N) with hlt | rfl | hgt
    · have am:=ih (by omega) t ⟨ht.1,hlt.le⟩
      have ak:Icc (0:R) ((m:R)/N) ∈
          nhdsWithin t (Icc 0 (((m+1:ℕ):R)/N)) :=
        mem_nhdsWithin.2 ⟨Iio ((m:R)/N),isOpen_Iio,hlt,
          fun u ⟨hu1,hu2⟩=>⟨hu2.1,Kr hu1⟩⟩
      exact⟨am.1.mono_of_mem_nhdsWithin ak,am.2.mono_of_mem_nhdsWithin ak⟩
    · have am:=ih (by omega) ((m:R)/N) ⟨by positivity,Kp⟩
      have aG:=bi im ⟨Kp,by dsimp[im];gcongr;linarith⟩
      rw[<-cy,aI];exact⟨am.1.union aG.1,am.2.union aG.2⟩
    · have aG:=bi im ⟨hgt.le,by simpa[aI] using ht.2⟩
      have ak:Icc ((im:R)/N) (((im:R)+1)/N) ∈
          nhdsWithin t (Icc 0 (((m+1:ℕ):R)/N)) :=
        mem_nhdsWithin.2 ⟨Ioi ((m:R)/N),isOpen_Ioi,hgt,
          fun u ⟨hu1,hu2⟩=>⟨Kr hu1,by simpa[aI] using hu2.2⟩⟩
      exact⟨aG.1.mono_of_mem_nhdsWithin ak,aG.2.mono_of_mem_nhdsWithin ak⟩
 have bg:((N:R)/N)=1:=div_self af
 have hγd:∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t :=
  fun t ht=>by simpa only [bg] using (bn N Kp t (by simpa only [bg] using ht)).1
 have hγ'':∀ t∈Icc (0:R) 1,
    KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t :=
  fun t ht=>by simpa only [bg] using (bn N Kp t (by simpa only [bg] using ht)).2
 have aN:KM γ' (Icc 0 1):=fun t ht=>(hγ'' t ht).continuousWithinAt
 have ew:γ 0=J (xs iZ)∧γ' 0=(N:R)•ag iZ 0:=by
  have h:=d iZ (t:=0) ⟨by simp[iZ],by dsimp[iZ];positivity⟩
  simpa[an,iZ,(al iZ).1] using h
 have c0:γ 1 = -γ 0∧γ' 1 = -γ' 0:=by
  have h7:(1:R)∈Icc ((iL:R)/N) (((iL:R)+1)/N):=by
    have e1:(iL:R)+1=N:=by dsimp[iL];exact_mod_cast (show N-1+1=N by omega)
    refine⟨(div_le_one ab).2 (by linarith),by rw[e1,div_self af]⟩
  have hF:(N:R)*1-(iL:R)=1:=by
    have e1:(iL:R)+1=N:=by dsimp[iL];exact_mod_cast (show N-1+1=N by omega)
    linarith
  have h:=d iL h7
  dsimp only[an] at h;rw[hF,(al iL).2.1,show ae xs iL=bJ (xs iZ) from dif_neg (by dsimp[iL];omega),
    cd,<-ew.1] at h
  refine⟨h.1,?_⟩;rw[h.2,ew.2];dsimp only[ag,ae,iZ,iL];rw[aF,Ki,Km]
 have aH:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1:=fun t ht=>by
  let i:Fin N:=ah t;have bj:(N:R)*t-(i:R)∈Icc (0:R) 1:=by
    dsimp only[i,ah];have iR:0≤(N:R)*t:=JS ab.le ht.1
    have hle:(N:R)*t≤N:=by simpa using JQ ht.2 ab.le
    refine⟨sub_nonneg.2 ?_,sub_le_iff_le_add.2 ?_⟩
    ·exact (Nat.cast_le.2 (Kz _ _)).trans (Nat.floor_le iR)
    · by_cases hlt : ⌊(N:R)*t⌋₊ ≤ N-1
      ·rw[min_eq_right hlt];linarith[Nat.lt_floor_add_one ((N:R)*t)]
      · rw[J2 (by omega)]
        have:((N-1:ℕ):R)+1=N:=by exact_mod_cast (show N-1+1=N by omega)
        linarith
  exact (al i).2.2.2.2.2.2.1 _ bj
 have bk:γ' 0≠0:=by
  intro h0;let sp (t:R):R:=⟪a3 G (γ t) (γ' t),γ' t⟫
  have e3:∀ t∈Icc (0:R) 1,KP sp 0 (Icc 0 1) t:=fun t ht=>by
    have fe:=bf ht aH (hγd t ht)
    simpa[sub_self] using
      cg G (aH t ht) (hγd t ht) (hγ'' t ht) (hγ'' t ht) fe fe fe
  have hD:∀ t∈Icc (0:R) 1,sp t=0:=fun t ht=>by
    have cc:=(convex_Icc (0:R) 1).is_const_of_fderivWithin_eq_zero
      (fun τ hτ=>(e3 τ hτ).differentiableWithinAt)
      (fun τ hτ=>by
        refine Zj fun r => ?_
        have h1:=Ja (fun L=>L r) ((e3 τ hτ).hasFDerivWithinAt.fderivWithin
          (KF (zero_lt_one' R) τ hτ))
        simpa using h1)
      ht ⟨Kp,Kn⟩
    simpa[sp,h0] using cc
  have hc:∀ t∈Icc (0:R) 1,γ' t=0:=fun t ht=>by
    by_contra iQ;exact Ku (dm G (γ t) iQ) (hD t ht)
  have hg:γ 1=γ 0:=by
    apply KC R fun ζ => ?_
    have hd:∀ t∈Icc (0:R) 1,KP (fun τ=>⟪γ τ,ζ⟫) 0 (Icc 0 1) t :=
      fun t ht=>by simpa[hc t ht] using (hγd t ht).inner R (JL t (Icc 0 1) ζ)
    have:=gu JA hd
    simp only[Y8] at this;linarith
  have i1:γ 0=0:=by
    have : -γ 0=γ 0:=c0.1.symm.trans hg
    have h1:(2:R)•γ 0=0:=by rw[two_smul];nth_rw 1 [<-this];exact neg_add_cancel _
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have h3:=(aH 0 ⟨Kp,Kn⟩).1;simp[i1] at h3
 have ao:∀(f:R->R),KM f (Icc 0 1) →
    ∫ t in (0:R)..1,f t =
      ∑ i:Fin N,(N:R)⁻¹ * ∫ u in (0:R)..1,f (((i:R)+u)/N):=by
  intro f hf
  have ho:(∑ k∈Finset.range N,
      ∫ t in ((k:R)/N)..(((k+1:ℕ):R)/N),f t)=∫ t in (0:R)..1,f t:=by
    have h:=intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=fun k:ℕ=>(k:R)/N)
      (n:=N) fun k hk=>(hf.mono (fun t ht =>⟨(by positivity:(0:R)≤(k:R)/N).trans ht.1,
          ht.2.trans ((div_le_one ab).2 (by exact_mod_cast hk))⟩)).intervalIntegrable_of_Icc
        (by gcongr;exact_mod_cast Nat.le_succ k)
    simpa[zero_div,div_self af] using h
  rw[<-ho,Fin.sum_univ_eq_sum_range (fun k:ℕ=>(N:R)⁻¹ * ∫ u in (0:R)..1,f (((k:R)+u)/N))]
  refine Zw rfl fun k _ => ?_
  have cr:=intervalIntegral.integral_comp_mul_add (fun t=>f t) (inv_ne_zero af)
    ((k:R)/N) (a:=(0:R)) (b:=1)
  simp only[inv_inv,Je] at cr;have hl:(N:R)⁻¹ * 0+(k:R)/N=(k:R)/N:=by ring
  have hr:(N:R)⁻¹ * 1+(k:R)/N=((k+1:ℕ):R)/N:=by push_cast;ring
  have iN:∀ u:R,f ((N:R)⁻¹ * u+(k:R)/N)=f (((k:R)+u)/N) :=fun u=>Ja f (by ring)
  simp_rw[iN] at cr;rw[hl,hr] at cr;rw[cr,<-Kd,J5 af,Kb]
 refine⟨r₀/8,γ,γ',by positivity,c0.1,c0.2,bk,aN,hγd,hγ'',aH,?_⟩
 intro η η' b3 eT hS c1 ad;have hY:KM η (Icc 0 1):=fun t ht=>(eT t ht).continuousWithinAt
 have hR:KM γ (Icc 0 1):=fun t ht=>(hγd t ht).continuousWithinAt
 let y:Fin N->S2×S2:=fun i=>a2 (η ((i:R)/N))
 have cx:∀ i:Fin N,((i:R)/N)∈Icc (0:R) 1 ∧(((i:R)+1)/N)∈Icc (0:R) 1:=fun i =>
  ⟨⟨by positivity,(div_le_one ab).2 (Nat.cast_le.2 i.2.le)⟩,
   ⟨by positivity,(div_le_one ab).2 (by exact_mod_cast i.2)⟩⟩
 have bt:∀ i:Fin N,J (y i)=η ((i:R)/N) :=fun i=>aB (c1 _ (cx i).1)
 have hL:∀ i:Fin N,J (ae y i)=η (((i:R)+1)/N):=fun i=>by
  dsimp only[ae];split_ifs with h
  ·simpa[Nat.cast_add,Nat.cast_one] using bt ⟨(i:ℕ)+1,h⟩
  · have aJ:((i:R)+1)/N=1:=by
      rw[show (i:R)+1=N by exact_mod_cast (show (i:ℕ)+1=N by omega),div_self af]
    rw[cd,bt ⟨0,aD⟩,aJ];simpa using hS.symm
 have eg:∀ i:Fin N,J (xs i)=γ ((i:R)/N):=fun i=>by
  have h:=(d i ⟨Kp,by gcongr;linarith⟩).1
  dsimp only[an] at h;rw[J4 _ af,Kk,(al i).1] at h;exact h.symm
 have hK:∀ i:Fin N,J (ae xs i)=γ (((i:R)+1)/N):=fun i=>by
  have h:=(d i ⟨by gcongr;linarith,Kp⟩).1
  dsimp only[an] at h;rw[J4 _ af,add_sub_cancel_left,(al i).2.1] at h;exact h.symm
 have en:y∈KN:=fun i=>by
  rw[hL i,bt i];have h1:=ad _ (cx i).2;have h2:=ad _ (cx i).1
  have h3:‖γ (((i:R)+1)/N)-γ ((i:R)/N)‖< r₀/2:=by
    rw[<-hK i,<-eg i];exact d2 i
  have h7:=JY
    (η (((i:R)+1)/N)) (γ (((i:R)+1)/N)) (η ((i:R)/N))
  have h9:=JY
    (γ (((i:R)+1)/N)) (γ ((i:R)/N)) (η ((i:R)/N))
  rw[K2 (γ ((i:R)/N))] at h9;linarith
 have fb:Fd xs≤Fd y:=d1 en
 have hM:(1/2:R)*∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫ = (N:R)*Fd xs:=by
  have g3:KM (fun t=>⟪a3 G (γ t) (γ' t),γ' t⟫) (Icc 0 1) :=(((az G).continuousOn.comp hR
      fun t ht=>aV (c6 (aH t ht))).clm_apply aN).inner aN
  rw[ao _ g3,ZG,ZG];refine Zw rfl fun i _ => ?_;rw[(al i).2.2.2.2.2.2.2.2.1]
  have heq:∫ u in (0:R)..1,
      ⟪a3 G (γ (((i:R)+u)/N)) (γ' (((i:R)+u)/N)),γ' (((i:R)+u)/N)⟫ =
      (N:R)^2*∫ u in (0:R)..1,⟪a3 G (an i u) (ag i u),ag i u⟫:=by
    rw[<-ZZ];refine ZW fun u hu => ?_;rw[Q6 Kn] at hu
    have bj:((i:R)+u)/N∈Icc ((i:R)/N) (((i:R)+1)/N) :=⟨QZ (by linarith[hu.1]) ab.le,
       QZ (by linarith[hu.2]) ab.le⟩
    have h4:(N:R)*(((i:R)+u)/N)-(i:R)=u:=by
      rw[J4 _ af];ring
    rw[(d i bj).1,(d i bj).2,h4,map_smul,Jm,Jn,Jc,Jd];ring
  rw[heq];dsimp only[an,ag];field_simp
 have hX:(N:R)*Fd y ≤
    (1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫:=by
  have g3:KM (fun t=>⟪a3 G (η t) (η' t),η' t⟫) (Icc 0 1) :=(((az G).continuousOn.comp hY
      fun t ht=>aV (c6 (c1 t ht))).clm_apply b3).inner b3
  rw[ao _ g3,ZG,ZG];refine Finset.sum_le_sum fun i _ => ?_;let aa (u:R):R:=((i:R)+u)/N
  have ap:∀ u∈Icc (0:R) 1,aa u∈Icc (0:R) 1:=fun u hu =>
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg i) hu.1) ab.le,
     (div_le_one ab).2 (by
       have h1:(i:ℕ)+1≤N:=i.2;have h2:(i:R)+1≤N:=by exact_mod_cast h1
       linarith[hu.2])⟩
  let c2 (u:R):E6:=η (aa u);let ηi' (u:R):E6:=(N:R)⁻¹ • η' (aa u)
  have hm:=(e2 (y i) (ae y i) (en i)).2.2.2.2.2.2.2.2.2.2 c2 ηi'
    (fun u hu=>(continuousWithinAt_const (b:=(N:R)⁻¹)).smul
      ((b3 _ (ap u hu)).comp (((continuous_const.add JF).div_const (N:R)).continuousWithinAt) ap))
    (fun u hu=>by
      have hZ:KP aa (N:R)⁻¹ (Icc 0 1) u:=by
        simpa[aa,div_eq_mul_inv] using
          (((hasDerivWithinAt_id u (Icc 0 1)).const_add (i:R)).div_const (N:R))
      exact ((eT (aa u) (ap u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u hZ ap).congr_deriv
        (Zg _ _ _))
    (by simp[c2,aa,bt i]) (by simp[c2,aa,hL i])
    (fun u hu=>c1 (aa u) (ap u hu))
    (fun u hu=>by
      rw[bt i];have h1:=ad (aa u) (ap u hu);have h2:=ad ((i:R)/N) (cx i).1
      have bj:aa u∈Icc ((i:R)/N) (((i:R)+1)/N) :=⟨QZ (by linarith[hu.1]) ab.le,
         QZ (by linarith[hu.2]) ab.le⟩
      have h4:(N:R)*aa u-(i:R)=u:=by dsimp[aa];rw[J4 _ af];ring
      have h3:‖γ (aa u)-γ ((i:R)/N)‖≤2*r₀:=by
        rw[(d i bj).1,h4,<-eg i];exact (((al i).2.2.2.2.2.1 u hu).2).trans (by gcongr;exact bp i)
      have h7:=JY (η (aa u)) (γ (aa u)) (η ((i:R)/N))
      have h9:=JY (γ (aa u)) (γ ((i:R)/N)) (η ((i:R)/N));rw[K2 (γ ((i:R)/N))] at h9;linarith)
  have hB:(1/2:R)*∫ u in (0:R)..1,⟪a3 G (c2 u) (ηi' u),ηi' u⟫ =
      (N:R)⁻¹ ^ 2*((1/2:R)*∫ u in (0:R)..1,
        ⟪a3 G (η (aa u)) (η' (aa u)),η' (aa u)⟫):=by
    rw[<-Kd,Kc ((N:R)⁻¹ ^ 2),Kd];refine Ja ((1/2:R) * ·) ?_;rw[<-ZZ];refine ZW fun u _ => ?_
    simp only[c2,ηi',map_smul,Jm,Jn,Jc,Jd];ring
  calc
    (N:R)*sE (y i) (ae y i)
      ≤ (N:R)*((N:R)⁻¹ ^ 2*((1/2:R)*∫ u in (0:R)..1,
          ⟪a3 G (η (aa u)) (η' (aa u)),η' (aa u)⟫)) :=
        JQ (hm.trans_eq hB) ab.le
    _ = 1/2*((N:R)⁻¹ * ∫ u in (0:R)..1,
          ⟪a3 G (η (aa u)) (η' (aa u)),η' (aa u)⟫):=by field_simp
 exact hM.trans_le ((JQ fb ab.le).trans hX)
lemma eE(G:QK a9 (bb×bb)) : ∃(ε:R) (γ γ':R->E6), 0<ε∧γ 1 = -γ 0∧γ' 1 = -γ' 0∧γ' 0≠0 ∧
   KM γ' (Icc 0 1) ∧
   (∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t) ∧
   (∀ t∈Icc (0:R) 1,
     KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t) ∧
   (∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1) ∧
   (∀(η η':R->E6),KM η' (Icc 0 1) →
     (∀ t∈Icc (0:R) 1,KP η (η' t) (Icc 0 1) t) →
     η 1 = -η 0 →
     (∀ t∈Icc (0:R) 1,‖aL (η t)‖=1∧‖aC (η t)‖=1) →
     (∀ t∈Icc (0:R) 1,‖η t-γ t‖≤ε) →
     (1/2:R)*∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫ ≤
      (1/2:R)*∫ t in (0:R)..1,⟪a3 G (η t) (η' t),η' t⟫):=by
 obtain⟨r₀,c₀,C₀,sc,sc',sE,b3,e1,bt,j6,e2,ap⟩:=g1 G;have iW:0<C₀:=bt.trans_le j6
 obtain⟨N,d1⟩:=exists_nat_gt
  (max (2:R) (max (16*Q5/r₀) (128*Q5^2*C₀/(c₀*r₀^2))))
 have j2:2≤N:=by
  have:(2:R)<N:=(le_max_left _ _).trans_lt d1;exact_mod_cast this.le
 have bp:0<N:=by omega
 have hd:(0:R)<N:=Nat.cast_pos.2 bp;have iN:(N:R)≠0:=Ku hd
 have j1:16*Q5/r₀<N:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt d1
 have ip:128*Q5^2*C₀/(c₀*r₀^2)<N :=((le_max_right _ _).trans (le_max_right _ _)).trans_lt d1
 let d (x:Fin N->S2×S2) (i:Fin N):S2×S2 :=if h:(i:ℕ)+1<N then x ⟨(i:ℕ)+1,h⟩ else bJ (x ⟨0,bp⟩)
 have ak:∀ i:Fin N,Continuous (fun x:Fin N->S2×S2=>d x i):=fun i=>by
  dsimp only[d];split_ifs with h
  ·exact JH _
  ·exact ba.smooth.continuous.comp (JH _)
 let KN:Set (Fin N->S2×S2) :=
  {x | ∀ i:Fin N,‖J (d x i)-J (x i)‖≤ r₀}
 have bg:IsCompact KN:=by
  refine isCompact_univ.of_isClosed_subset ?_ (subset_univ _)
  have:KN = ⋂ i:Fin N,{x | ‖J (d x i)-J (x i)‖≤ r₀}:=by
   ext x;simp[KN]
  rw[this];refine isClosed_iInter fun i=>isClosed_le ?_ JE
  exact continuous_norm.comp
   ((ay.continuous.comp (ak i)).sub
     (ay.continuous.comp (JH i)))
 let al:Fin N->S2×S2:=fun i =>(gW (Q5*(i:R)/N),gW (Q5*(i:R)/N))
 have aG:∀ i:Fin N,‖J (d al i)-J (al i)‖≤2*Q5/N:=fun i=>by
  have dw:d al i =
     (gW (Q5*((i:R)+1)/N),gW (Q5*((i:R)+1)/N)):=by
   dsimp only[d];split_ifs with h
   ·simp[al,Nat.cast_add,Nat.cast_one]
   · have j8:(i:ℕ)+1=N:=by omega
     have iQ:Q5*((i:R)+1)/N=Real.pi:=by
      have:((i:R)+1)=(N:R):=by exact_mod_cast j8
      rw[this,mul_div_cancel_right₀ _ iN]
     simp[al,bJ,iQ,iK]
  rw[dw];have hg:Q5*((i:R)+1)/N-Q5*(i:R)/N=Q5/N:=by ring
  have iT:‖J (gW (Q5*((i:R)+1)/N),gW (Q5*((i:R)+1)/N)) -
     J (al i)‖^2≤(2*Q5/N)^2:=by
   rw[d8];simp only[al,J,map_sub,bs,bu];have h:=gA (Q5*(i:R)/N) (Q5*((i:R)+1)/N)
   rw[hg] at h;have h0:(2:R)*(Q5/N)^2+2*(Q5/N)^2 =(2*Q5/N)^2:=by ring
   linarith
  exact le_of_sq_le_sq iT (by positivity)
 have hZ:2*Q5/N< r₀/8:=by
  rw[div_lt_iff₀ hd];have:=(div_lt_iff₀ b3).1 j1;nlinarith
 have an:al∈KN:=fun i=>(aG i).trans (by linarith)
 let Fd (x:Fin N->S2×S2):R:=∑ i:Fin N,sE (x i) (d x i)
 have c2:KM Fd KN :=continuousOn_finsetSum _ fun i _ =>
   e2.comp ((JH i).prodMk (ak i)).continuousOn fun x hx=>hx i
 obtain⟨xs,am,aH⟩:=bg.exists_isMinOn ⟨al,an⟩ c2;have cc:Fd al<(c₀/2)*(r₀/2)^2:=by
  have jd:Fd al≤∑ _i:Fin N,2*C₀*(2*Q5/N)^2 :=Finset.sum_le_sum fun i _ =>
     (ap _ _ (an i)).2.2.2.2.2.2.2.2.2.2.1.trans
      (by gcongr;exact aG i)
  have iU:(∑ _i:Fin N,2*C₀*(2*Q5/N)^2) =
     8*Q5^2*C₀/N:=by
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   field_simp;ring
  have hlt:8*Q5^2*C₀/N<(c₀/2)*(r₀/2)^2:=by
   rw[div_lt_iff₀ hd];have j7:0<c₀*r₀^2:=by positivity
   have:=(div_lt_iff₀ j7).1 ip;nlinarith
  exact jd.trans_lt (iU▸hlt)
 have bo:∀ x∈KN,∀ i,0≤sE (x i) (d x i):=fun x hx i =>
  (by positivity:0≤(c₀/2)*‖J (d x i)-J (x i)‖^2).trans
   (ap _ _ (hx i)).2.2.2.2.2.2.2.2.2.1
 have bn:∀ i:Fin N,‖J (d xs i)-J (xs i)‖< r₀/2:=fun i=>by
  have h1:(c₀/2)*‖J (d xs i)-J (xs i)‖^2≤sE (xs i) (d xs i) :=(ap _ _ (am i)).2.2.2.2.2.2.2.2.2.1
  have h2:sE (xs i) (d xs i)≤Fd xs :=Finset.single_le_sum (fun j _ => bo xs am j) (Zx i)
  have h3:Fd xs≤Fd al:=aH an;have iT:‖J (d xs i)-J (xs i)‖^2<(r₀/2)^2:=by
   have:(c₀/2)*‖J (d xs i)-J (xs i)‖^2<(c₀/2)*(r₀/2)^2 :=(h1.trans (h2.trans h3)).trans_lt cc
   nlinarith[bt]
  nlinarith[JZ (J (d xs i)-J (xs i)),b3]
 let ae (i:Fin N):=sc (xs i) (d xs i);let ac (i:Fin N):=sc' (xs i) (d xs i)
 have ab:=fun i:Fin N=>ap (xs i) (d xs i) (am i)
 have bh:∀(k:ℕ) (hk:k+1<N),
   ac ⟨k+1,hk⟩ 0=ac ⟨k,by omega⟩ 1:=by
  intro k hk;let i0:Fin N:=⟨k,by omega⟩
  let i1:Fin N:=⟨k+1,hk⟩;have h7:i0≠i1:=fun h=>by have:=Ja YU h;dsimp[i0,i1] at this;omega
  have aI:d xs i0=xs i1:=dif_pos hk;let w:E6:=ac i0 1-ac i1 0;have aF:aX (xs i1) w:=by
   have hK:=bf ⟨Kn,Kp⟩ (ab i0).2.2.2.2.2.2.1
     ((ab i0).2.2.1 1).hasDerivWithinAt
   have hL:=bf ⟨Kp,Kn⟩ (ab i1).2.2.2.2.2.2.1
     ((ab i1).2.2.1 0).hasDerivWithinAt
   rw[(ab i0).2.1,aI,bH] at hK;rw[(ab i1).1,bH] at hL
   exact⟨by simp only[w,ac,aI,map_sub,Jk,hK.1,hL.1,Kk],
         by simp only[w,ac,aI,map_sub,Jk,hK.2,hL.2,Kk]⟩
  obtain⟨g3,fb,bl,cr,ct⟩:=dc G (ab i0).1
   ((ab i0).2.1.trans (Ja J aI)) (ab i0).2.2.2.1.continuousOn
   (fun t _ => ((ab i0).2.2.1 t).hasDerivWithinAt) (ab i0).2.2.2.2.1 (ab i0).2.2.2.2.2.2.1
   (φ:=fun t=>t) (φ':=fun _ => 1) JK JE
   (fun t ht=>by rw[JV ht.1];exact ht.2) w
  obtain⟨h6,fe,bm,cx,cy⟩:=dc G (ab i1).1 (ab i1).2.1
   (ab i1).2.2.2.1.continuousOn (fun t _ => ((ab i1).2.2.1 t).hasDerivWithinAt)
   (ab i1).2.2.2.2.1 (ab i1).2.2.2.2.2.2.1
   (φ:=fun t=>1-t) (φ':=fun _ => -1)
   (fun t=>((JJ t (1:R)).sub (JK t)).congr_deriv (zero_sub 1))
   JE (fun t ht=>by rw[JV (by linarith[ht.2])];linarith[ht.1]) w
  let q (s:R):S2×S2:=a2 (J (xs i1)+s•w);have aD:ContinuousAt (fun s=>Z4 xs i1 (q s)) 0:=by
   refine continuousAt_pi.2 fun j => ?_;by_cases hj:j=i1
   · rw[hj];simp only[Z3]
     have h0:J (xs i1)+(0:R)•w∈W6:=by simp[aQ]
     have dv:Continuous (fun s:R=>J (xs i1)+s•w) :=continuous_const.add (continuous_id'.smul JE)
     exact Qt (g:=a2) (f:=fun s:R=>J (xs i1)+s•w)
      (c7.continuousOn.continuousAt (aR.mem_nhds h0)) dv.continuousAt
   ·simp only[Z2 hj];exact JI
  have aN:∀ᶠ s in nhds (0:R),Z4 xs i1 (q s)∈KN ∧
     ‖J (q s)-J (xs i1)‖≤1/8 ∧ |s| ≤ min g3 h6:=by
   have h1:{x:Fin N->S2×S2 | ∀ j,‖J (d x j)-J (x j)‖< r₀} ∈
      nhds xs:=by
     have ho:IsOpen {x:Fin N->S2×S2 | ∀ j,‖J (d x j)-J (x j)‖< r₀}:=by
      rw[Set.ofPred_forall];exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_norm.comp ((ay.continuous.comp (ak j)).sub
          (ay.continuous.comp (JH j)))) JE
     exact ho.mem_nhds fun j=>(bn j).trans (half_lt_self b3)
   have hD:Z4 xs i1 (q 0)=xs:=funext fun j=>by
     by_cases hj:j=i1
     ·subst hj;simp[q,bH]
     ·simp[hj]
   have h2:∀ᶠ s in nhds (0:R),‖J (q s)-J (xs i1)‖<1/8:=by
     have hc:ContinuousAt (fun s=>‖J (q s)-J (xs i1)‖) 0:=by
      have:=(continuousAt_pi.1 aD i1)
      simp only[Z3] at this
      exact continuous_norm.continuousAt.comp
        ((ay.continuous.continuousAt.comp this).sub JI)
     exact hc.eventually (gt_mem_nhds (by simp[q,bH]))
   filter_upwards[aD.eventually (hD▸h1),h2,ZQ (0:R) (KB fb fe)] with s hs1 hs2 hs3
   exact⟨fun j=>Kr (hs1 j),Kr hs2,
     by simpa[ZK,YW] using hs3⟩
  have c0:IsLocalMin (fun s =>((1/2:R)*∫ t in (0:R)..1,
      ⟪a3 G ((J∘a2) (ae i0 t+(s*t)•w))
        (fderiv R (J∘a2) (ae i0 t+(s*t)•w) (ac i0 t+(s*1)•w)),
        fderiv R (J∘a2) (ae i0 t+(s*t)•w) (ac i0 t+(s*1)•w)⟫) +
     ((1/2:R)*∫ t in (0:R)..1,
      ⟪a3 G ((J∘a2) (ae i1 t+(s*(1-t))•w))
        (fderiv R (J∘a2) (ae i1 t+(s*(1-t))•w)
          (ac i1 t+(s * -1)•w)),
        fderiv R (J∘a2) (ae i1 t+(s*(1-t))•w)
          (ac i1 t+(s * -1)•w)⟫)) 0:=by
   filter_upwards[aN] with s ⟨hsKN,hqdist,hsδ⟩
   have bj : |s| ≤ g3:=hsδ.trans (KA _ _);have bk : |s| ≤ h6:=hsδ.trans (Kz _ _)
   change g5 G _ _ _ _ _ 0+g5 G _ _ _ _ _ 0 ≤ _;rw[cr,cx];dsimp only[ae,ac];rw[<-(ab
     i0).2.2.2.2.2.2.2.2.1,<-(ab i1).2.2.2.2.2.2.2.2.1]
   let x':=Z4 xs i1 (q s)
   have c1:∀ j:Fin N,j≠i0->j≠i1->sE (x' j) (d x' j)=sE (xs j) (d xs j) :=
     fun j j9 ja=>by
      have jg:x' j=xs j:=Z2 ja _ _;have hB:d x' j=d xs j:=by
        dsimp only[d];split_ifs with h
        · refine Z2 (fun he=>j9 ?_) _ _
          apply YT;have:=Ja YU he;dsimp[i0,i1] at this ⊢;omega
        ·exact Ja bJ (Z2 (fun he=>by
           have:=Ja YU he;dsimp[i1] at this;omega) _ _)
      rw[jg,hB]
   have e3:sE (xs i0) (d xs i0)+sE (xs i1) (d xs i1) ≤
      sE (x' i0) (d x' i0)+sE (x' i1) (d x' i1):=by
     have hF:Fd xs≤Fd x':=aH hsKN
     have aE:∀ y:Fin N->S2×S2,Fd y=sE (y i0) (d y i0)+sE (y i1) (d y i1) +
        ∑ j∈(Finset.univ.erase i0).erase i1,sE (y j) (d y j):=fun y=>by
      have h1:=(ZA ZI (fun j=>sE (y j) (d y j))
        (Zx i0)).symm
      have h2:=(ZA (Finset.univ.erase i0) (fun j=>sE (y j) (d y j))
        (Zz.2 ⟨h7.symm,Zx i1⟩)).symm
      dsimp only[Fd];linarith
     have d2:(∑ j∈(Finset.univ.erase i0).erase i1,sE (x' j) (d x' j)) =
        ∑ j∈(Finset.univ.erase i0).erase i1,sE (xs j) (d xs j) :=
      Zw rfl fun j hj =>c1 j (Zz.1 (Finset.mem_of_mem_erase hj)).1 (Zz.1 hj).1
     rw[aE xs,aE x',d2] at hF;linarith
   have eg:x' i0=xs i0∧d x' i0=q s :=⟨Z2 h7 _ _,by simp[d,hk,x',i0,i1]⟩
   have en:x' i1=q s∧d x' i1=d xs i1 :=
     ⟨Z3 _ _ _,by
      dsimp only[d];split_ifs with h
      ·exact Z2 (fun he=>by
          have:=Ja YU he;dsimp[i1] at this;omega) _ _
      ·exact Ja bJ (Z2 (fun he=>by
          have:=Ja YU he;dsimp[i1] at this;omega) _ _)⟩
   have hi:=(ap (x' i0) (d x' i0) (hsKN i0)).2.2.2.2.2.2.2.2.2.2.2
     (bW (ae i0) (fun t=>t) w s) (cW (ae i0) (ac i0) (fun t=>t) (fun _ => 1) w s)
     (bl s bj).1 (bl s bj).2.1
     (by simp[bW,ae,eg.1,(ab i0).1,bH])
     (by simp[bW,ae,eg.2,q,(ab i0).2.1,aI])
     (bl s bj).2.2.1 (fun t ht=>by
      rw[eg.1];have h1:=(bl s bj).2.2.2 t ht;have h2:=((ab i0).2.2.2.2.2.1 t ht).2;have h3:=am i0
      calc
        ‖_ - J (xs i0)‖≤‖_ - ae i0 t‖+‖ae i0 t-J (xs i0)‖ :=JY _ _ _
        _ ≤ 1/4+2*r₀:=by linarith
        _ ≤ 1/2:=by linarith)
   have hl:=(ap (x' i1) (d x' i1) (hsKN i1)).2.2.2.2.2.2.2.2.2.2.2
     (bW (ae i1) (fun t=>1-t) w s) (cW (ae i1) (ac i1) (fun t=>1-t) (fun _ => -1) w s)
     (bm s bk).1 (bm s bk).2.1
     (by simp[bW,ae,en.1,q,(ab i1).1])
     (by simp[bW,ae,en.2,(ab i1).2.1,bH])
     (bm s bk).2.2.1 (fun t ht=>by
      rw[en.1];have h1:=(bm s bk).2.2.2 t ht;have h2:=((ab i1).2.2.2.2.2.1 t ht).2;have h3:=am i1
      have h4:=JY
        (bW (ae i1) (fun r=>1-r) w s t) (J (xs i1)) (J (q s))
      have h5:=JY
        (bW (ae i1) (fun r=>1-r) w s t) (ae i1 t) (J (xs i1))
      rw[K2 (J (xs i1))] at h4;dsimp only[bW,ae] at *;linarith)
   dsimp only[g5,bW,cW] at hi hl ⊢;linarith
  have h0:=c0.hasDerivAt_eq_zero (ct.add cy);simp only[Kb,K9,Kl,Kk,zero_sub,aU.2 aF] at h0
  have hY:⟪a3 G (J (xs i1)) w,w⟫ = 0:=by
   dsimp only[w];rw[Jl];linarith
  have hX:w=0:=by
   by_contra hm;exact Ku (dm G (J (xs i1)) hm) hY
  exact (sub_eq_zero.1 hX).symm
 let iZ:Fin N:=⟨0,bp⟩;let iL:Fin N:=⟨N-1,by omega⟩
 have bi:ac iZ 0 = -ac iL 1:=by
  have iO:iL≠iZ:=fun h=>by have:=Ja YU h;dsimp[iZ,iL] at this;omega
  have aJ:d xs iL=bJ (xs iZ):=dif_neg (by dsimp[iL];omega)
  let w:E6 := -(ac iL 1+ac iZ 0);have aF:aX (xs iZ) w:=by
   have hM:=bf ⟨Kn,Kp⟩ (ab iL).2.2.2.2.2.2.1
     ((ab iL).2.2.1 1).hasDerivWithinAt
   have hR:=bf ⟨Kp,Kn⟩ (ab iZ).2.2.2.2.2.2.1
     ((ab iZ).2.2.1 0).hasDerivWithinAt
   rw[(ab iL).2.1,aJ,bH,fj] at hM;rw[(ab iZ).1,bH] at hR
   have iY:⟪aL (ac iL 1),(xs iZ).1⟫ = 0:=by dsimp only[ac];rw[aJ];exact hM.1
   have j0:⟪aC (ac iL 1),(xs iZ).2⟫ = 0:=by dsimp only[ac];rw[aJ];exact hM.2
   have j3:⟪aL (ac iZ 0),(xs iZ).1⟫ = 0:=hR.1;have j4:⟪aC (ac iZ 0),(xs iZ).2⟫ = 0:=hR.2
   exact⟨by simp only[w,map_add,map_neg,Ji,Jq,iY,j3,neg_zero,K5],
         by simp only[w,map_add,map_neg,Ji,Jq,j0,j4,neg_zero,K5]⟩
  obtain⟨g3,fb,bl,cr,ct⟩:=dc G (ab iL).1
   ((ab iL).2.1.trans (Ja J aJ)) (ab iL).2.2.2.1.continuousOn
   (fun t _ => ((ab iL).2.2.1 t).hasDerivWithinAt) (ab iL).2.2.2.2.1 (ab iL).2.2.2.2.2.2.1
   (φ:=fun t=>t) (φ':=fun _ => 1) JK JE
   (fun t ht=>by rw[JV ht.1];exact ht.2) (-w)
  obtain⟨h6,fe,bm,cx,cy⟩:=dc G (ab iZ).1 (ab iZ).2.1
   (ab iZ).2.2.2.1.continuousOn (fun t _ => ((ab iZ).2.2.1 t).hasDerivWithinAt)
   (ab iZ).2.2.2.2.1 (ab iZ).2.2.2.2.2.2.1
   (φ:=fun t=>1-t) (φ':=fun _ => -1)
   (fun t=>((JJ t (1:R)).sub (JK t)).congr_deriv (zero_sub 1))
   JE (fun t ht=>by rw[JV (by linarith[ht.2])];linarith[ht.1]) w
  let q (s:R):S2×S2:=a2 (J (xs iZ)+s•w);have aD:ContinuousAt (fun s=>Z4 xs iZ (q s)) 0:=by
   refine continuousAt_pi.2 fun j => ?_;by_cases hj:j=iZ
   · rw[hj];simp only[Z3]
     have h0:J (xs iZ)+(0:R)•w∈W6:=by simp[aQ]
     have dv:Continuous (fun s:R=>J (xs iZ)+s•w) :=continuous_const.add (continuous_id'.smul JE)
     exact Qt (g:=a2) (f:=fun s:R=>J (xs iZ)+s•w)
      (c7.continuousOn.continuousAt (aR.mem_nhds h0)) dv.continuousAt
   ·simp only[Z2 hj];exact JI
  have aN:∀ᶠ s in nhds (0:R),Z4 xs iZ (q s)∈KN ∧‖J (q s)-J (xs iZ)‖≤1/8∧J (xs iZ)+s•w∈W6 ∧
     |s| ≤ min g3 h6:=by
   have h1:{x:Fin N->S2×S2 | ∀ j,‖J (d x j)-J (x j)‖< r₀} ∈
      nhds xs:=by
     have ho:IsOpen {x:Fin N->S2×S2 | ∀ j,‖J (d x j)-J (x j)‖< r₀}:=by
      rw[Set.ofPred_forall];exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_norm.comp ((ay.continuous.comp (ak j)).sub
          (ay.continuous.comp (JH j)))) JE
     exact ho.mem_nhds fun j=>(bn j).trans (half_lt_self b3)
   have hD:Z4 xs iZ (q 0)=xs:=funext fun j=>by
     by_cases hj:j=iZ
     ·subst hj;simp[q,bH]
     ·simp[hj]
   have h2:∀ᶠ s in nhds (0:R),‖J (q s)-J (xs iZ)‖<1/8:=by
     have hc:ContinuousAt (fun s=>‖J (q s)-J (xs iZ)‖) 0:=by
      have:=continuousAt_pi.1 aD iZ
      simp only[Z3] at this
      exact continuous_norm.continuousAt.comp
        ((ay.continuous.continuousAt.comp this).sub JI)
     exact hc.eventually (gt_mem_nhds (by simp[q,bH]))
   have h3:∀ᶠ s in nhds (0:R),J (xs iZ)+s•w∈W6 :=
     (continuousAt_const.add (continuousAt_id.smul JI)).eventually
      (aR.mem_nhds (by simp[aQ]))
   filter_upwards[aD.eventually (hD▸h1),h2,h3,ZQ (0:R) (KB fb fe)] with s hs1 hs2 hs3 hs4
   exact⟨fun j=>Kr (hs1 j),Kr hs2,hs3,
     by simpa[ZK,YW] using hs4⟩
  have c0:IsLocalMin (fun s =>((1/2:R)*∫ t in (0:R)..1,
      ⟪a3 G ((J∘a2) (ae iL t+(s*t)•(-w)))
        (fderiv R (J∘a2) (ae iL t+(s*t)•(-w)) (ac iL t+(s*1)•(-w))),
        fderiv R (J∘a2) (ae iL t+(s*t)•(-w)) (ac iL t+(s*1)•(-w))⟫) +
     ((1/2:R)*∫ t in (0:R)..1,
      ⟪a3 G ((J∘a2) (ae iZ t+(s*(1-t))•w))
        (fderiv R (J∘a2) (ae iZ t+(s*(1-t))•w)
          (ac iZ t+(s * -1)•w)),
        fderiv R (J∘a2) (ae iZ t+(s*(1-t))•w)
          (ac iZ t+(s * -1)•w)⟫)) 0:=by
   filter_upwards[aN] with s ⟨hsKN,hqdist,hsW,hsδ⟩
   have bj : |s| ≤ g3:=hsδ.trans (KA _ _);have bk : |s| ≤ h6:=hsδ.trans (Kz _ _)
   change g5 G _ _ _ _ _ 0+g5 G _ _ _ _ _ 0 ≤ _;rw[cr,cx];dsimp only[ae,ac];rw[<-(ab
     iL).2.2.2.2.2.2.2.2.1,<-(ab iZ).2.2.2.2.2.2.2.2.1]
   let x':=Z4 xs iZ (q s)
   have c1:∀ j:Fin N,j≠iL->j≠iZ->sE (x' j) (d x' j)=sE (xs j) (d xs j) :=
     fun j jb jc=>by
      dsimp only[x'];rw[Z2 jc];have hlt:(j:ℕ)+1<N:=by
        by_contra hge;exact jb (YT (by dsimp[iL];omega))
      have hB:d x' j=d xs j:=by
        simp only[d,dif_pos hlt];exact Z2 (fun he=>by
          have:=Ja YU he;dsimp[iZ] at this;omega) _ _
      rw[hB]
   have e3:sE (xs iL) (d xs iL)+sE (xs iZ) (d xs iZ) ≤
      sE (x' iL) (d x' iL)+sE (x' iZ) (d x' iZ):=by
     have hF:Fd xs≤Fd x':=aH hsKN
     have aE:∀ y:Fin N->S2×S2,Fd y=sE (y iL) (d y iL)+sE (y iZ) (d y iZ) +
        ∑ j∈(Finset.univ.erase iL).erase iZ,sE (y j) (d y j):=fun y=>by
      have h1:=(ZA ZI (fun j=>sE (y j) (d y j))
        (Zx iL)).symm
      have h2:=(ZA (Finset.univ.erase iL) (fun j=>sE (y j) (d y j))
        (Zz.2 ⟨iO.symm,Zx iZ⟩)).symm
      dsimp only[Fd];linarith
     have d2:(∑ j∈(Finset.univ.erase iL).erase iZ,sE (x' j) (d x' j)) =
        ∑ j∈(Finset.univ.erase iL).erase iZ,sE (xs j) (d xs j) :=
      Zw rfl fun j hj =>c1 j (Zz.1 (Finset.mem_of_mem_erase hj)).1 (Zz.1 hj).1
     rw[aE xs,aE x',d2] at hF;linarith
   have ew:x' iL=xs iL∧d x' iL=bJ (q s) :=
     ⟨Z2 iO _ _,by
      have:¬ (iL:ℕ)+1<N:=by dsimp[iL];omega
      simp[d,this,x',iZ]⟩
   have eT:x' iZ=q s∧d x' iZ=d xs iZ :=
     ⟨Z3 _ _ _,by
      have iV:(iZ:ℕ)+1<N:=by dsimp[iZ];omega
      simp only[d,dif_pos iV];exact Z2 (fun he=>by
        have:=Ja YU he;dsimp[iZ] at this;omega) _ _⟩
   have hi:=(ap (x' iL) (d x' iL) (hsKN iL)).2.2.2.2.2.2.2.2.2.2.2
     (bW (ae iL) (fun t=>t) (-w) s) (cW (ae iL) (ac iL) (fun t=>t) (fun _ => 1) (-w) s)
     (bl s bj).1 (bl s bj).2.1
     (by simp[bW,ae,ew.1,(ab iL).1,bH])
     (by
      have iS : -J (xs iZ)+s•(-w) = -(J (xs iZ)+s•w):=by
        rw[Ki];abel
      simp only[bW,ae,Z0,ew.2,(ab iL).2.1,aJ,cd,Ka,iS,et hsW,q])
     (bl s bj).2.2.1 (fun t ht=>by
      rw[ew.1]
      have:=(bl s bj).2.2.2 t ht
      have:=((ab iL).2.2.2.2.2.1 t ht).2
      have:=am iL
      have h4:=JY
        ((J∘a2) (ae iL t+(s*t)•(-w))) (ae iL t) (J (xs iL))
      dsimp only[bW,ae] at *;linarith)
   have hl:=(ap (x' iZ) (d x' iZ) (hsKN iZ)).2.2.2.2.2.2.2.2.2.2.2
     (bW (ae iZ) (fun t=>1-t) w s) (cW (ae iZ) (ac iZ) (fun t=>1-t) (fun _ => -1) w s)
     (bm s bk).1 (bm s bk).2.1
     (by simp[bW,ae,eT.1,q,(ab iZ).1])
     (by simp[bW,ae,eT.2,(ab iZ).2.1,bH])
     (bm s bk).2.2.1 (fun t ht=>by
      rw[eT.1]
      have:=(bm s bk).2.2.2 t ht
      have:=((ab iZ).2.2.2.2.2.1 t ht).2
      have:=am iZ
      have hS:=JY
        ((J∘a2) (ae iZ t+(s*(1-t))•w)) (J (xs iZ)) (J (q s))
      have jf:=JY
        ((J∘a2) (ae iZ t+(s*(1-t))•w)) (ae iZ t) (J (xs iZ))
      rw[K2 (J (xs iZ)) (J (q s))] at hS;dsimp only[bW,ae] at *;linarith)
   dsimp only[g5,bW,cW] at hi hl ⊢;linarith
  have h0:=c0.hasDerivAt_eq_zero (ct.add cy)
  have hC:aZ (J (bJ (xs iZ))) (-w) = -w:=by rw[cd,fG (aQ _),map_neg,aU.2 aF]
  have h9:a3 G (J (bJ (xs iZ)))=a3 G (J (xs iZ)):=by rw[cd,eN G (aQ _)]
  simp only[Kb,K9,Kl,Kk,zero_sub,hC,h9,aU.2 aF,map_neg,Jq] at h0
  have hY:⟪a3 G (J (xs iZ)) w,w⟫ = 0:=by
   have:⟪a3 G (J (xs iZ)) w,-(ac iL 1+ac iZ 0)⟫ = 0:=by
     rw[Jr,Jj];linarith
   exact this
  have hX:w=0:=by
   by_contra hm;exact Ku (dm G (J (xs iZ)) hm) hY
  have iP:ac iL 1+ac iZ 0=0:=neg_eq_zero.1 hX;exact eq_neg_of_add_eq_zero_right iP
 exact fa G b3 e1 bt
  (fun p q h=>let P:=ap p q h
   ⟨P.1,P.2.1,P.2.2.1,P.2.2.2.1,P.2.2.2.2.1,P.2.2.2.2.2.1,P.2.2.2.2.2.2.1,
    P.2.2.2.2.2.2.2.1,P.2.2.2.2.2.2.2.2.1,P.2.2.2.2.2.2.2.2.2.1,P.2.2.2.2.2.2.2.2.2.2.2⟩)
  j2 xs am bn aH bh bi
def dk(a b c:E3):R :=a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)
lemma iG(a b c:E3):dk (-a) (-b) (-c) = -dk a b c:=by simp[dk];ring
lemma it{u a b:E3} (hu:‖u‖=1) (ha:‖a‖=1) (hb:‖b‖=1)
  (af:⟪u,a⟫ = 0) (ag:⟪u,b⟫ = 0) (hab:⟪a,b⟫ = 0):dk u a b≠0:=by
 let M:Matrix (Fin 3) (Fin 3) R:=Matrix.of ![fun j=>u j,fun j=>a j,fun j=>b j]
 have d:M.det=dk u a b:=by
  simp[M,dk,Matrix.det_fin_three];ring
 have k:M*M.transpose=1:=by
  have ae:∀ x y:E3,x 0*y 0+x 1*y 1+x 2*y 2=⟪x,y⟫:=fun x y=>by simp[Qk,YC,mul_comm]
  have hn:∀ x:E3,‖x‖=1->⟪x,x⟫ = 1:=fun x hx=>by rw[Jg,hx,QU]
  ext i j;simp only[Matrix.mul_apply,Yy,YC,Matrix.one_apply,M,Matrix.of_apply]
  have ab:⟪a,u⟫ = 0:=by rwa[Jf]
  have ad:⟪b,u⟫ = 0:=by rwa[Jf]
  have ac:⟪b,a⟫ = 0:=by rwa[Jf]
  have huu:=hn u hu;have haa:=hn a ha;have hbb:=hn b hb
  fin_cases i <;> fin_cases j <;>
   simp[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,ae,hu,ha,hb,af,ag,hab,ab,ad,ac]
 have aa:M.det^2=1:=by
  have:=Ja Matrix.det k
  rw[Yz,YA,Matrix.det_one,<-sq] at this;exact this
 rw[<-d];intro h0;rw[h0] at aa;norm_num at aa
def eB(z u v:E6):R:=dk (aL z) (aL u) (aL v)
def eG(z u v:E6):R:=dk (aC z) (aC u) (aC v)
lemma gY(a d b₂ c:E3):dk a (d+b₂) c=dk a d c+dk a b₂ c:=by
 simp only[dk,Qi];ring
lemma gZ(a b d k:E3):dk a b (d+k)=dk a b d+dk a b k:=by
 simp only[dk,Qi];ring
lemma gK(a:E3) (r:R) (b c:E3):dk a (r•b) c=r*dk a b c:=by
 simp only[dk,Qj,Je];ring
lemma gL(a b:E3) (r:R) (c:E3):dk a b (r•c)=r*dk a b c:=by
 simp only[dk,Qj,Je];ring
lemma i8(a b:E3):dk a b b=0:=by simp only[dk];ring
lemma i9(a b c:E3):dk a c b = -dk a b c:=by simp only[dk];ring
def gN(z:E6):E6 [⋀^Fin 4]→ₗ[R] R where
 toFun w :=eB z (w 0) (w 1)*eG z (w 2) (w 3)-eB z (w 0) (w 2)*eG z (w 1) (w 3) +
  eB z (w 0) (w 3)*eG z (w 1) (w 2)+eB z (w 1) (w 2)*eG z (w 0) (w 3) -
  eB z (w 1) (w 3)*eG z (w 0) (w 2)+eB z (w 2) (w 3)*eG z (w 0) (w 1)
 map_update_add' w i x y:=by
  have ad:∀ u v q,eB z (u+v) q=eB z u q+eB z v q :=fun u v q=>by simp only[eB,map_add,gY]
  have h1b:∀ q u v,eB z q (u+v)=eB z q u+eB z q v :=fun q u v=>by simp only[eB,map_add,gZ]
  have ae:∀ u v q,eG z (u+v) q=eG z u q+eG z v q :=fun u v q=>by simp only[eG,map_add,gY]
  have h2b:∀ q u v,eG z q (u+v)=eG z q u+eG z q v :=fun q u v=>by simp only[eG,map_add,gZ]
  have d:∀{a b:Fin 4},(a:ℕ)≠(b:ℕ)->a≠b:=fun h e=>h (Ja YU e)
  fin_cases i <;>
   simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Z3,Z2 (d (by omega):(0:Fin 4)≠1),
    Z2 (d (by omega):(0:Fin 4)≠2),
    Z2 (d (by omega):(0:Fin 4)≠3),
    Z2 (d (by omega):(1:Fin 4)≠0),
    Z2 (d (by omega):(1:Fin 4)≠2),
    Z2 (d (by omega):(1:Fin 4)≠3),
    Z2 (d (by omega):(2:Fin 4)≠0),
    Z2 (d (by omega):(2:Fin 4)≠1),
    Z2 (d (by omega):(2:Fin 4)≠3),
    Z2 (d (by omega):(3:Fin 4)≠0),
    Z2 (d (by omega):(3:Fin 4)≠1),
    Z2 (d (by omega):(3:Fin 4)≠2),
    ad,h1b,ae,h2b] <;> ring
 map_update_smul' w i r x:=by
  have ad:∀ u q,eB z (r•u) q=r*eB z u q :=fun u q=>by simp only[eB,map_smul,gK]
  have h1b:∀ q u,eB z q (r•u)=r*eB z q u :=fun q u=>by simp only[eB,map_smul,gL]
  have ae:∀ u q,eG z (r•u) q=r*eG z u q :=fun u q=>by simp only[eG,map_smul,gK]
  have h2b:∀ q u,eG z q (r•u)=r*eG z q u :=fun q u=>by simp only[eG,map_smul,gL]
  have d:∀{a b:Fin 4},(a:ℕ)≠(b:ℕ)->a≠b:=fun h e=>h (Ja YU e)
  fin_cases i <;>
   simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Z3,Z2 (d (by omega):(0:Fin 4)≠1),
    Z2 (d (by omega):(0:Fin 4)≠2),
    Z2 (d (by omega):(0:Fin 4)≠3),
    Z2 (d (by omega):(1:Fin 4)≠0),
    Z2 (d (by omega):(1:Fin 4)≠2),
    Z2 (d (by omega):(1:Fin 4)≠3),
    Z2 (d (by omega):(2:Fin 4)≠0),
    Z2 (d (by omega):(2:Fin 4)≠1),
    Z2 (d (by omega):(2:Fin 4)≠3),
    Z2 (d (by omega):(3:Fin 4)≠0),
    Z2 (d (by omega):(3:Fin 4)≠1),
    Z2 (d (by omega):(3:Fin 4)≠2),
    ad,h1b,ae,h2b,Je] <;> ring
 map_eq_zero_of_eq' w i j hij d:=by
  have ab:∀ u,eB z u u=0:=fun u=>i8 _ _;have ac:∀ u,eG z u u=0:=fun u=>i8 _ _
  have k:∀ u v,eB z v u = -eB z u v:=fun u v=>i9 _ _ _
  have aa:∀ u v,eG z v u = -eG z u v:=fun u v=>i9 _ _ _;fin_cases i <;> fin_cases j
  ·exact (d rfl).elim
  ·change w 0=w 1 at hij
   rw[<-hij,ab,ac,k (w 2) (w 0),k (w 3) (w 0),aa (w 2) (w 0),aa (w 3) (w 0)];ring
  ·change w 0=w 2 at hij;rw[<-hij,ab,ac,k (w 1) (w 0),aa (w 1) (w 0)];ring
  ·change w 0=w 3 at hij
   rw[<-hij,ab,ac,k (w 1) (w 0),k (w 2) (w 0),aa (w 1) (w 0),aa (w 2) (w 0)];ring
  ·change w 1=w 0 at hij
   rw[hij,ab,ac,k (w 2) (w 0),k (w 3) (w 0),aa (w 2) (w 0),aa (w 3) (w 0)];ring
  ·exact (d rfl).elim
  ·change w 1=w 2 at hij;rw[<-hij,ab,ac,k (w 3) (w 1),aa (w 3) (w 1)];ring
  ·change w 1=w 3 at hij;rw[<-hij,ab,ac,k (w 2) (w 1),aa (w 2) (w 1)];ring
  ·change w 2=w 0 at hij;rw[hij,ab,ac,k (w 1) (w 0),aa (w 1) (w 0)];ring
  ·change w 2=w 1 at hij;rw[hij,ab,ac,k (w 3) (w 1),aa (w 3) (w 1)];ring
  ·exact (d rfl).elim
  ·change w 2=w 3 at hij;rw[<-hij,ab,ac];ring
  ·change w 3=w 0 at hij
   rw[hij,ab,ac,k (w 1) (w 0),k (w 2) (w 0),aa (w 1) (w 0),aa (w 2) (w 0)];ring
  ·change w 3=w 1 at hij;rw[hij,ab,ac,k (w 2) (w 1),aa (w 2) (w 1)];ring
  ·change w 3=w 2 at hij;rw[hij,ab,ac];ring
  ·exact (d rfl).elim
lemma iH(z:E6) (w:Fin 4->E6):gN (-z) (fun i => -w i)=gN z w:=by
 change eB (-z) (-w 0) (-w 1)*eG (-z) (-w 2) (-w 3) -eB (-z) (-w 0) (-w 2)*eG (-z) (-w 1) (-w 3) +
   eB (-z) (-w 0) (-w 3)*eG (-z) (-w 1) (-w 2) +
   eB (-z) (-w 1) (-w 2)*eG (-z) (-w 0) (-w 3) -
   eB (-z) (-w 1) (-w 3)*eG (-z) (-w 0) (-w 2) +
   eB (-z) (-w 2) (-w 3)*eG (-z) (-w 0) (-w 1) = _
 change eB (-z) (-w 0) (-w 1)*eG (-z) (-w 2) (-w 3) -eB (-z) (-w 0) (-w 2)*eG (-z) (-w 1) (-w 3) +
   eB (-z) (-w 0) (-w 3)*eG (-z) (-w 1) (-w 2) +
   eB (-z) (-w 1) (-w 2)*eG (-z) (-w 0) (-w 3) -
   eB (-z) (-w 1) (-w 3)*eG (-z) (-w 0) (-w 2) +
   eB (-z) (-w 2) (-w 3)*eG (-z) (-w 0) (-w 1) =
  eB z (w 0) (w 1)*eG z (w 2) (w 3) -eB z (w 0) (w 2)*eG z (w 1) (w 3) +
   eB z (w 0) (w 3)*eG z (w 1) (w 2) +
   eB z (w 1) (w 2)*eG z (w 0) (w 3) -
   eB z (w 1) (w 3)*eG z (w 0) (w 2) +
   eB z (w 2) (w 3)*eG z (w 0) (w 1)
 simp only[eB,eG,map_neg,iG];ring
lemma gU{z:R->E6} {w:Fin 4->R->E6} {s:Set R} (hz:KM z s) (hw:∀ i,KM (w i) s) :
  KM (fun t=>gN (z t) (fun i=>w i t)) s:=by
 have hd:∀{a b c:R->E3},KM a s->KM b s->KM c s →
   KM (fun t=>dk (a t) (b t) (c t)) s:=fun ha hb hc=>by
  have d:∀{f:R->E3} (i:Fin 3),KM f s->KM (fun t=>f t i) s :=
   fun i hf=>(PiLp.continuous_apply 2 _ i).comp_continuousOn hf
  exact ((d 0 ha).mul (((d 1 hb).mul (d 2 hc)).sub ((d 2 hb).mul (d 1 hc)))).sub
   ((d 1 ha).mul (((d 0 hb).mul (d 2 hc)).sub ((d 2 hb).mul (d 0 hc)))) |>.add
   ((d 2 ha).mul (((d 0 hb).mul (d 1 hc)).sub ((d 1 hb).mul (d 0 hc))))
 have k:∀ i j,KM (fun t=>eB (z t) (w i t) (w j t)) s:=fun i j =>
  hd (aL.continuous.comp_continuousOn hz) (aL.continuous.comp_continuousOn (hw i))
   (aL.continuous.comp_continuousOn (hw j))
 have aa:∀ i j,KM (fun t=>eG (z t) (w i t) (w j t)) s:=fun i j =>
  hd (aC.continuous.comp_continuousOn hz) (aC.continuous.comp_continuousOn (hw i))
   (aC.continuous.comp_continuousOn (hw j))
 exact (((((k 0 1).mul (aa 2 3)).sub ((k 0 2).mul (aa 1 3))).add
  ((k 0 3).mul (aa 1 2))).add ((k 1 2).mul (aa 0 3))).sub
  ((k 1 3).mul (aa 0 2)) |>.add ((k 2 3).mul (aa 0 1))
def b5(p:S2×S2):Submodule R E6 where
 carrier:={ξ | aX p ξ}
 zero_mem':=⟨by simp,by simp⟩
 add_mem' ha hb :=⟨by simp[map_add,inner_add_left,ha.1,hb.1],
   by simp[map_add,inner_add_left,ha.2,hb.2]⟩
 smul_mem' r _ ha :=⟨by simp[map_smul,inner_smul_left,ha.1],
   by simp[map_smul,inner_smul_left,ha.2]⟩
lemma gB(p:S2×S2) (k a₂ d b₂:E3) : gN (J p) ![e8 k,e8 a₂,dV d,dV b₂] =
   dk (p.1:E3) k a₂*dk (p.2:E3) d b₂:=by
 have aa:∀ u v,dk u 0 v=0∧dk u v 0=0 :=fun u v=>⟨by simp[dk],by simp[dk]⟩
 change eB _ _ _ * _ - _ + _ + _ - _ + _ = _
 have hv2:(![e8 k,e8 a₂,dV d,dV b₂]:Fin 4->E6) 2=dV d:=rfl
 have ab:(![e8 k,e8 a₂,dV d,dV b₂]:Fin 4->E6) 3=dV b₂:=rfl
 simp only[eB,eG,J,bs,bu,Fin.isValue,Yw,Yx,hv2,ab,eo,es,ep,er,(aa _ _).1,(aa _ _).2,K8,K5,Kl]
lemma gf{T:Type} [AddCommGroup T][Module R T]
  (d:AlternatingMap R T R (Fin 4)) (b:Qe (Fin 4) R T) (L:T →ₗ[R] T) :
  d (fun i=>L (b i))=Yv L*d b:=by
 let M:Matrix (Fin 4) (Fin 4) R:=Yq b b L
 have heq:(fun i=>L (b i))=fun i=>∑ j,M j i•b j :=funext fun i=>by simp[M,Ys]
 change d.toMultilinearMap (fun i=>L (b i)) = _;rw[heq,Zt];simp_rw[Zu]
 rw[<-Yr b L,show Yq b b L=M from rfl,Matrix.det_apply',Finset.sum_mul]
 let im:Finset (Fin 4->Fin 4) :=Finset.univ.image (fun σ:Equiv.Perm (Fin 4)=>(σ:Fin 4->Fin 4))
 have ac:Finset.sum ZI (fun f:Fin 4->Fin 4 =>(∏ k,M (f k) k)•d.toMultilinearMap (fun k=>b (f k))) =
   Finset.sum im (fun f=>(∏ k,M (f k) k)•d.toMultilinearMap (fun k=>b (f k))):=by
  symm;refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
  have ab:¬ Injective f:=fun hi=>hf (Finset.mem_image.2
   ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi),Zx _,rfl⟩)
  simp only[Injective,not_forall] at ab;obtain⟨i,j,hij,ad⟩:=ab
  have h0:d (fun k=>b (f k))=0:=d.map_eq_zero_of_eq _ (by simp[hij]) ad
  change (∏ k,M (f k) k)•d (fun k=>b (f k))=0;rw[h0,smul_zero]
 change Finset.sum ZI (fun f:Fin 4->Fin 4 =>
  (∏ k,M (f k) k)•d.toMultilinearMap (fun k=>b (f k))) = _
 rw[ac,Finset.sum_image (fun _ _ _ _ h=>Equiv.ext (Jb h))];refine Zw rfl fun σ _ => ?_
 change (∏ i,M (σ i) i)•d (b∘σ)=(((Equiv.Perm.sign σ:ℤ):R) * ∏ i,M (σ i) i)*d b
 rw[d.map_perm b σ,Je,Units.smul_def,zsmul_eq_mul];ring
lemma gm{T:Type} [AddCommGroup T][Module R T]
  (wt:AlternatingMap R T R (Fin 4)) (b:Qe (Fin 4) R T) (hb:wt b≠0)
  {w:Fin 4->T} (ab:LinearIndependent R w):wt w≠0:=by
 let L:T →ₗ[R] T:=b.constr R w;have k:wt w=Yv L*wt b:=by
  simpa only [show (fun i=>L (b i))=w from funext (b.constr_basis R w)] using
   gf wt b L
 rw[k];refine mul_ne_zero ?_ hb;have d:Injective L:=fun x y ac=>by
  have h0:L (x-y)=0:=by rw[map_sub,ac,Kk]
  rw[<-b.sum_repr (x-y),map_sum] at h0
  have h0':∑ i:Fin 4,b.repr (x-y) i•w i=0:=by simpa only [L,map_smul,b.constr_basis] using h0
  have hc:=Qp.1 ab (fun i=>b.repr (x-y) i) h0'
  exact sub_eq_zero.1 (by rw[<-b.sum_repr (x-y)];exact ZB fun i _ => by rw[hc i,Kf])
 have:FiniteDimensional R T:=Module.Finite.of_basis b
 let Le:T ≃ₗ[R] T:=LinearEquiv.ofBijective L ⟨d,LinearMap.injective_iff_surjective.1 d⟩
 have h1:Yv (Le.symm.toLinearMap.comp L)=1:=by
  rw[show Le.symm.toLinearMap.comp L=LinearMap.id from LinearMap.ext Le.left_inv,LinearMap.det_id]
 rw[LinearMap.det_comp] at h1;exact right_ne_zero_of_mul_eq_one h1
lemma fU(u:S2) : ∃ d a₂:E3,‖d‖=1∧‖a₂‖=1∧⟪(u:E3),d⟫ = 0∧⟪(u:E3),a₂⟫ = 0∧⟪d,a₂⟫ = 0 ∧
   ∀ y:E3,⟪y,(u:E3)⟫ = 0->y=⟪d,y⟫ • d+⟪a₂,y⟫ • a₂:=by
 let K:Submodule R E3:=(R ∙ (u:E3))ᗮ;have aE:Qg R K=2:=by
  have h1:Qg R (R ∙ (u:E3))+Qg R K=Qg R E3 :=Submodule.finrank_add_finrank_orthogonal (R ∙ (u:E3))
  have h2:Qg R (R ∙ (u:E3))=1:=finrank_span_singleton (d7 u)
  have h3:Qg R E3=3:=by simp[finrank_euclideanSpace]
  omega
 let e:=stdOrthonormalBasis R K;let i0:Fin (Qg R K):=⟨0,by omega⟩
 let i1:Fin (Qg R K):=⟨1,by omega⟩
 have an:i0≠i1:=fun h=>by have:=Ja YU h;simp[i0,i1] at this
 let d:E3:=e i0;let a₂:E3:=e i1;have al:‖d‖=1:=e.orthonormal.1 i0
 have am:‖a₂‖=1:=e.orthonormal.1 i1
 have aa:⟪(u:E3),d⟫ = 0:=Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e i0).2
 have ab:⟪(u:E3),a₂⟫ = 0:=Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e i1).2
 have k:⟪d,a₂⟫ = 0:=e.orthonormal.2 an;refine⟨d,a₂,al,am,aa,ab,k,fun y hyu => ?_⟩
 have hu:‖(u:E3)‖=1:=eH u;have af:Orthonormal R ![(u:E3),d,a₂]:=by
  refine⟨fun i=>by fin_cases i <;> assumption,fun i j hij => ?_⟩
  have ac:⟪d,(u:E3)⟫ = 0:=by rwa[Jf]
  have ae:⟪a₂,(u:E3)⟫ = 0:=by rwa[Jf]
  have ad:⟪a₂,d⟫ = 0:=by rwa[Jf]
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
   simp[aa,ab,k,ac,ae,ad]
 have ag : ⊤ ≤ Ym R (Set.range ![(u:E3),d,a₂]) :=(Yk
   (by rw[finrank_span_eq_card af.linearIndependent];simp[E3])).ge
 let bm:Qe (Fin 3) R E3:=Module.Basis.mk af.linearIndependent ag
 let b3:OrthonormalBasis (Fin 3) R E3:=bm.toOrthonormalBasis (by rwa[Module.Basis.coe_mk])
 have hr:=(b3.sum_repr' y).symm;rw[YC] at hr;have ao:⟪(u:E3),y⟫ = 0:=by rwa[Jf]
 simpa[b3,bm,Module.Basis.coe_toOrthonormalBasis,Module.Basis.mk_apply,ao] using hr
lemma fV(p:S2×S2) : ∃ b:Qe (Fin 4) R (b5 p),gN (J p) (fun i=>(b i:E6))≠0:=by
 let Tp:=b5 p;obtain⟨d,a₂,ah,ak,ad,ae,ab,an⟩:=fU p.1;obtain⟨k,b₂,al,am,af,ag,ac,ao⟩:=fU p.2
 let aa:Fin 4->Tp :=
  ![⟨e8 d,⟨by rw[eo,Jf];exact ad,by rw[er,Jo]⟩⟩,⟨e8 a₂,⟨by rw[eo,Jf];exact ae,by rw[er,Jo]⟩⟩,
   ⟨dV k,⟨by rw[ep,Jo],by rw[es,Jf];exact af⟩⟩,
   ⟨dV b₂,⟨by rw[ep,Jo],by rw[es,Jf];exact ag⟩⟩]
 have aE:LinearIndependent R aa:=by
  rw[Qp];intro c hc;have hc':∑ i:Fin 4,c i•(aa i:E6)=0:=by simpa using Ja QD hc
  rw[Fin.sum_univ_four] at hc';have hf:=Ja aL hc';have hs:=Ja aC hc'
  simp only[aa,Yw,Yx,Matrix.cons_val,map_add,map_smul,map_zero,show aL (e8 d)=d from eo _,
   show aL (e8 a₂)=a₂ from eo _,
   show aL (dV k)=0 from ep _,
   show aL (dV b₂)=0 from ep _,
   show aC (e8 d)=0 from er _,
   show aC (e8 a₂)=0 from er _,
   show aC (dV k)=k from es _,
   show aC (dV b₂)=b₂ from es _,smul_zero,K5,K7] at hf hs
  intro i;fin_cases i
  ·have:=Ja (fun y=>⟪d,y⟫) hf
   simpa[inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,ah,ab] using this
  ·have:=Ja (fun y=>⟪a₂,y⟫) hf
   rw[Jj,Jn,Jn,Jp,Jg,ak,QU,show ⟪a₂,d⟫ = 0 by rwa[Jf]] at this
   change c 1=0;linarith
  ·have:=Ja (fun y=>⟪k,y⟫) hs
   simpa[inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,al,ac] using this
  ·have:=Ja (fun y=>⟪b₂,y⟫) hs
   rw[Jj,Jn,Jn,Jp,Jg,am,QU,show ⟪b₂,k⟫ = 0 by rwa[Jf]] at this
   change c 3=0;linarith
 have ap : ⊤ ≤ Ym R (Set.range aa):=by
  intro ⟨ξ,hξ⟩ _;have h1:=an (aL ξ) hξ.1;have h2:=ao (aC ξ) hξ.2
  have hξeq:(⟨ξ,hξ⟩:Tp)=⟪d,aL ξ⟫ • aa 0+⟪a₂,aL ξ⟫ • aa 1 +
    ⟪k,aC ξ⟫ • aa 2+⟪b₂,aC ξ⟫ • aa 3:=by
   apply QC;change ξ=⟪d,aL ξ⟫ • e8 d+⟪a₂,aL ξ⟫ • e8 a₂ +⟪k,aC ξ⟫ • dV k+⟪b₂,aC ξ⟫ • dV b₂
   conv_lhs=>rw[<-ib ξ,gI,h1,h2]
   simp only[map_add,map_smul];abel
  rw[hξeq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
   exact Yi _ _ (Yj (Set.mem_range_self _))
 refine⟨Module.Basis.mk aE ap,?_⟩
 have aD:gN (J p) (fun i=>(aa i:E6)) =
   dk (p.1:E3) d a₂*dk (p.2:E3) k b₂:=by
  refine Eq.trans (Ja (gN (J p)) (funext fun i => ?_))
   (gB p d a₂ k b₂)
  fin_cases i <;> rfl
 simp only[Module.Basis.mk_apply];rw[aD]
 exact mul_ne_zero (it (eH p.1) ah ak ad ae ab)
  (it (eH p.2) al am af ag ac)
lemma gC(d:Matrix (Fin 3) (Fin 3) R) (k:d.transpose*d=1)
  (hpos:0<d.det):∃ c:Fin 3->R,c≠0∧d.mulVec c=c:=by
 have aa:d.det=1:=by
  have ae:d.det^2=1:=by
   have:=Ja Matrix.det k
   rw[Yz,YA,Matrix.det_one,<-sq] at this;exact this
  rcases sq_eq_one_iff.1 ae with h | h
  ·exact h
  ·linarith
 have h0:(d-1).det=0:=by
  have ab:d.transpose*(1-d)=(d-1).transpose:=by
   rw[Matrix.mul_sub,Matrix.mul_one,k,Matrix.transpose_sub,Matrix.transpose_one]
  have hd:=Ja Matrix.det ab;have ad:(1-d:Matrix (Fin 3) (Fin 3) R)=(-1:R)•(d-1):=by ext;simp
  rw[YA,Yz,YA,aa,Kb,ad,Matrix.det_smul,Fintype.card_fin] at hd;norm_num at hd;linarith
 obtain⟨c,hc,ac⟩:=Matrix.exists_mulVec_eq_zero_iff.2 h0;refine⟨c,hc,?_⟩
 rw[Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at ac;exact ac
lemma i4{f:R->R} (ab:KM f (Icc 0 1)) (d:∀ t∈Icc (0:R) 1,f t≠0):0< f 0*f 1:=by
 by_contra k;push Not at k;have ac:(0:R)∈Icc 0 1:=⟨Kp,Kn⟩;have aa:(1:R)∈Icc 0 1:=⟨Kn,Kp⟩
 rcases lt_or_gt_of_ne (d 0 ac) with hn | hp
 ·obtain⟨t,ht,h0⟩:=intermediate_value_Icc Kn ab
   ⟨hn.le,(lt_of_le_of_ne (nonneg_of_mul_nonpos_right k hn) (d 1 aa).symm).le⟩
  exact d t ht h0
 ·obtain⟨t,ht,h0⟩:=intermediate_value_Icc' Kn ab
   ⟨(lt_of_le_of_ne (nonpos_of_mul_nonpos_right k hp) (d 1 aa)).le,hp.le⟩
  exact d t ht h0
lemma gD(G:QK a9 (bb×bb)) {z0 zt:E6} {d pt:S2×S2} {f:E6->E6} (ac:∀ u v,f (u+v)=f u+f v)
  (k:∀(r:R) u,f (r•u)=r•f u)
  (ab:∀{v₀},aX d v₀->aX pt (f v₀))
  (ad:∀{u v},aX d u->aX d v->⟪a3 G zt (f u),f v⟫ = ⟪a3 G z0 u,v⟫)
  (eT:Qe (Fin 4) R (b5 d)) :
  LinearIndependent R (fun i:Fin 4=>(⟨f (eT i:E6),ab (eT i).2⟩:b5 pt)) :=
 Qp.2 fun c hc=>by
  let u:b5 d:=∑ i,c i•eT i;have ak:(u:E6)=∑ i,c i•(eT i:E6):=by simp only[u,Qo,Yg]
  have ae:∀ s:Finset (Fin 4),
    f (∑ i∈s,c i•(eT i:E6))=∑ i∈s,c i•f (eT i:E6) :=
   Finset.cons_induction (by simpa using k 0 0) fun _ _ _ ih=>by
    rw[Finset.sum_cons,Finset.sum_cons,ac,k,ih]
  have af:f (u:E6)=0:=by
   rw[ak,ae]
   simpa only [Qo,Yg,Yh]
    using Ja QD hc
  have hm:=ad u.2 u.2;rw[af,map_zero,Jo] at hm;have ah:u=0:=by
   by_contra ag;exact Ku (dm G z0 (fun h=>ag (QC h))) hm.symm
  exact Qp.1 eT.linearIndependent c ah
lemma gE{d pt:S2×S2} {f:E6->E6} (om:AlternatingMap R E6 R (Fin 4)) (bt:Qe (Fin 4) R (b5 pt))
  (ac:om (fun i=>(bt i:E6))≠0)
  (k:∀{v₀},aX d v₀->aX pt (f v₀))
  (eT:Qe (Fin 4) R (b5 d))
  (ad:LinearIndependent R (fun i:Fin 4=>(⟨f (eT i:E6),k (eT i).2⟩:b5 pt))) :
  om (fun i=>f (eT i:E6))≠0 :=
 gm (om.compLinearMap (b5 pt).subtype) bt ac ad
lemma gF(G:QK a9 (bb×bb)) {γ:R->E6} {pt:E6->R->E6} (ap:γ 1 = -γ 0) (aD:KM γ (Icc 0 1))
  (aE:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (ad:∀ v₀,pt v₀ 0=v₀)
  (ab:∀ v₀,KM (pt v₀) (Icc 0 1))
  (af:∀ u v,∀ t∈Icc (0:R) 1,pt (u+v) t=pt u t+pt v t)
  (ac:∀(r:R) u,∀ t∈Icc (0:R) 1,pt (r•u) t=r•pt u t)
  (k:∀{v₀},aX (a2 (γ 0)) v₀->∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (pt v₀ t))
  (ag:∀{u v},aX (a2 (γ 0)) u->aX (a2 (γ 0)) v →
   ∀ t∈Icc (0:R) 1,⟪a3 G (γ t) (pt u t),pt v t⟫ = ⟪a3 G (γ 0) u,v⟫)
  (eT:Qe (Fin 4) R (b5 (a2 (γ 0))))
  (Q:b5 (a2 (γ 0)) →ₗ[R] b5 (a2 (γ 0)))
  (aI:∀ u:b5 (a2 (γ 0)),(Q u:E6) = -pt (u:E6) 1) :
  0<Yv Q:=by
 let aH:=a2 (γ 0);let Tp:Submodule R E6:=b5 aH;have ak:(0:R)∈Icc 0 1:=⟨Kp,Kn⟩
 let d (t:R):R:=gN (γ t) (fun i=>pt (eT i:E6) t);have am:KM d (Icc 0 1):=gU aD fun i=>ab (eT i:E6)
 have aa:∀ t∈Icc (0:R) 1,d t≠0:=fun t ht=>by
  obtain⟨bt,an⟩:=fV (a2 (γ t));rw[aB (aE t ht)] at an
  exact gE (gN (γ t)) bt an (fun hv=>k hv t ht) eT
   (gD G (fun u v=>af u v t ht) (fun r u=>ac r u t ht)
    (fun hv=>k hv t ht) (fun hu hv=>ag hu hv t ht) eT)
 have al:0<d 0*d 1:=i4 am aa;have aF:d 0=gN (γ 0) (fun i=>(eT i:E6)):=by simp only[d,ad]
 have ao:d 1=gN (γ 0) (fun i=>(Q (eT i):E6)):=by
  have h:=iH (γ 0) (fun i => -pt (eT i:E6) 1);simp only[<-ap,Km] at h;simpa only [d,aI] using h
 have aG:d 1=Yv Q*d 0:=by
  rw[ao,aF];exact gf ((gN (γ 0)).compLinearMap Tp.subtype) eT Q
 rw[aG] at al;nlinarith[sq_pos_of_ne_zero (aa 0 ak)]
lemma gG(A:E6→L[R]E6) (bi:∀ a b,⟪A a,b⟫ = ⟪a,A b⟫)
  (bh:∀{a:E6},a≠0->0<⟪A a,a⟫) {ap:S2×S2} (eT:Qe (Fin 4) R (b5 ap))
  (ac:b5 ap) (ah:0<⟪A (ac:E6),(ac:E6)⟫) :
  ∃ fb:Fin 4->b5 ap,
   fb 0=(√⟪A (ac:E6),(ac:E6)⟫)⁻¹ • ac ∧
   ∀ i j:Fin 4,⟪A (fb i:E6),(fb j:E6)⟫ = if i=j then 1 else 0:=by
 let Tp:Submodule R E6:=b5 ap;let ab:Tp:=(√⟪A (ac:E6),(ac:E6)⟫)⁻¹ • ac
 have ag:⟪A (ab:E6),(ab:E6)⟫ = 1:=by
  simp only[ab,Yg,map_smul,Jm,Jn,Jc,Jd]
  have h1:(√⟪A (ac:E6),(ac:E6)⟫)^2=⟪A (ac:E6),(ac:E6)⟫ :=YX ah.le
  have h2:√⟪A (ac:E6),(ac:E6)⟫ ≠ 0:=Ku (YY.2 ah)
  field_simp;linarith
 let ℓ : Tp →ₗ[R] R :=
  {
   toFun u:=⟪A (u:E6),(ab:E6)⟫
   map_add' u v:=by simp[map_add,inner_add_left]
   map_smul' r u:=by simp[map_smul,inner_smul_left] }
 let W3:Submodule R Tp:=LinearMap.ker ℓ;have aH:Qg R W3=3:=by
  have h4:Qg R Tp=4:=by rw[Qh eT];simp
  have h1:Qg R (LinearMap.range ℓ)=1:=by
   have bt:LinearMap.range ℓ = ⊤:=eq_top_iff.2 fun r _ =>
    ⟨r•ab,by simp only[ℓ,map_smul,Je,LinearMap.coe_mk,AddHom.coe_mk,ag,Ka]⟩
   rw[bt,finrank_top,Module.finrank_self]
  have hrn:=LinearMap.finrank_range_add_finrank_ker ℓ;dsimp only[W3];omega
 let g3:Qe (Fin 3) R W3:=Module.finBasisOfFinrankEq R W3 aH;let ip (x y:Tp):R:=⟪A (x:E6),(y:E6)⟫
 have d:∀ x y,ip x y=ip y x:=fun x y=>by
  dsimp only[ip];rw[bi,Jf]
 have k:∀(r:R) x y,ip (r•x) y=r*ip x y:=fun r x y=>by
  dsimp only[ip];rw[Yg,map_smul,Jm,Jc,Jd]
 have ae:∀ x y z,ip (x-y) z=ip x z-ip y z:=fun x y z=>by
  dsimp only[ip];rw[Submodule.coe_sub,map_sub,Jk]
 have aF:∀{x:Tp},x≠0->0< ip x x:=fun {x} hx =>
  bh fun h=>hx (QC h)
 let am (x:Tp):Tp:=(√(ip x x))⁻¹ • x
 have aG:∀{x:Tp},x≠0->ip (am x) (am x)=1:=fun {x} hx=>by
  have hp:=aF hx;have hs:∀ r (a b:Tp),ip a (r•b)=r*ip a b:=fun r a b=>by rw[d,k,d]
  dsimp only[am];rw[k,hs];have h1:=YX hp.le;have h2:√(ip x x)≠0:=Ku (YY.2 hp)
  field_simp[h2];linarith
 have al:LinearIndependent R (fun j:Fin 3=>(g3 j:Tp)) :=
  g3.linearIndependent.map' W3.subtype (Submodule.ker_subtype W3)
 have aI:(g3 0:Tp)≠0:=al.ne_zero 0;let f₁:Tp:=am (g3 0:Tp);have aE:ip f₁ f₁=1:=aG aI
 let w₂:Tp:=(g3 1:Tp)-ip (g3 1) f₁•f₁;have aJ:w₂≠0:=fun h=>by
  have bp:(-ip (g3 1) f₁*(√(ip (g3 0) (g3 0)))⁻¹)•(g3 0:Tp) +
    (1:R)•(g3 1:Tp)+(0:R)•(g3 2:Tp)=0:=by
   have:(g3 1:Tp)+(-ip (g3 1) f₁)•f₁=0:=by simpa[w₂,sub_eq_add_neg] using h
   simp only[f₁,am,Kj] at this;rw[Kf,K5,Kg,Ke];exact this
  have hc:=Qp.1 al
   ![-ip (g3 1) f₁*(√(ip (g3 0) (g3 0)))⁻¹,1,0]
   (by rw[YC];simpa using bp) 1
  norm_num at hc
 let f₂:Tp:=am w₂;have bg:ip f₂ f₂=1:=aG aJ;have aD:ip f₁ f₂=0:=by
  have:ip w₂ f₁=0:=by rw[ae,k,aE];ring
  rw[d,k,this,K8]
 let ak:Tp:=(g3 2:Tp)-ip (g3 2) f₁•f₁-ip (g3 2) f₂•f₂;have aN:ak≠0:=fun h=>by
  have hmem:(g3 2:Tp)∈Ym R {(g3 0:Tp),(g3 1:Tp)}:=by
   have b3:f₁∈Ym R {(g3 0:Tp),(g3 1:Tp)} :=
    Yi _ _ (Yj (by simp))
   have bm:f₂∈Ym R {(g3 0:Tp),(g3 1:Tp)} :=
    Yi _ _ (Submodule.sub_mem _ (Yj (by
      simp))
     (Yi _ _ b3))
   have heq:(g3 2:Tp)=ip (g3 2) f₁•f₁+ip (g3 2) f₂•f₂:=by
    have:=sub_eq_zero.1 h
    calc
     (g3 2:Tp)=(g3 2:Tp)-ip (g3 2) f₁•f₁+ip (g3 2) f₁•f₁:=by abel
     _ = ip (g3 2) f₁•f₁+ip (g3 2) f₂•f₂:=by rw[this];abel
   rw[heq];exact Submodule.add_mem _ (Yi _ _ b3)
    (Yi _ _ bm)
  rw[Submodule.mem_span_pair] at hmem;obtain⟨a,b,hab⟩:=hmem
  have hc:=Qp.1 al ![a,b,-1]
   (by
     rw[YC];simp only[Yw,Yx,Matrix.cons_val,neg_one_smul];rw[<-hab];abel) 2
  change (-1:R)=0 at hc;norm_num at hc
 let af:Tp:=am ak;have bn:ip af af=1:=aG aN;have bk:ip f₁ af=0:=by
  have:ip ak f₁=0:=by
   dsimp only[ak];rw[ae,ae,k,aE,k,d f₂ f₁,aD];ring
  rw[d,k,this,K8]
 have bl:ip f₂ af=0:=by
  have:ip ak f₂=0:=by
   dsimp only[ak];rw[ae,ae,k,aD,k,bg];ring
  rw[d,k,this,K8]
 have bj:f₁∈W3∧f₂∈W3∧af∈W3:=by
  have h1:f₁∈W3:=W3.smul_mem _ (g3 0).2
  have h2:f₂∈W3:=W3.smul_mem _ (W3.sub_mem (g3 1).2 (W3.smul_mem _ h1))
  exact⟨h1,h2,W3.smul_mem _ (W3.sub_mem (W3.sub_mem (g3 2).2 (W3.smul_mem _ h1))
   (W3.smul_mem _ h2))⟩
 let fb:Fin 4->Tp := ![ab,f₁,f₂,af]
 have ao:∀ i j:Fin 4,ip (fb i) (fb j)=if i=j then 1 else 0:=fun i j=>by
  have c2:ip f₁ ab=0:=bj.1;have cc:ip f₂ ab=0:=bj.2.1;have cr:ip af ab=0:=bj.2.2
  have ct:ip ab f₁=0:=by rwa[d]
  have cx:ip ab f₂=0:=by rwa[d]
  have d1:ip ab af=0:=by rwa[d]
  have cy:ip f₂ f₁=0:=by rwa[d]
  have d2:ip af f₁=0:=by rwa[d]
  have dv:ip af f₂=0:=by rwa[d]
  have c1:ip ab ab=1:=ag
  fin_cases i <;> fin_cases j <;>
   simp[fb,c1,aE,bg,bn,c2,cc,cr,ct,cx,d1,aD,bk,bl,cy,d2,dv]
 have bo:∀(c:Fin 4->R) (j:Fin 4),ip (∑ i,c i•fb i) (fb j)=c j:=fun c j=>by
  have:ip (∑ i,c i•fb i) (fb j)=∑ i,c i*ip (fb i) (fb j):=by
   simp only[ip,Submodule.coe_sum,Yg,map_sum,map_smul,sum_inner,Jm,Jc,Jd]
  simp[this,ao]
 exact⟨fb,rfl,ao⟩
lemma g2(A:E6→L[R]E6) {aa:S2×S2} (B4:Qe (Fin 4) R (b5 aa)) {k:Fin 4->b5 aa} {ag:b5 aa}
  (ac:∀ i,B4 i=k i) (af:k 0=ag)
  (ab:∀ i j:Fin 4,⟪A (k i:E6),(k j:E6)⟫ = if i=j then 1 else 0)
  (d:∀(u:b5 aa) (i:Fin 4),B4.repr u i=⟪A (u:E6),(k i:E6)⟫)
  (Q:b5 aa →ₗ[R] b5 aa) (ae:Q ag=ag)
  (ad:∀ u v:b5 aa,⟪A (Q u:E6),(Q v:E6)⟫ = ⟪A (u:E6),(v:E6)⟫) :
  ((Matrix.of fun a b:Fin 3=>⟪A (Q (k b.succ):E6),(k a.succ:E6)⟫).transpose *
   (Matrix.of fun a b:Fin 3=>⟪A (Q (k b.succ):E6),(k a.succ:E6)⟫)=1 ∧
  (Matrix.of fun a b:Fin 3=>⟪A (Q (k b.succ):E6),(k a.succ:E6)⟫).det =Yv Q) ∧
  (∀ b:Fin 3,Q (k b.succ)=∑ a:Fin 3,
   ⟪A (Q (k b.succ):E6),(k a.succ:E6)⟫ • k a.succ):=by
 let Tp:Submodule R E6:=b5 aa;let ip (u v:Tp):R:=⟪A (u:E6),(v:E6)⟫
 let rR:Matrix (Fin 3) (Fin 3) R:=Matrix.of fun a b=>ip (Q (k b.succ)) (k a.succ)
 have hQ_exp:∀ b:Fin 3,Q (k b.succ)=∑ a:Fin 3,rR a b•k a.succ:=fun b=>by
  have h:=(B4.sum_repr (Q (k b.succ))).symm;rw[YB] at h;have h0:B4.repr (Q (k b.succ)) 0=0:=by
   rw[d,af];rw[<-ae];rw[ad,<-af];exact ab b.succ 0
  simp only[ac,h0,Kf,K7] at h;rw[h];exact Zw rfl fun a _ => by rw[d];rfl
 have ah:rR.transpose*rR=1:=by
  ext a b;simp only[Matrix.mul_apply,Yy,Matrix.one_apply]
  have h1:ip (Q (k a.succ)) (Q (k b.succ))=if a=b then 1 else 0:=by
   dsimp only[ip];rw[ad];simpa[ip,YN] using ab a.succ b.succ
  rw[<-h1,hQ_exp a,hQ_exp b]
  simp only[ip,Submodule.coe_sum,Yg,map_sum,map_smul,sum_inner,inner_sum,Jm,Jn,Jc,Jd]
  have hij:∀ i j:Fin 3,⟪A (k i.succ:E6),(k j.succ:E6)⟫ =
    if i=j then 1 else 0:=fun i j=>by
   simpa only [ip,YN] using ab i.succ j.succ
  simp only[hij,mul_ite,Ka,K8,Finset.sum_ite_eq',Zx,↓reduceIte];exact Zw rfl fun i _ => Kc _ _
 have al:rR.det=Yv Q:=by
  rw[<-Yr B4 Q];let M4:=Yq B4 B4 Q;have ap:∀ j:Fin 4,M4 0 j=if j=0 then 1 else 0:=fun j=>by
   rw[show M4 0 j=B4.repr (Q (B4 j)) 0 from Ys B4 B4 Q 0 j,ac,d];rw[af,<-ae,ad,<-af]
   simpa only [ip,eq_comm] using ab j 0
  have an:M4.submatrix Fin.succ Fin.succ=rR:=by
   ext a b;change M4 a.succ b.succ=ip (Q (k b.succ)) (k a.succ)
   rw[show M4 a.succ b.succ=B4.repr (Q (B4 b.succ)) a.succ from Ys B4 B4 Q a.succ b.succ,ac,d]
  have ak:=Matrix.det_succ_row_zero M4;rw[YB] at ak
  simp only[ap,↓reduceIte,YK,J0,Kb,YM,K8,K9,ZE,K5,Fin.succAbove_zero,an] at ak;exact ak.symm
 exact⟨⟨ah,al⟩,hQ_exp⟩
lemma gn(A:E6→L[R]E6) {d:S2×S2} {k:b5 d} (ab:0<⟪A (k:E6),(k:E6)⟫) {fb:Fin 4->b5 d}
  (al:fb 0=(√⟪A (k:E6),(k:E6)⟫)⁻¹ • k)
  (af:∀ i j:Fin 4,⟪A (fb i:E6),(fb j:E6)⟫ = if i=j then 1 else 0)
  (ae:∀(c:Fin 4->R) (j:Fin 4),⟪A ((∑ i,c i•fb i:b5 d):E6),(fb j:E6)⟫ = c j)
  (Q:b5 d →ₗ[R] b5 d)
  (hQ_exp:∀ b:Fin 3,Q (fb b.succ)=∑ a:Fin 3,
   ⟪A (Q (fb b.succ):E6),(fb a.succ:E6)⟫ • fb a.succ)
  {c:Fin 3->R} (hc:c≠0)
  (am:(Matrix.of fun a b:Fin 3=>⟪A (Q (fb b.succ):E6),(fb a.succ:E6)⟫).mulVec c=c) :
  ∃ vT:b5 d,vT≠0∧Q vT=vT∧⟪A (vT:E6),(k:E6)⟫ = 0:=by
 let vT:b5 d:=∑ b:Fin 3,c b•fb b.succ;have ag:vT≠0:=fun h=>hc (funext fun b=>by
  have hs:=ae (YP 0 c) b.succ;have he:(∑ i:Fin 4,(YP (0:R) c:Fin 4->R) i•fb i)=vT:=by
   rw[YB];simp[vT]
  rw[he,h,Yh,map_zero,Jo] at hs;exact hs.symm)
 have ak:Q vT=vT:=by
  change Q (∑ b:Fin 3,c b•fb b.succ)=∑ a:Fin 3,c a•fb a.succ
  have ah:∀ b:Fin 3,Q (c b•fb b.succ)=∑ a:Fin 3,
    (c b*⟪A (Q (fb b.succ):E6),(fb a.succ:E6)⟫)•fb a.succ:=fun b=>by
   conv_lhs=>rw[map_smul,hQ_exp b,ZF]
   exact Zw rfl fun a _ => Kj _ _ _
  rw[map_sum,Zw rfl fun b _ => ah b,ZH];refine Zw rfl fun a _ => ?_;rw[<-Finset.sum_smul];congr 1
  have ha:=Jb am a;simp only[Matrix.mulVec,dotProduct,Matrix.of_apply] at ha
  exact (Zw rfl fun _ _ => Kc _ _).trans ha
 have ad:⟪A (vT:E6),(k:E6)⟫ = 0:=by
  have h0:⟪A (vT:E6),(fb 0:E6)⟫ = 0:=by
   simp only[vT,Qo,Yg,map_sum,map_smul,sum_inner,Jm,Jc,Jd,af,YM,↓reduceIte,K8,ZE]
  rw[al,Yg,Jn] at h0;exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Ku (YY.2 ab)))
 exact⟨vT,ag,ak,ad⟩
lemma hJ(A:E6→L[R]E6) {k:S2×S2} (eT:Qe (Fin 4) R (b5 k)) {fb:Fin 4->b5 k}
  (ad:∀ i j:Fin 4,⟪A (fb i:E6),(fb j:E6)⟫ = if i=j then 1 else 0) :
  (∀(c:Fin 4->R) (j:Fin 4),
   ⟪A ((∑ i,c i•fb i:b5 k):E6),(fb j:E6)⟫ = c j) ∧
  ∃ B4:Qe (Fin 4) R (b5 k),
   (∀ i,B4 i=fb i) ∧
   (∀(u:b5 k) (j:Fin 4),B4.repr u j=⟪A (u:E6),(fb j:E6)⟫):=by
 have:FiniteDimensional R (b5 k):=Module.Finite.of_basis eT
 have d:∀(c:Fin 4->R) (j:Fin 4),
   ⟪A ((∑ i,c i•fb i:b5 k):E6),(fb j:E6)⟫ = c j:=fun c j=>by
  simp only[Qo,Yg,map_sum,map_smul,sum_inner,Jm,Jc,Jd,ad,mul_ite,Ka,
   K8,Finset.sum_ite_eq',Zx,↓reduceIte]
 have aa:LinearIndependent R fb:=Qp.2 fun c hc j=>by
  have h:=(d c j).symm;rwa[hc,Yh,map_zero,Jo] at h
 have ac:Ym R (Set.range fb) = ⊤:=Yk (by
  rw[finrank_span_eq_card aa,Qh eT])
 refine⟨d,Module.Basis.mk aa ac.ge,fun i=>Module.Basis.mk_apply aa ac.ge i,
  fun u j => ?_⟩
 have h:=d ((Module.Basis.mk aa ac.ge).repr u) j
 have hs:(∑ i,(Module.Basis.mk aa ac.ge).repr u i•fb i)=u:=by
  simpa using (Module.Basis.mk aa ac.ge).sum_repr u
 rw[hs] at h;exact h.symm
lemma fO(A:E6→L[R]E6) {k:S2×S2} (eT:Qe (Fin 4) R (b5 k)) {d:b5 k} (hpos:0<⟪A (d:E6),(d:E6)⟫)
  {fb:Fin 4->b5 k}
  (h0:fb 0=(√⟪A (d:E6),(d:E6)⟫)⁻¹ • d)
  (ah:∀ i j:Fin 4,⟪A (fb i:E6),(fb j:E6)⟫ = if i=j then 1 else 0)
  (Q:b5 k →ₗ[R] b5 k) (af:Q d=d)
  (ak:∀ u v:b5 k,⟪A (Q u:E6),(Q v:E6)⟫ = ⟪A (u:E6),(v:E6)⟫)
  (ao:0<Yv Q) :
  ∃ vT:b5 k,vT≠0∧Q vT=vT∧⟪A (vT:E6),(d:E6)⟫ = 0:=by
 have ae:Q ((√⟪A (d:E6),(d:E6)⟫)⁻¹ • d) =(√⟪A (d:E6),(d:E6)⟫)⁻¹ • d:=by rw[map_smul,af]
 obtain⟨ad,B4,ab,aa⟩:=hJ A eT ah;obtain⟨⟨ac,ag⟩,hQ_exp⟩ :=g2 A B4 ab h0 ah aa Q ae ak
 obtain⟨c,hc,an⟩:=gC _ ac (by rwa[ag])
 exact gn A hpos h0 ah ad Q hQ_exp hc an
lemma f2(A:E6→L[R]E6) (ag:∀ a b,⟪A a,b⟫ = ⟪a,A b⟫) (ab:∀{a:E6},a≠0->0<⟪A a,a⟫)
  {d:S2×S2} (aa:b5 d) (ac:(aa:E6)≠0)
  (eT:Qe (Fin 4) R (b5 d))
  (Q:b5 d →ₗ[R] b5 d) (ae:Q aa=aa)
  (ad:∀ u v:b5 d,⟪A (Q u:E6),(Q v:E6)⟫ = ⟪A (u:E6),(v:E6)⟫)
  (k:0<Yv Q) :
  ∃ vT:b5 d,vT≠0∧Q vT=vT∧⟪A (vT:E6),(aa:E6)⟫ = 0:=by
 obtain⟨fb,ah,af⟩:=gG A ag ab eT aa (ab ac);exact fO A eT (ab ac) ah af Q ae ad k
lemma eF(G:QK a9 (bb×bb)) {γ γ':R->E6} (bl:γ 1 = -γ 0) (cc:γ' 1 = -γ' 0) (bj:γ' 0≠0)
  (bk:KM γ' (Icc 0 1))
  (hγd:∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t)
  (hγ'':∀ t∈Icc (0:R) 1,
   KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t)
  (af:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1) :
  ∃ V:R->E6,
   V 1 = -V 0 ∧
   KM V (Icc 0 1) ∧
   (∀ t∈Icc (0:R) 1,KP V (O G (γ t) (γ' t) (V t)) (Icc 0 1) t) ∧
   (∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (V t)) ∧
   (∀ t∈Icc (0:R) 1,LinearIndependent R ![V t,γ' t]):=by
 have bt:KM γ (Icc 0 1):=fun t ht=>(hγd t ht).continuousWithinAt
 let Aop (t:R):E6→L[R]E6:=O G (γ t) (γ' t)
 have hAc:KM Aop (Icc 0 1) :=((aA G).continuousOn.comp bt
   fun t ht=>aV (c6 (af t ht))).clm_apply bk
 obtain⟨BA,e2⟩:=isCompact_Icc.exists_bound_of_continuousOn hAc;let L:R:=2*max BA 0+1
 have hL:0<L:=by positivity
 have hBA':∀ t∈Icc (0:R) 1,‖Aop t‖≤L/2:=fun t ht =>
  (e2 t ht).trans (by have:=le_max_left BA 0;dsimp[L];linarith)
 let Ψ (v₀:E6) (W:d4):d4 :=⟨fun t=>Q3 (-L*(t:R)) •
   (v₀+∫ s in (0:R)..(t:R),Q3 (L*s)•Aop s (bd W s)),by
   have hf:KM (fun s=>Q3 (L*s)•Aop s (bd W s)) (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul JF)).continuousOn.smul
     (hAc.clm_apply (bF W).continuousOn)
   have bg:KM (fun t=>∫ s in (0:R)..t,
     Q3 (L*s)•Aop s (bd W s)) (Icc 0 1):=by
    rw[<-Q6 (zero_le_one' R)]
    exact intervalIntegral.continuousOn_primitive_interval'
     (hf.intervalIntegrable_of_Icc Kn) left_mem_uIcc
   exact ((Real.continuous_exp.comp
    (continuous_const.mul JG)).smul
     (continuous_const.add (bg.comp_continuous JG fun t=>t.2)))⟩
 have ae:∀ v₀:E6,ContractingWith (1/2) (Ψ v₀):=fun v₀=>by
  refine⟨by norm_num,LipschitzWith.of_dist_le_mul fun W₁ W₂ => ?_⟩
  simp only[NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,K3]
  refine (Qr _ (by positivity)).2 fun t => ?_
  have bi:(Ψ v₀ W₁ t-Ψ v₀ W₂ t)=Q3 (-L*(t:R)) •
    ∫ s in (0:R)..(t:R),Q3 (L*s)•Aop s (bd W₁ s-bd W₂ s):=by
   have hi:∀ W:d4,IntervalIntegrable
     (fun s=>Q3 (L*s)•Aop s (bd W s)) volume 0 (t:R):=fun W =>
    (((Real.continuous_exp.comp (continuous_const.mul JF)).continuousOn.smul
     (hAc.clm_apply (bF W).continuousOn)).mono
      (by rw[Q6 t.2.1];exact fun s hs=>⟨hs.1,hs.2.trans t.2.2⟩))
     |>.intervalIntegrable
   simp only[Ψ,ContinuousMap.coe_mk,<-Kh,add_sub_add_left_eq_sub,<-ZY (hi W₁) (hi W₂),<-Kh,map_sub]
  rw[ContinuousMap.sub_apply,bi,K1,Real.norm_of_nonneg (Real.exp_pos _).le]
  have cy:‖∫ s in (0:R)..(t:R),
    Q3 (L*s)•Aop s (bd W₁ s-bd W₂ s)‖ ≤
    ∫ s in (0:R)..(t:R),Q3 (L*s)*((L/2)*‖W₁-W₂‖):=by
   refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
    (ae_of_all _ fun s hs => ?_)
    (((Real.continuous_exp.comp (continuous_const.mul JF)).mul
     JE).intervalIntegrable _ _)
   have hs':s∈Icc (0:R) 1:=⟨Kr hs.1,hs.2.trans t.2.2⟩
   rw[K1,Real.norm_of_nonneg (Real.exp_pos _).le]
   refine JQ ((Z9 _ _).trans ?_)
    (Real.exp_pos _).le
   gcongr
   ·exact hBA' s hs'
   ·simpa[dh _ hs'] using Qs (W₁-W₂) ⟨s,hs'⟩
  have aI:∫ s in (0:R)..(t:R),Q3 (L*s)*((L/2)*‖W₁-W₂‖) =
    (1/2)*‖W₁-W₂‖*(Q3 (L*(t:R))-1):=by
   have hd:∀ s∈Set.uIcc (0:R) (t:R),
     KQ (fun r=>(1/2)*‖W₁-W₂‖*Q3 (L*r))
      (Q3 (L*s)*((L/2)*‖W₁-W₂‖)) s:=fun s _ => by
    have h:=(((JK s).const_mul L).exp).const_mul ((1/2)*‖W₁-W₂‖);exact h.congr_deriv (by simp;ring)
   rw[Y1 hd (((Real.continuous_exp.comp (continuous_const.mul JF)).mul JE).intervalIntegrable _ _)]
   simp;ring
  rw[aI] at cy
  calc
   Q3 (-L*(t:R))*‖∫ s in (0:R)..(t:R),_‖
    ≤ Q3 (-L*(t:R))*((1/2)*‖W₁-W₂‖*(Q3 (L*(t:R))-1)) :=JQ cy (Real.exp_pos _).le
   _ = (1/2)*‖W₁-W₂‖*(1-Q3 (-L*(t:R))):=by
     have h1:Q3 (-L*(t:R))*Q3 (L*(t:R))=1:=by
      rw[<-Real.exp_add];simp
     calc
      Q3 (-L*(t:R))*((1/2)*‖W₁-W₂‖*(Q3 (L*(t:R))-1))
        = (1/2)*‖W₁-W₂‖*(Q3 (-L*(t:R))*Q3 (L*(t:R)) -Q3 (-L*(t:R))):=by ring
      _ = (1/2)*‖W₁-W₂‖*(1-Q3 (-L*(t:R))):=by rw[h1]
   _ ≤ 1/2*‖W₁-W₂‖ :=JT (by positivity) (by linarith[Real.exp_pos (-L*(t:R))])
 let pt (v₀:E6) (t:R):E6 :=Q3 (L*t)•bd ((ae v₀).fixedPoint (Ψ v₀)) t
 have aH:∀(v₀:E6) {t:R},t∈Icc (0:R) 1 →
   pt v₀ t=v₀+∫ s in (0:R)..t,Aop s (pt v₀ s):=fun v₀ {t} ht=>by
  let W:=(ae v₀).fixedPoint (Ψ v₀);have hfp:Ψ v₀ W=W:=(ae v₀).fixedPoint_isFixedPt
  have d2:=Ja (fun f:d4=>f ⟨t,ht⟩) hfp
  dsimp only[pt];rw[dh W ht,<-d2];simp only[Ψ,ContinuousMap.coe_mk]
  rw[Kj,<-Real.exp_add,show L*t + -L*t=0 by ring,Real.exp_zero,Kg]
  congr 1;refine ZW fun s hs => ?_
  rw[Q6 ht.1] at hs;exact (map_smul (Aop s) (Q3 (L*s)) (bd W s)).symm
 have k:∀ v₀,pt v₀ 0=v₀:=fun v₀=>by simpa using aH v₀ ⟨Kp,Kn⟩
 have ab:∀ v₀,KM (pt v₀) (Icc 0 1):=fun v₀ =>
  ((Real.continuous_exp.comp (continuous_const.mul JF)).smul
   (bF _)).continuousOn
 have d:∀(v₀:E6) {t:R},t∈Icc (0:R) 1 →
   KP (pt v₀) (Aop t (pt v₀ t)) (Icc 0 1) t:=fun v₀ {t} ht=>by
  let fe:R->E6:=fun s =>
   let r:R:=Q7 (0:R) 1 Kn s
   Aop r (pt v₀ r)
  have c2:Continuous fe :=(hAc.clm_apply (ab v₀)).comp_continuous
    (continuous_subtype_val.comp QW) fun s=>(Q7 0 1 Kn s).2
  have aG:∀ s∈Icc (0:R) 1,fe s=Aop s (pt v₀ s):=fun s hs=>by
   dsimp only[fe];rw[Q8 Kn hs]
  have hd:=((Y7 (c2.intervalIntegrable 0 t)
   (c2.stronglyMeasurableAtFilter volume (nhds t)) c2.continuousAt).hasDerivWithinAt (s:=Icc 0
     1)).const_add v₀
  have heq:∀ s∈Icc (0:R) 1,v₀+∫ r in (0:R)..s,fe r=pt v₀ s:=fun s hs=>by
   rw[aH v₀ hs];congr 1;exact ZW fun r hr =>aG r (by rw[Q6 hs.1] at hr;exact⟨hr.1,hr.2.trans hs.2⟩)
  rw[aG t ht] at hd;exact hd.congr (fun s hs=>(heq s hs).symm) (heq t ht).symm
 have ag:∀{Y:R->E6} (v₀:E6),KM Y (Icc 0 1)->Y 0=v₀ →
   (∀ t∈Icc (0:R) 1,KP Y (Aop t (Y t)) (Icc 0 1) t) →
   ∀ t∈Icc (0:R) 1,Y t=pt v₀ t:=fun {Y} v₀ hYc hY0 hYd=>by
  let WY:d4:=⟨fun t=>Q3 (-L*(t:R))•Y t,
   (Real.continuous_exp.comp (continuous_const.mul JG)).smul
    (hYc.comp_continuous JG fun t=>t.2)⟩
  have d1:Ψ v₀ WY=WY:=ContinuousMap.ext fun t=>by
   simp only[Ψ,WY,ContinuousMap.coe_mk];congr 1
   have e3:KM (fun s=>Aop s (Y s)) (Icc 0 1):=hAc.clm_apply hYc
   have bg:∫ s in (0:R)..(t:R),
     Q3 (L*s)•Aop s (bd WY s)=Y t-Y 0:=by
    have heq:∫ s in (0:R)..(t:R),Q3 (L*s)•Aop s (bd WY s) =
      ∫ s in (0:R)..(t:R),Aop s (Y s):=by
     refine ZW fun s hs => ?_;rw[Q6 t.2.1] at hs;have hs':s∈Icc (0:R) 1:=⟨hs.1,hs.2.trans t.2.2⟩
     simp only[dh WY hs',WY,ContinuousMap.coe_mk,map_smul,Kj,
      <-Real.exp_add,show L*s + -L*s=0 by ring,Real.exp_zero,Kg]
    rw[heq];rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    ·simp[<-h0]
    ·refine Y2
      (hYc.mono (by rw[Q6 t.2.1];exact fun s hs=>⟨hs.1,hs.2.trans t.2.2⟩))
      (fun s hs => ?_)
      ((e3.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)
     simp only[J2 t.2.1,max_eq_right t.2.1,mem_Ioo] at hs
     exact ((hYd s ⟨hs.1.le,(hs.2.trans_le t.2.2).le⟩).hasDerivAt
      (Kt hs.1 (hs.2.trans_le t.2.2))).hasDerivWithinAt
   rw[bg,hY0,add_sub_cancel]
  have cx:WY=(ae v₀).fixedPoint (Ψ v₀):=(ae v₀).fixedPoint_unique d1;intro t ht
  dsimp only[pt];rw[<-cx,dh WY ht];simp only[WY,ContinuousMap.coe_mk]
  rw[Kj,<-Real.exp_add,show L*t + -L*t=0 by ring,Real.exp_zero,Kg]
 have aD:∀ u v t,t∈Icc (0:R) 1->pt (u+v) t=pt u t+pt v t :=
  fun u v t ht=>(ag (Y:=fun s=>pt u s+pt v s) (u+v)
   ((ab u).add (ab v)) (by rw[k,k])
   (fun s hs=>((d u hs).add (d v hs)).congr_deriv (map_add _ _ _).symm) t ht).symm
 have ak:∀(r:R) u t,t∈Icc (0:R) 1->pt (r•u) t=r•pt u t :=
  fun r u t ht=>(ag (Y:=fun s=>r•pt u s) (r•u)
   ((ab u).const_smul r) (by rw[k])
   (fun s hs=>((d u hs).const_smul r).congr_deriv (map_smul _ _ _).symm) t ht).symm
 have hpt_γ':∀ t∈Icc (0:R) 1,pt (γ' 0) t=γ' t :=fun t ht=>(ag (γ' 0) bk rfl hγ'' t ht).symm
 have ac:∀{v₀:E6},aX (a2 (γ 0)) v₀ →
   ∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (pt v₀ t):=fun {v₀} hv₀ t ht=>by
  have b3:∀(pr:E6→L[R]E3),
    (∀ s∈Icc (0:R) 1,pr (bG (γ s) (γ' s) (pt v₀ s)) =
     -⟪pr (γ' s),pr (pt v₀ s)⟫ • pr (γ s)∧‖pr (γ s)‖=1 ∧
     ⟪pr (cu G (γ s) (γ' s) (pt v₀ s)),pr (γ s)⟫ = 0) →
    ⟪pr v₀,pr (γ 0)⟫ = 0->⟪pr (pt v₀ t),pr (γ t)⟫ = 0:=fun pr ew h0=>by
   let f (s:R):R:=⟪pr (pt v₀ s),pr (γ s)⟫;have c1:∀ s∈Icc (0:R) 1,KP f 0 (Icc 0 1) s:=fun s hs=>by
    have hd:=((pr.hasFDerivAt.comp_hasDerivWithinAt s (d v₀ hs)).inner R
     (pr.hasFDerivAt.comp_hasDerivWithinAt s (hγd s hs)))
    refine hd.congr_deriv ?_;obtain⟨h1,h2,h3⟩:=ew s hs
    simp only[Z0,Aop,O,sub_apply,map_sub,Jk,h1,h3,Kl,Jm,Jg,h2,QU,Ka,Jc,Jd,Jf (pr (γ' s))];ring
   have h0':f 0=0:=by dsimp only[f];rw[k];exact h0
   exact (fT (f:=f) c1 ht).trans h0'
  have al:∀ s∈Icc (0:R) 1,((a2 (γ s)).1:E3)=aL (γ s) ∧
    ((a2 (γ s)).2:E3)=aC (γ s):=fun s hs=>by
   have he:=aB (af s hs)
   exact⟨by simpa[J,bs] using Ja aL he,
       by simpa[J,bu] using Ja aC he⟩
  have hgt:∀ s∈Icc (0:R) 1,
    aX (a2 (γ s)) (cu G (γ s) (γ' s) (pt v₀ s)):=fun s hs=>by
   have:=dM G (γ s) (γ' s) (pt v₀ s)
   rw[<-eJ] at this;exact aU.1 this
  refine⟨?_,?_⟩
  ·rw[(al t ht).1];refine b3 aL (fun s hs=>⟨by simp[bI,bs],
    (af s hs).1,by rw[<-(al s hs).1];exact (hgt s hs).1⟩)
    (by rw[<-(al 0 ⟨Kp,Kn⟩).1];exact hv₀.1)
  ·rw[(al t ht).2];refine b3 aC (fun s hs=>⟨by simp[bI,bu],
    (af s hs).2,by rw[<-(al s hs).2];exact (hgt s hs).2⟩)
    (by rw[<-(al 0 ⟨Kp,Kn⟩).2];exact hv₀.2)
 have ad:∀{u v:E6},aX (a2 (γ 0)) u->aX (a2 (γ 0)) v →
   ∀ t∈Icc (0:R) 1,
    ⟪a3 G (γ t) (pt u t),pt v t⟫ = ⟪a3 G (γ 0) u,v⟫:=fun {u v} hu hv t ht=>by
  let f (s:R):R:=⟪a3 G (γ s) (pt u s),pt v s⟫
  have c1:∀ s∈Icc (0:R) 1,KP f 0 (Icc 0 1) s:=fun s hs=>by
   refine (cg G (af s hs) (hγd s hs)
    (d u hs) (d v hs) (bf hs af (hγd s hs))
    (ac hu s hs) (ac hv s hs)).congr_deriv ?_
   simp only[Aop,Kk,map_zero,Jo,Jp,K5]
  simpa only [f,k] using fT c1 ht
 let am:S2×S2:=a2 (γ 0);have bh:J am=γ 0:=aB (af 0 ⟨Kp,Kn⟩);let Tp:Submodule R E6:=b5 am
 obtain⟨eT,heT⟩:=fV am;have ah:(1:R)∈Icc (0:R) 1:=⟨Kn,Kp⟩;have aN:(0:R)∈Icc (0:R) 1:=⟨Kp,Kn⟩
 have c0:∀ u:Tp,aX am (-pt (u:E6) 1):=fun u=>by
  have h1:=ac u.2 1 ah;rw[bl,et (bh▸aQ am),fj] at h1;exact Tp.neg_mem h1
 let Q:Tp →ₗ[R] Tp :=
  {
   toFun u:=⟨-pt (u:E6) 1,c0 u⟩
   map_add' u v:=QC (by
    change -pt ((u:E6)+(v:E6)) 1 = -pt (u:E6) 1 + -pt (v:E6) 1;rw[aD _ _ 1 ah];abel)
   map_smul' r u:=QC (by
    change -pt (r•(u:E6)) 1=r • -pt (u:E6) 1
    rw[ak _ _ 1 ah,Ki]) }
 have aF:∀ u v:Tp,
   ⟪a3 G (γ 0) (Q u:E6),(Q v:E6)⟫ = ⟪a3 G (γ 0) (u:E6),(v:E6)⟫:=fun u v=>by
  have hm:=ad u.2 v.2 1 ah;rw[bl,eN G (bh▸aQ am)] at hm
  change ⟪a3 G (γ 0) (-pt (u:E6) 1),-pt (v:E6) 1⟫ = _;rwa[map_neg,Jq,Jr,Km]
 have e1:Injective Q:=fun u v en=>by
  have bi:(Q (u-v):E6)=0:=by rw[map_sub,en,Kk];rfl
  have h0:⟪a3 G (γ 0) ((u-v:Tp):E6),((u-v:Tp):E6)⟫ = 0:=by rw[<-aF,bi,Jp]
  have hz:((u-v:Tp):E6)=0:=by
   by_contra eg;exact Ku (dm G (γ 0) eg) h0
  exact sub_eq_zero.1 (QC hz)
 have ao:0<Yv Q :=gF G bl bt af k ab aD ak ac ad eT Q (fun _ => rfl)
 let an:Tp:=⟨γ' 0,bf aN af (hγd 0 aN)⟩;have bm:Q an=an:=QC (by
  change -pt (γ' 0) 1=γ' 0;rw[hpt_γ' 1 ah,cc,Km])
 obtain⟨vT,bp,ct,aJ⟩ :=f2 (a3 G (γ 0)) (bX G (γ 0)) (dm G (γ 0))
   an bj eT Q bm aF ao
 let v₀:E6:=(vT:E6);have hv1:pt v₀ 1 = -v₀:=by
  have : -pt v₀ 1=v₀:=Ja QD ct;exact neg_eq_iff_eq_neg.1 this
 refine⟨pt v₀,by rw[hv1,k],ab v₀,fun t ht=>d v₀ ht,
  fun t ht=>ac vT.2 t ht,fun t ht => ?_⟩
 have ap:⟪a3 G (γ t) (pt v₀ t),γ' t⟫ = 0:=by rw[<-hpt_γ' t ht,ad vT.2 an.2 t ht,aJ]
 have bo:0<⟪a3 G (γ t) (pt v₀ t),pt v₀ t⟫:=by
  rw[ad vT.2 vT.2 t ht];exact dm G (γ 0) (fun h=>bp (QC h))
 have bn:0<⟪a3 G (γ t) (γ' t),γ' t⟫:=by
  rw[<-hpt_γ' t ht,ad an.2 an.2 t ht];exact dm G (γ 0) bj
 rw[Qp];intro a ha;rw[YD] at ha;simp only[Yw,Yx] at ha;intro i;fin_cases i
 ·change a 0=0;have:=Ja (fun ξ=>⟪a3 G (γ t) ξ,pt v₀ t⟫) ha
  simp only[map_add,map_smul,map_zero,Ji,Jm,Jo,Jc,Jd,bX G (γ t) (γ' t)] at this
  have h0:⟪γ' t,a3 G (γ t) (pt v₀ t)⟫ = 0:=by rw[Jf];exact ap
  rw[h0,K8,K5] at this;exact (mul_eq_zero.1 this).resolve_right (Ku bo)
 ·change a 1=0;have:=Ja (fun ξ=>⟪a3 G (γ t) ξ,γ' t⟫) ha
  simp only[map_add,map_smul,map_zero,Ji,Jm,Jo,Jc,Jd,ap,K8,K7] at this
  exact (mul_eq_zero.1 this).resolve_right (Ku bn)
lemma go{G:QK a9 (bb×bb)} (hpos:QN a9 G) {γ γ' V:R->E6} (aa:KM γ (Icc 0 1)) (d:KM γ' (Icc 0 1))
  (k:KM V (Icc 0 1))
  (ab:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (ah:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (γ' t))
  (al:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (V t))
  (ae:∀ t∈Icc (0:R) 1,LinearIndependent R ![V t,γ' t]) :
  KM (fun t=>⟪a3 G (γ t) (gM G (γ t) (V t) (γ' t) (V t)),γ' t⟫) (Icc 0 1) ∧
  ∫ t in (0:R)..1,⟪a3 G (γ t) (gM G (γ t) (V t) (γ' t) (V t)),γ' t⟫ < 0:=by
 have ac:MapsTo γ (Icc 0 1) W6:=fun t ht=>aV (c6 (ab t ht));have hS:=(aA G).continuousOn.comp aa ac
 have hD:=((aA G).fderiv_of_isOpen aR aS).continuousOn.comp aa ac
 have am:KM (fun t=>gM G (γ t) (V t) (γ' t) (V t)) (Icc 0 1) :=
  (((((hD.clm_apply d).clm_apply k).clm_apply k).sub
   (((hD.clm_apply k).clm_apply d).clm_apply k)).add
   ((hS.clm_apply k).clm_apply ((hS.clm_apply d).clm_apply k))).sub
   ((hS.clm_apply d).clm_apply ((hS.clm_apply k).clm_apply k))
 have ad:KM (fun t=>⟪a3 G (γ t) (gM G (γ t) (V t) (γ' t) (V t)),γ' t⟫) (Icc 0 1) :=
  (((az G).continuousOn.comp aa ac).clm_apply am).inner d
 have ag:∀ t∈Icc (0:R) 1,⟪a3 G (γ t) (gM G (γ t) (V t) (γ' t) (V t)),γ' t⟫ < 0 :=
  fun t ht=>by
   have h:=fM hpos (a2 (γ t)) (al t ht) (ah t ht) (ae t ht);rwa[aB (ab t ht)] at h
 obtain⟨tm,an,af⟩:=isCompact_Icc.exists_isMaxOn ⟨0,Kp,Kn⟩ ad
 exact⟨ad,(cG ad fun t ht=>af ht).trans_lt (ag tm an)⟩
lemma gp(G:QK a9 (bb×bb)) {γ γ' U₀ U₀' Ks0:R->E6} {d:R->R}
  (an:γ 1 = -γ 0) (ah:γ' 1 = -γ' 0) (aa:U₀ 1 = -U₀ 0)
  (af:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (hγd:∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t)
  (hγ'':∀ t∈Icc (0:R) 1,KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t)
  (ab:∀ t∈Icc (0:R) 1,KP U₀ (U₀' t) (Icc 0 1) t)
  (ae:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (γ' t))
  (ac:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (U₀ t))
  (ag:KM (fun t=>⟪a3 G (γ t) (Ks0 t),γ' t⟫) (Icc 0 1))
  (hcurv_c:KM d (Icc 0 1))
  (k:∀ t∈Icc (0:R) 1,⟪a3 G (γ t) (Ks0 t),γ' t⟫ =
   ⟪a3 G (γ t) (U₀' t-O G (γ t) (γ' t) (U₀ t)),γ' t⟫ + d t)
  (hint_neg:∫ t in (0:R)..1,d t<0)
  (am:0≤∫ t in (0:R)..1,⟪a3 G (γ t) (Ks0 t),γ' t⟫):False:=by
 have ak:KM (fun t =>⟪a3 G (γ t) (U₀' t-O G (γ t) (γ' t) (U₀ t)),γ' t⟫) (Icc 0 1) :=
  (ag.sub hcurv_c).congr fun t ht=>by simp only[Qm,k t ht,add_sub_cancel_right]
 have al:∫ t in (0:R)..1,⟪a3 G (γ t) (U₀' t-O G (γ t) (γ' t) (U₀ t)),γ' t⟫ = 0:=by
  rw[gu (f:=fun t=>⟪a3 G (γ t) (U₀ t),γ' t⟫) ak fun t ht=>by
   simpa[sub_self] using cg G (af t ht) (hγd t ht)
    (ab t ht) (hγ'' t ht) (ae t ht) (ac t ht) (ae t ht)]
  have ao:γ 0∈W6:=aV (c6 (af 0 ⟨Kp,Kn⟩));rw[an,aa,ah,eN G ao,map_neg,Jq,Jr,Km,Kk]
 have ad:∫ t in (0:R)..1,⟪a3 G (γ t) (Ks0 t),γ' t⟫ =
   ∫ t in (0:R)..1,(⟪a3 G (γ t) (U₀' t-O G (γ t) (γ' t) (U₀ t)),γ' t⟫ + d t) :=
  ZW fun t ht=>by
   rw[Q6 Kn] at ht;exact k t ht
 rw[ad,ZX (ak.intervalIntegrable_of_Icc Kn) (hcurv_c.intervalIntegrable_of_Icc Kn),al,K7] at am
 exact not_lt.2 am hint_neg
lemma iA{z u v:E6} (hz:z∈W6) : fderiv R (fderiv R (fderiv R (J∘a2))) z u v v =
   fderiv R (fderiv R (fderiv R (J∘a2))) z v v u:=by
 have ha:fderiv R (fderiv R (fderiv R (J∘a2))) z u v v =
   fderiv R (fderiv R (fderiv R (J∘a2))) z v u v :=
  Ja (fun L=>L v) (cH bU hz u v)
 have d:(fun w=>fderiv R (fderiv R (J∘a2)) w u v) =ᶠ[nhds z]
   fun w=>fderiv R (fderiv R (J∘a2)) w v u:=by
  filter_upwards[aR.mem_nhds hz] with w hw
  exact cH aM hw u v
 have k:=((cS bO hz).clm_apply (JM u z)).clm_apply (JM v z)
 have hr:=((cS bO hz).clm_apply (JM v z)).clm_apply (JM u z)
 have hb:fderiv R (fderiv R (fderiv R (J∘a2))) z v u v =
   fderiv R (fderiv R (fderiv R (J∘a2))) z v v u:=by
  simpa only [ContinuousLinearMap.comp_zero,K7,Z7] using
   Ja (fun L=>L v) (k.unique (hr.congr_of_eventuallyEq d))
 exact ha.trans hb
lemma fP(G:QK a9 (bb×bb)) {γ γ' V:R->E6} {t:R} (k:γ t∈W6) (hγd:KP γ (γ' t) (Icc 0 1) t)
  (d:KP V (O G (γ t) (γ' t) (V t)) (Icc 0 1) t) :
  KP
   (fun τ=>fderiv R (fderiv R (J∘a2)) (γ τ) (V τ) (V τ)-O G (γ τ) (V τ) (V τ))
   ((fderiv R (fderiv R (fderiv R (J∘a2))) (γ t) (V t) (V t) (γ' t) +
     fderiv R (fderiv R (J∘a2)) (γ t) (V t) (O G (γ t) (γ' t) (V t)) +
     fderiv R (fderiv R (J∘a2)) (γ t) (V t) (O G (γ t) (γ' t) (V t))) -
    (fderiv R (O G) (γ t) (γ' t) (V t) (V t) +O G (γ t) (O G (γ t) (γ' t) (V t)) (V t) +
     O G (γ t) (V t) (O G (γ t) (γ' t) (V t)))) (Icc 0 1) t:=by
 set v':=O G (γ t) (γ' t) (V t)
 have hd1:KP (fun τ=>fderiv R (fderiv R (J∘a2)) (γ τ) (V τ) (V τ))
   (fderiv R (fderiv R (fderiv R (J∘a2))) (γ t) (V t) (V t) (γ' t) +
     fderiv R (fderiv R (J∘a2)) (γ t) (V t) v' +
     fderiv R (fderiv R (J∘a2)) (γ t) (V t) v') (Icc 0 1) t :=
  ((((cS bO k).comp_hasDerivWithinAt t hγd).clm_apply d).clm_apply
   d).congr_deriv (by
     have h3:fderiv R (fderiv R (fderiv R (J∘a2))) (γ t) (γ' t) (V t) (V t) =
       fderiv R (fderiv R (fderiv R (J∘a2))) (γ t) (V t) (V t) (γ' t):=iA k
     have h2:fderiv R (fderiv R (J∘a2)) (γ t) v' (V t) =
       fderiv R (fderiv R (J∘a2)) (γ t) (V t) v' :=
      cH aM k v' (V t)
     dsimp only[Z0];rw[add_apply,h3,h2])
 have hd2:KP (fun τ=>O G (γ τ) (V τ) (V τ))
   (fderiv R (O G) (γ t) (γ' t) (V t) (V t) +O G (γ t) v' (V t)+O G (γ t) (V t) v') (Icc 0 1) t :=
  ((((cS (aA G) k).comp_hasDerivWithinAt t hγd).clm_apply
   d).clm_apply d).congr_deriv rfl
 exact hd1.sub hd2
lemma hO(G:QK a9 (bb×bb)) {c c' v:E6} (d:c∈W6) :
  ((fderiv R (fderiv R (fderiv R (J∘a2))) c v v c' +fderiv R (fderiv R (J∘a2)) c v (O G c c' v) +
    fderiv R (fderiv R (J∘a2)) c v (O G c c' v)) -
   (fderiv R (O G) c v v c' +O G c (fderiv R (fderiv R (J∘a2)) c v v) c' +O G c v (O G c c' v))) =
  (((fderiv R (fderiv R (fderiv R (J∘a2))) c v v c' +fderiv R (fderiv R (J∘a2)) c v (O G c c' v) +
     fderiv R (fderiv R (J∘a2)) c v (O G c c' v)) -
    (fderiv R (O G) c c' v v +O G c (O G c c' v) v+O G c v (O G c c' v))) -
   O G c c' (fderiv R (fderiv R (J∘a2)) c v v-O G c v v)) +
  gM G c v c' v:=by
 have k:fderiv R (O G) c v v c'=fderiv R (O G) c v c' v:=by
  have hd:=cS (aA G) d;have h1:=(hd.clm_apply (JM v c)).clm_apply (JM c' c)
  have h2:=(hd.clm_apply (JM c' c)).clm_apply (JM v c)
  have aa:(fun z=>O G z v c') =ᶠ[nhds c] fun z=>O G z c' v:=by
    filter_upwards[aR.mem_nhds d] with z hz;exact cM G hz _ _
  simpa using Ja (fun L=>L v) ((h1.congr_of_eventuallyEq aa.symm).unique h2)
 simp only[gM,map_sub,k,cM G d (fderiv R (fderiv R (J∘a2)) c v v) c',cM G d c' (O G c v v),
  cM G d (O G c c' v) v]
 abel
lemma gV{G:QK a9 (bb×bb)} (hpos:QN a9 G) {γ γ' V:R->E6} {k:R} (ae:0<k)
  (aG:γ 1 = -γ 0) (b3:γ' 1 = -γ' 0) (bk:V 1 = -V 0)
  (bi:KM γ (Icc 0 1)) (bg:KM γ' (Icc 0 1))
  (bl:KM V (Icc 0 1))
  (hγd:∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t)
  (hγ'':∀ t∈Icc (0:R) 1,KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t)
  (bm:∀ t∈Icc (0:R) 1,KP V (O G (γ t) (γ' t) (V t)) (Icc 0 1) t)
  (d:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (aH:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (γ' t))
  (bn:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (V t))
  (bh:∀ t∈Icc (0:R) 1,LinearIndependent R ![V t,γ' t])
  (aN:∀{s t},|s| ≤ k->t∈Icc (0:R) 1->γ t+s•V t∈W6)
  (ad:∀ t∈Icc (0:R) 1,(J∘a2) (γ t+(0:R)•V t)=γ t ∧
   fderiv R (J∘a2) (γ t+(0:R)•V t) (γ' t+(0:R)•O G (γ t) (γ' t) (V t))=γ' t ∧
   fderiv R (J∘a2) (γ t+(0:R)•V t) (V t)=V t)
  (ab:∀{s t},|s| ≤ k->t∈Icc (0:R) 1 →
   aX (a2 (γ t+s•V t)) (fderiv R (J∘a2) (γ t+s•V t) (V t)) ∧
   aX (a2 (γ t+s•V t)) (fderiv R (J∘a2) (γ t+s•V t) (γ' t+s•O G (γ t) (γ' t) (V t))))
  (ao:∀(s t:R),KQ (fun r=>γ t+r•V t) (V t) s)
  {Ks0:R->E6}
  (ak:∀ t∈Icc (0:R) 1,Ks0 t =(fderiv R (fderiv R (fderiv R (J∘a2))) (γ t) (V t) (V t) (γ' t) +
    fderiv R (fderiv R (J∘a2)) (γ t) (V t) (O G (γ t) (γ' t) (V t)) +
    fderiv R (fderiv R (J∘a2)) (γ t) (V t) (O G (γ t) (γ' t) (V t))) -
   (fderiv R (O G) (γ t) (V t) (V t) (γ' t) +
    O G (γ t) (fderiv R (fderiv R (J∘a2)) (γ t) (V t) (V t)) (γ' t) +
    O G (γ t) (V t) (O G (γ t) (γ' t) (V t))))
  (aI:KM (fun t=>⟪a3 G (γ t) (Ks0 t),γ' t⟫) (Icc 0 1))
  (aa:0≤∫ t in (0:R)..1,⟪a3 G (γ t) (Ks0 t),γ' t⟫):False:=by
 let V' (t:R):E6:=O G (γ t) (γ' t) (V t);let F:E6->E6:=J∘a2;have hDF:KO (fderiv R F) W6 :=bU
 have bp:KO (fderiv R (fderiv R F)) W6 :=bO
 have bj:∀ z∈W6,F (-z) = -F z:=fun z hz=>by simp only[F,Z0,et hz,cd]
 let zf (s t:R):E6:=γ t+s•V t;let Sig (s t:R):E6:=F (zf s t)
 let Sigs (s t:R):E6:=fderiv R F (zf s t) (V t)
 let Sigss (s t:R):E6:=fderiv R (fderiv R F) (zf s t) (V t) (V t)
 let Sigsts (s t:R):E6 :=fderiv R (fderiv R (fderiv R F)) (zf s t) (V t) (V t) (γ' t+s•V' t) +
  fderiv R (fderiv R F) (zf s t) (V t) (V' t) +
  fderiv R (fderiv R F) (zf s t) (V t) (V' t)
 have al:∀{s t},|s| ≤ k->t∈Icc (0:R) 1 →
   KQ (fun r=>Sig r t) (Sigs s t) s:=fun {s t} hs ht =>
  HasFDerivAt.comp_hasDerivAt (f:=fun r=>zf r t) s
   ((cS aM (aN hs ht))) (ao s t)
 let W₀ (t:R):E6:=Sigss 0 t;let U₀ (t:R):E6:=W₀ t-O G (γ t) (V t) (V t)
 let U₀' (t:R):E6 :=Sigsts 0 t-(fderiv R (O G) (γ t) (γ' t) (V t) (V t) +
   O G (γ t) (V' t) (V t)+O G (γ t) (V t) (V' t))
 have aD:∀ t∈Icc (0:R) 1,KP U₀ (U₀' t) (Icc 0 1) t:=fun t ht=>by
  have hd:=fP G (aV (c6 (d t ht))) (hγd t ht) (bm t ht)
  exact (hd.congr (fun τ _ => by dsimp only[U₀,W₀,Sigss,F,zf];rw[Kf,K5])
   (by dsimp only[U₀,W₀,Sigss,F,zf];rw[Kf,K5])).congr_deriv
   (by simp only[U₀',Sigsts,F,zf,V',Kf,K5])
 have aE:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (U₀ t):=fun t ht=>by
  have aF : |(0:R)| ≤ k:=by rw[abs_zero];exact ae.le
  have am:KQ (fun r=>Sigs r t) (W₀ t) 0 :=di (aN aF ht) (ao 0 t)
  have an:∀(pr:E6→L[R]E3),
    (∀ s,|s| ≤ k->⟪pr (Sigs s t),pr (Sig s t)⟫ = 0) →
    pr (bG (γ t) (V t) (V t)) = -⟪pr (V t),pr (V t)⟫ • pr (γ t) →
    ‖pr (γ t)‖=1->⟪pr (cu G (γ t) (V t) (V t)),pr (γ t)⟫ = 0 →
    ⟪pr (U₀ t),pr (γ t)⟫ = 0:=fun pr aJ bo h1 hgt =>
   f8 pr ae (ad t ht).1 (ad t ht).2.2
    ((al aF ht).congr_deriv (ad t ht).2.2) am aJ bo h1 hgt
  have hgt:aX (a2 (γ t)) (cu G (γ t) (V t) (V t)):=by
   have:=dM G (γ t) (V t) (V t);rw[<-eJ] at this
   exact aU.1 this
  have af:((a2 (γ t)).1:E3)=aL (γ t)∧((a2 (γ t)).2:E3)=aC (γ t):=by
   have he:=aB (d t ht)
   exact⟨by simpa[J,bs] using Ja aL he,
     by simpa[J,bu] using Ja aC he⟩
  refine⟨?_,?_⟩
  ·rw[af.1];exact an aL
    (fun s hs=>by simpa only [Sig,F,zf,Z0,J,bs] using (ab hs ht).1.1)
    (by simp[bI,bs]) (d t ht).1 (by rw[<-af.1];exact hgt.1)
  ·rw[af.2];exact an aC
    (fun s hs=>by simpa only [Sig,F,zf,Z0,J,bu] using (ab hs ht).1.2)
    (by simp[bI,bu]) (d t ht).2 (by rw[<-af.2];exact hgt.2)
 have ac:∀ t∈Icc (0:R) 1,
   Ks0 t=(U₀' t-O G (γ t) (γ' t) (U₀ t)) +
    gM G (γ t) (V t) (γ' t) (V t):=fun t ht=>by
  rw[ak t ht]
  simpa only [U₀',U₀,W₀,Sigsts,Sigss,zf,F,V',Kf,K5] using
   hO G (aV (c6 (d t ht)))
 have ap:U₀ 1 = -U₀ 0:=by
  simpa only [U₀,W₀,Sigss,F,zf,Kf,K5] using
   il G ae aG bk (aV (c6 (d 0 ⟨Kp,Kn⟩))) aN
 have⟨hcurv_c,hint_neg⟩:=go hpos bi bg bl d aH bn bh
 exact gp G aG b3 ap d hγd hγ'' aD aH aE aI hcurv_c
  (fun t ht=>by rw[ac t ht,map_add,Ji]) hint_neg aa
lemma gH{G:QK a9 (bb×bb)} (hpos:QN a9 G) {γ γ' V:R->E6} {k:R} (ac:0<k)
  (c2:γ 1 = -γ 0) (bj:γ' 1 = -γ' 0) (ct:V 1 = -V 0)
  (am:KM γ (Icc 0 1)) (af:KM γ' (Icc 0 1))
  (an:KM V (Icc 0 1))
  (hγd:∀ t∈Icc (0:R) 1,KP γ (γ' t) (Icc 0 1) t)
  (hγ'':∀ t∈Icc (0:R) 1,KP γ' (O G (γ t) (γ' t) (γ' t)) (Icc 0 1) t)
  (cx:∀ t∈Icc (0:R) 1,KP V (O G (γ t) (γ' t) (V t)) (Icc 0 1) t)
  (ag:∀ t∈Icc (0:R) 1,‖aL (γ t)‖=1∧‖aC (γ t)‖=1)
  (aN:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (γ' t))
  (bo:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (V t))
  (bn:∀ t∈Icc (0:R) 1,LinearIndependent R ![V t,γ' t])
  (aD:∀{s t},|s| ≤ k->t∈Icc (0:R) 1->γ t+s•V t∈W6)
  (al:∀{s t},|s| ≤ k->t∈Icc (0:R) 1 →
   aX (a2 (γ t+s•V t)) (fderiv R (J∘a2) (γ t+s•V t) (V t)) ∧
   aX (a2 (γ t+s•V t)) (fderiv R (J∘a2) (γ t+s•V t) (γ' t+s•O G (γ t) (γ' t) (V t))))
  {en ah:R->R}
  (ak:∀ s,ah s=∫ t in (0:R)..1,
   ⟪a3 G ((J∘a2) (γ t+s•V t))
     ((fderiv R (fderiv R (J∘a2)) (γ t+s•V t) (V t) (γ' t+s•O G (γ t) (γ' t) (V t)) +
       fderiv R (J∘a2) (γ t+s•V t) (O G (γ t) (γ' t) (V t))) -
      O G ((J∘a2) (γ t+s•V t))
       (fderiv R (J∘a2) (γ t+s•V t) (V t))
       (fderiv R (J∘a2) (γ t+s•V t) (γ' t+s•O G (γ t) (γ' t) (V t)))),
    fderiv R (J∘a2) (γ t+s•V t) (γ' t+s•O G (γ t) (γ' t) (V t))⟫)
  (bt:∀ s∈ZJ (0:R) k,en 0≤en s)
  (bh:∀ s,|s| ≤ k/2->KQ en (ah s) s)
  (ao:ah 0=0)
  (bk:∀ t∈Icc (0:R) 1,
   (fderiv R (fderiv R (J∘a2)) (γ t+(0:R)•V t) (V t)
       (γ' t+(0:R)•O G (γ t) (γ' t) (V t)) +
     fderiv R (J∘a2) (γ t+(0:R)•V t) (O G (γ t) (γ' t) (V t))) -
   O G ((J∘a2) (γ t+(0:R)•V t))
     (fderiv R (J∘a2) (γ t+(0:R)•V t) (V t))
     (fderiv R (J∘a2) (γ t+(0:R)•V t)
       (γ' t+(0:R)•O G (γ t) (γ' t) (V t)))=0):False:=by
 let V' (t:R):E6:=O G (γ t) (γ' t) (V t)
 have aG:KM V' (Icc 0 1) :=(((aA G).continuousOn.comp am
   fun t ht=>aV (c6 (ag t ht))).clm_apply af).clm_apply an
 let F:E6->E6:=J∘a2;have hDF:KO (fderiv R F) W6:=bU;have d2:KO (fderiv R (fderiv R F)) W6:=bO
 have dv:KO (fderiv R (fderiv R (fderiv R F))) W6:=dY;have hDA:KO (fderiv R (a3 G)) W6:=dz G
 have cr:KO (fderiv R (O G)) W6:=e7 G;let zf (s t:R):E6:=γ t+s•V t;let Sig (s t:R):E6:=F (zf s t)
 let Sigt (s t:R):E6:=fderiv R F (zf s t) (γ' t+s•V' t)
 let Sigs (s t:R):E6:=fderiv R F (zf s t) (V t)
 let Sigst (s t:R):E6:=fderiv R (fderiv R F) (zf s t) (V t) (γ' t+s•V' t)+fderiv R F (zf s t) (V'
   t)
 let K (s t:R):E6:=Sigst s t-O G (Sig s t) (Sigs s t) (Sigt s t)
 have d:∀ t∈Icc (0:R) 1,Sig 0 t=γ t∧Sigt 0 t=γ' t∧Sigs 0 t=V t:=fun t ht=>by
  have he:J (a2 (γ t))=γ t:=aB (ag t ht)
  have bp:∀ ξ,aX (a2 (γ t)) ξ->fderiv R F (γ t) ξ=ξ:=fun ξ hξ=>by
   conv_lhs=>rw[<-he];rw[bS,aU.2 hξ]
  exact⟨by simpa[Sig,F,zf] using he,
        by simpa[Sigt,zf] using bp _ (aN t ht),
        by simpa[Sigs,zf] using bp _ (bo t ht)⟩
 let S:Set (R×R):=ZJ (0:R) k ×ˢ Icc (0:R) 1
 have aI:KM (fun p:R×R=>zf p.1 p.2) S :=(am.comp JB fun _ hp=>hp.2).add
   (continuousOn_fst.smul (an.comp JB fun _ hp=>hp.2))
 have aH:KM (fun p:R×R=>γ' p.2+p.1•V' p.2) S :=(af.comp JB fun _ hp=>hp.2).add
   (continuousOn_fst.smul (aG.comp JB fun _ hp=>hp.2))
 have bm:KM (fun p:R×R=>V p.2) S:=an.comp JB fun _ hp=>hp.2
 have aF:KM (fun p:R×R=>V' p.2) S:=aG.comp JB fun _ hp=>hp.2
 have aJ:MapsTo (fun p:R×R=>zf p.1 p.2) S W6:=fun p hp =>aD (by simpa[ZK,YW] using hp.1) hp.2
 have⟨hSigC,hSigtC,hSigsC,hSigstC⟩:=fv aI aJ bm aH aF
 have aa:MapsTo (fun p:R×R=>Sig p.1 p.2) S W6:=fun _ _ => aQ _
 have bg:=(aA G).continuousOn.comp hSigC aa
 have bl:KM (fun p:R×R=>K p.1 p.2) S :=hSigstC.sub ((bg.clm_apply hSigsC).clm_apply hSigtC)
 let Sigss (s t:R):E6:=fderiv R (fderiv R F) (zf s t) (V t) (V t)
 let Sigsts (s t:R):E6 :=fderiv R (fderiv R (fderiv R F)) (zf s t) (V t) (V t) (γ' t+s•V' t) +
  fderiv R (fderiv R F) (zf s t) (V t) (V' t)+fderiv R (fderiv R F) (zf s t) (V t) (V' t)
 let Ks (s t:R):E6 :=Sigsts s t-(fderiv R (O G) (Sig s t) (Sigs s t) (Sigs s t) (Sigt s t) +
   O G (Sig s t) (Sigss s t) (Sigt s t)+O G (Sig s t) (Sigs s t) (Sigst s t))
 let Ψ' (s t:R):R :=
  ⟪fderiv R (a3 G) (Sig s t) (Sigs s t) (K s t)+a3 G (Sig s t) (Ks s t),Sigt s t⟫ +
  ⟪a3 G (Sig s t) (K s t),Sigst s t⟫
 have⟨hSigssC,hSigstsC⟩:=gT aI aJ bm aF aH
 have aE:KM (fun p:R×R=>Ks p.1 p.2) S :=
  hSigstsC.sub (((((((cr.continuousOn.comp hSigC aa).clm_apply hSigsC).clm_apply hSigsC).clm_apply
   hSigtC).add ((bg.clm_apply hSigssC).clm_apply hSigtC)).add
   ((bg.clm_apply hSigsC).clm_apply hSigstC)))
 have bi:KM (fun p:R×R=>Ψ' p.1 p.2) S :=f1 G hSigC aa hSigsC bl aE hSigtC hSigstC
 have ae:∀(s t:R),KQ (fun r=>zf r t) (V t) s:=fun s t=>bM (γ t) (V t) s
 have c1:∀ s∈ZJ (0:R) k,∀ t∈Icc (0:R) 1,
   KQ (fun r=>⟪a3 G (Sig r t) (K r t),Sigt r t⟫) (Ψ' s t) s:=fun s hs t ht=>by
  have hs' : |s| ≤ k:=by simpa[ZK,YW] using hs
  have⟨hSig_d,hSigt_d⟩:=db (aD hs' ht) (ae s t) (bM (γ' t) (V' t) s)
  exact cK G (aQ _) hSig_d
   (fN G (aD hs' ht) (ae s t) (bM (γ' t) (V' t) s)) hSigt_d
 have ap:KQ ah (∫ t in (0:R)..1,⟪a3 G (γ t) (Ks 0 t),γ' t⟫) 0:=by
  rw[show ah=fun s=>∫ t in (0:R)..1,⟪a3 G (Sig s t) (K s t),Sigt s t⟫ from funext ak]
  refine (cJ ac
   (fun s hs=>((((az G).continuousOn.comp hSigC aa).clm_apply bl).inner
     hSigtC).comp (continuousOn_const.prodMk JC) fun t ht=>⟨hs,ht⟩)
   bi c1).congr_deriv ?_
  refine ZW fun t ht => ?_;rw[Q6 Kn] at ht;have d1:K 0 t=0:=bk t ht
  simp only[Ψ',d1,(d t ht).1,(d t ht).2.1,map_zero,K7,K5,Jo]
 have ab:0≤∫ t in (0:R)..1,⟪a3 G (γ t) (Ks 0 t),γ' t⟫ :=eA ac bt bh ao ap
 have b3:KM (fun t=>⟪a3 G (γ t) (Ks 0 t),γ' t⟫) (Icc 0 1) :=
  ((((az G).continuousOn.comp hSigC aa).clm_apply aE).inner hSigtC).comp
   (continuousOn_const.prodMk JC)
   (fun t ht=>(⟨ZL ac.le,ht⟩:((0:R),t)∈ZJ 0 k ×ˢ Icc 0 1))
   |>.congr fun t ht=>by
     change ⟪a3 G (γ t) (Ks 0 t),γ' t⟫ = ⟪a3 G (Sig 0 t) (Ks 0 t),Sigt 0 t⟫
     rw[(d t ht).1,(d t ht).2.1]
 refine gV hpos ac c2 bj ct am af an hγd hγ'' cx ag aN bo bn
  aD d al ae (fun t ht => ?_) b3 ab
 have cy:γ t∈W6:=aV (c6 (ag t ht));have c0:Sigst 0 t=O G (γ t) (γ' t) (V t):=by
  have hk:Sigst 0 t=O G (Sig 0 t) (Sigs 0 t) (Sigt 0 t):=sub_eq_zero.1 (bk t ht)
  rw[hk,(d t ht).1,(d t ht).2.1,(d t ht).2.2,cM G cy (V t) (γ' t)]
 simp only[Ks,Sigsts,Sigss,zf,F,V',(d t ht).1,(d t ht).2.1,(d t ht).2.2,c0,Kf,K5]
lemma ix : ¬ ∃ G:QK a9 (bb×bb),QN a9 G:=by
 rintro⟨G,hpos⟩;obtain⟨ε,γ,γ',hε,aD,ap,bk,ae,hγd,hγ'',k,aH⟩ :=eE G
 obtain⟨V,bt,ak,aE,c2,c1⟩ :=eF G aD ap bk ae hγd hγ'' k
 have ah:KM γ (Icc 0 1):=fun t ht=>(hγd t ht).continuousWithinAt
 have aI:∀ t∈Icc (0:R) 1,aX (a2 (γ t)) (γ' t) :=fun t ht=>bf ht k (hγd t ht)
 let V' (t:R):E6:=O G (γ t) (γ' t) (V t)
 have al:KM V' (Icc 0 1) :=(((aA G).continuousOn.comp ah
   fun t ht=>aV (c6 (k t ht))).clm_apply ae).clm_apply ak
 obtain⟨BV,e2⟩:=isCompact_Icc.exists_bound_of_continuousOn ak;obtain⟨LF,eg,aN⟩:=fm
 let d:R:=min ((4*(max BV 0+1))⁻¹) (ε/(LF*(max BV 0+1)))
 have ao:0<d:=KB (by positivity) (by positivity)
 have bi:∀{s t},|s| ≤ d->t∈Icc (0:R) 1 →
   ‖s•V t‖≤1/4∧LF*‖s•V t‖≤ε:=fun {s t} hs ht=>by
  have h1:‖s•V t‖ ≤ |s| * (max BV 0+1):=by
   rw[K1,YV];gcongr;exact (e2 t ht).trans ((le_max_left _ _).trans (by linarith))
  have cc:0<max BV 0+1:=by positivity
  refine⟨h1.trans ?_,(JQ h1 eg.le).trans ?_⟩
  ·exact (JR (hs.trans (KA _ _)) cc.le).trans
    (by field_simp;norm_num)
  ·calc
    LF*(|s| * (max BV 0+1)) = |s| * (LF*(max BV 0+1)):=by ring
    _ ≤ (ε/(LF*(max BV 0+1)))*(LF*(max BV 0+1)):=by
       gcongr;exact hs.trans (Kz _ _)
    _ = ε:=by field_simp
 let F:E6->E6:=J∘a2;have bn:KO (fderiv R F) W6 :=bU;have g3:KO (fderiv R (fderiv R F)) W6 :=bO
 have h3:KO (fderiv R (fderiv R (fderiv R F))) W6 :=dY;have hDA:KO (fderiv R (a3 G)) W6 :=dz G
 have hDS:KO (fderiv R (O G)) W6 :=e7 G
 have b3:∀ z∈W6,F (-z) = -F z:=fun z hz=>by simp only[F,Z0,et hz,cd]
 let zf (s t:R):E6:=γ t+s•V t
 have af:∀{s t},|s| ≤ d->t∈Icc (0:R) 1->zf s t∈W6 :=
  fun {_ t} hs ht=>aV (fl (k t ht) ((bi hs ht).1.trans (by norm_num)))
 let Sig (s t:R):E6:=F (zf s t);let Sigt (s t:R):E6:=fderiv R F (zf s t) (γ' t+s•V' t)
 let Sigs (s t:R):E6:=fderiv R F (zf s t) (V t)
 let Sigst (s t:R):E6 :=
  fderiv R (fderiv R F) (zf s t) (V t) (γ' t+s•V' t)+fderiv R F (zf s t) (V' t)
 let K (s t:R):E6:=Sigst s t-O G (Sig s t) (Sigs s t) (Sigt s t)
 let en (s:R):R:=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (Sig s t) (Sigt s t),Sigt s t⟫
 let aJ (s:R):R:=∫ t in (0:R)..1,⟪a3 G (Sig s t) (K s t),Sigt s t⟫
 have aa:∀ t∈Icc (0:R) 1,Sig 0 t=γ t∧Sigt 0 t=γ' t∧Sigs 0 t=V t :=
  fun t ht=>by
   have aF:γ t=J (a2 (γ t)):=(aB (k t ht)).symm;refine⟨by simp[Sig,F,zf,aB (k t ht)],?_,?_⟩
   ·simp only[Sigt,F,zf,Kf,K5]
    conv_lhs=>rw[aF];rw[bS,aU.2 (aI t ht)]
   ·simp only[Sigs,F,zf,Kf,K5]
    conv_lhs=>rw[aF];rw[bS,aU.2 (c2 t ht)]
 have ct:∀ s∈ZJ (0:R) d,en 0≤en s:=fun s hs=>by
  have hs' : |s| ≤ d:=by simpa[ZK,YW] using hs
  have bm:en 0=(1/2:R)*∫ t in (0:R)..1,⟪a3 G (γ t) (γ' t),γ' t⟫:=by
   dsimp only[en];congr 1;refine ZW fun t ht => ?_;rw[Q6 Kn] at ht;rw[(aa t ht).1,(aa t ht).2.1]
  rw[bm];have fe:KM (zf s) (Icc 0 1):=ah.add ((ak.const_smul s))
  refine aH (Sig s) (Sigt s)
   ((bn.continuousOn.comp fe fun t ht=>af hs' ht).clm_apply
    (ae.add ((al.const_smul s))))
   (fun t ht=>((cS aM (af hs' ht))).comp_hasDerivWithinAt t
    ((hγd t ht).add ((aE t ht).const_smul s)))
   (by
    have cx:zf s 1 = -zf s 0:=by simp only[zf,aD,bt,Ki];abel
    dsimp only[Sig];rw[cx,b3 _ (af hs' ⟨Kp,Kn⟩)])
   (fun t ht=>i7 _ (af hs' ht))
   (fun t ht=>by
    have cr:=aN (γ t) (zf s t) (k t ht)
      (by simpa[zf] using (bi hs' ht).1.trans (by norm_num))
    have aF:F (γ t)=γ t:=aB (k t ht)
    have h1:‖Sig s t-γ t‖≤LF*‖s•V t‖:=by simpa only [Sig,F,zf,aF,add_sub_cancel_left] using cr
    exact h1.trans (bi hs' ht).2)
 let S:Set (R×R):=ZJ (0:R) d ×ˢ Icc (0:R) 1
 have d2:KM (fun p:R×R=>zf p.1 p.2) S :=(ah.comp JB fun _ hp=>hp.2).add
   (continuousOn_fst.smul (ak.comp JB fun _ hp=>hp.2))
 have d1:KM (fun p:R×R=>γ' p.2+p.1•V' p.2) S :=(ae.comp JB fun _ hp=>hp.2).add
   (continuousOn_fst.smul (al.comp JB fun _ hp=>hp.2))
 have ew:KM (fun p:R×R=>V p.2) S:=ak.comp JB fun _ hp=>hp.2
 have bp:KM (fun p:R×R=>V' p.2) S:=al.comp JB fun _ hp=>hp.2
 have dv:MapsTo (fun p:R×R=>zf p.1 p.2) S W6:=fun p hp =>af (by simpa[ZK,YW] using hp.1) hp.2
 have⟨hSigC,hSigtC,hSigsC,hSigstC⟩:=fv d2 dv ew d1 bp
 have ag:MapsTo (fun p:R×R=>Sig p.1 p.2) S W6:=fun _ _ => aQ _
 have e3:KM (fun p:R×R=>K p.1 p.2) S :=
  hSigstC.sub ((((aA G).continuousOn.comp hSigC ag).clm_apply hSigsC).clm_apply hSigtC)
 have ab:∀{s t},|s| ≤ d->t∈Icc (0:R) 1 →
   aX (a2 (zf s t)) (Sigs s t)∧aX (a2 (zf s t)) (Sigt s t) :=
  fun {s t} hs ht=>by
   have h1:∀ ξ,aX (a2 (zf s t)) (fderiv R F (zf s t) ξ):=fun ξ=>by
    rw[f0 (af hs ht)]
    exact⟨by simp[a2,bs,bK,inner_smul_left,inner_sub_left],
        by simp[a2,bu,bK,inner_smul_left,inner_sub_left]⟩
   exact⟨h1 _,h1 _⟩
 have ac:∀{s t},|s| ≤ d->t∈Icc (0:R) 1 →
   KQ (fun r=>Sig r t) (Sigs s t) s∧KQ (fun r=>Sigt r t) (Sigst s t) s :=
  fun {s t} hs ht=>db (af hs ht)
   (bM (γ t) (V t) s) (bM (γ' t) (V' t) s)
 have bh:∀ s,|s| ≤ d/2->KQ en (aJ s) s:=by
  let Φ (s t:R):R:=⟪a3 G (Sig s t) (Sigt s t),Sigt s t⟫
  let Φ' (s t:R):R:=2*⟪a3 G (Sig s t) (K s t),Sigt s t⟫
  have bj:KM (fun p:R×R=>Φ' p.1 p.2) S :=continuousOn_const.mul
    ((((az G).continuousOn.comp hSigC ag).clm_apply e3).inner hSigtC)
  have dw:∀ s∈ZJ (0:R) d,∀ t∈Icc (0:R) 1,
    KQ (fun r=>Φ r t) (Φ' s t) s:=fun s hs t ht=>by
   have hs' : |s| ≤ d:=by simpa[ZK,YW] using hs
   have am:=cK G (aQ _) (ac hs' ht).1 (ac hs' ht).2 (ac hs' ht).2;refine am.congr_deriv ?_
   have eT:=dH G (a2 (zf s t)) (ab hs' ht).1
    (ab hs' ht).2 (ab hs' ht).2
   change ⟪a3 G (Sig s t) (O G (Sig s t) (Sigs s t) (Sigt s t)),Sigt s t⟫ +
    ⟪a3 G (Sig s t) (Sigt s t),O G (Sig s t) (Sigs s t) (Sigt s t)⟫ =
    -⟪fderiv R (a3 G) (Sig s t) (Sigs s t) (Sigt s t),Sigt s t⟫ at eT
   have h4:⟪a3 G (Sig s t) (Sigt s t),O G (Sig s t) (Sigs s t) (Sigt s t)⟫ =
      ⟪a3 G (Sig s t) (O G (Sig s t) (Sigs s t) (Sigt s t)),Sigt s t⟫:=by
    rw[bX,Jf]
   have cy:⟪a3 G (Sig s t) (Sigt s t),Sigst s t⟫ =
      ⟪a3 G (Sig s t) (Sigst s t),Sigt s t⟫:=by
    rw[bX,Jf]
   dsimp only[Φ',K];rw[Ji,map_sub,Jk,cy];linarith
  intro s hlt;have an:ZJ s (d/2)⊆ZJ 0 d:=fun r hr=>by
   simp only[ZK,YW,Kl] at hr ⊢
   have:=abs_sub_le r s 0;simp only[Kl] at this;linarith
  refine ((cJ (KD ao)
   (fun r hr=>((((az G).continuousOn.comp hSigC ag).clm_apply
    hSigtC).inner hSigtC).comp (continuousOn_const.prodMk JC)
    fun t ht=>⟨an hr,ht⟩)
   (bj.mono (Set.prod_mono an Subset.rfl))
   (fun r hr t ht=>dw r (an hr) t ht)).const_mul (1/2:R)).congr_deriv ?_
  simp only[Φ',ZZ];ring
 have bo:∀ t∈Icc (0:R) 1,K 0 t=0:=fun t ht=>by
  have bg:γ t∈W6:=aV (c6 (k t ht))
  have c0:KP (fun τ=>Sigs 0 τ) (V' t) (Icc 0 1) t :=
   (aE t ht).congr (fun τ hτ=>(aa τ hτ).2.2) (aa t ht).2.2
  have am:KP (fun τ=>Sigs 0 τ)
    (fderiv R (fderiv R F) (γ t) (γ' t) (V t)+fderiv R F (γ t) (V' t)) (Icc 0 1) t:=by
   have hd:=((cS bn bg).comp_hasDerivWithinAt t (hγd t ht)).clm_apply (aE t ht)
   exact (hd.congr (fun τ _ => by simp[Sigs,zf]) (by simp[Sigs,zf])).congr_deriv rfl
  have heq:fderiv R (fderiv R F) (γ t) (γ' t) (V t)+fderiv R F (γ t) (V' t)=V' t :=
   by
     simpa using Ja (fun L=>L (1:R)) ((KF (zero_lt_one' R) t ht).eq am.hasFDerivWithinAt
       c0.hasFDerivWithinAt)
  have fb:Sigst 0 t=V' t:=by
   simp only[Sigst,zf,Kf,K5];rwa[cH aM bg (V t) (γ' t)]
  simp only[K,fb,(aa t ht).1,(aa t ht).2.1,(aa t ht).2.2,V',cM G bg (V t) (γ' t),Kk]
 have aG:aJ 0=0:=by
  have:∫ t in (0:R)..1,⟪a3 G (Sig 0 t) (K 0 t),Sigt 0 t⟫ =∫ _t in (0:R)..1,(0:R) :=
   ZW fun t ht=>by
    rw[Q6 Kn] at ht;simp[bo t ht]
  simpa[aJ] using this
 exact gH hpos ao aD ap bt ah ae ak hγd hγ'' aE k aI c2 c1
  af ab (fun _ => rfl) ct bh aG bo
end
end Mo358329
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358329.main) := by
  intro h
  have q := h 2 2 le_rfl le_rfl Mo358329.bb Mo358329.fq Mo358329.bb Mo358329.fq
    Mo358329.g4 Mo358329.g4
  exact Mo358329.ix (q.2 Mo358329.io)
