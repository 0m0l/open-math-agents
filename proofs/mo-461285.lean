import OMAStatements.S_mo_461285
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting
namespace Z
open Finset Real Function Sum Metric Filter OMA.S_mo_461285
open scoped Matrix ContDiff Manifold
export Matrix (mul_apply one_apply smul_apply mulVec mul_assoc transpose_mul mulVec_mulVec mulVec_smul mulVec_sub smul_mulVec add_mulVec dotProduct_mulVec det_mul det_smul det_one mul_nonsing_inv conjTranspose_eq_transpose_of_trivial star_eq_conjTranspose IsHermitian toLin')
export Pi (single_apply single)
export EuclideanSpace (inner_eq_star_dotProduct)
export Filter.EventuallyEq (fderiv_eq)
export ContinuousLinearMap (proj)
noncomputable section
abbrev Q:=ℝ
abbrev zK n:=𝓡 n
abbrev iN:(∞:WithTop ℕ∞)≠0:=by simp
abbrev gG:=TopologicalSpace
abbrev gH:=ChartedSpace
abbrev gJ:=NormedAddCommGroup
abbrev gK:=NormedSpace
abbrev zP:=OpenPartialHomeomorph
abbrev zS:=ModelSpace
abbrev zR:=RiemannianMetric
lemma sc{ι α}[AddCommMonoid α]{s:Finset ι}{f g:ι->α}(h:∀x,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl λ x _=>h x
lemma z6{ι α}[AddCommMonoid α]{s:Finset ι}{f g:ι->ι->α}(h:∀x y,f x y=g x y):∑x∈s,∑y∈s,f x y=∑x∈s,∑y∈s,g x y:=sc λ x=>sc (h x)
lemma y2{ι α}[AddCommMonoid α]{s:Finset ι}{f g:ι->ι->ι->α}(h:∀x y z,f x y z=g x y z):∑x∈s,∑y∈s,∑z∈s,f x y z=∑x∈s,∑y∈s,∑z∈s,g x y z:=sc λ x=>z6 (h x)
lemma y3{ι α}[AddCommMonoid α]{s:Finset ι}{f g:ι->ι->ι->ι->α}(h:∀w x y z,f w x y z=g w x y z):∑w∈s,∑x∈s,∑y∈s,∑z∈s,f w x y z=∑w∈s,∑x∈s,∑y∈s,∑z∈s,g w x y z:=sc λ w=>y2 (h w)
abbrev cJ{n}(i:Fin n):=(ContinuousLinearMap.proj (R:=Q) (φ:=λ _:Fin n=>Q) i)
abbrev zM{n:ℕ}{A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B](f:A->B):=mfderiv (zK n) (zK n) f
abbrev zT(n:ℕ){A}[gG A][gH (zS n) A](x:A):=TangentSpace (zK n) x
abbrev zC(n:ℕ){A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B](f:A->B):=ContMDiff (zK n) (zK n) ∞ f
abbrev zO(n:ℕ){A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B](f:A->B):=ContMDiffOn (zK n) (zK n) ∞ f
abbrev zA{n:ℕ}{A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B](f:A->B):=ContMDiffAt (zK n) (zK n) ∞ f
abbrev zD{E}[gJ E][gK Q E]{G}[gJ G][gK Q G](f:E->G):=ContDiffOn Q ∞ f
abbrev zF{E}[gJ E][gK Q E]{G}[gJ G][gK Q G](f:E->G):=ContDiff Q ∞ f
abbrev zG{E}[gJ E][gK Q E]{G}[gJ G][gK Q G](f:E->G):=ContDiffAt Q ∞ f
abbrev zI{E}[gJ E][gK Q E]{G}[gJ G][gK Q G](f:E->G):=DifferentiableAt Q f
abbrev zQ{n}(i:Fin n):Fin n->Q:=Pi.single i 1
abbrev zB{α}[PseudoMetricSpace α]:=Metric.ball (α:=α)
abbrev zU{α}:Set α:=Set.univ
abbrev zE{α}[Preorder α]:=Set.Icc (α:=α)
abbrev z0{α}[gG α](x:α):=nhds x
lemma z1{E}[gJ E][gK Q E]{G}[gJ G][gK Q G]{f:E->G}{x}(h:zG f x):zI f x:=h.differentiableAt iN
lemma z2{E}[gJ E][gK Q E]{G}[gJ G][gK Q G]{f:E->G}{s x}(h:zD f s)(m:s∈z0 x):zI f x:=z1 (h.contDiffAt m)
lemma z3{α}[gG α]{s:Set α}{x}(h:IsOpen s)(m:x∈s):s∈z0 x:=h.mem_nhds m
lemma z4{n:ℕ}{A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B]{f:A->B}{x}(h:zA (n:=n) f x):MDifferentiableAt (zK n) (zK n) f x:=h.mdifferentiableAt iN
lemma z5{E}[gJ E][gK Q E]{G}[gJ G][gK Q G]{f:E->G}{s x}(h:zD f s)(m:s∈z0 x):zG f x:=h.contDiffAt m
lemma z7{α β}[gG α][gG β]{f:α->β}{s:Set α}{t:Set β}(hf:ContinuousOn f s)(hs:IsOpen s)(ht:IsOpen t):IsOpen (s∩f ⁻¹' t):=hf.isOpen_inter_preimage hs ht
lemma z9{E}[gJ E][gK Q E]{f:Q->E}{a b}(h:Continuous f):IntervalIntegrable f MeasureTheory.volume a b:=h.intervalIntegrable a b
abbrev gI(n:ℕ)(M)[gG M][gH (zS n) M]:=IsManifold (zK n) ∞ M
abbrev gC:=ProperSpace
abbrev gD:=ConnectedSpace
abbrev gE:=T2Space
abbrev gF:=SimplyConnectedSpace
abbrev gL:=SecondCountableTopology
abbrev gM:=LocallyPathConnectedSpace
abbrev gO:=unitInterval
abbrev gP:=DifferentiableOn
abbrev gQ:=OpenPartialHomeomorph.refl
alias gR:=IsManifold.subset_maximalAtlas
alias gS:=contMDiffAt_symm_of_mem_maximalAtlas
alias gT:=contMDiffAt_of_mem_maximalAtlas
alias gU:=contMDiffOn_symm_of_mem_maximalAtlas
alias gV:=contMDiffOn_of_mem_maximalAtlas
alias gW:=contMDiffAt_iff_contDiffAt
alias gY:=contMDiff_id
alias gZ:=DFunLike.congr_fun
alias g0:=FunLike.coe_smul
alias g2:=eventually_of_mem
alias g3:=mem_of_superset
alias g4:=mem_ball_self
alias g5:=mem_ball
alias g6:=isOpen_ball
alias g7:=ball_subset_ball
alias g8:=mem_of_mem_erase
alias g9:=ne_of_mem_erase
alias hE:=mem_erase
alias hQ:=add_sum_erase
alias h5:=noncommProd_insert_of_notMem
alias h6:=Finset.sum_apply
alias h7:=mem_filter
alias h8:=ContinuousLinearEquiv.symm_apply_apply
alias h9:=ContinuousLinearEquiv.apply_symm_apply
alias ia:=ContinuousLinearEquiv.coe_coe
alias ib:=ContinuousLinearMap.comp_apply
alias ic:=ContinuousLinearMap.proj_apply
alias ie:=ContinuousLinearMap.id_apply
alias ig:=ContinuousLinearMap.coe_coe
alias ii:=ContinuousLinearMap.smulRight_apply
alias ij:=ContinuousLinearMap.ext
alias ik:=ContinuousMap.norm_coe_le_norm
alias io:=ContinuousMap.norm_le
alias ip:=ContinuousMap.ext
alias iq:=LinearMap.compl₁₂_apply
alias ir:=LinearMap.injective_iff_surjective
alias it:=Equiv.symm_apply_apply
alias iu:=Matrix.eq_zero_of_mulVec_eq_zero
alias iv:=Matrix.posDef_iff_dotProduct_mulVec
alias iw:=Matrix.mem_unitaryGroup_iff'
alias ix:=Matrix.transpose_nonsing_inv
alias iy:=Matrix.transpose_smul
alias iz:=Matrix.transpose_apply
alias iA:=Matrix.transpose_mul
alias iB:=Matrix.smul_apply
alias iC:=Matrix.mul_apply
alias iD:=Matrix.one_apply
alias iE:=Matrix.mul_assoc
alias iF:=Matrix.mul_one
alias iG:=Matrix.one_mul
alias iH:=Matrix.smul_mul
alias iI:=Matrix.mul_smul
alias iJ:=Matrix.mulVec_mulVec
alias iK:=Matrix.mulVec_smul
alias iL:=Matrix.mulVec_add
alias iM:=Matrix.mulVec_sub
alias iO:=Matrix.smul_mulVec
alias iP:=Matrix.one_mulVec
alias iQ:=Matrix.mulVec_single_one
alias iR:=Matrix.det_mul
alias iS:=Matrix.mul_nonsing_inv
alias iT:=Matrix.nonsing_inv_mul
alias iU:=Matrix.inv_eq_right_inv
alias iV:=Pi.smul_apply
alias iW:=Pi.add_apply
alias iX:=Pi.sub_apply
alias iY:=Pi.zero_apply
alias iZ:=Metric.mem_nhds_iff
alias i3:=mem_sphere_zero_iff_norm
alias i4:=mem_ball_zero_iff
alias i5:=isOpen_iff_mem_nhds
alias i6:=DifferentiableAt.fun_sum
alias i7:=HasFDerivAt.fun_sum
alias i8:=HasDerivWithinAt.fun_sum
alias i9:=ContDiffOn.sum
alias ja:=ContDiff.sum
alias jb:=ContMDiffAt.comp
alias jc:=Continuous.subtype_mk
alias jd:=Path.Homotopic.Quotient.trans_assoc
alias je:=Path.Homotopic.Quotient.eq
alias jf:=simply_connected_iff_paths_homotopic'
alias jg:=Set.Icc_subset_Icc_right
alias jh:=Set.inter_subset_left
alias ji:=Finset.induction_on
alias jj:=intervalIntegral.integral_hasDerivAt_right
alias jk:=intervalIntegral.integral_const_mul
alias jl:=intervalIntegral.integral_smul
alias jm:=intervalIntegral.integral_mono_on
alias jn:=intervalIntegral.norm_integral_le_integral_norm
alias jo:=Subtype.ext
alias jp:=Prod.ext
alias jq:=Fin.ext
alias jr:=Subsingleton.elim
alias js:=sum_congr
alias jt:=sum_comm
alias ju:=mul_sum
alias jv:=sum_mul
alias jw:=sum_add_distrib
alias jx:=sum_sub_distrib
alias jy:=sum_neg_distrib
alias jz:=sum_const_zero
alias jA:=sum_ite_eq'
alias jB:=sum_ite_eq
alias jC:=sum_eq_zero_iff_of_nonneg
alias jD:=sum_eq_zero
alias jE:=sum_nonneg
alias jF:=mem_univ
alias jG:=congrArg
alias jH:=congr_fun₂
alias jI:=congr_fun
alias jJ:=mem_chart_source
alias jK:=chart_mem_atlas
alias jL:=mfderiv_comp
alias jM:=mfderiv_eq_fderiv
alias jN:=mfderiv_id
alias jO:=hasFDerivAt_id
alias jP:=hasFDerivAt_const
alias jQ:=hasFDerivAt_apply
alias jR:=hasFDerivAt_fst
alias jS:=hasFDerivAt_snd
alias jT:=contDiffOn_pi
alias jU:=contDiff_pi
alias jV:=contDiff_apply
alias jW:=contDiffOn_const
alias jX:=contDiffAt_const
alias jY:=contDiff_const
alias jZ:=contDiff_id
alias j0:=contDiffOn_id
alias j3:=contDiffOn_fst
alias j4:=contDiffOn_snd
alias j5:=contDiff_fst
alias j6:=contDiff_snd
alias j7:=continuous_const
alias j8:=continuous_apply
alias j9:=continuous_id
alias ka:=continuousOn_pi
alias kb:=continuous_pi
alias kc:=continuous_finsetSum
alias kd:=continuousOn_finsetSum
alias ke:=continuous_subtype_val
alias kf:=continuous_fst
alias kg:=continuous_snd
alias kh:=differentiableAt_const
alias ki:=differentiableAt_id
alias kj:=differentiableAt_apply
alias kk:=smul_eq_mul
alias kl:=smul_smul
alias km:=one_smul
alias kn:=mul_assoc
alias ko:=mul_comm
alias kp:=mul_add
alias kq:=add_mul
alias kr:=mul_sub
alias ks:=sub_mul
alias kt:=one_mul
alias ku:=mul_one
alias kv:=zero_mul
alias kw:=mul_zero
alias kx:=add_zero
alias ky:=zero_add
alias kz:=sub_zero
alias kA:=sub_self
alias kB:=add_sub_cancel_left
alias kC:=add_sub_cancel_right
alias kD:=sub_eq_zero
alias kE:=sub_ne_zero
alias kF:=mul_eq_zero
alias kG:=sq_eq_zero_iff
alias kH:=neg_mul
alias kI:=mul_neg
alias kJ:=div_eq_mul_inv
alias kK:=mul_inv_cancel₀
alias kL:=inv_mul_cancel₀
alias kM:=inv_inv
alias kN:=inv_pos
alias kO:=ite_mul
alias kP:=mul_ite
alias kQ:=if_pos
alias kR:=if_neg
alias kS:=sq_pos_of_pos
alias kT:=sq_nonneg
alias kU:=mul_pow
alias kV:=div_pow
alias kW:=mul_pos
alias kX:=div_pos
alias kY:=add_pos_of_pos_of_nonneg
alias kZ:=mul_nonneg
alias k0:=mul_le_mul_of_nonneg_left
alias k5:=mul_le_mul_of_nonneg_right
alias k6:=min_le_left
alias k7:=min_le_right
alias k8:=lt_min
alias k9:=le_max_left
alias la:=le_max_right
alias lb:=abs_of_nonneg
alias lc:=real_inner_self_eq_norm_sq
alias ld:=norm_nonneg
alias lf:=norm_pos_iff
alias lg:=norm_smul
alias lh:=zero_lt_one
alias li:=zero_le_one
alias lk:=two_pos
alias ll:=ne_of_gt
alias ln:=le_rfl
alias lo:=lt_of_lt_of_le
alias lp:=lt_of_le_of_lt
alias lq:=map_smul
alias lr:=map_add
alias ls:=map_zero
alias lu:=map_sum
alias lv:=isOpen_univ
alias lw:=isPreconnected_univ
abbrev lx{α}[gG α](s:Set α):=IsOpen s
abbrev ly{E}[gJ E][gK Q E](f:Q->E):=HasDerivWithinAt f
abbrev lz{E}[gJ E][gK Q E]{F}[gJ F][gK Q F](f:E->F):=HasFDerivAt (𝕜:=Q) f
abbrev lA{α β}[gG α][gG β](f:α->β):=ContinuousOn f
abbrev lB{α β}[gG α][gG β](f:α->β):=Continuous f
abbrev lC{n α}[DecidableEq n][Zero α](d:n->α):=Matrix.diagonal d
abbrev lD(R α β)[Semiring R][gG α][AddCommMonoid α][Module R α][gG β][AddCommMonoid β][Module R β]:=ContinuousLinearMap.fst R α β
abbrev lE(R α β)[Semiring R][gG α][AddCommMonoid α][Module R α][gG β][AddCommMonoid β][Module R β]:=ContinuousLinearMap.snd R α β
abbrev lF(R α)[Semiring R][gG α][AddCommMonoid α][Module R α]:=ContinuousLinearMap.id R α
abbrev lG{X}[gG X]{a b:X}(p:Path a b):=Path.Homotopic.Quotient.mk p
abbrev lH{α}[MeasureTheory.MeasureSpace α]:=MeasureTheory.volume (α:=α)
abbrev lI{n:ℕ}{M}[gG M][gH (zS n) M](g:zR n M):=IsHomogeneousRiemannian g
abbrev lJ{n:ℕ}{A}[gG A][gH (zS n) A]{B}[gG B][gH (zS n) B](a:zR n A)(b:zR n B):=IsRiemannianIsometry a b
abbrev lK{n:ℕ}{M}[gG M][gH (zS n) M](g:zR n M):=isometryGroup g
abbrev lL{n:ℕ}{M}[gG M][gH (zS n) M](g:zR n M):=conformalGroup g
alias lM:=Real.norm_eq_abs
alias lN:=Real.mul_self_sqrt
alias lO:=Path.trans_apply
alias lP:=Filter.inter_mem
alias lQ:=Metric.thickening_subset_cthickening
alias lR:=Metric.self_subset_cthickening
alias lS:=ContinuousMap.dist_apply_le_dist
alias lT:=ContinuousMap.add_apply
alias lU:=single_le_sum
alias lV:=mul_le_one₀
alias lW:=smul_mul_assoc
alias lX:=hasDerivAt_inv
alias lY:=mul_le_of_le_one_left
alias lZ:=Fin.sum_univ_castSucc
alias l0:=Fin.snoc_last
alias l3:=Fin.snoc_castSucc
alias l4:=Fintype.card_fin
alias l5:=Fintype.sum_sum_type
alias l6:=mul_smul_comm
alias l7:=contDiffAt_id
alias l8:=innerSL_apply_apply
alias l9:=smul_right_injective
alias ma:=mul_right_cancel₀
alias mb:=sq_eq_sq₀
alias mc:=eq_neg_of_add_eq_zero_right
alias md:=isCompact_range
alias me:=contMDiffAt_iff
alias mf:=pow_succ
alias mg:=dif_pos
alias mh:=dif_neg
alias mi:=Nat.factorial_ne_zero
alias mj:=Nat.factorial_succ
alias ml:=Set.mem_preimage
alias mm:=Set.mem_univ
alias mn:=hasDerivAt_iff_hasFDerivAt
alias mo:=div_le_div_of_nonneg_right
alias mq:=dist_eq_norm
alias mr:=isOpen_lt
alias ms:=Complex.add_im
alias mu:=Complex.sub_re
lemma fl{n}(f₁ f₂ f₃ f₄:Fin n->Q)(c:Q):(∑p,f₁ p)*(∑q,f₂ q)*(∑r,f₃ r)*(∑s,f₄ s)*c=∑p,∑q,∑r,∑s,f₁ p*f₂ q*f₃ r*f₄ s*c:=by
 simp only[jv];refine sc λ p=>?_
 have h1(a:Q) (g:Fin n->Q) (x y z:Q):a*(∑q,g q)*x*y*z=∑q,a*g q*x*y*z:=by rw[ju];simp only[jv]
 rw[h1];refine sc λ q=>?_
 have h2(a:Q) (g:Fin n->Q) (y z:Q):a*(∑r,g r)*y*z=∑r,a*g r*y*z:=by rw[ju];simp only[jv]
 rw[h2];refine sc λ r=>?_
 rw[ju,jv]
abbrev ai(n:ℕ):=Fin n->Q
abbrev aL(n:ℕ):=Matrix (Fin n) (Fin n) Q
abbrev zJ:=zE (0:Q) 1
abbrev y1(n:ℕ):=ai n × ai n
abbrev y4(n:ℕ):=Set (ai n)
abbrev y5(n:ℕ):=ai n->aL n
abbrev y6(n:ℕ):=ai n->ai n
abbrev y7(n:ℕ):=ai n->Q
abbrev y8(n:ℕ):=zS n→L[Q] zS n
abbrev y9(n:ℕ):=Fin n->Fin n->Fin n->ai n
def pd{n}{F}[gJ F][gK Q F](i:Fin n)(f:ai n->F)(x:ai n):F:=fderiv Q f x (zQ i)
lemma bW{n}{F}[gJ F][gK Q F]{f:ai n->F}{U:y4 n}(d:lx U)(h:zD f U)(i:Fin n):zD (pd i f) U:=(h.fderiv_of_isOpen d (by simp)).clm_apply jW
lemma fx{n}{F}[gJ F][gK Q F]{f:ai n->F}{x:ai n}(d:zG f x)(i:Fin n):zG (pd i f) x:=((d.fderiv_right (m:=∞) (by simp)).clm_apply jX)
lemma dd{n}{F}[gJ F][gK Q F]{f g:ai n->F}{x:ai n}(d:zI f x)(h:zI g x)(i:Fin n):pd i (λ y=>f y+g y) x=pd i f x+pd i g x:=by simp[pd,fderiv_fun_add d h]
lemma cB{n}{F}[gJ F][gK Q F]{f g:ai n->F}{x:ai n}(d:zI f x)(h:zI g x)(i:Fin n):pd i (λ y=>f y-g y) x=pd i f x-pd i g x:=by simp[pd,fderiv_fun_sub d h]
lemma fv{n}{F}[gJ F][gK Q F]{f:ai n->F}{x:ai n}(i:Fin n):pd i (λ y=> -f y) x= -pd i f x:=by simp[pd,fderiv_fun_neg]
lemma a2{n}{f g:y7 n}{x:ai n}(d:zI f x)(j:zI g x)(i:Fin n):pd i (λ y=>f y*g y) x=pd i f x*g x+f x*pd i g x:=by have h:=jG (λ L=>L (zQ i)) (fderiv_fun_mul d j);simp only[pd,FunLike.coe_add,g0,iW,iV,kk]at h ⊢;linarith
lemma aE{n}{f:y7 n}{x:ai n}(c:Q)(d:zI f x)(i:Fin n):pd i (λ y=>c*f y) x=c*pd i f x:=by simpa[pd]using jG (λ L=>L (zQ i)) (fderiv_const_mul d c)
lemma b7{n}{F}[gJ F][gK Q F](c:F)(i:Fin n)(x:ai n):pd i (λ _=>c) x=0:=by simp[pd]
lemma bc{n}{j}(s:Finset j){f:j->y7 n}{x:ai n}(h:∀a∈s,zI (f a) x)(i:Fin n):pd i (λ y=>∑a∈s,f a y) x=∑a∈s,pd i (f a) x:=by
 classical
 induction s using ji with
 | empty=>simp[pd]
 | @insert a s ha ih=>
  simp only[sum_insert ha]
  rw[dd (h a (mem_insert_self a s)) (i6 λ b d=>h b (mem_insert_of_mem d)),ih λ b d=>h b (mem_insert_of_mem d)]
lemma fZ{n}{u:y7 n}{x:ai n}(j:zI u x)(i:Fin n):pd i (λ y=>exp (u y)) x=exp (u x)*pd i u x:=by
 have h:=(Real.hasStrictDerivAt_exp (u x)).hasDerivAt.comp_hasFDerivAt x j.hasFDerivAt;have d:pd i (exp∘u) x=exp (u x)*pd i u x:=by simpa[pd]using jG (λ L=>L (zQ i)) h.fderiv
 exact d
lemma dt{n}{F}[gJ F][gK Q F]{f:ai n->F}{x:ai n}(o:zG f x)(i j:Fin n):pd i (pd j f) x=pd j (pd i f) x:=by have l:ContDiffAt Q 2 f x:=o.of_le (WithTop.coe_le_coe.mpr le_top);have h:=((l.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt;have k:pd i (pd j f) x=fderiv Q (fderiv Q f) x (zQ i) (zQ j):=jG (λ L=>L (zQ i)) (((ContinuousLinearMap.apply Q F (zQ j)).hasFDerivAt.comp x h).fderiv);have d:pd j (pd i f) x=fderiv Q (fderiv Q f) x (zQ j) (zQ i):=jG (λ L=>L (zQ j)) (((ContinuousLinearMap.apply Q F (zQ i)).hasFDerivAt.comp x h).fderiv);rw[k,d];exact l.isSymmSndFDerivAt (by simp) (zQ i) (zQ j)
lemma fi{n}{F}[gJ F][gK Q F]{f:ai n->F}{x:ai n}(v:ai n):fderiv Q f x v=∑i:Fin n,v i•pd i f x:=by
 conv_lhs=>rw[show v=∑i:Fin n,v i•zQ i by
  ext j;simp[single_apply]]
 simp[pd,map_sum,map_smul]
lemma dX{n m}{f:y7 m}{d:ai n->ai m}{x:ai n}(l:zI f (d x))(h:zI d x)(i:Fin n):pd i (f∘d) x=∑a:Fin m,pd i (λ y=>d y a) x*pd a f (d x):=by
 have j:fderiv Q (f∘d) x (zQ i)=fderiv Q f (d x) (fderiv Q d x (zQ i)):=by rw[fderiv_comp x l h];rfl
 dsimp[pd]at j ⊢;rw[j,fi];refine sc λ a=>?_
 have k:fderiv Q (λ y=>d y a) x (zQ i)=(fderiv Q d x (zQ i)) a:=by
  have:=((cJ a).hasFDerivAt.comp x
   h.hasFDerivAt).fderiv
  exact jG (λ L=>L (zQ i)) this
 simp[pd,k,smul_eq_mul]
structure ag{n:ℕ}(U:y4 n)(g:y5 n):Prop where
 isOpen:lx U
 smooth:zD (λ x i j=>g x i j) U
 posDef:∀x∈U,(g x).PosDef
lemma ag.symm{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(i j:Fin n):g x i j=g x j i:=jH (d.posDef x h).1.eq j i
lemma ag.f8{n}{U:y4 n}{g}(d:ag U g)(i j:Fin n):zD (λ x=>g x i j) U:=(jT.mp ((jT.mp d.smooth) i)) j
lemma ag.gf{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(i j:Fin n):zG (λ y=>g y i j) x:=(d.f8 i j).contDiffAt (z3 d.isOpen h)
lemma ag.det_pos{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U):0<(g x).det:=(d.posDef x h).det_pos
lemma ag.isUnit{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U):IsUnit (g x):=(Matrix.isUnit_iff_isUnit_det _).mpr (d.det_pos h).ne'.isUnit
lemma de{n}{U:y4 n}{A:y5 n}(k:∀i j,zD (λ x=>A x i j) U):zD (λ x=>(A x).det) U:=by
 simp only[Matrix.det_apply'];refine i9 λ h _=>jW.mul ?_
 have d:∀s:Finset (Fin n),zD (λ x=>∏i∈s,A x (h i) i) U:=by
  intro s;induction s using ji with
  | empty=>simpa using jW
  | @insert i s hi ih=>simpa[prod_insert hi]using(k (h i) i).mul ih
 exact d univ
lemma dy{n}{U:y4 n}{A:y5 n}(B:∀i j,zD (λ x=>A x i j) U)(k:∀x∈U,(A x).det≠0)(i j:Fin n):zD (λ x=>(A x)⁻¹ i j) U:=by
 have d x:(A x)⁻¹ i j=(A x).adjugate i j/(A x).det:=by simp[Matrix.inv_def,div_eq_inv_mul]
 simp only[d,Matrix.adjugate_apply]
 have r:zD (λ x=>(Matrix.updateRow (A x) j (zQ i)).det) U:=by
  refine de λ a b=>?_
  simp only[Matrix.updateRow_apply];by_cases D:a=j
  · subst D;exact jW (c:=(if b=i then (1:Q)else 0))|>.congr λ _ _=>by simp[single_apply]
  · simpa[D]using B a b
 have l:zD (λ x=>((A x).det)⁻¹) U:=λ x J=>by
  have H:=k x J
  have o:zG (λ t:Q=>(if 0<(A x).det then 1 else -1)*exp (-log ((if 0<(A x).det then 1 else -1)*t))) ((A x).det):=by
   have K:0<(if 0<(A x).det then (1:Q)else -1)*(A x).det:=by
    rcases lt_or_gt_of_ne H with h | h
    · simp[not_lt.mpr h.le];linarith
    · simp[h]
   exact jX.mul (contDiff_exp.contDiffAt.comp _ ((contDiffAt_log.mpr K.ne').comp _ (jX.mul l7)).neg)
  have v:(λ t:Q=>(if 0<(A x).det then 1 else -1)*exp (-log ((if 0<(A x).det then 1 else -1)*t)))=ᶠ[z0 ((A x).det)]
    Inv.inv:=by
   rcases lt_or_gt_of_ne H with h | h
   · filter_upwards[gt_mem_nhds h]with t ht
     have z:=neg_pos.mpr ht;rw[kR (not_lt.mpr h.le),show(-1:Q)*t= -t by ring,exp_neg,exp_log z];change(-1:Q)*(-t)⁻¹=t⁻¹;rw[inv_neg];ring
   · filter_upwards[lt_mem_nhds h]with t ht
     simp[h,exp_neg,exp_log ht]
  exact(o.congr_of_eventuallyEq v.symm).comp_contDiffWithinAt x (de B x J)
 exact(r.mul l).congr λ x _=>by simp[div_eq_mul_inv]
def au{n}(g:y5 n)(x:ai n):aL n:=(g x)⁻¹
lemma ag.gh{n}{U:y4 n}{g}(d:ag U g)(i j:Fin n):zD (λ x=>au g x i j) U:=dy d.f8 (λ _ h=>(d.det_pos h).ne') i j
lemma ag.gz{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(i j:Fin n):zG (λ y=>au g y i j) x:=(d.gh i j).contDiffAt (z3 d.isOpen h)
lemma ag.gp{n}{U:y4 n}{g}(d:ag U g){x}(k:x∈U)(i j:Fin n):au g x i j=au g x j i:=by
 have h:((g x)⁻¹)ᵀ=(g x)⁻¹:=by rw[ix];congr 1;exact(d.posDef x k).1.eq
 exact jH h j i
lemma ag.gk{n}{U:y4 n}{g}(d:ag U g){x}(k:x∈U)(i j:Fin n):∑a,g x i a*au g x a j=if i=j then 1 else 0:=by have h:=jH (iS (g x) (d.det_pos k).ne'.isUnit) i j;simpa[au,mul_apply,one_apply]using h
lemma ag.gl{n}{U:y4 n}{g}(d:ag U g){x}(k:x∈U)(i j:Fin n):∑a,au g x i a*g x a j=if i=j then 1 else 0:=by have h:=jH (iT (g x) (d.det_pos k).ne'.isUnit) i j;simpa[au,mul_apply,one_apply]using h
lemma ag.gA{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(k i j:Fin n):pd k (λ y=>au g y i j) x= -∑a,∑b,au g x i a*pd k (λ y=>g y a b) x*au g x b j:=by
 have o a:pd k (λ y=>∑b,g y a b*au g y b j) x=0:=by
  have l:(λ y=>∑b,g y a b*au g y b j)=ᶠ[z0 x]
    λ _=>(if a=j then (1:Q)else 0):=
   g2 (z3 d.isOpen h) λ y A=>d.gk A a j
  simp[pd,l.fderiv_eq]
 have r a:∑b,pd k (λ y=>g y a b) x*au g x b j+∑b,g x a b*pd k (λ y=>au g y b j) x=0:=by have:=o a;rw[bc univ (f:=λ b y=>g y a b*au g y b j) (λ b _=>((z1 (d.gf h a b))).mul ((z1 (d.gz h b j))))]at this;simp only[λ b=>a2 ((z1 (d.gf h a b))) ((z1 (d.gz h b j))) k,jw]at this;exact this
 have v:∑a,au g x i a*(∑b,g x a b*pd k (λ y=>au g y b j) x)=pd k (λ y=>au g y i j) x:=by
  calc
   ∑a,au g x i a*∑b,g x a b*pd k (λ y=>au g y b j) x
    =∑b,(∑a,au g x i a*g x a b)*pd k (λ y=>au g y b j) x:=by simp_rw[ju,jv,kn];exact jt
   _=pd k (λ y=>au g y i j) x:=by simp only[d.gl h,kO,kt,kv,jB,jF,↓reduceIte]
 rw[<-v];have z a:=mc (r a);simp_rw[z,kI,jy,ju,kn]
def ab{n}(g:y5 n)(x:ai n)(m i j:Fin n):Q:=(1/2:Q)*∑a,au g x m a*(pd i (λ y=>g y j a) x+pd j (λ y=>g y i a) x-pd a (λ y=>g y i j) x)
lemma fW{n}(g:y5 n)(x:ai n)(m i j:Fin n)(h:∀y,g y i j=g y j i):ab g x m i j=ab g x m j i:=by simp only[ab,h];congr 1;refine sc λ a=>by ring
lemma ag.f7{n}{U:y4 n}{g}(k:ag U g){x}(l:x∈U)(m i j:Fin n):ab g x m i j=ab g x m j i:=by
 have d:(λ y=>g y i j)=ᶠ[z0 x] (λ y=>g y j i):=g2 (z3 k.isOpen l) λ y o=>k.symm o i j;have h a:pd a (λ y=>g y i j) x=pd a (λ y=>g y j i) x:=by simp[pd,d.fderiv_eq]
 simp only[ab,h];congr 1;refine sc λ a=>by ring
lemma ag.f5{n}{U:y4 n}{g}(d:ag U g)(m i j:Fin n):zD (λ x=>ab g x m i j) U:=jW.mul<|i9 λ a _=>(d.gh m a).mul<|((bW d.isOpen (d.f8 j a) i).add (bW d.isOpen (d.f8 i a) j)).sub
 (bW d.isOpen (d.f8 i j) a)
lemma ag.f6{n}{U:y4 n}{g}(l:ag U g){x}(v:x∈U)(k i j:Fin n):pd k (λ y=>g y i j) x=∑m,(ab g x m k i*g x m j+ab g x m k j*g x m i):=by
 have z p a b:pd p (λ y=>g y a b) x=pd p (λ y=>g y b a) x:=by have o:(λ y=>g y a b)=ᶠ[z0 x] (λ y=>g y b a):=g2 (z3 l.isOpen v) λ y A=>l.symm A a b;simp[pd,o.fderiv_eq]
 have d p q r:∑m,ab g x m p q*g x m r=(1/2:Q)*(pd p (λ y=>g y q r) x+pd q (λ y=>g y p r) x -
   pd r (λ y=>g y p q) x):=by
  dsimp only[ab]
  have h:(∑m,(1/2:Q)*(∑a,au g x m a*(pd p (λ y=>g y q a) x+pd q (λ y=>g y p a) x-pd a (λ y=>g y p q) x))*g x m r)=(1/2:Q)*∑a,(∑m,g x r m*au g x m a)*(pd p (λ y=>g y q a) x+pd q (λ y=>g y p a) x-pd a (λ y=>g y p q) x):=by
   calc
    _=∑m,∑a,(1/2:Q)*(au g x m a*(pd p (λ y=>g y q a) x+pd q (λ y=>g y p a) x-pd a (λ y=>g y p q) x)*g x m r):=sc λ m=>by rw[kn,jv,ju]
    _=_:=by
     rw[ju,jt];refine sc λ a=>?_
     rw[jv,ju];refine sc λ m=>?_
     rw[l.symm v r m];ring
  rw[h];simp[l.gk v]
 rw[jw,d k i j,d k j i,z k j i];ring
lemma ag.gj{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(k i j:Fin n):pd k (λ y=>au g y i j) x= -∑m,(ab g x i k m*au g x m j+ab g x j k m*au g x i m):=by
 rw[d.gA h k i j];simp only[d.f6 h k];congr 1
 have l:∑a,∑b,au g x i a*(∑m,ab g x m k a*g x m b)*au g x b j=∑m,ab g x j k m*au g x i m:=by
  calc
    _=∑a,∑m,au g x i a*ab g x m k a*(∑b,g x m b*au g x b j):=by
     refine sc λ a=>?_
     calc
      ∑b,au g x i a*(∑m,ab g x m k a*g x m b)*au g x b j
       =∑b,∑m,au g x i a*ab g x m k a*(g x m b*au g x b j):=sc λ b=>by rw[ju,jv];exact sc λ m=>by ring
    _=_:=by rw[jt];exact sc λ m=>by rw[<-ju]
   _=∑m,ab g x j k m*au g x i m:=by simp only[d.gk h,kP,ku,kw,jA,jF,↓reduceIte];exact sc λ m=>ko _ _
 have o:∑a,∑b,au g x i a*(∑m,ab g x m k b*g x m a)*au g x b j=∑m,ab g x i k m*au g x m j:=by
  calc
    _=∑b,∑m,(∑a,au g x i a*g x a m)*(ab g x m k b*au g x b j):=by
     rw[jt];refine sc λ b=>?_
     calc
      ∑a,au g x i a*(∑m,ab g x m k b*g x m a)*au g x b j
       =∑a,∑m,(au g x i a*g x a m)*(ab g x m k b*au g x b j):=sc λ a=>by rw[ju,jv];exact sc λ m=>by rw[d.symm h m a];ring
    _=_:=by rw[jt];exact sc λ m=>by rw[<-jv]
   _=∑m,ab g x i k m*au g x m j:=by simp only[d.gl h,kO,kt,kv,jB,jF,↓reduceIte]
 calc
  ∑a,∑b,au g x i a*(∑m,(ab g x m k a*g x m b+ab g x m k b*g x m a))*au g x b j
   =(∑a,∑b,au g x i a*(∑m,ab g x m k a*g x m b)*au g x b j)+(∑a,∑b,au g x i a*(∑m,ab g x m k b*g x m a)*au g x b j):=by simp_rw[jw,kp,kq,jw]
  _=∑m,(ab g x i k m*au g x m j+ab g x j k m*au g x i m):=by rw[l,o,jw,add_comm]
def aq{n}(g:y5 n)(x:ai n)(l i j k:Fin n):Q:=pd i (λ y=>ab g y l j k) x-pd j (λ y=>ab g y l i k) x+∑m,(ab g x l i m*ab g x m j k - ab g x l j m*ab g x m i k)
def az{n}(g:y5 n)(x:ai n)(i j k l:Fin n):Q:=∑m,g x l m*aq g x m i j k
def c8{n}(g:y5 n)(x:ai n):aL n:=λ j k=>∑i,aq g x i i j k
def aF{n}(g:y5 n)(x:ai n):Q:=∑j,∑k,au g x j k*c8 g x j k
def af{n}(g:y5 n)(x:ai n):aL n:=λ j k=>((n:Q)-2)⁻¹*(c8 g x j k-(2*((n:Q)-1))⁻¹*aF g x*g x j k)
def ae{n}(g:y5 n)(x:ai n):aL n:=λ l i=>∑a,au g x l a*af g x a i
def cf{n}(g:y5 n)(x:ai n)(l i j k:Fin n):Q:=aq g x l i j k -
 ((if l=i then 1 else 0)*af g x j k - (if l=j then 1 else 0)*af g x i k+ae g x l i*g x j k - ae g x l j*g x i k)
def aK{n}(g:y5 n)(x:ai n)(i j k:Fin n):Q:=pd i (λ y=>af g y j k) x -
 ∑m,(ab g x m i j*af g x m k+ab g x m i k*af g x j m)
def bl{n}(g:y5 n)(x:ai n)(i j k:Fin n):Q:=aK g x i j k-aK g x j i k
def bk{n}(g:y5 n)(x:ai n):Q:=∑i,∑j,∑k,∑l,∑a,∑b,∑c,∑d,au g x i a*au g x j b*au g x k c*g x l d*cf g x l i j k*cf g x d a b c
def a4{n}(g:y5 n)(x:ai n):Q:=∑i,∑j,∑k,∑a,∑b,∑c,au g x i a*au g x j b*au g x k c*bl g x i j k*bl g x a b c
def be{n}(g:y5 n)(x:ai n)(p l i j k:Fin n):Q:=pd p (λ y=>aq g y l i j k) x+∑m,(ab g x l p m*aq g x m i j k - ab g x m p i*aq g x l m j k - ab g x m p j*aq g x l i m k - ab g x m p k*aq g x l i j m)
def am{n}(u:y7 n)(g:y5 n)(x:ai n):aL n:=exp (2*u x)•g x
lemma ag.gB{n}{U:y4 n}{g}{u:y7 n}(d:ag U g)(k:zD u U):ag U (am u g)where
 isOpen:=d.isOpen
 smooth:=jT.mpr λ i=>jT.mpr λ j=>(contDiff_exp.comp_contDiffOn (jW.mul k)).mul (d.f8 i j)
 posDef x hx:=iv.mpr
  ⟨by simp[am,IsHermitian];exact(d.posDef x hx).1.eq,λ v l=>by have h:=(iv.mp (d.posDef x hx)).2 l;simpa[am,smul_mulVec,dotProduct_smul,smul_eq_mul]using kW (exp_pos (2*u x)) h⟩
lemma eh{n}{U:y4 n}{g}(k:ag U g)(u:y7 n){x}(l:x∈U)(i j:Fin n):au (am u g) x i j=exp (-2*u x)*au g x i j:=by
 have h:am u g x*(exp (-2*u x)•au g x)=1:=by rw[am,au,iH,iI,kl,<-exp_add,show 2*u x+ -2*u x=0 by ring,exp_zero,km];exact iS _ (k.det_pos l).ne'.isUnit
 have d:au (am u g) x=exp (-2*u x)•au g x:=iU h;simp[d]
lemma cK{n}{U:y4 n}{g}{u:y7 n}(h:ag U g)(A:zD u U){x}(k:x∈U)(m i j:Fin n):ab (am u g) x m i j=ab g x m i j+pd i u x*(if m=j then 1 else 0)+pd j u x*(if m=i then 1 else 0)-g x i j*∑a,au g x m a*pd a u x:=by
 have d:=(z2 A (z3 h.isOpen k));have v:zI (λ y=>exp (2*u y)) x:=differentiable_exp.differentiableAt.comp x (d.const_mul 2)
 have o p q r:pd p (λ y=>am u g y q r) x=exp (2*u x)*(pd p (λ y=>g y q r) x+2*pd p u x*g x q r):=by
  change pd p (λ y=>exp (2*u y)*g y q r) x=_
  rw[a2 v ((z1 (h.gf k q r))),fZ (d.const_mul 2),aE 2 d];ring
 simp only[ab,eh h u k,o];have l:exp (-2*u x)*exp (2*u x)=1:=by rw[<-exp_add];norm_num
 have z:(1/2:Q)*∑a,exp (-2*u x)*au g x m a*(exp (2*u x)*(pd i (λ y=>g y j a) x+2*pd i u x*g x j a)+exp (2*u x)*(pd j (λ y=>g y i a) x+2*pd j u x*g x i a) -
    exp (2*u x)*(pd a (λ y=>g y i j) x+2*pd a u x*g x i j))=
   (1/2:Q)*∑a,au g x m a*(pd i (λ y=>g y j a) x+pd j (λ y=>g y i a) x-pd a (λ y=>g y i j) x)+
   pd i u x*(∑a,au g x m a*g x a j)+
   pd j u x*(∑a,au g x m a*g x a i) -
   g x i j*∑a,au g x m a*pd a u x:=by
  simp_rw[ju]
  have:∀a,exp (-2*u x)*au g x m a*(exp (2*u x)*(pd i (λ y=>g y j a) x+2*pd i u x*g x j a)+exp (2*u x)*(pd j (λ y=>g y i a) x+2*pd j u x*g x i a) -
     exp (2*u x)*(pd a (λ y=>g y i j) x+2*pd a u x*g x i j))=
    (exp (-2*u x)*exp (2*u x))*(au g x m a*(pd i (λ y=>g y j a) x+pd j (λ y=>g y i a) x-pd a (λ y=>g y i j) x)+2*(pd i u x*(au g x m a*g x a j))+2*(pd j u x*(au g x m a*g x a i)) -
     2*(g x i j*(au g x m a*pd a u x))):=λ a=>by
   rw[h.symm k j a,h.symm k i a];ring
  simp only[this,l,kt,jx,jw,<-ju];ring
 rw[z,h.gl k m j,h.gl k m i]
def bt{n}(g:y5 n)(u:y7 n)(x:ai n)(j k:Fin n):Q:= -(pd j (pd k u) x-∑m,ab g x m j k*pd m u x)+pd j u x*pd k u x -
 (1/2:Q)*(∑a,∑b,au g x a b*pd a u x*pd b u x)*g x j k
lemma fA{n}{U:y4 n}{g}{u:y7 n}(d:ag U g)(i:zD u U){x}(h:x∈U)(j k:Fin n):bt g u x j k=bt g u x k j:=by simp only[bt,dt ((z5 i (z3 d.isOpen h))) j k,d.f7 h _ j k,d.symm h j k,ko (pd j u x) (pd k u x)]
lemma eV{n}{U:y4 n}{g}{u:y7 n}(v:ag U g)(hu:zD u U){x}(z:x∈U)(l i j k:Fin n):aq (am u g) x l i j k=aq g x l i j k+((if l=i then 1 else 0)*bt g u x j k-(if l=j then 1 else 0)*bt g u x i k+(∑a,au g x l a*bt g u x a i)*g x j k-(∑a,au g x l a*bt g u x a j)*g x i k):=by
 let d m y:=∑a,au g y m a*pd a u y
 have V:=(z5 hu (z3 v.isOpen z));have h a:=(z1 (fx V a));have Y a b:zI (λ y=>g y a b) x:=(z1 (v.gf z a b));have L a b:zI (λ y=>au g y a b) x:=(z1 (v.gz z a b));have S m a b:=((v.f5 m a b).contDiffAt (z3 v.isOpen z)).differentiableAt iN;have H m:zI (d m) x:=i6 λ a _=>(L m a).mul (h a)
 have r p:pd p (d l) x=∑a,au g x l a*(pd p (pd a u) x-∑m,ab g x m p a*pd m u x) -
   ∑m,ab g x l p m*d m x:=by
  dsimp only[d];rw[bc univ (f:=λ a y=>au g y l a*pd a u y) (λ a _=>(L l a).mul (h a))];simp only[λ a=>a2 (L l a) (h a) p,v.gj z p l]
  have hA:∑a,(-∑m,(ab g x l p m*au g x m a+ab g x a p m*au g x l m))*pd a u x= -(∑m,ab g x l p m*∑a,au g x m a*pd a u x) -
    ∑a,au g x l a*∑m,ab g x m p a*pd m u x:=by
   simp only[kH,jy,jw,kq,jv];have h1:∑a,∑m,ab g x l p m*au g x m a*pd a u x=∑m,ab g x l p m*∑a,au g x m a*pd a u x:=by rw[jt];refine sc λ m=>by simp_rw[ju,kn]
   have h2:∑a,∑m,ab g x a p m*au g x l m*pd a u x=∑a,au g x l a*∑m,ab g x m p a*pd m u x:=by
    calc
     _=∑m,au g x l m*∑a,ab g x a p m*pd a u x:=by
      rw[jt];refine sc λ m=>by simp_rw[ju];refine sc λ a=>by ring
     _=_:=rfl
   rw[h1,h2];ring
  rw[jw,hA];simp_rw[kr,jx];ring
 have A p q:pd p (λ y=>ab (am u g) y l q k) x=pd p (λ y=>ab g y l q k) x+pd p (pd q u) x*(if l=k then 1 else 0)+pd p (pd k u) x*(if l=q then 1 else 0) -
   pd p (λ y=>g y q k) x*d l x-g x q k*pd p (d l) x:=by
  have b4:(λ y=>ab (am u g) y l q k)=ᶠ[z0 x]
    λ y=>ab g y l q k+pd q u y*(if l=k then 1 else 0)+pd k u y*(if l=q then 1 else 0)-g y q k*d l y:=
   g2 (z3 v.isOpen z) λ y hy=>cK v hu hy l q k
  have a':pd p (λ y=>ab (am u g) y l q k) x=pd p (λ y=>ab g y l q k+pd q u y*(if l=k then 1 else 0)+pd k u y*(if l=q then 1 else 0)-g y q k*d l y) x:=by simp[pd,b4.fderiv_eq]
  have br:=cB (f:=λ y=>ab g y l q k+pd q u y*(if l=k then 1 else 0)+pd k u y*(if l=q then 1 else 0)) (g:=λ y=>g y q k*d l y)
   (((S l q k).add ((h q).mul_const _)).add ((h k).mul_const _))
   ((Y q k).mul (H l)) p
  have b1:=dd (f:=λ y=>ab g y l q k+pd q u y*(if l=k then 1 else 0))
   (g:=λ y=>pd k u y*(if l=q then 1 else 0))
   ((S l q k).add ((h q).mul_const _)) ((h k).mul_const _) p
  have b2:=dd (f:=λ y=>ab g y l q k)
   (g:=λ y=>pd q u y*(if l=k then 1 else 0))
   (S l q k) ((h q).mul_const _) p
  rw[a',br,b1,b2,a2 (h q) (kh _),a2 (h k) (kh _),a2 (Y q k) (H l),b7,b7];ring
 have J p:∑m,g x p m*d m x=pd p u x:=by dsimp only[d];simp only[ju];rw[jt];simp only[<-kn,<-jv,v.gk z,kO,kt,kv,jB,jF,↓reduceIte]
 have W:∑m,pd m u x*d m x=∑a,∑b,au g x a b*pd a u x*pd b u x:=by dsimp only[d];simp_rw[ju];refine z6 λ a b=>by ring
 have K p q:∑m,ab (am u g) x l p m*ab (am u g) x m q k=∑m,ab g x l p m*ab g x m q k+(pd q u x*ab g x l p k+pd k u x*ab g x l p q+pd p u x*ab g x l q k)+(if l=p then 1 else 0)*(∑m,ab g x m q k*pd m u x) -
   g x q k*(∑m,ab g x l p m*d m x) -
   (∑m,ab g x m q k*g x p m)*d l x+
   (if l=k then 1 else 0)*(pd p u x*pd q u x)+
   (if l=q then 1 else 0)*(pd p u x*pd k u x)+
   2*(if l=p then 1 else 0)*(pd q u x*pd k u x) -
   (if l=p then 1 else 0)*g x q k*(∑a,∑b,au g x a b*pd a u x*pd b u x) -
   g x q k*(pd p u x*d l x) -
   g x p k*(pd q u x*d l x) -
   g x p q*(pd k u x*d l x)+
   g x q k*(∑m,g x p m*d m x)*d l x:=by
  have b3 m:ab (am u g) x l p m*ab (am u g) x m q k=(ab g x l p m+pd p u x*(if l=m then 1 else 0)+pd m u x*(if l=p then 1 else 0)-g x p m*d l x)*(ab g x m q k+pd q u x*(if m=k then 1 else 0)+pd k u x*(if m=q then 1 else 0)-g x q k*d m x):=by rw[cK v hu z l p m,cK v hu z m q k]
  simp only[b3]
  have O m:(ab g x l p m+pd p u x*(if l=m then 1 else 0)+pd m u x*(if l=p then 1 else 0)-g x p m*d l x)*(ab g x m q k+pd q u x*(if m=k then 1 else 0)+pd k u x*(if m=q then 1 else 0)-g x q k*d m x)=ab g x l p m*ab g x m q k+pd q u x*(ab g x l p m*(if m=k then 1 else 0))+pd k u x*(ab g x l p m*(if m=q then 1 else 0)) -
    g x q k*(ab g x l p m*d m x)+
    pd p u x*((if l=m then 1 else 0)*ab g x m q k)+
    (if l=p then 1 else 0)*(ab g x m q k*pd m u x) -
    (ab g x m q k*g x p m)*d l x+
    pd p u x*pd q u x*((if l=m then 1 else 0)*(if m=k then 1 else 0))+
    pd p u x*pd k u x*((if l=m then 1 else 0)*(if m=q then 1 else 0)) -
    g x q k*pd p u x*((if l=m then 1 else 0)*d m x)+
    (if l=p then 1 else 0)*pd q u x*(pd m u x*(if m=k then 1 else 0))+
    (if l=p then 1 else 0)*pd k u x*(pd m u x*(if m=q then 1 else 0)) -
    (if l=p then 1 else 0)*g x q k*(pd m u x*d m x) -
    pd q u x*d l x*(g x p m*(if m=k then 1 else 0)) -
    pd k u x*d l x*(g x p m*(if m=q then 1 else 0))+
    g x q k*(g x p m*d m x)*d l x:=by
   ring
  simp only[O,jw,jx];simp only[<-ju,<-jv];simp only[kP,kO,ku,kw,kt,kv,jB,jA,jF,↓reduceIte,W];set ns:=∑a,∑b,au g x a b*pd a u x*pd b u x
  set s1:=∑m,ab g x l p m*ab g x m q k
  set s2:=∑m,ab g x l p m*d m x
  set s3:=∑m,ab g x m q k*pd m u x
  set s4:=∑m,ab g x m q k*g x p m
  set s5:=∑m,g x p m*d m x
  by_cases M:l=p
  · subst M
    by_cases D:l=q
    · subst D
      by_cases o:l=k
      · subst o;simp only[↓reduceIte];ring
      · simp only[↓reduceIte,o];ring
    · by_cases o:l=k
      · subst o;simp only[↓reduceIte,D];ring
      · simp only[↓reduceIte,D,o];ring
  · by_cases D:l=q
    · subst D
      by_cases o:l=k
      · subst o;simp only[↓reduceIte,M];ring
      · simp only[↓reduceIte,M,o];ring
    · by_cases o:l=k
      · subst o;simp only[↓reduceIte,M,D];ring
      · simp only[↓reduceIte,M,D,o];ring
 have P p:∑a,au g x l a*bt g u x a p= -∑a,au g x l a*(pd p (pd a u) x-∑m,ab g x m p a*pd m u x)+pd p u x*d l x -
   (1/2:Q)*(∑a,∑b,au g x a b*pd a u x*pd b u x)*(if l=p then 1 else 0):=by
  simp_rw[bt,dt V _ p,v.f7 z _ _ p];dsimp only[d]
  have:∀a,au g x l a*(-(pd p (pd a u) x-∑m,ab g x m p a*pd m u x)+pd a u x*pd p u x -
   (1/2:Q)*(∑b,∑c,au g x b c*pd b u x*pd c u x)*g x a p)=
   -(au g x l a*(pd p (pd a u) x-∑m,ab g x m p a*pd m u x))+
   pd p u x*(au g x l a*pd a u x) -
   (1/2:Q)*(∑b,∑c,au g x b c*pd b u x*pd c u x)*(au g x l a*g x a p):=λ a=>by ring
  simp only[this,jx,jw,jy,<-ju,v.gl z l p]
 have R:aq (am u g) x l i j k=pd i (λ y=>ab (am u g) y l j k) x -
   pd j (λ y=>ab (am u g) y l i k) x+
   (∑m,ab (am u g) x l i m*ab (am u g) x m j k -
    ∑m,ab (am u g) x l j m*ab (am u g) x m i k):=by
  simp[aq,sum_sub_distrib]
 have B:pd i (λ y=>g y j k) x-pd j (λ y=>g y i k) x+(∑m,ab g x m j k*g x i m-∑m,ab g x m i k*g x j m)=0:=by
  rw[v.f6 z i j k,v.f6 z j i k,jw,jw];have h1:∑m,ab g x m i j*g x m k=∑m,ab g x m j i*g x m k:=sc λ m=>by rw[v.f7 z m i j]
  have h2:∑m,ab g x m j k*g x i m=∑m,ab g x m j k*g x m i:=sc λ m=>by rw[v.symm z i m]
  have h3:∑m,ab g x m i k*g x j m=∑m,ab g x m i k*g x m j:=sc λ m=>by rw[v.symm z j m]
  linarith
 rw[R,A i j,A j i,r i,r j,K i j,K j i,P i,P j,J i,J j,dt V i j,v.f7 z l i j,v.symm z i j];simp only[aq,bt,jx];linear_combination-d l x*B
lemma fM{n}{U:y4 n}{g}{u:y7 n}(d:ag U g)(l:zD u U){x}(h:x∈U)(j k:Fin n):c8 (am u g) x j k=c8 g x j k+((n:Q)-2)*bt g u x j k+(∑i,∑a,au g x i a*bt g u x a i)*g x j k:=by
 have o:∑i:Fin n,(∑a,au g x i a*bt g u x a j)*g x i k=bt g u x j k:=by
  calc
   _=∑a,(∑i,g x k i*au g x i a)*bt g u x a j:=by
    simp only[jv];rw[jt];exact sc λ a=>by exact sc λ i=>by rw[d.symm h i k];ring
   _=bt g u x k j:=by simp[d.gk h]
   _=bt g u x j k:=fA d l h k j
 simp only[c8,eV d l h,jw,jx,↓reduceIte,kt,kO,kv,jA,jF,sum_const,card_univ,l4,nsmul_eq_mul,o,<-jv];ring
lemma fC{n}{U:y4 n}{g}{u:y7 n}(o:ag U g)(A:zD u U){x}(r:x∈U):exp (2*u x)*aF (am u g) x=aF g x+2*((n:Q)-1)*∑i,∑a,au g x i a*bt g u x a i:=by
 set l:=∑i,∑a,au g x i a*bt g u x a i
 have v:=fM o A r;dsimp only[aF];simp only[eh o u r,v];rw[ju];simp only[ju,<-kn];have d:exp (2*u x)*exp (-2*u x)=1:=by rw[<-exp_add];norm_num
 simp_rw[d,kt,kp,jw]
 have z:∑j,∑k,au g x j k*g x j k=(n:Q):=by
  have:∀j,∑k,au g x j k*g x j k=1:=λ j=>by have h:=o.gl r j j;simp only[↓reduceIte]at h;rw[<-h];exact sc λ k=>by rw[o.symm r j k]
  simp[this]
 have D:∑j,∑k,au g x j k*(((n:Q)-2)*bt g u x j k)=((n:Q)-2)*∑i,∑a,au g x i a*bt g u x a i:=by
  rw[ju];refine sc λ i=>by rw[ju];refine sc λ a=>by rw[fA o A r i a];ring
 have B:∑j,∑k,au g x j k*(l*g x j k)=(n:Q)*l:=by
  rw[<-z,jv];refine sc λ j=>by rw[jv];exact sc λ k=>by ring
 rw[D,B];ring
lemma cU{n}(z:3≤n){U:y4 n}{g}{u:y7 n}(h:ag U g)(l:zD u U){x}(o:x∈U)(j k:Fin n):af (am u g) x j k=af g x j k+bt g u x j k:=by
 have B:(3:Q)≤(n:Q):=Nat.ofNat_le_cast.mpr z;have v:(n:Q)-2≠0:=by linarith
 have r:(n:Q)-1≠0:=by linarith
 simp only[af,fM h l o,am,iB,kk];have A:(2*((n:Q)-1))⁻¹*aF (am u g) x*(exp (2*u x)*g x j k)=(2*((n:Q)-1))⁻¹*(exp (2*u x)*aF (am u g) x)*g x j k:=by ring
 set d:=∑i,∑a,au g x i a*bt g u x a i
 rw[A,fC h l o];change((n:Q)-2)⁻¹*(c8 g x j k+((n:Q)-2)*bt g u x j k+d*g x j k-(2*((n:Q)-1))⁻¹*(aF g x+2*((n:Q)-1)*d)*g x j k)=_;have:(-1+(n:Q))≠0:=by linarith
 field_simp;ring
lemma fV{n}(z:3≤n){U:y4 n}{g}{u:y7 n}(h:ag U g)(v:zD u U){x}(o:x∈U)(l i j k:Fin n):cf (am u g) x l i j k=cf g x l i j k:=by
 have d:exp (-2*u x)*exp (2*u x)=1:=by rw[<-exp_add];norm_num
 have r p q:ae (am u g) x l p*am u g x q k=(ae g x l p+∑a,au g x l a*bt g u x a p)*g x q k:=by
  simp only[ae,eh h u o,cU z h v o,am,iB,kk,kp,jw]
  have:∀(f:ai n),(∑a,exp (-2*u x)*au g x l a*f a)*(exp (2*u x)*g x q k)=(∑a,au g x l a*f a)*g x q k:=λ f=>by
   calc
    _=(exp (-2*u x)*exp (2*u x))*((∑a,au g x l a*f a)*g x q k):=by simp_rw[kn,<-ju];ring
    _=_:=by rw[d,kt]
  rw[kq,this,this,<-kq]
 simp only[cf,eV h v o,cU z h v o,r];ring
lemma fs{n}(v:3≤n){U:y4 n}{g}{u:y7 n}(h:ag U g)(z:zD u U){x}(o:x∈U):bk (am u g) x=exp (-4*u x)*bk g x:=by
 simp only[bk,eh h u o,fV v h z o,am,iB,kk];have r:exp (-2*u x)*exp (-2*u x)*exp (-2*u x)*exp (2*u x)=exp (-4*u x):=by simp only[<-exp_add];congr 1;ring
 simp_rw[ju];refine y3 λ i j k l=>y3 λ a b c d=>by rw[<-r];ring
def aw{n}(d:y6 n)(x:ai n):aL n:=λ a i=>pd i (λ y=>d y a) x
def ad{n}(d:y6 n)(g:y5 n)(x:ai n):aL n:=λ i j=>∑a,∑b,aw d x a i*aw d x b j*g (d x) a b
structure aA{n:ℕ}(U V:y4 n)(φ:y6 n):Prop where
 isOpen:lx U
 mapsTo:Set.MapsTo φ U V
 smooth:zD φ U
 det_ne:∀x∈U,(aw φ x).det≠0
lemma aA.gr{n}{U V:y4 n}{h}(d:aA U V h)(a:Fin n):zD (λ x=>h x a) U:=(jT.mp d.smooth) a
lemma aA.f9{n}{U V:y4 n}{h}(d:aA U V h)(a i:Fin n):zD (λ x=>aw h x a i) U:=bW d.isOpen (d.gr a) i
lemma aA.gw{n}{U V:y4 n}{h}(d:aA U V h)(i a:Fin n):zD (λ x=>(aw h x)⁻¹ i a) U:=dy d.f9 d.det_ne i a
lemma aA.gx{n}{U V:y4 n}{h}(d:aA U V h){x}(k:x∈U)(a i j:Fin n):pd i (λ y=>aw h y a j) x=pd j (λ y=>aw h y a i) x:=dt ((d.gr a).contDiffAt (d.isOpen.mem_nhds k)) i j
lemma aA.gg{n}(d:y6 n)(g:y5 n)(x:ai n):ad d g x=(aw d x)ᵀ*g (d x)*aw d x:=by ext i j;simp only[ad,iC,iz,jv];rw[jt];exact z6 λ a b=>by ring
lemma ag.gs{n}{U V:y4 n}{g}{h}(l:ag V g)(d:aA U V h):ag U (ad h g)where
 isOpen:=d.isOpen
 smooth:=jT.mpr λ i=>jT.mpr λ j=>i9 λ a _=>i9 λ b _=>((d.f9 a i).mul (d.f9 b j)).mul
  ((l.f8 a b).comp d.smooth d.mapsTo)
 posDef x hx:=by
  rw[aA.gg];refine iv.mpr ⟨?_,λ{v} hv=>?_⟩
  · simp only[IsHermitian,conjTranspose_eq_transpose_of_trivial,iA,Matrix.transpose_transpose,iE];have z:(g (h x))ᵀ=g (h x):=(l.posDef (h x) (d.mapsTo hx)).1.eq;rw[z]
  · have k:aw h x*ᵥv≠0:=λ o=>hv (iu (d.det_ne x hx) o)
    have r:=(iv.mp (l.posDef (h x) (d.mapsTo hx))).2 k;simpa[mul_assoc,<-mulVec_mulVec,dotProduct_mulVec,Matrix.vecMul_transpose]using r
lemma eo{n}{U V:y4 n}{g}{d}(o:ag V g)(h:aA U V d){x}(k:x∈U):au (ad d g) x=(aw d x)⁻¹*au g (d x)*((aw d x)⁻¹)ᵀ:=by
 refine iU ?_
 have j:IsUnit (aw d x).det:=(h.det_ne x k).isUnit;have i:IsUnit (aw d x)ᵀ.det:=by simpa using j
 have l:IsUnit (g (d x)).det:=(o.det_pos (h.mapsTo k)).ne'.isUnit;rw[aA.gg,au,ix]
 calc
  (aw d x)ᵀ*g (d x)*aw d x*((aw d x)⁻¹*(g (d x))⁻¹*(aw d x)ᵀ⁻¹)
   =(aw d x)ᵀ*g (d x)*(aw d x*(aw d x)⁻¹)*(g (d x))⁻¹*(aw d x)ᵀ⁻¹:=by simp only[iE]
  _=(aw d x)ᵀ*(g (d x)*(g (d x))⁻¹)*(aw d x)ᵀ⁻¹:=by simp only[iS _ j,iF,iE]
  _=1:=by rw[iS _ l,iF,iS _ i]
lemma bx{n}{U V:y4 n}{g}{h}(M:ag V g)(k:aA U V h){x}(L:x∈U)(m i j:Fin n):ab (ad h g) x m i j=∑c,(aw h x)⁻¹ m c*(pd i (λ y=>aw h y c j) x+∑a,∑b,aw h x a i*aw h x b j*ab g (h x) c a b):=by
 let J:=aw h x
 have o:=k.mapsTo L;have A:=(k.smooth.contDiffAt (k.isOpen.mem_nhds L)).differentiableAt iN;have l a p:=((k.f9 a p).contDiffAt (k.isOpen.mem_nhds L)).differentiableAt iN;have H a b:zI (λ y=>g (h y) a b) x:=((z1 (M.gf o a b))).comp x A
 have K p q r:pd p (λ y=>ad h g y q r) x=∑a,∑b,(pd p (λ y=>aw h y a q) x*J b r*g (h x) a b+J a q*pd p (λ y=>aw h y b r) x*g (h x) a b+J a q*J b r*∑c,J c p*pd c (λ z=>g z a b) (h x)):=by
  dsimp only[ad];rw[bc univ (f:=λ a y=>∑b,aw h y a q*aw h y b r*g (h y) a b) λ a _=>i6 λ b _=>((l a q).mul (l b r)).mul (H a b)];refine sc λ a=>?_
  rw[bc univ (f:=λ b y=>aw h y a q*aw h y b r*g (h y) a b) λ b _=>((l a q).mul (l b r)).mul (H a b)];refine sc λ b=>?_
  rw[a2 (f:=λ y=>aw h y a q*aw h y b r) ((l a q).mul (l b r)) (H a b),a2 (l a q) (l b r)];have hc:=dX (f:=λ z=>g z a b) ((z1 (M.gf o a b))) A p;dsimp only[comp_def]at hc;rw[hc];dsimp only[J,aw];ring
 let W:ai n:=λ e=>pd i (λ y=>aw h y e j) x+∑a,∑b,J a i*J b j*ab g (h x) e a b
 have B r:pd i (λ y=>ad h g y j r) x+pd j (λ y=>ad h g y i r) x-pd r (λ y=>ad h g y i j) x=2*∑d,∑e,J d r*g (h x) d e*W e:=by
  rw[K i j r,K j i r,K r i j];simp only[jw];have sw p q s:∑a,∑b,pd p (λ y=>aw h y a q) x*J b s*g (h x) a b=∑d,∑e,J d s*g (h x) d e*pd q (λ y=>aw h y e p) x:=jt.trans<|z6 λ d e=>by rw[k.gx L e p q,M.symm o e d];ring
  have c3 p q s:∑a,∑b,J a p*pd q (λ y=>aw h y b s) x*g (h x) a b=∑d,∑e,J d p*g (h x) d e*pd q (λ y=>aw h y e s) x:=z6 λ d e=>by ring
  have P:∑a,∑b,J a j*J b r*∑c,J c i*pd c (λ z=>g z a b) (h x)=∑a,∑b,∑d,J a i*J b j*J d r*pd a (λ z=>g z b d) (h x):=by simp only[ju];exact(sc λ _=>jt.trans<|z6 λ _ _=>by ring).trans jt
  have R:∑a,∑b,J a i*J b r*∑c,J c j*pd c (λ z=>g z a b) (h x)=∑a,∑b,∑d,J a i*J b j*J d r*pd b (λ z=>g z a d) (h x):=by simp only[ju];exact sc λ _=>jt.trans<|z6 λ _ _=>by ring
  have s3:∑a,∑b,J a i*J b j*∑c,J c r*pd c (λ z=>g z a b) (h x)=∑a,∑b,∑d,J a i*J b j*J d r*pd d (λ z=>g z a b) (h x):=by simp only[ju,kn]
  have hR:2*∑d,∑e,J d r*g (h x) d e*∑a,∑b,J a i*J b j*ab g (h x) e a b=∑a,∑b,∑d,J a i*J b j*J d r*(pd a (λ z=>g z b d) (h x)+pd b (λ z=>g z a d) (h x)-pd d (λ z=>g z a b) (h x)):=by
   have a' a b d:2*∑e,g (h x) d e*ab g (h x) e a b=pd a (λ z=>g z b d) (h x)+pd b (λ z=>g z a d) (h x) -
     pd d (λ z=>g z a b) (h x):=by
    simp only[ab,ju];rw[jt]
    have:∀c,∑e,2*(g (h x) d e*(1/2*(au g (h x) e c*(pd a (λ z=>g z b c) (h x)+pd b (λ z=>g z a c) (h x) -
      pd c (λ z=>g z a b) (h x)))))=(∑e,g (h x) d e*au g (h x) e c)*
     (pd a (λ z=>g z b c) (h x)+pd b (λ z=>g z a c) (h x) -
      pd c (λ z=>g z a b) (h x)):=λ _=>by simp only[jv];exact sc λ _=>by ring
    rw[sc λ c=>this c];simp only[M.gk o,kO,kt,kv,jB,jF,↓reduceIte]
   have h2:(∑a,∑b,∑d,J a i*J b j*J d r*(2*∑e,g (h x) d e*ab g (h x) e a b))=∑d,∑a,∑b,J a i*J b j*J d r*(2*∑e,g (h x) d e*ab g (h x) e a b):=(sc λ _=>jt).trans jt;rw[<-y2 λ a b d=>jG (J a i*J b j*J d r* · ) (a' a b d),h2,ju];exact sc λ d=>by simp only[ju];rw[jt];refine sc λ a=>jt.trans<|z6 λ b e=>by ring
  have O q s:∑d,∑e,J d q*g (h x) d e*pd s (λ y=>aw h y e j) x=∑d,∑e,J d q*g (h x) d e*pd j (λ y=>aw h y e s) x:=z6 λ d e=>by rw[k.gx L e s j]
  have S:2*∑d,∑e,J d r*g (h x) d e*W e=(2*∑d,∑e,J d r*g (h x) d e*pd i (λ y=>aw h y e j) x)+2*∑d,∑e,J d r*g (h x) d e*∑a,∑b,J a i*J b j*ab g (h x) e a b:=by dsimp only[W];simp only[kp,jw]
  have D:=hR;simp only[kp,kr,jw,jx]at D;have q1:=sw i j r;have q2:=sw j i r;have q3:=sw r i j;have q4:=c3 j i r;have q5:=c3 i j r;have q6:=c3 i r j;have j1:=O r i;have j2:=O i r;have v:=S;dsimp only[J]at v j1 j2 D q1 q2 q3 q4 q5 q6 P R s3 ⊢;linarith[v,q1,q2,q3,q4,q5,q6,P,R,s3,D,j1,j2]
 have Y q d:∑r,J⁻¹ r q*J d r=if d=q then 1 else 0:=by simpa[J,mul_apply,one_apply,mul_comm]using jH (iS J (k.det_ne x L).isUnit) d q
 have b2:ab (ad h g) x m i j=(1/2:Q)*∑r,∑q,(∑p,J⁻¹ m p*au g (h x) p q)*(J⁻¹ r q*(2*∑d,∑e,J d r*g (h x) d e*W e)):=by dsimp only[ab,J];simp only[B,eo M k L,iC,iz];exact jG ((1/2:Q)* · ) (sc λ r=>(jv _ _ _).trans (sc λ q=>kn _ _ _))
 have P r:(∑q,(∑p,J⁻¹ m p*au g (h x) p q)*(J⁻¹ r q*(2*∑d,∑e,J d r*g (h x) d e*W e)))=∑p,J⁻¹ m p*(2*∑q,au g (h x) p q*∑d,(J⁻¹ r q*J d r)*∑e,g (h x) d e*W e):=by
  simp only[jv];refine jt.trans (sc λ p=>?_)
  simp only[ju];exact y2 λ q d e=>by dsimp[J];ring
 have R:(1/2:Q)*∑r,∑p,J⁻¹ m p*(2*∑q,au g (h x) p q*∑d,(J⁻¹ r q*J d r)*∑e,g (h x) d e*W e)=∑p,J⁻¹ m p*W p:=by
  rw[jt,ju];refine sc λ p=>?_
  simp_rw[<-ju];rw[jt];have hq q:∑r,au g (h x) p q*∑d,J⁻¹ r q*J d r*∑e,g (h x) d e*W e=au g (h x) p q*∑e,g (h x) q e*W e:=by rw[<-ju,jt];simp_rw[<-jv,Y];simp
  rw[sc λ q=>hq q]
  have b1:∑q,au g (h x) p q*∑e,g (h x) q e*W e=W p:=by
   rw[show(∑q,au g (h x) p q*∑e,g (h x) q e*W e)=∑e,(∑q,au g (h x) p q*g (h x) q e)*W e by
    simp only[ju,jv,kn];exact jt]
   simp only[M.gl o,kO,kt,kv,jB,jF,↓reduceIte]
  rw[b1];ring
 rw[b2];exact(jG ((1/2:Q)* · ) (sc λ r=>P r)).trans R
lemma cO{n}{U V:y4 n}{g}{h}(O:ag V g)(o:aA U V h){x}(H:x∈U)(l i j k:Fin n):aq (ad h g) x l i j k=∑d,∑a,∑b,∑c,(aw h x)⁻¹ l d*aw h x a i*aw h x b j*aw h x c k*aq g (h x) d a b c:=by
 let J:=aw h x
 have P:=o.mapsTo H;have M:=(o.smooth.contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN
 have D:∀y∈U,∀d q r,∑m,aw h y d m*ab (ad h g) y m q r=pd q (λ z=>aw h z d r) y+∑b,∑c,aw h y b q*aw h y c r*ab g (h y) d b c:=λ y R d q r=>by
  simp only[bx O o R,ju];rw[jt];have h1 c:∑m,aw h y d m*(aw h y)⁻¹ m c=if d=c then 1 else 0:=by simpa[mul_apply,one_apply]using jH (iS (aw h y) (o.det_ne y R).isUnit) d c
  simp[<-mul_assoc,<-sum_mul,h1]
 have B d p q:(∑m,pd p (λ y=>aw h y d m) x*ab (ad h g) x m q k)+(∑m,J d m*pd p (λ y=>ab (ad h g) y m q k) x)=pd p (pd q (λ z=>aw h z d k)) x+∑b,∑c,(pd p (λ y=>aw h y b q) x*J c k*ab g (h x) d b c+J b q*pd p (λ y=>aw h y c k) x*ab g (h x) d b c+J b q*J c k*∑a,J a p*pd a (λ z=>ab g z d b c) (h x)):=by
  have v a r:=((o.f9 a r).contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN;have K m:=(((O.gs o).f5 m q k).contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN;have A b c:zI (λ y=>ab g (h y) d b c) x:=(((O.f5 d b c).contDiffAt (z3 O.isOpen P)).differentiableAt iN).comp x M
  have Y:(λ y=>∑m,aw h y d m*ab (ad h g) y m q k)=ᶠ[z0 x]
    λ y=>pd q (λ z=>aw h z d k) y+∑b,∑c,aw h y b q*aw h y c k*ab g (h y) d b c:=
   g2 (o.isOpen.mem_nhds H) λ y R=>D y R d q k
  have hz:pd p (λ y=>∑m,aw h y d m*ab (ad h g) y m q k) x=pd p (λ y=>pd q (λ z=>aw h z d k) y+∑b,∑c,aw h y b q*aw h y c k*ab g (h y) d b c) x:=by simp[pd,Y.fderiv_eq]
  rw[bc univ (f:=λ m y=>aw h y d m*ab (ad h g) y m q k) λ m _=>(v d m).fun_mul (K m),show(∑m,pd p (λ y=>aw h y d m*ab (ad h g) y m q k) x)=_ from (sc λ m=>a2 (v d m) (K m) p).trans jw,dd (f:=pd q (λ z=>aw h z d k)) (((bW o.isOpen (o.f9 d k) q).contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN) (i6 λ b _=>i6 λ c _=>((v b q).fun_mul (v c k)).fun_mul (A b c))]at hz;refine hz.trans (jG (pd p (pd q (λ z=>aw h z d k)) x+ · ) ?_)
  rw[bc univ (f:=λ b y=>∑c,aw h y b q*aw h y c k*ab g (h y) d b c) λ b _=>i6 λ c _=>((v b q).fun_mul (v c k)).fun_mul (A b c)];refine sc λ b=>?_
  rw[bc univ (f:=λ c y=>aw h y b q*aw h y c k*ab g (h y) d b c) λ c _=>((v b q).fun_mul (v c k)).fun_mul (A b c)];refine sc λ c=>?_
  rw[a2 (f:=λ y=>aw h y b q*aw h y c k) ((v b q).fun_mul (v c k)) (A b c),a2 (v b q) (v c k)];have hc:=dX (f:=λ z=>ab g z d b c) (((O.f5 d b c).contDiffAt (z3 O.isOpen P)).differentiableAt iN) M p;dsimp only[comp_def]at hc;rw[hc];dsimp only[J,aw];ring
 have L d p q:∑m,pd p (λ y=>aw h y d m) x*ab (ad h g) x m q k=(∑m,J d m*∑r,ab (ad h g) x m p r*ab (ad h g) x r q k) -
   (∑a,∑b,∑c,J a p*J b q*J c k*∑e,ab g (h x) d a e*ab g (h x) e b c) -
   ∑b,∑c,J b p*pd q (λ y=>aw h y c k) x*ab g (h x) d b c:=by
  have a' r:pd p (λ y=>aw h y d r) x=(∑m,J d m*ab (ad h g) x m p r) -
   ∑a,∑e,J a p*J e r*ab g (h x) d a e:=by linarith[D x H d p r]
  have t2:∑r,(∑a,∑e,J a p*J e r*ab g (h x) d a e)*ab (ad h g) x r q k=(∑b,∑c,J b p*pd q (λ y=>aw h y c k) x*ab g (h x) d b c)+∑a,∑b,∑c,J a p*J b q*J c k*∑e,ab g (h x) d a e*ab g (h x) e b c:=by
   have e1:(∑r,(∑a,∑e,J a p*J e r*ab g (h x) d a e)*ab (ad h g) x r q k)=∑a,∑e,J a p*ab g (h x) d a e*∑r,aw h x e r*ab (ad h g) x r q k:=by simp only[jv,ju];rw[jt];refine sc λ a=>jt.trans<|z6 λ e r=>by dsimp[J];ring
   rw[e1];simp only[D x H,kp,jw];dsimp only[J];congr 1
   · exact z6 λ _ _=>by ring
   · refine sc λ a=>?_
     simp only[ju];rw[jt];refine sc λ b=>jt.trans<|z6 λ c e=>by ring
  simp only[a',ks,jx,t2];have t1:∑r,(∑m,J d m*ab (ad h g) x m p r)*ab (ad h g) x r q k=∑m,J d m*∑r,ab (ad h g) x m p r*ab (ad h g) x r q k:=by simp only[jv,ju,kn];exact jt
  linarith
 have W d:∑m,J d m*aq (ad h g) x m i j k=∑a,∑b,∑c,J a i*J b j*J c k*aq g (h x) d a b c:=by
  have hi:=B d i j;have hj:=B d j i;rw[L d i j]at hi;rw[L d j i]at hj;have p1 p q:∑b,∑c,J b q*J c k*∑a,J a p*pd a (λ z=>ab g z d b c) (h x)=∑a,∑b,∑c,J a p*J b q*J c k*pd a (λ z=>ab g z d b c) (h x):=by simp only[ju];exact(sc λ _=>jt.trans<|z6 λ _ _=>by ring).trans jt
  have p2:∑a,∑b,∑c,J a j*J b i*J c k*pd a (λ z=>ab g z d b c) (h x)=∑a,∑b,∑c,J a i*J b j*J c k*pd b (λ z=>ab g z d a c) (h x):=jt.trans<|y2 λ _ _ _=>by ring
  have p3:∑a,∑b,∑c,J a j*J b i*J c k*∑e,ab g (h x) d a e*ab g (h x) e b c=∑a,∑b,∑c,J a i*J b j*J c k*∑e,ab g (h x) d b e*ab g (h x) e a c:=jt.trans<|y2 λ _ _ _=>by ring
  have hs:∑b,∑c,pd i (λ y=>aw h y b j) x*J c k*ab g (h x) d b c=∑b,∑c,pd j (λ y=>aw h y b i) x*J c k*ab g (h x) d b c:=z6 λ b c=>by rw[o.gx H b i j]
  simp only[jw,p1]at hi hj;simp only[aq,kp,kr,jw,jx];linarith[hi,hj,p2,p3,hs,dt ((o.f9 d k).contDiffAt (o.isOpen.mem_nhds H)) i j]
 have S m:∑d,J⁻¹ l d*J d m=if l=m then 1 else 0:=by simpa[J,mul_apply,one_apply]using jH (iT J (o.det_ne x H).isUnit) l m
 have hL:aq (ad h g) x l i j k=∑d,J⁻¹ l d*∑m,J d m*aq (ad h g) x m i j k:=by simp only[ju];rw[jt];simp[<-mul_assoc,<-sum_mul,S]
 rw[hL];simp only[W,ju,J];exact y3 λ _ _ _ _=>by ring
lemma dZ{n}{J:aL n}(h:J.det≠0)(a d:Fin n):∑i,J a i*J⁻¹ i d=if a=d then 1 else 0:=by simpa[mul_apply,one_apply]using jH (iS J h.isUnit) a d
lemma cC{n}{J:aL n}(h:J.det≠0)(a d:Fin n):∑i,J⁻¹ a i*J i d=if a=d then 1 else 0:=by simpa[mul_apply,one_apply]using jH (iT J h.isUnit) a d
lemma c6{n}{J:aL n}(h:J.det≠0)(d a:Fin n):∑i,J⁻¹ i d*J a i=if a=d then 1 else 0:=by rw[show(∑i,J⁻¹ i d*J a i)=∑i,J a i*J⁻¹ i d from sc λ _=>ko _ _,dZ h]
lemma bq{n}{J:aL n}(d:J.det≠0)(X:ai n)(e:Fin n):∑m,J e m*(∑c,J⁻¹ m c*X c)=X e:=by
 calc
  ∑m,J e m*(∑c,J⁻¹ m c*X c)
   =∑c,(∑m,J e m*J⁻¹ m c)*X c:=by simp only[ju,jv,kn];exact jt
  _=X e:=by simp[dZ d]
lemma ex{n}{J:aL n}(d:J.det≠0)(X:ai n)(e:Fin n):∑m,J⁻¹ e m*(∑c,J m c*X c)=X e:=by
 calc
  ∑m,J⁻¹ e m*(∑c,J m c*X c)
   =∑c,(∑m,J⁻¹ e m*J m c)*X c:=by simp only[ju,jv,kn];exact jt
  _=X e:=by simp[cC d]
lemma cI{n}{J:aL n}(j:J.det≠0){T:ai n}(k:∀a,∑p,J p a*T p=0)(i:Fin n):T i=0:=by
 have d:∑a,J⁻¹ a i*∑p,J p a*T p=0:=by simp[k]
 have h:∑a,J⁻¹ a i*∑p,J p a*T p=T i:=by
  calc
   ∑a,J⁻¹ a i*∑p,J p a*T p
    =∑p,(∑a,J⁻¹ a i*J p a)*T p:=by simp only[ju,jv,kn];exact jt
   _=T i:=by simp[c6 j]
 exact h▸d
lemma eU{n}{J:aL n}(h:J.det≠0){T:ai n}(j:∀a,∑p,J⁻¹ a p*T p=0)(i:Fin n):T i=0:=by
 have d:∑a,J i a*∑p,J⁻¹ a p*T p=0:=by simp[j]
 exact(bq h T i)▸d
lemma eQ{n}{J:aL n}(d:J.det≠0){T:Fin n->ai n}(h:∀a b,∑p,∑q,J p a*J q b*T p q=0)(i j:Fin n):T i j=0:=by
 refine cI (T:=λ p=>T p j) d (λ a=>?_) i
 refine cI (T:=λ q=>∑p,J p a*T p q) d (λ b=>?_) j
 rw[<-h a b];rw[jt];simp only[ju];exact z6 λ _ _=>by ring
lemma dh{n}{J:aL n}(d:J.det≠0){T:Fin n->Fin n->ai n}(h:∀a b c,∑p,∑q,∑r,J p a*J q b*J r c*T p q r=0)(i j k:Fin n):T i j k=0:=by
 refine cI (T:=λ p=>T p j k) d (λ a=>?_) i
 refine eQ (T:=λ q r=>∑p,J p a*T p q r) d (λ b c=>?_) j k
 rw[<-h a b c];simp only[ju]
 exact((sc λ q=>jt).trans jt).trans
  (y2 λ _ _ _=>by ring)
lemma fy{n}{J:aL n}(h:J.det≠0){T:y9 n}(o:∀a b c d,∑p,∑q,∑r,∑s,J p a*J q b*J r c*J s d*T p q r s=0)(i j k l:Fin n):T i j k l=0:=by
 refine cI (T:=λ p=>T p j k l) h (λ a=>?_) i
 refine dh (T:=λ q r s=>∑p,J p a*T p q r s) h (λ b c d=>?_) j k l
 rw[<-o a b c d];simp only[ju]
 exact((sc λ q=>(sc λ r=>jt).trans jt).trans
  jt).trans (y3 λ _ _ _ _=>by ring)
lemma dK{n}{J:aL n}(h:J.det≠0){T:y9 n}(o:∀d a b c,∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*T p q r s=0)(l i j k:Fin n):T l i j k=0:=by
 refine dh (T:=λ q r s=>T l q r s) h (λ a b c=>?_) i j k
 refine eU (T:=λ p=>∑q,∑r,∑s,J q a*J r b*J s c*T p q r s) h (λ d=>?_) l
 rw[<-o d a b c];simp only[ju];exact y3 λ _ _ _ _=>by ring
lemma fb{n}{J:aL n}(h:J.det≠0){T:Fin n->y9 n}(o:∀f d a b c,∑e,∑p,∑q,∑r,∑s,J e f*J⁻¹ d p*J q a*J r b*J s c*T e p q r s=0)(m l i j k:Fin n):T m l i j k=0:=by
 refine dK (T:=λ p q r s=>T m p q r s) h (λ d a b c=>?_) l i j k
 refine cI (T:=λ e=>∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*T e p q r s) h (λ f=>?_) m
 rw[<-o f d a b c];simp only[ju];exact y3 λ _ _ _ _=>sc λ _=>by ring
lemma a8{n}(F:Fin n->Fin n->ai n):(∑a,∑b,∑e,F a b e)=∑e,∑a,∑b,F a b e:=(sc λ _=>jt).trans jt
lemma dN{n}(F:y9 n):(∑a,∑b,∑c,∑e,F a b c e)=∑e,∑a,∑b,∑c,F a b c e:=(sc λ a=>a8 (F a)).trans jt
lemma bI{n}(F:Fin n->y9 n):(∑a,∑b,∑c,∑d,∑e,F a b c d e)=∑e,∑a,∑b,∑c,∑d,F a b c d e:=(sc λ a=>dN (F a)).trans jt
lemma ag.gi{n}{U:y4 n}{g}(d:ag U g)(l i j k:Fin n):zD (λ x=>aq g x l i j k) U:=((bW d.isOpen (d.f5 l j k) i).sub (bW d.isOpen (d.f5 l i k) j)).add<|i9 λ m _=>((d.f5 l i m).mul (d.f5 m j k)).sub
 ((d.f5 l j m).mul (d.f5 m i k))
lemma ag.gq{n}{U:y4 n}{g}(d:ag U g)(j k:Fin n):zD (λ x=>c8 g x j k) U:=i9 λ i _=>d.gi i i j k
lemma ag.go{n}{U:y4 n}{g}(d:ag U g):zD (λ x=>aF g x) U:=i9 λ j _=>i9 λ k _=>(d.gh j k).mul (d.gq j k)
lemma ag.gd{n}{U:y4 n}{g}(d:ag U g)(j k:Fin n):zD (λ x=>af g x j k) U:=jW.mul<|(d.gq j k).sub<|(jW.mul d.go).mul (d.f8 j k)
lemma ag.gn{n}{U:y4 n}{g}(d:ag U g)(l i:Fin n):zD (λ x=>ae g x l i) U:=i9 λ a _=>(d.gh l a).mul (d.gd a i)
lemma fd{n}{U V:y4 n}{g}{h}(z:ag V g)(l:aA U V h){x}(o:x∈U)(j k:Fin n):c8 (ad h g) x j k=∑b,∑c,aw h x b j*aw h x c k*c8 g (h x) b c:=by
 let J:=aw h x
 have v:=c6 (l.det_ne x o);dsimp only[c8];simp only[cO z l o]
 have r i:∑d,∑a,∑b,∑c,J⁻¹ i d*J a i*J b j*J c k*aq g (h x) d a b c=∑b,∑c,J b j*J c k*∑d,∑a,(J⁻¹ i d*J a i)*aq g (h x) d a b c:=by
  simp only[ju];rw[a8 (λ d a b=>∑c,J⁻¹ i d*J a i*J b j*J c k*aq g (h x) d a b c)];refine sc λ b=>?_
  rw[a8 (λ d a c=>J⁻¹ i d*J a i*J b j*J c k*aq g (h x) d a b c)];exact y2 λ c d a=>by ring
 rw[sc λ i=>r i];rw[jt];refine sc λ b=>?_
 rw[jt];refine sc λ c=>?_
 rw[<-ju];congr 1
 calc
  ∑i,∑d,∑a,J⁻¹ i d*J a i*aq g (h x) d a b c
   =∑d,∑a,(∑i,J⁻¹ i d*J a i)*aq g (h x) d a b c:=by
    rw[jt];refine sc λ d=>?_
    rw[jt];exact sc λ a=>(jv univ _ _).symm
  _=∑i,aq g (h x) i i b c:=by dsimp only[J];simp[v]
lemma ee{n}{U V:y4 n}{g}{d}(v:ag V g)(h:aA U V d){x}(r:x∈U):aF (ad d g) x=aF g (d x):=by
 let J:=aw d x
 have B:IsUnit J.det:=(h.det_ne x r).isUnit;have A:IsUnit Jᵀ.det:=by simpa[J]using B
 have o:∀(G R:aL n),(∀a b,G a b=G b a)->(∑a,∑b,G a b*R a b)=(G*R).trace:=λ G R z=>by simp only[Matrix.trace,Matrix.diag,iC];rw[jt];exact z6 λ a b=>by rw[z b a]
 have i:c8 (ad d g) x=Jᵀ*c8 g (d x)*J:=by ext j k;rw[fd v h r];simp only[J,iC,iz,jv];rw[jt];exact z6 λ b c=>by ring
 dsimp only[aF];rw[o (au (ad d g) x) (c8 (ad d g) x) ((v.gs h).gp r),o (au g (d x)) (c8 g (d x)) (v.gp (h.mapsTo r)),eo v h r,i,ix]
 have l:J⁻¹*au g (d x)*Jᵀ⁻¹*(Jᵀ*c8 g (d x)*J)=J⁻¹*(au g (d x)*c8 g (d x))*J:=by
  calc
   J⁻¹*au g (d x)*Jᵀ⁻¹*(Jᵀ*c8 g (d x)*J)
    =J⁻¹*au g (d x)*(Jᵀ⁻¹*Jᵀ)*c8 g (d x)*J:=by simp only[iE]
   _=J⁻¹*(au g (d x)*c8 g (d x))*J:=by rw[iT _ A,iF];simp only[iE]
 rw[l,Matrix.trace_mul_comm,<-iE,iS _ B,iG]
lemma ce{n}{U V:y4 n}{g}{h}(i:ag V g)(d:aA U V h){x}(l:x∈U)(j k:Fin n):af (ad h g) x j k=∑b,∑c,aw h x b j*aw h x c k*af g (h x) b c:=by
 simp only[af,fd i d l,ee i d l,ad,ju,kr,jx]
 congr 1<;>exact z6 λ b c=>by ring
lemma eF{n}{U V:y4 n}{g}{d}(o:ag V g)(h:aA U V d){x}(l:x∈U):ae (ad d g) x=(aw d x)⁻¹*ae g (d x)*aw d x:=by
 let J:=aw d x
 have r:ae (ad d g) x=au (ad d g) x*af (ad d g) x:=rfl;have v:af (ad d g) x=Jᵀ*af g (d x)*J:=by ext j k;rw[ce o h l];simp only[J,iC,iz,jv];rw[jt];exact z6 λ b c=>by ring
 have i:IsUnit Jᵀ.det:=by simpa[J]using(h.det_ne x l).isUnit
 rw[r,eo o h l,v,ix];change J⁻¹*au g (d x)*Jᵀ⁻¹*(Jᵀ*af g (d x)*J)=J⁻¹*(au g (d x)*af g (d x))*J
 calc
  J⁻¹*au g (d x)*Jᵀ⁻¹*(Jᵀ*af g (d x)*J)
   =J⁻¹*au g (d x)*(Jᵀ⁻¹*Jᵀ)*af g (d x)*J:=by simp only[iE]
  _=J⁻¹*(au g (d x)*af g (d x))*J:=by rw[iT _ i,iF];simp only[iE]
lemma dm{n}{U V:y4 n}{g}{h}(k:ag V g)(j:aA U V h){x}(o:x∈U)(l i:Fin n):ae (ad h g) x l i=∑d,∑a,(aw h x)⁻¹ l d*aw h x a i*ae g (h x) d a:=by rw[eF k j o];simp only[iC,jv];rw[jt];exact z6 λ d a=>by ring
lemma d7{n}{U V:y4 n}{g}{i}(r:ag V g)(h:aA U V i){x}(l:x∈U)(μ:Q):(∃v:ai n,v≠0∧ae (ad i g) x*ᵥv=μ•v)↔(∃w:ai n,w≠0∧ae g (i x)*ᵥw=μ•w):=by
 let J:=aw i x
 have k:IsUnit J.det:=(h.det_ne x l).isUnit;rw[eF r h l];constructor
 · rintro⟨v,z,d⟩
   refine⟨J*ᵥv,λ j=>z (iu (h.det_ne x l) j),?_⟩
   have:=jG (J*ᵥ · ) d;simpa[J,mulVec_mulVec,<-mul_assoc,mul_nonsing_inv _ k,mulVec_smul]using this
 · rintro⟨w,A,d⟩
   refine⟨J⁻¹*ᵥw,λ j=>A (by
    have:=jG (J*ᵥ · ) j;simpa[mulVec_mulVec,mul_nonsing_inv _ k]using this),?_⟩
   have o:J⁻¹*ae g (i x)*J*J⁻¹=J⁻¹*ae g (i x):=by rw[iE,iS _ k,iF]
   dsimp only[J]at o ⊢;rw[iJ,o,<-iJ,d,iK]
lemma dM{n}{U V:y4 n}{g}{h}(H:ag V g)(o:aA U V h){x}(r:x∈U)(l i j k:Fin n):cf (ad h g) x l i j k=∑d,∑a,∑b,∑c,(aw h x)⁻¹ l d*aw h x a i*aw h x b j*aw h x c k*cf g (h x) d a b c:=by
 let J:=aw h x
 have D:=cC (o.det_ne x r)
 have v:(if l=i then (1:Q)else 0)*af (ad h g) x j k=∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*J c k*((if d=a then 1 else 0)*af g (h x) b c):=by
  rw[<-D l i,ce H o r,jv];refine sc λ d=>?_
  have:∀b c,J⁻¹ l d*J d i*(J b j*J c k*af g (h x) b c)=∑a,J⁻¹ l d*J a i*J b j*J c k*((if d=a then 1 else 0)*af g (h x) b c):=λ b c=>by
   have K a:J⁻¹ l d*J a i*J b j*J c k*((if d=a then (1:Q)else 0)*af g (h x) b c)=if d=a then J⁻¹ l d*J a i*(J b j*J c k*af g (h x) b c)else 0:=by split_ifs<;>ring
   simp only[K,jB,jF,↓reduceIte]
  rw[ju,sc λ b=>(ju univ _ _).trans (sc λ c=>this b c)];exact a8 λ b c a=>J⁻¹ l d*J a i*J b j*J c k*((if d=a then 1 else 0)*af g (h x) b c)
 have z:(if l=j then (1:Q)else 0)*af (ad h g) x i k=∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*J c k*((if d=b then 1 else 0)*af g (h x) a c):=by
  rw[<-D l j,ce H o r,jv];refine sc λ d=>?_
  simp only[ju];refine sc λ a=>?_
  have:∀c,J⁻¹ l d*J d j*(J a i*J c k*af g (h x) a c)=∑b,J⁻¹ l d*J a i*J b j*J c k*((if d=b then 1 else 0)*af g (h x) a c):=λ c=>by
   have K b:J⁻¹ l d*J a i*J b j*J c k*((if d=b then (1:Q)else 0)*af g (h x) a c)=if d=b then J⁻¹ l d*J b j*(J a i*J c k*af g (h x) a c)else 0:=by split_ifs<;>ring
   simp only[K,jB,jF,↓reduceIte]
  rw[sc λ c=>this c];exact jt
 have A:ae (ad h g) x l i*ad h g x j k=∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*J c k*(ae g (h x) d a*g (h x) b c):=by
  rw[dm H o r,ad];simp only[J,jv];refine z6 λ _ _=>?_
  simp only[ju];exact z6 λ _ _=>by ring
 have B:ae (ad h g) x l j*ad h g x i k=∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*J c k*(ae g (h x) d b*g (h x) a c):=by
  rw[dm H o r,ad];simp only[J,jv];refine sc λ d=>?_
  simp only[ju];rw[jt];refine y2 λ a b c=>by ring
 dsimp only[cf];rw[cO H o r,v,z,A,B];simp only[J,kr,kp,jx,jw]
lemma cQ{n}{J Ginv:aL n}(hJ:J.det≠0)(T R:Fin n->Fin n->ai n)(hT:∀i j k,R i j k=∑a,∑b,∑c,J a i*J b j*J c k*T a b c):(∑i,∑j,∑k,∑a,∑b,∑c,(J⁻¹*Ginv*(J⁻¹)ᵀ) i a*(J⁻¹*Ginv*(J⁻¹)ᵀ) j b*(J⁻¹*Ginv*(J⁻¹)ᵀ) k c*R i j k*R a b c)=∑i,∑j,∑k,∑a,∑b,∑c,Ginv i a*Ginv j b*Ginv k c*T i j k*T a b c:=by
 let H:=J⁻¹*Ginv*(J⁻¹)ᵀ
 have U:=c6 hJ
 have P(A B:ai n):∑i,∑a,H i a*(∑p,J p i*A p)*(∑q,J q a*B q)=∑p,∑q,Ginv p q*A p*B q:=by
  have hH i a:H i a=∑r,∑s,Ginv r s*J⁻¹ i r*J⁻¹ a s:=by simp only[H,iC,iz,jv];rw[jt];exact z6 λ r s=>by ring
  have S i r s:∑a,(Ginv r s*J⁻¹ i r*J⁻¹ a s)*(∑q,J q a*B q)=Ginv r s*J⁻¹ i r*B s:=by
   calc
    ∑a,(Ginv r s*J⁻¹ i r*J⁻¹ a s)*(∑q,J q a*B q)
     =Ginv r s*J⁻¹ i r*∑q,(∑a,J⁻¹ a s*J q a)*B q:=by simp only[ju,jv];rw[jt];exact z6 λ q a=>by ring
    _=Ginv r s*J⁻¹ i r*B s:=by simp[U]
  have O i:∑a,H i a*(∑p,J p i*A p)*(∑q,J q a*B q)=(∑p,J p i*A p)*∑r,∑s,Ginv r s*J⁻¹ i r*B s:=by
   calc
    ∑a,H i a*(∑p,J p i*A p)*(∑q,J q a*B q)
     =(∑p,J p i*A p)*∑a,H i a*(∑q,J q a*B q):=by rw[ju];exact sc λ a=>by ring
    _=_:=by
     congr 1;simp only[hH,jv];rw[jt];refine sc λ r=>?_
     rw[jt];exact sc λ s=>S i r s
  simp_rw[O]
  calc
   ∑i,(∑p,J p i*A p)*∑r,∑s,Ginv r s*J⁻¹ i r*B s
    =∑p,∑r,(∑i,J⁻¹ i r*J p i)*(A p*∑s,Ginv r s*B s):=by
     have Y i:(∑p,J p i*A p)*∑r,∑s,Ginv r s*J⁻¹ i r*B s=∑p,∑r,(J⁻¹ i r*J p i)*(A p*∑s,Ginv r s*B s):=by
      rw[jv];refine sc λ p=>?_
      rw[ju];refine sc λ r=>?_
      simp only[ju];exact sc λ s=>by ring
     simp_rw[Y];rw[jt];refine sc λ p=>?_
     rw[jt];exact sc λ r=>(jv univ _ _).symm
   _=∑p,∑s,Ginv p s*A p*B s:=by
    refine sc λ p=>?_
    simp only[U,kO,kt,kv,jB,jF,↓reduceIte];rw[ju];exact sc λ s=>by ring
 let D:Fin n->Fin n->ai n:=λ i j r=>∑p,∑q,J p i*J q j*T p q r
 let z:Fin n->Fin n->ai n:=λ i q r=>∑p,J p i*T p q r
 have W i j k:R i j k=∑r,J r k*D i j r:=by rw[hT i j k,a8];dsimp only[D];simp only[ju];exact y2 λ _ _ _=>by ring
 have V i j r:D i j r=∑q,J q j*z i q r:=by dsimp only[D,z];rw[jt];simp only[ju];exact z6 λ _ _=>by ring
 have h(M:aL n) (A:Fin n->Fin n->ai n):(∑i,∑j,∑k,∑a,∑b,∑c,M i a*M j b*M k c*A i j k*A a b c)=∑i,∑a,M i a*∑j,∑b,M j b*∑k,∑c,M k c*A i j k*A a b c:=by
  refine sc λ i=>?_
  rw[a8 (λ j k a=>∑b,∑c,M i a*M j b*M k c*A i j k*A a b c)];refine sc λ a=>?_
  simp only[ju];refine sc λ j=>?_
  rw[jt];exact y2 λ b k c=>by ring
 have d(l o:aL n) (F:y9 n):(∑i,∑a,l i a*∑r,∑w,o r w*F i a r w)=∑r,∑w,o r w*∑i,∑a,l i a*F i a r w:=by
  simp only[ju];rw[a8 (λ i a r=>∑w,l i a*(o r w*F i a r w))];refine sc λ r=>?_
  rw[a8 (λ i a w=>l i a*(o r w*F i a r w))];exact y2 λ _ _ _=>by ring
 rw[h H R,h Ginv T];have s3 i a j b:∑k,∑c,H k c*R i j k*R a b c=∑r,∑w,Ginv r w*D i j r*D a b w:=by simp_rw[W];exact P (D i j) (D a b)
 have s2 i a r w:∑j,∑b,H j b*D i j r*D a b w=∑q,∑v,Ginv q v*z i q r*z a v w:=by simp_rw[V];exact P (λ q=>z i q r) λ v=>z a v w
 have s1 q v r w:∑i,∑a,H i a*z i q r*z a v w=∑p,∑u,Ginv p u*T p q r*T u v w:=P (λ p=>T p q r) (λ u=>T u v w);simp_rw[s3,kn];have K i a:∑j,∑b,H j b*∑r,∑w,Ginv r w*(D i j r*D a b w)=∑q,∑v,Ginv q v*∑r,∑w,Ginv r w*(z i q r*z a v w):=by rw[d];simp_rw[<-kn,s2,kn];rw[d]
 simp_rw[K];rw[d];have L q v:∑i,∑a,H i a*∑r,∑w,Ginv r w*(z i q r*z a v w)=∑p,∑u,Ginv p u*∑r,∑w,Ginv r w*(T p q r*T u v w):=by rw[d];simp_rw[<-kn,s1,kn];rw[d]
 simp_rw[L];rw[d]
lemma dF{n}{U V:y4 n}{g}{d}(v:ag V g)(h:aA U V d){x}(r:x∈U)(i j k:Fin n):aK (ad d g) x i j k=∑a,∑b,∑c,aw d x a i*aw d x b j*aw d x c k*aK g (d x) a b c:=by
 let J:=aw d x
 have O:=h.mapsTo r;have A:=(h.smooth.contDiffAt (h.isOpen.mem_nhds r)).differentiableAt iN;have l b p:=((h.f9 b p).contDiffAt (h.isOpen.mem_nhds r)).differentiableAt iN
 have L b c:zI (λ y=>af g (d y) b c) x:=(((v.gd b c).contDiffAt (z3 v.isOpen O)).differentiableAt
  (by simp)).comp x A
 have R:(λ y=>af (ad d g) y j k)=ᶠ[z0 x]
   (λ y=>∑b,∑c,aw d y b j*aw d y c k*af g (d y) b c):=
  g2 (h.isOpen.mem_nhds r) λ y S=>ce v h S j k
 have M:pd i (λ y=>af (ad d g) y j k) x=∑b,∑c,(pd i (λ y=>aw d y b j) x*J c k*af g (d x) b c+J b j*pd i (λ y=>aw d y c k) x*af g (d x) b c+J b j*J c k*∑a,J a i*pd a (λ z=>af g z b c) (d x)):=by
  have P:pd i (λ y=>af (ad d g) y j k) x=pd i (λ y=>∑b,∑c,aw d y b j*aw d y c k*af g (d y) b c) x:=by simp[pd,R.fderiv_eq]
  rw[P,bc (f:=λ b y=>∑c,aw d y b j*aw d y c k*af g (d y) b c) univ (λ b _=>i6 λ c _=>((l b j).mul (l c k)).mul (L b c))];refine sc λ b=>?_
  rw[bc (f:=λ c y=>aw d y b j*aw d y c k*af g (d y) b c) univ (λ c _=>((l b j).mul (l c k)).mul (L b c))];refine sc λ c=>?_
  rw[a2 (f:=λ y=>aw d y b j*aw d y c k) (g:=λ y=>af g (d y) b c) ((l b j).mul (l c k)) (L b c),a2 (f:=λ y=>aw d y b j) (g:=λ y=>aw d y c k) (l b j) (l c k)]
  have o:=dX (f:=λ z=>af g z b c)
   (((v.gd b c).contDiffAt (z3 v.isOpen O)).differentiableAt iN)
   A i
  dsimp only[comp_def]at o;rw[o];dsimp only[J,aw];ring
 have B:∑m,ab (ad d g) x m i j*af (ad d g) x m k=(∑b,∑c,pd i (λ y=>aw d y b j) x*J c k*af g (d x) b c)+(∑a,∑b,∑c,J a i*J b j*J c k*∑e,ab g (d x) e a b*af g (d x) e c):=by
  have K e:∑m,J e m*ab (ad d g) x m i j=pd i (λ y=>aw d y e j) x+∑a,∑b,J a i*J b j*ab g (d x) e a b:=by simp_rw[bx v h r];exact bq (h.det_ne x r) _ e
  calc
   ∑m,ab (ad d g) x m i j*af (ad d g) x m k
    =∑e,∑c,(∑m,J e m*ab (ad d g) x m i j)*J c k*af g (d x) e c:=by
     simp_rw[ce v h r,ju,jv];rw[jt];refine sc λ e=>?_
     rw[jt];exact z6 λ c m=>by ring
   _=_:=by
    simp_rw[K,kq,jw];congr 1;simp only[jv,ju];rw[a8 (λ e c a=>∑b,J a i*J b j*ab g (d x) e a b*J c k*af g (d x) e c)];refine sc λ a=>?_
    rw[a8 (λ e c b=>J a i*J b j*ab g (d x) e a b*J c k*af g (d x) e c)];exact sc λ b=>(jt.trans<|z6 λ c e=>by ring)
 have D:∑m,ab (ad d g) x m i k*af (ad d g) x j m=(∑b,∑c,J b j*pd i (λ y=>aw d y c k) x*af g (d x) b c)+(∑a,∑b,∑c,J a i*J b j*J c k*∑e,ab g (d x) e a c*af g (d x) b e):=by
  have K e:∑m,J e m*ab (ad d g) x m i k=pd i (λ y=>aw d y e k) x+∑a,∑c,J a i*J c k*ab g (d x) e a c:=by simp_rw[bx v h r];exact bq (h.det_ne x r) _ e
  calc
   ∑m,ab (ad d g) x m i k*af (ad d g) x j m
    =∑b,∑e,J b j*(∑m,J e m*ab (ad d g) x m i k)*af g (d x) b e:=by
     simp_rw[ce v h r,ju,jv];rw[jt];refine sc λ b=>?_
     rw[jt];exact z6 λ e m=>by ring
   _=_:=by simp_rw[K,kp,kq,jw];congr 1;simp only[ju,jv];rw[a8 (λ b e a=>∑c,J b j*(J a i*J c k*ab g (d x) e a c)*af g (d x) b e)];refine z6 λ a b=>(jt.trans<|z6 λ c e=>by ring)
 have H:∑b,∑c,J b j*J c k*∑a,J a i*pd a (λ z=>af g z b c) (d x)=∑a,∑b,∑c,J a i*J b j*J c k*pd a (λ z=>af g z b c) (d x):=by
  simp only[ju]
  calc
   ∑b,∑c,∑a,_=∑b,∑a,∑c,_:=sc λ b=>by rw[jt];exact z6 λ a c=>by ring
   _=_:=jt
 dsimp only[aK];rw[M];simp only[jw,H,B,D,kr,kp,jx];ring
lemma dD{n}{U V:y4 n}{g}{d}(o:ag V g)(l:aA U V d){x}(r:x∈U)(i j k:Fin n):bl (ad d g) x i j k=∑a,∑b,∑c,aw d x a i*aw d x b j*aw d x c k*bl g (d x) a b c:=by
 dsimp only[bl];rw[dF o l r i j k,dF o l r j i k];have h:∑a,∑b,∑c,aw d x a j*aw d x b i*aw d x c k*aK g (d x) a b c=∑a,∑b,∑c,aw d x a i*aw d x b j*aw d x c k*aK g (d x) b a c:=by rw[jt];exact y2 λ a b c=>by ring
 rw[h];simp only[kr,jx]
lemma df{n}{U V:y4 n}{g}{h}(j:ag V g)(d:aA U V h){x}(i:x∈U):a4 (ad h g) x=a4 g (h x):=by dsimp only[a4];simp only[eo j d i];exact cQ (d.det_ne x i) (bl g (h x)) (bl (ad h g) x) (dD j d i)
lemma dG{n}{U V:y4 n}{g}{o}(hg:ag V g)(L:aA U V o){x}(R:x∈U):bk (ad o g) x=bk g (o x):=by
 let J:=aw o x
 have br e r:∑l,J e l*J⁻¹ l r=if e=r then 1 else 0:=by simpa[J,mul_apply,one_apply]using jH (iS J (L.det_ne x R).isUnit) e r
 let A:y9 n:=λ r i j k=>∑p,∑q,∑t,J p i*J q j*J t k*cf g (o x) r p q t
 have hJ(v:ai n) e:∑l,J e l*∑r,J⁻¹ l r*v r=v e:=by simp only[ju];rw[jt];simp only[<-kn,<-jv,br];simp
 have hw l i j k:cf (ad o g) x l i j k=∑r,J⁻¹ l r*A r i j k:=by rw[dM hg L R];simp only[A,J,ju];exact y3 λ _ _ _ _=>by ring
 have a' i j k a b c:∑l,∑d,ad o g x l d*cf (ad o g) x l i j k*cf (ad o g) x d a b c=∑r,∑s,g (o x) r s*A r i j k*A s a b c:=by
  simp_rw[hw,ad]
  have s1 l:∑d,(∑e,∑f,J e l*J f d*g (o x) e f)*(∑r,J⁻¹ l r*A r i j k)*(∑s,J⁻¹ d s*A s a b c)=∑e,∑f,g (o x) e f*A f a b c*(J e l*∑r,J⁻¹ l r*A r i j k):=by
   simp_rw[jv];rw[jt];refine sc λ e=>jt.trans<|sc λ f=>?_
   rw[show g (o x) e f*A f a b c*(J e l*∑r,J⁻¹ l r*A r i j k)=g (o x) e f*(J e l*∑r,J⁻¹ l r*A r i j k)*A f a b c by ring,<-hJ (λ s=>A s a b c) f,ju];exact sc λ d=>by simp only[ju,jv];exact z6 λ _ _=>by dsimp only[J];ring
  dsimp only[J]at s1;rw[sc λ l=>s1 l];rw[jt];refine sc λ e=>jt.trans<|sc λ f=>?_
  rw[<-ju,hJ];ring
 have Y:∀(D K z B:Fin n->Fin n->ai n),(∀i j k,z i j k=∑p,∑q,∑t,J p i*J q j*J t k*D p q t)->(∀i j k,B i j k=∑p,∑q,∑t,J p i*J q j*J t k*K p q t)->(∑i,∑j,∑k,∑a,∑b,∑c,au (ad o g) x i a*au (ad o g) x j b*au (ad o g) x k c*z i j k*B a b c)=∑i,∑j,∑k,∑a,∑b,∑c,au g (o x) i a*au g (o x) j b*au g (o x) k c*D i j k*K a b c:=λ D K z B h1 h2=>by
  have b1:=cQ (Ginv:=au g (o x)) (L.det_ne x R)
   (λ i j k=>D i j k+K i j k) (λ i j k=>z i j k+B i j k)
   (λ i j k=>by simp only[h1,h2,kp,jw,J])
  have b4:=cQ (Ginv:=au g (o x)) (L.det_ne x R) D z h1;have b':=cQ (Ginv:=au g (o x)) (L.det_ne x R) K B h2
  have O:∀(H:aL n),(∀p q,H p q=H q p)->∀(P h:Fin n->Fin n->ai n),(∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*(P i j k+h i j k)*(P a b c+h a b c))=(∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*P i j k*P a b c)+(∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*h i j k*h a b c)+2*∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*P i j k*h a b c:=λ H S P h=>by
   have hs:(∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*h i j k*P a b c)=∑i,∑j,∑k,∑a,∑b,∑c,H i a*H j b*H k c*P i j k*h a b c:=by
    rw[dN];refine sc λ a=>?_
    rw[dN];refine sc λ b=>(dN _).trans<|y3 λ c i j k=>by rw[S i a,S j b,S k c];ring
   simp only[kq,kp,jw,hs];ring
  simp only[<-eo hg L R]at b1 b4 b';rw[O _ ((hg.gs L).gp R),O _ (hg.gp (L.mapsTo R))]at b1;linarith
 have b2(G M:aL n) (W:y9 n):(∑i,∑j,∑k,∑l,∑a,∑b,∑c,∑d,G i a*G j b*G k c*M l d*W l i j k*W d a b c)=∑i,∑j,∑k,∑a,∑b,∑c,G i a*G j b*G k c*∑l,∑d,M l d*W l i j k*W d a b c:=y2 λ _ _ _=>jt.trans<|sc λ _=>jt.trans<|sc λ _=>jt.trans<|sc λ _=>by simp only[ju];exact z6 λ _ _=>by ring
 have p6(f:Fin n->Fin n->Fin n->y9 n):(∑i,∑j,∑k,∑a,∑b,∑c,∑r,f i j k a b c r)=∑r,∑i,∑j,∑k,∑a,∑b,∑c,f i j k a b c r:=(sc λ i=>(sc λ j=>bI (f i j)).trans jt).trans jt;have b3(G M:aL n) (W:y9 n):(∑i,∑j,∑k,∑a,∑b,∑c,G i a*G j b*G k c*∑r,∑s,M r s*W r i j k*W s a b c)=∑r,∑s,M r s*∑i,∑j,∑k,∑a,∑b,∑c,G i a*G j b*G k c*W r i j k*W s a b c:=by simp only[ju];rw[p6];refine sc λ r=>(p6 _).trans<|y3 λ s _ _ _=>y2 λ _ _ _=>by ring
 dsimp only[bk];rw[b2,b2];simp_rw[a'];rw[b3,b3];exact z6 λ r s=>jG (g (o x) r s* · )<|Y (cf g (o x) r) (cf g (o x) s) (A r) (A s) (λ _ _ _=>rfl) λ _ _ _=>rfl
lemma fH{n}{U V:y4 n}{g}{h}(K:ag V g)(o:aA U V h){x}(H:x∈U)(p l i j k:Fin n):be (ad h g) x p l i j k=∑e,∑d,∑a,∑b,∑c,aw h x e p*(aw h x)⁻¹ l d*aw h x a i*aw h x b j*aw h x c k*be g (h x) e d a b c:=by
 let J:=aw h x
 have b2:=o.mapsTo H;have M:=(o.smooth.contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN;have v a q:=((o.f9 a q).contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN;have A q d:=((o.gw q d).contDiffAt (o.isOpen.mem_nhds H)).differentiableAt iN
 have b1 d a b c:zI (λ y=>aq g (h y) d a b c) x:=(((K.gi d a b c).contDiffAt (z3 K.isOpen b2)).differentiableAt
  (by simp)).comp x M
 have b4 d f:∑m,J d m*J⁻¹ m f=if d=f then 1 else 0:=by simpa[J,mul_apply,one_apply]using jH (iS J (o.det_ne x H).isUnit) d f
 have P d:pd p (λ y=>(aw h y)⁻¹ l d) x= -∑r,∑m,J⁻¹ l r*pd p (λ y=>aw h y r m) x*J⁻¹ m d:=by
  have L r:∑m,J r m*pd p (λ y=>(aw h y)⁻¹ m d) x= -∑m,pd p (λ y=>aw h y r m) x*J⁻¹ m d:=by
   have S:(λ y=>∑m,aw h y r m*(aw h y)⁻¹ m d)=ᶠ[z0 x]
     (λ _=>if r=d then (1:Q)else 0):=
    g2 (o.isOpen.mem_nhds H) λ y hy=>by simpa[mul_apply,one_apply]using jH (iS (aw h y) (o.det_ne y hy).isUnit) r d
   have hz:pd p (λ y=>∑m,aw h y r m*(aw h y)⁻¹ m d) x=0:=by simp[pd,S.fderiv_eq]
   rw[bc (f:=λ m y=>aw h y r m*(aw h y)⁻¹ m d) univ λ m _=>(v r m).mul (A m d)]at hz;simp only[λ m=>a2 (f:=λ y=>aw h y r m) (g:=λ y=>(aw h y)⁻¹ m d) (v r m) (A m d),jw]at hz;exact mc hz
  refine(ex (o.det_ne x H) (λ m=>pd p (λ y=>(aw h y)⁻¹ m d) x) l).symm.trans ?_
  dsimp only[J]at L ⊢;simp_rw[L,kI,jy,ju,kn]
 have br r q:∑m,J r m*ab (ad h g) x m p q=pd p (λ y=>aw h y r q) x+∑e,∑a,J e p*J a q*ab g (h x) r e a:=by simp_rw[bx K o H];exact bq (o.det_ne x H) _ r
 have Y:pd p (λ y=>aq (ad h g) y l i j k) x=∑d,∑a,∑b,∑c,(pd p (λ y=>(aw h y)⁻¹ l d) x*J a i*J b j*J c k*aq g (h x) d a b c+J⁻¹ l d*pd p (λ y=>aw h y a i) x*J b j*J c k*aq g (h x) d a b c+J⁻¹ l d*J a i*pd p (λ y=>aw h y b j) x*J c k*aq g (h x) d a b c+J⁻¹ l d*J a i*J b j*pd p (λ y=>aw h y c k) x*aq g (h x) d a b c+J⁻¹ l d*J a i*J b j*J c k*∑e,J e p*pd e (λ z=>aq g z d a b c) (h x)):=by
  have S:(λ y=>aq (ad h g) y l i j k)=ᶠ[z0 x]
    (λ y=>∑d,∑a,∑b,∑c,(aw h y)⁻¹ l d*aw h y a i*aw h y b j*aw h y c k*aq g (h y) d a b c):=
   g2 (o.isOpen.mem_nhds H) λ y hy=>cO K o hy l i j k
  have h4 d a b c:=((((A l d).fun_mul (v a i)).fun_mul (v b j)).fun_mul (v c k)).fun_mul (b1 d a b c);have c0:pd p (λ y=>aq (ad h g) y l i j k) x=pd p (λ y=>∑d,∑a,∑b,∑c,(aw h y)⁻¹ l d*aw h y a i*aw h y b j*aw h y c k*aq g (h y) d a b c) x:=by simp[pd,S.fderiv_eq]
  rw[c0,bc (f:=λ d y=>∑a,∑b,∑c,_) univ λ d _=>i6 λ a _=>i6 λ b _=>i6 λ c _=>h4 d a b c];refine sc λ d=>?_
  rw[bc (f:=λ a y=>∑b,∑c,_) univ λ a _=>i6 λ b _=>i6 λ c _=>h4 d a b c];refine sc λ a=>?_
  rw[bc (f:=λ b y=>∑c,_) univ λ b _=>i6 λ c _=>h4 d a b c];refine sc λ b=>?_
  rw[bc (f:=λ c y=>_) univ λ c _=>h4 d a b c];refine sc λ c=>?_
  rw[a2 ((((A l d).fun_mul (v a i)).fun_mul (v b j)).fun_mul (v c k)) (b1 d a b c),a2 (((A l d).fun_mul (v a i)).fun_mul (v b j)) (v c k),a2 ((A l d).fun_mul (v a i)) (v b j),a2 (A l d) (v a i)]
  have hc:=dX (f:=λ z=>aq g z d a b c)
   (((K.gi d a b c).contDiffAt (z3 K.isOpen b2)).differentiableAt iN)
   M p
  dsimp only[comp_def]at hc;rw[hc];dsimp only[J,aw];ring
 have c1:∑m,ab (ad h g) x l p m*aq (ad h g) x m i j k= -(∑d,∑a,∑b,∑c,pd p (λ y=>(aw h y)⁻¹ l d) x*J a i*J b j*J c k*aq g (h x) d a b c)+∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a i*J b j*J c k*∑f,ab g (h x) d e f*aq g (h x) f a b c:=by
  have a' f:∑m,ab (ad h g) x l p m*J⁻¹ m f= -pd p (λ y=>(aw h y)⁻¹ l f) x+∑e,∑d,J e p*J⁻¹ l d*ab g (h x) d e f:=by
   simp only[bx K o H,P f,neg_neg,kp,jw,kq];congr 1
   · dsimp only[J];rw[jt];exact sc λ _=>by simp only[jv]
   · have b3:∀d e r,∑m,J⁻¹ l d*(J e p*J r m*ab g (h x) d e r)*J⁻¹ m f=J e p*J⁻¹ l d*ab g (h x) d e r*(if r=f then 1 else 0):=λ d e r=>by rw[<-b4 r f,ju];exact sc λ _=>by ring
     dsimp only[J]at b3 ⊢;simp only[ju,jv];have mv:(∑m,∑d,∑e,∑r,(aw h x)⁻¹ l d*(aw h x e p*aw h x r m*ab g (h x) d e r)*(aw h x)⁻¹ m f)=∑e,∑d,∑r,∑m,(aw h x)⁻¹ l d*(aw h x e p*aw h x r m*ab g (h x) d e r)*(aw h x)⁻¹ m f:=(jt.trans<|sc λ _=>jt.trans<|sc λ _=>jt).trans jt;rw[mv];simp[b3]
  have b' m:ab (ad h g) x l p m*aq (ad h g) x m i j k=∑f,∑a,∑b,∑c,(ab (ad h g) x l p m*J⁻¹ m f)*J a i*J b j*J c k*aq g (h x) f a b c:=by rw[cO K o H];simp only[J,ju];exact y3 λ _ _ _ _=>by ring
  simp_rw[b'];rw[jt];have R:(∑f,∑m,∑a,∑b,∑c,(ab (ad h g) x l p m*J⁻¹ m f)*J a i*J b j*J c k*aq g (h x) f a b c)=∑f,∑a,∑b,∑c,(∑m,ab (ad h g) x l p m*J⁻¹ m f)*J a i*J b j*J c k*aq g (h x) f a b c:=sc λ _=>jt.trans<|sc λ _=>jt.trans<|sc λ _=>jt.trans<|sc λ _=>by simp only[jv]
  rw[R];simp_rw[a',kq,kH,jw,jy];congr 1;simp only[jv,ju];rw[bI];refine sc λ e=>?_
  rw[bI];refine sc λ d=>?_
  rw[<-dN];exact y3 λ _ _ _ _=>by ring
 have D(q1 q2 q3:Fin n) (T:y9 n):(∑m,ab (ad h g) x m p q1*∑d,∑a,∑b,∑c,J⁻¹ l d*J a m*J b q2*J c q3*T d a b c)=(∑d,∑a,∑b,∑c,J⁻¹ l d*pd p (λ y=>aw h y a q1) x*J b q2*J c q3*T d a b c)+∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a q1*J b q2*J c q3*∑r,ab g (h x) r e a*T d r b c:=by
  have h1:(∑m,ab (ad h g) x m p q1*∑d,∑a,∑b,∑c,J⁻¹ l d*J a m*J b q2*J c q3*T d a b c)=∑d,∑r,∑b,∑c,J⁻¹ l d*(∑m,J r m*ab (ad h g) x m p q1)*J b q2*J c q3*T d r b c:=by
   simp only[ju,jv];rw[jt];refine sc λ d=>?_
   rw[jt];refine sc λ r=>?_
   rw[jt];refine sc λ b=>?_
   rw[jt];exact z6 λ c m=>by ring
  rw[h1];simp_rw[br,kp,kq,jw];congr 1;simp only[ju,jv];rw[bI];refine z6 λ e d=>?_
  rw[dN];exact sc λ a=>jt.trans<|sc λ b=>jt.trans<|z6 λ c r=>by ring
 have B(f:Fin n->Fin n->ai n):(∑a,∑b,∑c,f a b c)=∑b,∑c,∑a,f a b c:=jt.trans<|sc λ _=>jt;have c2:∑m,ab (ad h g) x m p i*aq (ad h g) x l m j k=(∑d,∑a,∑b,∑c,J⁻¹ l d*pd p (λ y=>aw h y a i) x*J b j*J c k*aq g (h x) d a b c)+∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a i*J b j*J c k*∑r,ab g (h x) r e a*aq g (h x) d r b c:=by simp_rw[cO K o H];exact D i j k (aq g (h x))
 have c3:∑m,ab (ad h g) x m p j*aq (ad h g) x l i m k=(∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*pd p (λ y=>aw h y b j) x*J c k*aq g (h x) d a b c)+∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a i*J b j*J c k*∑r,ab g (h x) r e b*aq g (h x) d a r c:=by
  have W m:aq (ad h g) x l i m k=∑d,∑b,∑c,∑a,J⁻¹ l d*J b m*J c k*J a i*aq g (h x) d a b c:=by rw[cO K o H];exact sc λ d=>(B _).trans<|y2 λ _ _ _=>by dsimp[J];ring
  simp_rw[W];rw[D j k i λ d b c a=>aq g (h x) d a b c];congr 1
  · exact sc λ d=>(B _).symm.trans<|y2 λ _ _ _=>by ring
  · exact z6 λ e d=>(B _).symm.trans<|y2 λ _ _ _=>by ring
 have c4:∑m,ab (ad h g) x m p k*aq (ad h g) x l i j m=(∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*pd p (λ y=>aw h y c k) x*aq g (h x) d a b c)+∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a i*J b j*J c k*∑r,ab g (h x) r e c*aq g (h x) d a b r:=by
  have W m:aq (ad h g) x l i j m=∑d,∑c,∑a,∑b,J⁻¹ l d*J c m*J a i*J b j*aq g (h x) d a b c:=by rw[cO K o H];exact sc λ d=>(B _).symm.trans<|y2 λ _ _ _=>by dsimp[J];ring
  simp_rw[W];rw[D k i j λ d c a b=>aq g (h x) d a b c];congr 1
  · exact sc λ d=>(B _).trans<|y2 λ _ _ _=>by ring
  · exact z6 λ e d=>(B _).trans<|y2 λ _ _ _=>by ring
 have O:(∑d,∑a,∑b,∑c,J⁻¹ l d*J a i*J b j*J c k*∑e,J e p*pd e (λ z=>aq g z d a b c) (h x))=∑e,∑d,∑a,∑b,∑c,J e p*J⁻¹ l d*J a i*J b j*J c k*pd e (λ z=>aq g z d a b c) (h x):=by simp only[ju];rw[bI];exact y3 λ _ _ _ _=>sc λ _=>by ring
 dsimp only[be];simp only[jx];rw[Y];simp only[jw,O,c1,c2,c3,c4];simp only[J,kp,kr,jw,jx];ring
lemma bd{n}{V:y4 n}{g}(hg:ag V g){d}(R:d∈V):∃(W:y4 n) (B:y6 n) (_:aA W V B),(0:ai n)∈W∧B 0=d∧ad B g 0=1∧(∀i j,au (ad B g) 0 i j=if i=j then 1 else 0)∧(∀m i j,ab (ad B g) 0 m i j=0)∧(∀k i j,pd k (λ y=>ad B g y i j) 0=0)∧(∀k i j,pd k (λ y=>au (ad B g) y i j) 0=0):=by
 have c0:=hg.posDef d R;have Y:=c0.1;let U:=(Y.eigenvectorUnitary:aL n)
 let D:=lC λ i=>(sqrt (Y.eigenvalues i))⁻¹
 let A:=U*D
 have c4:Uᵀ*U=1:=by simpa[U,star_eq_conjTranspose]using iw.mp Y.eigenvectorUnitary.2
 have c1:g d=U*lC Y.eigenvalues*Uᵀ:=by have hs:=Y.spectral_theorem;simpa[U,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id]using hs
 have b4:Aᵀ*g d*A=1:=by
  have cz:Dᵀ=D:=Matrix.diagonal_transpose _
  calc
   Aᵀ*g d*A
    =D*((Uᵀ*U)*lC Y.eigenvalues*(Uᵀ*U))*D:=by simp only[A,c1,iA,cz,iE]
   _=D*lC Y.eigenvalues*D:=by simp[c4,mul_assoc]
   _=1:=by
    simp only[D,Matrix.diagonal_mul_diagonal,<-Matrix.diagonal_one];congr 1;ext i;have cc:=c0.eigenvalues_pos i;have hs:=(sqrt_pos.mpr cc).ne'
    calc
     (sqrt (Y.eigenvalues i))⁻¹*Y.eigenvalues i*(sqrt (Y.eigenvalues i))⁻¹
      =(sqrt (Y.eigenvalues i))⁻¹*(sqrt (Y.eigenvalues i))⁻¹*(sqrt (Y.eigenvalues i)*sqrt (Y.eigenvalues i)):=by rw[lN cc.le];ring
     _=1:=by field_simp[hs]
 have b3:A.det≠0:=λ h0=>by have:=jG Matrix.det b4;simp[det_mul,h0]at this
 let h:Fin n->y7 n:=λ a z=>∑r,A a r*z r
 have o a:zF (h a):=ja λ r _=>jY.mul (jV Q Q r)
 have l a i z:pd i (h a) z=A a i:=by
  dsimp only[h];rw[bc (f:=λ r y=>A a r*y r) univ (λ r _=>(differentiableAt_pi.mp ki r).const_mul _)]
  have hp r:pd i (λ y:ai n=>A a r*y r) z=A a r*(if r=i then 1 else 0):=by
   rw[aE _ (differentiableAt_pi.mp ki r)];congr 1
   have hf:lz (λ y:ai n=>y r)
     (cJ r) z:=
    jQ r z
   rw[pd,hf.fderiv];simp[single_apply]
  simp[hp]
 let B:y6 n:=λ z c=>d c+h c z-(1/2:Q)*∑a,∑b,ab g d c a b*h a z*h b z
 have K:zF B:=jU.mpr λ c=>(jY.add (o c)).sub<|jY.mul<|ja λ a _=>ja λ b _=>(jY.mul (o a)).mul (o b);have S:B 0=d:=by ext c;simp[B,h]
 have br z c i:aw B z c i=A c i-(1/2:Q)*∑a,∑b,ab g d c a b*(A a i*h b z+h a z*A b i):=by
  have v a:zI (h a) z:=(o a).contDiffAt.differentiableAt iN
  have P a b:zI
    (λ y=>ab g d c a b*h a y*h b y) z:=
   ((v a).const_mul (ab g d c a b)).mul (v b)
  have J:zI
    (λ y=>∑a,∑b,ab g d c a b*h a y*h b y) z:=
   i6 λ a _=>i6 λ b _=>P a b
  dsimp only[aw,B];rw[cB ((v c).const_add (d c)) (J.const_mul _),dd (kh _) (v c),b7,ky,l c i z,aE _ J];congr 2;rw[bc (f:=λ a y=>∑b,ab g d c a b*h a y*h b y) univ λ a _=>i6 λ b _=>P a b];refine sc λ a=>?_
  rw[bc (f:=λ b y=>ab g d c a b*h a y*h b y) univ λ b _=>P a b];refine sc λ b=>?_
  rw[a2 ((v a).const_mul _) (v b),aE _ (v a),l a i z,l b i z];ring
 have O:aw B 0=A:=by ext c i;simp[br,h]
 have a' c i j:pd i (λ z=>aw B z c j) 0= -∑a,∑b,A a i*A b j*ab g d c a b:=by
  have v a:zI (h a) 0:=(o a).contDiffAt.differentiableAt iN;have H a b:zI (λ z=>A a j*h b z+h a z*A b j) 0:=((v b).const_mul _).add ((v a).mul_const _);have J:zI (λ z=>∑a,∑b,ab g d c a b*(A a j*h b z+h a z*A b j)) 0:=i6 λ a _=>i6 λ b _=>(H a b).const_mul _;have c':(λ z=>aw B z c j)=λ z=>A c j-(1/2:Q)*∑a,∑b,ab g d c a b*(A a j*h b z+h a z*A b j):=funext λ z=>br z c j;rw[c',cB (kh _) (J.const_mul _),b7,zero_sub,aE _ J,bc (f:=λ a z=>∑b,ab g d c a b*(A a j*h b z+h a z*A b j)) univ λ a _=>i6 λ b _=>(H a b).const_mul _]
  have sub a:pd i (λ z=>∑b,ab g d c a b*(A a j*h b z+h a z*A b j)) 0=∑b,ab g d c a b*(A a j*A b i+A a i*A b j):=by
   rw[bc (f:=λ b z=>ab g d c a b*(A a j*h b z+h a z*A b j)) univ λ b _=>(H a b).const_mul _];refine sc λ b=>?_
   rw[aE _ (H a b),dd ((v b).const_mul _) ((v a).mul_const _),aE _ (v b),l b i 0,show(λ z=>h a z*A b j)=λ z=>A b j*h a z from funext λ _=>ko _ _,aE _ (v a),l a i 0];ring
  simp_rw[sub]
  have d1:∑a,∑b,ab g d c a b*(A a j*A b i)=∑a,∑b,A a i*A b j*ab g d c a b:=by
   rw[jt];refine z6 λ a b=>?_
   rw[hg.f7 R c b a];ring
  have cb:∑a,∑b,ab g d c a b*(A a i*A b j)=∑a,∑b,A a i*A b j*ab g d c a b:=z6 λ a b=>by ring
  simp only[kp,jw,d1,cb];ring
 have L:lB (λ z=>(aw B z).det):=by have ca c i:=bW lv (jT.mp K.contDiffOn c) i;exact contDiffOn_univ.mp (de ca)|>.continuous
 let W:y4 n:=B ⁻¹' V∩{z | (aw B z).det≠0}
 have b1:lx W:=(hg.isOpen.preimage K.continuous).inter (isOpen_ne.preimage L);have c2:(0:ai n)∈W:=⟨by simpa[S]using R,by simpa[O]using b3⟩;have c3:aA W V B:=⟨b1,λ _ hz=>hz.1,K.contDiffOn,λ _ hz=>hz.2⟩;have cd:ad B g 0=1:=by rw[aA.gg,O,S,b4]
 have c5 i j:au (ad B g) 0 i j=if i=j then 1 else 0:=by simp[au,cd,one_apply]
 have M m i j:ab (ad B g) 0 m i j=0:=by rw[bx hg c3 c2];simp[a',O,S]
 have b' k i j:pd k (λ y=>ad B g y i j) 0=0:=by rw[(hg.gs c3).f6 c2];simp[M]
 have b2 k i j:pd k (λ y=>au (ad B g) y i j) 0=0:=by rw[(hg.gs c3).gj c2];simp[M]
 exact⟨W,B,c3,c2,S,cd,c5,M,b',b2⟩
lemma eE{n}{V:y4 n}{g}(v:ag V g){x}(K:x∈V):bk g x=0↔∀l i j k,cf g x l i j k=0:=by
 constructor
 · intro z l i j k
   obtain⟨W,A,o,h0W,h,hp0,hgi0,-,-,-⟩:=bd v K;rw[<-h,<-dG v o h0W]at z;have H a d:ad A g 0 a d=if a=d then 1 else 0:=by simp[hp0,one_apply]
   have r:bk (ad A g) 0=∑a,∑b,∑c,∑d,(cf (ad A g) 0 d a b c)^2:=by dsimp only[bk];simp[hgi0,H,sq]
   rw[r,jC (λ _ _=>jE λ _ _=>jE λ _ _=>jE λ _ _=>kT _)]at z;rw[<-h];refine dK (o.det_ne 0 h0W) (λ d a b c=>?_) l i j k
   rw[<-dM v o h0W];have B:=(jC λ _ _=>jE λ _ _=>jE λ _ _=>kT _).mp (z a (jF _)) b (jF _);have D:=(jC λ _ _=>jE λ _ _=>kT _).mp B c (jF _);exact kG.mp ((jC λ _ _=>kT _).mp D d (jF _))
 · intro J;dsimp only[bk];simp[J]
lemma d6{n}{V:y4 n}{g}(o:ag V g){x}(B:x∈V):a4 g x=0↔∀i j k,bl g x i j k=0:=by
 constructor
 · intro r i j k
   obtain⟨W,v,h,h0W,d,-,hgi0,-,-,-⟩:=bd o B;rw[<-d,<-df o h h0W]at r;have l:a4 (ad v g) 0=∑a,∑b,∑c,(bl (ad v g) 0 a b c)^2:=by dsimp only[a4];simp[hgi0,sq]
   rw[l,jC (λ _ _=>jE λ _ _=>jE λ _ _=>kT _)]at r;rw[<-d];refine dh (h.det_ne 0 h0W) (λ a b c=>?_) i j k
   rw[<-dD o h h0W];have z:=(jC λ _ _=>jE λ _ _=>kT _).mp (r a (jF _)) b (jF _);exact kG.mp ((jC λ _ _=>kT _).mp z c (jF _))
 · intro A;dsimp only[a4];simp[A]
lemma dR{n}{U V:y4 n}{d}(h:aA U V d){x}(r:x∈U)(T l:Fin n->Fin n->ai n)(o:∀i j k,l i j k=∑a,∑b,∑c,aw d x a i*aw d x b j*aw d x c k*T a b c)(v:∀i j k,l i j k=0):∀i j k,T i j k=0:=dh (h.det_ne x r) λ a b c=>by rw[<-o a b c,v]
lemma dA{n}(g:y5 n)(x:ai n)(l i j k:Fin n):aq g x l j i k= -aq g x l i j k:=by simp only[aq,jx];ring
lemma dY{n}{U V:y4 n}{g}{h}(A:ag V g)(r:aA U V h){x}(z:x∈U)(i j k l:Fin n):az (ad h g) x i j k l=∑a,∑b,∑c,∑d,aw h x a i*aw h x b j*aw h x c k*aw h x d l*az g (h x) a b c d:=by
 let J:=aw h x
 have v e:∑m,J e m*aq (ad h g) x m i j k=∑a,∑b,∑c,J a i*J b j*J c k*aq g (h x) e a b c:=by
  have B m:aq (ad h g) x m i j k=∑f,J⁻¹ m f*∑a,∑b,∑c,J a i*J b j*J c k*aq g (h x) f a b c:=by rw[cO A r z];simp only[J,ju];exact y3 λ _ _ _ _=>by ring
  simp_rw[B];exact bq (r.det_ne x z) _ e
 dsimp only[az]
 calc
  ∑m,ad h g x l m*aq (ad h g) x m i j k
   =∑d,∑e,J d l*g (h x) d e*∑m,J e m*aq (ad h g) x m i j k:=by
    simp only[ad,jv,ju];rw[jt];refine sc λ d=>?_
    rw[jt];exact z6 λ e m=>by ring
  _=_:=by
   simp_rw[v,ju]
   have o d:∑e,∑a,∑b,∑c,J d l*g (h x) d e*(J a i*J b j*J c k*aq g (h x) e a b c)=∑a,∑b,∑c,J a i*J b j*J c k*J d l*∑e,g (h x) d e*aq g (h x) e a b c:=by
    rw[jt];refine sc λ a=>?_
    rw[jt];refine sc λ b=>?_
    rw[jt];refine sc λ c=>?_
    rw[ju];exact sc λ e=>by ring
   simp_rw[o];rw[jt];refine sc λ a=>?_
   rw[jt];refine sc λ b=>?_
   rw[jt];exact z6 λ _ _=>ju _ _ _
lemma dQ{n}{h:y5 n}(d:∀m i j,ab h 0 m i j=0)(l i j k:Fin n):aq h 0 l i j k=pd i (λ y=>ab h y l j k) 0-pd j (λ y=>ab h y l i k) 0:=by simp[aq,d]
lemma fD{n}{V:y4 n}{g}(o:ag V g){x}(v:x∈V)(l i j k:Fin n):aq g x l i j k+aq g x l j k i+aq g x l k i j=0:=by
 have d a b c:pd a (λ y=>ab g y l b c) x=pd a (λ y=>ab g y l c b) x:=by have r:(λ y=>ab g y l b c)=ᶠ[z0 x] (λ y=>ab g y l c b):=g2 (z3 o.isOpen v) λ y A=>o.f7 A l b c;simp[pd,r.fderiv_eq]
 have z:=λ a b=>o.f7 v l a b;have h:=λ m a b=>o.f7 v m a b;dsimp only[aq];rw[d i k j,d j k i,d k j i];simp only[jx];have B:∑m,ab g x l i m*ab g x m k j=∑m,ab g x l i m*ab g x m j k:=sc λ m=>by rw[h m k j]
 have D:∑m,ab g x l j m*ab g x m k i=∑m,ab g x l j m*ab g x m i k:=sc λ m=>by rw[h m k i]
 have H:∑m,ab g x l k m*ab g x m j i=∑m,ab g x l k m*ab g x m i j:=sc λ m=>by rw[h m j i]
 linarith[B,D,H]
lemma e9{n}{W:y4 n}{h}(B:ag W h)(M:(0:ai n)∈W)(P:h 0=1)(o:∀m i j,ab h 0 m i j=0)(_hpdg0:∀k i j,pd k (λ y=>h y i j) 0=0)(i j k l:Fin n):aq h 0 l i j k+aq h 0 k i j l=0:=by
 have L a b:au h 0 a b=if a=b then 1 else 0:=by simp[au,P,one_apply]
 have D p a b:pd p (λ y=>au h y a b) 0=0:=by rw[B.gj M];simp[o]
 have v p m q r:pd p (λ y=>ab h y m q r) 0=(1/2:Q)*(pd p (pd q (λ y=>h y r m)) 0+pd p (pd r (λ y=>h y q m)) 0-pd p (pd m (λ y=>h y q r)) 0):=by
  have d a b c:zI (pd a (λ y=>h y b c)) 0:=((bW B.isOpen (B.f8 b c) a).contDiffAt (z3 B.isOpen M)).differentiableAt iN;have A a b:zI (λ y=>au h y a b) 0:=((B.gh a b).contDiffAt (z3 B.isOpen M)).differentiableAt iN;have H a:zI (λ y=>pd q (λ z=>h z r a) y+pd r (λ z=>h z q a) y-pd a (λ z=>h z q r) y) 0:=((d q r a).fun_add (d r q a)).sub (d a q r);dsimp only[ab];rw[aE _ (i6 λ a _=>(A m a).fun_mul (H a))];congr 1;rw[bc (f:=λ a y=>au h y m a*(pd q (λ z=>h z r a) y+pd r (λ z=>h z q a) y-pd a (λ z=>h z q r) y)) univ λ a _=>(A m a).fun_mul (H a)];have sub a:pd p (λ y=>au h y m a*(pd q (λ z=>h z r a) y+pd r (λ z=>h z q a) y-pd a (λ z=>h z q r) y)) 0=(if m=a then 1 else 0)*(pd p (pd q (λ z=>h z r a)) 0+pd p (pd r (λ z=>h z q a)) 0-pd p (pd a (λ z=>h z q r)) 0):=by rw[a2 (A m a) (H a),D,kv,ky,L,cB (f:=λ y=>pd q (λ z=>h z r a) y+pd r (λ z=>h z q a) y) ((d q r a).fun_add (d r q a)) (d a q r),dd (d q r a) (d r q a)]
  simp[sub]
 have J p q a b:pd p (pd q (λ y=>h y a b)) 0=pd p (pd q (λ y=>h y b a)) 0:=by
  have K:pd q (λ y=>h y a b)=ᶠ[z0 0] pd q (λ y=>h y b a):=by filter_upwards[z3 B.isOpen M]with y hy;have R:(λ z=>h z a b)=ᶠ[z0 y] (λ z=>h z b a):=g2 (z3 B.isOpen hy) λ z S=>B.symm S a b;simp[pd,R.fderiv_eq]
  simp[pd,K.fderiv_eq]
 have O p q a b:=dt (B.gf M a b) p q;rw[dQ o,dQ o,v i l j k,v j l i k,v i k j l,v j k i l];linarith[J i j l k,J j i l k,O i j k l,O i k j l,O i l j k,O j k i l,O j l i k,J i k j l,J i l j k,J j k i l,J j l i k]
lemma dn{n}(g:y5 n)(x:ai n)(i j k l:Fin n):az g x j i k l= -az g x i j k l:=by
 dsimp only[az]
 rw[sc λ m=>show g x l m*aq g x m j i k= -(g x l m*aq g x m i j k)
  by rw[dA g x m i j k,kI],jy]
lemma bC{n}{V:y4 n}{g}(z:ag V g){x}(H:x∈V)(i j k l:Fin n):az g x i j l k= -az g x i j k l:=by
 obtain⟨W,h,o,h0W,v,hp0,-,hchr0,hpdg0,-⟩:=bd z H;have B:=z.gs o;have D r s:ad h g 0 r s=if r=s then 1 else 0:=by simp[hp0,one_apply]
 suffices az g (h 0) i j l k+az g (h 0) i j k l=0 by rw[<-v];linarith
 refine fy (T:=λ p q r s=>az g (h 0) p q s r+az g (h 0) p q r s) (o.det_ne 0 h0W) (λ a b c d=>?_) i j k l
 have A:∑p,∑q,∑r,∑s,aw h 0 p a*aw h 0 q b*aw h 0 r c*aw h 0 s d*az g (h 0) p q s r=az (ad h g) 0 a b d c:=by rw[dY z o h0W];exact z6 λ _ _=>(jt.trans<|z6 λ _ _=>by ring)
 simp only[kp,jw,A,<-dY z o h0W];simp only[az,D,kO,kt,kv,jB,jF,↓reduceIte];exact e9 B h0W hp0 hchr0 hpdg0 a b d c
lemma cV{n}{V:y4 n}{g}(d:ag V g){x}(h:x∈V)(i j k l:Fin n):az g x i j k l+az g x j k i l+az g x k i j l=0:=by simp only[az,<-jw,<-kp,fD d h,kw,jz]
lemma en{n}{V:y4 n}{g}(d:ag V g){x}(h:x∈V)(i j k l:Fin n):az g x k l i j=az g x i j k l:=by have o:=cV d h i j k l;have r:=cV d h j k l i;have v:=cV d h k l i j;have z:=cV d h l i j k;linarith[o,r,v,z,bC d h i j k l,bC d h k l i j,bC d h j k i l,bC d h l i j k,dn g x i k j l,bC d h i k j l,dn g x j l k i,bC d h j l k i]
lemma fJ{n}{V:y4 n}{g}(v:ag V g){x}(K:x∈V)(j k:Fin n):c8 g x k j=c8 g x j k:=by
 obtain⟨W,h,l,h0W,o,hp0,-,-,-,-⟩:=bd v K;have A:=v.gs l;have J a b:ad h g 0 a b=if a=b then 1 else 0:=by simp[hp0,one_apply]
 have r a b c d:az (ad h g) 0 a b c d=aq (ad h g) 0 d a b c:=by simp[az,J]
 suffices c8 g (h 0) k j-c8 g (h 0) j k=0 by rw[<-o];exact kD.mp this
 refine eQ (T:=λ p q=>c8 g (h 0) q p-c8 g (h 0) p q) (l.det_ne 0 h0W) (λ b c=>?_) j k
 have z:∑p,∑q,aw h 0 p b*aw h 0 q c*c8 g (h 0) q p=c8 (ad h g) 0 c b:=by rw[fd v l h0W,jt];exact z6 λ _ _=>by ring
 simp only[kr,jx,z,<-fd v l h0W,kD];change(∑i,aq (ad h g) 0 i i c b)=∑i,aq (ad h g) 0 i i b c;refine sc λ i=>?_
 have B:=en A h0W i c b i;have D:=dn (ad h g) 0 i b i c;have H:=bC A h0W i b c i;rw[r,r]at B D H;linarith
lemma bi{n}{V:y4 n}{g}(d:ag V g){x}(h:x∈V)(j k:Fin n):af g x k j=af g x j k:=by simp only[af,fJ d h k j,d.symm h k j]
lemma bn{n}{V:y4 n}{g}(d:ag V g){x}(h:x∈V):g x*ae g x=af g x:=by change g x*(au g x*af g x)=af g x;rw[<-iE,show g x*au g x=1 from iS _ (d.det_pos h).ne'.isUnit,iG]
lemma eK{n}{W:y4 n}{h}(D:ag W h)(J:(0:ai n)∈W)(z:∀m i j,ab h 0 m i j=0)(p l i j k:Fin n):be h 0 p l i j k+be h 0 i l j p k+be h 0 j l p i k=0:=by
 have A q a b:be h 0 q l a b k=pd q (pd a (λ y=>ab h y l b k)) 0 -
   pd q (pd b (λ y=>ab h y l a k)) 0:=by
  have d r s t:=((D.f5 r s t).contDiffAt (z3 D.isOpen J)).differentiableAt iN;have o u r s t:=((bW D.isOpen (D.f5 r s t) u).contDiffAt (z3 D.isOpen J)).differentiableAt iN;dsimp only[be];have H:∀m u v,ab h 0 m u v=0:=z;simp only[H,kv,kz,jz,kx];have B:zI (λ y=>∑m,(ab h y l a m*ab h y m b k-ab h y l b m*ab h y m a k)) 0:=i6 λ m _=>((d l a m).fun_mul (d m b k)).fun_sub ((d l b m).fun_mul (d m a k));dsimp only[aq];rw[dd ((o a l b k).fun_sub (o b l a k)) B,cB (o a l b k) (o b l a k),bc univ λ m _=>((d l a m).fun_mul (d m b k)).fun_sub ((d l b m).fun_mul (d m a k))]
  have L m:pd q (λ y=>ab h y l a m*ab h y m b k -
    ab h y l b m*ab h y m a k) 0=0:=by
   rw[cB (f:=λ y=>ab h y l a m*ab h y m b k) ((d l a m).fun_mul (d m b k)) ((d l b m).fun_mul (d m a k)),a2 (d l a m) (d m b k),a2 (d l b m) (d m a k)];simp[z]
  simp[L]
 have K q a b:=dt ((D.f5 l b k).contDiffAt (z3 D.isOpen J)) q a;rw[A p i j,A i j p,A j p i];linarith[K p i j,K p j i,K i j p]
lemma ed{n}(hn:4≤n){V:y4 n}{g}(hg:ag V g)(hW:∀x∈V,∀l i j k,cf g x l i j k=0){x}(hx:x∈V)(i j k:Fin n):bl g x i j k=0:=by
 have c':(4:Q)≤n:=by exact_mod_cast hn
 have cc:(n:Q)-1≠0:=by linarith
 have c4:(n:Q)-2≠0:=by linarith
 obtain⟨W,ψ,Y,b2,b',cd,K,H,A,d⟩:=bd hg hx;let h:=ad ψ g
 have O:ag W h:=hg.gs Y;have o:=z3 O.isOpen b2;have hp a b:h 0 a b=if a=b then 1 else 0:=by simp[h,cd,one_apply]
 suffices hC0:∀a b c,bl h 0 a b c=0 by
  rw[<-b'];exact dR Y b2 _ _ (dD hg Y b2) hC0 i j k
 intro a b c;have b3 m u v w:=((O.gi m u v w).contDiffAt o).differentiableAt iN;have D u v:zI (λ y=>h y u v) 0:=((O.f8 u v).contDiffAt o).differentiableAt iN;have z u v:=((O.gh u v).contDiffAt o).differentiableAt iN;have B u v:=((O.gq u v).contDiffAt o).differentiableAt iN;have L u v:=((O.gd u v).contDiffAt o).differentiableAt iN;have J u v:=((O.gn u v).contDiffAt o).differentiableAt iN;have b4:=(z1 (O.go.contDiffAt o))
 have b1:∀(M:y5 n) (p s:Fin n) (F:Fin n->y7 n),(∀v,M 0 s v=if s=v then 1 else 0)->(∀v,pd p (λ y=>M y s v) 0=0)->(∀v,zI (λ y=>M y s v) 0)->(∀v,zI (F v) 0)->pd p (λ y=>∑v,M y s v*F v y) 0=pd p (F s) 0:=λ M p s F ca cb c2 c1=>by
  rw[bc (f:=λ v y=>M y s v*F v y) univ λ v _=>(c2 v).fun_mul (c1 v)];have:∀v,pd p (λ y=>M y s v*F v y) 0=(if s=v then 1 else 0)*pd p (F v) 0:=λ v=>by rw[a2 (f:=λ y=>M y s v) (c2 v) (c1 v),cb,kv,ky,ca]
  simp[this]
 have R q r s:∑l,pd l (λ y=>aq h y l q r s) 0=pd q (λ y=>c8 h y r s) 0-pd r (λ y=>c8 h y q s) 0:=by
  have hb:∑l,(pd l (λ y=>aq h y l q r s) 0+pd q (λ y=>aq h y l r l s) 0+pd r (λ y=>aq h y l l q s) 0)=0:=jD λ l _=>by simpa[be,h,H]using eK O b2 H l l q r s
  have h1 l:pd q (λ y=>aq h y l r l s) 0= -pd q (λ y=>aq h y l l r s) 0:=by rw[show(λ y=>aq h y l r l s)=λ y=> -aq h y l l r s from
   funext λ y=>dA h y l l r s,fv]
  simp only[jw,h1,jy,<-bc (f:=λ l y=>aq h y l l r s) univ λ l _=>b3 l l r s,<-bc (f:=λ l y=>aq h y l l q s) univ λ l _=>b3 l l q s]at hb;dsimp only[c8];linarith
 have P q:2*∑l,pd l (λ y=>c8 h y q l) 0=pd q (aF h) 0:=by
  have hs:∑s,∑l,pd l (λ y=>aq h y l q s s) 0=∑s,(pd q (λ y=>c8 h y s s) 0-pd s (λ y=>c8 h y q s) 0):=sc λ s=>R q s s
  have hS:pd q (aF h) 0=∑s,pd q (λ y=>c8 h y s s) 0:=by
   change pd q (λ y=>∑u,∑v,au h y u v*c8 h y u v) 0=_
   rw[bc (f:=λ u y=>∑v,au h y u v*c8 h y u v) univ λ u _=>i6 λ v _=>(z u v).fun_mul (B u v)];exact sc λ s=>b1 (au h) q s (λ v y=>c8 h y s v) (K s) (d q s) (z s) (B s)
  have hL:∑s,∑l,pd l (λ y=>aq h y l q s s) 0=∑l,pd l (λ y=>c8 h y q l) 0:=by
   rw[jt];refine sc λ l=>?_
   have U:(λ y=>∑s,∑r,au h y s r*az h y q s r l)=ᶠ[z0 0]
     λ y=>c8 h y q l:=g2 o λ y hy=>by
    have e1 s r:az h y q s r l=∑m,h y r m*aq h y m s q l:=by rw[dn,bC O hy,neg_neg];rfl
    simp_rw[e1,ju];refine(sc λ s=>jt).trans ?_
    simp[<-mul_assoc,<-sum_mul,O.gl hy,c8]
   have c5 s r:zI (λ y=>az h y q s r l) 0:=i6 λ m _=>(D l m).fun_mul (b3 m q s r)
   refine(Eq.symm ?_).trans
    (show pd l (λ y=>∑s,∑r,au h y s r*az h y q s r l) 0=_ by simp[pd,U.fderiv_eq])
   rw[bc (f:=λ s y=>∑r,au h y s r*az h y q s r l) univ λ s _=>i6 λ r _=>(z s r).fun_mul (c5 s r)];refine sc λ s=>(b1 (au h) l s _ (K s) (d l s) (z s) (c5 s)).trans (b1 h l l (λ m y=>aq h y m q s s) (hp l) (A l l) (D l) λ m=>b3 m q s s)
  rw[jx,hL,<-hS]at hs;linarith
 have S p u v:pd p (λ y=>af h y u v) 0=((n:Q)-2)⁻¹*(pd p (λ y=>c8 h y u v) 0-(2*((n:Q)-1))⁻¹*pd p (aF h) 0*(if u=v then 1 else 0)):=by have hd:=(b4.const_mul (2*((n:Q)-1))⁻¹).fun_mul (D u v);dsimp only[af];rw[aE _ ((B u v).fun_sub hd),cB (B u v) hd,a2 (b4.const_mul _) (D u v),aE _ b4,show pd p (λ y=>h y u v) 0=0 from A p u v,kw,kx,hp]
 have a' q:∑l,pd l (λ y=>af h y l q) 0=(2*((n:Q)-1))⁻¹*pd q (aF h) 0:=by
  have br l:pd l (λ y=>c8 h y l q) 0=pd l (λ y=>c8 h y q l) 0:=by have U:(λ y=>c8 h y l q)=ᶠ[z0 0] λ y=>c8 h y q l:=g2 o λ y hy=>fJ O hy q l;simp[pd,U.fderiv_eq]
  simp_rw[S,br,<-ju,jx];simp only[kP,ku,kw,jA,jF,↓reduceIte,show ∑l,pd l (λ y=>c8 h y q l) 0=1/2*pd q (aF h) 0 by linarith[P q]];field_simp[cc,c4];ring
 have c0 l:pd l (λ y=>aq h y l a b c) 0=(if l=a then 1 else 0)*pd l (λ y=>af h y b c) 0 -
   (if l=b then 1 else 0)*pd l (λ y=>af h y a c) 0+
   pd l (λ y=>af h y l a) 0*(if b=c then 1 else 0) -
   pd l (λ y=>af h y l b) 0*(if a=c then 1 else 0):=by
  have U:(λ y=>aq h y l a b c)=ᶠ[z0 0] λ y=>(if l=a then 1 else 0)*af h y b c-(if l=b then 1 else 0)*af h y a c+ae h y l a*h y b c-ae h y l b*h y a c:=g2 o λ y hy=>kD.mp<|by
   change cf h y l a b c=0;rw[dM hg Y hy];simp[hW (ψ y) (Y.mapsTo hy)]
  have d1:=(L b c).const_mul (if l=a then (1:Q)else 0);have d2:=(L a c).const_mul (if l=b then (1:Q)else 0);have d3:=(J l a).fun_mul (D b c);have d4:=(J l b).fun_mul (D a c);have cz:pd l (λ y=>aq h y l a b c) 0=pd l (λ y=>(if l=a then 1 else 0)*af h y b c-(if l=b then 1 else 0)*af h y a c+ae h y l a*h y b c-ae h y l b*h y a c) 0:=by simp[pd,U.fderiv_eq]
  rw[cz,cB ((d1.fun_sub d2).fun_add d3) d4,dd (d1.fun_sub d2) d3,cB d1 d2,aE _ (L b c),aE _ (L a c),a2 (J l a) (D b c),a2 (J l b) (D a c),show pd l (λ y=>h y b c) 0=0 from A l b c,show pd l (λ y=>h y a c) 0=0 from A l a c,kw,kw,kx,kx];dsimp only[ae];rw[b1 (au h) l l (λ r y=>af h y r a) (K l) (d l l) (z l) λ r=>L r a,b1 (au h) l l (λ r y=>af h y r b) (K l) (d l l) (z l) λ r=>L r b,hp,hp]
 have c3:bl h 0 a b c=pd a (λ y=>af h y b c) 0 -
  pd b (λ y=>af h y a c) 0:=by simp[bl,aK,h,H]
 have hL:∑l,pd l (λ y=>aq h y l a b c) 0=bl h 0 a b c+(2*((n:Q)-1))⁻¹*pd a (aF h) 0*(if b=c then 1 else 0) -
   (2*((n:Q)-1))⁻¹*pd b (aF h) 0*(if a=c then 1 else 0):=by
  simp_rw[c0,jx,jw,<-jv,a'];simp[c3]
 have hR:pd a (λ y=>c8 h y b c) 0-pd b (λ y=>c8 h y a c) 0=((n:Q)-2)*bl h 0 a b c+(2*((n:Q)-1))⁻¹*pd a (aF h) 0*(if b=c then 1 else 0) -
   (2*((n:Q)-1))⁻¹*pd b (aF h) 0*(if a=c then 1 else 0):=by
  rw[c3,S a b c,S b a c];field_simp[c4];ring
 exact(kF.mp (show((n:Q)-3)*bl h 0 a b c=0 by
  linarith[R a b c,hL,hR])).resolve_left (by linarith)
lemma eW(g:y5 1)(x:ai 1)(l i j k:Fin 1):aq g x l i j k=0:=by have d:=jr i j;subst d;linarith[dA g x l i i k]
lemma fF{V:y4 2}{g}(S:ag V g){x}(hx:x∈V)(l i j k:Fin 2):aq g x l i j k=(aF g x/2)*((if l=i then 1 else 0)*g x j k-(if l=j then 1 else 0)*g x i k):=by
 obtain⟨W,o,A,h0W,O,hp0,hgi0,-,-,-⟩:=bd S hx;let h:=ad o g
 have hh:ag W h:=S.gs A;have hp a b:h 0 a b=if a=b then 1 else 0:=by simp[h,hp0,one_apply]
 have br a b c d:az h 0 a b c d=aq h 0 d a b c:=by simp[az,hp]
 have z:=dA h 0;have B a b c d:aq h 0 c a b d= -aq h 0 d a b c:=by simpa[br]using bC hh h0W a b c d
 have b1:aF h 0=2*aq h 0 0 0 1 1:=by
  have b3:∀u v,au h 0 u v=if u=v then 1 else 0:=hgi0;have b' u v:c8 h 0 u v=aq h 0 0 0 u v+aq h 0 1 1 u v:=by change(∑m:Fin 2,aq h 0 m m u v)=_;simp[Fin.sum_univ_two]
  simp only[aF,b',Fin.sum_univ_two,b3];have Y:aq h 0 1 1 0 0=aq h 0 0 0 1 1:=by linarith[z 1 0 1 0,B 0 1 0 1,B 0 1 1 0]
  have U:aq h 0 0 0 0 0=0:=by linarith[z 0 0 0 0]
  have a':aq h 0 1 1 1 1=0:=by linarith[z 1 1 1 1]
  simp[U,a',Y];ring
 have L:∀d a b c:Fin 2,aq h 0 d a b c=(aF h 0/2)*((if d=a then 1 else 0)*h 0 b c-(if d=b then 1 else 0)*h 0 a c):=by
  intro d a b c;rw[b1,hp b c,hp a c];have H:=λ p q=>z p 0 0 q;have K:=λ p q=>z p 1 1 q;have P:=λ p q=>B p q 0 0;have R:=λ p q=>B p q 1 1;have s1:=z 0 0 1 1;have s2:=B 0 1 1 0;have s3:=z 1 0 1 0
  fin_cases d<;>fin_cases a<;>fin_cases b<;>fin_cases c<;>simp<;>linarith[H 0 0,H 0 1,H 1 0,H 1 1,K 0 0,K 0 1,K 1 0,K 1 1,P 0 1,P 1 0,R 0 1,R 1 0,s1,s2,s3]
 let J:=aw o 0
 let T:Fin 2->Fin 2->Fin 2->Fin 2->Q:=λ d a b c=>aq g (o 0) d a b c-(aF g (o 0)/2)*((if d=a then 1 else 0)*g (o 0) b c-(if d=b then 1 else 0)*g (o 0) a c)
 have D d a b c:∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*T p q r s=0:=by
  have b4:∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*((if p=q then (1:Q)else 0)*g (o 0) r s)=(if d=a then 1 else 0)*h 0 b c:=by
   rw[<-cC (A.det_ne 0 h0W) d a,jv];refine sc λ p=>?_
   have hs q:(∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*((if p=q then (1:Q)else 0)*g (o 0) r s))=if p=q then (aw o 0)⁻¹ d p*aw o 0 q a*h 0 b c else 0:=by
    split_ifs
    · dsimp only[h,ad,J];rw[ju];refine sc λ r=>?_
      rw[ju];exact sc λ s=>by ring
    · simp
   rw[sc λ q=>hs q];simp
  have M:∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*((if p=r then (1:Q)else 0)*g (o 0) q s)=(if d=b then 1 else 0)*h 0 a c:=by
   rw[<-cC (A.det_ne 0 h0W) d b,jv];refine sc λ p=>?_
   dsimp only[h,ad];rw[ju];refine sc λ q=>?_
   have hs r:(∑s,J⁻¹ d p*J q a*J r b*J s c*((if p=r then (1:Q)else 0)*g (o 0) q s))=if p=r then (aw o 0)⁻¹ d p*aw o 0 r b*∑s,aw o 0 q a*aw o 0 s c*g (o 0) q s else 0:=by
    split_ifs
    · dsimp only[J];rw[ju];exact sc λ _=>by ring
    · simp
   rw[sc λ r=>hs r];simp
  dsimp only[T]
  have b2:(∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*((aF g (o 0)/2)*((if p=q then 1 else 0)*g (o 0) r s -
     (if p=r then 1 else 0)*g (o 0) q s)))=
    (aF h 0/2)*((if d=a then 1 else 0)*h 0 b c -
     (if d=b then 1 else 0)*h 0 a c):=by
   rw[show aF h 0=aF g (o 0)from ee S A h0W,<-b4,<-M,kr];simp only[ju,<-jx];exact y3 λ _ _ _ _=>by ring
  have c0:(∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*(aq g (o 0) p q r s-(aF g (o 0)/2)*((if p=q then 1 else 0)*g (o 0) r s-(if p=r then 1 else 0)*g (o 0) q s)))=(∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*aq g (o 0) p q r s) -
    (∑p,∑q,∑r,∑s,J⁻¹ d p*J q a*J r b*J s c*((aF g (o 0)/2)*((if p=q then 1 else 0)*g (o 0) r s -
     (if p=r then 1 else 0)*g (o 0) q s))):=by
   simp only[<-jx];exact y3 λ _ _ _ _=>kr _ _ _
  rw[c0];exact kD.mpr ((cO S A h0W d a b c).symm.trans ((L d a b c).trans b2.symm))
 rw[<-O];exact kD.mp (dK (A.det_ne 0 h0W) D l i j k)
lemma eP{V:y4 3}{g}(hg:ag V g){x}(hx:x∈V)(l i j k:Fin 3):cf g x l i j k=0:=by
 obtain⟨W,ψ,b2,h0W,b3,hp0,hgi0,-,-,-⟩:=bd hg hx;let h:=ad ψ g
 have hh:ag W h:=hg.gs b2;rw[<-b3];refine dK (b2.det_ne 0 h0W) (λ d a b c=>?_) l i j k
 rw[<-dM hg b2 h0W];have hp u v:h 0 u v=if u=v then 1 else 0:=by simp[h,hp0,one_apply]
 have br:∀u v,au h 0 u v=if u=v then 1 else 0:=hgi0;have b' p q r s:az h 0 p q r s=aq h 0 s p q r:=by simp[az,hp]
 have J:=dA h 0;have K p q r s:aq h 0 r p q s= -aq h 0 s p q r:=by simpa[b']using bC hh h0W p q r s
 have ps p q r s:aq h 0 q r s p=aq h 0 s p q r:=by simpa[b']using en hh h0W p q r s
 have b4 u v:ae h 0 u v=af h 0 u v:=by simp[ae,br]
 have hP u v:af h 0 u v=c8 h 0 u v-(1/4:Q)*aF h 0*(if u=v then 1 else 0):=by simp only[af,Nat.cast_ofNat,hp];ring
 have hS:aF h 0=∑u:Fin 3,c8 h 0 u u:=by simp[aF,br]
 have o:∀{u v e:Fin 3},u≠v->e≠u->e≠v->∀F:Fin 3->Q,∑m:Fin 3,F m=F u+F v+F e:=λ{u v e} huv heu hev F=>by
  have b1:(univ:Finset (Fin 3))={u,v,e}:=by ext m;simp only[jF,mem_insert,mem_singleton,true_iff];omega
  rw[b1,sum_insert (by simp[huv,heu.symm]),sum_insert (by simp[hev.symm]),sum_singleton,add_assoc]
 have a':∀{u v:Fin 3},u≠v->∃e:Fin 3,e≠u∧e≠v:=λ{u v} _=>by
  rcases(show ∃k:Fin 3,k≠u∧k≠v by
   by_cases h0:(0:Fin 3)≠u∧(0:Fin 3)≠v; · exact⟨0,h0⟩
   by_cases h1:(1:Fin 3)≠u∧(1:Fin 3)≠v; · exact⟨1,h1⟩
   exact⟨2,by omega,by omega⟩)with⟨e,he⟩
  exact⟨e,he⟩
 change aq h 0 d a b c-((if d=a then 1 else 0)*af h 0 b c - (if d=b then 1 else 0)*af h 0 a c+ae h 0 d a*h 0 b c - ae h 0 d b*h 0 a c)=0;rw[b4 d a,b4 d b,hp b c,hp a c];by_cases z:a=b
 · subst z;have:=J d a a c;simp;linarith
 by_cases U:d=c
 · subst U;have h0:aq h 0 d a b d=0:=by linarith[K a b d d]
   rw[h0];by_cases h1:d=a<;>by_cases h2:d=b<;>simp[h1,h2,eq_comm,bi hh h0W]
 obtain⟨e,O,P⟩:=a' z;have M(u v:Fin 3):aq h 0 v v u u=aq h 0 u u v v:=by linarith[J v u v u,K u v u v,K u v v u]
 have Y(u v:Fin 3):aq h 0 u u u v=0:=by linarith[J u u u v]
 have c2(u v:Fin 3):aq h 0 u v u u=0:=by linarith[K v u u u]
 have L:∀{u v w:Fin 3},u≠v->w≠u->w≠v->af h 0 u u+af h 0 v v=aq h 0 u u v v:=λ{u v w} huv hwu hwv=>by rw[hP u u,hP v v,hS,o huv hwu hwv (λ m=>c8 h 0 m m)];dsimp only[c8];rw[o huv hwu hwv (λ m=>aq h 0 m m u u),o huv hwu hwv (λ m=>aq h 0 m m v v),o huv hwu hwv (λ m=>aq h 0 m m w w)];simp only[↓reduceIte];linarith[Y u u,Y v v,Y w w,M u v,M u w,M v w]
 have D:∀{u v w:Fin 3},u≠v->w≠u->w≠v->af h 0 u v=aq h 0 w w u v:=λ{u v w} huv hwu hwv=>by rw[hP u v,kR huv,kw,kz];dsimp only[c8];rw[o huv hwu hwv (λ m=>aq h 0 m m u v)];linarith[Y u v,c2 v u,ps v v v u,ps u v v v,J v v u v]
 have c1:d=a∨d=b∨d=e:=by omega
 have c0:c=a∨c=b∨c=e:=by omega
 have H:=Ne.symm z;have A:=Ne.symm O;have B:=Ne.symm P
 rcases c1 with S | S | S<;>rcases c0 with R | R | R
 · exact absurd (S.trans R.symm) U
 · rw[S,R];simp[z];linarith[L z O P]
 · rw[S,R];simp[z,A,B];linarith[D B z A]
 · rw[S,R];simp[H];linarith[L z O P,J b a b a,K a b b a]
 · exact absurd (S.trans R.symm) U
 · rw[S,R];simp[H,A,B];linarith[D A H B,J b a b e]
 · rw[S,R];simp[O,P,H]
   linarith[D B z A,bi hh h0W e b,K a b a e]
 · rw[S,R];simp[O,P,z]
   linarith[D A H B,bi hh h0W e a,K b a b e,J e a b b]
 · exact absurd (S.trans R.symm) U
lemma fq{n}(d:y6 n)(u:y7 n)(g:y5 n):ad d (am u g)=am (u∘d) (ad d g):=by ext x i j;simp only[ad,am,iB,kk,comp_apply,ju];exact z6 λ a b=>by ring
lemma fL{n}(hn:3≤n){V:y4 n}{g}{u:y7 n}(hg:ag V g)(hu:zD u V){x}(hx:x∈V)(i j k:Fin n):bl (am u g) x i j k=bl g x i j k+∑m,cf g x m i j k*pd m u x:=by
 obtain⟨W,o,A,z,cd,e1,Y,K,b4,O⟩:=bd hg hx;let h:=ad o g
 let v:=u∘o
 have H:ag W h:=hg.gs A;have hv:zD v W:=hu.comp A.smooth A.mapsTo;have hp a b:h 0 a b=if a=b then 1 else 0:=by simp[h,e1,one_apply]
 have b2 a b c:bl (am v h) 0 a b c=bl h 0 a b c+∑m,cf h 0 m a b c*pd m v 0:=by
  have d2:=(z5 hv (z3 H.isOpen z));have cc p:=fx d2 p;have l p:=(z1 (cc p));have J p q:=(fx (cc q) p).differentiableAt iN;have R m p q:=((H.f5 m p q).contDiffAt (z3 H.isOpen z)).differentiableAt iN;have c4 p q:zI (λ y=>h y p q) 0:=((H.f8 p q).contDiffAt (z3 H.isOpen z)).differentiableAt iN;have B p q:=((H.gh p q).contDiffAt (z3 H.isOpen z)).differentiableAt iN;have d4 p q:=((H.gd p q).contDiffAt (z3 H.isOpen z)).differentiableAt iN;have cz p q:=dt d2 p q;have d3 p q r:=dt (cc r) p q
  have b3 p q r:pd p (λ y=>bt h v y q r) 0= -pd p (pd q (pd r v)) 0+∑m,pd p (λ y=>ab h y m q r) 0*pd m v 0+(pd p (pd q v) 0*pd r v 0+pd q v 0*pd p (pd r v) 0) -
    (if q=r then 1 else 0)*∑m,pd p (pd m v) 0*pd m v 0:=by
   dsimp only[bt];have D:zI (λ y=>∑m,ab h y m q r*pd m v y) 0:=i6 λ m _=>(R m q r).fun_mul (l m);have dv:=((J q r).fun_sub D).fun_neg.fun_add ((l q).fun_mul (l r))
   have c3:zI
     (λ y=>∑s,∑t,au h y s t*pd s v y*pd t v y) 0:=
    i6 λ s _=>i6 λ t _=>((B s t).fun_mul (l s)).fun_mul (l t)
   have dP:zI
     (λ y=>(1/2:Q)*(∑s,∑t,au h y s t*pd s v y*pd t v y)*h y q r) 0:=
    (c3.const_mul _).fun_mul (c4 q r)
   rw[cB dv dP,dd ((J q r).fun_sub D).fun_neg ((l q).fun_mul (l r)),fv,cB (J q r) D,a2 (l q) (l r),bc (f:=λ m y=>ab h y m q r*pd m v y) univ λ m _=>(R m q r).fun_mul (l m)];have sc m:pd p (λ y=>ab h y m q r*pd m v y) 0=pd p (λ y=>ab h y m q r) 0*pd m v 0:=by rw[a2 (R m q r) (l m),show ab h 0 m q r=0 from K m q r,kv,kx]
   rw[a2 (c3.const_mul _) (c4 q r),aE _ c3,show pd p (λ y=>h y q r) 0=0 from b4 p q r,kw,kx,hp,bc (f:=λ s y=>∑t,au h y s t*pd s v y*pd t v y) univ λ s _=>i6 λ t _=>((B s t).fun_mul (l s)).fun_mul (l t)]
   have sN s:pd p (λ y=>∑t,au h y s t*pd s v y*pd t v y) 0=2*(pd p (pd s v) 0*pd s v 0):=by
    rw[bc (f:=λ t y=>au h y s t*pd s v y*pd t v y) univ λ t _=>((B s t).fun_mul (l s)).fun_mul (l t)];have st t:pd p (λ y=>au h y s t*pd s v y*pd t v y) 0=(if s=t then 1 else 0)*(pd p (pd s v) 0*pd t v 0+pd s v 0*pd p (pd t v) 0):=by rw[a2 ((B s t).fun_mul (l s)) (l t),a2 (B s t) (l s),show pd p (λ y=>au h y s t) 0=0 from O p s t,show au h 0 s t=if s=t then 1 else 0 from Y s t];ring
    simp only[st,kO,kt,kv,jB,jF,↓reduceIte];ring
   simp_rw[sc,sN,<-ju];ring
  have ca p q r:pd p (λ y=>af (am v h) y q r) 0=pd p (λ y=>af h y q r) 0+pd p (λ y=>bt h v y q r) 0:=by
   have e0:(λ y=>af (am v h) y q r)=ᶠ[z0 0]
     (λ y=>af h y q r+bt h v y q r):=
    g2 (z3 H.isOpen z) λ y hy=>cU hn H hv hy q r
   have d':pd p (λ y=>af (am v h) y q r) 0=pd p (λ y=>af h y q r+bt h v y q r) 0:=by simp[pd,e0.fderiv_eq]
   have dp:zI (λ y=>bt h v y q r) 0:=(((J q r).fun_sub (i6 λ m _=>(R m q r).fun_mul (l m))).fun_neg.fun_add ((l q).fun_mul (l r))).fun_sub<|((i6 λ s _=>i6 λ t _=>((B s t).fun_mul (l s)).fun_mul (l t)).const_mul _).fun_mul (c4 q r);rw[d',dd (d4 q r) dp]
  have S:∀m p q,ab h 0 m p q=0:=K;have c5:∀p q,au h 0 p q=if p=q then 1 else 0:=Y
  have L m p q:ab (am v h) 0 m p q=pd p v 0*(if m=q then 1 else 0)+pd q v 0*(if m=p then 1 else 0) -
    (if p=q then 1 else 0)*pd m v 0:=by
   rw[cK H hv z];simp[S,hp,c5]
  have a' m:ab (am v h) 0 m b a=ab (am v h) 0 m a b:=by rw[L,L];by_cases h':a=b<;>(simp[h',eq_comm];try ring)
  have M p q:bt h v 0 p q= -pd p (pd q v) 0+pd p v 0*pd q v 0 -
    (1/2:Q)*(if p=q then 1 else 0)*∑s,pd s v 0*pd s v 0:=by
   simp only[bt,S,kv,jz,kz,hp,c5,kO,kt,jB,jF,↓reduceIte];ring
  have dq:bt h v 0 a b=bt h v 0 b a:=by rw[M,M,cz a b];by_cases h':a=b<;>(simp[h',eq_comm];try ring)
  have c2 p q:∑m,ab (am v h) 0 m p c*af (am v h) 0 q m=pd p v 0*(af h 0 q c+bt h v 0 q c)+pd c v 0*(af h 0 q p+bt h v 0 q p) -
    (if p=c then 1 else 0)*((∑m,pd m v 0*af h 0 q m)+∑m,pd m v 0*bt h v 0 q m):=by
   simp only[L,cU hn H hv z,ks,kq,jx,jw,kP,ku,kw,kO,kv,jA,jF,↓reduceIte]
   congr 1;by_cases e2:p=c<;>simp[e2,<-sum_add_distrib,mul_add]
  have U q:∑m,pd m v 0*bt h v 0 q m= -(∑m,pd q (pd m v) 0*pd m v 0)+(1/2:Q)*pd q v 0*∑s,pd s v 0*pd s v 0:=by
   simp_rw[M,kr,kp,jx,jw];have s1:∑m,pd m v 0* -pd q (pd m v) 0= -∑m,pd q (pd m v) 0*pd m v 0:=by rw[<-jy];exact sc λ _=>by ring
   have s2:∑m,pd m v 0*(pd q v 0*pd m v 0)=pd q v 0*∑s,pd s v 0*pd s v 0:=by rw[ju];exact sc λ _=>by ring
   have s3:∑m,pd m v 0*((1/2:Q)*(if q=m then 1 else 0)*∑s,pd s v 0*pd s v 0)=(1/2:Q)*pd q v 0*∑s,pd s v 0*pd s v 0:=by simp;ring
   rw[s1,s2,s3];ring
  have b':∑m,cf h 0 m a b c*pd m v 0=(∑m,(pd a (λ y=>ab h y m b c) 0 -
     pd b (λ y=>ab h y m a c) 0)*pd m v 0) -
    pd a v 0*af h 0 b c+pd b v 0*af h 0 a c -
    (if b=c then 1 else 0)*(∑m,pd m v 0*af h 0 a m)+
    (if a=c then 1 else 0)*(∑m,pd m v 0*af h 0 b m):=by
   have d1 m q:ae h 0 m q=af h 0 q m:=by change(∑r,au h 0 m r*af h 0 r q)=_;simp[c5,bi H z]
   have ea m:cf h 0 m a b c*pd m v 0=(pd a (λ y=>ab h y m b c) 0 -
      pd b (λ y=>ab h y m a c) 0)*pd m v 0 -
     (if m=a then pd m v 0*af h 0 b c else 0)+
     (if m=b then pd m v 0*af h 0 a c else 0) -
     (if b=c then 1 else 0)*(pd m v 0*af h 0 a m)+
     (if a=c then 1 else 0)*(pd m v 0*af h 0 b m):=by
    dsimp only[cf];rw[dQ S,d1 m a,d1 m b,hp b c,hp a c]
    split_ifs<;>ring
   simp_rw[ea];simp only[jw,jx,<-ju,jA,jF,↓reduceIte]
  dsimp only[bl,aK];simp only[jw,a',ca,c2,S,kv,jz,kz,kx];rw[b',b3 a b c,b3 b a c,dq,bi H z b a,U a,U b,M b c,M a c]
  have e3:∑m,(pd a (λ y=>ab h y m b c) 0 -
    pd b (λ y=>ab h y m a c) 0)*pd m v 0=
    (∑m,pd a (λ y=>ab h y m b c) 0*pd m v 0) -
    (∑m,pd b (λ y=>ab h y m a c) 0*pd m v 0):=by
   simp only[ks,jx]
  have c1:=d3 a b c;have c0:=cz a b;rw[e3,c1,c0];ring
 have br a b c:bl (am v h) 0 a b c=∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*(bl g (o 0) p q r+∑m,cf g (o 0) m p q r*pd m u (o 0)):=by
  rw[b2 a b c,dD hg A z];have cb m:pd m v 0=∑s,aw o 0 s m*pd s u (o 0):=dX ((hu.contDiffAt (z3 hg.isOpen (A.mapsTo z))).differentiableAt iN) ((A.smooth.contDiffAt (A.isOpen.mem_nhds z)).differentiableAt iN) m;have c' d s:∑m,(aw o 0)⁻¹ m d*aw o 0 s m=if s=d then 1 else 0:=by simpa[mul_apply,one_apply,mul_comm]using jH (iS (aw o 0) (A.det_ne 0 z).isUnit) s d
  have hw:∑m,cf h 0 m a b c*pd m v 0=∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*∑d,cf g (o 0) d p q r*pd d u (o 0):=by
   have c':=c6 (A.det_ne 0 z)
   have h1 d:∑m,(aw o 0)⁻¹ m d*pd m v 0=pd d u (o 0):=by
    simp_rw[cb]
    calc
     ∑m,(aw o 0)⁻¹ m d*∑s,aw o 0 s m*pd s u (o 0)
      =∑s,(∑m,(aw o 0)⁻¹ m d*aw o 0 s m)*pd s u (o 0):=by simp only[ju,jv,kn];exact jt
     _=pd d u (o 0):=by simp[c']
   have h2 m:cf h 0 m a b c*pd m v 0=∑d,((aw o 0)⁻¹ m d*pd m v 0)*∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*cf g (o 0) d p q r:=by rw[dM hg A z];simp only[jv,ju];exact y3 λ _ _ _ _=>by ring
   simp_rw[h2];rw[jt];have h3 d:∑m,((aw o 0)⁻¹ m d*pd m v 0)*(∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*cf g (o 0) d p q r)=∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*(cf g (o 0) d p q r*pd d u (o 0)):=by rw[<-jv,h1 d];simp only[ju];exact y2 λ _ _ _=>by ring
   simp_rw[h3];rw[jt];refine sc λ p=>?_
   rw[jt];refine sc λ q=>?_
   rw[jt];exact sc λ r=>(ju _ _ _).symm
  rw[hw];simp only[kp,jw]
 have P a b c:bl (am v h) 0 a b c=∑p,∑q,∑r,aw o 0 p a*aw o 0 q b*aw o 0 r c*bl (am u g) (o 0) p q r:=by have:am v h=ad o (am u g):=(fq o u g).symm;rw[this];exact dD (hg.gB hu) A z a b c
 have b1:∀p q r,bl (am u g) (o 0) p q r -
   (bl g (o 0) p q r+∑m,cf g (o 0) m p q r*pd m u (o 0))=0:=
  dR A z _ (λ _ _ _=>0)
   (λ a b c=>by simp only[kr,jx,<-P,<-br,kA])
   (λ _ _ _=>rfl)
 rw[<-cd];exact kD.mp (b1 i j k)
lemma fm{V:y4 3}{g}{u:y7 3}(d:ag V g)(l:zD u V){x}(h:x∈V)(i j k:Fin 3):bl (am u g) x i j k=bl g x i j k:=by rw[fL (by norm_num) d l h];simp[eP d h]
lemma eB{V:y4 3}{g}{u:y7 3}(d:ag V g)(o:zD u V){x}(h:x∈V):a4 (am u g) x=exp (-6*u x)*a4 g x:=by
 have l:exp (-2*u x)*exp (-2*u x)*exp (-2*u x)=exp (-6*u x):=by rw[<-exp_add,<-exp_add];congr 1;ring
 dsimp only[a4];simp only[eh d u h,fm d o h,ju];refine y3 λ i j k a=>z6 λ b c=>?_
 rw[<-l];ring
def aj{n}(g:y5 n)(x:ai n)(u v:ai n):Q:=∑i,∑j,g x i j*u i*v j
def fc{n}(X:y6 n)(f:y7 n)(x:ai n):Q:=∑i,X x i*pd i f x
def ay{n}(g:y5 n)(X Y:y6 n)(x:ai n):ai n:=λ l=>∑i,X x i*(pd i (λ y=>Y y l) x+∑j,ab g x l i j*Y x j)
def eR{n}(X Y:y6 n)(x:ai n):ai n:=λ l=>∑i,(X x i*pd i (λ y=>Y y l) x-Y x i*pd i (λ y=>X y l) x)
lemma bF{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(u v:ai n):aj g x u v=aj g x v u:=by dsimp only[aj];rw[jt];exact z6 λ i j=>by rw[d.symm h j i];ring
lemma dS{n}{U:y4 n}{g}(k:ag U g){x}(o:x∈U)(u:ai n):0≤aj g x u u:=by
 by_cases h:u=0
 · subst h;simp[aj]
 · have l:=(iv.mp (k.posDef x o)).2 h
   have d:aj g x u u=dotProduct u (g x*ᵥu):=by simp only[aj,dotProduct,mulVec,ju];exact z6 λ i j=>by ring
   exact d▸l.le
lemma bR{n}{U:y4 n}{g}(h:ag U g){x}(o:x∈U){u:ai n}(l:u≠0):0<aj g x u u:=by
 have k:=(iv.mp (h.posDef x o)).2 l;have d:aj g x u u=dotProduct u (g x*ᵥu):=by simp only[aj,dotProduct,mulVec,ju];exact z6 λ i j=>by ring
 exact d▸k
lemma eH{n}(g:y5 n)(x d h v:ai n):aj g x (d+h) v=aj g x d v+aj g x h v:=by simp only[aj,iW,<-jw];exact z6 λ i j=>by ring
lemma cN{n}(g:y5 n)(x u d h:ai n):aj g x u (d+h)=aj g x u d+aj g x u h:=by simp only[aj,iW,<-jw];exact z6 λ i j=>by ring
lemma dH{n}(g:y5 n)(x d h v:ai n):aj g x (d-h) v=aj g x d v-aj g x h v:=by simp only[aj,iX,<-jx];exact z6 λ i j=>by ring
lemma aS{n}(g:y5 n)(x:ai n)(c:Q)(u v:ai n):aj g x (c•u) v=c*aj g x u v:=by simp only[aj,iV,kk,ju];exact z6 λ i j=>by ring
lemma b8{n}(g:y5 n)(x:ai n)(c:Q)(u v:ai n):aj g x u (c•v)=c*aj g x u v:=by simp only[aj,iV,kk,ju];exact z6 λ i j=>by ring
lemma b6{n}{d}(s:Finset d)(g:y5 n)(x:ai n)(u:d->ai n)(v:ai n):aj g x (λ i=>∑a∈s,u a i) v=∑a∈s,aj g x (u a) v:=by
 dsimp only[aj]
 calc
  ∑i,∑j,g x i j*(∑a∈s,u a i)*v j
   =∑i,∑a∈s,∑j,g x i j*u a i*v j:=sc λ i=>by simp only[ju,jv];exact jt
  _=_:=jt
lemma cA{n}{U:y4 n}{g}(d:ag U g){x}(j:x∈U){u:ai n}(h:∀v,aj g x u v=0):u=0:=by by_contra i;linarith[bR d j i,h u]
lemma dr{n}{U:y4 n}{g}(r:ag U g){V:y4 n}(k:lx V)(d:V⊆U){X Y:y6 n}(o:zD X V)(h:zD Y V):zD (ay g X Y) V:=jT.mpr λ l=>i9 λ i _=>(jT.mp o i).mul<|(bW k (jT.mp h l) i).add<|i9 λ j _=>((r.f5 l i j).mono d).mul (jT.mp h j)
lemma cv{n}{U:y4 n}{g}(A:ag U g){V:y4 n}(D:lx V)(o:V⊆U){X Y Z:y6 n}(K:zD Y V)(L:zD Z V){x}(B:x∈V):fc X (λ y=>aj g y (Y y) (Z y)) x=aj g x (ay g X Y x) (Z x)+aj g x (Y x) (ay g X Z x):=by
 have k:=o B;have h a b:zI (λ y=>g y a b) x:=(z1 (A.gf k a b));have d a:=((jT.mp K a).contDiffAt (D.mem_nhds B)).differentiableAt iN;have j a:=((jT.mp L a).contDiffAt (D.mem_nhds B)).differentiableAt iN
 have r i:pd i (λ y=>aj g y (Y y) (Z y)) x=(∑a,∑b,g x a b*(pd i (λ y=>Y y a) x+∑c,ab g x a i c*Y x c)*Z x b)+(∑a,∑b,g x a b*Y x a*(pd i (λ y=>Z y b) x+∑c,ab g x b i c*Z x c)):=by
  dsimp only[aj];rw[bc (f:=λ a y=>∑b,g y a b*Y y a*Z y b) univ λ a _=>i6 λ b _=>((h a b).fun_mul (d a)).mul (j b)]
  have v a:pd i (λ y=>∑b,g y a b*Y y a*Z y b) x=∑b,((∑m,(ab g x m i a*g x m b+ab g x m i b*g x m a))*Y x a*Z x b+g x a b*pd i (λ y=>Y y a) x*Z x b+g x a b*Y x a*pd i (λ y=>Z y b) x):=by
   rw[bc (f:=λ b y=>g y a b*Y y a*Z y b) univ λ b _=>((h a b).fun_mul (d a)).mul (j b)];refine sc λ b=>?_
   rw[a2 (f:=λ y=>g y a b*Y y a) ((h a b).fun_mul (d a)) (j b),a2 (h a b) (d a),A.f6 k i a b];ring
  have l a:pd i (λ y=>∑b,g y a b*Y y a*Z y b) x=(∑b,∑m,ab g x m i a*g x m b*Y x a*Z x b)+(∑b,∑m,ab g x m i b*g x m a*Y x a*Z x b)+(∑b,g x a b*pd i (λ y=>Y y a) x*Z x b)+(∑b,g x a b*Y x a*pd i (λ y=>Z y b) x):=by rw[v a];simp only[jw,kq,jv]
  simp_rw[l,jw]
  have H:∑a,∑b,∑m,ab g x m i a*g x m b*Y x a*Z x b=∑m,∑b,g x m b*(∑a,ab g x m i a*Y x a)*Z x b:=by
   simp only[jv,ju]
   calc
    ∑a,∑b,∑m,_=∑a,∑m,∑b,_:=sc λ a=>jt
    _=∑m,∑a,∑b,_:=jt
    _=_:=sc λ m=>by rw[jt];exact z6 λ b a=>by ring
  have J:∑a,∑b,∑m,ab g x m i b*g x m a*Y x a*Z x b=∑a,∑m,g x a m*Y x a*(∑b,ab g x m i b*Z x b):=by
   simp only[ju];refine sc λ a=>?_
   rw[jt];refine z6 λ m b=>?_
   rw[A.symm k m a];ring
  rw[H,J];simp only[kp,kq,jw];ring
 dsimp only[fc,aj,ay]
 rw[show(∑i,X x i*pd i (λ z=>∑a,∑b,g z a b*Y z a*Z z b) x)=(∑i,X x i*∑a,∑b,g x a b*(pd i (λ z=>Y z a) x+∑m,ab g x a i m*Y x m)*Z x b)+(∑i,X x i*∑a,∑b,g x a b*Y x a*(pd i (λ z=>Z z b) x+∑m,ab g x b i m*Z x m))by
  rw[<-jw];exact sc λ i=>by change X x i*pd i (λ y=>aj g y (Y y) (Z y)) x=_;rw[r i,kp]]
 congr 1
 · simp_rw[ju];rw[jt];refine sc λ a=>?_
   rw[jt];refine sc λ b=>?_
   simp only[jv];exact sc λ i=>by ring
 · simp_rw[ju];rw[jt];refine sc λ a=>?_
   rw[jt];exact z6 λ b i=>by ring
lemma eY{n}{U:y4 n}{g}(d:ag U g){x}(h:x∈U)(X Y:y6 n):ay g X Y x-ay g Y X x=eR X Y x:=by
 ext l;simp only[iX,ay,eR,kp,jw,jx]
 have k:∑i,X x i*∑j,ab g x l i j*Y x j=∑i,Y x i*∑j,ab g x l i j*X x j:=by
  simp only[ju];rw[jt];refine z6 λ i j=>?_
  rw[d.f7 h l j i];ring
 linarith
lemma fK{n}{U:y4 n}{g}(W:ag U g){V:y4 n}(S:lx V)(J:V⊆U){X Y Z:y6 n}(hX:zD X V)(hY:zD Y V)(M:zD Z V){x}(hx:x∈V)(l:Fin n):ay g X (ay g Y Z) x l-ay g Y (ay g X Z) x l-ay g (eR X Y) Z x l=∑i,∑j,∑k,X x i*Y x j*Z x k*aq g x l i j k:=by
 have h:=S.mem_nhds hx;have r a:=((jT.mp M a).contDiffAt h).differentiableAt iN;have d j a:=((bW S (jT.mp M a) j).contDiffAt h).differentiableAt iN;have v m a b:=((W.f5 m a b).contDiffAt (z3 W.isOpen (J hx))).differentiableAt iN
 have o:∀(A B:y6 n),(∀a,zI (λ y=>B y a) x)->ay g A (ay g B Z) x l=(∑i,∑j,A x i*pd i (λ y=>B y j) x*(pd j (λ y=>Z y l) x+∑k,ab g x l j k*Z x k))+(∑i,∑j,A x i*B x j*pd i (pd j (λ y=>Z y l)) x)+∑i,∑j,∑k,A x i*B x j*(Z x k*pd i (λ y=>ab g y l j k) x+pd j (λ y=>Z y k) x*ab g x l i k+pd i (λ y=>Z y k) x*ab g x l j k+Z x k*∑m,ab g x l i m*ab g x m j k):=λ A B H=>by
  have O j:zI (λ y=>∑k,ab g y l j k*Z y k) x:=i6 λ k _=>(v l j k).fun_mul (r k)
  have D i:pd i (λ y=>ay g B Z y l) x=∑j,(pd i (λ y=>B y j) x*(pd j (λ y=>Z y l) x+∑k,ab g x l j k*Z x k)+B x j*(pd i (pd j (λ y=>Z y l)) x+∑k,(pd i (λ y=>ab g y l j k) x*Z x k+ab g x l j k*pd i (λ y=>Z y k) x))):=by
   dsimp only[ay];rw[bc (f:=λ j y=>B y j*_) univ λ j _=>(H j).fun_mul ((d j l).fun_add (O j))];refine sc λ j=>?_
   rw[a2 (H j) ((d j l).fun_add (O j)),dd (d j l) (O j),bc (f:=λ k y=>ab g y l j k*Z y k) univ λ k _=>(v l j k).fun_mul (r k)];simp only[λ k=>a2 (v l j k) (r k)]
  have K i:A x i*∑m,ab g x l i m*ay g B Z x m=∑j,∑k,A x i*B x j*(pd j (λ y=>Z y k) x*ab g x l i k+Z x k*∑m,ab g x l i m*ab g x m j k):=by
   simp only[ay,kp,jw,ju];rw[jt];congr 1
   · exact z6 λ _ _=>by ring
   · exact jt.trans<|sc λ _=>jt.trans<|z6 λ _ _=>by ring
  change(∑i,A x i*(pd i (λ y=>ay g B Z y l) x+∑m,ab g x l i m*ay g B Z x m))=_
  simp only[kp,jw,D,K,ju,<-kn];simp only[<-jw];refine z6 λ i j=>?_
  have:∀(p q:Q) (P R:ai n),(p+(q+∑k,P k))+∑k,R k=(p+q)+∑k,(P k+R k):=λ _ _ _ _=>by rw[jw];ring
  rw[this];exact jG (_+ · ) (sc λ _=>by ring)
 have z:ay g (eR X Y) Z x l=(∑i,∑j,X x i*pd i (λ y=>Y y j) x*(pd j (λ y=>Z y l) x+∑k,ab g x l j k*Z x k)) -
   ∑i,∑j,Y x i*pd i (λ y=>X y j) x*(pd j (λ y=>Z y l) x+∑k,ab g x l j k*Z x k):=by
  simp only[ay,eR,jv,ks,jx]
  congr 1<;>exact jt.trans (z6 λ _ _=>by ring)
 have L:∑i,∑j,Y x i*X x j*pd i (pd j (λ y=>Z y l)) x=∑i,∑j,X x i*Y x j*pd i (pd j (λ y=>Z y l)) x:=jt.trans<|z6 λ i j=>by rw[dt ((jT.mp M l).contDiffAt h) j i];ring
 rw[o X Y λ a=>((jT.mp hY a).contDiffAt h).differentiableAt iN,o Y X λ a=>((jT.mp hX a).contDiffAt h).differentiableAt iN,z,L,jt (f:=λ i j=>∑k,Y x i*X x j*_)];ring_nf;simp only[<-jx,aq];exact y2 λ _ _ _=>by simp only[kp,kr,jx];ring
lemma fo{n}{U:y4 n}{g}(z:ag U g)(hC:∀x∈U,∀i j k,bl g x i j k=0){V:y4 n}(hV:lx V)(L:V⊆U){X Y:y6 n}(hX:zD X V)(hY:zD Y V){α β:Q}(P:∀y∈V,ae g y*ᵥX y=α•X y)(R:∀y∈V,ae g y*ᵥY y=β•Y y){x}(M:x∈V):β•ay g X Y x-ae g x*ᵥay g X Y x=α•ay g Y X x-ae g x*ᵥay g Y X x:=by
 have d:=L M
 have J:∀{y} (r:y∈U) (m) (w:ai n),∑l,g y m l*(ae g y*ᵥw) l=∑j,af g y j m*w j:=λ{y} r m w=>by
  simp only[mulVec,dotProduct,ju];rw[jt];refine sc λ j=>?_
  simp_rw[<-kn];rw[<-jv,show ∑l,g y m l*ae g y l j=af g y m j from by
   simpa[mul_apply]using jH (bn z r) m j,bi z r m j]
 have h:∀(A B:y6 n) (μ:Q),zD B V->(∀y∈V,ae g y*ᵥB y=μ•B y)->∀k,∑l,g x k l*(μ•ay g A B x-ae g x*ᵥay g A B x) l=∑i,∑j,A x i*B x j*aK g x i j k:=λ A B μ hB O k=>by
  have v:∀{y} (r:y∈V) (m),∑j,af g y j m*B y j=μ*∑l,g y m l*B y l:=λ{y} r m=>by rw[<-J (L r) m (B y),O y r];simp[mul_sum,mul_left_comm]
  have o j:zI (λ y=>B y j) x:=((jT.mp hB j).contDiffAt (hV.mem_nhds M)).differentiableAt iN;have K j:=((z.gd j k).contDiffAt (z3 z.isOpen d)).differentiableAt iN;have H l:zI (λ y=>g y k l) x:=(z1 (z.gf d k l));have S:(λ y=>∑j,af g y j k*B y j)=ᶠ[z0 x] λ y=>μ*∑l,g y k l*B y l:=g2 (hV.mem_nhds M) λ y r=>v r k
  have D i:∑j,B x j*aK g x i j k=∑l,(μ*g x k l-af g x l k)*(pd i (λ y=>B y l) x+∑j,ab g x l i j*B x j):=by
   have W:pd i (λ y=>∑j,af g y j k*B y j) x=pd i (λ y=>μ*∑l,g y k l*B y l) x:=by simp[pd,S.fderiv_eq]
   rw[bc (f:=λ j y=>af g y j k*B y j) univ λ j _=>(K j).fun_mul (o j),aE _ (i6 λ l _=>(H l).fun_mul (o l)),bc (f:=λ l y=>g y k l*B y l) univ λ l _=>(H l).fun_mul (o l)]at W;simp only[λ j=>a2 (K j) (o j),λ l=>a2 (H l) (o l),jw,kp,kq,z.f6 d,jv]at W
   have e1:∑j,B x j*∑m,ab g x m i k*af g x j m=μ*∑l,∑m,ab g x m i k*g x m l*B x l:=by
    simp_rw[ju];rw[jt];have:∀m,∑j,B x j*(ab g x m i k*af g x j m)=ab g x m i k*(μ*∑l,g x m l*B x l):=λ m=>by rw[<-v M m,ju];exact sc λ _=>by ring
    simp_rw[this,ju];rw[jt];exact z6 λ _ _=>by ring
   have e2:∑j,B x j*∑m,ab g x m i j*af g x m k=∑l,af g x l k*∑j,ab g x l i j*B x j:=by simp_rw[ju];rw[jt];exact z6 λ _ _=>by ring
   have e3:μ*∑l,∑m,ab g x m i l*g x m k*B x l=∑l,μ*g x k l*∑j,ab g x l i j*B x j:=by rw[jt];simp_rw[ju];exact z6 λ l j=>by rw[z.symm d l k];ring
   simp only[aK,kr,jx,ks,kp,jw,e1,e2,<-e3];simp only[ju,ko (B x _),kn]at W ⊢;linarith
  simp only[iX,iV,kk,kr,jx,J d k];have:(∑l,g x k l*(μ*ay g A B x l))-∑l,af g x l k*ay g A B x l=∑i,A x i*∑l,(μ*g x k l-af g x l k)*(pd i (λ y=>B y l) x+∑j,ab g x l i j*B x j):=by rw[<-jx];simp only[ay,ju,<-jx];rw[jt];exact z6 λ _ _=>by ring
  rw[this];simp_rw[<-D,ju];exact z6 λ _ _=>by ring
 refine kD.mp (iu (z.det_pos d).ne' ?_)
 rw[iM,kD];ext k;simp only[mulVec,dotProduct];rw[h X Y β hY R k,h Y X α hX P k,jt];exact z6 λ i j=>by rw[kD.mp (hC x d j i k)];ring
def ap{n}(g:y5 n)(h:Finset Q)(μ:Q)(x:ai n):aL n:=(h.erase μ).noncommProd (λ d=>(μ-d)⁻¹•(ae g x-d•(1:aL n)))
 λ d _ i _ _=>by change((μ-d)⁻¹•(ae g x-d•(1:aL n)))*_=_*_;rw[lW,l6,kl,lW,l6,kl,ko (μ-d)⁻¹ (μ-i)⁻¹];congr 1;simp only[kr,ks,iF,iG,lW,l6,smul_sub,kl,ko d i];abel
lemma cy{n}{U:y4 n}{g}(hg:ag U g){x}(hx:x∈U):∃(B:aL n) (ev:ai n),B.det≠0∧∀i,ae g x*ᵥ(λ a=>B a i)=ev i•(λ a=>B a i):=by
 have z:=hg.posDef x hx;have k:=z.1;let o:=(k.eigenvectorUnitary:aL n)
 let D:=lC λ i=>(sqrt (k.eigenvalues i))⁻¹
 let A:=o*D
 have O:oᵀ*o=1:=by simpa[o,star_eq_conjTranspose]using iw.mp k.eigenvectorUnitary.2
 have K:g x=o*lC k.eigenvalues*oᵀ:=by simpa[o,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id]using k.spectral_theorem
 have r:Aᵀ*g x*A=1:=by
  have R:Dᵀ=D:=Matrix.diagonal_transpose _
  calc
   Aᵀ*g x*A
    =D*((oᵀ*o)*lC k.eigenvalues*(oᵀ*o))*D:=by
     dsimp only[A];conv_lhs=>rw[K]
     simp only[iA,R,iE]
   _=D*lC k.eigenvalues*D:=by simp[O,mul_assoc]
   _=1:=by
    simp only[D,Matrix.diagonal_mul_diagonal,<-Matrix.diagonal_one];congr 1;ext i;have P:=z.eigenvalues_pos i;have hs:=(sqrt_pos.mpr P).ne'
    calc
     (sqrt (k.eigenvalues i))⁻¹*k.eigenvalues i*(sqrt (k.eigenvalues i))⁻¹
      =(sqrt (k.eigenvalues i))⁻¹*(sqrt (k.eigenvalues i))⁻¹*(sqrt (k.eigenvalues i)*sqrt (k.eigenvalues i)):=by rw[lN P.le];ring
     _=1:=by field_simp[hs]
 have l:A.det≠0:=λ Y=>by have:=jG Matrix.det r;simp[det_mul,Y]at this
 have H:A⁻¹=Aᵀ*g x:=Matrix.inv_eq_left_inv r;let M:=A⁻¹*ae g x*A
 have h:M.IsHermitian:=by
  have hM:M=Aᵀ*af g x*A:=by dsimp only[M];rw[H,iE (Aᵀ),bn hg hx]
  have W:(af g x)ᵀ=af g x:=by ext i j;exact bi hg hx i j
  have V:Mᵀ=M:=by rw[hM];simp only[iA,Matrix.transpose_transpose,W,iE]
  simpa[IsHermitian,conjTranspose_eq_transpose_of_trivial]using V
 let d:=(h.eigenvectorUnitary:aL n)
 have v:dᵀ*d=1:=by simpa[d,star_eq_conjTranspose]using iw.mp h.eigenvectorUnitary.2
 have J:d.det≠0:=λ Y=>by have:=jG Matrix.det v;simp[det_mul,Y]at this
 have S:M*d=d*lC h.eigenvalues:=by
  have hs:M=d*lC h.eigenvalues*dᵀ:=by simpa[d,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id]using h.spectral_theorem
  calc
   M*d=d*lC h.eigenvalues*(dᵀ*d):=by
    conv_lhs=>rw[hs]
    simp only[iE]
   _=_:=by rw[v,iF]
 have L:ae g x*(A*d)=(A*d)*lC h.eigenvalues:=by
  calc
   ae g x*(A*d)
    =A*(M*d):=by simp only[M,<-iE,iS _ l.isUnit,iG]
   _=(A*d)*lC h.eigenvalues:=by rw[S,<-iE]
 refine⟨A*d,h.eigenvalues,by rw[iR];exact mul_ne_zero l J,λ i=>?_⟩
 ext a;have:=jH L a i;simpa[mul_apply,mulVec,dotProduct,Matrix.diagonal_apply,mul_comm]using this
lemma di{n}{B:aL n}(o:B.det≠0){d j:aL n}(h:∀i,d*ᵥ(λ a=>B a i)=j*ᵥ(λ a=>B a i)):d=j:=by
 have k:(d-j)*B=0:=by ext a i;have:=jI (h i) a;simp only[iC,Matrix.sub_apply,Matrix.zero_apply,ks,jx];simpa[mulVec,dotProduct]using kD.mpr this
 have l:d-j=0:=by have:=jG ( · *B⁻¹) k;simpa[mul_assoc,mul_nonsing_inv _ o.isUnit]using this
 exact kD.mp l
lemma e7{n}(s:Finset Q)(S:aL n)(f:Q->Q)(h:Set.Pairwise (s:Set Q) λ d j=>Commute (f d•(S-d•(1:aL n))) (f j•(S-j•(1:aL n)))){v:ai n}{i:Q}(k:S*ᵥv=i•v):s.noncommProd (λ d=>f d•(S-d•(1:aL n))) h*ᵥv=(∏d∈s,f d*(i-d))•v:=by
 classical
 induction s using ji with
 | empty=>simp[Matrix.one_mulVec]
 | @insert a s ha ih=>
  rw[h5 s a _ h ha,Finset.prod_insert ha,<-iJ,ih (h.mono (by simp)),iK,iO,Matrix.sub_mulVec,k,iO,iP,<-sub_smul,kl,kl]
  congr 1;ring
lemma bf{n}(g:y5 n)(d:Finset Q){μ i:Q}(z:μ∈d)(l:i∈d)(x:ai n){v:ai n}(A:ae g x*ᵥv=i•v):ap g d μ x*ᵥv=if i=μ then v else 0:=by
 refine(e7 _ _ _ _ A).trans ?_;by_cases h:i=μ
 · subst h
   have r:∏j∈d.erase i,(i-j)⁻¹*(i-j)=1:=prod_eq_one λ j o=>kL (kE.mpr (g9 o).symm);simp[r]
 · have k:=hE.mpr ⟨h,l⟩
   have r:∏j∈d.erase μ,(μ-j)⁻¹*(i-j)=0:=Finset.prod_eq_zero k (by simp);simp[h,r]
lemma e6{n}{U:y4 n}{g}(Y:ag U g){d:Finset Q}(V:∀x∈U,∀μ,(∃v:ai n,v≠0∧ae g x*ᵥv=μ•v)↔μ∈d):(∀μ i j,zD (λ x=>ap g d μ x i j) U)∧(∀x∈U,∑μ∈d,ap g d μ x=1)∧(∀x∈U,∀μ∈d,ae g x*ap g d μ x=μ•ap g d μ x)∧(∀x∈U,∀μ∈d,∀r∈d,ap g d μ x*ap g d r x=if μ=r then ap g d μ x else 0)∧(∀x∈U,∀μ∈d,∀u v,aj g x (ap g d μ x*ᵥu) v=aj g x u (ap g d μ x*ᵥv)):=by
 have c2:∀(s:Finset Q) (μ:Q)
   (D:∀x,Set.Pairwise (s:Set Q) λ r τ=>Commute ((μ-r)⁻¹•(ae g x-r•(1:aL n))) ((μ-τ)⁻¹•(ae g x-τ•(1:aL n)))),
   ∀i j,zD (λ x=>s.noncommProd
    (λ r=>(μ-r)⁻¹•(ae g x-r•(1:aL n))) (D x) i j) U:=by
  classical
  intro s μ
  induction s using ji with
  | empty=>intro _ i j;exact jW (c:=((1:aL n) i j))
  | @insert a s ha ih=>
   intro D i j
   have c0:(λ x=>(insert a s).noncommProd
     (λ r=>(μ-r)⁻¹•(ae g x-r•(1:aL n))) (D x) i j)=
     λ x=>∑k,((μ-a)⁻¹*(ae g x i k-a*(1:aL n) i k))*s.noncommProd (λ r=>(μ-r)⁻¹•(ae g x-r•(1:aL n)))
      ((D x).mono (by simp)) k j:=by
    ext x;rw[h5 s a _ (D x) ha];simp[mul_apply]
   rw[c0];refine i9 λ k _=>?_
   exact((jW (c:=(μ-a)⁻¹)).mul ((Y.gn i k).sub (jW (c:=a*(1:aL n) i k)))).mul
    (ih (λ x=>(D x).mono (by simp)) k j)
 have o x (H:x∈U):∃(B:aL n) (J:ai n),B.det≠0∧(∀i,J i∈d)∧(∀i,ae g x*ᵥ(λ a=>B a i)=J i•(λ a=>B a i)):=by
  obtain⟨B,J,S,l⟩:=cy Y H;refine⟨B,J,S,λ i=>(V x H (J i)).mp ⟨λ a=>B a i,λ h0=>S ?_,l i⟩,l⟩
  have:B*ᵥzQ i=0:=by ext a;simpa[mulVec,dotProduct,single_apply]using jI h0 a
  exact absurd (iu S this) λ D=>by simpa using jI D i
 refine⟨λ μ i j=>c2 (d.erase μ) μ _ i j,λ x H=>?_,λ x H μ A=>?_,λ x H μ A r R=>?_,λ x H μ A u v=>?_⟩
 · obtain⟨B,J,S,z,l⟩:=o x H
   refine di S λ i=>?_
   have c1:(∑μ∈d,ap g d μ x)*ᵥ(λ a=>B a i)=λ a=>∑μ∈d,(ap g d μ x*ᵥ(λ b=>B b i)) a:=by ext a;simp only[mulVec,dotProduct,Matrix.sum_apply,jv];exact jt
   rw[c1,iP];ext a
   have hs μ (A:μ∈d):(ap g d μ x*ᵥ(λ b=>B b i)) a=if J i=μ then B a i else 0:=by rw[bf g d A (z i) x (l i)];split_ifs<;>rfl
   rw[js rfl hs];simp[z i]
 · obtain⟨B,J,S,z,l⟩:=o x H
   refine di S λ i=>?_
   rw[<-iJ,iO,bf g d A (z i) x (l i)];by_cases h:J i=μ
   · subst h;simp[l i]
   · simp[h]
 · obtain⟨B,J,S,z,l⟩:=o x H
   refine di S λ i=>?_
   rw[<-iJ,bf g d R (z i) x (l i)];by_cases h1:J i=r
   · subst h1
     rw[kQ rfl,bf g d A R x (l i)];by_cases W:μ=J i
     · rw[W,kQ rfl,kQ rfl,bf g d R R x (l i),kQ rfl]
     · rw[kR (Ne.symm W),kR W,Matrix.zero_mulVec]
   · rw[kR h1,Matrix.mulVec_zero]
     by_cases W:μ=r
     · subst W;rw[kQ rfl,bf g d A (z i) x (l i),kR h1]
     · rw[kR W,Matrix.zero_mulVec]
 ·
  have K:(g x)ᵀ=g x:=by ext a b;exact Y.symm H b a
  have br:(af g x)ᵀ=af g x:=by ext a b;exact bi Y H a b
  have b':(ae g x)ᵀ*g x=g x*ae g x:=by rw[<-K,<-iA,K,bn Y H,br]
  have b1:∀(s:Finset Q)
    (D:Set.Pairwise (s:Set Q) λ r τ=>Commute ((μ-r)⁻¹•(ae g x-r•(1:aL n))) ((μ-τ)⁻¹•(ae g x-τ•(1:aL n)))),
    let P:=s.noncommProd (λ r=>(μ-r)⁻¹•(ae g x-r•(1:aL n))) D
    P*ae g x=ae g x*P∧(g x*P)ᵀ=g x*P:=by
   classical
   intro s;induction s using ji with
   | empty=>intro _;exact⟨by simp,by simpa using K⟩
   | @insert a s ha ih=>
    intro D;dsimp only
    rw[h5 s a _ D ha]
    set M:=s.noncommProd (λ r=>(μ-r)⁻¹•(ae g x-r•(1:aL n)))
     (D.mono (by simp))
    obtain⟨b2,b3⟩:=ih (D.mono (by simp));have L:Mᵀ*g x=g x*M:=by simpa[transpose_mul,K]using b3
    have b4:((μ-a)⁻¹•(ae g x-a•(1:aL n)))*ae g x=ae g x*((μ-a)⁻¹•(ae g x-a•(1:aL n))):=by simp only[lW,l6,ks,kr,iG,iF]
    refine⟨by rw[iE,b2,<-iE,b4,iE],?_⟩
    have a':(g x*(ae g x*M))ᵀ=g x*(ae g x*M):=by
     calc
      (g x*(ae g x*M))ᵀ
       =Mᵀ*((ae g x)ᵀ*g x):=by simp only[iA,K,iE]
      _=(Mᵀ*g x)*ae g x:=by rw[b',<-iE]
      _=g x*(ae g x*M):=by rw[L,iE,b2]
    have h1:g x*(((μ-a)⁻¹•(ae g x-a•(1:aL n)))*M)=(μ-a)⁻¹•(g x*(ae g x*M)-a•(g x*M)):=by simp only[lW,l6,ks,kr,iG]
    rw[h1,iy,Matrix.transpose_sub,iy,a',b3]
  have hL:(g x*ap g d μ x)ᵀ=g x*ap g d μ x:=(b1 (d.erase μ) _).2;have O a b:∑k,g x a k*ap g d μ x k b=∑k,g x b k*ap g d μ x k a:=by simpa[mul_apply,Matrix.transpose_apply]using jH hL b a
  dsimp only[aj,mulVec,dotProduct]
  calc
    ∑i,∑j,g x i j*(∑k,ap g d μ x i k*u k)*v j
     =∑k,∑j,(∑i,g x j i*ap g d μ x i k)*u k*v j:=by
      simp only[ju,jv]
      calc
       ∑i,∑j,∑k,_=∑j,∑i,∑k,_:=jt
    _=∑j,∑k,∑i,_:=sc λ j=>jt
    _=∑k,∑j,∑i,_:=jt
    _=_:=y2 λ k j i=>by rw[Y.symm H i j];ring
   _=_:=by
    refine(z6 λ k j=>by rw[O j k]).trans ?_
    refine sc λ k=>?_
    rw[show(∑j,(∑i,g x k i*ap g d μ x i j)*u k*v j)=∑j,∑i,g x k i*ap g d μ x i j*u k*v j from
     sc λ j=>by simp only[jv]]
    rw[jt];refine sc λ i=>?_
    rw[ju];exact sc λ j=>by ring
lemma cS{n}{U:y4 n}{g}(hg:ag U g)(hW:∀x∈U,∀l i j k,cf g x l i j k=0)(hC:∀x∈U,∀i j k,bl g x i j k=0){o:Finset Q}(cd:∀x∈U,∀μ,(∃v:ai n,v≠0∧ae g x*ᵥv=μ•v)↔μ∈o){d}(H:d∈U){α W:Q}(S:α∈o)(c5:W∈o)(R:α≠W):∃ξ:Q->ai n,α+W=∑r∈(o.erase α).erase W,2*aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by
 classical
 obtain⟨ew,dv,hj,ca,br⟩:=e6 hg cd
 have b2:∀x∈U,∀{μ ν} (c4:μ∈o) (ft:ν∈o),μ≠ν->∀{u v},ae g x*ᵥu=μ•u->ae g x*ᵥv=ν•v->aj g x u v=0:=λ x hx μ ν c4 ft dp u v hu hv=>by
  have pu:ap g o μ x*ᵥu=u:=by simpa using bf g o c4 c4 x hu
  have pv:ap g o ν x*ᵥv=v:=by simpa using bf g o ft ft x hv
  rw[<-pu,<-pv,br x hx μ c4,iJ,ca x hx μ c4 ν ft,kR dp];simp[aj]
 have O:∀μ (w:ai n),zD (λ x=>ap g o μ x*ᵥw) U:=λ μ w=>jT.mpr λ i=>by
  change zD (λ x=>∑j,ap g o μ x i j*w j) U
  exact i9 λ j _=>(ew μ i j).mul (jW (c:=w j))
 have b4:∀x∈U,∀{μ} (c4:μ∈o) (u:ai n),ae g x*ᵥ(ap g o μ x*ᵥu)=μ•(ap g o μ x*ᵥu):=λ x hx μ c4 u=>by rw[iJ,hj x hx μ c4,iO]
 have c':∀{V:y4 n} (hV:lx V) (J:V⊆U)
   {A B:y6 n} (hA:zD A V) (hB:zD B V)
   {μ ν r:Q},r∈o->
   (∀y∈V,ae g y*ᵥA y=μ•A y)->
   (∀y∈V,ae g y*ᵥB y=ν•B y)->
   ∀y∈V,(ν-r)•(ap g o r y*ᵥay g A B y)=(μ-r)•(ap g o r y*ᵥay g B A y):=by
  intro V hV J A B hA hB μ ν r K e2 gN y hy;have f2:=J hy;have hc:=jG (ap g o r y*ᵥ · ) (fo hg hC hV J hA hB e2 gN hy)
  have hD:ap g o r y*ae g y=r•ap g o r y:=by
   have ez:∀(s:Finset Q) (ey:_),s.noncommProd (λ τ=>(r-τ)⁻¹•(ae g y-τ•(1:aL n))) ey*ae g y=ae g y*s.noncommProd (λ τ=>(r-τ)⁻¹•(ae g y-τ•(1:aL n))) ey:=by
    intro s;induction s using ji with
    | empty=>intro _;simp
    | @insert a s ha ih=>
     intro ey;rw[h5 s a _ ey ha,iE,ih (ey.mono (by simp)),<-iE,<-iE]
     congr 1;simp[sub_mul,mul_sub]
   exact(ez _ _).trans (hj y f2 r K)
  simpa[mulVec_sub,mulVec_smul,mulVec_mulVec,hD,smul_mulVec,sub_smul]using hc
 have M:∀{V:y4 n} (hV:lx V) (J:V⊆U)
   {A B:y6 n} (hA:zD A V) (hB:zD B V)
   {μ ν:Q},μ∈o->μ≠ν->
   (∀y∈V,ae g y*ᵥA y=μ•A y)->
   (∀y∈V,ae g y*ᵥB y=ν•B y)->
   ∀y∈V,ap g o μ y*ᵥay g A B y=0:=by
  intro V hV J A B hA hB μ ν c4 dp e2 gN y hy;have h:=c' hV J hA hB c4 e2 gN y hy;rw[kA,zero_smul]at h;exact(smul_eq_zero.mp h).resolve_left (kE.mpr dp.symm)
 have b1:∀{V:y4 n} (hV:lx V) (J:V⊆U)
   {A:y6 n} (hA:zD A V) {μ r:Q},
   μ∈o->r∈o->r≠μ->
   (∀y∈V,ae g y*ᵥA y=μ•A y)->
   ∀y∈V,ap g o r y*ᵥay g A A y=0:=by
  intro V hV J A hA μ r c4 K dp e2 y hy;have f2:=J hy;refine cA hg f2 λ w=>?_
  rw[br y f2 r K];let Z:y6 n:=λ z=>ap g o r z*ᵥw
  have hZ:=(O r w).mono J;have hl z (hz:z∈V):=b4 z (J hz) K w;have d3 z (hz:z∈V):=b2 z (J hz) c4 K dp.symm (e2 z hz) (hl z hz);have eN:fc A (λ z=>aj g z (A z) (Z z)) y=0:=by have dq:(λ z=>aj g z (A z) (Z z))=ᶠ[z0 y] λ _=>(0:Q):=g2 (hV.mem_nhds hy) d3;simp[fc,pd,dq.fderiv_eq]
  have hm:=cv (X:=A) hg hV J hA hZ hy;rw[eN]at hm
  have ho:aj g y (A y) (ay g A Z y)=0:=by
   have ht:A y=ap g o μ y*ᵥA y:=by simpa using(bf g o c4 c4 y (e2 y hy)).symm
   rw[ht,br y f2 μ c4,M hV J hA hZ c4 dp.symm e2 hl y hy];simp[aj]
  change aj g y (ay g A A y) (Z y)=0;linarith
 obtain⟨ei,he,h4⟩:=(cd d H α).mpr S;obtain⟨ej,hh,hb⟩:=(cd d H W).mpr c5;let X0:y6 n:=λ x=>ap g o α x*ᵥei
 let Y0:y6 n:=λ x=>ap g o W x*ᵥej
 have gX:X0 d=ei:=by simpa[X0]using bf g o S S d h4
 have g':Y0 d=ej:=by simpa[Y0]using bf g o c5 c5 d hb
 have d1:zD (λ x=>aj g x (X0 x) (X0 x)) U:=i9 λ i _=>i9 λ j _=>((hg.f8 i j).mul (jT.mp (O α ei) i)).mul (jT.mp (O α ei) j);have d2:zD (λ x=>aj g x (Y0 x) (Y0 x)) U:=i9 λ i _=>i9 λ j _=>((hg.f8 i j).mul (jT.mp (O W ej) i)).mul (jT.mp (O W ej) j);let V:y4 n:={x∈U | 0<aj g x (X0 x) (X0 x)∧0<aj g x (Y0 x) (Y0 x)}
 have J:V⊆U:=λ _ hx=>hx.1
 have hV:lx V:=by
  have o1:lx {x∈U | 0<aj g x (X0 x) (X0 x)}:=d1.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi;have o2:lx {x∈U | 0<aj g x (Y0 x) (Y0 x)}:=d2.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi
  have h3:V={x∈U | 0<aj g x (X0 x) (X0 x)}∩
    {x∈U | 0<aj g x (Y0 x) (Y0 x)}:=by
   ext x;exact⟨λ h=>⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,λ h=>⟨h.1.1,h.1.2,h.2.2⟩⟩
  rw[h3];exact o1.inter o2
 have D:d∈V:=⟨H,by rw[gX];exact bR hg H he,by rw[g'];exact bR hg H hh⟩
 have c1:∀{f:y7 n},zD f V->(∀x∈V,0<f x)->zD (λ x=>(sqrt (f x))⁻¹) V:=λ{f} hf hfp=>by
  have h3 x (hx:x∈V):(sqrt (f x))⁻¹=exp (-(1/2:Q)*log (f x)):=by
   have hp:=hfp x hx
   have hH:exp (-(1/2:Q)*log (f x))*sqrt (f x)=1:=by
    rw[Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,<-exp_add]
    convert exp_zero using 2;ring
   exact(eq_inv_of_mul_eq_one_left hH).symm
  refine(contDiff_exp.comp_contDiffOn (jW.mul ?_)).congr h3;exact λ x hx=>(contDiffAt_log.mpr (hfp x hx).ne').comp_contDiffWithinAt x (hf x hx)
 let X:y6 n:=λ x=>(sqrt (aj g x (X0 x) (X0 x)))⁻¹•X0 x
 let Y:y6 n:=λ x=>(sqrt (aj g x (Y0 x) (Y0 x)))⁻¹•Y0 x
 have hX:zD X V:=(c1 (d1.mono J) λ _ hx=>hx.2.1).smul ((O α ei).mono J);have hY:zD Y V:=(c1 (d2.mono J) λ _ hx=>hx.2.2).smul ((O W ej).mono J);have cb x (hx:x∈V):ae g x*ᵥX x=α•X x:=by dsimp only[X];rw[iK,b4 x hx.1 S ei,smul_comm]
 have cc x (hx:x∈V):ae g x*ᵥY x=W•Y x:=by dsimp only[Y];rw[iK,b4 x hx.1 c5 ej,smul_comm]
 have ef:aj g d (X d) (X d)=1:=by have hp:=D.2.1;rw[aS,b8,<-kn,<-mul_inv,lN hp.le,kL hp.ne']
 have cz:aj g d (Y d) (Y d)=1:=by have hp:=D.2.2;rw[aS,b8,<-kn,<-mul_inv,lN hp.le,kL hp.ne']
 have ec x (hx:x∈V):=b2 x hx.1 S c5 R (cb x hx) (cc x hx);let el:ai n:=λ l=>∑i,∑j,∑k,X d i*Y d j*Y d k*aq g d l i j k
 have g1:aj g d el (X d)=α+W:=by
  have dP:∀(A B:ai n) (μ:Q),ae g d*ᵥA=μ•A->∑j,∑k,A j*B k*af g d j k=μ*aj g d A B:=λ A B μ hA=>by
   have h1:=jG (λ v:ai n=>aj g d v B) hA;rw[aS]at h1;rw[<-h1];dsimp only[aj,mulVec,dotProduct]
   calc
    ∑j,∑k,A j*B k*af g d j k
     =∑k,∑j,(∑i,g d k i*ae g d i j)*A j*B k:=by
      rw[jt];refine z6 λ k j=>?_
      have:=jH (bn hg H) k j;simp only[iC]at this;rw[this,bi hg H k j];ring
    _=_:=by simp only[jv,ju];rw[a8 (λ k j i=>g d k i*ae g d i j*A j*B k)];exact y2 λ i k j=>by rw[hg.symm H k i];ring
  have gc l:el l=(α+W)*X d l:=by
   have hr i j k:=kD.mp (hW d H l i j k);dsimp only[el];simp only[hr,kr,kp,jx,jw]
   have t1:∑i,∑j,∑k,X d i*Y d j*Y d k*((if l=i then 1 else 0)*af g d j k)=W*X d l:=by
    calc
     _=X d l*∑j,∑k,Y d j*Y d k*af g d j k:=by
      have hs i:(∑j,∑k,X d i*Y d j*Y d k*((if l=i then (1:Q)else 0)*af g d j k))=if l=i then X d i*∑j,∑k,Y d j*Y d k*af g d j k else 0:=by
       split_ifs
       · simp_rw[ju];exact z6 λ _ _=>by ring
       · simp
      rw[sc λ i=>hs i];simp
     _=W*X d l:=by rw[dP _ _ W (cc d D),cz];ring
   have t2:∑i,∑j,∑k,X d i*Y d j*Y d k*((if l=j then 1 else 0)*af g d i k)=0:=by
    calc
     _=Y d l*∑i,∑k,X d i*Y d k*af g d i k:=by
      rw[jt]
      have hs j:(∑i,∑k,X d i*Y d j*Y d k*((if l=j then (1:Q)else 0)*af g d i k))=if l=j then Y d j*∑i,∑k,X d i*Y d k*af g d i k else 0:=by
       split_ifs
       · simp_rw[ju];exact z6 λ _ _=>by ring
       · simp
      rw[sc λ j=>hs j];simp
     _=0:=by rw[dP _ _ α (cb d D),ec d D];ring
   have t3:∑i,∑j,∑k,X d i*Y d j*Y d k*(ae g d l i*g d j k)=α*X d l:=by
    have h1:(ae g d*ᵥX d) l=α*X d l:=by simpa using jI (cb d D) l
    calc
     _=(ae g d*ᵥX d) l*aj g d (Y d) (Y d):=by simp only[mulVec,dotProduct,aj,jv];refine sc λ i=>?_;simp_rw[ju];exact z6 λ _ _=>by ring
     _=α*X d l:=by rw[h1,cz,ku]
   have t4:∑i,∑j,∑k,X d i*Y d j*Y d k*(ae g d l j*g d i k)=0:=by
    calc
     _=(ae g d*ᵥY d) l*aj g d (X d) (Y d):=by rw[jt];simp only[mulVec,dotProduct,aj,jv];refine sc λ j=>?_;simp_rw[ju];exact z6 λ _ _=>by ring
     _=0:=by rw[ec d D,kw]
   rw[t1,t2,t3,t4];ring
  have:el=(α+W)•X d:=funext gc;rw[this,aS,ef,ku]
 let ξ:Q->ai n:=λ r=>(W-r)•(ap g o r d*ᵥay g X Y d)
 let S':=(o.erase α).erase W
 have c0(u v:ai n):aj g d u v=∑r∈o,aj g d (ap g o r d*ᵥu) (ap g o r d*ᵥv):=by
  have hu:u=λ i=>∑r∈o,(ap g o r d*ᵥu) i:=by ext i;have:=jI (jG ( · *ᵥu) (dv d H)) i;rw[iP]at this;rw[<-this];simp only[mulVec,dotProduct,Matrix.sum_apply,jv];exact jt
  conv_lhs=>rw[hu]
  rw[b6];refine js rfl λ r K=>?_
  have hG:ap g o r d*ᵥ(ap g o r d*ᵥu)=ap g o r d*ᵥu:=by rw[iJ,ca d H r K r K,kQ rfl]
  conv_lhs=>rw[<-hG,br d H r K]
 have es y (hy:y∈V):ap g o α y*ᵥX y=X y:=by simpa using bf g o S S y (cb y hy)
 have e3:aj g d (ay g X (ay g Y Y) d) (X d)=0:=by
  have h0 y (hy:y∈V):aj g y (ay g Y Y y) (X y)=0:=by rw[<-es y hy,<-br y hy.1 α S,b1 hV J hY c5 S R cc y hy];simp[aj]
  have eN:fc X (λ y=>aj g y (ay g Y Y y) (X y)) d=0:=by have dq:(λ y=>aj g y (ay g Y Y y) (X y))=ᶠ[z0 d] λ _=>(0:Q):=g2 (hV.mem_nhds D) h0;simp[fc,pd,dq.fderiv_eq]
  have hm:=cv (X:=X) hg hV J (dr hg hV J hY hY) hX D
  have hd:aj g d (ay g Y Y d) (ay g X X d)=0:=by
   rw[c0];refine jD λ r K=>?_
   by_cases c3:r=W
   · subst c3;rw[b1 hV J hX S K R.symm cb d D];simp[aj]
   · rw[b1 hV J hY c5 K c3 cc d D];simp[aj]
  linarith
 have ev:∀{r},r∈S'->ap g o r d*ᵥay g X Y d=(W-r)⁻¹•ξ r:=λ{r} K=>by have dp:=kE.mpr (g9 K).symm;simp[ξ,smul_smul,inv_mul_cancel₀ dp]
 have e1:∀{r},r∈S'->ap g o r d*ᵥay g Y X d=(α-r)⁻¹•ξ r:=λ{r} K=>by have c2:r∈o:=g8 (g8 K);have dp:=kE.mpr (g9 (g8 K)).symm;have hc:=c' hV J hX hY c2 cb cc d D;change ξ r=(α-r)•(ap g o r d*ᵥay g Y X d)at hc;rw[hc,kl,kL dp,km]
 have a':∀(F:Q->Q),F α=0->F W=0->∑r∈o,F r=∑r∈S',F r:=λ F d' e0=>by have hi:=hE.mpr ⟨R.symm,c5⟩;rw[<-hQ _ _ S,d',ky,<-hQ _ _ hi,e0,ky]
 have ea: -aj g d (ay g Y (ay g X Y) d) (X d)=∑r∈S',aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by
  have h0 y (hy:y∈V):aj g y (ay g X Y y) (X y)=0:=by rw[<-es y hy,<-br y hy.1 α S,M hV J hX hY S R cb cc y hy];simp[aj]
  have eN:fc Y (λ y=>aj g y (ay g X Y y) (X y)) d=0:=by have dq:(λ y=>aj g y (ay g X Y y) (X y))=ᶠ[z0 d] λ _=>(0:Q):=g2 (hV.mem_nhds D) h0;simp[fc,pd,dq.fderiv_eq]
  have hm:=cv (X:=Y) hg hV J (dr hg hV J hX hY) hX D
  have hI:aj g d (ay g X Y d) (ay g Y X d)=∑r∈S',aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by
   rw[c0,a' _
    (by rw[M hV J hX hY S R cb cc d D];simp[aj])
    (by rw[M hV J hY hX c5 R.symm cc cb d D];simp[aj])]
   refine js rfl λ r K=>?_
   have h1:=kE.mpr (g9 (g8 K));have h2:=kE.mpr (g9 K);have fz:α-r≠0:=by intro e;exact h1 (by linarith)
   have f':W-r≠0:=by intro e;exact h2 (by linarith)
   rw[ev K,e1 K,aS,b8];field_simp[h1,h2,fz,f'];ring
  linarith
 have eb: -aj g d (ay g (eR X Y) Y d) (X d)=∑r∈S',aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by
  let L:y6 n:=λ y=>ay g X Y y-ay g Y X y
  have gb:=(dr hg hV J hX hY).sub (dr hg hV J hY hX);have ga:ay g (eR X Y) Y d=ay g L Y d:=by ext l;simp only[ay,<-eY hg H X Y,L]
  let P:Q->y6 n:=λ r y=>ap g o r y*ᵥL y
  have b3 r:zD (P r) V:=jT.mpr λ i=>by
   change zD (λ y=>∑j,ap g o r y i j*L y j) V
   exact i9 λ j _=>((ew r i j).mono J).mul (jT.mp gb j)
  have b':∀{r},r∈o->∀y∈V,ae g y*ᵥP r y=r•P r y:=λ K y hy=>b4 y hy.1 K (L y)
  have em:ay g L Y d=λ l=>∑r∈o,ay g (P r) Y d l:=by
   ext l;dsimp only[ay];have hq i:L d i=∑r∈o,P r d i:=by have:=jI (jG ( · *ᵥL d) (dv d H)) i;rw[iP]at this;rw[<-this];simp only[P,mulVec,dotProduct,Matrix.sum_apply,jv];exact jt
   simp_rw[hq,jv];exact jt
  rw[ga,em,b6,<-jy];have d': -aj g d (ay g (P α) Y d) (X d)=0:=by rw[<-es d D,<-br d H α S,M hV J (b3 α) hY S R (b' S) cc d D];simp[aj]
  have e0: -aj g d (ay g (P W) Y d) (X d)=0:=by
   have h0 y (hy:y∈V):aj g y (Y y) (X y)=0:=by rw[bF hg hy.1];exact ec y hy
   have eN:fc (P W) (λ y=>aj g y (Y y) (X y)) d=0:=by have dq:(λ y=>aj g y (Y y) (X y))=ᶠ[z0 d] λ _=>(0:Q):=g2 (hV.mem_nhds D) h0;simp[fc,pd,dq.fderiv_eq]
   have hm:=cv hg hV J hY hX D (X:=P W);have hF:Y d=ap g o W d*ᵥY d:=by symm;simpa using bf g o c5 c5 d (cc d D)
   have hk:aj g d (Y d) (ay g (P W) X d)=0:=by rw[hF,br d H W c5,M hV J (b3 W) hX c5 R.symm (b' c5) cb d D];simp[aj]
   linarith
  rw[a' _ d' e0];refine js rfl λ r K=>?_
  have c2:r∈o:=g8 (g8 K);have d4:=g9 (g8 K);have c3:=g9 K;have h1:=kE.mpr d4;have h2:=kE.mpr c3;have fz:=kE.mpr d4.symm;have f':=kE.mpr c3.symm;have hn:=kE.mpr R.symm;have hc:=c' hV J (b3 r) hY S (b' c2) cc d D;have eS:ap g o α d*ᵥay g (P r) Y d=((W-α)⁻¹*(r-α))•(ap g o α d*ᵥay g Y (P r) d):=by have:=jG ((W-α)⁻¹• · ) hc;simpa[smul_smul,inv_mul_cancel₀ hn]using this
  have d3 y (hy:y∈V):=b2 y hy.1 c2 S d4 (b' c2 y hy) (cb y hy);have eN:fc Y (λ y=>aj g y (P r y) (X y)) d=0:=by have dq:(λ y=>aj g y (P r y) (X y))=ᶠ[z0 d] λ _=>(0:Q):=g2 (hV.mem_nhds D) d3;simp[fc,pd,dq.fderiv_eq]
  have hm:=cv hg hV J (b3 r) hX D (X:=Y)
  have e':aj g d (ay g Y (P r) d) (X d)= -aj g d (P r d) (ap g o r d*ᵥay g Y X d):=by
   have hw:P r d=ap g o r d*ᵥP r d:=by dsimp only[P];rw[iJ,ca d H r c2 r c2,kQ rfl]
   have:aj g d (P r d) (ay g Y X d)=aj g d (P r d) (ap g o r d*ᵥay g Y X d):=by
    conv_lhs=>rw[hw,br d H r c2]
   linarith
  have ep:P r d=((W-r)⁻¹-(α-r)⁻¹)•ξ r:=by dsimp only[P,L];rw[iM,ev K,e1 K,<-sub_smul]
  calc
   -aj g d (ay g (P r) Y d) (X d)
    = -aj g d (ap g o α d*ᵥay g (P r) Y d) (X d):=by
     conv_lhs=>rw[<-es d D,<-br d H α S]
   _= -(((W-α)⁻¹*(r-α))*aj g d (ay g Y (P r) d) (X d)):=by rw[eS,aS];congr 2;rw[br d H α S,es d D]
   _=((W-α)⁻¹*(r-α))*(((W-r)⁻¹-(α-r)⁻¹)*(α-r)⁻¹*aj g d (ξ r) (ξ r)):=by rw[e',ep,e1 K,aS,b8];ring
   _=aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by field_simp[h1,h2,fz,f',hn];ring
 have gm:el=ay g X (ay g Y Y) d-ay g Y (ay g X Y) d -
   ay g (eR X Y) Y d:=
  funext λ l=>(fK hg hV J hX hY hY D l).symm
 refine⟨ξ,?_⟩;rw[<-g1,gm,dH,dH];have f1:(∑r∈S',aj g d (ξ r) (ξ r)/((r-α)*(r-W)))+(∑r∈S',aj g d (ξ r) (ξ r)/((r-α)*(r-W)))=∑r∈S',2*aj g d (ξ r) (ξ r)/((r-α)*(r-W)):=by rw[<-jw];exact sc λ r=>by ring
 linarith[e3,ea,eb,f1]
lemma bQ{n}{U:y4 n}{g}(V:ag U g)(hW:∀x∈U,∀l i j k,cf g x l i j k=0)(hP:∀x∈U,∀i j k,aK g x i j k=0){x}(hx:x∈U)(p l i j k:Fin n):be g x p l i j k=0:=by
 obtain⟨W,ψ,A,o,S,b3,b2,J,K,L⟩:=bd V hx;let h:=ad ψ g
 have O:ag W h:=V.gs A;have hp a b:h 0 a b=if a=b then 1 else 0:=by simp[h,b3,one_apply]
 have H a b:=((O.gd a b).contDiffAt (z3 O.isOpen o)).differentiableAt iN;have D a b:=((O.gn a b).contDiffAt (z3 O.isOpen o)).differentiableAt iN;have M a b:zI (λ y=>h y a b) 0:=((O.f8 a b).contDiffAt (z3 O.isOpen o)).differentiableAt iN;have P a b:zI (λ y=>au h y a b) 0:=((O.gh a b).contDiffAt (z3 O.isOpen o)).differentiableAt iN
 have z q a b:pd q (λ y=>af h y a b) 0=0:=by
  have:aK h 0 q a b=0:=by rw[dF V A o];simp[hP (ψ 0) (A.mapsTo o)]
  simpa[aK,h,J]using this
 have B q a b:pd q (λ y=>ae h y a b) 0=0:=by
  dsimp only[ae];rw[bc (f:=λ r y=>au h y a r*af h y r b) univ λ r _=>(P a r).fun_mul (H r b)];exact jD λ r _=>by rw[a2 (P a r) (H r b),L,z];ring
 have R q d a b c:be h 0 q d a b c=0:=by
  have b1:(λ y=>aq h y d a b c)=ᶠ[z0 0] λ y=>((if d=a then 1 else 0)*af h y b c -
    (if d=b then 1 else 0)*af h y a c+
    ae h y d a*h y b c-ae h y d b*h y a c):=
   g2 (z3 O.isOpen o) λ y hy=>kD.mp ((dM V A hy d a b c).trans (by simp[hW (ψ y) (A.mapsTo hy)]))
  dsimp only[be];have Y:∀m u v,ab h 0 m u v=0:=J;simp only[Y,kv,kz,jz,kx]
  have a':pd q (λ y=>aq h y d a b c) 0=pd q (λ y=>((if d=a then 1 else 0)*af h y b c -
    (if d=b then 1 else 0)*af h y a c+
    ae h y d a*h y b c-ae h y d b*h y a c)) 0:=by
   simp[pd,b1.fderiv_eq]
  have d1:=(H b c).const_mul (if d=a then (1:Q)else 0);have d2:=(H a c).const_mul (if d=b then (1:Q)else 0);have d3:=(D d a).fun_mul (M b c);have d4:=(D d b).fun_mul (M a c);rw[a',cB (f:=λ y=>(if d=a then 1 else 0)*af h y b c - (if d=b then 1 else 0)*af h y a c+ae h y d a*h y b c) ((d1.fun_sub d2).fun_add d3) d4,dd (f:=λ y=>(if d=a then 1 else 0)*af h y b c - (if d=b then 1 else 0)*af h y a c) (d1.fun_sub d2) d3,cB d1 d2,aE _ (H b c),aE _ (H a c),a2 (D d a) (M b c),a2 (D d b) (M a c),z,z,B,B,show pd q (λ y=>h y b c) 0=0 from K q b c,show pd q (λ y=>h y a c) 0=0 from K q a c];ring
 rw[<-S]
 exact fb (A.det_ne 0 o)
  (λ q d a b c=>by rw[<-fH V A o];exact R q d a b c) p l i j k
theorem d0{n:ℕ}(hn:1≤n){U:y4 n}{g:y5 n}(O:ag U g){eN:ai n}(L:eN∈U)(hW:∀x∈U,∀l i j k,cf g x l i j k=0)(hC:∀x∈U,∀i j k,bl g x i j k=0){d:Finset Q}(a':∀x∈U,∀μ,(∃v:ai n,v≠0∧ae g x*ᵥv=μ•v)↔μ∈d):(∀x∈U,∀p l i j k,be g x p l i j k=0)∧((∃μ:Q,d={μ}∧∀x∈U,∀j k,af g x j k=μ*g x j k)∨(∃κ:Q,0<κ∧d={-κ,κ})):=by
 classical
 have R:d.Nonempty:=by
  obtain⟨B,ev,hB,ft⟩:=cy O L;let i0:Fin n:=⟨0,hn⟩
  refine⟨ev i0,(a' eN L (ev i0)).mp ⟨λ a=>B a i0,λ h0=>hB ?_,ft i0⟩⟩
  have:B*ᵥzQ i0=0:=by ext a;simpa[mulVec,dotProduct,single_apply]using jI h0 a
  exact absurd (iu hB this) λ hc=>by simpa using jI hc i0
 have g':d.card≤2:=by
  by_contra hF
  push Not at hF
  let D:Q:=d.min' R
  have b3:=d.min'_mem R;have ec:(d.erase D).Nonempty:=by rw[<-card_pos,Finset.card_erase_of_mem b3];omega
  let P:Q:=(d.erase D).min' ec
  have b':=(d.erase D).min'_mem ec;have b4:=g8 b';let f1:Q:=d.max' R
  have gm:=d.max'_mem R;have gN:=lt_of_le_of_ne (d.min'_le P b4) (g9 b').symm
  have hp:P< f1:=by
   refine lt_of_le_of_ne (d.le_max' P b4) λ hz=>?_
   have g1:d⊆{D,P}:=λ γ cz=>by
    by_cases h1:γ=D
    · simp[h1]
    · have hA:=(d.erase D).min'_le γ (hE.mpr ⟨h1,cz⟩)
      have hG:γ≤P:=hz▸d.le_max' γ cz;simp[le_antisymm hG hA]
   have:d.card≤2:=(Finset.card_le_card g1).trans Finset.card_le_two;omega
  have hl:=gN.trans hp;obtain⟨ha,e3⟩:=cS O hW hC a' L b3 b4 gN.ne;obtain⟨hb,ea⟩:=cS O hW hC a' L b3 gm hl.ne
  have hD:0≤D+P:=by
   rw[e3];refine jE λ γ cz=>?_
   have gb:=g9 cz;have br:=g8 cz;have hq:=lt_of_le_of_ne ((d.erase D).min'_le γ br) gb.symm
   exact div_nonneg (kZ (by norm_num) (dS O L _))
    (kW (by linarith) (by linarith)).le
  have hH:D+f1≤0:=by
   rw[ea];refine sum_nonpos λ γ cz=>?_
   have gc:=g9 cz;have br:=g8 cz;have ga:=g9 br;have ew:=g8 br;have ho:D< γ:=lt_of_le_of_ne (d.min'_le γ ew) ga.symm;have h3:γ< f1:=lt_of_le_of_ne (d.le_max' γ ew) gc;have f':(γ-D)*(γ-f1)<0:=mul_neg_of_pos_of_neg (by linarith) (by linarith)
   exact div_nonpos_of_nonneg_of_nonpos
    (kZ (by norm_num) (dS O L _)) f'.le
  linarith
 have hK:=card_pos.mpr R;obtain⟨f2,c0,e',cd,c'⟩:=e6 O a';rcases(show d.card=1∨d.card=2 by omega)with ht | hu
 · obtain⟨μ,cb⟩:=card_eq_one.mp ht
   have cc:∀x∈U,∀j k,af g x j k=μ*g x j k:=λ x K j k=>by
    have h1:ap g d μ x=1:=by simpa[cb]using c0 x K
    have hS:ae g x=μ•1:=by simpa[h1]using e' x K μ (by simp[cb])
    have:=jH (bn O K) j k;rw[hS,iI,iF]at this;simpa using this.symm
   have ca:∀x∈U,∀i j k,aK g x i j k=0:=λ x K i j k=>by
    have e1:(λ y=>af g y j k)=ᶠ[z0 x] λ y=>μ*g y j k:=g2 (z3 O.isOpen K) λ y hy=>cc y hy j k
    have hJ:pd i (λ y=>af g y j k) x=μ*pd i (λ y=>g y j k) x:=by
     have:pd i (λ y=>af g y j k) x=pd i (λ y=>μ*g y j k) x:=by simp[pd,e1.fderiv_eq]
     rw[this,aE _ ((z1 (O.gf K j k)))]
    dsimp only[aK];rw[hJ,O.f6 K];have h1 m:=cc x K m k;have h2 m:af g x j m=μ*g x m j:=by rw[cc x K j m,O.symm K j m]
    simp only[h1,h2,ju,kp,jw];have s1:∑m,μ*(ab g x m i j*g x m k)=∑m,ab g x m i j*(μ*g x m k):=sc λ _=>by ring
    have s2:∑m,μ*(ab g x m i k*g x m j)=∑m,ab g x m i k*(μ*g x m j):=sc λ _=>by ring
    linarith
   exact⟨λ x K=>bQ O hW ca K,Or.inl ⟨μ,cb,cc⟩⟩
 · obtain⟨a,b,hs,dP⟩:=card_eq_two.mp hu
   let α:=min a b
   let V:=max a b
   have eb:α< V:=by
    rcases lt_or_gt_of_ne hs with h | h
    · simpa[α,V,min_eq_left h.le,max_eq_right h.le]using h
    · simpa[α,V,min_eq_right h.le,max_eq_left h.le]using h
   have o:d={α,V}:=by
    rcases le_total a b with h | h
    · simp[α,V,min_eq_left h,max_eq_right h,dP]
    · rw[dP,Finset.pair_comm];simp[α,V,min_eq_right h,max_eq_left h]
   have d4:α∈d:=by simp[o]
   have dp:V∈d:=by simp[o]
   obtain⟨_,hf⟩:=cS O hW hC a' L d4 dp eb.ne;have d1:(d.erase α).erase V=∅:=by ext γ;simp[o];tauto
   rw[d1,sum_empty]at hf;have d3:0< V:=by linarith
   have es:α= -V:=by linarith
   have ca:∀x∈U,∀i j k,aK g x i j k=0:=λ x K i j k=>by
    have H:∀μ (w:ai n),zD (λ y=>ap g d μ y*ᵥw) U:=λ μ w=>jT.mpr λ r=>show zD
     (λ y=>∑s,ap g d μ y r s*w s) U from
     i9 λ s _=>(f2 μ r s).mul (jW (c:=w s))
    have Y:∀{μ},μ∈d->∀(w:ai n),∀y∈U,ae g y*ᵥ(ap g d μ y*ᵥw)=μ•(ap g d μ y*ᵥw):=λ J w y hy=>by rw[iJ,e' y hy _ J,iO]
    have S:∀{μ z} (J:μ∈d) (M:z∈d),μ≠z->∀(u v:ai n),ap g d μ x*ᵥ
      ay g (λ y=>ap g d μ y*ᵥu)
       (λ y=>ap g d z y*ᵥv) x=0:=λ{μ z} J M R u v=>by
     have hc:=jG (ap g d μ x*ᵥ · )
      (fo O hC O.isOpen Set.Subset.rfl (H μ u) (H z v) (Y J u) (Y M v) K)
     have hr:ap g d μ x*ae g x=μ•ap g d μ x:=by
      have he:d.erase μ={z}:=by
       have el:d={μ,z}:=by
        rcases(by simpa[o]using J:μ=α∨μ=V)with rfl | rfl<;>rcases(by simpa[o]using M:z=α∨z=V)with rfl | rfl
        · exact absurd rfl R
        · exact o
        · rw[o,Finset.pair_comm]
        · exact absurd rfl R
       ext γ;simp only[hE,el,Finset.mem_insert,Finset.mem_singleton];exact⟨λ⟨h1,h2⟩=>h2.resolve_left h1,λ h=>⟨h▸R.symm,Or.inr h⟩⟩
      have hI:ap g d μ x=(μ-z)⁻¹•(ae g x-z•1):=by simp[ap,he]
      have d':ap g d μ x*ae g x=ae g x*ap g d μ x:=by rw[hI];simp only[lW,l6,ks,kr,iG,iF]
      rw[d',e' x K μ J]
     have h0:(z-μ)•(ap g d μ x*ᵥ
       ay g (λ y=>ap g d μ y*ᵥu)
        (λ y=>ap g d z y*ᵥv) x)=0:=by
      simpa[mulVec_sub,mulVec_smul,mulVec_mulVec,hr,smul_mulVec,sub_smul]using hc
     exact(smul_eq_zero.mp h0).resolve_left (kE.mpr R.symm)
    have b2:∀{μ z} (J:μ∈d) (M:z∈d),μ≠z->∀(u v:ai n),ap g d z x*ᵥ
      ay g (λ y=>ap g d μ y*ᵥu)
       (λ y=>ap g d μ y*ᵥv) x=0:=λ{μ z} J M R u v=>by
     refine cA O K λ w=>?_
     rw[c' x K z M];let A y:=ap g d μ y*ᵥu
     let B y:=ap g d μ y*ᵥv
     let C y:=ap g d z y*ᵥw
     have ef y (hy:y∈U):aj g y (B y) (C y)=0:=by dsimp only[B,C];rw[c' y hy μ J,iJ,cd y hy μ J z M,kR R];simp[aj]
     have hM:fc A (λ y=>aj g y (B y) (C y)) x=0:=by have e1:(λ y=>aj g y (B y) (C y))=ᶠ[z0 x] λ _=>(0:Q):=g2 (z3 O.isOpen K) ef;simp[fc,pd,e1.fderiv_eq]
     have hm:=cv O O.isOpen Set.Subset.rfl (H μ v) (H z w) K (X:=A);have eS:B x=ap g d μ x*ᵥB x:=by dsimp only[B];rw[iJ,cd x K μ J μ J,kQ rfl]
     have hk:aj g x (B x) (ay g A C x)=0:=by rw[eS,c' x K μ J];dsimp only[A,C];rw[S J M R u w];simp[aj]
     change aj g x (ay g A B x) (C x)=0;linarith
    have W:∀{μ z} (J:μ∈d) (M:z∈d) (u v:ai n),∑a,∑b,(ap g d μ x*ᵥu) a*(ap g d z x*ᵥv) b*aK g x a b k=0:=λ{μ z} J M u v=>by
     let A y:=ap g d μ y*ᵥu
     let B y:=ap g d z y*ᵥv
     have dv:ae g x*ᵥay g A B x=z•ay g A B x:=by
      have b1:ap g d α x+ap g d V x=1:=by simpa[o,Finset.sum_pair eb.ne]using c0 x K
      obtain⟨τ,h4,ez,d2⟩:∃τ∈d,τ≠z∧ap g d z x+ap g d τ x=1:=by
       rcases(by simpa[o]using M:z=α∨z=V)with rfl | rfl
       · exact⟨V,dp,eb.ne',b1⟩
       · exact⟨α,d4,eb.ne,by rw[add_comm];exact b1⟩
      have ep:ap g d τ x*ᵥay g A B x=0:=by
       by_cases h:μ=z
       · subst h;exact b2 J h4 ez.symm u v
       · have ey:μ=τ:=by
          rcases(by simpa[o]using J:μ=α∨μ=V)with rfl | rfl<;>rcases(by simpa[o]using M:z=α∨z=V)with rfl | rfl<;>rcases(by simpa[o]using h4:τ=α∨τ=V)with rfl | rfl<;>simp_all
         subst ey;exact S J M h u v
      have e2:ay g A B x=ap g d z x*ᵥay g A B x:=by have:=jG ( · *ᵥay g A B x) d2;simpa[add_mulVec,ep]using this.symm
      conv_lhs=>rw[e2]
      rw[iJ,e' x K z M,iO,<-e2]
     have dq b:zI (λ y=>B y b) x:=((jT.mp (H z v) b).contDiffAt (z3 O.isOpen K)).differentiableAt iN;have gX b:zI (λ y=>af g y b k) x:=((O.gd b k).contDiffAt (z3 O.isOpen K)).differentiableAt iN;have fz l:zI (λ y=>g y k l) x:=(z1 (O.gf K k l))
     have eS:∀y∈U,∀m,∑b,af g y b m*B y b=z*∑l,g y m l*B y l:=λ y hy m=>by
      have h1:=jG (λ w:ai n=>∑l,g y m l*w l) (Y M v y hy);simp only[iV,kk,mulVec,dotProduct]at h1
      have hL:∑l,g y m l*∑b,ae g y l b*B y b=∑b,af g y b m*B y b:=by
       calc
        _=∑b,(∑l,g y m l*ae g y l b)*B y b:=by simp only[ju,jv,kn];exact jt
        _=_:=sc λ b=>by have:=jH (bn O hy) m b;simp only[iC]at this;rw[this,bi O hy m b]
      have hj:∑l,g y m l*∑b,ae g y l b*B y b=∑l,g y m l*(z*B y l):=h1;rw[<-hL,hj,ju];exact sc λ _=>by ring
     have e0 a:∑b,B x b*aK g x a b k=∑l,(z*g x k l-af g x l k)*(pd a (λ y=>B y l) x+∑b,ab g x l a b*B x b):=by
      have e1:(λ y=>∑b,af g y b k*B y b)=ᶠ[z0 x]
        λ y=>z*∑l,g y k l*B y l:=
       g2 (z3 O.isOpen K) λ y hy=>eS y hy k
      have hi:pd a (λ y=>∑b,af g y b k*B y b) x=pd a (λ y=>z*∑l,g y k l*B y l) x:=by simp[pd,e1.fderiv_eq]
      rw[bc (f:=λ b y=>af g y b k*B y b) univ (λ b _=>(gX b).fun_mul (dq b)),aE _ (i6 λ l _=>(fz l).fun_mul (dq l)),bc (f:=λ l y=>g y k l*B y l) univ (λ l _=>(fz l).fun_mul (dq l))]at hi;simp only[λ b=>a2 (gX b) (dq b),λ l=>a2 (fz l) (dq l),jw,kp,O.f6 K,kq]at hi;have c1:∑b,∑m,B x b*(ab g x m a b*af g x m k)=∑l,∑b,af g x l k*(ab g x l a b*B x b):=by rw[jt];exact z6 λ l b=>by ring
      have c2:∑b,∑m,B x b*(ab g x m a k*af g x b m)=z*∑l,∑m,ab g x m a k*g x m l*B x l:=by
       calc
        _=∑m,ab g x m a k*∑b,af g x b m*B x b:=by
         rw[jt];refine sc λ m=>?_
         rw[ju];exact sc λ b=>by ring
        _=_:=by simp_rw[eS x K,<-kn,ju];rw[jt];exact z6 λ l m=>by ring
      have c3:z*∑l,(∑m,ab g x m a l*g x m k)*B x l=∑l,z*g x k l*∑b,ab g x l a b*B x b:=by
       trans (z*∑l,∑m,ab g x m a l*g x m k*B x l)
       · congr 1;exact sc λ l=>jv _ _ _
       · rw[ju];refine(sc λ l=>ju _ _ _).trans ?_
         rw[jt];refine sc λ l=>?_
         rw[ju];refine sc λ b=>?_
         rw[O.symm K l k];ring
      have c4:∑b,B x b*pd a (λ y=>af g y b k) x=∑b,pd a (λ y=>af g y b k) x*B x b:=sc λ _=>ko _ _;have c5:∑l,z*g x k l*pd a (λ y=>B y l) x=z*∑l,g x k l*pd a (λ y=>B y l) x:=by rw[ju];exact sc λ _=>by ring
      dsimp only[aK];simp only[kr,jx,kp,jw,ks];have hd:∑b,B x b*∑m,ab g x m a b*af g x m k=∑l,af g x l k*∑b,ab g x l a b*B x b:=(sc λ b=>ju _ _ _).trans (c1.trans (sc λ l=>(ju _ _ _).symm))
      have hh:∑b,B x b*∑m,ab g x m a k*af g x b m=z*∑l,(∑m,ab g x m a k*g x m l)*B x l:=(sc λ b=>ju _ _ _).trans
       (c2.trans (by congr 1;exact sc λ l=>(jv _ _ _).symm))
      rw[hd,hh,c4,c5,<-c3];linarith
     calc
      ∑a,∑b,A x a*B x b*aK g x a b k
       =∑a,A x a*∑b,B x b*aK g x a b k:=sc λ a=>by rw[ju];exact sc λ b=>by ring
      _=∑l,(z*g x k l-af g x l k)*ay g A B x l:=by simp_rw[e0];dsimp only[ay];simp only[ju];rw[jt];exact z6 λ l a=>by ring
      _=∑l,g x k l*(z•ay g A B x-ae g x*ᵥay g A B x) l:=by
       simp only[iX,iV,kk,kr,jx,ks,mulVec,dotProduct];congr 1
       · exact sc λ _=>by ring
       · symm
         calc
          ∑l,g x k l*∑b,ae g x l b*ay g A B x b
           =∑b,(∑l,g x k l*ae g x l b)*ay g A B x b:=by simp only[ju,jv,kn];exact jt
          _=_:=sc λ b=>by have:=jH (bn O K) k b;simp only[iC]at this;rw[this,bi O K k b]
      _=0:=by simp[dv]
    let ei:ai n:=single i 1
    let ej:ai n:=single j 1
    have b1:ap g d α x+ap g d V x=1:=by simpa[o,Finset.sum_pair eb.ne]using c0 x K
    have hv a:(ap g d α x*ᵥei) a+(ap g d V x*ᵥei) a=ei a:=by simpa[add_mulVec]using jI (jG ( · *ᵥei) b1) a
    have hw b:(ap g d α x*ᵥej) b+(ap g d V x*ᵥej) b=ej b:=by simpa[add_mulVec]using jI (jG ( · *ᵥej) b1) b
    have em:∑a,∑b,ei a*ej b*aK g x a b k=(∑a,∑b,(ap g d α x*ᵥei) a*(ap g d α x*ᵥej) b*aK g x a b k)+(∑a,∑b,(ap g d α x*ᵥei) a*(ap g d V x*ᵥej) b*aK g x a b k)+(∑a,∑b,(ap g d V x*ᵥei) a*(ap g d α x*ᵥej) b*aK g x a b k)+(∑a,∑b,(ap g d V x*ᵥei) a*(ap g d V x*ᵥej) b*aK g x a b k):=by
     simp only[<-jw];exact z6 λ a b=>by rw[<-hv a,<-hw b];ring
    rw[W d4 d4 ei ej,W d4 dp ei ej,W dp d4 ei ej,W dp dp ei ej]at em;simpa[ei,ej,single_apply]using em
   exact⟨λ x K=>bQ O hW ca K,Or.inr ⟨V,d3,by rw[o,es]⟩⟩
lemma fI(g:y5 1)(x:ai 1)(p l i j k:Fin 1):be g x p l i j k=0:=by dsimp only[be];simp[eW,pd]
lemma et{U:y4 2}{g}(o:ag U g){K₀:Q}(D:∀x∈U,aF g x=2*K₀){x}(r:x∈U)(p l i j k:Fin 2):be g x p l i j k=0:=by
 have B:∀y∈U,∀d a b c,aq g y d a b c=K₀*((if d=a then 1 else 0)*g y b c-(if d=b then 1 else 0)*g y a c):=λ y v d a b c=>by rw[fF o v,D y v];ring
 have z:(λ y=>aq g y l i j k)=ᶠ[z0 x] λ y=>K₀*((if l=i then 1 else 0)*g y j k-(if l=j then 1 else 0)*g y i k):=g2 (z3 o.isOpen r) λ y v=>B y v l i j k;have h a b:zI (λ y=>g y a b) x:=(z1 (o.gf r a b))
 have A:pd p (λ y=>aq g y l i j k) x=K₀*((if l=i then 1 else 0)*pd p (λ y=>g y j k) x -
   (if l=j then 1 else 0)*pd p (λ y=>g y i k) x):=by
  have:pd p (λ y=>aq g y l i j k) x=pd p (λ y=>K₀*((if l=i then 1 else 0)*g y j k-(if l=j then 1 else 0)*g y i k)) x:=by simp[pd,z.fderiv_eq]
  rw[this,aE _ (((h j k).const_mul _).fun_sub ((h i k).const_mul _)),cB ((h j k).const_mul _) ((h i k).const_mul _),aE _ (h j k),aE _ (h i k)]
 dsimp only[be];rw[A,o.f6 r p j k,o.f6 r p i k];simp only[B x r,Fin.sum_univ_two];have H:=o.symm r 1 0
 fin_cases l<;>fin_cases i<;>fin_cases j<;>fin_cases k<;>simp[H]<;>ring
abbrev cG:Type:=zJ
lemma bp:(0:Q)∈zJ:=⟨ln,li⟩
lemma cl:(1:Q)∈zJ:=⟨li,ln⟩
def t0:cG:=⟨0,bp⟩
def t1:cG:=⟨1,cl⟩
def ak(s:Q):cG:=⟨max 0 (min s 1),k9 _ _,max_le li (k7 _ _)⟩
lemma av:lB ak:=jc (j7.max (j9.min j7)) _
lemma aC{s:Q}(d:s∈zJ):ak s=⟨s,d⟩:=by ext;simp[ak,min_eq_left d.2,max_eq_right d.1]
def bH{E}[gG E](d:Set E):Set C(cG,E):={h | ∀t:cG,h t∈d}
lemma cZ{E}[gJ E]{r:Set E}(j:lx r):lx (bH r):=by
 refine isOpen_iff.mpr ?_
 intro i o;have v:IsCompact (Set.range i):=md i.continuous;have h:Set.range i⊆r:=by rintro _ ⟨t,rfl⟩;exact o t
 obtain⟨z,k,d⟩:=v.exists_thickening_subset_open j h;refine⟨z,k,λ A l t=>d ?_⟩
 refine Metric.mem_thickening_iff.mpr ⟨i t,⟨t,rfl⟩,?_⟩
 exact(lS t).trans_lt l
def eM{E F}[gJ E][gJ F](f:E->F)(_Ω:Set E)(d:C(cG,E)):C(cG,F):=open scoped Classical in
 if h:lB (f∘d)then ⟨f∘d,h⟩else 0
lemma cw{E F}[gJ E][gJ F]{f:E->F}{i:Set E}(k:lA f i){d:C(cG,E)}(h:d∈bH i)(t:cG):eM f i d t=f (d t):=by have j:=k.comp_continuous d.continuous h;simp[eM,j]
def dB{E F}[gJ E][gK Q E][gJ F][gK Q F](L:C(cG,E→L[Q] F)):C(cG,E)→L[Q] C(cG,F):=LinearMap.mkContinuous
 {
  toFun:=λ d=>⟨λ t=>L t (d t),isBoundedBilinearMap_apply.continuous.comp (L.continuous.prodMk d.continuous)⟩
  map_add':=λ _ _=>by ext t;simp
  map_smul':=λ _ _=>by ext t;simp}
 ‖L‖ λ d=>(io _ (kZ (ld L) (ld d))).mpr λ t=>((L t).le_opNorm (d t)).trans (mul_le_mul (ik L t) (ik d t) (ld (d t)) (ld L))
def bo{E F}[gJ E][gK Q E][gJ F][gK Q F]:C(cG,E→L[Q] F)→L[Q] C(cG,E)→L[Q] C(cG,F):=LinearMap.mkContinuous
 {
  toFun:=λ L:C(cG,E→L[Q] F)=>dB L
  map_add':=λ h i=>ij λ d=>ip λ t=>by rfl
  map_smul':=λ c L=>ij λ d=>ip λ t=>by rfl}
 1 λ L=>by rw[kt];exact LinearMap.mkContinuous_norm_le _ (ld L) λ d=>(io _ (kZ (ld L) (ld d))).mpr λ t=>((L t).le_opNorm (d t)).trans (mul_le_mul (ik L t) (ik d t) (ld (d t)) (ld L))
lemma fh{E F}[gJ E][gK Q E][gJ F][gK Q F](L:C(cG,E→L[Q] F))(d:C(cG,E))(t:cG):((bo L) d) t=(L t) (d t):=rfl
lemma fk{E F}[gJ E][gC E][gJ F]{B:Set E}(M:lx B){f:E->F}(P:lA f B):lA (eM f B) (bH B):=by
 intro l A;rw[Metric.continuousWithinAt_iff];intro U r;have R:IsCompact (Set.range l):=md l.continuous;obtain⟨d,j,v⟩:=R.exists_cthickening_subset_open M (by rintro _ ⟨t,rfl⟩;exact A t);have D:IsCompact (Metric.cthickening d (Set.range l)):=R.cthickening;have z:=D.uniformContinuousOn_of_continuous (P.mono v);rw[Metric.uniformContinuousOn_iff]at z;obtain⟨o,k,i⟩:=z (U/2) (half_pos r);refine⟨min d o,k8 j k,λ S O h=>?_⟩
 have H:=h.trans_le (k6 _ _);have J:=h.trans_le (k7 _ _);refine lp ((ContinuousMap.dist_le (half_pos r).le).mpr λ t=>?_) (half_lt_self r)
 rw[cw P O t,cw P A t];have K:S t∈Metric.cthickening d (Set.range l):=lQ d _<|Metric.mem_thickening_iff.mpr ⟨l t,⟨t,rfl⟩,(lS t).trans_lt H⟩;have L:l t∈Metric.cthickening d (Set.range l):=lR _ ⟨t,rfl⟩;exact(i (S t) K (l t) L ((lS t).trans_lt J)).le
lemma cY{E F}[gJ E][gK Q E][gC E][gJ F][gK Q F]{l:Set E}(A:lx l){f:E->F}(V:zD f l){d:C(cG,E)}(M:d∈bH l):lz (eM f l) (bo (eM (fderiv Q f) l d)) d:=by
 have R:lA f l:=V.continuousOn;have b3:zD (fderiv Q f) l:=V.fderiv_of_isOpen A (m:=∞) (by simp);have D:lA (fderiv Q f) l:=b3.continuousOn;have hK:IsCompact (Set.range d):=md d.continuous;obtain⟨i,v,j⟩:=hK.exists_cthickening_subset_open A (by rintro _ ⟨t,rfl⟩;exact M t);have S:UniformContinuousOn (fderiv Q f) (Metric.cthickening i (Set.range d)):=hK.cthickening.uniformContinuousOn_of_continuous (D.mono j);rw[Metric.uniformContinuousOn_iff]at S;refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr ?_)
 intro c U;obtain⟨W,z,r⟩:=S c U;filter_upwards[Metric.ball_mem_nhds (0:C(cG,E)) (k8 v z)]with h L;rw[i4]at L;have Y:=L.trans_le (k6 _ _);have a':=L.trans_le (k7 _ _)
 have k:∀t:cG,∀s∈zJ,d t+s•h t∈Metric.cthickening i (Set.range d):=λ t s B=>by
  by_cases h0:h=0
  · subst h0;simp;exact lR _ ⟨t,rfl⟩
  · refine lQ i _<|Metric.mem_thickening_iff.mpr ⟨d t,⟨t,rfl⟩,?_⟩
    rw[mq,kB,lg,lM,lb B.1];exact(lY (ld _) B.2).trans_lt ((ik h t).trans_lt Y)
 have K:d+h∈bH l:=λ t=>by simpa using j (k t 1 ⟨li,ln⟩)
 refine(io _ (kZ U.le (ld h))).mpr λ t=>?_
 change ‖(eM f l (d+h)-eM f l d-bo (eM (fderiv Q f) l d) h) t‖≤c*‖h‖;simp only[ContinuousMap.sub_apply,fh];rw[cw R K t,cw R M t,cw D M t,lT];let g:E->F:=λ y=>f y-fderiv Q f (d t) y
 have o:∀y∈segment Q (d t) (d t+h t),‖fderiv Q g y‖≤c:=by
  rw[segment_eq_image'];rintro _ ⟨s,B,rfl⟩;have P:d t+s•h t∈l:=j (k t s B);have J:zI f (d t+s•h t):=(z2 V (A.mem_nhds P))
  have b4:lz g (fderiv Q f (d t+s•h t)-fderiv Q f (d t))
   (d t+s•h t):=J.hasFDerivAt.sub (fderiv Q f (d t)).hasFDerivAt
  have O:fderiv Q g (d t+s•h t)=_:=b4.fderiv;simp only[kB];rw[O,<-mq];by_cases h0:‖h t‖=0
  · simp[norm_eq_zero.mp h0,U.le]
  · refine(r _ (k t s B) _ (lR _ ⟨t,rfl⟩) ?_).le
    rw[mq,kB,lg,lM,lb B.1];exact(lY (ld _) B.2).trans_lt ((ik h t).trans_lt a')
 have b1:∀y∈segment Q (d t) (d t+h t),zI g y:=by rw[segment_eq_image'];rintro _ ⟨s,B,rfl⟩;simp only[kB];exact((V.contDiffAt (A.mem_nhds (j (k t s B)))).differentiableAt iN).fun_sub (fderiv Q f (d t)).differentiableAt
 have H:=(convex_segment (d t) (d t+h t)).norm_image_sub_le_of_norm_fderiv_le b1 o (left_mem_segment Q _ _) (right_mem_segment Q _ _)
 have b2:g (d t+h t)-g (d t)=f (d t+h t)-f (d t)-fderiv Q f (d t) (h t):=by simp[g,map_add];abel
 rw[b2,kB]at H;exact H.trans (k0 (ik h t) U.le)
lemma contDiffOn_nem.{u}{E:Type u}[gJ E][gK Q E][gC E]{i:Set E}(d:lx i):∀(k:ℕ) {F:Type u} [gJ F] [gK Q F] {f:E->F},zD f i->ContDiffOn Q k (eM f i) (bH i)
 | 0,_,_,_,_,hf=>contDiffOn_zero.mpr (fk d hf.continuousOn)
 | k+1,F,_,_,f,hf=>
  by
  refine(contDiffOn_succ_iff_fderiv_of_isOpen (n:=(k:WithTop ℕ∞)) (cZ d)).mpr ⟨?_,by simp,?_⟩
  · exact λ j h=>(cY d hf h).differentiableAt.differentiableWithinAt
  · have l:∀j∈bH i,fderiv Q (eM f i) j=bo (eM (fderiv Q f) i j):=λ j h=>(cY d hf h).fderiv
    have o:=contDiffOn_nem d k (hf.fderiv_of_isOpen d (m:=∞) (by simp));exact((bo (E:=E) (F:=F)).contDiff.comp_contDiffOn o).congr (λ j h=>by simpa[Function.comp]using l j h)
lemma contDiffOn_infty_nem.{u}{E F:Type u}[gJ E][gK Q E][gC E][gJ F][gK Q F]{d:Set E}(h:lx d){f:E->F}(i:zD f d):zD (eM f d) (bH d):=contDiffOn_infty.mpr λ k=>contDiffOn_nem h k i
def bz{E}[gJ E][gK Q E][CompleteSpace E]:C(cG,E)→L[Q] C(cG,E):=LinearMap.mkContinuous
 {
  toFun:=λ d=>{
   toFun:=λ t=>∫ s in(0:Q)..(t:Q),d (ak s)
   continuous_toFun:=(intervalIntegral.continuous_primitive (λ _ _=>(z9 (d.continuous.comp av))) 0).comp
    ke}
  map_add':=λ i j=>by
   ext t;exact intervalIntegral.integral_add
    ((z9 (i.continuous.comp av)))
    ((z9 (j.continuous.comp av)))
  map_smul':=λ c d=>by ext t;exact jl c _}
 1 λ d=>by
  rw[kt];refine(io _ (ld d)).mpr λ t=>?_
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖d‖)
   (f:=λ s=>d (ak s)) (a:=(0:Q)) (b:=(t:Q))
   λ s _=>ik d (ak s)
  have k: |(t:Q)-0| ≤1:=by rw[kz,lb t.2.1];exact t.2.2
  exact h.trans (mul_le_of_le_one_right (ld d) k)
def aR{E}[gJ E][gK Q E]:E→L[Q] C(cG,E):=LinearMap.mkContinuous
 {
  toFun:=λ x=>ContinuousMap.const cG x
  map_add':=λ _ _=>by ext;simp
  map_smul':=λ _ _=>by ext;simp}
 1 λ x=>by rw[kt];exact(io _ (ld x)).mpr λ _=>ln
def bV{E}[gJ E][gK Q E](t:cG):C(cG,E)→L[Q] E:=LinearMap.mkContinuous
 {
  toFun:=λ d=>d t
  map_add':=λ _ _=>rfl
  map_smul':=λ _ _=>rfl}
 1 λ d=>by rw[kt];exact ik d t
lemma e5{E}[gJ E]{u:Q->E}{L:Q}(R:0≤L)(d:lA u (zJ))(J:∀t∈zJ,‖u t‖≤L*∫ s in(0:Q)..t,‖u s‖):∀t∈zJ,u t=0:=by
 let M:Q:=sSup ((λ s=>‖u s‖) '' zJ)
 have j:=(isCompact_Icc.image_of_continuousOn d.norm).bddAbove;have O:=(ld (u 0)).trans (le_csSup j ⟨0,bp,rfl⟩)
 have A:∀k:ℕ,∀t∈zJ,‖u t‖≤M*(L*t)^k/(k.factorial:Q):=by
  intro k;induction k with
  | zero=>intro t i;simpa using le_csSup j ⟨t,i,rfl⟩
  | succ k U=>
   intro t i
   have o:IntervalIntegrable (λ s=>‖u s‖) lH 0 t:=(d.norm.mono (jg i.2)).intervalIntegrable_of_Icc i.1
   have r:IntervalIntegrable (λ s:Q=>M*(L*s)^k/(k.factorial:Q))
     lH 0 t:=
    (((j7.mul j9).pow k).const_mul M|>.div_const _).intervalIntegrable
     0 t
   have v:=jm i.1 o r λ s K=>U s ⟨K.1,K.2.trans i.2⟩
   have l:∫ s in(0:Q)..t,s^k=t^(k+1)/((k+1:ℕ):Q):=by
    have S(x:Q):HasDerivAt (λ u:Q=>u^(k+1)/((k+1:ℕ):Q)) (x^k) x:=by
     refine((hasDerivAt_pow (k+1) x).div_const ((k+1:ℕ):Q)).congr_deriv ?_;have P:((k+1:ℕ):Q)≠0:=by positivity
     rw[Nat.add_sub_cancel];exact mul_div_cancel_left₀ (x^k) P
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (λ x _=>S x) ((z9 (continuous_pow k)))];simp
   have z:(∫ s in(0:Q)..t,M*(L*s)^k/(k.factorial:Q))=(M*L^k/(k.factorial:Q))*(t^(k+1)/((k+1:ℕ):Q)):=by
    have H:(λ s:Q=>M*(L*s)^k/(k.factorial:Q))=λ s:Q=>(M*L^k/(k.factorial:Q))*s^k:=by ext s;rw[kU];ring
    rw[H,jk,l]
   calc
    ‖u t‖≤L*∫ s in(0:Q)..t,‖u s‖:=J t i
    _≤L*((M*L^k/(k.factorial:Q))*(t^(k+1)/((k+1:ℕ):Q))):=by rw[<-z];exact k0 v R
    _=M*(L*t)^(k+1)/((k+1).factorial:Q):=by
     rw[mj,Nat.cast_mul,kU,mf,mf];have B:(k.factorial:Q)≠0:=Nat.cast_ne_zero.mpr (mi k);have D:((k+1:ℕ):Q)≠0:=by positivity
     field_simp[B,D]
 intro t i;refine norm_eq_zero.mp (le_antisymm ?_ (ld _))
 have h:Tendsto (λ k:ℕ=>M*((L*t)^k/(k.factorial:Q)))
   Filter.atTop (z0 (M*0)):=
  by simpa using((Real.summable_pow_div_factorial (L*t)).tendsto_atTop_zero).const_mul M
 rw[kw]at h;exact ge_of_tendsto h (Filter.Eventually.of_forall λ k=>by simpa[mul_div_assoc]using A k t i)
lemma ff{n}{A:Q->aL n}(hA:lA A (zJ))(l:ai n):∃y:Q->ai n,(∀t∈zJ,ly y (A t*ᵥy t) (zJ) t)∧y 0=l:=by
 let d:C(cG,ai n→L[Q] ai n):={
  toFun:=λ t=>(toLin' (A t)).toContinuousLinearMap
  continuous_toFun:=by
   refine continuous_clm_apply.mpr λ v=>kb λ i=>?_
   change lB λ t:cG=>∑j,A t i j*v j
   exact kc _ λ j _=>(((j8 j).comp ((j8 i).comp (hA.comp_continuous ke λ t=>t.2)))).mul j7}
 let K:C(cG,ai n)→L[Q] C(cG,ai n):=bz.comp (bo d)
 let h:C(cG,ai n):=aR l
 have S:∀(k:ℕ) (t:cG),‖(K^[k] h) t‖≤‖h‖*(‖d‖*(t:Q))^k/(k.factorial:Q):=by
  intro k;induction k with
  | zero=>intro t;simpa using ik h t
  | succ k ih=>
   intro t
   rw[Function.iterate_succ_apply'];let g:C(cG,ai n):=K^[k] h
   change ‖bz (bo d g) t‖≤_;dsimp only[bz,LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,bo]
   have br:∀s∈Set.uIoc (0:Q) (t:Q),‖d (ak s) (g (ak s))‖≤‖d‖*(‖h‖*(‖d‖*s)^k/(k.factorial:Q)):=λ s H=>by
    rw[Set.uIoc_of_le t.2.1]at H;have o:s∈zJ:=⟨H.1.le,H.2.trans t.2.2⟩;rw[aC o]
    exact((d ⟨s,o⟩).le_opNorm _).trans<|mul_le_mul
     (ik d ⟨s,o⟩) (ih ⟨s,o⟩) (ld _)
     (ld d)
   have P:IntervalIntegrable (λ s=>‖d (ak s) (g (ak s))‖)
     lH 0 (t:Q):=
    (((dB d g).continuous.comp av).norm.intervalIntegrable _ _)
   have R:IntervalIntegrable
     (λ s:Q=>‖d‖*(‖h‖*(‖d‖*s)^k/(k.factorial:Q)))
     lH 0 (t:Q):=
    ((((j7.mul j9).pow k).const_mul ‖h‖|>.div_const _).const_mul ‖d‖).intervalIntegrable _ _
   have h1:=(jn t.2.1).trans
    (jm t.2.1 P R λ s H=>by
     have o:s∈zJ:=⟨H.1,H.2.trans t.2.2⟩;rw[aC o]
     exact((d ⟨s,o⟩).le_opNorm _).trans<|mul_le_mul
      (ik d ⟨s,o⟩) (ih ⟨s,o⟩) (ld _)
      (ld d))
   have U:(∫ s in(0:Q)..(t:Q),‖d‖*(‖h‖*(‖d‖*s)^k/(k.factorial:Q)))=‖h‖*(‖d‖*(t:Q))^(k+1)/((k+1).factorial:Q):=by
    have b2:(λ s:Q=>‖d‖*(‖h‖*(‖d‖*s)^k/(k.factorial:Q)))=λ s:Q=>(‖h‖*‖d‖^(k+1)/(k.factorial:Q))*s^k:=by ext s;rw[kU,mf];ring
    have U:∫ s in(0:Q)..(t:Q),s^k=(t:Q)^(k+1)/((k+1:ℕ):Q):=by
     have b3:((k+1:ℕ):Q)≠0:=by positivity
     rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (λ x _=>by
      exact((hasDerivAt_pow (k+1) x).div_const ((k+1:ℕ):Q)).congr_deriv (by rw[Nat.add_sub_cancel];exact mul_div_cancel_left₀ (x^k) b3))
      ((z9 (continuous_pow k)))]
     simp[zero_pow (Nat.succ_ne_zero k)]
    rw[b2,jk,U];simp only[Nat.cast_add,Nat.cast_one,mj,Nat.cast_mul,kU,mf];have a':(k.factorial:Q)≠0:=Nat.cast_ne_zero.mpr (mi k);have b1:((k:Q)+1)≠0:=by positivity
    field_simp[a',b1]
   exact h1.trans_eq U
 have r(k:ℕ):‖K^[k] h‖≤‖h‖*(‖d‖^k/(k.factorial:Q)):=(io _ (by positivity)).mpr λ t=>by
  refine(S k t).trans ?_;rw[mul_div_assoc];refine k0 (mo ?_ (Nat.cast_nonneg _)) (ld _)
  rw[kU];exact mul_le_of_le_one_right (pow_nonneg (ld d) k) (pow_le_one₀ t.2.1 t.2.2)
 have M:Summable (λ k:ℕ=>K^[k] h):=Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖d‖).mul_left ‖h‖) r;let B:C(cG,ai n):=∑' k:ℕ,K^[k] h
 have J:B=h+K B:=by
  have D:K B=∑' k:ℕ,K^[k+1] h:=by have:=K.map_tsum M;simpa only[Function.iterate_succ_apply']using this
  change(∑' k:ℕ,K^[k] h)=h+K B;rw[M.tsum_eq_zero_add,D];rfl
 let y:Q->ai n:=λ s=>B (ak s)
 have b4:y 0=l:=by have:=jG (λ f:C(cG,ai n)=>f t0) J;simp only[lT,h,aR,K,ib,bz,bo,dB,LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,t0,intervalIntegral.integral_same,kx]at this;simpa[y,aC bp,t0]using this
 have z:∀s:Q,s∈zJ->y s=l+∫ O in(0:Q)..s,d (ak O) (B (ak O)):=λ s H=>by have:=jG (λ f:C(cG,ai n)=>f ⟨s,H⟩) J;simpa[y,aC H,h,aR,K,bz,bo,dB]using this
 refine⟨y,λ t ht=>?_,b4⟩
 have W:HasDerivAt (λ s:Q=>l+∫ O in(0:Q)..s,d (ak O) (B (ak O)))
   (d (ak t) (B (ak t))) t:=by
  have V:lB (λ O:Q=>d (ak O) (B (ak O))):=(dB d B).continuous.comp av;simpa using(jj (V.intervalIntegrable _ _) (V.stronglyMeasurableAtFilter _ _) V.continuousAt).const_add l
 have Y:d (ak t) (B (ak t))=A t*ᵥy t:=by simp[y,aC ht,d,Matrix.toLin'_apply]
 rw[<-Y];exact W.hasDerivWithinAt.congr z (z t ht)
lemma co{E}[gJ E][gK Q E][CompleteSpace E]{W:Set E}(B:lx W){f:E->E}(R:zD f W){a}(P:a∈W){j:E≃L[Q] E}(i:HasStrictFDerivAt f (j:E→L[Q] E) a):∃S∈z0 (f a),S⊆(i.toOpenPartialHomeomorph f).target∧zD (i.toOpenPartialHomeomorph f).symm S:=by
 let d:=i.toOpenPartialHomeomorph f
 have h1:=R.fderiv_of_isOpen B (m:=∞) (by simp);have hc:=(h1.contDiffAt (B.mem_nhds P)).continuousAt;have M:=i.hasFDerivAt.fderiv
 have h:{x∈W | ∃e:E≃L[Q] E,(e:E→L[Q] E)=fderiv Q f x}∈z0 a:=by
  have r:(0:Q)<(max 1 ‖(j.symm:E→L[Q] E)‖)⁻¹:=by positivity
  filter_upwards[B.mem_nhds P,hc.tendsto (Metric.ball_mem_nhds _ r)]with x l hxb;refine⟨l,?_⟩;simp only[ml,g5,mq,M]at hxb;let u:E→L[Q] E:=(j.symm:E→L[Q] E).comp ((j:E→L[Q] E)-fderiv Q f x)
  have hu:‖u‖<1:=calc
   ‖u‖≤‖(j.symm:E→L[Q] E)‖*‖(j:E→L[Q] E)-fderiv Q f x‖:=ContinuousLinearMap.opNorm_comp_le _ _
   _≤max 1 ‖(j.symm:E→L[Q] E)‖*‖fderiv Q f x-(j:E→L[Q] E)‖:=by rw[norm_sub_rev];exact k5 (la _ _) (ld _)
   _<max 1 ‖(j.symm:E→L[Q] E)‖*(max 1 ‖(j.symm:E→L[Q] E)‖)⁻¹:=mul_lt_mul_of_pos_left hxb (by positivity)
   _=1:=kK (by positivity)
  let v:(E→L[Q] E) ˣ:=Units.oneSub u hu
  let Y:E≃L[Q] E:=ContinuousLinearEquiv.equivOfInverse (v:E→L[Q] E) ((v⁻¹:(E→L[Q] E) ˣ):E→L[Q] E) (λ z=>by exact jG (λ L:E→L[Q] E=>L z) v.inv_mul) (λ z=>by exact jG (λ L:E→L[Q] E=>L z) v.mul_inv)
  refine⟨Y.trans j,ij λ z=>?_⟩
  have O:j (z-u z)=fderiv Q f x z:=by simp[u]
  exact O
 obtain⟨V,k,H,J⟩:=_root_.mem_nhds_iff.mp h;let S:Set E:=d.target∩d.symm ⁻¹' (d.source∩V)
 have D:lx S:=d.continuousOn_invFun.isOpen_inter_preimage d.open_target (d.open_source.inter H)
 have o:f a∈S:=⟨d.map_source i.mem_toOpenPartialHomeomorph_source,by
  change d.symm (d a)∈d.source∩V;rw[d.left_inv i.mem_toOpenPartialHomeomorph_source];exact⟨i.mem_toOpenPartialHomeomorph_source,J⟩⟩
 refine⟨S,D.mem_nhds o,jh,λ y U=>?_⟩
 obtain⟨l,e,he⟩:=k U.2.2;have A:=R.contDiffAt (B.mem_nhds l);have K:lz f (e:E→L[Q] E) (d.symm y):=by rw[he];exact((z1 A)).hasFDerivAt
 exact(d.contDiffAt_symm U.1 K A).contDiffWithinAt
lemma bT{n}{U:y4 n}(hU:lx U){Γ:ai n->Fin n->Fin n->ai n}(eb:∀m i j,zD (λ x=>Γ x m i j) U){d}(br:d∈U):∃(M:Q),0<M∧zB d M⊆U∧∃(K:y1 n->C(cG,y1 n)),zD K (zB d M×ˢzB (0:ai n) M)∧(∀x∈zB d M,∀v∈zB (0:ai n) M,(∀t:cG,(K (x,v) t).1∈U)∧K (x,v) t0=(x,v)∧(∀t:cG,K (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((K (x,v) (ak s)).2,λ m=> -∑i,∑j,Γ (K (x,v) (ak s)).1 m i j*(K (x,v) (ak s)).2 i*(K (x,v) (ak s)).2 j))):=by
 let P:=y1 n
 let X:=C(cG,P)
 let H:Set P:=U×ˢzU
 have cc:lx H:=hU.prod lv;let F:P->P:=λ p=>(p.2,λ m=> -∑i,∑j,Γ p.1 m i j*p.2 i*p.2 j)
 have hF:zD F H:=by
  refine j4.prodMk (jT.mpr λ m=>ContDiffOn.neg<|i9 λ i _=>i9 λ j _=>?_)
  have h1:zD (λ p:P=>Γ p.1 m i j) H:=(eb m i j).comp j3 λ p hp=>hp.1;have h2 k:zD (λ p:P=>p.2 k) H:=(jV Q Q k).comp_contDiffOn j4;exact(h1.mul (h2 i)).mul (h2 j)
 let l:X:=aR (d,(0:ai n))
 have A:l∈bH H:=λ _=>⟨br,trivial⟩;let Φ:P × X->P × X:=λ q=>(q.1,q.2-aR q.1-bz (eM F H q.2))
 have cb:zG Φ ((d,0),l):=by
  have dq:zU×ˢbH H∈z0 ((d,(0:ai n)),l):=(lv.prod (cZ cc)).mem_nhds ⟨trivial,A⟩
  have h1:zD (λ q:P × C(cG,P)=>q.2-aR q.1)
    (zU×ˢbH H):=
   j4.sub ((aR (E:=P)).contDiff.comp_contDiffOn j3)
  have h2:zD (λ q:P × C(cG,P)=>bz (eM F H q.2))
    (zU×ˢbH H):=
   (bz (E:=P)).contDiff.comp_contDiffOn
    ((contDiffOn_infty_nem cc hF).comp j4 λ q hq=>hq.2)
  have ep:=j3.prodMk (h1.sub h2);exact ep.contDiffAt dq
 let J0:P→L[Q] P:=(lE Q (ai n) (ai n)).prod 0
 have a':fderiv Q F (d,0)=J0:=by
  have h1:lz (λ p:P=>p.2) (lE Q (ai n) (ai n))
   (d,0):=jS
  have h2:lz (λ p:P=>λ m=> -∑i,∑j,Γ p.1 m i j*p.2 i*p.2 j)
    (0:P→L[Q] ai n) (d,0):=by
   refine hasFDerivAt_pi'.mpr ?_;intro m
   have d3 i j:lz (λ p:P=>Γ p.1 m i j*p.2 i*p.2 j)
     (0:P→L[Q] Q) (d,0):=by
    have ej:zI (λ p:P=>Γ p.1 m i j*p.2 i) (d,0):=((((eb m i j).contDiffAt (hU.mem_nhds br)).differentiableAt iN).comp (f:=Prod.fst) (d,(0:ai n)) differentiableAt_fst).fun_mul ((cJ i).differentiableAt.comp _ differentiableAt_snd)
    have el:lz (λ p:P=>p.2 j)
     ((proj j).comp (lE Q (ai n) (ai n)))
     (d,0):=(cJ j).hasFDerivAt.comp _ jS
    exact(ej.hasFDerivAt.fun_mul el).congr_fderiv (by simp)
   have e0:lz (λ p:P=>∑i,∑j,Γ p.1 m i j*p.2 i*p.2 j)
     (0:P→L[Q] Q) (d,0):=by
    simpa using(i7 λ i (_:i∈univ)=>i7 λ j (_:j∈univ)=>d3 i j)
   simpa using e0.fun_neg
  exact(h1.prodMk h2).fderiv
 let o:X→L[Q] X:=bz.comp (bo (aR J0))
 have c':bo (eM (fderiv Q F) H l)=bo (aR J0):=by
  congr 1;refine ip λ t=>ij λ p=>?_
  have dv:=(hF.fderiv_of_isOpen cc (m:=∞) (by simp)).continuousOn;have hn:=cw dv A t;change(eM (fderiv Q F) H l t) p=J0 p;rw[hn];change fderiv Q F (d,0) p=J0 p;rw[a']
 have ea:o.comp o=0:=by
  refine ij λ M=>ip λ t=>jp ?_ ?_
  · change(∫ s in(0:Q)..(t:Q),((o M (ak s)).2,(0:ai n))).1=0
    have h0(u:cG):(o M u).2=0:=by
     change(∫ τ in(0:Q)..(u:Q),((M (ak τ)).2,(0:ai n))).2=0
     have:=(lE Q (ai n) (ai n)).intervalIntegral_comp_comm
      (((M.continuous.comp av).snd.prodMk (j7 (y:=(0:ai n)))).intervalIntegrable (μ:=lH) (0:Q) (u:Q))
     simpa using this.symm
    have ec(s:Q):((o M (ak s)).2,(0:ai n))=(0:P):=jp (h0 _) rfl;simp only[ec,intervalIntegral.integral_zero];rfl
  · change(∫ τ in(0:Q)..(t:Q),((o M (ak τ)).2,(0:ai n))).2=0
    have:=(lE Q (ai n) (ai n)).intervalIntegral_comp_comm (((((o M).continuous.comp av).snd).prodMk (j7:lB λ _:Q=>(0:ai n))).intervalIntegrable (μ:=lH) (0:Q) (t:Q));simpa using this.symm
 let c0:P × X→L[Q] P × X:=(lD Q P X).prod
  (lE Q P X - aR.comp (lD Q P X) - o.comp (lE Q P X))
 let B:X→L[Q] X:=lF Q X+o
 let c1:P × X→L[Q] P × X:=(lD Q P X).prod
  (B.comp (lE Q P X+aR.comp (lD Q P X)))
 have Y(r:X):B (r-o r)=r:=by
  have:o (o r)=0:=by simpa using jG ( · r) ea
  simp[B,map_sub,this]
 have O(r:X):B r-o (B r)=r:=by
  have:o (o r)=0:=by simpa using jG ( · r) ea
  simp[B,map_add,this]
 let e3:(P × X)≃L[Q] (P × X):=ContinuousLinearEquiv.equivOfInverse c0 c1
  (λ q=>by
   ext1
   · rfl
   · change B (q.2-aR q.1-o q.2+aR q.1)=q.2
     rw[sub_right_comm,sub_add_cancel];exact Y q.2)
  (λ q=>by
   ext1
   · rfl
   · change B (q.2+aR q.1)-aR q.1 -
      o (B (q.2+aR q.1))=q.2
     rw[sub_right_comm,O,kC])
 have R:lz Φ (e3:P × X→L[Q] P × X) ((d,0),l):=by
  have hn:lz (λ q:P × X=>bz (eM F H q.2))
    (o.comp (lE Q P X)) ((d,0),l):=by
   have h1:lz (λ q:P × X=>eM F H q.2)
     ((bo (aR J0)).comp (lE Q P X)) ((d,0),l):=by
    rw[<-c'];exact HasFDerivAt.comp (g:=eM F H) ((d,0),l) (cY cc hF A) jS
   exact(bz (E:=P)).hasFDerivAt.comp ((d,0),l) h1
  have es:lz (λ q:P × C(cG,P)=>q.2-aR q.1) _ _:=HasFDerivAt.sub jS ((aR (E:=P)).hasFDerivAt.comp ((d,(0:ai n)),l) jR);exact jR.prodMk (es.sub hn)
 have z:HasStrictFDerivAt Φ (e3:P × X→L[Q] P × X) ((d,0),l):=(cb.hasStrictFDerivAt' R (by simp))
 have c5:Φ ((d,0),l)=((d,0),0):=by
  ext1
  · rfl
  · refine ip λ t=>?_
    have ei:=hF.continuousOn;have ef s:eM F H l (ak s)=(0:P):=by rw[cw ei A];exact jp rfl (by ext;simp[F,l,aR])
    change l t-l t - ∫ s in(0:Q)..(t:Q),eM F H l (ak s)=0;simp[ef]
 let J:=z.toOpenPartialHomeomorph Φ
 have b3:((d,(0:ai n)),(0:X))∈J.target:=by rw[<-c5];exact J.map_source z.mem_toOpenPartialHomeomorph_source
 have ca:zD Φ (zU×ˢbH H):=j3.prodMk ((j4.sub ((aR (E:=P)).contDiff.comp_contDiffOn j3)).sub ((bz (E:=P)).contDiff.comp_contDiffOn ((contDiffOn_infty_nem cc hF).comp j4 λ _ h=>h.2)));obtain⟨dp,D,_,c2⟩:=co (lv.prod (cZ cc)) ca ⟨trivial,A⟩ z;rw[c5]at D;let K:P->X:=λ p=>(J.symm (p,0)).2
 let S:Set P:=(λ p:P=>(p,(0:X))) ⁻¹' dp
 have V:S∈z0 (d,(0:ai n)):=(j9.prodMk j7).continuousAt.preimage_mem_nhds D;have b':zD K S:=(c2.comp (jZ.prodMk jY).contDiffOn λ _ h=>h).snd;have e2:K (d,0)=l:=by have:J.symm (Φ ((d,0),l))=((d,0),l):=J.left_inv (z.mem_toOpenPartialHomeomorph_source);rw[c5]at this;exact jG Prod.snd this
 have W:{p:P | (p,(0:X))∈J.target∧K p∈bH H}∈
   z0 (d,(0:ai n)):=by
  have h1:=(J.open_target.preimage (j9.prodMk j7)).mem_nhds b3;have h2:{p:P | K p∈bH H}∈z0 (d,(0:ai n)):=(b'.contDiffAt V).continuousAt.preimage_mem_nhds ((cZ cc).mem_nhds (e2▸A));exact lP h1 h2
 obtain⟨c3,cd,b1⟩:=iZ.mp (lP V W);obtain⟨d4,cz,c4⟩:=isOpen_iff.mp hU d br;let M:=min c3 d4
 have ev:=k8 cd cz
 have d2:zB d M×ˢzB (0:ai n) M⊆
   zB (d,(0:ai n)) c3:=by
  rintro⟨x,v⟩ ⟨hx,hv⟩;rw[g5,Prod.dist_eq];exact max_lt ((g5.mp hx).trans_le (k6 _ _)) ((g5.mp hv).trans_le (k6 _ _))
 refine⟨M,ev,(g7 (k7 _ _)).trans c4,K,b'.mono λ p hp=>(b1 (d2 hp)).1,λ x hx v hv=>?_⟩
 obtain⟨e1,b2⟩:=(b1 (d2 (show(x,v)∈zB d M×ˢzB 0 M from⟨hx,hv⟩))).2;have b4:Φ (J.symm ((x,v),0))=((x,v),0):=J.right_inv e1;have dP:(J.symm ((x,v),0)).1=(x,v):=jG Prod.fst b4;have d':K (x,v)-aR (x,v)-bz (eM F H (K (x,v)))=0:=by have:=jG Prod.snd b4;dsimp only[Φ]at this;rwa[dP]at this
 have d1(t:cG):K (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),F (K (x,v) (ak s)):=by have h0:=jG (λ f:X=>f t) d';change K (x,v) t-(x,v) - ∫ s in(0:Q)..(t:Q),eM F H (K (x,v)) (ak s)=0 at h0;have em s:=cw hF.continuousOn b2 (ak s);simp_rw[em]at h0;rw[sub_sub]at h0;exact kD.mp h0
 refine⟨λ t=>(b2 t).1,?_,d1⟩
 simpa[t0]using d1 t0
lemma eG{n}{U:y4 n}(hU:lx U){Γ:ai n->Fin n->Fin n->ai n}(c0:∀m i j,zD (λ x=>Γ x m i j) U){h d:Q->y1 n}(k:lA h (zJ))(l:lA d (zJ))(v:∀t∈zJ,(h t).1∈U)(z:∀t∈zJ,(d t).1∈U)(h0:h 0=d 0)(B:∀t∈zJ,h t=h 0+∫ s in(0:Q)..t,((h s).2,λ m=> -∑i,∑j,Γ (h s).1 m i j*(h s).2 i*(h s).2 j))(D:∀t∈zJ,d t=d 0+∫ s in(0:Q)..t,((d s).2,λ m=> -∑i,∑j,Γ (d s).1 m i j*(d s).2 i*(d s).2 j)):∀t∈zJ,h t=d t:=by
 let P:=y1 n
 let Ω:Set P:=U×ˢzU
 have b2:lx Ω:=hU.prod lv;let F:P->P:=λ p=>(p.2,λ m=> -∑i,∑j,Γ p.1 m i j*p.2 i*p.2 j)
 have hF:zD F Ω:=j4.prodMk<|jT.mpr λ m=>ContDiffOn.neg<|i9 λ i _=>i9 λ j _=>(((c0 m i j).comp j3 λ p hp=>hp.1).mul
  ((jV Q Q i).comp_contDiffOn j4)).mul
  ((jV Q Q j).comp_contDiffOn j4)
 let K:Set P:=h '' zJ∪d '' zJ
 have hK:=(isCompact_Icc.image_of_continuousOn k).union (isCompact_Icc.image_of_continuousOn l)
 have J:K⊆Ω:=by
  rintro _ (⟨t,o,rfl⟩ | ⟨t,o,rfl⟩)
  · exact⟨v t o,trivial⟩
  · exact⟨z t o,trivial⟩
 obtain⟨r,hr,O⟩:=hK.exists_cthickening_subset_open b2 J;let K':=Metric.cthickening r K
 have br:IsCompact K':=hK.cthickening
 obtain⟨C,hC⟩:=br.exists_bound_of_continuousOn
  ((hF.fderiv_of_isOpen b2 (m:=∞) (by simp)).continuousOn.mono O)
 let M:Q:=max 0 (sSup ((λ p=>‖F p‖) '' K))
 have H:=(hK.image_of_continuousOn (hF.continuousOn.mono J).norm).bddAbove;let L:Q:=max (max 0 C) (2*M/r)
 have b3:0≤L:=(k9 0 C).trans (k9 _ _)
 have a':∀t∈zJ,‖F (h t)-F (d t)‖≤L*‖h t-d t‖:=λ t o=>by
  have b':h t∈K:=Or.inl ⟨t,o,rfl⟩;have b4:d t∈K:=Or.inr ⟨t,o,rfl⟩;by_cases hd:‖h t-d t‖<r
  · have R:segment Q (d t) (h t)⊆K':=by
     rw[segment_eq_image'];rintro _ ⟨s,A,rfl⟩;refine lQ r _<|Metric.mem_thickening_iff.mpr ⟨d t,b4,?_⟩
     rw[mq,kB,lg,lM,lb A.1];exact(lY (ld _) A.2).trans_lt hd
    have b1:=(convex_segment (d t) (h t)).norm_image_sub_le_of_norm_fderiv_le (C:=L)
     (s:=segment Q (d t) (h t))
     (λ y hy=>(hF.contDiffAt (b2.mem_nhds (O (R hy)))).differentiableAt iN)
     (λ y hy=>(hC y (R hy)).trans ((la 0 C).trans (k9 _ _)))
     (left_mem_segment Q _ _) (right_mem_segment Q _ _)
    exact b1
  · push Not at hd
    have h1:‖F (h t)‖≤M:=(le_csSup H ⟨h t,b',rfl⟩).trans (la _ _);have h2:‖F (d t)‖≤M:=(le_csSup H ⟨d t,b4,rfl⟩).trans (la _ _);have c1:0≤M:=k9 _ _
    calc
     ‖F (h t)-F (d t)‖≤‖F (h t)‖+‖F (d t)‖:=norm_sub_le _ _
     _≤2*M:=by linarith
     _=(2*M/r)*r:=by field_simp[hr.ne']
     _≤L*‖h t-d t‖:=mul_le_mul (la _ _) hd hr.le b3
 have Y:=e5 b3 (k.sub l) λ t o=>by
  have S:h t-d t=∫ s in(0:Q)..t,(F (h s)-F (d s)):=by have i1:IntervalIntegrable (F∘h) lH 0 t:=((hF.continuousOn.comp k λ s A=>⟨v s A,trivial⟩).mono (jg o.2)).intervalIntegrable_of_Icc o.1;have i2:IntervalIntegrable (F∘d) lH 0 t:=((hF.continuousOn.comp l λ s A=>⟨z s A,trivial⟩).mono (jg o.2)).intervalIntegrable_of_Icc o.1;rw[B t o,D t o,h0,add_sub_add_left_eq_sub];exact(intervalIntegral.integral_sub i1 i2).symm
  have V:IntervalIntegrable (λ s=>‖F (h s)-F (d s)‖) lH 0 t:=((((hF.continuousOn.comp k λ s A=>⟨v s A,trivial⟩).sub
   (hF.continuousOn.comp l λ s A=>⟨z s A,trivial⟩)).norm).mono
   (jg o.2)).intervalIntegrable_of_Icc o.1
  have W:IntervalIntegrable (λ s=>L*‖h s-d s‖) lH 0 t:=((((k.sub l).norm.mono (jg o.2)).intervalIntegrable_of_Icc o.1)).const_mul L;change ‖h t-d t‖≤_;rw[S];exact((jn o.1).trans (jm o.1 V W λ s A=>a' s ⟨A.1,A.2.trans o.2⟩)).trans_eq (jk L _)
 exact λ t o=>kD.mp (Y t o)
lemma eg{n}{U:y4 n}(hU:lx U){Γ:ai n->Fin n->Fin n->ai n}(M:∀m i j,zD (λ x=>Γ x m i j) U){D:ai n}{δ}{k:y1 n->C(cG,y1 n)}(o:∀x∈zB D δ,∀v∈zB (0:ai n) δ,(∀t:cG,(k (x,v) t).1∈U)∧k (x,v) t0=(x,v)∧(∀t:cG,k (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((k (x,v) (ak s)).2,λ m=> -∑i,∑j,Γ (k (x,v) (ak s)).1 m i j*(k (x,v) (ak s)).2 i*(k (x,v) (ak s)).2 j))){x}(hx:x∈zB D δ){v}(hv:v∈zB (0:ai n) δ){a:Q}(B:a∈zJ)(t:cG):k (x,a•v) t=((k (x,v) ⟨a*t,kZ B.1 t.2.1,lV B.2 t.2.1 t.2.2⟩).1,a•(k (x,v) ⟨a*t,kZ B.1 t.2.1,lV B.2 t.2.1 t.2.2⟩).2):=by
 have br:a•v∈zB (0:ai n) δ:=by
  rw[i4,lg,lM,lb B.1];have S:=(ld v).trans_lt (i4.mp hv);by_cases c2:v=0
  · simp[c2,S]
  · exact(lY (ld v) B.2).trans_lt (i4.mp hv)
 obtain⟨b4,V,c0⟩:=o x hx (a•v) br;obtain⟨L,b1,c1⟩:=o x hx v hv;let l:Q->y1 n:=λ s=>k (x,a•v) (ak s)
 let h:Q->y1 n:=λ s=>((k (x,v) (ak (a*s))).1,a•(k (x,v) (ak (a*s))).2)
 have J:lA l (zJ):=((k (x,a•v)).continuous.comp av).continuousOn
 have K:lA h (zJ):=((((k (x,v)).continuous.comp (av.comp
  (j7.mul j9))).fst).prodMk
  (((k (x,v)).continuous.comp (av.comp (j7.mul j9))).snd.const_smul a)).continuousOn
 have a':h 0=(x,a•v):=by
  have:ak (a*0)=t0:=by simp[aC bp,t0]
  have R:ak 0=t0:=by ext;simp[ak,t0]
  simp[h,R,b1]
 have b':=eG hU M J K
  (λ s _=>b4 (ak s)) (λ s _=>L (ak (a*s)))
  (by simp[l,a',aC bp];exact V)
  (λ s O=>by have:=c0 ⟨s,O⟩;rw[show l 0=(x,a•v)by simpa[l,show ak 0=t0 by ext;simp[ak,t0]]using V];simpa[l,aC O]using this)
  (λ s O=>by
   have r:a*s∈zJ:=⟨kZ B.1 O.1,lV B.2 O.1 O.2⟩;have h2:=c1 ⟨a*s,r⟩;let G:Q->y1 n:=λ u=>((k (x,v) (ak u)).2,λ m=> -∑i,∑j,Γ (k (x,v) (ak u)).1 m i j*(k (x,v) (ak u)).2 i*(k (x,v) (ak u)).2 j)
   have W:lB G:=(((k (x,v)).continuous.comp av).snd).prodMk<|kb λ m=>Continuous.neg<|kc _ λ i _=>kc _ λ j _=>(((M m i j).continuousOn.comp_continuous
    (((k (x,v)).continuous.comp av).fst)
    λ u=>L (ak u)).mul
    ((j8 i).comp (((k (x,v)).continuous.comp av).snd))).mul
    ((j8 j).comp (((k (x,v)).continuous.comp av).snd))
   have P:a•∫ d in(0:Q)..s,G (a*d)=∫ u in(0:Q)..(a*s),G u:=by simpa only[kw]using(intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=s) G a)
   have z:=jG Prod.fst h2;have A:=jG Prod.snd h2;rw[<-P]at z A;let H:Q->y1 n:=λ d=>((h d).2,λ m=> -∑i,∑j,Γ (h d).1 m i j*(h d).2 i*(h d).2 j)
   have Y:lB H:=(((k (x,v)).continuous.comp (av.comp
    (j7.mul j9))).snd.const_smul a).prodMk<|
    kb λ m=>Continuous.neg<|kc _ λ i _=>kc _ λ j _=>(((M m i j).continuousOn.comp_continuous (((k (x,v)).continuous.comp (av.comp (j7.mul j9))).fst) λ u=>L (ak (a*u))).mul ((j8 i).comp (((k (x,v)).continuous.comp (av.comp (j7.mul j9))).snd.const_smul a))).mul
     ((j8 j).comp (((k (x,v)).continuous.comp (av.comp (j7.mul j9))).snd.const_smul a))
   have b2:(∫ d in(0:Q)..s,H d).1=(a•∫ d in(0:Q)..s,G (a*d)).1:=by have l1:=(lD Q (ai n) (ai n)).intervalIntegral_comp_comm (Y.intervalIntegrable (μ:=lH) 0 s);have l2:=(lD Q (ai n) (ai n)).intervalIntegral_comp_comm ((show lB λ d:Q=>G (a*d)from W.comp (j7.mul j9)).intervalIntegrable (μ:=lH) 0 s);change(lD Q (ai n) (ai n)) (∫ d in(0:Q)..s,H d)=a•(lD Q (ai n) (ai n)) (∫ d in(0:Q)..s,G (a*d));rw[<-l1,<-l2,<-jl];rfl
   have b3:(∫ d in(0:Q)..s,H d).2=a•(a•∫ d in(0:Q)..s,G (a*d)).2:=by
    have l1:=(lE Q (ai n) (ai n)).intervalIntegral_comp_comm (Y.intervalIntegrable (μ:=lH) 0 s);have l2:=(lE Q (ai n) (ai n)).intervalIntegral_comp_comm ((show lB λ d:Q=>G (a*d)from W.comp (j7.mul j9)).intervalIntegrable (μ:=lH) 0 s);change(lE Q (ai n) (ai n)) (∫ d in(0:Q)..s,H d)=a•a•(lE Q (ai n) (ai n)) (∫ d in(0:Q)..s,G (a*d));rw[<-l1,<-l2,<-jl,<-jl];refine jG (λ f:Q->ai n=>∫ d in(0:Q)..s,f d) (funext λ d=>funext λ m=>?_)
    simp only[ContinuousLinearMap.coe_snd',H,G,h,iV,kk,kI,ju];congr 1;exact z6 λ i j=>by ring
   rw[a'];simp only[h,aC r]
   ext1
   · change(k (x,v) ⟨a*s,r⟩).1=x+(∫ d in(0:Q)..s,H d).1
     rw[b2,z];rfl
   · change a•(k (x,v) ⟨a*s,r⟩).2=a•v+(∫ d in(0:Q)..s,H d).2
     rw[b3,A];exact smul_add _ _ _)
  (t:Q) t.2
 have r:a*(t:Q)∈zJ:=⟨kZ B.1 t.2.1,lV B.2 t.2.1 t.2.2⟩;simpa[l,h,aC t.2,aC r]using b'
lemma bw{n}{U:y4 n}(hU:lx U){Γ:ai n->Fin n->Fin n->ai n}(H:∀m i j,zD (λ x=>Γ x m i j) U){o:ai n}{r}(O:0<r){d:y1 n->C(cG,y1 n)}(b3:zD d (zB o r×ˢzB (0:ai n) r))(h:∀x∈zB o r,∀v∈zB (0:ai n) r,(∀t:cG,(d (x,v) t).1∈U)∧d (x,v) t0=(x,v)∧(∀t:cG,d (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((d (x,v) (ak s)).2,λ m=> -∑i,∑j,Γ (d (x,v) (ak s)).1 m i j*(d (x,v) (ak s)).2 i*(d (x,v) (ak s)).2 j))){x}(R:x∈zB o r):(d (x,0) t1).1=x∧fderiv Q (λ v=>(d (x,v) t1).1) 0=lF Q (ai n):=by
 have D:(0:ai n)∈zB (0:ai n) r:=g4 O;have l:(d (x,0) t1).1=x:=by have:=jG Prod.fst (eg hU H h R D bp t1);have h0:=(h x R 0 D).2.1;have b2:(0:cG)=t0:=rfl;simpa[b2,h0]using this
 have B:zI (λ v=>(d (x,v) t1).1) 0:=by have W:zG d (x,0):=b3.contDiffAt ((g6.prod g6).mem_nhds ⟨R,D⟩);have h1:zG (λ v=>((bV t1) (d (x,v))).1) 0:=((bV (E:=y1 n) t1).contDiff.contDiffAt.comp 0 (W.comp 0 (jX.prodMk l7))).fst;exact(z1 h1)
 refine⟨l,ij λ w=>?_⟩
 by_cases hw:w=0
 · subst hw;simp
 let c:Q:=r/(2*‖w‖)
 have hc:0< c:=kX O (kW (by norm_num) (lf.mpr hw));let v:ai n:=c•w
 have hv:v∈zB (0:ai n) r:=by
  rw[i4,lg,lM,abs_of_pos hc];have:r/(2*‖w‖)*‖w‖=r/2:=by field_simp[norm_ne_zero_iff.mpr hw]
  rw[this];linarith
 have Y:ly (λ a:Q=>(d (x,a•v) t1).1)
   (fderiv Q (λ u=>(d (x,u) t1).1) 0 v) (zJ) 0:=by
  have z:=zero_smul Q v
  have:=HasFDerivAt.comp_hasDerivAt (0:Q) (z.symm▸B.hasFDerivAt)
   (by simpa using(hasDerivAt_id (0:Q)).smul_const v)
  have L:=this.hasDerivWithinAt (s:=zJ);rw[z]at L;exact L
 obtain⟨V,z,b1⟩:=h x R v hv;let P:Q->ai n:=λ s=>(d (x,v) (ak s)).2
 have k:=((d (x,v)).continuous.comp av).snd
 have a':ly (λ a:Q=>(d (x,a•v) t1).1) v (zJ) 0:=by
  have A:HasDerivAt (λ a:Q=>x+∫ s in(0:Q)..a,P s) (P 0) 0:=by simpa using(jj (k.intervalIntegrable _ _) (k.stronglyMeasurableAtFilter _ _) k.continuousAt).const_add x
  have J:P 0=v:=by simpa[P,aC bp,t0]using jG Prod.snd z
  rw[J]at A;refine A.hasDerivWithinAt.congr (λ a ha=>?_) (by simp[l])
  have hr:=jG Prod.fst (eg hU H h R hv ha t1);simp only[t1,ku]at hr;have hi:=jG Prod.fst (b1 ⟨a,ha⟩);let G:Q->y1 n:=λ s=>((d (x,v) (ak s)).2,λ m=> -∑i,∑j,Γ (d (x,v) (ak s)).1 m i j*(d (x,v) (ak s)).2 i*(d (x,v) (ak s)).2 j)
  have S:lB G:=k.prodMk<|kb λ m=>Continuous.neg<|kc _ λ i _=>kc _ λ j _=>(((H m i j).continuousOn.comp_continuous
   (((d (x,v)).continuous.comp av).fst) λ s=>V (ak s)).mul
   ((j8 i).comp k)).mul ((j8 j).comp k)
  have K:=(lD Q (ai n) (ai n)).intervalIntegral_comp_comm (S.intervalIntegrable (μ:=lH) 0 a)
  change(d (x,a•v) ⟨1,cl⟩).1=_;rw[hr];symm;rw[hi];symm;change x+(lD Q (ai n) (ai n))
   (∫ s in(0:Q)..a,G s)=x+∫ s in(0:Q)..a,P s
  rw[<-K];rfl
 have M:fderiv Q (λ u=>(d (x,u) t1).1) 0 v=v:=by have u1:=Y.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc lh 0 bp);have u2:=a'.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc lh 0 bp);simpa using gZ (u1.symm.trans u2) (1:Q)
 simp only[v,lq]at M;have:=jG (c⁻¹• · ) M;simpa[smul_smul,inv_mul_cancel₀ hc.ne']using this
lemma fP{n}{f:Q->ai n}{d:ai n}{s:Set Q}{t:Q}(h:∀i,ly (λ j=>f j i) (d i) s t):ly f d s t:=by
 refine hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hasFDerivWithinAt_pi'.mpr ?_)
 exact λ i=>(h i).hasFDerivWithinAt
lemma f4{n}{f:Q->ai n}{d:ai n}{t:Q}(h:∀i,HasDerivAt (λ j=>f j i) (d i) t):HasDerivAt f d t:=by rw[mn,hasFDerivAt_pi'];exact λ i=>(h i).hasFDerivAt
lemma bN{n}{U:y4 n}{g}(S:ag U g){c v d h dW₁ dW₂:Q->ai n}{t:Q}(_ht:t∈zJ)(D:c t∈U)(Y:ly c (v t) (zJ) t)(z:ly d (dW₁ t) (zJ) t)(A:ly h (dW₂ t) (zJ) t):ly (λ s=>aj g (c s) (d s) (h s)) (aj g (c t) (λ l=>dW₁ t l+∑i,∑j,ab g (c t) l i j*v t i*d t j) (h t)+aj g (c t) (d t) (λ l=>dW₂ t l+∑i,∑j,ab g (c t) l i j*v t i*h t j)) (zJ) t:=by
 have H i j:ly (λ s=>g (c s) i j)
   (∑k,v t k*pd k (λ y=>g y i j) (c t)) (zJ) t:=by
  have R:=(z1 (S.gf D i j));have B:=R.hasFDerivAt.comp_hasDerivWithinAt t Y
  have K:fderiv Q (λ y=>g y i j) (c t) (v t)=∑k,v t k*pd k (λ y=>g y i j) (c t):=by
   conv_lhs=>rw[show v t=∑k,v t k•zQ k by
    ext r;simp[single_apply]]
   simp[map_sum,map_smul,pd,smul_eq_mul]
  rwa[K]at B
 have V i:ly (λ s=>d s i) (dW₁ t i) (zJ) t:=(cJ i).hasFDerivAt.comp_hasDerivWithinAt t z;have W j:ly (λ s=>h s j) (dW₂ t j) (zJ) t:=(cJ j).hasFDerivAt.comp_hasDerivWithinAt t A
 have J:ly (λ s=>∑i,∑j,g (c s) i j*d s i*h s j)
   (∑i,∑j,(((∑k,v t k*pd k (λ y=>g y i j) (c t))*d t i+g (c t) i j*dW₁ t i)*h t j+g (c t) i j*d t i*dW₂ t j)) (zJ) t:=
  i8 λ i _=>i8 λ j _=>((H i j).mul (V i)).mul (W j)
 refine J.congr_deriv (Eq.symm ?_)
 dsimp only[aj];simp only[S.f6 D,kp,kq,jw]
 have s1:(∑i,∑j,∑k,∑a,g (c t) i j*(ab g (c t) i k a*v t k*d t a)*h t j)=∑a,∑j,∑k,∑m,v t k*(ab g (c t) m k a*g (c t) m j)*d t a*h t j:=by
  conv_lhs=>arg 2;ext i;arg 2;ext j;rw[jt]
  conv_lhs=>arg 2;ext i;rw[jt]
  rw[jt];refine sc λ a=>?_
  rw[jt];refine sc λ j=>?_
  rw[jt];exact z6 λ k m=>by ring
 have s2:(∑i,∑j,∑k,∑b,g (c t) i j*d t i*(ab g (c t) j k b*v t k*h t b))=∑i,∑b,∑k,∑m,v t k*(ab g (c t) m k b*g (c t) m i)*d t i*h t b:=sc λ i=>by
  conv_lhs=>arg 2;ext j;rw[jt]
  rw[jt];refine sc λ b=>?_
  rw[jt];exact z6 λ k m=>by rw[S.symm D m i];ring
 have L:∑x,∑o,(∑k,v t k*∑m,ab g (c t) m k x*g (c t) m o)*d t x*h t o=∑x,∑o,∑k,∑m,v t k*(ab g (c t) m k x*g (c t) m o)*d t x*h t o:=z6 λ _ _=>by simp only[ju,jv,kn]
 have O:∑x,∑o,(∑k,v t k*∑m,ab g (c t) m k o*g (c t) m x)*d t x*h t o=∑x,∑o,∑k,∑m,v t k*(ab g (c t) m k o*g (c t) m x)*d t x*h t o:=z6 λ _ _=>by simp only[ju,jv,kn]
 have M:∑i,∑j,g (c t) i j*(∑k,∑a,ab g (c t) i k a*v t k*d t a)*h t j=∑a,∑j,∑k,∑m,v t k*(ab g (c t) m k a*g (c t) m j)*d t a*h t j:=by rw[<-s1];exact z6 λ _ _=>by simp only[ju,jv]
 have P:∑i,∑j,g (c t) i j*d t i*(∑k,∑b,ab g (c t) j k b*v t k*h t b)=∑i,∑b,∑k,∑m,v t k*(ab g (c t) m k b*g (c t) m i)*d t i*h t b:=by rw[<-s2];exact z6 λ _ _=>by simp only[ju]
 simp only[ju,jv]at M P L O ⊢;linarith[M,P,L,O]
lemma bJ{f:Q->Q}(h:∀t∈zJ,ly f 0 (zJ) t){t:Q}(i:t∈zJ):f t=f 0:=(convex_Icc (0:Q) 1).is_const_of_fderivWithin_eq_zero
 (λ s d=>(h s d).differentiableWithinAt)
 (λ s d=>by rw[(h s d).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc lh s d)];ext;simp)
 i bp
lemma bP{n}{U:y4 n}{g}(H:ag U g){x}(K:x∈U):∃B:Fin n->ai n,∀a b,aj g x (B a) (B b)=if a=b then 1 else 0:=by
 have k:=H.posDef x K;have d:=k.1;let j:=(d.eigenvectorUnitary:aL n)
 let D:=lC λ i=>(sqrt (d.eigenvalues i))⁻¹
 let A:=j*D
 have r:jᵀ*j=1:=by simpa[j,star_eq_conjTranspose]using iw.mp d.eigenvectorUnitary.2
 have l:g x=j*lC d.eigenvalues*jᵀ:=by simpa[j,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id]using d.spectral_theorem
 have o:Aᵀ*g x*A=1:=by
  have z:Dᵀ=D:=Matrix.diagonal_transpose _
  calc
   Aᵀ*g x*A
    =D*((jᵀ*j)*lC d.eigenvalues*(jᵀ*j))*D:=by
     dsimp only[A];conv_lhs=>rw[l]
     simp only[iA,z,iE]
   _=D*lC d.eigenvalues*D:=by simp[r,mul_assoc]
   _=1:=by
    simp only[D,Matrix.diagonal_mul_diagonal,<-Matrix.diagonal_one];congr 1;ext i;have v:=k.eigenvalues_pos i;have J:=(sqrt_pos.mpr v).ne'
    rw[show(sqrt (d.eigenvalues i))⁻¹*d.eigenvalues i*(sqrt (d.eigenvalues i))⁻¹=(sqrt (d.eigenvalues i))⁻¹*(sqrt (d.eigenvalues i))⁻¹*(sqrt (d.eigenvalues i)*sqrt (d.eigenvalues i))by
     rw[lN v.le];ring]
    field_simp[J]
 refine⟨λ a i=>A i a,λ a b=>?_⟩
 have h:=jH o a b;simp only[iC,iz,iD,jv]at h;rw[<-h];dsimp only[aj];rw[jt];exact z6 λ _ _=>by ring
lemma fr{n}{U:y4 n}{g}(r:ag U g){x}(v:x∈U){e:Fin n->ai n}(l:∀a b,aj g x (e a) (e b)=if a=b then 1 else 0)(w:ai n):aj g x w w=∑a,aj g x w (e a)^2:=by
 let E:aL n:=λ i a=>e a i
 have h:Eᵀ*g x*E=1:=by ext a b;simp only[iC,iz,iD,jv];rw[<-l a b];dsimp only[aj,E];rw[jt];exact z6 λ _ _=>by ring
 have d:E.det≠0:=λ o=>by have:=jG Matrix.det h;simp[det_mul,o]at this
 let c:=E⁻¹*ᵥw
 have k:w=λ i=>∑a,c a*e a i:=by
  have:E*ᵥc=w:=by simp[c,mulVec_mulVec,mul_nonsing_inv _ d.isUnit]
  ext i;simpa[E,mulVec,dotProduct,mul_comm]using(jI this i).symm
 have j a:aj g x w (e a)=c a:=by
  conv_lhs=>rw[k]
  rw[show(λ i=>∑a,c a*e a i)=λ i=>∑b∈univ,(c b•e b) i from rfl,b6 univ];simp[aS,l]
 simp_rw[j]
 conv_lhs=>rw[k]
 rw[show(λ i=>∑a,c a*e a i)=λ i=>∑a∈univ,(c a•e a) i from rfl,b6 univ];refine sc λ a=>?_
 rw[aS,bF r v];change c a*aj g x (λ i=>∑b,c b*e b i) (e a)=c a^2;rw[<-k,j a,sq]
lemma eL{n}{U:y4 n}{g}(H:ag U g)(M:∀x∈U,∀p l i j k,be g x p l i j k=0){c v:Q->ai n}(a':∀t∈zJ,c t∈U)(hc:∀t∈zJ,ly c (v t) (zJ) t){e:Fin n->Q->ai n}(he:∀a,∀t∈zJ,ly (e a) (λ l=> -∑p,∑q,ab g (c t) l p q*v t p*e a t q) (zJ) t)(a b r s:Fin n){t:Q}(ht:t∈zJ):(∑i,∑j,∑k,∑l,e a t i*e b t j*e r t k*e s t l*az g (c t) i j k l)=∑i,∑j,∑k,∑l,e a 0 i*e b 0 j*e r 0 k*e s 0 l*az g (c 0) i j k l:=by
 refine bJ (f:=λ d=>∑i,∑j,∑k,∑l,e a d i*e b d j*e r d k*e s d l*az g (c d) i j k l) (λ d K=>?_) ht
 have L:=a' d K;let h:=ab g (c d)
 let z:=az g (c d)
 have J p i j k l:pd p (λ y=>az g y i j k l) (c d)=∑m,(h m p i*z m j k l+h m p j*z i m k l+h m p k*z i j m l+h m p l*z i j k m):=by
  have R q:zI (λ y=>g y l q) (c d):=(z1 (H.gf L l q));have P q:=((H.gi q i j k).contDiffAt (z3 H.isOpen L)).differentiableAt iN;have O q:pd p (λ y=>aq g y q i j k) (c d)=∑m,(-h q p m*aq g (c d) m i j k+h m p i*aq g (c d) q m j k+h m p j*aq g (c d) q i m k+h m p k*aq g (c d) q i j m):=by have hz:=M (c d) L p q i j k;dsimp only[be,h]at hz ⊢;simp only[jx,jw,kH,jy]at hz ⊢;linarith
  dsimp only[az,z,h];rw[bc univ λ q _=>(R q).fun_mul (P q)];simp only[λ q=>a2 (R q) (P q),H.f6 L,O,jw,kp,kq,ju,jv]
  have h0:(∑q,∑m,h m p q*g (c d) m l*aq g (c d) q i j k)+∑q,∑m,g (c d) l q*(-h q p m*aq g (c d) m i j k)=0:=by
   rw[jt (f:=λ q m=>g (c d) l q*_),<-jw];exact jD λ q _=>by rw[<-jw];exact jD λ m _=>by rw[H.symm L l m];dsimp[h];ring
  have sw:∀(f:ai n) (A:Fin n->ai n),∑q,∑m,g (c d) l q*(f m*A q m)=∑m,∑q,f m*(g (c d) l q*A q m):=λ _ _=>jt.trans<|z6 λ _ _=>by ring
  have S:∑q,∑m,h m p l*g (c d) m q*aq g (c d) q i j k=∑m,∑q,h m p l*(g (c d) m q*aq g (c d) q i j k):=jt.trans<|z6 λ _ _=>by ring
  dsimp only[h]at h0 S;linarith[h0,S,sw (λ m=>h m p i) (λ q m=>aq g (c d) q m j k),sw (λ m=>h m p j) (λ q m=>aq g (c d) q i m k),sw (λ m=>h m p k) (λ q m=>aq g (c d) q i j m)]
 have b2 i j k l:ly (λ u=>az g (c u) i j k l)
   (∑p,v d p*pd p (λ y=>az g y i j k l) (c d)) (zJ) d:=by
  have b3:zD (λ y=>az g y i j k l) U:=i9 λ m _=>(H.f8 l m).mul (H.gi m i j k)
  have b1:=(((z5 b3 (z3 H.isOpen L))).differentiableAt
   (by simp)).hasFDerivAt.comp_hasDerivWithinAt d (hc d K)
  have hv:fderiv Q (λ y=>az g y i j k l) (c d) (v d)=∑p,v d p*pd p (λ y=>az g y i j k l) (c d):=by
   conv_lhs=>rw[show v d=∑p,v d p•zQ p by ext q;simp[single_apply]]
   simp[map_sum,map_smul,pd,smul_eq_mul]
  rwa[hv]at b1
 have B u q:ly (λ w=>e u w q)
   (-∑p,∑m,h q p m*v d p*e u d m) (zJ) d:=
  (cJ q).hasFDerivAt.comp_hasDerivWithinAt
   d (he u d K)
 refine(i8 λ i (_:i∈univ)=>i8 λ j (_:j∈univ)=>i8 λ k (_:k∈univ)=>i8 λ l (_:l∈univ)=>((((B a i).mul (B b j)).mul (B r k)).mul (B s l)).mul (b2 i j k l)).congr_deriv (Eq.symm ?_)
 let D:Fin n->ai n:=λ u q=>∑p,∑m,h q p m*v d p*e u d m
 have sl(V W Y u4:Fin n) (T:y9 n):(∑i,∑j,∑k,∑l,D V i*e W d j*e Y d k*e u4 d l*T i j k l)=∑i,∑j,∑k,∑l,e V d i*e W d j*e Y d k*e u4 d l*∑p,∑m,v d p*(h m p i*T m j k l):=by
  have h1 i:∑j,∑k,∑l,D V i*e W d j*e Y d k*e u4 d l*T i j k l=∑m,∑j,∑k,∑l,e V d m*e W d j*e Y d k*e u4 d l*∑p,v d p*(h i p m*T i j k l):=by dsimp only[D];simp only[jv,ju];rw[bI];exact y3 λ m j k l=>sc λ p=>by ring
  simp_rw[h1];rw[jt];refine sc λ i=>?_
  rw[jt];refine sc λ j=>?_
  rw[jt];refine sc λ k=>?_
  rw[jt];refine sc λ l=>?_
  simp_rw[<-ju];exact jG (e V d i*e W d j*e Y d k*e u4 d l* · ) (jt.trans<|sc λ _=>(ju _ _ _).symm)
 have o(f:y9 n):(∑i,∑j,∑k,∑l,f i j k l)=∑j,∑k,∑l,∑i,f i j k l:=jt.trans<|sc λ _=>jt.trans<|sc λ _=>jt;have k1:=sl a b r s z
 have k2:(∑i,∑j,∑k,∑l,e a d i*D b j*e r d k*e s d l*z i j k l)=∑i,∑j,∑k,∑l,e a d i*e b d j*e r d k*e s d l*∑p,∑m,v d p*(h m p j*z i m k l):=by
  rw[o,o (λ i j k l=>e a d i*e b d j*_*_*_)];refine(y3 λ j k l i=>by ring).trans ((sl b r s a λ j k l i=>z i j k l).trans ?_)
  exact y3 λ _ _ _ _=>by ring
 have k3:(∑i,∑j,∑k,∑l,e a d i*e b d j*D r k*e s d l*z i j k l)=∑i,∑j,∑k,∑l,e a d i*e b d j*e r d k*e s d l*∑p,∑m,v d p*(h m p k*z i j m l):=by
  rw[o,o,o (λ i j k l=>e a d i*e b d j*_*_*_),o (λ j k l i=>e a d i*e b d j*_*_*_)];refine(y3 λ k l i j=>by ring).trans ((sl r s a b λ k l i j=>z i j k l).trans ?_)
  exact y3 λ _ _ _ _=>by ring
 have k4:(∑i,∑j,∑k,∑l,e a d i*e b d j*e r d k*D s l*z i j k l)=∑i,∑j,∑k,∑l,e a d i*e b d j*e r d k*e s d l*∑p,∑m,v d p*(h m p l*z i j k m):=by
  rw[<-o (λ l i j k=>e a d i*e b d j*e r d k*D s l*z i j k l),<-o (λ l i j k=>e a d i*e b d j*e r d k*e s d l*_)];refine(y3 λ l i j k=>by ring).trans ((sl s a b r λ l i j k=>z i j k l).trans ?_)
  exact y3 λ _ _ _ _=>by ring
 dsimp only[Pi.mul_apply];simp_rw[J];simp only[ju,kq,kp,kH,kI,jw,jy];dsimp only[D]at k1 k2 k3 k4;simp only[ju,jv]at k1 k2 k3 k4 ⊢;linarith[k1,k2,k3,k4]
lemma eX{n}{U:y4 n}{g}(hg:ag U g){b4:ai n}{δ}{z:y1 n->C(cG,y1 n)}(ef:zD z (zB b4 δ×ˢzB (0:ai n) δ))(o:∀x∈zB b4 δ,∀v∈zB (0:ai n) δ,(∀t:cG,(z (x,v) t).1∈U)∧z (x,v) t0=(x,v)∧(∀t:cG,z (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((z (x,v) (ak s)).2,λ m=> -∑i,∑j,ab g (z (x,v) (ak s)).1 m i j*(z (x,v) (ak s)).2 i*(z (x,v) (ak s)).2 j))){x}(hx:x∈zB b4 δ){v}(hv:v∈zB (0:ai n) δ)(u:ai n):let c:Q->ai n:=λ s=>(z (x,v) (ak s)).1
  let h:Q->ai n:=λ s=>(z (x,v) (ak s)).2
  let J:Q->ai n:=λ s=>(fderiv Q (λ w=>z (x,w)) v u (ak s)).1
  let DJ:Q->ai n:=λ s l=>(fderiv Q (λ w=>z (x,w)) v u (ak s)).2 l+∑i,∑j,ab g (c s) l i j*h s i*J s j
  J 0=0∧DJ 0=u∧
  J 1=fderiv Q (λ w=>(z (x,w) t1).1) v u∧
  (∀t∈zJ,ly J (λ l=>DJ t l-∑i,∑j,ab g (c t) l i j*h t i*J t j) (zJ) t)∧
  (∀t∈zJ,ly DJ (λ l=> -(∑p,∑q,ab g (c t) l p q*h t p*DJ t q) - ∑p,∑i,∑j,J t p*h t i*h t j*aq g (c t) l p i j)
   (zJ) t):=by
 let P:=y1 n
 let Y:Set P:=U×ˢzU
 have d3:lx Y:=hg.isOpen.prod lv;let F:P->P:=λ p=>(p.2,λ m=> -∑i,∑j,ab g p.1 m i j*p.2 i*p.2 j)
 have hF:zD F Y:=j4.prodMk<|jT.mpr λ m=>ContDiffOn.neg<|i9 λ i _=>i9 λ j _=>(((hg.f5 m i j).comp j3 λ p hp=>hp.1).mul
  ((jV Q Q i).comp_contDiffOn j4)).mul
  ((jV Q Q j).comp_contDiffOn j4)
 have b1:zG (λ w=>z (x,w)) v:=(ef.contDiffAt ((g6.prod g6).mem_nhds ⟨hx,hv⟩)).comp v (jX.prodMk l7);have H:=(b1.differentiableAt iN).hasFDerivAt;let A:C(cG,P):=z (x,v)
 let d:C(cG,P):=fderiv Q (λ w=>z (x,w)) v u
 have O:A∈bH Y:=λ t=>⟨(o x hx v hv).1 t,trivial⟩
 have cb:(λ w=>z (x,w)-aR (x,w)-bz (eM F Y (z (x,w))))=ᶠ[z0 v]
   λ _=>(0:C(cG,P)):=by
  filter_upwards[g6.mem_nhds hv]with w hw;obtain⟨hUw,-,hiw⟩:=o x hx w hw;have cd:z (x,w)∈bH Y:=λ t=>⟨hUw t,trivial⟩;refine ip λ t=>?_
  have h1:=hiw t;have ea s:=cw hF.continuousOn cd (ak s);change z (x,w) t-(x,w) - ∫ s in(0:Q)..(t:Q),eM F Y (z (x,w)) (ak s)=(0:P);simp_rw[ea];rw[h1,kB,kA]
 have a':lz (λ w:ai n=>aR (x,w))
   (aR.comp (ContinuousLinearMap.inr Q (ai n) (ai n))) v:=
  (aR (E:=P)).hasFDerivAt.comp v ((jP x v).prodMk (jO v))
 have b3:lz (λ w:ai n=>bz (eM F Y (z (x,w))))
   (bz.comp ((bo (eM (fderiv Q F) Y A)).comp (fderiv Q (λ w=>z (x,w)) v))) v:=
  (bz (E:=P)).hasFDerivAt.comp v (HasFDerivAt.comp (g:=eM F Y) v (cY d3 hF O) H)
 have c0:d-aR ((0:ai n),u) -
   bz (bo (eM (fderiv Q F) Y A) d)=0:=by
  have hd:=(H.sub a').sub b3
  have h0:fderiv Q (λ w=>z (x,w)-aR (x,w) -
   bz (eM F Y (z (x,w)))) v u=0:=by simp[cb.fderiv_eq]
  have e1:fderiv Q (λ w=>z (x,w)-aR (x,w)-bz (eM F Y (z (x,w)))) v=_:=hd.fderiv;rw[e1]at h0;simpa[d]using h0
 have S(t:cG):fderiv Q F (A t) (d t)=((d t).2,λ m=> -∑i,∑j,((∑p,(d t).1 p*pd p (λ y=>ab g y m i j) (A t).1)*(A t).2 i*(A t).2 j+ab g (A t).1 m i j*(d t).2 i*(A t).2 j+ab g (A t).1 m i j*(A t).2 i*(d t).2 j)):=by
  have R:=(o x hx v hv).1 t
  have e0 m i j:lz (λ p:P=>ab g p.1 m i j)
    ((fderiv Q (λ y=>ab g y m i j) (A t).1).comp (lD Q (ai n) (ai n))) (A t):=
   (((hg.f5 m i j).contDiffAt (z3 hg.isOpen R)).differentiableAt iN).hasFDerivAt.comp _ jR
  have d1 k:lz (λ p:P=>p.2 k)
    ((cJ k).comp (lE Q (ai n) (ai n))) (A t):=
   (cJ k).hasFDerivAt.comp _ jS
  have d4:lz (λ p:P=>(F p).1) (lE Q (ai n) (ai n)) (A t):=jS;have dp(m:Fin n):=HasFDerivAt.fun_neg<|i7 λ i (_:i∈univ)=>i7 λ j (_:j∈univ)=>((e0 m i j).fun_mul (d1 i)).fun_mul (d1 j);have dq:=d4.prodMk (hasFDerivAt_pi.mpr dp);rw[dq.fderiv];apply jp; · rfl
  funext m;change(ContinuousLinearMap.pi λ m=>_) (d t) m=_;rw[ContinuousLinearMap.pi_apply,_root_.neg_apply,FunLike.coe_sum,h6];congr 1;refine sc λ i=>?_
  rw[FunLike.coe_sum,h6];refine sc λ j=>?_
  have eb:fderiv Q (λ y=>ab g y m i j) (A t).1 (d t).1=∑p,(d t).1 p*pd p (λ y=>ab g y m i j) (A t).1:=by
   conv_lhs=>rw[show(d t).1=∑p,(d t).1 p•zQ p by ext q;simp[single_apply]]
   simp[map_sum,map_smul,pd,smul_eq_mul]
  simp only[_root_.add_apply,_root_.smul_apply,ib,ic,kk];change _=_;rw[show(ContinuousLinearMap.fst Q (ai n) (ai n)) (d t)=(d t).1 from rfl,show(ContinuousLinearMap.snd Q (ai n) (ai n)) (d t)=(d t).2 from rfl,eb];ring
 let G:C(cG,P):=bo (eM (fderiv Q F) Y A) d
 have b2(t:cG):G t=fderiv Q F (A t) (d t):=by change(eM (fderiv Q F) Y A t) (d t)=_;rw[cw (hF.fderiv_of_isOpen d3 (m:=∞) (by simp)).continuousOn O t]
 have D:∀s∈zJ,d (ak s)=((0:ai n),u)+∫ τ in(0:Q)..s,G (ak τ):=λ s hs=>by have h0:=jG (λ f:C(cG,P)=>f ⟨s,hs⟩) c0;change d ⟨s,hs⟩-(0,u) - ∫ τ in(0:Q)..s,G (ak τ)=0 at h0;rw[aC hs];exact eq_of_sub_eq_zero (by rw[<-sub_sub];exact h0)
 have K(t:Q) (B:t∈zJ):ly (λ s=>d (ak s)) (fderiv Q F (A ⟨t,B⟩) (d ⟨t,B⟩))
   (zJ) t:=by
  have c5:lB λ τ=>G (ak τ):=G.continuous.comp av
  have M:HasDerivAt (λ s=>((0:ai n),u)+∫ τ in(0:Q)..s,G (ak τ))
    (G (ak t)) t:=by
   simpa using(jj (c5.intervalIntegrable _ _) (c5.stronglyMeasurableAtFilter _ _) c5.continuousAt).const_add ((0:ai n),u)
  rw[aC B,b2]at M;exact M.hasDerivWithinAt.congr D (D t B)
 have L(t:Q) (B:t∈zJ):ly (λ s=>A (ak s)) (F (A ⟨t,B⟩)) (zJ) t:=by
  have c4:lB λ τ=>F (A (ak τ)):=hF.continuousOn.comp_continuous (A.continuous.comp av) λ τ=>O (ak τ)
  have M:HasDerivAt (λ s=>(x,v)+∫ τ in(0:Q)..s,F (A (ak τ)))
    (F (A (ak t))) t:=by
   simpa using(jj (c4.intervalIntegrable _ _) (c4.stronglyMeasurableAtFilter _ _) c4.continuousAt).const_add (x,v)
  rw[aC B]at M;refine M.hasDerivWithinAt.congr (λ s hs=>?_) ?_
  · simpa[A,aC hs]using(o x hx v hv).2.2 ⟨s,hs⟩
  · simpa[A,aC B]using(o x hx v hv).2.2 ⟨t,B⟩
 intro c h J DJ;have c2:d (ak 0)=(0,u):=by simpa using D 0 bp
 have d2:J 0=0:=jG Prod.fst c2;have c3:DJ 0=u:=by ext l;have ec:(d (ak 0)).2=u:=jG Prod.snd c2;change(d (ak 0)).2 l+∑i,∑j,ab g (c 0) l i j*h 0 i*J 0 j=u l;simp[ec,d2]
 have dv:J 1=fderiv Q (λ w=>(z (x,w) t1).1) v u:=by
  have hd:lz (λ w=>((bV t1) (z (x,w))).1)
    ((lD Q (ai n) (ai n)).comp ((bV t1).comp (fderiv Q (λ w=>z (x,w)) v))) v:=
   (lD Q (ai n) (ai n)).hasFDerivAt.comp v (((bV (E:=P) t1).hasFDerivAt).comp v H)
  change J 1=fderiv Q (λ w=>((bV (E:=P) t1) (z (x,w))).1) v u
  rw[hd.fderiv];simp[J,show ak 1=t1 by ext;simp[ak,t1],bV]
 have W:∀t∈zJ,ly J (d (ak t)).2 (zJ) t:=λ t B=>by have:=(K t B).fst;rw[S]at this;simp only[aC B];exact this
 refine⟨d2,c3,dv,λ t B=>?_,λ t B=>?_⟩
 · refine(W t B).congr_deriv ?_;ext l;dsimp only[DJ];ring
 · have R:c t∈U:=by simpa[c,aC B]using(o x hx v hv).1 ⟨t,B⟩
   have ca:ly c (h t) (zJ) t:=by simpa only[comp_def,ContinuousLinearMap.coe_fst',F,h,aC B]using(lD Q (ai n) (ai n)).hasFDerivAt.comp_hasDerivWithinAt t (L t B)
   have br i:ly (λ s=>h s i)
     (-∑r,∑q,ab g (c t) i r q*h t r*h t q) (zJ) t:=by
    have h2:=(lE Q (ai n) (ai n)).hasFDerivAt.comp_hasDerivWithinAt t (L t B);simpa only[comp_def,ic,ContinuousLinearMap.coe_snd',F,c,h,aC B]using(cJ i).hasFDerivAt.comp_hasDerivWithinAt t h2
   have dP j:ly (λ s=>J s j) ((d (ak t)).2 j) (zJ) t:=by exact(cJ j).hasFDerivAt.comp_hasDerivWithinAt t (W t B)
   have d' l:ly (λ s=>(d (ak s)).2 l)
    (-∑i,∑j,((∑p,J t p*pd p (λ y=>ab g y l i j) (c t))*h t i*h t j+ab g (c t) l i j*(d (ak t)).2 i*h t j+ab g (c t) l i j*h t i*(d (ak t)).2 j)) (zJ) t:=by
    have h1:=(K t B).snd;rw[S]at h1;have h2:=(cJ l).hasFDerivAt.comp_hasDerivWithinAt t h1;exact h2.congr_deriv (by simp[c,h,J,d,A,aC B])
   have cz l i j:ly (λ s=>ab g (c s) l i j)
    (∑p,h t p*pd p (λ y=>ab g y l i j) (c t)) (zJ) t:=by
    have hd:=((hg.f5 l i j).contDiffAt (z3 hg.isOpen R)).differentiableAt iN;have b':=hd.hasFDerivAt.comp_hasDerivWithinAt t ca
    have cc:fderiv Q (λ y=>ab g y l i j) (c t) (h t)=∑p,h t p*pd p (λ y=>ab g y l i j) (c t):=by
     conv_lhs=>rw[show h t=∑p,h t p•zQ p by
      ext q;simp[single_apply]]
     simp[map_sum,map_smul,pd,smul_eq_mul]
    rwa[cc]at b'
   refine fP λ l=>by
    have e2:=(d' l).fun_add<|i8 λ i (_:i∈univ)=>i8 λ j (_:j∈univ)=>(((cz l i j).mul (br i)).mul (dP j));refine e2.congr_deriv ?_;symm;set V:ai n:=(d (ak t)).2
    have c1:∑i,∑j,ab g (c t) l i j*V i*h t j=∑i,∑j,ab g (c t) l i j*h t i*V j:=by
     rw[jt];exact z6 λ i j=>by rw[hg.f7 R l j i];ring
    dsimp only[DJ,aq];simp only[neg_add_rev,jw,jx,kq,kp,kH,kI,jy,c1]
    have p1:∑i,∑j,(∑p,h t p*pd p (λ y=>ab g y l i j) (c t))*h t i*J t j=∑p,∑i,∑j,J t p*h t i*h t j*pd i (λ y=>ab g y l p j) (c t):=by
     have hs p j q:pd p (λ y=>ab g y l j q) (c t)=pd p (λ y=>ab g y l q j) (c t):=by
      have e3:(λ y=>ab g y l j q)=ᶠ[z0 (c t)]
        λ y=>ab g y l q j:=
       g2 (z3 hg.isOpen R) λ y hy=>hg.f7 hy l j q
      simp[pd,e3.fderiv_eq]
     simp_rw[jv];rw[a8 (λ i j p=>h t p*pd p (λ y=>ab g y l i j) (c t)*h t i*J t j)];rw[a8 (λ i p j=>h t i*pd i (λ y=>ab g y l p j) (c t)*h t p*J t j)];exact y2 λ p i j=>by rw[hs i j p];ring
    have p2:∑i,∑j,(∑p,J t p*pd p (λ y=>ab g y l i j) (c t))*h t i*h t j=∑p,∑i,∑j,J t p*h t i*h t j*pd p (λ y=>ab g y l i j) (c t):=by simp_rw[jv];rw[a8];exact y2 λ _ _ _=>by ring
    have p3:∑m,∑j,ab g (c t) l m j*(∑i,∑q,ab g (c t) m i q*h t i*h t q)*J t j=∑p,∑i,∑j,J t p*h t i*h t j*∑m,ab g (c t) l p m*ab g (c t) m i j:=by
     rw[jt];refine sc λ p=>?_
     simp only[jv,ju];rw[jt];refine sc λ i=>?_
     rw[jt];refine z6 λ j m=>?_
     rw[hg.f7 R l m p];ring
    have p4:∑i,∑m,ab g (c t) l i m*h t i*(∑j,∑p,ab g (c t) m j p*h t j*J t p)=∑p,∑i,∑j,J t p*h t i*h t j*∑m,ab g (c t) l i m*ab g (c t) m p j:=by
     simp_rw[ju]
     conv_lhs=>arg 2;ext i;rw[jt];arg 2;ext j;rw[jt]
     conv_lhs=>rw[jt];arg 2;ext j;rw[jt]
     rw[jt];refine sc λ p=>?_
     rw[jt];refine y2 λ i j m=>?_
     rw[hg.f7 R m p j];ring
    dsimp only[Pi.mul_apply,V];simp only[kr,jx,p1,p2,p3,p4];ring
theorem eZ{n:ℕ}{d2 eb:y4 n}{S b3:y5 n}(cd:ag d2 S)(d':ag eb b3)(d3:∀x∈d2,∀p l i j k,be S x p l i j k=0)(d4:∀x∈eb,∀p l i j k,be b3 x p l i j k=0){b1 b2:ai n}{W Y:Q}{h o:y1 n->C(cG,y1 n)}(eN:zD h (zB b1 W×ˢzB (0:ai n) W))(eS:zD o (zB b2 Y×ˢzB (0:ai n) Y))(P:∀x∈zB b1 W,∀v∈zB (0:ai n) W,(∀t:cG,(h (x,v) t).1∈d2)∧h (x,v) t0=(x,v)∧(∀t:cG,h (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((h (x,v) (ak s)).2,λ m=> -∑i,∑j,ab S (h (x,v) (ak s)).1 m i j*(h (x,v) (ak s)).2 i*(h (x,v) (ak s)).2 j)))(a':∀x∈zB b2 Y,∀v∈zB (0:ai n) Y,(∀t:cG,(o (x,v) t).1∈eb)∧o (x,v) t0=(x,v)∧(∀t:cG,o (x,v) t=(x,v)+∫ s in(0:Q)..(t:Q),((o (x,v) (ak s)).2,λ m=> -∑i,∑j,ab b3 (o (x,v) (ak s)).1 m i j*(o (x,v) (ak s)).2 i*(o (x,v) (ak s)).2 j))){D:ai n}(c0:D∈zB b1 W){R:ai n}(e3:R∈zB b2 Y){L:aL n}(h4:∀u w,aj b3 R (L*ᵥu) (L*ᵥw)=aj S D u w)(hv:∀a b c d:ai n,(∑i,∑j,∑k,∑l,(L*ᵥa) i*(L*ᵥb) j*(L*ᵥc) k*(L*ᵥd) l*az b3 R i j k l)=∑i,∑j,∑k,∑l,a i*b j*c k*d l*az S D i j k l){v:ai n}(b':v∈zB (0:ai n) W)(e2:L*ᵥv∈zB (0:ai n) Y)(u w:ai n):aj b3 (o (R,L*ᵥv) t1).1 (fderiv Q (λ z=>(o (R,z) t1).1) (L*ᵥv) (L*ᵥu)) (fderiv Q (λ z=>(o (R,z) t1).1) (L*ᵥv) (L*ᵥw))=aj S (h (D,v) t1).1 (fderiv Q (λ z=>(h (D,z) t1).1) v u) (fderiv Q (λ z=>(h (D,z) t1).1) v w):=by
 suffices hdiag:∀u:ai n,aj b3 (o (R,L*ᵥv) t1).1
    (fderiv Q (λ z=>(o (R,z) t1).1) (L*ᵥv) (L*ᵥu))
    (fderiv Q (λ z=>(o (R,z) t1).1) (L*ᵥv) (L*ᵥu))=
   aj S (h (D,v) t1).1
    (fderiv Q (λ z=>(h (D,z) t1).1) v u)
    (fderiv Q (λ z=>(h (D,z) t1).1) v u)by
  have hp:=hdiag (u+w);have h1:=hdiag u;have h2:=hdiag w;rw[iL,lr,lr,eH,cN,cN,eH,cN,cN,bF d' ((a' R e3 _ e2).1 t1) (fderiv Q (λ z=>(o (R,z) t1).1) (L*ᵥv) (L*ᵥw)) _,bF cd ((P D c0 _ b').1 t1) (fderiv Q (λ z=>(h (D,z) t1).1) v w) _]at hp;linarith
 clear u w;intro u;have es:D∈d2:=by have:=(P D c0 v b').1 t0;rwa[(P D c0 v b').2.1]at this
 obtain⟨B,cc⟩:=bP cd es;let c5:Fin n->ai n:=λ a=>L*ᵥB a
 have ep a b:aj b3 R (c5 a) (c5 b)=if a=b then 1 else 0:=by rw[h4,cc]
 let vp:ai n:=λ p=>aj S D v (B p)
 let R0:y9 n:=λ b p q a=>∑i,∑j,∑k,∑l,B b i*B p j*B q k*B a l*az S D i j k l
 let K:aL n:=λ a b=>∑p,∑q,vp p*vp q*R0 b p q a
 let y0:ai n:=λ a=>aj S D u (B a)
 have d1:∀{U:y4 n} {g:y5 n} (hg:ag U g)
   (ft:∀y∈U,∀p l i j k,be g y p l i j k=0)
   {dq:ai n} {δ:Q} {γ:y1 n->C(cG,y1 n)}
   (hn:zD γ (zB dq δ×ˢzB (0:ai n) δ))
   (O:∀y∈zB dq δ,∀z∈zB (0:ai n) δ,(∀t:cG,(γ (y,z) t).1∈U)∧γ (y,z) t0=(y,z)∧(∀t:cG,γ (y,z) t=(y,z)+∫ s in(0:Q)..(t:Q),((γ (y,z) (ak s)).2,λ m=> -∑i,∑j,ab g (γ (y,z) (ak s)).1 m i j*(γ (y,z) (ak s)).2 i*(γ (y,z) (ak s)).2 j)))
   {x:ai n} (hx:x∈zB dq δ) {v':ai n} (e1:v'∈zB (0:ai n) δ)
   (u':ai n) (e0:Fin n->ai n)
   (hi:∀a b,aj g x (e0 a) (e0 b)=if a=b then 1 else 0)
   (hk:∀p,aj g x v' (e0 p)=vp p)
   (hm:∀a,aj g x u' (e0 a)=y0 a)
   (hh:∀b p q a,(∑i,∑j,∑k,∑l,e0 b i*e0 p j*e0 q k*e0 a l*az g x i j k l)=R0 b p q a),
   ∃y z:Q->ai n,y 0=0∧z 0=y0∧aj g (γ (x,v') t1).1
     (fderiv Q (λ w=>(γ (x,w) t1).1) v' u')
     (fderiv Q (λ w=>(γ (x,w) t1).1) v' u')=∑a,y 1 a^2∧
    (∀t∈zJ,ly y (z t) (zJ) t)∧
    (∀t∈zJ,ly z (-(K*ᵥy t)) (zJ) t):=by
  intro U g hg ft dq δ γ hn O x hx v' e1 u' e0 hi hk hm hh;let c:Q->ai n:=λ s=>(γ (x,v') (ak s)).1
  let r:Q->ai n:=λ s=>(γ (x,v') (ak s)).2
  have cb:∀t∈zJ,c t∈U:=λ t _=>(O x hx v' e1).1 (ak t);have gc:c 0=x:=by simpa[c,aC bp,t0]using jG Prod.fst (O x hx v' e1).2.1
  have ha:r 0=v':=by simpa[r,aC bp,t0]using jG Prod.snd (O x hx v' e1).2.1
  have V:∀t∈zJ,ly c (r t) (zJ) t∧ly r (λ m=> -∑i,∑j,ab g (c t) m i j*r t i*r t j)
    (zJ) t:=λ t H=>by
   let G:Q->y1 n:=λ s=>(r s,λ m=> -∑i,∑j,ab g (c s) m i j*r s i*r s j)
   have hA:=((γ (x,v')).continuous.comp av).fst;have ec:=((γ (x,v')).continuous.comp av).snd
   have gX:lB G:=ec.prodMk<|kb λ m=>Continuous.neg<|kc _ λ i _=>kc _ λ j _=>(((hg.f5 m i j).continuousOn.comp_continuous hA
    λ s=>(O x hx v' e1).1 (ak s)).mul
    ((j8 i).comp ec)).mul ((j8 j).comp ec)
   have dp:HasDerivAt (λ s=>(x,v')+∫ τ in(0:Q)..s,G τ) (G t) t:=by simpa using(jj (gX.intervalIntegrable _ _) (gX.stronglyMeasurableAtFilter _ _) gX.continuousAt).const_add (x,v')
   have hd:ly (λ s=>(c s,r s)) (G t) (zJ) t:=dp.hasDerivWithinAt.congr
    (λ s hs=>by simpa[c,r,G,aC hs]using
     (O x hx v' e1).2.2 ⟨s,hs⟩)
    (by simpa[c,r,G,aC H]using(O x hx v' e1).2.2 ⟨t,H⟩)
   exact⟨hd.fst,hd.snd⟩
  let A:Q->aL n:=λ t l q=> -∑p,ab g (c t) l p q*r t p
  have hq:lA A (zJ):=ka.mpr λ l=>ka.mpr λ q=>ContinuousOn.neg<|kd _ λ p _=>((hg.f5 l p q).continuousOn.comp
   ((γ (x,v')).continuous.comp av).fst.continuousOn cb).mul
   ((j8 p).comp ((γ (x,v')).continuous.comp av).snd).continuousOn
  have hD a:∃ea:Q->ai n,(∀t∈zJ,ly ea
     (λ l=> -∑p,∑q,ab g (c t) l p q*r t p*ea t q) (zJ) t)∧
    ea 0=e0 a:=by
   obtain⟨ea,hd,h0⟩:=ff hq (e0 a);refine⟨ea,λ t H=>?_,h0⟩
   convert hd t H using 1;ext l
   simp only[mulVec,dotProduct,A,kH,jv,jy];congr 1;exact jt
  choose e he_d he_0 using hD
  have b4:∀t∈zJ,∀a b,aj g (c t) (e a t) (e b t)=if a=b then 1 else 0:=λ t H a b=>by
   have ef:=bJ
    (f:=λ s=>aj g (c s) (e a s) (e b s)) (λ s hs=>by
     have hd:=bN hg hs (cb s hs) (V s hs).1
      (he_d a s hs) (he_d b s hs) (dW₁:=λ τ l=> -∑p,∑q,ab g (c τ) l p q*r τ p*e a τ q)
      (dW₂:=λ τ l=> -∑p,∑q,ab g (c τ) l p q*r τ p*e b τ q)
     convert hd using 1;simp[aj]) H
   rw[ef,gc,he_0 a,he_0 b,hi]
  have c2:∀t∈zJ,∀p,aj g (c t) (r t) (e p t)=vp p:=λ t H p=>by
   have ef:=bJ
    (f:=λ s=>aj g (c s) (r s) (e p s)) (λ s hs=>by
     have hd:=bN hg hs (cb s hs) (V s hs).1
      (V s hs).2 (he_d p s hs) (dW₁:=λ τ l=> -∑p,∑q,ab g (c τ) l p q*r τ p*r τ q)
      (dW₂:=λ τ l=> -∑a,∑b,ab g (c τ) l a b*r τ a*e p τ b)
     convert hd using 1;simp[aj]) H
   rw[ef,gc,ha,he_0 p,hk]
  have br:∀t∈zJ,∀w:ai n,w=λ i=>∑b,aj g (c t) w (e b t)*e b t i:=λ t H w=>by
   refine cA hg (cb t H) (u:=w-λ i=>∑b,aj g (c t) w (e b t)*e b t i) (λ z=>?_)|>kD.mp
   let E:aL n:=λ i a=>e a t i
   have gN:Eᵀ*g (c t)*E=1:=by ext a b;simp only[iC,iz,iD,jv];rw[<-b4 t H a b];dsimp only[aj,E];rw[jt];exact z6 λ _ _=>by ring
   have hr:E.det≠0:=λ h0=>by have:=jG Matrix.det gN;simp[det_mul,h0]at this
   let cz:=E⁻¹*ᵥz
   have hz:z=λ i=>∑a,cz a*e a t i:=by
    have:E*ᵥcz=z:=by simp[cz,mulVec_mulVec,mul_nonsing_inv _ hr.isUnit]
    ext i;simpa[E,mulVec,dotProduct,mul_comm]using(jI this i).symm
   rw[bF hg (cb t H),hz,show(λ i=>∑a,cz a*e a t i)=λ i=>∑a∈univ,(cz a•e a t) i from rfl,b6 univ];refine jD λ a _=>?_
   rw[aS,bF hg (cb t H),dH,show(λ i=>∑b,aj g (c t) w (e b t)*e b t i)=λ i=>∑b∈univ,(aj g (c t) w (e b t)•e b t) i from rfl,b6 univ];simp[aS,b4 t H]
  obtain⟨hf,gm,hu,g',e'⟩:=eX hg hn O hx e1 u';let J:Q->ai n:=λ s=>(fderiv Q (λ w=>γ (x,w)) v' u' (ak s)).1
  let DJ:Q->ai n:=λ s l=>(fderiv Q (λ w=>γ (x,w)) v' u' (ak s)).2 l+∑i,∑j,ab g (c s) l i j*r s i*J s j
  let y:Q->ai n:=λ s a=>aj g (c s) (J s) (e a s)
  let z:Q->ai n:=λ s a=>aj g (c s) (DJ s) (e a s)
  refine⟨y,z,?_,?_,?_,λ t H=>?_,λ t H=>?_⟩
  · have hj:J 0=0:=by simpa[J,show ak 0=t0 by ext;simp[ak,t0]]using hf
    ext a;simp[y,hj,aj]
  · have hj:J 0=0:=by simpa[J,show ak 0=t0 by ext;simp[ak,t0]]using hf
    have hC:DJ 0=u':=by
     have hB:ak 0=t0:=by ext;simp[ak,t0]
     ext l;simpa[DJ,J,c,r,hB]using jI gm l
    ext a;simp[z,hC,gc,he_0 a,hm]
  · have hy:c 1=(γ (x,v') t1).1:=by simp[c,aC cl,t1]
    rw[<-hy,<-hu,fr hg (cb 1 cl) (b4 1 cl)]
  · refine fP λ a=>by
     have hd:=bN hg H (cb t H) (V t H).1
      (g' t H) (he_d a t H)
      (dW₁:=λ s l=>DJ s l-∑i,∑j,ab g (c s) l i j*r s i*J s j)
      (dW₂:=λ s l=> -∑p,∑q,ab g (c s) l p q*r s p*e a s q)
     refine hd.congr_deriv ?_
     have h1:(λ l=>DJ t l-(∑i,∑j,ab g (c t) l i j*r t i*J t j)+∑i,∑j,ab g (c t) l i j*r t i*J t j)=DJ t:=by ext l;ring
     have h2:(λ l=>(-∑p,∑q,ab g (c t) l p q*r t p*e a t q)+∑i,∑j,ab g (c t) l i j*r t i*e a t j)=(0:ai n):=by ext l;simp
     change aj g (c t) _ (e a t)+aj g (c t) (J t) _=z t a;rw[h1,h2];simp[z,aj]
  · refine fP λ a=>by
     have hd:=bN hg H (cb t H) (V t H).1
      (e' t H) (he_d a t H)
      (dW₁:=λ s l=> -(∑p,∑q,ab g (c s) l p q*r s p*DJ s q) - ∑p,∑i,∑j,J s p*r s i*r s j*aq g (c s) l p i j)
      (dW₂:=λ s l=> -∑p,∑q,ab g (c s) l p q*r s p*e a s q)
     refine hd.congr_deriv ?_
     have ho:aj g (c t) (DJ t)
      (λ l=>(-∑p,∑q,ab g (c t) l p q*r t p*e a t q)+∑p,∑q,ab g (c t) l p q*r t p*e a t q)=0:=by simp[aj]
     rw[ho,kx];simp only[Pi.neg_apply,mulVec,dotProduct,K]
     have hc:∀l,-(∑p,∑q,ab g (c t) l p q*r t p*DJ t q) -
      (∑p,∑i,∑j,J t p*r t i*r t j*aq g (c t) l p i j)+
      (∑p,∑q,ab g (c t) l p q*r t p*DJ t q)=
      -∑p,∑i,∑j,J t p*r t i*r t j*aq g (c t) l p i j:=λ _=>by ring
     have hF:aj g (c t) (λ l=> -(∑p,∑q,ab g (c t) l p q*r t p*DJ t q)-(∑p,∑i,∑j,J t p*r t i*r t j*aq g (c t) l p i j)+∑p,∑q,ab g (c t) l p q*r t p*DJ t q) (e a t)=aj g (c t) (λ l=> -∑p,∑i,∑j,J t p*r t i*r t j*aq g (c t) l p i j) (e a t):=by congr 1;ext l;exact hc l
     rw[hF]
     have h3:aj g (c t)
       (λ l=> -∑i,∑j,∑k,J t i*r t j*r t k*aq g (c t) l i j k) (e a t)=
       -∑i,∑j,∑k,∑l,J t i*r t j*r t k*e a t l*az g (c t) i j k l:=by
      dsimp only[aj,az];simp only[kI,kH,jy];congr 1;simp only[jv,ju];have swap m l i j k:g (c t) m l*(J t i*r t j*r t k*aq g (c t) m i j k)*e a t l=J t i*r t j*r t k*e a t l*(g (c t) l m*aq g (c t) m i j k):=by rw[hg.symm (cb t H) m l];ring
      simp_rw[swap];rw[a8 (λ m l i=>∑j,∑k,_)];refine sc λ i=>?_
      rw[a8 (λ m l j=>∑k,_)];refine sc λ j=>?_
      rw[a8 (λ m l k=>_)];refine sc λ k=>jt
     rw[h3];congr 1;have f1:=br t H (J t);have ca:=br t H (r t);have f2:∑i,∑j,∑k,∑l,J t i*r t j*r t k*e a t l*az g (c t) i j k l=∑i,∑j,∑k,∑l,(∑b,aj g (c t) (J t) (e b t)*e b t i)*(∑p,aj g (c t) (r t) (e p t)*e p t j)*(∑q,aj g (c t) (r t) (e q t)*e q t k)*e a t l*az g (c t) i j k l:=y3 λ i j k l=>by rw[jI f1 i,jI ca j,jI ca k]
     rw[f2];simp_rw[c2 t H]
     have hb:(∑i,∑j,∑k,∑l,(∑b,y t b*e b t i)*(∑p,vp p*e p t j)*(∑q,vp q*e q t k)*e a t l*az g (c t) i j k l)=∑b,(∑p,∑q,vp p*vp q*(∑i,∑j,∑k,∑l,e b t i*e p t j*e q t k*e a t l*az g (c t) i j k l))*y t b:=by
      have r1 b:(∑p,∑q,vp p*vp q*(∑i,∑j,∑k,∑l,e b t i*e p t j*e q t k*e a t l*az g (c t) i j k l))*y t b=∑i,∑j,∑k,∑l,(y t b*e b t i)*(∑p,vp p*e p t j)*(∑q,vp q*e q t k)*e a t l*az g (c t) i j k l:=by
       calc
        _=∑i,∑j,∑k,∑l,∑p,∑q,(y t b*e b t i)*(vp p*e p t j)*(vp q*e q t k)*e a t l*az g (c t) i j k l:=by
         simp_rw[ju,jv];rw[a8 (λ p q i=>∑j,∑k,∑l,_)];refine sc λ i=>?_
         rw[a8 (λ p q j=>∑k,∑l,_)];refine sc λ j=>?_
         rw[a8 (λ p q k=>∑l,_)];refine sc λ k=>?_
         rw[a8 (λ p q l=>_)];refine y2 λ l p q=>by ring
        _=_:=y3 λ i j k l=>by simp only[jv,ju];rw[jt]
      simp_rw[r1];symm;rw[jt];refine sc λ i=>?_
      rw[jt];refine sc λ j=>?_
      rw[jt];refine sc λ k=>?_
      rw[jt];refine sc λ l=>?_
      simp only[jv]
     rw[hb];refine sc λ b=>jG ( · *y t b)<|z6 λ p q=>jG (vp p*vp q* · ) ?_
     rw[eL hg ft cb (λ s hs=>(V s hs).1) he_d b p q a H,gc,he_0 b,he_0 p,he_0 q,he_0 a,hh]
 obtain⟨c3,dv,ev,ey,fz,ei,el⟩:=d1 cd d3 eN P c0 b' u B
  cc (λ _=>rfl) (λ _=>rfl) λ _ _ _ _=>rfl
 obtain⟨c4,dP,ew,ez,f',ej,em⟩:=d1 d' d4 eS a' e3 e2
  (L*ᵥu) c5 ep (λ p=>h4 v (B p)) (λ a=>h4 u (B a))
  (λ b p q a=>hv (B b) (B p) (B q) (B a))
 let w:Q->y1 n:=λ t=>(c3 t-c4 t,dv t-dP t)
 let c1:ai n→L[Q] ai n:=(toLin' K).toContinuousLinearMap
 let M:Q:=max 1 ‖c1‖
 have hM:0≤M:=li.trans (k9 _ _)
 have hl:∀t∈zJ,ly w (dv t-dP t,-(c1 (c3 t-c4 t))) (zJ) t:=λ t H=>by
  have h1:=(ei t H).fun_sub (ej t H)
  have h2:ly (λ s=>dv s-dP s) (-(c1 (c3 t-c4 t))) (zJ) t:=((el t H).fun_sub (em t H)).congr_deriv (by
   change -(K*ᵥc3 t) - -(K*ᵥc4 t)= -(K*ᵥ(c3 t-c4 t));rw[iM];abel)
  simpa using(h1.hasFDerivWithinAt.prodMk h2.hasFDerivWithinAt).hasDerivWithinAt
 have gb:lA w (zJ):=λ t H=>(hl t H).continuousWithinAt;have hG:w 0=0:=by simp[w,ev,ew,ey,ez]
 have ga:=e5 hM gb λ t H=>by
  let w':Q->y1 n:=λ s=>(dv s-dP s,-(c1 (c3 s-c4 s)))
  have g1:=gb.snd.prodMk (c1.continuous.comp_continuousOn gb.fst).neg
  have hw:∀s∈zE (0:Q) t,‖w' s‖≤M*‖w s‖:=λ s _=>by
   rw[Prod.norm_def,Prod.norm_def];refine max_le ?_ ?_
   · exact(la _ _).trans (le_mul_of_one_le_left (by positivity) (k9 _ _))
   · rw[norm_neg]
     exact(c1.le_opNorm _).trans (mul_le_mul (la _ _) (k9 _ _) (ld _) hM)
  have dp:w t-w 0=∫ s in(0:Q)..t,w' s:=(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le H.1
   (gb.mono (jg H.2))
   (λ s hs=>(hl s ⟨hs.1.le,hs.2.le.trans H.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le H.2)))
   ((g1.mono (jg H.2)).intervalIntegrable_of_Icc H.1)).symm
  rw[hG,kz]at dp;rw[dp];exact((jn H.1).trans (jm H.1 ((g1.norm.mono (jg H.2)).intervalIntegrable_of_Icc H.1) (((gb.norm.mono (jg H.2)).intervalIntegrable_of_Icc H.1).const_mul M) hw)).trans_eq (jk M _)
 have he:=kD.mp (jG Prod.fst (ga 1 cl));rw[f',fz,he]
lemma cq{n}{A R:y4 n}{l h}(D:ag A l)(J:ag R h){o}(v:aA A R o)(a':∀x∈A,ad o h x=l x){c:Q->y1 n}(W:lA c (zJ))(L:∀t∈zJ,(c t).1∈A)(b1:∀t∈zJ,c t=c 0+∫ s in(0:Q)..t,((c s).2,λ m=> -∑i,∑j,ab l (c s).1 m i j*(c s).2 i*(c s).2 j)):let d:Q->y1 n:=λ t=>(o (c t).1,aw o (c t).1*ᵥ(c t).2)
  ∀t∈zJ,d t=d 0+∫ s in(0:Q)..t,((d s).2,λ m=> -∑i,∑j,ab h (d s).1 m i j*(d s).2 i*(d s).2 j):=by
 intro d
 have Y:∀x∈A,∀e i j,pd i (λ y=>aw o y e j) x+∑a,∑b,aw o x a i*aw o x b j*ab h (o x) e a b=∑m,aw o x e m*ab l x m i j:=λ x S e i j=>by
  have B m:ab l x m i j=ab (ad o h) x m i j:=by
   have b4:ad o h=ᶠ[z0 x] l:=g2 (z3 D.isOpen S) a';have c1 p q r:pd p (λ y=>ad o h y q r) x=pd p (λ y=>l y q r) x:=by have c3:(λ y=>ad o h y q r)=ᶠ[z0 x] λ y=>l y q r:=b4.mono λ y hy=>jH hy q r;simp[pd,c3.fderiv_eq]
   simp[ab,au,b4.self_of_nhds,c1]
  simp_rw[B,bx J v S];exact(bq (v.det_ne x S) (λ c=>pd i (λ y=>aw o y c j) x+∑a,∑b,aw o x a i*aw o x b j*ab h (o x) c a b) e).symm
 let G:Q->y1 n:=λ s=>((c s).2,λ m=> -∑i,∑j,ab l (c s).1 m i j*(c s).2 i*(c s).2 j)
 have U:lA G (zJ):=W.snd.prodMk<|ka.mpr λ m=>ContinuousOn.neg<|kd _ λ i _=>kd _ λ j _=>(((D.f5 m i j).continuousOn.comp W.fst L).mul
  ((j8 i).comp_continuousOn W.snd)).mul
  ((j8 j).comp_continuousOn W.snd)
 have O:∀s∈Set.Ioo (0:Q) 1,HasDerivAt c (G s) s:=λ s z=>by
  have c4:s∈zJ:=⟨z.1.le,z.2.le⟩;have K:HasDerivAt (λ τ=>c 0+∫ u in(0:Q)..τ,G u) (G s) s:=by simpa using(jj ((U.mono (jg z.2.le)).intervalIntegrable_of_Icc z.1.le) (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (U.mono Set.Ioo_subset_Icc_self) s z) (U.continuousAt (Icc_mem_nhds z.1 z.2))).const_add (c 0)
  exact K.congr_of_eventuallyEq (g2 (Icc_mem_nhds z.1 z.2) b1)
 let H:Q->y1 n:=λ s=>((d s).2,λ e=> -∑a,∑b,ab h (d s).1 e a b*(d s).2 a*(d s).2 b)
 have M:=(v.smooth.continuousOn.comp W.fst L).prodMk<|ka.mpr λ e=>kd univ λ j _=>((v.f9 e j).continuousOn.comp W.fst L).mul ((j8 j).comp_continuousOn W.snd)
 have br:lA H (zJ):=M.snd.prodMk<|ka.mpr λ e=>ContinuousOn.neg<|kd _ λ a _=>kd _ λ b _=>(((J.f5 e a b).continuousOn.comp M.fst
  λ s z=>v.mapsTo (L s z)).mul
  ((j8 a).comp_continuousOn M.snd)).mul
  ((j8 b).comp_continuousOn M.snd)
 have P:∀s∈Set.Ioo (0:Q) 1,HasDerivAt d (H s) s:=λ s z=>by
  have S:=L s ⟨z.1.le,z.2.le⟩;have V:=O s z
  have b':HasDerivAt (λ τ=>o (c τ).1) (d s).2 s:=by
   have h1:=((v.smooth.contDiffAt (v.isOpen.mem_nhds S)).differentiableAt iN).hasFDerivAt.comp_hasDerivAt s V.fst;refine h1.congr_deriv ?_;ext e;have hv:(G s).1=∑j,(c s).2 j•zQ j:=by ext q;simp[G,single_apply]
   rw[hv];have c2 j:fderiv Q o (c s).1 (zQ j) e=pd j (λ y=>o y e) (c s).1:=(gZ ((cJ e).hasFDerivAt.comp _ ((v.smooth.contDiffAt (v.isOpen.mem_nhds S)).differentiableAt iN).hasFDerivAt).fderiv (zQ j)).symm;simp[d,mulVec,dotProduct,aw,map_sum,map_smul,smul_eq_mul,mul_comm,c2]
  have c0:HasDerivAt (λ τ=>aw o (c τ).1*ᵥ(c τ).2) (H s).2 s:=by
   refine f4 λ e=>by
    have b3:=HasDerivAt.fun_sum λ j (_:j∈univ)=>by
     have hj:HasDerivAt (λ τ=>aw o (c τ).1 e j)
       (∑i,(c s).2 i*pd i (λ y=>aw o y e j) (c s).1) s:=by
      have h1:=(((v.f9 e j).contDiffAt
       (v.isOpen.mem_nhds S)).differentiableAt iN).hasFDerivAt.comp_hasDerivAt s
       V.fst
      refine h1.congr_deriv ?_
      have hv:(G s).1=∑i,(c s).2 i•zQ i:=by ext q;simp[G,single_apply]
      rw[hv];simp[map_sum,map_smul,pd,smul_eq_mul]
     have hv:HasDerivAt (λ τ=>(c τ).2 j)
       (-∑i,∑k,ab l (c s).1 j i k*(c s).2 i*(c s).2 k) s:=by
      exact(cJ j).hasFDerivAt.comp_hasDerivAt s V.snd
     exact hj.mul hv
    refine b3.congr_deriv ?_
    have b2 i j:=eq_sub_of_add_eq (Y _ S e i j);simp only[b2,kr,ks,jx,jw,kI,jy]
    have t1:∑j,(∑i,(c s).2 i*∑m,aw o (c s).1 e m*ab l (c s).1 m i j)*(c s).2 j=∑m,aw o (c s).1 e m*∑i,∑j,ab l (c s).1 m i j*(c s).2 i*(c s).2 j:=by
     simp only[jv,ju];rw[a8 (λ j i m=>_)];refine sc λ m=>?_
     rw[jt];exact z6 λ _ _=>by ring
    have t2:∑j,(∑i,(c s).2 i*∑a,∑b,aw o (c s).1 a i*aw o (c s).1 b j*ab h (o (c s).1) e a b)*(c s).2 j=∑a,∑b,ab h (d s).1 e a b*(d s).2 a*(d s).2 b:=by
     dsimp only[d,mulVec,dotProduct];simp only[jv,ju];rw[a8 (λ j i a=>∑b,(c s).2 i*(aw o (c s).1 a i*aw o (c s).1 b j*ab h (o (c s).1) e a b)*(c s).2 j)];refine sc λ a=>?_
     rw[a8 (λ j i b=>(c s).2 i*(aw o (c s).1 a i*aw o (c s).1 b j*ab h (o (c s).1) e a b)*(c s).2 j)];refine sc λ b=>?_
     exact z6 λ _ _=>by ring
    rw[t1,t2];dsimp only[H];ring
  simpa using(b'.hasFDerivAt.prodMk c0.hasFDerivAt).hasDerivAt
 intro t ht
 have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
  (M.mono (jg ht.2))
  (λ s z=>P s ⟨z.1,z.2.trans_le ht.2⟩)
  ((br.mono (jg ht.2)).intervalIntegrable_of_Icc ht.1)
 exact eq_add_of_sub_eq' K.symm
lemma ag.mono{n}{U V:y4 n}{g}(h:ag U g)(i:lx V)(d:V⊆U):ag V g:=⟨i,h.smooth.mono d,λ x j=>h.posDef x (d j)⟩
def aa(n:ℕ):zS n≃L[Q] ai n:=(EuclideanSpace.equiv (Fin n) Q)
def bh{n}(i:Fin n):zS n:=(aa n).symm (zQ i)
def an{n}{M}[gG M](e:zP M (zS n)):y4 n:=(aa n).symm ⁻¹' e.target
lemma aW{n}{M}[gG M](e:zP M (zS n)):lx (an e):=e.open_target.preimage (aa n).symm.continuous
def ah{n}{M}[gG M](e:zP M (zS n))(x:ai n):M:=e.symm ((aa n).symm x)
def ar{n}{M}[gG M][gH (zS n) M](e:zP M (zS n))(x:ai n):ai n→ₗ[Q] zT n (ah e x):=(zM e.symm ((aa n).symm x)).toLinearMap.comp
 (aa n).symm.toLinearMap
def aH{n}{M}[gG M][gH (zS n) M](e:zP M (zS n))(x:ai n):zT n (ah e x)→ₗ[Q] ai n:=(aa n).toLinearMap.comp (zM e (ah e x)).toLinearMap
lemma aU{n}{M}[gG M][gH (zS n) M][gI n M]{e:zP M (zS n)}(j:e∈atlas (zS n) M){x}(o:x∈an e)(v:ai n):aH e x (ar e x v)=v:=by
 have h:(aa n).symm x∈e.target:=o
 have k:MDifferentiableAt (zK n) (zK n) e (e.symm ((aa n).symm x)):=(gV (gR j)).mdifferentiableOn
  iN _ (e.map_target h)|>.mdifferentiableAt
  (e.open_source.mem_nhds (e.map_target h))
 have l:MDifferentiableAt (zK n) (zK n) e.symm ((aa n).symm x):=(gU (gR j)).mdifferentiableOn iN _ h|>.mdifferentiableAt (e.open_target.mem_nhds h);have d:=jL (I:=zK n) (I':=zK n) (I'':=zK n) ((aa n).symm x) k l;have i:(e∘e.symm)=ᶠ[z0 ((aa n).symm x)] id:=g2 (e.open_target.mem_nhds h) λ y r=>e.right_inv r;rw[i.mfderiv_eq,jN]at d;have:=gZ d.symm ((aa n).symm v);change aa n (zM e (e.symm ((aa n).symm x)) (zM e.symm ((aa n).symm x) ((aa n).symm v)))=v;rw[show zM e (e.symm ((aa n).symm x)) (zM e.symm ((aa n).symm x) ((aa n).symm v))=(aa n).symm v from this];exact(aa n).apply_symm_apply v
lemma aV{n}{M}[gG M][gH (zS n) M][gI n M]{e:zP M (zS n)}(r:e∈atlas (zS n) M){x}(A:x∈an e)(w:zT n (ah e x)):ar e x (aH e x w)=w:=by
 have h:(aa n).symm x∈e.target:=A;have i:ah e x∈e.source:=e.map_target h;have o:MDifferentiableAt (zK n) (zK n) e.symm ((aa n).symm x):=(gU (gR r)).mdifferentiableOn iN _ h|>.mdifferentiableAt (e.open_target.mem_nhds h);have z:MDifferentiableAt (zK n) (zK n) e (ah e x):=(gV (gR r)).mdifferentiableOn iN _ i|>.mdifferentiableAt (e.open_source.mem_nhds i);have j:MDifferentiableAt (zK n) (zK n) e.symm (e (ah e x)):=by rwa[show e (ah e x)=(aa n).symm x from e.right_inv h]
 have d:=jL (I:=zK n) (I':=zK n) (I'':=zK n) (ah e x) j z;have k:(e.symm∘e)=ᶠ[z0 (ah e x)] id:=g2 (e.open_source.mem_nhds i) λ y B=>e.left_inv B;rw[k.mfderiv_eq,jN]at d;have l:e (ah e x)=(aa n).symm x:=e.right_inv h
 have v:zM e.symm (e (ah e x))
  (zM e (ah e x) w)=w:=gZ d.symm w
 rw[l]at v;have o:(aa n).symm (aa n (zM e (ah e x) w))=zM e (ah e x) w:=(aa n).symm_apply_apply _
 change zM e.symm ((aa n).symm x)
  ((aa n).symm (aa n (zM e (ah e x) w)))=w
 rwa[o]
def ac{n}{M}[gG M][gH (zS n) M](g:zR n M)(e:zP M (zS n))(x:ai n):aL n:=λ i j=>g.inner (ah e x) (ar e x (zQ i)) (ar e x (zQ j))
lemma a3{n}{M}[gG M][gH (zS n) M](g:zR n M)(e:zP M (zS n))(x:ai n)(u v:ai n):aj (ac g e) x u v=g.inner (ah e x) (ar e x u) (ar e x v):=by
 have d:u=∑i,u i•zQ i:=by ext r;simp[single_apply]
 have h:v=∑j,v j•zQ j:=by ext r;simp[single_apply]
 conv_rhs=>rw[d,h]
 simp only[lu,lq,LinearMap.sum_apply,LinearMap.smul_apply,kk,aj,ac];rw[jt];refine sc λ i=>?_
 rw[ju];exact sc λ j=>by ring
lemma al{n}{M}[gG M][gH (zS n) M][gI n M](g:zR n M){e:zP M (zS n)}(k:e∈atlas (zS n) M):ag (an e) (ac g e)where
 isOpen:=aW e
 smooth:=jT.mpr λ i=>jT.mpr λ j=>(g.smooth e k (bh i) (bh j)).comp (aa n).symm.contDiff.contDiffOn
  λ _ h=>h
 posDef x h:=iv.mpr
  ⟨by
   ext i j;exact g.symm _ _ _,λ{v} hv=>by
   have d:dotProduct v (ac g e x*ᵥv)=aj (ac g e) x v v:=by simp only[dotProduct,mulVec,aj,ju];exact z6 λ _ _=>by ring
   simp only[star_trivial];rw[d,a3 g e x];exact g.pos _ _ (λ l=>hv (by simpa[aU k h]using jG (aH e x) l))⟩
lemma a0{n}{A}[gG A][gH (zS n) A][gI n A]{D}[gG D][gH (zS n) D][gI n D](P:zR n A)(H:zR n D){O:Set A}(hO:lx O){f:A->D}(hf:zO n f O){c:A->Q}(hc:∀p∈O,0<c p)(b3:∀p∈O,∀u v:zT n p,H.inner (f p) (zM f p u) (zM f p v)=c p*P.inner p u v){d:zP A (zS n)}(J:d∈atlas (zS n) A){l:zP D (zS n)}(K:l∈atlas (zS n) D):let U:y4 n:={x∈an d | ah d x∈O∧f (ah d x)∈l.source}
  let o:y6 n:=λ x=>aa n (l (f (ah d x)))
  aA U (an l) o∧
  (∀x∈U,∀v:ai n,zM f (ah d x) (ar d x v)=ar l (o x) (aw o x*ᵥv))∧
  (∀x∈U,ad o (ac H l) x=c (ah d x)•ac P d x):=by
 intro U o
 have M:lx U:=by
  have cb:=d.continuousOn_symm.comp (aa n).symm.continuous.continuousOn λ _ B=>B;have cz:lx {x∈an d | ah d x∈O}:=z7 cb (aW d) hO;have dp:lA (λ x=>f (ah d x)) {x∈an d | ah d x∈O}:=hf.continuousOn.comp (cb.mono λ _ B=>B.1) λ _ B=>B.2;have c':=z7 dp cz l.open_source
  convert c' using 1;ext x;exact⟨λ h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,λ h=>⟨h.1.1,h.1.2,h.2⟩⟩
 have V:Set.MapsTo o U (an l):=λ x B=>by change(aa n).symm (aa n (l (f (ah d x))))∈l.target;rw[h8];exact l.map_source B.2.2
 have S:zD o U:=by intro z R;have d1:zA d.symm ((aa n).symm z):=gS (gR J) R.1;have d2:zA f (ah d z):=hf.contMDiffAt (hO.mem_nhds R.2.1);have d3:zA l (f (ah d z)):=gT (gR K) R.2.2;have br:zA (f∘d.symm) ((aa n).symm z):=jb ((aa n).symm z) d2 d1;have dv:zA (l∘(f∘d.symm)) ((aa n).symm z):=jb ((aa n).symm z) d3 br;have dq:zG (λ y:zS n=>l (f (d.symm y))) ((aa n).symm z):=gW.mp dv;exact((aa n).contDiff.contDiffAt.comp z (dq.comp z (aa n).symm.contDiff.contDiffAt)).contDiffWithinAt
 have b2:∀x∈U,∀v:ai n,zM f (ah d x) (ar d x v)=ar l (o x) (aw o x*ᵥv):=λ x B v=>by
  have b1:ah l (o x)=f (ah d x):=by simp only[ah,o,h8];exact l.left_inv B.2.2
  have cc:MDifferentiableAt (zK n) (zK n) d.symm ((aa n).symm x):=(gU (gR J)).mdifferentiableOn iN _ B.1|>.mdifferentiableAt (d.open_target.mem_nhds B.1);have cd:MDifferentiableAt (zK n) (zK n) f (ah d x):=(hf.contMDiffAt (hO.mem_nhds B.2.1)).mdifferentiableAt (by simp);have dP:MDifferentiableAt (zK n) (zK n) l (f (ah d x)):=(gV (gR K)).mdifferentiableOn iN _ B.2.2|>.mdifferentiableAt (l.open_source.mem_nhds B.2.2)
  have a':fderiv Q o x v=aa n (zM l (f (ah d x))
    (zM f (ah d x) (ar d x v))):=by
   let ψ:zS n->zS n:=λ y=>l (f (d.symm y))
   have ca:zI ψ ((aa n).symm x):=by have br:=jb ((aa n).symm x) (hf.contMDiffAt (hO.mem_nhds B.2.1)) (gS (gR J) B.1);have h3:zA l ((f∘d.symm) ((aa n).symm x)):=gT (gR K) B.2.2;exact(gW.mp (jb ((aa n).symm x) h3 br)).differentiableAt iN
   have b4:fderiv Q ψ ((aa n).symm x)=zM ψ ((aa n).symm x):=jM.symm
   have c5:lz o ((aa n:zS n→L[Q] ai n).comp
     ((fderiv Q ψ ((aa n).symm x)).comp ((aa n).symm:ai n→L[Q] zS n))) x:=
    (aa n).hasFDerivAt.comp x (ca.hasFDerivAt.comp x (aa n).symm.hasFDerivAt)
   rw[c5.fderiv,ib,ib,b4];have hc:=jL ((aa n).symm x) dP (MDifferentiableAt.comp ((aa n).symm x) cd cc);have d4:=jL ((aa n).symm x) cd cc;change aa n (zM (l∘f∘d.symm) ((aa n).symm x) _)=_;exact jG (aa n) ((gZ hc _).trans (jG _ (gZ d4 _)))
  have c2:aw o x*ᵥv=fderiv Q o x v:=by
   conv_rhs=>rw[show v=∑j,v j•zQ j by ext r;simp[single_apply]]
   have c3 a j:pd j (λ y=>o y a) x=fderiv Q o x (zQ j) a:=by have c1:=(S.contDiffAt (M.mem_nhds B)).differentiableAt iN;exact gZ ((jQ a (o x)).comp x c1.hasFDerivAt).fderiv (zQ j)
   ext a;simp[mulVec,dotProduct,aw,c3,map_sum,map_smul,smul_eq_mul,mul_comm]
  rw[c2,a'];have Y:=aV K (V B);dsimp only[aH]at Y;have:∀(q:D) (hq:ah l (o x)=q) (w:zT n q),ar l (o x) (aa n (zM l q w))=w:=by rintro _ rfl w;exact Y w
  exact(this _ b1 _).symm
 have W x (B:x∈U):ad o (ac H l) x=c (ah d x)•ac P d x:=by
  ext i j;have h1:=b3 (ah d x) B.2.1 (ar d x (zQ i)) (ar d x (zQ j));rw[b2 x B,b2 x B]at h1;have b1:ah l (o x)=f (ah d x):=by simp only[ah,o,h8];exact l.left_inv B.2.2
  have h2:=a3 H l (o x) (aw o x*ᵥsingle i 1) (aw o x*ᵥsingle j 1);have b' k a:(aw o x*ᵥsingle k 1) a=aw o x a k:=by simp[mulVec,dotProduct,single_apply]
  have h3:aj (ac H l) (o x)
    (aw o x*ᵥsingle i 1) (aw o x*ᵥsingle j 1)=
    ad o (ac H l) x i j:=by
   simp only[aj,ad,b'];exact z6 λ _ _=>by ring
  rw[<-h3,h2];change H.inner (ah l (o x)) _ _=c (ah d x)*ac P d x i j;rw[b1];exact h1
 have c0:∀x∈U,(aw o x).det≠0:=λ x B h0=>by have hp:=W x B;rw[aA.gg]at hp;have hd:=jG Matrix.det hp;rw[iR,h0,kw,det_smul]at hd;have c4:=kW (pow_pos (hc _ B.2.1) n) ((al P J).det_pos B.1);simp only[l4]at hd;exact c4.ne' hd.symm
 exact⟨⟨M,V,S,c0⟩,b2,W⟩
lemma ch{n}(W:1≤n){M}[gG M][gH (zS n) M][gI n M](g:zR n M)(f:M≃ₘ^∞⟮zK n,zK n⟯M){c:M->Q}(S:∀p,0<c p)(z:∀(p:M) (u v:zT n p),g.inner (f p) (zM f p u) (zM f p v)=c p*g.inner p u v){e:zP M (zS n)}(L:e∈atlas (zS n) M):zD (λ x=>c (ah e x)) (an e):=λ d r=>by
 let h:Fin n:=⟨0,W⟩
 let k:=chartAt (zS n) (f (ah e d))
 have o:k∈atlas (zS n) M:=jK _ _
 obtain⟨hd,-,hpull⟩:=a0 g g lv f.contMDiff.contMDiffOn
  (λ p _=>S p) (λ p _=>z p) L o
 let U:y4 n:={x∈an e | ah e x∈zU∧f (ah e x)∈k.source}
 have i:d∈U:=⟨r,trivial,jJ _ _⟩;have D:=al g L;have J:=al g o;have K:=(J.gs hd).f8 h h
 have j x (H:x∈U):0<ac g e x h h:=by
  have:=bR D H.1 (u:=single h 1)
   (λ P=>by have R:=jI P h;simp at R)
  simpa[aj,single_apply]using this
 have l:zG (λ x=>(ac g e x h h)⁻¹) d:=by
  have O:=j d i;have V:zG (λ t:Q=>exp (-log t)) (ac g e d h h):=contDiff_exp.contDiffAt.comp _ (contDiffAt_log.mpr O.ne').neg
  have B:(λ t:Q=>exp (-log t))=ᶠ[z0 (ac g e d h h)]
    Inv.inv:=by
   filter_upwards[lt_mem_nhds O]with t ht;rw[exp_neg,exp_log ht]
  exact(V.congr_of_eventuallyEq B.symm).comp d (D.gf r h h)
 have A:=((z5 K (z3 hd.isOpen i))).mul l
 have B:(λ x=>ad (λ y=>aa n (k (f (ah e y))))
    (ac g k) x h h*(ac g e x h h)⁻¹)=ᶠ[z0 d]
   (λ x=>c (ah e x)):=by
  filter_upwards[z3 hd.isOpen i]with x H;have:=jH (hpull x H) h h;simp only[iB,kk]at this;rw[this,mul_inv_cancel_right₀ (j x H).ne']
 exact(A.congr_of_eventuallyEq B.symm).contDiffWithinAt
def aY{n}{M}[gG M][gH (zS n) M](g:zR n M):Prop:=∀e∈atlas (zS n) M,∀x∈an e,∀p l i j k,be (ac g e) x p l i j k=0
def bb{n}{d}[gG d][gH (zS n) d]{h}[gG h][gH (zS n) h](j:zP d (zS n))(o:zP h (zS n))(k:d)(l:h)(L:zT n k→ₗ[Q] zT n l):aL n:=λ a i=>aa n (zM o l (L (zM j.symm (j k) (bh i)))) a
def a1{n}{h}[gG h][gH (zS n) h]{o}[gG o][gH (zS n) o](H:zR n h)(J:zR n o)(r:h)(z:o)(L:zT n r→ₗ[Q] zT n z):Prop:=(∀u v,J.inner z (L u) (L v)=H.inner r u v)∧(∀B∈atlas (zS n) h,r∈B.source->∀D∈atlas (zS n) o,z∈D.source->∀a b c d:ai n,let A:=bb B D r z L
 (∑i,∑j,∑k,∑l,(A*ᵥa) i*(A*ᵥb) j*(A*ᵥc) k*(A*ᵥd) l*az (ac J D) (aa n (D z)) i j k l)=
 ∑i,∑j,∑k,∑l,a i*b j*c k*d l*az (ac H B) (aa n (B r)) i j k l)
lemma dO{n}{M}[gG M][gH (zS n) M][gI n M](g:zR n M){p}{o A:zP M (zS n)}(c2:o∈atlas (zS n) M)(br:p∈o.source)(b':A∈atlas (zS n) M)(c3:p∈A.source):∃J:aL n,J.det≠0∧(∀w:zT n p,aa n (zM A p w)=J*ᵥaa n (zM o p w))∧(∀v:ai n,zM o.symm (o p) ((aa n).symm v)=zM A.symm (A p) ((aa n).symm (J*ᵥv)))∧(∀a b c d:ai n,(∑i,∑j,∑k,∑l,a i*b j*c k*d l*az (ac g o) (aa n (o p)) i j k l)=∑i,∑j,∑k,∑l,(J*ᵥa) i*(J*ᵥb) j*(J*ᵥc) k*(J*ᵥd) l*az (ac g A) (aa n (A p)) i j k l):=by
 obtain⟨hd,b2,V⟩:=a0 g g lv
  (f:=id) gY.contMDiffOn (c:=λ _=>1) (λ _ _=>lh)
  (λ q _ u v=>by simp) c2 b'
 let B:=aa n (o p)
 have K:B∈{x∈an o | ah o x∈zU∧id (ah o x)∈A.source}:=⟨by
   change(aa n).symm (aa n (o p))∈o.target
   rw[h8];exact o.map_source br,
  trivial,by simp[ah,B,o.left_inv br,c3]⟩
 let D:y6 n:=λ x=>aa n (A (ah o x))
 have H:D B=aa n (A p):=by simp[D,ah,B,o.left_inv br]
 let J:=aw D B
 refine⟨J,⟨hd.det_ne B K,λ w=>?_,λ v=>?_,λ a b c d=>?_⟩⟩
 · have c0:ah o B=p:=by simp[ah,B,o.left_inv br]
   have c1:ah A (D B)=p:=by simp[ah,H,A.left_inv c3]
   have h1:=b2 B K (aa n (zM o p w));simp only[jN,ContinuousLinearMap.coe_id',id_eq]at h1;have L:=K.1;have O:=hd.mapsTo K
   have hr:∀(q:M) (hq:ah o B=q) (u:zT n q),zM o.symm (o q)
     ((aa n).symm (aa n (zM o q u)))=u:=by
    rintro _ rfl u;have h:=aV c2 L u
    change zM o.symm ((aa n).symm B)
     ((aa n).symm (aa n (zM o (ah o B) u)))=u at h
    rwa[show(aa n).symm B=o (ah o B)from(o.right_inv L).symm]at h
   have hl:∀(q:M) (hq:ah A (D B)=q) (v:ai n),aa n (zM A q
     (zM A.symm (A q) ((aa n).symm v)))=v:=by
    rintro _ rfl v;have h:=aU b' O v;change aa n (zM A (ah A (D B)) (zM A.symm ((aa n).symm (D B)) ((aa n).symm v)))=v at h;rwa[show(aa n).symm (D B)=A (ah A (D B))from(A.right_inv O).symm]at h
   have c5:w=zM A.symm (A p) ((aa n).symm (J*ᵥ
     aa n (zM o p w))):=by
    have ht:=b2 B K (aa n (zM o p w));simp only[jN,ContinuousLinearMap.coe_id',id_eq,ar]at ht;have W:(aa n).symm B=o p:=h8 _ _;have Y:(aa n).symm (D B)=A p:=by rw[H];simp
    change zM o.symm ((aa n).symm B) _=zM A.symm ((aa n).symm (D B)) _ at ht;have cc:=hr p c0 w;rw[W,Y]at ht;exact cc.symm.trans ht
   conv_lhs=>rw[c5]
   exact hl p c1 _
 · have ht:=b2 B K v
   simp only[jN,ContinuousLinearMap.coe_id',id_eq,ar]at ht;have W:(aa n).symm B=o p:=by simp[B]
   have Y:(aa n).symm (D B)=A p:=by simp[H]
   change zM o.symm ((aa n).symm B) _=zM A.symm ((aa n).symm (D B)) _ at ht;rwa[W,Y]at ht
 ·
  have ca:ad D (ac g A)=ᶠ[z0 B] ac g o:=g2 (z3 hd.isOpen K) λ y hy=>by simpa using V y hy
  have b1 i j k l:az (ac g o) B i j k l=az (ad D (ac g A)) B i j k l:=by
   have b3:ab (ad D (ac g A))=ᶠ[z0 B]
     ab (ac g o):=by
    filter_upwards[z3 hd.isOpen K]with y hy;ext m q r;have c4:ad D (ac g A)=ᶠ[z0 y] ac g o:=g2 (z3 hd.isOpen hy) λ z hz=>by simpa using V z hz
    have a' s u v:pd s (λ z=>ad D (ac g A) z u v) y=pd s (λ z=>ac g o z u v) y:=by simp[pd,fderiv_eq (c4.mono λ _ h=>congr_fun₂ h u v)]
    simp[ab,au,c4.self_of_nhds,a']
   have cb m:aq (ac g o) B m i j k=aq (ad D (ac g A)) B m i j k:=by
    have a' s q r:pd s (λ z=>ab (ad D (ac g A)) z m q r)
      B=pd s (λ z=>ab (ac g o) z m q r) B:=by
     simp[pd,fderiv_eq (b3.mono λ _ h=>congr_fun (congr_fun (congr_fun h m) q) r)]
    simp[aq,b3.self_of_nhds,a']
   simp[az,ca.self_of_nhds,cb]
  have b4 i j k l:a i*b j*c k*d l*az (ac g o) (aa n (o p)) i j k l=a i*b j*c k*d l*∑P,∑R,∑S,∑U,J P i*J R j*J S k*J U l*az (ac g A) (D B) P R S U:=by congr 1;exact(b1 i j k l).trans (dY (al g b') hd K i j k l)
  simp only[b4];rw[H];simp only[mulVec,dotProduct]
  have mv i j k l:(∑P,J i P*a P)*(∑R,J j R*b R)*(∑S,J k S*c S)*(∑U,J l U*d U)*az (ac g A) (aa n (A p)) i j k l=∑P,∑R,∑S,∑U,a P*b R*c S*d U*(J i P*J j R*J k S*J l U*az (ac g A) (aa n (A p)) i j k l):=by
   trans (∑P,∑R,∑S,∑U,(J i P*a P)*(J j R*b R)*(J k S*c S)*(J l U*d U)*az (ac g A) (aa n (A p)) i j k l)
   · rw[fl]
   · exact y3 λ _ _ _ _=>by ring
  simp_rw[mv];have p4:∀(F:Fin n->y9 n),(∑i,∑j,∑k,∑l,∑P,F i j k l P)=∑P,∑i,∑j,∑k,∑l,F i j k l P:=bI;rw[p4];refine sc λ P=>?_
  rw[p4];refine sc λ R=>?_
  rw[p4];refine sc λ S=>?_
  rw[p4];refine sc λ U=>?_
  simp_rw[ju]
lemma cp{n}{M}[gG M][gH (zS n) M][gI n M]{O}[gG O][gH (zS n) O][gI n O](R:zR n M)(P:zR n O){o}{h}{L:zT n o→ₗ[Q] zT n h}(c0:∀u v,P.inner h (L u) (L v)=R.inner o u v){z:zP M (zS n)}(a':z∈atlas (zS n) M)(b2:o∈z.source){D:zP O (zS n)}(b1:D∈atlas (zS n) O)(b3:h∈D.source)(b':∀a b c d:ai n,let A:=bb z D o h L;(∑i,∑j,∑k,∑l,(A*ᵥa) i*(A*ᵥb) j*(A*ᵥc) k*(A*ᵥd) l*az (ac P D) (aa n (D h)) i j k l)=∑i,∑j,∑k,∑l,a i*b j*c k*d l*az (ac R z) (aa n (z o)) i j k l):a1 R P o h L:=by
 refine⟨c0,λ H S V B U W a b c d=>?_⟩
 obtain⟨J,-,-,hJ₁_symm,hJ₁_R⟩:=dO R S V a' b2;obtain⟨K,-,hJ₂_fwd,-,hJ₂_R⟩:=dO P b1 b3 U W
 have br:bb H B o h L=K*bb z D o h L*J:=by
  ext r i;have h1:zM H.symm (H o) (bh i)=zM z.symm (z o) ((aa n).symm (J*ᵥsingle i 1)):=hJ₁_symm (zQ i);have b4:(aa n).symm (J*ᵥsingle i 1)=∑s,J s i•bh s:=by apply(aa n).injective;ext k;simp[map_sum,map_smul,bh,single_apply]
  change aa n (zM B h (L (zM H.symm (H o) (bh i)))) _=_;have c1(F:zS n→ₗ[Q] ai n) (c:ai n) (v:Fin n->zS n):F (∑s,c s•v s) r=∑s,c s*F (v s) r:=by rw[lu,h6];exact sc λ s=>by rw[lq,iV,kk]
  let F:zS n→ₗ[Q] ai n:=(aa n).toLinearMap.comp ((zM B h).toLinearMap.comp (L.comp (zM z.symm (z o)).toLinearMap))
  rw[h1,b4];change F (∑s,J s i•bh s) r=_;rw[c1];have hF s:F (bh s) r=∑u,K r u*bb z D o h L u s:=by change aa n (zM B h _) r=_;rw[hJ₂_fwd];rfl
  calc
   ∑s,J s i*F (bh s) r
    =∑u,∑s,K r u*bb z D o h L u s*J s i:=by simp_rw[hF,ju];rw[jt];exact z6 λ _ _=>by ring
   _=(K*bb z D o h L*J) r i:=by simp only[iC,jv];rw[jt]
 have Y v:bb H B o h L*ᵥv=K*ᵥ(bb z D o h L*ᵥ(J*ᵥv)):=by rw[br,iJ,iJ]
 have h4:(∑i,∑j,∑k,∑l,(bb H B o h L*ᵥa) i*(bb H B o h L*ᵥb) j*(bb H B o h L*ᵥc) k*(bb H B o h L*ᵥd) l*az (ac P B) (aa n (B h)) i j k l)=∑i,∑j,∑k,∑l,(K*ᵥ(bb z D o h L*ᵥ(J*ᵥa))) i*(K*ᵥ(bb z D o h L*ᵥ(J*ᵥb))) j*(K*ᵥ(bb z D o h L*ᵥ(J*ᵥc))) k*(K*ᵥ(bb z D o h L*ᵥ(J*ᵥd))) l*az (ac P B) (aa n (B h)) i j k l:=by rw[Y a,Y b,Y c,Y d]
 exact h4.trans ((hJ₂_R _ _ _ _).symm.trans ((b' _ _ _ _).trans (hJ₁_R a b c d).symm))
lemma c9{n}{H}[gG H][gH (zS n) H][gI n H]{D}[gG D][gH (zS n) D][gI n D]{J}[gG J][gH (zS n) J][gI n J]{Y:zR n H}{gb:zR n D}{gc:zR n J}{a}{b}{c}{j:zT n a→ₗ[Q] zT n b}{h:zT n b→ₗ[Q] zT n c}(K:a1 Y gb a b j)(h2:a1 gb gc b c h):a1 Y gc a c (h.comp j):=by
 refine⟨λ u v=>(h2.1 _ _).trans (K.1 u v),λ A L R B M S u1 u2 u3 u4=>?_⟩
 let d:=chartAt (zS n) b
 have o:d∈atlas (zS n) D:=jK _ _;have l:b∈d.source:=jJ _ _;have W:aa n (d b)∈an d:=by change(aa n).symm (aa n (d b))∈d.target;rw[h8];exact d.map_source l
 have P z:bb A B a c (h.comp j)*ᵥz=bb d B b c h*ᵥ(bb A d a b j*ᵥz):=by
  suffices hm:bb A B a c (h.comp j)=bb d B b c h*bb A d a b j by
   rw[hm,iJ]
  ext r i;let w:=j (zM A.symm (A a) (bh i))
  have hw:w=∑s,aa n (zM d b w) s•zM d.symm (d b) (bh s):=by
   have K:zM d.symm (d b)
     ((aa n).symm (aa n (zM d b w)))=w:=by
    have U:ah d (aa n (d b))=b:=by simp[ah,d.left_inv l]
    have:∀(q:D) (hq:ah d (aa n (d b))=q) (u:zS n),zM d.symm (d b)
      ((aa n).symm (aa n (zM d q u)))=u:=by
     rintro _ rfl u;have hh:=aV o W u
     change zM d.symm ((aa n).symm (aa n (d b)))
      ((aa n).symm (aa n (zM d _ u)))=u at hh
     rwa[h8]at hh
    exact this b U w
   have O:(aa n).symm (aa n (zM d b w))=∑s,aa n (zM d b w) s•bh s:=(aa n).injective (by ext k;simp[map_sum,map_smul,bh,single_apply]);have V:=(_root_.map_sum (zM d.symm (d b)).toLinearMap (λ s=>aa n (zM d b w) s•bh s) univ).trans (sc λ s=>(zM d.symm (d b)).toLinearMap.map_smul _ _);exact K.symm.trans ((jG (zM d.symm (d b)) O).trans V)
  change aa n (zM B c (h w)) r=_
  conv_lhs=>rw[hw]
  let F:zS n→ₗ[Q] ai n:=(aa n).toLinearMap.comp ((zM B c).toLinearMap.comp h)
  change F (∑s,_•_) r=_;rw[lu,h6,iC];refine sc λ s=>?_
  have hs:=F.map_smul (aa n (zM d b w) s) (zM d.symm (d b) (bh s));exact(jI hs r).trans (by dsimp only[Pi.smul_apply,smul_eq_mul];rw[ko];rfl)
 simp only[P];exact(h2.2 d o l B M S _ _ _ _).trans (K.2 A L R d o l _ _ _ _)
lemma bB{n}{M}[gG M][gH (zS n) M][gI n M]{P}[gG P][gH (zS n) P][gI n P](H:zR n M)(D:zR n P){O:Set M}(hO:lx O){f:M->P}(hf:zO n f O)(br:∀p∈O,∀u v,D.inner (f p) (zM f p u) (zM f p v)=H.inner p u v){p}(hp:p∈O):a1 H D p (f p) (zM f p).toLinearMap:=by
 let A:=chartAt (zS n) p
 let B:=chartAt (zS n) (f p)
 have Y:A∈atlas (zS n) M:=jK _ _;have R:B∈atlas (zS n) P:=jK _ _;have K:p∈A.source:=jJ _ _;have V:f p∈B.source:=jJ _ _
 obtain⟨hd,c3,a'⟩:=a0 H D hO hf (c:=λ _=>1)
  (λ _ _=>lh) (λ q hq u v=>by simpa using br q hq u v) Y R
 let o:=aa n (A p)
 have L:o∈{x∈an A | ah A x∈O∧f (ah A x)∈B.source}:=⟨by
   change(aa n).symm (aa n (A p))∈A.target
   rw[h8];exact A.map_source K,
  by simpa[ah,o,A.left_inv K]using hp,
  by simpa[ah,o,A.left_inv K]using V⟩
 let J:y6 n:=λ x=>aa n (B (f (ah A x)))
 have S:J o=aa n (B (f p)):=by simp[J,ah,o,A.left_inv K]
 have hA:bb A B p (f p) (zM f p).toLinearMap=aw J o:=by
  ext a i;have ht:=c3 o L (zQ i);have c0:ah A o=p:=by simp[ah,o,A.left_inv K]
  have c1:ah B (J o)=f p:=by simp[ah,S,B.left_inv V]
  have hl:=aU R (hd.mapsTo L) (aw J o*ᵥsingle i 1);have b':(aw J o*ᵥsingle i 1) a=aw J o a i:=by simp[mulVec,dotProduct,single_apply]
  rw[<-b',<-hl,<-ht]
  have:∀(U:M) (b1:ah A o=U) (W:P) (b2:ah B (J o)=W)
    (cd:f U=W),
    aa n (zM B W (zM f U (zM A.symm (A U) (bh i))))=
    aH B (J o) (zM f (ah A o)
     (ar A o (zQ i))):=by
   intro U b1 W b2 _;subst b1;subst b2;have cc:A (ah A o)=(aa n).symm o:=A.right_inv L.1;change aa n (zM B (ah B (J o)) (zM f (ah A o) (zM A.symm (A (ah A o)) (bh i))))=aa n (zM B (ah B (J o)) (zM f (ah A o) (zM A.symm ((aa n).symm o) (bh i))));rw[cc]
  exact jI (this p c0 (f p) c1 rfl) a
 refine cp H D (br p hp) Y K R V λ a b c d=>?_
 dsimp only;rw[hA]
 have ca i j k l:az (ac H A) o i j k l=az (ad J (ac D B)) o i j k l:=by
  have b4:ab (ad J (ac D B))=ᶠ[z0 o]
    ab (ac H A):=by
   filter_upwards[z3 hd.isOpen L]with y hy;ext m q r;have c4:ad J (ac D B)=ᶠ[z0 y] ac H A:=g2 (z3 hd.isOpen hy) λ z hz=>by simpa using a' z hz
   have b3 s u v:pd s (λ z=>ad J (ac D B) z u v) y=pd s (λ z=>ac H A z u v) y:=by simp[pd,fderiv_eq (c4.mono λ _ h=>congr_fun₂ h u v)]
   simp[ab,au,c4.self_of_nhds,b3]
  have cb m:aq (ac H A) o m i j k=aq (ad J (ac D B)) o m i j k:=by
   have b3 s q r:pd s (λ z=>ab (ad J (ac D B)) z m q r)
     o=pd s (λ z=>ab (ac H A) z m q r) o:=by
    simp[pd,fderiv_eq (b4.mono λ _ h=>congr_fun (congr_fun (congr_fun h m) q) r)]
   simp[aq,b4.self_of_nhds,b3]
  have c5:ad J (ac D B) o=ac H A o:=by simpa using a' o L
  simp[az,c5,cb]
 have c2 i j k l:a i*b j*c k*d l*az (ac H A) (aa n (A p)) i j k l=a i*b j*c k*d l*∑p',∑q',∑r',∑s',aw J o p' i*aw J o q' j*aw J o r' k*aw J o s' l*az (ac D B) (aa n (B (f p))) p' q' r' s':=by change a i*b j*c k*d l*az (ac H A) o i j k l=_;congr 1;refine(ca i j k l).trans ((dY (al D R) hd L i j k l).trans ?_);exact y3 λ _ _ _ _=>by rw[show(aa n (B (f (ah A o))))=aa n (B (f p))from S]
 simp only[c2,mulVec,dotProduct]
 have mv i j k l:(∑p',aw J o i p'*a p')*(∑q',aw J o j q'*b q')*(∑r',aw J o k r'*c r')*(∑s',aw J o l s'*d s')*az (ac D B) (aa n (B (f p))) i j k l=∑p',∑q',∑r',∑s',a p'*b q'*c r'*d s'*(aw J o i p'*aw J o j q'*aw J o k r'*aw J o l s'*az (ac D B) (aa n (B (f p))) i j k l):=by
  trans (∑p',∑q',∑r',∑s',(aw J o i p'*a p')*(aw J o j q'*b q')*(aw J o k r'*c r')*(aw J o l s'*d s')*az (ac D B) (aa n (B (f p))) i j k l)
  · rw[fl]
  · exact y3 λ _ _ _ _=>by ring
 simp_rw[mv];rw[bI];refine sc λ _=>?_
 rw[bI];refine sc λ _=>?_
 rw[bI];refine sc λ _=>?_
 rw[bI];refine sc λ _=>?_
 simp only[ju]
lemma fG{n}{d}[gG d][gH (zS n) d][gI n d](k:zR n d)(h:d≃ₘ^∞⟮zK n,zK n⟯d)(z:lJ k k h):lJ k k h.symm:=by
 intro p u v;have D:=z (h.symm p) (zM h.symm p u) (zM h.symm p v)
 have A:=gZ (jL p
  (h.contMDiff.mdifferentiable iN (h.symm p))
  (h.symm.contMDiff.mdifferentiable iN p))
 have B:h∘h.symm=id:=funext h.apply_symm_apply;have r:∀(q:d) (H:q=p) (i j:zS n),i=u->j=v->k.inner q i j=k.inner p u v:=by rintro _ rfl _ _ rfl rfl;rfl
 have l:(zM h (h.symm p) (zM h.symm p u):zS n)=u:=by have:=(A u).symm;rwa[B,jN,ie]at this
 have o:(zM h (h.symm p) (zM h.symm p v):zS n)=v:=by have:=(A v).symm;rwa[B,jN,ie]at this
 exact D.symm.trans (r _ (h.apply_symm_apply p) _ _ l o)
lemma er{n}{c4}[gG c4][gH (zS n) c4][gI n c4]{e1}[gG e1][gH (zS n) e1][gI n e1](W:zR n c4)(R:zR n e1)(hx:aY W)(hA:aY R)(hC:lI W)(hD:lI R)(cc:c4)(O:e1):∃B:c4->Set c4,(∀x,lx (B x)∧x∈B x∧IsPreconnected (B x))∧(∀x q c5 (L:zT n q→ₗ[Q] zT n c5),q∈B x->a1 W R q c5 L->∃Φ:c4->e1,zO n Φ (B x)∧(∀y∈B x,∀u v,R.inner (Φ y) (zM Φ y u) (zM Φ y v)=W.inner y u v)∧Φ q=c5∧(zM Φ q).toLinearMap=L):=by
 let o:=chartAt (zS n) cc
 let J:=chartAt (zS n) O
 have ea:o∈atlas (zS n) c4:=jK _ _;have eb:J∈atlas (zS n) e1:=jK _ _;have c3:=al W ea;have dP:=al R eb;let D:ai n:=aa n (o cc)
 let H:=aa n (J O)
 have hl:D∈an o:=by change(aa n).symm (aa n (o cc))∈o.target;rw[h8];exact o.map_source (jJ _ _)
 have c':H∈an J:=by change(aa n).symm (aa n (J O))∈J.target;rw[h8];exact J.map_source (jJ _ _)
 obtain⟨d',V,f1,d1,cd,br⟩:=bT c3.isOpen c3.f5 hl;obtain⟨em,b3,i',hs,ef,cb⟩:=bT dP.isOpen dP.f5 c'
 have gb:∃f'>0,∀w:ai n,aj (ac R J) H w w<f'->w∈zB (0:ai n) em:=by
  by_cases my:n=0
  · subst my;exact⟨1,lh,λ w _=>by rw[i4,show w=0 from jr _ _,norm_zero];exact b3⟩
  · have hS:IsCompact (sphere (0:ai n) 1):=isCompact_sphere 0 1
    have lm:(sphere (0:ai n) 1).Nonempty:=by
     let i0:Fin n:=⟨0,Nat.pos_of_ne_zero my⟩
     exact⟨zQ i0,by simp[Pi.norm_single]⟩
    have mQ:lB (λ w=>aj (ac R J) H w w):=kc _ λ i _=>kc _ λ j _=>(j7.mul (j8 i)).mul (j8 j);obtain⟨eS,k4,m5⟩:=hS.exists_isMinOn lm mQ.continuousOn;have hk:eS≠0:=norm_ne_zero_iff.mp (by rw[i3.mp k4];exact one_ne_zero);have mY:=bR dP c' hk;refine⟨aj (ac R J) H eS eS*(em/2)^2,by positivity,λ w hw=>?_⟩
    rw[i4];by_cases mB:w=0
    · simp[mB,b3]
    · have mz:=lf.mpr mB
      have hu:‖w‖⁻¹•w∈sphere (0:ai n) 1:=by simp[norm_smul,inv_mul_cancel₀ mz.ne']
      have lj:aj (ac R J) H eS eS≤‖w‖⁻¹^2*aj (ac R J) H w w:=by have h:aj (ac R J) H eS eS≤aj (ac R J) H (‖w‖⁻¹•w) (‖w‖⁻¹•w):=m5 hu;rwa[aS,b8,<-kn,<-sq]at h
      have h1:aj (ac R J) H eS eS*‖w‖^2≤aj (ac R J) H w w:=by have:=k5 lj (kT ‖w‖);field_simp[mz.ne']at this;linarith
      have h2:‖w‖^2<(em/2)^2:=by nlinarith
      have h3:‖w‖<em/2:=by nlinarith
      linarith
 obtain⟨f',h',f2⟩:=gb;let Ψ:y1 n->y1 n:=λ p=>(p.1,(d1 p t1).1)
 have ho:=j3.prodMk ((show zD (λ q=>bV t1 (d1 q)) _ from(bV (E:=y1 n) t1).contDiff.comp_contDiffOn cd).fst);have gm:zG Ψ (D,0):=ho.contDiffAt ((g6.prod g6).mem_nhds ⟨g4 V,g4 V⟩)
 obtain⟨hn,j'⟩:=bw c3.isOpen c3.f5 V cd br
  (g4 V)
 have j2:fderiv Q (λ q=>(d1 (q,0) t1).1) D=lF Q (ai n):=by have m3:(λ q=>(d1 (q,0) t1).1)=ᶠ[z0 D] id:=g2 (Metric.ball_mem_nhds D V) λ q hq=>(bw c3.isOpen c3.f5 V cd br hq).1;rw[m3.fderiv_eq,fderiv_id]
 let ev:y1 n→L[Q] y1 n:=(lD Q (ai n) (ai n)).prod (lD Q (ai n) (ai n)+lE Q (ai n) (ai n))
 let ew:y1 n→L[Q] y1 n:=(lD Q (ai n) (ai n)).prod (lE Q (ai n) (ai n)-lD Q (ai n) (ai n))
 let m9:(y1 n)≃L[Q] (y1 n):=ContinuousLinearEquiv.equivOfInverse ev ew
  (λ p=>by ext1<;>simp[ev,ew])
  (λ p=>by ext1<;>simp[ev,ew])
 have hZ:lz Ψ (m9:y1 n→L[Q] y1 n) (D,0):=by
  have hd:=(gm.differentiableAt iN).hasFDerivAt;refine hd.congr_fderiv (ij λ⟨dq,dv⟩=>?_)
  have m4(p:y1 n):(fderiv Q Ψ (D,0) p).1=p.1:=gZ (hd.fst.fderiv.symm.trans jR.fderiv) p
  have hq:(fderiv Q Ψ (D,0) (dq,0)).2=dq:=by
   have hi:lz (λ q:ai n=>(q,(0:ai n)))
     ((lF Q (ai n)).prod 0) D:=
    (jO D).prodMk (jP (0:ai n) D)
   have hc:=gZ (hd.snd.comp D hi).fderiv dq;exact hc.symm.trans (gZ j2 dq)
  have hv:(fderiv Q Ψ (D,0) (0,dv)).2=dv:=by
   have hi:lz (λ v:ai n=>(D,v))
     ((0:ai n→L[Q] ai n).prod (lF Q (ai n))) 0:=
    (jP D (0:ai n)).prodMk (jO (0:ai n))
   have hc:=gZ (hd.snd.comp (0:ai n) hi).fderiv dv;exact hc.symm.trans (gZ j' dv)
  have mU:(dq,dv)=(dq,(0:ai n))+((0:ai n),dv):=by ext1<;>simp
  apply jp
  · exact m4 (dq,dv)
  · conv_lhs=>rw[mU,lr]
    change(fderiv Q Ψ (D,0) (dq,0)).2+(fderiv Q Ψ (D,0) (0,dv)).2=dq+dv;rw[hq,hv]
 have b1:HasStrictFDerivAt Ψ (m9:y1 n→L[Q] y1 n) (D,0):=gm.hasStrictFDerivAt' hZ (by simp);have hH:Ψ (D,0)=(D,D):=jp rfl hn;let Y:=b1.toOpenPartialHomeomorph Ψ
 have k3:(D,D)∈Y.target:=hH▸Y.map_source b1.mem_toOpenPartialHomeomorph_source;have hj:zG Y.symm (D,D):=hH▸gm.to_localInverse b1.hasFDerivAt (by simp);obtain⟨mC,hO,_,hh⟩:=co (g6.prod g6) ho ⟨g4 V,g4 V⟩ b1;change _∈z0 (Ψ _)at hO;rw[hH]at hO;have hW:Y.symm (D,D)=(D,0):=by rw[<-hH];exact Y.left_inv b1.mem_toOpenPartialHomeomorph_source
 let hN:Set (y1 n):={p | p.1∈zB D d'∧p.2∈zB (0:ai n) d'∧aj (ac W o) p.1 p.2 p.2<f'}
 have hP:lx hN:=by
  have hc:lA (λ p:y1 n=>aj (ac W o) p.1 p.2 p.2)
    (zB D d'×ˢzB (0:ai n) d'):=
   kd _ λ i _=>kd _ λ j _=>(((c3.f8 i j).continuousOn.comp continuousOn_fst λ p hp=>f1 hp.1).mul ((j8 i).comp_continuousOn continuousOn_snd)).mul
    ((j8 j).comp_continuousOn continuousOn_snd)
  convert z7 hc (g6.prod g6)
   (isOpen_Iio (a:=f'))using 1
  ext p;exact⟨λ⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,h3⟩,λ⟨⟨h1,h2⟩,h3⟩=>⟨h1,h2,h3⟩⟩
 have mD:(D,(0:ai n))∈hN:=⟨g4 V,g4 V,by simp[aj,h']⟩
 have ga:(mC∩(Y.target∩{r | Y.symm r∈hN}))∈z0 (D,D):=lP hO<|lP (Y.open_target.mem_nhds k3)
  (hj.continuousAt.preimage_mem_nhds (hP.mem_nhds (hW▸mD)))
 obtain⟨ht,i1,ha⟩:=iZ.mp ga
 obtain⟨l2,i2,gN⟩:=iZ.mp
  ((Y.open_source.preimage (j9.prodMk j7)).mem_nhds (show(D,(0:ai n))∈Y.source from b1.mem_toOpenPartialHomeomorph_source))
 let ρ:=min (min ht l2) d'
 have mX:=k8 (k8 i1 i2) V;let e0:Set c4:=ah o '' zB D ρ
 have b4:zB D ρ⊆an o:=(g7 (k7 _ _)).trans f1
 have cz:e0={y∈o.source | aa n (o y)∈zB D ρ}:=by
  ext y;constructor
  · rintro⟨z,hz,rfl⟩
    exact⟨o.map_target (b4 hz),by simp[ah,o.right_inv (b4 hz),hz]⟩
  · rintro⟨hy,hz⟩
    exact⟨aa n (o y),hz,by simp[ah,o.left_inv hy]⟩
 have c1:lx e0:=by rw[cz];exact((aa n).continuous.comp_continuousOn o.continuousOn).isOpen_inter_preimage o.open_source g6
 have ep:cc∈e0:=⟨D,g4 mX,by simp[ah,D,o.left_inv (mem_chart_source _ _)]⟩
 have g1:=(convex_ball D ρ).isPreconnected.image _ (o.continuousOn_symm.comp (aa n).symm.continuous.continuousOn b4)
 have ih(x:c4):=hC cc x
 choose K ei he using ih
 let B:c4->Set c4:=λ x=>K x '' e0
 refine⟨B,λ x=>?_,λ x q c5 L hq hL=>?_⟩
 · refine⟨?_,⟨cc,ep,he x⟩,g1.image _ (K x).continuous.continuousOn⟩
   have:K x '' e0=(K x).symm ⁻¹' e0:=by ext y;exact⟨by rintro⟨z,hz,rfl⟩;simpa using hz,λ hy=>⟨(K x).symm y,hy,(K x).apply_symm_apply y⟩⟩
   convert c1.preimage (K x).symm.continuous using 1
 ·
  obtain⟨P,el,c0⟩:=hD c5 O;let q':=(K x).symm q
  have hF:q'∈e0:=by obtain⟨z,hz,rfl⟩:=hq;simpa[q']using hz
  obtain⟨M,S,ca⟩:=hF;have b':=b4 S;have ej:K x q'=q:=(K x).apply_symm_apply q;let e2:zT n q'→ₗ[Q] zT n q:=ej▸(zM (K x) q').toLinearMap
  let e3:zT n c5→ₗ[Q] zT n O:=c0▸(zM P c5).toLinearMap
  let L':zT n q'→ₗ[Q] zT n O:=e3.comp (L.comp e2)
  have mH:a1 W W q' q e2:=by
   have:=bB W W lv (K x).contMDiff.contMDiffOn
    (λ p _=>ei x p) (p:=q') trivial
   clear_value q';subst ej;exact this
  have mI:a1 R R c5 O e3:=by
   have:=bB R R lv P.contMDiff.contMDiffOn
    (λ p _=>el p) (p:=c5) trivial
   subst c0;exact this
  have mv:=c9 (c9 mH hL) mI;have hG:q'∈o.source:=ca▸o.map_target b';have ec:aa n (o q')=M:=by rw[<-ca];simp[ah,o.right_inv b']
  let A:=bb o J q' O L'
  have mt(u w:ai n):aj (ac R J) H (A*ᵥu) (A*ᵥw)=aj (ac W o) M u w:=by
   have hg(v:ai n):L' (zM o.symm (o q') ((aa n).symm v))=ar J H (A*ᵥv):=by
    have hv:(aa n).symm v=∑i,v i•bh i:=by apply(aa n).injective;ext k;simp[map_sum,map_smul,bh,single_apply]
    have hr:∀(p':e1) (mZ:ah J H=p') (z:zT n p'),ar J H (aa n (zM J p' z))=z:=by rintro _ rfl z;exact aV eb c' z
    have m0:∀i,A*ᵥsingle i 1=aa n (zM J O
      (L' (zM o.symm (o q') (bh i)))):=λ i=>by
     ext a;simp[mulVec,dotProduct,single_apply,A,bb]
    have hm:A*ᵥv=∑i,v i•(A*ᵥsingle i 1):=by
     conv_lhs=>rw[show v=∑i,v i•zQ i by
      ext k;simp[single_apply]]
     simp[Matrix.mulVec_sum,mulVec_smul]
    let F1:zS n→ₗ[Q] zS n:=L'.comp (zM o.symm (o q')).toLinearMap
    rw[hv,hm];change F1 (∑i,v i•bh i)=(ar J H) (∑i,v i•(A*ᵥsingle i 1));rw[lu,lu];refine sc λ i=>?_
    rw[lq,lq];refine jG (λ t:zS n=>v i•t) ?_
    have mL:=m0 i;have mT:=hr O (by simp[ah,H,J.left_inv (mem_chart_source _ _)]) (L' (zM o.symm (o q') (bh i)));change L' (zM o.symm (o q') (bh i))=ar J H (A*ᵥsingle i 1);rw[mL];exact mT.symm
   rw[a3,a3,<-hg u,<-hg w];have m6:ah J H=O:=by simp[ah,H,J.left_inv (mem_chart_source _ _)]
   have hR:R.inner (ah J H) (L' (zM o.symm (o q') ((aa n).symm u))) (L' (zM o.symm (o q') ((aa n).symm w)))=W.inner q' (zM o.symm (o q') ((aa n).symm u)) (zM o.symm (o q') ((aa n).symm w)):=by rw[m6];exact mv.1 _ _
   refine hR.trans ?_
   have:∀(r:c4) (hr:ah o M=r),W.inner r (zM o.symm (o r) ((aa n).symm u))
      (zM o.symm (o r) ((aa n).symm w))=
     W.inner (ah o M) (ar o M u) (ar o M w):=by
    rintro _ rfl;have m7:o (ah o M)=(aa n).symm M:=o.right_inv b';rw[m7];rfl
   exact this q' ca
  have mE(a b c d:ai n):(∑i,∑j,∑k,∑l,(A*ᵥa) i*(A*ᵥb) j*(A*ᵥc) k*(A*ᵥd) l*az (ac R J) H i j k l)=∑i,∑j,∑k,∑l,a i*b j*c k*d l*az (ac W o) M i j k l:=by simpa[A,H,ec]using mv.2 o ea hG J eb (jJ _ _) a b c d
  let e':y6 n:=λ z=>(Y.symm (M,z)).2
  let φ:y6 n:=λ z=>(hs (H,A*ᵥe' z) t1).1
  have hK z (hz:z∈zB D ρ):(M,z)∈zB (D,D) ht:=by have lj:ρ≤ht:=(k6 _ _).trans (k6 _ _);rw[g5,Prod.dist_eq];exact max_lt ((g5.mp S).trans_le lj) ((g5.mp hz).trans_le lj)
  have a' z (hz:z∈zB D ρ):e' z∈zB (0:ai n) d'∧A*ᵥe' z∈zB (0:ai n) em∧(d1 (M,e' z) t1).1=z:=by
   obtain⟨-,htgt,hV⟩:=ha (hK z hz);have hr:=Y.right_inv htgt;have mw:(Y.symm (M,z)).1=M:=jG Prod.fst hr;have mO:(d1 (M,e' z) t1).1=z:=by have:=jG Prod.snd hr;dsimp only[Ψ]at this;rwa[<-mw]
   have k1:aj (ac R J) H (A*ᵥe' z) (A*ᵥe' z)< f':=by rw[mt];have:=hV.2.2;rwa[mw]at this
   exact⟨hV.2.1,f2 _ k1,mO⟩
  have ey:zD e' (zB D ρ):=(hh.comp (jW.prodMk j0) λ z hz=>(ha (hK z hz)).1).snd
  have g':=((bV t1).contDiff.comp_contDiffOn<|ef.comp
   (jW.prodMk ((toLin' A).toContinuousLinearMap.contDiff.comp_contDiffOn ey))
   λ z hz=>⟨g4 b3,(a' z hz).2.1⟩).fst
  have eN z (hz:z∈zB D ρ):=(cb H (g4 b3) _ (a' z hz).2.1).1 t1;have b2:=g7 (k7 _ _) S;have d3:e' M=0:=by have k2:=gN (g7 ((k6 _ _).trans (k7 _ _)) S);have l1:Ψ (M,0)=(M,M):=jp rfl (bw c3.isOpen c3.f5 V cd br b2).1;have mx:Y.symm (Ψ (M,0))=(M,0):=Y.left_inv k2;rw[l1]at mx;exact jG Prod.snd mx
  have fz:φ M=H:=by simp only[φ,d3,Matrix.mulVec_zero];exact(bw dP.isOpen dP.f5 b3 ef cb (g4 b3)).1
  have gX:∀z∈zB D ρ,∀w:ai n,fderiv Q φ z w=fderiv Q (λ r=>(hs (H,r) t1).1) (A*ᵥe' z)
    (A*ᵥfderiv Q e' z w):=λ z hz w=>by
   let il:ai n→L[Q] ai n:=(toLin' A).toContinuousLinearMap
   have hf:=(z2 ey (g6.mem_nhds hz));have hB:zI (λ r=>(hs (H,r) t1).1) (il (e' z)):=by have hT:(H,A*ᵥe' z)∈zB H em×ˢzB (0:ai n) em:=⟨g4 b3,(a' z hz).2.1⟩;exact(((bV (E:=y1 n) t1).contDiff.contDiffAt.comp _ ((ef.contDiffAt ((g6.prod g6).mem_nhds hT)).comp _ (jX.prodMk l7))).fst).differentiableAt iN
   have h4:=(hB.hasFDerivAt.comp z (il.hasFDerivAt.comp z hf.hasFDerivAt)).fderiv;exact jG ( · w) h4
  have d2:∀z∈zB D ρ,∀w:ai n,fderiv Q (λ r=>(d1 (M,r) t1).1) (e' z) (fderiv Q e' z w)=w:=λ z hz w=>by
   have hf:=(z2 ey (g6.mem_nhds hz));have hB:zI (λ r=>(d1 (M,r) t1).1) (e' z):=by have hT:(M,e' z)∈zB D d'×ˢzB (0:ai n) d':=⟨b2,(a' z hz).1⟩;exact(((bV (E:=y1 n) t1).contDiff.contDiffAt.comp _ ((cd.contDiffAt ((g6.prod g6).mem_nhds hT)).comp _ (jX.prodMk l7))).fst).differentiableAt iN
   have m3:((λ r=>(d1 (M,r) t1).1)∘e')=ᶠ[z0 z] id:=g2 (g6.mem_nhds hz) λ y hy=>(a' y hy).2.2;have h4:=(hB.hasFDerivAt.comp z hf.hasFDerivAt).fderiv;rw[m3.fderiv_eq,fderiv_id]at h4;exact jG ( · w) h4.symm
  have hI:∀z∈zB D ρ,∀u w:ai n,aj (ac R J) (φ z) (fderiv Q φ z u) (fderiv Q φ z w)=aj (ac W o) z u w:=λ z hz u w=>by obtain⟨mV,mW,j1⟩:=a' z hz;rw[gX z hz u,gX z hz w,eZ c3 dP (hx o ea) (hA J eb) cd ef br cb b2 (g4 b3) mt mE mV mW,j1,d2 z hz u,d2 z hz w]
  have ft(w:ai n):fderiv Q φ M w=A*ᵥw:=by have h1:=gX M S w;have h2:=d2 M S w;rw[d3,Matrix.mulVec_zero,(bw dP.isOpen dP.f5 b3 ef cb (g4 b3)).2]at h1;rw[d3,(bw c3.isOpen c3.f5 V cd br b2).2]at h2;simp only[ie]at h1 h2;exact h1.trans (jG (A*ᵥ · ) h2)
  let U:c4->e1:=λ y=>ah J (φ (aa n (o y)))
  let Φ:c4->e1:=λ y=>P.symm (U ((K x).symm y))
  have dp:zO n U e0:=λ y hy=>by
   have hM:y∈o.source∧aa n (o y)∈zB D ρ:=by rw[cz]at hy;exact hy
   have s1:zA o y:=gT (gR ea) hM.1
   have s2:zA (λ z:zS n=>(aa n).symm (φ (aa n z))) (o y):=((aa n).symm.contDiff.contDiffAt.comp (o y)
    ((g'.contDiffAt (g6.mem_nhds hM.2)).comp (o y) (aa n).contDiff.contDiffAt))|>gW.mpr
   have s3:zA (n:=n) J.symm ((aa n).symm (φ (aa n (o y)))):=gS (gR eb) (eN _ hM.2);exact(jb y s3 (jb y s2 s1)).contMDiffWithinAt
  have hY:zO n Φ (B x):=λ y hy=>(jb y (P.symm.contMDiff _)
   (jb y (dp.contMDiffAt (c1.mem_nhds
    (by obtain⟨z,hz,rfl⟩:=hy;simpa using hz)))
    ((K x).symm.contMDiff y))).contMDiffWithinAt
  have d4:∀y∈e0,∀u:zT n y,zM U y u=ar J (φ (aa n (o y)))
    (fderiv Q φ (aa n (o y)) (aa n (zM o y u))):=
   λ y hy u=>by
    obtain⟨ez,c2⟩:y∈o.source∧aa n (o y)∈zB D ρ:=(show y∈o.source∧aa n (o y)∈zB D ρ by rwa[cz]at hy);let z:=aa n (o y)
    have hf:MDifferentiableAt (zK n) (zK n) o y:=(gV (gR ea)).mdifferentiableOn iN _ ez|>.mdifferentiableAt (o.open_source.mem_nhds ez)
    have hJ:=(gW.mpr ((aa n).symm.contDiff.contDiffAt.comp (o y)
     ((g'.contDiffAt (g6.mem_nhds c2)).comp (o y) (aa n).contDiff.contDiffAt))).mdifferentiableAt iN
    have mM:MDifferentiableAt (zK n) (zK n) J.symm ((aa n).symm (φ z)):=(gU (gR eb)).mdifferentiableOn
     iN _ (eN z c2)|>.mdifferentiableAt
     (J.open_target.mem_nhds (eN z c2))
    change zM
     (J.symm∘(aa n).symm∘φ∘aa n∘o) y u=_
    have mK:=gZ (jL y mM (hJ.comp y hf)) u;have l':=gZ (jL y hJ hf) u
    have mP:zM ((aa n).symm∘φ∘aa n) (o y)=(aa n).symm.toContinuousLinearMap.comp ((fderiv Q φ z).comp (aa n).toContinuousLinearMap):=by
     refine jM.trans ?_;exact((aa n).symm.hasFDerivAt.comp (o y) (((g'.contDiffAt (g6.mem_nhds c2)).differentiableAt
      (by simp)).hasFDerivAt.comp (o y) (aa n).hasFDerivAt)).fderiv
    exact mK.trans (jG (zM J.symm ((aa n).symm (φ z))) (l'.trans (gZ mP (zM o y u))))
  have gc:∀y∈e0,∀u v:zT n y,R.inner (U y) (zM U y u) (zM U y v)=W.inner y u v:=λ y hy u v=>by
   obtain⟨ez,c2⟩:y∈o.source∧aa n (o y)∈zB D ρ:=(show y∈o.source∧aa n (o y)∈zB D ρ by rwa[cz]at hy);have hX:=b4 c2;rw[d4 y hy u,d4 y hy v];change R.inner (ah J _) _ _=_;rw[<-a3,hI _ c2,a3]
   have hr:∀(y':c4) (hM:ah o (aa n (o y))=y')
     (u' v':zT n y'),
     W.inner (ah o (aa n (o y)))
      (ar o (aa n (o y)) (aa n (zM o y' u')))
      (ar o (aa n (o y)) (aa n (zM o y' v')))=
     W.inner y' u' v':=by
    rintro _ rfl u' v';have mA:=aV ea hX;change W.inner _ (ar o _ (aH o _ u')) (ar o _ (aH o _ v'))=_;rw[mA u',mA v']
   exact hr y (by simp[ah,o.left_inv ez]) u v
  have es:U q'=O:=by simp[U,ec,fz,ah,H,J.left_inv (mem_chart_source _ _)]
  have k':Φ q=c5:=by change P.symm (U q')=c5;rw[es,<-c0];exact P.symm_apply_apply c5
  refine⟨Φ,hY,λ y hy u v=>?_,k',?_⟩
  · have hM:(K x).symm y∈e0:=by obtain⟨z,hz,rfl⟩:=hy;simpa using hz
    have hf:=(K x).symm.contMDiff.mdifferentiable iN y;have hB:=(dp.mdifferentiableOn iN _ hM).mdifferentiableAt (c1.mem_nhds hM);have m2:=P.symm.contMDiff.mdifferentiable iN (U ((K x).symm y))
    change R.inner (Φ y) (zM (P.symm∘U∘(K x).symm) y u)
     (zM (P.symm∘U∘(K x).symm) y v)=_
    dsimp only[zM];rw[jL y m2 (hB.comp y hf),jL y hB hf];simp only[ib];exact(fG R P el _ _ _).trans ((gc _ hM _ _).trans (fG W (K x) (ei x) y u v))
  · ext u
    have hU:q'∈e0:=⟨M,S,ca⟩
    have hb(w:zS n):(zM U q' w:zS n)=L' w:=by
     have h1:=d4 q' hU w;rw[ec,ft,fz]at h1;let c:=aa n (zM o q' w)
     have hw:w=∑i,c i•zM o.symm (o q') (bh i):=by
      have hr:∀(r:c4) (hr:ah o M=r) (w':zT n r),zM o.symm (o r)
        ((aa n).symm (aa n (zM o r w')))=w':=by
       rintro _ rfl w';have m7:o (ah o M)=(aa n).symm M:=o.right_inv b';rw[m7];exact aV ea b' w'
      conv_lhs=>rw[<-hr q' ca w]
      have mN:(aa n).symm c=∑i,c i•bh i:=by apply(aa n).injective;ext k;simp[map_sum,map_smul,bh,single_apply]
      change zM o.symm (o q') ((aa n).symm c)=_;rw[mN];exact(_root_.map_sum (zM o.symm (o q')).toLinearMap _ _).trans (sc λ _=>(zM o.symm (o q')).toLinearMap.map_smul _ _)
     have mF:A*ᵥc=aa n (zM J O (L' w)):=by
      let F:zS n→ₗ[Q] ai n:=(aa n).toLinearMap.comp ((zM J O).toLinearMap.comp L')
      have mG:F w=∑i,c i•F (zM o.symm (o q') (bh i)):=(jG F hw).trans ((_root_.map_sum F _ _).trans (sc λ i=>F.map_smul _ _));change A*ᵥc=F w;rw[mG];ext a;simp only[h6,iV,kk,mulVec,dotProduct];exact sc λ i=>ko _ _
     rw[h1];change ar J H (A*ᵥc)=_;rw[mF];have mS:∀(r:e1) (hr:ah J H=r) (z:zS n),(ar J H (aa n (zM J r z)):zS n)=z:=by rintro _ rfl z;exact aV eb c' z
     exact mS O (by simp[ah,H,J.left_inv (mem_chart_source _ _)]) (L' w)
    have hf:=(K x).symm.contMDiff.mdifferentiable iN q;have hB:=(dp.mdifferentiableOn iN _ hU).mdifferentiableAt (c1.mem_nhds hU);have m2:=P.symm.contMDiff.mdifferentiable iN (U q');have mR:=(jL q m2 (hB.comp q hf)).trans (jG (zM P.symm (U q')|>.comp) (jL q hB hf));have m8:=gZ mR u
    have mJ:(e2 (zM (K x).symm q u):zS n)=u:=by
     have hc:=gZ (jL q
      ((K x).contMDiff.mdifferentiable iN ((K x).symm q))
      ((K x).symm.contMDiff.mdifferentiable iN q)) u
     rw[show(K x)∘(K x).symm=id from funext (K x).right_inv,jN]at hc;have hd:(e2 (zM (K x).symm q u):zS n)=zM (K x) q' (zM (K x).symm q u):=by dsimp only[e2];clear_value q';subst ej;rfl
     exact hd.trans hc.symm
    have h0:=(hb _).trans (jG (λ t=>(e3 (L t):zS n)) mJ);have m1:(e3 (L u):zS n)=zM P c5 (L u):=by dsimp only[e3];subst c0;rfl
    change(zM Φ q u:zS n)=L u;refine m8.trans ((jG (λ t=>(zM P.symm (U q') t:zS n)) (h0.trans m1)).trans ?_)
    exact(show ∀(y:e1) (hy:y=P c5) (z:zS n),(zM P.symm y (zM P c5 z):zS n)=z from by
     rintro _ rfl z;have hc:=jL c5 (P.symm.contMDiff.mdifferentiable iN (P c5)) (P.contMDiff.mdifferentiable iN c5);rw[show P.symm∘P=id from funext P.left_inv,jN]at hc;exact(gZ hc z).symm) (U q') (es.trans c0.symm) (L u)
lemma cE{n}{P}[gG P][gH (zS n) P][gI n P]{Y}[gG Y][gE Y][gH (zS n) Y][gI n Y](b3:zR n P)(b':zR n Y){O:Set P}(hO:lx O)(ho:IsPreconnected O){k l:P->Y}(c1:zO n k O)(c2:zO n l O)(ca:∀p∈O,∀u v,b'.inner (k p) (zM k p u) (zM k p v)=b3.inner p u v)(cb:∀p∈O,∀u v,b'.inner (l p) (zM l p u) (zM l p v)=b3.inner p u v){cd}(ea:cd∈O)(hG:k cd=l cd)(g':∀u:zS n,(zM k cd:y8 n) u=(zM l cd:y8 n) u):∀y∈O,k y=l y∧∀u:zS n,(zM k y:y8 n) u=(zM l y:y8 n) u:=by
 let dv:Set P:={y∈O | k y=l y∧∀u:zS n,(zM k y:y8 n) u=(zM l y:y8 n) u}
 let em:Set P:=O \ dv
 have hC:lx dv:=by
  refine i5.mpr ?_;rintro p ⟨hpO,hp_eq,hp_d⟩;let d:=chartAt (zS n) p
  let D:=chartAt (zS n) (k p)
  have S:d∈atlas (zS n) P:=jK _ _;have K:D∈atlas (zS n) Y:=jK _ _;have c4:=al b3 S;have c5:=al b' K
  obtain⟨J,U,d3⟩:=a0 b3 b' hO c1 (c:=λ _=>1)
   (λ _ _=>lh) (λ q hq u v=>by simpa using ca q hq u v) S K
  obtain⟨R,V,d4⟩:=a0 b3 b' hO c2 (c:=λ _=>1)
   (λ _ _=>lh) (λ q hq u v=>by simpa using cb q hq u v) S K
  let b1:={x∈an d | ah d x∈O∧k (ah d x)∈D.source}
  let b2:={x∈an d | ah d x∈O∧l (ah d x)∈D.source}
  let o:y6 n:=λ x=>aa n (D (k (ah d x)))
  let A:y6 n:=λ x=>aa n (D (l (ah d x)))
  let H:=aa n (d p)
  have M:H∈an d:=by change(aa n).symm (aa n (d p))∈d.target;rw[h8];exact d.map_source (jJ _ _)
  have B:ah d H=p:=by simp[ah,H,d.left_inv (mem_chart_source _ _)]
  have a':H∈b1:=⟨M,B▸hpO,B▸jJ _ _⟩;have dp:H∈b2:=⟨M,B▸hpO,by rw[B,<-hp_eq];exact jJ _ _⟩;have hU:=J.isOpen.inter R.isOpen;obtain⟨δ,ef,e3,γ,hj,d2⟩:=bT hU (λ m i j=>(c4.f5 m i j).mono λ x hx=>hx.1.1) ⟨a',dp⟩;have dq:o H=A H:=by simp[o,A,B,hp_eq]
  have e1:aw o H=aw A H:=by
   ext a i;have h1:=U H a' (zQ i);have h2:=V H dp (zQ i)
   have c0:(zM k (ah d H) (ar d H (zQ i)):
     zS n)=
     zM l (ah d H) (ar d H (zQ i)):=by
    rw[B];exact hp_d _
   have c':(ar D (o H) (aw o H*ᵥsingle i 1):zS n)=ar D (A H) (aw A H*ᵥsingle i 1):=h1.symm.trans (c0.trans h2);rw[<-dq]at c';have:=jI (jG (aH D (o H)) c') a;rw[aU K (J.mapsTo a'),aU K (J.mapsTo a')]at this;simpa[mulVec,dotProduct,single_apply]using this
  obtain⟨ez,h3⟩:=bw hU
   (λ m i j=>(c4.f5 m i j).mono λ x hx=>hx.1.1) ef hj d2
   (g4 ef)
  have c3:zG (λ v=>(γ (H,v) t1).1) 0:=(((bV (E:=y1 n) t1).contDiff.contDiffAt.comp _
   ((hj.contDiffAt ((g6.prod g6).mem_nhds ⟨g4 ef,g4 ef⟩)).comp _ (jX.prodMk l7))).fst)
  have h4:HasStrictFDerivAt (λ v=>(γ (H,v) t1).1)
    (ContinuousLinearEquiv.refl Q (ai n):ai n→L[Q] ai n) 0:=
   c3.hasStrictFDerivAt' (((z1 c3)).hasFDerivAt.congr_fderiv h3)
    (by simp)
  have cc:(λ v=>(γ (H,v) t1).1) '' zB 0 δ∈z0 H:=by have hi:=h4.map_nhds_eq_of_equiv;rw[ez]at hi;unfold z0;rw[<-hi];exact Filter.image_mem_map (Metric.ball_mem_nhds 0 ef)
  obtain⟨hb,e',eb⟩:=iZ.mp cc;let r:=min hb δ
  have hr:=k8 e' ef
  have ei z (hz:z∈zB H r):o z=A z:=by
   obtain⟨v,hv,rfl⟩:=eb (g7 (k6 _ _) hz);obtain⟨el,he,hp⟩:=d2 H (g4 ef) v hv;let c:Q->y1 n:=λ s=>γ (H,v) (ak s)
   have ew:lA c (zJ):=((γ (H,v)).continuous.comp av).continuousOn;have eN:∀t∈zJ,c t=c 0+∫ s in(0:Q)..t,((c s).2,λ m=> -∑i,∑j,ab (ac b3 d) (c s).1 m i j*(c s).2 i*(c s).2 j):=λ t ht=>by rw[show c 0=(H,v)by simpa[c,show ak 0=t0 by ext;simp[ak,t0]]using he];simpa[c,aC ht]using hp ⟨t,ht⟩
   have dP:=cq (c4.mono J.isOpen λ x hx=>hx.1) c5 J
    (λ x hx=>by simpa using d3 x hx) ew (λ s _=>(el (ak s)).1) eN
   have d':=cq (c4.mono R.isOpen λ x hx=>hx.1) c5 R
    (λ x hx=>by simpa using d4 x hx) ew (λ s _=>(el (ak s)).2) eN
   let gm:Q->y1 n:=λ s=>(o (c s).1,aw o (c s).1*ᵥ(c s).2)
   let gN:Q->y1 n:=λ s=>(A (c s).1,aw A (c s).1*ᵥ(c s).2)
   have hh:∀(U':y4 n) (ga:y6 n),aA U' (an D) ga->(∀s∈zJ,(c s).1∈U')->lA (λ s=>(ga (c s).1,aw ga (c s).1*ᵥ(c s).2)) (zJ):=λ U' ga hg hd=>(hg.smooth.continuousOn.comp ew.fst hd).prodMk<|ka.mpr λ a=>kd univ λ j _=>((hg.f9 a j).continuousOn.comp ew.fst hd).mul ((j8 j).comp_continuousOn ew.snd);have ev:(c 0).1=H:=by simpa[c,show ak 0=t0 by ext;simp[ak,t0]]using jG Prod.fst he
   have h0:=eG c5.isOpen c5.f5
    (hh b1 o J λ s _=>(el (ak s)).1)
    (hh b2 A R λ s _=>(el (ak s)).2)
    (λ s _=>J.mapsTo (el (ak s)).1)
    (λ s _=>R.mapsTo (el (ak s)).2)
    (by rw[ev,dq,e1])
    dP d' 1 cl
   simpa[gm,gN,c,aC cl,t1]using jG Prod.fst h0
  have br z (hz:z∈zB H r):k (ah d z)=l (ah d z):=by
   have g1:z∈b1∩b2:=e3 (g7 (k7 _ _) hz);have:=jG (ah D) (ei z hz);have h1:ah D (o z)=k (ah d z):=by dsimp only[ah,o];rw[h8];exact D.left_inv g1.1.2.2
   have h2:ah D (A z)=l (ah d z):=by dsimp only[ah,A];rw[h8];exact D.left_inv g1.2.2.2
   rwa[h1,h2]at this
  let W:Set P:={y∈d.source | aa n (d y)∈zB H r}
  have f':lx W:=((aa n).continuous.comp_continuousOn d.continuousOn).isOpen_inter_preimage d.open_source g6;have hF:p∈W:=⟨jJ _ _,g4 hr⟩;have b4 y (hy:y∈W):k y=l y:=by have:=br (aa n (d y)) hy.2;simpa[ah,d.left_inv hy.1]using this
  filter_upwards[f'.mem_nhds hF]with y hy;have g1:=e3 (g7 (k7 _ _) hy.2);have ft:y∈O:=by simpa[ah,d.left_inv hy.1]using g1.1.2.1
  have hs:k=ᶠ[z0 y] l:=g2 (f'.mem_nhds hy) b4;refine⟨ft,b4 y hy,λ u=>?_⟩
  have hm:=EventuallyEq.mfderiv_eq (I:=zK n) (I':=zK n) hs;exact gZ hm u
 have hD:lx em:=by
  refine i5.mpr ?_;rintro p ⟨hpO,hnot⟩;by_cases e2:k p=l p
  · have hu:∃u:zS n,(zM k p:y8 n) u≠(zM l p:y8 n) u:=by
     by_contra cz;push Not at cz;exact hnot ⟨hpO,e2,cz⟩
    obtain⟨ej,f2⟩:=hu;let d:=chartAt (zS n) p
    let D:=chartAt (zS n) (k p)
    have S:d∈atlas (zS n) P:=jK _ _;have K:D∈atlas (zS n) Y:=jK _ _
    obtain⟨J,U,-⟩:=a0 b3 b' hO c1 (c:=λ _=>1)
     (λ _ _=>lh) (λ q hq u v=>by simpa using ca q hq u v) S K
    obtain⟨R,V,-⟩:=a0 b3 b' hO c2 (c:=λ _=>1)
     (λ _ _=>lh) (λ q hq u v=>by simpa using cb q hq u v) S K
    let b1:={x∈an d | ah d x∈O∧k (ah d x)∈D.source}
    let b2:={x∈an d | ah d x∈O∧l (ah d x)∈D.source}
    let o:y6 n:=λ x=>aa n (D (k (ah d x)))
    let A:y6 n:=λ x=>aa n (D (l (ah d x)))
    let H:=aa n (d p)
    have M:H∈an d:=by change(aa n).symm (aa n (d p))∈d.target;rw[h8];exact d.map_source (jJ _ _)
    have B:ah d H=p:=by simp[ah,H,d.left_inv (mem_chart_source _ _)]
    have ec:H∈b1∩b2:=⟨⟨M,B▸hpO,B▸jJ _ _⟩,⟨M,B▸hpO,by rw[B,<-e2];exact jJ _ _⟩⟩
    have e0:∃a i,aw o H a i≠aw A H a i:=by
     by_contra cz;push Not at cz
     have gX:=Matrix.ext cz;have fz:o H=A H:=by simp[o,A,B,e2]
     let v:=aH d H (B.symm▸ej)
     have h1:=U H ec.1 v;have h2:=V H ec.2 v;have f1:(zM k (ah d H) (ar d H v):zS n)=zM l (ah d H) (ar d H v):=by have hk:(zM k (ah d H) (ar d H v):zS n)=ar D (o H) (aw o H*ᵥv):=h1;have hl:(zM l (ah d H) (ar d H v):zS n)=ar D (A H) (aw A H*ᵥv):=h2;rw[hk,hl,gX,fz]
     have hv:ar d H v=B.symm▸ej:=aV S M _;rw[hv]at f1;apply f2;have:∀(q:P) (hq:q=p) (w:zS n),(zM k q (hq.symm▸w):zS n)=zM l q (hq.symm▸w)->(zM k p w:zS n)=zM l p w:=by rintro _ rfl w h;exact h
     exact this _ B ej f1
    obtain⟨a,i,hA⟩:=e0;have d1:lx {x∈b1∩b2 | aw o x a i≠aw A x a i}:=by have hc:lA (λ x=>aw o x a i-aw A x a i) (b1∩b2):=((J.f9 a i).continuousOn.mono jh).sub ((R.f9 a i).continuousOn.mono Set.inter_subset_right);exact i5.mpr λ x ⟨hx,hn⟩=>g3 ((z7 hc (J.isOpen.inter R.isOpen) (isOpen_ne (x:=(0:Q)))).mem_nhds ⟨hx,kE.mpr hn⟩) λ y ⟨hy,hyn⟩=>⟨hy,kE.mp hyn⟩
    let W:Set P:={y∈d.source | aa n (d y)∈
     {x∈b1∩b2 | aw o x a i≠aw A x a i}}
    have f':lx W:=((aa n).continuous.comp_continuousOn d.continuousOn).isOpen_inter_preimage d.open_source d1;filter_upwards[f'.mem_nhds ⟨jJ _ _,ec,hA⟩]with y ⟨hys,hyU,hyne⟩;have ft:y∈O:=by simpa[ah,d.left_inv hys]using hyU.1.2.1
    refine⟨ft,λ⟨_,hyeq,hyd⟩=>hyne ?_⟩
    let xy:=aa n (d y)
    have eS:ah d xy=y:=by simp[ah,xy,d.left_inv hys]
    have ha:o xy=A xy:=by simp[o,A,eS,hyeq]
    have h1:=U xy hyU.1 (zQ i);have h2:=V xy hyU.2 (zQ i)
    have c0:(zM k (ah d xy) (ar d xy (zQ i)):
      zS n)=
      zM l (ah d xy) (ar d xy (zQ i)):=by
     rw[eS];exact hyd _
    have hf:(ar D (o xy) (aw o xy*ᵥsingle i 1):zS n)=ar D (A xy) (aw A xy*ᵥsingle i 1):=h1.symm.trans (c0.trans h2);rw[<-ha]at hf;have:=jI (jG (aH D (o xy)) hf) a;rw[aU K (J.mapsTo hyU.1),aU K (J.mapsTo hyU.1)]at this;simpa[mulVec,dotProduct,single_apply]using this
  · obtain⟨gb,gc,ep,es,d3,d4,ey⟩:=t2_separation e2
    have h1:O∩k ⁻¹' gb∈z0 p:=(c1.continuousOn.isOpen_inter_preimage hO ep).mem_nhds ⟨hpO,d3⟩;have h2:O∩l ⁻¹' gc∈z0 p:=(c2.continuousOn.isOpen_inter_preimage hO es).mem_nhds ⟨hpO,d4⟩;filter_upwards[lP h1 h2]with y hy;rcases hy with⟨⟨ft,hy1⟩,⟨_,hy2⟩⟩
    exact⟨ft,λ⟨_,hyeq,_⟩=>Set.disjoint_left.mp ey hy1 (hyeq▸hy2)⟩
 intro y hy;by_contra hB
 obtain⟨z,-,hz1,hz2⟩:=ho dv em hC hD
  (λ w hw=>by by_cases h:w∈dv;exact Or.inl h;exact Or.inr ⟨hw,h⟩)
  ⟨cd,ea,ea,hG,g'⟩ ⟨y,hy,hy,λ h=>hB ⟨h.2.1,h.2.2⟩⟩
 exact hz2.2 hz1
lemma bG{n}{M}[gG M][gH (zS n) M]:gM M:={
 path_connected_basis:=λ x=>Filter.hasBasis_iff.mpr λ F=>⟨λ o=>by
 obtain⟨s,B,K,D⟩:=_root_.mem_nhds_iff.mp o
 let e:=chartAt (zS n) x
 have h:x∈e.source:=jJ _ x
 have j:e.target∩e.symm ⁻¹' (s∩e.source)∈z0 (e x):=(e.continuousOn_invFun.isOpen_inter_preimage e.open_target
  (K.inter e.open_source)).mem_nhds
  ⟨e.map_source h,by simpa[e.left_inv h]using And.intro D h⟩
 obtain⟨r,H,d⟩:=iZ.mp j;let V:Set M:=e.symm '' zB (e x) r
 have k:V⊆e.source∩e ⁻¹' zB (e x) r:=by rintro _ ⟨y,i,rfl⟩;exact⟨(d i).2.2,by show e (e.symm y)∈zB (e x) r;rwa[e.right_inv (d i).1]⟩
 have l:=Set.Subset.antisymm k λ z J=>⟨e z,J.2,e.left_inv J.1⟩;have v:lx V:=l▸e.continuousOn_toFun.isOpen_inter_preimage e.open_source g6
 have A:=((convex_ball (e x) r).isPathConnected ⟨e x,g4 H⟩).image' (e.continuousOn_invFun.mono λ y i=>(d i).1)
 exact⟨V,⟨v.mem_nhds (l.symm▸⟨h,g4 H⟩),A⟩,by rintro _ ⟨y,i,rfl⟩;exact B (d i).2.1⟩,
 λ⟨V,⟨hV,_⟩,hVF⟩=>g3 hV hVF⟩}
lemma d5{n}{d}[gG d][gE d][gD d][gF d][gH (zS n) d][gI n d]{b2}[gG b2][gE b2][gH (zS n) b2][gI n b2](o:zR n d)(b3:zR n b2)(e2:aY o)(e3:aY b3)(c':lI o)(ea:lI b3)(P:d)(d2:b2)(L:zT n P→ₗ[Q] zT n d2)(hL:a1 o b3 P d2 L):∃Φ:d->b2,zC n Φ∧(∀x u v,b3.inner (Φ x) (zM Φ x u) (zM Φ x v)=o.inner x u v)∧Φ P=d2∧(∀u:zS n,(zM Φ P:y8 n) u=L u):=by
 classical
 obtain⟨B,hB,f2⟩:=er o b3 e2 e3 c' ea P d2;let Germ:Type _:={s:d × b2 × (zS n→ₗ[Q] zS n) //a1 o b3 s.1 s.2.1 s.2.2}
 let ey:∀{O:Set d} (hO:lx O) {Φ:d->b2}
   (hT:zO n Φ O)
   (ft:∀z∈O,∀u v,b3.inner (Φ z) (zM Φ z u) (zM Φ z v)=o.inner z u v)
   {y:d} (A:y∈O),Germ:=λ{_} hO {Φ} hT ft {y} A=>
  ⟨(y,Φ y,(zM Φ y).toLinearMap),bB o b3 hO hT ft A⟩
 let b1:∀(x:d) (s:Germ),s.1.1∈B x->d->b2:=λ x s hs=>(f2 x s.1.1 s.1.2.1 s.1.2.2 hs s.2).choose
 have k(x:d) (s:Germ) (hs:s.1.1∈B x):=(f2 x s.1.1 s.1.2.1 s.1.2.2 hs s.2).choose_spec;let J:∀(x:d) (s:Germ) (hs:s.1.1∈B x) {y:d} (_:y∈B x),Germ:=λ x s hs {_} A=>ey (hB x).1 (k x s hs).1 (k x s hs).2.1 A
 let Y:∀(x:d) (s:Germ) (hs:s.1.1∈B x) (U:Set d),Set Germ:=λ x s hs U=>{t | ∃(y:d) (A:y∈B x),y∈U∧t=J x s hs A}
 have a':∀(x:d) (cb cc:Germ) (b':cb.1.1∈B x) (c0:cc.1.1∈B x)
   {q:d} (hq:q∈B x),J x cb b' hq=J x cc c0 hq->
   ∀{y:d} (A:y∈B x),J x cb b' A=J x cc c0 A:=by
  intro x cb cc b' c0 q hq e1 y A;have ho:=jG (λ t:Germ=>t.1.2.1) e1
  have hd:∀u,(zM (b1 x cb b') q:
    y8 n) u=zM (b1 x cc c0) q u:=
   λ u=>jG (λ t:Germ=>t.1.2.2 u) e1
  obtain⟨hD,h'⟩:=cE o b3 (hB x).1 (hB x).2.2
   (k x cb b').1 (k x cc c0).1
   (k x cb b').2.1 (k x cc c0).2.1 hq ho hd y A
  exact jo (jp rfl (jp hD (LinearMap.ext h')))
 have M(x:d) (t:Germ) (ht:t.1.1∈B x):J x t ht ht=t:=jo (jp rfl (jp (k x t ht).2.2.1 (k x t ht).2.2.2));have l:∀(x:d) (t:Germ) {y:d} (he:t.1.1=y) (ht:t.1.1∈B x) (A:y∈B x),J x t ht A=t:=by intro x t _ rfl ht _;exact M x t ht
 let c2:=TopologicalSpace.generateFrom
  {S | ∃(x:d) (s:Germ) (hs:s.1.1∈B x) (U:Set d),lx U∧S=Y x s hs U}
 have H:∀(x:d) (s:Germ) (hs:s.1.1∈B x) {U:Set d},lx U->@IsOpen Germ c2 (Y x s hs U):=λ x s hs {U} hU=>TopologicalSpace.isOpen_generateFrom_of_mem ⟨x,s,hs,U,hU,rfl⟩;let proj:Germ->d:=λ t=>t.1.1
 have d1:∀(x:d) (s:Germ) (hs:s.1.1∈B x) {y:d} (A:y∈B x)
   {S:Set Germ},@IsOpen Germ c2 S->J x s hs A∈S->
   ∃V:Set d,lx V∧y∈V∧V⊆B x∧∀z (hz:z∈B x),z∈V->J x s hs hz∈S:=by
  intro x s hs y A S hS c4
  have ep:∀(x':d) (s':Germ) (es:s'.1.1∈B x') (U':Set d),lx U'->∀{q:d} (hq:q∈B x),J x s hs hq∈Y x' s' es U'->∃V:Set d,lx V∧q∈V∧V⊆B x∧∀z (hz:z∈B x),z∈V->J x s hs hz∈Y x' s' es U':=by
   intro x' s' es U' hf q hq ⟨q',hq'B,hq'U,e1⟩;have hv:=jG (λ t:Germ=>t.1.1) e1;subst hv;have fz:=((hB x).1.inter (hB x').1).inter hf;have hP:q∈B x∩B x'∩U':=⟨⟨hq,hq'B⟩,hq'U⟩;let eq:=chartAt (zS n) q
   obtain⟨r,hr,cz⟩:=isOpen_iff.mp
    (eq.continuousOn_symm.isOpen_inter_preimage eq.open_target fz)
    (eq q) ⟨eq.map_source (jJ _ _),show eq.symm (eq q)∈B x∩B x'∩U' by rwa[eq.left_inv (jJ _ _)]⟩
   let W:Set d:={z∈eq.source | eq z∈zB (eq q) r}
   have hK:lx W:=eq.continuousOn.isOpen_inter_preimage eq.open_source g6;have hN:q∈W:=⟨jJ _ _,g4 hr⟩;have b4:W⊆B x∩B x'∩U':=λ z ⟨hzs,hzb⟩=>by simpa[eq.left_inv hzs]using(cz hzb).2
   have eS:W=eq.symm '' zB (eq q) r:=by ext z;exact⟨λ⟨hzs,hzb⟩=>⟨eq z,hzb,eq.left_inv hzs⟩,by rintro⟨w,hR,rfl⟩;exact⟨eq.map_target (cz hR).1,by rwa[eq.right_inv (cz hR).1]⟩⟩
   have hX:IsPreconnected W:=eS▸(convex_ball (eq q) r).isPreconnected.image _ (eq.continuousOn_symm.mono λ w hw=>(cz hw).1)
   have em:=cE o b3 hK hX
    ((k x s hs).1.mono λ z hz=>(b4 hz).1.1)
    ((k x' s' es).1.mono λ z hz=>(b4 hz).1.2)
    (λ z hz=>(k x s hs).2.1 z (b4 hz).1.1)
    (λ z hz=>(k x' s' es).2.1 z (b4 hz).1.2)
    hN (jG (λ t:Germ=>t.1.2.1) e1)
    (λ u=>jG (λ t:Germ=>t.1.2.2 u) e1)
   refine⟨W,hK,hN,λ z hz=>(b4 hz).1.1,λ z hz hF=>?_⟩
   obtain⟨ho,hd⟩:=em z hF;exact⟨z,(b4 hF).1.2,(b4 hF).2,jo (jp rfl (jp ho (LinearMap.ext hd)))⟩
  induction hS generalizing y with
  | basic S hW=>
   obtain⟨x',s',es,U',hf,rfl⟩:=hW
   obtain⟨V,dp,dv,cd,c1⟩:=ep x' s' es U' hf A c4;exact⟨V,dp,dv,cd,c1⟩
  | univ=>exact⟨B x,(hB x).1,A,Set.Subset.rfl,λ _ _ _=>trivial⟩
  | inter ef ei _ _ gm gN=>
   obtain⟨h3,ez,gb,el,e'⟩:=gm A c4.1
   obtain⟨h4,eN,gc,_,f1⟩:=gN A c4.2;exact⟨h3∩h4,ez.inter eN,⟨gb,gc⟩,jh.trans el,λ z g' hz=>⟨e' z g' hz.1,f1 z g' hz.2⟩⟩
  | sUnion 𝒜 _ ih=>
   obtain⟨S,hJ,hZ⟩:=c4
   obtain⟨V,dp,dv,cd,c1⟩:=ih S hJ A hZ;exact⟨V,dp,dv,cd,λ z g' hz=>Set.mem_sUnion.mpr ⟨S,hJ,c1 z g' hz⟩⟩
 let _:gG Germ:=c2
 have br:lB proj:=continuous_def.mpr λ U hU=>isOpen_iff_forall_mem_open.mpr λ t ht=>⟨Y t.1.1 t (hB t.1.1).2.1 U,by rintro _ ⟨y,_,hyU,rfl⟩;exact hyU,H t.1.1 t (hB t.1.1).2.1 hU,⟨t.1.1,(hB t.1.1).2.1,ht,(M t.1.1 t (hB t.1.1).2.1).symm⟩⟩
 have hg:IsCoveringMap proj:=λ x=>by
  let I:= ↑(proj ⁻¹' {x})
  have D:x∈B x:=(hB x).2.1;have K(i:I):i.1.1.1∈B x:=by have hi:i.1.1.1=x:=i.2;rw[hi];exact D
  have _:DiscreteTopology I:=discreteTopology_iff_isOpen_singleton.mpr λ i=>isOpen_induced_iff.mpr ⟨Y x i.1 (K i) (B x),H x i.1 (K i) (hB x).1,Set.ext λ j=>⟨λ⟨y,A,_,hu⟩=>jo<|by
    have i0:y=x:=(jG (λ g:Germ=>g.1.1) hu).symm.trans j.2
    cases i0;exact hu.trans (l x i.1 i.2 (K i) A),
   λ hj=>by cases hj;exact⟨x,D,D,(l x i.1 i.2 (K i) D).symm⟩⟩⟩
  have hI:Nonempty I:=by
   obtain⟨σ,i2,hH⟩:=c' P x;have hx:σ.symm x=P:=by rw[<-hH];exact σ.symm_apply_apply P
   have ew:a1 o o x P (zM σ.symm x).toLinearMap:=by
    have hm:a1 o o x (σ.symm x)
      (zM σ.symm x).toLinearMap:=
     bB o o lv σ.symm.contMDiff.contMDiffOn
      (λ y _ u v=>by
       have h:=i2 (σ.symm y) (zM σ.symm y u) (zM σ.symm y v)
       have hc:∀w,zM σ (σ.symm y)
         (zM σ.symm y w)=w:=λ w=>by
        have:=gZ (jL y
         (σ.contMDiff.mdifferentiableAt (by simp))
         (σ.symm.contMDiff.mdifferentiableAt (by simp))) w
        have hY:(σ∘σ.symm:d->d)=id:=funext σ.apply_symm_apply;rw[hY,jN]at this;exact this.symm
       have:∀(q:d) (hq:q=y) (a b:zS n),a=u->b=v->o.inner q a b=o.inner (σ.symm y) (zM σ.symm y u) (zM σ.symm y v)->o.inner (σ.symm y) (zM σ.symm y u) (zM σ.symm y v)=o.inner y u v:=by rintro _ rfl _ _ rfl rfl hh;exact hh.symm
       exact this _ (σ.apply_symm_apply y) _ _ (hc u) (hc v) h) (mm x)
    exact hx▸hm
   exact⟨⟨⟨(x,d2,L.comp (zM σ.symm x).toLinearMap),c9 ew hL⟩,rfl⟩⟩
  obtain⟨gX⟩:=hI;let e0:Germ->d × I:=λ t=>if ht:t.1.1∈B x then (t.1.1,⟨J x t ht D,rfl⟩)else (t.1.1,gX)
  let d':d × I->Germ:=λ p=>if hp:p.1∈B x then J x p.2.1 (K p.2) hp else gX.1
  have eb t (ht:t∈proj ⁻¹' B x):d' (e0 t)=t:=by have c5:t.1.1∈B x:=ht;simp only[e0,d',c5,↓reduceDIte];have h1:=M x (J x t c5 D) D;exact(a' x (J x t c5 D) t D c5 D h1 c5).trans (M x t c5)
  have dq:∀p∈B x×ˢ(zU:Set I),e0 (d' p)=p:=λ⟨y,i⟩ ⟨A,_⟩=>by have d3:y∈B x:=A;simp only[d',d3,↓reduceDIte,e0];have R:(J x i.1 (K i) d3).1.1=y:=rfl;simp only[R,d3,↓reduceDIte,Prod.mk.injEq,true_and];have h1:=l x (J x i.1 (K i) d3) rfl d3 d3;exact jo ((a' x (J x i.1 (K i) d3) i.1 d3 (K i) d3 h1 D).trans (l x i.1 i.2 (K i) D))
  refine IsEvenlyCovered.of_trivialization (I:=I) (t:={
   toFun:=e0
   invFun:=d'
   source:=proj ⁻¹' B x
   target:=B x×ˢzU
   map_source':=λ t ht=>by have c5:t.1.1∈B x:=ht;simp[e0,c5]
   map_target':=λ p hp=>by have hM:=hp.1;simp only[d',hM,↓reduceDIte];exact hM
   left_inv':=eb
   right_inv':=dq
   open_source:=(hB x).1.preimage br
   open_target:=(hB x).1.prod lv
   continuousOn_toFun:=λ t ht=>by
    have c5:t.1.1∈B x:=ht;let i:I:=⟨J x t c5 D,rfl⟩
    let Sh:Set Germ:=Y x i.1 (K i) (B x)
    have hb:=H x i.1 (K i) (hB x).1
    have hA:t∈Sh:=⟨t.1.1,c5,c5,by
     have hl:=(eb t ht).symm;simp only[e0,c5,↓reduceDIte,d']at hl;exact hl⟩
    have hk:∀u∈Sh,e0 u=(proj u,i):=λ u ⟨y,A,_,hu⟩=>by subst hu;simpa[d',A]using dq (y,i) ⟨A,trivial⟩
    exact((br.prodMk j7).continuousAt.congr_of_eventuallyEq (g2 (hb.mem_nhds hA) λ u hu=>(hk u hu))).continuousWithinAt
   continuousOn_invFun:=by
    rintro⟨y,i⟩ ⟨A,_⟩ S hS;obtain⟨hV,d4,ej,c4⟩:=_root_.mem_nhds_iff.mp hS;have d3:=A;simp only[d',d3,↓reduceDIte]at c4;obtain⟨V,dp,dv,cd,c1⟩:=d1 x i.1 (K i) d3 ej c4;refine mem_nhdsWithin_of_mem_nhds (g3 ((dp.prod (isOpen_discrete ({i}:Set I))).mem_nhds ⟨dv,rfl⟩) ?_)
    rintro⟨z,j⟩ ⟨hzV,hji⟩;cases hji
    exact d4 (by simp only[d',cd hzV,↓reduceDIte];exact c1 z (cd hzV) hzV)
   baseSet:=B x
   open_baseSet:=(hB x).1
   source_eq:=rfl
   target_eq:=rfl
   proj_toFun:=λ t ht=>by have c5:t.1.1∈B x:=ht;change(e0 t).1=t.1.1;dsimp only[e0];rw[mg c5]}) D
 have:gM d:=bG (n:=n);let ha:Germ:=⟨(P,d2,L),hL⟩
 obtain⟨gLift,⟨hg0,hgproj⟩,-⟩:=hg.existsUnique_continuousMap_lifts (ContinuousMap.id d) P ha rfl;have R y:(gLift y).1.1=y:=congrFun hgproj y
 have c3:∀(x:d),let D:(gLift x).1.1∈B x:=(R x).symm▸(hB x).2.1
   ∀{y:d} (A:y∈B x),gLift y=J x (gLift x) D A:=by
  intro x D
  have ec:∀y (A:y∈B x),∃(V:Set d) (_:lx V) (_:y∈V)
    (cd:V⊆B x),∀z (hz:z∈V),
    gLift z=J x (gLift y) ((R y).symm▸A) (cd hz):=by
   intro y A;have hC:(gLift y).1.1∈B x:=(R y).symm▸A;let Sh:=Y x (gLift y) hC (B x)
   have dp:=(hB x).1.inter ((H x (gLift y) hC (hB x).1).preimage gLift.continuous);have dv:y∈B x∩gLift ⁻¹' Sh:=⟨A,y,A,A,(l x (gLift y) (R y) hC A).symm⟩;exact⟨B x∩gLift ⁻¹' Sh,dp,dv,jh,λ z hz=>by obtain⟨w,hwB,-,hzw⟩:=hz.2;have hG:=(R z).symm.trans (jG proj hzw);subst hG;exact hzw⟩
  let ef:Set d:={y | ∃A:y∈B x,gLift y=J x (gLift x) D A}
  let ei:Set d:={y | ∃A:y∈B x,gLift y≠J x (gLift x) D A}
  have f':lx ef:=i5.mpr λ y ⟨A,e1⟩=>by obtain⟨V,dp,dv,cd,c1⟩:=ec y A;exact g3 (dp.mem_nhds dv) λ z hz=>⟨cd hz,(c1 z hz).trans (a' x (gLift y) (gLift x) ((R y).symm▸A) D A ((l x (gLift y) (R y) ((R y).symm▸A) A).trans e1) (cd hz))⟩
  have g1:lx ei:=i5.mpr λ y ⟨A,hn⟩=>by
   obtain⟨V,dp,dv,cd,c1⟩:=ec y A;refine g3 (dp.mem_nhds dv) λ z hz=>⟨cd hz,λ e1=>hn ?_⟩
   have i1:=(c1 z hz).symm.trans e1;have ga:=l x (gLift y) (R y) ((R y).symm▸A) A;exact ga.symm.trans (a' x (gLift y) (gLift x) ((R y).symm▸A) D (cd hz) i1 A)
  intro y A;by_contra hn
  obtain⟨_,-,⟨_,h1⟩,⟨_,h2⟩⟩:=(hB x).2.2 ef ei f' g1
   (λ w hw=>if h:gLift w=J x (gLift x) D hw then Or.inl ⟨hw,h⟩ else Or.inr ⟨hw,h⟩)
   ⟨x,(hB x).2.1,(hB x).2.1,(l x (gLift x) (R x) D (hB x).2.1).symm⟩
   ⟨y,A,A,hn⟩
  exact h2 h1
 let Φ:d->b2:=λ y=>(gLift y).1.2.1
 have dP:∀x,let D:(gLift x).1.1∈B x:=(R x).symm▸(hB x).2.1
   Φ=ᶠ[z0 x] b1 x (gLift x) D:=λ x=>
  g2 ((hB x).1.mem_nhds (hB x).2.1) λ y A=>jG (λ t:Germ=>t.1.2.1) (c3 x A)
 have ev:zC n Φ:=λ x=>(((k x (gLift x) ((R x).symm▸(hB x).2.1)).1.contMDiffAt ((hB x).1.mem_nhds (hB x).2.1)).congr_of_eventuallyEq (dP x))
 have ca:∀x u,(zM Φ x:y8 n) u=(gLift x).1.2.2 u:=λ x u=>by
  let D:(gLift x).1.1∈B x:=(R x).symm▸(hB x).2.1
  have h1:zM (n:=n) Φ x=zM (b1 x (gLift x) D) x:=(dP x).mfderiv_eq;have h2:=jG (λ t:Germ=>t.1.2.2) (c3 x (hB x).2.1).symm;exact gZ h1 u|>.trans (gZ h2 u)
 exact⟨Φ,ev,λ x u v=>by
   change b3.inner (gLift x).1.2.1 (zM Φ x u)
    (zM Φ x v)=o.inner x u v
   rw[ca x u,ca x v];have h0:=(gLift x).2.1 u v
   rwa[R x]at h0,
  jG (λ t:Germ=>t.1.2.1) hg0,
  λ u=>(ca P u).trans (jG (λ t:Germ=>t.1.2.2 u) hg0)⟩
theorem aZ{n:ℕ}{B:Type*}[gG B][gE B][gD B][gF B][gH (zS n) B][gI n B]{D:Type*}[gG D][gE D][gD D][gF D][gH (zS n) D][gI n D](H:zR n B)(J:zR n D)(O:aY H)(P:aY J)(R:lI H)(S:lI J)(o:B)(l:D)(L:zT n o→ₗ[Q] zT n l)(hL:a1 H J o l L):∃K:B≃ₘ^∞⟮zK n,zK n⟯D,lJ H J K:=by
 have c1:Injective L:=λ u v dp=>by by_contra d3;have c4:=H.pos o (u-v) (kE.mpr d3);rw[<-hL.1 (u-v) (u-v),map_sub,dp,kA,ls]at c4;exact lt_irrefl 0 c4
 let A:zS n≃ₗ[Q] zS n:=haveI:FiniteDimensional Q (zT n o):=show FiniteDimensional Q (zS n)from inferInstance
  LinearEquiv.ofBijective L ⟨c1,ir.mp c1⟩
 have b':a1 J H l o A.symm.toLinearMap:=by
  refine⟨λ u v=>?_,λ j b1 V r a' U a b c d=>?_⟩
  · have:=hL.1 (A.symm u) (A.symm v)
    change J.inner l (A (A.symm u)) (A (A.symm v))=_ at this;rw[A.apply_symm_apply u,A.apply_symm_apply v]at this;exact this.symm
  · have cc:∀w,bb r j o l L*ᵥ(bb j r l o A.symm.toLinearMap*ᵥw)=w:=λ w=>by
     have c':aa n (j l)∈an j:=by change(aa n).symm (aa n (j l))∈j.target;simpa using j.map_source V
     have cz:aa n (r o)∈an r:=by change(aa n).symm (aa n (r o))∈r.target;simpa using r.map_source U
     have c0(z:ai n):(aa n).symm z=∑i,z i•bh i:=(aa n).injective (by ext k;simp[map_sum,map_smul,bh,single_apply])
     have d2:bb j r l o A.symm.toLinearMap*ᵥw=aa n (zM r o
       (A.symm.toLinearMap (zM j.symm (j l) ((aa n).symm w)))):=by
      ext a;simp only[mulVec,dotProduct,bb];conv_rhs=>rw[c0 w]
      let F:zS n→ₗ[Q] ai n:=(aa n).toLinearMap.comp ((zM r o).toLinearMap.comp (A.symm.toLinearMap.comp (zM j.symm (j l)).toLinearMap))
      change _=F (∑i,w i•bh i) a;rw[lu,h6];exact sc λ i=>by rw[lq,iV,kk,ko];rfl
     have cd(z:ai n):bb r j o l L*ᵥz=aa n (zM j l
       (L (zM r.symm (r o) ((aa n).symm z)))):=by
      ext a;simp only[mulVec,dotProduct,bb];conv_rhs=>rw[c0 z]
      let F:zS n→ₗ[Q] ai n:=(aa n).toLinearMap.comp ((zM j l).toLinearMap.comp (L.comp (zM r.symm (r o)).toLinearMap))
      change _=F (∑i,z i•bh i) a;rw[lu,h6];exact sc λ i=>by rw[lq,iV,kk,ko];rfl
     have cd:=cd (bb j r l o A.symm.toLinearMap*ᵥw);rw[cd,d2]
     have d4:zM r.symm (r o) ((aa n).symm
       (aa n (zM r o (A.symm.toLinearMap (zM j.symm (j l) ((aa n).symm w))))))=
       A.symm.toLinearMap (zM j.symm (j l) ((aa n).symm w)):=by
      have c3:o=ah r (aa n (r o)):=by dsimp only[ah];rw[(aa n).symm_apply_apply,r.left_inv U]
      let u0:=A.symm.toLinearMap (zM j.symm (j l) ((aa n).symm w))
      have h:=aV a' cz (c3▸u0)
      exact(show ∀(q:B) (hq:o=q) (v:zS n),v=r o->(zM r.symm v ((aa n).symm (aa n (zM r q (hq▸u0)))):zS n)=(hq▸u0:zT n q)->zM r.symm (r o) ((aa n).symm (aa n (zM r o u0)))=u0
       from by rintro _ rfl _ rfl hh;exact hh) _ c3 _ ((aa n).symm_apply_apply _) h
     rw[d4];have d1:(A (A.symm (zM j.symm (j l) ((aa n).symm w))):zS n)=zM j.symm (j l) ((aa n).symm w):=A.apply_symm_apply _;change aa n (zM j l (A (A.symm (zM j.symm (j l) ((aa n).symm w)))))=w;rw[d1];have h:=aU b1 c' w
     have:∀(q:D) (hq:q=l),aa n (zM j q
        (zM j.symm (j l) ((aa n).symm w)))=w->
       aa n (zM j l
        (zM j.symm (j l) ((aa n).symm w)))=w:=by
      rintro _ rfl hh;exact hh
     have h':aa n (zM j (ah j (aa n (j l)))
       (zM j.symm (j l) ((aa n).symm w)))=w:=by
      dsimp only[ar,aH,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearEquiv.coe_coe]at h;rw[(aa n).symm_apply_apply]at h;exact h
     exact this _ (by dsimp only[ah];rw[(aa n).symm_apply_apply,j.left_inv V]) h'
    have:=hL.2 r a' U j b1 V
     (bb j r l o A.symm.toLinearMap*ᵥa)
     (bb j r l o A.symm.toLinearMap*ᵥb)
     (bb j r l o A.symm.toLinearMap*ᵥc)
     (bb j r l o A.symm.toLinearMap*ᵥd)
    simpa only[cc]using this.symm
 obtain⟨K,W,b3,b4,c5⟩:=d5 H J O P R S o l L hL;obtain⟨M,Y,cb,br,ca⟩:=d5 J H P O S R l o A.symm.toLinearMap b'
 have c2:LeftInverse M K:=λ x=>(cE H H lv lw
  (Y.comp W).contMDiffOn gY.contMDiffOn
  (λ y _ u v=>by
   have hc:∀w,zM (M∘K) y w=zM M (K y) (zM K y w):=λ w=>gZ (jL y (Y.mdifferentiableAt (by simp))
    (W.mdifferentiableAt (by simp))) w
   rw[comp_apply,hc u,hc v,cb,b3])
  (λ y _ u v=>by simp) (mm o)
  (by simp[b4,br])
  (λ u=>by
   have hc:=gZ (jL o (Y.mdifferentiableAt (by simp))
    (W.mdifferentiableAt (by simp))) u
   change zM (M∘K) o u=zM M (K o) (zM K o u)at hc;have h1:=c5 u;have h2:=ca (L u)
   have h3:(zM M (K o) (zM K o u):zS n)=A.symm (L u):=by
    have:∀(q:D) (hq:q=l) (w:zS n),w=L u->(zM M q w:zS n)=A.symm (L u):=by rintro _ rfl _ rfl;exact h2
    exact this (K o) b4 _ h1
   exact(hc.trans (h3.trans (A.symm_apply_apply u))).trans (gZ (jN (I:=zK n)) _).symm) x (mm x)).1
 have b2:RightInverse M K:=λ y=>(cE J J lv lw
  (W.comp Y).contMDiffOn gY.contMDiffOn
  (λ z _ u v=>by
   have hc:∀w,zM (K∘M) z w=zM K (M z) (zM M z w):=λ w=>gZ (jL z (W.mdifferentiableAt (by simp))
    (Y.mdifferentiableAt (by simp))) w
   rw[comp_apply,hc u,hc v,b3,cb])
  (λ z _ u v=>by simp) (mm l)
  (by simp[br,b4])
  (λ u=>by
   have hc:=gZ (jL l (W.mdifferentiableAt (by simp))
    (Y.mdifferentiableAt (by simp))) u
   change zM (K∘M) l u=zM K (M l) (zM M l u)at hc;have h1:=ca u;have h2:=c5 (A.symm u)
   have h3:(zM K (M l) (zM M l u):zS n)=L (A.symm u):=by
    have:∀(q:B) (hq:q=o) (w:zS n),w=A.symm u->(zM K q w:zS n)=L (A.symm u):=by rintro _ rfl _ rfl;exact h2
    exact this (M l) br _ h1
   exact(hc.trans (h3.trans (A.apply_symm_apply u))).trans (gZ (jN (I:=zK n)) _).symm) y (mm y)).1
 exact⟨{toEquiv:=⟨K,M,c2,b2⟩,contMDiff_toFun:=W,contMDiff_invFun:=Y},b3⟩
lemma dl{n}{U:y4 n}{g}(H:ag U g)(K:Q)(P:∀y∈U,∀l i j k,aq g y l i j k=K*((if l=i then 1 else 0)*g y j k-(if l=j then 1 else 0)*g y i k)){x}(v:x∈U)(p l i j k:Fin n):be g x p l i j k=0:=by
 have J:(λ y=>aq g y l i j k)=ᶠ[z0 x] λ y=>K*((if l=i then 1 else 0)*g y j k-(if l=j then 1 else 0)*g y i k):=g2 (z3 H.isOpen v) λ y S=>P y S l i j k;have h a b:zI (λ y=>g y a b) x:=(z1 (H.gf v a b))
 have M:pd p (λ y=>aq g y l i j k) x=K*((if l=i then 1 else 0)*pd p (λ y=>g y j k) x -
   (if l=j then 1 else 0)*pd p (λ y=>g y i k) x):=by
  have R:pd p (λ y=>aq g y l i j k) x=pd p (λ y=>K*((if l=i then 1 else 0)*g y j k-(if l=j then 1 else 0)*g y i k)) x:=by simp[pd,fderiv_eq J]
  rw[R,aE _ (((h j k).const_mul _).fun_sub ((h i k).const_mul _)),cB ((h j k).const_mul _) ((h i k).const_mul _),aE _ (h j k),aE _ (h i k)]
 dsimp only[be];rw[M,H.f6 v p j k,H.f6 v p i k]
 have L(a b:Fin n) (c d:Q):c*((if a=b then (1:Q)else 0)*d)=if a=b then c*d else 0:=by split_ifs<;>ring
 have z(a b:Fin n) (c d:Q):c*(if a=b then d else 0)=if a=b then c*d else 0:=by split_ifs<;>ring
 have O(a b:Fin n) (c d:Q):(if a=b then c else 0)*d=if a=b then c*d else 0:=by split_ifs<;>ring
 simp only[P x v,kr,ju,jx,L,z,jB,jA,jF,↓reduceIte];have A:=H.symm v
 by_cases o:l=i<;>by_cases r:l=j
 · subst o;subst r;simp
 · subst o;simp only[↓reduceIte,r,jz]
   have B:(∑m,ab g x m p j*(K*g x m k))=∑m,K*ab g x m p j*g x m k:=sc λ _=>by ring
   have D:(∑m,ab g x m p k*(K*g x j m))=∑m,K*ab g x m p k*g x m j:=sc λ m=>by rw[A j m];ring
   simp only[kp,jw,<-kn]at B D ⊢;rw[B,D];ring
 · subst r;simp only[↓reduceIte,o,jz]
   have B:(∑m,ab g x m p i*(K*g x m k))=∑m,K*ab g x m p i*g x m k:=sc λ _=>by ring
   have D:(∑m,ab g x m p k*(K*g x i m))=∑m,K*ab g x m p k*g x m i:=sc λ m=>by rw[A i m];ring
   simp only[kp,jw,<-kn]at B D ⊢;rw[B,D];ring
 · simp[o,r]
lemma dC{n}{g:y5 n}{x:ai n}{K:Q}(r:∀l i j k,aq g x l i j k=K*((if l=i then 1 else 0)*g x j k-(if l=j then 1 else 0)*g x i k))(i j k l:Fin n):az g x i j k l=K*(g x l i*g x j k-g x l j*g x i k):=by
 have o(a b:Fin n) (c d:Q):c*((if a=b then (1:Q)else 0)*d)=if a=b then c*d else 0:=by split_ifs<;>ring
 have h(a b:Fin n) (c d:Q):c*(if a=b then d else 0)=if a=b then c*d else 0:=by split_ifs<;>ring
 simp only[az,r,kr,jx,o,h,jA,jF,↓reduceIte];ring
lemma ct{n}{U:y4 n}(d:lx U):ag U (λ _=>(1:aL n)):=⟨d,jW,λ _ _=>iv.mpr
 ⟨Matrix.isHermitian_one,λ{v} hv=>by obtain⟨i,h⟩:=Function.ne_iff.mp hv;rw[iP];exact lo (mul_self_pos.mpr h) (lU (f:=λ j=>v j*v j) (λ j _=>mul_self_nonneg (v j)) (jF i))⟩⟩
lemma fg{n}(x:ai n):au (λ _=>(1:aL n)) x=1:=by simp[au]
lemma cW{n}(x:ai n)(m i j:Fin n):ab (λ _=>(1:aL n)) x m i j=0:=by simp[ab,b7]
lemma eO{n}(x:ai n)(l i j k:Fin n):aq (λ _=>(1:aL n)) x l i j k=0:=by simp[aq,cW,b7]
lemma ba{n}{V}[gG V][gH (zS n) V][gI n V]{U}[gG U][gH (zS n) U][gI n U](D:zR n V)(O:zR n U)(K:Q){P}{R}{o:zP V (zS n)}(S:o∈atlas (zS n) V)(b2:P∈o.source){r:zP U (zS n)}(b1:r∈atlas (zS n) U)(b3:R∈r.source)(c3:∀l i j k,aq (ac D o) (aa n (o P)) l i j k=K*((if l=i then 1 else 0)*ac D o (aa n (o P)) j k-(if l=j then 1 else 0)*ac D o (aa n (o P)) i k))(c4:∀l i j k,aq (ac O r) (aa n (r R)) l i j k=K*((if l=i then 1 else 0)*ac O r (aa n (r R)) j k-(if l=j then 1 else 0)*ac O r (aa n (r R)) i k)):∃L:zT n P→ₗ[Q] zT n R,a1 D O P R L:=by
 set B:=aa n (o P)
 set J:=aa n (r R)
 have W:B∈an o:=by simp[an,B,o.map_source b2]
 have b':J∈an r:=by simp[an,J,r.map_source b3]
 have b4:ah o B=P:=by simp[ah,B,o.left_inv b2]
 have Y:ah r J=R:=by simp[ah,J,r.left_inv b3]
 obtain⟨cc,c5⟩:=bP (al D S) W;obtain⟨cd,ca⟩:=bP (al O b1) b';let H:aL n:=λ i a=>cc a i
 let a':aL n:=λ i a=>cd a i
 have br:Hᵀ*ac D o B*H=1:=by ext a b;rw[iD,<-c5 a b];rw[iC,aj];simp only[iC,jv];rw[jt];exact z6 λ _ _=>by rw[iz];ring
 have c0:H.det≠0:=λ h0=>by have:=jG Matrix.det br;simp[det_mul,h0]at this
 let A:=a'*H⁻¹
 have c1 u v:aj (ac O r) J (A*ᵥu) (A*ᵥv)=aj (ac D o) B u v:=by
  have c2:a'ᵀ*ac O r J*a'=1:=by ext a b;rw[iD,<-ca a b];rw[iC,aj];simp only[iC,jv];rw[jt];exact z6 λ _ _=>by rw[iz];ring
  have hm:Aᵀ*ac O r J*A=ac D o B:=by
   have h1:Aᵀ*ac O r J*A=(H⁻¹)ᵀ*(a'ᵀ*ac O r J*a')*H⁻¹:=by simp[A,transpose_mul,mul_assoc]
   rw[h1,c2,iF,ix];have h2:Hᵀ.det≠0:=by rwa[Matrix.det_transpose]
   calc
    (Hᵀ)⁻¹*H⁻¹=(Hᵀ)⁻¹*((Hᵀ*ac D o B*H)*H⁻¹):=by rw[br,iG]
    _=((Hᵀ)⁻¹*Hᵀ)*ac D o B*(H*H⁻¹):=by simp only[iE]
    _=ac D o B:=by rw[iT _ h2.isUnit,iS _ c0.isUnit,iG,iF]
  have c'(M:aL n) (w z:ai n):(∑i,∑j,M i j*w i*z j)=w⬝ᵥ(M*ᵥz):=by simp only[dotProduct,mulVec,ju];exact z6 λ _ _=>by ring
  dsimp only[aj];rw[c',c',<-hm];simp[dotProduct_mulVec,Matrix.vecMul_transpose,<-Matrix.vecMul_vecMul,mulVec_mulVec]
 let L:zS n→ₗ[Q] zS n:=(ar r J).comp ((Matrix.mulVecLin A).comp (aH o B))
 have d3 u v:O.inner R (L u) (L v)=D.inner P u v:=by
  have h1:=a3 O r J (A*ᵥaH o B u) (A*ᵥaH o B v);have h2:=a3 D o B (aH o B u) (aH o B v);have h2:aj (ac D o) B (aH o B u) (aH o B v)=D.inner (ah o B) u v:=by refine(a3 D o B _ _).trans ?_;rw[aV S W u,aV S W v]
  have d1:aj (ac O r) J (A*ᵥaH o B u)
    (A*ᵥaH o B v)=O.inner R (L u) (L v):=by
   rw[<-Y];exact h1
  have d2:aj (ac D o) B (aH o B u) (aH o B v)=D.inner P u v:=by rw[<-b4];exact h2
  exact d1.symm.trans ((c1 _ _).trans d2)
 refine⟨L,cp D O d3 S b2 b1 b3 λ a b c d=>?_⟩
 have dp w:bb o r P R L*ᵥw=A*ᵥw:=by
  have cz i:(λ a=>bb o r P R L a i)=λ a=>A a i:=by
   have h1:(zM o.symm (o P) (bh i):zS n)=ar o B (zQ i):=by change _=zM o.symm ((aa n).symm (aa n (o P))) (bh i);rw[h8]
   have cb:A*ᵥsingle i 1=λ a=>A a i:=by ext a;simp[mulVec,dotProduct,single_apply]
   rw[<-cb];change aa n (zM r R (L (zM o.symm (o P) (bh i))))=_;rw[h1];have d4:L (ar o B (zQ i))=ar r J (A*ᵥsingle i 1):=by change ar r J (A*ᵥaH o B (ar o B (zQ i)))=_;rw[aU S W]
   rw[d4];have hl:=aU b1 b' (A*ᵥsingle i 1);have:∀(q:U) (hq:q=R),aa n (zM r q (ar r J (A*ᵥsingle i 1)))=A*ᵥsingle i 1->aa n (zM r R (ar r J (A*ᵥsingle i 1)))=A*ᵥsingle i 1:=by rintro _ rfl h;exact h
   exact this _ Y hl
  ext a;simp only[mulVec,dotProduct];exact sc λ i=>by rw[jI (cz i) a]
 have h4:∀(g:y5 n) (x:ai n)
   (hR:∀l i j k,aq g x l i j k=K*((if l=i then 1 else 0)*g x j k - (if l=j then 1 else 0)*g x i k)) (u v w z:ai n),
   (∑i,∑j,∑k,∑l,u i*v j*w k*z l*az g x i j k l)=
   K*(aj g x z u*aj g x v w-aj g x z v*aj g x u w):=by
  intro g x hR u v w z;simp only[dC hR,aj,kr,jx,ju,jv]
  have t1:(∑i,∑j,∑k,∑l,u i*v j*w k*z l*(K*(g x l i*g x j k)))=∑l,∑i,∑j,∑k,K*(g x l i*z l*u i*(g x j k*v j*w k)):=by
   conv_lhs=>arg 2;ext i;arg 2;ext j;rw[jt]
   conv_lhs=>arg 2;ext i;rw[jt]
   rw[jt];exact y3 λ _ _ _ _=>by ring
  have t2:(∑i,∑j,∑k,∑l,u i*v j*w k*z l*(K*(g x l j*g x i k)))=∑l,∑j,∑i,∑k,K*(g x l j*z l*v j*(g x i k*u i*w k)):=by
   conv_lhs=>arg 2;ext i;arg 2;ext j;rw[jt]
   conv_lhs=>arg 2;ext i;rw[jt]
   rw[jt];refine sc λ _=>?_;rw[jt];exact y2 λ _ _ _=>by ring
  rw[t1,t2];simp only[<-ju,<-jv]
 simp only[dp];rw[h4 _ _ c4,h4 _ _ c3,c1,c1,c1,c1]
def bv(n:ℕ):zR n (zS n)where
 inner:=λ _=>innerₗ (zS n)
 symm:=λ _ u v=>@real_inner_comm (zS n) _ _ v u
 pos:=λ _ v h=>@real_inner_self_pos (zS n) _ _ v|>.mpr h
 smooth:=λ e d u v=>by
  rcases(by simpa using d:e=gQ (zS n))with rfl;refine(jY:zF λ _:zS n=>@inner Q (zS n) _ u v).contDiffOn.congr λ y _=>?_
  change @inner Q (zS n) _ (zM (id:zS n->zS n) y u)
   (zM (id:zS n->zS n) y v)=_
  exact congrArg₂ (inner Q) (gZ (jN (I:=zK n)) u) (gZ (jN (I:=zK n)) v)
lemma dE(n:ℕ)(x:ai n):ac (bv n) (gQ (zS n)) x=1:=by
 ext i j;have d(w:zS n):zM (id:zS n->zS n) ((aa n).symm x) w=w:=by exact gZ (jN (I:=zK n)) _
 change @inner Q (zS n) _ (zM (id:zS n->zS n) ((aa n).symm x) ((aa n).symm (zQ i)))
  (zM (id:zS n->zS n) ((aa n).symm x) ((aa n).symm (zQ j)))=
  (1:aL n) i j
 rw[d,d,iD];simp[aa,inner_eq_star_dotProduct,dotProduct,single_apply,eq_comm]
lemma cL(n:ℕ):aY (bv n):=λ e h x _ p l i j k=>by rcases(by simpa using h:e=gQ (zS n))with rfl;have d:=funext (dE n);simp[d,be,eO,cW,b7]
lemma cX(n:ℕ):lI (bv n):=λ x y=>by
 let f:zS n≃ₘ^∞⟮zK n,zK n⟯zS n:={
  toEquiv:=Equiv.addRight (y-x)
  contMDiff_toFun:=(jZ.add jY).contMDiff
  contMDiff_invFun:=(jZ.sub jY).contMDiff}
 refine⟨f,λ z u v=>?_,show x+(y-x)=y by abel⟩
 have d:(zM f z:y8 n)=lF Q (zS n):=by refine jM.trans ?_;exact((jO z).add (jP (y-x) z)).fderiv.trans (by ext;simp)
 simp only[bv];dsimp only[zM]at d;rw[d];rfl
instance dI(n:ℕ):gF (zS n):=jf.mpr ⟨inferInstance,λ d h=>⟨{
 toContinuousMap:=⟨λ i=>(1-(i.1:Q))•d i.2+(i.1:Q)•h i.2,(((j7.sub (ke.comp kf)).smul
  (d.continuous.comp kg)).add
  ((ke.comp kf).smul (h.continuous.comp kg)))⟩
 map_zero_left:=λ s=>by simp
 map_one_left:=λ s=>by simp
 prop':=λ t x j=>by rcases j with rfl | rfl<;>simp[<-add_smul]}⟩⟩
lemma bU{n}{M}[gG M][gH (zS n) M]{g:zR n M}(h:M≃ₘ^∞⟮zK n,zK n⟯zS n)(d:lJ g (bv n) h):IsIsometricToEuclidean g:=⟨h,λ x u v=>d x u v⟩
def aO(q:ℕ)(hq:1≤q):Fin q:=⟨q-1,Nat.sub_lt hq Nat.one_pos⟩
def bD(q:ℕ)(d:1≤q):Set (zS q):={x | 0<aa q x (aO q d)}
lemma ds(q:ℕ)(d:1≤q):lx (bD q d):=mr j7 ((j8 _).comp (aa q).continuous)
lemma d8(q:ℕ)(i:1≤q):Convex Q (bD q i):=λ x o y j a b k l d=>by
 change 0<a*aa q x (aO q i)+b*aa q y (aO q i);rcases k.eq_or_lt with rfl | h
 · simp only[ky]at d;subst d;simp only[kv,kt,ky];exact j
 · exact kY (kW h o) (kZ l j.le)
abbrev cM(q:ℕ)(hq:1≤q):={x:zS q // x∈bD q hq}
def bL(q:ℕ)(d:1≤q):cM q d:=⟨(aa q).symm (single (aO q d) 1),by simp[bD]⟩
def ao(q:ℕ)(d:1≤q):zP (cM q d) (zS q)where
 toFun:=Subtype.val
 invFun:=λ x=>open scoped Classical in if i:x∈bD q d then ⟨x,i⟩else bL q d
 source:=zU
 target:=bD q d
 map_source':=λ x _=>x.2
 map_target':=λ _ _=>trivial
 left_inv':=λ x _=>by simp[x.2]
 right_inv':=λ x i=>by simp[i]
 open_source:=lv
 open_target:=ds q d
 continuousOn_toFun:=ke.continuousOn
 continuousOn_invFun:=λ x i=>by
  refine ContinuousAt.continuousWithinAt ?_
  open scoped Classical in
  rw[continuousAt_def];intro s k;have o:(if h:x∈bD q d then (⟨x,h⟩:cM q d)else bL q d)=⟨x,i⟩:=mg i;change s∈z0 (if h:x∈bD q d then (⟨x,h⟩:cM q d)else bL q d)at k;unfold z0 at k;rw[o,nhds_subtype_eq_comap]at k;obtain⟨V,l,j⟩:=k;refine g3 (lP ((ds q d).mem_nhds i) l) ?_
  intro y ⟨hy1,hy2⟩;simp only[ml,mg hy1];exact j hy2
instance fX(q:ℕ)(d:1≤q):gH (zS q) (cM q d)where
 atlas:={ao q d}
 chartAt:=λ _=>ao q d
 mem_chart_source:=λ _=>trivial
 chart_mem_atlas:=λ _=>rfl
instance fT(q:ℕ)(d:1≤q):gI q (cM q d):={compatible:=by rintro _ _ rfl rfl;exact symm_trans_mem_contDiffGroupoid (ao q d)}
instance f0(q:ℕ)(d:1≤q):gD (cM q d):=Subtype.connectedSpace ((d8 q d).isConnected ⟨_,(bL q d).2⟩)
instance fQ(q:ℕ)(j:1≤q):gF (cM q j):=let k:=isPathConnected_iff_pathConnectedSpace.mp ((d8 q j).isPathConnected ⟨_,(bL q j).2⟩)
 @simply_connected_iff_paths_homotopic' (cM q j) _|>.mpr ⟨k,λ d h=>⟨{
  toContinuousMap:=⟨λ i=>⟨(1-(i.1:Q))•(d i.2).1+(i.1:Q)•(h i.2).1,d8 q j (d i.2).2 (h i.2).2 (sub_nonneg.mpr i.1.2.2) i.1.2.1
    (sub_add_cancel 1 _)⟩,
   jc
    (((j7.sub (ke.comp kf)).smul (ke.comp (d.continuous.comp kg))).add ((ke.comp kf).smul (ke.comp (h.continuous.comp kg)))) _⟩
  map_zero_left:=λ s=>jo (by simp)
  map_one_left:=λ s=>jo (by simp)
  prop':=λ t s l=>by rcases l with rfl | rfl<;>exact jo (by simp[<-add_smul])}⟩⟩
lemma cx{q}{d:1≤q}{x}(l:x∈bD q d):(zM (ao q d).symm x:y8 q)=lF Q (zS q):=by
 have k:zA (ao q d).symm x:=gS (gR (rfl:ao q d∈atlas _ _)) l;have j:=(z4 k);simp only[mfderiv,j,↓reduceIte];have h:writtenInExtChartAt (zK q) (zK q) x (ao q d).symm=ᶠ[z0 x] id:=by filter_upwards[(ds q d).mem_nhds l]with y hy;change Subtype.val ((ao q d).symm y)=y;exact(ao q d).right_inv hy
 have i:Set.range (zK q)=zU:=Set.range_id;rw[i,fderivWithin_univ];exact h.fderiv_eq.trans fderiv_fun_id
lemma cr{q}{d:1≤q}(p:cM q d):(zM (Subtype.val:cM q d->zS q) p:y8 q)=lF Q (zS q):=by
 have k:zA (Subtype.val:cM q d->zS q) p:=gT (e:=ao q d) (gR (rfl:ao q d∈atlas _ _)) trivial;have j:=(z4 k);simp only[mfderiv,j,↓reduceIte]
 have i:writtenInExtChartAt (zK q) (zK q) p (Subtype.val:cM q d->zS q)
   =ᶠ[z0 p.1] id:=by
  filter_upwards[(ds q d).mem_nhds p.2]with y hy;exact(ao q d).right_inv hy
 have h:Set.range (zK q)=zU:=Set.range_id;rw[h,fderivWithin_univ];exact i.fderiv_eq.trans fderiv_fun_id
def aX(q:ℕ)(d:1≤q)(r:Q)(o:0<r):zR q (cM q d)where
 inner:=λ p=>((r/aa q p.1 (aO q d))^2)•innerₗ (zS q)
 symm:=λ _ u v=>jG _ (@real_inner_comm (zS q) _ _ v u)
 pos:=λ p v z=>kW (kS (kX o p.2)) ((@real_inner_self_pos (zS q) _ _ v).mpr z)
 smooth:=λ e l u v=>by
  rcases l with rfl
  have h:zD (λ y:zS q=>aa q y (aO q d))
    (bD q d):=
   ((proj (aO q d)).comp (aa q).toContinuousLinearMap ).contDiff.contDiffOn
  have j:zD
    (λ y:zS q=>(r/aa q y (aO q d))^2*@inner Q (zS q) _ u v) (bD q d):=
   ((jW.div h λ y i=>ll i).pow 2).mul jW
  refine j.congr λ y i=>?_
  have k:((ao q d).symm y).1=y:=(ao q d).right_inv i;change(r/aa q ((ao q d).symm y).1 (aO q d))^2*@inner Q (zS q) _ (zM (ao q d).symm y u) (zM (ao q d).symm y v)=_;rw[k,cx i];rfl
lemma dT{q}(d:1≤q){r:Q}(B:0<r):∀x∈an (ao q d),ac (aX q d r B) (ao q d) x=am (λ z=>log r-log (z (aO q d))) (λ _=>1) x:=by
 intro x D;have h:(aa q).symm x∈bD q d:=D;have o:0<x (aO q d):=by simpa[bD]using h
 have A:((ao q d).symm ((aa q).symm x)).1=(aa q).symm x:=(ao q d).right_inv h;ext i j
 change(r/aa q ((ao q d).symm ((aa q).symm x)).1 (aO q d))^2*@inner Q (zS q) _ (zM (ao q d).symm ((aa q).symm x) ((aa q).symm (zQ i)))
   (zM (ao q d).symm ((aa q).symm x) ((aa q).symm (zQ j)))=
  exp (2*(log r-log (x (aO q d))))*(if i=j then 1 else 0)
 have l(w:zS q):(zM (ao q d).symm ((aa q).symm x) w:zS q)=w:=gZ (cx h) w;rw[A,h9,l,l];change(r/x (aO q d))^2*inner Q ((aa q).symm (zQ i)) ((aa q).symm (zQ j))=_
 have k:exp (2*(log r-log (x (aO q d))))=(r/x (aO q d))^2:=by
  rw[<-Real.log_div B.ne' o.ne',ko,Real.exp_mul,exp_log (kX B o)]
  norm_cast
 have v:@inner Q (zS q) _ ((aa q).symm (zQ i))
   ((aa q).symm (zQ j))=if i=j then 1 else 0:=by
  simp[aa,inner_eq_star_dotProduct,dotProduct,single_apply,eq_comm]
 rw[k,v]
lemma eT{q}(h:1≤q){r:Q}(v:0<r){x}(B:x∈an (ao q h))(l i j k:Fin q):aq (ac (aX q h r v) (ao q h)) x l i j k= -(r^2)⁻¹*((if l=i then 1 else 0)*ac (aX q h r v) (ao q h) x j k-(if l=j then 1 else 0)*ac (aX q h r v) (ao q h) x i k):=by
 let U:=an (ao q h)
 have hU:lx U:=aW _;let m:=aO q h
 let u:y7 q:=λ z=>log r-log (z m)
 have o z (A:z∈U):0<z m:=by simpa[U,an,ao,bD,m]using A
 have hu:zD u U:=jW.sub<|((cJ m).contDiff.contDiffOn).log λ z A=>(o z A).ne'
 have Y:ac (aX q h r v) (ao q h)=ᶠ[z0 x]
   am u (λ _=>1):=
  g2 (hU.mem_nhds B) (dT h v)
 have M:aq (ac (aX q h r v) (ao q h)) x l i j k=aq (am u (λ _=>1)) x l i j k:=by
  have R:ab (ac (aX q h r v) (ao q h))=ᶠ[z0 x]
    ab (am u (λ _=>1)):=by
   filter_upwards[Y.eventually_nhds]with y hy;ext a b c;have H p s t:pd p (λ z=>ac (aX q h r v) (ao q h) z s t) y=pd p (λ z=>am u (λ _=>1) z s t) y:=by have br:=hy.mono λ z A=>jH A s t;simp[pd,fderiv_eq br]
   simp[ab,au,hy.self_of_nhds,H]
  have H p a b c:pd p (λ z=>ab (ac (aX q h r v) (ao q h)) z a b c) x=pd p (λ z=>ab (am u (λ _=>1)) z a b c) x:=by have h1:=R.mono λ z A=>jI (jI (jI A a) b) c;simp[pd,fderiv_eq h1]
  simp[aq,R.self_of_nhds,H]
 have S:∀z∈U,∀a,pd a u z= -(if a=m then (z m)⁻¹ else 0):=λ z A a=>by
  have hd:lz u (-(z m)⁻¹•cJ m) z:=by refine((jP (log r) z).sub ((hasDerivAt_log (o z A).ne').comp_hasFDerivAt z ((cJ m).hasFDerivAt))).congr_fderiv ?_;ext w;simp[mul_comm]
  simp[pd,hd.fderiv,single_apply,eq_comm];split_ifs<;>ring
 have J a b:pd a (pd b u) x=if a=m∧b=m then (x m)⁻¹^2 else 0:=by
  have K:pd b u=ᶠ[z0 x] λ z=> -(if b=m then (z m)⁻¹ else 0):=g2 (hU.mem_nhds B) λ z A=>S z A b
  rw[show pd a (pd b u) x=pd a (λ z=> -(if b=m then (z m)⁻¹ else 0)) x by
   simp[pd,fderiv_eq K]]
  by_cases W:b=m
  · simp only[W,↓reduceIte,and_true]
    have hd:lz (λ z:ai q=> -(z m)⁻¹)
      (((x m)^2)⁻¹•cJ m) x:=by
     refine((lX (o x B).ne').comp_hasFDerivAt x ((cJ m).hasFDerivAt)).neg.congr_fderiv ?_;ext w;simp[mul_comm]
    simp[pd,hd.fderiv,single_apply,eq_comm,inv_pow]
  · simp[W,b7]
 have hT a b:bt (λ _=>1) u x a b= -(1/2:Q)*(x m)⁻¹^2*(if a=b then 1 else 0):=by
  simp only[bt,cW,kv,jz,kz,fg,iD,J a b,S x B];have O:(∑c,∑d,(if c=d then (1:Q)else 0)* -(if c=m then (x m)⁻¹ else 0)* -(if d=m then (x m)⁻¹ else 0))=(x m)⁻¹^2:=by simp[ite_mul,mul_ite,sq]
  rw[O]
  by_cases ha:a=m<;>by_cases W:b=m<;>by_cases P:a=b<;>simp only[ha,W,P,and_self,and_false,false_and,↓reduceIte]<;>(try exact absurd (ha.trans W.symm) P)<;>ring
 rw[M,eV (ct hU) hu B,eO,ky,dT h v x B]
 have L:exp (2*u x)=r^2*(x m)⁻¹^2:=by
  have V:=o x B;rw[show u x=log (r/x m)by simp[u,Real.log_div v.ne' V.ne'],ko,Real.exp_mul,exp_log (kX v V)]
  norm_cast;rw[kJ,kU]
 simp only[fg,hT,am,iB,iD,kk,kO,kP,kt,ku,kv,kw,jA,jF,↓reduceIte];have D:exp (2*(log r-log (x (aO q h))))=r^2*(x m)⁻¹^2:=L;rw[D];have b4:=(kS v).ne';have b':=(o x B).ne'
 by_cases b2:l=i<;>by_cases b3:l=j<;>by_cases b1:j=k<;>by_cases a':i=k<;>(try subst b2)<;>(try subst b3)<;>(try subst b1)<;>(try subst a')<;>simp_all<;>field_simp[b4,b']<;>ring
lemma cP{q}(d:1≤q){r:Q}(h:0<r):aY (aX q d r h):=λ e o x v p l i j k=>by
 rcases o with rfl
 exact dl (al (aX q d r h) rfl) (-(r^2)⁻¹) (λ y z=>eT d h z) v p l i j k
def fu{q}(h:1≤q){a:Q}(k:0<a)(b:zS q)(i:aa q b (aO q h)=0):cM q h≃ₘ^∞⟮zK q,zK q⟯cM q h:=let m:=aO q h
 have l:∀(c:Q) (o:0<c) (d:zS q) (j:aa q d m=0),zC q (λ z:cM q h=>(⟨c•z.1+d,show 0<aa q (c•z.1+d) m by
   simp[j];exact kW o z.2⟩:cM q h)):=λ c o d j z=>by
  have r:zA (λ w:zS q=>c•w+d) z.1:=gW.mpr (((jZ.const_smul c).add jY).contDiffAt);have v:zA (ao q h) z:=gT (e:=ao q h) (gR (rfl:ao q h∈atlas _ _)) trivial
  have A:zA (ao q h).symm (c•z.1+d):=gS (e:=ao q h)
   (gR (rfl:ao q h∈atlas _ _))
   (show 0<aa q (c•z.1+d) m by simp[j];exact kW o z.2)
  refine(A.comp z (r.comp z v)).congr_of_eventuallyEq (g2 univ_mem λ w _=>?_)
  have B:c•w.1+d∈bD q h:=show 0<aa q (c•w.1+d) m by simp[j];exact kW o w.2
  exact jo ((ao q h).right_inv B).symm
 {
  toFun:=λ z=>⟨a•z.1+b,show 0<aa q (a•z.1+b) (aO q h)by
   simp[i];exact kW k z.2⟩
  invFun:=λ z=>⟨a⁻¹•z.1+ -(a⁻¹•b),show 0<aa q (a⁻¹•z.1+ -(a⁻¹•b)) (aO q h)by
   simp[i];exact kW (kN.mpr k) z.2⟩
  left_inv:=λ z=>jo (by simp[smul_add,inv_smul_smul₀ k.ne'])
  right_inv:=λ z=>jo (by simp[smul_add,smul_inv_smul₀ k.ne'])
  contMDiff_toFun:=l a k b i
  contMDiff_invFun:=l a⁻¹ (kN.mpr k) (-(a⁻¹•b)) (by simp[m,i])}
lemma c7{q}(h:1≤q){r:Q}(O:0<r):lI (aX q h r O):=λ x y=>by
 let m:=aO q h
 let a:Q:=aa q y.1 m/aa q x.1 m
 have M:0< a:=kX y.2 x.2;let b:zS q:=y.1-a•x.1
 have j:aa q b m=0:=by have K:aa q x.1 m≠0:=ll x.2;simp[b,a,div_mul_cancel₀ _ K]
 let F:zS q->zS q:=λ z=>a•z+b
 let G:zS q->zS q:=λ z=>a⁻¹•(z-b)
 have B z:aa q (F z) m=a*aa q z m:=by simp[F,j]
 have R z:aa q (G z) m=a⁻¹*aa q z m:=by simp[G,j]
 let f:=fu h M b j
 refine⟨f,λ z u v=>?_,jo (by change a•x.1+(y.1-a•x.1)=y.1;abel)⟩
 have o:(zM f z:y8 q)=a•lF Q (zS q):=by
  have i:(Subtype.val:cM q h->zS q)∘f=F∘Subtype.val:=rfl;have d:zC q (Subtype.val:cM q h->zS q):=λ w=>gT (e:=ao q h) (gR (rfl:ao q h∈atlas _ _)) trivial;have L:=jL z ((d (f z)).mdifferentiableAt iN) (f.contMDiff.mdifferentiableAt iN);have k:zF F:=(jZ.const_smul a).add jY;have S:=jL z (k.contMDiff.mdifferentiableAt iN) ((d z).mdifferentiableAt iN)
  have A:zM F z.1=a•lF Q (zS q):=by
   refine jM.trans ?_;exact(((jO z.1).const_smul a).add (jP b z.1)).fderiv.trans
    (ij λ w=>by simp)
  rw[i]at L;ext w;have P:=gZ (L.symm.trans S) w;simp only[cr,A]at P;exact P
 have l:(aX q h r O).inner (f z) (zM f z u) (zM f z v)=(r/aa q (F z.1) m)^2*(a*(a*@inner Q (zS q) _ u v)):=by have H:=gZ o u;have J:=gZ o v;change(r/aa q (F z.1) m)^2*@inner Q (zS q) _ (zM f z u) (zM f z v)=_;rw[H,J];congr 1;exact(@real_inner_smul_left (zS q) _ _ u (a•v) a).trans (jG (a* · ) (@real_inner_smul_right (zS q) _ _ u v a))
 refine l.trans ?_
 change _=(r/aa q z.1 m)^2*@inner Q (zS q) _ u v;rw[B];have U:aa q z.1 m≠0:=z.2.ne';have D:=M.ne';field_simp[U,D]
abbrev aG(m:ℕ)(r:Q):={y:zS (m+1) // y∈sphere 0 r}
def ci(m:ℕ)(r:Q)(h:0<r)(d:Q)(i:d^2=1):aG m r:=⟨(aa (m+1)).symm (single (Fin.last m) (d*r)),by
 rw[i3,EuclideanSpace.norm_eq];simp[aa,mul_pow,i,sqrt_sq h.le]⟩
def bY(m:ℕ)(r d:Q)(y:zS (m+1)):zS m:=(aa m).symm λ i=>r*aa (m+1) y i.castSucc/(r-d*aa (m+1) y (Fin.last m))
def bg(m:ℕ)(r d:Q)(x:zS m):zS (m+1):=(aa (m+1)).symm (Fin.snoc (λ i=>2*r^2*aa m x i/(r^2+‖x‖^2)) (d*r*(‖x‖^2-r^2)/(r^2+‖x‖^2)))
lemma aT{k}(x:zS k):‖x‖^2=∑i,aa k x i^2:=by rw[EuclideanSpace.norm_eq,sq_sqrt (jE λ i _=>by positivity)];exact sc λ i=>lM _▸sq_abs _
lemma b0(k:ℕ):zF (λ x:zS k=>‖x‖^2):=by have:(λ x:zS k=>‖x‖^2)=λ x=>∑i,aa k x i^2:=funext aT;rw[this];exact ja λ i _=>(((cJ i).comp (aa k).toContinuousLinearMap).contDiff).pow 2
lemma fE{m}{r d:Q}(l:0<r)(o:d^2=1)(x:zS m):bg m r d x∈sphere (0:zS (m+1)) r:=by
 have k:0<r^2+‖x‖^2:=by positivity
 rw[i3,<-mb (ld _) l.le,aT,lZ];simp only[bg,h9,l3,l0];have h:(∑i:Fin m,(2*r^2*aa m x i/(r^2+‖x‖^2))^2)=4*r^4*‖x‖^2/(r^2+‖x‖^2)^2:=by rw[aT,ju,sum_div];exact sc λ i=>by rw[kV];ring
 rw[h,kV]
 have j:(d*r*(‖x‖^2-r^2))^2=r^2*(‖x‖^2-r^2)^2:=by
  calc
   (d*r*(‖x‖^2-r^2))^2=d^2*(r^2*(‖x‖^2-r^2)^2):=by ring
   _=_:=by rw[o,kt]
 rw[j];field_simp[k.ne'];ring
lemma fa{m}{r d:Q}(j:0<r)(i:d^2=1)(x:zS m):r-d*aa (m+1) (bg m r d x) (Fin.last m)≠0:=by
 have h:0<r^2+‖x‖^2:=by positivity
 simp only[bg,h9,l0];have:r-d*(d*r*(‖x‖^2-r^2)/(r^2+‖x‖^2))=2*r^3/(r^2+‖x‖^2):=by field_simp[h.ne'];rw[i];ring
 rw[this];positivity
lemma fj{m}{r d:Q}(k:0<r)(l:d^2=1)(x:zS m):bY m r d (bg m r d x)=x:=by
 have j:0<r^2+‖x‖^2:=by positivity
 apply(aa m).injective;ext i;simp only[bY,bg,h9,l3,l0];have h:r-d*(d*r*(‖x‖^2-r^2)/(r^2+‖x‖^2))=2*r^3/(r^2+‖x‖^2):=by field_simp[j.ne'];rw[l];ring
 rw[h];field_simp[j.ne',k.ne']
lemma cs{m}{r d:Q}(B:0<r)(v:d^2=1)(y:aG m r):r-d*aa (m+1) y.1 (Fin.last m)=0↔y=ci m r B d v:=by
 constructor
 · intro A
   have o:aa (m+1) y.1 (Fin.last m)=d*r:=by linear_combination-aa (m+1) y.1 (Fin.last m)*v-d*A
   have h:∑i:Fin (m+1),aa (m+1) y.1 i^2=r^2:=by rw[<-aT,i3.mp y.2]
   rw[lZ,o,kU,v,kt]at h;have l:∑i:Fin m,aa (m+1) y.1 i.castSucc^2=0:=by linarith
   have z(i:Fin m):aa (m+1) y.1 i.castSucc=0:=kG.mp ((jC λ j _=>kT _).mp l i (jF i));refine jo ((aa (m+1)).injective (funext λ k=>?_))
   refine Fin.lastCases ?_ ?_ k
   · simp[ci,o]
   · intro i;simp[ci,z i,Fin.castSucc_ne_last]
 · rintro rfl;simp[ci];linear_combination-r*v
lemma fp{m}{r d:Q}(o:0<r)(v:d^2=1)(y:aG m r)(J:y≠ci m r o d v):bg m r d (bY m r d y.1)=y.1:=by
 set t:=aa (m+1) y.1 (Fin.last m)
 have h:r-d*t≠0:=mt (cs o v y).mp J;have l:(∑i:Fin m,aa (m+1) y.1 i.castSucc^2)+t^2=r^2:=by have H:=jG ( · ^2) (i3.mp y.2);rwa[aT,lZ]at H
 have j:‖bY m r d y.1‖^2=r^2*(r+d*t)/(r-d*t):=by
  rw[aT];simp only[bY,h9,kV,kU,<-sum_div,<-ju];have B:∑i:Fin m,aa (m+1) y.1 i.castSucc^2=(r-d*t)*(r+d*t):=by linear_combination l+t^2*v
  rw[B];dsimp only[t]at h ⊢;field_simp[h]
 have D:r^2+‖bY m r d y.1‖^2=2*r^3/(r-d*t):=by rw[j];field_simp[h];ring
 have A:2*r^3/(r-d*t)≠0:=div_ne_zero (by positivity) h;apply(aa (m+1)).injective;ext k;refine Fin.lastCases ?_ ?_ k
 · simp only[bg,h9,l0,j]
   have z:r^2+r^2*(r+d*t)/(r-d*t)=2*r^3/(r-d*t):=by field_simp[h];ring
   rw[z];field_simp[h,o.ne']
   calc
    d*(r+d*t-(r-d*t))=2*d^2*t:=by ring
    _=2*t:=by rw[v];ring
 · intro i
   simp only[bg,h9,l3,D];simp only[bY,h9];change 2*r^2*(r*aa (m+1) y.1 i.castSucc/(r-d*t))/(2*r^3/(r-d*t))=_;field_simp[h,o.ne']
lemma b5(m:ℕ){r:Q}(l:0<r)(h:Q):zF (bg m r h):=by
 refine(aa (m+1)).symm.contDiff.comp (jU.mpr λ k=>?_)
 have j:zF (λ x:zS m=>r^2+‖x‖^2):=jY.add (b0 m);have d(x:zS m):r^2+‖x‖^2≠0:=by positivity
 refine Fin.lastCases ?_ ?_ k
 · simp only[l0]
   exact((jY.mul ((b0 m).sub jY)).div j d)
 · intro i;simp only[l3]
   exact((jY.mul (((cJ i).comp (aa m).toContinuousLinearMap).contDiff)).div j d)
lemma cH(m:ℕ)(r h:Q):zD (bY m r h) {y:zS (m+1) | r-h*aa (m+1) y (Fin.last m)≠0}:=by
 refine(aa m).symm.contDiff.comp_contDiffOn (jT.mpr λ i=>?_)
 have d k:zF (λ y:zS (m+1)=>aa (m+1) y k):=((cJ k).comp (aa (m+1)).toContinuousLinearMap).contDiff
 exact(jW.mul (d i.castSucc).contDiffOn).div
  (jW.sub (jW.mul (d (Fin.last m)).contDiffOn))
  λ y j=>j
def aD(m:ℕ){r:Q}(h:0<r)(d:Q)(i:d^2=1):zP (aG m r) (zS m)where
 toFun:=λ y=>bY m r d y.1
 invFun:=λ x=>⟨bg m r d x,fE h i x⟩
 source:={y | y≠ci m r h d i}
 target:=zU
 map_source':=λ _ _=>trivial
 map_target':=λ x _=>mt (cs h i _).mpr (fa h i x)
 left_inv':=λ y j=>jo (fp h i y j)
 right_inv':=λ x _=>fj h i x
 open_source:=isOpen_ne
 open_target:=lv
 continuousOn_toFun:=(cH m r d).continuousOn.comp
  ke.continuousOn λ y j=>mt (cs h i y).mp j
 continuousOn_invFun:=((b5 m h d).continuous.subtype_mk _).continuousOn
instance fR(m:ℕ)(r:Q)[Fact (0<r)]:gH (zS m) (aG m r)where
 atlas:={aD m Fact.out 1 (by norm_num),aD m Fact.out (-1) (by norm_num)}
 chartAt:=λ y=>open scoped Classical in
  if y≠ci m r Fact.out 1 (by norm_num)then
   aD m Fact.out 1 (by norm_num)
  else aD m Fact.out (-1) (by norm_num)
 mem_chart_source:=λ y=>by
  split_ifs with h
  · exact h
  · push Not at h;subst h;intro d
    have:=jI (jG (aa (m+1)) (jG Subtype.val d)) (Fin.last m);simp[ci]at this;linarith[(Fact.out:0<r)]
 chart_mem_atlas:=λ y=>by
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
instance fN(m:ℕ)(r:Q)[Fact (0<r)]:gI m (aG m r):=by
 have k:0< r:=Fact.out;refine {compatible:=λ{H J} l o=>?_}
 have A:∀(d h:Q) (j:d^2=1) (i:h^2=1),zD ((aD m k d j).symm≫ₕaD m k h i)
   ((aD m k d j).symm≫ₕaD m k h i).source:=by
  intro d h j i;exact(cH m r h).comp (b5 m k d).contDiffOn λ x K=>mt (cs k i _).mp K.2
 have z:∀(B:zP (zS m) (zS m)),zD B B.source->(contDiffPregroupoid ∞ (zK m)).property B B.source:=λ B D=>by simpa[contDiffPregroupoid]using D
 have v(d h:Q) (j:d^2=1) (i:h^2=1):(aD m k d j).symm≫ₕaD m k h i∈contDiffGroupoid ∞ (zK m):=mem_groupoid_of_pregroupoid.mpr ⟨z _ (A d h j i),z _ (by
  simpa only[OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]using A h d i j)⟩
 rcases l with rfl | rfl<;>rcases o with rfl | rfl<;>exact v _ _ _ _
lemma bu(m:ℕ)(r:Q)[Fact (0<r)]:ContMDiff (zK m) (zK (m+1)) ∞ (Subtype.val:aG m r->zS (m+1)):=by
 intro y
 let e:=chartAt (zS m) y
 have i:e∈atlas (zS m) (aG m r):=jK _ y
 have h:zF (Subtype.val∘e.symm):=by rcases i with d | d<;>(change e=_ at d;rw[d];exact b5 m Fact.out _)
 rw[me];exact⟨ke.continuousAt,h.contDiffAt.contDiffWithinAt⟩
lemma eI{m}(hm:2≤m){u v:zS m}(W:u≠0)(Y:v≠0):∃w:zS m,(∀t∈zJ,(1-t)•u+t•w≠0)∧(∀t∈zJ,(1-t)•w+t•v≠0):=by
 let i:Fin m:=⟨0,by omega⟩
 let d:Fin m:=⟨1,by omega⟩
 have D:i≠d:=by simp[i,d]
 have o:∀{a b:zS m},aa m a i*aa m b d≠aa m a d*aa m b i->∀t∈zJ,(1-t)•a+t•b≠0:=by
  intro a b j t V l;have M:(1-t)*aa m a i+t*aa m b i=0:=by simpa using jI (jG (aa m) l) i
  have O:(1-t)*aa m a d+t*aa m b d=0:=by simpa using jI (jG (aa m) l) d
  have hd:(1-t)*(aa m a i*aa m b d -
    aa m a d*aa m b i)=0:=by
   linear_combination aa m b d*M-aa m b i*O
  rcases kF.mp hd with A | S
  · have H:t=1:=by linarith
    subst H;simp only[kA,kv,kt,ky]at M O;exact j (by rw[M,O,kw,kw])
  · exact j (kD.mp S)
 by_cases j:aa m u i*aa m v d≠aa m u d*aa m v i
 · exact⟨u,λ t _=>by simpa[sub_smul,add_comm]using W,o j⟩
 push Not at j
 by_cases r:aa m u i^2+aa m u d^2≠0
 · let w:zS m:=(aa m).symm
    (single i (-aa m u d)+single d (aa m u i))
   have K:aa m w i= -aa m u d:=by simp[w,D.symm]
   have B:aa m w d=aa m u i:=by simp[w,D]
   refine⟨w,o (by rw[K,B];intro h;exact r (by linarith)),?_⟩;by_cases z:aa m v i^2+aa m v d^2≠0
   · refine o (by
      rw[K,B];intro h;have h1:aa m u i*(aa m v i^2+aa m v d^2)=0:=by linear_combination aa m v d*j-aa m v i*h
      have h2:aa m u d*(aa m v i^2+aa m v d^2)=0:=by linear_combination-aa m v i*j-aa m v d*h
      have P:=(kF.mp h1).resolve_right z;have R:=(kF.mp h2).resolve_right z;exact r (by rw[P,R];norm_num))
   · push Not at z
     have v0:aa m v i=0:=by nlinarith[kT (aa m v d)]
     have v1:aa m v d=0:=by nlinarith[kT (aa m v i)]
     intro t _ l;have M:(1-t)*(-aa m u d)=0:=by simpa[K,v0]using jI (jG (aa m) l) i
     have O:(1-t)*aa m u i=0:=by simpa[B,v1]using jI (jG (aa m) l) d
     by_cases A:1-t=0
     · have H:t=1:=by linarith
       subst H;simp at l;exact Y l
     · have R:=neg_eq_zero.mp ((kF.mp M).resolve_left A)
       have P:=(kF.mp O).resolve_left A;exact r (by rw[P,R];norm_num)
 · push Not at r
   have P:aa m u i=0:=by nlinarith[kT (aa m u d)]
   have R:aa m u d=0:=by nlinarith[kT (aa m u i)]
   let w:zS m:=if aa m v d≠0 then (aa m).symm (zQ i) else (aa m).symm (zQ d)
   have U:∀t∈zJ,(1-t)•u+t•w≠0:=λ t _ l=>by
    by_cases J:t=0
    · subst J;simp at l;exact W l
    · by_cases k:aa m v d≠0
      · have:=jI (jG (aa m) l) i
        simp[w,k,P,J]at this
      · have:=jI (jG (aa m) l) d
        push Not at k;simp[w,k,R]at this;exact J this
   refine⟨w,U,λ t V l=>?_⟩
   by_cases k:aa m v d≠0
   · exact o (by simp[w,k,D.symm]) t V l
   · push Not at k
     by_cases L:aa m v i≠0
     · exact o (by simp[w,k,D];exact L.symm) t V l
     · push Not at L
       have:=jI (jG (aa m) l) d;simp only[lr,lq,iW,iV,kk,k,kw,kx]at this;have B:aa m w d=1:=by simp[w,k]
       rw[B,ku]at this;have A:t=1:=by simp at this;linarith
       subst A;simp at l;exact Y l
lemma cm{m}(hm:2≤m)(r:Q)[Fact (0<r)]:gF (aG m r):=by
 have hr:0< r:=Fact.out;have h1:(1:Q)^2=1:=by norm_num
 have gb:(-1:Q)^2=1:=by norm_num
 let i0:Fin m:=⟨0,by omega⟩
 let nP:=ci m r hr 1 h1;let U:=ci m r hr (-1) gb
 let l:=aD m hr 1 h1;let eS:=aD m hr (-1) gb
 have c':l U=0:=(aa m).injective (funext λ i=>by simp[l,aD,bY,U,ci,Fin.castSucc_ne_last]);have gc:eS nP=0:=(aa m).injective (funext λ i=>by simp[eS,aD,bY,nP,ci,Fin.castSucc_ne_last]);have V:nP≠U:=λ h=>by have:=jI (jG (aa (m+1)) (jG Subtype.val h)) (Fin.last m);simp[nP,U,ci]at this;linarith
 let b3:∀(e:zP (aG m r) (zS m)),e.target=zU->∀u v:zS m,Path (e.symm u) (e.symm v):=λ e ht u v=>{
  toFun:=λ t=>e.symm ((1-(t:Q))•u+(t:Q)•v)
  continuous_toFun:=e.continuousOn_invFun.comp_continuous
   (((j7.sub ke).smul j7).add (ke.smul j7)) λ _=>ht.symm▸trivial
  source':=by simp
  target':=by simp}
 have J:∀(e:zP (aG m r) (zS m))
   (ht:e.target=zU) {a b:aG m r} (L O:Path a b),
   (∀s,L s∈e.source)->(∀s,O s∈e.source)->L.Homotopic O:=
  λ e ht {_ _} L O b2 c5=>⟨{
   toContinuousMap:=⟨λ Y=>e.symm ((1-(Y.1:Q))•e (L Y.2)+(Y.1:Q)•e (O Y.2)),e.continuousOn_invFun.comp_continuous
    (((j7.sub (ke.comp kf)).smul (e.continuousOn_toFun.comp_continuous (L.continuous.comp kg) λ Y=>b2 Y.2)).add ((ke.comp kf).smul (e.continuousOn_toFun.comp_continuous (O.continuous.comp kg) λ Y=>c5 Y.2))) λ _=>ht.symm▸trivial⟩
   map_zero_left:=λ s=>by simpa using e.left_inv (b2 s)
   map_one_left:=λ s=>by simpa using e.left_inv (c5 s)
   prop':=λ t s hs=>by
    rcases hs with rfl | rfl
    · simpa[<-add_smul]using e.left_inv (b2 0)
    · simpa[<-add_smul]using e.left_inv (b2 1)}⟩
 have cb:∀{a b:aG m r} (ha:a≠U) (hb:b≠U) (j:Path a b),∃q:Path a b,(∀s,q s≠U)∧j.Homotopic q:=by
  intro a b ha hb j
  obtain⟨δ,ho,hi⟩:=Metric.uniformContinuous_iff.mp
   (CompactSpace.uniformContinuous_of_continuous j.continuous) r hr
  obtain⟨c3,hN⟩:=exists_nat_one_div_lt ho;have hp:(0:Q)<(c3:Q)+1:=by positivity
  let M:=c3+1
  have d1:(0:Q)<(M:Q):=by dsimp only[M];exact_mod_cast Nat.succ_pos c3
  let d:ℕ->gO:=λ k=>⟨min ((k:Q)/(M:Q)) 1,le_min (by positivity) li,k7 _ _⟩
  have e2:d 0=0:=jo (by simp[d]);have e3:d M=1:=jo (by dsimp only[d];rw[div_self d1.ne',min_self];rfl)
  have b':∀k<M,∀u:gO,dist (j ⟨(1-(u:Q))*(d k:Q)+(u:Q)*(d (k+1):Q),by nlinarith[u.2.1,u.2.2,(d k).2.1,(d (k+1)).2.1],by nlinarith[u.2.1,u.2.2,(d k).2.2,(d (k+1)).2.2]⟩) (j (d k))< r:=by
   intro k hk u;apply hi;have h3:((k+1:ℕ):Q)≤(M:Q):=by exact_mod_cast hk
   have h1:(d k:Q)=(k:Q)/(M:Q):=min_eq_left ((div_le_one d1).mpr (by exact_mod_cast le_of_lt hk));have h2:(d (k+1):Q)=((k+1:ℕ):Q)/(M:Q):=min_eq_left ((div_le_one d1).mpr h3);change |((1-(u:Q))*(d k:Q)+(u:Q)*(d (k+1):Q))-(d k:Q)| <δ;have g':(1-(u:Q))*(d k:Q)+(u:Q)*(d (k+1):Q)-(d k:Q)=(u:Q)/(M:Q):=by rw[h1,h2];push_cast;field_simp[d1.ne'];ring
   rw[g',lb (div_nonneg u.2.1 d1.le)];exact lp (mo u.2.2 d1.le) (by simpa[M]using hN)
  have K:∀y z:aG m r,dist y z<r->
    |aa (m+1) y.1 (Fin.last m)-aa (m+1) z.1 (Fin.last m)| < r:=by
   intro y z hd;have ep: |aa (m+1) (y.1-z.1) (Fin.last m)| ≤‖y.1-z.1‖:=by rw[<-sq_le_sq₀ (abs_nonneg _) (ld _),sq_abs,aT];exact lU (λ i _=>kT _) (jF _)
   simpa[map_sub]using lp ep hd
  let e0:zS m:=(aa m).symm (single i0 r)
  have gX:e0≠0:=λ h0=>hr.ne' (by simpa[e0]using jI (jG (aa m) h0) i0);let q0:=l.symm e0
  have cz:q0≠U:=λ h=>gX (by
   simpa[q0,c',l.right_inv trivial]using jG l h)
  have ev:q0≠nP:=l.map_target trivial;let R:aG m r->aG m r:=λ y=>open scoped Classical in if y=U then q0 else y
  have c0 y:R y≠U:=by dsimp only[R];split_ifs with h;exact cz;exact h
  let W:∀y:aG m r,Path y (R y):=λ y=>open scoped Classical in
   if hy:y=U then
    ((b3 l rfl 0 e0).cast (by rw[hy,<-c',l.left_inv V.symm]) (by simp[R,hy,q0]))
   else (Path.refl y).cast rfl (by simp[R,hy])
  have ca:∀y:aG m r,y≠nP->∀s,W y s≠nP:=λ y hy s=>by
   by_cases h:y=U
   · simp only[W,mg h,Path.cast_coe];exact l.map_target trivial
   · simp only[W,mh h,Path.cast_coe,Path.refl_apply];exact hy
  let D:∀k,Path a (j (d k)):=λ k=>{
   toFun:=λ s=>j ⟨(s:Q)*(d k:Q),kZ s.2.1 (d k).2.1,lV s.2.2 (d k).2.1 (d k).2.2⟩
   continuous_toFun:=j.continuous.comp (jc (ke.mul j7) _)
   source':=by simp[j.source]
   target':=by simp}
  let sub:∀k,Path (j (d k)) (j (d (k+1))):=λ k=>{
   toFun:=λ u=>j ⟨(1-(u:Q))*(d k:Q)+(u:Q)*(d (k+1):Q),by nlinarith[u.2.1,u.2.2,(d k).2.1,(d (k+1)).2.1],by nlinarith[u.2.1,u.2.2,(d k).2.2,(d (k+1)).2.2]⟩
   continuous_toFun:=j.continuous.comp (jc (((j7.sub ke).mul j7).add (ke.mul j7)) _)
   source':=by simp
   target':=by simp}
  have a' k:((D k).trans (sub k)).Homotopic (D (k+1)):=by
   let p1:Path (0:gO) (d k):={
    toFun:=λ s=>⟨(s:Q)*(d k:Q),kZ s.2.1 (d k).2.1,lV s.2.2 (d k).2.1 (d k).2.2⟩
    continuous_toFun:=jc (ke.mul j7) _
    source':=jo (by simp)
    target':=jo (by simp)}
   let p2:Path (d k) (d (k+1)):={
    toFun:=λ u=>⟨(1-(u:Q))*(d k:Q)+(u:Q)*(d (k+1):Q),by nlinarith[u.2.1,u.2.2,(d k).2.1,(d (k+1)).2.1],by nlinarith[u.2.1,u.2.2,(d k).2.2,(d (k+1)).2.2]⟩
    continuous_toFun:=jc
     (((j7.sub ke).mul j7).add (ke.mul j7)) _
    source':=jo (by simp)
    target':=jo (by simp)}
   let p3:Path (0:gO) (d (k+1)):={
    toFun:=λ s=>⟨(s:Q)*(d (k+1):Q),kZ s.2.1 (d (k+1)).2.1,lV s.2.2 (d (k+1)).2.1 (d (k+1)).2.2⟩
    continuous_toFun:=jc (ke.mul j7) _
    source':=jo (by simp)
    target':=jo (by simp)}
   have hI:(p1.trans p2).Homotopic p3:=⟨{
    toContinuousMap:=⟨λ Y=>⟨(1-(Y.1:Q))*((p1.trans p2) Y.2:Q)+(Y.1:Q)*(p3 Y.2:Q),by nlinarith[Y.1.2.1,Y.1.2.2,((p1.trans p2) Y.2).2.1,(p3 Y.2).2.1],by nlinarith[Y.1.2.1,Y.1.2.2,((p1.trans p2) Y.2).2.2,(p3 Y.2).2.2]⟩,jc
     (((j7.sub (ke.comp kf)).mul (ke.comp ((p1.trans p2).continuous.comp kg))).add ((ke.comp kf).mul (ke.comp (p3.continuous.comp kg)))) _⟩
    map_zero_left:=λ s=>jo (by simp)
    map_one_left:=λ s=>jo (by simp)
    prop':=λ t s hs=>by rcases hs with rfl | rfl<;>exact jo (by simp[p1,p2,p3];try ring)}⟩
   have d4:=hI.map (ContinuousMap.mk j j.continuous)
   have ef:(p1.trans p2).map j.continuous=((D k).trans (sub k)).cast j.source rfl:=by ext s;simp only[Path.map_coe,Path.cast_coe,comp_apply,lO];split_ifs<;>rfl
   have ei:p3.map j.continuous=(D (k+1)).cast j.source rfl:=by ext s;rfl
   rw[ef,ei]at d4;rcases d4 with⟨H⟩
   exact⟨{
    toContinuousMap:=H.toContinuousMap
    map_zero_left:=H.map_zero_left
    map_one_left:=H.map_one_left
    prop':=λ t s hs=>H.prop' t s hs}⟩
  have b1:∀k<M,∃sg:Path (R (j (d k))) (R (j (d (k+1)))),(∀s,sg s≠U)∧(((W (j (d k))).symm.trans (sub k)).trans (W (j (d (k+1))))).Homotopic sg:=by
   intro k hk;by_cases ep:aa (m+1) (j (d k)).1 (Fin.last m)≤0
   · have c1:∀u,sub k u≠nP:=λ u h=>by
      have hd:=K (sub k u) (j (d k)) (b' k hk u);rw[h]at hd;simp only[nP,ci,h9,Pi.single_eq_same,kt]at hd;have:=(abs_lt.mp hd).1;have:=(abs_lt.mp hd).2;linarith
     have h4:j (d k)≠nP:=by simpa using c1 0
     have el:j (d (k+1))≠nP:=by simpa using c1 1
     let α:=((W (j (d k))).symm.trans (sub k)).trans (W (j (d (k+1))))
     have o s:α s≠nP:=by
      dsimp only[α];rw[lO];split_ifs
      · rw[lO]
        split_ifs
        · exact ca _ h4 _
        · exact c1 _
      · exact ca _ el _
     have fz:R (j (d k))≠nP:=by simpa using o 0
     have g1:R (j (d (k+1)))≠nP:=by simpa using o 1
     let u0:=l (R (j (d k)));let u1:=l (R (j (d (k+1))))
     have hg:u0≠0:=λ h0=>c0 (j (d k)) (by
      rw[<-l.left_inv fz,show l (R (j (d k)))=l U from h0.trans c'.symm,l.left_inv V.symm])
     have hh:u1≠0:=λ h0=>c0 (j (d (k+1))) (by
      rw[<-l.left_inv g1,show l (R (j (d (k+1))))=l U from h0.trans c'.symm,l.left_inv V.symm])
     obtain⟨w,hl,hn⟩:=eI hm hg hh;let sg:=((b3 l rfl u0 w).trans (b3 l rfl w u1)).cast (l.left_inv fz).symm (l.left_inv g1).symm
     have d' s:sg s≠nP:=by
      simp only[sg,Path.cast_coe,lO]
      split_ifs<;>exact l.map_target trivial
     have e1:∀s,sg s≠U:=λ s h=>by
      have he:l (sg s)=0:=h▸c';simp only[sg,Path.cast_coe,lO]at he;split_ifs at he
      · refine hl (2*(s:Q)) ⟨by linarith[s.2.1],by linarith⟩ ?_
        change l (l.symm _)=0 at he;rwa[l.right_inv trivial]at he
      · refine hn (2*(s:Q)-1) ⟨by linarith,by linarith[s.2.2]⟩ ?_
        change l (l.symm _)=0 at he;rwa[l.right_inv trivial]at he
     exact⟨sg,e1,J l rfl α sg o d'⟩
   · push Not at ep
     have c2:∀u,sub k u≠U:=λ u h=>by have hd:=K (sub k u) (j (d k)) (b' k hk u);rw[h]at hd;simp only[U,ci,h9,Pi.single_eq_same,kH,kt]at hd;have:=(abs_lt.mp hd).1;have:=(abs_lt.mp hd).2;linarith
     have em:j (d k)≠U:=by simpa using c2 0
     have cd:j (d (k+1))≠U:=by simpa using c2 1
     let sg:Path (R (j (d k))) (R (j (d (k+1)))):=(sub k).cast (by simp[R,em]) (by simp[R,cd])
     refine⟨sg,λ s=>c2 s,?_⟩
     have ec:W (j (d k))=(Path.refl _).cast rfl (by simp[R,em]):=mh em;have gm:W (j (d (k+1)))=(Path.refl _).cast rfl (by simp[R,cd]):=mh cd
     have hq:lG
       (((W (j (d k))).symm.trans (sub k)).trans (W (j (d (k+1)))))=
       lG sg:=by
      have:∀(x y x' y':aG m r) (hx:x'=x) (hy:y'=y) (p:Path x y),lG
         ((((Path.refl x).cast rfl hx).symm.trans p).trans ((Path.refl y).cast rfl hy))=
        lG (p.cast hx hy):=by
       rintro _ _ x y rfl rfl p
       exact je.mpr
        ((Path.Homotopic.refl_trans p).hcomp (Path.Homotopic.refl _)|>.trans (Path.Homotopic.trans_refl p))
      rw[ec,gm];exact this _ _ _ _ _ _ (sub k)
     exact je.mp hq
  have ej:∀k≤M,∃q:Path a (R (j (d k))),(∀s,q s≠U)∧((D k).trans (W (j (d k)))).Homotopic q:=by
   intro k;induction k with
   | zero=>
    intro _
    have cc:j (d 0)=a:=by rw[e2];exact j.source
    have f':j (d 0)≠U:=by rwa[cc]
    refine⟨(Path.refl a).cast rfl (by simp[R,ha,cc]),λ _=>ha,?_⟩
    have hc:D 0=(Path.refl a).cast rfl cc:=by ext s;simp[D,e2]
    have ec:W (j (d 0))=(Path.refl _).cast rfl (by simp[R,f']):=mh f'
    have:∀(x y z:aG m r) (ea:y=x) (eb:z=y),(((Path.refl x).cast rfl ea).trans ((Path.refl y).cast rfl eb)).Homotopic
      ((Path.refl x).cast rfl (eb.trans ea)):=by
     rintro x _ _ rfl rfl;exact Path.Homotopic.refl_trans _
    rw[hc,ec];exact this _ _ _ _ _
   | succ k ih=>
    intro hk
    obtain⟨qk,ez,ey⟩:=ih (Nat.le_of_succ_le hk);obtain⟨sg,f1,e'⟩:=b1 k hk
    refine⟨qk.trans sg,λ s=>by simp only[lO];split_ifs<;>[exact ez _;exact f1 _],?_⟩
    apply je.mp
    calc
     lG ((D (k+1)).trans (W (j (d (k+1)))))
      =lG (((D k).trans (sub k)).trans (W (j (d (k+1))))):=je.mpr ((a' k).symm.hcomp (Path.Homotopic.refl _))
     _=lG
       (((D k).trans (W (j (d k)))).trans
        (((W (j (d k))).symm.trans (sub k)).trans (W (j (d (k+1)))))):=by
      set P:=lG (D k)
      set B:=lG (W (j (d k)))
      set S:=lG (sub k)
      set B':=lG (W (j (d (k+1))))
      change(P.trans S).trans B'=(P.trans B).trans ((B.symm.trans S).trans B');rw[<-jd (P.trans B),<-jd (P.trans B),jd P B B.symm,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]
     _=lG (qk.trans sg):=je.mpr (ey.hcomp e')
  obtain⟨qM,ew,dq⟩:=ej M ln;have c4:j (d M)=b:=by rw[e3];exact j.target
  have ga:j (d M)≠U:=by rwa[c4]
  refine⟨qM.cast rfl (by simp[R,hb,c4]),λ s=>ew s,?_⟩
  have hf:D M=j.cast rfl c4:=by ext s;simp[D,e3]
  have gN:W (j (d M))=(Path.refl _).cast rfl (by simp[R,ga]):=mh ga;have:∀(x y z:aG m r) (ea:y=x) (eb:z=y) (p:Path a x) (q:Path a z),((p.cast rfl ea).trans ((Path.refl y).cast rfl eb)).Homotopic q->p.Homotopic (q.cast rfl (ea.symm.trans eb.symm)):=by rintro x _ _ rfl rfl p q h;exact(Path.Homotopic.trans_refl p).symm.trans h
  rw[hf,gN]at dq;exact this _ _ _ c4 _ j qM dq
 have es:PathConnectedSpace (aG m r):={
  nonempty:=⟨nP⟩
  joined:=λ x y=>by
   have hj z:Joined U z:=by
    by_cases hz:z≠nP
    · exact⟨(b3 l rfl 0 (l z)).cast (by rw[<-c',l.left_inv V.symm]) (l.left_inv hz).symm⟩
    · push Not at hz;subst hz
      let e0:=(aa m).symm (single i0 r)
      have hq:eS.symm e0≠nP:=λ he=>hr.ne' (by
       have:=jG eS he;rw[eS.right_inv trivial,gc]at this;simpa[e0]using jI (jG (aa m) this) i0)
      exact⟨((b3 l rfl 0 (l (eS.symm e0))).cast (by rw[<-c',l.left_inv V.symm])
       (l.left_inv hq).symm).trans ((b3 eS rfl e0 0).cast rfl (by rw[<-gc,eS.left_inv V]))⟩
   exact(hj x).symm.trans (hj y)}
 refine @simply_connected_iff_paths_homotopic' (aG m r) _|>.mpr ⟨es,λ{a b} L O=>?_⟩
 obtain⟨α⟩:=es.joined nP a;obtain⟨β⟩:=es.joined b nP;obtain⟨f2,dv,b2⟩:=cb V V ((α.trans L).trans β);obtain⟨ft,dP,c5⟩:=cb V V ((α.trans O).trans β);have dp:=je.mpr (b2.trans ((J eS rfl f2 ft dv dP).trans c5.symm));apply je.mp;set A:=lG α
 set B:=lG β
 set d2:=lG L
 set d3:=lG O
 change(A.trans d2).trans B=(A.trans d3).trans B at dp;have b4(P:Path.Homotopic.Quotient a b):A.symm.trans (((A.trans P).trans B).trans B.symm)=P:=by rw[jd (A.trans P) B B.symm,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl,<-jd A.symm A P,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]
 exact(b4 d2).symm.trans ((dp▸rfl:_=_).trans (b4 d3))
instance fY(m:ℕ)(r:Q)[Fact (0<r)][h:Nonempty (Fin m)]:gD (aG m r):=by
 have D:0< r:=Fact.out;obtain⟨O⟩:=h;have M:(1:Q)^2=1:=by norm_num
 have v:(-1:Q)^2=1:=by norm_num
 let j:=aD m D 1 M;let d:=aD m D (-1) v
 let l:=ci m r D (-1) v;let k:=ci m r D 1 M
 have B:k≠l:=λ K=>by have:=jI (jG (aa (m+1)) (jG Subtype.val K)) (Fin.last m);simp[k,l,ci]at this;linarith
 have H:j l=0:=(aa m).injective (funext λ i=>by simp[j,aD,bY,l,ci,Fin.castSucc_ne_last]);have A:d k=0:=(aa m).injective (funext λ i=>by simp[d,aD,bY,k,ci,Fin.castSucc_ne_last])
 have:PathConnectedSpace (aG m r):=by
  refine {nonempty:=⟨l⟩,joined:=λ x y=>?_}
  suffices hj:∀z,Joined l z from(hj x).symm.trans (hj y)
  intro y
  have o:∀z,z≠k->Joined l z:=λ z R=>⟨{
   toFun:=λ t=>j.symm ((t:Q)•j z)
   continuous_toFun:=j.continuousOn_invFun.comp_continuous
    (ke.smul j7) λ _=>trivial
   source':=by simpa[<-H]using j.left_inv B.symm
   target':=by simpa using j.left_inv R}⟩
  by_cases L:y≠k
  · exact o y L
  · push Not at L;subst L
    let J:=(aa m).symm (single O r)
    have P:d.symm J≠k:=λ K=>by have:=jG d K;rw[d.right_inv trivial,A]at this;simpa[J,D.ne']using jI (jG (aa m) this) O
    exact(o _ P).trans ⟨{
     toFun:=λ t=>d.symm ((1-(t:Q))•J)
     continuous_toFun:=d.continuousOn_invFun.comp_continuous
      ((j7.sub ke).smul j7) λ _=>trivial
     source':=by simp
     target':=by simpa[<-A]using d.left_inv B}⟩
 infer_instance
lemma cn{m}{r d:Q}(hr:0<r)(hs:d^2=1)(x u v:zS m):@inner Q (zS (m+1)) _ (fderiv Q (bg m r d) x u) (fderiv Q (bg m r d) x v)=(2*r^2/(r^2+‖x‖^2))^2*@inner Q (zS m) _ u v:=by
 set D:=r^2+‖x‖^2
 have H:0< D:=by positivity
 have M:lz (λ z:zS m=>‖z‖^2) ((2:Q)•innerSL Q x) x:=by have:(λ z:zS m=>‖z‖^2)=λ z=>∑i,aa m z i^2:=funext aT;rw[this];have R:=i7 λ i (_:i∈univ)=>((hasDerivAt_pow 2 (aa m x i)).comp_hasFDerivAt x ((cJ i).comp (aa m).toContinuousLinearMap).hasFDerivAt);refine R.congr_fderiv ?_;ext w;simp[aa,inner_eq_star_dotProduct,dotProduct,mul_sum,mul_assoc,mul_comm]
 have L:lz (λ z:zS m=>r^2+‖z‖^2) ((2:Q)•innerSL Q x) x:=((jP (r^2) x).add M).congr_fderiv (ky _)
 have l(i:Fin m):fderiv Q (λ z=>aa (m+1) (bg m r d z) i.castSucc) x=(2*r^2/D^2)•(D•((cJ i).comp
   (aa m).toContinuousLinearMap) -
   (2*aa m x i)•innerSL Q x):=by
  have P:lz (λ z:zS m=>2*r^2*aa m z i)
    ((2*r^2)•((cJ i).comp (aa m).toContinuousLinearMap)) x:=
   (((cJ i).comp (aa m).toContinuousLinearMap).hasFDerivAt (x:=x)).const_mul (2*r^2)
  have B:(λ z=>aa (m+1) (bg m r d z) i.castSucc)=λ z=>(2*r^2*aa m z i)*(r^2+‖z‖^2)⁻¹:=funext λ z=>by simp[bg,div_eq_mul_inv]
  have hq:=P.mul ((lX H.ne').comp_hasFDerivAt x L);rw[B];refine hq.fderiv.trans ?_
  ext w;change(2*r^2*aa m x i)*(-(D^2)⁻¹*(2*@inner Q (zS m) _ x w))+(D)⁻¹*(2*r^2*aa m w i)=(2*r^2/D^2)*(D*aa m w i-2*aa m x i*@inner Q (zS m) _ x w);field_simp[H.ne'];ring
 have o:fderiv Q (λ z=>aa (m+1) (bg m r d z) (Fin.last m)) x=(4*d*r^3/D^2)•innerSL Q x:=by
  have B:(λ z=>aa (m+1) (bg m r d z) (Fin.last m))=λ z=>(d*r*(‖z‖^2-r^2))*(r^2+‖z‖^2)⁻¹:=funext λ z=>by simp[bg,div_eq_mul_inv]
  have Y:=((M.sub (jP (r^2) x)).const_mul (d*r)).mul ((lX H.ne').comp_hasFDerivAt x L);rw[B];refine Y.fderiv.trans ?_
  ext w;change(d*r*(‖x‖^2-r^2))*(-(D^2)⁻¹*(2*@inner Q (zS m) _ x w))+(D)⁻¹*(d*r*(2*@inner Q (zS m) _ x w-0))=(4*d*r^3/D^2)*@inner Q (zS m) _ x w;have h:D=r^2+‖x‖^2:=rfl;field_simp[H.ne'];rw[h];ring
 have K w k:aa (m+1) (fderiv Q (bg m r d) x w) k=fderiv Q (λ z=>aa (m+1) (bg m r d z) k) x w:=by
  let pk:=(cJ k).comp (aa (m+1)).toContinuousLinearMap
  exact(gZ (pk.hasFDerivAt.comp x ((b5 m hr d).differentiable iN x).hasFDerivAt).fderiv w).symm
 have O(a b:zS (m+1)):@inner Q (zS (m+1)) _ a b=∑k,aa (m+1) a k*aa (m+1) b k:=by simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
 have j(a b:zS m):@inner Q (zS m) _ a b=∑i,aa m a i*aa m b i:=by simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
 rw[O,lZ];simp only[K,l,o,g0,FunLike.coe_sub,ContinuousLinearMap.coe_comp,comp_apply,ic,ia,iV,iX,kk,l8]
 have J:(∑i:Fin m,(2*r^2/D^2*(D*aa m u i-2*aa m x i*inner Q (x) (u)))*(2*r^2/D^2*(D*aa m v i-2*aa m x i*inner Q (x) (v))))=(2*r^2/D^2)^2*(D^2*inner Q (u) (v)-4*D*inner Q (x) (u)*inner Q (x) (v)+4*‖x‖^2*inner Q (x) (u)*inner Q (x) (v)):=by
  have S:=(j u v).symm;have U:=(j x u).symm;have V:=(j x v).symm;have W:=(aT x).symm;trans (2*r^2/D^2)^2*(D^2*(∑i,aa m u i*aa m v i) - 2*D*inner Q (x) (v)*(∑i,aa m x i*aa m u i) - 2*D*inner Q (x) (u)*(∑i,aa m x i*aa m v i)+4*inner Q (x) (u)*inner Q (x) (v)*(∑i,aa m x i^2))
  · simp only[kp,kr,ju,<-jw,<-jx]
    exact sc λ i=>by ring
  · rw[S,U,V,W];ring
 rw[J];have h:D=r^2+‖x‖^2:=rfl;have A:(4*d*r^3/D^2*inner Q (x) (u))*(4*d*r^3/D^2*inner Q (x) (v))=16*r^6/D^4*inner Q (x) (u)*inner Q (x) (v):=by field_simp[H.ne'];rw[hs];ring
 rw[A];field_simp[H.ne'];rw[h];ring
lemma bA{m}{r d:Q}[Fact (0<r)](i:d^2=1)(j:aD m Fact.out d i∈atlas (zS m) (aG m r))(x u:zS m):mfderiv (zK m) (zK (m+1)) (Subtype.val:aG m r->zS (m+1)) ((aD m Fact.out d i).symm x) (zM (aD m Fact.out d i).symm x u)=fderiv Q (bg m r d) x u:=by
 have h:=jL x ((bu m r _).mdifferentiableAt iN)
  ((gS (gR j) trivial ).mdifferentiableAt iN)
 exact(gZ h u).symm.trans (by rw[jM];rfl)
def a5(m:ℕ)(r:Q)[Fact (0<r)]:zR m (aG m r)where
 inner:=λ y=>let H:=(mfderiv (zK m) (zK (m+1)) (Subtype.val:aG m r->zS (m+1)) y
   ).toLinearMap
  (innerₗ (zS (m+1))).compl₁₂ H H
 symm:=λ y u v=>@real_inner_comm (zS (m+1)) _ _ (mfderiv (zK m) (zK (m+1)) Subtype.val y v) (mfderiv (zK m) (zK (m+1)) Subtype.val y u)
 pos:=λ y v W=>(@real_inner_self_pos (zS (m+1)) _ _ (mfderiv (zK m) (zK (m+1)) Subtype.val y v)).mpr λ S=>W<|by
  let e:=chartAt (zS m) y
  have B:e∈atlas (zS m) (aG m r):=jK _ y;have o:y∈e.source:=jJ _ y
  have A:∀w,zM e.symm (e y) (zM e y w)=w:=λ w=>by
   have R:=gZ (jL y
    ((gS (gR B) (e.map_source o)).mdifferentiableAt iN)
    ((gT (gR B) o ).mdifferentiableAt iN)) w
   have M:e.symm∘e=ᶠ[z0 y] id:=g2 (e.open_source.mem_nhds o) λ z Y=>e.left_inv Y;rw[M.mfderiv_eq,jN]at R;exact R.symm
  let u:=zM e y v
  have L:@inner Q (zS (m+1)) _
    (mfderiv (zK m) (zK (m+1)) Subtype.val (e.symm (e y)) (zM e.symm (e y) u))
    (mfderiv (zK m) (zK (m+1)) Subtype.val (e.symm (e y)) (zM e.symm (e y) u))=0:=by
   have U:=e.left_inv o;have V:=A v;have:∀(q:aG m r) (hq:q=y) (w:zS m),w=v->@inner Q (zS (m+1)) _ (mfderiv (zK m) (zK (m+1)) Subtype.val q w) (mfderiv (zK m) (zK (m+1)) Subtype.val q w)=0:=by rintro _ rfl _ rfl;rw[S];exact @inner_zero_left Q (zS (m+1)) _ _ _ _
   exact this _ U _ V
  have l:0< r:=Fact.out
  have P:u=0:=by
   have i:∀(s:Q) (k:s^2=1),e=aD m l s k->u=0:=λ s k K=>by
    have j:aD m l s k∈atlas (zS m) (aG m r):=K▸B
    have J:@inner Q (zS (m+1)) _ (mfderiv (zK m) (zK (m+1)) Subtype.val ((aD m l s k).symm (e y))
     (zM (aD m l s k).symm (e y) u))
     (mfderiv (zK m) (zK (m+1)) Subtype.val ((aD m l s k).symm (e y))
     (zM (aD m l s k).symm (e y) u))=0:=K▸L
    rw[bA k j (e y) u,cn l k (e y) u u]at J;have D:0<(2*r^2/(r^2+‖e y‖^2))^2:=by positivity
    exact inner_self_eq_zero.mp ((kF.mp J).resolve_left D.ne')
   rcases B with h | h;exact i 1 _ h;exact i (-1) _ h
  rw[<-A v];change zM e.symm (e y) u=0;rw[P,ls]
 smooth:=λ e B u v=>by
  have l:0< r:=Fact.out
  have O:zD (λ y:zS m=>(2*r^2/(r^2+‖y‖^2))^2*@inner Q (zS m) _ u v) zU:=(((jW.div (jW.add (b0 m).contDiffOn)
   λ y _=>by positivity).pow 2).mul jW)
  have i:∀(s:Q) (k:s^2=1)
    (j:aD m l s k∈atlas (zS m) (aG m r)),
    e=aD m l s k->zD (λ y=>(innerₗ (zS (m+1))).compl₁₂ (mfderiv (zK m) (zK (m+1)) Subtype.val (e.symm y)).toLinearMap (mfderiv (zK m) (zK (m+1)) Subtype.val (e.symm y)).toLinearMap
     (zM e.symm y u) (zM e.symm y v)) e.target:=by
   rintro s k j rfl;refine O.congr λ y _=>?_
   change @inner Q (zS (m+1)) _ (mfderiv (zK m) (zK (m+1)) Subtype.val _ (zM _ y u)) (mfderiv (zK m) (zK (m+1)) Subtype.val _ (zM _ y v))=_;rw[bA k j,bA k j,cn l k]
  rcases B with h | h
  · exact i 1 (by norm_num) (Or.inl rfl) h
  · exact i (-1) (by norm_num) (Or.inr rfl) h
lemma eJ{m}{r:Q}[Fact (0<r)]{e:zP (aG m r) (zS m)}(D:e∈atlas (zS m) (aG m r))(x:ai m):ac (a5 m r) e x=am (λ z=>log (2*r^2)-log (r^2+∑a,z a^2)) (λ _=>1) x:=by
 have o:0< r:=Fact.out;have B:0<r^2+∑a,x a^2:=kY (kS o) (jE λ _ _=>kT _);have A:‖(aa m).symm x‖^2=∑a,x a^2:=by simp[aT]
 have v:exp (2*(log (2*r^2)-log (r^2+∑a,x a^2)))=(2*r^2/(r^2+∑a,x a^2))^2:=by rw[<-Real.log_div (by positivity) B.ne',ko,Real.exp_mul,exp_log (kX (by positivity) B)];norm_cast
 ext i j
 have l:∀(s:Q) (k:s^2=1)
   (d:aD m o s k∈atlas (zS m) (aG m r)),
   e=aD m o s k->ac (a5 m r) e x i j=am (λ z=>log (2*r^2)-log (r^2+∑a,z a^2)) (λ _=>1) x i j:=by
  rintro s k d rfl
  change @inner Q (zS (m+1)) _
   (mfderiv (zK m) (zK (m+1)) Subtype.val ((aD m o s k).symm ((aa m).symm x)) (zM (aD m o s k).symm ((aa m).symm x) ((aa m).symm (zQ i))))
   (mfderiv (zK m) (zK (m+1)) Subtype.val ((aD m o s k).symm ((aa m).symm x)) (zM (aD m o s k).symm ((aa m).symm x) ((aa m).symm (zQ j))))=_
  rw[bA k d,bA k d,cn o k,A];simp only[am,iB,iD,kk,v];congr 1;simp[aa,inner_eq_star_dotProduct,dotProduct,single_apply,eq_comm]
 rcases D with h | h
 · exact l 1 (by norm_num) (Or.inl rfl) h
 · exact l (-1) (by norm_num) (Or.inr rfl) h
lemma dV{m}{r:Q}[Fact (0<r)]{e:zP (aG m r) (zS m)}(he:e∈atlas (zS m) (aG m r))(x:ai m)(l i j k:Fin m):aq (ac (a5 m r) e) x l i j k=(r^2)⁻¹*((if l=i then 1 else 0)*ac (a5 m r) e x j k-(if l=j then 1 else 0)*ac (a5 m r) e x i k):=by
 have hr:0< r:=Fact.out;let D:y7 m:=λ z=>r^2+∑a,z a^2
 have h z:0<D z:=kY (kS hr) (jE λ _ _=>kT _);let u:y7 m:=λ z=>log (2*r^2)-log (D z)
 have O:=funext (eJ he);have hu:zD u zU:=jW.sub<|((jW.add (i9 λ a _=>((cJ a).contDiff.contDiffOn).pow 2)).log λ z _=>(h z).ne')
 have J(z:ai m):lz D (∑c,(2*z c)•cJ c) z:=by
  refine((jP (r^2) z).add (i7 λ c (_:c∈univ)=>(hasDerivAt_pow 2 (z c)).comp_hasFDerivAt z (cJ c).hasFDerivAt)).congr_fderiv ?_
  ext w;simp[mul_comm]
 have K z a:pd a u z= -2*z a/D z:=by have Y:=(jP (log (2*r^2)) z).sub ((hasDerivAt_log (h z).ne').comp_hasFDerivAt z (J z));refine(gZ Y.fderiv (zQ a)).trans ?_;simp[single_apply,div_eq_mul_inv];ring
 have v a b:pd a (pd b u) x=(-2*(if a=b then 1 else 0)*D x+4*x a*x b)/(D x)^2:=by
  have P:pd b u=λ z=>(-2*z b)*(D z)⁻¹:=funext λ z=>by rw[K z b,kJ]
  rw[P];have Y:=(((cJ b).hasFDerivAt (x:=x)).const_mul (-2)).mul ((lX (h x).ne').comp_hasFDerivAt x (J x));refine(gZ Y.fderiv (zQ a)).trans ?_
  have L:=(h x).ne';by_cases o:a=b<;>simp[single_apply,o,eq_comm]<;>field_simp[L]<;>ring
 have hT a b:bt (λ _=>1) u x a b=(2*r^2/(D x)^2)*(if a=b then 1 else 0):=by
  simp only[bt,cW,kv,jz,kz,fg,iD,v a b,K x];have B:(∑c,∑d,(if c=d then (1:Q)else 0)*(-2*x c/D x)*(-2*x d/D x))=4*(∑c,x c^2)/(D x)^2:=by simp only[kO,kt,kv,jB,jF,↓reduceIte,ju,sum_div];exact sc λ c=>by ring
  rw[B];have L:=(h x).ne';have M:D x=r^2+∑c,x c^2:=rfl
  by_cases o:a=b<;>simp[o]<;>field_simp[L]<;>rw[M]<;>ring
 have A:exp (2*u x)=(2*r^2/D x)^2:=by
  have H:(0:Q)<2*r^2:=by positivity
  rw[show u x=log (2*r^2/D x)from(Real.log_div H.ne' (h x).ne').symm,ko,Real.exp_mul,exp_log (kX H (h x))];norm_cast
 rw[O,eV (ct lv) hu trivial,eO,ky];simp only[fg,hT,am,iB,iD,kk,kO,kP,kt,ku,kv,kw,jA,jF,↓reduceIte];rw[A];have L:=(h x).ne';have W:=hr.ne'
 by_cases U:l=i<;>by_cases V:l=j<;>by_cases S:j=k<;>by_cases R:i=k<;>(try subst U)<;>(try subst V)<;>(try subst S)<;>(try subst R)<;>simp_all<;>field_simp[L,W]<;>ring
lemma cT(m:ℕ)(r:Q)[Fact (0<r)]:aY (a5 m r):=λ _ d _ h p l i j k=>dl (al (a5 m r) d) (r^2)⁻¹
 (λ y _=>dV d y) h p l i j k
lemma dc(m:ℕ)(r:Q)[Fact (0<r)]:lI (a5 m r):=λ x y=>by
 by_cases M:x=y
 · subst M;exact⟨Diffeomorph.refl (zK m) (aG m r) ∞,λ z u v=>by rw[Diffeomorph.coe_refl,jN];rfl,rfl⟩
 let w:zS (m+1):=x.1-y.1
 have hw:w≠0:=kE.mpr (Subtype.coe_ne_coe.mpr M);have A:0<‖w‖^2:=kS (lf.mpr hw);let H:zS (m+1)→L[Q] zS (m+1):=lF Q _-((2/‖w‖^2)•(innerSL Q w).smulRight w)
 have l a b:inner Q (H a) (H b)=inner Q (a) (b):=by simp only[H,sub_apply,ie,g0,iV,ii,l8,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,conj_trivial,lc,real_inner_comm w a];field_simp[A.ne'];ring
 have i a:H (H a)=a:=by simp only[H,sub_apply,ie,g0,iV,ii,l8,inner_sub_right,inner_smul_right,lc];ext k;simp;field_simp[A.ne'];ring
 have d(z:aG m r):H z.1∈sphere (0:zS (m+1)) r:=by rw[i3,<-mb (ld _) (Fact.out:0<r).le,<-lc,l,lc,i3.mp z.2]
 have o:zC m (λ z:aG m r=>(⟨H z.1,d z⟩:aG m r)):=by
  intro z;let O:aG m r:=⟨H z.1,d z⟩
  let B:=chartAt (zS m) z;let W:=chartAt (zS m) O
  have R:=jK (zS m) z;have P:=jK (zS m) O;have K:O∈W.source:=jJ _ O;rw[me];refine⟨((H.continuous.comp ke).subtype_mk _).continuousAt,?_⟩
  have h1:zF (λ p:zS m=>H (B.symm p).1):=by rcases R with h | h<;>(change B=_ at h;rw[h];exact H.contDiff.comp (b5 m Fact.out _))
  have h2:zG (λ p:zS m=>W ⟨H (B.symm p).1,d (B.symm p)⟩) (B z):=by
   rcases P with h | h<;>(
    change W=_ at h;rw[h]at K ⊢
    exact((cH m r _).contDiffAt ((isOpen_ne.preimage (j7.sub (j7.mul ((j8 _).comp (aa (m+1)).continuous)))).mem_nhds
      (by rw[B.left_inv (jJ _ z)];exact mt (cs Fact.out _ O).mp K))
     ).comp (B z) h1.contDiffAt)
  exact h2.contDiffWithinAt
 let f:aG m r≃ₘ^∞⟮zK m,zK m⟯aG m r:={
  toFun:=λ z=>⟨H z.1,d z⟩
  invFun:=λ z=>⟨H z.1,d z⟩
  left_inv:=λ z=>jo (i z.1)
  right_inv:=λ z=>jo (i z.1)
  contMDiff_toFun:=o
  contMDiff_invFun:=o}
 have D:H x.1=y.1:=by
  have S:2*inner Q (w) (x.1)=‖w‖^2:=by have U:=i3.mp x.2;have V:=i3.mp y.2;simp only[w,norm_sub_sq_real,inner_sub_left,lc,U,V,real_inner_comm y.1 x.1];ring
  simp only[H,sub_apply,ie,g0,iV,ii,l8]
  rw[show(2/‖w‖^2:Q)•inner Q (w) (x.1)•w=((2*inner Q (w) (x.1))/‖w‖^2)•w by
   rw[kl];ring_nf,S,div_self A.ne',km];simp[w]
 refine⟨f,λ z u v=>?_,jo D⟩
 have j:∀t,mfderiv (zK m) (zK (m+1)) Subtype.val (f z) (zM f z t)=H (mfderiv (zK m) (zK (m+1)) Subtype.val z t):=λ t=>by
  have Y:=gZ (jL z
   ((bu m r (f z)).mdifferentiableAt iN)
   (f.contMDiff.mdifferentiableAt iN)) t
  have c2:=gZ (jL z
   (H.contDiff.contMDiff.mdifferentiableAt iN)
   ((bu m r z).mdifferentiableAt iN)) t
  have J:zM H z.1=H:=by exact jM.trans H.hasFDerivAt.fderiv
  exact Y.symm.trans (c2.trans (by dsimp only[zM]at J;rw[J];rfl))
 change @inner Q (zS (m+1)) _ (mfderiv (zK m) (zK (m+1)) Subtype.val (f z) (zM f z u))
  (mfderiv (zK m) (zK (m+1)) Subtype.val (f z) (zM f z v))=_
 rw[j u,j v];exact l _ _
lemma b9{n}{r:Q}[Fact (0<r)]{M}[gG M][gH (zS n) M]{g:zR n M}(d:M≃ₘ^∞⟮zK n,zK n⟯aG n r)(h:∀x (u v:zT n x),(a5 n r).inner (d x) (zM d x u) (zM d x v)=g.inner x u v):IsIsometricToRoundSphere g:=by
 refine⟨r,Fact.out,Subtype.val∘d,Subtype.val_injective.comp d.injective,?_,(bu n r).comp d.contMDiff,λ x u v=>?_⟩
 · rw[Set.range_comp,(show Surjective d from d.surjective).range_eq,Set.image_univ,Subtype.range_coe]
 · have i:∀w,mfderiv (zK n) (zK (n+1)) (Subtype.val∘d) x w=mfderiv (zK n) (zK (n+1)) Subtype.val (d x) (zM d x w):=λ w=>gZ (jL x
    ((bu n r (d x)).mdifferentiableAt iN)
    (d.contMDiff.mdifferentiableAt iN)) w
   change @inner Q (zS (n+1)) _ (mfderiv (zK n) (zK (n+1)) (Subtype.val∘d) x u)
    (mfderiv (zK n) (zK (n+1)) (Subtype.val∘d) x v)=g.inner x u v
   rw[i u,i v];exact h x u v
def a9(_p _q _n:ℕ)(M₁ M₂:Type*):=M₁ × M₂
namespace a9
def mk'{p q n:ℕ}{M₁ M₂}(z:M₁ × M₂):a9 p q n M₁ M₂:=z
def out{p q n}{M₁ M₂}(z:a9 p q n M₁ M₂):M₁ × M₂:=z
end a9
instance{p q n:ℕ}{d h:Type*}[gG d][gG h]:gG (a9 p q n d h):=inferInstanceAs (gG (d × h))
instance{p q n:ℕ}{d h:Type*}[gG d][gG h][gE d][gE h]:gE (a9 p q n d h):=inferInstanceAs (gE (d × h))
instance{p q n:ℕ}{d h:Type*}[gG d][gG h][gD d][gD h]:gD (a9 p q n d h):=inferInstanceAs (gD (d × h))
instance fO{p q n:ℕ}{i j:Type*}[gG i][gG j][gF i][gF j]:gF (a9 p q n i j):=by
 change gF (i × j);refine jf.mpr ⟨inferInstance,λ{a b} k l=>?_⟩
 obtain⟨d⟩:=(jf.mp ‹ gF i ›).2
  (k.map kf) (l.map kf)
 obtain⟨h⟩:=(jf.mp ‹ gF j ›).2
  (k.map kg) (l.map kg)
 exact⟨{
  toFun:=λ t=>(d t,h t)
  continuous_toFun:=d.continuous.prodMk h.continuous
  map_zero_left:=λ t=>jp (d.map_zero_left t) (h.map_zero_left t)
  map_one_left:=λ t=>jp (d.map_one_left t) (h.map_one_left t)
  prop':=λ s t o=>jp (d.prop' s t o) (h.prop' s t o)}⟩
def aQ{p q n}(d:p+q=n):Fin p ⊕ Fin q ≃ Fin n:=finSumFinEquiv.trans (finCongr d)
def aB{p q n}(d:p+q=n):(zS p × zS q)≃L[Q] zS n:=letI:FiniteDimensional Q (zS p × zS q):=inferInstance
 ({
   toFun:=λ z=>(aa n).symm λ k=>match(aQ d).symm k with
    | inl i=>aa p z.1 i
    | inr j=>aa q z.2 j
   invFun:=λ w=>((aa p).symm λ i=>aa n w (aQ d (inl i)),(aa q).symm λ j=>aa n w (aQ d (inr j)))
   map_add':=λ a b=>(aa n).injective<|funext λ k=>by
    simp only[lr,h9,iW]
    cases(aQ d).symm k<;>simp
   map_smul':=λ c a=>(aa n).injective<|funext λ k=>by
    simp only[h9,iV,kk,Prod.smul_fst,Prod.smul_snd,lq]
    cases(aQ d).symm k<;>rfl
   left_inv:=λ⟨a,b⟩=>jp
    ((aa p).injective<|funext λ i=>by simp)
    ((aa q).injective<|funext λ j=>by simp)
   right_inv:=λ w=>(aa n).injective<|funext λ k=>by
    simp only[h9]
    rcases h:(aQ d).symm k with i | j<;>simp[<-(aQ d).eq_symm_apply.mp h.symm]}:
  (zS p × zS q)≃ₗ[Q] zS n).toContinuousLinearEquiv
def a7{p q n}(k:p+q=n){d h}[gG d][gG h](i:zP d (zS p))(j:zP h (zS q)):zP (a9 p q n d h) (zS n):=(i.prod j).transHomeomorph (aB k).toHomeomorph
instance fU{p q n:ℕ}[h:Fact (p+q=n)]{d i:Type*}[gG d][gG i][gH (zS p) d][gH (zS q) i]:gH (zS n) (a9 p q n d i)where
 atlas:={e | ∃j∈atlas (zS p) d,∃k∈atlas (zS q) i,e=a7 h.out j k}
 chartAt:=λ z=>a7 h.out (chartAt _ z.out.1) (chartAt _ z.out.2)
 mem_chart_source:=λ z=>⟨jJ _ z.out.1,jJ _ z.out.2⟩
 chart_mem_atlas:=λ _=>⟨_,jK _ _,_,jK _ _,rfl⟩
instance fS{p q n:ℕ}[h:Fact (p+q=n)]{l o:Type*}[gG l][gG o][gH (zS p) l][gH (zS q) o][gI p l][gI q o]:gI n (a9 p q n l o):=by
 refine {compatible:=?_}
 rintro _ _ ⟨d,D,i,H,rfl⟩ ⟨j,J,k,K,rfl⟩;have P:=mem_groupoid_of_pregroupoid.mp (StructureGroupoid.compatible_of_mem_maximalAtlas (G:=contDiffGroupoid ∞ (zK p)) (gR D) (gR J));have R:=mem_groupoid_of_pregroupoid.mp (StructureGroupoid.compatible_of_mem_maximalAtlas (G:=contDiffGroupoid ∞ (zK q)) (gR H) (gR K));let S:=aB h.out
 have B:∀(r z:zP l (zS p))
   (v A:zP o (zS q)),
   zD (r.symm≫ₕz) (r.symm≫ₕz).source->
   zD (v.symm≫ₕA) (v.symm≫ₕA).source->
   zD ((a7 h.out r v).symm≫ₕa7 h.out z A)
    ((a7 h.out r v).symm≫ₕa7 h.out z A).source:=
  λ r z v A M O=>S.contDiff.comp_contDiffOn
   ((M.comp (j5.comp S.symm.contDiff).contDiffOn λ _ L=>⟨L.1.1,L.2.1⟩).prodMk (O.comp (j6.comp S.symm.contDiff).contDiffOn λ _ L=>⟨L.1.2,L.2.2⟩))
 have M:zD (d.symm≫ₕj) (d.symm≫ₕj).source:=by simpa[contDiffPregroupoid]using P.1
 have O:zD (i.symm≫ₕk) (i.symm≫ₕk).source:=by simpa[contDiffPregroupoid]using R.1
 have U:zD (j.symm≫ₕd) (j.symm≫ₕd).source:=by simpa[contDiffPregroupoid]using P.2
 have V:zD (k.symm≫ₕi) (k.symm≫ₕi).source:=by simpa[contDiffPregroupoid]using R.2
 refine mem_groupoid_of_pregroupoid.mpr ⟨?_,?_⟩
 · simpa[contDiffPregroupoid]using B d j i k M O
 · simpa[contDiffPregroupoid]using(B j d k i U V).congr λ _ _=>rfl
lemma bX{p q n}[h:Fact (p+q=n)]{d i}[gG d][gG i][gH (zS p) d][gH (zS q) i]:ContMDiff (zK n) (zK p) ∞ (λ z:a9 p q n d i=>z.out.1):=λ z=>by
 rw[me];refine⟨kf.continuousAt,?_⟩;refine(j5.comp (aB h.out).symm.contDiff).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
 · filter_upwards[nhdsWithin_le_nhds ((chartAt (zS n) z).open_target.mem_nhds
    ((chartAt (zS n) z).map_source (jJ _ z)))]with w hw
   exact(chartAt (zS p) z.out.1).right_inv hw.1
 · have j:=((chartAt (zS n) z).map_source (jJ _ z)).1
   exact(chartAt (zS p) z.out.1).right_inv j
lemma bK{p q n}[h:Fact (p+q=n)]{d i}[gG d][gG i][gH (zS p) d][gH (zS q) i]:ContMDiff (zK n) (zK q) ∞ (λ z:a9 p q n d i=>z.out.2):=λ z=>by
 rw[me];refine⟨kg.continuousAt,?_⟩;refine(j6.comp (aB h.out).symm.contDiff).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
 · filter_upwards[nhdsWithin_le_nhds ((chartAt (zS n) z).open_target.mem_nhds
    ((chartAt (zS n) z).map_source (jJ _ z)))]with w hw
   exact(chartAt (zS q) z.out.2).right_inv hw.2
 · have j:=((chartAt (zS n) z).map_source (jJ _ z)).2
   exact(chartAt (zS q) z.out.2).right_inv j
lemma cu{p q n}[h:Fact (p+q=n)]{d i}[gG d][gG i][gH (zS p) d][gH (zS q) i][gI p d][gI q i]{j:zP d (zS p)}(l:j∈atlas (zS p) d){k:zP i (zS q)}(o:k∈atlas (zS q) i){y}(r:y∈(a7 h.out j k).target)(u:zS n):let e:=a7 h.out j k
  let S:=aB h.out
  mfderiv (zK n) (zK p) (λ z:a9 p q n d i=>z.out.1) (e.symm y)
   (zM e.symm y u)=zM j.symm (S.symm y).1 (S.symm u).1∧
  mfderiv (zK n) (zK q) (λ z:a9 p q n d i=>z.out.2) (e.symm y)
   (zM e.symm y u)=zM k.symm (S.symm y).2 (S.symm u).2:=by
 have M:a7 h.out j k∈atlas (zS n) (a9 p q n d i):=⟨j,l,k,o,rfl⟩;let S:=aB h.out
 have H:(S.symm y).1∈j.target:=r.1;have J:(S.symm y).2∈k.target:=r.2;have B:ContMDiff (zK n) (zK p) ∞ (λ w:zS n=>(S.symm w).1):=(j5.comp S.symm.contDiff).contMDiff;have D:ContMDiff (zK n) (zK q) ∞ (λ w:zS n=>(S.symm w).2):=(j6.comp S.symm.contDiff).contMDiff;have v:mfderiv (zK n) (zK p) (λ w=>(S.symm w).1) y u=(S.symm u).1:=by rw[jM];exact gZ (((lD Q (zS p) (zS q)).comp S.symm.toContinuousLinearMap).hasFDerivAt.fderiv) u
 have A:mfderiv (zK n) (zK q) (λ w=>(S.symm w).2) y u=(S.symm u).2:=by rw[jM];exact gZ (((lE Q (zS p) (zS q)).comp S.symm.toContinuousLinearMap).hasFDerivAt.fderiv) u
 constructor
 · have K:=gZ (jL y
    ((bX _).mdifferentiableAt iN)
    ((gS (gR M) r ).mdifferentiableAt iN)) u
   have L:=gZ (jL y
    ((gS (gR l) H ).mdifferentiableAt iN)
    ((B y).mdifferentiableAt iN)) u
   exact K.symm.trans (L.trans (jG _ v))
 · have K:=gZ (jL y
    ((bK _).mdifferentiableAt iN)
    ((gS (gR M) r ).mdifferentiableAt iN)) u
   have L:=gZ (jL y
    ((gS (gR o) J ).mdifferentiableAt iN)
    ((D y).mdifferentiableAt iN)) u
   exact K.symm.trans (L.trans (jG _ A))
def aN{p q n}[h:Fact (p+q=n)]{j k}[gG j][gG k][gH (zS p) j][gH (zS q) k][gI p j][gI q k](r:zR p j)(A:zR q k):zR n (a9 p q n j k)where
 inner:=λ z=>let l:=(mfderiv (zK n) (zK p) (λ w:a9 p q n j k=>w.out.1) z).toLinearMap
  let o:=(mfderiv (zK n) (zK q) (λ w:a9 p q n j k=>w.out.2) z).toLinearMap
  (r.inner z.out.1).compl₁₂ l l+(A.inner z.out.2).compl₁₂ o o
 symm:=λ z u v=>by simp[r.symm,A.symm]
 pos:=λ z v hv=>by
  let l:=mfderiv (zK n) (zK p) (λ w:a9 p q n j k=>w.out.1) z v
  let o:=mfderiv (zK n) (zK q) (λ w:a9 p q n j k=>w.out.2) z v
  have M:0≤r.inner z.out.1 l l:=by
   by_cases P:l=0; · simp[P]
   · exact(r.pos z.out.1 l P).le
  have O:0≤A.inner z.out.2 o o:=by
   by_cases P:o=0; · simp[P]
   · exact(A.pos z.out.2 o P).le
  by_cases h1:l≠0
  · exact kY (r.pos _ _ h1) O
  by_cases h2:o≠0
  · exact add_pos_of_nonneg_of_pos M (A.pos _ _ h2)
  push Not at h1 h2;exfalso;apply hv;let d:=chartAt (zS p) z.out.1;let i:=chartAt (zS q) z.out.2
  let e:=a7 h.out d i
  have he:e∈atlas (zS n) (a9 p q n j k):=⟨d,jK _ _,i,jK _ _,rfl⟩;have L:z∈e.source:=⟨jJ _ _,jJ _ _⟩;let u:=zM e z v
  have J:zM e.symm (e z) u=v:=by
   have R:=gZ (jL z
    ((gS (gR he) (e.map_source L)).mdifferentiableAt iN)
    ((gT (gR he) L ).mdifferentiableAt iN)) v
   have K:e.symm∘e=ᶠ[z0 z] id:=g2 (e.open_source.mem_nhds L) λ w V=>e.left_inv V;rw[K.mfderiv_eq,jN]at R;exact R.symm
  obtain⟨p1,p2⟩:=cu (jK _ z.out.1) (jK _ z.out.2)
   (e.map_source L) u
  have b1:=e.left_inv L
  have b3:((aB h.out).symm u).1=0:=by
   have P:zM d.symm ((aB h.out).symm (e z)).1
     ((aB h.out).symm u).1=0:=by
    rw[<-p1];have:∀(w:a9 p q n j k) (V:w=z) (t:zS n),t=v->mfderiv (zK n) (zK p) (λ a:a9 p q n j k=>a.out.1) w t=0:=by rintro _ rfl _ rfl;exact h1
    exact this _ b1 _ J
   have R:=gZ (jL (d z.out.1)
    ((gT (gR (I:=zK p) (jK _ z.out.1))
     (by rw[d.left_inv (jJ _ _)];exact jJ _ _)
     ).mdifferentiableAt iN)
    ((gS (gR (jK _ z.out.1)) (d.map_source (jJ _ _))).mdifferentiableAt iN))
    ((aB h.out).symm u).1
   have K:d∘d.symm=ᶠ[z0 (d z.out.1)] id:=g2 (d.open_target.mem_nhds (d.map_source (jJ _ _))) λ w V=>d.right_inv V;rw[K.mfderiv_eq,jN]at R;have Y:((aB h.out).symm (e z)).1=d z.out.1:=by change((aB h.out).symm ((aB h.out) (d z.out.1,i z.out.2))).1=_;rw[h8]
   have U:zM d.symm (d z.out.1) ((aB h.out).symm u).1=0:=Y▸P;exact R.trans (by change zM d _ (zM d.symm (d z.out.1) _)=0;rw[U,ls])
  have b4:((aB h.out).symm u).2=0:=by
   have P:zM i.symm ((aB h.out).symm (e z)).2
     ((aB h.out).symm u).2=0:=by
    rw[<-p2];have:∀(w:a9 p q n j k) (V:w=z) (t:zS n),t=v->mfderiv (zK n) (zK q) (λ a:a9 p q n j k=>a.out.2) w t=0:=by rintro _ rfl _ rfl;exact h2
    exact this _ b1 _ J
   have R:=gZ (jL (i z.out.2)
    ((gT (gR (I:=zK q) (jK _ z.out.2))
     (by rw[i.left_inv (jJ _ _)];exact jJ _ _)
     ).mdifferentiableAt iN)
    ((gS (gR (jK _ z.out.2)) (i.map_source (jJ _ _))).mdifferentiableAt iN))
    ((aB h.out).symm u).2
   have K:i∘i.symm=ᶠ[z0 (i z.out.2)] id:=g2 (i.open_target.mem_nhds (i.map_source (jJ _ _))) λ w V=>i.right_inv V;rw[K.mfderiv_eq,jN]at R;have a':((aB h.out).symm (e z)).2=i z.out.2:=by change((aB h.out).symm ((aB h.out) (d z.out.1,i z.out.2))).2=_;rw[h8]
   have U:zM i.symm (i z.out.2) ((aB h.out).symm u).2=0:=a'▸P;exact R.trans (by change zM i _ (zM i.symm (i z.out.2) _)=0;rw[U,ls])
  have b2:u=0:=(aB h.out).symm.injective (by simpa using jp b3 b4);rw[<-J,b2,ls];rfl
 smooth:=by
  rintro _ ⟨d,D,i,H,rfl⟩ u v;let S:=aB h.out
  have s1:=(r.smooth d D (S.symm u).1 (S.symm v).1).comp (j5.comp S.symm.contDiff).contDiffOn λ y (W:(S.symm y).1∈d.target∧(S.symm y).2∈i.target)=>W.1;have s2:=(A.smooth i H (S.symm u).2 (S.symm v).2).comp (j6.comp S.symm.contDiff).contDiffOn λ y (W:(S.symm y).1∈d.target∧(S.symm y).2∈i.target)=>W.2;refine(s1.add s2).congr λ y W=>?_
  obtain⟨br,b'⟩:=cu D H W u;obtain⟨c0,c1⟩:=cu D H W v;simp only[LinearMap.add_apply,iq,ig];rw[br,c0,b',c1];rfl
lemma ek{p q n}[h:Fact (p+q=n)]{d i}[gG d][gG i][gH (zS p) d][gH (zS q) i][gI p d][gI q i]{B:zR p d}{D:zR q i}(P:lI B)(R:lI D):lI (aN (n:=n) B D):=λ x y=>by
 obtain⟨j,H,K⟩:=P x.out.1 y.out.1;obtain⟨k,J,L⟩:=R x.out.2 y.out.2
 have W:∀(l:d->d) (o:i->i),zC p l->zC q o->zC n (λ z:a9 p q n d i=>(a9.mk' (l z.out.1,o z.out.2):a9 p q n d i)):=by
  intro l o U V z;obtain⟨M,r⟩:=me.mp (U z.out.1);obtain⟨O,A⟩:=me.mp (V z.out.2);let S:=aB h.out
  rw[me];refine⟨(M.comp kf.continuousAt).prodMk (O.comp kg.continuousAt),?_⟩;rw[show Set.range (zK p)=Set.univ from Set.range_id,contDiffWithinAt_univ]at r;rw[show Set.range (zK q)=Set.univ from Set.range_id,contDiffWithinAt_univ]at A;rw[show Set.range (zK n)=Set.univ from Set.range_id,contDiffWithinAt_univ];have h1:(S.symm (extChartAt (zK n) z z)).1=extChartAt (zK p) z.out.1 z.out.1:=by change(S.symm (S (extChartAt (zK p) z.out.1 z.out.1,extChartAt (zK q) z.out.2 z.out.2))).1=_;rw[h8]
  have h2:(S.symm (extChartAt (zK n) z z)).2=extChartAt (zK q) z.out.2 z.out.2:=by change(S.symm (S (extChartAt (zK p) z.out.1 z.out.1,extChartAt (zK q) z.out.2 z.out.2))).2=_;rw[h8]
  have p1:=(h1▸r).comp (extChartAt (zK n) z z) (j5.comp S.symm.contDiff).contDiffAt;have p2:=(h2▸A).comp (extChartAt (zK n) z z) (j6.comp S.symm.contDiff).contDiffAt;exact S.contDiff.contDiffAt.comp _ (p1.prodMk p2)
 let f:a9 p q n d i≃ₘ^∞⟮zK n,zK n⟯a9 p q n d i:={
  toFun:=λ z=>a9.mk' (j z.out.1,k z.out.2)
  invFun:=λ z=>a9.mk' (j.symm z.out.1,k.symm z.out.2)
  left_inv:=λ z=>jp (j.left_inv z.out.1) (k.left_inv z.out.2)
  right_inv:=λ z=>jp (j.right_inv z.out.1) (k.right_inv z.out.2)
  contMDiff_toFun:=W j k j.contMDiff k.contMDiff
  contMDiff_invFun:=W j.symm k.symm j.symm.contMDiff k.symm.contMDiff}
 refine⟨f,λ z u v=>?_,jp K L⟩
 have Y:∀w,mfderiv (zK n) (zK p) (λ t:a9 p q n d i=>t.out.1) (f z)
   (zM f z w)=
   zM j z.out.1
    (mfderiv (zK n) (zK p) (λ t:a9 p q n d i=>t.out.1) z w):=λ w=>
  (gZ (jL z ((bX _).mdifferentiableAt iN) (f.contMDiff.mdifferentiableAt iN)) w).symm.trans
   (gZ (jL z (j.contMDiff.mdifferentiableAt iN) ((bX _).mdifferentiableAt iN)) w)
 have a':∀w,mfderiv (zK n) (zK q) (λ t:a9 p q n d i=>t.out.2) (f z)
   (zM f z w)=
   zM k z.out.2
    (mfderiv (zK n) (zK q) (λ t:a9 p q n d i=>t.out.2) z w):=λ w=>
  (gZ (jL z ((bK _).mdifferentiableAt iN) (f.contMDiff.mdifferentiableAt iN)) w).symm.trans
   (gZ (jL z (k.contMDiff.mdifferentiableAt iN) ((bK _).mdifferentiableAt iN)) w)
 simp only[aN,LinearMap.add_apply,iq,ig,Y,a'];exact congrArg₂ ( · + · ) (H z.out.1 _ _) (J z.out.2 _ _)
def cF{p q n}(d:p+q=n)(x:ai n):ai p:=λ i=>x (aQ d (inl i))
def cD{p q n}(d:p+q=n)(x:ai n):ai q:=λ j=>x (aQ d (inr j))
def aM{p q n}(d:p+q=n)(h:y5 p)(i:y5 q)(x:ai n):aL n:=λ a b=>match(aQ d).symm a,(aQ d).symm b with
 | inl j,inl k=>h (cF d x) j k
 | inr l,inr o=>i (cD d x) l o
 | _,_=>0
lemma cg{p q n}[h:Fact (p+q=n)]{o r}[gG o][gG r][gH (zS p) o][gH (zS q) r][gI p o][gI q r](v:zR p o)(z:zR q r){d:zP o (zS p)}(B:d∈atlas (zS p) o){l:zP r (zS q)}(D:l∈atlas (zS q) r){x}(hx:x∈an (a7 h.out d l)):ac (aN (n:=n) v z) (a7 h.out d l) x=aM h.out (ac v d) (ac z l) x:=by
 let S:=aB h.out
 have L:(S.symm ((aa n).symm x)).1=(aa p).symm (cF h.out x):=rfl;have M:(S.symm ((aa n).symm x)).2=(aa q).symm (cD h.out x):=rfl
 have A(k:Fin n):(S.symm ((aa n).symm (zQ k)))=match(aQ h.out).symm k with
   | inl i=>((aa p).symm (zQ i),0)
   | inr j=>(0,(aa q).symm (zQ j)):=by
  rcases hk:(aQ h.out).symm k with i | j
  · have K:=((aQ h.out).eq_symm_apply.mp hk.symm).symm
    subst K;refine jp ((aa p).injective (funext λ i'=>?_))
     ((aa q).injective (funext λ j'=>?_))<;>
     simp[S,aB,single_apply,(aQ h.out).injective.eq_iff]
  · have K:=((aQ h.out).eq_symm_apply.mp hk.symm).symm
    subst K;refine jp ((aa p).injective (funext λ i'=>?_))
     ((aa q).injective (funext λ j'=>?_))<;>
     simp[S,aB,single_apply,(aQ h.out).injective.eq_iff]
 ext a b;obtain⟨R,U⟩:=cu B D hx ((aa n).symm (zQ a));obtain⟨V,W⟩:=cu B D hx ((aa n).symm (zQ b))
 change v.inner _ (mfderiv (zK n) (zK p) (λ w:a9 p q n o r=>w.out.1) _ (zM (a7 h.out d l).symm ((aa n).symm x) ((aa n).symm (zQ a))))
  (mfderiv (zK n) (zK p) (λ w:a9 p q n o r=>w.out.1) _ (zM (a7 h.out d l).symm ((aa n).symm x) ((aa n).symm (zQ b))))+
  z.inner _ (mfderiv (zK n) (zK q) (λ w:a9 p q n o r=>w.out.2) _ (zM (a7 h.out d l).symm ((aa n).symm x) ((aa n).symm (zQ a))))
  (mfderiv (zK n) (zK q) (λ w:a9 p q n o r=>w.out.2) _ (zM (a7 h.out d l).symm ((aa n).symm x) ((aa n).symm (zQ b))))=_
 rw[R,V,U,W,jG Prod.fst (A a),jG Prod.fst (A b),jG Prod.snd (A a),jG Prod.snd (A b)];dsimp only[aM];rw[L,M];have O:((a7 h.out d l).symm ((aa n).symm x)).out.1=ah d (cF h.out x):=by change(d.symm ((aB h.out).symm ((aa n).symm x)).1)=_;rw[L];rfl
 have P:((a7 h.out d l).symm ((aa n).symm x)).out.2=ah l (cD h.out x):=by change(l.symm ((aB h.out).symm ((aa n).symm x)).2)=_;rw[M];rfl
 rw[O,P]
 have H:∀u,v.inner (ah d (cF h.out x)) u
   (zM d.symm ((aa p).symm (cF h.out x)) (0:zS p))=0:=λ u=>
  (jG (v.inner (ah d (cF h.out x)) u) (zM d.symm ((aa p).symm (cF h.out x))).map_zero).trans
   (v.inner (ah d (cF h.out x)) u).map_zero
 have J:∀u,z.inner (ah l (cD h.out x)) u
   (zM l.symm ((aa q).symm (cD h.out x)) (0:zS q))=0:=λ u=>
  (jG (z.inner (ah l (cD h.out x)) u) (zM l.symm ((aa q).symm (cD h.out x))).map_zero).trans
   (z.inner (ah l (cD h.out x)) u).map_zero
 rcases(aQ h.out).symm a with Y | b1<;>rcases(aQ h.out).symm b with a' | b2
 · dsimp only;erw[J];exact kx _
 · dsimp only;exact(congrArg₂ ( · + · ) (H _) ((z.symm _ _ _).trans (J _))).trans (kx 0)
 · dsimp only;exact(congrArg₂ ( · + · ) ((v.symm _ _ _).trans (H _)) (J _)).trans (kx 0)
 · dsimp only;erw[H];exact ky _
lemma dk{p q n}(o:p+q=n){a':y4 p}{r}(B:ag a' r){b1:y4 q}{v}(D:ag b1 v):let U:y4 n:={x | cF o x∈a'∧cD o x∈b1}
  (∀x∈U,∀l i j k,aq (aM o r v) x l i j k=match(aQ o).symm l,(aQ o).symm i,(aQ o).symm j,(aQ o).symm k with
   | inl a,inl b,inl c,inl d=>aq r (cF o x) a b c d
   | inr a,inr b,inr c,inr d=>aq v (cD o x) a b c d
   | _,_,_,_=>0)∧
  (∀x∈U,∀s l i j k,be (aM o r v) x s l i j k=match(aQ o).symm s,(aQ o).symm l,(aQ o).symm i,(aQ o).symm j,(aQ o).symm k with
   | inl e,inl a,inl b,inl c,inl d=>be r (cF o x) e a b c d
   | inr e,inr a,inr b,inr c,inr d=>be v (cD o x) e a b c d
   | _,_,_,_,_=>0):=by
 let A:=aQ o
 let U:y4 n:={x | cF o x∈a'∧cD o x∈b1}
 let pL:ai n→L[Q] ai p:=ContinuousLinearMap.pi λ i=>proj (A (inl i))
 let pR:ai n→L[Q] ai q:=ContinuousLinearMap.pi λ j=>proj (A (inr j))
 have hU:=(B.isOpen.preimage pL.continuous).inter (D.isOpen.preimage pR.continuous);have O(F:ai n):∑k,F k=(∑i:Fin p,F (A (inl i)))+(∑j:Fin q,F (A (inr j))):=by rw[<-A.sum_comp,l5]
 have b3:∀{f:y7 p} {x:ai n},zI f (cF o x)->∀a:Fin n,pd a (λ y=>f (cF o y)) x=match A.symm a with | inl i=>pd i f (cF o x) | inr _=>0:=by
  intro f x hf a;have hc:=(hf.hasFDerivAt.comp x pL.hasFDerivAt).fderiv;change fderiv Q (f∘pL) x (zQ a)=_;rw[show fderiv Q (f∘pL) x=_ from hc,ib];rcases ha:A.symm a with i | j
  · have:pL (zQ a)=single i 1:=by
     ext i';simp[pL,single_apply,<-A.eq_symm_apply.mp ha.symm,A.injective.eq_iff]
    rw[this];rfl
  · have:pL (zQ a)=0:=by
     ext i';simp[pL,<-A.eq_symm_apply.mp ha.symm,A.injective.eq_iff]
    rw[this,ls]
 have b4:∀{f:y7 q} {x:ai n},zI f (cD o x)->∀a:Fin n,pd a (λ y=>f (cD o y)) x=match A.symm a with | inl _=>0 | inr j=>pd j f (cD o x):=by
  intro f x hf a;have hc:=(hf.hasFDerivAt.comp x pR.hasFDerivAt).fderiv;change fderiv Q (f∘pR) x (zQ a)=_;rw[show fderiv Q (f∘pR) x=_ from hc,ib];rcases ha:A.symm a with i | j
  · have:pR (zQ a)=0:=by
     ext j';simp[pR,<-A.eq_symm_apply.mp ha.symm,A.injective.eq_iff]
    rw[this,ls]
  · have:pR (zQ a)=single j 1:=by
     ext j';simp[pR,single_apply,<-A.eq_symm_apply.mp ha.symm,A.injective.eq_iff]
    rw[this];rfl
 have br:∀x∈U,au (aM o r v) x=aM o (au r) (au v) x:=by
  intro x K
  have c0:aM o r v x*aM o (au r) (au v) x=1:=by
   ext a b;rw[iC,O,iD];have m1:=B.gk K.1;have m2:=D.gk K.2
   rcases ha:A.symm a with P | S<;>rcases hb:A.symm b with H | J
   · have c4:(a=b)↔(P=H):=by
      rw[<-A.symm.injective.eq_iff,ha,hb];simp
     simpa[aM,A,ha,hb,c4,mul_apply,one_apply]using m1 P H
   · have ca:a≠b:=λ h=>by rw[h,hb]at ha;cases ha
     simp[aM,A,ha,hb,ca]
   · have ca:a≠b:=λ h=>by rw[h,hb]at ha;cases ha
     simp[aM,A,ha,hb,ca]
   · have c4:(a=b)↔(S=J):=by
      rw[<-A.symm.injective.eq_iff,ha,hb];simp
     simpa[aM,A,ha,hb,c4,mul_apply,one_apply]using m2 S J
  have c3:(aM o r v x).det≠0:=λ h0=>by have:=jG Matrix.det c0;simp[det_mul,h0]at this
  calc
   au (aM o r v) x
    =(aM o r v x)⁻¹*(aM o r v x*aM o (au r) (au v) x):=by rw[c0,iF];rfl
   _=aM o (au r) (au v) x:=by rw[<-iE,iT _ c3.isUnit,iG]
 have b2:∀x∈U,∀m i j,ab (aM o r v) x m i j=match A.symm m,A.symm i,A.symm j with
   | inl a,inl b,inl c=>ab r (cF o x) a b c
   | inr a,inr b,inr c=>ab v (cD o x) a b c
   | _,_,_=>0:=λ x K m i j=>by
  have cb a b c:pd a (λ y=>aM o r v y b c) x=match A.symm a,A.symm b,A.symm c with
    | inl P,inl H,inl R=>pd P (λ z=>r z H R) (cF o x)
    | inr S,inr J,inr V=>pd S (λ z=>v z J V) (cD o x)
    | _,_,_=>0:=by
   dsimp only[aM]
   rcases hb:A.symm b with H | J<;>rcases hc:A.symm c with R | V
   · rw[b3 (f:=λ z=>r z H R) ((z1 (B.gf K.1 H R))) a];cases A.symm a<;>rfl
   · rw[b7];cases A.symm a<;>rfl
   · rw[b7];cases A.symm a<;>rfl
   · rw[b4 (f:=λ z=>v z J V) ((z1 (D.gf K.2 J V))) a];cases A.symm a<;>rfl
  dsimp only[ab];rw[br x K,O];simp only[cb,A,it]
  rcases hm':A.symm m with a | a<;>rcases hi':A.symm i with b | b<;>rcases hj':A.symm j with c | c<;>simp[aM,A,hm']
 have M:∀x∈U,∀l i j k,aq (aM o r v) x l i j k=match A.symm l,A.symm i,A.symm j,A.symm k with
   | inl a,inl b,inl c,inl d=>aq r (cF o x) a b c d
   | inr a,inr b,inr c,inr d=>aq v (cD o x) a b c d
   | _,_,_,_=>0:=λ x K l i j k=>by
  have c1 s m b c:pd s (λ y=>ab (aM o r v) y m b c) x=match A.symm s,A.symm m,A.symm b,A.symm c with
    | inl e,inl a,inl W,inl Y=>pd e (λ z=>ab r z a W Y) (cF o x)
    | inr e,inr a,inr W,inr Y=>pd e (λ z=>ab v z a W Y) (cD o x)
    | _,_,_,_=>0:=by
   have c5:=g2 (hU.mem_nhds K) λ y hy=>b2 y hy m b c
   have cc:pd s (λ y=>ab (aM o r v) y m b c) x=pd s (λ y=>match A.symm m,A.symm b,A.symm c with | inl a,inl W,inl Y=>ab r (cF o y) a W Y | inr a,inr W,inr Y=>ab v (cD o y) a W Y | _,_,_=>0) x:=by simp[pd,fderiv_eq c5]
   rw[cc]
   rcases A.symm m with a | a<;>rcases A.symm b with W | W<;>rcases A.symm c with Y | Y<;>first
    | (rw[b3 (f:=λ z=>ab r z a W Y) (((B.f5 a W Y).contDiffAt (z3 B.isOpen K.1)).differentiableAt iN) s];cases A.symm s<;>rfl)
    | (rw[b4 (f:=λ z=>ab v z a W Y) (((D.f5 a W Y).contDiffAt (z3 D.isOpen K.2)).differentiableAt iN) s];cases A.symm s<;>rfl)
    | (simp only[b7];cases A.symm s<;>rfl)
  dsimp only[aq];rw[c1,c1,O];simp only[b2 x K,A,it]
  rcases A.symm l with a | a<;>rcases A.symm i with b | b<;>rcases A.symm j with c | c<;>rcases A.symm k with d | d<;>simp
 refine⟨M,λ x K s l i j k=>?_⟩
 have c2:pd s (λ y=>aq (aM o r v) y l i j k) x=match A.symm s,A.symm l,A.symm i,A.symm j,A.symm k with
   | inl e,inl a,inl b,inl c,inl d=>pd e (λ z=>aq r z a b c d) (cF o x)
   | inr e,inr a,inr b,inr c,inr d=>pd e (λ z=>aq v z a b c d) (cD o x)
   | _,_,_,_,_=>0:=by
  have c5:=g2 (hU.mem_nhds K) λ y hy=>M y hy l i j k
  have cc:pd s (λ y=>aq (aM o r v) y l i j k) x=pd s (λ y=>match A.symm l,A.symm i,A.symm j,A.symm k with | inl a,inl b,inl c,inl d=>aq r (cF o y) a b c d | inr a,inr b,inr c,inr d=>aq v (cD o y) a b c d | _,_,_,_=>0) x:=by simp[pd,fderiv_eq c5]
  rw[cc]
  rcases A.symm l with a | a<;>rcases A.symm i with b | b<;>rcases A.symm j with c | c<;>rcases A.symm k with d | d<;>first
   | (rw[b3 (f:=λ z=>aq r z a b c d) (((B.gi a b c d).contDiffAt (z3 B.isOpen K.1)).differentiableAt iN) s];cases A.symm s<;>rfl)
   | (rw[b4 (f:=λ z=>aq v z a b c d) (((D.gi a b c d).contDiffAt (z3 D.isOpen K.2)).differentiableAt iN) s];cases A.symm s<;>rfl)
   | (simp only[b7];cases A.symm s<;>rfl)
 dsimp only[be];rw[c2];simp only[O];simp only[b2 x K,M x K,A,it]
 rcases A.symm s with e | e<;>rcases A.symm l with a | a<;>rcases A.symm i with b | b<;>rcases A.symm j with c | c<;>rcases A.symm k with d | d<;>simp
lemma dW{p q n}[h:Fact (p+q=n)]{J K}[gG J][gG K][gH (zS p) J][gH (zS q) K][gI p J][gI q K]{o:zR p J}{r:zR q K}(O:aY o)(P:aY r):aY (aN (n:=n) o r):=by
 rintro _ ⟨A,D,B,H,rfl⟩ x hx s l i j k;have U:cF h.out x∈an A:=hx.1;have V:cD h.out x∈an B:=hx.2
 have a':ac (aN (n:=n) o r) (a7 h.out A B)=ᶠ[z0 x]
   aM h.out (ac o A) (ac r B):=
  g2 ((aW _).mem_nhds hx) λ y M=>cg o r D H M
 have R:ab (ac (aN (n:=n) o r) (a7 h.out A B))
   =ᶠ[z0 x] ab (aM h.out (ac o A) (ac r B)):=by
  filter_upwards[a'.eventually_nhds]with y M;ext a b c
  have L t u v:pd t (λ z=>ac (aN (n:=n) o r)
   (a7 h.out A B) z u v) y=
   pd t (λ z=>aM h.out (ac o A) (ac r B) z u v) y:=by simp[pd,fderiv_eq (M.mono λ z W=>congr_fun₂ W u v)]
  simp[ab,au,M.self_of_nhds,L]
 have S:aq (ac (aN (n:=n) o r) (a7 h.out A B))
   =ᶠ[z0 x] aq (aM h.out (ac o A) (ac r B)):=by
  filter_upwards[R.eventually_nhds]with y M;ext a b c d
  have L t u v w:pd t (λ z=>ab (ac (aN (n:=n) o r)
    (a7 h.out A B)) z u v w) y=
    pd t (λ z=>ab (aM h.out (ac o A)
    (ac r B)) z u v w) y:=by
   have hm:=M.mono λ z W=>jI (jI (jI W u) v) w;simp[pd,fderiv_eq hm]
  simp[aq,M.self_of_nhds,L]
 have Y:be (ac (aN (n:=n) o r) (a7 h.out A B)) x s l i j k=be (aM h.out (ac o A) (ac r B)) x s l i j k:=by
  have hm:=S.mono λ z W=>jI (jI (jI (jI W l) i) j) k
  have L:pd s (λ z=>aq (ac (aN (n:=n) o r)
   (a7 h.out A B)) z l i j k) x=
   pd s (λ z=>aq (aM h.out (ac o A)
   (ac r B)) z l i j k) x:=by simp[pd,fderiv_eq hm]
  simp[be,L,R.self_of_nhds,S.self_of_nhds]
 rw[Y,(dk h.out (al o D) (al r H)).2 x ⟨U,V⟩]
 cases(aQ h.out).symm s<;>cases(aQ h.out).symm l<;>cases(aQ h.out).symm i<;>cases(aQ h.out).symm j<;>cases(aQ h.out).symm k<;>simp[O A D _ U,P B H _ V]
lemma fe{n}{U:y4 n}{d}(D:ag U d){y}(P:y∈U)(hW:∀l i j k,cf d y l i j k=0){v:Fin n->ai n}{H:ai n}(A:∀s t,aj d y (v s) (v t)=if s=t then 1 else 0)(O:∀s,ae d y*ᵥv s=H s•v s)(h o r z:Fin n):(∑i,∑j,∑k,∑l,v h i*v o j*v r k*v z l*az d y i j k l)=(H h+H o)*((if h=z then 1 else 0)*(if o=r then 1 else 0)-(if o=z then 1 else 0)*(if h=r then 1 else 0)):=by
 have L s t:(∑j,∑k,v s j*v t k*af d y j k)=H s*(if s=t then 1 else 0):=by
  have J j k:af d y j k=∑m,d y k m*ae d y m j:=by
   refine(bi D P j k).symm.trans ?_;dsimp only[ae];simp only[ju];rw[jt];have Y m:=D.gk P k m;trans (∑m,(if k=m then 1 else 0)*af d y m j)
   · simp
   · exact sc λ m=>by simp only[<-kn,<-jv,Y]
  calc
   ∑j,∑k,v s j*v t k*af d y j k
    =aj d y (v t) (ae d y*ᵥv s):=by
     simp only[J,aj,mulVec,dotProduct,ju];rw[jt];refine sc λ k=>?_
     rw[jt];exact z6 λ m j=>by ring
   _=H s*(if s=t then 1 else 0):=by rw[O s,bF D P,aS,A]
 have M s t:(∑i,∑l,d y l i*v s i*v t l)=if s=t then 1 else 0:=by rw[jt,show(if s=t then (1:Q)else 0)=if t=s then 1 else 0 by simp[eq_comm],<-A t s];exact z6 λ l i=>by ring
 have K s t:(∑i,∑l,∑m,d y l m*ae d y m i*v s i*v t l)=H s*(if s=t then 1 else 0):=by
  calc
   ∑i,∑l,∑m,d y l m*ae d y m i*v s i*v t l
    =aj d y (v t) (ae d y*ᵥv s):=by
     rw[jt];simp only[aj,mulVec,dotProduct,ju];exact sc λ l=>by rw[jt];exact z6 λ m i=>by ring
   _=H s*(if s=t then 1 else 0):=by rw[O s,bF D P,aS,A]
 have a' i j k l:az d y i j k l=d y l i*af d y j k-d y l j*af d y i k+(∑m,d y l m*ae d y m i)*d y j k -
   (∑m,d y l m*ae d y m j)*d y i k:=by
  have b1 m:aq d y m i j k=(if m=i then 1 else 0)*af d y j k -
    (if m=j then 1 else 0)*af d y i k+
    ae d y m i*d y j k-ae d y m j*d y i k:=by
   have:=hW m i j k;dsimp only[cf]at this;linarith
  simp only[az,b1,kr,kp,jx,jw,<-kn,<-jv,kP,ku,kw,jA,jF,↓reduceIte]
 have f1(F G:Fin n->ai n):(∑i,∑j,∑k,∑l,v h i*v o j*v r k*v z l*(F i l*G j k))=(∑i,∑l,F i l*v h i*v z l)*(∑j,∑k,v o j*v r k*G j k):=by
  symm;simp only[jv];refine sc λ i=>?_
  simp only[ju];rw[jt];refine sc λ j=>?_
  rw[jt];exact z6 λ k l=>by ring
 have f2(F G:Fin n->ai n):(∑i,∑j,∑k,∑l,v h i*v o j*v r k*v z l*(F j l*G i k))=(∑j,∑l,F j l*v o j*v z l)*(∑i,∑k,v h i*v r k*G i k):=by
  symm;rw[ko];simp only[jv];refine sc λ i=>?_
  simp only[ju];rw[jt];refine sc λ j=>?_
  exact z6 λ k l=>by ring
 simp only[a',kr,kp,jx,jw];rw[f1 (λ i l=>d y l i) (af d y),f2 (λ j l=>d y l j) (af d y),f1 (λ i l=>∑m,d y l m*ae d y m i) (d y),f2 (λ j l=>∑m,d y l m*ae d y m j) (d y)];have g1 a b:(∑j,∑k,v a j*v b k*d y j k)=if a=b then 1 else 0:=by simpa only[aj,kn,ko,mul_left_comm]using A a b
 have B s t:(∑i,∑l,(∑m,d y l m*ae d y m i)*v s i*v t l)=H s*(if s=t then 1 else 0):=by simpa only[jv]using K s t
 rw[M,M,L,L,B,B,g1,g1]
 by_cases S:h=z<;>by_cases V:o=r<;>by_cases W:o=z<;>by_cases R:h=r<;>(try subst S)<;>(try subst V)<;>(try subst W)<;>(try subst R)<;>simp_all<;>ring
lemma cR{p q n}[h:Fact (p+q=n)]{M}[gG M][gH (zS n) M][gI n M]{b1 b2}[gG b1][gG b2][gH (zS p) b1][gH (zS q) b2][gI p b1][gI q b2](g:zR n M)(o:zR p b1)(B:zR q b2){κ:Q}{U}{b4}{br}{e:zP M (zS n)}(he:e∈atlas (zS n) M)(c4:U∈e.source){D:zP b1 (zS p)}(c0:D∈atlas (zS p) b1)(d':b4∈D.source){H:zP b2 (zS q)}(c1:H∈atlas (zS q) b2)(e0:br∈H.source)(hW:∀l i j k,cf (ac g e) (aa n (e U)) l i j k=0){b:Fin n->ai n}{ev:ai n}(hb:∀s t,aj (ac g e) (aa n (e U)) (b s) (b t)=if s=t then 1 else 0)(gc:∀s,ae (ac g e) (aa n (e U))*ᵥb s=ev s•b s)(ei:∃σ:Fin p ⊕ Fin q ≃ Fin n,(∀i,ev (σ (inl i))=κ)∧(∀j,ev (σ (inr j))= -κ))(el:∀l i j k,aq (ac o D) (aa p (D b4)) l i j k=(2*κ)*((if l=i then 1 else 0)*ac o D (aa p (D b4)) j k-(if l=j then 1 else 0)*ac o D (aa p (D b4)) i k))(em:∀l i j k,aq (ac B H) (aa q (H br)) l i j k=(-2*κ)*((if l=i then 1 else 0)*ac B H (aa q (H br)) j k-(if l=j then 1 else 0)*ac B H (aa q (H br)) i k)):∃L:zT n U→ₗ[Q] zT n (a9.mk' (b4,br):a9 p q n b1 b2),a1 g (aN (n:=n) o B) U (a9.mk' (b4,br)) L:=by
 obtain⟨σ,hd,hf⟩:=ei;let ep:=a7 h.out D H
 have hj:ep∈atlas (zS n) (a9 p q n b1 b2):=⟨D,c0,H,c1,rfl⟩;let b3:a9 p q n b1 b2:=a9.mk' (b4,br)
 have cz:b3∈ep.source:=⟨d',e0⟩;set y:=aa n (e U)
 set d2:=aa p (D b4)
 set d3:=aa q (H br)
 set yp:=aa n (ep b3)
 have f1:yp∈an ep:=by simp[an,yp,ep.map_source cz]
 have dv:cF h.out yp=d2:=by ext i;change aa n (aB h.out (D b4,H br)) (aQ h.out (inl i))=_;simp[aB,d2]
 have dP:cD h.out yp=d3:=by ext j;change aa n (aB h.out (D b4,H br)) (aQ h.out (inr j))=_;simp[aB,d3]
 obtain⟨g1,c2⟩:=bP (al o c0)
  (show d2∈an D by simp[an,d2,D.map_source d'])
 obtain⟨ga,c3⟩:=bP (al B c1)
  (show d3∈an H by simp[an,d3,H.map_source e0])
 let W:=aQ h.out
 let τ:=W.symm.trans σ
 let c5:Fin n->ai n:=λ s=>b (τ s)
 let ε:ai n:=λ s=>match W.symm s with | inl _=>κ | inr _=> -κ
 have a' s t:aj (ac g e) y (c5 s) (c5 t)=if s=t then 1 else 0:=by simp[c5,hb,τ.injective.eq_iff]
 have dq s:ae (ac g e) y*ᵥc5 s=ε s•c5 s:=by
  simp only[c5,τ,Equiv.trans_apply,gc,ε]
  rcases W.symm s with i | j<;>simp[hd,hf]
 let V:Fin n->ai n:=λ s=>match W.symm s with
  | inl i=>λ k=>match W.symm k with | inl i'=>g1 i i' | inr _=>0
  | inr j=>λ k=>match W.symm k with | inl _=>0 | inr j'=>ga j j'
 have ew(F:ai n):∑k,F k=(∑i:Fin p,F (W (inl i)))+(∑j:Fin q,F (W (inr j))):=by rw[<-W.sum_comp,l5]
 have d1 s t:aj (ac (aN (n:=n) o B) ep) yp (V s) (V t)=if s=t then 1 else 0:=by
  dsimp only[aj];rw[cg o B c0 c1 f1,ew];simp only[ew,aM,W,it,dv,dP]
  rcases hs:W.symm s with ey | eN<;>rcases ht:W.symm t with ez | eS
  · have:(s=t)↔(ey=ez):=by rw[<-W.symm.injective.eq_iff,hs,ht];simp
    simpa[V,W,hs,ht,this,aj]using c2 ey ez
  · have:s≠t:=λ he=>by rw[he,ht]at hs;cases hs
    simp[V,W,hs,ht,this]
  · have:s≠t:=λ he=>by rw[he,ht]at hs;cases hs
    simp[V,W,hs,ht,this]
  · have:(s=t)↔(eN=eS):=by rw[<-W.symm.injective.eq_iff,hs,ht];simp
    simpa[V,W,hs,ht,this,aj]using c3 eN eS
 have e3:=fe (al g he) (by simp[an,y,e.map_source c4]) hW a' dq
 have ea J O P S:(∑i,∑j,∑k,∑l,V J i*V O j*V P k*V S l*az (ac (aN (n:=n) o B) ep) yp i j k l)=(ε J+ε O)*((if J=S then 1 else 0)*(if O=P then 1 else 0) -
   (if O=S then 1 else 0)*(if J=P then 1 else 0)):=by
  have hy:∀m i j k,aq (ac (aN (n:=n) o B) ep) yp m i j k=aq (aM h.out (ac o D) (ac B H)) yp m i j k:=by
   have gc:=g2 ((aW _).mem_nhds f1) λ z hz=>cg o B c0 c1 hz
   have hi:ab (ac (aN (n:=n) o B) ep)=ᶠ[z0 yp]
     ab (aM h.out (ac o D) (ac B H)):=by
    filter_upwards[gc.eventually_nhds]with z hz;ext a b c
    have gX t u v:pd t (λ w=>ac (aN (n:=n) o B) ep w u v) z=pd t (λ w=>aM h.out (ac o D) (ac B H) w u v) z:=by
     have hu:(λ w=>ac (aN (n:=n) o B) ep w u v)=ᶠ[z0 z]
       (λ w=>aM h.out (ac o D) (ac B H) w u v):=
      hz.mono λ w hw=>jH hw u v
     simp only[pd,hu.fderiv_eq]
    dsimp only[ab,au];rw[hz.self_of_nhds];simp only[gX]
   intro m i j k
   have gX t u v w:pd t (λ z=>ab (ac (aN (n:=n) o B)
     ep) z u v w) yp=pd t (λ z=>ab (aM h.out (ac o D)
     (ac B H)) z u v w) yp:=by
    have hm:=hi.mono λ z hz=>jI (jI (jI hz u) v) w;simp[pd,fderiv_eq hm]
   simp[aq,hi.self_of_nhds,gX]
  have g' i j k l:az (ac (aN (n:=n) o B) ep) yp i j k l=match W.symm i,W.symm j,W.symm k,W.symm l with
    | inl a,inl b,inl c,inl d=>az (ac o D) d2 a b c d
    | inr a,inr b,inr c,inr d=>az (ac B H) d3 a b c d
    | _,_,_,_=>0:=by
   have hr a b:ac (aN (n:=n) o B) ep yp a b=aM h.out (ac o D) (ac B H) yp a b:=jH (cg o B c0 c1 f1) a b;dsimp only[az]
   simp only[hy,hr,(dk h.out (al o c0) (al B c1)).1 yp
    ⟨by rw[dv];simp[an,d2,D.map_source d'],by rw[dP];simp[an,d3,H.map_source e0]⟩]
   rw[<-W.sum_comp];simp only[l5]
   rcases hi':W.symm i with a | a<;>rcases hj':W.symm j with b | b<;>rcases hk':W.symm k with c | c<;>rcases hl':W.symm l with d | d<;>simp[aM,W,hl',dv,dP]
  have hg:∀{d:ℕ} (gm:y5 d) (pt:ai d) (K:Q)
    (hR:∀l a b c,aq gm pt l a b c=K*((if l=a then 1 else 0)*gm pt b c - (if l=b then 1 else 0)*gm pt a c)) (u v w z:ai d),
    (∑a,∑b,∑c,∑l,u a*v b*w c*z l*az gm pt a b c l)=
    K*(aj gm pt z u*aj gm pt v w-aj gm pt z v*aj gm pt u w):=by
   intro d gm pt K hR u v w z;simp only[dC hR,kr,jx]
   have p1:(∑a,∑b,∑c,∑l,u a*v b*w c*z l*(K*(gm pt l a*gm pt b c)))=K*(aj gm pt z u*aj gm pt v w):=by
    have e1:aj gm pt z u=∑a,u a*∑l,gm pt l a*z l:=by rw[aj,jt];exact sc λ a=>by rw[ju];exact sc λ l=>by ring
    have e2:aj gm pt v w=∑b,v b*∑c,gm pt b c*w c:=by rw[aj];exact sc λ b=>by rw[ju];exact sc λ c=>by ring
    symm;rw[e1,e2];simp only[jv];rw[ju];refine sc λ a=>?_
    simp only[kn];simp_rw[jv];simp only[ju];rw[jt];refine sc λ b=>?_
    rw[jt];exact z6 λ c l=>by ring
   have p2:(∑a,∑b,∑c,∑l,u a*v b*w c*z l*(K*(gm pt l b*gm pt a c)))=K*(aj gm pt z v*aj gm pt u w):=by
    have e1:aj gm pt u w=∑a,u a*∑c,gm pt a c*w c:=by rw[aj];exact sc λ a=>by rw[ju];exact sc λ c=>by ring
    have e2:aj gm pt z v=∑b,v b*∑l,gm pt l b*z l:=by rw[aj,jt];exact sc λ b=>by rw[ju];exact sc λ l=>by ring
    symm;rw[ko (aj gm pt z v),e1,e2];simp only[jv];rw[ju];refine sc λ a=>?_
    simp only[kn];simp_rw[jv];simp only[ju];rw[jt];exact y2 λ b c l=>by ring
   rw[p1,p2]
  have hl(F:y9 n):(∑i,∑j,∑k,∑l,F i j k l)=∑i:Fin p ⊕ Fin q,∑j:Fin p ⊕ Fin q,∑k:Fin p ⊕ Fin q,∑l:Fin p ⊕ Fin q,F (W i) (W j) (W k) (W l):=by simp_rw[<-W.sum_comp]
  rw[hl];dsimp only[ε];simp only[g',V,W,it,l5]
  rcases h1:W.symm J with f2 | f2<;>rcases h2:W.symm O with ft | ft<;>rcases h3:W.symm P with fz | fz<;>rcases h4:W.symm S with f' | f'<;>simp only[<-W.symm.injective.eq_iff,h1,h2,h3,h4,it,reduceCtorEq,inl.injEq,inr.injEq,↓reduceIte,kw,kv,jz,kx,ky,kA,add_neg_cancel,neg_add_cancel]
  · rw[hg _ _ _ el,c2,c2,c2,c2];simp only[eq_comm];ring
  · rw[hg _ _ _ em,c3,c3,c3,c3];simp only[eq_comm];ring
 let Y:aL n:=λ i s=>c5 s i
 let ec:aL n:=λ i s=>V s i
 have ej:Yᵀ*ac g e y*Y=1:=by ext s t;rw[iD,<-a' s t];rw[iC,aj];simp only[iC,jv];rw[jt];exact z6 λ _ _=>by rw[iz];ring
 have ef:Y.det≠0:=λ h0=>by have:=jG Matrix.det ej;simp[det_mul,h0]at this
 let A:=ec*Y⁻¹
 have c'(w:ai n):w=λ i=>∑s,(Y⁻¹*ᵥw) s*c5 s i:=by
  have:Y*ᵥ(Y⁻¹*ᵥw)=w:=by rw[iJ,iS _ ef.isUnit,iP]
  ext i;simpa[Y,mulVec,dotProduct,mul_comm]using(jI this i).symm
 have b'(w:ai n):A*ᵥw=λ i=>∑s,(Y⁻¹*ᵥw) s*V s i:=by change(ec*Y⁻¹)*ᵥw=_;rw[<-iJ];ext i;simp[ec,mulVec,dotProduct,mul_comm]
 have hn u v:aj (ac (aN (n:=n) o B) ep) yp (A*ᵥu) (A*ᵥv)=aj (ac g e) y u v:=by
  have es(gm:y5 n) (pt:ai n) (vb:Fin n->ai n) (gN:∀s t,aj gm pt (vb s) (vb t)=if s=t then 1 else 0) (d4 dp:ai n):aj gm pt (λ i=>∑s,d4 s*vb s i) (λ i=>∑t,dp t*vb t i)=∑s,d4 s*dp s:=by
   trans (∑s,∑t,d4 s*dp t*aj gm pt (vb s) (vb t))
   · have hv:∀i j,gm pt i j*(∑s,d4 s*vb s i)*(∑t,dp t*vb t j)=∑s,∑t,d4 s*dp t*(gm pt i j*vb s i*vb t j):=λ i j=>by
      conv_lhs=>arg 1;rw[ju]
      simp only[jv];refine sc λ s=>?_
      rw[ju];exact sc λ t=>by ring
     dsimp only[aj];simp_rw[hv]
     conv_lhs=>arg 2;ext i;rw[jt]
     rw[jt];refine sc λ s=>?_
     conv_lhs=>arg 2;ext i;rw[jt]
     rw[jt];refine sc λ t=>?_
     simp only[ju]
   · simp[gN]
  rw[b' u,b' v,es _ _ _ d1]
  conv_rhs=>rw[c' u,c' v]
  rw[es _ _ _ a']
 let L:zS n→ₗ[Q] zS n:=(ar ep yp).comp ((Matrix.mulVecLin A).comp (aH e y))
 have ho:∀u v,(aN (n:=n) o B).inner b3 (L u) (L v)=g.inner U u v:=by
  intro u v;have h1:=a3 (aN (n:=n) o B) ep yp (A*ᵥaH e y u) (A*ᵥaH e y v);have h2:aj (ac g e) y (aH e y u) (aH e y v)=g.inner (ah e y) u v:=by refine(a3 g e y _ _).trans ?_;have hk:y∈an e:=e.map_source c4;rw[aV he hk u,aV he hk v]
  have p1:ah ep yp=b3:=by simp[ah,yp,ep.left_inv cz]
  have p2:ah e y=U:=by simp[ah,y,e.left_inv c4]
  exact(p1▸h1).symm.trans ((hn _ _).trans (p2▸h2))
 refine⟨L,cp g (aN (n:=n) o B) ho he c4 hj cz λ a b c d=>?_⟩
 have e' w:bb e ep U b3 L*ᵥw=A*ᵥw:=by
  have hc i:bb e ep U b3 L*ᵥsingle i 1=A*ᵥsingle i 1:=by
   have h1:(zM e.symm (e U) (bh i):zS n)=ar e y (zQ i):=by change _=zM e.symm ((aa n).symm (aa n (e U))) (bh i);rw[h8]
   have hp:L (ar e y (zQ i))=ar ep yp (A*ᵥsingle i 1):=by change ar ep yp (A*ᵥaH e y (ar e y (zQ i)))=_;rw[aU he (show y∈an e from e.map_source c4)]
   have hx:=aU hj f1 (A*ᵥsingle i 1);have hA:∀(q:a9 p q n b1 b2) (hq:q=b3),aa n (zM ep q (ar ep yp (A*ᵥsingle i 1)))=A*ᵥsingle i 1->aa n (zM ep b3 (ar ep yp (A*ᵥsingle i 1)))=A*ᵥsingle i 1:=by rintro _ rfl hh;exact hh
   rw[iQ];ext r;change bb e ep U b3 L r i=_;have gb:(L (ar e y (zQ i)):zS n)=ar ep yp (A*ᵥsingle i 1):=hp;have ha:=hA _ (by simp[ah,yp,ep.left_inv cz]) hx;dsimp only[bb];rw[h1];exact jI ((jG (λ t:zS n=>aa n (zM ep b3 t)) gb).trans ha) r
  have hw:w=∑i,w i•single i 1:=by ext r;simp[single_apply]
  conv_lhs=>rw[hw]
  conv_rhs=>rw[hw]
  simp only[Matrix.mulVec_sum,iK,hc]
 have eb:∀(R:y9 n) (vb:Fin n->ai n)
   (ca cb cc cd:ai n),
   (∑i,∑j,∑k,∑l,(∑s,ca s*vb s i)*(∑s,cb s*vb s j)*(∑s,cc s*vb s k)*(∑s,cd s*vb s l)*R i j k l)=
   ∑J,∑O,∑P,∑S,ca J*cb O*cc P*cd S*(∑i,∑j,∑k,∑l,vb J i*vb O j*vb P k*vb S l*R i j k l):=by
  intro R vb ca cb cc cd
  have mv i j k l:(∑s,ca s*vb s i)*(∑s,cb s*vb s j)*(∑s,cc s*vb s k)*(∑s,cd s*vb s l)*R i j k l=∑J,∑O,∑P,∑S,ca J*cb O*cc P*cd S*(vb J i*vb O j*vb P k*vb S l*R i j k l):=by
   trans (∑J,∑O,∑P,∑S,(ca J*vb J i)*(cb O*vb O j)*(cc P*vb P k)*(cd S*vb S l)*R i j k l)
   · rw[fl]
   · exact y3 λ _ _ _ _=>by ring
  simp_rw[mv];rw[bI];refine sc λ J=>?_
  rw[bI];refine sc λ O=>?_
  rw[bI];refine sc λ P=>?_
  rw[bI];refine sc λ S=>?_
  simp only[ju]
 dsimp only;rw[e' a,e' b,e' c,e' d,b' a,b' b,b' c,b' d,eb]
 conv_rhs=>rw[c' a,c' b,c' c,c' d]
 rw[eb];exact y3 λ J O P S=>by rw[ea,e3]
lemma dU{H ψ:y6 2}{c:y7 2}(c4:zD H {x:ai 2 | 0<x 1})(eb:zD ψ {x:ai 2 | 0<x 1})(r:∀x:ai 2,0<x 1->0<H x 1)(cc:∀x:ai 2,0<x 1->0<ψ x 1)(em:∀x:ai 2,0<x 1->ψ (H x)=x)(e3:∀x:ai 2,0<x 1->H (ψ x)=x)(ev:∀x:ai 2,0<x 1->0<c x)(e0:∀x:ai 2,0<x 1->∀i j:Fin 2,((H x 1)^2)⁻¹*(aw H x 0 i*aw H x 0 j+aw H x 1 i*aw H x 1 j)=c x*((x 1)^2)⁻¹*(if i=j then 1 else 0)):∀x:ai 2,0<x 1->c x=1:=by
 let H2:y4 2:={x | 0<x 1}
 have J:lx H2:=mr j7 (j8 1)
 have dv:IsPreconnected H2:=(show Convex Q H2 from λ x l y hy a b ha hb hB=>by
  change 0<a*x 1+b*y 1;rcases eq_or_lt_of_le ha with rfl | hN
  · simp only[kv,ky]at hB ⊢;rwa[hB,kt]
  · exact kY (kW hN l) (kZ hb (le_of_lt hy))).isPreconnected
 let es:y7 2:=λ x=>c x*(H x 1/x 1)^2
 have b1 x (l:x∈H2):=kW (ev x l) (kS (kX (r x l) l))
 have P x (l:x∈H2):aw H x 0 0^2+aw H x 1 0^2=es x∧aw H x 0 1^2+aw H x 1 1^2=es x∧aw H x 0 0*aw H x 0 1+aw H x 1 0*aw H x 1 1=0:=by
  have hp:=pow_ne_zero 2 (r x l).ne';have i':=pow_ne_zero 2 (show(0:Q)<x 1 from l).ne';have hs:=e0 x l 0 0;have hu:=e0 x l 1 1;have ht:=e0 x l 0 1;refine⟨?_,?_,?_⟩
  · simp only[↓reduceIte,ku]at hs
    dsimp only[es];have ey:=(r x l).ne';have eN:x 1≠0:=ll l;field_simp[eN,ey]at hs ⊢;linarith
  · simp only[↓reduceIte,ku]at hu
    dsimp only[es];have ey:=(r x l).ne';have eN:x 1≠0:=ll l;field_simp[eN,ey]at hu ⊢;linarith
  · have cz:(0:Fin 2)≠1:=by norm_num
    simp only[cz,↓reduceIte,kw]at ht;exact(kF.mp ht).resolve_left (inv_ne_zero hp)
 have c1 x (l:x∈H2):(aw H x 0 0=aw H x 1 1∧aw H x 0 1= -aw H x 1 0∧0<(aw H x).det)∨(aw H x 0 0= -aw H x 1 1∧aw H x 0 1=aw H x 1 0∧(aw H x).det<0):=by
  obtain⟨h1,h2,h3⟩:=P x l;have il:=b1 x l;set a:=aw H x 0 0;set b:=aw H x 0 1;set p:=aw H x 1 0;set q:=aw H x 1 1
  have ef:(a*q-b*p)^2=es x^2:=by
   calc
    (a*q-b*p)^2
     =(a^2+p^2)*(b^2+q^2)-(a*b+p*q)^2:=by ring
    _=es x^2:=by rw[h1,h2,h3];ring
  have hS:(aw H x).det=a*q-b*p:=Matrix.det_fin_two _;rcases sq_eq_sq_iff_eq_or_eq_neg.mp ef with hd | hd
  · left
    have hG:(a-q)^2+(b+p)^2=0:=by linarith
    refine⟨kD.mp (kG.mp (by nlinarith)),eq_neg_of_add_eq_zero_left (kG.mp (by nlinarith)),by linarith⟩
  · right
    have hG:(a+q)^2+(b-p)^2=0:=by linarith
    refine⟨eq_neg_of_add_eq_zero_left (kG.mp (by nlinarith)),kD.mp (kG.mp (by nlinarith)),by linarith⟩
 have b2:lA (λ x=>(aw H x).det) H2:=by have hj a i:=bW J (jT.mp c4 a) i;exact(de hj).continuousOn
 have ga:(∀x∈H2,0<(aw H x).det)∨(∀x∈H2,(aw H x).det<0):=by
  let dp:y4 2:={x | 0<(aw H x).det}
  let d4:y4 2:={x | (aw H x).det<0}
  have ez:H2⊆dp∪d4:=λ x l=>by
   rcases c1 x l with⟨-,-,h⟩ | ⟨-,-,h⟩
   · exact Or.inl h
   · exact Or.inr h
  have f2:Disjoint (H2∩dp) (H2∩d4):=Set.disjoint_left.mpr λ z h1 h2=>lt_irrefl _ (lt_trans (show(aw H z).det<0 from h2.2) (show 0<(aw H z).det from h1.2));have hX:lx (H2∩dp):=z7 b2 J isOpen_Ioi;have hY:lx (H2∩d4):=z7 b2 J isOpen_Iio;by_cases cz:(H2∩dp).Nonempty
  · left;intro x l;by_contra hW
    have hi:(H2∩d4).Nonempty:=⟨x,l,(ez l).resolve_left hW⟩
    obtain⟨y,_,i1,i2⟩:=dv (H2∩dp) (H2∩d4) hX hY
     (λ z U=>(ez U).imp (λ h=>⟨U,h⟩) (λ h=>⟨U,h⟩))
     (let ⟨z,U⟩:=cz;⟨z,U.1,U⟩) (let ⟨z,U⟩:=hi;⟨z,U.1,U⟩)
    exact Set.disjoint_left.mp f2 i1 i2
  · right;intro x l
    exact(ez l).resolve_left λ hp=>cz ⟨x,l,hp⟩
 let HC:Set ℂ:={z | 0<z.im}
 have hF:∀{F:ℂ->ℂ},gP ℂ F HC->(∀z∈HC,F z∈HC)->∀k∈HC,‖deriv F k‖*k.im≤(F k).im:=by
  intro F ec dq k O;have dP:lx HC:=mr j7 Complex.continuous_im;let D:Q:=k.im
  have ep:0< D:=O;let d:=F k
  have br:0<d.im:=dq k O;let S:ℂ->ℂ:=λ B=>(k.re:ℂ)+Complex.I*(D:ℂ)*((1+B)/(1-B))
  let d1:ℂ->ℂ:=λ w=>(w-d)/(w-starRingEnd ℂ d)
  have ej:∀B∈zB (0:ℂ) 1,1-B≠0:=λ B c' h0=>by have:B=1:=(kD.mp h0).symm;rw[i4,this,norm_one]at c';exact lt_irrefl _ c'
  have W:∀B∈zB (0:ℂ) 1,S B∈HC:=λ B c'=>by
   have hD:‖B‖^2<1:=by have h1:=i4.mp c';nlinarith[ld B]
   have hl:‖B‖^2=B.re^2+B.im^2:=by rw[<-Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
   have hd:0<Complex.normSq (1-B):=Complex.normSq_pos.mpr (ej B c');have g1:((1+B)/(1-B)).re=(1-(B.re^2+B.im^2))/Complex.normSq (1-B):=by rw[Complex.div_re];simp only[Complex.add_re,ms,mu,Complex.sub_im,Complex.one_re,Complex.one_im];ring
   have h':(Complex.I*(D:ℂ)).re=0:=by simp
   change 0<(S B).im;simp only[S,ms,Complex.ofReal_im,ky,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re];have:(0*D-1*0)*((1+B)/(1-B)).im+(0*0+1*D)*((1+B)/(1-B)).re=D*((1+B)/(1-B)).re:=by ring
   have f':((1+B)/(1-B)).re=(1-(B.re^2+B.im^2))/Complex.normSq (1-B):=by rw[Complex.div_re];simp only[Complex.add_re,ms,mu,Complex.sub_im,Complex.one_re,Complex.one_im];field_simp[hd.ne'];ring
   clear g1 h' this;have hT:(0*((1+B)/(1-B)).im+D*((1+B)/(1-B)).re)=D*((1-‖B‖^2)/Complex.normSq (1-B)):=by rw[f',hl];ring
   simpa using(show 0<D*((1+B)/(1-B)).re from
    kW ep (f'▸kX (by linarith) hd))
  have Y:∀w∈HC,w-starRingEnd ℂ d≠0:=λ w hw h0=>by have:=jG Complex.im (kD.mp h0);simp only[Complex.conj_im]at this;have hH:0<w.im:=hw;linarith
  have cd w (hw:w∈HC):d1 w∈zB (0:ℂ) 1:=by
   rw[i4];dsimp only[d1];rw[norm_div];have hd:0<‖w-starRingEnd ℂ d‖:=lf.mpr (Y w hw);rw[div_lt_one hd];have hG:‖w-starRingEnd ℂ d‖^2-‖w-d‖^2=4*w.im*d.im:=by simp only[<-Complex.normSq_eq_norm_sq,Complex.normSq_apply,mu,Complex.sub_im,Complex.conj_re,Complex.conj_im];ring
   have hH:0<w.im:=hw;nlinarith[ld (w-d),kW hH br]
  have b':S 0=k:=by apply Complex.ext<;>simp[S,D]
  have e1:HasDerivAt S (2*Complex.I*(D:ℂ)) 0:=by
   have hq:HasDerivAt (λ B:ℂ=>(1+B)/(1-B)) 2 0:=(((hasDerivAt_id (0:ℂ)).const_add 1).div ((hasDerivAt_const (0:ℂ) 1).sub (hasDerivAt_id 0)) (by norm_num)).congr_deriv (by norm_num);simpa[S,mul_comm,mul_left_comm,mul_assoc]using (hq.const_mul (Complex.I*(D:ℂ))).const_add (k.re:ℂ)
  have fz:HasDerivAt d1 ((2*Complex.I*(d.im:ℂ))⁻¹) d:=by
   have g':d-starRingEnd ℂ d=2*Complex.I*(d.im:ℂ):=by apply Complex.ext<;>(simp;try ring)
   have cz:=Y d br;have hd:=((hasDerivAt_id d).sub_const d).div ((hasDerivAt_id d).sub_const (starRingEnd ℂ d)) cz;refine hd.congr_deriv ?_
   have i0:=Complex.ofReal_ne_zero.mpr br.ne';have hI:=Complex.I_ne_zero;simp only[id_eq,g',kA,kt];field_simp[i0,hI];ring
  have c2:gP ℂ S (zB 0 1):=λ B c'=>(kh _|>.add<|(kh _).mul<|((kh _).add ki).div
   ((kh _).sub ki)
   (ej B c')).differentiableWithinAt
  have c3:gP ℂ d1 HC:=λ w hw=>((ki.sub_const d).div (ki.sub_const _) (Y w hw)).differentiableWithinAt;let h:=d1∘F∘S
  have ei:=c3.comp (ec.comp c2 W) λ B c'=>dq _ (W B c');have ew:Set.MapsTo h (zB 0 1) (zB 0 1):=λ B c'=>cd _ (dq _ (W B c'));have hA:=(ec.differentiableAt (dP.mem_nhds O)).hasDerivAt
  have ft:HasDerivAt h
    ((2*Complex.I*(d.im:ℂ))⁻¹*(deriv F k*(2*Complex.I*(D:ℂ)))) 0:=by
   have h1:HasDerivAt (F∘S) (deriv F k*(2*Complex.I*(D:ℂ))) 0:=HasDerivAt.comp (0:ℂ) (by rwa[b']) e1;have gN:(F∘S) 0=d:=by simp[comp_apply,b',d]
   exact HasDerivAt.comp (0:ℂ) (by rwa[gN]) h1
  have hg:‖deriv h 0‖≤1:=by
   have hU:h 0=0:=by simp[h,b',d,d1]
   have hV:Set.MapsTo h (zB 0 1) (closedBall (h 0) 1):=λ B c'=>by rw[hU];exact ball_subset_closedBall (ew c')
   simpa using Complex.norm_deriv_le_div_of_mapsTo_ball ei hV lh
  rw[ft.deriv]at hg;have hJ:=mul_ne_zero two_ne_zero Complex.I_ne_zero;have ho:=Complex.ofReal_ne_zero.mpr br.ne';have gb:(2*Complex.I*(d.im:ℂ))⁻¹*(deriv F k*(2*Complex.I*(D:ℂ)))=deriv F k*(D:ℂ)/(d.im:ℂ):=by field_simp[hJ,ho]
  rw[gb,norm_div,norm_mul,Complex.norm_of_nonneg ep.le,Complex.norm_of_nonneg br.le,div_le_one br]at hg;exact hg
 let A:ai 2->ℂ:=λ x=>⟨x 0,x 1⟩
 let o:ℂ->ai 2:=λ z i=>if i=0 then z.re else z.im
 have M(z:ℂ):A (o z)=z:=by apply Complex.ext<;>simp[A,o]
 have K(x:ai 2):o (A x)=x:=by ext i;fin_cases i<;>simp[A,o]
 have c5:∀{α:y6 2},zD α H2->(∀x∈H2,aw α x 0 0=aw α x 1 1∧aw α x 0 1= -aw α x 1 0)->gP ℂ (λ z=>A (α (o z))) HC∧∀x∈H2,‖deriv (λ z=>A (α (o z))) (A x)‖^2=aw α x 0 0^2+aw α x 1 0^2:=by
  intro α ih hR;let d2:ai 2→L[Q] ℂ:=(Complex.ofRealCLM.comp (proj 0))+Complex.I•(Complex.ofRealCLM.comp (proj 1))
  let V:ℂ→L[Q] ai 2:=ContinuousLinearMap.pi λ i=>if i=0 then Complex.reCLM else Complex.imCLM
  have ea x:d2 x=A x:=by apply Complex.ext<;>simp[d2,A]
  have e2 z:V z=o z:=by ext i;fin_cases i<;>simp[V,o]
  have f1 x (l:x∈H2):HasDerivAt (λ z=>A (α (o z)))
    ⟨aw α x 0 0,aw α x 1 0⟩ (A x):=by
   have hd:lz α (fderiv Q α x) x:=(ih.contDiffAt (J.mem_nhds l)).differentiableAt iN|>.hasFDerivAt
   have ca:lz (λ z=>d2 (α (V z)))
     (d2.comp ((fderiv Q α x).comp V)) (A x):=
    d2.hasFDerivAt.comp (A x) (((show lz α (fderiv Q α x) (V (A x))by rwa[e2,K]).comp (A x) V.hasFDerivAt))
   simp only[ea,e2]at ca;obtain⟨hO,hP⟩:=hR x l;let w:ℂ:=⟨aw α x 0 0,aw α x 1 0⟩
   have hh:d2.comp ((fderiv Q α x).comp V)=w•(1:ℂ→L[ℂ] ℂ).restrictScalars Q:=by
    ext z
    have hv:V z=z.re•single (0:Fin 2) (1:Q)+z.im•single (1:Fin 2) (1:Q):=by ext i;fin_cases i<;>simp[V]
    have hf:fderiv Q α x (V z)=z.re•(λ a=>aw α x a 0)+z.im•(λ a=>aw α x a 1):=by
     have hZ a v:(fderiv Q α x v) a=fderiv Q (λ y=>α y a) x v:=gZ (((cJ a).hasFDerivAt.comp x hd).fderiv).symm v
     ext a;conv_lhs=>rw[hv]
     simp[map_add,map_smul,hZ,aw,pd,smul_eq_mul]
    simp only[ib,hf,ea,_root_.smul_apply,kk]
    apply Complex.ext<;>simp[A,w,hO,hP]<;>ring
   rw[hh]at ca;have he:w•(1:ℂ→L[ℂ] ℂ).restrictScalars Q=(ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars Q:=ij λ z=>by simp[ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
   rw[he]at ca;exact mn.mpr (hasFDerivAt_iff_isLittleO.mpr ((hasFDerivAt_iff_isLittleO (𝕜:=Q)).mp ca))
  refine⟨λ z U=>?_,λ x l=>?_⟩
  · have l:o z∈H2:=by show 0<z.im;exact U
    have hd:=f1 (o z) l;rw[M]at hd;exact hd.differentiableAt.differentiableWithinAt
  · rw[(f1 x l).deriv,<-Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
 have d':∀(F G:ℂ->ℂ),gP ℂ F HC->(∀z∈HC,deriv F z≠0)->(∀z∈HC,F z∈HC)->(∀z∈HC,G z∈HC)->(∀z∈HC,G (F z)=z)->(∀z∈HC,F (G z)=z)->(∀z∈HC,ContinuousAt G z)->∀k∈HC,‖deriv F k‖*k.im=(F k).im:=by
  intro F G ec cz gm gX hL hK e' k O;have dP:lx HC:=mr j7 Complex.continuous_im;have h1:=hF ec gm k O
  have el w (hw:w∈HC):=((ec.differentiableAt (dP.mem_nhds (gX w hw))).hasDerivAt).of_local_left_inverse
   (e' w hw) (cz _ (gX w hw))
   (g2 (dP.mem_nhds hw) hK)
  have hM:gP ℂ G HC:=λ w hw=>(el w hw).differentiableAt.differentiableWithinAt;have h2:=hF hM gX (F k) (gm k O);rw[(el (F k) (gm k O)).deriv,hL k O,norm_inv]at h2;have hC:=lf.mpr (cz k O);refine le_antisymm h1 ?_
  have:=k0 h2 hC.le;rwa[<-kn,kK hC.ne',kt]at this
 have dP:lx HC:=mr j7 Complex.continuous_im
 have b3:lB o:=kb λ i=>by by_cases h:i=0<;>simp[o,h,Complex.continuous_re,Complex.continuous_im]
 have b4:lB A:=continuous_iff_continuousAt.mpr λ x=>((Complex.ofRealCLM.continuous.comp (j8 0)).add
  ((j7:lB λ _:ai 2=>Complex.I).mul (Complex.ofRealCLM.continuous.comp (j8 1)))).continuousAt
  |>λ hc=>hc.congr (Filter.Eventually.of_forall λ y=>by apply Complex.ext<;>simp[A])
 rcases ga with hm | hk
 · let F:ℂ->ℂ:=λ z=>A (H (o z))
   let G:ℂ->ℂ:=λ z=>A (ψ (o z))
   obtain⟨ec,a'⟩:=c5 c4 λ x l=>by
    rcases c1 x l with⟨h1,h2,-⟩ | ⟨-,-,hD⟩
    · exact⟨h1,h2⟩
    · exact absurd (hm x l) hD.not_gt
   have cz:∀z∈HC,deriv F z≠0:=λ z U h0=>by
    have l:o z∈H2:=by show 0<z.im;exact U
    have hn:=a' (o z) l;rw[M,h0,norm_zero,zero_pow two_ne_zero,(P _ l).1]at hn;exact(b1 _ l).ne hn
   have e' z (U:z∈HC):ContinuousAt G z:=b4.continuousAt.comp<|(eb.continuousOn.continuousAt (J.mem_nhds (by show 0<z.im;exact U))).comp b3.continuousAt
   have h4:=d' F G ec cz
    (λ z U=>r (o z) U)
    (λ z U=>cc (o z) U)
    (λ z U=>by dsimp only[G,F];rw[K,em (o z) U,M])
    (λ z U=>by dsimp only[G,F];rw[K,e3 (o z) U,M])
    e'
   intro x l;have h1:=jG ( · ^2) (h4 (A x) l);simp only[F,K,A]at h1;rw[kU,a' x l,(P x l).1]at h1;dsimp only[es]at h1;have ey:H x 1≠0:=(r x l).ne';have eN:=l.ne';field_simp[ey,eN]at h1;linarith
 ·
  let d3:y6 2:=λ x i=>if i=0 then -x 0 else x 1
  have cb:zF d3:=jU.mpr λ i=>by
   fin_cases i<;>simp[d3]
   · exact(jV Q Q 0).neg
   · exact jV Q Q 1
  have c0 x:d3 (d3 x)=x:=by ext i;fin_cases i<;>simp[d3]
  let eS:=d3∘H
  let hr:=ψ∘d3
  have R:∀x∈H2,∀i,aw eS x 0 i= -aw H x 0 i∧aw eS x 1 i=aw H x 1 i:=λ x l i=>by
   refine⟨?_,rfl⟩;change pd i (λ y=> -H y 0) x= -pd i (λ y=>H y 0) x
   exact fv i
  let F:ℂ->ℂ:=λ z=>A (eS (o z))
  let G:ℂ->ℂ:=λ z=>A (hr (o z))
  obtain⟨ec,a'⟩:=c5 (cb.comp_contDiffOn c4) λ x l=>by
   rcases c1 x l with⟨-,-,hgt⟩ | ⟨h1,h2,-⟩
   · exact absurd (hk x l) (not_lt_of_gt hgt)
   · rw[(R x l 0).1,(R x l 1).2,(R x l 1).1,(R x l 0).2]
     exact⟨by linarith,by linarith⟩
  have cz:∀z∈HC,deriv F z≠0:=λ z U h0=>by
   have l:o z∈H2:=by show 0<z.im;exact U
   have hn:=a' (o z) l;rw[M,h0,norm_zero,zero_pow two_ne_zero,(R _ l 0).1,(R _ l 0).2,neg_sq,(P _ l).1]at hn;exact(b1 _ l).ne hn
  have e' z (U:z∈HC):ContinuousAt G z:=b4.continuousAt.comp<|((eb.comp cb.contDiffOn λ y hy=>by simpa[H2,d3]using hy).continuousOn.continuousAt
   (J.mem_nhds (by show 0<z.im;exact U))).comp b3.continuousAt
  have h4:=d' F G ec cz
   (λ z U=>r (o z) U)
   (λ z U=>cc (d3 (o z)) (by dsimp only[d3];simp only[one_ne_zero,↓reduceIte];exact U))
   (λ z U=>by dsimp only[G,F,eS,hr,comp_apply];rw[K,c0,em (o z) U,M])
   (λ z U=>by dsimp only[G,F,eS,hr,comp_apply];rw[K,e3 (d3 (o z)) (by dsimp only[d3];simp only[one_ne_zero,↓reduceIte];exact U),c0,M])
   e'
  intro x l;have h1:=jG ( · ^2) (h4 (A x) l);simp only[F,K,A]at h1;have gc:eS x 1=H x 1:=rfl;rw[kU,a' x l,(R x l 0).1,(R x l 0).2,neg_sq,(P x l).1,gc]at h1;dsimp only[es]at h1;have ey:H x 1≠0:=(r x l).ne';have eN:=l.ne';field_simp[ey,eN]at h1;linarith
lemma bE{n}{U:y4 n}(hU:lx U)(P:IsPreconnected U){f:y7 n}(hf:∀x∈U,zI f x)(W:∀x∈U,∀i:Fin n,pd i f x=0){k}(l:k∈U):∀x∈U,f x=f k:=by
 have R x (O:x∈U):fderiv Q f x=0:=by refine ij λ v=>by rw[show v=∑i:Fin n,v i•zQ i by ext j;simp[single_apply],lu];simp[map_smul,show ∀i,fderiv Q f x (zQ i)=0 from W x O]
 have D z (H:z∈U):∃r>0,zB z r⊆U∧∀y∈zB z r,f y=f z:=by
  obtain⟨r,L,d⟩:=isOpen_iff.mp hU z H;refine⟨r,L,d,λ y K=>?_⟩
  refine(convex_ball z r).is_const_of_fderivWithin_eq_zero
   (λ w M=>(hf w (d M)).differentiableWithinAt)
   (λ w M=>by rw[fderivWithin_eq_fderiv (g6.uniqueDiffWithinAt M)
    (hf w (d M)),R w (d M)]) K (g4 L)
 let A:y4 n:={x∈U | f x=f k}
 let B:y4 n:={x∈U | f x≠f k}
 have S:lx A:=isOpen_iff.mpr λ z ⟨H,Y⟩=>by obtain⟨r,L,d,o⟩:=D z H;exact⟨r,L,λ y K=>⟨d K,(o y K).trans Y⟩⟩
 have V:lx B:=isOpen_iff.mpr λ z ⟨H,J⟩=>by obtain⟨r,L,d,o⟩:=D z H;exact⟨r,L,λ y K=>⟨d K,λ Y=>J ((o y K).symm.trans Y)⟩⟩
 intro x O;by_contra J
 obtain⟨y,-,hy1,hy2⟩:=P A B S V
  (λ z H=>by by_cases h:f z=f k;exact Or.inl ⟨H,h⟩;exact Or.inr ⟨H,h⟩)
  ⟨k,l,l,rfl⟩ ⟨x,O,O,J⟩
 exact hy2.2 hy1.2
def aI{n}(x:ai n):Q:=∑i,x i^2
lemma bj{n}{x:ai n}:0<aI x↔x≠0:=by
 constructor
 · rintro hp rfl;simp[aI]at hp
 · intro d
   obtain⟨i,h⟩:∃i,x i≠0:=Function.ne_iff.mp d;exact lo (sq_pos_of_ne_zero h) (lU (λ j _=>kT (x j)) (jF i))
lemma dg{n:ℕ}:zF (aI (n:=n)):=ja λ i _=>(jV Q Q i).pow 2
lemma eC{n}(p x:ai n)(i:Fin n):pd i (λ y=>aI (y-p)) x=2*(x i-p i):=by
 have h j:zI (λ y:ai n=>(y j-p j)^2) x:=((kj j x).sub_const (p j)).pow 2;change pd i (λ y=>∑j,(y j-p j)^2) x=_
 rw[bc univ (λ j _=>h j)]
 have d j:pd i (λ y:ai n=>(y j-p j)^2) x=if j=i then 2*(x j-p j)else 0:=by
  have k:lz (λ y:ai n=>(y j-p j)^2)
    ((2*(x j-p j))•cJ j) x:=by
   have:=(((cJ j).hasFDerivAt (x:=x)).sub_const (p j)).pow 2;simpa[pow_one]using this
  rw[pd,k.fderiv];simp[single_apply]
 simp[d]
lemma e8{n}(a:Q)(v:ai n):aI (a•v)=a^2*aI v:=by simp only[aI,iV,kk,kU,<-ju]
lemma fw{n}{A:aL n}(d:Aᵀ*A=1)(w:ai n):aI (A*ᵥw)=aI w:=by
 have h:dotProduct (A*ᵥw) (A*ᵥw)=dotProduct w w:=by rw[dotProduct_mulVec,Matrix.vecMul_mulVec];rw[d,Matrix.vecMul_one]
 simpa only[aI,dotProduct,sq]using h
def ax{n}(p x:ai n):ai n:=p+(aI (x-p))⁻¹•(x-p)
lemma d9{n}(p x:ai n):ax p x-p=(aI (x-p))⁻¹•(x-p):=kB _ _
lemma dJ{n}{p x:ai n}(h:x≠p):aI (ax p x-p)=(aI (x-p))⁻¹:=by have d:=bj.mpr (kE.mpr h);rw[d9];dsimp only[aI];simp only[iV,kk,kU,<-ju];field_simp[d.ne']
lemma bM{n}{p x:ai n}(i:x≠p):ax p (ax p x)=x:=by
 have d:=bj.mpr (kE.mpr i);have h:aI ((aI (x-p))⁻¹•(x-p))=(aI (x-p))⁻¹:=by rw[e8];field_simp[d.ne']
 simp only[ax,kB,h,kM,kl,kK d.ne',km,add_sub_cancel]
lemma eA{n}{p x:ai n}(d:x≠p):ax p x≠p:=by rw[<-kE,<-bj,dJ d];exact kN.mpr (bj.mpr (kE.mpr d))
lemma bZ{n}(p:ai n):zD (ax p) {x:ai n | x≠p}:=by
 have i:zD (λ x=>aI (x-p)) {x | x≠p}:=(dg.comp (jZ.sub jY)).contDiffOn
 have d:zD (λ x=>(aI (x-p))⁻¹) {x | x≠p}:=λ x k=>by
  have j:=bj.mpr (kE.mpr k);have l:zG (λ t:Q=>exp (-log t)) (aI (x-p)):=contDiff_exp.contDiffAt.comp _ (contDiffAt_log.mpr j.ne').neg;have h:(λ t:Q=>exp (-log t))=ᶠ[z0 (aI (x-p))] Inv.inv:=by filter_upwards[lt_mem_nhds j]with t ht;rw[exp_neg,exp_log ht]
  exact(l.congr_of_eventuallyEq h.symm).comp_contDiffWithinAt x (i x k)
 exact jW.add (d.smul (j0.sub jW))
lemma fB{n}{p x:ai n}(r:x≠p)(c i:Fin n):aw (ax p) x c i=(aI (x-p))⁻¹*((if c=i then 1 else 0)-2*(aI (x-p))⁻¹*(x c-p c)*(x i-p i)):=by
 have o:=bj.mpr (kE.mpr r);have k:zI (λ y=>aI (y-p)) x:=(dg.comp (jZ.sub jY)).contDiffAt.differentiableAt iN
 have d:lz (λ y=>(aI (y-p))⁻¹)
   (-(aI (x-p)^2)⁻¹•fderiv Q (λ y=>aI (y-p)) x) x:=
  (lX o.ne').comp_hasFDerivAt x k.hasFDerivAt
 have h:pd i (λ y=>(aI (y-p))⁻¹) x= -2*(aI (x-p))⁻¹^2*(x i-p i):=by
  rw[pd,d.fderiv];simp only[_root_.smul_apply,kk];change -(aI (x-p)^2)⁻¹*pd i (λ y=>aI (y-p)) x=_
  rw[eC];field_simp[o.ne']
 have l:zI (λ y:ai n=>y c-p c) x:=(kj c x).sub_const (p c);have j:pd i (λ y:ai n=>y c-p c) x=if c=i then 1 else 0:=by rw[pd,((jQ c x).sub_const (p c)).fderiv];simp[single_apply]
 change pd i (λ y=>p c+(aI (y-p))⁻¹*(y c-p c)) x=_
 change pd i (λ y=>p c+(λ z=>(aI (z-p))⁻¹*(z c-p c)) y) x=_
 rw[dd (kh _) (d.differentiableAt.fun_mul l),b7,ky,a2 d.differentiableAt l,h,j];ring
lemma da{n}{p x:ai n}(k:x≠p):(aw (ax p) x)ᵀ*aw (ax p) x=(aI (x-p))⁻¹^2•(1:aL n):=by
 have z:=bj.mpr (kE.mpr k);let r:=aI (x-p)
 have A:=z.ne';have h:∑c,(x c-p c)^2=r:=rfl;ext i j;simp only[iC,iz,fB k,iB,iD,kk];change(∑c,r⁻¹*((if c=i then 1 else 0)-2*r⁻¹*(x c-p c)*(x i-p i))*(r⁻¹*((if c=j then 1 else 0)-2*r⁻¹*(x c-p c)*(x j-p j))))=r⁻¹^2*if i=j then 1 else 0
 have d c:r⁻¹*((if c=i then 1 else 0)-2*r⁻¹*(x c-p c)*(x i-p i))*(r⁻¹*((if c=j then 1 else 0)-2*r⁻¹*(x c-p c)*(x j-p j)))=r⁻¹^2*((if c=i then (if c=j then (1:Q)else 0)else 0) -
   (if c=i then 2*r⁻¹*(x c-p c)*(x j-p j)else 0) -
   (if c=j then 2*r⁻¹*(x c-p c)*(x i-p i)else 0)+
   4*r⁻¹^2*(x i-p i)*(x j-p j)*(x c-p c)^2):=by
  by_cases l:c=i<;>by_cases o:c=j<;>by_cases v:i=j<;>subst_vars<;>simp_all<;>ring
 simp_rw[d,<-ju,jw,jx,<-ju,h];simp only[jA,jF,↓reduceIte];congr 1;field_simp[A];ring
inductive bm (n:ℕ)where
 | sim (lam:Q) (A:aL n) (b:ai n)
 | inv (lam:Q) (A:aL n) (p b:ai n)
def bm.WF{n:ℕ}:bm n->Prop
 | .sim d A _=>0<d∧Aᵀ*A=1
 | .inv d A _ _=>0<d∧Aᵀ*A=1
def bm.dom{n:ℕ}:bm n->y4 n
 | .sim _ _ _=>zU
 | .inv _ _ p _=>{x | x≠p}
def bm.eval{n:ℕ}:bm n->y6 n
 | .sim lam A b,x=>lam•(A*ᵥx)+b
 | .inv lam A p b,x=>(lam*(aI (x-p))⁻¹)•(A*ᵥ(x-p))+b
def bm.scale{n:ℕ}:bm n->y7 n
 | .sim lam _ _,_=>lam
 | .inv lam _ p _,x=>lam*(aI (x-p))⁻¹
lemma bm.gu{n}{T:bm n}(h:T.WF){x}(i:x∈T.dom):0<T.scale x:=by
 cases T with
 | sim d A b=>exact h.1
 | inv d A p b=>exact kW h.1 (kN.mpr (bj.mpr (kE.mpr i)))
lemma bm.gy{n}{T:bm n}(D:T.WF){x}(H:x∈T.dom):(aw T.eval x)ᵀ*aw T.eval x=(T.scale x)^2•(1:aL n):=by
 cases T with
 | sim d A b=>
  have B:aw (bm.eval (.sim d A b)) x=d•A:=by
   ext c i
   have J:lz (λ y:ai n=>d*(∑j,A c j*y j)+b c)
     (d•∑j,A c j•cJ j) x:=by
    simpa using((HasFDerivAt.sum λ j (_:j∈univ)=>(jQ j x).const_mul (A c j)).const_mul d).add_const (b c)
   change pd i (λ y:ai n=>d*(∑j,A c j*y j)+b c) x=d*A c i
   rw[pd,J.fderiv];simp[single_apply]
  rw[B,iy,iH,iI,D.2,kl,sq];rfl
 | inv d A p b=>
  have r:(λ y=>bm.eval (.inv d A p b) y)=(λ z=>d•(A*ᵥ(z-p))+b)∘ax p:=by
   ext y c;simp only[bm.eval,comp_apply,d9,iK,iW,iV,kk];ring
  have B:aw (bm.eval (.inv d A p b)) x=d•(A*aw (ax p) x):=by
   ext c i;simp only[aw,r];have K z:(d•(A*ᵥ(z-p))+b) c=d*(∑j,A c j*(z j-p j))+b c:=by simp[mulVec,dotProduct]
   have o:lz (λ z:ai n=>(d•(A*ᵥ(z-p))+b) c)
     (d•∑j,A c j•cJ j) (ax p x):=by
    simp_rw[K];simpa using((i7 λ j (_:j∈univ)=>(((cJ j).hasFDerivAt (x:=ax p x)).sub_const (p j)).const_mul (A c j)).const_mul d).add_const (b c)
   have v:=((bZ p).contDiffAt (isOpen_ne.mem_nhds H)).differentiableAt iN;have h:=dX o.differentiableAt v i;change pd i ((λ z:ai n=>(d•(A*ᵥ(z-p))+b) c)∘ax p) x=_;rw[h];have l j:pd j (λ z:ai n=>(d•(A*ᵥ(z-p))+b) c) (ax p x)=d*A c j:=by rw[pd,o.fderiv];simp[single_apply]
   simp only[l,iB,iC,kk,ju,aw];exact sc λ j=>by ring
  rw[B,iy,iA,iH,iI,kl]
  have k:(aw (ax p) x)ᵀ*Aᵀ*(A*aw (ax p) x)=(aw (ax p) x)ᵀ*aw (ax p) x:=by
   calc
    _=(aw (ax p) x)ᵀ*(Aᵀ*A)*aw (ax p) x:=by simp only[iE]
    _=_:=by rw[D.2,iF]
  rw[k,da H,kl];congr 1;dsimp[bm.scale];ring
lemma bm.gv{n}(hn:1≤n){v o:bm n}(K:v.WF)(P:o.WF){W:y4 n}(hW:lx W){k}(B:k∈W)(R:W⊆v.dom)(b1:W⊆o.dom)(c0:∀x∈W,v.eval x=o.eval x):v=o:=by
 let H:Fin n:=⟨0,hn⟩
 have b3 x (hx:x∈W):aw v.eval x=aw o.eval x:=by ext c i;have cc:(λ y=>v.eval y c)=ᶠ[z0 x] λ y=>o.eval y c:=g2 (hW.mem_nhds hx) λ y hy=>jI (c0 y hy) c;simp[aw,pd,cc.fderiv_eq]
 have c5 x (hx:x∈W):(v.scale x)⁻¹=(o.scale x)⁻¹:=by
  have h1:=jH (v.gy K (R hx)) H H;have h2:=jH (o.gy P (b1 hx)) H H;rw[b3 x hx]at h1;have d1:(v.scale x)^2=(o.scale x)^2:=by simpa[smul_apply,one_apply]using h1.symm.trans h2
  have cz:=bm.gu K (R hx);have c':=o.gu P (b1 hx);congr 1;nlinarith
 have L(O:Q) (p:ai n) (x:ai n) (i:Fin n):pd i (λ y=>(O*(aI (y-p))⁻¹)⁻¹) x=2*O⁻¹*(x i-p i):=by
  have c2:(λ y=>(O*(aI (y-p))⁻¹)⁻¹)=λ y=>O⁻¹*aI (y-p):=by ext y;rw[mul_inv,kM]
  rw[c2,aE (f:=λ y=>aI (y-p)) _ ((dg.comp (jZ.sub jY)).contDiffAt.differentiableAt iN),eC];ring
 have D(O:Q) (p:ai n) (x:ai n):pd H (pd H (λ y=>(O*(aI (y-p))⁻¹)⁻¹)) x=2*O⁻¹:=by have c2:=funext λ y=>L O p y H;rw[c2,aE _ ((kj H x).sub_const _),pd,((jQ H x).sub_const (p H)).fderiv];simp
 have c1:(λ y=>(v.scale y)⁻¹)=ᶠ[z0 k] λ y=>(o.scale y)⁻¹:=g2 (hW.mem_nhds B) c5
 have S i:pd i (λ y=>(v.scale y)⁻¹)=ᶠ[z0 k]
   pd i (λ y=>(o.scale y)⁻¹):=by
  filter_upwards[hW.mem_nhds B]with y hy;have h':(λ z=>(v.scale z)⁻¹)=ᶠ[z0 y] λ z=>(o.scale z)⁻¹:=g2 (hW.mem_nhds hy) c5;simp[pd,h'.fderiv_eq]
 have J:pd H (pd H (λ y=>(v.scale y)⁻¹)) k=pd H (pd H (λ y=>(o.scale y)⁻¹)) k:=by simp[pd,(S H).fderiv_eq]
 cases v with
 | sim d V br=>
  cases o with
  | sim r M Y=>
   have b4:d=r:=inv_injective (c5 k B)
   subst b4
   have U(A:aL n) (b:ai n):aw (bm.eval (.sim d A b)) k=d•A:=by
    ext c i
    have hf:lz (λ y:ai n=>d*(∑j,A c j*y j)+b c)
      (d•∑j,A c j•cJ j) k:=by
     simpa using((HasFDerivAt.sum λ j (_:j∈univ)=>(jQ j k).const_mul (A c j)).const_mul d).add_const (b c)
    change pd i (λ y:ai n=>d*(∑j,A c j*y j)+b c) k=d*A c i
    rw[pd,hf.fderiv];simp[single_apply]
   have hA:V=M:=by have h:=b3 k B;rw[U,U]at h;exact(l9 _ K.1.ne') h
   subst hA;have hb:=add_left_cancel (c0 k B);subst hb;rfl
  | inv r M a' Y=>
   have hz:pd H (pd H (λ _:ai n=>d⁻¹)) k=0:=by
    have h0:pd H (λ _:ai n=>d⁻¹)=0:=funext λ _=>by simp[pd]
    rw[h0];simp[pd]
   change pd H (pd H (λ _:ai n=>d⁻¹)) k=pd H (pd H (λ y=>(r*(aI (y-a'))⁻¹)⁻¹)) k at J
   rw[hz,D]at J;exact absurd J.symm (kW lk (kN.mpr P.1)).ne'
 | inv d V l br=>
  cases o with
  | sim r M Y=>
   have hz:pd H (pd H (λ _:ai n=>r⁻¹)) k=0:=by
    have h0:pd H (λ _:ai n=>r⁻¹)=0:=funext λ _=>by simp[pd]
    rw[h0];simp[pd]
   change pd H (pd H (λ y=>(d*(aI (y-l))⁻¹)⁻¹)) k=pd H (pd H (λ _:ai n=>r⁻¹)) k at J
   rw[hz,D]at J;exact absurd J (kW lk (kN.mpr K.1)).ne'
  | inv r M a' Y=>
   change pd H (pd H (λ y=>(d*(aI (y-l))⁻¹)⁻¹)) k=pd H (pd H (λ y=>(r*(aI (y-a'))⁻¹)⁻¹)) k at J
   rw[D,D]at J;have b4:=inv_injective (mul_left_cancel₀ two_ne_zero J);subst b4;have hp:l=a':=by ext i;have b2:=(S i).self_of_nhds;dsimp only[bm.scale]at b2;rw[L,L]at b2;have:=mul_left_cancel₀ (mul_ne_zero two_ne_zero (inv_ne_zero K.1.ne')) b2;linarith
   subst hp;have c3:=R B
   have cb(A:aL n) (b:ai n):aw (bm.eval (.inv d A l b)) k=d•(A*aw (ax l) k):=by
    have he:bm.eval (.inv d A l b)=(λ z=>d•(A*ᵥ(z-l))+b)∘ax l:=by ext y c;simp only[bm.eval,comp_apply,d9,iK,iW,iV,kk];ring
    ext c i;rw[aw,he]
    have ca:lz (λ z:ai n=>(d•(A*ᵥ(z-l))+b) c)
      (d•∑j,A c j•cJ j) (ax l k):=by
     have hg z:(d•(A*ᵥ(z-l))+b) c=d*(∑j,A c j*(z j-l j))+b c:=by simp[mulVec,dotProduct]
     simp_rw[hg];simpa using((i7 λ j (_:j∈univ)=>((jQ j (ax l k)).sub_const (l j)).const_mul (A c j)).const_mul d).add_const (b c)
    have cd:=((bZ l).contDiffAt (isOpen_ne.mem_nhds c3)).differentiableAt iN;change pd i ((λ z:ai n=>(d•(A*ᵥ(z-l))+b) c)∘ax l) k=_;rw[dX ca.differentiableAt cd i]
    have c4 j:pd j (λ z:ai n=>(d•(A*ᵥ(z-l))+b) c)
      (ax l k)=d*A c j:=by
     rw[pd,ca.fderiv];simp[single_apply]
    simp only[c4,iB,iC,kk,ju,aw];exact sc λ _=>by ring
   have b':(aw (ax l) k).det≠0:=λ h0=>by have:=jG Matrix.det (da c3);have hr:=kS (kN.mpr (bj.mpr (kE.mpr c3)));rw[iR,h0,kw,det_smul,det_one,ku]at this;simp only[l4]at this;exact(pow_pos hr n).ne' this.symm
   have hA:V=M:=by have h:=b3 k B;rw[cb V br,cb M Y]at h;have h':=(l9 _ K.1.ne') h;have:=jG ( · *(aw (ax l) k)⁻¹) h';simpa[mul_assoc,mul_nonsing_inv _ b'.isUnit]using this
   subst hA;have hb:=add_left_cancel (c0 k B);subst hb;rfl
lemma ck{n}{U:y4 n}(S:lx U)(b1:IsPreconnected U){d}(o:d∈U){h:y6 n}(R:zD h U){k:Q}(B:0<k)(l:∀x∈U,(aw h x)ᵀ*aw h x=k^2•(1:aL n)):∃(A:aL n) (b:ai n),Aᵀ*A=1∧∀x∈U,h x=k•(A*ᵥx)+b:=by
 let M:y5 n:=λ _=>1
 have b':ag zU M:=ct lv;have O y m i j:ab M y m i j=0:=by simp[ab,M,pd]
 have L:∀x∈U,(aw h x).det≠0:=λ x D h0=>by have:=jG Matrix.det (l x D);rw[iR,h0,kw,det_smul,det_one,ku]at this;simp only[l4]at this;exact(pow_pos (kS B) n).ne' this.symm
 have hd:aA U zU h:=⟨S,λ _ _=>trivial,R,L⟩;have P x (D:x∈U):ad h M x=k^2•(1:aL n):=by rw[aA.gg,show M (h x)=1 from rfl,iF,l x D]
 have a':∀x∈U,∀c i j,pd i (λ y=>aw h y c j) x=0:=λ x D c i j=>by
  have br q r:(λ y=>ad h M y q r)=ᶠ[z0 x]
    λ _=>(k^2•(1:aL n)) q r:=
   g2 (S.mem_nhds D) λ y H=>jH (P y H) q r
  have V m:ab (ad h M) x m i j=0:=by
   dsimp only[ab];have:∀p q r,pd p (λ y=>ad h M y q r) x=0:=λ p q r=>by simp[pd,(br q r).fderiv_eq]
   simp[this]
  have K m:∑e,(aw h x)⁻¹ m e*pd i (λ y=>aw h y e j) x=0:=by have:=bx b' hd D m i j;rw[V m]at this;simpa[O]using this.symm
  exact eU (L x D) K c
 have J x (D:x∈U):aw h x=aw h d:=by
  ext c j
  exact bE S b1
   (λ y H=>((hd.f9 c j).contDiffAt (S.mem_nhds H)).differentiableAt iN)
   (λ y H i=>a' y H c i j) o x D
 let A:aL n:=k⁻¹•aw h d
 have b2:Aᵀ*A=1:=by
  simp only[A,iy,iH,iI,l d o,kl];have:k⁻¹*(k⁻¹*k^2)=1:=by field_simp[B.ne']
  rw[this,km]
 let b:=h d-k•(A*ᵥd)
 refine⟨A,b,b2,λ x D=>?_⟩
 ext c;have hM:k•A=aw h d:=smul_inv_smul₀ B.ne' _;let v:y7 n:=λ y=>h y c-∑j,aw h d c j*y j
 have b3 y (H:y∈U):zI v y:=(((jT.mp R c).contDiffAt (S.mem_nhds H)).differentiableAt iN).fun_sub (i6 λ j _=>(kj j y).const_mul _)
 have W:∀y∈U,∀i,pd i v y=0:=λ y H i=>by
  rw[cB (((jT.mp R c).contDiffAt (S.mem_nhds H)).differentiableAt iN) (i6 λ j _=>(kj j y).const_mul _),bc (f:=λ j z=>aw h d c j*z j) univ λ j _=>(kj j y).const_mul _];have hs j:pd i (λ z:ai n=>aw h d c j*z j) y=if j=i then aw h d c j else 0:=by rw[aE _ (kj j y),pd,(jQ j y).fderiv];simp[single_apply]
  have c0:pd i (λ z=>h z c) y=aw h d c i:=jH (J y H) c i;simp[hs,c0]
 have b4:=bE S b1 b3 W o x D;have Y y:(k•(A*ᵥy)) c=∑j,aw h d c j*y j:=by rw[<-iO,hM];rfl
 simp only[iW,b,iX,Y];dsimp only[v]at b4;linarith
theorem fn{n:ℕ}(hn:3≤n){U:y4 n}(M:lx U)(cz:IsPreconnected U){d:ai n}(H:d∈U){S:y6 n}(e2:zD S U){u:y7 n}(hu:zD u U)(R:∀x∈U,(aw S x)ᵀ*aw S x=exp (2*u x)•(1:aL n)):∃T:bm n,T.WF∧U⊆T.dom∧∀x∈U,S x=T.eval x:=by
 let J:y5 n:=λ _=>1
 have f':ag zU J:=ct lv;have ej:ag U J:=ct M;have ec:∀x∈U,(aw S x).det≠0:=λ x o h0=>by have:=jG Matrix.det (R x o);rw[iR,h0,kw,det_smul,det_one,ku]at this;simp only[l4]at this;exact(pow_pos (exp_pos (2*u x)) n).ne' this.symm
 have hd:aA U zU S:=⟨M,λ _ _=>trivial,e2,ec⟩
 have ez y j k:af J y j k=0:=by
  have hc:∀z m a b,ab J z m a b=0:=λ _ _ _ _=>by simp[ab,J,pd]
  have hr:∀l a b c,aq J y l a b c=0:=λ _ _ _ _=>by simp[aq,hc,pd]
  simp[af,aF,c8,hr]
 have c4:∀x∈U,∀j k,pd j (pd k u) x-pd j u x*pd k u x+(1/2:Q)*(if j=k then 1 else 0)*(∑a,pd a u x^2)=0:=λ x o j k=>by
  have ef:ad S J=ᶠ[z0 x] am u J:=g2 (M.mem_nhds o) λ y K=>by rw[aA.gg,show J (S y)=1 from rfl,iF,R y K];rfl
  have ea:af (ad S J) x j k=af (am u J) x j k:=by
   have d2:ab (ad S J)=ᶠ[z0 x] ab (am u J):=by
    filter_upwards[M.mem_nhds o]with y K;ext m a b;have eS:ad S J=ᶠ[z0 y] am u J:=g2 (M.mem_nhds K) λ z hz=>by rw[aA.gg,show J (S z)=1 from rfl,iF,R z hz];rfl
    have c3 p q r:pd p (λ z=>ad S J z q r) y=pd p (λ z=>am u J z q r) y:=by
     have es:(λ z=>ad S J z q r)=ᶠ[z0 y]
      λ z=>am u J z q r:=eS.mono λ z hz=>jH hz q r
     simp[pd,fderiv_eq es]
    simp[ab,au,eS.self_of_nhds,c3]
   have dq l a b c:aq (ad S J) x l a b c=aq (am u J) x l a b c:=by
    have c3 p q r:pd p (λ z=>ab (ad S J) z l q r) x=pd p (λ z=>ab (am u J) z l q r) x:=by have es:=d2.mono λ z hz=>jI (jI (jI hz l) q) r;simp[pd,fderiv_eq es]
    simp[aq,d2.self_of_nhds,c3]
   simp[af,aF,c8,au,ef.self_of_nhds,dq]
  have h0:af (am u J) x j k=0:=by rw[<-ea,ce f' hd o];simp[ez]
  rw[cU hn ej hu o,ez]at h0;have f2:∀m,ab J x m j k=0:=λ _=>by simp[ab,J,pd]
  have em a b:au J x a b=if a=b then 1 else 0:=by simp[au,J,one_apply]
  have el:J x j k=if j=k then 1 else 0:=by simp[J,one_apply]
  simp only[ky,bt,f2,kv,jz,kz,el,em,kO,kt,kv,jB,jF,↓reduceIte,<-sq]at h0;linarith
 let v:y7 n:=λ x=>exp (-u x)
 have B x:0<v x:=exp_pos _;have D:zD v U:=contDiff_exp.comp_contDiffOn hu.neg
 have br:∀x∈U,∀k,pd k v x= -v x*pd k u x:=λ x o k=>by
  have gN:=(z2 hu (M.mem_nhds o));change pd k (λ y=>exp (-u y)) x=_
  rw[fZ (u:=λ y=> -u y) gN.neg,fv];dsimp only[v];ring
 let α:y7 n:=λ x=>(2*v x)⁻¹*∑a,pd a v x^2
 have a':∀x∈U,∀j k,pd j (pd k v) x=α x*(if j=k then 1 else 0):=λ x o j k=>by
  have ev:=(fx (hu.contDiffAt (M.mem_nhds o)) k).differentiableAt iN;have e1:=(z2 D (M.mem_nhds o));have fz:pd k v=ᶠ[z0 x] λ y=> -v y*pd k u y:=g2 (M.mem_nhds o) λ y K=>br y K k;have ef:pd j (pd k v) x=pd j (λ y=> -v y*pd k u y) x:=by simp[pd,fz.fderiv_eq]
  have h1:=a2 (f:=λ y=> -v y) (g:=λ y=>pd k u y) e1.neg ev;rw[ef,h1,fv,br x o j]
  have e0:α x=(1/2:Q)*v x*∑a,pd a u x^2:=by
   have hs:∑a,pd a v x^2=v x^2*∑a,pd a u x^2:=by rw[ju];exact sc λ a=>by rw[br x o a];ring
   dsimp only[α];rw[hs];have ca:=(B x).ne';field_simp[ca]
  rw[e0];have gb:=c4 x o j k
  have:pd j (pd k u) x=pd j u x*pd k u x -
   (1/2:Q)*(if j=k then 1 else 0)*∑a,pd a u x^2:=by linarith
  rw[this];ring
 have b1:∀x∈U,α x=α d:=by
  have W x (o:x∈U):lz (λ y=>(2*v y)⁻¹)
    ((-(((2*v x)^2)⁻¹))•fderiv Q (λ y=>2*v y) x) x:=by
   have ft:=(((z2 D (M.mem_nhds o))).const_mul 2).hasFDerivAt
   exact((lX (kW lk (B x)).ne').comp_hasFDerivAt x ft).congr_fderiv
    (ij λ w=>by simp)
  have L:∀x∈U,∀m,zI (pd m v) x:=λ x o m=>(fx (D.contDiffAt (M.mem_nhds o)) m).differentiableAt iN
  refine bE M cz
   (λ x o=>(W x o).differentiableAt.fun_mul (i6 λ m _=>(L x o m).pow 2))
   (λ x o i=>?_) H
  have gc:=a2 (f:=λ y=>(2*v y)⁻¹) (g:=λ y=>∑m,pd m v y^2) (W x o).differentiableAt (i6 λ m _=>(L x o m).pow 2)
  have h1:pd i (λ y=>(2*v y)⁻¹) x= -2*(2*v x)⁻¹^2*pd i v x:=by
   rw[pd,(W x o).fderiv];simp only[_root_.smul_apply,kk];change -(((2*v x)^2)⁻¹)*pd i (λ y=>2*v y) x=_
   rw[aE _ ((z2 D (M.mem_nhds o)))];have ca:=(kW lk (B x)).ne';field_simp[ca]
  have h2:pd i (λ y=>∑m,pd m v y^2) x=2*α x*pd i v x:=by
   rw[bc (f:=λ m y=>pd m v y^2) univ λ m _=>(L x o m).pow 2]
   have sub m:pd i (λ y=>pd m v y^2) x=2*pd m v x*pd i (pd m v) x:=by
    have:(λ y=>pd m v y^2)=λ y=>pd m v y*pd m v y:=by ext y;ring
    rw[this,a2 (L x o m) (L x o m)];ring
   simp_rw[sub,a' x o];simp;ring
  change pd i (λ y=>(2*v y)⁻¹*∑m,pd m v y^2) x=0
  rw[gc,h1,h2];dsimp only[α];have ca:=(B x).ne';field_simp[ca];ring
 let a:Q:=α d
 have d1:0≤a:=kZ (inv_nonneg.mpr (kW lk (B d)).le) (jE λ _ _=>kT _);rcases eq_or_lt_of_le d1 with f1 | P
 ·
  have dp:∀x∈U,∀k,pd k v x=0:=λ x o k=>by have h0:=(b1 x o).trans f1.symm;have dv:=(kF.mp h0).resolve_left (inv_ne_zero (kW lk (B x)).ne');exact kG.mp ((jC λ _ _=>kT _).mp dv k (jF _))
  have c5:=bE M cz (λ x o=>(z2 D (M.mem_nhds o))) dp H;let V:Q:=exp (u d)
  have b4:0< V:=exp_pos _;have b3 x (o:x∈U):exp (2*u x)=V^2:=by have dP:u x=u d:=neg_injective (Real.exp_injective (c5 x o));dsimp only[V];rw[dP,<-Real.exp_nat_mul];push_cast;rfl
  obtain⟨A,b,e3,cb⟩:=ck M cz H e2 b4
   λ x o=>by rw[R x o,b3 x o]
  exact⟨.sim V A b,⟨b4,e3⟩,λ _ _=>trivial,cb⟩
 ·
  let p:ai n:=λ k=>d k-a⁻¹*pd k v d
  have c2:∀x∈U,∀k,x k-a⁻¹*pd k v x=p k:=λ x o k=>bE M cz
   (λ y K=>((cJ k).differentiableAt).fun_sub (((fx (D.contDiffAt (M.mem_nhds K)) k).differentiableAt iN).const_mul _))
   (λ y K j=>by
    have e1:=(fx (D.contDiffAt (M.mem_nhds K)) k).differentiableAt iN;change pd j (λ z:ai n=>z k-a⁻¹*pd k v z) y=0
    rw[cB (f:=λ z:ai n=>z k) (g:=λ z=>a⁻¹*pd k v z) (kj k y) (e1.const_mul a⁻¹),a2 (f:=λ _=>a⁻¹) (kh _) e1,b7,kv,ky,a' y K j k,b1 y K];have h1:pd j (λ z:ai n=>z k) y=if k=j then 1 else 0:=by rw[pd,(jQ k y).fderiv];simp[single_apply]
    rw[h1];change(if k=j then 1 else 0)-a⁻¹*(a*if j=k then 1 else 0)=0
    rw[inv_mul_cancel_left₀ P.ne'];by_cases h:k=j<;>simp[h,eq_comm])
   H x o
  have Y:∀x∈U,∀k,pd k v x=a*(x k-p k):=λ x o k=>by have:=c2 x o k;have ha:=P.ne';field_simp[ha]at this;linarith
  have c1 x (o:x∈U):v x=(a/2)*aI (x-p):=by
   have c':=bE (f:=λ y=>v y-(a/2)*aI (y-p)) M cz
    (λ y K=>((z2 D (M.mem_nhds K))).fun_sub (((dg.comp (jZ.sub jY)).contDiffAt.differentiableAt
     (by simp)).const_mul _))
    (λ y K k=>by have eN:zI (λ z:ai n=>aI (z-p)) y:=((dg.comp (jZ.sub jY)).contDiffAt (x:=y)).differentiableAt iN;have ew:=(z2 D (M.mem_nhds K));have gm:=cB (f:=v) (g:=λ z=>(a/2)*aI (z-p)) ew (eN.const_mul (a/2)) k;have ga:=aE (f:=λ z=>aI (z-p)) (a/2) eN k;exact gm.trans (by rw[ga,eC,Y y K k];ring))
    H x o
   have h0:v d=(a/2)*aI (d-p):=by
    have d3:a=(2*v d)⁻¹*∑k,pd k v d^2:=rfl;have hs:∑k,pd k v d^2=a^2*aI (d-p):=by dsimp only[aI];rw[ju];exact sc λ k=>by rw[Y d H k,iX];ring
    rw[hs]at d3;have ca:=(B d).ne';have ha:=P.ne';field_simp[ca,ha]at d3 ⊢;nlinarith
   linarith
  have d4:∀x∈U,x≠p:=λ x o h0=>by have:=B x;rw[c1 x o,h0]at this;simp[aI]at this
  let U':y4 n:={y | y≠p∧ax p y∈U}
  have e':lx U':=(bZ p).continuousOn.isOpen_inter_preimage isOpen_ne M
  have O:U'=ax p '' U:=by
   ext y;constructor
   · rintro⟨K,ep⟩;exact⟨ax p y,ep,bM K⟩
   · rintro⟨x,o,rfl⟩
     exact⟨eA (d4 x o),by rwa[bM (d4 x o)]⟩
  have eb:IsPreconnected U':=O▸ cz.image _ ((bZ p).continuousOn.mono d4);let ey:=ax p d
  have d':ey∈U':=O▸⟨d,H,rfl⟩;let ψ:=S∘ax p
  have cd:zD ψ U':=e2.comp ((bZ p).mono λ _ K=>K.1) λ _ K=>K.2;let V:Q:=2/a
  have b4:=kX lk P
  have c0 y (K:y∈U'):(aw ψ y)ᵀ*aw ψ y=V^2•(1:aL n):=by
   have b2:aw ψ y=aw S (ax p y)*aw (ax p) y:=by ext c i;have h1:=((jT.mp e2 c).contDiffAt (M.mem_nhds K.2)).differentiableAt iN;have h2:=((bZ p).contDiffAt (isOpen_ne.mem_nhds K.1)).differentiableAt iN;have hc:=dX h1 h2 i;simp only[aw,iC];exact hc.trans (sc λ _=>ko _ _)
   have ei:exp (2*u (ax p y))=(v (ax p y))⁻¹^2:=by dsimp only[v];rw[<-exp_neg,neg_neg,<-Real.exp_nat_mul];ring_nf
   have gX:v (ax p y)=(a/2)*(aI (y-p))⁻¹:=by rw[c1 _ K.2,dJ K.1]
   rw[b2,iA]
   calc
    (aw (ax p) y)ᵀ*(aw S (ax p y))ᵀ*(aw S (ax p y)*aw (ax p) y)
     =(aw (ax p) y)ᵀ*((aw S (ax p y))ᵀ*aw S (ax p y))*aw (ax p) y:=by simp only[iE]
    _=(exp (2*u (ax p y))*(aI (y-p))⁻¹^2)•(1:aL n):=by rw[R _ K.2,iI,iH,iF,da K.1,kl]
    _=V^2•(1:aL n):=by congr 1;rw[ei,gX];dsimp only[V];have hr:=(bj.mpr (kE.mpr K.1)).ne';have ha:=P.ne';field_simp[hr,ha]
  obtain⟨A,b',e3,cc⟩:=ck e' eb d' cd b4 c0;let b:=V•(A*ᵥp)+b'
  refine⟨.inv V A p b,⟨b4,e3⟩,d4,λ x o=>?_⟩
  have g':ax p x∈U':=O▸⟨x,o,rfl⟩;have he:=cc (ax p x) g';simp only[ψ,comp_apply,bM (d4 x o)]at he;rw[he];simp only[bm.eval,ax,iL,iK,smul_add,kl,b];abel
def aP{n}(q:ℕ)(x:ai n):Q:=∑i:Fin n,if q-1≤ i.1 then x i^2 else 0
def aJ(n q:ℕ):y4 n:=if q=n then {x | ∀i:Fin n,i.1=n-1->0<x i}
 else {x | 0<aP q x}
lemma e4{n}(q:ℕ)(x:ai n):0≤aP q x:=jE λ i _=>by by_cases h:q-1≤ i.1<;>simp[h,sq_nonneg]
lemma db{n}(q:ℕ)(x:ai n):aP q x=0↔∀i:Fin n,q-1≤ i.1->x i=0:=by
 dsimp only[aP]
 rw[jC (λ i _=>by by_cases h:q-1≤ i.1<;>simp[h,sq_nonneg])]
 constructor
 · intro h i d;have:=h i (jF i);simp[d]at this;exact this
 · intro h i _;split_ifs with d;simp[h i d];rfl
lemma a6{n q}(l:1≤n){x}(k:x∈aJ n q):0<aP q x:=by
 dsimp only[aJ]at k;split_ifs at k with hqn
 · subst q
   let j:Fin n:=⟨n-1,Nat.sub_lt l lh⟩
   have d:=k j rfl
   refine lo (show 0< if n-1≤ j.1 then x j^2 else 0 by
    simp[j,sq_pos_of_pos d])
    (lU (f:=λ i:Fin n=>if n-1≤ i.1 then x i^2 else 0) (λ i _=>by by_cases h:n-1≤ i.1<;>simp[h,sq_nonneg]) (jF j))
 · exact k
lemma dx{n q}(hn:1≤n)(hq:q≤n){B:Q}(O:0<B){A:aL n}(c0:Aᵀ*A=1){b}(b2:∀x∈aJ n q,B•(A*ᵥx)+b∈aJ n q)(br:∀y∈aJ n q,∃x∈aJ n q,B•(A*ᵥx)+b=y):∀x:ai n,aP q (B•(A*ᵥx)+b)=B^2*aP q x:=by
 let L:y4 n:={x | aP q x=0}
 have d:∀x,x∈L↔∀i:Fin n,q-1≤ i.1->x i=0:=db q;let f:y6 n:=λ x=>B•(A*ᵥx)+b
 have cc:A.det≠0:=λ h0=>by have:=jG Matrix.det c0;simp[det_mul,h0]at this
 have c1:A*Aᵀ=1:=mul_eq_one_comm.mpr c0;let o:y6 n:=λ y=>B⁻¹•(Aᵀ*ᵥ(y-b))
 have cd x:o (f x)=x:=by simp[f,o,mulVec_smul,mulVec_mulVec,c0,smul_smul,inv_mul_cancel₀ O.ne']
 have dp y:f (o y)=y:=by simp[f,o,mulVec_smul,mulVec_mulVec,c1,smul_smul,mul_inv_cancel₀ O.ne']
 have b1 y (hy:y∈aJ n q):o y∈aJ n q:=by obtain⟨x,hx,rfl⟩:=br y hy;rwa[cd]
 have c5:(∀x∈L,f x∈L)∧(∀y∈L,o y∈L):=by
  have b4:∀(g g':y6 n),lB g->(∀z,g' (g z)=z)->(∀z∈aJ n q,g' z∈aJ n q)->(∀z∈aJ n q,g z∈aJ n q)->∀x∈L,g x∈L:=by
   intro g g' dq cz b3 dP x hx;by_cases e1:q=n
   · subst q
     let R:Fin n:=⟨n-1,Nat.sub_lt hn lh⟩
     have r z:z∈aJ n n↔0<z R:=by
      unfold aJ;rw[kQ rfl];constructor
      · intro h;exact h R rfl
      · intro h i D;rwa[show i=R from jq D]
     have c':=(d x).mp hx R ln
     have dv:0≤(g x) R:=by
      have cb(k:ℕ):0≤(g (x+((k:Q)+1)⁻¹•single R 1)) R:=(r _).mp (dP _ ((r _).mpr (by simp[c'];positivity)))|>.le
      have b':Tendsto
        (λ k:ℕ=>x+((k:Q)+1)⁻¹•zQ R)
        Filter.atTop (z0 x):=by
       simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (1:Q) tendsto_natCast_atTop_atTop)).smul_const (zQ R))
      exact ge_of_tendsto (((j8 R).comp dq).continuousAt.tendsto.comp b') (Filter.Eventually.of_forall cb)
     have d':(g x) R≤0:=by
      by_contra J;push Not at J
      have:=(r _).mp (b3 _ ((r _).mpr J));rw[cz,c']at this;exact lt_irrefl _ this
     refine(d _).mpr λ i D=>?_
     have:i=R:=jq (by change i.1=n-1;omega);rw[this];exact le_antisymm d' dv
   · have r z:z∈aJ n q↔0<aP q z:=by simp[aJ,e1]
     refine le_antisymm ?_ (e4 q _)
     by_contra J;push Not at J
     have:=(r _).mp (b3 _ ((r _).mpr J));rw[cz,show aP q x=0 from hx]at this;exact lt_irrefl _ this
  have d4:lB f:=((toLin' A).toContinuousLinearMap.continuous.const_smul B).add j7;have ca:lB o:=((toLin' Aᵀ).toContinuousLinearMap.continuous.comp (j9.sub j7)).const_smul B⁻¹;exact⟨b4 f o d4 cd b1 b2,b4 o f ca dp b2 b1⟩
 have d1:=(d 0).mpr λ _ _=>rfl;have c3:b∈L:=by simpa[f]using c5.1 0 d1
 have c2 v (hv:v∈L):Aᵀ*ᵥv∈L:=by
  have e2:v+b∈L:=(d _).mpr λ i D=>by simp[(d v).mp hv i D,(d b).mp c3 i D]
  have h1:=c5.2 _ e2;simp only[o,kC]at h1;exact(d _).mpr λ i D=>(kF.mp ((d _).mp h1 i D)).resolve_left (inv_ne_zero O.ne')
 have d2 v (hv:v∈L):A*ᵥv∈L:=by
  have h1:=c5.1 v hv;exact(d _).mpr λ i D=>by have:=(d _).mp h1 i D;simp only[f,iW,iV,kk,(d b).mp c3 i D,kx]at this;exact(kF.mp this).resolve_left O.ne'
 have U:=fw c0;intro x;let K:ai n:=λ i=>if q-1≤ i.1 then 0 else x i
 let l:ai n:=λ i=>if q-1≤ i.1 then x i else 0
 have W:x=K+l:=by ext i;dsimp[K,l];split_ifs<;>simp
 have Y:K∈L:=(d _).mpr λ i D=>kQ D;have V:A*ᵥK∈L:=d2 K Y
 have S:∀i:Fin n,¬(q-1≤ i.1)->(A*ᵥl) i=0:=λ i D=>by
  have d3:zQ i∈L:=(d _).mpr λ j hj=>by have e0:j≠i:=λ h=>D (h▸hj);simp[single_apply];intro h;exact absurd h e0
  have a':=c2 _ d3;have c4:dotProduct (A*ᵥl) (zQ i)=dotProduct l (Aᵀ*ᵥsingle i 1):=by simp only[dotProduct,mulVec,jv,ju,iz];rw[jt];exact z6 λ _ _=>by ring
  have h0:dotProduct l (Aᵀ*ᵥsingle i 1)=0:=jD λ j _=>by
   dsimp only[l];split_ifs with hj
   · simp[(d _).mp a' j hj]
   · simp
  simpa using c4.trans h0
 have P:aP q (B•(A*ᵥx)+b)=B^2*aP q (A*ᵥl):=by
  dsimp only[aP];rw[ju];refine sc λ i=>?_
  split_ifs with D
  · rw[W,iL];simp only[iW,iV,kk,(d _).mp V i D,(d _).mp c3 i D,ky,kx,kU]
  · ring
 have M:aP q (A*ᵥl)=aI (A*ᵥl):=by
  dsimp only[aP,aI];refine sc λ i=>?_
  split_ifs with D;rfl;simp[S i D]
 have H:aI l=aP q x:=by
  dsimp only[aP,aI];refine sc λ i=>?_
  dsimp only[l];split_ifs<;>simp
 rw[P,M,U,H]
theorem dz{n q:ℕ}(hn:1≤n)(hq:q≤n){T:bm n}(V:T.WF)(l:aJ n q⊆T.dom)(S:∀x∈aJ n q,T.eval x∈aJ n q)(H:∀y∈aJ n q,∃x∈aJ n q,T.eval x=y):∀x∈aJ n q,aP q (T.eval x)=(T.scale x)^2*aP q x:=by
 cases T with
 | sim d A b=>exact λ x _=>dx hn hq V.1 V.2 S H x
 | inv d A p b=>
  have c5:aP q p=0:=by
   by_cases br:q=n
   · subst q
     let v:Fin n:=⟨n-1,Nat.sub_lt hn lh⟩
     have j z:z∈aJ n n↔0<z v:=by
      unfold aJ;rw[kQ rfl];constructor
      · intro h;exact h v rfl
      · intro h i hi;rwa[show i=v from jq hi]
     have a':p v≤0:=by
      by_contra B;push Not at B
      exact l ((j p).mpr B) rfl
     have ca:p v=0:=by
      refine le_antisymm a' ?_
      by_contra U;push Not at U
      let M:Q:= -p v
      have P:=neg_pos.mpr U;let R:Q:=max 1 (|b v| +d/M+1)
      let y:ai n:=single v R
      have K:y∈aJ n n:=(j y).mpr (by simp[y];exact lo lh (k9 _ _));obtain⟨x,Y,cd⟩:=H y K;have c1:=(j x).mp Y
      have b4:M^2<aI (x-p):=by
       have c4:M^2<(x v-p v)^2:=by dsimp[M];nlinarith
       exact lo c4 (lU (λ i _=>kT (x i-p i)) (jF v))
      have O:=fw V.2
      have c2:aI (y-b)=d^2*(aI (x-p))⁻¹:=by
       have b2:y-b=(d*(aI (x-p))⁻¹)•(A*ᵥ(x-p)):=by rw[<-cd];exact kC _ _
       rw[b2];dsimp only[aI];have L:aI ((d*(aI (x-p))⁻¹)•(A*ᵥ(x-p)))=(d*(aI (x-p))⁻¹)^2*aI (A*ᵥ(x-p)):=e8 _ _;dsimp only[aI]at L;rw[L,show(∑i,(A*ᵥ(x-p)) i^2)=aI (x-p)from O (x-p)];have W:=(lt_trans (kS P) b4).ne';dsimp only[aI]at W ⊢;field_simp[W]
      have c':aI (y-b)<(d/M)^2:=by rw[c2,kV,kJ];exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (kS P) b4) (kS V.1)
      have cz:(d/M+1)^2≤aI (y-b):=by
       have h1:d/M+1≤y v-b v:=by
        have: |b v| +d/M+1≤R:=la _ _;have b3:y v=R:=by simp[y]
        rw[b3];linarith[le_abs_self (b v)]
       have c3:0<d/M:=kX V.1 P;exact le_trans (by nlinarith) (lU (λ i _=>kT (y i-b i)) (jF v))
      have c3:0<d/M:=kX V.1 P;nlinarith
     refine(db n p).mpr λ i hi=>?_
     rwa[show i=v from jq (by change i.1=n-1;omega)]
   · refine le_antisymm ?_ (e4 q p)
     by_contra B;push Not at B
     exact l (by simp[aJ,br,B]) rfl
  have r:=(db q p).mp c5
  have k:∀y:ai n,y≠p->aP q (ax p y)=(aI (y-p))⁻¹^2*aP q y:=λ y K=>by
   dsimp only[aP];rw[ju];refine sc λ i=>?_
   split_ifs with hi
   · simp only[ax,iW,iV,iX,kk,r i hi,ky,kz,kU]
   · ring
  have o y (K:y∈aJ n q):ax p y∈aJ n q:=by
   have J:=l K;have W:=kN.mpr (bj.mpr (kE.mpr J));dsimp only[aJ]at K ⊢;split_ifs at K ⊢ with br
   · intro i hi
     have cb:=r i (by omega);simp only[ax,iW,iV,iX,kk,cb,ky,kz];exact kW W (K i hi)
   · change 0<aP q (ax p y);rw[k y J];exact kW (kS (kN.mpr (bj.mpr (kE.mpr J)))) K
  let b':=b-d•(A*ᵥp)
  have D:∀y:ai n,y≠p->bm.eval (.inv d A p b) (ax p y)=d•(A*ᵥy)+b':=λ y K=>by
   have W:=(bj.mpr (kE.mpr K)).ne';have c0:ax p y-p=(aI (y-p))⁻¹•(y-p):=kB _ _;have cc:aI (ax p y-p)=(aI (y-p))⁻¹:=by rw[c0,e8];field_simp[W]
   dsimp only[bm.eval];rw[cc,c0];simp only[kM,iK,kl,mul_inv_cancel_right₀ W,iM,smul_sub,b']
   abel
  have b1:=dx hn hq V.1 V.2 (b:=b')
   (λ y K=>D y (l K)▸S _ (o y K))
   (λ z hz=>by obtain⟨x,Y,rfl⟩:=H z hz;refine⟨ax p x,o x Y,?_⟩;rw[<-D _ (eA (l Y)),bM (l Y)])
  intro x Y;have J:=l Y;have hs:=b1 (ax p x);rw[<-D _ (eA J),bM J,k x J]at hs;rw[hs];dsimp only[bm.scale];ring
lemma bS{n q}(hn:3≤n)(hq:q≤n){r:Q}(hr:0<r){X}[gG X][gD X][gH (zS n) X][gI n X](gX:zR n X)(J:X->ai n)(o:zC n (λ z=>(aa n).symm (J z)))(l:∀z,J z∈aJ n q)(K:∀x∈aJ n q,∃z,J z=x)(a':∀(z:X) (u v:zT n z),r^2*(aP q (J z))⁻¹*@inner Q (zS n) _ (zM (λ w=>(aa n).symm (J w)) z u) (zM (λ w=>(aa n).symm (J w)) z v)=gX.inner z u v):lL gX⊆lK gX:=by
 have ca:1≤n:=by omega
 let V:X->zS n:=λ z=>(aa n).symm (J z)
 have hB:∀f:X≃ₘ^∞⟮zK n,zK n⟯X,∀{c:X->Q},(∀z,0<c z)->(∀z u v,gX.inner (f z) (zM f z u) (zM f z v)=c z*gX.inner z u v)->∃T:bm n,T.WF∧(∀z,J z∈T.dom∧J (f z)=T.eval (J z))∧∀z,c z=(T.scale (J z))^2*(aP q (J z)/aP q (T.eval (J z))):=by
  intro f c hc b1
  have hU:∀z:X,∃(O:Set X) (T:bm n),lx O∧z∈O∧T.WF∧(∀w∈O,J w∈T.dom∧J (f w)=T.eval (J w))∧(J z∈T.dom∧c z=(T.scale (J z))^2*(aP q (J z)/aP q (T.eval (J z)))):=by
   intro z
   let e:=chartAt (zS n) z
   have he:e∈atlas (zS n) X:=jK _ z;have hD:z∈e.source:=jJ _ z;let xz:ai n:=aa n (e z)
   have e3:xz∈an e:=by simp[an,xz,e.map_source hD]
   let α:y6 n:=λ x=>J (ah e x)
   let β:y6 n:=λ x=>J (f (ah e x))
   have D:zD α (an e):=λ x hx=>(aa n).contDiff.contDiffAt.comp_contDiffWithinAt x<|(((o (ah e x)).comp ((aa n).symm x) (gS (gR he) hx)).contDiffAt.comp x (aa n).symm.contDiff.contDiffAt).contDiffWithinAt
   have d4:zD β (an e):=λ x hx=>(aa n).contDiff.contDiffAt.comp_contDiffWithinAt x<|(((o _).comp _ ((f.contMDiff.contMDiffAt).comp _
    (gS (gR he) hx))
    ).contDiffAt.comp _ (aa n).symm.contDiff.contDiffAt).contDiffWithinAt
   have d3:∀x∈an e,∀u v:ai n,r^2*(aP q (α x))⁻¹*((fderiv Q α x u)⬝ᵥ(fderiv Q α x v))=gX.inner (ah e x) (ar e x u) (ar e x v):=λ x hx u v=>by
    have hd:∀w,zM V (ah e x) (ar e x w)=(aa n).symm (fderiv Q α x w):=λ w=>by
     have cd:=gZ (jL ((aa n).symm x)
      ((o _).mdifferentiableAt iN)
      ((gS (gR he) hx ).mdifferentiableAt iN)) ((aa n).symm w)
     have ei:(aa n)∘(V∘e.symm)∘(aa n).symm=α:=by ext y;simp[α,V,ah]
     have h4:fderiv Q α x w=aa n
       (fderiv Q (V∘e.symm) ((aa n).symm x) ((aa n).symm w)):=by
      have hf:=(gW.mp ((o _).comp _ (gS (gR he) hx))).differentiableAt iN;rw[<-ei];exact gZ ((aa n).hasFDerivAt.comp x (hf.hasFDerivAt.comp x (aa n).symm.hasFDerivAt)).fderiv w
     rw[h4,h8,<-jM];exact cd.symm
    rw[<-a' (ah e x) (ar e x u) (ar e x v),hd u,hd v];congr 1;simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
   have d':∀x∈an e,∀u v:ai n,r^2*(aP q (β x))⁻¹*((fderiv Q β x u)⬝ᵥ(fderiv Q β x v))=c (ah e x)*gX.inner (ah e x) (ar e x u) (ar e x v):=by
    intro x hx u v
    have hd:∀w,zM V (f (ah e x))
      (zM f (ah e x) (ar e x w))=
      (aa n).symm (fderiv Q β x w):=λ w=>by
     have gc:=(o (f (ah e x))).mdifferentiableAt iN;have gm:=f.contMDiff.mdifferentiableAt (x:=ah e x) (by simp)
     have i1:=(gS (gR (I:=zK n) he) hx
      ).mdifferentiableAt iN
     have ei:(aa n)∘((V∘f)∘e.symm)∘(aa n).symm=β:=by ext y;simp[β,V,ah]
     have ej:=(gW.mp (((o (f (ah e x))).comp (ah e x) (f.contMDiff _)).comp ((aa n).symm x) (gS (gR (I:=zK n) he) hx))).differentiableAt iN
     have h4:fderiv Q β x w=aa n
       (zM ((V∘f)∘e.symm) ((aa n).symm x) ((aa n).symm w)):=by
      refine Eq.trans ?_ (jG (aa n) (gZ (jM (𝕜:=Q) (E:=zS n) (E':=zS n)) _).symm);rw[<-ei];exact gZ ((aa n).hasFDerivAt.comp x (ej.hasFDerivAt.comp x (aa n).symm.hasFDerivAt)).fderiv w
     have cd:=gZ (jL ((aa n).symm x) (gc.comp _ gm) i1) ((aa n).symm w);have hR:=gZ (jL (ah e x) gc gm) (ar e x w);have hX:(aa n).symm (aa n (zM ((V∘f)∘e.symm) ((aa n).symm x) ((aa n).symm w)))=zM ((V∘f)∘e.symm) ((aa n).symm x) ((aa n).symm w):=(aa n).symm_apply_apply _;rw[h4,hX];exact(cd.trans hR).symm
    rw[<-b1,<-a',hd u,hd v];congr 1;simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
   have c':Injective (fderiv Q α xz):=λ u v hC=>by
    by_contra el
    have hp:0<gX.inner (ah e xz) (ar e xz (u-v)) (ar e xz (u-v)):=gX.pos _ _ λ h0=>kE.mpr el<|by
     simpa[aU he e3]using jG (aH e xz) h0
    rw[<-d3 xz e3 (u-v) (u-v),map_sub,hC,kA,dotProduct_zero,kw]at hp;exact lt_irrefl 0 hp
   let h3:ai n≃L[Q] ai n:=(LinearEquiv.ofBijective (fderiv Q α xz).toLinearMap ⟨c',ir.mp c'⟩).toContinuousLinearEquiv
   have d2:zG α xz:=D.contDiffAt ((aW e).mem_nhds e3);have cb:HasStrictFDerivAt α (h3:ai n→L[Q] ai n) xz:=d2.hasStrictFDerivAt' (d2.differentiableAt iN).hasFDerivAt (by simp);let d:=cb.toOpenPartialHomeomorph α
   have H:=cb.mem_toOpenPartialHomeomorph_source;have cc:=d.map_source H;obtain⟨hN,ea,_,dP⟩:=co (aW e) D e3 cb;obtain⟨W,hP,eb,hF⟩:=_root_.mem_nhds_iff.mp ea;have c5:=dP.mono hP
   have em:lx (d.target∩W∩d.symm ⁻¹' (d.source∩an e)):=d.continuousOn_invFun.isOpen_inter_preimage d.open_target
    (d.open_source.inter (aW e))|>λ ho=>
    by
     have h1:=d.continuousOn_invFun.isOpen_inter_preimage d.open_target (d.open_source.inter (aW e));have:d.target∩W∩d.symm ⁻¹' (d.source∩an e)=(d.target∩d.symm ⁻¹' (d.source∩an e))∩W:=by ext y;simp only[Set.mem_inter_iff,ml];tauto
     rw[this];exact h1.inter eb
   obtain⟨ε,hG,A⟩:=isOpen_iff.mp em (α xz)
    ⟨⟨cc,hF⟩,show d.symm (α xz)∈d.source∩an e by change d.symm (d xz)∈_;rw[d.left_inv H];exact⟨H,e3⟩⟩
   let B:=zB (α xz) ε
   let φ:=β∘d.symm
   have c4:=d4.comp (c5.mono λ y M=>(A M).1.2) λ y M=>(A M).2.2
   have b2:∀{g:y6 n},zD g B->zD (λ y=>aP q (g y)) B:=λ hg=>i9 λ i _=>by
    by_cases hi:q-1≤ i.1
    · simp only[hi,↓reduceIte]
      exact(((cJ i).contDiff.comp_contDiffOn hg).pow 2)
    · simp only[hi,↓reduceIte];exact jW
   have ec:zD (λ y=>c (ah e (d.symm y))) B:=(ch ca gX f hc b1 he).comp (c5.mono λ y M=>(A M).1.2) λ y M=>(A M).2.2;let b4:y7 n:=λ y=>c (ah e (d.symm y))*(aP q (φ y)/aP q y)
   have Y y (M:y∈B):0<b4 y:=by have h1:y=α (d.symm y):=(d.right_inv (A M).1.1).symm;have py:0<aP q y:=h1▸a6 ca (l _);have hI:0<aP q (φ y):=a6 ca (l _);exact kW (hc _) (kX hI py)
   have dp:zD b4 B:=ec.mul<|(b2 c4).div (b2 j0) λ y M=>by have h1:y=α (d.symm y):=(d.right_inv (A M).1.1).symm;have hp:=a6 ca (l (ah e (d.symm y)));change 0<aP q (α (d.symm y))at hp;rw[<-h1]at hp;exact hp.ne'
   let u:y7 n:=λ y=>(1/2:Q)*log (b4 y)
   have e':zD u B:=jW.mul (dp.log λ y M=>(Y y M).ne')
   have b3:∀y∈B,(aw φ y)ᵀ*aw φ y=exp (2*u y)•(1:aL n):=by
    intro y M;set x:=d.symm y
    have gb:=(A M).2.2;have i2:=(A M).2.1;have hM:=(A M).1.1;have ft:α x=y:=d.right_inv hM
    have eN w:fderiv Q α x (fderiv Q d.symm y w)=w:=by
     have hm:α∘d.symm=ᶠ[z0 y] id:=g2 (d.open_target.mem_nhds hM) λ y' i0=>d.right_inv i0
     have hc:=gZ (((D.contDiffAt
      ((aW e).mem_nhds gb)).differentiableAt iN).hasFDerivAt.comp y
      (((c5.contDiffAt (eb.mem_nhds (A M).1.2)).differentiableAt
       (by simp)).hasFDerivAt)).fderiv w
     rw[hm.fderiv_eq,fderiv_id]at hc;exact hc.symm
    have f' w:fderiv Q φ y w=fderiv Q β x (fderiv Q d.symm y w):=gZ (((d4.contDiffAt
     ((aW e).mem_nhds gb)).differentiableAt iN).hasFDerivAt.comp y
     (((c5.contDiffAt (eb.mem_nhds (A M).1.2)).differentiableAt
      (by simp)).hasFDerivAt)).fderiv w
    have dv:exp (2*u y)=b4 y:=by dsimp only[u];rw[<-kn];norm_num;exact exp_log (Y y M)
    ext i j;have hb:=d' x gb (fderiv Q d.symm y (zQ i)) (fderiv Q d.symm y (zQ j));have ha:=d3 x gb (fderiv Q d.symm y (zQ i)) (fderiv Q d.symm y (zQ j));rw[<-f',<-f']at hb;rw[eN,eN,ft]at ha;rw[<-ha]at hb;have py:0<aP q y:=ft▸a6 ca (l _);have hI:0<aP q (φ y):=a6 ca (l _);have hk:(fderiv Q φ y (zQ i))⬝ᵥ(fderiv Q φ y (zQ j))=b4 y*((zQ i)⬝ᵥ(zQ j)):=by dsimp only[b4,φ,comp_apply]at hb ⊢;have hL:=(kS hr).ne';have hW:=py.ne';have ez:aP q (β (d.symm y))≠0:=hI.ne';have hh:r^2*(aP q (β (d.symm y)))⁻¹≠0:=mul_ne_zero hL (inv_ne_zero ez);apply mul_left_cancel₀ hh;rw[hb];field_simp[hL,hW,ez];ring
    have hl:((aw φ y)ᵀ*aw φ y) i j=(fderiv Q φ y (zQ i))⬝ᵥ(fderiv Q φ y (zQ j)):=by
     simp only[iC,iz,aw,pd,dotProduct];refine sc λ k=>?_
     have hK s:fderiv Q (λ z=>φ z k) y (zQ s)=fderiv Q φ y (zQ s) k:=gZ (((cJ k).hasFDerivAt.comp y
      (((c4.contDiffAt (g6.mem_nhds M)).differentiableAt
       (by simp)).hasFDerivAt)).fderiv) (zQ s)
     rw[hK i,hK j]
    rw[hl,hk,dv];simp[smul_apply,one_apply,dotProduct,single_apply,eq_comm]
   obtain⟨T,R,hJ,e0⟩:=fn hn g6
    (convex_ball _ _).isPreconnected (g4 hG) c4 e' b3
   let O:Set X:=e.source∩(aa n∘e) ⁻¹' (d.source∩(an e∩α ⁻¹' B))
   have e1:lx O:=e.continuousOn_toFun.isOpen_inter_preimage e.open_source<|(d.open_source.inter (D.continuousOn.isOpen_inter_preimage (aW e) g6)).preimage (aa n).continuous;have dq:z∈O:=⟨hD,H,e3,g4 hG⟩
   have P:∀w∈O,J w∈T.dom∧J (f w)=T.eval (J w):=λ w ⟨ga,hwl,_,hwB⟩=>by
    have ew:ah e (aa n (e w))=w:=by simp[ah,e.left_inv ga]
    have f2:α (aa n (e w))=J w:=by simp[α,ew]
    refine⟨hJ (f2▸hwB),?_⟩;have ht:=e0 (α (aa n (e w))) hwB;have hA:d.symm (α (aa n (e w)))=aa n (e w):=d.left_inv hwl;dsimp only[φ,β,comp_apply]at ht;rwa[hA,ew,f2]at ht
   have ef:c z=(T.scale (J z))^2*(aP q (J z)/aP q (T.eval (J z))):=by
    have f1:α xz∈B:=g4 hG;have hT:aw φ (α xz)=aw T.eval (α xz):=by ext a i;have hm:(λ y=>φ y a)=ᶠ[z0 (α xz)] λ y=>T.eval y a:=g2 (g6.mem_nhds f1) λ y M=>jI (e0 y M) a;simp[aw,pd,hm.fderiv_eq]
    have cd:=jH (b3 (α xz) f1) ⟨0,ca⟩ ⟨0,ca⟩;rw[hT,T.gy R (hJ f1)]at cd;simp only[iB,iD,↓reduceIte,kk,ku]at cd;have dv:exp (2*u (α xz))=b4 (α xz):=by dsimp only[u];rw[<-kn];norm_num;exact exp_log (Y _ f1)
    rw[dv]at cd;have ey:ah e xz=z:=by simp[ah,xz,e.left_inv hD]
    have hA:d.symm (α xz)=xz:=d.left_inv H;have fz:α xz=J z:=by simp[α,ey]
    have hH:=(e0 _ f1).trans (jG T.eval fz);dsimp only[b4,φ]at cd;rw[hH,hA,ey,fz]at cd;have p1:=a6 ca (l z);have p2:0<aP q (T.eval (J z)):=by rw[<-(P z dq).2];exact a6 ca (l (f z))
    field_simp[p1.ne',p2.ne']at cd ⊢;linarith
   exact⟨O,T,e1,dq,R,P,(P z dq).1,ef⟩
  choose O T e1 dq R P ef using hU
  have cz:∀br b' w,w∈O br->w∈O b'->T br=T b':=λ br b' w hY hZ=>by
   let U:=O br∩O b'
   have hO:=(e1 br).inter (e1 b')
   let e:=chartAt (zS n) w
   have he:e∈atlas (zS n) X:=jK _ w;have ga:w∈e.source:=jJ _ w;let xw:=aa n (e w)
   have e2:xw∈an e:=by simp[an,xw,e.map_source ga]
   let α:y6 n:=λ x=>J (ah e x)
   have D:zD α (an e):=λ x hx=>(aa n).contDiff.contDiffAt.comp_contDiffWithinAt x<|(((o (ah e x)).comp ((aa n).symm x) (gS (gR he) hx)).contDiffAt.comp x (aa n).symm.contDiff.contDiffAt).contDiffWithinAt
   have c':Injective (fderiv Q α xw):=λ u v hC=>by
    by_contra el
    have hp:0<gX.inner (ah e xw) (ar e xw (u-v)) (ar e xw (u-v)):=gX.pos _ _ λ h0=>kE.mpr el<|by
     simpa[aU he e2]using jG (aH e xw) h0
    have hd:zM V (ah e xw) (ar e xw (u-v))=(aa n).symm (fderiv Q α xw (u-v)):=by
     have gc:=(o (ah e xw)).mdifferentiableAt iN
     have gm:=(gS (gR (I:=zK n) he) e2
      ).mdifferentiableAt iN
     have c1:=gZ (jL ((aa n).symm xw) gc gm) ((aa n).symm (u-v));have ei:(aa n)∘(V∘e.symm)∘(aa n).symm=α:=by ext y;simp[α,V,ah]
     have hf:=(gW.mp ((o (ah e xw)).comp ((aa n).symm xw) (gS (gR (I:=zK n) he) e2))).differentiableAt iN;have c2:fderiv Q α xw (u-v)=aa n (fderiv Q (V∘e.symm) ((aa n).symm xw) ((aa n).symm (u-v))):=by rw[<-ei];exact gZ ((aa n).hasFDerivAt.comp xw (hf.hasFDerivAt.comp xw (aa n).symm.hasFDerivAt)).fderiv (u-v)
     rw[c2,(aa n).symm_apply_apply,<-jM];exact c1.symm
    rw[<-a',hd,(fderiv Q α xw).map_sub,hC,kA,ls,@inner_zero_left Q (ModelSpace n) _ _ _ _,kw]at hp;exact lt_irrefl 0 hp
   let h3:ai n≃L[Q] ai n:=(LinearEquiv.ofBijective (fderiv Q α xw).toLinearMap ⟨c',ir.mp c'⟩).toContinuousLinearEquiv
   have cb:HasStrictFDerivAt α (h3:ai n→L[Q] ai n) xw:=(D.contDiffAt ((aW e).mem_nhds e2)).hasStrictFDerivAt'
    ((D.contDiffAt ((aW e).mem_nhds e2)).differentiableAt iN).hasFDerivAt (by simp)
   let d:=cb.toOpenPartialHomeomorph α
   have hV:lx (an e∩(ah e) ⁻¹' U):=((e.continuousOn_invFun.comp (aa n).symm.continuous.continuousOn λ x hx=>hx).isOpen_inter_preimage (aW e) hO);let W:=d.target∩d.symm ⁻¹' (d.source∩(an e∩(ah e) ⁻¹' U))
   have eb:lx W:=d.continuousOn_invFun.isOpen_inter_preimage d.open_target (d.open_source.inter hV);have d1:=cb.mem_toOpenPartialHomeomorph_source
   have h':α xw∈W:=⟨d.map_source d1,by
    change d.symm (d xw)∈d.source∩(an e∩ah e ⁻¹' U);rw[d.left_inv d1];exact⟨d1,e2,by
     simp[ah,xw,e.left_inv ga];exact⟨hY,hZ⟩⟩⟩
   have c3 y (M:y∈W):∃u∈U,J u=y:=⟨ah e (d.symm y),M.2.2.2,d.right_inv M.1⟩
   exact bm.gv ca (R br) (R b') eb h'
    (λ y M=>by obtain⟨u,hu,rfl⟩:=c3 y M;exact(P br u hu.1).1)
    (λ y M=>by obtain⟨u,hu,rfl⟩:=c3 y M;exact(P b' u hu.2).1)
    (λ y M=>by obtain⟨u,hu,rfl⟩:=c3 y M;exact(P br u hu.1).2.symm.trans (P b' u hu.2).2)
  obtain⟨S⟩:=K _ (by
   let g1:ai n:=λ _=>1
   show g1∈aJ n q;dsimp only[aJ];split_ifs with hqn
   · intro _ _;exact lh
   · refine lo (b:=if q-1≤(⟨n-1,by omega⟩:Fin n).1 then (1:Q)^2 else 0)
      (by have hS:q-1≤n-1:=Nat.sub_le_sub_right hq 1;simp[hS]) (lU (f:=λ i:Fin n=>if q-1≤ i.1 then g1 i^2 else 0) (λ i _=>by split_ifs<;>positivity) (jF (⟨n-1,by omega⟩:Fin n))))
  have c0:∀z,T z=T S:=by
   let gN:={z:X | T z=T S};let g':={z:X | T z≠T S}
   have ep:=i5.mpr λ z (hz:T z=T S)=>g3 ((e1 z).mem_nhds (dq z)) λ w hw=>(cz w z w (dq w) hw).trans hz;have es:=i5.mpr λ z (hz:T z≠T S)=>g3 ((e1 z).mem_nhds (dq z)) λ w hw he=>hz ((cz z w w hw (dq w)).trans he);intro z;by_contra el
   obtain⟨w,-,h1,h2⟩:=lw gN g' ep es
    (by classical exact λ w _=>if h:T w=T S then Or.inl h else Or.inr h)
    ⟨S,trivial,rfl⟩ ⟨z,trivial,el⟩
   exact h2 h1
  exact⟨T S,R S,λ z=>c0 z▸P z z (dq z),λ z=>c0 z▸(ef z).2⟩
 intro f ⟨c,hc,b1⟩;obtain⟨T,R,c0,ef⟩:=hB f hc b1;have hj:aJ n q⊆T.dom:=λ x hx=>by obtain⟨z,rfl⟩:=K x hx;exact(c0 z).1
 have hv x (hx:x∈aJ n q):T.eval x∈aJ n q:=by obtain⟨z,rfl⟩:=K x hx;rw[<-(c0 z).2];exact l (f z)
 have eS y (M:y∈aJ n q):∃x∈aJ n q,T.eval x=y:=by obtain⟨z,rfl⟩:=K y M;refine⟨J (f.symm z),l _,?_⟩;rw[<-(c0 (f.symm z)).2,f.apply_symm_apply]
 have ev:=dz ca hq R hj hv eS;have cd z:c z=1:=by rw[ef z,ev (J z) (l z)];have hp:=(a6 ca (l z)).ne';have hs:=(T.gu R (c0 z).1).ne';field_simp[hp,hs]
 intro z u v;simpa[cd z]using b1 z u v
lemma eu{n}(B:3≤n){r:Q}(j:0<r):lL (aX n (by omega) r j)⊆lK (aX n (by omega) r j):=by
 have d:1≤n:=by omega
 refine bS B ln j (aX n d r j) (λ z=>aa n z.1) ?_ ?_ ?_ ?_
 · intro z
   exact(gT (e:=ao n d) (gR (rfl:ao n d∈atlas _ _)) trivial).congr_of_eventuallyEq (g2 univ_mem λ _ _=>rfl)
 · intro z;simp only[aJ,↓reduceIte]
   intro i l;have:i=aO n d:=jq l;subst this;exact z.2
 · intro x A;simp only[aJ,↓reduceIte]at A
   exact⟨⟨(aa n).symm x,by simpa[bD]using A (aO n d) rfl⟩,by simp⟩
 · intro z u v
   have D:aP n (aa n z.1)=aa n z.1 (aO n d)^2:=by
    dsimp only[aP]
    rw[sum_eq_single (aO n d)
     (λ i _ l=>kR (λ h=>l (jq (by have:=i.2;dsimp[aO];omega))))
     (λ h=>absurd (jF _) h),kQ (by simp[aO])]
   have o:∀w,(zM (λ y:cM n d=>(aa n).symm (aa n y.1)) z w:zS n)=w:=λ w=>by
    have k:(λ y:cM n d=>(aa n).symm (aa n y.1))=Subtype.val:=funext λ y=>by simp
    rw[k,cr];rfl
   rw[o u,o v,D];symm;change(r/aa n z.1 (aO n d))^2*@inner Q (zS n) _ u v=_;rw[kV,kJ]
lemma dL{n}(hn:3≤n){r:Q}(hr:0<r):have _:Fact (1+(n-1)=n):=⟨by omega⟩;lL (aN (n:=n) (bv 1) (aX (n-1) (by omega) r hr))⊆lK (aN (n:=n) (bv 1) (aX (n-1) (by omega) r hr)):=by
 have _:Fact (1+(n-1)=n):=⟨by omega⟩;have P:1≤n-1:=by omega
 let X:=a9 1 (n-1) n (zS 1) (cM (n-1) P)
 let i:Fin 1:=⟨0,Nat.one_pos⟩
 let m:=aO (n-1) P
 let S:X->ai n:=λ z k=>if A:k.1<n-2 then aa (n-1) z.out.2.1 ⟨k.1,by omega⟩
  else if k.1=n-2 then
   aa (n-1) z.out.2.1 m*cos (aa 1 z.out.1 i/r)
  else
   aa (n-1) z.out.2.1 m*sin (aa 1 z.out.1 i/r)
 have U(z:X):aP (n-1) (S z)=(aa (n-1) z.out.2.1 m)^2:=by
  let o:Fin n:=⟨n-2,by omega⟩;let l:Fin n:=⟨n-1,by omega⟩
  have Y:o≠l:=λ h=>by have:=jG Fin.val h;dsimp[o,l]at this;omega
  dsimp only[aP]
  rw[<-hQ _ _ (jF o),<-hQ _ _ (hE.mpr ⟨Y.symm,jF l⟩),jD λ k A=>by
   simp only[hE]at A;refine kR λ dv=>?_
   have:k.1=n-2∨k.1=n-1:=by omega
   rcases this with R | h2
   · exact A.2.1 (jq R)
   · exact A.1 (jq h2)]
  have v1:S z o=aa (n-1) z.out.2.1 m*cos (aa 1 z.out.1 i/r):=by simp[S,o]
  have v2:S z l=aa (n-1) z.out.2.1 m*sin (aa 1 z.out.1 i/r):=by dsimp only[S,l];rw[mh (by omega),kR (by omega)]
  have c1:n-1-1≤ o.1:=by dsimp[o];omega
  have c2:n-1-1≤ l.1:=by dsimp[l];omega
  rw[kQ c1,kQ c2,kx,v1,v2];linear_combination (aa (n-1) z.out.2.1 m)^2*cos_sq_add_sin_sq (aa 1 z.out.1 i/r)
 let F:zS 1 × zS (n-1)->zS n:=λ p=>(aa n).symm λ k=>if A:k.1<n-2 then aa (n-1) p.2 ⟨k.1,by omega⟩
  else if k.1=n-2 then aa (n-1) p.2 m*cos (aa 1 p.1 i/r)
  else aa (n-1) p.2 m*sin (aa 1 p.1 i/r)
 have D:zF F:=(aa n).symm.contDiff.comp<|jU.mpr λ k=>by
  have p1:zF (λ p:zS 1 × zS (n-1)=>aa 1 p.1 i/r):=(((cJ i).comp (aa 1).toContinuousLinearMap).contDiff.comp j5).div_const r;have p2 j:zF (λ p:zS 1 × zS (n-1)=>aa (n-1) p.2 j):=((cJ j).comp (aa (n-1)).toContinuousLinearMap).contDiff.comp j6;by_cases R:k.1<n-2
  · simp only[R,↓reduceDIte];exact p2 _
  · simp only[R,↓reduceDIte]
    by_cases h2:k.1=n-2
    · simp only[h2,↓reduceIte];exact(p2 m).mul (Real.contDiff_cos.comp p1)
    · simp only[h2,↓reduceIte];exact(p2 m).mul (Real.contDiff_sin.comp p1)
 have V:zC (n-1)
   (Subtype.val:cM (n-1) P->zS (n-1)):=λ w=>
  gT (e:=ao (n-1) P)
   (gR (rfl:ao (n-1) P∈atlas _ _)) trivial
 have H:ContMDiff (zK n) (𝓘(Q,zS 1 × zS (n-1))) ∞
   (λ z:X=>(z.out.1,z.out.2.1)):=
  bX.prodMk_space (V.comp bK)
 have a':zC n (λ z:X=>(aa n).symm (S z)):=D.comp_contMDiff H;refine bS (q:=n-1) hn (by omega) hr _ S a' ?_ ?_ ?_
 · intro z;dsimp only[aJ];rw[kR (show n-1≠n by omega)]
   show 0<aP (n-1) (S z);rw[U];exact kS (show 0<aa (n-1) z.out.2.1 m from z.out.2.2)
 · intro x hx;dsimp only[aJ]at hx;rw[kR (show n-1≠n by omega)]at hx;change 0<aP (n-1) x at hx
   let o:Fin n:=⟨n-2,by omega⟩;let l:Fin n:=⟨n-1,by omega⟩
   have e0:aP (n-1) x=x o^2+x l^2:=by
    have Y:o≠l:=λ h=>by have:=jG Fin.val h;dsimp[o,l]at this;omega
    dsimp only[aP]
    rw[<-hQ _ _ (jF o),<-hQ _ _ (hE.mpr ⟨Y.symm,jF l⟩),jD λ k A=>by
      simp only[hE]at A
      exact kR λ dv=>(show k.1=n-2∨k.1=n-1 by omega).elim (λ h=>A.2.1 (jq h)) (λ h=>A.1 (jq h)),
     kQ (by dsimp[o];omega),kQ (by dsimp[l];omega),kx]
   rw[e0]at hx;let M:ℂ:=⟨x o,x l⟩
   have e1:0<‖M‖:=by rw[Complex.norm_def];exact sqrt_pos.mpr (by simpa[Complex.normSq,M,sq]using hx)
   have e2:‖M‖=sqrt (x o^2+x l^2):=by simp[Complex.norm_def,Complex.normSq,M,sq]
   let θ:=(aa 1).symm λ _=>r*M.arg
   let yv:ai (n-1):=λ j=>if j.1<n-2 then x ⟨j.1,by omega⟩else ‖M‖
   have cc:yv m=‖M‖:=by simp[yv,m,aO];intro h;omega
   let y:cM (n-1) P:=⟨(aa (n-1)).symm yv,by simp[bD,m,cc,e1]⟩
   refine⟨a9.mk' (θ,y),funext λ k=>?_⟩
   have c':aa 1 θ i/r=M.arg:=by simp[θ,mul_div_cancel_left₀ _ hr.ne']
   have ca:(a9.mk' (θ,y):X).out.2=y:=rfl;have d':(a9.mk' (θ,y):X).out.1=θ:=rfl;by_cases R:k.1<n-2
   · simp[S,R,ca,y,yv]
   · by_cases h2:k.1=n-2
     · have W:aa (n-1) y.1 m=‖M‖:=by dsimp only[y];rw[(aa (n-1)).apply_symm_apply];exact cc
       change(if A:k.1<n-2 then aa (n-1) y.1 ⟨k.1,by omega⟩ else if k.1=n-2 then aa (n-1) y.1 m*cos (aa 1 θ i/r) else aa (n-1) y.1 m*sin (aa 1 θ i/r))=x k;rw[mh R,kQ h2,W,c'];exact(Complex.norm_mul_cos_arg M).trans (by simp only[M,o];exact jG x (jq h2.symm))
     · have dP:k.1=n-1:=by have:=k.2;omega
       have W:aa (n-1) y.1 m=‖M‖:=by dsimp only[y];rw[(aa (n-1)).apply_symm_apply];exact cc
       change(if A:k.1<n-2 then aa (n-1) y.1 ⟨k.1,by omega⟩ else if k.1=n-2 then aa (n-1) y.1 m*cos (aa 1 θ i/r) else aa (n-1) y.1 m*sin (aa 1 θ i/r))=x k;rw[mh R,kR h2,W,c'];exact(Complex.norm_mul_sin_arg M).trans (by simp only[M,l];exact jG x (jq dP.symm))
 · intro z u v
   let J:=mfderiv (zK n) (zK 1) (λ w:X=>w.out.1) z
   let B:=mfderiv (zK n) (zK (n-1)) (λ w:X=>w.out.2) z
   set O:=aa (n-1) z.out.2.1 m
   set α:=aa 1 z.out.1 i/r
   have b1:∀(w:zT n z) (k:Fin n),aa n (zM (λ t=>(aa n).symm (S t)) z w) k=if A:k.1<n-2 then aa (n-1) (B w) ⟨k.1,by omega⟩
     else if k.1=n-2 then
      aa (n-1) (B w) m*cos α-O*sin α*(aa 1 (J w) i/r)
     else
      aa (n-1) (B w) m*sin α+O*cos α*(aa 1 (J w) i/r):=by
    intro w k;let p:=(z.out.1,z.out.2.1)
    let K:=(J w,B w)
    have c0:mfderiv (zK n) (zK (n-1)) (λ t:X=>t.out.2.1) z w=B w:=by
     have hc:=gZ (jL z
      ((V z.out.2).mdifferentiableAt iN)
      ((bK z).mdifferentiableAt iN)) w
     exact hc.trans (gZ (cr z.out.2) (B w))
    have dq:fderiv Q (λ q=>aa n (F q) k) p K=if A:k.1<n-2 then aa (n-1) (B w) ⟨k.1,by omega⟩
      else if k.1=n-2 then
       aa (n-1) (B w) m*cos α-O*sin α*(aa 1 (J w) i/r)
      else
       aa (n-1) (B w) m*sin α+O*cos α*(aa 1 (J w) i/r):=by
     let br:zS 1 × zS (n-1)→L[Q] Q:=(r⁻¹)•((cJ i).comp ((aa 1).toContinuousLinearMap.comp (lD Q (zS 1) (zS (n-1)))))
     have l1:lz (λ q:zS 1 × zS (n-1)=>aa 1 q.1 i/r) br p:=by
      have:(λ q:zS 1 × zS (n-1)=>aa 1 q.1 i/r)=br:=by ext q;simp[br,div_eq_inv_mul]
      rw[this];exact br.hasFDerivAt
     have l2 j:lz (λ q:zS 1 × zS (n-1)=>aa (n-1) q.2 j)
       ((cJ j).comp ((aa (n-1)).toContinuousLinearMap.comp (lE Q _ _))) p:=
      ((cJ j).comp ((aa (n-1)).toContinuousLinearMap.comp (lE Q (zS 1) (zS (n-1))))).hasFDerivAt (x:=p)
     by_cases R:k.1<n-2
     · simp only[F,h9,R,↓reduceDIte]
       exact gZ (l2 _).fderiv K
     · simp only[F,h9,R,↓reduceDIte]
       by_cases h2:k.1=n-2
       · simp only[h2,↓reduceIte]
         have hd:=(l2 m).mul ((Real.hasDerivAt_cos α).comp_hasFDerivAt p l1);refine(gZ hd.fderiv K).trans ?_;change aa (n-1) p.2 m*(-sin α*(r⁻¹*aa 1 K.1 i))+cos α*aa (n-1) K.2 m=_;dsimp only[K,p,O,α];rw[div_eq_inv_mul];ring
       · simp only[h2,↓reduceIte]
         have hd:=(l2 m).mul ((Real.hasDerivAt_sin α).comp_hasFDerivAt p l1);refine(gZ hd.fderiv K).trans ?_;change aa (n-1) p.2 m*(cos α*(r⁻¹*aa 1 K.1 i))+sin α*aa (n-1) K.2 m=_;dsimp only[K,p,O,α];rw[div_eq_inv_mul];ring
    let pk:=(cJ k).comp (aa n).toContinuousLinearMap
    have R:aa n (zM (F∘λ t:X=>(t.out.1,t.out.2.1)) z w) k=fderiv Q (pk∘F) p K:=by
     have c1:=gZ (jL z
      ((D.differentiable iN p).mdifferentiableAt)
      ((H z).mdifferentiableAt iN)) w
     have b2:(mfderiv (zK n) 𝓘(Q,zS 1 × zS (n-1))
       (λ t:X=>(t.out.1,t.out.2.1)) z w:zS 1 × zS (n-1))=K:=by
      have cz:=(H z).mdifferentiableAt iN;have o:=(gZ (jL z (j5.contMDiff.mdifferentiableAt iN) cz) w).symm;have l:=(gZ (jL z (j6.contMDiff.mdifferentiableAt iN) cz) w).symm;dsimp only[ContinuousLinearMap.comp_apply]at o l;rw[jM]at o l;have f1:=gZ (((lD Q (zS 1) (zS (n-1))).hasFDerivAt (x:=p)).fderiv) (mfderiv (zK n) 𝓘(Q,zS 1 × zS (n-1)) (λ t:X=>(t.out.1,t.out.2.1)) z w);have f2:=gZ (((lE Q (zS 1) (zS (n-1))).hasFDerivAt (x:=p)).fderiv) (mfderiv (zK n) 𝓘(Q,zS 1 × zS (n-1)) (λ t:X=>(t.out.1,t.out.2.1)) z w);exact jp (f1.symm.trans o) ((f2.symm.trans l).trans c0)
     have c2:=gZ (pk.hasFDerivAt.comp p (D.differentiable iN p).hasFDerivAt).fderiv K;erw[c2];dsimp only[pk,comp_apply];have d3:(zM (F∘λ t:X=>(t.out.1,t.out.2.1)) z w:zS n)=fderiv Q F p K:=by dsimp only[ContinuousLinearMap.comp_apply]at c1;rw[jM]at c1;exact c1.trans (jG (fderiv Q F p) b2)
     exact jG (λ v:zS n=>aa n v k) d3
    exact R.trans dq
   have c5:∀{d:ℕ} (a b:zS d),@inner Q (zS d) _ a b=∑k,aa d a k*aa d b k:=λ a b=>by simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
   rw[U z,c5 (zM (λ w=>(aa n).symm (S w)) z u) (zM (λ w=>(aa n).symm (S w)) z v)];change _=@inner Q (zS 1) _ (J u) (J v)+(r/O)^2*@inner Q (zS (n-1)) _ (B u) (B v);rw[c5 (J u) (J v),c5 (B u) (B v)];simp only[b1 u,b1 v];let o:Fin n:=⟨n-2,by omega⟩;let l:Fin n:=⟨n-1,by omega⟩
   have Y:o≠l:=λ h=>by have:=jG Fin.val h;dsimp[o,l]at this;omega
   rw[<-hQ _ _ (jF o),<-hQ _ _ (hE.mpr ⟨Y.symm,jF l⟩)]
   have b3:(∑k∈(univ.erase o).erase l,(if A:k.1<n-2 then aa (n-1) (B u) ⟨k.1,by omega⟩
      else if k.1=n-2 then
       aa (n-1) (B u) m*cos α-O*sin α*(aa 1 (J u) i/r)
      else
       aa (n-1) (B u) m*sin α+O*cos α*(aa 1 (J u) i/r))*
     (if A:k.1<n-2 then aa (n-1) (B v) ⟨k.1,by omega⟩ else if k.1=n-2 then aa (n-1) (B v) m*cos α-O*sin α*(aa 1 (J v) i/r) else aa (n-1) (B v) m*sin α+O*cos α*(aa 1 (J v) i/r)))=
     ∑j∈univ.erase m,aa (n-1) (B u) j*aa (n-1) (B v) j:=by
    refine sum_bij (λ k A=>⟨k.1,by
     simp only[hE]at A;have:k.1≠n-1:=λ h=>A.1 (jq h);omega⟩) ?_ ?_ ?_ ?_
    · intro k A;simp only[hE,jF,and_true]at A ⊢
      intro h;have:=jG Fin.val h;dsimp[m,aO]at this;exact A.2 (jq (by omega))
    · intro a _ b _ h;exact jq (by simpa using jG Fin.val h)
    · intro j hj;simp only[hE]at hj
      have cd:j.1<n-2:=by have:j.1≠n-2:=λ h=>hj.1 (jq (by dsimp[m,aO];omega));omega
      exact⟨⟨j.1,by omega⟩,by
       simp only[hE,jF,and_true];exact⟨λ h=>by have:=jG Fin.val h;dsimp[l]at this;omega,λ h=>by have:=jG Fin.val h;dsimp[o]at this;omega⟩,rfl⟩
    · intro k A;simp only[hE]at A
      have cd:k.1<n-2:=by have:k.1≠n-2:=λ h=>A.2.1 (jq h);have:k.1≠n-1:=λ h=>A.1 (jq h);omega
      simp[cd]
   rw[b3,<-hQ _ _ (jF m),Fin.sum_univ_one];have c1:¬o.1<n-2:=by simp[o]
   have c2:o.1=n-2:=rfl;have c3:¬l.1<n-2:=by dsimp[l];omega
   have c4:¬l.1=n-2:=by dsimp[l];omega
   simp only[mh c1,kQ c2,mh c3,kR c4];have b4:O≠0:=z.out.2.2.ne';have d4:=cos_sq_add_sin_sq α;have b':(0:Fin 1)=i:=rfl;rw[b'];change r^2*(O^2)⁻¹*_=aa 1 (J u) i*aa 1 (J v) i+(r/O)^2*_;have cb:sin α^2=1-cos α^2:=by linarith[d4]
   field_simp[b4,hr.ne'];ring_nf;simp only[cb];ring
lemma dw{p q n}(hp:2≤p)(hq:1≤q)(d4:p+q=n){r:Q}(hr:0<r):have _:Fact (0<r):=⟨hr⟩;have _:Fact (p+q=n):=⟨d4⟩;lL (aN (n:=n) (a5 p r) (aX q hq r hr))⊆lK (aN (n:=n) (a5 p r) (aX q hq r hr)):=by
 have _:Fact (0<r):=⟨hr⟩;have _:Fact (p+q=n):=⟨d4⟩;have hn:3≤n:=by omega
 let m:=aO q hq
 let X:=a9 p q n (aG p r) (cM q hq)
 let F:zS (p+1) × zS q->zS n:=λ s=>(aa n).symm λ k=>if A:k.1<q-1 then aa q s.2 ⟨k.1,by omega⟩
  else (aa q s.2 m/r)*aa (p+1) s.1 ⟨k.1-(q-1),by omega⟩
 let J:X->ai n:=λ z=>aa n (F (z.out.1.1,z.out.2.1))
 have M:zF F:=(aa n).symm.contDiff.comp<|jU.mpr λ k=>by
  by_cases A:k.1<q-1
  · simp only[A,↓reduceDIte]
    exact((cJ _).comp (aa q).toContinuousLinearMap).contDiff.comp j6
  · simp only[A,↓reduceDIte]
    exact((((cJ m).comp (aa q).toContinuousLinearMap).contDiff.comp j6).div_const r).mul
     (((cJ _).comp (aa (p+1)).toContinuousLinearMap).contDiff.comp j5)
 have W:zC q (Subtype.val:cM q hq->zS q):=λ w=>gT (e:=ao q hq) (gR (rfl:ao q hq∈atlas _ _)) trivial;have O:ContMDiff (zK n) (𝓘(Q,zS (p+1) × zS q)) ∞ (λ z:X=>(z.out.1.1,z.out.2.1)):=((bu p r).comp bX).prodMk_space (W.comp bK);have b1:zC n (λ z:X=>(aa n).symm (J z)):=M.comp_contMDiff O
 have o(f:ai n):(∑k:Fin n,if q-1≤ k.1 then f k else 0)=∑j:Fin (p+1),f ⟨q-1+j.1,by omega⟩:=by
  rw[<-Finset.sum_filter]
  refine(sum_bij (λ(j:Fin (p+1)) _=>(⟨q-1+j.1,by omega⟩:Fin n))
   (λ j _=>h7.mpr ⟨jF _,by dsimp;omega⟩)
   (λ a _ b _ h=>jq (by have:=jG Fin.val h;dsimp at this;omega))
   (λ k A=>⟨⟨k.1-(q-1),by have:=(h7.mp A).2;omega⟩,jF _,jq (by have:=(h7.mp A).2;dsimp;omega)⟩)
   (λ _ _=>rfl)).symm
 have V(z:X):aP q (J z)=(aa q z.out.2.1 m)^2:=by
  dsimp only[aP];rw[o];have cc:∑j:Fin (p+1),aa (p+1) z.out.1.1 j^2=r^2:=by rw[<-aT,i3.mp z.out.1.2]
  trans (aa q z.out.2.1 m/r)^2*∑j:Fin (p+1),aa (p+1) z.out.1.1 j^2
  · rw[ju];refine sc λ j=>?_
    have b4:¬(q-1+j.1<q-1):=by omega
    have Y:q-1+j.1-(q-1)=j.1:=by omega
    simp only[J,F,h9,b4,↓reduceDIte,kU];exact jG (λ cz:Fin (p+1)=>_*aa (p+1) z.out.1.1 cz^2) (jq Y)
  · rw[cc,kV,div_mul_cancel₀ _ (kS hr).ne']
 have dq:q≠n:=by omega
 have:Nonempty (Fin p):=⟨⟨0,by omega⟩⟩;refine bS (q:=q) hn (by omega) hr _ J b1 ?_ ?_ ?_
 · intro z;dsimp only[aJ];rw[kR dq];show 0<aP q (J z);rw[V]
   exact kS (show 0<aa q z.out.2.1 m from z.out.2.2)
 · intro x hx;dsimp only[aJ]at hx;rw[kR dq]at hx;change 0<aP q x at hx
   let B:=sqrt (aP q x)
   have cd:0< B:=sqrt_pos.mpr hx
   let om:aG p r:=⟨(aa (p+1)).symm λ j=>(r/B)*x ⟨q-1+j.1,by omega⟩,by
    rw[i3,<-mb (ld _) hr.le,aT];simp only[h9,kU,<-ju];have hs:∑j:Fin (p+1),x ⟨q-1+j.1,by omega⟩^2=B^2:=by rw[<-o (λ k=>x k^2)];exact(sq_sqrt hx.le).symm
    rw[hs,kV,div_mul_cancel₀ _ (kS cd).ne']⟩
   let y:cM q hq:=⟨(aa q).symm λ i=>if hi:i.1<q-1 then x ⟨i.1,by omega⟩else B,by
    change 0<aa q _ m;simp[m,aO,cd]⟩
   refine⟨a9.mk' (om,y),funext λ k=>?_⟩
   have eb:aa q y.1 m=B:=by simp[y,m,aO]
   have ca:(a9.mk' (om,y):X).out.1=om:=rfl;have br:(a9.mk' (om,y):X).out.2=y:=rfl;by_cases A:k.1<q-1
   · dsimp only[J,F];simp only[h9,A,↓reduceDIte,br]
     simp[y,A]
   · simp only[J,F,h9,A,↓reduceDIte,ca,br,eb,om]
     have:q-1+(k.1-(q-1))=k.1:=by omega
     have cb:B/r*(r/B*x k)=x k:=by field_simp[hr.ne',cd.ne']
     exact(jG (λ cz:Fin n=>B/r*(r/B*x cz)) (jq this)).trans cb
 · intro z u v
   let K:zT n z->zS (p+1):=λ w=>mfderiv (zK p) (zK (p+1)) Subtype.val z.out.1 (mfderiv (zK n) (zK p) (λ t:X=>t.out.1) z w)
   let D:=mfderiv (zK n) (zK q) (λ t:X=>t.out.2) z
   set B:=aa q z.out.2.1 m
   have U w:∑j:Fin (p+1),aa (p+1) z.out.1.1 j*aa (p+1) (K w) j=0:=by
    let g:aG p r->Q:=λ a=>∑j,aa (p+1) a.1 j^2
    have e0:g=λ _=>r^2:=funext λ a=>by dsimp only[g];rw[<-aT,i3.mp a.2]
    let P:zS (p+1)->Q:=λ b=>∑j,aa (p+1) b j^2
    have c':lz P (∑j:Fin (p+1),(2*aa (p+1) z.out.1.1 j)•((cJ j).comp
      (aa (p+1)).toContinuousLinearMap)) z.out.1.1:=by
     refine(i7 λ j (_:j∈univ)=>(hasDerivAt_pow 2 (aa (p+1) z.out.1.1 j)).comp_hasFDerivAt z.out.1.1 ((cJ j).comp (aa (p+1)).toContinuousLinearMap).hasFDerivAt).congr_fderiv ?_
     ext b;simp
    have S:=gZ (jL z.out.1
     (c'.differentiableAt.mdifferentiableAt)
     ((bu p r z.out.1).mdifferentiableAt iN))
     (mfderiv (zK n) (zK p) (λ t:X=>t.out.1) z w)
    have d':mfderiv (zK p) 𝓘(Q,Q) (P∘Subtype.val) z.out.1
      (mfderiv (zK n) (zK p) (λ t:X=>t.out.1) z w)=0:=by
     rw[show P∘(Subtype.val:aG p r->ModelSpace (p+1))=λ _=>r^2 from e0];simp
    rw[d',ib,jM,c'.fderiv]at S
    have H:(∑j:Fin (p+1),(2*aa (p+1) z.out.1.1 j)•((cJ j).comp
     (aa (p+1)).toContinuousLinearMap)) (K w)=0:=S.symm
    simp only[_root_.sum_apply,_root_.smul_apply,ib,ic,ia,kk]at H;have:(2:Q)*∑j:Fin (p+1),aa (p+1) z.out.1.1 j*aa (p+1) (K w) j=0:=by rw[ju];exact(sc λ _=>by ring).trans H
    linarith
   have b3(w:zT n z) (k:Fin n):aa n (zM (λ t:X=>(aa n).symm (J t)) z w) k=if A:k.1<q-1 then aa q (D w) ⟨k.1,by omega⟩
     else (aa q (D w) m/r)*aa (p+1) z.out.1.1 ⟨k.1-(q-1),by omega⟩+(B/r)*aa (p+1) (K w) ⟨k.1-(q-1),by omega⟩:=by
    let R:=(z.out.1.1,z.out.2.1)
    let dp:=(K w,D w)
    have b':(mfderiv (zK n) 𝓘(Q,zS (p+1) × zS q)
      (λ t:X=>(t.out.1.1,t.out.2.1)) z w:zS (p+1) × zS q)=dp:=by
     have h1:=gZ (jL z
      ((bu p r z.out.1).mdifferentiableAt iN)
      ((bX z).mdifferentiableAt iN)) w
     have h2:(mfderiv (zK n) (zK q) (Subtype.val∘λ t:X=>t.out.2) z w:zS q)=D w:=by
      have hc:=gZ (jL z
       ((W z.out.2).mdifferentiableAt iN)
       ((bK z).mdifferentiableAt iN)) w
      exact hc.trans (gZ (cr z.out.2) (D w))
     have d3:=(O z).mdifferentiableAt iN;have k1:=(gZ (jL z (j5.contMDiff.mdifferentiableAt iN) d3) w).symm;have k2:=(gZ (jL z (j6.contMDiff.mdifferentiableAt iN) d3) w).symm;dsimp only[ContinuousLinearMap.comp_apply]at k1 k2;rw[jM]at k1 k2;have f1:=gZ (((lD Q (zS (p+1)) (zS q)).hasFDerivAt (x:=R)).fderiv) (mfderiv (zK n) 𝓘(Q,zS (p+1) × zS q) (λ t:X=>(t.out.1.1,t.out.2.1)) z w);have f2:=gZ (((lE Q (zS (p+1)) (zS q)).hasFDerivAt (x:=R)).fderiv) (mfderiv (zK n) 𝓘(Q,zS (p+1) × zS q) (λ t:X=>(t.out.1.1,t.out.2.1)) z w);exact jp ((f1.symm.trans k1).trans h1) ((f2.symm.trans k2).trans h2)
    let pk:=(cJ k).comp (aa n).toContinuousLinearMap
    have h1:aa n (zM (λ t:X=>(aa n).symm (J t)) z w) k=fderiv Q (pk∘F) R dp:=by
     have dP:(λ t:X=>(aa n).symm (J t))=F∘λ t:X=>(t.out.1.1,t.out.2.1):=by ext t;simp[J]
     rw[dP]
     have c1:=gZ (jL z
      ((M.differentiable iN R).mdifferentiableAt)
      ((O z).mdifferentiableAt iN)) w
     have c2:=gZ (pk.hasFDerivAt.comp R (M.differentiable iN R).hasFDerivAt).fderiv dp;erw[c2];dsimp only[pk,comp_apply];have dv:(zM (F∘λ t:X=>(t.out.1.1,t.out.2.1)) z w:zS n)=fderiv Q F R dp:=by dsimp only[ContinuousLinearMap.comp_apply]at c1;rw[jM]at c1;exact c1.trans (jG (fderiv Q F R) b')
     exact jG (λ v:zS n=>aa n v k) dv
    rw[h1];by_cases A:k.1<q-1
    · have l:=((cJ (⟨k.1,by omega⟩:Fin q)).comp
       ((aa q).toContinuousLinearMap.comp (lE Q (zS (p+1)) (zS q)))).hasFDerivAt (x:=R)
      have c4:(pk∘F:zS (p+1) × zS q->Q)=((cJ (⟨k.1,by omega⟩:Fin q)).comp ((aa q).toContinuousLinearMap.comp (lE Q (zS (p+1)) (zS q)))):=funext λ s=>by simp[pk,F,A]
      rw[c4,l.fderiv];simp[cJ,A,dp];rfl
    · let j:Fin (p+1):=⟨k.1-(q-1),by omega⟩
      let b2:zS (p+1) × zS q→L[Q] Q:=(r⁻¹)•((cJ m).comp ((aa q).toContinuousLinearMap.comp (lE Q (zS (p+1)) (zS q))))
      have lm:lz (λ s:zS (p+1) × zS q=>aa q s.2 m/r) b2 R:=by
       have:(λ s:zS (p+1) × zS q=>aa q s.2 m/r)=b2:=by ext s;simp[b2,div_eq_inv_mul]
       rw[this];exact b2.hasFDerivAt
      have lj:=((cJ j).comp
       ((aa (p+1)).toContinuousLinearMap.comp (lD Q _ _))).hasFDerivAt (x:=R)
      have c4:pk∘F=λ s:zS (p+1) × zS q=>(aa q s.2 m/r)*aa (p+1) s.1 j:=by ext s;simp[pk,F,A,j]
      have e1:lz (λ s:zS (p+1) × zS q=>(aa q s.2 m/r)*aa (p+1) s.1 j) _ R:=lm.mul lj;simp only[A,↓reduceDIte];rw[c4,e1.fderiv];simp[cJ,b2,R,dp,B,j,div_eq_inv_mul];exact by change r⁻¹*aa q z.out.2.1 m*aa (p+1) (K w) _+aa (p+1) z.out.1.1 _*(r⁻¹*aa q (D w) m)=_;ring
   have c5:∀{d:ℕ} (a b:zS d),@inner Q (zS d) _ a b=∑k,aa d a k*aa d b k:=λ a b=>by simp[aa,inner_eq_star_dotProduct,dotProduct,mul_comm]
   rw[V z,c5 (zM (λ w=>(aa n).symm (J w)) z u) (zM (λ w=>(aa n).symm (J w)) z v)]
   have a'(f:ai n):∑k,f k=(∑i∈univ.erase m,f ⟨i.1,by omega⟩)+(∑j:Fin (p+1),f ⟨q-1+j.1,by omega⟩):=by
    rw[<-o]
    have c0(k:Fin n):f k=(if k.1<q-1 then f k else 0)+(if q-1≤ k.1 then f k else 0):=by
     by_cases h:k.1<q-1
     · simp[h,show ¬q-1≤ k.1 by omega]
     · simp[h,show q-1≤ k.1 by omega]
    conv_lhs=>arg 2;ext k;rw[c0 k]
    rw[jw];congr 1;rw[<-Finset.sum_filter]
    refine sum_bij (λ(k:Fin n) A=>(⟨k.1,by have:=(h7.mp A).2;omega⟩:Fin q))
     (λ k A=>hE.mpr ⟨λ h=>by have h1:=(h7.mp A).2;have h2:=jG Fin.val h;dsimp[m,aO]at h2;omega,jF _⟩)
     (λ a _ b _ h=>jq (by simpa using jG Fin.val h))
     (λ i hi=>⟨⟨i.1,by omega⟩,h7.mpr ⟨jF _,by
      have:=(hE.mp hi).1;have:i.1≠q-1:=λ h=>this (jq (by dsimp[m,aO];omega));dsimp only;have:=i.2;omega⟩,rfl⟩)
     (λ _ _=>rfl)
   rw[a']
   have e3:(∑i∈univ.erase m,aa n (zM (λ t=>(aa n).symm (J t)) z u) ⟨i.1,by omega⟩*aa n (zM (λ t=>(aa n).symm (J t)) z v) ⟨i.1,by omega⟩)=∑i∈univ.erase m,aa q (D u) i*aa q (D v) i:=js rfl λ i hi=>by
    have b4:i.1<q-1:=by have e2:=(hE.mp hi).1;have:i.1≠q-1:=λ h=>e2 (jq (by dsimp[m,aO];omega));omega
    simp[b3,b4]
   have ea:(∑j:Fin (p+1),aa n (zM (λ t=>(aa n).symm (J t)) z u)
      ⟨q-1+j.1,by omega⟩*
     aa n (zM (λ t=>(aa n).symm (J t)) z v)
      ⟨q-1+j.1,by omega⟩)=
     aa q (D u) m*aa q (D v) m+(B/r)^2*∑j,aa (p+1) (K u) j*aa (p+1) (K v) j:=by
    have cc:∑j:Fin (p+1),aa (p+1) z.out.1.1 j^2=r^2:=by rw[<-aT,i3.mp z.out.1.2]
    trans (aa q (D u) m/r)*(aa q (D v) m/r)*(∑j,aa (p+1) z.out.1.1 j^2)+(aa q (D u) m/r)*(B/r)*(∑j,aa (p+1) z.out.1.1 j*aa (p+1) (K v) j)+(aa q (D v) m/r)*(B/r)*(∑j,aa (p+1) z.out.1.1 j*aa (p+1) (K u) j)+(B/r)^2*(∑j,aa (p+1) (K u) j*aa (p+1) (K v) j)
    · simp only[ju,<-jw];refine sc λ j=>?_
      have b4:¬(q-1+j.1<q-1):=by omega
      have Y:(⟨q-1+j.1-(q-1),by omega⟩:Fin (p+1))=j:=jq (by dsimp;omega);simp only[b3,b4,↓reduceDIte,Y];ring
    · rw[cc,U u,U v];field_simp[hr.ne'];ring
   rw[e3,ea];change r^2*(B^2)⁻¹*_=@inner Q (zS (p+1)) _ (K u) (K v)+(r/B)^2*@inner Q (zS q) _ (D u) (D v);rw[c5 (K u) (K v),c5 (D u) (D v),<-hQ _ _ (jF m)];have c3:B≠0:=z.out.2.2.ne';field_simp[hr.ne',c3];ring
lemma eD{r:Q}(hr:0<r):lL (aX 2 (by omega) r hr)⊆lK (aX 2 (by omega) r hr):=by
 have h:1≤2:=by omega
 intro f ⟨c,hc,hconf⟩
 let d:ai 2->cM 2 h:=λ x=>open scoped Classical in
  if A:0<x 1 then ⟨(aa 2).symm x,by simpa[bD,aO]using A⟩
  else bL 2 h
 let k:y6 2:=λ x=>aa 2 (f (d x)).1
 let ψ:y6 2:=λ x=>aa 2 (f.symm (d x)).1
 have Y:∀g:cM 2 h->cM 2 h,zC 2 g->zD (λ x:ai 2=>aa 2 (g (d x)).1) {x | 0<x 1}:=by
  intro g hg x (A:0<x 1);have l:(aa 2).symm x∈(ao 2 h).target:=by simpa[ao,bD,aO]using A
  have O:zA (ao 2 h).symm ((aa 2).symm x):=gS (gR (rfl:ao 2 h∈atlas _ _)) l;have P:zA (ao 2 h) (g ((ao 2 h).symm ((aa 2).symm x))):=gT (gR (rfl:ao 2 h∈atlas _ _)) trivial;have L:zG (λ w:zS 2=>(g ((ao 2 h).symm w)).1) ((aa 2).symm x):=gW.mp (jb _ P (jb _ (hg _) O));have h1:zG (λ y:ai 2=>aa 2 (g ((ao 2 h).symm ((aa 2).symm y))).1) x:=(aa 2).contDiff.contDiffAt.comp x (L.comp x (aa 2).symm.contDiff.contDiffAt)
  exact(h1.congr_of_eventuallyEq (g2
   ((mr j7 (j8 1)).mem_nhds A) λ y (R:0<y 1)=>by
    have D:(aa 2).symm y∈bD 2 h:=by simpa[bD,aO]using R
    have M:(ao 2 h).symm ((aa 2).symm y)=d y:=by have B:d y=⟨(aa 2).symm y,D⟩:=mg R;exact jo (((ao 2 h).right_inv D).trans (jG Subtype.val B.symm))
    dsimp only;rw[M])).contDiffWithinAt
 have H:=Y f f.contMDiff
 have b2:∀x:ai 2,0<x 1->∀i j:Fin 2,((k x 1)^2)⁻¹*(aw k x 0 i*aw k x 0 j+aw k x 1 i*aw k x 1 j)=c (d x)*((x 1)^2)⁻¹*(if i=j then 1 else 0):=λ x A i j=>by
  have l:(aa 2).symm x∈bD 2 h:=by simpa[bD,aO]using A
  have W:d x=⟨(aa 2).symm x,l⟩:=mg A
  have o:∀s a,aw k x a s=aa 2 (zM f (d x) ((aa 2).symm (zQ s))) a:=by
   intro s a
   have br:k=ᶠ[z0 x] λ y=>aa 2 (f ((ao 2 h).symm ((aa 2).symm y))).1:=g2 ((mr j7 (j8 1)).mem_nhds A)
    λ y (R:0<y 1)=>by
     have D:(aa 2).symm y∈bD 2 h:=by simpa[bD,aO]using R
     have M:(ao 2 h).symm ((aa 2).symm y)=d y:=by have B:d y=⟨(aa 2).symm y,D⟩:=mg R;exact jo (((ao 2 h).right_inv D).trans (jG Subtype.val B.symm))
     dsimp only[k];rw[M]
   have J:(ao 2 h).symm ((aa 2).symm x)=d x:=jo (((ao 2 h).right_inv l).trans (jG Subtype.val W.symm));let pa:=(cJ a).comp (aa 2).toContinuousLinearMap
   have m1:MDifferentiableAt (zK 2) (zK 2) (ao 2 h) (f (d x)):=(gT (e:=ao 2 h) (gR (rfl:ao 2 h∈atlas _ _))
    trivial).mdifferentiableAt iN
   have m2:=(f.contMDiff (d x)).mdifferentiableAt iN
   have m3:=(gS (e:=ao 2 h)
    (gR (I:=zK 2) (rfl:ao 2 h∈atlas _ _)) l
    ).mdifferentiableAt iN
   have b4:zI (λ w=>((f ((ao 2 h).symm w)).1:zS 2))
     ((aa 2).symm x):=by
    have O:zA (ao 2 h).symm ((aa 2).symm x):=gS (gR (rfl:ao 2 h∈atlas _ _)) l;have P:zA (ao 2 h) (f ((ao 2 h).symm ((aa 2).symm x))):=gT (gR (rfl:ao 2 h∈atlas _ _)) trivial;have L:=P.comp ((aa 2).symm x) ((f.contMDiff _).comp ((aa 2).symm x) O);exact(z1 (gW.mp L))
   have c1:=gZ (pa.hasFDerivAt.comp x (b4.hasFDerivAt.comp x (aa 2).symm.hasFDerivAt)).fderiv (zQ s)
   have c2:fderiv Q (λ w=>(f ((ao 2 h).symm w)).1) ((aa 2).symm x)
     ((aa 2).symm (zQ s))=
     zM f (d x) ((aa 2).symm (zQ s)):=by
    have k1:=gZ (jL ((aa 2).symm x)
     (by rw[J];exact m1.comp (d x) m2) m3) ((aa 2).symm (zQ s))
    change _=(zM _ _) (zM (ao 2 h).symm ((aa 2).symm x) _)at k1;rw[cx l]at k1;have k2:=gZ (jL (d x) m1 m2) ((aa 2).symm (zQ s));have cb:(zM (Subtype.val∘f) (d x) ((aa 2).symm (zQ s)):zS 2)=zM f (d x) ((aa 2).symm (zQ s)):=k2.trans (gZ (cr (f (d x))) _);refine(gZ (jM (𝕜:=Q)) _).symm.trans ?_;exact k1.trans (by exact(show ∀(q:cM 2 h) (hq:q=d x),(zM (Subtype.val∘f) q ((aa 2).symm (zQ s)):zS 2)=_ from by rintro _ rfl;exact cb) _ J)
   have c4:aw k x a s=fderiv Q (λ y=>pa (f ((ao 2 h).symm ((aa 2).symm y))).1)
     x (zQ s):=by
    have S:=br.mono λ y R=>jI R a;have K:(λ y=>k y a)=ᶠ[z0 x] (λ y=>pa (f ((ao 2 h).symm ((aa 2).symm y))).1):=S;simp only[aw,pd,K.fderiv_eq]
   rw[c4];exact c1.trans (jG pa c2)
  have h0:=hconf (d x) ((aa 2).symm (zQ i)) ((aa 2).symm (zQ j));have a':(r/aa 2 (f (d x)).1 (aO 2 h))^2*@inner Q (zS 2) _ (zM f (d x) ((aa 2).symm (zQ i))) (zM f (d x) ((aa 2).symm (zQ j)))=c (d x)*((r/aa 2 (d x).1 (aO 2 h))^2*@inner Q (zS 2) _ ((aa 2).symm (zQ i)) ((aa 2).symm (zQ j))):=h0;clear h0;rename' a'=>h0
  have hl:aO 2 h=1:=rfl;have ca:aa 2 (d x).1 (aO 2 h)=x 1:=by simp[W,hl]
  have b':aa 2 (f (d x)).1 (aO 2 h)=k x 1:=rfl
  have U:@inner Q (zS 2) _
    (zM f (d x) ((aa 2).symm (zQ i)))
    (zM f (d x) ((aa 2).symm (zQ j)))=
    aw k x 0 i*aw k x 0 j+aw k x 1 i*aw k x 1 j:=by
   have c0(u v:zS 2):@inner Q (zS 2) _ u v=aa 2 u 0*aa 2 v 0+aa 2 u 1*aa 2 v 1:=by rw[inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two];simp[aa,mul_comm]
   exact(c0 _ _).trans (by rw[<-o i 0,<-o j 0,<-o i 1,<-o j 1])
  have V:@inner Q (zS 2) _ ((aa 2).symm (zQ i))
    ((aa 2).symm (zQ j))=if i=j then 1 else 0:=by
   simp[aa,inner_eq_star_dotProduct,dotProduct,single_apply,eq_comm]
  rw[ca,b',U,V,kV,kV]at h0;have c5:=(kS hr).ne';field_simp[c5]at h0 ⊢;linarith
 have b1:=dU H (Y f.symm f.symm.contMDiff)
  (λ x _=>(f (d x)).2) (λ x _=>(f.symm (d x)).2)
  (λ x A=>by have hp:=(f (d x)).2;have:d (k x)=f (d x):=(mg hp).trans (jo (by simp[k]));change aa 2 (f.symm (d (k x))).1=x;rw[this,f.symm_apply_apply];ext i;simp[d,A])
  (λ x A=>by have hp:=(f.symm (d x)).2;have:d (ψ x)=f.symm (d x):=(mg hp).trans (jo (by simp[ψ]));change aa 2 (f (d (ψ x))).1=x;rw[this,f.apply_symm_apply];ext i;simp[d,A])
  (λ x _=>hc (d x)) b2
 intro z u v;have hz:0<aa 2 z.1 1:=z.2;have c3:d (aa 2 z.1)=z:=by simp[d,hz]
 have b3:c z=1:=c3▸b1 (aa 2 z.1) hz;simpa[b3]using hconf z u v
lemma bs{n}{j k}[gG j][gG k][gH (zS n) j][gH (zS n) k][gI n j][gI n k]{l:zR n j}{i:zR n k}(d:j≃ₘ^∞⟮zK n,zK n⟯k)(z:lJ l i d)(A:lL i⊆lK i):lL l⊆lK l:=by
 have o:lJ i l d.symm:=λ y u v=>by
  have h:=z (d.symm y) (zM d.symm y u) (zM d.symm y v)
  have D:∀w,zM d (d.symm y) (zM d.symm y w)=w:=λ w=>by
   have:=gZ (jL y (d.contMDiff.mdifferentiableAt iN)
    (d.symm.contMDiff.mdifferentiableAt iN)) w
   rw[show(d∘d.symm:k->k)=id from funext d.apply_symm_apply,jN]at this;exact this.symm
  have L:=D u;have M:=D v;have:∀(q:k) (S:q=y) (a b:zS n),a=u->b=v->i.inner q a b=l.inner (d.symm y) (zM d.symm y u) (zM d.symm y v)->l.inner (d.symm y) (zM d.symm y u) (zM d.symm y v)=i.inner y u v:=by rintro _ rfl _ _ rfl rfl hh;exact hh.symm
  exact this _ (d.apply_symm_apply y) _ _ L M h
 intro f ⟨c,D,hconf⟩;let K:=(d.symm.trans f).trans d
 have r:∀y w,zM K y w=zM d (f (d.symm y))
   (zM f (d.symm y) (zM d.symm y w)):=λ y w=>by
  have O:=gZ (jL y (d.contMDiff.mdifferentiableAt iN) ((d.symm.trans f).contMDiff.mdifferentiableAt iN)) w;have P:=gZ (jL y (f.contMDiff.mdifferentiableAt iN) (d.symm.contMDiff.mdifferentiableAt iN)) w;exact O.trans (jG _ P)
 have H:K∈lK i:=A ⟨λ y=>c (d.symm y),λ y=>D _,λ y u v=>by change i.inner (d (f (d.symm y))) _ _=_;rw[r y u,r y v,z,hconf,o]⟩;intro x u v;have h:=H (d x) (zM d x u) (zM d x v)
 have B:∀w,zM d.symm (d x) (zM d x w)=w:=λ w=>by
  have:=gZ (jL x (d.symm.contMDiff.mdifferentiableAt iN)
   (d.contMDiff.mdifferentiableAt iN)) w
  rw[show(d.symm∘d:j->j)=id from funext d.symm_apply_apply,jN]at this;exact this.symm
 change i.inner (d (f (d.symm (d x)))) _ _=_ at h;rw[r,r]at h
 have R:i.inner (d (f x)) (zM d (f x) (zM f x u))
   (zM d (f x) (zM f x v))=l.inner x u v:=by
  have U:=d.symm_apply_apply x;have L:=B u;have M:=B v;rw[<-z x u v];clear_value K
  have J:∀(q:j) (S:q=x) (a b:zS n),a=u->b=v->i.inner (d (f q)) (zM d (f q) (zM f q a))
     (zM d (f q) (zM f q b))=
    i.inner (d x) (zM d x u) (zM d x v)->
    i.inner (d (f x)) (zM d (f x) (zM f x u))
     (zM d (f x) (zM f x v))=
    i.inner (d x) (zM d x u) (zM d x v):=by
   rintro _ rfl _ _ rfl rfl hh;exact hh
  exact J _ U _ _ L M h
 rwa[z]at R
lemma dj{n}{M}[gG M][gD M][gH (zS n) M][gI n M]{d}[gG d][gH (zS n) d][gI n d]{g:zR n M}{i:zR n d}{p:d->M}(dv:IsUniversalRiemannianCover i g p)(ea:lL i⊆lK i):lL g⊆lK g:=by
 obtain⟨d1,gX,j,A,r⟩:=dv;have:=d1;have:=gX;have _:gM d:=bG (n:=n)
 have U:Surjective p:=by
  obtain⟨l⟩:=(inferInstance:Nonempty d)
  have ev(z:M):∃V∈z0 z,∀w∈V,Joined z w:=by
   let Y:=chartAt (zS n) z
   obtain⟨ε,ej,hB⟩:=isOpen_iff.mp Y.open_target (Y z) (Y.map_source (jJ _ z));refine⟨Y.source∩Y ⁻¹' zB (Y z) ε,(Y.continuousOn.isOpen_inter_preimage Y.open_source g6).mem_nhds ⟨jJ _ z,g4 ej⟩,λ w ⟨hws,hwb⟩=>?_⟩
   obtain⟨c3,cb⟩:=((convex_ball (Y z) ε).isPathConnected ⟨Y z,g4 ej⟩).joinedIn
    (Y z) (g4 ej) (Y w) hwb
   exact⟨{
    toFun:=λ t=>Y.symm (c3 t)
    continuous_toFun:=Y.continuousOn_invFun.comp_continuous c3.continuous λ t=>hB (cb t)
    source':=by simp[Y.left_inv (mem_chart_source _ z)]
    target':=by simp[Y.left_inv hws]}⟩
  let S:Set M:={z | Joined (p l) z}
  have fz:lx S:=i5.mpr λ z hz=>by obtain⟨V,hV,hJ⟩:=ev z;exact g3 hV λ w hw=>hz.trans (hJ w hw)
  have f2:lx Sᶜ:=i5.mpr λ z hz=>by obtain⟨V,hV,hJ⟩:=ev z;exact g3 hV λ w hw h0=>hz (h0.trans (hJ w hw).symm)
  intro y
  have h3:y∈S:=by
   by_contra gm
   obtain⟨_,-,h1,h2⟩:=lw S Sᶜ fz f2
    (λ z _=>Classical.em (z∈S)) ⟨p l,trivial,Joined.refl _⟩ ⟨y,trivial,gm⟩
   exact h2 h1
  obtain⟨γ⟩:=h3;have _:=dI 1;have _:gM (zS 1):=bG (n:=1);let es:C(zS 1,M):=⟨λ v=>γ (ak (aa 1 v 0)),γ.continuous.comp (av.comp ((j8 0).comp (aa 1).continuous))⟩
  have f':(ak 0:gO)=0:=jo (by simp[ak]);have g1:(ak 1:gO)=1:=jo (by simp[ak]);have ew:p l=es 0:=by change p l=γ (ak (aa 1 0 0));rw[ls,iY,f'];exact γ.source.symm
  let v1:=(aa 1).symm λ _=>1
  have eN:es v1=y:=by change γ (ak (aa 1 v1 0))=y;rw[(aa 1).apply_symm_apply,g1];exact γ.target
  obtain⟨ha,⟨-,ei⟩,-⟩:=j.existsUnique_continuousMap_lifts es 0 l ew;exact⟨ha v1,(congrFun ei v1).trans eN⟩
 have H:∀(F:C(d,d)) (φ:M->M),zC n φ->p∘F=φ∘p->zC n F:=λ F φ h4 J x=>by
  let y:=F x
  obtain⟨el,hd,gN⟩:=j.isLocalHomeomorph y;let h:=chartAt (zS n) y;let D:=chartAt (zS n) (p y)
  have cc:=jK (zS n) y;have d3:=jK (zS n) (p y);have B:y∈h.source:=jJ _ y;have ca:p y∈D.source:=jJ _ (p y);let P:zS n->zS n:=D∘p∘h.symm
  have b':(p∘h.symm) (h y)∈D.source:=by dsimp only[comp_apply];rwa[h.left_inv B]
  have a':=gW.mp (jb (h y)
   (gT (gR d3) b')
   (jb (h y) (A _) (gS (gR cc) (h.map_source B))))
  have e1:Injective (zM p y):=λ u v eb=>by by_contra gc;have c5:=i.pos y (u-v) (kE.mpr gc);rw[<-r y (u-v) (u-v),map_sub,eb,kA,ls]at c5;exact lt_irrefl 0 c5
  have br:Injective (fderiv Q P (h y)):=λ u v eb=>by
   have c1:=jL (h y)
    ((gT (gR d3) b').mdifferentiableAt iN)
    (((A _).comp _ (gS (gR cc) (h.map_source B))).mdifferentiableAt iN)
   have c2:=jL (h y) ((A _).mdifferentiableAt iN)
    ((gS (gR cc) (h.map_source B)).mdifferentiableAt iN)
   have c':∀w,fderiv Q P (h y) w=zM D (p (h.symm (h y)))
     (zM p (h.symm (h y)) (zM h.symm (h y) w)):=
    λ w=>by refine(gZ (jM (𝕜:=Q)) _).symm.trans ?_;exact(gZ c1 w).trans (jG (zM D (p (h.symm (h y)))) (gZ c2 w))
   have h1:=(c' u).symm.trans (eb.trans (c' v))
   have K:∀w,zM D.symm (D (p y))
     (zM D (p y) w)=w:=λ w=>by
    have hc:=gZ (jL (p y)
     ((gS (gR d3) (D.map_source ca)).mdifferentiableAt iN)
     ((gT (gR d3) ca ).mdifferentiableAt iN)) w
    have e0:D.symm∘D=ᶠ[z0 (p y)] id:=g2 (D.open_source.mem_nhds ca) λ z hz=>D.left_inv hz;rw[e0.mfderiv_eq,jN]at hc;exact hc.symm
   have O:∀w,zM h (h.symm (h y))
     (zM h.symm (h y) w)=w:=λ w=>by
    have hc:=gZ (jL (h y)
     ((gT (gR cc)
      (by rw[h.left_inv B];exact B)).mdifferentiableAt iN)
     ((gS (gR cc) (h.map_source B)).mdifferentiableAt iN)) w
    have e0:h∘h.symm=ᶠ[z0 (h y)] id:=g2 (h.open_target.mem_nhds (h.map_source B)) λ z hz=>h.right_inv hz;rw[e0.mfderiv_eq,jN]at hc;exact hc.symm
   have h2:zM h.symm (h y) u=zM h.symm (h y) v:=by
    have ef:=h.left_inv B;have g':∀(y':d) (hb:y'=y) (a b:zS n),zM D (p y') (zM p y' a)=zM D (p y') (zM p y' b)->a=b:=by rintro _ rfl a b hh;exact e1 ((K (zM p y a)).symm.trans ((jG _ hh).trans (K (zM p y b))))
    exact g' _ ef _ _ h1
   exact(O u).symm.trans ((jG _ h2).trans (O v))
  let dP:zS n≃L[Q] zS n:=(LinearEquiv.ofBijective (fderiv Q P (h y)).toLinearMap ⟨br,ir.mp br⟩).toContinuousLinearEquiv
  have o:HasStrictFDerivAt P (dP:y8 n) (h y):=a'.hasStrictFDerivAt' ((z1 a')).hasFDerivAt (by simp);have R:zG (o.localInverse P dP (h y)) (P (h y)):=a'.to_localInverse o.hasFDerivAt (by simp);have cz:P (h y)=D (p y):=by simp[P,h.left_inv B]
  rw[cz]at R
  have gb:∀ᶠ w in z0 y,h.symm (o.localInverse P dP (h y) (D (p w)))=w:=by
   have h1:=h.continuousOn_toFun.continuousAt (h.open_source.mem_nhds B);filter_upwards[h.open_source.mem_nhds B,h1.eventually o.eventually_left_inverse]with w hwe hwl;have f1:P (h w)=D (p w):=by simp[P,h.left_inv hwe]
   have ec:o.localInverse P dP (h y) (P (h w))=h w:=hwl;rw[<-f1,ec,h.left_inv hwe]
  have dq:(F:d->d)=ᶠ[z0 x]
    λ z=>h.symm (o.localInverse P dP (h y) (D (φ (p z)))):=by
   filter_upwards[F.continuous.continuousAt.eventually gb]with z hz;have d':p (F z)=φ (p z):=congrFun J z;rw[<-d'];exact hz.symm
  have e2:φ (p x)=p y:=(congrFun J x).symm
  have b3:zA (n:=n) (λ z=>h.symm (o.localInverse P dP (h y) (D (φ (p z))))) x:=by
   have s1:zA (D∘φ∘p) x:=jb x (gT (gR d3)
    (show(φ∘p) x∈D.source by dsimp only[comp_apply];rwa[e2]))
    (jb x (h4 (p x)) (A x))
   have s2:zA (n:=n) (o.localInverse P dP (h y)) (D (φ (p x))):=by rw[e2];exact R.contMDiffAt
   have ga:o.localInverse P dP (h y) (D (φ (p x)))=h y:=by rw[e2,<-cz];exact o.localInverse_apply_image
   have s3:zA (n:=n) h.symm
     (o.localInverse P dP (h y) (D (φ (p x)))):=by
    rw[ga];exact gS (gR cc) (h.map_source B)
   exact s3.comp x (s2.comp x s1)
  exact b3.congr_of_eventuallyEq dq
 intro f ⟨c,hc,hconf⟩;obtain⟨l⟩:=(inferInstance:Nonempty d);obtain⟨W,c0⟩:=U (f (p l));have dp:lB p:=j.continuous
 obtain⟨F,⟨hF0,hFp⟩,-⟩:=j.existsUnique_continuousMap_lifts
  ⟨f∘p,f.continuous.comp dp⟩ l W c0
 obtain⟨G,⟨hG0,hGp⟩,-⟩:=j.existsUnique_continuousMap_lifts
  ⟨f.symm∘p,f.symm.continuous.comp dp⟩ W l
  (by change p l=f.symm (p W);rw[c0,f.symm_apply_apply])
 obtain⟨_,-,huniq1⟩:=j.existsUnique_continuousMap_lifts ⟨p,dp⟩ l l rfl;obtain⟨_,-,huniq2⟩:=j.existsUnique_continuousMap_lifts ⟨p,dp⟩ W W rfl
 have e':G.comp F=ContinuousMap.id d:=(huniq1 (G.comp F) ⟨by
  simp[hF0,hG0],by
  ext z;change(p∘G) (F z)=p z;rw[hGp];change f.symm ((p∘F) z)=p z;rw[hFp];exact f.symm_apply_apply _⟩).trans
  (huniq1 (ContinuousMap.id _) ⟨rfl,rfl⟩).symm
 have eS:F.comp G=ContinuousMap.id d:=(huniq2 (F.comp G) ⟨by
  simp[hG0,hF0],by
  ext z;change(p∘F) (G z)=p z;rw[hFp];change f ((p∘G) z)=p z;rw[hGp];exact f.apply_symm_apply _⟩).trans
  (huniq2 (ContinuousMap.id _) ⟨rfl,rfl⟩).symm
 have b4:zC n F:=H F f f.contMDiff hFp;have cd:zC n G:=H G f.symm f.symm.contMDiff hGp;let ft:d≃ₘ^∞⟮zK n,zK n⟯d:={toFun:=F,invFun:=G,left_inv:=λ z=>gZ e' z,right_inv:=λ z=>gZ eS z,contMDiff_toFun:=b4,contMDiff_invFun:=cd}
 have c4:∀z w,zM p (ft z) (zM ft z w)=zM f (p z) (zM p z w):=λ z w=>by have c1:=gZ (jL z ((A (ft z)).mdifferentiableAt iN) (b4.mdifferentiableAt iN)) w;have c2:=gZ (jL z (f.contMDiff.mdifferentiableAt iN) ((A z).mdifferentiableAt iN)) w;have J:p∘(ft:d->d)=f∘p:=hFp;exact c1.symm.trans ((jG (λ k=>zM k z w) J).trans c2)
 have b1:ft∈lL i:=⟨λ z=>c (p z),λ z=>hc (p z),λ z u v=>by
  have e3:p (ft z)=f (p z):=congrFun hFp z;rw[<-r (ft z),c4 z u,c4 z v]
  have:g.inner (p (ft z)) (zM f (p z) (zM p z u))
    (zM f (p z) (zM p z v))=
    c (p z)*g.inner (p z) (zM p z u) (zM p z v):=by
   rw[e3];exact hconf (p z) _ _
  rw[this,r]⟩
 have b2:=ea b1;intro y u v;by_cases hu:u=0
 · subst hu;simp
 obtain⟨z,rfl⟩:=U y;have d4:∃w:zT n z,w≠0:=⟨u,hu⟩;obtain⟨w,hw⟩:=d4;have c5:=i.pos z w hw;have h1:=b2 z w w;have e3:p (ft z)=f (p z):=congrFun hFp z
 have h2:i.inner (ft z) (zM ft z w) (zM ft z w)=c (p z)*i.inner z w w:=by
  have d2:=c4 z w;rw[<-r (ft z),d2]
  have:∀(q:M) (hq:q=f (p z)),g.inner q (zM f (p z) (zM p z w))
    (zM f (p z) (zM p z w))=c (p z)*i.inner z w w:=by
   rintro _ rfl;rw[hconf,r]
  exact this _ e3
 have d':c (p z)=1:=by rw[h1]at h2;nlinarith
 simpa[d']using hconf (p z) u v
lemma bO{n}(hn:3≤n){J}[gG J][gE J][gD J][gF J][gH (zS n) J][gI n J](gt:zR n J)(br:lI gt)(em:¬IsIsometricToEuclidean gt)(ew:¬IsIsometricToRoundSphere gt)(hW:∀e∈atlas (zS n) J,∀x∈an e,∀l i j k,cf (ac gt e) x l i j k=0)(hC:∀e∈atlas (zS n) J,∀x∈an e,∀i j k,bl (ac gt e) x i j k=0):lL gt⊆lK gt:=by
 classical
 have S:1≤n:=by omega
 obtain⟨O⟩:=(inferInstance:Nonempty J);let o:=chartAt (zS n) O
 have D:o∈atlas (zS n) J:=jK _ O;have P:O∈o.source:=jJ _ O;let B:=aa n (o O)
 have H:B∈an o:=by simp[an,B,o.map_source P]
 obtain⟨V,b2,Y,b3⟩:=cy (al gt D) H;let c4:=univ.image b2
 have b1 μ:(∃v:ai n,v≠0∧ae (ac gt o) B*ᵥv=μ•v)↔μ∈c4:=by
  constructor
  · rintro⟨v,hv,hg⟩
    let c:=V⁻¹*ᵥv
    have hc:c≠0:=λ h0=>hv<|by
     have:V*ᵥc=v:=by simp[c,mulVec_mulVec,mul_nonsing_inv _ Y.isUnit]
     simpa[h0]using this.symm
    obtain⟨i,hi⟩:=Function.ne_iff.mp hc
    have cc:v=∑j,c j•(λ a=>V a j):=by
     have:V*ᵥc=v:=by simp[c,mulVec_mulVec,mul_nonsing_inv _ Y.isUnit]
     ext a;simpa[mulVec,dotProduct,Finset.sum_apply,mul_comm]using
      (jI this a).symm
    have h1:ae (ac gt o) B*ᵥv=∑j,(c j*b2 j)•(λ a=>V a j):=by
     rw[cc,Matrix.mulVec_sum];refine sc λ j=>?_
     rw[iK,b3 j,kl]
    have h2:μ•v=∑j,(c j*μ)•(λ a=>V a j):=by rw[cc,Finset.smul_sum];exact sc λ j=>by rw[kl,ko]
    have h3:V*ᵥ(λ j=>c j*(b2 j-μ))=0:=by ext a;have:=jI (h1.symm.trans (hg.trans h2)) a;simp only[h6,iV,kk]at this;simp only[mulVec,dotProduct,iY];have dP:=kD.mpr this;rw[<-jx]at dP;exact(sc λ j=>by ring).trans dP
    have g':=jI (iu Y h3) i;have:b2 i=μ:=kD.mp ((kF.mp g').resolve_left hi);exact Finset.mem_image.mpr ⟨i,jF i,this⟩
  · intro hq;obtain⟨i,-,rfl⟩:=Finset.mem_image.mp hq
    refine⟨λ a=>V a i,λ h0=>Y ?_,b3 i⟩
    exact Matrix.det_eq_zero_of_column_eq_zero i λ a=>jI h0 a
 have b':∀e∈atlas (zS n) J,∀x∈an e,∀μ,(∃v:ai n,v≠0∧ae (ac gt e) x*ᵥv=μ•v)↔μ∈c4:=by
  intro e he x hx μ;obtain⟨σ,hs,e3⟩:=br (ah e x) O;have hl:σ (ah e x)∈o.source:=e3.symm▸P;let U:y4 n:={z∈an e | ah e z∈(zU:Set _)∧σ (ah e z)∈o.source}
  let φ:y6 n:=λ z=>aa n (o (σ (ah e z)))
  obtain⟨hd,_,hk⟩:=a0 gt gt lv σ.contMDiff.contMDiffOn (c:=λ _=>1) (λ _ _=>lh) (λ z _ u v=>by simpa only[kt]using hs z u v) he D;have dv z (hz:z∈U):ad φ (ac gt o) z=ac gt e z:=by simpa only[km]using hk z hz
  have ga:x∈U:=⟨hx,trivial,hl⟩;have eN:φ x=aa n (o (σ (ah e x))):=rfl;have eS:φ x=B:=by simp[eN,e3,B]
  have gX:ae (ad φ (ac gt o)) x=ae (ac gt e) x:=by
   have ft:=g2 (z3 hd.isOpen ga) dv
   have d4:ab (ad φ (ac gt o))=ᶠ[z0 x]
     ab (ac gt e):=by
    filter_upwards[ft.eventually_nhds]with z hz;ext a b c;have ey t u v:pd t (λ w=>ad φ (ac gt o) w u v) z=pd t (λ w=>ac gt e w u v) z:=by simp[pd,fderiv_eq (hz.mono λ w hw=>congr_fun₂ hw u v)]
    simp[ab,au,hz.self_of_nhds,ey]
   have hp a b c d:aq (ad φ (ac gt o)) x a b c d=aq (ac gt e) x a b c d:=by
    have ey t u v w:pd t (λ z=>ab (ad φ (ac gt o))
     z u v w) x=pd t (λ z=>ab (ac gt e) z u v w) x:=by
     have hm:=d4.mono λ z hz=>jI (jI (jI hz u) v) w;simp[pd,fderiv_eq hm]
    simp[aq,d4.self_of_nhds,ey]
   ext l i;simp[ae,af,aF,c8,au,ft.self_of_nhds,hp]
  rw[<-b1 μ,<-eS,<-d7 (al gt D) hd ga,gX]
 have c0:aY gt:=λ e he x hx=>(d0 S (al gt he) hx (hW e he) (hC e he) (b' e he)).1 x hx
 rcases(d0 S (al gt D) H
  (hW o D) (hC o D) (b' o D)).2 with⟨μ,-,cd⟩ | ⟨κ,hy,hSpec2⟩
 ·
  have ei l i j k:aq (ac gt o) B l i j k=(2*μ)*((if l=i then 1 else 0)*ac gt o B j k -
    (if l=j then 1 else 0)*ac gt o B i k):=by
   have f2:∀a b,ae (ac gt o) B a b=μ*(if a=b then 1 else 0):=by
    intro a b;dsimp only[ae];simp_rw[cd B H];have hm:=(al gt D).gl H a b
    calc
     ∑c,au (ac gt o) B a c*(μ*ac gt o B c b)
      =μ*∑c,au (ac gt o) B a c*ac gt o B c b:=by rw[ju];exact sc λ _=>by ring
     _=_:=by rw[hm]
   have hw:=kD.mp (hW o D B H l i j k);rw[hw,cd B H,cd B H,f2,f2];ring
  rcases lt_trichotomy μ 0 with ht | rfl | hgt
  ·
   let r:Q:=(sqrt (-2*μ))⁻¹
   have d3:0< -2*μ:=by linarith
   have hr:=kN.mpr (sqrt_pos.mpr d3);have c': -(r^2)⁻¹=2*μ:=by simp only[r,inv_pow,kM,sq_sqrt d3.le];ring
   let W:=bL n S
   obtain⟨L,hL⟩:=ba gt (aX n S r hr) (2*μ) D P
    (rfl:ao n S∈atlas _ _) (trivial:W∈(ao n S).source) ei
    (λ l i j k=>by
     have e0:aa n (ao n S W)∈an (ao n S):=by change(aa n).symm (aa n W.1)∈bD n S;simp[W.2]
     rw[eT S hr e0,c'])
   obtain⟨Φ,cb⟩:=aZ gt (aX n S r hr) c0
    (cP S hr) br (c7 S hr) O W L hL
   exact bs Φ cb (eu hn hr)
  ·
   exfalso;apply em
   obtain⟨L,hL⟩:=ba gt (bv n) 0 D P
    (by simp:gQ (zS n)∈atlas _ _) (trivial:(0:zS n)∈_)
    (by simpa using ei) (λ l i j k=>by have h4:=funext (dE n);simp[h4,eO])
   have _:=dI n
   obtain⟨Φ,cb⟩:=aZ gt (bv n) c0 (cL n)
    br (cX n) O 0 L hL
   exact bU Φ cb
  ·
   exfalso;apply ew;let r:Q:=(sqrt (2*μ))⁻¹
   have d3:0<2*μ:=by linarith
   have hr:=kN.mpr (sqrt_pos.mpr d3);have _:Fact (0<r):=⟨hr⟩;have:gF (aG n r):=cm (by omega) r;have:Nonempty (Fin n):=⟨⟨0,S⟩⟩;have c':(r^2)⁻¹=2*μ:=by simp only[r,inv_pow,kM,sq_sqrt d3.le]
   let es:=aD n hr 1 (by norm_num)
   let W:=es.symm 0
   obtain⟨L,hL⟩:=ba gt (a5 n r) (2*μ) D P
    (Or.inl rfl:es∈atlas _ _) (es.map_target trivial:W∈es.source) ei
    (λ l i j k=>by rw[dV (Or.inl rfl),c'])
   obtain⟨Φ,cb⟩:=aZ gt (a5 n r) c0
    (cT n r) br (dc n r) O W L hL
   exact b9 Φ cb
 ·
  obtain⟨b,hb⟩:=bP (al gt D) H;let E:aL n:=λ i a=>b a i
  have c5:Eᵀ*ac gt o B*E=1:=by ext s t;rw[iD,<-hb s t];rw[iC,aj];simp only[iC,jv];rw[jt];exact z6 λ _ _=>by rw[iz];ring
  have f1:E.det≠0:=λ h0=>by have:=jG Matrix.det c5;simp[det_mul,h0]at this
  let M:=Eᵀ*ac gt o B*ae (ac gt o) B*E
  have eb:M.IsHermitian:=by
   ext s t;simp only[Matrix.conjTranspose_apply,star_trivial]
   have gc:Mᵀ=M:=by
    have gN:(af (ac gt o) B)ᵀ=af (ac gt o) B:=by ext i j;exact bi (al gt D) H i j
    have fz:=bn (al gt D) H
    calc
     Mᵀ=Eᵀ*(ac gt o B*ae (ac gt o) B)ᵀ*E:=by simp[M,transpose_mul,mul_assoc]
     _=M:=by rw[fz,gN,<-fz];simp[M,mul_assoc]
   exact jH gc s t
  let U:=(eb.eigenvectorUnitary:aL n)
  have ej:Uᵀ*U=1:=by simpa[star_eq_conjTranspose]using(iw.mp eb.eigenvectorUnitary.2)
  let ev:=eb.eigenvalues
  let vb:Fin n->ai n:=λ s=>(E*U)*ᵥsingle s 1
  have a' s t:aj (ac gt o) B (vb s) (vb t)=if s=t then 1 else 0:=by
   have hm:(E*U)ᵀ*ac gt o B*(E*U)=1:=by
    calc
     (E*U)ᵀ*ac gt o B*(E*U)
      =Uᵀ*(Eᵀ*ac gt o B*E)*U:=by simp[transpose_mul,mul_assoc]
     _=1:=by rw[c5,iF,ej]
   have:=jH hm s t;rw[iD]at this;rw[<-this];dsimp only[aj,vb];simp only[iQ,Matrix.col_apply,iC,iz,jv,ju];rw[jt];refine sc λ a=>?_
   rw[jt];exact y2 λ b i j=>by ring
  have R s:ae (ac gt o) B*ᵥvb s=ev s•vb s:=by
   have gm:M*ᵥ(λ a=>U a s)=ev s•(λ a=>U a s):=by
    have h1:=eb.mulVec_eigenvectorBasis s
    convert h1 using 2<;>(ext a;exact rfl)
   have ef:(Eᵀ*ac gt o B).det≠0:=λ h0=>by have:=jG Matrix.det c5;simp[det_mul,h0]at this
   refine iu ef ?_|>kD.mp
   rw[iM,iK,iJ,iJ]
   have h1:(Eᵀ*ac gt o B*ae (ac gt o) B)*ᵥvb s=M*ᵥ(λ a=>U a s):=by
    have ha:Eᵀ*ac gt o B*ae (ac gt o) B*(E*U)=M*U:=by simp only[M,iE]
    dsimp only[vb];rw[iJ,ha,<-iJ,iQ];rfl
   have h2:(Eᵀ*ac gt o B)*ᵥvb s=λ a=>U a s:=by dsimp only[vb];rw[iJ,<-iE (Eᵀ*ac gt o B) E U,c5,iG];exact iQ U s
   rw[show(Eᵀ*ac gt o B*ae (ac gt o) B*(E*U))*ᵥsingle s 1=(Eᵀ*ac gt o B*ae (ac gt o) B)*ᵥvb s from(iJ _ _ _).symm,h1,gm,h2,kA]
  have b4 s:ev s=κ∨ev s= -κ:=by
   have hh:vb s≠0:=λ h0=>by have:=a' s s;simp[h0,aj]at this
   have hm:=(b' o D B H (ev s)).mp ⟨vb s,hh,R s⟩;rw[hSpec2]at hm;simp only[Finset.mem_insert,Finset.mem_singleton]at hm;exact hm.symm
  let Sp:=univ.filter λ s=>ev s=κ
  let Sq:=univ.filter λ s=>ev s≠κ
  let p:=Sp.card;let q:=Sq.card
  have g1:p+q=n:=by simpa[p,q,Sp,Sq]using Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin n))) λ s:Fin n=>ev s=κ
  have hu:1≤p:=card_pos.mpr<|by
   have hm:κ∈c4:=by simp[hSpec2]
   obtain⟨v,hv,el⟩:=(b1 κ).mpr hm;by_contra dp;rw[Finset.not_nonempty_iff_eq_empty]at dp;have cz s:ev s= -κ:=(b4 s).resolve_left λ h=>Finset.notMem_empty s (dp▸h7.mpr ⟨jF s,h⟩);have hf:aj (ac gt o) B v (ae (ac gt o) B*ᵥv)=κ*aj (ac gt o) B v v:=by rw[el,bF (al gt D) H,aS,bF (al gt D) H]
   have d1:ae (ac gt o) B*ᵥv=(-κ)•v:=by
    let A:=E*U
    have ec:A.det≠0:=by
     have h1:U.det≠0:=λ h0=>by have:=jG Matrix.det ej;simp[det_mul,h0]at this
     exact iR E U▸mul_ne_zero f1 h1
    let c:=A⁻¹*ᵥv
    have d':v=∑s,c s•vb s:=by
     have:A*ᵥc=v:=by simp[c,mulVec_mulVec,mul_nonsing_inv _ ec.isUnit]
     ext i;simp only[vb,iQ,Matrix.col_apply,h6,iV,kk];rw[<-this];simp only[A,mulVec,dotProduct];exact sc λ _=>ko _ _
    conv_lhs=>rw[d']
    conv_rhs=>rw[d']
    simp[Matrix.mulVec_sum,mulVec_smul,R,cz,Finset.smul_sum,smul_smul,mul_comm]
   have ez:=bR (al gt D) H hv;rw[d1,bF (al gt D) H,aS,bF (al gt D) H]at hf;nlinarith
  have c1:1≤q:=card_pos.mpr<|by
   have hm: -κ∈c4:=by simp[hSpec2]
   obtain⟨v,hv,el⟩:=(b1 (-κ)).mpr hm;by_contra dp;rw[Finset.not_nonempty_iff_eq_empty]at dp;have cz s:ev s=κ:=by by_contra h;exact Finset.notMem_empty s (dp▸h7.mpr ⟨jF s,h⟩)
   let A:=E*U
   have ec:A.det≠0:=by
    have h1:U.det≠0:=λ h0=>by have:=jG Matrix.det ej;simp[det_mul,h0]at this
    exact iR E U▸mul_ne_zero f1 h1
   let c:=A⁻¹*ᵥv
   have d':v=∑s,c s•vb s:=by
    have:A*ᵥc=v:=by simp[c,mulVec_mulVec,mul_nonsing_inv _ ec.isUnit]
    ext i;simp only[vb,iQ,Matrix.col_apply,h6,iV,kk];rw[<-this];simp only[A,mulVec,dotProduct];exact sc λ _=>ko _ _
   have d2:ae (ac gt o) B*ᵥv=κ•v:=by
    (conv_lhs=>rw[d']);(conv_rhs=>rw[d'])
    simp[Matrix.mulVec_sum,mulVec_smul,R,cz,Finset.smul_sum,smul_smul,mul_comm]
   have ez:=bR (al gt D) H hv;have h1:=el.symm.trans d2;have:(2*κ)•v=0:=by ext i;have:=jI h1 i;simp only[iV,iY,kk]at this ⊢;linarith
   exact hv ((smul_eq_zero.mp this).resolve_left (by linarith))
  have c2:∃σ:Fin p ⊕ Fin q ≃ Fin n,(∀i,ev (σ (inl i))=κ)∧(∀j,ev (σ (inr j))= -κ):=by
   let ep:=(Sp.equivFin).symm
   let eq:=(Sq.equivFin).symm
   let σ:Fin p ⊕ Fin q ≃ Fin n:={
    toFun:=λ x=>match x with | inl i=>(ep i).1 | inr j=>(eq j).1
    invFun:=λ s=>if h:ev s=κ then
      inl (ep.symm ⟨s,h7.mpr ⟨jF s,h⟩⟩)
     else inr (eq.symm ⟨s,h7.mpr ⟨jF s,h⟩⟩)
    left_inv:=λ x=>by
     rcases x with i | j
     · have hi:=(h7.mp (ep i).2).2;simp[hi]
     · have hj:=(h7.mp (eq j).2).2;simp[hj]
    right_inv:=λ s=>by by_cases h:ev s=κ<;>simp[h]}
   exact⟨σ,λ i=>(h7.mp (ep i).2).2,λ j=>(b4 _).resolve_left (h7.mp (eq j).2).2⟩
  let r:Q:=(sqrt (2*κ))⁻¹
  have e':0<2*κ:=by linarith
  have hr:=kN.mpr (sqrt_pos.mpr e');have c':(r^2)⁻¹=2*κ:=by dsimp only[r];rw[inv_pow,kM,sq_sqrt e'.le]
  by_cases dq:p=1
  ·
   have gb:1+(n-1)=n:=by omega
   let _:Fact (1+(n-1)=n):=⟨gb⟩
   have ca:∃σ:Fin 1 ⊕ Fin (n-1) ≃ Fin n,(∀i,ev (σ (inl i))=κ)∧(∀j,ev (σ (inr j))= -κ):=by
    have ho:q=n-1:=by omega
    obtain⟨σ,h1,h2⟩:=c2;let e1:=finCongr dq.symm
    let e2:=finCongr ho.symm
    exact⟨(Equiv.sumCongr e1 e2).trans σ,λ i=>h1 (e1 i),λ j=>h2 (e2 j)⟩
   have K:1≤n-1:=by omega
   obtain⟨L,hL⟩:=cR gt (bv 1) (aX (n-1) K r hr)
    D P (by simp:gQ (zS 1)∈atlas _ _)
    (trivial:(0:zS 1)∈_) (rfl:ao (n-1) K∈atlas _ _)
    (trivial:bL (n-1) K∈_) (hW o D B H) a' R ca
    (λ l i j k=>by rw[show i=l from jr i l,show j=l from jr j l,kA,kw,eW])
    (λ l i j k=>by
     have e0:aa (n-1) (ao (n-1) K (bL (n-1) K))∈an (ao (n-1) K):=by change(aa (n-1)).symm (aa (n-1) (bL (n-1) K).1)∈bD (n-1) K;simp[(bL (n-1) K).2]
     rw[eT K hr e0,c'];ring)
   obtain⟨Φ,cb⟩:=aZ gt
    (aN (n:=n) (bv 1) (aX (n-1) K r hr))
    c0 (dW (cL 1) (cP K hr))
    br (ek (cX 1) (c7 K hr))
    O (a9.mk' (0,bL (n-1) K)) L hL
   exact bs Φ cb (dL hn hr)
  ·
   have f':2≤p:=by omega
   have _:Fact (0<r):=⟨hr⟩;have _:Fact (p+q=n):=⟨g1⟩;have:gF (aG p r):=cm f' r;have:Nonempty (Fin p):=⟨⟨0,by omega⟩⟩;let es:=aD p hr 1 (by norm_num)
   let ea:=es.symm 0
   let c3:=bL q c1
   obtain⟨L,hL⟩:=cR gt (a5 p r) (aX q c1 r hr)
    D P (Or.inl rfl:es∈atlas _ _) (es.map_target trivial:ea∈es.source)
    (rfl:ao q c1∈atlas _ _) (trivial:c3∈_) (hW o D B H)
    a' R c2
    (λ l i j k=>by rw[dV (Or.inl rfl),c'])
    (λ l i j k=>by
     have e0:aa q (ao q c1 c3)∈an (ao q c1):=by change(aa q).symm (aa q c3.1)∈bD q c1;simp[c3.2]
     rw[eT c1 hr e0,c'];ring)
   obtain⟨Φ,cb⟩:=aZ gt
    (aN (n:=n) (a5 p r) (aX q c1 r hr))
    c0 (dW (cT p r) (cP c1 hr))
    br (ek (dc p r) (c7 c1 hr))
    O (a9.mk' (ea,c3)) L hL
   exact bs Φ cb (dw f' c1 g1 hr)
lemma du{n}(hn:1≤n){M}[gG M][gH (zS n) M][gI n M](g:zR n M)(f:M≃ₘ^∞⟮zK n,zK n⟯M){c:M->Q}(P:∀x,0<c x)(o:∀x u v,g.inner (f x) (zM f x u) (zM f x v)=c x*g.inner x u v){d k:zP M (zS n)}(r:d∈atlas (zS n) M)(D:k∈atlas (zS n) M){l}(J:l∈an d)(A:f (ah d l)∈k.source):∃(U:y4 n) (K:y6 n) (u:y7 n),l∈U∧U⊆an d∧aA U (an k) K∧zD u U∧(∀x∈U,c (ah d x)=exp (2*u x))∧(∀x∈U,ad K (ac g k) x=am u (ac g d) x)∧K l=aa n (k (f (ah d l))):=by
 let W:zR n M:={
  inner:=λ x=>(c x)•g.inner x
  symm:=λ x u v=>by simp[g.symm]
  pos:=λ x v hv=>kW (P x) (g.pos x v hv)
  smooth:=λ e Y u v=>by
   have R:zD (λ y=>c (e.symm y)) e.target:=λ y hy=>(((ch hn g f P o Y).contDiffAt
    ((aW e).mem_nhds (by simpa[an]using hy))).comp y
    (aa n).contDiff.contDiffAt).contDiffWithinAt
   exact R.mul (g.smooth e Y u v)}
 let U:y4 n:={z∈an d | ah d z∈(zU:Set _)∧f (ah d z)∈k.source}
 let K:y6 n:=λ z=>aa n (k (f (ah d z)))
 obtain⟨hd,_,S⟩:=a0 W g lv f.contMDiff.contMDiffOn (c:=λ _=>1) (λ _ _=>lh) (λ z _ u v=>by simp only[kt];exact o z u v) r D;have H z (hz:z∈U):ad K (ac g k) z=ac W d z:=by simpa only[km]using S z hz
 have V:l∈U:=⟨J,trivial,A⟩;have O:U⊆an d:=λ _ h=>h.1;have L:K l=aa n (k (f (ah d l))):=rfl;let u:y7 n:=λ x=>(1/2:Q)*log (c (ah d x))
 have hu:zD u U:=jW.mul<|((ch hn g f P o r).mono O).log λ x _=>(P _).ne';have B:∀x∈U,c (ah d x)=exp (2*u x):=λ x _=>by dsimp only[u];rw[<-kn];norm_num;exact(exp_log (P _)).symm
 refine⟨U,K,u,V,O,hd,hu,B,λ x hx=>?_,L⟩
 rw[H x hx];ext i j;simp[ac,W,am,<-B x hx]
lemma cj{n}{U:y4 n}(V:lx U){h o:y5 n}(O:∀x∈U,h x=o x){x}(Y:x∈U):aF h x=aF o x∧bk h x=bk o x∧a4 h x=a4 o x:=by
 have r:h=ᶠ[z0 x] o:=g2 (V.mem_nhds Y) O
 have H:ab h=ᶠ[z0 x] ab o:=by
  filter_upwards[r.eventually_nhds]with y hy;ext a b c;have A t u v:pd t (λ z=>h z u v) y=pd t (λ z=>o z u v) y:=by simp[pd,fderiv_eq (hy.mono λ z L=>congr_fun₂ L u v)]
  simp[ab,au,hy.self_of_nhds,A]
 have D:aq h=ᶠ[z0 x] aq o:=by
  filter_upwards[H.eventually_nhds]with y hy;ext a b c d;have A t u v w:pd t (λ z=>ab h z u v w) y=pd t (λ z=>ab o z u v w) y:=by have W:=hy.mono λ z L=>jI (jI (jI L u) v) w;simp[pd,fderiv_eq W]
  simp[aq,hy.self_of_nhds,A]
 have S:af h=ᶠ[z0 x] af o:=by filter_upwards[r,D]with y hy hr;ext j k;simp[af,aF,c8,au,hy,hr]
 have M i j k:bl h x i j k=bl o x i j k:=by
  have A a b c:pd a (λ z=>af h z b c) x=pd a (λ z=>af o z b c) x:=by simp[pd,fderiv_eq (S.mono λ z L=>congr_fun₂ L b c)]
  simp[bl,aK,A,H.self_of_nhds,S.self_of_nhds]
 have B:au h x=au o x:=by simp[au,r.self_of_nhds]
 have J:c8 h x=c8 o x:=by ext i j;simp[c8,D.self_of_nhds]
 have K:aF h x=aF o x:=by simp[aF,B,J]
 have P:af h x=af o x:=by ext i j;simp[af,J,K,r.self_of_nhds]
 have R l i j k:cf h x l i j k=cf o x l i j k:=by simp[cf,ae,D.self_of_nhds,P,B,r.self_of_nhds]
 exact⟨K,by simp only[bk,R,B,r.self_of_nhds],by simp only[a4,M,B]⟩
theorem f3:∀(n:ℕ) (M:Type) [gG M] [gE M] [gL M] [gD M] [gH (zS n) M] [gI n M] (g:zR n M) (d:Type) [gG d] [gE d] [gL d] [gH (zS n) d] [gI n d] (S:zR n d) (p:d->M),IsUniversalRiemannianCover S g p->lI S->¬IsIsometricToEuclidean S->¬IsIsometricToRoundSphere S->lL g=lK g:=by
 intro n M _ _ _ _ _ _ g d _ _ _ _ _ gt p c2 W b2 c4;refine Set.Subset.antisymm ?_ (λ f hf=>⟨λ _=>1,λ _=>lh,λ x u v=>by simpa using hf x u v⟩)
 refine dj c2 ?_
 have:gD d:=c2.1;have:gF d:=c2.2.1;obtain⟨B⟩:=(inferInstance:Nonempty d);let A:=chartAt (zS n) B
 have K:A∈atlas (zS n) d:=jK _ B;have R:B∈A.source:=jJ _ B;let H:=aa n (A B)
 have cd:H∈an A:=by simp[an,H,A.map_source R]
 have o:∀e∈atlas (zS n) d,∀x∈an e,aF (ac gt e) x=aF (ac gt A) H∧bk (ac gt e) x=bk (ac gt A) H∧a4 (ac gt e) x=a4 (ac gt A) H:=by
  intro e he x hx;obtain⟨σ,ei,c'⟩:=W (ah e x) B;let U:y4 n:={z∈an e | ah e z∈(zU:Set _)∧σ (ah e z)∈A.source}
  let φ:y6 n:=λ z=>aa n (A (σ (ah e z)))
  obtain⟨hd,_,ec⟩:=a0 gt gt lv σ.contMDiff.contMDiffOn (c:=λ _=>1) (λ _ _=>lh) (λ z _ u v=>by simpa only[kt]using ei z u v) he K;have V z (hz:z∈U):ad φ (ac gt A) z=ac gt e z:=by simpa only[km]using ec z hz
  have J:x∈U:=⟨hx,trivial,c'.symm▸R⟩;have dP:φ x=aa n (A (σ (ah e x))):=rfl;have ca:φ x=H:=by simp[dP,c',H]
  obtain⟨s1,s2,s3⟩:=cj hd.isOpen V J;have d4:=al gt K;have k1:=(ee d4 hd J).trans (jG _ ca);have k2:=(dG d4 hd J).trans (jG _ ca);have k3:=(df d4 hd J).trans (jG _ ca);exact⟨s1.symm.trans k1,s2.symm.trans k2,s3.symm.trans k3⟩
 rcases n with _ | _ | _ | _ | m
 ·
  exfalso;apply b2
  have dq(z:d):z=B:=by
   have ho(w:d):lx ({w}:Set d):=by
    let ew:=chartAt (zS 0) w
    have:({w}:Set d)=ew.source:=Set.ext λ a=>⟨λ h=>h▸jJ _ w,λ ha=>ew.injOn ha (jJ _ w) (jr _ _)⟩;rw[this];exact ew.open_source
   by_contra eb
   obtain⟨w,-,h1,h2⟩:=lw {B} {B}ᶜ (ho B)
    (i5.mpr λ a ha=>g3 ((ho a).mem_nhds rfl)
     λ b hb=>by subst hb;exact ha)
    (λ a _=>Classical.em (a=B)) ⟨B,trivial,rfl⟩ ⟨z,trivial,eb⟩
   exact h2 h1
  let Φ:d≃ₘ^∞⟮zK 0,zK 0⟯zS 0:={toFun:=λ _=>0,invFun:=λ _=>B,left_inv:=λ z=>(dq z).symm,right_inv:=λ y=>jr _ _,contMDiff_toFun:=contMDiff_const,contMDiff_invFun:=contMDiff_const}
  exact⟨Φ,λ z u v=>by have hu:u=(0:zT 0 z):=jr (α:=zS 0) u 0;rw[hu,ls,ls,LinearMap.zero_apply];exact @inner_zero_left Q (zS 0) _ _ _ _⟩
 ·
  exfalso;apply b2;have b3:aY gt:=λ e _ x _=>fI _ x
  obtain⟨L,hL⟩:=ba gt (bv 1) 0 K R
   (by simp:gQ (zS 1)∈atlas _ _)
   (trivial:(0:zS 1)∈_)
   (λ l i j k=>by simp[eW])
   (λ l i j k=>by simp[eW])
  obtain⟨Φ,c5⟩:=aZ gt (bv 1) b3 (cL 1)
   W (cX 1) B 0 L hL
  exact bU Φ c5
 ·
  let K₀:Q:=aF (ac gt A) H/2
  have b3:aY gt:=λ e he x hx=>et (al gt he) (K₀:=K₀)
   (λ z hz=>(o e he z hz).1.trans (by dsimp[K₀];ring)) hx
  have d1:∀l i j k,aq (ac gt A) H l i j k=K₀*((if l=i then 1 else 0)*ac gt A H j k -
    (if l=j then 1 else 0)*ac gt A H i k):=
   fF (al gt K) cd
  rcases lt_trichotomy K₀ 0 with el | h0 | hgt
  · let r:Q:=(sqrt (-K₀))⁻¹
    have hK:0< -K₀:=by linarith
    have hr:=kN.mpr (sqrt_pos.mpr hK);have dp: -(r^2)⁻¹=K₀:=by simp[r,inv_pow,inv_inv,sq_sqrt hK.le]
    let br:=bL 2 (by omega)
    have c1:1≤2:=by omega
    let a':=bL 2 c1
    obtain⟨L,hL⟩:=ba gt (aX 2 c1 r hr) K₀ K R
     (rfl:ao 2 c1∈atlas _ _) (trivial:a'∈_) d1
     (λ l i j k=>by
      have ef:aa 2 (ao 2 c1 a')∈an (ao 2 c1):=by change(aa 2).symm (aa 2 a'.1)∈bD 2 c1;simp[a'.2]
      rw[eT c1 hr ef,dp])
    obtain⟨Φ,c5⟩:=aZ gt (aX 2 (by omega) r hr) b3
     (cP (by omega) hr) W (c7 (by omega) hr) B br L hL
    exact bs Φ c5 (eD hr)
  · exfalso;apply b2
    obtain⟨L,hL⟩:=ba gt (bv 2) 0 K R
     (by simp:gQ (zS 2)∈atlas _ _)
     (trivial:(0:zS 2)∈_) (by simpa[h0]using d1)
     (λ l i j k=>by have e1:=funext (dE 2);simp[e1,eO])
    obtain⟨Φ,c5⟩:=aZ gt (bv 2) b3 (cL 2)
     W (cX 2) B 0 L hL
    exact bU Φ c5
  · exfalso;apply c4
    let r:Q:=(sqrt K₀)⁻¹
    have hr:=kN.mpr (sqrt_pos.mpr hgt);have _:Fact (0<r):=⟨hr⟩;have:gF (aG 2 r):=cm ln r;let es:=aD 2 hr 1 (by norm_num)
    let br:=es.symm 0
    have dp:(r^2)⁻¹=K₀:=by simp[r,inv_pow,inv_inv,sq_sqrt hgt.le]
    obtain⟨L,hL⟩:=ba gt (a5 2 r) K₀ K R
     (Or.inl rfl:es∈atlas _ _) (es.map_target trivial:br∈es.source) d1
     (λ l i j k=>by rw[dV (Or.inl rfl),dp])
    obtain⟨Φ,c5⟩:=aZ gt (a5 2 r) b3
     (cT 2 r) W (dc 2 r) B br L hL
    exact b9 Φ c5
 ·
  let c0:=a4 (ac gt A) H
  by_cases d':c0=0
  · exact bO ln gt W b2 c4
     (λ e he x hx=>eP (al gt he) hx)
     (λ e he x hx=>(d6 (al gt he) hx).mp ((o e he x hx).2.2.trans d'))
  · intro f ⟨c,hc,hconf⟩ z u' v'
    let D:=chartAt (zS 3) z;let b1:=chartAt (zS 3) (f z)
    have O:=jK (zS 3) z;have P:=jK (zS 3) (f z);have cz:z∈D.source:=jJ _ z;let Y:=aa 3 (D z)
    have cc:Y∈an D:=by simp[an,Y,D.map_source cz]
    have b4:ah D Y=z:=by simp[ah,Y,D.left_inv cz]
    obtain⟨U,φ,u,J,d2,hd,hu,c3,V,ej⟩:=du (by omega)
     gt f hc hconf O P cc (by rw[b4];exact jJ _ (f z))
    have h1:=(df (al gt P) hd J).trans (o b1 P (φ Y) (hd.mapsTo J)).2.2
    have h2:a4 (ad φ (ac gt b1)) Y=exp (-6*u Y)*c0:=(cj hd.isOpen V J).2.2.trans
     ((eB ((al gt O).mono hd.isOpen d2) hu J).trans
      (by rw[(o D O Y cc).2.2]))
    have e3:=ma d' (h2.symm.trans (h1.trans (kt c0).symm));have dv:u Y=0:=by have:=Real.exp_injective (by simpa using e3);linarith
    have d3:c z=1:=by rw[<-b4,c3 Y J,dv];simp
    simpa[d3]using hconf z u' v'
 ·
  let n':=m+4
  have ea:4≤n':=by omega
  let cb:=bk (ac gt A) H
  by_cases e0:cb=0
  · have b':∀e∈atlas (zS n') d,∀x∈an e,∀l i j k,cf (ac gt e) x l i j k=0:=λ e he x hx=>(eE (al gt he) hx).mp
     ((o e he x hx).2.1.trans e0)
    exact bO (by omega) gt W b2 c4 b' λ e he x hx=>ed ea (al gt he) (b' e he) hx
  · intro f ⟨c,hc,hconf⟩ z u' v'
    let D:=chartAt (zS n') z;let b1:=chartAt (zS n') (f z)
    have O:=jK (zS n') z;have P:=jK (zS n') (f z);have cz:z∈D.source:=jJ _ z;let Y:=aa n' (D z)
    have cc:Y∈an D:=by simp[an,Y,D.map_source cz]
    have b4:ah D Y=z:=by simp[ah,Y,D.left_inv cz]
    obtain⟨U,φ,u,J,d2,hd,hu,c3,V,-⟩:=du (by omega)
     gt f hc hconf O P cc (by rw[b4];exact jJ _ (f z))
    have h1:=(dG (al gt P) hd J).trans (o b1 P (φ Y) (hd.mapsTo J)).2.1
    have h2:bk (ad φ (ac gt b1)) Y=exp (-4*u Y)*cb:=(cj hd.isOpen V J).2.1.trans
     ((fs (by omega) ((al gt O).mono hd.isOpen d2) hu J).trans
      (by rw[(o D O Y cc).2.1]))
    have e2:=ma e0 (h2.symm.trans (h1.trans (kt cb).symm));have dv:u Y=0:=by have:=Real.exp_injective (by simpa using e2);linarith
    have d3:c z=1:=by rw[<-b4,c3 Y J,dv];simp
    simpa[d3]using hconf z u' v'
end
end Z
theorem OMA.solution : type_of% @OMA.S_mo_461285.main := Z.f3
