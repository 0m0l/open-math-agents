import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra
/-! Split the unit-root sampled contour bound at the disk-limit and bias estimates. -/
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5), only for joining the parts below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.lean (via LTS Wiki)
--   Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)
--   Credit: @bigdegenenergy (shortened by @Ciphore)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.lean (via LTS Wiki)
--   Credit: @bigdegenenergy
-- Golf: new short proof. Area formula for the rotating level curves, Fourier series of the sampled sine, contour shift for the exterior modes. Notes above describe the earlier proof.

open Real renaming pi→ za,sin→ zd,circleAverage→ zh,pi_pos→ zi,norm_of_nonneg→ zk,cos→ zq,sin_eq_zero_iff→ zv,sin_add_pi→ zN,cos_neg→ zU,dist_eq→ z5,volume_Ioc→ z6,norm_eq_abs→ z9,sq_sqrt→ yr,le_sqrt_of_sq_le→ ys,volume_Icc→ yt,pi_ne_zero→ yy,circleAverage_eq_circleIntegral→ yI,two_pi_pos→ yO,sqrt_le_iff→ yP
open ENNReal renaming ofReal→ zb,ofReal_add→ zo,ofReal_mul→ zw,ofReal_le_ofReal→ zy,ofReal_toReal→ zB,ofReal_sum_of_nonneg→ zX,add_ne_top→ ya,toReal_mul→ yb,ofReal_le_ofReal_iff→ yc,toReal_inv→ ye,tsum_le_tsum→ yh,tsum_eq_zero→ yo,ofReal_natCast→ yA,toReal_ofReal→ yQ,sum_le_tsum→ yS,eq_top_of_forall_nnreal_le→ yT,coe_le_coe→ yU,tsum_mul_left→ yV,rpow_one→ yW,ofReal_eq_zero→ y3,coe_one→ xd,natCast_ne_top→ xo,add_le_add_iff_right→ xp,add_le_add_iff_left→ xq,toReal_ofNat→ xr,mul_eq_top→ xT,toReal_le_of_le_ofReal→ xX,ofReal_ne_top→ xY,continuousAt_toReal→ x4,ofReal_inv_of_pos→ x5,ofReal_add_le→ x6
open Complex renaming exp→ zc,exp_add→ zj,norm_real→ zl,norm_exp_ofReal_mul_I→ zp,slitPlane→ zt,exp_ofReal_mul_I_im→ zx,exp_nat_mul→ zA,sq_norm→ zC,normSq_apply→ zD,ofReal_add→ zE,norm_natCast→ zG,conj_ofReal→ zH,exp_ofReal_mul_I_re→ zJ,isOpen_slitPlane→ zK,im_ofReal_mul→ zM,measurableEquivRealProd→ zO,star_def→ zR,norm_mul_exp_arg_mul_I→ zW,ofReal_pow→ z2,exp_ne_zero→ z4,re_ofReal_mul→ yf,imCLM→ yj,ofRealCLM→ yk,log→ yl,log_im→ ym,volume_preserving_equiv_real_prod→ yn,mem_slitPlane_iff_arg→ yp,re_add_im→ yq,ofReal_inj→ yw,norm_of_nonneg→ yx,ofReal_cos→ yB,exp_neg→ yC,ofReal_sin→ yD,abs_re_le_norm→ yE,re_sum→ yF,re_le_norm→ yG,norm_cpow_real→ yH,exp_conj→ yK,slitPlane_ne_zero→ yL,cpow_def_of_ne_zero→ yM,polarCoord→ yN,basisOneI→ yY,coe_basisOneI→ yZ,coe_basisOneI_repr→ y0,measurable_arg→ y4,re→ y5,ext_iff→ y6,measurableEquivRealProd_symm_apply→ y7,continuous_im→ y8,im→ y9,im_sum→ xa,im_mul_ofReal→ xb,one_cpow→ xf,differentiableOn_dslope→ xg,cpow_nat_inv_pow→ xh,abs_im_le_norm→ xi,ofReal_neg→ xj,sub_im→ xk,exp_eq_exp_iff_exists_int→ xl,ofReal_ne_zero→ xm,ofReal_sub→ xn,ofReal_div→ xs,cos→ xt,ofReal_mul→ xu,exp_int_mul_two_pi_mul_I→ xv,sin→ xw,ofReal_zero→ xx,exp_zero→ xy,ofReal→ xz,continuous_ofReal→ xA,real_smul→ xB,hasSum_re→ xC,ofReal_re→ xD,add_re→ xE,normSq→ xF,normSq_pos→ xG,inv_re→ xH,div_natCast_re→ xI,inv_def→ xJ,normSq_eq_norm_sq→ xK,circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable→ xL,log_conj→ xM,conj_I→ xN,ofReal_exp→ xO,inv_eq_conj→ xP,exp_sub→ xQ,polarCoord_symm_apply→ xR,exp_mul_I→ xS,integral_comp_polarCoord_symm→ xU,lintegral_comp_polarCoord_symm→ xV,norm_polarCoord_symm→ xW,reCLM→ xZ,reCLM_apply→ x3
open Metric renaming closedBall→ zf,ball→ zu,isClosed_closedBall→ zF,mem_closedBall→ z7,mem_ball→ yi,ball_subset_closedBall→ yJ
open Finset renaming range→ zg,sum_congr→ zm,sum_le_sum→ zI,sum_range_succ→ zL,sum_mul→ zQ,sum_range_succ'→ zV,sum_div→ zY,mul_sum→ zZ,sum_add_distrib→ z8,prod_mul_distrib→ yg,sum_le_card_nsmul→ yz
open Function renaming comp→ zP,comp_apply→ zS,onFun→ yX,invFunOn→ xc
open TopologicalSpace renaming denseSeq→ zT,denseRange_denseSeq→ yR
open ENat renaming toENNReal_le→ z3,toENNReal_add→ yv
open MeasureTheory Set Filter
open Polynomial
noncomputable section
namespace J
section
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {A C:Set X} {f:X→ Y}
def N (A:Set X) (f:X→ Y) (h:Y):ENNReal:=({z|z∈A∧f z=h}.encard:ENat)
lemma s1 (h:IsSigmaCompact A) (c:IsClosed C):IsSigmaCompact (A∩C):=by
  obtain ⟨K,k,rfl⟩:=h
  exact ⟨fun n=>K n∩C,fun n=>(k n).inter_right c,(iUnion_inter _ _).symm⟩
lemma s2 (h:IsSigmaCompact A) (c:IsOpen C):IsSigmaCompact (A∩C):=by
  obtain ⟨F,f,-,e,-⟩:=c.exists_iUnion_isClosed
  rw [←e,inter_iUnion]
  exact isSigmaCompact_iUnion _ fun n=>s1 h (f n)
lemma s3 {V:ℕ→ Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (i):IsSigmaCompact (A∩disjointed V i):=by
  rw [disjointed_eq_inter_compl,←inter_assoc]
  exact s1 (s2 h (v i)) (isClosed_biInter fun j _=>(v j).isClosed_compl)
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→ Set X:=disjointed fun i=>zu (zT X i) (1/(m+1))
lemma sm (h:IsSigmaCompact A):MeasurableSet A:=by
  obtain ⟨K,k,rfl⟩:=h
  exact .iUnion fun n=>(k n).measurableSet
lemma N1 (h:IsSigmaCompact A) (c:Continuous f) (x):N A f x=Measure.count (A∩f⁻¹'{x}):=(Measure.count_apply ((sm h).inter ((isClosed_singleton.preimage c).measurableSet))).symm
lemma N2 {V:ℕ→ Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i) (c:Continuous f) (x):N A f x=∑' i,N (A∩disjointed V i) f x:=by
  simp only [N1 h c,N1 (s3 h v _) c]
  rw [←measure_iUnion]
  · congr 1
    rw [←iUnion_inter,←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
  · exact fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.1.2) fun _ h=>h.1.2
  · exact fun i=>(sm (s3 h v i)).inter ((isClosed_singleton.preimage c).measurableSet)
lemma Db (m i):IsOpen (zu (zT X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zu (zT X i) (1/((m:ℝ)+1))=univ:=by
  refine eq_univ_of_forall fun z=>mem_iUnion.2 ?_
  obtain ⟨i,h⟩:=(yR X).exists_dist_lt z (Nat.one_div_pos_of_nat (n:=m))
  exact ⟨i,h⟩
lemma s5 (h:IsSigmaCompact A) (m i):IsSigmaCompact (A∩D X m i):=s3 h (Db m) i
lemma H2 {V:ℕ→ Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i):μH[1] A=∑' i,μH[1] (A∩disjointed V i):=by
  rw [←measure_iUnion (fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.2) fun _ h=>h.2) fun i=>sm (s3 h v i),←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
def c (A:Set X) (f:X→ Y) (m:ℕ) (h:Y):ENNReal:=∑' i,(f '' (A∩D X m i)).indicator 1 h
lemma o1 {z} (b:z∈A):1≤ N A f (f z):=by
  have:=one_le_encard_iff_nonempty.2 (⟨z,b,rfl⟩:{x|x∈A∧f x=f z}.Nonempty)
  rw [N]
  exact_mod_cast this
lemma cN (a:IsSigmaCompact A) (k:Continuous f) (m h):c A f m h≤ N A f h:=by
  rw [c,N2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm) k]
  refine yh fun i=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
lemma Nc (A:Set X) (f:X→ Y) (h):N A f h≤ liminf (fun m=>c A f m h) atTop:=by
  have k (n:ℕ) (e:(n:ENat)≤{z|z∈A∧f z=h}.encard):(n:ENNReal)≤ liminf (fun m=>c A f m h) atTop:=by
    obtain ⟨t,s,q⟩:=exists_subset_encard_eq e
    lift t to Finset X using finite_of_encard_eq_coe q
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_inj] at q
    subst q
    have:∀ᶠm:ℕ in atTop,∀x∈t,∀y∈t,x≠y→2/((m:ℝ)+1)< dist x y:=by
      simp only [Finset.eventually_all]
      intro x _ y _
      by_cases o:x=y
      · simp [o]
      · have:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
        rw [mul_zero] at this
        filter_upwards [this.eventually_lt_const (dist_pos.2 o)] with n p _
        rwa [mul_one_div] at p
    refine le_liminf_of_le (by isBoundedDefault) (this.mono fun m g=>?_)
    have j (x:X):∃i,x∈D X m i:=mem_iUnion.1 (by rw [D,iUnion_disjointed,Dc];trivial)
    choose j J using j
    have I:InjOn j t:=fun x a y b e=>by
      by_contra o
      have u:=disjointed_subset _ _ (J x)
      have v:=disjointed_subset _ _ (J y)
      rw [←e] at v
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (yi.1 u).le (yi.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zI fun i a=>?_).trans (yS _)
    obtain ⟨x,b,rfl⟩:=Finset.mem_image.1 a
    rw [indicator_of_mem (show h∈f '' (A∩D X m (j x)) from ⟨x,⟨(s b).1,J x⟩,(s b).2⟩)]
    simp
  rw [N]
  generalize {z|z∈A∧f z=h}.encard=e at *
  induction e with
  | top=>
    refine (yT fun r=>?_).ge
    exact (yU.2 (Nat.le_ceil r)).trans (by simpa using k ⌈r⌉₊ le_top)
  | coe n=>exact k n le_rfl
lemma cm (a:IsSigmaCompact A) (k:Continuous f) (m):Measurable (c A f m):=.tsum fun i=>measurable_one.indicator (sm ((s5 a m i).image k))
lemma Ml (a:IsSigmaCompact A) (k:Continuous f):Measurable (N A f):=by
  convert Measurable.liminf (cm a k) using 2 with x
  refine (Nc A f _).antisymm ?_
  exact (liminf_le_liminf (.of_forall fun m=>cN a k m _)).trans_eq (liminf_const _)
lemma ei {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f) {K:NNReal} (l:LipschitzOnWith K f A):∫⁻x,N A f x≤ K*μH[1] A:=by
  refine (lintegral_mono (Nc A f)).trans ((lintegral_liminf_le (cm a k)).trans ?_)
  refine (liminf_le_liminf (.of_forall fun m=>?_)).trans_eq (liminf_const _)
  simp only [c]
  have s i:=sm ((s5 a m i).image k)
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←yV]
  refine yh fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [yW] at this
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zc (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma eu {X ι:Type*} [Countable ι] {A:ι→ Set X} (h:Pairwise (yX Disjoint A)):((⋃i,A i).encard:ENNReal)=∑' i,((A i).encard:ENNReal):=by
  let:MeasurableSpace X:=⊤
  have k:∀B:Set X,(B.encard:ENNReal)=Measure.count B:=fun B=>(Measure.count_apply MeasurableSpace.measurableSet_top).symm
  simp only [k]
  exact measure_iUnion h fun _=>MeasurableSpace.measurableSet_top
lemma am {s:Set ℂ} (hs:MeasurableSet s) {f:ℂ→ℂ} {D:ℂ→ℝ} (m:Measurable D) (h:∀z∈s,∃A:ℂ→L[ℝ] ℂ,A.det=D z∧HasFDerivAt f A z):AEMeasurable (N s f)∧∫⁻y,N s f y=∫⁻z in s,zb |D z|:=by
  classical
  choose! f' o h using h
  let u:=s∩{z|D z≠0}
  have us:u⊆s:=inter_subset_left
  have hu:MeasurableSet u:=hs.inter (m (measurableSet_singleton 0).compl)
  have h1:∀z∈u,HasFDerivWithinAt f (f' z) u z:=fun z k=>(h z k.1).hasFDerivWithinAt
  let r:(ℂ→L[ℝ] ℂ)→ NNReal:=fun A=>if h:A.det≠0 then ‖((A.toContinuousLinearEquivOfDetNeZero h).symm:ℂ→L[ℝ] ℂ)‖₊⁻¹/2 else 1
  have r0:∀A,r A≠0:=fun A=>by
    by_cases h:A.det≠0
    · have:=(A.toContinuousLinearEquivOfDetNeZero h).nnnorm_symm_pos
      simp only [r,dif_pos h];exact (half_pos (inv_pos.2 this)).ne'
    · simp only [r,dif_neg h];exact one_ne_zero
  obtain ⟨t,A,td,tm,tu,ta,tb⟩:=exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f u f' h1 r r0
  have i:∀n,InjOn f (u∩t n):=fun n=>by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨y,yu,e⟩:=tb e n
    have d:(A n).det≠0:=by rw [e,o _ yu.1];exact yu.2
    have a:=ta n
    simp only [r,dif_pos d] at a
    exact ApproximatesLinearOn.injOn (f':=(A n).toContinuousLinearEquivOfDetNeZero d) a (.inr (half_lt_self (inv_pos.2 (ContinuousLinearEquiv.nnnorm_symm_pos _))))
  have im:∀n,MeasurableSet (f '' (u∩t n)):=fun n=>measurable_image_of_fderivWithin (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)
  have e:∀y,N u f y=∑' n,(f '' (u∩t n)).indicator 1 y:=fun y=>by
    have k:∀n,(u∩t n∩f⁻¹'{y}).Subsingleton:=fun n a a' b b'=>i n a'.1 b'.1 (a'.2.trans b'.2.symm)
    have U:{z|z∈u∧f z=y}=⋃n,u∩t n∩f⁻¹'{y}:=by
      rw [←iUnion_inter,←inter_iUnion,inter_eq_self_of_subset_left tu];rfl
    rw [N,U,eu fun a b c=>(td c).mono (fun _ x=>x.1.2) fun _ x=>x.1.2]
    refine tsum_congr fun n=>?_
    rcases (k n).eq_empty_or_singleton with e|⟨x,e⟩
    · rw [e,indicator_of_notMem,encard_empty];simp
      rintro ⟨z,a,b⟩
      exact e.le ⟨a,b⟩
    · have:x∈u∩t n∩f⁻¹'{y}:=e.ge rfl
      rw [e,encard_singleton,indicator_of_mem (show y∈f '' (u∩t n) from ⟨x,this.1,this.2⟩)];simp
  have z:volume (f '' (s∩{z|D z=0}))=0:=addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z k=>(h z k.1).hasFDerivWithinAt) fun z k=>(o z k.1).trans k.2
  have E:N s f=ᵐ[volume] N u f:=(measure_eq_zero_iff_ae_notMem.1 z).mono fun y k=>by
        rw [N,N]
        congr 3 with x
        exact ⟨fun a=>⟨⟨a.1,fun e=>k ⟨x,⟨a.1,e⟩,a.2⟩⟩,a.2⟩,fun a=>⟨a.1.1,a.2⟩⟩
  refine ⟨(by rw [funext e];exact .tsum fun n=>measurable_one.indicator (im n):Measurable (N u f)).aemeasurable.congr E.symm,?_⟩
  rw [lintegral_congr_ae E]
  calc _=∑' n,∫⁻z in u∩t n,zb |(f' z).det|:=by
        simp only [e]
        rw [lintegral_tsum fun n=>(measurable_one.indicator (im n)).aemeasurable]
        refine tsum_congr fun n=>?_
        rw [lintegral_indicator_one (im n),lintegral_abs_det_fderiv_eq_addHaar_image _ (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)]
    _=∫⁻z in u,zb |D z|:=by
      rw [←lintegral_iUnion (fun n=>hu.inter (tm n)) fun a b c=>(td c).mono inter_subset_right inter_subset_right,←inter_iUnion,inter_eq_self_of_subset_left tu]
      exact setLIntegral_congr_fun hu fun z k=>by rw [o z k.1]
    _=_:=by
      rw [←lintegral_indicator hu,←lintegral_indicator hs]
      congr 1 with z
      by_cases a:z∈s <;> by_cases b:D z=0 <;> simp [u,indicator,a,b]
lemma dt (A:ℂ→L[ℝ] ℂ):A.det=(A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im:=by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix yY,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,yZ,y0]
lemma fj {q:ℂ[X]} {z:ℂ} (h:q.eval z∈zt) (k c:ℝ):∃A:ℂ→L[ℝ] ℂ,A.det=-((q.derivative.eval z/q.eval z)*zc (((c-(q.eval z).arg)/k:ℝ)*Complex.I)).im/k∧HasFDerivAt (fun z:ℂ=>(((c-(q.eval z).arg)/k:ℝ):ℂ)+(p ((c-(q.eval z).arg)/k) z:ℝ)*Complex.I) A z:=by
  have a:=((q.hasDerivAt z).clog h).hasFDerivAt.restrictScalars ℝ
  have b:=((yj.hasFDerivAt.comp z a).const_sub c).mul_const k⁻¹
  have e:=(yk.hasFDerivAt.comp z b)
  have g:=(((e.neg.mul_const Complex.I).cexp).mul (hasFDerivAt_id z))
  have g:=(yk.hasFDerivAt.comp z (yj.hasFDerivAt.comp z g)).mul_const Complex.I
  refine ⟨_,?_,(e.add g).congr_of_eventuallyEq (.of_forall fun w=>?_)⟩
  · rw [dt]
    simp
    obtain ⟨x,Y⟩:∃x,x=(c-(q.eval z).arg)/k:=⟨_,rfl⟩
    have h1:zc (-((c-(yl (q.eval z)).im)*(k:ℂ)⁻¹*Complex.I))=zc ((-x:ℝ)*Complex.I):=by rw [Y,ym];push_cast;ring_nf
    have h2:zc ((c-(q.eval z).arg)/k*Complex.I)=zc (x*Complex.I):=by rw [Y];push_cast;rfl
    rw [h1,h2]
    simp only [zJ,zx,zU,Real.sin_neg]
    ring
  · simp [p,ym,div_eq_mul_inv]
lemma cn {q:ℂ[X]} (n0:q.natDegree≠0):∀ᵐz:ℂ,q.eval z∈zt:=by
  have m:MeasurableSet {z|q.eval z∉zt}:=(zK.preimage q.continuous).measurableSet.compl
  have Z:volume (zt)ᶜ=0:=by
    have:=(yn.symm).measure_preimage (zK.measurableSet.compl.nullMeasurableSet)
    rw [←this]
    exact measure_mono_null (t:=polarCoord.sourceᶜ) (fun x h k=>h (by simpa [polarCoord,zt] using k)) (ae_eq_univ.1 polarCoord_source_ae_eq_univ)
  have:=(am m (f:=fun z=>q.eval z) (D:=fun z=>‖q.derivative.eval z‖^2) (q.derivative.continuous.norm.pow 2).measurable fun z _=>⟨_,?_,(q.hasDerivAt z).hasFDerivAt.restrictScalars ℝ⟩).2
  · rw [lintegral_congr_ae (g:=0) ((measure_eq_zero_iff_ae_notMem.1 Z).mono fun y k=>?_),lintegral_zero_fun,eq_comm,setLIntegral_eq_zero_iff m (by fun_prop)] at this
    · have f:=(measure_eq_zero_iff_ae_notMem.1 ((q.derivative.rootSet_finite ℂ).measure_zero volume))
      filter_upwards [this,f] with z a b
      by_contra h
      have:=a h
      simp only [y3,abs_nonpos_iff,sq_eq_zero_iff,norm_eq_zero] at this
      exact b ((mem_rootSet.2 ⟨fun e=>n0 (derivative_eq_zero.1 e),by simpa using this⟩))
    · rw [N,show {z|z∈{z|q.eval z∉zt}∧q.eval z=y}=∅ from eq_empty_of_forall_notMem fun x h=>k (h.2▸h.1)]
      simp
  · rw [dt,zC,zD];simp
lemma wi {f:ℤ→ ENNReal} {k:ℕ} (h:∀j,f (j+k)=f j) (J:ℤ):∑j∈Finset.Ico J (J+k),f j=∑i∈zg k,f i:=by
  have a:∀J:ℤ,∑j∈Finset.Ico J (J+k),f j=∑i∈zg k,f (J+i):=fun J=>by
    rw [Int.Ico_eq_finset_map,Finset.sum_map]
    simp
  have b:∀J:ℤ,∑i∈zg k,f (J+1+i)=∑i∈zg k,f (J+i):=fun J=>by
    cases k with
    | zero=>rfl
    | succ k=>
      rw [zL,zV,Nat.cast_zero,add_zero,←h J]
      push_cast
      simp only [add_assoc,add_comm (1:ℤ)]
  rw [a]
  induction J using Int.induction_on with
  | zero=>simp
  | succ i h=>rw [b,h]
  | pred i h=>rw [←h,←b (-i-1),sub_add_cancel]
lemma hi (x:ℝ) (w:ℂ):(zc (x*Complex.I)*w).im=‖w‖*zd (x+w.arg):=by
  nth_rw 1 [←zW w]
  rw [mul_left_comm,←zj,←add_mul,←zE,zM,zx]
def F (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=‖q.derivative.eval z/q.eval z‖*((∑j∈zg k,|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+j*za)/k)|)/k)
lemma af {q:ℂ[X]} (n0:q.natDegree≠0) {A:Set ℂ} (a:MeasurableSet A) {k:ℕ} (k0:0< k) (ψ:ℝ):AEMeasurable (fun θ=>∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h) (volume.restrict (Icc 0 za))∧∫⁻θ in Icc 0 za,∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h=∫⁻z in A,zb (F q k ψ z):=by
  have fs z:zb (F q k ψ z)=∑i∈zg k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [←zX fun i _=>by positivity,F,←zY,←zZ,mul_div_assoc]
  simp only [fs,←restrict_Ico_eq_restrict_Icc]
  have p0:=zi
  have K:(0:ℝ)< k:=by exact_mod_cast k0
  let t:ℤ→ℂ→ℝ:=fun j z=>(ψ+j*za-(q.eval z).arg)/k
  let Φ:ℤ→ℂ→ℂ:=fun j z=>(t j z:ℂ)+(p (t j z) z:ℝ)*Complex.I
  let V:=A∩{z|q.eval z∈zt}
  have mV:MeasurableSet V:=a.inter (zK.preimage q.continuous).measurableSet
  have mt:∀j,Measurable (t j):=fun j=>((measurable_const.sub (y4.comp q.continuous.measurable)).div_const _)
  let B:ℤ→ Set ℂ:=fun j=>V∩{z|t j z∈Ico 0 za}
  have mB:∀j,MeasurableSet (B j):=fun j=>mV.inter (mt j measurableSet_Ico)
  let D:ℤ→ℂ→ℝ:=fun j z=>-((q.derivative.eval z/q.eval z)*zc (t j z*Complex.I)).im/k
  have M:∀j,_:=fun j=>am (mB j) (f:=Φ j) (D:=D j) (by
    have:=mt j
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    fun_prop) fun z h=>fj h.1.2 k _
  have MF:AEMeasurable fun w=>∑' j,N (B j) (Φ j) w:=.tsum fun j=>(M j).1
  have e1:∫⁻w,∑' j,N (B j) (Φ j) w=∫⁻z in A,∑i∈zg k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [lintegral_tsum fun j=>(M j).1]
    simp only [(M _).2,←lintegral_indicator (mB _)]
    rw [←lintegral_tsum fun j=>(Measurable.indicator (by
      have:=mt j
      have:=q.continuous.measurable
      have:=q.derivative.continuous.measurable
      fun_prop) (mB j)).aemeasurable,←lintegral_indicator a]
    refine lintegral_congr_ae ((cn n0).mono fun z o=>?_)
    dsimp only
    by_cases h:z∈A
    swap
    · rw [indicator_of_notMem h]
      exact yo.2 fun j=>indicator_of_notMem (fun x=>h x.1.1) _
    rw [indicator_of_mem h]
    set J:=⌈((q.eval z).arg-ψ)/za⌉
    have b:∀j,z∈B j↔j∈Finset.Ico J (J+k):=fun j=>by
      rw [Finset.mem_Ico,Int.ceil_le,←sub_lt_iff_lt_add,Int.lt_ceil,div_le_iff₀ p0,lt_div_iff₀ p0]
      push_cast
      constructor
      · rintro ⟨-,x,y⟩
        rw [le_div_iff₀ K] at x
        rw [div_lt_iff₀ K] at y
        constructor <;> linarith
      · rintro ⟨x,y⟩
        refine ⟨⟨h,o⟩,?_,?_⟩
        · rw [le_div_iff₀ K];linarith
        · rw [div_lt_iff₀ K];linarith
    have w:=wi (k:=k) (f:=fun i=>zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k)) (J:=J) fun j=>by
      push_cast
      rw [show ∀x:ℝ,(x+(j+k)*za)/k=(x+j*za)/k+za from fun x=>by field_simp;ring,zN,abs_neg]
    simp only [Int.cast_natCast] at w
    rw [tsum_eq_sum (s:=Finset.Ico J (J+k)) fun j x=>indicator_of_notMem (fun y=>x ((b j).1 y)) _,←w]
    refine zm rfl fun j x=>?_
    rw [indicator_of_mem ((b j).2 x)]
    simp only [D]
    rw [mul_comm (_/_),hi,neg_div,abs_neg,abs_div,abs_mul,abs_norm,abs_of_pos K]
    congr 5
    simp only [t]
    field_simp;ring
  rw [←e1]
  have vp:=yn.symm
  have mf:AEMeasurable (fun x:ℝ×ℝ=>∑' j,N (B j) (Φ j) (zO.symm x)) (volume.prod volume):=MF.comp_quasiMeasurePreserving vp.quasiMeasurePreserving
  rw [←vp.lintegral_comp_emb zO.symm.measurableEmbedding,Measure.volume_eq_prod,lintegral_prod _ mf,←lintegral_indicator measurableSet_Ico,←aemeasurable_indicator_iff measurableSet_Ico]
  have ae:∀ᵐθ:ℝ,zd (k*θ-ψ)≠0:=((countable_range fun m:ℤ=>(m*za+ψ)/k).ae_notMem volume).mono fun θ h o=>h (by
    obtain ⟨m,h⟩:=zv.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩)
  suffices E:_=ᵐ[volume] _ from ⟨mf.lintegral_prod_right'.congr E.symm,lintegral_congr_ae E⟩
  refine ae.mono fun θ o=>?_
  by_cases h:θ∈Ico 0 za
  swap
  · rw [indicator_of_notMem h,eq_comm]
    refine (lintegral_congr fun x=>yo.2 fun j=>?_).trans lintegral_zero
    rw [N,show {z|z∈B j∧Φ j z=zO.symm (θ,x)}=∅ from eq_empty_of_forall_notMem fun z o=>h (by
      have:=congrArg y5 o.2
      simp [Φ] at this
      exact this▸o.1.2)]
    simp
  rw [indicator_of_mem h]
  refine lintegral_congr_ae ((((q.rootSet_finite ℂ).image (p θ)).countable.ae_notMem volume).mono fun h l=>?_)
  dsimp only
  have T:∀j z,Φ j z=zO.symm (θ,h)↔t j z=θ∧p θ z=h:=fun j z=>by
    rw [y6]
    simp only [Φ,y7]
    simp
    exact fun x=>by rw [x]
  have S:∀j z,t j z=θ↔k*θ-ψ+(q.eval z).arg=j*za:=fun j z=>by
    rw [div_eq_iff K.ne']
    constructor <;> intro <;> linarith
  simp only [N,T]
  rw [←eu fun i j ij=>disjoint_left.2 fun z x y=>ij (by
    have:=((S _ _).1 x.2.1).symm.trans ((S _ _).1 y.2.1)
    exact_mod_cast mul_right_cancel₀ p0.ne' this)]
  congr 2
  ext z
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,hi,mul_eq_zero,norm_eq_zero,zv]
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    have z0:q.eval z≠0:=fun o=>l ⟨z,(mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩),e⟩
    obtain ⟨m,y⟩:=y.resolve_left z0
    have y':=(S m z).2 y.symm
    refine ⟨m,⟨⟨x,yp.2 ⟨fun l=>o ?_,z0⟩⟩,by change t m z∈Ico 0 za;rwa [y']⟩,y',e⟩
    refine zv.2 ⟨m-1,?_⟩
    push_cast
    rw [l] at y
    linarith
  · rintro ⟨m,⟨x,-⟩,y,e⟩
    exact ⟨⟨x.1,.inr ⟨m,((S _ _).1 y).symm⟩⟩,e⟩
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤ r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (y8.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange y9 (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤ P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,xa]
  refine zm rfl fun i _=>?_
  rw [jc,←z2,xb]
lemma nk {G:ℂ[X]} {θ h:ℝ} {T:ℝ[X]} (e:T=J (taylor (h*Complex.I) (G.comp (C (zc (θ*Complex.I))*X)))) (T0:T≠0):N (W G) (p θ) h≤ T.roots.card:=by
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,yq,←mul_assoc,←zj]
      simp
    refine ⟨_,?_,E⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,e,je,taylor_eval,eval_comp,eval_mul,eval_C,eval_X,E,a]
  have:=((encard_le_encard k).trans (encard_image_le _ _)).trans_eq (encard_coe_eq_coe_finsetCard _)
  rw [N]
  exact_mod_cast z3.2 (this.trans (Nat.cast_le.2 T.roots.toFinset_card_le))
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤ G.natDegree:=by
  set F:=G.comp (C (zc (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zc (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (z4 _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  exact (nk rfl T0).trans (Nat.cast_le.2 (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d))))
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤ c/s) (d2:∀s>R,∀t>R,|d s-d t|≤ c*|1/s-1/t|):∃E:ℝ→ ENNReal,Measurable E∧∫⁻h,E h≤ zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤ N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  obtain ⟨M,M1,M2,M3⟩:∃M,R≤ M∧σ*(M-R)≤ c/M∧c≤σ*M^2:=by
    rcases le_total c (σ*R^2) with h|h
    · exact ⟨R,le_rfl,by simp;positivity,h⟩
    · have q:=yr (div_pos c0 s0).le
      have l:R≤√(c/σ):=ys ((le_div_iff₀' s0).2 h)
      have e:c=σ*√(c/σ)^2:=by rw [q];field_simp
      refine ⟨_,l,?_,e.le⟩
      rw [le_div_iff₀ (R0.trans_le l)]
      nlinarith [mul_pos s0 R0,R0.trans_le l,mul_pos (mul_pos s0 R0) (R0.trans_le l)]
  have M0:=R0.trans_le M1
  set τ:ℝ→ℝ:=fun s=>σ*s-c/s
  set g:ℝ→ℝ:=fun s=>σ*s+d s
  have dv {s t:ℝ} (a:0 < s) (h:s≤ t):|1/s-1/t|=1/s-1/t:=abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le a h))
  have w {s t:ℝ} (a:R< s) (h:s≤ t):|g s-g t|≤|τ s-τ t|:=by
    have:=abs_le.1 (d2 s a t (a.trans_le h))
    rw [dv (R0.trans a) h] at this
    have i:=mul_le_mul_of_nonneg_left h s0.le
    have j:τ s-τ t=σ*s-σ*t-c*(1/s-1/t):=by simp only [τ];ring
    have k:0≤ c*(1/s-1/t):=mul_nonneg c0.le (sub_nonneg.2 (one_div_le_one_div_of_le (R0.trans a) h))
    rw [j,abs_of_nonpos (a:=_-c*_) (by linarith),abs_le]
    constructor<;>simp only [g]<;>linarith [this.1,this.2]
  have τm:StrictMonoOn τ (Ioi R):=fun s a t b h=>by
    have:=one_div_lt_one_div_of_lt (R0.trans a) h
    have:=mul_lt_mul_of_pos_left this c0
    simp only [mul_one_div] at this
    simp only [τ]
    linarith [mul_lt_mul_of_pos_left h s0]
  have gm:StrictMonoOn g (Ioi M):=fun s a t b h=>by
    have s1:=M0.trans a
    have t1:=M0.trans b
    have:=(abs_le.1 (d2 s (M1.trans_lt a) t (M1.trans_lt b))).2
    rw [dv s1 h.le,show c*(1/s-1/t)=c/(s*t)*(t-s) by field_simp] at this
    have k:c/(s*t)<σ:=by
      rw [div_lt_iff₀ (by positivity)]
      refine M3.trans_lt (mul_lt_mul_of_pos_left ?_ s0)
      rw [sq]
      exact mul_lt_mul'' a b M0.le M0.le
    have:=mul_lt_mul_of_pos_right k (sub_pos.2 h)
    simp only [g]
    linarith
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘xc τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zP,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,z5,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((zf (σ*M) (c/M)).indicator (1:ℝ→ ENNReal)):=measurable_one.indicator zF.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(zf (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zF.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,z6]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,yt,xd,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤ c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zo (by positivity) (by linarith),←zo (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zy ?_
    simp only [τ]
    rw [mul_div_assoc]
    linarith
  have qi:h∈Q σ R↔σ*R< h:=mul_lt_mul_iff_right₀ s0
  have b {s} (a:M< s):|d s|≤ c/M:=(d1 s (M1.trans_lt a)).trans (div_le_div_of_nonneg_left c0.le M0 a.le)
  constructor
  · have:N (Ioi R) g h≤ N (Ioi M) g h+N (Icc (τ R) (τ M)) L h:=by
      have u:{s|s∈Ioi R∧g s=h}⊆{s|s∈Ioi M∧g s=h}∪{s|s∈Ioc R M∧g s=h}:=fun s a=>(lt_or_ge M s).imp (⟨·,a.2⟩) (⟨⟨a.1,·⟩,a.2⟩)
      have v:{s|s∈Ioc R M∧g s=h}.encard≤{s|s∈Icc (τ R) (τ M)∧L s=h}.encard:=by
        refine encard_le_encard_of_injOn (f:=τ) (fun s a=>⟨⟨?_,?_⟩,?_⟩) (τm.injOn.mono fun s a=>a.1.1)
        · have:=div_le_div_of_nonneg_left c0.le R0 a.1.1.le
          have:=mul_le_mul_of_nonneg_left a.1.1.le s0.le
          simp only [τ]
          linarith
        · have:=div_le_div_of_nonneg_left c0.le (R0.trans a.1.1) a.1.2
          have:=mul_le_mul_of_nonneg_left a.1.2 s0.le
          simp only [τ]
          linarith
        · rw [←le ⟨s,a.1.1,rfl⟩,zP,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=z3.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [yv] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast z3.2 this
    refine o.trans ?_
    by_cases q:σ*R< h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M< s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=zf (σ*M) (c/M)) (by
        rw [z7,z5,abs_le]
        constructor<;>linarith),Pi.one_apply,add_right_comm]
      exact le_add_self
  · by_cases q:h∈Q σ R
    swap
    · simp [q]
    rw [indicator_of_mem q,Pi.one_apply]
    replace q:=qi.1 q
    beta_reduce
    rcases le_or_gt h (σ*M) with a|a
    · rw [indicator_of_mem (s:=Ioc (σ*R) (σ*M)) ⟨q,a⟩,Pi.one_apply]
      exact (le_add_self.trans le_self_add).trans le_add_self
    rcases le_or_gt h (σ*M+c/M) with a'|a'
    · rw [indicator_of_mem (s:=zf (σ*M) (c/M)) (by
        rw [z7,z5,abs_le]
        constructor<;>linarith [div_pos c0 M0]),Pi.one_apply]
      exact ((le_self_add).trans le_self_add).trans le_add_self
    have x1:M<(h-c/M)/σ:=by rw [lt_div_iff₀' s0];linarith
    have x2:(h-c/M)/σ≤(h+c/M)/σ:=by gcongr;linarith [div_pos c0 M0]
    have co:ContinuousOn g (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=by
      have:ContinuousOn (L∘τ) (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=l.continuous.comp_continuousOn (by
        refine .sub (by fun_prop) (.div continuousOn_const continuousOn_id fun x a=>?_)
        exact ((M0.trans x1).trans_le a.1).ne')
      refine this.congr fun s a=>?_
      have:=(M1.trans_lt x1).trans_le a.1
      rw [zP,←le ⟨s,this,rfl⟩,zP,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤ c/s) (d2:∀s>R,∀t>R,|d s-d t|≤ c*|1/s-1/t|):∃E:ℝ→ ENNReal,Measurable E∧∫⁻h,E h≤ zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤ N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  rcases s0.lt_or_gt with s0|s0
  · obtain ⟨E,m,i,k⟩:=r0 (d:=fun s=>-d s) c0 R0 (neg_pos.2 s0) (by simpa using d1) fun s a t b=>by
      rw [neg_sub_neg,abs_sub_comm]
      exact d2 s a t b
    refine ⟨fun h=>E (-h),m.comp measurable_neg,(lintegral_neg_eq_self E).trans_le i,fun h=>?_⟩
    have:=k (-h)
    rwa [show N (Ioi R) (fun s=>-σ*s+-d s) (-h)=N (Ioi R) (fun s=>σ*s+d s) h by
      simp only [N,neg_mul,←neg_add,neg_inj],show (Q (-σ) R).indicator (1:ℝ→ ENNReal) (-h)=(Q σ R).indicator 1 h by
      simp [Q,indicator]
      congr] at this
  · exact r0 c0 R0 s0 d1 d2
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zu 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,xf]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (zK.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((xg ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,xh _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zu 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤ K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤ K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤ r∧1/ρ< r∧2*K≤ r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zu 0 ρ:=by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ ‹_› (by rw [←one_div];linarith)
  have a {z:ℂ} (h:r≤‖z‖):‖e z⁻¹‖≤ K/‖z‖∧K/‖z‖≤1/2:=by
    have:=l.dist_le_mul _ (m h) 0 (by simpa)
    rw [e0,dist_zero_right,dist_zero_right,norm_inv] at this
    refine ⟨this,(div_le_iff₀ (r0.trans_le h)).2 (by linarith)⟩
  have b {z w:ℂ} (h:r≤‖z‖) (i:r≤‖w‖):‖e z⁻¹-e w⁻¹‖≤ K/(‖z‖*‖w‖)*‖z-w‖∧K/(‖z‖*‖w‖)≤1/2:=by
    have h0:=r0.trans_le h
    have i0:=r0.trans_le i
    have:=l.dist_le_mul _ (m h) _ (m i)
    rw [dist_eq_norm,dist_eq_norm,inv_sub_inv (norm_pos_iff.1 h0) (norm_pos_iff.1 i0),norm_div,norm_mul,norm_sub_rev w] at this
    refine ⟨this.trans_eq (by ring),(div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  refine ⟨r,r0,fun z h=>?_,fun z w h i=>?_,fun w h=>?_⟩
  · have:=a h
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨(a h).1,?_,?_⟩<;>linarith
  · have q:=b h i
    refine ⟨q.1,?_⟩
    have:=norm_sub_le (z+e z⁻¹-(w+e w⁻¹)) (e z⁻¹-e w⁻¹)
    rw [show z+e z⁻¹-(w+e w⁻¹)-(e z⁻¹-e w⁻¹)=z-w by ring] at this
    nlinarith [norm_nonneg (z-w)]
  · have o {z} (h:z∈zf w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [z7.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (zf w 1) (1/2):=fun z a y c=>by
      have q:=b (o a) (o c)
      simp only [ContinuousLinearMap.id_apply]
      rw [show z+e z⁻¹-(y+e y⁻¹)-(z-y)=e z⁻¹-e y⁻¹ by ring]
      refine q.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using q.2
    have:=this.surjOn_closedBall_of_nonlinearRightInverse (ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse zero_le_one le_rfl
    obtain ⟨z,c,k⟩:=this (show w∈_ by
      have:=a (o (Metric.mem_closedBall_self zero_le_one))
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
      norm_num
      linarith)
    exact ⟨z,o c,k⟩
def ph (β:ℝ) (n k:ℕ):ℝ:=(za*k-β)/n
lemma pe (θ s a:ℝ):p θ (s*zc (a*Complex.I))=s*zd (a-θ):=by
  rw [p,mul_left_comm,←zj,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zM,zx]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(xi _).trans_eq (by rw [norm_mul,←xj,zp,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,xk]
lemma ex (a:ℝ) (n:ℕ):zc (a*Complex.I)^n=zc ((n*a:ℝ)*Complex.I):=by
  rw [←zA]
  push_cast
  ring_nf
def P (σ R:ℝ):Set ℝ:={h|0<σ*h∧σ*h≤σ*(σ*R)}
lemma vP {σ:ℝ} (s:σ≠0) (R:ℝ):MeasurableSet (P σ R)∧volume (P σ R)=zb (|σ| *R):=by
  rcases s.lt_or_gt with s|s
  · rw [show P σ R=Ico (σ*R) 0 by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_left_of_neg s]
      exact ⟨fun a=>⟨a.2,(neg_iff_neg_of_mul_pos a.1).1 s⟩,fun a=>⟨mul_pos_of_neg_of_neg s a.2,a.1⟩⟩,Real.volume_Ico,abs_of_neg s,zero_sub,neg_mul]
    exact ⟨measurableSet_Ico,rfl⟩
  · rw [show P σ R=Ioc 0 (σ*R) by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],z6,abs_of_pos s,sub_zero]
    exact ⟨measurableSet_Ioc,rfl⟩
lemma nQ {σ:ℕ→ℝ} {h R:ℝ} {n:ℕ} (h0:h≠0) (s:∀k,σ k≠0) (t:∀k,σ (n+k)=-σ k) (R0:0 < R):∑k∈zg (n+n),(Q (σ k) R).indicator (1:ℝ→ ENNReal) h+∑k∈zg (n+n),(P (σ k) R).indicator (1:ℝ→ ENNReal) h=n:=by
  have e k:(Q (σ k) R).indicator (1:ℝ→ ENNReal) h+(P (σ k) R).indicator (1:ℝ→ ENNReal) h={h|0<σ k*h}.indicator 1 h:=by
    have:0<σ k*(σ k*R):=by
      rw [←mul_assoc]
      exact mul_pos (mul_self_pos.2 (s k)) R0
    refine (congrFun (indicator_union_of_disjoint (disjoint_left.2 fun x a b=>b.2.not_gt a) _) h).symm.trans ?_
    congr 1
    ext x
    exact ⟨fun a=>a.elim this.trans And.left,fun a=>(lt_or_ge (σ k*(σ k*R)) (σ k*x)).imp_right (⟨a,·⟩)⟩
  rw [←z8,zm rfl fun k _=>e k,Finset.sum_range_add,←z8,zm rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zc (a*Complex.I)=zc (b*Complex.I)↔∃m:ℤ,a=b+m*(2*za):=by
  rw [xl]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*za*Complex.I)=((b+m*(2*za):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yw]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖< r→‖G.eval z‖≤ R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈zg (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zc (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=za*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R< s) (k:ℕ):‖(s:ℂ)*zc (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zp,mul_one,yx (R0.trans a).le]
  have gw {z} (h:r≤‖z‖):=g z (norm_pos_iff.1 (r0.trans_le h))
  have u:{z|z∈(W G)∧p θ z=h}={z|z∈S G (R^n)∧p θ z=h}∪⋃k:Fin (n+n),(fun s:ℝ=>Z (s*zc (ph β n k*Complex.I))) '' {s|s∈Ioi R∧p θ (Z (s*zc (ph β n k*Complex.I)))=h}:=by
    ext z
    simp only [mem_union,mem_iUnion,mem_image,mem_ofPred_eq,S]
    constructor
    · rintro ⟨a,q⟩
      refine (le_or_gt ‖G.eval z‖ (R^n)).imp (fun c=>⟨⟨a,c⟩,q⟩) fun c=>?_
      have zz:r≤‖z‖:=not_lt.1 fun d=>c.not_ge (l z d)
      rw [gw zz] at a c
      set w:=z+e z⁻¹
      rw [b,norm_mul,zp,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=zW w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zj,←add_mul,←zE,←z2,zM,zx,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zv] at a
      obtain ⟨m,hm⟩:=a
      have M0:(0:ℤ)<(n+n:ℕ):=by omega
      have m1:=Int.emod_nonneg m M0.ne'
      have m2:=Int.emod_lt_of_pos m M0
      have m3:=Int.emod_add_mul_ediv m (n+n:ℕ)
      lift m%(n+n:ℕ) to ℕ using m1 with k
      have:zc (ph β n k*Complex.I)=zc (w.arg*Complex.I):=(ei' _ _).2 ⟨-(m/(n+n:ℕ)),by
        rw [ph]
        generalize m/(n+n:ℕ)=j at *
        rw [←m3] at hm
        push_cast at hm ⊢
        field_simp
        linarith⟩
      have t:=zr w c
      have:Z (‖w‖*zc (ph β n k*Complex.I))=z:=by
        rw [this,o]
        have:=i _ _ t.1 zz
        rw [t.2,sub_self,norm_zero,mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact ⟨⟨k,by omega⟩,_,⟨c,by rwa [this]⟩,this⟩
    · rintro (a|⟨k,s,⟨a,q⟩,rfl⟩)
      · exact ⟨a.1.1,a.2⟩
      · refine ⟨?_,q⟩
        have t:=zr _ (a.trans_eq (nn a k).symm)
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zj,←add_mul,←zE,add_sub_cancel,←z2,zM,zx,mul_comm za,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R< s) (c:R< t) (j k:Fin (n+n)) (o:Z (s*zc (ph β n j*Complex.I))=Z (t*zc (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (xm.2 (R0.trans a).ne') o)
    have:(j:ℝ)=k+m*(n+n):=mul_left_cancel₀ yy (by
      rw [ph,ph] at v
      field_simp at v
      linarith)
    norm_cast at this
    refine ⟨rfl,Fin.ext ?_⟩
    have:=congrArg (·%((n+n:ℕ):ℤ)) this
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,yv,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zm rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zp,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zc (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im=zd (β+G.natDegree*θ):=by
  rw [b,ex,←zj,←add_mul,←zE,zx]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:zd (β+n*θ)≠0) (k):zd (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zv.1 h
  refine zv.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀β θ:ℝ,∀G:ℂ[X],G=C (zc (β*Complex.I))*q→ zd (β+q.natDegree*θ)≠0→
  (∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)≤∑k∈zg (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)+zb (c/R)∧∑k∈zg (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)≤(∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)+zb (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(q.natDegree+q.natDegree)*(5*(8*K+1)),by positivity,fun R hR β θ G hG H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤ R∧2*r≤ R∧B≤ R:=by simpa using hR
  have R0:=one_pos.trans_le R1
  have E:zc (β*Complex.I)≠0:=z4 _
  have d:G.natDegree=q.natDegree:=by rw [hG,natDegree_C_mul E]
  have b:G.leadingCoeff=zc (β*Complex.I):=by rw [hG,leadingCoeff_mul,leadingCoeff_C,b,mul_one]
  have g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=fun z h=>by rw [b,d,hG,eval_mul,eval_C,g z h,Monic.leadingCoeff ‹_›,one_mul]
  have hB:∀z∈zf 0 r,‖G.eval z‖≤ B:=fun z h=>by
    rw [hG,eval_mul,eval_C,norm_mul,zp,one_mul]
    exact hB z h
  rw [←d] at n0 H ⊢
  have:∀w:ℂ,∃z,R<‖w‖→ r≤‖z‖∧z+e z⁻¹=w:=fun w=>by
    by_cases o:R<‖w‖
    · obtain ⟨z,h⟩:=w3 w (R2.trans o.le)
      exact ⟨z,fun _=>h⟩
    · exact ⟨0,fun h=>(o h).elim⟩
  choose Z zr using this
  have T:=nT n0 b r0 g (fun z w a c=>(w2 z w a c).2) R0 (fun z h=>(hB z (by simpa using h.le)).trans (R3.trans (le_self_pow₀ R1 n0))) zr θ
  set n:=G.natDegree
  set Y:ℕ→ℝ→ℂ:=fun k s=>s*zc (ph β n k*Complex.I)
  have nn {s:ℝ} (a:s>R) (k:ℕ):R<‖Y k s‖∧‖Y k s‖=s:=by
    have:‖Y k s‖=s:=by rw [norm_mul,zp,mul_one,yx (R0.trans a).le]
    exact ⟨by rwa [this],this⟩
  have σ0:=se n0 H
  have dd {k s} (a:s>R):p θ (Z (Y k s))-zd (ph β n k-θ)*s=-p θ (e (Z (Y k s))⁻¹)∧r≤‖Z (Y k s)‖∧s≤2*‖Z (Y k s)‖:=by
    obtain ⟨o,q⟩:=zr _ (nn a k).1
    have:=(w1 _ o).2.2
    rw [q,(nn a k).2] at this
    refine ⟨?_,o,this⟩
    rw [mul_comm,←pe,←neg_sub,←ps,neg_inj]
    congr 1
    linear_combination -q
  have r k:=r1 (c:=8*K+1) (d:=fun s=>p θ (Z (Y k s))-zd (ph β n k-θ)*s) (by positivity) R0 (σ0 k) (fun s a=>by
    obtain ⟨u,v,w⟩:=dd (k:=k) a
    have s0:=R0.trans a
    rw [u,abs_neg]
    refine (pn _ _).trans ((w1 _ v).1.trans ?_)
    rw [div_le_div_iff₀ (r0.trans_le v) s0]
    nlinarith [K.2,r0.trans_le v]) fun s a t a'=>by
      obtain ⟨u,v,w⟩:=dd (k:=k) a
      obtain ⟨u',v',w'⟩:=dd (k:=k) a'
      have s0:=R0.trans a
      have t0:=R0.trans a'
      rw [u,u',neg_sub_neg,abs_sub_comm,←ps]
      have o:=w2 _ _ v v'
      have q:=o.2
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zp,mul_one,←xn,zl,z9] at q
      refine (pn _ _).trans (o.1.trans ?_)
      rw [show 1/s-1/t=(t-s)/(s*t) by field_simp,abs_div,abs_of_pos (mul_pos s0 t0),abs_sub_comm t]
      have i:s*t≤4*(‖Z (Y k s)‖*‖Z (Y k t)‖):=(mul_le_mul w w' t0.le (by positivity)).trans_eq (by ring)
      have:K/(‖Z (Y k s)‖*‖Z (Y k t)‖)≤4*K/(s*t):=by
        rw [div_le_div_iff₀ (mul_pos (r0.trans_le v) (r0.trans_le v')) (mul_pos s0 t0)]
        nlinarith [K.2]
      refine (mul_le_mul this q (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right (mul_pos s0 t0)]
      nlinarith [K.2,abs_nonneg (s-t)]
  simp only [add_sub_cancel] at r
  choose E Em Ei Eh using r
  have σm k:Measurable ((P (zd (ph β n k-θ)) R).indicator (1:ℝ→ ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈zg (n+n),E k h≤ zb ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (yz _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,←yA,←zw (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈zg (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h=∑k∈zg (n+n),zb (|zd (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zm rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈zg (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈zg (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h+∑k∈zg (n+n),E k h∧∑k∈zg (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈zg (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zN,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤ n)
    have t1:=zI fun k (_:k∈zg (n+n))=>(Eh k h).1
    have t2:=zI fun k (_:k∈zg (n+n))=>(Eh k h).2
    rw [z8] at t1 t2
    have fn:=xo n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (xp (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (xq (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
      refine (add_le_add_right (add_le_add_right t1 _) _).trans_eq (by ring)
  have ae:∀ᵐh:ℝ,h≠0:=by simp [ae_iff]
  rw [←ip,←lintegral_add_right _ Mν]
  constructor
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).1)
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).2)
lemma nx (G:ℂ[X]) (θ h:ℝ):N (W G) (p θ) h=({x:ℝ|(G.eval (zc (θ*Complex.I)*(x+h*Complex.I))).im=0}.encard:ENat):=by
  have i:Function.Injective fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I):=fun x y e=>by
    simpa using mul_left_cancel₀ (z4 _) e
  rw [N,←i.encard_image]
  congr 2
  ext z
  constructor
  · rintro ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,yq,←mul_assoc,←zj]
      simp
    exact ⟨_,by rwa [mem_ofPred_eq,E],E⟩
  · rintro ⟨x,a,rfl⟩
    refine ⟨a,?_⟩
    rw [p,←mul_assoc,←zj]
    simp
lemma sa {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀T≥R0,zf 0 T⊆{z|‖q.eval z‖≤(T+c/T)^q.natDegree}∧{z|‖q.eval z‖≤(T-c/T)^q.natDegree}⊆zf 0 T∧T/2≤ T-c/T:=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,-,-⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  have K0:=K.2
  refine ⟨max (2*(2*K+1)) (max 1 (max r B)),by simp,2*K+1,by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2,T3,T4⟩:2*(2*K+1)≤ T∧1≤ T∧r≤ T∧B≤ T:=by simpa using hT
  have T0:=one_pos.trans_le T2
  have c0:0<(2*K+1)/T:=by positivity
  have k {z:ℂ} (h:r≤‖z‖):‖q.eval z‖=‖z+e z⁻¹‖^q.natDegree∧‖z+e z⁻¹‖≤‖z‖+K/‖z‖∧‖z‖≤‖z+e z⁻¹‖+K/‖z‖:=by
    have:=(w1 z h).1
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨?_,by linarith,by linarith⟩
    rw [g z (norm_pos_iff.1 (r0.trans_le h)),b.leadingCoeff,one_mul,norm_pow]
  have h2:T/2≤ T-(2*K+1)/T:=by
    have:(2*K+1)/T≤ T/2:=by
      rw [div_le_div_iff₀ T0 two_pos]
      nlinarith
    linarith
  refine ⟨fun z h=>?_,fun z h=>?_,h2⟩
  · rw [mem_closedBall_zero_iff] at h
    rcases le_or_gt r ‖z‖ with a|a
    · obtain ⟨u,v,-⟩:=k a
      rw [mem_ofPred_eq,u]
      refine pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 fun o=>?_) _
      have z0:=r0.trans_le a
      have:=(w1 z a).2.2
      have:K/‖z‖≤(2*K+1)/T:=by
        rw [div_le_div_iff₀ z0 T0]
        nlinarith
      linarith
    · have:=hB z (by simpa using a.le)
      exact this.trans (T4.trans ((le_self_pow₀ T2 n0).trans (pow_le_pow_left₀ T0.le (by linarith) _)))
  · rw [mem_closedBall_zero_iff]
    refine not_lt.1 fun a=>?_
    obtain ⟨u,-,v⟩:=k (T3.trans a.le)
    rw [mem_ofPred_eq,u] at h
    have h:=le_of_pow_le_pow_left₀ n0 (by linarith) h
    have:K/‖z‖≤(2*K+1)/T:=by gcongr;linarith
    linarith
def Y (q:ℂ[X]) (k:ℕ) (ψ:ℝ):ENNReal:=∫⁻θ in Icc 0 za,∫⁻h,(q.natDegree-N {z|((C (zc ((k*θ-ψ:ℝ)*Complex.I))*q).eval z).im=0} (p θ) h)
lemma hs {n:ℕ} (n0:n≠0) (k:ℕ) (ψ:ℝ) {R:ℝ} (R0:0≤ R):∫⁻θ in Icc 0 za,∑i∈zg (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=by
  have p0:=zi
  have N0:(n:ℝ)≠0:=by exact_mod_cast n0
  let H:ℝ→ℝ:=fun x=>∑i∈zg (n+n),|zd (x/n+i*(za/n))|
  have hc:Continuous H:=by fun_prop
  have hp:Function.Periodic H za:=fun x=>by
    have:=(zL (fun i:ℕ=>|zd (x/n+i*(za/n))|) (n+n)).symm.trans (zV _ _)
    rw [show x/n+(n+n:ℕ)*(za/n)=x/n+2*za by push_cast;field_simp;ring,Real.sin_add_two_pi,Nat.cast_zero,zero_mul,add_zero] at this
    refine Eq.trans (zm rfl fun i _=>?_) (add_right_cancel this).symm
    push_cast
    congr 2
    ring
  have h1:∫x in 0..Real.pi,H x=4*n:=by
    have a (i:ℕ):∫x in 0..Real.pi,|zd (x/n+i*(za/n))|=n*∫x in i*(za/n)..(i+1:ℕ)*(za/n),|zd x|:=by
      rw [intervalIntegral.integral_comp_div_add (fun x=>|zd x|) N0,smul_eq_mul]
      push_cast
      congr 2<;>ring
    have b:∫x in 0..Real.pi,|zd x|=2:=by
      rw [intervalIntegral.integral_congr (g:=zd) fun x h=>abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (by rwa [uIcc_of_le p0.le] at h)),integral_sin]
      norm_num
    have c:Function.Periodic (fun x=>|zd x|) za:=fun x=>by simp [zN]
    have i (a b:ℝ):IntervalIntegrable (fun x=>|zd x|) volume a b:=(by fun_prop:Continuous fun x=>|zd x|).intervalIntegrable _ _
    simp only [H]
    rw [intervalIntegral.integral_finsetSum fun i _=>(by fun_prop:Continuous _).intervalIntegrable _ _,zm rfl fun i _=>a i,←zZ,intervalIntegral.sum_integral_adjacent_intervals (a:=fun i:ℕ=>i*(za/n)) fun _ _=>i _ _]
    have:=c.intervalIntegral_add_zsmul_eq 2 0 i
    rw [zero_add (za),b] at this
    rw [Nat.cast_zero,zero_mul,show (n+n:ℕ)*(za/n)=0+(2:ℤ)•za by push_cast;field_simp;simp;ring,this]
    simp
    ring
  have K0:(k+n:ℝ)≠0:=by positivity
  have h2:∫θ in 0..Real.pi,H (ψ-(k+n)*θ)=4*n:=by
    rw [intervalIntegral.integral_comp_sub_mul H K0,mul_zero,sub_zero]
    have:=hp.intervalIntegral_add_zsmul_eq (k+n:ℕ) (ψ-(k+n)*za) fun a b=>hc.intervalIntegrable a b
    rw [hp.intervalIntegral_add_eq _ 0,zero_add,h1,show ψ-(k+n)*za+((k+n:ℕ):ℤ)•za=ψ by simp] at this
    rw [this]
    simp
    field_simp
  rw [←h2,intervalIntegral.integral_of_le p0.le,←integral_Icc_eq_integral_Ioc,←integral_mul_const,ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun θ=>?_
    rw [zQ,zX fun i _=>by positivity]
    refine zm rfl fun i _=>?_
    congr 4
    rw [ph]
    field_simp
    ring
  · exact (by fun_prop:Continuous _).integrableOn_Icc
  · exact .of_forall fun θ=>mul_nonneg (Finset.sum_nonneg fun i _=>abs_nonneg _) R0
lemma ke {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0< k) (ψ:ℝ):∃R0>0,∃c>0,∀T≥R0,Y q k ψ+∫⁻z in zf 0 T,zb (F q k ψ z)≤ zb (4*q.natDegree*T)+zb (c/T)∧zb (4*q.natDegree*T)≤ Y q k ψ+(∫⁻z in zf 0 T,zb (F q k ψ z))+zb (c/T):=by
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b c1
  obtain ⟨R1,r1,d,d0,g⟩:=sa n0 b c1
  set n:=q.natDegree
  have ae:∀ᵐθ∂volume.restrict (Icc 0 za),zd (k*θ-ψ+n*θ)≠0:=by
    have:(k+n:ℝ)≠0:=by positivity
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*za+ψ)/(k+n)).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zv.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have Q {R:ℝ} (hR:R≥R0):Y q k ψ+∫⁻z in {z|‖q.eval z‖≤ R^n},zb (F q k ψ z)≤ zb (4*n*R)+zb (c*za/R)∧zb (4*n*R)≤ Y q k ψ+(∫⁻z in {z|‖q.eval z‖≤ R^n},zb (F q k ψ z))+zb (c*za/R):=by
    have p0:=r0.trans_le hR
    obtain ⟨m,s⟩:=af n0 (isClosed_le q.continuous.norm continuous_const:IsClosed {z|‖q.eval z‖≤ R^n}).measurableSet k0 ψ
    have e θ:{z|‖q.eval z‖≤ R^n}∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}=S (C (zc ((k*θ-ψ:ℝ)*Complex.I))*q) (R^n):=by
      ext z
      simp only [S,mem_inter_iff,mem_ofPred_eq,eval_mul,eval_C,norm_mul,zp,one_mul,and_comm]
    simp only [e] at m s
    have K:∫⁻_ in Icc 0 za,zb (c/R)=zb (c*za/R):=by
      rw [setLIntegral_const,yt,sub_zero,←zw (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 za,∑i∈zg (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=hs n0 k ψ p0.le
    rw [Y,←s,←j,←K,←lintegral_add_right' _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).2)⟩
  refine ⟨max R1 (2*R0),by simp [r1],4*n*d+2*(c*za),by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2⟩:R1≤ T∧2*R0≤ T:=by simpa using hT
  have T0:=r1.trans_le T1
  obtain ⟨g1,g2,g3⟩:=g T T1
  have d1:=div_pos d0 T0
  have p0:=zi
  have w {R:ℝ} (h:T/2≤ R):c*za/R≤2*(c*za)/T:=by
    rw [div_le_div_iff₀ (by linarith) T0]
    nlinarith [mul_pos c0 p0]
  constructor
  · refine (add_le_add_right (lintegral_mono_set g1) _).trans ((Q (R:=T+d/T) (by linarith)).1.trans ?_)
    rw [←zo (by positivity) (by positivity),←zo (by positivity) (by positivity)]
    refine zy ?_
    have:=w (R:=T+d/T) (by linarith)
    rw [add_div,mul_div_assoc _ d]
    linarith
  · have:=(Q (R:=T-d/T) (by linarith)).2
    calc _≤ zb (4*n*(T-d/T))+zb (4*n*(d/T)):=by
          rw [←zo (mul_nonneg (by positivity) (by linarith)) (by positivity)]
          exact zy (by linarith)
      _≤_:=add_le_add_left this _
      _≤ Y q k ψ+(∫⁻z in zf 0 T,zb (F q k ψ z))+zb (2*(c*za)/T)+zb (4*n*(d/T)):=add_le_add_left (add_le_add (add_le_add_right (lintegral_mono_set g2) _) (zy (w g3))) _
      _=_:=by
          rw [add_assoc,←zo (by positivity) (by positivity)]
          ring_nf
theorem kt {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0< k) (ψ:ℝ):Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in zf 0 T,F q k ψ z) atTop (nhds (2⁻¹*Y q k ψ).toReal):=by
  obtain ⟨R0,r0,c,c0,h⟩:=ke n0 b c1 k0 ψ
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with T hT
  have T0:=r0.trans_le hT
  have k:=h T hT
  obtain ⟨u,v⟩:=ya.1 (ne_top_of_le_ne_top (by finiteness) k.1)
  have F0 z:0≤ F q ‹_› ψ z:=by rw [F];positivity
  have M:Measurable (F q ‹_› ψ):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold F
    fun_prop
  rw [yb,integral_eq_lintegral_of_nonneg_ae (.of_forall F0) M.aestronglyMeasurable]
  rw [←zB u,←zB v,←zo (by positivity) (by positivity),←zo (by positivity) (by positivity),←zo (by positivity) (by positivity),yc (by positivity),yc (by positivity)] at k
  have:=div_pos c0 T0
  rw [norm_norm,z9,abs_le]
  simp only [ye,xr]
  constructor<;>linarith
lemma yd (q:ℂ[X]) (k:ℕ) (ψ:ℝ):Y q k ψ=∫⁻θ in Icc 0 za,∫⁻h:ℝ,(q.natDegree-({x:ℝ|(zc (-(((ψ-k*θ:ℝ):ℂ)*Complex.I))*q.eval (zc ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard:ENNReal)):=by
  have e θ:((k*θ-ψ:ℝ):ℂ)*Complex.I=-(((ψ-k*θ:ℝ):ℂ)*Complex.I):=by push_cast;ring
  simp only [Y,nx]
  simp only [eval_mul,eval_C,e]
end J
def S (k:ℕ) (v:ℝ):ℝ:=(∑j∈zg k,|zd ((v+j*za)/k)|)/k
lemma sp {k:ℕ} (k0:0< k):Function.Periodic (S k) za:=fun x=>by
  have K:(k:ℝ)≠0:=by positivity
  have:=(zL (fun i:ℕ=>|zd ((x+i*za)/k)|) k).symm.trans (zV _ _)
  rw [show (x+k*za)/k=(x+(0:ℕ)*za)/k+za by field_simp;simp,zN,abs_neg] at this
  rw [S,S]
  congr 1
  refine Eq.trans (zm rfl fun i _=>?_) (add_right_cancel this).symm
  push_cast
  ring_nf
lemma s0 {k:ℕ} (k0:0< k):0< zd (za/(2*k)):=by
  have:(1:ℝ)≤ k:=by exact_mod_cast k0
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self zi (by linarith))
lemma sf {k:ℕ} (k0:0< k) {v:ℝ} (h:v∈Icc 0 za):S k v=zq ((v-za/2)/k)/(k*zd (za/(2*k))):=by
  have K:(0:ℝ)< k:=by exact_mod_cast k0
  have s:=s0 k0
  have t:∀n≤ k,∑j∈zg n,|zd ((v+j*za)/k)| *(2*zd (za/(2*k)))=zq ((v-za/2)/k)-zq ((v-za/2)/k+n*(za/k)):=fun n hn=>by
    induction n with
    | zero=>simp
    | succ n i=>
      have N:(n:ℝ)+1≤ k:=by exact_mod_cast hn
      rw [zL,i (by omega),abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by have:=h.1;positivity) ((div_le_iff₀ K).2 (by nlinarith [h.2,zi]))),show (v-za/2)/k+n*(za/k)=(v+n*za)/k-za/(2*k) by field_simp;ring,show (v-za/2)/k+(n+1:ℕ)*(za/k)=(v+n*za)/k+za/(2*k) by push_cast;field_simp;ring,Real.cos_sub,Real.cos_add]
      ring
  have:=t k le_rfl
  rw [←zQ,mul_div_cancel₀ _ K.ne',Real.cos_add_pi] at this
  rw [S,div_eq_div_iff K.ne' (by positivity)]
  linear_combination (k:ℝ)*this/2
lemma sc (k:ℕ):Continuous (S k):=by unfold S;fun_prop
lemma su {k:ℕ} (k0:0< k) (v:ℝ):S k v≤1/(k*zd (za/(2*k))):=by
  obtain ⟨u,h,e⟩:=(sp k0).exists_mem_Ico₀ zi v
  have:=s0 k0
  rw [e,sf k0 ⟨h.1,h.2.le⟩]
  gcongr
  exact Real.cos_le_one _
lemma od (k:ℕ) (n e:ℤ) (he:e=1∨e=-1):(e-2*n*k:ℂ)≠0:=fun h=>by
  have:e-2*n*k=0:=by exact_mod_cast h
  obtain ⟨j,o⟩:∃j,j=n*k:=⟨_,rfl⟩
  rw [mul_assoc,←o] at this
  omega
lemma si {k:ℕ} (k0:0< k) (n:ℤ):∫v in (0:ℝ)..Real.pi,zc (-(2*n*v*Complex.I))*S k v=2/(1-4*k^2*n^2):=by
  have K:(k:ℂ)≠0:=by exact_mod_cast k0.ne'
  have s:=(s0 k0).ne'
  set x:=za/(2*k)
  have xe:(za:ℂ)=x*(2*k):=by simp only [x];push_cast;field_simp
  have w1:=od k n 1 (by simp)
  have w2:=od k n (-1) (by simp)
  push_cast at w1 w2
  have a1:((1/k-2*n)*Complex.I:ℂ)≠0:=mul_ne_zero (by field_simp;simpa [mul_comm,mul_assoc,mul_left_comm,k0.ne'] using w1) Complex.I_ne_zero
  have a2:((-1/k-2*n)*Complex.I:ℂ)≠0:=mul_ne_zero (by field_simp;simpa [mul_comm,mul_assoc,mul_left_comm,k0.ne'] using w2) Complex.I_ne_zero
  have:∀v∈uIcc 0 za,zc (-(2*n*v*Complex.I))*S k v=(zc ((1/k-2*n)*Complex.I*v)*zc (-x*Complex.I)+zc ((-1/k-2*n)*Complex.I*v)*zc (x*Complex.I))/(2*(k*zd x)):=fun v h=>by
    rw [uIcc_of_le zi.le] at h
    rw [sf k0 h,xs,yB,xt,←zj,←zj,mul_div_assoc',mul_div_assoc',mul_add,←zj,←zj,div_div,xu]
    refine congrArg₂ (·/·) (congrArg₂ (·+·) (congrArg _ ?_) (congrArg _ ?_)) rfl <;> push_cast <;> rw [xe] <;> field_simp <;> ring
  rw [intervalIntegral.integral_congr this,intervalIntegral.integral_div,intervalIntegral.integral_add ((by fun_prop:Continuous _).intervalIntegrable _ _) ((by fun_prop:Continuous _).intervalIntegrable _ _),intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_exp_mul_complex a1,integral_exp_mul_complex a2]
  have q:zc (-(n*(2*za*Complex.I)))=1:=by rw [yC,xv,inv_one]
  have q1:zc ((1/k-2*n)*Complex.I*za)=zc (-(n*(2*za*Complex.I)))*zc (x*Complex.I)^2:=by
    rw [←zA,←zj]
    congr 1
    rw [xe];push_cast;field_simp;ring
  have q2:zc ((-1/k-2*n)*Complex.I*za)=zc (-(n*(2*za*Complex.I)))*zc (-x*Complex.I)^2:=by
    rw [←zA,←zj]
    congr 1
    rw [xe];push_cast;field_simp;ring
  have r:zc (-x*Complex.I)*zc (x*Complex.I)=1:=by rw [←zj];simp
  have S:(zd x:ℂ)≠0:=by exact_mod_cast s
  rw [q1,q2,q,one_mul,one_mul]
  have s2:zc (x*Complex.I)-zc (-x*Complex.I)=2*zd x*Complex.I:=by
    rw [yD,xw]
    linear_combination (zc (x*Complex.I)-zc (-x*Complex.I))*Complex.I_sq
  generalize zc (x*Complex.I)=E at *
  generalize zc (-x*Complex.I)=E' at *
  simp only [xx,mul_zero,xy]
  have:(E^2-1)/((1/k-2*n)*Complex.I)*E'+(E'^2-1)/((-1/k-2*n)*Complex.I)*E=(E-E')*(1/((1/k-2*n)*Complex.I)-1/((-1/k-2*n)*Complex.I)):=by
    linear_combination (E/((1/k-2*n)*Complex.I)+E'/((-1/k-2*n)*Complex.I))*r
  rw [this,s2]
  obtain ⟨A,hA⟩:∃A:ℂ,A=1-2*n*k:=⟨_,rfl⟩
  rw [←hA] at w1
  rw [show (-1-2*n*k:ℂ)=A-2 by rw [hA];ring] at w2
  rw [show (1/k-2*n:ℂ)=A/k by rw [hA];field_simp,show (-1/k-2*n:ℂ)=(A-2)/k by rw [hA];field_simp;ring,show (1-4*k^2*n^2:ℂ)=-(A*(A-2)) by rw [hA];ring]
  field_simp
  ring
lemma sF {k:ℕ} (k0:0< k) (v:ℝ):HasSum (fun n:ℕ=>4/(za*(4*k^2*(n+1)^2-1))*zq (2*(n+1)*v)) (2/za-S k v):=by
  have:Fact (0< za):=⟨zi⟩
  let f:C(AddCircle za,ℂ):=⟨((sp k0).comp xz).lift,continuous_coinduced_dom.2 (xA.comp (sc k))⟩
  have c n:fourierCoeff f n=((2/(za*(1-4*k^2*n^2)):ℝ):ℂ):=by
    rw [fourierCoeff_eq_intervalIntegral f n 0,zero_add,intervalIntegral.integral_congr (g:=fun v:ℝ=>zc (-(2*n*v*Complex.I))*S k v) fun x _=>?_,si k0]
    · push_cast
      rw [xB]
      push_cast
      field_simp
    · dsimp only
      rw [fourier_coe_apply,smul_eq_mul]
      congr 2
      push_cast
      field_simp
  have z:Summable (fourierCoeff f):=by
    refine .of_norm_bounded (g:=fun n:ℤ=>(n^2:ℝ)⁻¹+if n=0 then 1 else 0) ((show Summable fun n:ℤ=>(n^2:ℝ)⁻¹ by simpa using Real.summable_one_div_int_pow.2 one_lt_two).add (hasSum_ite_eq 0 1).summable) fun n=>?_
    rw [c,zl,z9,abs_div,abs_two,abs_mul,abs_of_pos zi]
    have p:=Real.two_le_pi
    split_ifs with h
    · subst h
      simp
      exact (div_le_one₀ zi).2 p
    · have n1:(1:ℝ)≤ n^2:=by exact_mod_cast Int.one_le_abs (pow_ne_zero 2 h)|>.trans_eq (abs_of_nonneg (sq_nonneg n))
      have k1:(1:ℝ)≤ k^2:=by exact_mod_cast Nat.one_le_pow _ _ k0
      have:(n^2:ℝ)≤|1-4*k^2*(n:ℝ)^2|:=by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        nlinarith
      have a:(0:ℝ)< n^2:=by linarith
      rw [add_zero,inv_eq_one_div,div_le_div_iff₀ (mul_pos zi (a.trans_le this)) a]
      nlinarith
  have:=(has_pointwise_sum_fourier_series_of_summable z (v:AddCircle za)).nat_add_neg
  have:=(hasSum_nat_add_iff' 1).2 (xC this)
  have a:∀X,∀Y:ℕ→ℝ,X=2/za-S k v→(∀n,Y n=4/(za*(4*k^2*(n+1)^2-1))*zq (2*(n+1)*v))→ HasSum Y X→ HasSum (fun n:ℕ=>4/(za*(4*k^2*(n+1)^2-1))*zq (2*(n+1)*v)) (2/za-S k v):=fun X Y h i j=>by rwa [h,funext i] at j
  refine a _ _ ?_ (fun n=>?_) this.neg
  · simp [c]
    exact xD _
  · have p:=yy
    simp only [c,fourier_coe_apply,smul_eq_mul]
    rw [show 2*(za:ℂ)*Complex.I*((n+1:ℕ):ℤ)*v/za=(2*(n+1)*v:ℝ)*Complex.I by push_cast;field_simp,show 2*(za:ℂ)*Complex.I*(-((n+1:ℕ):ℤ):ℤ)*v/za=(-(2*(n+1)*v):ℝ)*Complex.I by push_cast;field_simp,xE,yf,yf,zJ,zJ,zU]
    push_cast
    rw [neg_sq,show (1:ℝ)-4*k^2*(n+1)^2=-(4*k^2*(n+1)^2-1) by ring,mul_neg,div_neg]
    ring
lemma s1 {k:ℕ} (k0:0< k):S k 0=zq (za/(2*k))/(k*zd (za/(2*k))):=by
  rw [sf k0 ⟨le_rfl,zi.le⟩,←zU]
  ring_nf
lemma pr {z:ℂ} (h:‖z‖≤1) {d:ℝ} (d0:0≤ d) (d1:d<1):‖1-z‖^2≤2*Real.exp (-((1-d)^2/(1+d^2)^2)*z.re)*‖1-d*z‖^2:=by
  have a:‖1-z‖^2=1-2*z.re+‖z‖^2:=by
    simp only [zC,zD];simp;ring
  have b:‖1-d*z‖^2=1-2*d*z.re+d^2*‖z‖^2:=by
    simp only [zC,zD];simp;ring
  have e:=Real.add_one_le_exp (-((1-d)^2/(1+d^2)^2)*z.re)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e zero_le_two) (sq_nonneg _))
  have w:0≤‖1-d*z‖^2:=sq_nonneg _
  rw [b] at w
  rw [a,b]
  have c:=abs_le.1 ((yE z).trans h)
  have s:‖z‖^2≤1:=by nlinarith [norm_nonneg z]
  generalize ‖z‖^2=t at *
  generalize z.re=x at *
  have D:0<1+d^2-2*d*x:=by nlinarith [mul_nonneg d0 (sub_nonneg.2 c.2)]
  have k1:(1-2*x+t)*(1+d^2-2*d*x)≤(2-2*x)*(1-2*d*x+d^2*t):=by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 d1.le) (by nlinarith [mul_nonneg d0 (sub_nonneg.2 c.2)]:0≤1+d-2*d*x)) (sub_nonneg.2 s)]
  have k2:1-x≤(-((1-d)^2/(1+d^2)^2)*x+1)*(1+d^2-2*d*x):=by
    have:(-((1-d)^2/(1+d^2)^2)*x+1)*(1+d^2-2*d*x)-(1-x)=d^2*((1+d^2-2*d*x)/(1+d^2))+2*d*(1-d)^2*x^2/(1+d^2)^2:=by
      field_simp
      ring
    have:0≤ d^2*((1+d^2-2*d*x)/(1+d^2))+2*d*(1-d)^2*x^2/(1+d^2)^2:=by positivity
    linarith
  refine le_of_mul_le_mul_right (k1.trans ?_) D
  nlinarith [mul_le_mul_of_nonneg_right k2 w]
def A {m:ℕ} (ξ:Fin m→ℂ) (t:ℂ):ℂ:=(∑j,(1-ξ j*t)⁻¹)/m
def P {m:ℕ} (ξ:Fin m→ℂ) (t:ℂ):ℂ:=∏j,(1-ξ j*t)
section
variable {m:ℕ} {ξ:Fin m→ℂ}
lemma pp (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {u:ℂ} (hu:‖u‖≤1) {d:ℝ} (d0:0≤ d) (d1:d<1):‖P ξ u‖^2≤2^m*‖P ξ (d*u)‖^2:=by
  simp only [P,norm_prod,←Finset.prod_pow]
  have:=Finset.prod_le_prod (s:=Finset.univ) (fun j _=>sq_nonneg ‖1-ξ j*u‖) fun j _=>pr (z:=ξ j*u) (by rw [norm_mul];exact mul_le_one₀ (h j) (norm_nonneg _) hu) d0 d1
  refine this.trans_eq ?_
  rw [yg,yg,←Real.exp_sum,←zZ,←yF,←zQ,o]
  simp only [mul_left_comm (d:ℂ)]
  simp
lemma ah (m0:0< m) (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):1/2≤(A ξ t).re:=by
  have k j:1/2≤((1-ξ j*t)⁻¹).re:=by
    have:‖ξ j*t‖<1:=by rw [norm_mul];nlinarith [h j,norm_nonneg t,norm_nonneg (ξ j)]
    generalize ξ j*t=z at *
    have a:0< xF (1-z):=xG.2 (sub_ne_zero.2 fun e=>by simp [←e] at this)
    have b:‖z‖^2<1:=by nlinarith [norm_nonneg z]
    rw [xH,div_le_div_iff₀ two_pos a]
    rw [zC] at b
    simp only [zD] at *
    simp at *
    nlinarith
  have M:(0:ℝ)< m:=by exact_mod_cast m0
  rw [A,xI,yF,le_div_iff₀ M]
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ fun j _=>k j)
  simp
  linarith
lemma ac (o:∑j,ξ j=0) {b:ℝ} (b0:0≤ b) (b1:b<1) {t:ℂ} (h:∀j,‖ξ j*t‖≤ b):‖A ξ t‖≤1/(1-b^2):=by
  have c:0<1-b^2:=by nlinarith
  have k j:‖(1-ξ j*t)⁻¹-ξ j*t/(1-b^2:ℝ)‖≤1/(1-b^2):=by
    have:=h j
    generalize ξ j*t=z at *
    have n0:1-z≠0:=sub_ne_zero.2 fun e=>by simp [←e] at this;linarith
    rw [show (1-z)⁻¹-z/(1-b^2:ℝ)=((1-b^2:ℝ)-z*(1-z))/((1-z)*(1-b^2:ℝ)) by
      have:((1-b^2:ℝ):ℂ)≠0:=by exact_mod_cast c.ne'
      field_simp,norm_div,norm_mul,zl,zk c.le,div_le_div_iff₀ (mul_pos (norm_pos_iff.2 n0) c) c,one_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_) c.le
    have:‖z‖^2≤1-(1-b^2):=by rw [sub_sub_cancel];gcongr
    generalize 1-b^2=B at *
    simp only [zC,zD] at this ⊢
    simp at this ⊢
    nlinarith [mul_nonneg (sq_nonneg z.im) c.le,mul_nonneg (sub_nonneg.2 this) (by nlinarith [sq_nonneg (1-z.re),sq_nonneg z.im]:0≤1-2*z.re+B+(z.re*z.re+z.im*z.im))]
  rcases m.eq_zero_or_pos with e|m0
  · subst e
    simp [A,c.le]
  have M:(0:ℝ)< m:=by exact_mod_cast m0
  have e:A ξ t=(∑j,((1-ξ j*t)⁻¹-ξ j*t/(1-b^2:ℝ)))/m:=by
    rw [Finset.sum_sub_distrib,←zY,←zQ,o]
    simp [A]
  rw [e,norm_div,zG,div_le_iff₀ M]
  refine (norm_sum_le_of_le _ fun j _=>k j).trans_eq ?_
  simp
  ring
end
section
variable {m:ℕ} {ξ:Fin m→ℂ}
lemma an (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1) (j):1-ξ j*t≠0:=sub_ne_zero.2 fun e=>by
  have:=congrArg norm e
  rw [norm_one,norm_mul] at this
  nlinarith [h j,norm_nonneg t,norm_nonneg (ξ j)]
lemma ad (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):DifferentiableAt ℂ (A ξ) t:=.div_const (.fun_sum fun j _=>(by fun_prop:DifferentiableAt ℂ (fun t=>1-ξ j*t) t).fun_inv (an h ht j)) _
lemma pd:Differentiable ℂ (P ξ):=fun t=>.fun_finsetProd fun j _=>by fun_prop
lemma p0 (h:∀j,‖ξ j‖≤1) {t:ℂ} (ht:‖t‖<1):P ξ t≠0:=Finset.prod_ne_zero_iff.2 fun j _=>an h ht j
lemma aj (t:ℂ):star (A ξ t)=A (star ξ) (star t):=by simp [A]
lemma pj (t:ℂ):star (P ξ t)=P (star ξ) (star t):=by simp [P]
def K (ξ:Fin m→ℂ) (k n:ℕ) (r:ℝ) (w:ℂ):ℂ:=(w^(2*(m+k)*n))⁻¹*(A ξ (r*w)⁻¹^((n*k+1/2:ℝ):ℂ)*A (star ξ) (w/r)^((1/2-n*k:ℝ):ℂ)*(P (star ξ) (w/r)/P ξ (r*w)⁻¹)^n)
lemma kb (m0:0< m) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c r B:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*r) (hB:1/(1-(1/(c*r^2))^2)≤ B) (B2:B≤2) {w:ℂ} (hw:‖w‖=c*r):‖K ξ k n r w‖≤((2*B)^k*√2^m/(c*r)^(2*(m+k)))^n:=by
  have r1:1< r:=by nlinarith
  have r0:=one_pos.trans r1
  have q1:‖w/r‖=c:=by rw [norm_div,hw,zl,zk r0.le];field_simp
  have q2:‖((r:ℂ)*w)⁻¹‖=1/(c*r^2):=by rw [norm_inv,norm_mul,hw,zl,zk r0.le];field_simp
  have d1:1/(c*r^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have a1:=ac o (by positivity) d1 (t:=((r:ℂ)*w)⁻¹) fun j=>by
    rw [norm_mul,q2]
    exact mul_le_of_le_one_left (by positivity) (h j)
  have a2:=(ah m0 hs (q1.trans_lt c1)).trans (yG _)
  have a3:=(ah m0 h (q2.trans_lt d1)).trans (yG _)
  have p2:=norm_pos_iff.2 (p0 h (q2.trans_lt d1))
  have p1:‖P (star ξ) (w/r)‖≤√2^m*‖P ξ (r*w)⁻¹‖:=by
    have e:((r:ℂ)*w)⁻¹=(1/(c*r)^2:ℝ)*star (w/r):=by
      rw [xJ,xK,norm_mul,hw,zl,zk r0.le]
      simp
      field_simp
    have:=pp o h (u:=star (w/r)) (by rw [norm_star,q1];exact c1.le) (d:=1/(c*r)^2) (by positivity) (by rw [div_lt_one (by positivity)];nlinarith)
    rw [←e,←norm_star,pj,star_star] at this
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans_eq ?_)
    rw [mul_pow,←pow_mul,mul_comm m,pow_mul,yr zero_le_two]
  have nk:(1:ℝ)≤ n*k:=by exact_mod_cast Nat.mul_pos n0 k0
  have B0:0< B:=by linarith [a3.trans a1]
  have u:‖A ξ (r*w)⁻¹‖^(n*k+1/2:ℝ)*‖A (star ξ) (w/r)‖^(1/2-n*k:ℝ)≤((2*B)^k)^n:=calc
    _≤ B^(n*k+1/2:ℝ)*(1/2)^(1/2-n*k:ℝ):=mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (a1.trans hB) (by positivity)) (Real.rpow_le_rpow_of_nonpos (by norm_num) a2 (by linarith)) (by positivity) (by positivity)
    _=B^(n*k:ℝ)*B^(1/2:ℝ)*(2^(n*k:ℝ)/2^(1/2:ℝ)):=by
      rw [Real.rpow_add B0,←Real.rpow_sub two_pos,one_div,Real.inv_rpow zero_le_two,←Real.rpow_neg zero_le_two,neg_sub]
    _≤ B^(n*k:ℝ)*2^(1/2:ℝ)*(2^(n*k:ℝ)/2^(1/2:ℝ)):=by gcongr
    _=_:=by
      field_simp
      rw [←Real.mul_rpow B0.le zero_le_two]
      norm_cast
      rw [pow_mul',mul_comm B]
  rw [K,norm_mul,norm_mul,norm_mul,yH,yH,norm_inv,norm_pow,norm_pow,norm_div,hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul u (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p2).2 p1) n) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow _ (√2^m),pow_mul _ _ n]
  ring
lemma ka (m0:0< m) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c r B:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*r) (hB:1/(1-(1/(c*r^2))^2)≤ B) (B2:B≤2):‖zh (K ξ k n r) 0 1‖≤((2*B)^k*√2^m/(c*r)^(2*(m+k)))^n:=by
  have r1:1< r:=by nlinarith
  have r0:=one_pos.trans r1
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have e:zh (K ξ k n r) 0 1=zh (K ξ k n r) 0 (c*r):=by
    rw [yI one_ne_zero,yI (by positivity)]
    congr 1
    have D:∀w∈zf (0:ℂ) (c*r)\zu 0 1,DifferentiableAt ℂ (K ξ k n r) w:=fun w hw=>by
      have h1:‖w‖≤ c*r:=by simpa using hw.1
      have h2:1≤‖w‖:=by simpa using hw.2
      have w0:w≠0:=norm_pos_iff.1 (one_pos.trans_le h2)
      have rc:(r:ℂ)≠0:=by exact_mod_cast r0.ne'
      have q1:‖w/r‖<1:=by
        rw [norm_div,zl,zk r0.le,div_lt_one r0]
        nlinarith
      have q2:‖((r:ℂ)*w)⁻¹‖<1:=by
        rw [norm_inv,norm_mul,zl,zk r0.le]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have i1:DifferentiableAt ℂ (fun w:ℂ=>((r:ℂ)*w)⁻¹) w:=.fun_inv (by fun_prop) (mul_ne_zero rc w0)
      have i2:DifferentiableAt ℂ (fun w:ℂ=>w/r) w:=by fun_prop
      have j1:DifferentiableAt ℂ (fun w:ℂ=>A ξ (r*w)⁻¹) w:=DifferentiableAt.comp (g:=A ξ) (f:=fun w:ℂ=>(r*w)⁻¹) w (ad h q2) i1
      have j2:DifferentiableAt ℂ (fun w:ℂ=>A (star ξ) (w/r)) w:=DifferentiableAt.comp (g:=A (star ξ)) (f:=fun w:ℂ=>w/r) w (ad hs q1) i2
      have j3:DifferentiableAt ℂ (fun w:ℂ=>P ξ (r*w)⁻¹) w:=pd.differentiableAt.comp w i1
      have j4:DifferentiableAt ℂ (fun w:ℂ=>P (star ξ) (w/r)) w:=pd.differentiableAt.comp w i2
      refine .mul (.fun_inv (by fun_prop) (pow_ne_zero _ w0)) (.mul (.mul (.cpow_const j1 (.inl ?_)) (.cpow_const j2 (.inl ?_))) (.fun_pow (.fun_div j4 j3 (p0 h q2)) _))
      · exact one_half_pos.trans_le (ah m0 h q2)
      · exact one_half_pos.trans_le (ah m0 hs q1)
    exact (xL one_pos hr.le countable_empty (fun w hw=>(D w hw).continuousAt.continuousWithinAt) fun w hw=>D w ⟨yJ hw.1.1,fun a=>hw.1.2 (yJ a)⟩).symm
  rw [e,zh,norm_smul]
  have:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*za) (f:=fun θ=>K ξ k n r (circleMap 0 (c*r) θ)) fun θ _=>kb m0 o h n0 k0 c0 c1 hr hB B2 (w:=circleMap 0 (c*r) θ) (by simp [abs_of_pos c0,abs_of_pos r0])
  have p:=zi
  rw [sub_zero,abs_of_pos (by positivity)] at this
  rw [norm_inv,zk (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith
lemma ea {x:ℂ} (h:x≠0):zc ((2*x.arg:ℝ)*Complex.I)=x/star x:=by
  have t:=zW x
  have s:star x=‖x‖*zc (-(x.arg*Complex.I)):=calc
    _=star (‖x‖*zc (x.arg*Complex.I)):=by rw [t]
    _=_:=by
      rw [star_mul',zR,zH,←yK]
      simp
  rw [eq_div_iff (star_ne_zero.2 h),s,mul_left_comm,←zj,show ((2*x.arg:ℝ):ℂ)*Complex.I+-(x.arg*Complex.I)=x.arg*Complex.I by push_cast;ring]
  exact t
lemma ee {a:ℂ} (h:a∈zt) (N:ℕ):a^((N+1/2:ℝ):ℂ)*(star a)^((1/2-N:ℝ):ℂ)=‖a‖*(a/star a)^N:=by
  have h0:=yL h
  rw [←ea h0,yM h0,yM (star_ne_zero.2 h0),←zj,←zA,zR,xM _ (yp.1 h).1]
  have:yl a=(Real.log ‖a‖:ℝ)+a.arg*Complex.I:=rfl
  rw [this,map_add,map_mul,xN,zH,zH]
  nth_rw 3 [←Real.exp_log (norm_pos_iff.2 h0)]
  rw [xO,←zj]
  congr 1
  push_cast
  ring
lemma km (m0:0< m) (h:∀j,‖ξ j‖≤1) {k n:ℕ} {r:ℝ} (r1:1< r) {w:ℂ} (hw:‖w‖=1) {z Q q:ℂ} (hz:z=r*w) (hQ:Q=m/z*A ξ z⁻¹) (hq:q=z^m*P ξ z⁻¹):‖Q‖*zc ((2*n*(k*Q.arg-q.arg):ℝ)*Complex.I)=m/r*K ξ k n r w:=by
  have r0:=one_pos.trans r1
  have rc:(r:ℂ)≠0:=by exact_mod_cast r0.ne'
  have mc:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
  have w0:w≠0:=norm_pos_iff.1 (by simp [hw])
  have ws:star w=w⁻¹:=(xP hw).symm
  have zn:‖z⁻¹‖<1:=by
    rw [hz,norm_inv,norm_mul,hw,zl,zk r0.le,mul_one]
    exact inv_lt_one_of_one_lt₀ r1
  have zs:star z⁻¹=w/r:=by
    rw [hz,star_inv₀,star_mul',ws,zR,zH]
    field_simp
  have aS:A ξ z⁻¹∈zt:=.inl (one_half_pos.trans_le (ah m0 h zn))
  have a0:=yL aS
  have p0:=p0 h zn
  have z0:z≠0:=by rw [hz];exact mul_ne_zero rc w0
  have Q0:Q≠0:=by rw [hQ];exact mul_ne_zero (div_ne_zero mc z0) a0
  have q0:q≠0:=by rw [hq];exact mul_ne_zero (pow_ne_zero _ z0) p0
  have e1:zc ((2*n*(k*Q.arg-q.arg):ℝ)*Complex.I)=((Q/star Q)^k/(q/star q))^n:=by
    rw [←ea Q0,←ea q0,←zA,←xQ,←zA]
    congr 1
    push_cast
    ring
  have e2:=ee aS (n*k)
  rw [aj,zs] at e2
  push_cast at e2
  rw [e1,K,←hz]
  push_cast
  rw [e2,←zs,←aj,←pj]
  have:‖Q‖=m/r*‖A ξ z⁻¹‖:=by
    rw [hQ,norm_mul,norm_div,hz,norm_mul,hw,zl,zk r0.le,mul_one,zG]
  have X:(Q/star Q)^k/(q/star q)=(w^(2*(m+k)))⁻¹*((A ξ z⁻¹/star (A ξ z⁻¹))^k*(star (P ξ z⁻¹)/P ξ z⁻¹)):=by
    rw [hQ,hq]
    simp only [star_mul',star_div₀,star_pow,star_natCast]
    have:=star_ne_zero.2 a0
    have:=star_ne_zero.2 p0
    have t:star z=r*w⁻¹:=by rw [hz,star_mul',ws,zR,zH]
    generalize A ξ z⁻¹=a at *
    generalize P ξ z⁻¹=b at *
    generalize star a=a' at *
    generalize star b=b' at *
    rw [t,hz]
    simp only [div_pow,mul_pow,inv_pow]
    field_simp
    ring
  rw [this,X,mul_pow,mul_pow,inv_pow,←pow_mul,←pow_mul,mul_comm k n]
  push_cast
  ring
end
lemma ca (f:ℂ→ℂ) (r:ℝ):∫θ in Ioo (-za) za,f (circleMap 0 r θ)=(2*za)•zh f 0 r:=by
  have p:=zi
  have:=((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq 0 (-za)
  rw [show -za+2*za=za by ring,zero_add] at this
  rw [zh,smul_inv_smul₀ (by positivity)]
  refine .trans ?_ this.symm
  rw [intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  rfl
lemma po {f:ℂ→ℂ} (m:Measurable f) {a T C:ℝ} (a0:0< a) (aT:a≤ T) (b:∀z,a<‖z‖→‖f z‖≤ C):IntegrableOn f {z|a<‖z‖∧‖z‖≤ T}∧IntervalIntegrable (fun r:ℝ=>(2*za*r)•zh f 0 r) volume a T∧∫z in {z|a<‖z‖∧‖z‖≤ T},f z=∫r in a..T,(2*za*r)•zh f 0 r:=by
  have p:=zi
  have o:MeasurableSet {z:ℂ|a<‖z‖∧‖z‖≤ T}:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have C0:0≤ C:=(norm_nonneg _).trans (b (2*a:ℝ) (by rw [zl,zk (by positivity)];linarith))
  have e (x:ℝ×ℝ):yN.symm x=circleMap 0 x.1 x.2:=by rw [xR,circleMap_zero,xS,yB,yD]
  have M:Measurable fun x:ℝ×ℝ=>circleMap 0 x.1 x.2:=by unfold circleMap;fun_prop
  have I:IntegrableOn (fun x:ℝ×ℝ=>x.1•f (circleMap 0 x.1 x.2)) (Ioc a T ×ˢ Ioo (-za) za) (volume.prod volume):=by
    refine Measure.integrableOn_of_bounded (M:=T*C) (by rw [Measure.prod_prod];simp [xT]) (measurable_fst.smul (m.comp M)).aestronglyMeasurable ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioo)).2 (.of_forall fun x h=>?_))
    have r0:=a0.trans h.1.1
    rw [norm_smul,zk r0.le]
    exact mul_le_mul h.1.2 (b _ (by simpa [abs_of_pos r0] using h.1.1)) (norm_nonneg _) (r0.le.trans h.1.2)
  have q (r:ℝ):∫θ in Ioo (-za) za,r•f (circleMap 0 r θ)=(2*za*r)•zh f 0 r:=by
    rw [integral_smul,ca,smul_smul,mul_comm r]
  refine ⟨?_,?_,?_⟩
  · refine Measure.integrableOn_of_bounded (M:=C) ((measure_mono (t:=zf 0 T) fun z h=>by simpa using h.2).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne m.aestronglyMeasurable ((ae_restrict_iff' o).2 (.of_forall fun z h=>b z h.1))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le aT]
    rw [IntegrableOn,←Measure.prod_restrict] at I
    have:=I.integral_prod_left
    simp only [q] at this
    exact this
  · rw [←integral_indicator o,←xU,intervalIntegral.integral_of_le aT]
    simp only [←q]
    rw [←setIntegral_prod _ I,←integral_indicator polarCoord.open_target.measurableSet,←integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1 with x
    simp only [indicator,e,polarCoord_target,mem_prod,mem_Ioi,mem_ofPred_eq,norm_circleMap_zero,mem_Ioc]
    by_cases h:0< x.1
    · rw [abs_of_pos h]
      by_cases h1:x.2∈Ioo (-za) za <;> by_cases h2:a< x.1∧x.1≤ T <;> simp [h,h1,h2]
    · have:¬a< x.1:=by linarith
      simp [h,this]
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma qf (mo:q.Monic) (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (z0:z≠0):q.eval z=z^m*P ξ z⁻¹:=by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic mo,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,zS,P]
  rw [show z^m=∏_j:Fin m,z by simp,←yg]
  refine Finset.prod_congr rfl fun j _=>?_
  field_simp
lemma lq (h:(List.ofFn ξ:Multiset ℂ)=q.roots) (m0:0< m) {z:ℂ} (z0:z≠0) (hz:q.eval z≠0):q.derivative.eval z/q.eval z=m/z*A ξ z⁻¹:=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,zS]
  have:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
  rw [A,div_mul_div_comm,mul_comm z,mul_div_mul_left _ _ this,zY]
  refine zm rfl fun j _=>?_
  rw [one_div,div_eq_mul_inv,←mul_inv]
  congr 1
  field_simp
end
lemma i0 {T:ℝ} (T0:0< T):∫⁻z in zf (0:ℂ) T,zb ‖z‖⁻¹=zb (2*za*T):=by
  rw [←lintegral_indicator zF.measurableSet,←xV]
  have e:∀p∈polarCoord.target,zb p.1•(zf (0:ℂ) T).indicator (fun z=>zb ‖z‖⁻¹) (yN.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0< p.1:=h.1
    by_cases a:p.1≤ T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),xW,abs_of_pos p1,smul_eq_mul,←zw p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,z6,Real.volume_Ioo,←zw (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0< T):∫⁻z in zf 0 T,zb ‖z-ξ‖⁻¹≤ zb (2*za*T):=by
  set A:=zf (0:ℂ) T
  set B:=zf ξ T
  have a:MeasurableSet A:=zF.measurableSet
  have b:MeasurableSet B:=zF.measurableSet
  have v:volume (A\B)=volume (B\A):=measure_sdiff_symm a.nullMeasurableSet b.nullMeasurableSet (by simp [A,B]) (measure_inter_lt_top_of_left_ne_top (isCompact_closedBall _ _).measure_lt_top.ne).ne
  calc _=(∫⁻z in A∩B,zb ‖z-ξ‖⁻¹)+∫⁻z in A\B,zb ‖z-ξ‖⁻¹:=(lintegral_inter_add_sdiff _ A b).symm
    _≤(∫⁻z in B∩A,zb ‖z-ξ‖⁻¹)+∫⁻z in B\A,zb ‖z-ξ‖⁻¹:=by
      rw [inter_comm]
      gcongr 1
      refine (setLIntegral_mono' (g:=fun _=>zb T⁻¹) (a.diff b) fun z h=>?_).trans ?_
      · have:T<‖z-ξ‖:=by simpa [B,dist_eq_norm] using h.2
        gcongr
      · rw [setLIntegral_const,v,←setLIntegral_const]
        refine lintegral_mono_ae ((ae_restrict_iff' (b.diff a)).2 (((countable_singleton ξ).ae_notMem _).mono fun z k h=>?_))
        have:‖z-ξ‖≤ T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,zb ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,zS]
def L (q:ℂ[X]) (z:ℂ):ℂ:=q.derivative.eval z/q.eval z
def M (q:ℂ[X]) (k n:ℕ) (z:ℂ):ℂ:=‖L q z‖*zc ((2*n*(k*(L q z).arg-(q.eval z).arg):ℝ)*Complex.I)
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma cm (r:ℝ) (θ:ℝ):circleMap 0 r θ=r*circleMap 0 1 θ:=by simp [circleMap]
lemma ze (m0:0< m) (h:∀j,‖ξ j‖≤1) {z:ℂ} (hz:1<‖z‖):P ξ z⁻¹≠0∧z≠0:=⟨p0 h (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hz),norm_pos_iff.1 (one_pos.trans hz)⟩
lemma Lq (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (h:∀j,‖ξ j‖≤1) {z:ℂ} (hz:1<‖z‖):L q z=m/z*A ξ z⁻¹:=lq R m0 (ze m0 h hz).2 (by rw [qf mo R (ze m0 h hz).2];exact mul_ne_zero (pow_ne_zero _ (ze m0 h hz).2) (ze m0 h hz).1)
lemma Mm (k n):Measurable (M q k n):=by
  have:=q.continuous.measurable
  have:=q.derivative.continuous.measurable
  unfold M L
  fun_prop
lemma Mb (k n z):‖M q k n z‖=‖L q z‖:=by rw [M,norm_mul,zp,mul_one,zl,norm_norm]
lemma Lb (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a:ℝ} (a1:1< a) {z:ℂ} (hz:a<‖z‖):‖L q z‖≤ m*(1/(1-(1/a)^2)):=by
  have a0:=one_pos.trans a1
  have z1:=a1.trans hz
  rw [Lq m0 mo R h z1,norm_mul,norm_div,zG]
  refine mul_le_mul (div_le_self (by positivity) z1.le) (ac o (by positivity) (by rwa [div_lt_one a0]) fun j=>?_) (norm_nonneg _) (by positivity)
  rw [norm_mul,norm_inv,←one_div]
  exact (mul_le_of_le_one_left (by positivity) (h j)).trans (one_div_le_one_div_of_le a0 hz.le)
lemma lo (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a T:ℝ} (a1:1< a) (aT:a≤ T):2*za*m*(T-a)≤∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖:=by
  have p:=zi
  have a0:=one_pos.trans a1
  have L0:Measurable (L q):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold L
    fun_prop
  obtain ⟨-,i,e⟩:=po (f:=fun z=>(‖L q z‖:ℂ)) (by fun_prop) a0 aT fun z hz=>by
    rw [zl,norm_norm]
    exact Lb m0 mo R o h a1 hz
  have s:(fun r:ℝ=>(2*za*r)•zh (fun z=>(‖L q z‖:ℂ)) 0 r)=fun r=>((2*za*r*zh (fun z=>‖L q z‖) 0 r:ℝ):ℂ):=by
    ext r
    rw [zh,zh,intervalIntegral.integral_ofReal]
    simp
  rw [s] at i e
  rw [integral_complex_ofReal,intervalIntegral.integral_ofReal,yw] at e
  rw [e,mul_comm _ (T-a),←smul_eq_mul (T-a),←intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo aT (by simp) ⟨i.1.re,i.2.re⟩ fun r hr=>?_
  have r0:=a0.trans hr.1
  have hs:∀j,‖star ξ j‖≤1:=fun j=>by simpa using h j
  have d:DiffContOnCl ℂ (fun w:ℂ=>A (star ξ) (w/r)) (zu 0 |1|):=DifferentiableOn.diffContOnCl fun w hw=>by
    have:=Metric.closure_ball_subset_closedBall hw
    have:‖w/r‖<1:=by
      rw [norm_div,zl,zk r0.le,div_lt_one r0]
      have:‖w‖≤1:=by simpa using this
      linarith [hr.1]
    exact (DifferentiableAt.comp (g:=A (star ξ)) (f:=fun w:ℂ=>w/r) w (ad hs this) (by fun_prop)).differentiableWithinAt
  have v:=d.circleAverage
  have u:zh (fun z=>‖L q z‖) 0 r=m/r*((2*za)⁻¹*∫θ in 0..2*za,‖A (star ξ) (circleMap 0 1 θ/r)‖):=by
    rw [zh,smul_eq_mul,mul_left_comm,←intervalIntegral.integral_const_mul (m/r:ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _=>?_
    have z1:1<‖circleMap 0 r θ‖:=by simpa [abs_of_pos r0] using a1.trans hr.1
    rw [Lq m0 mo R h z1,norm_mul,norm_div,norm_circleMap_zero,abs_of_pos r0,zG,←norm_star (A _ _),aj]
    congr 3
    simp [circleMap,←yK,←yC]
    field_simp
  have t:1≤(2*za)⁻¹*∫θ in 0..2*za,‖A (star ξ) (circleMap 0 1 θ/r)‖:=by
    have:=congrArg norm v
    rw [zh,norm_smul,zk (by positivity),show A (star ξ) ((0:ℂ)/r)=1 by
      have:(m:ℂ)≠0:=by exact_mod_cast m0.ne'
      simp [A,this],norm_one] at this
    exact this.symm.trans_le (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm yO.le) (inv_nonneg.2 yO.le))
  rw [u]
  calc _=2*za*m*1:=(mul_one _).symm
    _≤2*za*m*_:=mul_le_mul_of_nonneg_left t (by positivity)
    _=_:=by field_simp
lemma up (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k n:ℕ} (n0:0< n) (k0:0< k) {c a T B ρ:ℝ} (c0:0< c) (c1:c<1) (hr:1< c*a) (aT:a≤ T) (hB:1/(1-(1/(c*a^2))^2)≤ B) (B2:B≤2) (hρ:(2*B)^k*√2^m/(c*a)^(2*(m+k))≤ρ) (ρ1:ρ≤1):‖∫z in {z|a<‖z‖∧‖z‖≤ T},M q k n z‖≤2*za*m*(ρ*(a/(2*(m+k)-1))):=by
  have a1:1< a:=by nlinarith
  have a0:=one_pos.trans a1
  rw [(po (Mm k n) a0 aT fun z hz=>(Mb k n z).trans_le (Lb m0 mo R o h a1 hz)).2.2]
  have c2:0<1-(1/(c*a^2))^2:=by
    have x1:1/(c*a^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
    have x0:0≤1/(c*a^2):=by positivity
    nlinarith
  have ρ0:0≤ρ:=le_trans (by have:=(one_div_pos.2 c2).trans_le hB;positivity) hρ
  have b (r:ℝ) (r1:r∈Ioc a T):‖(2*za*r)•zh (M q k n) 0 r‖≤2*za*m*ρ*a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ):=by
    have r0:=a0.trans r1.1
    have e:zh (M q k n) 0 r=(m/r:ℂ)*zh (K ξ k n r) 0 1:=by
      rw [zh,zh,mul_smul_comm,←intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _=>?_
      have w1:‖circleMap 0 1 θ‖=1:=by simp
      have z1:1<‖circleMap 0 r θ‖:=by simpa [abs_of_pos r0] using a1.trans r1.1
      exact km m0 h (a1.trans r1.1) w1 (cm r θ) (Lq m0 mo R h z1) (qf mo R (ze m0 h z1).2)
    have B0:0< B:=(one_div_pos.2 c2).trans_le hB
    have x:=ka m0 o h n0 k0 c0 c1 (hr.trans (mul_lt_mul_of_pos_left r1.1 c0)) ((one_div_le_one_div_of_le c2 (sub_le_sub_left (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0.le r1.1.le 2) c0.le)) 2) _)).trans hB) B2 (r:=r)
    have y:(2*B)^k*√2^m/(c*r)^(2*(m+k))≤ρ*(a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ)):=by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hρ (by positivity))
      rw [zpow_neg,zpow_natCast,mul_pow c r,mul_pow c a]
      field_simp
    have y1:a^(2*(m+k))*r^(-(2*(m+k):ℕ):ℤ)≤1:=by
      rw [zpow_neg,zpow_natCast,←div_eq_mul_inv]
      exact div_le_one_of_le₀ (pow_le_pow_left₀ a0.le r1.1.le _) (by positivity)
    have y2:=x.trans ((pow_le_of_le_one (by positivity) (y.trans (mul_le_one₀ ρ1 (by positivity) y1)) n0.ne').trans y)
    rw [e,norm_smul,zk (by positivity),norm_mul,norm_div,zG,zl,zk r0.le]
    calc _=2*za*m*‖zh (K ξ k n r) 0 1‖:=by field_simp
      _≤_:=(mul_le_mul_of_nonneg_left y2 (by positivity)).trans_eq (by ring)
  have z:(0:ℝ)∉uIcc a T:=fun h=>by rw [uIcc_of_le aT] at h;linarith [h.1]
  refine (intervalIntegral.norm_integral_le_of_norm_le aT (.of_forall fun r h=>b r h) ((intervalIntegral.intervalIntegrable_zpow (.inr z)).const_mul _)).trans ?_
  have N:(4:ℝ)≤2*(m+k):=by
    have:(1:ℝ)≤ m:=by exact_mod_cast m0
    have:(1:ℝ)≤ k:=by exact_mod_cast k0
    linarith
  rw [intervalIntegral.integral_const_mul,integral_zpow (.inr ⟨by omega,z⟩),mul_assoc (2*za*m),mul_assoc (2*za*m),mul_assoc ρ]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ρ0) (by positivity)
  have w:=zpow_nonneg (a0.le.trans aT) (-(2*(m+k):ℕ)+1:ℤ)
  rw [zpow_add₀ a0.ne',zpow_neg a,zpow_natCast,zpow_one]
  generalize T^(-(2*(m+k):ℕ)+1:ℤ)=X at *
  push_cast
  rw [show (-(2*(m+k:ℝ))+1)=-(2*(m+k)-1) by ring,div_neg,←neg_div,mul_div_assoc',div_le_div_iff_of_pos_right (by linarith)]
  have:0< a^(2*(m+k)):=by positivity
  have:a^(2*(m+k))*((a^(2*(m+k)))⁻¹*a)=a:=by field_simp
  nlinarith
end
def V (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=ψ-(q.eval z).arg+k*(L q z).arg
def G {m:ℕ} (ξ:Fin m→ℂ) (z:ℂ):ℝ:=(∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma mL:Measurable (L q)∧∀k ψ,Measurable (V q k ψ):=by
  have:=q.continuous.measurable
  have:=q.derivative.continuous.measurable
  constructor
  · unfold L
    fun_prop
  · unfold V L
    fun_prop
lemma eg (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) {T:ℝ} (T0:0< T):(∫⁻z in zf 0 T,zb (G ξ z))+(∫⁻z in zf 0 T,zb ‖L q z‖)≤ zb (2*za*m*T):=by
  rw [←lintegral_add_left (by unfold G;fun_prop)]
  calc _=∫⁻z in zf 0 T,∑j,zb ‖z-ξ j‖⁻¹:=by
        refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
        have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨mo.ne_zero,by simpa using o⟩)
        dsimp only
        rw [L,ld R this,G,←zo (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,zX fun _ _=>norm_nonneg _]
        simp
    _≤∑j:Fin m,zb (2*za*T):=by
        rw [lintegral_finsetSum _ fun j _=>by fun_prop]
        exact zI fun j _=>iv _ T0
    _=_:=by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←yA,←zw (by simp)]
        ring_nf
lemma iL (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) {T:ℝ} (T0:0< T):IntegrableOn (fun z=>‖L q z‖) (zf 0 T):=(lintegral_ofReal_ne_top_iff_integrable mL.1.norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 (ya.1 (ne_top_of_le_ne_top (by finiteness) (eg m0 mo R T0))).2
lemma sb (k v):0≤ S k v∧S k v≤1:=by
  refine ⟨by unfold S;positivity,div_le_one_of_le₀ ?_ (by simp)⟩
  exact (yz _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp)
lemma sp' {f:ℂ→ℝ} {a T:ℝ} (aT:a≤ T) (i:IntegrableOn f (zf 0 T)):∫z in zf 0 T,f z=(∫z in zf 0 a,f z)+∫z in {z|a<‖z‖∧‖z‖≤ T},f z:=by
  have e:zf (0:ℂ) T=zf 0 a∪{z|a<‖z‖∧‖z‖≤ T}:=by
    ext z
    simp only [mem_union,mem_closedBall_zero_iff,mem_ofPred_eq]
    constructor
    · exact fun h=>(le_or_gt _ _).imp_right (⟨·,h⟩)
    · rintro (h|h)
      · exact h.trans aT
      · exact h.2
  have o:MeasurableSet {z:ℂ|a<‖z‖∧‖z‖≤ T}:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  rw [e] at i ⊢
  exact setIntegral_union (disjoint_left.2 fun z h k=>k.1.not_ge (by simpa using h)) o i.left_of_union i.right_of_union
lemma er (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) {T:ℝ} (T0:0< T):(∫⁻z in zf 0 T,zb (G ξ z))≠⊤∧(∫⁻z in zf 0 T,zb (G ξ z)).toReal+∫z in zf 0 T,‖L q z‖≤2*za*m*T:=by
  have p:=zi
  have e:=eg m0 mo R T0
  have u:=(ya.1 (ne_top_of_le_ne_top (by finiteness) e)).1
  rw [←ofReal_integral_eq_lintegral_ofReal (iL m0 mo R T0) (.of_forall fun _=>norm_nonneg _),←zB u,←zo (by positivity) (integral_nonneg fun _=>norm_nonneg _),yc (by positivity)] at e
  exact ⟨u,e⟩
lemma tl:Tendsto (fun T:ℝ=>∫⁻z in zf 0 T,zb (G ξ z)) atTop (nhds (∫⁻z,zb (G ξ z))):=(aecover_closedBall tendsto_id).lintegral_tendsto_of_countably_generated (by unfold G;fun_prop)
lemma ie (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {a:ℝ} (a1:1< a):(∫⁻z,zb (G ξ z))≠⊤∧(∫⁻z,zb (G ξ z)).toReal+(∫z in zf 0 a,‖L q z‖)≤2*za*m*a:=by
  have a0:=one_pos.trans a1
  have k {T:ℝ} (aT:a≤ T):(∫⁻z in zf 0 T,zb (G ξ z))≤ zb (2*za*m*a-∫z in zf 0 a,‖L q z‖)∧0≤2*za*m*a-∫z in zf 0 a,‖L q z‖:=by
    have T0:=a0.trans_le aT
    obtain ⟨u,e⟩:=er m0 mo R T0
    rw [sp' aT (iL m0 mo R T0)] at e
    have l:=lo m0 mo R o h a1 aT
    have:=(∫⁻z in zf 0 T,zb (G ξ z)).toReal_nonneg
    rw [←zB u]
    exact ⟨zy (by linarith),by linarith⟩
  have t:=le_of_tendsto tl ((eventually_ge_atTop a).mono fun T h=>(k h).1)
  have:=xX (k le_rfl).2 t
  exact ⟨ne_top_of_le_ne_top xY t,by linarith⟩
lemma ex (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:∑j,ξ j=0) (h:∀j,‖ξ j‖≤1) {k:ℕ} (k0:0< k) {a T U:ℝ} (a1:1< a) (aT:a≤ T) (u:∀n>0,‖∫z in {z|a<‖z‖∧‖z‖≤ T},M q k n z‖≤ U) (ψ):∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za)≤(2/za-S k 0)*U:=by
  have a0:=one_pos.trans a1
  let c:ℕ→ℝ:=fun n=>4/(za*(4*k^2*(n+1)^2-1))
  have c0 n:0≤ c n:=by
    have:(1:ℝ)≤ k:=by exact_mod_cast k0
    have:(1:ℝ)≤ k^2:=one_le_pow₀ this
    have:(1:ℝ)≤(n+1)^2:=one_le_pow₀ (by simp)
    have:0≤4*k^2*(n+1:ℝ)^2-1:=by nlinarith
    have:=zi
    positivity
  have cs:HasSum c (2/za-S k 0):=by simpa using sF k0 0
  let g:ℕ→ℂ→ℝ:=fun n z=>c n*(zc ((2*(n+1)*ψ:ℝ)*Complex.I)*M q k (n+1) z).re
  have I n:=(po (Mm (q:=q) k n) a0 aT fun z hz=>(Mb k n z).trans_le (Lb m0 mo R o h a1 hz)).1
  have J n:=((I (n+1)).const_mul (zc ((2*(n+1)*ψ:ℝ)*Complex.I)))
  have gi n:IntegrableOn (g n) {z|a<‖z‖∧‖z‖≤ T}:=(J n).re.const_mul _
  have ge n z:g n z=‖L q z‖*(c n*zq (2*(n+1)*V q k ψ z)):=by
    simp only [g,M]
    rw [mul_left_comm,←zj,←add_mul,←zE,yf,zJ,V]
    push_cast
    ring_nf
  have gs z:HasSum (g · z) (‖L q z‖*(2/za-S k (V q k ψ z))):=by
    simp only [ge]
    exact (sF k0 _).mul_left _
  have l:IntegrableOn (fun z=>‖L q z‖) {z|a<‖z‖∧‖z‖≤ T}:=(iL m0 mo R (a0.trans_le aT)).mono_set fun z h=>by simpa using h.2
  have X:=hasSum_integral_of_summable_integral_norm gi (.of_nonneg_of_le (fun n=>integral_nonneg fun z=>norm_nonneg _) (fun n=>?_) (cs.summable.mul_right (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖)))
  · simp only [(gs _).tsum_eq] at X
    have:=hasSum_le (fun n=>?_) (cs.mul_right U).neg X
    · rw [show (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za))=-∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(2/za-S k (V q k ψ z)) by
        rw [←integral_neg]
        congr 1 with z
        ring]
      linarith
    · simp only [g]
      rw [integral_const_mul]
      have r:=xZ.integral_comp_comm (J n)
      simp only [x3] at r
      rw [r,integral_const_mul,←mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (c0 n)
      have:=(yE (zc ((2*(n+1)*ψ:ℝ)*Complex.I)*∫z in {z|a<‖z‖∧‖z‖≤ T},M q k (n+1) z))
      rw [norm_mul,zp,one_mul] at this
      exact (abs_le.1 (this.trans (u _ n.succ_pos))).1
  · rw [←integral_const_mul]
    refine integral_mono (gi n).norm (l.const_mul _) fun z=>?_
    dsimp only
    rw [ge,norm_mul,norm_norm,norm_mul,mul_comm (c n),zk (c0 n)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (c0 n) (Real.abs_cos_le_one _)) (norm_nonneg _)
end
section
variable {m:ℕ} {ξ:Fin m→ℂ} {q:ℂ[X]}
lemma so (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:q.coeff (m-1)=0):∑j,ξ j=0:=by
  have n:q.natDegree=m:=by rw [(IsAlgClosed.splits q).natDegree_eq_card_roots,←R];simp
  have:=(IsAlgClosed.splits q).nextCoeff_eq_neg_sum_roots_of_monic mo
  rw [nextCoeff_of_natDegree_pos (by omega),n,o,←R] at this
  simpa [List.sum_ofFn] using this
lemma fi (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:q.coeff (m-1)=0) (h:∀j,‖ξ j‖≤1) {k:ℕ} (k0:0< k) (ψ:ℝ) {T:ℝ} (a:ℝ) {x y t u g B ρ:ℝ} (aT:a≤ T) (a1:1<0.9999*a) (hB:1/(1-(1/(0.9999*a^2))^2)≤ B) (B2:B≤2) (hρ:(2*B)^k*1.41422^m/(0.9999*a)^(2*(m+k))≤ρ) (ρ1:ρ≤1) (x0:0< x) (hx:x≤ zd (za/(2*k))) (hy:zd (za/(2*k))≤ y) (t0:0≤ t) (ht:t≤ zq (za/(2*k))) (hg:g≤3.141592/(2*k*y)) (hu:(3.141593/(2*k*x)-1)*(2*m*a)+(2-3.141592*t/(k*y))*(m*(ρ*(a/(2*(m+k)-1))))≤ u):1/2*(∫z in zf (0:ℂ) T,‖q.derivative.eval z/q.eval z‖*(S k (ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg)-2/za))≤ u-(g-1)*((zb za)⁻¹*∫⁻z:ℂ,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal:=by
  have p:=zi
  have p1:=Real.pi_gt_d6
  have p2:=Real.pi_lt_d6
  have K:(1:ℝ)≤ k:=by exact_mod_cast k0
  have M:(1:ℝ)≤ m:=by exact_mod_cast m0
  have a2:1< a:=by linarith
  have a0:=one_pos.trans a2
  have o:=so m0 mo R o
  have i:IntegrableOn (fun z=>‖L q z‖*(S k (V q k ψ z)-2/za)) (zf 0 T):=(iL m0 mo R (a0.trans_le aT)).mono' (mL.1.norm.mul (((sc k).measurable.comp (mL.2 k ψ)).sub_const _)).aestronglyMeasurable (.of_forall fun z=>by
    rw [norm_mul,norm_norm]
    refine mul_le_of_le_one_right (norm_nonneg _) (abs_le.2 ?_)
    have:2/za<1:=by rw [div_lt_one p];linarith
    have:0<2/za:=by positivity
    constructor <;> linarith [(sb k (V q k ψ z)).1,(sb k (V q k ψ z)).2])
  have q1:=(ie m0 mo R o h a2).2
  have B0:0< B:=(one_div_pos.2 (by
    have:1/(0.9999*a^2)<1:=by rw [div_lt_one (by positivity)];nlinarith
    have:0≤1/(0.9999*a^2):=by positivity
    nlinarith)).trans_le hB
  have ρ0:0≤ρ:=le_trans (by positivity) hρ
  have q2:=ex m0 mo R o h k0 a2 aT (fun n n0=>up m0 mo R o h n0 k0 (c:=0.9999) (by norm_num) (by norm_num) a1 aT hB B2 (le_trans (by
    gcongr
    exact yP.2 (by norm_num)) hρ) ρ1) ψ
  have q3:∫z in zf 0 a,‖L q z‖*(S k (V q k ψ z)-2/za)≤(∫z in zf 0 a,‖L q z‖)*(1/(k*zd (za/(2*k)))-2/za):=by
    rw [←integral_mul_const]
    exact setIntegral_mono (i.mono_set (Metric.closedBall_subset_closedBall aT)) ((iL m0 mo R a0).mul_const _) fun z=>mul_le_mul_of_nonneg_left (sub_le_sub_right (su k0 _) _) (norm_nonneg _)
  have v:=Real.sin_le (x:=za/(2*k)) (by positivity)
  have W:=(∫⁻z,zb (G ξ z)).toReal_nonneg
  change 1/2*(∫z in zf (0:ℂ) T,‖L q z‖*(S k (V q k ψ z)-2/za))≤ u-(g-1)*((zb za)⁻¹*∫⁻z,zb (G ξ z)).toReal
  rw [s1 k0] at q2
  rw [sp' aT i,yb,ye,yQ p.le]
  generalize (∫⁻z,zb (G ξ z)).toReal=w at *
  generalize (∫z in zf 0 a,‖L q z‖)=J at *
  generalize (∫z in zf 0 a,‖L q z‖*(S k (V q k ψ z)-2/za))=X at *
  generalize (∫z in {z|a<‖z‖∧‖z‖≤ T},‖L q z‖*(S k (V q k ψ z)-2/za))=Y at *
  generalize zd (za/(2*k))=s at *
  generalize zq (za/(2*k))=e at *
  have s0:=x0.trans_le hx
  have:=t0.trans ht
  have u1:2/za≤1/(k*s):=by
    rw [div_le_div_iff₀ p (by positivity)]
    rw [le_div_iff₀ (by positivity)] at v
    linarith
  have u2:za/(2*k*s)≤3.141593/(2*k*x):=by gcongr
  have u3:3.141592/(2*k*y)≤ za/(2*k*s):=by gcongr
  have u4:3.141592*t/(k*y)≤ za*e/(k*s):=by gcongr
  have C:0≤ m*(ρ*(a/(2*(m+k)-1))):=mul_nonneg (by positivity) (mul_nonneg ρ0 (div_nonneg a0.le (by linarith)))
  have v1:X/2≤(za/(2*k*s)-1)*(2*m*a-za⁻¹*w):=by
    have:=q3.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.2 q1) (sub_nonneg.2 u1))
    calc _≤_:=div_le_div_of_nonneg_right this zero_le_two
      _=_:=by field_simp
  have v2:Y/2≤(2-za*e/(k*s))*(m*(ρ*(a/(2*(m+k)-1)))):=by
    calc _≤_:=div_le_div_of_nonneg_right q2 zero_le_two
      _=_:=by field_simp
  have E:0≤ za⁻¹*w:=by positivity
  nlinarith [mul_nonneg E (sub_nonneg.2 (hg.trans u3)),mul_nonneg (sub_nonneg.2 u2) (by positivity:0≤2*m*a),mul_nonneg C (sub_nonneg.2 u4)]
lemma fz (m0:0< m) (mo:q.Monic) (R:(List.ofFn ξ:Multiset ℂ)=q.roots) (o:q.coeff (m-1)=0) (h:∀j,‖ξ j‖≤1) {k:ℕ} {ψ u g:ℝ} {D:ENNReal} (g0:0≤ g) (t:Tendsto (fun T:ℝ=>2*(m:ℝ)*T-1/2*∫z in zf 0 T,‖L q z‖*S k (V q k ψ z)) atTop (nhds D.toReal)) (b:∀T:ℝ,2≤ T→1/2*(∫z in zf (0:ℂ) T,‖L q z‖*(S k (V q k ψ z)-2/za))≤ u-(g-1)*((zb za)⁻¹*∫⁻z,zb (G ξ z)).toReal):zb g*((zb za)⁻¹*∫⁻z,zb (G ξ z))≤ D+zb u:=by
  by_cases H:D=⊤
  · simp [H]
  have p:=zi
  have I:=(ie m0 mo R (so m0 mo R o) h one_lt_two).1
  have l:=((x4 I).tendsto.comp (tl (ξ:=ξ))).const_mul za⁻¹|>.add_const ((g-1)*(za⁻¹*(∫⁻z,zb (G ξ z)).toReal)-u)
  have f:=le_of_tendsto_of_tendsto l t ((eventually_ge_atTop 2).mono fun T T2=>by
    have T0:=two_pos.trans_le T2
    have e:=(er m0 mo R T0).2
    have b:=b T T2
    have i0:=iL m0 mo R T0
    have i:IntegrableOn (fun z=>‖L q z‖*S k (V q k ψ z)) (zf 0 T):=i0.mono' (mL.1.norm.mul ((sc k).measurable.comp (mL.2 k ψ))).aestronglyMeasurable (.of_forall fun z=>by
      rw [norm_mul,norm_norm,zk (sb _ _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (sb _ _).2)
    simp only [mul_sub] at b
    rw [integral_sub i (i0.mul_const _),integral_mul_const,yb,ye,yQ p.le] at b
    have:=mul_le_mul_of_nonneg_left e (inv_pos.2 p).le
    dsimp only [zS]
    rw [mul_add,show za⁻¹*(2*za*m*T)=2*m*T by field_simp] at this
    rw [div_eq_mul_inv 2 za] at b
    linarith)
  calc _=zb (g*(za⁻¹*(∫⁻z,zb (G ξ z)).toReal)):=by
        rw [zw g0,zw (by positivity),zB I,x5 p]
    _≤ zb (D.toReal+u):=zy (by linarith)
    _≤_:=x6.trans_eq (by rw [zB H])
end
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2:=by
  intro k _ _ i j q M d c ξ R h ψ
  have:1.414213≤√2:=ys (by norm_num)
  have:√2≤1.414214:=yP.2 (by norm_num)
  have e:q.natDegree≠0:=by omega
  interval_cases k
  have t:=J.kt e M (by rwa [d]) two_pos ψ
  rw [J.yd,d] at t
  refine fz (by simp) M R c h (by norm_num [j]) t fun T t=>fi (x:=0.707106) (y:=0.707107) (t:=0.7071) ?_ M R c h ?_ ψ 1.42 ?_ ?_ le_rfl ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [i,j] <;> linarith
