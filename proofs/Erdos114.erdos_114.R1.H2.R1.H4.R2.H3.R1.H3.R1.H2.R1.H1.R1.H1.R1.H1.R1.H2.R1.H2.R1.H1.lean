import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (LTS 7b6fb0b). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b6fb0b28edfefc2ee2b6315f2a2a1498effc9eb/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5), only for joining the parts below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.lean (via LTS Wiki)
--   Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)
--   Credit: @bigdegenenergy (shortened by @Ciphore)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.lean (via LTS Wiki)
--   Credit: @bigdegenenergy
/-! This step has the same statement as `Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1`, which is proved by a reduction into two
parts. The file joins that reduction and its two merged proofs: the disk limit (part one) and the bias estimate (part two). -/
-- Golf: new short proof. Area formula with multiplicity for the rotating level curves, branch counting outside a disc, and monotonicity between sublevel sets and discs. Notes above describe the earlier proof.

open Real renaming pi→za,sin→zd,sin_eq_zero_iff→zl,pi_pos→zw,sin_add_pi→zD,dist_eq→zH,volume_Ioc→zI,volume_Icc→zY,norm_eq_abs→z2
open ENNReal renaming ofReal→zb,ofReal_add→zg,ofReal_mul→zo,ofReal_le_ofReal→zq,ofReal_toReal→zA,ofReal_sum_of_nonneg→zC,ofReal_le_ofReal_iff→zL,tsum_le_tsum→zM,tsum_eq_zero→zW,ofReal_natCast→z4,add_ne_top→z5,sum_le_tsum→z7,eq_top_of_forall_nnreal_le→z8,coe_le_coe→z9,tsum_mul_left→ya,rpow_one→yb,ofReal_eq_zero→yj,coe_one→yx,natCast_ne_top→yK,add_le_add_iff_right→yL,add_le_add_iff_left→yM,toReal_mul→yN,toReal_inv→yO,toReal_ofNat→yP,toReal_nonneg→yU,inv_mul_le_iff→yV,continuous_ofReal→yW
open Complex renaming exp→zc,exp_add→zi,norm_exp_ofReal_mul_I→zj,slitPlane→zk,exp_ofReal_mul_I_im→zn,isOpen_slitPlane→zt,ofReal_add→zu,im_ofReal_mul→zv,measurableEquivRealProd→zx,ofReal_pow→zE,exp_ne_zero→zG,imCLM→zO,ofRealCLM→zP,log_im→zQ,volume_preserving_equiv_real_prod→zR,norm_mul_exp_arg_mul_I→zU,re_add_im→zX,norm_of_nonneg→z1,basisOneI→ye,coe_basisOneI→yf,coe_basisOneI_repr→yg,log→yh,exp_ofReal_mul_I_re→yi,sq_norm→yk,normSq_apply→yl,measurable_arg→ym,re→yn,ext_iff→yo,measurableEquivRealProd_symm_apply→yp,mem_slitPlane_iff_arg→yq,continuous_im→yr,im→ys,im_sum→yt,im_mul_ofReal→yv,one_cpow→yy,differentiableOn_dslope→yz,cpow_nat_inv_pow→yA,abs_im_le_norm→yB,ofReal_neg→yC,sub_im→yD,exp_nat_mul→yE,exp_eq_exp_iff_exists_int→yF,ofReal_inj→yG,ofReal_ne_zero→yH,ofReal_sub→yI,norm_real→yJ,lintegral_comp_polarCoord_symm→yQ,polarCoord→yR,norm_polarCoord_symm→yS
open Metric renaming closedBall→ze,ball→zm,isClosed_closedBall→zp,mem_closedBall→zJ,mem_ball→zN
open Finset renaming range→zf,sum_congr→zh,sum_le_sum→zs,sum_add_distrib→zK,sum_range_succ→zS,sum_range_succ'→zT,mul_sum→zV,sum_le_card_nsmul→z3
open Function renaming comp→zy,onFun→yc,invFunOn→yw,comp_apply→yT
open TopologicalSpace renaming denseSeq→zB,denseRange_denseSeq→z6
open ENat renaming toENNReal_le→zF,toENNReal_add→zZ
open MeasureTheory Set Filter
namespace A
open Polynomial
noncomputable section
section
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {A C:Set X} {f:X→Y}
def N (A:Set X) (f:X→Y) (h:Y):ENNReal:=({z|z∈A∧f z=h}.encard:ENat)
lemma s1 (h:IsSigmaCompact A) (c:IsClosed C):IsSigmaCompact (A∩C):=by
  obtain ⟨K,k,rfl⟩:=h
  exact ⟨fun n=>K n∩C,fun n=>(k n).inter_right c,(iUnion_inter _ _).symm⟩
lemma s2 (h:IsSigmaCompact A) (c:IsOpen C):IsSigmaCompact (A∩C):=by
  obtain ⟨F,f,-,e,-⟩:=c.exists_iUnion_isClosed
  rw [←e,inter_iUnion]
  exact isSigmaCompact_iUnion _ fun n=>s1 h (f n)
lemma s3 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (i):IsSigmaCompact (A∩disjointed V i):=by
  rw [disjointed_eq_inter_compl,←inter_assoc]
  exact s1 (s2 h (v i)) (isClosed_biInter fun j _=>(v j).isClosed_compl)
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→Set X:=disjointed fun i=>zm (zB X i) (1/(m+1))
lemma sm (h:IsSigmaCompact A):MeasurableSet A:=by
  obtain ⟨K,k,rfl⟩:=h
  exact .iUnion fun n=>(k n).measurableSet
lemma N1 (h:IsSigmaCompact A) (c:Continuous f) (x):N A f x=Measure.count (A∩f⁻¹'{x}):=(Measure.count_apply ((sm h).inter ((isClosed_singleton.preimage c).measurableSet))).symm
lemma N2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i) (c:Continuous f) (x):N A f x=∑' i,N (A∩disjointed V i) f x:=by
  simp only [N1 h c,N1 (s3 h v _) c]
  rw [←measure_iUnion]
  · congr 1
    rw [←iUnion_inter,←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
  · exact fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.1.2) fun _ h=>h.1.2
  · exact fun i=>(sm (s3 h v i)).inter ((isClosed_singleton.preimage c).measurableSet)
lemma Db (m i):IsOpen (zm (zB X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zm (zB X i) (1/((m:ℝ)+1))=univ:=by
  refine eq_univ_of_forall fun z=>mem_iUnion.2 ?_
  obtain ⟨i,h⟩:=(z6 X).exists_dist_lt z (Nat.one_div_pos_of_nat (n:=m))
  exact ⟨i,h⟩
lemma s5 (h:IsSigmaCompact A) (m i):IsSigmaCompact (A∩D X m i):=s3 h (Db m) i
lemma H2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i):μH[1] A=∑' i,μH[1] (A∩disjointed V i):=by
  rw [←measure_iUnion (fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.2) fun _ h=>h.2) fun i=>sm (s3 h v i),←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
def c (A:Set X) (f:X→Y) (m:ℕ) (h:Y):ENNReal:=∑' i,(f '' (A∩D X m i)).indicator 1 h
lemma o1 {z} (b:z∈A):1≤N A f (f z):=by
  have:=one_le_encard_iff_nonempty.2 (⟨z,b,rfl⟩:{x|x∈A∧f x=f z}.Nonempty)
  rw [N]
  exact_mod_cast this
lemma cN (a:IsSigmaCompact A) (k:Continuous f) (m h):c A f m h≤N A f h:=by
  rw [c,N2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm) k]
  refine zM fun i=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
lemma Nc (A:Set X) (f:X→Y) (h):N A f h≤liminf (fun m=>c A f m h) atTop:=by
  have k (n:ℕ) (e:(n:ENat)≤{z|z∈A∧f z=h}.encard):(n:ENNReal)≤liminf (fun m=>c A f m h) atTop:=by
    obtain ⟨t,s,q⟩:=exists_subset_encard_eq e
    lift t to Finset X using finite_of_encard_eq_coe q
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_inj] at q
    subst q
    have:∀ᶠm:ℕ in atTop,∀x∈t,∀y∈t,x≠y→2/((m:ℝ)+1)<dist x y:=by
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
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (zN.1 u).le (zN.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zs fun i a=>?_).trans (z7 _)
    obtain ⟨x,b,rfl⟩:=Finset.mem_image.1 a
    rw [indicator_of_mem (show h∈f '' (A∩D X m (j x)) from ⟨x,⟨(s b).1,J x⟩,(s b).2⟩)]
    simp
  rw [N]
  generalize {z|z∈A∧f z=h}.encard=e at *
  induction e with
  | top=>
    refine (z8 fun r=>?_).ge
    exact (z9.2 (Nat.le_ceil r)).trans (by simpa using k ⌈r⌉₊ le_top)
  | coe n=>exact k n le_rfl
lemma cm (a:IsSigmaCompact A) (k:Continuous f) (m):Measurable (c A f m):=.tsum fun i=>measurable_one.indicator (sm ((s5 a m i).image k))
lemma Ml (a:IsSigmaCompact A) (k:Continuous f):Measurable (N A f):=by
  convert Measurable.liminf (cm a k) using 2 with x
  refine (Nc A f _).antisymm ?_
  exact (liminf_le_liminf (.of_forall fun m=>cN a k m _)).trans_eq (liminf_const _)
lemma ei {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f) {K:NNReal} (l:LipschitzOnWith K f A):∫⁻x,N A f x≤K*μH[1] A:=by
  refine (lintegral_mono (Nc A f)).trans ((lintegral_liminf_le (cm a k)).trans ?_)
  refine (liminf_le_liminf (.of_forall fun m=>?_)).trans_eq (liminf_const _)
  simp only [c]
  have s i:=sm ((s5 a m i).image k)
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←ya]
  refine zM fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [yb] at this
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zc (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma eu {X ι:Type*} [Countable ι] {A:ι→Set X} (h:Pairwise (yc Disjoint A)):((⋃i,A i).encard:ENNReal)=∑' i,((A i).encard:ENNReal):=by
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
  let r:(ℂ→L[ℝ] ℂ)→NNReal:=fun A=>if h:A.det≠0 then ‖((A.toContinuousLinearEquivOfDetNeZero h).symm:ℂ→L[ℝ] ℂ)‖₊⁻¹/2 else 1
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
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix ye,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,yf,yg]
lemma fj {q:ℂ[X]} {z:ℂ} (h:q.eval z∈zk) (k c:ℝ):∃A:ℂ→L[ℝ] ℂ,A.det=-((q.derivative.eval z/q.eval z)*zc (((c-(q.eval z).arg)/k:ℝ)*Complex.I)).im/k∧HasFDerivAt (fun z:ℂ=>(((c-(q.eval z).arg)/k:ℝ):ℂ)+(p ((c-(q.eval z).arg)/k) z:ℝ)*Complex.I) A z:=by
  have a:=((q.hasDerivAt z).clog h).hasFDerivAt.restrictScalars ℝ
  have b:=((zO.hasFDerivAt.comp z a).const_sub c).mul_const k⁻¹
  have e:=(zP.hasFDerivAt.comp z b)
  have g:=(((e.neg.mul_const Complex.I).cexp).mul (hasFDerivAt_id z))
  have g:=(zP.hasFDerivAt.comp z (zO.hasFDerivAt.comp z g)).mul_const Complex.I
  refine ⟨_,?_,(e.add g).congr_of_eventuallyEq (.of_forall fun w=>?_)⟩
  · rw [dt]
    simp
    obtain ⟨x,Y⟩:∃x,x=(c-(q.eval z).arg)/k:=⟨_,rfl⟩
    have h1:zc (-((c-(yh (q.eval z)).im)*(k:ℂ)⁻¹*Complex.I))=zc ((-x:ℝ)*Complex.I):=by rw [Y,zQ];push_cast;ring_nf
    have h2:zc ((c-(q.eval z).arg)/k*Complex.I)=zc (x*Complex.I):=by rw [Y];push_cast;rfl
    rw [h1,h2]
    simp only [yi,zn,Real.cos_neg,Real.sin_neg]
    ring
  · simp [p,zQ,div_eq_mul_inv]
lemma cn {q:ℂ[X]} (n0:q.natDegree≠0):∀ᵐz:ℂ,q.eval z∈zk:=by
  have m:MeasurableSet {z|q.eval z∉zk}:=(zt.preimage q.continuous).measurableSet.compl
  have Z:volume (zk)ᶜ=0:=by
    have:=(zR.symm).measure_preimage (zt.measurableSet.compl.nullMeasurableSet)
    rw [←this]
    exact measure_mono_null (t:=polarCoord.sourceᶜ) (fun x h k=>h (by simpa [polarCoord,zk] using k)) (ae_eq_univ.1 polarCoord_source_ae_eq_univ)
  have:=(am m (f:=fun z=>q.eval z) (D:=fun z=>‖q.derivative.eval z‖^2) (q.derivative.continuous.norm.pow 2).measurable fun z _=>⟨_,?_,(q.hasDerivAt z).hasFDerivAt.restrictScalars ℝ⟩).2
  · rw [lintegral_congr_ae (g:=0) ((measure_eq_zero_iff_ae_notMem.1 Z).mono fun y k=>?_),lintegral_zero_fun,eq_comm,setLIntegral_eq_zero_iff m (by fun_prop)] at this
    · have f:=(measure_eq_zero_iff_ae_notMem.1 ((q.derivative.rootSet_finite ℂ).measure_zero volume))
      filter_upwards [this,f] with z a b
      by_contra h
      have:=a h
      simp only [yj,abs_nonpos_iff,sq_eq_zero_iff,norm_eq_zero] at this
      exact b ((mem_rootSet.2 ⟨fun e=>n0 (derivative_eq_zero.1 e),by simpa using this⟩))
    · rw [N,show {z|z∈{z|q.eval z∉zk}∧q.eval z=y}=∅ from eq_empty_of_forall_notMem fun x h=>k (h.2▸h.1)]
      simp
  · rw [dt,yk,yl];simp
lemma wi {f:ℤ→ENNReal} {k:ℕ} (h:∀j,f (j+k)=f j) (J:ℤ):∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f i:=by
  have a:∀J:ℤ,∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f (J+i):=fun J=>by
    rw [Int.Ico_eq_finset_map,Finset.sum_map]
    simp
  have b:∀J:ℤ,∑i∈zf k,f (J+1+i)=∑i∈zf k,f (J+i):=fun J=>by
    cases k with
    | zero=>rfl
    | succ k=>
      rw [zS,zT,Nat.cast_zero,add_zero,←h J]
      push_cast
      simp only [add_assoc,add_comm (1:ℤ)]
  rw [a]
  induction J using Int.induction_on with
  | zero=>simp
  | succ i h=>rw [b,h]
  | pred i h=>rw [←h,←b (-i-1),sub_add_cancel]
lemma hi (x:ℝ) (w:ℂ):(zc (x*Complex.I)*w).im=‖w‖*zd (x+w.arg):=by
  nth_rw 1 [←zU w]
  rw [mul_left_comm,←zi,←add_mul,←zu,zv,zn]
def F (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=‖q.derivative.eval z/q.eval z‖*((∑j∈zf k,|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+j*za)/k)|)/k)
lemma af {q:ℂ[X]} (n0:q.natDegree≠0) {A:Set ℂ} (a:MeasurableSet A) {k:ℕ} (k0:0<k) (ψ:ℝ):AEMeasurable (fun θ=>∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h) (volume.restrict (Icc 0 za))∧∫⁻θ in Icc 0 za,∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h=∫⁻z in A,zb (F q k ψ z):=by
  have fs z:zb (F q k ψ z)=∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [←zC fun i _=>by positivity,F,←Finset.sum_div,←zV,mul_div_assoc]
  simp only [fs,←restrict_Ico_eq_restrict_Icc]
  have p0:=zw
  have K:(0:ℝ)<k:=by exact_mod_cast k0
  let t:ℤ→ℂ→ℝ:=fun j z=>(ψ+j*za-(q.eval z).arg)/k
  let Φ:ℤ→ℂ→ℂ:=fun j z=>(t j z:ℂ)+(p (t j z) z:ℝ)*Complex.I
  let V:=A∩{z|q.eval z∈zk}
  have mV:MeasurableSet V:=a.inter (zt.preimage q.continuous).measurableSet
  have mt:∀j,Measurable (t j):=fun j=>((measurable_const.sub (ym.comp q.continuous.measurable)).div_const _)
  let B:ℤ→Set ℂ:=fun j=>V∩{z|t j z∈Ico 0 za}
  have mB:∀j,MeasurableSet (B j):=fun j=>mV.inter (mt j measurableSet_Ico)
  let D:ℤ→ℂ→ℝ:=fun j z=>-((q.derivative.eval z/q.eval z)*zc (t j z*Complex.I)).im/k
  have M:∀j,_:=fun j=>am (mB j) (f:=Φ j) (D:=D j) (by
    have:=mt j
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    fun_prop) fun z h=>fj h.1.2 k _
  have MF:AEMeasurable fun w=>∑' j,N (B j) (Φ j) w:=.tsum fun j=>(M j).1
  have e1:∫⁻w,∑' j,N (B j) (Φ j) w=∫⁻z in A,∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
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
      exact zW.2 fun j=>indicator_of_notMem (fun x=>h x.1.1) _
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
      rw [show ∀x:ℝ,(x+(j+k)*za)/k=(x+j*za)/k+za from fun x=>by field_simp;ring,zD,abs_neg]
    simp only [Int.cast_natCast] at w
    rw [tsum_eq_sum (s:=Finset.Ico J (J+k)) fun j x=>indicator_of_notMem (fun y=>x ((b j).1 y)) _,←w]
    refine zh rfl fun j x=>?_
    rw [indicator_of_mem ((b j).2 x)]
    simp only [D]
    rw [mul_comm (_/_),hi,neg_div,abs_neg,abs_div,abs_mul,abs_norm,abs_of_pos K]
    congr 5
    simp only [t]
    field_simp;ring
  rw [←e1]
  have vp:=zR.symm
  have mf:AEMeasurable (fun x:ℝ×ℝ=>∑' j,N (B j) (Φ j) (zx.symm x)) (volume.prod volume):=MF.comp_quasiMeasurePreserving vp.quasiMeasurePreserving
  rw [←vp.lintegral_comp_emb zx.symm.measurableEmbedding,Measure.volume_eq_prod,lintegral_prod _ mf,←lintegral_indicator measurableSet_Ico,←aemeasurable_indicator_iff measurableSet_Ico]
  have ae:∀ᵐθ:ℝ,zd (k*θ-ψ)≠0:=((countable_range fun m:ℤ=>(m*za+ψ)/k).ae_notMem volume).mono fun θ h o=>h (by
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩)
  suffices E:_=ᵐ[volume] _ from ⟨mf.lintegral_prod_right'.congr E.symm,lintegral_congr_ae E⟩
  refine ae.mono fun θ o=>?_
  by_cases h:θ∈Ico 0 za
  swap
  · rw [indicator_of_notMem h,eq_comm]
    refine (lintegral_congr fun x=>zW.2 fun j=>?_).trans lintegral_zero
    rw [N,show {z|z∈B j∧Φ j z=zx.symm (θ,x)}=∅ from eq_empty_of_forall_notMem fun z o=>h (by
      have:=congrArg yn o.2
      simp [Φ] at this
      exact this▸o.1.2)]
    simp
  rw [indicator_of_mem h]
  refine lintegral_congr_ae ((((q.rootSet_finite ℂ).image (p θ)).countable.ae_notMem volume).mono fun h l=>?_)
  dsimp only
  have T:∀j z,Φ j z=zx.symm (θ,h)↔t j z=θ∧p θ z=h:=fun j z=>by
    rw [yo]
    simp only [Φ,yp]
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
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,hi,mul_eq_zero,norm_eq_zero,zl]
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    have z0:q.eval z≠0:=fun o=>l ⟨z,(mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩),e⟩
    obtain ⟨m,y⟩:=y.resolve_left z0
    have y':=(S m z).2 y.symm
    refine ⟨m,⟨⟨x,yq.2 ⟨fun l=>o ?_,z0⟩⟩,by change t m z∈Ico 0 za;rwa [y']⟩,y',e⟩
    refine zl.2 ⟨m-1,?_⟩
    push_cast
    rw [l] at y
    linarith
  · rintro ⟨m,⟨x,-⟩,y,e⟩
    exact ⟨⟨x.1,.inr ⟨m,((S _ _).1 y).symm⟩⟩,e⟩
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (yr.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange ys (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,yt]
  refine zh rfl fun i _=>?_
  rw [jc,←zE,yv]
lemma nk {G:ℂ[X]} {θ h:ℝ} {T:ℝ[X]} (e:T=J (taylor (h*Complex.I) (G.comp (C (zc (θ*Complex.I))*X)))) (T0:T≠0):N (W G) (p θ) h≤T.roots.card:=by
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    refine ⟨_,?_,E⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,e,je,taylor_eval,eval_comp,eval_mul,eval_C,eval_X,E,a]
  have:=((encard_le_encard k).trans (encard_image_le _ _)).trans_eq (encard_coe_eq_coe_finsetCard _)
  rw [N]
  exact_mod_cast zF.2 (this.trans (Nat.cast_le.2 T.roots.toFinset_card_le))
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤G.natDegree:=by
  set F:=G.comp (C (zc (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zc (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (zG _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  exact (nk rfl T0).trans (Nat.cast_le.2 (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d))))
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  obtain ⟨M,M1,M2,M3⟩:∃M,R≤M∧σ*(M-R)≤c/M∧c≤σ*M^2:=by
    rcases le_total c (σ*R^2) with h|h
    · exact ⟨R,le_rfl,by simp;positivity,h⟩
    · have q:=Real.sq_sqrt (div_pos c0 s0).le
      have l:R≤√(c/σ):=Real.le_sqrt_of_sq_le ((le_div_iff₀' s0).2 h)
      have e:c=σ*√(c/σ)^2:=by rw [q];field_simp
      refine ⟨_,l,?_,e.le⟩
      rw [le_div_iff₀ (R0.trans_le l)]
      nlinarith [mul_pos s0 R0,R0.trans_le l,mul_pos (mul_pos s0 R0) (R0.trans_le l)]
  have M0:=R0.trans_le M1
  set τ:ℝ→ℝ:=fun s=>σ*s-c/s
  set g:ℝ→ℝ:=fun s=>σ*s+d s
  have dv {s t:ℝ} (a:0 < s) (h:s≤t):|1/s-1/t|=1/s-1/t:=abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le a h))
  have w {s t:ℝ} (a:R<s) (h:s≤t):|g s-g t|≤|τ s-τ t|:=by
    have:=abs_le.1 (d2 s a t (a.trans_le h))
    rw [dv (R0.trans a) h] at this
    have i:=mul_le_mul_of_nonneg_left h s0.le
    have j:τ s-τ t=σ*s-σ*t-c*(1/s-1/t):=by simp only [τ];ring
    have k:0≤c*(1/s-1/t):=mul_nonneg c0.le (sub_nonneg.2 (one_div_le_one_div_of_le (R0.trans a) h))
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
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘yw τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zy,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,zH,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((ze (σ*M) (c/M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator zp.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(ze (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zp.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,zI]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,zY,yx,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zg (by positivity) (by linarith),←zg (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zq ?_
    simp only [τ]
    rw [mul_div_assoc]
    linarith
  have qi:h∈Q σ R↔σ*R<h:=mul_lt_mul_iff_right₀ s0
  have b {s} (a:M<s):|d s|≤c/M:=(d1 s (M1.trans_lt a)).trans (div_le_div_of_nonneg_left c0.le M0 a.le)
  constructor
  · have:N (Ioi R) g h≤N (Ioi M) g h+N (Icc (τ R) (τ M)) L h:=by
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
        · rw [←le ⟨s,a.1.1,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=zF.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [zZ] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast zF.2 this
    refine o.trans ?_
    by_cases q:σ*R<h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M<s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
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
    · rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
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
      rw [zy,←le ⟨s,this,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  rcases s0.lt_or_gt with s0|s0
  · obtain ⟨E,m,i,k⟩:=r0 (d:=fun s=>-d s) c0 R0 (neg_pos.2 s0) (by simpa using d1) fun s a t b=>by
      rw [neg_sub_neg,abs_sub_comm]
      exact d2 s a t b
    refine ⟨fun h=>E (-h),m.comp measurable_neg,(lintegral_neg_eq_self E).trans_le i,fun h=>?_⟩
    have:=k (-h)
    rwa [show N (Ioi R) (fun s=>-σ*s+-d s) (-h)=N (Ioi R) (fun s=>σ*s+d s) h by
      simp only [N,neg_mul,←neg_add,neg_inj],show (Q (-σ) R).indicator (1:ℝ→ENNReal) (-h)=(Q σ R).indicator 1 h by
      simp [Q,indicator]
      congr] at this
  · exact r0 c0 R0 s0 d1 d2
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zm 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,yy]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (zt.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((yz ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,yA _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zm 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤r∧1/ρ<r∧2*K≤r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zm 0 ρ:=by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ ‹_› (by rw [←one_div];linarith)
  have a {z:ℂ} (h:r≤‖z‖):‖e z⁻¹‖≤K/‖z‖∧K/‖z‖≤1/2:=by
    have:=l.dist_le_mul _ (m h) 0 (by simpa)
    rw [e0,dist_zero_right,dist_zero_right,norm_inv] at this
    refine ⟨this,(div_le_iff₀ (r0.trans_le h)).2 (by linarith)⟩
  have b {z w:ℂ} (h:r≤‖z‖) (i:r≤‖w‖):‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧K/(‖z‖*‖w‖)≤1/2:=by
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
  · have o {z} (h:z∈ze w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [zJ.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (ze w 1) (1/2):=fun z a y c=>by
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
  rw [p,mul_left_comm,←zi,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zv,zn]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(yB _).trans_eq (by rw [norm_mul,←yC,zj,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,yD]
lemma ex (a:ℝ) (n:ℕ):zc (a*Complex.I)^n=zc ((n*a:ℝ)*Complex.I):=by
  rw [←yE]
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
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],zI,abs_of_pos s,sub_zero]
    exact ⟨measurableSet_Ioc,rfl⟩
lemma nQ {σ:ℕ→ℝ} {h R:ℝ} {n:ℕ} (h0:h≠0) (s:∀k,σ k≠0) (t:∀k,σ (n+k)=-σ k) (R0:0 < R):∑k∈zf (n+n),(Q (σ k) R).indicator (1:ℝ→ENNReal) h+∑k∈zf (n+n),(P (σ k) R).indicator (1:ℝ→ENNReal) h=n:=by
  have e k:(Q (σ k) R).indicator (1:ℝ→ENNReal) h+(P (σ k) R).indicator (1:ℝ→ENNReal) h={h|0<σ k*h}.indicator 1 h:=by
    have:0<σ k*(σ k*R):=by
      rw [←mul_assoc]
      exact mul_pos (mul_self_pos.2 (s k)) R0
    refine (congrFun (indicator_union_of_disjoint (disjoint_left.2 fun x a b=>b.2.not_gt a) _) h).symm.trans ?_
    congr 1
    ext x
    exact ⟨fun a=>a.elim this.trans And.left,fun a=>(lt_or_ge (σ k*(σ k*R)) (σ k*x)).imp_right (⟨a,·⟩)⟩
  rw [←zK,zh rfl fun k _=>e k,Finset.sum_range_add,←zK,zh rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zc (a*Complex.I)=zc (b*Complex.I)↔∃m:ℤ,a=b+m*(2*za):=by
  rw [yF]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*za*Complex.I)=((b+m*(2*za):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yG]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖<r→‖G.eval z‖≤R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈zf (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zc (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=za*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R<s) (k:ℕ):‖(s:ℂ)*zc (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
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
      rw [b,norm_mul,zj,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=zU w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zi,←add_mul,←zu,←zE,zv,zn,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zl] at a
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
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zi,←add_mul,←zu,add_sub_cancel,←zE,zv,zn,mul_comm za,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R<s) (c:R<t) (j k:Fin (n+n)) (o:Z (s*zc (ph β n j*Complex.I))=Z (t*zc (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (yH.2 (R0.trans a).ne') o)
    have:(j:ℝ)=k+m*(n+n):=mul_left_cancel₀ Real.pi_ne_zero (by
      rw [ph,ph] at v
      field_simp at v
      linarith)
    norm_cast at this
    refine ⟨rfl,Fin.ext ?_⟩
    have:=congrArg (·%((n+n:ℕ):ℤ)) this
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,zZ,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zh rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zj,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zc (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im=zd (β+G.natDegree*θ):=by
  rw [b,ex,←zi,←add_mul,←zu,zn]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:zd (β+n*θ)≠0) (k):zd (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zl.1 h
  refine zl.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀β θ:ℝ,∀G:ℂ[X],G=C (zc (β*Complex.I))*q→zd (β+q.natDegree*θ)≠0→
  (∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)≤∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)+zb (c/R)∧∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)≤(∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)+zb (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(q.natDegree+q.natDegree)*(5*(8*K+1)),by positivity,fun R hR β θ G hG H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤R∧2*r≤R∧B≤R:=by simpa using hR
  have R0:=one_pos.trans_le R1
  have E:zc (β*Complex.I)≠0:=zG _
  have d:G.natDegree=q.natDegree:=by rw [hG,natDegree_C_mul E]
  have b:G.leadingCoeff=zc (β*Complex.I):=by rw [hG,leadingCoeff_mul,leadingCoeff_C,b,mul_one]
  have g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=fun z h=>by rw [b,d,hG,eval_mul,eval_C,g z h,Monic.leadingCoeff ‹_›,one_mul]
  have hB:∀z∈ze 0 r,‖G.eval z‖≤B:=fun z h=>by
    rw [hG,eval_mul,eval_C,norm_mul,zj,one_mul]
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
    have:‖Y k s‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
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
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zj,mul_one,←yI,yJ,z2] at q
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
  have σm k:Measurable ((P (zd (ph β n k-θ)) R).indicator (1:ℝ→ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈zf (n+n),E k h≤zb ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (z3 _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,←z4,←zo (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h=∑k∈zf (n+n),zb (|zd (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zh rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈zf (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h+∑k∈zf (n+n),E k h∧∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈zf (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zD,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤n)
    have t1:=zs fun k (_:k∈zf (n+n))=>(Eh k h).1
    have t2:=zs fun k (_:k∈zf (n+n))=>(Eh k h).2
    rw [zK] at t1 t2
    have fn:=yK n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (yL (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (yM (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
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
    simpa using mul_left_cancel₀ (zG _) e
  rw [N,←i.encard_image]
  congr 2
  ext z
  constructor
  · rintro ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    exact ⟨_,by rwa [mem_ofPred_eq,E],E⟩
  · rintro ⟨x,a,rfl⟩
    refine ⟨a,?_⟩
    rw [p,←mul_assoc,←zi]
    simp
lemma sa {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀T≥R0,ze 0 T⊆{z|‖q.eval z‖≤(T+c/T)^q.natDegree}∧{z|‖q.eval z‖≤(T-c/T)^q.natDegree}⊆ze 0 T∧T/2≤T-c/T:=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,-,-⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  have K0:=K.2
  refine ⟨max (2*(2*K+1)) (max 1 (max r B)),by simp,2*K+1,by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2,T3,T4⟩:2*(2*K+1)≤T∧1≤T∧r≤T∧B≤T:=by simpa using hT
  have T0:=one_pos.trans_le T2
  have c0:0<(2*K+1)/T:=by positivity
  have k {z:ℂ} (h:r≤‖z‖):‖q.eval z‖=‖z+e z⁻¹‖^q.natDegree∧‖z+e z⁻¹‖≤‖z‖+K/‖z‖∧‖z‖≤‖z+e z⁻¹‖+K/‖z‖:=by
    have:=(w1 z h).1
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨?_,by linarith,by linarith⟩
    rw [g z (norm_pos_iff.1 (r0.trans_le h)),b.leadingCoeff,one_mul,norm_pow]
  have h2:T/2≤T-(2*K+1)/T:=by
    have:(2*K+1)/T≤T/2:=by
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
lemma hs {n:ℕ} (n0:n≠0) (k:ℕ) (ψ:ℝ) {R:ℝ} (R0:0≤R):∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=by
  have p0:=zw
  have N0:(n:ℝ)≠0:=by exact_mod_cast n0
  let H:ℝ→ℝ:=fun x=>∑i∈zf (n+n),|zd (x/n+i*(za/n))|
  have hc:Continuous H:=by fun_prop
  have hp:Function.Periodic H za:=fun x=>by
    have:=(zS (fun i:ℕ=>|zd (x/n+i*(za/n))|) (n+n)).symm.trans (zT _ _)
    rw [show x/n+(n+n:ℕ)*(za/n)=x/n+2*za by push_cast;field_simp;ring,Real.sin_add_two_pi,Nat.cast_zero,zero_mul,add_zero] at this
    refine Eq.trans (zh rfl fun i _=>?_) (add_right_cancel this).symm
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
    have c:Function.Periodic (fun x=>|zd x|) za:=fun x=>by simp [zD]
    have i (a b:ℝ):IntervalIntegrable (fun x=>|zd x|) volume a b:=(by fun_prop:Continuous fun x=>|zd x|).intervalIntegrable _ _
    simp only [H]
    rw [intervalIntegral.integral_finsetSum fun i _=>(by fun_prop:Continuous _).intervalIntegrable _ _,zh rfl fun i _=>a i,←zV,intervalIntegral.sum_integral_adjacent_intervals (a:=fun i:ℕ=>i*(za/n)) fun _ _=>i _ _]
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
    rw [Finset.sum_mul,zC fun i _=>by positivity]
    refine zh rfl fun i _=>?_
    congr 4
    rw [ph]
    field_simp
    ring
  · exact (by fun_prop:Continuous _).integrableOn_Icc
  · exact .of_forall fun θ=>mul_nonneg (Finset.sum_nonneg fun i _=>abs_nonneg _) R0
lemma ke {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):∃R0>0,∃c>0,∀T≥R0,Y q k ψ+∫⁻z in ze 0 T,zb (F q k ψ z)≤zb (4*q.natDegree*T)+zb (c/T)∧zb (4*q.natDegree*T)≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (c/T):=by
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b c1
  obtain ⟨R1,r1,d,d0,g⟩:=sa n0 b c1
  set n:=q.natDegree
  have ae:∀ᵐθ∂volume.restrict (Icc 0 za),zd (k*θ-ψ+n*θ)≠0:=by
    have:(k+n:ℝ)≠0:=by positivity
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*za+ψ)/(k+n)).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have Q {R:ℝ} (hR:R≥R0):Y q k ψ+∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z)≤zb (4*n*R)+zb (c*za/R)∧zb (4*n*R)≤Y q k ψ+(∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z))+zb (c*za/R):=by
    have p0:=r0.trans_le hR
    obtain ⟨m,s⟩:=af n0 (isClosed_le q.continuous.norm continuous_const:IsClosed {z|‖q.eval z‖≤R^n}).measurableSet k0 ψ
    have e θ:{z|‖q.eval z‖≤R^n}∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}=S (C (zc ((k*θ-ψ:ℝ)*Complex.I))*q) (R^n):=by
      ext z
      simp only [S,mem_inter_iff,mem_ofPred_eq,eval_mul,eval_C,norm_mul,zj,one_mul,and_comm]
    simp only [e] at m s
    have K:∫⁻_ in Icc 0 za,zb (c/R)=zb (c*za/R):=by
      rw [setLIntegral_const,zY,sub_zero,←zo (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=hs n0 k ψ p0.le
    rw [Y,←s,←j,←K,←lintegral_add_right' _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).2)⟩
  refine ⟨max R1 (2*R0),by simp [r1],4*n*d+2*(c*za),by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2⟩:R1≤T∧2*R0≤T:=by simpa using hT
  have T0:=r1.trans_le T1
  obtain ⟨g1,g2,g3⟩:=g T T1
  have d1:=div_pos d0 T0
  have p0:=zw
  have w {R:ℝ} (h:T/2≤R):c*za/R≤2*(c*za)/T:=by
    rw [div_le_div_iff₀ (by linarith) T0]
    nlinarith [mul_pos c0 p0]
  constructor
  · refine (add_le_add_right (lintegral_mono_set g1) _).trans ((Q (R:=T+d/T) (by linarith)).1.trans ?_)
    rw [←zg (by positivity) (by positivity),←zg (by positivity) (by positivity)]
    refine zq ?_
    have:=w (R:=T+d/T) (by linarith)
    rw [add_div,mul_div_assoc _ d]
    linarith
  · have:=(Q (R:=T-d/T) (by linarith)).2
    calc _≤zb (4*n*(T-d/T))+zb (4*n*(d/T)):=by
          rw [←zg (mul_nonneg (by positivity) (by linarith)) (by positivity)]
          exact zq (by linarith)
      _≤_:=add_le_add_left this _
      _≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (2*(c*za)/T)+zb (4*n*(d/T)):=add_le_add_left (add_le_add (add_le_add_right (lintegral_mono_set g2) _) (zq (w g3))) _
      _=_:=by
          rw [add_assoc,←zg (by positivity) (by positivity)]
          ring_nf
theorem kt {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds (2⁻¹*Y q k ψ).toReal):=by
  obtain ⟨R0,r0,c,c0,h⟩:=ke n0 b c1 k0 ψ
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with T hT
  have T0:=r0.trans_le hT
  have k:=h T hT
  obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) k.1)
  have F0 z:0≤F q ‹_› ψ z:=by rw [F];positivity
  have M:Measurable (F q ‹_› ψ):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold F
    fun_prop
  rw [yN,integral_eq_lintegral_of_nonneg_ae (.of_forall F0) M.aestronglyMeasurable]
  rw [←zA u,←zA v,←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),zL (by positivity),zL (by positivity)] at k
  have:=div_pos c0 T0
  rw [norm_norm,z2,abs_le]
  simp only [yO,yP]
  constructor<;>linarith
lemma yd (q:ℂ[X]) (k:ℕ) (ψ:ℝ):Y q k ψ=∫⁻θ in Icc 0 za,∫⁻h:ℝ,(q.natDegree-({x:ℝ|(zc (-(((ψ-k*θ:ℝ):ℂ)*Complex.I))*q.eval (zc ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard:ENNReal)):=by
  have e θ:((k*θ-ψ:ℝ):ℂ)*Complex.I=-(((ψ-k*θ:ℝ):ℂ)*Complex.I):=by push_cast;ring
  simp only [Y,nx]
  simp only [eval_mul,eval_C,e]
lemma i0 {T:ℝ} (T0:0<T):∫⁻z in ze (0:ℂ) T,zb ‖z‖⁻¹=zb (2*za*T):=by
  rw [←lintegral_indicator zp.measurableSet,←yQ]
  have e:∀p∈polarCoord.target,zb p.1•(ze (0:ℂ) T).indicator (fun z=>zb ‖z‖⁻¹) (yR.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0<p.1:=h.1
    by_cases a:p.1≤T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),yS,abs_of_pos p1,smul_eq_mul,←zo p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,zI,Real.volume_Ioo,←zo (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0<T):∫⁻z in ze 0 T,zb ‖z-ξ‖⁻¹≤zb (2*za*T):=by
  set A:=ze (0:ℂ) T
  set B:=ze ξ T
  have a:MeasurableSet A:=zp.measurableSet
  have b:MeasurableSet B:=zp.measurableSet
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
        have:‖z-ξ‖≤T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,zb ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,yT]
theorem im' {q:ℂ[X]} (n0:q.natDegree≠0) {m:ℕ} (d:q.natDegree=m) {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {k:ℕ} {ψ D K:ℝ} (t:Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds D)) (H:∀T:ℝ,2≤T→1/2*∫z in ze 0 T,(F q k ψ z-‖q.derivative.eval z/q.eval z‖*(2/za))≤K):(zb za)⁻¹*∫⁻z:ℂ,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (D+K)∧0≤D+K:=by
  have p0:=zw
  have A {T:ℝ} (hT:2≤T):∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (za*(2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K))∧0≤2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K:=by
    have T0:0<T:=by linarith
    have e:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖))+(∫⁻z in ze 0 T,zb ‖q.derivative.eval z/q.eval z‖)≤zb (2*za*m*T):=by
      rw [←lintegral_add_left (by fun_prop)]
      calc _=∫⁻z in ze 0 T,∑j,zb ‖z-ξ j‖⁻¹:=by
            refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
            have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩)
            dsimp only
            rw [ld h this,←zg (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,zC fun _ _=>norm_nonneg _]
            simp
        _≤∑j:Fin m,zb (2*za*T):=by
            rw [lintegral_finsetSum _ fun j _=>by fun_prop]
            exact zs fun j _=>iv _ T0
        _=_:=by
            rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←z4,←zo (by simp)]
            ring_nf
    obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) e)
    have M:=q.continuous.measurable
    have M':=q.derivative.continuous.measurable
    have I:IntegrableOn (fun z=>‖q.derivative.eval z/q.eval z‖) (ze 0 T):=(lintegral_ofReal_ne_top_iff_integrable (M'.div M).norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 v
    have J:IntegrableOn (F q k ψ) (ze 0 T):=I.mono' (by unfold F;fun_prop:Measurable (F q k ψ)).aestronglyMeasurable (.of_forall fun z=>by
      rw [F,Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ ?_ (by simp))
      exact (z3 _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp))
    have b:=H T hT
    rw [integral_sub J (I.mul_const _),integral_mul_const] at b
    rw [←ofReal_integral_eq_lintegral_ofReal I (.of_forall fun _=>norm_nonneg _),←zA u,←zg (by positivity) (integral_nonneg fun _=>norm_nonneg _),zL (by positivity)] at e
    rw [←zA u]
    set X:=∫z in ze 0 T,F q k ψ z
    set W:=∫z in ze 0 T,‖q.derivative.eval z/q.eval z‖
    have k:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal≤za*(2*(q.natDegree:ℝ)*T-1/2*X+K):=by
      have:za*(1/2*(X-W*(2/za)))=za*X/2-W:=by field_simp
      have:=mul_le_mul_of_nonneg_left b p0.le
      rw [d]
      linarith
    exact ⟨zq k,nonneg_of_mul_nonneg_right (yU.trans k) p0⟩
  have t:=t.add_const K
  refine ⟨?_,ge_of_tendsto t ((eventually_ge_atTop 2).mono fun T h=>(A h).2)⟩
  rw [yV (by simpa) (by simp),←zo p0.le]
  exact le_of_tendsto_of_tendsto ((aecover_closedBall (x:=0) tendsto_id).lintegral_tendsto_of_countably_generated (by fun_prop)) ((yW.tendsto _).comp (t.const_mul za)) ((eventually_ge_atTop 2).mono fun T h=>(A h).1)
end
end A
open A Polynomial
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1:=fun m k hm hk q hq d hc ξ h _ ψ K H=>by
  subst d
  have t:=kt (by omega) hq hc hk ψ
  rw [yd] at t
  exact im' (by omega) rfl h t fun T hT=>by simpa only [F,mul_sub] using H T hT
