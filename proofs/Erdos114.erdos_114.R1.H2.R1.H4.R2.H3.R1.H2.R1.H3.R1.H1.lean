import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Golf: new short proof of the Cauchy–Crofton limit: counting via countable partitions, local flatness of the level curve, and outer branches z+e(1/z) with e Lipschitz.

open Real renaming sin→za,pi→zb,cos→ze,dist_eq→zm,pi_pos→zs,sin_eq_zero_iff→zx,sin_add_pi→zM,sin_sq_add_cos_sq→zN,coe_toNNReal→zP,volume_Ioc→zU,volume_Icc→zW,norm_eq_abs→z1
open Complex renaming exp→zc,exp_add→zh,norm_exp_ofReal_mul_I→zl,exp_ofReal_mul_I_im→zo,ofReal_add→zp,sub_im→zt,ofReal_pow→zD,im_ofReal_mul→zF,norm_mul_exp_arg_mul_I→zH,abs_re_le_norm→zO,abs_im_le_norm→zR,im_mul_ofReal→zS,norm_of_nonneg→zY,norm_real→zZ,ext→z5,norm_mul_cos_arg→ya,norm_mul_sin_arg→yb,exp_re→yc,exp_im→yd,norm_le_abs_re_add_abs_im→ye,continuous_im→yj,div_ofReal_im→yk,im→yl,im_sum→ym,re_add_im→yn,exp_ne_zero→yo,one_cpow→yr,isOpen_slitPlane→ys,differentiableOn_dslope→yt,cpow_nat_inv_pow→yu,ofReal_neg→yv,exp_nat_mul→yw,exp_eq_exp_iff_exists_int→yx,ofReal_inj→yy,ofReal_ne_zero→yz,ofReal_sub→yA,norm_eq_one_iff→yE,ofReal→yG,ofReal_natCast→yI,exp_ofReal_mul_I_re→yJ,neg_im→yM,exp_neg→yN,exp_pi_mul_I→yO
open ENNReal renaming ofReal→zd,ofReal_mul→zg,ofReal_add→zn,tsum_le_tsum→zq,tsum_mul_left→zB,ofReal_le_ofReal→zC,ofReal_ofNat→zI,ofReal_toReal→zJ,rpow_one→zL,ofReal_add_le→zQ,ofReal_natCast→z3,ofReal_le_ofReal_iff→z4,sum_le_tsum→z7,eq_top_of_forall_nnreal_le→z8,coe_le_coe→z9,ofReal_of_nonpos→yf,ofReal_one→yg,continuous_ofReal→yi,coe_one→yq,natCast_ne_top→yB,add_le_add_iff_right→yC,add_le_add_iff_left→yD,add_ne_top→yF,le_sub_of_add_le_right→yH,ofReal_div_of_pos→yK,le_div_iff_mul_le→yL
open Finset renaming range→zf,sum_congr→zj,sum_le_sum→zA,sum_add_distrib→zG,card_range→z2
open Metric renaming ball→zi,closedBall→zk,mem_closedBall→zE,mem_ball→zK,isClosed_closedBall→zT
open ENat renaming toENNReal_le→zu,toENNReal_add→zX
open Function renaming comp→zv,invFunOn→yp
open TopologicalSpace renaming denseSeq→zy,denseRange_denseSeq→z6,countable_cover_nhdsWithin→yh
open MeasureTheory Set Filter
namespace A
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
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→Set X:=disjointed fun i=>zi (zy X i) (1/(m+1))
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
lemma Db (m i):IsOpen (zi (zy X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zi (zy X i) (1/((m:ℝ)+1))=univ:=by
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
  refine zq fun i=>indicator_apply_le ?_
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
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (zK.1 u).le (zK.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zA fun i a=>?_).trans (z7 _)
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
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←zB]
  refine zq fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [zL] at this
lemma ln {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f):volume (f '' A)≤∫⁻x,N A f x:=by
  rw [←lintegral_indicator_one (sm (a.image k))]
  refine lintegral_mono fun x=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zc (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma Mm {A:Set ℂ} (a:IsSigmaCompact A):Measurable fun x:ℝ×ℝ=>N A (p x.1) x.2:=by
  have:IsSigmaCompact ((univ:Set ℝ)×ˢA):=by
    obtain ⟨K,k,rfl⟩:=a
    rw [prod_iUnion]
    exact isSigmaCompact_iUnion _ fun n=>isSigmaCompact_univ.of_isClosed_subset (isClosed_univ.prod (k n).isClosed) (subset_univ _)
  convert Ml this (continuous_fst.prodMk pc) using 2 with x
  rw [N,N,←(Prod.mk_right_injective x.1).encard_image]
  congr 2
  ext ⟨y,z⟩
  constructor
  · rintro ⟨z,h,e⟩
    cases e
    exact ⟨⟨trivial,h.1⟩,Prod.ext rfl h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨z,⟨h.2,rfl⟩,rfl⟩
lemma sn (a:ℝ):∫⁻θ in Icc 0 zb,zd |za (θ+a)|=2:=by
  rw [←ofReal_integral_eq_lintegral_ofReal ((by fun_prop:Continuous fun θ=>|za (θ+a)|).integrableOn_Icc) (.of_forall fun _=>abs_nonneg _),integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zs.le,intervalIntegral.integral_comp_add_right fun x=>|za x|,zero_add,add_comm,(show Function.Periodic (fun x=>|za x|) zb from fun x=>by simp [zM]).intervalIntegral_add_eq a 0,zero_add,intervalIntegral.integral_congr (g:=za) fun x h=>by
    rw [uIcc_of_le zs.le] at h
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc h),integral_sin]
  norm_num
lemma lp {A:Set ℂ} {c:ℂ} {ε:ℝ} (hc:‖c‖=1) (h:∀x∈A,∀y∈A,|(c*(x-y)).im|≤ε*‖x-y‖) (θ:ℝ) {x y} (hx:x∈A) (hy:y∈A):|p θ x-p θ y|≤(|za (θ+c.arg)|+ε)*‖x-y‖∧(|za (θ+c.arg)|-2*ε)*‖x-y‖≤|p θ x-p θ y|:=by
  have b:=h x hx y hy
  have f:p θ x-p θ y=ze (θ+c.arg)*(c*(x-y)).im-za (θ+c.arg)*(c*(x-y)).re:=by
    have u:=ya c
    have v:=yb c
    rw [hc,one_mul] at u v
    rw [p,p,←zt,←mul_sub]
    generalize x-y=z
    simp [yc,yd,Real.sin_add,Real.cos_add,←u,←v]
    linear_combination -(ze θ*z.im-za θ*z.re)*zN c.arg
  have n:‖c*(x-y)‖=‖x-y‖:=by rw [norm_mul,hc,one_mul]
  have u:=zO (c*(x-y))
  have v:=ye (c*(x-y))
  rw [n] at u v
  have s0:=abs_nonneg (za (θ+c.arg))
  have s1:=Real.abs_sin_le_one (θ+c.arg)
  have c0:=abs_nonneg (ze (θ+c.arg))
  have c1:=Real.abs_cos_le_one (θ+c.arg)
  have g:=abs_add_le (ze (θ+c.arg)*(c*(x-y)).im) (-(za (θ+c.arg)*(c*(x-y)).re))
  have g':=abs_sub_abs_le_abs_sub (za (θ+c.arg)*(c*(x-y)).re) (ze (θ+c.arg)*(c*(x-y)).im)
  rw [abs_neg,←sub_eq_add_neg] at g
  rw [abs_sub_comm] at g'
  rw [f]
  simp only [abs_mul] at g g'
  generalize |(c*(x-y)).im|=I at *
  generalize |(c*(x-y)).re|=R at *
  generalize |za (θ+c.arg)|=S at *
  generalize |ze (θ+c.arg)|=C at *
  have d:=norm_nonneg (x-y)
  constructor<;>nlinarith [d]
lemma lb {A:Set ℂ} (a:IsSigmaCompact A) (θ) {t:ℝ} (h:∀x∈A,∀y∈A,t*‖x-y‖≤|p θ x-p θ y|):zd t*μH[1] A≤∫⁻x,N A (p θ) x:=by
  rcases le_or_gt t 0 with t0|t0
  · simp [yf t0]
  refine le_trans ?_ (ln a (pd θ))
  have:AntilipschitzWith (t⁻¹).toNNReal fun x:A=>p θ x:=.of_le_mul_dist fun x y=>by
    rw [zP _ (by positivity),inv_mul_eq_div,le_div_iff₀' t0,zm,Subtype.dist_eq,dist_eq_norm]
    exact h x x.2 y y.2
  have:=this.le_hausdorffMeasure_image (d:=1) zero_le_one univ
  rw [zL,hausdorffMeasure_real,←isometry_subtype_coe.hausdorffMeasure_image (.inl zero_le_one),image_univ,image_univ,Subtype.range_coe] at this
  refine (mul_le_mul_right this _).trans_eq ?_
  rw [←mul_assoc,←zd,←zg t0.le,mul_inv_cancel₀ t0.ne',yg,one_mul]
  congr 1
  ext;simp
lemma lc {A:Set ℂ} (a:IsSigmaCompact A) {c:ℂ} {ε:ℝ} (e:0≤ε) (hc:‖c‖=1) (h:∀x∈A,∀y∈A,|(c*(x-y)).im|≤ε*‖x-y‖):(2-zd (2*ε*zb))*μH[1] A≤∫⁻θ in Icc 0 zb,∫⁻x,N A (p θ) x∧∫⁻θ in Icc 0 zb,∫⁻x,N A (p θ) x≤(2+zd (2*ε*zb))*μH[1] A:=by
  have q (t:ℝ):∫⁻_ in Icc 0 zb,zd t=zd t*zd zb:=by simp
  have m (t:ℝ):Measurable fun θ:ℝ=>zd (|za (θ+c.arg)|+t):=by fun_prop
  constructor
  · refine le_trans ?_ (lintegral_mono fun θ=>lb a θ fun x hx y hy=>(lp hc h θ hx hy).2)
    simp_rw [sub_eq_add_neg]
    rw [lintegral_mul_const _ (m _)]
    refine mul_le_mul_left (tsub_le_iff_right.2 ?_) _
    rw [←sn c.arg,zg (by positivity),←q,←lintegral_add_left (m _)]
    exact lintegral_mono fun θ=>(zC (by linarith)).trans zQ
  · refine (lintegral_mono fun θ=>ei a (pd θ) (K:=(|za (θ+c.arg)|+ε).toNNReal) (.of_dist_le_mul fun x hx y hy=>?_)).trans ?_
    · rw [zP _ (by positivity),zm,dist_eq_norm]
      exact (lp hc h θ hx hy).1
    · refine (lintegral_mul_const _ (m _)).trans_le (mul_le_mul_left ?_ _)
      rw [←sn c.arg,zg (by positivity),←q,←lintegral_add_right _ measurable_const]
      exact lintegral_mono fun θ=>zQ.trans (add_le_add_right (zC (by linarith)) _)
theorem cr {A:Set ℂ} (a:IsSigmaCompact A) (h:∀z∈A,∀ε>0,∃c:ℂ,‖c‖=1∧∃V,IsOpen V∧z∈V∧∀x∈A∩V,∀y∈A∩V,|(c*(x-y)).im|≤ε*‖x-y‖):∫⁻θ in Icc 0 zb,∫⁻x,N A (p θ) x=2*μH[1] A:=by
  have k (e:ℝ) (e0:0 < e):(2-zd e)*μH[1] A≤∫⁻θ in Icc 0 zb,∫⁻x,N A (p θ) x∧∫⁻θ in Icc 0 zb,∫⁻x,N A (p θ) x≤(2+zd e)*μH[1] A:=by
    rcases A.eq_empty_or_nonempty with rfl|⟨z0,hz0⟩
    · simp [N]
    choose! c hc V hV zV g using fun z hz=>h z hz (e/(2*zb)) (by positivity)
    obtain ⟨t,tA,t1,t2⟩:=yh (s:=A) (f:=V) fun z hz=>mem_nhdsWithin_of_mem_nhds ((hV z hz).mem_nhds (zV z hz))
    obtain ⟨f,rfl⟩:=t1.exists_eq_range (by
      obtain ⟨i,j,_⟩:=mem_iUnion₂.1 (t2 hz0)
      exact ⟨i,j⟩)
    rw [biUnion_range] at t2
    have v i:=hV _ (tA ⟨i,rfl⟩)
    have l i:=lc (s3 a v i) (ε:=e/(2*zb)) (by positivity) (hc _ (tA ⟨i,rfl⟩)) fun x hx y hy=>g _ (tA ⟨i,rfl⟩) x ⟨hx.1,disjointed_subset (fun i=>V (f i)) i hx.2⟩ y ⟨hy.1,disjointed_subset (fun i=>V (f i)) i hy.2⟩
    rw [show 2*(e/(2*zb))*zb=e by field_simp] at l
    simp_rw [N2 a v t2 (pd _)]
    simp_rw [lintegral_tsum fun i=>(Ml (s3 a v i) (pd _)).aemeasurable]
    rw [lintegral_tsum fun i=>(Mm (s3 a v i)).lintegral_prod_right'.aemeasurable,H2 a v t2,←zB,←zB]
    exact ⟨zq fun i=>(l i).1,zq fun i=>(l i).2⟩
  have o:Tendsto (fun e:ℝ=>zd e) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
    simpa using (yi.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · have:=ENNReal.Tendsto.mul_const (b:=μH[1] A) (o.const_add 2) (.inl (by simp))
    rw [add_zero] at this
    exact ge_of_tendsto this (eventually_mem_nhdsWithin.mono fun e h=>(k e h).2)
  · have:=ENNReal.Tendsto.mul_const (b:=μH[1] A) (ENNReal.Tendsto.sub (tendsto_const_nhds (x:=2)) o (.inl (by simp))) (.inl (by simp))
    rw [tsub_zero] at this
    exact le_of_tendsto this (eventually_mem_nhdsWithin.mono fun e h=>(k e h).1)
open Polynomial
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (yj.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
lemma Nm {A B:Set ℂ} (h:A⊆B) (f:ℂ→ℝ) (x):N A f x≤N B f x:=zu.2 (encard_le_encard fun _ a=>⟨h a.1,a.2⟩)
lemma cS {G:ℂ[X]} (g:G.derivative≠0) (r):∫⁻θ in Icc 0 zb,∫⁻x,N (S G r) (p θ) x=2*μH[1] (S G r):=by
  have f:=G.derivative.rootSet_finite ℂ
  have e:S G r∩{z|G.derivative.eval z≠0}=S G r\G.derivative.rootSet ℂ:=by
    ext z
    simp [mem_rootSet,g]
  have a:=cr (s2 (cv (Sc G r)) (isOpen_ne_fun G.derivative.continuous continuous_const:IsOpen {z|G.derivative.eval z≠0})) fun z hz ε e=>by
    have d:=norm_pos_iff.2 hz.2
    refine ⟨G.derivative.eval z/‖G.derivative.eval z‖,by simp [d.ne'],?_⟩
    have:=(G.hasStrictDerivAt z).hasStrictFDerivAt.isLittleO.def (mul_pos e d)
    rw [nhds_prod_eq] at this
    obtain ⟨V,v,h⟩:=eventually_prod_self_iff'.1 this
    obtain ⟨W,w,o,zw⟩:=mem_nhds_iff.1 v
    refine ⟨W,o,zw,fun x hx y hy=>?_⟩
    have:=(zR _).trans (h x (w hx.2) y (w hy.2))
    rw [zt,zt,hx.1.1.1,hy.1.1.1,sub_zero,zero_sub,abs_neg,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm (x-y)] at this
    rw [div_mul_eq_mul_div,yk,abs_div,abs_norm,div_le_iff₀ d]
    linarith
  have:=Measure.nullSingletonClass_hausdorff ℂ one_pos
  rw [e,measure_sdiff_null (f.countable.measure_zero _)] at a
  rw [←a]
  refine lintegral_congr fun θ=>lintegral_congr_ae ?_
  filter_upwards [(f.image (p θ)).countable.ae_notMem volume] with x hx
  rw [N,N]
  congr 2
  ext z
  simp only [mem_ofPred_eq,Set.mem_sdiff]
  exact ⟨fun h=>⟨⟨h.1,fun k=>hx ⟨z,k,h.2⟩⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange yl (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,ym]
  refine zj rfl fun i _=>?_
  rw [jc,←zD,zS]
lemma nk {G:ℂ[X]} {θ h:ℝ} {T:ℝ[X]} (e:T=J (taylor (h*Complex.I) (G.comp (C (zc (θ*Complex.I))*X)))) (T0:T≠0):N (W G) (p θ) h≤T.roots.card:=by
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,yn,←mul_assoc,←zh]
      simp
    refine ⟨_,?_,E⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,e,je,taylor_eval,eval_comp,eval_mul,eval_C,eval_X,E,a]
  have:=((encard_le_encard k).trans (encard_image_le _ _)).trans_eq (encard_coe_eq_coe_finsetCard _)
  rw [N]
  exact_mod_cast zu.2 (this.trans (Nat.cast_le.2 T.roots.toFinset_card_le))
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤G.natDegree:=by
  set F:=G.comp (C (zc (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zc (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (yo _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  exact (nk rfl T0).trans (Nat.cast_le.2 (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d))))
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zd (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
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
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘yp τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zv,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,zm,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((zk (σ*M) (c/M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator zT.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(zk (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zT.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,zU]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,zW,yq,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zn (by positivity) (by linarith),←zn (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zC ?_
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
        · rw [←le ⟨s,a.1.1,rfl⟩,zv,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=zu.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [zX] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast zu.2 this
    refine o.trans ?_
    by_cases q:σ*R<h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M<s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=zk (σ*M) (c/M)) (by
        rw [zE,zm,abs_le]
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
    · rw [indicator_of_mem (s:=zk (σ*M) (c/M)) (by
        rw [zE,zm,abs_le]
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
      rw [zv,←le ⟨s,this,rfl⟩,zv,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zd (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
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
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zi 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,yr]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (ys.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((yt ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,yu _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zi 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤r∧1/ρ<r∧2*K≤r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zi 0 ρ:=by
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
  · have o {z} (h:z∈zk w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [zE.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (zk w 1) (1/2):=fun z a y c=>by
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
def ph (β:ℝ) (n k:ℕ):ℝ:=(zb*k-β)/n
lemma pe (θ s a:ℝ):p θ (s*zc (a*Complex.I))=s*za (a-θ):=by
  rw [p,mul_left_comm,←zh,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zF,zo]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(zR _).trans_eq (by rw [norm_mul,←yv,zl,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,zt]
lemma ex (a:ℝ) (n:ℕ):zc (a*Complex.I)^n=zc ((n*a:ℝ)*Complex.I):=by
  rw [←yw]
  push_cast
  ring_nf
def P (σ R:ℝ):Set ℝ:={h|0<σ*h∧σ*h≤σ*(σ*R)}
lemma vP {σ:ℝ} (s:σ≠0) (R:ℝ):MeasurableSet (P σ R)∧volume (P σ R)=zd (|σ| *R):=by
  rcases s.lt_or_gt with s|s
  · rw [show P σ R=Ico (σ*R) 0 by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_left_of_neg s]
      exact ⟨fun a=>⟨a.2,(neg_iff_neg_of_mul_pos a.1).1 s⟩,fun a=>⟨mul_pos_of_neg_of_neg s a.2,a.1⟩⟩,Real.volume_Ico,abs_of_neg s,zero_sub,neg_mul]
    exact ⟨measurableSet_Ico,rfl⟩
  · rw [show P σ R=Ioc 0 (σ*R) by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],zU,abs_of_pos s,sub_zero]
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
  rw [←zG,zj rfl fun k _=>e k,Finset.sum_range_add,←zG,zj rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zc (a*Complex.I)=zc (b*Complex.I)↔∃m:ℤ,a=b+m*(2*zb):=by
  rw [yx]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*zb*Complex.I)=((b+m*(2*zb):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yy]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖<r→‖G.eval z‖≤R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈zf (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zc (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=zb*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R<s) (k:ℕ):‖(s:ℂ)*zc (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zl,mul_one,zY (R0.trans a).le]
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
      rw [b,norm_mul,zl,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=zH w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zh,←add_mul,←zp,←zD,zF,zo,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zx] at a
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
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zh,←add_mul,←zp,add_sub_cancel,←zD,zF,zo,mul_comm zb,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R<s) (c:R<t) (j k:Fin (n+n)) (o:Z (s*zc (ph β n j*Complex.I))=Z (t*zc (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (yz.2 (R0.trans a).ne') o)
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
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,zX,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zj rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zl,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zc (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im=za (β+G.natDegree*θ):=by
  rw [b,ex,←zh,←add_mul,←zp,zo]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:za (β+n*θ)≠0) (k):za (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zx.1 h
  refine zx.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) (c1:G.coeff (G.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀θ,za (β+G.natDegree*θ)≠0→
  (∫⁻h,(G.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^G.natDegree)) (p θ) h)≤∑k∈zf (G.natDegree+G.natDegree),zd (|za (ph β G.natDegree k-θ)| *R)+zd (c/R)∧∑k∈zf (G.natDegree+G.natDegree),zd (|za (ph β G.natDegree k-θ)| *R)≤(∫⁻h,(G.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^G.natDegree)) (p θ) h)+zd (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn G.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(G.natDegree+G.natDegree)*(5*(8*K+1)),by positivity,fun R hR θ H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤R∧2*r≤R∧B≤R:=by simpa using hR
  have R0:=one_pos.trans_le R1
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
    have:‖Y k s‖=s:=by rw [norm_mul,zl,mul_one,zY (R0.trans a).le]
    exact ⟨by rwa [this],this⟩
  have σ0:=se n0 H
  have dd {k s} (a:s>R):p θ (Z (Y k s))-za (ph β n k-θ)*s=-p θ (e (Z (Y k s))⁻¹)∧r≤‖Z (Y k s)‖∧s≤2*‖Z (Y k s)‖:=by
    obtain ⟨o,q⟩:=zr _ (nn a k).1
    have:=(w1 _ o).2.2
    rw [q,(nn a k).2] at this
    refine ⟨?_,o,this⟩
    rw [mul_comm,←pe,←neg_sub,←ps,neg_inj]
    congr 1
    linear_combination -q
  have r k:=r1 (c:=8*K+1) (d:=fun s=>p θ (Z (Y k s))-za (ph β n k-θ)*s) (by positivity) R0 (σ0 k) (fun s a=>by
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
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zl,mul_one,←yA,zZ,z1] at q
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
  have σm k:Measurable ((P (za (ph β n k-θ)) R).indicator (1:ℝ→ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈zf (n+n),E k h≤zd ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [z2,nsmul_eq_mul,←z3,←zg (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈zf (n+n),(P (za (ph β n k-θ)) R).indicator 1 h=∑k∈zf (n+n),zd (|za (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zj rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈zf (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈zf (n+n),(P (za (ph β n k-θ)) R).indicator 1 h+∑k∈zf (n+n),E k h∧∑k∈zf (n+n),(P (za (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈zf (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zM,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤n)
    have t1:=zA fun k (_:k∈zf (n+n))=>(Eh k h).1
    have t2:=zA fun k (_:k∈zf (n+n))=>(Eh k h).2
    rw [zG] at t1 t2
    have fn:=yB n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (yC (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (yD (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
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
def B (G:ℂ[X]):ENNReal:=∫⁻θ in Icc 0 zb,∫⁻h,(G.natDegree-N (W G) (p θ) h)
theorem T {G:ℂ[X]} (n0:G.natDegree≠0) (b:‖G.leadingCoeff‖=1) (c1:G.coeff (G.natDegree-1)=0):B G≠⊤∧Tendsto (fun R:ℝ=>2*G.natDegree*R-(μH[1] (S G (R^G.natDegree))).toReal) atTop (nhds ((B G).toReal/2)):=by
  obtain ⟨β,b⟩:=(yE _).1 b
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b.symm c1
  rw [B]
  set n:=G.natDegree
  set a:ℝ→ENNReal:=fun θ=>∫⁻h,(n-N (W G) (p θ) h)
  set A:=∫⁻θ in Icc 0 zb,a θ
  have ae:∀ᵐθ∂volume.restrict (Icc 0 zb),za (β+n*θ)≠0:=by
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*zb-β)/n).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zx.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have q {R:ℝ} (hR:R≥R0):A+2*μH[1] (S G (R^n))≤zd (4*n*R)+zd (c*zb/R)∧zd (4*n*R)≤A+2*μH[1] (S G (R^n))+zd (c*zb/R):=by
    have p0:=r0.trans_le hR
    have s:=cS (G:=G) (fun h=>n0 (derivative_eq_zero.1 h)) (R^n)
    have m:Measurable fun θ=>∫⁻h,N (S G (R^n)) (p θ) h:=(Mm (cv (Sc G _))).lintegral_prod_right'
    have k:∫⁻_ in Icc 0 zb,zd (c/R)=zd (c*zb/R):=by
      rw [setLIntegral_const,zW,sub_zero,←zg (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 zb,∑k∈zf (n+n),zd (|za (ph β n k-θ)| *R)=zd (4*n*R):=by
      rw [lintegral_finsetSum _ fun k _=>by fun_prop,zj rfl (g:=fun _=>2*zd R) fun k _=>?_]
      · rw [Finset.sum_const,z2,nsmul_eq_mul,←z3,←zI,←zg (by simp),←zg (by positivity)]
        push_cast
        ring_nf
      · rw [←sn (-ph β n k),←lintegral_mul_const _ (by fun_prop)]
        refine lintegral_congr fun θ=>?_
        rw [←zg (abs_nonneg _),←abs_neg,←Real.sin_neg]
        ring_nf
    rw [←s,←j,←k,←lintegral_add_right _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR θ o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR θ o).2)⟩
  have f {R:ℝ} (hR:R≥R0):A≠⊤∧μH[1] (S G (R^n))≠⊤:=by
    have:=ne_top_of_le_ne_top (by finiteness) (q hR).1
    rw [yF] at this
    exact ⟨this.1,fun h=>this.2 (by simp [h])⟩
  refine ⟨(f le_rfl).1,?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c*zb/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with R hR
  obtain ⟨u,v⟩:=f hR
  have p0:=r0.trans_le hR
  have k:=q hR
  rw [←zJ u,←zJ v,←zI,←zg (by simp),←zn (by positivity) (by positivity),←zn (by positivity) (by positivity),←zn (by positivity) (by positivity),z4 (by positivity),z4 (by positivity)] at k
  have:0≤c*zb/R:=by positivity
  rw [norm_norm,z1,abs_le]
  constructor<;>linarith
lemma Se (G:ℂ[X]) (r:ℝ) (z:ℂ):z∈S G r↔∃t∈Icc (-r) r,G.eval z=(t:ℝ):=by
  constructor
  · intro a
    exact ⟨(G.eval z).re,abs_le.1 ((zO _).trans a.2),z5 rfl a.1⟩
  · rintro ⟨t,a,e⟩
    rw [S,mem_ofPred_eq,e,zZ]
    exact ⟨rfl,abs_le.2 a⟩
lemma tl {F:ℂ[X]} {n:ℕ} (m:F.Monic) (d:F.natDegree=n) (n0:n≠0) (c:F.coeff (n-1)=0):Tendsto (fun R:ℝ=>2*(n:ℝ)*R-(μH[1] (F.eval⁻¹'(yG '' Icc (-(R^n)) (R^n)))).toReal) atTop (nhds ((B F).toReal/2))∧B F≠⊤:=by
  subst d
  have:=T n0 (by simp [m.leadingCoeff]) c
  refine ⟨this.2.congr fun R=>?_,this.1⟩
  congr 4
  ext z
  simp only [Se,mem_preimage,mem_image,eq_comm]
lemma db {F:ℂ[X]} {n:ℕ} (d:F.natDegree=n+2) {θ h:ℝ} (b:N (W F) (p θ) h≤n):(2:ENNReal)≤F.natDegree-N (W F) (p θ) h:=by
  refine yH (ne_top_of_le_ne_top (by simp) b) ((add_le_add_right b _).trans_eq ?_)
  rw [d]
  push_cast
  ring
lemma cd {q:ℝ[X]} {a b c d:ℝ} (e:q=C a*X^3+C b*X^2+C c*X+C d) (h:q=0∨2≤q.roots.card):0≤b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d:=by
  rcases h with h|h
  · have k n:=congrArg (coeff · n) (h.symm.trans e)
    simp only [coeff_zero,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at k
    have k0:=k 0
    have k1:=k 1
    have k2:=k 2
    have k3:=k 3
    norm_num at k0 k1 k2 k3
    simp [←k0,←k1,←k2,←k3]
  have q0:q≠0:=fun o=>by simp [o] at h
  obtain ⟨l,k⟩:=Quot.exists_rep q.roots
  rcases l with _|⟨x,_|⟨y,t⟩⟩
  · simp [←k] at h
  · simp [←k] at h
  obtain ⟨L,l⟩:=(Multiset.prod_X_sub_C_dvd_iff_le_roots q0 {x,y}).2 (k ▸ Multiset.le_iff_exists_add.2 ⟨(t:Multiset ℝ),rfl⟩)
  have g:L.natDegree≤1:=by
    have:=congrArg natDegree l
    have L0:L≠0:=fun h=>q0 (by simp [l,h])
    simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton] at this
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) L0,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C,e] at this
    have:(C a*X^3+C b*X^2+C c*X+C d).natDegree≤3:=natDegree_cubic_le
    omega
  obtain ⟨u,v,rfl⟩:=exists_eq_X_add_C_of_natDegree_le_one g
  have o:C a*X^3+C b*X^2+C c*X+C d=C u*X^3+C (v-(x+y)*u)*X^2+C (x*y*u-(x+y)*v)*X+C (x*y*v):=by
    rw [←e,l]
    simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,C_sub,C_mul,C_add]
    ring
  have k n:=congrArg (coeff · n) o
  have k0:=k 0
  have k1:=k 1
  have k2:=k 2
  have k3:=k 3
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at k0 k1 k2 k3
  norm_num at k0 k1 k2 k3
  rw [k0,k1,k2,k3]
  refine (sq_nonneg ((x-y)*(u*x+v)*(u*y+v))).trans_eq ?_
  ring
lemma kb {F:ℂ[X]} (m:F.Monic) (d:F.natDegree=5) (c4:F.coeff 4=0) {θ h f g a b:ℝ} (e3:3*F.coeff 3/10=f*zc (a*Complex.I)) (e2:F.coeff 2/10=g*zc (b*Complex.I)) (H:¬N (W F) (p θ) h≤(3:ℕ)):(3*h*ze (5*θ))^2*(-3*h^2*za (5*θ)+f*za (3*θ+a))^2-4*za (5*θ)*(-3*h^2*za (5*θ)+f*za (3*θ+a))^3-4*(3*h*ze (5*θ))^3*(-h^3*ze (5*θ)+h*f*ze (3*θ+a)+g*za (2*θ+b))-27*za (5*θ)^2*(-h^3*ze (5*θ)+h*f*ze (3*θ+a)+g*za (2*θ+b))^2+18*za (5*θ)*(3*h*ze (5*θ))*(-3*h^2*za (5*θ)+f*za (3*θ+a))*(-h^3*ze (5*θ)+h*f*ze (3*θ+a)+g*za (2*θ+b))≥0:=by
  set e:=zc (θ*Complex.I) with he
  have q:F=X^5+C (F.coeff 3)*X^3+C (F.coeff 2)*X^2+C (F.coeff 1)*X+C (F.coeff 0):=by
    have l:F.coeff 5=1:=d ▸ m
    conv_lhs=>rw [F.as_sum_range_C_mul_X_pow,d]
    simp [Finset.sum_range_succ,c4,l]
    ring
  set T:=J (taylor (h*Complex.I) (F.comp (C e*X))) with hT
  have jD (P:ℂ[X]):derivative (J P)=J (derivative P):=by
    ext k
    rw [coeff_derivative,jc,jc,coeff_derivative,←Nat.cast_add_one,←Nat.cast_add_one,←yI,zS]
  have D:derivative (derivative T)=C (20*za (5*θ))*X^3+C (20*(3*h*ze (5*θ)))*X^2+C (20*(-3*h^2*za (5*θ)+f*za (3*θ+a)))*X+C (20*(-h^3*ze (5*θ)+h*f*ze (3*θ+a)+g*za (2*θ+b))):=by
    refine Polynomial.funext fun x=>?_
    have o:derivative (derivative (taylor (h*Complex.I) (F.comp (C e*X))))=taylor (h*Complex.I) (derivative (derivative (F.comp (C e*X)))):=by simp [taylor_apply,derivative_comp]
    rw [jD,jD,je,o,taylor_eval,q]
    have E (n:ℕ) (t:ℝ):e^n*zc (t*Complex.I)=⟨ze (n*θ+t),za (n*θ+t)⟩:=by
      rw [ex,←zh,←add_mul,←zp]
      exact z5 (yJ _) (zo _)
    have E5:=E 5 0
    have E3:=E 3 a
    have E2:=E 2 b
    norm_num at E5 E3 E2
    have o:eval (x+h*Complex.I) (derivative (derivative ((X^5+C (F.coeff 3)*X^3+C (F.coeff 2)*X^2+C (F.coeff 1)*X+C (F.coeff 0)).comp (C e*X))))=20*(e^5*(x+h*Complex.I)^3+f*(e^3*zc (a*Complex.I))*(x+h*Complex.I)+g*(e^2*zc (b*Complex.I))):=by
      simp [derivative_pow]
      linear_combination 20*e^3*(x+h*Complex.I)*e3+20*e^2*e2
    rw [o,E5,E3,E2]
    simp [pow_succ]
    ring
  refine nonneg_of_mul_nonneg_right ((cd D ?_).trans_eq (by ring)) (by norm_num:(0:ℝ)<20^4)
  by_cases T0:T=0
  · simp [T0]
  have:3<T.roots.card:=not_le.1 fun o=>H ((nk hT T0).trans (Nat.cast_le.2 o))
  have a1:=card_roots_le_derivative T
  have a2:=card_roots_le_derivative (derivative T)
  exact .inr (by omega)
lemma pr {f:ℝ→ENNReal} (h:Function.Periodic f zb) (a:ℝ):∫⁻x in Icc 0 zb,f (x+a)=∫⁻x in Icc 0 zb,f x:=by
  have:VAddInvariantMeasure (AddSubgroup.zmultiples zb) ℝ volume:=⟨fun c s _=>measure_preimage_add _ _ _⟩
  have H:=IsAddFundamentalDomain.setLIntegral_eq (isAddFundamentalDomain_Ioc zs a volume) (isAddFundamentalDomain_Ioc zs 0 volume) f h.map_vadd_zmultiples
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,zero_add] at *
  have k:=(measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight a) f (Ioc a (a+zb))
  rw [preimage_add_const_Ioc,sub_self,add_sub_cancel_left] at k
  rw [←H,k]
end
end A
open A Polynomial
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1.H1:=fun F m d c=>by
  intro A Z α β f g
  have t:=tl m d (by simp) c
  refine le_of_le_of_eq ?_ (congrArg _ t.1.limUnder_eq.symm)
  rw [yK two_pos,zJ t.2,zI,yL (by simp) (by simp),mul_comm,B,←pr (f:=fun θ=>∫⁻h,(F.natDegree-N (W F) (p θ) h)) (fun θ=>?_) (A.arg/2),←lintegral_const_mul' _ _ (by simp)]
  · refine lintegral_mono fun θ=>?_
    simp only
    rw [←lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun h=>?_
    simp only
    split_ifs with b
    · rw [mul_one]
      refine db (n:=3) d (by_contra fun k=>?_)
      have:=kb m d c (zH A).symm (zH Z).symm k
      rw [show 5*(θ+A.arg/2)=5*θ+α by simp only [α];ring,show 3*(θ+A.arg/2)+A.arg=3*θ+α by simp only [α];ring,show 2*(θ+A.arg/2)+Z.arg=2*θ+α+β by simp only [α,β];ring] at this
      have w:2*θ=5*θ+α-(3*θ+α):=by ring
      have p:=zN (5*θ+α)
      rw [congrArg za w,congrArg ze w,Real.sin_sub,Real.cos_sub] at b
      refine b.not_ge ?_
      generalize za (5*θ+α)=S,ze (5*θ+α)=K,za (3*θ+α)=s,ze (3*θ+α)=c,za (2*θ+α+β)=V at *
      linear_combination this/27+(36*s^2*f^2*h^2+108*S^2*h^6-108*S*s*f*h^4+108*K^2*h^6-108*K*c*f*h^4-108*K*g*h^3*V+108*h^6)/27*p
    · simp
  · beta_reduce
    rw [←lintegral_neg_eq_self]
    have w z:p (θ+zb) z=-p θ z:=by
      rw [p,p,←yM,←neg_mul]
      congr 2
      rw [zp,neg_add,add_mul,zh,neg_mul (zb:ℂ),yN,yO]
      simp
    simp only [N,w,neg_inj]
