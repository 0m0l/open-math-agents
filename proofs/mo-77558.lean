import OMAStatements.S_mo_77558
import Mathlib
namespace MO77558
open OMA.S_mo_77558 Manifold Bundle MeasureTheory Set Filter Metric
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology Matrix
abbrev Md:=Model
abbrev cA (m:ℕ) {M:Type} [TopologicalSpace M] [ChartedSpace (Model m) M] (p:M):=chartAt (Model m) p
abbrev eS:=@EuclideanSpace.single
abbrev TSp:=@TangentSpace
abbrev pJ {m:ℕ} (i:Fin m):Model m →L[ℝ] ℝ:=PiLp.proj (2:ℝ≥0∞) (fun _:Fin m=>ℝ) i
abbrev ICRB:=@IsContMDiffRiemannianBundle
abbrev IRM:=@IsRiemannianManifold
abbrev RBn:=@RiemannianBundle
abbrev CSp:=@ChartedSpace
abbrev IMn:=@IsManifold
abbrev cFs:=@ContinuousLinearMap.fst
abbrev cSn:=@ContinuousLinearMap.snd
abbrev cId:=@ContinuousLinearMap.id
abbrev cCa:=@ContinuousLinearMap.comp_apply
abbrev oTa:=@OpenPartialHomeomorph.trans_apply
abbrev oSs:=@OpenPartialHomeomorph.symm_symm
abbrev sCg:=@Finset.sum_congr
abbrev sCm:=@Finset.sum_comm
abbrev mSm:=@Finset.mul_sum
abbrev sMl:=@Finset.sum_mul
abbrev sAd:=@Finset.sum_add_distrib
abbrev sSb:=@Finset.sum_sub_distrib
abbrev sNg:=@Finset.sum_neg_distrib
abbrev sDv:=@Finset.sum_div
abbrev sCz:=@Finset.sum_const_zero
abbrev sAp:=@Finset.sum_apply
abbrev sLs:=@Finset.sum_le_sum
abbrev sNn:=@Finset.sum_nonneg
abbrev pCg:=@Finset.prod_congr
abbrev mAp:=@Matrix.mul_apply
abbrev tAp:=@Matrix.transpose_apply
abbrev oAp:=@Matrix.one_apply
abbrev dMl:=@Matrix.det_mul
abbrev dOn:=@Matrix.det_one
abbrev dTrM:=@Matrix.det_transpose
abbrev mAs:=@Matrix.mul_assoc
abbrev mCS:=@mem_chart_source
abbrev mCT:=@mem_chart_target
abbrev mNw:=@mem_nhdsWithin_iff_exists_mem_nhds_inter
abbrev mlL:=@mul_le_mul_of_nonneg_left
abbrev mlR:=@mul_le_mul_of_nonneg_right
abbrev mLtL:=@mul_lt_mul_of_pos_left
abbrev mLtR:=@mul_lt_mul_of_pos_right
abbrev mnL:=@min_le_left
abbrev mnR:=@min_le_right
abbrev mxL:=@le_max_left
abbrev mxR:=@le_max_right
abbrev lMn:=@le_min
abbrev mXl:=@max_le
abbrev ltM:=@lt_min
abbrev lLL:=@lt_of_lt_of_le
abbrev lEL:=@lt_of_le_of_lt
abbrev dEn:=@dist_eq_norm
abbrev nGr:=@norm_le_gronwallBound_of_norm_deriv_right_le
abbrev rNa:=@Real.norm_eq_abs
abbrev rDe:=@Real.dist_eq
abbrev nSm:=@norm_smul
abbrev sEm:=@smul_eq_mul
abbrev pSa:=@PiLp.smul_apply
abbrev pAa:=@PiLp.add_apply
abbrev pBa:=@PiLp.sub_apply
abbrev pSg:=@Pi.single_apply
abbrev aOp:=@abs_of_pos
abbrev aOn:=@abs_of_nonneg
abbrev sMn:=@self_mem_nhdsWithin
abbrev nLn:=@nhdsWithin_le_nhds
abbrev iMn:=@Icc_mem_nhds
abbrev oMn:=@Ioo_mem_nhds
abbrev iOm:=@Ioi_mem_nhds
abbrev iIm:=@Iio_mem_nhds
abbrev dTr:=@dist_triangle
abbrev dCm:=@dist_comm
abbrev lAn:=@le_antisymm
abbrev iBl:=@Metric.mem_ball
abbrev iCb:=@Metric.mem_closedBall
abbrev mNi:=@Metric.mem_nhds_iff
abbrev uDI:=@uniqueDiffOn_Icc
abbrev cIc:=@convex_Icc
abbrev cFS:=@continuousOn_finsetSum
abbrev cFP:=@continuousOn_finsetProd
abbrev tFS:=@tendsto_finsetSum
abbrev tCN:=@tendsto_const_nhds
abbrev cAC:=@continuousAt_const
abbrev cOC:=@continuousOn_const
abbrev dAC:=@differentiableAt_const
abbrev hDC:=@hasDerivAt_const
abbrev pNn:=@pow_nonneg
abbrev pPs:=@pow_pos
abbrev qNn:=@sq_nonneg
abbrev mNn:=@mul_nonneg
abbrev mPs:=@mul_pos
abbrev dPs:=@div_pos
abbrev dNn:=@div_nonneg
abbrev hPs:=@half_pos
abbrev sbN:=@sub_nonneg
abbrev sbP:=@sub_pos
abbrev iPs:=@inv_pos
abbrev hFS:=@HasDerivWithinAt.fun_sum
abbrev hAS:=@HasDerivAt.fun_sum
abbrev sIt:=@Set.inter_subset_left
abbrev sIr:=@Set.inter_subset_right
abbrev eAs:=@EuclideanSpace.inner_single_left
abbrev lIm:=@LinearIsometryEquiv.inner_map_map
abbrev cMC:=@contMDiffOn_chart
abbrev cMS:=@contMDiffOn_chart_symm
abbrev cMD:=@contMDiffOn_iff_contDiffOn
abbrev fEa:=@Filter.Eventually.and
abbrev iUn:=@isUnit_iff_ne_zero
abbrev nCp:=@Nat.cast_pos
abbrev nCn:=@Nat.cast_nonneg
abbrev zLt:=@zero_lt_one
abbrev lRf:=@le_rfl
abbrev rSn:=@Real.sqrt_nonneg
abbrev rSp:=@Real.sqrt_pos
abbrev rSq2:=@Real.sq_sqrt
abbrev rSm:=@Real.sqrt_mul
abbrev rSs:=@Real.sqrt_sq
abbrev oRl:=@ENNReal.ofReal_le_ofReal
abbrev oRp:=@ENNReal.ofReal_pos
abbrev oRm:=@ENNReal.ofReal_mul
abbrev oRa:=@ENNReal.ofReal_add
abbrev dLR:=@div_le_div_of_nonneg_right
abbrev aLa:=@add_le_add
abbrev nNn:=@norm_nonneg
abbrev ePs:=@Real.exp_pos
abbrev eLe:=@Real.exp_le_exp
abbrev eAd:=@Real.exp_add
abbrev eNg:=@Real.exp_neg
abbrev eZr:=@Real.exp_zero
abbrev nAl:=@norm_add_le
abbrev nSl:=@norm_sub_le
abbrev nSr:=@norm_sub_rev
abbrev aSc:=@abs_sub_comm
abbrev dNn2:=@dist_nonneg
abbrev oRz:=@ENNReal.ofReal_zero
abbrev oR1:=@ENNReal.ofReal_one
abbrev oRn:=@ENNReal.ofReal_of_nonpos
abbrev cOl:=@ContinuousLinearMap.opNorm_le_bound
abbrev cLo:=@ContinuousLinearMap.le_opNorm
abbrev mMn:=@MeasureTheory.measure_mono
abbrev lMn2:=@MeasureTheory.lintegral_mono
abbrev sLm:=@MeasureTheory.setLIntegral_mono'
abbrev sLc:=@MeasureTheory.setLIntegral_const
abbrev tRl:=@ENNReal.toReal_le_toReal
abbrev oRt:=@ENNReal.ofReal_toReal
abbrev iOb:=@Metric.isOpen_ball
abbrev iCc:=@Metric.isClosed_closedBall
abbrev mIc:=@measurableSet_Icc
abbrev mIo:=@measurableSet_Ioo
abbrev mIi:=@measurableSet_Ioi
abbrev mBl2:=@measurableSet_ball
abbrev sMc:=@Set.mem_Icc
abbrev sMo:=@Set.mem_Ioo
abbrev sMu:=@Set.mem_univ
abbrev fMu:=@Finset.mem_univ
section PureMetricCalculus
variable {m:ℕ}
structure IsRiemMetricOn (g:Md m->Matrix (Fin m) (Fin m) ℝ) (U:Set (Md m)):Prop where
 isOpen:IsOpen U
 contDiff_entry:∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U
 symm:∀ x∈U,(g x).IsSymm
 posDef:∀ x∈U,(g x).PosDef
lemma IsRiemMetricOn.det_pos {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (hg:IsRiemMetricOn g U) {x:Md m} (hx:x∈U):0 < (g x).det := (hg.posDef x hx).det_pos
lemma IsRiemMetricOn.isUnit_det {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (hg:IsRiemMetricOn g U) {x:Md m} (hx:x∈U):IsUnit (g x).det := (hg.det_pos hx).ne'.isUnit
lemma IsRiemMetricOn.mul_inv {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (hg:IsRiemMetricOn g U) {x:Md m} (hx:x∈U):g x*(g x)⁻¹=1 := Matrix.mul_nonsing_inv (g x) (hg.isUnit_det hx)
lemma IsRiemMetricOn.inv_mul {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (hg:IsRiemMetricOn g U) {x:Md m} (hx:x∈U):(g x)⁻¹*g x=1 := Matrix.nonsing_inv_mul (g x) (hg.isUnit_det hx)
lemma IsRiemMetricOn.symm_apply {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (b:IsRiemMetricOn g U) {x:Md m} (a:x∈U) (i j:Fin m) : g x i j=g x j i:=by
 have h:=b.symm x a;have c:(g x)ᵀ j i=g x j i:=congrFun (congrFun h j) i;simpa using c
lemma IsRiemMetricOn.inv_symm_apply {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (b:IsRiemMetricOn g U) {x:Md m} (a:x∈U) (i j:Fin m) : (g x)⁻¹ i j=(g x)⁻¹ j i:=by
 have h:((g x)⁻¹)ᵀ=(g x)⁻¹:=by rw[Matrix.transpose_nonsing_inv,b.symm x a]
 have c:((g x)⁻¹)ᵀ j i=(g x)⁻¹ j i:=congrFun (congrFun h j) i;simpa using c
lemma yA {ι:Type*} (s:Finset ι) {f:ι->Md m->ℝ}
  {U:Set (Md m)} (b:∀ i∈s,ContDiffOn ℝ ∞ (f i) U) :
  ContDiffOn ℝ ∞ (fun x=>∏ i∈s,f i x) U:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (contDiffOn_const (c:=(1:ℝ)))
 | insert a s ha ih =>
  simp_rw[Finset.prod_insert ha];exact (b a (Finset.mem_insert_self a s)).mul
   (ih fun i d=>b i (Finset.mem_insert_of_mem d))
lemma IsRiemMetricOn.contDiffOn_inv_entry {g:Md m->Matrix (Fin m) (Fin m) ℝ}
  {U:Set (Md m)} (a:IsRiemMetricOn g U) (i j:Fin m) :
  ContDiffOn ℝ ∞ (fun x=>(g x)⁻¹ i j) U:=by
 have b:ContDiffOn ℝ ∞ (fun x=>(g x).det) U:=by
  refine ContDiffOn.congr ?_ (fun x _=>Matrix.det_apply' (g x))
  refine ContDiffOn.sum fun d _=>ContDiffOn.mul contDiffOn_const ?_
  refine yA Finset.univ fun k _=>a.contDiff_entry (d k) k
 have c:ContDiffOn ℝ ∞ (fun x=>(g x).adjugate i j) U:=by
  refine ContDiffOn.congr ?_ (fun x _=>Matrix.adjugate_apply (g x) i j)
  refine ContDiffOn.congr ?_ (fun x _=>Matrix.det_apply' ((g x).updateRow j (Pi.single i 1)))
  refine ContDiffOn.sum fun d _=>ContDiffOn.mul contDiffOn_const ?_
  refine yA Finset.univ fun k _=>?_
  by_cases hk:d k=j
  · simp only[Matrix.updateRow_apply,hk,ite_true];exact contDiffOn_const
  · simp only[Matrix.updateRow_apply,hk,ite_false];exact a.contDiff_entry (d k) k
 refine ContDiffOn.congr (ContDiffOn.mul (b.inv fun x e=>(a.det_pos e).ne') c) ?_
 intro x _;simp[Matrix.inv_def,sEm]
lemma zb {f₁ a:Md m->ℝ} {x:Md m} (i:Fin m) (h:f₁ =ᶠ[𝓝 x] a) : coordinateDerivative i f₁ x=coordinateDerivative i a x:=by simp only[coordinateDerivative,h.fderiv_eq]
lemma q3 (c:ℝ) (i:Fin m) (x:Md m) : coordinateDerivative i (fun _=>c) x=0:=by simp[coordinateDerivative]
lemma yx {f₁ a:Md m->ℝ} {x:Md m} (i:Fin m) (c:DifferentiableAt ℝ f₁ x) (b:DifferentiableAt ℝ a x) : coordinateDerivative i (fun y=>f₁ y+a y) x = coordinateDerivative i f₁ x+coordinateDerivative i a x:=by
 simp only[coordinateDerivative]
 rw[show (fun y=>f₁ y+a y)=f₁+a from rfl,fderiv_add c b]
 simp
lemma qC {f₁ a:Md m->ℝ} {x:Md m} (i:Fin m) (c:DifferentiableAt ℝ f₁ x) (b:DifferentiableAt ℝ a x) : coordinateDerivative i (fun y=>f₁ y-a y) x = coordinateDerivative i f₁ x-coordinateDerivative i a x:=by
 simp only[coordinateDerivative]
 rw[show (fun y=>f₁ y-a y)=f₁-a from rfl,fderiv_sub c b]
 simp
lemma zy {f₁ a:Md m->ℝ} {x:Md m} (i:Fin m) (c:DifferentiableAt ℝ f₁ x) (b:DifferentiableAt ℝ a x) : coordinateDerivative i (fun y=>f₁ y*a y) x = coordinateDerivative i f₁ x*a x+f₁ x*coordinateDerivative i a x:=by
 simp only[coordinateDerivative]
 rw[show (fun y=>f₁ y*a y)=f₁*a from rfl,fderiv_mul c b]
 simp only[add_apply,smul_apply,sEm];ring
lemma zD {ι:Type*} (s:Finset ι) {f:ι->Md m->ℝ} {x:Md m} (i:Fin m) (a:∀ k∈s,DifferentiableAt ℝ (f k) x) : coordinateDerivative i (fun y=>∑ k∈s,f k y) x = ∑ k∈s,coordinateDerivative i (f k) x:=by
 simp only[coordinateDerivative]
 have h:fderiv ℝ (fun y=>∑ k∈s,f k y) x=∑ k∈s,fderiv ℝ (f k) x := fderiv_fun_sum a
 rw[h,FunLike.coe_sum,sAp]
lemma qz {f:Md m->ℝ} {x:Md m} (c:ℝ) (i:Fin m) (a:DifferentiableAt ℝ f x) : coordinateDerivative i (fun y=>c*f y) x=c*coordinateDerivative i f x:=by rw[zy i (dAC c) a,q3, zero_mul,zero_add]
lemma zg {f:Md m->ℝ} {x:Md m} (v:Md m) : fderiv ℝ f x v=∑ k,coordinateDerivative k f x*v k:=by
 have a:v=∑ k,v k•eS k (1:ℝ):=by ext j;simp[sAp,pSg]
 conv_lhs=>rw[a]
 rw[map_sum]
 refine sCg rfl fun k _=>?_
 rw[map_smul,sEm,mul_comm,coordinateDerivative]
lemma zJ {f:Md m->ℝ} {T:Md m->Md m} {x:Md m} (i:Fin m) (b:DifferentiableAt ℝ f (T x)) (a:DifferentiableAt ℝ T x) : coordinateDerivative i (fun y=>f (T y)) x = ∑ k,coordinateDerivative k f (T x) * coordinateDerivative i (fun y=>(T y) k) x:=by
 simp only[coordinateDerivative]
 change fderiv ℝ (f∘T) x (eS i 1)=_
 rw[fderiv_comp x b a,cCa, zg]
 refine sCg rfl fun k _=>?_
 congr 1;let d:Md m →L[ℝ] ℝ:=pJ k
 have c:fderiv ℝ (fun y=>(T y) k) x=d.comp (fderiv ℝ T x):=by
  change fderiv ℝ (d∘T) x=_
  rw[fderiv_comp x d.differentiableAt a,ContinuousLinearMap.fderiv]
 rw[c];rfl
lemma y9 {f:Md m->ℝ} {x:Md m} (i j:Fin m) (c:ContDiffAt ℝ 2 f x) : coordinateDerivative i (coordinateDerivative j f) x = coordinateDerivative j (coordinateDerivative i f) x:=by
 have d:=c.isSymmSndFDerivAt (by simp)
 have h:∀ a b:Fin m,coordinateDerivative a (coordinateDerivative b f) x =
   fderiv ℝ (fderiv ℝ f) x (eS a 1) (eS b 1):=by
  intro a b;have e:DifferentiableAt ℝ (fderiv ℝ f) x :=
   (c.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have g:fderiv ℝ (coordinateDerivative b f) x = (ContinuousLinearMap.apply ℝ ℝ (eS b 1)).comp
    (fderiv ℝ (fderiv ℝ f) x):=by
   change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (eS b 1))∘fderiv ℝ f) x=_
   rw[fderiv_comp x (ContinuousLinearMap.differentiableAt _) e,ContinuousLinearMap.fderiv]
  simp only[coordinateDerivative,g];rfl
 rw[h i j,h j i];exact d.eq (eS i 1) (eS j 1)
lemma zv {f:Md m->ℝ} {U:Set (Md m)} (a:IsOpen U) (b:ContDiffOn ℝ ∞ f U) (i:Fin m) : ContDiffOn ℝ ∞ (coordinateDerivative i f) U:=by
 have d:ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
  b.fderivWithin a.uniqueDiffOn (by simp)
 have e:ContDiffOn ℝ ∞ (fderiv ℝ f) U := d.congr fun x c=>(fderivWithin_of_isOpen a c).symm
 exact (ContinuousLinearMap.apply ℝ ℝ (eS i 1)).contDiff.comp_contDiffOn e
lemma zN {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (c:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (a i j:Fin m) : christoffel g x a i j=christoffel g x a j i:=by
 simp only[christoffel];congr 1
 refine sCg rfl fun b _=>?_
 have e:(fun y=>g y i j) =ᶠ[𝓝 x] (fun y=>g y j i):=by filter_upwards[c.isOpen.mem_nhds d] with y f using c.symm_apply f i j
 rw[zb b e];ring
lemma zC {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (c:IsRiemMetricOn g U) (a i j:Fin m) : ContDiffOn ℝ ∞ (fun x=>christoffel g x a i j) U:=by
 refine ContDiffOn.mul contDiffOn_const ?_
 refine ContDiffOn.sum fun b _=>ContDiffOn.mul (c.contDiffOn_inv_entry a b) ?_
 exact ((zv c.isOpen (c.contDiff_entry j b) i).add
  (zv c.isOpen (c.contDiff_entry i b) j)).sub
  (zv c.isOpen (c.contDiff_entry i j) b)
lemma y8 {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (e:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (c i j:Fin m) : ∑ a,g x c a*christoffel g x a i j = (1/2:ℝ)*(coordinateDerivative i (fun y=>g y j c) x + coordinateDerivative j (fun y=>g y i c) x - coordinateDerivative c (fun y=>g y i j) x):=by
 simp only[christoffel]
 have k:∀ a,g x c a*((1/2:ℝ)*∑ b,(g x)⁻¹ a b * (coordinateDerivative i (fun y=>g y j b) x + coordinateDerivative j (fun y=>g y i b) x - coordinateDerivative b (fun y=>g y i j) x)) = (1/2:ℝ)*∑ b,(g x c a*(g x)⁻¹ a b) * (coordinateDerivative i (fun y=>g y j b) x + coordinateDerivative j (fun y=>g y i b) x -
   coordinateDerivative b (fun y=>g y i j) x):=by
  intro a;rw[mul_left_comm,mSm];congr 1
  refine sCg rfl fun b _=>by ring
 simp_rw[k,← mSm];congr 1;rw[sCm]
 have f:∀ b,(∑ a,g x c a*(g x)⁻¹ a b)=if c=b then 1 else 0:=by intro b;have h:=congrFun (congrFun (e.mul_inv d) c) b;simpa[mAp,oAp] using h
 simp_rw[← sMl,f];simp
lemma q4 {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (b:IsRiemMetricOn g U) {x:Md m} (c:x∈U) (k i j:Fin m) : coordinateDerivative k (fun y=>g y i j) x = ∑ a,(g x a j*christoffel g x a k i+g x i a*christoffel g x a k j):=by
 rw[sAd]
 have l:∑ a,g x a j*christoffel g x a k i=∑ a,g x j a*christoffel g x a k i := sCg rfl fun a _=>by rw[b.symm_apply c a j]
 rw[l,y8 b c j k i,y8 b c i k j]
 have h:(fun y=>g y i j) =ᶠ[𝓝 x] (fun y=>g y j i):=by filter_upwards[b.isOpen.mem_nhds c] with y d using b.symm_apply d i j
 have f:(fun y=>g y k j) =ᶠ[𝓝 x] (fun y=>g y j k):=by filter_upwards[b.isOpen.mem_nhds c] with y d using b.symm_apply d k j
 have e:(fun y=>g y k i) =ᶠ[𝓝 x] (fun y=>g y i k):=by filter_upwards[b.isOpen.mem_nhds c] with y d using b.symm_apply d k i
 rw[zb i f,zb j e, zb k h];ring
noncomputable def z5 (g:Md m->Matrix (Fin m) (Fin m) ℝ) (x:Md m) (i:Fin m) (X:Md m->Fin m->ℝ) (a:Fin m):ℝ := coordinateDerivative i (fun y=>X y a) x+∑ b,christoffel g x a i b*X x b
lemma y6 {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)}
   (e:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (k:Fin m)
   {X Y:Md m->Fin m->ℝ}
   (c:∀ i,DifferentiableAt ℝ (fun y=>X y i) x)
   (f:∀ j,DifferentiableAt ℝ (fun y=>Y y j) x) :
   coordinateDerivative k (fun y=>∑ i,∑ j,g y i j*X y i*Y y j) x = ∑ i,∑ j,g x i j*z5 g x k X i*Y x j +
    ∑ i,∑ j,g x i j*X x i*z5 g x k Y j:=by
 have o:∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x:=fun i j =>
   (e.contDiff_entry i j).differentiableOn (by simp) x d |>.differentiableAt
    (e.isOpen.mem_nhds d)
 rw[zD]
 · simp_rw[show ∀ i,coordinateDerivative k (fun y=>∑ j,g y i j*X y i*Y y j) x =
     ∑ j,coordinateDerivative k (fun y=>g y i j*X y i*Y y j) x by
    intro i
    exact zD Finset.univ k fun j _ =>
     ((o i j).fun_mul (c i)).fun_mul (f j)]
   have p:∀ i j,coordinateDerivative k (fun y=>g y i j*X y i*Y y j) x = coordinateDerivative k (fun y=>g y i j) x*X x i*Y x j + g x i j*coordinateDerivative k (fun y=>X y i) x*Y x j +
     g x i j*X x i*coordinateDerivative k (fun y=>Y y j) x:=by
    intro i j;rw[zy k ((o i j).fun_mul (c i)) (f j), zy k (o i j) (c i)];ring
   simp_rw[p,q4 e d k,z5];simp only[sAd,add_mul,mul_add,sMl,mSm];have l:∑ i,∑ j,∑ a,g x a j*christoffel g x a k i*X x i*Y x j =
     ∑ i,∑ j,∑ b,g x i j*(christoffel g x i k b*X x b)*Y x j:=by
    rw[sCm (s:=Finset.univ) (t:=Finset.univ)]
    conv_rhs=>rw[sCm (s:=Finset.univ) (t:=Finset.univ)]
    refine sCg rfl fun j _=>?_
    rw[sCm]
    refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
   have h:∑ i,∑ j,∑ a,g x i a*christoffel g x a k j*X x i*Y x j =
     ∑ i,∑ j,∑ b,g x i j*X x i*(christoffel g x j k b*Y x b):=by
    refine sCg rfl fun i _=>?_
    rw[sCm]
    refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
   rw[l,h];ring
 · intro i _
   exact DifferentiableAt.fun_sum fun j _=>((o i j).fun_mul (c i)).fun_mul (f j)
lemma yd {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)}
  (e:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (i j a:Fin m)
  {X:Md m->Fin m->ℝ}
  (c:∀ b,ContDiffAt ℝ 2 (fun y=>X y b) x) :
  z5 g x i (fun y=>z5 g y j X) a - z5 g x j (fun y=>z5 g y i X) a =
   ∑ k,curvature g x a i j k*X x k:=by
 have s:∀ b,DifferentiableAt ℝ (fun y=>X y b) x:=fun b =>
  (c b).differentiableAt (by norm_num)
 have h:∀ p q r,DifferentiableAt ℝ (fun y=>christoffel g y p q r) x:=fun p q r =>
  ((zC e p q r).differentiableOn (by simp) x d).differentiableAt
   (e.isOpen.mem_nhds d)
 have t:∀ p b,DifferentiableAt ℝ (coordinateDerivative p (fun y=>X y b)) x:=by
  intro p b
  have u:ContDiffAt ℝ 1 (fderiv ℝ (fun y=>X y b)) x :=
   (c b).fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (eS p 1)).contDiff.contDiffAt.comp
   x u).differentiableAt one_ne_zero
 have o:∀ p q, z5 g x p (fun y=>z5 g y q X) a = coordinateDerivative p (coordinateDerivative q (fun y=>X y a)) x + ∑ b,coordinateDerivative p (fun y=>christoffel g y a q b) x*X x b + ∑ b,christoffel g x a q b*coordinateDerivative p (fun y=>X y b) x + ∑ b,christoffel g x a p b*coordinateDerivative q (fun y=>X y b) x +
    ∑ b,∑ k,christoffel g x a p b*christoffel g x b q k*X x k:=by
  intro p q;simp only[z5]
  rw[yx p (t q a)
   (DifferentiableAt.fun_sum fun b _=>(h a q b).fun_mul (s b)),
   zD Finset.univ p fun b _=>(h a q b).fun_mul (s b)]
  simp_rw[zy p (h a q _) (s _),sAd, mul_add,mSm,sAd]
  have l:∑ b,∑ k,christoffel g x a p b*(christoffel g x b q k*X x k) = ∑ b,∑ k,christoffel g x a p b*christoffel g x b q k*X x k := sCg rfl fun b _=>sCg rfl fun k _=>by ring
  rw[l];ring
 rw[o i j,o j i,y9 i j (c a)];simp only[curvature,add_mul,sub_mul,sAd,sSb, sMl]
 have f:∀ p q,∑ b,∑ k,christoffel g x a p b*christoffel g x b q k*X x k = ∑ k,∑ b,christoffel g x a p b*christoffel g x b q k*X x k:=fun p q=>sCm
 rw[f i j,f j i];ring
noncomputable def z6 (g:Md m->Matrix (Fin m) (Fin m) ℝ) (x:Md m) (l i j k:Fin m):ℝ := ∑ a,g x l a*curvature g x a i j k
lemma yG (g:Md m->Matrix (Fin m) (Fin m) ℝ) (x:Md m) (a i j k:Fin m) : curvature g x a i j k=-curvature g x a j i k:=by
 simp only[curvature]
 have h:-(∑ b,(christoffel g x a j b*christoffel g x b i k - christoffel g x a i b*christoffel g x b j k)) = ∑ b,(christoffel g x a i b*christoffel g x b j k -
   christoffel g x a j b*christoffel g x b i k):=by
  rw[← sNg]
  refine sCg rfl fun b _=>by ring
 linarith
lemma yu (g:Md m->Matrix (Fin m) (Fin m) ℝ) (x:Md m) (l i j k:Fin m) : z6 g x l i j k=-z6 g x l j i k:=by
 simp only[z6,← sNg]
 refine sCg rfl fun a _=>?_
 rw[yG g x a i j k];ring
lemma qv {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (c:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (a i j k:Fin m) : curvature g x a i j k+curvature g x a j k i+curvature g x a k i j=0:=by
 simp only[curvature]
 have e:∀ p q,(fun y=>christoffel g y a p q) =ᶠ[𝓝 x] (fun y=>christoffel g y a q p):=by
  intro p q
  filter_upwards[c.isOpen.mem_nhds d] with y f using zN c f a p q
 rw[zb i (e j k), zb j (e k i), zb k (e i j)]
 have h2:∑ b,(christoffel g x a i b*christoffel g x b j k - christoffel g x a j b*christoffel g x b i k) + ∑ b,(christoffel g x a j b*christoffel g x b k i - christoffel g x a k b*christoffel g x b j i) + ∑ b,(christoffel g x a k b*christoffel g x b i j -
   christoffel g x a i b*christoffel g x b k j)=0:=by
  rw[← sAd,← sAd]
  refine Finset.sum_eq_zero fun b _=>?_
  rw[zN c d b j k,zN c d b k i, zN c d b i j];ring
 linarith
lemma y5 {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (c:IsRiemMetricOn g U) {x:Md m} (b:x∈U) (l i j k:Fin m) : z6 g x l i j k+z6 g x l j k i+z6 g x l k i j=0:=by
 simp only[z6,← sAd]
 refine Finset.sum_eq_zero fun a _=>?_
 have h:=qv c b a i j k
 calc g x l a*curvature g x a i j k+g x l a*curvature g x a j k i +
       g x l a*curvature g x a k i j
     = g x l a*(curvature g x a i j k+curvature g x a j k i+curvature g x a k i j):=by ring
   _=0:=by rw[h,mul_zero]
lemma zW {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (c:IsRiemMetricOn g U) {x:Md m} (d:x∈U) (l i j k:Fin m) : z6 g x l i j k=-z6 g x k i j l:=by
 let X:Md m->Fin m->ℝ:=fun _ a=>if a=k then 1 else 0
 let Y:Md m->Fin m->ℝ:=fun _ a=>if a=l then 1 else 0
 have L:∀ a,ContDiffAt ℝ 2 (fun y=>X y a) x:=fun _=>contDiffAt_const
 have K:∀ a,ContDiffAt ℝ 2 (fun y=>Y y a) x:=fun _=>contDiffAt_const
 have e:∀ (p:Fin m) (Z:Md m->Fin m->ℝ), (∀ a,ContDiffOn ℝ ∞ (fun y=>Z y a) U) →
    ∀ a,DifferentiableAt ℝ (fun y=>z5 g y p Z a) x:=by
  intro p Z D a
  have v:ContDiffOn ℝ ∞ (fun y=>z5 g y p Z a) U := (zv c.isOpen (D a) p).add
     (ContDiffOn.sum fun b _=>(zC c a p b).mul (D b))
  exact (v.differentiableOn (by simp) x d).differentiableAt (c.isOpen.mem_nhds d)
 have f:(fun y=>∑ a,∑ b,g y a b*X y a*Y y b)=fun y=>g y k l:=by ext y;simp[X,Y]
 have h:∀ p q:Fin m, coordinateDerivative p (coordinateDerivative q (fun y=>g y k l)) x = ∑ a,∑ b,g x a b*z5 g x p (fun y=>z5 g y q X) a*Y x b + ∑ a,∑ b,g x a b*z5 g x q X a*z5 g x p Y b + ∑ a,∑ b,g x a b*z5 g x p X a*z5 g x q Y b +
     ∑ a,∑ b,g x a b*X x a*z5 g x p (fun y=>z5 g y q Y) b:=by
  intro p q
  have o:coordinateDerivative q (fun y=>g y k l) =ᶠ[𝓝 x]
     fun y=>(∑ a,∑ b,g y a b*z5 g y q X a*Y y b) +
      (∑ a,∑ b,g y a b*X y a*z5 g y q Y b):=by
    filter_upwards[c.isOpen.mem_nhds d] with y J
    rw[← f]
    exact y6 c J q (fun _=>dAC _)
     (fun _=>dAC _)
  rw[zb p o]
  have B:∀ a b,DifferentiableAt ℝ (fun y=>g y a b) x:=fun a b =>
    ((c.contDiff_entry a b).differentiableOn (by simp) x d).differentiableAt
     (c.isOpen.mem_nhds d)
  have O:DifferentiableAt ℝ (fun y=>∑ a,∑ b,g y a b*z5 g y q X a*Y y b) x := DifferentiableAt.fun_sum fun a _=>DifferentiableAt.fun_sum fun b _ =>
     ((B a b).fun_mul (e q X (fun _=>contDiffOn_const) a)).fun_mul
      (dAC _)
  have N:DifferentiableAt ℝ (fun y=>∑ a,∑ b,g y a b*X y a*z5 g y q Y b) x := DifferentiableAt.fun_sum fun a _=>DifferentiableAt.fun_sum fun b _ =>
     ((B a b).fun_mul (dAC _)).fun_mul
      (e q Y (fun _=>contDiffOn_const) b)
  have A:=y6 c d p
    (X:=fun y=>z5 g y q X) (Y:=Y)
    (e q X (fun _=>contDiffOn_const)) (fun _=>dAC _)
  have z:=y6 c d p
    (X:=X) (Y:=fun y=>z5 g y q Y)
    (fun _=>dAC _) (e q Y (fun _=>contDiffOn_const))
  rw[yx p O N,A,z];ring
 have w:coordinateDerivative i (coordinateDerivative j (fun y=>g y k l)) x = coordinateDerivative j (coordinateDerivative i (fun y=>g y k l)) x := y9 i j
    (((c.contDiff_entry k l).contDiffAt (c.isOpen.mem_nhds d)).of_le (by norm_cast))
 rw[h i j,h j i] at w
 have u : (∑ a,∑ b,g x a b*(z5 g x i (fun y=>z5 g y j X) a - z5 g x j (fun y=>z5 g y i X) a)*Y x b) + (∑ a,∑ b,g x a b*X x a*(z5 g x i (fun y=>z5 g y j Y) b -
      z5 g x j (fun y=>z5 g y i Y) b))=0:=by
  simp_rw[mul_sub,sub_mul,sSb];linarith
 simp_rw[yd c d i j _ L,yd c d i j _ K] at u;have t:∑ a,∑ b,g x a b*(∑ r,curvature g x a i j r*X x r)*Y x b =
    z6 g x l i j k:=by
  simp only[X,Y,z6]
  trans ∑ a,g x a l*curvature g x a i j k
  · refine sCg rfl fun a _=>?_
    have C:∑ r,curvature g x a i j r*(if r=k then (1:ℝ) else 0) = curvature g x a i j k:=by simp
    rw[C];simp
  · refine sCg rfl fun a _=>by rw[c.symm_apply d a l]
 have s:∑ a,∑ b,g x a b*X x a*(∑ r,curvature g x b i j r*Y x r) =
    z6 g x k i j l:=by
  simp only[X,Y,z6]
  trans ∑ b,g x k b*curvature g x b i j l
  · rw[sCm]
    refine sCg rfl fun b _=>?_
    have C:∑ r,curvature g x b i j r*(if r=l then (1:ℝ) else 0) = curvature g x b i j l:=by simp
    rw[C];simp
  · rfl
 rw[t,s] at u;linarith
lemma qf {g:Md m->Matrix (Fin m) (Fin m) ℝ} {U:Set (Md m)} (b:IsRiemMetricOn g U) {x:Md m} (a:x∈U) (l i j k:Fin m) : z6 g x l i j k=z6 g x j k l i:=by
 have b1:=y5 b a l i j k;have b2:=y5 b a i j k l;have b3:=y5 b a j k l i;have b4:=y5 b a k l i j;have d:=yu g x;have c:=zW b a
 have e1:z6 g x l k i j=-z6 g x j k i l:=by rw[c l k i j]
 have e2:z6 g x i k l j=-z6 g x j k l i:=by rw[c i k l j]
 have e3:z6 g x i l j k=-z6 g x k l j i:=by rw[c i l j k]
 have e4:z6 g x j i k l=-z6 g x l i k j:=by rw[c j i k l]
 have e5:z6 g x l j k i=-z6 g x i j k l:=by rw[c l j k i]
 have e6:z6 g x k i j l=-z6 g x l i j k:=by rw[c k i j l]
 have s1:=d j k i l;have s2:=d k l j i;have s3:=d l i k j;have s4:=d k i j l;have s5:=d l k i j;have s6:=d j l i k
 have e7:z6 g x j l i k=-z6 g x k l i j:=by rw[c j l i k]
 have e8:z6 g x k j l i=-z6 g x i j l k:=by rw[c k j l i]
 have s7:=d i j l k;linarith
noncomputable def z3 (T:Md m->Md m) (x:Md m):Matrix (Fin m) (Fin m) ℝ := fun c j=>coordinateDerivative j (fun u=>(T u) c) x
lemma zT {T:Md m->Md m} {U:Set (Md m)} (a:IsOpen U) (b:ContDiffOn ℝ ∞ T U) (c j:Fin m) : ContDiffOn ℝ ∞ (fun u=>z3 T u c j) U:=by
 let e:Md m →L[ℝ] ℝ:=pJ c
 have d:ContDiffOn ℝ ∞ (fun u=>(T u) c) U:=e.contDiff.comp_contDiffOn b
 exact zv a d j
lemma yh {T:Md m->Md m} {U:Set (Md m)} (b:IsOpen U) (d:ContDiffOn ℝ ∞ T U) {x:Md m} (a:x∈U) (c i j:Fin m) : coordinateDerivative i (fun u=>z3 T u c j) x = coordinateDerivative j (fun u=>z3 T u c i) x:=by
 let f:Md m →L[ℝ] ℝ:=pJ c
 have e:ContDiffAt ℝ 2 (fun u=>(T u) c) x :=
  ((f.contDiff.comp_contDiffOn d).contDiffAt (b.mem_nhds a)).of_le (by norm_cast)
 exact y9 i j e
lemma yj
  {g e:Md m->Matrix (Fin m) (Fin m) ℝ} {U V:Set (Md m)}
  (f:IsRiemMetricOn g U) (h:IsRiemMetricOn e V)
  {T:Md m->Md m} (w:ContDiffOn ℝ ∞ T U) (z:MapsTo T U V)
  (t:∀ x∈U,IsUnit (z3 T x).det)
  (s:∀ u∈U,∀ i j,g u i j = ∑ c,∑ d,e (T u) c d*z3 T u c i*z3 T u d j)
  {x:Md m} (o:x∈U) (c i j:Fin m) :
  ∑ a,z3 T x c a*christoffel g x a i j = coordinateDerivative i (fun u=>z3 T u c j) x +
   ∑ k,∑ l,christoffel e (T x) c k l*z3 T x k i*z3 T x l j:=by
 have R:T x∈V:=z o;have P:DifferentiableAt ℝ T x :=
  (w.differentiableOn (by simp) x o).differentiableAt (f.isOpen.mem_nhds o)
 have Q:∀ p q,DifferentiableAt ℝ (fun y=>e y p q) (T x):=fun p q =>
  ((h.contDiff_entry p q).differentiableOn (by simp) (T x) R).differentiableAt
   (h.isOpen.mem_nhds R)
 have O:∀ p q,DifferentiableAt ℝ (fun u=>z3 T u p q) x:=fun p q =>
  ((zT f.isOpen w p q).differentiableOn (by simp) x o).differentiableAt
   (f.isOpen.mem_nhds o)
 have D:∀ p q r, coordinateDerivative p (fun u=>g u q r) x = ∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k p*z3 T x B q*z3 T x C r + ∑ B,∑ C,e (T x) B C*coordinateDerivative p (fun u=>z3 T u B q) x * z3 T x C r + ∑ B,∑ C,e (T x) B C*z3 T x B q *
        coordinateDerivative p (fun u=>z3 T u C r) x:=by
  intro p q r
  have h7:(fun u=>g u q r) =ᶠ[𝓝 x]
     fun u=>∑ B,∑ C,e (T u) B C*z3 T u B q*z3 T u C r:=by
   filter_upwards[f.isOpen.mem_nhds o] with u hu using s u hu q r
  rw[zb p h7]
  have J:∀ B C,DifferentiableAt ℝ (fun u=>e (T u) B C) x:=fun B C =>
   (Q B C).comp x P
  rw[zD Finset.univ p fun B _ =>
   DifferentiableAt.fun_sum fun C _ =>
     ((J B C).fun_mul (O B q)).fun_mul (O C r)]
  simp_rw[show ∀ B,coordinateDerivative p
     (fun u=>∑ C,e (T u) B C*z3 T u B q*z3 T u C r) x =
     ∑ C,coordinateDerivative p
       (fun u=>e (T u) B C*z3 T u B q*z3 T u C r) x by
   intro B
   exact zD Finset.univ p fun C _ =>
     ((J B C).fun_mul (O B q)).fun_mul (O C r)]
  have h6:∀ B C, coordinateDerivative p (fun u=>e (T u) B C*z3 T u B q*z3 T u C r) x = (∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k p*z3 T x B q*z3 T x C r) + e (T x) B C*coordinateDerivative p (fun u=>z3 T u B q) x*z3 T x C r + e (T x) B C*z3 T x B q *
        coordinateDerivative p (fun u=>z3 T u C r) x:=by
   intro B C;rw[zy p ((J B C).fun_mul (O B q)) (O C r), zy p (J B C) (O B q), zJ p (Q B C) P];simp only[z3,add_mul,sMl]
  simp_rw[h6,sAd]
 have h5:∀ b:Fin m, ∑ d,∑ B,e (T x) d B*z3 T x d b * (∑ a,z3 T x B a*christoffel g x a i j) = ∑ d,∑ B,e (T x) d B*z3 T x d b * (coordinateDerivative i (fun u=>z3 T u B j) x +
      ∑ k,∑ l,christoffel e (T x) B k l*z3 T x k i*z3 T x l j):=by
  intro b;have k2:∑ d,∑ B,e (T x) d B*z3 T x d b * (∑ a,z3 T x B a*christoffel g x a i j) =
     ∑ a,g x b a*christoffel g x a i j:=by
   trans ∑ a,(∑ d,∑ B,e (T x) d B*z3 T x d b*z3 T x B a) * christoffel g x a i j
   · simp_rw[mSm,sMl];rw[sCm]
     conv_lhs =>
       arg 2;ext B;rw[sCm]
     rw[sCm]
     refine sCg rfl fun a _=>?_
     rw[sCm]
     refine sCg rfl fun d _=>sCg rfl fun B _=>by ring
   · refine sCg rfl fun a _=>?_
     rw[s x o b a]
  rw[k2,y8 f o b i j,D i j b,D j i b,D b i j]
  have W:∑ d,∑ B,e (T x) d B*z3 T x d b * (∑ k,∑ l,christoffel e (T x) B k l*z3 T x k i*z3 T x l j) = ∑ d,∑ k,∑ l,(1/2:ℝ) * (coordinateDerivative k (fun y=>e y l d) (T x) + coordinateDerivative l (fun y=>e y k d) (T x) - coordinateDerivative d (fun y=>e y k l) (T x)) *
       z3 T x d b*z3 T x k i*z3 T x l j:=by
   refine sCg rfl fun d _=>?_
   trans ∑ k,∑ l,(∑ B,e (T x) d B*christoffel e (T x) B k l) * z3 T x d b*z3 T x k i*z3 T x l j
   · simp_rw[mSm,sMl];rw[sCm]
     conv_lhs=>arg 2;ext k;rw[sCm]
     refine sCg rfl fun k _=>sCg rfl fun l _ =>
       sCg rfl fun B _=>by ring
   · refine sCg rfl fun k _=>sCg rfl fun l _=>?_
     rw[y8 h R d k l]
  have N:∑ d,∑ B,e (T x) d B*z3 T x d b * (coordinateDerivative i (fun u=>z3 T u B j) x + ∑ k,∑ l,christoffel e (T x) B k l*z3 T x k i*z3 T x l j) = (∑ d,∑ B,e (T x) d B*z3 T x d b * coordinateDerivative i (fun u=>z3 T u B j) x) + (∑ d,∑ B,e (T x) d B*z3 T x d b *
       (∑ k,∑ l,christoffel e (T x) B k l*z3 T x k i*z3 T x l j)):=by
   simp_rw[mul_add,sAd]
  rw[N,W]
  have h8 : (1/2:ℝ) * ((∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k i*z3 T x B j*z3 T x C b) + (∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k j*z3 T x B i*z3 T x C b) - (∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k b*z3 T x B i*z3 T x C j)) = ∑ d,∑ k,∑ l,(1/2:ℝ) * (coordinateDerivative k (fun y=>e y l d) (T x) + coordinateDerivative l (fun y=>e y k d) (T x) - coordinateDerivative d (fun y=>e y k l) (T x)) *
       z3 T x d b*z3 T x k i*z3 T x l j:=by
   have k5:∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k i*z3 T x B j*z3 T x C b = ∑ d,∑ k,∑ l,coordinateDerivative k (fun y=>e y l d) (T x) *
        z3 T x d b*z3 T x k i*z3 T x l j:=by
     rw[sCm]
     refine sCg rfl fun d _=>?_
     rw[sCm]
     refine sCg rfl fun k _=>sCg rfl fun l _=>by ring
   have k4:∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k j*z3 T x B i*z3 T x C b = ∑ d,∑ k,∑ l,coordinateDerivative l (fun y=>e y k d) (T x) *
        z3 T x d b*z3 T x k i*z3 T x l j:=by
     rw[sCm]
     refine sCg rfl fun d _=>sCg rfl fun k _ =>
       sCg rfl fun l _=>by ring
   have k3:∑ B,∑ C,∑ k,coordinateDerivative k (fun y=>e y B C) (T x) * z3 T x k b*z3 T x B i*z3 T x C j = ∑ d,∑ k,∑ l,coordinateDerivative d (fun y=>e y k l) (T x) *
        z3 T x d b*z3 T x k i*z3 T x l j:=by
     conv_lhs=>arg 2;ext B;rw[sCm]
     rw[sCm]
   rw[k5,k4,k3];simp only[mul_add,mul_sub,mSm,add_mul,sub_mul, sAd,sSb,mul_assoc]
  have h9 : (1/2:ℝ) * ((∑ B,∑ C,e (T x) B C*coordinateDerivative i (fun u=>z3 T u B j) x * z3 T x C b) + (∑ B,∑ C,e (T x) B C*z3 T x B j * coordinateDerivative i (fun u=>z3 T u C b) x) + (∑ B,∑ C,e (T x) B C*coordinateDerivative j (fun u=>z3 T u B i) x * z3 T x C b) + (∑ B,∑ C,e (T x) B C*z3 T x B i * coordinateDerivative j (fun u=>z3 T u C b) x) - (∑ B,∑ C,e (T x) B C*coordinateDerivative b (fun u=>z3 T u B i) x * z3 T x C j) - (∑ B,∑ C,e (T x) B C*z3 T x B i * coordinateDerivative b (fun u=>z3 T u C j) x)) = ∑ d,∑ B,e (T x) d B*z3 T x d b *
       coordinateDerivative i (fun u=>z3 T u B j) x:=by
   have ha:∑ B,∑ C,e (T x) B C*coordinateDerivative j (fun u=>z3 T u B i) x * z3 T x C b = ∑ B,∑ C,e (T x) B C*coordinateDerivative i (fun u=>z3 T u B j) x * z3 T x C b :=
     sCg rfl fun B _=>sCg rfl fun C _=>by
       rw[yh f.isOpen w o B j i]
   have hb:∑ B,∑ C,e (T x) B C*z3 T x B j * coordinateDerivative i (fun u=>z3 T u C b) x = ∑ B,∑ C,e (T x) B C*coordinateDerivative b (fun u=>z3 T u B i) x *
        z3 T x C j:=by
     rw[sCm]
     refine sCg rfl fun C _=>sCg rfl fun B _=>?_
     rw[h.symm_apply R B C,yh f.isOpen w o C i b];ring
   have hc:∑ B,∑ C,e (T x) B C*z3 T x B i * coordinateDerivative j (fun u=>z3 T u C b) x = ∑ B,∑ C,e (T x) B C*z3 T x B i * coordinateDerivative b (fun u=>z3 T u C j) x :=
     sCg rfl fun B _=>sCg rfl fun C _=>by
       rw[yh f.isOpen w o C j b]
   have hd:∑ B,∑ C,e (T x) B C*coordinateDerivative i (fun u=>z3 T u B j) x * z3 T x C b = ∑ d,∑ B,e (T x) d B*z3 T x d b *
        coordinateDerivative i (fun u=>z3 T u B j) x:=by
     rw[sCm]
     refine sCg rfl fun d _=>sCg rfl fun B _=>?_
     rw[h.symm_apply R B d];ring
   linarith
  linarith
 let A:Matrix (Fin m) (Fin m) ℝ:=(z3 T x)ᵀ*e (T x)
 have hA:IsUnit A.det:=by simp only[A,dMl,dTrM];exact (t x o).mul (h.isUnit_det R)
 have k1:A⁻¹*A=1:=Matrix.nonsing_inv_mul A hA
 have k0:∀ b,∑ B,A b B*(∑ a,z3 T x B a*christoffel g x a i j) = ∑ B,A b B*(coordinateDerivative i (fun u=>z3 T u B j) x +
     ∑ k,∑ l,christoffel e (T x) B k l*z3 T x k i*z3 T x l j):=by
  intro b
  have h4:∀ B,A b B=∑ d,z3 T x d b*e (T x) d B:=by intro B;simp[A,mAp]
  simp_rw[h4,sMl];rw[sCm]
  conv_rhs=>rw[sCm]
  simpa[mul_comm,mul_left_comm,mul_assoc] using h5 b
 have h0:∀ L K:Fin m->ℝ,(∀ b,∑ B,A b B*L B=∑ B,A b B*K B) →
   L c=K c:=by
  intro L K hv
  have h1:∑ b,A⁻¹ c b*(∑ B,A b B*L B) = ∑ b,A⁻¹ c b*(∑ B,A b B*K B) := sCg rfl fun b _=>by rw[hv b]
  have S:∀ v:Fin m->ℝ,∑ b,A⁻¹ c b*(∑ B,A b B*v B)=v c:=by
   intro v;simp_rw[mSm];rw[sCm]
   have h2:∀ B,∑ b,A⁻¹ c b*(A b B*v B)=(∑ b,A⁻¹ c b*A b B)*v B:=by intro B;rw[sMl];refine sCg rfl fun b _=>by ring
   simp_rw[h2]
   have h3:∀ B,∑ b,A⁻¹ c b*A b B=if c=B then 1 else 0:=by
     intro B
     have:=congrFun (congrFun k1 c) B
     simpa[mAp,oAp] using this
   simp_rw[h3];simp
  rw[S L,S K] at h1;exact h1
 exact h0 _ _ k0
lemma yy
  {o h:Md m->Matrix (Fin m) (Fin m) ℝ} {U V:Set (Md m)}
  (f:IsRiemMetricOn o U) (s:IsRiemMetricOn h V)
  {T:Md m->Md m} (C:ContDiffOn ℝ ∞ T U) (B:MapsTo T U V)
  (A:∀ x∈U,IsUnit (z3 T x).det)
  (v:∀ u∈U,∀ i j,o u i j = ∑ c,∑ d,h (T u) c d*z3 T u c i*z3 T u d j)
  {e g:Md m->Fin m->ℝ}
  (z:∀ a,DifferentiableOn ℝ (fun u=>e u a) U)
  (w:∀ c,DifferentiableOn ℝ (fun y=>g y c) V)
  (r:∀ u∈U,∀ c,g (T u) c=∑ a,z3 T u c a*e u a)
  {x:Md m} (t:x∈U) (i c:Fin m) :
  ∑ a,z3 T x c a*z5 o x i e a =
   ∑ k,z3 T x k i*z5 h (T x) k g c:=by
 have P:T x∈V:=B t;have J:DifferentiableAt ℝ T x :=
  (C.differentiableOn (by simp) x t).differentiableAt (f.isOpen.mem_nhds t)
 have O:∀ p q,DifferentiableAt ℝ (fun u=>z3 T u p q) x:=fun p q =>
  ((zT f.isOpen C p q).differentiableOn (by simp) x t).differentiableAt
   (f.isOpen.mem_nhds t)
 have D:∀ a,DifferentiableAt ℝ (fun u=>e u a) x:=fun a =>
  (z a x t).differentiableAt (f.isOpen.mem_nhds t)
 have L:DifferentiableAt ℝ (fun y=>g y c) (T x) := (w c (T x) P).differentiableAt (s.isOpen.mem_nhds P)
 have N:(fun u=>g (T u) c) =ᶠ[𝓝 x] fun u=>∑ a,z3 T u c a*e u a:=by filter_upwards[f.isOpen.mem_nhds t] with u R using r u R c
 have K:∑ k,coordinateDerivative k (fun y=>g y c) (T x)*z3 T x k i = ∑ a,(coordinateDerivative i (fun u=>z3 T u c a) x*e x a +
    z3 T x c a*coordinateDerivative i (fun u=>e u a) x):=by
  have Q:=zJ i L J
  rw[zb i N, zD Finset.univ i fun a _=>(O c a).fun_mul (D a)] at Q
  simp_rw[zy i (O c _) (D _)] at Q;simpa[z3] using Q.symm
 simp only[z5,mul_add,sAd];have Q:∑ a,z3 T x c a*(∑ b,christoffel o x a i b*e x b) =
   ∑ b,(∑ a,z3 T x c a*christoffel o x a i b)*e x b:=by
  simp_rw[mSm,sMl];rw[sCm]
  refine sCg rfl fun b _=>sCg rfl fun a _=>by ring
 rw[Q];simp_rw[yj f s C B A v t c i];simp_rw[add_mul,sAd];have S:∑ b,(∑ k,∑ l,christoffel h (T x) c k l*z3 T x k i*z3 T x l b)*e x b =
   ∑ k,z3 T x k i*(∑ l,christoffel h (T x) c k l*g (T x) l):=by
  simp_rw[r x t,mSm,sMl];rw[sCm]
  refine sCg rfl fun k _=>?_
  rw[sCm]
  refine sCg rfl fun l _=>sCg rfl fun b _=>by ring
 rw[S]
 have h3:∑ k,z3 T x k i*coordinateDerivative k (fun y=>g y c) (T x) = ∑ a,coordinateDerivative i (fun u=>z3 T u c a) x*e x a +
   ∑ a,z3 T x c a*coordinateDerivative i (fun u=>e u a) x:=by
  rw[← sAd,← K]
  refine sCg rfl fun k _=>mul_comm _ _
 linarith
lemma qq
  {g e:Md m->Matrix (Fin m) (Fin m) ℝ} {U V:Set (Md m)}
  (f:IsRiemMetricOn g U) (h:IsRiemMetricOn e V)
  {T S:Md m->Md m}
  (w:ContDiffOn ℝ ∞ T U) (A:ContDiffOn ℝ ∞ S V)
  (v:MapsTo T U V) (z:MapsTo S V U)
  (o:∀ u∈U,S (T u)=u) (B:∀ y∈V,T (S y)=y)
  (t:∀ x∈U,IsUnit (z3 T x).det)
  (s:∀ u∈U,∀ i j,g u i j = ∑ c,∑ d,e (T u) c d*z3 T u c i*z3 T u d j)
  {x:Md m} (l:x∈U) (c i j k:Fin m) :
  ∑ a,z3 T x c a*curvature g x a i j k = ∑ p,∑ q,∑ r,curvature e (T x) c p q r *
    z3 T x p i*z3 T x q j*z3 T x r k:=by
 have h7:T x∈V:=v l
 let O:Md m->Fin m->ℝ:=fun _ a=>if a=k then 1 else 0
 let C:Md m->Fin m->ℝ:=fun y N=>∑ a,z3 T (S y) N a*O (S y) a
 have J:∀ a,ContDiffOn ℝ ∞ (fun u=>O u a) U:=fun _=>contDiffOn_const
 have D:∀ N,ContDiffOn ℝ ∞ (fun y=>C y N) V:=fun N =>
  ContDiffOn.sum fun a _ =>
   ((zT f.isOpen w N a).comp A z).mul contDiffOn_const
 have h4:∀ u∈U,∀ N,C (T u) N=∑ a,z3 T u N a*O u a:=by intro u hu N;simp[C,o u hu]
 have h6:∀ a,ContDiffAt ℝ 2 (fun u=>O u a) x:=fun _=>contDiffAt_const
 have h5:∀ N,ContDiffAt ℝ 2 (fun y=>C y N) (T x):=fun N =>
  ((D N).contDiffAt (h.isOpen.mem_nhds h7)).of_le (by norm_cast)
 let L:Fin m->Md m->Fin m->ℝ:=fun R u a=>z5 g u R O a
 let h2:Fin m->Md m->Fin m->ℝ:=fun R y N =>
  ∑ q,z3 T (S y) q R*z5 e y q C N
 have K:∀ q N,ContDiffOn ℝ ∞ (fun y=>z5 e y q C N) V:=by
  intro q N;exact (zv h.isOpen (D N) q).add
   (ContDiffOn.sum fun b _=>(zC h N q b).mul (D b))
 have h0:∀ R a,DifferentiableOn ℝ (fun u=>L R u a) U:=by
  intro R a
  have k8:ContDiffOn ℝ ∞ (fun u=>L R u a) U := (zv f.isOpen (J a) R).add
    (ContDiffOn.sum fun b _=>(zC f a R b).mul (J b))
  exact k8.differentiableOn (by simp)
 have W:∀ R N,DifferentiableOn ℝ (fun y=>h2 R y N) V:=by
  intro R N
  have k8:ContDiffOn ℝ ∞ (fun y=>h2 R y N) V := ContDiffOn.sum fun q _ =>
    ((zT f.isOpen w q R).comp A z).mul (K q N)
  exact k8.differentiableOn (by simp)
 have k1:∀ R,∀ u∈U,∀ N,h2 R (T u) N=∑ a,z3 T u N a*L R u a:=by
  intro R u hu N;simp only[h2,o u hu]
  exact (yy f h w v t s
   (fun a=>(J a).differentiableOn (by simp))
   (fun a7=>(D a7).differentiableOn (by simp))
   h4 hu R N).symm
 have h8:∀ i' P, ∑ a,z3 T x c a*z5 g x i' (L P) a = ∑ q,coordinateDerivative i' (fun u=>z3 T u q P) x * z5 e (T x) q C c + ∑ p,∑ q,z3 T x p i'*z3 T x q P *
       z5 e (T x) p (fun y=>z5 e y q C) c:=by
  intro i' P
  rw[yy f h w v t s (h0 P) (W P)
   (k1 P) l i' c]
  have k4:DifferentiableAt ℝ S (T x) :=
   (A.differentiableOn (by simp) (T x) h7).differentiableAt (h.isOpen.mem_nhds h7)
  have k3:DifferentiableAt ℝ T x :=
   (w.differentiableOn (by simp) x l).differentiableAt (f.isOpen.mem_nhds l)
  have a6:∀ q,DifferentiableAt ℝ (fun u=>z3 T u q P) x:=fun q =>
   ((zT f.isOpen w q P).differentiableOn (by simp) x l).differentiableAt
    (f.isOpen.mem_nhds l)
  have k0:∀ q,DifferentiableAt ℝ (fun y=>z3 T (S y) q P) (T x):=fun q=>by
   have h1:=(a6 q);rw[← o x l] at h1;exact h1.comp (T x) k4
  have h9:∀ q N,DifferentiableAt ℝ (fun y=>z5 e y q C N) (T x) :=
   fun q N=>((K q N).differentiableOn (by simp) (T x) h7).differentiableAt
    (h.isOpen.mem_nhds h7)
  have k2:∀ p,z5 e (T x) p (h2 P) c = ∑ q,coordinateDerivative p (fun y=>z3 T (S y) q P) (T x) * z5 e (T x) q C c + ∑ q,z3 T x q P *
       z5 e (T x) p (fun y=>z5 e y q C) c:=by
   intro p
   change coordinateDerivative p (fun y=>∑ q,z3 T (S y) q P*z5 e y q C c) (T x) + ∑ b,christoffel e (T x) c p b*(∑ q,z3 T (S (T x)) q P*z5 e (T x) q C b) = ∑ q,coordinateDerivative p (fun y=>z3 T (S y) q P) (T x) * z5 e (T x) q C c + ∑ q,z3 T x q P * (coordinateDerivative p (fun y=>z5 e y q C c) (T x) + ∑ b,christoffel e (T x) c p b*z5 e (T x) q C b)
   rw[o x l, zD Finset.univ p fun q _=>(k0 q).fun_mul (h9 q c)]
   simp_rw[zy p (k0 _) (h9 _ c),o x l,sAd, mul_add,mSm];have h3:∑ b,∑ q,christoffel e (T x) c p b * (z3 T x q P*z5 e (T x) q C b) = ∑ q,∑ b,z3 T x q P *
       (christoffel e (T x) c p b*z5 e (T x) q C b):=by
    rw[sCm]
    refine sCg rfl fun q _=>sCg rfl fun b _=>by ring
   rw[h3,sAd];ring
  simp_rw[k2,mul_add,sAd,mSm]
  have k5:∀ q,∑ p,z3 T x p i' * coordinateDerivative p (fun y=>z3 T (S y) q P) (T x) =
    coordinateDerivative i' (fun u=>z3 T u q P) x:=by
   intro q
   have k9:(fun u=>z3 T (S (T u)) q P) =ᶠ[𝓝 x] fun u=>z3 T u q P:=by filter_upwards[f.isOpen.mem_nhds l] with u hu using by rw[o u hu]
   have h1:=zJ i' (k0 q) k3;rw[zb i' k9] at h1;rw[h1]
   refine sCg rfl fun p _=>by simp only[z3];ring
  have a4:∑ p,∑ q,z3 T x p i' * (coordinateDerivative p (fun y=>z3 T (S y) q P) (T x) * z5 e (T x) q C c) = ∑ q,coordinateDerivative i' (fun u=>z3 T u q P) x *
      z5 e (T x) q C c:=by
   rw[sCm]
   refine sCg rfl fun q _=>?_
   rw[← k5 q,sMl]
   refine sCg rfl fun p _=>by ring
  have a3:∑ p,∑ q,z3 T x p i' * (z3 T x q P*z5 e (T x) p (fun y=>z5 e y q C) c) = ∑ p,∑ q,z3 T x p i'*z3 T x q P * z5 e (T x) p (fun y=>z5 e y q C) c := sCg rfl fun p _=>sCg rfl fun q _=>by ring
  rw[a4,a3]
 have Q : ∑ a,z3 T x c a*(z5 g x i (L j) a-z5 g x j (L i) a) = ∑ p,∑ q,z3 T x p i*z3 T x q j * (z5 e (T x) p (fun y=>z5 e y q C) c -
     z5 e (T x) q (fun y=>z5 e y p C) c):=by
  have k7:∑ a,z3 T x c a * (z5 g x i (L j) a-z5 g x j (L i) a) = (∑ a,z3 T x c a*z5 g x i (L j) a) -
    (∑ a,z3 T x c a*z5 g x j (L i) a):=by
   simp_rw[mul_sub,sSb]
  rw[k7,h8 i j,h8 j i]
  have a2:∑ q,coordinateDerivative i (fun u=>z3 T u q j) x * z5 e (T x) q C c = ∑ q,coordinateDerivative j (fun u=>z3 T u q i) x * z5 e (T x) q C c := sCg rfl fun q _=>by rw[yh f.isOpen w l q i j]
  have a5:∑ p,∑ q,z3 T x p j*z3 T x q i * z5 e (T x) p (fun y=>z5 e y q C) c = ∑ p,∑ q,z3 T x p i*z3 T x q j *
      z5 e (T x) q (fun y=>z5 e y p C) c:=by
   rw[sCm]
   refine sCg rfl fun p _=>sCg rfl fun q _=>by ring
  simp_rw[mul_sub,sSb];linarith
 simp_rw[show ∀ a,z5 g x i (L j) a-z5 g x j (L i) a = ∑ r,curvature g x a i j r*O x r from fun a=>yd f l i j a h6]
  at Q
 simp_rw[show ∀ p q,z5 e (T x) p (fun y=>z5 e y q C) c - z5 e (T x) q (fun y=>z5 e y p C) c = ∑ r,curvature e (T x) c p q r*C (T x) r from
    fun p q=>yd h h7 p q c h5] at Q
 have a1:∑ a,z3 T x c a*(∑ r,curvature g x a i j r*O x r) =
   ∑ a,z3 T x c a*curvature g x a i j k:=by
  refine sCg rfl fun a _=>by simp[O]
 have a0:∑ p,∑ q,z3 T x p i*z3 T x q j * (∑ r,curvature e (T x) c p q r*C (T x) r) = ∑ p,∑ q,∑ r,curvature e (T x) c p q r *
    z3 T x p i*z3 T x q j*z3 T x r k:=by
  refine sCg rfl fun p _=>sCg rfl fun q _=>?_
  rw[mSm]
  refine sCg rfl fun r _=>?_
  have k6:C (T x) r=z3 T x r k:=by rw[h4 x l r];simp[O]
  rw[k6];ring
 rw[← a1,← a0];exact Q
lemma qA
  {e b:Md m->Matrix (Fin m) (Fin m) ℝ} {U V:Set (Md m)}
  (l:IsRiemMetricOn e U) (h:IsRiemMetricOn b V)
  {T S:Md m->Md m}
  (z:ContDiffOn ℝ ∞ T U) (A:ContDiffOn ℝ ∞ S V)
  (t:MapsTo T U V) (v:MapsTo S V U)
  (w:∀ u∈U,S (T u)=u) (o:∀ y∈V,T (S y)=y)
  (f:∀ x∈U,IsUnit (z3 T x).det)
  (g:∀ u∈U,∀ i j,e u i j = ∑ c,∑ d,b (T u) c d*z3 T u c i*z3 T u d j)
  {x:Md m} (s:x∈U) (j k:Fin m) :
  ricci e x j k=∑ q,∑ r,ricci b (T x) q r*z3 T x q j*z3 T x r k:=by
 have L:(z3 T x)⁻¹*z3 T x=1:=Matrix.nonsing_inv_mul _ (f x s);have K:z3 T x*(z3 T x)⁻¹=1:=Matrix.mul_nonsing_inv _ (f x s);have O:ricci e x j k =
   ∑ c,∑ i,(z3 T x)⁻¹ i c*(∑ a,z3 T x c a*curvature e x a i j k):=by
  simp only[ricci];simp_rw[mSm];rw[sCm]
  refine sCg rfl fun i _=>?_
  rw[sCm];have N:∀ a,∑ c,(z3 T x)⁻¹ i c*(z3 T x c a*curvature e x a i j k) =
    (∑ c,(z3 T x)⁻¹ i c*z3 T x c a)*curvature e x a i j k:=by
   intro a;rw[sMl];refine sCg rfl fun c _=>by ring
  simp_rw[N]
  have J:∀ a,∑ c,(z3 T x)⁻¹ i c*z3 T x c a=if i=a then 1 else 0:=by
   intro a
   have:=congrFun (congrFun L i) a
   simpa[mAp,oAp] using this
  simp_rw[J];simp
 rw[O];simp_rw[qq l h z A t v w o f g s _ _ j k];simp only[ricci];have N:∑ c,∑ i,(z3 T x)⁻¹ i c * (∑ p,∑ q,∑ r,curvature b (T x) c p q r * z3 T x p i*z3 T x q j*z3 T x r k) = ∑ c,∑ p,∑ q,∑ r,(∑ i,z3 T x p i*(z3 T x)⁻¹ i c) *
    (curvature b (T x) c p q r*z3 T x q j*z3 T x r k):=by
  refine sCg rfl fun c _=>?_
  simp_rw[mSm,sMl];rw[sCm]
  refine sCg rfl fun p _=>?_
  rw[sCm]
  refine sCg rfl fun q _=>?_
  rw[sCm]
  refine sCg rfl fun r _=>sCg rfl fun i _=>by ring
 rw[N]
 have C:∀ p c,∑ i,z3 T x p i*(z3 T x)⁻¹ i c=if p=c then 1 else 0:=by
  intro p c
  have:=congrFun (congrFun K p) c
  simpa[mAp,oAp] using this
 simp_rw[C];have B:∀ c,∑ p,∑ q,∑ r, (if p=c then (1:ℝ) else 0) * (curvature b (T x) c p q r*z3 T x q j*z3 T x r k) =
   ∑ q,∑ r,curvature b (T x) c c q r*z3 T x q j*z3 T x r k:=by
  intro c;have D:∀ p,∑ q,∑ r, (if p=c then (1:ℝ) else 0) * (curvature b (T x) c p q r*z3 T x q j*z3 T x r k) =
    if p=c then ∑ q,∑ r,curvature b (T x) c p q r*z3 T x q j*z3 T x r k else 0:=by
   intro p
   by_cases hp:p=c<;>simp[hp]
  simp_rw[D];simp
 simp_rw[B];rw[sCm]
 conv_lhs=>arg 2;ext q;rw[sCm]
 refine sCg rfl fun q _=>sCg rfl fun r _=>?_
 simp_rw[sMl]
end PureMetricCalculus
section ChartMetricBridge
variable {m:ℕ} {M:Type}
 [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
lemma zp (p:M) (x:Md m):(chartMetric m p x).IsSymm:=by
 ext i j
 change chartMetric m p x j i=chartMetric m p x i j
 simp only[chartMetric];exact real_inner_comm (F:=TSp (𝓡 m) ((cA m p).symm x)) _ _
lemma zE (p:M) {x:Md m} (v:Fin m->ℝ) :
  let D:=mfderiv (𝓡 m) (𝓡 m) (cA m p).symm x;let w:Md m:=WithLp.toLp 2 v
  ∑ i,∑ j,chartMetric m p x i j*v i*v j=‖D w‖ ^ 2:=by
 intro D w;have b:(w:TSp (𝓡 m) x) =
   ∑ i,(v i•eS i (1:ℝ):TSp (𝓡 m) x):=by
  ext k;simp[w,sAp,pSg]
 have a:D w=∑ i,v i•D (eS i 1):=by
  have c:D (∑ i:Fin m,(v i•eS i (1:ℝ):TSp (𝓡 m) x)) = ∑ i:Fin m,v i•D (eS i 1) := (map_sum D (fun i:Fin m=>(v i•eS i (1:ℝ):TSp (𝓡 m) x)) Finset.univ).trans
    (sCg rfl fun i _=>map_smul D (v i) _)
  exact (congrArg D b).trans c
 rw[← real_inner_self_eq_norm_sq,a,sum_inner]
 refine sCg rfl fun i _=>?_
 rw[inner_sum]
 refine sCg rfl fun j _=>?_
 rw[real_inner_smul_left,real_inner_smul_right];simp only[chartMetric];ring
lemma zz (p:M) {x:Md m} (a:x∈(cA m p).target) : (chartMetric m p x).PosDef:=by
 rw[Matrix.posDef_iff_dotProduct_mulVec]
 refine⟨?_,fun v k=>?_⟩
 · ext i j;simp only[Matrix.conjTranspose_apply,star_trivial];exact (congrFun (congrFun (zp p x) i) j)
 · have c:star v ⬝ᵥ (chartMetric m p x).mulVec v =
       ∑ i,∑ j,chartMetric m p x i j*v i*v j:=by
     simp only[dotProduct,Matrix.mulVec,star_trivial,mSm]
     refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
   rw[c,zE p v];have b:(mfderiv (𝓡 m) (𝓡 m) (cA m p) ((cA m p).symm x)).comp
       (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm x) =
       cId ℝ (TSp (𝓡 m) x):=by
     have q:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m p) ((cA m p).symm x) :=
       ((cMC (n:=∞)).mdifferentiableOn (by simp) _
         ((cA m p).map_target a)).mdifferentiableAt
         ((cA m p).open_source.mem_nhds ((cA m p).map_target a))
     have o:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m p).symm x :=
       ((cMS (n:=∞)).mdifferentiableOn (by simp) _ a).mdifferentiableAt
         ((cA m p).open_target.mem_nhds a)
     rw[← mfderiv_comp x q o]
     have e:((cA m p)∘(cA m p).symm) =ᶠ[𝓝 x] id:=by
       filter_upwards[(cA m p).open_target.mem_nhds a] with y h
       exact (cA m p).right_inv h
     rw[e.mfderiv_eq,mfderiv_id]
   have d:mfderiv (𝓡 m) (𝓡 m) (cA m p).symm x (WithLp.toLp 2 v)≠0:=by
     intro r;have g:=congrArg (mfderiv (𝓡 m) (𝓡 m) (cA m p) ((cA m p).symm x)) r;rw[map_zero] at g
     have f:((mfderiv (𝓡 m) (𝓡 m) (cA m p) ((cA m p).symm x)).comp
         (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm x)) (WithLp.toLp 2 v)=0:=g
     rw[b] at f;have l:(WithLp.toLp 2 v:Md m)=0:=f;apply k
     funext i
     exact congrArg (fun z:Md m=>z i) l
   exact pPs (norm_pos_iff.mpr d) 2
lemma zi (p:M) (i j:Fin m) : ContDiffOn ℝ ∞ (fun x=>chartMetric m p x i j) (cA m p).target:=by
 rw[← cMD];have b:∀ k:Fin m,ContMDiffOn (𝓡 m) ((𝓡 m).prod 𝓘(ℝ,Md m)) ∞
   (fun x:Md m=>TotalSpace.mk' (Md m) ((cA m p).symm x)
    (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm x (eS k 1)))
   (cA m p).target:=by
  intro k;have h:ContMDiffOn (𝓡 m) (𝓡 m) ∞ (cA m p).symm (cA m p).target := cMS;have g:ContMDiffOn ((𝓡 m).prod 𝓘(ℝ,Md m)) ((𝓡 m).prod 𝓘(ℝ,Md m)) ∞
    (tangentMapWithin (𝓡 m) (𝓡 m) (cA m p).symm (cA m p).target)
    (TotalSpace.proj ⁻¹' (cA m p).target) :=
   h.contMDiffOn_tangentMapWithin (by simp) ((cA m p).open_target.uniqueMDiffOn)
  have c:ContMDiffOn (𝓡 m) ((𝓡 m).prod 𝓘(ℝ,Md m)) ∞
    (fun x:Md m=>(TotalSpace.mk' (Md m) x
     (eS k (1:ℝ)):TangentBundle (𝓡 m) (Md m)))
    (cA m p).target:=by
   intro x d;rw[contMDiffWithinAt_totalSpace];refine⟨contMDiffWithinAt_id,?_⟩
   have e:ContMDiffWithinAt (𝓡 m) 𝓘(ℝ,Md m) ∞
     (fun _:Md m=>eS k (1:ℝ)) (cA m p).target x :=
    contMDiffWithinAt_const
   simpa[TangentBundle.trivializationAt_apply] using e
  have a:=g.comp c (fun _ d=>d)
  refine a.congr fun x d=>?_
  simp only[Function.comp_apply,tangentMapWithin,TotalSpace.mk'];congr 1
  exact congrArg (fun L=>L (eS k 1))
   (mfderivWithin_of_isOpen (I:=𝓡 m) (I':=𝓡 m)
    (f:=(cA m p).symm) (cA m p).open_target d).symm
 exact ContMDiffOn.inner_bundle (b i) (b j)
lemma zc (p:M) : IsRiemMetricOn (chartMetric m p) (cA m p).target where
 isOpen:=(cA m p).open_target
 contDiff_entry:=zi p
 symm:=fun x _=>zp p x
 posDef:=fun x hx=>zz p hx
lemma zS (p q:M) {u:Md m}
  (a:u∈((cA m p).symm.trans (cA m q)).source) (i j:Fin m) :
  let T:=(cA m p).symm.trans (cA m q)
  chartMetric m p u i j =
   ∑ c,∑ d,chartMetric m q (T u) c d*z3 T u c i*z3 T u d j:=by
 intro T;have v:(cA m p).symm u∈(cA m q).source:=a.2;have A:T u∈(cA m q).target:=(cA m q).map_source v;have g:(cA m p).symm =ᶠ[𝓝 u]
   (cA m q).symm∘T:=by
  filter_upwards[T.open_source.mem_nhds a] with y s
  simp only[Function.comp_apply,T,oTa];exact ((cA m q).left_inv s.2).symm
 have z:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m q).symm (T u) :=
  ((cMS (n:=∞)).mdifferentiableOn (by simp) _ A).mdifferentiableAt
   ((cA m q).open_target.mem_nhds A)
 have o:MDifferentiableAt (𝓡 m) (𝓡 m) T u:=by
  have r:ContMDiffOn (𝓡 m) (𝓡 m) ∞ T T.source := ((cMC (n:=∞) (x:=q)).comp
    ((cMS (n:=∞) (x:=p)).mono (fun _ s=>s.1))
    (fun _ s=>s.2))
  exact (r.mdifferentiableOn (by simp) _ a).mdifferentiableAt (T.open_source.mem_nhds a)
 have N:mfderiv (𝓡 m) (𝓡 m) (cA m p).symm u =
   (mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u)).comp (mfderiv (𝓡 m) (𝓡 m) T u):=by
  rw[g.mfderiv_eq];exact mfderiv_comp u z o
 have h:∀ k:Fin m,mfderiv (𝓡 m) (𝓡 m) T u (eS k 1) =
   ∑ c,z3 T u c k•(eS c (1:ℝ):TSp (𝓡 m) (T u)):=by
  intro k;rw[mfderiv_eq_fderiv];have t:fderiv ℝ T u (eS k 1) =
    ∑ c,z3 T u c k•eS c (1:ℝ):=by
   ext c;have w:(∑ x,z3 T u x k•eS x (1:ℝ)).ofLp c =
     z3 T u c k:=by
    simp[sAp,pSg]
   rw[w];have l:DifferentiableAt ℝ T u:=mdifferentiableAt_iff_differentiableAt.mp o;let B:Md m →L[ℝ] ℝ:=pJ c
   have D:fderiv ℝ (fun y=>(T y) c) u=B.comp (fderiv ℝ T u):=by
    change fderiv ℝ (B∘T) u=_
    rw[fderiv_comp u B.differentiableAt l,ContinuousLinearMap.fderiv]
   simp only[z3,coordinateDerivative,D];rfl
  exact t
 have b:∀ k:Fin m, mfderiv (𝓡 m) (𝓡 m) (cA m p).symm u (eS k 1) = ∑ c,z3 T u c k •
    mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS c 1):=by
  intro k
  have K:=congrArg (fun L=>L (eS k (1:ℝ):TSp (𝓡 m) u)) N
  change mfderiv (𝓡 m) (𝓡 m) (cA m p).symm u (eS k 1) = mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u)
    (mfderiv (𝓡 m) (𝓡 m) T u (eS k 1)) at K
  have f:mfderiv (𝓡 m) (𝓡 m) T u (eS k 1) = ∑ c:Fin m,(z3 T u c k•eS c (1:ℝ):TSp (𝓡 m) (T u)) := h k;have O:mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u)
    (∑ c:Fin m,(z3 T u c k•eS c (1:ℝ):TSp (𝓡 m) (T u))) =
    ∑ c:Fin m,z3 T u c k •
     mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS c 1) :=
   (map_sum (mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u))
    (fun c:Fin m=>(z3 T u c k•eS c (1:ℝ):TSp (𝓡 m) (T u)))
    Finset.univ).trans (sCg rfl fun c _=>map_smul _ _ _)
  exact K.trans ((congrArg (mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u)) f).trans O)
 have C:(cA m p).symm u=(cA m q).symm (T u) := ((cA m q).left_inv v).symm;have e : inner ℝ (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm u (eS i 1))
    (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm u (eS j 1)) =
   ∑ c,∑ d,chartMetric m q (T u) c d*z3 T u c i*z3 T u d j:=by
  rw[b i,b j];have J : @inner ℝ (TSp (𝓡 m) ((cA m p).symm u)) _
     (∑ c,z3 T u c i •
      mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS c 1))
     (∑ d,z3 T u d j •
      mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS d 1)) =
    @inner ℝ (TSp (𝓡 m) ((cA m q).symm (T u))) _
     (∑ c,z3 T u c i •
      mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS c 1))
     (∑ d,z3 T u d j •
      mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (T u) (eS d 1)):=by
   rw[C]
  refine J.trans ?_
  rw[sum_inner]
  refine sCg rfl fun c _=>?_
  rw[inner_sum]
  refine sCg rfl fun d _=>?_
  rw[real_inner_smul_left,real_inner_smul_right];simp only[chartMetric];ring
 exact e
lemma ql (c:RicciNonneg m M) (p:M) {x:Md m} (d:x∈(cA m p).target) (v:Fin m->ℝ) : 0<=∑ j,∑ k,ricci (chartMetric m p) x j k*v j*v k:=by
 let z:M:=(cA m p).symm x;let T:=(cA m p).symm.trans (cA m z);let S:=(cA m z).symm.trans (cA m p);have Q:x∈T.source:=⟨d,mCS (Md m) z⟩
 have l:ContDiffOn ℝ ∞ T T.source:=by
   rw[← cMD]
   exact ((cMC (n:=∞) (x:=z)).comp
     ((cMS (n:=∞) (x:=p)).mono (fun _ e=>e.1))
     (fun _ e=>e.2))
 have o:ContDiffOn ℝ ∞ S T.target:=by
   rw[← cMD];have J:T.target=S.source:=rfl;rw[J]
   exact ((cMC (n:=∞) (x:=p)).comp
     ((cMS (n:=∞) (x:=z)).mono (fun _ e=>e.1))
     (fun _ e=>e.2))
 have C:IsRiemMetricOn (chartMetric m p) T.source :=
   { isOpen:=T.open_source
     contDiff_entry:=fun i j=>(zi p i j).mono (fun _ e=>e.1)
     symm:=fun u _=>zp p u
     posDef:=fun u f=>zz p f.1 }
 have B:IsRiemMetricOn (chartMetric m z) T.target :=
   { isOpen:=T.open_target
     contDiff_entry:=fun i j=>(zi z i j).mono (fun _ e=>e.1)
     symm:=fun u _=>zp z u
     posDef:=fun u f=>zz z f.1 }
 have O:∀ u∈T.source,S (T u)=u:=fun u f=>T.left_inv f
 have V:∀ y∈T.target,T (S y)=y:=fun y e=>T.right_inv e
 have D:∀ u∈T.source,IsUnit (z3 T u).det:=by
   intro u f
   have K:z3 S (T u)*z3 T u=1:=by
     have U:DifferentiableAt ℝ S (T u) :=
       (o.differentiableOn (by simp) (T u) (T.map_source f)).differentiableAt
         (T.open_target.mem_nhds (T.map_source f))
     have R:DifferentiableAt ℝ T u :=
       (l.differentiableOn (by simp) u f).differentiableAt (T.open_source.mem_nhds f)
     ext a b;rw[mAp,oAp]
     have A:(fun y=>(S (T y)) a) =ᶠ[𝓝 u] fun y=>y a:=by filter_upwards[T.open_source.mem_nhds f] with y e using by rw[O y e]
     let P:Md m →L[ℝ] ℝ:=pJ a
     have N:DifferentiableAt ℝ (fun y=>(S y) a) (T u):=P.differentiableAt.comp (T u) U
     have W:=zJ b N R;rw[zb b A] at W
     have h2:coordinateDerivative b (fun y:Md m=>y a) u=if a=b then 1 else 0:=by
       simp only[coordinateDerivative]
       change fderiv ℝ P u (eS b 1)=_
       rw[ContinuousLinearMap.fderiv];simp[P]
     rw[h2] at W;simpa[z3] using W.symm
   have t:(z3 S (T u)).det*(z3 T u).det=1:=by rw[← dMl,K,dOn]
   exact isUnit_iff_ne_zero.mpr fun h0=>by
     rw[h0,mul_zero] at t;exact zero_ne_one t
 have h:=qA C B l o T.mapsTo T.mapsTo_symm O V D
   (fun u f i j=>zS p z f i j) Q
 let w:Fin m->ℝ:=fun q=>∑ j,z3 T x q j*v j
 have g:∑ j,∑ k,ricci (chartMetric m p) x j k*v j*v k =
     ∑ q,∑ r,ricci (chartMetric m z) (cA m z z) q r*w q*w r:=by
   have s:T x=cA m z z:=rfl;simp_rw[h,s,w]
   trans ∑ j,∑ k,∑ q,∑ r, ricci (chartMetric m z) (cA m z z) q r * z3 T x q j*z3 T x r k*v j*v k
   · refine sCg rfl fun j _=>sCg rfl fun k _=>?_
     simp_rw[sMl]
   · rw[sCm]
     conv_lhs =>
       arg 2;ext k;rw[sCm]
     rw[sCm]
     conv_lhs =>
       arg 2;ext q;rw[sCm]
       arg 2;ext j;rw[sCm]
     conv_lhs =>
       arg 2;ext q;rw[sCm]
     refine sCg rfl fun q _=>sCg rfl fun r _=>?_
     simp_rw[mSm,sMl];rw[sCm]
     refine sCg rfl fun j _=>sCg rfl fun k _=>by ring
 rw[g];exact c z w
end ChartMetricBridge
section ODEFlowSmoothness
lemma yL {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {a c b:ℝ} (p:a<=c) (o:c<=b)
   {h g d e:ℝ->E}
   (l:∀ t∈Icc a c,HasDerivWithinAt h (d t) (Icc a c) t)
   (k:∀ t∈Icc c b,HasDerivWithinAt g (e t) (Icc c b) t)
   (j:h c=g c) (f:d c=e c) :
   let y:ℝ->E:=fun t=>if t<=c then h t else g t
   let y':ℝ->E:=fun t=>if t<=c then d t else e t
   ∀ t∈Icc a b,HasDerivWithinAt y (y' t) (Icc a b) t:=by
 intro y y' t A
 by_cases hlt:t < c
 · have v:Icc a c∈𝓝[Icc a b] t:=by
     rw[mNw]
     exact⟨Iio c,iIm hlt,fun s u=>⟨u.2.1,(mem_Iio.mp u.1).le⟩⟩
   have J:HasDerivWithinAt h (d t) (Icc a b) t := (l t ⟨A.1,hlt.le⟩).mono_of_mem_nhdsWithin v
   have r:y =ᶠ[𝓝[Icc a b] t] h:=by
     filter_upwards[nLn (iIm hlt)] with s u
     simp[y,(mem_Iio.mp u).le]
   have q:y' t=d t:=by simp[y',hlt.le]
   rw[q]
   exact J.congr_of_eventuallyEq r (by simp[y,hlt.le])
 · by_cases hgt:c < t
   · have v:Icc c b∈𝓝[Icc a b] t:=by
      rw[mNw]
      exact⟨Ioi c,iOm hgt,fun s u=>⟨(mem_Ioi.mp u.1).le,u.2.2⟩⟩
     have D:HasDerivWithinAt g (e t) (Icc a b) t := (k t ⟨hgt.le,A.2⟩).mono_of_mem_nhdsWithin v
     have r:y =ᶠ[𝓝[Icc a b] t] g:=by
      filter_upwards[nLn (iOm hgt)] with s u
      simp[y,not_le.mpr (mem_Ioi.mp u)]
     have q:y' t=e t:=by simp[y',not_le.mpr hgt]
     rw[q]
     exact D.congr_of_eventuallyEq r (by simp[y,not_le.mpr hgt])
   · have z:t=c:=lAn (not_lt.mp hgt) (not_lt.mp hlt);subst z;have w:Icc a b=Icc a t∪Icc t b:=(Icc_union_Icc_eq_Icc p o).symm;rw[w];have C:HasDerivWithinAt y (d t) (Icc a t) t :=
      (l t ⟨p,lRf⟩).congr (fun s u=>by simp[y,u.2]) (by simp[y])
     have B:HasDerivWithinAt y (d t) (Icc t b) t:=by
      rw[f]
      refine (k t ⟨lRf,o⟩).congr (fun s u=>?_) (by simp[y,j])
      by_cases hsc:s<=t
      · have x:s=t:=lAn hsc u.1;simp[y,x,j]
      · simp[y,hsc]
     have q:y' t=d t:=by simp[y']
     rw[q];exact C.union B
lemma yH {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   {a b:ℝ} (f:a<=b) (A:ℝ->(E →L[ℝ] E)) (g:ContinuousOn A (Icc a b)) (e:E) :
   ∃ y:ℝ->E,y a=e/\∀ t∈Icc a b,HasDerivWithinAt y (A t (y t)) (Icc a b) t:=by
 obtain⟨h4,U⟩:=(isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn g
 set M:ℝ:=max h4 1 with hM_def
 have h:0 < M:=lLL zLt (mxR _ _)
 have u:∀ t∈Icc a b,‖A t‖<=M:=fun t x=>(U t x).trans (mxL _ _)
 set δ:ℝ:=1/(2*M) with hδ_def
 have l:0 < δ:=by positivity
 have O:∀ (c d:ℝ) (q:c<=d) (hc:a<=c) (hd:d<=b) (p:d-c<=δ) (j:E),
     ∃ z:ℝ->E,z c=j/\∀ t∈Icc c d,HasDerivWithinAt z (A t (z t)) (Icc c d) t:=by
   intro c d q hc hd p j
   let R:NNReal:=⟨‖j‖+1,by positivity⟩
   let L:NNReal:=⟨M*(2*‖j‖+1),by positivity⟩
   let K:NNReal:=⟨M,h.le⟩
   have h7:IsPicardLindelof (fun t v=>A t v) ⟨c,left_mem_Icc.mpr q⟩ j R 0 L K:=by
     refine
       { lipschitzOnWith:=fun t x=>LipschitzOnWith.of_dist_le_mul fun v _ w _=>?_
         continuousOn:=fun v _=>?_
         norm_le:=fun t x v hv=>?_
         mul_max_le:=?_ }
     · rw[dEn,dEn,← map_sub];exact (A t).le_opNorm (v-w) |>.trans
         (mlR (u t (Icc_subset_Icc hc hd x)) (nNn _))
     · exact (ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn
         (g.mono (Icc_subset_Icc hc hd))
     · have r:‖v‖<=2*‖j‖+1:=by
         have C:‖v-j‖<=(R:ℝ):=by simpa[mem_closedBall,dEn] using hv
         have h2:‖v‖<=‖v-j‖+‖j‖:=by simpa using nAl (v-j) j
         have hR:(R:ℝ)=‖j‖+1:=rfl;linarith
       exact ((A t).le_opNorm v).trans <|
         (mlR (u t (Icc_subset_Icc hc hd x)) (nNn v)).trans <|
         mlL r h.le
     · simp only[sub_self,max_eq_left (sub_nonneg.mpr q),NNReal.coe_zero,sub_zero];have hL:(L:ℝ)=M*(2*‖j‖+1):=rfl;have hR:(R:ℝ)=‖j‖+1:=rfl;rw[hL,hR]
       calc M*(2*‖j‖+1)*(d-c)
           ≤ M*(2*‖j‖+1)*δ :=
             mlL p (by positivity)
         _=(2*‖j‖+1)/2:=by rw[hδ_def];field_simp [h.ne']
         _<=‖j‖+1:=by linarith
   exact h7.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
 have h3:∀ k:ℕ,∃ y:ℝ->E,y a=e ∧
     ∀ t∈Icc a (min b (a+k*δ)),
       HasDerivWithinAt y (A t (y t)) (Icc a (min b (a+k*δ))) t:=by
   intro k
   induction k with
   | zero =>
     have W:min b (a+(0:ℕ)*δ)=a:=by simp[f]
     rw[W]
     refine⟨fun _=>e,rfl,fun t x=>?_⟩
     have h6:t=a:=lAn x.2 x.1;rw[h6,Icc_self,hasDerivWithinAt_iff_tendsto_slope];simp
   | succ k ih =>
     obtain⟨D,B,N⟩:=ih
     set c:=min b (a+k*δ)
     set d:=min b (a+(k+1:ℕ)*δ)
     have T:a<=c:=lMn f (by nlinarith[nCn (α:=ℝ) k])
     have k0:c<=b:=mnL _ _
     have q:c<=d:=min_le_min_left b (by push_cast;linarith)
     have h8:d<=b:=mnL _ _
     have h0:d-c<=δ:=by
       by_cases C:b<=a+k*δ
       · have s:c=b:=min_eq_left C
         have S:d=b:=min_eq_left (C.trans (by push_cast;linarith))
         rw[s,S,sub_self];exact l.le
       · push Not at C
         have s:c=a+k*δ:=min_eq_right C.le;have Q:d<=a+(k+1:ℕ)*δ:=mnR _ _
         push_cast at Q
         linarith
     obtain⟨V,o,J⟩:=O c d q T h8 h0 (D c)
     refine⟨fun t=>if t<=c then D t else V t,by simp[T,B],?_⟩
     have P:=yL T q N J o.symm
       (by rw[o])
     intro t x;have C:=P t x
     by_cases htc:t<=c
     · simpa[htc] using C
     · simpa[htc] using C
 obtain⟨k,hk⟩:=exists_nat_gt ((b-a)/δ)
 have h9:b<=a+k*δ:=by
   have C:=(div_lt_iff₀ l).mp hk;linarith
 obtain⟨y,h5,hy⟩:=h3 k;rw[min_eq_left h9] at hy;exact⟨y,h5,hy⟩
lemma yM {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b:ℝ} (c:a<=b) (A:ℝ->(E →L[ℝ] E)) (d:ContinuousOn A (Icc a b)) : ∃ L:ℝ->(E →L[ℝ] E),L a=cId ℝ E ∧ ∀ t∈Icc a b,HasDerivWithinAt L ((A t).comp (L t)) (Icc a b) t:=by
 let f:ℝ->((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) := fun t=>ContinuousLinearMap.compL ℝ E E E (A t)
 have e:ContinuousOn f (Icc a b) := (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn d;exact yH c f e (cId ℝ E)
lemma q5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] {U:Set E} (e:IsOpen U) {F:E->E} (j:ContDiffOn ℝ 1 F U)
   {a b:ℝ} (k:a<=b) {y₀:E} {Φ:E->ℝ->E}
   (d:∃ δ₀ > 0,∀ x∈ball y₀ δ₀,Φ x a=x/\(∀ t∈Icc a b,Φ x t∈U) ∧
     ∀ t∈Icc a b,HasDerivWithinAt (Φ x) (F (Φ x t)) (Icc a b) t)
   {L:ℝ->(E →L[ℝ] E)} (f:L a=cId ℝ E)
   (h:∀ t∈Icc a b,HasDerivWithinAt L ((fderiv ℝ F (Φ y₀ t)).comp (L t)) (Icc a b) t) :
   ∀ t∈Icc a b,HasStrictFDerivAt (fun x=>Φ x t) (L t) y₀:=by
 obtain⟨δ₀,h3,d⟩:=d;have w:y₀∈ball y₀ δ₀:=mem_ball_self h3
 have B:ContinuousOn (Φ y₀) (Icc a b) := fun t y=>((d y₀ w).2.2 t y).continuousWithinAt
 have b0:IsCompact (Φ y₀ '' Icc a b):=isCompact_Icc.image_of_continuousOn B
 have hn:Φ y₀ '' Icc a b⊆U:=by
   rintro _ ⟨t,y,rfl⟩
   exact (d y₀ w).2.1 t y
 obtain⟨ρ,h4,b6⟩:=b0.exists_thickening_subset_open e hn
 set ρ₂:ℝ:=ρ/2
 have v:0 < ρ₂:=hPs h4
 set N:Set E:=cthickening ρ₂ (Φ y₀ '' Icc a b)
 have R:N⊆U := (cthickening_subset_thickening' h4 (half_lt_self h4) _).trans b6;have a9:IsCompact N:=b0.cthickening
 have T:∀ z∈U,DifferentiableAt ℝ F z:=fun z P =>
   (j.differentiableOn one_ne_zero z P).differentiableAt (e.mem_nhds P)
 have b5:ContinuousOn (fderiv ℝ F) U:=by
   have h1:=j.continuousOn_fderivWithin e.uniqueDiffOn lRf
   exact h1.congr fun z P=>(fderivWithin_of_isOpen e P).symm
 have he:ContinuousOn (fderiv ℝ F) N:=b5.mono R;obtain⟨ko,ka⟩:=a9.exists_bound_of_continuousOn he
 set K:ℝ:=max ko 1
 have C:0 < K:=lLL zLt (mxR _ _)
 have k7:∀ z∈N,‖fderiv ℝ F z‖<=K:=fun z P=>(ka z P).trans (mxL _ _)
 have A:0 < Real.exp (K*(b-a)):=ePs _;have k4:∀ x∈ball y₀ (min δ₀ (ρ₂/(2*Real.exp (K*(b-a))))),
     ∀ t∈Icc a b,‖Φ x t-Φ y₀ t‖<=‖x-y₀‖*Real.exp (K*(t-a)):=by
   intro x hx;have b1:x∈ball y₀ δ₀:=lLL (mem_ball.mp hx) (mnL _ _)
   have Q:ContinuousOn (Φ x) (Icc a b) := fun t y=>((d x b1).2.2 t y).continuousWithinAt
   have b8:‖x-y₀‖ < ρ₂/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp hx) (mnR _ _)
   have u:∀ t∈Icc a b,closedBall (Φ y₀ t) ρ₂⊆N:=by intro t y z P;exact mem_cthickening_of_dist_le z (Φ y₀ t) ρ₂ _ (mem_image_of_mem _ y) (mem_closedBall.mp P)
   have hl:∀ t∈Icc a b,‖Φ x t-Φ y₀ t‖ < ρ₂:=by
     by_contra hnot
     push Not at hnot
     let S:Set ℝ:={t∈Icc a b | ρ₂<=‖Φ x t-Φ y₀ t‖}
     have hw:S.Nonempty:=by obtain⟨t,y,ks⟩:=hnot;exact⟨t,y,ks⟩
     have k6:BddBelow S:=⟨a,fun _ hs=>hs.1.1⟩
     set t₁:=sInf S
     have a8:IsClosed S:=by
       have a5:ContinuousOn (fun t=>‖Φ x t-Φ y₀ t‖) (Icc a b) := (Q.sub B).norm
       have h1:S=Icc a b∩(fun t=>‖Φ x t-Φ y₀ t‖) ⁻¹' Ici ρ₂:=by ext t;simp[S]
       rw[h1];exact a5.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
     have D:t₁∈S:=a8.csInf_mem hw k6;have q:t₁∈Icc a b:=D.1
     have a1:∀ t∈Icc a t₁,‖Φ x t-Φ y₀ t‖<=ρ₂:=by
       intro t y
       rcases y.2.eq_or_lt with rfl | hlt
       · by_contra hgt
         push Not at hgt
         have kt:‖Φ x a-Φ y₀ a‖ < ρ₂:=by
           rw[(d x b1).1,(d y₀ w).1]
           have h1:1<=Real.exp (K*(b-a)):=Real.one_le_exp (by positivity)
           have h2:ρ₂/(2*Real.exp (K*(b-a)))<=ρ₂/2 :=
             div_le_div_of_nonneg_left v.le (by norm_num) (by linarith)
           linarith
         have a0:a < t₁:=by
           rcases q.1.eq_or_lt with heq | hlt'
           · exfalso;rw[← heq] at D;linarith[D.2]
           · exact hlt'
         have a4:ContinuousWithinAt (fun t=>‖Φ x t-Φ y₀ t‖) (Icc a t₁) t₁ := ((Q.sub B).norm.mono
             (Icc_subset_Icc_right q.2)) t₁ (right_mem_Icc.mpr q.1)
         have kn:{s | ρ₂ < ‖Φ x s-Φ y₀ s‖}∈𝓝[Icc a t₁] t₁ := a4.eventually (iOm hgt);rw[Metric.mem_nhdsWithin_iff] at kn;obtain⟨ε,h5,kr⟩:=kn
         set s:=max a (t₁-ε/2)
         have a6:s < t₁:=max_lt a0 (by linarith)
         have k5:s∈Icc a t₁:=⟨mxL _ _,a6.le⟩
         have hc:s∈ball t₁ ε:=by
           rw[mem_ball,rDe,abs_of_neg (sub_neg.mpr a6)]
           have:t₁-ε/2<=s:=mxR _ _
           linarith
         have ho:ρ₂ < ‖Φ x s-Φ y₀ s‖:=kr ⟨hc,k5⟩;have kg:s∈S:=⟨⟨k5.1,k5.2.trans q.2⟩,ho.le⟩;exact not_lt.mpr (csInf_le k6 kg) a6
       · by_contra hgt
         push Not at hgt
         have ke:t∈S:=⟨⟨y.1,y.2.trans q.2⟩,hgt.le⟩;exact not_lt.mpr (csInf_le k6 ke) hlt
     have k0:∀ t∈Icc a t₁,‖Φ x t-Φ y₀ t‖<=gronwallBound ‖x-y₀‖ K 0 (t-a):=by
       refine nGr
         (f':=fun t=>F (Φ x t)-F (Φ y₀ t))
         ((Q.sub B).mono (Icc_subset_Icc_right q.2)) ?_ ?_ ?_
       · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le.trans q.2⟩;have h1:=((d x b1).2.2 t p).sub ((d y₀ w).2.2 t p)
         exact h1.mono_of_mem_nhdsWithin (by
           rw[mNw]
           exact⟨Iio b,iIm (y.2.trans_le q.2), fun s hs=>⟨y.1.trans hs.2,hs.1.le⟩⟩)
       · rw[(d x b1).1,(d y₀ w).1]
       · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le.trans q.2⟩
         have a7:Convex ℝ (closedBall (Φ y₀ t) ρ₂):=convex_closedBall _ _
         have hv:∀ z∈closedBall (Φ y₀ t) ρ₂,DifferentiableAt ℝ F z := fun z P=>T z (R (u t p P))
         have hm:∀ z∈closedBall (Φ y₀ t) ρ₂,‖fderiv ℝ F z‖<=K := fun z P=>k7 z (u t p P)
         have h1:=a7.norm_image_sub_le_of_norm_fderiv_le hv hm
           (mem_closedBall_self v.le)
           (mem_closedBall.mpr (by rw[dEn];exact a1 t ⟨y.1,y.2.le⟩))
         simpa using h1
     have hk:=k0 t₁ (right_mem_Icc.mpr q.1);rw[gronwallBound_ε0] at hk
     have hr:‖x-y₀‖*Real.exp (K*(t₁-a)) < ρ₂:=by
       calc ‖x-y₀‖*Real.exp (K*(t₁-a))
           ≤ ‖x-y₀‖*Real.exp (K*(b-a)) := mlL (Real.exp_le_exp.mpr
               (mlL (sub_le_sub_right q.2 a) C.le))
               (nNn _)
         _ < (ρ₂/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)) := mLtR b8 A
         _=ρ₂/2:=by field_simp [A.ne']
         _ < ρ₂:=half_lt_self v
     linarith[D.2]
   have k0:∀ t∈Icc a b,‖Φ x t-Φ y₀ t‖<=gronwallBound ‖x-y₀‖ K 0 (t-a):=by
     refine nGr
       (f':=fun t=>F (Φ x t)-F (Φ y₀ t)) (Q.sub B) ?_ ?_ ?_
     · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩;have h1:=((d x b1).2.2 t p).sub ((d y₀ w).2.2 t p)
       exact h1.mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio b,iIm y.2,fun s hs=>⟨y.1.trans hs.2,hs.1.le⟩⟩)
     · rw[(d x b1).1,(d y₀ w).1]
     · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩
       have a7:Convex ℝ (closedBall (Φ y₀ t) ρ₂):=convex_closedBall _ _
       have h1:=a7.norm_image_sub_le_of_norm_fderiv_le
         (fun z P=>T z (R (u t p P)))
         (fun z P=>k7 z (u t p P))
         (mem_closedBall_self v.le)
         (mem_closedBall.mpr (by rw[dEn];exact (hl t p).le))
       simpa using h1
   intro t y;simpa[gronwallBound_ε0] using k0 t y
 have kd:UniformContinuousOn (fderiv ℝ F) N:=a9.uniformContinuousOn_of_continuous he
 set δ₁:ℝ:=min δ₀ (ρ₂/(2*Real.exp (K*(b-a))))
 have k9:0 < δ₁:=ltM h3 (by positivity)
 have kl:∀ o∈ball y₀ δ₁,∀ l∈ball y₀ δ₁,∀ t∈Icc a b,
     ‖Φ o t-Φ l t‖<=‖o-l‖*Real.exp (K*(t-a)):=by
   intro o W l V;have k3:o∈ball y₀ δ₀:=lLL (mem_ball.mp W) (mnL _ _);have k2:l∈ball y₀ δ₀:=lLL (mem_ball.mp V) (mnL _ _)
   have O:ContinuousOn (Φ o) (Icc a b) := fun t y=>((d o k3).2.2 t y).continuousWithinAt
   have J:ContinuousOn (Φ l) (Icc a b) := fun t y=>((d l k2).2.2 t y).continuousWithinAt
   have k0:∀ t∈Icc a b,‖Φ o t-Φ l t‖<=gronwallBound ‖o-l‖ K 0 (t-a):=by
     refine nGr
       (f':=fun t=>F (Φ o t)-F (Φ l t)) (O.sub J) ?_ ?_ ?_
     · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩;have h1:=((d o k3).2.2 t p).sub ((d l k2).2.2 t p)
       exact h1.mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio b,iIm y.2,fun s hs=>⟨y.1.trans hs.2,hs.1.le⟩⟩)
     · rw[(d o k3).1,(d l k2).1]
     · intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩
       have u:closedBall (Φ y₀ t) ρ₂⊆N:=fun z P =>
         mem_cthickening_of_dist_le z (Φ y₀ t) ρ₂ _ (mem_image_of_mem _ p) (mem_closedBall.mp P)
       have hq:Φ o t∈closedBall (Φ y₀ t) ρ₂:=by
         rw[mem_closedBall,dEn]
         calc ‖Φ o t-Φ y₀ t‖
             ≤ ‖o-y₀‖*Real.exp (K*(t-a)):=k4 o W t p
           _<=‖o-y₀‖*Real.exp (K*(b-a)) := mlL (Real.exp_le_exp.mpr
                 (mlL (sub_le_sub_right p.2 a) C.le))
                 (nNn _)
           _<=(ρ₂/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)):=by
               have ha:‖o-y₀‖ < ρ₂/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp W) (mnR _ _)
               exact mlR ha.le A.le
           _=ρ₂/2:=by field_simp [A.ne']
           _<=ρ₂:=half_le_self v.le
       have hp:Φ l t∈closedBall (Φ y₀ t) ρ₂:=by
         rw[mem_closedBall,dEn]
         calc ‖Φ l t-Φ y₀ t‖
             ≤ ‖l-y₀‖*Real.exp (K*(t-a)):=k4 l V t p
           _<=‖l-y₀‖*Real.exp (K*(b-a)) := mlL (Real.exp_le_exp.mpr
                 (mlL (sub_le_sub_right p.2 a) C.le))
                 (nNn _)
           _<=(ρ₂/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)):=by
               have b9:‖l-y₀‖ < ρ₂/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp V) (mnR _ _)
               exact mlR b9.le A.le
           _=ρ₂/2:=by field_simp [A.ne']
           _<=ρ₂:=half_le_self v.le
       have h1:=(convex_closedBall (Φ y₀ t) ρ₂).norm_image_sub_le_of_norm_fderiv_le
         (fun z P=>T z (R (u P)))
         (fun z P=>k7 z (u P)) hp hq
       simpa using h1
   intro t y;simpa[gronwallBound_ε0] using k0 t y
 intro k8 hb;rw[hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff];intro c kp
 set C_gron:ℝ:=Real.exp (K*(b-a))*(Real.exp (K*(b-a))/K)
 have hg:0 < C_gron:=by positivity
 set ε:ℝ:=c/(2*C_gron)
 have h5:0 < ε:=by positivity
 rw[Metric.uniformContinuousOn_iff] at kd;obtain⟨η,b7,kq⟩:=kd ε h5
 set δ₂:ℝ:=min δ₁ (min η ρ₂/(2*Real.exp (K*(b-a))))
 have h0:0 < δ₂:=ltM k9 (by positivity)
 rw[Filter.eventually_iff]
 have kk:ball y₀ δ₂ ×ˢ ball y₀ δ₂∈𝓝 (y₀,y₀):=by rw[nhds_prod_eq];exact Filter.prod_mem_prod (ball_mem_nhds y₀ h0) (ball_mem_nhds y₀ h0)
 refine Filter.mem_of_superset kk ?_
 rintro ⟨o,l⟩ ⟨W,V⟩
 have h8:o∈ball y₀ δ₁:=lLL (mem_ball.mp W) (mnL _ _);have h6:l∈ball y₀ δ₁:=lLL (mem_ball.mp V) (mnL _ _);have h9:o∈ball y₀ δ₀:=lLL (mem_ball.mp h8) (mnL _ _);have h7:l∈ball y₀ δ₀:=lLL (mem_ball.mp h6) (mnL _ _)
 let r:ℝ->E:=fun t=>Φ o t-Φ l t-L t (o-l)
 have b2:∀ t∈Ico a b, HasDerivWithinAt r
       (F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (L t (o-l))) (Ici t) t:=by
   intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩
   have hy:HasDerivWithinAt (fun s=>L s (o-l))
       ((fderiv ℝ F (Φ y₀ t)) (L t (o-l))) (Icc a b) t :=
     (ContinuousLinearMap.apply ℝ E (o-l)).hasFDerivAt.comp_hasDerivWithinAt t (h t p)
   have kf:=(((d o h9).2.2 t p).sub ((d l h7).2.2 t p)).sub hy
   exact kf.mono_of_mem_nhdsWithin (by
     rw[mNw]
     exact⟨Iio b,iIm y.2,fun s hs=>⟨y.1.trans hs.2,hs.1.le⟩⟩)
 have O:ContinuousOn (Φ o) (Icc a b) := fun t y=>((d o h9).2.2 t y).continuousWithinAt
 have J:ContinuousOn (Φ l) (Icc a b) := fun t y=>((d l h7).2.2 t y).continuousWithinAt
 have hf:ContinuousOn (fun t=>L t (o-l)) (Icc a b) := fun t y=>(ContinuousLinearMap.apply ℝ E (o-l)).continuous.continuousAt.comp_continuousWithinAt
     ((h t y).continuousWithinAt)
 have hd:ContinuousOn r (Icc a b):=(O.sub J).sub hf
 have kj:‖r a‖<=0:=by simp[r,(d o h9).1,(d l h7).1,f]
 have b3:∀ t∈Ico a b, ‖F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (L t (o-l))‖ ≤
       K*‖r t‖+ε*Real.exp (K*(b-a))*‖o-l‖:=by
   intro t y;have p:t∈Icc a b:=⟨y.1,y.2.le⟩;have hh:F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (L t (o-l)) = (F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (Φ o t-Φ l t)) +
       (fderiv ℝ F (Φ y₀ t)) (r t):=by
     simp only[r,map_sub]
     abel
   rw[hh]
   have u:closedBall (Φ y₀ t) (min η ρ₂/2)⊆N:=fun z P =>
     mem_cthickening_of_dist_le z (Φ y₀ t) ρ₂ _ (mem_image_of_mem _ p)
       ((mem_closedBall.mp P).trans ((half_le_self (by positivity)).trans (mnR _ _)))
   have hq:Φ o t∈closedBall (Φ y₀ t) (min η ρ₂/2):=by
     rw[mem_closedBall,dEn]
     have ha:‖o-y₀‖ < min η ρ₂/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp W) (mnR _ _)
     calc ‖Φ o t-Φ y₀ t‖
         ≤ ‖o-y₀‖*Real.exp (K*(t-a)):=k4 o h8 t p
       _<=‖o-y₀‖*Real.exp (K*(b-a)) := mlL (Real.exp_le_exp.mpr
             (mlL (sub_le_sub_right p.2 a) C.le))
             (nNn _)
       _<=(min η ρ₂/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)) := mlR ha.le A.le
       _=min η ρ₂/2:=by field_simp [A.ne']
   have hp:Φ l t∈closedBall (Φ y₀ t) (min η ρ₂/2):=by
     rw[mem_closedBall,dEn]
     have b9:‖l-y₀‖ < min η ρ₂/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp V) (mnR _ _)
     calc ‖Φ l t-Φ y₀ t‖
         ≤ ‖l-y₀‖*Real.exp (K*(t-a)):=k4 l h6 t p
       _<=‖l-y₀‖*Real.exp (K*(b-a)) := mlL (Real.exp_le_exp.mpr
             (mlL (sub_le_sub_right p.2 a) C.le))
             (nNn _)
       _<=(min η ρ₂/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)) := mlR b9.le A.le
       _=min η ρ₂/2:=by field_simp [A.ne']
   let g:E->E:=fun z=>F z-(fderiv ℝ F (Φ y₀ t)) z
   have a3:∀ z∈closedBall (Φ y₀ t) (min η ρ₂/2), HasFDerivAt g (fderiv ℝ F z-fderiv ℝ F (Φ y₀ t)) z:=fun z P =>
     (T z (R (u P))).hasFDerivAt.sub (fderiv ℝ F (Φ y₀ t)).hasFDerivAt
   have b4:∀ z∈closedBall (Φ y₀ t) (min η ρ₂/2),
       ‖fderiv ℝ g z‖<=ε:=by
     intro z P;rw[(a3 z P).fderiv];have kb:z∈N:=u P
     have kc:Φ y₀ t∈N:=u (mem_closedBall_self (by positivity))
     have hu:dist z (Φ y₀ t) < η:=by
       have h1:dist z (Φ y₀ t)<=min η ρ₂/2:=mem_closedBall.mp P;have h2:min η ρ₂/2 < min η ρ₂:=half_lt_self (ltM b7 v);exact h1.trans_lt (h2.trans_le (mnL _ _))
     rw[← dEn];exact (kq z kb (Φ y₀ t) kc hu).le
   have kh:‖F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (Φ o t-Φ l t)‖ ≤
       ε*‖Φ o t-Φ l t‖:=by
     have h1:=(convex_closedBall (Φ y₀ t) (min η ρ₂/2)).norm_image_sub_le_of_norm_fderiv_le
       (fun z P=>(a3 z P).differentiableAt) b4 hp hq
     have h2:g (Φ o t)-g (Φ l t) =
         F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (Φ o t-Φ l t):=by
       simp only[g,map_sub];abel
     rw[h2] at h1;exact h1
   have hj:‖Φ o t-Φ l t‖<=‖o-l‖*Real.exp (K*(b-a)) := (kl o h8 l h6 t p).trans <|
       mlL (Real.exp_le_exp.mpr
         (mlL (sub_le_sub_right p.2 a) C.le)) (nNn _)
   have km:‖(fderiv ℝ F (Φ y₀ t)) (r t)‖<=K*‖r t‖ := ((fderiv ℝ F (Φ y₀ t)).le_opNorm (r t)).trans <|
       mlR
         (k7 (Φ y₀ t) (u (mem_closedBall_self (by positivity)))) (nNn _)
   calc ‖(F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (Φ o t-Φ l t)) +
           (fderiv ℝ F (Φ y₀ t)) (r t)‖
       ≤ ‖F (Φ o t)-F (Φ l t)-(fderiv ℝ F (Φ y₀ t)) (Φ o t-Φ l t)‖ + ‖(fderiv ℝ F (Φ y₀ t)) (r t)‖:=nAl _ _
     _<=ε*‖Φ o t-Φ l t‖+K*‖r t‖:=aLa kh km
     _<=ε*(‖o-l‖*Real.exp (K*(b-a)))+K*‖r t‖ := aLa (mlL hj h5.le) lRf
     _=K*‖r t‖+ε*Real.exp (K*(b-a))*‖o-l‖:=by ring
 have a2:=nGr hd b2 kj b3 k8 hb;rw[gronwallBound_of_K_ne_0 C.ne'] at a2
 have k1:‖r k8‖<=c*‖o-l‖:=by
   calc ‖r k8‖
       ≤ 0*Real.exp (K*(k8-a)) + ε*Real.exp (K*(b-a))*‖o-l‖ / K*(Real.exp (K*(k8-a))-1):=a2
     _<=ε*Real.exp (K*(b-a))*‖o-l‖ / K*(Real.exp (K*(b-a))):=by
         rw[zero_mul,zero_add];gcongr
         linarith[Real.exp_le_exp.mpr
           (mlL (sub_le_sub_right hb.2 a) C.le)]
     _=ε*C_gron*‖o-l‖:=by simp only[C_gron];ring
     _=(c/2)*‖o-l‖:=by simp only[ε];field_simp [hg.ne']
     _<=c*‖o-l‖:=by nlinarith[nNn (o-l)]
 exact k1
end ODEFlowSmoothness
section Geodesics
variable {m:ℕ} {M:Type}
 [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
noncomputable def z7 (p:M) (xv:Md m × Md m):Md m × Md m := (xv.2,WithLp.toLp 2 fun a => -∑ i,∑ j,christoffel (chartMetric m p) xv.1 a i j*xv.2 i*xv.2 j)
lemma zI (p:M) : ContDiffOn ℝ ∞ (z7 p) ((cA m p).target ×ˢ univ):=by
 refine contDiffOn_snd.prodMk ?_
 have d:∀ a:Fin m,ContDiffOn ℝ ∞
   (fun b:Md m × Md m =>
    -∑ i,∑ j,christoffel (chartMetric m p) b.1 a i j*b.2 i*b.2 j)
   ((cA m p).target ×ˢ univ):=by
  intro a
  refine ContDiffOn.neg (ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>?_)
  have e:ContDiffOn ℝ ∞ (fun b:Md m × Md m =>
    christoffel (chartMetric m p) b.1 a i j) ((cA m p).target ×ˢ univ) :=
   (zC (zc p) a i j).comp
    contDiffOn_fst (fun _ o=>o.1)
  let l:Md m →L[ℝ] ℝ:=pJ i;let k:Md m →L[ℝ] ℝ:=pJ j
  have g:ContDiffOn ℝ ∞ (fun b:Md m × Md m=>b.2 i)
    ((cA m p).target ×ˢ univ) :=
   l.contDiff.comp_contDiffOn contDiffOn_snd
  have f:ContDiffOn ℝ ∞ (fun b:Md m × Md m=>b.2 j)
    ((cA m p).target ×ˢ univ) :=
   k.contDiff.comp_contDiffOn contDiffOn_snd
  exact (e.mul g).mul f
 have h:(fun b:Md m × Md m =>
   WithLp.toLp 2 fun a=>-∑ i,∑ j,christoffel (chartMetric m p) b.1 a i j*b.2 i*b.2 j) =
   fun b=>∑ a,(-∑ i,∑ j,christoffel (chartMetric m p) b.1 a i j*b.2 i*b.2 j) •
    eS a (1:ℝ):=by
  ext b c;simp[sAp,pSg]
 rw[h]
 exact ContDiffOn.sum fun a _=>(d a).smul contDiffOn_const
def qa (m:ℕ) {M:Type} [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] (p:M) (x:ℝ->Md m) (s:Set ℝ):Prop := (∀ t∈s,x t∈(cA m p).target) ∧ ∃ v:ℝ->Md m,∀ t∈s, HasDerivWithinAt (fun τ=>(x τ,v τ)) (z7 p (x t,v t)) s t
lemma yo {f:Md m->ℝ} {x:ℝ->Md m} {v:Md m}
  {s:Set ℝ} {t:ℝ}
  (b:DifferentiableAt ℝ f (x t)) (a:HasDerivWithinAt x v s t) :
  HasDerivWithinAt (fun τ=>f (x τ)) (∑ k,coordinateDerivative k f (x t)*v k) s t:=by
 have c:=b.hasFDerivAt.comp_hasDerivWithinAt t a;rwa [zg] at c
lemma yf {x:ℝ->Md m} {v:Md m} {s:Set ℝ} {t:ℝ} (b:HasDerivWithinAt x v s t) (a:Fin m) : HasDerivWithinAt (fun τ=>x τ a) (v a) s t:=by
 let c:Md m →L[ℝ] ℝ:=pJ a;exact c.hasFDerivAt.comp_hasDerivWithinAt t b
lemma ye {p:M} {x v:ℝ->Md m} {s:Set ℝ}
  (b:∀ t∈s,x t∈(cA m p).target)
  (c:∀ t∈s,HasDerivWithinAt (fun τ=>(x τ,v τ)) (z7 p (x t,v t)) s t)
  {t:ℝ} (d:t∈s) :
  HasDerivWithinAt
   (fun τ=>∑ i,∑ j,chartMetric m p (x τ) i j*v τ i*v τ j) 0 s t:=by
 have o:HasDerivWithinAt x (v t) s t := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (c t d);have e:HasDerivWithinAt v (z7 p (x t,v t)).2 s t := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (c t d);have A:=zc (m:=m) p;have g:x t∈(cA m p).target:=b t d
 have B:∀ i j,DifferentiableAt ℝ (fun y=>chartMetric m p y i j) (x t):=fun i j =>
  ((A.contDiff_entry i j).differentiableOn (by simp) _ g).differentiableAt
   (A.isOpen.mem_nhds g)
 have h:∀ i j,HasDerivWithinAt
   (fun τ=>chartMetric m p (x τ) i j*v τ i*v τ j)
   ((∑ k,coordinateDerivative k (fun y=>chartMetric m p y i j) (x t)*v t k)*v t i*v t j + chartMetric m p (x t) i j*(z7 p (x t,v t)).2 i*v t j +
    chartMetric m p (x t) i j*v t i*(z7 p (x t,v t)).2 j) s t:=by
  intro i j;have J:=yo (B i j) o;have N:=yf e i;have L:=yf e j;have K:=(J.fun_mul N).fun_mul L
  have q : ((∑ k,coordinateDerivative k (fun y=>chartMetric m p y i j) (x t)*v t k)*v t i + chartMetric m p (x t) i j*(z7 p (x t,v t)).2 i)*v t j + chartMetric m p (x t) i j*v t i*(z7 p (x t,v t)).2 j = (∑ k,coordinateDerivative k (fun y=>chartMetric m p y i j) (x t)*v t k)*v t i*v t j + chartMetric m p (x t) i j*(z7 p (x t,v t)).2 i*v t j + chartMetric m p (x t) i j*v t i*(z7 p (x t,v t)).2 j:=by ring
  rwa [q] at K
 have r:=hFS (u:=Finset.univ) fun i _ =>
  hFS (u:=Finset.univ) fun j _=>h i j
 have f : (∑ i,∑ j,((∑ k,coordinateDerivative k (fun y=>chartMetric m p y i j) (x t)*v t k) * v t i*v t j + chartMetric m p (x t) i j*(z7 p (x t,v t)).2 i*v t j +
     chartMetric m p (x t) i j*v t i*(z7 p (x t,v t)).2 j))=0:=by
  have w:∀ a,(z7 p (x t,v t)).2 a = -∑ k,∑ l,christoffel (chartMetric m p) (x t) a k l*v t k*v t l:=fun _=>rfl
  simp_rw[w,mul_neg,neg_mul,q4 A g]
  have J:∀ i j, (∑ k,(∑ a,(chartMetric m p (x t) a j*christoffel (chartMetric m p) (x t) a k i + chartMetric m p (x t) i a*christoffel (chartMetric m p) (x t) a k j))*v t k) * v t i*v t j = (∑ k,∑ a,chartMetric m p (x t) a j*christoffel (chartMetric m p) (x t) a k i * v t k*v t i*v t j) + (∑ k,∑ a,chartMetric m p (x t) i a*christoffel (chartMetric m p) (x t) a k j *
      v t k*v t i*v t j):=by
   intro i j;simp only[sAd,add_mul,sMl]
  simp_rw[J,sAd,sNg];have D:∑ i,∑ j,∑ k,∑ a, chartMetric m p (x t) a j*christoffel (chartMetric m p) (x t) a k i * v t k*v t i*v t j = ∑ i,∑ j,chartMetric m p (x t) i j *
     (∑ k,∑ l,christoffel (chartMetric m p) (x t) i k l*v t k*v t l)*v t j:=by
   rw[sCm]
   conv_rhs=>rw[sCm]
   refine sCg rfl fun j _=>?_
   conv_lhs=>arg 2;ext i;rw[sCm]
   rw[sCm]
   refine sCg rfl fun a _=>?_
   have z:chartMetric m p (x t) a j * (∑ k,∑ l,christoffel (chartMetric m p) (x t) a k l*v t k*v t l)*v t j = ∑ k,∑ l,chartMetric m p (x t) a j*christoffel (chartMetric m p) (x t) a k l *
      v t k*v t l*v t j:=by
    rw[mSm,sMl]
    refine sCg rfl fun k _=>?_
    rw[mSm,sMl]
    refine sCg rfl fun l _=>by ring
   rw[z,sCm]
  have C:∑ i,∑ j,∑ k,∑ a, chartMetric m p (x t) i a*christoffel (chartMetric m p) (x t) a k j * v t k*v t i*v t j = ∑ i,∑ j,chartMetric m p (x t) i j*v t i *
     (∑ k,∑ l,christoffel (chartMetric m p) (x t) j k l*v t k*v t l):=by
   refine sCg rfl fun i _=>?_
   conv_lhs=>arg 2;ext j;rw[sCm]
   rw[sCm]
   refine sCg rfl fun a _=>?_
   have z:chartMetric m p (x t) i a*v t i * (∑ k,∑ l,christoffel (chartMetric m p) (x t) a k l*v t k*v t l) = ∑ k,∑ l,chartMetric m p (x t) i a*christoffel (chartMetric m p) (x t) a k l *
      v t k*v t i*v t l:=by
    rw[mSm]
    refine sCg rfl fun k _=>?_
    rw[mSm]
    refine sCg rfl fun l _=>by ring
   rw[z,sCm]
  rw[D,C];ring
 rwa [f] at r
lemma yB {p q:M} {x v:ℝ->Md m} {s:Set ℝ}
   (d:∀ t∈s,x t∈((cA m p).symm.trans (cA m q)).source)
   (e:∀ t∈s,HasDerivWithinAt (fun τ=>(x τ,v τ)) (z7 p (x t,v t)) s t) :
   let T:=(cA m p).symm.trans (cA m q)
   let y:ℝ->Md m:=fun τ=>T (x τ)
   let w:ℝ->Md m:=fun τ=>fderiv ℝ T (x τ) (v τ)
   ∀ t∈s,HasDerivWithinAt (fun τ=>(y τ,w τ)) (z7 q (y t,w t)) s t:=by
 intro T y w t ht
 have g:ContDiffOn ℝ ∞ T T.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=q)).comp
     ((cMS (n:=∞) (x:=p)).mono (fun _ o=>o.1))
     (fun _ o=>o.2)
 have h4:ContDiffOn ℝ ∞ T.symm T.target:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=p)).comp
     ((cMS (n:=∞) (x:=q)).mono (fun _ o=>o.1))
     (fun _ o=>o.2)
 have U:IsRiemMetricOn (chartMetric m p) T.source :=
   { isOpen:=T.open_source
     contDiff_entry:=fun i j=>(zi p i j).mono (fun _ o=>o.1)
     symm:=fun u _=>zp p u
     posDef:=fun u A=>zz p A.1 }
 have S:IsRiemMetricOn (chartMetric m q) T.target :=
   { isOpen:=T.open_target
     contDiff_entry:=fun i j=>(zi q i j).mono (fun _ o=>o.1)
     symm:=fun u _=>zp q u
     posDef:=fun u A=>zz q A.1 }
 have h5:∀ u∈T.source,IsUnit (z3 T u).det:=by
   intro u A
   have k0:z3 T.symm (T u)*z3 T u=1:=by
     have k3:DifferentiableAt ℝ T.symm (T u) :=
       (h4.differentiableOn (by simp) _ (T.map_source A)).differentiableAt
         (T.open_target.mem_nhds (T.map_source A))
     have W:DifferentiableAt ℝ T u :=
       (g.differentiableOn (by simp) _ A).differentiableAt (T.open_source.mem_nhds A)
     ext a b;rw[mAp,oAp]
     have R:(fun z=>(T.symm (T z)) a) =ᶠ[𝓝 u] fun z=>z a:=by filter_upwards[T.open_source.mem_nhds A] with z hz using by rw[T.left_inv hz]
     let pa:Md m →L[ℝ] ℝ:=pJ a
     have k1:DifferentiableAt ℝ (fun z=>(T.symm z) a) (T u) := pa.differentiableAt.comp (T u) k3
     have h1:=zJ b k1 W;rw[zb b R] at h1
     have h2:coordinateDerivative b (fun z:Md m=>z a) u=if a=b then 1 else 0:=by
       simp only[coordinateDerivative]
       change fderiv ℝ pa u (eS b 1)=_
       rw[ContinuousLinearMap.fderiv];simp[pa]
     rw[h2] at h1;simpa[z3] using h1.symm
   have O:(z3 T.symm (T u)).det*(z3 T u).det=1:=by rw[← dMl,k0,dOn]
   exact isUnit_iff_ne_zero.mpr fun h0=>by rw[h0,mul_zero] at O;exact zero_ne_one O
 have r:x t∈T.source:=d t ht;have N:HasDerivWithinAt x (v t) s t := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (e t ht);have h9:HasDerivWithinAt v (z7 p (x t,v t)).2 s t := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (e t ht);have W:DifferentiableAt ℝ T (x t) :=
   (g.differentiableOn (by simp) _ r).differentiableAt (T.open_source.mem_nhds r)
 have h6:HasDerivWithinAt y (w t) s t:=W.hasFDerivAt.comp_hasDerivWithinAt t N
 have f:∀ τ∈s,∀ c,w τ c=∑ a,z3 T (x τ) c a*v τ a:=by
   intro τ J c;have V:DifferentiableAt ℝ T (x τ) :=
     (g.differentiableOn (by simp) _ (d τ J)).differentiableAt
       (T.open_source.mem_nhds (d τ J))
   let pc:Md m →L[ℝ] ℝ:=pJ c
   have k2:pc (fderiv ℝ T (x τ) (v τ))=fderiv ℝ (fun z=>(T z) c) (x τ) (v τ):=by
     have h1:fderiv ℝ (fun z=>(T z) c) (x τ)=pc.comp (fderiv ℝ T (x τ)):=by
       change fderiv ℝ (pc∘T) (x τ)=_
       rw[fderiv_comp (x τ) pc.differentiableAt V,ContinuousLinearMap.fderiv]
     rw[h1];rfl
   change pc (fderiv ℝ T (x τ) (v τ))=_
   rw[k2,zg];rfl
 have h:∀ c,HasDerivWithinAt (fun τ=>w τ c) ((z7 q (y t,w t)).2 c) s t:=by
   intro c
   have k4:∀ a,DifferentiableAt ℝ (fun u=>z3 T u c a) (x t):=fun a =>
     ((zT T.open_source g c a).differentiableOn (by simp) _ r).differentiableAt
       (T.open_source.mem_nhds r)
   have P:∀ a,HasDerivWithinAt (fun τ=>z3 T (x τ) c a*v τ a)
       ((∑ i,coordinateDerivative i (fun u=>z3 T u c a) (x t)*v t i)*v t a + z3 T (x t) c a*(z7 p (x t,v t)).2 a) s t:=fun a =>
     (yo (k4 a) N).mul (yf h9 a)
   have B:=hFS (u:=Finset.univ) fun a _=>P a
   have K:=B.congr (fun τ J=>f τ J c) (f t ht c)
   have h8:(z7 q (y t,w t)).2 c = ∑ a,((∑ i,coordinateDerivative i (fun u=>z3 T u c a) (x t)*v t i)*v t a +
         z3 T (x t) c a*(z7 p (x t,v t)).2 a):=by
     change -∑ k,∑ l,christoffel (chartMetric m q) (y t) c k l*w t k*w t l = ∑ a,((∑ i,coordinateDerivative i (fun u=>z3 T u c a) (x t)*v t i)*v t a + z3 T (x t) c a * (-∑ i,∑ j,christoffel (chartMetric m p) (x t) a i j*v t i*v t j))
     have k5:=yj U S g T.mapsTo h5
       (fun u A i j=>zS p q A i j) r c
     have h1:∑ a,z3 T (x t) c a * (-∑ i,∑ j,christoffel (chartMetric m p) (x t) a i j*v t i*v t j) = -∑ i,∑ j,(∑ a,z3 T (x t) c a*christoffel (chartMetric m p) (x t) a i j) *
           v t i*v t j:=by
       simp_rw[mul_neg,sNg,mSm,sMl];rw[sCm]
       conv_lhs=>arg 1;arg 2;ext i;rw[sCm]
       congr 1
       refine sCg rfl fun i _=>sCg rfl fun j _ =>
         sCg rfl fun a _=>by ring
     rw[sAd,h1];simp_rw[k5,add_mul,sAd]
     have h2:∑ a,(∑ i,coordinateDerivative i (fun u=>z3 T u c a) (x t)*v t i)*v t a =
         ∑ i,∑ j,coordinateDerivative i (fun u=>z3 T u c j) (x t)*v t i*v t j:=by
       simp_rw[sMl];rw[sCm]
     have h3:∑ i,∑ j,(∑ k,∑ l,christoffel (chartMetric m q) (T (x t)) c k l * z3 T (x t) k i*z3 T (x t) l j)*v t i*v t j =
         ∑ k,∑ l,christoffel (chartMetric m q) (y t) c k l*w t k*w t l:=by
       have Q:∀ k l,christoffel (chartMetric m q) (y t) c k l*w t k*w t l = ∑ i,∑ j,christoffel (chartMetric m q) (T (x t)) c k l *
             z3 T (x t) k i*z3 T (x t) l j*v t i*v t j:=by
         intro k l;rw[f t ht k,f t ht l]
         trans ∑ i,∑ j,(christoffel (chartMetric m q) (y t) c k l * (z3 T (x t) k i*v t i))*(z3 T (x t) l j*v t j)
         · rw[mSm]
           conv_lhs=>arg 2;ext j;rw[mSm,sMl]
           rw[sCm]
         · refine sCg rfl fun i _=>sCg rfl fun j _=>by
             change _=_;ring
       simp_rw[Q,sMl];rw[sCm]
       conv_lhs=>arg 2;ext j;rw[sCm]
       rw[sCm]
       conv_lhs =>
         arg 2;ext k;rw[sCm]
         arg 2;ext i;rw[sCm]
       conv_lhs=>arg 2;ext k;rw[sCm]
     rw[h2,h3];ring
   rw[h8];exact K
 have h7:HasDerivWithinAt w (z7 q (y t,w t)).2 s t:=by
   have C:∀ τ,w τ=∑ c,w τ c•eS c (1:ℝ):=fun τ=>by
     ext a;simp[sAp,pSg]
   have D:(z7 q (y t,w t)).2 =
       ∑ c,(z7 q (y t,w t)).2 c•eS c (1:ℝ):=by
     ext a;simp[sAp,pSg]
   rw[D]
   have B:=hFS (u:=Finset.univ) fun c _ =>
     (h c).smul_const (eS c (1:ℝ))
   exact B.congr (fun τ _=>C τ) (C t)
 exact h6.prodMk h7
def ze (m:ℕ) {M:Type} [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] (γ:ℝ->M) (s:Set ℝ):Prop := ContinuousOn γ s ∧ ∀ t∈s,∀ p:M,γ t∈(cA m p).source → ∃ ε > 0,(∀ τ∈s∩Ioo (t-ε) (t+ε),γ τ∈(cA m p).source) ∧ qa m p (cA m p∘γ) (s∩Ioo (t-ε) (t+ε))
lemma zs {γ:ℝ->M} {c b:Set ℝ} (h:ze m γ b) (a:c⊆b) : ze m γ c:=by
 refine⟨h.1.mono a,fun t o p q=>?_⟩
 obtain⟨k,j,f,g,v,l⟩:=h.2 t (a o) p q
 refine⟨k,j,fun e d=>f e ⟨a d.1,d.2⟩, fun e d=>g e ⟨a d.1,d.2⟩,v,fun e d=>?_⟩
 exact (l e ⟨a d.1,d.2⟩).mono (inter_subset_inter_left _ a)
lemma zt {γ:ℝ->M} {s:Set ℝ} (a:ContinuousOn γ s) (b:∀ t∈s,∃ p:M,γ t∈(cA m p).source ∧ ∃ ε > 0,(∀ τ∈s∩Ioo (t-ε) (t+ε),γ τ∈(cA m p).source) ∧ qa m p (cA m p∘γ) (s∩Ioo (t-ε) (t+ε))) : ze m γ s:=by
 refine⟨a,fun t N q P=>?_⟩
 obtain⟨p,Q,d,r,C,J,v,O⟩:=b t N;let T:=(cA m p).symm.trans (cA m q);have x:IsOpen ((cA m p).source∩(cA m q).source) := (cA m p).open_source.inter (cA m q).open_source;have k:γ ⁻¹' ((cA m p).source∩(cA m q).source)∈𝓝[s] t := (a t N).preimage_mem_nhdsWithin (x.mem_nhds ⟨Q,P⟩);rw[Metric.mem_nhdsWithin_iff] at k;obtain⟨c,o,h⟩:=k
 set ε:=min d c
 have K:0 < ε:=ltM r o;have j:s∩Ioo (t-ε) (t+ε)⊆s∩Ioo (t-d) (t+d) :=
   inter_subset_inter_right s (Ioo_subset_Ioo (by linarith[mnL d c])
     (by linarith[mnL d c]))
 have D:∀ τ∈s∩Ioo (t-ε) (t+ε),(cA m p (γ τ))∈T.source:=by
   intro τ e
   have g:τ∈ball t c:=by
     rw[mem_ball,rDe,abs_lt]
     constructor<;>linarith[e.2.1,e.2.2,mnR d c]
   have l:=h ⟨g,e.1⟩;refine⟨(cA m p).map_source l.1,?_⟩
   simpa[oSs,(cA m p).left_inv l.1] using l.2
 have z:∀ τ∈s∩Ioo (t-ε) (t+ε), HasDerivWithinAt (fun u=>((cA m p∘γ) u,v u))
       (z7 p ((cA m p∘γ) τ,v τ)) (s∩Ioo (t-ε) (t+ε)) τ :=
   fun τ e=>(O τ (j e)).mono j
 have w:=yB (p:=p) (q:=q) D z
 refine⟨ε,K,?_,?_,fun τ=>fderiv ℝ T (cA m p (γ τ)) (v τ),?_⟩
 · intro τ e
   have g:τ∈ball t c:=by
     rw[mem_ball,rDe,abs_lt]
     constructor<;>linarith[e.2.1,e.2.2,mnR d c]
   exact (h ⟨g,e.1⟩).2
 · intro τ e
   have g:τ∈ball t c:=by
     rw[mem_ball,rDe,abs_lt]
     constructor<;>linarith[e.2.1,e.2.2,mnR d c]
   exact (cA m q).map_source (h ⟨g,e.1⟩).2
 · intro τ e;have f:∀ u∈s∩Ioo (t-ε) (t+ε), (T ((cA m p∘γ) u),fderiv ℝ T ((cA m p∘γ) u) (v u)) =
       ((cA m q∘γ) u,fderiv ℝ T ((cA m p∘γ) u) (v u)):=by
     intro u A
     have g:u∈ball t c:=by
       rw[mem_ball,rDe,abs_lt]
       constructor<;>linarith[A.2.1,A.2.2,mnR d c]
     have y:=h ⟨g,A.1⟩;simp only[T,Function.comp_apply,oTa, (cA m p).left_inv y.1]
   have L:T ((cA m p∘γ) τ)=(cA m q∘γ) τ := congrArg Prod.fst (f τ e)
   have B:=(w τ e).congr (fun u A=>(f u A).symm) (f τ e).symm
   change HasDerivWithinAt
     (fun u=>((cA m q∘γ) u,fderiv ℝ T (cA m p (γ u)) (v u)))
     (z7 q (T ((cA m p∘γ) τ),fderiv ℝ T (cA m p (γ τ)) (v τ)))
     (s∩Ioo (t-ε) (t+ε)) τ at B
   rwa [L] at B
lemma q6 {p:M} {x v:ℝ->Md m} {s:Set ℝ} (c:ℝ) (b:∀ t∈s,HasDerivWithinAt (fun τ=>(x τ,v τ)) (z7 p (x (c*t),v (c*t))) ((fun τ=>c*τ) '' s) (c*t)) : ∀ t∈s,HasDerivWithinAt (fun τ=>(x (c*τ),c•v (c*τ))) (z7 p (x (c*t),c•v (c*t))) s t:=by
 intro t l
 have h:HasDerivWithinAt x (v (c*t)) ((fun τ=>c*τ) '' s) (c*t) := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt _ (b t l)
 have k:HasDerivWithinAt v (z7 p (x (c*t),v (c*t))).2 ((fun τ=>c*τ) '' s) (c*t) := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt _ (b t l)
 have f:HasDerivWithinAt (fun τ=>c*τ) c s t:=by simpa using (hasDerivWithinAt_id t s).const_mul c
 have e:HasDerivWithinAt (fun τ=>x (c*τ)) (c•v (c*t)) s t := h.scomp t f (mapsTo_image _ s)
 have d:HasDerivWithinAt (fun τ=>c•v (c*τ))
   (c•(c•(z7 p (x (c*t),v (c*t))).2)) s t :=
  (k.scomp t f (mapsTo_image _ s)).const_smul c
 have g:c•(c•(z7 p (x (c*t),v (c*t))).2) =
   (z7 p (x (c*t),c•v (c*t))).2:=by
  ext a;simp only[z7,pSa,PiLp.toLp_apply,sEm,mul_neg,mSm];congr 1
  refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
 rw[g] at d;exact e.prodMk d
end Geodesics
section GeodesicMetric
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
lemma zM {γ:ℝ->M} {a b:ℝ} (e:a<=b) (d:ze m γ (Icc a b)) : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 m) 1 γ (Icc a b) ∧ ∃ speed:ℝ,0<=speed ∧ (∀ t∈Icc a b,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖=speed) ∧ dist (γ a) (γ b)<=speed*(b-a):=by
 rcases e.eq_or_lt with rfl | hlt
 · refine⟨?_,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a a) a 1‖,nNn _,?_,by simp⟩
   · intro t q;have h6:t=a:=lAn q.2 q.1;rw[h6,Icc_self]
     exact (contMDiffWithinAt_const (c:=γ a)).congr (fun s f=>by rw[mem_singleton_iff.mp f]) rfl
   · intro t q;have h6:t=a:=lAn q.2 q.1;rw[h6]
 have S:∀ t∈Icc a b,ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 m) 1 γ (Icc a b) t ∧
     ∃ A > 0,∀ s∈Icc a b∩Ioo (t-A) (t+A), ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s 1‖ =
       ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖:=by
   intro t q;obtain⟨A,P,R,g,v,hv⟩:=d.2 t q (γ t) (mCS (Md m) (γ t))
   set p:=γ t
   set U:=Icc a b∩Ioo (t-A) (t+A)
   have h3:U∈𝓝[Icc a b] t :=
     inter_mem_nhdsWithin _ (oMn (by linarith) (by linarith))
   have B:∀ s∈U,HasDerivWithinAt (cA m p∘γ) (v s) U s:=fun s f =>
     (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt s (hv s f)
   have Q:ContinuousOn v U:=fun s f =>
     ((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt s
       (hv s f)).continuousWithinAt
   have V:Convex ℝ U:=(cIc a b).inter (convex_Ioo _ _)
   have o:UniqueDiffOn ℝ U:=fun s f =>
     (uDI hlt s f.1).inter (oMn f.2.1 f.2.2)
   have h4:ContDiffOn ℝ 1 (cA m p∘γ) U:=by
     rw[contDiffOn_one_iff_derivWithin o]
     refine⟨fun s f=>(B s f).differentiableWithinAt,?_⟩
     exact Q.congr fun s f=>(B s f).derivWithin (o s f)
   have D:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 m) 1 γ U:=by
     have h8:=(cMS (n:=(1:ℕ∞ω)) (x:=p)).comp
       (contMDiffOn_iff_contDiffOn.mpr h4) g
     refine h8.congr fun s f=>?_
     exact ((cA m p).left_inv (R s f)).symm
   have C:ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 m) 1 γ (Icc a b) t := (D t ⟨q,by linarith,by linarith⟩).mono_of_mem_nhdsWithin h3
   have r:∀ s∈U, ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s 1‖ ^ 2 =
         ∑ i,∑ j,chartMetric m p ((cA m p∘γ) s) i j*v s i*v s j:=by
     intro s f;have W:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s = mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ U s := (mfderivWithin_inter (oMn f.2.1 f.2.2)).symm
     have l:EqOn γ ((cA m p).symm∘(cA m p∘γ)) U := fun u hu=>((cA m p).left_inv (R u hu)).symm
     have k1:γ s=(cA m p).symm ((cA m p∘γ) s) := ((cA m p).left_inv (R s f)).symm;have N:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m)
           ((cA m p).symm∘(cA m p∘γ)) U s =
         (mfderiv (𝓡 m) (𝓡 m) (cA m p).symm ((cA m p∘γ) s)).comp
           (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) (cA m p∘γ) U s):=by
       have k5:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m p).symm
           ((cA m p∘γ) s) :=
         ((cMS (n:=∞)).mdifferentiableOn (by simp) _ (g s f)).mdifferentiableAt
           ((cA m p).open_target.mem_nhds (g s f))
       have k4:MDifferentiableWithinAt 𝓘(ℝ,ℝ) (𝓡 m) (cA m p∘γ) U s := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (B s f).differentiableWithinAt;exact mfderiv_comp_mfderivWithin s k5 k4
         (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (o s f))
     have O:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) (cA m p∘γ) U s
         (1:TSp 𝓘(ℝ,ℝ) s)=v s:=by
       rw[mfderivWithin_eq_fderivWithin];have h7:=(B s f).hasFDerivWithinAt.fderivWithin (o s f);rw[h7]
       change (1:ℝ)•v s=v s
       exact one_smul ℝ (v s)
     have w:‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ U s 1‖ = ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m)
           ((cA m p).symm∘(cA m p∘γ)) U s 1‖:=by
       have k3:=mfderivWithin_congr (I:=𝓘(ℝ,ℝ)) (I':=𝓡 m) l (l f)
       have h9:(mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ U s 1:Md m) = (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m)
             ((cA m p).symm∘(cA m p∘γ)) U s 1:Md m) :=
         congrArg (fun L=>(L 1:Md m)) k3
       have k2:∀ (a b:M) (_:a=b) (u:Md m),
           @norm (TSp (𝓡 m) a) _ u=@norm (TSp (𝓡 m) b) _ u:=by
         rintro a _ rfl u;rfl
       rw[h9];exact k2 _ _ k1 _
     rw[W,w,N]
     change ‖mfderiv (𝓡 m) (𝓡 m) (cA m p).symm ((cA m p∘γ) s)
       (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) (cA m p∘γ) U s 1)‖ ^ 2=_
     rw[O];exact (zE p (v s).ofLp).symm
   have z:∀ s∈U, ∑ i,∑ j,chartMetric m p ((cA m p∘γ) s) i j*v s i*v s j =
       ∑ i,∑ j,chartMetric m p ((cA m p∘γ) t) i j*v t i*v t j:=by
     have y:∀ s∈U, HasDerivWithinAt
           (fun τ=>∑ i,∑ j,chartMetric m p ((cA m p∘γ) τ) i j*v τ i*v τ j)
           0 U s:=fun s f=>ye g hv f
     intro s f;exact V.is_const_of_fderivWithin_eq_zero
       (fun u hu=>(y u hu).differentiableWithinAt)
       (fun u hu=>by
         have h7:=(y u hu).hasFDerivWithinAt.fderivWithin (o u hu)
         simpa using h7) f ⟨q,by linarith,by linarith⟩
   refine⟨C,A,P,fun s f=>?_⟩
   have k6:‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s 1‖ ^ 2 =
       ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖ ^ 2:=by
     rw[r s f,r t ⟨q,by linarith,by linarith⟩,z s f]
   nlinarith[nNn (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s 1), nNn (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1)]
 have k0:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 m) 1 γ (Icc a b):=fun t q=>(S t q).1
 set speed:ℝ:=‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) a 1‖
 have h:∀ t∈Icc a b,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖=speed:=by
   have K:IsOpen {t:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t.1 1‖=speed}:=by
     rw[Metric.isOpen_iff]
     rintro ⟨t,q⟩ heq
     obtain⟨A,P,k⟩:=(S t q).2;refine⟨A,P,?_⟩
     rintro ⟨s,f⟩ hdist
     have g:s∈Icc a b∩Ioo (t-A) (t+A):=by
       refine⟨f,?_⟩
       rw[mem_ball,Subtype.dist_eq,rDe,abs_lt] at hdist
       constructor<;>linarith
     exact (k s g).trans heq
   have J:IsOpen {t:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t.1 1‖≠speed}:=by
     rw[Metric.isOpen_iff]
     rintro ⟨t,q⟩ hne
     obtain⟨A,P,k⟩:=(S t q).2;refine⟨A,P,?_⟩
     rintro ⟨s,f⟩ hdist
     have g:s∈Icc a b∩Ioo (t-A) (t+A):=by
       refine⟨f,?_⟩
       rw[mem_ball,Subtype.dist_eq,rDe,abs_lt] at hdist
       constructor<;>linarith
     change ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) s 1‖≠speed
     rw[k s g];exact hne
   have T:IsClopen {t:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t.1 1‖=speed}:=by
     refine⟨?_,K⟩
     rw[← isOpen_compl_iff];have h2:{t:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t.1 1‖=speed}ᶜ =
         {t:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t.1 1‖≠speed}:=by
       ext x;simp
     rw[h2];exact J
   have:ConnectedSpace (Icc a b):=Subtype.connectedSpace ⟨⟨a,left_mem_Icc.mpr hlt.le⟩,isPreconnected_Icc⟩
   have h5:=(isClopen_iff.mp T).resolve_left (by
     intro h0
     have:(⟨a,left_mem_Icc.mpr hlt.le⟩ : Icc a b)∈(∅ : Set (Icc a b)):=by rw[← h0];rfl
     exact this)
   intro t q;have g:(⟨t,q⟩ : Icc a b) ∈
       {x:Icc a b | ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) x.1 1‖=speed}:=by
     rw[h5];trivial
   exact g
 refine⟨k0,speed,nNn _,h,?_⟩
 have k7:edist (γ a) (γ b)<=ENNReal.ofReal (speed*(b-a)):=by
   rw[IsRiemannianManifold.out (I:=𝓡 m) (γ a) (γ b)];refine (Manifold.riemannianEDist_le_pathELength k0 rfl rfl hlt.le).trans ?_
   rw[Manifold.pathELength_eq_lintegral_mfderivWithin_Icc];have h1:∫⁻ t in Icc a b,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖ₑ =
       ∫⁻ _ in Icc a b,ENNReal.ofReal speed:=by
     refine setLIntegral_congr_fun mIc fun t q=>?_
     rw[← ofReal_norm,h t q]
   rw[h1,setLIntegral_const,Real.volume_Icc,oRm (nNn _)]
 rw[← ENNReal.ofReal_le_ofReal_iff (mNn (nNn _) (sub_nonneg.mpr hlt.le))];rwa [← edist_dist]
lemma qg {p:M} {c d e g:ℝ->Md m} {s:Set ℝ}
   (j:IsPreconnected s) (r:s⊆Icc (sInf s) (sSup s)\/True)
   {h:ℝ} (q:h∈s)
   (v:∀ t∈s,c t∈(cA m p).target)
   (w:∀ t∈s,e t∈(cA m p).target)
   (o:∀ t∈s,HasDerivWithinAt (fun τ=>(c τ,d τ)) (z7 p (c t,d t)) s t)
   (l:∀ t∈s,HasDerivWithinAt (fun τ=>(e τ,g τ)) (z7 p (e t,g t)) s t)
   (k:c h=e h/\d h=g h) :
   ∀ t∈s,c t=e t/\d t=g t:=by
 clear r
 let E:Set s:={t:s | (c t.1,d t.1)=(e t.1,g t.1)}
 have A:ContinuousOn (fun τ=>(c τ,d τ)) s := fun t ht=>(o t ht).continuousWithinAt
 have z:ContinuousOn (fun τ=>(e τ,g τ)) s := fun t ht=>(l t ht).continuousWithinAt
 have S:IsClosed E := isClosed_eq (A.comp_continuous continuous_subtype_val fun t=>t.2)
     (z.comp_continuous continuous_subtype_val fun t=>t.2)
 have h6:IsOpen E:=by
   rw[Metric.isOpen_iff]
   rintro ⟨t₁,ht₁⟩ heq₁
   have k8:(c t₁,d t₁)∈(cA m p).target ×ˢ (univ:Set (Md m)) := ⟨v t₁ ht₁,trivial⟩;have k0:IsOpen ((cA m p).target ×ˢ (univ:Set (Md m))) := (cA m p).open_target.prod isOpen_univ;have k9:ContDiffAt ℝ 1 (z7 p) (c t₁,d t₁) :=
     ((zI p).contDiffAt (k0.mem_nhds k8)).of_le (by simp)
   obtain⟨K,T,L,k1⟩:=k9.exists_lipschitzOnWith
   have O:(fun τ=>(c τ,d τ)) ⁻¹' T∈𝓝[s] t₁ := (A t₁ ht₁).preimage_mem_nhdsWithin L
   have N:(fun τ=>(e τ,g τ)) ⁻¹' T∈𝓝[s] t₁:=by
     have h2:=(z t₁ ht₁).preimage_mem_nhdsWithin (by rwa [← heq₁])
     exact h2
   rw[Metric.mem_nhdsWithin_iff] at O N;obtain⟨Q,h8,h3⟩:=O;obtain⟨P,h7,W⟩:=N;refine⟨min Q P,ltM h8 h7,?_⟩
   rintro ⟨t₂,ht₂⟩ hdist
   have x:∀ τ∈uIcc t₁ t₂,τ∈s ∧
       (c τ,d τ)∈T/\(e τ,g τ)∈T:=by
     intro τ y;have R:τ∈s:=j.ordConnected.uIcc_subset ht₁ ht₂ y
     have C:dist τ t₁ < min Q P:=by
       rw[mem_ball,Subtype.dist_eq] at hdist;rw[rDe] at hdist ⊢
       rcases le_total t₁ t₂ with hle | hle
       · rw[uIcc_of_le hle] at y;rw[aOn (sub_nonneg.mpr y.1)];rw[aOn (sub_nonneg.mpr hle)] at hdist;linarith[y.2]
       · rw[uIcc_of_ge hle] at y;rw[abs_of_nonpos (sub_nonpos.mpr y.2)];rw[abs_of_nonpos (sub_nonpos.mpr hle)] at hdist;linarith[y.1]
     have k6:τ∈ball t₁ Q:=lLL C (mnL _ _);have k5:τ∈ball t₁ P:=lLL C (mnR _ _);exact⟨R,h3 ⟨k6,R⟩,W ⟨k5,R⟩⟩
   rcases le_total t₁ t₂ with hle | hle
   · have B:=nGr
       (f:=fun τ=>(c τ,d τ)-(e τ,g τ))
       (f':=fun τ=>z7 p (c τ,d τ)-z7 p (e τ,g τ))
       (δ:=0) (K:=(K:ℝ)) (ε:=0) (a:=t₁) (b:=t₂)
       ((A.mono fun τ y=>(x τ (uIcc_of_le hle ▸ y)).1).sub
         (z.mono fun τ y=>(x τ (uIcc_of_le hle ▸ y)).1))
       (fun τ y=>by
         have J:=(x τ (uIcc_of_le hle ▸ ⟨y.1,y.2.le⟩)).1;have h4:=(o τ J).sub (l τ J)
         exact h4.mono_of_mem_nhdsWithin (by
           rw[mNw]
           exact⟨Iio t₂,iIm y.2,fun u hu =>
             (x u (uIcc_of_le hle ▸ ⟨y.1.trans hu.2,(mem_Iio.mp hu.1).le⟩)).1⟩))
       (by rw[sub_eq_zero.mpr heq₁,norm_zero])
       (fun τ y=>by
         have hb:=x τ (uIcc_of_le hle ▸ ⟨y.1,y.2.le⟩);have hl:=k1.dist_le_mul _ hb.2.1 _ hb.2.2
         simpa[dEn] using hl)
       t₂ (right_mem_Icc.mpr hle)
     rw[gronwallBound_ε0_δ0] at B;exact sub_eq_zero.mp (norm_le_zero_iff.mp B)
   · have B:=nGr
       (f:=fun τ=>(c (t₁-τ),d (t₁-τ))-(e (t₁-τ),g (t₁-τ)))
       (f':=fun τ=>-(z7 p (c (t₁-τ),d (t₁-τ))-z7 p (e (t₁-τ),g (t₁-τ))))
       (δ:=0) (K:=(K:ℝ)) (ε:=0) (a:=0) (b:=t₁-t₂)
       (by
         have D:MapsTo (fun τ=>t₁-τ) (Icc 0 (t₁-t₂)) s:=fun τ y =>
           (x (t₁-τ) (uIcc_of_ge hle ▸ ⟨by linarith[y.2],by linarith[y.1]⟩)).1
         exact (A.comp (continuous_const.sub continuous_id).continuousOn D).sub
           (z.comp (continuous_const.sub continuous_id).continuousOn D))
       (fun τ y=>by
         have U:t₁-τ∈uIcc t₁ t₂ :=
           uIcc_of_ge hle ▸ ⟨by linarith[y.2],by linarith[y.1]⟩
         have J:=(x (t₁-τ) U).1;have h4:=(o (t₁-τ) J).sub (l (t₁-τ) J)
         have k7:HasDerivWithinAt (fun u=>t₁-u) (-1:ℝ) (Ici τ) τ:=by
           have h1:=(hasDerivWithinAt_const τ (Ici τ) t₁).fun_sub (hasDerivWithinAt_id τ (Ici τ));simpa using h1
         have D:MapsTo (fun u=>t₁-u) (Ici τ∩Iio (t₁-t₂)) s:=fun u hu =>
           (x (t₁-u) (uIcc_of_ge hle ▸
             ⟨by linarith[(mem_Iio.mp hu.2)],by linarith[y.1,mem_Ici.mp hu.1]⟩)).1
         have k4:=h4.scomp τ (k7.mono inter_subset_left) D;have V:=k4.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (iIm y.2));have k3:(-1:ℝ)•(z7 p (c (t₁-τ),d (t₁-τ)) - z7 p (e (t₁-τ),g (t₁-τ))) = -(z7 p (c (t₁-τ),d (t₁-τ))-z7 p (e (t₁-τ),g (t₁-τ))) := neg_one_smul ℝ _;rw[k3] at V
         exact V)
       (by simp[sub_eq_zero.mpr heq₁])
       (fun τ y=>by
         have hb:=x (t₁-τ) (uIcc_of_ge hle ▸ ⟨by linarith[y.2],by linarith[y.1]⟩)
         have hl:=k1.dist_le_mul _ hb.2.1 _ hb.2.2;rw[dEn,dEn] at hl;rw[norm_neg]
         simpa using hl)
       (t₁-t₂) (right_mem_Icc.mpr (sub_nonneg.mpr hle))
     rw[gronwallBound_ε0_δ0] at B;have h0:(c (t₁-(t₁-t₂)),d (t₁-(t₁-t₂))) = (e (t₁-(t₁-t₂)),g (t₁-(t₁-t₂))) := sub_eq_zero.mp (norm_le_zero_iff.mp B)
     have a0:(c t₂,d t₂)=(e t₂,g t₂):=by simpa[sub_sub_cancel] using h0
     exact a0
 have:ConnectedSpace s:=Subtype.connectedSpace ⟨⟨h,q⟩,j⟩
 have h5:IsClopen E:=⟨S,h6⟩
 have k2:=(isClopen_iff.mp h5).resolve_left (by
   intro h9
   have:(⟨h,q⟩ : s)∈(∅ : Set s):=by rw[← h9];exact Prod.ext k.1 k.2
   exact this)
 intro t ht
 have U:(⟨t,ht⟩ : s)∈E:=by rw[k2];trivial
 exact⟨congrArg Prod.fst U,congrArg Prod.snd U⟩
lemma y0 {a b:ℝ->M} {s:Set ℝ}
   (g:IsPreconnected s) (f:UniqueDiffOn ℝ s)
   (e:ze m a s) (d:ze m b s)
   {c:ℝ} (h:c∈s) (k:a c=b c)
   (j:derivWithin (cA m (a c)∘a) s c = derivWithin (cA m (a c)∘b) s c) :
   EqOn a b s:=by
 let E:Set s:={t:s | a t.1=b t.1 ∧
   derivWithin (cA m (a t.1)∘a) s t.1 =
   derivWithin (cA m (a t.1)∘b) s t.1}
 have k7:IsOpen E:=by
   rw[Metric.isOpen_iff]
   rintro ⟨t₁,ht₁⟩ ⟨hpt₁,hvel₁⟩
   set p:=a t₁
   obtain⟨v,P,L,h0,A,K⟩:=e.2 t₁ ht₁ p (mCS (Md m) p);obtain⟨u,O,V,W,z,J⟩:=d.2 t₁ ht₁ p (hpt₁ ▸ mCS (Md m) p)
   set ε:=min v u
   have a3:0 < ε:=ltM P O
   set U:=s∩Ioo (t₁-ε) (t₁+ε)
   have l:U⊆s∩Ioo (t₁-v) (t₁+v) :=
     inter_subset_inter_right s (Ioo_subset_Ioo (by linarith[mnL v u])
       (by linarith[mnL v u]))
   have o:U⊆s∩Ioo (t₁-u) (t₁+u) :=
     inter_subset_inter_right s (Ioo_subset_Ioo (by linarith[mnR v u])
       (by linarith[mnR v u]))
   have k6:IsPreconnected U := (g.ordConnected.inter (ordConnected_Ioo)).isPreconnected
   have B:UniqueDiffOn ℝ U:=fun C w =>
     (f C w.1).inter (oMn w.2.1 w.2.2)
   have r:t₁∈U:=⟨ht₁,by linarith,by linarith⟩
   have h8:A t₁=derivWithin (cA m p∘a) s t₁:=by
     have k4:HasDerivWithinAt (cA m p∘a) (A t₁) U t₁ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
         (K t₁ (l r))).mono l
     rw[← k4.derivWithin (B t₁ r)]
     exact derivWithin_inter (oMn (by linarith) (by linarith))
   have h7:z t₁=derivWithin (cA m p∘b) s t₁:=by
     have k3:HasDerivWithinAt (cA m p∘b) (z t₁) U t₁ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
         (J t₁ (o r))).mono o
     rw[← k3.derivWithin (B t₁ r)]
     exact derivWithin_inter (oMn (by linarith) (by linarith))
   have a8:=qg (p:=p) k6 (Or.inr trivial) r
     (fun C w=>h0 C (l w)) (fun C w=>W C (o w))
     (fun C w=>(K C (l w)).mono l)
     (fun C w=>(J C (o w)).mono o)
     ⟨congrArg (cA m p) hpt₁,by rw[h8,h7,hvel₁]⟩
   refine⟨ε,a3,?_⟩
   rintro ⟨t₂,ht₂⟩ hdist
   have q:t₂∈U:=by
     refine⟨ht₂,?_⟩
     rw[mem_ball,Subtype.dist_eq,rDe,abs_lt] at hdist
     constructor<;>linarith
   have D:∀ C∈U,a C=b C:=by intro C w;have a2:=(a8 C w).1;have h1:=(cA m p).left_inv (L C (l w));have h2:=(cA m p).left_inv (V C (o w));rw[← h1,← h2];exact congrArg (cA m p).symm a2
   refine⟨D t₂ q,?_⟩
   have a9:U∈𝓝[s] t₂:=inter_mem_nhdsWithin _ (oMn q.2.1 q.2.2)
   have b1:(cA m (a t₂)∘a) =ᶠ[𝓝[s] t₂] (cA m (a t₂)∘b):=by
     filter_upwards[a9] with C w
     simp[D C w]
   exact b1.derivWithin_eq (by simp[D t₂ q])
 have h4:IsClosed E:=by
   rw[← isOpen_compl_iff,Metric.isOpen_iff]
   rintro ⟨t₁,ht₁⟩ hnot
   by_cases hpt₁:a t₁=b t₁
   ·
     set p:=a t₁
     obtain⟨v,P,L,h0,A,K⟩:=e.2 t₁ ht₁ p (mCS (Md m) p);obtain⟨u,O,V,W,z,J⟩:=d.2 t₁ ht₁ p (hpt₁ ▸ mCS (Md m) p)
     set ε:=min v u
     have a3:0 < ε:=ltM P O
     set U:=s∩Ioo (t₁-ε) (t₁+ε)
     have l:U⊆s∩Ioo (t₁-v) (t₁+v) :=
       inter_subset_inter_right s (Ioo_subset_Ioo (by linarith[mnL v u])
         (by linarith[mnL v u]))
     have o:U⊆s∩Ioo (t₁-u) (t₁+u) :=
       inter_subset_inter_right s (Ioo_subset_Ioo (by linarith[mnR v u])
         (by linarith[mnR v u]))
     have B:UniqueDiffOn ℝ U:=fun C w =>
       (f C w.1).inter (oMn w.2.1 w.2.2)
     have r:t₁∈U:=⟨ht₁,by linarith,by linarith⟩
     have a6:A t₁≠z t₁:=by
       intro b5;apply hnot
       refine⟨hpt₁,?_⟩
       have k4:HasDerivWithinAt (cA m p∘a) (A t₁) U t₁ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
           (K t₁ (l r))).mono l
       have k3:HasDerivWithinAt (cA m p∘b) (z t₁) U t₁ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
           (J t₁ (o r))).mono o
       rw[← derivWithin_inter (s:=s) (t:=Ioo (t₁-ε) (t₁+ε))
           (oMn (by linarith) (by linarith)),
         ← derivWithin_inter (s:=s) (t:=Ioo (t₁-ε) (t₁+ε))
           (oMn (by linarith) (by linarith)),
         k4.derivWithin (B t₁ r),k3.derivWithin (B t₁ r),b5]
     have R:ContinuousWithinAt A U t₁ := (((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
         (K t₁ (l r))).mono l).continuousWithinAt
     have Q:ContinuousWithinAt z U t₁ := (((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₁
         (J t₁ (o r))).mono o).continuousWithinAt
     have h3:{C | A C≠z C}∈𝓝[U] t₁ := (R.prodMk Q).eventually (isClosed_diagonal.isOpen_compl.mem_nhds a6);rw[Metric.mem_nhdsWithin_iff] at h3;obtain⟨δ,a4,k0⟩:=h3;refine⟨min ε δ,ltM a3 a4,?_⟩
     rintro ⟨t₂,ht₂⟩ hdist ⟨hpt₂,hvel₂⟩
     have q:t₂∈U:=by
       refine⟨ht₂,?_⟩
       rw[mem_ball,Subtype.dist_eq,rDe,abs_lt] at hdist
       constructor<;>linarith[mnL ε δ]
     have S:t₂∈ball t₁ δ:=by rw[mem_ball,Subtype.dist_eq] at hdist;exact lLL hdist (mnR ε δ)
     have h9:A t₂≠z t₂:=k0 ⟨S,q⟩;let T:=(cA m (a t₂)).symm.trans (cA m p)
     have b3:ContDiffOn ℝ ∞ T T.source:=by
       rw[← cMD];exact (cMC (n:=∞) (x:=p)).comp
         ((cMS (n:=∞) (x:=a t₂)).mono (fun _ hy=>hy.1))
         (fun _ hy=>hy.2)
     have h5:cA m (a t₂) (a t₂)∈T.source :=
       ⟨mCT (Md m) (a t₂),by
         simpa[oSs, (cA m (a t₂)).left_inv (mCS (Md m) (a t₂))] using
           L t₂ (l q)⟩
     have hb:DifferentiableAt ℝ T (cA m (a t₂) (a t₂)) :=
       (b3.differentiableOn (by simp) _ h5).differentiableAt (T.open_source.mem_nhds h5)
     have N:∀ (γ:ℝ->M) (a5:ze m γ s) (y:γ t₂=a t₂), derivWithin (cA m p∘γ) s t₂ = fderiv ℝ T (cA m (a t₂) (a t₂))
             (derivWithin (cA m (a t₂)∘γ) s t₂):=by
       intro γ a5 y;obtain⟨b4,hc,b9,_,w',b8⟩ := a5.2 t₂ ht₂ (a t₂) (y ▸ mCS (Md m) (a t₂))
       have ha:HasDerivWithinAt (cA m (a t₂)∘γ) (w' t₂)
           (s∩Ioo (t₂-b4) (t₂+b4)) t₂ :=
         (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₂
           (b8 t₂ ⟨ht₂,by linarith,by linarith⟩)
       have k2:HasDerivWithinAt (cA m (a t₂)∘γ) (w' t₂) s t₂ :=
         ha.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (oMn (by linarith) (by linarith)))
       have b7:DifferentiableAt ℝ T ((cA m (a t₂)∘γ) t₂):=by simpa[Function.comp_apply,y] using hb
       have b2:=b7.hasFDerivAt.comp_hasDerivWithinAt t₂ k2;have b1:(cA m p∘γ) =ᶠ[𝓝[s] t₂]
           T∘(cA m (a t₂)∘γ):=by
         have b0:γ ⁻¹' (cA m (a t₂)).source∈𝓝[s] t₂ := (a5.1 t₂ ht₂).preimage_mem_nhdsWithin
             ((cA m (a t₂)).open_source.mem_nhds
               (y ▸ mCS (Md m) (a t₂)))
         filter_upwards[b0] with C w
         simp only[Function.comp_apply,T,oTa, (cA m (a t₂)).left_inv w]
       have a1:=b2.congr_of_eventuallyEq b1 (by
         simp only[Function.comp_apply,T,oTa];exact congrArg (cA m p)
           ((cA m (a t₂)).left_inv (y ▸ mCS (Md m) (a t₂))).symm)
       rw[a1.derivWithin (f t₂ ht₂),k2.derivWithin (f t₂ ht₂)];simp[Function.comp_apply,y]
     have k1:derivWithin (cA m p∘a) s t₂ =
         derivWithin (cA m p∘b) s t₂:=by
       rw[N a e rfl,N b d hpt₂.symm,hvel₂]
     have k4:HasDerivWithinAt (cA m p∘a) (A t₂) U t₂ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₂
         (K t₂ (l q))).mono l
     have k3:HasDerivWithinAt (cA m p∘b) (z t₂) U t₂ := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t₂
         (J t₂ (o q))).mono o
     have k9:A t₂=derivWithin (cA m p∘a) s t₂:=by rw[← k4.derivWithin (B t₂ q)];exact derivWithin_inter (oMn q.2.1 q.2.2)
     have k8:z t₂=derivWithin (cA m p∘b) s t₂:=by rw[← k3.derivWithin (B t₂ q)];exact derivWithin_inter (oMn q.2.1 q.2.2)
     exact h9 (by rw[k9,k8,k1])
   ·
     have h6:{C | a C≠b C}∈𝓝[s] t₁ := ((e.1 t₁ ht₁).prodMk (d.1 t₁ ht₁)).eventually
         (isClosed_diagonal.isOpen_compl.mem_nhds hpt₁)
     rw[Metric.mem_nhdsWithin_iff] at h6;obtain⟨δ,a4,b6⟩:=h6;refine⟨δ,a4,?_⟩
     rintro ⟨t₂,ht₂⟩ hdist ⟨hpt₂,_⟩
     exact b6 ⟨by rw[mem_ball,Subtype.dist_eq] at hdist;exact hdist,ht₂⟩ hpt₂
 have:ConnectedSpace s:=Subtype.connectedSpace ⟨⟨c,h⟩,g⟩
 have k5:IsClopen E:=⟨h4,k7⟩
 have a7:=(isClopen_iff.mp k5).resolve_left (by
   intro a0
   have:(⟨c,h⟩ : s)∈(∅ : Set s):=by rw[← a0];exact⟨k,j⟩
   exact this)
 intro t ht
 have h6:(⟨t,ht⟩ : s)∈E:=by rw[a7];trivial
 exact h6.1
lemma yk (q:M) (d:Md m) (c:ℝ) : ∃ ε > 0,∃ γ:ℝ->M,γ c=q ∧ (∀ t∈Ioo (c-ε) (c+ε),γ t∈(cA m q).source) ∧ HasDerivAt (cA m q∘γ) d c ∧ ze m γ (Ioo (c-ε) (c+ε)):=by
 set x₀:=cA m q q
 have N:(x₀,d)∈(cA m q).target ×ˢ (univ:Set (Md m)) := ⟨mCT (Md m) q,trivial⟩;have J:IsOpen ((cA m q).target ×ˢ (univ:Set (Md m))) := (cA m q).open_target.prod isOpen_univ;have Q:ContDiffAt ℝ 1 (z7 q) (x₀,d) :=
   ((zI q).contDiffAt (J.mem_nhds N)).of_le (by simp)
 obtain⟨K,A,f,D,L⟩:=Q.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ c
 have l:ContinuousOn (fun t=>(K t).1) (Ioo (c-f) (c+f)) := fun t z=>((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivAt t
    (L t z)).continuousAt.continuousWithinAt
 have k:(fun t=>(K t).1) ⁻¹' (cA m q).target∈𝓝 c:=by
   have O:=(l c ⟨by linarith,by linarith⟩).continuousAt
    (oMn (by linarith) (by linarith))
   exact O.preimage_mem_nhds ((cA m q).open_target.mem_nhds
    (by rw[A];exact mCT (Md m) q))
 rw[mNi] at k;obtain⟨o,C,B⟩:=k
 set ε:=min f o
 have P:0 < ε:=ltM D C
 let γ:ℝ->M:=fun t=>(cA m q).symm (K t).1
 have g:∀ t∈Ioo (c-ε) (c+ε),(K t).1∈(cA m q).target:=by
   intro t z;refine B ?_
   rw[mem_ball,rDe,abs_lt]
   constructor<;>linarith[z.1,z.2,mnR f o]
 have j:∀ t∈Ioo (c-ε) (c+ε),γ t∈(cA m q).source := fun t z=>(cA m q).map_target (g t z)
 have e:∀ t∈Ioo (c-ε) (c+ε),(cA m q∘γ) t=(K t).1 := fun t z=>(cA m q).right_inv (g t z)
 have h:Ioo (c-ε) (c+ε)⊆Ioo (c-f) (c+f) :=
   Ioo_subset_Ioo (by linarith[mnL f o]) (by linarith[mnL f o])
 have x:ContinuousOn γ (Ioo (c-ε) (c+ε)) := (cA m q).continuousOn_symm.comp (l.mono h) g
 have w:γ c=q:=by simp only[γ,A,x₀];exact (cA m q).left_inv (mCS (Md m) q)
 have r:HasDerivAt (cA m q∘γ) d c:=by
   have O:=(cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivAt c
    (L c ⟨by linarith,by linarith⟩)
   rw[A] at O;refine O.congr_of_eventuallyEq ?_
   filter_upwards[oMn (a:=c-ε) (b:=c+ε) (by linarith) (by linarith)] with t z
   exact e t z
 refine⟨ε,P,γ,w,j,r,?_⟩
 refine zt x fun t z=>⟨q,j t z,ε,P,?_,?_,?_⟩
 · intro y p;exact j y p.1
 · intro y p;rw[e y p.1];exact g y p.1
 · refine⟨fun y=>(K y).2,fun y p=>?_⟩
   have O:=(L y (h p.1)).hasDerivWithinAt
    (s:=Ioo (c-ε) (c+ε)∩Ioo (t-ε) (t+ε))
   have v:((cA m q∘γ) y,(K y).2)=K y := Prod.ext (e y p.1) rfl;rw[v]
   exact O.congr (fun u R=>Prod.ext (e u R.1) rfl) v
lemma qj (z:M) : ∃ r > 0,closedBall (cA m z z) r⊆(cA m z).target ∧ ∃ c > 0,∀ x∈closedBall (cA m z z) r,∀ v:Md m, c*‖v‖ ^ 2<=∑ i,∑ j,chartMetric m z x i j*v i*v j:=by
 obtain⟨r,d,o⟩:=Metric.isOpen_iff.mp (cA m z).open_target
   (cA m z z) (mCT (Md m) z)
 have b:closedBall (cA m z z) (r/2)⊆(cA m z).target := (closedBall_subset_ball (half_lt_self d)).trans o;refine⟨r/2,hPs d,b,?_⟩
 rcases Nat.eq_zero_or_pos m with rfl | hm_pos
 · refine⟨1,one_pos,fun x _ v=>?_⟩
   have A:v=0:=Subsingleton.elim v 0;simp[A]
 · let S:Set (Md m × Md m) := closedBall (cA m z z) (r/2) ×ˢ sphere (0:Md m) 1;have p:IsCompact S:=(isCompact_closedBall _ _).prod (isCompact_sphere _ _)
   have t:S.Nonempty:=by
     refine⟨(cA m z z,eS ⟨0,hm_pos⟩ 1), mem_closedBall_self (hPs d).le,?_⟩
     simp[mem_sphere_zero_iff_norm]
   let Q:Md m × Md m->ℝ:=fun w =>
     ∑ i,∑ j,chartMetric m z w.1 i j*w.2 i*w.2 j
   have h:ContinuousOn Q S:=by
     refine continuousOn_finset_sum Finset.univ fun i _ =>
      continuousOn_finset_sum Finset.univ fun j _=>?_
     have y:ContinuousOn (fun w:Md m × Md m=>chartMetric m z w.1 i j) S := ((zi z i j).continuousOn.mono b).comp
       continuous_fst.continuousOn (fun _ B=>B.1)
     let N:Md m →L[ℝ] ℝ:=pJ i;let K:Md m →L[ℝ] ℝ:=pJ j;exact (y.mul (N.continuous.comp continuous_snd).continuousOn).mul
      (K.continuous.comp continuous_snd).continuousOn
   obtain⟨⟨f,a⟩,hmin_mem,hmin_le⟩:=p.exists_isMinOn t h
   have e:‖a‖=1:=mem_sphere_zero_iff_norm.mp hmin_mem.2
   have s:a.ofLp≠0:=by
     intro O
     have:a=0:=by ext i;exact congrFun O i
     rw[this,norm_zero] at e;exact zero_ne_one e
   have g:0 < Q (f,a):=by
     have C:=(Matrix.posDef_iff_dotProduct_mulVec.mp
      (zz z (b hmin_mem.1))).2 s
     simpa[Q,dotProduct,Matrix.mulVec,star_trivial,mSm,mul_assoc,mul_left_comm, mul_comm] using C
   refine⟨Q (f,a),g,fun x B v=>?_⟩
   by_cases A:v=0
   · simp[A]
   · have q:0 < ‖v‖:=norm_pos_iff.mpr A
     set u:Md m:=‖v‖⁻¹•v
     have k:(x,u)∈S:=⟨B,by
      rw[mem_sphere_zero_iff_norm,nSm,rNa,abs_inv,aOp q, inv_mul_cancel₀ q.ne']⟩
     have D:=hmin_le k
     have l:Q (x,v)=‖v‖ ^ 2*Q (x,u):=by
      simp only[Q,u,pSa,sEm,mSm]
      refine sCg rfl fun i _=>sCg rfl fun j _=>?_
      field_simp [q.ne']
     have J:Q (f,a)<=Q (x,u):=D;rw[show (∑ i,∑ j,chartMetric m z x i j*v i*v j)=Q (x,v) from rfl,l];nlinarith[qNn ‖v‖]
lemma zo {γ:ℝ->M} {a b t:ℝ} (d:a < b) (f:t∈Icc a b)
  (z:M) (c:ContinuousOn γ (Icc a b)) (e:γ t∈(cA m z).source)
  {v:Md m} (g:HasDerivWithinAt (cA m z∘γ) v (Icc a b) t) :
  ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖ ^ 2 =
   ∑ i,∑ j,chartMetric m z (cA m z (γ t)) i j*v i*v j:=by
 have h:γ ⁻¹' (cA m z).source∈𝓝[Icc a b] t := (c t f).preimage_mem_nhdsWithin ((cA m z).open_source.mem_nhds e)
 have k:γ =ᶠ[𝓝[Icc a b] t] (cA m z).symm∘(cA m z∘γ):=by
  filter_upwards[h] with u A
  exact ((cA m z).left_inv A).symm
 have p:γ t=(cA m z).symm ((cA m z∘γ) t) := ((cA m z).left_inv e).symm;have r:=k.mfderivWithin_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡 m) p
 have o:(mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1:Md m) = (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m)
    ((cA m z).symm∘(cA m z∘γ)) (Icc a b) t 1:Md m) :=
  congrArg (fun L=>(L 1:Md m)) r
 have q:∀ (x y:M) (_:x=y) (u:Md m),
   @norm (TSp (𝓡 m) x) _ u=@norm (TSp (𝓡 m) y) _ u:=by
  rintro x _ rfl u;rfl
 rw[show ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc a b) t 1‖ = ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m)
    ((cA m z).symm∘(cA m z∘γ)) (Icc a b) t 1‖ by
  rw[o];exact q _ _ p _]
 have l:(cA m z∘γ) t∈(cA m z).target := (cA m z).map_source e;have w:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m z).symm ((cA m z∘γ) t) :=
  ((cMS (n:=∞)).mdifferentiableOn (by simp) _ l).mdifferentiableAt
   ((cA m z).open_target.mem_nhds l)
 have s:MDifferentiableWithinAt 𝓘(ℝ,ℝ) (𝓡 m) (cA m z∘γ) (Icc a b) t := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr g.differentiableWithinAt
 rw[mfderiv_comp_mfderivWithin t w s
  (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uDI d t f))]
 have B:mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) (cA m z∘γ) (Icc a b) t
   (1:TSp 𝓘(ℝ,ℝ) t)=v:=by
  rw[mfderivWithin_eq_fderivWithin, g.hasFDerivWithinAt.fderivWithin (uDI d t f)]
  change (1:ℝ)•v=v
  exact one_smul ℝ v
 change ‖mfderiv (𝓡 m) (𝓡 m) (cA m z).symm ((cA m z∘γ) t)
  (mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) (cA m z∘γ) (Icc a b) t
   (1:TSp 𝓘(ℝ,ℝ) t))‖ ^ 2=_
 rw[B];exact (zE z v.ofLp).symm
lemma yp {γ:ℝ->M} {q:M} {a:Md m} {B:ℝ} (hB:0 < B)
   (c:γ 0=q) (d:HasDerivWithinAt (cA m q∘γ) a (Ico 0 B) 0)
   (b:ze m γ (Ico 0 B)) :
   let speed:=Real.sqrt (∑ i,∑ j,chartMetric m q (cA m q q) i j*a i*a j)
   (∀ s∈Ico 0 B,∀ t∈Ico 0 B,s<=t->dist (γ s) (γ t)<=speed*(t-s)) ∧
   (∀ t∈Ico 0 B,∀ z:M,γ t∈(cA m z).source →
     ∀ v:Md m,HasDerivWithinAt (cA m z∘γ) v (Ico 0 B) t →
      ∑ i,∑ j,chartMetric m z (cA m z (γ t)) i j*v i*v j=speed ^ 2):=by
 intro speed;have o:0<=speed:=rSn _
 have l:speed ^ 2=∑ i,∑ j,chartMetric m q (cA m q q) i j*a i*a j:=by
   refine rSq2 ?_
   rw[zE q (x:=cA m q q) a.ofLp];exact qNn _
 have h:∀ T∈Ioo 0 B,
     ∀ t∈Icc 0 T,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) γ (Icc 0 T) t 1‖=speed:=by
   intro T L
   have g:Icc 0 T⊆Ico 0 B:=fun u A=>⟨A.1,A.2.trans_lt L.2⟩
   obtain⟨_,N,_,k,_⟩:=zM L.1.le (zs b g)
   have D:N=speed:=by
     rw[← k 0 ⟨lRf,L.1.le⟩];have r:=zo L.1 ⟨lRf,L.1.le⟩ q (b.1.mono g)
      (c ▸ mCS (Md m) q) (d.mono g)
     rw[show cA m q (γ 0)=cA m q q by rw[c],← l] at r
     exact (sq_eq_sq₀ (nNn _) o).mp r
   intro t w;rw[k t w,D]
 refine⟨?_,?_⟩
 · intro s P t w O
   rcases O.eq_or_lt with rfl | hst_lt
   · simp
   have g:Icc s t⊆Ico 0 B:=fun u A=>⟨P.1.trans A.1,A.2.trans_lt w.2⟩
   obtain⟨_,N,_,k,J⟩:=zM hst_lt.le (zs b g);have y:0 < t:=lEL P.1 hst_lt
   have e:(s+t)/2∈Ioo s t:=⟨by linarith,by linarith⟩
   have f:(s+t)/2∈Ioo 0 t:=⟨by linarith[P.1],by linarith⟩
   have D:N=speed:=by rw[← k ((s+t)/2) ⟨e.1.le,e.2.le⟩, mfderivWithin_of_mem_nhds (iMn e.1 e.2), ← mfderivWithin_of_mem_nhds (iMn f.1 f.2), h t ⟨y,w.2⟩ ((s+t)/2) ⟨f.1.le,f.2.le⟩]
   rwa [D] at J
 · intro t w z Q v R;let T:ℝ:=(t+B)/2
   have C:t < T:=by dsimp[T];linarith[w.2]
   have K:T < B:=by dsimp[T];linarith[w.2]
   have p:0 < T:=lEL w.1 C
   have g:Icc 0 T⊆Ico 0 B:=fun u A=>⟨A.1,A.2.trans_lt K⟩
   have r:=zo p ⟨w.1,C.le⟩ z (b.1.mono g) Q (R.mono g);rw[h T ⟨p,K⟩ t ⟨w.1,C.le⟩] at r;exact r.symm
lemma qb {γ:ℝ->M} {q:M} {c:Md m} {B:ℝ} (h:0 < B) (e:γ 0=q) (g:HasDerivWithinAt (cA m q∘γ) c (Ico 0 B) 0) (d:ze m γ (Ico 0 B)) : ∃ ε > 0,∃ γ_new:ℝ->M,EqOn γ_new γ (Ico 0 B)/\ze m γ_new (Ico 0 (B+ε)):=by
 set speed:=Real.sqrt (∑ i,∑ j,chartMetric m q (cA m q q) i j*c i*c j)
 have hy:0<=speed:=rSn _;obtain⟨hn,hz⟩:=yp h e g d
 have h26:∃ z:M,Tendsto γ (𝓝[<] B) (𝓝 z):=by
   have a6:Cauchy (Filter.map γ (𝓝[<] B)):=by
     rw[Metric.cauchy_iff]
     refine⟨Filter.map_neBot,fun ε k8=>?_⟩
     set δ:=min B (ε/(2*(speed+1)))
     have kr:0 < δ:=ltM h (by positivity)
     refine⟨γ '' Ioo (B-δ) B,Filter.image_mem_map ?_,?_⟩
     · rw[mNw]
       exact⟨Ioi (B-δ),iOm (by linarith),fun t O=>⟨mem_Ioi.mp O.1,O.2⟩⟩
     · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,O,rfl⟩
       have ku:s∈Ico 0 B:=⟨by linarith[hs.1,mnL B (ε/(2*(speed+1)))],hs.2⟩
       have kt:t∈Ico 0 B:=⟨by linarith[O.1,mnL B (ε/(2*(speed+1)))],O.2⟩
       have hk:|t-s| < δ:=by rw[abs_lt];constructor<;>linarith[hs.1,hs.2,O.1,O.2]
       have k1:dist (γ s) (γ t)<=speed * |t-s|:=by
         rcases le_total s t with hle | hle
         · rw[aOn (sub_nonneg.mpr hle)];exact hn s ku t kt hle
         · rw[dCm,abs_of_nonpos (sub_nonpos.mpr hle),neg_sub];exact hn t kt s ku hle
       calc dist (γ s) (γ t)
           ≤ speed * |t-s|:=k1
         _<=(speed+1)*δ:=by nlinarith[abs_nonneg (t-s)]
         _<=(speed+1)*(ε/(2*(speed+1))) :=
             mlL (mnR _ _) (by positivity)
         _=ε/2:=by field_simp [show speed+1≠0 by linarith]
         _ < ε:=half_lt_self k8
   exact CompleteSpace.complete a6
 obtain⟨z,kg⟩:=h26;obtain⟨kq,km,hq,hc,k5,h24⟩:=qj (m:=m) z
 have ka:(cA m z).symm '' ball (cA m z z) kq∈𝓝 z:=by
   have h1:(cA m z) ⁻¹' ball (cA m z z) kq ∩ (cA m z).source∈𝓝 z := Filter.inter_mem
       (((cA m z).continuousAt (mCS (Md m) z)).preimage_mem_nhds
         (ball_mem_nhds _ km))
       ((cA m z).open_source.mem_nhds (mCS (Md m) z))
   refine Filter.mem_of_superset h1 fun y ⟨hy1,hy2⟩ =>
     ⟨cA m z y,hy1,(cA m z).left_inv hy2⟩
 have b4:γ ⁻¹' ((cA m z).symm '' ball (cA m z z) kq)∈𝓝[<] B := kg ka;rw[mNw] at b4;obtain⟨h56,k6,kd⟩:=b4;rw[mNi] at k6;obtain⟨hv,h36,hh⟩:=k6;let v:ℝ:=max 0 (B-hv/2)
 have h17:v < B:=max_lt h (by linarith)
 have T:0<=v:=mxL _ _;let x:ℝ->Md m:=cA m z∘γ;have J:∀ t∈Ico v B,γ t∈(cA m z).source ∧
     x t∈closedBall (cA m z z) kq:=by
   intro t O
   have ky:t∈ball B hv:=by
     rw[mem_ball,rDe,abs_of_neg (sub_neg.mpr O.2)]
     have:B-hv/2<=t:=le_trans (mxR _ _) O.1
     linarith
   obtain⟨u,hj,ks⟩:=kd ⟨hh ky,O.2⟩;have kk:u∈(cA m z).target:=hq (ball_subset_closedBall hj);refine⟨ks ▸ (cA m z).map_target kk,?_⟩
   simp only[x,Function.comp_apply,← ks,(cA m z).right_inv kk];exact ball_subset_closedBall hj
 let D:ℝ->Md m:=fun t=>derivWithin x (Ico v B) t
 have h8:∀ t∈Ico v B,
     HasDerivWithinAt (fun l=>(x l,D l)) (z7 z (x t,D t)) (Ico v B) t:=by
   intro t O;obtain⟨ε,k8,_,_,kp,kh⟩:=d.2 t ⟨T.trans O.1,O.2⟩ z
     (J t O).1
   set W:=Ico v B∩Ioo (t-ε) (t+ε)
   have ha:W⊆Ico 0 B∩Ioo (t-ε) (t+ε) := inter_subset_inter_left _ (Ico_subset_Ico_left T);have h33:W∈𝓝[Ico v B] t :=
     inter_mem_nhdsWithin _ (oMn (by linarith) (by linarith))
   have h48:UniqueDiffOn ℝ W:=fun u hu =>
     (uniqueDiffOn_Ico v B u hu.1).inter (oMn hu.2.1 hu.2.2)
   have k9:∀ u∈W,D u=kp u:=by
     intro u hu
     have hdu:HasDerivWithinAt x (kp u) W u := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt u
         (kh u (ha hu))).mono ha
     rw[← hdu.derivWithin (h48 u hu)]
     exact (derivWithin_inter (s:=Ico v B) (t:=Ioo (t-ε) (t+ε))
       (oMn hu.2.1 hu.2.2)).symm
   have h1:HasDerivWithinAt (fun l=>(x l,D l)) (z7 z (x t,D t)) W t:=by
     rw[k9 t ⟨O,by linarith,by linarith⟩]
     exact ((kh t ⟨⟨T.trans O.1,O.2⟩,by linarith,by linarith⟩).mono ha).congr
       (fun u hu=>Prod.ext rfl (k9 u hu))
       (Prod.ext rfl (k9 t ⟨O,by linarith,by linarith⟩))
   exact h1.mono_of_mem_nhdsWithin h33
 let U:ℝ:=(v+B)/2
 have R:v < U:=by dsimp[U];linarith
 have b2:U < B:=by dsimp[U];linarith
 have h15:∀ t∈Ico U B,‖D t‖<=speed/Real.sqrt hc:=by
   intro t O;have a0:v < t:=lLL R O.1
   have h12:HasDerivWithinAt x (D t) (Ico 0 B) t:=by
     have h1:=(cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t
       (h8 t ⟨a0.le,O.2⟩)
     exact h1.mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Ioi v,iOm a0,fun s hs=>⟨(mem_Ioi.mp hs.1).le,hs.2.2⟩⟩)
   have hsq:∑ i,∑ j,chartMetric m z (x t) i j*(D t) i*(D t) j=speed ^ 2 := hz t ⟨T.trans a0.le,O.2⟩ z
       (J t ⟨a0.le,O.2⟩).1 (D t) h12
   have h55:=h24 (x t) (J t ⟨a0.le,O.2⟩).2 (D t);have a2:0 < Real.sqrt hc:=Real.sqrt_pos.mpr k5;rw[le_div_iff₀ a2]
   have h49:(‖D t‖*Real.sqrt hc) ^ 2<=speed ^ 2:=by rw[mul_pow,rSq2 k5.le];linarith
   nlinarith[nNn (D t),hy,mNn (nNn (D t)) a2.le]
 let M_v:ℝ:=speed/Real.sqrt hc;let ke:Set (Md m × Md m) := closedBall (cA m z z) kq ×ˢ closedBall (0:Md m) M_v;have h35:IsCompact ke:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
 have h34:ke⊆(cA m z).target ×ˢ univ:=fun p hp=>⟨hq hp.1,trivial⟩
 obtain⟨h53,h52⟩:=h35.exists_bound_of_continuousOn
   ((zI z).continuousOn.mono h34)
 let b0:ℝ:=max h53 1;have a9:0 < b0:=lLL zLt (mxR _ _)
 have kj:∀ s∈Ico U B,∀ t∈Ico U B,s<=t->‖D t-D s‖<=b0*(t-s):=by
   intro s hs t O hst
   have A:Icc s t⊆Ico v B:=fun u hu =>
     ⟨R.le.trans (hs.1.trans hu.1),hu.2.trans_lt O.2⟩
   have kx:∀ u∈Icc s t,HasDerivWithinAt D (z7 z (x u,D u)).2 (Icc s t) u := fun u hu=>((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt u
       (h8 u (A hu))).mono A
   have h32:∀ u∈Ico s t,‖(z7 z (x u,D u)).2‖<=b0:=by intro u hu;have h16:(x u,D u)∈ke := ⟨(J u (A ⟨hu.1,hu.2.le⟩)).2, mem_closedBall_zero_iff.mpr (h15 u ⟨hs.1.trans hu.1,hu.2.trans O.2⟩)⟩;exact (norm_snd_le (z7 z (x u,D u))).trans ((h52 _ h16).trans (mxL _ _))
   exact norm_image_sub_le_of_norm_deriv_right_le_segment
     (fun u hu=>(kx u hu).continuousWithinAt)
     (fun u hu=>(kx u ⟨hu.1,hu.2.le⟩).mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Iio t,iIm hu.2,fun l r=>⟨hu.1.trans r.2,(mem_Iio.mp r.1).le⟩⟩))
     h32 t (right_mem_Icc.mpr hst)
 have h27:∃ he:Md m,Tendsto D (𝓝[<] B) (𝓝 he):=by
   have a6:Cauchy (Filter.map D (𝓝[<] B)):=by
     rw[Metric.cauchy_iff]
     refine⟨Filter.map_neBot,fun ε k8=>?_⟩
     let δ:=min (B-U) (ε/(2*b0))
     have kr:0 < δ:=ltM (sub_pos.mpr b2) (by positivity)
     refine⟨D '' Ioo (B-δ) B,Filter.image_mem_map ?_,?_⟩
     · rw[mNw]
       exact⟨Ioi (B-δ),iOm (by linarith),fun t O=>⟨mem_Ioi.mp O.1,O.2⟩⟩
     · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,O,rfl⟩
       have ku:s∈Ico U B:=⟨by linarith[hs.1,mnL (B-U) (ε/(2*b0))],hs.2⟩
       have kt:t∈Ico U B:=⟨by linarith[O.1,mnL (B-U) (ε/(2*b0))],O.2⟩
       have k1:dist (D s) (D t)<=b0 * |t-s|:=by
         rw[dEn]
         rcases le_total s t with hle | hle
         · rw[nSr,aOn (sub_nonneg.mpr hle)];exact kj s ku t kt hle
         · rw[abs_of_nonpos (sub_nonpos.mpr hle),neg_sub];exact kj t kt s ku hle
       have hk:|t-s| < δ:=by rw[abs_lt];constructor<;>linarith[hs.1,hs.2,O.1,O.2]
       calc dist (D s) (D t)
           ≤ b0 * |t-s|:=k1
         _<=b0*δ:=mlL hk.le a9.le
         _<=b0*(ε/(2*b0)):=mlL (mnR _ _) a9.le
         _=ε/2:=by field_simp [a9.ne']
         _ < ε:=half_lt_self k8
   exact CompleteSpace.complete a6
 obtain⟨he,h14⟩:=h27;obtain⟨o,hg,k,h9,b7,hw,h3⟩ := yk z he B
 obtain⟨h6,h11,_,_,C,b8⟩ :=
   h3.2 B ⟨by linarith,by linarith⟩ z (h9 ▸ mCS (Md m) z)
 let hr:=min (B-U) (min o h6);have h54:0 < hr:=ltM (sub_pos.mpr b2) (ltM hg h11)
 let N:ℝ->Md m:=fun t=>if t < B then x t else cA m z z
 let P:ℝ->Md m:=fun t=>if t < B then D t else he
 have h13:Tendsto x (𝓝[<] B) (𝓝 (cA m z z)) := ((cA m z).continuousAt (mCS (Md m) z)).tendsto.comp kg;let w:ℝ:=B-hr/2
 have a7:w < B:=by dsimp[w];linarith
 have a8:U<=w:=by
   have:hr<=B-U:=mnL _ _
   dsimp[w];linarith
 have L:Icc w B⊆Ioo (B-o) (B+o)∩Ioo (B-h6) (B+h6):=by
   intro t O;have h1:hr<=o:=(mnR _ _).trans (mnL _ _);have h2:hr<=h6:=(mnR _ _).trans (mnR _ _);dsimp[w] at O
   exact⟨⟨by linarith[O.1],by linarith[O.2]⟩,⟨by linarith[O.1],by linarith[O.2]⟩⟩
 have b1:C B=he:=by
   have hd1:HasDerivWithinAt (cA m z∘k) (C B)
       (Ioo (B-o) (B+o)∩Ioo (B-h6) (B+h6)) B :=
     (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt B
       (b8 B ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)
   have h42:Ioo (B-o) (B+o)∩Ioo (B-h6) (B+h6)∈𝓝 B :=
     Filter.inter_mem (oMn (by linarith) (by linarith)) (oMn (by linarith) (by linarith))
   exact (hd1.hasDerivAt h42).unique hw
 have a5:ContinuousOn (fun t=>(N t,P t)) (Icc w B):=by
   intro t O
   by_cases hlt:t < B
   · have hm:Iio B∈𝓝 t:=iIm hlt
     have h30:(fun l=>(N l,P l)) =ᶠ[𝓝[Icc w B] t] fun l=>(x l,D l):=by
       filter_upwards[nLn hm] with l r
       simp[N,P,mem_Iio.mp r]
     have hct:ContinuousWithinAt (fun l=>(x l,D l)) (Icc w B) t := ((h8 t ⟨R.le.trans (a8.trans O.1),hlt⟩).mono
         (fun u hu=>⟨R.le.trans (a8.trans hu.1.1),mem_Iio.mp hu.2⟩)).continuousWithinAt.mono_of_mem_nhdsWithin
           (inter_mem_nhdsWithin _ hm)
     exact hct.congr_of_eventuallyEq h30 (by simp[N,P,hlt])
   · have htB:t=B:=lAn O.2 (not_lt.mp hlt)
     rw[htB,ContinuousWithinAt, show (N B,P B)=(cA m z z,he) by simp[N,P]]
     have a4:Tendsto (fun l=>(x l,D l)) (𝓝[<] B) (𝓝 (cA m z z,he)) := h13.prodMk_nhds h14
     rw[Metric.tendsto_nhdsWithin_nhds] at a4 ⊢;intro ε k8;obtain⟨δ,hδ,A⟩:=a4 ε k8
     refine⟨δ,hδ,fun l r h45=>?_⟩
     rcases r.2.eq_or_lt with rfl | hτ_lt
     · simp[N,P,k8]
     · simpa[N,P,hτ_lt] using A hτ_lt h45
 have h47:ContDiffAt ℝ 1 (z7 z) (cA m z z,he) := ((zI z).contDiffAt
     (((cA m z).open_target.prod isOpen_univ).mem_nhds
       ⟨mCT (Md m) z,trivial⟩)).of_le (by simp)
 obtain⟨k2,kf,k3,h25⟩:=h47.exists_lipschitzOnWith
 have k0:ContinuousOn (fun t=>((cA m z∘k) t,C t)) (Icc w B) := fun t O=>((b8 t (L O)).mono L).continuousWithinAt
 have kl:(fun t=>(N t,P t)) ⁻¹' kf∈𝓝[Icc w B] B := (a5 B (right_mem_Icc.mpr a7.le)).preimage_mem_nhdsWithin
     (by simpa[N,P] using k3)
 have b3:(fun t=>((cA m z∘k) t,C t)) ⁻¹' kf∈𝓝[Icc w B] B := (k0 B (right_mem_Icc.mpr a7.le)).preimage_mem_nhdsWithin
     (by simpa[Function.comp_apply,h9,b1] using k3)
 rw[Metric.mem_nhdsWithin_iff] at kl b3;obtain⟨kn,h40,h19⟩:=kl;obtain⟨ko,h41,h20⟩:=b3;let hd:ℝ:=min (B-w) (min kn ko);have h39:0 < hd:=ltM (sub_pos.mpr a7) (ltM h40 h41);let S:ℝ:=B-hd/2
 have b9:S < B:=by dsimp[S];linarith
 have h5:w<=S:=by
   have:hd<=B-w:=mnL _ _
   dsimp[S];linarith
 have k4:∀ t∈Ico S B,γ t=k t:=by
   have h0:∀ l∈Icc 0 (B-S), B-l∈Icc w B ∧
       (N (B-l),P (B-l))∈kf ∧
       ((cA m z∘k) (B-l),C (B-l))∈kf:=by
     intro l r
     have kz:B-l∈Icc w B:=⟨by linarith[r.2,h5],by linarith[r.1]⟩
     have hdL:B-l∈ball B kn:=by
       rw[mem_ball,rDe,show B-l-B=-l by ring,abs_neg,aOn r.1]
       have:hd<=kn:=(mnR _ _).trans (mnL _ _)
       dsimp[S] at r;linarith[r.2]
     have hdE:B-l∈ball B ko:=by
       rw[mem_ball,rDe,show B-l-B=-l by ring,abs_neg,aOn r.1]
       have:hd<=ko:=(mnR _ _).trans (mnR _ _)
       dsimp[S] at r;linarith[r.2]
     exact⟨kz,h19 ⟨hdL,kz⟩,h20 ⟨hdE,kz⟩⟩
   have kb:∀ η∈Ioo 0 (B-S),∀ l∈Icc η (B-S), ‖(N (B-l),P (B-l))-((cA m z∘k) (B-l),C (B-l))‖ ≤
         ‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖ *
           Real.exp ((k2:ℝ)*(l-η)):=by
     intro η k7;have h44:=nGr
       (f:=fun l=>(N (B-l),P (B-l))-((cA m z∘k) (B-l),C (B-l)))
       (f':=fun l=>-(z7 z (N (B-l),P (B-l)) - z7 z ((cA m z∘k) (B-l),C (B-l))))
       (δ:=‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖)
       (K:=(k2:ℝ)) (ε:=0) (a:=η) (b:=B-S)
       (by
         have h4:MapsTo (fun l=>B-l) (Icc η (B-S)) (Icc w B) := fun l r=>(h0 l ⟨k7.1.le.trans r.1,r.2⟩).1
         exact (a5.comp (continuous_const.sub continuous_id).continuousOn h4).sub
           (k0.comp (continuous_const.sub continuous_id).continuousOn h4))
       (fun l r=>by
         have V:0 < l:=lLL k7.1 r.1
         have h37:B-l < B:=by linarith
         have h28:v<=B-l:=by linarith[r.2,h5,a8,R]
         have h38:HasDerivWithinAt (fun u=>B-u) (-1:ℝ) (Ici l) l:=by
           have h1:=(hasDerivWithinAt_const l (Ici l) B).fun_sub (hasDerivWithinAt_id l (Ici l));simpa using h1
         have h50:HasDerivWithinAt (fun u=>(N (B-u),P (B-u)))
             ((-1:ℝ)•z7 z (N (B-l),P (B-l))) (Ici l) l:=by
           have h1:=h8 (B-l) ⟨h28,h37⟩
           have h4:MapsTo (fun u=>B-u) (Ici l∩Iio (B-S)) (Ico v B):=fun u hu =>
             ⟨by linarith[mem_Iio.mp hu.2,h5,a8,R],
              by linarith[V,mem_Ici.mp hu.1]⟩
           have h46:=(h1.scomp l (h38.mono inter_subset_left) h4).mono_of_mem_nhdsWithin
             (inter_mem_nhdsWithin _ (iIm r.2))
           have kw:(fun u=>(N (B-u),P (B-u))) =ᶠ[𝓝[Ici l] l]
               fun u=>(x (B-u),D (B-u)):=by
             filter_upwards[nLn (iOm V)] with u hu
             simp[N,P,show B-u < B by linarith[mem_Ioi.mp hu]]
           have kv:(N (B-l),P (B-l))=(x (B-l),D (B-l)):=by simp[N,P,h37]
           rw[kv];exact h46.congr_of_eventuallyEq kw kv
         have h51:HasDerivWithinAt (fun u=>((cA m z∘k) (B-u),C (B-u)))
             ((-1:ℝ)•z7 z ((cA m z∘k) (B-l),C (B-l))) (Ici l) l:=by
           have h1:=(b8 (B-l) (L (h0 l ⟨V.le,r.2.le⟩).1)).mono L
           have h4:MapsTo (fun u=>B-u) (Ici l∩Iio (B-S)) (Icc w B):=fun u hu =>
             (h0 u ⟨V.le.trans (mem_Ici.mp hu.1),(mem_Iio.mp hu.2).le⟩).1
           exact (h1.scomp l (h38.mono inter_subset_left) h4).mono_of_mem_nhdsWithin
             (inter_mem_nhdsWithin _ (iIm r.2))
         have A:=h50.sub h51;rw[← smul_sub,neg_one_smul] at A
         exact A)
       lRf
       (fun l r=>by
         have hb:=h0 l ⟨k7.1.le.trans r.1,r.2.le⟩;have hl:=h25.dist_le_mul _ hb.2.1 _ hb.2.2;rw[dEn,dEn] at hl;rw[norm_neg]
         simpa using hl)
     intro l r;simpa[gronwallBound_ε0] using h44 l r
   intro t O
   set l:=B-t
   have V:0 < l:=sub_pos.mpr O.2
   have b5:l<=B-S:=by linarith[O.1]
   have h23:‖(N (B-l),P (B-l))-((cA m z∘k) (B-l),C (B-l))‖=0:=by
     apply lAn _ (nNn _)
     have ho:ContinuousOn
         (fun η=>‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖)
         (Icc 0 (B-S)):=by
       have h4:MapsTo (fun η=>B-η) (Icc 0 (B-S)) (Icc w B) := fun η k7=>(h0 η k7).1
       exact ((a5.comp (continuous_const.sub continuous_id).continuousOn h4).sub
         (k0.comp (continuous_const.sub continuous_id).continuousOn h4)).norm
     have h1:Tendsto
         (fun η=>‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖)
         (𝓝[Ioo 0 l] 0) (𝓝 0):=by
       have hc0:=ho 0 ⟨lRf,sub_nonneg.mpr b9.le⟩
       rw[ContinuousWithinAt,
         show ‖(N (B-0),P (B-0))-((cA m z∘k) (B-0),C (B-0))‖=0 by
           simp[N,P,h9,b1]] at hc0
       exact hc0.mono_left (nhdsWithin_mono 0 fun η k7=>⟨k7.1.le,k7.2.le.trans b5⟩)
     have h2:Tendsto (fun η=>Real.exp ((k2:ℝ)*(l-η))) (𝓝[Ioo 0 l] 0)
         (𝓝 (Real.exp ((k2:ℝ)*(l-0)))) :=
       ((continuous_const.mul (continuous_const.sub continuous_id)).rexp).continuousAt.tendsto.mono_left
         nLn
     have h43:Tendsto
         (fun η=>‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖ * Real.exp ((k2:ℝ)*(l-η)))
         (𝓝[Ioo 0 l] 0) (𝓝 0):=by
       simpa using h1.mul h2
     have hne:(𝓝[Ioo 0 l] (0:ℝ)).NeBot :=
       mem_closure_iff_nhdsWithin_neBot.mp (by rw[closure_Ioo V.ne];exact left_mem_Icc.mpr V.le)
     have h29:∀ᶠ η in 𝓝[Ioo 0 l] 0, ‖(N (B-l),P (B-l))-((cA m z∘k) (B-l),C (B-l))‖ ≤
         ‖(N (B-η),P (B-η))-((cA m z∘k) (B-η),C (B-η))‖ *
           Real.exp ((k2:ℝ)*(l-η)):=by
       filter_upwards[sMn] with η k7
       exact kb η ⟨k7.1,k7.2.trans_le b5⟩ l ⟨k7.2.le,b5⟩
     exact ge_of_tendsto h43 h29
   have heq:=sub_eq_zero.mp (norm_eq_zero.mp h23)
   have h31:x t=(cA m z∘k) t:=by
     have h1:=congrArg Prod.fst heq;simpa[l,sub_sub_cancel,N,O.2] using h1
   have h21:γ t∈(cA m z).source := (J t ⟨R.le.trans (a8.trans (h5.trans O.1)),O.2⟩).1;have h22:k t∈(cA m z).source := b7 t (L ⟨h5.trans O.1,O.2.le⟩).1;rw[← (cA m z).left_inv h21,← (cA m z).left_inv h22];exact congrArg (cA m z).symm h31
 let γ_new:ℝ->M:=fun t=>if t < B then γ t else k t
 refine⟨o,hg,γ_new,fun t O=>by simp[γ_new,O.2],?_⟩
 have kc:ContinuousOn γ_new (Ico 0 (B+o)):=by
   intro t O
   by_cases hlt:t < B
   · have A:Ico 0 B∈𝓝[Ico 0 (B+o)] t:=by
       rw[mNw]
       exact⟨Iio B,iIm hlt,fun s hs=>⟨hs.2.1,mem_Iio.mp hs.1⟩⟩
     have kw:γ_new =ᶠ[𝓝[Ico 0 (B+o)] t] γ:=by
       filter_upwards[nLn (iIm hlt)] with s hs
       simp[γ_new,mem_Iio.mp hs]
     exact ((d.1 t ⟨O.1,hlt⟩).mono_of_mem_nhdsWithin A).congr_of_eventuallyEq
       kw (by simp[γ_new,hlt])
   · have hgt:S < t:=lLL b9 (not_lt.mp hlt)
     have A:Ioo (B-o) (B+o)∈𝓝[Ico 0 (B+o)] t:=by
       rw[mNw]
       exact⟨Ioi S,iOm hgt,fun s hs =>
         ⟨by have h1:hr<=o:=(mnR _ _).trans (mnL _ _)
             dsimp[w] at h5;linarith[mem_Ioi.mp hs.1],hs.2.2⟩⟩
     have kw:γ_new =ᶠ[𝓝[Ico 0 (B+o)] t] k:=by
       filter_upwards[nLn (iOm hgt)] with s hs
       by_cases hsB:s < B
       · simp[γ_new,hsB,k4 s ⟨(mem_Ioi.mp hs).le,hsB⟩]
       · simp[γ_new,hsB]
     exact ((h3.1 t ⟨by linarith[not_lt.mp hlt],O.2⟩).mono_of_mem_nhdsWithin A).congr_of_eventuallyEq
       kw (by simp[γ_new,hlt])
 refine zt kc fun t O=>?_
 by_cases hlt:t < B
 · obtain⟨Q,b6,a1,a3,hf,hx⟩:=d.2 t ⟨O.1,hlt⟩ (γ t) (mCS _ _)
   set ε:=min Q (B-t)
   have k8:0 < ε:=ltM b6 (sub_pos.mpr hlt)
   have A:Ico 0 (B+o)∩Ioo (t-ε) (t+ε)⊆Ico 0 B∩Ioo (t-Q) (t+Q) := fun l r=>⟨⟨r.1.1,by linarith[r.2.2,mnR Q (B-t)]⟩,
       ⟨by linarith[r.2.1,mnL Q (B-t)],by linarith[r.2.2,mnL Q (B-t)]⟩⟩
   refine⟨γ t,by simp[γ_new,hlt],ε,k8, fun l r=>by simp[γ_new,(A r).1.2,a1 l (A r)], fun l r=>by simp only[Function.comp_apply,γ_new,if_pos (A r).1.2];exact a3 l (A r),
     hf,fun l r=>by
       have h1:=((hx l (A r)).mono A).congr
         (f₁:=fun u=>((cA m (γ t)∘γ_new) u,hf u))
         (fun u hu=>by simp only[Function.comp_apply,γ_new,if_pos (A hu).1.2])
         (by simp only[Function.comp_apply,γ_new,if_pos (A r).1.2])
       simpa only [Function.comp_apply,γ_new,if_pos (A r).1.2] using h1⟩
 · have hgt:S < t:=lLL b9 (not_lt.mp hlt)
   have h18:t∈Ioo (B-o) (B+o):=⟨by linarith[not_lt.mp hlt],O.2⟩
   obtain⟨Q,b6,a1,a3,hf,hx⟩:=h3.2 t h18 (k t) (mCS _ _)
   set ε:=min Q (t-S)
   have k8:0 < ε:=ltM b6 (sub_pos.mpr hgt)
   have A:Ico 0 (B+o)∩Ioo (t-ε) (t+ε) ⊆ Ioo (B-o) (B+o)∩Ioo (t-Q) (t+Q):=fun l r =>
     ⟨⟨by have h1:hr<=o:=(mnR _ _).trans (mnL _ _)
          dsimp[w] at h5
          linarith[r.2.1,mnR Q (t-S)],r.1.2⟩,
      ⟨by linarith[r.2.1,mnL Q (t-S)],
       by linarith[r.2.2,mnL Q (t-S)]⟩⟩
   have h7:∀ l∈Ico 0 (B+o)∩Ioo (t-ε) (t+ε),γ_new l=k l:=by
     intro l r
     have h10:S < l:=by linarith[r.2.1,mnR Q (t-S)]
     by_cases hτB:l < B
     · simp[γ_new,hτB,k4 l ⟨h10.le,hτB⟩]
     · simp[γ_new,hτB]
   refine⟨k t,by simp[γ_new,hlt],ε,k8, fun l r=>by rw[h7 l r];exact a1 l (A r), fun l r=>by simp only[Function.comp_apply,h7 l r];exact a3 l (A r),
     hf,fun l r=>by
       have h1:=((hx l (A r)).mono A).congr
         (f₁:=fun u=>((cA m (k t)∘γ_new) u,hf u))
         (fun u hu=>by simp only[Function.comp_apply,h7 u hu])
         (by simp only[Function.comp_apply,h7 l r])
       simpa only [Function.comp_apply,h7 l r] using h1⟩
lemma yX (q:M) (s:Set ℝ):ze m (fun _=>q) s:=by
 refine zt cOC fun t _ =>
  ⟨q,mCS (Md m) q,1,zLt, fun _ _=>mCS (Md m) q, fun _ _=>mCT (Md m) q, fun _=>0,fun a _=>?_⟩
 have b:z7 q (cA m q q,(0:Md m))=(0,0):=by ext i<;>simp[z7]
 rw[show ((cA m q∘fun _:ℝ=>q) a,(0:Md m)) = (cA m q q,(0:Md m)) from rfl,b]
 exact hasDerivWithinAt_const a _ (cA m q q,(0:Md m))
lemma yl {γ:ℝ->M} {s:Set ℝ} (a:ze m γ s) {c:ℝ} (b:c≠0) : ze m (fun t=>γ (c*t)) ((fun t=>c*t) ⁻¹' s):=by
 have k:ContinuousOn (fun t=>γ (c*t)) ((fun t=>c*t) ⁻¹' s) := a.1.comp (continuous_const.mul continuous_id).continuousOn (mapsTo_preimage _ s)
 refine zt k fun t w=>?_
 obtain⟨j,r,o,q,v,u⟩:=a.2 (c*t) w (γ (c*t)) (mCS _ _);let g:ℝ:=j / |c|;have l:0 < g:=dPs r (abs_pos.mpr b)
 have f:MapsTo (fun d=>c*d) (((fun d=>c*d) ⁻¹' s)∩Ioo (t-g) (t+g))
     (s∩Ioo (c*t-j) (c*t+j)):=by
   intro d e;refine⟨e.1,?_⟩
   have z:|d-t| < g:=by rw[abs_lt];constructor<;>linarith[e.2.1,e.2.2]
   have y:|c*d-c*t| < j:=by
     rw[← mul_sub,abs_mul]
     calc |c| * |d-t| < |c| * g:=mLtL z (abs_pos.mpr b)
       _=j:=mul_div_cancel₀ j (abs_ne_zero.mpr b)
   rw[abs_lt] at y
   exact⟨by linarith,by linarith⟩
 refine⟨γ (c*t),mCS _ _,g,l, fun d e=>o (c*d) (f e), fun d e=>q (c*d) (f e), fun d=>c•v (c*d),?_⟩
 have h:(fun d=>c*d) '' (((fun d=>c*d) ⁻¹' s)∩Ioo (t-g) (t+g)) ⊆ s∩Ioo (c*t-j) (c*t+j):=image_subset_iff.mpr f
 exact q6 (p:=γ (c*t)) (x:=cA m (γ (c*t))∘γ) (v:=v)
   c (fun d e=>(u (c*d) (f e)).mono h)
lemma yS (q:M) (a:Md m) : ∃ γ:ℝ->M,γ 0=q/\HasDerivWithinAt (cA m q∘γ) a (Ici 0) 0 ∧ ze m γ (Ici 0):=by
 let S:Set ℝ:={B:ℝ | 0 < B/\∃ γ:ℝ->M,γ 0=q ∧
  HasDerivWithinAt (cA m q∘γ) a (Ico 0 B) 0/\ze m γ (Ico 0 B)}
 have h9:S.Nonempty:=by
  obtain⟨ε,a1,γ,k6,_,b0,b5⟩:=yk q a 0
  have o:Ico 0 ε⊆Ioo (0-ε) (0+ε):=fun t N=>⟨by linarith[N.1],by linarith[N.2]⟩
  exact⟨ε,a1,γ,k6,b0.hasDerivWithinAt,zs b5 o⟩
 have a2:∀ y x:ℝ,0 < y->0 < x →
    ∀ h0 W:ℝ->M, h0 0=q->HasDerivWithinAt (cA m q∘h0) a (Ico 0 y) 0->ze m h0 (Ico 0 y) →
     W 0=q->HasDerivWithinAt (cA m q∘W) a (Ico 0 x) 0->ze m W (Ico 0 x) →
     EqOn h0 W (Ico 0 (min y x)):=by
  intro y x b3 b2 h0 W b6 b8 a9 b9 b7 a8;have a5:0 < min y x:=ltM b3 b2;have a4:Ico 0 (min y x)⊆Ico 0 y:=Ico_subset_Ico_right (mnL _ _);have a3:Ico 0 (min y x)⊆Ico 0 x:=Ico_subset_Ico_right (mnR _ _);refine y0 isPreconnected_Ico (uniqueDiffOn_Ico 0 (min y x))
    (zs a9 a4) (zs a8 a3)
    ⟨lRf,a5⟩ (by rw[b6,b9]) ?_
  rw[b6,(b8.mono a4).derivWithin (uniqueDiffOn_Ico 0 (min y x) 0 ⟨lRf,a5⟩), (b7.mono a3).derivWithin (uniqueDiffOn_Ico 0 (min y x) 0 ⟨lRf,a5⟩)]
 have k7:¬ BddAbove S:=by
  intro a7
  classical
  let B:ℝ:=sSup S;have ⟨A,l⟩:=h9
  have V:0 < B:=lLL l.1 (le_csSup a7 l)
  let e:ℝ->M:=fun t =>
    if h:∃ v∈S,t < v then (Classical.choose h.choose_spec.1.2) t else q
  have g:∀ v (r:v∈S) (c:ℝ->M), c 0=q->HasDerivWithinAt (cA m q∘c) a (Ico 0 v) 0 →
     ze m c (Ico 0 v)->EqOn e c (Ico 0 v):=by
    intro v r c R Q b t N;have a6:∃ k0∈S,t < k0:=⟨v,r,N.2⟩;dsimp only[e];rw[dif_pos a6];let k0:=a6.choose;have w:k0∈S:=a6.choose_spec.1;have h2:t < k0:=a6.choose_spec.2;have O:=Classical.choose_spec w.2;exact a2 k0 v w.1 r.1 _ c O.1 O.2.1 O.2.2 R Q b
     ⟨N.1,ltM h2 N.2⟩
  obtain⟨K,j,P,z⟩:=l.2
  have L:e 0=q:=by rw[g A l K j P z ⟨lRf,l.1⟩,j]
  have h6:HasDerivWithinAt (cA m q∘e) a (Ico 0 B) 0:=by
    have h8:(cA m q∘e) =ᶠ[𝓝[Ico 0 B] 0] (cA m q∘K):=by
     have J:Ico 0 A∈𝓝[Ico 0 B] 0:=by
       rw[mNw]
       exact⟨Iio A,iIm l.1,fun t N=>⟨N.2.1,mem_Iio.mp N.1⟩⟩
     filter_upwards[J] with t N
     exact congrArg (cA m q) (g A l K j P z N)
    have o:Ico 0 A∈𝓝[Ico 0 B] 0:=by
     rw[mNw]
     exact⟨Iio A,iIm l.1,fun t N=>⟨N.2.1,mem_Iio.mp N.1⟩⟩
    exact (P.mono_of_mem_nhdsWithin o).congr_of_eventuallyEq h8 (by simp[L,j])
  have k4:ContinuousOn e (Ico 0 B):=by
    intro t N;obtain⟨v,r,f⟩:=exists_lt_of_lt_csSup h9 N.2;obtain⟨c,R,Q,b⟩:=r.2
    have J:Ico 0 v∈𝓝[Ico 0 B] t:=by
     rw[mNw]
     exact⟨Iio v,iIm f,fun s hs=>⟨hs.2.1,mem_Iio.mp hs.1⟩⟩
    have h8:e =ᶠ[𝓝[Ico 0 B] t] c:=by
     filter_upwards[J] with s hs
     exact g v r c R Q b hs
    exact ((b.1 t ⟨N.1,f⟩).mono_of_mem_nhdsWithin J).congr_of_eventuallyEq h8
     (g v r c R Q b ⟨N.1,f⟩)
  have a0:ze m e (Ico 0 B):=by
    refine zt k4 fun t N=>?_
    obtain⟨v,r,f⟩:=exists_lt_of_lt_csSup h9 N.2;obtain⟨c,R,Q,b⟩:=r.2;obtain⟨p,h7,h3,h5,k1,k2⟩:=b.2 t ⟨N.1,f⟩ (c t) (mCS _ _);let ε:ℝ:=min p (v-t);have a1:0 < ε:=ltM h7 (sub_pos.mpr f)
    have o:Ico 0 B∩Ioo (t-ε) (t+ε)⊆Ico 0 v∩Ioo (t-p) (t+p):=fun T d =>
     ⟨⟨d.1.1,by linarith[d.2.2,mnR p (v-t)]⟩,
      ⟨by linarith[d.2.1,mnL p (v-t)],by linarith[d.2.2,mnL p (v-t)]⟩⟩
    have k3:e t=c t:=g v r c R Q b ⟨N.1,f⟩
    have k:∀ T∈Ico 0 B∩Ioo (t-ε) (t+ε),e T=c T := fun T d=>g v r c R Q b (o d).1
    refine⟨c t,k3 ▸ mCS _ _,ε,a1, fun T d=>by rw[k T d];exact h3 T (o d), fun T d=>by simp only[Function.comp_apply,k T d];exact h5 T (o d),
     k1,fun T d=>by
       have h1:=((k2 T (o d)).mono o).congr
        (f₁:=fun u=>((cA m (c t)∘e) u,k1 u))
        (fun u hu=>by simp only[Function.comp_apply,k u hu])
        (by simp only[Function.comp_apply,k T d])
       simpa only [Function.comp_apply,k T d] using h1⟩
  obtain⟨U,b4,k5,h4,k8⟩ := qb V L h6 a0
  have k9:B+U∈S:=by
    refine⟨by linarith,k5,by rw[h4 ⟨lRf,V⟩,L],?_,k8⟩
    have o:Ico 0 B∈𝓝[Ico 0 (B+U)] 0:=by
     rw[mNw]
     exact⟨Iio B,iIm V,fun s hs=>⟨hs.2.1,mem_Iio.mp hs.1⟩⟩
    have h8:(cA m q∘k5) =ᶠ[𝓝[Ico 0 (B+U)] 0] (cA m q∘e):=by
     filter_upwards[o] with s hs
     exact congrArg (cA m q) (h4 hs)
    exact (h6.mono_of_mem_nhdsWithin o).congr_of_eventuallyEq h8
     (congrArg (cA m q) (h4 ⟨lRf,V⟩))
  have ha:B+U<=B:=le_csSup a7 k9;linarith
 have D:∀ t:ℝ,∃ v∈S,t < v:=by
  intro t
  by_contra h
  push Not at h
  exact k7 ⟨t,h⟩
 let γ:ℝ->M:=fun t=>(Classical.choose (D t).choose_spec.1.2) t
 have C:∀ v (r:v∈S) (c:ℝ->M), c 0=q->HasDerivWithinAt (cA m q∘c) a (Ico 0 v) 0 →
    ze m c (Ico 0 v)->EqOn γ c (Ico 0 v):=by
  intro v r c R Q b t N;let k0:=(D t).choose;have w:k0∈S:=(D t).choose_spec.1;have h2:t < k0:=(D t).choose_spec.2;have O:=Classical.choose_spec w.2;exact a2 k0 v w.1 r.1 _ c O.1 O.2.1 O.2.2 R Q b
    ⟨N.1,ltM h2 N.2⟩
 obtain⟨A,l⟩:=h9;obtain⟨K,j,P,z⟩:=l.2
 have k6:γ 0=q:=by rw[C A l K j P z ⟨lRf,l.1⟩,j]
 have b0:HasDerivWithinAt (cA m q∘γ) a (Ici 0) 0:=by
  have J:Ico 0 A∈𝓝[Ici 0] 0:=by
    rw[mNw]
    exact⟨Iio A,iIm l.1,fun s hs=>⟨hs.2,mem_Iio.mp hs.1⟩⟩
  have h8:(cA m q∘γ) =ᶠ[𝓝[Ici 0] 0] (cA m q∘K):=by
    filter_upwards[J] with s hs
    exact congrArg (cA m q) (C A l K j P z hs)
  exact (P.mono_of_mem_nhdsWithin J).congr_of_eventuallyEq h8 (by simp[k6,j])
 have b1:ContinuousOn γ (Ici 0):=by
  intro t N;obtain⟨v,r,f⟩:=D t;obtain⟨c,R,Q,b⟩:=r.2
  have J:Ico 0 v∈𝓝[Ici 0] t:=by
    rw[mNw]
    exact⟨Iio v,iIm f,fun s hs=>⟨hs.2,mem_Iio.mp hs.1⟩⟩
  have h8:γ =ᶠ[𝓝[Ici 0] t] c:=by
    filter_upwards[J] with s hs
    exact C v r c R Q b hs
  exact ((b.1 t ⟨N,f⟩).mono_of_mem_nhdsWithin J).congr_of_eventuallyEq h8
    (C v r c R Q b ⟨N,f⟩)
 refine⟨γ,k6,b0,zt b1 fun t N=>?_⟩
 obtain⟨v,r,f⟩:=D t;obtain⟨c,R,Q,b⟩:=r.2;obtain⟨p,h7,h3,h5,k1,k2⟩:=b.2 t ⟨N,f⟩ (c t) (mCS _ _);let ε:ℝ:=min p (v-t);have a1:0 < ε:=ltM h7 (sub_pos.mpr f)
 have o:Ici 0∩Ioo (t-ε) (t+ε)⊆Ico 0 v∩Ioo (t-p) (t+p):=fun T d =>
  ⟨⟨d.1,by linarith[d.2.2,mnR p (v-t)]⟩,
   ⟨by linarith[d.2.1,mnL p (v-t)],by linarith[d.2.2,mnL p (v-t)]⟩⟩
 have k3:γ t=c t:=C v r c R Q b ⟨N,f⟩
 have k:∀ T∈Ici 0∩Ioo (t-ε) (t+ε),γ T=c T := fun T d=>C v r c R Q b (o d).1
 refine⟨c t,k3 ▸ mCS _ _,ε,a1, fun T d=>by rw[k T d];exact h3 T (o d), fun T d=>by simp only[Function.comp_apply,k T d];exact h5 T (o d),
  k1,fun T d=>by
    have h1:=((k2 T (o d)).mono o).congr
     (f₁:=fun u=>((cA m (c t)∘γ) u,k1 u))
     (fun u hu=>by simp only[Function.comp_apply,k u hu])
     (by simp only[Function.comp_apply,k T d])
    simpa only [Function.comp_apply,k T d] using h1⟩
lemma ya (q:M) (a:Md m) : ∃ γ:ℝ->M,γ 0=q/\HasDerivAt (cA m q∘γ) a 0 ∧ ze m γ univ:=by
 obtain⟨J,h2,h7,K⟩:=yS q a;obtain⟨C,h6,h8,S⟩:=yS q (-a);obtain⟨b,k,h,O,_,N,y⟩:=yk q a 0
 have P:Ico 0 b⊆Ioo (0-b) (0+b):=fun t Q=>⟨by linarith[Q.1],by linarith[Q.2]⟩
 have l:Ico 0 b⊆Ici 0:=fun _ Q=>Q.1
 have U:EqOn J h (Ico 0 b):=by
   refine y0 isPreconnected_Ico (uniqueDiffOn_Ico 0 b)
     (zs K l) (zs y P)
     ⟨lRf,k⟩ (by rw[h2,O]) ?_
   rw[h2,(h7.mono l).derivWithin (uniqueDiffOn_Ico 0 b 0 ⟨lRf,k⟩), (N.hasDerivWithinAt (s:=Ico 0 b)).derivWithin (uniqueDiffOn_Ico 0 b 0 ⟨lRf,k⟩)]
 have D:ze m (fun t=>h (-t)) (Ico 0 b):=by
   have W:=yl y (c:=-1) (by norm_num)
   have g:Ico 0 b⊆(fun t=>(-1:ℝ)*t) ⁻¹' Ioo (0-b) (0+b):=by
     intro t Q;show (-1:ℝ)*t∈Ioo (0-b) (0+b)
     exact⟨by linarith[Q.2],by linarith[Q.1]⟩
   simpa only [neg_one_mul] using zs W g
 have L:HasDerivWithinAt (cA m q∘fun t=>h (-t)) (-a) (Ico 0 b) 0:=by
   have h9:HasDerivAt (cA m q∘h) a (-(0:ℝ)):=by simpa using N
   have W:=HasDerivAt.scomp (0:ℝ) h9 (hasDerivAt_neg (0:ℝ));simpa[Function.comp_def] using W.hasDerivWithinAt (s:=Ico 0 b)
 have V:EqOn C (fun t=>h (-t)) (Ico 0 b):=by
   refine y0 isPreconnected_Ico (uniqueDiffOn_Ico 0 b)
     (zs S l) D
     ⟨lRf,k⟩ (by simp[h6,O]) ?_
   rw[h6,(h8.mono l).derivWithin (uniqueDiffOn_Ico 0 b 0 ⟨lRf,k⟩), L.derivWithin (uniqueDiffOn_Ico 0 b 0 ⟨lRf,k⟩)]
 let γ:ℝ->M:=fun t=>if 0<=t then J t else C (-t)
 have r:∀ t∈Ioo (-b) b,γ t=h t:=by
   intro t Q
   by_cases h0:0<=t
   · simp only[γ,if_pos h0];exact U ⟨h0,Q.2⟩
   · simp only[γ,if_neg h0]
     have:=V (x:=-t) ⟨by linarith,by linarith[Q.1]⟩
     simpa[neg_neg] using this
 have B:ze m (fun t=>C (-t)) (Iic 0):=by
   have W:=yl S (c:=-1) (by norm_num)
   have g:Iic 0⊆(fun t=>(-1:ℝ)*t) ⁻¹' Ici 0:=by intro t Q;show (0:ℝ)<=(-1:ℝ)*t;linarith[mem_Iic.mp Q]
   simpa only [neg_one_mul] using zs W g
 have h3:ContinuousOn γ univ:=by
   intro t _
   rcases lt_trichotomy t 0 with hlt | rfl | hgt
   · have T:γ =ᶠ[𝓝 t] fun s=>C (-s):=by
       filter_upwards[iIm hlt] with s hs
       simp[γ,not_le.mpr (mem_Iio.mp hs)]
     have hc:ContinuousAt (fun s=>C (-s)) t := (B.1 t hlt.le).continuousAt (Iic_mem_nhds hlt)
     exact (hc.congr T.symm).continuousWithinAt
   · have T:γ =ᶠ[𝓝 0] h:=by
       filter_upwards[oMn (by linarith:-b < 0) k] with s hs
       exact r s hs
     have hc:ContinuousAt h 0 :=
       (y.1 0 ⟨by linarith,by linarith⟩).continuousAt (oMn (by linarith) (by linarith))
     exact (hc.congr T.symm).continuousWithinAt
   · have T:γ =ᶠ[𝓝 t] J:=by
       filter_upwards[iOm hgt] with s hs
       simp[γ,(mem_Ioi.mp hs).le]
     have hc:ContinuousAt J t := (K.1 t hgt.le).continuousAt (Ici_mem_nhds hgt);exact (hc.congr T.symm).continuousWithinAt
 refine⟨γ,by simp[γ,h2],?_,zt h3 fun t _=>?_⟩
 · refine N.congr_of_eventuallyEq ?_
   filter_upwards[oMn (by linarith:-b < 0) k] with s hs
   exact congrArg (cA m q) (r s hs)
 · rcases lt_trichotomy t 0 with hlt | rfl | hgt
   · obtain⟨e,w,o,p,z,A⟩ := B.2 t hlt.le (C (-t)) (mCS _ _)
     let v:ℝ:=min e (-t);have R:0 < v:=ltM w (neg_pos.mpr hlt)
     have g:univ∩Ioo (t-v) (t+v)⊆Iic 0∩Ioo (t-e) (t+e):=fun j d =>
       ⟨by dsimp[v] at d;show j<=0;linarith[d.2.2,mnR e (-t)],
        ⟨by dsimp[v] at d;linarith[d.2.1,mnL e (-t)],
         by dsimp[v] at d;linarith[d.2.2,mnL e (-t)]⟩⟩
     have f:∀ j∈univ∩Ioo (t-v) (t+v),γ j=C (-j):=fun j d=>by
       dsimp[v] at d
       have h4:j < 0:=by linarith[d.2.2,mnR e (-t)]
       simp[γ,not_le.mpr h4]
     refine⟨C (-t),by simp[γ,not_le.mpr hlt],v,R, fun j d=>by rw[f j d];exact o j (g d), fun j d=>by simp only[Function.comp_apply,f j d];exact p j (g d),
       z,fun j d=>by
         have W:=((A j (g d)).mono g).congr
           (f₁:=fun u=>((cA m (C (-t))∘γ) u,z u))
           (fun u hu=>by simp only[Function.comp_apply,f u hu])
           (by simp only[Function.comp_apply,f j d])
         simpa only [Function.comp_apply,f j d] using W⟩
   · obtain⟨e,w,o,p,z,A⟩ :=
       y.2 0 ⟨by linarith,by linarith⟩ (h 0) (mCS _ _)
     let v:ℝ:=min e b;have R:0 < v:=ltM w k;have g:univ∩Ioo (0-v) (0+v)⊆Ioo (0-b) (0+b)∩Ioo (0-e) (0+e) :=
       fun j d=>by
         dsimp[v] at d
         exact⟨⟨by linarith[d.2.1,mnR e b],by linarith[d.2.2,mnR e b]⟩,
          ⟨by linarith[d.2.1,mnL e b],by linarith[d.2.2,mnL e b]⟩⟩
     have f:∀ j∈univ∩Ioo (0-v) (0+v),γ j=h j :=
       fun j d=>r j ⟨by linarith[(g d).1.1],by linarith[(g d).1.2]⟩
     refine⟨h 0,by simp[γ,h2,O],v,R, fun j d=>by rw[f j d];exact o j (g d), fun j d=>by simp only[Function.comp_apply,f j d];exact p j (g d),
       z,fun j d=>by
         have W:=((A j (g d)).mono g).congr
           (f₁:=fun u=>((cA m (h 0)∘γ) u,z u))
           (fun u hu=>by simp only[Function.comp_apply,f u hu])
           (by simp only[Function.comp_apply,f j d])
         simpa only [Function.comp_apply,f j d] using W⟩
   · obtain⟨e,w,o,p,z,A⟩ := K.2 t hgt.le (J t) (mCS _ _)
     let v:ℝ:=min e t;have R:0 < v:=ltM w hgt
     have g:univ∩Ioo (t-v) (t+v)⊆Ici 0∩Ioo (t-e) (t+e):=fun j d =>
       ⟨by dsimp[v] at d;show (0:ℝ)<=j;linarith[d.2.1,mnR e t],
        ⟨by dsimp[v] at d;linarith[d.2.1,mnL e t],
         by dsimp[v] at d;linarith[d.2.2,mnL e t]⟩⟩
     have f:∀ j∈univ∩Ioo (t-v) (t+v),γ j=J j:=fun j d=>by
       dsimp[v] at d
       have h5:(0:ℝ)<=j:=by linarith[d.2.1,mnR e t]
       simp[γ,h5]
     refine⟨J t,by simp[γ,hgt.le],v,R, fun j d=>by rw[f j d];exact o j (g d), fun j d=>by simp only[Function.comp_apply,f j d];exact p j (g d),
       z,fun j d=>by
         have W:=((A j (g d)).mono g).congr
           (f₁:=fun u=>((cA m (J t)∘γ) u,z u))
           (fun u hu=>by simp only[Function.comp_apply,f u hu])
           (by simp only[Function.comp_apply,f j d])
         simpa only [Function.comp_apply,f j d] using W⟩
noncomputable def z1 (q:M) (v₀:Md m):ℝ->M := Classical.choose (ya q v₀)
lemma za (q:M) (v₀:Md m):z1 q v₀ 0=q := (Classical.choose_spec (ya q v₀)).1
lemma zd (q:M) (v₀:Md m) : HasDerivAt (cA m q∘z1 q v₀) v₀ 0 := (Classical.choose_spec (ya q v₀)).2.1
lemma z4 (q:M) (v₀:Md m) : ze m (z1 q v₀) univ := (Classical.choose_spec (ya q v₀)).2.2
lemma yr {q:M} {a:Md m} {γ:ℝ->M} (b:γ 0=q) (d:HasDerivAt (cA m q∘γ) a 0) (c:ze m γ univ) : ∀ t:ℝ,γ t=z1 q a t:=by
 have e:=y0 isPreconnected_univ uniqueDiffOn_univ c
   (z4 q a) (mem_univ 0) (by rw[b,za]) (by
     rw[b,derivWithin_univ,derivWithin_univ,d.deriv,(zd q a).deriv])
 intro t;exact e (mem_univ t)
lemma yY (q:M) (a:Md m) (c t:ℝ) : z1 q (c•a) t=z1 q a (c*t):=by
 by_cases hc:c=0
 · subst hc;simp only[zero_smul,zero_mul,za]
   have b:∀ s:ℝ,(fun _:ℝ=>q) s=z1 (m:=m) q 0 s := yr rfl (hDC 0 _) (yX q univ)
   exact (b t).symm
 · have d:ze m (fun e=>z1 q a (c*e)) univ:=by
    simpa using yl (z4 q a) hc
   have f:HasDerivAt (cA m q∘fun e=>z1 q a (c*e)) (c•a) 0:=by
    have h:HasDerivAt (cA m q∘z1 q a) a (c*(0:ℝ)):=by simpa using zd q a
    have g:=h.scomp 0 ((hasDerivAt_id (0:ℝ)).const_mul c);simpa[Function.comp_def] using g
   exact (yr (by simp[za]) f d t).symm
lemma yI (q:M) (c:Md m) (s t:ℝ) : dist (z1 q c s) (z1 q c t) ≤ Real.sqrt (∑ i,∑ j,chartMetric m q (cA m q q) i j*c i*c j) * |t-s|:=by
 wlog hle:s<=t generalizing s t
 · rw[dCm,aSc];exact this t s (le_of_not_ge hle)
 rw[aOn (sub_nonneg.mpr hle)]
 rcases hle.eq_or_lt with rfl | hlt
 · simp
 set speed:=Real.sqrt (∑ i,∑ j,chartMetric m q (cA m q q) i j*c i*c j)
 have g:0<=speed:=rSn _
 have f:speed ^ 2=∑ i,∑ j,chartMetric m q (cA m q q) i j*c i*c j:=by
   refine rSq2 ?_
   rw[zE q (x:=cA m q q) c.ofLp];exact qNn _
 let a:=min 0 s;let b:=max 1 t;have u:a < b:=lEL (mnL _ _) (lLL zLt (mxL _ _));obtain⟨_,z,v,h,_⟩:=zM u.le
   (zs (z4 q c) (subset_univ (Icc a b)))
 have l:(0:ℝ)∈Icc a b:=⟨mnL _ _,le_trans zero_le_one (mxL _ _)⟩
 have y:z=speed:=by
   rw[← h 0 l];have p:=zo u l q
    ((z4 q c).1.mono (subset_univ _))
    (by rw[za];exact mCS (Md m) q)
    (zd q c).hasDerivWithinAt
   rw[show cA m q (z1 q c 0)=cA m q q by
    rw[za],← f] at p
   exact (sq_eq_sq₀ (nNn _) g).mp p
 obtain⟨_,w,_,k,o⟩:=zM hlt.le
   (zs (z4 q c) (subset_univ (Icc s t)))
 have d:(s+t)/2∈Ioo s t:=⟨by linarith,by linarith⟩
 have e:(s+t)/2∈Ioo a b := ⟨lEL (mnR _ _) d.1,lLL d.2 (mxR _ _)⟩
 have r:w=speed:=by rw[← k ((s+t)/2) ⟨d.1.le,d.2.le⟩, mfderivWithin_of_mem_nhds (iMn d.1 d.2), ← mfderivWithin_of_mem_nhds (iMn e.1 e.2), h ((s+t)/2) ⟨e.1.le,e.2.le⟩,y]
 rwa [r] at o
lemma qc (q:M) : mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (cA m q q) = cId ℝ (Md m):=by
 have b:MDifferentiableAt (𝓡 m) (𝓡 m) (cA m q).symm (cA m q q) :=
  (cMS (n:=∞) (x:=q)).mdifferentiableOn (by simp) _
   (mCT (Md m) q) |>.mdifferentiableAt
    ((cA m q).open_target.mem_nhds (mCT (Md m) q))
 have a:mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (cA m q q) = fderivWithin ℝ (writtenInExtChartAt (𝓡 m) (𝓡 m) (cA m q q) (cA m q).symm)
    (range (𝓡 m)) (cA m q q):=by
  unfold mfderiv
  exact if_pos b
 have c:writtenInExtChartAt (𝓡 m) (𝓡 m) (cA m q q) (cA m q).symm =ᶠ[𝓝 (cA m q q)] id:=by
  filter_upwards[(cA m q).open_target.mem_nhds (mCT (Md m) q)] with y d
  have f:(cA m q).symm (cA m q q)=q := (cA m q).left_inv (mCS (Md m) q)
  change cA m ((cA m q).symm (cA m q q))
    ((cA m q).symm y)=y
  rw[f];exact (cA m q).right_inv d
 have e:HasFDerivAt (writtenInExtChartAt (𝓡 m) (𝓡 m) (cA m q q) (cA m q).symm)
   (cId ℝ (Md m)) (cA m q q) :=
  (hasFDerivAt_id _).congr_of_eventuallyEq c
 rw[a,show range (𝓡 m)=univ by ext x;simp[modelWithCornersSelf_coe],fderivWithin_univ]
 exact e.fderiv
noncomputable def qp (q:M):Md m ≃ₗᵢ[ℝ] TSp (𝓡 m) q:=by
 haveI:FiniteDimensional ℝ (TSp (𝓡 m) q) := inferInstanceAs (FiniteDimensional ℝ (Md m))
 have hdim:Module.finrank ℝ (TSp (𝓡 m) q)=m := finrank_euclideanSpace_fin (𝕜:=ℝ) (n:=m);exact ((stdOrthonormalBasis ℝ (TSp (𝓡 m) q)).reindex (finCongr hdim)).repr.symm
noncomputable def z0 (q:M):Md m ≃L[ℝ] Md m := ((qp q).toLinearEquiv:Md m ≃ₗ[ℝ] Md m).toContinuousLinearEquiv
lemma zm (q:M) (v:Md m) : ∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q v) i*(z0 q v) j=‖v‖ ^ 2:=by
 have e:=zE q (x:=cA m q q) (z0 q v).ofLp;dsimp only at e;have d:mfderiv (𝓡 m) (𝓡 m) (cA m q).symm (cA m q q)
   (WithLp.toLp 2 (z0 q v).ofLp)=z0 q v:=by
  rw[qc q];rfl
 rw[e,d];have f:@norm (TSp (𝓡 m) ((cA m q).symm (cA m q q))) _
   (z0 q v)=@norm (TSp (𝓡 m) q) _ (qp q v):=by
  have c:∀ (a b:M) (_:a=b) (u:Md m),
    @norm (TSp (𝓡 m) a) _ u=@norm (TSp (𝓡 m) b) _ u:=by
   rintro a _ rfl u;rfl
  exact c _ _ ((cA m q).left_inv (mCS (Md m) q)) _
 rw[f,(qp q).norm_map v]
noncomputable def z2 (q:M) (v:Md m):M := z1 (m:=m) q (z0 q v) 1
lemma zO (q:M):z2 (m:=m) q 0=q:=by simp only[z2,map_zero];have h:=yY (m:=m) q 0 0 1;simpa[za] using h
lemma zr (q:M) (u:Md m) (t:ℝ) : z2 (m:=m) q (t•u)=z1 (m:=m) q (z0 q u) t:=by simp only[z2,map_smul];simpa using yY (m:=m) q (z0 q u) t 1
lemma y1 (q:M) (v:Md m):dist q (z2 (m:=m) q v)<=‖v‖:=by
 have h:=yI (m:=m) q (z0 q v) 0 1;rw[za (m:=m) q (z0 q v), zm,rSs (nNn v)] at h;simpa[z2] using h
lemma zQ (q:M) (u:Md m) (s t:ℝ) : dist (z2 (m:=m) q (s•u)) (z2 (m:=m) q (t•u))<=‖u‖ * |t-s|:=by rw[zr,zr];have h:=yI (m:=m) q (z0 q u) s t;rwa [zm,rSs (nNn u)] at h
lemma y2 (q:M) (u v:Md m) : ∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q u) i*(z0 q v) j=inner ℝ u v:=by
 have d:=zm q (u+v);have hu:=zm q u;have hv:=zm q v
 have b:‖u+v‖ ^ 2=‖u‖ ^ 2+2*inner ℝ u v+‖v‖ ^ 2:=by rw[norm_add_sq_real]
 have c:∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q (u+v)) i*(z0 q (u+v)) j = (∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q u) i*(z0 q u) j) + 2*(∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q u) i*(z0 q v) j) + (∑ i,∑ j,chartMetric m q (cA m q q) i j *
    (z0 q v) i*(z0 q v) j):=by
  simp only[map_add,pAa]
  have a:∀ i j, chartMetric m q (cA m q q) i j * ((z0 q u) i+(z0 q v) i) * ((z0 q u) j+(z0 q v) j) = chartMetric m q (cA m q q) i j*(z0 q u) i*(z0 q u) j + chartMetric m q (cA m q q) i j*(z0 q u) i*(z0 q v) j + chartMetric m q (cA m q q) i j*(z0 q v) i*(z0 q u) j + chartMetric m q (cA m q q) i j*(z0 q v) i*(z0 q v) j := fun i j=>by ring
  simp_rw[a,sAd];have e:∑ i,∑ j,chartMetric m q (cA m q q) i j * (z0 q v) i*(z0 q u) j = ∑ i,∑ j,chartMetric m q (cA m q q) i j *
    (z0 q u) i*(z0 q v) j:=by
   rw[sCm]
   refine sCg rfl fun i _=>sCg rfl fun j _=>?_
   rw[(zp q (cA m q q)).apply j i];ring
  linarith
 linarith
end GeodesicMetric
section GeodesicSmoothness
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
lemma yJ {γ:ℝ->M} (b:ze m γ univ) (a:ℝ) : ze m (fun t=>γ (t-a)) univ:=by
 have f:ContinuousOn (fun t=>γ (t-a)) univ := b.1.comp (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _)
 refine zt f fun t _=>?_
 obtain⟨g,k,h,j,v,l⟩:=b.2 (t-a) (mem_univ _) (γ (t-a)) (mCS _ _)
 have c:MapsTo (fun e=>e-a) (univ∩Ioo (t-g) (t+g))
   (univ∩Ioo ((t-a)-g) ((t-a)+g)):=fun e d =>
  ⟨trivial,by linarith[d.2.1],by linarith[d.2.2]⟩
 refine⟨γ (t-a),mCS _ _,g,k, fun e d=>h (e-a) (c d), fun e d=>j (e-a) (c d), fun e=>v (e-a),fun e d=>?_⟩
 have o:=(l (e-a) (c d)).scomp e
  ((hasDerivWithinAt_id e _).sub_const a) c
 simpa[Function.comp_def] using o
noncomputable def z9 (p:M) (a:ℝ) (y:Md m × Md m) (t:ℝ):M :=
 let q:=(cA m p).symm y.1;let v:=fderiv ℝ ((cA m p).symm.trans (cA m q)) y.1 y.2
 z1 (m:=m) q v (t-a)
lemma zu (p:M) (a:ℝ) (y:Md m × Md m) : ze m (z9 p a y) univ := yJ (z4 _ _) a
lemma zZ {p:M} (a:ℝ) {y:Md m × Md m} (b:y.1∈(cA m p).target) : z9 p a y a=(cA m p).symm y.1 ∧ HasDerivAt (cA m p∘z9 p a y) y.2 a:=by
 let q:=(cA m p).symm y.1;let T:=(cA m p).symm.trans (cA m q);let c:=(cA m q).symm.trans (cA m p);let v:=fderiv ℝ T y.1 y.2;have k:q∈(cA m p).source:=(cA m p).map_target b
 have K:z9 p a y a=q:=by simp[z9,q,za]
 refine⟨K,?_⟩
 have f:y.1∈T.source:=⟨b,by
   simpa[oSs,q] using mCS (Md m) q⟩
 have e:cA m q q∈c.source:=⟨mCT (Md m) q,by
   simpa[oSs, (cA m q).left_inv (mCS (Md m) q)] using k⟩
 have s:ContDiffOn ℝ ∞ T T.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=q)).comp
     ((cMS (n:=∞) (x:=p)).mono fun _ h=>h.1) (fun _ h=>h.2)
 have l:ContDiffOn ℝ ∞ c c.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=p)).comp
     ((cMS (n:=∞) (x:=q)).mono fun _ h=>h.1) (fun _ h=>h.2)
 have o:DifferentiableAt ℝ T y.1 :=
   (s.differentiableOn (by simp) _ f).differentiableAt (T.open_source.mem_nhds f)
 have d:DifferentiableAt ℝ c (cA m q q) :=
   (l.differentiableOn (by simp) _ e).differentiableAt
     (c.open_source.mem_nhds e)
 have j:fderiv ℝ c (cA m q q) v=y.2:=by
   have D:T y.1=cA m q q:=rfl
   have B:(c∘T) =ᶠ[𝓝 y.1] id:=by
     filter_upwards[T.open_source.mem_nhds f] with z N
     simp only[Function.comp_apply,id_eq,T,c,oTa]
     rw[(cA m q).left_inv (by simpa using N.2),(cA m p).right_inv N.1]
   have r:=(D ▸ d.hasFDerivAt:HasFDerivAt c (fderiv ℝ c (T y.1)) (T y.1)).comp
     y.1 o.hasFDerivAt
   have A:HasFDerivAt (c∘T) (cId ℝ (Md m)) y.1 := (hasFDerivAt_id y.1).congr_of_eventuallyEq B;have C:=r.unique A
   exact congrArg (fun L:Md m →L[ℝ] Md m=>L y.2) C
 have w:HasDerivAt (cA m q∘z9 p a y) v a:=by
   have J:HasDerivAt (cA m q∘z1 (m:=m) q v) v (a-a):=by simpa using zd (m:=m) q v
   have O:=HasDerivAt.scomp (h:=fun x:ℝ=>x-a) a J ((hasDerivAt_id' a).sub_const a)
   rw[one_smul] at O;exact O
 have g:=(by simpa[Function.comp_apply,K] using d.hasFDerivAt : HasFDerivAt c (fderiv ℝ c (cA m q q))
     ((cA m q∘z9 p a y) a)).comp_hasDerivAt a w
 rw[j] at g;refine g.congr_of_eventuallyEq ?_
 have u:z9 p a y ⁻¹' (cA m q).source∈𝓝 a := ((zu p a y).1 a (mem_univ _)).continuousAt Filter.univ_mem
     |>.preimage_mem_nhds ((cA m q).open_source.mem_nhds (K ▸ mCS _ _))
 filter_upwards[u] with t P
 simp only[Function.comp_apply,c,oTa, (cA m q).left_inv P]
lemma zn {p:M} {γ:ℝ->M} (b:ze m γ univ)
   {a:ℝ} (c:γ a∈(cA m p).source) :
   ∀ t:ℝ,z9 p a (cA m p (γ a),deriv (cA m p∘γ) a) t=γ t:=by
 have B:cA m p (γ a)∈(cA m p).target := (cA m p).map_source c;obtain⟨L,K⟩:=zZ (p:=p) a (y:=(cA m p (γ a), deriv (cA m p∘γ) a)) B
 have o:z9 p a (cA m p (γ a),deriv (cA m p∘γ) a) a=γ a:=by rw[L,(cA m p).left_inv c]
 let T:=(cA m p).symm.trans (cA m (γ a))
 have e:cA m p (γ a)∈T.source:=⟨B,by
   simpa[oSs,(cA m p).left_inv c] using
     mCS (Md m) (γ a)⟩
 have q:ContDiffOn ℝ ∞ T T.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=γ a)).comp
     ((cMS (n:=∞) (x:=p)).mono fun _ h=>h.1) (fun _ h=>h.2)
 have j:DifferentiableAt ℝ T (cA m p (γ a)) :=
   (q.differentiableOn (by simp) _ e).differentiableAt (T.open_source.mem_nhds e)
 have g:HasDerivAt (cA m p∘γ) (deriv (cA m p∘γ) a) a:=by
   obtain⟨A,C,_,_,v,D⟩:=b.2 a (mem_univ _) p c
   have z:HasDerivAt (cA m p∘γ) (v a) a := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt a
       (D a ⟨trivial,by linarith,by linarith⟩)).hasDerivAt
         (by simpa using oMn (by linarith:a-A < a) (by linarith:a < a+A))
   rwa [z.deriv]
 have f:deriv (cA m (γ a)∘z9 p a
     (cA m p (γ a),deriv (cA m p∘γ) a)) a =
     deriv (cA m (γ a)∘γ) a:=by
   have d:∀ (l:ℝ->M),ze m l univ->l a=γ a →
       HasDerivAt (cA m p∘l) (deriv (cA m p∘γ) a) a →
       HasDerivAt (cA m (γ a)∘l)
         (fderiv ℝ T (cA m p (γ a)) (deriv (cA m p∘γ) a)) a:=by
     intro l u k s
     have z:=(by simpa[Function.comp_apply,k] using j.hasFDerivAt : HasFDerivAt T (fderiv ℝ T (cA m p (γ a)))
         ((cA m p∘l) a)).comp_hasDerivAt a s
     refine z.congr_of_eventuallyEq ?_
     have r:l ⁻¹' (cA m p).source∈𝓝 a := (u.1 a (mem_univ _)).continuousAt Filter.univ_mem
         |>.preimage_mem_nhds ((cA m p).open_source.mem_nhds (k ▸ c))
     filter_upwards[r] with t J
     simp only[Function.comp_apply,T,oTa, (cA m p).left_inv J]
   rw[(d _ (zu p a _) o K).deriv, (d γ b rfl g).deriv]
 have w:=y0 isPreconnected_univ uniqueDiffOn_univ
   (zu p a _) b (mem_univ a) o (by
     rw[o,derivWithin_univ,derivWithin_univ,f])
 intro t;exact w (mem_univ t)
lemma zk {p:M} {γ:ℝ->M} (d:ze m γ univ)
  {a b:ℝ} (c:∀ t∈Icc a b,γ t∈(cA m p).source) :
  ∀ t∈Icc a b, HasDerivWithinAt (fun τ=>(cA m p (γ τ),deriv (cA m p∘γ) τ))
    (z7 p (cA m p (γ t),deriv (cA m p∘γ) t)) (Icc a b) t:=by
 intro t o;obtain⟨g,l,_,_,v,k⟩:=d.2 t (mem_univ _) p (c t o)
 have h:univ∩Ioo (t-g) (t+g)∈𝓝 t:=by simpa using oMn (by linarith:t-g < t) (by linarith:t < t+g)
 have f:∀ τ∈Ioo (t-g) (t+g),v τ=deriv (cA m p∘γ) τ:=by
  intro τ e
  have j:=((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
   (k τ ⟨trivial,e⟩)).hasDerivAt (by simpa using oMn e.1 e.2)
  exact j.deriv.symm
 have j:=(k t ⟨trivial,by linarith,by linarith⟩).hasDerivAt h
 rw[f t ⟨by linarith,by linarith⟩] at j
 refine (j.congr_of_eventuallyEq ?_).hasDerivWithinAt
 filter_upwards[oMn (by linarith:t-g < t) (by linarith:t < t+g)] with τ e
 exact Prod.ext rfl (f τ e).symm
lemma zl {p:M} {a b:ℝ} (e:a<=b) {y₀:Md m × Md m}
   (d:∀ t∈Icc a b,z9 p a y₀ t∈(cA m p).source)
   (c:y₀.1∈(cA m p).target) :
   let Φ:(Md m × Md m)->ℝ->Md m × Md m:=fun y t =>
     (cA m p (z9 p a y t),deriv (cA m p∘z9 p a y) t)
   ∃ δ₀ > 0,(∀ y∈ball y₀ δ₀,∀ t∈Icc a b,z9 p a y t∈(cA m p).source) ∧
     ∃ L:ℝ->((Md m × Md m) →L[ℝ] (Md m × Md m)), L a=cId ℝ (Md m × Md m) ∧
       (∀ t∈Icc a b,HasDerivWithinAt L ((fderiv ℝ (z7 p) (Φ y₀ t)).comp (L t)) (Icc a b) t) ∧
       (∀ t∈Icc a b,HasStrictFDerivAt (fun y=>Φ y t) (L t) y₀):=by
 intro Φ;let U:Set (Md m × Md m):=(cA m p).target ×ˢ univ;have r:IsOpen U:=(cA m p).open_target.prod isOpen_univ
 have h8:ContDiffOn ℝ 1 (z7 p) U:=(zI p).of_le (by simp)
 have v:Φ y₀ a=y₀:=by
   obtain⟨h0,hd⟩:=zZ (p:=p) a c
   exact Prod.ext (by dsimp only[Φ];rw[h0,(cA m p).right_inv c]) hd.deriv
 have A:∀ t∈Icc a b,HasDerivWithinAt (Φ y₀) (z7 p (Φ y₀ t)) (Icc a b) t := zk (zu p a y₀) d
 have u:∀ t∈Icc a b,Φ y₀ t∈U := fun t l=>⟨(cA m p).map_source (d t l),trivial⟩
 have k:ContinuousOn (Φ y₀) (Icc a b) := fun t l=>(A t l).continuousWithinAt
 have k3:IsCompact (Φ y₀ '' Icc a b):=isCompact_Icc.image_of_continuousOn k
 have b6:Φ y₀ '' Icc a b⊆U:=by rintro _ ⟨t,l,rfl⟩;exact u t l
 obtain⟨ρ,D,k6⟩:=k3.exists_thickening_subset_open r b6;let j:ℝ:=ρ/2;have b8:0 < j:=hPs D;let N:Set (Md m × Md m):=cthickening j (Φ y₀ '' Icc a b);have T:N⊆U := (cthickening_subset_thickening' D (half_lt_self D) _).trans k6;have k1:IsCompact N:=k3.cthickening
 have a5:∀ z∈U,DifferentiableAt ℝ (z7 p) z:=fun z hz =>
   (h8.differentiableOn one_ne_zero z hz).differentiableAt (r.mem_nhds hz)
 have P:ContinuousOn (fderiv ℝ (z7 p)) U := (h8.continuousOn_fderivWithin r.uniqueDiffOn lRf).congr
     fun z hz=>(fderivWithin_of_isOpen r hz).symm
 obtain⟨hm,he⟩:=k1.exists_bound_of_continuousOn (P.mono T);let K:ℝ:=max hm 1;have b7:0 < K:=lLL zLt (mxR _ _)
 have hf:∀ z∈N,‖fderiv ℝ (z7 p) z‖<=K:=fun z hz=>(he z hz).trans (mxL _ _)
 have a4:IsCompact (Prod.fst '' N):=k1.image continuous_fst
 have h3:Prod.fst '' N⊆(cA m p).target:=by rintro _ ⟨z,hz,rfl⟩;exact (T hz).1
 have b5:IsCompact ((cA m p).symm '' (Prod.fst '' N)) := a4.image_of_continuousOn ((cA m p).continuousOn_symm.mono h3)
 have b4:(cA m p).symm '' (Prod.fst '' N)⊆(cA m p).source:=by rintro _ ⟨x,hx,rfl⟩;exact (cA m p).map_target (h3 hx)
 obtain⟨a7,a2,h9⟩:=Metric.isOpen_iff.mp r y₀ (v ▸ u a (left_mem_Icc.mpr e));let G:ℝ:=Real.exp (K*(b-a));have k4:0 < G:=ePs _;let δ₀:ℝ:=min a7 (j/(4*G))
 have w:0 < δ₀:=ltM a2 (by positivity)
 have h5:∀ y∈ball y₀ δ₀,∀ t∈Icc a b,z9 p a y t∈(cA m p).source:=by
   intro y hy;have J:y∈U:=h9 (lLL (mem_ball.mp hy) (mnL _ _))
   have k8:‖y-y₀‖ < j/(4*G):=by rw[← dEn];exact lLL (mem_ball.mp hy) (mnR _ _)
   have h4:Φ y a=y:=by
     obtain⟨h0,hd⟩:=zZ (p:=p) a J.1
     exact Prod.ext (by dsimp only[Φ];rw[h0,(cA m p).right_inv J.1]) hd.deriv
   by_contra hnot
   push Not at hnot
   let S:Set ℝ:={t∈Icc a b | z9 p a y t ∉ (cA m p).source ∨
     j/2<=‖Φ y t-Φ y₀ t‖}
   have Q:S.Nonempty:=by obtain⟨t,l,h7⟩:=hnot;exact⟨t,l,Or.inl h7⟩
   have R:BddBelow S:=⟨a,fun _ l=>l.1.1⟩
   let g:ℝ:=sInf S
   have h:g∈Icc a b:=⟨le_csInf Q fun _ l=>l.1.1, csInf_le R Q.some_mem |>.trans Q.some_mem.1.2⟩
   have q:∀ t∈Ico a g,
       z9 p a y t∈(cA m p).source/\‖Φ y t-Φ y₀ t‖ < j/2:=by
     intro t l
     by_contra hbad
     rw[not_and_or,not_lt] at hbad;have hj:t∈S:=⟨⟨l.1,l.2.le.trans h.2⟩,hbad⟩;exact not_lt.mpr (csInf_le R hj) l.2
   have O:z9 p a y g∈(cA m p).source:=by
     rcases h.1.eq_or_lt with heq | ht₁_gt
     · rw[← heq,(zZ (p:=p) a J.1).1];exact (cA m p).map_target J.1
     · have b3:∀ t∈Ico a g,
           z9 p a y t∈(cA m p).symm '' (Prod.fst '' N):=by
         intro t l;have hg:=q t l;have b0:Φ y t∈N:=mem_cthickening_of_dist_le (Φ y t) (Φ y₀ t) j _
           (mem_image_of_mem _ ⟨l.1,l.2.le.trans h.2⟩)
           (by rw[dEn];linarith[hg.2])
         exact⟨(Φ y t).1,⟨Φ y t,b0,rfl⟩,(cA m p).left_inv hg.1⟩
       have W:Tendsto (z9 p a y) (𝓝[<] g) (𝓝 (z9 p a y g)) := ((zu p a y).1 g (mem_univ _)).continuousAt Filter.univ_mem
           |>.tendsto.mono_left nLn
       have hc:∀ᶠ t in 𝓝[<] g,
           z9 p a y t∈(cA m p).symm '' (Prod.fst '' N):=by
         filter_upwards[Ioo_mem_nhdsLT ht₁_gt] with t l
         exact b3 t ⟨l.1.le,l.2⟩
       exact b4 (b5.isClosed.mem_of_tendsto W hc)
   have k5:∀ t∈Icc a g,z9 p a y t∈(cA m p).source:=fun t l=>by
     rcases l.2.eq_or_lt with rfl | hlt
     · exact O
     · exact (q t ⟨l.1,hlt⟩).1
   have k0:∀ t∈Icc a g,HasDerivWithinAt (Φ y) (z7 p (Φ y t)) (Icc a g) t := zk (zu p a y) k5;have a3:=nGr
     (f:=fun t=>Φ y t-Φ y₀ t)
     (f':=fun t=>z7 p (Φ y t)-z7 p (Φ y₀ t))
     (δ:=‖y-y₀‖) (K:=K) (ε:=0) (a:=a) (b:=g)
     ((show ContinuousOn (Φ y) (Icc a g) from fun t l=>(k0 t l).continuousWithinAt).sub
       (k.mono (Icc_subset_Icc_right h.2)))
     (fun t l=>((k0 t ⟨l.1,l.2.le⟩).sub ((A t ⟨l.1,l.2.le.trans h.2⟩).mono
       (Icc_subset_Icc_right h.2))).mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio g,iIm l.2,fun s hs=>⟨l.1.trans hs.2,(mem_Iio.mp hs.1).le⟩⟩))
     (by rw[h4,v])
     (fun t l=>by
       have h2:closedBall (Φ y₀ t) (j/2)⊆N:=fun z hz =>
         mem_cthickening_of_dist_le z (Φ y₀ t) j _
           (mem_image_of_mem _ ⟨l.1,l.2.le.trans h.2⟩)
           ((mem_closedBall.mp hz).trans (by linarith))
       simpa using (convex_closedBall (Φ y₀ t) (j/2)).norm_image_sub_le_of_norm_fderiv_le
         (fun z hz=>a5 z (T (h2 hz)))
         (fun z hz=>hf z (h2 hz))
         (mem_closedBall_self (by positivity))
         (mem_closedBall.mpr (by rw[dEn];exact (q t l).2.le)))
     g (right_mem_Icc.mpr h.1)
   rw[gronwallBound_ε0] at a3
   have b1:‖Φ y g-Φ y₀ g‖ < j/4:=by
     calc ‖Φ y g-Φ y₀ g‖
         ≤ ‖y-y₀‖*Real.exp (K*(g-a)):=a3
       _<=‖y-y₀‖*G:=mlL (Real.exp_le_exp.mpr
           (mlL (sub_le_sub_right h.2 a) b7.le)) (nNn _)
       _ < (j/(4*G))*G:=mLtR k8 k4
       _=j/4:=by field_simp [k4.ne']
   obtain⟨o,a9,h6,_,hh,k9⟩ := (zu p a y).2 g (mem_univ _) p O
   have B:ContinuousAt (Φ y) g:=by
     have h1:=(k9 g ⟨trivial,by linarith,by linarith⟩).hasDerivAt
       (by simpa using oMn (by linarith:g-o < g) (by linarith:g < g+o))
     have hn:Φ y =ᶠ[𝓝 g] fun τ=>((cA m p∘z9 p a y) τ,hh τ):=by
       filter_upwards[oMn (by linarith:g-o < g) (by linarith:g < g+o)] with τ b9
       have hk:=((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
         (k9 τ ⟨trivial,b9⟩)).hasDerivAt (by simpa using oMn b9.1 b9.2)
       exact Prod.ext rfl hk.deriv
     exact h1.continuousAt.congr hn.symm
   have V:(fun t=>‖Φ y t-Φ y₀ t‖) ⁻¹' Iio (j/2)∈𝓝[Icc a b] g := ((B.continuousWithinAt.sub (k g h)).norm).preimage_mem_nhdsWithin
       (iIm (by change ‖Φ y g-Φ y₀ g‖ < j/2;linarith))
   rw[Metric.mem_nhdsWithin_iff] at V;obtain⟨C,a8,a1⟩:=V;let ε:=min o C;have ho:0 < ε:=ltM a9 a8
   have hb:∀ t∈S,g+ε/2<=t:=by
     intro t l
     by_contra hlt
     push Not at hlt
     have ha:g<=t:=csInf_le R l;have b2:t∈Ioo (g-o) (g+o) :=
       ⟨by linarith[mnL o C],by linarith[mnL o C]⟩
     have a0:t∈ball g C:=by rw[mem_ball,rDe,aOn (sub_nonneg.mpr ha)];linarith[mnR o C]
     rcases l.2 with h7 | hbig
     · exact h7 (h6 t ⟨trivial,b2⟩)
     · exact not_lt.mpr hbig (mem_Iio.mp (a1 ⟨a0,l.1⟩))
   have hp:g+ε/2<=g:=le_csInf Q hb;linarith
 have a6:ContinuousOn (fun t=>fderiv ℝ (z7 p) (Φ y₀ t)) (Icc a b) := P.comp k (fun t l=>u t l)
 obtain⟨L,hl,k2⟩:=yM e (fun t=>fderiv ℝ (z7 p) (Φ y₀ t)) a6
 have k7:∃ δ > 0,∀ y∈ball y₀ δ,Φ y a=y/\(∀ t∈Icc a b,Φ y t∈U) ∧
     ∀ t∈Icc a b,HasDerivWithinAt (Φ y) (z7 p (Φ y t)) (Icc a b) t:=by
   refine⟨δ₀,w,fun y hy=>?_⟩
   have J:y∈U:=h9 (lLL (mem_ball.mp hy) (mnL _ _))
   refine⟨?_,fun t l=>⟨(cA m p).map_source (h5 y hy t l),trivial⟩, zk (zu p a y) (h5 y hy)⟩
   obtain⟨h0,hd⟩:=zZ (p:=p) a J.1
   exact Prod.ext (by dsimp only[Φ];rw[h0,(cA m p).right_inv J.1]) hd.deriv
 exact⟨δ₀,w,h5,L,hl,k2, q5 r h8 e k7 hl k2⟩
noncomputable def zq (p₁ p₂:M) (y:Md m × Md m):Md m × Md m :=
 let T:=(cA m p₁).symm.trans (cA m p₂)
 (T y.1,fderiv ℝ T y.1 y.2)
lemma y3 (b a:M) :
  let T:=(cA m b).symm.trans (cA m a)
  ContDiffOn ℝ ∞ (zq b a) (T.source ×ˢ univ):=by
 intro T
 have c:ContDiffOn ℝ ∞ T T.source:=by
  rw[← cMD];exact (cMC (n:=∞) (x:=a)).comp
   ((cMS (n:=∞) (x:=b)).mono fun _ h=>h.1) (fun _ h=>h.2)
 have e:ContDiffOn ℝ ∞ (fun y:Md m × Md m=>T y.1) (T.source ×ˢ univ) := c.comp contDiffOn_fst (fun _ f=>f.1)
 have g:ContDiffOn ℝ ∞ (fun x=>fderiv ℝ T x) T.source :=
  (c.fderivWithin T.open_source.uniqueDiffOn (by simp)).congr
   fun x j=>(fderivWithin_of_isOpen T.open_source j).symm
 have d:ContDiffOn ℝ ∞ (fun y:Md m × Md m=>fderiv ℝ T y.1 y.2) (T.source ×ˢ univ) := (g.comp contDiffOn_fst (fun _ f=>f.1)).clm_apply contDiffOn_snd
 exact e.prodMk d
lemma zF {a b:M} {γ:ℝ->M} (c:ze m γ univ)
  {t:ℝ} (d:γ t∈(cA m a).source) (e:γ t∈(cA m b).source) :
  (cA m b (γ t),deriv (cA m b∘γ) t) =
   zq a b (cA m a (γ t),deriv (cA m a∘γ) t):=by
 let T:=(cA m a).symm.trans (cA m b)
 have f:cA m a (γ t)∈T.source:=⟨(cA m a).map_source d,by
  simpa[oSs,(cA m a).left_inv d] using e⟩
 have k:ContDiffOn ℝ ∞ T T.source:=by
  rw[← cMD];exact (cMC (n:=∞) (x:=b)).comp
   ((cMS (n:=∞) (x:=a)).mono fun _ h=>h.1) (fun _ h=>h.2)
 have g:DifferentiableAt ℝ T (cA m a (γ t)) :=
  (k.differentiableOn (by simp) _ f).differentiableAt (T.open_source.mem_nhds f)
 have q:HasDerivAt (cA m a∘γ) (deriv (cA m a∘γ) t) t:=by
  obtain⟨r,s,_,_,v,u⟩:=c.2 t (mem_univ _) a d
  have l:HasDerivAt (cA m a∘γ) (v t) t := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t
    (u t ⟨trivial,by linarith,by linarith⟩)).hasDerivAt
     (by simpa using oMn (by linarith:t-r < t) (by linarith:t < t+r))
  rwa [l.deriv]
 have j:HasDerivAt (cA m b∘γ)
   (fderiv ℝ T (cA m a (γ t)) (deriv (cA m a∘γ) t)) t:=by
  have l:=g.hasFDerivAt.comp_hasDerivAt t q;refine l.congr_of_eventuallyEq ?_
  have o:γ ⁻¹' (cA m a).source∈𝓝 t := (c.1 t (mem_univ _)).continuousAt Filter.univ_mem
    |>.preimage_mem_nhds ((cA m a).open_source.mem_nhds d)
  filter_upwards[o] with τ p
  simp only[Function.comp_apply,T,oTa, (cA m a).left_inv p]
 refine Prod.ext ?_ j.deriv
 simp only[zq,T,oTa, (cA m a).left_inv d]
lemma z8 (q:M) (c:Md m) {T:ℝ} (d:0<=T) : ∀ t∈Icc 0 T,∀ p:M,z1 (m:=m) q c t∈(cA m p).source → ∃ L:Md m →L[ℝ] Md m × Md m, (∀ᶠ v in 𝓝 c,z1 (m:=m) q v t∈(cA m p).source) ∧ HasStrictFDerivAt (fun v=>(cA m p (z1 (m:=m) q v t), deriv (cA m p∘z1 (m:=m) q v) t)) L c:=by
 let f:=z1 (m:=m) q c;let Good (t:ℝ):Prop := ∃ p:M,f t∈(cA m p).source ∧
     ∃ L:Md m →L[ℝ] Md m × Md m, (∀ᶠ v in 𝓝 c,z1 (m:=m) q v t∈(cA m p).source) ∧
       HasStrictFDerivAt (fun v=>(cA m p (z1 (m:=m) q v t), deriv (cA m p∘z1 (m:=m) q v) t)) L c
 have r:∀ t:ℝ,Good t->∀ Q:M,f t∈(cA m Q).source →
     ∃ L':Md m →L[ℝ] Md m × Md m, (∀ᶠ v in 𝓝 c,z1 (m:=m) q v t∈(cA m Q).source) ∧
       HasStrictFDerivAt (fun v=>(cA m Q (z1 (m:=m) q v t),
         deriv (cA m Q∘z1 (m:=m) q v) t)) L' c:=by
   intro t ⟨p,hp,L,hev_p,hd_p⟩ Q a5
   let Tr:=(cA m p).symm.trans (cA m Q);let j:=(cA m p (f t),deriv (cA m p∘f) t);have o:j∈Tr.source ×ˢ (univ:Set (Md m)) :=
     ⟨⟨(cA m p).map_source hp,by
       simpa[j,oSs,(cA m p).left_inv hp] using a5⟩,trivial⟩
   have h9:ContDiffAt ℝ 1 (zq p Q) j := ((y3 p Q).contDiffAt
       ((Tr.open_source.prod isOpen_univ).mem_nhds o)).of_le (by simp)
   have h8:HasStrictFDerivAt (zq p Q) (fderiv ℝ (zq p Q) j) j := h9.hasStrictFDerivAt one_ne_zero;have h5:∀ᶠ v in 𝓝 c,(cA m p (z1 (m:=m) q v t), deriv (cA m p∘z1 (m:=m) q v) t)∈Tr.source ×ˢ (univ:Set (Md m)) := hd_p.continuousAt.preimage_mem_nhds ((Tr.open_source.prod isOpen_univ).mem_nhds o)
   have K:∀ᶠ v in 𝓝 c,z1 (m:=m) q v t∈(cA m Q).source:=by
     filter_upwards[hev_p,h5] with v k5 k4
     have h2:=k4.1.2;simpa[Tr,oSs,(cA m p).left_inv k5] using h2
   refine⟨(fderiv ℝ (zq p Q) j).comp L,K,?_⟩
   have D:=h8.comp c hd_p;refine D.congr_of_eventuallyEq ?_
   filter_upwards[hev_p,K] with v k5 k4
   exact (zF (z4 q v) k5 k4).symm
 have U:∀ a b:ℝ,a<=b->∀ p:M,(∀ l∈Icc a b,f l∈(cA m p).source) →
     Good a->∀ l∈Icc a b,Good l:=by
   intro a b h6 p z ha;obtain⟨La,h1,k1⟩:=r a ha p (z a (left_mem_Icc.mpr h6));let j:=(cA m p (f a),deriv (cA m p∘f) a);have A:j.1∈(cA m p).target := (cA m p).map_source (z a (left_mem_Icc.mpr h6))
   have C:∀ l∈Icc a b,z9 p a j l∈(cA m p).source:=fun l k=>by
     rw[zn (z4 q c) (z a (left_mem_Icc.mpr h6)) l];exact z l k
   obtain⟨k2,h4,k6,k0,_,_,h3⟩ := zl h6 C A
   have O:∀ᶠ v in 𝓝 c,(cA m p (z1 (m:=m) q v a), deriv (cA m p∘z1 (m:=m) q v) a)∈ball j k2 := k1.continuousAt.preimage_mem_nhds (ball_mem_nhds j h4);intro l k;refine⟨p,z l k,(k0 l).comp La,?_,?_⟩
   · filter_upwards[h1,O] with v k3 a4
     rw[← zn (z4 q v) k3 l];exact k6 _ a4 l k
   · have D:=(h3 l k).comp c k1;refine D.congr_of_eventuallyEq ?_
     filter_upwards[h1] with v k3
     have a7:z9 p a (cA m p (z1 (m:=m) q v a), deriv (cA m p∘z1 (m:=m) q v) a)=z1 (m:=m) q v := funext (zn (z4 q v) k3);simp only[Function.comp_apply,a7]
 have N:Good 0:=by
   refine⟨q,by dsimp[f];rw[za];exact mCS _ _, ContinuousLinearMap.inr ℝ (Md m) (Md m), Filter.Eventually.of_forall (fun v=>by rw[za];exact mCS _ _),?_⟩
   have a2:(fun v:Md m=>(cA m q (z1 (m:=m) q v 0), deriv (cA m q∘z1 (m:=m) q v) 0)) =
       fun v=>(cA m q q,v):=by
     ext v
     · simp[za]
     · simp[(zd q v).deriv]
   rw[a2];exact (hasStrictFDerivAt_const (cA m q q) c).prodMk (hasStrictFDerivAt_id c)
 have P:∀ t∈Icc 0 T,Good t:=by
   let S:Set ℝ:={t∈Icc 0 T | ∀ s∈Icc 0 t,Good s}
   have a0:(0:ℝ)∈S:=⟨⟨lRf,d⟩,fun s hs=>by
     rw[lAn hs.2 hs.1];exact N⟩
   have x:BddAbove S:=⟨T,fun _ ht=>ht.1.2⟩
   let e:ℝ:=sSup S
   have g:e∈Icc 0 T:=⟨le_csSup x a0,csSup_le ⟨0,a0⟩ fun _ ht=>ht.1.2⟩
   have w:ContinuousAt f e := ((z4 q c).1 e (mem_univ _)).continuousAt Filter.univ_mem;have u:f ⁻¹' (cA m (f e)).source∈𝓝 e := w.preimage_mem_nhds
       ((cA m (f e)).open_source.mem_nhds (mCS _ _))
   rw[mNi] at u;obtain⟨δ,a1,R⟩:=u
   have y:∀ l∈Icc (e-δ/2) (e+δ/2), f l∈(cA m (f e)).source:=fun l k =>
     R (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[k.1,k.2])
   have h:∀ s∈Icc 0 e,Good s:=by
     rcases g.1.eq_or_lt with h0 | hpos
     · intro s hs;rw[lAn (hs.2.trans_eq h0.symm) hs.1];exact N
     · obtain⟨a,h7,k9⟩:=exists_lt_of_lt_csSup ⟨0,a0⟩ (show max 0 (e-δ/2) < e by
         exact max_lt hpos (by linarith))
       have k8:a<=e:=le_csSup x h7;intro s hs
       by_cases hsa:s<=a
       · exact h7.2 s ⟨hs.1,hsa⟩
       · have W:∀ l∈Icc a e,f l∈(cA m (f e)).source :=
           fun l k=>y l ⟨by linarith[mxR (0:ℝ) (e-δ/2),k9,k.1],
             by linarith[k.2]⟩
         exact U a e k8 (f e) W (h7.2 a ⟨h7.1.1,lRf⟩) s ⟨le_of_not_ge hsa,hs.2⟩
   have B:e=T:=by
     by_contra hne
     have a6:e < T:=lt_of_le_of_ne g.2 hne;let b:=min T (e+δ/2)
     have J:e < b:=ltM a6 (by linarith)
     have k7:b<=T:=mnL _ _;have V:∀ l∈Icc e b,f l∈(cA m (f e)).source :=
       fun l k=>y l ⟨by linarith[k.1],k.2.trans (mnR _ _)⟩
     have a3:b∈S:=⟨⟨g.1.trans J.le,k7⟩,fun s hs=>by
       by_cases hst:s<=e
       · exact h s ⟨hs.1,hst⟩
       · exact U e b J.le (f e) V (h e ⟨g.1,lRf⟩)
           s ⟨le_of_not_ge hst,hs.2⟩⟩
     exact not_lt.mpr (le_csSup x a3) J
   intro t ht;exact h t ⟨ht.1,ht.2.trans_eq B.symm⟩
 intro t ht p hp;exact r t (P t ht) p hp
lemma zh (q:M) (a:Md m) {p:M} (b:z2 (m:=m) q a∈(cA m p).source) : ∃ L:Md m →L[ℝ] Md m, (∀ᶠ v in 𝓝 a,z2 (m:=m) q v∈(cA m p).source) ∧ HasStrictFDerivAt (cA m p∘z2 (m:=m) q) L a:=by
 obtain⟨c,f,g⟩:=z8 q (z0 q a)
  zero_le_one 1 ⟨zero_le_one,lRf⟩ p b
 have e:∀ᶠ v in 𝓝 a,z2 (m:=m) q v∈(cA m p).source := (z0 q).continuous.continuousAt.preimage_mem_nhds f
 have d:=((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp
  (z0 q a) g).comp a (z0 q).toContinuousLinearMap.hasStrictFDerivAt
 exact⟨((cFs ℝ (Md m) (Md m)).comp c).comp
  (z0 q).toContinuousLinearMap,e,d⟩
lemma zj (q:M):Continuous (z2 (m:=m) q):=by
 rw[continuous_iff_continuousAt];intro a;let p:=z2 (m:=m) q a;obtain⟨L,b,f⟩:=zh q a (p:=p) (mCS _ _);have c:ContinuousAt (cA m p).symm ((cA m p∘z2 (m:=m) q) a) := (cA m p).continuousAt_symm (mCT (Md m) p);have d:ContinuousAt ((cA m p).symm∘(cA m p∘z2 (m:=m) q)) a := c.comp f.continuousAt;refine d.congr ?_
 filter_upwards[b] with v e
 exact (cA m p).left_inv e
lemma yc (q:M) : HasStrictFDerivAt (cA m q∘z2 (m:=m) q) (z0 q).toContinuousLinearMap 0:=by
 let d:=cA m q q
 have k:∀ t:ℝ,z9 (m:=m) q 0 (d,0) t=q:=by
   intro t
   have A:=zn (m:=m) (p:=q) (γ:=fun _=>q) (yX q univ)
     (a:=0) (mCS _ _) t
   rw[show cA m q∘(fun _:ℝ=>q)=fun _=>d from rfl,deriv_const] at A
   exact A
 have o:∀ t∈Icc (0:ℝ) 1,z9 (m:=m) q 0 (d,0) t∈(cA m q).source := fun t _=>by rw[k t];exact mCS _ _
 obtain⟨k1,k0,_,L,k6,T,D⟩ := zl (p:=q) (a:=0) (b:=1) zero_le_one o (mCT _ _)
 have h7:fderiv ℝ (z7 q) (d,0) =
     (cSn ℝ (Md m) (Md m)).prod (0:(Md m × Md m) →L[ℝ] Md m):=by
   have S:HasFDerivAt (fun y:Md m × Md m=>(z7 q y).1)
       (cSn ℝ (Md m) (Md m)) (d,0) :=
     (cSn ℝ (Md m) (Md m)).hasFDerivAt
   have R:HasFDerivAt (fun y:Md m × Md m=>(z7 q y).2)
       (0:(Md m × Md m) →L[ℝ] Md m) (d,0):=by
     have k4:ContDiffAt ℝ 1 (fun y:Md m × Md m=>(z7 q y).2) (d,0) := (((zI q).snd).contDiffAt
         (((cA m q).open_target.prod isOpen_univ).mem_nhds
           ⟨mCT _ _,trivial⟩)).of_le (by simp)
     have B:=k4.differentiableAt one_ne_zero
     have h3:fderiv ℝ (fun y:Md m × Md m=>(z7 q y).2) (d,0)=0:=by
       refine ContinuousLinearMap.ext fun ⟨ξ,η⟩=>?_
       have r:HasDerivAt (fun t:ℝ=>(z7 q (d+t•ξ,t•η)).2)
           (fderiv ℝ (fun y:Md m × Md m=>(z7 q y).2) (d,0) (ξ,η)) 0:=by
         have h1:HasDerivAt (fun t:ℝ=>(d+t•ξ,t•η)) (ξ,η) 0:=by
           have ha:HasDerivAt (fun t:ℝ=>d+t•ξ) ξ 0:=by simpa using (hDC (0:ℝ) d).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const ξ)
           have hb:HasDerivAt (fun t:ℝ=>t•η) η 0:=by simpa using (hasDerivAt_id' (0:ℝ)).smul_const η
           exact ha.prodMk hb
         let F2:Md m × Md m->Md m:=fun y=>(z7 q y).2
         have k3:HasFDerivAt F2 (fderiv ℝ F2 (d,0)) ((fun t:ℝ=>(d+t•ξ,t•η)) 0):=by simpa[F2] using B.hasFDerivAt
         have h:HasDerivAt (F2∘fun t:ℝ=>(d+t•ξ,t•η))
             ((fderiv ℝ F2 (d,0)) (ξ,η)) 0:=k3.comp_hasDerivAt (0:ℝ) h1
         exact h
       have W:∀ t:ℝ,(z7 q (d+t•ξ,t•η)).2 =
           (t*t)•(z7 q (d+t•ξ,η)).2:=by
         intro t;ext a;simp only[z7,pSa,PiLp.toLp_apply,sEm,mul_neg,mSm]
         congr 1;refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
       have J:ContinuousAt (fun t:ℝ=>(z7 q (d+t•ξ,η)).2) 0:=by
         have h8:ContDiffAt ℝ 1 (fun y:Md m × Md m=>(z7 q y).2) (d,η) := (((zI q).snd).contDiffAt
             (((cA m q).open_target.prod isOpen_univ).mem_nhds
               ⟨mCT _ _,trivial⟩)).of_le (by simp)
         have P:ContinuousAt (fun t:ℝ=>(d+t•ξ,η)) 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.prodMk cAC
         have k5:ContinuousAt (fun y:Md m × Md m=>(z7 q y).2)
             ((fun t:ℝ=>(d+t•ξ,η)) 0):=by simpa using h8.continuousAt
         exact ContinuousAt.comp (g:=fun y:Md m × Md m=>(z7 q y).2) k5 P
       have C:HasDerivAt (fun t:ℝ=>(t*t)•(z7 q (d+t•ξ,η)).2) 0 0:=by
         rw[hasDerivAt_iff_isLittleO_nhds_zero];simp only[zero_add,zero_mul,zero_smul,sub_zero,smul_zero];have h9:=J.norm.eventually (iIm (lt_add_one ‖(z7 q (d+(0:ℝ)•ξ,η)).2‖));rw[Asymptotics.isLittleO_iff];intro c hc
         filter_upwards[h9,Metric.ball_mem_nhds (0:ℝ)
           (dPs hc (add_pos_of_nonneg_of_pos (nNn (z7 q (d+(0:ℝ)•ξ,η)).2) zLt))] with t ht1 ht2
         rw[nSm,rNa,abs_mul,mul_assoc]
         have V:|t| < c/(‖(z7 q (d+(0:ℝ)•ξ,η)).2‖+1):=by simpa[rDe] using ht2
         have l:|t| * ‖(z7 q (d+t•ξ,η)).2‖<=c:=by
           have h1:|t| * ‖(z7 q (d+t•ξ,η)).2‖ ≤
               |t| * (‖(z7 q (d+(0:ℝ)•ξ,η)).2‖+1) :=
             mlL (le_of_lt ht1) (abs_nonneg t)
           have h2:|t| * (‖(z7 q (d+(0:ℝ)•ξ,η)).2‖+1)<=c:=by rw[← le_div_iff₀ (add_pos_of_nonneg_of_pos (nNn _) zLt)];exact V.le
           exact h1.trans h2
         calc |t| * (|t| * ‖(z7 q (d+t•ξ,η)).2‖)
             ≤ |t| * c:=mlL l (abs_nonneg t)
           _=c*‖t‖:=by rw[rNa,mul_comm]
       rw[show (fun t:ℝ=>(z7 q (d+t•ξ,t•η)).2) = fun t:ℝ=>(t*t)•(z7 q (d+t•ξ,η)).2 from funext W] at r
       exact r.unique C
     rw[← h3];exact B.hasFDerivAt
   exact (S.prodMk R).fderiv
 have N:∀ w:Md m,L 1 (0,w)=(w,w):=by
   intro w
   let g:ℝ->Md m × Md m:=fun t=>L t (0,w)-(t•w,w)
   have h4:∀ t∈Icc (0:ℝ) 1, (cA m q (z9 (m:=m) q 0 (d,0) t),
         deriv (cA m q∘z9 (m:=m) q 0 (d,0)) t)=(d,0):=by
     intro t _
     refine Prod.ext (by simp[k t,d]) ?_
     have h6:cA m q∘z9 (m:=m) q 0 (d,0)=fun _=>d := funext fun τ=>by simp[k τ,d]
     rw[h6,deriv_const]
   have e:∀ t∈Icc (0:ℝ) 1,
       HasDerivWithinAt g ((fderiv ℝ (z7 q) (d,0)) (g t)) (Icc 0 1) t:=by
     intro t O;have h1:=(ContinuousLinearMap.apply ℝ (Md m × Md m) (0,w)).hasFDerivAt.comp_hasDerivWithinAt t
       (T t O)
     dsimp only at h1;rw[h4 t O] at h1
     have h2:HasDerivWithinAt (fun τ:ℝ=>(τ•w,w)) (w,0) (Icc 0 1) t:=by
       have k7:HasDerivWithinAt (fun τ:ℝ=>τ•w) w (Icc 0 1) t:=by simpa using (hasDerivWithinAt_id t (Icc 0 1)).smul_const w
       exact k7.prodMk (hasDerivWithinAt_const t (Icc 0 1) w)
     have U:=h1.sub h2;have h5:((ContinuousLinearMap.apply ℝ (Md m × Md m)) (0,w))
         (fderiv ℝ (z7 q) (d,0) ∘SL L t)-(w,0) =
         (fderiv ℝ (z7 q) (d,0)) (g t):=by
       simp[g,h7]
     rw[h5] at U;exact U
   have z:=nGr
     (f:=g) (f':=fun t=>(fderiv ℝ (z7 q) (d,0)) (g t))
     (δ:=0) (K:=‖fderiv ℝ (z7 q) (d,0)‖) (ε:=0) (a:=0) (b:=1)
     (fun t O=>(e t O).continuousWithinAt)
     (fun t O=>(e t ⟨O.1,O.2.le⟩).mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Iio 1,iIm O.2,fun s hs=>⟨O.1.trans hs.2,(mem_Iio.mp hs.1).le⟩⟩))
     (by simp[g,k6])
     (fun t _=>by simpa using (fderiv ℝ (z7 q) (d,0)).le_opNorm (g t))
     1 ⟨zero_le_one,lRf⟩
   rw[gronwallBound_ε0_δ0] at z;have k2:g 1=0:=norm_le_zero_iff.mp z;simpa[g] using sub_eq_zero.mp k2
 have h0:HasStrictFDerivAt (fun v:Md m=>(d,z0 q v))
     ((0:Md m →L[ℝ] Md m).prod (z0 q).toContinuousLinearMap) 0 :=
   (hasStrictFDerivAt_const d (0:Md m)).prodMk
     ((z0 q).toContinuousLinearMap.hasStrictFDerivAt (x:=(0:Md m)))
 have Q:HasStrictFDerivAt
     (fun y=>(cA m q (z9 (m:=m) q 0 y 1), deriv (cA m q∘z9 (m:=m) q 0 y) 1))
     (L 1) ((fun v:Md m=>(d,z0 q v)) 0):=by
   simpa using D 1 ⟨zero_le_one,lRf⟩
 have h:=((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp
   _ Q).comp 0 h0
 have u:((cFs ℝ (Md m) (Md m)).comp (L 1)).comp
     ((0:Md m →L[ℝ] Md m).prod (z0 q).toContinuousLinearMap) =
     (z0 q).toContinuousLinearMap:=by
   ext w;simp[N]
 rw[u] at h
 refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v=>?_)
 have A:=zn (p:=q) (γ:=z1 (m:=m) q (z0 q v))
   (z4 q _) (a:=0) (by rw[za];exact mCS _ _) 1
 simp only[Function.comp_apply,z2];have hy:(cA m q (z1 (m:=m) q (z0 q v) 0), deriv (cA m q∘z1 (m:=m) q (z0 q v)) 0) =
     (d,z0 q v):=by
   exact Prod.ext (by simp[za,d]) (zd q _).deriv
 rw[hy] at A;rw[A];rfl
end GeodesicSmoothness
section JacobiAndGauss
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
lemma zL (q:M) (c w:Md m) {a b:ℝ} (f:0<=a) (e:a<=b)
  {p:M} (d:∀ t∈Icc a b,z1 (m:=m) q c t∈(cA m p).source) :
  let x:ℝ->Md m:=cA m p∘z1 (m:=m) q c
  let v:ℝ->Md m:=fun t=>deriv (cA m p∘z1 (m:=m) q c) t
  let ξ:ℝ->Md m:=fun t=>fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u t)) c w
  let η:ℝ->Md m:=fun t=>fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) t) c w
  ∀ t∈Icc a b,
    HasDerivWithinAt (fun τ=>(ξ τ,η τ)) (fderiv ℝ (z7 p) (x t,v t) (ξ t,η t)) (Icc a b) t:=by
 intro x v ξ η;obtain⟨D,A,L⟩:=z8 q c (f.trans e)
  a ⟨f,e⟩ p (d a (left_mem_Icc.mpr e))
 let h:=(x a,v a);have k:h.1∈(cA m p).target := (cA m p).map_source (d a (left_mem_Icc.mpr e))
 have l:∀ t∈Icc a b,z9 (m:=m) p a h t∈(cA m p).source:=fun t z=>by
  dsimp only[h,x,v,Function.comp_apply];rw[zn (z4 q c) (d a (left_mem_Icc.mpr e)) t];exact d t z
 obtain⟨P,O,_,g,_,y,s⟩ := zl e l k
 have o:∀ t∈Icc a b,(ξ t,η t)=(g t) (D w):=by
  intro t z;have C:=(s t z).comp c L
  have r:HasStrictFDerivAt (fun u=>(cA m p (z1 (m:=m) q u t),
     deriv (cA m p∘z1 (m:=m) q u) t)) ((g t).comp D) c:=by
    refine C.congr_of_eventuallyEq ?_
    filter_upwards[A] with u S
    have B:z9 (m:=m) p a (cA m p (z1 (m:=m) q u a), deriv (cA m p∘z1 (m:=m) q u) a)=z1 (m:=m) q u := funext (zn (z4 q u) S);simp only[B]
  have K:fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u t)) c = (cFs ℝ (Md m) (Md m)).comp ((g t).comp D) := ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ r).hasFDerivAt.fderiv
  have J:fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) t) c = (cSn ℝ (Md m) (Md m)).comp ((g t).comp D) := ((cSn ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ r).hasFDerivAt.fderiv
  refine Prod.ext ?_ ?_
  · dsimp only[ξ];rw[K];rfl
  · dsimp only[η];rw[J];rfl
 have j:∀ t∈Icc a b, (cA m p (z9 (m:=m) p a h t),
     deriv (cA m p∘z9 (m:=m) p a h) t)=(x t,v t):=by
  intro t _;have B:z9 (m:=m) p a h=z1 (m:=m) q c := funext (zn (z4 q c) (d a (left_mem_Icc.mpr e)));simp only[x,v,B,Function.comp_apply]
 intro t z;have R:=(ContinuousLinearMap.apply ℝ (Md m × Md m) (D w)).hasFDerivAt.comp_hasDerivWithinAt t
  (y t z)
 dsimp only at R;rw[j t z] at R
 have N:HasDerivWithinAt (fun τ=>(g τ) (D w))
    (fderiv ℝ (z7 p) (x t,v t) ((g t) (D w))) (Icc a b) t:=R
 rw[← o t z] at N
 exact N.congr (fun τ Q=>o τ Q) (o t z)
lemma y7 (p:M) {x:Md m} (d:x∈(cA m p).target) (v c b:Md m) : (fderiv ℝ (z7 p) (x,v) (c,b)).1=b ∧ ∀ a:Fin m,(fderiv ℝ (z7 p) (x,v) (c,b)).2 a = -(∑ i,∑ j,(∑ k,coordinateDerivative k (fun y=>christoffel (chartMetric m p) y a i j) x*c k) * v i*v j + 2*∑ i,∑ j,christoffel (chartMetric m p) x a i j*b i*v j):=by
 have J:=zc (m:=m) p
 have C:ContDiffAt ℝ 1 (z7 p) (x,v) := ((zI p).contDiffAt
    (((cA m p).open_target.prod isOpen_univ).mem_nhds ⟨d,trivial⟩)).of_le (by simp)
 have h:HasDerivAt (fun t:ℝ=>z7 p (x+t•c,v+t•b))
    (fderiv ℝ (z7 p) (x,v) (c,b)) 0:=by
   have w:HasDerivAt (fun t:ℝ=>(x+t•c,v+t•b)) (c,b) 0:=by
    have N:HasDerivAt (fun t:ℝ=>x+t•c) c 0:=by simpa using (hDC (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const c)
    have K:HasDerivAt (fun t:ℝ=>v+t•b) b 0:=by simpa using (hDC (0:ℝ) v).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const b)
    exact N.prodMk K
   have s:HasFDerivAt (z7 p) (fderiv ℝ (z7 p) (x,v))
     ((fun t:ℝ=>(x+t•c,v+t•b)) 0):=by
    simpa using (C.differentiableAt one_ne_zero).hasFDerivAt
   exact s.comp_hasDerivAt (0:ℝ) w
 refine⟨?_,?_⟩
 · have w:=(cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
   have O:HasDerivAt (fun t:ℝ=>v+t•b) b 0:=by simpa using (hDC (0:ℝ) v).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const b)
   exact w.unique O
 · intro a;let z:Md m →L[ℝ] ℝ:=pJ a
   have w:HasDerivAt (fun t:ℝ=>(z.comp (cSn ℝ (Md m) (Md m)))
     (z7 p (x+t•c,v+t•b)))
     ((z.comp (cSn ℝ (Md m) (Md m))) (fderiv ℝ (z7 p) (x,v) (c,b))) 0 :=
    (z.comp (cSn ℝ (Md m) (Md m))).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
   have e:∀ i j,DifferentiableAt ℝ (fun y=>christoffel (chartMetric m p) y a i j) x :=
    fun i j=>((zC J a i j).differentiableOn (by simp) x d).differentiableAt
     ((cA m p).open_target.mem_nhds d)
   have g:HasDerivAt (fun t:ℝ=>x+t•c) c 0:=by simpa using (hDC (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const c)
   have r:∀ i j,HasDerivAt (fun t:ℝ=>christoffel (chartMetric m p) (x+t•c) a i j)
     (∑ k,coordinateDerivative k (fun y=>christoffel (chartMetric m p) y a i j) x*c k) 0:=by
    intro i j
    have s:HasFDerivAt (fun y=>christoffel (chartMetric m p) y a i j)
      (fderiv ℝ (fun y=>christoffel (chartMetric m p) y a i j) x)
      ((fun t:ℝ=>x+t•c) 0):=by
     simpa using (e i j).hasFDerivAt
    have A:=s.comp_hasDerivAt (0:ℝ) g;rw[zg] at A;exact A
   have q:∀ i:Fin m,HasDerivAt (fun t:ℝ=>(v+t•b) i) (b i) 0:=fun i=>by
    have s:(fun t:ℝ=>(v+t•b) i)=fun t=>v i+t*b i:=by ext t;simp
    rw[s];simpa using (hDC (0:ℝ) (v i)).fun_add ((hasDerivAt_id' (0:ℝ)).mul_const (b i))
   have f:∀ i j, HasDerivAt (fun t:ℝ=>christoffel (chartMetric m p) (x+t•c) a i j * (v+t•b) i*(v+t•b) j)
      (((∑ k,coordinateDerivative k (fun y=>christoffel (chartMetric m p) y a i j) x*c k) * v i+christoffel (chartMetric m p) x a i j*b i)*v j +
       christoffel (chartMetric m p) x a i j*v i*b j) 0:=by
    intro i j;have s:=((r i j).fun_mul (q i)).fun_mul (q j);simpa using s
   have o:HasDerivAt (fun t:ℝ=>-(∑ i,∑ j,christoffel (chartMetric m p) (x+t•c) a i j * (v+t•b) i*(v+t•b) j))
     (-(∑ i,∑ j,(((∑ k,coordinateDerivative k (fun y=>christoffel (chartMetric m p) y a i j) x*c k) * v i+christoffel (chartMetric m p) x a i j*b i)*v j + christoffel (chartMetric m p) x a i j*v i*b j))) 0 :=
    (hAS (u:=Finset.univ) fun i _ =>
     hAS (u:=Finset.univ) fun j _=>f i j).neg
   have l:(fun t:ℝ=>(z.comp (cSn ℝ (Md m) (Md m)))
     (z7 p (x+t•c,v+t•b))) =
     fun t=>-(∑ i,∑ j,christoffel (chartMetric m p) (x+t•c) a i j *
      (v+t•b) i*(v+t•b) j):=by
    ext t;simp[z,z7]
   rw[l] at w;have B:=w.unique o
   change ((fderiv ℝ (z7 p) (x,v)) (c,b)).2 a=_ at B
   rw[B];congr 1;have D:∑ i,∑ j,christoffel (chartMetric m p) x a i j*v i*b j =
     ∑ i,∑ j,christoffel (chartMetric m p) x a i j*b i*v j:=by
    rw[sCm]
    refine sCg rfl fun i _=>sCg rfl fun j _=>?_
    rw[zN J d a j i];ring
   simp_rw[add_mul,sAd];linarith
lemma zK (p:M) {s:Set ℝ} {x v X X' Y Y':ℝ->Md m} {t:ℝ}
  (b:x t∈(cA m p).target)
  (e:HasDerivWithinAt x (v t) s t)
  (h:HasDerivWithinAt X (X' t) s t) (f:HasDerivWithinAt Y (Y' t) s t) :
  let g:=chartMetric m p
  let DX:Fin m->ℝ:=fun c=>X' t c+∑ i,∑ j,christoffel g (x t) c i j*v t i*X t j
  let DY:Fin m->ℝ:=fun c=>Y' t c+∑ i,∑ j,christoffel g (x t) c i j*v t i*Y t j
  HasDerivWithinAt (fun τ=>∑ c,∑ d,g (x τ) c d*X τ c*Y τ d)
    ((∑ c,∑ d,g (x t) c d*DX c*Y t d)+(∑ c,∑ d,g (x t) c d*X t c*DY d)) s t:=by
 intro g DX DY;have C:=zc (m:=m) p
 have z:∀ c d,HasDerivWithinAt (fun τ=>g (x τ) c d)
    (∑ k,coordinateDerivative k (fun y=>g y c d) (x t)*v t k) s t:=by
  intro c d
  have o:DifferentiableAt ℝ (fun y=>g y c d) (x t) :=
    ((C.contDiff_entry c d).differentiableOn (by simp) _ b).differentiableAt
      ((cA m p).open_target.mem_nhds b)
  have q:HasDerivWithinAt (fun τ=>g (x τ) c d)
      (fderiv ℝ (fun y=>g y c d) (x t) (v t)) s t :=
    o.hasFDerivAt.comp_hasDerivWithinAt t e
  rwa [zg] at q
 have B:∀ c,HasDerivWithinAt (fun τ=>X τ c) (X' t c) s t:=fun c =>
  (pJ c).hasFDerivAt.comp_hasDerivWithinAt t h
 have A:∀ d,HasDerivWithinAt (fun τ=>Y τ d) (Y' t d) s t:=fun d =>
  (pJ d).hasFDerivAt.comp_hasDerivWithinAt t f
 have r:=hFS (u:=Finset.univ) fun c _ =>
  hFS (u:=Finset.univ) fun d _ =>
    ((z c d).fun_mul (B c)).fun_mul (A d)
 refine r.congr_deriv ?_
 have h1:∑ c,∑ d,(∑ k,coordinateDerivative k (fun y=>g y c d) (x t)*v t k)*X t c*Y t d = (∑ c,∑ d,g (x t) c d*(∑ i,∑ j,christoffel g (x t) c i j*v t i*X t j)*Y t d) +
    (∑ c,∑ d,g (x t) c d*X t c*(∑ i,∑ j,christoffel g (x t) d i j*v t i*Y t j)):=by
  have w:∀ c d k,coordinateDerivative k (fun y=>g y c d) (x t) = (∑ a,g (x t) a d*christoffel g (x t) a k c) + (∑ a,g (x t) c a*christoffel g (x t) a k d) := fun c d k=>by rw[q4 C b k c d,sAd]
  simp_rw[w];have l:∀ c d, (∑ k,((∑ a,g (x t) a d*christoffel g (x t) a k c) + (∑ a,g (x t) c a*christoffel g (x t) a k d))*v t k)*X t c*Y t d = (∑ k,∑ a,g (x t) a d*christoffel g (x t) a k c*v t k*X t c*Y t d) +
      (∑ k,∑ a,g (x t) c a*christoffel g (x t) a k d*v t k*X t c*Y t d):=by
    intro c d;simp only[add_mul,sAd,sMl]
  simp_rw[l,sAd];congr 1
  ·
    trans ∑ a,∑ d,∑ k,∑ c,g (x t) a d*christoffel g (x t) a k c*v t k*X t c*Y t d
    · rw[sCm]
      conv_lhs=>arg 2;ext d;rw[sCm]
      conv_lhs=>arg 2;ext d;arg 2;ext k;rw[sCm]
      rw[sCm]
      conv_lhs=>arg 2;ext k;rw[sCm]
      rw[sCm]
      refine sCg rfl fun a _=>?_
      rw[sCm]
    · refine sCg rfl fun a _=>sCg rfl fun d _=>?_
      simp_rw[mSm,sMl]
      refine sCg rfl fun k _=>sCg rfl fun c _=>by ring
  ·
    refine sCg rfl fun c _=>?_
    trans ∑ a,∑ k,∑ d,g (x t) c a*christoffel g (x t) a k d*v t k*X t c*Y t d
    · rw[sCm]
      conv_lhs=>arg 2;ext k;rw[sCm]
      rw[sCm]
    · refine sCg rfl fun a _=>?_
      simp_rw[mSm]
      refine sCg rfl fun k _=>sCg rfl fun d _=>by ring
 simp only[DX,DY];simp_rw[mul_add,add_mul,sAd];linarith
lemma yZ (p:M) {s:Set ℝ} {x v e f:ℝ->Md m} {t:ℝ}
  (d:x t∈(cA m p).target)
  (l:HasDerivWithinAt (fun τ=>(x τ,v τ)) (z7 p (x t,v t)) s t)
  (h:HasDerivWithinAt (fun τ=>(e τ,f τ)) (fderiv ℝ (z7 p) (x t,v t) (e t,f t)) s t) :
  let g:=chartMetric m p
  let W:ℝ->Md m:=fun τ=>WithLp.toLp 2 fun c =>
   f τ c+∑ i,∑ j,christoffel g (x τ) c i j*v τ i*e τ j
  HasDerivWithinAt W
   (WithLp.toLp 2 fun c =>
     -(∑ i,∑ j,christoffel g (x t) c i j*v t i*W t j) +
     ∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k) s t:=by
 intro g W;have V:=zc (m:=m) p;have S:HasDerivWithinAt x (v t) s t := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t l;have U:HasDerivWithinAt v (z7 p (x t,v t)).2 s t := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t l
 have B:HasDerivWithinAt e (f t) s t:=by
  have h1:HasDerivWithinAt e ((fderiv ℝ (z7 p) (x t,v t) (e t,f t)).1) s t := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t h;rwa [(y7 p d (v t) (e t) (f t)).1] at h1
 have C:HasDerivWithinAt f (fderiv ℝ (z7 p) (x t,v t) (e t,f t)).2 s t := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t h
 have w:∀ c:Fin m,HasDerivWithinAt (fun τ=>W τ c)
   (-(∑ i,∑ j,christoffel g (x t) c i j*v t i*W t j) +
     ∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k) s t:=by
  intro c
  have Q:HasDerivWithinAt (fun τ=>f τ c)
     ((fderiv ℝ (z7 p) (x t,v t) (e t,f t)).2 c) s t :=
   (pJ c).hasFDerivAt.comp_hasDerivWithinAt t C
  have h2:∀ i,HasDerivWithinAt (fun τ=>v τ i) ((z7 p (x t,v t)).2 i) s t:=fun i =>
   (pJ i).hasFDerivAt.comp_hasDerivWithinAt t U
  have P:∀ j,HasDerivWithinAt (fun τ=>e τ j) (f t j) s t:=fun j =>
   (pJ j).hasFDerivAt.comp_hasDerivWithinAt t B
  have R:∀ i j,HasDerivWithinAt (fun τ=>christoffel g (x τ) c i j)
     (∑ k,coordinateDerivative k (fun y=>christoffel g y c i j) (x t)*v t k) s t:=by
   intro i j
   have J:DifferentiableAt ℝ (fun y=>christoffel g y c i j) (x t) :=
     ((zC V c i j).differentiableOn (by simp) _ d).differentiableAt
      ((cA m p).open_target.mem_nhds d)
   have N:HasDerivWithinAt (fun τ=>christoffel g (x τ) c i j)
      (fderiv ℝ (fun y=>christoffel g y c i j) (x t) (v t)) s t :=
     J.hasFDerivAt.comp_hasDerivWithinAt t S
   rwa [zg] at N
  have h3:=Q.fun_add (hFS (u:=Finset.univ) fun i _ =>
   hFS (u:=Finset.univ) fun j _ =>
     ((R i j).fun_mul (h2 i)).fun_mul (P j))
  refine h3.congr_deriv ?_
  rw[(y7 p d (v t) (e t) (f t)).2 c];simp only[W,PiLp.toLp_apply,z7]
  have q:∑ i,∑ j,(∑ k,coordinateDerivative k (fun y=>christoffel g y c i j) (x t)*v t k) * v t i*e t j = ∑ i,∑ j,∑ k,coordinateDerivative i (fun y=>christoffel g y c j k) (x t) *
      v t i*e t j*v t k:=by
   trans ∑ k,∑ j,∑ i,coordinateDerivative k (fun y=>christoffel g y c i j) (x t) * v t k*e t j*v t i
   · simp_rw[sMl];rw[sCm]
     conv_lhs=>arg 2;ext j;rw[sCm]
     rw[sCm]
     refine sCg rfl fun k _=>sCg rfl fun j _ =>
      sCg rfl fun i _=>by ring
   · refine sCg rfl fun i _=>sCg rfl fun j _ =>
      sCg rfl fun k _=>?_
     have h0:(fun y=>christoffel g y c k j) =ᶠ[𝓝 (x t)] (fun y=>christoffel g y c j k):=by
      filter_upwards[(cA m p).open_target.mem_nhds d] with y hy
      exact zN V hy c k j
     rw[zb i h0]
  have o:∑ i,∑ j,(∑ k,coordinateDerivative k (fun y=>christoffel g y c i j) (x t)*e t k) * v t i*v t j = ∑ i,∑ j,∑ k,coordinateDerivative j (fun y=>christoffel g y c i k) (x t) *
      v t i*e t j*v t k:=by
   simp_rw[sMl]
   refine sCg rfl fun i _=>?_
   rw[sCm]
   refine sCg rfl fun j _=>sCg rfl fun k _=>by ring
  have D:∑ i,∑ j,christoffel g (x t) c i j*v t i*f t j =
     ∑ i,∑ j,christoffel g (x t) c i j*f t i*v t j:=by
   rw[sCm]
   refine sCg rfl fun i _=>sCg rfl fun j _=>?_
   rw[zN V d c j i];ring
  have A:∑ i,∑ j,christoffel g (x t) c i j*v t i * (∑ a,∑ b,christoffel g (x t) j a b*v t a*e t b) = ∑ i,∑ j,∑ k,(∑ b,christoffel g (x t) c i b*christoffel g (x t) b j k) *
      v t i*e t j*v t k:=by
   refine sCg rfl fun i _=>?_
   simp_rw[mSm,sMl];rw[sCm]
   conv_lhs=>arg 2;ext a;rw[sCm]
   rw[sCm]
   refine sCg rfl fun j _=>?_
   refine sCg rfl fun k _=>sCg rfl fun b _=>?_
   rw[zN V d b k j];ring
  have z:∑ i,∑ j,christoffel g (x t) c i j * (-(∑ a,∑ b,christoffel g (x t) i a b*v t a*v t b))*e t j = -(∑ i,∑ j,∑ k,(∑ b,christoffel g (x t) c j b*christoffel g (x t) b i k) *
      v t i*e t j*v t k):=by
   simp_rw[mul_neg,neg_mul,sNg];congr 1;simp_rw[mSm,sMl];rw[sCm]
   conv_lhs=>arg 2;ext j;rw[sCm]
   rw[sCm]
   refine sCg rfl fun i _=>?_
   refine sCg rfl fun j _=>?_
   rw[sCm]
   refine sCg rfl fun k _=>sCg rfl fun b _=>?_
   rw[zN V d c b j];ring
  have L:∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k = (∑ i,∑ j,∑ k,coordinateDerivative i (fun y=>christoffel g y c j k) (x t) * v t i*e t j*v t k) - (∑ i,∑ j,∑ k,coordinateDerivative j (fun y=>christoffel g y c i k) (x t) * v t i*e t j*v t k) + (∑ i,∑ j,∑ k,(∑ b,christoffel g (x t) c i b*christoffel g (x t) b j k) * v t i*e t j*v t k) - (∑ i,∑ j,∑ k,(∑ b,christoffel g (x t) c j b*christoffel g (x t) b i k) *
      v t i*e t j*v t k):=by
   simp only[curvature];simp_rw[sSb,add_mul,sub_mul,sAd, sSb];ring
  simp_rw[add_mul,mul_add,sAd];dsimp only[g] at *
  rw[L,← q,← o,← A];linarith[D,z]
 have T:HasDerivWithinAt (fun τ=>∑ c:Fin m,W τ c•eS c (1:ℝ))
   (∑ c:Fin m,(-(∑ i,∑ j,christoffel g (x t) c i j*v t i*W t j) + ∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k) •
      eS c (1:ℝ)) s t :=
  hFS fun c _=>(w c).smul_const _
 have O:(fun τ=>∑ c:Fin m,W τ c•eS c (1:ℝ))=W:=by ext τ r;simp[sAp,pSg]
 have K:(∑ c:Fin m,(-(∑ i,∑ j,christoffel g (x t) c i j*v t i*W t j) + ∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k) •
     eS c (1:ℝ)) =
   WithLp.toLp 2 fun c=>-(∑ i,∑ j,christoffel g (x t) c i j*v t i*W t j) +
     ∑ i,∑ j,∑ k,curvature g (x t) c i j k*v t i*e t j*v t k:=by
  ext r;simp[sAp,pSg]
 rwa [O,K] at T
lemma zU {f e:M} {z:M}
   (g:z∈(cA m f).source) (j:z∈(cA m e).source)
   (u v:Md m) :
   let T:=(cA m f).symm.trans (cA m e);let x₁:=cA m f z
   ∑ c,∑ d,chartMetric m e (cA m e z) c d * (fderiv ℝ T x₁ u) c*(fderiv ℝ T x₁ v) d =
     ∑ a,∑ b,chartMetric m f x₁ a b*u a*v b:=by
 intro T x₁
 have k:x₁∈T.source:=⟨(cA m f).map_source g,by
   simpa[x₁,oSs,(cA m f).left_inv g] using j⟩
 have s:T x₁=cA m e z:=by simp[T,x₁,oTa,(cA m f).left_inv g]
 have l:∀ (w:Md m) (c:Fin m),
     (fderiv ℝ T x₁ w) c=∑ a,z3 T x₁ c a*w a:=by
   intro w c;let r:Md m →L[ℝ] ℝ:=pJ c
   have p:ContDiffOn ℝ ∞ T T.source:=by
     rw[← cMD];exact (cMC (n:=∞) (x:=e)).comp
      ((cMS (n:=∞) (x:=f)).mono fun _ h=>h.1) (fun _ h=>h.2)
   have o:DifferentiableAt ℝ T x₁ :=
     (p.differentiableOn (by simp) _ k).differentiableAt (T.open_source.mem_nhds k)
   have t:(fderiv ℝ T x₁ w) c=fderiv ℝ (fun y=>(T y) c) x₁ w:=by
     change (r.comp (fderiv ℝ T x₁)) w=fderiv ℝ (r∘T) x₁ w
     rw[fderiv_comp x₁ r.differentiableAt o,ContinuousLinearMap.fderiv]
   rw[t,zg];rfl
 simp_rw[l,← s];have q:∀ c d, chartMetric m e (T x₁) c d*(∑ a,z3 T x₁ c a*u a)*(∑ b,z3 T x₁ d b*v b) =
     ∑ a,∑ b,chartMetric m e (T x₁) c d*z3 T x₁ c a*z3 T x₁ d b*u a*v b:=by
   intro c d;simp_rw[mSm,sMl];rw[sCm]
   refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
 simp_rw[q]
 trans ∑ a,∑ b,(∑ c,∑ d,chartMetric m e (T x₁) c d*z3 T x₁ c a*z3 T x₁ d b) * u a*v b
 · trans ∑ c,∑ a,∑ d,∑ b,chartMetric m e (T x₁) c d*z3 T x₁ c a*z3 T x₁ d b*u a*v b
   · refine sCg rfl fun c _=>sCm
   · rw[sCm]
     refine sCg rfl fun a _=>?_
     conv_lhs=>arg 2;ext c;rw[sCm]
     rw[sCm]
     refine sCg rfl fun b _=>?_
     simp_rw[sMl]
 · refine sCg rfl fun a _=>sCg rfl fun b _=>?_
   rw[zS f e k a b]
lemma q0 (q:M) (e w:Md m) {T:ℝ} (l:0<=T) : ∀ t∈Icc 0 T,∀ p:M,z2 (m:=m) q (t•e)∈(cA m p).source →
     let v₀:=z0 q e;let x:=cA m p∘z1 (m:=m) q v₀
     let v:=fun τ=>deriv x τ
     let ξ:=fun τ=>fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u τ)) v₀
       (z0 q w)
     ∑ c,∑ d,chartMetric m p (x t) c d*ξ t c*v t d=t*inner ℝ w e:=by
 let v₀:=z0 q e;let B:=z0 q w;let N:=z1 (m:=m) q v₀
 let φ:ℝ->ℝ:=fun t =>
   let p:=N t;let x:=cA m p (N t);let v:=deriv (cA m p∘N) t
   let ξ:=fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u t)) v₀ B
   ∑ c,∑ d,chartMetric m p x c d*ξ c*v d
 have D:∀ t∈Icc 0 T,∀ p:M,N t∈(cA m p).source →
     let x:=cA m p∘N
     let v:=fun τ=>deriv x τ
     let ξ:=fun τ=>fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u τ)) v₀ B
     ∑ c,∑ d,chartMetric m p (x t) c d*ξ t c*v t d=φ t:=by
   intro t L p hp x v ξ;let r:=N t;let Tr:=(cA m r).symm.trans (cA m p);have h1:N t∈(cA m r).source:=mCS _ _
   have U:cA m r (N t)∈Tr.source:=⟨mCT _ _,by
     simpa[oSs,(cA m r).left_inv h1] using hp⟩
   have a8:ContDiffOn ℝ ∞ Tr Tr.source:=by
     rw[← cMD];exact (cMC (n:=∞) (x:=p)).comp
       ((cMS (n:=∞) (x:=r)).mono fun _ h=>h.1) (fun _ h=>h.2)
   have h9:DifferentiableAt ℝ Tr (cA m r (N t)) :=
     (a8.differentiableOn (by simp) _ U).differentiableAt (Tr.open_source.mem_nhds U)
   have b3:v t=fderiv ℝ Tr (cA m r (N t)) (deriv (cA m r∘N) t) := congrArg Prod.snd (zF (z4 q v₀) h1 hp);have a4:ξ t=fderiv ℝ Tr (cA m r (N t))
       (fderiv ℝ (fun u=>cA m r (z1 (m:=m) q u t)) v₀ B):=by
     obtain⟨hf,a5,b5⟩:=z8 q v₀ l t L r h1
     have S:HasFDerivAt (fun u=>cA m r (z1 (m:=m) q u t))
         ((cFs ℝ (Md m) (Md m)).comp hf) v₀ :=
       ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ b5).hasFDerivAt
     have b6:=h9.hasFDerivAt.comp v₀ S
     have a6:(fun u=>cA m p (z1 (m:=m) q u t)) =ᶠ[𝓝 v₀]
         Tr∘(fun u=>cA m r (z1 (m:=m) q u t)):=by
       filter_upwards[a5] with u hu
       simp only[Function.comp_apply,Tr,oTa, (cA m r).left_inv hu]
     have a7:=b6.congr_of_eventuallyEq a6;dsimp only[ξ];rw[a7.fderiv,S.fderiv];rfl
   dsimp only[φ];rw[b3,a4];exact zU h1 hp _ _
 rcases l.eq_or_lt with rfl | hT_pos
 · intro t L p hp;have b4:t=0:=lAn L.2 L.1;subst b4
   have h7:fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u 0)) v₀ B=0:=by
     have C:(fun u:Md m=>cA m p (z1 (m:=m) q u 0)) = fun _=>cA m p q:=by ext u;simp[za]
     rw[C,(hasFDerivAt_const (cA m p q) v₀).fderiv];rfl
   change ∑ c,∑ d,chartMetric m p _ c d * (fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u 0)) v₀ B) c*_=0*_
   simp[h7]
 have R:∀ t∈Icc 0 T, ∃ h6:ℝ,HasDerivWithinAt φ h6 (Icc 0 T) t ∧
       HasDerivWithinAt (fun τ=>derivWithin φ (Icc 0 T) τ) 0 (Icc 0 T) t ∧
       (t=0->φ 0=0/\h6=inner ℝ w e):=by
   intro t L;let p:=N t;have k8:ContinuousAt N t := ((z4 q v₀).1 t (mem_univ _)).continuousAt Filter.univ_mem;have P:N ⁻¹' (cA m p).source∈𝓝 t := k8.preimage_mem_nhds ((cA m p).open_source.mem_nhds (mCS _ _));rw[mNi] at P;obtain⟨δ,b9,k2⟩:=P;let a:=max 0 (t-δ/2);let b:=min T (t+δ/2);have k9:0<=a:=mxL _ _
   have hk:a<=b:=le_trans (mXl L.1 (by linarith)) (lMn L.2 (by linarith))
   have y:t∈Icc a b:=⟨mXl L.1 (by linarith),lMn L.2 (by linarith)⟩
   have z:∀ τ∈Icc a b,N τ∈(cA m p).source:=fun τ o =>
     k2 (by
       rw[mem_ball,rDe,abs_lt];have h1:t-δ/2<=τ:=le_trans (mxR _ _) o.1;have h2:τ<=t+δ/2:=le_trans o.2 (mnR _ _)
       constructor<;>linarith)
   let x:=cA m p∘N
   let v:=fun τ=>deriv x τ
   let ξ:=fun τ=>fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u τ)) v₀ B
   let η:=fun τ=>fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) τ) v₀ B
   let W:ℝ->Md m:=fun τ=>WithLp.toLp 2 fun c =>
     η τ c+∑ i,∑ j,christoffel (chartMetric m p) (x τ) c i j*v τ i*ξ τ j
   have k3:=zk (z4 q v₀) z;have k1:=zL q v₀ B k9 hk z
   have Q:∀ τ∈Icc a b,φ τ=∑ c,∑ d,chartMetric m p (x τ) c d*ξ τ c*v τ d := fun τ o=>(D τ ⟨k9.trans o.1,o.2.trans (mnL _ _)⟩ p (z τ o)).symm
   let ψ:ℝ->ℝ:=fun τ=>∑ c,∑ d,chartMetric m p (x τ) c d*W τ c*v τ d
   have A:∀ τ∈Icc a b,HasDerivWithinAt φ (ψ τ) (Icc a b) τ:=by
     intro τ o;have O:x τ∈(cA m p).target:=(cA m p).map_source (z τ o);have k4:HasDerivWithinAt x (v τ) (Icc a b) τ := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ (k3 τ o);have k5:HasDerivWithinAt v (z7 p (x τ,v τ)).2 (Icc a b) τ := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ (k3 τ o)
     have b2:HasDerivWithinAt ξ (η τ) (Icc a b) τ:=by
       have h1:HasDerivWithinAt ξ ((fderiv ℝ (z7 p) (x τ,v τ) (ξ τ,η τ)).1) (Icc a b) τ := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ (k1 τ o);rwa [(y7 p O (v τ) (ξ τ) (η τ)).1] at h1
     have h8:=zK p O k4
       (X':=η) (Y':=fun u=>(z7 p (x u,v u)).2) b2 k5
     have a0:∀ d:Fin m,(z7 p (x τ,v τ)).2 d +
         ∑ i,∑ j,christoffel (chartMetric m p) (x τ) d i j*v τ i*v τ j=0:=by
       intro d;simp[z7]
     have h5:(∑ c,∑ d,chartMetric m p (x τ) c d * (η τ c+∑ i,∑ j,christoffel (chartMetric m p) (x τ) c i j*v τ i*ξ τ j)*v τ d) + (∑ c,∑ d,chartMetric m p (x τ) c d*ξ τ c * ((z7 p (x τ,v τ)).2 d +
             ∑ i,∑ j,christoffel (chartMetric m p) (x τ) d i j*v τ i*v τ j))=ψ τ:=by
       simp_rw[a0,mul_zero,sCz,add_zero];rfl
     dsimp only at h8;rw[h5] at h8
     exact h8.congr (fun u hu=>Q u hu) (Q τ o)
   have b1:HasDerivWithinAt ψ 0 (Icc a b) t:=by
     have O:x t∈(cA m p).target:=(cA m p).map_source (z t y);have k4:HasDerivWithinAt x (v t) (Icc a b) t := (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (k3 t y);have k5:HasDerivWithinAt v (z7 p (x t,v t)).2 (Icc a b) t := (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (k3 t y);have he:=yZ p O (k3 t y) (k1 t y);have h8:=zK p O k4
       (X':=fun u=>WithLp.toLp 2 fun c =>
         -(∑ i,∑ j,christoffel (chartMetric m p) (x u) c i j*v u i*W u j) +
         ∑ i,∑ j,∑ k,curvature (chartMetric m p) (x u) c i j k*v u i*ξ u j*v u k)
       (Y':=fun u=>(z7 p (x u,v u)).2) he k5
     dsimp only at h8;refine h8.congr_deriv ?_
     have a0:∀ d:Fin m,(z7 p (x t,v t)).2 d +
         ∑ i,∑ j,christoffel (chartMetric m p) (x t) d i j*v t i*v t j=0:=by
       intro d;simp[z7]
     simp_rw[a0,mul_zero,sCz,add_zero]
     have hb:∑ c,∑ d,chartMetric m p (x t) c d * ((WithLp.toLp 2 fun c =>
               -(∑ i,∑ j,christoffel (chartMetric m p) (x t) c i j*v t i*W t j) +
               ∑ i,∑ j,∑ k,curvature (chartMetric m p) (x t) c i j k*v t i*ξ t j*v t k).ofLp c +
             ∑ i,∑ j,christoffel (chartMetric m p) (x t) c i j*v t i*W t j)*v t d =
         ∑ d,∑ i,∑ j,∑ k,z6 (chartMetric m p) (x t) d i j k *
           v t i*ξ t j*v t k*v t d:=by
       trans ∑ c,∑ d,chartMetric m p (x t) c d * (∑ i,∑ j,∑ k,curvature (chartMetric m p) (x t) c i j k*v t i*ξ t j*v t k)*v t d
       · refine sCg rfl fun c _=>sCg rfl fun d _=>?_
         simp only[PiLp.toLp_apply];ring
       trans ∑ d,∑ i,∑ j,∑ k,(∑ c,chartMetric m p (x t) d c*curvature (chartMetric m p) (x t) c i j k) * v t i*ξ t j*v t k*v t d
       · simp_rw[mSm,sMl];rw[sCm]
         refine sCg rfl fun d _=>?_
         rw[sCm]
         refine sCg rfl fun i _=>?_
         rw[sCm]
         refine sCg rfl fun j _=>?_
         rw[sCm]
         refine sCg rfl fun k _=>sCg rfl fun c _=>?_
         rw[(zp p (x t)).apply c d];ring
       · rfl
     rw[hb]
     have hl:∑ d,∑ i,∑ j,∑ k,z6 (chartMetric m p) (x t) d i j k * v t i*ξ t j*v t k*v t d = -(∑ d,∑ i,∑ j,∑ k,z6 (chartMetric m p) (x t) d i j k *
           v t i*ξ t j*v t k*v t d):=by
       have b7:=zW (zc (m:=m) p) O
       trans ∑ k,∑ i,∑ j,∑ d,z6 (chartMetric m p) (x t) d i j k * v t i*ξ t j*v t k*v t d
       · conv_lhs=>arg 2;ext d;arg 2;ext i;rw[sCm]
         conv_lhs=>arg 2;ext d;rw[sCm]
         rw[sCm]
         conv_lhs=>arg 2;ext k;rw[sCm]
         conv_lhs=>arg 2;ext k;arg 2;ext i;rw[sCm]
       · simp_rw[← sNg]
         refine sCg rfl fun k _=>sCg rfl fun i _ =>
           sCg rfl fun j _=>sCg rfl fun d _=>?_
         rw[b7 d i j k];ring
     linarith
   have K:Icc a b∈𝓝[Icc 0 T] t:=by
     rw[mNw]
     exact⟨Ioo (t-δ/2) (t+δ/2),oMn (by linarith) (by linarith),fun τ o =>
       ⟨mXl o.2.1 o.1.1.le,lMn o.2.2 o.1.2.le⟩⟩
   have h4:(fun τ=>derivWithin φ (Icc 0 T) τ) =ᶠ[𝓝[Icc 0 T] t] ψ:=by
     rw[Filter.EventuallyEq,eventually_nhdsWithin_iff]
     filter_upwards[oMn (a:=t-δ/2) (b:=t+δ/2) (by linarith) (by linarith)] with τ o J
     have a3:τ∈Icc a b:=⟨mXl J.1 o.1.le,lMn J.2 o.2.le⟩
     have k7:Icc a b∈𝓝[Icc 0 T] τ:=by
       rw[mNw]
       exact⟨Ioo (t-δ/2) (t+δ/2),oMn o.1 o.2,fun s hs =>
         ⟨mXl hs.2.1 hs.1.1.le,lMn hs.2.2 hs.1.2.le⟩⟩
     exact ((A τ a3).mono_of_mem_nhdsWithin k7).derivWithin (uDI hT_pos τ J)
   refine⟨ψ t,(A t y).mono_of_mem_nhdsWithin K,?_,?_⟩
   · have b0:=(b1.mono_of_mem_nhdsWithin K).congr_of_eventuallyEq h4
       (((A t y).mono_of_mem_nhdsWithin K).derivWithin (uDI hT_pos t L))
     exact b0
   · intro b4;subst b4
     have h7:ξ 0=0:=by
       have C:(fun u:Md m=>cA m p (z1 (m:=m) q u 0)) = fun _=>cA m p q:=by ext u;simp[za]
       dsimp only[ξ];rw[C,(hasFDerivAt_const (cA m p q) v₀).fderiv];rfl
     have b8:η 0=B:=by
       have k6:p=q:=za q v₀
       have hd:(fun u:Md m=>deriv (cA m p∘z1 (m:=m) q u) 0)=id:=by ext u;simp[k6,(zd q u).deriv]
       dsimp only[η];rw[hd,fderiv_id];rfl
     have k6:p=q:=za q v₀
     refine⟨by rw[Q 0 y];simp[h7],?_⟩
     dsimp only[ψ,W];simp only[h7,b8,PiLp.zero_apply,mul_zero,sCz,add_zero,PiLp.toLp_apply]
     have hj:v 0=v₀:=by dsimp only[v,x,N];rw[k6];exact (zd q v₀).deriv
     have hh:x 0=cA m q q:=by dsimp only[x,N,Function.comp_apply];rw[k6,za]
     rw[hj,hh,k6];exact y2 q w e
 have V:∀ t∈Icc 0 T,derivWithin φ (Icc 0 T) t=inner ℝ w e:=by
   obtain⟨hg,a2,_,h3⟩:=R 0 ⟨lRf,hT_pos.le⟩;intro t L;have C:=(cIc (0:ℝ) T).is_const_of_fderivWithin_eq_zero
     (f:=fun τ=>derivWithin φ (Icc 0 T) τ)
     (fun τ o=>(R τ o).choose_spec.2.1.differentiableWithinAt)
     (fun τ o=>by
       have h1:=(R τ o).choose_spec.2.1.hasFDerivWithinAt.fderivWithin (uDI hT_pos τ o)
       simpa using h1) L ⟨lRf,hT_pos.le⟩
   rw[C,a2.derivWithin (uDI hT_pos 0 ⟨lRf,hT_pos.le⟩), (h3 rfl).2]
 have k0:∀ t∈Icc 0 T,φ t=t*inner ℝ w e:=by
   let g:ℝ->ℝ:=fun t=>φ t-t*inner ℝ w e
   have a9:∀ t∈Icc 0 T,HasDerivWithinAt g 0 (Icc 0 T) t:=by
     intro t L;obtain⟨h6,A,_,_⟩:=R t L
     have a1:h6=inner ℝ w e:=by rw[← A.derivWithin (uDI hT_pos t L),V t L]
     rw[a1] at A
     have hc:HasDerivWithinAt (fun τ:ℝ=>τ*inner ℝ w e) (inner ℝ w e) (Icc 0 T) t:=by simpa using (hasDerivWithinAt_id t (Icc 0 T)).mul_const (inner ℝ w e)
     simpa[g] using A.fun_sub hc
   obtain⟨_,_,_,h3⟩:=R 0 ⟨lRf,hT_pos.le⟩;intro t L;have h0:g t=g 0:=(cIc (0:ℝ) T).is_const_of_fderivWithin_eq_zero
     (fun τ o=>(a9 τ o).differentiableWithinAt)
     (fun τ o=>by
       have h1:=(a9 τ o).hasFDerivWithinAt.fderivWithin (uDI hT_pos τ o)
       simpa using h1) L ⟨lRf,hT_pos.le⟩
   simp only[g,(h3 rfl).1,zero_mul,sub_zero] at h0;linarith
 intro t L p hp;have ha:N t=z2 (m:=m) q (t•e):=(zr q e t).symm;exact (D t L p (ha ▸ hp)).trans (k0 t L)
lemma zY (q:M) (v w:Md m) {p:M}
  (a:z2 (m:=m) q v∈(cA m p).source) :
  let D:=fderiv ℝ (cA m p∘z2 (m:=m) q) v
  ∑ c,∑ d,chartMetric m p (cA m p (z2 (m:=m) q v)) c d *
    (D w) c*(D v) d=inner ℝ w v:=by
 intro D
 have y:=q0 q v w zero_le_one 1 ⟨zero_le_one,lRf⟩ p (by simpa using a)
 dsimp only at y;rw[one_mul] at y;obtain⟨f,_,h⟩:=zh q v a;have s:D=f:=h.hasFDerivAt.fderiv
 have k:fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u 1))
   (z0 q v) (z0 q w)=D w:=by
  obtain⟨b,_,j⟩:=z8 q (z0 q v)
   zero_le_one 1 ⟨zero_le_one,lRf⟩ p (by simpa[z2] using a)
  have g:HasFDerivAt (fun u=>cA m p (z1 (m:=m) q u 1))
    ((cFs ℝ (Md m) (Md m)).comp b) (z0 q v) :=
   ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ j).hasFDerivAt
  have e:HasFDerivAt (cA m p∘z2 (m:=m) q)
    (((cFs ℝ (Md m) (Md m)).comp b).comp
     (z0 q).toContinuousLinearMap) v :=
   g.comp v (z0 q).toContinuousLinearMap.hasFDerivAt
  have l:D=((cFs ℝ (Md m) (Md m)).comp b).comp
    (z0 q).toContinuousLinearMap:=e.fderiv
  rw[g.fderiv,l];rfl
 have o:deriv (cA m p∘z1 (m:=m) q (z0 q v)) 1=D v:=by
  have x:cA m p∘z1 (m:=m) q (z0 q v) =
    fun t=>(cA m p∘z2 (m:=m) q) (t•v):=by
   ext t;simp[Function.comp_apply,zr]
  rw[x]
  have r:HasDerivAt (fun t:ℝ=>t•v) v 1:=by simpa using (hasDerivAt_id' (1:ℝ)).smul_const v
  have e:HasDerivAt (fun t:ℝ=>(cA m p∘z2 (m:=m) q) (t•v))
    (f v) 1 :=
   (by simpa using h.hasFDerivAt : HasFDerivAt (cA m p∘z2 (m:=m) q) f ((1:ℝ)•v)).comp_hasDerivAt (1:ℝ) r
  rw[e.deriv,s]
 rw[k,o] at y;simpa[z2] using y
end JacobiAndGauss
section NormalAndHopfRinow
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
lemma q7 (p:M) {x:Md m} (a:x∈(cA m p).target) (u v:Md m) : (∑ c,∑ d,chartMetric m p x c d*u c*v d) ^ 2 ≤ (∑ c,∑ d,chartMetric m p x c d*u c*u d) * (∑ c,∑ d,chartMetric m p x c d*v c*v d):=by
 let g:=chartMetric m p x
 let Q:Md m->ℝ:=fun w=>∑ c,∑ d,g c d*w c*w d
 let B:ℝ:=∑ c,∑ d,g c d*u c*v d
 have b:∀ w:Md m,0<=Q w:=fun w=>by
   have z:=zE p (x:=x) w.ofLp;dsimp only at z;dsimp only[Q,g];rw[z];exact qNn _
 have k:∀ t:ℝ,0<=Q u+2*t*B+t ^ 2*Q v:=by
   intro t;have h:=b (u+t•v)
   have y:Q (u+t•v)=Q u+2*t*B+t ^ 2*Q v:=by
    simp only[Q,B,pAa,pSa,sEm]
    have e:∀ c d,g c d*(u c+t*v c)*(u d+t*v d) = g c d*u c*u d+t*(g c d*u c*v d)+t*(g c d*v c*u d) + t ^ 2*(g c d*v c*v d):=fun c d=>by ring
    simp_rw[e,sAd,← mSm]
    have l:∑ c,∑ d,g c d*v c*u d=∑ c,∑ d,g c d*u c*v d:=by
     rw[sCm]
     refine sCg rfl fun c _=>sCg rfl fun d _=>?_
     dsimp only[g];rw[(zp p x).apply d c];ring
    rw[l];ring
   linarith
 rcases (b v).eq_or_lt with hQv0 | hQv_pos
 · have r:v=0:=by
    by_contra hne
    have q:=(Matrix.posDef_iff_dotProduct_mulVec.mp (zz p a)).2
     (fun h=>hne (by ext i;exact congrFun h i))
    have o:star v.ofLp ⬝ᵥ (chartMetric m p x).mulVec v.ofLp=Q v:=by
     simp only[dotProduct,Matrix.mulVec,star_trivial,mSm,Q,g]
     refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
    rw[o] at q;linarith
   simp[r]
 · have h:=k (-B/Q v)
   have f:Q u+2*(-B/Q v)*B+(-B/Q v) ^ 2*Q v=Q u-B ^ 2/Q v:=by field_simp [hQv_pos.ne'];ring
   rw[f] at h
   have s:B ^ 2/Q v<=Q u:=by linarith
   rwa [div_le_iff₀ hQv_pos] at s
lemma qt (q:M) : ∃ ε > 0, (∀ v∈ball (0:Md m) ε,z2 (m:=m) q v∈(cA m q).source) ∧ Set.InjOn (z2 (m:=m) q) (ball (0:Md m) ε) ∧ (∀ v∈ball (0:Md m) ε,dist q (z2 (m:=m) q v)=‖v‖) ∧ (∀ r∈Ioo (0:ℝ) ε,Metric.ball q r=z2 (m:=m) q '' ball (0:Md m) r ∧ Metric.sphere q r=z2 (m:=m) q '' sphere (0:Md m) r):=by
 let f:Md m->Md m:=cA m q∘z2 (m:=m) q;let A:Md m ≃L[ℝ] Md m:=z0 q;have hf0:HasStrictFDerivAt f A.toContinuousLinearMap 0:=yc q;let φ:=hf0.toOpenPartialHomeomorph f;have h14:(0:Md m)∈φ.source:=hf0.mem_toOpenPartialHomeomorph_source;have b3:z2 (m:=m) q ⁻¹' (cA m q).source∈𝓝 (0:Md m) := (zj q).continuousAt.preimage_mem_nhds
     ((cA m q).open_source.mem_nhds (by rw[zO];exact mCS _ _))
 let c:ℝ:=1/(2*(‖A.symm.toContinuousLinearMap‖+1))
 have h12:0 < c:=by positivity
 have h16:=(Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hf0) h12);rw[nhds_prod_eq,Filter.eventually_prod_iff] at h16;obtain⟨P,hP,Q,hQ,hPQ⟩:=h16;have hf:φ.source∩(z2 (m:=m) q ⁻¹' (cA m q).source) ∩ ({v | P v}∩{v | Q v})∈𝓝 (0:Md m) := Filter.inter_mem (Filter.inter_mem (φ.open_source.mem_nhds h14) b3)
     (Filter.inter_mem hP hQ)
 rw[mNi] at hf;obtain⟨ε,hx,h8⟩:=hf
 have p:∀ v∈ball (0:Md m) ε,z2 (m:=m) q v∈(cA m q).source := fun v hv=>(h8 hv).1.2
 have D:ball (0:Md m) ε⊆φ.source:=fun v hv=>(h8 hv).1.1
 have ko:Set.InjOn (z2 (m:=m) q) (ball (0:Md m) ε):=fun h45 h19 h44 h18 a0 =>
   φ.injOn (D h19) (D h18) (congrArg (cA m q) a0)
 have a2:∀ v∈ball (0:Md m) ε, ∃ k2:Md m ≃L[ℝ] Md m,HasStrictFDerivAt f k2.toContinuousLinearMap v ∧
       HasStrictFDerivAt φ.symm k2.symm.toContinuousLinearMap (f v):=by
   intro v hv;obtain⟨k2,_,h17⟩:=zh q v (p v hv)
   have hg:Function.Injective k2:=by
     have h13:∀ w:Md m,‖k2 w-A w‖<=c*‖w‖:=by
       intro w
       by_cases hw:w=0
       · simp[hw]
       have h21:HasDerivAt (fun t:ℝ=>f (v+t•w)-f v-A (t•w)) (k2 w-A w) 0:=by
         have h1:HasDerivAt (fun t:ℝ=>v+t•w) w 0:=by simpa using (hDC (0:ℝ) v).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const w)
         have h0:HasFDerivAt f k2 ((fun t:ℝ=>v+t•w) 0):=by simpa using h17.hasFDerivAt
         have h37:=h0.comp_hasDerivAt (0:ℝ) h1
         have h42:HasDerivAt (fun t:ℝ=>A (t•w)) (A w) 0:=by
           have h2:=A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ)
             (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const w:HasDerivAt (fun t:ℝ=>t•w) w 0)
           exact h2
         simpa using (h37.sub_const (f v)).fun_sub h42
       have kx:=(hasDerivAt_iff_tendsto_slope.mp h21).norm;have h10:∀ᶠ t in 𝓝[≠] (0:ℝ),
           ‖slope (fun t:ℝ=>f (v+t•w)-f v-A (t•w)) 0 t‖<=c*‖w‖:=by
         have ky:(fun t:ℝ=>v+t•w) ⁻¹' ball (0:Md m) ε∈𝓝 (0:ℝ) := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
             (by simpa using isOpen_ball.mem_nhds hv)
         filter_upwards[nLn ky,sMn] with t C ht0
         have h32:P (v+t•w):=(h8 C).2.1;have h30:Q v:=(h8 hv).2.2;have h1:=hPQ h32 h30;simp only[add_sub_cancel_left,map_smul] at h1
         rw[slope_def_module,sub_zero,show (0:ℝ)•w=0 by simp,add_zero,sub_self, map_zero,sub_zero,sub_zero,nSm,norm_inv,rNa, inv_mul_le_iff₀ (abs_pos.mpr ht0)]
         simpa[nSm,rNa,mul_assoc,mul_left_comm] using h1
       exact le_of_tendsto kx h10
     intro T S a0
     have hw:k2 (T-S)=0:=by rw[map_sub,a0,sub_self]
     have h1:=h13 (T-S);rw[hw,zero_sub,norm_neg] at h1
     have h2:‖T-S‖<=‖A.symm.toContinuousLinearMap‖*‖A (T-S)‖:=by simpa using A.symm.toContinuousLinearMap.le_opNorm (A (T-S))
     have h3:‖T-S‖<=(‖A.symm.toContinuousLinearMap‖*c)*‖T-S‖:=by
       calc ‖T-S‖<=‖A.symm.toContinuousLinearMap‖*‖A (T-S)‖:=h2
         _<=‖A.symm.toContinuousLinearMap‖*(c*‖T-S‖) := mlL h1 (nNn _)
         _=(‖A.symm.toContinuousLinearMap‖*c)*‖T-S‖:=by ring
     have h46:‖A.symm.toContinuousLinearMap‖*c < 1:=by
       dsimp[c]
       rw[mul_one_div,div_lt_one (by positivity)]
       linarith[nNn A.symm.toContinuousLinearMap]
     have h0:‖T-S‖=0:=by nlinarith[nNn (T-S)]
     exact sub_eq_zero.mp (norm_eq_zero.mp h0)
   let Leq:Md m ≃L[ℝ] Md m := (LinearEquiv.ofBijective k2.toLinearMap
       ⟨hg,LinearMap.injective_iff_surjective.mp hg⟩).toContinuousLinearEquiv
   have R:HasStrictFDerivAt f Leq.toContinuousLinearMap v:=h17;have h35:=R.to_localInverse
   have kp:φ.symm =ᶠ[𝓝 (f v)] R.localInverse f Leq v:=by
     have kz:φ.target∩(R.toOpenPartialHomeomorph f).target∈𝓝 (f v) := Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source (D hv)))
         ((R.toOpenPartialHomeomorph f).open_target.mem_nhds R.image_mem_toOpenPartialHomeomorph_target)
     have b9:φ.symm ⁻¹' (R.toOpenPartialHomeomorph f).source∈𝓝 (f v) := (φ.continuousAt_symm (φ.map_source (D hv))).preimage_mem_nhds
         (by rw[φ.left_inv (D hv)]
             exact (R.toOpenPartialHomeomorph f).open_source.mem_nhds R.mem_toOpenPartialHomeomorph_source)
     filter_upwards[kz,b9] with y hy ku
     have hfy:f (φ.symm y)=y:=φ.right_inv hy.1;rw[HasStrictFDerivAt.localInverse_def]
     conv_rhs=>rw[← hfy]
     exact ((R.toOpenPartialHomeomorph f).left_inv ku).symm
   exact⟨Leq,R,h35.congr_of_eventuallyEq kp.symm⟩
 have k8:∀ r∈Ioo (0:ℝ) ε,∀ y:M,y ∉ z2 (m:=m) q '' ball (0:Md m) r →
     r<=dist q y:=by
   intro r hr y kw
   by_contra hlt
   push Not at hlt
   have hed:Manifold.riemannianEDist (𝓡 m) q y < ENNReal.ofReal r:=by rw[← IsRiemannianManifold.out (I:=𝓡 m),edist_dist];exact (ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hlt
   obtain⟨N,h15,h28,W,kj⟩:=Manifold.exists_lt_of_riemannianEDist_lt hed;have h9:Manifold.pathELength (𝓡 m) N 0 1 < ⊤:=kj.trans ENNReal.ofReal_lt_top
   have h23:(Manifold.pathELength (𝓡 m) N 0 1).toReal < r:=by rwa [← ENNReal.ofReal_lt_ofReal_iff hr.1,oRt h9.ne]
   let δ:ℝ:=(r-(Manifold.pathELength (𝓡 m) N 0 1).toReal)/2
   have hz:0 < δ:=by dsimp[δ];linarith
   have U:δ < r:=by
     have:0<=(Manifold.pathELength (𝓡 m) N 0 1).toReal:=ENNReal.toReal_nonneg
     dsimp[δ];linarith
   have hp:IsOpen (z2 (m:=m) q '' ball (0:Md m) r):=by
     have a0:z2 (m:=m) q '' ball (0:Md m) r =
         (cA m q).source∩(cA m q) ⁻¹' (φ '' ball (0:Md m) r):=by
       ext z;constructor
       · rintro ⟨v,hv,rfl⟩
         exact⟨p v (ball_subset_ball hr.2.le hv),v,hv,rfl⟩
       · rintro ⟨hz_src,v,hv,J⟩
         refine⟨v,hv,?_⟩
         have hvs:=p v (ball_subset_ball hr.2.le hv);exact (cA m q).injOn hvs hz_src J
     rw[a0];have k0:IsOpen (φ '' ball (0:Md m) r) := φ.isOpen_image_iff_of_subset_source ((ball_subset_ball hr.2.le).trans D) |>.mpr isOpen_ball;exact (cA m q).continuousOn.isOpen_inter_preimage (cA m q).open_source k0
   have kt:IsCompact (z2 (m:=m) q '' closedBall (0:Md m) r) := (isCompact_closedBall _ _).image (zj q);have hq:IsCompact (z2 (m:=m) q '' closedBall (0:Md m) δ) := (isCompact_closedBall _ _).image (zj q);let a5:Set ℝ:={t∈Icc (0:ℝ) 1 | N t ∉ z2 (m:=m) q '' ball (0:Md m) r};have a9:(1:ℝ)∈a5:=⟨⟨zero_le_one,lRf⟩,h28 ▸ kw⟩;let t₁:ℝ:=sInf a5
   have j:t₁∈Icc (0:ℝ) 1:=⟨le_csInf ⟨1,a9⟩ fun _ h=>h.1.1, csInf_le ⟨0,fun _ h=>h.1.1⟩ a9⟩
   have a3:IsClosed a5:=by
     have h1:a5=Icc (0:ℝ) 1∩(N ⁻¹' (z2 (m:=m) q '' ball (0:Md m) r)ᶜ):=rfl;rw[h1];exact W.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hp.isClosed_compl
   have h7:t₁∈a5:=a3.csInf_mem ⟨1,a9⟩ ⟨0,fun _ h=>h.1.1⟩
   have h6:0 < t₁:=by
     refine lt_of_le_of_ne j.1 (fun h0=>h7.2 ?_)
     rw[← h0,h15];exact⟨0,mem_ball_self hr.1,zO q⟩
   have h4:∀ t∈Ico (0:ℝ) t₁,N t∈z2 (m:=m) q '' ball (0:Md m) r:=by
     intro t C;by_contra h41
     have h40:BddBelow a5:=⟨0,fun _ h=>h.1.1⟩
     exact not_lt.mpr (csInf_le h40 ⟨⟨C.1,C.2.le.trans j.2⟩,h41⟩) C.2
   have b1:N t₁∈z2 (m:=m) q '' closedBall (0:Md m) r:=by
     have h22:Tendsto N (𝓝[Ioo 0 t₁] t₁) (𝓝 (N t₁)) := (W.continuousOn t₁ j).tendsto.mono_left
         (nhdsWithin_mono t₁ fun t C=>⟨C.1.le,C.2.le.trans j.2⟩)
     have:(𝓝[Ioo 0 t₁] t₁).NeBot :=
       mem_closure_iff_nhdsWithin_neBot.mp (by rw[closure_Ioo h6.ne];exact right_mem_Icc.mpr h6.le)
     refine kt.isClosed.mem_of_tendsto h22 ?_
     filter_upwards[sMn] with t C
     obtain⟨v,hv,J⟩:=h4 t ⟨C.1.le,C.2⟩;exact⟨v,ball_subset_closedBall hv,J⟩
   let a6:Set ℝ:={t∈Icc (0:ℝ) t₁ | N t∈z2 (m:=m) q '' closedBall (0:Md m) δ}
   have b0:(0:ℝ)∈a6:=⟨⟨lRf,h6.le⟩,⟨0,mem_closedBall_self hz.le,by rw[zO,h15]⟩⟩
   let g:ℝ:=sSup a6
   have k:g∈Icc (0:ℝ) t₁:=⟨le_csSup ⟨t₁,fun _ h=>h.1.2⟩ b0, csSup_le ⟨0,b0⟩ fun _ h=>h.1.2⟩
   have a4:IsClosed a6 := (W.continuousOn.mono (Icc_subset_Icc_right j.2)).preimage_isClosed_of_isClosed
       isClosed_Icc hq.isClosed
   have k7:g∈a6:=a4.csSup_mem ⟨0,b0⟩ ⟨t₁,fun _ h=>h.1.2⟩
   have e:g < t₁:=by
     refine lt_of_le_of_ne k.2 (fun a0=>h7.2 ?_)
     rw[← a0];obtain⟨v,hv,J⟩:=k7.2;exact⟨v,mem_ball_zero_iff.mpr (lEL (mem_closedBall_zero_iff.mp hv) U),J⟩
   let u:ℝ->Md m:=fun t=>φ.symm (cA m q (N t))
   have l:∀ t∈Icc g t₁,u t∈ball (0:Md m) ε/\z2 (m:=m) q (u t)=N t ∧
       δ<=‖u t‖/\‖u t‖<=r:=by
     intro t C
     have h26:N t∈z2 (m:=m) q '' closedBall (0:Md m) r:=by
       rcases C.2.eq_or_lt with rfl | hlt
       · exact b1
       · obtain⟨v,hv,J⟩:=h4 t ⟨k.1.trans C.1,hlt⟩;exact⟨v,ball_subset_closedBall hv,J⟩
     obtain⟨v,kb,J⟩:=h26;have a8:v∈ball (0:Md m) ε := mem_ball_zero_iff.mpr (lEL (mem_closedBall_zero_iff.mp kb) hr.2)
     have k6:u t=v:=by dsimp only[u];rw[← J];exact φ.left_inv (D a8)
     refine⟨k6 ▸ a8,k6.symm ▸ J,?_,k6 ▸ mem_closedBall_zero_iff.mp kb⟩
     by_contra hlt_δ
     push Not at hlt_δ
     have kf:t∈a6:=⟨⟨k.1.trans C.1,C.2⟩, ⟨u t,mem_closedBall_zero_iff.mpr hlt_δ.le,k6.symm ▸ J⟩⟩
     have hle:t<=g:=le_csSup ⟨t₁,fun _ h=>h.1.2⟩ kf
     have h20:t=g:=lAn hle C.1;subst h20
     have hn:IsOpen (z2 (m:=m) q '' ball (0:Md m) δ):=by
       have h38:z2 (m:=m) q '' ball (0:Md m) δ =
           (cA m q).source∩(cA m q) ⁻¹' (φ '' ball (0:Md m) δ):=by
         ext z;constructor
         · rintro ⟨w,hw,rfl⟩
           exact⟨p w (ball_subset_ball (U.trans hr.2).le hw),w,hw,rfl⟩
         · rintro ⟨hz_src,w,hw,k5⟩
           refine⟨w,hw,(cA m q).injOn
             (p w (ball_subset_ball (U.trans hr.2).le hw)) hz_src k5⟩
       rw[h38];have k0:IsOpen (φ '' ball (0:Md m) δ) := φ.isOpen_image_iff_of_subset_source ((ball_subset_ball (U.trans hr.2).le).trans D) |>.mpr
           isOpen_ball
       exact (cA m q).continuousOn.isOpen_inter_preimage (cA m q).open_source k0
     have k9:N ⁻¹' (z2 (m:=m) q '' ball (0:Md m) δ)∈𝓝[Icc 0 1] g := (W.continuousOn g ⟨k.1,k.2.trans j.2⟩).preimage_mem_nhdsWithin
         (hn.mem_nhds ⟨u g,mem_ball_zero_iff.mpr hlt_δ,k6.symm ▸ J⟩)
     rw[Metric.mem_nhdsWithin_iff] at k9;obtain⟨η,h27,hu⟩:=k9;let a7:=min t₁ (g+η/2)
     have k3:g < a7:=ltM e (by linarith)
     have hk:a7∈ball g η:=by rw[mem_ball,rDe,aOp (sub_pos.mpr k3)];linarith[mnR t₁ (g+η/2)]
     obtain⟨w,hw,k5⟩:=hu ⟨hk,⟨k.1.trans k3.le, (mnL _ _).trans j.2⟩⟩;have hl:a7∈a6:=⟨⟨k.1.trans k3.le,mnL _ _⟩, ⟨w,ball_subset_closedBall hw,k5⟩⟩
     exact not_lt.mpr (le_csSup ⟨t₁,fun _ h=>h.1.2⟩ hl) k3
   have kd:‖u g‖=δ:=by
     have hge:=(l g (left_mem_Icc.mpr e.le)).2.2.1;obtain⟨v,hv,J⟩:=k7.2;have a8:v∈ball (0:Md m) ε := mem_ball_zero_iff.mpr (lEL (mem_closedBall_zero_iff.mp hv) (U.trans hr.2));have a0:u g=v:=ko (l g (left_mem_Icc.mpr e.le)).1 a8
       ((l g (left_mem_Icc.mpr e.le)).2.1.trans J.symm)
     exact lAn (a0 ▸ mem_closedBall_zero_iff.mp hv) hge
   have kc:‖u t₁‖=r:=by
     have hle:=(l t₁ (right_mem_Icc.mpr e.le)).2.2.2
     by_contra hne
     have h34:‖u t₁‖ < r:=lt_of_le_of_ne hle hne;exact h7.2 ⟨u t₁,mem_ball_zero_iff.mpr h34,(l t₁ (right_mem_Icc.mpr e.le)).2.1⟩
   have K:∀ t∈Icc g t₁,N t∈(cA m q).source:=fun t C =>
     (l t C).2.1 ▸ p (u t) (l t C).1
   have k4:ContDiffOn ℝ 1 (cA m q∘N) (Icc g t₁):=by
     rw[← cMD]
     exact (cMC (n:=∞) (x:=q)).of_le (by simp) |>.comp
       (W.mono fun t C=>⟨k.1.trans C.1,C.2.trans j.2⟩) K
   let ρ:ℝ->ℝ:=fun t=>‖u t‖
   have ke:ContinuousOn u (Icc g t₁):=fun t C=>by
     have h31:cA m q (N t)∈φ.target:=by rw[← (l t C).2.1];exact φ.map_source (D (l t C).1)
     exact (φ.continuousAt_symm h31).comp_continuousWithinAt (f:=cA m q∘N) (k4.continuousOn t C)
   have hh:ContinuousOn ρ (Icc g t₁):=ke.norm;have hj:∀ t∈Ioo g t₁,∃ u':Md m,HasDerivAt u u' t ∧
       HasDerivAt (cA m q∘N) (fderiv ℝ f (u t) u') t:=by
     intro t C;have B:t∈Icc g t₁:=⟨C.1.le,C.2.le⟩;obtain⟨k2,h39,h11⟩:=a2 (u t) (l t B).1;have b2:HasDerivAt (cA m q∘N) (deriv (cA m q∘N) t) t := ((k4.differentiableOn one_ne_zero t B).differentiableAt (iMn C.1 C.2)).hasDerivAt
     have hfv:f (u t)=(cA m q∘N) t:=by simp[f,(l t B).2.1]
     have hb:HasDerivAt u (k2.symm (deriv (cA m q∘N) t)) t := (hfv ▸ h11.hasFDerivAt).comp_hasDerivAt t b2;refine⟨k2.symm (deriv (cA m q∘N) t),hb,?_⟩
     rw[h39.hasFDerivAt.fderiv];simpa using b2
   have h5:∀ t∈Ioo g t₁,
       HasDerivAt ρ (deriv ρ t) t/\deriv ρ t<=‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) N (Icc g t₁) t 1‖:=by
     intro t C;have B:t∈Icc g t₁:=⟨C.1.le,C.2.le⟩;obtain⟨u',hb,h29⟩:=hj t C
     have b7:u t≠0:=by intro h0;have:=(l t B).2.2.1;rw[h0,norm_zero] at this;linarith
     have b5:HasDerivAt ρ (inner ℝ (u t) u' / ‖u t‖) t:=by
       have hsq:HasDerivAt (fun τ=>‖u τ‖ ^ 2) (2*inner ℝ (u t) u') t:=by
         have h1:=hb.inner ℝ hb;simpa[real_inner_self_eq_norm_sq,real_inner_comm u' (u t),two_mul] using h1
       have kg:HasDerivAt (fun τ=>Real.sqrt (‖u τ‖ ^ 2))
           ((2*Real.sqrt (‖u t‖ ^ 2))⁻¹*(2*inner ℝ (u t) u')) t:=by
         have h1:=(Real.hasDerivAt_sqrt (pPs (norm_pos_iff.mpr b7) 2).ne').comp t hsq
         change HasDerivAt (fun τ=>Real.sqrt (‖u τ‖ ^ 2)) _ t at h1
         simpa[one_div] using h1
       have h24:(fun τ=>Real.sqrt (‖u τ‖ ^ 2))=ρ:=by ext τ;exact rSs (nNn _)
       rw[h24,rSs (nNn _)] at kg;refine kg.congr_deriv ?_
       field_simp [(norm_pos_iff.mpr b7).ne']
     refine⟨b5.deriv ▸ b5,?_⟩
     rw[b5.deriv,div_le_iff₀ (norm_pos_iff.mpr b7)];have he:=zY q (u t) u' (p (u t) (l t B).1);have k1:=zY q (u t) (u t) (p (u t) (l t B).1);dsimp only at he k1;rw[← real_inner_comm (u t) u',← he];have hcs:=q7 q
       ((cA m q).map_source (p (u t) (l t B).1))
       (fderiv ℝ f (u t) u') (fderiv ℝ f (u t) (u t))
     have ho:=zo e B q
       (W.continuousOn.mono fun τ hs=>⟨k.1.trans hs.1,hs.2.trans j.2⟩)
       (K t B) h29.hasDerivWithinAt
     rw[(l t B).2.1] at k1 hcs;rw[k1,real_inner_self_eq_norm_sq,← ho] at hcs;have h43:(∑ c,∑ d,chartMetric m q (cA m q (N t)) c d * (fderiv ℝ f (u t) u') c*(fderiv ℝ f (u t) (u t)) d) ^ 2 ≤
         (‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) N (Icc g t₁) t 1‖*‖u t‖) ^ 2:=by
       simpa[mul_pow] using hcs
     have h33:0<=‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) N (Icc g t₁) t 1‖*‖u t‖ := mNn (nNn _) (nNn _);rw[(l t B).2.1];nlinarith[qNn (∑ c,∑ d,chartMetric m q (cA m q (N t)) c d * (fderiv ℝ f (u t) u') c*(fderiv ℝ f (u t) (u t)) d - ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) N (Icc g t₁) t 1‖*‖u t‖)]
   let O:ℝ->ℝ:=fun t=>‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) N (Icc g t₁) t 1‖
   have b8:∀ t∈Icc g t₁,O t = Real.sqrt (∑ c,∑ d,chartMetric m q (cA m q (N t)) c d * (derivWithin (cA m q∘N) (Icc g t₁) t) c *
         (derivWithin (cA m q∘N) (Icc g t₁) t) d):=by
     intro t C;have hd:HasDerivWithinAt (cA m q∘N)
         (derivWithin (cA m q∘N) (Icc g t₁) t) (Icc g t₁) t :=
       (k4.differentiableOn one_ne_zero t C).hasDerivWithinAt
     have hsq:=zo e C q
       (W.continuousOn.mono fun τ hs=>⟨k.1.trans hs.1,hs.2.trans j.2⟩)
       (K t C) hd
     rw[← hsq,rSs (nNn _)]
   have o:ContinuousOn O (Icc g t₁):=by
     have b4:ContinuousOn (derivWithin (cA m q∘N) (Icc g t₁)) (Icc g t₁) := k4.continuousOn_derivWithin (uDI e) lRf
     have hm:ContinuousOn (fun t=>Real.sqrt
         (∑ c,∑ d,chartMetric m q (cA m q (N t)) c d * (derivWithin (cA m q∘N) (Icc g t₁) t) c *
           (derivWithin (cA m q∘N) (Icc g t₁) t) d)) (Icc g t₁):=by
       refine ContinuousOn.sqrt (cFS Finset.univ fun c _ =>
         cFS Finset.univ fun d _=>?_)
       have h36:ContinuousOn (fun t=>chartMetric m q (cA m q (N t)) c d) (Icc g t₁) := ((zc (m:=m) q).contDiff_entry c d).continuousOn.comp k4.continuousOn
           (fun t C=>(cA m q).map_source (K t C))
       have hpc:ContinuousOn (fun t=>(derivWithin (cA m q∘N) (Icc g t₁) t) c) (Icc g t₁) := ((pJ c:Md m →L[ℝ] ℝ).continuous).comp_continuousOn b4
       have hpd:ContinuousOn (fun t=>(derivWithin (cA m q∘N) (Icc g t₁) t) d) (Icc g t₁) := ((pJ d:Md m →L[ℝ] ℝ).continuous).comp_continuousOn b4
       exact (h36.mul hpc).mul hpd
     exact hm.congr b8
   let F:ℝ->ℝ:=fun t=>ρ t - ∫ τ in g..t,O τ
   have kr:ContinuousOn F (Icc g t₁):=by
     have ha:ContinuousOn (fun t=>∫ τ in g..t,O τ) (Icc g t₁):=by
       have h1:=intervalIntegral.continuousOn_primitive_interval (a:=g) (b:=t₁) (μ:=MeasureTheory.volume)
         (by rw[uIcc_of_le e.le];exact o.integrableOn_Icc)
       rwa [uIcc_of_le e.le] at h1
     exact hh.sub ha
   have ks:AntitoneOn F (Icc g t₁):=by
     refine antitoneOn_of_deriv_nonpos (cIc g t₁) kr ?_ ?_
     · intro t C;rw[interior_Icc] at C
       have kn:HasDerivAt (fun s=>∫ τ in g..s,O τ) (O t) t := intervalIntegral.integral_hasDerivAt_right
           ((o.mono (Icc_subset_Icc_right C.2.le)).intervalIntegrable_of_Icc C.1.le)
           ((o.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t C)
           ((o t ⟨C.1.le,C.2.le⟩).continuousAt (iMn C.1 C.2))
       exact ((h5 t C).1.fun_sub kn).differentiableAt.differentiableWithinAt
     · intro t C;rw[interior_Icc] at C
       have kn:HasDerivAt (fun s=>∫ τ in g..s,O τ) (O t) t := intervalIntegral.integral_hasDerivAt_right
           ((o.mono (Icc_subset_Icc_right C.2.le)).intervalIntegrable_of_Icc C.1.le)
           ((o.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t C)
           ((o t ⟨C.1.le,C.2.le⟩).continuousAt (iMn C.1 C.2))
       rw[((h5 t C).1.fun_sub kn).deriv];linarith[(h5 t C).2]
   have h25:=ks (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) e.le;simp only[F,intervalIntegral.integral_same,sub_zero,ρ,kd,kc] at h25
   have kl:r-δ<=∫ τ in g..t₁,O τ:=by linarith
   have km:ENNReal.ofReal (∫ τ in g..t₁,O τ)=Manifold.pathELength (𝓡 m) N g t₁:=by
     rw[intervalIntegral.integral_of_le e.le, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
         (o.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
         (Filter.Eventually.of_forall fun τ=>nNn _),
       Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
       ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
     refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun τ _=>?_
     simp[O,ofReal_norm]
   have kk:ENNReal.ofReal (r-δ)<=Manifold.pathELength (𝓡 m) N 0 1 := (oRl kl).trans (km.le.trans
       (Manifold.pathELength_mono k.1 j.2))
   have kq:r-δ<=(Manifold.pathELength (𝓡 m) N 0 1).toReal:=by rw[← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,oRt h9.ne];exact kk
   dsimp[δ] at kq;linarith
 have V:∀ v∈ball (0:Md m) ε,dist q (z2 (m:=m) q v)=‖v‖:=by
   intro v hv;refine lAn (y1 q v) ?_
   by_cases hv0:v=0
   · simp[hv0]
   have kh:0 < ‖v‖:=norm_pos_iff.mpr hv0;have hc:‖v‖ < ε:=mem_ball_zero_iff.mp hv;refine k8 ‖v‖ ⟨kh,hc⟩ (z2 (m:=m) q v) ?_
   rintro ⟨w,hw,a0⟩
   have k5:w=v:=ko (ball_subset_ball hc.le hw) hv a0;rw[k5] at hw;exact lt_irrefl _ (mem_ball_zero_iff.mp hw)
 refine⟨ε,hx,p,ko,V,fun r hr=>⟨?_,?_⟩⟩
 · ext y;constructor
   · intro hy
     by_contra hnot
     exact not_le.mpr (mem_ball'.mp hy) (k8 r hr y hnot)
   · rintro ⟨v,hv,rfl⟩
     rw[mem_ball',V v (ball_subset_ball hr.2.le hv)];exact mem_ball_zero_iff.mp hv
 · ext y;constructor
   · intro hy
     have a1:dist q y=r:=by simpa[dCm] using mem_sphere.mp hy
     have ka:y∈Metric.ball q ((r+ε)/2):=by rw[mem_ball',a1];linarith[hr.2]
     have kv:y ∉ z2 (m:=m) q '' ball (0:Md m) r:=by
       rintro ⟨v,hv,rfl⟩
       rw[V v (ball_subset_ball hr.2.le hv)] at a1;linarith[mem_ball_zero_iff.mp hv]
     have b6:y∈z2 (m:=m) q '' ball (0:Md m) ((r+ε)/2):=by
       by_contra hnot
       have:=k8 ((r+ε)/2) ⟨by linarith[hr.1],by linarith[hr.2]⟩ y hnot
       linarith[mem_ball'.mp ka]
     obtain⟨v,hv,rfl⟩:=b6;refine⟨v,?_,rfl⟩
     rw[mem_sphere_zero_iff_norm,← V v (ball_subset_ball (by linarith[hr.2]) hv)]
     exact a1
   · rintro ⟨v,hv,rfl⟩
     rw[mem_sphere,dCm,V v (by rw[mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hv];exact hr.2)]
     exact mem_sphere_zero_iff_norm.mp hv
lemma yU (q:M) {u:Md m} (c:‖u‖=1) (T:ℝ) :
   let z:=z2 (m:=m) q (T•u)
   ∃ u_z:Md m,‖u_z‖=1 ∧
     ∀ s:ℝ,z2 (m:=m) q ((T+s)•u)=z2 (m:=m) z (s•u_z):=by
 intro z;let γ:=z1 (m:=m) q (z0 q u);have l:γ T=z:=(zr q u T).symm;have o:γ T∈(cA m z).source:=l ▸ mCS _ _;let d:Md m:=deriv (cA m z∘γ) T;let u_z:Md m:=(z0 z).symm d
 have p:‖u_z‖=1:=by
   have K:∑ i,∑ j,chartMetric m z (cA m z z) i j*d i*d j=1:=by
     have J:∑ i,∑ j,chartMetric m z (cA m z (γ T)) i j*d i*d j =
         ‖u‖ ^ 2:=by
       let a:=min 0 T-1;let b:=max 0 T+1
       have x:a < b:=by dsimp[a,b];linarith[mnL (0:ℝ) T,mxL (0:ℝ) T]
       have t:(0:ℝ)∈Icc a b:=⟨by dsimp[a];linarith[mnL (0:ℝ) T],
         by dsimp[b];linarith[mxL (0:ℝ) T]⟩
       have r:T∈Icc a b:=⟨by dsimp[a];linarith[mnR (0:ℝ) T],
         by dsimp[b];linarith[mxR (0:ℝ) T]⟩
       obtain⟨_,sp,_,k,_⟩:=zM (m:=m) x.le
         (zs (z4 q (z0 q u)) (subset_univ (Icc a b)))
       have D:=zo (m:=m) (γ:=γ) x t q
         ((z4 q _).1.mono (subset_univ _))
         (by dsimp only[γ];rw[za];exact mCS _ _)
         (zd q _).hasDerivWithinAt
       have w:HasDerivAt (cA m z∘γ) d T:=by
         obtain⟨B,L,_,_,e,g⟩:=(z4 q _).2 T (mem_univ _) z o
         have y:HasDerivAt (cA m z∘γ) (e T) T := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt T
             (g T ⟨trivial,by linarith,by linarith⟩)).hasDerivAt
               (by simpa using oMn (by linarith:T-B < T) (by linarith:T < T+B))
         have v:d=e T:=y.deriv;rwa [v]
       have C:=zo x r z
         ((z4 q _).1.mono (subset_univ _)) o w.hasDerivWithinAt
       rw[k 0 t,show cA m q (γ 0)=cA m q q by
         dsimp only[γ];rw[za],zm] at D
       rw[k T r] at C;linarith
     rw[l,c,one_pow] at J;exact J
   have P:=zm z u_z;simp only[u_z,ContinuousLinearEquiv.apply_symm_apply] at P
   have Q:‖u_z‖ ^ 2=1 ^ 2:=by rw[← P,K];norm_num
   exact (sq_eq_sq₀ (nNn _) zero_le_one).mp Q
 refine⟨u_z,p,fun s=>?_⟩
 rw[zr,zr]
 have f:ze m (fun A=>γ (T+A)) univ:=by
   have K:=yJ (z4 q (z0 q u)) (-T);simpa[sub_neg_eq_add,add_comm] using K
 have N:HasDerivAt (cA m z∘fun A=>γ (T+A)) (z0 z u_z) 0:=by
   have w:HasDerivAt (cA m z∘γ) d T:=by
     obtain⟨B,L,_,_,e,g⟩:=(z4 q _).2 T (mem_univ _) z o
     have y:HasDerivAt (cA m z∘γ) (e T) T := ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt T
         (g T ⟨trivial,by linarith,by linarith⟩)).hasDerivAt
           (by simpa using oMn (by linarith:T-B < T) (by linarith:T < T+B))
     have v:d=e T:=y.deriv;rwa [v]
   have O:HasDerivAt (cA m z∘γ) d (T+(0:ℝ)):=by simpa using w
   have K:=HasDerivAt.scomp (h:=fun A:ℝ=>T+A) (0:ℝ) O
     ((hasDerivAt_id' (0:ℝ)).const_add T)
   simpa[Function.comp_def,u_z] using K
 exact yr (by simp[l]) N f s
lemma yK (x:M) {b a:Md m} (e:‖b‖=1) (d:‖a‖=1) (g:b≠a) : ∃ δ₀ > 0,∀ δ∈Ioo (0:ℝ) δ₀, dist (z2 (m:=m) x (-δ•a)) (z2 (m:=m) x (δ•b)) < 2*δ:=by
 let k:=cA m x x;let A:=z0 (m:=m) x;let f:Md m->Md m:=cA m x∘z2 (m:=m) x;have hf:HasStrictFDerivAt f A.toContinuousLinearMap 0:=yc x
 have k0:‖b+a‖ ^ 2 < 4:=by
   have a3:‖b+a‖ ^ 2+‖b-a‖ ^ 2=2*‖b‖ ^ 2+2*‖a‖ ^ 2:=by rw[norm_add_sq_real,norm_sub_sq_real];ring
   have hg:0 < ‖b-a‖ ^ 2:=pPs (norm_pos_iff.mpr (sub_ne_zero.mpr g)) 2;rw[e,d] at a3;linarith
 let y:ℝ:=4 - ‖b+a‖ ^ 2;have hh:0 < y:=sub_pos.mpr k0
 let B:Md m × Md m->ℝ:=fun z =>
   ∑ i,∑ j,chartMetric m x z.1 i j*z.2 i*z.2 j
 have k2:ContinuousAt B (k,A (b+a)):=by
   have a9:ContinuousOn B ((cA m x).target ×ˢ univ):=by
     refine cFS Finset.univ fun i _=>cFS Finset.univ fun j _=>?_
     have b8:ContinuousOn (fun z:Md m × Md m=>chartMetric m x z.1 i j)
         ((cA m x).target ×ˢ univ) :=
       ((zc (m:=m) x).contDiff_entry i j).continuousOn.comp
         continuous_fst.continuousOn (fun _ hz=>hz.1)
     have he:ContinuousOn (fun z:Md m × Md m=>z.2 i) ((cA m x).target ×ˢ univ) := ((pJ i:Md m →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
     have hd:ContinuousOn (fun z:Md m × Md m=>z.2 j) ((cA m x).target ×ˢ univ) := ((pJ j:Md m →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
     exact (b8.mul he).mul hd
   exact a9.continuousAt (((cA m x).open_target.prod isOpen_univ).mem_nhds
     ⟨mCT _ _,trivial⟩)
 have a1:B (k,A (b+a))=‖b+a‖ ^ 2:=zm x (b+a);have O:B ⁻¹' Iio (4-y/2)∈𝓝 (k,A (b+a)) :=
   k2.preimage_mem_nhds (iIm (by rw[a1];dsimp[y];linarith))
 rw[nhds_prod_eq,Filter.mem_prod_iff] at O;obtain⟨hk,a8,hj,a7,V⟩:=O
 obtain⟨u,hc,r⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem a8
   ((cA m x).open_target.mem_nhds (mCT _ _)))
 obtain⟨q,hb,Q⟩:=Metric.mem_nhds_iff.mp a7;have a0:HasFDerivAt f A.toContinuousLinearMap 0:=hf.hasFDerivAt;have b7:=hasFDerivAt_iff_isLittleO.mp a0;have T:z2 (m:=m) x ⁻¹' (cA m x).source∈𝓝 (0:Md m) := (zj x).continuousAt.preimage_mem_nhds
     ((cA m x).open_source.mem_nhds (by rw[zO];exact mCS _ _))
 obtain⟨h0,k7,v⟩:=Metric.mem_nhds_iff.mp T
 have k8:=Asymptotics.isLittleO_iff.mp b7 (show (0:ℝ) < min (q/4) 1 by positivity)
 obtain⟨k3,b4,D⟩:=Metric.mem_nhds_iff.mp k8;let δ₀:ℝ:=min (min h0 k3) (u/(‖A.toContinuousLinearMap‖+2))
 have k4:0 < δ₀:=ltM (ltM k7 b4) (by positivity)
 refine⟨δ₀,k4,fun δ p=>?_⟩
 have N:δ < h0:=lLL p.2 ((mnL _ _).trans (mnL _ _));have h4:δ < k3:=lLL p.2 ((mnL _ _).trans (mnR _ _))
 have C:δ*(‖A.toContinuousLinearMap‖+2) < u:=by
   rw[← lt_div_iff₀ (by positivity)]
   exact lLL p.2 (mnR _ _)
 have h9:z2 (m:=m) x (δ•b)∈(cA m x).source :=
   v (by rw[mem_ball_zero_iff,nSm,rNa,aOp p.1,e,mul_one];exact N)
 have h8:z2 (m:=m) x (-δ•a)∈(cA m x).source :=
   v (by rw[mem_ball_zero_iff,nSm,rNa,abs_neg,aOp p.1,d,mul_one];exact N)
 have b6:‖f (δ•b)-k-A (δ•b)‖<=min (q/4) 1*δ:=by
   have k1:δ•b∈ball (0:Md m) k3:=by rw[mem_ball_zero_iff,nSm,rNa,aOp p.1,e,mul_one];exact h4
   have h:‖f (δ•b)-f 0-A (δ•b-0)‖<=min (q/4) 1*‖δ•b-0‖:=D k1;simpa[f,k,zO,nSm,rNa,aOp p.1,e] using h
 have b5:‖f (-δ•a)-k-A (-δ•a)‖<=min (q/4) 1*δ:=by
   have k1:-δ•a∈ball (0:Md m) k3:=by rw[mem_ball_zero_iff,nSm,rNa,abs_neg,aOp p.1,d,mul_one];exact h4
   have h:‖f (-δ•a)-f 0-A (-δ•a-0)‖<=min (q/4) 1*‖-δ•a-0‖:=D k1;simpa[f,k,zO,nSm,rNa,abs_neg,aOp p.1,d] using h
 let o:=f (δ•b);let l:=f (-δ•a)
 let c:ℝ->Md m:=fun s=>(1-s)•l+s•o
 let σ:ℝ->M:=fun s=>(cA m x).symm (c s)
 have t:∀ s∈Icc (0:ℝ) 1,c s∈ball k u:=by
   intro s W
   have h6:‖o-k‖ < u:=by
     have K:‖o-k‖<=‖o-k-A (δ•b)‖+‖A (δ•b)‖:=by simpa[sub_add_cancel] using nAl (o-k-A (δ•b)) (A (δ•b))
     have R:‖A (δ•b)‖<=‖A.toContinuousLinearMap‖*δ:=by simpa[nSm,rNa,aOp p.1,e] using A.toContinuousLinearMap.le_opNorm (δ•b)
     have b1:min (q/4) 1*δ<=1*δ:=mlR (mnR _ _) p.1.le;dsimp only[o] at K ⊢;linarith[b6,K,R,b1,C,p.1]
   have h5:‖l-k‖ < u:=by
     have K:‖l-k‖<=‖l-k-A (-δ•a)‖+‖A (-δ•a)‖:=by simpa[sub_add_cancel] using nAl (l-k-A (-δ•a)) (A (-δ•a))
     have R:‖A (-δ•a)‖<=‖A.toContinuousLinearMap‖*δ:=by
       simpa[nSm,rNa,abs_neg,aOp p.1,d] using
         A.toContinuousLinearMap.le_opNorm (-δ•a)
     have b1:min (q/4) 1*δ<=1*δ:=mlR (mnR _ _) p.1.le;dsimp only[l] at K ⊢;linarith[b5,K,R,b1,C,p.1]
   rw[mem_ball,dEn]
   have k5:c s-k=(1-s)•(l-k)+s•(o-k):=by simp only[c,smul_sub,sub_smul,one_smul];abel
   rw[k5]
   calc ‖(1-s)•(l-k)+s•(o-k)‖
       ≤ ‖(1-s)•(l-k)‖+‖s•(o-k)‖:=nAl _ _
     _=(1-s)*‖l-k‖+s*‖o-k‖:=by rw[nSm,nSm,rNa,rNa, aOn (sub_nonneg.mpr W.2),aOn W.1]
     _ < (1-s)*u+s*u:=by
         rcases W.1.eq_or_lt with rfl | hsp
         · simp[h5]
         · rcases W.2.eq_or_lt with rfl | hs1
           · simp[h6]
           · nlinarith[h6,h5]
     _=u:=by ring
 have h7:δ⁻¹•(o-l)∈ball (A (b+a)) q:=by
   rw[mem_ball,dEn];have a4:δ⁻¹•(o-l)-A (b+a) =
       δ⁻¹•((o-k-A (δ•b))-(l-k-A (-δ•a))):=by
     have K:A (δ•b)=δ•A b:=map_smul A δ b;have R:A (-δ•a)=(-δ)•A a:=map_smul A (-δ) a;rw[map_add,K,R]
     simp only[smul_sub,smul_smul,inv_mul_cancel₀ p.1.ne',one_smul, show δ⁻¹*(-δ)=-1 by field_simp [p.1.ne'],neg_one_smul]
     abel
   rw[a4,nSm,rNa,abs_inv,aOp p.1]
   calc δ⁻¹*‖(o-k-A (δ•b))-(l-k-A (-δ•a))‖
       ≤ δ⁻¹*(‖o-k-A (δ•b)‖+‖l-k-A (-δ•a)‖) := mlL (nSl _ _) (inv_nonneg.mpr p.1.le)
     _<=δ⁻¹*(min (q/4) 1*δ+min (q/4) 1*δ) := mlL (aLa b6 b5) (inv_nonneg.mpr p.1.le)
     _=2*min (q/4) 1:=by field_simp [p.1.ne'];ring
     _<=2*(q/4):=mlL (mnL _ _) zero_le_two
     _ < q:=by linarith
 have S:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 m) 1 σ (Icc 0 1):=by
   have a6:ContDiffOn ℝ 1 c (Icc 0 1) := ((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const).add (contDiffOn_id.smul contDiffOn_const)
   exact ((cMS (n:=∞) (x:=x)).of_le (by simp)).comp
     (contMDiffOn_iff_contDiffOn.mpr a6) fun s W=>(r (t s W)).2
 have b3:σ 0=z2 (m:=m) x (-δ•a):=by dsimp only[σ,c,l,f];simp only[sub_zero,one_smul,zero_smul,add_zero,Function.comp_apply];exact (cA m x).left_inv h8
 have b2:σ 1=z2 (m:=m) x (δ•b):=by dsimp only[σ,c,o,f];simp only[sub_self,zero_smul,one_smul,zero_add,Function.comp_apply];exact (cA m x).left_inv h9
 have P:∀ s∈Icc (0:ℝ) 1,
     ‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc 0 1) s 1‖<=Real.sqrt (4-y/2)*δ:=by
   intro s W;have w:c s∈(cA m x).target:=(r (t s W)).2;have h3:σ s∈(cA m x).source:=(cA m x).map_target w
   have a5:HasDerivWithinAt (cA m x∘σ) (o-l) (Icc 0 1) s:=by
     have b9:HasDerivWithinAt c (o-l) (Icc 0 1) s:=by
       have K:=((hasDerivWithinAt_const s (Icc 0 1) (1:ℝ)).fun_sub (hasDerivWithinAt_id s (Icc 0 1))).smul_const l;have R:=(hasDerivWithinAt_id s (Icc 0 1)).smul_const o;simpa[c,sub_eq_add_neg,add_comm] using K.fun_add R
     exact b9.congr (fun τ ha=>(cA m x).right_inv (r (t τ ha)).2)
       ((cA m x).right_inv w)
   have a2:=zo zLt W x S.continuousOn h3 a5;rw[show cA m x (σ s)=c s from (cA m x).right_inv w] at a2;have b0:B (c s,δ⁻¹•(o-l)) < 4-y/2 := V ⟨(r (t s W)).1,Q h7⟩;have k6:∑ i,∑ j,chartMetric m x (c s) i j*(o-l) i*(o-l) j =
       B (c s,δ⁻¹•(o-l))*δ ^ 2:=by
     simp only[B,pSa,sEm,sMl]
     refine sCg rfl fun i _=>sCg rfl fun j _=>?_
     field_simp [p.1.ne']
   rw[k6] at a2
   have k9:‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc 0 1) s 1‖ ^ 2<=(Real.sqrt (4-y/2)*δ) ^ 2:=by
     rw[a2,mul_pow,rSq2 (by dsimp[y];linarith[qNn ‖b+a‖])]
     exact mlR b0.le (qNn δ)
   exact (sq_le_sq₀ (nNn _) (mNn (rSn _) p.1.le)).mp k9
 have J:edist (z2 (m:=m) x (-δ•a)) (z2 (m:=m) x (δ•b)) ≤
     ENNReal.ofReal (Real.sqrt (4-y/2)*δ):=by
   rw[IsRiemannianManifold.out (I:=𝓡 m)];refine (Manifold.riemannianEDist_le_pathELength S b3 b2 zero_le_one).trans ?_
   rw[Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
   calc ∫⁻ s in Icc (0:ℝ) 1,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc 0 1) s 1‖ₑ
       ≤ ∫⁻ _ in Icc (0:ℝ) 1,ENNReal.ofReal (Real.sqrt (4-y/2)*δ):=by
         refine MeasureTheory.setLIntegral_mono' mIc fun s W=>?_
         rw[← ofReal_norm];exact oRl (P s W)
     _=ENNReal.ofReal (Real.sqrt (4-y/2)*δ):=by rw[sLc,Real.volume_Icc,sub_zero,oR1,mul_one]
 rw[edist_dist,ENNReal.ofReal_le_ofReal_iff (mNn (rSn _) p.1.le)] at J
 have U:Real.sqrt (4-y/2) < 2:=by rw[Real.sqrt_lt' zero_lt_two];linarith
 exact J.trans_lt (mLtR U p.1)
lemma qB [NeZero m] (q x:M) : ∃ v:Md m,‖v‖=dist q x/\z2 (m:=m) q v=x:=by
 by_cases hxq:x=q
 · exact⟨0,by simp[hxq],by rw[zO,hxq]⟩
 let d:ℝ:=dist q x;have h4:0 < d:=dist_pos.mpr (Ne.symm hxq);have r:∀ z:M,z≠x->∃ g > 0,∃ u:Md m,‖u‖=1 ∧
     g < dist z x/\dist (z2 (m:=m) z (g•u)) x=dist z x-g:=by
   intro z k7;obtain⟨ε,b3,_,_,_,h8⟩:=qt (m:=m) z;let g:ℝ:=min (ε/2) (dist z x/2);have c:0 < g:=ltM (hPs b3) (hPs (dist_pos.mpr k7));have P:g < ε:=lEL (mnL _ _) (half_lt_self b3);have C:g < dist z x:=lEL (mnR _ _) (half_lt_self (dist_pos.mpr k7));have y:Metric.sphere z g=z2 (m:=m) z '' sphere (0:Md m) g := (h8 g ⟨c,P⟩).2
   have h7:IsCompact (Metric.sphere z g):=by rw[y];exact (isCompact_sphere (0:Md m) g).image (zj z)
   have k1:(Metric.sphere z g).Nonempty:=by
     rw[y];let e0:Md m:=eS ⟨0,Nat.pos_of_ne_zero (NeZero.ne m)⟩ (1:ℝ)
     have b9:‖e0‖=1:=by simp[e0]
     exact⟨z2 (m:=m) z (g•e0),g•e0,by
       rw[mem_sphere_zero_iff_norm,nSm,rNa,aOp c,b9,mul_one],rfl⟩
   obtain⟨k,l,Q⟩:=h7.exists_isMinOn k1 (continuous_id.dist continuous_const).continuousOn;have R:k∈z2 (m:=m) z '' sphere (0:Md m) g:=y ▸ l;obtain⟨w,k8,a6⟩:=R;have b7:‖w‖=g:=mem_sphere_zero_iff_norm.mp k8;let u:Md m:=g⁻¹•w
   have hu:‖u‖=1:=by rw[nSm,rNa,abs_inv,aOp c,b7,inv_mul_cancel₀ c.ne']
   have b6:g•u=w:=by simp[u,smul_smul,mul_inv_cancel₀ c.ne']
   refine⟨g,c,u,hu,C,?_⟩
   rw[b6,a6]
   refine lAn ?_ (by
     have a5:=dTr z k x
     have hd:dist z k=g:=by simpa[dCm] using mem_sphere.mp l
     linarith)
   by_contra hgt
   push Not at hgt
   have b8:Manifold.riemannianEDist (𝓡 m) z x < ENNReal.ofReal (g+dist k x):=by
     rw[← IsRiemannianManifold.out (I:=𝓡 m),edist_dist]
     exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
   obtain⟨γ,a4,a3,J,k3⟩:=Manifold.exists_lt_of_riemannianEDist_lt b8
   have k4:ContinuousOn (fun t=>dist z (γ t)) (Icc 0 1) := (continuous_const.dist continuous_id).continuousOn.comp J.continuousOn (mapsTo_univ _ _)
   have k6:g∈Icc (dist z (γ 0)) (dist z (γ 1)):=⟨by simp[a4,c.le],by rw[a3];exact C.le⟩
   obtain⟨D,b,o⟩:=intermediate_value_Icc zero_le_one k4 k6
   have h6:γ D∈Metric.sphere z g:=by rw[mem_sphere,dCm];exact o
   have b0:ENNReal.ofReal g<=Manifold.pathELength (𝓡 m) γ 0 D:=by
     rw[← o,← edist_dist,IsRiemannianManifold.out (I:=𝓡 m),← a4];exact Manifold.riemannianEDist_le_pathELength (J.mono (Icc_subset_Icc_right b.2))
       rfl rfl b.1
   have a9:ENNReal.ofReal (dist k x)<=Manifold.pathELength (𝓡 m) γ D 1:=by
     have b4:dist k x<=dist (γ D) x:=Q h6;refine (oRl b4).trans ?_
     rw[← edist_dist,IsRiemannianManifold.out (I:=𝓡 m),← a3];exact Manifold.riemannianEDist_le_pathELength (J.mono (Icc_subset_Icc_left b.1))
       rfl rfl b.2
   have k0:ENNReal.ofReal (g+dist k x)<=Manifold.pathELength (𝓡 m) γ 0 1:=by rw[oRa c.le dNn2,← Manifold.pathELength_add b.1 b.2];exact aLa b0 a9
   exact not_lt.mpr k0 k3
 obtain⟨b5,j,u,hu,N,O⟩:=r q (Ne.symm hxq);let A:Set ℝ:={t∈Icc (0:ℝ) d | dist (z2 (m:=m) q (t•u)) x=d-t}
 have hb:(0:ℝ)∈A:=⟨⟨lRf,h4.le⟩,by simp[zO,d]⟩
 have V:IsClosed A:=by
   have b2:Continuous (fun t:ℝ=>dist (z2 (m:=m) q (t•u)) x-(d-t)) := (((zj q).comp (continuous_id.smul continuous_const)).dist continuous_const).sub
       (continuous_const.sub continuous_id)
   have b1:A=Icc (0:ℝ) d∩(fun t:ℝ=>dist (z2 (m:=m) q (t•u)) x-(d-t)) ⁻¹' {0}:=by ext t;simp[A,sub_eq_zero]
   rw[b1];exact isClosed_Icc.inter (isClosed_singleton.preimage b2)
 let T:ℝ:=sSup A
 have e:T∈A:=V.csSup_mem ⟨0,hb⟩ ⟨d,fun _ h=>h.1.2⟩
 have a1:0 < T:=lLL j (le_csSup ⟨d,fun _ h=>h.1.2⟩
   ⟨⟨j.le,N.le⟩,O⟩)
 have k5:T=d:=by
   by_contra hne
   have ha:T < d:=lt_of_le_of_ne e.1.2 hne;let z:=z2 (m:=m) q (T•u)
   have k7:z≠x:=fun b1=>by
     have:=e.2;rw[show z2 (m:=m) q (T•u)=x from b1,dist_self] at this;linarith
   obtain⟨f,h5,a,W,h9,K⟩:=r z k7;obtain⟨B,a7,h3⟩:=yU q hu T
   have a8:B=a:=by
     by_contra hne_u
     obtain⟨a2,p,k9⟩:=yK z W a7 (Ne.symm hne_u);let s:=min (a2/2) (min T f);have a0:0 < s:=ltM (hPs p) (ltM a1 h5);have L:s < a2:=lEL (mnL _ _) (half_lt_self p);have k2:s<=T:=(mnR _ _).trans (mnL _ _);have S:s<=f:=(mnR _ _).trans (mnR _ _);have hc:=k9 s ⟨a0,L⟩
     have h1:dist q (z2 (m:=m) z (-s•B))<=T-s:=by
       rw[← h3 (-s),show T+-s=T-s by ring]
       calc dist q (z2 (m:=m) q ((T-s)•u))
           ≤ ‖(T-s)•u‖:=y1 q _
         _=T-s:=by rw[nSm,rNa,aOn (sub_nonneg.mpr k2),hu,mul_one]
     have h2:dist (z2 (m:=m) z (s•a)) (z2 (m:=m) z (f•a))<=f-s:=by
       have h:=zQ z a s f;rwa [W,one_mul,aOn (sub_nonneg.mpr S)] at h
     have a5:d<=dist q (z2 (m:=m) z (-s•B)) + dist (z2 (m:=m) z (-s•B)) (z2 (m:=m) z (s•a)) + dist (z2 (m:=m) z (s•a)) (z2 (m:=m) z (f•a)) +
         dist (z2 (m:=m) z (f•a)) x:=by
       calc d=dist q x:=rfl
         _<=dist q (z2 (m:=m) z (f•a))+dist (z2 (m:=m) z (f•a)) x := dTr _ _ _
         _<=(dist q (z2 (m:=m) z (s•a)) + dist (z2 (m:=m) z (s•a)) (z2 (m:=m) z (f•a))) + dist (z2 (m:=m) z (f•a)) x:=by gcongr;exact dTr _ _ _
         _<=((dist q (z2 (m:=m) z (-s•B)) + dist (z2 (m:=m) z (-s•B)) (z2 (m:=m) z (s•a))) + dist (z2 (m:=m) z (s•a)) (z2 (m:=m) z (f•a))) + dist (z2 (m:=m) z (f•a)) x:=by gcongr;exact dTr _ _ _
     rw[K,e.2] at a5;linarith
   have U:T+f∈A:=by
     refine⟨⟨by linarith,by rw[e.2] at h9;linarith⟩,?_⟩
     rw[h3 f,a8,K,e.2];ring
   exact not_lt.mpr (le_csSup ⟨d,fun _ h=>h.1.2⟩ U) (by linarith)
 refine⟨d•u,?_,?_⟩
 · rw[nSm,rNa,aOp h4,hu,mul_one]
 · have h0:=e.2;rw[k5,sub_self,dist_eq_zero] at h0;exact h0
lemma qd [NeZero m] (q:M) (R:ℝ) : IsCompact (Metric.closedBall q R):=by
 by_cases hR:R < 0
 · rw[Metric.closedBall_eq_empty.mpr hR];exact isCompact_empty
 push Not at hR
 have c:Metric.closedBall q R=z2 (m:=m) q '' Metric.closedBall (0:Md m) R:=by
   ext x;constructor
   · intro d;obtain⟨v,a,b⟩:=qB (m:=m) q x
     exact⟨v,by rw[mem_closedBall_zero_iff,a,dCm];exact mem_closedBall.mp d,b⟩
   · rintro ⟨v,hv,rfl⟩
     rw[mem_closedBall,dCm];exact (y1 q v).trans (mem_closedBall_zero_iff.mp hv)
 rw[c];exact (isCompact_closedBall (0:Md m) R).image (zj q)
lemma yN [NeZero m] [ConnectedSpace M] [NoncompactSpace M] (p:M) {r:ℝ} (a:0<=r):∃ q:M,dist p q=r:=by
 have b:∃ x:M,r<=dist p x:=by
  by_contra h
  push Not at h
  have c:(univ:Set M)=Metric.closedBall p r:=by ext x;simp[iCb,dCm,(h x).le]
  have g:IsCompact (univ:Set M):=c ▸ qd (m:=m) p r;exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp g)
 obtain⟨x,j⟩:=b
 have d:Continuous (fun y:M=>dist p y):=continuous_const.dist continuous_id
 have f:r∈Set.range (fun y:M=>dist p y):=by
  have e:=isConnected_range d
  exact e.Icc_subset ⟨p,by simp⟩ ⟨x,rfl⟩ ⟨a,j⟩
 exact f
lemma qD
   {M:Type} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M]
   [CSp (Md 1) M] [IMn (𝓡 1) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 1) x)]
   [ICRB (𝓡 1) ∞ (Md 1) (fun x:M=>TSp (𝓡 1) x)]
   [IRM (𝓡 1) M]
   (p:M) (R:ℝ) (a:0 < R) :
   ∃ c > 0,∀ r > R,ENNReal.ofReal c<=OMA.S_mo_77558.hypersurfaceArea 0 (frontier (Metric.ball p r)):=by
 classical
 letI:MeasurableSpace M:=borel M
 haveI:BorelSpace M:=⟨rfl⟩
 refine⟨1/2,by norm_num,fun r u=>?_⟩
 have f:0 < r:=a.trans u
 obtain⟨q,v⟩:=yN (m:=1) p (r:=2*r) (by linarith)
 have h:(frontier (Metric.ball p r)).Nonempty:=by
   have b:p∈Metric.ball p r:=Metric.mem_ball_self f
   have g:q ∉ Metric.ball p r:=by rw[iBl,dCm,v];linarith
   by_contra hemp
   rw[Set.not_nonempty_iff_eq_empty] at hemp
   have d:IsClosed (Metric.ball p r):=by
     rw[← closure_subset_iff_isClosed];intro z s
     by_contra hnot
     have l:z∈frontier (Metric.ball p r):=⟨s,by rwa [Metric.isOpen_ball.interior_eq]⟩
     rw[hemp] at l;exact l
   have e:IsClopen (Metric.ball p r):=⟨d,iOb⟩
   rcases isClopen_iff.mp e with h0 | huniv
   · rw[h0] at b;exact b
   · exact g (by rw[huniv];trivial)
 obtain⟨y,t⟩:=h;simp only[OMA.S_mo_77558.hypersurfaceArea,Nat.cast_zero]
 have j:MeasureTheory.volume (Metric.closedBall (0:OMA.S_mo_77558.Model 0) (1/2))=1:=by
   have o:Metric.closedBall (0:OMA.S_mo_77558.Model 0) (1/2)=univ:=by ext x;simp[Subsingleton.elim x 0]
   rw[o];have w:(MeasureTheory.volume:MeasureTheory.Measure (OMA.S_mo_77558.Model 0)) univ =
       (MeasureTheory.volume:MeasureTheory.Measure (Fin 0->ℝ)) univ:=by
     simpa using ((PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
       MeasurableSet.univ.nullMeasurableSet).symm
   rw[w]
   change (MeasureTheory.Measure.pi fun _:Fin 0=>(MeasureTheory.volume:MeasureTheory.Measure ℝ)) univ=1
   rw[MeasureTheory.Measure.pi_univ];simp
 rw[j,one_mul]
 have k:(1:ℝ≥0∞)<=MeasureTheory.Measure.hausdorffMeasure (0:ℝ) (frontier (Metric.ball p r)):=by
   calc (1:ℝ≥0∞)=MeasureTheory.Measure.hausdorffMeasure (0:ℝ) ({y} : Set M):=by
         rw[MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
     _<=MeasureTheory.Measure.hausdorffMeasure (0:ℝ) (frontier (Metric.ball p r)) := mMn (Set.singleton_subset_iff.mpr t)
 exact (ENNReal.ofReal_le_one.mpr (by norm_num)).trans k
end NormalAndHopfRinow
section CutLocusAndFDerivCont
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
def zG (q:M) (u:Md m) (t:ℝ):Prop := dist q (z2 (m:=m) q (t•u))=t
def zH (q:M) (u:Md m) (t:ℝ):Prop := 0 < t/\∃ k:ℕ,zG q u (t+1/((k:ℝ)+1))
def zA (q:M):Set (Md m) :=
 {v:Md m | v≠0/\zH q (‖v‖⁻¹•v) ‖v‖}
def zV (q:M):Set (Md m) :=
 {v:Md m | v≠0/\zG q (‖v‖⁻¹•v) ‖v‖/\¬ zH q (‖v‖⁻¹•v) ‖v‖}
lemma yb {q:M} {u:Md m} (b:‖u‖=1) {s t:ℝ} (d:0<=s) (a:s<=t) (c:zG q u t):zG q u s:=by
 refine lAn ?_ ?_
 · calc dist q (z2 (m:=m) q (s•u))
       ≤ ‖s•u‖:=y1 q _
     _=s:=by rw[nSm,rNa,aOn d,b,mul_one]
 · have f:=dTr q (z2 (m:=m) q (s•u)) (z2 (m:=m) q (t•u));have e:=zQ q u s t;rw[b,one_mul,aOn (sub_nonneg.mpr a)] at e;rw[zG] at c;linarith
lemma zB {q:M} {u:Md m} (a:‖u‖=1) {t:ℝ} (b:zH q u t):zG q u t:=by
 obtain⟨c,k,d⟩:=b
 exact yb a c.le (by linarith[show (0:ℝ) < 1/((k:ℝ)+1) by positivity]) d
lemma qh (q:M):Set.InjOn (z2 (m:=m) q) (zA q):=by
 intro A t y C h5;let a:=‖A‖;let b:=a⁻¹•A;let o:=‖y‖;let d:=o⁻¹•y;have c:0 < a:=norm_pos_iff.mpr t.1;have e:0 < o:=norm_pos_iff.mpr C.1
 have v:‖b‖=1:=by rw[nSm,rNa,abs_inv,aOp c,inv_mul_cancel₀ c.ne']
 have u:‖d‖=1:=by rw[nSm,rNa,abs_inv,aOp e,inv_mul_cancel₀ e.ne']
 have g:a•b=A:=by simp[b,smul_smul,mul_inv_cancel₀ c.ne']
 have f:o•d=y:=by simp[d,smul_smul,mul_inv_cancel₀ e.ne']
 have N:zG q b a:=zB v t.2;have L:zG q d o:=zB u C.2
 have D:a=o:=by rw[← N,← L,g,f,h5]
 obtain⟨_,k,hk⟩:=t.2;let T:=a+1/((k:ℝ)+1)
 have h4:a < T:=by dsimp[T];linarith[show (0:ℝ) < 1/((k:ℝ)+1) by positivity]
 let z:=z2 (m:=m) q (a•b)
 have B:z2 (m:=m) q (a•d)=z:=by rw[D,f,← h5,← g]
 obtain⟨j,U,x⟩:=yU q v a;obtain⟨l,S,w⟩:=yU q u a
 have V:j=l:=by
   by_contra hne
   obtain⟨R,J,P⟩:=yK z U S hne;let s:=min (R/2) (min a (T-a));have Q:0 < s:=ltM (hPs J) (ltM c (sub_pos.mpr h4));have p:s < R:=lEL (mnL _ _) (half_lt_self J);have r:s<=a:=(mnR _ _).trans (mnL _ _);have h0:s<=T-a:=(mnR _ _).trans (mnR _ _);have h7:=P s ⟨Q,p⟩
   have h1:dist q (z2 (m:=m) z (-s•l))<=a-s:=by
     have K:=w (-s);rw[B] at K
     rw[← K,show a+-s=a-s by ring]
     calc dist q (z2 (m:=m) q ((a-s)•d))
         ≤ ‖(a-s)•d‖:=y1 q _
       _=a-s:=by rw[nSm,rNa,aOn (sub_nonneg.mpr r),u,mul_one]
   have h2:dist (z2 (m:=m) z (s•j)) (z2 (m:=m) q (T•b))<=T-a-s:=by
     rw[← x s];have h:=zQ q b (a+s) T
     rw[v,one_mul,aOn (by linarith)] at h
     simpa[sub_add_eq_sub_sub] using h
   have h6:dist q (z2 (m:=m) q (T•b)) ≤
       dist q (z2 (m:=m) z (-s•l)) +
       dist (z2 (m:=m) z (-s•l)) (z2 (m:=m) z (s•j)) +
       dist (z2 (m:=m) z (s•j)) (z2 (m:=m) q (T•b)):=by
     calc dist q (z2 (m:=m) q (T•b))
         ≤ dist q (z2 (m:=m) z (s•j)) + dist (z2 (m:=m) z (s•j)) (z2 (m:=m) q (T•b)):=dTr _ _ _
       _<=(dist q (z2 (m:=m) z (-s•l)) + dist (z2 (m:=m) z (-s•l)) (z2 (m:=m) z (s•j))) +
           dist (z2 (m:=m) z (s•j)) (z2 (m:=m) q (T•b)):=by gcongr;exact dTr _ _ _
   have h8:dist q (z2 (m:=m) q (T•b))=T:=hk;linarith
 have O:∀ τ:ℝ,z1 (m:=m) q (z0 q b) τ =
     z1 (m:=m) q (z0 q d) τ:=by
   intro τ
   rw[← zr,← zr,show τ=a+(τ-a) by ring,x,w,B,V]
 have h3:z0 q b=z0 q d:=by
   rw[← (zd q (z0 q b)).deriv, ← (zd q (z0 q d)).deriv, show z1 (m:=m) q (z0 q b)=z1 (m:=m) q (z0 q d) from
       funext O]
 have W:b=d:=(z0 q).injective h3;rw[← g,← f,D,W]
lemma yO [NeZero m] (q x:M) : x∈z2 (m:=m) q '' ({0}∪zA q∪zV q):=by
 obtain⟨v,a,b⟩:=qB (m:=m) q x;refine⟨v,?_,b⟩
 by_cases hv0:v=0
 · exact Or.inl (Or.inl hv0)
 have c:zG q (‖v‖⁻¹•v) ‖v‖:=by rw[zG,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0),one_smul,b,a]
 by_cases hstr:zH q (‖v‖⁻¹•v) ‖v‖
 · exact Or.inl (Or.inr ⟨hv0,hstr⟩)
 · exact Or.inr ⟨hv0,c,hstr⟩
lemma yv (q:M) (c:ℝ) : MeasurableSet {v:Md m | v≠0 ∧ dist q (z2 (m:=m) q ((‖v‖+c)•(‖v‖⁻¹•v)))=‖v‖+c}:=by
 have b:Measurable (fun v:Md m =>
   dist q (z2 (m:=m) q ((‖v‖+c)•(‖v‖⁻¹•v)))-(‖v‖+c)):=by
  refine Measurable.sub ?_ (continuous_norm.measurable.add measurable_const)
  refine (continuous_const.dist (zj q)).measurable.comp ?_
  exact (continuous_norm.measurable.add measurable_const).smul
   (continuous_norm.measurable.inv.smul measurable_id)
 have a:{v:Md m | v≠0 ∧
   dist q (z2 (m:=m) q ((‖v‖+c)•(‖v‖⁻¹•v)))=‖v‖+c} =
   ({0}ᶜ)∩(fun v:Md m =>
    dist q (z2 (m:=m) q ((‖v‖+c)•(‖v‖⁻¹•v)))-(‖v‖+c)) ⁻¹' {0}:=by
  ext v;simp[sub_eq_zero]
 rw[a];exact (measurableSet_singleton 0).compl.inter (b (measurableSet_singleton 0))
lemma zP (q:M):MeasurableSet (zA (m:=m) q):=by
 have a:zA (m:=m) q = ⋃ k:ℕ,{v:Md m | v≠0 ∧
   dist q (z2 (m:=m) q ((‖v‖+1/((k:ℝ)+1))•(‖v‖⁻¹•v))) =
    ‖v‖+1/((k:ℝ)+1)}:=by
  ext v;simp only[zA,zH,zG,Set.mem_setOf_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨hv0,_,k,hk⟩;exact⟨k,hv0,hk⟩
  · rintro ⟨k,hv0,hk⟩;exact⟨hv0,norm_pos_iff.mpr hv0,k,hk⟩
 rw[a]
 exact MeasurableSet.iUnion fun k=>yv q (1/((k:ℝ)+1))
lemma ys (q:M):MeasurableSet (zV (m:=m) q):=by
 have a:zV (m:=m) q =
   {v:Md m | v≠0 ∧
    dist q (z2 (m:=m) q ((‖v‖+0)•(‖v‖⁻¹•v)))=‖v‖+0} \ zA (m:=m) q:=by
  ext v;simp only[zV,zA,zG,Set.mem_diff,Set.mem_ofPred_eq,add_zero];tauto
 rw[a];exact (yv q 0).diff (zP q)
lemma yV {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] {U:Set E} (d:IsOpen U) {F:E->E} (e:ContDiffOn ℝ 1 F U)
   {a b:ℝ} (g:a<=b) {y₀:E} {Φ:E->ℝ->E} {L:E->ℝ->(E →L[ℝ] E)}
   (c:∃ δ₀ > 0,∀ x∈ball y₀ δ₀,Φ x a=x/\(∀ t∈Icc a b,Φ x t∈U) ∧
     (∀ t∈Icc a b,HasDerivWithinAt (Φ x) (F (Φ x t)) (Icc a b) t) ∧
     L x a=cId ℝ E ∧
     (∀ t∈Icc a b,HasDerivWithinAt (L x) ((fderiv ℝ F (Φ x t)).comp (L x t)) (Icc a b) t)) :
   ∀ t∈Icc a b,ContinuousAt (fun x=>L x t) y₀:=by
 obtain⟨δ₀,J,c⟩:=c;have k:y₀∈ball y₀ δ₀:=mem_ball_self J
 have q:ContinuousOn (Φ y₀) (Icc a b) := fun t p=>((c y₀ k).2.2.1 t p).continuousWithinAt
 have k2:IsCompact (Φ y₀ '' Icc a b):=isCompact_Icc.image_of_continuousOn q
 have a4:Φ y₀ '' Icc a b⊆U:=by rintro _ ⟨t,p,rfl⟩;exact (c y₀ k).2.1 t p
 obtain⟨ρ,Q,k6⟩:=k2.exists_thickening_subset_open d a4;let j:ℝ:=ρ/2;have o:0 < j:=hPs Q;let N:Set E:=cthickening j (Φ y₀ '' Icc a b);have O:N⊆U:=(cthickening_subset_thickening' Q (half_lt_self Q) _).trans k6;have k1:IsCompact N:=k2.cthickening
 have h6:∀ z∈U,DifferentiableAt ℝ F z:=fun z hz =>
   (e.differentiableOn one_ne_zero z hz).differentiableAt (d.mem_nhds hz)
 have T:ContinuousOn (fderiv ℝ F) U := (e.continuousOn_fderivWithin d.uniqueDiffOn lRf).congr fun z hz=>(fderivWithin_of_isOpen d hz).symm
 obtain⟨b5,b1⟩:=k1.exists_bound_of_continuousOn (T.mono O);let K:ℝ:=max b5 1;have A:0 < K:=lLL zLt (mxR _ _)
 have h8:∀ z∈N,‖fderiv ℝ F z‖<=K:=fun z hz=>(b1 z hz).trans (mxL _ _)
 have B:0 < Real.exp (K*(b-a)):=ePs _
 have y:ContinuousOn (L y₀) (Icc a b):=fun t p=>((c y₀ k).2.2.2.2 t p).continuousWithinAt
 obtain⟨b4,a9⟩:=isCompact_Icc.exists_bound_of_continuousOn y;let M:ℝ:=max b4 1;have b6:0 < M:=lLL zLt (mxR _ _)
 have b0:∀ t∈Icc a b,‖L y₀ t‖<=M:=fun t p=>(a9 t p).trans (mxL _ _)
 let V:ℝ:=min δ₀ (j/(2*Real.exp (K*(b-a))))
 have h4:0 < V:=ltM J (by positivity)
 have k8:∀ x∈ball y₀ V,∀ t∈Icc a b,‖Φ x t-Φ y₀ t‖<=‖x-y₀‖*Real.exp (K*(t-a)):=by
   intro x hx;have W:x∈ball y₀ δ₀:=lLL (mem_ball.mp hx) (mnL _ _)
   have k3:‖x-y₀‖ < j/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp hx) (mnR _ _)
   have R:ContinuousOn (Φ x) (Icc a b):=fun t p=>((c x W).2.2.1 t p).continuousWithinAt
   by_contra hnot
   push Not at hnot
   let S:Set ℝ:={t∈Icc a b | j<=‖Φ x t-Φ y₀ t‖}
   have a8:S.Nonempty:=by
     by_contra hS_emp
     rw[Set.not_nonempty_iff_eq_empty] at hS_emp
     have b9:∀ t∈Icc a b,‖Φ x t-Φ y₀ t‖ < j:=fun t p=>by
       by_contra hge;push Not at hge
       have:t∈S:=⟨p,hge⟩;rw[hS_emp] at this;exact this
     have C:=nGr
       (f:=fun t=>Φ x t-Φ y₀ t) (f':=fun t=>F (Φ x t)-F (Φ y₀ t)) (K:=K) (ε:=0)
       (R.sub q)
       (fun t p=>(((c x W).2.2.1 t ⟨p.1,p.2.le⟩).sub ((c y₀ k).2.2.1 t ⟨p.1,p.2.le⟩)).mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio b,iIm p.2,fun s hs=>⟨p.1.trans hs.2,(mem_Iio.mp hs.1).le⟩⟩))
       (by rw[(c x W).1,(c y₀ k).1])
       (fun t p=>by
         have w:closedBall (Φ y₀ t) j⊆N:=fun z hz =>
           mem_cthickening_of_dist_le z (Φ y₀ t) j _ (mem_image_of_mem _ ⟨p.1,p.2.le⟩) (mem_closedBall.mp hz)
         simpa using (convex_closedBall (Φ y₀ t) j).norm_image_sub_le_of_norm_fderiv_le
           (fun z hz=>h6 z (O (w hz))) (fun z hz=>h8 z (w hz))
           (mem_closedBall_self o.le) (mem_closedBall.mpr (by rw[dEn];exact (b9 t ⟨p.1,p.2.le⟩).le)))
     obtain⟨t,p,ha⟩:=hnot;have h1:=C t p;rw[gronwallBound_ε0] at h1;linarith
   have h7:IsClosed S := (R.sub q).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici;let h0:=sInf S
   have k0:BddBelow S:=⟨a,fun _ h=>h.1.1⟩
   have l:h0∈S:=h7.csInf_mem a8 k0
   have h5:∀ t∈Ico a h0,‖Φ x t-Φ y₀ t‖ < j:=fun t p=>by
     by_contra hge;push Not at hge
     exact not_lt.mpr (csInf_le k0 ⟨⟨p.1,p.2.le.trans l.1.2⟩,hge⟩) p.2
   have C:=nGr
     (f:=fun t=>Φ x t-Φ y₀ t) (f':=fun t=>F (Φ x t)-F (Φ y₀ t)) (K:=K) (ε:=0)
     ((R.sub q).mono (Icc_subset_Icc_right l.1.2))
     (fun t p=>(((c x W).2.2.1 t ⟨p.1,p.2.le.trans l.1.2⟩).sub
       ((c y₀ k).2.2.1 t ⟨p.1,p.2.le.trans l.1.2⟩)).mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio b,iIm (p.2.trans_le l.1.2),fun s hs=>⟨p.1.trans hs.2,(mem_Iio.mp hs.1).le⟩⟩))
     (by rw[(c x W).1,(c y₀ k).1])
     (fun t p=>by
       have w:closedBall (Φ y₀ t) j⊆N:=fun z hz =>
         mem_cthickening_of_dist_le z (Φ y₀ t) j _ (mem_image_of_mem _ ⟨p.1,p.2.le.trans l.1.2⟩) (mem_closedBall.mp hz)
       simpa using (convex_closedBall (Φ y₀ t) j).norm_image_sub_le_of_norm_fderiv_le
         (fun z hz=>h6 z (O (w hz))) (fun z hz=>h8 z (w hz))
         (mem_closedBall_self o.le) (mem_closedBall.mpr (by rw[dEn];exact (h5 t p).le)))
     h0 (right_mem_Icc.mpr l.1.1)
   rw[gronwallBound_ε0] at C
   have a7:‖x-y₀‖*Real.exp (K*(h0-a)) < j:=by
     calc ‖x-y₀‖*Real.exp (K*(h0-a))
         ≤ ‖x-y₀‖*Real.exp (K*(b-a)):=mlL (Real.exp_le_exp.mpr
           (mlL (sub_le_sub_right l.1.2 a) A.le)) (nNn _)
       _ < (j/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)):=mLtR k3 B
       _=j/2:=by field_simp [B.ne']
       _ < j:=half_lt_self o
   linarith[l.2]
 intro h2 k7;rw[Metric.continuousAt_iff];intro ε b8;let P:ℝ:=M*Real.exp (K*(b-a))/K
 have a0:0 < P:=by positivity
 let u:ℝ:=ε/(2*P)
 have D:0 < u:=by positivity
 have b3:=k1.uniformContinuousOn_of_continuous (T.mono O);rw[Metric.uniformContinuousOn_iff] at b3;obtain⟨η,b2,b7⟩:=b3 u D;let k5:ℝ:=min V (η/Real.exp (K*(b-a)))
 have h3:0 < k5:=ltM h4 (by positivity)
 refine⟨k5,h3,fun x hx=>?_⟩
 have a2:x∈ball y₀ V:=lLL (mem_ball.mp hx) (mnL _ _);have W:x∈ball y₀ δ₀:=lLL (mem_ball.mp a2) (mnL _ _)
 have a5:‖x-y₀‖*Real.exp (K*(b-a)) < η:=by rw[← lt_div_iff₀ B,← dEn];exact lLL (mem_ball.mp hx) (mnR _ _)
 have k4:ContinuousOn (L x) (Icc a b):=fun t p=>((c x W).2.2.2.2 t p).continuousWithinAt
 have C:=nGr
   (f:=fun t=>L x t-L y₀ t)
   (f':=fun t=>(fderiv ℝ F (Φ x t)).comp (L x t)-(fderiv ℝ F (Φ y₀ t)).comp (L y₀ t))
   (δ:=0) (K:=K) (ε:=u*M) (a:=a) (b:=b)
   (k4.sub y)
   (fun t p=>(((c x W).2.2.2.2 t ⟨p.1,p.2.le⟩).sub
     ((c y₀ k).2.2.2.2 t ⟨p.1,p.2.le⟩)).mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Iio b,iIm p.2,fun s hs=>⟨p.1.trans hs.2,(mem_Iio.mp hs.1).le⟩⟩))
   (by simp[(c x W).2.2.2.1,(c y₀ k).2.2.2.1])
   (fun t p=>by
     have r:t∈Icc a b:=⟨p.1,p.2.le⟩
     have k9:dist (Φ x t) (Φ y₀ t) < η:=by
       rw[dEn]
       calc ‖Φ x t-Φ y₀ t‖
           ≤ ‖x-y₀‖*Real.exp (K*(t-a)):=k8 x a2 t r
         _<=‖x-y₀‖*Real.exp (K*(b-a)):=mlL (Real.exp_le_exp.mpr
             (mlL (sub_le_sub_right r.2 a) A.le)) (nNn _)
         _ < η:=a5
     have h9:Φ x t∈N:=mem_cthickening_of_dist_le (Φ x t) (Φ y₀ t) j _ (mem_image_of_mem _ r) (by
       rw[dEn]
       have a6:‖x-y₀‖ < j/(2*Real.exp (K*(b-a))):=by rw[← dEn];exact lLL (mem_ball.mp a2) (mnR _ _)
       calc ‖Φ x t-Φ y₀ t‖<=‖x-y₀‖*Real.exp (K*(t-a)):=k8 x a2 t r
         _<=‖x-y₀‖*Real.exp (K*(b-a)):=mlL (Real.exp_le_exp.mpr
             (mlL (sub_le_sub_right r.2 a) A.le)) (nNn _)
         _<=(j/(2*Real.exp (K*(b-a))))*Real.exp (K*(b-a)) := mlR a6.le B.le
         _=j/2:=by field_simp [B.ne']
         _<=j:=half_le_self o.le)
     have a1:Φ y₀ t∈N:=mem_cthickening_of_dist_le (Φ y₀ t) (Φ y₀ t) j _ (mem_image_of_mem _ r) (by
       rw[dist_self];exact o.le)
     have a3:(fderiv ℝ F (Φ x t)).comp (L x t)-(fderiv ℝ F (Φ y₀ t)).comp (L y₀ t) = (fderiv ℝ F (Φ x t)).comp (L x t-L y₀ t) +
         (fderiv ℝ F (Φ x t)-fderiv ℝ F (Φ y₀ t)).comp (L y₀ t):=by
       ext v;simp[sub_eq_add_neg]
     rw[a3]
     calc ‖(fderiv ℝ F (Φ x t)).comp (L x t-L y₀ t) +
             (fderiv ℝ F (Φ x t)-fderiv ℝ F (Φ y₀ t)).comp (L y₀ t)‖
         ≤ ‖(fderiv ℝ F (Φ x t)).comp (L x t-L y₀ t)‖ + ‖(fderiv ℝ F (Φ x t)-fderiv ℝ F (Φ y₀ t)).comp (L y₀ t)‖:=nAl _ _
       _<=‖fderiv ℝ F (Φ x t)‖*‖L x t-L y₀ t‖ + ‖fderiv ℝ F (Φ x t)-fderiv ℝ F (Φ y₀ t)‖*‖L y₀ t‖ := aLa (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
       _<=K*‖L x t-L y₀ t‖+u*M:=aLa
           (mlR (h8 _ h9) (nNn _))
           (mul_le_mul (by rw[← dEn];exact (b7 _ h9 _ a1 k9).le)
             (b0 t r) (nNn _) D.le))
   h2 k7
 rw[gronwallBound_of_K_ne_0 A.ne'] at C;rw[dEn]
 calc ‖L x h2-L y₀ h2‖
     ≤ 0*Real.exp (K*(h2-a))+u*M/K*(Real.exp (K*(h2-a))-1):=C
   _<=u*M/K*Real.exp (K*(b-a)):=by
       rw[zero_mul,zero_add];gcongr
       linarith[Real.exp_le_exp.mpr (mlL (sub_le_sub_right k7.2 a) A.le)]
   _=u*P:=by dsimp[P];ring
   _=ε/2:=by dsimp[u];field_simp [a0.ne']
   _ < ε:=half_lt_self b8
lemma yC {p:M} {a b:ℝ} (e:a<=b) {y₀:Md m × Md m}
  (d:∀ t∈Icc a b,z9 (m:=m) p a y₀ t∈(cA m p).source)
  (c:y₀.1∈(cA m p).target) :
  let Φ:(Md m × Md m)->ℝ->Md m × Md m:=fun y t =>
   (cA m p (z9 (m:=m) p a y t),deriv (cA m p∘z9 (m:=m) p a y) t)
  ∀ t∈Icc a b,ContinuousAt (fun y=>fderiv ℝ (fun z=>Φ z t) y) y₀:=by
 intro Φ;obtain⟨s,q,u,_,_,_,_⟩:=zl e d c;obtain⟨o,l,r⟩:=Metric.isOpen_iff.mp (cA m p).open_target y₀.1 c;let x:=min s o;have k:0 < x:=ltM q l
 have g:∀ y∈ball y₀ x,y.1∈(cA m p).target:=fun y j =>
  r (lEL (norm_fst_le (y-y₀)) (lLL (mem_ball.mp j) (mnR _ _)))
 have f:∀ y∈ball y₀ x,∀ t∈Icc a b,z9 (m:=m) p a y t∈(cA m p).source := fun y j=>u y (lLL (mem_ball.mp j) (mnL _ _))
 classical
 let L:(Md m × Md m)->ℝ->((Md m × Md m) →L[ℝ] (Md m × Md m)):=fun y =>
  if j:y∈ball y₀ x then
   (zl e (f y j) (g y j)).choose_spec.2.2.choose
  else fun _=>cId ℝ _
 have h:∀ y∈ball y₀ x, L y a=cId ℝ (Md m × Md m) ∧
   (∀ t∈Icc a b,HasDerivWithinAt (L y) ((fderiv ℝ (z7 p) (Φ y t)).comp (L y t)) (Icc a b) t) ∧
   (∀ t∈Icc a b,fderiv ℝ (fun z=>Φ z t) y=L y t):=by
  intro y j;have v:=(zl e (f y j) (g y j)).choose_spec.2.2.choose_spec;have B:L y=(zl e (f y j) (g y j)).choose_spec.2.2.choose := dif_pos j;rw[B]
  exact⟨v.1,v.2.1,fun t A=>(v.2.2 t A).hasFDerivAt.fderiv⟩
 have w:=yV
  (U:=(cA m p).target ×ˢ univ)
  ((cA m p).open_target.prod isOpen_univ)
  ((zI p).of_le (by simp)) e (y₀:=y₀) (Φ:=Φ) (L:=L)
  ⟨x,k,fun y j=>by
   obtain⟨D,C⟩:=zZ (p:=p) a (g y j)
   refine⟨Prod.ext (by dsimp only[Φ];rw[D,(cA m p).right_inv (g y j)]) C.deriv, fun t A=>⟨(cA m p).map_source (f y j t A),trivial⟩, zk (zu p a y) (f y j), (h y j).1,(h y j).2.1⟩⟩
 intro t A;refine (w t A).congr ?_
 filter_upwards[ball_mem_nhds y₀ k] with y j
 exact ((h y j).2.2 t A).symm
lemma yD (q:M) (c:Md m) {T:ℝ} (d:0<=T) : ∀ t∈Icc 0 T,∀ p:M,z1 (m:=m) q c t∈(cA m p).source → ContinuousAt (fun v=>fderiv ℝ (fun u => (cA m p (z1 (m:=m) q u t), deriv (cA m p∘z1 (m:=m) q u) t)) v) c:=by
 let g:=z1 (m:=m) q c;let CGood (t:ℝ):Prop := ∃ p:M,g t∈(cA m p).source ∧
   ContinuousAt (fun v=>fderiv ℝ (fun u =>
     (cA m p (z1 (m:=m) q u t), deriv (cA m p∘z1 (m:=m) q u) t)) v) c
 have x:∀ t∈Icc 0 T,CGood t->∀ Q:M,g t∈(cA m Q).source →
   ContinuousAt (fun v=>fderiv ℝ (fun u =>
     (cA m Q (z1 (m:=m) q u t),
       deriv (cA m Q∘z1 (m:=m) q u) t)) v) c:=by
  intro t ht ⟨p,hp,hc_p⟩ Q b4
  let Tr:=(cA m p).symm.trans (cA m Q);obtain⟨hl,h9,a1⟩:=z8 q c d t ht p hp;obtain⟨hj,k6,hh⟩:=z8 q c d t ht Q b4
  let P:Md m->Md m × Md m:=fun u =>
   (cA m p (z1 (m:=m) q u t),deriv (cA m p∘z1 (m:=m) q u) t)
  let b9:Md m->Md m × Md m:=fun u =>
   (cA m Q (z1 (m:=m) q u t),deriv (cA m Q∘z1 (m:=m) q u) t)
  have W:ContDiffOn ℝ 1 (zq p Q) (Tr.source ×ˢ univ) :=
   (y3 p Q).of_le (by simp)
  have j:IsOpen (Tr.source ×ˢ (univ:Set (Md m))):=Tr.open_source.prod isOpen_univ;have N:P c∈Tr.source ×ˢ (univ:Set (Md m)) :=
   ⟨⟨(cA m p).map_source hp,by
     simpa[P,g,oSs,(cA m p).left_inv hp] using b4⟩,trivial⟩
  have J:ContinuousAt (fderiv ℝ (zq p Q)) (P c) := ((W.continuousOn_fderivWithin j.uniqueDiffOn lRf).congr
     fun z hz=>(fderivWithin_of_isOpen j hz).symm).continuousAt (j.mem_nhds N)
  have B:ContinuousAt (fun v=>(fderiv ℝ (zq p Q) (P v)).comp (fderiv ℝ P v)) c := (ContinuousLinearMap.compL ℝ (Md m) (Md m × Md m) (Md m × Md m)).continuous₂.continuousAt.comp
     ((J.comp a1.continuousAt).prodMk hc_p)
  refine B.congr ?_
  have k8:∀ᶠ v in 𝓝 c,P v∈Tr.source ×ˢ (univ:Set (Md m)) := a1.continuousAt.preimage_mem_nhds (j.mem_nhds N)
  have k7:∀ᶠ v in 𝓝 c,b9 =ᶠ[𝓝 v] zq p Q∘P:=by
   have a6:{v | z1 (m:=m) q v t∈(cA m p).source ∧
       z1 (m:=m) q v t∈(cA m Q).source}∈𝓝 c :=
     Filter.inter_mem h9 k6
   filter_upwards[eventually_eventually_nhds.mpr a6] with v hv
   filter_upwards[hv] with u hu
   exact zF (z4 q u) hu.1 hu.2
  filter_upwards[h9,k8,k7] with v hc a0 h4
  obtain⟨Lv,_,a7⟩:=z8 q v d t ht p hc;have h2:DifferentiableAt ℝ (zq p Q) (P v) := (W.differentiableOn one_ne_zero _ a0).differentiableAt (j.mem_nhds a0);rw[← fderiv_comp v h2 a7.hasFDerivAt.differentiableAt,← Filter.EventuallyEq.fderiv_eq h4]
 have h5:∀ a b:ℝ,0<=a->a<=b->b<=T->∀ p:M,
   (∀ w∈Icc a b,g w∈(cA m p).source)->CGood a->∀ w∈Icc a b,CGood w:=by
  intro a b ha C hb p D hf;have b6:=x a ⟨ha,C.trans hb⟩ hf p (D a (left_mem_Icc.mpr C));obtain⟨La,k0,a2⟩:=z8 q c d a ⟨ha,C.trans hb⟩ p
   (D a (left_mem_Icc.mpr C))
  let o:Md m->Md m × Md m:=fun u =>
   (cA m p (z1 (m:=m) q u a),deriv (cA m p∘z1 (m:=m) q u) a)
  let Φ:(Md m × Md m)->ℝ->Md m × Md m:=fun y w =>
   (cA m p (z9 (m:=m) p a y w),deriv (cA m p∘z9 (m:=m) p a y) w)
  have A:∀ w∈Icc a b,z9 (m:=m) p a (o c) w∈(cA m p).source:=fun w r=>by
   dsimp only[o];rw[zn (z4 q c) (D a (left_mem_Icc.mpr C)) w];exact D w r
  have l:(o c).1∈(cA m p).target := (cA m p).map_source (D a (left_mem_Icc.mpr C));obtain⟨a3,k3,a5,_,_,_,_⟩:=zl C A l;have h8:=yC C A l;obtain⟨k2,h7,k5⟩:=Metric.isOpen_iff.mp (cA m p).open_target (o c).1 l;intro w r;refine⟨p,D w r,?_⟩
  have B:ContinuousAt (fun v=>(fderiv ℝ (fun z=>Φ z w) (o v)).comp (fderiv ℝ o v)) c := (ContinuousLinearMap.compL ℝ (Md m) (Md m × Md m) (Md m × Md m)).continuous₂.continuousAt.comp
     (((h8 w r).comp a2.continuousAt).prodMk b6)
  refine B.congr ?_
  have h1:∀ᶠ v in 𝓝 c,o v∈ball (o c) (min a3 k2) := a2.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (ltM k3 h7))
  filter_upwards[eventually_eventually_nhds.mpr k0,k0,h1] with v a4 hd b3
  have h4:(fun u=>(cA m p (z1 (m:=m) q u w),
     deriv (cA m p∘z1 (m:=m) q u) w)) =ᶠ[𝓝 v] (fun z=>Φ z w)∘o:=by
   filter_upwards[a4] with u hu
   have hg:z9 (m:=m) p a (o u)=z1 (m:=m) q u := funext (zn (z4 q u) hu);simp only[Function.comp_apply,Φ,hg]
  obtain⟨Lv,_,a7⟩:=z8 q v d a ⟨ha,C.trans hb⟩ p hd;have h6:∀ s∈Icc a b,z9 (m:=m) p a (o v) s∈(cA m p).source := a5 (o v) (lLL (mem_ball.mp b3) (mnL _ _));have k4:(o v).1∈(cA m p).target := k5 (lEL (norm_fst_le (o v-o c)) (lLL (mem_ball.mp b3) (mnR _ _)));obtain⟨_,_,_,hk,_,_,a8⟩:=zl C h6 k4;rw[← fderiv_comp v (a8 w r).hasFDerivAt.differentiableAt a7.hasFDerivAt.differentiableAt, ← Filter.EventuallyEq.fderiv_eq h4]
 have O:CGood 0:=by
  refine⟨q,by dsimp[g];rw[za];exact mCS _ _,?_⟩
  have b5:(fun u:Md m=>(cA m q (z1 (m:=m) q u 0),
     deriv (cA m q∘z1 (m:=m) q u) 0))=fun u=>(cA m q q,u):=by
   funext u
   exact Prod.ext (by simp[za]) (zd q u).deriv
  simp_rw[b5]
  have k9:(fun v:Md m=>fderiv ℝ (fun u:Md m=>(cA m q q,u)) v) =
     fun _=>ContinuousLinearMap.inr ℝ (Md m) (Md m):=by
   funext v;exact ((hasFDerivAt_const (cA m q q) v).prodMk (hasFDerivAt_id v)).fderiv
  rw[k9];exact cAC
 have b8:∀ t∈Icc 0 T,CGood t:=by
  let S:Set ℝ:={t∈Icc 0 T | ∀ s∈Icc 0 t,CGood s}
  have b1:(0:ℝ)∈S:=⟨⟨lRf,d⟩,fun s hs=>by rw[lAn hs.2 hs.1];exact O⟩
  have K:BddAbove S:=⟨T,fun _ h=>h.1.2⟩
  let e:=sSup S
  have f:e∈Icc 0 T:=⟨le_csSup K b1,csSup_le ⟨0,b1⟩ fun _ h=>h.1.2⟩
  have U:g ⁻¹' (cA m (g e)).source∈𝓝 e := ((z4 q c).1 e (mem_univ _)).continuousAt Filter.univ_mem
     |>.preimage_mem_nhds ((cA m (g e)).open_source.mem_nhds (mCS _ _))
  obtain⟨δ,b2,h3⟩:=Metric.mem_nhds_iff.mp U;have L:∀ w∈Icc (e-δ/2) (e+δ/2),g w∈(cA m (g e)).source :=
   fun w r=>h3 (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[r.1,r.2])
  have k:∀ s∈Icc 0 e,CGood s:=by
   rcases f.1.eq_or_lt with h0 | hpos
   · intro s hs;rw[lAn (hs.2.trans_eq h0.symm) hs.1];exact O
   · obtain⟨a,k1,b0⟩:=exists_lt_of_lt_csSup ⟨0,b1⟩ (max_lt hpos (by linarith:e-δ/2 < e))
     have a9:a<=e:=le_csSup K k1;intro s hs
     by_cases hsa:s<=a
     · exact k1.2 s ⟨hs.1,hsa⟩
     · exact h5 a e k1.1.1 a9 f.2 (g e)
        (fun w r=>L w ⟨by linarith[mxR (0:ℝ) (e-δ/2),b0,r.1],by linarith[r.2]⟩)
        (k1.2 a ⟨k1.1.1,lRf⟩) s ⟨le_of_not_ge hsa,hs.2⟩
  have R:e=T:=by
   by_contra hne
   have he:e < T:=lt_of_le_of_ne f.2 hne;let b:=min T (e+δ/2)
   have V:e < b:=ltM he (by linarith)
   have b7:b∈S:=⟨⟨f.1.trans V.le,mnL _ _⟩,fun s hs=>by
     by_cases hst:s<=e
     · exact k s ⟨hs.1,hst⟩
     · exact h5 e b f.1 V.le (mnL _ _) (g e)
        (fun w r=>L w ⟨by linarith[r.1],r.2.trans (mnR _ _)⟩)
        (k e ⟨f.1,lRf⟩) s ⟨le_of_not_ge hst,hs.2⟩⟩
   exact not_lt.mpr (le_csSup K b7) V
  intro t ht;exact k t ⟨ht.1,ht.2.trans_eq R.symm⟩
 intro t ht p hp;exact x t ht (b8 t ht) p hp
lemma ym (q:M) (a:Md m) {p:M} (b:z2 (m:=m) q a∈(cA m p).source) : ContinuousAt (fun v=>fderiv ℝ (cA m p∘z2 (m:=m) q) v) a:=by
 have e:=yD q (z0 q a) zero_le_one 1
  ⟨zero_le_one,lRf⟩ p b
 obtain⟨_,k,_⟩:=z8 q (z0 q a) zero_le_one 1
  ⟨zero_le_one,lRf⟩ p b
 let f:Md m->Md m × Md m:=fun u =>
  (cA m p (z1 (m:=m) q u 1),deriv (cA m p∘z1 (m:=m) q u) 1)
 let g:(Md m →L[ℝ] Md m × Md m) →L[ℝ] (Md m →L[ℝ] Md m) := (ContinuousLinearMap.compL ℝ (Md m) (Md m) (Md m)).flip
   (z0 q).toContinuousLinearMap |>.comp
   ((ContinuousLinearMap.compL ℝ (Md m) (Md m × Md m) (Md m))
    (cFs ℝ (Md m) (Md m)))
 have l:ContinuousAt (fun v=>g (fderiv ℝ f (z0 q v))) a := g.continuous.continuousAt.comp (e.comp (z0 q).continuous.continuousAt)
 refine l.congr ?_
 filter_upwards[(z0 q).continuous.continuousAt.preimage_mem_nhds k] with v o
 obtain⟨j,_,h⟩:=z8 q (z0 q v) zero_le_one 1
  ⟨zero_le_one,lRf⟩ p o
 have c:HasFDerivAt (fun u=>cA m p (z1 (m:=m) q u 1))
   ((cFs ℝ (Md m) (Md m)).comp j) (z0 q v) :=
  ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h).hasFDerivAt
 have d:HasFDerivAt (cA m p∘z2 (m:=m) q)
   (((cFs ℝ (Md m) (Md m)).comp j).comp
    (z0 q).toContinuousLinearMap) v :=
  c.comp v (z0 q).toContinuousLinearMap.hasFDerivAt
 rw[h.hasFDerivAt.fderiv,d.fderiv];rfl
end CutLocusAndFDerivCont
section NoConjugatePoints
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
lemma q1 (q:M) (c w:Md m) {d:ℝ} (e:0<=d) :
   let z:=z1 (m:=m) q c d
   fderiv ℝ (fun u=>cA m z (z1 (m:=m) q u d)) c w=0 →
   fderiv ℝ (fun u=>deriv (cA m z∘z1 (m:=m) q u) d) c w=0 →
   w=0:=by
 intro z k8 k9;let V:=z1 (m:=m) q c;let ZeroAt (t:ℝ):Prop := ∃ p:M,V t∈(cA m p).source ∧
     fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u t)) c w=0 ∧
     fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) t) c w=0
 have B:∀ t∈Icc 0 d,ZeroAt t->∀ W:M,V t∈(cA m W).source →
     fderiv ℝ (fun u=>cA m W (z1 (m:=m) q u t)) c w=0 ∧
     fderiv ℝ (fun u=>deriv (cA m W∘z1 (m:=m) q u) t) c w=0:=by
   intro t ht ⟨p,hp,hξp,hηp⟩ W b7
   let Tr:=(cA m p).symm.trans (cA m W)
   let k3:Md m->Md m × Md m:=fun u =>
     (cA m p (z1 (m:=m) q u t),deriv (cA m p∘z1 (m:=m) q u) t)
   let hg:Md m->Md m × Md m:=fun u =>
     (cA m W (z1 (m:=m) q u t),deriv (cA m W∘z1 (m:=m) q u) t)
   obtain⟨Lp,a4,h3⟩:=z8 q c e t ht p hp;obtain⟨k7,k4,R⟩:=z8 q c e t ht W b7
   have b2:Lp w=(0,0):=by
     have hm:fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u t)) c = (cFs ℝ (Md m) (Md m)).comp Lp := ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h3).hasFDerivAt.fderiv
     have hl:fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) t) c = (cSn ℝ (Md m) (Md m)).comp Lp := ((cSn ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h3).hasFDerivAt.fderiv
     exact Prod.ext (by simpa[hm] using hξp) (by simpa[hl] using hηp)
   have Q:k3 c∈Tr.source ×ˢ (univ:Set (Md m)) :=
     ⟨⟨(cA m p).map_source hp,by
       simpa[k3,V,oSs,(cA m p).left_inv hp] using b7⟩,trivial⟩
   have h6:DifferentiableAt ℝ (zq p W) (k3 c) :=
     ((y3 p W).differentiableOn (by simp) _ Q).differentiableAt
       ((Tr.open_source.prod isOpen_univ).mem_nhds Q)
   have k5:hg =ᶠ[𝓝 c] zq p W∘k3:=by
     filter_upwards[a4,k4] with u hk hj
     exact zF (z4 q u) hk hj
   have k1:k7=(fderiv ℝ (zq p W) (k3 c)).comp Lp:=by rw[← R.hasFDerivAt.fderiv,Filter.EventuallyEq.fderiv_eq k5, fderiv_comp c h6 h3.hasFDerivAt.differentiableAt,h3.hasFDerivAt.fderiv]
   have h4:k7 w=(0,0):=by rw[k1,cCa,b2];exact map_zero _
   have hd:fderiv ℝ (fun u=>cA m W (z1 (m:=m) q u t)) c = (cFs ℝ (Md m) (Md m)).comp k7 := ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ R).hasFDerivAt.fderiv
   have hc:fderiv ℝ (fun u=>deriv (cA m W∘z1 (m:=m) q u) t) c = (cSn ℝ (Md m) (Md m)).comp k7 := ((cSn ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ R).hasFDerivAt.fderiv
   exact⟨by rw[hd];simp[h4],by rw[hc];simp[h4]⟩
 have A:∀ a b:ℝ,0<=a->a<=b->b<=d->∀ p:M,
     (∀ l∈Icc a b,V l∈(cA m p).source)->ZeroAt b->∀ l∈Icc a b,ZeroAt l:=by
   intro a b ha a9 hb p O hh;obtain⟨b3,b4⟩:=B b ⟨ha.trans a9,hb⟩ hh p (O b (right_mem_Icc.mpr a9));let x:=cA m p∘V
   let v:=fun l=>deriv x l
   let ξ:=fun l=>fderiv ℝ (fun u=>cA m p (z1 (m:=m) q u l)) c w
   let η:=fun l=>fderiv ℝ (fun u=>deriv (cA m p∘z1 (m:=m) q u) l) c w
   have a0:=zL q c w ha a9 O;have h8:=zk (z4 q c) O
   have h5:ContinuousOn (fun l=>(x l,v l)) (Icc a b):=fun l o=>(h8 l o).continuousWithinAt
   have k2:ContinuousOn (fun l=>fderiv ℝ (z7 p) (x l,v l)) (Icc a b):=by
     let U:=(cA m p).target ×ˢ (univ:Set (Md m));have P:IsOpen U:=(cA m p).open_target.prod isOpen_univ;have hn:ContinuousOn (fderiv ℝ (z7 p)) U :=
       (((zI p).of_le (by simp)).continuousOn_fderivWithin P.uniqueDiffOn lRf).congr
         fun y hy=>(fderivWithin_of_isOpen P hy).symm
     exact hn.comp h5 fun l o=>⟨(cA m p).map_source (O l o),trivial⟩
   obtain⟨hf,b0⟩:=isCompact_Icc.exists_bound_of_continuousOn k2;let K:=max hf 1
   have b1:∀ l∈Icc a b,‖fderiv ℝ (z7 p) (x l,v l)‖<=K:=fun l o=>(b0 l o).trans (mxL _ _)
   let g:ℝ->Md m × Md m:=fun s=>(ξ (b-s),η (b-s))
   have a3:=nGr (f:=g)
     (f':=fun s=>-(fderiv ℝ (z7 p) (x (b-s),v (b-s)) (g s)))
     (δ:=0) (K:=K) (ε:=0) (a:=0) (b:=b-a)
     ((show ContinuousOn (fun l=>(ξ l,η l)) (Icc a b) from fun l o=>(a0 l o).continuousWithinAt).comp
       (continuous_const.sub continuous_id).continuousOn
       fun s C=>⟨by linarith[C.2],by linarith[C.1]⟩)
     (fun s C=>by
       have a6:b-s∈Icc a b:=⟨by linarith[C.2],by linarith[C.1]⟩
       have b8:HasDerivWithinAt (fun u=>b-u) (-1:ℝ) (Ici s) s:=by simpa using (hasDerivWithinAt_const s (Ici s) b).fun_sub (hasDerivWithinAt_id s (Ici s))
       have a2:MapsTo (fun u=>b-u) (Ici s∩Iio (b-a)) (Icc a b):=fun u hu =>
         ⟨by linarith[mem_Iio.mp hu.2],by linarith[C.1,mem_Ici.mp hu.1]⟩
       have a5:=((a0 (b-s) a6).scomp s (b8.mono inter_subset_left) a2).mono_of_mem_nhdsWithin
         (inter_mem_nhdsWithin _ (iIm C.2))
       simpa only [g,x,v,ξ,η,V,neg_one_smul,Function.comp_def] using a5)
     (by
       have h0:g 0=0:=Prod.ext (by simpa[g,ξ] using b3) (by simpa[g,η] using b4)
       simp[h0])
     (fun s C=>by
       have a6:b-s∈Icc a b:=⟨by linarith[C.2],by linarith[C.1]⟩
       rw[norm_neg];simpa using ((fderiv ℝ (z7 p) (x (b-s),v (b-s))).le_opNorm (g s)).trans
         (mlR (b1 (b-s) a6) (nNn _)))
   intro l o;have h0:=a3 (b-l) ⟨sub_nonneg.mpr o.2,sub_le_sub_left o.1 b⟩;rw[gronwallBound_ε0_δ0] at h0
   have h9:(ξ l,η l)=(0,0):=by
     have h1:=norm_le_zero_iff.mp h0;simpa[g,sub_sub_cancel] using h1
   exact⟨p,O l o,congrArg Prod.fst h9,congrArg Prod.snd h9⟩
 let S:Set ℝ:={t∈Icc 0 d | ∀ s∈Icc t d,ZeroAt s}
 have D:d∈S:=⟨⟨e,lRf⟩,fun s C=>by
   rw[lAn C.2 C.1];exact⟨z,mCS _ _,k8,k9⟩⟩
 have L:BddBelow S:=⟨0,fun _ h=>h.1.1⟩
 let j:=sInf S
 have k:j∈Icc 0 d:=⟨le_csInf ⟨d,D⟩ fun _ h=>h.1.1,csInf_le L D⟩
 have a1:V ⁻¹' (cA m (V j)).source∈𝓝 j := ((z4 q c).1 j (mem_univ _)).continuousAt Filter.univ_mem
     |>.preimage_mem_nhds ((cA m (V j)).open_source.mem_nhds (mCS _ _))
 obtain⟨δ,b5,h7⟩:=Metric.mem_nhds_iff.mp a1;have N:∀ l∈Icc (j-δ/2) (j+δ/2),V l∈(cA m (V j)).source :=
   fun l o=>h7 (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[o.1,o.2])
 have r:∀ s∈Icc j d,ZeroAt s:=by
   rcases k.2.eq_or_lt with htop | hlt
   · intro s C;rw[lAn C.2 (htop ▸ C.1)];exact⟨z,mCS _ _,k8,k9⟩
   · obtain⟨b,k0,a7⟩:=exists_lt_of_csInf_lt ⟨d,D⟩ (ltM hlt (by linarith:j < j+δ/2))
     have a8:j<=b:=csInf_le L k0;intro s C
     by_cases hsb:b<=s
     · exact k0.2 s ⟨hsb,C.2⟩
     · exact A j b k.1 a8 k0.1.2 (V j)
         (fun l o=>N l ⟨by linarith[o.1],by linarith[o.2,mnR d (j+δ/2),a7]⟩)
         (k0.2 b ⟨lRf,k0.1.2⟩) s ⟨C.1,le_of_not_ge hsb⟩
 have J:j=0:=by
   by_contra hne
   have b6:0 < j:=lt_of_le_of_ne k.1 (Ne.symm hne);let a:=max 0 (j-δ/2)
   have T:a < j:=max_lt b6 (by linarith)
   have he:a∈S:=⟨⟨mxL _ _,T.le.trans k.2⟩,fun s C=>by
     by_cases hst:j<=s
     · exact r s ⟨hst,C.2⟩
     · exact A a j (mxL _ _) T.le k.2 (V j)
         (fun l o=>N l ⟨by linarith[mxR (0:ℝ) (j-δ/2),o.1],by linarith[o.2]⟩)
         (r j ⟨lRf,k.2⟩) s ⟨C.1,le_of_not_ge hst⟩⟩
   exact not_lt.mpr (csInf_le L he) T
 have k6:ZeroAt 0:=r 0 ⟨J.le,e⟩
 obtain⟨_,h2⟩:=B 0 ⟨lRf,e⟩ k6 q (by dsimp[V];rw[za];exact mCS _ _)
 have b9:(fun u:Md m=>deriv (cA m q∘z1 (m:=m) q u) 0)=id:=by funext u;exact (zd q u).deriv
 rw[b9,fderiv_id] at h2;exact h2
set_option maxHeartbeats 600000 in
lemma yE {z:M} {γ:ℝ->M} {o O k2 h6 V:ℝ}
   (k5:0 < O) (a1:0 < k2) (k8:0<=h6) (k9:0<=V)
   (a3:ze m γ univ)
   (h9:∀ τ∈Icc (o-O) (o+O),γ τ∈(cA m z).source)
   (h7:closedBall (cA m z (γ o)) k2⊆(cA m z).target)
   (k1:∀ τ∈Icc (o-O) (o+O), cA m z (γ τ)∈closedBall (cA m z (γ o)) (k2/2))
   (k6:∀ τ∈Icc (o-O) (o+O), ∑ i,∑ j,chartMetric m z (cA m z (γ τ)) i j * deriv (cA m z∘γ) τ i*deriv (cA m z∘γ) τ j=1)
   (k3:∀ τ∈Icc (o-O) (o+O),‖deriv (cA m z∘γ) τ‖<=V)
   (k4:∀ i j:Fin m,∀ y∈closedBall (cA m z (γ o)) k2, ‖fderiv ℝ (fun u=>chartMetric m z u i j) y‖<=h6)
   (k7:∀ i j:Fin m,∀ y∈closedBall (cA m z (γ o)) k2, ‖fderiv ℝ (fderiv ℝ (fun u=>chartMetric m z u i j)) y‖<=h6)
   {J:ℝ} (h8:0 < J) (a2:J<=O)
   {Δ:Md m} (a0:‖Δ‖<=k2/2) :
   let t₁:=o-J;let t₂:=o+J;let x₀:=cA m z (γ o);let x_γ:=cA m z∘γ
   let v_γ:=fun τ=>deriv x_γ τ
   let g:=chartMetric m z;let C₁:ℝ:=(m:ℝ) ^ 2*h6*(2*V ^ 2*O+2*V+V/2);let C₂:ℝ:=(m:ℝ) ^ 2*h6/2;let E_rhs:ℝ:=2*J-2*(∑ i,∑ j,g (x_γ t₁) i j*Δ i*v_γ t₁ j) + (1/(2*J))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) + C₁*‖Δ‖ ^ 2+C₂*‖Δ‖ ^ 3/J
   E_rhs < 2*J →
   dist ((cA m z).symm (x_γ t₁+Δ)) (γ t₂) < 2*J:=by
 intro t₁ t₂ x₀ x_γ v_γ g C₁ C₂ E_rhs hE_lt
 have b7:t₁ < t₂:=by dsimp[t₁,t₂];linarith
 have b8:Icc t₁ t₂⊆Icc (o-O) (o+O):=fun τ a4 =>
   ⟨by dsimp[t₁] at a4;linarith[a4.1],by dsimp[t₂] at a4;linarith[a4.2]⟩
 have kg:=zk a3 h9
 have hB_conv:Convex ℝ (closedBall x₀ k2):=convex_closedBall x₀ k2
 have h17:∀ i j:Fin m,ContDiffOn ℝ ∞ (fun u=>g u i j) (cA m z).target := fun i j=>zi z i j
 have hg_diff:∀ i j:Fin m,∀ y∈closedBall x₀ k2, DifferentiableAt ℝ (fun u=>g u i j) y:=fun i j y hy =>
   ((h17 i j).differentiableOn (by simp) y (h7 hy)).differentiableAt
     ((cA m z).open_target.mem_nhds (h7 hy))
 have hg_df_diff:∀ i j:Fin m,∀ y∈closedBall x₀ k2,
     DifferentiableAt ℝ (fderiv ℝ (fun u=>g u i j)) y:=fun i j y hy=>by
   have hcd1:ContDiffOn ℝ ∞ (fderiv ℝ (fun u=>g u i j)) (cA m z).target :=
     ((h17 i j).fderivWithin (cA m z).open_target.uniqueDiffOn (by simp)).congr
       fun u hu=>(fderivWithin_of_isOpen (cA m z).open_target hu).symm
   exact (hcd1.differentiableOn (by simp) y (h7 hy)).differentiableAt
     ((cA m z).open_target.mem_nhds (h7 hy))
 have hg_sub_le:∀ i j:Fin m,∀ y∈closedBall x₀ k2,∀ w∈closedBall x₀ k2,
     |g y i j-g w i j|<=h6*‖y-w‖:=fun i j y hy w hw=>by
   simpa[rNa] using hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
     (fun u hu=>(hg_diff i j u hu).hasFDerivAt.hasFDerivWithinAt) (k4 i j) hw hy
 have hdf_sub_le:∀ i j:Fin m,∀ y∈closedBall x₀ k2,∀ w∈closedBall x₀ k2, ‖fderiv ℝ (fun u=>g u i j) y-fderiv ℝ (fun u=>g u i j) w‖<=h6*‖y-w‖ := fun i j y hy w hw =>
     hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
       (fun u hu=>(hg_df_diff i j u hu).hasFDerivAt.hasFDerivWithinAt) (k7 i j) hw hy
 have hg_taylor:∀ i j:Fin m,∀ y∈closedBall x₀ (k2/2),∀ δ:Md m,‖δ‖<=k2/2 →
     |g (y+δ) i j-g y i j-fderiv ℝ (fun u=>g u i j) y δ|<=h6*‖δ‖ ^ 2:=by
   intro i j y hy δ hδ
   let hb:ℝ->ℝ:=fun s=>g (y+s•δ) i j-g y i j-s*fderiv ℝ (fun u=>g u i j) y δ
   have hmem_s:∀ s∈Icc (0:ℝ) 1,y+s•δ∈closedBall x₀ k2:=fun s hs=>by
     rw[mem_closedBall,dEn] at hy ⊢
     have kt:‖y+s•δ-x₀‖<=‖y-x₀‖+‖s•δ‖:=by simpa[add_sub_right_comm] using nAl (y-x₀) (s•δ)
     have hs_le:‖s•δ‖<=k2/2:=by rw[nSm,rNa,aOn hs.1];exact (mul_le_of_le_one_left (nNn δ) hs.2).trans hδ
     linarith
   have hderiv:∀ s∈Icc (0:ℝ) 1, HasDerivWithinAt hb
         ((fderiv ℝ (fun u=>g u i j) (y+s•δ)-fderiv ℝ (fun u=>g u i j) y) δ)
         (Icc 0 1) s:=fun s hs=>by
     have hline:HasDerivAt (fun u:ℝ=>y+u•δ) δ s:=by simpa using (hDC s y).fun_add ((hasDerivAt_id s).smul_const δ)
     have h1:HasDerivAt (fun u:ℝ=>g (y+u•δ) i j)
         (fderiv ℝ (fun u=>g u i j) (y+s•δ) δ) s:=by
       simpa[Function.comp_def] using (hg_diff i j _ (hmem_s s hs)).hasFDerivAt.comp_hasDerivAt s hline
     have h2:HasDerivAt (fun u:ℝ=>u*fderiv ℝ (fun u=>g u i j) y δ)
         (fderiv ℝ (fun u=>g u i j) y δ) s:=by
       simpa using (hasDerivAt_id s).mul_const (fderiv ℝ (fun u=>g u i j) y δ)
     simpa[hb,ContinuousLinearMap.sub_apply] using ((h1.sub_const _).fun_sub h2).hasDerivWithinAt
   have hbound:∀ s∈Icc (0:ℝ) 1, ‖(fderiv ℝ (fun u=>g u i j) (y+s•δ)-fderiv ℝ (fun u=>g u i j) y) δ‖<=h6*‖δ‖ ^ 2 :=
     fun s hs=>by
       have h1:=((fderiv ℝ (fun u=>g u i j) (y+s•δ)-fderiv ℝ (fun u=>g u i j) y).le_opNorm δ)
       have h2:=hdf_sub_le i j (y+s•δ) (hmem_s s hs) y
         (closedBall_subset_closedBall (by linarith) hy)
       rw[add_sub_cancel_left,nSm,rNa,aOn hs.1] at h2
       calc ‖(fderiv ℝ (fun u=>g u i j) (y+s•δ)-fderiv ℝ (fun u=>g u i j) y) δ‖
           ≤ ‖fderiv ℝ (fun u=>g u i j) (y+s•δ)-fderiv ℝ (fun u=>g u i j) y‖*‖δ‖:=h1
         _<=(h6*(s*‖δ‖))*‖δ‖:=mlR h2 (nNn δ)
         _<=(h6*(1*‖δ‖))*‖δ‖:=by gcongr;exact hs.2
         _=h6*‖δ‖ ^ 2:=by ring
   have hmvt:=(cIc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
     ⟨lRf,zero_le_one⟩ ⟨zero_le_one,lRf⟩
   simpa[hb,rNa] using hmvt
 let φ:ℝ->ℝ:=fun τ=>(t₂-τ)/(2*J)
 let c:ℝ->Md m:=fun τ=>x_γ τ+φ τ•Δ
 let c':ℝ->Md m:=fun τ=>v_γ τ+(-1/(2*J))•Δ
 have h31:∀ τ∈Icc t₁ t₂,0<=φ τ/\φ τ<=1:=fun τ a4 =>
   ⟨dNn (by linarith[a4.2]) (by linarith),
    (div_le_one (by linarith)).mpr (by dsimp[t₁,t₂] at a4 ⊢;linarith[a4.1])⟩
 have hφ_d:∀ τ,HasDerivAt φ (-1/(2*J)) τ:=fun τ=>by
   have h1:HasDerivAt (fun u:ℝ=>t₂-u) (-1) τ:=by simpa using (hDC τ t₂).fun_sub (hasDerivAt_id τ)
   simpa[φ] using h1.div_const (2*J)
 have h66:∀ τ∈Icc t₁ t₂,c τ∈closedBall x₀ k2:=fun τ a4=>by
   have hx:=k1 τ (b8 a4);dsimp only[c,x_γ,x₀,Function.comp_apply] at hx ⊢;rw[mem_closedBall,dEn] at hx ⊢;have kt:‖cA m z (γ τ)+φ τ•Δ-cA m z (γ o)‖ ≤
       ‖cA m z (γ τ)-cA m z (γ o)‖+‖φ τ•Δ‖:=by
     simpa[add_sub_right_comm] using nAl (cA m z (γ τ)-cA m z (γ o)) (φ τ•Δ)
   have hφΔ:‖φ τ•Δ‖<=k2/2:=by rw[nSm,rNa,aOn (h31 τ a4).1];exact (mul_le_of_le_one_left (nNn Δ) (h31 τ a4).2).trans a0
   linarith
 have hc_deriv:∀ τ∈Icc t₁ t₂,HasDerivWithinAt c (c' τ) (Icc t₁ t₂) τ:=fun τ a4=>by
   have hx_d:HasDerivWithinAt x_γ (v_γ τ) (Icc t₁ t₂) τ:=by
     have h1:=((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
       (kg τ (b8 a4))).mono b8
     simpa[Function.comp_def,z7,x_γ,v_γ] using h1
   exact hx_d.fun_add (((hφ_d τ).smul_const Δ).hasDerivWithinAt)
 have hx_dist_x0:∀ τ∈Icc t₁ t₂,‖x_γ τ-x₀‖<=V*J:=fun τ a4=>by
   have h1:=(cIc (o-O) (o+O)).norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun u hu=>by
       simpa[Function.comp_def,z7,x_γ,v_γ] using
         (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt u (kg u hu))
     k3 ⟨by linarith,by linarith⟩ (b8 a4)
   have habs:‖τ-o‖<=J:=by rw[rNa,abs_le];dsimp[t₁,t₂] at a4;constructor<;>linarith[a4.1,a4.2]
   exact h1.trans (mlL habs k9)
 let F:ℝ->ℝ:=fun τ=>2*∑ i,∑ j,g (x_γ τ) i j*(φ τ•Δ) i*v_γ τ j
 let h26:ℝ->ℝ:=fun τ =>
   (∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)*v_γ τ i*v_γ τ j) +
   2*∑ i,∑ j,g (x_γ τ) i j*((-1/(2*J))•Δ) i*v_γ τ j
 have hF_deriv:∀ τ∈Icc t₁ t₂,HasDerivWithinAt F (h26 τ) (Icc t₁ t₂) τ:=by
   intro τ a4;have ku:=b8 a4;have hx_tar:x_γ τ∈(cA m z).target:=(cA m z).map_source (h9 τ ku);have hhg:IsRiemMetricOn g (cA m z).target:=zc z
   have hx_d:HasDerivWithinAt x_γ (v_γ τ) (Icc t₁ t₂) τ:=by
     simpa[Function.comp_def,z7,x_γ,v_γ] using
       ((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
         (kg τ ku)).mono b8
   have hv_d:HasDerivWithinAt v_γ ((z7 z (x_γ τ,v_γ τ)).2) (Icc t₁ t₂) τ:=by
     simpa[Function.comp_def,x_γ,v_γ] using
       ((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
         (kg τ ku)).mono b8
   have hterm:∀ i j:Fin m,HasDerivWithinAt
       (fun u=>g (x_γ u) i j*(φ u•Δ) i*v_γ u j)
       ((fderiv ℝ (fun u=>g u i j) (x_γ τ) (v_γ τ))*(φ τ•Δ) i*v_γ τ j + g (x_γ τ) i j*((-1/(2*J))•Δ) i*v_γ τ j + g (x_γ τ) i j*(φ τ•Δ) i*(z7 z (x_γ τ,v_γ τ)).2 j)
       (Icc t₁ t₂) τ:=fun i j=>by
     have hg_d:HasDerivWithinAt (fun u=>g (x_γ u) i j)
         (fderiv ℝ (fun u=>g u i j) (x_γ τ) (v_γ τ)) (Icc t₁ t₂) τ:=by
       simpa[Function.comp_def,x_γ] using
         (hg_diff i j _ (closedBall_subset_closedBall (by linarith) (k1 τ ku))).hasFDerivAt.comp_hasDerivWithinAt
           τ hx_d
     have hφ_i:HasDerivWithinAt (fun u=>(φ u•Δ) i) (((-1/(2*J))•Δ) i) (Icc t₁ t₂) τ:=by simpa[pSa] using ((hφ_d τ).mul_const (Δ i)).hasDerivWithinAt
     have hv_j:HasDerivWithinAt (fun u=>v_γ u j) ((z7 z (x_γ τ,v_γ τ)).2 j) (Icc t₁ t₂) τ := (pJ j:Md m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hv_d
     exact ((hg_d.fun_mul hφ_i).fun_mul hv_j).congr_deriv (by ring)
   have hF_d:=(hFS (u:=Finset.univ) fun i _ =>
     hFS (u:=Finset.univ) fun j _=>hterm i j).const_mul 2
   refine hF_d.congr_deriv ?_
   simp only[sAd,mul_add]
   have hcancel : 2*(∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (v_γ τ)*(φ τ•Δ) i*v_γ τ j) + 2*(∑ i,∑ j,g (x_γ τ) i j*(φ τ•Δ) i*(z7 z (x_γ τ,v_γ τ)).2 j) =
       ∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)*v_γ τ i*v_γ τ j:=by
     have h91:2*(∑ i,∑ j,g (x_γ τ) i j*(φ τ•Δ) i*(z7 z (x_γ τ,v_γ τ)).2 j) = -(∑ i,∑ a,∑ b,(coordinateDerivative a (fun u=>g u i b) (x_γ τ) + coordinateDerivative b (fun u=>g u i a) (x_γ τ) - coordinateDerivative i (fun u=>g u a b) (x_γ τ)) *
           (φ τ•Δ) i*v_γ τ a*v_γ τ b):=by
       have hstep:2*(∑ i,∑ j,g (x_γ τ) i j*(φ τ•Δ) i*(z7 z (x_γ τ,v_γ τ)).2 j) = -(∑ i,∑ j,∑ a,∑ b,2*(g (x_γ τ) i j*(φ τ•Δ) i *
             (christoffel g (x_γ τ) j a b*v_γ τ a*v_γ τ b))):=by
         rw[mSm,← sNg]
         refine sCg rfl fun i _=>?_
         rw[mSm,← sNg]
         refine sCg rfl fun j _=>?_
         change 2*(g (x_γ τ) i j*(φ τ•Δ) i * -(∑ a,∑ b,christoffel g (x_γ τ) j a b*v_γ τ a*v_γ τ b))=_
         rw[mul_neg,mul_neg];congr 1;rw[mSm,mSm]
         refine sCg rfl fun a _=>?_
         rw[mSm,mSm]
       rw[hstep];congr 1
       refine sCg rfl fun i _=>?_
       have hswap:∑ j,∑ a,∑ b,2*(g (x_γ τ) i j*(φ τ•Δ) i * (christoffel g (x_γ τ) j a b*v_γ τ a*v_γ τ b)) = ∑ a,∑ b,(2*∑ j,g (x_γ τ) i j*christoffel g (x_γ τ) j a b) *
             (φ τ•Δ) i*v_γ τ a*v_γ τ b:=by
         rw[sCm]
         refine sCg rfl fun a _=>?_
         rw[sCm]
         refine sCg rfl fun b _=>?_
         simp only[mSm,sMl]
         refine sCg rfl fun j _=>by ring
       rw[hswap]
       refine sCg rfl fun a _=>sCg rfl fun b _=>?_
       rw[y8 hhg hx_tar i a b]
       have hbi:(fun y=>g y b i)=fun u=>g u i b:=funext fun y=>((zp z y).apply b i).symm
       have hai:(fun y=>g y a i)=fun u=>g u i a:=funext fun y=>((zp z y).apply a i).symm
       rw[hbi,hai];ring
     rw[h91]
     have hfd1:∀ i j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (v_γ τ) = ∑ k,coordinateDerivative k (fun u=>g u i j) (x_γ τ)*v_γ τ k:=fun i j =>
       zg (v_γ τ)
     have hfd2:∀ a b,fderiv ℝ (fun u=>g u a b) (x_γ τ) (φ τ•Δ) = ∑ i,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i:=fun a b =>
       zg (φ τ•Δ)
     simp_rw[hfd1,hfd2,sMl,mSm]
     have hsymm_ab:∑ i,∑ a,∑ b,coordinateDerivative b (fun u=>g u i a) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b =
         ∑ i,∑ a,∑ b,coordinateDerivative a (fun u=>g u i b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b:=by
       refine sCg rfl fun i _=>?_
       rw[sCm]
       exact sCg rfl fun a _=>sCg rfl fun b _=>by ring
     have hlhs:∑ i,∑ j,∑ k,2*(coordinateDerivative k (fun u=>g u i j) (x_γ τ)*v_γ τ k*(φ τ•Δ) i*v_γ τ j) =
         2*∑ i,∑ a,∑ b,coordinateDerivative a (fun u=>g u i b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b:=by
       rw[mSm]
       refine sCg rfl fun i _=>?_
       rw[mSm,sCm]
       refine sCg rfl fun a _=>?_
       rw[mSm]
       exact sCg rfl fun b _=>by ring
     have hrhs:∑ a,∑ b,∑ i,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b =
         ∑ i,∑ a,∑ b,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b:=by
       calc ∑ a,∑ b,∑ i,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b
           = ∑ a,∑ i,∑ b,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b := sCg rfl fun a _=>sCm
         _=∑ i,∑ a,∑ b,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b := sCm
     have hsplit:∑ i,∑ a,∑ b,(coordinateDerivative a (fun u=>g u i b) (x_γ τ) + coordinateDerivative b (fun u=>g u i a) (x_γ τ) - coordinateDerivative i (fun u=>g u a b) (x_γ τ)) * (φ τ•Δ) i*v_γ τ a*v_γ τ b = (∑ i,∑ a,∑ b,coordinateDerivative a (fun u=>g u i b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b) + (∑ i,∑ a,∑ b,coordinateDerivative b (fun u=>g u i a) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b) -
         (∑ i,∑ a,∑ b,coordinateDerivative i (fun u=>g u a b) (x_γ τ)*(φ τ•Δ) i*v_γ τ a*v_γ τ b):=by
       simp_rw[sub_mul,add_mul,sSb,sAd]
     rw[hlhs,hrhs,hsplit,hsymm_ab];ring
   dsimp only[h26];linarith
 let E:ℝ->ℝ:=fun τ=>∑ i,∑ j,g (c τ) i j*c' τ i*c' τ j
 have hE_le:∀ τ∈Icc t₁ t₂,E τ<=1+h26 τ + (1/(4*J ^ 2))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) + ((m:ℝ) ^ 2*h6*V ^ 2+(m:ℝ) ^ 2*h6*V/J + (m:ℝ) ^ 2*h6*V/(4*J))*‖Δ‖ ^ 2 +
     ((m:ℝ) ^ 2*h6/(4*J ^ 2))*‖Δ‖ ^ 3:=by
   intro τ a4;have ku:=b8 a4
   have hcoord_v:∀ i:Fin m,|v_γ τ i|<=V:=fun i =>
     (by simpa[rNa] using PiLp.norm_apply_le (v_γ τ) i:|v_γ τ i|<=‖v_γ τ‖).trans (k3 τ ku)
   have h84:∀ i:Fin m,|Δ i|<=‖Δ‖:=fun i=>by
     simpa[rNa] using PiLp.norm_apply_le Δ i
   have h52:‖φ τ•Δ‖<=‖Δ‖:=by rw[nSm,rNa,aOn (h31 τ a4).1];exact mul_le_of_le_one_left (nNn Δ) (h31 τ a4).2
   have hE_expand:E τ = (∑ i,∑ j,g (c τ) i j*v_γ τ i*v_γ τ j) + 2*(∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) +
       (1/(4*J ^ 2))*(∑ i,∑ j,g (c τ) i j*Δ i*Δ j):=by
     have hsym:∑ i,∑ j,g (c τ) i j*v_γ τ i*((-1/(2*J))•Δ) j =
         ∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*v_γ τ j:=by
       rw[sCm]
       refine sCg rfl fun i _=>sCg rfl fun j _=>?_
       dsimp only[g];rw[(zp z (c τ)).apply j i];ring
     have h1:E τ=(∑ i,∑ j,g (c τ) i j*v_γ τ i*v_γ τ j) + (∑ i,∑ j,g (c τ) i j*v_γ τ i*((-1/(2*J))•Δ) j) + (∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) +
         (∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*((-1/(2*J))•Δ) j):=by
       dsimp only[E,c'];simp only[pAa,mul_add,add_mul,sAd];ring
     have h3:∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*((-1/(2*J))•Δ) j =
         (1/(4*J ^ 2))*∑ i,∑ j,g (c τ) i j*Δ i*Δ j:=by
       rw[mSm]
       refine sCg rfl fun i _=>?_
       rw[mSm]
       refine sCg rfl fun j _=>?_
       simp only[pSa,sEm];ring
     rw[h1,hsym,h3];ring
   have hT1:∑ i,∑ j,g (c τ) i j*v_γ τ i*v_γ τ j ≤
       1+(∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)*v_γ τ i*v_γ τ j) +
       (m:ℝ) ^ 2*h6*V ^ 2*‖Δ‖ ^ 2:=by
     have hdiff:(∑ i,∑ j,g (c τ) i j*v_γ τ i*v_γ τ j) - (∑ i,∑ j,g (x_γ τ) i j*v_γ τ i*v_γ τ j) - (∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)*v_γ τ i*v_γ τ j) ≤
         (m:ℝ) ^ 2*h6*V ^ 2*‖Δ‖ ^ 2:=by
       have kl:(∑ i,∑ j,g (c τ) i j*v_γ τ i*v_γ τ j) - (∑ i,∑ j,g (x_γ τ) i j*v_γ τ i*v_γ τ j) - (∑ i,∑ j,fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)*v_γ τ i*v_γ τ j) = ∑ i,∑ j,(g (c τ) i j-g (x_γ τ) i j-fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)) *
             v_γ τ i*v_γ τ j:=by
         simp_rw[← sSb];refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
       rw[kl]
       calc ∑ i,∑ j,(g (c τ) i j-g (x_γ τ) i j-fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)) *
               v_γ τ i*v_γ τ j
           ≤ ∑ _i:Fin m,∑ _j:Fin m,(h6*‖Δ‖ ^ 2)*V*V:=by
             refine sLs fun i _=>sLs fun j _=>?_
             have ht:=(hg_taylor i j (x_γ τ) (k1 τ ku) (φ τ•Δ) (h52.trans a0)).trans
               (mlL (sq_le_sq' (by linarith[nNn (φ τ•Δ),nNn Δ]) h52) k8)
             calc (g (c τ) i j-g (x_γ τ) i j-fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)) *
                     v_γ τ i*v_γ τ j
                 ≤ |(g (c τ) i j-g (x_γ τ) i j-fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)) * v_γ τ i*v_γ τ j|:=le_abs_self _
               _=|g (c τ) i j-g (x_γ τ) i j-fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)| *
                     |v_γ τ i| * |v_γ τ j|:=by simp only[abs_mul]
               _<=(h6*‖Δ‖ ^ 2)*V*V:=by
                   gcongr
                   · exact hcoord_v i
                   · exact hcoord_v j
         _=(m:ℝ) ^ 2*h6*V ^ 2*‖Δ‖ ^ 2:=by simp;ring
     have hu1:∑ i,∑ j,g (x_γ τ) i j*v_γ τ i*v_γ τ j=1:=k6 τ ku;linarith
   have hT2:2*(∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) ≤
       2*(∑ i,∑ j,g (x_γ τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) +
       ((m:ℝ) ^ 2*h6*V/J)*‖Δ‖ ^ 2:=by
     have kl:2*(∑ i,∑ j,g (c τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) - 2*(∑ i,∑ j,g (x_γ τ) i j*((-1/(2*J))•Δ) i*v_γ τ j) =
         ∑ i,∑ j,-(1/J)*(g (c τ) i j-g (x_γ τ) i j)*Δ i*v_γ τ j:=by
       rw[← mul_sub,← sSb,mSm]
       refine sCg rfl fun i _=>?_
       rw[← sSb,mSm]
       refine sCg rfl fun j _=>?_
       simp only[pSa,sEm];field_simp [h8.ne'];ring
     have hbd:∑ i,∑ j,-(1/J)*(g (c τ) i j-g (x_γ τ) i j)*Δ i*v_γ τ j ≤
         ((m:ℝ) ^ 2*h6*V/J)*‖Δ‖ ^ 2:=by
       calc ∑ i,∑ j,-(1/J)*(g (c τ) i j-g (x_γ τ) i j)*Δ i*v_γ τ j
           ≤ ∑ _i:Fin m,∑ _j:Fin m,(1/J)*(h6*‖Δ‖)*‖Δ‖*V:=by
             refine sLs fun i _=>sLs fun j _=>?_
             have hgl:=hg_sub_le i j (c τ) (h66 τ a4) (x_γ τ)
               (closedBall_subset_closedBall (by linarith) (k1 τ ku))
             rw[show c τ-x_γ τ=φ τ•Δ by simp[c]] at hgl
             have hgl':|g (c τ) i j-g (x_γ τ) i j|<=h6*‖Δ‖ := hgl.trans (mlL h52 k8)
             calc -(1/J)*(g (c τ) i j-g (x_γ τ) i j)*Δ i*v_γ τ j
                 ≤ |-(1/J)*(g (c τ) i j-g (x_γ τ) i j)*Δ i*v_γ τ j|:=le_abs_self _
               _=(1/J) * |g (c τ) i j-g (x_γ τ) i j| * |Δ i| * |v_γ τ j|:=by simp only[abs_mul,abs_neg,aOp (one_div_pos.mpr h8)]
               _<=(1/J)*(h6*‖Δ‖)*‖Δ‖*V:=by
                   gcongr
                   · exact h84 i
                   · exact hcoord_v j
         _=((m:ℝ) ^ 2*h6*V/J)*‖Δ‖ ^ 2:=by simp;ring
     linarith
   have hT3:(1/(4*J ^ 2))*(∑ i,∑ j,g (c τ) i j*Δ i*Δ j) ≤
       (1/(4*J ^ 2))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) +
       ((m:ℝ) ^ 2*h6*V/(4*J))*‖Δ‖ ^ 2 +
       ((m:ℝ) ^ 2*h6/(4*J ^ 2))*‖Δ‖ ^ 3:=by
     have hdiff:∑ i,∑ j,(g (c τ) i j-g x₀ i j)*Δ i*Δ j ≤
         (m:ℝ) ^ 2*h6*(V*J+‖Δ‖)*‖Δ‖ ^ 2:=by
       calc ∑ i,∑ j,(g (c τ) i j-g x₀ i j)*Δ i*Δ j
           ≤ ∑ _i:Fin m,∑ _j:Fin m,(h6*(V*J+‖Δ‖))*‖Δ‖*‖Δ‖:=by
             refine sLs fun i _=>sLs fun j _=>?_
             have hgl:=hg_sub_le i j (c τ) (h66 τ a4) x₀ (mem_closedBall_self a1.le)
             have hcx0:‖c τ-x₀‖<=V*J+‖Δ‖:=by
               have kt:‖x_γ τ+φ τ•Δ-x₀‖<=‖x_γ τ-x₀‖+‖φ τ•Δ‖:=by simpa[add_sub_right_comm] using nAl (x_γ τ-x₀) (φ τ•Δ)
               linarith[hx_dist_x0 τ a4]
             have hgl':|g (c τ) i j-g x₀ i j|<=h6*(V*J+‖Δ‖) := hgl.trans (mlL hcx0 k8)
             calc (g (c τ) i j-g x₀ i j)*Δ i*Δ j
                 ≤ |(g (c τ) i j-g x₀ i j)*Δ i*Δ j|:=le_abs_self _
               _=|g (c τ) i j-g x₀ i j| * |Δ i| * |Δ j|:=by simp only[abs_mul]
               _<=(h6*(V*J+‖Δ‖))*‖Δ‖*‖Δ‖:=by
                   gcongr
                   · exact h84 i
                   · exact h84 j
         _=(m:ℝ) ^ 2*h6*(V*J+‖Δ‖)*‖Δ‖ ^ 2:=by simp;ring
     have kl:(∑ i,∑ j,g (c τ) i j*Δ i*Δ j)-(∑ i,∑ j,g x₀ i j*Δ i*Δ j) =
         ∑ i,∑ j,(g (c τ) i j-g x₀ i j)*Δ i*Δ j:=by
       simp_rw[← sSb];refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
     have h33:=mlL (by linarith : ∑ i,∑ j,g (c τ) i j*Δ i*Δ j ≤
         (∑ i,∑ j,g x₀ i j*Δ i*Δ j)+(m:ℝ) ^ 2*h6*(V*J+‖Δ‖)*‖Δ‖ ^ 2)
       (by positivity:0<=1/(4*J ^ 2))
     have heq_rhs:(1/(4*J ^ 2))*((∑ i,∑ j,g x₀ i j*Δ i*Δ j) + (m:ℝ) ^ 2*h6*(V*J+‖Δ‖)*‖Δ‖ ^ 2) = (1/(4*J ^ 2))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) + ((m:ℝ) ^ 2*h6*V/(4*J))*‖Δ‖ ^ 2 +
         ((m:ℝ) ^ 2*h6/(4*J ^ 2))*‖Δ‖ ^ 3:=by
       field_simp [h8.ne'];ring
     linarith
   rw[hE_expand];dsimp only[h26];linarith
 have h42:ContinuousOn (fun τ=>(x_γ τ,v_γ τ)) (Icc t₁ t₂) := fun τ a4=>((kg τ (b8 a4)).continuousWithinAt).mono b8
 have hx_cont:ContinuousOn x_γ (Icc t₁ t₂):=continuous_fst.comp_continuousOn h42;have h43:ContinuousOn v_γ (Icc t₁ t₂):=continuous_snd.comp_continuousOn h42;have hc_cont:ContinuousOn c (Icc t₁ t₂):=hx_cont.add ((continuous_const.sub continuous_id).div_const _ |>.smul continuous_const).continuousOn;have hc'_cont:ContinuousOn c' (Icc t₁ t₂):=h43.add cOC
 have hE_cont:ContinuousOn E (Icc t₁ t₂):=by
   refine continuousOn_finset_sum _ fun i _=>continuousOn_finset_sum _ fun j _=>?_
   have hg_c:ContinuousOn (fun τ=>g (c τ) i j) (Icc t₁ t₂) := ((h17 i j).continuousOn).comp hc_cont fun τ a4=>h7 (h66 τ a4)
   have hci:ContinuousOn (fun τ=>c' τ i) (Icc t₁ t₂) := (pJ i:Md m →L[ℝ] ℝ).continuous.comp_continuousOn hc'_cont
   have hcj:ContinuousOn (fun τ=>c' τ j) (Icc t₁ t₂) := (pJ j:Md m →L[ℝ] ℝ).continuous.comp_continuousOn hc'_cont
   exact (hg_c.mul hci).mul hcj
 have h80:ContinuousOn h26 (Icc t₁ t₂):=by
   refine ContinuousOn.add (continuousOn_finset_sum _ fun i _=>continuousOn_finset_sum _ fun j _=>?_)
     (continuousOn_const.mul (continuousOn_finset_sum _ fun i _=>continuousOn_finset_sum _ fun j _=>?_))
   · have hdf_c:ContinuousOn (fderiv ℝ (fun u=>g u i j)) (cA m z).target :=
       (((h17 i j).of_le (by simp:(1:WithTop ℕ∞)<=(∞ : WithTop ℕ∞))).continuousOn_fderivWithin
         (cA m z).open_target.uniqueDiffOn lRf).congr
         fun u hu=>(fderivWithin_of_isOpen (cA m z).open_target hu).symm
     have h1:ContinuousOn (fun τ=>fderiv ℝ (fun u=>g u i j) (x_γ τ) (φ τ•Δ)) (Icc t₁ t₂) := ContinuousOn.clm_apply (hdf_c.comp hx_cont fun τ a4=>(cA m z).map_source (h9 τ (b8 a4)))
         (((continuous_const.sub continuous_id).div_const _).smul continuous_const).continuousOn
     have hvi:ContinuousOn (fun τ=>v_γ τ i) (Icc t₁ t₂) := (pJ i:Md m →L[ℝ] ℝ).continuous.comp_continuousOn h43
     have hvj:ContinuousOn (fun τ=>v_γ τ j) (Icc t₁ t₂) := (pJ j:Md m →L[ℝ] ℝ).continuous.comp_continuousOn h43
     exact (h1.mul hvi).mul hvj
   · have hg_c:ContinuousOn (fun τ=>g (x_γ τ) i j) (Icc t₁ t₂) := ((h17 i j).continuousOn).comp hx_cont fun τ a4=>(cA m z).map_source (h9 τ (b8 a4))
     have hvj:ContinuousOn (fun τ=>v_γ τ j) (Icc t₁ t₂) := (pJ j:Md m →L[ℝ] ℝ).continuous.comp_continuousOn h43
     exact (hg_c.mul cOC).mul hvj
 have hE_int:∫ τ in t₁..t₂,E τ<=E_rhs:=by
   let h47:ℝ:=1+(1/(4*J ^ 2))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) + ((m:ℝ) ^ 2*h6*V ^ 2+(m:ℝ) ^ 2*h6*V/J + (m:ℝ) ^ 2*h6*V/(4*J))*‖Δ‖ ^ 2 + ((m:ℝ) ^ 2*h6/(4*J ^ 2))*‖Δ‖ ^ 3;have h94:=intervalIntegral.integral_mono_on (μ:=volume) b7.le
     (hE_cont.intervalIntegrable_of_Icc b7.le)
     ((show ContinuousOn (fun τ=>h26 τ+h47) (Icc t₁ t₂) from
       h80.add cOC).intervalIntegrable_of_Icc b7.le)
     (fun τ a4=>by dsimp only[h47];linarith[hE_le τ a4])
   rw[intervalIntegral.integral_add (h80.intervalIntegrable_of_Icc b7.le)
     intervalIntegrable_const,intervalIntegral.integral_const,sEm] at h94
   have hftc:∫ τ in t₁..t₂,h26 τ=F t₂-F t₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le b7.le
       (fun τ a4=>(hF_deriv τ a4).continuousWithinAt)
       (fun τ a4=>(hF_deriv τ ⟨a4.1.le,a4.2.le⟩).hasDerivAt (iMn a4.1 a4.2))
       (h80.intervalIntegrable_of_Icc b7.le)
   rw[hftc] at h94
   have hFt₂:F t₂=0:=by simp[F,φ]
   have hFt₁:F t₁=2*∑ i,∑ j,g (x_γ t₁) i j*Δ i*v_γ t₁ j:=by
     have hφ1:φ t₁=1:=by dsimp[φ,t₁,t₂];field_simp [h8.ne'];ring
     simp[F,hφ1]
   rw[hFt₂,hFt₁,zero_sub] at h94
   have ht₂₁:t₂-t₁=2*J:=by dsimp[t₁,t₂];ring
   rw[ht₂₁] at h94;have hconst_le:2*J*h47<=2*J+(1/(2*J))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) +
       C₁*‖Δ‖ ^ 2+C₂*‖Δ‖ ^ 3/J:=by
     have hexp:2*J*h47=2*J+(1/(2*J))*(∑ i,∑ j,g x₀ i j*Δ i*Δ j) + ((m:ℝ) ^ 2*h6*(2*V ^ 2*J+2*V+V/2))*‖Δ‖ ^ 2 +
         C₂*‖Δ‖ ^ 3/J:=by
       dsimp only[h47,C₂];field_simp [h8.ne'];ring
     rw[hexp];dsimp only[C₁];have hη_term:(m:ℝ) ^ 2*h6*(2*V ^ 2*J+2*V+V/2)*‖Δ‖ ^ 2 ≤
         (m:ℝ) ^ 2*h6*(2*V ^ 2*O+2*V+V/2)*‖Δ‖ ^ 2:=by
       gcongr
     linarith
   linarith
 let σ:ℝ->M:=(cA m z).symm∘c
 have hc_c1:ContDiffOn ℝ 1 c (Icc t₁ t₂):=by
   rw[contDiffOn_one_iff_derivWithin (uDI b7)]
   exact⟨fun τ a4=>(hc_deriv τ a4).differentiableWithinAt, hc'_cont.congr fun τ a4=>(hc_deriv τ a4).derivWithin (uDI b7 τ a4)⟩
 have hσ_c1:ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 m) 1 σ (Icc t₁ t₂):=by
   have hsymm_c1:ContMDiffOn (𝓡 m) (𝓡 m) 1 (cA m z).symm (cA m z).target :=
     (cMS (I:=𝓡 m) (H:=Md m)).of_le (by simp:(1:WithTop ℕ∞)<=(∞ : WithTop ℕ∞))
   exact hsymm_c1.comp (contMDiffOn_iff_contDiffOn.mpr hc_c1) fun τ a4=>h7 (h66 τ a4)
 have hE_nn:∀ τ∈Icc t₁ t₂,0<=E τ:=fun τ a4=>by
   dsimp only[E];rw[zE z (x:=c τ) (c' τ).ofLp];exact qNn _
 have hspeed_eq:∀ τ∈Icc t₁ t₂,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc t₁ t₂) τ 1‖=Real.sqrt (E τ):=by
   intro τ a4;have h39:σ τ∈(cA m z).source := (cA m z).map_target (h7 (h66 τ a4))
   have hcomp_eq:∀ u∈Icc t₁ t₂,(cA m z∘σ) u=c u:=fun u hu =>
     (cA m z).right_inv (h7 (h66 u hu))
   have hsq:=zo b7 a4 z hσ_c1.continuousOn h39
     ((hc_deriv τ a4).congr hcomp_eq (hcomp_eq τ a4))
   have hpt_c:cA m z (σ τ)=c τ:=hcomp_eq τ a4;rw[hpt_c] at hsq;exact (sq_eq_sq₀ (nNn _) (rSn _)).mp (hsq.trans (rSq2 (hE_nn τ a4)).symm)
 have hlen_le:∫⁻ τ in Icc t₁ t₂,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc t₁ t₂) τ 1‖ₑ ≤
     ENNReal.ofReal ((2*J+E_rhs)/2):=by
   have hpt:∀ τ∈Icc t₁ t₂,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc t₁ t₂) τ 1‖ₑ ≤
       ENNReal.ofReal ((1+E τ)/2):=fun τ a4=>by
     rw[← ofReal_norm,hspeed_eq τ a4];refine oRl ?_
     nlinarith[rSq2 (hE_nn τ a4),qNn (Real.sqrt (E τ)-1)]
   have hhalf_cont:ContinuousOn (fun τ=>(1+E τ)/2) (Icc t₁ t₂) := (continuousOn_const.add hE_cont).div_const 2
   calc ∫⁻ τ in Icc t₁ t₂,‖mfderivWithin 𝓘(ℝ,ℝ) (𝓡 m) σ (Icc t₁ t₂) τ 1‖ₑ
       ≤ ∫⁻ τ in Icc t₁ t₂,ENNReal.ofReal ((1+E τ)/2):=setLIntegral_mono_ae' mIc
         (Filter.Eventually.of_forall hpt)
     _=∫⁻ τ in Ioc t₁ t₂,ENNReal.ofReal ((1+E τ)/2) := setLIntegral_congr Ioc_ae_eq_Icc.symm
     _=ENNReal.ofReal (∫ τ in t₁..t₂,(1+E τ)/2):=by
         rw[intervalIntegral.integral_of_le b7.le]
         refine (ofReal_integral_eq_lintegral_ofReal
           (hhalf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
           (ae_restrict_of_forall_mem measurableSet_Ioc fun τ a4=>by
             change 0<=(1+E τ)/2
             linarith[hE_nn τ ⟨a4.1.le,a4.2⟩])).symm
     _<=ENNReal.ofReal ((2*J+E_rhs)/2):=by
         refine oRl ?_
         rw[intervalIntegral.integral_div,intervalIntegral.integral_add intervalIntegrable_const
           (hE_cont.intervalIntegrable_of_Icc b7.le),intervalIntegral.integral_const,sEm,mul_one]
         have ht₂₁:t₂-t₁=2*J:=by dsimp[t₁,t₂];ring
         linarith
 have hσ_t₁:σ t₁=(cA m z).symm (x_γ t₁+Δ):=by
   have hφ1:φ t₁=1:=by dsimp[φ,t₁,t₂];field_simp [h8.ne'];ring
   simp[σ,c,hφ1]
 have hσ_t₂:σ t₂=γ t₂:=by
   have hφ0:φ t₂=0:=by simp[φ]
   simp only[σ,Function.comp_apply,c,hφ0,zero_smul,add_zero,x_γ];exact (cA m z).left_inv (h9 t₂ (b8 (right_mem_Icc.mpr b7.le)))
 have hed:edist ((cA m z).symm (x_γ t₁+Δ)) (γ t₂)<=ENNReal.ofReal ((2*J+E_rhs)/2):=by
   rw[← hσ_t₁,← hσ_t₂,IsRiemannianManifold.out (I:=𝓡 m) (σ t₁) (σ t₂)];refine (Manifold.riemannianEDist_le_pathELength hσ_c1 rfl rfl b7.le).trans ?_
   rw[Manifold.pathELength_eq_lintegral_mfderivWithin_Icc];exact hlen_le
 have hdist_le:dist ((cA m z).symm (x_γ t₁+Δ)) (γ t₂)<=(2*J+E_rhs)/2:=by
   have hnn:0<=(2*J+E_rhs)/2:=by
     have:0<=∫ τ in t₁..t₂,E τ:=intervalIntegral.integral_nonneg b7.le fun τ a4=>hE_nn τ a4
     linarith
   rw[← ENNReal.ofReal_le_ofReal_iff hnn,← edist_dist];exact hed
 linarith
lemma qw {u w:Md m} (hu:‖u‖=1) (hwu:inner ℝ w u=0) : ∃ b3 hl:ℝ->Md m, b3 0=u/\hl 0=w ∧ (∀ s,‖b3 s‖=1) ∧ (∀ s,HasDerivAt b3 (hl s) s) ∧ (∀ s,inner ℝ (hl s) (b3 s)=0) ∧ ContinuousAt hl 0:=by
 let rad:ℝ->ℝ:=fun s=>(1+s ^ 2*‖w‖ ^ 2) ^ (-(1/2:ℝ))
 let rad':ℝ->ℝ:=fun s=>-(s*‖w‖ ^ 2)*(1+s ^ 2*‖w‖ ^ 2) ^ (-(3/2:ℝ))
 let b3:ℝ->Md m:=fun s=>rad s•(u+s•w)
 let hl:ℝ->Md m:=fun s=>rad' s•(u+s•w)+rad s•w
 have h24:∀ s,0 < 1+s ^ 2*‖w‖ ^ 2:=fun s=>by positivity
 have hrad_d:∀ s,HasDerivAt rad (rad' s) s:=fun s=>by
   have hpoly:HasDerivAt (fun τ:ℝ=>1+τ ^ 2*‖w‖ ^ 2) (2*s*‖w‖ ^ 2) s:=by simpa using (hDC s (1:ℝ)).fun_add ((hasDerivAt_pow 2 s).mul_const (‖w‖ ^ 2))
   have hr:=(Real.hasDerivAt_rpow_const (p:=-(1/2:ℝ)) (Or.inl (h24 s).ne')).comp s hpoly;refine hr.congr_deriv ?_
   dsimp only[rad']
   have hpow:-(1/2:ℝ)-1=-(3/2:ℝ):=by ring
   rw[hpow];ring
 have h19:∀ s,HasDerivAt b3 (hl s) s:=fun s=>by
   have hlin:HasDerivAt (fun τ:ℝ=>u+τ•w) w s:=by simpa using (hDC s u).fun_add ((hasDerivAt_id s).smul_const w)
   exact ((hrad_d s).fun_smul hlin).congr_deriv (add_comm _ _)
 have h63:∀ s,‖b3 s‖=1:=fun s=>by
   have hsq:‖u+s•w‖ ^ 2=1+s ^ 2*‖w‖ ^ 2:=by rw[norm_add_sq_real,hu,nSm,rNa,inner_smul_right,← real_inner_comm u w,hwu];simp[mul_pow]
   rw[nSm,rNa,aOp (Real.rpow_pos_of_pos (h24 s) _)]
   have hsq1:(rad s*‖u+s•w‖) ^ 2=1:=by rw[mul_pow,hsq];dsimp only[rad];rw[← Real.rpow_natCast,← Real.rpow_mul (h24 s).le];norm_num;rw[Real.rpow_neg_one,inv_mul_cancel₀ (h24 s).ne']
   dsimp only[rad] at hsq1;have hnn:0<=(1+s ^ 2*‖w‖ ^ 2) ^ (-(1/2:ℝ))*‖u+s•w‖ := mNn (Real.rpow_pos_of_pos (h24 s) _).le (nNn _);nlinarith
 have h44:∀ s,inner ℝ (hl s) (b3 s)=0:=fun s=>by
   have hd:HasDerivAt (fun τ=>inner ℝ (b3 τ) (b3 τ)) (2*inner ℝ (hl s) (b3 s)) s:=by
     have h1:=(h19 s).inner ℝ (h19 s);refine h1.congr_deriv ?_
     rw[real_inner_comm (b3 s) (hl s)];ring
   have hconst:(fun τ=>inner ℝ (b3 τ) (b3 τ))=fun _=>(1:ℝ):=by funext τ;rw[real_inner_self_eq_norm_sq,h63 τ,one_pow]
   rw[hconst] at hd;linarith[hd.unique (hDC s (1:ℝ))]
 have hu'c:ContinuousAt hl 0:=by
   have hrc1:ContinuousAt rad 0:=(hrad_d 0).continuousAt
   have hrc2:ContinuousAt rad' 0:=by
     dsimp only[rad']
     exact ((continuous_id.mul continuous_const).neg.mul
       (((continuous_const.add ((continuous_pow 2).mul continuous_const)).rpow_const
         fun x=>Or.inl (h24 x).ne'))).continuousAt
   exact (hrc2.smul (continuous_const.add (continuous_id.smul continuous_const)).continuousAt).add
     (hrc1.smul cAC)
 exact⟨b3,hl,by simp[b3,rad],by simp[hl,rad,rad'],h63,h19,h44,hu'c⟩
lemma yP {z:M} {x_γ v_γ ξ b4:ℝ->Md m} {o O C₁:ℝ}
   (k5:0 < O) (h14:x_γ o∈(cA m z).target)
   (h22:ξ o=0) (h87:HasDerivAt ξ (b4 o) o)
   (h76:ContinuousAt b4 o) (h62:ContinuousAt x_γ o) (hv_cont0:ContinuousAt v_γ o)
   (hQ₀_pos:0 < ∑ i,∑ j,chartMetric m z (x_γ o) i j*b4 o i*b4 o j) :
   ∃ J:ℝ,0 < J/\J < O ∧
     let t₁:=o-J;
     let L_val:=-(∑ i,∑ j,chartMetric m z (x_γ t₁) i j*ξ t₁ i*b4 t₁ j) - ∑ i,∑ j,fderiv ℝ (fun y=>chartMetric m z y i j) (x_γ t₁) (ξ t₁)*ξ t₁ i*v_γ t₁ j;
     (-L_val)+(1/(2*J))*(∑ i,∑ j,chartMetric m z (x_γ o) i j*ξ t₁ i*ξ t₁ j) +
       C₁*‖ξ t₁‖ ^ 2 < 0:=by
 let g:=chartMetric m z;let x₀:=x_γ o;let h50:ℝ:=∑ i,∑ j,g x₀ i j*b4 o i*b4 o j
 have h17:∀ i j:Fin m,ContDiffOn ℝ ∞ (fun y=>g y i j) (cA m z).target := fun i j=>zi z i j
 have h16:Tendsto (fun J:ℝ=>o-J) (𝓝[>] 0) (𝓝 o):=by
   have hc:Continuous (fun J:ℝ=>o-J):=continuous_const.sub continuous_id
   simpa using (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nLn
 have h53:Tendsto (fun J:ℝ=>J⁻¹•ξ (o-J)) (𝓝[>] 0) (𝓝 (-(b4 o))):=by
   have hd:HasDerivAt (fun J:ℝ=>ξ (o-J)) (-(b4 o)) 0:=by
     have h1:=(by simpa using h87:HasDerivAt ξ (b4 o) (o-0)).scomp (0:ℝ)
       (by simpa using (hDC (0:ℝ) o).fun_sub (hasDerivAt_id (0:ℝ)))
     simpa[Function.comp_def] using h1
   refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun J hη=>ne_of_gt hη)).congr' ?_
   filter_upwards[sMn] with J _
   simp[slope_def_module,h22]
 have hlim1:Tendsto (fun J:ℝ =>
     (∑ i,∑ j,g (x_γ (o-J)) i j*ξ (o-J) i*b4 (o-J) j)/J) (𝓝[>] 0) (𝓝 (-h50)):=by
   have kl:∀ᶠ J in 𝓝[>] (0:ℝ), (∑ i,∑ j,g (x_γ (o-J)) i j*ξ (o-J) i*b4 (o-J) j)/J =
       ∑ i,∑ j,g (x_γ (o-J)) i j*(J⁻¹•ξ (o-J)) i*b4 (o-J) j:=by
     filter_upwards[sMn] with J (hη:0 < J)
     rw[sDv];refine sCg rfl fun i _=>?_
     rw[sDv];refine sCg rfl fun j _=>?_
     simp only[pSa,sEm];field_simp [hη.ne']
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hgoal:-h50=∑ i,∑ j,g x₀ i j*(-(b4 o)) i*b4 o j:=by dsimp only[h50];simp[PiLp.neg_apply,sNg]
   rw[hgoal]
   refine tFS _ fun i _=>tFS _ fun j _=>?_
   have hg_t:Tendsto (fun J=>g (x_γ (o-J)) i j) (𝓝[>] 0) (𝓝 (g x₀ i j)) := (((h17 i j).continuousOn.continuousAt (x:=x_γ o)
       ((cA m z).open_target.mem_nhds h14)).comp h62).tendsto.comp h16
   have hξi_t:Tendsto (fun J=>(J⁻¹•ξ (o-J)) i) (𝓝[>] 0) (𝓝 ((-(b4 o)) i)) := (pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp h53
   have hηj_t:Tendsto (fun J=>b4 (o-J) j) (𝓝[>] 0) (𝓝 (b4 o j)) := ((pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.comp h76).tendsto.comp h16
   exact (hg_t.mul hξi_t).mul hηj_t
 have hlim2:Tendsto (fun J:ℝ =>
     (∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (ξ (o-J))*ξ (o-J) i*v_γ (o-J) j)/J)
     (𝓝[>] 0) (𝓝 0):=by
   have kl:∀ᶠ J in 𝓝[>] (0:ℝ), (∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (ξ (o-J))*ξ (o-J) i*v_γ (o-J) j)/J =
       ∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (J⁻¹•ξ (o-J))*ξ (o-J) i*v_γ (o-J) j:=by
     filter_upwards[sMn] with J (hη:0 < J)
     rw[sDv];refine sCg rfl fun i _=>?_
     rw[sDv];refine sCg rfl fun j _=>?_
     rw[map_smul,sEm];field_simp [hη.ne']
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hraw:Tendsto (fun J:ℝ=>∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (J⁻¹•ξ (o-J)) * ξ (o-J) i*v_γ (o-J) j) (𝓝[>] 0)
       (𝓝 (∑ i:Fin m,∑ j:Fin m,fderiv ℝ (fun y=>g y i j) x₀ (-(b4 o))*(0:ℝ)*v_γ o j)):=by
     refine tFS _ fun i _=>tFS _ fun j _=>?_
     have hdf_c:ContinuousAt (fderiv ℝ (fun y=>g y i j)) (x_γ o) := (((h17 i j).continuousOn_fderivWithin
         (cA m z).open_target.uniqueDiffOn (by simp)).congr
         fun y hy=>(fderivWithin_of_isOpen (cA m z).open_target hy).symm).continuousAt
         ((cA m z).open_target.mem_nhds h14)
     have h1:Tendsto (fun J=>fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (J⁻¹•ξ (o-J)))
         (𝓝[>] 0) (𝓝 (fderiv ℝ (fun y=>g y i j) x₀ (-(b4 o)))) :=
       (isBoundedBilinearMap_apply.continuous.continuousAt (x:=(fderiv ℝ (fun y=>g y i j) x₀,-(b4 o)))).tendsto.comp
         (((hdf_c.comp h62).tendsto.comp h16).prodMk_nhds h53)
     have h2:Tendsto (fun J=>ξ (o-J) i) (𝓝[>] 0) (𝓝 0):=by
       simpa[Function.comp_def,h22] using
         ((pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.comp
           h87.continuousAt).tendsto.comp h16
     have h3:Tendsto (fun J=>v_γ (o-J) j) (𝓝[>] 0) (𝓝 (v_γ o j)) := ((pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.comp hv_cont0).tendsto.comp h16
     exact (h1.mul h2).mul h3
   simpa using hraw
 have hlim3:Tendsto (fun J:ℝ =>
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ (o-J) i*ξ (o-J) j))/J) (𝓝[>] 0) (𝓝 (h50/2)):=by
   have kl:∀ᶠ J in 𝓝[>] (0:ℝ), ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ (o-J) i*ξ (o-J) j))/J =
       (1/2)*∑ i,∑ j,g x₀ i j*(J⁻¹•ξ (o-J)) i*(J⁻¹•ξ (o-J)) j:=by
     filter_upwards[sMn] with J (hη:0 < J)
     rw[mSm,mSm,sDv];refine sCg rfl fun i _=>?_
     rw[mSm,mSm,sDv];refine sCg rfl fun j _=>?_
     simp only[pSa,sEm];field_simp [hη.ne']
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hq:h50/2=(1/2)*∑ i,∑ j,g x₀ i j*(-(b4 o)) i*(-(b4 o)) j:=by dsimp only[h50];simp[PiLp.neg_apply];ring
   rw[hq]
   refine tendsto_const_nhds.mul (tFS _ fun i _=>tFS _ fun j _=>?_)
   have hξi:Tendsto (fun J=>(J⁻¹•ξ (o-J)) i) (𝓝[>] 0) (𝓝 ((-(b4 o)) i)) := (pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp h53
   have hξj:Tendsto (fun J=>(J⁻¹•ξ (o-J)) j) (𝓝[>] 0) (𝓝 ((-(b4 o)) j)) := (pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp h53
   exact (tendsto_const_nhds.mul hξi).mul hξj
 have hlim4:Tendsto (fun J:ℝ=>(C₁*‖ξ (o-J)‖ ^ 2)/J) (𝓝[>] 0) (𝓝 0):=by
   have kl:∀ᶠ J in 𝓝[>] (0:ℝ),(C₁*‖ξ (o-J)‖ ^ 2)/J =
       C₁*‖J⁻¹•ξ (o-J)‖*‖ξ (o-J)‖:=by
     filter_upwards[sMn] with J (hη:0 < J)
     rw[nSm,rNa,aOp (inv_pos.mpr hη)];field_simp [hη.ne']
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hraw:=(tCN (x:=C₁).mul h53.norm).mul
     (by simpa[h22] using (h87.continuousAt.tendsto.comp h16).norm)
   simpa using hraw
 have hcomb:=((hlim1.add hlim2).add hlim3).add hlim4
 have hval:-h50+0+h50/2+0=-(h50/2):=by ring
 rw[hval] at hcomb;have hev_η:∀ᶠ J in 𝓝[>] (0:ℝ),J < O ∧
     (((∑ i,∑ j,g (x_γ (o-J)) i j*ξ (o-J) i*b4 (o-J) j)/J + (∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ (o-J)) (ξ (o-J))*ξ (o-J) i*v_γ (o-J) j)/J) + ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ (o-J) i*ξ (o-J) j))/J) + (C₁*‖ξ (o-J)‖ ^ 2)/J < 0 :=
   fEa (nLn (iIm k5)) (hcomb.eventually (iIm (by dsimp[h50];linarith)))
 obtain⟨J,⟨h88,hneg⟩,h8⟩:=(hev_η.and sMn).exists
 refine⟨J,h8,h88,?_⟩
 have h33:=mul_neg_of_neg_of_pos hneg h8
 have halg:∀ a b c d e:ℝ,e≠0->(((a/e+b/e)+c/e)+d/e)*e=-(-a-b)+c+d := fun a b c d e he=>by field_simp [he];ring
 rw[halg _ _ _ _ J h8.ne'] at h33;exact h33
set_option maxHeartbeats 600000 in
lemma q2 {q z:M} {u w:Md m} {t₁:ℝ}
   (a5:0 < t₁)
   (ht₁_src:z1 (m:=m) q (z0 q u) t₁∈(cA m z).source)
   {b3 hl:ℝ->Md m} (kv:b3 0=u) (h64:hl 0=w)
   (h19:∀ s,HasDerivAt b3 (hl s) s)
   (hu'c0:ContinuousAt hl 0)
   {x_γ v_γ:ℝ->Md m} {ξ_t₁ η_t₁:Md m}
   {x_s v_s x_s':ℝ->Md m}
   (hx_γ_eq:x_γ=cA m z∘z1 (m:=m) q (z0 q u))
   (hv_γ_eq:v_γ=fun τ=>deriv x_γ τ)
   (hξ_eq:ξ_t₁=fderiv ℝ (fun v=>cA m z (z1 (m:=m) q v t₁)) (z0 q u) (z0 q w))
   (hη_eq:η_t₁=fderiv ℝ (fun v=>deriv (cA m z∘z1 (m:=m) q v) t₁) (z0 q u) (z0 q w))
   (hx_s_eq:x_s=fun s=>cA m z (z2 (m:=m) q (t₁•b3 s)))
   (hv_s_eq:v_s=fun s=>deriv (cA m z∘z1 (m:=m) q (z0 q (b3 s))) t₁)
   (hx_s'_eq:x_s'=fun s=>fderiv ℝ (cA m z∘z2 (m:=m) q) (t₁•b3 s) (t₁•hl s)) :
   (∀ᶠ s in 𝓝 (0:ℝ),z2 (m:=m) q (t₁•b3 s)∈(cA m z).source) ∧
   (∀ s,z2 (m:=m) q (t₁•b3 s)∈(cA m z).source->HasDerivAt x_s (x_s' s) s) ∧
   x_s' 0=ξ_t₁/\HasDerivAt v_s η_t₁ 0/\ContinuousAt x_s' 0/\x_s 0=x_γ t₁/\v_s 0=v_γ t₁:=by
 let a6:=z0 q u;let kj:=z0 q w
 have kk:z2 (m:=m) q (t₁•u)∈(cA m z).source:=by rw[zr];exact ht₁_src
 have h28:∀ᶠ s in 𝓝 (0:ℝ),z2 (m:=m) q (t₁•b3 s)∈(cA m z).source:=by
   have hu_t1:ContinuousAt (fun s=>t₁•b3 s) 0:=(h19 0).continuousAt.const_smul t₁
   have hcont:ContinuousAt (fun s=>z2 (m:=m) q (t₁•b3 s)) 0 := (zj q).continuousAt.comp hu_t1
   exact hcont.preimage_mem_nhds ((cA m z).open_source.mem_nhds (by rw[kv];exact kk))
 have hxs_d:∀ s,z2 (m:=m) q (t₁•b3 s)∈(cA m z).source->HasDerivAt x_s (x_s' s) s :=
   fun s hs=>by
     obtain⟨Ls,_,hds⟩:=zh q (t₁•b3 s) hs
     have h1:HasDerivAt (fun τ=>(cA m z∘z2 (m:=m) q) (t₁•b3 τ)) (Ls (t₁•hl s)) s := hds.hasFDerivAt.comp_hasDerivAt s ((h19 s).const_smul t₁)
     rw[hx_s_eq,hx_s'_eq];dsimp only;rw[hds.hasFDerivAt.fderiv];exact h1
 have h15:x_s' 0=ξ_t₁:=by
   have hb:(fun v:Md m=>(cA m z∘z2 (m:=m) q) (t₁•v)) =
       fun v=>cA m z (z1 (m:=m) q (z0 q v) t₁):=by
     funext v;simp[Function.comp_apply,zr]
   obtain⟨h86,_,ky⟩:=zh q (t₁•u) kk;obtain⟨h11,_,h29⟩:=z8 q a6 a5.le t₁ ⟨a5.le,lRf⟩ z ht₁_src
   have h35:HasFDerivAt (fun v:Md m=>(cA m z∘z2 (m:=m) q) (t₁•v))
       (h86.comp (t₁•cId ℝ (Md m))) u :=
     ky.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul t₁)
   have h36:HasFDerivAt (fun v=>cA m z (z1 (m:=m) q v t₁))
       ((cFs ℝ (Md m) (Md m)).comp h11) a6 :=
     ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h29).hasFDerivAt
   have h97:HasFDerivAt (fun v=>cA m z (z1 (m:=m) q (z0 q v) t₁))
       (((cFs ℝ (Md m) (Md m)).comp h11).comp
         (z0 q).toContinuousLinearMap) u:=by
     simpa[Function.comp_def] using h36.comp u (z0 q).toContinuousLinearMap.hasFDerivAt
   rw[hb] at h35
   have happ:=congrArg (fun L=>L w) (h35.unique h97)
   rw[hx_s'_eq,hξ_eq];dsimp only;rw[kv,h64,ky.hasFDerivAt.fderiv,h36.fderiv];exact happ
 have hvs_d0:HasDerivAt v_s η_t₁ 0:=by
   obtain⟨h11,_,h29⟩:=z8 q a6 a5.le t₁ ⟨a5.le,lRf⟩ z ht₁_src
   have hd_snd:HasFDerivAt (fun v=>deriv (cA m z∘z1 (m:=m) q v) t₁)
       ((cSn ℝ (Md m) (Md m)).comp h11) a6 :=
     ((cSn ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h29).hasFDerivAt
   have hd_u:HasFDerivAt (fun v=>deriv (cA m z∘z1 (m:=m) q (z0 q v)) t₁)
       (((cSn ℝ (Md m) (Md m)).comp h11).comp
         (z0 q).toContinuousLinearMap) (b3 0):=by
     rw[kv];simpa[Function.comp_def] using hd_snd.comp u (z0 q).toContinuousLinearMap.hasFDerivAt
   have kz:=hd_u.comp_hasDerivAt 0 (h19 0);rw[hv_s_eq,hη_eq,hd_snd.fderiv];rw[h64] at kz;exact kz
 have h32:ContinuousAt x_s' 0:=by
   rw[hx_s'_eq]
   have hu_t1:ContinuousAt (fun s=>t₁•b3 s) 0:=(h19 0).continuousAt.const_smul t₁
   have hfat:ContinuousAt (fderiv ℝ (cA m z∘z2 (m:=m) q)) (t₁•b3 0):=by rw[kv];exact ym q (t₁•u) kk
   exact (ContinuousAt.comp (f:=fun s=>t₁•b3 s) hfat hu_t1).clm_apply (hu'c0.const_smul t₁)
 have hxs0:x_s 0=x_γ t₁:=by rw[hx_s_eq,hx_γ_eq];dsimp only[Function.comp_apply];rw[kv,zr]
 have hvs0:v_s 0=v_γ t₁:=by rw[hv_s_eq,hv_γ_eq,hx_γ_eq];dsimp only;rw[kv]
 exact⟨h28,hxs_d,h15,hvs_d0,h32,hxs0,hvs0⟩
lemma yW {q z:M} {u w:Md m} {t₁:ℝ}
   (a5:0 < t₁)
   (ht₁_src:z1 (m:=m) q (z0 q u) t₁∈(cA m z).source)
   {b3 hl:ℝ->Md m} (kv:b3 0=u) (h64:hl 0=w)
   (h19:∀ s,HasDerivAt b3 (hl s) s) (h44:∀ s,inner ℝ (hl s) (b3 s)=0)
   (hu'c0:ContinuousAt hl 0)
   {x_γ v_γ:ℝ->Md m} {ξ_t₁ η_t₁:Md m}
   {x_s v_s Δ x_s':ℝ->Md m} {h h':ℝ->ℝ} {L_val:ℝ}
   (hx_γ_eq:x_γ=cA m z∘z1 (m:=m) q (z0 q u))
   (hv_γ_eq:v_γ=fun τ=>deriv x_γ τ)
   (hξ_eq:ξ_t₁=fderiv ℝ (fun v=>cA m z (z1 (m:=m) q v t₁)) (z0 q u) (z0 q w))
   (hη_eq:η_t₁=fderiv ℝ (fun v=>deriv (cA m z∘z1 (m:=m) q v) t₁) (z0 q u) (z0 q w))
   (hx_s_eq:x_s=fun s=>cA m z (z2 (m:=m) q (t₁•b3 s)))
   (hv_s_eq:v_s=fun s=>deriv (cA m z∘z1 (m:=m) q (z0 q (b3 s))) t₁)
   (hΔ_eq:Δ=fun s=>x_s s-x_γ t₁)
   (hh_eq:h=fun s=>∑ i,∑ j,chartMetric m z (x_γ t₁) i j*(Δ s) i*v_γ t₁ j)
   (hx_s'_eq:x_s'=fun s=>fderiv ℝ (cA m z∘z2 (m:=m) q) (t₁•b3 s) (t₁•hl s))
   (hh'_eq:h'=fun s =>
     (∑ i,∑ j,chartMetric m z (x_γ t₁) i j*(x_s' s) i*(v_γ t₁ j-v_s s j)) +
     ∑ i,∑ j,(chartMetric m z (x_γ t₁) i j-chartMetric m z (x_s s) i j)*(x_s' s) i*(v_s s) j)
   (hL_val_eq:L_val=-(∑ i,∑ j,chartMetric m z (x_γ t₁) i j*ξ_t₁ i*η_t₁ j) - ∑ i,∑ j,fderiv ℝ (fun y=>chartMetric m z y i j) (x_γ t₁) ξ_t₁*ξ_t₁ i*v_γ t₁ j) :
   (∀ᶠ s in 𝓝 (0:ℝ),z2 (m:=m) q (t₁•b3 s)∈(cA m z).source) ∧
   (∀ s,z2 (m:=m) q (t₁•b3 s)∈(cA m z).source->HasDerivAt h (h' s) s) ∧
   Tendsto (fun s:ℝ=>s⁻¹•Δ s) (𝓝[>] 0) (𝓝 ξ_t₁) ∧
   Tendsto (fun s:ℝ=>h' s/s) (𝓝[>] 0) (𝓝 L_val) ∧
   Tendsto (fun s:ℝ=>‖Δ s‖) (𝓝[>] 0) (𝓝 0):=by
 obtain⟨h28,hxs_d,h15,hvs_d0,h32,hxs0,hvs0⟩ := q2 a5 ht₁_src kv h64 h19 hu'c0
     hx_γ_eq hv_γ_eq hξ_eq hη_eq hx_s_eq hv_s_eq hx_s'_eq
 let g:=chartMetric m z
 have h17:∀ i j:Fin m,ContDiffOn ℝ ∞ (fun y=>g y i j) (cA m z).target := fun i j=>zi z i j
 have kk:z2 (m:=m) q (t₁•u)∈(cA m z).source:=by rw[zr];exact ht₁_src
 have h46:∀ s,z2 (m:=m) q (t₁•b3 s)∈(cA m z).source->HasDerivAt h (h' s) s :=
   fun s hs=>by
     have hΔ_d:HasDerivAt Δ (x_s' s) s:=by rw[hΔ_eq];exact (hxs_d s hs).sub_const (x_γ t₁)
     have hh_raw:HasDerivAt h (∑ i,∑ j,g (x_γ t₁) i j*(x_s' s) i*v_γ t₁ j) s:=by
       rw[hh_eq]
       refine hAS (u:=Finset.univ) fun i _=>hAS (u:=Finset.univ) fun j _=>?_
       have hΔi:HasDerivAt (fun τ=>(Δ τ) i) ((x_s' s) i) s := (pJ i:Md m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hΔ_d
       exact ((hDC s (g (x_γ t₁) i j)).mul hΔi).mul_const (v_γ t₁ j) |>.congr_deriv (by ring)
     have hgauss0:∑ i,∑ j,g (x_s s) i j*(x_s' s) i*(v_s s) j=0:=by
       have hgl:=zY q (t₁•b3 s) (t₁•hl s) hs
       have hinner0:inner ℝ (t₁•hl s) (t₁•b3 s)=0:=by rw[inner_smul_left,inner_smul_right,h44 s];simp
       rw[hinner0] at hgl;obtain⟨Ls,_,hds⟩:=zh q (t₁•b3 s) hs
       have hD_vel:fderiv ℝ (cA m z∘z2 (m:=m) q) (t₁•b3 s) (t₁•b3 s)=t₁•v_s s:=by
         have hb:cA m z∘z1 (m:=m) q (z0 q (b3 s)) =
             fun τ=>(cA m z∘z2 (m:=m) q) (τ•b3 s):=by
           funext τ;simp[Function.comp_apply,zr]
         have hline:HasDerivAt (fun τ:ℝ=>τ•b3 s) (b3 s) t₁:=by simpa using (hasDerivAt_id t₁).smul_const (b3 s)
         have kz:HasDerivAt (fun τ=>(cA m z∘z2 (m:=m) q) (τ•b3 s))
             (Ls (b3 s)) t₁:=by
           simpa[Function.comp_def] using hds.hasFDerivAt.comp_hasDerivAt t₁ hline
         have hv:v_s s=Ls (b3 s):=by rw[hv_s_eq];dsimp only;rw[hb,kz.deriv]
         rw[hds.hasFDerivAt.fderiv,map_smul,hv]
       dsimp only at hgl;rw[hD_vel] at hgl;have hfact:∑ i,∑ j,g (x_s s) i j*(x_s' s) i*(t₁•v_s s) j =
           t₁*∑ i,∑ j,g (x_s s) i j*(x_s' s) i*(v_s s) j:=by
         rw[mSm];refine sCg rfl fun i _=>?_
         rw[mSm];refine sCg rfl fun j _=>?_
         simp only[pSa,sEm];ring
       have hgl':∑ i,∑ j,g (x_s s) i j*(x_s' s) i*(t₁•v_s s) j=0:=by rw[hx_s_eq,hx_s'_eq];exact hgl
       rw[hfact] at hgl';exact (mul_eq_zero.mp hgl').resolve_left a5.ne'
     refine hh_raw.congr_deriv ?_
     have hdiff:(∑ i,∑ j,g (x_γ t₁) i j*(x_s' s) i*v_γ t₁ j) -
         (∑ i,∑ j,g (x_s s) i j*(x_s' s) i*(v_s s) j)=h' s:=by
       rw[hh'_eq];dsimp only[g];simp_rw[← sAd,← sSb]
       refine sCg rfl fun i _=>sCg rfl fun j _=>by ring
     linarith
 have h41:Tendsto (fun s:ℝ=>s⁻¹•Δ s) (𝓝[>] 0) (𝓝 ξ_t₁):=by
   have hd:HasDerivAt Δ ξ_t₁ 0:=by rw[hΔ_eq,← h15];exact (hxs_d 0 (by simpa[kv] using kk)).sub_const (x_γ t₁)
   refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun s hs=>ne_of_gt hs)).congr' ?_
   filter_upwards[sMn] with s _
   rw[hΔ_eq];simp[slope_def_module,hxs0]
 have hh'_div:Tendsto (fun s:ℝ=>h' s/s) (𝓝[>] 0) (𝓝 L_val):=by
   have hvs_div:Tendsto (fun s:ℝ=>s⁻¹•(v_γ t₁-v_s s)) (𝓝[>] 0) (𝓝 (-η_t₁)):=by
     have hd:HasDerivAt (fun s=>v_γ t₁-v_s s) (-η_t₁) 0:=by simpa using (hDC (0:ℝ) (v_γ t₁)).fun_sub hvs_d0
     refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun s hs=>ne_of_gt hs)).congr' ?_
     filter_upwards[sMn] with s _
     simp[slope_def_module,hvs0]
   have hg_div:∀ i j:Fin m,Tendsto (fun s:ℝ=>(g (x_γ t₁) i j-g (x_s s) i j)/s) (𝓝[>] 0)
       (𝓝 (-(fderiv ℝ (fun y=>g y i j) (x_γ t₁) ξ_t₁))):=fun i j=>by
     have hgd:HasDerivAt (fun s=>g (x_γ t₁) i j-g (x_s s) i j)
         (-(fderiv ℝ (fun y=>g y i j) (x_γ t₁) ξ_t₁)) 0:=by
       have hxt₁_tar:x_γ t₁∈(cA m z).target:=by rw[hx_γ_eq];exact (cA m z).map_source ht₁_src
       have hdiff_g:DifferentiableAt ℝ (fun y=>g y i j) (x_γ t₁) :=
         ((h17 i j).differentiableOn (by simp) _ hxt₁_tar).differentiableAt
           ((cA m z).open_target.mem_nhds hxt₁_tar)
       have hxs_d0:HasDerivAt x_s ξ_t₁ 0:=by rw[← h15];exact hxs_d 0 (by simpa[kv] using kk)
       have kz:HasDerivAt (fun s=>g (x_s s) i j) (fderiv ℝ (fun y=>g y i j) (x_γ t₁) ξ_t₁) 0:=by
         have hfd_xs0:HasFDerivAt (fun y=>g y i j) (fderiv ℝ (fun y=>g y i j) (x_γ t₁)) (x_s 0):=by rw[hxs0];exact hdiff_g.hasFDerivAt
         exact hfd_xs0.comp_hasDerivAt 0 hxs_d0
       simpa using (hDC (0:ℝ) (g (x_γ t₁) i j)).fun_sub kz
     refine ((hasDerivAt_iff_tendsto_slope.mp hgd).mono_left (nhdsWithin_mono 0 fun s hs=>ne_of_gt hs)).congr' ?_
     filter_upwards[sMn] with s _
     simp[slope_def_field,hxs0,div_eq_inv_mul]
   have kl:∀ᶠ s in 𝓝[>] (0:ℝ),h' s/s = (∑ i,∑ j,g (x_γ t₁) i j*(x_s' s) i*(s⁻¹•(v_γ t₁-v_s s)) j) +
       ∑ i,∑ j,((g (x_γ t₁) i j-g (x_s s) i j)/s)*(x_s' s) i*(v_s s) j:=by
     filter_upwards[sMn] with s (hs:0 < s)
     rw[hh'_eq];dsimp only[g];rw[add_div,sDv,sDv];congr 1
     · refine sCg rfl fun i _=>?_;rw[sDv]
       refine sCg rfl fun j _=>?_
       simp only[pSa,pBa,sEm];field_simp [hs.ne']
     · refine sCg rfl fun i _=>?_;rw[sDv]
       refine sCg rfl fun j _=>by ring
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hL_eq:L_val=(∑ i,∑ j,g (x_γ t₁) i j*ξ_t₁ i*(-η_t₁) j) +
       ∑ i,∑ j,(-(fderiv ℝ (fun y=>g y i j) (x_γ t₁) ξ_t₁))*ξ_t₁ i*(v_γ t₁) j:=by
     rw[hL_val_eq];dsimp only[g];simp only[PiLp.neg_apply,mul_neg,neg_mul,sNg];exact sub_eq_add_neg _ _
   rw[hL_eq]
   refine (tFS Finset.univ fun i _=>tFS Finset.univ fun j _=>?_).add
     (tFS Finset.univ fun i _=>tFS Finset.univ fun j _=>?_)
   · have h1:Tendsto (fun s=>(x_s' s) i) (𝓝[>] 0) (𝓝 (ξ_t₁ i)):=by
       simpa[Function.comp_def,h15] using ((pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.comp
         h32).tendsto.mono_left nLn
     have h2:Tendsto (fun s=>(s⁻¹•(v_γ t₁-v_s s)) j) (𝓝[>] 0) (𝓝 ((-η_t₁) j)) := (pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hvs_div
     exact (tCN (x:=g (x_γ t₁) i j).mul h1).mul h2
   · have h1:Tendsto (fun s=>(x_s' s) i) (𝓝[>] 0) (𝓝 (ξ_t₁ i)):=by
       simpa[Function.comp_def,h15] using ((pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.comp
         h32).tendsto.mono_left nLn
     have h2:Tendsto (fun s=>(v_s s) j) (𝓝[>] 0) (𝓝 ((v_γ t₁) j)):=by
       simpa[Function.comp_def,hvs0] using ((pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.comp
         hvs_d0.continuousAt).tendsto.mono_left nLn
     exact ((hg_div i j).mul h1).mul h2
 have h61:Tendsto (fun s=>‖Δ s‖) (𝓝[>] 0) (𝓝 0):=by
   have hd:=(hxs_d 0 (by simpa[kv] using kk)).sub_const (x_γ t₁)
   rw[hΔ_eq];simpa[hxs0] using (hd.continuousAt.tendsto.mono_left nLn).norm
 exact⟨h28,h46,h41,hh'_div,h61⟩
set_option maxHeartbeats 400000 in
lemma q8 {q z:M} {u w:Md m} {o O ko h6 V J:ℝ}
   (hu:‖u‖=1) (hwu:inner ℝ w u=0)
   (k5:0 < O) (hrc':0 < ko) (k8:0<=h6) (k9:0<=V)
   (h8:0 < J) (h88:J < O) (a5:0 < o-J)
   (h9:∀ τ∈Icc (o-O) (o+O),z1 (m:=m) q (z0 q u) τ∈(cA m z).source)
   (h56:closedBall (cA m z (z1 (m:=m) q (z0 q u) o)) ko⊆(cA m z).target)
   (k1:∀ τ∈Icc (o-O) (o+O), cA m z (z1 (m:=m) q (z0 q u) τ) ∈ closedBall (cA m z (z1 (m:=m) q (z0 q u) o)) (ko/2))
   (k6:∀ τ∈Icc (o-O) (o+O), ∑ i,∑ j,chartMetric m z (cA m z (z1 (m:=m) q (z0 q u) τ)) i j * deriv (cA m z∘z1 (m:=m) q (z0 q u)) τ i * deriv (cA m z∘z1 (m:=m) q (z0 q u)) τ j=1)
   (k3:∀ τ∈Icc (o-O) (o+O), ‖deriv (cA m z∘z1 (m:=m) q (z0 q u)) τ‖<=V)
   (k4:∀ i j:Fin m,∀ y∈closedBall (cA m z (z1 (m:=m) q (z0 q u) o)) ko, ‖fderiv ℝ (fun u=>chartMetric m z u i j) y‖<=h6)
   (k7:∀ i j:Fin m,∀ y∈closedBall (cA m z (z1 (m:=m) q (z0 q u) o)) ko, ‖fderiv ℝ (fderiv ℝ (fun u=>chartMetric m z u i j)) y‖<=h6)
   (hB_neg :
     let a6:=z0 q u;let kj:=z0 q w;let x_γ:=cA m z∘z1 (m:=m) q a6
     let v_γ:=fun τ=>deriv x_γ τ
     let ξ:=fun τ=>fderiv ℝ (fun v=>cA m z (z1 (m:=m) q v τ)) a6 kj
     let b4:=fun τ=>fderiv ℝ (fun v=>deriv (cA m z∘z1 (m:=m) q v) τ) a6 kj
     let t₁:=o-J;let C₁:ℝ:=(m:ℝ) ^ 2*h6*(2*V ^ 2*O+2*V+V/2)
     let L_val:=-(∑ i,∑ j,chartMetric m z (x_γ t₁) i j*ξ t₁ i*b4 t₁ j) - ∑ i,∑ j,fderiv ℝ (fun y=>chartMetric m z y i j) (x_γ t₁) (ξ t₁)*ξ t₁ i*v_γ t₁ j
     (-L_val)+(1/(2*J))*(∑ i,∑ j,chartMetric m z (x_γ o) i j*ξ t₁ i*ξ t₁ j) + C₁*‖ξ t₁‖ ^ 2 < 0) :
   ∃ u':Md m,‖u'‖=1 ∧
     dist (z2 (m:=m) q ((o-J)•u')) (z2 (m:=m) q ((o+J)•u)) < 2*J:=by
 let a6:=z0 q u;let kj:=z0 q w;let γ:=z1 (m:=m) q a6
 have kq:∀ t:ℝ,γ t=z2 (m:=m) q (t•u):=fun t=>(zr q u t).symm
 let x_γ:=cA m z∘γ
 let v_γ:=fun τ=>deriv x_γ τ
 let g:=chartMetric m z;let x₀:=x_γ o
 let ξ:=fun τ=>fderiv ℝ (fun v=>cA m z (z1 (m:=m) q v τ)) a6 kj
 let b4:=fun τ=>fderiv ℝ (fun v=>deriv (cA m z∘z1 (m:=m) q v) τ) a6 kj
 let t₁:=o-J;let t₂:=o+J;let C₁:ℝ:=(m:ℝ) ^ 2*h6*(2*V ^ 2*O+2*V+V/2);let C₂:ℝ:=(m:ℝ) ^ 2*h6/2
 let L_val:ℝ:=-(∑ i,∑ j,g (x_γ t₁) i j*ξ t₁ i*b4 t₁ j) - ∑ i,∑ j,fderiv ℝ (fun y=>g y i j) (x_γ t₁) (ξ t₁)*ξ t₁ i*v_γ t₁ j
 let α:ℝ:=-((-L_val)+(1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2)
 have hα_pos:0 < α:=by
   have hB':(-L_val)+(1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2 < 0:=hB_neg;dsimp only[α];linarith
 have ht₁_Icc:t₁∈Icc (o-O) (o+O):=⟨by dsimp[t₁];linarith,by dsimp[t₁];linarith⟩
 have h17:∀ i j:Fin m,ContDiffOn ℝ ∞ (fun y=>g y i j) (cA m z).target := fun i j=>zi z i j
 obtain⟨b3,hl,kv,h64,h63,h19,h44,hu'c0⟩:=qw hu hwu
 let x_s:ℝ->Md m:=fun s=>cA m z (z2 (m:=m) q (t₁•b3 s))
 let v_s:ℝ->Md m:=fun s=>deriv (cA m z∘z1 (m:=m) q (z0 q (b3 s))) t₁
 let Δ:ℝ->Md m:=fun s=>x_s s-x_γ t₁
 let h:ℝ->ℝ:=fun s=>∑ i,∑ j,g (x_γ t₁) i j*(Δ s) i*v_γ t₁ j
 let x_s':ℝ->Md m:=fun s=>fderiv ℝ (cA m z∘z2 (m:=m) q) (t₁•b3 s) (t₁•hl s)
 let h':ℝ->ℝ:=fun s =>
   (∑ i,∑ j,g (x_γ t₁) i j*(x_s' s) i*(v_γ t₁ j-v_s s j)) +
   ∑ i,∑ j,(g (x_γ t₁) i j-g (x_s s) i j)*(x_s' s) i*(v_s s) j
 have hxs0:x_s 0=x_γ t₁:=by simp[x_s,x_γ,kv,← kq t₁,γ]
 obtain⟨h28,h46,h41,hh'_div,h61⟩ := yW a5 (h9 t₁ ht₁_Icc) kv h64 h19 h44 hu'c0
     (x_γ:=x_γ) (v_γ:=v_γ) (ξ_t₁:=ξ t₁) (η_t₁:=b4 t₁)
     (x_s:=x_s) (v_s:=v_s) (Δ:=Δ) (h:=h) (x_s':=x_s') (h':=h') (L_val:=L_val)
     rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
 have hQ_lim:Tendsto (fun s:ℝ =>
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j)+C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J)/s ^ 2)
     (𝓝[>] 0) (𝓝 ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2)):=by
   have kl:∀ᶠ s in 𝓝[>] (0:ℝ), ((1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j)+C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J)/s ^ 2 = (1/(2*J))*(∑ i,∑ j,g x₀ i j*(s⁻¹•Δ s) i*(s⁻¹•Δ s) j) +
       C₁*‖s⁻¹•Δ s‖ ^ 2+(C₂/J)*‖s⁻¹•Δ s‖ ^ 2*‖Δ s‖:=by
     filter_upwards[sMn] with s (hs:0 < s)
     rw[nSm,rNa,aOp (inv_pos.mpr hs),add_div,add_div];congr 1
     · congr 1
       · rw[mul_div_assoc,sDv];congr 1
         refine sCg rfl fun i _=>?_;rw[sDv]
         refine sCg rfl fun j _=>?_
         simp only[pSa,sEm];field_simp [hs.ne']
       · field_simp [hs.ne']
     · field_simp [hs.ne',h8.ne']
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have hcomb:=((tCN (x:=1/(2*J)).mul (tFS Finset.univ fun i _ =>
     tFS Finset.univ fun j _ =>
       (tCN (x:=g x₀ i j).mul
         ((pJ i:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp h41)).mul
       ((pJ j:Md m →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp h41))).add
     (tCN (x:=C₁).mul (h41.norm.pow 2))).add
     ((tCN (x:=C₂/J).mul (h41.norm.pow 2)).mul h61)
   simpa using hcomb
 obtain⟨s₁,hs₁,hsub_s₁⟩:=Metric.mem_nhds_iff.mp h28
 obtain⟨s₂,hs₂,hsub_s₂⟩:=Metric.mem_nhdsWithin_iff.mp (hh'_div.eventually (iOm (by linarith:L_val-α/4 < L_val)))
 have hev_small:∀ᶠ s in 𝓝[>] (0:ℝ),s < min s₁ s₂/\‖Δ s‖<=ko/2 ∧
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j)+C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J)/s ^ 2 <
       (1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2+α/4:=by
   have hΔ_small:∀ᶠ s in 𝓝[>] (0:ℝ),‖Δ s‖ < ko/2 :=
     h61.eventually (iIm (by positivity:(0:ℝ) < ko/2))
   exact fEa (nLn (iIm (ltM hs₁ hs₂)))
     ((hΔ_small.mono fun _ h=>h.le).and (hQ_lim.eventually (iIm (by linarith))))
 obtain⟨s,⟨hs_lt,hΔ_le,hQ_lt⟩,hs_pos⟩:=(hev_small.and sMn).exists
 have h39:∀ σ∈Icc 0 s,z2 (m:=m) q (t₁•b3 σ)∈(cA m z).source:=fun σ hσ =>
   hsub_s₁ (by rw[mem_ball,rDe,sub_zero,aOn hσ.1];exact hσ.2.trans_lt (hs_lt.trans_le (mnL _ _)))
 let Φ:ℝ->ℝ:=fun σ=>h σ-(1/2)*(L_val-α/4)*σ ^ 2
 have hΦ_mono:MonotoneOn Φ (Icc 0 s):=by
   refine monotoneOn_of_deriv_nonneg (cIc 0 s) ?_ ?_ ?_
   · exact fun σ hσ=>((h46 σ (h39 σ hσ)).fun_sub
       ((hasDerivAt_pow 2 σ).const_mul ((1/2)*(L_val-α/4)))).continuousAt.continuousWithinAt
   · exact fun σ hσ=>((h46 σ (h39 σ (interior_subset hσ))).fun_sub
       ((hasDerivAt_pow 2 σ).const_mul ((1/2)*(L_val-α/4)))).differentiableAt.differentiableWithinAt
   · intro σ hσ;rw[interior_Icc] at hσ
     have hd:HasDerivAt Φ (h' σ-(L_val-α/4)*σ) σ:=by
       refine ((h46 σ (h39 σ ⟨hσ.1.le,hσ.2.le⟩)).fun_sub
         ((hasDerivAt_pow 2 σ).const_mul ((1/2)*(L_val-α/4)))).congr_deriv ?_;ring
     rw[hd.deriv];have hdiv:L_val-α/4 < h' σ/σ :=
       hsub_s₂ ⟨by rw[mem_ball,rDe,sub_zero,aOp hσ.1];exact hσ.2.trans (hs_lt.trans_le (mnR _ _)),hσ.1⟩
     have h33:=mLtR hdiv hσ.1;rw[div_mul_cancel₀ _ hσ.1.ne'] at h33;linarith
 have hh_ge:(1/2)*(L_val-α/4)*s ^ 2<=h s:=by
   have h0:=hΦ_mono ⟨lRf,hs_pos.le⟩ ⟨hs_pos.le,lRf⟩ hs_pos.le
   have hΦ0:Φ 0=0:=by simp[Φ,h,Δ,hxs0]
   dsimp only[Φ] at h0;linarith
 have hQ_mul:(1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j)+C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J <
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2+α/4)*s ^ 2:=by
   have:=mLtR hQ_lt (sq_pos_of_pos hs_pos)
   rwa [div_mul_cancel₀ _ (sq_pos_of_pos hs_pos).ne'] at this
 have hE_lt:2*J-2*h s+(1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j) +
     C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J < 2*J:=by
   have halg:∀ L H Q Q0 a s2:ℝ,0 < a->0 < s2 →
       (1/2)*(L-a/4)*s2<=H->Q < (Q0+a/4)*s2->-L+Q0=-a →
       2*J-2*H+Q < 2*J:=fun L H Q Q0 a s2 ha hs2 h1 h2 h3=>by nlinarith
   have hα_eq:-L_val+((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2)=-α:=by dsimp only[α];ring
   have hE_tmp:=halg L_val (h s)
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*(Δ s) i*(Δ s) j)+C₁*‖Δ s‖ ^ 2+C₂*‖Δ s‖ ^ 3/J)
     ((1/(2*J))*(∑ i,∑ j,g x₀ i j*ξ t₁ i*ξ t₁ j)+C₁*‖ξ t₁‖ ^ 2)
     α (s ^ 2) hα_pos (sq_pos_of_pos hs_pos) hh_ge hQ_mul hα_eq
   linarith only [hE_tmp]
 have h81:=yE k5 hrc' k8 k9 (z4 q a6)
   h9 h56 k1 k6 k3 k4 k7 h8 h88.le hΔ_le hE_lt
 have hpt_eq:(cA m z).symm (x_γ t₁+Δ s)=z2 (m:=m) q (t₁•b3 s):=by
   rw[show x_γ t₁+Δ s=x_s s by simp[Δ]]
   exact (cA m z).left_inv (h39 s ⟨hs_pos.le,lRf⟩)
 rw[hpt_eq,show z1 (m:=m) q a6 (o+J)=z2 (m:=m) q ((o+J)•u) from kq t₂] at h81;exact⟨b3 s,h63 s,h81⟩
set_option maxHeartbeats 400000 in
lemma qr (q:M) {u:Md m} (hu:‖u‖=1) {o:ℝ}
   (ht₀:0 < o) (hmin:zH (m:=m) q u o) :
   let z:=z2 (m:=m) q (o•u)
   Function.Injective (fderiv ℝ (cA m z∘z2 (m:=m) q) (o•u)):=by
 suffices ∀ z:M,z=z2 (m:=m) q (o•u) →
     Function.Injective (fderiv ℝ (cA m z∘z2 (m:=m) q) (o•u)) from this _ rfl
 intro z hz_def
 have hz_src:z2 (m:=m) q (o•u)∈(cA m z).source:=by rw[← hz_def];exact mCS (Md m) z
 by_contra h45
 rw[injective_iff_map_eq_zero] at h45
 push Not at h45
 obtain⟨w,hDw,hw_ne⟩:=h45
 have hwu:inner ℝ w u=0:=by
   have hgl:=zY q (o•u) w hz_src;simp only[hDw,PiLp.zero_apply,mul_zero,zero_mul,sCz,inner_smul_right] at hgl;exact (mul_eq_zero.mp hgl.symm).resolve_left ht₀.ne'
 obtain⟨_,k_min,hk_min⟩:=hmin;let L:ℝ:=o+1/((k_min:ℝ)+1)
 have hL_gt:o < L:=by dsimp[L];linarith[show (0:ℝ) < 1/((k_min:ℝ)+1) by positivity]
 have hL_min:zG (m:=m) q u L:=hk_min;have hL_pos:0 < L:=ht₀.trans hL_gt;let a6:Md m:=z0 q u;let kj:Md m:=z0 q w;let γ:ℝ->M:=z1 (m:=m) q a6
 have kq:∀ t:ℝ,γ t=z2 (m:=m) q (t•u):=fun t=>(zr q u t).symm
 have h13:z=γ o:=hz_def.trans (kq o).symm;let x_γ:ℝ->Md m:=cA m z∘γ
 let v_γ:ℝ->Md m:=fun τ=>deriv x_γ τ
 let g:=chartMetric m z;let x₀:Md m:=cA m z (γ o)
 have h14:x₀∈(cA m z).target:=by dsimp[x₀];rw[← h13];exact mCT _ _
 obtain⟨k2,a1,h7⟩:=Metric.isOpen_iff.mp (cA m z).open_target x₀ h14;let ko:=k2/2
 have hrc':0 < ko:=by positivity
 have h56:closedBall x₀ ko⊆(cA m z).target :=
   (closedBall_subset_ball (by dsimp[ko];linarith)).trans h7
 have h40:ContinuousAt γ o := ((z4 q a6).1 o (mem_univ _)).continuousAt Filter.univ_mem;have hsrc_nhds:γ ⁻¹' (cA m z).source∈𝓝 o := h40.preimage_mem_nhds ((cA m z).open_source.mem_nhds (h13 ▸ mCS _ _))
 have hx_nhds:x_γ ⁻¹' ball x₀ (ko/2)∈𝓝 o := ((cA m z).continuousOn.continuousAt
     ((cA m z).open_source.mem_nhds (h13 ▸ mCS _ _)) |>.comp h40).preimage_mem_nhds
     (ball_mem_nhds x₀ (by positivity))
 obtain⟨δ₁,hδ₁,hsub_δ₁⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem hsrc_nhds hx_nhds);let O:ℝ:=min (δ₁/2) (min (o/2) ((L-o)/2))
 have k5:0 < O:=ltM (by positivity) (ltM (by positivity) (by linarith))
 have hδz_t₀:O < o:=lEL (mnR _ _) (lEL (mnL _ _) (by linarith))
 have hδz_L:o+O < L:=by
   have:O<=(L-o)/2:=(mnR _ _).trans (mnR _ _)
   linarith
 have h9:∀ τ∈Icc (o-O) (o+O),γ τ∈(cA m z).source:=fun τ a4 =>
   (hsub_δ₁ (by rw[mem_ball,rDe,abs_lt];have:O<=δ₁/2:=mnL _ _;constructor<;>linarith[a4.1,a4.2])).1
 have k1:∀ τ∈Icc (o-O) (o+O),x_γ τ∈closedBall x₀ (ko/2):=fun τ a4 =>
   ball_subset_closedBall (hsub_δ₁ (by rw[mem_ball,rDe,abs_lt];have:O<=δ₁/2:=mnL _ _;constructor<;>linarith[a4.1,a4.2])).2
 have hγ_univ:ze m γ univ:=z4 q a6;have kg:=zk hγ_univ h9
 have hspd:=yp (B:=L+1) (by linarith) (za q a6)
   (zd q a6).hasDerivWithinAt
   (zs (z4 q a6) (subset_univ _))
 have hspd_eq1:Real.sqrt (∑ i,∑ j,chartMetric m q (cA m q q) i j*a6 i*a6 j)=1:=by rw[zm q u,hu,one_pow,Real.sqrt_one]
 have k6:∀ τ∈Icc (o-O) (o+O),
     ∑ i,∑ j,g (x_γ τ) i j*v_γ τ i*v_γ τ j=1:=fun τ a4=>by
   have hτ_Ico:τ∈Ico 0 (L+1):=⟨by linarith[a4.1],by linarith[a4.2]⟩
   have hd_Icc:HasDerivWithinAt x_γ (v_γ τ) (Icc (o-O) (o+O)) τ:=by
     simpa[Function.comp_def,z7,x_γ,v_γ] using
       (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ (kg τ a4)
   have hnbhd_Ico:γ ⁻¹' (cA m z).source∈𝓝 τ := (((z4 q a6).1 τ (mem_univ _)).continuousAt Filter.univ_mem).preimage_mem_nhds
       ((cA m z).open_source.mem_nhds (h9 τ a4))
   obtain⟨ε,hε,hsub_ε⟩:=Metric.mem_nhds_iff.mp hnbhd_Ico;have hode_ε:=zk (z4 q a6)
     (a:=τ-ε/2) (b:=τ+ε/2) (p:=z) (fun s hs=>hsub_ε (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[hs.1,hs.2]))
   have hd_at:HasDerivAt x_γ (v_γ τ) τ:=by
     have h1:HasDerivWithinAt x_γ (v_γ τ) (Icc (τ-ε/2) (τ+ε/2)) τ:=by
       simpa[Function.comp_def,z7,x_γ,v_γ] using
         (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt τ
           (hode_ε τ ⟨by linarith,by linarith⟩)
     exact h1.hasDerivAt (iMn (by linarith) (by linarith))
   have h2:=hspd.2 τ hτ_Ico z (h9 τ a4) (v_γ τ) hd_at.hasDerivWithinAt;rw[hspd_eq1,one_pow] at h2;exact h2
 have h43:ContinuousOn v_γ (Icc (o-O) (o+O)) := continuous_snd.comp_continuousOn (fun τ a4=>(kg τ a4).continuousWithinAt)
 obtain⟨M_v₀,hMv₀⟩:=isCompact_Icc.exists_bound_of_continuousOn h43;let V:=max M_v₀ 0;have k9:0<=V:=mxR _ _
 have k3:∀ τ∈Icc (o-O) (o+O),‖v_γ τ‖<=V:=fun τ a4=>(hMv₀ τ a4).trans (mxL _ _)
 have h17:∀ i j:Fin m,ContDiffOn ℝ ∞ (fun y=>g y i j) (cA m z).target := fun i j=>zi z i j
 have hex_Cg:∃ h6:ℝ,0<=h6 ∧
     (∀ i j:Fin m,∀ y∈closedBall x₀ ko,‖fderiv ℝ (fun u=>g u i j) y‖<=h6) ∧
     (∀ i j:Fin m,∀ y∈closedBall x₀ ko,‖fderiv ℝ (fderiv ℝ (fun u=>g u i j)) y‖<=h6):=by
   have h1:∀ p:Fin m × Fin m,∃ C:ℝ,0<=C ∧
       (∀ y∈closedBall x₀ ko,‖fderiv ℝ (fun u=>g u p.1 p.2) y‖<=C) ∧
       (∀ y∈closedBall x₀ ko,‖fderiv ℝ (fderiv ℝ (fun u=>g u p.1 p.2)) y‖<=C):=fun ⟨i,j⟩=>by
     have hdf1_cd:ContDiffOn ℝ ∞ (fderiv ℝ (fun u=>g u i j)) (cA m z).target :=
       ((h17 i j).fderivWithin (cA m z).open_target.uniqueDiffOn (by simp)).congr
         fun y hy=>(fderivWithin_of_isOpen (cA m z).open_target hy).symm
     have hdf2_cd:ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (fun u=>g u i j))) (cA m z).target :=
       (hdf1_cd.fderivWithin (cA m z).open_target.uniqueDiffOn (by simp)).congr
         fun y hy=>(fderivWithin_of_isOpen (cA m z).open_target hy).symm
     have hdf1_norm:ContinuousOn (fun y=>‖fderiv ℝ (fun u=>g u i j) y‖) (closedBall x₀ ko) := (continuous_norm (E:=Md m →L[ℝ] ℝ)).comp_continuousOn (hdf1_cd.continuousOn.mono h56)
     have hdf2_norm:ContinuousOn (fun y=>‖fderiv ℝ (fderiv ℝ (fun u=>g u i j)) y‖) (closedBall x₀ ko) := (continuous_norm (E:=Md m →L[ℝ] Md m →L[ℝ] ℝ)).comp_continuousOn (hdf2_cd.continuousOn.mono h56)
     obtain⟨A,hA⟩:=(isCompact_closedBall x₀ ko).exists_bound_of_continuousOn hdf1_norm;obtain⟨B,hB⟩:=(isCompact_closedBall x₀ ko).exists_bound_of_continuousOn hdf2_norm
     exact⟨max 0 (max A B),mxL _ _,
       fun y hy=>((le_abs_self _).trans (by simpa[rNa] using hA y hy :
         |‖fderiv ℝ (fun u=>g u i j) y‖|<=A)).trans ((mxL A B).trans (mxR 0 _)),
       fun y hy=>((le_abs_self _).trans (by simpa[rNa] using hB y hy :
         |‖fderiv ℝ (fderiv ℝ (fun u=>g u i j)) y‖|<=B)).trans ((mxR A B).trans (mxR 0 _))⟩
   choose C hC using h1
   refine⟨∑ p:Fin m × Fin m,C p,sNn fun p _=>(hC p).1, fun i j y hy=>((hC (i,j)).2.1 y hy).trans
       (Finset.single_le_sum (f:=C) (fun p _=>(hC p).1) (fMu (i,j))),
     fun i j y hy=>((hC (i,j)).2.2 y hy).trans
       (Finset.single_le_sum (f:=C) (fun p _=>(hC p).1) (fMu (i,j)))⟩
 obtain⟨h6,k8,k4,k7⟩:=hex_Cg
 let ξ:ℝ->Md m:=fun τ=>fderiv ℝ (fun v=>cA m z (z1 (m:=m) q v τ)) a6 kj
 let b4:ℝ->Md m:=fun τ=>fderiv ℝ (fun v=>deriv (cA m z∘z1 (m:=m) q v) τ) a6 kj
 have h22:ξ o=0:=by
   have hb:(fun v:Md m=>(cA m z∘z2 (m:=m) q) (o•v)) =
       fun v=>cA m z (z1 (m:=m) q (z0 q v) o):=by
     funext v;simp[Function.comp_apply,zr]
   obtain⟨h86,_,ky⟩:=zh q (o•u) hz_src;obtain⟨h11,_,h29⟩:=z8 q a6 ht₀.le o ⟨ht₀.le,lRf⟩ z
     (h9 o ⟨by linarith,by linarith⟩)
   have h35:HasFDerivAt (fun v:Md m=>(cA m z∘z2 (m:=m) q) (o•v))
       (h86.comp (o•cId ℝ (Md m))) u :=
     ky.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul o)
   have h36:HasFDerivAt (fun v=>cA m z (z1 (m:=m) q v o))
       ((cFs ℝ (Md m) (Md m)).comp h11) a6 :=
     ((cFs ℝ (Md m) (Md m)).hasStrictFDerivAt.comp _ h29).hasFDerivAt
   have h97:HasFDerivAt (fun v=>cA m z (z1 (m:=m) q (z0 q v) o))
       (((cFs ℝ (Md m) (Md m)).comp h11).comp
         (z0 q).toContinuousLinearMap) u:=by
     simpa[Function.comp_def] using h36.comp u (z0 q).toContinuousLinearMap.hasFDerivAt
   rw[hb] at h35;have heq:=h35.unique h97
   have happ:=congrArg (fun L=>L w) heq
   simp only[cCa,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply, ← ky.hasFDerivAt.fderiv,← h36.fderiv] at happ;rw[map_smul,hDw,smul_zero] at happ;exact happ.symm
 have hη_t₀_ne:b4 o≠0:=by
   intro h0
   have hw₀0:kj=0:=q1 q a6 kj ht₀.le (by simpa[ξ,γ,h13] using h22)
     (by simpa[b4,γ,h13] using h0)
   exact hw_ne ((z0 q).injective (by simpa[kj] using hw₀0))
 let h50:ℝ:=∑ i,∑ j,g x₀ i j*b4 o i*b4 o j
 have hQ₀_pos:0 < h50:=by
   have hpd:=(Matrix.posDef_iff_dotProduct_mulVec.mp (zz z h14)).2
     (x:=fun i=>(b4 o) i) (fun h=>hη_t₀_ne (PiLp.ext fun i=>congrFun h i))
   simpa[h50,g,dotProduct,Matrix.mulVec,mSm,mul_assoc,mul_left_comm,mul_comm] using hpd
 have hjode:=zL q a6 kj (a:=o-O) (b:=o+O) (by linarith) (by linarith) h9
 have h87:HasDerivAt ξ (b4 o) o:=by
   have h1:=((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt o
     (hjode o ⟨by linarith,by linarith⟩)).hasDerivAt (iMn (by linarith) (by linarith))
   have hf1:=(y7 z ((cA m z).map_source (h9 o ⟨by linarith,by linarith⟩))
     (v_γ o) (ξ o) (b4 o)).1
   dsimp only[x_γ,v_γ,ξ,b4,γ,Function.comp_def] at hf1 ⊢;simpa[Function.comp_def,hf1] using h1
 have h76:ContinuousAt b4 o := (((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt o
     (hjode o ⟨by linarith,by linarith⟩)).hasDerivAt (iMn (by linarith) (by linarith))).continuousAt
 have h62:ContinuousAt x_γ o := (((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt o
     (kg o ⟨by linarith,by linarith⟩)).hasDerivAt (iMn (by linarith) (by linarith))).continuousAt
 have hv_cont0:ContinuousAt v_γ o := (((cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt o
     (kg o ⟨by linarith,by linarith⟩)).hasDerivAt (iMn (by linarith) (by linarith))).continuousAt
 let C₁:ℝ:=(m:ℝ) ^ 2*h6*(2*V ^ 2*O+2*V+V/2);obtain⟨J,h8,h88,hB_neg⟩:=yP (C₁:=C₁) k5 h14 h22 h87 h76 h62 hv_cont0 hQ₀_pos
 have a5:0 < o-J:=by linarith
 obtain⟨u',hu',h81⟩:=q8 hu hwu k5 hrc' k8 k9 h8 h88 a5
   h9 h56 k1 k6 k3 k4 k7 hB_neg
 have hd1:dist q (z2 (m:=m) q ((o-J)•u'))<=o-J:=by
   have h1:=y1 q ((o-J)•u');rw[nSm,rNa,aOp a5,hu',mul_one] at h1;exact h1
 have hd3:dist (z2 (m:=m) q ((o+J)•u)) (γ L)<=L-(o+J):=by
   rw[← kq (o+J)]
   have h1:=hspd.1 (o+J) ⟨by linarith,by linarith⟩ L ⟨hL_pos.le,by linarith⟩ (by linarith)
   rw[hspd_eq1,one_mul] at h1;exact h1
 have kt:dist q (γ L) < L:=by
   have h1:=dTr q (z2 (m:=m) q ((o-J)•u')) (γ L);have h2:=dTr (z2 (m:=m) q ((o-J)•u')) (z2 (m:=m) q ((o+J)•u)) (γ L);linarith
 have hmin_eq:dist q (γ L)=L:=by rw[kq L];exact hL_min
 linarith
end NoConjugatePoints
section BishopGromov
noncomputable def yt {n:ℕ} (u:Md (n+1)) (hu:‖u‖=1) : Md (n+1) ≃ₗᵢ[ℝ] Md (n+1):=by
 classical
 let e0:Md (n+1):=eS (0:Fin (n+1)) (1:ℝ)
 have he0:‖e0‖=1:=by simp[e0]
 by_cases h:u=e0
 · exact LinearIsometryEquiv.refl ℝ (Md (n+1))
 · let v:Md (n+1):=u-e0;have hv_ne:v≠0:=sub_ne_zero.mpr h;have hv_sq:‖v‖ ^ 2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne);let f:Md (n+1) →ₗ[ℝ] Md (n+1) :=
     { toFun:=fun x=>x-(2*inner ℝ v x / ‖v‖ ^ 2)•v
       map_add':=fun x y=>by rw[inner_add_right,mul_add,add_div,add_smul];abel
       map_smul':=fun c x=>by
         simp only[RingHom.id_apply,inner_smul_right,smul_sub,smul_smul];congr 2;ring }
   have hinv:∀ x,f (f x)=x:=fun x=>by
     dsimp only[f,LinearMap.coe_mk,AddHom.coe_mk];rw[inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
     have hcoef:2*(inner ℝ v x-2*inner ℝ v x / ‖v‖ ^ 2*‖v‖ ^ 2) / ‖v‖ ^ 2 = -(2*inner ℝ v x / ‖v‖ ^ 2):=by field_simp [hv_sq];ring
     rw[hcoef,neg_smul,sub_neg_eq_add,sub_add_cancel]
   have hnorm:∀ x,‖f x‖=‖x‖:=fun x=>by
     have hsq:‖f x‖ ^ 2=‖x‖ ^ 2:=by dsimp only[f,LinearMap.coe_mk,AddHom.coe_mk];rw[norm_sub_sq_real,nSm,rNa,mul_pow,sq_abs,inner_smul_right, real_inner_comm x v];field_simp [hv_sq];ring
     nlinarith[nNn (f x),nNn x]
   exact
     { toLinearEquiv:=LinearEquiv.ofInvolutive f hinv
       norm_map':=hnorm }
lemma zX {n:ℕ} (u:Md (n+1)) (hu:‖u‖=1) : yt u hu (eS (0:Fin (n+1)) (1:ℝ))=u:=by
 classical
 let e0:Md (n+1):=eS (0:Fin (n+1)) (1:ℝ)
 have he0:‖e0‖=1:=by simp[e0]
 dsimp only[yt]
 split_ifs with h
 · exact h.symm
 · change e0-(2*inner ℝ (u-e0) e0 / ‖u-e0‖ ^ 2)•(u-e0)=u
   have hne:‖u-e0‖ ^ 2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
   have hsq:‖u-e0‖ ^ 2=2*(1-inner ℝ u e0):=by rw[norm_sub_sq_real,hu,he0];ring
   have hin:inner ℝ (u-e0) e0=-(1-inner ℝ u e0):=by rw[inner_sub_left,real_inner_self_eq_norm_sq,he0];ring
   have hcoef:2*inner ℝ (u-e0) e0 / ‖u-e0‖ ^ 2=-1:=by
     rw[hsq,hin]
     have hne':1-inner ℝ u e0≠0:=by intro h0;apply hne;rw[hsq,h0,mul_zero]
     field_simp [hne']
   rw[hcoef,neg_one_smul,sub_neg_eq_add];abel
lemma yq {n:ℕ} {A A':ℝ->Matrix (Fin n) (Fin n) ℝ} {s:Set ℝ} {t:ℝ} (hA:∀ i j,HasDerivWithinAt (fun τ=>A τ i j) (A' t i j) s t) : HasDerivWithinAt (fun τ=>(A τ).det) ((A t).adjugate*A' t).trace s t:=by
 have hraw:HasDerivWithinAt
     (fun τ=>∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin n,A τ (σ i) i)
     (∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ) *
       ∑ k:Fin n,(∏ i∈Finset.univ.erase k,A t (σ i) i)*A' t (σ k) k) s t:=by
   refine hFS (u:=Finset.univ) fun σ _=>?_
   have hp:=HasDerivWithinAt.finsetProd (u:=Finset.univ) (f:=fun i τ=>A τ (σ i) i)
     (f':=fun i=>A' t (σ i) i) fun i _=>hA (σ i) i
   simpa only [Finset.prod_apply,sEm] using hp.const_mul (Equiv.Perm.sign σ:ℝ)
 have hb:(fun τ=>(A τ).det) =
     fun τ=>∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin n,A τ (σ i) i:=by
   funext τ;exact Matrix.det_apply' (A τ)
 rw[hb];refine hraw.congr_deriv ?_
 have hswap:(∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ) * ∑ k:Fin n,(∏ i∈Finset.univ.erase k,A t (σ i) i)*A' t (σ k) k) =
     ∑ k:Fin n,((A t).updateCol k (fun i=>A' t i k)).det:=by
   simp_rw[mSm];rw[sCm]
   refine sCg rfl fun k _=>?_
   rw[Matrix.det_apply']
   refine sCg rfl fun σ _=>?_
   congr 1;rw[← Finset.mul_prod_erase Finset.univ _ (fMu k),mul_comm];congr 1
   · simp[Matrix.updateCol_apply]
   · refine pCg rfl fun i hi=>?_
     simp[Matrix.updateCol_apply,Finset.ne_of_mem_erase hi]
 rw[hswap];simp only[Matrix.trace,Matrix.diag,mAp]
 refine sCg rfl fun k _=>?_
 have hcr:=congrFun (Matrix.cramer_eq_adjugate_mulVec (A t) (fun i=>A' t i k)) k
 simpa[Matrix.cramer_apply,Matrix.mulVec,dotProduct] using hcr
lemma qm {n:ℕ} (hn:0 < n) {T:ℝ} (hT:0 < T)
   {A A' K:ℝ->Matrix (Fin n) (Fin n) ℝ}
   (hA0:A 0=0) (hA'0:A' 0=1)
   (hdA:∀ t∈Icc 0 T,∀ i j,HasDerivWithinAt (fun τ=>A τ i j) (A' t i j) (Icc 0 T) t)
   (hdA':∀ t∈Icc 0 T,∀ i j,HasDerivWithinAt (fun τ=>A' τ i j) (-(K t*A t) i j) (Icc 0 T) t)
   (hK_symm:∀ t∈Icc 0 T,(K t).IsSymm)
   (hK_tr:∀ t∈Icc 0 T,0<=(K t).trace)
   (kx:∀ t∈Ioc 0 T,(A t).det≠0) :
   (∀ t∈Ioc 0 T,0 < (A t).det) ∧
   (∀ s∈Ioc 0 T,∀ t∈Ioc 0 T,s<=t->(A t).det/t ^ n<=(A s).det/s ^ n) ∧
   (∀ t∈Ioc 0 T,(A t).det/t ^ n<=1):=by
 have hn_pos:(0:ℝ) < n:=Nat.cast_pos.mpr hn
 have hA_cont:∀ i j,ContinuousOn (fun τ=>A τ i j) (Icc 0 T):=fun i j t ht=>(hdA t ht i j).continuousWithinAt
 have km:ContinuousOn (fun τ=>(A τ).det) (Icc 0 T):=by
   have hb:(fun τ=>(A τ).det)=fun τ=>∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin n,A τ (σ i) i := funext fun τ=>Matrix.det_apply' (A τ)
   rw[hb]
   exact cFS _ fun σ _ =>
     continuousOn_const.mul (continuousOn_finset_prod _ fun i _=>hA_cont (σ i) i)
 have hlim0:Tendsto (fun t:ℝ=>(A t).det/t ^ n) (𝓝[>] 0) (𝓝 1):=by
   have hA_div:∀ i j,Tendsto (fun t:ℝ=>A t i j/t) (𝓝[>] 0) (𝓝 ((1:Matrix (Fin n) (Fin n) ℝ) i j)) :=
     fun i j=>by
       have hd0:=hdA 0 ⟨lRf,hT.le⟩ i j;rw[hA'0] at hd0;have hlim:=(hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
         (nhdsWithin_le_iff.mpr (by
           filter_upwards[nLn (iIm hT),sMn] with t htT (ht0:0 < t)
           exact⟨⟨ht0.le,htT.le⟩,ne_of_gt ht0⟩))
       refine hlim.congr' ?_
       filter_upwards[sMn] with t _
       simp[slope_def_field,hA0]
   have kl:∀ᶠ t in 𝓝[>] (0:ℝ),(A t).det/t ^ n =
       ∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin n,(A t (σ i) i/t):=by
     filter_upwards[sMn] with t (ht:0 < t)
     rw[Matrix.det_apply',sDv]
     refine sCg rfl fun σ _=>?_
     rw[mul_div_assoc,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
   refine Tendsto.congr' (kl.mono fun _ h=>h.symm) ?_
   have h1:(1:ℝ)=∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin n,(1:Matrix (Fin n) (Fin n) ℝ) (σ i) i:=by exact (dOn (n:=Fin n) (R:=ℝ)).symm.trans (Matrix.det_apply' 1)
   rw[h1]
   exact tFS _ fun σ _=>tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _=>hA_div (σ i) i)
 have b9:∀ t∈Ioc 0 T,0 < (A t).det:=by
   have hev:∀ᶠ t in 𝓝[>] (0:ℝ),t < T/\0 < (A t).det/t ^ n := fEa (nLn (iIm hT)) (hlim0.eventually (iOm zLt));obtain⟨t₁,⟨ht₁_lt,hpos₁⟩,a5⟩:=(hev.and sMn).exists
   have hdet₁:0 < (A t₁).det:=by have:=mPs hpos₁ (pPs a5 n);rwa [div_mul_cancel₀ _ (pPs a5 n).ne'] at this
   intro t ht
   by_contra hle
   have hneg:(A t).det < 0:=lt_of_le_of_ne (not_lt.mp hle) (kx t ht)
   rcases le_total t₁ t with h12 | h21
   · obtain⟨c,hc,hc0⟩:=intermediate_value_Icc' h12
       (km.mono fun x hx=>⟨a5.le.trans hx.1,hx.2.trans ht.2⟩) ⟨hneg.le,hdet₁.le⟩
     exact kx c ⟨a5.trans_le hc.1,hc.2.trans ht.2⟩ hc0
   · obtain⟨c,hc,hc0⟩:=intermediate_value_Icc h21
       (km.mono fun x hx=>⟨ht.1.le.trans hx.1,hx.2.trans ht₁_lt.le⟩) ⟨hneg.le,hdet₁.le⟩
     exact kx c ⟨ht.1.trans_le hc.1,hc.2.trans ht₁_lt.le⟩ hc0
 have hwronsk:∀ t∈Icc 0 T,(A t)ᵀ*A' t=(A' t)ᵀ*A t:=by
   intro t ht;ext i j
   let w:ℝ->ℝ:=fun τ=>((A τ)ᵀ*A' τ) i j-((A' τ)ᵀ*A τ) i j
   have hw_d:∀ τ∈Icc 0 T,HasDerivWithinAt w 0 (Icc 0 T) τ:=fun τ a4=>by
     have hd1:HasDerivWithinAt (fun s=>∑ k,A s k i*A' s k j)
         (∑ k,(A' τ k i*A' τ k j+A τ k i*(-(K τ*A τ) k j))) (Icc 0 T) τ :=
       hFS (u:=Finset.univ) fun k _=>(hdA τ a4 k i).fun_mul (hdA' τ a4 k j)
     have hd2:HasDerivWithinAt (fun s=>∑ k,A' s k i*A s k j)
         (∑ k,((-(K τ*A τ) k i)*A τ k j+A' τ k i*A' τ k j)) (Icc 0 T) τ :=
       hFS (u:=Finset.univ) fun k _=>(hdA' τ a4 k i).fun_mul (hdA τ a4 k j)
     refine (hd1.fun_sub hd2).congr_deriv ?_
     rw[← sSb]
     have hsym:∑ k,A τ k i*(-(K τ*A τ) k j)=∑ k,(-(K τ*A τ) k i)*A τ k j:=by
       simp only[mAp,mul_neg,neg_mul,mSm,sMl,sNg];congr 1;rw[sCm]
       refine sCg rfl fun k _=>sCg rfl fun l _=>?_
       rw[(hK_symm τ a4).apply k l];ring
     have hsplit:∑ k,(A' τ k i*A' τ k j+A τ k i*(-(K τ*A τ) k j) - ((-(K τ*A τ) k i)*A τ k j+A' τ k i*A' τ k j)) =
         (∑ k,A τ k i*(-(K τ*A τ) k j)) - ∑ k,(-(K τ*A τ) k i)*A τ k j:=by
       rw[← sSb];refine sCg rfl fun k _=>by ring
     rw[hsplit,hsym,sub_self]
   have hconst:=(cIc (0:ℝ) T).is_const_of_fderivWithin_eq_zero
     (fun τ a4=>(hw_d τ a4).differentiableWithinAt)
     (fun τ a4=>by simpa using (hw_d τ a4).hasFDerivWithinAt.fderivWithin (uDI hT τ a4))
     ht ⟨lRf,hT.le⟩
   have hw0:w 0=0:=by simp[w,hA0]
   dsimp only[w] at hconst;linarith
 let U:ℝ->Matrix (Fin n) (Fin n) ℝ:=fun t=>A' t*(A t)⁻¹
 let θ:ℝ->ℝ:=fun t=>(U t).trace
 have h37:∀ t∈Ioc 0 T,A t*(A t)⁻¹=1:=fun t ht =>
   Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr (kx t ht))
 have hA_inv_mul:∀ t∈Ioc 0 T,(A t)⁻¹*A t=1:=fun t ht =>
   Matrix.nonsing_inv_mul (A t) (isUnit_iff_ne_zero.mpr (kx t ht))
 have hU_symm:∀ t∈Ioc 0 T,(U t).IsSymm:=fun t ht=>by
   have h1:(A t)ᵀ*U t*A t=(A t)ᵀ*A' t:=by dsimp only[U];rw[mAs,mAs,hA_inv_mul t ht,Matrix.mul_one]
   have h2:((A t)ᵀ*U t*A t)ᵀ=(A t)ᵀ*(U t)ᵀ*A t:=by simp[Matrix.transpose_mul,mAs]
   have h3:((A t)ᵀ*A' t)ᵀ=(A t)ᵀ*A' t:=by rw[Matrix.transpose_mul,Matrix.transpose_transpose,(hwronsk t ⟨ht.1.le,ht.2⟩).symm]
   have h4:(A t)ᵀ*(U t)ᵀ*A t=(A t)ᵀ*U t*A t:=by rw[← h2,h1,h3]
   have h5:=congrArg (fun M=>((A t)⁻¹)ᵀ*M*(A t)⁻¹) h4
   simp only[mAs,h37 t ht,Matrix.mul_one] at h5;rw[← mAs ((A t)⁻¹)ᵀ,← mAs ((A t)⁻¹)ᵀ,← Matrix.transpose_mul, h37 t ht,Matrix.transpose_one,Matrix.one_mul,Matrix.one_mul] at h5;exact h5
 have hdA_inv:∀ t∈Ioo 0 T,∀ i j,
     HasDerivAt (fun τ=>(A τ)⁻¹ i j) (-((A t)⁻¹*A' t*(A t)⁻¹) i j) t:=fun t ht i j=>by
   have h93:Icc 0 T∈𝓝 t:=iMn ht.1 ht.2
   have hdA_at:∀ a b,HasDerivAt (fun τ=>A τ a b) (A' t a b) t:=fun a b =>
     (hdA t ⟨ht.1.le,ht.2.le⟩ a b).hasDerivAt h93
   have hdet_d:DifferentiableAt ℝ (fun τ=>(A τ).det) t := ((yq fun a b=>hdA t ⟨ht.1.le,ht.2.le⟩ a b).hasDerivAt h93).differentiableAt
   have hinv_diff:∀ a b,DifferentiableAt ℝ (fun τ=>(A τ)⁻¹ a b) t:=fun a b=>by
     have hb:(fun τ=>(A τ)⁻¹ a b)=fun τ=>(A τ).det⁻¹*(A τ).adjugate a b:=by funext τ;simp[Matrix.inv_def,sEm]
     rw[hb]
     have hadj_ab:DifferentiableAt ℝ (fun τ=>(A τ).adjugate a b) t:=by
       have hf:(fun τ=>(A τ).adjugate a b) = fun τ=>∑ σ:Equiv.Perm (Fin n),(Equiv.Perm.sign σ:ℝ) *
             ∏ k:Fin n,((A τ).updateRow b (Pi.single a 1)) (σ k) k:=by
         funext τ;rw[Matrix.adjugate_apply,Matrix.det_apply']
       rw[hf]
       refine DifferentiableAt.fun_sum fun σ _=>DifferentiableAt.const_mul ?_ _
       have hpr:DifferentiableAt ℝ (∏ k:Fin n,fun τ=>((A τ).updateRow b (Pi.single a 1)) (σ k) k) t :=
         DifferentiableAt.finsetProd fun k _=>by
           by_cases hk:σ k=b
           · simp only[Matrix.updateRow_apply,hk,ite_true];exact dAC _
           · simp only[Matrix.updateRow_apply,hk,ite_false];exact (hdA_at (σ k) k).differentiableAt
       have hfun_p:(fun τ=>∏ k:Fin n,((A τ).updateRow b (Pi.single a 1)) (σ k) k) = (∏ k:Fin n,fun τ=>((A τ).updateRow b (Pi.single a 1)) (σ k) k) := funext fun τ=>(Finset.prod_apply τ Finset.univ (fun k τ=>((A τ).updateRow b (Pi.single a 1)) (σ k) k)).symm
       rw[hfun_p];exact hpr
     exact (hdet_d.inv (kx t ⟨ht.1,ht.2.le⟩)).mul hadj_ab
   have hprod_d:∀ a b,HasDerivAt (fun τ=>(A τ*(A τ)⁻¹) a b)
       ((A' t*(A t)⁻¹) a b+∑ k,A t a k*deriv (fun τ=>(A τ)⁻¹ k b) t) t:=fun a b=>by
     have h1:=hAS (u:=Finset.univ) fun k _ =>
       (hdA_at a k).fun_mul (hinv_diff k b).hasDerivAt
     refine h1.congr_deriv ?_
     rw[mAp,← sAd]
   have hev_one:∀ a b,(fun τ=>(A τ*(A τ)⁻¹) a b) =ᶠ[𝓝 t] fun _=>(1:Matrix (Fin n) (Fin n) ℝ) a b :=
     fun a b=>by
       filter_upwards[oMn ht.1 ht.2] with τ a4
       rw[h37 τ ⟨a4.1,a4.2.le⟩]
   have hzero:∀ a b,(A' t*(A t)⁻¹) a b+∑ k,A t a k*deriv (fun τ=>(A τ)⁻¹ k b) t=0 := fun a b=>((hprod_d a b).congr_of_eventuallyEq (hev_one a b).symm).unique (hDC t _)
   have hD_eq:deriv (fun τ=>(A τ)⁻¹ i j) t=-((A t)⁻¹*A' t*(A t)⁻¹) i j:=by
     let D:Matrix (Fin n) (Fin n) ℝ:=fun a b=>deriv (fun τ=>(A τ)⁻¹ a b) t
     have hAD:A t*D=-(A' t*(A t)⁻¹):=by ext a b;simp only[Matrix.neg_apply];rw[mAp];dsimp only[D];linarith[hzero a b]
     have hsol:=congrArg (fun M=>(A t)⁻¹*M) hAD
     rw[← mAs,hA_inv_mul t ⟨ht.1,ht.2.le⟩,Matrix.one_mul,Matrix.mul_neg,← mAs] at hsol;exact congrFun (congrFun hsol i) j
   rw[← hD_eq];exact (hinv_diff i j).hasDerivAt
 have hθ_d:∀ t∈Ioo 0 T,HasDerivAt θ (-(K t).trace-(U t*U t).trace) t:=fun t ht=>by
   have h93:Icc 0 T∈𝓝 t:=iMn ht.1 ht.2
   have hU_d:∀ i j,HasDerivAt (fun τ=>U τ i j) (-(K t) i j-(U t*U t) i j) t:=fun i j=>by
     have h1:=hAS (u:=Finset.univ) fun k _ =>
       ((hdA' t ⟨ht.1.le,ht.2.le⟩ i k).hasDerivAt h93).fun_mul (hdA_inv t ht k j)
     refine h1.congr_deriv ?_
     have hpart1:∑ k,(-(K t*A t) i k)*(A t)⁻¹ k j=-(K t) i j:=by
       have h:=congrFun (congrFun (show -(K t*A t)*(A t)⁻¹=-(K t) by
         rw[Matrix.neg_mul,mAs,h37 t ⟨ht.1,ht.2.le⟩,Matrix.mul_one]) i) j
       simpa[mAp] using h
     have h91:∑ k,A' t i k*(-((A t)⁻¹*A' t*(A t)⁻¹) k j)=-(U t*U t) i j:=by
       have h:=congrFun (congrFun (show A' t*(-((A t)⁻¹*A' t*(A t)⁻¹))=-(U t*U t) by
         dsimp only[U];rw[Matrix.mul_neg,mAs,mAs]) i) j
       simpa[mAp] using h
     rw[sAd,hpart1,h91];ring
   have htr:=hAS (u:=Finset.univ) fun i _=>hU_d i i
   refine htr.congr_deriv ?_
   simp only[Matrix.trace,Matrix.diag,sSb,sNg]
 have hθ_ineq:∀ t∈Ioo 0 T,-(K t).trace-(U t*U t).trace<=-(θ t) ^ 2/n:=fun t ht=>by
   have htrK:=hK_tr t ⟨ht.1.le,ht.2.le⟩
   have hUU:∑ i:Fin n,(U t i i) ^ 2<=(U t*U t).trace:=by
     simp only[Matrix.trace,Matrix.diag,mAp]
     refine sLs fun i _=>?_
     have hsym_j:∀ j,U t i j*U t j i=(U t i j) ^ 2:=fun j=>by
       rw[← (hU_symm t ⟨ht.1,ht.2.le⟩).apply i j,sq]
     simp_rw[hsym_j]
     exact Finset.single_le_sum (fun j _=>qNn (U t i j)) (fMu i)
   have hcs:(θ t) ^ 2<=(n:ℝ)*∑ i:Fin n,(U t i i) ^ 2:=by
     have h1:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i:Fin n=>U t i i)
     simpa[θ,Matrix.trace,Matrix.diag] using h1
   have hdiv:(θ t) ^ 2/n<=(U t*U t).trace:=by rw[div_le_iff₀ hn_pos];nlinarith
   rw[neg_div];linarith
 have hdet_d:∀ t∈Ioo 0 T,HasDerivAt (fun τ=>(A τ).det) ((A t).det*θ t) t:=fun t ht=>by
   have h1:=(yq fun i j=>hdA t ⟨ht.1.le,ht.2.le⟩ i j).hasDerivAt
     (iMn ht.1 ht.2)
   refine h1.congr_deriv ?_
   have hadj:(A t).adjugate=(A t).det•(A t)⁻¹:=by rw[Matrix.inv_def,smul_smul,Ring.inverse_eq_inv',mul_inv_cancel₀ (kx t ⟨ht.1,ht.2.le⟩),one_smul]
   rw[hadj,Matrix.smul_mul,Matrix.trace_smul,sEm,Matrix.trace_mul_comm]
 let f:ℝ->ℝ:=fun t=>if t=0 then 0 else ((A t).det) ^ ((1:ℝ)/n)
 let f':ℝ->ℝ:=fun t=>(1/(n:ℝ))*f t*θ t
 have hf_eq:∀ t∈Ioc 0 T,f t=((A t).det) ^ ((1:ℝ)/n):=fun t ht=>if_neg ht.1.ne'
 have hf_d:∀ t∈Ioo 0 T,HasDerivAt f (f' t) t:=fun t ht=>by
   have hpos:=b9 t ⟨ht.1,ht.2.le⟩;have h1:=(Real.hasDerivAt_rpow_const (p:=(1:ℝ)/n) (Or.inl hpos.ne')).comp t (hdet_d t ht)
   have hev:f =ᶠ[𝓝 t] fun τ=>((A τ).det) ^ ((1:ℝ)/n):=by filter_upwards[iOm ht.1] with τ a4;exact if_neg a4.ne'
   refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
   dsimp only[f'];rw[hf_eq t ⟨ht.1,ht.2.le⟩]
   have hrpow:((A t).det) ^ ((1:ℝ)/n-1)*(A t).det=((A t).det) ^ ((1:ℝ)/n):=by rw[Real.rpow_sub hpos,Real.rpow_one,div_mul_cancel₀ _ hpos.ne']
   calc (1/(n:ℝ))*(A t).det ^ ((1:ℝ)/n-1)*((A t).det*θ t)
       = (1/(n:ℝ))*((A t).det ^ ((1:ℝ)/n-1)*(A t).det)*θ t:=by ring
     _=(1/(n:ℝ))*(A t).det ^ ((1:ℝ)/n)*θ t:=by rw[hrpow]
 have hf'_anti:AntitoneOn f' (Ioo 0 T):=by
   refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 T) ?_ ?_ ?_
   · exact fun t ht=>(((hf_d t ht).const_mul _).fun_mul (hθ_d t ht)).continuousAt.continuousWithinAt
   · intro t ht;rw[interior_Ioo] at ht;exact (((hf_d t ht).const_mul _).fun_mul (hθ_d t ht)).differentiableAt.differentiableWithinAt
   · intro t ht;rw[interior_Ioo] at ht;have hfd2:=(((hf_d t ht).const_mul (1/(n:ℝ))).fun_mul (hθ_d t ht));rw[hfd2.deriv]
     have hf_nn:0<=f t:=by rw[hf_eq t ⟨ht.1,ht.2.le⟩];exact Real.rpow_nonneg (b9 t ⟨ht.1,ht.2.le⟩).le _
     have hineq:=hθ_ineq t ht;rw[neg_div] at hineq;have kl:(1/(n:ℝ))*f' t*θ t+(1/(n:ℝ))*f t*(-(K t).trace-(U t*U t).trace) =
         (1/(n:ℝ))*f t*((θ t) ^ 2/n+(-(K t).trace-(U t*U t).trace)):=by
       dsimp only[f'];ring
     rw[kl]
     exact mul_nonpos_of_nonneg_of_nonpos (mNn (by positivity) hf_nn) (by linarith)
 have h96:ContinuousOn f (Icc 0 T):=by
   intro t ht
   rcases ht.1.eq_or_lt with rfl | kn
   · haveI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
     have hdet0:(A 0).det=0:=by rw[hA0,Matrix.det_zero]
     have h1n_ne:(↑n:ℝ)⁻¹≠0:=inv_ne_zero hn_pos.ne'
     have htend:Tendsto (fun τ=>((A τ).det) ^ ((1:ℝ)/n)) (𝓝[Icc 0 T] 0) (𝓝 0):=by
       have h1:ContinuousWithinAt (fun τ=>((A τ).det) ^ ((1:ℝ)/n)) (Icc 0 T) 0 :=
         (km 0 ⟨lRf,hT.le⟩).rpow_const (Or.inr (by positivity))
       simpa[hdet0,one_div,Real.zero_rpow h1n_ne] using h1.tendsto
     refine (htend.congr' ?_).mono_right (by simp[f])
     filter_upwards[sMn] with τ _
     by_cases h0:τ=0
     · subst h0;simp[f,hdet0,Real.zero_rpow (inv_ne_zero hn_pos.ne')]
     · simp[f,h0]
   · have h1:ContinuousWithinAt (fun τ=>((A τ).det) ^ ((1:ℝ)/n)) (Icc 0 T) t := (km t ht).rpow_const (Or.inl (b9 t ⟨kn,ht.2⟩).ne')
     exact h1.congr_of_eventuallyEq (by
       filter_upwards[nLn (iOm kn)] with τ a4;exact if_neg a4.ne') (if_neg kn.ne')
 have hanti:∀ s∈Ioc 0 T,∀ t∈Ioc 0 T,s<=t->(A t).det/t ^ n<=(A s).det/s ^ n:=by
   intro s hs t ht hst
   rcases hst.eq_or_lt with rfl | hst_lt
   · exact lRf
   obtain⟨c₁,hc₁,hslope₁⟩:=exists_hasDerivAt_eq_slope f f' hs.1
     (h96.mono fun x hx=>⟨hx.1,hx.2.trans hs.2⟩)
     (fun x hx=>hf_d x ⟨hx.1,hx.2.trans (hst_lt.trans_le ht.2)⟩)
   obtain⟨c₂,hc₂,hslope₂⟩:=exists_hasDerivAt_eq_slope f f' hst_lt
     (h96.mono fun x hx=>⟨hs.1.le.trans hx.1,hx.2.trans ht.2⟩)
     (fun x hx=>hf_d x ⟨hs.1.trans hx.1,hx.2.trans_le ht.2⟩)
   have hfc:f' c₂<=f' c₁:=hf'_anti ⟨hc₁.1,hc₁.2.trans (hst_lt.trans_le ht.2)⟩
     ⟨hs.1.trans hc₂.1,hc₂.2.trans_le ht.2⟩ (hc₁.2.trans hc₂.1).le
   rw[hslope₁,hslope₂] at hfc
   simp only[show f 0=0 by simp[f],sub_zero] at hfc
   have hratio:f t/t<=f s/s:=by
     have h1:(f t-f s)*s<=f s*(t-s):=by
       have h33:=mlR (mlR hfc (sub_pos.mpr hst_lt).le) hs.1.le;rw[div_mul_cancel₀ _ (sub_pos.mpr hst_lt).ne'] at h33
       have hmul2:f s/s*(t-s)*s=f s*(t-s):=by field_simp [hs.1.ne']
       linarith
     rw[div_le_div_iff₀ ht.1 hs.1];linarith
   have hpow:=pow_le_pow_left₀ (dNn (by rw[hf_eq t ht];exact Real.rpow_nonneg (b9 t ht).le _) ht.1.le) hratio n
   have hrp:∀ x:ℝ,0 < x->(x ^ ((1:ℝ)/n)) ^ n=x:=fun x hx=>by
     rw[← Real.rpow_natCast,← Real.rpow_mul hx.le,one_div_mul_cancel hn_pos.ne',Real.rpow_one]
   rw[div_pow,div_pow,hf_eq t ht,hf_eq s hs,hrp _ (b9 t ht),hrp _ (b9 s hs)] at hpow;exact hpow
 refine⟨b9,hanti,fun t ht=>?_⟩
 exact ge_of_tendsto hlim0 (by
   filter_upwards[nLn (iIm ht.1),sMn] with s hs_lt (hs_pos:0 < s)
   exact hanti s ⟨hs_pos,hs_lt.le.trans ht.2⟩ t ht hs_lt.le)
end BishopGromov
section ParallelFrameAndBishopGromov
variable {m:ℕ} {M:Type}
 [MetricSpace M] [CompleteSpace M]
 [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
 [RBn (fun x:M=>TSp (𝓡 m) x)]
 [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
 [IRM (𝓡 m) M]
noncomputable def zf (p:M) (x v e:Md m):Md m := WithLp.toLp 2 fun c=>-(∑ i,∑ j,christoffel (chartMetric m p) x c i j*v i*e j)
lemma qn {b0 b2:M} {γ:ℝ->M} {e₁:ℝ->Md m} {s:Set ℝ} {t:ℝ}
   (hsrc₁:∀ τ∈s,γ τ∈(cA m b0).source)
   (hsrc₂:∀ τ∈s,γ τ∈(cA m b2).source)
   (ht:t∈s)
   (hγ_d:HasDerivWithinAt (cA m b0∘γ) (deriv (cA m b0∘γ) t) s t)
   (hv₂_eq:deriv (cA m b2∘γ) t = fderiv ℝ ((cA m b0).symm.trans (cA m b2))
       (cA m b0 (γ t)) (deriv (cA m b0∘γ) t))
   (he₁:HasDerivWithinAt e₁
     (zf b0 (cA m b0 (γ t)) (deriv (cA m b0∘γ) t) (e₁ t)) s t) :
   let Tr:=(cA m b0).symm.trans (cA m b2)
   HasDerivWithinAt (fun τ=>fderiv ℝ Tr (cA m b0 (γ τ)) (e₁ τ))
     (zf b2 (cA m b2 (γ t)) (deriv (cA m b2∘γ) t)
       (fderiv ℝ Tr (cA m b0 (γ t)) (e₁ t))) s t:=by
 intro Tr;let a7:=cA m b0∘γ;let kp:=deriv a7 t;let v₂:=deriv (cA m b2∘γ) t
 have h27:a7 t∈Tr.source:=⟨(cA m b0).map_source (hsrc₁ t ht),by
   simpa[a7,oSs,(cA m b0).left_inv (hsrc₁ t ht)] using hsrc₂ t ht⟩
 have h10:ContDiffOn ℝ ∞ Tr Tr.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=b2)).comp
     ((cMS (n:=∞) (x:=b0)).mono fun _ h=>h.1) fun _ h=>h.2
 have hS_cd:ContDiffOn ℝ ∞ Tr.symm Tr.target:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=b0)).comp
     ((cMS (n:=∞) (x:=b2)).mono fun _ h=>h.1) fun _ h=>h.2
 have hg₁:IsRiemMetricOn (chartMetric m b0) Tr.source :=
   { isOpen:=Tr.open_source
     contDiff_entry:=fun i j=>(zi b0 i j).mono fun _ h=>h.1
     symm:=fun u _=>zp b0 u
     posDef:=fun u hu=>zz b0 hu.1 }
 have hg₂:IsRiemMetricOn (chartMetric m b2) Tr.target :=
   { isOpen:=Tr.open_target
     contDiff_entry:=fun i j=>(zi b2 i j).mono fun _ h=>h.1
     symm:=fun u _=>zp b2 u
     posDef:=fun u hu=>zz b2 hu.1 }
 have hJinv:∀ u∈Tr.source,IsUnit (z3 Tr u).det:=fun u hu=>by
   have hST:∀ y∈Tr.source,Tr.symm (Tr y)=y:=fun y hy=>Tr.left_inv hy
   have h33:z3 Tr.symm (Tr u)*z3 Tr u=1:=by
     ext a b;simp only[mAp,oAp]
     have hdT:=(h10.differentiableOn (by simp) u hu).differentiableAt (Tr.open_source.mem_nhds hu)
     have hdS:=(hS_cd.differentiableOn (by simp) (Tr u) (Tr.mapsTo hu)).differentiableAt (Tr.open_target.mem_nhds (Tr.mapsTo hu))
     let pa:Md m →L[ℝ] ℝ:=pJ a;have h1:=zJ b (pa.differentiableAt.comp (Tr u) hdS) hdT
     have hnhds:(fun y=>(pa∘Tr.symm) (Tr y)) =ᶠ[𝓝 u] fun y=>y a:=by filter_upwards[Tr.open_source.mem_nhds hu] with y hy;simp[pa,hST y hy]
     rw[zb b hnhds] at h1
     have h2:coordinateDerivative b (fun y:Md m=>y a) u=if a=b then 1 else 0:=by
       simp only[coordinateDerivative];change fderiv ℝ pa u (eS b 1)=_
       rw[ContinuousLinearMap.fderiv];simp[pa]
     rw[h2] at h1
     change ∑ j,coordinateDerivative j (pa∘Tr.symm) (Tr u)*coordinateDerivative b (fun u=>(Tr u) j) u=_
     exact h1.symm
   have hdet:(z3 Tr.symm (Tr u)).det*(z3 Tr u).det=1:=by rw[← dMl,h33,dOn]
   exact isUnit_iff_ne_zero.mpr fun h0=>by rw[h0,mul_zero] at hdet;exact zero_ne_one hdet
 have hf_coord:∀ u∈Tr.source,∀ (w:Md m) (c:Fin m),
     (fderiv ℝ Tr u w) c=∑ a,z3 Tr u c a*w a:=fun u hu w c=>by
   let pc:Md m →L[ℝ] ℝ:=pJ c
   have hdT:=(h10.differentiableOn (by simp) u hu).differentiableAt (Tr.open_source.mem_nhds hu)
   have h1:(fderiv ℝ Tr u w) c=fderiv ℝ (fun y=>(Tr y) c) u w:=by
     change (pc.comp (fderiv ℝ Tr u)) w=fderiv ℝ (pc∘Tr) u w
     rw[fderiv_comp u pc.differentiableAt hdT,ContinuousLinearMap.fderiv]
   rw[h1,zg];rfl
 have hcomp_d:∀ c:Fin m,HasDerivWithinAt (fun τ=>(fderiv ℝ Tr (a7 τ) (e₁ τ)) c)
     ((zf b2 (cA m b2 (γ t)) v₂ (fderiv ℝ Tr (a7 t) (e₁ t))) c) s t:=by
   intro c
   have heq_s:∀ τ∈s,(fderiv ℝ Tr (a7 τ) (e₁ τ)) c=∑ a,z3 Tr (a7 τ) c a*e₁ τ a:=fun τ a4 =>
     hf_coord (a7 τ) ⟨(cA m b0).map_source (hsrc₁ τ a4),by
       simpa[a7,oSs,(cA m b0).left_inv (hsrc₁ τ a4)] using hsrc₂ τ a4⟩ _ c
   have hsum_d:HasDerivWithinAt (fun τ=>∑ a,z3 Tr (a7 τ) c a*e₁ τ a)
       (∑ a,((∑ i,coordinateDerivative i (fun u=>z3 Tr u c a) (a7 t)*kp i)*e₁ t a +
         z3 Tr (a7 t) c a*(zf b0 (a7 t) kp (e₁ t)) a)) s t:=by
     refine hFS (u:=Finset.univ) fun a _=>?_
     have hdJ:DifferentiableAt ℝ (fun u=>z3 Tr u c a) (a7 t) :=
       ((zT Tr.open_source h10 c a).differentiableOn (by simp) _ h27).differentiableAt
         (Tr.open_source.mem_nhds h27)
     have hJ_d:HasDerivWithinAt (fun τ=>z3 Tr (a7 τ) c a)
         (∑ i,coordinateDerivative i (fun u=>z3 Tr u c a) (a7 t)*kp i) s t:=by
       have h1:=hdJ.hasFDerivAt.comp_hasDerivWithinAt t hγ_d;rw[zg] at h1;exact h1
     have he_a:HasDerivWithinAt (fun τ=>e₁ τ a) ((zf b0 (a7 t) kp (e₁ t)) a) s t := (pJ a:Md m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t he₁
     exact hJ_d.fun_mul he_a
   refine (hsum_d.congr heq_s (heq_s t ht)).congr_deriv ?_
   have hTx:Tr (a7 t)=cA m b2 (γ t):=by simp[Tr,a7,oTa,(cA m b0).left_inv (hsrc₁ t ht)]
   have hchr:=fun i j=>yj hg₁ hg₂ h10 Tr.mapsTo hJinv
     (fun u hu a b=>zS b0 b2 hu a b) h27 c i j
   simp only[zf,PiLp.toLp_apply,mul_neg,sAd,sNg]
   have h91:∑ a,z3 Tr (a7 t) c a*∑ i,∑ j,christoffel (chartMetric m b0) (a7 t) a i j*kp i*e₁ t j = (∑ i,∑ j,coordinateDerivative i (fun u=>z3 Tr u c j) (a7 t)*kp i*e₁ t j) + ∑ k,∑ l,christoffel (chartMetric m b2) (Tr (a7 t)) c k l *
         (∑ i,z3 Tr (a7 t) k i*kp i)*(∑ j,z3 Tr (a7 t) l j*e₁ t j):=by
     have h1:∑ a,z3 Tr (a7 t) c a*∑ i,∑ j,christoffel (chartMetric m b0) (a7 t) a i j*kp i*e₁ t j =
         ∑ i,∑ j,(∑ a,z3 Tr (a7 t) c a*christoffel (chartMetric m b0) (a7 t) a i j)*kp i*e₁ t j:=by
       simp_rw[mSm,sMl];rw[sCm]
       refine sCg rfl fun i _=>?_
       rw[sCm]
       refine sCg rfl fun j _=>sCg rfl fun a _=>by ring
     rw[h1];simp_rw[hchr,add_mul,sAd];congr 1;have hrhs:∑ k,∑ l,christoffel (chartMetric m b2) (Tr (a7 t)) c k l * (∑ i,z3 Tr (a7 t) k i*kp i)*(∑ j,z3 Tr (a7 t) l j*e₁ t j) = ∑ k,∑ l,∑ i,∑ j,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*(z3 Tr (a7 t) k i*kp i) *
           (z3 Tr (a7 t) l j*e₁ t j):=by
       refine sCg rfl fun k _=>sCg rfl fun l _=>?_
       simp_rw[mSm,sMl];rw[sCm]
     rw[hrhs];simp_rw[sMl]
     calc ∑ i,∑ j,∑ k,∑ l,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*z3 Tr (a7 t) k i *
             z3 Tr (a7 t) l j*kp i*e₁ t j
         = ∑ i,∑ k,∑ j,∑ l,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*z3 Tr (a7 t) k i * z3 Tr (a7 t) l j*kp i*e₁ t j := sCg rfl fun i _=>sCm
       _=∑ k,∑ i,∑ j,∑ l,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*z3 Tr (a7 t) k i * z3 Tr (a7 t) l j*kp i*e₁ t j:=sCm
       _=∑ k,∑ i,∑ l,∑ j,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*z3 Tr (a7 t) k i * z3 Tr (a7 t) l j*kp i*e₁ t j := sCg rfl fun k _=>sCg rfl fun i _=>sCm
       _=∑ k,∑ l,∑ i,∑ j,christoffel (chartMetric m b2) (Tr (a7 t)) c k l*(z3 Tr (a7 t) k i*kp i) *
             (z3 Tr (a7 t) l j*e₁ t j):=by
           refine sCg rfl fun k _=>?_
           rw[sCm]
           refine sCg rfl fun l _=>sCg rfl fun i _ =>
             sCg rfl fun j _=>by ring
   have hpart1:∑ a,(∑ i,coordinateDerivative i (fun u=>z3 Tr u c a) (a7 t)*kp i)*e₁ t a =
       ∑ i,∑ j,coordinateDerivative i (fun u=>z3 Tr u c j) (a7 t)*kp i*e₁ t j:=by
     simp_rw[sMl];exact sCm
   have hv₂c:∀ k,v₂ k=∑ i,z3 Tr (a7 t) k i*kp i:=fun k=>by
     dsimp only[v₂];rw[hv₂_eq];exact hf_coord (a7 t) h27 kp k
   have he₂c:∀ l,(fderiv ℝ Tr (a7 t) (e₁ t)) l=∑ j,z3 Tr (a7 t) l j*e₁ t j:=fun l =>
     hf_coord (a7 t) h27 (e₁ t) l
   rw[hpart1,h91,hTx];simp_rw[hv₂c,he₂c];ring
 have hvec:HasDerivWithinAt (fun τ=>∑ c:Fin m,(fderiv ℝ Tr (a7 τ) (e₁ τ)) c•eS c (1:ℝ))
     (∑ c:Fin m,(zf b2 (cA m b2 (γ t)) v₂ (fderiv ℝ Tr (a7 t) (e₁ t))) c •
       eS c (1:ℝ)) s t :=
   hFS (u:=Finset.univ) fun c _=>(hcomp_d c).smul_const (eS c (1:ℝ))
 have h90:∀ w:Md m,∑ c:Fin m,w c•eS c (1:ℝ)=w:=fun w=>by
   ext j;simp[sAp,pSg]
 exact (hvec.congr (fun τ _=>(h90 _).symm) (h90 _).symm).congr_deriv (h90 _)
set_option maxHeartbeats 600000 in
lemma qe {n:ℕ}
   {M:Type} [MetricSpace M] [CompleteSpace M]
   [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 (n+1)) x)]
   [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)]
   [IRM (𝓡 (n+1)) M]
   (q:M) {u:Md (n+1)} (hu:‖u‖=1) {T:ℝ} (hT:0 < T) :
   let γ:=z1 (m:=n+1) q (z0 q u);let F:=yt u hu
   ∃ E:ℝ->Fin (n+1)->Md (n+1),
     let Ep:M->ℝ->Fin (n+1)->Md (n+1):=fun p t α =>
       fderiv ℝ ((cA (n+1) (γ t)).symm.trans (cA (n+1) p))
         (cA (n+1) (γ t) (γ t)) (E t α)
     (∀ α,Ep q 0 α=z0 q (F (eS α (1:ℝ)))) ∧
     (∀ t∈Icc 0 T,∀ p:M,γ t∈(cA (n+1) p).source →
       Ep p t 0=deriv (cA (n+1) p∘γ) t) ∧
     (∀ t∈Icc 0 T,∀ p:M,γ t∈(cA (n+1) p).source->∀ α β, ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t α a*Ep p t β b = if α=β then 1 else 0) ∧
     (∀ a b:ℝ,Icc a b⊆Icc 0 T->∀ p:M,(∀ τ∈Icc a b,γ τ∈(cA (n+1) p).source) →
       ∀ τ∈Icc a b,∀ α, HasDerivWithinAt (fun s=>Ep p s α)
           (zf p (cA (n+1) p (γ τ)) (deriv (cA (n+1) p∘γ) τ) (Ep p τ α))
           (Icc a b) τ):=by
 intro γ F;let m:=n+1;have hTr_comp:∀ {b0 b2 p₃:M} {z:M}, z∈(cA m b0).source->z∈(cA m b2).source->z∈(cA m p₃).source →
     ∀ w:Md m,
     fderiv ℝ ((cA m b2).symm.trans (cA m p₃)) (cA m b2 z)
       (fderiv ℝ ((cA m b0).symm.trans (cA m b2)) (cA m b0 z) w) =
     fderiv ℝ ((cA m b0).symm.trans (cA m p₃)) (cA m b0 z) w:=by
   intro b0 b2 p₃ z hz₁ hz₂ hz₃ w;let T12:=(cA m b0).symm.trans (cA m b2);let T23:=(cA m b2).symm.trans (cA m p₃);let T13:=(cA m b0).symm.trans (cA m p₃)
   have h12:cA m b0 z∈T12.source:=⟨(cA m b0).map_source hz₁,by
     simpa[oSs,(cA m b0).left_inv hz₁] using hz₂⟩
   have h23:cA m b2 z∈T23.source:=⟨(cA m b2).map_source hz₂,by
     simpa[oSs,(cA m b2).left_inv hz₂] using hz₃⟩
   have hT12_z:T12 (cA m b0 z)=cA m b2 z:=by simp[T12,oTa,(cA m b0).left_inv hz₁]
   have hd12:DifferentiableAt ℝ T12 (cA m b0 z):=by
     have hcd:ContDiffOn ℝ ∞ T12 T12.source:=by
       rw[← cMD]
       exact (cMC (n:=∞) (x:=b2)).comp ((cMS (n:=∞) (x:=b0)).mono fun _ h=>h.1) fun _ h=>h.2
     exact (hcd.differentiableOn (by simp) _ h12).differentiableAt (T12.open_source.mem_nhds h12)
   have hd23:DifferentiableAt ℝ T23 (T12 (cA m b0 z)):=by
     rw[hT12_z]
     have hcd:ContDiffOn ℝ ∞ T23 T23.source:=by
       rw[← cMD]
       exact (cMC (n:=∞) (x:=p₃)).comp ((cMS (n:=∞) (x:=b2)).mono fun _ h=>h.1) fun _ h=>h.2
     exact (hcd.differentiableOn (by simp) _ h23).differentiableAt (T23.open_source.mem_nhds h23)
   have hev:T23∘T12 =ᶠ[𝓝 (cA m b0 z)] T13:=by
     filter_upwards[T12.open_source.mem_nhds h12,hd12.continuousAt.preimage_mem_nhds (T23.open_source.mem_nhds (hT12_z ▸ h23))] with y hy1 hy2
     simp only[Function.comp_apply,T12,T23,T13,oTa]
     rw[(cA m b2).left_inv (by simpa using hy1.2)]
   rw[← hT12_z,← cCa,← fderiv_comp _ hd23 hd12,hev.fderiv_eq]
 have hTr_self:∀ (p:M) {z:M} (hz:z∈(cA m p).source) (w:Md m),
     fderiv ℝ ((cA m p).symm.trans (cA m p)) (cA m p z) w=w:=by
   intro p z hz w;have htar:cA m p z∈(cA m p).target:=(cA m p).map_source hz
   have hev:((cA m p).symm.trans (cA m p):Md m->Md m) =ᶠ[𝓝 (cA m p z)] id:=by
     filter_upwards[(cA m p).open_target.mem_nhds htar] with y hy
     simp[oTa,(cA m p).right_inv hy]
   rw[hev.fderiv_eq,fderiv_id];rfl
 have h40:Continuous γ := continuousOn_univ.mp (z4 q (z0 q u)).1
 have hcov:∀ t∈Icc (0:ℝ) T,∃ ε > 0,∀ s∈Icc (0:ℝ) T,|s-t| < ε->γ s∈(cA m (γ t)).source:=by
   intro t _;have hnhds:γ ⁻¹' (cA m (γ t)).source∈𝓝 t := h40.continuousAt.preimage_mem_nhds ((cA m (γ t)).open_source.mem_nhds (mCS _ _));obtain⟨ε,hε,kf⟩:=Metric.mem_nhds_iff.mp hnhds
   exact⟨ε,hε,fun s _ hs=>kf (by simpa[mem_ball,rDe] using hs)⟩
 obtain⟨δ,hδ_pos,hleb⟩:=lebesgue_number_lemma_of_metric (isCompact_Icc (a:=(0:ℝ)) (b:=T))
   (ι:=M) (c:=fun p=>γ ⁻¹' (cA m p).source)
   (fun p=>(cA m p).open_source.preimage h40)
   (fun t _=>Set.mem_iUnion.mpr ⟨γ t,mCS _ _⟩)
 let N:ℕ:=Nat.ceil (2*T/δ)+1;have hN_pos:0 < N:=Nat.succ_pos _;have h59:(0:ℝ) < N:=Nat.cast_pos.mpr hN_pos;let h:ℝ:=T/N;have h18:0 < h:=dPs hT h59
 have hh_lt:h < δ:=by
   have h1:2*T/δ<=(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
   have h2:2*T<=(N:ℝ)*δ:=(div_le_iff₀ hδ_pos).mp h1;rw[show h=T/N from rfl,div_lt_iff₀ h59];nlinarith
 have hchart_step:∀ k:ℕ,k < N->∃ p:M,∀ τ∈Icc ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h),
     γ τ∈(cA m p).source:=fun k hk=>by
   have hk_mem:(k:ℝ)*h∈Icc (0:ℝ) T:=⟨by positivity,by
     have:(k:ℝ)<=N:=by exact_mod_cast hk.le
     calc (k:ℝ)*h<=(N:ℝ)*(T/N):=mlR this h18.le
       _=T:=mul_div_cancel₀ T h59.ne'⟩
   obtain⟨p,hp⟩:=hleb ((k:ℝ)*h) hk_mem
   refine⟨p,fun τ a4=>hp ?_⟩
   rw[mem_ball,rDe,abs_lt]
   have h1:(((k+1:ℕ):ℝ)*h)=(k:ℝ)*h+h:=by push_cast;ring
   constructor<;>linarith[a4.1,a4.2]
 choose p_step hp_step using hchart_step
 have hsolve_chart:∀ {a b:ℝ} (hab:a<=b) (p:M) (h9:∀ τ∈Icc a b,γ τ∈(cA m p).source)
     (h70:Fin m->Md m),
     ∃ e:ℝ->Fin m->Md m, (∀ α,e a α=h70 α) ∧
       (∀ τ∈Icc a b,∀ α,HasDerivWithinAt (fun s=>e s α)
         (zf p (cA m p (γ τ)) (deriv (cA m p∘γ) τ) (e τ α)) (Icc a b) τ):=by
   intro a b hab p h9 h70;have kg:=zk (z4 q (z0 q u)) h9
   have h42:ContinuousOn (fun τ=>(cA m p (γ τ),deriv (cA m p∘γ) τ)) (Icc a b) := fun τ a4=>(kg τ a4).continuousWithinAt
   let Aop:ℝ->Md m →L[ℝ] Md m:=fun τ =>
     LinearMap.toContinuousLinearMap
       { toFun:=fun w=>zf p (cA m p (γ τ)) (deriv (cA m p∘γ) τ) w
         map_add':=fun w₁ w₂=>by
           ext c;simp only[zf,PiLp.toLp_apply,pAa,mul_add,sAd];ring
         map_smul':=fun r w=>by
           ext c;simp only[zf,PiLp.toLp_apply,pSa,sEm,RingHom.id_apply]
           rw[mul_neg,mSm];congr 1;refine sCg rfl fun i _=>?_
           rw[mSm];refine sCg rfl fun j _=>by ring }
   have hA_cont:ContinuousOn Aop (Icc a b):=by
     have hcoord:∀ α:Fin m,ContinuousOn (fun τ=>Aop τ (eS α (1:ℝ))) (Icc a b):=fun α=>by
       have kz:∀ c:Fin m,ContinuousOn (fun τ=>(Aop τ (eS α (1:ℝ))) c) (Icc a b):=fun c=>by
         have kl:∀ τ,(Aop τ (eS α (1:ℝ))) c = -(∑ i,christoffel (chartMetric m p) (cA m p (γ τ)) c i α *
               (deriv (cA m p∘γ) τ) i):=fun τ=>by
           simp only[Aop,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,zf, PiLp.toLp_apply,EuclideanSpace.single_apply]
           congr 1;refine sCg rfl fun i _=>by simp
         simp_rw[kl]
         refine (cFS _ fun i _=>?_).neg
         have hΓ:=((zC (zc p) c i α).continuousOn).comp
           (continuous_fst.comp_continuousOn h42) fun τ a4=>(cA m p).map_source (h9 τ a4)
         have hvi:=(pJ i:Md m →L[ℝ] ℝ).continuous.comp_continuousOn
           (continuous_snd.comp_continuousOn h42)
         exact hΓ.mul hvi
       have h90:∀ τ,Aop τ (eS α (1:ℝ)) =
           ∑ c:Fin m,(Aop τ (eS α (1:ℝ))) c•eS c (1:ℝ):=fun τ=>by
         ext j;simp[sAp,pSg]
       have hsum_c:ContinuousOn (fun τ=>∑ c:Fin m,(Aop τ (eS α (1:ℝ))) c•eS c (1:ℝ)) (Icc a b) := cFS Finset.univ fun c _=>(kz c).smul cOC
       exact hsum_c.congr fun τ _=>h90 τ
     have hA_eq:∀ τ,Aop τ=∑ α:Fin m, (pJ α:Md m →L[ℝ] ℝ).smulRight
           (Aop τ (eS α (1:ℝ))):=fun τ=>by
       refine ContinuousLinearMap.ext fun w=>?_
       simp only[FunLike.coe_sum,sAp,ContinuousLinearMap.smulRight_apply]
       have hw:w=∑ α:Fin m,w α•eS α (1:ℝ):=by ext j;simp[sAp,pSg]
       conv_lhs=>rw[hw,map_sum]
       refine sCg rfl fun α _=>by rw[map_smul];rfl
     have hsum_A:ContinuousOn (fun τ=>∑ α:Fin m, (pJ α:Md m →L[ℝ] ℝ).smulRight
           (Aop τ (eS α (1:ℝ)))) (Icc a b) :=
       cFS Finset.univ fun α _ =>
         (ContinuousLinearMap.smulRightL ℝ (Md m) (Md m)
           (pJ α:Md m →L[ℝ] ℝ)).continuous.comp_continuousOn (hcoord α)
     exact hsum_A.congr fun τ _=>hA_eq τ
   have hsol:∀ α:Fin m,∃ y:ℝ->Md m,y a=h70 α ∧
       ∀ τ∈Icc a b,HasDerivWithinAt y (Aop τ (y τ)) (Icc a b) τ:=fun α =>
     yH hab Aop hA_cont (h70 α)
   choose y hy_init hy_d using hsol
   exact⟨fun τ α=>y α τ,hy_init,fun τ a4 α=>hy_d α τ a4⟩
 have hind:∀ k:ℕ,(hk:k<=N)->∃ E:ℝ->Fin m->Md m, (∀ α,E 0 α=fderiv ℝ ((cA m q).symm.trans (cA m (γ 0)))
       (cA m q q) (z0 q (F (eS α (1:ℝ))))) ∧
     (∀ j:ℕ,(hj:j < k)->∀ τ∈Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h),∀ α, HasDerivWithinAt
         (fun s=>fderiv ℝ ((cA m (γ s)).symm.trans (cA m (p_step j (hj.trans_le hk))))
           (cA m (γ s) (γ s)) (E s α))
         (zf (p_step j (hj.trans_le hk))
           (cA m (p_step j (hj.trans_le hk)) (γ τ))
           (deriv (cA m (p_step j (hj.trans_le hk))∘γ) τ)
           (fderiv ℝ ((cA m (γ τ)).symm.trans (cA m (p_step j (hj.trans_le hk))))
             (cA m (γ τ) (γ τ)) (E τ α)))
         (Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h)) τ):=by
   intro k
   induction k with
   | zero =>
     intro _
     refine⟨fun _ α=>fderiv ℝ ((cA m q).symm.trans (cA m (γ 0)))
       (cA m q q) (z0 q (F (eS α (1:ℝ)))),fun _=>rfl,
       fun _ hj=>absurd hj (Nat.not_lt_zero _)⟩
   | succ k ih =>
     intro hkN;obtain⟨E_prev,hE0_prev,hE_steps⟩:=ih (Nat.le_of_succ_le hkN);have hk_lt:k < N:=hkN;let p:=p_step k hk_lt;let a:=(k:ℝ)*h;let b:=((k+1:ℕ):ℝ)*h
     have hab:a<=b:=by dsimp[a,b];push_cast;linarith
     have h65:∀ τ∈Icc a b,γ τ∈(cA m p).source:=hp_step k hk_lt
     let h70:Fin m->Md m:=fun α =>
       fderiv ℝ ((cA m (γ a)).symm.trans (cA m p)) (cA m (γ a) (γ a)) (E_prev a α)
     obtain⟨e_loc,he_init,he_d⟩:=hsolve_chart hab p h65 h70
     let E_new:ℝ->Fin m->Md m:=fun s α =>
       if s<=a then E_prev s α
       else fderiv ℝ ((cA m p).symm.trans (cA m (γ s))) (cA m p (γ s)) (e_loc s α)
     refine⟨E_new,fun α=>?_,fun j hj τ a4 α=>?_⟩
     · have h0a:(0:ℝ)<=a:=by dsimp[a];positivity
       simp only[E_new,h0a,ite_true];exact hE0_prev α
     · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
       · have hsub_le:∀ s∈Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h),s<=a:=fun s hs=>by
           have hj1:((j+1:ℕ):ℝ)<=(k:ℝ):=by exact_mod_cast hjk
           exact hs.2.trans (mlR hj1 h18.le)
         have hh:∀ s∈Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h),E_new s α=E_prev s α := fun s hs=>if_pos (hsub_le s hs)
         exact ((hE_steps j hjk τ a4 α).congr (fun s hs=>by rw[hh s hs])
           (by rw[hh τ a4])).congr_deriv (by rw[hh τ a4])
       · have hh:∀ s∈Icc a b, fderiv ℝ ((cA m (γ s)).symm.trans (cA m p)) (cA m (γ s) (γ s)) (E_new s α) =
             e_loc s α:=fun s hs=>by
           by_cases hsa:s<=a
           · have hs_eq:s=a:=lAn hsa hs.1;subst hs_eq;simp only[E_new,lRf,ite_true];exact (he_init α).symm
           · simp only[E_new,hsa,ite_false];rw[hTr_comp (h65 s hs) (mCS _ _) (h65 s hs),hTr_self p (h65 s hs)]
         have hd:=(he_d τ a4 α).congr hh (hh τ a4);rwa [← hh τ a4] at hd
 obtain⟨E,hE0,hE_steps⟩:=hind N lRf
 let Ep:M->ℝ->Fin m->Md m:=fun p t α =>
   fderiv ℝ ((cA m (γ t)).symm.trans (cA m p)) (cA m (γ t) (γ t)) (E t α)
 have h30:∀ a b:ℝ,Icc a b⊆Icc 0 T->∀ p:M,(∀ τ∈Icc a b,γ τ∈(cA m p).source) →
     ∀ τ∈Icc a b,∀ α,HasDerivWithinAt (fun s=>Ep p s α)
       (zf p (cA m p (γ τ)) (deriv (cA m p∘γ) τ) (Ep p τ α)) (Icc a b) τ:=by
   intro a b hab_sub p h65 τ a4 α
   have kc:∀ j:ℕ,(hj:j < N)->∀ t∈Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h)∩Icc a b, HasDerivWithinAt (fun s=>Ep p s α)
         (zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t α))
         (Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h)∩Icc a b) t:=fun j hj t ht=>by
     let pj:=p_step j hj;let Ij:=Icc ((j:ℝ)*h) (((j+1:ℕ):ℝ)*h)∩Icc a b
     have hsrc1:∀ s∈Ij,γ s∈(cA m pj).source:=fun s hs=>hp_step j hj s hs.1
     have hsrc2:∀ s∈Ij,γ s∈(cA m p).source:=fun s hs=>h65 s hs.2
     have hγ_d:HasDerivWithinAt (cA m pj∘γ) (deriv (cA m pj∘γ) t) Ij t:=by
       have kg:=zk (z4 q (z0 q u)) (hp_step j hj)
       exact (((cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (kg t ht.1)).mono
         inter_subset_left).congr_deriv rfl
     have hv₂_eq:deriv (cA m p∘γ) t = fderiv ℝ ((cA m pj).symm.trans (cA m p)) (cA m pj (γ t))
           (deriv (cA m pj∘γ) t) :=
       congrArg Prod.snd (zF (z4 q (z0 q u)) (hsrc1 t ht) (hsrc2 t ht))
     have htr:=qn hsrc1 hsrc2 ht hγ_d hv₂_eq ((hE_steps j hj t ht.1 α).mono inter_subset_left)
     have hh:∀ s∈Ij, fderiv ℝ ((cA m pj).symm.trans (cA m p)) (cA m pj (γ s)) (Ep pj s α) = Ep p s α:=fun s hs=>hTr_comp (mCS _ _) (hsrc1 s hs) (hsrc2 s hs) (E s α)
     have h1:=htr.congr (fun s hs=>(hh s hs).symm) (hh t ht).symm
     rwa [hh t ht] at h1
   have hτ_0T:=hab_sub a4;let k0:ℕ:=min (N-1) (Nat.floor (τ/h));have h51:k0 < N:=lEL (mnL _ _) (Nat.sub_lt hN_pos zLt)
   have ks:τ∈Icc ((k0:ℝ)*h) (((k0+1:ℕ):ℝ)*h):=by
     constructor
     · have hle:(k0:ℝ)<=τ/h:=(by exact_mod_cast mnR _ _:(k0:ℝ)<=(Nat.floor (τ/h):ℝ)).trans
         (Nat.floor_le (dNn hτ_0T.1 h18.le))
       exact (le_div_iff₀ h18).mp hle
     · by_cases hfl:Nat.floor (τ/h) < N-1
       · have hk0_eq:k0=Nat.floor (τ/h):=min_eq_right hfl.le;rw[hk0_eq,Nat.cast_add,Nat.cast_one];exact ((div_le_iff₀ h18).mp (Nat.lt_floor_add_one (τ/h)).le)
       · have hk0_eq:k0=N-1:=min_eq_left (not_lt.mp hfl);rw[hk0_eq,Nat.sub_add_cancel hN_pos,show (N:ℝ)*h=T from mul_div_cancel₀ T h59.ne'];exact hτ_0T.2
   by_cases hleft:(k0:ℝ)*h < τ
   · by_cases hright:τ < ((k0+1:ℕ):ℝ)*h
     · exact (kc k0 h51 τ ⟨ks,a4⟩).mono_of_mem_nhdsWithin
         (by rw[Set.inter_comm];exact inter_mem_nhdsWithin (Icc a b) (iMn hleft hright))
     · have hm:τ=((k0+1:ℕ):ℝ)*h:=lAn ks.2 (not_lt.mp hright)
       by_cases hk1:k0+1 < N
       · have hL':HasDerivWithinAt (fun s=>Ep p s α) _ (Icc a b∩Iic τ) τ :=
           (kc k0 h51 τ ⟨ks,a4⟩).mono_of_mem_nhdsWithin (by
             rw[mNw]
             exact⟨Ioi ((k0:ℝ)*h),iOm hleft,fun s hs=>⟨⟨(mem_Ioi.mp hs.1).le,hs.2.2.trans_eq hm⟩,hs.2.1⟩⟩)
         have hR':HasDerivWithinAt (fun s=>Ep p s α) _ (Icc a b∩Ici τ) τ :=
           (kc (k0+1) hk1 τ ⟨⟨hm.ge,by rw[hm];exact mlR (by exact_mod_cast Nat.le_succ _) h18.le⟩,a4⟩).mono_of_mem_nhdsWithin (by
             rw[mNw]
             exact⟨Iio (((k0+1+1:ℕ):ℝ)*h),iIm (by rw[hm];exact mLtR (by exact_mod_cast Nat.lt_succ_self _) h18), fun s hs=>⟨⟨hm.ge.trans hs.2.2,(mem_Iio.mp hs.1).le⟩,hs.2.1⟩⟩)
         have hun:(Icc a b∩Iic τ)∪(Icc a b∩Ici τ)=Icc a b:=by ext s;simp only[mem_union,mem_inter_iff,mem_Iic,mem_Ici];exact⟨fun h=>h.elim And.left And.left,fun hs=>(le_total s τ).imp (fun h=>⟨hs,h⟩) (fun h=>⟨hs,h⟩)⟩
         rw[← hun];exact hL'.union hR'
       · have hτT:τ=T:=by
           have hk_eq:k0+1=N:=lAn h51 (not_lt.mp hk1);rw[hm,hk_eq,show (N:ℝ)*h=T from mul_div_cancel₀ T h59.ne']
         exact (kc k0 h51 τ ⟨ks,a4⟩).mono_of_mem_nhdsWithin (by
           rw[mNw]
           exact⟨Ioi ((k0:ℝ)*h),iOm hleft,fun s hs =>
             ⟨⟨(mem_Ioi.mp hs.1).le,(hab_sub hs.2).2.trans_eq (hτT.symm.trans hm)⟩,hs.2⟩⟩)
   · have hm:τ=(k0:ℝ)*h:=lAn (not_lt.mp hleft) ks.1
     rcases Nat.eq_zero_or_pos k0 with hk0 | hk0_pos
     · have hτ0:τ=0:=by simp[hm,hk0]
       exact (kc k0 h51 τ ⟨ks,a4⟩).mono_of_mem_nhdsWithin (by
         rw[mNw]
         exact⟨Iio (((k0+1:ℕ):ℝ)*h),iIm (by rw[hm];push_cast;linarith),
           fun s hs=>⟨⟨by rw[hk0];simp[(hab_sub hs.2).1],(mem_Iio.mp hs.1).le⟩,hs.2⟩⟩)
     · have hkm1:k0-1 < N:=(Nat.sub_lt hk0_pos zLt).trans h51;have hk_succ:k0-1+1=k0:=Nat.sub_add_cancel hk0_pos
       have hL':HasDerivWithinAt (fun s=>Ep p s α) _ (Icc a b∩Iic τ) τ :=
         (kc (k0-1) hkm1 τ ⟨⟨by rw[hm];exact mlR (by exact_mod_cast Nat.sub_le k0 1) h18.le,
           by rw[hk_succ,hm]⟩,a4⟩).mono_of_mem_nhdsWithin (by
           rw[mNw]
           exact⟨Ioi (((k0-1:ℕ):ℝ)*h),iOm (by
             rw[hm];exact mLtR (by exact_mod_cast Nat.sub_lt hk0_pos zLt) h18),
             fun s hs=>⟨⟨(mem_Ioi.mp hs.1).le,by rw[hk_succ,← hm];exact hs.2.2⟩,hs.2.1⟩⟩)
       have hR':HasDerivWithinAt (fun s=>Ep p s α) _ (Icc a b∩Ici τ) τ :=
         (kc k0 h51 τ ⟨ks,a4⟩).mono_of_mem_nhdsWithin (by
           rw[mNw]
           exact⟨Iio (((k0+1:ℕ):ℝ)*h),iIm (by rw[hm];exact mLtR (by exact_mod_cast Nat.lt_succ_self _) h18), fun s hs=>⟨⟨hm.ge.trans hs.2.2,(mem_Iio.mp hs.1).le⟩,hs.2.1⟩⟩)
       have hun:(Icc a b∩Iic τ)∪(Icc a b∩Ici τ)=Icc a b:=by ext s;simp only[mem_union,mem_inter_iff,mem_Iic,mem_Ici];exact⟨fun h=>h.elim And.left And.left,fun hs=>(le_total s τ).imp (fun h=>⟨hs,h⟩) (fun h=>⟨hs,h⟩)⟩
       rw[← hun];exact hL'.union hR'
 have hEp0:∀ α,Ep q 0 α=z0 q (F (eS α (1:ℝ))):=fun α=>by
   have h54:γ 0=q:=za q _;dsimp only[Ep];rw[hE0 α,h54];rw[hTr_comp (mCS (Md m) q) (mCS _ _) (mCS _ _), hTr_self q (mCS _ _)]
 have hinner_const:∀ α β,∀ t∈Icc 0 T,∀ p:M,γ t∈(cA m p).source →
     ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*Ep p t α a*Ep p t β b =
       if α=β then 1 else 0:=by
   intro α β
   let φ:ℝ->ℝ:=fun t =>
     ∑ a,∑ b,chartMetric m (γ t) (cA m (γ t) (γ t)) a b*E t α a*E t β b
   have h75:∀ t∈Icc 0 T,∀ p:M,γ t∈(cA m p).source →
       ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*Ep p t α a*Ep p t β b=φ t :=
     fun t _ p hp=>zU (mCS _ _) hp (E t α) (E t β)
   have hφ_d0:∀ t∈Icc 0 T,HasDerivWithinAt φ 0 (Icc 0 T) t:=fun t ht=>by
     obtain⟨ε,hε,kf⟩:=hcov t ht;let p:=γ t;let U:=Icc (max 0 (t-ε/2)) (min T (t+ε/2))
     have kh:U⊆Icc 0 T:=fun s hs=>⟨(mxL _ _).trans hs.1,hs.2.trans (mnL _ _)⟩
     have b5:∀ s∈U,γ s∈(cA m p).source:=fun s hs =>
       kf s (kh hs) (by rw[abs_lt];constructor<;>linarith[hs.1,hs.2,mxR (0:ℝ) (t-ε/2),mnR T (t+ε/2)])
     have kw:t∈U:=⟨mXl ht.1 (by linarith),lMn ht.2 (by linarith)⟩
     have kg:=zk (z4 q (z0 q u)) b5;have hmc:=zK p
       (X':=fun _=>zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t α))
       (Y':=fun _=>zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t β))
       ((cA m p).map_source (b5 t kw))
       (by simpa[Function.comp_def,z7] using
         (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (kg t kw))
       (h30 _ _ kh p b5 t kw α)
       (h30 _ _ kh p b5 t kw β)
     have hzero:(∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b * ((zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t α)) a + ∑ i,∑ j,christoffel (chartMetric m p) (cA m p (γ t)) a i j * (deriv (cA m p∘γ) t) i*Ep p t α j)*Ep p t β b) + ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*Ep p t α a * ((zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t β)) b + ∑ i,∑ j,christoffel (chartMetric m p) (cA m p (γ t)) b i j *
               (deriv (cA m p∘γ) t) i*Ep p t β j)=0:=by
       simp[zf]
     have hh:∀ s∈U,φ s=∑ a,∑ b,chartMetric m p (cA m p (γ s)) a b*Ep p s α a*Ep p s β b := fun s hs=>(h75 s (kh hs) p (b5 s hs)).symm
     exact ((hmc.congr_deriv hzero).congr hh (hh t kw)).mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Ioo (t-ε/2) (t+ε/2),oMn (by linarith) (by linarith),fun s hs =>
         ⟨mXl hs.2.1 hs.1.1.le,lMn hs.2.2 hs.1.2.le⟩⟩)
   have hφ0:φ 0=if α=β then 1 else 0:=by
     have h54:γ 0=q:=za q _;rw[← h75 0 ⟨lRf,hT.le⟩ q (h54 ▸ mCS _ _),hEp0 α,hEp0 β,h54, y2 q,lIm];simp[eAs,EuclideanSpace.single_apply,eq_comm]
   intro t ht p hp
   rw[h75 t ht p hp,(cIc (0:ℝ) T).is_const_of_fderivWithin_eq_zero
     (fun s hs=>(hφ_d0 s hs).differentiableWithinAt)
     (fun s hs=>by simpa using (hφ_d0 s hs).hasFDerivWithinAt.fderivWithin (uDI hT s hs))
     ht ⟨lRf,hT.le⟩,hφ0]
 have h60:∀ t∈Icc 0 T,∀ p:M,γ t∈(cA m p).source →
     Ep p t 0=deriv (cA m p∘γ) t:=by
   let ψ:ℝ->ℝ:=fun t =>
     let p:=γ t;let d:=Ep p t 0-deriv (cA m p∘γ) t
     ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*d a*d b
   have h74:∀ t∈Icc 0 T,∀ p:M,γ t∈(cA m p).source →
       let d:=Ep p t 0-deriv (cA m p∘γ) t
       ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*d a*d b=ψ t:=fun t _ p hp=>by
     have hv_tr:deriv (cA m p∘γ) t = fderiv ℝ ((cA m (γ t)).symm.trans (cA m p)) (cA m (γ t) (γ t))
           (deriv (cA m (γ t)∘γ) t) :=
       congrArg Prod.snd (zF (z4 q (z0 q u)) (mCS _ _) hp)
     have hE_self:Ep (γ t) t 0=E t 0:=hTr_self (γ t) (mCS _ _) (E t 0);have hd_tr:Ep p t 0-deriv (cA m p∘γ) t = fderiv ℝ ((cA m (γ t)).symm.trans (cA m p)) (cA m (γ t) (γ t))
           (Ep (γ t) t 0-deriv (cA m (γ t)∘γ) t):=by
       rw[map_sub,hE_self,← hv_tr]
     rw[hd_tr];exact zU (mCS _ _) hp _ _
   have hψ_d0:∀ t∈Icc 0 T,HasDerivWithinAt ψ 0 (Icc 0 T) t:=fun t ht=>by
     obtain⟨ε,hε,kf⟩:=hcov t ht;let p:=γ t;let U:=Icc (max 0 (t-ε/2)) (min T (t+ε/2))
     have kh:U⊆Icc 0 T:=fun s hs=>⟨(mxL _ _).trans hs.1,hs.2.trans (mnL _ _)⟩
     have b5:∀ s∈U,γ s∈(cA m p).source:=fun s hs =>
       kf s (kh hs) (by rw[abs_lt];constructor<;>linarith[hs.1,hs.2,mxR (0:ℝ) (t-ε/2),mnR T (t+ε/2)])
     have kg:=zk (z4 q (z0 q u)) b5
     have kw:t∈U:=⟨mXl ht.1 (by linarith),lMn ht.2 (by linarith)⟩
     have hd_diff:HasDerivWithinAt (fun s=>Ep p s 0-deriv (cA m p∘γ) s)
         (zf p (cA m p (γ t)) (deriv (cA m p∘γ) t)
           (Ep p t 0-deriv (cA m p∘γ) t)) U t:=by
       have hv_d:HasDerivWithinAt (fun s=>deriv (cA m p∘γ) s)
           (zf p (cA m p (γ t)) (deriv (cA m p∘γ) t)
             (deriv (cA m p∘γ) t)) U t:=by
         simpa[Function.comp_def,z7,zf] using
           (cSn ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (kg t kw)
       refine ((h30 _ _ kh p b5 t kw 0).fun_sub hv_d).congr_deriv ?_
       ext c;simp only[zf,PiLp.toLp_apply,pBa,mul_sub,sSb];ring
     have hmc:=zK p
       (X':=fun _=>zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t 0-deriv (cA m p∘γ) t))
       (Y':=fun _=>zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t 0-deriv (cA m p∘γ) t))
       ((cA m p).map_source (b5 t kw))
       (by simpa[Function.comp_def,z7] using
         (cFs ℝ (Md m) (Md m)).hasFDerivAt.comp_hasDerivWithinAt t (kg t kw))
       hd_diff hd_diff
     have hzero:(∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b * ((zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t 0-deriv (cA m p∘γ) t)) a + ∑ i,∑ j,christoffel (chartMetric m p) (cA m p (γ t)) a i j * (deriv (cA m p∘γ) t) i*(Ep p t 0-deriv (cA m p∘γ) t) j) * (Ep p t 0-deriv (cA m p∘γ) t) b) + ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b*(Ep p t 0-deriv (cA m p∘γ) t) a * ((zf p (cA m p (γ t)) (deriv (cA m p∘γ) t) (Ep p t 0-deriv (cA m p∘γ) t)) b + ∑ i,∑ j,christoffel (chartMetric m p) (cA m p (γ t)) b i j *
               (deriv (cA m p∘γ) t) i*(Ep p t 0-deriv (cA m p∘γ) t) j)=0:=by
       simp[zf]
     have hh:∀ s∈U,ψ s=∑ a,∑ b,chartMetric m p (cA m p (γ s)) a b * (Ep p s 0-deriv (cA m p∘γ) s) a*(Ep p s 0-deriv (cA m p∘γ) s) b := fun s hs=>(h74 s (kh hs) p (b5 s hs)).symm
     exact ((hmc.congr_deriv hzero).congr hh (hh t kw)).mono_of_mem_nhdsWithin (by
       rw[mNw]
       exact⟨Ioo (t-ε/2) (t+ε/2),oMn (by linarith) (by linarith),fun s hs =>
         ⟨mXl hs.2.1 hs.1.1.le,lMn hs.2.2 hs.1.2.le⟩⟩)
   have hψ0:ψ 0=0:=by
     have h54:γ 0=q:=za q _;rw[← h74 0 ⟨lRf,hT.le⟩ q (h54 ▸ mCS _ _),hEp0 0,zX, (zd q (z0 q u)).deriv,sub_self];simp
   intro t ht p hp;have h0:∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b *
       (Ep p t 0-deriv (cA m p∘γ) t) a*(Ep p t 0-deriv (cA m p∘γ) t) b=0:=by
     rw[h74 t ht p hp,(cIc (0:ℝ) T).is_const_of_fderivWithin_eq_zero
       (fun s hs=>(hψ_d0 s hs).differentiableWithinAt)
       (fun s hs=>by simpa using (hψ_d0 s hs).hasFDerivWithinAt.fderivWithin (uDI hT s hs))
       ht ⟨lRf,hT.le⟩,hψ0]
   by_contra hne
   have hpd:=(Matrix.posDef_iff_dotProduct_mulVec.mp
     (zz p ((cA m p).map_source hp))).2
     (x:=fun i=>(Ep p t 0-deriv (cA m p∘γ) t) i)
     (fun h=>hne (sub_eq_zero.mp (PiLp.ext fun i=>congrFun h i)))
   have hpos:0 < ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b *
       (Ep p t 0-deriv (cA m p∘γ) t) a*(Ep p t 0-deriv (cA m p∘γ) t) b:=by
     have heq:star (fun i=>(Ep p t 0-deriv (cA m p∘γ) t) i) ⬝ᵥ
         (chartMetric m p (cA m p (γ t))).mulVec
           (fun i=>(Ep p t 0-deriv (cA m p∘γ) t) i) =
         ∑ a,∑ b,chartMetric m p (cA m p (γ t)) a b * (Ep p t 0-deriv (cA m p∘γ) t) a *
           (Ep p t 0-deriv (cA m p∘γ) t) b:=by
       simp only[dotProduct,Matrix.mulVec,star_trivial,mSm]
       refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
     rwa [← heq]
   linarith
 exact⟨E,hEp0,h60,fun t ht p hp α β=>hinner_const α β t ht p hp,h30⟩
lemma q9 {n:ℕ}
   {M:Type} [MetricSpace M] [CompleteSpace M]
   [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 (n+1)) x)]
   [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)]
   [IRM (𝓡 (n+1)) M]
   (hRic:RicciNonneg (n+1) M)
   (p:M) {x:Md (n+1)} (hx:x∈(cA (n+1) p).target)
   {e:Fin (n+1)->Md (n+1)}
   (horth:∀ α β,∑ a,∑ b,chartMetric (n+1) p x a b*e α a*e β b=if α=β then 1 else 0) :
   let g:=chartMetric (n+1) p;let v:=e 0
   let K:Matrix (Fin n) (Fin n) ℝ:=fun i k =>
     ∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*e i.succ l*e k.succ j*v a*v b
   K.IsSymm/\0<=K.trace:=by
 intro g v K;have hg:=zc (m:=n+1) p
 have hsymm:K.IsSymm:=by
   ext i k;simp only[tAp,K]
   calc ∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*e k.succ l*e i.succ j*v a*v b
       = ∑ l,∑ j,∑ a,∑ b,z6 g x l j a b*e k.succ l*e i.succ j*v a*v b := sCg rfl fun _ _=>sCm
     _=∑ j,∑ l,∑ a,∑ b,z6 g x l j a b*e k.succ l*e i.succ j*v a*v b:=sCm
     _=∑ j,∑ l,∑ b,∑ a,z6 g x l j a b*e k.succ l*e i.succ j*v a*v b := sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
     _=∑ j,∑ b,∑ l,∑ a,z6 g x l j a b*e k.succ l*e i.succ j*v a*v b := sCg rfl fun _ _=>sCm
     _=∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*e i.succ l*e k.succ j*v a*v b:=by
         refine sCg rfl fun j _=>sCg rfl fun b _ =>
           sCg rfl fun l _=>sCg rfl fun a _=>?_
         have hR:z6 g x l j a b=z6 g x j l b a:=by rw[qf hg hx j l b a,yu g x b a j l, zW hg hx b j a l];ring
         rw[hR];ring
 have kz:∀ l j,∑ α:Fin (n+1),e α l*e α j=(g x)⁻¹ l j:=by
   let P:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun a α=>e α a
   have hPGP:Pᵀ*g x*P=1:=by
     ext α β;simp only[mAp,tAp,oAp];dsimp only[P]
     have h1:∑ b,(∑ a,e α a*g x a b)*e β b=∑ a,∑ b,g x a b*e α a*e β b:=by
       simp_rw[sMl];rw[sCm]
       refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
     rw[h1,horth α β]
   have hP_unit:IsUnit P.det:=by
     have hd:P.det*(g x).det*P.det=1:=by
       have h:=congrArg Matrix.det hPGP;simpa[dMl,dTrM,dOn] using h
     exact isUnit_iff_ne_zero.mpr fun h0=>by rw[h0,zero_mul,zero_mul] at hd;exact zero_ne_one hd
   have hPPt:P*Pᵀ=(g x)⁻¹:=by
     have h1:P*(Pᵀ*g x*P)*P⁻¹=1:=by rw[hPGP,Matrix.mul_one,Matrix.mul_nonsing_inv P hP_unit]
     have h2:P*Pᵀ*g x=1:=by simpa[mAs,Matrix.mul_nonsing_inv P hP_unit,Matrix.mul_one] using h1
     have h3:=congrArg (fun M=>M*(g x)⁻¹) h2
     simpa[mAs,Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hg.det_pos hx).ne'), Matrix.mul_one,Matrix.one_mul] using h3
   intro l j;have h:=congrFun (congrFun hPPt l) j;rw[mAp] at h;simp only[tAp] at h;exact h
 have hK0:∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b=0:=by
   have hneg:∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b =
       -(∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b):=by
     calc ∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b
         = ∑ a,∑ l,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b:=sCm
       _=∑ a,∑ j,∑ l,∑ b,z6 g x l j a b*v l*v j*v a*v b := sCg rfl fun _ _=>sCm
       _=∑ a,∑ j,∑ b,∑ l,z6 g x l j a b*v l*v j*v a*v b := sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
       _=∑ a,∑ b,∑ j,∑ l,z6 g x l j a b*v l*v j*v a*v b := sCg rfl fun _ _=>sCm
       _=∑ b,∑ a,∑ j,∑ l,z6 g x l j a b*v l*v j*v a*v b:=sCm
       _=-(∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*v l*v j*v a*v b):=by
           simp only[← sNg]
           refine sCg rfl fun b _=>sCg rfl fun a _ =>
             sCg rfl fun j _=>sCg rfl fun l _=>?_
           rw[zW hg hx b j a l];ring
   linarith
 have htr_eq:K.trace=∑ a,∑ b,ricci g x a b*v a*v b:=by
   have hsum_all:K.trace=∑ α:Fin (n+1),
       ∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*e α l*e α j*v a*v b:=by
     rw[Fin.sum_univ_succ,hK0,zero_add];rfl
   rw[hsum_all];have hginv_symm:((g x)⁻¹).IsSymm:=(hg.symm x hx).inv
   calc ∑ α:Fin (n+1),∑ l,∑ a,∑ j,∑ b,z6 g x l j a b*e α l*e α j*v a*v b
       = ∑ l,∑ α,∑ a,∑ j,∑ b,z6 g x l j a b*e α l*e α j*v a*v b:=sCm
     _=∑ l,∑ a,∑ α,∑ j,∑ b,z6 g x l j a b*e α l*e α j*v a*v b := sCg rfl fun _ _=>sCm
     _=∑ l,∑ a,∑ j,∑ α,∑ b,z6 g x l j a b*e α l*e α j*v a*v b := sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
     _=∑ l,∑ a,∑ j,∑ b,∑ α,z6 g x l j a b*e α l*e α j*v a*v b := sCg rfl fun _ _=>sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
     _=∑ a,∑ l,∑ j,∑ b,∑ α,z6 g x l j a b*e α l*e α j*v a*v b:=sCm
     _=∑ a,∑ l,∑ b,∑ j,∑ α,z6 g x l j a b*e α l*e α j*v a*v b := sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
     _=∑ a,∑ b,∑ l,∑ j,∑ α,z6 g x l j a b*e α l*e α j*v a*v b := sCg rfl fun _ _=>sCm
     _=∑ a,∑ b,(∑ l,∑ j,(∑ α:Fin (n+1),e α l*e α j)*z6 g x l j a b)*v a*v b:=by
         refine sCg rfl fun a _=>sCg rfl fun b _=>?_
         simp_rw[sMl]
         refine sCg rfl fun l _=>sCg rfl fun j _=>sCg rfl fun α _=>by ring
     _=∑ a,∑ b,ricci g x a b*v a*v b:=by
         refine sCg rfl fun a _=>sCg rfl fun b _=>?_
         congr 1;congr 1;simp_rw[kz,z6,mSm]
         trans ∑ j,∑ c,(∑ l,(g x)⁻¹ j l*g x l c)*curvature g x c j a b
         · rw[sCm]
           refine sCg rfl fun j _=>?_
           rw[sCm]
           refine sCg rfl fun c _=>?_
           rw[sMl]
           refine sCg rfl fun l _=>?_
           rw[hginv_symm.apply j l];ring
         · simp only[ricci]
           refine sCg rfl fun j _=>?_
           have h33:∀ c,∑ l,(g x)⁻¹ j l*g x l c=if j=c then 1 else 0:=fun c=>by
             have h:=congrFun (congrFun (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hg.det_pos hx).ne')) j) c;simpa[mAp,oAp] using h
           simp[h33]
 exact⟨hsymm,htr_eq ▸ ql hRic p hx v.ofLp⟩
noncomputable def zx (q:M) (v:Md m):ℝ :=
 let z:=z2 (m:=m) q v
 Real.sqrt (chartMetric m z (cA m z z)).det *
   |(fderiv ℝ (cA m z∘z2 (m:=m) q) v).det|
lemma qk (q:M) (v:Md m) {p:M}
   (hp:z2 (m:=m) q v∈(cA m p).source) :
   zx q v=Real.sqrt (chartMetric m p (cA m p (z2 (m:=m) q v))).det *
     |(fderiv ℝ (cA m p∘z2 (m:=m) q) v).det|:=by
 let z:=z2 (m:=m) q v;let Tr:=(cA m z).symm.trans (cA m p);have hz:z∈(cA m z).source:=mCS _ _
 have hx_src:cA m z z∈Tr.source:=⟨mCT _ _,by
   simpa[oSs,(cA m z).left_inv hz] using hp⟩
 have h10:ContDiffOn ℝ ∞ Tr Tr.source:=by
   rw[← cMD]
   exact (cMC (n:=∞) (x:=p)).comp ((cMS (n:=∞) (x:=z)).mono fun _ h=>h.1) fun _ h=>h.2
 have h25:DifferentiableAt ℝ Tr (cA m z z) :=
   (h10.differentiableOn (by simp) _ hx_src).differentiableAt (Tr.open_source.mem_nhds hx_src)
 obtain⟨Lz,hevz,hdz⟩:=zh q v hz;obtain⟨Lp,hevp,hdp⟩:=zh q v hp
 have hev_comp:cA m p∘z2 (m:=m) q =ᶠ[𝓝 v] Tr∘(cA m z∘z2 (m:=m) q):=by
   filter_upwards[hevz] with u hu
   simp[Tr,oTa,(cA m z).left_inv hu]
 have hfd_eq:fderiv ℝ (cA m p∘z2 (m:=m) q) v =
     (fderiv ℝ Tr (cA m z z)).comp (fderiv ℝ (cA m z∘z2 (m:=m) q) v):=by
   rw[hev_comp.fderiv_eq,fderiv_comp v h25 hdz.hasFDerivAt.differentiableAt];rfl
 let h20:=(EuclideanSpace.basisFun (Fin m) ℝ).toBasis
 have hJ_det:(fderiv ℝ Tr (cA m z z)).det=(z3 Tr (cA m z z)).det:=by
   change LinearMap.det (fderiv ℝ Tr (cA m z z)).toLinearMap=_
   rw[← LinearMap.det_toMatrix h20];congr 1;ext c a;simp only[LinearMap.toMatrix_apply,h20,OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,z3];let pc:Md m →L[ℝ] ℝ:=pJ c;have h1:(fderiv ℝ Tr (cA m z z) (eS a 1)) c =
       fderiv ℝ (fun y=>(Tr y) c) (cA m z z) (eS a 1):=by
     change (pc.comp (fderiv ℝ Tr (cA m z z))) _=fderiv ℝ (pc∘Tr) _ _
     rw[fderiv_comp _ pc.differentiableAt h25,ContinuousLinearMap.fderiv]
   exact h1
 have h79:chartMetric m z (cA m z z) = (z3 Tr (cA m z z))ᵀ*chartMetric m p (cA m p z) *
       z3 Tr (cA m z z):=by
   ext i j;rw[zS z p hx_src i j]
   have hTx:Tr (cA m z z)=cA m p z:=by simp[Tr,oTa,(cA m z).left_inv hz]
   rw[hTx];simp only[mAp,tAp,sMl];rw[sCm]
   refine sCg rfl fun c _=>sCg rfl fun d _=>by ring
 have h82:(chartMetric m z (cA m z z)).det =
     (chartMetric m p (cA m p z)).det*(z3 Tr (cA m z z)).det ^ 2:=by
   rw[h79,dMl,dMl,dTrM];ring
 have hdet_p_nn:0<=(chartMetric m p (cA m p z)).det := ((zc p).det_pos ((cA m p).map_source hp)).le
 have h83:∀ A B:Md m →L[ℝ] Md m,(A.comp B).det=A.det*B.det := fun A B=>LinearMap.det_comp A.toLinearMap B.toLinearMap
 dsimp only[zx];rw[hfd_eq,h83,abs_mul,hJ_det,h82, rSm hdet_p_nn,Real.sqrt_sq_eq_abs];ring
set_option maxHeartbeats 800000 in
lemma yQ {n:ℕ} (hn:0 < n)
   {M:Type} [MetricSpace M] [CompleteSpace M]
   [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 (n+1)) x)]
   [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)]
   [IRM (𝓡 (n+1)) M]
   (hRic:RicciNonneg (n+1) M) (q:M) {u:Md (n+1)} (hu:‖u‖=1)
   {s T:ℝ} (hs:0 < s) (hsT:s<=T) (hmin:zH (m:=n+1) q u T) :
   0 < zx q (T•u)/\zx q (T•u)<=zx q (s•u)/\zx q (s•u)<=1:=by
 have hT:0 < T:=hs.trans_le hsT;let a6:=z0 q u;let γ:=z1 (m:=n+1) q a6
 have kq:∀ t:ℝ,γ t=z2 (m:=n+1) q (t•u):=fun t=>(zr q u t).symm
 let F:=yt u hu
 let h73:Fin n->Md (n+1):=fun j=>F (eS j.succ (1:ℝ))
 let kj:Fin n->Md (n+1):=fun j=>z0 q (h73 j)
 obtain⟨E,hEp0,h60,hEp_orth,h30⟩:=qe q hu hT
 let Ep:M->ℝ->Fin (n+1)->Md (n+1):=fun p t α =>
   fderiv ℝ ((cA (n+1) (γ t)).symm.trans (cA (n+1) p))
     (cA (n+1) (γ t) (γ t)) (E t α)
 let b1:M->Fin n->ℝ->Md (n+1):=fun p j t =>
   fderiv ℝ (fun v=>cA (n+1) p (z1 (m:=n+1) q v t)) a6 (kj j)
 let h72:M->Fin n->ℝ->Md (n+1):=fun p j t =>
   fderiv ℝ (fun v=>deriv (cA (n+1) p∘z1 (m:=n+1) q v) t) a6 (kj j)
 let h48:M->Fin n->ℝ->Md (n+1):=fun p j t =>
   WithLp.toLp 2 fun c=>h72 p j t c+∑ a,∑ b, christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t b
 let A:ℝ->Matrix (Fin n) (Fin n) ℝ:=fun t i j =>
   ∑ a,∑ b,chartMetric (n+1) (γ t) (cA (n+1) (γ t) (γ t)) a b * E t i.succ a*b1 (γ t) j t b
 let A':ℝ->Matrix (Fin n) (Fin n) ℝ:=fun t i j=>derivWithin (fun τ=>A τ i j) (Icc 0 T) t
 let K:ℝ->Matrix (Fin n) (Fin n) ℝ:=fun t i k =>
   ∑ l,∑ a,∑ j,∑ b,z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j a b * E t i.succ l*E t k.succ j*(deriv (cA (n+1) (γ t)∘γ) t) a * (deriv (cA (n+1) (γ t)∘γ) t) b
 have h69:∀ τ∈Icc 0 T,∀ p:M,γ τ∈(cA (n+1) p).source->∀ i j, A τ i j=∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ τ)) a b *
       Ep p τ i.succ a*b1 p j τ b:=fun τ a4 p hp i j=>by
   let Tr:=(cA (n+1) (γ τ)).symm.trans (cA (n+1) p)
   have hξ_tr:b1 p j τ=fderiv ℝ Tr (cA (n+1) (γ τ) (γ τ)) (b1 (γ τ) j τ):=by
     obtain⟨L₁,hev₁,hd₁⟩:=z8 q a6 hT.le τ a4 (γ τ) (mCS _ _);obtain⟨L₂,hev₂,hd₂⟩:=z8 q a6 hT.le τ a4 p hp
     have hTr_src:cA (n+1) (γ τ) (γ τ)∈Tr.source:=⟨mCT _ _,by
       simpa[oSs,(cA (n+1) (γ τ)).left_inv (mCS _ _)] using hp⟩
     have h10:ContDiffOn ℝ ∞ Tr Tr.source:=by
       rw[← cMD]
       exact (cMC (n:=∞) (x:=p)).comp ((cMS (n:=∞) (x:=γ τ)).mono fun _ h=>h.1) fun _ h=>h.2
     have h25:DifferentiableAt ℝ Tr (cA (n+1) (γ τ) (γ τ)) :=
       (h10.differentiableOn (by simp) _ hTr_src).differentiableAt (Tr.open_source.mem_nhds hTr_src)
     have hev:(fun v=>cA (n+1) p (z1 (m:=n+1) q v τ)) =ᶠ[𝓝 a6]
         Tr∘fun v=>cA (n+1) (γ τ) (z1 (m:=n+1) q v τ):=by
       filter_upwards[hev₁] with v hv
       simp[Tr,oTa,(cA (n+1) (γ τ)).left_inv hv]
     have hd1_fst:DifferentiableAt ℝ (fun v=>cA (n+1) (γ τ) (z1 (m:=n+1) q v τ)) a6 := ((cFs ℝ _ _).hasStrictFDerivAt.comp _ hd₁).hasFDerivAt.differentiableAt
     dsimp only[b1];rw[hev.fderiv_eq,fderiv_comp a6 h25 hd1_fst,cCa]
   rw[hξ_tr];exact (zU (mCS _ _) hp (E τ i.succ) (b1 (γ τ) j τ)).symm
 have h34:∀ t∈Icc 0 T,∀ p:M,γ t∈(cA (n+1) p).source →
     (∀ i j,HasDerivWithinAt (fun τ=>A τ i j)
       (∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a*h48 p j t b)
       (Icc 0 T) t) ∧
     (∀ i j,A' t i j=∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a*h48 p j t b):=by
   intro t ht p hp;have hγ_c:ContinuousAt γ t:=((z4 q a6).1 t (mem_univ _)).continuousAt Filter.univ_mem;obtain⟨ε,hε,kf⟩:=Metric.mem_nhds_iff.mp (hγ_c.preimage_mem_nhds ((cA (n+1) p).open_source.mem_nhds hp));let U:=Icc (max 0 (t-ε/2)) (min T (t+ε/2))
   have kh:U⊆Icc 0 T:=fun τ a4=>⟨(mxL _ _).trans a4.1,a4.2.trans (mnL _ _)⟩
   have b5:∀ τ∈U,γ τ∈(cA (n+1) p).source:=fun τ a4 =>
     kf (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[a4.1,a4.2,mxR (0:ℝ) (t-ε/2),mnR T (t+ε/2)])
   have kw:t∈U:=⟨mXl ht.1 (by linarith),lMn ht.2 (by linarith)⟩
   have hU_nhds:U∈𝓝[Icc 0 T] t:=by
     rw[mNw]
     exact⟨Ioo (t-ε/2) (t+ε/2),oMn (by linarith) (by linarith),fun τ a4 =>
       ⟨mXl a4.2.1 a4.1.1.le,lMn a4.2.2 a4.1.2.le⟩⟩
   have kg:=zk (z4 q a6) b5
   have hd_all:∀ i j,HasDerivWithinAt (fun τ=>A τ i j)
       (∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a*h48 p j t b)
       (Icc 0 T) t:=fun i j=>by
     have hjode:=zL q a6 (kj j) (mxL _ _) (kw.1.trans kw.2) b5
     have hξ_d:HasDerivWithinAt (b1 p j) (h72 p j t) U t:=by
       have h1:=(cFs ℝ (Md (n+1)) (Md (n+1))).hasFDerivAt.comp_hasDerivWithinAt t (hjode t kw)
       have hf1:=(y7 p ((cA (n+1) p).map_source (b5 t kw))
         (deriv (cA (n+1) p∘γ) t) (b1 p j t) (h72 p j t)).1
       exact h1.congr_deriv hf1
     have hmc:=zK p
       (X':=fun _=>zf p (cA (n+1) p (γ t)) (deriv (cA (n+1) p∘γ) t) (Ep p t i.succ))
       (Y':=fun _=>h72 p j t)
       ((cA (n+1) p).map_source (b5 t kw))
       (by simpa[Function.comp_def,z7] using
         (cFs ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t (kg t kw))
       (h30 _ _ kh p b5 t kw i.succ) hξ_d
     have hsimpl:(∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b * ((zf p (cA (n+1) p (γ t)) (deriv (cA (n+1) p∘γ) t) (Ep p t i.succ)) a + ∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) a r s * (deriv (cA (n+1) p∘γ) t) r*Ep p t i.succ s)*b1 p j t b) + ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a * (h72 p j t b+∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) b r s * (deriv (cA (n+1) p∘γ) t) r*b1 p j t s) =
         ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a*h48 p j t b:=by
       simp[zf,h48]
     exact ((hmc.congr_deriv hsimpl).congr (fun τ a4=>h69 τ (kh a4) p (b5 τ a4) i j)
       (h69 t ht p hp i j)).mono_of_mem_nhdsWithin hU_nhds
   exact⟨hd_all,fun i j=>(hd_all i j).derivWithin (uDI hT t ht)⟩
 have hdA':∀ t∈Icc 0 T,∀ i j,HasDerivWithinAt (fun τ=>A' τ i j) (-(K t*A t) i j) (Icc 0 T) t:=by
   intro t ht i j;let p:=γ t;have hp:γ t∈(cA (n+1) p).source:=mCS _ _;have hγ_c:ContinuousAt γ t:=((z4 q a6).1 t (mem_univ _)).continuousAt Filter.univ_mem;obtain⟨ε,hε,kf⟩:=Metric.mem_nhds_iff.mp (hγ_c.preimage_mem_nhds ((cA (n+1) p).open_source.mem_nhds hp));let U:=Icc (max 0 (t-ε/2)) (min T (t+ε/2))
   have kh:U⊆Icc 0 T:=fun τ a4=>⟨(mxL _ _).trans a4.1,a4.2.trans (mnL _ _)⟩
   have b5:∀ τ∈U,γ τ∈(cA (n+1) p).source:=fun τ a4 =>
     kf (by rw[mem_ball,rDe,abs_lt];constructor<;>linarith[a4.1,a4.2,mxR (0:ℝ) (t-ε/2),mnR T (t+ε/2)])
   have kw:t∈U:=⟨mXl ht.1 (by linarith),lMn ht.2 (by linarith)⟩
   have hU_nhds:U∈𝓝[Icc 0 T] t:=by
     rw[mNw]
     exact⟨Ioo (t-ε/2) (t+ε/2),oMn (by linarith) (by linarith),fun τ a4 =>
       ⟨mXl a4.2.1 a4.1.1.le,lMn a4.2.2 a4.1.2.le⟩⟩
   have kg:=zk (z4 q a6) b5;have hjode:=zL q a6 (kj j) (mxL _ _) (kw.1.trans kw.2) b5;have hW_d:=yZ p ((cA (n+1) p).map_source (b5 t kw)) (kg t kw) (hjode t kw);have hmc:=zK p
     (X':=fun _=>zf p (cA (n+1) p (γ t)) (deriv (cA (n+1) p∘γ) t) (Ep p t i.succ))
     (Y':=fun _=>WithLp.toLp 2 fun c =>
       -(∑ a,∑ b,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a b * deriv (cA (n+1) p∘γ) t a*h48 p j t b) +
       ∑ a,∑ b,∑ k,curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a b k * deriv (cA (n+1) p∘γ) t a*b1 p j t b*deriv (cA (n+1) p∘γ) t k)
     ((cA (n+1) p).map_source (b5 t kw))
     (by simpa[Function.comp_def,z7] using
       (cFs ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t (kg t kw))
     (h30 _ _ kh p b5 t kw i.succ) hW_d
   have hcongr_A':∀ τ∈U,A' τ i j = ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ τ)) a b*Ep p τ i.succ a*h48 p j τ b := fun τ a4=>(h34 τ (kh a4) p (b5 τ a4)).2 i j
   have hd_raw:=(hmc.congr hcongr_A' (hcongr_A' t kw)).mono_of_mem_nhdsWithin hU_nhds
   have kd:∀ α,Ep p t α=E t α:=fun α=>by
     dsimp only[Ep,p]
     have hev:((cA (n+1) (γ t)).symm.trans (cA (n+1) (γ t)):Md (n+1)->Md (n+1)) =ᶠ[𝓝 (cA (n+1) (γ t) (γ t))] id:=by
       filter_upwards[(cA (n+1) (γ t)).open_target.mem_nhds (mCT _ _)] with y hy
       simp[oTa,(cA (n+1) (γ t)).right_inv hy]
     rw[hev.fderiv_eq,fderiv_id];rfl
   have hξ_expand:b1 p j t=∑ k:Fin n,A t k j•E t k.succ:=by
     have horth_p:∀ α β,∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b *
         E t α a*E t β b=if α=β then 1 else 0:=fun α β=>by
       have h:=hEp_orth t ht p hp α β
       change ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b * Ep p t α a*Ep p t β b=_ at h
       simpa[kd] using h
     let d:=b1 p j t - ∑ k:Fin n,A t k j•E t k.succ;have hd_orth:∀ α:Fin (n+1),
         ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*d b=0:=by
       intro α
       have hlin:∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*d b = (∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*b1 p j t b) - ∑ k:Fin n,A t k j*(∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b *
             E t α a*E t k.succ b):=by
         dsimp only[d];simp only[pBa,mul_sub,sSb];congr 1
         have hsum_of:∀ b,(∑ k:Fin n,A t k j•E t k.succ) b=∑ k:Fin n,A t k j*(E t k.succ) b:=fun b=>by
           simp
         simp_rw[hsum_of,mSm]
         calc ∑ a,∑ b,∑ k:Fin n,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*(A t k j*E t k.succ b)
             = ∑ a,∑ k:Fin n,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*(A t k j*E t k.succ b) := sCg rfl fun _ _=>sCm
           _=∑ k:Fin n,∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*(A t k j*E t k.succ b) := sCm
           _=∑ k:Fin n,∑ a,∑ b,A t k j*(chartMetric (n+1) p (cA (n+1) p (γ t)) a b*E t α a*E t k.succ b) := sCg rfl fun k _=>sCg rfl fun a _=>sCg rfl fun b _=>by ring
       rw[hlin];simp_rw[horth_p]
       cases α using Fin.cases with
       | zero =>
         simp only[show ∀ k:Fin n,(0:Fin (n+1))≠k.succ from fun k=>(Fin.succ_ne_zero k).symm, ite_false,mul_zero,sCz,sub_zero]
         have hv_eq:E t 0=deriv (cA (n+1) p∘γ) t:=by rw[← kd 0];exact h60 t ht p hp
         rw[hv_eq];have hsym:∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t b = ∑ c,∑ d,chartMetric (n+1) p (cA (n+1) p (γ t)) c d *
               b1 p j t c*(deriv (cA (n+1) p∘γ) t) d:=by
           rw[sCm];refine sCg rfl fun c _=>sCg rfl fun d _=>?_
           rw[(zp p _).apply d c];ring
         rw[hsym]
         have hgl:=q0 q u (h73 j) hT.le t ht p (by rw[← kq t];exact hp)
         have horth_u:inner ℝ (h73 j) u=0:=by dsimp only[h73];rw[← zX u hu,lIm];simp[eAs,EuclideanSpace.single_apply]
         simpa[horth_u,b1,γ,a6,kj] using hgl
       | succ i' =>
         simp only[Fin.succ_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,fMu,ite_true];exact sub_self _
     have hd0:d=0:=by
       let P:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun a α=>E t α a
       let g0:=chartMetric (n+1) p (cA (n+1) p (γ t))
       have hPGP:Pᵀ*g0*P=1:=by
         ext α β;simp only[mAp,tAp,oAp];dsimp only[P]
         have h1:∑ b,(∑ a,E t α a*g0 a b)*E t β b=∑ a,∑ b,g0 a b*E t α a*E t β b:=by
           simp_rw[sMl];rw[sCm]
           refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
         rw[h1,horth_p α β]
       have hP_unit:IsUnit P.det:=by
         have hd:P.det*g0.det*P.det=1:=by
           have h:=congrArg Matrix.det hPGP;simpa[dMl,dTrM,dOn] using h
         exact isUnit_iff_ne_zero.mpr fun h0=>by rw[h0,zero_mul,zero_mul] at hd;exact zero_ne_one hd
       have hgd:(Pᵀ*g0) *ᵥ d.ofLp=0:=by
         ext α;simp only[Matrix.mulVec,dotProduct,mAp,tAp,Pi.zero_apply];dsimp only[P]
         have h1:∑ b,(∑ a,E t α a*g0 a b)*d b=∑ a,∑ b,g0 a b*E t α a*d b:=by
           simp_rw[sMl];rw[sCm]
           refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
         rw[h1];exact hd_orth α
       have h33:=congrArg (fun v=>(g0⁻¹*(Pᵀ)⁻¹) *ᵥ v) hgd
       rw[Matrix.mulVec_zero,Matrix.mulVec_mulVec,mAs,← mAs (Pᵀ)⁻¹,
         Matrix.nonsing_inv_mul Pᵀ (by rwa [dTrM]),Matrix.one_mul,
         Matrix.nonsing_inv_mul g0 (isUnit_iff_ne_zero.mpr ((zc p).det_pos ((cA (n+1) p).map_source hp)).ne'),
         Matrix.one_mulVec] at h33
       exact PiLp.ext fun a=>congrFun h33 a
     exact sub_eq_zero.mp hd0
   refine hd_raw.congr_deriv ?_
   have hEp_i:Ep p t i.succ=E t i.succ:=kd i.succ
   have hsimpl_d:(∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b * ((zf p (cA (n+1) p (γ t)) (deriv (cA (n+1) p∘γ) t) (Ep p t i.succ)) a + ∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) a r s * (deriv (cA (n+1) p∘γ) t) r*Ep p t i.succ s)*h48 p j t b) + ∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b*Ep p t i.succ a * ((-(∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) b r s * deriv (cA (n+1) p∘γ) t r*h48 p j t s) + ∑ r,∑ s,∑ k,curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) b r s k * deriv (cA (n+1) p∘γ) t r*b1 p j t s*deriv (cA (n+1) p∘γ) t k) + ∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) b r s * deriv (cA (n+1) p∘γ) t r*h48 p j t s) = ∑ l,∑ c,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (∑ a,∑ j',∑ b,curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' *
           (deriv (cA (n+1) p∘γ) t) b):=by
     rw[hEp_i]
     have hterm1:∑ a,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) a b * ((zf p (cA (n+1) p (γ t)) (deriv (cA (n+1) p∘γ) t) (E t i.succ)) a + ∑ r,∑ s,christoffel (chartMetric (n+1) p) (cA (n+1) p (γ t)) a r s *
               (deriv (cA (n+1) p∘γ) t) r*E t i.succ s)*h48 p j t b=0:=by
       simp[zf]
     rw[hterm1,zero_add]
     refine sCg rfl fun l _=>sCg rfl fun c _=>?_
     congr 1;ring
   have hcurv_eq:∑ l,∑ c,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (∑ a,∑ j',∑ b,curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b) =
       -(K t*A t) i j:=by
     have h1:∑ l,∑ c,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (∑ a,∑ j',∑ b,curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b) = -(∑ l,∑ a,∑ j',∑ b,z6 (chartMetric (n+1) p) (cA (n+1) p (γ t)) l j' a b * E t i.succ l*b1 p j t j'*(deriv (cA (n+1) p∘γ) t) a *
           (deriv (cA (n+1) p∘γ) t) b):=by
       rw[← sNg]
       refine sCg rfl fun l _=>?_
       simp_rw[z6,mSm,sMl,← sNg]
       calc ∑ c,∑ a,∑ j',∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l *
               (curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b)
           = ∑ a,∑ c,∑ j',∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b):=sCm
         _=∑ a,∑ j',∑ c,∑ b,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b) := sCg rfl fun _ _=>sCm
         _=∑ a,∑ j',∑ b,∑ c,chartMetric (n+1) p (cA (n+1) p (γ t)) l c*E t i.succ l * (curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c a j' b * (deriv (cA (n+1) p∘γ) t) a*b1 p j t j' * (deriv (cA (n+1) p∘γ) t) b) := sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
         _=∑ a,∑ j',∑ b,∑ c,-(chartMetric (n+1) p (cA (n+1) p (γ t)) l c * curvature (chartMetric (n+1) p) (cA (n+1) p (γ t)) c j' a b * E t i.succ l*b1 p j t j'*(deriv (cA (n+1) p∘γ) t) a *
               (deriv (cA (n+1) p∘γ) t) b):=by
             refine sCg rfl fun a _=>sCg rfl fun j' _ =>
               sCg rfl fun b _=>sCg rfl fun c _=>?_
             rw[yG _ _ c a j' b];ring
     rw[h1,hξ_expand];congr 1;rw[mAp];dsimp only[K,p];have hlhs:∑ l,∑ a,∑ j',∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*(∑ k:Fin n,A t k j•E t k.succ) j' * (deriv (cA (n+1) (γ t)∘γ) t) a*(deriv (cA (n+1) (γ t)∘γ) t) b = ∑ l,∑ a,∑ j',∑ b,∑ k:Fin n, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*(A t k j*E t k.succ j') *
           (deriv (cA (n+1) (γ t)∘γ) t) a*(deriv (cA (n+1) (γ t)∘γ) t) b:=by
       refine sCg rfl fun l _=>sCg rfl fun a _=>sCg rfl fun j' _ =>
         sCg rfl fun b _=>?_
       have hsum_of:(∑ k:Fin n,A t k j•E t k.succ) j'=∑ k:Fin n,A t k j*E t k.succ j':=by simp
       rw[hsum_of];simp only[mSm,sMl]
     have hrhs:∑ k:Fin n, (∑ l,∑ a,∑ j',∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*E t k.succ j'*(deriv (cA (n+1) (γ t)∘γ) t) a * (deriv (cA (n+1) (γ t)∘γ) t) b)*A t k j = ∑ k:Fin n,∑ l,∑ a,∑ j',∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*E t k.succ j'*(deriv (cA (n+1) (γ t)∘γ) t) a *
           (deriv (cA (n+1) (γ t)∘γ) t) b*A t k j:=by
       refine sCg rfl fun k _=>?_
       simp only[sMl]
     rw[hlhs,hrhs]
     trans ∑ l,∑ a,∑ j',∑ k:Fin n,∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*(A t k j*E t k.succ j') * (deriv (cA (n+1) (γ t)∘γ) t) a*(deriv (cA (n+1) (γ t)∘γ) t) b
     · refine sCg rfl fun _ _=>sCg rfl fun _ _ =>
         sCg rfl fun _ _=>sCm
     trans ∑ l,∑ a,∑ k:Fin n,∑ j',∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*(A t k j*E t k.succ j') * (deriv (cA (n+1) (γ t)∘γ) t) a*(deriv (cA (n+1) (γ t)∘γ) t) b
     · refine sCg rfl fun _ _=>sCg rfl fun _ _=>sCm
     trans ∑ l,∑ k:Fin n,∑ a,∑ j',∑ b, z6 (chartMetric (n+1) (γ t)) (cA (n+1) (γ t) (γ t)) l j' a b * E t i.succ l*(A t k j*E t k.succ j') * (deriv (cA (n+1) (γ t)∘γ) t) a*(deriv (cA (n+1) (γ t)∘γ) t) b
     · refine sCg rfl fun _ _=>sCm
     rw[sCm]
     refine sCg rfl fun k _=>sCg rfl fun l _=>sCg rfl fun a _ =>
       sCg rfl fun j' _=>sCg rfl fun b _=>by ring
   exact hsimpl_d.trans hcurv_eq
 have hA0:A 0=0:=by
   ext i j;have h54:γ 0=q:=za q a6;rw[h69 0 ⟨lRf,hT.le⟩ q (h54 ▸ mCS _ _) i j]
   have hξ0:b1 q j 0=0:=by
     have hb:(fun v:Md (n+1)=>cA (n+1) q (z1 (m:=n+1) q v 0)) = fun _=>cA (n+1) q q:=by funext v;simp[za]
     dsimp only[b1];rw[hb,(hasFDerivAt_const _ _).fderiv];simp
   simp[hξ0]
 have hA'0:A' 0=1:=by
   ext i j;have h54:γ 0=q:=za q a6;rw[(h34 0 ⟨lRf,hT.le⟩ q (h54 ▸ mCS _ _)).2 i j]
   have hξ0:b1 q j 0=0:=by
     have hb:(fun v:Md (n+1)=>cA (n+1) q (z1 (m:=n+1) q v 0)) = fun _=>cA (n+1) q q:=by funext v;simp[za]
     dsimp only[b1];rw[hb,(hasFDerivAt_const _ _).fderiv];simp
   have hη0:h72 q j 0=kj j:=by
     have hb:(fun v:Md (n+1)=>deriv (cA (n+1) q∘z1 (m:=n+1) q v) 0)=id:=by funext v;exact (zd q v).deriv
     dsimp only[h72];rw[hb,fderiv_id];rfl
   have hW0:h48 q j 0=kj j:=by ext c;simp[h48,hξ0,hη0]
   have hEp0_i:Ep q 0 i.succ=z0 q (F (eS i.succ (1:ℝ))):=hEp0 i.succ;rw[hW0,hEp0_i,h54];dsimp only[kj,h73];rw[y2 q,lIm];simp[eAs,EuclideanSpace.single_apply,oAp,eq_comm]
 have hK_props:∀ t∈Icc 0 T,(K t).IsSymm/\0<=(K t).trace:=fun t ht=>by
   have kd:∀ α,Ep (γ t) t α=E t α:=fun α=>by
     dsimp only[Ep]
     have hev:((cA (n+1) (γ t)).symm.trans (cA (n+1) (γ t)):Md (n+1)->Md (n+1)) =ᶠ[𝓝 (cA (n+1) (γ t) (γ t))] id:=by
       filter_upwards[(cA (n+1) (γ t)).open_target.mem_nhds (mCT _ _)] with y hy
       simp[oTa,(cA (n+1) (γ t)).right_inv hy]
     rw[hev.fderiv_eq,fderiv_id];rfl
   have hv0:E t 0=deriv (cA (n+1) (γ t)∘γ) t:=by rw[← kd 0];exact h60 t ht (γ t) (mCS _ _)
   have horth:∀ α β,∑ a,∑ b,chartMetric (n+1) (γ t) (cA (n+1) (γ t) (γ t)) a b *
       E t α a*E t β b=if α=β then 1 else 0:=fun α β=>by
     have h:=hEp_orth t ht (γ t) (mCS _ _) α β
     change ∑ a,∑ b,chartMetric (n+1) (γ t) (cA (n+1) (γ t) (γ t)) a b * Ep (γ t) t α a*Ep (γ t) t β b=_ at h
     simpa[kd] using h
   simpa[K,hv0] using q9 hRic (γ t) (mCT _ _) horth
 have h58:∀ τ∈Ioc 0 T,zx q (τ•u)=|(A τ).det| / τ ^ n/\(A τ).det≠0:=by
   intro τ a4
   have hτ_min:zH (m:=n+1) q u τ:=by
     obtain⟨_,k,hk⟩:=hmin
     refine⟨a4.1,k,yb hu (add_nonneg a4.1.le (by positivity)) (by linarith[a4.2]) hk⟩
   have hinj:=qr q hu a4.1 hτ_min;let z:=z2 (m:=n+1) q (τ•u);have h13:z=γ τ:=(kq τ).symm;let D:=fderiv ℝ (cA (n+1) z∘z2 (m:=n+1) q) (τ•u);let G:=chartMetric (n+1) z (cA (n+1) z z)
   have kd:∀ α,Ep z τ α=E τ α:=fun α=>by
     dsimp only[Ep];rw[← h13]
     have hev:((cA (n+1) z).symm.trans (cA (n+1) z):Md (n+1)->Md (n+1)) =ᶠ[𝓝 (cA (n+1) z z)] id:=by
       filter_upwards[(cA (n+1) z).open_target.mem_nhds (mCT _ _)] with y hy
       simp[oTa,(cA (n+1) z).right_inv hy]
     rw[hev.fderiv_eq,fderiv_id];rfl
   have horth_z:∀ α β,∑ a,∑ b,G a b*E τ α a*E τ β b=if α=β then 1 else 0:=fun α β=>by
     have h:=hEp_orth τ ⟨a4.1.le,a4.2⟩ z (h13 ▸ mCS _ _) α β
     change ∑ a,∑ b,chartMetric (n+1) z (cA (n+1) z (γ τ)) a b * Ep z τ α a*Ep z τ β b=_ at h
     rw[← h13] at h;simpa[G,kd] using h
   let P:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun a α=>E τ α a
   let B:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun a α=>(D (F (eS α (1:ℝ)))) a
   have hPGP:Pᵀ*G*P=1:=by
     ext α β;simp only[mAp,tAp,oAp];dsimp only[P]
     have h1:∑ b,(∑ a,E τ α a*G a b)*E τ β b=∑ a,∑ b,G a b*E τ α a*E τ β b:=by
       simp_rw[sMl];rw[sCm]
       refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
     rw[h1,horth_z α β]
   have hPG_sqrt:|P.det| * G.det=Real.sqrt G.det:=by
     have hd:P.det ^ 2*G.det=1:=by
       have h:=congrArg Matrix.det hPGP;simp only[dMl,dTrM,dOn] at h;linarith
     have hG_nn:0<=G.det:=((zc z).det_pos (mCT _ _)).le
     have hsq:(|P.det| * G.det) ^ 2=G.det:=by rw[mul_pow,sq_abs];nlinarith
     exact (sq_eq_sq₀ (mNn (abs_nonneg _) hG_nn) (rSn _)).mp (hsq.trans (rSq2 hG_nn).symm)
   have hB_det:|B.det|=|D.det|:=by
     let h20:=(EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
     have hB_eq:B=LinearMap.toMatrix h20 h20 (D.comp F.toContinuousLinearMap).toLinearMap:=by ext a α;simp[B,h20,LinearMap.toMatrix_apply]
     have hF_det:|F.toContinuousLinearMap.det|=1:=by
       let MF:=LinearMap.toMatrix h20 h20 F.toLinearMap
       have hMF_orth:MFᵀ*MF=1:=by
         ext α β;simp only[mAp,tAp,MF,LinearMap.toMatrix_apply,h20, OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,oAp];have h1:∑ a:Fin (n+1),(F (eS α 1)) a*(F (eS β 1)) a =
             inner ℝ (F (eS α 1)) (F (eS β 1)):=by
           rw[PiLp.inner_apply];refine sCg rfl fun a _=>by simp[RCLike.inner_apply,mul_comm]
         change ∑ a:Fin (n+1),(F (eS α 1)) a*(F (eS β 1)) a=_
         rw[h1,lIm];simp[eAs,EuclideanSpace.single_apply,eq_comm]
       have hsq:MF.det ^ 2=1:=by
         have h:=congrArg Matrix.det hMF_orth;simp only[dMl,dTrM,dOn] at h;linarith
       have hFd:F.toContinuousLinearMap.det=MF.det:=(LinearMap.det_toMatrix h20 F.toLinearMap).symm;rw[hFd];rcases sq_eq_one_iff.mp hsq with h | h<;>simp[h]
     rw[hB_eq,LinearMap.det_toMatrix];have h83:(D.comp F.toContinuousLinearMap).det=D.det*F.toContinuousLinearMap.det := LinearMap.det_comp D.toLinearMap F.toContinuousLinearMap.toLinearMap
     change |(D.comp F.toContinuousLinearMap).det|=|D.det|
     rw[h83,abs_mul,hF_det,mul_one]
   have hD_col0:D (F (eS 0 (1:ℝ)))=E τ 0:=by
     rw[zX]
     have hv_eq:E τ 0=deriv (cA (n+1) z∘γ) τ:=by rw[← kd 0];exact h60 τ ⟨a4.1.le,a4.2⟩ z (h13 ▸ mCS _ _)
     rw[hv_eq];obtain⟨h86,_,ky⟩:=zh q (τ•u) (mCS _ _)
     have hb:cA (n+1) z∘γ=fun r=>(cA (n+1) z∘z2 (m:=n+1) q) (r•u):=by funext r;simp[Function.comp_apply,kq]
     have hline:HasDerivAt (fun r:ℝ=>r•u) u τ:=by simpa using (hasDerivAt_id τ).smul_const u
     have kz:HasDerivAt (fun r=>(cA (n+1) z∘z2 (m:=n+1) q) (r•u)) (h86 u) τ:=by simpa[Function.comp_def] using ky.hasFDerivAt.comp_hasDerivAt τ hline
     rw[hb,kz.deriv];dsimp only[D];rw[ky.hasFDerivAt.fderiv]
   have hD_col_succ:∀ j:Fin n,τ•D (F (eS j.succ (1:ℝ)))=b1 z j τ:=by
     intro j;obtain⟨h86,_,ky⟩:=zh q (τ•u) (mCS _ _);obtain⟨h11,_,h29⟩:=z8 q a6 hT.le τ ⟨a4.1.le,a4.2⟩ z (h13 ▸ mCS _ _)
     have hb:(fun v:Md (n+1)=>(cA (n+1) z∘z2 (m:=n+1) q) (τ•v)) =
         fun v=>cA (n+1) z (z1 (m:=n+1) q (z0 q v) τ):=by
       funext v;simp[Function.comp_apply,zr]
     have h35:HasFDerivAt (fun v:Md (n+1)=>(cA (n+1) z∘z2 (m:=n+1) q) (τ•v))
         (h86.comp (τ•cId ℝ (Md (n+1)))) u:=by
       simpa[Function.comp_def] using ky.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul τ)
     have h36:HasFDerivAt (fun v=>cA (n+1) z (z1 (m:=n+1) q v τ))
         ((cFs ℝ _ _).comp h11) a6 :=
       ((cFs ℝ _ _).hasStrictFDerivAt.comp _ h29).hasFDerivAt
     have h97:HasFDerivAt (fun v=>cA (n+1) z (z1 (m:=n+1) q (z0 q v) τ))
         (((cFs ℝ _ _).comp h11).comp (z0 q).toContinuousLinearMap) u:=by
       simpa[Function.comp_def] using h36.comp u (z0 q).toContinuousLinearMap.hasFDerivAt
     rw[hb] at h35
     have happ:=congrArg (fun L=>L (h73 j)) (h35.unique h97)
     dsimp only[D,b1,h73,kj];rw[ky.hasFDerivAt.fderiv,h36.fderiv];simpa[map_smul] using happ
   have hPGB_det:(Pᵀ*G*B).det=(A τ).det/τ ^ n:=by
     have hrow0:∀ β:Fin (n+1),(Pᵀ*G*B) 0 β=if β=0 then 1 else 0:=by
       intro β;simp only[mAp,tAp];dsimp only[P,B];have h1:∑ b,(∑ a,E τ 0 a*G a b)*(D (F (eS β 1))) b =
           ∑ a,∑ b,G a b*E τ 0 a*(D (F (eS β 1))) b:=by
         simp_rw[sMl];rw[sCm]
         refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
       rw[h1]
       cases β using Fin.cases with
       | zero=>rw[hD_col0];simpa using horth_z 0 0
       | succ j =>
         simp only[Fin.succ_ne_zero,ite_false];have hgl:=zY q (τ•u) (F (eS j.succ 1)) (mCS _ _)
         have horth_u:inner ℝ (F (eS j.succ 1)) (τ•u)=0:=by rw[inner_smul_right,← zX u hu,lIm];simp[eAs,EuclideanSpace.single_apply]
         rw[horth_u] at hgl
         have hD_τu:D (τ•u)=τ•E τ 0:=by rw[map_smul,← zX u hu,hD_col0]
         have hsym:∑ a,∑ b,G a b*E τ 0 a*(D (F (eS j.succ 1))) b =
             τ⁻¹*∑ c,∑ d,G c d*(D (F (eS j.succ 1))) c*(D (τ•u)) d:=by
           rw[hD_τu,mSm,sCm]
           refine sCg rfl fun c _=>?_
           rw[mSm];refine sCg rfl fun d _=>?_
           simp only[pSa,sEm];dsimp only[G];rw[(zp z _).apply c d];field_simp [a4.1.ne']
         rw[hsym,hgl,mul_zero]
     have kf:(Pᵀ*G*B).submatrix Fin.succ Fin.succ=τ⁻¹•A τ:=by
       ext i j;simp only[Matrix.submatrix_apply,Matrix.smul_apply,sEm,mAp,tAp];dsimp only[P,B];have h1:∑ b,(∑ a,E τ i.succ a*G a b)*(D (F (eS j.succ 1))) b =
           τ⁻¹*∑ a,∑ b,G a b*E τ i.succ a*(τ•D (F (eS j.succ 1))) b:=by
         rw[mSm];simp_rw[sMl];rw[sCm]
         refine sCg rfl fun a _=>?_
         rw[mSm];refine sCg rfl fun b _=>?_
         simp only[pSa,sEm];field_simp [a4.1.ne']
       rw[h1,hD_col_succ j];congr 1;have hAc:=(h69 τ ⟨a4.1.le,a4.2⟩ z (h13 ▸ mCS _ _) i j).symm;rw[kd i.succ] at hAc;simpa[G,h13] using hAc
     rw[Matrix.det_succ_row_zero,Fin.sum_univ_succ];simp only[hrow0,ite_true,Fin.succ_ne_zero,ite_false,zero_mul,mul_zero,sCz,add_zero, pow_zero,one_mul,Fin.succAbove_zero,Matrix.submatrix_submatrix];have hsub':(Pᵀ*G*B).submatrix Fin.succ Fin.succ=τ⁻¹•A τ:=kf;rw[show (Pᵀ*G*B).submatrix Fin.succ Fin.succ=τ⁻¹•A τ from hsub',Matrix.det_smul,Fintype.card_fin, inv_pow,inv_mul_eq_div];simp
   have hjac:zx q (τ•u)=|(A τ).det| / τ ^ n:=by
     have h1:|(Pᵀ*G*B).det|=zx q (τ•u):=by dsimp only[zx];rw[dMl,dMl,dTrM,abs_mul,abs_mul,hB_det, aOn ((zc z).det_pos (mCT _ _)).le,hPG_sqrt]
     rw[← h1,hPGB_det,abs_div,aOp (pPs a4.1 n)]
   have kx:(A τ).det≠0:=by
     intro h0
     have hjac0:zx q (τ•u)=0:=by rw[hjac,h0,abs_zero,zero_div]
     have hG_pos:0 < Real.sqrt G.det:=Real.sqrt_pos.mpr ((zc z).det_pos (mCT _ _));have hD0:D.det=0:=abs_eq_zero.mp ((mul_eq_zero.mp hjac0).resolve_left hG_pos.ne')
     have h45:¬ Function.Injective D:=by
       intro hi;have hbi:Function.Bijective D.toLinearMap:=⟨hi,LinearMap.injective_iff_surjective.mp hi⟩;let e:=LinearEquiv.ofBijective D.toLinearMap hbi
       have h1:(e.symm.toLinearMap.comp D.toLinearMap).det=1:=by
         have kz:e.symm.toLinearMap.comp D.toLinearMap=LinearMap.id := LinearMap.ext fun x=>e.left_inv x
         rw[kz,LinearMap.det_id]
       rw[LinearMap.det_comp,show LinearMap.det D.toLinearMap=0 from hD0,mul_zero] at h1;exact zero_ne_one h1
     exact h45 hinj
   exact⟨hjac,kx⟩
 obtain⟨b9,hanti,hle1⟩:=qm hn hT hA0 hA'0
   (fun t ht i j=>((h34 t ht (γ t) (mCS _ _)).1 i j).congr_deriv
     ((h34 t ht (γ t) (mCS _ _)).2 i j).symm)
   hdA' (fun t ht=>(hK_props t ht).1) (fun t ht=>(hK_props t ht).2)
   (fun t ht=>(h58 t ht).2)
 have hjac_T:zx q (T•u)=(A T).det/T ^ n:=by rw[(h58 T ⟨hT,lRf⟩).1,aOp (b9 T ⟨hT,lRf⟩)]
 have hjac_s:zx q (s•u)=(A s).det/s ^ n:=by rw[(h58 s ⟨hs,hsT⟩).1,aOp (b9 s ⟨hs,hsT⟩)]
 rw[hjac_T,hjac_s];exact⟨dPs (b9 T ⟨hT,lRf⟩) (pPs hT n),hanti s ⟨hs,hsT⟩ T ⟨hT,lRf⟩ hsT,hle1 s ⟨hs,hsT⟩⟩
end ParallelFrameAndBishopGromov
section RiemannianVolumeAndMain
open MeasureTheory
lemma yn {n:ℕ} (f:Md (n+1)->ℝ≥0∞) (hf:Measurable f) : ∫⁻ v,f v ∂(volume:Measure (Md (n+1))) = ∫⁻ u:Metric.sphere (0:Md (n+1)) 1, (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t ^ n)*f (t•u.1) ∂volume) ∂volume.toSphere:=by
 have hdim:Module.finrank ℝ (Md (n+1))-1=n:=by rw[finrank_euclideanSpace_fin];simp
 have h1:∫⁻ v,f v ∂(volume:Measure (Md (n+1))) =
     ∫⁻ v:({(0:Md (n+1))}ᶜ : Set (Md (n+1))),f v.1 ∂(volume.comap Subtype.val):=by
   rw[lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
 have h2:=(Measure.measurePreserving_homeomorphUnitSphereProd (E:=Md (n+1)) (μ:=volume)).lintegral_comp_emb
   (Homeomorph.measurableEmbedding _) (fun p=>f (p.2.1•p.1.1))
 have h2':∫⁻ v:({(0:Md (n+1))}ᶜ : Set (Md (n+1))),f v.1 ∂(volume.comap Subtype.val) = ∫⁻ p:Metric.sphere (0:Md (n+1)) 1 × Ioi (0:ℝ),f (p.2.1•p.1.1)
       ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Md (n+1))-1))):=by
   rw[← h2]
   refine lintegral_congr fun v=>?_
   simp only[homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe];have hv:‖v.1‖≠0:=norm_ne_zero_iff.mpr v.2;rw[smul_smul,mul_inv_cancel₀ hv,one_smul]
 rw[h1,h2',hdim]
 have hf_prod:Measurable (fun p:Metric.sphere (0:Md (n+1)) 1 × Ioi (0:ℝ)=>f (p.2.1•p.1.1)) := hf.comp ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)).measurable
 rw[lintegral_prod _ hf_prod.aemeasurable]
 refine lintegral_congr fun u=>?_
 rw[Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul_non_measurable _
   (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1 ^ n))
   (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const n))
   (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
 exact lintegral_subtype_comap mIi (fun t=>ENNReal.ofReal (t ^ n)*f (t•u.1))
lemma yi {m:ℕ} {M:Type} [MetricSpace M] [CompleteSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)] [IRM (𝓡 m) M] (q:M):Continuous (zx (m:=m) q):=by
 rw[continuous_iff_continuousAt];intro a6;let p:=z2 (m:=m) q a6;have hp:z2 (m:=m) q a6∈(cA m p).source:=mCS _ _;have h28:∀ᶠ v in 𝓝 a6,z2 (m:=m) q v∈(cA m p).source := (zj q).continuousAt.preimage_mem_nhds ((cA m p).open_source.mem_nhds hp)
 have hev_eq:zx (m:=m) q =ᶠ[𝓝 a6] fun v =>
     Real.sqrt (chartMetric m p (cA m p (z2 (m:=m) q v))).det *
       |(fderiv ℝ (cA m p∘z2 (m:=m) q) v).det| :=
   h28.mono fun v hv=>qk q v hv
 refine ContinuousAt.congr ?_ hev_eq.symm
 have h1:ContinuousAt (fun v=>Real.sqrt (chartMetric m p (cA m p (z2 (m:=m) q v))).det) a6:=by
   have hch:ContinuousAt (fun v=>cA m p (z2 (m:=m) q v)) a6 := ((cA m p).continuousAt hp).comp (zj q).continuousAt
   have hdet:ContinuousOn (fun x=>(chartMetric m p x).det) (cA m p).target:=by
     have hb:(fun x=>(chartMetric m p x).det) = fun x=>∑ σ:Equiv.Perm (Fin m),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin m,chartMetric m p x (σ i) i := funext fun x=>Matrix.det_apply' _
     rw[hb]
     exact cFS _ fun σ _ =>
       continuousOn_const.mul (cFP _ fun i _=>(zi p (σ i) i).continuousOn)
   have hdet_at:ContinuousAt (fun x=>(chartMetric m p x).det) (cA m p (z2 (m:=m) q a6)) := hdet.continuousAt ((cA m p).open_target.mem_nhds ((cA m p).map_source hp))
   exact (ContinuousAt.comp (f:=fun v=>cA m p (z2 (m:=m) q v)) hdet_at hch).sqrt
 have h2:ContinuousAt (fun v=>|(fderiv ℝ (cA m p∘z2 (m:=m) q) v).det|) a6:=by
   let h20:=(EuclideanSpace.basisFun (Fin m) ℝ).toBasis
   have km:Continuous (fun L:Md m →L[ℝ] Md m=>L.det):=by
     have hb:(fun L:Md m →L[ℝ] Md m=>L.det) = fun L=>∑ σ:Equiv.Perm (Fin m),(Equiv.Perm.sign σ:ℝ) *
           ∏ i:Fin m,(L (eS i 1)) (σ i):=by
       funext L
       change LinearMap.det L.toLinearMap=_
       rw[← LinearMap.det_toMatrix h20,Matrix.det_apply']
       refine sCg rfl fun σ _=>congrArg _ (pCg rfl fun i _=>?_)
       simp[h20,LinearMap.toMatrix_apply]
     rw[hb]
     exact continuous_finset_sum _ fun σ _ =>
       continuous_const.mul (continuous_finset_prod _ fun i _ =>
         ((pJ (σ i):Md m →L[ℝ] ℝ).continuous).comp
           (ContinuousLinearMap.apply ℝ (Md m) (eS i 1)).continuous)
   exact (km.continuousAt.comp (ym q a6 hp)).abs
 exact h1.mul h2
lemma qu {m:ℕ} {M:Type} [TopologicalSpace M] [SecondCountableTopology M] [Nonempty M] [CSp (Md m) M] : ∃ c:ℕ->M,⋃ k:ℕ,(cA m (c k)).source=univ:=by
 obtain⟨T,hT_cnt,hT_un⟩:=TopologicalSpace.isOpen_iUnion_countable
   (fun p:M=>(cA m p).source) (fun p=>(cA m p).open_source)
 have hall:⋃ p:M,(cA m p).source=univ := eq_univ_iff_forall.mpr fun x=>mem_iUnion.mpr ⟨x,mCS _ _⟩
 rw[hall] at hT_un
 have hT_ne:T.Nonempty:=by
   obtain⟨x₀⟩:=‹Nonempty M›
   have hx₀:x₀∈⋃ p∈T,(cA m p).source:=by rw[hT_un];trivial
   rcases mem_iUnion₂.mp hx₀ with ⟨p,hpT,_⟩
   exact⟨p,hpT⟩
 obtain⟨c,hc⟩:=hT_cnt.exists_eq_range hT_ne;refine⟨c,?_⟩
 rw[← hT_un,hc];ext x;simp
def zR {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] (c:ℕ->M) (k:ℕ):Set M := (cA m (c k)).source \ ⋃ j < k,(cA m (c j)).source
lemma y4 {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] (c:ℕ->M) (k:ℕ):zR (m:=m) c k⊆(cA m (c k)).source := diff_subset
lemma yw {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] (c:ℕ->M):Pairwise (Function.onFun Disjoint (zR (m:=m) c)):=by
 intro j k hjk;rw[Function.onFun,Set.disjoint_left];intro x hxj hxk
 rcases lt_or_gt_of_ne hjk with hlt | hgt
 · exact hxk.2 (mem_biUnion hlt hxj.1)
 · exact hxj.2 (mem_biUnion hgt hxk.1)
lemma qi {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M]
   {c:ℕ->M} (hc:⋃ k:ℕ,(cA m (c k)).source=univ) :
   ⋃ k:ℕ,zR (m:=m) c k=univ:=by
 classical
 refine eq_univ_iff_forall.mpr fun x=>?_
 have hex:∃ k:ℕ,x∈(cA m (c k)).source:=by
   have:x∈⋃ k:ℕ,(cA m (c k)).source:=by rw[hc];trivial
   exact mem_iUnion.mp this
 let k:=Nat.find hex;refine mem_iUnion.mpr ⟨k,Nat.find_spec hex,?_⟩
 simp only[mem_iUnion,not_exists];intro j hjk;exact Nat.find_min hex hjk
lemma yz {m:ℕ} {M:Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CSp (Md m) M] (c:ℕ->M) (k:ℕ) : MeasurableSet (zR (m:=m) c k) := ((cA m (c k)).open_source.measurableSet).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _=>(cA m (c j)).open_source.measurableSet)
noncomputable def zw {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] (c:ℕ->M) (S:Set M):ℝ≥0∞ := ∑' k:ℕ,∫⁻ x in (cA m (c k)) '' (S∩zR (m:=m) c k), ENNReal.ofReal (Real.sqrt (chartMetric m (c k) x).det) ∂volume
lemma yR {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] (c:ℕ->M) {S₁ S₂:Set M} (h:S₁⊆S₂) : zw (m:=m) c S₁<=zw (m:=m) c S₂ := ENNReal.tsum_le_tsum fun k => lintegral_mono_set (Set.image_mono (Set.inter_subset_inter_left _ h))
lemma yF {m:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md m) M] [IMn (𝓡 m) ∞ M] [RBn (fun x:M=>TSp (𝓡 m) x)] (c:ℕ->M) (S₁ S₂:Set M) : zw (m:=m) c (S₁∪S₂)<=zw (m:=m) c S₁+zw (m:=m) c S₂:=by
 rw[zw,zw,zw,← ENNReal.tsum_add]
 refine ENNReal.tsum_le_tsum fun k=>?_
 rw[Set.union_inter_distrib_right,Set.image_union];exact lintegral_union_le _ _ _
lemma qx {m:ℕ} {M:Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
   [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 m) x)]
   [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
   {c:ℕ->M} (hc:⋃ k:ℕ,(cA m (c k)).source=univ)
   (p:M) {S:Set M} (hS:MeasurableSet S) (hS_sub:S⊆(cA m p).source) :
   zw (m:=m) c S =
     ∫⁻ x in (cA m p) '' S,ENNReal.ofReal (Real.sqrt (chartMetric m p x).det) ∂volume:=by
 let U:ℕ->Set (Md m):=fun k=>(cA m p) '' (S∩zR (m:=m) c k)
 have hU_meas:∀ k,MeasurableSet (U k):=fun k=>by
   have hpre:U k=Subtype.val '' ((fun x:(cA m p).target=>(cA m p).symm x.1) ⁻¹'
       (S∩zR (m:=m) c k)):=by
     ext x;constructor
     · rintro ⟨y,hy,rfl⟩
       exact⟨⟨cA m p y,(cA m p).map_source (hS_sub hy.1)⟩,
         by simpa[(cA m p).left_inv (hS_sub hy.1)] using hy,rfl⟩
     · rintro ⟨⟨x,hx⟩,hy,rfl⟩
       exact⟨(cA m p).symm x,hy,(cA m p).right_inv hx⟩
   rw[hpre]
   have hsub_m:Measurable (fun x:(cA m p).target=>(cA m p).symm x.1) := (continuousOn_iff_continuous_restrict.mp (cA m p).continuousOn_symm).measurable
   exact (MeasurableEmbedding.subtype_coe (cA m p).open_target.measurableSet).measurableSet_image.mpr
     (hsub_m (hS.inter (yz c k)))
 have hU_disj:Pairwise (Function.onFun Disjoint U):=fun j k hjk=>by
   rw[Function.onFun,Set.disjoint_left]
   rintro x ⟨y₁,hy₁,rfl⟩ ⟨y₂,hy₂,hyeq⟩
   have hy12:y₁=y₂:=(cA m p).injOn (hS_sub hy₁.1) (hS_sub hy₂.1) hyeq.symm;subst hy12;exact Set.disjoint_left.mp (yw c hjk) hy₁.2 hy₂.2
 have hU_un:⋃ k:ℕ,U k=(cA m p) '' S:=by rw[← Set.image_iUnion,← Set.inter_iUnion,qi hc,Set.inter_univ]
 rw[← hU_un,lintegral_iUnion hU_meas hU_disj]
 refine tsum_congr fun k=>?_
 let Tr:=(cA m p).symm.trans (cA m (c k))
 have h85:U k⊆Tr.source:=by
   rintro x ⟨y,hy,rfl⟩
   exact⟨(cA m p).map_source (hS_sub hy.1),by
     simpa[oSs,(cA m p).left_inv (hS_sub hy.1)] using (y4 c k hy.2)⟩
 have himg:Tr '' U k=(cA m (c k)) '' (S∩zR (m:=m) c k):=by
   ext z;constructor
   · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
     exact⟨y,hy,by simp[Tr,(cA m p).left_inv (hS_sub hy.1)]⟩
   · rintro ⟨y,hy,rfl⟩
     exact⟨cA m p y,⟨y,hy,rfl⟩,by simp[Tr,(cA m p).left_inv (hS_sub hy.1)]⟩
 have h10:ContDiffOn ℝ ∞ Tr Tr.source:=by
   rw[← cMD];exact (cMC (n:=∞) (x:=c k)).comp
     ((cMS (n:=∞) (x:=p)).mono fun _ h=>h.1) fun _ h=>h.2
 rw[← himg,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hU_meas k)
   (fun x hx=>((h10.differentiableOn (by simp) x (h85 hx)).differentiableAt
     (Tr.open_source.mem_nhds (h85 hx))).hasFDerivAt.hasFDerivWithinAt)
   (Tr.injOn.mono h85)]
 refine setLIntegral_congr_fun (hU_meas k) fun x hx=>?_
 have h25:DifferentiableAt ℝ Tr x :=
   (h10.differentiableOn (by simp) x (h85 hx)).differentiableAt (Tr.open_source.mem_nhds (h85 hx))
 let h20:=(EuclideanSpace.basisFun (Fin m) ℝ).toBasis
 have hJ_det:(fderiv ℝ Tr x).det=(z3 Tr x).det:=by
   change LinearMap.det (fderiv ℝ Tr x).toLinearMap=_
   rw[← LinearMap.det_toMatrix h20];congr 1;ext a b;simp only[LinearMap.toMatrix_apply,h20,OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,z3];let pa:Md m →L[ℝ] ℝ:=pJ a
   change (pa.comp (fderiv ℝ Tr x)) _=fderiv ℝ (pa∘Tr) _ _
   rw[fderiv_comp _ pa.differentiableAt h25,ContinuousLinearMap.fderiv]
 have h79:chartMetric m p x=(z3 Tr x)ᵀ*chartMetric m (c k) (Tr x)*z3 Tr x:=by
   ext i j;rw[zS p (c k) (h85 hx) i j];simp only[mAp,tAp,sMl];rw[sCm]
   refine sCg rfl fun a _=>sCg rfl fun b _=>by ring
 have h82:(chartMetric m p x).det=(chartMetric m (c k) (Tr x)).det*(z3 Tr x).det ^ 2:=by rw[h79,dMl,dMl,dTrM];ring
 have hdet_ck_nn:0<=(chartMetric m (c k) (Tr x)).det := ((zc (c k)).det_pos (Tr.mapsTo (h85 hx)).1).le;rw[← oRm (abs_nonneg _),hJ_det,h82,rSm hdet_ck_nn, Real.sqrt_sq_eq_abs,mul_comm]
lemma qy {m:ℕ} {M:Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
   [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 m) x)]
   [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
   {c:ℕ->M} (hc:⋃ k:ℕ,(cA m (c k)).source=univ)
   (p:M) {a9:ℝ} (hr₀:0 < a9) :
   0 < zw (m:=m) c (Metric.ball p a9):=by
 let x₀:=cA m p p;have hx₀:x₀∈(cA m p).target:=mCT _ _;have b9:0 < Real.sqrt (chartMetric m p x₀).det := Real.sqrt_pos.mpr ((zc p).det_pos hx₀);let ε:=Real.sqrt (chartMetric m p x₀).det/2;have hε:0 < ε:=hPs b9
 have km:ContinuousAt (fun x=>Real.sqrt (chartMetric m p x).det) x₀:=by
   have hb:(fun x=>(chartMetric m p x).det) = fun x=>∑ σ:Equiv.Perm (Fin m),(Equiv.Perm.sign σ:ℝ)*∏ i:Fin m,chartMetric m p x (σ i) i := funext fun x=>Matrix.det_apply' _
   have hc_on:ContinuousOn (fun x=>(chartMetric m p x).det) (cA m p).target:=by
     rw[hb]
     exact cFS _ fun σ _ =>
       continuousOn_const.mul (cFP _ fun i _=>(zi p (σ i) i).continuousOn)
   exact (hc_on.continuousAt ((cA m p).open_target.mem_nhds hx₀)).sqrt
 have h57:(cA m p).symm ⁻¹' Metric.ball p a9∈𝓝 x₀ := ((cA m p).continuousAt_symm hx₀).preimage_mem_nhds
     (Metric.isOpen_ball.mem_nhds (by simpa[x₀,(cA m p).left_inv (mCS _ _)] using Metric.mem_ball_self (x:=p) hr₀))
 have hnhds_ge:{x:Md m | ε < Real.sqrt (chartMetric m p x).det}∈𝓝 x₀ :=
   km.preimage_mem_nhds (iOm (by dsimp[ε];linarith))
 have hnhds_all:(cA m p).target∩((cA m p).symm ⁻¹' Metric.ball p a9) ∩
     {x:Md m | ε < Real.sqrt (chartMetric m p x).det}∈𝓝 x₀ :=
   Filter.inter_mem (Filter.inter_mem ((cA m p).open_target.mem_nhds hx₀) h57) hnhds_ge
 obtain⟨δ,hδ,kf⟩:=Metric.mem_nhds_iff.mp hnhds_all;let S:=(cA m p).symm '' Metric.ball x₀ δ
 have hS_sub_src:S⊆(cA m p).source:=by rintro _ ⟨x,hx,rfl⟩;exact (cA m p).map_target (kf hx).1.1
 have hS_sub_ball:S⊆Metric.ball p a9:=by rintro _ ⟨x,hx,rfl⟩;exact (kf hx).1.2
 have hS_img:(cA m p) '' S=Metric.ball x₀ δ:=by
   ext x;constructor
   · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩;rwa [(cA m p).right_inv (kf hy).1.1]
   · intro hx;exact⟨(cA m p).symm x,⟨x,hx,rfl⟩,(cA m p).right_inv (kf hx).1.1⟩
 have hS_meas:MeasurableSet S:=by
   have hpre:S=Subtype.val '' ((fun y:(cA m p).source=>cA m p y.1) ⁻¹' Metric.ball x₀ δ):=by
     ext y;constructor
     · rintro ⟨x,hx,rfl⟩
       exact⟨⟨(cA m p).symm x,(cA m p).map_target (kf hx).1.1⟩,
         by simpa[(cA m p).right_inv (kf hx).1.1] using hx,rfl⟩
     · rintro ⟨⟨y,hy⟩,hxy,rfl⟩
       exact⟨cA m p y,hxy,(cA m p).left_inv hy⟩
   rw[hpre]
   have hsub_m:Measurable (fun y:(cA m p).source=>cA m p y.1) := (continuousOn_iff_continuous_restrict.mp (cA m p).continuousOn).measurable
   exact (MeasurableEmbedding.subtype_coe (cA m p).open_source.measurableSet).measurableSet_image.mpr
     (hsub_m Metric.isOpen_ball.measurableSet)
 have hvol_pos:(0:ℝ≥0∞) < ENNReal.ofReal ε*volume (Metric.ball x₀ δ) := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' (Metric.measure_ball_pos volume x₀ hδ).ne';refine hvol_pos.trans_le ?_
 calc ENNReal.ofReal ε*volume (Metric.ball x₀ δ)
     = ∫⁻ _ in Metric.ball x₀ δ,ENNReal.ofReal ε ∂volume:=by rw[setLIntegral_const]
   _<=∫⁻ x in Metric.ball x₀ δ,ENNReal.ofReal (Real.sqrt (chartMetric m p x).det) ∂volume := setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx=>oRl (kf hx).2.le
   _=zw (m:=m) c S:=by rw[qx hc p hS_meas hS_sub_src,hS_img]
   _<=zw (m:=m) c (Metric.ball p a9):=yR c hS_sub_ball
lemma yg {m:ℕ} {M:Type} [MetricSpace M] [CompleteSpace M]
   [MeasurableSpace M] [BorelSpace M]
   [CSp (Md m) M] [IMn (𝓡 m) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 m) x)]
   [ICRB (𝓡 m) ∞ (Md m) (fun x:M=>TSp (𝓡 m) x)]
   [IRM (𝓡 m) M]
   {c:ℕ->M} (hc:⋃ k:ℕ,(cA m (c k)).source=univ)
   (q:M) {D:Set (Md m)} (hD:MeasurableSet D) (hD_sub:D⊆zA (m:=m) q) :
   zw (m:=m) c (z2 (m:=m) q '' D) =
     ∫⁻ v in D,ENNReal.ofReal (zx (m:=m) q v) ∂volume:=by
 let Dk:ℕ->Set (Md m):=fun k=>D∩z2 (m:=m) q ⁻¹' zR (m:=m) c k
 have hDk_meas:∀ k,MeasurableSet (Dk k):=fun k =>
   hD.inter ((zj q).measurable (yz c k))
 have hDk_disj:Pairwise (Function.onFun Disjoint Dk):=fun j k hjk =>
   ((yw c hjk).preimage (z2 (m:=m) q)).mono sIr sIr
 have hDk_un:⋃ k:ℕ,Dk k=D:=by rw[← Set.inter_iUnion,← Set.preimage_iUnion,qi hc,Set.preimage_univ,Set.inter_univ]
 conv_rhs=>rw[← hDk_un,lintegral_iUnion hDk_meas hDk_disj]
 rw[zw]
 refine tsum_congr fun k=>?_
 have himg:(cA m (c k)) '' (z2 (m:=m) q '' D∩zR (m:=m) c k) =
     (cA m (c k)∘z2 (m:=m) q) '' Dk k:=by
   rw[← Set.image_inter_preimage,Set.image_comp]
 have hinj:Set.InjOn (cA m (c k)∘z2 (m:=m) q) (Dk k):=by intro kp hv₁ v₂ hv₂ heq;have h1:=(cA m (c k)).injOn (y4 c k hv₁.2) (y4 c k hv₂.2) heq;exact qh q (hD_sub hv₁.1) (hD_sub hv₂.1) h1
 have hdiff:∀ v∈Dk k,HasFDerivWithinAt (cA m (c k)∘z2 (m:=m) q)
     (fderiv ℝ (cA m (c k)∘z2 (m:=m) q) v) (Dk k) v:=fun v hv=>by
   obtain⟨L,_,hd⟩:=zh q v (y4 c k hv.2);rw[hd.hasFDerivAt.fderiv];exact hd.hasFDerivAt.hasFDerivWithinAt
 rw[himg,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hDk_meas k) hdiff hinj]
 refine setLIntegral_congr_fun (hDk_meas k) fun v hv=>?_
 rw[← oRm (abs_nonneg _),mul_comm];exact congrArg ENNReal.ofReal (qk q v (y4 c k hv.2)).symm
lemma yT {n:ℕ} {M:Type} [MetricSpace M] [CompleteSpace M] [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M] [RBn (fun x:M=>TSp (𝓡 (n+1)) x)] [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)] [IRM (𝓡 (n+1)) M] (c:ℕ->M) (q:M) : zw (m:=n+1) c (z2 (m:=n+1) q '' zV (m:=n+1) q)=0:=by
 have hcut_vol:volume (zV (m:=n+1) q)=0:=by
   have h1:volume (zV (m:=n+1) q) =
       ∫⁻ v,(zV (m:=n+1) q).indicator (fun _=>(1:ℝ≥0∞)) v ∂volume:=by
     rw[lintegral_indicator (ys q),setLIntegral_one]
   rw[h1,yn _ (measurable_const.indicator (ys q))];have hray:∀ u:Metric.sphere (0:Md (n+1)) 1, ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t ^ n) *
         (zV (m:=n+1) q).indicator (fun _=>(1:ℝ≥0∞)) (t•u.1) ∂volume=0:=fun u=>by
     have hu:‖u.1‖=1:=mem_sphere_zero_iff_norm.mp u.2;let S_u:Set ℝ:={t:ℝ | 0 < t/\t•u.1∈zV (m:=n+1) q}
     have kf:S_u.Subsingleton:=by
       intro t₁ ht₁ t₂ ho
       by_contra hne
       wlog hlt:t₁ < t₂ generalizing t₁ t₂
       · exact this ho ht₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
       have h92:∀ {t:ℝ},0 < t->‖t•u.1‖=t/\‖t•u.1‖⁻¹•(t•u.1)=u.1:=fun {t} ht=>by
         have hn:‖t•u.1‖=t:=by rw[nSm,rNa,aOp ht,hu,mul_one]
         exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]⟩
       have ka:zG q u.1 t₂:=by
         have h:=ho.2.2.1;rwa [(h92 ho.1).2,(h92 ho.1).1] at h
       have hnot₁:¬ zH q u.1 t₁:=by
         have h:=ht₁.2.2.2;rwa [(h92 ht₁.1).2,(h92 ht₁.1).1] at h
       obtain⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hlt)
       exact hnot₁ ⟨ht₁.1,k,yb hu (add_nonneg ht₁.1.le (by positivity)) (by linarith) ka⟩
     have hS_zero:volume S_u=0:=kf.countable.measure_zero volume;refine (lintegral_eq_zero_iff' ?_).mpr ?_
     · exact ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)).mul
         ((measurable_const.indicator (ys q)).comp (measurable_id.smul_const u.1))).aemeasurable
     · change ∀ᵐ t ∂volume.restrict (Ioi 0),_=0
       rw[ae_restrict_iff' mIi]
       filter_upwards[compl_mem_ae_iff.mpr hS_zero] with t ht_not kn
       have hnot:t•u.1 ∉ zV (m:=n+1) q:=fun h93=>ht_not ⟨kn,h93⟩
       simp[hnot]
   simp_rw[hray];simp
 rw[zw];have hterm:∀ k:ℕ,∫⁻ x in (cA (n+1) (c k)) ''
     (z2 (m:=n+1) q '' zV (m:=n+1) q∩zR (m:=n+1) c k),
     ENNReal.ofReal (Real.sqrt (chartMetric (n+1) (c k) x).det) ∂volume=0:=fun k=>by
   let Dk:=zV (m:=n+1) q∩z2 (m:=n+1) q ⁻¹' zR (m:=n+1) c k;have himg:(cA (n+1) (c k)) ''
       (z2 (m:=n+1) q '' zV (m:=n+1) q∩zR (m:=n+1) c k) =
       (cA (n+1) (c k)∘z2 (m:=n+1) q) '' Dk:=by
     rw[← Set.image_inter_preimage,Set.image_comp]
   have hDk_zero:volume Dk=0:=measure_mono_null sIt hcut_vol
   have hDk_diff:DifferentiableOn ℝ (cA (n+1) (c k)∘z2 (m:=n+1) q) Dk:=fun v hv=>by
     obtain⟨_,_,hd⟩:=zh q v (y4 c k hv.2);exact hd.hasFDerivAt.differentiableAt.differentiableWithinAt
   have himg_zero:volume ((cA (n+1) (c k)∘z2 (m:=n+1) q) '' Dk)=0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hDk_diff hDk_zero;rw[himg,setLIntegral_measure_zero _ _ himg_zero]
 simp_rw[hterm];simp
lemma qo {n:ℕ} {M:Type} [TopologicalSpace M] [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M] [RBn (fun x:M=>TSp (𝓡 (n+1)) x)] (c:ℕ->M) (y:M) : zw (m:=n+1) c ({y} : Set M)=0:=by
 rw[zw];have hterm:∀ k:ℕ,∫⁻ x in (cA (n+1) (c k)) '' ({y}∩zR (m:=n+1) c k),
     ENNReal.ofReal (Real.sqrt (chartMetric (n+1) (c k) x).det) ∂volume=0:=fun k=>by
   have kf:(cA (n+1) (c k)) '' ({y}∩zR (m:=n+1) c k) ⊆
       {cA (n+1) (c k) y}:=by
     rintro _ ⟨z,⟨rfl,_⟩,rfl⟩;rfl
   exact setLIntegral_measure_zero _ _ (measure_mono_null kf (measure_singleton _))
 simp_rw[hterm];simp
set_option maxHeartbeats 600000 in
lemma qs {n:ℕ} (hn:0 < n) {M:Type} [MetricSpace M] [CompleteSpace M]
   [MeasurableSpace M] [BorelSpace M]
   [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M]
   [RBn (fun x:M=>TSp (𝓡 (n+1)) x)]
   [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)]
   [IRM (𝓡 (n+1)) M]
   (hRic:RicciNonneg (n+1) M)
   {c:ℕ->M} (hc:⋃ k:ℕ,(cA (n+1) (c k)).source=univ)
   (y:M) {ρ:ℝ} (hρ:0 < ρ) :
   zw (m:=n+1) c (Metric.ball y ρ) ≤
     ENNReal.ofReal (ρ ^ (n+1))*volume (Metric.ball (0:Md (n+1)) 1):=by
 let D:=zA (m:=n+1) y∩Metric.ball (0:Md (n+1)) ρ;have hcov:Metric.ball y ρ⊆({y}∪z2 (m:=n+1) y '' D) ∪
     z2 (m:=n+1) y '' zV (m:=n+1) y:=by
   intro x hx;obtain⟨v,hv,rfl⟩:=yO (m:=n+1) y x
   rcases hv with (rfl | hstr) | hcut
   · exact Or.inl (Or.inl (by simp[zO]))
   · refine Or.inl (Or.inr ⟨v,⟨hstr,?_⟩,rfl⟩)
     rw[iBl,dist_zero_right]
     have hu:‖‖v‖⁻¹•v‖=1:=by rw[nSm,rNa,abs_inv,aOp (norm_pos_iff.mpr hstr.1), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hstr.1)]
     have hmin:=zB hu hstr.2;rw[zG,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hstr.1),one_smul] at hmin;rw[← hmin,dCm];exact Metric.mem_ball.mp hx
   · exact Or.inr ⟨v,hcut,rfl⟩
 have hD_meas:MeasurableSet D:=(zP y).inter Metric.isOpen_ball.measurableSet
 have hjac_le1:∀ v∈D,ENNReal.ofReal (zx (m:=n+1) y v)<=1:=fun v hv=>by
   have hv0:=hv.1.1;have ht:0 < ‖v‖:=norm_pos_iff.mpr hv0
   have hu:‖‖v‖⁻¹•v‖=1:=by rw[nSm,rNa,abs_inv,aOp ht,inv_mul_cancel₀ ht.ne']
   have hbg:=yQ hn hRic y hu ht lRf hv.1.2
   have hv_eq:‖v‖•(‖v‖⁻¹•v)=v:=by rw[smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
   rw[hv_eq] at hbg;exact ENNReal.ofReal_le_one.mpr hbg.2.2
 have hstep1:zw (m:=n+1) c (Metric.ball y ρ) ≤
     ∫⁻ v in D,ENNReal.ofReal (zx (m:=n+1) y v) ∂volume:=by
   have h1:=yR (m:=n+1) c hcov;have h2:zw (m:=n+1) c (({y}∪z2 (m:=n+1) y '' D) ∪ z2 (m:=n+1) y '' zV (m:=n+1) y) ≤
       (zw (m:=n+1) c {y}+zw (m:=n+1) c (z2 (m:=n+1) y '' D)) +
         zw (m:=n+1) c (z2 (m:=n+1) y '' zV (m:=n+1) y):=by
     refine (yF (m:=n+1) c ({y}∪z2 (m:=n+1) y '' D) _).trans ?_
     gcongr
     exact yF (m:=n+1) c {y} _
   have h3:(zw (m:=n+1) c {y}+zw (m:=n+1) c (z2 (m:=n+1) y '' D)) + zw (m:=n+1) c (z2 (m:=n+1) y '' zV (m:=n+1) y) =
       ∫⁻ v in D,ENNReal.ofReal (zx (m:=n+1) y v) ∂volume:=by
     rw[qo c y,yT c y,zero_add,add_zero, yg hc y hD_meas sIt]
   exact (h1.trans h2).trans_eq h3
 have hstep2:∫⁻ v in D,ENNReal.ofReal (zx (m:=n+1) y v) ∂volume ≤
     volume (Metric.ball (0:Md (n+1)) ρ):=by
   have h1:∫⁻ v in D,ENNReal.ofReal (zx (m:=n+1) y v) ∂volume<=∫⁻ _ in D,(1:ℝ≥0∞) ∂volume := setLIntegral_mono' hD_meas hjac_le1;rw[setLIntegral_one] at h1;exact h1.trans (measure_mono sIr)
 have hstep3:volume (Metric.ball (0:Md (n+1)) ρ) =
     ENNReal.ofReal (ρ ^ (n+1))*volume (Metric.ball (0:Md (n+1)) 1):=by
   rw[Measure.addHaar_ball_of_pos (volume:Measure (Md (n+1))) (0:Md (n+1)) hρ, finrank_euclideanSpace_fin]
 exact (hstep1.trans hstep2).trans_eq hstep3
set_option maxHeartbeats 800000 in
lemma qE {n:ℕ} (hn:0 < n) {M:Type} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M] [SecondCountableTopology M] [CSp (Md (n+1)) M] [IMn (𝓡 (n+1)) ∞ M] [RBn (fun x:M=>TSp (𝓡 (n+1)) x)] [ICRB (𝓡 (n+1)) ∞ (Md (n+1)) (fun x:M=>TSp (𝓡 (n+1)) x)] [IRM (𝓡 (n+1)) M] (hRic:RicciNonneg (n+1) M) (p:M) (R:ℝ) (hR:0 < R) : ∃ c:ℝ,0 < c/\∀ r:ℝ,R < r → ENNReal.ofReal c<=OMA.S_mo_77558.hypersurfaceArea n (frontier (Metric.ball p r)):=by
 classical
 letI:MeasurableSpace M:=borel M
 haveI:BorelSpace M:=⟨rfl⟩
 haveI:Nonempty M:=⟨p⟩
 obtain⟨c,hc⟩:=qu (m:=n+1) (M:=M);let a9:ℝ:=R/4
 have hr₀:0 < a9:=by dsimp[a9];positivity
 let h49:ℝ≥0∞:=min 1 (zw (m:=n+1) c (Metric.ball p a9));have hV₀_pos:0 < h49:=ltM zLt (qy hc p hr₀);have hV₀_lt:h49 < (⊤ : ℝ≥0∞):=lEL (mnL _ _) ENNReal.one_lt_top;have hV₀_le:h49<=zw (m:=n+1) c (Metric.ball p a9):=mnR _ _;let h38:ℝ≥0∞:=volume (Metric.ball (0:Md (n+1)) 1);have hω_pos:0 < h38:=Metric.measure_ball_pos volume 0 one_pos;have hω_lt:h38 < (⊤ : ℝ≥0∞):=measure_ball_lt_top;let α:ℝ≥0∞:=volume (Metric.closedBall (0:Md n) (1/2));have hα_pos:0 < α :=
   (Metric.measure_ball_pos volume (0:Md n) (by norm_num:(0:ℝ) < 1/2)).trans_le
     (measure_mono Metric.ball_subset_closedBall)
 have hα_lt:α < (⊤ : ℝ≥0∞):=measure_closedBall_lt_top;let K_const:ℝ:=2*a9*(9:ℝ) ^ n*(2:ℝ) ^ (n+1)
 have hK_pos:0 < K_const:=by dsimp[K_const];positivity
 let ke:ℝ≥0∞:=ENNReal.ofReal K_const*h38;have hC_pos:0 < ke:=ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hK_pos).ne' hω_pos.ne';have hC_lt:ke < (⊤ : ℝ≥0∞):=ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_lt;let c_val:ℝ:=α.toReal*h49.toReal/ke.toReal
 have hc_pos:0 < c_val:=by
   have h1:0 < α.toReal:=ENNReal.toReal_pos hα_pos.ne' hα_lt.ne;have h2:0 < h49.toReal:=ENNReal.toReal_pos hV₀_pos.ne' hV₀_lt.ne;have h3:0 < ke.toReal:=ENNReal.toReal_pos hC_pos.ne' hC_lt.ne;positivity
 refine⟨c_val,hc_pos,fun r hr_gt=>?_⟩
 have hr:0 < r:=hR.trans hr_gt
 have hr₀_lt:a9 < r/4:=by dsimp[a9];linarith
 let S:Set M:=frontier (Metric.ball p r)
 have hH_bound:h49/ke<=Measure.hausdorffMeasure (n:ℝ) S:=by
   obtain⟨q,hq⟩:=yN (m:=n+1) p (r:=2*r) (by linarith)
   rw[Measure.hausdorffMeasure_apply]
   refine le_iSup₂_of_le (ENNReal.ofReal (r/4)) (ENNReal.ofReal_pos.mpr (by linarith)) ?_
   refine le_iInf₂ fun t ht_cov=>le_iInf fun ht_diam=>?_
   refine ENNReal.le_of_forall_pos_le_add fun ε hε _=>?_
   have hε_pos:0 < (ε:ℝ):=NNReal.coe_pos.mpr hε;let W:Set (Md (n+1)):=zA (m:=n+1) q∩z2 (m:=n+1) q ⁻¹' Metric.ball p a9;have h98:MeasurableSet W := (zP q).inter ((zj q).measurable Metric.isOpen_ball.measurableSet);have h7:Metric.ball p a9 ⊆
       z2 (m:=n+1) q '' W∪z2 (m:=n+1) q '' zV (m:=n+1) q:=by
     intro x hx;obtain⟨v,hv,rfl⟩:=yO (m:=n+1) q x
     rcases hv with (rfl | hstr) | hcut
     · exfalso
       have hx':dist (z2 (m:=n+1) q 0) p < a9:=Metric.mem_ball.mp hx;rw[zO,dCm,hq] at hx';linarith
     · exact Or.inl ⟨v,⟨hstr,hx⟩,rfl⟩
     · exact Or.inr ⟨v,hcut,rfl⟩
   let g_W:Metric.sphere (0:Md (n+1)) 1->ℝ≥0∞:=fun u =>
     ∫⁻ t₂ in Ioi (0:ℝ),ENNReal.ofReal (t₂ ^ n) * W.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) (t₂•u.1) ∂volume
   have hV₀_polar:h49<=∫⁻ u:Metric.sphere (0:Md (n+1)) 1,g_W u ∂volume.toSphere:=by
     calc h49<=zw (m:=n+1) c (Metric.ball p a9):=hV₀_le
       _<=zw (m:=n+1) c (z2 (m:=n+1) q '' W∪z2 (m:=n+1) q '' zV (m:=n+1) q) := yR c h7
       _<=zw (m:=n+1) c (z2 (m:=n+1) q '' W) + zw (m:=n+1) c (z2 (m:=n+1) q '' zV (m:=n+1) q) := yF c _ _
       _=∫⁻ v in W,ENNReal.ofReal (zx (m:=n+1) q v) ∂volume:=by rw[yT,add_zero,yg hc q h98 sIt]
       _=∫⁻ v,W.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) v ∂volume := (lintegral_indicator h98 _).symm
       _=∫⁻ u:Metric.sphere (0:Md (n+1)) 1,g_W u ∂volume.toSphere := yn _ ((ENNReal.measurable_ofReal.comp (yi q).measurable).indicator h98)
   have kr:∀ i:ℕ,(t i∩S).Nonempty →
       ∃ (y:M) (ρ:ℝ),y∈t i∩S/\(Metric.ediam (t i)).toReal < ρ/\ρ < r/3 ∧
         ρ ^ n<=(Metric.ediam (t i)).toReal ^ n+(ε:ℝ)*(1/2:ℝ) ^ (i+1):=by
     intro i ⟨y,hy⟩
     let d:=(Metric.ediam (t i)).toReal
     have hd_le:d<=r/4:=by
       have:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam i)
       rwa [ENNReal.toReal_ofReal (by linarith)] at this
     have hcont:ContinuousAt (fun x:ℝ=>x ^ n) d:=(continuous_pow n).continuousAt
     have hev1:∀ᶠ x in 𝓝 d,x ^ n < d ^ n+(ε:ℝ)*(1/2:ℝ) ^ (i+1) :=
       hcont.eventually (iIm (by linarith[show (0:ℝ) < (ε:ℝ)*(1/2:ℝ) ^ (i+1) by positivity]))
     have hev2:∀ᶠ x in 𝓝 d,x < r/3:=iIm (by linarith)
     obtain⟨ρ,⟨hρ_pow,hρ_lt⟩,hρ_gt⟩ := (((hev1.and hev2).filter_mono nLn).and (sMn (s:=Ioi d))).exists
     exact⟨y,ρ,hy,hρ_gt,hρ_lt,hρ_pow.le⟩
   let A:ℕ->Set (Metric.sphere (0:Md (n+1)) 1):=fun i =>
     if h:(t i∩S).Nonempty then
       let y:=(kr i h).choose;let ρ:=(kr i h).choose_spec.choose
       {u | ∃ t₁:ℚ,(3/4:ℝ)*r < (t₁:ℝ)/\(t₁:ℝ) < (7/4:ℝ)*r ∧
         (t₁:ℝ)•u.1∈zA (m:=n+1) q ∧
         z2 (m:=n+1) q ((t₁:ℝ)•u.1)∈Metric.ball y ρ}
     else ∅
   have hA_meas:∀ i,MeasurableSet (A i):=fun i=>by
     dsimp only[A]
     split_ifs with h
     · let y:=(kr i h).choose;let ρ:=(kr i h).choose_spec.choose
       have heq:{u:Metric.sphere (0:Md (n+1)) 1 | ∃ t₁:ℚ, (3/4:ℝ)*r < (t₁:ℝ)/\(t₁:ℝ) < (7/4:ℝ)*r ∧
           (t₁:ℝ)•u.1∈zA (m:=n+1) q ∧
           z2 (m:=n+1) q ((t₁:ℝ)•u.1)∈Metric.ball y ρ} =
           ⋃ (t₁:ℚ) (_:(3/4:ℝ)*r < (t₁:ℝ)/\(t₁:ℝ) < (7/4:ℝ)*r), ((fun u:Metric.sphere (0:Md (n+1)) 1=>(t₁:ℝ)•u.1) ⁻¹' zA (m:=n+1) q) ∩
             ((fun u:Metric.sphere (0:Md (n+1)) 1=>z2 (m:=n+1) q ((t₁:ℝ)•u.1)) ⁻¹' Metric.ball y ρ):=by
         ext u;simp only[Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
         constructor
         · rintro ⟨t₁,h1,h2,h3,h4⟩;exact⟨t₁,⟨h1,h2⟩,h3,h4⟩
         · rintro ⟨t₁,⟨h1,h2⟩,h3,h4⟩;exact⟨t₁,h1,h2,h3,h4⟩
       rw[heq]
       refine MeasurableSet.iUnion fun t₁=>MeasurableSet.iUnion fun _=>?_
       have hsmul_m:Measurable (fun u:Metric.sphere (0:Md (n+1)) 1=>(t₁:ℝ)•u.1) := (continuous_subtype_val.const_smul (t₁:ℝ)).measurable
       exact (hsmul_m (zP q)).inter
         (((zj q).measurable.comp hsmul_m) Metric.isOpen_ball.measurableSet)
     · exact MeasurableSet.empty
   have h95:∀ u:Metric.sphere (0:Md (n+1)) 1,u ∉ ⋃ i,A i->g_W u=0:=by
     intro u hu_not;have hu:‖u.1‖=1:=mem_sphere_zero_iff_norm.mp u.2
     have hnone:∀ t₂:ℝ,0 < t₂->t₂•u.1 ∉ W:=by
       intro t₂ ho h93
       have kb:‖t₂•u.1‖=t₂/\‖t₂•u.1‖⁻¹•(t₂•u.1)=u.1:=by
         have hn:‖t₂•u.1‖=t₂:=by rw[nSm,rNa,aOp ho,hu,mul_one]
         exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ ho.ne',one_smul]⟩
       have h89:zH (m:=n+1) q u.1 t₂:=by
         have h:=h93.1.2;rwa [kb.2,kb.1] at h
       have ka:zG (m:=n+1) q u.1 t₂:=zB hu h89
       have h67:dist p (z2 (m:=n+1) q (t₂•u.1)) < a9:=by rw[dCm];exact Metric.mem_ball.mp h93.2
       have ht₂_lo:2*r-a9 < t₂:=by
         have kt:=dTr p (z2 (m:=n+1) q (t₂•u.1)) q;rw[hq,dCm (z2 (m:=n+1) q (t₂•u.1)) q,ka] at kt;linarith
       have ht₂_hi:t₂ < 2*r+a9:=by
         have kt:=dTr q p (z2 (m:=n+1) q (t₂•u.1));rw[dCm q p,hq,ka] at kt;linarith
       let f:ℝ->ℝ:=fun s=>dist p (z2 (m:=n+1) q (s•u.1))
       have h96:Continuous f := continuous_const.dist ((zj q).comp (continuous_id.smul continuous_const));let E_u:Set ℝ:={s∈Icc 0 t₂ | f s < r}
       have hEu_ne:E_u.Nonempty:=⟨t₂,⟨ho.le,lRf⟩,h67.trans (by linarith)⟩
       have hEu_bdd:BddBelow E_u:=⟨0,fun s hs=>hs.1.1⟩
       let a8:ℝ:=sInf E_u
       have hts_ge0:0<=a8:=le_csInf hEu_ne fun s hs=>hs.1.1
       have h77:a8<=t₂:=csInf_le hEu_bdd ⟨⟨ho.le,lRf⟩,h67.trans (by linarith)⟩
       have hts_mem_cl:z2 (m:=n+1) q (a8•u.1)∈closure (Metric.ball p r):=by
         rw[Metric.mem_closure_iff];intro δ hδ;obtain⟨s,hsE,hs_lt⟩:=Real.lt_sInf_add_pos hEu_ne hδ;have hts_le_s:a8<=s:=csInf_le hEu_bdd hsE
         refine⟨z2 (m:=n+1) q (s•u.1),Metric.mem_ball.mpr (by rw[dCm];exact hsE.2),?_⟩
         have hseg:=zQ q u.1 a8 s;rw[hu,one_mul,aOn (sub_nonneg.mpr hts_le_s)] at hseg;linarith
       have hfts_le:f a8<=r:=by
         have:=closure_ball_subset_closedBall hts_mem_cl
         rwa [iCb,dCm] at this
       have hfts_ge:r<=f a8:=by
         by_contra hlt
         push Not at hlt
         have hts_pos:0 < a8:=by
           rcases hts_ge0.eq_or_lt with h0 | hpos
           · exfalso;rw[← h0] at hlt;simp[f,zO,hq] at hlt;linarith
           · exact hpos
         obtain⟨δ,hδ,hsub_δ⟩:=Metric.mem_nhds_iff.mp (h96.continuousAt.preimage_mem_nhds (iIm hlt));let s':=a8-min (δ/2) (a8/2)
         have hs'_lt:s' < a8:=by dsimp[s'];linarith[ltM (hPs hδ) (hPs hts_pos)]
         have hs'_mem:s'∈E_u:=by
           refine⟨⟨by dsimp[s'];linarith[mnR (δ/2) (a8/2)],hs'_lt.le.trans h77⟩,?_⟩
           exact hsub_δ (by rw[iBl,rDe];dsimp[s'];rw[abs_of_nonpos (by linarith[ltM (hPs hδ) (hPs hts_pos)])];linarith[mnL (δ/2) (a8/2)])
         linarith[csInf_le hEu_bdd hs'_mem]
       have hfts_eq:f a8=r:=lAn hfts_le hfts_ge
       have hts_fr:z2 (m:=n+1) q (a8•u.1)∈S := ⟨hts_mem_cl,by rw[Metric.isOpen_ball.interior_eq,iBl,dCm];linarith⟩
       have hmin_ts:zG (m:=n+1) q u.1 a8:=yb hu hts_ge0 h77 ka
       have hts_lo:r<=a8:=by
         have kt:=dTr p (z2 (m:=n+1) q (a8•u.1)) q;rw[hq,dCm (z2 (m:=n+1) q (a8•u.1)) q,hmin_ts] at kt;dsimp[f] at hfts_eq;linarith
       have hts_hi:a8 < (3/2:ℝ)*r:=by
         have hseg:=zQ q u.1 a8 t₂;rw[hu,one_mul,aOn (sub_nonneg.mpr h77)] at hseg;have kt:=dTr p (z2 (m:=n+1) q (t₂•u.1)) (z2 (m:=n+1) q (a8•u.1));rw[dCm (z2 (m:=n+1) q (t₂•u.1))] at kt;dsimp[f] at hfts_eq;linarith
       obtain⟨i,hi⟩:=mem_iUnion.mp (ht_cov hts_fr);have hi_ne:(t i∩S).Nonempty:=⟨z2 (m:=n+1) q (a8•u.1),hi,hts_fr⟩;let y_i:=(kr i hi_ne).choose;let b6:=(kr i hi_ne).choose_spec.choose;have h78:=(kr i hi_ne).choose_spec.choose_spec
       have hts_in_ball:z2 (m:=n+1) q (a8•u.1)∈Metric.ball y_i b6:=by
         rw[iBl];have hed:edist (z2 (m:=n+1) q (a8•u.1)) y_i<=Metric.ediam (t i) := Metric.edist_le_ediam_of_mem hi h78.1.1
         have hdist_le:dist (z2 (m:=n+1) q (a8•u.1)) y_i<=(Metric.ediam (t i)).toReal:=by rw[← ENNReal.toReal_ofReal dNn2,← edist_dist];exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)) hed
         exact hdist_le.trans_lt h78.2.1
       have h57:(fun s:ℝ=>z2 (m:=n+1) q (s•u.1)) ⁻¹' Metric.ball y_i b6∈𝓝 a8 := ((zj q).comp (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
           (Metric.isOpen_ball.mem_nhds hts_in_ball)
       obtain⟨δ,hδ,hsub_δ⟩:=Metric.mem_nhds_iff.mp h57;let lo:=max ((3/4:ℝ)*r) (a8-δ/2);let hi_b:=min (min ((7/4:ℝ)*r) t₂) (a8+δ/2)
       have hlo_lt_hi:lo < hi_b:=by
         dsimp[lo,hi_b]
         exact max_lt (ltM (ltM (by linarith) (by linarith)) (by linarith))
           (ltM (ltM (by linarith) (by linarith)) (by linarith))
       obtain⟨t₁,ht₁_lo,ht₁_hi⟩:=exists_rat_btwn hlo_lt_hi
       have a5:0 < (t₁:ℝ):=by linarith[mxL ((3/4:ℝ)*r) (a8-δ/2)]
       have ht₁_lt_t2:(t₁:ℝ) < t₂:=ht₁_hi.trans_le ((mnL _ _).trans (mnR _ _))
       have ht₁_min:(t₁:ℝ)•u.1∈zA (m:=n+1) q:=by
         have hv0:(t₁:ℝ)•u.1≠0:=smul_ne_zero a5.ne' (by intro h0;rw[h0,norm_zero] at hu;norm_num at hu)
         have hnorm₁:‖(t₁:ℝ)•u.1‖=(t₁:ℝ)/\‖(t₁:ℝ)•u.1‖⁻¹•((t₁:ℝ)•u.1)=u.1:=by
           have hn:‖(t₁:ℝ)•u.1‖=(t₁:ℝ):=by rw[nSm,rNa,aOp a5,hu,mul_one]
           exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ a5.ne',one_smul]⟩
         refine⟨hv0,?_⟩
         rw[hnorm₁.2,hnorm₁.1];obtain⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr ht₁_lt_t2)
         exact⟨a5,k,yb hu (add_nonneg a5.le (by positivity)) (by linarith) ka⟩
       have h55:z2 (m:=n+1) q ((t₁:ℝ)•u.1)∈Metric.ball y_i b6 :=
         hsub_δ (by rw[iBl,rDe,abs_lt];constructor <;>
           linarith[mxR ((3/4:ℝ)*r) (a8-δ/2),mnR (min ((7/4:ℝ)*r) t₂) (a8+δ/2)])
       have hu_in_Ai:u∈A i:=by dsimp only[A];rw[dif_pos hi_ne];exact⟨t₁,(mxL _ _).trans_lt ht₁_lo,ht₁_hi.trans_le ((mnL _ _).trans (mnL _ _)), ht₁_min,h55⟩
       exact hu_not (mem_iUnion.mpr ⟨i,hu_in_Ai⟩)
     refine (lintegral_eq_zero_iff' ?_).mpr ?_
     · exact ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)).mul
         (((ENNReal.measurable_ofReal.comp (yi q).measurable).indicator h98).comp
           (measurable_id.smul_const u.1))).aemeasurable
     · change ∀ᵐ t₂ ∂volume.restrict (Ioi 0),_=0
       rw[ae_restrict_iff' mIi]
       exact Filter.Eventually.of_forall fun t₂ ho=>by simp[hnone t₂ ho]
   have hpiece:∀ i:ℕ,∫⁻ u in A i,g_W u ∂volume.toSphere ≤
       ke*((⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ)) +
         ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1))):=by
     intro i
     by_cases hi:(t i∩S).Nonempty
     · let y_i:=(kr i hi).choose;let b6:=(kr i hi).choose_spec.choose;have h78:=(kr i hi).choose_spec.choose_spec;have hρ_pos:0 < b6:=ENNReal.toReal_nonneg.trans_lt h78.2.1;have hρ_lt:b6 < r/3:=h78.2.2.1;let B_i:Set (Md (n+1)):=zA (m:=n+1) q∩z2 (m:=n+1) q ⁻¹' Metric.ball y_i (2*b6);have h68:MeasurableSet B_i := (zP q).inter ((zj q).measurable Metric.isOpen_ball.measurableSet)
       let h71:Metric.sphere (0:Md (n+1)) 1->ℝ≥0∞:=fun u =>
         ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t ^ n) * B_i.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) (t•u.1) ∂volume
       have hpt:∀ u∈A i,ENNReal.ofReal b6*g_W u<=ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*h71 u:=by
         intro u hu_mem;have hu:‖u.1‖=1:=mem_sphere_zero_iff_norm.mp u.2;have hu_mem':∃ t₁:ℚ,(3/4:ℝ)*r < (t₁:ℝ)/\(t₁:ℝ) < (7/4:ℝ)*r ∧
             (t₁:ℝ)•u.1∈zA (m:=n+1) q ∧
             z2 (m:=n+1) q ((t₁:ℝ)•u.1)∈Metric.ball y_i b6:=by
           dsimp only[A] at hu_mem;rwa [dif_pos hi] at hu_mem
         obtain⟨t₁,ht₁_lo,ht₁_hi,_,h55⟩:=hu_mem';let M_u:ℝ≥0∞:=⨆ (t₂:ℝ) (_:0 < t₂/\t₂•u.1∈W), ENNReal.ofReal (t₂ ^ n*zx (m:=n+1) q (t₂•u.1))
         have hgW_le:g_W u<=M_u*ENNReal.ofReal (2*a9):=by
           have h1:g_W u<=∫⁻ t₂ in Ioi (0:ℝ),(Ioo (2*r-a9) (2*r+a9)).indicator (fun _=>M_u) t₂ ∂volume:=by
             refine setLIntegral_mono' mIi fun t₂ ho=>?_
             by_cases hw:t₂•u.1∈W
             · have kb:‖t₂•u.1‖=t₂/\‖t₂•u.1‖⁻¹•(t₂•u.1)=u.1:=by
                 have hn:‖t₂•u.1‖=t₂:=by rw[nSm,rNa,aOp ho,hu,mul_one]
                 exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ ho.ne',one_smul]⟩
               have ka:zG (m:=n+1) q u.1 t₂:=by
                 have h:=hw.1.2;rw[kb.2,kb.1] at h;exact zB hu h
               have h67:dist p (z2 (m:=n+1) q (t₂•u.1)) < a9:=by rw[dCm];exact Metric.mem_ball.mp hw.2
               have ht₂_in:t₂∈Ioo (2*r-a9) (2*r+a9):=by
                 constructor
                 · have kt:=dTr p (z2 (m:=n+1) q (t₂•u.1)) q;rw[hq,dCm (z2 (m:=n+1) q (t₂•u.1)) q,ka] at kt;linarith
                 · have kt:=dTr q p (z2 (m:=n+1) q (t₂•u.1));rw[dCm q p,hq,ka] at kt;linarith
               rw[Set.indicator_of_mem hw,Set.indicator_of_mem ht₂_in, ← oRm (pNn ho.le n)]
               exact le_iSup₂ (f:=fun (t₂:ℝ) (_:0 < t₂/\t₂•u.1∈W) =>
                 ENNReal.ofReal (t₂ ^ n*zx (m:=n+1) q (t₂•u.1))) t₂ ⟨ho,hw⟩
             · simp[hw]
           refine h1.trans ?_
           rw[setLIntegral_indicator mIo,setLIntegral_const];have kf:Ioo (2*r-a9) (2*r+a9)∩Ioi (0:ℝ)⊆Ioo (2*r-a9) (2*r+a9):=sIt
           calc M_u*volume (Ioo (2*r-a9) (2*r+a9)∩Ioi (0:ℝ))
               ≤ M_u*volume (Ioo (2*r-a9) (2*r+a9)):=by gcongr
             _=M_u*ENNReal.ofReal (2*a9):=by rw[Real.volume_Ioo];congr 2;ring
         have hMu_le:M_u*ENNReal.ofReal b6<=ENNReal.ofReal ((9:ℝ) ^ n)*h71 u:=by
           have hIoo_sub:Ioo ((t₁:ℝ)-b6) (t₁:ℝ)⊆Ioi (0:ℝ):=fun t ht=>by
             change 0 < t;linarith[ht.1]
           have hpt_t:∀ t∈Ioo ((t₁:ℝ)-b6) (t₁:ℝ), M_u<=ENNReal.ofReal ((9:ℝ) ^ n)*(ENNReal.ofReal (t ^ n) *
                 B_i.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) (t•u.1)):=by
             intro t ht
             refine iSup₂_le fun t₂ ⟨ho,hw⟩=>?_
             have kb:‖t₂•u.1‖=t₂/\‖t₂•u.1‖⁻¹•(t₂•u.1)=u.1:=by
               have hn:‖t₂•u.1‖=t₂:=by rw[nSm,rNa,aOp ho,hu,mul_one]
               exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ ho.ne',one_smul]⟩
             have h89:zH (m:=n+1) q u.1 t₂:=by
               have h:=hw.1.2;rwa [kb.2,kb.1] at h
             have ka:zG (m:=n+1) q u.1 t₂:=zB hu h89
             have h67:dist p (z2 (m:=n+1) q (t₂•u.1)) < a9:=by rw[dCm];exact Metric.mem_ball.mp hw.2
             have ht₂_lo:2*r-a9 < t₂:=by
               have kt:=dTr p (z2 (m:=n+1) q (t₂•u.1)) q;rw[hq,dCm (z2 (m:=n+1) q (t₂•u.1)) q,ka] at kt;linarith
             have ht₂_hi:t₂ < 2*r+a9:=by
               have kt:=dTr q p (z2 (m:=n+1) q (t₂•u.1));rw[dCm q p,hq,ka] at kt;linarith
             have ht_lo:r/3 < t:=by linarith[ht.1]
             have kn:0 < t:=by linarith
             have ht_lt_t2:t < t₂:=by linarith[ht.2]
             have ht_in_Bi:t•u.1∈B_i:=by
               refine⟨?_,?_⟩
               · have hv0:t•u.1≠0:=smul_ne_zero kn.ne' (by intro h0;rw[h0,norm_zero] at hu;norm_num at hu)
                 have hnorm_t:‖t•u.1‖=t/\‖t•u.1‖⁻¹•(t•u.1)=u.1:=by
                   have hn:‖t•u.1‖=t:=by rw[nSm,rNa,aOp kn,hu,mul_one]
                   exact⟨hn,by rw[hn,smul_smul,inv_mul_cancel₀ kn.ne',one_smul]⟩
                 refine⟨hv0,?_⟩
                 rw[hnorm_t.2,hnorm_t.1];obtain⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr ht_lt_t2)
                 exact⟨kn,k,yb hu (add_nonneg kn.le (by positivity)) (by linarith) ka⟩
               · rw[Set.mem_preimage,iBl];have hseg:=zQ q u.1 t (t₁:ℝ);rw[hu,one_mul,aOn (sub_nonneg.mpr ht.2.le)] at hseg;have kt:=dTr (z2 (m:=n+1) q (t•u.1)) (z2 (m:=n+1) q ((t₁:ℝ)•u.1)) y_i;have hball1:dist (z2 (m:=n+1) q ((t₁:ℝ)•u.1)) y_i < b6:=Metric.mem_ball.mp h55;linarith[ht.1]
             have hbg:=yQ hn hRic q hu kn ht_lt_t2.le h89
             have ht2_le_9t:t₂<=9*t:=by linarith
             have hpow:t₂ ^ n<=(9:ℝ) ^ n*t ^ n:=by rw[← mul_pow];exact pow_le_pow_left₀ ho.le ht2_le_9t n
             rw[Set.indicator_of_mem ht_in_Bi, ← oRm (pNn kn.le n),
               ← oRm (by positivity)]
             refine oRl ?_
             have hjac_nn:0<=zx (m:=n+1) q (t₂•u.1):=hbg.1.le
             calc t₂ ^ n*zx (m:=n+1) q (t₂•u.1)
                 ≤ ((9:ℝ) ^ n*t ^ n)*zx (m:=n+1) q (t₂•u.1) := mlR hpow hjac_nn
               _<=((9:ℝ) ^ n*t ^ n)*zx (m:=n+1) q (t•u.1) :=
                   mlL hbg.2.1 (by positivity)
               _=(9:ℝ) ^ n*(t ^ n*zx (m:=n+1) q (t•u.1)):=by ring
           calc M_u*ENNReal.ofReal b6
               = M_u*volume (Ioo ((t₁:ℝ)-b6) (t₁:ℝ)):=by rw[Real.volume_Ioo];congr 2;ring
             _=∫⁻ _ in Ioo ((t₁:ℝ)-b6) (t₁:ℝ),M_u ∂volume:=(setLIntegral_const _ _).symm
             _<=∫⁻ t in Ioo ((t₁:ℝ)-b6) (t₁:ℝ),ENNReal.ofReal ((9:ℝ) ^ n) * (ENNReal.ofReal (t ^ n)*B_i.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) (t•u.1)) ∂volume := setLIntegral_mono' mIo hpt_t
             _=ENNReal.ofReal ((9:ℝ) ^ n)*∫⁻ t in Ioo ((t₁:ℝ)-b6) (t₁:ℝ), ENNReal.ofReal (t ^ n)*B_i.indicator (fun v=>ENNReal.ofReal (zx (m:=n+1) q v)) (t•u.1) ∂volume := lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)).mul
                   (((ENNReal.measurable_ofReal.comp (yi q).measurable).indicator h68).comp
                     (measurable_id.smul_const u.1)))
             _<=ENNReal.ofReal ((9:ℝ) ^ n)*h71 u:=by gcongr;exact lintegral_mono_set hIoo_sub
         calc ENNReal.ofReal b6*g_W u
             ≤ ENNReal.ofReal b6*(M_u*ENNReal.ofReal (2*a9)):=by gcongr
           _=ENNReal.ofReal (2*a9)*(M_u*ENNReal.ofReal b6):=by ring
           _<=ENNReal.ofReal (2*a9)*(ENNReal.ofReal ((9:ℝ) ^ n)*h71 u):=by gcongr
           _=ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*h71 u:=by rw[← mul_assoc,← oRm (by positivity)]
       have hBi_vol:∫⁻ u:Metric.sphere (0:Md (n+1)) 1,h71 u ∂volume.toSphere ≤
           ENNReal.ofReal ((2*b6) ^ (n+1))*h38:=by
         have hpol:=yn (B_i.indicator fun v=>ENNReal.ofReal (zx (m:=n+1) q v))
           ((ENNReal.measurable_ofReal.comp (yi q).measurable).indicator h68)
         dsimp only[h71];rw[← hpol,lintegral_indicator h68, ← yg hc q h68 sIt]
         exact (yR c (by rintro _ ⟨v,hv,rfl⟩;exact hv.2)).trans
           (qs hn hRic hc y_i (by positivity))
       have hmul_int:ENNReal.ofReal b6*∫⁻ u in A i,g_W u ∂volume.toSphere ≤
           ENNReal.ofReal b6*(ke*ENNReal.ofReal (b6 ^ n)):=by
         calc ENNReal.ofReal b6*∫⁻ u in A i,g_W u ∂volume.toSphere
             = ∫⁻ u in A i,ENNReal.ofReal b6*g_W u ∂volume.toSphere := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
           _<=∫⁻ u in A i,ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*h71 u ∂volume.toSphere := setLIntegral_mono' (hA_meas i) hpt
           _<=∫⁻ u,ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*h71 u ∂volume.toSphere := setLIntegral_le_lintegral _ _
           _=ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*∫⁻ u,h71 u ∂volume.toSphere := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
           _<=ENNReal.ofReal (2*a9*(9:ℝ) ^ n)*(ENNReal.ofReal ((2*b6) ^ (n+1))*h38):=by gcongr
           _=ENNReal.ofReal b6*(ke*ENNReal.ofReal (b6 ^ n)):=by
               dsimp only[ke,K_const]
               rw[← mul_assoc,← oRm (by positivity)]
               have halg:2*a9*(9:ℝ) ^ n*(2*b6) ^ (n+1) =
                   b6*(2*a9*(9:ℝ) ^ n*(2:ℝ) ^ (n+1)*b6 ^ n):=by
                 rw[mul_pow,pow_succ];ring
               rw[halg,oRm hρ_pos.le,
                 oRm (by positivity)]
               ring
       have hint_le:∫⁻ u in A i,g_W u ∂volume.toSphere<=ke*ENNReal.ofReal (b6 ^ n):=by
         have h1:(ENNReal.ofReal b6)⁻¹*(ENNReal.ofReal b6*∫⁻ u in A i,g_W u ∂volume.toSphere) ≤
             (ENNReal.ofReal b6)⁻¹*(ENNReal.ofReal b6*(ke*ENNReal.ofReal (b6 ^ n))):=by gcongr
         rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hρ_pos).ne' ENNReal.ofReal_ne_top, one_mul,one_mul] at h1
       refine hint_le.trans ?_
       gcongr
       have hti_ne:(t i).Nonempty:=⟨y_i,h78.1.1⟩
       have hed_pow:ENNReal.ofReal ((Metric.ediam (t i)).toReal ^ n)=Metric.ediam (t i) ^ (n:ℝ):=by
         have hfin:Metric.ediam (t i)≠(⊤ : ℝ≥0∞):=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i);rw[ENNReal.rpow_natCast,ENNReal.ofReal_pow ENNReal.toReal_nonneg,oRt hfin]
       calc ENNReal.ofReal (b6 ^ n)
           ≤ ENNReal.ofReal ((Metric.ediam (t i)).toReal ^ n+(ε:ℝ)*(1/2:ℝ) ^ (i+1)) := oRl h78.2.2.2
         _=Metric.ediam (t i) ^ (n:ℝ)+ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1)):=by rw[oRa (pNn ENNReal.toReal_nonneg n) (by positivity),hed_pow]
         _=(⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ)) +
               ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1)):=by
             rw[ciSup_pos hti_ne]
     · have hAi:A i=∅:=by dsimp only[A];rw[dif_neg hi]
       rw[hAi,setLIntegral_empty];simp
   have hV₀_sum:h49<=ke*((∑' i:ℕ,⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ))+ENNReal.ofReal (ε:ℝ)):=by
     have hgeom:(∑' i:ℕ,ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1)))=ENNReal.ofReal (ε:ℝ):=by
       have hsum_r:HasSum (fun i:ℕ=>(ε:ℝ)*(1/2:ℝ) ^ (i+1)) (ε:ℝ):=by
         have h1:=(hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)<=1/2) (by norm_num:(1/2:ℝ) < 1)).mul_left ((ε:ℝ)*(1/2))
         have kl:(fun i:ℕ=>(ε:ℝ)*(1/2:ℝ) ^ (i+1))=fun i=>(ε:ℝ)*(1/2)*(1/2:ℝ) ^ i:=by funext i;rw[pow_succ'];ring
         rw[kl]
         have hval:(ε:ℝ)*(1/2)*(1-1/2:ℝ)⁻¹=(ε:ℝ):=by norm_num;ring
         rwa [hval] at h1
       rw[← ENNReal.ofReal_tsum_of_nonneg (fun i=>by positivity) hsum_r.summable,hsum_r.tsum_eq]
     calc h49<=∫⁻ u,g_W u ∂volume.toSphere:=hV₀_polar
       _=∫⁻ u in ⋃ i,A i,g_W u ∂volume.toSphere:=by
           symm;rw[← lintegral_indicator (MeasurableSet.iUnion hA_meas)]
           refine lintegral_congr fun u=>?_
           by_cases hu:u∈⋃ i,A i
           · rw[Set.indicator_of_mem hu]
           · rw[Set.indicator_of_notMem hu,h95 u hu]
       _<=∑' i:ℕ,∫⁻ u in A i,g_W u ∂volume.toSphere:=lintegral_iUnion_le A g_W
       _<=∑' i:ℕ,ke*((⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ)) + ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1))):=ENNReal.tsum_le_tsum hpiece
       _=ke*∑' i:ℕ,((⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ)) + ENNReal.ofReal ((ε:ℝ)*(1/2:ℝ) ^ (i+1))):=ENNReal.tsum_mul_left
       _=ke*((∑' i:ℕ,⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ)) + ENNReal.ofReal (ε:ℝ)):=by rw[ENNReal.tsum_add,hgeom]
   have hdiv:h49/ke<=(∑' i:ℕ,⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ))+(ε:ℝ≥0∞):=by
     have h1:h49/ke<=(∑' i:ℕ,⨆ _:(t i).Nonempty,Metric.ediam (t i) ^ (n:ℝ))+ENNReal.ofReal (ε:ℝ):=by rw[ENNReal.div_le_iff_le_mul (Or.inl hC_pos.ne') (Or.inl hC_lt.ne),mul_comm];exact hV₀_sum
     simpa[ENNReal.ofReal_coe_nnreal] using h1
   exact hdiv
 have hofReal_eq:ENNReal.ofReal c_val=α*(h49/ke):=by dsimp only[c_val];rw[ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hC_pos.ne' hC_lt.ne), oRm ENNReal.toReal_nonneg, oRt hα_lt.ne,oRt hV₀_lt.ne,oRt hC_lt.ne, mul_div_assoc]
 rw[hofReal_eq,OMA.S_mo_77558.hypersurfaceArea];gcongr
end RiemannianVolumeAndMain
end MO77558
theorem OMA.solution:type_of% @OMA.S_mo_77558.main:=by
 intro n M _ _ _ _ _ _ _ _ _ _ hRic p R hR
 cases n with
 | zero=>exact MO77558.qD p R hR
 | succ k=>exact MO77558.qE (Nat.succ_pos k) hRic p R hR
