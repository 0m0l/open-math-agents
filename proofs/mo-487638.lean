import OMAStatements.S_mo_487638
open scoped Manifold ContDiff TensorProduct Matrix Matrix.Norms.Operator
open Matrix MeasureTheory Topology Filter
open OMA.S_mo_487638 UniversalEnvelopingAlgebra
open Finset (sum_congr sum_add_distrib sum_sub_distrib mul_sum sum_mul sum_eq_single sum_eq_zero sum_const_zero sum_const mem_range mem_filter sum_range_succ sum_range_zero sum_insert sum_singleton sum_pair sum_comm sum_sigma sum_product card_univ prod_mul_distrib prod_eq_one)
open MeasureTheory.Measure (QuasiMeasurePreserving measurePreserving_swap ae_ae_of_ae_prod prod_apply)
open ENNReal (ofReal ofReal_pos ofReal_le_ofReal ofReal_lt_ofReal_iff ofReal_le_ofReal_iff ofReal_inv_of_pos ofReal_ne_top)
open Real (sqrt log sqrt_pos sq_sqrt sqrt_sq sqrt_nonneg exp_pos exp_add exp_zero exp_log log_exp log_mul log_inv log_one rpow_neg rpow_add pi_pos)
open Complex (I ofReal_mul ofReal_add ofReal_sub ofReal_neg ofReal_pow ofReal_one ofReal_zero ofReal_inv ofReal_div ofReal_exp ofReal_cos ofReal_sin ofReal_inj norm_real norm_exp_ofReal_mul_I continuous_ofReal I_sq I_ne_zero)
open Fin (sum_univ_three sum_univ_two sum_univ_four isValue zero_eta mk_one)
open NormedSpace (exp)
open Set (indicator_of_mem indicator_of_notMem indicator_apply mem_Ioi mem_Ici mem_Icc mem_Ioo mem_setOf_eq mem_singleton_iff Ioi Ici Iio Iic Icc Ioo eqOn_refl EqOn InjOn BijOn MapsTo)
open MvPolynomial (eval aeval aeval_X aeval_C eval_X eval_C eval_monomial eval_rename rename_X rename_C)
noncomputable section
namespace MO487638
abbrev zR := 𝓘(ℝ,ℝ)
abbrev zC := 𝓘(ℝ,ℂ)
abbrev zB:=@Subtype.ext
abbrev zO:=@Lp.coeFn_compMeasurePreserving
lemma f01:(0:Fin 3)≠1:=by decide
lemma f02:(0:Fin 3)≠2:=by decide
lemma f12:(1:Fin 3)≠2:=by decide
lemma i0:(∞:ℕ∞ω)≠0:=fun h=>nomatch h
lemma vc0 {α : Type*}[MeasureTheory.MeasureSpace α]:(volume:Measure α) (Set.univ:Set α)ᶜ = 0:=by rw[Set.compl_univ,MeasureTheory.measure_empty]
lemma z4U:∀ᵐ x:ℝ,x≠0:=MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0:ℝ))
lemma o2p (x:ℝ):0 < 1+x^2:=add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)
lemma o3p (x y:ℝ):0 < 1+x^2+y^2:=add_pos_of_pos_of_nonneg (o2p x) (sq_nonneg y)
abbrev Mat3:=Matrix (Fin 3) (Fin 3) ℝ
structure SL3 where
 val:Mat3
 det_eq:val.det=1
lemma SL3.ext {g h:SL3}(heq:g.val=h.val):g=h:=by
 cases g;cases h;cases heq;rfl
instance:Group SL3 where
 one:=⟨1,det_one⟩
 mul a b:=⟨a.val*b.val,by rw[det_mul,a.det_eq,b.det_eq,mul_one]⟩
 inv a:=⟨a.val.adjugate,by
  have h:a.val*a.val.adjugate=1:=by rw[mul_adjugate,a.det_eq,one_smul]
  have hd:=congrArg Matrix.det h;rw[det_mul,a.det_eq,one_mul,det_one] at hd
  exact hd⟩
 mul_assoc a b c:=SL3.ext (Matrix.mul_assoc _ _ _)
 one_mul a:=SL3.ext (Matrix.one_mul _)
 mul_one a:=SL3.ext (Matrix.mul_one _)
 inv_mul_cancel a:=SL3.ext (by change a.val.adjugate*a.val=1;rw[adjugate_mul,a.det_eq,one_smul])
instance instTopSL3:TopologicalSpace SL3 :=TopologicalSpace.induced SL3.val PseudoMetricSpace.toUniformSpace.toTopologicalSpace
lemma z0Q:IsInducing (SL3.val:SL3→Mat3):=⟨rfl⟩
lemma z0f:Continuous (SL3.val:SL3→Mat3) :=z0Q.continuous
instance:T2Space SL3 :=T2Space.of_injective_continuous (fun _ _=>SL3.ext) z0f
lemma zd (a b:SL3):(a*b).val=a.val*b.val:=rfl
lemma z1r:(1:SL3).val=1:=rfl
lemma z26 (a:SL3):(a⁻¹).val=a.val⁻¹ := by
 rw[Matrix.inv_def,a.det_eq];simp;rfl
lemma z11 (a b c:ℝ):(diagonal ![a,b,c]).det=a*b*c:=by
 rw[det_diagonal,Fin.prod_univ_three];rfl
def z3R:Submodule ℝ Mat3 where
 carrier:={X:Mat3 | X.trace=0}
 add_mem' {a b} ha hb:=by change (a+b).trace=0;rw[trace_add,ha,hb,add_zero]
 zero_mem':=by simp
 smul_mem' c {a} ha:=by change (c•a).trace=0;rw[trace_smul,ha,smul_zero]
abbrev sl3 := ↥z3R
abbrev zM := 𝓘(ℝ,sl3)
lemma z4H (A B:Mat3):(A*B-B*A).trace=0:=by
 rw[trace_sub,trace_mul_comm,sub_self]
lemma z3S (X:Mat3) : HasDerivAt (fun t:ℝ=>(1+t•X).det) X.trace 0:=by
 have j:(fun t:ℝ=>(1+t•X).det)=fun t => (1+t*X 0 0)*((1+t*X 1 1)*(1+t*X 2 2)-(t*X 1 2)*(t*X 2 1)) - (t*X 0 1)*((t*X 1 0)*(1+t*X 2 2)-(t*X 1 2)*(t*X 2 0)) +
   (t*X 0 2)*((t*X 1 0)*(t*X 2 1)-(1+t*X 1 1)*(t*X 2 0)):=by
  funext t;simp[det_fin_three];ring
 rw[j]
 have J:X.trace=X 0 0+X 1 1+X 2 2:=by
  simp[Matrix.trace,Matrix.diag,sum_univ_three]
 have hd:HasDerivAt (fun t:ℝ => (1+t*X 0 0)*((1+t*X 1 1)*(1+t*X 2 2)-(t*X 1 2)*(t*X 2 1)) - (t*X 0 1)*((t*X 1 0)*(1+t*X 2 2)-(t*X 1 2)*(t*X 2 0)) + (t*X 0 2)*((t*X 1 0)*(t*X 2 1)-(1+t*X 1 1)*(t*X 2 0)))
   (X 0 0+X 1 1+X 2 2) 0:=by
  have Q:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id 0
  have Y:HasDerivAt (fun _ : ℝ=>(1:ℝ)) 0 0:=hasDerivAt_const 0 1
  have m:=fun a:ℝ=>Q.mul_const a
  have p:=fun a:ℝ=>Y.add (m a)
  have q:=(((p (X 0 0)).mul (((p (X 1 1)).mul (p (X 2 2))).sub ((m (X 1 2)).mul (m (X 2 1))))).sub ((m (X 0 1)).mul (((m (X 1 0)).mul (p (X 2 2))).sub ((m (X 1 2)).mul (m (X 2 0)))))).add
   ((m (X 0 2)).mul (((m (X 1 0)).mul (m (X 2 1))).sub ((p (X 1 1)).mul (m (X 2 0)))))
  have y:((0+1*X 0 0)*((1+0*X 1 1)*(1+0*X 2 2)-0*X 1 2*(0*X 2 1)) + (1+0*X 0 0)*(((0+1*X 1 1)*(1+0*X 2 2)+(1+0*X 1 1)*(0+1*X 2 2)) - (1*X 1 2*(0*X 2 1)+0*X 1 2*(1*X 2 1))) - (1*X 0 1*(0*X 1 0*(1+0*X 2 2)-0*X 1 2*(0*X 2 0)) + 0*X 0 1*((1*X 1 0*(1+0*X 2 2)+0*X 1 0*(0+1*X 2 2)) - (1*X 1 2*(0*X 2 0)+0*X 1 2*(1*X 2 0)))) + (1*X 0 2*(0*X 1 0*(0*X 2 1)-(1+0*X 1 1)*(0*X 2 0)) + 0*X 0 2*((1*X 1 0*(0*X 2 1)+0*X 1 0*(1*X 2 1)) - ((0+1*X 1 1)*(0*X 2 0)+(1+0*X 1 1)*(1*X 2 0))))) =
    X 0 0+X 1 1+X 2 2:=by ring
  exact y▸q
 rwa [J]
lemma z2Z (i j:Fin 3):ContDiff ℝ (∞:ℕ∞ω) (fun A:Mat3=>A i j):=by
 let L:Mat3 →ₗ[ℝ] ℝ :=
   { toFun:=fun A=>A i j
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 exact L.toContinuousLinearMap.contDiff
lemma z4I {E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→Mat3}(hf:∀ i j:Fin 3,ContDiff ℝ (∞:ℕ∞ω) (fun x=>f x i j)) : ContDiff ℝ (∞:ℕ∞ω) f:=by
 have q:f=fun x => ∑ i:Fin 3, ∑ j:Fin 3,f x i j•Matrix.single i j (1:ℝ):=by
  funext x;ext a b
  simp only[Matrix.sum_apply,sum_univ_three]
  fin_cases a<;>fin_cases b<;>simp
 rw[q];exact ContDiff.sum fun i _=>ContDiff.sum fun j _=>(hf i j).smul contDiff_const
lemma z3w:ContDiff ℝ (∞:ℕ∞ω) (fun A:Mat3=>A.det):=by
 have h:(fun A:Mat3=>A.det)=fun A => A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1) - A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0) +
   A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0):=by
  funext A;simp[det_fin_three];ring
 rw[h];have e:=z2Z
 exact (((e 0 0).mul (((e 1 1).mul (e 2 2)).sub ((e 1 2).mul (e 2 1)))).sub ((e 0 1).mul (((e 1 0).mul (e 2 2)).sub ((e 1 2).mul (e 2 0))))).add
  ((e 0 2).mul (((e 1 0).mul (e 2 1)).sub ((e 1 1).mul (e 2 0))))
lemma z2M (X:Mat3) (t:ℝ) : HasFDerivAt (fun s:ℝ=>exp (s•X)) ((ContinuousLinearMap.id ℝ ℝ).smulRight (exp (t•X)*X)) t:=by
 have J:HasFDerivAt (fun h:ℝ=>exp (h•X))
   ((ContinuousLinearMap.id ℝ ℝ).smulRight X) 0:=by
  have Q:HasFDerivAt (exp:Mat3→Mat3)
    (ContinuousLinearMap.id ℝ Mat3) ((0:ℝ)•X):=by
   rw[zero_smul];exact (hasStrictFDerivAt_exp_zero_of_radius_pos (NormedSpace.expSeries_radius_pos ℝ Mat3)).hasFDerivAt
  have Y:HasFDerivAt (fun h:ℝ=>h•X) ((ContinuousLinearMap.id ℝ ℝ).smulRight X) 0 :=((ContinuousLinearMap.id ℝ ℝ).smulRight X).hasFDerivAt
  exact Q.comp 0 Y
 let L:Mat3 →L[ℝ] Mat3:=ContinuousLinearMap.mul ℝ Mat3 (exp (t•X))
 have y:HasFDerivAt (fun h:ℝ=>exp (t•X)*exp (h•X))
   (L.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight X)) (t-t):=by
  rw[sub_self];exact L.hasFDerivAt.comp 0 J
 have j:HasFDerivAt (fun s:ℝ=>s-t) (ContinuousLinearMap.id ℝ ℝ) t :=(hasFDerivAt_id t).sub_const t
 have q:=(HasFDerivAt.comp t (g:=fun h=>exp (t•X)*exp (h•X)) (f:=fun s=>s-t) y j).congr_of_eventuallyEq (Eventually.of_forall fun s=>by
  change exp (s•X)=exp (t•X)*exp ((s-t)•X)
  rw[←Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right (s-t)),← add_smul,add_sub_cancel])
 refine q.congr_fderiv ?_
 apply ContinuousLinearMap.ext;intro r;change exp (t•X)*(r•X)=r•(exp (t•X)*X);exact mul_smul_comm r (exp (t•X)) X
lemma z6q (X:Mat3):(exp X).det=Real.exp X.trace:=by
 have J:HasDerivAt (fun s:ℝ=>(exp (s•X)).det) X.trace 0:=by
   have c:HasFDerivAt (fun A:Mat3=>A.det) (fderiv ℝ (fun A:Mat3=>A.det) 1) (1:Mat3) :=(z3w.contDiffAt.differentiableAt i0).hasFDerivAt
   have m:HasDerivAt (fun s:ℝ=>((1:Mat3)+s•X).det)
       ((fderiv ℝ (fun A:Mat3=>A.det) 1) X) 0:=by
     have p:=(((ContinuousLinearMap.id ℝ ℝ).smulRight X).hasFDerivAt (x:=(0:ℝ))).const_add (1:Mat3)
     have l:HasFDerivAt (fun A:Mat3=>A.det) (fderiv ℝ (fun A:Mat3=>A.det) 1)
         ((1:Mat3)+(0:ℝ)•X):=by simpa using c
     have hc:HasDerivAt (fun s:ℝ=>((1:Mat3)+s•X).det) ((fderiv ℝ (fun A:Mat3=>A.det) 1) ((1:ℝ)•X)) 0 :=(HasFDerivAt.comp (0:ℝ) (f:=fun s:ℝ=>(1:Mat3)+s•X) l p).hasDerivAt
     simpa only[one_smul] using hc
   have Q:(fderiv ℝ (fun A:Mat3=>A.det) 1) X=X.trace :=m.unique (z3S X)
   have o:HasDerivAt (fun s:ℝ=>(exp (s•X)).det)
       ((fderiv ℝ (fun A:Mat3=>A.det) 1) X) 0:=by
     have n:=z2M X 0;simp only[zero_smul,NormedSpace.exp_zero,one_mul] at n
     have k:HasFDerivAt (fun A:Mat3=>A.det) (fderiv ℝ (fun A:Mat3=>A.det) 1)
         (exp ((0:ℝ)•X)):=by simpa using c
     have hc:HasDerivAt (fun s:ℝ=>(exp (s•X)).det) ((fderiv ℝ (fun A:Mat3=>A.det) 1) ((1:ℝ)•X)) 0 :=(HasFDerivAt.comp (0:ℝ) (f:=fun s:ℝ=>exp (s•X)) k n).hasDerivAt
     simpa only[one_smul] using hc
   rwa [Q] at o
 have q:∀ t:ℝ,HasDerivAt (fun s:ℝ =>
     Real.exp (-(s*X.trace))*(exp (s•X)).det) 0 t:=fun t=>by
   have a:HasDerivAt (fun s:ℝ=>(exp (s•X)).det)
       ((exp (t•X)).det*X.trace) t:=by
     have g:HasDerivAt (fun y:ℝ => (exp (t•X)).det*(exp (y•X)).det)
         ((exp (t•X)).det*X.trace) (t-t):=by
       rw[sub_self];exact J.const_mul _
     have e:HasDerivAt (fun s:ℝ=>s-t) 1 t:=by
       simpa using (hasDerivAt_id' t).sub_const t
     have hc:HasDerivAt (fun s:ℝ => (exp (t•X)).det*(exp ((s-t)•X)).det)
         ((exp (t•X)).det*X.trace) t:=by
       simpa[Function.comp_def] using HasDerivAt.comp t (h₂ := fun y=>(exp (t•X)).det*(exp (y•X)).det) (h:=fun s=>s-t) g e
     refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
     change (exp (s•X)).det = (exp (t•X)).det*(exp ((s-t)•X)).det;rw[←det_mul,← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right (s-t)),← add_smul,add_sub_cancel]
   have Y:HasDerivAt (fun s:ℝ=>Real.exp (-(s*X.trace)))
       (Real.exp (-(t*X.trace))*(-X.trace)) t:=by
     have b:HasDerivAt (fun s:ℝ => -(s*X.trace)) (-(1*X.trace)) t :=((hasDerivAt_id' t).mul_const X.trace).neg
     rw[one_mul] at b;exact b.exp
   have d:=Y.mul a
   have r:Real.exp (-(t*X.trace))*(-X.trace)*(exp (t•X)).det +
       Real.exp (-(t*X.trace))*((exp (t•X)).det*X.trace)=0:=by ring
   exact r▸d
 have j:=is_const_of_deriv_eq_zero
   (fun t=>(q t).differentiableAt) (fun t=>(q t).deriv) 1 0
 simp only[one_mul,zero_mul,neg_zero,exp_zero,one_smul,zero_smul,NormedSpace.exp_zero,det_one] at j
 calc (exp X).det
     = Real.exp X.trace*(Real.exp (-X.trace)*(exp X).det):=by
         rw[←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
   _=Real.exp X.trace:=by rw[j,mul_one]
lemma zm:ContDiff ℝ (∞:ℕ∞ω) (exp:Mat3→Mat3):=by
 rw[contDiff_iff_contDiffAt];intro X;exact (NormedSpace.exp_analytic X).contDiffAt.of_le le_top
def z7g:OpenPartialHomeomorph Mat3 Mat3 :=ContDiffAt.toOpenPartialHomeomorph (exp:Mat3→Mat3)
  (f':=ContinuousLinearEquiv.refl ℝ Mat3) (a:=0) (n:=(∞:ℕ∞ω))
  zm.contDiffAt
  (hasStrictFDerivAt_exp_zero_of_radius_pos (NormedSpace.expSeries_radius_pos ℝ Mat3)).hasFDerivAt
  (by simp)
def expInvSet:Set Mat3 :={X:Mat3 | IsUnit (fderiv ℝ (exp:Mat3→Mat3) X)}
lemma z5n:IsOpen expInvSet :=Units.isOpen.preimage (zm.continuous_fderiv i0)
def zh:OpenPartialHomeomorph Mat3 Mat3 :=z7g.restrOpen expInvSet z5n
lemma z2U:(0:Mat3)∈zh.source:=by
 refine⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, ?_⟩
 have q:fderiv ℝ (exp:Mat3→Mat3) 0=1 :=(hasStrictFDerivAt_exp_zero_of_radius_pos (NormedSpace.expSeries_radius_pos ℝ Mat3)).hasFDerivAt.fderiv;change IsUnit (fderiv ℝ (exp:Mat3→Mat3) 0);rw[q];exact isUnit_one
lemma z58 (X:Mat3):zh X=exp X:=rfl
lemma z0R:(1:Mat3)∈zh.target:=by
 have h:=zh.map_source z2U
 rwa [z58,NormedSpace.exp_zero] at h
lemma z22:zh.symm 1=0:=by
 have h:=zh.left_inv z2U
 rwa [z58,NormedSpace.exp_zero] at h
lemma z0J:ContDiffOn ℝ (∞:ℕ∞ω) zh.symm zh.target:=by
 intro y hy;have q:zh.symm y∈zh.source:=zh.map_target hy;have J:IsUnit (fderiv ℝ (exp:Mat3→Mat3) (zh.symm y)):=q.2;let u:=J.unit
 let e:Mat3 ≃L[ℝ] Mat3:=ContinuousLinearEquiv.equivOfInverse (u.val:Mat3 →L[ℝ] Mat3)
   (u.inv:Mat3 →L[ℝ] Mat3) (fun x=>congrArg (· x) u.inv_val) (fun x=>congrArg (· x) u.val_inv)
 have Q:(e:Mat3 →L[ℝ] Mat3)=fderiv ℝ (exp:Mat3→Mat3) (zh.symm y):=J.unit_spec
 have j:HasFDerivAt zh (e:Mat3 →L[ℝ] Mat3) (zh.symm y):=by
   rw[Q];exact (zm.contDiffAt.differentiableAt i0).hasFDerivAt
 exact (zh.contDiffAt_symm hy j zm.contDiffAt).contDiffWithinAt
lemma z4d (X:Mat3):(exp X).det=1↔X.trace=0:=by
 rw[z6q,Real.exp_eq_one_iff]
def ze (X:sl3):SL3 :=⟨exp X.1,(z4d X.1).mpr X.2⟩
lemma z5N (A:Mat3):(A-(A.trace/3)•(1:Mat3)).trace=0:=by
 rw[trace_sub,trace_smul,Matrix.trace_one,Fintype.card_fin];simp[smul_eq_mul]
def sl3ProjL:Mat3 →L[ℝ] sl3 :=LinearMap.toContinuousLinearMap
   { toFun:=fun A=>⟨A-(A.trace/3)•(1:Mat3),z5N A⟩
     map_add':=fun A B=>by
       apply zB;dsimp;rw[trace_add,add_div,add_smul];abel
     map_smul':=fun c A=>by
       apply zB;dsimp
       rw[trace_smul,smul_eq_mul,mul_div_assoc,mul_smul,smul_sub] }
lemma z2e {α : Type*}[TopologicalSpace α] {f : α → SL3} (hf:Continuous (fun a=>(f a).val)):Continuous f :=
 z0Q.continuous_iff.mpr hf
lemma zu:ContDiff ℝ (∞:ℕ∞ω) (fun p:Mat3×Mat3=>p.1*p.2) :=isBoundedBilinearMap_mul.contDiff
instance:ContinuousMul SL3 where
 continuous_mul:=z2e
  (zu.continuous.comp ((z0f.comp continuous_fst).prodMk (z0f.comp continuous_snd)))
def z3T (g:SL3):sl3:=sl3ProjL (zh.symm g.1)
lemma z0A {g:SL3}(hg:g.1∈zh.target) : (z3T g).1=zh.symm g.1:=by
 have q:exp (zh.symm g.1)=g.1:=zh.right_inv hg
 have y:(zh.symm g.1).trace=0 :=
  (z4d _).mp (by rw[q];exact g.2)
 change zh.symm g.1-((zh.symm g.1).trace/3)•(1:Mat3)=zh.symm g.1;simp[y]
def z6F (g₀ : SL3) : @OpenPartialHomeomorph SL3 sl3 instTopSL3 PseudoMetricSpace.toUniformSpace.toTopologicalSpace where
 toFun g:=z3T (g₀⁻¹ * g)
 invFun X:=g₀ * ze X
 source:={g:SL3 | (g₀⁻¹ * g).1∈zh.target}
 target:={X:sl3 | X.1∈zh.source}
 map_source' {g} hg:=by
  change (z3T (g₀⁻¹ * g)).1∈zh.source;rw[z0A hg];exact zh.map_target hg
 map_target' {X} hX:=by
  change (g₀⁻¹ * (g₀ * ze X)).1∈zh.target;rw[inv_mul_cancel_left];exact zh.map_source hX
 left_inv' {g} hg:=SL3.ext (by
  change g₀.1*exp (z3T (g₀⁻¹ * g)).1=g.1
  rw[z0A hg,show exp (zh.symm (g₀⁻¹ * g).1)=(g₀⁻¹ * g).1 from
   zh.right_inv hg]
  exact congrArg SL3.val (mul_inv_cancel_left g₀ g))
 right_inv' {X} hX:=by
  apply zB
  have hg:(g₀⁻¹ * (g₀ * ze X)).1∈zh.target:=by
   rw[inv_mul_cancel_left];exact zh.map_source hX
  rw[z0A hg,inv_mul_cancel_left];exact zh.left_inv hX
 open_source:=zh.open_target.preimage
  (z0f.comp (continuous_const.mul continuous_id))
 open_target:=zh.open_source.preimage z3R.subtypeL.continuous
 continuousOn_toFun :=sl3ProjL.continuous.comp_continuousOn (zh.continuousOn_symm.comp (z0f.comp (continuous_const.mul continuous_id)).continuousOn fun _ h=>h)
 continuousOn_invFun :=(continuous_const.mul (z2e (zm.continuous.comp z3R.subtypeL.continuous))).continuousOn
abbrev Mat3N:=Mat3
instance:TopologicalSpace Mat3N:=PseudoMetricSpace.toUniformSpace.toTopologicalSpace
instance : @ChartedSpace sl3 PseudoMetricSpace.toUniformSpace.toTopologicalSpace SL3 instTopSL3 where
 atlas:=Set.range z6F
 chartAt:=z6F
 mem_chart_source g:=by
  change (g⁻¹ * g).1∈zh.target;rw[inv_mul_cancel];exact z0R
 chart_mem_atlas g:=⟨g,rfl⟩
lemma z1D:ContDiff ℝ (∞:ℕ∞ω) sl3ProjL:=sl3ProjL.contDiff
instance:IsManifold zM ∞ SL3 where
 compatible:=by
   rintro _ _ ⟨g₁,rfl⟩ ⟨g₂,rfl⟩;rw[contDiffGroupoid,mem_groupoid_of_pregroupoid];refine⟨?_, ?_⟩
   · intro X hX
     have h1:(g₂⁻¹.1*(g₁.1*exp X.1))∈zh.target:=hX.1.2
     have hmap:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>g₂⁻¹.1*(g₁.1*exp Y.1)):=by
       have hv:ContDiff ℝ (∞:ℕ∞ω) (Subtype.val:sl3→Mat3) :=z3R.subtypeL.contDiff;have he:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>exp Y.1) :=zm.comp hv
       have hm1:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>g₁.1*exp Y.1) :=zu.comp (contDiff_const.prodMk he)
       exact zu.comp (contDiff_const.prodMk hm1)
     have hsymm:ContDiffAt ℝ (∞:ℕ∞ω) zh.symm (g₂⁻¹.1*(g₁.1*exp X.1)) :=(z0J _ h1).contDiffAt (zh.open_target.mem_nhds h1);exact (z1D.contDiffAt.comp X (hsymm.comp X hmap.contDiffAt)).contDiffWithinAt
   · intro X hX
     have h1:(g₁⁻¹.1*(g₂.1*exp X.1))∈zh.target:=hX.1.2
     have hmap:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>g₁⁻¹.1*(g₂.1*exp Y.1)):=by
       have hv:ContDiff ℝ (∞:ℕ∞ω) (Subtype.val:sl3→Mat3) :=z3R.subtypeL.contDiff;have he:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>exp Y.1) :=zm.comp hv
       have hm1:ContDiff ℝ (∞:ℕ∞ω) (fun Y:sl3=>g₂.1*exp Y.1) :=zu.comp (contDiff_const.prodMk he)
       exact zu.comp (contDiff_const.prodMk hm1)
     have hsymm:ContDiffAt ℝ (∞:ℕ∞ω) zh.symm (g₁⁻¹.1*(g₂.1*exp X.1)) :=(z0J _ h1).contDiffAt (zh.open_target.mem_nhds h1);exact (z1D.contDiffAt.comp X (hsymm.comp X hmap.contDiffAt)).contDiffWithinAt
def z6:Mat3 ≃L[ℝ] (Fin 3→Fin 3→ℝ) :=LinearEquiv.toContinuousLinearEquiv
   { toFun:=fun A i j=>A i j
     invFun:=fun f=>Matrix.of f
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
lemma z0l : ContMDiff zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) ∞ (fun g:SL3=>z6 g.val):=by
 intro g;rw[contMDiffAt_iff];refine⟨(z6.continuous.comp z0f).continuousAt, ?_⟩
 have q:ContDiff ℝ (∞:ℕ∞ω) (fun X:sl3=>z6 (g.1*exp X.1)) :=z6.contDiff.comp
   (zu.comp (contDiff_const.prodMk (zm.comp z3R.subtypeL.contDiff)))
 exact q.contDiffAt.contDiffWithinAt
lemma z0O {M:Type*}[TopologicalSpace M] {EM:Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {f:M→SL3} (hf:ContMDiff 𝓘(ℝ,EM) 𝓘(ℝ,Fin 3→Fin 3→ℝ) ∞ (fun m=>z6 (f m).val)) : ContMDiff 𝓘(ℝ,EM) zM ∞ f:=by
 intro m
 have j:ContinuousAt f m:=by
  exact z0Q.continuousAt_iff.mpr
   (ContinuousAt.comp (g:=z6.symm) z6.symm.continuous.continuousAt (hf m).continuousAt)
 rw[contMDiffAt_iff];refine⟨j, ?_⟩
 have Q:ContMDiffAt 𝓘(ℝ,EM) 𝓘(ℝ,Fin 3→Fin 3→ℝ) ∞
   (fun m'=>z6 ((f m)⁻¹.1*(f m').1)) m:=by
  have a:ContDiff ℝ (∞:ℕ∞ω) (fun y:Fin 3→Fin 3→ℝ => z6 ((f m)⁻¹.1*z6.symm y)) :=z6.contDiff.comp (zu.comp (contDiff_const.prodMk z6.symm.contDiff))
  exact a.contDiffAt.contMDiffAt.comp m (hf m)
 have Y:(f m)⁻¹.1*(f m).1∈zh.target:=by
  change ((f m)⁻¹ * f m).1∈zh.target;rw[inv_mul_cancel];exact z0R
 have J:ContDiffAt ℝ (∞:ℕ∞ω) (fun y:Fin 3→Fin 3→ℝ=>sl3ProjL (zh.symm (z6.symm y)))
   (z6 ((f m)⁻¹.1*(f m).1)):=by
  have c:ContDiffAt ℝ (∞:ℕ∞ω) zh.symm (z6.symm (z6 ((f m)⁻¹.1*(f m).1))) :=(z0J _ Y).contDiffAt (zh.open_target.mem_nhds Y)
  have b:ContDiffAt ℝ (∞:ℕ∞ω) (fun y=>zh.symm (z6.symm y))
    (z6 ((f m)⁻¹.1*(f m).1)) :=
   ContDiffAt.comp (z6 ((f m)⁻¹.1*(f m).1)) c z6.symm.contDiff.contDiffAt
  exact ContDiffAt.comp (z6 ((f m)⁻¹.1*(f m).1)) z1D.contDiffAt b
 have q:ContMDiffAt 𝓘(ℝ,EM) zM ∞
   ((fun y=>sl3ProjL (zh.symm (z6.symm y)))∘fun m'=>z6 ((f m)⁻¹.1*(f m').1)) m :=
  J.contMDiffAt.comp m Q
 exact (contMDiffAt_iff.mp q).2
lemma z4V:ContDiff ℝ (∞:ℕ∞ω) (fun A:Mat3=>A.adjugate):=by
 refine z4I fun i j => ?_
 have q:∀ A:Mat3,A.adjugate = !![A 1 1*A 2 2-A 1 2*A 2 1,A 0 2*A 2 1-A 0 1*A 2 2,A 0 1*A 1 2-A 0 2*A 1 1; A 1 2*A 2 0-A 1 0*A 2 2,A 0 0*A 2 2-A 0 2*A 2 0,A 0 2*A 1 0-A 0 0*A 1 2;
        A 1 0*A 2 1-A 1 1*A 2 0,A 0 1*A 2 0-A 0 0*A 2 1,A 0 0*A 1 1-A 0 1*A 1 0]:=by
   intro A;ext a b;fin_cases a<;>fin_cases b<;>simp[Matrix.adjugate_fin_three]<;>ring
 simp_rw[q];have e:=z2Z
 fin_cases i<;>fin_cases j <;> exact ((e _ _).mul (e _ _)).sub ((e _ _).mul (e _ _))
instance:LieGroup zM ∞ SL3 where
 contMDiff_mul:=by
  intro p;rw[contMDiffAt_iff];refine⟨continuous_mul.continuousAt, ?_⟩
  have h1:((p.1*p.2)⁻¹.1*((p.1.1*exp (0:sl3).1) *
    (p.2.1*exp (0:sl3).1)))∈zh.target:=by
   have hz:(0:sl3).1=0:=rfl;rw[hz,NormedSpace.exp_zero,Matrix.mul_one,Matrix.mul_one];change ((p.1*p.2)⁻¹ * (p.1*p.2)).1∈zh.target;rw[inv_mul_cancel];exact z0R
  have hmap:ContDiff ℝ (∞:ℕ∞ω) (fun q:sl3×sl3 =>
    (p.1*p.2)⁻¹.1*((p.1.1*exp q.1.1)*(p.2.1*exp q.2.1))):=by
   have he1:ContDiff ℝ (∞:ℕ∞ω) (fun q:sl3×sl3=>p.1.1*exp q.1.1) :=zu.comp (contDiff_const.prodMk (zm.comp (z3R.subtypeL.contDiff.comp contDiff_fst)))
   have he2:ContDiff ℝ (∞:ℕ∞ω) (fun q:sl3×sl3=>p.2.1*exp q.2.1) :=zu.comp (contDiff_const.prodMk (zm.comp (z3R.subtypeL.contDiff.comp contDiff_snd)))
   exact zu.comp (contDiff_const.prodMk (zu.comp (he1.prodMk he2)))
  have hpt:(chartAt (ModelProd sl3 sl3) p) p=((0:sl3),(0:sl3)) :=Prod.ext
    (zB (by change (z3T (p.1⁻¹ * p.1)).1=0;rw[inv_mul_cancel,z0A z0R];exact z22))
    (zB (by change (z3T (p.2⁻¹ * p.2)).1=0;rw[inv_mul_cancel,z0A z0R];exact z22))
  have hsymm:ContDiffAt ℝ (∞:ℕ∞ω) zh.symm
    ((p.1*p.2)⁻¹.1*((p.1.1*exp (0:sl3).1) * (p.2.1*exp (0:sl3).1))) :=
   (z0J _ h1).contDiffAt (zh.open_target.mem_nhds h1)
  have hfull:ContDiffAt ℝ (∞:ℕ∞ω) (fun q:sl3×sl3 => sl3ProjL (zh.symm ((p.1*p.2)⁻¹.1 * ((p.1.1*exp q.1.1)*(p.2.1*exp q.2.1))))) (0,0) :=z1D.contDiffAt.comp (0,0) (hsymm.comp (0,0) hmap.contDiffAt)
  have hpt':(extChartAt (zM.prod zM) p) p=((0:sl3),(0:sl3)):=hpt;rw[hpt'];exact hfull.contDiffWithinAt
 contMDiff_inv:=by
  refine z0O ?_
  have hi:ContDiff ℝ (∞:ℕ∞ω)
    (fun y:Fin 3→Fin 3→ℝ=>z6 (z6.symm y).adjugate) :=
   z6.contDiff.comp (z4V.comp z6.symm.contDiff)
  exact fun g=>hi.contDiffAt.contMDiffAt.comp g (z0l g)
local instance:LieGroup zM (minSmoothness ℝ 3) SL3 :=LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.mpr (le_top:(3:ℕ∞) ≤ ⊤)))
instance:SecondCountableTopology SL3 :=(z6.toHomeomorph.isInducing.comp z0Q).secondCountableTopology
def z5 (i j:Fin 3) (hij:i≠j) (t:ℝ):SL3 :=⟨transvection i j t,det_transvection_of_ne i j hij t⟩
lemma z59 (i j:Fin 3) (hij:i≠j) (t:ℝ) : Joined (1:SL3) (z5 i j hij t):=by
 refine ⟨{ toFun:=fun s:unitInterval=>z5 i j hij ((s:ℝ)*t)
           continuous_toFun:=by
             refine z2e ?_
             have q:(fun s:unitInterval=>(z5 i j hij ((s:ℝ)*t)).val) = (fun s:unitInterval=>(1:Mat3)+((s:ℝ)*t)•Matrix.single i j (1:ℝ)):=by
               funext s;ext a b;simp[z5,transvection,Matrix.single_apply]
             rw[q]
             exact continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const) }, ?_, ?_⟩
 · apply SL3.ext;simp[z5,transvection,z1r]
 · apply SL3.ext;simp[z5,transvection]
lemma z4l {g₁ g₂ h₁ h₂ : SL3}(hA:Joined g₁ g₂) (hB:Joined h₁ h₂) : Joined (g₁ * h₁) (g₂ * h₂):=by
 refine⟨⟨fun s=>hA.somePath s*hB.somePath s,hA.somePath.continuous.mul hB.somePath.continuous⟩, ?_, ?_⟩
 · change hA.somePath 0*hB.somePath 0=g₁ * h₁;simp
 · change hA.somePath 1*hB.somePath 1=g₂ * h₂;simp
lemma z1L : ∀ g∈Subgroup.closure {x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t},Joined (1:SL3) g:=by
 intro g hg
 refine Subgroup.closure_induction (fun x hx => ?_) (Joined.refl 1)
  (fun a b _ _ ha hb=>by simpa using z4l ha hb)
  (fun a _ ha=>by
   have:=z4l (Joined.refl a⁻¹) ha.symm
   simpa using this) hg
 obtain⟨i,j,hij,t,rfl⟩:=hx;exact z59 i j hij t
lemma z0r (i j:Fin 3) (t:ℝ) (A:Mat3) (r c:Fin 3) : (Matrix.single i j t*A) r c=if r=i then t*A j c else 0:=by
 simp only[mul_apply,Matrix.single_apply,ite_mul,zero_mul]
 by_cases h:r=i
 · subst h;simp
 · simp[Ne.symm h,h]
lemma z2v (A:Mat3) (i j:Fin 3) (t:ℝ) (r c:Fin 3) : (A*Matrix.single i j t) r c=if c=j then A r i*t else 0:=by
 simp only[mul_apply,Matrix.single_apply,mul_ite,mul_zero]
 by_cases h:c=j
 · subst h;simp
 · simp[Ne.symm h,h]
lemma z3E (a b:ℝ) (ha:a≠0) (hb:b≠0) :
  (⟨diagonal ![a,b,(a*b)⁻¹],by rw[z11];field_simp⟩:SL3) ∈
   Subgroup.closure {x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t}:=by
 let S:=Subgroup.closure {x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t};have q:∀(i j:Fin 3) (hij:i≠j) (t:ℝ),z5 i j hij t∈S:=fun i j hij t => Subgroup.subset_closure ⟨i,j,hij,t,rfl⟩
 have y:∀(i j:Fin 3) (t:ℝ) (A:Mat3),(transvection i j t*A)=Matrix.of fun r c=>A r c+(if r=i then t*A j c else 0):=by
  intro i j t A;ext r c
  simp[transvection,Matrix.add_mul,z0r]
 have Y:(⟨diagonal ![a,1,a⁻¹],by rw[z11];field_simp⟩:SL3)∈S:=by
  have J:=f02
  have hprod:z5 2 0 J.symm (a⁻¹ - 1)*(z5 0 2 J 1 * (z5 2 0 J.symm (a-1)*z5 0 2 J (-a⁻¹))) =
    ⟨diagonal ![a,1,a⁻¹],by rw[z11];field_simp⟩:=by
   apply SL3.ext;ext i j
   simp only[zd,z5,y,of_apply]
   fin_cases i<;>fin_cases j <;> (dsimp only[z5,zd,transvection];simp only[diagonal_apply,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte,isValue];first | done | rfl | (field_simp;try ring) | ring)
  rw[←hprod];exact S.mul_mem (q _ _ _ _) (S.mul_mem (q _ _ _ _) (S.mul_mem (q _ _ _ _) (q _ _ _ _)))
 have d:(⟨diagonal ![1,b,b⁻¹],by rw[z11];field_simp⟩:SL3)∈S:=by
  have Q:=f12
  have hprod:z5 2 1 Q.symm (b⁻¹ - 1)*(z5 1 2 Q 1 * (z5 2 1 Q.symm (b-1)*z5 1 2 Q (-b⁻¹))) =
    ⟨diagonal ![1,b,b⁻¹],by rw[z11];field_simp⟩:=by
   apply SL3.ext;ext i j
   simp only[zd,z5,y,of_apply]
   fin_cases i<;>fin_cases j <;> (dsimp only[z5,zd,transvection];simp only[diagonal_apply,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte,isValue];first | done | rfl | (field_simp;try ring) | ring)
  rw[←hprod];exact S.mul_mem (q _ _ _ _) (S.mul_mem (q _ _ _ _) (S.mul_mem (q _ _ _ _) (q _ _ _ _)))
 convert S.mul_mem Y d using 1
 apply SL3.ext;ext i j
 change diagonal ![a,b,(a*b)⁻¹] i j = (diagonal ![a,1,a⁻¹]*diagonal ![1,b,b⁻¹]) i j;rw[Matrix.diagonal_mul_diagonal]
 fin_cases i<;>fin_cases j<;>(dsimp only[zd];simp only[diagonal_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq, ↓reduceIte];first | done | rfl | ring)
lemma z0U :
   Subgroup.closure {x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t} = ⊤ := by
 let S:=Subgroup.closure {x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t};have q:∀(i j:Fin 3) (hij:i≠j) (t:ℝ),z5 i j hij t∈S:=fun i j hij t => Subgroup.subset_closure ⟨i,j,hij,t,rfl⟩
 rw[eq_top_iff];intro g _
 suffices h00:∀ h:SL3,h.1 0 0≠0→h∈S by
   by_cases h0:g.1 0 0≠0
   · exact h00 g h0
   push Not at h0
   by_cases h1:g.1 1 0≠0
   · have ht:=q 0 1 f01 1
     have hg':(z5 0 1 f01 1*g).1 0 0≠0:=by
       simp[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply,h0,h1]
     have:=S.mul_mem (S.inv_mem ht) (h00 _ hg')
     rwa [inv_mul_cancel_left] at this
   push Not at h1
   have h2:g.1 2 0≠0:=by
     intro h2;have hdet:g.1.det=1:=g.2;simp[det_fin_three,h0,h1,h2] at hdet
   have ht:=q 0 2 f02 1
   have hg':(z5 0 2 f02 1*g).1 0 0≠0:=by
     simp[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply,h0,h2]
   have:=S.mul_mem (S.inv_mem ht) (h00 _ hg')
   rwa [inv_mul_cancel_left] at this
 intro h hh0
 let f:=z5 2 0 f02.symm (-h.1 2 0/h.1 0 0) *
           z5 1 0 f01.symm (-h.1 1 0/h.1 0 0)
 let c:=z5 0 1 f01 (-h.1 0 1/h.1 0 0) *
           z5 0 2 f02 (-h.1 0 2/h.1 0 0)
 let h1:=f*h*c;have o:f∈S:=S.mul_mem (q _ _ _ _) (q _ _ _ _);have n:c∈S:=S.mul_mem (q _ _ _ _) (q _ _ _ _)
 suffices hh1:h1∈S by
   have:=S.mul_mem (S.mul_mem (S.inv_mem o) hh1) (S.inv_mem n);simpa[h1,mul_assoc] using this
 have a:h1.1 0 0=h.1 0 0:=by
   simp[h1,f,c,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply]
 have Y:h1.1 1 0=0:=by
   simp[h1,f,c,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply];field_simp;ring
 have J:h1.1 2 0=0:=by
   simp[h1,f,c,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply];field_simp;ring
 have y:h1.1 0 1=0:=by
   simp[h1,f,c,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply];field_simp;ring
 have Q:h1.1 0 2=0:=by
   simp[h1,f,c,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply];field_simp;ring
 suffices h11s:∀ k:SL3,k.1 0 0≠0→k.1 1 0=0→k.1 2 0=0 →
     k.1 0 1=0→k.1 0 2=0→k.1 1 1≠0→k∈S by
   by_cases hk:h1.1 1 1≠0
   · exact h11s h1 (a▸hh0) Y J y Q hk
   push Not at hk
   have h21:h1.1 2 1≠0:=by
     intro h21;have hdet:h1.1.det=1:=h1.2;simp[det_fin_three,y,Q,hk,h21] at hdet
   let k:=z5 1 2 f12 1*h1
   have d:k∈S:=h11s k
     (by simpa[k,zd,z5,transvection,Matrix.add_mul,a] using hh0)
     (by simp[k,zd,z5,transvection,Matrix.add_mul,Y,J])
     (by simp[k,zd,z5,transvection,Matrix.add_mul,J])
     (by simp[k,zd,z5,transvection,Matrix.add_mul,y])
     (by simp[k,zd,z5,transvection,Matrix.add_mul,Q])
     (by simpa[k,zd,z5,transvection,Matrix.add_mul,z0r,hk] using h21)
   have:=S.mul_mem (S.inv_mem (q 1 2 f12 1)) d;simpa[k] using this
 intro k hk00 hk10 hk20 hk01 hk02 hk11;let L2:=z5 2 1 f12.symm (-k.1 2 1/k.1 1 1);let b:=z5 1 2 f12 (-k.1 1 2/k.1 1 1)
 have e:L2*k*b=⟨diagonal ![k.1 0 0,k.1 1 1,(k.1 0 0*k.1 1 1)⁻¹],
     by rw[z11];field_simp⟩:=by
   have s:(L2*k*b).1=diagonal ![k.1 0 0,k.1 1 1,(L2*k*b).1 2 2]:=by
     ext i j
     fin_cases i<;>fin_cases j <;> simp[L2,b,zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply,diagonal,hk10,hk20,hk01,hk02]<;>field_simp<;>ring
   have hdet:k.1 0 0*k.1 1 1*(L2*k*b).1 2 2=1:=by
     have h2:(L2*k*b).1.det=1:=(L2*k*b).2;rw[s,z11] at h2;exact h2
   have r:(L2*k*b).1 2 2=(k.1 0 0*k.1 1 1)⁻¹ :=eq_inv_of_mul_eq_one_right hdet;apply SL3.ext;rw[s,r]
 have l:L2*k*b∈S:=e▸z3E _ _ hk00 hk11;have p:L2∈S:=q 2 1 f12.symm _;have m:b∈S:=q 1 2 f12 _;have:=S.mul_mem (S.mul_mem (S.inv_mem p) l) (S.inv_mem m);simpa[L2,b,mul_assoc] using this
instance:ConnectedSpace SL3:=by
 have:PathConnectedSpace SL3 :=PathConnectedSpace.mk ⟨1⟩ fun x y => (z1L x (z0U▸Subgroup.mem_top x)).symm.trans
    (z1L y (z0U▸Subgroup.mem_top y))
 infer_instance
lemma z5a:Finite (Subgroup.center SL3):=by
 have k:Subsingleton (Subgroup.center SL3):=⟨by
  rintro⟨g,hg⟩ ⟨h,hh⟩
  suffices ∀ x:SL3,x∈Subgroup.center SL3→x=1 by
   apply zB;change g=h;rw[this g hg,this h hh]
  intro x hx;rw[Subgroup.mem_center_iff] at hx;have q:∀(i j:Fin 3) (hij:i≠j),(z5 i j hij 1*x).1=(x*z5 i j hij 1).1:=fun i j hij => congrArg SL3.val (hx (z5 i j hij 1))
  have y:=q 0 1 f01;have e:=q 0 2 f02;have Q:=q 1 0 f01.symm;have f:=q 1 2 f12
  have Y:x.1 1 0=0:=by
   have:=congr_fun (congr_fun y 0) 0;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have d:x.1 2 0=0:=by
   have:=congr_fun (congr_fun e 0) 0;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have b:x.1 0 1=0:=by
   have:=congr_fun (congr_fun Q 1) 1;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have J:x.1 2 1=0:=by
   have:=congr_fun (congr_fun f 1) 1;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have c:x.1 1 2=0:=by
   have:=congr_fun (congr_fun y 0) 2;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have a:x.1 0 2=0:=by
   have:=congr_fun (congr_fun Q 1) 2;simpa[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] using this
  have m:x.1 1 1=x.1 0 0:=by
   have:=congr_fun (congr_fun y 0) 1;simp[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] at this;linarith
  have l:x.1 2 2=x.1 0 0:=by
   have:=congr_fun (congr_fun e 0) 2;simp[zd,z5,transvection,mul_apply,sum_univ_three,Matrix.single_apply] at this;linarith
  have o:x.1 0 0^3=1:=by
   have p:x.1.det=1:=x.2;simp[det_fin_three,b,a,Y,c,d,J,m,l] at p;linarith
  have n:x.1 0 0=1:=by
   nlinarith [sq_nonneg (x.1 0 0+1/2)]
  apply SL3.ext;ext i j
  fin_cases i<;>fin_cases j <;> simp[z1r,b,a,Y,c,d,J,m,l,n]⟩
 infer_instance
lemma z0X:(chartAt sl3 (1:SL3)) 1=0:=by
 apply zB
 change (z3T ((1:SL3)⁻¹ * 1)).1=0;rw[inv_one,one_mul,z0A z0R];exact z22
lemma z0m:(0:sl3)∈(chartAt sl3 (1:SL3)).target :=z0X▸(chartAt sl3 (1:SL3)).map_source (mem_chart_source sl3 1)
lemma z0B:(chartAt sl3 (1:SL3)).symm 0=1:=by
 rw[←z0X,(chartAt sl3 (1:SL3)).left_inv (mem_chart_source sl3 1)]
def zq (u:GroupLieAlgebra zM SL3) (x:sl3):sl3 :=(mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x))
  (mulInvariantVectorField (I:=zM) u ((chartAt sl3 (1:SL3)).symm x))
lemma z5O (u:GroupLieAlgebra zM SL3) : zq u 0=(mfderiv zM zM (chartAt sl3 (1:SL3)) 1 u:sl3):=by
 have:∀(g₀ : SL3),g₀ = 1 → ((mfderiv zM zM (chartAt sl3 (1:SL3)) g₀) (mulInvariantVectorField (I:=zM) u g₀):sl3) = ((mfderiv zM zM (chartAt sl3 (1:SL3)) 1) u:sl3):=by
  rintro _ rfl;dsimp only[mulInvariantVectorField];rw[show (fun x:SL3=>(1:SL3)*x)=id from funext one_mul,mfderiv_id];rfl
 exact this _ z0B
lemma z1s {x:sl3}(hx:x∈(chartAt sl3 (1:SL3)).target) : (mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)).comp (mfderiv zM zM (chartAt sl3 (1:SL3)).symm x)=ContinuousLinearMap.id ℝ _ ∧ (mfderiv zM zM (chartAt sl3 (1:SL3)).symm x).comp (mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)) = ContinuousLinearMap.id ℝ _:=by
 have b:(chartAt sl3 (1:SL3)).symm x∈(chartAt sl3 (1:SL3)).source :=(chartAt sl3 (1:SL3)).map_target hx;have q:MDifferentiableAt zM zM (chartAt sl3 (1:SL3)).symm x :=((contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) x hx).contMDiffAt ((chartAt sl3 (1:SL3)).open_target.mem_nhds hx)).mdifferentiableAt i0
 have a:MDifferentiableAt zM zM (chartAt sl3 (1:SL3))
     ((chartAt sl3 (1:SL3)).symm x) :=
   mdifferentiableAt_atlas (chart_mem_atlas sl3 1) b
 refine⟨?_, ?_⟩
 · rw[←mfderiv_comp (I:=zM) (I':=zM) (I'':=zM) x a q]
   have J:(chartAt sl3 (1:SL3))∘(chartAt sl3 (1:SL3)).symm =ᶠ[𝓝 x] id :=Filter.mem_of_superset ((chartAt sl3 (1:SL3)).open_target.mem_nhds hx)
       fun y hy=>(chartAt sl3 (1:SL3)).right_inv hy
   exact J.mfderiv_eq.trans mfderiv_id
 · have Y:=(chartAt sl3 (1:SL3)).right_inv hx
   have j:MDifferentiableAt zM zM (chartAt sl3 (1:SL3)).symm
       ((chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)):=Y.symm▸q
   have d:=mfderiv_comp (I:=zM) (I':=zM) (I'':=zM)
     ((chartAt sl3 (1:SL3)).symm x) j a
   have Q:(chartAt sl3 (1:SL3)).symm∘(chartAt sl3 (1:SL3)) =ᶠ[𝓝 ((chartAt sl3 (1:SL3)).symm x)] id :=Filter.mem_of_superset ((chartAt sl3 (1:SL3)).open_source.mem_nhds b)
       fun g hg=>(chartAt sl3 (1:SL3)).left_inv hg
   rw[Q.mfderiv_eq,mfderiv_id] at d
   ext z
   have e:(mfderiv zM zM (chartAt sl3 (1:SL3)).symm ((chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)) (mfderiv zM zM (chartAt sl3 (1:SL3))
         ((chartAt sl3 (1:SL3)).symm x) z):sl3)=z:=congrArg (· z) d.symm
   have c:∀ y₀ : sl3,y₀ = x → (mfderiv zM zM (chartAt sl3 (1:SL3)).symm y₀
         (show TangentSpace zM y₀ from
           (mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x) z:sl3)):sl3)=z →
       (mfderiv zM zM (chartAt sl3 (1:SL3)).symm x
         (show TangentSpace zM x from
           (mfderiv zM zM (chartAt sl3 (1:SL3))
             ((chartAt sl3 (1:SL3)).symm x) z:sl3)):sl3)=z:=by
     rintro _ rfl h;exact h
   exact c _ Y e
lemma z32 (u:GroupLieAlgebra zM SL3) : DifferentiableAt ℝ (zq u) 0:=by
 have G:=z0X;have l:=z0m;have q:=z0B;have Q:(chartAt sl3 (1:SL3)).target ∈ 𝓝 (0:sl3) :=(chartAt sl3 (1:SL3)).open_target.mem_nhds l;let u₀ : sl3:=(mfderiv zM zM (chartAt sl3 (1:SL3)) 1) u
 have t:(mfderiv zM zM (chartAt sl3 (1:SL3)).symm 0 u₀ : sl3)=(u:sl3):=by
   have ⟨_,h2⟩:=z1s l
   have C:∀ g₀ : SL3,g₀ = 1 → (mfderiv zM zM (chartAt sl3 (1:SL3)).symm 0 (mfderiv zM zM (chartAt sl3 (1:SL3)) g₀
           (show TangentSpace zM g₀ from (u:sl3))):sl3)=(u:sl3) →
       (mfderiv zM zM (chartAt sl3 (1:SL3)).symm 0 u₀ : sl3)=(u:sl3):=by
     rintro _ rfl h;exact h
   exact C _ q (congrArg (· (show TangentSpace zM _ from (u:sl3))) h2)
 have b:zq u =ᶠ[𝓝 (0:sl3)]
     fun x=>fderiv ℝ (fun y:sl3 =>
       (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x*(chartAt sl3 (1:SL3)).symm y)) 0 u₀ := by
   refine Filter.mem_of_superset Q fun x hx => ?_
   have F:=(chartAt sl3 (1:SL3)).map_target hx
   have A:MDifferentiableAt zM zM (chartAt sl3 (1:SL3))
       ((chartAt sl3 (1:SL3)).symm x) :=
     mdifferentiableAt_atlas (I:=zM) (chart_mem_atlas sl3 1) F
   have o:=((contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) 0 l).contMDiffAt Q).mdifferentiableAt i0
   have v:MDifferentiableAt zM zM
       (fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h) 1 :=
     (((contMDiffAt_const (c:=(chartAt sl3 (1:SL3)).symm x)).mul contMDiffAt_id : ContMDiffAt zM zM ∞ (fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h) 1).mdifferentiableAt i0)
   have Y:MDifferentiableAt zM zM
       (fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h) ((chartAt sl3 (1:SL3)).symm 0) :=
     q.symm▸v
   have s:MDifferentiableAt zM zM (chartAt sl3 (1:SL3))
       ((chartAt sl3 (1:SL3)).symm x*(chartAt sl3 (1:SL3)).symm 0):=by
     rw[q,mul_one];exact A
   have k:=mfderiv_comp (I:=zM) (I':=zM) (I'':=zM) (0:sl3)
     (g:=chartAt sl3 (1:SL3))
     (f:=(fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h)∘(chartAt sl3 (1:SL3)).symm)
     s (Y.comp 0 o)
   have e:=mfderiv_comp (I:=zM) (I':=zM) (I'':=zM) (0:sl3)
     (g:=fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h)
     (f:=(chartAt sl3 (1:SL3)).symm) Y o
   have H:fderiv ℝ (fun y:sl3 => (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x*(chartAt sl3 (1:SL3)).symm y)) 0 u₀ = (mfderiv zM zM ((chartAt sl3 (1:SL3)) ∘
         ((fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h)∘(chartAt sl3 (1:SL3)).symm)) 0 u₀ : sl3):=by
     rw[←mfderiv_eq_fderiv];rfl
   refine Eq.symm (H.trans ((congrArg (· u₀) k).trans
     ((congrArg (fun z=>(mfderiv zM zM (chartAt sl3 (1:SL3)) _ z:sl3))
       (congrArg (· u₀) e)).trans ?_)))
   have r:∀(g₀ : SL3),g₀ = 1→∀ w₀ : TangentSpace zM g₀,(w₀ : sl3)=(u:sl3) → ((mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x*g₀)) ((mfderiv zM zM (fun h:SL3=>(chartAt sl3 (1:SL3)).symm x*h) g₀) w₀):sl3) = zq u x:=by
     rintro _ rfl w₀ hw₀;rw[show w₀ = u from hw₀]
     have E:∀(g₁ : SL3),g₁ = (chartAt sl3 (1:SL3)).symm x → ∀ z₁ : TangentSpace zM g₁,(z₁ : sl3)=(mulInvariantVectorField (I:=zM) u ((chartAt sl3 (1:SL3)).symm x):sl3) → (mfderiv zM zM (chartAt sl3 (1:SL3)) g₁ z₁ : sl3)=zq u x:=by
       rintro _ rfl z₁ hz₁;exact congrArg _ hz₁
     exact E _ (mul_one _) _ rfl
   exact r _ q _ t
 have j:ContDiffAt ℝ (∞:ℕ∞ω) (fun p:sl3×sl3 =>
     (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm p.1*(chartAt sl3 (1:SL3)).symm p.2)) (0,0):=by
   have D:ContMDiffAt zM zM ∞ (chartAt sl3 (1:SL3))
       ((chartAt sl3 (1:SL3)).symm 0*(chartAt sl3 (1:SL3)).symm 0):=by
     rw[q,mul_one]
     exact contMDiffAt_of_mem_maximalAtlas
       (IsManifold.chart_mem_maximalAtlas (I:=zM) 1) (mem_chart_source sl3 1)
   have a:ContMDiffAt zM zM ∞ (chartAt sl3 (1:SL3)).symm 0 :=(contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) 0 l).contMDiffAt Q;exact contMDiffAt_iff_contDiffAt.mp (D.comp (0,0) ((a.comp (0,0) contDiffAt_fst.contMDiffAt).mul (a.comp (0,0) contDiffAt_snd.contMDiffAt)))
 have B:ContDiffAt ℝ (∞:ℕ∞ω) (fun x:sl3 => fderiv ℝ (fun p:sl3×sl3 => (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm p.1*(chartAt sl3 (1:SL3)).symm p.2)) (x,0)) 0 :=ContDiffAt.comp (f:=fun x:sl3=>(x,(0:sl3))) 0
     (j.fderiv_right (m:=(∞:ℕ∞ω)) (by rfl))
     (contDiffAt_id.prodMk (contDiffAt_const (c:=(0:sl3))))
 have J:ContDiffAt ℝ (∞:ℕ∞ω) (fun x:sl3 => fderiv ℝ (fun y:sl3 =>
       (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x*(chartAt sl3 (1:SL3)).symm y)) 0 u₀) 0:=by
   refine (B.clm_apply (contDiffAt_const (c:=((0:sl3),u₀)))).congr_of_eventuallyEq ?_
   have d:=((j.of_le (show (1:ℕ∞ω)≤∞ from WithTop.coe_le_coe.mpr le_top)).eventually (fun h=>nomatch h)).mono
     fun p hp=>hp.differentiableAt one_ne_zero
   exact Filter.mem_of_superset ((continuousAt_id.prodMk continuousAt_const).eventually d)
     fun x hdx=>by
       have K:=HasFDerivAt.comp (f:=fun y:sl3=>(x,y)) (0:sl3) hdx.hasFDerivAt
         (hasFDerivAt_prodMk_right x (0:sl3))
       exact congrArg (fun L:sl3 →L[ℝ] sl3=>L u₀) K.fderiv
 exact (J.differentiableAt i0).congr_of_eventuallyEq b
lemma z4W (v w:GroupLieAlgebra zM SL3) : (mfderiv zM zM (chartAt sl3 (1:SL3)) 1 ⁅v,w⁆ : sl3) = fderiv ℝ (zq w) 0 (zq v 0) - fderiv ℝ (zq v) 0 (zq w 0):=by
 have k:=z0X;have a:=z0m;have Y:=z0B;have J:(chartAt sl3 (1:SL3)).target ∈ 𝓝 (0:sl3) :=(chartAt sl3 (1:SL3)).open_target.mem_nhds a
 have j:∀ Z:(y:sl3)→TangentSpace zM y,((mfderiv zM zM (chartAt sl3 (1:SL3)) 1) (VectorField.mpullback zM zM (chartAt sl3 (1:SL3)) Z 1):sl3) =
     (Z ((chartAt sl3 (1:SL3)) 1):sl3):=fun Z=>by
   have ⟨h1,h2⟩:=z1s a
   let f:=ContinuousLinearEquiv.equivOfInverse
     (mfderiv zM zM (chartAt sl3 (1:SL3)).symm 0)
     (mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm 0))
     (fun y=>congrArg (· y) h1) (fun y=>congrArg (· y) h2)
   have Q:∀ y:TangentSpace zM (0:sl3),(f.symm (ContinuousLinearMap.inverse f.symm.toContinuousLinearMap y):sl3)=(y:sl3) :=
     fun y=>by rw[ContinuousLinearMap.inverse_equiv];exact f.symm.apply_symm_apply y
   have d:∀ g₀ : SL3,g₀ = 1 → ((mfderiv zM zM (chartAt sl3 (1:SL3)) g₀) (ContinuousLinearMap.inverse (mfderiv zM zM (chartAt sl3 (1:SL3)) g₀) (Z ((chartAt sl3 (1:SL3)) 1):sl3)):sl3)=(Z ((chartAt sl3 (1:SL3)) 1):sl3) → ((mfderiv zM zM (chartAt sl3 (1:SL3)) 1) (ContinuousLinearMap.inverse (mfderiv zM zM (chartAt sl3 (1:SL3)) 1)
           (Z ((chartAt sl3 (1:SL3)) 1))):sl3)=(Z ((chartAt sl3 (1:SL3)) 1):sl3):=by
     rintro _ rfl h;exact h
   exact d _ Y (Q _)
 have q:∀ u:GroupLieAlgebra zM SL3,(fun x:sl3=>(VectorField.mpullback zM zM (chartAt sl3 (1:SL3)).symm (mulInvariantVectorField (I:=zM) u) x:sl3)) =ᶠ[𝓝 (0:sl3)] zq u :=
   fun u=>Filter.mem_of_superset J fun x hx=>by
     have ⟨h1,h2⟩:=z1s hx
     let e:=ContinuousLinearEquiv.equivOfInverse
       (mfderiv zM zM (chartAt sl3 (1:SL3)).symm x)
       (mfderiv zM zM (chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x))
       (fun y=>congrArg (· y) h1) (fun y=>congrArg (· y) h2)
     exact congrArg (· (mulInvariantVectorField (I:=zM) u _))
       (ContinuousLinearMap.inverse_equiv e)
 rw[GroupLieAlgebra.bracket_def,VectorField.mlieBracket,VectorField.mlieBracketWithin_def];simp only[extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,Set.univ_inter,Function.id_comp,Function.comp_id,Set.preimage_univ,VectorField.mpullbackWithin_univ];refine (j _).trans ?_
 let m:sl3→sl3:=fun x =>
   (VectorField.mpullback zM zM (chartAt sl3 (1:SL3)).symm (mulInvariantVectorField (I:=zM) v) x:sl3)
 let l:sl3→sl3:=fun x =>
   (VectorField.mpullback zM zM (chartAt sl3 (1:SL3)).symm (mulInvariantVectorField (I:=zM) w) x:sl3)
 change VectorField.lieBracketWithin ℝ m l Set.univ ((chartAt sl3 (1:SL3)) 1)=_;have b:m =ᶠ[𝓝 (0:sl3)] zq v:=q v;have c:l =ᶠ[𝓝 (0:sl3)] zq w:=q w;rw[k,VectorField.lieBracketWithin_univ,VectorField.lieBracket,b.fderiv_eq,c.fderiv_eq,b.self_of_nhds,c.self_of_nhds]
lemma z2f {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F]
   (f:SL3→F) (hf:ContMDiff zM 𝓘(ℝ,F) ∞ f)
   (v w:GroupLieAlgebra zM SL3) :
   let act:GroupLieAlgebra zM SL3→SL3→F:=fun u g =>
     mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 u
   (mfderiv zM 𝓘(ℝ,F) f (1:SL3) ⁅v,w⁆ : F) = Sub.sub (α := F) (mfderiv zM 𝓘(ℝ,F) (act w) 1 v)
       (mfderiv zM 𝓘(ℝ,F) (act v) 1 w):=by
 intro act;have J:=z0X;have e:=z0m;have d:=z0B;have y:(chartAt sl3 (1:SL3)).target ∈ 𝓝 (0:sl3) :=(chartAt sl3 (1:SL3)).open_target.mem_nhds e
 have a:∀ u,act u=fun g => (mfderiv zM 𝓘(ℝ,F) f g (mulInvariantVectorField (I:=zM) u g):F) :=
   fun u=>funext fun g=>by
     have hcomp:=mfderiv_comp (I:=zM) (I':=zM) (I'' := 𝓘(ℝ,F)) (1:SL3)
       ((hf (g*1)).mdifferentiableAt i0)
       (((contMDiffAt_const (c:=g)).mul contMDiffAt_id : ContMDiffAt zM zM ∞ (fun h:SL3=>g*h) 1).mdifferentiableAt i0)
     have:=congrArg (· u) hcomp;rw[mul_one] at this;exact this
 let f₀ : sl3→F:=f∘(chartAt sl3 (1:SL3)).symm
 have hf₀ : ContDiffAt ℝ (∞:ℕ∞ω) f₀ 0 :=contMDiffAt_iff_contDiffAt.mp
     ((show ContMDiffAt zM 𝓘(ℝ,F) ∞ f ((chartAt sl3 (1:SL3)).symm 0) from
       d.symm▸hf 1).comp 0
       ((contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) 0 e).contMDiffAt y))
 have C:DifferentiableAt ℝ (fderiv ℝ f₀) 0 :=
   (hf₀.fderiv_right (m:=(∞:ℕ∞ω)) (by rfl)).differentiableAt i0
 have b:IsSymmSndFDerivAt ℝ f₀ 0 :=
   hf₀.isSymmSndFDerivAt (by rw[minSmoothness_of_isRCLikeNormedField];decide)
 have Y:MDifferentiableAt zM zM (chartAt sl3 (1:SL3)) 1 :=mdifferentiableAt_atlas (chart_mem_atlas sl3 1) (mem_chart_source sl3 1)
 have j:∀ u₁ u₂ : GroupLieAlgebra zM SL3,(mfderiv zM 𝓘(ℝ,F) (act u₂) 1 u₁ : F) = (fderiv ℝ f₀ 0) (fderiv ℝ (zq u₂) 0 (zq u₁ 0)) +
     (fderiv ℝ (fderiv ℝ f₀) 0 (zq u₁ 0)) (zq u₂ 0):=fun u₁ u₂ => by
   have k:act u₂ ∘ (chartAt sl3 (1:SL3)).symm =ᶠ[𝓝 (0:sl3)]
       fun x=>fderiv ℝ f₀ x (zq u₂ x):=by
     rw[a u₂];refine Filter.mem_of_superset y fun x hx => ?_
     have t:=(chartAt sl3 (1:SL3)).map_target hx
     have A:f =ᶠ[𝓝 ((chartAt sl3 (1:SL3)).symm x)] f₀ ∘ chartAt sl3 (1:SL3) :=
       Filter.mem_of_superset ((chartAt sl3 (1:SL3)).open_source.mem_nhds t) fun g hg=>by
         simp[f₀,(chartAt sl3 (1:SL3)).left_inv hg]
     have hmf₀ : DifferentiableAt ℝ f₀ ((chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)):=by
       rw[(chartAt sl3 (1:SL3)).right_inv hx];exact (contMDiffAt_iff_contDiffAt.mp ((hf _).comp x ((contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) x hx).contMDiffAt ((chartAt sl3 (1:SL3)).open_target.mem_nhds hx)))).differentiableAt i0
     have hcomp:=mfderiv_comp (I:=zM) (I':=zM) (I'' := 𝓘(ℝ,F)) _
       hmf₀.mdifferentiableAt (mdifferentiableAt_atlas (chart_mem_atlas sl3 1) t)
     have l:(mfderiv zM 𝓘(ℝ,F) f ((chartAt sl3 (1:SL3)).symm x))
         (mulInvariantVectorField (I:=zM) u₂ _) =
         (mfderiv zM 𝓘(ℝ,F) f₀ ((chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)))
           (zq u₂ x):=by rw[A.mfderiv_eq,hcomp];rfl
     have o:∀ w':sl3,(mfderiv zM 𝓘(ℝ,F) f₀ ((chartAt sl3 (1:SL3)) ((chartAt sl3 (1:SL3)).symm x)) w':F) =
         fderiv ℝ f₀ x w':=fun w'=>by rw[(chartAt sl3 (1:SL3)).right_inv hx,mfderiv_eq_fderiv];rfl
     exact l.trans (o _)
   have q:=(C.hasFDerivAt.clm_apply (z32 u₂).hasFDerivAt).congr_of_eventuallyEq k
   have B:act u₂ =ᶠ[𝓝 (1:SL3)] (act u₂ ∘ (chartAt sl3 (1:SL3)).symm)∘chartAt sl3 (1:SL3) :=Filter.mem_of_superset ((chartAt sl3 (1:SL3)).open_source.mem_nhds (mem_chart_source sl3 1))
       fun g hg=>by simp[Function.comp,(chartAt sl3 (1:SL3)).left_inv hg]
   have hcomp:=mfderiv_comp (I:=zM) (I':=zM) (I'' := 𝓘(ℝ,F)) (1:SL3)
     (g:=act u₂ ∘ (chartAt sl3 (1:SL3)).symm) (f:=chartAt sl3 (1:SL3))
     (J.symm▸q.differentiableAt.mdifferentiableAt) Y
   have E:(mfderiv zM 𝓘(ℝ,F) (act u₂) 1 u₁ : F) = (mfderiv zM 𝓘(ℝ,F) (act u₂ ∘ (chartAt sl3 (1:SL3)).symm)
         ((chartAt sl3 (1:SL3)) 1) (mfderiv zM zM (chartAt sl3 (1:SL3)) 1 u₁):F):=by
     rw[B.mfderiv_eq,hcomp];rfl
   have G:∀ z:sl3,(mfderiv zM 𝓘(ℝ,F) (act u₂ ∘ (chartAt sl3 (1:SL3)).symm) ((chartAt sl3 (1:SL3)) 1) z:F) =
       fderiv ℝ (act u₂ ∘ (chartAt sl3 (1:SL3)).symm) 0 z:=fun z=>by
     rw[J,mfderiv_eq_fderiv];rfl
   exact E.trans ((G _).trans (by rw[q.fderiv,←z5O u₁];rfl))
 have s:f =ᶠ[𝓝 (1:SL3)] f₀ ∘ chartAt sl3 (1:SL3) :=Filter.mem_of_superset ((chartAt sl3 (1:SL3)).open_source.mem_nhds (mem_chart_source sl3 1))
     fun g hg=>by simp[f₀,(chartAt sl3 (1:SL3)).left_inv hg]
 have Q:=mfderiv_comp (I:=zM) (I':=zM) (I'' := 𝓘(ℝ,F)) (1:SL3)
   (g:=f₀) (f:=chartAt sl3 (1:SL3))
   (J.symm▸(hf₀.differentiableAt i0).mdifferentiableAt) Y
 have r:(mfderiv zM 𝓘(ℝ,F) f 1 ⁅v,w⁆ : F) = fderiv ℝ f₀ 0 (mfderiv zM zM (chartAt sl3 (1:SL3)) 1 ⁅v,w⁆ : sl3):=by
   have H:(mfderiv zM 𝓘(ℝ,F) f 1 ⁅v,w⁆ : F) = (mfderiv zM 𝓘(ℝ,F) f₀ ((chartAt sl3 (1:SL3)) 1)
         (mfderiv zM zM (chartAt sl3 (1:SL3)) 1 ⁅v,w⁆):F):=by
     rw[s.mfderiv_eq,Q];rfl
   have D:∀ z:sl3,(mfderiv zM 𝓘(ℝ,F) f₀ ((chartAt sl3 (1:SL3)) 1) z:F) =
       fderiv ℝ f₀ 0 z:=fun z=>by rw[J,mfderiv_eq_fderiv];rfl
   exact H.trans (D _)
 refine r.trans ?_
 have p:Sub.sub (α := F) (mfderiv zM 𝓘(ℝ,F) (act w) 1 v)
     (mfderiv zM 𝓘(ℝ,F) (act v) 1 w) =
     (fderiv ℝ f₀ 0) (fderiv ℝ (zq w) 0 (zq v 0)) -
     (fderiv ℝ f₀ 0) (fderiv ℝ (zq v) 0 (zq w 0)):=by
   refine (congrArg₂ (Sub.sub (α := F)) (j v w) (j w v)).trans ?_
   show ((fderiv ℝ f₀ 0) _+(fderiv ℝ (fderiv ℝ f₀) 0 _) _ : F) -
     ((fderiv ℝ f₀ 0) _+(fderiv ℝ (fderiv ℝ f₀) 0 _) _ : F)=_
   rw[b.eq (zq v 0) (zq w 0)];abel
 rw[p,z4W,map_sub]
instance:LieRing sl3 where
 bracket X Y:=⟨X.1*Y.1-Y.1*X.1,z4H X.1 Y.1⟩
 add_lie X Y Z:=by
  apply zB
  change (X.1+Y.1)*Z.1-Z.1*(X.1+Y.1)=(X.1*Z.1-Z.1*X.1)+(Y.1*Z.1-Z.1*Y.1);simp only[Matrix.add_mul,Matrix.mul_add,sub_eq_add_neg,neg_add_rev];abel
 lie_add X Y Z:=by
  apply zB
  change X.1*(Y.1+Z.1)-(Y.1+Z.1)*X.1=(X.1*Y.1-Y.1*X.1)+(X.1*Z.1-Z.1*X.1);simp only[Matrix.add_mul,Matrix.mul_add,sub_eq_add_neg,neg_add_rev];abel
 lie_self X:=zB (sub_self (X.1*X.1))
 leibniz_lie X Y Z:=by
  apply zB
  change X.1*(Y.1*Z.1-Z.1*Y.1)-(Y.1*Z.1-Z.1*Y.1)*X.1 = (X.1*Y.1-Y.1*X.1)*Z.1-Z.1*(X.1*Y.1-Y.1*X.1) + (Y.1*(X.1*Z.1-Z.1*X.1)-(X.1*Z.1-Z.1*X.1)*Y.1);simp only[Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc];abel
instance:LieAlgebra ℝ sl3 where
 lie_smul c X Y:=by
  apply zB
  change X.1*(c•Y.1)-(c•Y.1)*X.1=c•(X.1*Y.1-Y.1*X.1);rw[mul_smul_comm,smul_mul_assoc,smul_sub]
lemma z6G (X Y:sl3):(⁅X,Y⁆ : sl3).1=X.1*Y.1-Y.1*X.1:=rfl
lemma z1M (X:sl3) : mfderiv zR zM (fun t:ℝ=>ze (t•X)) 0 (1:ℝ)=X:=by
 let c:=chartAt sl3 (1:SL3)
 have A:∀ᶠ t:ℝ in 𝓝 0,c (ze (t•X))=t•X:=by
   have Y:ContinuousAt (fun t:ℝ=>(t•X).1) 0 :=(continuous_id.smul continuous_const:Continuous fun t:ℝ=>t•X.1).continuousAt
   refine (Y.eventually (zh.open_source.mem_nhds (by simpa using z2U))).mono
     fun t ht => ?_
   apply zB
   have o:((1:SL3)⁻¹ * ze (t•X)).1∈zh.target:=by
     rw[inv_one,one_mul];exact zh.map_source ht
   change (z3T ((1:SL3)⁻¹ * ze (t•X))).1=t•X.1;rw[z0A o,inv_one,one_mul];exact zh.left_inv ht
 have D:HasFDerivAt (c∘fun t:ℝ=>ze (t•X))
     ((ContinuousLinearMap.id ℝ ℝ).smulRight X) 0 :=
   ((hasFDerivAt_id (0:ℝ)).smul_const X).congr_of_eventuallyEq A
 have r:MDifferentiableAt zM zM c (1:SL3) :=mdifferentiableAt_atlas (I:=zM) (chart_mem_atlas sl3 1) (mem_chart_source sl3 1)
 have v:MDifferentiableAt zR zM (fun t:ℝ=>ze (t•X)) 0:=by
   refine (z0O (fun t => ?_) 0).mdifferentiableAt i0
   have E:ContDiff ℝ (∞:ℕ∞ω) (fun s:ℝ=>z6 (exp (s•X.1))) :=z6.contDiff.comp (zm.comp (contDiff_id.smul contDiff_const))
   exact E.contDiffAt.contMDiffAt
 have H:ze ((0:ℝ)•X)=1:=by apply SL3.ext;simp[ze,z1r]
 have J:=mfderiv_comp (I:=zR) (I':=zM) (I'':=zM) (0:ℝ)
   (g:=c) (f:=fun t:ℝ=>ze (t•X)) (by rw[H];exact r) v
 have m:∀ u:TangentSpace zM (1:SL3),
     (mfderiv zM zM c (1:SL3) u:sl3)=(u:sl3):=fun u=>by
   have b:c 1=0:=by
     apply zB
     change (z3T ((1:SL3)⁻¹ * 1)).1=0;rw[inv_one,one_mul,z0A z0R];exact z22
   have e:(0:sl3)∈c.target:=b▸c.map_source (mem_chart_source sl3 1)
   have q:c.symm 0=1:=by rw[←b,c.left_inv (mem_chart_source sl3 1)]
   have d:c.target ∈ 𝓝 (0:sl3):=c.open_target.mem_nhds e;have l:c∘c.symm =ᶠ[𝓝 (0:sl3)] id:=Filter.mem_of_superset d fun y hy=>c.right_inv hy
   have p:MDifferentiableAt zM zM c.symm 0 :=((contMDiffOn_chart_symm (I:=zM) (n:=∞) (x:=(1:SL3)) 0 e).contMDiffAt d).mdifferentiableAt i0
   have G:=mfderiv_comp (I:=zM) (I':=zM) (I'':=zM) (0:sl3)
     (g:=c) (f:=c.symm) (by rw[q];exact r) p
   rw[l.mfderiv_eq,mfderiv_id] at G
   have C:(mfderiv zM zM c (c.symm 0) (mfderiv zM zM c.symm 0 (u:sl3)):sl3)=(u:sl3) :=
     congrArg (· (u:sl3)) G.symm
   have K:(mfderiv zM zM c.symm 0 (u:sl3):sl3)=(u:sl3):=by
     have B:writtenInExtChartAt zM zM 0 c.symm=c∘c.symm:=by
       funext y
       simp[writtenInExtChartAt,extChartAt,q];rfl
     have z:Set.range (zM:sl3→sl3)=Set.univ:=Set.range_id;have k:(extChartAt zM (0:sl3)) 0=0:=rfl
     have a:(mfderiv zM zM c.symm 0 (u:sl3):sl3) = fderivWithin ℝ (writtenInExtChartAt zM zM 0 c.symm)
           (Set.range (zM:sl3→sl3)) ((extChartAt zM (0:sl3)) 0) (u:sl3):=by
       simp only[mfderiv,p, ↓reduceIte];rfl
     rw[a,B,z,k,fderivWithin_univ,l.fderiv_eq,fderiv_id];rfl
   have Q:∀(g₀ : SL3) (hg₀ : g₀ = 1) (w₀ : TangentSpace zM g₀),(w₀ : sl3)=(u:sl3) → (mfderiv zM zM c g₀ w₀ : sl3)=(u:sl3) → (mfderiv zM zM c 1 u:sl3)=(u:sl3):=by
     rintro _ rfl w₀ hw₀ hh;exact (show w₀ = u from hw₀)▸hh
   exact Q (c.symm 0) q _ K C
 have F:((mfderiv zM zM c (ze ((0:ℝ)•X))) ((mfderiv zR zM (fun t:ℝ=>ze (t•X)) 0) 1):sl3) = fderiv ℝ (c∘fun t:ℝ=>ze (t•X)) 0 1:=by
   have:=congrArg (· (1:ℝ)) J.symm
   rwa [mfderiv_eq_fderiv] at this
 have j:∀(g₀ : SL3) (hg₀ : g₀ = 1) (w₀ : TangentSpace zM g₀),(mfderiv zM zM c g₀ w₀ : sl3)=X→(w₀ : sl3)=X:=by
   rintro _ rfl w₀ hh;rwa [m w₀] at hh
 exact j (ze ((0:ℝ)•X)) H _ (F.trans (by rw[D.fderiv];change (1:ℝ)•X=X;exact one_smul ℝ X))
lemma z1N (v:GroupLieAlgebra zM SL3) : (mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 g.val) 1 v : Fin 3→Fin 3→ℝ)=z6 (v:sl3).1:=by
 let q:sl3:=v;have c:v=mfderiv zR zM (fun t:ℝ=>ze (t•q)) 0 (1:ℝ) :=(z1M q).symm
 have Q:MDifferentiableAt zR zM (fun t:ℝ=>ze (t•q)) 0:=by
   refine (z0O (fun t => ?_) 0).mdifferentiableAt i0
   have Y:ContDiff ℝ (∞:ℕ∞ω) (fun s:ℝ=>z6 (exp (s•q.1))) :=z6.contDiff.comp (zm.comp (contDiff_id.smul contDiff_const))
   exact Y.contDiffAt.contMDiffAt
 have b:ze ((0:ℝ)•q)=1:=by apply SL3.ext;simp[ze,z1r]
 have y:=mfderiv_comp (I:=zR) (I':=zM) (I'' := 𝓘(ℝ,Fin 3→Fin 3→ℝ))
   (0:ℝ) (g:=fun g:SL3=>z6 g.val) (f:=fun t:ℝ=>ze (t•q))
   (by rw[b];exact (z0l 1).mdifferentiableAt i0) Q
 have j:((mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 g.val) (ze ((0:ℝ)•q))) ((mfderiv zR zM (fun t:ℝ=>ze (t•q)) 0) (1:ℝ)) : Fin 3→Fin 3→ℝ) = (mfderiv zR 𝓘(ℝ,Fin 3→Fin 3→ℝ) ((fun g:SL3=>z6 g.val)∘fun t:ℝ=>ze (t•q)) 0) (1:ℝ) :=
   congrArg (· (1:ℝ)) y.symm
 rw[←c] at j
 have J:(mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 g.val) 1 v : Fin 3→Fin 3→ℝ) = fderiv ℝ (fun t:ℝ=>z6 (exp (t•q.1))) 0 1:=by
   rw[b] at j;rwa [mfderiv_eq_fderiv] at j
 have d:HasFDerivAt (fun t:ℝ=>z6 (exp (t•q.1)))
     (z6.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight q.1)) 0:=by
   have a:=z2M q.1 0;simp only[zero_smul,NormedSpace.exp_zero,one_mul] at a
   exact HasFDerivAt.comp (0:ℝ) (f:=fun t:ℝ=>exp (t•q.1))
     z6.toContinuousLinearMap.hasFDerivAt a
 rw[J,d.fderiv];change z6 ((1:ℝ)•q.1)=_;rw[one_smul]
def z2:GroupLieAlgebra zM SL3 ≃ₗ⁅ℝ⁆ sl3 :=
 { LinearEquiv.refl ℝ sl3 with
   map_lie':=fun {v w} => by
     apply zB;apply z6.injective
     have h:=z2f (fun g:SL3=>z6 g.val) z0l v w
     rw[z1N] at h
     have hmul:∀(u:GroupLieAlgebra zM SL3) (g:SL3),(mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun k:SL3=>z6 (g*k).val) 1 u:Fin 3→Fin 3→ℝ) =
           z6 (g.1*(u:sl3).1):=fun u g=>by
       let L:(Fin 3→Fin 3→ℝ) →L[ℝ] (Fin 3→Fin 3→ℝ) :=
         z6.toContinuousLinearMap.comp
           ((ContinuousLinearMap.mul ℝ Mat3 g.1).comp z6.symm.toContinuousLinearMap)
       have hcomp:=mfderiv_comp (I:=zM) (I' := 𝓘(ℝ,Fin 3→Fin 3→ℝ))
         (I'' := 𝓘(ℝ,Fin 3→Fin 3→ℝ)) (1:SL3) (g:=L)
         (f:=fun k:SL3=>z6 k.val)
         L.hasFDerivAt.differentiableAt.mdifferentiableAt
         ((z0l 1).mdifferentiableAt i0)
       have:=congrArg (· u) hcomp
       rw[ContinuousLinearMap.comp_apply,z1N,mfderiv_eq_fderiv,L.fderiv] at this;exact this
     have hfun:∀ u:GroupLieAlgebra zM SL3,(fun g:SL3=>(mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun k:SL3=>z6 (g*k).val) 1 u:Fin 3→Fin 3→ℝ)) = fun g:SL3=>z6 (g.1*(u:sl3).1):=fun u=>funext (hmul u)
     dsimp only at h;rw[hfun w,hfun v] at h
     have hmul2:∀(Y:Mat3) (u:GroupLieAlgebra zM SL3),(mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 (g.1*Y)) 1 u:Fin 3→Fin 3→ℝ) =
           z6 ((u:sl3).1*Y):=fun Y u=>by
       let R:(Fin 3→Fin 3→ℝ) →L[ℝ] (Fin 3→Fin 3→ℝ) :=
         z6.toContinuousLinearMap.comp
           (((ContinuousLinearMap.mul ℝ Mat3).flip Y).comp z6.symm.toContinuousLinearMap)
       have hcomp:=mfderiv_comp (I:=zM) (I' := 𝓘(ℝ,Fin 3→Fin 3→ℝ))
         (I'' := 𝓘(ℝ,Fin 3→Fin 3→ℝ)) (1:SL3) (g:=R)
         (f:=fun g:SL3=>z6 g.val)
         R.hasFDerivAt.differentiableAt.mdifferentiableAt
         ((z0l 1).mdifferentiableAt i0)
       have:=congrArg (· u) hcomp
       rw[ContinuousLinearMap.comp_apply,z1N,mfderiv_eq_fderiv,R.fderiv] at this;exact this
     have hsub:Sub.sub (α := Fin 3→Fin 3→ℝ)
         (mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 (g.1*(w:sl3).1)) 1 v)
         (mfderiv zM 𝓘(ℝ,Fin 3→Fin 3→ℝ) (fun g:SL3=>z6 (g.1*(v:sl3).1)) 1 w) =
         z6 ((v:sl3).1*(w:sl3).1-(w:sl3).1*(v:sl3).1):=by
       exact (congrArg₂ (Sub.sub (α := Fin 3→Fin 3→ℝ)) (hmul2 _ v) (hmul2 _ w)).trans (map_sub _ _ _).symm
     exact h.trans hsub }
def z07 (i j:Fin 3) (hij:i≠j):sl3 :=
 ⟨Matrix.single i j 1,by
  change ∑ r:Fin 3,Matrix.single i j (1:ℝ) r r=0
  fin_cases i<;>fin_cases j<;>(try contradiction)<;>simp[sum_univ_three]⟩
def sl3H1:sl3:=⟨diagonal ![1, -1,0],by
 change ∑ r:Fin 3,diagonal ![(1:ℝ), -1,0] r r=0;simp[sum_univ_three]⟩
def sl3H2:sl3:=⟨diagonal ![0,1, -1],by
 change ∑ r:Fin 3,diagonal ![(0:ℝ),1, -1] r r=0;simp[sum_univ_three]⟩
lemma z4m {a b c:Fin 3}(hab:a≠b) (hbc:b≠c) (hac:a≠c) : ⁅z07 a b hab,z07 b c hbc⁆ = z07 a c hac:=by
 apply zB
 change Matrix.single a b (1:ℝ)*Matrix.single b c 1 - Matrix.single b c 1*Matrix.single a b 1=Matrix.single a c 1;rw[Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne _ _ _ _ hac.symm,sub_zero]
lemma z29 (I:LieIdeal ℝ sl3):I = ⊥ ∨ I = ⊤ := by
 by_cases hI:I = ⊥
 · exact Or.inl hI
 right
 obtain⟨X,hXI,hX0⟩:∃ X∈I,X≠0:=by
   by_contra h;push Not at h;exact hI (eq_bot_iff.mpr fun x hx=>h x hx)
 have f:∀ Y:sl3,∀{Z:sl3},Z∈I → ⁅Y,Z⁆ ∈ I:=fun Y {_} l=>I.lie_mem l
 have p:∀(c:ℝ) {Z:sl3},Z∈I→c•Z∈I:=fun c {_} l=>I.smul_mem c l
 have J:∃(i j:Fin 3) (hij:i≠j),z07 i j hij∈I:=by
   by_cases hoff:∃(i j:Fin 3) (hij:i≠j),X.1 i j≠0
   · obtain⟨i,j,hij,hne⟩:=hoff
     refine⟨j,i,hij.symm, ?_⟩
     have m:∀ A:Mat3,Matrix.single j i (1:ℝ)*A*Matrix.single j i 1 =
         A i j•Matrix.single j i 1:=fun A=>by
       ext r c
       rw[z2v,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul]
       by_cases hc:c=i <;> [rw[if_pos hc,z0r];rw[if_neg hc]] <;> by_cases hr:r=j<;>simp[hr,hc,Ne.symm,mul_comm]
     have k:(Matrix.single j i (1:ℝ))*Matrix.single j i 1=0:=by
       ext r c;rw[z0r];simp[hij.symm]
     have o : ⁅z07 j i hij.symm, ⁅z07 j i hij.symm,X⁆⁆ = (-2*X.1 i j)•z07 j i hij.symm:=by
       apply zB
       let E:Mat3:=Matrix.single j i 1;change E*(E*X.1-X.1*E)-(E*X.1-X.1*E)*E=(-2*X.1 i j)•E
       have D:E*(E*X.1)=0:=by rw[←Matrix.mul_assoc,k,Matrix.zero_mul]
       have h2:(X.1*E)*E=0:=by rw[Matrix.mul_assoc,k,Matrix.mul_zero]
       have F:E*(X.1*E)=X.1 i j•E:=by rw[←Matrix.mul_assoc];exact m X.1
       rw[mul_sub,sub_mul,D,h2,F,m X.1,zero_sub,sub_zero,←neg_add',←two_smul ℝ,smul_smul];norm_num
     have hmem:=p (-2*X.1 i j)⁻¹ (f (z07 j i hij.symm) (f (z07 j i hij.symm) hXI))
     rwa [o,inv_smul_smul₀ (mul_ne_zero (by norm_num) hne)] at hmem
   · push Not at hoff
     have Q:X.1=diagonal (fun r=>X.1 r r):=by
       ext a b;by_cases h:a=b
       · subst h;simp
       · rw[hoff a b h,diagonal_apply_ne _ h]
     have g:∃(i j:Fin 3) (hij:i≠j),X.1 j j-X.1 i i≠0:=by
       by_contra hd;push Not at hd
       have h10:X.1 1 1=X.1 0 0:=by linarith [hd 0 1 f01]
       have h20:X.1 2 2=X.1 0 0:=by linarith [hd 0 2 f02]
       have htr:X.1 0 0+X.1 1 1+X.1 2 2=0:=by
         have h2:X.1.trace=0:=X.2;simpa[Matrix.trace,Matrix.diag,sum_univ_three] using h2
       have B:X.1 0 0=0:=by linarith
       apply hX0;apply zB;rw[Q];ext a b
       by_cases h:a=b
       · subst h;fin_cases a<;>simp[B,h10,h20]
       · simp[diagonal_apply_ne _ h]
     obtain⟨i,j,hij,hne⟩:=g;refine⟨i,j,hij, ?_⟩
     have t : ⁅z07 i j hij,X⁆ = (X.1 j j-X.1 i i)•z07 i j hij:=by
       apply zB
       change Matrix.single i j (1:ℝ)*X.1-X.1*Matrix.single i j 1 = (X.1 j j-X.1 i i)•Matrix.single i j 1
       nth_rw 1 2 [Q]
       ext a b
       simp only[Matrix.sub_apply,z0r,z2v,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul,diagonal_apply]
       by_cases ha:a=i<;>by_cases hb:b=j
       · subst ha;subst hb;simp
       · subst ha;simp[hb,Ne.symm hb]
       · subst hb;simp[ha,Ne.symm ha]
       · simp[ha,hb,Ne.symm ha,Ne.symm hb]
     have hmem:=p (X.1 j j-X.1 i i)⁻¹ (f (z07 i j hij) hXI)
     rwa [t,inv_smul_smul₀ hne] at hmem
 obtain⟨i₀,j₀,hij₀,d⟩:=J;have y:∀{a b c:Fin 3}(hab:a≠b) (hca:c≠a) (hcb:c≠b),z07 a b hab∈I→z07 c b hcb∈I:=fun hab hca hcb h => z4m hca hab hcb▸f (z07 _ _ hca) h
 have q:∀{a b c:Fin 3}(hab:a≠b) (hbc:b≠c) (hac:a≠c),
     z07 a b hab∈I→z07 a c hac∈I:=fun {a b c} hab hbc hac h=>by
   have:(-1:ℝ) • ⁅z07 b c hbc,z07 a b hab⁆ = z07 a c hac:=by
     rw[←lie_skew (z07 b c hbc) (z07 a b hab),z4m hab hbc hac,neg_smul,one_smul,neg_neg]
   exact this▸p (-1) (f (z07 b c hbc) h)
 have e:∀(a b:Fin 3) (hab:a≠b),z07 a b hab∈I:=by
   have n:z07 0 1 f01∈I:=by
     fin_cases i₀ <;> fin_cases j₀ <;> (try contradiction)
     · exact d
     · exact q (c:=1) f02 f12.symm f01 d
     · exact q (c:=1) f02 f12.symm f01
         (y (c:=0) f12 f01 f02 (q (c:=2) f01.symm f02 f12 d))
     · exact q (c:=1) f02 f12.symm f01 (y (c:=0) f12 f01 f02 d)
     · exact y (c:=0) f12.symm f02 f01 (q (c:=1) f02.symm f01 f12.symm d)
     · exact y (c:=0) f12.symm f02 f01 d
   have v:z07 0 2 f02∈I:=q f01 f12 f02 n;have z:z07 2 1 f12.symm∈I:=y f01 f02.symm f12.symm n;have u:z07 1 2 f12∈I:=y f02 f01.symm f12 v;have h20:z07 2 0 f02.symm∈I:=q f12.symm f01.symm f02.symm z;have h10:z07 1 0 f01.symm∈I:=q f12 f02.symm f01.symm u;intro a b hab
   fin_cases a<;>fin_cases b<;>(try contradiction)<;>assumption
 have C:sl3H1∈I:=by
   have : ⁅z07 0 1 f01,z07 1 0 f01.symm⁆ = sl3H1:=by
     apply zB;ext r s
     change (Matrix.single (0:Fin 3) (1:Fin 3) (1:ℝ)*Matrix.single (1:Fin 3) (0:Fin 3) (1:ℝ) - Matrix.single (1:Fin 3) (0:Fin 3) (1:ℝ)*Matrix.single (0:Fin 3) (1:Fin 3) (1:ℝ)) r s = diagonal ![(1:ℝ), -1,0] r s;rw[Matrix.single_mul_single_same,Matrix.single_mul_single_same]
     fin_cases r<;>fin_cases s<;>(simp only[Matrix.sub_apply,Matrix.single_apply,diagonal_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte];norm_num)
   exact this▸f _ (e 1 0 f01.symm)
 have w:sl3H2∈I:=by
   have : ⁅z07 1 2 f12,z07 2 1 f12.symm⁆ = sl3H2:=by
     apply zB;ext r s
     change (Matrix.single (1:Fin 3) (2:Fin 3) (1:ℝ)*Matrix.single (2:Fin 3) (1:Fin 3) (1:ℝ) - Matrix.single (2:Fin 3) (1:Fin 3) (1:ℝ)*Matrix.single (1:Fin 3) (2:Fin 3) (1:ℝ)) r s = diagonal ![(0:ℝ),1, -1] r s;rw[Matrix.single_mul_single_same,Matrix.single_mul_single_same]
     fin_cases r<;>fin_cases s<;>(simp only[Matrix.sub_apply,Matrix.single_apply,diagonal_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte];norm_num)
   exact this▸f _ (e 2 1 f12.symm)
 rw[eq_top_iff];intro Z _
 have l:Z=Z.1 0 0•sl3H1+(Z.1 0 0+Z.1 1 1)•sl3H2 + Z.1 0 1•z07 0 1 f01+Z.1 0 2•z07 0 2 f02 + Z.1 1 0•z07 1 0 f01.symm+Z.1 1 2•z07 1 2 f12 +
     Z.1 2 0•z07 2 0 f02.symm+Z.1 2 1•z07 2 1 f12.symm:=by
   have htr:Z.1 0 0+Z.1 1 1+Z.1 2 2=0:=by
     have h2:Z.1.trace=0:=Z.2;simpa[Matrix.trace,Matrix.diag,sum_univ_three] using h2
   apply zB;ext r s
   change Z.1 r s=(Z.1 0 0•sl3H1.1+(Z.1 0 0+Z.1 1 1)•sl3H2.1 + Z.1 0 1•(z07 0 1 f01).1+Z.1 0 2•(z07 0 2 f02).1 + Z.1 1 0•(z07 1 0 f01.symm).1+Z.1 1 2•(z07 1 2 f12).1 + Z.1 2 0•(z07 2 0 f02.symm).1+Z.1 2 1•(z07 2 1 f12.symm).1) r s
   fin_cases r<;>fin_cases s<;>(simp[sl3H1,sl3H2,z07,diagonal];try linarith)
 rw[l]
 repeat first | apply add_mem | apply p | exact C | exact w | apply e
lemma z4X:LieAlgebra.radical ℝ sl3 = ⊥ := by
 rcases z29 (LieAlgebra.radical ℝ sl3) with h | h
 · exact h
 exfalso;have J:LieAlgebra.IsSolvable (LieAlgebra.radical ℝ sl3):=inferInstance
 have q:LieAlgebra.IsSolvable sl3 :=Function.Surjective.lieAlgebra_isSolvable (f:=(LieAlgebra.radical ℝ sl3).incl)
     fun y=>⟨⟨y,h.symm▸trivial⟩,rfl⟩
 obtain⟨k,hk⟩:=(LieAlgebra.isSolvable_iff (R:=ℝ) (L:=sl3)).mp q
 have j:∀ n,LieAlgebra.derivedSeries ℝ sl3 n = ⊤ := fun n=>by
   induction n with
   | zero=>rfl
   | succ n ih =>
     rw[LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ,← LieAlgebra.derivedSeries_def,ih];refine (z29 _).resolve_left fun hb => ?_
     have Q : ⁅sl3H1,z07 0 1 f01⁆ ∈ ⁅(⊤ : LieIdeal ℝ sl3),(⊤ : LieIdeal ℝ sl3)⁆ :=LieSubmodule.lie_mem_lie trivial trivial;rw[hb] at Q;have h0 : ⁅sl3H1,z07 0 1 f01⁆ = 0:=Q;have:=congr_fun (congr_fun (congrArg Subtype.val h0) 0) 1;simp[sl3H1,z07,z6G,mul_apply,diagonal] at this
 rw[j k] at hk;have h0:sl3H1=0:=show sl3H1∈(⊥ : LieIdeal ℝ sl3) from hk▸trivial;have:=congr_fun (congr_fun (congrArg Subtype.val h0) 0) 0;simp[sl3H1,diagonal] at this
lemma z2z :
   LieAlgebra.radical ℝ (GroupLieAlgebra zM SL3) = ⊥ := by
 rw[LieAlgebra.radical,sSup_eq_bot];intro I hIsolv
 let J:LieIdeal ℝ sl3 :=
   { carrier:={y:sl3 | z2.symm y∈I}
     add_mem':=fun {a b} ha hb=>by change z2.symm (a+b)∈I;rw[map_add];exact add_mem ha hb
     zero_mem':=by change z2.symm 0∈I;rw[map_zero];exact zero_mem I
     smul_mem':=fun c {a} ha=>by change z2.symm (c•a)∈I;rw[map_smul];exact I.smul_mem c ha
     lie_mem:=fun {x m} hm=>by
       change z2.symm ⁅x,m⁆ ∈ I
       rw[z2.symm.map_lie];exact I.lie_mem hm }
 let d : ↥I →ₗ⁅ℝ⁆ ↥J :=
   { toFun:=fun x=>⟨z2 x.1,by
       exact x.2⟩
     map_add':=fun _ _=>zB (map_add _ _ _)
     map_smul':=fun _ _=>zB (map_smul _ _ _)
     map_lie':=fun {_ _} => zB (z2.map_lie _ _) }
 have Q:Function.Surjective d:=fun ⟨y,hy⟩ => ⟨⟨z2.symm y,hy⟩,zB (z2.apply_symm_apply y)⟩
 have:LieAlgebra.IsSolvable ↥I:=hIsolv;have q:LieAlgebra.IsSolvable J :=Function.Surjective.lieAlgebra_isSolvable (f:=d) Q;have Y:J = ⊥ := le_antisymm (z4X▸le_sSup q) bot_le;rw[eq_bot_iff];intro x hx
 have j:z2 x∈J:=by
   exact hx
 rw[Y] at j
 exact z2.injective (by simpa using (show z2 x=0 from j))
def SO3:Subgroup SL3 where
 carrier:={g:SL3 | g.1ᵀ*g.1=1}
 mul_mem' {a b} ha hb:=by
  change (a.1*b.1)ᵀ*(a.1*b.1)=1;rw[transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc a.1ᵀ,ha,Matrix.one_mul,hb]
 one_mem':=by change (1:Mat3)ᵀ*1=1;rw[transpose_one,mul_one]
 inv_mem' {a} ha:=by
  have hmul:a.1*a.1ᵀ=1:=mul_eq_one_comm.mpr ha;have hinv:a.1⁻¹ = a.1ᵀ:=Matrix.inv_eq_right_inv hmul;change (a⁻¹).1ᵀ*(a⁻¹).1=1;rw[z26];rw[hinv,transpose_transpose,hmul]
lemma z2g {k:SL3}(hk:k∈SO3):k.1*k.1ᵀ=1 :=mul_eq_one_comm.mpr hk
lemma z2N {k:SL3}(hk:k∈SO3):(k⁻¹).1=k.1ᵀ :=(z26 k).trans (Matrix.inv_eq_right_inv (z2g hk))
lemma z5o {k:SL3}(hk:k∈SO3) (i j:Fin 3) : |k.1 i j| ≤ 1:=by
 have q : ∑ r:Fin 3,k.1 r j^2=1:=by
  have:=congr_fun (congr_fun hk j) j;simpa[mul_apply,sq] using this
 have y:k.1 i j^2≤1:=by
  rw[←q];exact Finset.single_le_sum (f:=fun r:Fin 3=>k.1 r j^2) (fun r _=>sq_nonneg _) (Finset.mem_univ i)
 exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
lemma z4P:IsCompact (SO3:Set SL3):=by
 let T:Set Mat3:={A:Mat3 | A.det=1∧Aᵀ*A=1}
 have q:IsClosed T :=(isClosed_eq z3w.continuous continuous_const).inter
     (isClosed_eq ((Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.continuous.mul continuous_id) continuous_const)
 have J:Bornology.IsBounded T:=by
   rw[Metric.isBounded_iff_subset_closedBall 0];refine⟨3,fun A hA => ?_⟩
   rw[Metric.mem_closedBall,dist_zero_right,Matrix.linfty_opNorm_def]
   exact_mod_cast Finset.sup_le (a:=(3:NNReal)) fun i _ =>
     calc ∑ j:Fin 3,‖A i j‖₊ ≤ ∑ _j:Fin 3,(1:NNReal) :=
           Finset.sum_le_sum fun j _=>by exact_mod_cast z5o (k:=⟨A,hA.1⟩) hA.2 i j
       _=3:=by norm_num
 have y:IsCompact T:=Metric.isCompact_of_isClosed_isBounded q J
 have Q:(SL3.val:SL3→Mat3) ⁻¹' T=(SO3:Set SL3):=by
   ext g;simp[T,g.2];rfl
 rw[←Q]
 have Y:IsClosed (Set.range (SL3.val:SL3→Mat3)):=by
   have b:Set.range (SL3.val:SL3→Mat3)={A:Mat3 | A.det=1}:=by
     ext A;exact⟨by rintro⟨g,rfl⟩;exact g.2,fun h=>⟨⟨A,h⟩,rfl⟩⟩
   rw[b];exact isClosed_eq z3w.continuous continuous_const
 exact (Topology.IsClosedEmbedding.mk ⟨z0Q,fun _ _=>SL3.ext⟩ Y).isCompact_preimage y
def zx (v:Fin 3→ℝ):ℝ := ∑ i:Fin 3,v i^2
def z0a (u v:Fin 3→ℝ):ℝ := ∑ i:Fin 3,u i*v i
def z19 (u v:Fin 3→ℝ):Fin 3→ℝ := ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def z1j (u₀ u₁ u₂ : Fin 3→ℝ):Mat3 :=Matrix.of fun i j => ![u₀,u₁,u₂] j i
lemma z3q {u₀ u₁ : Fin 3→ℝ}(h0:zx u₀ = 1) (h1:zx u₁ = 1)
  (q:z0a u₀ u₁ = 0) :
  ∃ k:SL3,k∈SO3∧k.1=z1j u₀ u₁ (z19 u₀ u₁):=by
 let u₂ := z19 u₀ u₁;let A:=z1j u₀ u₁ u₂;simp only[zx,z0a,sum_univ_three] at h0 h1 q
 have Q:A.det=1:=by
  have Y:A.det=(u₀ 0^2+u₀ 1^2+u₀ 2^2)*(u₁ 0^2+u₁ 1^2+u₁ 2^2) -
    (u₀ 0*u₁ 0+u₀ 1*u₁ 1+u₀ 2*u₁ 2)^2:=by
   simp[A,z1j,u₂,z19,det_fin_three];ring
  rw[Y,h0,h1,q];norm_num
 have y:Aᵀ*A=1:=by
  ext i j
  have J:(u₀ 1*u₁ 2-u₀ 2*u₁ 1)^2+(u₀ 2*u₁ 0-u₀ 0*u₁ 2)^2+(u₀ 0*u₁ 1-u₀ 1*u₁ 0)^2=1:=by
   linear_combination (u₁ 0^2+u₁ 1^2+u₁ 2^2)*h0+h1-(u₀ 0*u₁ 0+u₀ 1*u₁ 1+u₀ 2*u₁ 2)*q
  fin_cases i<;>fin_cases j<;>(simp[A,z1j,u₂,z19,mul_apply,sum_univ_three,←sq];first | exact h0 | exact h1 | exact J | exact q | linear_combination q | ring)
 exact⟨⟨A,Q⟩,y,rfl⟩
lemma z4k {v:Fin 3→ℝ}(hv:zx v=1) : ∃ k∈SO3,k.1.mulVec ![1,0,0]=v:=by
 have q:∃ w:Fin 3→ℝ,zx w=1∧z0a v w=0:=by
   have hnz:¬(v 0=0∧v 1=0) ∨ ¬(v 1=0∧v 2=0):=by
     by_contra h;push Not at h
     simp[zx,sum_univ_three,h.1.1,h.1.2,h.2.2] at hv
   rcases hnz with h | h
   · let r:=sqrt (v 0^2+v 1^2)
     have hr2:v 0^2+v 1^2 > 0:=by
       by_contra hle;push Not at hle
       exact h ⟨by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)],
                by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]⟩
     have hr:r > 0:=sqrt_pos.mpr hr2;refine⟨![-v 1/r,v 0/r,0], ?_, ?_⟩
     · simp only[zx,sum_univ_three,cons_val_zero,cons_val_one,cons_val_two]
       have hsq:r^2=v 0^2+v 1^2:=sq_sqrt hr2.le;simp only[Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,cons_val_one,cons_val_zero];field_simp;linarith
     · simp[z0a,sum_univ_three];ring
   · let r:=sqrt (v 1^2+v 2^2)
     have hr2:v 1^2+v 2^2 > 0:=by
       by_contra hle;push Not at hle
       exact h ⟨by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)],
                by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]⟩
     have hr:r > 0:=sqrt_pos.mpr hr2;refine⟨![0, -v 2/r,v 1/r], ?_, ?_⟩
     · simp only[zx,sum_univ_three,cons_val_zero,cons_val_one,cons_val_two]
       have hsq:r^2=v 1^2+v 2^2:=sq_sqrt hr2.le;simp only[Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,cons_val_one,cons_val_zero];field_simp;linarith
     · simp[z0a,sum_univ_three];ring
 obtain⟨w,hw,j⟩:=q;obtain⟨k,hk,y⟩:=z3q hv hw j;refine⟨k,hk, ?_⟩
 ext i;fin_cases i <;> simp[y,z1j,mulVec,dotProduct,sum_univ_three]
instance:ContinuousInv SL3 :=⟨(contMDiff_inv zM ∞ (G:=SL3)).continuous⟩
instance:IsTopologicalGroup SL3:={}
lemma z2O : IsCompact (SO3:Set SL3) ∧ ∀ J:Subgroup SL3,SO3≤J→IsCompact (J:Set SL3)→J=SO3:=by
 refine⟨z4P,fun J hKJ hJcomp=>le_antisymm ?_ hKJ⟩
 have:CompactSpace J:=isCompact_iff_compactSpace.mp hJcomp;let _ : MeasurableSpace J:=borel J;have:BorelSpace J:=⟨rfl⟩;let μ : Measure J:=Measure.haar;let Q:(Fin 3→ℝ)→ℝ:=fun v => ∫ j:J,zx ((j⁻¹ : J).1.1.mulVec v) ∂μ
 have Y:∀ v,Continuous (fun j:J=>zx ((j⁻¹ : J).1.1.mulVec v)):=fun v=>by
   have w:∀ a b:Fin 3,Continuous (fun j:J=>(j⁻¹ : J).1.1 a b):=fun a b => (continuous_apply b).comp ((continuous_apply a).comp (z6.continuous.comp (z0f.comp (continuous_subtype_val.comp continuous_inv))))
   simp only[zx,mulVec,dotProduct];exact continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _=>(w a b).mul continuous_const).pow 2
 have c:∀(j₀ : J) (v:Fin 3→ℝ),Q (j₀.1.1.mulVec v)=Q v:=fun j₀ v=>by
   have n:∀ j:J,zx ((j⁻¹ : J).1.1.mulVec (j₀.1.1.mulVec v)) =
       zx ((((j₀⁻¹ * j)⁻¹ : J).1.1).mulVec v):=fun j=>by
     rw[_root_.mul_inv_rev,inv_inv,Matrix.mulVec_mulVec];rfl
   simp_rw[Q,n];exact integral_mul_left_eq_self (fun j:J=>zx ((j⁻¹ : J).1.1.mulVec v)) j₀⁻¹
 let e₀ : Fin 3→ℝ := ![1,0,0]
 have d:0 < Q e₀ := by
   refine integral_pos_of_integrable_nonneg_nonzero (x:=(1:J)) (Y e₀)
     ((Y e₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
     (fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_
   rw[inv_one];change zx ((1:Mat3).mulVec e₀)≠0;simp[e₀,zx,sum_univ_three]
 have m:∀ v:Fin 3→ℝ,Q v=Q e₀ * zx v:=fun v=>by
   by_cases hv0:zx v=0
   · have D:v=0:=by
       ext i
       have E:v i^2≤0:=by
         rw[←hv0];exact Finset.single_le_sum (f:=fun r:Fin 3=>v r^2)
           (fun r _=>sq_nonneg _) (Finset.mem_univ i)
       change v i=0;nlinarith [sq_nonneg (v i)]
     simp[Q,D,zx]
   · have q:0 < zx v :=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Ne.symm hv0)
     let r:=sqrt (zx v);have C:0 < r:=sqrt_pos.mpr q;let u:Fin 3→ℝ:=r⁻¹ • v
     have F:zx u=1:=by
       simp only[u,zx,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum];rw[inv_pow,sq_sqrt q.le];exact inv_mul_cancel₀ q.ne'
     obtain⟨k,hk,z⟩:=z4k F
     have A:Q u=Q e₀ := by rw[←z];exact c ⟨k,hKJ hk⟩ e₀
     have o:v=r•u:=by simp[u,smul_smul,mul_inv_cancel₀ C.ne']
     calc Q v=Q (r•u):=by rw[←o]
       _=r^2*Q u:=by
         simp only[Q,Matrix.mulVec_smul,zx,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,integral_const_mul]
       _=Q e₀ * zx v:=by rw[A,sq_sqrt q.le,mul_comm]
 intro g hg
 have y:∀ v:Fin 3→ℝ,zx (g.1.mulVec v)=zx v:=fun v =>
   mul_left_cancel₀ d.ne' (by have h:=c ⟨g,hg⟩ v;rwa [m (g.1.mulVec v),m v] at h)
 change g.1ᵀ*g.1=1
 ext i j
 let p:Fin 3→ℝ:=Pi.single i 1;let t:Fin 3→ℝ:=Pi.single j 1;have B:=y (p+t)
 have l:∀ a b:Fin 3→ℝ,zx (a+b)=zx a+zx b+2*z0a a b:=fun a b=>by
   simp[zx,z0a,sum_univ_three];ring
 rw[Matrix.mulVec_add,l,l,y p,y t] at B
 have s:z0a (g.1.mulVec p) (g.1.mulVec t)=z0a p t:=by linarith
 simpa[p,t,z0a,mul_apply,mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using s
def theta:SL3 →* SL3 where
 toFun g:=⟨(g⁻¹).1ᵀ,by rw[det_transpose];exact (g⁻¹).2⟩
 map_one':=SL3.ext (by change (1:Mat3).adjugateᵀ=1;rw[Matrix.adjugate_one,transpose_one])
 map_mul' a b:=SL3.ext (by
  change ((a*b)⁻¹).1ᵀ=(a⁻¹).1ᵀ*(b⁻¹).1ᵀ;rw[_root_.mul_inv_rev];change (b⁻¹.1*a⁻¹.1)ᵀ=_
  rw[transpose_mul])
lemma z3F (g:SL3):theta (theta g)=g:=SL3.ext (by
 have h:(theta g).1⁻¹ = g.1ᵀ :=
  Matrix.inv_eq_right_inv (by
   change (g⁻¹).1ᵀ*g.1ᵀ=1;rw[←transpose_mul];have:g.1*(g⁻¹).1=1:=congrArg SL3.val (mul_inv_cancel g)
   rw[this,transpose_one])
 change ((theta g)⁻¹).1ᵀ=g.1;rw[z26]
 rw[h,transpose_transpose])
lemma z1R {k:SL3}(hk:k∈SO3):theta k=k:=SL3.ext (by
 change (k⁻¹).1ᵀ=k.1
 rw[z2N hk,transpose_transpose])
lemma z4e:ContMDiff zM zM ∞ theta:=by
 refine z0O ?_
 let q:(Fin 3→Fin 3→ℝ) →L[ℝ] (Fin 3→Fin 3→ℝ) :=
   LinearMap.toContinuousLinearMap
     { toFun:=fun f i j=>f j i,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 exact fun g=>q.contDiff.contDiffAt.contMDiffAt.comp g
   ((z0l g⁻¹).comp g (contMDiff_inv zM ∞ g))
lemma SL3.one_val:(1:SL3).1=1:=rfl
lemma SL3.mul_val (a b:SL3):(a*b).1=a.1*b.1:=rfl
lemma SL3.inv_val (a:SL3):(a⁻¹).1=a.1.adjugate:=rfl
def z0g (A:Mat3) (j:Fin 3):Fin 3→ℝ:=fun i=>A i j
lemma z15 (g:SL3):z0g g.1 0≠0:=by
 intro h
 have h0:g.1.det=0:=by
  have:∀ i:Fin 3,g.1 i 0=0:=fun i=>congr_fun h i
  simp[det_fin_three,this]
 linarith [g.2]
lemma zZ {v:Fin 3→ℝ}(hv:v≠0):0 < zx v:=by
 refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Ne.symm fun h=>hv ?_)
 ext i
 have q:v i^2≤0:=by
  rw[←h]
  exact Finset.single_le_sum (f:=fun r:Fin 3=>v r^2)
   (fun r _=>sq_nonneg _) (Finset.mem_univ i)
 change v i=0;nlinarith [sq_nonneg (v i)]
def iwA0 (g:SL3):ℝ:=sqrt (zx (z0g g.1 0))
lemma zw (g:SL3):0 < iwA0 g :=sqrt_pos.mpr (zZ (z15 g))
def z3o (g:SL3):Fin 3→ℝ:=(iwA0 g)⁻¹ • z0g g.1 0
lemma z4Y (g:SL3):zx (z3o g)=1:=by
 have q:=zZ (z15 g);simp only[z3o,iwA0,zx,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum] at q ⊢;rw[inv_pow,sq_sqrt q.le,inv_mul_cancel₀ q.ne']
def z6T (g:SL3):Fin 3→ℝ :=z0g g.1 1-z0a (z3o g) (z0g g.1 1)•z3o g
lemma z5p (g:SL3):z0a (z3o g) (z6T g)=0:=by
 have q:=z4Y g;simp only[z6T,z0a,zx,sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at q ⊢
 linear_combination -(z3o g 0*z0g g.1 1 0+z3o g 1*z0g g.1 1 1 + z3o g 2*z0g g.1 1 2)*q
lemma z3U (g:SL3):z6T g≠0:=by
 intro h
 set c:=z0a (z3o g) (z0g g.1 1)
 have q:∀ i:Fin 3,g.1 i 1=c*(iwA0 g)⁻¹ * g.1 i 0:=fun i=>by
  have hi:g.1 i 1-c*((iwA0 g)⁻¹ * g.1 i 0)=0:=congr_fun h i;linarith
 have hd:g.1.det=0:=by simp[det_fin_three,q];ring
 linarith [g.2]
def iwA1 (g:SL3):ℝ:=sqrt (zx (z6T g))
lemma z0d (g:SL3):0 < iwA1 g :=sqrt_pos.mpr (zZ (z3U g))
def z5P (g:SL3):Fin 3→ℝ:=(iwA1 g)⁻¹ • z6T g
lemma z5X (g:SL3):zx (z5P g)=1:=by
 have q:=zZ (z3U g);simp only[z5P,iwA1,zx,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum] at q ⊢;rw[inv_pow,sq_sqrt q.le,inv_mul_cancel₀ q.ne']
lemma z3G (g:SL3):z0a (z3o g) (z5P g)=0:=by
 have h:=z5p g;simp only[z5P,z0a,Pi.smul_apply,smul_eq_mul,sum_univ_three] at h ⊢
 linear_combination (iwA1 g)⁻¹ * h
def iwA2 (g:SL3):ℝ:=(iwA0 g*iwA1 g)⁻¹
lemma z2h (g:SL3):0 < iwA2 g :=inv_pos.mpr (mul_pos (zw g) (z0d g))
def iwK (g:SL3):SO3 :=
 let h:=z3q (z4Y g) (z5X g) (z3G g)
 ⟨⟨z1j (z3o g) (z5P g) (z19 (z3o g) (z5P g)),
   by rw[←h.choose_spec.2];exact h.choose.2⟩,
  by change (z1j _ _ _)ᵀ*z1j _ _ _=1;rw[←h.choose_spec.2];exact h.choose_spec.1⟩
def z9 (a0 a1:ℝ) (h0:a0≠0) (h1:a1≠0):SL3 :=
 ⟨diagonal ![a0,a1,(a0*a1)⁻¹],by
  simp[det_diagonal,Fin.prod_univ_three];field_simp⟩
lemma z1t:z9 1 1 one_ne_zero one_ne_zero=1:=by
 apply SL3.ext;change diagonal _=1;rw[one_mul,inv_one,←Matrix.diagonal_one];congr 1;funext i;fin_cases i<;>rfl
lemma z5H {a0 a1 b0 b1:ℝ}(ha0:a0≠0) (ha1:a1≠0) (hb0:b0≠0) (hb1:b1≠0) : z9 a0 a1 ha0 ha1*z9 b0 b1 hb0 hb1 = z9 (a0*b0) (a1*b1) (mul_ne_zero ha0 hb0) (mul_ne_zero ha1 hb1):=by
 apply SL3.ext;simp only[z9,SL3.mul_val,Matrix.diagonal_mul_diagonal]
 congr 1;funext i;fin_cases i<;>simp;ring
lemma z2P {a0 a1:ℝ}(h0:a0≠0) (h1:a1≠0) : (z9 a0 a1 h0 h1)⁻¹ = z9 a0⁻¹ a1⁻¹ (inv_ne_zero h0) (inv_ne_zero h1):=by
 apply mul_left_cancel (a:=z9 a0 a1 h0 h1)
 rw[mul_inv_cancel,z5H]
 convert z1t.symm<;>field_simp
def zj (n:SL3):Prop :=(∀ i:Fin 3,n.1 i i=1)∧n.1 1 0=0∧n.1 2 0=0∧n.1 2 1=0
lemma z00:zj 1 :=
 ⟨fun i=>by fin_cases i<;>rfl,rfl,rfl,rfl⟩
lemma z2i {i j:Fin 3}(h:i < j) (t:ℝ):zj (z5 i j h.ne t):=by
 have ne:∀ a b:Fin 3,b≤a → ¬(i=a∧j=b):=fun a b _ ⟨_,_⟩=>by omega
 simp only[zj,z5,transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,Fin.reduceEq,ne _ _ le_rfl,ne 1 0 (by omega),ne 2 0 (by omega),ne 2 1 (by omega), ↓reduceIte,add_zero,implies_true,and_self]
lemma z4f {n1 n2:SL3}(h1:zj n1) (h2:zj n2) : zj (n1*n2):=by
 rcases h1 with⟨d1,a1,b1,c1⟩;rcases h2 with⟨d2,a2,b2,c2⟩;refine⟨fun i => ?_, ?_, ?_, ?_⟩
 · fin_cases i <;> simp[SL3.mul_val,mul_apply,sum_univ_three,d1,d2,a1,b1,c1,a2,b2,c2]
 · simp[SL3.mul_val,mul_apply,sum_univ_three,a1,a2,b2]
 · simp[SL3.mul_val,mul_apply,sum_univ_three,b1,c1,a2,b2]
 · simp[SL3.mul_val,mul_apply,sum_univ_three,b1,c1,c2]
lemma z2V {n:SL3}(h:zj n):zj n⁻¹ := by
 rcases h with⟨d,a,b,c⟩;have q:(n⁻¹).1=n.1.adjugate:=rfl;refine⟨fun i => ?_, ?_, ?_, ?_⟩
 · fin_cases i<;>simp[q,Matrix.adjugate_fin_three,d,a,b,c]
 · simp[q,Matrix.adjugate_fin_three,a,b]
 · simp[q,Matrix.adjugate_fin_three,a,b,c]
 · simp[q,Matrix.adjugate_fin_three,b,c]
lemma z4J {a0 a1:ℝ}(h0:a0≠0) (h1:a1≠0) {n:SL3} (hn:zj n) : zj ((z9 a0 a1 h0 h1)⁻¹ * n*z9 a0 a1 h0 h1):=by
 rcases hn with⟨d,a,b,c⟩;rw[z2P];refine⟨fun i => ?_, ?_, ?_, ?_⟩
 · fin_cases i <;> simp[z9,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,d]<;>field_simp
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,a]
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,b]
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,c]
lemma z0C (g:SL3) : ∃ n:SL3,zj n ∧ g=(iwK g).1*z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne'*n:=by
 have A:=(zw g).ne';have z:=(z0d g).ne'
 set d:=z9 (iwA0 g) (iwA1 g) A z
 set b:=((iwK g).1)⁻¹ * g
 have C:(((iwK g).1)⁻¹).1=((iwK g).1).1ᵀ:=z2N (iwK g).2
 have q:∀ i j:Fin 3,b.1 i j = z0a (![z3o g,z5P g,z19 (z3o g) (z5P g)] i) (z0g g.1 j):=by
   intro i j;change (((iwK g).1)⁻¹.1*g.1) i j=_;rw[C];simp[iwK,z1j,mul_apply,z0a,z0g]
 have y:z0g g.1 0=iwA0 g•z3o g:=by
   simp[z3o,smul_smul,mul_inv_cancel₀ A]
 have Q:z0g g.1 1=iwA1 g•z5P g+z0a (z3o g) (z0g g.1 1)•z3o g:=by
   simp[z5P,z6T,smul_smul,mul_inv_cancel₀ z]
 have e:=z4Y g;have f:=z5X g;have J:=z3G g
 have m:b.1 0 0=iwA0 g:=by
   rw[q,y];dsimp only[cons_val_zero];simp only[z0a,zx,Pi.smul_apply,smul_eq_mul,sum_univ_three] at e ⊢
   linear_combination iwA0 g*e
 have k:b.1 1 0=0:=by
   rw[q,y];dsimp only[cons_val_one,cons_val_zero];simp only[z0a,Pi.smul_apply,smul_eq_mul,sum_univ_three] at J ⊢
   linear_combination iwA0 g*J
 have l:b.1 2 0=0:=by
   rw[q,y];simp[z0a,z19,Pi.smul_apply,smul_eq_mul,sum_univ_three];ring
 have Y:b.1 1 1=iwA1 g:=by
   rw[q,Q];dsimp only[cons_val_one,cons_val_zero]
   set c:=z0a (z3o g) (z0g g.1 1)
   simp only[z0a,zx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_univ_three] at f J ⊢
   linear_combination iwA1 g*f+c*J
 have o:b.1 2 1=0:=by
   rw[q,Q]
   have x:∀ u v:Fin 3→ℝ,z0a (z19 u v) u=0∧z0a (z19 u v) v=0 :=
     fun u v=>⟨by simp[z0a,z19,sum_univ_three];ring,
                 by simp[z0a,z19,sum_univ_three];ring⟩
   have r:∀ w u v:Fin 3→ℝ,∀ s t:ℝ,
       z0a w (s•u+t•v)=s*z0a w u+t*z0a w v:=fun w u v s t=>by
     simp[z0a,sum_univ_three];ring
   change z0a (z19 (z3o g) (z5P g)) _=0;rw[r,(x _ _).1,(x _ _).2];ring
 have B:b.1 2 2=(iwA0 g*iwA1 g)⁻¹ := by
   have a:b.1.det=1:=b.2
   have p:b.1.det=iwA0 g*iwA1 g*b.1 2 2:=by
     simp[det_fin_three,m,k,l,Y,o]
   rw[p] at a;exact eq_inv_of_mul_eq_one_right a
 refine⟨d⁻¹ * b, ?_,by simp[b,mul_assoc]⟩
 rw[z2P];refine⟨fun i => ?_, ?_, ?_, ?_⟩
 · fin_cases i<;>simp[z9,SL3.mul_val,Matrix.diagonal_mul,m,Y,B]<;>field_simp
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,k]
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,l]
 · simp[z9,SL3.mul_val,Matrix.diagonal_mul,o]
lemma z2j {g:SL3}{k:SO3}{a0 a1:ℝ}(ha0:0 < a0) (ha1:0 < a1) {n:SL3}(hn:zj n) (hg:g=k.1*z9 a0 a1 ha0.ne' ha1.ne'*n) : iwK g=k∧iwA0 g=a0∧iwA1 g=a1:=by
 obtain⟨n0,o,r⟩:=z0C g
 set d0:=z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne'
 set d:=z9 a0 a1 ha0.ne' ha1.ne'
 set u:=((iwK g).1)⁻¹ * k.1
 have q:u∈SO3:=SO3.mul_mem (SO3.inv_mem (iwK g).2) k.2
 have f:u=d0*(n0*n⁻¹)*d⁻¹ := by
   have m:(iwK g).1*d0*n0=k.1*d*n:=r.symm.trans hg
   calc u=((iwK g).1)⁻¹ * (((iwK g).1*d0*n0)*n⁻¹ * d⁻¹):=by
         rw[m];simp[u,mul_assoc]
     _=d0*(n0*n⁻¹)*d⁻¹ := by simp[mul_assoc]
 rcases z4f o (z2V hn) with⟨dm,am,bm,cm⟩
 have hlow:u.1 1 0=0∧u.1 2 0=0∧u.1 2 1=0 ∧ u.1 0 0=iwA0 g*a0⁻¹ ∧ u.1 1 1=iwA1 g*a1⁻¹ ∧ u.1 2 2=(iwA0 g*iwA1 g)⁻¹ * (a0*a1):=by
   have y:∀ i j:Fin 3,u.1 i j = ![iwA0 g,iwA1 g,(iwA0 g*iwA1 g)⁻¹] i*(n0*n⁻¹).1 i j *
         ![a0⁻¹,a1⁻¹,(a0⁻¹ * a1⁻¹)⁻¹] j:=fun i j=>by
     rw[f,z2P];simp[d0,z9,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal]
   refine⟨by simp[y,am],by simp[y,bm],by simp[y,cm],
     by simp[y,dm 0],by simp[y,dm 1],by
       rw[y,dm 2];change (iwA0 g*iwA1 g)⁻¹ * 1*(a0⁻¹ * a1⁻¹)⁻¹ = _
       rw[_root_.mul_inv_rev a0⁻¹ a1⁻¹,inv_inv,inv_inv,mul_one,mul_comm a1 a0]⟩
 rcases hlow with⟨hl10,hl20,hl21,hd00,hd11,hd22⟩;have v:0 < u.1 0 0:=hd00▸mul_pos (zw g) (inv_pos.mpr ha0);have z:0 < u.1 1 1:=hd11▸mul_pos (z0d g) (inv_pos.mpr ha1);have x:0 < u.1 2 2 :=hd22▸mul_pos (inv_pos.mpr (mul_pos (zw g) (z0d g))) (mul_pos ha0 ha1)
 have t:u.1 0 0^2=1:=by
   have:=congr_fun (congr_fun q 0) 0;simp[mul_apply,sum_univ_three,hl10,hl20,sq] at this ⊢;exact this
 have J:u.1 0 0=1:=by nlinarith
 have a:u.1 0 1=0∧u.1 0 2=0:=by
   have:=congr_fun (congr_fun (z2g q) 0) 0;simp[mul_apply,sum_univ_three,J,←sq] at this
   exact⟨by nlinarith [sq_nonneg (u.1 0 1),sq_nonneg (u.1 0 2)],
     by nlinarith [sq_nonneg (u.1 0 1),sq_nonneg (u.1 0 2)]⟩
 have s:u.1 1 1^2=1:=by
   have:=congr_fun (congr_fun q 1) 1;simp[mul_apply,sum_univ_three,a.1,hl21,sq] at this ⊢;exact this
 have Q:u.1 1 1=1:=by nlinarith
 have c:u.1 1 2=0:=by
   have:=congr_fun (congr_fun (z2g q) 1) 1;simp[mul_apply,sum_univ_three,hl10,Q,←sq] at this;nlinarith [sq_nonneg (u.1 1 2)]
 have w:u.1 2 2^2=1:=by
   have:=congr_fun (congr_fun q 2) 2;simp[mul_apply,sum_univ_three,a.2,c,sq] at this ⊢;exact this
 have l:u.1 2 2=1:=by nlinarith
 have p:u=1:=by
   apply SL3.ext;ext i j
   change u.1 i j=(1:Mat3) i j
   fin_cases i<;>fin_cases j
   · exact J
   · exact a.1
   · exact a.2
   · exact hl10
   · exact Q
   · exact c
   · exact hl20
   · exact hl21
   · exact l
 have e:iwK g=k:=zB (inv_mul_eq_one.mp p);have b:iwA0 g=a0:=eq_of_mul_inv_eq_one (hd00▸J);have Y:iwA1 g=a1:=eq_of_mul_inv_eq_one (hd11▸Q);exact⟨e,b,Y⟩
lemma z2a (k:SO3):iwK k.1=k∧iwA0 k.1=1∧iwA1 k.1=1∧iwA2 k.1=1:=by
 have h:=z2j (g:=k.1) (k:=k) one_pos one_pos z00
  (by simp[z1t])
 exact⟨h.1,h.2.1,h.2.2,by simp[iwA2,h.2.1,h.2.2]⟩
lemma z2b (g:SL3) {a0 a1:ℝ}(ha0:0 < a0) (ha1:0 < a1) {n:SL3}
  (hn:zj n) :
  let h:=g*z9 a0 a1 ha0.ne' ha1.ne'*n
  iwK h=iwK g∧iwA0 h=iwA0 g*a0∧iwA1 h=iwA1 g*a1 ∧
   iwA2 h=iwA2 g*(a0*a1)⁻¹ := by
 intro h;obtain⟨n0,Q,Y⟩:=z0C g
 set d0:=z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne'
 set d:=z9 a0 a1 ha0.ne' ha1.ne'
 have y:=mul_pos (zw g) ha0;have q:=mul_pos (z0d g) ha1;have j:d0*d=z9 (iwA0 g*a0) (iwA1 g*a1) y.ne' q.ne' :=z5H _ _ _ _
 set n':=(d⁻¹ * n0*d)*n
 have a:zj n':=z4f (z4J ha0.ne' ha1.ne' Q) hn
 have J:h=(iwK g).1*z9 (iwA0 g*a0) (iwA1 g*a1) y.ne' q.ne'*n':=by
  change g*d*n=(iwK g).1*z9 (iwA0 g*a0) (iwA1 g*a1) y.ne' q.ne' * ((d⁻¹ * n0*d)*n);rw[←j];conv_lhs=>rw[Y]
  simp only[mul_assoc,mul_inv_cancel_left]
 rcases z2j y q a J with⟨hk,h0,h1⟩
 exact⟨hk,h0,h1,by simp only[iwA2,h0,h1,_root_.mul_inv_rev];ring⟩
lemma z2A (g1 g2:SL3) : iwK (g1*g2)=iwK (g1*(iwK g2).1) ∧ iwA0 (g1*g2)=iwA0 (g1*(iwK g2).1)*iwA0 g2 ∧ iwA1 (g1*g2)=iwA1 (g1*(iwK g2).1)*iwA1 g2 ∧ iwA2 (g1*g2)=iwA2 (g1*(iwK g2).1)*iwA2 g2:=by
 obtain⟨n,hn,q⟩:=z0C g2
 have y:g1*g2 = (g1*(iwK g2).1)*z9 (iwA0 g2) (iwA1 g2) (zw g2).ne' (z0d g2).ne'*n:=by
  conv_lhs=>rw[q]
  simp[mul_assoc]
 rw[y];exact z2b (g1*(iwK g2).1) (zw g2) (z0d g2) hn
lemma z3V (k:SO3) (g:SL3) : iwK (k.1*g)=k*iwK g∧iwA0 (k.1*g)=iwA0 g ∧ iwA1 (k.1*g)=iwA1 g∧iwA2 (k.1*g)=iwA2 g:=by
 obtain⟨n,hn,hg⟩:=z0C g
 have q:k.1*g=(k*iwK g).1 *
   z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne'*n:=by
  conv_lhs=>rw[hg]
  simp[mul_assoc]
 rcases z2j (zw g) (z0d g) hn q with⟨hk,h0,h1⟩
 exact⟨hk,h0,h1,by simp[iwA2,h0,h1]⟩
lemma z2k (g:SL3) : iwA2 g=(sqrt (zx (z0g (theta g).1 2)))⁻¹ := by
 obtain⟨n,hn,hg⟩:=z0C g;rcases z2V hn with⟨dn,an,bn,cn⟩
 have a:theta g=(iwK g).1 *
     theta (z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne')*theta n:=by
   conv_lhs=>rw[hg]
   simp[map_mul,z1R (iwK g).2,mul_assoc]
 have y:z0g (theta g).1 2=(iwA2 g)⁻¹ • z0g (iwK g).1.1 2:=by
   ext i
   have Q:=(zw g).ne';have J:=(z0d g).ne'
   have Y:(theta (z9 (iwA0 g) (iwA1 g) Q J)).1 = diagonal ![(iwA0 g)⁻¹,(iwA1 g)⁻¹,iwA0 g*iwA1 g]:=by
     change ((z9 (iwA0 g) (iwA1 g) Q J)⁻¹).1ᵀ=_;rw[z2P];simp only[z9,Matrix.diagonal_transpose]
     congr 1;funext r;fin_cases r<;>simp;ring
   have b:∀ r:Fin 3,(theta n).1 r 2=if r=2 then 1 else 0:=by
     intro r;change (n⁻¹).1 2 r=_
     fin_cases r
     · exact bn
     · exact cn
     · exact dn 2
   rw[a];simp[z0g,SL3.mul_val,mul_apply,Y,b,diagonal,iwA2,mul_comm]
 have j:zx (z0g (iwK g).1.1 2)=1:=by
   have:=congr_fun (congr_fun (iwK g).2 2) 2;simpa[zx,z0g,mul_apply,sq] using this
 have q:0 < (iwA2 g)⁻¹ := inv_pos.mpr (z2h g);rw[y];simp only[zx,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum] at j ⊢;rw[j,mul_one,sqrt_sq q.le,inv_inv]
def z04:Fin 4→Fin 3→ℝ
 | 0 => ![1,1,1]
 | 1 => ![1, -1, -1]
 | 2 => ![-1,1, -1]
 | 3 => ![-1, -1,1]
def zb (r:Fin 4):SO3 :=
 ⟨⟨diagonal (z04 r),by
   rw[det_diagonal,Fin.prod_univ_three];fin_cases r<;>(dsimp only[z04];simp only[Matrix.cons_val];norm_num)⟩,
  by
   change (diagonal (z04 r))ᵀ*diagonal (z04 r)=1;rw[Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal];rw[←Matrix.diagonal_one];congr 1;funext i
   fin_cases r<;>fin_cases i<;>(dsimp only[z04,Pi.mul_apply,Pi.one_apply];norm_num)⟩
def zc (r:Fin 4):ℂ:=((z04 r 0:ℝ):ℂ)
lemma z2Q (r:Fin 4):‖zc r‖=1:=by
 fin_cases r<;>(dsimp only[zc,z04];simp only[Matrix.cons_val,ofReal_one,ofReal_neg,norm_neg,norm_one])
lemma z3H (r:Fin 4):zc r*zc r=1:=by
 fin_cases r<;>(dsimp only[zc,z04];norm_num)
def z4K (r s:Fin 4):Fin 4 := ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] r s
lemma z0h:zb 0=1:=by
 apply zB;apply SL3.ext;change diagonal (z04 0)=1;rw[←Matrix.diagonal_one];congr 1;funext i;fin_cases i<;>rfl
lemma z2B (r s:Fin 4):zb r*zb s=zb (z4K r s):=by
 apply zB;apply SL3.ext
 simp only[Subgroup.coe_mul,zb,SL3.mul_val,Matrix.diagonal_mul_diagonal]
 congr 1;ext i;fin_cases r<;>fin_cases s<;>fin_cases i<;>(dsimp only[z04,z4K,Pi.mul_apply];norm_num)
lemma z5Y (r s:Fin 4):zc (z4K r s)=zc r*zc s:=by
 fin_cases r<;>fin_cases s<;>(dsimp only[zc,z04,z4K];norm_num)
lemma z1O (s:Fin 4):Function.Bijective (fun r=>z4K s r) :=
 Function.Involutive.bijective fun r=>by revert s r;decide
lemma z1E (g:SL3) (r:Fin 4) : iwK (g*(zb r).1)=iwK g*zb r ∧ iwA0 (g*(zb r).1)=iwA0 g ∧ iwA1 (g*(zb r).1)=iwA1 g ∧ iwA2 (g*(zb r).1)=iwA2 g:=by
 obtain⟨n,hn,hg⟩:=z0C g
 set d:=z9 (iwA0 g) (iwA1 g) (zw g).ne' (z0d g).ne'
 set m:=(zb r).1
 have y:m⁻¹ * d*m=d:=by
   have hm2:m*m=1:=by
     have:=congrArg Subtype.val (z2B r r)
     have hrr:z4K r r=0:=by fin_cases r<;>rfl
     rw[hrr,z0h] at this;exact this
   have hmi:m⁻¹ = m:=inv_eq_of_mul_eq_one_right hm2;rw[hmi];apply SL3.ext
   simp only[m,zb,d,z9,SL3.mul_val,Matrix.diagonal_mul_diagonal]
   congr 1;ext i;fin_cases r<;>fin_cases i<;>simp[z04]
 have j:zj (m⁻¹ * n*m):=by
   have hm2:m*m=1:=by
     have:=congrArg Subtype.val (z2B r r)
     have hrr:z4K r r=0:=by fin_cases r<;>rfl
     rw[hrr,z0h] at this;exact this
   have hmi:m⁻¹ = m:=inv_eq_of_mul_eq_one_right hm2;rw[hmi];rcases hn with⟨dn,an,bn,cn⟩;refine⟨fun i => ?_, ?_, ?_, ?_⟩
   · fin_cases r<;>fin_cases i <;> simp[m,zb,z04,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,dn]
   · simp[m,zb,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,an]
   · simp[m,zb,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,bn]
   · simp[m,zb,SL3.mul_val,Matrix.diagonal_mul,Matrix.mul_diagonal,cn]
 have q:g*m=(iwK g*zb r).1*d*(m⁻¹ * n*m):=by
   calc g*m=(iwK g).1*d*n*m:=by conv_lhs=>rw[hg]
     _=(iwK g).1*m*(m⁻¹ * d*m)*(m⁻¹ * n*m):=by
           simp only[mul_assoc,mul_inv_cancel_left]
     _=(iwK g*zb r).1*d*(m⁻¹ * n*m):=by rw[y];rfl
 rcases z2j (zw g) (z0d g) j q with⟨hk,h0,h1⟩
 exact⟨hk,h0,h1,by simp[iwA2,h0,h1]⟩
def z05 (a0 a2:ℝ):ℂ :=((a0⁻¹ * a2:ℝ):ℂ) * Complex.exp (Complex.I*((log a2-log a0:ℝ):ℂ))
lemma z33:z05 1 1=1:=by simp[z05]
lemma z5b {a0 a2 b0 b2:ℝ}(Q:0 < a0) (J:0 < a2) (j:0 < b0) (y:0 < b2) : z05 (a0*b0) (a2*b2)=z05 a0 a2*z05 b0 b2:=by
 simp only[z05,log_mul Q.ne' j.ne',log_mul J.ne' y.ne',_root_.mul_inv_rev,ofReal_mul,ofReal_sub,ofReal_add]
 have q : Complex.I*((↑(log a2) + ↑(log b2))-(↑(log a0) + ↑(log b0))) = Complex.I*(↑(log a2) - ↑(log a0)) +
   Complex.I*(↑(log b2) - ↑(log b0)):=by ring
 rw[q,Complex.exp_add];ring
lemma z3x {a0 a2:ℝ}(y:0 < a0) (q:0 < a2) : ‖z05 a0 a2‖=a0⁻¹ * a2:=by
 rw[z05,norm_mul,mul_comm Complex.I,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr y.le) q.le)]
lemma z5q {a0 a2:ℝ}(y:0 < a0) (q:0 < a2) : z05 a0 a2≠0:=by
 intro h;have:=z3x y q;rw[h,norm_zero] at this;linarith [mul_pos (inv_pos.mpr y) q]
def iwMult (g:SL3):ℂ:=z05 (iwA0 g) (iwA2 g)
def iwJac (g:SL3):ℝ:=(iwA0 g)⁻¹ ^ 2*(iwA2 g)^2
lemma z2C (g:SL3):0 < iwJac g :=mul_pos (sq_pos_of_pos (inv_pos.mpr (zw g))) (sq_pos_of_pos (z2h g))
lemma z6H (g:SL3):‖iwMult g‖=(iwA0 g)⁻¹ * iwA2 g :=z3x (zw g) (z2h g)
lemma zv (g:SL3):‖iwMult g‖ ^ 2=iwJac g:=by
 rw[z6H,iwJac,mul_pow]
lemma z5Z (g:SL3):iwMult g≠0 :=z5q (zw g) (z2h g)
lemma z2D (k:SO3):iwMult k.1=1:=by
 rcases z2a k with⟨_,h0,_,h2⟩;simp[iwMult,h0,h2,z33]
lemma z6k (k:SO3):iwJac k.1=1:=by
 rw[←zv,z2D];simp
lemma z3b (k:SO3) (g:SL3):iwMult (k.1*g)=iwMult g:=by
 rcases z3V k g with⟨_,h0,_,h2⟩;simp[iwMult,h0,h2]
lemma z6c (k:SO3) (g:SL3):iwJac (k.1*g)=iwJac g:=by
 rw[←zv,z3b,zv]
lemma z3c (g1 g2:SL3) : iwMult (g1*g2)=iwMult (g1*(iwK g2).1)*iwMult g2:=by
 rcases z2A g1 g2 with⟨_,h0,_,h2⟩;simp only[iwMult,h0,h2];exact z5b (zw _) (z2h _) (zw _) (z2h _)
lemma z3y (g1 g2:SL3) : iwJac (g1*g2)=iwJac (g1*(iwK g2).1)*iwJac g2:=by
 rw[←zv,z3c,norm_mul,mul_pow,zv,zv]
lemma z1k (g:SL3) {a0 a1:ℝ}(ha0:0 < a0) (ha1:0 < a1) {n:SL3} (hn:zj n) : iwMult (g*z9 a0 a1 ha0.ne' ha1.ne'*n) = iwMult g*z05 a0 (a0*a1)⁻¹ := by
 rcases z2b g ha0 ha1 hn with⟨_,h0,_,h2⟩;simp only[iwMult,h0,h2];exact z5b (zw g) (z2h g) ha0 (inv_pos.mpr (mul_pos ha0 ha1))
lemma z6r (g:SL3) {a0 a1:ℝ}(ha0:0 < a0) (ha1:0 < a1) {n:SL3} (hn:zj n) : iwJac (g*z9 a0 a1 ha0.ne' ha1.ne'*n) = iwJac g*(a0⁻¹ ^ 2*((a0*a1)⁻¹)^2):=by
 rw[←zv,z1k g ha0 ha1 hn,norm_mul,mul_pow,zv,z3x ha0 (inv_pos.mpr (mul_pos ha0 ha1)),mul_pow]
lemma z1F (g:SL3) (r:Fin 4):iwMult (g*(zb r).1)=iwMult g:=by
 rcases z1E g r with⟨_,h0,_,h2⟩;simp[iwMult,h0,h2]
lemma z4g (g:SL3) (r:Fin 4):iwJac (g*(zb r).1)=iwJac g:=by
 rw[←zv,z1F,zv]
lemma zf (i j:Fin 3) : ContMDiff zM zR ∞ (fun g:SL3=>g.1 i j):=by
 let q:(Fin 3→Fin 3→ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ := fun _ : Fin 3=>ℝ) j).comp
   (ContinuousLinearMap.proj (R:=ℝ) (φ := fun _ : Fin 3=>Fin 3→ℝ) i)
 exact fun g=>q.contDiff.contDiffAt.contMDiffAt.comp g (z0l g)
lemma z3d {f:SL3→ℝ}(hf:ContMDiff zM zR ∞ f) (hpos:∀ g,0 < f g) : ContMDiff zM zR ∞ (fun g=>sqrt (f g)) :=
 fun g=>((contDiffAt_id.sqrt (hpos g).ne').contMDiffAt).comp g (hf g)
lemma z1G {f:SL3→ℝ}(hf:ContMDiff zM zR ∞ f) (hnz:∀ g,f g≠0) : ContMDiff zM zR ∞ (fun g=>(f g)⁻¹) :=
 fun g=>((contDiffAt_inv ℝ (hnz g)).contMDiffAt).comp g (hf g)
lemma z2l:ContMDiff zM zR ∞ iwA0:=by
 refine z3d ?_ (fun g=>zZ (z15 g))
 simp only[zx,z0g,sq];exact ContMDiff.sum fun i _=>(zf i 0).mul (zf i 0)
lemma z0n (i:Fin 3):ContMDiff zM zR ∞ (fun g=>z3o g i) :=(z1G z2l fun g=>(zw g).ne').mul (zf i 0)
lemma z3e (i:Fin 3):ContMDiff zM zR ∞ (fun g=>z6T g i):=by
 have q:ContMDiff zM zR ∞ (fun g=>z0a (z3o g) (z0g g.1 1)) :=ContMDiff.sum fun r _=>(z0n r).mul (zf r 1)
 exact (zf i 1).sub (q.mul (z0n i))
lemma z4n:ContMDiff zM zR ∞ iwA1:=by
 refine z3d ?_ (fun g=>zZ (z3U g))
 simp only[zx,sq];exact ContMDiff.sum fun i _=>(z3e i).mul (z3e i)
lemma z0S (i:Fin 3):ContMDiff zM zR ∞ (fun g=>z5P g i) :=(z1G z4n fun g=>(z0d g).ne').mul (z3e i)
lemma z4o:ContMDiff zM zR ∞ iwA2 :=z1G (z2l.mul z4n)
  fun g=>(mul_pos (zw g) (z0d g)).ne'
lemma z4L (i j:Fin 3) : ContMDiff zM zR ∞ (fun g=>(iwK g).1.1 i j):=by
 fin_cases j
 · exact z0n i
 · exact z0S i
 · fin_cases i<;>dsimp[iwK,z1j,z19]
   · exact ((z0n 1).mul (z0S 2)).sub
       ((z0n 2).mul (z0S 1))
   · exact ((z0n 2).mul (z0S 0)).sub
       ((z0n 0).mul (z0S 2))
   · exact ((z0n 0).mul (z0S 1)).sub
       ((z0n 1).mul (z0S 0))
lemma z3r:ContMDiff zM zM ∞ (fun g=>(iwK g).1) :=z0O (contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr fun j=>z4L i j)
lemma z0o:Continuous iwK :=Continuous.subtype_mk z3r.continuous fun g=>(iwK g).2
lemma z0P:ContMDiff zM zC ∞ iwMult:=by
 have q:ContMDiff zM zR ∞ (fun g=>log (iwA0 g)) :=fun g=>((Real.contDiffAt_log.mpr (zw g).ne').contMDiffAt).comp g (z2l g)
 have y:ContMDiff zM zR ∞ (fun g=>log (iwA2 g)) :=fun g=>((Real.contDiffAt_log.mpr (z2h g).ne').contMDiffAt).comp g (z4o g)
 have b:ContMDiff zM zR ∞ (fun g=>(iwA0 g)⁻¹ * iwA2 g) :=(z1G z2l fun x=>(zw x).ne').mul z4o
 have hθ : ContMDiff zM zR ∞ (fun g=>log (iwA2 g)-log (iwA0 g)) :=y.sub q
 have J:ContMDiff zM zR ∞
   (fun g=>Real.cos (log (iwA2 g)-log (iwA0 g))) :=
  fun g=>Real.contDiff_cos.contDiffAt.contMDiffAt.comp g (hθ g)
 have j:ContMDiff zM zR ∞
   (fun g=>Real.sin (log (iwA2 g)-log (iwA0 g))) :=
  fun g=>Real.contDiff_sin.contDiffAt.contMDiffAt.comp g (hθ g)
 have a:ContMDiff zM zC ∞
   (fun g=>(((iwA0 g)⁻¹ * iwA2 g * Real.cos (log (iwA2 g)-log (iwA0 g)):ℝ):ℂ)) :=
  fun g=>Complex.ofRealCLM.contDiff.contDiffAt.contMDiffAt.comp g ((b.mul J) g)
 have Q:ContMDiff zM zC ∞
   (fun g=>(((iwA0 g)⁻¹ * iwA2 g * Real.sin (log (iwA2 g)-log (iwA0 g)):ℝ):ℂ)*Complex.I) :=
  fun g=>((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).contDiff.contDiffAt.contMDiffAt.comp g
   (Complex.ofRealCLM.contDiff.contDiffAt.contMDiffAt.comp g ((b.mul j) g))
 have Y:iwMult=fun g => (((iwA0 g)⁻¹ * iwA2 g*Real.cos (log (iwA2 g)-log (iwA0 g)):ℝ):ℂ) + (((iwA0 g)⁻¹ * iwA2 g*Real.sin (log (iwA2 g)-log (iwA0 g)):ℝ):ℂ) *
    Complex.I:=by
  ext g;simp only[iwMult,z05];rw[mul_comm Complex.I,Complex.exp_mul_I,←ofReal_cos,←ofReal_sin];push_cast;ring
 rw[Y];exact a.add Q
lemma z0u:Continuous iwJac:=by
 have:iwJac=fun g=>‖iwMult g‖ ^ 2:=funext fun g=>(zv g).symm
 rw[this];exact z0P.continuous.norm.pow 2
abbrev R3:=Fin 3→ℝ
def nbar (p:R3):SL3 :=
 ⟨!![1,0,0;p 0,1,0;p 2+p 1*p 0,p 1,1],by
  simp[det_fin_three]⟩
lemma z01:Continuous nbar:=by
 refine continuous_induced_rng.mpr (z6.symm.continuous.comp ?_)
 refine continuous_pi fun i=>continuous_pi fun j => ?_
 have q:∀ k:Fin 3,Continuous fun p:R3=>p k:=continuous_apply
 fin_cases i<;>fin_cases j
 · exact continuous_const
 · exact continuous_const
 · exact continuous_const
 · exact q 0
 · exact continuous_const
 · exact continuous_const
 · exact (q 2).add ((q 1).mul (q 0))
 · exact q 1
 · exact continuous_const
lemma z60 (p:R3) : iwJac (nbar p) = ((1+p 0^2+(p 2+p 1*p 0)^2)*(1+p 1^2+p 2^2))⁻¹ := by
 have q:0 < 1+p 0^2+(p 2+p 1*p 0)^2:=o3p _ _;have J:0 < 1+p 1^2+p 2^2:=o3p _ _
 have Y:iwA0 (nbar p)^2=1+p 0^2+(p 2+p 1*p 0)^2:=by
  have hv:zx (z0g (nbar p).1 0)=1+p 0^2+(p 2+p 1*p 0)^2:=by
   simp[zx,z0g,nbar,sum_univ_three]
  rw[iwA0,hv,sq_sqrt q.le]
 have Q:(theta (nbar p)).1 = !![1, -p 0, -p 2; 0,1, -p 1; 0,0,1]:=by
  change ((nbar p)⁻¹).1ᵀ=_
  ext i j;fin_cases i<;>fin_cases j <;> simp[nbar,SL3.inv_val,Matrix.adjugate_fin_three];try ring
 have y:iwA2 (nbar p)^2=(1+p 1^2+p 2^2)⁻¹ := by
  rw[z2k,inv_pow]
  have hv:zx (z0g (theta (nbar p)).1 2)=1+p 1^2+p 2^2:=by
   simp[zx,z0g,Q,sum_univ_three];ring
  rw[hv,sq_sqrt J.le]
 rw[iwJac,inv_pow,Y,y,mul_inv]
def c0Enn:ENNReal := ∫⁻ p:R3,ofReal (iwJac (nbar p)) ∂volume
lemma zr:0 < c0Enn∧c0Enn < ⊤ := by
 constructor
 · have g:Continuous (fun p:R3=>iwJac (nbar p)) :=z0u.comp z01
   have U:(1:ℝ)/2 < iwJac (nbar 0):=by simp[z60];norm_num
   obtain⟨δ,hδ,l⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const g) 0 U
   calc (0:ENNReal)
       < ofReal (1/2)*volume (Metric.ball (0:R3) δ) :=
         ENNReal.mul_pos (ofReal_pos.mpr (by norm_num)).ne'
           (Metric.measure_ball_pos volume (0:R3) hδ).ne'
     _ = ∫⁻ _p in Metric.ball (0:R3) δ,ofReal (1/2) ∂volume:=by
         rw[MeasureTheory.setLIntegral_const]
     _ ≤ ∫⁻ p in Metric.ball (0:R3) δ,ofReal (iwJac (nbar p)) ∂volume :=MeasureTheory.setLIntegral_mono (z0u.comp z01).measurable.ennreal_ofReal
           fun p hp=>ofReal_le_ofReal (le_of_lt (l hp))
     _≤c0Enn:=MeasureTheory.setLIntegral_le_lintegral _ _
 · set I1:ENNReal := ∫⁻ t:ℝ,ofReal ((1+t^2)⁻¹) ∂volume
   have e:I1 < ⊤ :=
     integrable_inv_one_add_sq.hasFiniteIntegral.trans_eq' (MeasureTheory.lintegral_congr fun t=>by
       rw[←ofReal_norm,Real.norm_of_nonneg (inv_nonneg.mpr (o2p t).le)])
   have y:∀(c:ℝ),0 < c→∀(F:ℝ→ENNReal),∫⁻ x:ℝ,F x ∂volume =
         ofReal c * ∫⁻ t:ℝ,F (c*t) ∂volume:=fun c hc F=>by
     have E:(fun t:ℝ=>c*t) '' Set.univ=Set.univ:=by
       ext x;exact⟨fun _=>trivial,fun _=>⟨c⁻¹ * x,trivial,mul_inv_cancel_left₀ hc.ne' x⟩⟩
     have C:InjOn (fun t:ℝ=>c*t) Set.univ:=fun a _ b _ h=>mul_left_cancel₀ hc.ne' h
     have K:∀ t∈(Set.univ:Set ℝ),HasFDerivWithinAt (fun s:ℝ=>c*s)
         (c•ContinuousLinearMap.id ℝ ℝ) Set.univ t:=fun t _=>by
       exact (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x:=t)).const_smul c).hasFDerivWithinAt
     have:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
       (μ := volume) MeasurableSet.univ K C F
     have D : |(c•ContinuousLinearMap.id ℝ ℝ).det| = c:=by
       change |LinearMap.det (c•LinearMap.id (R:=ℝ) (M:=ℝ))| = c;simp[abs_of_pos hc]
     simp only[E,MeasureTheory.setLIntegral_univ,D] at this;rw[this,MeasureTheory.lintegral_const_mul' _ _ ofReal_ne_top]
   let d:(ℝ×ℝ)×ℝ ≃ᵐ R3 :=
     { toFun:=fun q => ![q.2,q.1.1,q.1.2]
       invFun:=fun p=>((p 1,p 2),p 0)
       left_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl
       right_inv:=fun p=>by ext i;fin_cases i<;>rfl
       measurable_toFun:=measurable_pi_lambda _ fun i=>by
         fin_cases i
         · exact measurable_snd
         · exact measurable_fst.comp measurable_fst
         · exact measurable_snd.comp measurable_fst
       measurable_invFun :=((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)).prodMk (measurable_pi_apply 0) }
   have O:MeasureTheory.MeasurePreserving d
       ((volume.prod volume).prod volume)
       volume:=by
     refine⟨d.measurable,Eq.symm<|Measure.pi_eq fun s hs => ?_⟩
     rw[Measure.map_apply d.measurable (MeasurableSet.univ_pi hs)]
     have o:d ⁻¹' (Set.univ.pi s)=(s 1 ×ˢ s 2) ×ˢ s 0:=by
       ext ⟨⟨u,v⟩,x⟩
       simp only[d,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
       exact⟨fun h=>⟨⟨h 1,h 2⟩,h 0⟩,fun ⟨⟨h1,h2⟩,U⟩ i=>by fin_cases i<;>assumption⟩
     rw[o,Measure.prod_prod,Measure.prod_prod,Fin.prod_univ_three]
     ac_rfl
   have Q:∀ u v:ℝ,∫⁻ x:ℝ,ofReal (iwJac (nbar ![x,u,v])) = ofReal ((1+u^2+v^2)⁻¹ * (sqrt (1+u^2+v^2))⁻¹)*I1:=by
     intro u v
     set A:=1+u^2+v^2
     set B:=1+u^2
     have k:0 < A:=o3p u v;have m:0 < B:=o2p u
     set c:=sqrt A/B
     have hc:0 < c:=div_pos (sqrt_pos.mpr k) m;rw[←MeasureTheory.lintegral_add_right_eq_self (fun x:ℝ=>ofReal (iwJac (nbar ![x,u,v]))) (-(u*v/B)),y c hc]
     have j:∀ t:ℝ,ofReal (iwJac (nbar ![c*t + -(u*v/B),u,v])) =
           ofReal (B/A^2)*ofReal ((1+t^2)⁻¹):=fun t=>by
       rw[z60,←ENNReal.ofReal_mul (div_nonneg m.le (sq_nonneg A))]
       congr 1
       have hsq:sqrt A^2=A:=sq_sqrt k.le
       have V:1+(c*t + -(u*v/B))^2+(v+u*(c*t + -(u*v/B)))^2 = (A/B)*(1+t^2):=by
         dsimp only[c];field_simp [m.ne'];have S:B=1+u^2:=rfl;have H:A=1+u^2+v^2:=rfl;simp only[S,H] at hsq ⊢;linear_combination (1+u^2)*t^2*hsq
       change ((1+(c*t + -(u*v/B))^2+(v+u*(c*t + -(u*v/B)))^2)*A)⁻¹ = _;rw[V];field_simp [k.ne',m.ne']
     simp_rw[j];have T:Measurable fun t:ℝ=>ofReal (1+t^2)⁻¹ :=((continuous_const.add (continuous_id'.pow 2)).inv₀ fun t=>(o2p t).ne').measurable.ennreal_ofReal
     rw[MeasureTheory.lintegral_const_mul _ T,←mul_assoc,←ENNReal.ofReal_mul hc.le]
     congr 2
     have hsq:sqrt A*sqrt A=A:=Real.mul_self_sqrt k.le;dsimp only[c];field_simp [k.ne',m.ne',(sqrt_pos.mpr k).ne'];nlinarith
   have J:∀ u:ℝ,∫⁻ v:ℝ,ofReal ((1+u^2+v^2)⁻¹ * (sqrt (1+u^2+v^2))⁻¹) ≤
         ofReal ((1+u^2)⁻¹)*I1:=fun u=>by
     set a:=sqrt (1+u^2)
     have f:0 < 1+u^2:=o2p u;have r:0 < a:=sqrt_pos.mpr f;have L:Measurable (fun t:ℝ=>ofReal ((1+t^2)⁻¹)) :=(measurable_const.add (measurable_id'.pow_const 2)).inv.ennreal_ofReal
     have P:Measurable (fun t:ℝ=>ofReal ((1+u^2+(a*t)^2)⁻¹ * (sqrt (1+u^2+(a*t)^2))⁻¹)):=by
       have hc:Continuous (fun t:ℝ=>1+u^2+(a*t)^2) :=continuous_const.add ((continuous_const.mul continuous_id).pow 2)
       exact (hc.measurable.inv.mul hc.sqrt.measurable.inv).ennreal_ofReal
     rw[y a r,←MeasureTheory.lintegral_const_mul _ P,← MeasureTheory.lintegral_const_mul _ L];refine MeasureTheory.lintegral_mono fun t => ?_
     rw[←ENNReal.ofReal_mul r.le,←ENNReal.ofReal_mul (inv_nonneg.mpr f.le)];refine ofReal_le_ofReal ?_
     have G:1+u^2+(a*t)^2=(1+u^2)*(1+t^2):=by
       rw[mul_pow,sq_sqrt f.le];ring
     have n:(sqrt (1+u^2+(a*t)^2))⁻¹ ≤ a⁻¹ :=
       inv_anti₀ r (Real.sqrt_le_sqrt (by linarith [sq_nonneg (a*t)]))
     calc a*((1+u^2+(a*t)^2)⁻¹ * (sqrt (1+u^2+(a*t)^2))⁻¹)
         ≤ a*((1+u^2+(a*t)^2)⁻¹ * a⁻¹) :=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (inv_nonneg.mpr (o3p u (a*t)).le)) r.le
       _=(1+u^2)⁻¹ * (1+t^2)⁻¹ := by rw[G,mul_inv];field_simp [r.ne']
   have w:Measurable (fun p:R3=>ofReal (iwJac (nbar p))) :=(z0u.comp z01).measurable.ennreal_ofReal
   have Y:c0Enn = (∫⁻ uv:ℝ×ℝ,ofReal ((1+uv.1^2+uv.2^2)⁻¹ *
           (sqrt (1+uv.1^2+uv.2^2))⁻¹))*I1:=by
     have h1:=(O.lintegral_comp w).symm
     have h2:=MeasureTheory.lintegral_prod
       (μ := (volume:Measure ℝ).prod volume)
       (ν := (volume:Measure ℝ))
       (fun q:(ℝ×ℝ)×ℝ=>ofReal (iwJac (nbar (d q))))
       (w.comp d.measurable).aemeasurable
     rw[c0Enn,h1,h2]
     have z:(∫⁻ uv:ℝ×ℝ, ∫⁻ x:ℝ,ofReal (iwJac (nbar (d (uv,x)))) ∂volume ∂(volume.prod volume)) = ∫⁻ uv:ℝ×ℝ,ofReal ((1+uv.1^2+uv.2^2)⁻¹ * (sqrt (1+uv.1^2+uv.2^2))⁻¹)*I1
         ∂(volume.prod volume) :=
       MeasureTheory.lintegral_congr fun uv=>Q uv.1 uv.2
     have hm2:Measurable (fun uv:ℝ×ℝ=>ofReal
         ((1+uv.1^2+uv.2^2)⁻¹ * (sqrt (1+uv.1^2+uv.2^2))⁻¹)):=by
       have hc:Continuous (fun uv:ℝ×ℝ=>1+uv.1^2+uv.2^2) :=(continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
       exact (hc.measurable.inv.mul hc.sqrt.measurable.inv).ennreal_ofReal
     rw[z,MeasureTheory.lintegral_mul_const _ hm2];rfl
   have hm2:Measurable (fun uv:ℝ×ℝ=>ofReal
       ((1+uv.1^2+uv.2^2)⁻¹ * (sqrt (1+uv.1^2+uv.2^2))⁻¹)):=by
     have hc:Continuous (fun uv:ℝ×ℝ=>1+uv.1^2+uv.2^2) :=(continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
     exact (hc.measurable.inv.mul hc.sqrt.measurable.inv).ennreal_ofReal
   rw[Y,show (volume:Measure (ℝ×ℝ)) =
     volume.prod volume from rfl,
     MeasureTheory.lintegral_prod _ hm2.aemeasurable]
   have N:(∫⁻ u:ℝ, ∫⁻ v:ℝ,ofReal ((1+u^2+v^2)⁻¹ * (sqrt (1+u^2+v^2))⁻¹)) ≤ I1*I1 :=(MeasureTheory.lintegral_mono J).trans_eq
       (MeasureTheory.lintegral_mul_const _ (measurable_const.add (measurable_id'.pow_const 2)).inv.ennreal_ofReal)
   exact lt_of_le_of_lt (mul_left_mono N)
     (ENNReal.mul_lt_top (ENNReal.mul_lt_top e e) e)
def c0Real:ℝ:=c0Enn.toReal
lemma z3W:0 < c0Real :=ENNReal.toReal_pos zr.1.ne' zr.2.ne
lemma z4Q:ofReal c0Real=c0Enn :=ENNReal.ofReal_toReal zr.2.ne
def z16 (F:SO3→ENNReal):Prop:=∀(k:SO3) (r:Fin 4),F (k*zb r)=F k
def zo (F:SO3→ENNReal):ENNReal := ∫⁻ p:R3,ofReal (iwJac (nbar p))*F (iwK (nbar p)) ∂volume
def zp (g:SL3) (F:SO3→ENNReal) (k:SO3):ENNReal :=ofReal (iwJac (g*k.1))*F (iwK (g*k.1))
lemma z2W (g:SL3) {F:SO3→ENNReal}(hF:z16 F) : z16 (zp g F):=fun k r=>by
 change ofReal (iwJac (g*(k.1*(zb r).1))) * F (iwK (g*(k.1*(zb r).1)))=_;rw[←mul_assoc,z4g,(z1E (g*k.1) r).1,hF];rfl
lemma z1H (g:SL3) (F:SO3→ENNReal) : zo (zp g F) = ∫⁻ p:R3,ofReal (iwJac (g*nbar p))*F (iwK (g*nbar p)) ∂volume:=by
 refine MeasureTheory.lintegral_congr fun p => ?_
 simp only[zp,←mul_assoc,← ENNReal.ofReal_mul (z2C (nbar p)).le,mul_comm (iwJac (nbar p)),←z3y,(z2A g (nbar p)).1]
lemma z0V (i:Fin 3) (c:ℝ) (hc:c≠0) : volume {p:R3 | 1+c*p i=0}=0:=by
 have q:{p:R3 | 1+c*p i=0} = (Set.univ:Set (Fin 3)).pi fun j=>if j=i then {-c⁻¹} else Set.univ:=by
   ext p;simp only[Set.mem_univ_pi];change 1+c*p i=0↔_;constructor
   · intro h j;split_ifs with hj
     · subst hj;rw[mem_singleton_iff]
       apply mul_left_cancel₀ hc;rw[mul_neg,mul_inv_cancel₀ hc];linarith
     · trivial
   · intro h;have y:=h i;simp at y
     rw[y];field_simp;ring
 rw[q,MeasureTheory.volume_pi,Measure.pi_pi]
 exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
lemma z23 (g:SL3) (s t:Set R3) (hs:IsOpen s) (e:volume sᶜ = 0) (f:volume tᶜ = 0) (φ : R3→R3) (φ':R3→R3 →L[ℝ] R3) (Y:∀ p∈s,HasFDerivAt φ (φ' p) p) (b:InjOn φ s) (a : φ '' s=t) (Q:∀ p∈s,∃(r:Fin 4) (a0 a1:ℝ) (ha0:0 < a0) (ha1:0 < a1) (n:SL3),zj n ∧ g*nbar p=nbar (φ p)*(zb r).1*z9 a0 a1 ha0.ne' ha1.ne'*n ∧ |(φ' p).det| = a0⁻¹ ^ 2*((a0*a1)⁻¹)^2) : ∀{F:SO3→ENNReal},z16 F→zo (zp g F)=zo F:=by
 intro F hF;rw[z1H,zo]
 have y:∀(u:Set R3),volume uᶜ = 0→∀(H:R3→ENNReal),
     ∫⁻ p in u,H p ∂volume = ∫⁻ p,H p ∂volume:=fun u hu H=>by
   have d:∀ᵐ p ∂(volume:Measure R3),p∈u :=MeasureTheory.mem_ae_iff.mpr hu;have J:(volume:Measure R3).restrict u = volume:=Measure.restrict_eq_self_of_ae_mem d;rw[J]
 calc ∫⁻ p:R3,ofReal (iwJac (g*nbar p))*F (iwK (g*nbar p))
     = ∫⁻ p in s,ofReal (iwJac (g*nbar p))*F (iwK (g*nbar p)) :=(y s e _).symm
   _ = ∫⁻ p in s,ofReal |(φ' p).det| *
         (ofReal (iwJac (nbar (φ p)))*F (iwK (nbar (φ p)))):=by
       refine MeasureTheory.lintegral_congr_ae
         ((ae_restrict_mem hs.measurableSet).mono fun p hp => ?_)
       obtain⟨r,a0,a1,ha0,ha1,n,hn,j,c⟩:=Q p hp
       have k:iwJac (g*nbar p) = |(φ' p).det| * iwJac (nbar (φ p)):=by
         rw[j,z6r _ ha0 ha1 hn,z4g,←c,mul_comm]
       have l:F (iwK (g*nbar p))=F (iwK (nbar (φ p))):=by
         rw[j,(z2b _ ha0 ha1 hn).1,(z1E _ r).1,hF]
       dsimp only;rw[k,l,ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]
   _ = ∫⁻ q in t,ofReal (iwJac (nbar q))*F (iwK (nbar q)):=by
       rw[←a,MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hs.measurableSet (fun p hp=>(Y p hp).hasFDerivWithinAt) b]
   _ = ∫⁻ q:R3,ofReal (iwJac (nbar q))*F (iwK (nbar q)):=y t f _
lemma z2m {φ : R3→R3}{f':Fin 3→R3 →L[ℝ] ℝ}{p:R3}
  (h:∀ i:Fin 3,HasFDerivAt (fun q => φ q i) (f' i) p) :
  HasFDerivAt φ (ContinuousLinearMap.pi f') p :=
 hasFDerivAt_pi.mpr h
lemma z3X (f':Fin 3→R3 →L[ℝ] ℝ) : (ContinuousLinearMap.pi f').det = (Matrix.of fun i j:Fin 3=>f' i (Pi.single j 1)).det:=by
 change LinearMap.det (ContinuousLinearMap.pi f').toLinearMap=_;rw[←LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))];rfl
lemma z5Q (c:ℝ) {F:SO3→ENNReal}(hF:z16 F) : zo (zp (z5 1 0 f01.symm c) F)=zo F:=by
 let φ : R3→R3:=fun p => ![p 0+c,p 1,p 2-c*p 1]
 let P:Fin 3→R3 →L[ℝ] ℝ:=ContinuousLinearMap.proj;let f':Fin 3→R3 →L[ℝ] ℝ := ![P 0,P 1,P 2-c•P 1]
 refine z23 _ Set.univ Set.univ isOpen_univ vc0 vc0 φ
   (fun _=>ContinuousLinearMap.pi f') (fun p _=>z2m fun i => ?_)
   (fun p _ q _ h => ?_) ?_ (fun p _ => ?_) hF
 · fin_cases i<;>dsimp[φ,f']
   · exact ((P 0).hasFDerivAt (x:=p)).add_const c
   · exact (P 1).hasFDerivAt
   · exact (P 2).hasFDerivAt.sub ((P 1).hasFDerivAt.const_smul c)
 · have Y:p 0+c=q 0+c:=congr_fun h 0
   have J:p 1=q 1:=congr_fun h 1;have Q:p 2-c*p 1=q 2-c*q 1:=congr_fun h 2
   have y:p 2=q 2:=by rw[J] at Q;linarith
   ext i;fin_cases i
   · exact add_right_cancel Y
   · exact J
   · exact y
 · ext q;simp only[Set.image_univ,Set.mem_range,Set.mem_univ,iff_true]
   refine⟨![q 0-c,q 1,q 2+c*q 1], ?_⟩
   ext i;fin_cases i<;>simp[φ]
 · refine⟨0,1,1,one_pos,one_pos,1,z00, ?_, ?_⟩
   · simp only[z0h,Subgroup.coe_one,z1t,mul_one]
     apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> simp[z5,nbar, φ,SL3.mul_val,mul_apply,sum_univ_three,transvection,Matrix.single]<;>ring
   · rw[z3X]
     simp[f',P,det_fin_three]
lemma z5R (w:ℝ) {F:SO3→ENNReal}(hF:z16 F) : zo (zp (z5 2 1 f12.symm w) F)=zo F:=by
 let φ : R3→R3:=fun p => ![p 0,p 1+w,p 2]
 let P:Fin 3→R3 →L[ℝ] ℝ:=ContinuousLinearMap.proj;let f':Fin 3→R3 →L[ℝ] ℝ := ![P 0,P 1,P 2]
 refine z23 _ Set.univ Set.univ isOpen_univ vc0 vc0 φ
   (fun _=>ContinuousLinearMap.pi f') (fun p _=>z2m fun i => ?_)
   (fun p _ q _ h => ?_) ?_ (fun p _ => ?_) hF
 · fin_cases i<;>dsimp[φ,f']
   · exact (P 0).hasFDerivAt
   · exact ((P 1).hasFDerivAt (x:=p)).add_const w
   · exact (P 2).hasFDerivAt
 · have J:p 0=q 0:=congr_fun h 0
   have Q:p 1+w=q 1+w:=congr_fun h 1;have y:p 2=q 2:=congr_fun h 2
   ext i;fin_cases i
   · exact J
   · exact add_right_cancel Q
   · exact y
 · ext q;simp only[Set.image_univ,Set.mem_range,Set.mem_univ,iff_true]
   refine⟨![q 0,q 1-w,q 2], ?_⟩
   ext i;fin_cases i<;>simp[φ]
 · refine⟨0,1,1,one_pos,one_pos,1,z00, ?_, ?_⟩
   · simp only[z0h,Subgroup.coe_one,z1t,mul_one]
     apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> simp[z5,nbar, φ,SL3.mul_val,mul_apply,sum_univ_three,transvection,Matrix.single]<;>ring
   · rw[z3X]
     simp[f',P,det_fin_three]
lemma z5S (b:ℝ) {F:SO3→ENNReal}(hF:z16 F) : zo (zp (z5 0 1 f01 b) F)=zo F:=by
 by_cases hb:b=0
 · subst hb
   have h1:z5 0 1 f01 0=1:=by
     apply SL3.ext;simp only[z5,SL3.one_val,transvection,Matrix.single_zero,add_zero]
   rw[h1,z1H,zo];simp
 let s:Set R3:={p | 1+b*p 0≠0};let t:Set R3:={q | 1-b*q 0≠0};have u:IsOpen s:=isOpen_ne_fun (continuous_const.add (continuous_const.mul (continuous_apply 0))) continuous_const
 have a:volume sᶜ = 0:=by
   have:sᶜ = {p:R3 | 1+b*p 0=0}:=by ext p;simp[s]
   rw[this];exact z0V 0 b hb
 have d:volume tᶜ = 0:=by
   have:tᶜ = {q:R3 | 1+(-b)*q 0=0}:=by ext q;simp[t,sub_eq_add_neg]
   rw[this];exact z0V 0 (-b) (neg_ne_zero.mpr hb)
 let φ : R3→R3:=fun p => ![p 0/(1+b*p 0),p 1-b*p 2,p 2]
 let P:Fin 3→R3 →L[ℝ] ℝ:=ContinuousLinearMap.proj
 let f':R3→Fin 3→R3 →L[ℝ] ℝ :=
   fun p => ![((1+b*p 0)^2)⁻¹ • P 0,P 1-b•P 2,P 2]
 refine z23 _ s t u a d φ (fun p=>ContinuousLinearMap.pi (f' p))
   (fun p (hp:1+b*p 0≠0)=>z2m fun i => ?_)
   (fun p (hp:1+b*p 0≠0) q (hq:1+b*q 0≠0) h => ?_) ?_
   (fun p (hp:1+b*p 0≠0) => ?_) hF
 · fin_cases i<;>dsimp[φ,f']
   · have k:HasDerivAt (fun x:ℝ=>x/(1+b*x)) (((1+b*p 0)^2)⁻¹) (p 0):=by
       have:=(hasDerivAt_id' (p 0)).div (((hasDerivAt_id' (p 0)).const_mul b).const_add 1) hp
       have c:((1+b*p 0)^2)⁻¹ = (1*(1+b*p 0)-p 0*(b*1))/(1+b*p 0)^2:=by
         rw[inv_eq_one_div];congr 1;ring
       rw[c];exact this
     exact k.comp_hasFDerivAt p (P 0).hasFDerivAt
   · exact (P 1).hasFDerivAt.sub ((P 2).hasFDerivAt.const_smul b)
   · exact (P 2).hasFDerivAt
 · have v:p 0/(1+b*p 0)=q 0/(1+b*q 0):=congr_fun h 0
   have h1:p 1-b*p 2=q 1-b*q 2:=congr_fun h 1;have o:p 2=q 2:=congr_fun h 2
   have e:p 0=q 0:=by rw[div_eq_div_iff hp hq] at v;linarith
   have l:p 1=q 1:=by rw[o] at h1;linarith
   ext i;fin_cases i
   · exact e
   · exact l
   · exact o
 · ext q;constructor
   · rintro⟨p,hp:1+b*p 0≠0,rfl⟩
     show 1-b*(p 0/(1+b*p 0))≠0
     have:1-b*(p 0/(1+b*p 0))=(1+b*p 0)⁻¹ := by field_simp;ring
     rw[this];exact inv_ne_zero hp
   · intro (hq:1-b*q 0≠0)
     refine⟨![q 0/(1-b*q 0),q 1+b*q 2,q 2], ?_, ?_⟩
     · show 1+b*(q 0/(1-b*q 0))≠0
       have:1+b*(q 0/(1-b*q 0))=(1-b*q 0)⁻¹ := by field_simp;ring
       rw[this];exact inv_ne_zero hq
     · ext i;fin_cases i<;>simp[φ]
       have h1:1+b*(q 0/(1-b*q 0))=(1-b*q 0)⁻¹ := by field_simp;ring
       rw[h1,div_inv_eq_mul,div_mul_cancel₀ _ hq]
 · set σ := 1+b*p 0
   let r:Fin 4:=if 0 < σ then 0 else 3;have y:0 < |σ| := abs_pos.mpr hp;have Q:0 < |σ|⁻¹ := inv_pos.mpr y;let n:SL3:=z5 0 1 f01 (b / σ);have w:zj n:=z2i Fin.zero_lt_one _
   have Y:(zb r).1*z9 |σ| |σ|⁻¹ y.ne' Q.ne' = z9 σ σ⁻¹ hp (inv_ne_zero hp):=by
     rcases lt_or_gt_of_ne hp with hlt | hgt
     · have hr:r=3:=if_neg hlt.not_gt
       rw[hr];apply SL3.ext
       simp only[zb,z9,SL3.mul_val,Matrix.diagonal_mul_diagonal]
       congr 1;funext i;fin_cases i<;>simp[z04,abs_of_neg hlt,mul_inv_cancel₀ hp]
     · have hr:r=0:=if_pos hgt
       rw[hr,z0h,Subgroup.coe_one,one_mul];apply SL3.ext
       simp only[z9];rw[abs_of_pos hgt]
   refine⟨r, |σ|, |σ|⁻¹,y,Q,n,w, ?_, ?_⟩
   · rw[mul_assoc (nbar (φ p)) (zb r).1,Y]
     have f:1+b*p 0≠0:=hp
     have J:1+p 0*b≠0:=by rwa [mul_comm]
     have g:b*p 0+1≠0:=by rwa [add_comm]
     have m:p 0*b+1≠0:=by rwa [add_comm]
     apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> (simp only[z5,nbar, φ,n, σ,z9,SL3.mul_val,mul_apply,sum_univ_three,diagonal_apply,transvection,Matrix.single_apply,Matrix.add_apply,Matrix.one_apply,of_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,cons_val_zero,cons_val_one,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,isValue];first | done | rfl | (field_simp [f,J,g,m];try ring) | ring)
   · rw[z3X,mul_inv_cancel₀ y.ne']
     simp[f',P,det_fin_three, σ,inv_pow,sq_abs]
lemma z5T (e:ℝ) {F:SO3→ENNReal}(hF:z16 F) : zo (zp (z5 1 2 f12 e) F)=zo F:=by
 by_cases he:e=0
 · subst he
   have h1:z5 1 2 f12 0=1:=by
     apply SL3.ext;simp only[z5,SL3.one_val,transvection,Matrix.single_zero,add_zero]
   rw[h1,z1H,zo];simp
 let s:Set R3:={p | 1+e*p 1≠0};let t:Set R3:={q | 1-e*q 1≠0};have B:IsOpen s:=isOpen_ne_fun (continuous_const.add (continuous_const.mul (continuous_apply 1))) continuous_const
 have g:volume sᶜ = 0:=by
   have:sᶜ = {p:R3 | 1+e*p 1=0}:=by ext p;simp[s]
   rw[this];exact z0V 1 e he
 have k:volume tᶜ = 0:=by
   have:tᶜ = {q:R3 | 1+(-e)*q 1=0}:=by ext q;simp[t,sub_eq_add_neg]
   rw[this];exact z0V 1 (-e) (neg_ne_zero.mpr he)
 let φ : R3→R3:=fun p => ![(1+e*p 1)*p 0+e*p 2,p 1/(1+e*p 1),p 2/(1+e*p 1)]
 let P:Fin 3→R3 →L[ℝ] ℝ:=ContinuousLinearMap.proj
 let f':R3→Fin 3→R3 →L[ℝ] ℝ:=fun p =>
   ![(1+e*p 1)•P 0+(e*p 0)•P 1+e•P 2,((1+e*p 1)^2)⁻¹ • P 1,(1+e*p 1)⁻¹ • P 2-(e*p 2/(1+e*p 1)^2)•P 1]
 refine z23 _ s t B g k φ (fun p=>ContinuousLinearMap.pi (f' p))
   (fun p (hp:1+e*p 1≠0)=>z2m fun i => ?_)
   (fun p (hp:1+e*p 1≠0) q (hq:1+e*q 1≠0) h => ?_) ?_
   (fun p (hp:1+e*p 1≠0) => ?_) hF
 · fin_cases i<;>dsimp[φ,f']
   · have J:HasFDerivAt (fun q:R3=>1+e*q 1) (e•P 1) p :=(((P 1).hasFDerivAt (x:=p)).const_smul e).const_add 1
     have z:=(J.mul ((P 0).hasFDerivAt (x:=p))).add
       (((P 2).hasFDerivAt (x:=p)).const_smul e)
     have heq:(1+e*p 1)•P 0+(e*p 0)•P 1+e•P 2 =
         (1+e*p 1)•P 0+p 0•(e•P 1)+e•P 2:=by ext v;simp;ring
     rw[heq];exact z
   · have h1d:HasDerivAt (fun y:ℝ=>y/(1+e*y)) (((1+e*p 1)^2)⁻¹) (p 1):=by
       have:=(hasDerivAt_id' (p 1)).div (((hasDerivAt_id' (p 1)).const_mul e).const_add 1) hp
       have heq:((1+e*p 1)^2)⁻¹ = (1*(1+e*p 1)-p 1*(e*1))/(1+e*p 1)^2:=by
         rw[inv_eq_one_div];congr 1;ring
       rw[heq];exact this
     exact h1d.comp_hasFDerivAt p (P 1).hasFDerivAt
   · have h1d:HasDerivAt (fun y:ℝ=>(1+e*y)⁻¹) (-(e*1)/(1+e*p 1)^2) (p 1) :=(((hasDerivAt_id' (p 1)).const_mul e).const_add 1).inv hp
     have a:HasFDerivAt (fun q:R3=>(1+e*q 1)⁻¹)
         ((-(e*1)/(1+e*p 1)^2)•P 1) p :=
       h1d.comp_hasFDerivAt (x:=p) (f:=fun q:R3=>q 1) (P 1).hasFDerivAt
     have D:=((P 2).hasFDerivAt (x:=p)).mul a;simp only[div_eq_mul_inv];refine D.congr_fderiv ?_
     ext v;simp[P,div_eq_mul_inv];ring
 · have C:(1+e*p 1)*p 0+e*p 2=(1+e*q 1)*q 0+e*q 2:=congr_fun h 0
   have h1:p 1/(1+e*p 1)=q 1/(1+e*q 1):=congr_fun h 1;have w:p 2/(1+e*p 1)=q 2/(1+e*q 1):=congr_fun h 2
   have b:p 1=q 1:=by rw[div_eq_div_iff hp hq] at h1;linarith
   have o:p 2=q 2:=by rw[b] at w;exact (div_left_inj' hq).mp w
   have A:p 0=q 0:=by
     rw[b,o] at C;exact mul_left_cancel₀ hq (by linarith)
   ext i;fin_cases i<;>assumption
 · ext q;constructor
   · rintro⟨p,hp:1+e*p 1≠0,rfl⟩
     show 1-e*(p 1/(1+e*p 1))≠0
     have:1-e*(p 1/(1+e*p 1))=(1+e*p 1)⁻¹ := by field_simp;ring
     rw[this];exact inv_ne_zero hp
   · intro (hq:1-e*q 1≠0)
     refine⟨![(1-e*q 1)*q 0-e*q 2,q 1/(1-e*q 1),q 2/(1-e*q 1)], ?_, ?_⟩
     · show 1+e*(q 1/(1-e*q 1))≠0
       have:1+e*(q 1/(1-e*q 1))=(1-e*q 1)⁻¹ := by field_simp;ring
       rw[this];exact inv_ne_zero hq
     · have h1:1+e*(q 1/(1-e*q 1))=(1-e*q 1)⁻¹ := by field_simp;ring
       ext i;fin_cases i
       · change (1+e*(q 1/(1-e*q 1)))*((1-e*q 1)*q 0-e*q 2) + e*(q 2/(1-e*q 1))=q 0
         rw[h1];field_simp;ring
       · change (q 1/(1-e*q 1))/(1+e*(q 1/(1-e*q 1)))=q 1
         rw[h1,div_inv_eq_mul,div_mul_cancel₀ _ hq]
       · change (q 2/(1-e*q 1))/(1+e*(q 1/(1-e*q 1)))=q 2
         rw[h1,div_inv_eq_mul,div_mul_cancel₀ _ hq]
 · set τ := 1+e*p 1
   let r:Fin 4:=if 0 < τ then 0 else 1;have Y:0 < |τ| := abs_pos.mpr hp;let n:SL3:=z5 1 2 f12 (e / τ);have E:zj n:=z2i (Nat.lt_succ_self 1) _
   have d:(zb r).1*z9 1 |τ| one_ne_zero Y.ne' = z9 1 τ one_ne_zero hp:=by
     rcases lt_or_gt_of_ne hp with hlt | hgt
     · have hr:r=1:=if_neg hlt.not_gt
       rw[hr];apply SL3.ext
       simp only[zb,z9,SL3.mul_val,Matrix.diagonal_mul_diagonal]
       congr 1;funext i;fin_cases i<;>simp[z04,abs_of_neg hlt]
     · have hr:r=0:=if_pos hgt
       rw[hr,z0h,Subgroup.coe_one,one_mul];apply SL3.ext
       simp only[z9];rw[abs_of_pos hgt]
   refine⟨r,1, |τ|,one_pos,Y,n,E, ?_, ?_⟩
   · rw[mul_assoc (nbar (φ p)) (zb r).1,d]
     have l:1+e*p 1≠0:=hp
     have Q:1+p 1*e≠0:=by rwa [mul_comm]
     have m:e*p 1+1≠0:=by rwa [add_comm]
     have u:p 1*e+1≠0:=by rwa [add_comm]
     apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> (simp only[z5,nbar, φ,n, τ,z9,SL3.mul_val,mul_apply,sum_univ_three,diagonal_apply,transvection,Matrix.single_apply,Matrix.add_apply,Matrix.one_apply,of_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,cons_val_zero,cons_val_one,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,isValue];first | done | rfl | (field_simp [l,Q,m,u];try ring) | ring)
   · rw[z3X]
     have c:(Matrix.of fun i j:Fin 3=>f' p i (Pi.single j 1)).det=(τ ^ 2)⁻¹ := by
       simp[f',P,det_fin_three, τ];field_simp [show 1+e*p 1≠0 from hp]
     rw[c,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg τ))];simp[inv_pow,sq_abs]
lemma z30 (g:SL3) {F:SO3→ENNReal}(hF:z16 F) : zo (zp g F)=zo F:=by
 let H:Subgroup SL3 :=
   { carrier:={x:SL3 | ∀ G:SO3→ENNReal,z16 G→zo (zp x G)=zo G}
     one_mem':=fun G _=>by
       rw[z1H,zo]
       exact MeasureTheory.lintegral_congr fun p=>by rw[one_mul]
     mul_mem':=fun {x y} hx hy G hG=>by
       have hcomp:zp (x*y) G=zp y (zp x G):=by
         ext k;dsimp only[zp];rw[←mul_assoc (ofReal _),←ENNReal.ofReal_mul (z2C (y*k.1)).le,mul_comm (iwJac (y*k.1)),←z3y,← (z2A x (y*k.1)).1,mul_assoc]
       rw[hcomp,hy _ (z2W x hG),hx G hG]
     inv_mem':=fun {x} hx G hG=>by
       have hcomp:zp x (zp x⁻¹ G)=G:=by
         ext k;dsimp only[zp];rw[←mul_assoc (ofReal _),←ENNReal.ofReal_mul (z2C (x*k.1)).le,mul_comm (iwJac (x*k.1)),←z3y,← (z2A x⁻¹ (x*k.1)).1,inv_mul_cancel_left,z6k,ENNReal.ofReal_one,one_mul,(z2a k).1]
       rw[←hx _ (z2W x⁻¹ hG),hcomp] }
 have Q:∀ t,z5 1 0 f01.symm t∈H:=fun t _ hG=>z5Q t hG
 have J:∀ t,z5 2 1 f12.symm t∈H:=fun t _ hG=>z5R t hG
 have Y:∀ t,z5 0 1 f01 t∈H:=fun t _ hG=>z5S t hG
 have q:∀ t,z5 1 2 f12 t∈H:=fun t _ hG=>z5T t hG
 have a:{x:SL3 | ∃(i j:Fin 3) (hij:i≠j) (t:ℝ),x=z5 i j hij t} ⊆
     (H:Set SL3):=by
   rintro _ ⟨i,j,hij,t,rfl⟩
   fin_cases i<;>fin_cases j<;>try exact (hij rfl).elim
   · exact Y t
   · have hcomm:z5 0 2 f02 t = z5 0 1 f01 1*z5 1 2 f12 t *
         z5 0 1 f01 (-1)*z5 1 2 f12 (-t):=by
       apply SL3.ext;ext r s;fin_cases r<;>fin_cases s <;> simp[z5,SL3.mul_val,mul_apply,sum_univ_three,transvection,Matrix.single]
     change z5 0 2 _ t∈H;rw[hcomm];exact H.mul_mem (H.mul_mem (H.mul_mem (Y 1) (q t)) (Y (-1))) (q (-t))
   · exact Q t
   · exact q t
   · have hcomm:z5 2 0 f02.symm t = z5 2 1 f12.symm 1*z5 1 0 f01.symm t *
         z5 2 1 f12.symm (-1)*z5 1 0 f01.symm (-t):=by
       apply SL3.ext;ext r s;fin_cases r<;>fin_cases s <;> simp[z5,SL3.mul_val,mul_apply,sum_univ_three,transvection,Matrix.single]
     change z5 2 0 _ t∈H;rw[hcomm];exact H.mul_mem (H.mul_mem (H.mul_mem (J 1) (Q t)) (J (-1))) (Q (-t))
   · exact J t
 have b:H = ⊤ := top_unique (z0U▸(Subgroup.closure_le H).mpr a);have c:g∈H:=b.symm▸Subgroup.mem_top g;exact c F hF
instance:CompactSpace SO3:=isCompact_iff_compactSpace.mp z4P
instance:MeasurableSpace SO3:=borel SO3
instance:BorelSpace SO3:=⟨rfl⟩
def z4p:TopologicalSpace.PositiveCompacts SO3 :=
 ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def muK:Measure SO3 :=Measure.haarMeasure z4p
instance:Measure.IsHaarMeasure muK :=Measure.isHaarMeasure_haarMeasure z4p
instance:IsProbabilityMeasure muK :=⟨Measure.haarMeasure_self⟩
instance:Measure.IsMulRightInvariant muK :=
 ⟨fun g=>by
   let ν : Measure SO3:=muK.map (fun k=>k*g)
   have hleft:Measure.IsMulLeftInvariant ν :=
     ⟨fun h=>by
       dsimp only[ν];rw[Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable];have hc:((fun x:SO3=>h*x)∘fun k:SO3=>k*g) = ((fun k:SO3=>k*g)∘fun x:SO3=>h*x):=funext fun k=>(mul_assoc h k g).symm
       rw[hc,←Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,(measurePreserving_mul_left muK h).map_eq]⟩
   have huniv : ν Set.univ=1:=by
     rw[Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ,Set.preimage_univ,MeasureTheory.measure_univ]
   have hfin:MeasureTheory.IsFiniteMeasure ν := ⟨by rw[huniv];exact ENNReal.one_lt_top⟩
   have heq:=Measure.isMulInvariant_eq_smul_of_compactSpace ν muK
   have hc1:(Measure.haarScalarFactor ν muK:ENNReal)=1:=by
     have:=congrArg (fun m:Measure SO3=>m Set.univ) heq
     rw[huniv,Measure.smul_apply,MeasureTheory.measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at this;exact this.symm
   have hc1':Measure.haarScalarFactor ν muK=1:=ENNReal.coe_eq_one.mp hc1
   rw[show muK.map (· * g) = ν from rfl,heq,hc1',one_smul]⟩
def bruhatMeas:Measure SO3 :=((4:ENNReal)⁻¹) • ∑ r:Fin 4,(volume.withDensity (fun p:R3=>ofReal (iwJac (nbar p)))).map
   (fun p:R3=>iwK (nbar p)*zb r)
lemma z0Y {F:SO3→ENNReal}(hF:Measurable F) : ∫⁻ k,F k ∂bruhatMeas = zo (fun k=>(4:ENNReal)⁻¹ * ∑ r:Fin 4,F (k*zb r)):=by
 have j:Measurable (fun p:R3=>ofReal (iwJac (nbar p))) :=(z0u.comp z01).measurable.ennreal_ofReal
 have q:∀ r:Fin 4,Measurable (fun p:R3=>iwK (nbar p)*zb r):=fun r => (z0o.comp z01).measurable.mul_const _
 simp only[bruhatMeas,MeasureTheory.lintegral_smul_measure,MeasureTheory.lintegral_finsetSum_measure]
 have y:∀ r:Fin 4,∫⁻ k,F k ∂((volume.withDensity (fun p:R3=>ofReal (iwJac (nbar p)))).map (fun p:R3=>iwK (nbar p)*zb r)) =
    ∫⁻ p:R3,ofReal (iwJac (nbar p))*F (iwK (nbar p)*zb r):=fun r=>by
  rw[MeasureTheory.lintegral_map hF (q r)];exact MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ j (hF.comp (q r))
 simp_rw[y]
 have J:=MeasureTheory.lintegral_finsetSum (μ := (volume:Measure R3))
  Finset.univ (f:=fun (r:Fin 4) (p:R3) => ofReal (iwJac (nbar p))*F (iwK (nbar p)*zb r))
  (fun r _=>j.mul (hF.comp (q r)))
 rw[smul_eq_mul,←J,←MeasureTheory.lintegral_const_mul' (4:ENNReal)⁻¹ _ (by norm_num)]
 refine MeasureTheory.lintegral_congr fun p => ?_
 change (4:ENNReal)⁻¹ * ∑ r:Fin 4,_=_*((4:ENNReal)⁻¹ * ∑ r:Fin 4,_);rw[mul_sum,mul_sum,mul_sum]
 exact sum_congr rfl fun r _=>by ac_rfl
lemma z3Y:bruhatMeas=c0Enn•muK:=by
 have d:Measure.IsMulLeftInvariant bruhatMeas :=
  ⟨fun k0=>Measure.ext fun s j=>by
   have a:Measurable (s.indicator (1:SO3→ENNReal)):=measurable_one.indicator j
   have b:bruhatMeas s = ∫⁻ k,s.indicator 1 k ∂bruhatMeas:=by
    rw[MeasureTheory.lintegral_indicator j];simp
   have c:bruhatMeas ((fun x=>k0*x) ⁻¹' s) = ∫⁻ k,s.indicator 1 (k0*k) ∂bruhatMeas:=by
    have:=MeasureTheory.lintegral_indicator (μ := bruhatMeas)
     (j.preimage (continuous_const_mul k0).measurable) (1:SO3→ENNReal)
    have m : ∫⁻ k in (fun x=>k0*x) ⁻¹' s,(1:SO3→ENNReal) k ∂bruhatMeas =
      bruhatMeas ((fun x=>k0*x) ⁻¹' s):=by simp
    rw[←m,←this];rfl
   rw[Measure.map_apply (continuous_const_mul k0).measurable j,b,c,z0Y a,z0Y (F:=fun k=>s.indicator 1 (k0*k)) (a.comp (continuous_const_mul k0).measurable)]
   let G:SO3→ENNReal:=fun k=>(4:ENNReal)⁻¹ * ∑ r:Fin 4,s.indicator 1 (k*zb r)
   have f:z16 G:=fun k t=>by
    simp only[G,mul_assoc,z2B]
    congr 1
    have Q:=z1O t;exact Q.sum_comp (fun r=>s.indicator (1:SO3→ENNReal) (k*zb r))
   have Y:zp k0.1 G=fun k=>G (k0*k):=by
    ext k
    simp only[zp,z6c,z6k,ENNReal.ofReal_one,one_mul,(z3V k0 k).1,(z2a k).1]
   have y:=z30 k0.1 f
   rw[Y] at y;exact y.trans rfl|>fun h=>by
    convert h using 2;ext k;simp only[G,mul_assoc]⟩
 have q:bruhatMeas Set.univ=c0Enn:=by
  have l:bruhatMeas Set.univ = ∫⁻ k,(1:SO3→ENNReal) k ∂bruhatMeas:=by simp
  rw[l,z0Y measurable_one]
  have n:∀ k:SO3,(4:ENNReal)⁻¹ * ∑ _r:Fin 4,(1:SO3→ENNReal) (k*zb _r)=1 :=
   fun _=>by
    have j : ∑ _r:Fin 4,(1:ENNReal)=4:=by norm_num
    change (4:ENNReal)⁻¹ * ∑ _r:Fin 4,(1:ENNReal)=1
    rw[j];exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only[zo,n,mul_one];rfl
 have e:MeasureTheory.IsFiniteMeasure bruhatMeas :=⟨q.trans_lt zr.2⟩;have J:=Measure.isMulInvariant_eq_smul_of_compactSpace bruhatMeas muK
 have g:(Measure.haarScalarFactor bruhatMeas muK:ENNReal)=c0Enn:=by
  have:=congrArg (fun ν : Measure SO3 => ν Set.univ) J
  rw[q,Measure.smul_apply,MeasureTheory.measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at this;exact this.symm
 rw[J,←g];ext s _
 simp only[Measure.smul_apply,ENNReal.smul_def]
lemma z3I {F:SO3→ENNReal}(hF:Measurable F) : ∫⁻ k,F k ∂muK = c0Enn⁻¹ * zo (fun k=>(4:ENNReal)⁻¹ * ∑ r:Fin 4,F (k*zb r)):=by
 have h:=congrArg (fun ν : Measure SO3 => ∫⁻ k,F k ∂ν) z3Y
 simp only[MeasureTheory.lintegral_smul_measure,smul_eq_mul] at h;rw[←z0Y hF,h,←mul_assoc,ENNReal.inv_mul_cancel zr.1.ne' zr.2.ne,one_mul]
lemma z17 {F:SO3→ENNReal}(hF:Measurable F) (q:z16 F) : ∫⁻ k,F k ∂muK=c0Enn⁻¹ * zo F:=by
 rw[z3I hF]
 have y:(4:ENNReal)⁻¹ * (4:ENNReal)=1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
 congr 2;ext k
 have j : ∑ r:Fin 4,F (k*zb r)=(4:ENNReal)*F k:=by
  simp only[q k,sum_univ_four];ring
 rw[j,←mul_assoc,y,one_mul]
lemma z3s (g:SL3) {F:SO3→ENNReal}(hF:Measurable F) (q:z16 F) : ∫⁻ k,zp g F k ∂muK = ∫⁻ k,F k ∂muK:=by
 have y:Measurable (zp g F) :=((z0u.comp ((continuous_const.mul continuous_subtype_val))).measurable.ennreal_ofReal).mul
   (hF.comp (z0o.comp (continuous_const.mul continuous_subtype_val)).measurable)
 rw[z17 y (z2W g q),z30 g q,z17 hF q]
lemma z1l (r:Fin 4) : QuasiMeasurePreserving (fun k:SO3=>k*zb r) muK muK :=(measurePreserving_mul_right muK (zb r)).quasiMeasurePreserving
lemma z0D (g:SL3) : QuasiMeasurePreserving (fun k:SO3=>iwK (g*k.1)) muK muK:=by
 refine⟨(z0o.comp (continuous_const.mul continuous_subtype_val)).measurable,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
 let S:Set SO3 := ⋃ r:Fin 4,(fun k:SO3=>k*zb r) ⁻¹' s
 have a:MeasurableSet S :=MeasurableSet.iUnion fun r=>hs.preimage (continuous_mul_const (zb r)).measurable
 have Y:muK S=0:=MeasureTheory.measure_iUnion_null fun r=>by
  rw[(measurePreserving_mul_right muK (zb r)).measure_preimage hs.nullMeasurableSet];exact hs0
 have q:z16 (S.indicator 1):=fun k t=>by
  have:k*zb t∈S↔k∈S:=by
   simp only[S,Set.mem_iUnion,Set.mem_preimage,mul_assoc,z2B]
   exact⟨fun ⟨r,hr⟩=>⟨z4K t r,hr⟩,fun ⟨r,hr⟩=>⟨z4K t r,by
    have:z4K t (z4K t r)=r:=by fin_cases r<;>fin_cases t<;>rfl
    rwa [this]⟩⟩
  by_cases hk:k∈S<;>simp[hk,this]
 have J : ∫⁻ k,zp g (S.indicator 1) k ∂muK=0:=by
  rw[z3s g (measurable_one.indicator a) q,MeasureTheory.lintegral_indicator a];simp[Y]
 have Q:∀ᵐ k ∂muK,zp g (S.indicator 1) k=0 :=(MeasureTheory.lintegral_eq_zero_iff (((z0u.comp (continuous_const.mul continuous_subtype_val)).measurable.ennreal_ofReal).mul ((measurable_one.indicator a).comp (z0o.comp (continuous_const.mul continuous_subtype_val)).measurable))).mp J
 have j:(fun k:SO3=>iwK (g*k.1)) ⁻¹' s⊆{k | ¬zp g (S.indicator 1) k=0}:=by
  intro k hk
  have y:iwK (g*k.1)∈S :=
   Set.mem_iUnion.mpr ⟨0,by simpa[z0h] using hk⟩
  simp[zp,y,(ofReal_pos.mpr (z2C _)).ne']
 have b:=MeasureTheory.ae_iff.mp Q
 rw[Measure.map_apply (show Measurable fun k:SO3=>iwK (g*k.1) from
  (z0o.comp (continuous_const.mul continuous_subtype_val)).measurable) hs]
 exact MeasureTheory.measure_mono_null j b
lemma z1f : QuasiMeasurePreserving (fun p:R3=>iwK (nbar p)) volume muK:=by
 refine⟨(z0o.comp z01).measurable,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
 have h0 : ∫⁻ k,s.indicator 1 k ∂muK=0:=by
   rw[MeasureTheory.lintegral_indicator hs];simp[hs0]
 rw[z3I (measurable_one.indicator hs)] at h0
 have j:zo (fun k=>(4:ENNReal)⁻¹ * ∑ r:Fin 4,s.indicator 1 (k*zb r))=0:=by
   rcases mul_eq_zero.mp h0 with h | h
   · exact absurd h (ENNReal.inv_ne_zero.mpr zr.2.ne)
   · exact h
 have J : ∫⁻ p:R3,ofReal (iwJac (nbar p)) * (4:ENNReal)⁻¹ * s.indicator 1 (iwK (nbar p)) ≤
     zo (fun k=>(4:ENNReal)⁻¹ * ∑ r:Fin 4,s.indicator 1 (k*zb r)):=by
   refine MeasureTheory.lintegral_mono fun p => ?_
   rw[mul_assoc];refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
   have h0:s.indicator (1:SO3→ENNReal) (iwK (nbar p)*zb 0) ≤ ∑ r:Fin 4,s.indicator (1:SO3→ENNReal) (iwK (nbar p)*zb r) :=Finset.single_le_sum (f:=fun r:Fin 4=>s.indicator (1:SO3→ENNReal) (iwK (nbar p)*zb r)) (fun r _=>bot_le) (Finset.mem_univ (0:Fin 4))
   rw[z0h,mul_one] at h0;exact h0
 have Q : ∫⁻ p:R3,ofReal (iwJac (nbar p)) * (4:ENNReal)⁻¹ * s.indicator 1 (iwK (nbar p))=0 :=nonpos_iff_eq_zero.mp (J.trans j.le)
 have a:Measurable (fun p:R3=>ofReal (iwJac (nbar p)) * (4:ENNReal)⁻¹ * s.indicator 1 (iwK (nbar p))) :=(((z0u.comp z01).measurable.ennreal_ofReal).mul_const _).mul
     ((measurable_one.indicator hs).comp (z0o.comp z01).measurable)
 have y:=(MeasureTheory.lintegral_eq_zero_iff a).mp Q;have q:volume {p:R3 | ofReal (iwJac (nbar p)) * (4:ENNReal)⁻¹ * s.indicator 1 (iwK (nbar p))≠0}=0:=MeasureTheory.ae_iff.mp y
 rw[Measure.map_apply (show Measurable fun p:R3=>iwK (nbar p) from
   (z0o.comp z01).measurable) hs]
 refine MeasureTheory.measure_mono_null (fun p (hp:iwK (nbar p)∈s) => ?_) q
 change ofReal (iwJac (nbar p))*(4:ENNReal)⁻¹ * s.indicator 1 (iwK (nbar p))≠0;have Y:s.indicator (1:SO3→ENNReal) (iwK (nbar p))=1 :=indicator_of_mem hp (1:SO3→ENNReal);rw[Y,mul_one]
 exact mul_ne_zero (ofReal_pos.mpr (z2C _)).ne' (by norm_num)
abbrev L2K:=Lp ℂ 2 muK
def z1g (r:Fin 4):L2K →L[ℂ] L2K :=LinearMap.mkContinuous
  (Lp.compMeasurePreservingₗ ℂ (fun k:SO3=>k*zb r) (measurePreserving_mul_right muK (zb r)))
  1 (fun f=>by
   rw[one_mul]
   exact (Lp.norm_compMeasurePreserving _ _).le)
lemma z6s (r:Fin 4) (f:L2K):‖z1g r f‖=‖f‖ :=Lp.norm_compMeasurePreserving _ _
lemma z3f (r:Fin 4) (f:L2K) : ∀ᵐ k ∂muK,(z1g r f:SO3→ℂ) k=(f:SO3→ℂ) (k*zb r) :=
 zO f
  (measurePreserving_mul_right muK (zb r))
def H0Sub:Submodule ℂ L2K where
 carrier:={f:L2K | ∀ r:Fin 4,z1g r f=zc r•f}
 zero_mem' r:=by simp
 add_mem' {f g} hf hg r:=by rw[map_add,hf r,hg r,smul_add]
 smul_mem' c {f} hf r:=by rw[map_smul,hf r,smul_comm]
lemma z61:IsClosed (H0Sub:Set L2K):=by
 have:(H0Sub:Set L2K) = ⋂ r:Fin 4,{f:L2K | z1g r f=zc r•f}:=by
  ext f;simp[H0Sub]
 rw[this];exact isClosed_iInter fun r=>isClosed_eq (z1g r).continuous (continuous_id.const_smul (zc r))
instance:CompleteSpace H0Sub:=z61.completeSpace_coe
abbrev H0 := ↥H0Sub
lemma z4q (f:H0) (r:Fin 4) : ∀ᵐ k ∂muK,(f.1:SO3→ℂ) (k*zb r)=zc r*(f.1:SO3→ℂ) k:=by
 filter_upwards [z3f r f.1,f.2 r▸Lp.coeFn_smul (zc r) f.1] with k hk1 hk2;rw[←hk1];exact hk2
lemma z0s (f:H0) : ∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ 2 ∂muK=ofReal (‖f‖ ^ 2):=by
 have h:=Lp.norm_def f.1
 rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
 simp only[ENNReal.toReal_ofNat] at h
 set I := ∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ 2 ∂muK
 have q:(∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ (2:ℝ) ∂muK)=I :=
  MeasureTheory.lintegral_congr fun k=>by rw[←ENNReal.rpow_natCast];norm_num
 rw[q] at h
 have j:I ≠ ⊤ := by
  have y:=Lp.eLpNorm_lt_top f.1
  rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at y
  simp only[ENNReal.toReal_ofNat,q] at y;intro htop;simp[htop] at y
 have J:‖f‖ ^ 2=I.toReal:=by
  change ‖f.1‖ ^ 2=_;rw[h,←ENNReal.toReal_rpow,←Real.rpow_natCast,←Real.rpow_mul ENNReal.toReal_nonneg];norm_num
 rw[J,ENNReal.ofReal_toReal j]
lemma z4R (f:H0) : ‖f‖ ^ 2 = ∫ k:SO3,‖(f.1:SO3→ℂ) k‖ ^ 2 ∂muK:=by
 have q:MeasureTheory.Integrable (fun k:SO3=>‖(f.1:SO3→ℂ) k‖ ^ 2) muK :=(MeasureTheory.memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f.1)).mp
   (Lp.memLp f.1)
 rw[MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) q.aestronglyMeasurable]
 have y:(∫⁻ k:SO3,ofReal (‖(f.1:SO3→ℂ) k‖ ^ 2) ∂muK) = ofReal (‖f‖ ^ 2) :=
  (MeasureTheory.lintegral_congr fun k=>by
   rw[ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]).trans (z0s f)
 rw[y,ENNReal.toReal_ofReal (sq_nonneg _)]
lemma z3z (f:H0) : ∃ φ : SO3→ℂ,Measurable φ ∧ (φ =ᵐ[muK] (f.1:SO3→ℂ)) ∧ ∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k:=by
 obtain⟨φ0,hφ0sm,hφ0ae⟩:=Lp.aestronglyMeasurable f.1;have hφ0m:Measurable φ0:=hφ0sm.measurable;let φ : SO3→ℂ:=fun k=>(4:ℂ)⁻¹ * ∑ r:Fin 4,zc r * φ0 (k*zb r)
 refine⟨φ, ?_, ?_,fun k s => ?_⟩
 · exact measurable_const.mul (Finset.measurable_sum _ fun r _ => measurable_const.mul (hφ0m.comp (continuous_mul_const (zb r)).measurable))
 · have J:∀ r:Fin 4,∀ᵐ k ∂muK,zc r * φ0 (k*zb r)=(f.1:SO3→ℂ) k :=
     fun r=>by
       filter_upwards [(z1l r).ae_eq_comp hφ0ae,z4q f r] with k hk1 hk2;dsimp at hk1;rw[←hk1,hk2,←mul_assoc,z3H,one_mul]
   have y:∀ᵐ k ∂muK,∀ r:Fin 4,zc r * φ0 (k*zb r)=(f.1:SO3→ℂ) k :=eventually_all.mpr J;filter_upwards [y] with k hk;simp only[φ,hk,sum_univ_four];ring
 · simp only[φ,mul_assoc,z2B]
   have j : ∑ r:Fin 4,zc r * φ0 (k*zb (z4K s r)) = zc s * ∑ t:Fin 4,zc t * φ0 (k*zb t):=by
     rw[mul_sum];have q:=z1O s;rw[←q.sum_comp (fun t=>zc s*(zc t * φ0 (k*zb t)))]
     refine sum_congr rfl fun r _ => ?_
     rw[z5Y,←mul_assoc,←mul_assoc,z3H,one_mul]
   rw[j];ring
lemma z08 (g:SL3) (f:H0) : MemLp
     (fun k:SO3=>iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1))) 2 muK ∧
   ∫⁻ k:SO3,‖iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1))‖ₑ ^ 2 ∂muK = ∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ 2 ∂muK:=by
 obtain⟨φ,hφm,hφae,hφeq⟩:=z3z f;let F:SO3→ENNReal:=fun k=>‖φ k‖ₑ ^ 2
 have Q:Measurable F:=hφm.enorm.pow_const 2
 have J:z16 F:=fun k r=>by
   simp[F,hφeq,enorm_mul,←ofReal_norm (zc r),z2Q]
 have y:∀ k:SO3,
     ‖iwMult (g⁻¹ * k.1) * φ (iwK (g⁻¹ * k.1))‖ₑ ^ 2=zp g⁻¹ F k:=fun k=>by
   rw[enorm_mul,mul_pow,←ofReal_norm (iwMult _),← ENNReal.ofReal_pow (norm_nonneg _),zv,zp]
 have q:(fun k:SO3=>iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1))) =ᵐ[muK]
     (fun k:SO3=>iwMult (g⁻¹ * k.1) * φ (iwK (g⁻¹ * k.1))):=by
   filter_upwards [(z0D g⁻¹).ae_eq_comp hφae.symm] with k hk
   exact congrArg (iwMult (g⁻¹ * k.1) * ·) hk
 have j : ∫⁻ k:SO3,‖iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1))‖ₑ ^ 2 ∂muK = ∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ 2 ∂muK:=by
   calc _ = ∫⁻ k:SO3,zp g⁻¹ F k ∂muK :=
         MeasureTheory.lintegral_congr_ae (q.mono fun k hk=>by dsimp at hk;rw[hk,y])
     _ = ∫⁻ k:SO3,F k ∂muK:=z3s g⁻¹ Q J
     _=_:=MeasureTheory.lintegral_congr_ae (hφae.mono fun k hk=>by simp[F,hk])
 refine⟨⟨?_, ?_⟩,j⟩
 · exact (z0P.continuous.comp
       (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable.mul
     ((Lp.aestronglyMeasurable f.1).comp_quasiMeasurePreserving (z0D g⁻¹))
 · rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only[ENNReal.toReal_ofNat]
   have Y:(∫⁻ k:SO3,‖iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1))‖ₑ ^ (2:ℝ) ∂muK) = ofReal (‖f‖ ^ 2):=by
     rw[←z0s f,←j]
     exact MeasureTheory.lintegral_congr fun k=>by rw[←ENNReal.rpow_natCast];norm_num
   rw[Y]
   exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ofReal_ne_top
def z1d (g:SL3) (f:H0):H0 :=
 ⟨(z08 g f).1.toLp _,fun r=>by
  apply Lp.ext
  filter_upwards [z3f r ((z08 g f).1.toLp _),(z1l r).ae_eq_comp (MemLp.coeFn_toLp (z08 g f).1),Lp.coeFn_smul (zc r) ((z08 g f).1.toLp _),MemLp.coeFn_toLp (z08 g f).1,(z0D g⁻¹).tendsto_ae.eventually (z4q f r)] with k hk1 hk2 hk3 hk4 hk5;dsimp at hk2;rw[hk1,hk2,hk3,Pi.smul_apply,smul_eq_mul,hk4,← mul_assoc,z1F,(z1E (g⁻¹ * k.1) r).1,hk5]
  ring⟩
lemma z0E (g:SL3) (f:H0) : ∀ᵐ k ∂muK,((z1d g f).1:SO3→ℂ) k = iwMult (g⁻¹ * k.1)*(f.1:SO3→ℂ) (iwK (g⁻¹ * k.1)) :=
 MemLp.coeFn_toLp (z08 g f).1
lemma z6U (g:SL3) (f:H0):‖z1d g f‖=‖f‖ := by
 have J:=z0s (z1d g f);have y:=z0s f
 have q : ∫⁻ k:SO3,‖((z1d g f).1:SO3→ℂ) k‖ₑ ^ 2 ∂muK = ∫⁻ k:SO3,‖(f.1:SO3→ℂ) k‖ₑ ^ 2 ∂muK :=
  (MeasureTheory.lintegral_congr_ae ((z0E g f).mono fun k hk=>by rw[hk])).trans
   (z08 g f).2
 rw[J,y] at q
 have j:‖z1d g f‖ ^ 2=‖f‖ ^ 2:=by
  have:=congrArg ENNReal.toReal q
  rwa [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at this
 nlinarith [norm_nonneg (z1d g f),norm_nonneg f]
lemma z5r (f:H0):z1d 1 f=f:=by
 apply zB;apply Lp.ext
 filter_upwards [z0E 1 f] with k hk;rw[hk,inv_one,one_mul,z2D,one_mul,(z2a k).1]
lemma z5s (g1 g2:SL3) (f:H0):z1d (g1*g2) f=z1d g1 (z1d g2 f):=by
 apply zB;apply Lp.ext
 filter_upwards [z0E (g1*g2) f,z0E g1 (z1d g2 f),(z0D g1⁻¹).tendsto_ae.eventually (z0E g2 f)] with k hk12 hk1 hk2;rw[hk12,hk1,hk2];simp only[_root_.mul_inv_rev,mul_assoc,z3c g2⁻¹ (g1⁻¹ * k.1),(z2A g2⁻¹ (g1⁻¹ * k.1)).1];ring
def pi0:SL3 →* (H0 ≃ₗᵢ[ℂ] H0) where
 toFun g :=
   { toFun:=z1d g
     invFun:=z1d g⁻¹
     left_inv:=fun f=>by rw[←z5s,inv_mul_cancel,z5r]
     right_inv:=fun f=>by rw[←z5s,mul_inv_cancel,z5r]
     map_add':=fun f1 f2=>by
       apply zB;apply Lp.ext
       filter_upwards [z0E g (f1+f2),z0E g f1,z0E g f2,Lp.coeFn_add (z1d g f1).1 (z1d g f2).1,(z0D g⁻¹).tendsto_ae.eventually (Lp.coeFn_add f1.1 f2.1)]
         with k h12 h1 h2 ha hb
       change ((z1d g (f1+f2)).1:SO3→ℂ) k = (((z1d g f1).1+(z1d g f2).1:L2K):SO3→ℂ) k;rw[h12,ha,Pi.add_apply,h1,h2];change iwMult _*(f1.1+f2.1:L2K) _=_;rw[hb,Pi.add_apply,mul_add]
     map_smul':=fun c f=>by
       apply zB;apply Lp.ext
       filter_upwards [z0E g (c•f),z0E g f,Lp.coeFn_smul c (z1d g f).1,(z0D g⁻¹).tendsto_ae.eventually (Lp.coeFn_smul c f.1)]
         with k hcf hf ha hb
       change ((z1d g (c•f)).1:SO3→ℂ) k=((c•(z1d g f).1:L2K):SO3→ℂ) k;rw[hcf,ha,Pi.smul_apply,smul_eq_mul,hf]
       exact congrArg (iwMult (g⁻¹ * k.1) * ·) hb |>.trans (by dsimp;ring)
     norm_map':=z6U g }
 map_one':=LinearIsometryEquiv.ext z5r
 map_mul' g1 g2:=LinearIsometryEquiv.ext (z5s g1 g2)
def eta0:SL3 →* (H0 ≃ₗᵢ[ℂ] H0):=pi0.comp theta
def zn (φ : C(SO3,ℂ)) (heq:∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k):H0 :=
 ⟨ContinuousMap.toLp (E:=ℂ) 2 muK ℂ φ,fun r=>by
  apply Lp.ext
  filter_upwards [z3f r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ φ),(z1l r).ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (μ := muK) (𝕜 := ℂ) φ),Lp.coeFn_smul (zc r) (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ φ),ContinuousMap.coeFn_toLp (p:=2) (μ := muK) (𝕜 := ℂ) φ] with k hk1 hk2 hk3 hk4
  exact hk1.trans (hk2.trans ((heq k r).trans (by
   rw[hk3,Pi.smul_apply,smul_eq_mul,hk4])))⟩
lemma z1P {ι : Type*}{α : Type*}[MeasurableSpace α] {μ : Measure α}(s:Finset ι) (F : ι → Lp ℂ 2 μ) : ∀ᵐ x ∂μ,((∑ i∈s,F i:Lp ℂ 2 μ) : α → ℂ) x = ∑ i∈s,(F i : α → ℂ) x:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   simp only[Finset.sum_empty];filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx;exact hx
 | @insert a s ha ih =>
   simp only[sum_insert ha];filter_upwards [Lp.coeFn_add (F a) (∑ i∈s,F i),ih] with x h1 h2;rw[h1,Pi.add_apply,h2]
lemma z1e (φ : C(SO3,ℂ)) (heq:∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k) : ∀ᵐ k ∂muK,((zn φ heq).1:SO3→ℂ) k = φ k :=
 ContinuousMap.coeFn_toLp (p:=2) (μ := muK) (𝕜 := ℂ) φ
lemma z3Z (f:H0) {C:ℝ}(hC:0≤C) (hb:∀ᵐ k ∂muK,‖(f.1:SO3→ℂ) k‖ ≤ C):‖f‖ ≤ C:=by
 have q:‖f‖ ^ 2≤C ^ 2:=by
   rw[z4R]
   calc ∫ k:SO3,‖(f.1:SO3→ℂ) k‖ ^ 2 ∂muK
       ≤ ∫ _k:SO3,C ^ 2 ∂muK:=by
         refine MeasureTheory.integral_mono_ae ?_ (integrable_const _)
           (hb.mono fun k hk=>sq_le_sq' (by linarith [norm_nonneg ((f.1:SO3→ℂ) k)]) hk)
         exact (MeasureTheory.memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f.1)).mp
           (Lp.memLp f.1)
     _=C ^ 2:=by simp
 nlinarith [norm_nonneg f]
lemma z4r (f:H0) {ε : ℝ}(hε : 0 < ε) : ∃(φ : C(SO3,ℂ)) (heq:∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k),
     ‖f-zn φ heq‖ < ε := by
 have q:=ContinuousMap.toLp_denseRange (α := SO3) (E:=ℂ) (p:=2) (μ := muK) (𝕜 := ℂ) (by norm_num)
 obtain⟨_,⟨ψ,rfl⟩,hψ⟩:=Metric.mem_closure_iff.mp (q f.1) ε hε;rw[dist_eq_norm] at hψ
 let φ : C(SO3,ℂ) :=
   ⟨fun k=>(4:ℂ)⁻¹ * ∑ r:Fin 4,zc r * ψ (k*zb r),continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_const.mul (ψ.continuous.comp (continuous_mul_const (zb r))))⟩
 have heq:∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k:=fun k s=>by
   simp only[φ,ContinuousMap.coe_mk,mul_assoc,z2B];have J:=z1O s
   have Y : ∑ r:Fin 4,zc r * ψ (k*zb (z4K s r)) = zc s * ∑ t:Fin 4,zc t * ψ (k*zb t):=by
     rw[mul_sum,←J.sum_comp (fun t=>zc s*(zc t * ψ (k*zb t)))]
     refine sum_congr rfl fun r _ => ?_
     rw[z5Y,←mul_assoc,←mul_assoc,z3H,one_mul]
   rw[Y];ring
 refine⟨φ,heq, ?_⟩
 have j:(zn φ heq).1 = (4:ℂ)⁻¹ • ∑ r:Fin 4,zc r•z1g r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ):=by
   apply Lp.ext
   filter_upwards [z1e φ heq,Lp.coeFn_smul (4:ℂ)⁻¹ (∑ r:Fin 4,zc r•z1g r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)),z1P Finset.univ (fun r:Fin 4=>zc r•z1g r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)),eventually_all.mpr fun r:Fin 4 => Lp.coeFn_smul (zc r) (z1g r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)),eventually_all.mpr fun r:Fin 4=>z3f r (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ),eventually_all.mpr fun r:Fin 4 => (z1l r).ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (μ := muK) (𝕜 := ℂ) ψ)]
     with k h1 h2 h3 a h5 h6
   rw[h1,h2,Pi.smul_apply,smul_eq_mul,h3];simp only[φ,ContinuousMap.coe_mk]
   congr 1;refine sum_congr rfl fun r _ => ?_
   rw[a r,Pi.smul_apply,smul_eq_mul,h5 r];exact congrArg (zc r * ·) (h6 r).symm
 have y:f.1=(4:ℂ)⁻¹ • ∑ r:Fin 4,zc r•z1g r f.1:=by
   have:∀ r:Fin 4,zc r•z1g r f.1=f.1:=fun r=>by
     rw[f.2 r,smul_smul,z3H,one_smul]
   simp only[this,sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul];norm_num
 change ‖f.1-(zn φ heq).1‖ < ε
 have Q:f.1-(zn φ heq).1 = (4:ℂ)⁻¹ • ∑ r:Fin 4,zc r•z1g r (f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ):=by
   conv_lhs=>rw[y,j]
   rw[←smul_sub,←sum_sub_distrib]
   congr 1;exact sum_congr rfl fun r _=>by rw[←smul_sub,←map_sub]
 rw[Q,norm_smul]
 have a:‖(4:ℂ)⁻¹‖=(4:ℝ)⁻¹ := by norm_num
 rw[a]
 have b:∀ r:Fin 4,‖zc r•z1g r (f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)‖ =
     ‖f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ‖ := fun r=>by
   rw[norm_smul,z2Q,one_mul];exact z6s r _
 calc (4:ℝ)⁻¹ * ‖∑ r:Fin 4,zc r•z1g r (f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)‖
     ≤ (4:ℝ)⁻¹ * ∑ r:Fin 4,‖zc r•z1g r (f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ)‖ :=
       mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
   _=‖f.1-ContinuousMap.toLp (E:=ℂ) 2 muK ℂ ψ‖ := by
       simp only[b,sum_univ_four];ring
   _ < ε := hψ
lemma z2w (f:H0):Continuous (fun g:SL3=>pi0 g f):=by
 rw[continuous_iff_continuousAt];intro g0;rw[ContinuousAt,Metric.tendsto_nhds];intro ε hε
 have q:∀(φ : C(SO3,ℂ))
   (heq:∀(k:SO3) (r:Fin 4), φ (k*zb r)=zc r * φ k),
   ContinuousAt (fun g:SL3=>pi0 g (zn φ heq)) g0:=by
  intro φ heq;let Φ : SL3×SO3→ℂ:=fun p=>iwMult (p.1⁻¹ * p.2.1) * φ (iwK (p.1⁻¹ * p.2.1))
  have hΦ : Continuous Φ :=(z0P.continuous.comp (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd))).mul
    (φ.continuous.comp (z0o.comp (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd))))
  rw[ContinuousAt,Metric.tendsto_nhds];intro δ hδ
  have Q:∀ k:SO3,∃ U∈nhds g0,∃ V∈nhds k,
    ∀ g∈U,∀ k'∈V,‖Φ (g,k') - Φ (g0,k')‖ < δ / 2:=fun k=>by
   have d:ContinuousAt (fun p:SL3×SO3 => Φ p - Φ (g0,p.2)) (g0,k) :=(hΦ.continuousAt).sub (hΦ.comp (continuous_const.prodMk continuous_snd)).continuousAt
   have hmem:{p:SL3×SO3 | ‖Φ p - Φ (g0,p.2)‖ < δ / 2}∈nhds (g0,k):=by
    exact d.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
     (by change ‖Φ (g0,k) - Φ (g0,k)‖ < δ / 2;rw[sub_self,norm_zero];exact half_pos hδ))
   rw[nhds_prod_eq,Filter.mem_prod_iff] at hmem;rcases hmem with⟨U,hU,V,hV,hsub⟩;exact⟨U,hU,V,hV,fun g hg k' J=>hsub ⟨hg,J⟩⟩
  choose U hU V hV hUV using Q
  obtain⟨s,hs⟩:=isCompact_univ.elim_nhds_subcover V (fun k _=>hV k)
  have Y:(⋂ k∈s,U k)∈nhds g0:=(Filter.biInter_finset_mem s).mpr fun k _=>hU k
  refine Filter.mem_of_superset Y fun g hg => ?_
  show dist (pi0 g (zn φ heq)) (pi0 g0 (zn φ heq)) < δ
  rw[dist_eq_norm]
  have j:∀ k':SO3,‖Φ (g,k') - Φ (g0,k')‖ ≤ δ / 2:=fun k'=>by
   obtain⟨k,b,J⟩:=Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ k'));exact (hUV k g (Set.mem_iInter₂.mp hg k b) k' J).le
  refine lt_of_le_of_lt (z3Z (pi0 g (zn φ heq)-pi0 g0 (zn φ heq)) (half_pos hδ).le ?_) (half_lt_self hδ)
  filter_upwards [Lp.coeFn_sub (pi0 g (zn φ heq)).1 (pi0 g0 (zn φ heq)).1,z0E g (zn φ heq),z0E g0 (zn φ heq),(z0D g⁻¹).tendsto_ae.eventually (z1e φ heq),(z0D g0⁻¹).tendsto_ae.eventually (z1e φ heq)]
   with k hsub' hg1 hg01 hc1 hc01
  have a:(((pi0 g (zn φ heq)).1-(pi0 g0 (zn φ heq)).1:L2K):SO3→ℂ) k = ((z1d g (zn φ heq)).1:SO3→ℂ) k - ((z1d g0 (zn φ heq)).1:SO3→ℂ) k:=hsub';change ‖(((pi0 g (zn φ heq)).1-(pi0 g0 (zn φ heq)).1:L2K):SO3→ℂ) k‖ ≤ δ / 2;rw[a,hg1,hg01,hc1,hc01];exact j k
 obtain⟨φ,heq,hφε⟩:=z4r f (show 0 < ε / 3 by linarith)
 refine Filter.mem_of_superset (Metric.tendsto_nhds.mp (q φ heq) (ε / 3) (by linarith))
  fun g hg => ?_
 show dist (pi0 g f) (pi0 g0 f) < ε
 rw[dist_eq_norm]
 set c:=zn φ heq
 have y:pi0 g f-pi0 g0 f = pi0 g (f-c)+(pi0 g c-pi0 g0 c)-pi0 g0 (f-c):=by
  simp only[map_sub];abel
 rw[y];have h1:‖pi0 g (f-c)‖=‖f-c‖ := (pi0 g).norm_map _;have h2:‖pi0 g0 (f-c)‖=‖f-c‖ := (pi0 g0).norm_map _
 have h3:‖pi0 g c-pi0 g0 c‖ < ε / 3:=by simpa[dist_eq_norm] using hg
 linarith [norm_sub_le (pi0 g (f-c)+(pi0 g c-pi0 g0 c)) (pi0 g0 (f-c)),norm_add_le (pi0 g (f-c)) (pi0 g c-pi0 g0 c)]
abbrev L2R3:=Lp ℂ 2 (volume:Measure R3)
lemma zg (f:H0) : MemLp
     (fun p:R3=>(((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) * (f.1:SO3→ℂ) (iwK (nbar p))) 2 volume ∧
   ∫⁻ p:R3,‖(((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) * (f.1:SO3→ℂ) (iwK (nbar p))‖ₑ ^ 2 ∂volume = ofReal (‖f‖ ^ 2):=by
 obtain⟨φ,hφm,hφae,hφeq⟩:=z3z f;let F:SO3→ENNReal:=fun k=>‖φ k‖ₑ ^ 2
 have j:Measurable F:=hφm.enorm.pow_const 2
 have y:z16 F:=fun k r=>by
   simp[F,hφeq,enorm_mul,←ofReal_norm (zc r),z2Q]
 have Q:ofReal (((sqrt c0Real)⁻¹)^2)=c0Enn⁻¹ := by
   rw[inv_pow,sq_sqrt z3W.le,ofReal_inv_of_pos z3W,z4Q]
 have q : ∫⁻ p:R3,‖(((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) * (f.1:SO3→ℂ) (iwK (nbar p))‖ₑ ^ 2 ∂volume = ofReal (‖f‖ ^ 2):=by
   calc _ = ∫⁻ p:R3,c0Enn⁻¹ * (ofReal (iwJac (nbar p))*F (iwK (nbar p))):=by
         refine MeasureTheory.lintegral_congr_ae
           (((z1f).ae_eq_comp hφae.symm).mono fun p hp => ?_)
         change ‖_*(f.1:SO3→ℂ) (iwK (nbar p))‖ₑ ^ 2=_;dsimp at hp;rw[hp,enorm_mul,enorm_mul,mul_pow,mul_pow,← ofReal_norm ((((sqrt c0Real)⁻¹ : ℝ):ℂ)),norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),← ENNReal.ofReal_pow (inv_nonneg.mpr (sqrt_nonneg _)),Q,← ofReal_norm (iwMult _),← ENNReal.ofReal_pow (norm_nonneg _),zv,mul_assoc]
     _=c0Enn⁻¹ * zo F:=by
         rw[MeasureTheory.lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr zr.1.ne')];rfl
     _ = ∫⁻ k:SO3,F k ∂muK:=(z17 j y).symm
     _=ofReal (‖f‖ ^ 2) :=
         (MeasureTheory.lintegral_congr_ae (hφae.mono fun k hk=>by simp[F,hk])).trans
           (z0s f)
 refine⟨⟨?_, ?_⟩,q⟩
 · exact (continuous_const.mul (z0P.continuous.comp
       z01)).aestronglyMeasurable.mul
     ((Lp.aestronglyMeasurable f.1).comp_quasiMeasurePreserving z1f)
 · rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only[ENNReal.toReal_ofNat]
   have J:(∫⁻ p:R3,‖(((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) * (f.1:SO3→ℂ) (iwK (nbar p))‖ₑ ^ (2:ℝ) ∂volume) = ofReal (‖f‖ ^ 2) :=
     (MeasureTheory.lintegral_congr fun p=>by rw[←ENNReal.rpow_natCast];norm_num).trans q
   rw[J]
   exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ofReal_ne_top
def invBruhatP (k:SO3):R3 := ![k.1.1 1 0/k.1.1 0 0, -k.1.1 1 2/k.1.1 2 2, -k.1.1 0 2/k.1.1 2 2]
lemma z4M (p:R3) (r:Fin 4) :
   let k:=iwK (nbar p)*zb r
   k.1.1 0 0≠0∧k.1.1 2 2≠0 ∧ (if 0 < k.1.1 0 0 then (1:ℂ) else -1)=zc r ∧ invBruhatP k=p:=by
 intro k;have y:=zw (nbar p);have e:=z2h (nbar p);have d:∀ i:Fin 3,(iwK (nbar p)).1.1 i 0=(iwA0 (nbar p))⁻¹ * (nbar p).1 i 0 :=fun i=>rfl
 obtain⟨n,hn,w⟩:=z0C (nbar p);rcases z2V hn with⟨dn,an,bn,cn⟩
 have Y:(theta (nbar p)).1 = !![1, -p 0, -p 2; 0,1, -p 1; 0,0,1]:=by
   change ((nbar p)⁻¹).1ᵀ=_
   ext i j;fin_cases i<;>fin_cases j <;> simp[nbar,SL3.inv_val,Matrix.adjugate_fin_three];try ring
 have J:∀ i:Fin 3,(iwK (nbar p)).1.1 i 2=iwA2 (nbar p)*(theta (nbar p)).1 i 2:=by
   intro i
   have v:theta (nbar p)=(iwK (nbar p)).1 *
       theta (z9 (iwA0 (nbar p)) (iwA1 (nbar p)) y.ne' (z0d _).ne')*theta n:=by
     conv_lhs=>rw[w]
     simp[map_mul,z1R (iwK (nbar p)).2,mul_assoc]
   have b:=y.ne';have Q:=(z0d (nbar p)).ne'
   have z:(theta (z9 (iwA0 (nbar p)) (iwA1 (nbar p)) b Q)).1 = diagonal ![(iwA0 (nbar p))⁻¹,(iwA1 (nbar p))⁻¹,iwA0 (nbar p)*iwA1 (nbar p)]:=by
     change ((z9 (iwA0 (nbar p)) (iwA1 (nbar p)) b Q)⁻¹).1ᵀ=_;rw[z2P];simp only[z9,Matrix.diagonal_transpose]
     congr 1;funext a;fin_cases a<;>simp;ring
   have s:∀ a:Fin 3,(theta n).1 a 2=if a=2 then 1 else 0:=by
     intro a;change (n⁻¹).1 2 a=_
     fin_cases a
     · exact bn
     · exact cn
     · exact dn 2
   have o:(theta (nbar p)).1 i 2 = (iwK (nbar p)).1.1 i 2*(iwA0 (nbar p)*iwA1 (nbar p)):=by
     conv_lhs=>rw[v]
     simp[SL3.mul_val,mul_apply,z,s,diagonal]
   have l:iwA0 (nbar p)*iwA1 (nbar p)≠0:=mul_ne_zero y.ne' Q;rw[o,iwA2,mul_comm,mul_assoc,mul_inv_cancel₀ l,mul_one]
 have q:∀ i j:Fin 3,k.1.1 i j=(iwK (nbar p)).1.1 i j*z04 r j:=fun i j=>by
   change ((iwK (nbar p)).1.1*diagonal (z04 r)) i j=_;rw[Matrix.mul_diagonal]
 have g:z04 r 0≠0:=by fin_cases r<;>(dsimp only[z04];norm_num)
 have f:z04 r 2≠0:=by fin_cases r<;>(dsimp only[z04];simp only[Matrix.cons_val];norm_num)
 have c:k.1.1 0 0=(iwA0 (nbar p))⁻¹ * z04 r 0:=by
   rw[q,d];simp[nbar]
 have m:k.1.1 2 2=iwA2 (nbar p)*z04 r 2:=by
   rw[q,J,Y];simp
 refine⟨by rw[c];exact mul_ne_zero (inv_ne_zero y.ne') g,
   by rw[m];exact mul_ne_zero e.ne' f, ?_, ?_⟩
 · rw[c]
   have B:0 < (iwA0 (nbar p))⁻¹ := inv_pos.mpr y
   fin_cases r<;>simp[zc,z04]
   · intro h;linarith
   · intro h;linarith
   · intro h;linarith
   · intro h;linarith
 · ext j;fin_cases j
   · change k.1.1 1 0/k.1.1 0 0=p 0
     have u:(nbar p).1 1 0=p 0:=rfl;have A:(nbar p).1 0 0=1:=rfl;rw[q,q,d,d,u,A];field_simp [y.ne',g]
   · change -k.1.1 1 2/k.1.1 2 2=p 1
     have t:(theta (nbar p)).1 1 2 = -p 1:=by rw[Y];rfl
     have h22:(theta (nbar p)).1 2 2=1:=by rw[Y];rfl
     rw[q 1 2,q 2 2,J 1,J 2,t,h22];field_simp [e.ne',f]
   · change -k.1.1 0 2/k.1.1 2 2=p 2
     have x:(theta (nbar p)).1 0 2 = -p 2:=by rw[Y];rfl
     have h22:(theta (nbar p)).1 2 2=1:=by rw[Y];rfl
     rw[q 0 2,q 2 2,J 0,J 2,x,h22];field_simp [e.ne',f]
lemma z5t (ψ : L2R3) :
   ∃ f:H0,(zg f).1.toLp _ = ψ := by
     obtain⟨ψ0,hψ0sm,hψ0ae⟩:=Lp.aestronglyMeasurable ψ;have hψ0m:Measurable ψ0:=hψ0sm.measurable
     let g:SO3→ℂ:=fun k =>
       if k.1.1 0 0≠0∧k.1.1 2 2≠0 then
         (if 0 < k.1.1 0 0 then (1:ℂ) else -1)*((sqrt c0Real:ℝ):ℂ) * (iwMult (nbar (invBruhatP k)))⁻¹ * ψ0 (invBruhatP k)
       else 0
     have q:∀ i j:Fin 3,Continuous (fun k:SO3=>k.1.1 i j):=fun i j => (zf i j).continuous.comp continuous_subtype_val
     have Y:Measurable invBruhatP:=by
       refine measurable_pi_lambda _ fun i => ?_
       fin_cases i<;>dsimp[invBruhatP]
       · exact (q 1 0).measurable.div (q 0 0).measurable
       · exact (q 1 2).measurable.neg.div (q 2 2).measurable
       · exact (q 0 2).measurable.neg.div (q 2 2).measurable
     have l:Measurable g:=by
       refine Measurable.ite
         (((isOpen_ne_fun (q 0 0) continuous_const).inter (isOpen_ne_fun (q 2 2) continuous_const)).measurableSet) ?_ measurable_const
       refine (((Measurable.ite (isOpen_lt continuous_const (q 0 0)).measurableSet measurable_const measurable_const).mul measurable_const).mul ?_).mul
         (hψ0m.comp Y)
       exact ((z0P.continuous.comp z01).measurable.comp Y).inv
     have b:∀(k:SO3) (r:Fin 4),g (k*zb r)=zc r*g k:=fun k r=>by
       have J:∀ i j:Fin 3,(k*zb r).1.1 i j=k.1.1 i j*z04 r j:=fun i j=>by
         simp[zb,SL3.mul_val,Matrix.mul_diagonal]
       have d:z04 r 0≠0:=by fin_cases r<;>(dsimp only[z04];norm_num)
       have c:z04 r 2≠0:=by fin_cases r<;>(dsimp only[z04];simp only[Matrix.cons_val];norm_num)
       have a:((k*zb r).1.1 0 0≠0∧(k*zb r).1.1 2 2≠0) ↔ (k.1.1 0 0≠0∧k.1.1 2 2≠0):=by
         rw[J 0 0,J 2 2];simp[d,c]
       by_cases hc:k.1.1 0 0≠0∧k.1.1 2 2≠0
       · have hc':(k*zb r).1.1 0 0≠0∧(k*zb r).1.1 2 2≠0:=a.mpr hc
         have hp:invBruhatP (k*zb r)=invBruhatP k:=by
           ext i;fin_cases i
           · change (k*zb r).1.1 1 0/(k*zb r).1.1 0 0=k.1.1 1 0/k.1.1 0 0
             rw[J 1 0,J 0 0];exact mul_div_mul_right _ _ d
           · change -(k*zb r).1.1 1 2/(k*zb r).1.1 2 2 = -k.1.1 1 2/k.1.1 2 2
             rw[J 1 2,J 2 2,←neg_mul];exact mul_div_mul_right _ _ c
           · change -(k*zb r).1.1 0 2/(k*zb r).1.1 2 2 = -k.1.1 0 2/k.1.1 2 2
             rw[J 0 2,J 2 2,←neg_mul];exact mul_div_mul_right _ _ c
         have hsgn:(if 0 < (k*zb r).1.1 0 0 then (1:ℂ) else -1) = zc r*(if 0 < k.1.1 0 0 then (1:ℂ) else -1):=by
           rw[J 0 0];rcases lt_or_gt_of_ne hc.1 with hlt | hgt
           · have hn:0 < -k.1.1 0 0:=neg_pos.mpr hlt
             fin_cases r<;>simp[zc,z04,hlt.not_gt,hn]
           · have hn:¬(0 < -k.1.1 0 0):=by linarith
             fin_cases r<;>simp[zc,z04,hgt,hn]
         simp only[g,if_pos hc,if_pos hc',hp,hsgn];ring
       · have hc':¬((k*zb r).1.1 0 0≠0∧(k*zb r).1.1 2 2≠0) :=fun h=>hc (a.mp h)
         simp[g,if_neg hc,if_neg hc']
     have Q:∀(p:R3) (r:Fin 4),g (iwK (nbar p)*zb r) =
         zc r*((sqrt c0Real:ℝ):ℂ)*(iwMult (nbar p))⁻¹ * ψ0 p:=fun p r=>by
       rcases z4M p r with⟨h0,h2,hsgn,hp⟩;dsimp only[g];rw[if_pos ⟨h0,h2⟩,hsgn,hp]
     have y:MemLp g 2 muK:=by
       refine⟨l.aestronglyMeasurable, ?_⟩
       rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
       simp only[ENNReal.toReal_ofNat]
       have t:z16 (fun k=>‖g k‖ₑ ^ (2:ℝ)):=fun k r=>by
         simp[b,enorm_mul,←ofReal_norm (zc r),z2Q]
       rw[z17 (l.enorm.pow_const (2:ℝ)) t]
       have n:zo (fun k=>‖g k‖ₑ ^ (2:ℝ)) = c0Enn * ∫⁻ p:R3,‖(ψ : R3→ℂ) p‖ₑ ^ (2:ℝ) ∂volume:=by
         rw[zo]
         calc ∫⁻ p:R3,ofReal (iwJac (nbar p))*‖g (iwK (nbar p))‖ₑ ^ (2:ℝ)
               = ∫⁻ p:R3,c0Enn*‖ψ0 p‖ₑ ^ (2:ℝ):=by
                 refine MeasureTheory.lintegral_congr fun p => ?_
                 have hs:=Q p 0;rw[z0h,mul_one] at hs
                 have hd0:zc 0=1:=by simp[zc,z04]
                 rw[hs,hd0,one_mul,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
                   ENNReal.rpow_natCast]
                 rw[enorm_mul,enorm_mul,mul_pow,mul_pow,← ofReal_norm (((sqrt c0Real:ℝ):ℂ)),norm_real,Real.norm_of_nonneg (sqrt_nonneg _),← ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt z3W.le,z4Q,← ofReal_norm ((iwMult (nbar p))⁻¹),norm_inv,← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)),inv_pow,zv,← mul_assoc _ (c0Enn*_),←mul_assoc (ofReal (iwJac (nbar p))) c0Enn,mul_comm (ofReal (iwJac (nbar p))) c0Enn,mul_assoc c0Enn,←ENNReal.ofReal_mul (z2C (nbar p)).le,mul_inv_cancel₀ (z2C (nbar p)).ne',ENNReal.ofReal_one,mul_one];rw[←ENNReal.rpow_natCast]
             _=c0Enn * ∫⁻ p:R3,‖ψ0 p‖ₑ ^ (2:ℝ) :=MeasureTheory.lintegral_const_mul _ (hψ0m.enorm.pow_const _)
             _=c0Enn * ∫⁻ p:R3,‖(ψ : R3→ℂ) p‖ₑ ^ (2:ℝ):=by
                 congr 1
                 exact MeasureTheory.lintegral_congr_ae (hψ0ae.mono fun p hp=>by dsimp only;rw[←hp])
       rw[n,←mul_assoc,ENNReal.inv_mul_cancel zr.1.ne' zr.2.ne,one_mul];have hlt:=Lp.eLpNorm_lt_top ψ
       rw[MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
       simpa only[ENNReal.toReal_ofNat] using hlt
     let f:H0:=⟨y.toLp g,fun r=>by
       apply Lp.ext
       filter_upwards [z3f r (y.toLp g),(z1l r).ae_eq_comp y.coeFn_toLp,Lp.coeFn_smul (zc r) (y.toLp g),y.coeFn_toLp] with k hk1 hk2 hk3 hk4
       dsimp at hk2;rw[hk1,hk2,hk3,Pi.smul_apply,smul_eq_mul,hk4];exact b k r⟩
     refine⟨f,Lp.ext ?_⟩
     filter_upwards [MemLp.coeFn_toLp (zg f).1,z1f.ae_eq_comp y.coeFn_toLp,hψ0ae] with p h1 h2 h3;change (((zg f).1.toLp _ : L2R3):R3→ℂ) p=(ψ : R3→ℂ) p;rw[h1];dsimp at h2;rw[h2];have hs:=Q p 0;rw[z0h,mul_one] at hs
     have hd0:zc 0=1:=by simp[zc,z04]
     have o : ψ0 p=(ψ : R3→ℂ) p:=h3.symm;rw[hs,hd0,one_mul,o]
     have e:(((sqrt c0Real)⁻¹ : ℝ):ℂ)*((sqrt c0Real:ℝ):ℂ)=1:=by
       rw[←ofReal_mul,inv_mul_cancel₀ (sqrt_pos.mpr z3W).ne',ofReal_one]
     have s:iwMult (nbar p)*(iwMult (nbar p))⁻¹ = 1 :=mul_inv_cancel₀ (z5Z (nbar p))
     calc (((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) *
           (((sqrt c0Real:ℝ):ℂ)*(iwMult (nbar p))⁻¹ * (ψ : R3→ℂ) p)
         = ((((sqrt c0Real)⁻¹ : ℝ):ℂ)*((sqrt c0Real:ℝ):ℂ)) *
           (iwMult (nbar p)*(iwMult (nbar p))⁻¹)*(ψ : R3→ℂ) p:=by ring
       _=(ψ : R3→ℂ) p:=by rw[e,s,one_mul,one_mul]
def z0L:H0 ≃ₗᵢ[ℂ] L2R3 :=LinearIsometryEquiv.ofSurjective
   { toFun:=fun f=>(zg f).1.toLp _
     map_add':=fun f1 f2=>by
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp (zg (f1+f2)).1,Lp.coeFn_add ((zg f1).1.toLp _) ((zg f2).1.toLp _),MemLp.coeFn_toLp (zg f1).1,MemLp.coeFn_toLp (zg f2).1,z1f.tendsto_ae.eventually (Lp.coeFn_add f1.1 f2.1)]
         with p h12 ha h1 h2 hb
       rw[h12,ha,Pi.add_apply,h1,h2];change _*(f1.1+f2.1:L2K) _=_;rw[hb,Pi.add_apply,mul_add]
     map_smul':=fun c f=>by
       apply Lp.ext
       filter_upwards [MemLp.coeFn_toLp (zg (c•f)).1,Lp.coeFn_smul c ((zg f).1.toLp _),MemLp.coeFn_toLp (zg f).1,z1f.tendsto_ae.eventually (Lp.coeFn_smul c f.1)]
         with p hcf ha hf hb
       change _=((c•((zg f).1.toLp _):L2R3):R3→ℂ) p;rw[hcf,ha,Pi.smul_apply,smul_eq_mul,hf];change _*(c•f.1:L2K) _=_;rw[hb,Pi.smul_apply,smul_eq_mul];ring
     norm_map':=fun f=>by
       rw[Lp.norm_def,
         MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
       simp only[ENNReal.toReal_ofNat]
       have heq:(∫⁻ p:R3,‖(((zg f).1.toLp _ : L2R3):R3→ℂ) p‖ₑ ^ (2:ℝ)
             ∂volume)=ofReal (‖f‖ ^ 2):=by
         refine (MeasureTheory.lintegral_congr_ae ((MemLp.coeFn_toLp (zg f).1).mono fun p hp => ?_)).trans
           (zg f).2
         rw[hp,←ENNReal.rpow_natCast];norm_num
       change ((∫⁻ p:R3,‖(((zg f).1.toLp _ : L2R3):R3→ℂ) p‖ₑ ^ (2:ℝ) ∂volume)^(1/(2:ℝ))).toReal=‖f‖;rw[heq,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal (sq_nonneg _),← Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
       norm_num }
   z5t
lemma z62 (f:H0) : ∀ᵐ p ∂(volume:Measure R3),(z0L f:R3→ℂ) p = (((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (nbar p) * (f.1:SO3→ℂ) (iwK (nbar p)) :=
 MemLp.coeFn_toLp (zg f).1
lemma z5c:eta0.comp SO3.subtype=pi0.comp SO3.subtype:=by
 ext k f;simp[eta0,z1R k.2]
def z5u (r:Fin 3):C(SO3,ℂ) :=⟨fun k=>((k.1.1 r 0:ℝ):ℂ),continuous_ofReal.comp ((zf r 0).continuous.comp continuous_subtype_val)⟩
lemma z5d (r:Fin 3) (k:SO3) (s:Fin 4) : z5u r (k*zb s)=zc s*z5u r k:=by
 simp[z5u,zc,zb,SL3.mul_val,Matrix.mul_diagonal,mul_comm]
def z03 (r:Fin 3):H0:=zn (z5u r) (z5d r)
lemma z39 (r:Fin 3) : ∀ᵐ k ∂muK,((z03 r).1:SO3→ℂ) k=((k.1.1 r 0:ℝ):ℂ) :=
 z1e (z5u r) (z5d r)
lemma z18:z03 0≠0:=by
 intro h
 have J : ∫ k:SO3,k.1.1 0 0^2 ∂muK=0:=by
  have j:‖z03 0‖ ^ 2=0:=by simp[h]
  rw[z4R] at j;refine (MeasureTheory.integral_congr_ae ((z39 0).mono fun k hk => ?_)).trans j
  rw[hk,norm_real,Real.norm_eq_abs,sq_abs]
 have q:Continuous (fun k:SO3=>k.1.1 0 0^2) :=((zf 0 0).continuous.comp continuous_subtype_val).pow 2
 have y:0 < ∫ k:SO3,k.1.1 0 0^2 ∂muK :=MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x:=(1:SO3)) q
   (q.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   (fun k=>sq_nonneg _) (by change (1:ℝ)^2≠0;norm_num)
 linarith
instance:Nontrivial H0:=⟨⟨z03 0,0,z18⟩⟩
lemma z63 (k0:SO3) (r:Fin 3) : pi0 k0.1 (z03 r) = ∑ s:Fin 3,((k0.1.1 s r:ℝ):ℂ)•z03 s:=by
 apply zB;apply Lp.ext
 have y:k0.1⁻¹ = (k0⁻¹).1:=rfl;have j:MeasureTheory.MeasurePreserving (fun k:SO3=>k0⁻¹ * k) muK muK :=measurePreserving_mul_left muK k0⁻¹
 filter_upwards [z0E k0.1 (z03 r),j.quasiMeasurePreserving.tendsto_ae.eventually (z39 r),z1P Finset.univ (fun s:Fin 3=>((k0.1.1 s r:ℝ):ℂ)•(z03 s).1),eventually_all.mpr fun s:Fin 3 => Lp.coeFn_smul ((k0.1.1 s r:ℝ):ℂ) (z03 s).1,eventually_all.mpr fun s:Fin 3=>z39 s] with k hk1 hk2 hsum hsm hb
 change ((z1d k0.1 (z03 r)).1:SO3→ℂ) k = ((∑ s:Fin 3,((k0.1.1 s r:ℝ):ℂ)•(z03 s).1:L2K):SO3→ℂ) k;rw[hk1,y,z3b,z2D,one_mul,(z3V k0⁻¹ k).1,(z2a k).1];rw[hk2,hsum]
 have q:(k0⁻¹ * k).1.1 r 0 = ∑ s:Fin 3,k0.1.1 s r*k.1.1 s 0:=by
  change ((k0.1)⁻¹.1*k.1.1) r 0=_;rw[z2N k0.2];simp[mul_apply]
 rw[q,Complex.ofReal_sum];refine sum_congr rfl fun s _ => ?_
 rw[hsm s,Pi.smul_apply,smul_eq_mul,hb s,ofReal_mul]
lemma z34 (U:H0 ≃ₗᵢ[ℂ] H0)
  (hU:∀(k:SO3) (x:H0),U (pi0 k.1 x)=pi0 k.1 (U x)) :
  ∃ d:ℂ,‖d‖=1∧U (z03 0)=d•z03 0:=by
 let y:Fin 3→H0:=fun s=>U (z03 s)
 choose ψ hψsm hψae using fun s:Fin 3=>Lp.aestronglyMeasurable (y s).1
 have hψm:∀ s:Fin 3,Measurable (ψ s):=fun s=>(hψsm s).measurable
 have l:∀ k0:SO3,∀ᵐ k ∂muK,
   ψ 0 (k0*k) = ∑ s:Fin 3,((k0.1.1 0 s:ℝ):ℂ) * ψ s k:=fun k0=>by
  have D:pi0 (k0⁻¹).1 (y 0) = ∑ s:Fin 3,(((k0⁻¹).1.1 s 0:ℝ):ℂ)•y s:=by
   rw[←hU k0⁻¹ (z03 0),z63,map_sum];exact sum_congr rfl fun s _=>map_smul U _ _
  have hmp:=(measurePreserving_mul_left muK k0).quasiMeasurePreserving
  have j:∀ s:Fin 3,(k0⁻¹).1.1 s 0=k0.1.1 0 s:=fun s=>by
   exact congr_fun (congr_fun (z2N k0.2) s) 0
  filter_upwards [hmp.ae_eq_comp (hψae 0),z0E (k0⁻¹).1 (y 0),z1P Finset.univ (fun s:Fin 3=>(((k0⁻¹).1.1 s 0:ℝ):ℂ)•(y s).1),eventually_all.mpr fun s:Fin 3 => Lp.coeFn_smul (((k0⁻¹).1.1 s 0:ℝ):ℂ) (y s).1,eventually_all.mpr fun s:Fin 3=>hψae s] with k ha hpi hsum hsm hb
  have r:((pi0 (k0⁻¹).1 (y 0)).1:SO3→ℂ) k=((y 0).1:SO3→ℂ) (k0*k):=by
   change ((z1d (k0⁻¹).1 (y 0)).1:SO3→ℂ) k=_;rw[hpi]
   have:((k0⁻¹).1)⁻¹ * k.1=k0.1*k.1:=by change ((k0.1)⁻¹)⁻¹ * k.1=_;rw[inv_inv]
   rw[this,z3b,z2D,one_mul,(z3V k0 k).1,(z2a k).1]
  change ψ 0 (k0*k)=_;dsimp at ha;rw[←ha,←r]
  have A:((pi0 (k0⁻¹).1 (y 0)).1:SO3→ℂ) k = ((∑ s:Fin 3,(((k0⁻¹).1.1 s 0:ℝ):ℂ)•(y s).1:L2K):SO3→ℂ) k:=by
   have f:(pi0 (k0⁻¹).1 (y 0)).1 = ∑ s:Fin 3,(((k0⁻¹).1.1 s 0:ℝ):ℂ)•(y s).1:=by
    rw[D];exact AddSubmonoidClass.coe_finsetSum _ _
   rw[f]
  rw[A,hsum];refine sum_congr rfl fun s _ => ?_
  rw[hsm s,Pi.smul_apply,smul_eq_mul,hb s,j]
 let n:Set (SO3×SO3) :=
  {p | ψ 0 (p.1*p.2) ≠ ∑ s:Fin 3,((p.1.1.1 0 s:ℝ):ℂ) * ψ s p.2}
 have q:MeasurableSet n:=by
  have:SecondCountableTopology SO3 :=IsInducing.subtypeVal.secondCountableTopology;have:BorelSpace (SO3×SO3):=Prod.borelSpace;have c:Measurable (fun p:SO3×SO3=>p.1*p.2):=continuous_mul.measurable
  refine (isClosed_diagonal.measurableSet.preimage (((hψm 0).comp c).prodMk ?_)).compl
  change Measurable fun p:SO3×SO3 => ∑ s:Fin 3,((p.1.1.1 0 s:ℝ):ℂ) * ψ s p.2
  refine Finset.measurable_sum Finset.univ fun s _ => ?_
  exact (continuous_ofReal.comp ((zf 0 s).continuous.comp (continuous_subtype_val.comp continuous_fst))).measurable.mul
   ((hψm s).comp measurable_snd)
 have b:(muK.prod muK) n=0:=by
  rw[prod_apply q];simp only[MeasureTheory.lintegral_eq_zero_iff (measurable_measure_prodMk_left q)];exact Eventually.of_forall fun k0=>MeasureTheory.ae_iff.mp (l k0)
 have e:∀ᵐ k1 ∂muK,∀ᵐ k0 ∂muK,ψ 0 (k0*k1) = ∑ s:Fin 3,((k0.1.1 0 s:ℝ):ℂ) * ψ s k1:=by
  have:=(Measure.prod_apply_symm q).symm.trans b;rw[MeasureTheory.lintegral_eq_zero_iff (measurable_measure_prodMk_right q)] at this;exact this.mono fun k1 Y=>MeasureTheory.ae_iff.mpr Y
 obtain⟨k1,Y⟩:=e.exists
 have J:∀ᵐ h ∂muK,((y 0).1:SO3→ℂ) h = ∑ t:Fin 3,(∑ s:Fin 3,((k1.1.1 s t:ℝ):ℂ) * ψ s k1)*((h.1.1 0 t:ℝ):ℂ):=by
  have hmp:=(measurePreserving_mul_right muK k1⁻¹).quasiMeasurePreserving;filter_upwards [hψae 0,hmp.tendsto_ae.eventually Y] with h hh hk;rw[hh];have o:h*k1⁻¹ * k1=h:=inv_mul_cancel_right h k1;have a:=hk;dsimp at a;rw[o] at a;rw[a]
  have z:∀ s:Fin 3,(h*k1⁻¹).1.1 0 s = ∑ t:Fin 3,h.1.1 0 t*k1.1.1 s t:=fun s=>by
   have E:(k1.1)⁻¹.1=k1.1.1ᵀ:=z2N k1.2;have F:(h*k1⁻¹).1.1=h.1.1*(k1.1)⁻¹.1:=rfl;rw[F,E,mul_apply];rfl
  have C : ∑ s:Fin 3,((h.1*(k1.1)⁻¹).1 0 s:ℂ) * ψ s k1 = ∑ s:Fin 3, ∑ t:Fin 3,((h.1.1 0 t:ℝ):ℂ)*((k1.1.1 s t:ℝ):ℂ) * ψ s k1 :=
   (sum_congr rfl fun s _=>by
   rw[show (h.1*(k1.1)⁻¹).1 0 s=(h*k1⁻¹).1.1 0 s from rfl,
    z s,Complex.ofReal_sum,sum_mul]
   exact sum_congr rfl fun t _=>by rw[ofReal_mul,mul_assoc])
  refine C.trans ?_
  rw[sum_comm];refine sum_congr rfl fun t _ => ?_
  rw[sum_mul]
  exact sum_congr rfl fun s _=>by ring
 set d:Fin 3→ℂ:=fun t => ∑ s:Fin 3,((k1.1.1 s t:ℝ):ℂ) * ψ s k1
 have Q:y 0=d 0•z03 0:=by
  apply zB;apply Lp.ext
  filter_upwards [J,(z1l 1).tendsto_ae.eventually J,z4q (y 0) 1,Lp.coeFn_smul (d 0) (z03 0).1,z39 0] with h h1 h2 hm hsm hb
  have H:zc 1=1:=by simp[zc,z04]
  rw[H,one_mul] at hm
  have v:(h*zb 1).1.1 0 0=h.1.1 0 0:=by
   simp[zb,z04,SL3.mul_val,Matrix.mul_diagonal]
  have g:(h*zb 1).1.1 0 1 = -h.1.1 0 1:=by
   simp[zb,z04,SL3.mul_val,Matrix.mul_diagonal]
  have B:(h*zb 1).1.1 0 2 = -h.1.1 0 2:=by
   simp[zb,z04,SL3.mul_val,Matrix.mul_diagonal]
  rw[sum_univ_three] at h1
  have u:((y 0).1:SO3→ℂ) (h*zb 1) = d 0 * ↑((h*zb 1).1.1 0 0)+d 1 * ↑((h*zb 1).1.1 0 1) +
    d 2 * ↑((h*zb 1).1.1 0 2):=by
   have G:((y 0).1:SO3→ℂ) (h*zb 1) = ∑ t:Fin 3,d t * ↑((h*zb 1).1.1 0 t):=h2
   rwa [sum_univ_three] at G
  rw[hm,v,g,B,ofReal_neg,ofReal_neg] at u;change ((y 0).1:SO3→ℂ) h=((d 0•(z03 0).1:L2K):SO3→ℂ) h;rw[hsm,Pi.smul_apply,smul_eq_mul,hb]
  have w:(2:ℂ)*((y 0).1:SO3→ℂ) h=(2:ℂ)*(d 0*((h.1.1 0 0:ℝ):ℂ)):=by
   linear_combination h1+u
  exact mul_left_cancel₀ two_ne_zero w
 refine⟨d 0, ?_,Q⟩
 have K:‖y 0‖=‖z03 0‖ := U.norm_map (z03 0);rw[Q,norm_smul] at K;exact mul_right_cancel₀ (norm_ne_zero_iff.mpr z18) (K.trans (one_mul _).symm)
def zz (t:ℝ):SL3 :=
 ⟨diagonal ![Real.exp (2*t),Real.exp (-t),Real.exp (-t)],by
  rw[det_diagonal,Fin.prod_univ_three];simp only[cons_val_zero,cons_val_one,Matrix.cons_val,isValue,←exp_add];convert exp_zero using 2;ring⟩
lemma z40 (t:ℝ):(zz t)⁻¹ = zz (-t):=by
 apply mul_left_cancel (a:=zz t)
 rw[mul_inv_cancel];apply SL3.ext;simp only[zz,SL3.mul_val,Matrix.diagonal_mul_diagonal,SL3.one_val];rw[←Matrix.diagonal_one];congr 1;funext i;fin_cases i <;> simp[←exp_add]
lemma z5e (t:ℝ):theta (zz t)=zz (-t):=by
 apply SL3.ext;ext i j;change ((zz t)⁻¹).1 j i=(zz (-t)).1 i j;rw[z40];fin_cases i<;>fin_cases j<;>simp only[zz,diagonal_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val, ↓reduceIte,Fin.reduceEq,mul_neg,neg_neg]
lemma z3g : ¬∃ U:H0 ≃ₗᵢ[ℂ] H0,∀(g:SL3) (x:H0),U (eta0 g x)=pi0 g (U x):=by
 rintro⟨U,hU⟩
 obtain⟨d,hd,qb⟩:=z34 U fun k x=>by
  simpa[eta0,z1R k.2] using hU k.1 x
 let φ : ℝ→ℝ:=fun t=>(@inner ℂ H0 _ (z03 0) (pi0 (zz t) (z03 0))).im
 have K:∀ t:ℝ, φ (-t) = φ t:=fun t=>by
  have C:@inner ℂ H0 _ (z03 0) (pi0 (zz (-t)) (z03 0)) = @inner ℂ H0 _ (z03 0) (pi0 (zz t) (z03 0)):=by
   have qk:pi0 (zz (-t)) (z03 0)=eta0 (zz t) (z03 0):=by
    simp[eta0,z5e]
   rw[qk,←U.inner_map_map,hU,qb,map_smul,@inner_smul_left ℂ H0 _ _,@inner_smul_right ℂ H0 _ _,←mul_assoc]
   have qc:starRingEnd ℂ d*d=1:=by
    rw[mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hd];simp
   rw[qc,one_mul]
  exact congrArg Complex.im C
 let J:ℝ→SO3→ℝ:=fun t k =>
  Real.exp (-4*t)*k.1.1 0 0^2+Real.exp (2*t)*(1-k.1.1 0 0^2)
 let Q:ℝ→SO3→ℝ:=fun t k =>
  Real.exp (4*t)*k.1.1 0 2^2+Real.exp (-2*t)*(1-k.1.1 0 2^2)
 have o:∀(t:ℝ) (k:SO3),zx (z0g ((zz t)⁻¹ * k.1).1 0)=J t k:=by
  intro t k
  have hc:k.1.1 0 0^2+k.1.1 1 0^2+k.1.1 2 0^2=1:=by
   have:=congr_fun (congr_fun k.2 0) 0;simpa[mul_apply,sum_univ_three,sq,add_assoc] using this
  rw[z40];simp only[zx,z0g,zz,SL3.mul_val,Matrix.diagonal_mul,sum_univ_three,cons_val_zero,cons_val_one,cons_val_two,mul_pow,←Real.exp_nat_mul,J]
  have h1:Real.exp ((2:ℕ)*(2 * -t))=Real.exp (-4*t):=by congr 1;push_cast;ring
  have h2:Real.exp ((2:ℕ) * - -t)=Real.exp (2*t):=by congr 1;push_cast;ring
  have hv2:Matrix.vecHead (Matrix.vecTail ![Real.exp (- -t),Real.exp (- -t)])^2 =
    Real.exp (2*t):=by change Real.exp (- -t)^2=_;rw[←Real.exp_nat_mul,h2]
  rw[h1,h2,hv2]
  linear_combination Real.exp (2*t)*hc
 have m:∀(t:ℝ) (k:SO3),zx (z0g (theta ((zz t)⁻¹ * k.1)).1 2)=Q t k:=by
  intro t k
  have hc:k.1.1 0 2^2+k.1.1 1 2^2+k.1.1 2 2^2=1:=by
   have:=congr_fun (congr_fun k.2 2) 2;simpa[mul_apply,sum_univ_three,sq,add_assoc] using this
  rw[map_mul,z40,z5e,neg_neg,z1R k.2];simp only[zx,z0g,zz,SL3.mul_val,Matrix.diagonal_mul,sum_univ_three,cons_val_zero,cons_val_one,cons_val_two,mul_pow,←Real.exp_nat_mul,Q]
  have h1:Real.exp ((2:ℕ)*(2*t))=Real.exp (4*t):=by congr 1;push_cast;ring
  have h2:Real.exp ((2:ℕ) * -t)=Real.exp (-2*t):=by congr 1;push_cast;ring
  have hv2:Matrix.vecHead (Matrix.vecTail ![Real.exp (-t),Real.exp (-t)])^2 =
    Real.exp (-2*t):=by change Real.exp (-t)^2=_;rw[←Real.exp_nat_mul,h2]
  rw[h1,h2,hv2]
  linear_combination Real.exp (-2*t)*hc
 have y:∀(t:ℝ) (k:SO3),0 < J t k:=fun t k=>by
  rw[←o];exact zZ (z15 _)
 have q:∀(t:ℝ) (k:SO3),0 < Q t k:=fun t k=>by
  rw[←m];exact zZ fun h=>by
   set M:Mat3:=(theta ((zz t)⁻¹ * k.1)).1
   have h0:M 0 2=0:=congr_fun h 0;have h1:M 1 2=0:=congr_fun h 1;have h2:M 2 2=0:=congr_fun h 2
   have hd:M.det=0:=by rw[det_fin_three,h0,h1,h2];ring
   linarith [(theta ((zz t)⁻¹ * k.1)).2]
 let θf:ℝ→SO3→ℝ:=fun t k => -(2:ℝ)⁻¹ * (log (Q t k)+log (J t k))
 let N:ℝ→SO3→ℝ:=fun t k =>
  (J t k)⁻¹ * (sqrt (Q t k))⁻¹ * Real.exp (-2*t)*k.1.1 0 0^2
 let F:ℝ→SO3→ℝ:=fun t k=>N t k*Real.sin (θf t k)
 have hφ_eq:∀ t:ℝ, φ t = ∫ k:SO3,F t k ∂muK:=fun t=>by
  change (@inner ℂ L2K _ (z03 0).1 (pi0 (zz t) (z03 0)).1).im=_;rw[MeasureTheory.L2.inner_def];change Complex.imCLM (∫ k:SO3,_ ∂muK)=_;rw[←Complex.imCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (z03 0).1 (pi0 (zz t) (z03 0)).1)];refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [z39 0,z0E (zz t) (z03 0),(z0D (zz t)⁻¹).tendsto_ae.eventually (z39 0)] with k hb hpi hbk;have R:((pi0 (zz t) (z03 0)).1:SO3→ℂ) k = iwMult ((zz t)⁻¹ * k.1)*((z03 0).1:SO3→ℂ) (iwK ((zz t)⁻¹ * k.1)):=hpi;simp only[Complex.imCLM_apply,RCLike.inner_apply];rw[hb,R,hbk,mul_comm _ (starRingEnd ℂ _)]
  have H:iwA0 ((zz t)⁻¹ * k.1)=sqrt (J t k):=by rw[iwA0,o]
  have q4:iwA2 ((zz t)⁻¹ * k.1)=(sqrt (Q t k))⁻¹ := by
   rw[z2k,m]
  have q7:(iwK ((zz t)⁻¹ * k.1)).1.1 0 0 = (sqrt (J t k))⁻¹ * (Real.exp (-2*t)*k.1.1 0 0):=by
   change (iwA0 ((zz t)⁻¹ * k.1))⁻¹ * ((zz t)⁻¹ * k.1).1 0 0=_;rw[H,z40];simp[zz,SL3.mul_val,Matrix.diagonal_mul]
  have q5:log (iwA2 ((zz t)⁻¹ * k.1))-log (iwA0 ((zz t)⁻¹ * k.1)) = θf t k:=by
   rw[H,q4,log_inv,Real.log_sqrt (y t k).le,Real.log_sqrt (q t k).le];simp only[θf];ring
  have qe:(iwMult ((zz t)⁻¹ * k.1)).im = (sqrt (J t k))⁻¹ * (sqrt (Q t k))⁻¹ * Real.sin (θf t k):=by
   simp only[iwMult,z05,q5];rw[H,q4,mul_comm Complex.I,Complex.exp_mul_I,Complex.im_ofReal_mul];simp[Complex.cos_ofReal_im,Complex.sin_ofReal_re,mul_assoc]
  rw[q7]
  have O:(starRingEnd ℂ ((k.1.1 0 0:ℝ):ℂ) * (iwMult ((zz t)⁻¹ * k.1) * ((((sqrt (J t k))⁻¹ * (Real.exp (-2*t)*k.1.1 0 0):ℝ):ℂ)))).im = (iwMult ((zz t)⁻¹ * k.1)).im *
     ((sqrt (J t k))⁻¹ * Real.exp (-2*t)*k.1.1 0 0^2):=by
   rw[Complex.conj_ofReal]
   have:((k.1.1 0 0:ℝ):ℂ)*(iwMult ((zz t)⁻¹ * k.1) * ((((sqrt (J t k))⁻¹ * (Real.exp (-2*t)*k.1.1 0 0):ℝ):ℂ))) = ((((sqrt (J t k))⁻¹ * Real.exp (-2*t)*k.1.1 0 0^2:ℝ):ℂ)) *
     iwMult ((zz t)⁻¹ * k.1):=by push_cast;ring
   rw[this,Complex.im_ofReal_mul,mul_comm]
  rw[O,qe]
  have q0:(sqrt (J t k))⁻¹ * (sqrt (J t k))⁻¹ = (J t k)⁻¹ := by
   rw[←mul_inv,Real.mul_self_sqrt (y t k).le]
  simp only[F,N]
  linear_combination Real.sin (θf t k)*(sqrt (Q t k))⁻¹ * Real.exp (-2*t)*k.1.1 0 0^2*q0
 let e:ℝ→SO3→ℝ:=fun t k =>
  -4*Real.exp (-4*t)*k.1.1 0 0^2+2*Real.exp (2*t)*(1-k.1.1 0 0^2)
 let b:ℝ→SO3→ℝ:=fun t k =>
  4*Real.exp (4*t)*k.1.1 0 2^2-2*Real.exp (-2*t)*(1-k.1.1 0 2^2)
 let θf':ℝ→SO3→ℝ:=fun t k => -(2:ℝ)⁻¹ * (b t k/Q t k+e t k/J t k)
 let u:ℝ→SO3→ℝ:=fun t k =>
  (-(e t k/J t k^2)*(sqrt (Q t k))⁻¹ + (J t k)⁻¹ * (-(b t k/(2*sqrt (Q t k)*Q t k)))) * Real.exp (-2*t)*k.1.1 0 0^2 + (J t k)⁻¹ * (sqrt (Q t k))⁻¹ * (-2*Real.exp (-2*t))*k.1.1 0 0^2
 let w:ℝ→SO3→ℝ:=fun t k =>
  u t k*Real.sin (θf t k)+N t k*(Real.cos (θf t k) * θf' t k)
 have r:∀(k:SO3) (t:ℝ),HasDerivAt (fun x=>F x k) (w t k) t:=fun k t=>by
  have T:HasDerivAt (fun x=>J x k) (e t k) t:=by
   have h1:=(((hasDerivAt_id' t).const_mul (-4)).exp).mul_const (k.1.1 0 0^2);have h2:=(((hasDerivAt_id' t).const_mul 2).exp).mul_const (1-k.1.1 0 0^2)
   have heq:e t k=Real.exp (-4*t)*(-4*1)*k.1.1 0 0^2 +
     Real.exp (2*t)*(2*1)*(1-k.1.1 0 0^2):=by dsimp only[e];ring
   rw[heq];exact h1.add h2
  have q2:HasDerivAt (fun x=>Q x k) (b t k) t:=by
   have h1:=(((hasDerivAt_id' t).const_mul 4).exp).mul_const (k.1.1 0 2^2);have h2:=(((hasDerivAt_id' t).const_mul (-2)).exp).mul_const (1-k.1.1 0 2^2)
   have heq:b t k=Real.exp (4*t)*(4*1)*k.1.1 0 2^2 +
     Real.exp (-2*t)*(-2*1)*(1-k.1.1 0 2^2):=by dsimp only[b];ring
   rw[heq];exact h1.add h2
  have hdθ : HasDerivAt (fun x => θf x k) (θf' t k) t :=((q2.log (q t k).ne').add (T.log (y t k).ne')).const_mul (-(2:ℝ)⁻¹)
  have P:HasDerivAt (fun x=>(J x k)⁻¹) (-(e t k/J t k^2)) t:=by
   rw[←neg_div];exact T.inv (y t k).ne'
  have S:HasDerivAt (fun x=>(sqrt (Q x k))⁻¹)
    (-(b t k/(2*sqrt (Q t k)*Q t k))) t:=by
   have h:=(q2.sqrt (q t k).ne').inv (sqrt_pos.mpr (q t k)).ne'
   have heq : -(b t k/(2*sqrt (Q t k)*Q t k)) = -(b t k/(2*sqrt (Q t k)))/sqrt (Q t k)^2:=by
    rw[sq_sqrt (q t k).le,neg_div,div_div]
   rw[heq];exact h
  have qf:HasDerivAt (fun x=>Real.exp (-2*x)) (-2*Real.exp (-2*t)) t:=by
   have h:=(((hasDerivAt_id' t).const_mul (-2)).exp)
   have heq : -2*Real.exp (-2*t)=Real.exp (-2*t)*(-2*1):=by ring
   rw[heq];exact h
  have qh:HasDerivAt (fun x=>N x k) (u t k) t:=by
   have h:=(HasDerivAt.mul (HasDerivAt.mul P S) qf).mul_const (k.1.1 0 0^2)
   have heq:u t k=((-(e t k/J t k^2)*(sqrt (Q t k))⁻¹ + (J t k)⁻¹ * -(b t k/(2*sqrt (Q t k)*Q t k)))*Real.exp (-2*t) +
     (J t k)⁻¹ * (sqrt (Q t k))⁻¹ * (-2*Real.exp (-2*t)))*k.1.1 0 0^2:=by
    dsimp only[u];ring
   rw[heq];exact h
  exact qh.mul hdθ.sin
 have c:Continuous (fun p:ℝ×SO3=>w p.1 p.2):=by
  have hc0:Continuous (fun p:ℝ×SO3=>p.2.1.1 0 0) :=(zf 0 0).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hc2:Continuous (fun p:ℝ×SO3=>p.2.1.1 0 2) :=(zf 0 2).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have Y:∀ a:ℝ,Continuous (fun p:ℝ×SO3=>Real.exp (a*p.1)) :=fun _=>Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hcs0:Continuous (fun p:ℝ×SO3=>J p.1 p.2) :=((Y (-4)).mul (hc0.pow 2)).add ((Y 2).mul (continuous_const.sub (hc0.pow 2)))
  have hcs2:Continuous (fun p:ℝ×SO3=>Q p.1 p.2) :=((Y 4).mul (hc2.pow 2)).add ((Y (-2)).mul (continuous_const.sub (hc2.pow 2)))
  have v:Continuous (fun p:ℝ×SO3=>e p.1 p.2) :=((continuous_const.mul (Y (-4))).mul (hc0.pow 2)).add ((continuous_const.mul (Y 2)).mul (continuous_const.sub (hc0.pow 2)))
  have s:Continuous (fun p:ℝ×SO3=>b p.1 p.2) :=((continuous_const.mul (Y 4)).mul (hc2.pow 2)).sub ((continuous_const.mul (Y (-2))).mul (continuous_const.sub (hc2.pow 2)))
  have hcθ : Continuous (fun p:ℝ×SO3 => θf p.1 p.2) :=continuous_const.mul ((hcs2.log fun p=>(q p.1 p.2).ne').add (hcs0.log fun p=>(y p.1 p.2).ne'))
  have hcθ':Continuous (fun p:ℝ×SO3 => θf' p.1 p.2) :=continuous_const.mul ((s.div hcs2 fun p=>(q p.1 p.2).ne').add (v.div hcs0 fun p=>(y p.1 p.2).ne'))
  have Z:Continuous (fun p:ℝ×SO3=>N p.1 p.2) :=(((hcs0.inv₀ fun p=>(y p.1 p.2).ne').mul (hcs2.sqrt.inv₀ fun p=>(sqrt_pos.mpr (q p.1 p.2)).ne')).mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul (hc0.pow 2)
  have L:Continuous (fun p:ℝ×SO3=>u p.1 p.2):=by
   refine ((((v.div (hcs0.pow 2) fun p=>pow_ne_zero 2 (y p.1 p.2).ne').neg.mul (hcs2.sqrt.inv₀ fun p=>(sqrt_pos.mpr (q p.1 p.2)).ne')).add ((hcs0.inv₀ fun p=>(y p.1 p.2).ne').mul (s.div ((continuous_const.mul hcs2.sqrt).mul hcs2) fun p => mul_ne_zero (mul_ne_zero two_ne_zero (sqrt_pos.mpr (q p.1 p.2)).ne') (q p.1 p.2).ne').neg)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)) |>.mul (hc0.pow 2)).add
    ((((hcs0.inv₀ fun p=>(y p.1 p.2).ne').mul (hcs2.sqrt.inv₀ fun p=>(sqrt_pos.mpr (q p.1 p.2)).ne')).mul (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))).mul (hc0.pow 2))
  exact (L.mul (Real.continuous_sin.comp hcθ)).add
   (Z.mul ((Real.continuous_cos.comp hcθ).mul hcθ'))
 have G:IsCompact ((Icc (-1:ℝ) 1) ×ˢ (Set.univ:Set SO3)) :=isCompact_Icc.prod isCompact_univ;obtain⟨M,hM⟩:=G.exists_bound_of_continuousOn c.continuousOn
 have l:∀ t:ℝ,Continuous (F t):=fun t=>by
  have hc0:Continuous (fun k:SO3=>k.1.1 0 0) :=(zf 0 0).continuous.comp continuous_subtype_val
  have hc2:Continuous (fun k:SO3=>k.1.1 0 2) :=(zf 0 2).continuous.comp continuous_subtype_val
  have hcs0:Continuous (J t):=(continuous_const.mul (hc0.pow 2)).add (continuous_const.mul (continuous_const.sub (hc0.pow 2)));have hcs2:Continuous (Q t):=(continuous_const.mul (hc2.pow 2)).add (continuous_const.mul (continuous_const.sub (hc2.pow 2)));exact ((((hcs0.inv₀ fun k=>(y t k).ne').mul (hcs2.sqrt.inv₀ fun k=>(sqrt_pos.mpr (q t k)).ne')).mul continuous_const).mul (hc0.pow 2)).mul (Real.continuous_sin.comp (continuous_const.mul ((hcs2.log fun k=>(q t k).ne').add (hcs0.log fun k=>(y t k).ne'))))
 have n:HasDerivAt φ (∫ k:SO3,w 0 k ∂muK) 0:=by
  have A : φ = fun t => ∫ k:SO3,F t k ∂muK:=funext hφ_eq
  rw[A]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (Icc_mem_nhds (by norm_num:(-1:ℝ) < 0) (by norm_num:(0:ℝ) < 1))
   (Eventually.of_forall fun t=>(l t).aestronglyMeasurable)
   ((l 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
   (Eventually.of_forall fun k t ht=>hM (t,k) ⟨ht,Set.mem_univ k⟩)
   (integrable_const M)
   (Eventually.of_forall fun k t _=>r k t)).2
 have q9 : ∫ k:SO3,w 0 k ∂muK=0:=by
  have E:HasDerivAt (fun t => φ (-t)) (-(∫ k:SO3,w 0 k ∂muK)) 0:=by
   have h0:HasDerivAt φ (∫ k:SO3,w 0 k ∂muK) (-(0:ℝ)):=by rw[neg_zero];exact n
   have hc:HasDerivAt (fun t => φ (-t)) ((∫ k:SO3,w 0 k ∂muK) * -1) (0:ℝ) :=HasDerivAt.comp (0:ℝ) h0 (hasDerivAt_neg (0:ℝ))
   rw[mul_neg_one] at hc;exact hc
  have q1:(fun t => φ (-t)) = φ := funext K
  rw[q1] at E;linarith [n.unique E]
 have q8:∀ k:SO3,w 0 k=3*(k.1.1 0 0^2-k.1.1 0 2^2)*k.1.1 0 0^2:=by
  intro k
  have h0:J 0 k=1:=by simp[J]
  have h2:Q 0 k=1:=by simp[Q]
  have hθ0 : θf 0 k=0:=by simp[θf,h0,h2]
  have qg:N 0 k=k.1.1 0 0^2:=by simp[N,h0,h2]
  have hθ'0 : θf' 0 k=3*(k.1.1 0 0^2-k.1.1 0 2^2):=by
   simp[θf',h0,h2,e,b];ring
  simp[w,hθ0,qg,hθ'0];ring
 let W:SO3 :=
  ⟨⟨!![0,0,1; 0, -1,0; 1,0,0],by simp[det_fin_three]⟩,by
   change (!![0,0,1; 0, -1,0; 1,0,0]:Mat3)ᵀ * !![0,0,1; 0, -1,0; 1,0,0]=1
   ext i j;fin_cases i<;>fin_cases j <;> simp[mul_apply,sum_univ_three]⟩
 have z : ∫ k:SO3,3*(k.1.1 0 0^2-k.1.1 0 2^2)*k.1.1 0 0^2 ∂muK = ∫ k:SO3,3*(k.1.1 0 2^2-k.1.1 0 0^2)*k.1.1 0 2^2 ∂muK:=by
  rw[←MeasureTheory.integral_mul_right_eq_self (μ := muK) (fun k:SO3 => 3*(k.1.1 0 0^2-k.1.1 0 2^2)*k.1.1 0 0^2) W]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  have q3:(k*W).1.1 0 0=k.1.1 0 2:=by
   simp[W,SL3.mul_val,mul_apply,sum_univ_three]
  have q6:(k*W).1.1 0 2=k.1.1 0 0:=by
   simp[W,SL3.mul_val,mul_apply,sum_univ_three]
  rw[q3,q6]
 have B:Continuous (fun k:SO3=>k.1.1 0 0^2):=((zf 0 0).continuous.comp continuous_subtype_val).pow 2
 have D:Continuous (fun k:SO3=>k.1.1 0 2^2):=((zf 0 2).continuous.comp continuous_subtype_val).pow 2
 have qa:Continuous (fun k:SO3=>3*(k.1.1 0 0^2-k.1.1 0 2^2)*k.1.1 0 0^2):=(continuous_const.mul (B.sub D)).mul B
 have qi:Continuous (fun k:SO3=>3*(k.1.1 0 2^2-k.1.1 0 0^2)*k.1.1 0 2^2):=(continuous_const.mul (D.sub B)).mul D
 have V:Continuous (fun k:SO3=>3*(k.1.1 0 0^2-k.1.1 0 2^2)^2):=continuous_const.mul ((B.sub D).pow 2)
 have qd:2 * ∫ k:SO3,w 0 k ∂muK = ∫ k:SO3,3*(k.1.1 0 0^2-k.1.1 0 2^2)^2 ∂muK:=by
  simp_rw[q8];rw[two_mul];nth_rw 2 [z]
  rw[←integral_add (qa.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (qi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun k=>by ring)
 have qj:0 < ∫ k:SO3,3*(k.1.1 0 0^2-k.1.1 0 2^2)^2 ∂muK :=MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x:=(1:SO3)) V
   (V.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   (fun k=>mul_nonneg (by norm_num) (sq_nonneg _))
   (by change (3:ℝ)*((1:ℝ)^2-(0:ℝ)^2)^2≠0;norm_num)
 linarith
section Irreducibility
open MeasureTheory
abbrev E2:=EuclideanSpace ℝ (Fin 2)
abbrev XE:=ℝ×E2
abbrev L2E (E:Type*) [MeasureSpace E] :=Lp ℂ 2 (volume:Measure E)
def z0k (u v:ℝ):E2:=WithLp.toLp 2 ![u,v]
lemma z1a (u v:ℝ):(z0k u v) 0=u:=rfl
lemma z1u (u v:ℝ):(z0k u v) 1=v:=rfl
lemma z41 (u1 v1 u2 v2:ℝ) : @inner ℝ E2 _ (z0k u1 v1) (z0k u2 v2)=u1*u2+v1*v2:=by
 simp[z0k,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,sum_univ_two,mul_comm]
lemma z1S (y:E2):z0k (y 0) (y 1)=y:=by
 ext i;fin_cases i<;>rfl
lemma z4h:Continuous (fun q:ℝ×ℝ=>z0k q.1 q.2) :=
 (PiLp.continuous_toLp 2 _).comp<|continuous_pi fun i=>by
   fin_cases i
   · exact continuous_fst
   · exact continuous_snd
lemma z3 (i:Fin 2):Continuous (fun y:E2=>y i) :=(continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
def eChar (t:ℝ):ℂ:=(Real.fourierChar t:ℂ)
lemma z2n (t:ℝ):eChar t=Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I):=by
 simp[eChar,Real.fourierChar_apply,mul_assoc]
lemma zk:Continuous eChar:=by
 rw[show eChar=_ from funext z2n];exact Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
lemma z12:eChar 0=1:=by simp[z2n]
lemma z0v (t:ℝ):‖eChar t‖=1:=by rw[z2n,norm_exp_ofReal_mul_I]
lemma z75 (a b:ℝ):eChar (a+b)=eChar a*eChar b:=by
 simp only[z2n,←Complex.exp_add];congr 1;push_cast;ring
lemma z6l (a:ℝ):eChar (-a)=starRingEnd ℂ (eChar a):=by
 rw[z2n,z2n,←Complex.exp_conj];congr 1
 rw[map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
lemma z14 {α : Type*}[MeasurableSpace α] {μ : Measure α}(f:Lp ℂ 2 μ) : ofReal (‖f‖ ^ 2) = ∫⁻ x,‖(f : α → ℂ) x‖ₑ ^ 2 ∂μ := by
 have h:=Lp.norm_def f
 rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
 simp only[ENNReal.toReal_ofNat] at h
 set I := ∫⁻ x,‖(f : α → ℂ) x‖ₑ ^ 2 ∂μ
 have J:(∫⁻ x,‖(f : α → ℂ) x‖ₑ ^ (2:ℝ) ∂μ)=I :=
  lintegral_congr fun _=>by rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast]
 have y:I ≠ ⊤ := by
  have q:=Lp.eLpNorm_lt_top f
  rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at q
  simp only[ENNReal.toReal_ofNat,J] at q;intro ht;simp[ht] at q
 have j:‖f‖ ^ 2=I.toReal:=by
  rw[h,J,←ENNReal.toReal_rpow,←Real.rpow_natCast,←Real.rpow_mul ENNReal.toReal_nonneg];norm_num
 rw[j,ENNReal.ofReal_toReal y]
lemma z3h {α : Type*}[MeasurableSpace α] {μ : Measure α}{f : α → ℂ} (hm:AEStronglyMeasurable f μ) (hf:(∫⁻ x,‖f x‖ₑ ^ 2 ∂μ) < ⊤):MemLp f 2 μ := by
 refine⟨hm, ?_⟩
 rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 simp only[ENNReal.toReal_ofNat]
 rw[show (∫⁻ x,‖f x‖ₑ ^ (2:ℝ) ∂μ) = ∫⁻ x,‖f x‖ₑ ^ 2 ∂μ from lintegral_congr fun _=>by
  rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast]]
 exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne
lemma z6d {α β : Type*}[MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}{ν : Measure β}(f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν) (h : ∫⁻ x,‖(f : α → ℂ) x‖ₑ ^ 2 ∂μ = ∫⁻ y,‖(g : β → ℂ) y‖ₑ ^ 2 ∂ν):‖f‖=‖g‖ := by
 rw[←z14,←z14] at h;have:=congrArg ENNReal.toReal h;rw[ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at this;nlinarith [norm_nonneg f,norm_nonneg g]
lemma z13 {α : Type*}[MeasurableSpace α] {μ : Measure α} {s:Set α}(hs:MeasurableSet s) {φ : α → α}(hφ : Measurable φ) {w : α → ℂ}(hw:Measurable w) (q:∀ F : α → ENNReal,Measurable F → ∫⁻ x,s.indicator (fun x=>‖w x‖ₑ ^ 2*F (φ x)) x ∂μ = ∫⁻ x,F x ∂μ) (k:∀ x∈s,w x≠0) (f:Lp ℂ 2 μ) : MemLp (s.indicator fun x=>w x*(f : α → ℂ) (φ x)) 2 μ ∧ ∫⁻ x,‖s.indicator (fun x=>w x*(f : α → ℂ) (φ x)) x‖ₑ ^ 2 ∂μ = ofReal (‖f‖ ^ 2) ∧ ∀{P : α → Prop},(∀ᵐ y ∂μ,P y)→∀ᵐ x ∂μ,x∈s→P (φ x):=by
 have J:∀{P : α → Prop},(∀ᵐ y ∂μ,P y)→∀ᵐ x ∂μ,x∈s→P (φ x):=fun {P} hP=>by
  obtain⟨B,b,Y,l⟩:=exists_measurable_superset_of_null (ae_iff.mp hP);have g:=q (B.indicator 1) (measurable_one.indicator Y);rw[lintegral_indicator Y] at g;simp[l] at g;have d:=(lintegral_eq_zero_iff (((hw.enorm.pow_const 2).mul ((measurable_one.indicator Y).comp hφ)).indicator hs)).mp g;filter_upwards [d] with x hx hxs;refine Classical.not_not.mp fun e => ?_
  have m : φ x∈B:=b e;simp[indicator_of_mem hxs,indicator_of_mem m,k x hxs] at hx
 obtain⟨f0,a,c⟩:=Lp.aestronglyMeasurable f
 have j:(s.indicator fun x=>w x*(f : α → ℂ) (φ x)) =ᵐ[μ]
   (s.indicator fun x=>w x*f0 (φ x)) :=
  (J c).mono fun x hx=>by by_cases h:x∈s<;>simp[h,hx]
 have Q : ∫⁻ x,‖s.indicator (fun x=>w x*(f : α → ℂ) (φ x)) x‖ₑ ^ 2 ∂μ = ofReal (‖f‖ ^ 2):=by
  rw[lintegral_congr_ae (j.mono fun x hx=>by rw[hx]),
   show (∫⁻ x,‖s.indicator (fun x=>w x*f0 (φ x)) x‖ₑ ^ 2 ∂μ) =
    ∫⁻ x,s.indicator (fun x=>‖w x‖ₑ ^ 2*‖f0 (φ x)‖ₑ ^ 2) x ∂μ from
    lintegral_congr fun x=>by by_cases h:x∈s<;>simp[h,enorm_mul,mul_pow],
   q _ (a.measurable.enorm.pow_const 2),
   lintegral_congr_ae (c.mono fun x hx=>by rw[←hx]),←z14]
 exact⟨z3h (((hw.mul (a.measurable.comp hφ)).indicator hs).aestronglyMeasurable.congr j.symm) (Q.trans_lt ENNReal.ofReal_lt_top),Q,J⟩
def z4D {α : Type*}[MeasurableSpace α] {μ : Measure α} {s:Set α}(hs:MeasurableSet s) {φ : α → α}(hφ : Measurable φ) {w : α → ℂ}(hw:Measurable w) (hiso:∀ F : α → ENNReal,Measurable F → ∫⁻ x,s.indicator (fun x=>‖w x‖ₑ ^ 2*F (φ x)) x ∂μ = ∫⁻ x,F x ∂μ) (hw0:∀ x∈s,w x≠0):Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
 toFun f:=(z13 hs hφ hw hiso hw0 f).1.toLp _
 map_add' f g:=Lp.ext<|by
   have L:=fun h=>z13 hs hφ hw hiso hw0 h
   filter_upwards [(L (f+g)).1.coeFn_toLp,Lp.coeFn_add (L f).1.toLp (L g).1.toLp,(L f).1.coeFn_toLp,(L g).1.coeFn_toLp,(L f).2.2 (Lp.coeFn_add f g)]
     with x h1 ha hf hg hfg
   rw[h1,ha,Pi.add_apply,hf,hg]
   by_cases h:x∈s
   · simp only[indicator_of_mem h];rw[hfg h,Pi.add_apply,mul_add]
   · simp[indicator_of_notMem h]
 map_smul' c f:=Lp.ext<|by
   have L:=fun h=>z13 hs hφ hw hiso hw0 h
   filter_upwards [(L (c•f)).1.coeFn_toLp,Lp.coeFn_smul c (L f).1.toLp,(L f).1.coeFn_toLp,(L f).2.2 (Lp.coeFn_smul c f)] with x h1 hsm hf hcf;dsimp at hsm ⊢;rw[h1,hsm,hf]
   by_cases h:x∈s
   · have hc':((c•f:Lp ℂ 2 μ) : α → ℂ) (φ x)=c*(f : α → ℂ) (φ x):=hcf h
     simp only[indicator_of_mem h,hc'];ring
   · simp[h]
 norm_map' f:=z6d _ f <| (lintegral_congr_ae ((z13 hs hφ hw hiso hw0 f).1.coeFn_toLp.mono fun x hx=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hx)).trans
     ((z13 hs hφ hw hiso hw0 f).2.1.trans (z14 f))
lemma z27 {α : Type*}[MeasurableSpace α] {μ : Measure α} {s:Set α}(hs:MeasurableSet s) {φ : α → α}(hφ : Measurable φ) {w : α → ℂ}(hw:Measurable w) (hiso:∀ F : α → ENNReal,Measurable F → ∫⁻ x,s.indicator (fun x=>‖w x‖ₑ ^ 2*F (φ x)) x ∂μ = ∫⁻ x,F x ∂μ) (hw0:∀ x∈s,w x≠0) (f:Lp ℂ 2 μ) : ∀ᵐ x ∂μ,(z4D hs hφ hw hiso hw0 f : α → ℂ) x = s.indicator (fun x=>w x*(f : α → ℂ) (φ x)) x :=
 (z13 hs hφ hw hiso hw0 f).1.coeFn_toLp
lemma z0Z {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A:E ≃L[ℝ] E) (v:E) (F:E→ENNReal) : ∫⁻ y:E,F (A y+v) = ofReal (|LinearMap.det A.toLinearMap|⁻¹) * ∫⁻ z:E,F z:=by
 have J:LinearMap.det A.toLinearMap≠0:=A.toLinearEquiv.isUnit_det'.ne_zero
 have j:(fun y:E=>A y+v) '' Set.univ=Set.univ :=
  Set.ext fun z=>⟨fun _=>trivial,fun _=>⟨A.symm (z-v),trivial,by dsimp only;rw[A.apply_symm_apply,sub_add_cancel]⟩⟩
 have q:InjOn (fun y:E=>A y+v) Set.univ :=fun a _ b _ h=>A.injective (add_right_cancel h)
 have h:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) MeasurableSet.univ
  (fun y _=>((A.hasFDerivAt (x:=y)).add_const v).hasFDerivWithinAt) q F
 simp only[j,setLIntegral_univ] at h;change _ = ∫⁻ y:E,ofReal |LinearMap.det A.toLinearMap| * F (A y+v) at h;rw[h,lintegral_const_mul' _ _ ofReal_ne_top,←mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),inv_mul_cancel₀ (abs_ne_zero.mpr J),ENNReal.ofReal_one,one_mul]
lemma z5v {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A:E ≃L[ℝ] E) (v:E) (f:E→ℂ) : ∫ y:E,f (A y+v) = ((|LinearMap.det A.toLinearMap|⁻¹ : ℝ):ℂ) * ∫ z:E,f z:=by
 have J:LinearMap.det A.toLinearMap≠0:=A.toLinearEquiv.isUnit_det'.ne_zero
 have j:(fun y:E=>A y+v) '' Set.univ=Set.univ :=
  Set.ext fun z=>⟨fun _=>trivial,fun _=>⟨A.symm (z-v),trivial,by dsimp only;rw[A.apply_symm_apply,sub_add_cancel]⟩⟩
 have q:InjOn (fun y:E=>A y+v) Set.univ :=fun a _ b _ h=>A.injective (add_right_cancel h)
 have h:=integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) MeasurableSet.univ
  (fun y _=>((A.hasFDerivAt (x:=y)).add_const v).hasFDerivWithinAt) q f
 simp only[j,Measure.restrict_univ] at h;change ∫ z:E,f z = ∫ y:E, |LinearMap.det A.toLinearMap| • f (A y+v) at h;simp_rw[Complex.real_smul] at h;rw[h,integral_const_mul,←mul_assoc,←ofReal_mul,inv_mul_cancel₀ (abs_ne_zero.mpr J),ofReal_one,one_mul]
lemma z8 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A:E ≃L[ℝ] E) (v:E) : QuasiMeasurePreserving (fun y:E=>A y+v) volume volume:=by
 have q:Measurable (fun y:E=>A y+v):=(A.continuous.add continuous_const).measurable
 refine⟨q,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
 have h:=z0Z A v (s.indicator 1);rw[lintegral_indicator hs] at h;simp[hs0] at h;have j : ∫⁻ y:E,((fun y=>A y+v) ⁻¹' s).indicator 1 y=0:=h
 rw[lintegral_indicator (hs.preimage q)] at j;rw[Measure.map_apply q hs];simpa using j
def ftE (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]:L2E E ≃ₗᵢ[ℂ] L2E E :=
 Lp.fourierTransformₗᵢ E ℂ
lemma z3t {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (g:L2E E) (hg:Integrable (g:E→ℂ)) :
  ∀ᵐ ξ : E,(ftE E g:E→ℂ) ξ = ∫ y:E,eChar (-@inner ℝ E _ y ξ)*(g:E→ℂ) y:=by
 let Q:E→ℂ:=fun ξ => ∫ y:E,eChar (-@inner ℝ E _ y ξ)*(g:E→ℂ) y
 have j:Continuous Q :=continuous_of_dominated
   (fun ξ => (zk.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable.mul hg.aestronglyMeasurable)
   (fun _=>Eventually.of_forall fun y=>by rw[norm_mul,z0v,one_mul])
   hg.norm (Eventually.of_forall fun y => (zk.comp (continuous_const.inner continuous_id).neg).mul continuous_const)
 have m:∀ᵐ ξ : E,(ftE E g:E→ℂ) ξ - Q ξ = 0:=by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
   (((Lp.memLp (ftE E g)).locallyIntegrable (by norm_num)).sub j.locallyIntegrable)
   fun ψ hψs hψc => ?_
  let φ : SchwartzMap E ℂ :=
   (hψc.comp_left ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψs)
  have Y:Integrable (fun ξ : E => ψ ξ • (ftE E g:E→ℂ) ξ) :=(L2.integrable_inner (φ.toLp 2 volume) (ftE E g)).congr
    ((φ.coeFn_toLp 2 volume).mono fun ξ hξ => by
     simp only[RCLike.inner_apply,hξ,Complex.real_smul]
     change _*starRingEnd ℂ ((ψ ξ : ℝ):ℂ)=_;rw[Complex.conj_ofReal,mul_comm])
  have a:Integrable (fun ξ : E => ψ ξ • Q ξ) :=(hψs.continuous.smul j).integrable_of_hasCompactSupport hψc.smul_right
  have k : ∫ ξ : E, ψ ξ • (ftE E g:E→ℂ) ξ = @inner ℂ (L2E E) _ (φ.toLp 2 volume) (ftE E g):=by
   rw[L2.inner_def];exact integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun ξ hξ => by
    simp only[RCLike.inner_apply,hξ,Complex.real_smul]
    change _=_*starRingEnd ℂ ((ψ ξ : ℝ):ℂ);rw[Complex.conj_ofReal,mul_comm])
  have b:@inner ℂ (L2E E) _ (φ.toLp 2 volume) (ftE E g) = ∫ ξ : E, ψ ξ • Q ξ := by
   rw[← (ftE E).symm.inner_map_map,(ftE E).symm_apply_apply,L2.inner_def];have J:(ftE E).symm (φ.toLp 2 volume) = (FourierTransform.fourierInv φ).toLp 2 volume:=SchwartzMap.toLp_fourierInv_eq φ;rw[J]
   have e:Integrable (fun q:E×E => ((ψ q.2:ℝ):ℂ)*(eChar (-@inner ℝ E _ q.1 q.2)*(g:E→ℂ) q.1))
     (volume.prod volume) :=
    (hg.norm.mul_prod (hψs.continuous.integrable_of_hasCompactSupport hψc).norm).mono'
     ((continuous_ofReal.comp (hψs.continuous.comp continuous_snd)).aestronglyMeasurable.mul ((zk.comp (continuous_fst.inner continuous_snd).neg).aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst))
     (Eventually.of_forall fun q=>by
      simp only[norm_mul,z0v,one_mul,norm_real];rw[mul_comm])
   have d:=integral_integral_swap (f:=fun y ξ => ((ψ ξ : ℝ):ℂ)*(eChar (-@inner ℝ E _ y ξ)*(g:E→ℂ) y)) e
   refine (integral_congr_ae (((FourierTransform.fourierInv φ).coeFn_toLp 2 volume).mono fun y hy => ?_)).trans (d.trans
     (integral_congr_ae (Eventually.of_forall fun ξ => by
      simp only[Q,Complex.real_smul];exact integral_const_mul _ _)))
   simp only[RCLike.inner_apply,hy,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'];change (g:E→ℂ) y*starRingEnd ℂ (∫ ξ : E,_*((ψ ξ : ℝ):ℂ))=_;rw[←integral_conj,←integral_const_mul];refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
   dsimp only;rw[map_mul,Complex.conj_ofReal,z2n,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,real_inner_comm]
   have l:Complex.exp ((((2*Real.pi * @inner ℝ E _ y ξ : ℝ):ℂ))*(-Complex.I)) = Complex.exp (((2*Real.pi * -@inner ℝ E _ y ξ : ℝ):ℂ)*Complex.I):=by
    congr 1;push_cast;ring
   rw[l];ring
  simp_rw[smul_sub];rw[integral_sub Y a,k,b,sub_self]
 exact m.mono fun _ h=>sub_eq_zero.mp h
def z1v (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]:E ≃L[ℝ] E :=
 (LinearEquiv.neg ℝ (M:=E)).toContinuousLinearEquiv
lemma z35 {E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x:E):z1v E x = -x:=rfl
lemma z5f {E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x:E):(z1v E).symm x = -x:=rfl
lemma z4Z (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : |LinearMap.det (z1v E).toLinearMap| = 1:=by
 have q:(z1v E).toLinearMap=(-1:ℝ)•LinearMap.id (R:=ℝ) (M:=E):=by
  ext x;simp[z35]
 rw[q,LinearMap.det_smul,LinearMap.det_id,mul_one,abs_pow,abs_neg,abs_one,one_pow]
def z0b {c:ℝ}(hc:c≠0):ℝ ≃L[ℝ] ℝ :=(LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv
lemma zs {c:ℝ}(hc:c≠0) (x:ℝ):z0b hc x=c*x:=smul_eq_mul c x
lemma z4N {c:ℝ}(hc:c≠0) (x:ℝ):(z0b hc).symm x=c⁻¹ * x :=
 (z0b hc).injective<|by rw[(z0b hc).apply_symm_apply,zs,mul_inv_cancel_left₀ hc]
lemma z42 {c:ℝ}(hc:c≠0) : |LinearMap.det (z0b hc).toLinearMap| = |c| := by
 change |LinearMap.det (c•LinearMap.id (R:=ℝ) (M:=ℝ))| = |c|;simp
lemma z0F {α β γ δ : Type*}[MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ₁ : Measure α}{ν₁ : Measure β}{μ₂ : Measure γ}{ν₂ : Measure δ} [SFinite ν₁] [SFinite ν₂] {f : α → γ}{g : β → δ} (hf:QuasiMeasurePreserving f μ₁ μ₂) (hg:QuasiMeasurePreserving g ν₁ ν₂) : QuasiMeasurePreserving (fun p : α × β => (f p.1,g p.2)) (μ₁.prod ν₁) (μ₂.prod ν₂):=by
 have q:Measurable (fun p : α × β => (f p.1,g p.2)) :=(hf.measurable.comp measurable_fst).prodMk (hg.measurable.comp measurable_snd)
 refine⟨q,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
 rw[Measure.map_apply q hs,prod_apply (hs.preimage q)];rw[prod_apply hs,lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at hs0;refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hs.preimage q))).mpr ?_
 filter_upwards [hf.tendsto_ae.eventually hs0] with a ha;exact hg.preimage_null ha
lemma z50 {α β : Type*}[MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (S:Set α) : (μ.prod ν).restrict (S ×ˢ (Set.univ:Set β))=(μ.restrict S).prod ν := by
 rw[←Measure.prod_restrict,Measure.restrict_univ]
lemma z51 {α β : Type*}[MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (S:Set β) : (μ.prod ν).restrict ((Set.univ:Set α) ×ˢ S) = μ.prod (ν.restrict S):=by
 rw[←Measure.prod_restrict,Measure.restrict_univ]
def z4 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:E ≃L[ℝ] E):E ≃L[ℝ] E :=
 (LinearEquiv.ofBijective (LinearMap.adjoint A.symm.toLinearMap)<|by
  have hinj:Function.Injective (LinearMap.adjoint A.symm.toLinearMap):=fun x y h =>
   ext_inner_left ℝ fun z=>by
    have h1:=congrArg (@inner ℝ E _ (A z)) h;rw[LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right] at h1;simpa using h1
  exact⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
lemma z1T {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:E ≃L[ℝ] E) (z ξ : E) : @inner ℝ E _ (A.symm z) ξ = @inner ℝ E _ z (z4 A ξ) :=
 (LinearMap.adjoint_inner_right A.symm.toLinearMap z ξ).symm
def z06 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A:E ≃L[ℝ] E) (v:E):L2E E →ₗᵢ[ℂ] L2E E :=
 have hd:0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
 z4D MeasurableSet.univ (A.continuous.add continuous_const).measurable
  (measurable_const:Measurable fun _ : E=>((sqrt |LinearMap.det A.toLinearMap| : ℝ):ℂ))
  (fun F _=>by
   simp only[Set.indicator_univ,←ofReal_norm (((sqrt _ : ℝ):ℂ)),norm_real,Real.norm_of_nonneg (sqrt_nonneg _),←ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt hd.le];have hcv:(∫⁻ y:E,F (A y+v))=_:=z0Z A v F;rw[lintegral_const_mul' _ _ ofReal_ne_top];change _ * ∫⁻ y:E,F (A y+v)=_
   rw[hcv,←mul_assoc,← ENNReal.ofReal_mul hd.le,mul_inv_cancel₀ hd.ne',ENNReal.ofReal_one,one_mul])
  (fun _ _=>Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hd).ne')
lemma z1w {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A:E ≃L[ℝ] E) (v:E) (f:L2E E) : ∀ᵐ y:E,(z06 A v f:E→ℂ) y = ((sqrt |LinearMap.det A.toLinearMap| : ℝ):ℂ)*(f:E→ℂ) (A y+v):=by
 simpa[z06] using z27 (μ := (volume:Measure E)) MeasurableSet.univ
  (A.continuous.add continuous_const).measurable
  (measurable_const:Measurable fun _ : E=>((sqrt |LinearMap.det A.toLinearMap| : ℝ):ℂ))
  _ _ f
lemma z64 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
   (A:E ≃L[ℝ] E) (v:E) (f g:L2E E)
   (hg:∀ᵐ y:E,(g:E→ℂ) y=(f:E→ℂ) (A y+v)) :
   ∀ᵐ ξ : E,(ftE E g:E→ℂ) ξ = ((|LinearMap.det A.toLinearMap|⁻¹ : ℝ):ℂ)*eChar (@inner ℝ E _ v (z4 A ξ)) *
       (ftE E f:E→ℂ) (z4 A ξ):=by
 have B:0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero;have o:0 < sqrt |LinearMap.det A.toLinearMap| := sqrt_pos.mpr B;let q:ℂ:=(((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ):ℂ)
 have M:g=q•z06 A v f:=Lp.ext<|by
   filter_upwards [hg,Lp.coeFn_smul q (z06 A v f),z1w A v f] with y h1 h2 h3;dsimp only[q] at h2 ⊢;rw[h1,h2,Pi.smul_apply,smul_eq_mul,h3,←mul_assoc,← ofReal_mul,inv_mul_cancel₀ o.ne',ofReal_one,one_mul]
 have d:0 < |LinearMap.det (z4 A).toLinearMap| :=abs_pos.mpr (z4 A).toLinearEquiv.isUnit_det'.ne_zero
 let t:E→ℂ:=fun ξ =>
   ((sqrt |LinearMap.det (z4 A).toLinearMap| : ℝ):ℂ)*eChar (@inner ℝ E _ v (z4 A ξ))
 have k:Measurable t :=measurable_const.mul (zk.comp (continuous_const.inner (z4 A).continuous)).measurable
 have J:∀(F:E→ENNReal),Measurable F → (∫⁻ ξ : E,(Set.univ:Set E).indicator (fun ξ => ‖t ξ‖ₑ ^ 2*F (z4 A ξ)) ξ) = ∫⁻ ξ : E,F ξ :=
   fun F _=>by
     have H:∀ ξ : E,‖t ξ‖ₑ ^ 2=ofReal |LinearMap.det (z4 A).toLinearMap| := fun ξ => by
       rw[enorm_mul,mul_pow,←ofReal_norm (eChar _),z0v,ENNReal.ofReal_one,one_pow,mul_one,←ofReal_norm (((sqrt _ : ℝ):ℂ)),norm_real,Real.norm_of_nonneg (sqrt_nonneg _),← ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt d.le]
     have D:(∫⁻ ξ : E,(Set.univ:Set E).indicator (fun ξ => ‖t ξ‖ₑ ^ 2*F (z4 A ξ)) ξ) = ∫⁻ ξ : E,ofReal |LinearMap.det (z4 A).toLinearMap| * F (z4 A ξ) :=
       lintegral_congr fun ξ => by rw[indicator_of_mem (Set.mem_univ ξ),H ξ]
     have s:=z0Z (z4 A) 0 F;simp only[add_zero] at s;refine D.trans ?_
     rw[lintegral_const_mul' _ _ ofReal_ne_top,s,←mul_assoc,← ENNReal.ofReal_mul d.le,mul_inv_cancel₀ d.ne',ENNReal.ofReal_one,one_mul]
 have Y:∀ ξ ∈ (Set.univ:Set E),t ξ ≠ 0:=fun ξ _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr d).ne')
     (fun h:eChar (@inner ℝ E _ v (z4 A ξ))=0=>by
       have h1:=z0v (@inner ℝ E _ v (z4 A ξ));rw[h,norm_zero] at h1;norm_num at h1)
 let R:L2E E →L[ℂ] L2E E :=
   (z4D MeasurableSet.univ (z4 A).continuous.measurable k J Y).toContinuousLinearMap
 have Q : |LinearMap.det (z4 A).toLinearMap| = |LinearMap.det A.toLinearMap|⁻¹ := by
   have:LinearMap.det (z4 A).toLinearMap=LinearMap.det A.symm.toLinearMap:=by
     let b:=stdOrthonormalBasis ℝ E;rw[←LinearMap.det_toMatrix b.toBasis,←LinearMap.det_toMatrix b.toBasis A.symm.toLinearMap,← det_transpose]
     congr 1;ext i j
     simp only[LinearMap.toMatrix_apply,transpose_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,b.repr_apply_apply];change @inner ℝ E _ (b j) (LinearMap.adjoint A.symm.toLinearMap (b i))=_;rw[LinearMap.adjoint_inner_right,real_inner_comm]
   rw[this,abs_eq_abs.mpr (Or.inl rfl)]
   have n:LinearMap.det A.toLinearMap*LinearMap.det A.symm.toLinearMap=1:=by
     rw[←LinearMap.det_comp];convert LinearMap.det_id;ext x;exact A.apply_symm_apply x
   rw[eq_inv_of_mul_eq_one_right n,abs_inv]
 have N:∀ h:L2E E,ftE E (q•z06 A v h)=q•R (ftE E h):=fun h=>by
   refine DenseRange.induction_on
     (SchwartzMap.denseRange_toLpCLM (E:=E) (F:=ℂ) (μ := volume) (p:=2) (by norm_num)) h
     (isClosed_eq ((ftE E).continuous.comp ((z06 A v).toContinuousLinearMap.continuous.const_smul q)) ((R.continuous.comp (ftE E).continuous).const_smul q)) fun φ => Lp.ext ?_
   have c:∀ᵐ y:E,((q•z06 A v (φ.toLp 2 volume):L2E E):E→ℂ) y = φ (A y+v):=by
     filter_upwards [Lp.coeFn_smul q (z06 A v (φ.toLp 2 volume)),z1w A v (φ.toLp 2 volume),(z8 A v).tendsto_ae.eventually (φ.coeFn_toLp 2 volume)] with y h1 h2 h3;have K:((q•z06 A v (φ.toLp 2 volume):L2E E):E→ℂ) y=q*(z06 A v (φ.toLp 2 volume):E→ℂ) y:=h1;rw[K,h2,show (φ.toLp 2 volume:E→ℂ) (A y+v) = φ (A y+v) from h3,←mul_assoc];rw[←ofReal_mul,inv_mul_cancel₀ o.ne',ofReal_one,one_mul]
   have r:Integrable ((q•z06 A v (φ.toLp 2 volume):L2E E):E→ℂ) volume:=by
     have h1:Integrable (fun y:E => φ (A y+v)) volume:=by
       have e:=integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
         MeasurableSet.univ (fun y _=>((A.hasFDerivAt (x:=y)).add_const v).hasFDerivWithinAt)
         (fun a _ b _ hab=>A.injective (add_right_cancel hab)) (φ : E→ℂ)
       have w:(fun y:E=>A y+v) '' Set.univ=Set.univ :=
         Set.ext fun z=>⟨fun _=>trivial,fun _=>⟨A.symm (z-v),trivial,by dsimp only;rw[A.apply_symm_apply,sub_add_cancel]⟩⟩
       rw[w,integrableOn_univ,integrableOn_univ] at e;have O:=(e.mp φ.integrable).smul (|LinearMap.det A.toLinearMap|⁻¹)
       exact O.congr (Eventually.of_forall fun y=>by
         simp only[Pi.smul_apply];rw[smul_smul];change (|LinearMap.det A.toLinearMap|⁻¹ * |LinearMap.det A.toLinearMap|) • φ (A y+v)=_
         rw[inv_mul_cancel₀ B.ne',one_smul])
     exact h1.congr (EventuallyEq.symm c)
   have hftφ : ∀ᵐ ξ : E,(ftE E (φ.toLp 2 volume):E→ℂ) ξ = ∫ z:E,eChar (-@inner ℝ E _ z ξ) * φ z:=by
     rw[show ftE E (φ.toLp 2 volume)=(FourierTransform.fourier φ).toLp 2 volume from
       SchwartzMap.toLp_fourier_eq φ]
     filter_upwards [(FourierTransform.fourier φ).coeFn_toLp 2 volume] with ξ hξ;rw[hξ,SchwartzMap.fourier_coe,Real.fourier_eq'];refine integral_congr_ae (Eventually.of_forall fun z => ?_)
     simp only[z2n,smul_eq_mul];congr 2;push_cast;ring
   have m:∀ f':L2E E,∀ᵐ ξ : E,(R f':E→ℂ) ξ = ((sqrt |LinearMap.det (z4 A).toLinearMap| : ℝ):ℂ) *
         eChar (@inner ℝ E _ v (z4 A ξ))*(f':E→ℂ) (z4 A ξ):=fun f'=>by
     exact (z27 (μ := (volume:Measure E)) MeasurableSet.univ (z4 A).continuous.measurable k J Y f').mono fun ξ hξ =>
       hξ.trans (by rw[indicator_of_mem (Set.mem_univ ξ)])
   change ((ftE E (q•z06 A v (φ.toLp 2 volume)):L2E E):E→ℂ) =ᵐ[volume]
     ((q•R (ftE E (φ.toLp 2 volume)):L2E E):E→ℂ)
   filter_upwards [z3t (q•z06 A v (φ.toLp 2 volume)) r,Lp.coeFn_smul q (R (ftE E (φ.toLp 2 volume))),m (ftE E (φ.toLp 2 volume)),(z8 (z4 A) 0).tendsto_ae.eventually hftφ] with ξ h1 h2 h3 h4
   have C:(ftE E (φ.toLp 2 volume):E→ℂ) (z4 A ξ) =
       ∫ z:E,eChar (-@inner ℝ E _ z (z4 A ξ)) * φ z:=by simpa only[add_zero] using h4
   rw[h1,h2,Pi.smul_apply,smul_eq_mul,h3,C]
   have u : ∫ y:E,eChar (-@inner ℝ E _ y ξ) * ((q•z06 A v (φ.toLp 2 volume):L2E E):E→ℂ) y = ∫ y:E,(fun z:E=>eChar (-@inner ℝ E _ (A.symm (z-v)) ξ) * φ z) (A y+v) :=
     integral_congr_ae (c.mono fun y hy=>by dsimp only;rw[hy];simp)
   rw[u,z5v A v (fun z:E=>eChar (-@inner ℝ E _ (A.symm (z-v)) ξ) * φ z),Q,Real.sqrt_inv]
   have l : ∫ z:E,eChar (-@inner ℝ E _ (A.symm (z-v)) ξ) * φ z = eChar (@inner ℝ E _ v (z4 A ξ)) *
         ∫ z:E,eChar (-@inner ℝ E _ z (z4 A ξ)) * φ z:=by
     rw[←integral_const_mul];refine integral_congr_ae (Eventually.of_forall fun z => ?_)
     dsimp only;rw[←mul_assoc,←z75,map_sub,inner_sub_left,z1T,z1T]
     congr 2;ring
   rw[l]
   have hsq:((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ) *
       (sqrt |LinearMap.det A.toLinearMap|)⁻¹ = |LinearMap.det A.toLinearMap|⁻¹ := by
     rw[←mul_inv,Real.mul_self_sqrt B.le]
   set I := ∫ z:E,eChar (-@inner ℝ E _ z (z4 A ξ)) * φ z
   calc ((|LinearMap.det A.toLinearMap|⁻¹ : ℝ):ℂ)*(eChar (@inner ℝ E _ v (z4 A ξ))*I)
       = (((((sqrt |LinearMap.det A.toLinearMap|)⁻¹ * (sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ)):ℂ)) *
         eChar (@inner ℝ E _ v (z4 A ξ))*I:=by rw[hsq];ring
     _=_:=by dsimp only[q];push_cast;ring
 rw[M,N f]
 have G:∀ᵐ ξ : E,(R (ftE E f):E→ℂ) ξ = ((sqrt |LinearMap.det (z4 A).toLinearMap| : ℝ):ℂ) * eChar (@inner ℝ E _ v (z4 A ξ))*(ftE E f:E→ℂ) (z4 A ξ) :=(z27 (μ := (volume:Measure E)) MeasurableSet.univ (z4 A).continuous.measurable k J Y (ftE E f)).mono fun ξ hξ =>
     hξ.trans (by rw[indicator_of_mem (Set.mem_univ ξ)])
 filter_upwards [Lp.coeFn_smul q (R (ftE E f)),G] with ξ h1 h2;rw[h1,Pi.smul_apply,smul_eq_mul,h2,Q,Real.sqrt_inv]
 have hsq:((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ) *
     (sqrt |LinearMap.det A.toLinearMap|)⁻¹ = |LinearMap.det A.toLinearMap|⁻¹ := by
   rw[←mul_inv,Real.mul_self_sqrt B.le]
 calc (((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ):ℂ) *
       ((((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ):ℂ) * eChar (@inner ℝ E _ v (z4 A ξ))*(ftE E f:E→ℂ) (z4 A ξ))
     = (((((sqrt |LinearMap.det A.toLinearMap|)⁻¹ * (sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ)):ℂ)) *
       eChar (@inner ℝ E _ v (z4 A ξ))*(ftE E f:E→ℂ) (z4 A ξ):=by
         push_cast;ring
   _=_:=by rw[hsq]
lemma z76 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (f g:L2E E) (hg:∀ᵐ y:E,(g:E→ℂ) y=(ftE E f:E→ℂ) (-y)) :
  ftE E g=f:=by
 let q:L2E E →L[ℂ] L2E E :=
  (z06 (z1v E) 0).toContinuousLinearMap
 have j:g=q (ftE E f):=Lp.ext<|by
  filter_upwards [hg,z1w (z1v E) 0 (ftE E f)] with y h1 h2;have hd : |LinearMap.det (z1v E).toLinearMap| = 1:=z4Z E;rw[show (q (ftE E f):E→ℂ) y=(z06 (z1v E) 0 (ftE E f):E→ℂ) y from rfl,h1,h2,hd];simp[z35]
 rw[j]
 refine DenseRange.induction_on
  (SchwartzMap.denseRange_toLpCLM (E:=E) (F:=ℂ) (μ := volume) (p:=2) (by norm_num)) f
  (isClosed_eq ((ftE E).continuous.comp (q.continuous.comp (ftE E).continuous)) continuous_id) fun φ => ?_
 have Q:q (ftE E (φ.toLp 2 volume))=(ftE E).symm (φ.toLp 2 volume):=Lp.ext<|by
  have hd : |LinearMap.det (z1v E).toLinearMap| = 1:=z4Z E
  rw[show ftE E (φ.toLp 2 volume)=(FourierTransform.fourier φ).toLp 2 volume from
    SchwartzMap.toLp_fourier_eq φ,
   show (ftE E).symm (φ.toLp 2 volume)=(FourierTransform.fourierInv φ).toLp 2 volume from
    SchwartzMap.toLp_fourierInv_eq φ]
  filter_upwards [z1w (z1v E) 0 ((FourierTransform.fourier φ).toLp 2 volume),(z8 (z1v E) 0).tendsto_ae.eventually ((FourierTransform.fourier φ).coeFn_toLp 2 volume),(FourierTransform.fourierInv φ).coeFn_toLp 2 volume] with y h1 h2 h3
  have J:((FourierTransform.fourier φ).toLp 2 volume:E→ℂ) (z1v E y+0) =
    (FourierTransform.fourier φ) (-y):=by simpa only[z35,add_zero] using h2
  change (z06 (z1v E) 0 ((FourierTransform.fourier φ).toLp 2 volume):E→ℂ) y=_;rw[h1,hd,J,h3];simp only[Real.sqrt_one,ofReal_one,one_mul];simp[SchwartzMap.fourier_coe,SchwartzMap.fourierInv_coe,Real.fourier_eq',Real.fourierInv_eq']
 change ftE E (q (ftE E (φ.toLp 2 volume))) = φ.toLp 2 volume;rw[Q,(ftE E).apply_symm_apply]
lemma z77 {X E:Type*}[NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f0:X×E→ℂ}(g:StronglyMeasurable f0) (c:(∫⁻ p:X×E,‖f0 p‖ₑ ^ 2) < ⊤) (k:∀ᵐ x:X,MemLp (fun y:E=>f0 (x,y)) 2 volume) (N:ℕ) : ∃ gN:L2E (X×E),(∀ᵐ x:X,∃ h:MemLp ((Metric.closedBall (0:E) N).indicator fun y=>f0 (x,y)) 2 volume,(fun ξ : E=>(gN:X×E→ℂ) (x, ξ)) =ᵐ[volume] (ftE E (h.toLp _):E→ℂ)) ∧ ofReal (‖gN‖ ^ 2) = ∫⁻ p:X×E,(Set.univ ×ˢ Metric.closedBall (0:E) N).indicator (fun q=>‖f0 q‖ₑ ^ 2) p:=by
 let B:Set E:=Metric.closedBall 0 N;have Q:MeasurableSet B:=Metric.isClosed_closedBall.measurableSet;let j:X×E→ℂ:=fun p => ∫ y in B,eChar (-@inner ℝ E _ y p.2)*f0 (p.1,y)
 have e:StronglyMeasurable j :=((zk.comp (continuous_snd.inner (continuous_snd.comp continuous_fst)).neg).stronglyMeasurable.mul (g.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).integral_prod_right'
 have f:∀ᵐ x:X,∃ h:MemLp (B.indicator fun y=>f0 (x,y)) 2 volume,(fun ξ : E=>j (x, ξ)) =ᵐ[volume] (ftE E (h.toLp _):E→ℂ) ∧ ∫⁻ ξ : E,‖j (x, ξ)‖ₑ ^ 2 = ∫⁻ y:E,B.indicator (fun y=>‖f0 (x,y)‖ₑ ^ 2) y:=by
   filter_upwards [k] with x hm;have a:=MemLp.indicator Q hm
   have d:Integrable (a.toLp _ : E→ℂ) :=((integrable_indicator_iff Q).mpr
       (by have:IsFiniteMeasure (volume.restrict B):=⟨by
             rw[Measure.restrict_apply_univ];exact (isCompact_closedBall 0 N).measure_lt_top⟩
           exact (hm.restrict B).integrable (by norm_num))).congr
       a.coeFn_toLp.symm
   have Y:(fun ξ : E=>j (x, ξ)) =ᵐ[volume] (ftE E (a.toLp _):E→ℂ) :=
     (z3t _ d).mono fun ξ hξ => by
       rw[hξ];dsimp only[j];rw[←integral_indicator Q]
       exact integral_congr_ae (a.coeFn_toLp.mono fun y hy=>by
         dsimp only;rw[hy];by_cases h:y∈B<;>simp[h])
   refine⟨a,Y, ?_⟩
   rw[lintegral_congr_ae (Y.mono fun ξ hξ => congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hξ),← z14 (ftE E _),(ftE E).norm_map,z14]
   exact lintegral_congr_ae (a.coeFn_toLp.mono fun y hy=>by
     dsimp only;rw[hy];by_cases h:y∈B<;>simp[h])
 have b : ∫⁻ p:X×E,‖j p‖ₑ ^ 2 = ∫⁻ p:X×E,(Set.univ ×ˢ B).indicator (fun q=>‖f0 q‖ₑ ^ 2) p:=by
   change ∫⁻ p,_ ∂(volume.prod volume) = ∫⁻ p,_ ∂(volume.prod volume);rw[lintegral_prod _ (e.measurable.enorm.pow_const 2).aemeasurable,lintegral_prod _ ((g.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod Q)).aemeasurable];refine lintegral_congr_ae (f.mono fun x ⟨_,_,hn⟩=>hn.trans (lintegral_congr fun y => ?_))
   by_cases h:y∈B<;>simp[h]
 have J:=z3h e.aestronglyMeasurable
   (b.trans_lt (lt_of_le_of_lt (lintegral_mono fun p=>Set.indicator_le_self _ _ p) c))
 refine⟨J.toLp j, ?_, ?_⟩
 · filter_upwards [f,ae_ae_of_ae_prod J.coeFn_toLp] with x ⟨a,Y,_⟩ he
   exact⟨a,EventuallyEq.trans he Y⟩
 · rw[z14,lintegral_congr_ae (J.coeFn_toLp.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp),b]
lemma z0w (X E:Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
   [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f:L2E (X×E)) :
   ∃ g:L2E (X×E),‖g‖=‖f‖ ∧ ∀ᵐ x:X,∃ h:MemLp (fun y:E=>(f:X×E→ℂ) (x,y)) 2 volume,(fun ξ : E=>(g:X×E→ℂ) (x, ξ)) =ᵐ[volume] (ftE E (h.toLp _):E→ℂ):=by
 obtain⟨f0,Q,o⟩:=Lp.aestronglyMeasurable f;let B:ℕ→Set E:=fun N=>Metric.closedBall 0 N
 have l:∀ N,MeasurableSet (B N):=fun _=>Metric.isClosed_closedBall.measurableSet
 have j:(volume:Measure (X×E))=volume.prod volume:=rfl
 have c:(∫⁻ p:X×E,‖f0 p‖ₑ ^ 2) < ⊤ := by
   rw[lintegral_congr_ae (o.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp.symm),←z14]
   exact ENNReal.ofReal_lt_top
 have u:∀ᵐ x:X,MemLp (fun y:E=>f0 (x,y)) 2 volume ∧ ∀ᵐ y:E,(f:X×E→ℂ) (x,y)=f0 (x,y):=by
   have hfin:(∫⁻ x:X, ∫⁻ y:E,‖f0 (x,y)‖ₑ ^ 2) < ⊤ := by
     rwa [←lintegral_prod _ (Q.measurable.enorm.pow_const 2).aemeasurable,←j]
   filter_upwards [ae_lt_top' (Q.measurable.enorm.pow_const 2).aemeasurable.lintegral_prod_right' hfin.ne,ae_ae_of_ae_prod o] with x hx he;exact⟨z3h (Q.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx,he⟩
 choose gN hslice hnorm using fun N=>z77 Q c (u.mono fun _ h=>h.1) N
 let tail:ℕ→ENNReal:=fun N =>
   ∫⁻ p:X×E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) p
 have Y:(∫⁻ p:X×E,‖f0 p‖ₑ ^ 2) < ⊤ := by
   rw[lintegral_congr_ae (o.mono fun p hp=>by rw[←hp]),←z14];exact ENNReal.ofReal_lt_top
 have J:∀ N,tail N ≠ ⊤ := fun N => ne_of_lt<|lt_of_le_of_lt (lintegral_mono fun p=>Set.indicator_le_self _ _ p) Y
 let d:ℕ→ℝ:=fun N=>(tail N).toReal
 have L:Tendsto d atTop (nhds 0):=by
   have Z:Tendsto tail atTop (nhds 0):=by
     have T:=tendsto_lintegral_of_dominated_convergence (μ := (volume:Measure (X×E)))
       (F:=fun N p=>(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) p)
       (f:=fun _=>0) (fun q=>‖f0 q‖ₑ ^ 2)
       (fun N=>((Q.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod (l N).compl)))
       (fun N=>Eventually.of_forall fun p=>Set.indicator_le_self _ _ p)
       Y.ne (Eventually.of_forall fun p=>tendsto_const_nhds.congr'<|by
         filter_upwards [Filter.eventually_gt_atTop ⌈‖p.2‖⌉₊] with N hN
         have hm:p.2∈B N:=by
           simp[B,dist_zero_right];exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hN.le)
         exact (indicator_of_notMem (fun h:p∈Set.univ ×ˢ (B N)ᶜ => h.2 hm) _).symm)
     simpa[tail] using T
   exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp Z
 have a:∀{N M:ℕ},N≤M → ‖gN M-gN N‖ ^ 2≤d N:=fun {N M} hNM=>by
   have K:B N⊆B M:=Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hNM);obtain⟨d0,hd0,hde⟩:=Lp.aestronglyMeasurable (gN M-gN N);refine (ENNReal.ofReal_le_iff_le_toReal (J N)).mp ?_
   rw[z14,lintegral_congr_ae (hde.mono fun p hp => congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp),j,lintegral_prod _ (hd0.measurable.enorm.pow_const 2).aemeasurable]
   change _ ≤ ∫⁻ p:X×E,_ ∂(volume.prod volume);rw[lintegral_prod _ ((Q.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod (l N).compl)).aemeasurable];refine lintegral_mono_ae ?_
   filter_upwards [hslice N,hslice M,ae_ae_of_ae_prod hde,ae_ae_of_ae_prod (Lp.coeFn_sub (gN M) (gN N))]
     with x ⟨hN',b⟩ ⟨hM',eM⟩ hd' hs'
   have heq:(fun ξ : E=>d0 (x, ξ)) =ᵐ[volume] (ftE E (hM'.toLp _-hN'.toLp _):E→ℂ):=by
     rw[map_sub]
     filter_upwards [hd',hs',eM,b,Lp.coeFn_sub (ftE E (hM'.toLp _)) (ftE E (hN'.toLp _))]
       with ξ a1 a2 a3 a4 a5
     rw[←a1,a2,Pi.sub_apply,a3,a4,a5,Pi.sub_apply]
   rw[lintegral_congr_ae (heq.mono fun ξ hξ => congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hξ),← z14 (ftE E _),(ftE E).norm_map,z14]
   refine lintegral_mono_ae ?_
   filter_upwards [Lp.coeFn_sub (hM'.toLp _) (hN'.toLp _),hM'.coeFn_toLp,hN'.coeFn_toLp]
     with y a1 a2 a3
   rw[a1,Pi.sub_apply,a2,a3]
   by_cases hy:y∈B N
   · rw[indicator_of_mem (show y∈Metric.closedBall 0 M from K hy),
       indicator_of_mem (show y∈Metric.closedBall 0 N from hy),sub_self];simp
   · by_cases hyM:y∈B M
     · rw[indicator_of_mem (show y∈Metric.closedBall 0 M from hyM),
         indicator_of_notMem (show y∉Metric.closedBall 0 N from hy),sub_zero,
         indicator_of_mem (show (x,y)∈Set.univ ×ˢ (B N)ᶜ from ⟨trivial,hy⟩)]
     · rw[indicator_of_notMem (show y∉Metric.closedBall 0 M from hyM),
         indicator_of_notMem (show y∉Metric.closedBall 0 N from hy),sub_self];simp
 have H:CauchySeq gN:=Metric.cauchySeq_iff.mpr fun ε hε => by
   obtain⟨N0,S⟩:=Metric.tendsto_atTop.mp L (ε ^ 2/4) (div_pos (sq_pos_of_pos hε) (by norm_num))
   refine⟨N0,fun m hm n hn => ?_⟩
   have q1:d N0 < ε ^ 2/4:=by
     have h1:=S N0 le_rfl
     rwa [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at h1
   have q2:‖gN m-gN N0‖ < ε / 2:=by
     nlinarith [a hm,norm_nonneg (gN m-gN N0)]
   have q3:‖gN n-gN N0‖ < ε / 2:=by
     nlinarith [a hn,norm_nonneg (gN n-gN N0)]
   rw[dist_eq_norm,show gN m-gN n=(gN m-gN N0)-(gN n-gN N0) by abel]
   linarith [norm_sub_le (gN m-gN N0) (gN n-gN N0)]
 obtain⟨g,hg⟩:=cauchySeq_tendsto_of_complete H
 have V:∀ N,‖g-gN N‖ ^ 2≤d N:=fun N => le_of_tendsto (((hg.sub_const _).norm).pow 2)
     ((Filter.eventually_ge_atTop N).mono fun M hM=>a hM)
 have v:‖g‖=‖f‖ := by
   have G:Tendsto (fun N=>ofReal (‖gN N‖ ^ 2)) atTop
       (nhds (ofReal (‖f‖ ^ 2))):=by
     simp_rw[hnorm]
     rw[z14,lintegral_congr_ae (o.mono fun p hp=>by rw[hp])]
     exact lintegral_tendsto_of_tendsto_of_monotone
       (fun N=>((Q.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod (l N))).aemeasurable)
       (Eventually.of_forall fun p N M hNM=>Set.indicator_le_indicator_of_subset (Set.prod_mono_right (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hNM))) (fun _=>bot_le) p)
       (Eventually.of_forall fun p=>tendsto_const_nhds.congr'<|by
         filter_upwards [Filter.eventually_gt_atTop ⌈‖p.2‖⌉₊] with N hN
         have hm:p∈Set.univ ×ˢ B N :=
           ⟨trivial,by simp[B,dist_zero_right];exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hN.le)⟩
         exact (indicator_of_mem hm (fun q:X×E=>‖f0 q‖ₑ ^ 2)).symm)
   have h2:Tendsto (fun N=>‖gN N‖ ^ 2) atTop (nhds (‖f‖ ^ 2)):=by
     simpa[Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _)] using (ENNReal.tendsto_toReal ofReal_ne_top).comp G
   have q0:=tendsto_nhds_unique (hg.norm.pow 2) h2;nlinarith [norm_nonneg g,norm_nonneg f]
 refine⟨g,v, ?_⟩
 obtain⟨g0,t,A⟩:=Lp.aestronglyMeasurable g
 have D:∀ᵐ x:X,MemLp (fun ξ : E=>g0 (x, ξ)) 2 volume ∧ ∀ᵐ ξ : E,(g:X×E→ℂ) (x, ξ)=g0 (x, ξ):=by
   have hfin:(∫⁻ x:X, ∫⁻ ξ : E,‖g0 (x, ξ)‖ₑ ^ 2) < ⊤ := by
     rw[←lintegral_prod _ (t.measurable.enorm.pow_const 2).aemeasurable,←j,lintegral_congr_ae (A.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp.symm),←z14]
     exact ENNReal.ofReal_lt_top
   filter_upwards [ae_lt_top' (t.measurable.enorm.pow_const 2).aemeasurable.lintegral_prod_right' hfin.ne,ae_ae_of_ae_prod A] with x hx he;exact⟨z3h (t.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx,he⟩
 classical
 let r:X→ENNReal:=fun x=>ofReal
   (if h:MemLp (fun ξ : E=>g0 (x, ξ)) 2 volume∧MemLp (fun y:E=>f0 (x,y)) 2 volume then ‖h.1.toLp _-ftE E (h.2.toLp _)‖ ^ 2 else 0)
 have C:∀ N:ℕ,∃ b:X→ENNReal,AEMeasurable b volume∧(∀ᵐ x:X,r x≤b x) ∧
     ∫⁻ x:X,b x≤ofReal (4*d N):=fun N=>by
   obtain⟨d0,hd0,hde⟩:=Lp.aestronglyMeasurable (g-gN N)
   let b:X→ENNReal:=fun x =>
     (2 * ∫⁻ ξ : E,‖d0 (x, ξ)‖ₑ ^ 2) +
     (2 * ∫⁻ y:E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) (x,y))
   have k:Measurable (fun x:X => ∫⁻ ξ : E,‖d0 (x, ξ)‖ₑ ^ 2) :=(hd0.measurable.enorm.pow_const 2).lintegral_prod_right'
   have s:Measurable (fun x:X => ∫⁻ y:E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) (x,y)) :=((Q.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod (l N).compl)).lintegral_prod_right'
   have W:Measurable b:=(k.const_mul 2).add (s.const_mul 2);refine⟨b,W.aemeasurable, ?_, ?_⟩
   · filter_upwards [D,u,hslice N,ae_ae_of_ae_prod hde,ae_ae_of_ae_prod (Lp.coeFn_sub g (gN N))]
       with x hgx hfx hNx hd' hs'
     rcases hgx with⟨hgu,hge'⟩;rcases hfx with⟨hfu,_⟩;rcases hNx with⟨hN',eN'⟩;dsimp only[r,b];rw[dif_pos (And.intro hgu hfu)]
     have h1:ofReal (‖hgu.toLp _-ftE E (hN'.toLp _)‖ ^ 2) = ∫⁻ ξ : E,‖d0 (x, ξ)‖ₑ ^ 2:=by
       rw[z14];refine lintegral_congr_ae ?_
       filter_upwards [Lp.coeFn_sub (hgu.toLp _) (ftE E (hN'.toLp _)),hgu.coeFn_toLp,eN',hge',hs',hd'] with ξ a1 a2 a3 a4 a5 a6;rw[a1,Pi.sub_apply,a2,←a4,←a3,←Pi.sub_apply,←a5,a6]
     have h2:ofReal (‖ftE E (hN'.toLp _)-ftE E (hfu.toLp _)‖ ^ 2) = ∫⁻ y:E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) (x,y):=by
       rw[←map_sub,(ftE E).norm_map,z14];refine lintegral_congr_ae ?_
       filter_upwards [Lp.coeFn_sub (hN'.toLp _) (hfu.toLp _),hN'.coeFn_toLp,hfu.coeFn_toLp]
         with y a1 a2 a3
       rw[a1,Pi.sub_apply,a2,a3];by_cases hy:y∈B N<;>simp[B,hy]
     have P:‖hgu.toLp _-ftE E (hfu.toLp _)‖ ^ 2 ≤ 2*‖hgu.toLp _-ftE E (hN'.toLp _)‖ ^ 2 +
         2*‖ftE E (hN'.toLp _)-ftE E (hfu.toLp _)‖ ^ 2:=by
       have ht:‖hgu.toLp _-ftE E (hfu.toLp _)‖ ≤
           ‖hgu.toLp _-ftE E (hN'.toLp _)‖ + ‖ftE E (hN'.toLp _)-ftE E (hfu.toLp _)‖ := by
         rw[show hgu.toLp _-ftE E (hfu.toLp _) =
           (hgu.toLp _-ftE E (hN'.toLp _))+(ftE E (hN'.toLp _)-ftE E (hfu.toLp _)) by abel]
         exact norm_add_le _ _
       nlinarith [sq_nonneg (‖hgu.toLp _-ftE E (hN'.toLp _)‖ - ‖ftE E (hN'.toLp _)-ftE E (hfu.toLp _)‖),norm_nonneg (hgu.toLp _-ftE E (hfu.toLp _))]
     refine (ofReal_le_ofReal P).trans_eq ?_
     rw[ENNReal.ofReal_add (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _)),
       ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),h1,h2];norm_num
   · have w:(∫⁻ x:X,b x) = 2*(∫⁻ x:X, ∫⁻ ξ : E,‖d0 (x, ξ)‖ₑ ^ 2) + 2*(∫⁻ x:X, ∫⁻ y:E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) (x,y)) :=
       (by dsimp only[b];rw[lintegral_add_left (k.const_mul 2),lintegral_const_mul 2 k,lintegral_const_mul 2 s])
     rw[w,← lintegral_prod _ (hd0.measurable.enorm.pow_const 2).aemeasurable,← lintegral_prod _ ((Q.measurable.enorm.pow_const 2).indicator (MeasurableSet.univ.prod (l N).compl)).aemeasurable,← j,lintegral_congr_ae (hde.mono fun p hp => congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) (Eq.symm hp)),← z14 (g-gN N),
       show ∫⁻ p:X×E,(Set.univ ×ˢ (B N)ᶜ).indicator (fun q=>‖f0 q‖ₑ ^ 2) p =
         ofReal (d N) from (ENNReal.ofReal_toReal (J N)).symm]
     calc _≤2*ofReal (d N)+2*ofReal (d N):=by
           exact add_le_add (mul_le_mul_right (ofReal_le_ofReal (V N)) _) le_rfl
       _=ofReal (4*d N):=by
           have:0≤d N:=ENNReal.toReal_nonneg
           rw[show 4*d N=2*d N+2*d N by ring,
             ENNReal.ofReal_add (mul_nonneg (by norm_num) this) (mul_nonneg (by norm_num) this),
             ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
 choose b heNm heNle heNint using C
 have R:∀ᵐ x:X,r x=0:=by
   have O : ∫⁻ x:X, ⨅ N,b N x=0:=le_antisymm
     (ge_of_tendsto (by simpa using ENNReal.tendsto_ofReal (L.const_mul 4))
       (Eventually.of_forall fun N => (lintegral_mono fun x=>iInf_le (fun M=>b M x) N).trans (heNint N))) bot_le
   filter_upwards [ae_all_iff.mpr heNle,(lintegral_eq_zero_iff' (AEMeasurable.iInf heNm)).mp O] with x h1 h2;exact nonpos_iff_eq_zero.mp ((le_iInf h1).trans h2.le)
 filter_upwards [D,u,R] with x hgx hfx O;rcases hgx with⟨hgu,hge'⟩;rcases hfx with⟨hfu,hfe'⟩;simp only[r,dif_pos (And.intro hgu hfu),ENNReal.ofReal_eq_zero] at O;have heq:hgu.toLp _=ftE E (hfu.toLp _):=sub_eq_zero.mp <| norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm O (sq_nonneg _)));have e:=hfu.ae_eq (EventuallyEq.symm hfe');have U:e.toLp _=hfu.toLp _ :=Lp.ext (e.coeFn_toLp.trans (EventuallyEq.trans hfe' hfu.coeFn_toLp.symm))
 exact⟨e,EventuallyEq.trans hge'
   (by rw[U,←heq];exact hgu.coeFn_toLp.symm)⟩
lemma z3i {X E:Type*}[NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g:L2E (X×E)} (h:∀ᵐ x:X,∀ᵐ y:E,(f:X×E→ℂ) (x,y)=(g:X×E→ℂ) (x,y)):f=g:=by
 obtain⟨f0,J,q⟩:=Lp.aestronglyMeasurable f;obtain⟨g0,Q,j⟩:=Lp.aestronglyMeasurable g
 have Y:∀ᵐ p:X×E,f0 p=g0 p:=by
  refine (Measure.ae_prod_iff_ae_ae (isClosed_diagonal.measurableSet.preimage (J.measurable.prodMk Q.measurable))).mpr ?_
  filter_upwards [h,ae_ae_of_ae_prod q,ae_ae_of_ae_prod j]
   with x hx hf' hg'
  filter_upwards [hx,hf',hg'] with y a1 a2 a3
  show f0 (x,y)=g0 (x,y);rw[←a2,a1,a3]
 exact Lp.ext (q.trans (EventuallyEq.trans Y j.symm))
def pft (X E:Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
   [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
   L2E (X×E) ≃ₗᵢ[ℂ] L2E (X×E) :=
 let T:L2E (X×E) → L2E (X×E):=fun f=>(z0w X E f).choose
 let hmp:MeasurePreserving (fun p:X×E=>(p.1, -p.2)) volume volume :=
   (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
 let R:L2E (X×E) → L2E (X×E):=Lp.compMeasurePreserving (fun p:X×E=>(p.1, -p.2)) hmp
 have hinv:∀ f,T (R (T f))=f:=fun f=>z3i<|by
   filter_upwards [(z0w X E (R (T f))).choose_spec.2,(z0w X E f).choose_spec.2,ae_ae_of_ae_prod (zO (T f) hmp)]
     with x ⟨hr,er⟩ ⟨hf,ef⟩ hre
   have heq:ftE E (hr.toLp _)=hf.toLp _:=z76 _ _<|by
     filter_upwards [hr.coeFn_toLp,hre,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae.eventually ef]
       with y a1 a2 a3
     rw[a1,a2];exact a3
   rw[heq] at er;exact er.trans hf.coeFn_toLp
 { toFun:=T
   invFun:=fun f=>R (T f)
   left_inv:=fun f=>by
     have hcomm:∀ h,R (T h)=T (R h):=fun h=>z3i<|by
       filter_upwards [(z0w X E (R h)).choose_spec.2,(z0w X E h).choose_spec.2,ae_ae_of_ae_prod (zO h hmp),ae_ae_of_ae_prod (zO (T h) hmp)]
         with x ⟨hr,er⟩ ⟨hf,ef⟩ hrf hrg
       have haff:=z64 (z1v E) 0 (hf.toLp _) (hr.toLp _)<|by
         filter_upwards [hr.coeFn_toLp,hrf,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae.eventually hf.coeFn_toLp] with y a1 a2 a3;rw[a1,a2];simpa[z35] using a3.symm
       have hd : |LinearMap.det (z1v E).toLinearMap| = 1:=z4Z E
       have hcd:∀ ξ : E,z4 (z1v E) ξ = -ξ := fun ξ =>
         ext_inner_left ℝ fun z=>by
           simpa[z5f] using (z1T (z1v E) z ξ).symm
       filter_upwards [hrg,er,haff,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae.eventually ef]
         with ξ a1 a2 a3 a4
       dsimp only[R,Function.comp_apply] at a1 a4 ⊢;rw[a1,a2,a3,hd,hcd,a4];simp[z12]
     dsimp only;rw[hcomm (T f)];exact hinv f
   right_inv:=hinv
   map_add':=fun f g=>z3i<|by
     filter_upwards [(z0w X E (f+g)).choose_spec.2,(z0w X E f).choose_spec.2,(z0w X E g).choose_spec.2,ae_ae_of_ae_prod (Lp.coeFn_add (T f) (T g)),ae_ae_of_ae_prod (Lp.coeFn_add f g)]
       with x ⟨hfg,efg⟩ ⟨hf,ef⟩ ⟨hg,eg⟩ ha hb
     have hlp:hfg.toLp _=hf.toLp _+hg.toLp _:=Lp.ext<|by
       filter_upwards [hfg.coeFn_toLp,Lp.coeFn_add (hf.toLp _) (hg.toLp _),hf.coeFn_toLp,hg.coeFn_toLp,hb] with y a1 a2 a3 a4 a5;rw[a1,a2,Pi.add_apply,a3,a4,a5,Pi.add_apply]
     rw[hlp,map_add] at efg
     filter_upwards [efg,ef,eg,ha,Lp.coeFn_add (ftE E (hf.toLp _)) (ftE E (hg.toLp _))]
       with ξ a1 a2 a3 a4 a5
     rw[a1,a5,Pi.add_apply,←a2,←a3,a4,Pi.add_apply]
   map_smul':=fun c f=>z3i<|by
     filter_upwards [(z0w X E (c•f)).choose_spec.2,(z0w X E f).choose_spec.2,ae_ae_of_ae_prod (Lp.coeFn_smul c (T f)),ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with x ⟨hcf,ecf⟩ ⟨hf,ef⟩ ha hb
     have hlp:hcf.toLp _=c•hf.toLp _:=Lp.ext<|by
       filter_upwards [hcf.coeFn_toLp,Lp.coeFn_smul c (hf.toLp _),hf.coeFn_toLp,hb]
         with y a1 a2 a3 a4;dsimp at a2 a4;rw[a1,a2,a3,a4]
     rw[hlp,map_smul] at ecf
     filter_upwards [ecf,ef,ha,Lp.coeFn_smul c (ftE E (hf.toLp _))]
       with ξ a1 a2 a3 a4;dsimp at a3 a4 ⊢;rw[a1,a4,←a2,a3]
   norm_map':=fun f=>(z0w X E f).choose_spec.1 }
lemma z2E {X E:Type*}[NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g:L2E (X×E)}{S:Set X}(Q:MeasurableSet S) (_hS0:volume Sᶜ = 0) {α : X→ℂ}(hα : Measurable α) {τ : X→X}(hτ : QuasiMeasurePreserving τ (volume.restrict S) volume) (A:E ≃L[ℝ] E) {v:X→E}(hv:Measurable v) (hg:∀ᵐ p:X×E,p.1∈S→(g:X×E→ℂ) p = α p.1*(f:X×E→ℂ) (τ p.1,A p.2+v p.1)) : ∀ᵐ p:X×E,p.1∈S→(pft X E g:X×E→ℂ) p = α p.1*((|LinearMap.det A.toLinearMap|⁻¹ : ℝ):ℂ) * eChar (@inner ℝ E _ (v p.1) (z4 A p.2)) * (pft X E f:X×E→ℂ) (τ p.1,z4 A p.2):=by
 obtain⟨Y,o,n⟩:=Lp.aestronglyMeasurable (pft X E g);obtain⟨b,l,k⟩:=Lp.aestronglyMeasurable (pft X E f);let Φ : X×E→X×E:=fun p=>(τ p.1,z4 A p.2)
 have hΦm:Measurable Φ := (hτ.measurable.comp measurable_fst).prodMk
   ((z4 A).continuous.measurable.comp measurable_snd)
 let q:X×E→ℂ:=fun p => α p.1*((|LinearMap.det A.toLinearMap|⁻¹ : ℝ):ℂ) *
   eChar (@inner ℝ E _ (v p.1) (z4 A p.2))*b (Φ p)
 have w:Measurable q :=(((hα.comp measurable_fst).mul measurable_const).mul (zk.measurable.comp<|Measurable.inner (hv.comp measurable_fst) ((z4 A).continuous.measurable.comp measurable_snd))).mul (l.measurable.comp hΦm)
 have u:MeasurableSet {p:X×E | p.1∈S→Y p=q p}:=by
   have:{p:X×E | p.1∈S→Y p=q p} = (Prod.fst ⁻¹' Sᶜ) ∪ (fun p=>(Y p,q p)) ⁻¹' Set.diagonal ℂ:=by
     ext p;by_cases h:p.1∈S<;>simp[h]
   rw[this];exact (Q.compl.preimage measurable_fst).union
     (isClosed_diagonal.measurableSet.preimage (o.measurable.prodMk w))
 have r:∀ᵐ p:X×E,p.1∈S→Y p=q p:=by
   refine (Measure.ae_prod_iff_ae_ae u).mpr ?_
   filter_upwards [(z0w X E g).choose_spec.2,(ae_restrict_iff' Q).mp (hτ.tendsto_ae.eventually (z0w X E f).choose_spec.2),ae_ae_of_ae_prod hg,ae_ae_of_ae_prod n,(ae_restrict_iff' Q).mp (hτ.tendsto_ae.eventually (ae_ae_of_ae_prod k))]
     with x ⟨hgm,eg⟩ hfx hgx pgx pfx
   by_cases hx:x∈S
   · obtain⟨J,ef⟩:=hfx hx
     have j:MemLp (fun y:E=>(f:X×E→ℂ) (τ x,A y+v x)) 2:=by
       have:=(z06 A (v x) (J.toLp _)|>Lp.memLp);have G:0 < sqrt |LinearMap.det A.toLinearMap| :=sqrt_pos.mpr (abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero);refine (this.const_smul (((sqrt |LinearMap.det A.toLinearMap|)⁻¹ : ℝ):ℂ)).ae_eq ?_
       filter_upwards [z1w A (v x) (J.toLp _),(z8 A (v x)).tendsto_ae.eventually J.coeFn_toLp] with y a1 a2;dsimp at a2 ⊢;rw[a1,a2,←mul_assoc,← ofReal_mul,inv_mul_cancel₀ G.ne',ofReal_one,one_mul]
     have C:hgm.toLp _ = α x•j.toLp _:=Lp.ext<|by
       filter_upwards [hgm.coeFn_toLp,Lp.coeFn_smul (α x) (j.toLp _),j.coeFn_toLp,hgx]
         with y a1 a2 a3 a4
       dsimp at a2;rw[a1,a2,a3];exact a4 hx
     rw[C,map_smul] at eg
     have d:=z64 A (v x) (J.toLp _) (j.toLp _)<|by
       filter_upwards [j.coeFn_toLp,(z8 A (v x)).tendsto_ae.eventually J.coeFn_toLp] with y a1 a2;exact a1.trans a2.symm
     filter_upwards [eg,Lp.coeFn_smul (α x) (ftE E (j.toLp _)),d,(z8 (z4 A) 0).tendsto_ae.eventually ef,pgx,(z8 (z4 A) 0).tendsto_ae.eventually (pfx hx)]
       with ξ a1 a2 a3 a4 a5 a6
     intro _;dsimp only[q, Φ] at a2 a4 a6 ⊢;rw[Pi.smul_apply,smul_eq_mul] at a2;simp only[add_zero] at a4 a6;have D:(pft X E f:X×E→ℂ) (τ x,z4 A ξ)=b (τ x,z4 A ξ):=a6;have t:(pft X E f:X×E→ℂ) (τ x,z4 A ξ)=_:=a4
     rw[←a5];exact a1.trans (a2.trans (by rw[a3,←t,D];ring))
   · exact Eventually.of_forall fun _ h=>(hx h).elim
 have a:∀ᵐ p:X×E,p.1∈S→(pft X E f:X×E→ℂ) (Φ p)=b (Φ p):=by
   obtain⟨B,c,s,F⟩:=exists_measurable_superset_of_null (ae_iff.mp k)
   have e:MeasurableSet {p:X×E | p.1∈S → Φ p∉B}:=by
     have:{p:X×E | p.1∈S → Φ p∉B}=(Prod.fst ⁻¹' Sᶜ) ∪ (Φ ⁻¹' Bᶜ):=by
       ext p;by_cases h:p.1∈S<;>simp[h]
     rw[this];exact (Q.compl.preimage measurable_fst).union (s.compl.preimage hΦm)
   have H:∀ᵐ p:X×E,p.1∈S → Φ p∉B:=(Measure.ae_prod_iff_ae_ae e).mpr<|by
     filter_upwards [(ae_restrict_iff' Q).mp (hτ.tendsto_ae.eventually (ae_ae_of_ae_prod (compl_mem_ae_iff.mpr F)))] with x hx
     by_cases hxs:x∈S
     · filter_upwards [(z8 (z4 A) 0).tendsto_ae.eventually (hx hxs)]
         with ξ hξ _;simpa[Φ] using hξ
     · exact Eventually.of_forall fun _ h=>(hxs h).elim
   filter_upwards [H] with p hp hxs;exact Classical.not_not.mp fun z=>hp hxs (c z)
 filter_upwards [n,a,r] with p a1 a2 a3 hxs;rw[a1,a3 hxs];dsimp only[q];rw[a2 hxs]
lemma z3J:MeasurePreserving (fun p:XE=>(![p.1,p.2 0,p.2 1]:R3)) volume volume:=by
 let e:XE ≃ᵐ R3 :=
   { toFun:=fun p => ![p.1,p.2 0,p.2 1]
     invFun:=fun q=>(q 0,z0k (q 1) (q 2))
     left_inv:=fun ⟨x,y⟩=>Prod.ext rfl (z1S y)
     right_inv:=fun q=>by ext i;fin_cases i<;>rfl
     measurable_toFun:=measurable_pi_lambda _ fun i=>by
       fin_cases i
       · exact measurable_fst
       · exact (z3 0).measurable.comp measurable_snd
       · exact (z3 1).measurable.comp measurable_snd
     measurable_invFun:=(measurable_pi_apply 0).prodMk
       (z4h.measurable.comp (Measurable.prodMk (measurable_pi_apply 1) (measurable_pi_apply 2))) }
 have J:MeasurePreserving (fun y:E2=>(fun i:Fin 2=>y i)) volume volume :=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
 refine⟨e.measurable,Eq.symm<|Measure.pi_eq fun s hs => ?_⟩
 change (Measure.map e volume) (Set.univ.pi s)=_;rw[Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
 have j:e ⁻¹' Set.univ.pi s=s 0 ×ˢ ((fun y:E2=>fun i:Fin 2=>y i) ⁻¹'
     Set.univ.pi ![s 1,s 2]):=by
   ext ⟨x,y⟩;simp only[e,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,Fin.forall_fin_two]
   exact⟨fun h=>⟨h 0,h 1,h 2⟩,fun ⟨h0,h1,h2⟩ i=>by fin_cases i<;>assumption⟩
 change (volume.prod volume) _=_
 rw[j,Measure.prod_prod,J.measure_preimage
     (MeasurableSet.univ_pi fun i=>by fin_cases i<;>exact hs _).nullMeasurableSet]
 simp only[volume_pi,Measure.pi_pi,Fin.prod_univ_two,Fin.prod_univ_three,cons_val_zero,cons_val_one,mul_assoc]
def z3u:L2R3 ≃ₗᵢ[ℂ] L2E XE :=
 let h1:=z3J
 let e:XE ≃ᵐ R3 :=
   { toFun:=fun p => ![p.1,p.2 0,p.2 1]
     invFun:=fun q=>(q 0,z0k (q 1) (q 2))
     left_inv:=fun ⟨_,y⟩=>Prod.ext rfl (z1S y)
     right_inv:=fun q=>by ext i;fin_cases i<;>rfl
     measurable_toFun:=h1.measurable
     measurable_invFun:=(measurable_pi_apply 0).prodMk
       (z4h.measurable.comp (Measurable.prodMk (measurable_pi_apply 1) (measurable_pi_apply 2))) }
 { toFun:=Lp.compMeasurePreserving e h1
   invFun:=Lp.compMeasurePreserving e.symm (h1.symm e)
   left_inv:=fun f=>Lp.ext<|by
     filter_upwards [zO (Lp.compMeasurePreserving e h1 f) (h1.symm e),(h1.symm e).quasiMeasurePreserving.tendsto_ae.eventually (zO f h1)]
       with q a1 a2
     exact a1.trans (a2.trans (congrArg (f:R3→ℂ) (e.apply_symm_apply q)))
   right_inv:=fun f=>Lp.ext<|by
     filter_upwards [zO (Lp.compMeasurePreserving e.symm (h1.symm e) f) h1,h1.quasiMeasurePreserving.tendsto_ae.eventually (zO f (h1.symm e))]
       with p a1 a2
     exact a1.trans (a2.trans (congrArg (f:XE→ℂ) (e.symm_apply_apply p)))
   map_add':=(Lp.compMeasurePreservingₗ ℂ e h1).map_add
   map_smul':=(Lp.compMeasurePreservingₗ ℂ e h1).map_smul
   norm_map':=fun f=>Lp.norm_compMeasurePreserving f h1 }
def z1x:L2E XE ≃ₗᵢ[ℂ] L2E (E2×ℝ) where
 toFun:=Lp.compMeasurePreserving Prod.swap measurePreserving_swap
 invFun:=Lp.compMeasurePreserving Prod.swap measurePreserving_swap
 left_inv f:=Lp.ext<|by
  filter_upwards [zO (Lp.compMeasurePreserving Prod.swap measurePreserving_swap f) measurePreserving_swap,measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually (zO f measurePreserving_swap)] with p a1 a2;exact a1.trans (a2.trans (congrArg _ (Prod.swap_swap p)))
 right_inv f:=Lp.ext<|by
  filter_upwards [zO (Lp.compMeasurePreserving Prod.swap measurePreserving_swap f) measurePreserving_swap,measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually (zO f measurePreserving_swap)] with p a1 a2;exact a1.trans (a2.trans (congrArg _ (Prod.swap_swap p)))
 map_add':=(Lp.compMeasurePreservingₗ ℂ Prod.swap measurePreserving_swap).map_add
 map_smul':=(Lp.compMeasurePreservingₗ ℂ Prod.swap measurePreserving_swap).map_smul
 norm_map' f:=Lp.norm_compMeasurePreserving f measurePreserving_swap
def z0j:L2E XE ≃ₗᵢ[ℂ] L2E XE :=z1x.trans ((pft E2 ℝ).trans z1x.symm)
def chi12 (q:ℝ):ℂ :=(if 0 < q then (1:ℂ) else -1)*Complex.exp (Complex.I*((log |q| : ℝ):ℂ))
lemma z52 (q:ℝ):‖chi12 q‖=1:=by
 rw[chi12,norm_mul,mul_comm Complex.I,norm_exp_ofReal_mul_I,mul_one]
 split_ifs<;>simp
lemma z1b (q:ℝ):chi12 q≠0:=fun h=>by simpa[h] using z52 q
lemma z2F {a b:ℝ}(ha:a≠0) (hb:b≠0):chi12 (a*b)=chi12 a*chi12 b:=by
 have q:(if 0 < a*b then (1:ℂ) else -1)=(if 0 < a then 1 else -1)*(if 0 < b then 1 else -1):=by
   rcases lt_or_gt_of_ne ha with ha | ha<;>rcases lt_or_gt_of_ne hb with hb | hb
   · simp[ha.not_gt,hb.not_gt,mul_pos_of_neg_of_neg ha hb]
   · simp[ha.not_gt,hb,(mul_neg_of_neg_of_pos ha hb).not_gt]
   · simp[ha,hb.not_gt,(mul_neg_of_pos_of_neg ha hb).not_gt]
   · simp[ha,hb,mul_pos ha hb]
 simp only[chi12,q,abs_mul,log_mul (abs_ne_zero.mpr ha) (abs_ne_zero.mpr hb),ofReal_add,mul_add,Complex.exp_add];ring
lemma z5w {a:ℝ}(ha:a≠0):chi12 a⁻¹ = (chi12 a)⁻¹ :=
 mul_left_cancel₀ (z1b a)<|by
  rw[←z2F ha (inv_ne_zero ha),mul_inv_cancel₀ ha,mul_inv_cancel₀ (z1b a)];simp[chi12]
lemma z1I:Measurable chi12 :=(Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet measurable_const measurable_const).mul
  (Complex.continuous_exp.measurable.comp (measurable_const.mul (continuous_ofReal.measurable.comp (Real.measurable_log.comp continuous_abs.measurable))))
lemma z4E (a b:ℝ) (hb:b≠0) (F:ℝ→ENNReal) : ∫⁻ q,({q:ℝ | q≠0}).indicator (fun q=>ofReal ((|b|⁻¹ * |q|⁻¹)^2) *
     F (a+(b^2*q)⁻¹)) q = ∫⁻ x:ℝ,F x:=by
 have j:b^2≠0:=pow_ne_zero 2 hb;let φ : ℝ→ℝ:=fun q=>a+(b^2*q)⁻¹
 have Y : φ '' {q | q≠0}={x | x≠a}:=Set.ext fun x =>
   ⟨by rintro⟨q,hq:q≠0,rfl⟩;show a+(b^2*q)⁻¹ ≠ a;simp[j,hq],
    fun hx:x≠a=>⟨(b^2*(x-a))⁻¹,by simp[j,sub_ne_zero.mpr hx],by
      dsimp[φ];field_simp [j,sub_ne_zero.mpr hx];ring⟩⟩
 have e:∀ q∈({q:ℝ | q≠0}),HasFDerivWithinAt φ
     ((-(b^2*(b^2*q)⁻¹ ^ 2))•ContinuousLinearMap.id ℝ ℝ) {q | q≠0} q :=
   fun q (hq:q≠0)=>by
     have g:=(((hasDerivAt_id' q).const_mul (b^2)).inv (mul_ne_zero j hq)).const_add a
     have k : -(b^2*(b^2*q)⁻¹ ^ 2) = -(b^2*1)/(b^2*q)^2:=by
       rw[inv_pow,div_eq_mul_inv];ring
     rw[←k] at g;have c:HasDerivAt φ (-(b^2*(b^2*q)⁻¹ ^ 2)) q:=g;refine c.hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_
     ext;simp[mul_comm]
 have J:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) isOpen_ne.measurableSet
   e (fun q1 _ q2 _ h=>mul_left_cancel₀ j (inv_injective (add_left_cancel h))) F
 have Q:(volume:Measure ℝ).restrict {x | x≠a}=volume :=Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton a));rw[Y,Q,←lintegral_indicator isOpen_ne.measurableSet] at J;refine (lintegral_congr fun q => ?_).trans J.symm
 by_cases hq:q=0
 · simp[hq]
 · rw[indicator_of_mem (show q∈{y:ℝ | y≠0} from hq),
     indicator_of_mem (show q∈{y:ℝ | y≠0} from hq)];congr 2
   change (|b|⁻¹ * |q|⁻¹)^2 = |LinearMap.det (_•LinearMap.id (R:=ℝ) (M:=ℝ))|;rw[LinearMap.det_smul,Module.finrank_self,pow_one,LinearMap.det_id,mul_one,abs_neg,abs_mul,abs_of_pos (sq_pos_of_ne_zero hb),abs_pow,abs_inv,abs_mul,abs_of_pos (sq_pos_of_ne_zero hb),inv_pow,mul_pow];have d:0 < |b| := abs_pos.mpr hb;have f:0 < |q| := abs_pos.mpr hq;rw[←sq_abs b];field_simp [d.ne',f.ne']
lemma z0p:∀ᵐ y:E2,y 1≠0:=by
 have j:MeasurePreserving (fun y:E2=>fun i:Fin 2=>y i) volume volume :=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
 refine mem_ae_iff.mpr ?_
 have:({y:E2 | y 1≠0})ᶜ = (fun y:E2=>fun i:Fin 2=>y i) ⁻¹'
     (Set.univ.pi ![Set.univ,{(0:ℝ)}]):=by
   ext y;simp[Fin.forall_fin_two]
 have q:MeasurableSet (Set.univ.pi ![(Set.univ:Set ℝ),{(0:ℝ)}]) :=
   MeasurableSet.univ_pi fun i=>by
     fin_cases i
     · exact MeasurableSet.univ
     · exact measurableSet_singleton 0
 rw[this,j.measure_preimage q.nullMeasurableSet,volume_pi,Measure.pi_pi,Fin.prod_univ_two];simp
lemma z5I:∃ U:L2E XE ≃ₗᵢ[ℂ] L2E XE,∀ f:L2E XE,∀ᵐ p:XE,p.2 1≠0∧p.1≠0→(U f:XE→ℂ) p = ((|p.2 1|⁻¹ * |p.1|⁻¹ : ℝ):ℂ)*(chi12 p.1)⁻¹ *
       (f:XE→ℂ) (p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹,p.2):=by
 have J:MeasurableSet {p:XE | p.2 1≠0∧p.1≠0} :=((isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).inter (isOpen_ne_fun continuous_fst continuous_const)).measurableSet;have d:MeasurableSet {p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0} :=((isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).inter (isOpen_ne_fun ((continuous_fst.mul ((z3 1).comp continuous_snd)).sub ((z3 0).comp continuous_snd)) continuous_const)).measurableSet;let φ : XE→XE:=fun p=>(p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹,p.2)
 let ψ : XE→XE:=fun p=>((p.2 1*(p.1*p.2 1-p.2 0))⁻¹,p.2)
 let w:XE→ℂ:=fun p=>((|p.2 1|⁻¹ * |p.1|⁻¹ : ℝ):ℂ)*(chi12 p.1)⁻¹
 let e:XE→ℂ:=fun p =>
   ((|p.1*p.2 1-p.2 0|⁻¹ : ℝ):ℂ)*chi12 ((p.2 1*(p.1*p.2 1-p.2 0))⁻¹)
 have hφm:Measurable φ :=((((z3 0).measurable.comp measurable_snd).div ((z3 1).measurable.comp measurable_snd)).add ((((z3 1).measurable.comp measurable_snd).pow_const 2).mul measurable_fst).inv).prodMk measurable_snd;have hψm:Measurable ψ :=(((z3 1).measurable.comp measurable_snd).mul ((measurable_fst.mul ((z3 1).measurable.comp measurable_snd)).sub ((z3 0).measurable.comp measurable_snd))).inv.prodMk measurable_snd
 have Y:Measurable w :=(continuous_ofReal.measurable.comp (((continuous_abs.comp ((z3 1).comp continuous_snd)).measurable.inv).mul (continuous_abs.comp continuous_fst).measurable.inv)).mul
     (z1I.comp measurable_fst).inv
 have Q:Measurable e :=(continuous_ofReal.measurable.comp (continuous_abs.comp ((continuous_fst.mul ((z3 1).comp continuous_snd)).sub ((z3 0).comp continuous_snd))).measurable.inv).mul
     (z1I.comp (measurable_fst.comp hψm))
 have j:∀ F:XE→ENNReal,Measurable F → ∫⁻ p,({p:XE | p.2 1≠0∧p.1≠0}).indicator
       (fun p=>‖w p‖ₑ ^ 2*F (φ p)) p = ∫⁻ p,F p:=fun F hFm=>by
   have h1:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     ({p:XE | p.2 1≠0∧p.1≠0}.indicator fun p=>‖w p‖ₑ ^ 2*F (φ p))
     (((Y.enorm.pow_const 2).mul (hFm.comp hφm)).indicator J).aemeasurable
   have h2:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     F hFm.aemeasurable
   change ∫⁻ p,_ ∂(volume.prod volume) = ∫⁻ p,F p ∂(volume.prod volume);rw[h1,h2];refine lintegral_congr_ae (z0p.mono fun y hy => ?_)
   refine (lintegral_congr fun q => ?_).trans (z4E (y 0/y 1) (y 1) hy fun x=>F (x,y))
   by_cases hq:q=0
   · simp[hq]
   · simp only[indicator_of_mem (show (q,y)∈{p:XE | p.2 1≠0∧p.1≠0} from ⟨hy,hq⟩),
       indicator_of_mem (show q∈{q:ℝ | q≠0} from hq),w, φ,enorm_mul,mul_pow,
       ← ofReal_norm ((chi12 q)⁻¹),norm_inv,z52,inv_one,ENNReal.ofReal_one,one_pow,
       mul_one,←ofReal_norm (((|y 1|⁻¹ * |q|⁻¹ : ℝ):ℂ)),norm_real,
       Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _))),
       ← ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _)))]
 have a:∀ F:XE→ENNReal,Measurable F → ∫⁻ p,({p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0}).indicator
       (fun p=>‖e p‖ₑ ^ 2*F (ψ p)) p = ∫⁻ p,F p:=fun F hFm=>by
   have h1:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     ({p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0}.indicator fun p=>‖e p‖ₑ ^ 2*F (ψ p))
     (((Q.enorm.pow_const 2).mul (hFm.comp hψm)).indicator d).aemeasurable
   have h2:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     F hFm.aemeasurable
   change ∫⁻ p,_ ∂(volume.prod volume) = ∫⁻ p,F p ∂(volume.prod volume);rw[h1,h2];refine lintegral_congr_ae (z0p.mono fun y hy => ?_)
   dsimp only;rw[←lintegral_add_right_eq_self _ (y 0/y 1)];refine (lintegral_congr fun t => ?_).trans (z4E 0 (y 1) hy fun q=>F (q,y))
   have hs:(t+y 0/y 1)*y 1-y 0=t*y 1:=by field_simp [hy];ring
   by_cases ht:t=0
   · have l:(t+y 0/y 1,y)∉{p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0}:=by
       intro ⟨_,h2⟩;apply h2;rw[hs,ht,zero_mul]
     rw[indicator_of_notMem l,indicator_of_notMem (show t∉{q:ℝ | q≠0} by simp[ht])]
   · have o:(t+y 0/y 1,y)∈{p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0} :=
       ⟨hy,by rw[hs];exact mul_ne_zero ht hy⟩
     simp only[indicator_of_mem o,indicator_of_mem (show t∈{q:ℝ | q≠0} from ht),
       e, ψ,hs,zero_add,enorm_mul,mul_pow,←ofReal_norm (chi12 _),z52,
       ENNReal.ofReal_one,mul_one,←ofReal_norm (((|t*y 1|⁻¹ : ℝ):ℂ)),
       norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
       ← ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg _))]
     congr 1
     · congr 1;rw[abs_mul,mul_inv];ring
     · congr 2;ring
 have b:∀ p∈{p:XE | p.2 1≠0∧p.1≠0},w p≠0:=fun p ⟨h1,h0⟩ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr h1)) (inv_ne_zero (abs_ne_zero.mpr h0)))) (inv_ne_zero (z1b _))
 have c:∀ p∈{p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0},e p≠0:=fun p ⟨_,h0⟩ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (abs_ne_zero.mpr h0))) (z1b _)
 let U:=z4D J hφm Y j b;let V:=z4D d hψm Q a c
 refine⟨LinearIsometryEquiv.ofSurjective U fun g=>⟨V g,Lp.ext ?_⟩,fun f => (z27 J hφm Y j b f).mono fun p hp hc =>
     hp.trans (indicator_of_mem (show p∈{p:XE | p.2 1≠0∧p.1≠0} from hc) _)⟩
 have n:∀ᵐ p:XE,p.2 1≠0∧p.1≠0 :=(Measure.ae_prod_iff_ae_ae J).mpr <| z4U.mono fun q hq => z0p.mono fun y hy=>⟨hy,hq⟩
 filter_upwards [z27 J hφm Y j b (V g),(z13 J hφm Y j b (V g)).2.2 (z27 d hψm Q a c g),n] with p a1 a2 hp;rcases p with⟨q,y⟩;rcases hp with⟨hy,hq⟩
 have hs:(y 0/y 1+(y 1^2*q)⁻¹)*y 1-y 0=(y 1*q)⁻¹ := by field_simp [hy,hq];ring
 have r : φ (q,y)∈{p:XE | p.2 1≠0∧p.1*p.2 1-p.2 0≠0} :=
   ⟨hy,by dsimp[φ];rw[hs];exact inv_ne_zero (mul_ne_zero hy hq)⟩
 rw[a1,indicator_of_mem (show (q,y)∈{p:XE | p.2 1≠0∧p.1≠0} from ⟨hy,hq⟩),
   a2 ⟨hy,hq⟩,indicator_of_mem r]
 have k : |y 1|⁻¹ * |q|⁻¹ * |(y 1*q)⁻¹|⁻¹ = 1:=by
   rw[abs_inv,inv_inv,abs_mul];field_simp [abs_ne_zero.mpr hy,abs_ne_zero.mpr hq]
 dsimp[w,e, ψ, φ];simp only[hs,show (y 1*(y 1*q)⁻¹)⁻¹ = q by field_simp [hy,hq]]
 calc ((|y 1|⁻¹ * |q|⁻¹ : ℝ):ℂ)*(chi12 q)⁻¹ *
       (((|(y 1*q)⁻¹|⁻¹ : ℝ):ℂ)*chi12 q*(g:XE→ℂ) (q,y))
     = (((|y 1|⁻¹ * |q|⁻¹ * |(y 1*q)⁻¹|⁻¹ : ℝ):ℂ)) *
       ((chi12 q)⁻¹ * chi12 q)*(g:XE→ℂ) (q,y):=by push_cast;ring
   _=(g:XE→ℂ) (q,y):=by rw[k,ofReal_one,inv_mul_cancel₀ (z1b q),one_mul,one_mul]
def z1y:L2E XE ≃ₗᵢ[ℂ] L2E XE:=z5I.choose
lemma z2L (f:L2E XE) : ∀ᵐ p:XE,p.2 1≠0∧p.1≠0→(z1y f:XE→ℂ) p = ((|p.2 1|⁻¹ * |p.1|⁻¹ : ℝ):ℂ)*(chi12 p.1)⁻¹ * (f:XE→ℂ) (p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹,p.2) :=z5I.choose_spec f
lemma z3K {P:XE→Prop}(hP:∀ᵐ q:XE,P q) : ∀ᵐ p:XE,p.2 1≠0∧p.1≠0→P (p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹,p.2):=by
 have a:MeasurableSet {p:XE | p.2 1≠0∧p.1≠0} :=((isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).inter (isOpen_ne_fun continuous_fst continuous_const)).measurableSet;obtain⟨B,J,j,b⟩:=exists_measurable_superset_of_null (ae_iff.mp hP);let φ : XE→XE:=fun p=>(p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹,p.2)
 have hφm:Measurable φ :=((((z3 0).measurable.comp measurable_snd).div ((z3 1).measurable.comp measurable_snd)).add ((((z3 1).measurable.comp measurable_snd).pow_const 2).mul measurable_fst).inv).prodMk
     measurable_snd
 let g:XE→ENNReal:={p:XE | p.2 1≠0∧p.1≠0}.indicator
   fun p=>ofReal ((|p.2 1|⁻¹ * |p.1|⁻¹)^2)*B.indicator 1 (φ p)
 have Q:Measurable g :=((Measurable.ennreal_ofReal ((((z3 1).measurable.comp measurable_snd).abs.inv.mul measurable_fst.abs.inv).pow_const 2)).mul ((measurable_one.indicator j).comp hφm)).indicator a
 have d : ∫⁻ p:XE,g p=0:=by
   have h1:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2)) g Q.aemeasurable
   have e:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     (B.indicator 1) (measurable_one.indicator j).aemeasurable
   refine h1.trans ((lintegral_congr_ae (z0p.mono fun y hy => ?_)).trans
     (e.symm.trans (by change ∫⁻ p:XE,B.indicator 1 p=0;rw[lintegral_indicator j];simp[b])))
   refine (lintegral_congr fun q => ?_).trans (z4E (y 0/y 1) (y 1) hy fun x=>B.indicator 1 (x,y))
   by_cases hq:q=0
   · simp[g,hq]
   · dsimp only[g]
     rw[indicator_of_mem (show (q,y)∈{p:XE | p.2 1≠0∧p.1≠0} from ⟨hy,hq⟩),
       indicator_of_mem (show q∈{q:ℝ | q≠0} from hq)]
 filter_upwards [(lintegral_eq_zero_iff Q).mp d] with p hp hmem;rcases hmem with⟨h1,h0'⟩;refine Classical.not_not.mp fun Y => ?_
 have c:0 < (|p.2 1|⁻¹ * |p.1|⁻¹)^2:=by
   exact sq_pos_of_pos (mul_pos (inv_pos.mpr (abs_pos.mpr h1)) (inv_pos.mpr (abs_pos.mpr h0')))
 dsimp only[g] at hp
 rw[indicator_of_mem (show p∈{p:XE | p.2 1≠0∧p.1≠0} from ⟨h1,h0'⟩),
   indicator_of_mem (J Y),Pi.one_apply,Pi.zero_apply,mul_one,ENNReal.ofReal_eq_zero] at hp
 linarith
def wt32 (t:ℝ):ℝ := |t| * sqrt |t|
lemma z3j {t:ℝ}(ht:t≠0):0 < wt32 t :=mul_pos (abs_pos.mpr ht) (sqrt_pos.mpr (abs_pos.mpr ht))
lemma z5g (t:ℝ):wt32 t^2 = |t| ^ 3:=by
 simp only[wt32,mul_pow,sq_sqrt (abs_nonneg t)];ring
lemma z6I (a b:ℝ):wt32 (a*b)=wt32 a*wt32 b:=by
 simp only[wt32,abs_mul,Real.sqrt_mul (abs_nonneg a)];ring
lemma z7c (a b:ℝ):wt32 (a/b)=wt32 a/wt32 b:=by
 simp only[wt32,abs_div,Real.sqrt_div (abs_nonneg a)];ring
def z6J (inv:Bool):L2E XE →ₗᵢ[ℂ] L2E XE :=have hSm:MeasurableSet {p:XE | p.2 1≠0} :=(isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).measurableSet
 let sc:ℝ→ℝ:=fun η => if inv then (η ^ 3)⁻¹ else η ^ 3
 let wt:ℝ→ℝ:=fun η => if inv then (wt32 η)⁻¹ else wt32 η
 have hscm:Measurable sc:=by
   cases inv<;>simp only[sc,Bool.false_eq_true, ↓reduceIte]
   · exact measurable_id.pow_const 3
   · exact (measurable_id.pow_const 3).inv
 have hwtm:Measurable wt:=by
   have h0:Measurable wt32:=continuous_abs.measurable.mul (Real.continuous_sqrt.comp continuous_abs).measurable
   cases inv<;>simp only[wt,Bool.false_eq_true, ↓reduceIte]
   · exact h0
   · exact h0.inv
 z4D hSm (((hscm.comp ((z3 1).measurable.comp measurable_snd)).mul measurable_fst).prodMk measurable_snd)
   (continuous_ofReal.measurable.comp (hwtm.comp ((z3 1).measurable.comp measurable_snd)))
   (fun F hFm=>by
     have h1:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
       ({p:XE | p.2 1≠0}.indicator fun p => ‖(((wt (p.2 1):ℝ):ℂ))‖ₑ ^ 2*F (sc (p.2 1)*p.1,p.2))
       (Measurable.aemeasurable (by
         refine Measurable.indicator ?_ hSm
         exact ((continuous_ofReal.measurable.comp (hwtm.comp ((z3 1).measurable.comp measurable_snd))).enorm.pow_const 2).mul
           (hFm.comp (((hscm.comp ((z3 1).measurable.comp measurable_snd)).mul measurable_fst).prodMk measurable_snd))))
     have h2:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
       F hFm.aemeasurable
     refine h1.trans ((lintegral_congr_ae (z0p.mono fun y hy => ?_)).trans h2.symm)
     have hsc0:sc (y 1)≠0:=by cases inv<;>simp[sc,pow_ne_zero 3 hy]
     have hnn:0≤wt (y 1):=by cases inv<;>simp[wt,(z3j hy).le]
     have h1:wt (y 1)^2 * |sc (y 1)|⁻¹ = 1:=by
       cases inv<;>simp[wt,sc,inv_pow,z5g,abs_pow,pow_ne_zero 3 (abs_ne_zero.mpr hy)]
     have hcov:=z0Z (z0b hsc0) 0
       (fun x=>F (x,y))
     have hdet : |LinearMap.det (z0b hsc0).toLinearMap| =
         |sc (y 1)| := by
       change |LinearMap.det (sc (y 1)•LinearMap.id (R:=ℝ) (M:=ℝ))| = _;simp
     refine (show (∫⁻ x:ℝ,_)=ofReal (wt (y 1)^2) * ∫⁻ x:ℝ,F (sc (y 1)*x,y) from by
       rw[←lintegral_const_mul' _ _ ofReal_ne_top];refine lintegral_congr fun x => ?_
       rw[indicator_of_mem (show (x,y)∈{p:XE | p.2 1≠0} from hy),
         ← ofReal_norm (((wt (y 1):ℝ):ℂ)),norm_real,Real.norm_of_nonneg hnn,
         ← ENNReal.ofReal_pow hnn]).trans ?_
     have hcov':=congrArg (ofReal (wt (y 1)^2) * ·) hcov
     simpa only[add_zero,hdet,zs,←mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),h1,ENNReal.ofReal_one,one_mul] using hcov')
   (fun p hp=>Complex.ofReal_ne_zero.mpr (by cases inv<;>simp[wt,(z3j hp).ne']))
lemma z5U (inv:Bool) (f:L2E XE) : ∀ᵐ p:XE,p.2 1≠0→(z6J inv f:XE→ℂ) p = (((if inv then (wt32 (p.2 1))⁻¹ else wt32 (p.2 1)):ℝ):ℂ) * (f:XE→ℂ) ((if inv then (p.2 1^3)⁻¹ else p.2 1^3)*p.1,p.2):=by
 dsimp only[z6J];filter_upwards [z27 (s:={p:XE | p.2 1≠0}) _ _ _ _ _ f] with p hp hc;exact hp.trans (indicator_of_mem (show p∈{p:XE | p.2 1≠0} from hc) _)
lemma z6m (inv:Bool) {P:XE→Prop}(hP:∀ᵐ q:XE,P q) : ∀ᵐ p:XE,p.2 1≠0→P ((if inv then (p.2 1^3)⁻¹ else p.2 1^3)*p.1,p.2):=by
 have e:MeasurableSet {p:XE | p.2 1≠0} :=(isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).measurableSet;obtain⟨B,a,Y,f⟩:=exists_measurable_superset_of_null (ae_iff.mp hP);let j:ℝ→ℝ:=fun η => if inv then (η ^ 3)⁻¹ else η ^ 3
 have Q:Measurable j:=by
   cases inv
   · exact measurable_id.pow_const 3
   · exact (measurable_id.pow_const 3).inv
 have hφm:Measurable (fun p:XE=>(j (p.2 1)*p.1,p.2)) :=((Q.comp ((z3 1).measurable.comp measurable_snd)).mul measurable_fst).prodMk measurable_snd
 let g:XE→ENNReal:={p:XE | p.2 1≠0}.indicator
   fun p=>ofReal |j (p.2 1)| * B.indicator 1 (j (p.2 1)*p.1,p.2)
 have b:Measurable g :=((Measurable.ennreal_ofReal (Q.comp ((z3 1).measurable.comp measurable_snd)).abs).mul ((measurable_one.indicator Y).comp hφm)).indicator e
 have l : ∫⁻ p:XE,g p=0:=by
   have k:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2)) g b.aemeasurable
   have n:=lintegral_prod_symm (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))
     (B.indicator 1) (measurable_one.indicator Y).aemeasurable
   refine k.trans ((lintegral_congr_ae (z0p.mono fun y hy => ?_)).trans
     (n.symm.trans (by change ∫⁻ p:XE,B.indicator 1 p=0;rw[lintegral_indicator Y];simp[f])))
   have hsc0:j (y 1)≠0:=by cases inv<;>simp[j,pow_ne_zero 3 hy]
   have J:=z0Z (z0b hsc0) 0 (fun x=>B.indicator 1 (x,y))
   simp only[z42 hsc0,zs,add_zero] at J
   have d:(∫⁻ x:ℝ,g (x,y)) = ofReal |j (y 1)| * ∫⁻ x:ℝ,B.indicator 1 (j (y 1)*x,y):=by
     rw[←lintegral_const_mul' _ _ ofReal_ne_top];exact lintegral_congr fun x=>indicator_of_mem (show (x,y)∈{p:XE | p.2 1≠0} from hy) _
   rw[d,J,←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),mul_inv_cancel₀ (abs_ne_zero.mpr hsc0),ENNReal.ofReal_one,one_mul]
 filter_upwards [(lintegral_eq_zero_iff b).mp l] with p hp hy;refine Classical.not_not.mp fun c => ?_
 have hsc0:j (p.2 1)≠0:=by cases inv<;>simp[j,pow_ne_zero 3 hy]
 dsimp only[g] at hp
 rw[indicator_of_mem (show p∈{p:XE | p.2 1≠0} from hy),
   indicator_of_mem (a c),Pi.one_apply,Pi.zero_apply,mul_one,ENNReal.ofReal_eq_zero] at hp
 linarith [abs_pos.mpr hsc0]
lemma z4S (g:L2E XE):z6J false (z6J true g)=g:=Lp.ext<|by
 have hS:∀ᵐ p:XE,p.2 1≠0 :=(Measure.ae_prod_iff_ae_ae (isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).measurableSet).mpr (Eventually.of_forall fun _=>z0p)
 filter_upwards [z5U false (z6J true g),z6m false (z5U true g),hS] with p a1 a2 hy;rw[a1 hy,a2 hy hy];simp only[Bool.false_eq_true, ↓reduceIte,inv_mul_cancel_left₀ (pow_ne_zero 3 hy),←mul_assoc];rw[←ofReal_mul,mul_inv_cancel₀ (z3j hy).ne',ofReal_one,one_mul]
def z2R:L2E XE ≃ₗᵢ[ℂ] L2E XE :=LinearIsometryEquiv.ofSurjective (z6J false) fun g=>⟨z6J true g,z4S g⟩
lemma z36 (f:L2E XE) : ∀ᵐ p:XE,p.2 1≠0→(z2R f:XE→ℂ) p = ((wt32 (p.2 1):ℝ):ℂ)*(f:XE→ℂ) (p.2 1^3*p.1,p.2) :=
 z5U false f
lemma z3a {P:XE→Prop}(hP:∀ᵐ q:XE,P q) : ∀ᵐ p:XE,p.2 1≠0→P (p.2 1^3*p.1,p.2):=by
 simpa using z6m false hP
lemma z6t (f:L2E XE) : ∀ᵐ p:XE,p.2 1≠0→(z2R.symm f:XE→ℂ) p = (((wt32 (p.2 1))⁻¹ : ℝ):ℂ)*(f:XE→ℂ) ((p.2 1^3)⁻¹ * p.1,p.2):=by
 have q:z2R.symm f=z6J true f :=z2R.injective ((z2R.apply_symm_apply f).trans (z4S f).symm);rw[q];simpa using z5U true f
def z0T:H0 ≃ₗᵢ[ℂ] L2E XE :=z0L.trans (z3u.trans ((pft ℝ E2).trans (z1y.trans (z0j.trans z2R))))
def z0M (g:SL3):L2E XE ≃ₗᵢ[ℂ] L2E XE :=(z0L.trans z3u).symm.trans ((pi0 g).trans (z0L.trans z3u))
def z0e (g:SL3):L2E XE ≃ₗᵢ[ℂ] L2E XE :=z0T.symm.trans ((pi0 g).trans z0T)
def z1c (p:XE):SL3:=nbar ![p.1,p.2 0,p.2 1]
lemma z4s (g:SL3) {S:Set ℝ}(b:MeasurableSet S) (_hS0:volume Sᶜ = 0) {τ : ℝ→ℝ}(hτ : QuasiMeasurePreserving τ (volume.restrict S) volume) (A:E2 ≃L[ℝ] E2) (v:E2) {α : ℝ→ℂ} (y:∀ p:XE,p.1∈S→∃(r:Fin 4) (a0 a1:ℝ) (ha0:0 < a0) (ha1:0 < a1) (n:SL3),zj n ∧ g⁻¹ * z1c p=z1c (τ p.1,A p.2+v)*(zb r).1*z9 a0 a1 ha0.ne' ha1.ne'*n ∧ α p.1=zc r*z05 a0 (a0*a1)⁻¹) (ψ : L2E XE) : ∀ᵐ p:XE,p.1∈S→(z0M g ψ : XE→ℂ) p = α p.1*(ψ : XE→ℂ) (τ p.1,A p.2+v):=by
 set f:H0:=(z0L.trans z3u).symm ψ
 obtain⟨f0,_,J,j⟩:=z3z f
 have Q:∀ h:H0,∀ᵐ p:XE,(z3u (z0L h):XE→ℂ) p = (((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (z1c p)*(h.1:SO3→ℂ) (iwK (z1c p)) :=
  fun h=>by
   filter_upwards [zO (z0L h) z3J,z3J.quasiMeasurePreserving.tendsto_ae.eventually (z62 h)]
    with p a1 a2;exact a1.trans a2
 have hψ : ∀ᵐ p:XE,(ψ : XE→ℂ) p = (((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (z1c p)*f0 (iwK (z1c p)):=by
  rw[show ψ = z3u (z0L f) from ((z0L.trans z3u).apply_symm_apply ψ).symm];filter_upwards [Q f,z3J.quasiMeasurePreserving.tendsto_ae.eventually (z1f.tendsto_ae.eventually J.symm)] with p a1 a2
  exact a1.trans (by dsimp only[z1c] at a2 ⊢;rw[a2])
 have cΦ : ∀ᵐ p:XE,p.1∈S→(ψ : XE→ℂ) (τ p.1,A p.2+v) = (((sqrt c0Real)⁻¹ : ℝ):ℂ)*iwMult (z1c (τ p.1,A p.2+v)) *
    f0 (iwK (z1c (τ p.1,A p.2+v))):=by
  have c:QuasiMeasurePreserving (fun p:XE=>(τ p.1,A p.2+v))
    ((volume.restrict S).prod volume) (volume.prod volume):=z0F hτ (z8 A v)
  have d:=c.tendsto_ae.eventually hψ;rw[←z50,ae_restrict_iff' (b.prod MeasurableSet.univ)] at d;exact d.mono fun p hp hxs=>hp ⟨hxs,trivial⟩
 have a:∀ᵐ p:XE,((pi0 g f).1:SO3→ℂ) (iwK (z1c p)) = iwMult (g⁻¹ * (iwK (z1c p)).1)*f0 (iwK (g⁻¹ * (iwK (z1c p)).1)) :=z3J.quasiMeasurePreserving.tendsto_ae.eventually <|
   z1f.tendsto_ae.eventually<|by
    filter_upwards [z0E g f,(z0D g⁻¹).tendsto_ae.eventually J.symm]
     with k a1 a2
    show ((pi0 g f).1:SO3→ℂ) k=iwMult (g⁻¹ * k.1)*f0 (iwK (g⁻¹ * k.1))
    exact a1.trans (congrArg (iwMult (g⁻¹ * k.1) * ·) a2)
 filter_upwards [Q (pi0 g f),a,cΦ] with p a1 a2 a3 hxs;obtain⟨r,a0,Y,ha0,ha1,n,hn,q,hα⟩:=y p hxs;change (z3u (z0L (pi0 g f)):XE→ℂ) p=_;rw[a1,a2,a3 hxs,hα]
 have e:iwMult (z1c p)*iwMult (g⁻¹ * (iwK (z1c p)).1) =
   iwMult (z1c (τ p.1,A p.2+v))*z05 a0 (a0*Y)⁻¹ := by
  rw[mul_comm,←z3c,q,z1k _ ha0 ha1 hn,z1F]
 have l:f0 (iwK (g⁻¹ * (iwK (z1c p)).1)) = zc r*f0 (iwK (z1c (τ p.1,A p.2+v))):=by
  rw[← (z2A g⁻¹ (z1c p)).1,q,(z2b _ ha0 ha1 hn).1,(z1E _ r).1,j]
 rw[l];linear_combination (((sqrt c0Real)⁻¹ : ℝ):ℂ)*zc r * f0 (iwK (z1c (τ p.1,A p.2+v)))*e
lemma z1U {f g:L2E XE}{S:Set E2}(j:MeasurableSet S) (a:volume Sᶜ = 0)
   {α : E2→ℂ}(hα : Measurable α)
   {τ : E2→E2}(hτ : QuasiMeasurePreserving τ (volume.restrict S) volume)
   {c:ℝ}(hc:c≠0) {v:E2→ℝ}(hv:Measurable v)
   (hg:∀ᵐ p:XE,p.2∈S→(g:XE→ℂ) p = α p.2*(f:XE→ℂ) (c*p.1+v p.2, τ p.2)) :
   ∀ᵐ p:XE,p.2∈S→(z0j g:XE→ℂ) p = α p.2*((|c|⁻¹ : ℝ):ℂ)*eChar (v p.2*(c⁻¹ * p.1)) *
       (z0j f:XE→ℂ) (c⁻¹ * p.1, τ p.2):=by
 let A:ℝ ≃L[ℝ] ℝ:=z0b hc;have Q : |LinearMap.det A.toLinearMap| = |c| := z42 hc
 have k:∀ ξ : ℝ,z4 A ξ = c⁻¹ * ξ := fun ξ => by
   have:=z1T A 1 ξ;simp only[A,z4N,RCLike.inner_apply,conj_trivial,mul_one] at this;linarith
 have b:∀ᵐ q:E2×ℝ,q.1∈S→(z1x g:E2×ℝ→ℂ) q = α q.1*(z1x f:E2×ℝ→ℂ) (τ q.1,A q.2+v q.1):=by
   have Y:QuasiMeasurePreserving (fun q:E2×ℝ=>(τ q.1,A q.2+v q.1))
       (volume.restrict (S ×ˢ Set.univ)) (volume.prod volume):=by
     have hm:Measurable (fun q:E2×ℝ=>(τ q.1,A q.2+v q.1)) :=(hτ.measurable.comp measurable_fst).prodMk
         ((A.continuous.measurable.comp measurable_snd).add (hv.comp measurable_fst))
     refine⟨hm,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
     rw[Measure.map_apply hm hs,Measure.restrict_apply (hs.preimage hm)]
     have h1:∀ᵐ q:E2×ℝ,q.1∈S→(τ q.1,A q.2+v q.1)∉s:=by
       have e:MeasurableSet {q:E2×ℝ | q.1∈S→(τ q.1,A q.2+v q.1)∉s}:=by
         rw[show {q:E2×ℝ | q.1∈S→(τ q.1,A q.2+v q.1)∉s} =
           (Prod.fst ⁻¹' Sᶜ) ∪ ((fun q=>(τ q.1,A q.2+v q.1)) ⁻¹' sᶜ) by
             ext q;by_cases h:q.1∈S<;>simp[h]]
         exact (j.compl.preimage measurable_fst).union (hs.compl.preimage hm)
       refine (Measure.ae_prod_iff_ae_ae e).mpr ?_
       filter_upwards [(ae_restrict_iff' j).mp (hτ.tendsto_ae.eventually (ae_ae_of_ae_prod (compl_mem_ae_iff.mpr hs0)))] with y hy
       by_cases hys:y∈S
       · filter_upwards [(z8 A (v y)).tendsto_ae.eventually (hy hys)]
           with t ht;exact fun _=>ht
       · exact Eventually.of_forall fun _ h=>(hys h).elim
     exact measure_mono_null (fun q Y=>by
       change ¬(q.1∈S→(τ q.1,A q.2+v q.1)∉s)
       exact fun h=>h Y.2.1 Y.1) (ae_iff.mp h1)
   filter_upwards [zO g measurePreserving_swap,measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hg,(ae_restrict_iff' (j.prod MeasurableSet.univ)).mp (Y.tendsto_ae.eventually (zO f measurePreserving_swap))]
     with q a1 a2 a3 hqS
   exact a1.trans ((a2 hqS).trans (by
     have a3':(z1x f:E2×ℝ→ℂ) (τ q.1,A q.2+v q.1) = (f:XE→ℂ) (A q.2+v q.1, τ q.1):=a3 ⟨hqS,trivial⟩
     rw[a3'];simp[A,zs]))
 have hm:=z2E j a hα hτ A hv b
 have d:QuasiMeasurePreserving (fun p:XE=>(τ p.2,c⁻¹ * p.1))
     (volume.restrict (Set.univ ×ˢ S)) (volume.prod volume):=by
   have h1:=measurePreserving_swap.quasiMeasurePreserving.comp
     (z0F (z8 (z0b (inv_ne_zero hc)) 0) hτ)
   rw[←z51] at h1
   have m:(Prod.swap∘fun p:ℝ×E2=>(z0b (inv_ne_zero hc) p.1+0, τ p.2))=fun p:XE=>(τ p.2,c⁻¹ * p.1):=by ext ⟨x,y⟩<;>simp[zs]
   rwa [m] at h1
 have l:∀ᵐ p:XE,p.2∈S → (z1x.symm (pft E2 ℝ (z1x f)):XE→ℂ) (c⁻¹ * p.1, τ p.2) = (pft E2 ℝ (z1x f):E2×ℝ→ℂ) (τ p.2,c⁻¹ * p.1):=by
   have J:∀ᵐ q:E2×ℝ,(z1x.symm (pft E2 ℝ (z1x f)):XE→ℂ) q.swap = (pft E2 ℝ (z1x f):E2×ℝ→ℂ) q :=measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually
       (zO (pft E2 ℝ (z1x f)) measurePreserving_swap)
   exact ((ae_restrict_iff' (MeasurableSet.univ.prod j)).mp (d.tendsto_ae.eventually J)).mono fun p hp hps=>hp ⟨trivial,hps⟩
 filter_upwards [zO (pft E2 ℝ (z1x g)) measurePreserving_swap,measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hm,l]
   with p a1 a2 a3 hpS
 exact a1.trans ((a2 hpS).trans (by
   have a3':(z0j f:XE→ℂ) (c⁻¹ * p.1, τ p.2) = (pft E2 ℝ (z1x f):E2×ℝ→ℂ) (τ p.2,c⁻¹ * p.1):=a3 hpS;dsimp only[Prod.swap] at a2 ⊢;rw[Q,k,←a3']
   simp[z0j,RCLike.inner_apply,mul_comm]))
def z0N (a b c d:ℝ) (hdet:a*d-b*c≠0):E2 ≃L[ℝ] E2 :=(LinearEquiv.ofLinearMap
   { toFun:=fun y=>z0k (a*y 0+b*y 1) (c*y 0+d*y 1)
     map_add':=fun x y=>by ext i;fin_cases i<;>simp[z0k]<;>ring
     map_smul':=fun r x=>by ext i;fin_cases i<;>simp[z0k]<;>ring }
   { toFun:=fun y=>z0k ((a*d-b*c)⁻¹ * (d*y 0-b*y 1))
       ((a*d-b*c)⁻¹ * (-c*y 0+a*y 1))
     map_add':=fun x y=>by ext i;fin_cases i<;>simp[z0k]<;>ring
     map_smul':=fun r x=>by ext i;fin_cases i<;>simp[z0k]<;>ring }
   (LinearMap.ext fun y=>by
     ext i;fin_cases i
     · show a*((a*d-b*c)⁻¹ * (d*y 0-b*y 1))+b*((a*d-b*c)⁻¹ * (-c*y 0+a*y 1))=y 0
       field_simp [hdet];ring
     · show c*((a*d-b*c)⁻¹ * (d*y 0-b*y 1))+d*((a*d-b*c)⁻¹ * (-c*y 0+a*y 1))=y 1
       rw[show c*((a*d-b*c)⁻¹ * (d*y 0-b*y 1))+d*((a*d-b*c)⁻¹ * (-c*y 0+a*y 1)) =
         ((a*d-b*c)*(a*d-b*c)⁻¹)*y 1 by ring,mul_inv_cancel₀ hdet,one_mul])
   (LinearMap.ext fun y=>by
     ext i;fin_cases i
     · show (a*d-b*c)⁻¹ * (d*(a*y 0+b*y 1)-b*(c*y 0+d*y 1))=y 0
       field_simp [hdet];ring
     · show (a*d-b*c)⁻¹ * (-c*(a*y 0+b*y 1)+a*(c*y 0+d*y 1))=y 1
       field_simp [hdet];ring)).toContinuousLinearEquiv
lemma z0x (a b c d:ℝ) (hd:a*d-b*c≠0) : LinearMap.det (z0N a b c d hd).toLinearMap=a*d-b*c ∧ ∀ ξ : E2,z4 (z0N a b c d hd) ξ = z0k ((a*d-b*c)⁻¹ * (d * ξ 0-c * ξ 1))
       ((a*d-b*c)⁻¹ * (-b * ξ 0+a * ξ 1)):=by
 constructor
 · let y:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
   rw[←LinearMap.det_toMatrix y,Matrix.det_fin_two];simp[y,LinearMap.toMatrix_apply,z0N,z0k]
 · intro ξ;apply ext_inner_left ℝ;intro z
   rw[←z1T,←z1S z,←z1S ξ];change @inner ℝ E2 _ (z0k ((a*d-b*c)⁻¹ * (d*z 0-b*z 1)) ((a*d-b*c)⁻¹ * (-c*z 0+a*z 1))) (z0k (ξ 0) (ξ 1))=_;rw[z41,z41,z1a,z1u]
   have q:d*a-c*b≠0:=by intro h;exact hd (by linarith)
   field_simp [hd,q];ring
lemma z1V:∀ᵐ p:XE,p.2 1≠0∧p.1≠0 :=(Measure.ae_prod_iff_ae_ae (((isOpen_ne_fun ((z3 1).comp continuous_snd) continuous_const).inter (isOpen_ne_fun continuous_fst continuous_const)).measurableSet)).mpr <| z4U.mono fun q hq => z0p.mono fun y hy=>⟨hy,hq⟩
def z4t (w1 w2:ℝ):SL3 :=
 ⟨!![1,0,0; 0,1,0; -w1, -w2,1],by simp[det_fin_three]⟩
lemma z6K (w1 w2:ℝ) (f:L2E XE) : ∀ᵐ p:XE,(z0e (z4t w1 w2) f:XE→ℂ) p = eChar (w2*p.2 0+w1*p.2 1)*(f:XE→ℂ) p:=by
 set f3:=z2R.symm f;set f2:=z0j.symm f3;set f1:=z1y.symm f2;set f0:=(pft ℝ E2).symm f1
 have Q:(z4t w1 w2)⁻¹ = ⟨!![1,0,0; 0,1,0;w1,w2,1],by simp[det_fin_three]⟩ :=
   mul_left_cancel (a:=z4t w1 w2)<|by
     rw[mul_inv_cancel];apply SL3.ext;ext i j;fin_cases i<;>fin_cases j<;>(simp only[z4t,SL3.mul_val,SL3.one_val,mul_apply,Matrix.one_apply,of_apply,sum_univ_three,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq, ↓reduceIte,isValue];ring)
 let A:=z0N 1 0 0 1 (by norm_num)
 have ⟨hAd,hAc⟩:=z0x 1 0 0 1 (by norm_num)
 have J:∀ y,z4 A y=y:=fun y=>by rw[hAc];simpa using z1S y
 have q:QuasiMeasurePreserving (id:ℝ→ℝ) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];exact QuasiMeasurePreserving.id _
 have Y:QuasiMeasurePreserving (id:E2→E2) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];exact QuasiMeasurePreserving.id _
 have d:=z4s (z4t w1 w2) MeasurableSet.univ vc0 q A (z0k w2 w1)
   (α := fun _=>1) (fun p _=>⟨0,1,1,one_pos,one_pos,1,z00,by
     simp only[Q,z0h,Subgroup.coe_one,z1t,mul_one];apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> (simp[z1c,nbar,A,z0N,z0k,SL3.mul_val,mul_apply,sum_univ_three,add_mul,add_comm,add_left_comm,add_assoc]),
     by simp[zc,z04,z33]⟩) f0
 have b:∀ᵐ p:XE,(pft ℝ E2 (z0M (z4t w1 w2) f0):XE→ℂ) p = eChar (w2*p.2 0+w1*p.2 1)*(f1:XE→ℂ) p:=by
   filter_upwards [z2E MeasurableSet.univ vc0 measurable_const q A (v:=fun _=>z0k w2 w1) measurable_const d] with p hp
   have:=hp trivial;rw[hAd] at this;norm_num at this;rw[J,(pft ℝ E2).apply_symm_apply f1] at this;rw[this,←z1S p.2,z41,z1S]
 have e:∀ᵐ p:XE,(z1y (pft ℝ E2 (z0M (z4t w1 w2) f0)):XE→ℂ) p = eChar (w2*p.2 0+w1*p.2 1)*(f2:XE→ℂ) p:=by
   filter_upwards [z2L (pft ℝ E2 (z0M (z4t w1 w2) f0)),z2L f1,z3K b,z1V] with p a1 a2 a3 hc;rw[←z1y.apply_symm_apply f2,a1 hc,a2 hc,a3 hc];ring
 have c:∀ᵐ p:XE,(z0j (z1y (pft ℝ E2 (z0M (z4t w1 w2) f0))):XE→ℂ) p = eChar (w2*p.2 0+w1*p.2 1)*(f3:XE→ℂ) p:=by
   filter_upwards [z1U MeasurableSet.univ vc0 (zk.measurable.comp (((z3 0).measurable.const_mul w2).add ((z3 1).measurable.const_mul w1))) Y one_ne_zero (v:=fun _=>0)
     measurable_const (e.mono fun p hp _=>by simpa using hp)] with p hp
   simpa[f2,z12,z0j.apply_symm_apply] using hp trivial
 filter_upwards [z36 (z0j (z1y (pft ℝ E2 (z0M (z4t w1 w2) f0)))),z36 f3,z3a c,z1V] with p a1 a2 a3 ⟨hy,_⟩;change (z2R (z0j (z1y (pft ℝ E2 (z0M _ f0)))):XE→ℂ) p=_;rw[←z2R.apply_symm_apply f,a1 hy,a2 hy,a3 hy];ring
lemma z65 (c:ℝ) (f:L2E XE) : ∀ᵐ p:XE,(z0e (z5 1 0 f01.symm (-c)) f:XE→ℂ) p = (f:XE→ℂ) (p.1,z0k (p.2 0+c*p.2 1) (p.2 1)):=by
 set f3:=z2R.symm f;set f2:=z0j.symm f3;set f1:=z1y.symm f2;set f0:=(pft ℝ E2).symm f1
 have Y:(z5 1 0 f01.symm (-c))⁻¹ = z5 1 0 f01.symm c :=
  mul_left_cancel (a:=z5 1 0 f01.symm (-c))<|by
   rw[mul_inv_cancel];apply SL3.ext;exact ((transvection_mul_transvection_same 1 0 f01.symm (-c) c).trans (by rw[neg_add_cancel,Matrix.transvection_zero];rfl)).symm
 let A:=z0N 1 0 (-c) 1 (by norm_num)
 have ⟨hAd,hAc⟩:=z0x 1 0 (-c) 1 (by norm_num)
 have q:∀ y,z4 A y=z0k (y 0+c*y 1) (y 1):=fun y=>by
  rw[hAc];congr 1<;>ring
 have Q:QuasiMeasurePreserving (fun x:ℝ=>x+c) (volume.restrict Set.univ) volume:=by
  rw[Measure.restrict_univ];exact (measurePreserving_add_right volume c).quasiMeasurePreserving
 have g:QuasiMeasurePreserving (z4 A) (volume.restrict Set.univ) volume:=by
  rw[Measure.restrict_univ];simpa using z8 (z4 A) 0
 have J:QuasiMeasurePreserving (fun p:XE=>(p.1,z4 A p.2)) volume volume :=
  z0F (QuasiMeasurePreserving.id _) (by simpa using z8 (z4 A) 0)
 have m:=z4s (z5 1 0 f01.symm (-c)) MeasurableSet.univ vc0 Q A 0
  (α := fun _=>1) (fun p _=>⟨0,1,1,one_pos,one_pos,1,z00,by
   simp only[Y,z0h,Subgroup.coe_one,z1t,mul_one,add_zero];apply SL3.ext;ext i j;fin_cases i<;>fin_cases j <;> (simp[z5,z1c,nbar,A,z0N,z0k,SL3.mul_val,mul_apply,sum_univ_three,transvection,Matrix.single];first | done | rfl | ring),
   by simp[zc,z04,z33]⟩) f0
 have k:∀ᵐ p:XE,(pft ℝ E2 (z0M (z5 1 0 f01.symm (-c)) f0):XE→ℂ) p = (f1:XE→ℂ) (p.1+c,z4 A p.2):=by
  filter_upwards [z2E MeasurableSet.univ vc0 measurable_const Q A (v:=fun _=>0) measurable_const m] with p hp
  have h:=hp trivial;rw[hAd,(pft ℝ E2).apply_symm_apply f1] at h;norm_num [z12] at h;simpa using h
 have n:∀ᵐ p:XE,(z1y (pft ℝ E2 (z0M (z5 1 0 f01.symm (-c)) f0)):XE→ℂ) p = (f2:XE→ℂ) (p.1,z4 A p.2):=by
  filter_upwards [z2L (pft ℝ E2 (z0M (z5 1 0 f01.symm (-c)) f0)),J.tendsto_ae.eventually (z2L f1),z3K k,z1V]
   with p a1 a2 a3 ⟨hy,hq⟩
  have hy1:(z4 A p.2) 1=p.2 1:=by rw[q];rfl
  have b:(z4 A p.2) 0=p.2 0+c*p.2 1:=by rw[q];rfl
  rw[←z1y.apply_symm_apply f2,a1 ⟨hy,hq⟩,a3 ⟨hy,hq⟩,a2 ⟨by rwa [hy1],hq⟩]
  simp only[hy1,b];congr 2;field_simp [hy];ring
 have l:∀ᵐ p:XE,(z0j (z1y (pft ℝ E2 (z0M (z5 1 0 f01.symm (-c)) f0))):XE→ℂ) p = (f3:XE→ℂ) (p.1,z4 A p.2):=by
  filter_upwards [z1U MeasurableSet.univ vc0 (α := fun _=>1) measurable_const g
   one_ne_zero (v:=fun _=>0) measurable_const (n.mono fun p hp _=>by simpa using hp)]
   with p hp
  simpa[f2,z12,z0j.apply_symm_apply] using hp trivial
 filter_upwards [z36 (z0j (z1y (pft ℝ E2 (z0M (z5 1 0 f01.symm (-c)) f0)))),J.tendsto_ae.eventually (z36 f3),z3a l,z1V]
  with p a1 a2 a3 ⟨hy,_⟩
 have hy1:(z4 A p.2) 1=p.2 1:=by rw[q];rfl
 change (z2R (z0j (z1y (pft ℝ E2 (z0M _ f0)))):XE→ℂ) p=_
 have d:(z2R f3:XE→ℂ) (p.1,z4 A p.2)=_:=a2 (by rwa [hy1])
 have e:(f:XE→ℂ) (p.1,z0k (p.2 0+c*p.2 1) (p.2 1))=(z2R f3:XE→ℂ) (p.1,z4 A p.2):=by rw[←q,(z2R.apply_symm_apply f).symm]
 rw[a1 hy,a3 hy,e,d,hy1]
def z5J (s:ℝ):ℂ :=(if 0 < s then (1:ℂ) else -1)*((wt32 s:ℝ):ℂ) * Complex.exp (-(4:ℂ)*Complex.I*((log |s| : ℝ):ℂ))
lemma z7d {s:ℝ}(hs:s≠0) (f:L2E XE) : ∀ᵐ p:XE,(z0e (z9 1 s one_ne_zero hs)⁻¹ f:XE→ℂ) p = z5J s*(f:XE→ℂ) (p.1,z0k (s^2*p.2 0) (s*p.2 1)):=by
 set f3:=z2R.symm f;set f2:=z0j.symm f3;set f1:=z1y.symm f2;set f0:=(pft ℝ E2).symm f1
 have w:s^2≠0:=pow_ne_zero 2 hs;have J:s^3≠0:=pow_ne_zero 3 hs;have Q:0 < |s| := abs_pos.mpr hs
 set dg:=z9 1 s one_ne_zero hs
 have b:(s^2)⁻¹ * s⁻¹ - 0*0≠0:=by simp[hs,w]
 let A:=z0N (s^2)⁻¹ 0 0 s⁻¹ b;have ⟨hAd,hAc⟩:=z0x (s^2)⁻¹ 0 0 s⁻¹ b
 have a : |LinearMap.det A.toLinearMap|⁻¹ = |s| ^ 3:=by
   rw[hAd];simp only[mul_zero,sub_zero,abs_mul,abs_inv,abs_pow,mul_inv,inv_inv];ring
 have q:∀ y,z4 A y=z0k (s^2*y 0) (s*y 1):=fun y=>by
   rw[hAc];congr 1<;>(field_simp [hs];ring)
 have d:QuasiMeasurePreserving (fun x:ℝ=>s*x) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];simpa[zs] using z8 (z0b hs) 0
 have u:QuasiMeasurePreserving (z4 A) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];simpa using z8 (z4 A) 0
 let k:ℂ:=((|s|⁻¹ : ℝ):ℂ)*Complex.exp (-Complex.I*((log |s| : ℝ):ℂ))
 have L:=z4s dg⁻¹ MeasurableSet.univ vc0 d A 0 (α := fun _=>k)
   (fun p _=>by
     let r:Fin 4:=if 0 < s then 0 else 1
     have l:(zb r).1*z9 1 |s| one_ne_zero Q.ne'=dg:=by
       rcases lt_or_gt_of_ne hs with h | h
       · rw[show r=1 from if_neg h.not_gt];apply SL3.ext
         simp only[zb,z9,dg,SL3.mul_val,Matrix.diagonal_mul_diagonal]
         congr 1;funext i;fin_cases i<;>simp[z04,abs_of_neg h]
       · rw[show r=0 from if_pos h,z0h,Subgroup.coe_one,one_mul];apply SL3.ext
         simp only[z9,dg];rw[abs_of_pos h]
     refine⟨r,1, |s|,one_pos,Q,1,z00, ?_, ?_⟩
     · rw[inv_inv,mul_one,mul_assoc (z1c _),l,add_zero]
       have C:(A p.2) 0=(s^2)⁻¹ * p.2 0:=by simp[A,z0N,z1a]
       have E:(A p.2) 1=s⁻¹ * p.2 1:=by simp[A,z0N,z1u]
       apply SL3.ext;rw[zd,zd];dsimp only[z1c];rw[C,E];ext i j;fin_cases i<;>fin_cases j <;> (simp only[dg,z9,nbar,Matrix.diagonal_mul,Matrix.mul_diagonal,of_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,isValue];first | done | rfl | (field_simp [hs];try ring))
     · have D:zc r=1:=by by_cases h:0 < s<;>simp[r,h,zc,z04]
       rw[D,one_mul,one_mul];simp[z05,k,log_inv,neg_mul]) f0
 have F:∀ᵐ p:XE,(pft ℝ E2 (z0M dg⁻¹ f0):XE→ℂ) p = k*((|s| ^ 3:ℝ):ℂ)*(f1:XE→ℂ) (s*p.1,z4 A p.2):=by
   filter_upwards [z2E MeasurableSet.univ vc0 measurable_const d A (v:=fun _=>0) measurable_const L] with p hp
   simpa[f0,a,z12,(pft ℝ E2).apply_symm_apply] using hp trivial
 let Y:ℂ:=(if 0 < s then (1:ℂ) else -1) *
   Complex.exp (-(4:ℂ)*Complex.I*((log |s| : ℝ):ℂ))
 have H:∀ᵐ p:XE,(z1y (pft ℝ E2 (z0M dg⁻¹ f0)):XE→ℂ) p = Y*(f2:XE→ℂ) ((s^3)⁻¹ * p.1,z4 A p.2):=by
   have z:QuasiMeasurePreserving (fun p:XE=>((s^3)⁻¹ * p.1,z4 A p.2))
       volume volume :=
     z0F (by simpa[zs] using z8 (z0b (inv_ne_zero J)) 0)
       (by simpa using z8 (z4 A) 0)
   filter_upwards [z2L (pft ℝ E2 (z0M dg⁻¹ f0)),z.tendsto_ae.eventually (z2L f1),z3K F,z1V] with p a1 a2 a3 ⟨hy,hq⟩
   have n:(z4 A p.2) 0=s^2*p.2 0:=by rw[q];rfl
   have hy1:(z4 A p.2) 1=s*p.2 1:=by rw[q];rfl
   rw[←z1y.apply_symm_apply f2,a1 ⟨hy,hq⟩,a3 ⟨hy,hq⟩,
     a2 ⟨by rw[hy1];exact mul_ne_zero hs hy,mul_ne_zero (inv_ne_zero J) hq⟩]
   simp only[n,hy1]
   have g:s*(p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹) =
       s^2*p.2 0/(s*p.2 1)+((s*p.2 1)^2*((s^3)⁻¹ * p.1))⁻¹ := by
     field_simp [hs,hy,hq]
   rw[g]
   have c : |p.2 1|⁻¹ * |p.1|⁻¹ * |s|⁻¹ * |s| ^ 3 = |s*p.2 1|⁻¹ * |(s^3)⁻¹ * p.1|⁻¹ := by
     rw[abs_mul,abs_mul,abs_inv,abs_pow,mul_inv,mul_inv,inv_inv];field_simp [Q.ne',abs_ne_zero.mpr hy,abs_ne_zero.mpr hq]
   have B:(chi12 p.1)⁻¹ * Complex.exp (-Complex.I * ↑(log |s|)) =
       Y*(chi12 ((s^3)⁻¹ * p.1))⁻¹ := by
     apply mul_right_cancel₀ (z1b ((s^3)⁻¹ * p.1))
     rw[mul_assoc Y,inv_mul_cancel₀ (z1b _),mul_one,z2F (inv_ne_zero J) hq,z5w J,pow_three s,z2F hs (mul_ne_zero hs hs),z2F hs hs]
     have:(chi12 p.1)⁻¹ * Complex.exp (-Complex.I * ↑(log |s|)) * ((chi12 s*(chi12 s*chi12 s))⁻¹ * chi12 p.1) = ((chi12 p.1)⁻¹ * chi12 p.1)*((chi12 s^3)⁻¹ *
           Complex.exp (-Complex.I * ↑(log |s|))):=by ring
     rw[this,inv_mul_cancel₀ (z1b _),one_mul]
     have e:((if 0 < s then (1:ℂ) else -1)^3)⁻¹ = if 0 < s then 1 else -1:=by
       split_ifs<;>norm_num
     simp only[chi12,mul_pow,mul_inv,e,←Complex.exp_nat_mul,←Complex.exp_neg,Y,mul_assoc,←Complex.exp_add];congr 2;push_cast;ring
   set val:=(f1:XE→ℂ) _
   calc ((|p.2 1|⁻¹ * |p.1|⁻¹ : ℝ):ℂ)*(chi12 p.1)⁻¹ * (k*((|s| ^ 3:ℝ):ℂ)*val)
       = (((|p.2 1|⁻¹ * |p.1|⁻¹ * |s|⁻¹ * |s| ^ 3:ℝ):ℂ)) *
         ((chi12 p.1)⁻¹ * Complex.exp (-Complex.I * ↑(log |s|)))*val:=by
           simp only[k];push_cast;ring
     _=_:=by rw[c,B];push_cast;ring
 have K:∀ᵐ p:XE,(z0j (z1y (pft ℝ E2 (z0M dg⁻¹ f0))):XE→ℂ) p = Y*((|s| ^ 3:ℝ):ℂ)*(f3:XE→ℂ) (s^3*p.1,z4 A p.2):=by
   filter_upwards [z1U MeasurableSet.univ vc0 measurable_const u
     (inv_ne_zero J) (v:=fun _=>0) measurable_const (H.mono fun p hp _=>by simpa using hp)]
     with p hp
   simpa[f2,abs_inv,abs_pow,inv_inv,z12,z0j.apply_symm_apply] using hp trivial
 have t:QuasiMeasurePreserving (fun p:XE=>(p.1,z4 A p.2)) volume volume :=
   z0F (QuasiMeasurePreserving.id _) (by simpa using z8 (z4 A) 0)
 filter_upwards [z36 (z0j (z1y (pft ℝ E2 (z0M dg⁻¹ f0)))),t.tendsto_ae.eventually (z36 f3),z3a K,z1V]
   with p a1 a2 a3 ⟨hy,_⟩
 have hy1:(z4 A p.2) 1=s*p.2 1:=by rw[q];rfl
 change (z2R (z0j (z1y (pft ℝ E2 (z0M _ f0)))):XE→ℂ) p=_
 have m:(z2R f3:XE→ℂ) _=_:=a2 (by rw[hy1];exact mul_ne_zero hs hy)
 have o:(f:XE→ℂ) (p.1,z0k (s^2*p.2 0) (s*p.2 1))=(z2R f3:XE→ℂ) (p.1,z4 A p.2):=by rw[←q,(z2R.apply_symm_apply f).symm]
 rw[a1 hy,a3 hy,o,m,hy1]
 simp only[show s^3*(p.2 1^3*p.1)=(s*p.2 1)^3*p.1 by ring,q,
   z5J,Y,z6I s (p.2 1)]
 have G:wt32 (p.2 1) * |s| ^ 3=wt32 s*(wt32 s*wt32 (p.2 1)):=by
   rw[←mul_assoc,←sq,z5g];ring
 set val:=(f3:XE→ℂ) _
 calc ((wt32 (p.2 1):ℝ):ℂ)*((if 0 < s then 1 else -1) *
       Complex.exp (-(4:ℂ)*Complex.I * ↑(log |s|))*((|s| ^ 3:ℝ):ℂ)*val)
     = (if 0 < s then 1 else -1)*(((wt32 (p.2 1) * |s| ^ 3:ℝ):ℂ)) *
       Complex.exp (-(4:ℂ)*Complex.I * ↑(log |s|))*val:=by push_cast;ring
   _=_:=by rw[G];push_cast;ring
lemma z7e {a:ℝ}(ha:a≠0) (f:L2E XE) : ∀ᵐ p:XE,(z0e (z9 a (a^2)⁻¹ ha (inv_ne_zero (pow_ne_zero 2 ha)))⁻¹ f:XE→ℂ) p = ((|a|⁻¹ ^ 3:ℝ):ℂ)*Complex.exp ((3:ℂ)*Complex.I*((log |a| : ℝ):ℂ)) *
       (f:XE→ℂ) ((a^3)⁻¹ * p.1,z0k ((a^3)⁻¹ * p.2 0) (p.2 1)):=by
 set f3:=z2R.symm f;set f2:=z0j.symm f3;set f1:=z1y.symm f2;set f0:=(pft ℝ E2).symm f1
 have s:=pow_ne_zero 2 ha;have J:=pow_ne_zero 3 ha;have Y:=abs_pos.mpr ha
 set dg:=z9 a (a^2)⁻¹ ha (inv_ne_zero s)
 let q:ℂ:=if 0 < a then 1 else -1
 have c:a^3*1-0*0≠0:=by simpa using J
 let A:=z0N (a^3) 0 0 1 c;have ⟨hAd,hAc⟩:=z0x (a^3) 0 0 1 c
 have Q:∀ y,z4 A y=z0k ((a^3)⁻¹ * y 0) (y 1):=fun y=>by
   rw[hAc];simp[J]
 have e:QuasiMeasurePreserving (fun x:ℝ=>(a^3)⁻¹ * x) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];simpa[zs] using z8 (z0b (inv_ne_zero J)) 0
 have o:QuasiMeasurePreserving (z4 A) (volume.restrict Set.univ) volume:=by
   rw[Measure.restrict_univ];simpa using z8 (z4 A) 0
 have K:=z4s dg⁻¹ MeasurableSet.univ vc0 e A 0 (α := fun _=>q)
   (fun p _=>by
     let r:Fin 4:=if 0 < a then 0 else 2
     have g:(zb r).1*z9 |a| (|a| ^ 2)⁻¹ Y.ne' (inv_ne_zero (pow_ne_zero 2 Y.ne'))=dg:=by
       rcases lt_or_gt_of_ne ha with h | h
       · rw[show r=2 from if_neg h.not_gt];apply SL3.ext
         simp only[zb,z9,dg,SL3.mul_val,Matrix.diagonal_mul_diagonal]
         congr 1;funext i;fin_cases i<;>(simp[z04,abs_of_neg h];try field_simp [ha])
       · rw[show r=0 from if_pos h,z0h,Subgroup.coe_one,one_mul];apply SL3.ext
         simp only[z9,dg];rw[abs_of_pos h]
     refine⟨r, |a|,(|a| ^ 2)⁻¹,Y,inv_pos.mpr (pow_pos Y 2),1,z00, ?_, ?_⟩
     · rw[inv_inv,mul_one,mul_assoc (z1c _),g,add_zero]
       have B:(A p.2) 0=a^3*p.2 0:=by simp[A,z0N,z1a]
       have D:(A p.2) 1=p.2 1:=by simp[A,z0N,z1u]
       apply SL3.ext;rw[zd,zd];dsimp only[z1c];rw[B,D];ext i j;fin_cases i<;>fin_cases j <;> (simp only[dg,z9,nbar,Matrix.diagonal_mul,Matrix.mul_diagonal,of_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,isValue];first | done | rfl | (field_simp [ha];try ring))
     · have C:zc r=q:=by by_cases h:0 < a<;>simp[r,q,h,zc,z04]
       rw[C,show (|a| * (|a| ^ 2)⁻¹)⁻¹ = |a| by field_simp [Y.ne']]
       simp[z05,inv_mul_cancel₀ Y.ne']) f0
 have E:∀ᵐ p:XE,(pft ℝ E2 (z0M dg⁻¹ f0):XE→ℂ) p = q*((|a|⁻¹ ^ 3:ℝ):ℂ)*(f1:XE→ℂ) ((a^3)⁻¹ * p.1,z4 A p.2):=by
   filter_upwards [z2E MeasurableSet.univ vc0 measurable_const e A (v:=fun _=>0) measurable_const K] with p hp
   have h:=hp trivial;rw[hAd,show pft ℝ E2 f0=f1 by simp[f0]] at h
   simpa[abs_pow,inv_pow,z12] using h
 let b:ℂ:=Complex.exp ((3:ℂ)*Complex.I*((log |a| : ℝ):ℂ))
 have F:∀ᵐ p:XE,(z1y (pft ℝ E2 (z0M dg⁻¹ f0)):XE→ℂ) p = b*(f2:XE→ℂ) (a^3*p.1,z4 A p.2):=by
   have u:QuasiMeasurePreserving (fun p:XE=>(a^3*p.1,z4 A p.2)) volume volume :=
     z0F (by simpa[zs] using z8 (z0b J) 0)
       (by simpa using z8 (z4 A) 0)
   filter_upwards [z2L (pft ℝ E2 (z0M dg⁻¹ f0)),u.tendsto_ae.eventually (z2L f1),z3K E,z1V] with p a1 a2 a3 ⟨hy,hq⟩
   have l:(z4 A p.2) 0=(a^3)⁻¹ * p.2 0:=by rw[Q];rfl
   have hy1:(z4 A p.2) 1=p.2 1:=by rw[Q];rfl
   rw[←z1y.apply_symm_apply f2,a1 ⟨hy,hq⟩,a3 ⟨hy,hq⟩,a2 ⟨by rwa [hy1],mul_ne_zero J hq⟩]
   simp only[l,hy1,show (a^3)⁻¹ * (p.2 0/p.2 1+(p.2 1^2*p.1)⁻¹) =
     (a^3)⁻¹ * p.2 0/p.2 1+(p.2 1^2*(a^3*p.1))⁻¹ by field_simp [ha,hy,hq]]
   have d : |p.2 1|⁻¹ * |p.1|⁻¹ * |a|⁻¹ ^ 3 = |p.2 1|⁻¹ * |a^3*p.1|⁻¹ := by
     rw[abs_mul,mul_inv,abs_pow,inv_pow];ring
   have w:(chi12 p.1)⁻¹ * q=b*(chi12 (a^3*p.1))⁻¹ := by
     apply mul_right_cancel₀ (z1b (a^3*p.1))
     rw[mul_assoc b,inv_mul_cancel₀ (z1b _),mul_one,z2F J hq]
     have z:chi12 (a^3)=q*b:=by
       have G:(if 0 < a^3 then (1:ℂ) else -1)=q:=by
         rcases lt_or_gt_of_ne ha with h | h
         · simp[q,h.not_gt,(by nlinarith [sq_pos_of_ne_zero ha]:a^3 < 0).not_gt]
         · simp[q,h,pow_pos h 3]
       simp only[chi12,G,b,abs_pow,Real.log_pow];congr 2;push_cast;ring
     have t:q*q=1:=by dsimp only[q];split_ifs<;>norm_num
     rw[z]
     calc (chi12 p.1)⁻¹ * q*(q*b*chi12 p.1)
         = ((chi12 p.1)⁻¹ * chi12 p.1)*(q*q)*b:=by ring
       _=b:=by rw[inv_mul_cancel₀ (z1b _),t,one_mul,one_mul]
   set val:=(f1:XE→ℂ) _
   calc ((|p.2 1|⁻¹ * |p.1|⁻¹ : ℝ):ℂ)*(chi12 p.1)⁻¹ * (q*((|a|⁻¹ ^ 3:ℝ):ℂ)*val)
       = (((|p.2 1|⁻¹ * |p.1|⁻¹ * |a|⁻¹ ^ 3:ℝ):ℂ))*((chi12 p.1)⁻¹ * q)*val:=by
           push_cast;ring
     _=_:=by rw[d,w];push_cast;ring
 have H:∀ᵐ p:XE,(z0j (z1y (pft ℝ E2 (z0M dg⁻¹ f0))):XE→ℂ) p = b*((|a|⁻¹ ^ 3:ℝ):ℂ)*(f3:XE→ℂ) ((a^3)⁻¹ * p.1,z4 A p.2):=by
   filter_upwards [z1U MeasurableSet.univ vc0 measurable_const o J
     (v:=fun _=>0) measurable_const (F.mono fun p hp _=>by simpa using hp)] with p hp
   simpa[f2,abs_pow,inv_pow,z12,z0j.apply_symm_apply] using hp trivial
 have n:QuasiMeasurePreserving (fun p:XE=>((a^3)⁻¹ * p.1,z4 A p.2)) volume volume :=
   z0F (by simpa[zs] using z8 (z0b (inv_ne_zero J)) 0)
     (by simpa using z8 (z4 A) 0)
 filter_upwards [z36 (z0j (z1y (pft ℝ E2 (z0M dg⁻¹ f0)))),n.tendsto_ae.eventually (z36 f3),z3a H,z1V]
   with p a1 a2 a3 ⟨hy,_⟩
 have hy1:(z4 A p.2) 1=p.2 1:=by rw[Q];rfl
 change (z2R (z0j (z1y (pft ℝ E2 (z0M _ f0)))):XE→ℂ) p=_
 have k:(z2R f3:XE→ℂ) _=_:=a2 (by rwa [hy1])
 have m:(f:XE→ℂ) ((a^3)⁻¹ * p.1,z0k ((a^3)⁻¹ * p.2 0) (p.2 1))=(z2R f3:XE→ℂ) ((a^3)⁻¹ * p.1,z4 A p.2):=by rw[←Q,(z2R.apply_symm_apply f).symm]
 rw[a1 hy,a3 hy,m,k]
 simp only[hy1,show (a^3)⁻¹ * (p.2 1^3*p.1)=p.2 1^3*((a^3)⁻¹ * p.1) by ring]
 ring
lemma z6u {b y0 η q:ℝ}(hy : η ≠ 0) (y : η + b*y0≠0)
   (hq:q≠0) (Q:q+b/(η * (η + b*y0))≠0) :
   let η' := η + b*y0;let q':=q+b/(η * η');let x:=y0 / η + (η ^ 2*q)⁻¹
   1+b*x≠0∧x/(1+b*x)=y0 / η'+(η'^2*q')⁻¹ ∧ |η|⁻¹ * |q|⁻¹ * |1+b*x|⁻¹ = |η'|⁻¹ * |q'|⁻¹ ∧
     (chi12 q)⁻¹ * (chi12 (1+b*x))⁻¹ = chi12 (η / η')*(chi12 q')⁻¹ := by
 intro η' q' x
 have Y:1+b*x=(η' / η)*(q'/q):=by
   dsimp only[x, η',q'];field_simp [hy,y,hq];ring
 refine⟨Y▸mul_ne_zero (div_ne_zero y hy) (div_ne_zero Q hq), ?_, ?_, ?_⟩
 · have d : η * η'≠0:=mul_ne_zero hy y
   have a:q+b/(η * η')=(q*(η * η')+b)/(η * η'):=by rw[add_div' _ _ _ d]
   have J:q*(η * η')+b≠0:=fun h=>Q (by change q+b/(η * η')=0;rw[a,h,zero_div])
   have j : η ^ 2*q≠0:=mul_ne_zero (pow_ne_zero 2 hy) hq
   have c:x=(y0*(η * q)+1)/(η ^ 2*q):=by
     dsimp only[x];rw[inv_eq_one_div,div_add_div _ _ hy j,div_eq_div_iff (mul_ne_zero hy j) j];ring
   have g:1+b*x=(q*(η * η')+b)/(η ^ 2*q):=by
     rw[c,mul_div_assoc',one_add_div j];congr 1;dsimp only[η'];ring
   have e:x/(1+b*x)=(y0*(η * q)+1)/(q*(η * η')+b):=by
     rw[g,c,div_div_div_cancel_right₀ j]
   have f:y0 / η'+(η'^2*q')⁻¹ = (y0*(q*(η * η')+b) + η)/(η'*(q*(η * η')+b)):=by
     have k : η'^2*q' = η'*(q*(η * η')+b) / η := by
       change η'^2*(q+b/(η * η'))=_;rw[a,mul_div_assoc',div_eq_div_iff d hy];ring
     rw[k,inv_div,div_add_div _ _ y (mul_ne_zero y J),div_eq_div_iff (mul_ne_zero y (mul_ne_zero y J)) (mul_ne_zero y J)];ring
   rw[e,f,div_eq_div_iff J (mul_ne_zero y J)];dsimp only[η'];ring
 · rw[Y,abs_mul,abs_div,abs_div]
   field_simp [abs_ne_zero.mpr hy,abs_ne_zero.mpr y,abs_ne_zero.mpr hq,abs_ne_zero.mpr Q]
 · rw[Y,z2F (div_ne_zero y hy) (div_ne_zero Q hq),div_eq_mul_inv q' q,z2F Q (inv_ne_zero hq),z5w hq,mul_inv,mul_inv,inv_inv,← z5w (div_ne_zero y hy),inv_div]
   calc (chi12 q)⁻¹ * (chi12 (η / η')*((chi12 q')⁻¹ * chi12 q))
       = ((chi12 q)⁻¹ * chi12 q)*chi12 (η / η')*(chi12 q')⁻¹ := by ring
     _=_:=by rw[inv_mul_cancel₀ (z1b q),one_mul]
lemma z5h (b:ℝ) : QuasiMeasurePreserving (fun x:ℝ=>x/(1+b*x))
   (volume.restrict {x:ℝ | 1+b*x≠0}) volume:=by
 let S:Set ℝ:={x | 1+b*x≠0};have j:MeasurableSet S:=(isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).measurableSet;have Q:Measurable (fun x:ℝ=>x/(1+b*x)) :=measurable_id.div (measurable_const.add (measurable_const.mul measurable_id))
 refine⟨Q,Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
 rw[Measure.map_apply Q hs,Measure.restrict_apply (hs.preimage Q)]
 have d:∀ x∈S,HasFDerivWithinAt (fun y=>y/(1+b*y))
   (((1+b*x)^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) S x:=fun x (hx:1+b*x≠0)=>by
  have e:=(hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul b).const_add 1) hx
  have f:(1*(1+b*x)-x*(b*1))/(1+b*x)^2=((1+b*x)^2)⁻¹ := by
   rw[inv_eq_one_div];congr 1;ring
  rw[f] at e;refine e.hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_;ext;simp[mul_comm]
 have q:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) j d
  (fun x (hx:1+b*x≠0) y (hy:1+b*y≠0) h=>by rw[div_eq_div_iff hx hy] at h;linarith)
  (s.indicator 1)
 have a : ∫⁻ y in (fun y=>y/(1+b*y)) '' S,s.indicator (1:ℝ→ENNReal) y=0 :=
  le_antisymm ((setLIntegral_le_lintegral _ _).trans (by rw[lintegral_indicator hs];simp[hs0])) bot_le
 rw[a] at q
 have J:∀ x:ℝ, |(((1+b*x)^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ).det| = ((1+b*x)^2)⁻¹ :=
  fun x=>by
   change |LinearMap.det (_•LinearMap.id (R:=ℝ) (M:=ℝ))| = _;simp[abs_of_nonneg (sq_nonneg (1+b*x))]
 let G:ℝ→ENNReal:=fun x =>
  ofReal (((1+b*x)^2)⁻¹)*s.indicator 1 (x/(1+b*x))
 have c:Measurable G :=((((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2).inv).ennreal_ofReal).mul
   ((measurable_one.indicator hs).comp Q)
 have Y:∀ᵐ x:ℝ,x∈S→G x=0 :=
  (ae_restrict_iff' j).mp ((lintegral_eq_zero_iff c).mp (by simpa only[J,G] using q.symm))
 refine measure_mono_null (fun x ⟨(hxs:_∈s),(hx0:1+b*x≠0)⟩ => ?_) (ae_iff.mp Y)
 change ¬(x∈S→G x=0);intro h;have g:=h hx0;simp only[G,indicator_of_mem hxs,Pi.one_apply,mul_one,ENNReal.ofReal_eq_zero] at g;linarith [inv_pos.mpr (sq_pos_of_ne_zero hx0)]
lemma z6e (b:ℝ) (hb:b≠0) (f0:L2E XE) : ∀ᵐ p:XE,1+b*p.1≠0 → (z0M (z5 0 1 f01 (-b)) f0:XE→ℂ) p = (((|1+b*p.1|⁻¹ : ℝ):ℂ)*(chi12 (1+b*p.1))⁻¹) *
         (f0:XE→ℂ) (p.1/(1+b*p.1),z0N 1 (-b) 0 1 (by norm_num) p.2+0):=by
 have Y:(z5 0 1 f01 (-b))⁻¹ = z5 0 1 f01 b :=
   mul_left_cancel (a:=z5 0 1 f01 (-b))<|by
     rw[mul_inv_cancel];apply SL3.ext;exact ((transvection_mul_transvection_same 0 1 f01 (-b) b).trans (by rw[neg_add_cancel,Matrix.transvection_zero];rfl)).symm
 let S:Set ℝ:={x | 1+b*x≠0};have e:MeasurableSet S:=(isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).measurableSet
 have Q:volume Sᶜ = 0:=by
   rw[show Sᶜ = {-b⁻¹} by
     ext x;change ¬1+b*x≠0↔x = -b⁻¹;rw[Classical.not_not]
     exact⟨fun h=>mul_left_cancel₀ hb (by rw[mul_neg,mul_inv_cancel₀ hb];linarith),
       fun h=>by rw[h];field_simp;ring⟩];simp
 refine z4s (z5 0 1 f01 (-b)) e Q (z5h b)
   (z0N 1 (-b) 0 1 (by norm_num)) 0
   (α := fun x=>((|1+b*x|⁻¹ : ℝ):ℂ)*(chi12 (1+b*x))⁻¹)
   (fun p (hp:1+b*p.1≠0) => ?_) f0
 set σ := 1+b*p.1;let r:Fin 4:=if 0 < σ then 0 else 3;have q:=abs_pos.mpr hp;let n:SL3:=z5 0 1 f01 (b / σ);have k:zj n:=z2i Fin.zero_lt_one _
 have J:(zb r).1*z9 |σ| |σ|⁻¹ q.ne' (inv_ne_zero q.ne') = z9 σ σ⁻¹ hp (inv_ne_zero hp):=by
   rcases lt_or_gt_of_ne hp with h | h
   · rw[show r=3 from if_neg h.not_gt];apply SL3.ext
     simp only[zb,z9,SL3.mul_val,Matrix.diagonal_mul_diagonal]
     congr 1;funext i;fin_cases i<;>simp[z04,abs_of_neg h,mul_inv_cancel₀ hp]
   · rw[show r=0 from if_pos h,z0h,Subgroup.coe_one,one_mul];apply SL3.ext
     simp only[z9];rw[abs_of_pos h]
 refine⟨r, |σ|, |σ|⁻¹,q,inv_pos.mpr q,n,k, ?_, ?_⟩
 · rw[Y,mul_assoc (z1c _),J,add_zero]
   have d:1+b*p.1≠0:=hp
   have y:1+p.1*b≠0:=by rwa [mul_comm]
   have c:(z0N 1 (-b) 0 1 (by norm_num) p.2) 0=p.2 0-b*p.2 1:=by simp[z0N,z1a,sub_eq_add_neg]
   have f:(z0N 1 (-b) 0 1 (by norm_num) p.2) 1=p.2 1:=by simp[z0N,z1u]
   apply SL3.ext;rw[zd,zd,zd];dsimp only[z1c];rw[c,f];ext i j;fin_cases i<;>fin_cases j <;> (dsimp only[z5,nbar,n,z9,transvection];simp only[mul_apply,sum_univ_three,diagonal_apply,Matrix.single_apply,Matrix.add_apply,Matrix.one_apply,of_apply,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq,and_self,and_false,false_and, ↓reduceIte,isValue];first | done | rfl | (dsimp only[σ];field_simp [d,y];try ring))
 · have g:zc r=(if 0 < σ then (1:ℂ) else -1)⁻¹ := by
     by_cases h:0 < σ <;> simp only[r,h, ↓reduceIte,zc,z04,isValue]<;>norm_num
   rw[mul_inv_cancel₀ q.ne',inv_one,g,z05,chi12,_root_.mul_inv_rev,←Complex.exp_neg];simp only[mul_one,log_one,zero_sub,ofReal_neg,mul_neg];ring
lemma z5x {S:Set E2}(c:MeasurableSet S) (D:E2 ≃L[ℝ] E2) {v:E2→ℝ}(hv:Measurable v) (e:∀ y∈S,(D y) 1≠0) (f1:L2E XE) : ∀ᵐ p:XE,p.2∈S→(z1y f1:XE→ℂ) (p.1+v p.2,D p.2) = ((|(D p.2) 1|⁻¹ * |p.1+v p.2|⁻¹ : ℝ):ℂ)*(chi12 (p.1+v p.2))⁻¹ * (f1:XE→ℂ) ((D p.2) 0/(D p.2) 1+((D p.2) 1^2*(p.1+v p.2))⁻¹,D p.2) ∧ p.1+v p.2≠0:=by
 have j:∀ᵐ q:XE,q.2 1≠0→(z1y f1:XE→ℂ) q = ((|q.2 1|⁻¹ * |q.1|⁻¹ : ℝ):ℂ)*(chi12 q.1)⁻¹ *
    (f1:XE→ℂ) (q.2 0/q.2 1+(q.2 1^2*q.1)⁻¹,q.2)∧q.1≠0:=by
  filter_upwards [z2L f1,z1V] with q h1 ⟨_,hq⟩;exact fun hy=>⟨h1 ⟨hy,hq⟩,hq⟩
 obtain⟨B,J,Q,d⟩:=exists_measurable_superset_of_null (ae_iff.mp j)
 have Y:∀ᵐ y:E2,∀ᵐ q:ℝ,(q,D y)∉B:=by
  filter_upwards [(z8 D 0).tendsto_ae.eventually (ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually (compl_mem_ae_iff.mpr d)))] with y hy
  exact hy.mono fun q hq=>by simpa only[Prod.swap,add_zero] using hq
 let Φ : XE→XE:=fun p=>(p.1+v p.2,D p.2)
 have b:MeasurableSet {p:XE | p.2∈S → Φ p∉B}:=by
  rw[show {p:XE | p.2∈S → Φ p∉B}=(Prod.snd ⁻¹' Sᶜ) ∪ (Φ ⁻¹' Bᶜ) by
   ext p;by_cases h:p.2∈S<;>simp[h]]
  exact (c.compl.preimage measurable_snd).union (Q.compl.preimage ((measurable_fst.add (hv.comp measurable_snd)).prodMk (D.continuous.measurable.comp measurable_snd)))
 have a:∀ᵐ p:XE,p.2∈S → Φ p∉B :=measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually <| (Measure.ae_prod_iff_ae_ae (b.preimage measurable_swap)).mpr<|Y.mono fun y hy => ((measurePreserving_add_right volume (v y)).quasiMeasurePreserving.tendsto_ae.eventually hy).mono
     fun _ hq _=>hq
 filter_upwards [a] with p hp hps;exact (Classical.not_not.mp fun f=>hp hps (J f)) (e p.2 hps)
lemma z66 (b:ℝ) (f:L2E XE) : ∀ᵐ p:XE,p.2 1≠0∧p.2 1+b*p.2 0≠0 → (z0e (z5 0 1 f01 (-b)) f:XE→ℂ) p = ((wt32 (p.2 1/(p.2 1+b*p.2 0)):ℝ):ℂ) * chi12 (p.2 1/(p.2 1+b*p.2 0)) * eChar (b*p.2 1^2*p.1/(p.2 1+b*p.2 0)) * (f:XE→ℂ) ((p.2 1/(p.2 1+b*p.2 0))^3*p.1,z0k (p.2 0) (p.2 1+b*p.2 0)):=by
 by_cases hb:b=0
 · subst hb
   have h1:z5 0 1 f01 (-0)=1:=by
     apply SL3.ext;simp only[neg_zero,z5,SL3.one_val,transvection,Matrix.single_zero,add_zero]
   rw[h1,show z0e 1 f=f by simp[z0e]]
   exact Eventually.of_forall fun p ⟨hy,_⟩=>by
     simp[div_self hy,wt32,chi12,z12,z1S]
 set f3:=z2R.symm f;set f2:=z0j.symm f3;set f1:=z1y.symm f2;set f0:=(pft ℝ E2).symm f1
 let S:Set ℝ:={x | 1+b*x≠0};have z:MeasurableSet S:=(isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id)) continuous_const).measurableSet
 have u:volume Sᶜ = 0:=by
   rw[show Sᶜ = {-b⁻¹} by
     ext x;change ¬1+b*x≠0↔x = -b⁻¹;rw[Classical.not_not]
     exact⟨fun h=>mul_left_cancel₀ hb (by rw[mul_neg,mul_inv_cancel₀ hb];linarith),
       fun h=>by rw[h];field_simp;ring⟩];simp
 have hqτ := z5h b
 let A:=z0N 1 (-b) 0 1 (by norm_num)
 have ⟨hAd,hAc⟩:=z0x 1 (-b) 0 1 (by norm_num)
 have j:∀ y,z4 A y=z0k (y 0) (y 1+b*y 0):=fun y=>by
   rw[hAc];congr 1<;>ring
 let α : ℝ→ℂ:=fun x=>((|1+b*x|⁻¹ : ℝ):ℂ)*(chi12 (1+b*x))⁻¹
 have hαm:Measurable α :=(continuous_ofReal.measurable.comp (continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))).measurable.inv).mul
     (z1I.comp (measurable_const.add (measurable_const.mul measurable_id))).inv
 have G:=z6e b hb f0
 have h1:∀ᵐ p:XE,p.1∈S→(pft ℝ E2 (z0M (z5 0 1 f01 (-b)) f0):XE→ℂ) p = α p.1*(f1:XE→ℂ) (p.1/(1+b*p.1),z4 A p.2):=by
   filter_upwards [z2E z u hαm hqτ A (v:=fun _=>0) measurable_const G] with p hp hps
   have h:=hp hps;rw[hAd,show pft ℝ E2 f0=f1 by simp[f0]] at h
   norm_num [z12] at h;simpa using h
 let c:Set E2:={y | y 1≠0∧y 1+b*y 0≠0};have Y:MeasurableSet c :=((isOpen_ne_fun (z3 1) continuous_const).inter (isOpen_ne_fun ((z3 1).add (continuous_const.mul (z3 0))) continuous_const)).measurableSet
 have Q:∀ᵐ y:E2,y∈c:=by
   filter_upwards [z0p,(z8 (z4 A) 0).tendsto_ae.eventually z0p]
     with y hy1 hy2
   exact⟨hy1,by dsimp at hy2;rwa [add_zero,j] at hy2⟩
 have o:volume cᶜ = 0:=ae_iff.mp (Q.mono fun _ h=>h)
 have D:∀ᵐ p:XE,p.2∈c → (z1y (pft ℝ E2 (z0M (z5 0 1 f01 (-b)) f0)):XE→ℂ) p = chi12 (p.2 1/(p.2 1+b*p.2 0)) *
         (f2:XE→ℂ) (p.1+b/(p.2 1*(p.2 1+b*p.2 0)),z4 A p.2):=by
   let C:E2→ℝ:=fun y=>b/(y 1*(y 1+b*y 0))
   have e:Measurable C:=measurable_const.div
     ((z3 1).measurable.mul ((z3 1).measurable.add (measurable_const.mul (z3 0).measurable)))
   let Φ2:XE→XE:=fun p=>(p.1+C p.2,z4 A p.2)
   have J:=z5x Y (z4 A) e (fun y ⟨_,hy'⟩=>by rwa [j]) f1
   filter_upwards [z2L (pft ℝ E2 (z0M (z5 0 1 f01 (-b)) f0)),z3K h1,J,z1V]
     with⟨q,y⟩ a1 a2 a3 ⟨_,hq⟩ ⟨hy,hy'⟩
   obtain⟨k,w⟩:=a3 ⟨hy,hy'⟩
   have s:(z4 A y) 0=y 0:=by rw[j];rfl
   have hy1:(z4 A y) 1=y 1+b*y 0:=by rw[j];rfl
   set η := y 1;set η':=y 1+b*y 0;set q':=q+b/(η * η')
   set x:=y 0 / η + (η ^ 2*q)⁻¹
   obtain⟨a,r,g,B⟩:=z6u hy hy' hq w
   have l:(f2:XE→ℂ) (q',z4 A y)=(z1y f1:XE→ℂ) (Φ2 (q,y)):=by
     rw[show f2=z1y f1 by simp[f1]]
   rw[a1 ⟨hy,hq⟩,a2 ⟨hy,hq⟩ a,l,k,s,hy1,r];dsimp only[α]
   set val:=(f1:XE→ℂ) _
   calc ((|η|⁻¹ * |q|⁻¹ : ℝ):ℂ)*(chi12 q)⁻¹ *
         (((|1+b*x|⁻¹ : ℝ):ℂ)*(chi12 (1+b*x))⁻¹ * val)
       = (((|η|⁻¹ * |q|⁻¹ * |1+b*x|⁻¹ : ℝ):ℂ)) *
         ((chi12 q)⁻¹ * (chi12 (1+b*x))⁻¹)*val:=by push_cast;ring
     _=_:=by rw[g,B];push_cast;ring
 have n:QuasiMeasurePreserving (z4 A) (volume.restrict c) volume :=
   (by simpa only[add_zero] using z8 (z4 A) 0 : QuasiMeasurePreserving (z4 A) volume volume).mono_left Measure.restrict_le_self.absolutelyContinuous
 have F:∀ᵐ p:XE,p.2∈c → (z0j (z1y (pft ℝ E2 (z0M (z5 0 1 f01 (-b)) f0))):XE→ℂ) p = chi12 (p.2 1/(p.2 1+b*p.2 0)) * eChar (b/(p.2 1*(p.2 1+b*p.2 0))*p.1) *
         (f3:XE→ℂ) (p.1,z4 A p.2):=by
   filter_upwards [z1U Y o (z1I.comp ((z3 1).measurable.div ((z3 1).measurable.add (measurable_const.mul (z3 0).measurable)))) n one_ne_zero (v:=fun y=>b/(y 1*(y 1+b*y 0))) (measurable_const.div ((z3 1).measurable.mul ((z3 1).measurable.add (measurable_const.mul (z3 0).measurable))))
     (D.mono fun p hp hps=>by simpa using hp hps)] with p hp hps
   simpa[f2,z0j.apply_symm_apply] using hp hps
 have d:∀ᵐ p:XE,p.2∈c → (f3:XE→ℂ) (p.2 1^3*p.1,z4 A p.2) = (((wt32 (p.2 1+b*p.2 0))⁻¹ : ℝ):ℂ) *
         (f:XE→ℂ) ((p.2 1/(p.2 1+b*p.2 0))^3*p.1,z4 A p.2):=by
   have t:QuasiMeasurePreserving (fun p:XE=>(p.1,z4 A p.2)) volume volume :=
     z0F (QuasiMeasurePreserving.id _) (by simpa using z8 (z4 A) 0)
   filter_upwards [z3a (t.tendsto_ae.eventually (z6t f))] with p hp ⟨hy,hy'⟩
   have hy1:(z4 A p.2) 1=p.2 1+b*p.2 0:=by rw[j];rfl
   have h:=hp hy (by rwa [hy1])
   simp only[hy1,show ((p.2 1+b*p.2 0)^3)⁻¹ * (p.2 1^3*p.1) =
     (p.2 1/(p.2 1+b*p.2 0))^3*p.1 by rw[div_pow];ring] at h
   exact h
 filter_upwards [z36 (z0j (z1y (pft ℝ E2 (z0M (z5 0 1 f01 (-b)) f0)))),z3a F,d] with p a1 a2 a3 ⟨hy,hy'⟩;change (z2R (z0j (z1y (pft ℝ E2 (z0M _ f0)))):XE→ℂ) p=_;rw[a1 hy,a2 hy ⟨hy,hy'⟩,a3 ⟨hy,hy'⟩,j,z7c]
 have E:b/(p.2 1*(p.2 1+b*p.2 0))*(p.2 1^3*p.1) =
     b*p.2 1^2*p.1/(p.2 1+b*p.2 0):=by field_simp [hy,hy']
 rw[E,div_eq_mul_inv (wt32 (p.2 1))];push_cast;ring
end Irreducibility
section SchurIrred
open MeasureTheory
lemma z24 {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
   {h:E→ℂ}(hh:Integrable h volume)
   (hz:∀ᵐ t:E, ∫ y:E,eChar (@inner ℝ E _ y t)*h y=0) :
   h =ᵐ[volume] 0:=by
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun ψ hψs hψc => ?_
 let φ : SchwartzMap E ℂ :=
   (hψc.comp_left ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψs)
 let Φ : SchwartzMap E ℂ:=FourierTransform.fourier φ
 have j:∀ y:E,((ψ y:ℝ):ℂ) = ∫ t:E,eChar (@inner ℝ E _ y t) * Φ t:=fun y=>by
   have Y:=congrArg (fun s:SchwartzMap E ℂ=>(s:E→ℂ) y)
     (by ext z;rw[SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe, φ.continuous.fourierInv_fourier_eq φ.integrable (FourierTransform.fourier φ).integrable]:FourierTransform.fourierInv (FourierTransform.fourier φ) = φ)
   change ((φ : E→ℂ) y)=_;rw[←Y,SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
   exact integral_congr_ae (Eventually.of_forall fun t=>by
     dsimp only;rw[z2n,smul_eq_mul,real_inner_comm])
 have J:Integrable (fun q:E×E=>eChar (@inner ℝ E _ q.1 q.2) * Φ q.2*h q.1)
     (volume.prod volume) :=
   (hh.norm.mul_prod Φ.integrable.norm).mono'
     (((zk.comp (continuous_fst.inner continuous_snd)).aestronglyMeasurable.mul Φ.integrable.aestronglyMeasurable.comp_snd).mul hh.aestronglyMeasurable.comp_fst)
     (Eventually.of_forall fun q=>by
       simp only[norm_mul,z0v,one_mul];rw[mul_comm])
 have Q:=integral_integral_swap
   (f:=fun y t=>eChar (@inner ℝ E _ y t) * Φ t*h y) J
 calc ∫ y:E, ψ y•h y
     = ∫ y:E, ∫ t:E,eChar (@inner ℝ E _ y t) * Φ t*h y :=
       integral_congr_ae (Eventually.of_forall fun y=>by
         dsimp only;rw[Complex.real_smul,j y,←integral_mul_const])
   _ = ∫ t:E, ∫ y:E, Φ t*(eChar (@inner ℝ E _ y t)*h y) :=Q.trans (integral_congr_ae (Eventually.of_forall fun t =>
         integral_congr_ae (Eventually.of_forall fun y=>by ring)))
   _ = ∫ t:E, Φ t*0:=integral_congr_ae (hz.mono fun t ht=>by
       dsimp only;rw[integral_const_mul,ht])
   _=0:=by simp
lemma z0y {α : Type*}[MeasurableSpace α] {μ : Measure α} {m : α → ℂ}(hm:Measurable m) {C:ℝ}(_hC:0≤C) (hb:∀ x,‖m x‖ ≤ C) (f:Lp ℂ 2 μ) : MemLp (fun x=>m x*(f : α → ℂ) x) 2 μ ∧ ∫⁻ x,‖m x*(f : α → ℂ) x‖ₑ ^ 2 ∂μ ≤ ofReal (C ^ 2*‖f‖ ^ 2):=by
 have q : ∫⁻ x,‖m x*(f : α → ℂ) x‖ₑ ^ 2 ∂μ ≤ ofReal (C ^ 2*‖f‖ ^ 2):=by
   calc ∫⁻ x,‖m x*(f : α → ℂ) x‖ₑ ^ 2 ∂μ
       ≤ ∫⁻ x,ofReal (C ^ 2)*‖(f : α → ℂ) x‖ₑ ^ 2 ∂μ :=
         lintegral_mono fun x=>by
           rw[enorm_mul,mul_pow];refine mul_le_mul' ?_ le_rfl
           rw[←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)];exact ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
     _=ofReal (C ^ 2*‖f‖ ^ 2):=by
         rw[lintegral_const_mul' _ _ ofReal_ne_top,←z14,ENNReal.ofReal_mul (sq_nonneg C)]
 exact⟨z3h (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (q.trans_lt ENNReal.ofReal_lt_top),q⟩
def z0K {α : Type*}[MeasurableSpace α] {μ : Measure α} {m : α → ℂ}(hm:Measurable m) {C:ℝ}(hC:0≤C) (hb:∀ x,‖m x‖ ≤ C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
 LinearMap.mkContinuous
   { toFun:=fun f=>(z0y hm hC hb f).1.toLp _
     map_add':=fun f g=>Lp.ext<|by
       filter_upwards [(z0y hm hC hb (f+g)).1.coeFn_toLp,Lp.coeFn_add (z0y hm hC hb f).1.toLp (z0y hm hC hb g).1.toLp,(z0y hm hC hb f).1.coeFn_toLp,(z0y hm hC hb g).1.coeFn_toLp,Lp.coeFn_add f g] with x a1 a2 a3 a4 a5;simp only[a1,a2,Pi.add_apply,a3,a4,a5,mul_add]
     map_smul':=fun c f=>Lp.ext<|by
       filter_upwards [(z0y hm hC hb (c•f)).1.coeFn_toLp,Lp.coeFn_smul c (z0y hm hC hb f).1.toLp,(z0y hm hC hb f).1.coeFn_toLp,Lp.coeFn_smul c f] with x a1 a2 a3 a4
       simp only[RingHom.id_apply,a1,a2,Pi.smul_apply,smul_eq_mul,a3,a4];ring }
   C fun f=>by
     have h1:ofReal (‖(z0y hm hC hb f).1.toLp _‖ ^ 2) ≤
         ofReal ((C*‖f‖)^2):=by
       rw[z14,lintegral_congr_ae ((z0y hm hC hb f).1.coeFn_toLp.mono fun x hx=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hx),mul_pow]
       exact (z0y hm hC hb f).2
     exact le_of_sq_le_sq ((ofReal_le_ofReal_iff (sq_nonneg (C*‖f‖))).mp h1)
       (mul_nonneg hC (norm_nonneg f))
lemma z0c {α : Type*}[MeasurableSpace α] {μ : Measure α} {m : α → ℂ}(hm:Measurable m) {C:ℝ}(hC:0≤C) (hb:∀ x,‖m x‖ ≤ C) (f:Lp ℂ 2 μ) : ∀ᵐ x ∂μ,(z0K hm hC hb f : α → ℂ) x=m x*(f : α → ℂ) x :=
 (z0y hm hC hb f).1.coeFn_toLp
def z0G (b:ℝ):L2E ℝ →L[ℂ] L2E ℝ :=z0K (m:=fun x:ℝ=>eChar (b*x))
  (zk.measurable.comp (measurable_const.mul measurable_id))
  zero_le_one (fun _=>(z0v _).le)
lemma z4F (b:ℝ) (u:L2E ℝ) : ∀ᵐ x:ℝ,(z0G b u:ℝ→ℂ) x=eChar (b*x)*(u:ℝ→ℂ) x :=z0c _ zero_le_one _ u
lemma z43 {P:L2E XE →L[ℂ] L2E XE}
  (c:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
  (Y:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f))
  {m:E2→ℂ}(hm:Measurable m) {C:ℝ}(hC:0≤C) (hb:∀ y,‖m y‖ ≤ C)
  (f:L2E XE) :
  P (z0K (hm.comp measurable_snd) hC (fun p=>hb p.2) f) = z0K (hm.comp measurable_snd) hC (fun p=>hb p.2) (P f):=by
 refine ext_inner_left ℂ fun g => ?_
 let F:XE→ℂ:=fun p =>
  @inner ℂ ℂ _ ((g:XE→ℂ) p) ((P f:XE→ℂ) p) - @inner ℂ ℂ _ ((P g:XE→ℂ) p) ((f:XE→ℂ) p)
 have r:Integrable F (volume.prod volume) :=(L2.integrable_inner g (P f)).sub (L2.integrable_inner (P g) f);have j:Integrable (fun q:E2×ℝ=>F q.swap) (volume.prod volume) :=(measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr r
 let h:E2→ℂ:=fun y => ∫ x:ℝ,F (x,y)
 have o:Integrable h volume:=j.integral_prod_left
 have Q:∀(k:E2→ℂ) (hk:Measurable k) (D:ℝ) (hD:0≤D) (hkb:∀ y,‖k y‖ ≤ D),∫ y:E2,k y*h y = @inner ℂ (L2E XE) _ g (z0K (hk.comp measurable_snd) hD (fun p=>hkb p.2) (P f)) -
    @inner ℂ (L2E XE) _ g (P (z0K (hk.comp measurable_snd) hD (fun p=>hkb p.2) f)):=by
  intro k hk D hD hkb;let J:=z0K (α := XE) (μ := volume) (hk.comp measurable_snd) hD (fun p=>hkb p.2)
  have n:Integrable (fun q:E2×ℝ=>k q.1*F q.swap) (volume.prod volume) :=(j.norm.const_mul D).mono'
    ((hk.comp measurable_fst).aestronglyMeasurable.mul j.aestronglyMeasurable)
    (Eventually.of_forall fun q=>by
     rw[norm_mul];exact mul_le_mul_of_nonneg_right (hkb q.1) (norm_nonneg _))
  have d : ∫ p:XE,k p.2*F p = ∫ y:E2,k y*h y :=((measurePreserving_swap (μ := (volume:Measure E2)) (ν := (volume:Measure ℝ))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding (fun p:XE=>k p.2*F p)).symm.trans ((integral_prod _ n).trans (integral_congr_ae (Eventually.of_forall fun y=>integral_const_mul (k y) _)))
  rw[←d,show @inner ℂ (L2E XE) _ g (P (J f))=@inner ℂ (L2E XE) _ (P g) (J f) from (c g (J f)).symm,L2.inner_def,L2.inner_def,
   ← integral_sub (L2.integrable_inner g (J (P f))) (L2.integrable_inner (P g) (J f))]
  refine integral_congr_ae ?_
  filter_upwards [z0c (hk.comp measurable_snd) hD (fun p=>hkb p.2) (P f),z0c (hk.comp measurable_snd) hD (fun p=>hkb p.2) f] with p a1 a2
  change k p.2*F p=@inner ℂ ℂ _ ((g:XE→ℂ) p) ((J (P f):XE→ℂ) p) - @inner ℂ ℂ _ ((P g:XE→ℂ) p) ((J f:XE→ℂ) p);have e:(J (P f):XE→ℂ) p=k p.2*(P f:XE→ℂ) p:=a1;have l:(J f:XE→ℂ) p=k p.2*(f:XE→ℂ) p:=a2;rw[e,l];simp only[F,RCLike.inner_apply];ring
 have u:h =ᵐ[volume] 0:=z24 o (Eventually.of_forall fun t=>by
  have hk:Measurable (fun y:E2=>eChar (@inner ℝ E2 _ y t)) :=zk.measurable.comp (continuous_id.inner continuous_const).measurable
  have a:∀ q:L2E XE,z0K (α := XE) (μ := volume) (hk.comp measurable_snd) zero_le_one
    (fun p:XE=>(z0v _).le) q=z0e (z4t (t 1) (t 0)) q:=fun q=>Lp.ext<|by
   filter_upwards [z0c (α := XE) (μ := volume) (hk.comp measurable_snd) zero_le_one (fun _=>(z0v _).le) q,z6K (t 1) (t 0) q] with p a1 a2
   rw[a1,a2];dsimp only[Function.comp_apply];congr 2
   have s:=z41 (p.2 0) (p.2 1) (t 0) (t 1);rw[z1S,z1S] at s;rw[s];ring
  rw[Q _ hk 1 zero_le_one (fun _=>(z0v _).le),a (P f),a f,Y,sub_self])
 have b : ∫ y:E2,m y*h y=0 :=
  (integral_congr_ae (u.mono fun y (hy:h y=0)=>show m y*h y=(0:ℂ) by rw[hy,mul_zero])).trans (integral_zero E2 ℂ)
 rw[Q m hm C hC hb] at b;exact (sub_eq_zero.mp b).symm
lemma z6L {P0:L2E ℝ →L[ℂ] L2E ℝ}
  (Q:∀ u v,@inner ℂ (L2E ℝ) _ (P0 u) v=@inner ℂ (L2E ℝ) _ u (P0 v))
  (j:∀ u:L2E ℝ,∀ᵐ b:ℝ,P0 (z0G b u)=z0G b (P0 u))
  {m:ℝ→ℂ}(hm:Measurable m) {C:ℝ}(hC:0≤C) (hb:∀ x,‖m x‖ ≤ C)
  (u:L2E ℝ) :
  P0 (z0K hm hC hb u)=z0K hm hC hb (P0 u):=by
 refine ext_inner_left ℂ fun g => ?_
 let F:ℝ→ℂ:=fun x =>
  @inner ℂ ℂ _ ((g:ℝ→ℂ) x) ((P0 u:ℝ→ℂ) x) - @inner ℂ ℂ _ ((P0 g:ℝ→ℂ) x) ((u:ℝ→ℂ) x)
 have c:Integrable F volume :=(L2.integrable_inner g (P0 u)).sub (L2.integrable_inner (P0 g) u)
 have y:∀(k:ℝ→ℂ) (hk:Measurable k) (D:ℝ) (hD:0≤D) (hkb:∀ x,‖k x‖ ≤ D),∫ x:ℝ,k x*F x = @inner ℂ (L2E ℝ) _ g (z0K hk hD hkb (P0 u)) -
    @inner ℂ (L2E ℝ) _ g (P0 (z0K hk hD hkb u)):=fun k hk D hD hkb=>by
  let q:=z0K (μ := (volume:Measure ℝ)) hk hD hkb
  rw[show @inner ℂ (L2E ℝ) _ g (P0 (q u))=@inner ℂ (L2E ℝ) _ (P0 g) (q u) from (Q g (q u)).symm,L2.inner_def,L2.inner_def,
   ← integral_sub (L2.integrable_inner g (q (P0 u))) (L2.integrable_inner (P0 g) (q u))]
  refine integral_congr_ae ?_
  filter_upwards [z0c hk hD hkb (P0 u),z0c hk hD hkb u] with x a1 a2;change k x*F x=@inner ℂ ℂ _ ((g:ℝ→ℂ) x) ((q (P0 u):ℝ→ℂ) x) - @inner ℂ ℂ _ ((P0 g:ℝ→ℂ) x) ((q u:ℝ→ℂ) x);have Y:(q (P0 u):ℝ→ℂ) x=k x*(P0 u:ℝ→ℂ) x:=a1;have a:(q u:ℝ→ℂ) x=k x*(u:ℝ→ℂ) x:=a2;rw[Y,a];simp only[F,RCLike.inner_apply];ring
 have d:F =ᵐ[volume] 0:=z24 c ((j u).mono fun b hbu=>by
  have:(fun x:ℝ=>eChar (@inner ℝ ℝ _ x b)*F x)=(fun x:ℝ=>eChar (b*x)*F x):=by
   ext x;simp[RCLike.inner_apply]
  rw[this,y (fun x=>eChar (b*x)) (zk.measurable.comp (measurable_const.mul measurable_id)) 1 zero_le_one (fun _=>(z0v _).le)]
  change @inner ℂ (L2E ℝ) _ g (z0G b (P0 u)) - @inner ℂ (L2E ℝ) _ g (P0 (z0G b u))=0
  rw[hbu,sub_self])
 have J : ∫ x:ℝ,m x*F x=0 :=
  (integral_congr_ae (d.mono fun x (hx:F x=0)=>show m x*F x=(0:ℂ) by rw[hx,mul_zero])).trans (integral_zero ℝ ℂ)
 rw[y m hm C hC hb] at J;exact (sub_eq_zero.mp J).symm
lemma z44:MeasurePreserving (fun q:ℝ×ℝ=>z0k q.1 q.2) volume volume:=by
 have j:=((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
  (volume_preserving_finTwoArrow ℝ).symm
 have y:(fun q:ℝ×ℝ=>z0k q.1 q.2) = ⇑(MeasurableEquiv.toLp 2 (Fin 2→ℝ)) ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm:=by
  ext ⟨a,b⟩ i;fin_cases i<;>rfl
 exact y.symm▸j
lemma z45 (u:L2E ℝ) (w:L2E E2) : MemLp (fun p:XE=>(u:ℝ→ℂ) p.1*(w:E2→ℂ) p.2) 2 volume ∧ ∫⁻ p:XE,‖(u:ℝ→ℂ) p.1*(w:E2→ℂ) p.2‖ₑ ^ 2 = ofReal ((‖u‖ * ‖w‖)^2):=by
 obtain⟨u0,J,c⟩:=Lp.aestronglyMeasurable u;obtain⟨w0,Q,b⟩:=Lp.aestronglyMeasurable w
 have Y:(fun p:XE=>(u:ℝ→ℂ) p.1*(w:E2→ℂ) p.2) =ᵐ[volume]
     (fun p:XE=>u0 p.1*w0 p.2):=by
   filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually c,(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually b] with p a1 a2
   exact congrArg₂ (· * ·) a1 a2
 have a : ∫⁻ p:XE,‖(u:ℝ→ℂ) p.1*(w:E2→ℂ) p.2‖ₑ ^ 2 = ofReal ((‖u‖ * ‖w‖)^2):=by
   rw[lintegral_congr_ae (Y.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp)]
   change ∫⁻ p,_ ∂(volume.prod volume)=_;rw[lintegral_prod (fun p:ℝ×E2=>‖u0 p.1*w0 p.2‖ₑ ^ 2) (((J.measurable.comp measurable_fst).mul (Q.measurable.comp measurable_snd)).enorm.pow_const 2).aemeasurable]
   simp_rw[enorm_mul,mul_pow]
   have j : ∫⁻ y:E2,‖w0 y‖ₑ ^ 2=ofReal (‖w‖ ^ 2):=by
     rw[z14 w];exact lintegral_congr_ae (b.mono fun y hy=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hy.symm)
   have q : ∫⁻ x:ℝ,‖u0 x‖ₑ ^ 2=ofReal (‖u‖ ^ 2):=by
     rw[z14 u];exact lintegral_congr_ae (c.mono fun x hx=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hx.symm)
   simp_rw[lintegral_const_mul _ (Q.measurable.enorm.pow_const 2),j];rw[lintegral_mul_const _ (J.measurable.enorm.pow_const 2),q,← ENNReal.ofReal_mul (sq_nonneg _),←mul_pow]
 exact⟨z3h (((J.measurable.comp measurable_fst).mul (Q.measurable.comp measurable_snd)).aestronglyMeasurable.congr Y.symm) (a.trans_lt ENNReal.ofReal_lt_top),a⟩
def z7 (u:L2E ℝ) (w:L2E E2):L2E XE :=(z45 u w).1.toLp _
lemma zi (u:L2E ℝ) (w:L2E E2) : ∀ᵐ p:XE,(z7 u w:XE→ℂ) p=(u:ℝ→ℂ) p.1*(w:E2→ℂ) p.2 :=
 (z45 u w).1.coeFn_toLp
lemma z1m (u:L2E ℝ) (w:L2E E2):‖z7 u w‖=‖u‖ * ‖w‖ := by
 have h:ofReal (‖z7 u w‖ ^ 2)=ofReal ((‖u‖ * ‖w‖)^2):=by
  rw[z14,lintegral_congr_ae ((zi u w).mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp),(z45 u w).2]
 have h2:=(ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h;nlinarith [norm_nonneg (z7 u w),mul_nonneg (norm_nonneg u) (norm_nonneg w)]
lemma z4u (u1 u2:L2E ℝ) (w1 w2:L2E E2) : @inner ℂ (L2E XE) _ (z7 u1 w1) (z7 u2 w2) = @inner ℂ (L2E ℝ) _ u1 u2 * @inner ℂ (L2E E2) _ w1 w2:=by
 rw[L2.inner_def,L2.inner_def,L2.inner_def,←integral_prod_mul];refine integral_congr_ae ?_
 filter_upwards [zi u1 w1,zi u2 w2] with p a1 a2;simp only[a1,a2,RCLike.inner_apply,map_mul];ring
lemma z1q (u1 u2:L2E ℝ) (w:L2E E2) : z7 (u1+u2) w=z7 u1 w+z7 u2 w:=Lp.ext<|by
 filter_upwards [zi (u1+u2) w,Lp.coeFn_add (z7 u1 w) (z7 u2 w),zi u1 w,zi u2 w,(Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (Lp.coeFn_add u1 u2)]
  with p a1 a2 a3 a4 a5
 simp only[a1,a2,Pi.add_apply,a3,a4,a5,add_mul]
lemma z1h (c:ℂ) (u:L2E ℝ) (w:L2E E2) : z7 (c•u) w=c•z7 u w:=Lp.ext<|by
 filter_upwards [zi (c•u) w,Lp.coeFn_smul c (z7 u w),zi u w,(Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (Lp.coeFn_smul c u)]
  with p a1 a2 a3 a4
 simp only[a1,a2,Pi.smul_apply,smul_eq_mul,a3,a4,mul_assoc]
lemma z3k (u:L2E ℝ) (w1 w2:L2E E2) : z7 u (w1-w2)=z7 u w1-z7 u w2:=Lp.ext<|by
 filter_upwards [zi u (w1-w2),Lp.coeFn_sub (z7 u w1) (z7 u w2),zi u w1,zi u w2,(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (Lp.coeFn_sub w1 w2)]
  with p a1 a2 a3 a4 a5
 simp only[a1,a2,Pi.sub_apply,a3,a4,a5,mul_sub]
def refW (y:E2):ℝ:=(1+y 0^2)⁻¹ * (1+y 1^2)⁻¹
lemma z0t (y:E2):0 < refW y:=mul_pos (inv_pos.mpr (o2p _)) (inv_pos.mpr (o2p _))
lemma z5K (y:E2):refW y≤1:=by
 unfold refW
 exact mul_le_one₀ (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y 0)]))
  (inv_nonneg.mpr (o2p _).le) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (y 1)]))
lemma z2G:Continuous refW :=(((continuous_const.add ((z3 0).pow 2)).inv₀ fun _=>(o2p _).ne')).mul
  (((continuous_const.add ((z3 1).pow 2)).inv₀ fun _=>(o2p _).ne'))
lemma z67 {y:E2}{R:ℝ}(hR:0≤R) (hy:‖y‖ ≤ R) : ((1+R^2)^2)⁻¹ ≤ refW y:=by
 have q:∀ i:Fin 2,y i^2≤R^2:=fun i =>
  sq_le_sq.mpr (by rw[abs_of_nonneg hR];exact (PiLp.norm_apply_le y i).trans hy)
 rw[refW,sq,mul_inv]
 exact mul_le_mul (inv_anti₀ (o2p _) (by linarith [q 0]))
  (inv_anti₀ (o2p _) (by linarith [q 1])) (inv_nonneg.mpr (o2p _).le) (inv_nonneg.mpr (o2p _).le)
lemma z1z:MemLp (fun y:E2=>((refW y:ℝ):ℂ)) 2 volume:=by
 have J:(∫⁻ t:ℝ,ofReal ((1+t^2)⁻¹)) < ⊤ :=(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t=>inv_nonneg.mpr (o2p t).le)).mp
     integrable_inv_one_add_sq.hasFiniteIntegral
 have j:Measurable (fun t:ℝ=>ofReal ((1+t^2)⁻¹)) :=((measurable_id.pow_const 2).const_add 1).inv.ennreal_ofReal
 refine z3h (continuous_ofReal.comp z2G).aestronglyMeasurable ?_
 calc ∫⁻ y:E2,‖((refW y:ℝ):ℂ)‖ₑ ^ 2
     ≤ ∫⁻ y:E2,ofReal ((1+y 0^2)⁻¹)*ofReal ((1+y 1^2)⁻¹) :=
         lintegral_mono fun y=>by
           rw[←ofReal_norm,norm_real,Real.norm_of_nonneg (z0t y).le,← ENNReal.ofReal_pow (z0t y).le,←ENNReal.ofReal_mul (inv_nonneg.mpr (o2p _).le)]
           exact ofReal_le_ofReal (by
             nlinarith [z0t y,z5K y,
               show refW y=(1+y 0^2)⁻¹ * (1+y 1^2)⁻¹ from rfl])
   _ = ∫⁻ q:ℝ×ℝ,ofReal ((1+q.1^2)⁻¹)*ofReal ((1+q.2^2)⁻¹):=by
       simpa[z1a,z1u] using (z44.lintegral_comp ((j.comp (z3 0).measurable).mul (j.comp (z3 1).measurable))).symm
   _=(∫⁻ t:ℝ,ofReal ((1+t^2)⁻¹))*(∫⁻ t:ℝ,ofReal ((1+t^2)⁻¹)):=by
       change ∫⁻ q:ℝ×ℝ,_ ∂(volume.prod volume)=_;rw[lintegral_prod (fun q:ℝ×ℝ=>ofReal ((1+q.1^2)⁻¹)*ofReal ((1+q.2^2)⁻¹)) ((j.comp measurable_fst).mul (j.comp measurable_snd)).aemeasurable]
       simp_rw[lintegral_const_mul _ j];rw[lintegral_mul_const _ j]
   _ < ⊤ := ENNReal.mul_lt_top J J
def refWLp:L2E E2:=z1z.toLp _
lemma z3l:0 < ‖refWLp‖ := by
 refine norm_pos_iff.mpr fun h0 => ?_
 have q:(refWLp:E2→ℂ) =ᵐ[volume] 0:=by rw[h0];exact Lp.coeFn_zero ℂ 2 volume
 obtain⟨y,hy⟩:=(z1z.coeFn_toLp.symm.trans q).exists;exact (z0t y).ne' (Complex.ofReal_eq_zero.mp hy)
lemma z68 {K:XE→ℂ}(j:Measurable K)
   (g:∀{s:ℝ},s≠0→∀ c:ℝ,∀ᵐ p:XE,K (p.1,z0k (s^2*(p.2 0+c*p.2 1)) (s*p.2 1))=K p) :
   ∃ v0:ℝ→ℂ,Measurable v0 ∧ ∀ᵐ p:XE,K p=v0 p.1:=by
 let τ : ℝ×ℝ→E2→E2:=fun q y=>z0k (q.1^2*(y 0+q.2*y 1)) (q.1*y 1)
 have hτm:Measurable (fun r:(ℝ×ℝ)×XE=>(r.2.1, τ r.1 r.2.2)) :=(measurable_fst.comp measurable_snd).prodMk
     ((PiLp.continuous_toLp 2 fun _ : Fin 2=>ℝ).measurable.comp<|measurable_pi_lambda _ fun i=>by
       fin_cases i
       · exact ((measurable_fst.comp measurable_fst).pow_const 2).mul
           (((z3 0).measurable.comp (measurable_snd.comp measurable_snd)).add (((measurable_snd.comp measurable_fst)).mul ((z3 1).measurable.comp (measurable_snd.comp measurable_snd))))
       · exact (measurable_fst.comp measurable_fst).mul
           ((z3 1).measurable.comp (measurable_snd.comp measurable_snd)))
 let S:Set ((ℝ×ℝ)×XE):={r | r.1.1≠0→K (r.2.1, τ r.1 r.2.2)=K r.2}
 have v:MeasurableSet S:=by
   rw[show S={r | r.1.1=0} ∪ {r | K (r.2.1, τ r.1 r.2.2)=K r.2} by
     ext r;change (r.1.1≠0→_)↔_;by_cases h:r.1.1=0<;>simp[h]]
   exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).union
     (measurableSet_eq_fun (j.comp hτm) (j.comp measurable_snd))
 have f:∀ᵐ r:(ℝ×ℝ)×XE,r∈S:=(Measure.ae_prod_iff_ae_ae v).mpr <|
   Eventually.of_forall fun ⟨s,c⟩=>by
     by_cases hs:s=0
     · exact Eventually.of_forall fun _ h=>(h hs).elim
     · exact (g hs c).mono fun _ h _=>h
 let Φ : E2×(ℝ×(ℝ×ℝ))→(ℝ×ℝ)×XE:=fun t=>(t.2.2,(t.2.1,t.1))
 have hΦ : MeasurePreserving Φ volume volume:=by
   have h1:MeasurePreserving (fun t:(ℝ×(ℝ×ℝ))×E2=>(t.1.2,(t.1.1,t.2)))
       volume volume :=
     (measurePreserving_prodAssoc volume volume volume).comp
       (measurePreserving_swap.prod (MeasurePreserving.id (volume:Measure E2)))
   exact h1.comp (measurePreserving_swap (μ := (volume:Measure E2)) (ν := (volume:Measure (ℝ×(ℝ×ℝ)))))
 have d:∀ᵐ y:E2,y 1≠0 ∧ ∀ᵐ x:ℝ,∀ᵐ q:ℝ×ℝ,q.1≠0→K (x, τ q y)=K (x,y):=by
   filter_upwards [z0p,ae_ae_of_ae_prod (hΦ.quasiMeasurePreserving.tendsto_ae.eventually f)]
     with y hy1 hy2
   exact⟨hy1,ae_ae_of_ae_prod hy2⟩
 obtain⟨y0,J,o⟩:=d.exists;refine⟨fun x=>K (x,y0),j.comp (measurable_id.prodMk measurable_const), ?_⟩
 refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun j (j.comp (measurable_fst.prodMk measurable_const)))).mpr (o.mono fun x hx => ?_)
 have l:∀ᵐ s:ℝ,s≠0→∀ᵐ c:ℝ,K (x, τ (s,c) y0)=K (x,y0):=by
   filter_upwards [ae_ae_of_ae_prod hx] with s hs hsn;exact hs.mono fun c hc=>hc hsn
 have Y:∀ᵐ z1:ℝ,z1≠0→∀ᵐ z0:ℝ,K (x,z0k z0 z1)=K (x,y0):=by
   have k:QuasiMeasurePreserving (fun z1:ℝ=>(y0 1)⁻¹ * z1) volume volume:=by
     simpa[zs] using z8 (z0b (inv_ne_zero J)) 0
   filter_upwards [k.tendsto_ae.eventually l] with z1 Y hzn;have e:(y0 1)⁻¹ * z1≠0:=mul_ne_zero (inv_ne_zero J) hzn;let a:ℝ:=((y0 1)⁻¹ * z1)^2*y0 1;have A:a≠0:=mul_ne_zero (pow_ne_zero 2 e) J
   have n:QuasiMeasurePreserving
       (fun z0:ℝ=>a⁻¹ * z0 + -(y0 0/y0 1)) volume volume:=by
     simpa[zs] using z8 (z0b (inv_ne_zero A)) (-(y0 0/y0 1))
   filter_upwards [n.tendsto_ae.eventually (Y e)] with z0 hz0;dsimp only[τ] at hz0
   have B:((y0 1)⁻¹ * z1)^2*(y0 0+(a⁻¹ * z0 + -(y0 0/y0 1))*y0 1)=z0:=by
     dsimp only[a];field_simp [J,hzn];ring
   have h1:(y0 1)⁻¹ * z1*y0 1=z1:=by field_simp [J]
   rwa [B,h1] at hz0
 have b:∀ᵐ q:ℝ×ℝ,K (x,z0k q.1 q.2)=K (x,y0):=by
   have u:∀ᵐ q:ℝ×ℝ,K (x,z0k q.2 q.1)=K (x,y0) :=(Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (j.comp (measurable_const.prodMk (z44.measurable.comp measurable_swap)))
       measurable_const)).mpr (by
         filter_upwards [Y,z4U] with z1 h1 h2
         exact h1 h2)
   exact measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually u
 have Q:∀ᵐ z:E2,K (x,z)=K (x,y0):=by
   have w:MeasurableSet {z:E2 | K (x,z)=K (x,y0)} :=measurableSet_eq_fun (j.comp (measurable_const.prodMk measurable_id)) measurable_const;change volume {z:E2 | K (x,z)=K (x,y0)}ᶜ = 0;rw[←z44.measure_preimage w.compl.nullMeasurableSet];exact ae_iff.mp b
 exact Q
lemma z4i {P:L2E XE →L[ℂ] L2E XE}
   (o:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
   (q:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f)) (u:L2E ℝ) :
   ∃ v:L2E ℝ,P (z7 u refWLp)=z7 v refWLp:=by
 obtain⟨k0,Z,r⟩:=Lp.aestronglyMeasurable (P (z7 u refWLp));let K:XE→ℂ:=fun p=>(((refW p.2)⁻¹ : ℝ):ℂ)*k0 p
 have W:Measurable K :=((continuous_ofReal.comp (z2G.inv₀ fun y=>(z0t y).ne')).measurable.comp measurable_snd).mul
     Z.measurable
 obtain⟨v0,J,q3⟩:=z68 W fun {s} hs c=>by
   have Y:=pow_ne_zero 2 hs
   let τ : E2 ≃L[ℝ] E2:=z0N (s^2) (s^2*c) 0 s (by simp[hs,Y])
   have hτ : ∀ y:E2, τ y=z0k (s^2*(y 0+c*y 1)) (s*y 1):=fun y=>by
     ext i;fin_cases i<;>(simp[τ,z0N,z1a,z1u];first | done | rfl | ring)
   have hqτ : QuasiMeasurePreserving (fun p:XE=>(p.1, τ p.2)) volume volume :=
     z0F (QuasiMeasurePreserving.id _) (by simpa using z8 τ 0)
   have l:∀ f:L2E XE,∀ᵐ p:XE,(z0e (z9 1 s one_ne_zero hs)⁻¹ (z0e (z5 1 0 f01.symm (-(s*c))) f):XE→ℂ) p =
         z5J s*(f:XE→ℂ) (p.1, τ p.2):=fun f=>by
     have T:QuasiMeasurePreserving
         (fun p:XE=>(p.1,z0N (s^2) 0 0 s (by simp[hs,Y]) p.2)) volume volume :=
       z0F (QuasiMeasurePreserving.id _)
         (by simpa using z8 (z0N (s^2) 0 0 s (by simp[hs,Y])) 0)
     filter_upwards [z7d hs (z0e (z5 1 0 f01.symm (-(s*c))) f),T.tendsto_ae.eventually (z65 (s*c) f)] with p a1 a2
     have M:z0N (s^2) 0 0 s (by simp[hs,Y]) p.2 = z0k (s^2*p.2 0) (s*p.2 1):=by
       ext i;fin_cases i<;>simp[z0N,z1a,z1u]
     have S:s^2*s-0*0≠0:=by simp[hs,Y]
     have D:(z0e (z5 1 0 f01.symm (-(s*c))) f:XE→ℂ) (p.1,z0N (s^2) 0 0 s S p.2)=_:=a2;rw[M] at D;rw[a1,D,hτ];congr 3
     ext i;fin_cases i<;>(simp[z1a,z1u];first | done | rfl | ring)
   have q6:∀ N:ℕ,∀ᵐ p:XE,‖p.2‖ ≤ (N:ℝ)→K (p.1, τ p.2)=K p:=fun N=>by
     let B:Set E2:=Metric.closedBall 0 N;have w:MeasurableSet B:=Metric.isClosed_closedBall.measurableSet;let C:ℝ:=(1+(N:ℝ)^2)^2;let m:E2→ℂ:=B.indicator fun y=>(((refW (τ y)/refW y:ℝ):ℂ))
     have a:Measurable m :=(continuous_ofReal.comp ((z2G.comp τ.continuous).div z2G fun y=>(z0t y).ne')).measurable.indicator w
     have E:∀ y,‖m y‖ ≤ C:=fun y=>by
       by_cases hy:y∈B
       · dsimp only[m];rw[indicator_of_mem hy,norm_real,Real.norm_of_nonneg (div_nonneg (z0t _).le (z0t _).le),div_eq_mul_inv]
         refine (mul_le_mul (z5K _) ?_ (inv_nonneg.mpr (z0t _).le) zero_le_one).trans_eq (one_mul C)
         have q1:0 < C⁻¹ := inv_pos.mpr (sq_pos_of_pos (o2p _));simpa[C] using inv_anti₀ q1
           (z67 (Nat.cast_nonneg N) (by simpa[B,dist_zero_right] using hy))
       · simp[m,hy];exact sq_nonneg _
     have j:Measurable (B.indicator (1:E2→ℂ)):=measurable_one.indicator w
     have n:∀ y,‖B.indicator (1:E2→ℂ) y‖ ≤ 1:=fun y=>by
       by_cases h:y∈B<;>simp[h]
     let q5:=z0K (α := XE) (μ := volume) (j.comp measurable_snd) zero_le_one (fun p=>n p.2)
     have d:0≤C:=sq_nonneg _;let U:=z0K (α := XE) (μ := volume) (a.comp measurable_snd) d (fun p=>E p.2)
     have Q:∀ᵐ p:XE,(refWLp:E2→ℂ) p.2=((refW p.2:ℝ):ℂ) :=(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually z1z.coeFn_toLp
     have F:q5 (z0e (z9 1 s one_ne_zero hs)⁻¹ (z0e (z5 1 0 f01.symm (-(s*c))) (z7 u refWLp))) =
         z5J s•U (z7 u refWLp):=Lp.ext<|by
       filter_upwards [z0c (j.comp measurable_snd) zero_le_one _ _,l (z7 u refWLp),hqτ.tendsto_ae.eventually (zi u refWLp),hqτ.tendsto_ae.eventually Q,Lp.coeFn_smul (z5J s) (U (z7 u refWLp)),z0c (a.comp measurable_snd) d _ _,zi u refWLp,Q] with p a1 a2 a3 a4 a5 a6 a7 a8;rw[a1,a2,a5,Pi.smul_apply,smul_eq_mul,a6,a7,a8];erw [a3,a4]
       by_cases hy:p.2∈B
       · dsimp only[Function.comp_apply];rw[indicator_of_mem hy (1:E2→ℂ),Pi.one_apply,one_mul,show m p.2=(((refW (τ p.2)/refW p.2:ℝ):ℂ)) from indicator_of_mem hy _,ofReal_div]
         have O:((refW p.2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (z0t _).ne';field_simp [O]
       · simp[m,hy]
     have A:=congrArg P F;rw[z43 o q j zero_le_one n,q,q,map_smul,z43 o q a d E] at A
     have t:z5J s≠0:=by
       unfold z5J
       refine mul_ne_zero (mul_ne_zero (by split_ifs<;>norm_num)
         (Complex.ofReal_ne_zero.mpr (z3j hs).ne')) (Complex.exp_ne_zero _)
     filter_upwards [Filter.eventually_iff.mp (Lp.ext_iff.mp A),z0c (j.comp measurable_snd) zero_le_one _ _,l (P (z7 u refWLp)),hqτ.tendsto_ae.eventually r,Lp.coeFn_smul (z5J s) (U (P (z7 u refWLp))),z0c (a.comp measurable_snd) d _ _,r]
       with p e1 a1 a2 a3 a4 a5 a6 hpN
     have hy:p.2∈B:=by simpa[B,dist_zero_right] using hpN
     rw[a1,a2,a4,Pi.smul_apply,smul_eq_mul,a5,a6] at e1;erw [a3] at e1;dsimp only[Function.comp_apply] at e1;rw[indicator_of_mem hy (1:E2→ℂ),Pi.one_apply,one_mul,show m p.2=(((refW (τ p.2)/refW p.2:ℝ):ℂ)) from indicator_of_mem hy _,ofReal_div] at e1;have q4:=mul_left_cancel₀ t e1;have hrw:((refW (τ p.2):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (z0t _).ne';dsimp only[K];push_cast;apply mul_left_cancel₀ hrw
     rw[←mul_assoc,mul_inv_cancel₀ hrw,one_mul,q4,div_eq_mul_inv,mul_assoc]
   filter_upwards [ae_all_iff.mpr q6] with p hp;obtain⟨N,R⟩:=exists_nat_ge ‖p.2‖;simpa only[hτ] using hp N R
 have k:(P (z7 u refWLp):XE→ℂ) =ᵐ[volume]
     fun p=>v0 p.1*((refW p.2:ℝ):ℂ):=by
   filter_upwards [r,q3] with p a1 a2;have hrw:((refW p.2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (z0t _).ne';rw[a1,←a2];dsimp only[K];rw[ofReal_inv,mul_right_comm,inv_mul_cancel₀ hrw,one_mul]
 have q2 : ∫⁻ y:E2,‖((refW y:ℝ):ℂ)‖ₑ ^ 2=ofReal (‖refWLp‖ ^ 2):=by
   rw[z14 refWLp];exact lintegral_congr_ae (z1z.coeFn_toLp.mono fun y hy=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hy.symm)
 have e:(∫⁻ x:ℝ,‖v0 x‖ₑ ^ 2)*ofReal (‖refWLp‖ ^ 2) < ⊤ := by
   rw[←lintegral_mul_const _ (J.enorm.pow_const 2)];have q0:Measurable (fun y:E2=>‖((refW y:ℝ):ℂ)‖ₑ ^ 2) :=(continuous_ofReal.comp z2G).measurable.enorm.pow_const 2
   have H:∀ x:ℝ,‖v0 x‖ₑ ^ 2*ofReal (‖refWLp‖ ^ 2) =
       ∫⁻ y:E2,‖v0 x*((refW y:ℝ):ℂ)‖ₑ ^ 2:=fun x=>by
     rw[←q2,←lintegral_const_mul _ q0];exact lintegral_congr fun y=>by rw[enorm_mul,mul_pow]
   simp_rw[H];rw[←lintegral_prod (fun p:ℝ×E2=>‖v0 p.1*((refW p.2:ℝ):ℂ)‖ₑ ^ 2) (((J.comp measurable_fst).mul ((continuous_ofReal.comp z2G).measurable.comp measurable_snd)).enorm.pow_const 2).aemeasurable]
   change ∫⁻ p:XE,‖v0 p.1*((refW p.2:ℝ):ℂ)‖ₑ ^ 2 < ⊤;rw[←lintegral_congr_ae (k.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp),←z14]
   exact ENNReal.ofReal_lt_top
 have b:MemLp v0 2 volume:=z3h J.aestronglyMeasurable<|by
   by_contra h;rw[not_lt,top_le_iff] at h;rw[h,ENNReal.top_mul (ofReal_pos.mpr (sq_pos_of_pos z3l)).ne'] at e;exact lt_irrefl _ e
 refine⟨b.toLp v0,Lp.ext ?_⟩
 filter_upwards [k,zi (b.toLp v0) refWLp,(Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually b.coeFn_toLp,(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually z1z.coeFn_toLp]
   with p a1 a2 a3 a4
 have G:((b.toLp v0:L2E ℝ):ℝ→ℂ) p.1=v0 p.1:=a3;have V:(refWLp:E2→ℂ) p.2=((refW p.2:ℝ):ℂ):=a4;rw[a1,a2,G,V]
lemma z5y (w:L2E E2) : ∃(mN:ℕ→E2→ℂ) (hm:∀ N,Measurable (mN N)) (CN:ℕ→ℝ) (hC:∀ N,0≤CN N)
     (hb:∀ N y,‖mN N y‖ ≤ CN N),
     Tendsto (fun N=>‖z0K (hm N) (hC N) (hb N) refWLp-w‖) atTop (nhds 0):=by
 obtain⟨w0,Y,a⟩:=Lp.aestronglyMeasurable w
 let mN:ℕ→E2→ℂ:=fun N y =>
   ({y:E2 | ‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)}).indicator
     (fun y=>w0 y*(((refW y)⁻¹ : ℝ):ℂ)) y
 have b:∀ N:ℕ,MeasurableSet {y:E2 | ‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)}:=fun N => (isClosed_le continuous_norm continuous_const).measurableSet.inter
     (measurableSet_le Y.measurable.norm measurable_const)
 have j:∀ N,Measurable (mN N):=fun N => (Y.measurable.mul (continuous_ofReal.comp (z2G.inv₀ fun y=>(z0t y).ne')).measurable).indicator (b N)
 have q:∀ N y,‖mN N y‖ ≤ (N:ℝ)*(1+(N:ℝ)^2)^2:=fun N y=>by
   by_cases h:‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)
   · have hm:y∈{z:E2 | ‖z‖ ≤ (N:ℝ)∧‖w0 z‖ ≤ (N:ℝ)}:=h
     dsimp only[mN];rw[indicator_of_mem hm,norm_mul,norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (z0t y).le)]
     have d:(refW y)⁻¹ ≤ (1+(N:ℝ)^2)^2:=by
       simpa using inv_anti₀ (inv_pos.mpr (sq_pos_of_pos (o2p _)))
         (z67 (Nat.cast_nonneg N) h.1)
     exact mul_le_mul h.2 d (inv_nonneg.mpr (z0t y).le) (Nat.cast_nonneg N)
   · dsimp only[mN];rw[indicator_of_notMem (show y∉{z:E2 | ‖z‖ ≤ (N:ℝ)∧‖w0 z‖ ≤ (N:ℝ)} from h),norm_zero];exact mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
 have Q:∀ N:ℕ,0≤(N:ℝ)*(1+(N:ℝ)^2)^2:=fun N=>mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
 let g:ℕ → L2E E2:=fun N=>z0K (j N) (Q N) (q N) refWLp
 have J:∀ N,∀ᵐ y:E2,((g N-w:L2E E2):E2→ℂ) y =
     ({y:E2 | ‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)})ᶜ.indicator (fun y => -w0 y) y:=fun N=>by
   filter_upwards [Lp.coeFn_sub (g N) w,z0c (j N) (Q N) (q N) refWLp,z1z.coeFn_toLp,a] with y a1 a2 a3 a4;rw[a1,Pi.sub_apply,a2,show (refWLp:E2→ℂ) y=((refW y:ℝ):ℂ) from a3,a4]
   by_cases h:‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)
   · have hm:y∈{z:E2 | ‖z‖ ≤ (N:ℝ)∧‖w0 z‖ ≤ (N:ℝ)}:=h
     have k:y∉({z:E2 | ‖z‖ ≤ (N:ℝ)∧‖w0 z‖ ≤ (N:ℝ)})ᶜ := fun hc=>hc hm
     dsimp only[mN];rw[indicator_of_mem hm,indicator_of_notMem k,mul_assoc,← ofReal_mul,inv_mul_cancel₀ (z0t y).ne',ofReal_one,mul_one,sub_self]
   · simp[mN,h]
 have e:=tendsto_lintegral_of_dominated_convergence (μ := (volume:Measure E2))
   (F:=fun N y=>‖({y:E2 | ‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)})ᶜ.indicator (fun y => -w0 y) y‖ₑ ^ 2)
   (f:=fun _=>0) (fun y=>‖w0 y‖ₑ ^ 2)
   (fun N=>(Y.measurable.neg.indicator (b N).compl).enorm.pow_const 2)
   (fun N=>Eventually.of_forall fun y=>by
     by_cases h:‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)<;>simp[h])
   (by rw[lintegral_congr_ae (a.mono fun y hy=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hy.symm),← z14];exact ofReal_ne_top)
   (Eventually.of_forall fun y=>tendsto_const_nhds.congr'<|by
     filter_upwards [Filter.eventually_ge_atTop ⌈max ‖y‖ ‖w0 y‖⌉₊] with N hN;have c:max ‖y‖ ‖w0 y‖ ≤ (N:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr hN);have h:‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ) :=⟨(le_max_left _ _).trans c,(le_max_right _ _).trans c⟩
     simp[h])
 simp only[lintegral_zero] at e
 have l:∀ N,‖g N-w‖ ^ 2=(∫⁻ y:E2,‖({y:E2 | ‖y‖ ≤ (N:ℝ)∧‖w0 y‖ ≤ (N:ℝ)})ᶜ.indicator
       (fun y => -w0 y) y‖ₑ ^ 2).toReal:=fun N=>by
   rw[←lintegral_congr_ae ((J N).mono fun y hy=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hy),← z14,ENNReal.toReal_ofReal (sq_nonneg _)]
 refine⟨mN,j,_,Q,q, ?_⟩
 have n:Tendsto (fun N=>‖g N-w‖ ^ 2) atTop (nhds 0):=by
   have:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp e;simp only[Function.comp_def,←l,ENNReal.toReal_zero] at this;exact this
 have m:=(Real.continuous_sqrt.tendsto 0).comp n;simp only[Function.comp_def,Real.sqrt_zero,sqrt_sq (norm_nonneg _)] at m;exact m
lemma z69 {P:L2E XE →L[ℂ] L2E XE}
   (Y:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
   (Q:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f)) :
   ∃ P0:L2E ℝ →L[ℂ] L2E ℝ,(∀ u1 u2,@inner ℂ (L2E ℝ) _ (P0 u1) u2=@inner ℂ (L2E ℝ) _ u1 (P0 u2)) ∧ ∀(u:L2E ℝ) (w:L2E E2),P (z7 u w)=z7 (P0 u) w:=by
 let a:L2E ℝ → L2E ℝ:=fun u=>(z4i Y Q u).choose
 have q:∀ u,P (z7 u refWLp)=z7 (a u) refWLp :=fun u=>(z4i Y Q u).choose_spec
 have e:∀ u1 u2:L2E ℝ,z7 u1 refWLp=z7 u2 refWLp→u1=u2 :=
   fun u1 u2 h=>sub_eq_zero.mp<|norm_eq_zero.mp<|mul_right_cancel₀ z3l.ne'<|by
     rw[zero_mul,←z1m,show z7 (u1-u2) refWLp =
       z7 u1 refWLp-z7 u2 refWLp by
       rw[sub_eq_add_neg,z1q,(neg_one_smul ℂ u2).symm,z1h,neg_one_smul,←sub_eq_add_neg],h,sub_self,norm_zero]
 let P0:L2E ℝ →L[ℂ] L2E ℝ:=LinearMap.mkContinuous
   { toFun:=a
     map_add':=fun u1 u2=>e _ _<|by
       rw[←q (u1+u2),z1q,map_add,q u1,q u2,z1q]
     map_smul':=fun c u=>e _ _<|by
       dsimp only[RingHom.id_apply];rw[←q (c•u),z1h,map_smul,q u,z1h] }
   ‖P‖ fun u=>le_of_mul_le_mul_right (a0:=z3l)<|by
     dsimp only[LinearMap.coe_mk,AddHom.coe_mk];rw[←z1m,←q u,mul_assoc,←z1m];exact P.le_opNorm _
 have k:∀ u1 u2,@inner ℂ (L2E ℝ) _ (P0 u1) u2=@inner ℂ (L2E ℝ) _ u1 (P0 u2) :=fun u1 u2=>mul_right_cancel₀ (b:=@inner ℂ (L2E E2) _ refWLp refWLp)
     (inner_self_ne_zero.mpr (norm_pos_iff.mp z3l))<|by
       change @inner ℂ (L2E ℝ) _ (a u1) u2 * @inner ℂ (L2E E2) _ refWLp refWLp = @inner ℂ (L2E ℝ) _ u1 (a u2) * @inner ℂ (L2E E2) _ refWLp refWLp;rw[←z4u,←z4u,←q u1,←q u2,Y]
 refine⟨P0,k,fun u w => ?_⟩
 obtain⟨mN,y,CN,d,j,m⟩:=z5y w;let J:ℕ → L2E E2:=fun N=>z0K (y N) (d N) (j N) refWLp
 have l:∀ N,P (z7 u (J N))=z7 (P0 u) (J N):=fun N=>by
   have o:∀ v:L2E ℝ,z7 v (J N) = z0K ((y N).comp measurable_snd) (d N) (fun p=>j N p.2)
         (z7 v refWLp):=fun v=>Lp.ext<|by
     filter_upwards [zi v (J N),(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (z0c (y N) (d N) (j N) refWLp),z0c ((y N).comp measurable_snd) (d N) (fun p=>j N p.2) (z7 v refWLp),zi v refWLp] with p a1 a2 a3 a4
     have r:(J N:E2→ℂ) p.2=mN N p.2*(refWLp:E2→ℂ) p.2:=a2;rw[a1,r,a3,a4];dsimp only[Function.comp_apply];ring
   rw[o u,z43 Y Q (y N) (d N) (j N),
     q u,show a u=P0 u from rfl,←o (P0 u)]
 refine sub_eq_zero.mp<|norm_eq_zero.mp<|le_antisymm ?_ (norm_nonneg _)
 have n:Tendsto (fun N=>(‖P‖ + ‖P0‖)*‖u‖ * ‖J N-w‖) atTop (nhds 0):=by
   simpa only[mul_zero] using m.const_mul ((‖P‖ + ‖P0‖)*‖u‖)
 refine ge_of_tendsto n
   (Eventually.of_forall fun N => ?_)
 have s:P (z7 u w)-z7 (P0 u) w = z7 (P0 u) (J N-w)-P (z7 u (J N-w)):=by
   rw[z3k,z3k,map_sub,l N];abel
 rw[s]
 calc ‖z7 (P0 u) (J N-w)-P (z7 u (J N-w))‖
     ≤ ‖z7 (P0 u) (J N-w)‖ + ‖P (z7 u (J N-w))‖ := norm_sub_le _ _
   _≤‖P0‖ * ‖u‖ * ‖J N-w‖ + ‖P‖ * (‖u‖ * ‖J N-w‖):=by
       rw[z1m];exact add_le_add
         (mul_le_mul_of_nonneg_right (P0.le_opNorm u) (norm_nonneg _))
         ((P.le_opNorm _).trans (by rw[z1m]))
   _=(‖P‖ + ‖P0‖)*‖u‖ * ‖J N-w‖ := by ring
lemma z4v (G:L2E XE) : ∀ᵐ y:E2,MemLp (fun x:ℝ=>(G:XE→ℂ) (x,y)) 2 volume:=by
 obtain⟨g0,q,J⟩:=Lp.aestronglyMeasurable G
 have j : ∫⁻ y:E2, ∫⁻ x:ℝ,‖g0 (x,y)‖ₑ ^ 2 < ⊤ := by
  rw[←lintegral_prod_symm _ (q.measurable.enorm.pow_const 2).aemeasurable];change ∫⁻ p:XE,‖g0 p‖ₑ ^ 2 < ⊤;rw[←lintegral_congr_ae (J.mono fun p hp=>congrArg (fun z:ℂ=>‖z‖ₑ ^ 2) hp),←z14]
  exact ENNReal.ofReal_lt_top
 filter_upwards [ae_lt_top (q.measurable.enorm.pow_const 2).lintegral_prod_left' j.ne,ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually J)]
  with y hlt hae
 exact (z3h (q.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hlt).ae_eq (hae.mono fun _ h=>h.symm)
lemma z5L {P:L2E XE →L[ℂ] L2E XE}
  (hsym:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
  {P0:L2E ℝ →L[ℂ] L2E ℝ}
  (a:∀ u1 u2,@inner ℂ (L2E ℝ) _ (P0 u1) u2=@inner ℂ (L2E ℝ) _ u1 (P0 u2))
  (n:∀ u w,P (z7 u w)=z7 (P0 u) w) (F:L2E XE) :
  ∀ᵐ y:E2,∃ hF:MemLp (fun x:ℝ=>(F:XE→ℂ) (x,y)) 2 volume,∀ᵐ x:ℝ,(P F:XE→ℂ) (x,y)=(P0 (hF.toLp _):ℝ→ℂ) x:=by
 have E:∀ v:L2E ℝ,∀ᵐ y:E2,∀(hF:MemLp (fun x:ℝ=>(F:XE→ℂ) (x,y)) 2 volume)
    (hPF:MemLp (fun x:ℝ=>(P F:XE→ℂ) (x,y)) 2 volume),
    @inner ℂ (L2E ℝ) _ v (hPF.toLp _-P0 (hF.toLp _))=0:=fun v=>by
  let g:XE→ℂ:=fun p =>
   @inner ℂ ℂ _ ((z7 v refWLp:XE→ℂ) p) ((P F:XE→ℂ) p) - @inner ℂ ℂ _ ((z7 (P0 v) refWLp:XE→ℂ) p) ((F:XE→ℂ) p)
  have A:Integrable g (volume.prod volume) :=(L2.integrable_inner (z7 v refWLp) (P F)).sub
    (L2.integrable_inner (z7 (P0 v) refWLp) F)
  have J:Integrable (fun q:E2×ℝ=>g q.swap) (volume.prod volume) :=(measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr A
  have K:(fun y:E2 => ∫ x:ℝ,g (x,y)) =ᵐ[volume] 0 :=
   z24 J.integral_prod_left (Eventually.of_forall fun t=>by
    have C:Measurable (fun y:E2=>eChar (@inner ℝ E2 _ y (-t))) :=zk.measurable.comp (continuous_id.inner continuous_const).measurable
    let wt:L2E E2:=z0K C zero_le_one (fun _=>(z0v _).le) refWLp
    have o:Integrable (fun q:E2×ℝ=>eChar (@inner ℝ E2 _ q.1 t)*g q.swap)
      (volume.prod volume) :=
     J.norm.mono' (((zk.measurable.comp (continuous_id.inner continuous_const).measurable).comp measurable_fst).aestronglyMeasurable.mul J.aestronglyMeasurable)
      (Eventually.of_forall fun q=>by simp[z0v])
    have M : ∫ y:E2,eChar (@inner ℝ E2 _ y t) * ∫ x:ℝ,g (x,y) = ∫ p:XE,eChar (@inner ℝ E2 _ p.2 t)*g p :=((integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)).trans (integral_prod _ o).symm).trans
      ((measurePreserving_swap (μ := (volume:Measure E2)) (ν := (volume:Measure ℝ))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding _)
    have c:@inner ℂ (L2E XE) _ (z7 v wt) (P F) -
      @inner ℂ (L2E XE) _ (z7 (P0 v) wt) F=0:=by
     rw[←hsym (z7 v wt) F,n,sub_self]
    rw[M,←c,L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (z7 v wt) (P F)) (L2.integrable_inner (z7 (P0 v) wt) F)];refine integral_congr_ae ?_
    filter_upwards [zi v refWLp,zi (P0 v) refWLp,zi v wt,zi (P0 v) wt,(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (z0c C zero_le_one _ refWLp)] with p a1 a2 a3 a4 a5
    have z:(starRingEnd ℂ) (eChar (@inner ℝ E2 _ p.2 (-t))) = eChar (@inner ℝ E2 _ p.2 t):=by
     rw[inner_neg_right,z6l,starRingEnd_self_apply]
    have r:(wt:E2→ℂ) p.2=eChar (@inner ℝ E2 _ p.2 (-t))*(refWLp:E2→ℂ) p.2:=a5
    simp only[g,RCLike.inner_apply,a1,a2,a3,a4,r,map_mul,z];ring)
  have j:∀{Q:XE→Prop},(∀ᵐ p:XE,Q p)→∀ᵐ y:E2,∀ᵐ x:ℝ,Q (x,y) :=fun h=>ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually h)
  filter_upwards [K,z1z.coeFn_toLp,j (zi v refWLp),j (zi (P0 v) refWLp)] with y (hy : ∫ x:ℝ,g (x,y)=0) hw a1 a2 hF hPF
  have l : ∫ x:ℝ,g (x,y)=((refW y:ℝ):ℂ) *
    (@inner ℂ (L2E ℝ) _ v (hPF.toLp _) - @inner ℂ (L2E ℝ) _ (P0 v) (hF.toLp _)):=by
   rw[L2.inner_def,L2.inner_def,←integral_sub (L2.integrable_inner v (hPF.toLp _)) (L2.integrable_inner (P0 v) (hF.toLp _)),←integral_const_mul];refine integral_congr_ae ?_
   filter_upwards [a1,a2,hF.coeFn_toLp,hPF.coeFn_toLp] with x b1 b2 b3 b4;have hw':(refWLp:E2→ℂ) y=((refW y:ℝ):ℂ):=hw;simp only[g,RCLike.inner_apply,b1,b2,hw',b3,b4,map_mul,Complex.conj_ofReal];ring
  rw[l] at hy;have G:=(mul_eq_zero.mp hy).resolve_left (Complex.ofReal_ne_zero.mpr (z0t y).ne');rw[inner_sub_right,←a v (hF.toLp _),G]
 have Y:MemLp (fun x:ℝ=>(((1+x^2)⁻¹ : ℝ):ℂ)) 2 volume :=z3h (continuous_ofReal.comp ((continuous_const.add (continuous_id.pow 2)).inv₀ fun x=>(o2p x).ne')).aestronglyMeasurable <|
   lt_of_le_of_lt (lintegral_mono fun x=>by
    have B:0 < (1+x^2)⁻¹ := inv_pos.mpr (o2p x)
    have H:(1+x^2)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    rw[←ofReal_norm,norm_real,Real.norm_of_nonneg B.le,←ENNReal.ofReal_pow B.le]
    exact ofReal_le_ofReal (by nlinarith))
   ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t=>inv_nonneg.mpr (o2p t).le)).mp integrable_inv_one_add_sq.hasFiniteIntegral)
 let w0:L2E ℝ:=Y.toLp _;filter_upwards [z4v F,z4v (P F),ae_all_iff.mpr fun q : ℚ => E (z0G (-(q:ℝ)) w0)] with y hF hPF hall
 refine⟨hF, ?_⟩
 set d:L2E ℝ:=hPF.toLp _-P0 (hF.toLp _)
 have b:Integrable (fun x:ℝ=>@inner ℂ ℂ _ ((w0:ℝ→ℂ) x) ((d:ℝ→ℂ) x)) volume :=L2.integrable_inner w0 d
 have e:Continuous (fun t:ℝ => ∫ x:ℝ,eChar (@inner ℝ ℝ _ x t) * @inner ℂ ℂ _ ((w0:ℝ→ℂ) x) ((d:ℝ→ℂ) x)) :=continuous_of_dominated (fun _=>(zk.comp (continuous_id.inner continuous_const)).aestronglyMeasurable.mul b.aestronglyMeasurable)
   (fun _=>Eventually.of_forall fun x=>by simp[z0v]) b.norm
   (Eventually.of_forall fun _=>(zk.comp (continuous_const.inner continuous_id)).mul continuous_const)
 have s:∀ q : ℚ, ∫ x:ℝ,eChar (@inner ℝ ℝ _ x (q:ℝ)) *
   @inner ℂ ℂ _ ((w0:ℝ→ℂ) x) ((d:ℝ→ℂ) x)=0:=fun q=>by
  rw[←hall q hF hPF,L2.inner_def];refine integral_congr_ae ((z4F (-(q:ℝ)) w0).mono fun x hx => ?_)
  have D:(starRingEnd ℂ) (eChar (-(q:ℝ)*x))=eChar (@inner ℝ ℝ _ x (q:ℝ)):=by
   rw[neg_mul,z6l,starRingEnd_self_apply];simp[RCLike.inner_apply]
  simp only[RCLike.inner_apply,hx,map_mul,D];ring
 have m:∀ t:ℝ, ∫ x:ℝ,eChar (@inner ℝ ℝ _ x t) * @inner ℂ ℂ _ ((w0:ℝ→ℂ) x) ((d:ℝ→ℂ) x)=0:=fun t => isClosed_iff_clusterPt.mp (isClosed_eq e continuous_const) t <| (mem_closure_iff_clusterPt.mp (Rat.isDenseEmbedding_coe_real.dense t)).mono
    (Filter.principal_mono.mpr (by rintro _ ⟨q,rfl⟩;exact s q))
 have k:=z24 b (Eventually.of_forall m)
 have N:d=0:=Lp.ext<|by
  filter_upwards [k,Y.coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume:Measure ℝ)] with x hx hw hz;change @inner ℂ ℂ _ ((w0:ℝ→ℂ) x) ((d:ℝ→ℂ) x)=0 at hx;simp only[RCLike.inner_apply] at hx;have hw':(w0:ℝ→ℂ) x=(((1+x^2)⁻¹ : ℝ):ℂ):=hw;rw[hw',Complex.conj_ofReal,mul_comm] at hx
  rw[hz];exact (mul_eq_zero.mp hx).resolve_left
   (Complex.ofReal_ne_zero.mpr (inv_ne_zero (o2p _).ne'))
 filter_upwards [hPF.coeFn_toLp] with x hx;rw[←hx,sub_eq_zero.mp N]
def z2o {r:ℝ}(hr:r≠0):L2E ℝ →ₗᵢ[ℂ] L2E ℝ :=z06 (z0b (pow_ne_zero 3 hr)) 0
lemma z4G {r:ℝ}(hr:r≠0) (u:L2E ℝ) : ∀ᵐ x:ℝ,(z2o hr u:ℝ→ℂ) x=((wt32 r:ℝ):ℂ)*(u:ℝ→ℂ) (r^3*x):=by
 have q:sqrt |r^3| = wt32 r:=by
  rw[abs_pow,←z5g r,sqrt_sq (z3j hr).le]
 filter_upwards [z1w (z0b (pow_ne_zero 3 hr)) 0 u] with x hx;change (z06 _ _ u:ℝ→ℂ) x=_;simpa only[z42,q,zs,add_zero] using hx
lemma z3m {r:ℝ}(hr:r≠0) : QuasiMeasurePreserving (fun x:ℝ=>r^3*x) volume volume:=by
 simpa[zs] using z8 (z0b (pow_ne_zero 3 hr)) 0
lemma z3L {r:ℝ}(hr:r≠0) (β : ℝ) (u:L2E ℝ) : z2o (inv_ne_zero hr) (z0G β (z2o hr u))=z0G (β * (r^3)⁻¹) u:=Lp.ext<|by
 filter_upwards [z4G (inv_ne_zero hr) (z0G β (z2o hr u)),(z3m (inv_ne_zero hr)).tendsto_ae.eventually (z4F β (z2o hr u)),(z3m (inv_ne_zero hr)).tendsto_ae.eventually (z4G hr u),z4F (β * (r^3)⁻¹) u] with x a1 a2 a3 a4;have a2':(z0G β (z2o hr u):ℝ→ℂ) ((r⁻¹)^3*x)=_:=a2;have a3':(z2o hr u:ℝ→ℂ) ((r⁻¹)^3*x)=_:=a3
 have hw:wt32 r⁻¹ * wt32 r=1:=by rw[←z6I,inv_mul_cancel₀ hr];simp[wt32]
 rw[a1,a2',a3',a4,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero 3 hr)]
 have h1:(((wt32 r⁻¹ : ℝ):ℂ)*((wt32 r:ℝ):ℂ))=1:=by
  rw[←ofReal_mul,hw,ofReal_one]
 rw[show β * ((r^3)⁻¹ * x) = β * (r^3)⁻¹ * x by ring]
 linear_combination eChar (β * (r^3)⁻¹ * x)*(u:ℝ→ℂ) x*h1
lemma z37 {P:L2E XE →L[ℂ] L2E XE}
  (Q:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f))
  {P0:L2E ℝ →L[ℂ] L2E ℝ}(b:∀ u w,P (z7 u w)=z7 (P0 u) w)
  {r:ℝ}(hr:r≠0) (u:L2E ℝ) :
  P0 (z2o hr u)=z2o hr (P0 u):=by
 have q:=inv_ne_zero hr;have m:=pow_ne_zero 3 hr
 have d:r^3*1-0*0≠0:=by simpa using m
 let A:=z0N (r^3) 0 0 1 d;let c:ℂ:=Complex.exp ((3:ℂ)*Complex.I*((log |r⁻¹| : ℝ):ℂ));let wr:L2E E2:=c•z06 A 0 refWLp
 have j:0 < ‖wr‖ := by
  rw[norm_smul,show ‖c‖=1 by
   dsimp only[c];rw[show (3:ℂ)*Complex.I*((log |r⁻¹| : ℝ):ℂ) =
    (((3*log |r⁻¹| : ℝ):ℂ)*Complex.I) by push_cast;ring,
    norm_exp_ofReal_mul_I],one_mul,LinearIsometry.norm_map]
  exact z3l
 have J:∀ v:L2E ℝ,z0e (z9 r⁻¹ (r⁻¹ ^ 2)⁻¹ q (inv_ne_zero (pow_ne_zero 2 q)))⁻¹
    (z7 v refWLp)=z7 (z2o hr v) wr:=fun v=>Lp.ext<|by
  have x:QuasiMeasurePreserving (fun p:XE=>(r^3*p.1,A p.2)) volume volume :=
   z0F (z3m hr) (by simpa using z8 A 0)
  have t:∀ y:E2,A y=z0k (r^3*y 0) (y 1):=fun y=>by
   ext i;fin_cases i<;>simp[A,z0N,z1a,z1u]
  have e:sqrt |LinearMap.det A.toLinearMap| = wt32 r:=by
   rw[(z0x (r^3) 0 0 1 d).1,mul_one,mul_zero,sub_zero,abs_pow,←z5g r,sqrt_sq (z3j hr).le]
  filter_upwards [z7e q (z7 v refWLp),x.tendsto_ae.eventually (zi v refWLp),zi (z2o hr v) wr,(Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually (z4G hr v),(Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := (volume:Measure E2))).tendsto_ae.eventually ((Lp.coeFn_smul c (z06 A 0 refWLp)).and (z1w A 0 refWLp))]
   with p a1 a2 a3 a4 ⟨a5,a6⟩
  have a:(z7 v refWLp:XE→ℂ) (r^3*p.1,A p.2)=_:=a2;have k:(z2o hr v:ℝ→ℂ) p.1=_:=a4;have n:(wr:E2→ℂ) p.2=(c•(z06 A 0 refWLp:E2→ℂ)) p.2:=a5;have Y:(z06 A 0 refWLp:E2→ℂ) p.2=_:=a6
  have s:(z0e (z9 r⁻¹ (r⁻¹ ^ 2)⁻¹ q (inv_ne_zero (pow_ne_zero 2 q)))⁻¹ (z7 v refWLp):XE→ℂ) p=((|r| ^ 3:ℝ):ℂ)*c*(z7 v refWLp:XE→ℂ) (r^3*p.1,z0k (r^3*p.2 0) (p.2 1)):=by simpa only[c,inv_pow,inv_inv,abs_inv] using a1
  rw[t] at a Y;rw[e,add_zero] at Y
  have o:((|r| ^ 3:ℝ):ℂ)=((wt32 r:ℝ):ℂ)*((wt32 r:ℝ):ℂ):=by
   rw[←ofReal_mul,←sq,z5g]
  simp only[s,a,a3,k,n,Pi.smul_apply,smul_eq_mul,Y,o];ring
 have l:z7 (P0 (z2o hr u)) wr=z7 (z2o hr (P0 u)) wr:=by
  rw[←b,←J u,Q,b,J (P0 u)]
 refine sub_eq_zero.mp<|norm_eq_zero.mp<|mul_right_cancel₀ j.ne' ?_
 rw[zero_mul,←z1m,show z7 (P0 (z2o hr u)-z2o hr (P0 u)) wr =
  z7 (P0 (z2o hr u)) wr-z7 (z2o hr (P0 u)) wr by
  rw[sub_eq_add_neg,z1q,(neg_one_smul ℂ (z2o hr (P0 u))).symm,z1h,neg_one_smul,←sub_eq_add_neg],l,sub_self,norm_zero]
lemma z5i {P:L2E XE →L[ℂ] L2E XE}
   (hsym:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
   (j:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f))
   {P0:L2E ℝ →L[ℂ] L2E ℝ}
   (d:∀ u1 u2,@inner ℂ (L2E ℝ) _ (P0 u1) u2=@inner ℂ (L2E ℝ) _ u1 (P0 u2))
   (Y:∀ u w,P (z7 u w)=z7 (P0 u) w) (u:L2E ℝ) :
   ∀ᵐ γ : ℝ,P0 (z0G γ u)=z0G γ (P0 u):=by
 let z:SL3:=z5 0 1 f01 (-1);let F:L2E XE:=z0e z (z7 u refWLp)
 have E:P F=z0e z (z7 (P0 u) refWLp):=by dsimp only[F];rw[j,Y]
 have J:∀ v:L2E ℝ,∀ᵐ y:E2,∀ h:y 1≠0∧y 1+y 0≠0,∀ᵐ x:ℝ,(z0e z (z7 v refWLp):XE→ℂ) (x,y) = (((chi12 (y 1/(y 1+y 0))*((refW (z0k (y 0) (y 1+y 0)):ℝ):ℂ)) • z0G (y 1^2/(y 1+y 0))
            (z2o (div_ne_zero h.1 h.2) v):L2E ℝ):ℝ→ℂ) x:=fun v=>by
   have o:∀{Q:XE→Prop},(∀ᵐ p:XE,Q p)→∀ᵐ y:E2,∀ᵐ x:ℝ,Q (x,y) :=fun h=>ae_ae_of_ae_prod
       (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually h)
   let B:=z0N 1 0 1 1 (by norm_num)
   have K:∀ y:E2,B y=z0k (y 0) (y 1+y 0):=fun y=>by
     ext i;fin_cases i<;>(simp[B,z0N,z1a,z1u];first | done | rfl | ring)
   have G:∀ᵐ y:E2,(refWLp:E2→ℂ) (z0k (y 0) (y 1+y 0)) = ((refW (z0k (y 0) (y 1+y 0)):ℝ):ℂ):=by
     filter_upwards [(z8 B 0).tendsto_ae.eventually z1z.coeFn_toLp] with y hy;have hy':(refWLp:E2→ℂ) (B y+0)=((refW (B y+0):ℝ):ℂ):=hy
     rwa [add_zero,K] at hy'
   have D:∀ᵐ y:E2,y 1≠0∧y 1+y 0≠0→∀ᵐ x:ℝ,(z7 v refWLp:XE→ℂ) ((y 1/(y 1+y 0))^3*x,z0k (y 0) (y 1+y 0)) = (v:ℝ→ℂ) ((y 1/(y 1+y 0))^3*x) *
           (refWLp:E2→ℂ) (z0k (y 0) (y 1+y 0)):=by
     obtain⟨T,hsub,_hTm,A⟩:=exists_measurable_superset_of_null (ae_iff.mp (zi v refWLp))
     have h0:∀ᵐ y:E2,∀ᵐ x:ℝ,(x,z0k (y 0) (y 1+y 0))∉T:=by
       filter_upwards [(z8 B 0).tendsto_ae.eventually (o (compl_mem_ae_iff.mpr A))]
         with y hy;have hy':∀ᵐ x:ℝ,(x,B y+0)∉T:=hy;rwa [add_zero,K] at hy'
     filter_upwards [h0] with y hy ⟨h1,r⟩;filter_upwards [(z3m (div_ne_zero h1 r)).tendsto_ae.eventually hy] with x hx;exact Classical.not_not.mp fun hn=>hx (hsub hn)
   filter_upwards [o (z66 1 (z7 v refWLp)),D,G]
     with y a1 a2 a3 ⟨hy,hy'⟩
   have hr:y 1/(y 1+y 0)≠0:=div_ne_zero hy hy'
   set c:ℂ:=chi12 (y 1/(y 1+y 0))*((refW (z0k (y 0) (y 1+y 0)):ℝ):ℂ)
   set β : ℝ:=y 1^2/(y 1+y 0)
   filter_upwards [a1,a2 ⟨hy,hy'⟩,Lp.coeFn_smul c (z0G β (z2o hr v)),z4F β (z2o hr v),z4G hr v] with x b1 b2 b3 b4 b5
   have h1:=b1 ⟨hy,by simpa using hy'⟩
   simp only[one_mul] at h1
   rw[h1,b2,a3,b3,Pi.smul_apply,smul_eq_mul,b4,b5,
     show y 1^2*x/(y 1+y 0) = β * x by dsimp only[β];ring];dsimp only[c];ring
 have k:∀ᵐ y:E2,y 1≠0∧y 1+y 0≠0 → P0 (z0G ((y 1+y 0)^2/y 1) u)=z0G ((y 1+y 0)^2/y 1) (P0 u):=by
   filter_upwards [z5L hsym d Y F,J u,J (P0 u)]
     with y ⟨hF,hFy⟩ a1 a2 ⟨hy,hy'⟩
   have hr:y 1/(y 1+y 0)≠0:=div_ne_zero hy hy'
   set c:ℂ:=chi12 (y 1/(y 1+y 0))*((refW (z0k (y 0) (y 1+y 0)):ℝ):ℂ)
   have N:c≠0:=mul_ne_zero (z1b _) (Complex.ofReal_ne_zero.mpr (z0t _).ne')
   set β : ℝ:=y 1^2/(y 1+y 0)
   have s:hF.toLp _=c•z0G β (z2o hr u) :=Lp.ext (hF.coeFn_toLp.trans (a1 ⟨hy,hy'⟩))
   have n:c•P0 (z0G β (z2o hr u))=c•z0G β (z2o hr (P0 u)):=by
     rw[←map_smul,←s]
     exact Lp.ext (by filter_upwards [hFy,a2 ⟨hy,hy'⟩] with x e1 e2;rw[←e1,E,e2])
   have h1:P0 (z0G β (z2o hr u))=z0G β (P0 (z2o hr u)):=by
     rw[z37 j Y hr u];exact (smul_right_inj N).mp n
   have r:=congrArg (z2o (inv_ne_zero hr)) h1
   rw[←z37 j Y (inv_ne_zero hr),z3L hr β u,z37 j Y hr u,z3L hr β (P0 u),
     show β * ((y 1/(y 1+y 0))^3)⁻¹ = (y 1+y 0)^2/y 1 by
       dsimp only[β];field_simp [hy,hy']] at r
   exact r
 let M:=z0N 1 (-1) 0 1 (by norm_num)
 have e:∀ᵐ t:ℝ,t≠0 ∧ ∀ᵐ η : ℝ, η ≠ 0 → P0 (z0G (t^2 / η) u)=z0G (t^2 / η) (P0 u):=by
   have O:∀ᵐ q:ℝ×ℝ,q.2≠0∧q.1≠0 → P0 (z0G (q.1^2/q.2) u)=z0G (q.1^2/q.2) (P0 u):=by
     filter_upwards [z44.quasiMeasurePreserving.tendsto_ae.eventually ((z8 M 0).tendsto_ae.eventually k)] with⟨t, η⟩ h ⟨hη,ht⟩
     have h0:(M (z0k t η)+0) 0=t - η := by
       rw[add_zero];change (z0k (1*t + -1 * η) (0*t+1 * η)) 0=t - η;rw[z1a];ring
     have h1:(M (z0k t η)+0) 1 = η := by rw[add_zero];change (z0k _ _) 1 = η;simp[z1u]
     have a:(M (z0k t η)+0) 1+(M (z0k t η)+0) 0=t:=by rw[h0,h1];ring
     have h':=h ⟨by rwa [h1],by rwa [a]⟩;dsimp only at h';rwa [a,h1] at h'
   filter_upwards [z4U,ae_ae_of_ae_prod O]
     with t ht hη
   exact⟨ht,hη.mono fun η h hη'=>h ⟨hη',ht⟩⟩
 obtain⟨t,ht,hη⟩:=e.exists;obtain⟨B,hsub,l,H⟩:=exists_measurable_superset_of_null (ae_iff.mp hη);have b:=z4E 0 t⁻¹ (inv_ne_zero ht) (B.indicator 1)
 rw[lintegral_indicator l,show ∫⁻ _ in B,(1:ℝ→ENNReal) _=volume B from by simp only[Pi.one_apply,lintegral_const,one_mul,Measure.restrict_apply_univ],H] at b
 have C:∀ᵐ q:ℝ,({q:ℝ | q≠0}).indicator (fun q=>ofReal ((|t⁻¹|⁻¹ * |q|⁻¹)^2)*B.indicator (1:ℝ→ENNReal) (0+(t⁻¹ ^ 2*q)⁻¹)) q=0:=(lintegral_eq_zero_iff ((((measurable_const.mul continuous_abs.measurable.inv).pow_const 2).ennreal_ofReal.mul ((measurable_one.indicator l).comp (measurable_const.add (measurable_const.mul measurable_id).inv))).indicator (measurableSet_singleton (0:ℝ)).compl)).mp b
 filter_upwards [z4U,C] with γ hγ h0
 by_contra hne
 have m:(0:ℝ)+(t⁻¹ ^ 2 * γ)⁻¹ ∈ B:=hsub fun h=>hne<|by
   have R:t^2/((0:ℝ)+(t⁻¹ ^ 2 * γ)⁻¹) = γ := by rw[zero_add,inv_pow,inv_mul_eq_div,inv_div];field_simp [ht]
   have h':=h (by rw[zero_add];exact inv_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ht)) hγ))
   rwa [R] at h'
 rw[indicator_of_mem (show γ ∈ {q:ℝ | q≠0} from hγ),indicator_of_mem m,Pi.one_apply,mul_one,ENNReal.ofReal_eq_zero] at h0;have:=abs_pos.mpr ht;have:=abs_pos.mpr hγ;linarith [sq_pos_of_pos (mul_pos (inv_pos.mpr (abs_pos.mpr (inv_ne_zero ht))) (inv_pos.mpr (abs_pos.mpr hγ)))]
lemma z78 {r:ℝ}(hr:r≠0):∃ a:ℝ,a≠0∧a^3=r:=by
 have q:∀{t:ℝ},0 < t→(t^(1/3:ℝ))^3=t:=fun {t} ht=>by
   rw[←Real.rpow_natCast _ 3,←Real.rpow_mul ht.le];norm_num
 rcases lt_or_gt_of_ne hr with h | h
 · refine⟨-((-r)^(1/3:ℝ)),neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr h) _).ne', ?_⟩
   rw[Odd.neg_pow (by decide),q (neg_pos.mpr h),neg_neg]
 · exact⟨r^(1/3:ℝ),(Real.rpow_pos_of_pos h _).ne',q h⟩
lemma z5j {P:L2E XE →L[ℂ] L2E XE}
   (k:∀ f g,@inner ℂ (L2E XE) _ (P f) g=@inner ℂ (L2E XE) _ f (P g))
   (Y:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f)) :
   ∃ c:ℂ,∀ f:L2E XE,P f=c•f:=by
 obtain⟨P0,Q,p⟩:=z69 k Y
 have E:∀{m:ℝ→ℂ}(hm:Measurable m) {C:ℝ}(hC:0≤C) (hb:∀ x,‖m x‖ ≤ C)
     (u:L2E ℝ),P0 (z0K hm hC hb u)=z0K hm hC hb (P0 u):=fun {_} hm {_} hC hb u =>
   z6L Q (z5i k Y Q p) hm hC hb u
 let A:ℝ→ℂ:=fun x=>(((1+x^2)⁻¹ : ℝ):ℂ)
 have G:Continuous A:=continuous_ofReal.comp
   ((continuous_const.add (continuous_id.pow 2)).inv₀ fun x=>(o2p x).ne')
 have d:MemLp A 2 volume:=z3h G.aestronglyMeasurable <|
   lt_of_le_of_lt (lintegral_mono fun x=>by
     rw[←ofReal_norm,norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (o2p x).le),← ENNReal.ofReal_pow (inv_nonneg.mpr (o2p x).le)]
     exact ofReal_le_ofReal (by
       have:(1+x^2)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
       have:0 < (1+x^2)⁻¹ := inv_pos.mpr (o2p x)
       nlinarith))
     ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t=>inv_nonneg.mpr (o2p t).le)).mp integrable_inv_one_add_sq.hasFiniteIntegral)
 let g0Lp:L2E ℝ:=d.toLp A;obtain⟨q0,q3,Z⟩:=Lp.aestronglyMeasurable (P0 g0Lp);let j:ℝ→ℂ:=fun x=>((1+x^2:ℝ):ℂ)*q0 x
 have n:Measurable j :=(continuous_ofReal.comp (continuous_const.add (continuous_id.pow 2))).measurable.mul
     q3.measurable
 have J:∀ u:L2E ℝ,∀ᵐ x:ℝ,(P0 u:ℝ→ℂ) x=j x*(u:ℝ→ℂ) x:=fun u=>by
   obtain⟨u0,F,O⟩:=Lp.aestronglyMeasurable u
   have q8:∀ N:ℕ,∀ᵐ x:ℝ, |x| ≤ (N:ℝ)∧‖u0 x‖ ≤ (N:ℝ) →
       (P0 u:ℝ→ℂ) x=j x*u0 x:=fun N=>by
     let S:Set ℝ:={x | |x| ≤ (N:ℝ)∧‖u0 x‖ ≤ (N:ℝ)}
     have l:MeasurableSet S :=(isClosed_le continuous_abs continuous_const).measurableSet.inter
         (measurableSet_le F.measurable.norm measurable_const)
     let z:ℝ→ℂ:=S.indicator fun x=>((1+x^2:ℝ):ℂ)*u0 x
     have e:Measurable z :=((continuous_ofReal.comp (continuous_const.add (continuous_id.pow 2))).measurable.mul F.measurable).indicator l
     have b:∀ x,‖z x‖ ≤ (1+(N:ℝ)^2)*(N:ℝ):=fun x=>by
       by_cases hx:x∈S
       · dsimp only[z];rw[indicator_of_mem hx,norm_mul,norm_real,Real.norm_of_nonneg (o2p x).le]
         exact mul_le_mul (by have : |x| ≤ (N:ℝ):=hx.1;nlinarith [sq_abs x,abs_nonneg x])
           hx.2 (norm_nonneg _) (o2p _).le
       · simp only[z,indicator_of_notMem hx,norm_zero];exact mul_nonneg (o2p _).le (Nat.cast_nonneg N)
     have a:∀ x,‖S.indicator (1:ℝ→ℂ) x‖ ≤ 1:=fun x=>by
       by_cases h:x∈S<;>simp[h]
     have q4:z0K (measurable_one.indicator l) zero_le_one a u =
         z0K e (mul_nonneg (o2p _).le (Nat.cast_nonneg N)) b g0Lp:=Lp.ext<|by
       filter_upwards [z0c (measurable_one.indicator l) zero_le_one a u,O,z0c e (mul_nonneg (o2p _).le (Nat.cast_nonneg N)) b g0Lp,d.coeFn_toLp] with x a1 a2 a3 a4;rw[a1,a2,a3,a4]
       by_cases hx:x∈S
       · have V:((1+x^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (o2p x).ne'
         simp only[z,A,indicator_of_mem hx,Pi.one_apply,one_mul,ofReal_inv];rw[mul_right_comm,mul_inv_cancel₀ V,one_mul]
       · simp[z,hx]
     have K:=congrArg P0 q4;rw[E (measurable_one.indicator l) zero_le_one a,E e (mul_nonneg (o2p _).le (Nat.cast_nonneg N)) b] at K;filter_upwards [Filter.eventually_iff.mp (Lp.ext_iff.mp K),z0c (measurable_one.indicator l) zero_le_one a (P0 u),z0c e (mul_nonneg (o2p _).le (Nat.cast_nonneg N)) b (P0 g0Lp),Z] with x e1 a1 a2 a3 hx;rw[a1,a2,a3] at e1;dsimp only[z,j] at e1 ⊢;have H:x∈S:=hx;rw[indicator_of_mem H,indicator_of_mem H,Pi.one_apply,one_mul] at e1
     linear_combination e1
   filter_upwards [ae_all_iff.mpr q8,O] with x hx a1;obtain⟨N,D⟩:=exists_nat_ge (max |x| ‖u0 x‖);rw[a1];exact hx N ⟨(le_max_left _ _).trans D,(le_max_right _ _).trans D⟩
 have q1:∀{s:ℝ},s≠0→∀ᵐ x:ℝ,j (s*x)=j x:=fun {s} hs=>by
   obtain⟨r,hr,rfl⟩:=z78 hs;filter_upwards [Filter.eventually_iff.mp (Lp.ext_iff.mp (z37 Y p hr g0Lp)),J (z2o hr g0Lp),z4G hr g0Lp,(z3m hr).tendsto_ae.eventually d.coeFn_toLp,z4G hr (P0 g0Lp),(z3m hr).tendsto_ae.eventually (J g0Lp),(z3m hr).tendsto_ae.eventually d.coeFn_toLp] with x e1 a1 a2 a3 a4 a5 a6;have B:(g0Lp:ℝ→ℂ) (r^3*x)=A (r^3*x):=a3;have T:(P0 g0Lp:ℝ→ℂ) (r^3*x)=j (r^3*x)*(g0Lp:ℝ→ℂ) (r^3*x):=a5;have _:=a6;rw[a1,a2,B,a4,T,B] at e1
   have q6:((wt32 r:ℝ):ℂ)*A (r^3*x)≠0 :=mul_ne_zero (Complex.ofReal_ne_zero.mpr (z3j hr).ne')
       (Complex.ofReal_ne_zero.mpr (inv_ne_zero (o2p _).ne'))
   exact (mul_left_cancel₀ q6 (by linear_combination e1)).symm
 have w:∀ᵐ q:ℝ×ℝ,q.1≠0→j (q.1*q.2)=j q.2:=by
   have q2:MeasurableSet {q:ℝ×ℝ | q.1≠0→j (q.1*q.2)=j q.2}:=by
     rw[show {q:ℝ×ℝ | q.1≠0→j (q.1*q.2)=j q.2} =
       {q | q.1=0} ∪ {q | j (q.1*q.2)=j q.2} by
       ext q;by_cases h:q.1=0<;>simp[h]]
     exact (measurableSet_eq_fun measurable_fst measurable_const).union
       (measurableSet_eq_fun (n.comp (measurable_fst.mul measurable_snd)) (n.comp measurable_snd))
   refine (Measure.ae_prod_iff_ae_ae q2).mpr (Eventually.of_forall fun s => ?_)
   by_cases hs:s=0
   · exact Eventually.of_forall fun _ h=>(h hs).elim
   · exact (q1 hs).mono fun _ h _=>h
 have v:∀ᵐ x:ℝ,x≠0 ∧ ∀ᵐ s:ℝ,s≠0→j (s*x)=j x:=by
   filter_upwards [z4U,ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually w)]
     with x hx hs
   exact⟨hx,hs⟩
 obtain⟨x0,o,R⟩:=v.exists
 have q7:∀ᵐ t:ℝ,j t=j x0:=by
   have q9:QuasiMeasurePreserving (fun t:ℝ=>x0⁻¹ * t) volume volume:=by
     simpa[zs] using z8 (z0b (inv_ne_zero o)) 0
   filter_upwards [z4U,q9.tendsto_ae.eventually R]
     with t ht hs
   have h:=hs (mul_ne_zero (inv_ne_zero o) ht)
   rwa [show x0⁻¹ * t*x0=t by field_simp [o]] at h
 have M:∀ u:L2E ℝ,P0 u=j x0•u:=fun u=>Lp.ext<|by
   filter_upwards [J u,q7,Lp.coeFn_smul (j x0) u] with x a1 a2 a3;simp only[a1,a2,a3,Pi.smul_apply,smul_eq_mul]
 refine⟨j x0,fun f=>z1x.injective<|z3i ?_⟩
 filter_upwards [ae_ae_of_ae_prod (zO (P f) measurePreserving_swap),z5L k Q p f,ae_ae_of_ae_prod (zO (j x0•f) measurePreserving_swap),ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually (Lp.coeFn_smul (j x0) f))] with y a1 ⟨hF,hFy⟩ a2 a3;rw[M] at hFy
 filter_upwards [a1,hFy,Lp.coeFn_smul (j x0) (hF.toLp _),hF.coeFn_toLp,a2,a3]
   with x b1 b2 b3 b4 b5 b6
 have q5:(z1x (P f):E2×ℝ→ℂ) (y,x)=(P f:XE→ℂ) (x,y):=b1;have W:(z1x (j x0•f):E2×ℝ→ℂ) (y,x)=((j x0•f:L2E XE):XE→ℂ) (x,y):=b5;have U:((j x0•f:L2E XE):XE→ℂ) (x,y)=j x0*(f:XE→ℂ) (x,y):=b6;rw[q5,b2,b3,Pi.smul_apply,smul_eq_mul,b4,W,U]
theorem z1W:IsIrreducibleUnitary pi0:=by
 refine⟨fun x=>z2w x,fun W hWc hWi => ?_⟩
 let W':Submodule ℂ (L2E XE):=W.map z0T.toLinearEquiv.toLinearMap
 have Q:IsClosed (W':Set (L2E XE)):=by
   rw[show (W':Set (L2E XE))=z0T.symm ⁻¹' (W:Set H0) by
     ext f;change f∈W'↔z0T.symm f∈W;simp only[W',Submodule.mem_map]
     exact⟨by rintro⟨x,hx,rfl⟩;simpa using hx,fun h=>⟨z0T.symm f,h,z0T.apply_symm_apply f⟩⟩]
   exact hWc.preimage z0T.symm.continuous
 have q:∀ g:SL3,∀ f∈W',z0e g f∈W':=by
   rintro g _ ⟨x,hx,rfl⟩
   exact⟨pi0 g x,hWi g x hx,by simp[z0e,z0T.symm_apply_apply]⟩
 have:CompleteSpace W':=Q.completeSpace_coe;let P:L2E XE →L[ℂ] L2E XE:=W'.starProjection;have J:∀ f1 f2,@inner ℂ (L2E XE) _ (P f1) f2=@inner ℂ (L2E XE) _ f1 (P f2) :=W'.inner_starProjection_left_eq_right
 have j:∀(g:SL3) (f:L2E XE),P (z0e g f)=z0e g (P f):=fun g f=>by
   refine W'.eq_starProjection_of_mem_of_inner_eq_zero
     (q g _ (W'.starProjection_apply_mem f)) fun z hz => ?_
   have Y:(z0e g).symm z∈W':=by
     rw[show (z0e g).symm z=z0e g⁻¹ z by simp[z0e,map_inv]]
     exact q g⁻¹ z hz
   rw[←map_sub (z0e g),← (z0e g).apply_symm_apply z,(z0e g).inner_map_map,W'.starProjection_inner_eq_zero f _ Y]
 obtain⟨c,hc⟩:=z5j J j
 by_cases hc0:c=0
 · left;refine (Submodule.eq_bot_iff W).mpr fun x hx => ?_
   have b:P (z0T x)=z0T x:=W'.starProjection_eq_self_iff.mpr ⟨x,hx,rfl⟩;rw[hc,hc0,zero_smul] at b;exact z0T.injective (b.symm.trans (map_zero z0T).symm)
 · right;refine Submodule.eq_top_iff'.mpr fun x => ?_
   have d:c⁻¹ • P (z0T x)∈W':=W'.smul_mem c⁻¹ (W'.starProjection_apply_mem _);rw[hc,inv_smul_smul₀ hc0] at d;obtain⟨y,hy,a⟩:=d
   rwa [←z0T.injective a]
lemma z46 (x:H0):Continuous (fun g:SL3=>eta0 g x):=by
 have q:Continuous (fun g:SL3=>pi0 (theta g) x) :=(z2w x).comp z4e.continuous
 exact q
theorem z3p:IsIrreducibleUnitary eta0:=by
 refine⟨z46,fun W hWc hWi => ?_⟩
 exact z1W.2 W hWc fun g x hx=>by
  have h:=hWi (theta g) x hx;change pi0 (theta (theta g)) x∈W at h;rwa [z3F] at h
end SchurIrred
open scoped TensorProduct
section CentralChar
abbrev GLA0:=GroupLieAlgebra zM SL3
abbrev Env0:=Envelope sl3 SL3
def ιG (X:GLA0):Env0 :=UniversalEnvelopingAlgebra.ι ℂ ((1:ℂ) ⊗ₜ[ℝ] X)
def ιS (X:sl3):Env0 := ιG (z2.symm X)
lemma ιG_add (X Y:GLA0) : ιG (X+Y) = ιG X + ιG Y:=by
 simp[ιG,TensorProduct.tmul_add]
lemma ιG_smul (r:ℝ) (X:GLA0) : ιG (r•X)=(r:ℂ) • ιG X:=by
 have h:(1:ℂ) ⊗ₜ[ℝ] (r•X)=(r:ℂ)•((1:ℂ) ⊗ₜ[ℝ] X):=by
  rw[←TensorProduct.smul_tmul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,smul_eq_mul,mul_one];rfl
 rw[ιG,h,map_smul];rfl
lemma ιG_lie (X Y:GLA0) : ιG ⁅X,Y⁆ = ιG X * ιG Y - ιG Y * ιG X:=by
 let _ : LieRing Env0:=LieRing.ofAssociativeRing;let _ : LieAlgebra ℂ Env0:=LieAlgebra.ofAssociativeAlgebra
 have h:=(UniversalEnvelopingAlgebra.ι ℂ (L:=ℂ ⊗[ℝ] GLA0)).map_lie
  ((1:ℂ) ⊗ₜ[ℝ] X) ((1:ℂ) ⊗ₜ[ℝ] Y)
 have q : ⁅(1:ℂ) ⊗ₜ[ℝ] X,(1:ℂ) ⊗ₜ[ℝ] Y⁆ = (1:ℂ) ⊗ₜ[ℝ] ⁅X,Y⁆ := by simp
 rw[q,LieRing.of_associative_ring_bracket] at h;exact h
lemma ιS_add (X Y:sl3) : ιS (X+Y) = ιS X + ιS Y:=by simp[ιS,map_add, ιG_add]
lemma ιS_smul (r:ℝ) (X:sl3) : ιS (r•X)=(r:ℂ) • ιS X:=by simp[ιS,map_smul, ιG_smul]
lemma ιS_neg (X:sl3) : ιS (-X) = -ιS X:=by rw[←neg_one_smul ℝ X, ιS_smul];simp
lemma ιS_lie (X Y:sl3) : ιS ⁅X,Y⁆ = ιS X * ιS Y - ιS Y * ιS X:=by
 rw[ιS,z2.symm.map_lie, ιG_lie];rfl
def z38 {A:Type*}[Ring A] [Algebra ℂ A] (f:GLA0 →ₗ[ℝ] A)
   (hf:∀ X Y:GLA0,f ⁅X,Y⁆ = f X*f Y-f Y*f X):Env0 →ₐ[ℂ] A :=
 letI:LieRing A:=LieRing.ofAssociativeRing
 letI:LieAlgebra ℂ A:=LieAlgebra.ofAssociativeAlgebra
 let g:(ℂ ⊗[ℝ] GLA0) →ₗ[ℂ] A :=
   TensorProduct.AlgebraTensorModule.lift
     { toFun:=fun c=>c•f
       map_add':=fun a b=>by ext X;exact add_smul a b (f X)
       map_smul':=fun c a=>by ext X;exact mul_smul c a (f X) }
 let br:(ℂ ⊗[ℝ] GLA0)→(ℂ ⊗[ℝ] GLA0)→(ℂ ⊗[ℝ] GLA0):=Bracket.bracket
 UniversalEnvelopingAlgebra.lift ℂ (A:=A)
   { g with
     map_lie':=fun {u v} => by
       have hmain:∀ p q:ℂ ⊗[ℝ] GLA0,g (br p q)=g p*g q-g q*g p:=fun p q=>by
         refine TensorProduct.induction_on p
           (by have hz:br 0 q=0:=add_left_cancel (a:=br 0 q) (by
                 have h0:br (0+0) q=br 0 q+br 0 q:=add_lie (0:ℂ ⊗[ℝ] GLA0) 0 q
                 rw[zero_add] at h0;exact h0.symm.trans (add_zero _).symm)
               rw[hz,map_zero g,zero_mul,mul_zero,sub_self])
           (fun z X => ?_)
           (fun a b ha hb=>by
             rw[show br (a+b) q=br a q+br b q from add_lie a b q,
               map_add g,ha,hb,map_add g];simp only[mul_add,add_mul,sub_eq_add_neg,neg_add_rev];abel)
         have hsk:∀ p r,br p r = -br r p:=fun p r=>neg_eq_iff_eq_neg.mp (lie_skew r p)
         refine TensorProduct.induction_on q
           (by have hz:br 0 (z ⊗ₜ[ℝ] X)=0:=add_left_cancel (a:=br 0 (z ⊗ₜ[ℝ] X)) (by
                 have h0:br (0+0) (z ⊗ₜ[ℝ] X)=br 0 (z ⊗ₜ[ℝ] X)+br 0 (z ⊗ₜ[ℝ] X) :=add_lie (0:ℂ ⊗[ℝ] GLA0) 0 (z ⊗ₜ[ℝ] X)
                 rw[zero_add] at h0;exact h0.symm.trans (add_zero _).symm)
               rw[hsk,hz,neg_zero,map_zero g,zero_mul,mul_zero,sub_self])
           (fun w Y => ?_)
           (fun a b ha hb=>by
             rw[show br (z ⊗ₜ[ℝ] X) (a+b)=br (z ⊗ₜ[ℝ] X) a+br (z ⊗ₜ[ℝ] X) b by
               rw[hsk _ (a+b),show br (a+b) (z ⊗ₜ[ℝ] X)=br a _+br b _ from add_lie a b _,
                 neg_add,←hsk,←hsk],map_add g,ha,hb,map_add g];simp only[mul_add,add_mul,sub_eq_add_neg,neg_add_rev];abel)
         have hb:br (z ⊗ₜ[ℝ] X) (w ⊗ₜ[ℝ] Y)=(z*w) ⊗ₜ[ℝ] ⁅X,Y⁆ := by simp[br]
         rw[hb];change (z*w)•f ⁅X,Y⁆ = (z•f X)*(w•f Y)-(w•f Y)*(z•f X);rw[hf,smul_sub,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul,smul_smul,mul_comm w z]
       exact hmain u v }
lemma liftUEA_ιG {A:Type*}[Ring A] [Algebra ℂ A] (f:GLA0 →ₗ[ℝ] A)
  (hf:∀ X Y:GLA0,f ⁅X,Y⁆ = f X*f Y-f Y*f X) (X:GLA0) :
  z38 f hf (ιG X)=f X:=by
 let _ : LieRing A:=LieRing.ofAssociativeRing;let _ : LieAlgebra ℂ A:=LieAlgebra.ofAssociativeAlgebra;simp only[z38, ιG,lift_ι_apply];exact one_smul ℂ (f X)
lemma z3v {A:Type*}[Ring A] [Algebra ℂ A] {φ ψ : Env0 →ₐ[ℂ] A}
  (h:∀ X:GLA0, φ (ιG X) = ψ (ιG X)) : φ = ψ := by
 let _ : LieRing A:=LieRing.ofAssociativeRing;let _ : LieAlgebra ℂ A:=LieAlgebra.ofAssociativeAlgebra;apply UniversalEnvelopingAlgebra.hom_ext;refine LieHom.ext fun u => ?_
 refine TensorProduct.induction_on u (by simp only[map_zero]) (fun z X => ?_)
  (fun a b ha hb=>by simp only[map_add] at ha hb ⊢;rw[ha,hb])
 have q:z ⊗ₜ[ℝ] X=z•((1:ℂ) ⊗ₜ[ℝ] X):=by rw[TensorProduct.smul_tmul'];simp
 simp only[LieHom.coe_comp,Function.comp_apply,AlgHom.coe_toLieHom,q,map_smul]
 exact congrArg (z • ·) (h X)
lemma z2p {P:Env0→Prop}(h1:P 1) (hι : ∀ X:GLA0,P (ιG X))
   (j:∀{u v},P u→P v→P (u+v)) (q:∀(c:ℂ) {u},P u→P (c•u))
   (y:∀{u v},P u→P v→P (u*v)) (u:Env0):P u:=by
 let S:Subalgebra ℂ Env0 :=
   { carrier:={w | P w}
     mul_mem':=y
     one_mem':=h1
     add_mem':=j
     zero_mem':=by simpa using q 0 h1
     algebraMap_mem':=fun c=>by rw[Algebra.algebraMap_eq_smul_one];exact q c h1 }
 let φ : Env0 →ₐ[ℂ] S:=z38 (A:=S)
   { toFun:=fun X=>⟨ιG X,hι X⟩
     map_add':=fun X Y=>zB (ιG_add X Y)
     map_smul':=fun r X=>zB (by
       change ιG (r•X)=r • ιG X
       rw[ιG_smul];exact (algebraMap_smul ℂ r (ιG X)).symm) }
   (fun X Y=>zB (ιG_lie X Y))
 have J:S.val.comp φ = AlgHom.id ℂ Env0 :=
   z3v fun X=>by simp[φ,liftUEA_ιG]
 have Q:(φ u:Env0)=u:=congrArg (fun ψ : Env0 →ₐ[ℂ] Env0 => ψ u) J
 exact Q▸(φ u).2
def z71:Env0 →ₐ[ℂ] Env0ᵐᵒᵖ :=z38
   { toFun:=fun X=>MulOpposite.op (-ιG X)
     map_add':=fun X Y=>by simp[ιG_add,add_comm]
     map_smul':=fun r X=>by
       simp only[RingHom.id_apply, ιG_smul,←smul_neg]
       exact congrArg MulOpposite.op (algebraMap_smul ℂ r (-ιG X)).symm }
   (fun X Y=>by
     change MulOpposite.op (-ιG ⁅X,Y⁆) = MulOpposite.op (-ιG X)*MulOpposite.op (-ιG Y)-MulOpposite.op (-ιG Y)*MulOpposite.op (-ιG X);rw[←MulOpposite.op_mul,←MulOpposite.op_mul,←MulOpposite.op_sub, ιG_lie]
     exact congrArg MulOpposite.op (by simp only[sub_eq_add_neg,neg_mul,mul_neg,neg_neg];abel))
def z0q (u:Env0):Env0:=(z71 u).unop
lemma z3M:z0q 1=1:=by simp[z0q]
lemma z3N (u v:Env0):z0q (u+v)=z0q u+z0q v:=by simp[z0q,map_add]
lemma z2H (c:ℂ) (u:Env0):z0q (c•u)=c•z0q u:=by simp[z0q,map_smul]
lemma z2I (u v:Env0):z0q (u*v)=z0q v*z0q u:=by simp[z0q,map_mul]
lemma antiU_ιG (X:GLA0):z0q (ιG X) = -ιG X:=by simp[z0q,z71,liftUEA_ιG]
lemma antiU_ιS (X:sl3):z0q (ιS X) = -ιS X:=antiU_ιG _
lemma z6M (u:Env0):z0q (z0q u)=u:=by
 refine z2p (P:=fun u=>z0q (z0q u)=u) (by rw[z3M,z3M])
  (fun X=>by rw[antiU_ιG,(neg_one_smul ℂ (ιG X)).symm,z2H,antiU_ιG];simp)
  (fun ha hb=>by rw[z3N,z3N,ha,hb])
  (fun c {_} ha=>by rw[z2H,z2H,ha])
  (fun ha hb=>by rw[z2I,z2I,ha,hb]) u
lemma z3O {u:Env0}(hu:u∈Subalgebra.center ℂ Env0) : z0q u∈Subalgebra.center ℂ Env0:=by
 rw[Subalgebra.mem_center_iff] at hu ⊢;intro v;rw[←z6M v,←z2I,←z2I,hu (z0q v)]
structure ConjEnv where
 val:Env0
instance:Ring ConjEnv where
 zero:=⟨0⟩
 one:=⟨1⟩
 add a b:=⟨a.val+b.val⟩
 neg a:=⟨-a.val⟩
 sub a b:=⟨a.val-b.val⟩
 mul a b:=⟨b.val*a.val⟩
 nsmul n a:=⟨n•a.val⟩
 zsmul n a:=⟨n•a.val⟩
 zero_mul _:=congrArg ConjEnv.mk (mul_zero _)
 mul_zero _:=congrArg ConjEnv.mk (zero_mul _)
 add_assoc _ _ _:=congrArg ConjEnv.mk (add_assoc _ _ _)
 zero_add _:=congrArg ConjEnv.mk (zero_add _)
 add_zero _:=congrArg ConjEnv.mk (add_zero _)
 add_comm _ _:=congrArg ConjEnv.mk (add_comm _ _)
 neg_add_cancel _:=congrArg ConjEnv.mk (neg_add_cancel _)
 sub_eq_add_neg _ _:=congrArg ConjEnv.mk (sub_eq_add_neg _ _)
 nsmul_zero _:=congrArg ConjEnv.mk (zero_nsmul _)
 nsmul_succ n a:=congrArg ConjEnv.mk (succ_nsmul a.val n)
 zsmul_zero' _:=congrArg ConjEnv.mk (zero_zsmul _)
 zsmul_succ' n a:=congrArg ConjEnv.mk (SubNegMonoid.zsmul_succ' n a.val)
 zsmul_neg' n a:=congrArg ConjEnv.mk (SubNegMonoid.zsmul_neg' n a.val)
 mul_assoc _ _ _:=congrArg ConjEnv.mk (mul_assoc _ _ _).symm
 one_mul _:=congrArg ConjEnv.mk (mul_one _)
 mul_one _:=congrArg ConjEnv.mk (one_mul _)
 left_distrib _ _ _:=congrArg ConjEnv.mk (add_mul _ _ _)
 right_distrib _ _ _:=congrArg ConjEnv.mk (mul_add _ _ _)
instance:Algebra ℂ ConjEnv where
 smul c a:=⟨starRingEnd ℂ c•a.val⟩
 algebraMap :=
   { toFun:=fun c=>⟨algebraMap ℂ Env0 (starRingEnd ℂ c)⟩
     map_one':=congrArg ConjEnv.mk (by rw[map_one,map_one])
     map_mul':=fun c d=>congrArg ConjEnv.mk (by simp only[map_mul];exact Algebra.commutes _ _)
     map_zero':=congrArg ConjEnv.mk (by rw[map_zero,map_zero])
     map_add':=fun c d=>congrArg ConjEnv.mk (by rw[map_add,map_add]) }
 commutes' c a:=congrArg ConjEnv.mk (Algebra.commutes _ _).symm
 smul_def' c a:=congrArg ConjEnv.mk (by change starRingEnd ℂ c•a.val=a.val*(algebraMap ℂ Env0) (starRingEnd ℂ c);rw[←Algebra.commutes,Algebra.smul_def])
def z1X:Env0 →ₐ[ℂ] ConjEnv :=z38 (A:=ConjEnv)
   { toFun:=fun X=>⟨-ιG X⟩
     map_add':=fun X Y=>congrArg ConjEnv.mk (by simp[ιG_add,add_comm])
     map_smul':=fun r X=>congrArg ConjEnv.mk (by
       change -ιG (r•X)=starRingEnd ℂ (r:ℂ)•(-ιG X)
       simp[ιG_smul]) }
   (fun X Y=>congrArg ConjEnv.mk (by
     change -ιG ⁅X,Y⁆ = (-ιG Y)*(-ιG X)-(-ιG X)*(-ιG Y)
     rw[ιG_lie];simp only[sub_eq_add_neg,neg_mul,mul_neg,neg_neg];abel))
def z1Y (u:Env0):Env0:=(z1X u).val
lemma z5z:z1Y 1=1:=by change (z1X 1).val=(1:ConjEnv).val;rw[map_one]
lemma z5A (u v:Env0):z1Y (u+v)=z1Y u+z1Y v:=by
 change (z1X (u+v)).val=(z1X u+z1X v).val;rw[map_add]
lemma z47 (c:ℂ) (u:Env0):z1Y (c•u)=starRingEnd ℂ c•z1Y u:=by
 change (z1X (c•u)).val=(c•z1X u).val;rw[map_smul]
lemma z3P (u v:Env0):z1Y (u*v)=z1Y v*z1Y u:=by
 change (z1X (u*v)).val=(z1X u*z1X v).val;rw[map_mul]
lemma starU_ιG (X:GLA0):z1Y (ιG X) = -ιG X :=congrArg ConjEnv.val (liftUEA_ιG _ _ X)
lemma z6N (u:Env0):z1Y (z1Y u)=u:=by
 refine z2p (P:=fun u=>z1Y (z1Y u)=u) (by rw[z5z,z5z])
  (fun X=>by rw[starU_ιG,(neg_one_smul ℂ (ιG X)).symm,z47,starU_ιG];simp)
  (fun ha hb=>by rw[z5A,z5A,ha,hb])
  (fun c {_} ha=>by rw[z47,z47,starRingEnd_self_apply,ha])
  (fun ha hb=>by rw[z3P,z3P,ha,hb]) u
lemma z5B {u:Env0}(hu:u∈Subalgebra.center ℂ Env0) : z1Y u∈Subalgebra.center ℂ Env0:=by
 rw[Subalgebra.mem_center_iff] at hu ⊢;intro v;rw[←z6N v,←z3P,←z3P,hu (z1Y v)]
lemma z2J {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F]
   {f:SL3→F}(hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (u:GLA0) :
   ContMDiff zM 𝓘(ℝ,F) ∞
     (fun g:SL3=>(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 u:F)):=by
 intro g0;let q:=chartAt sl3 g0;let j:=chartAt sl3 (1:SL3);have k:q g0∈q.target:=q.map_source (mem_chart_source sl3 g0);have c:(0:sl3)∈j.target:=z0m;have J:j.symm 0=1:=z0B;let Φ : sl3×sl3→F:=fun p=>f (q.symm p.1*j.symm p.2)
 have hΦ : ContDiffAt ℝ (∞:ℕ∞ω) Φ (q g0,0):=by
   have b:ContMDiffAt 𝓘(ℝ,sl3×sl3) zM ∞
       (fun p:sl3×sl3=>q.symm p.1*j.symm p.2) (q g0,0) :=
     ((contMDiffOn_chart_symm.contMDiffAt (q.open_target.mem_nhds k)).comp (q g0,0) contDiffAt_fst.contMDiffAt).mul
     ((contMDiffOn_chart_symm.contMDiffAt (j.open_target.mem_nhds c)).comp (q g0,0) contDiffAt_snd.contMDiffAt)
   have l:q.symm (q g0)*j.symm 0=g0*1:=by
     rw[q.left_inv (mem_chart_source sl3 g0),J]
   exact contMDiffAt_iff_contDiffAt.mp
     (ContMDiffAt.comp (I':=zM) (q g0,0) (l.symm▸hf (g0*1)) b)
 have a:ContDiffAt ℝ (∞:ℕ∞ω)
     (fun x:sl3=>fderiv ℝ Φ (x,0) (0,(u:sl3))) (q g0) :=
   ((hΦ.fderiv_right (m:=(∞:ℕ∞ω)) (by rfl)).comp (q g0)
     (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
 have Y:ContMDiffAt zM 𝓘(ℝ,F) ∞ (fun g:SL3=>fderiv ℝ Φ (q g,0) (0,(u:sl3))) g0 :=a.contMDiffAt.comp g0 (contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds sl3 g0))
 refine Y.congr_of_eventuallyEq ?_
 have e:=((hΦ.of_le (show (1:ℕ∞ω)≤∞ from WithTop.coe_le_coe.mpr le_top)).eventually (fun h=>nomatch h)).mono
   fun p hp=>hp.differentiableAt one_ne_zero
 filter_upwards [chart_source_mem_nhds sl3 g0,((q.continuousAt (mem_chart_source sl3 g0)).prodMk continuousAt_const).eventually e]
   with g hgs hdg
 have Q:HasFDerivAt (fun y:sl3=>f (g*j.symm y))
     ((fderiv ℝ Φ (q g,0)).comp (ContinuousLinearMap.inr ℝ sl3 sl3)) 0:=by
   simpa[Function.comp_def, Φ,q.left_inv hgs] using hdg.hasFDerivAt.comp (0:sl3) (hasFDerivAt_prodMk_right (q g) (0:sl3))
 have o:mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 = fderiv ℝ (fun y:sl3=>f (g*j.symm y)) 0:=by
   have r:ContMDiff zM zM ∞ (fun h:SL3=>g*h):=contMDiff_const.mul contMDiff_id
   have s:MDifferentiableAt zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 :=(ContMDiffAt.comp (I':=zM) 1 (hf (g*1)) (r 1)).mdifferentiableAt i0
   have d:j 1=0:=by rw[←J,j.right_inv c]
   have n:(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1:sl3 →L[ℝ] F) = fderivWithin ℝ (fun y:sl3=>f (g*j.symm y)) (Set.range (zM)) (j 1) :=@if_pos _ (Classical.propDecidable _) s (sl3 →L[ℝ] F) _ 0
   rw[n,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ,d]
 rw[o,Q.fderiv];rfl
lemma z1o {E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ℝ}(hf:ContDiff ℝ (∞:ℕ∞ω) f) (X:sl3) : ContMDiff 𝓘(ℝ,E) zM ∞ (fun x=>ze (f x•X)) :=
 z0O (z6.contDiff.comp (zm.comp (z3R.subtypeL.contDiff.comp (hf.smul contDiff_const)))).contMDiff
lemma za {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F] {f:SL3→F}(hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (X:sl3) : HasDerivAt (fun t:ℝ=>f (ze (t•X))) (mfderiv zM 𝓘(ℝ,F) f 1 (z2.symm X)) 0:=by
 have hγ : ContMDiff zR zM ∞ (fun t:ℝ=>ze (t•X)) :=z1o contDiff_id (z2 X)
 have j:ze ((0:ℝ)•X)=1:=by apply SL3.ext;simp[ze];rfl
 have J:=mfderiv_comp (I:=zR) (I':=zM) (I'' := 𝓘(ℝ,F)) (0:ℝ)
  (by rw[j];exact (hf 1).mdifferentiableAt i0) (hγ.mdifferentiableAt i0)
 have y:ContMDiffAt zR 𝓘(ℝ,F) ∞ (f∘fun t:ℝ=>ze (t•X)) 0 :=
  ContMDiffAt.comp (I':=zM) 0 (by rw[j];exact hf 1) hγ.contMDiffAt
 have q:HasDerivAt (fun t:ℝ=>f (ze (t•X)))
   (fderiv ℝ (f∘fun t:ℝ=>ze (t•X)) 0 1) 0 :=
  ((contMDiffAt_iff_contDiffAt.mp y).differentiableAt i0).hasFDerivAt.hasDerivAt
 refine q.congr_deriv ?_
 rw[←mfderiv_eq_fderiv,J,j];change (mfderiv zM 𝓘(ℝ,F) f 1) (mfderiv zR zM (fun t:ℝ=>ze (t•X)) 0 (1:ℝ))=_
 rw[z1M];rfl
lemma z53 (X:sl3):(ze X)⁻¹ = ze (-X) :=
 mul_left_cancel (a:=ze X)<|by
  rw[mul_inv_cancel];apply SL3.ext
  have hc:Commute (X.1:Mat3) (-X.1):=(Commute.refl X.1).neg_right;have he:=(NormedSpace.exp_add_of_commute hc).symm;rw[add_neg_cancel,NormedSpace.exp_zero] at he;exact he.symm
lemma zl {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F]
  {f:SL3→F}(hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (X:sl3) :
  HasDerivAt (fun t:ℝ=>f (ze (-(t•X))))
   (mfderiv zM 𝓘(ℝ,F) (fun h=>f h⁻¹) 1 (z2.symm X)) 0:=by
 have q:(fun t:ℝ=>f (ze (-(t•X))))=fun t:ℝ=>f (ze (t•X))⁻¹ := by
  ext t;rw[z53]
 rw[q];exact za (hf.comp contMDiff_id.inv) X
def smoothVec:Submodule ℂ H0 :=
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0;have _ : IsScalarTower ℝ ℂ H0:=IsScalarTower.restrictScalars ℝ ℂ H0;have _ : ContinuousSMul ℝ H0:=IsScalarTower.continuousSMul ℂ
 { carrier:={x:H0 | ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3=>pi0 g x)}
   zero_mem':=by
     change ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3=>pi0 g 0)
     have hc:ContMDiff zM 𝓘(ℝ,H0) ∞ (fun _ : SL3=>(0:H0)):=contMDiff_const
     simpa only[map_zero] using hc
   add_mem':=fun {x y} hx hy=>by
     change ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3=>pi0 g (x+y))
     simpa only[Pi.add_def,map_add] using hx.add hy
   smul_mem':=fun c {x} hx=>by
     let L:H0 →L[ℝ] H0:=(ContinuousLinearMap.lsmul ℂ ℂ (E:=H0) c).restrictScalars ℝ;change ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3=>pi0 g (c•x))
     have h1:ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3=>L (pi0 g x)) :=L.contDiff.contMDiff.comp hx
     exact h1.congr fun g=>(pi0 g).map_smul c x }
lemma z6f {V:Type*}[NormedAddCommGroup V] [NormedSpace ℂ V]
  (ρ : SL3 →* (V ≃ₗᵢ[ℂ] V)) {x:V}
  (hx:let _ : NormedSpace ℝ V:=NormedSpace.restrictScalars ℝ ℂ V
     ContMDiff zM 𝓘(ℝ,V) ∞ (fun h:SL3 => ρ h x))
  (X:GLA0) (g:SL3) :
  let _ : NormedSpace ℝ V:=NormedSpace.restrictScalars ℝ ℂ V
  ρ g (mfderiv zM 𝓘(ℝ,V) (fun h:SL3 => ρ h x) 1 X) = mfderiv zM 𝓘(ℝ,V) (fun h:SL3 => ρ (g*h) x) 1 X:=by
 let _ : NormedSpace ℝ V:=NormedSpace.restrictScalars ℝ ℂ V
 let y:V →L[ℝ] V :=
  ((ρ g).toLinearEquiv.toLinearMap.restrictScalars ℝ).mkContinuous 1
   (fun v=>by rw[one_mul];exact ((ρ g).norm_map v).le)
 have J:=za hx (z2 X)
 have j:=za (hx.comp (contMDiff_const (c:=g).mul contMDiff_id))
  (z2 X)
 simp only[LieEquiv.symm_apply_apply] at J j
 have q:HasDerivAt (fun t:ℝ=>y (ρ (ze (t•(z2 X:sl3))) x))
   (y (mfderiv zM 𝓘(ℝ,V) (fun h => ρ h x) 1 X)) 0 :=
  y.hasFDerivAt.comp_hasDerivAt 0 J
 exact (q.congr_of_eventuallyEq (Eventually.of_forall fun t=>by
  change ρ (g*_) x = ρ g (ρ _ x);rw[map_mul];rfl)).unique j
lemma z48 (x:smoothVec) (X:GLA0) (g:SL3) :
  let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0
  pi0 g (mfderiv zM 𝓘(ℝ,H0) (fun h:SL3=>pi0 h (x:H0)) 1 X) = mfderiv zM 𝓘(ℝ,H0) (fun h:SL3=>pi0 (g*h) (x:H0)) 1 X :=
 z6f pi0 x.2 X g
def z1p (X:GLA0) (x:smoothVec):smoothVec :=
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0
 ⟨mfderiv zM 𝓘(ℝ,H0) (fun h:SL3=>pi0 h (x:H0)) 1 X,(z2J (x.2:ContMDiff zM 𝓘(ℝ,H0) ∞ _) X).congr fun g=>z48 x X g⟩
lemma z3n {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F] {f g k:SL3→F}(hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (hg:ContMDiff zM 𝓘(ℝ,F) ∞ g) (hk:∀ h,k h=f h+g h) (X:GLA0) : (show F from mfderiv zM 𝓘(ℝ,F) k 1 X) = (show F from mfderiv zM 𝓘(ℝ,F) f 1 X)+(show F from mfderiv zM 𝓘(ℝ,F) g 1 X):=by
 rw[show k=fun h=>f h+g h from funext hk]
 have q:=za hf (z2 X);have y:=za hg (z2 X);have j:=za (show ContMDiff zM 𝓘(ℝ,F) ∞ (fun h=>f h+g h) from hf.add hg) (z2 X)
 rw[LieEquiv.symm_apply_apply] at q y j;exact j.unique (HasDerivAt.add q y)
lemma z5C {F:Type*}[NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {f k:SL3→F} (hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (c:ℂ) (hk:∀ h,k h=c•f h) (X:GLA0) : (show F from mfderiv zM 𝓘(ℝ,F) k 1 X) = c•(show F from mfderiv zM 𝓘(ℝ,F) f 1 X):=by
 rw[show k=fun h=>c•f h from funext hk]
 have j:ContMDiff zM 𝓘(ℝ,F) ∞ (fun h=>c•f h) :=(((c•ContinuousLinearMap.id ℂ F).restrictScalars ℝ).contDiff).contMDiff.comp hf
 have q:=za hf (z2 X);have y:=za j (z2 X);rw[LieEquiv.symm_apply_apply] at q y;exact y.unique (HasDerivAt.const_smul c q)
lemma z6V (X:GLA0) (x y:smoothVec):z1p X (x+y)=z1p X x+z1p X y:=by
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0;exact zB (z3n x.2 y.2 (fun h=>(pi0 h).map_add (x:H0) (y:H0)) X)
lemma z6O (X:GLA0) (c:ℂ) (x:smoothVec):z1p X (c•x)=c•z1p X x:=by
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0;have _ : IsScalarTower ℝ ℂ H0:=IsScalarTower.restrictScalars ℝ ℂ H0;exact zB (z5C x.2 c (fun h=>(pi0 h).map_smul c (x:H0)) X)
def dPi:GLA0 →ₗ[ℝ] Module.End ℂ smoothVec :=
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0
 { toFun:=fun X=>{ toFun:=z1p X,map_add':=z6V X,map_smul':=z6O X }
   map_add':=fun X Y=>LinearMap.ext fun _=>zB (map_add _ X Y)
   map_smul':=fun r X=>LinearMap.ext fun x=>zB (map_smul (mfderiv zM 𝓘(ℝ,H0) (fun h=>pi0 h (x:H0)) 1) r X) }
lemma z28 {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F]
  (f:SL3→F) (hf:ContMDiff zM 𝓘(ℝ,F) ∞ f) (X Y:GLA0)
  (fX fY:SL3→F)
  (hX:∀ g,(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 X:F)=fX g)
  (hY:∀ g,(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 Y:F)=fY g) :
  (mfderiv zM 𝓘(ℝ,F) f 1 ⁅X,Y⁆ : F) = (show F from mfderiv zM 𝓘(ℝ,F) fY 1 X)-(show F from mfderiv zM 𝓘(ℝ,F) fX 1 Y):=by
 have h:=z2f f hf X Y;have j:(fun g=>(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 X:F))=fX:=funext hX
 have J:(fun g=>(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 Y:F))=fY:=funext hY
 let q:F→F→F:=fun a b=>a-b
 have y:(mfderiv zM 𝓘(ℝ,F) f 1 ⁅X,Y⁆ : F) = q (mfderiv zM 𝓘(ℝ,F) (fun g=>(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 Y:F)) 1 X)
   (mfderiv zM 𝓘(ℝ,F) (fun g=>(mfderiv zM 𝓘(ℝ,F) (fun h=>f (g*h)) 1 X:F)) 1 Y):=h
 rw[J,j] at y;exact y
lemma z6W (X Y:GLA0) (x:smoothVec) : (z1p ⁅X,Y⁆ x:H0)=(z1p X (z1p Y x):H0)-(z1p Y (z1p X x):H0):=by
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0
 exact z28 (fun g=>pi0 g (x:H0)) x.2 X Y
  (fun g=>pi0 g (z1p X x:H0)) (fun g=>pi0 g (z1p Y x:H0))
  (fun g=>(z48 x X g).symm) (fun g=>(z48 x Y g).symm)
lemma z72 (X Y:GLA0):dPi ⁅X,Y⁆ = dPi X*dPi Y-dPi Y*dPi X :=
 LinearMap.ext fun x=>zB (by
  change (z1p ⁅X,Y⁆ x:H0)=(z1p X (z1p Y x):H0)-(z1p Y (z1p X x):H0)
  exact z6W X Y x)
def z73 {V:Type*}[AddCommGroup V] [Module ℂ V] (f:GLA0 →ₗ[ℝ] Module.End ℂ V) (hf:∀ X Y,f ⁅X,Y⁆ = f X*f Y-f Y*f X) : Env0 →ₐ[ℂ] Module.End ℂ V:=z38 f hf
lemma liftEnd_ιG_apply {V:Type*}[AddCommGroup V] [Module ℂ V]
  (f:GLA0 →ₗ[ℝ] Module.End ℂ V) (hf:∀ X Y,f ⁅X,Y⁆ = f X*f Y-f Y*f X)
  (X:GLA0) (x:V):z73 f hf (ιG X) x=f X x :=
 congrArg (fun T:Module.End ℂ V=>T x) (liftUEA_ιG f hf X)
def z1i:Env0 →ₐ[ℂ] Module.End ℂ smoothVec :=z73 dPi z72
lemma piUEA_ιG_coe_aux (X:GLA0) (x:smoothVec):(z1i (ιG X) x:H0)=(dPi X x:H0) :=congrArg Subtype.val (liftEnd_ιG_apply dPi z72 X x)
lemma z6n (u:Env0) (x y:smoothVec) : @inner ℂ H0 _ (z1i u x:H0) (y:H0) = @inner ℂ H0 _ (x:H0) (z1i (z1Y u) y:H0):=by
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0;have _ : IsScalarTower ℝ ℂ H0:=IsScalarTower.restrictScalars ℝ ℂ H0;have _ : ContinuousSMul ℝ H0:=IsScalarTower.continuousSMul ℂ
 revert x y
 refine z2p (P:=fun u=>∀ x y:smoothVec,@inner ℂ H0 _ (z1i u x:H0) (y:H0)=@inner ℂ H0 _ (x:H0) (z1i (z1Y u) y:H0))
  (fun x y=>by simp[z5z]) (fun X x y => ?_)
  (fun {a b} ha hb x y=>by
   simp only[map_add,z5A,LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,ha x y,hb x y])
  (fun c {a} ha x y=>by
   simp only[map_smul,z47,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,ha x y])
  (fun {a b} ha hb x y=>by
   rw[map_mul,z3P,map_mul,Module.End.mul_apply,Module.End.mul_apply,ha,hb]) u
 set A:sl3:=z2 X with hA_def
 have Y:=za x.2 A;have Q:=za y.2 A;have J:z2.symm A=X:=z2.symm_apply_apply X;rw[J] at Y Q
 have d:pi0 (ze ((0:ℝ)•A))=LinearIsometryEquiv.refl ℂ H0:=by
  rw[zero_smul,show ze 0=1 from SL3.ext (by simp[ze];rfl),map_one];rfl
 have j:=Y.inner ℂ Q
 rw[show (fun t:ℝ=>@inner ℂ H0 _ (pi0 (ze (t•A)) (x:H0)) (pi0 (ze (t•A)) (y:H0))) =
  fun _=>@inner ℂ H0 _ (x:H0) (y:H0) from funext fun t=>(pi0 _).inner_map_map _ _,d] at j
 have q:@inner ℂ H0 _ (x:H0) (dPi X y:H0) + @inner ℂ H0 _ (dPi X x:H0) (y:H0)=0:=j.unique (hasDerivAt_const 0 _);change @inner ℂ H0 _ (z1i (ιG X) x:H0) (y:H0) = @inner ℂ H0 _ (x:H0) (z1i (z1Y (ιG X)) y:H0);rw[starU_ιG,map_neg,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_right,piUEA_ιG_coe_aux,piUEA_ιG_coe_aux];exact eq_neg_of_add_eq_zero_right q
lemma z3Q {f g:SL3→ℂ}(hf:ContMDiff zM zC ∞ f) (hg:ContMDiff zM zC ∞ g) : ContMDiff zM zC ∞ (fun x=>f x*g x) :=
 ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff).contMDiff.comp (hf.prodMk_space hg)
lemma z5k {f:SL3→ℂ}(hf:ContMDiff zM zC ∞ f) (c:ℂ) (X:GLA0) : (show ℂ from mfderiv zM zC (fun h=>c*f h) 1 X) = c*(show ℂ from mfderiv zM zC f 1 X):=by
 have q:=za hf (z2 X);have y:=za (z3Q (contMDiff_const (c:=c)) hf) (z2 X);rw[LieEquiv.symm_apply_apply] at q y;exact y.unique (HasDerivAt.const_mul c q)
def Cinf:Submodule ℂ (SL3→ℂ) where
 carrier:={F | ContMDiff zM zC ∞ F}
 zero_mem':=contMDiff_const
 add_mem' ha hb:=ha.add hb
 smul_mem' _ {_} ha:=z3Q contMDiff_const ha
lemma zt (F:Cinf):ContMDiff zM zC ∞ F.1:=F.2
def dR:GLA0 →ₗ[ℝ] Module.End ℂ Cinf where
 toFun X :=
   { toFun:=fun F =>
       ⟨fun g=>mfderiv zM zC (fun h=>F.1 (g*h)) 1 X,z2J (zt F) X⟩
     map_add':=fun F G=>zB<|funext fun g=>z3n ((zt F).comp ((contMDiff_const (c:=g)).mul contMDiff_id)) ((zt G).comp ((contMDiff_const (c:=g)).mul contMDiff_id)) (fun _=>rfl) X
     map_smul':=fun c F=>zB<|funext fun g=>z5k ((zt F).comp ((contMDiff_const (c:=g)).mul contMDiff_id)) c X }
 map_add' X Y:=LinearMap.ext fun _=>zB<|funext fun _=>map_add _ X Y
 map_smul' r X:=LinearMap.ext fun F=>zB<|funext fun g => map_smul (mfderiv zM zC (fun h=>F.1 (g*h)) 1) r X
lemma z7k (X Y:GLA0):dR ⁅X,Y⁆ = dR X*dR Y-dR Y*dR X :=
 LinearMap.ext fun F=>zB<|funext fun g=>by
  exact z28 (fun h=>F.1 (g*h))
   ((zt F).comp (contMDiff_const.mul contMDiff_id)) X Y
   (fun k=>(dR X F).1 (g*k)) (fun k=>(dR Y F).1 (g*k))
   (fun k=>congrArg (fun fn=>(mfderiv zM zC fn 1 X:ℂ)) (funext fun m=>by rw[mul_assoc]))
   (fun k=>congrArg (fun fn=>(mfderiv zM zC fn 1 Y:ℂ)) (funext fun m=>by rw[mul_assoc]))
lemma z7n (X:GLA0) (F:Cinf):ContMDiff zM zC ∞ (fun g=>(mfderiv zM zC (fun h=>F.1 (h⁻¹ * g)) 1 X:ℂ)) :=((z2J ((zt F).comp contMDiff_id.inv) X).comp contMDiff_id.inv).congr fun g =>
  congrArg (fun fn=>(mfderiv zM zC fn 1 X:ℂ)) (funext fun h=>congrArg F.1 ((_root_.mul_inv_rev g⁻¹ h).trans (congrArg (h⁻¹ * ·) (inv_inv g))).symm)
def dL:GLA0 →ₗ[ℝ] Module.End ℂ Cinf where
 toFun X :=
   { toFun:=fun F=>⟨fun g=>mfderiv zM zC (fun h=>F.1 (h⁻¹ * g)) 1 X,z7n X F⟩
     map_add':=fun F G=>zB<|funext fun g=>z3n ((zt F).comp (contMDiff_id.inv.mul (contMDiff_const (c:=g)))) ((zt G).comp (contMDiff_id.inv.mul (contMDiff_const (c:=g)))) (fun _=>rfl) X
     map_smul':=fun c F=>zB<|funext fun g=>z5k ((zt F).comp (contMDiff_id.inv.mul (contMDiff_const (c:=g)))) c X }
 map_add' X Y:=LinearMap.ext fun _=>zB<|funext fun _=>map_add _ X Y
 map_smul' r X:=LinearMap.ext fun F=>zB<|funext fun g=>map_smul (mfderiv zM zC (fun h=>F.1 (h⁻¹ * g)) 1) r X
lemma z7l (X Y:GLA0):dL ⁅X,Y⁆ = dL X*dL Y-dL Y*dL X :=
 LinearMap.ext fun F=>zB<|funext fun g=>by
  exact z28 (fun h=>F.1 (h⁻¹ * g))
   ((zt F).comp (contMDiff_id.inv.mul contMDiff_const)) X Y
   (fun k=>(dL X F).1 (k⁻¹ * g)) (fun k=>(dL Y F).1 (k⁻¹ * g))
   (fun k=>congrArg (fun fn=>(mfderiv zM zC fn 1 X:ℂ)) (funext fun m=>by rw[_root_.mul_inv_rev,mul_assoc]))
   (fun k=>congrArg (fun fn=>(mfderiv zM zC fn 1 Y:ℂ)) (funext fun m=>by rw[_root_.mul_inv_rev,mul_assoc]))
def opR:Env0 →ₐ[ℂ] Module.End ℂ Cinf:=z38 (A:=Module.End ℂ Cinf) dR z7k
def opL:Env0 →ₐ[ℂ] Module.End ℂ Cinf:=z38 (A:=Module.End ℂ Cinf) dL z7l
lemma z6X (X Y:GLA0) (G:Cinf):dL X (dR Y G)=dR Y (dL X G) :=
 zB<|funext fun g=>by
   let Xs:sl3:=z2 X;let Ys:sl3:=z2 Y;let Φ : ℝ×ℝ→ℂ:=fun p=>G.1 (ze ((-p.1)•Xs)*g*ze (p.2•Ys))
   have hns:∀ s:ℝ,(-s)•Xs = -(s•Xs):=fun s=>neg_smul s Xs
   have hΦ : ContDiff ℝ (∞:ℕ∞ω) Φ := contMDiff_iff_contDiff.mp<|(zt G).comp <| ((z1o contDiff_fst.neg Xs).mul contMDiff_const).mul (z1o contDiff_snd Ys)
   have hsym:=(hΦ.contDiffAt (x:=(0,0))).isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le (by norm_cast)) (1,0) (0,1)
   have hpL:∀ t:ℝ,HasDerivAt (fun s:ℝ=>(s,t)) ((1:ℝ),(0:ℝ)) 0 :=fun t=>(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
   have hpR:∀ s:ℝ,HasDerivAt (fun t:ℝ=>(s,t)) ((0:ℝ),(1:ℝ)) 0 :=fun s=>(hasDerivAt_const (0:ℝ) s).prodMk (hasDerivAt_id (0:ℝ))
   have h1:∀ s:ℝ,fderiv ℝ Φ (s,0) (0,1)=(dR Y G).1 (ze (-(s•Xs))*g):=fun s=>by
    have hd1:HasDerivAt (Φ ∘ fun t:ℝ=>(s,t)) (fderiv ℝ Φ (s,0) (0,1)) 0 :=(((hΦ.differentiable i0) (s,0)).hasFDerivAt).comp_hasDerivAt 0 (hpR s)
    have hd2:=za
     ((zt G).comp (contMDiff_const (c:=ze (-(s•Xs))*g).mul contMDiff_id)) Ys
    simp only[Ys,LieEquiv.symm_apply_apply] at hd2
    exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun t=>by
     change G.1 (ze ((-s)•Xs)*g*ze (t•Ys))=G.1 (ze (-(s•Xs))*g*ze (t•Ys))
     rw[hns s]))
   have h2:∀ t:ℝ,fderiv ℝ Φ (0,t) (1,0)=(dL X G).1 (g*ze (t•Ys)):=fun t=>by
    have hd1:HasDerivAt (Φ ∘ fun s:ℝ=>(s,t)) (fderiv ℝ Φ (0,t) (1,0)) 0 :=(((hΦ.differentiable i0) (0,t)).hasFDerivAt).comp_hasDerivAt 0 (hpL t)
    have hd2:=zl
     ((zt G).comp (contMDiff_id.mul (contMDiff_const (c:=g*ze (t•Ys))))) Xs
    simp only[Xs,LieEquiv.symm_apply_apply] at hd2
    exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun s=>by
     change G.1 (ze ((-s)•Xs)*g*ze (t•Ys))=G.1 (ze (-(s•Xs))*(g*ze (t•Ys)))
     rw[hns s,mul_assoc]))
   have hfd:Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m:=(∞:ℕ∞ω)) (by rfl)).differentiable i0
   let ev01:(ℝ×ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),(1:ℝ));let ev10:(ℝ×ℝ →L[ℝ] ℂ) →L[ℝ] ℂ:=ContinuousLinearMap.apply ℝ ℂ ((1:ℝ),(0:ℝ))
   have hl0:HasDerivAt ((fderiv ℝ Φ)∘fun s:ℝ=>(s,(0:ℝ)))
     (fderiv ℝ (fderiv ℝ Φ) (0,0) (1,0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f:=fun s:ℝ=>(s,(0:ℝ))) 0 ((hfd (0,0)).hasFDerivAt) (hpL 0)
   have hr0:HasDerivAt ((fderiv ℝ Φ)∘fun t:ℝ=>((0:ℝ),t))
     (fderiv ℝ (fderiv ℝ Φ) (0,0) (0,1)) 0 :=
    ((hfd (0,0)).hasFDerivAt).comp_hasDerivAt 0 (hpR 0)
   have hl:HasDerivAt (fun s:ℝ=>fderiv ℝ Φ (s,0) (0,1))
     (fderiv ℝ (fderiv ℝ Φ) (0,0) (1,0) (0,1)) 0:=ev01.hasFDerivAt.comp_hasDerivAt 0 hl0
   have hr:HasDerivAt (fun t:ℝ=>fderiv ℝ Φ (0,t) (1,0))
     (fderiv ℝ (fderiv ℝ Φ) (0,0) (0,1) (1,0)) 0:=ev10.hasFDerivAt.comp_hasDerivAt 0 hr0
   have hsym:fderiv ℝ (fderiv ℝ Φ) (0,0) (1,0) (0,1) = fderiv ℝ (fderiv ℝ Φ) (0,0) (0,1) (1,0) :=hΦ.contDiffAt.isSymmSndFDerivAt
     (minSmoothness_of_isRCLikeNormedField.trans_le (by norm_cast)) (1,0) (0,1)
   have hl1:=hl.congr_of_eventuallyEq (Eventually.of_forall fun s=>(h1 s).symm)
   have hr1:=hr.congr_of_eventuallyEq (Eventually.of_forall fun t=>(h2 t).symm)
   have hl':=zl ((zt (dR Y G)).comp (contMDiff_id.mul (contMDiff_const (c:=g)))) Xs;have hr':=za ((zt (dL X G)).comp (contMDiff_const (c:=g).mul contMDiff_id)) Ys;simp only[Xs,Ys,LieEquiv.symm_apply_apply] at hl' hr';change (mfderiv zM zC (fun h=>(dR Y G).1 (h⁻¹ * g)) 1 X:ℂ) = mfderiv zM zC (fun h=>(dL X G).1 (g*h)) 1 Y
   exact (hl'.unique hl1).trans (hsym.trans (hr1.unique hr'))
lemma z6v (u v:Env0) (F:Cinf):opL u (opR v F)=opR v (opL u F):=by
 have q:∀ w:Env0,∀ G:Cinf,opL u (opR w G)=opR w (opL u G):=by
  refine z2p (P:=fun u=>∀(w:Env0) (G:Cinf),opL u (opR w G)=opR w (opL u G)) (fun w G=>by simp) (fun X w => ?_)
   (fun ha hb w G=>by simp only[map_add,LinearMap.add_apply,ha w G,hb w G])
   (fun c {_} ha w G=>by simp only[map_smul,LinearMap.smul_apply,ha w G])
   (fun ha hb w G=>by simp only[map_mul,Module.End.mul_apply,hb w G,ha w]) u
  refine z2p (P:=fun w=>∀ G:Cinf,opL (ιG X) (opR w G)=opR w (opL (ιG X) G)) (fun G=>by simp) (fun Y G=>by simpa[opL,opR,liftUEA_ιG] using z6X X Y G)
   (fun ha hb G=>by simp only[map_add,LinearMap.add_apply,ha G,hb G])
   (fun c {_} ha G=>by simp only[map_smul,LinearMap.smul_apply,ha G])
   (fun ha hb G=>by simp only[map_mul,Module.End.mul_apply,←ha,←hb]) w
 exact q v F
def z5V (g:SL3):Mat3ˣ :=⟨g.1,(g⁻¹).1,congrArg SL3.val (mul_inv_cancel g),congrArg SL3.val (inv_mul_cancel g)⟩
def z2x (g:SL3):sl3 →ₗ[ℝ] sl3 where
 toFun X:=⟨g.1*X.1*(g⁻¹).1,by
  change (g.1*X.1*(g⁻¹).1).trace=0
  rw[trace_mul_comm,←Matrix.mul_assoc,
   show (g⁻¹).1*g.1=1 from congrArg SL3.val (inv_mul_cancel g),Matrix.one_mul];exact X.2⟩
 map_add' X Y:=zB (by change g.1*(X.1+Y.1)*(g⁻¹).1=g.1*X.1*(g⁻¹).1+g.1*Y.1*(g⁻¹).1;rw[Matrix.mul_add,Matrix.add_mul])
 map_smul' r X:=zB (by
  change g.1*(r•X.1)*(g⁻¹).1=r•(g.1*X.1*(g⁻¹).1)
  simp)
lemma z79 (g:SL3) (X Y:sl3):z2x g ⁅X,Y⁆ = ⁅z2x g X,z2x g Y⁆ :=
 zB<|by
   have h1:(g⁻¹).1*g.1=1:=congrArg SL3.val (inv_mul_cancel g);change g.1*(X.1*Y.1-Y.1*X.1)*(g⁻¹).1 = (g.1*X.1*(g⁻¹).1)*(g.1*Y.1*(g⁻¹).1)-(g.1*Y.1*(g⁻¹).1)*(g.1*X.1*(g⁻¹).1)
   calc g.1*(X.1*Y.1-Y.1*X.1)*(g⁻¹).1
       = g.1*X.1*1*Y.1*(g⁻¹).1-g.1*Y.1*1*X.1*(g⁻¹).1:=by simp only[mul_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
     _=_:=by rw[←h1];simp only[Matrix.mul_assoc]
def z5W {A:Type*}[Ring A] [Algebra ℂ A] (f:sl3 →ₗ[ℝ] A) (hf:∀ X Y:sl3,f ⁅X,Y⁆ = f X*f Y-f Y*f X):Env0 →ₐ[ℂ] A :=
 z38 (A:=A) (f.comp z2.toLinearMap) (fun X Y=>by simp[z2.map_lie,hf])
lemma liftSl3_ιS {A:Type*}[Ring A] [Algebra ℂ A] (f:sl3 →ₗ[ℝ] A) (hf:∀ X Y:sl3,f ⁅X,Y⁆ = f X*f Y-f Y*f X) (X:sl3) : z5W f hf (ιS X)=f X:=by simp[z5W, ιS,liftUEA_ιG]
def z2c (g:SL3):Env0 →ₐ[ℂ] Env0 :=z5W
   { toFun:=fun X => ιS (z2x g X)
     map_add':=fun X Y=>by simp[map_add, ιS_add]
     map_smul':=fun r X=>by
       change ιS (z2x g (r•X))=(r:ℂ) • ιS (z2x g X);rw[map_smul, ιS_smul] }
   (fun X Y=>by change ιS (z2x g ⁅X,Y⁆)=_;rw[z79, ιS_lie];rfl)
lemma AdUEA_ιS (g:SL3) (X:sl3):z2c g (ιS X) = ιS (z2x g X):=liftSl3_ιS _ _ X
lemma z5D:z2c 1=AlgHom.id ℂ Env0 :=
 z3v fun X=>by
  have : ιG X = ιS (z2 X):=congrArg ιG (z2.symm_apply_apply X).symm;rw[this,AdUEA_ιS];congr 1;apply zB;simp[z2x,z1r]
lemma z5E (g h:SL3):z2c (g*h)=(z2c g).comp (z2c h) :=
 z3v fun X=>by
  have : ιG X = ιS (z2 X):=congrArg ιG (z2.symm_apply_apply X).symm;rw[this,AlgHom.comp_apply,AdUEA_ιS,AdUEA_ιS,AdUEA_ιS]
  congr 1;apply zB;simp[z2x,_root_.mul_inv_rev,zd,Matrix.mul_assoc]
lemma z6g (u:Env0) (F:Cinf) (g:SL3) : (opL u F).1 g=(opR (z2c g⁻¹ (z0q u)) F).1 g:=by
 revert F
 refine z2p (P:=fun u=>∀ F:Cinf,(opL u F).1 g=(opR (z2c g⁻¹ (z0q u)) F).1 g) (fun F=>by simp[z3M]) (fun X F => ?_)
  (fun ha hb F=>by simp only[z3N,map_add,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,ha F,hb F])
  (fun c {_} ha F=>by simp only[z2H,map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,ha F])
  (fun {a b} ha hb F=>by
   rw[map_mul,Module.End.mul_apply,ha (opL b F),←z6v b _ F,hb (opR _ F),z2I,map_mul,map_mul,Module.End.mul_apply]) u
 let q:sl3:=z2 X
 have hX : ιG X = ιS q:=by simp[ιS,q]
 rw[hX,antiU_ιS,map_neg,AdUEA_ιS,← ιS_neg];have f:=zl ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=g)))) q;have l:=za ((zt F).comp (contMDiff_const (c:=g).mul contMDiff_id)) (-z2x g⁻¹ q)
 have j:(fun t:ℝ=>F.1 (ze (-(t•q))*g)) =
   fun t:ℝ=>F.1 (g*ze (t•(-z2x g⁻¹ q))):=funext fun t=>by
  exact congrArg F.1 (SL3.ext (by
  have e:=NormedSpace.exp_units_conj' (z5V g) (-(t•q.1));have Y:(ze (-(t•q))).1=exp (-(t•q.1)):=rfl
  have Q:(ze (t•(-z2x g⁻¹ q))).1=exp (t•(-((g⁻¹).1*q.1*g.1))):=congrArg exp (congrArg (fun M:Mat3=>t•(-M)) (by change (g⁻¹).1*q.1*((g⁻¹)⁻¹).1=_;rw[inv_inv]))
  rw[zd,zd,Y,Q]
  have ha:t•(-((g⁻¹).1*q.1*g.1))=(z5V g⁻¹).val*(-(t•q.1))*(z5V g).val:=by
   simp[z5V]
  have y:(g⁻¹).1*exp (-(t•q.1))*g.1 =
    exp (t•(-((g⁻¹).1*q.1*g.1))):=by rw[ha];exact e.symm
  rw[←y,←Matrix.mul_assoc,←Matrix.mul_assoc,
   show g.1*(g⁻¹).1=1 from congrArg SL3.val (mul_inv_cancel g),Matrix.one_mul]))
 have J:(mfderiv zM zC (fun h=>F.1 (h⁻¹ * g)) 1 X:ℂ) = mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm (-z2x g⁻¹ q)) :=(f.congr_of_eventuallyEq (Eventually.of_forall fun t=>(congrFun j t).symm)).unique l
 have k:(opL (ιG X) F).1 g=mfderiv zM zC (fun h=>F.1 (h⁻¹ * g)) 1 X:=by
  simp only[opL,liftUEA_ιG];rfl
 have d:(opR (ιS (-z2x g⁻¹ q)) F).1 g = mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm (-z2x g⁻¹ q)):=by
  simp only[opR, ιS,liftUEA_ιG];rfl
 have hX : ιS q = ιG X:=by simp[ιS,q]
 rw[hX,k,d,J]
def adU (X:sl3):Module.End ℂ Env0 where
 toFun u := ιS X*u-u * ιS X
 map_add' u v:=by simp only[mul_add,add_mul,sub_eq_add_neg,neg_add_rev];abel
 map_smul' c u:=by
  simp only[RingHom.id_apply,smul_sub,Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
lemma adU_ιS (X Y:sl3):adU X (ιS Y) = ιS ⁅X,Y⁆ := (ιS_lie X Y).symm
lemma z6w (X:sl3) (u v:Env0):adU X (u*v)=adU X u*v+u*adU X v:=by
 change ιS X*(u*v)-u*v * ιS X=(ιS X*u-u * ιS X)*v+u*(ιS X*v-v * ιS X);simp only[mul_sub,sub_mul,mul_assoc];abel
lemma z4w (X:sl3):∀(m:ℕ) (u v:Env0),((adU X)^m) (u*v) = ∑ k∈Finset.range (m+1),(m.choose k:ℂ)•(((adU X)^k) u*((adU X)^(m-k)) v)
 | 0,u,v=>by simp
 | m+1,u,v=>by
   rw[pow_succ',Module.End.mul_apply,z4w X m u v,map_sum];simp_rw[map_smul,z6w,smul_add,sum_add_distrib]
   have hs1 : ∑ k∈Finset.range (m+1),(m.choose k:ℂ)•(adU X (((adU X)^k) u)*((adU X)^(m-k)) v) = ∑ k∈Finset.range (m+1),(m.choose k:ℂ)•(((adU X)^(k+1)) u*((adU X)^(m+1-(k+1))) v) :=
     sum_congr rfl fun k _=>by simp[pow_succ']
   have hs2 : ∑ k∈Finset.range (m+1),(m.choose k:ℂ)•(((adU X)^k) u*adU X (((adU X)^(m-k)) v)) = ∑ k∈Finset.range (m+1),(m.choose k:ℂ)•(((adU X)^k) u*((adU X)^(m+1-k)) v) :=
     sum_congr rfl fun k hk=>by
       rw[Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk)),pow_succ'];rfl
   rw[hs1,hs2];rw[Finset.sum_range_succ' (fun k=>(m.choose k:ℂ)•((adU X^k) u*(adU X^(m+1-k)) v)) m,sum_range_succ (fun k=>(m.choose k:ℂ)•((adU X^(k+1)) u*(adU X^(m+1-(k+1))) v)) m,Finset.sum_range_succ' (fun k=>((m+1).choose k:ℂ)•((adU X^k) u*(adU X^(m+1-k)) v)) (m+1),sum_range_succ (fun k=>((m+1).choose (k+1):ℂ)•((adU X^(k+1)) u*(adU X^(m+1-(k+1))) v)) m]
   simp only[Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_smul,pow_zero,Module.End.one_apply,Nat.sub_zero,Nat.sub_self,Nat.choose_succ_succ,Nat.cast_add,add_smul,sum_add_distrib];abel
lemma z5F (i j:Fin 3) (hij:i≠j) (u:Env0) :
   let E:=z07 i j hij
   ∃ N:ℕ,(∀ k≥N,((adU E)^k) u=0) ∧ ∀ t:ℝ,z2c (z5 i j hij t) u = ∑ k∈Finset.range N,(((t^k/(k.factorial:ℝ):ℝ):ℂ))•((adU E)^k) u:=by
 have g:∀ s1 s2:ℝ,Matrix.single i j s1*Matrix.single i j s2=(0:Mat3) :=
   fun s1 s2=>by
     ext a b;rw[mul_apply,Matrix.zero_apply];refine sum_eq_zero fun c _ => ?_
     simp only[Matrix.single_apply];split_ifs with h1 e
     · exact absurd (e.1.trans h1.2.symm) hij
     · exact mul_zero _
     · exact zero_mul _
     · exact zero_mul _
 intro E;have Q:E.1*E.1=0:=g 1 1
 have J:∀{w:Env0}{M K:ℕ},M≤K→(∀ k≥M,((adU E)^k) w=0)→∀ t:ℝ,∑ k∈Finset.range M,(((t^k/(k.factorial:ℝ):ℝ):ℂ))•((adU E)^k) w = ∑ k∈Finset.range K,(((t^k/(k.factorial:ℝ):ℝ):ℂ))•((adU E)^k) w :=
   fun v hw t=>Finset.sum_subset (Finset.range_mono v) fun k hk hkm=>by
     rw[hw k (Nat.not_lt.mp (hkm∘mem_range.mpr)),smul_zero]
 refine z2p (P:=fun w=>∃ N:ℕ,(∀ k≥N,((adU E)^k) w=0) ∧ ∀ t:ℝ,z2c (z5 i j hij t) w = ∑ k∈Finset.range N,(((t^k/(k.factorial:ℝ):ℝ):ℂ))•((adU E)^k) w)
   ⟨1,fun k hk=>by obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hk;rw[pow_succ,Module.End.mul_apply];simp[adU],
     fun t=>by simp⟩
   (fun X => ?_)
   (fun {a b} ⟨Na,ha0,ha⟩ ⟨Nb,hb0,hb⟩=>⟨max Na Nb,
     fun k hk=>by rw[map_add,ha0 k ((le_max_left _ _).trans hk),hb0 k ((le_max_right _ _).trans hk),add_zero],
     fun t=>by
       rw[map_add,ha t,hb t,J (le_max_left Na Nb) ha0 t,J (le_max_right Na Nb) hb0 t,← sum_add_distrib]
       exact sum_congr rfl fun k _=>by rw[map_add,smul_add]⟩)
   (fun c {a} ⟨Na,ha0,ha⟩=>⟨Na,fun k hk=>by rw[map_smul,ha0 k hk,smul_zero],
     fun t=>by rw[map_smul,ha t,Finset.smul_sum];refine sum_congr rfl fun k _ => ?_;rw[map_smul];exact smul_comm c _ _⟩)
   (fun {a b} ⟨Na,ha0,ha⟩ ⟨Nb,hb0,hb⟩=>⟨Na+Nb,
     fun k hk=>by
       rw[z4w];refine sum_eq_zero fun r hr => ?_
       by_cases h:r≥Na
       · rw[ha0 r h,zero_mul,smul_zero]
       · rw[hb0 (k-r) (by omega),mul_zero,smul_zero],
     fun t=>by
       rw[map_mul,ha t,hb t,Finset.sum_mul_sum];symm
       let y:ℕ×ℕ→Env0:=fun p =>
         ((((t^p.1/(p.1.factorial:ℝ))*(t^p.2/(p.2.factorial:ℝ)):ℝ):ℂ)) • (((adU E)^p.1) a*((adU E)^p.2) b)
       calc ∑ m∈Finset.range (Na+Nb),
             (((t^m/(m.factorial:ℝ):ℝ):ℂ))•((adU E)^m) (a*b)
           = ∑ m∈Finset.range (Na+Nb), ∑ r∈Finset.range (m+1),y (r,m-r) :=
             sum_congr rfl fun m _=>by
               rw[z4w,Finset.smul_sum];refine sum_congr rfl fun r hr => ?_
               dsimp only[y];rw[smul_smul];congr 1
               have d:r+(m-r)=m :=Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hr))
               have x:(m.choose r:ℝ)*(r.factorial:ℝ)*((m-r).factorial:ℝ) = (m.factorial:ℝ):=by
                 have l:=Nat.add_choose_mul_factorial_mul_factorial r (m-r);rw[d,←Nat.choose_symm_of_eq_add d.symm] at l
                 exact_mod_cast l
               have o:(r.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have n:((m-r).factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have A:(m.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
               have z:t^m=t^r*t^(m-r):=by rw[←pow_add,d]
               rw[←Complex.ofReal_natCast,←ofReal_mul];congr 1
               field_simp [o,n,A];rw[z,←x];ring
         _ = ∑ p∈(Finset.range (Na+Nb)).biUnion (fun m=>(Finset.range (m+1)).image fun r=>(r,m-r)),y p:=by
             rw[Finset.sum_biUnion]
             · refine sum_congr rfl fun m _=>(Finset.sum_image fun r1 _ r2 _ h => congrArg Prod.fst h).symm
             · intro m1 _ m2 _ hne;refine Finset.disjoint_left.mpr fun p h1 e=>hne ?_
               rcases Finset.mem_image.mp h1 with⟨r1,hr1,rfl⟩;rcases Finset.mem_image.mp e with⟨r2,hr2,he⟩;have L:=Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hr1));have H:=Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hr2));have:=congrArg (fun q:ℕ×ℕ=>q.1+q.2) he;dsimp only at this;omega
         _ = ∑ p∈Finset.range Na ×ˢ Finset.range Nb,y p:=by
             symm;refine Finset.sum_subset (fun p hp=>Finset.mem_biUnion.mpr ⟨p.1+p.2,mem_range.mpr
                 (by simp only[Finset.mem_product,mem_range] at hp;omega),
                 Finset.mem_image.mpr ⟨p.1,mem_range.mpr (by omega),by simp⟩⟩)
               fun p _ hnp => ?_
             simp only[Finset.mem_product,mem_range,not_and_or,not_lt] at hnp;rcases hnp with h | h
             · dsimp only[y];rw[ha0 p.1 h,zero_mul,smul_zero]
             · dsimp only[y];rw[hb0 p.2 h,mul_zero,smul_zero]
         _=_:=by
             rw[sum_product]
             exact sum_congr rfl fun r _=>sum_congr rfl fun s _=>by
               dsimp only[y]
               rw[ofReal_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]⟩) u
 let Y:sl3:=z2 X
 have F : ιG X = ιS Y:=by simp[ιS,Y]
 rw[F]
 have e : ⁅E, ⁅E,Y⁆⁆.1 = -((2:ℝ)•(E.1*Y.1*E.1)):=by
   change E.1*(E.1*Y.1-Y.1*E.1)-(E.1*Y.1-Y.1*E.1)*E.1=_
   have h1:E.1*(E.1*Y.1)=0:=by rw[←Matrix.mul_assoc,Q,Matrix.zero_mul]
   have h3:(Y.1*E.1)*E.1=0:=by rw[Matrix.mul_assoc,Q,Matrix.mul_zero]
   rw[Matrix.mul_sub,Matrix.sub_mul,h1,h3,two_smul];simp only[sub_eq_add_neg,neg_add_rev,mul_assoc];abel
 have h3:((adU E)^3) (ιS Y)=0:=by
   change adU E (adU E (adU E (ιS Y)))=0;rw[adU_ιS,adU_ιS,adU_ιS]
   have O : ⁅E, ⁅E, ⁅E,Y⁆⁆⁆ = 0:=zB<|by
     change E.1 * ⁅E, ⁅E,Y⁆⁆.1 - ⁅E, ⁅E,Y⁆⁆.1*E.1=0;rw[e];simp only[Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul]
     have D:E.1*(E.1*Y.1*E.1)=(E.1*E.1)*(Y.1*E.1):=by simp[Matrix.mul_assoc]
     have R:E.1*Y.1*E.1*E.1=(E.1*Y.1)*(E.1*E.1):=by simp[Matrix.mul_assoc]
     rw[D,R,Q];simp
   rw[O];simpa using ιS_smul 0 (0:sl3)
 refine⟨3,fun k hk=>by
   obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le hk
   rw[add_comm 3 m,pow_add,Module.End.mul_apply,h3,map_zero],fun t => ?_⟩
 have B:(z5 i j hij t)⁻¹ = z5 i j hij (-t) :=
   mul_left_cancel (a:=z5 i j hij t)<|by
     rw[mul_inv_cancel];apply SL3.ext
     rw[zd,z1r];simp only[z5,transvection]
     rw[add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,g t (-t),add_zero,add_assoc,
       show Matrix.single i j (-t)+Matrix.single i j t=(0:Mat3) by ext a b;simp only[Matrix.add_apply,Matrix.single_apply,Matrix.zero_apply];split_ifs<;>ring,add_zero]
 have f:∀ s:ℝ,(z5 i j hij s).1=1+s•E.1:=fun s=>by
   change 1+Matrix.single i j s=1+s•Matrix.single i j (1:ℝ);rw[Matrix.smul_single,smul_eq_mul,mul_one]
 have C:z2x (z5 i j hij t) Y=Y+t • ⁅E,Y⁆ + (t^2/2) • ⁅E, ⁅E,Y⁆⁆ :=
   zB<|by
     change (z5 i j hij t).1*Y.1*(z5 i j hij t)⁻¹.1 = Y.1+t•(E.1*Y.1-Y.1*E.1)+(t^2/2) • ⁅E, ⁅E,Y⁆⁆.1
     rw[B,f t,f (-t),e,smul_neg,smul_smul,
       show t^2/2*2=t^2 by ring]
     simp only[add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,neg_smul,smul_sub,smul_smul,sq,mul_neg];abel
 rw[AdUEA_ιS,C,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add];change _=_+_+(((t^2/(Nat.factorial 2:ℝ):ℝ):ℂ))•adU E (adU E (ιS Y));simp only[pow_zero,pow_one,Module.End.one_apply,Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,div_one,ofReal_one,one_smul,adU_ιS, ιS_add, ιS_smul]
lemma z5l (g:SL3) {D:Env0}(hD:D∈Subalgebra.center ℂ Env0) : z2c g D=D:=by
 let H:Subgroup SL3 :=
   { carrier:={h | ∀ u∈Subalgebra.center ℂ Env0,z2c h u=u}
     one_mem':=fun u _=>by simp[z5D]
     mul_mem':=fun {a b} ha hb u hu=>by rw[z5E,AlgHom.comp_apply,hb u hu,ha u hu]
     inv_mem':=fun {a} ha u hu=>by
       have d:z2c a⁻¹ u∈Subalgebra.center ℂ Env0:=by
         rw[Subalgebra.mem_center_iff] at hu ⊢;intro v
         have:v=z2c a⁻¹ (z2c a v):=by
           rw[←AlgHom.comp_apply,←z5E,inv_mul_cancel,z5D];rfl
         rw[this,←map_mul,←map_mul,hu]
       have:=ha (z2c a⁻¹ u) d
       rw[←AlgHom.comp_apply,←z5E,mul_inv_cancel,z5D,AlgHom.id_apply] at this;exact this.symm }
 have q:H = ⊤ := by
   rw[eq_top_iff,←z0U,Subgroup.closure_le];rintro _ ⟨i,j,hij,t,rfl⟩ u hu;obtain⟨N,Y,J⟩:=z5F i j hij u;have y:adU (z07 i j hij) u=0 :=sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp hu (ιS (z07 i j hij)));rcases N with _ | N
   · have:=Y 0 le_rfl;simp only[pow_zero,Module.End.one_apply] at this;simp[this]
   · rw[J t,Finset.sum_range_succ'];simp only[pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ofReal_one,one_smul,Module.End.one_apply]
     have Q:∀ k:ℕ,((adU (z07 i j hij))^(k+1)) u=0:=fun k=>by
       rw[pow_succ,Module.End.mul_apply,y,map_zero]
     simp only[Q,smul_zero,sum_const_zero,zero_add]
 have c:g∈H:=by rw[q];trivial
 exact c D hD
def z1J:Fin 8→sl3 := ![z07 1 0 f01.symm,z07 2 1 f12.symm,z07 2 0 f02.symm,sl3H1,sl3H2,z07 0 1 f01,z07 1 2 f12,z07 0 2 f02]
def bU (i:Fin 8):Env0 := ιS (z1J i)
lemma z4j (Z:sl3) : ∃ c:Fin 8→ℝ,Z = ∑ i:Fin 8,c i•z1J i:=by
 refine⟨![Z.1 1 0,Z.1 2 1,Z.1 2 0,Z.1 0 0,Z.1 0 0+Z.1 1 1,Z.1 0 1,Z.1 1 2,Z.1 0 2], ?_⟩
 have y:Z.1 0 0+Z.1 1 1+Z.1 2 2=0:=by
  have q:Z.1.trace=0:=Z.2;simpa[Matrix.trace,Matrix.diag,sum_univ_three] using q
 apply zB;ext r s
 simp only[Fin.sum_univ_eight,Submodule.coe_add,SetLike.val_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,z1J,Matrix.cons_val,isValue]
 fin_cases r<;>fin_cases s <;> (simp[sl3H1,sl3H2,z07,diagonal,Matrix.single];try linarith)
def z1A (l:List (Fin 8)):Env0:=l.foldr (fun i a=>bU i*a) 1
lemma z6x (l1 l2:List (Fin 8)):z1A (l1 ++ l2)=z1A l1*z1A l2:=by
 induction l1 with
 | nil=>simp[z1A]
 | cons i t ih=>change bU i*z1A (t ++ l2)=bU i*z1A t*z1A l2;rw[ih,mul_assoc]
def z2X (e:Fin 8→ℕ):Env0 :=(List.finRange 8).foldr (fun i a=>bU i^e i*a) 1
lemma z49:∀(k:ℕ) (_ : k≤8) (l:List (Fin 8)),
   l.Pairwise (· ≤ ·)→(∀ i∈l,8-k ≤ i.1) →
   z1A l=((List.finRange 8).drop (8-k)).foldr (fun i a=>bU i^l.count i*a) 1
 | 0,_,l,_,hge=>by
   cases l with
   | nil=>simp[z1A]
   | cons i _=>exact absurd (hge i List.mem_cons_self) (by omega)
 | k+1,hk,l,hpw,hge=>by
   let idx:Fin 8:=⟨8-(k+1),by omega⟩
   have hdrop:(List.finRange 8).drop (8-(k+1))=idx :: (List.finRange 8).drop (8-k):=by
     have d:8-(k+1) < (List.finRange 8).length:=by rw[List.length_finRange];omega
     rw[←List.cons_getElem_drop_succ (h:=d),
       show 8-(k+1)+1=8-k by omega];simp[idx]
   rw[hdrop,List.foldr_cons]
   induction l with
   | nil =>
     simp only[List.count_nil,pow_zero,one_mul]
     induction ((List.finRange 8).drop (8-k)) with
     | nil=>rfl
     | cons b bs ihb=>simp only[List.foldr_cons];exact ihb
   | cons a t ih =>
     rcases List.pairwise_cons.mp hpw with⟨hat,htpw⟩;have c:=hge a List.mem_cons_self
     by_cases ha:a=idx
     · subst ha
       change bU idx*z1A t=_
       have Y:∀(bs:List (Fin 8)),(∀ j∈bs,j≠idx) → bs.foldr (fun j r=>bU j^t.count j*r) 1 = bs.foldr (fun j r=>bU j^(idx :: t).count j*r) 1:=by
         intro bs;induction bs with
         | nil=>intro _;rfl
         | cons j js ihj =>
           intro hne;simp only[List.foldr_cons,List.count_cons_of_ne (hne j List.mem_cons_self).symm,ihj (fun m hm=>hne m (List.mem_cons_of_mem _ hm))]
       have hne:∀ j∈(List.finRange 8).drop (8-k),j≠idx:=by
         intro j hj hji;subst hji;obtain⟨p,hp,y⟩:=List.mem_iff_getElem.mp hj;simp only[List.getElem_drop,List.getElem_finRange] at y;have:=congrArg Fin.val y;simp only[idx,Fin.val_cast] at this;omega
       rw[ih htpw (fun j hj=>hge j (List.mem_cons_of_mem _ hj)),
         show List.count idx (idx :: t)=List.count idx t+1 from List.count_cons_self,
         pow_succ',mul_assoc,Y _ hne]
     · have Q:8-k≤a.1:=by have:a.1≠idx.1:=fun h=>ha (Fin.ext h);simp only[idx] at this;omega
       have q:∀ j∈a :: t,8-k≤j.1:=fun j hj=>by
         rcases List.mem_cons.mp hj with rfl | hj
         · exact Q
         · exact le_trans Q (hat j hj)
       have J:(a :: t).count idx=0:=List.count_eq_zero.mpr fun hm=>by
         have:=q idx hm;simp only[idx] at this;omega
       rw[J,pow_zero,one_mul]
       exact z49 k (by omega) (a :: t) hpw q
def z6P:List (Fin 8)→ℕ
 | []=>0
 | i :: t=>t.countP (fun j=>decide (j < i))+z6P t
lemma z2K:∀ l:List (Fin 8),¬ l.Pairwise (· ≤ ·) → ∃(l1 l2:List (Fin 8)) (i j:Fin 8),j < i∧l=l1 ++ i :: j :: l2
 | [],h=>(h List.Pairwise.nil).elim
 | [_],h=>(h (List.pairwise_singleton _ _)).elim
 | a :: b :: t,h=>by
   by_cases hab:a≤b
   · have hbt:¬ (b :: t).Pairwise (· ≤ ·):=fun hp =>
       h<|List.pairwise_cons.mpr ⟨fun c hc=>by
         rcases List.mem_cons.mp hc with rfl | hc
         · exact hab
         · exact le_trans hab ((List.pairwise_cons.mp hp).1 c hc),hp⟩
     obtain⟨l1,l2,i,j,hij,heq⟩:=z2K (b :: t) hbt
     exact⟨a :: l1,l2,i,j,hij,by rw[heq];rfl⟩
   · exact⟨[],t,a,b,lt_of_not_ge hab,rfl⟩
lemma z6o (l1 l2:List (Fin 8)) {i j:Fin 8}(q:j < i) : z6P (l1 ++ j :: i :: l2) < z6P (l1 ++ i :: j :: l2):=by
 induction l1 with
 | nil =>
   have y:∀ a t,z6P (a :: t)=t.countP (fun x=>decide (x < a))+z6P t:=fun _ _=>rfl
   have Q:∀(a b:Fin 8) (t:List (Fin 8)),(a :: t).countP (fun x=>decide (x < b)) = t.countP (fun x=>decide (x < b))+if a < b then 1 else 0 :=
     fun a b t=>by simp[List.countP_cons]
   rw[List.nil_append,List.nil_append,y,y,y,y,Q,Q,if_pos q,if_neg (not_lt_of_gt q)];omega
 | cons a t ih =>
   have J:(t ++ j :: i :: l2).countP (fun x=>decide (x < a)) = (t ++ i :: j :: l2).countP (fun x=>decide (x < a)):=by
     simp only[List.countP_append,List.countP_cons];omega
   simp only[List.cons_append,z6P,J];omega
lemma z54:Submodule.span ℂ (Set.range z2X) = ⊤ := by
 set M:=Submodule.span ℂ (Set.range z2X)
 have g:∀ n:ℕ,∀ l:List (Fin 8),l.length≤n→z1A l∈M:=by
   intro n;induction n with
   | zero =>
     intro l hl;rw[List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
     have f:z2X 0=1:=by simp[z2X,List.finRange_succ]
     change (1:Env0)∈M;rw[←f];exact Submodule.subset_span ⟨0,rfl⟩
   | succ n ihn =>
     suffices h:∀ m:ℕ,∀ l:List (Fin 8),l.length=n+1→z6P l ≤ m→z1A l∈M by
       intro l hl;rcases Nat.of_le_succ hl with hle | heq
       · exact ihn l hle
       · exact h (z6P l) l heq le_rfl
     intro m;induction m with
     | zero =>
       intro l _ hinv
       by_cases hpw:l.Pairwise (· ≤ ·)
       · rw[z49 8 le_rfl l hpw (fun _ _=>Nat.zero_le _)]
         exact Submodule.subset_span ⟨fun i=>l.count i,rfl⟩
       · obtain⟨l1,l2,i,j,hij,rfl⟩:=z2K l hpw
         exact absurd (lt_of_lt_of_le (z6o l1 l2 hij) hinv) (Nat.not_lt_zero _)
     | succ m ihm =>
       intro l hlen hinv
       by_cases hpw:l.Pairwise (· ≤ ·)
       · rw[z49 8 le_rfl l hpw (fun _ _=>Nat.zero_le _)]
         exact Submodule.subset_span ⟨fun i=>l.count i,rfl⟩
       · obtain⟨l1,l2,i,j,hij,rfl⟩:=z2K l hpw
         have Q:z1A (l1 ++ j :: i :: l2)∈M :=
           ihm _ (by simp at hlen ⊢;omega) (Nat.lt_succ_iff.mp (lt_of_lt_of_le (z6o l1 l2 hij) hinv))
         obtain⟨c,hc⟩:=z4j ⁅z1J i,z1J j⁆
         have Y:bU i*bU j=bU j*bU i + ∑ k:Fin 8,(c k:ℂ)•bU k:=by
           have := ιS_lie (z1J i) (z1J j);rw[hc] at this
           have o : ιS (∑ k:Fin 8,c k•z1J k) = ∑ k:Fin 8,(c k:ℂ)•bU k:=by
             simp[Fin.sum_univ_eight, ιS_add, ιS_smul,bU]
           rw[o] at this;exact eq_add_of_sub_eq' this.symm
         have J:z1A (l1 ++ i :: j :: l2)=z1A (l1 ++ j :: i :: l2) +
             ∑ k:Fin 8,(c k:ℂ)•z1A (l1 ++ k :: l2):=by
           have b:∀ a t,z1A (a :: t)=bU a*z1A t:=fun _ _=>rfl
           simp only[z6x,b];rw[←mul_assoc (bU i),Y];simp only[add_mul,mul_add,sum_mul,mul_sum,sum_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_assoc]
         rw[J]
         exact M.add_mem Q (M.sum_mem fun k _=>M.smul_mem _
           (ihn _ (by simp at hlen ⊢;omega)))
 let W:=Submodule.span ℂ (Set.range z1A)
 have d:W≤M:=Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩;exact g l.length l le_rfl)
 have q:∀(i:Fin 8) {u:Env0},u∈W→bU i*u∈W:=fun i {_} hu=>by
   induction hu using Submodule.span_induction with
   | mem _ h=>rcases h with⟨l,rfl⟩;exact Submodule.subset_span ⟨i :: l,rfl⟩
   | zero=>simp
   | add _ _ _ _ ha hb=>rw[mul_add];exact W.add_mem ha hb
   | smul c _ _ ha=>rw[Algebra.mul_smul_comm];exact W.smul_mem c ha
 have y:∀{u v:Env0},u∈W→v∈W→u*v∈W:=by
   intro u1 v1 hu hv;revert v1
   induction hu using Submodule.span_induction with
     | mem _ h =>
       rcases h with⟨l,rfl⟩;intro v hv
       induction l with
       | nil=>simpa[z1A] using hv
       | cons i t ih=>change bU i*z1A t*v∈W;rw[mul_assoc];exact q i ih
     | zero=>intro _ _;simp
     | add _ _ _ _ ha hb=>intro v hv;rw[add_mul];exact W.add_mem (ha hv) (hb hv)
     | smul c _ _ ha=>intro v hv;rw[Algebra.smul_mul_assoc];exact W.smul_mem c (ha hv)
 rw[eq_top_iff];intro u _;refine d (z2p (P:=fun u=>u∈W) (Submodule.subset_span ⟨[],rfl⟩) (fun X => ?_) W.add_mem (fun c {_} => W.smul_mem c) y u)
 obtain⟨c,hc⟩:=z4j (z2 X)
 have e : ιG X = ∑ k:Fin 8,(c k:ℂ)•z1A [k]:=by
   have : ιG X = ιS (z2 X):=congrArg ιG (z2.symm_apply_apply X).symm;rw[this,hc];simp[Fin.sum_univ_eight, ιS_add, ιS_smul,bU,z1A]
 rw[e];exact W.sum_mem fun k _=>W.smul_mem _ (Submodule.subset_span ⟨[k],rfl⟩)
def wtB:Fin 8→ℤ := ![-1, -1, -2,0,0,1,1,2]
def z2y (e:Fin 8→ℕ):ℤ := ∑ i:Fin 8,wtB i*(e i:ℤ)
lemma z7a (i:Fin 8):adU (sl3H1+sl3H2) (bU i)=(wtB i:ℂ)•bU i:=by
 have y : ⁅sl3H1+sl3H2,z1J i⁆ = (wtB i:ℝ)•z1J i:=by
  apply zB;ext r s
  have j:sl3H1.1+sl3H2.1=diagonal ![(1:ℝ),0, -1]:=by
   dsimp only[sl3H1,sl3H2];rw[Matrix.diagonal_add];congr 1;ext a;fin_cases a<;>(dsimp only[Pi.add_apply];simp only[zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val];norm_num)
  change ((sl3H1.1+sl3H2.1)*(z1J i).1-(z1J i).1*(sl3H1.1+sl3H2.1)) r s = (wtB i:ℝ)*(z1J i).1 r s;let d:Fin 3→ℝ := ![1,0, -1]
  have J:∀ a b:Fin 3,d r*Matrix.single a b (1:ℝ) r s-Matrix.single a b (1:ℝ) r s*d s=(d a-d b)*Matrix.single a b 1 r s:=fun a b=>by
   by_cases h:a=r∧b=s;(rcases h with⟨rfl,rfl⟩;simp only[Matrix.single_apply,and_self, ↓reduceIte];ring);simp only[Matrix.single_apply,h, ↓reduceIte,mul_zero,zero_mul,sub_zero]
  have q:∀ v:Fin 3→ℝ,d r*diagonal v r s-diagonal v r s*d s=0*diagonal v r s:=fun v=>by
   rw[zero_mul];by_cases h:r=s;(subst h;ring);simp only[diagonal_apply_ne _ h,mul_zero,zero_mul,sub_zero]
  rw[j,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i<;>(dsimp only[z1J,wtB,sl3H1,sl3H2,z07];first | exact (J _ _).trans (by dsimp only[d];simp only[Matrix.cons_val];norm_num) | exact (q _).trans (by norm_num))
 rw[bU,adU_ιS,y, ιS_smul,Complex.ofReal_intCast]
lemma z6h (e:Fin 8→ℕ) : adU (sl3H1+sl3H2) (z2X e)=(z2y e:ℂ)•z2X e:=by
 have y:∀(i:Fin 8) (n:ℕ),adU (sl3H1+sl3H2) (bU i^n)=((wtB i*(n:ℤ):ℤ):ℂ)•bU i^n:=by
   intro i n;induction n with
   | zero=>simp[adU]
   | succ n ih =>
     rw[pow_succ',z6w,z7a,ih,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← add_smul];congr 1;push_cast;ring
 have q:∀ l:List (Fin 8),adU (sl3H1+sl3H2) (l.foldr (fun i a=>bU i^e i*a) 1) = (((l.map fun i=>wtB i*(e i:ℤ)).sum:ℤ):ℂ) •
         l.foldr (fun i a=>bU i^e i*a) 1:=by
   intro l;induction l with
   | nil=>simp[adU]
   | cons i t ih =>
     simp only[List.foldr_cons,List.map_cons,List.sum_cons,z6w,y,ih,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←add_smul,Int.cast_add]
 have j:=q (List.finRange 8)
 have J:((List.finRange 8).map fun i=>wtB i*(e i:ℤ)).sum=z2y e:=by
   simp[z2y,Fin.sum_univ_eight,List.finRange_succ];ring
 rw[J] at j;exact j
def upperIdeal:Submodule ℂ Env0 where
 carrier:={u | ∃ v1 v2 v3:Env0,u=v1*bU 5+v2*bU 6+v3*bU 7}
 zero_mem':=⟨0,0,0,by simp only[zero_mul,add_zero]⟩
 add_mem':=by rintro _ _ ⟨a1,a2,a3,rfl⟩ ⟨b1,b2,b3,rfl⟩;exact⟨a1+b1,a2+b2,a3+b3,by simp only[add_mul];abel⟩
 smul_mem':=by
  rintro c _ ⟨a1,a2,a3,rfl⟩
  exact⟨c•a1,c•a2,c•a3,by simp[smul_add,Algebra.smul_mul_assoc]⟩
lemma z6p:Commute (bU 3) (bU 4):=by
 rw[commute_iff_eq,←sub_eq_zero];dsimp only[bU];rw[← ιS_lie]
 have q : ⁅z1J 3,z1J 4⁆ = 0:=by
  apply zB;ext i j;fin_cases i<;>fin_cases j <;> simp[z1J,sl3H1,sl3H2,Bracket.bracket]
 rw[q,(zero_smul ℝ (z1J 3)).symm, ιS_smul,ofReal_zero,zero_smul]
def z1B:MvPolynomial (Fin 2) ℂ →ₗ[ℂ] Env0 where
 toFun p := ∑ d∈p.support,MvPolynomial.coeff d p•(bU 3^d 0*bU 4^d 1)
 map_add' p q:=by
  classical
  have h1:∀ r:MvPolynomial (Fin 2) ℂ,r.support⊆p.support ∪ q.support → ∑ d∈r.support,MvPolynomial.coeff d r•(bU 3^d 0*bU 4^d 1) = ∑ d∈p.support ∪ q.support,MvPolynomial.coeff d r•(bU 3^d 0*bU 4^d 1) :=
   fun r hr=>Finset.sum_subset hr fun d _ hd=>by
    rw[MvPolynomial.notMem_support_iff.mp hd,zero_smul]
  rw[h1 (p+q) MvPolynomial.support_add,h1 p Finset.subset_union_left,h1 q Finset.subset_union_right,←sum_add_distrib]
  exact sum_congr rfl fun d _=>by rw[MvPolynomial.coeff_add,add_smul]
 map_smul' c p:=by
  change ∑ d∈(c•p).support,_=c • ∑ d∈p.support,_;rw[Finset.smul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun d _ hd=>by
   rw[MvPolynomial.notMem_support_iff.mp hd,zero_smul]).trans
   (sum_congr rfl fun d _=>by rw[MvPolynomial.coeff_smul,smul_eq_mul,mul_smul])
lemma z25 (d:Fin 2 →₀ ℕ) (c:ℂ) : z1B (MvPolynomial.monomial d c)=c•(bU 3^d 0*bU 4^d 1):=by
 classical
 change ∑ e∈(MvPolynomial.monomial d c).support,_=_
 refine (Finset.sum_subset MvPolynomial.support_monomial_subset fun e _ he=>by
  rw[MvPolynomial.notMem_support_iff.mp he,zero_smul]).trans ?_
 rw[sum_singleton,MvPolynomial.coeff_monomial,if_pos rfl]
lemma z6Q (c:ℂ):z1B (MvPolynomial.C c)=c•1:=by
 simpa using z25 0 c
lemma z4a (p:MvPolynomial (Fin 2) ℂ) (idx:Fin 2) : z1B (p*MvPolynomial.X idx)=z1B p * ![bU 3,bU 4] idx:=by
 induction p using MvPolynomial.induction_on' with
 | add a b ha hb=>rw[add_mul,map_add,map_add,ha,hb,add_mul]
 | monomial d c =>
   rw[MvPolynomial.X,MvPolynomial.monomial_mul,mul_one,z25,z25,Algebra.smul_mul_assoc]
   congr 1;fin_cases idx
   · simp only[zero_eta,isValue,Finsupp.add_apply,Finsupp.single_eq_same,
       Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),add_zero,cons_val_zero,
       pow_succ,mul_assoc]
     rw[(z6p.symm.pow_left (d 1)).eq]
   · simp only[mk_one,isValue,Finsupp.add_apply,Finsupp.single_eq_same,
       Finsupp.single_eq_of_ne (by decide:(0:Fin 2)≠1),add_zero,pow_succ,mul_assoc];rfl
lemma z6Y (a b:ℕ) : z1B (MvPolynomial.X 0^a*MvPolynomial.X 1^b)=bU 3^a*bU 4^b:=by
 have q:∀ m:ℕ,z1B (MvPolynomial.X 0^m)=bU 3^m:=fun m=>by
   induction m with
   | zero=>simpa using z6Q 1
   | succ m ih=>rw[pow_succ,z4a,ih,cons_val_zero,←pow_succ]
 induction b with
 | zero=>simp[q a]
 | succ b ih=>rw[pow_succ,←mul_assoc,z4a,ih,pow_succ,mul_assoc];rfl
lemma z7h {u:Env0}(hu:adU (sl3H1+sl3H2) u=0) : ∃ p:MvPolynomial (Fin 2) ℂ,u-z1B p∈upperIdeal:=by
 have d:u∈Submodule.span ℂ (Set.range z2X):=z54.symm▸trivial
 obtain⟨S,c,hSu⟩:∃(S:Finset (Fin 8→ℕ)) (c:(Fin 8→ℕ)→ℂ),u = ∑ e∈S,c e•z2X e:=by
   classical
   clear hu
   induction d using Submodule.span_induction with
   | mem _ h=>rcases h with⟨e,rfl⟩;exact ⟨{e},fun _=>1,by simp⟩
   | zero=>exact⟨∅,0,by simp⟩
   | add _ _ _ _ ha hb =>
     rcases ha with⟨S1,c1,rfl⟩;rcases hb with⟨S2,c2,rfl⟩;refine⟨S1 ∪ S2,fun e=>(if e∈S1 then c1 e else 0)+(if e∈S2 then c2 e else 0), ?_⟩
     simp_rw[add_smul,sum_add_distrib]
     congr 1
     · exact (sum_congr rfl fun _ h=>by rw[if_pos h]).trans
         (Finset.sum_subset Finset.subset_union_left fun _ _ h=>by rw[if_neg h,zero_smul])
     · exact (sum_congr rfl fun _ h=>by rw[if_pos h]).trans
         (Finset.sum_subset Finset.subset_union_right fun _ _ h=>by rw[if_neg h,zero_smul])
   | smul a _ _ ha =>
     rcases ha with⟨S1,c1,rfl⟩
     exact⟨S1,fun e=>a*c1 e,by simp_rw[mul_smul,←Finset.smul_sum]⟩
 let T:Module.End ℂ Env0:=adU (sl3H1+sl3H2);let b:ℤ→Module.End ℂ Env0:=fun m=>(-(m:ℂ))⁻¹ • (T-(m:ℂ)•1)
 have Q:∀(m w:ℤ) {v:Env0},T v=(w:ℂ)•v →
     b m v=((-(m:ℂ))⁻¹ * ((w:ℂ)-(m:ℂ)))•v:=fun m w {_} hv=>by
   simp only[b,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,hv,← sub_smul,smul_smul]
 let J:List ℤ→Module.End ℂ Env0:=fun L=>L.foldr (fun m acc=>(b m).comp acc) 1
 have y:∀(L:List ℤ) (w:ℤ) {v:Env0},T v=(w:ℂ)•v → J L v=(L.map fun m:ℤ=>(-(m:ℂ))⁻¹ * ((w:ℂ)-(m:ℂ))).prod•v:=by
   intro L w v hv
   induction L with
   | nil=>simp[J]
   | cons a t ih =>
     simp only[J,List.foldr_cons,LinearMap.comp_apply,ih,map_smul,Q a w hv,smul_smul,List.map_cons,List.prod_cons,mul_comm]
 let L:List ℤ:=((S.image z2y).erase 0).toList
 have f:(L.map fun m:ℤ=>(-(m:ℂ))⁻¹ * (((0:ℤ):ℂ)-(m:ℂ))).prod=1 :=
   List.prod_eq_one fun x hx=>by
     rcases List.mem_map.mp hx with⟨m,hm,rfl⟩;have n:(m:ℂ)≠0:=Int.cast_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_toList.mp hm));simp[inv_mul_cancel₀ n]
 have g:J L u=u:=by
   simpa only[f,one_smul] using y L 0 (v:=u) (by simp[T,hu])
 have l:u = ∑ e∈S with z2y e=0,c e•z2X e:=by
   rw[←g,hSu,map_sum,Finset.sum_filter];refine sum_congr rfl fun e he => ?_
   rw[map_smul,y L (z2y e) (z6h e)]
   by_cases hw:z2y e=0
   · simp only[hw, ↓reduceIte,f,one_smul]
   · have hm:z2y e∈L:=Finset.mem_toList.mpr
       (Finset.mem_erase.mpr ⟨hw,Finset.mem_image_of_mem z2y he⟩)
     have o:(0:ℂ)∈L.map fun m:ℤ=>(-(m:ℂ))⁻¹ * (((z2y e:ℤ):ℂ)-(m:ℂ)) :=
       List.mem_map.mpr ⟨z2y e,hm,by simp⟩
     rw[if_neg hw,List.prod_eq_zero o,zero_smul,smul_zero]
 have Y:∀ e:Fin 8→ℕ,z2y e=0 → ∃ p:MvPolynomial (Fin 2) ℂ,z2X e-z1B p∈upperIdeal:=by
   intro e hwe
   have q:z2X e=bU 0^e 0*bU 1^e 1*bU 2^e 2*bU 3^e 3 *
       bU 4^e 4*bU 5^e 5*bU 6^e 6*bU 7^e 7:=by
     simp[z2X,List.finRange_succ,mul_assoc]
   by_cases h7:e 7≠0
   · refine⟨0,0,0,bU 0^e 0*bU 1^e 1*bU 2^e 2*bU 3^e 3 * bU 4^e 4*bU 5^e 5*bU 6^e 6*bU 7^(e 7-1), ?_⟩
     obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h7;rw[map_zero,sub_zero,q,hk,Nat.succ_sub_one,pow_succ];simp only[zero_mul,zero_add,mul_assoc]
   rw[not_not] at h7
   by_cases h6:e 6≠0
   · refine⟨0,0,bU 0^e 0*bU 1^e 1*bU 2^e 2*bU 3^e 3 * bU 4^e 4*bU 5^e 5*bU 6^(e 6-1),0, ?_⟩
     obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h6;rw[map_zero,sub_zero,q,h7,pow_zero,mul_one,hk,Nat.succ_sub_one,pow_succ];simp only[zero_mul,zero_add,add_zero,mul_assoc]
   rw[not_not] at h6
   by_cases h5:e 5≠0
   · refine⟨0,bU 0^e 0*bU 1^e 1*bU 2^e 2*bU 3^e 3 * bU 4^e 4*bU 5^(e 5-1),0,0, ?_⟩
     obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h5;simp only[map_zero,sub_zero,q,h7,h6,pow_zero,mul_one,hk,Nat.succ_sub_one,pow_succ,zero_mul,add_zero,mul_assoc]
   rw[not_not] at h5
   have j:e 0=0∧e 1=0∧e 2=0:=by
     simp only[z2y,Fin.sum_univ_eight,wtB,Matrix.cons_val,isValue,h5,h6,h7] at hwe;omega
   refine⟨MvPolynomial.X 0^e 3*MvPolynomial.X 1^e 4, ?_⟩
   rw[z6Y];simp only[q,j.1,j.2.1,j.2.2,h5,h6,h7,pow_zero,one_mul,mul_one,sub_self];exact upperIdeal.zero_mem
 choose pf hpf using fun e:{e // e∈S.filter (fun e=>z2y e=0)} => Y e.1 (mem_filter.mp e.2).2
 refine⟨∑ e:{e // e∈S.filter (fun e=>z2y e=0)},c e.1•pf e, ?_⟩
 rw[l,←Finset.sum_attach (S.filter fun e=>z2y e=0),map_sum];change ∑ x∈(S.filter fun e=>z2y e=0).attach,_ - ∑ x∈(S.filter fun e=>z2y e=0).attach,_∈_;rw[←sum_sub_distrib]
 exact upperIdeal.sum_mem fun e _=>by
   rw[map_smul,←smul_sub];exact upperIdeal.smul_mem (c e.1) (hpf e)
def z1Z (F:Cinf):Prop :=(∀(g:SL3) (r:Fin 4),F.1 (g*(zb r).1)=zc r*F.1 g) ∧ ∀(g:SL3) {a0 a1:ℝ}(ha0:0 < a0) (ha1:0 < a1) {n:SL3},zj n → F.1 (g*z9 a0 a1 ha0.ne' ha1.ne'*n)=z05 a0 (a0*a1)⁻¹ * F.1 g
lemma z2q {F:Cinf}(hF:z1Z F) (u:Env0):z1Z (opL u F):=by
 revert F
 refine z2p (P:=fun u=>∀{F:Cinf},z1Z F→z1Z (opL u F)) (fun {_} hF=>by simpa using hF) (fun X {F} hF => ?_)
   (fun {_ _} ha hb {_} hF=>⟨fun g r=>by simp[(ha hF).1 g r,(hb hF).1 g r,mul_add],
     fun g _ _ ha0 ha1 _ hn=>by simp[(ha hF).2 g ha0 ha1 hn,(hb hF).2 g ha0 ha1 hn,mul_add]⟩)
   (fun c {_} ha {_} hF=>⟨fun g r=>by simp[(ha hF).1 g r,mul_left_comm],
     fun g _ _ ha0 ha1 _ hn=>by simp[(ha hF).2 g ha0 ha1 hn,mul_left_comm]⟩)
   (fun {_ _} ha hb {_} hF=>by simpa only[map_mul,Module.End.mul_apply] using ha (hb hF)) u
 · constructor
   · intro g r
     have h1g:=zl
       ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=g)))) (z2 X)
     have h2g:=zl
       ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=g*(zb r).1)))) (z2 X)
     simp only[LieEquiv.symm_apply_apply] at h1g h2g
     have heq:(fun t:ℝ=>F.1 (ze (-(t•(z2 X:sl3)))*(g*(zb r).1))) = fun t=>zc r*F.1 (ze (-(t•(z2 X:sl3)))*g):=by
       ext t;rw[←mul_assoc,hF.1]
     have hL:∀ g',(opL (ιG X) F).1 g'=mfderiv zM zC (fun k=>F.1 (k⁻¹ * g')) 1 X:=fun _=>by simp only[opL,liftUEA_ιG];rfl
     rw[hL,hL];exact (h2g.congr_of_eventuallyEq (Eventually.of_forall fun t=>(congrFun heq t).symm)).unique (h1g.const_mul (zc r))
   · intro g a0 a1 ha0 ha1 n hn
     have h1g:=zl
       ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=g)))) (z2 X)
     have h2g:=zl
       ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=g*z9 a0 a1 ha0.ne' ha1.ne'*n))))
       (z2 X)
     simp only[LieEquiv.symm_apply_apply] at h1g h2g
     have heq:(fun t:ℝ=>F.1 (ze (-(t•(z2 X:sl3))) * (g*z9 a0 a1 ha0.ne' ha1.ne'*n))) = fun t=>z05 a0 (a0*a1)⁻¹ * F.1 (ze (-(t•(z2 X:sl3)))*g):=by
       ext t;rw[←mul_assoc,←mul_assoc,hF.2 _ ha0 ha1 hn]
     have hL:∀ g',(opL (ιG X) F).1 g'=mfderiv zM zC (fun k=>F.1 (k⁻¹ * g')) 1 X:=fun _=>by simp only[opL,liftUEA_ιG];rfl
     rw[hL,hL];exact (h2g.congr_of_eventuallyEq (Eventually.of_forall fun t=>(congrFun heq t).symm)).unique (h1g.const_mul _)
def z0H (φ : SL3→ℂ) (hφ : ContMDiff zM zC ∞ φ):Cinf :=⟨fun g=>iwMult g * φ (iwK g).1,z3Q z0P (hφ.comp z3r)⟩
lemma zy {φ : SL3→ℂ}(hφ : ContMDiff zM zC ∞ φ) (hM:∀(g:SL3) (r:Fin 4), φ (g*(zb r).1)=zc r * φ g) : z1Z (z0H φ hφ) :=
 ⟨fun g r=>by
   dsimp only[z0H];rw[z1F,(z1E g r).1];change _ * φ ((iwK g).1*(zb r).1)=_;rw[hM];ring,
  fun g _ _ ha0 ha1 _ hn=>by
   dsimp only[z0H];rw[z1k g ha0 ha1 hn,(z2b g ha0 ha1 hn).1];ring⟩
lemma z6y {φ : SL3→ℂ}(hφ : ContMDiff zM zC ∞ φ) (p:MvPolynomial (Fin 2) ℂ) {w:Env0}(hw:w∈upperIdeal) : opR (z1B p+w) (z0H φ hφ) = eval ![-1-Complex.I, -1-Complex.I] p•z0H φ hφ := by
 set F:=z0H φ hφ
 have Q:∀(i j:Fin 3) (hij:i < j),opR (ιS (z07 i j hij.ne)) F=0:=fun i j hij =>
   zB<|funext fun g=>by
     have hd:=za ((zt F).comp (contMDiff_const (c:=g).mul contMDiff_id)) (z07 i j hij.ne)
     have Y:∀ t:ℝ,ze (t•z07 i j hij.ne)=z5 i j hij.ne t:=fun t=>SL3.ext<|by
       change exp (t•Matrix.single i j (1:ℝ))=1+Matrix.single i j t
       have o:(t•Matrix.single i j (1:ℝ))^2=0:=by
         have A:Matrix.single i j (1:ℝ)*Matrix.single i j 1=(0:Mat3):=by
           ext a b;rw[mul_apply,Matrix.zero_apply];refine sum_eq_zero fun c _ => ?_
           simp only[Matrix.single_apply];split_ifs with h1 h2
           · exact absurd (h2.1.trans h1.2.symm) hij.ne
           · exact mul_zero _
           · exact zero_mul _
           · exact zero_mul _
         rw[sq,smul_mul_smul,A,smul_zero]
       rw[NormedSpace.exp_eq_tsum ℝ];dsimp only;rw[tsum_eq_sum (s:=({0,1}:Finset ℕ)) fun n l=>by
         simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at l
         obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
         rw[pow_add,o,zero_mul,smul_zero]]
       simp[Matrix.smul_single]
     have e:(fun t:ℝ=>F.1 (g*ze (t•z07 i j hij.ne)))=fun _=>F.1 g:=funext fun t=>by
       rw[Y];have l:zj (z5 i j hij.ne t):=z2i hij t
       have h1:g*z5 i j hij.ne t=g*z9 1 1 one_ne_zero one_ne_zero*z5 i j hij.ne t:=by
         rw[z1t,mul_one]
       dsimp only[F,z0H];rw[h1,z1k g one_pos one_pos l,(z2b g one_pos one_pos l).1];simp[z33]
     have u:(mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm (z07 i j hij.ne)):ℂ)=0 :=(hd.congr_of_eventuallyEq (Eventually.of_forall fun t=>(congrFun e t).symm)).unique
         (hasDerivAt_const 0 (F.1 g))
     have hop:(opR (ιS (z07 i j hij.ne)) F).1 g=mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm (z07 i j hij.ne)):=by simp only[opR, ιS,liftUEA_ιG];rfl
     rw[hop];exact u
 have v:opR w F=0:=by
   obtain⟨v1,v2,v3,rfl⟩:=hw
   simp only[map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,
     show bU 5 = ιS (z07 0 1 f01) from rfl,
     show bU 6 = ιS (z07 1 2 f12) from rfl,
     show bU 7 = ιS (z07 0 2 f02) from rfl]
   rw[Q 0 1 Fin.zero_lt_one,Q 1 2 (Nat.lt_succ_self 1),Q 0 2 (by omega)];simp only[map_zero,add_zero]
 have y:∀ a b c:ℝ,a+b+c=0 → exp (diagonal ![a,b,c]) =
       diagonal ![Real.exp a,Real.exp b,Real.exp c]:=fun a b c _=>by
   have d:∀ n:ℕ,(diagonal ![a,b,c])^n =
       diagonal ![a^n,b^n,c^n]:=fun n=>by
     induction n with
     | zero=>simp only[pow_zero,←Matrix.diagonal_one];congr 1;ext i;fin_cases i<;>rfl
     | succ n ih =>
       rw[pow_succ,ih,Matrix.diagonal_mul_diagonal]
       congr 1;ext i;fin_cases i<;>simp[pow_succ]
   ext i j
   let L:Mat3 →L[ℝ] ℝ:=((LinearMap.proj j (φ := fun _ : Fin 3=>ℝ)).comp
     (LinearMap.proj i (φ := fun _ : Fin 3=>Fin 3→ℝ))).toContinuousLinearMap
   rw[NormedSpace.exp_eq_tsum ℝ];have f:Summable (fun n:ℕ=>(n.factorial⁻¹ : ℝ)•(diagonal ![a,b,c]:Mat3)^n) :=NormedSpace.expSeries_summable' (diagonal ![a,b,c])
   change L (∑' n:ℕ,(n.factorial⁻¹ : ℝ)•(diagonal ![a,b,c])^n)=_;rw[L.map_tsum f];have z:∀ M:Mat3,L M=M i j:=fun _=>rfl
   simp_rw[z,Matrix.smul_apply,d,smul_eq_mul]
   by_cases hij:i=j
   · subst hij;fin_cases i <;> simp[Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,smul_eq_mul]
   · simp[diagonal_apply_ne _ hij]
 have B:∀ J:Fin 2,opR (![bU 3,bU 4] J) F=(-1-Complex.I)•F:=fun J =>
   zB<|funext fun g=>by
     have k:HasDerivAt (fun t:ℝ=>Complex.exp ((-1-Complex.I)*(t:ℂ))*F.1 g)
         ((-1-Complex.I)*F.1 g) 0:=by
       simpa using (((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).const_mul (-1-Complex.I)).cexp).mul_const (F.1 g)
     fin_cases J
     · have hd:=za ((zt F).comp (contMDiff_const (c:=g).mul contMDiff_id)) sl3H1
       have heq:∀ t:ℝ,F.1 (g*ze (t•sl3H1)) =
           Complex.exp ((-1-Complex.I)*(t:ℂ))*F.1 g:=fun t=>by
         have hs:ze (t•sl3H1) = z9 (Real.exp t) (Real.exp (-t)) (exp_pos t).ne' (exp_pos (-t)).ne':=by
           apply SL3.ext
           have hsm:(t•sl3H1).1=diagonal ![t, -t,0]:=by
             rw[SetLike.val_smul,sl3H1];ext r s;by_cases hrs:r=s;(subst hrs;fin_cases r<;>(simp only[Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val];ring));simp only[Matrix.smul_apply,diagonal_apply_ne _ hrs,smul_zero]
           change exp (t•sl3H1).1=_;rw[hsm,y t (-t) 0 (by ring)]
           ext r s;fin_cases r<;>fin_cases s <;> simp[z9,diagonal,←exp_add]
         dsimp only[F,z0H]
         rw[hs,show g*z9 (Real.exp t) (Real.exp (-t)) _ _ =
           g*z9 (Real.exp t) (Real.exp (-t)) _ _*1 from (mul_one _).symm,
           z1k g (exp_pos t) (exp_pos (-t)) z00,
           (z2b g (exp_pos t) (exp_pos (-t)) z00).1,
           ← exp_add,add_neg_cancel,exp_zero,inv_one]
         have hdm:z05 (Real.exp t) 1=Complex.exp ((-1-Complex.I)*(t:ℂ)):=by
           rw[z05,mul_one,←Real.exp_neg t,log_one,log_exp,zero_sub,ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
         rw[hdm];ring
       have hres:=(hd.congr_of_eventuallyEq (Eventually.of_forall fun t=>(heq t).symm)).unique k
       have hop:(opR (bU 3) F).1 g=mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm sl3H1):=by simp only[opR,bU,z1J, ιS,liftUEA_ιG];rfl
       change (opR (bU 3) F).1 g=(-1-Complex.I)*F.1 g;rw[hop];exact hres
     · have hd:=za ((zt F).comp (contMDiff_const (c:=g).mul contMDiff_id)) sl3H2
       have heq:∀ t:ℝ,F.1 (g*ze (t•sl3H2)) =
           Complex.exp ((-1-Complex.I)*(t:ℂ))*F.1 g:=fun t=>by
         have hs:ze (t•sl3H2) = z9 1 (Real.exp t) one_ne_zero (exp_pos t).ne':=by
           apply SL3.ext
           have hsm:(t•sl3H2).1=diagonal ![0,t, -t]:=by
             rw[SetLike.val_smul,sl3H2];ext r s;by_cases hrs:r=s;(subst hrs;fin_cases r<;>(simp only[Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val];ring));simp only[Matrix.smul_apply,diagonal_apply_ne _ hrs,smul_zero]
           change exp (t•sl3H2).1=_;rw[hsm,y 0 t (-t) (by ring)]
           ext r s;fin_cases r<;>fin_cases s <;> simp[z9,diagonal,Real.exp_neg]
         dsimp only[F,z0H]
         rw[hs,show g*z9 1 (Real.exp t) _ _ =
           g*z9 1 (Real.exp t) _ _*1 from (mul_one _).symm,
           z1k g one_pos (exp_pos t) z00,
           (z2b g one_pos (exp_pos t) z00).1,one_mul]
         have hdm:z05 1 (Real.exp t)⁻¹ = Complex.exp ((-1-Complex.I)*(t:ℂ)):=by
           rw[←Real.exp_neg t,z05,inv_one,one_mul,log_one,log_exp,sub_zero,ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
         rw[hdm];ring
       have hres:=(hd.congr_of_eventuallyEq (Eventually.of_forall fun t=>(heq t).symm)).unique k
       have hop:(opR (bU 4) F).1 g=mfderiv zM zC (fun h=>F.1 (g*h)) 1 (z2.symm sl3H2):=by simp only[opR,bU,z1J, ιS,liftUEA_ιG];rfl
       change (opR (bU 4) F).1 g=(-1-Complex.I)*F.1 g;rw[hop];exact hres
 rw[map_add,LinearMap.add_apply,v,add_zero]
 induction p using MvPolynomial.induction_on with
 | C c=>rw[z6Q,eval_C,map_smul,map_one,LinearMap.smul_apply,Module.End.one_apply]
 | add p q hp hq=>simp only[map_add,LinearMap.add_apply,hp,hq,add_smul]
 | mul_X p J ih =>
   rw[z4a,map_mul,map_mul,eval_X,Module.End.mul_apply,B J,map_smul,ih,smul_smul];congr 1;fin_cases J<;>simp[mul_comm]
lemma z2r {E Z:Type}[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g:E→Z}{x:E}(h:f =ᶠ[𝓝 x] g) : ∀ m:ℕ,iteratedFDeriv ℝ m f x=iteratedFDeriv ℝ m g x
 | 0=>by ext;exact h.eq_of_nhds
 | m+1=>by
   have hfg:iteratedFDeriv ℝ m f =ᶠ[𝓝 x] iteratedFDeriv ℝ m g :=h.eventually_nhds.mono fun _ hy=>z2r hy m
   simp only[iteratedFDeriv_succ_eq_comp_left,Function.comp_apply];congr 1
   exact EventuallyEq.fderiv_eq hfg
lemma z2S {E K Z:Type}[PseudoMetricSpace E] [TopologicalSpace K] [CompactSpace K] [PseudoMetricSpace Z] {Φ : E→K→Z}{U:Set E}(j:IsOpen U) (hc:ContinuousOn (fun p:E×K => Φ p.1 p.2) (U ×ˢ Set.univ)) {x:E}(hx:x∈U) {ε : ℝ}(hε : 0 < ε) : ∃ δ > 0,Metric.ball x δ ⊆ U ∧ ∀ y,dist y x < δ → ∀ k:K,dist (Φ y k) (Φ x k) < ε := by
 obtain⟨r0,g,Y⟩:=Metric.isOpen_iff.mp j x hx
 classical
 have n:∀ k:K,∃ δ > 0,∃ V:Set K,IsOpen V∧k∈V ∧
     ∀ y,dist y x < δ → ∀ l∈V,dist (Φ y l) (Φ x k) < ε / 2:=fun k=>by
   have u:∀ᶠ p:E×K in 𝓝 (x,k),dist (Φ p.1 p.2) (Φ x k) < ε / 2 :=Metric.tendsto_nhds.mp ((hc (x,k) ⟨hx,Set.mem_univ k⟩).continuousAt (prod_mem_nhds (j.mem_nhds hx) Filter.univ_mem)) (ε / 2) (half_pos hε);rcases mem_nhds_prod_iff.mp u with⟨U1,hU1,V1,hV1,hUV⟩;obtain⟨δ,hδ,hδB⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem hU1 (j.mem_nhds hx));obtain⟨V,c,d,J⟩:=mem_nhds_iff.mp hV1;exact⟨δ,hδ,V,d,J,fun y hy l hl=>hUV (Set.mk_mem_prod (hδB hy).1 (c hl))⟩
 choose δf hδf Vf hVf J hbd using n
 obtain⟨S,Q⟩:=isCompact_univ.elim_finite_subcover Vf hVf (fun k _=>Set.mem_iUnion.mpr ⟨k,J k⟩)
 refine⟨S.fold min r0 δf, ?_, ?_,fun y hy k => ?_⟩
 · have:∀ s:Finset K,0 < s.fold min r0 δf:=fun s =>
     Finset.induction_on s g fun a t _ ih=>by rw[Finset.fold_insert_idem];exact lt_min (hδf a) ih
   exact this S
 · have:∀ s:Finset K,s.fold min r0 δf≤r0:=fun s =>
     Finset.induction_on s le_rfl fun a t _ ih=>by rw[Finset.fold_insert_idem];exact (min_le_right _ _).trans ih
   exact (Metric.ball_subset_ball (this S)).trans Y
 · have r:∀ a∈S,S.fold min r0 δf ≤ δf a:=by
     intro a;refine Finset.induction_on S (fun ha=>(Finset.notMem_empty a ha).elim) fun b t _ ih ha=>by
       rw[Finset.fold_insert_idem];rcases Finset.mem_insert.mp ha with rfl | hat
       · exact min_le_left _ _
       · exact (min_le_right _ _).trans (ih hat)
   obtain⟨a,o,q⟩:=Set.mem_iUnion₂.mp (Q (Set.mem_univ k));have e:dist y x < δf a:=lt_of_lt_of_le hy (r a o)
   have m:dist x x < δf a:=by simpa using hδf a
   calc dist (Φ y k) (Φ x k)
       ≤ dist (Φ y k) (Φ x a)+dist (Φ x a) (Φ x k):=dist_triangle _ _ _
     _ < ε / 2 + ε / 2:=add_lt_add (hbd a y e k q)
         (by rw[dist_comm];exact hbd a x m k q)
     _ = ε := add_halves ε
def z7i (E K Z:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Z] [NormedSpace ℝ Z] : C(K,E →L[ℝ] Z) →L[ℝ] (E →L[ℝ] C(K,Z)) :=
 LinearMap.mkContinuous
   { toFun:=fun G:C(K,E →L[ℝ] Z)=>(LinearMap.mkContinuous
       { toFun:=fun v:E=>(⟨fun k=>G k v,G.continuous.clm_apply continuous_const⟩:C(K,Z))
         map_add':=fun _ _=>by ext k;simp
         map_smul':=fun _ _=>by ext k;simp }
       ‖G‖ fun v=>(ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg G) (norm_nonneg v))).mpr fun k => ((G k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm k) (norm_nonneg v)):E →L[ℝ] C(K,Z))
     map_add':=fun _ _=>by ext v k;rfl
     map_smul':=fun _ _=>by ext v k;rfl }
   1 fun G=>by
     rw[one_mul];refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun v => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg G) (norm_nonneg v))).mpr fun k => ((G k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm k) (norm_nonneg v))
lemma z3A {E K:Type}[NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K] [CompactSpace K] {U:Set E}(q:IsOpen U) (n:ℕ) : ∀{Z:Type}[NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ψ : E→K→Z}(hck:∀ x,Continuous (Ψ x)),(∀ x∈U,∀ k:K,ContDiffAt ℝ (∞:ℕ∞ω) (fun y => Ψ y k) x) → (∀ m:ℕ,ContinuousOn (fun p:E×K=>iteratedFDeriv ℝ m (fun y => Ψ y p.2) p.1) (U ×ˢ Set.univ)) → ∀ x∈U,ContDiffAt ℝ (n:ℕ∞ω) (fun y:E=>(⟨Ψ y,hck y⟩:C(K,Z))) x:=by
 induction n with
 | zero =>
   intro Z _ _ Ψ hck _ hit x hx;refine contDiffAt_zero.mpr ⟨U,q.mem_nhds hx,q.continuousOn_iff.mpr fun x' hx'=>Metric.continuousAt_iff.mpr fun ε hε => ?_⟩
   have g:ContinuousOn (fun p:E×K => Ψ p.1 p.2) (U ×ˢ Set.univ):=by
     have h:=(continuousMultilinearCurryFin0 ℝ E Z).continuous.comp_continuousOn (hit 0);exact h.congr fun p _=>rfl
   obtain⟨δ,hδ,_,hbd⟩:=z2S q g hx' (half_pos hε);exact⟨δ,hδ,fun {y} hy=>lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun k=>(hbd y hy k).le) (half_lt_self hε)⟩
 | succ n ihn =>
   intro Z _ _ Ψ hck hsm hit x hx
   classical
   let Ψ1:E→K→E →L[ℝ] Z:=fun y k =>
     if y∈U then fderiv ℝ (fun z => Ψ z k) y else 0
   have a:ContinuousOn (fun p:E×K=>fderiv ℝ (fun z => Ψ z p.2) p.1) (U ×ˢ Set.univ):=by
     have h:=(continuousMultilinearCurryFin1 ℝ E Z).continuous.comp_continuousOn (hit 1);refine h.congr fun p _ => ?_;ext v;simp[iteratedFDeriv_one_apply]
   have j:∀ y,Continuous (Ψ1 y):=fun y=>by
     by_cases hy:y∈U
     · simp only[Ψ1,if_pos hy]
       exact a.comp_continuous (continuous_const.prodMk continuous_id) fun k=>⟨hy,trivial⟩
     · simp only[Ψ1,if_neg hy];exact continuous_const
   have Q:∀ y∈U,∀ k:K,ContDiffAt ℝ (∞:ℕ∞ω) (fun z => Ψ1 z k) y:=fun y hy k =>
     ((hsm y hy k).fderiv_right (m:=(∞:ℕ∞ω)) (by rfl)).congr_of_eventuallyEq
       (Filter.mem_of_superset (q.mem_nhds hy) fun z hz=>if_pos hz)
   have b:∀ m:ℕ,ContinuousOn
       (fun p:E×K=>iteratedFDeriv ℝ m (fun z => Ψ1 z p.2) p.1) (U ×ˢ Set.univ):=fun m=>by
     have h:=(continuousMultilinearCurryRightEquiv' ℝ m E Z).continuous.comp_continuousOn (hit (m+1));refine h.congr fun ⟨y,k⟩ ⟨hy,_⟩ => ?_
     have e:iteratedFDeriv ℝ m (fun z => Ψ1 z k) y = iteratedFDeriv ℝ m (fun z=>fderiv ℝ (fun w => Ψ w k) z) y :=z2r (Filter.mem_of_superset (q.mem_nhds hy) fun z hz=>if_pos hz) m
     rw[e];ext v u;change _=iteratedFDeriv ℝ (m+1) (fun w => Ψ w k) y (Fin.snoc v u);simpa only[Fin.init_snoc,Fin.snoc_last] using (iteratedFDeriv_succ_apply_right (Fin.snoc v u)).symm
   let evalCLM:=z7i E K Z
   have f:∀ y∈U,HasFDerivAt (fun z:E=>(⟨Ψ z,hck z⟩:C(K,Z)))
       (evalCLM ⟨Ψ1 y,j y⟩) y:=fun y hy =>
     hasFDerivAt_iff_isLittleO.mpr<|Asymptotics.isLittleO_iff.mpr fun ε hε => by
     obtain⟨δ,hδ,hδU,hbd⟩:=z2S (Φ := Ψ1) q (a.congr fun ⟨w,k⟩ ⟨hw,_⟩=>if_pos hw) hy (half_pos hε)
     filter_upwards [Metric.ball_mem_nhds y hδ] with z hz;refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun k => ?_
     have Y:∀ w∈Metric.ball y δ,HasFDerivWithinAt (fun w' => Ψ w' k-fderiv ℝ (fun u => Ψ u k) y w')
           (fderiv ℝ (fun u => Ψ u k) w-fderiv ℝ (fun u => Ψ u k) y) (Metric.ball y δ) w :=
       fun w hw=>(((hsm w (hδU hw) k).differentiableAt i0).hasFDerivAt.sub (fderiv ℝ (fun u => Ψ u k) y).hasFDerivAt).hasFDerivWithinAt
     have d:=(convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le Y
       (fun w hw=>by simpa only[Ψ1,if_pos (hδU hw),if_pos hy,dist_eq_norm] using (hbd w hw k).le) (Metric.mem_ball_self hδ) hz
     have c : Ψ z k - Ψ y k - Ψ1 y k (z-y) = (Ψ z k-fderiv ℝ (fun u => Ψ u k) y z)-(Ψ y k-fderiv ℝ (fun u => Ψ u k) y y):=by
       simp only[Ψ1,if_pos hy,map_sub];abel
     change ‖Ψ z k - Ψ y k - Ψ1 y k (z-y)‖ ≤ ε * ‖z-y‖;rw[c];exact d.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) (norm_nonneg _))
   have J:ContDiffAt ℝ (n:ℕ∞ω) (fun y=>(⟨Ψ1 y,j y⟩:C(K,E →L[ℝ] Z))) x :=ihn j Q b x hx
   exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨evalCLM∘fun y=>⟨Ψ1 y,j y⟩,⟨U,q.mem_nhds hx,f⟩,(ContinuousLinearMap.contDiff (𝕜 := ℝ) (E:=C(K,E →L[ℝ] Z)) (F:=E →L[ℝ] C(K,Z)) evalCLM).contDiffAt.comp x J⟩
lemma z20 {G:sl3×sl3→ℂ} : ∀(m:ℕ) {x z:sl3},ContDiffAt ℝ ((m:ℕ):ℕ∞ω) G (x,z) → iteratedFDeriv ℝ m (fun y=>G (y,z)) x = (iteratedFDeriv ℝ m G (x,z)).compContinuousLinearMap
         (fun _=>ContinuousLinearMap.inl ℝ sl3 sl3)
 | 0,_,_,_=>by ext;rfl
 | m+1,x,z,hG=>by
   let inlL:(ContinuousMultilinearMap ℝ (fun _ : Fin m=>sl3×sl3) ℂ) →L[ℝ]
       ContinuousMultilinearMap ℝ (fun _ : Fin m=>sl3) ℂ :=
     ContinuousMultilinearMap.compContinuousLinearMapL (fun _=>ContinuousLinearMap.inl ℝ sl3 sl3)
   have hGe:∀ᶠ q:sl3×sl3 in 𝓝 (x,z),ContDiffAt ℝ ((m:ℕ):ℕ∞ω) G q :=
     (hG.of_le (by norm_cast;omega)).eventually (by simp)
   have hev:(fun y=>iteratedFDeriv ℝ m (fun w=>G (w,z)) y) =ᶠ[𝓝 x]
       fun y=>inlL (iteratedFDeriv ℝ m G (y,z)):=by
     filter_upwards [(ContinuousAt.prodMk continuousAt_id continuousAt_const).preimage_mem_nhds hGe]
       with y hy
     exact z20 m hy
   have a:HasFDerivAt (iteratedFDeriv ℝ m G) (fderiv ℝ (iteratedFDeriv ℝ m G) (x,z)) (x,z) :=
     ((hG.iteratedFDeriv_right (m:=(1:ℕ∞ω)) (i:=m) (by norm_cast;omega)).differentiableAt one_ne_zero).hasFDerivAt
   have Y:HasFDerivAt (fun y:sl3=>(y,z)) (ContinuousLinearMap.inl ℝ sl3 sl3) x :=hasFDerivAt_prodMk_left x z
   have J:=HasFDerivAt.comp (g:=iteratedFDeriv ℝ m G) (f:=fun y:sl3=>(y,z)) x a Y
   have Q:=HasFDerivAt.comp (g:=inlL) x inlL.hasFDerivAt J
   ext v;rw[iteratedFDeriv_succ_apply_left,hev.fderiv_eq];change (fderiv ℝ (inlL∘iteratedFDeriv ℝ m G∘fun y=>(y,z)) x (v 0)) (Fin.tail v)=_
   rw[Q.fderiv]
   simpa only[inlL,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousMultilinearMap.compContinuousLinearMapL_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,Fin.tail_def] using
     (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n:=m) (f:=G) (x:=(x,z)) (fun j:Fin (m+1)=>(v j,(0:sl3)))).symm
def z6z (F:Cinf) (g:SL3):C(SO3,ℂ) :=⟨fun k=>F.1 (g⁻¹ * k.1),(zt F).continuous.comp ((contMDiff_const.mul contMDiff_id:ContMDiff zM zM ∞ _).continuous.comp continuous_subtype_val)⟩
lemma z6a (F:Cinf) (U:Set sl3) (J:IsOpen U) (cs:sl3→SL3)
  (e:ContMDiffOn zM zM ∞ cs U) (m:ℕ) (d:∀ y,Decidable (y∈U)) :
  ContinuousOn (fun p:sl3×SO3 => iteratedFDeriv ℝ m (fun y=>@ite _ (y∈U) (d y) (F.1 ((cs y)⁻¹ * p.2.1)) 0) p.1)
   (U ×ˢ Set.univ):=by
 rintro⟨x,k⟩ ⟨hx,_⟩;let j:=chartAt sl3 k.1;have l:j k.1∈j.target:=j.map_source (mem_chart_source sl3 k.1);have a:ContMDiffAt zM zM ∞ j.symm (j k.1) :=contMDiffOn_chart_symm.contMDiffAt (j.open_target.mem_nhds l);let G:sl3×sl3→ℂ:=fun q=>F.1 ((cs q.1)⁻¹ * j.symm q.2)
 have n:ContDiffAt ℝ (∞:ℕ∞ω) G (x,j k.1):=by
  have h1:ContMDiffAt 𝓘(ℝ,sl3×sl3) zM ∞ (fun q:sl3×sl3=>cs q.1) (x,j k.1) :=(e.contMDiffAt (J.mem_nhds hx)).comp (x,j k.1) contDiffAt_fst.contMDiffAt
  have o:ContMDiffAt 𝓘(ℝ,sl3×sl3) zM ∞ (fun q:sl3×sl3=>j.symm q.2) (x,j k.1) :=a.comp (x,j k.1) contDiffAt_snd.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.mp ((zt F).contMDiffAt.comp (x,j k.1) (h1.inv.mul o))
 let Y:ContinuousMultilinearMap ℝ (fun _ : Fin m=>sl3×sl3) ℂ →L[ℝ]
   ContinuousMultilinearMap ℝ (fun _ : Fin m=>sl3) ℂ :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _=>ContinuousLinearMap.inl ℝ sl3 sl3)
 have c:ContinuousAt (fun q:sl3×sl3=>iteratedFDeriv ℝ m (fun y=>G (y,q.2)) q.1) (x,j k.1):=by
  have h1:=(n.iteratedFDeriv_right (m:=(0:ℕ∞ω)) (i:=m) (by norm_cast;exact le_top)).continuousAt
  exact (Y.continuous.continuousAt.comp h1).congr
   (Filter.mem_of_superset ((n.of_le (show ((m:ℕ):ℕ∞ω)≤(∞:ℕ∞ω) by norm_cast;exact le_top)).eventually (by simp))
    fun ⟨_,_⟩ hq=>(z20 m hq).symm)
 have b:ContinuousAt (fun p:sl3×SO3=>(p.1,j p.2.1)) (x,k) :=continuousAt_fst.prodMk (ContinuousAt.comp (g:=j) (f:=fun p:sl3×SO3=>p.2.1) (j.continuousAt (mem_chart_source sl3 k.1)) ((continuous_subtype_val.comp continuous_snd).continuousAt))
 have Q:ContinuousAt (fun p:sl3×SO3=>iteratedFDeriv ℝ m (fun y=>G (y,j p.2.1)) p.1) (x,k) :=ContinuousAt.comp (f:=fun p:sl3×SO3=>(p.1,j p.2.1))
   (g:=fun q:sl3×sl3=>iteratedFDeriv ℝ m (fun y=>G (y,q.2)) q.1) c b
 refine (Q.congr ?_).continuousWithinAt
 filter_upwards [prod_mem_nhds (J.mem_nhds hx) (continuous_subtype_val.continuousAt.preimage_mem_nhds (chart_source_mem_nhds sl3 k.1))]
  with⟨x',k'⟩ ⟨hx',hk'⟩
 exact z2r (Filter.mem_of_superset (J.mem_nhds hx') fun y hy=>by
  change F.1 ((cs y)⁻¹ * j.symm (j k'.1))=@ite _ (y∈U) (d y) (F.1 ((cs y)⁻¹ * k'.1)) 0
  rw[if_pos hy,j.left_inv hk']) m
lemma z4x (F:Cinf):ContMDiff zM 𝓘(ℝ,C(SO3,ℂ)) ∞ (z6z F):=fun g0=>by
 let cg:=chartAt sl3 g0;have hUo:IsOpen cg.target:=cg.open_target;have hx0:cg g0∈cg.target:=cg.map_source (mem_chart_source sl3 g0);let d:∀ y,Decidable (y∈cg.target):=fun _=>Classical.propDecidable _
 let Ψ : sl3→SO3→ℂ:=fun x k=>@ite _ (x∈cg.target) (d x) (F.1 ((cg.symm x)⁻¹ * k.1)) 0
 have hck:∀ x,Continuous (Ψ x):=fun x=>by
   by_cases hx:x∈cg.target
   · simp only[Ψ,if_pos hx]
     exact (zt F).continuous.comp ((contMDiff_const.mul contMDiff_id : ContMDiff zM zM ∞ _).continuous.comp continuous_subtype_val)
   · simp only[Ψ,if_neg hx];exact continuous_const
 have hsm:∀ x∈cg.target,∀ k:SO3,ContDiffAt ℝ (∞:ℕ∞ω) (fun y => Ψ y k) x:=fun x hx k=>by
   have h1:ContDiffAt ℝ (∞:ℕ∞ω) (fun y=>F.1 ((cg.symm y)⁻¹ * k.1)) x :=contMDiffAt_iff_contDiffAt.mp<|(zt F).contMDiffAt.comp x <| ((contMDiffOn_chart_symm.contMDiffAt (hUo.mem_nhds hx)).inv).mul contMDiffAt_const
   exact h1.congr_of_eventuallyEq (Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy=>if_pos hy)
 have hcd:ContDiffAt ℝ (∞:ℕ∞ω) (fun y:sl3=>(⟨Ψ y,hck y⟩:C(SO3,ℂ))) (cg g0) :=contDiffAt_infty.mpr fun n=>z3A hUo n hck hsm
     (fun m=>z6a F cg.target hUo cg.symm contMDiffOn_chart_symm m d) (cg g0) hx0
 exact (hcd.contMDiffAt.comp g0 (contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds sl3 g0))).congr_of_eventuallyEq
   (Filter.mem_of_superset (chart_source_mem_nhds sl3 g0) fun g hg =>
     ContinuousMap.ext fun k=>by
       change F.1 (g⁻¹ * k.1) = Ψ (cg g) k;simp only[Ψ,if_pos (cg.map_source hg),cg.left_inv hg])
lemma z5G (F:Cinf) (X:GLA0) : mfderiv zM 𝓘(ℝ,C(SO3,ℂ)) (z6z F) 1 X = ⟨fun k=>(dL X F).1 k.1,(zt (dL X F)).continuous.comp continuous_subtype_val⟩:=by
 have Q:=za (z4x F) (z2 X);simp only[LieEquiv.symm_apply_apply] at Q;refine ContinuousMap.ext fun k => ?_
 let j:C(SO3,ℂ) →L[ℝ] ℂ:=(ContinuousMap.evalCLM ℂ k).restrictScalars ℝ
 have y:HasDerivAt (fun t:ℝ=>F.1 ((ze (t•(z2 X:sl3)))⁻¹ * k.1))
   ((show C(SO3,ℂ) from mfderiv zM 𝓘(ℝ,C(SO3,ℂ)) (z6z F) 1 X) k) 0 :=
  j.hasFDerivAt.comp_hasDerivAt 0 Q
 have q:=zl
  ((zt F).comp (contMDiff_id.mul (contMDiff_const (c:=k.1)))) (z2 X)
 simp only[LieEquiv.symm_apply_apply] at q
 have J:(fun t:ℝ=>F.1 ((ze (t•(z2 X:sl3)))⁻¹ * k.1)) = fun t=>F.1 (ze (-(t•(z2 X:sl3)))*k.1) :=
  funext fun t=>by rw[z53]
 exact (y.congr_of_eventuallyEq (Eventually.of_forall fun t=>(congrFun J t).symm)).unique q
def z2s (F:Cinf) (hF:z1Z F):H0 :=zn ⟨fun k:SO3=>F.1 k.1,(zt F).continuous.comp continuous_subtype_val⟩
  (fun k r=>hF.1 k.1 r)
lemma z7f (F:Cinf) (hF:z1Z F) (g:SL3) : pi0 g (z2s F hF) = zn ⟨fun k:SO3=>F.1 (g⁻¹ * k.1),(zt F).continuous.comp ((contMDiff_const.mul contMDiff_id:ContMDiff zM zM ∞ _).continuous.comp continuous_subtype_val)⟩ (fun k r=>by change F.1 (g⁻¹ * (k.1*(zb r).1))=_;rw[←mul_assoc,hF.1];rfl):=by
 apply zB;apply Lp.ext
 filter_upwards [z0E g (z2s F hF),(z0D g⁻¹).tendsto_ae.eventually (z1e _ _),z1e ⟨fun k:SO3=>F.1 (g⁻¹ * k.1),(zt F).continuous.comp ((contMDiff_const.mul contMDiff_id:ContMDiff zM zM ∞ _).continuous.comp continuous_subtype_val)⟩ _] with k a1 a2 a3
 have y:((z2s F hF).1:SO3→ℂ) (iwK (g⁻¹ * k.1))=F.1 (iwK (g⁻¹ * k.1)).1:=a2;rw[show (pi0 g (z2s F hF)).1=(z1d g (z2s F hF)).1 from rfl,a1,y,a3];change iwMult (g⁻¹ * k.1)*F.1 (iwK (g⁻¹ * k.1)).1=F.1 (g⁻¹ * k.1);obtain⟨n,hn,q⟩:=z0C (g⁻¹ * k.1)
 conv_rhs=>rw[q]
 rw[hF.2 _ (zw _) (z0d _) hn];rfl
lemma z6Z {V E:Type}[NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (W:Submodule ℂ V) [W.HasOrthogonalProjection] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (toL:E →L[ℝ] V) (f:SL3→W) (Φ : SL3→E)
  (hΦ : ContMDiff zM 𝓘(ℝ,E) ∞ Φ) (y:∀ g,(f g:V)=toL (Φ g)) :
  let _ : NormedSpace ℝ W:=NormedSpace.restrictScalars ℝ ℂ W
  ContMDiff zM 𝓘(ℝ,W) ∞ f ∧ ∀ X:GLA0,(show W from mfderiv zM 𝓘(ℝ,W) f 1 X).1=toL (mfderiv zM 𝓘(ℝ,E) Φ 1 X):=by
 let _ : NormedSpace ℝ W:=NormedSpace.restrictScalars ℝ ℂ W;have _ : IsScalarTower ℝ ℂ W:=IsScalarTower.restrictScalars ℝ ℂ W;have _ : ContinuousSMul ℝ W:=IsScalarTower.continuousSMul ℂ;let _ : NormedSpace ℝ V:=NormedSpace.restrictScalars ℝ ℂ V;let P:V →L[ℝ] W:=W.orthogonalProjectionOnto.restrictScalars ℝ;have J:ContMDiff zM 𝓘(ℝ,W) ∞ f :=(P.contDiff.contMDiff.comp ((toL.contDiff.contMDiff.comp hΦ).congr y)).congr fun g => zB (W.starProjection_eq_self_iff.mpr (f g).2).symm
 refine⟨J,fun X => ?_⟩
 let q:W →L[ℝ] V:=W.subtypeL.restrictScalars ℝ
 have j:=mfderiv_comp (I:=zM) (I' := 𝓘(ℝ,W)) (I'' := 𝓘(ℝ,V)) (1:SL3)
  q.differentiableAt.mdifferentiableAt ((J 1).mdifferentiableAt i0)
 have Q:=mfderiv_comp (I:=zM) (I' := 𝓘(ℝ,E)) (I'' := 𝓘(ℝ,V)) (1:SL3)
  toL.differentiableAt.mdifferentiableAt ((hΦ 1).mdifferentiableAt i0)
 rw[show q∘f=toL ∘ Φ from funext y,Q,
   show mfderiv 𝓘(ℝ,W) 𝓘(ℝ,V) q (f 1)=q from (mfderiv_eq_fderiv.trans q.hasFDerivAt.fderiv),
   show mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) toL (Φ 1)=toL from (mfderiv_eq_fderiv.trans toL.hasFDerivAt.fderiv)] at j
 exact congrArg (fun L=>(L X:V)) j.symm
lemma z02 (F:Cinf) (hF:z1Z F) : ∃ hsm:z2s F hF∈smoothVec,∀ X:GLA0,(dPi X ⟨z2s F hF,hsm⟩:H0)=z2s (opL (ιG X) F) (z2q hF (ιG X)):=by
 let _ : NormedSpace ℝ L2K:=NormedSpace.restrictScalars ℝ ℂ L2K;let q:C(SO3,ℂ) →L[ℝ] L2K:=(ContinuousMap.toLp (E:=ℂ) 2 muK ℂ).restrictScalars ℝ
 obtain⟨hf,hd⟩:=z6Z H0Sub q (fun g=>pi0 g (z2s F hF)) (z6z F)
  (z4x F) (fun g=>by rw[z7f];rfl)
 refine⟨hf,fun X=>zB ((hd X).trans ?_)⟩
 rw[z5G F X,show dL X F=opL (ιG X) F by simp only[opL,liftUEA_ιG]];rfl
lemma z70 (u:Env0) (F:Cinf) (hF:z1Z F) : (z1i u ⟨z2s F hF,(z02 F hF).1⟩:H0) = z2s (opL u F) (z2q hF u):=by
 revert F hF
 refine z2p (P:=fun u=>∀(F:Cinf) (hF:z1Z F),(z1i u ⟨z2s F hF,(z02 F hF).1⟩:H0) = z2s (opL u F) (z2q hF u))
  (fun _ _=>by simp)
  (fun X F hF=>(piUEA_ιG_coe_aux X _).trans ((z02 F hF).2 X))
  (fun {_ _} ha hb F hF=>by
   simp only[map_add,LinearMap.add_apply,Submodule.coe_add,ha F hF,hb F hF]
   apply zB;exact (map_add (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ) _ _).symm)
  (fun c {_} ha F hF=>by
   simp only[map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,ha F hF]
   apply zB;exact (map_smul (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ) c _).symm)
  (fun {a b} ha hb F hF=>by
   simp only[map_mul,Module.End.mul_apply];have q:z1i b ⟨z2s F hF,(z02 F hF).1⟩ = ⟨z2s (opL b F) (z2q hF b),(z02 _ _).1⟩:=zB (hb F hF)
   rw[q,ha (opL b F) (z2q hF b)]) u
lemma z6R (f:H0) {ε : ℝ}(hε : 0 < ε) : ∃(φ : SL3→ℂ) (hφ : ContMDiff zM zC ∞ φ)
     (hM:∀(g:SL3) (r:Fin 4), φ (g*(zb r).1)=zc r * φ g),
     ‖f-z2s (z0H φ hφ) (zy hφ hM)‖ < ε := by
 obtain⟨ψ,hψM,hψd⟩:=z4r f (half_pos hε);let y:SO3→Fin 3×Fin 3→ℂ:=fun k p=>((k.1.1 p.1 p.2:ℝ):ℂ)
 let A:StarSubalgebra ℂ C(SO3,ℂ) :=
   { carrier:={h | ∃ P:MvPolynomial (Fin 3×Fin 3) ℂ,∀ k,h k=eval (y k) P}
     mul_mem':=by rintro _ _ ⟨P,hP⟩ ⟨Q,hQ⟩;exact⟨P*Q,fun k=>by simp[hP k,hQ k]⟩
     one_mem':=⟨1,fun _=>by simp⟩
     add_mem':=by rintro _ _ ⟨P,hP⟩ ⟨Q,hQ⟩;exact⟨P+Q,fun k=>by simp[hP k,hQ k]⟩
     zero_mem':=⟨0,fun _=>by simp⟩
     algebraMap_mem':=fun c=>⟨MvPolynomial.C c,fun _=>by simp⟩
     star_mem':=by
       rintro fn ⟨P,hP⟩;refine⟨MvPolynomial.map (starRingEnd ℂ) P,fun k => ?_⟩
       change starRingEnd ℂ (fn k)=_;rw[hP k];clear hP
       induction P using MvPolynomial.induction_on with
       | C c=>simp
       | add p q hp hq=>simp only[map_add,hp,hq]
       | mul_X p idx ih=>simp only[map_mul,MvPolynomial.map_X,eval_X,ih,y,Complex.conj_ofReal] }
 have J:A.SeparatesPoints:=fun k1 k2 hne=>by
   have m:k1.1.1≠k2.1.1:=fun h=>hne (zB (SL3.ext h))
   obtain⟨i,j,hij⟩:∃ i j,k1.1.1 i j≠k2.1.1 i j:=by
     by_contra h;push Not at h;exact m (Matrix.ext h)
   let w:C(SO3,ℂ):=⟨fun k=>y k (i,j),continuous_ofReal.comp
     ((zf i j).continuous.comp continuous_subtype_val)⟩
   exact⟨w,⟨w,⟨MvPolynomial.X (i,j),fun _=>by simp[w]⟩,rfl⟩,fun h=>hij (Complex.ofReal_injective h)⟩
 have l:=ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A J;have e : ψ ∈ A.topologicalClosure:=l.symm▸trivial;obtain⟨q,⟨P,hP⟩,hqd⟩:=Metric.mem_closure_iff.mp e (ε / 2) (half_pos hε);let n:SL3→ℂ:=fun g=>eval (fun p:Fin 3×Fin 3=>((g.1 p.1 p.2:ℝ):ℂ)) P
 have D:ContMDiff zM zC ∞ n:=by
   have Y:∀ Q:MvPolynomial (Fin 3×Fin 3) ℂ,ContMDiff zM zC ∞
       (fun g:SL3=>eval (fun p:Fin 3×Fin 3=>((g.1 p.1 p.2:ℝ):ℂ)) Q):=fun Q=>by
     induction Q using MvPolynomial.induction_on with
     | C _=>simpa only[eval_C] using (contMDiff_const:ContMDiff zM zC ∞ _)
     | add _ _ hp hq=>exact (hp.add hq).congr fun _=>map_add _ _ _
     | mul_X _ idx ih =>
       exact (z3Q ih (Complex.ofRealCLM.contDiff.contMDiff.comp (zf idx.1 idx.2))).congr
         fun g=>by rw[map_mul,eval_X];rfl
   exact Y P
 let φ : SL3→ℂ:=fun g=>(4:ℂ)⁻¹ * ∑ r:Fin 4,zc r*n (g*(zb r).1)
 have hφ : ContMDiff zM zC ∞ φ :=z3Q contMDiff_const (ContMDiff.sum fun r _ => z3Q contMDiff_const (D.comp (contMDiff_id.mul contMDiff_const)))
 have hM:∀(g:SL3) (r:Fin 4), φ (g*(zb r).1)=zc r * φ g:=fun g s=>by
   dsimp only[φ];rw[←mul_left_comm,mul_sum]
   have hm:∀ a b:Fin 4,g*(zb a).1*(zb b).1=g*(zb (z4K a b)).1 :=
     fun a b=>by rw[mul_assoc,show (zb a).1*(zb b).1=(zb (z4K a b)).1 from congrArg Subtype.val (z2B a b)]
   simp only[sum_univ_four,hm]
   have E:zc 0=1:=by simp[zc,z04]
   have G:zc 1=1:=by simp[zc,z04]
   have B:zc 2 = -1:=by simp[zc,z04]
   have u:zc 3 = -1:=by simp[zc,z04]
   have x:∀ a b:Fin 4,z4K a b = ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] a b:=fun a b=>by fin_cases a<;>fin_cases b<;>decide
   fin_cases s <;> (simp only[zero_eta,mk_one,Fin.reduceFinMk,x,Matrix.cons_val,E,G,B,u];ring)
 refine⟨φ,hφ,hM, ?_⟩
 have v:∀ k:SO3,‖ψ k-(z0H φ hφ).1 k.1‖ ≤ dist ψ q:=fun k=>by
   have L:(z0H φ hφ).1 k.1 = φ k.1:=by simp[z0H,z2D,(z2a k).1]
   have hψa : ψ k=(4:ℂ)⁻¹ * ∑ r:Fin 4,zc r * ψ (k*zb r):=by
     simp_rw[hψM,←mul_assoc,z3H,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
   rw[L,hψa];dsimp only[φ]
   rw[←mul_sub,←sum_sub_distrib,norm_mul,show ‖(4:ℂ)⁻¹‖=(4:ℝ)⁻¹ by norm_num]
   have z:‖∑ r:Fin 4,(zc r * ψ (k*zb r)-zc r*n (k.1*(zb r).1))‖ ≤ ∑ _r:Fin 4,dist ψ q :=
     (norm_sum_le _ _).trans<|Finset.sum_le_sum fun r _=>by
       rw[←mul_sub,norm_mul,z2Q,one_mul,show n (k.1*(zb r).1)=q (k*zb r) from
         (hP (k*zb r)).symm,←dist_eq_norm]
       exact ContinuousMap.dist_apply_le_dist _
   have hm:=mul_le_mul_of_nonneg_left z (show (0:ℝ)≤(4:ℝ)⁻¹ by norm_num)
   simpa[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hm
 have t:‖zn ψ hψM-z2s (z0H φ hφ) (zy hφ hM)‖ ≤ dist ψ q:=by
   have H:ofReal (‖zn ψ hψM-z2s (z0H φ hφ) (zy hφ hM)‖ ^ 2) ≤
       ofReal (dist ψ q^2):=by
     change ofReal (‖(zn ψ hψM).1-(z2s (z0H φ hφ) _).1‖ ^ 2)≤_;rw[z14]
     calc ∫⁻ k,‖((zn ψ hψM).1-(z2s (z0H φ hφ) _).1:L2K) k‖ₑ ^ 2 ∂muK
         ≤ ∫⁻ _k,ofReal (dist ψ q^2) ∂muK:=lintegral_mono_ae<|by
           let Fφ := z0H φ hφ;have hFφ := zy hφ hM;let K:C(SO3,ℂ):=⟨fun k=>Fφ.1 k.1,(zt Fφ).continuous.comp continuous_subtype_val⟩
           filter_upwards [Lp.coeFn_sub (zn ψ hψM).1 (z2s Fφ hFφ).1,z1e ψ hψM,z1e K (fun k r=>hFφ.1 k.1 r)] with k a1 a2 a3
           have o:((z2s Fφ hFφ).1:SO3→ℂ) k=Fφ.1 k.1:=a3;rw[a1,Pi.sub_apply,a2,o,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)];exact ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (v k) 2)
       _=ofReal (dist ψ q^2):=by simp
   exact le_of_sq_le_sq ((ofReal_le_ofReal_iff (sq_nonneg _)).mp H) dist_nonneg
 rw[show f-z2s (z0H φ hφ) (zy hφ hM) =
   (f-zn ψ hψM)+(zn ψ hψM-z2s (z0H φ hφ) (zy hφ hM)) by abel]
 linarith [norm_add_le (f-zn ψ hψM) (zn ψ hψM-z2s (z0H φ hφ) (zy hφ hM))]
lemma z0z (D:Subalgebra.center ℂ Env0) (p:MvPolynomial (Fin 2) ℂ)
  (hp:z0q D.1-z1B p∈upperIdeal)
  {φ : SL3→ℂ}(hφ : ContMDiff zM zC ∞ φ)
  (hM:∀(g:SL3) (r:Fin 4), φ (g*(zb r).1)=zc r * φ g) :
  let v:smoothVec:=⟨z2s (z0H φ hφ) (zy hφ hM),
   (z02 _ (zy hφ hM)).1⟩
  z1i D.1 v=eval ![-1-Complex.I, -1-Complex.I] p•v:=by
 intro v;apply zB
 have Y:opL D.1 (z0H φ hφ) =
   eval ![-1-Complex.I, -1-Complex.I] p•z0H φ hφ := by
  have j:opL D.1 (z0H φ hφ)=opR (z0q D.1) (z0H φ hφ) :=
   zB<|funext fun g=>by
    rw[z6g,z5l g⁻¹ (z3O D.2)]
  rw[j,show z0q D.1=z1B p +
   (z0q D.1-z1B p) by abel]
  exact z6y hφ p hp
 change (z1i D.1 v:H0)=eval ![-1-Complex.I, -1-Complex.I] p•(v:H0);rw[z70];apply zB
 let y:ℂ:=eval ![-1-Complex.I, -1-Complex.I] p
 let a:C(SO3,ℂ):=⟨fun k:SO3=>(opL D.1 (z0H φ hφ)).1 k.1,
  (zt (opL D.1 (z0H φ hφ))).continuous.comp continuous_subtype_val⟩
 let Q:C(SO3,ℂ):=⟨fun k:SO3=>(z0H φ hφ).1 k.1,
  (zt (z0H φ hφ)).continuous.comp continuous_subtype_val⟩
 have q:a=y•Q:=by ext k;exact congrFun (congrArg Subtype.val Y) k.1
 have J:(ContinuousMap.toLp (E:=ℂ) 2 muK ℂ) a = y•(ContinuousMap.toLp (E:=ℂ) 2 muK ℂ) Q:=by
  rw[q];exact map_smul (ContinuousMap.toLp (E:=ℂ) 2 muK ℂ) y Q
 exact J
lemma z0i (D:Subalgebra.center ℂ Env0) : ∃ p:MvPolynomial (Fin 2) ℂ,z0q D.1-z1B p∈upperIdeal :=
 z7h<|sub_eq_zero.mpr
  (Subalgebra.mem_center_iff.mp (z3O D.2) (ιS (sl3H1+sl3H2)))
def b0Phi (g:SL3):ℂ:=((g.1 0 0:ℝ):ℂ)
lemma z2T:ContMDiff zM zC ∞ b0Phi :=Complex.ofRealCLM.contDiff.contMDiff.comp (zf 0 0)
lemma z4b (g:SL3) (r:Fin 4):b0Phi (g*(zb r).1)=zc r*b0Phi g:=by
 simp[b0Phi,zc,zb,zd,Matrix.mul_diagonal,mul_comm]
def b0Smooth:smoothVec :=⟨z2s (z0H b0Phi z2T) (zy z2T z4b),(z02 _ (zy z2T z4b)).1⟩
lemma z5M:(b0Smooth:H0)≠0:=by
 have q:(b0Smooth:H0)=z03 0:=by
  apply zB;dsimp only[b0Smooth,z2s,zn];congr 1;ext k
  simp[b0Phi,z5u,z0H,z2D,(z2a k).1]
 rw[q];exact z18
lemma z0W {c1 c2:ℂ}(h:c1•b0Smooth=c2•b0Smooth):c1=c2 :=
 sub_eq_zero.mp<|(smul_eq_zero.mp (by
  rw[sub_smul];exact sub_eq_zero.mpr (congrArg Subtype.val h))).resolve_right z5M
def chiPi:Subalgebra.center ℂ Env0 →ₐ[ℂ] ℂ :=
 let val:Subalgebra.center ℂ Env0→ℂ:=fun D =>
   eval ![-1-Complex.I, -1-Complex.I] (z0i D).choose
 have hact:∀ D,z1i D.1 b0Smooth=val D•b0Smooth:=fun D => z0z D _ (z0i D).choose_spec z2T z4b
 { toFun:=val
   map_one':=z0W (by rw[←hact 1];simp)
   map_mul':=fun a b=>z0W (by
     rw[←hact (a*b),Submonoid.coe_mul,map_mul,Module.End.mul_apply,hact b,map_smul,hact a,smul_smul,mul_comm])
   map_zero':=z0W (by rw[←hact 0];simp)
   map_add':=fun a b=>z0W (by
     rw[←hact (a+b),Subalgebra.coe_add,map_add,LinearMap.add_apply,hact a,hact b,add_smul])
   commutes':=fun c=>z0W (by
     rw[←hact (algebraMap ℂ _ c)];simp[Algebra.algebraMap_eq_smul_one]) }
lemma z3B (D:Subalgebra.center ℂ Env0) (p:MvPolynomial (Fin 2) ℂ)
  (hp:z0q D.1-z1B p∈upperIdeal) :
  chiPi D=eval ![-1-Complex.I, -1-Complex.I] p :=
 z0W<|(z0z D _ (z0i D).choose_spec z2T z4b).symm.trans
  (z0z D p hp z2T z4b)
lemma z6A (D:Subalgebra.center ℂ Env0) (x:smoothVec) : z1i D.1 x=chiPi D•x:=by
 let q:Subalgebra.center ℂ Env0:=⟨z1Y D.1,z5B D.2⟩
 have b:chiPi q=starRingEnd ℂ (chiPi D):=by
   have Y:=z6n D.1 b0Smooth b0Smooth;have g:z1i D.1 b0Smooth=chiPi D•b0Smooth :=z0z D _ (z0i D).choose_spec z2T z4b;have f:z1i q.1 b0Smooth=chiPi q•b0Smooth :=z0z q _ (z0i q).choose_spec z2T z4b;change @inner ℂ H0 _ (z1i D.1 b0Smooth:H0) (b0Smooth:H0) = @inner ℂ H0 _ (b0Smooth:H0) (z1i q.1 b0Smooth:H0) at Y;rw[g,f,Submodule.coe_smul,Submodule.coe_smul,inner_smul_left,inner_smul_right] at Y;exact (mul_right_cancel₀ (inner_self_ne_zero.mpr z5M) Y).symm
 apply zB;refine sub_eq_zero.mp<|by_contra fun c => ?_
 set d:H0:=(z1i D.1 x:H0)-chiPi D•(x:H0)
 have e:0 < ‖d‖ := norm_pos_iff.mpr c;obtain⟨φ,hφ,hM,j⟩:=z6R d e
 let y:smoothVec:=⟨z2s (z0H φ hφ) (zy hφ hM),
   (z02 _ (zy hφ hM)).1⟩
 have l:z1i q.1 y=chiPi q•y :=(z3B q _ (z0i q).choose_spec).symm ▸ z0z q _ (z0i q).choose_spec hφ hM
 have J:@inner ℂ H0 _ d (y:H0)=0:=by
   rw[show d=(z1i D.1 x:H0)-chiPi D•(x:H0) from rfl,inner_sub_left]
   rw[z6n D.1 x y,show z1i (z1Y D.1) y=z1i q.1 y from rfl,l,b,
     Submodule.coe_smul,inner_smul_right]
   have k:=inner_smul_left (𝕜 := ℂ) (E:=H0) (x:H0) (y:H0) (chiPi D);exact sub_eq_zero.mpr k.symm
 have a:‖d‖ ^ 2 < ‖d‖ ^ 2:=by
   have Q:‖d‖ ^ 2=‖@inner ℂ H0 _ d (d-(y:H0))‖ := by
     rw[inner_sub_right,J,sub_zero,inner_self_eq_norm_sq_to_K,norm_pow];change ‖d‖ ^ 2=‖((‖d‖ : ℝ):ℂ)‖ ^ 2;rw[norm_real,Real.norm_of_nonneg (norm_nonneg d)]
   calc ‖d‖ ^ 2=‖@inner ℂ H0 _ d (d-(y:H0))‖ := Q
     _≤‖d‖ * ‖d-(y:H0)‖ := norm_inner_le_norm d _
     _ < ‖d‖ * ‖d‖ := mul_lt_mul_of_pos_left j e
     _=‖d‖ ^ 2:=(sq _).symm
 exact lt_irrefl _ a
lemma piUEA_ιG_coe (X:GLA0) (x:smoothVec):(z1i (ιG X) x:H0)=(dPi X x:H0) :=piUEA_ιG_coe_aux X x
theorem z2d:HasCentralCharacter sl3 SL3 pi0 chiPi :=⟨smoothVec,z1i,fun _=>Iff.rfl,piUEA_ιG_coe,z6A⟩
def z0I:sl3 →ₗ[ℝ] sl3 where
 toFun X:=⟨-X.1.transpose,by
  change (-X.1.transpose).trace=0;rw[trace_neg,trace_transpose,X.2,neg_zero]⟩
 map_add' X Y:=zB (by change -(X.1+Y.1)ᵀ = -X.1ᵀ + -Y.1ᵀ;rw[Matrix.transpose_add,neg_add])
 map_smul' r X:=zB (by change -(r•X.1)ᵀ=r • -X.1ᵀ;rw[Matrix.transpose_smul,smul_neg])
lemma z6B (X Y:sl3):z0I ⁅X,Y⁆ = ⁅z0I X,z0I Y⁆ :=
 zB<|by
  change -(X.1*Y.1-Y.1*X.1).transpose = (-X.1.transpose)*(-Y.1.transpose)-(-Y.1.transpose)*(-X.1.transpose);rw[Matrix.transpose_sub,transpose_mul,transpose_mul,neg_mul_neg,neg_mul_neg,neg_sub]
def z1Q:Env0 →ₐ[ℂ] Env0 :=z5W
   { toFun:=fun X => ιS (z0I X)
     map_add':=fun X Y=>by simp[map_add, ιS_add]
     map_smul':=fun r X=>by
       change ιS (z0I (r•X))=(r:ℂ) • ιS (z0I X);rw[map_smul, ιS_smul] }
   (fun X Y=>by change ιS (z0I ⁅X,Y⁆)=_;rw[z6B, ιS_lie];rfl)
lemma thetaU_ιS (X:sl3):z1Q (ιS X) = ιS (z0I X):=liftSl3_ιS _ _ X
lemma z6C (u:Env0):z1Q (z1Q u)=u:=by
 have q:z1Q.comp z1Q=AlgHom.id ℂ Env0:=z3v fun X=>by
  have : ιG X = ιS (z2 X):=congrArg ιG (z2.symm_apply_apply X).symm;rw[this,AlgHom.comp_apply,thetaU_ιS,thetaU_ιS];congr 1
  apply zB;simp[z0I]
 exact congrArg (fun φ : Env0 →ₐ[ℂ] Env0 => φ u) q
lemma z2t {u:Env0}(hu:u∈Subalgebra.center ℂ Env0) : z1Q u∈Subalgebra.center ℂ Env0:=by
 rw[Subalgebra.mem_center_iff] at hu ⊢;intro v;rw[←z6C v,←map_mul,←map_mul,hu]
lemma z6D (X:sl3):theta (ze X)=ze (z0I X):=SL3.ext<|by
 have h:(ze X)⁻¹ = ze (-X):=z53 X;change ((ze X)⁻¹).1.transpose=exp (-X.1.transpose);rw[h];change (exp (-X.1)).transpose=_
 have htr:∀ A:Mat3,(exp A)ᵀ=exp Aᵀ:=fun A=>by
   let L:Mat3 →L[ℝ] Mat3:=(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
   have hp:∀ n:ℕ,(A^n)ᵀ=(Aᵀ)^n:=fun n=>by
     induction n with
     | zero=>simp
     | succ n ih=>rw[pow_succ,transpose_mul,ih,pow_succ']
   change L (exp A)=exp Aᵀ;rw[NormedSpace.exp_eq_tsum ℝ];dsimp only;rw[L.map_tsum (NormedSpace.expSeries_summable' A)]
   exact tsum_congr fun n=>by change ((n.factorial⁻¹ : ℝ)•A^n)ᵀ=_;rw[Matrix.transpose_smul,hp]
 rw[htr,Matrix.transpose_neg]
lemma z1C {V:Type*}[NormedAddCommGroup V] [NormedSpace ℝ V] {f:SL3→V}(hf:ContMDiff zM 𝓘(ℝ,V) ∞ f) : ContMDiff zM 𝓘(ℝ,V) ∞ (fun g=>f (theta g)) :=
 hf.comp z4e
lemma z55 {V:Type*}[NormedAddCommGroup V] [NormedSpace ℝ V] {f:SL3→V}(hf:ContMDiff zM 𝓘(ℝ,V) ∞ f) (X:GLA0) : (mfderiv zM 𝓘(ℝ,V) f 1 (z2.symm (z0I (z2 X))):V) = mfderiv zM 𝓘(ℝ,V) (fun g=>f (theta g)) 1 X:=by
 have q:=za (z1C hf) (z2 X);have y:=za hf (z0I (z2 X));simp only[LieEquiv.symm_apply_apply] at q
 exact y.unique (q.congr_of_eventuallyEq (Eventually.of_forall fun t=>by
  change f (ze (t•z0I (z2 X)))=f (theta (ze (t•(z2 X:sl3))))
  rw[z6D,map_smul]))
def w0SL3:SL3:=⟨!![0,0,1; 0, -1,0; 1,0,0],by simp[det_fin_three]⟩
lemma z7b:w0SL3⁻¹ = w0SL3:=mul_left_cancel (a:=w0SL3)<|by
 rw[mul_inv_cancel];apply SL3.ext;ext i j
 fin_cases i<;>fin_cases j<;>(simp only[w0SL3,zd,z1r,mul_apply,Matrix.one_apply,of_apply,sum_univ_three,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,Fin.reduceEq, ↓reduceIte,isValue];norm_num)
lemma z6E : w0SL3.1*(-(z1J 3).1ᵀ)*w0SL3.1=(z1J 4).1 ∧ w0SL3.1*(-(z1J 4).1ᵀ)*w0SL3.1=(z1J 3).1 ∧ w0SL3.1*(-(z1J 5).1ᵀ)*w0SL3.1=(z1J 6).1 ∧ w0SL3.1*(-(z1J 6).1ᵀ)*w0SL3.1=(z1J 5).1 ∧ w0SL3.1*(-(z1J 7).1ᵀ)*w0SL3.1 = -(z1J 7).1:=by
 have k:∀(M:Mat3) (i j:Fin 3),(w0SL3.1*(-Mᵀ)*w0SL3.1) i j =
     -(![(1:ℝ), -1,1] i * ![(1:ℝ), -1,1] j*M (![2,1,0] j) (![2,1,0] i)):=fun M i j=>by
   fin_cases i<;>fin_cases j<;>(simp only[w0SL3,mul_apply,Matrix.neg_apply,transpose_apply,of_apply,sum_univ_three,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,isValue];ring)
 let q:Fin 3→ℝ := ![1, -1,1];let J:Fin 3→Fin 3 := ![2,1,0]
 have Y:Function.Injective J:=fun x y e=>by fin_cases x<;>fin_cases y<;>first | rfl | cases e
 have g:∀(u w:Fin 3→ℝ),(∀ a, -u (J a)=w a)→Matrix.of (fun i j => -(q i*q j*diagonal u (J j) (J i)))=diagonal w:=fun u w hu=>Matrix.ext fun i j=>by
   dsimp only[of_apply];by_cases h:i=j
   · subst h;rw[diagonal_apply_eq,diagonal_apply_eq,←hu i,show q i*q i=1 by fin_cases i<;>simp only[q,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,mul_one,mul_neg,neg_neg],one_mul]
   · rw[diagonal_apply_ne _ h,diagonal_apply_ne _ (fun e=>h (Y e.symm)),mul_zero,neg_zero]
 have f:∀(a b c d:Fin 3) (ε : ℝ),J d=a→J c=b → -(q c*q d) = ε → Matrix.of (fun i j => -(q i*q j*Matrix.single a b (1:ℝ) (J j) (J i))) = ε • Matrix.single c d 1:=fun a b c d ε h1 h2 h3=>Matrix.ext fun i j=>by
   simp only[of_apply,Matrix.smul_apply,smul_eq_mul];by_cases h:c=i∧d=j
   · rcases h with⟨rfl,rfl⟩;rw[←h1,←h2,Matrix.single_apply_same,Matrix.single_apply_same,mul_one,mul_one,h3]
   · simp only[Matrix.single_apply,h,show ¬(a=J j∧b=J i) from fun ⟨e1,e2⟩=>h ⟨Y (h2.trans e2),Y (h1.trans e1)⟩, ↓reduceIte,mul_zero,neg_zero]
 have Q:∀ M:Mat3,w0SL3.1*(-Mᵀ)*w0SL3.1=Matrix.of (fun i j => -(q i*q j*M (J j) (J i))):=fun M=>Matrix.ext (k M)
 refine⟨(Q _).trans (g _ _ fun a=>by fin_cases a<;>simp only[J,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,neg_zero,neg_neg]),(Q _).trans (g _ _ fun a=>by fin_cases a<;>simp only[J,zero_eta,mk_one,Fin.reduceFinMk,Matrix.cons_val,neg_zero,neg_neg]),(Q _).trans ((f 0 1 1 2 1 rfl rfl (by dsimp only[q];simp only[Matrix.cons_val];norm_num)).trans (one_smul _ _)),(Q _).trans ((f 1 2 0 1 1 rfl rfl (by dsimp only[q];norm_num)).trans (one_smul _ _)),(Q _).trans ((f 0 2 0 2 (-1) rfl rfl (by dsimp only[q];simp only[Matrix.cons_val];norm_num)).trans (neg_one_smul _ _))⟩
lemma z6S (D:Subalgebra.center ℂ Env0) : chiPi ⟨z1Q D.1,z2t D.2⟩=chiPi D:=by
 let Q:Subalgebra.center ℂ Env0:=⟨z1Q D.1,z2t D.2⟩;let y:SL3:=w0SL3;have e:y⁻¹ = y:=z7b;let α : Env0 →ₐ[ℂ] Env0:=(z2c y).comp z1Q
 have hα_anti:∀ u:Env0, α (z0q u)=z0q (α u) :=
   z2p (by rw[z3M,map_one,z3M])
     (fun X=>by
       have s : ιG X = ιS (z2 X):=by simp[ιS]
       change z2c y (z1Q (z0q (ιG X)))=z0q (z2c y (z1Q (ιG X)))
       rw[s,antiU_ιS,map_neg,map_neg,thetaU_ιS,AdUEA_ιS,antiU_ιS])
     (fun {_ _} ha hb=>by rw[z3N,map_add,ha,hb,map_add,z3N])
     (fun _ {_} ha=>by rw[z2H,map_smul,ha,map_smul,z2H])
     (fun {a b} ha hb=>by rw[z2I,map_mul,ha,hb,map_mul,z2I])
 have j:∀(X Y:sl3),y.1*(-X.1ᵀ)*y.1=Y.1 → α (ιS X) = ιS Y:=fun X Y h=>by
   change z2c y (z1Q (ιS X)) = ιS Y;rw[thetaU_ιS,AdUEA_ιS]
   exact congrArg ιS (zB (by simpa only[z2x,z0I,e,LinearMap.coe_mk,AddHom.coe_mk] using h))
 obtain⟨l,o,k,n,g⟩:=z6E
 have hαb : α (bU 3)=bU 4 ∧ α (bU 4)=bU 3 ∧ α (bU 5)=bU 6 ∧ α (bU 6)=bU 5 ∧ α (bU 7) = -bU 7 :=⟨j _ _ l,j _ _ o,j _ _ k,j _ _ n,
     by change α (ιS (z1J 7)) = -ιS (z1J 7);rw[← ιS_neg];exact j (z1J 7) (-z1J 7) g⟩
 obtain⟨p,hp⟩:=z0i D
 have hαJ : α (z0q D.1-z1B p)∈upperIdeal:=by
   obtain⟨v1,v2,v3,hv⟩:=hp;rw[hv,map_add,map_add,map_mul,map_mul,map_mul,hαb.2.2.1,hαb.2.2.2.1,hαb.2.2.2.2]
   exact⟨α v2, α v1, -α v3,by simp only[neg_mul,mul_neg];abel⟩
 have hαD : α (z0q D.1)=z0q Q.1:=by
   rw[hα_anti];change z0q (z2c y Q.1)=z0q Q.1;rw[z5l y Q.2]
 let q:MvPolynomial (Fin 2) ℂ:=MvPolynomial.rename (Equiv.swap (0:Fin 2) 1) p
 have hαp:∀ P:MvPolynomial (Fin 2) ℂ,
     α (z1B P)=z1B (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1) P):=fun P=>by
   induction P using MvPolynomial.induction_on' with
   | add a b ha hb=>simp only[map_add,ha,hb]
   | monomial d c =>
     simp only[MvPolynomial.rename_monomial,z25,map_smul,map_mul,map_pow,hαb.1,hαb.2.1]
     congr 1
     have m:(d.mapDomain (Equiv.swap (0:Fin 2) 1)) 0=d 1:=by
       have h:=Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0:Fin 2) 1)) d 1;simpa only[Equiv.swap_apply_right] using h
     have f:(d.mapDomain (Equiv.swap (0:Fin 2) 1)) 1=d 0:=by
       have h:=Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0:Fin 2) 1)) d 0;simpa only[Equiv.swap_apply_left] using h
     rw[m,f,((z6p.symm.pow_left (d 0)).pow_right (d 1)).eq]
 rw[map_sub,hαD,hαp p] at hαJ;rw[z3B Q q hαJ,z3B D p hp]
 have r:(![-1-Complex.I, -1-Complex.I]:Fin 2→ℂ) ∘ Equiv.swap 0 1 = ![-1-Complex.I, -1-Complex.I]:=by ext idx;fin_cases idx<;>rfl
 simp only[q,eval_rename,r]
lemma z4y {V:Type*}[NormedAddCommGroup V] [InnerProductSpace ℂ V]
   (ρ : SL3 →* (V ≃ₗᵢ[ℂ] V))
   (hρ : HasCentralCharacter sl3 SL3 ρ chiPi) :
   HasCentralCharacter sl3 SL3 (ρ.comp theta) chiPi:=by
 let _ : NormedSpace ℝ V:=NormedSpace.restrictScalars ℝ ℂ V;obtain⟨S,A,hS,j,J⟩:=hρ;have q:∀(g:SL3) (y:V),(ρ.comp theta) g y = ρ (theta g) y:=fun _ _=>rfl
 refine⟨S,A.comp z1Q,fun x=>(hS x).trans ⟨fun h=>(z1C h).congr fun g=>q g x,
      fun h=>(z1C h).congr fun g=>by rw[q (theta g) x,z3F]⟩,
   fun X x => ?_,fun D x => ?_⟩
 · have Q:z1Q (UniversalEnvelopingAlgebra.ι ℂ ((1:ℂ) ⊗ₜ[ℝ] X)) = UniversalEnvelopingAlgebra.ι ℂ ((1:ℂ) ⊗ₜ[ℝ] z2.symm (z0I (z2 X))):=by
     have Y : ιG X = ιS (z2 X):=by simp[ιS]
     change z1Q (ιG X)=_;rw[Y,thetaU_ιS];rfl
   have a:(mfderiv zM 𝓘(ℝ,V) (fun g => ρ g x.1) 1 (z2.symm (z0I (z2 X))):V) = mfderiv zM 𝓘(ℝ,V) (fun g=>(ρ.comp theta) g x.1) 1 X :=(z55 ((hS x.1).mp x.2) X).trans
       (congrArg (fun fn=>(mfderiv zM 𝓘(ℝ,V) fn 1 X:V)) (funext fun g=>(q g x.1).symm))
   exact (congrArg (fun u=>(A u x:V)) Q).trans ((j _ x).trans a)
 · exact (J ⟨z1Q D.1,z2t D.2⟩ x).trans
     (congrArg (fun c:ℂ=>c•x) (z6S D))
theorem z3C:HasCentralCharacter sl3 SL3 eta0 chiPi :=z4y pi0 z2d
end CentralChar
section UniverseLift
universe ue uu uv uw
structure SL3E:Type ue where
 down:sl3
lemma SL3E.ext {a b:SL3E.{ue}}(h:a.down=b.down):a=b:=by
 cases a;cases b;cases h;rfl
instance:NormedAddCommGroup SL3E :=letI:AddCommGroup SL3E:={
 zero:=⟨0⟩
 add a b:=⟨a.down+b.down⟩
 neg a:=⟨-a.down⟩
 sub a b:=⟨a.down-b.down⟩
 nsmul n a:=⟨n•a.down⟩
 zsmul n a:=⟨n•a.down⟩
 add_assoc _ _ _:=SL3E.ext (add_assoc _ _ _)
 zero_add _:=SL3E.ext (zero_add _)
 add_zero _:=SL3E.ext (add_zero _)
 add_comm _ _:=SL3E.ext (add_comm _ _)
 neg_add_cancel _:=SL3E.ext (neg_add_cancel _)
 sub_eq_add_neg _ _:=SL3E.ext (sub_eq_add_neg _ _)
 nsmul_zero _:=SL3E.ext (zero_nsmul _)
 nsmul_succ n a:=SL3E.ext (succ_nsmul a.down n)
 zsmul_zero' _:=SL3E.ext (zero_zsmul _)
 zsmul_succ' n a:=SL3E.ext (SubNegMonoid.zsmul_succ' n a.down)
 zsmul_neg' n a:=SL3E.ext (SubNegMonoid.zsmul_neg' n a.down) }
 NormedAddCommGroup.induced SL3E sl3
   ({ toFun:=SL3E.down,map_zero':=rfl,map_add':=fun _ _=>rfl }:SL3E →+ sl3)
   (fun _ _=>SL3E.ext)
instance:NormedSpace ℝ SL3E where
 smul r a:=⟨r•a.down⟩
 one_smul _:=congrArg SL3E.mk (one_smul _ _)
 mul_smul _ _ _:=congrArg SL3E.mk (mul_smul _ _ _)
 smul_zero _:=congrArg SL3E.mk (smul_zero _)
 smul_add r a b:=SL3E.ext (smul_add r a.down b.down)
 add_smul r s a:=SL3E.ext (add_smul r s a.down)
 zero_smul a:=SL3E.ext (zero_smul ℝ a.down)
 norm_smul_le r a:=by change ‖r•a.down‖ ≤ ‖r‖ * ‖a.down‖;exact (norm_smul r a.down).le
def z7j:SL3E.{ue} ≃ₗᵢ[ℝ] sl3 where
 toFun:=SL3E.down
 invFun:=SL3E.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 norm_map' a:=by change ‖a.down‖=‖a.down‖;rfl
def eCLE:SL3E.{ue} ≃L[ℝ] sl3:=z7j.toContinuousLinearEquiv
instance:CompleteSpace SL3E.{ue} :=
 completeSpace_iff_isComplete_univ.mpr<|by
  simpa only[Set.range_eq_univ.mpr z7j.symm.surjective] using z7j.symm.isometry.isUniformInducing.isComplete_range
instance:FiniteDimensional ℝ SL3E.{ue} :=Module.Finite.equiv z7j.symm.toLinearEquiv
structure SL3G:Type uu where
 down:SL3
instance:Group SL3G where
 one:=⟨1⟩
 mul a b:=⟨a.down*b.down⟩
 inv a:=⟨a.down⁻¹⟩
 mul_assoc _ _ _:=congrArg SL3G.mk (mul_assoc _ _ _)
 one_mul _:=congrArg SL3G.mk (one_mul _)
 mul_one _:=congrArg SL3G.mk (mul_one _)
 inv_mul_cancel _:=congrArg SL3G.mk (inv_mul_cancel _)
def z7m:SL3G.{uu} ≃* SL3 where
 toFun:=SL3G.down
 invFun:=SL3G.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
instance:TopologicalSpace SL3G :=TopologicalSpace.induced SL3G.down inferInstance
def z2Y:SL3G.{uu} ≃ₜ SL3 where
 toFun:=SL3G.down
 invFun:=SL3G.mk
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=continuous_induced_dom
 continuous_invFun:=continuous_induced_rng.mpr continuous_id
instance:T2Space SL3G.{uu}:=z2Y.symm.t2Space
instance:SecondCountableTopology SL3G.{uu}:=z2Y.secondCountableTopology
instance:ConnectedSpace SL3G.{uu} :=Function.Surjective.connectedSpace z2Y.symm.surjective z2Y.symm.continuous
def z1n (g:SL3):OpenPartialHomeomorph SL3G.{uu} SL3E.{ue} :=z2Y.toOpenPartialHomeomorph.trans
  ((chartAt sl3 g).trans eCLE.symm.toHomeomorph.toOpenPartialHomeomorph)
instance:ChartedSpace SL3E.{ue} SL3G.{uu} where
 atlas:=Set.range z1n
 chartAt g:=z1n g.down
 mem_chart_source g:=⟨trivial,mem_chart_source sl3 g.down,trivial⟩
 chart_mem_atlas g:=⟨g.down,rfl⟩
instance:IsManifold 𝓘(ℝ,SL3E.{ue}) ∞ SL3G.{uu} where
 compatible:=by
  rintro _ _ ⟨g1,rfl⟩ ⟨g2,rfl⟩
  have hdir:∀ a b:SL3,ContDiffOn ℝ ∞ (⇑((z1n a).symm.trans (z1n b)))
     ((z1n a).symm.trans (z1n b)).source:=fun a b=>by
   have hc:=(mem_groupoid_of_pregroupoid.mp (StructureGroupoid.compatible (G:=contDiffGroupoid ∞ zM) (chart_mem_atlas sl3 a) (chart_mem_atlas sl3 b))).1;change ContDiffOn ℝ ∞ _ _ at hc
   have h1:ContDiffOn ℝ ∞ (eCLE.symm∘(⇑((chartAt sl3 a).symm.trans (chartAt sl3 b))∘eCLE))
     (eCLE ⁻¹' ((chartAt sl3 a).symm.trans (chartAt sl3 b)).source) :=
    eCLE.symm.contDiff.comp_contDiffOn (hc.comp eCLE.contDiff.contDiffOn fun _ h=>⟨h,by simp⟩)
   refine (h1.congr fun _ _=>rfl).mono fun x hx => ?_
   rcases hx with⟨hx1,hx2⟩;have ha:eCLE x∈(chartAt sl3 a).target:=hx1.1.2;have hb:(chartAt sl3 a).symm (eCLE x)∈(chartAt sl3 b).source:=hx2.2.1;exact⟨ha,hb⟩
  have hpg:∀ f s,(contDiffPregroupoid ∞ 𝓘(ℝ,SL3E.{ue})).property f s↔ContDiffOn ℝ ∞ f s :=
   fun f s=>by simp[contDiffPregroupoid]
  have hsy:((z1n g1).symm.trans (z1n g2)).symm = (z1n g2).symm.trans (z1n g1) :=
   (OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm _ _).trans (by rw[OpenPartialHomeomorph.symm_symm])
  exact mem_groupoid_of_pregroupoid.mpr ⟨(hpg _ _).mpr (hdir g1 g2),by
   rw[hsy];exact (hpg _ _).mpr (hdir g2 g1)⟩
lemma z09:ContMDiff 𝓘(ℝ,SL3E.{ue}) zM ∞ (SL3G.down:SL3G.{uu}→SL3) :=
 fun g=>contMDiffAt_iff.mpr ⟨z2Y.{uu}.continuous.continuousAt,by
  have hm:eCLE.{ue} (extChartAt 𝓘(ℝ,SL3E.{ue}) g g)∈(chartAt sl3 g.down).target:=by
   change eCLE.{ue} (eCLE.{ue}.symm ((chartAt sl3 g.down) g.down))∈_;rw[eCLE.{ue}.apply_symm_apply];exact (chartAt sl3 g.down).map_source (mem_chart_source sl3 g.down)
  exact eCLE.{ue}.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
   (nhdsWithin_le_nhds (Filter.mem_of_superset (eCLE.{ue}.continuous.continuousAt.preimage_mem_nhds ((chartAt sl3 g.down).open_target.mem_nhds hm)) fun x hx => (chartAt sl3 g.down).right_inv hx))
   ((chartAt sl3 g.down).right_inv hm)⟩
lemma z3D:ContMDiff zM 𝓘(ℝ,SL3E.{ue}) ∞ (SL3G.mk:SL3→SL3G.{uu}) :=
 fun g=>contMDiffAt_iff.mpr ⟨z2Y.symm.continuous.continuousAt,by
  have hm:extChartAt zM g g∈(chartAt sl3 g).target :=(chartAt sl3 g).map_source (mem_chart_source sl3 g)
  exact eCLE.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
   (nhdsWithin_le_nhds (Filter.mem_of_superset ((chartAt sl3 g).open_target.mem_nhds hm) fun x hx => congrArg eCLE.symm ((chartAt sl3 g).right_inv hx)))
   (congrArg eCLE.symm ((chartAt sl3 g).right_inv hm))⟩
instance:LieGroup 𝓘(ℝ,SL3E.{ue}) ∞ SL3G.{uu} where
 contMDiff_mul:=z3D.comp
  ((z09.comp contMDiff_fst).mul (z09.comp contMDiff_snd))
 contMDiff_inv:=z3D.comp z09.inv
local instance:LieGroup 𝓘(ℝ,SL3E.{ue}) (minSmoothness ℝ 3) SL3G.{uu} :=LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.mpr (le_top:(3:ℕ∞) ≤ ⊤)))
lemma z21 (g:SL3G.{uu}) : mfderiv 𝓘(ℝ,SL3E.{ue}) zM SL3G.down g=eCLE.toContinuousLinearMap:=by
 have y:=(z09.{ue,uu} g).mdifferentiableAt i0
 have J:(mfderiv 𝓘(ℝ,SL3E.{ue}) zM SL3G.down g:SL3E.{ue} →L[ℝ] sl3) = fderivWithin ℝ (fun x:SL3E.{ue} => (chartAt sl3 g.down) ((chartAt sl3 g.down).symm (eCLE.{ue} x)))
    Set.univ (eCLE.{ue}.symm ((chartAt sl3 g.down) g.down)):=by
  have Q:(mfderiv 𝓘(ℝ,SL3E.{ue}) zM SL3G.down g:SL3E.{ue} →L[ℝ] sl3) = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ,SL3E.{ue}) zM g SL3G.down)
     (Set.range (𝓘(ℝ,SL3E.{ue}))) (extChartAt 𝓘(ℝ,SL3E.{ue}) g g) :=
   @if_pos _ (Classical.propDecidable _) y (SL3E.{ue} →L[ℝ] sl3) _ 0
  rw[Q,modelWithCornersSelf_coe,Set.range_id];rfl
 have j:(fun x:SL3E.{ue} => (chartAt sl3 g.down) ((chartAt sl3 g.down).symm (eCLE.{ue} x))) =ᶠ[𝓝 (eCLE.{ue}.symm (chartAt sl3 g.down g.down))]
   eCLE.{ue}:=by
  have q:eCLE.{ue} (eCLE.{ue}.symm ((chartAt sl3 g.down) g.down))∈(chartAt sl3 g.down).target:=by
   rw[eCLE.{ue}.apply_symm_apply];exact (chartAt sl3 g.down).map_source (mem_chart_source sl3 g.down)
  filter_upwards [eCLE.{ue}.continuous.continuousAt.preimage_mem_nhds ((chartAt sl3 g.down).open_target.mem_nhds q)] with x hx;exact (chartAt sl3 g.down).right_inv hx
 have Y:fderivWithin ℝ (fun x:SL3E.{ue} => (chartAt sl3 g.down) ((chartAt sl3 g.down).symm (eCLE x)))
   Set.univ (eCLE.symm ((chartAt sl3 g.down) g.down))=eCLE.toContinuousLinearMap:=by
  rw[fderivWithin_univ];exact j.fderiv_eq.trans eCLE.toContinuousLinearMap.hasFDerivAt.fderiv
 ext v;exact DFunLike.congr_fun (J.trans Y) v
def z1K:GroupLieAlgebra 𝓘(ℝ,SL3E.{ue}) SL3G.{uu} ≃ₗ⁅ℝ⁆ GLA0 :=haveI:LieGroup 𝓘(ℝ,SL3E.{ue}) (minSmoothness ℝ 3) SL3G.{uu} :=LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.mpr (le_top:(3:ℕ∞) ≤ ⊤)))
 haveI:LieGroup zM (minSmoothness ℝ 3) SL3 :=LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.mpr (le_top:(3:ℕ∞) ≤ ⊤)))
 { toLinearMap:=eCLE.{ue}.toLinearEquiv.toLinearMap
   invFun:=eCLE.{ue}.symm
   left_inv:=eCLE.{ue}.left_inv
   right_inv:=eCLE.{ue}.right_inv
   map_lie':=fun {v w} => by
     have hpb:∀ u:GroupLieAlgebra 𝓘(ℝ,SL3E.{ue}) SL3G.{uu},VectorField.mpullback 𝓘(ℝ,SL3E.{ue}) zM SL3G.down
           (mulInvariantVectorField (eCLE u:GLA0))=mulInvariantVectorField u:=fun u=>by
       ext g
       have hinv:eCLE.{ue}.toContinuousLinearMap.inverse=eCLE.{ue}.symm.toContinuousLinearMap:=by
         classical
         have hex:∃ e:SL3E.{ue} ≃L[ℝ] sl3,(e:SL3E.{ue} →L[ℝ] sl3)=eCLE.toContinuousLinearMap:=⟨eCLE,rfl⟩;have heq:Classical.choose hex=eCLE:=ContinuousLinearEquiv.coe_injective (Classical.choose_spec hex);change (if h:∃ e:SL3E.{ue} ≃L[ℝ] sl3,(e:SL3E.{ue} →L[ℝ] sl3)=eCLE.toContinuousLinearMap then ((Classical.choose h).symm:sl3 →L[ℝ] SL3E.{ue}) else 0)=_;rw[dif_pos hex,heq]
       simp only[VectorField.mpullback,mulInvariantVectorField,z21];change (eCLE.toContinuousLinearMap).inverse _=_;rw[hinv];have heq:(SL3G.down:SL3G.{uu}→SL3)∘(fun h:SL3G.{uu} => g*h) = (fun h:SL3=>g.down*h) ∘ SL3G.down:=rfl
       have hmL1:ContMDiff 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3E.{ue}) ∞ (fun h:SL3G.{uu} => g*h) :=contMDiff_const.mul contMDiff_id
       have hmL2:ContMDiff zM zM ∞ (fun h:SL3=>g.down*h) :=contMDiff_const.mul contMDiff_id
       have h1:=mfderiv_comp (I := 𝓘(ℝ,SL3E.{ue})) (I' := 𝓘(ℝ,SL3E.{ue})) (I'':=zM)
         (1:SL3G.{uu}) ((z09 (g*1)).mdifferentiableAt i0)
         ((hmL1 1).mdifferentiableAt i0)
       have h2:=mfderiv_comp (I := 𝓘(ℝ,SL3E.{ue})) (I':=zM) (I'':=zM)
         (1:SL3G.{uu}) ((hmL2 1).mdifferentiableAt i0)
         ((z09 1).mdifferentiableAt i0)
       rw[heq,h2,z21,z21] at h1;have h3:eCLE.symm (eCLE (mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3E.{ue}) (fun h=>g*h) 1 u))=eCLE.symm (mfderiv zM zM (fun h=>g.down*h) 1 (eCLE u)):=congrArg (fun L=>eCLE.symm (L u)) h1.symm
       exact ((eCLE.symm_apply_apply _).symm.trans h3).symm
     have hV:=((contMDiff_mulInvariantVectorField (I:=zM) (G:=SL3) (eCLE.{ue} v)).contMDiffAt (x:=(1:SL3))).mdifferentiableAt
       (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
     have hW:=((contMDiff_mulInvariantVectorField (I:=zM) (G:=SL3) (eCLE.{ue} w)).contMDiffAt (x:=(1:SL3))).mdifferentiableAt
       (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
     have hbr:=VectorField.mpullback_mlieBracket (I := 𝓘(ℝ,SL3E.{ue})) (I':=zM)
       (f:=(SL3G.down:SL3G.{uu}→SL3)) (x₀ := (1:SL3G.{uu})) hV hW
       (z09 1) (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.mpr le_top))
     rw[hpb v,hpb w] at hbr
     change eCLE (VectorField.mlieBracket 𝓘(ℝ,SL3E.{ue}) (mulInvariantVectorField v) (mulInvariantVectorField w) 1) = VectorField.mlieBracket zM (mulInvariantVectorField (eCLE v))
         (mulInvariantVectorField (eCLE w)) 1
     rw[←hbr]
     have hinv:eCLE.{ue}.toContinuousLinearMap.inverse=eCLE.{ue}.symm.toContinuousLinearMap:=by
         classical
         have hex:∃ e:SL3E.{ue} ≃L[ℝ] sl3,(e:SL3E.{ue} →L[ℝ] sl3)=eCLE.toContinuousLinearMap:=⟨eCLE,rfl⟩;have heq:Classical.choose hex=eCLE:=ContinuousLinearEquiv.coe_injective (Classical.choose_spec hex);change (if h:∃ e:SL3E.{ue} ≃L[ℝ] sl3,(e:SL3E.{ue} →L[ℝ] sl3)=eCLE.toContinuousLinearMap then ((Classical.choose h).symm:sl3 →L[ℝ] SL3E.{ue}) else 0)=_;rw[dif_pos hex,heq]
     simp only[VectorField.mpullback,z21];change eCLE.toContinuousLinearMap (eCLE.toContinuousLinearMap.inverse _)=_
     rw[hinv];exact eCLE.apply_symm_apply _ }
lemma z4c :
   LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ,SL3E.{ue}) SL3G.{uu}) = ⊥ := by
 let e:=z1K.{ue,uu};let R:=LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ,SL3E.{ue}) SL3G.{uu});have _ : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ,SL3E.{ue}) SL3G.{uu}):=Module.Finite.equiv (z2.symm.trans e.symm).toLinearEquiv;have _ : LieAlgebra.IsSolvable R:=LieAlgebra.radicalIsSolvable ℝ _;let I:LieIdeal ℝ GLA0:=LieIdeal.map e.toLieHom R
 have q:Function.Surjective (fun x:R=>(⟨e x.1,LieIdeal.mem_map x.2⟩:I)):=by
   rintro⟨y,hy⟩
   have hx:e.symm y∈R:=by
     have hm:y∈e '' (R:Set _):=by
       have Q:LieSubmodule.lieSpan ℝ GLA0 (e '' (R:Set _)) ≤
           { carrier:=e '' (R:Set _)
             add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact⟨a+b,R.add_mem ha hb,map_add e a b⟩
             zero_mem':=⟨0,R.zero_mem,map_zero e⟩
             smul_mem':=by rintro r _ ⟨a,ha,rfl⟩;exact⟨r•a,R.smul_mem r ha,map_smul e r a⟩
             lie_mem:=by rintro z _ ⟨a,ha,rfl⟩;exact⟨⁅e.symm z,a⁆,R.lie_mem ha,by rw[e.map_lie,e.apply_symm_apply]⟩ } :=
         LieSubmodule.lieSpan_le.mpr fun _ h=>h
       exact Q hy
     rcases hm with⟨x,hx,rfl⟩;simpa using hx
   exact⟨⟨e.symm y,hx⟩,zB (e.apply_symm_apply y)⟩
 let φ : R →ₗ⁅ℝ⁆ I :=
   { toFun:=fun x=>⟨e x.1,LieIdeal.mem_map x.2⟩
     map_add':=fun a b=>zB (map_add e a.1 b.1)
     map_smul':=fun r a=>zB (map_smul e r a.1)
     map_lie':=fun {a b} => zB (e.map_lie (x:=a.1) (y:=b.1)) }
 have j:LieAlgebra.IsSolvable I:=Function.Surjective.lieAlgebra_isSolvable (f := φ) q;have J:I≤LieAlgebra.radical ℝ GLA0:=sSup_le_iff.mp le_rfl I j;rw[z2z,le_bot_iff] at J;rw[eq_bot_iff];intro x hx;have hm:e x∈I:=LieIdeal.mem_map hx
 rw[J] at hm;exact e.injective (by simpa using hm)
lemma z56:Finite (Subgroup.center SL3G.{uu}):=by
 have:Finite (Subgroup.center SL3):=z5a
 refine Finite.of_injective
  (fun x:Subgroup.center SL3G.{uu} => (⟨x.1.down,Subgroup.mem_center_iff.mpr fun g => congrArg SL3G.down (Subgroup.mem_center_iff.mp x.2 ⟨g⟩)⟩:Subgroup.center SL3))
  fun a b h=>zB (congrArg SL3G.mk (congrArg Subtype.val h))
structure SL3H:Type uv where
 down:H0
lemma SL3H.ext {a b:SL3H.{uv}}(h:a.down=b.down):a=b:=by
 cases a;cases b;cases h;rfl
instance:NormedAddCommGroup SL3H :=letI:AddCommGroup SL3H:={
 zero:=⟨0⟩
 add a b:=⟨a.down+b.down⟩
 neg a:=⟨-a.down⟩
 sub a b:=⟨a.down-b.down⟩
 nsmul n a:=⟨n•a.down⟩
 zsmul n a:=⟨n•a.down⟩
 add_assoc _ _ _:=SL3H.ext (add_assoc _ _ _)
 zero_add _:=SL3H.ext (zero_add _)
 add_zero _:=SL3H.ext (add_zero _)
 add_comm _ _:=SL3H.ext (add_comm _ _)
 neg_add_cancel _:=SL3H.ext (neg_add_cancel _)
 sub_eq_add_neg _ _:=SL3H.ext (sub_eq_add_neg _ _)
 nsmul_zero _:=SL3H.ext (zero_nsmul _)
 nsmul_succ n a:=SL3H.ext (succ_nsmul a.down n)
 zsmul_zero' _:=SL3H.ext (zero_zsmul _)
 zsmul_succ' n a:=SL3H.ext (SubNegMonoid.zsmul_succ' n a.down)
 zsmul_neg' n a:=SL3H.ext (SubNegMonoid.zsmul_neg' n a.down) }
 NormedAddCommGroup.induced SL3H H0
   ({ toFun:=SL3H.down,map_zero':=rfl,map_add':=fun _ _=>rfl }:SL3H →+ H0)
   (fun _ _=>SL3H.ext)
instance:InnerProductSpace ℂ SL3H where
 smul c a:=⟨c•a.down⟩
 one_smul _:=congrArg SL3H.mk (one_smul _ _)
 mul_smul _ _ _:=congrArg SL3H.mk (mul_smul _ _ _)
 smul_zero _:=congrArg SL3H.mk (smul_zero _)
 smul_add r a b:=SL3H.ext (smul_add r a.down b.down)
 add_smul r s a:=SL3H.ext (add_smul r s a.down)
 zero_smul a:=SL3H.ext (zero_smul ℂ a.down)
 norm_smul_le c a:=by change ‖c•a.down‖ ≤ ‖c‖ * ‖a.down‖;exact (norm_smul c a.down).le
 inner a b:=@inner ℂ H0 _ a.down b.down
 norm_sq_eq_re_inner a:=by change ‖a.down‖ ^ 2=_;exact norm_sq_eq_re_inner a.down
 conj_inner_symm a b:=inner_conj_symm a.down b.down
 add_left a b c:=inner_add_left a.down b.down c.down
 smul_left a b c:=inner_smul_left a.down b.down c
def z4z:SL3H.{uv} ≃ₗᵢ[ℂ] H0 where
 toFun:=SL3H.down
 invFun:=SL3H.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 norm_map' a:=by change ‖a.down‖=‖a.down‖;rfl
instance:CompleteSpace SL3H.{uv} :=
 completeSpace_iff_isComplete_univ.mpr<|by
  simpa only[Set.range_eq_univ.mpr z4z.symm.surjective] using z4z.symm.isometry.isUniformInducing.isComplete_range
instance:Nontrivial SL3H.{uv} :=⟨⟨0⟩,⟨z03 0⟩,fun h=>z18 (congrArg SL3H.down h).symm⟩
def z2u (ρ : SL3 →* (H0 ≃ₗᵢ[ℂ] H0)) :
  SL3G.{uu} →* (SL3H.{uv} ≃ₗᵢ[ℂ] SL3H.{uv}) where
 toFun g:=z4z.trans ((ρ g.down).trans z4z.symm)
 map_one':=LinearIsometryEquiv.ext fun x=>SL3H.ext (by change ρ 1 x.down=x.down;rw[map_one];rfl)
 map_mul' a b:=LinearIsometryEquiv.ext fun x=>SL3H.ext (by change ρ (a.down*b.down) x.down = ρ a.down (ρ b.down x.down);rw[map_mul];rfl)
lemma z4T {ρ : SL3 →* (H0 ≃ₗᵢ[ℂ] H0)}
   (hρ : IsIrreducibleUnitary ρ) :
   IsIrreducibleUnitary (z2u.{uu,uv} ρ):=by
 refine⟨fun x=>z4z.symm.continuous.comp ((hρ.1 x.down).comp z2Y.continuous),fun W hWc hWi => ?_⟩
 let W0:Submodule ℂ H0:=W.map z4z.toLinearEquiv.toLinearMap
 have q:IsClosed (W0:Set H0):=by
   rw[show (W0:Set H0)=z4z.symm ⁻¹' (W:Set SL3H.{uv}) by
     ext y;exact⟨by rintro⟨x,hx,rfl⟩;exact hx,fun h=>⟨⟨y⟩,h,rfl⟩⟩]
   exact hWc.preimage z4z.symm.continuous
 rcases hρ.2 W0 q (by rintro g _ ⟨x,hx,rfl⟩;exact⟨z2u.{uu,uv} ρ (⟨g⟩:SL3G.{uu}) x,hWi (⟨g⟩:SL3G.{uu}) x hx,rfl⟩) with h | h
 · left;rw[eq_bot_iff];intro x hx
   have j:z4z x∈W0:=⟨x,hx,rfl⟩;rw[h] at j;exact z4z.injective j
 · right;rw[eq_top_iff];intro x _
   obtain⟨y,hy,hyx⟩:z4z x∈W0:=h.symm▸trivial
   rwa [←z4z.injective hyx]
def KL:Subgroup SL3G.{uu}:=SO3.comap z7m.toMonoidHom
lemma z4O:IsMaximalCompact KL.{uu}:=by
 refine⟨?_,fun J hKJ hJc => ?_⟩
 · have hset:(KL.{uu}:Set SL3G.{uu})=z2Y.symm '' (SO3:Set SL3):=by
     ext g;exact⟨fun h=>⟨g.down,h,rfl⟩,fun ⟨_,hk,he⟩=>he▸hk⟩
   rw[hset];exact z2O.1.image z2Y.symm.continuous
 · have hset:((J.map z7m.toMonoidHom:Subgroup SL3):Set SL3)=z2Y '' (J:Set SL3G.{uu}):=by
     ext g;exact⟨fun ⟨x,hx,he⟩=>⟨x,hx,he⟩,fun ⟨x,hx,he⟩=>⟨x,hx,he⟩⟩
   have q:=z2O.2 (J.map z7m.toMonoidHom)
     (fun k hk=>⟨⟨k⟩,hKJ hk,rfl⟩) (hset▸hJc.image z2Y.continuous)
   ext g;refine⟨fun hg => ?_,fun hg=>hKJ hg⟩
   change g.down∈SO3;rw[←q];exact⟨g,hg,rfl⟩
def z6i {M N:Type*}[LieRing M] [LieAlgebra ℝ M]
   [LieRing N] [LieAlgebra ℝ N] (φ : M →ₗ⁅ℝ⁆ N):(ℂ ⊗[ℝ] M) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] N) :=
 let f:(ℂ ⊗[ℝ] M) →ₗ[ℂ] (ℂ ⊗[ℝ] N):=LinearMap.baseChange ℂ φ.toLinearMap;let bm:(ℂ ⊗[ℝ] M)→(ℂ ⊗[ℝ] M)→(ℂ ⊗[ℝ] M):=Bracket.bracket;let bn:(ℂ ⊗[ℝ] N)→(ℂ ⊗[ℝ] N)→(ℂ ⊗[ℝ] N):=Bracket.bracket
 { toLinearMap:=f
   map_lie':=fun {u v} => by
     have hzm:∀ q,bm 0 q=0:=fun q=>add_left_cancel (a:=bm 0 q) (by
       have h0:bm (0+0) q=bm 0 q+bm 0 q:=add_lie (0:ℂ ⊗[ℝ] M) 0 q
       rw[zero_add] at h0;exact h0.symm.trans (add_zero _).symm)
     have hzn:∀ q,bn 0 q=0:=fun q=>add_left_cancel (a:=bn 0 q) (by
       have h0:bn (0+0) q=bn 0 q+bn 0 q:=add_lie (0:ℂ ⊗[ℝ] N) 0 q
       rw[zero_add] at h0;exact h0.symm.trans (add_zero _).symm)
     have hsm:∀ p q,bm p q = -bm q p:=fun p q=>neg_eq_iff_eq_neg.mp (lie_skew q p)
     have hsn:∀ p q,bn p q = -bn q p:=fun p q=>neg_eq_iff_eq_neg.mp (lie_skew q p)
     have hm:∀ p q,f (bm p q)=bn (f p) (f q):=fun p q => TensorProduct.induction_on p
         (by rw[hzm,map_zero,hzn])
         (fun z X=>TensorProduct.induction_on q
           (by rw[hsm,hzm,neg_zero,map_zero,hsn,hzn,neg_zero])
           (fun w Y=>by
             have h1:bm (z ⊗ₜ[ℝ] X) (w ⊗ₜ[ℝ] Y)=(z*w) ⊗ₜ[ℝ] ⁅X,Y⁆ := by simp[bm]
             have h2:bn (z ⊗ₜ[ℝ] φ X) (w ⊗ₜ[ℝ] φ Y)=(z*w) ⊗ₜ[ℝ] ⁅φ X, φ Y⁆ := by simp[bn]
             rw[h1];simp only[f,LinearMap.baseChange_tmul,LieHom.coe_toLinearMap, φ.map_lie,h2])
           (fun a b ha hb=>by
             rw[hsm _ (a+b),show bm (a+b) _=bm a _+bm b _ from add_lie a b _,
               neg_add,←hsm,←hsm,map_add,ha,hb,map_add,
               hsn _ (f a+f b),show bn (f a+f b) _=bn (f a) _+bn (f b) _ from add_lie _ _ _,
               neg_add,←hsn,←hsn]))
         (fun a b ha hb=>by
           rw[show bm (a+b) q=bm a q+bm b q from add_lie a b q,map_add,ha,hb,map_add,
             show bn (f a+f b) _=bn (f a) _+bn (f b) _ from add_lie _ _ _])
     exact hm u v }
def z4A {M N:Type*}[LieRing M] [LieAlgebra ℝ M] [LieRing N] [LieAlgebra ℝ N] (φ : M →ₗ⁅ℝ⁆ N) : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] M) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] N) :=
 letI:LieRing (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] N)):=LieRing.ofAssociativeRing
 letI:LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] N)):=LieAlgebra.ofAssociativeAlgebra
 UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (z6i φ))
lemma z4B {M N:Type*}[LieRing M] [LieAlgebra ℝ M]
  [LieRing N] [LieAlgebra ℝ N] (φ : M →ₗ⁅ℝ⁆ N) (z:ℂ) (X:M) :
  z4A φ (UniversalEnvelopingAlgebra.ι ℂ (z ⊗ₜ[ℝ] X)) = UniversalEnvelopingAlgebra.ι ℂ (z ⊗ₜ[ℝ] φ X) :=
 letI:LieRing (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] N)):=LieRing.ofAssociativeRing
 letI:LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] N)):=LieAlgebra.ofAssociativeAlgebra
 by simp only[z4A,lift_ι_apply,LieHom.comp_apply];exact congrArg (UniversalEnvelopingAlgebra.ι ℂ) (φ.toLinearMap.baseChange_tmul z X)
lemma z4C {M N:Type*}[LieRing M] [LieAlgebra ℝ M]
   [LieRing N] [LieAlgebra ℝ N] (φ : M →ₗ⁅ℝ⁆ N) (ψ : N →ₗ⁅ℝ⁆ M)
   (h:∀ X, ψ (φ X)=X):(z4A ψ).comp (z4A φ)=AlgHom.id ℂ _:=by
 let _ : LieRing (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] M)):=LieRing.ofAssociativeRing;let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] M)):=LieAlgebra.ofAssociativeAlgebra;apply UniversalEnvelopingAlgebra.hom_ext
 ext u
 refine TensorProduct.induction_on u (by simp)
   (fun z X=>by
     change z4A ψ (z4A φ (UniversalEnvelopingAlgebra.ι ℂ (z ⊗ₜ[ℝ] X))) = UniversalEnvelopingAlgebra.ι ℂ (z ⊗ₜ[ℝ] X)
     rw[z4B,z4B,h])
   (fun a b ha hb=>by simp only[map_add] at ha hb ⊢;exact congrArg₂ (· + ·) ha hb)
def z10 : Envelope SL3E.{ue} SL3G.{uu} ≃ₐ[ℂ] Env0 :=
 let e:=z1K.{ue,uu}
 AlgEquiv.ofAlgHom (z4A e.toLieHom) (z4A e.symm.toLieHom)
  (z4C e.symm.toLieHom e.toLieHom e.apply_symm_apply)
  (z4C e.toLieHom e.symm.toLieHom e.symm_apply_apply)
def z74 : Subalgebra.center ℂ (Envelope SL3E.{ue} SL3G.{uu}) →ₐ[ℂ] ℂ :=
 chiPi.comp
   { toFun:=fun D=>⟨z10 D.1,Subalgebra.mem_center_iff.mpr fun v=>by
       rw[←z10.apply_symm_apply v,←map_mul,←map_mul,Subalgebra.mem_center_iff.mp D.2]⟩
     map_one':=zB (map_one _)
     map_mul':=fun a b=>zB (map_mul _ a.1 b.1)
     map_zero':=zB (map_zero _)
     map_add':=fun a b=>zB (map_add _ a.1 b.1)
     commutes':=fun c=>zB (AlgEquiv.commutes _ c) }
lemma z31 {ρ : SL3 →* (H0 ≃ₗᵢ[ℂ] H0)}
   (hρ : HasCentralCharacter sl3 SL3 ρ chiPi) :
   HasCentralCharacter SL3E.{ue} SL3G.{uu}
     (z2u.{uu,uv} ρ) z74.{ue,uu}:=by
 let _ : NormedSpace ℝ H0:=NormedSpace.restrictScalars ℝ ℂ H0;have _ : IsScalarTower ℝ ℂ H0:=IsScalarTower.restrictScalars ℝ ℂ H0;have _ : ContinuousSMul ℝ H0:=IsScalarTower.continuousSMul ℂ;let _ : NormedSpace ℝ SL3H.{uv}:=NormedSpace.restrictScalars ℝ ℂ SL3H.{uv};have _ : IsScalarTower ℝ ℂ SL3H.{uv}:=IsScalarTower.restrictScalars ℝ ℂ SL3H.{uv};have _ : ContinuousSMul ℝ SL3H.{uv}:=IsScalarTower.continuousSMul ℂ;let q:SL3H.{uv} ≃L[ℝ] H0:=(LinearIsometryEquiv.mk (z4z.{uv}.toLinearEquiv.restrictScalars ℝ) z4z.{uv}.norm_map').toContinuousLinearEquiv;obtain⟨S,A,hS,Q,Y⟩:=hρ;let k:Submodule ℂ SL3H.{uv}:=S.comap z4z.toLinearEquiv.toLinearMap
 let b:k ≃ₗ[ℂ] S :=
   { toFun:=fun x=>⟨x.1.down,x.2⟩
     invFun:=fun y=>⟨⟨y.1⟩,y.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 let j:Module.End ℂ S →ₐ[ℂ] Module.End ℂ k :=
   { toFun:=fun T=>b.symm.toLinearMap.comp (T.comp b.toLinearMap)
     map_one':=rfl
     map_mul':=fun _ _=>rfl
     map_zero':=rfl
     map_add':=fun _ _=>rfl
     commutes':=fun _=>rfl }
 refine⟨k,j.comp (A.comp z10.toAlgHom),fun x => ?_,fun X x => ?_,fun D x => ?_⟩
 · refine (hS x.down).trans ?_
   exact⟨fun h=>(q.symm.contDiff.contMDiff.comp (h.comp z09)).congr (fun _=>rfl),fun h=>(q.contDiff.contMDiff.comp (h.comp z3D)).congr (fun _=>rfl)⟩
 · have hι : z10.{ue,uu} (UniversalEnvelopingAlgebra.ι ℂ ((1:ℂ) ⊗ₜ[ℝ] X)) = UniversalEnvelopingAlgebra.ι ℂ ((1:ℂ) ⊗ₜ[ℝ] z1K.{ue,uu} X) :=z4B z1K.{ue,uu}.toLieHom 1 X
   have l:ContMDiff zM 𝓘(ℝ,H0) ∞ (fun g:SL3 => ρ g x.1.down):=(hS _).mp x.2
   have J:(fun g:SL3G.{uu} => z2u ρ g (x:SL3H.{uv})) = q.symm∘(fun g:SL3 => ρ g x.1.down) ∘ SL3G.down:=funext fun _=>rfl
   have f:=mfderiv_comp (I := 𝓘(ℝ,SL3E.{ue})) (I':=zM) (I'' := 𝓘(ℝ,H0))
     (1:SL3G.{uu}) ((l 1).mdifferentiableAt i0)
     ((z09.{ue,uu} 1).mdifferentiableAt i0)
   have e:=mfderiv_comp (I := 𝓘(ℝ,SL3E.{ue})) (I' := 𝓘(ℝ,H0)) (I'' := 𝓘(ℝ,SL3H.{uv}))
     (1:SL3G.{uu}) q.symm.differentiableAt.mdifferentiableAt
     ((ContMDiffAt.comp (I':=zM) (1:SL3G.{uu}) (l 1) (z09.{ue,uu} 1)).mdifferentiableAt i0)
   have d:mfderiv 𝓘(ℝ,H0) 𝓘(ℝ,SL3H.{uv}) q.symm (ρ 1 x.1.down)=q.symm.toContinuousLinearMap:=by
     rw[mfderiv_eq_fderiv];exact q.symm.toContinuousLinearMap.hasFDerivAt.fderiv
   have c:(mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3H.{uv}) (fun g:SL3G.{uu} => z2u ρ g (x:SL3H.{uv})) 1 X:SL3H.{uv}) = (mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3H.{uv}) (q.symm∘((fun g:SL3 => ρ g x.1.down) ∘ SL3G.down)) 1 X:SL3H.{uv}) :=congrArg (fun fn=>(mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3H.{uv}) fn 1 X:SL3H.{uv})) J
   have a:(mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3H.{uv}) (q.symm∘((fun g:SL3 => ρ g x.1.down)∘(SL3G.down:SL3G.{uu}→SL3))) (1:SL3G.{uu}) X:SL3H.{uv})=q.symm (mfderiv zM 𝓘(ℝ,H0) (fun g:SL3 => ρ g x.1.down) 1 (z1K.{ue,uu} X)):=by
     have o:(mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,SL3H.{uv}) (q.symm∘((fun g:SL3 => ρ g x.1.down)∘(SL3G.down:SL3G.{uu}→SL3))) (1:SL3G.{uu}) X:SL3H.{uv}) = q.symm ((mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,H0) ((fun g:SL3 => ρ g x.1.down)∘(SL3G.down:SL3G.{uu}→SL3)) (1:SL3G.{uu})) X):=by
       have h0:=congrArg (fun L=>(L X:SL3H.{uv})) e
       change _=(mfderiv 𝓘(ℝ,H0) 𝓘(ℝ,SL3H.{uv}) q.symm (ρ 1 x.1.down)) _ at h0
       rwa [d] at h0
     have m:((mfderiv 𝓘(ℝ,SL3E.{ue}) 𝓘(ℝ,H0) ((fun g:SL3 => ρ g x.1.down)∘(SL3G.down:SL3G.{uu}→SL3)) (1:SL3G.{uu})) X:H0) = (mfderiv zM 𝓘(ℝ,H0) (fun g:SL3 => ρ g x.1.down) 1) (z1K.{ue,uu} X):=by
       have h0:=congrArg (fun L=>(L X:H0)) f
       change _=(mfderiv zM 𝓘(ℝ,H0) (fun g:SL3 => ρ g x.1.down) 1) ((mfderiv 𝓘(ℝ,SL3E.{ue}) zM (SL3G.down:SL3G.{uu}→SL3) (1:SL3G.{uu})) X) at h0
       rw[z21.{ue,uu} (1:SL3G.{uu})] at h0;exact h0
     exact o.trans (congrArg q.symm m)
   change (⟨(A (z10 _) ⟨x.1.down,x.2⟩:H0)⟩:SL3H.{uv})=_;rw[hι,Q,c,a];rfl
 · apply zB
   change (⟨(A (z10 D.1) ⟨x.1.down,x.2⟩:H0)⟩:SL3H.{uv})=_
   have n:=congrArg Subtype.val (Y ⟨z10 D.1,Subalgebra.mem_center_iff.mpr fun v=>by
     rw[←z10.apply_symm_apply v,←map_mul,←map_mul,Subalgebra.mem_center_iff.mp D.2]⟩
     ⟨x.1.down,x.2⟩)
   exact congrArg SL3H.mk n
lemma z5m (hmain:type_of% @OMA.S_mo_487638.main.{ue,uu,uv,uw}) (V:Type uv) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V] (σ1 σ2:SL3G.{uu} →* (V ≃ₗᵢ[ℂ] V)) (hi1:IsIrreducibleUnitary σ1) (hi2:IsIrreducibleUnitary σ2) (χ : Subalgebra.center ℂ (Envelope SL3E.{ue} SL3G.{uu}) →ₐ[ℂ] ℂ) (hc1:HasCentralCharacter SL3E.{ue} SL3G.{uu} σ1 χ) (hc2:HasCentralCharacter SL3E.{ue} SL3G.{uu} σ2 χ) (hK : σ1.comp KL.{uu}.subtype = σ2.comp KL.{uu}.subtype) : ∃ U:V ≃ₗᵢ[ℂ] V,∀(g:SL3G.{uu}) (x:V),U (σ1 g x) = σ2 g (U x) :=
 hmain SL3E.{ue} SL3G.{uu} z4c z56
  V V σ2 σ1 hi2 hi1 KL.{uu} z4O ⟨χ, χ,hc2,hc1,rfl⟩
  (fun T _ _ _ _ τ _=>by dsimp only[OMA.S_mo_487638.multiplicity];rw[hK])
lemma z6b (ρ1 ρ2:SL3 →* (H0 ≃ₗᵢ[ℂ] H0)) (hK : ρ1.comp SO3.subtype = ρ2.comp SO3.subtype) : (z2u.{uu,uv} ρ1).comp KL.{uu}.subtype=(z2u.{uu,uv} ρ2).comp KL.{uu}.subtype :=
 MonoidHom.ext fun k=>LinearIsometryEquiv.ext fun x=>SL3H.ext <| congrArg (fun φ : SO3 →* (H0 ≃ₗᵢ[ℂ] H0) => φ ⟨k.1.down,k.2⟩ x.down) hK
lemma z6j (ρ1 ρ2:SL3 →* (H0 ≃ₗᵢ[ℂ] H0)) (h:∃ U:SL3H.{uv} ≃ₗᵢ[ℂ] SL3H.{uv},∀(g:SL3G.{uu}) (x:SL3H.{uv}),U (z2u.{uu,uv} ρ1 g x)=z2u.{uu,uv} ρ2 g (U x)) : ∃ U0:H0 ≃ₗᵢ[ℂ] H0,∀(g:SL3) (x:H0),U0 (ρ1 g x) = ρ2 g (U0 x):=by
 obtain⟨U,hU⟩:=h;exact⟨z4z.{uv}.symm.trans (U.trans z4z.{uv}),fun g x=>congrArg SL3H.down (hU (⟨g⟩:SL3G.{uu}) (⟨x⟩:SL3H.{uv}))⟩
lemma z57 (hmain:type_of% @OMA.S_mo_487638.main.{ue,uu,uv,uw}) (ρ1 ρ2:SL3 →* (H0 ≃ₗᵢ[ℂ] H0)) (hi1:IsIrreducibleUnitary ρ1) (hi2:IsIrreducibleUnitary ρ2) (hc1:HasCentralCharacter sl3 SL3 ρ1 chiPi) (hc2:HasCentralCharacter sl3 SL3 ρ2 chiPi) (hK : ρ1.comp SO3.subtype = ρ2.comp SO3.subtype) : ∃ U0:H0 ≃ₗᵢ[ℂ] H0,∀(g:SL3) (x:H0),U0 (ρ1 g x) = ρ2 g (U0 x) :=
 z6j.{uu,uv} ρ1 ρ2 <| z5m.{ue,uu,uv,uw} hmain SL3H.{uv}
   (z2u.{uu,uv} ρ1) (z2u.{uu,uv} ρ2)
   (z4T hi1) (z4T hi2)
   z74.{ue,uu}
   (z31 hc1) (z31 hc2)
   (z6b ρ1 ρ2 hK)
lemma contradict_main.{ue',uu',uv',uw'} (hmain:type_of% @OMA.S_mo_487638.main.{ue',uu',uv',uw'}) (ρ1 ρ2:SL3 →* (H0 ≃ₗᵢ[ℂ] H0)) (hne:¬ ∃ U0:H0 ≃ₗᵢ[ℂ] H0,∀(g:SL3) (x:H0),U0 (ρ1 g x) = ρ2 g (U0 x)) (hi1:IsIrreducibleUnitary ρ1) (hi2:IsIrreducibleUnitary ρ2) (hc1:HasCentralCharacter sl3 SL3 ρ1 chiPi) (hc2:HasCentralCharacter sl3 SL3 ρ2 chiPi) (hK : ρ1.comp SO3.subtype = ρ2.comp SO3.subtype):False :=
 hne (z57.{ue',uu',uv',uw'} hmain ρ1 ρ2 hi1 hi2 hc1 hc2 hK)
theorem not_main:¬ (type_of% @OMA.S_mo_487638.main.{ue,uu,uv,uw}) :=fun hmain=>contradict_main.{ue,uu,uv,uw} hmain eta0 pi0 z3g
  z3p z1W
  z3C z2d z5c
end UniverseLift
end MO487638
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487638.main) := MO487638.not_main
