import OMAStatements.S_mo_51367
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace Mo51367
open OMA.S_mo_51367
open scoped Matrix BigOperators ContDiff Manifold
noncomputable section
abbrev Rl:=ℝ
abbrev Z2:=ZMod 2
abbrev Cpx:=ℂ
open Real (pi cos sin arccos sqrt_pos sqrt_nonneg sq_sqrt sqrt_sq sqrt_one continuous_sqrt continuous_cos continuous_sin cos_sq_add_sin_sq contDiffAt_sqrt norm_eq_abs dist_eq)
open Finset (univ mem_univ sum_congr mul_sum sum_mul sum_add_distrib sum_sub_distrib sum_eq_zero single_le_sum sum_comm sum_nonneg sum_div sum_le_sum mem_filter mem_erase mem_of_mem_erase add_sum_erase card_univ)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open Matrix (diagonal fromBlocks submatrix mulVec mul_apply one_apply transpose_apply transpose_mul transpose_one transpose_smul mul_diagonal diagonal_mul mulVec_mulVec mulVec_smul dotProduct_mulVec vecMul_transpose smul_mul det_fin_two det_fin_three det_mul det_transpose det_one det_permute submatrix_apply cons_val_zero cons_val_one cons_val)
open Fin (last lastCases lastCases_last lastCases_castSucc sum_univ_one sum_univ_two sum_univ_three sum_univ_four sum_univ_castSucc sum_univ_succ castSucc_ne_last succAbove_last succAbove zero_eta mk_one reduceFinMk isValue)
open Finsupp (single induction_linear linearCombination linearCombination_single lmapDomain lmapDomain_apply mapDomain_single mapDomain_injective smul_single_one single_eq_of_ne mem_support_iff notMem_support_iff)
open Quotient (lift sound inductionOn inductionOn₂)
open Classical (choose_spec)
open Function (Injective Surjective)
open Topology (IsEmbedding IsQuotientMap)
open Filter (Tendsto atTop)
open Filter.Eventually (of_forall)
open Metric (ball closedBall mem_closedBall mem_ball)
open Set (Icc inter_comm)
open ContinuousMap (coe_mk comp_assoc)
open Equiv (Perm swap)
open MeasureTheory (volume volume_pi)
open WithLp (toLp)
open Complex (ofRealCLM I_sq)
open LinearMap (ker ker_eq_bot)
open Nat (factorial)
abbrev aa:=fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] {p:X->Prop} {f:Y->Subtype p} (h:Continuous f)=>continuous_subtype_val.comp h
abbrev ac:=@continuous_subtype_val
abbrev ad:=@continuous_subtype_val
abbrev ae:=@Continuous.subtype_mk
abbrev af:=@continuous_apply
abbrev ag:=@continuous_const
abbrev ah:=@Subtype.ext
abbrev ai:=TopologicalSpace
abbrev ak {X Y} [TopologicalSpace X] [TopologicalSpace Y] (f:X->Y):=Continuous f
abbrev am:=@congrArg
abbrev an:=@continuous_pi
abbrev ao:=@Finsupp.single
abbrev ap:=@congrFun
abbrev aq:=@sq_nonneg
abbrev ar:=fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] [Mul Y] [ContinuousMul Y] {c:Y} {f:X->Y} (h:Continuous f)=>(@continuous_const X Y _ _ c).mul h
abbrev au:=@Finset.sum_congr
abbrev ay:=Fin.last
abbrev az:=@continuous_fst
abbrev aD:=stdSimplex
abbrev aG:=fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] {f:X->Y} (h:Continuous f)=>(@continuous_id X _).prodMk h
abbrev aH:=@continuous_snd
abbrev aL:=@Finsupp.linearCombination_single
abbrev aM:=@ContinuousMap.ext
abbrev aO:=fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] [Sub Y] [ContinuousSub Y] {c:Y} {f:X->Y} (h:Continuous f)=>(@continuous_const X Y _ _ c).sub h
abbrev aQ:=Matrix
abbrev aR:=@if_neg
abbrev aT:=@le_of_lt
abbrev aV:=@Finsupp.induction_linear
abbrev aY:=@mul_le_mul_of_nonneg_left
abbrev a4:=@lt_of_le_of_ne
abbrev a5:=@Finset.mem_univ
abbrev a6:=fun {X} [TopologicalSpace X] {p q:X->Prop} (h:∀x:Subtype p,q x.1)=>(@continuous_subtype_val X _ p).subtype_mk h
abbrev a8:=@ContinuousMap.const
abbrev a9:=PathConnectedSpace
abbrev bh:=fun {X} [TopologicalSpace X] {f:X->Rl} (h:Continuous f)=>Real.continuous_sqrt.comp h
abbrev bk:=OrientedGrassmannian
abbrev bm:=@Fin.ext
abbrev bn:=@if_pos
abbrev bo:=fun {x:Rl}=>(Real.sqrt_pos (x:=x)).mpr
abbrev bt:=@ContinuousMap.id
abbrev bx:=DifferentiableAt
abbrev bA:=@Finsupp.mapDomain_single
abbrev bC:=@dif_pos
abbrev bD:=@le_antisymm
abbrev bF:=@Finsupp.smul_single_one
abbrev bG:=@ne_of_gt
abbrev bL:=@Classical.choose
abbrev bM:=@dif_neg
abbrev bQ:=@stdSimplex.map
abbrev bR:=@stdSimplex.map
abbrev bT {E} [NormedAddCommGroup E] [NormedSpace Rl E] (f:Rl->E):=HasDerivAt f
abbrev bV:=@isOpen_lt
abbrev bX:=Simplex
abbrev bZ:=@Subtype.val
abbrev b4:=@Prod.ext
abbrev b5:=@contDiff_apply
abbrev b8:=@Function.Injective
abbrev cb:=@Finset.HasAntidiagonal.antidiagonal
abbrev cd:=@Matrix.mulVec_mulVec
abbrev ce:=@Or.inl
abbrev cg:=@Finset.sum_comm
abbrev ch:=@abs_nonneg
abbrev cm:=@mul_nonneg
abbrev co:=@abs_of_nonneg
abbrev cy:=@Or.inr
abbrev cA:=@Finset.sum_eq_zero
abbrev cF:=Real.norm_eq_abs
abbrev cJ:=fun {X Y Z} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f:Z->X×Y} (h:Continuous f)=>continuous_fst.comp h
abbrev cS:=@sq_pos_of_pos
abbrev cT:=@Finset.mem_of_mem_erase
abbrev c8:=@coboundary
abbrev dl:=@div_self
abbrev dm:=Real.cos_sq_add_sin_sq
abbrev dn:=CompactSpace
abbrev dx:=@Finsupp.mapDomain_injective
abbrev dQ:=Real.sqrt_nonneg
abbrev dV:=@abs_mul
abbrev dW:=@continuous_id
abbrev dZ:=fun {a b:Rl}=>(sub_nonneg (a:=a) (b:=b)).mpr
abbrev d9:=@mul_lt_mul_of_pos_left
abbrev ef:=@Finsupp.single_eq_of_ne
abbrev eg:=@lt_of_le_of_lt
abbrev es:=@contDiff_snd
abbrev ew:=@Finset.sum_nonneg
abbrev ex:=@Classical.choose_spec
abbrev ey:=@pi_norm_le_iff_of_nonneg
abbrev eO:=@zero_le_one
abbrev fb:=@Finset.HasAntidiagonal.mem_antidiagonal
abbrev ft:=@Finset.sum_le_sum
abbrev fv:=@pullback
abbrev fx:=@mul_ne_zero
abbrev fy:=@mul_le_mul_of_nonneg_right
abbrev fG:=@div_pow
abbrev fT:=Real.dist_eq
abbrev f2:=@Metric.mem_closedBall
abbrev f3:=@mul_div_cancel₀
abbrev gf:=Real.pi_pos
abbrev gi:=@isClosed_le
abbrev gj:=@Function.Surjective
abbrev gk:=@continuous_quotient_mk'
abbrev gl:=@isClosed_eq
abbrev gG:=@isCompact_univ_pi
abbrev gM:=@Finset.add_sum_erase
abbrev h9:=@Fin.succAbove_last
abbrev ia:=fun {X Y Z} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f:Z->X×Y} (h:Continuous f)=>continuous_snd.comp h
abbrev ib:=@Matrix.ext
abbrev ic:=@div_nonneg
abbrev ix:=@dist_nonneg
abbrev iT:=@mul_pow
abbrev iW:=@dist_eq_norm
abbrev iX:=@contDiff_fst
abbrev i8:=@div_le_one
abbrev i9:=@Quotient.exact
abbrev ja:=@abs_of_pos
abbrev jg:=@Matrix.diagonal
abbrev jh:=@Real.contDiffAt_sqrt
abbrev jm:=fun {X Y} [TopologicalSpace X] [TopologicalSpace Y] [Add Y] [ContinuousAdd Y] {c:Y} {f:X->Y} (h:Continuous f)=>(@continuous_const X Y _ _ c).add h
abbrev jM:=Cochain
abbrev UI:Type:=unitInterval
abbrev dc (k:ℕ):Type:=Fin k->UI
def io {k:ℕ} (x:dc k):Prop:=∃i:Fin k,(x i:Rl)=0∨(x i:Rl)=1
abbrev bN (k:ℕ):Type := {x:dc k // io x}
def bE (d N:ℕ) (A:aQ (Fin N) (Fin d) Rl):Prop :=Aᵀ*A=(1:aQ (Fin d) (Fin d) Rl)
abbrev aJ (d N:ℕ):Type := {A:aQ (Fin N) (Fin d) Rl // bE d N A}
abbrev aK (m:ℕ):Type := {v:Fin (m+1)->Rl // ∑i:Fin (m+1),v i^2=1}
namespace kT
def cx {x:E 8} (v:T (m:=8) x):E 8:=v
def kR {x:E 8} (v:E 8):T (m:=8) x:=v
lemma c9 (X:∀x:E 8,T (m:=8) x) :
   SmoothField (m:=8) (M:=E 8) X↔ContDiff Rl ∞ (fun x:E 8=>cx (X x)):=by
 unfold SmoothField;constructor
 · intro h;have c:=(contMDiff_tangentBundleModelSpaceHomeomorph (I:=model 8)).comp h;have e:ContDiff Rl ∞ (fun x:E 8=>(x,cx (X x))):=contMDiff_iff_contDiff.mp c;exact contDiff_snd.comp e
 · intro h
   have c:ContMDiff (model 8) (model 8).tangent ∞
     (fun x:E 8=>(show ModelProd (E 8) (E 8) from(x,cx (X x)))) :=
    contMDiff_id.prodMk_space (contMDiff_iff_contDiff.mpr h)
   exact(contMDiff_tangentBundleModelSpaceHomeomorph_symm (I:=model 8)).comp c
lemma eA (X:∀x:E 8,T (m:=8) x) (x:E 8) :
   MDifferentiableAt (model 8) (model 8).tangent
    (fun y=>(⟨y,X y⟩:TangentBundle (model 8) (E 8))) x ↔
   bx Rl (fun y:E 8=>cx (X y)) x:=by
 constructor
 · intro h
   have c:=((contMDiff_tangentBundleModelSpaceHomeomorph (I:=model 8)).mdifferentiable
    (n:=∞) (by simp)).mdifferentiableAt.comp x h
   have e:bx Rl (fun y:E 8=>(y,cx (X y))) x:=mdifferentiableAt_iff_differentiableAt.mp c;exact e.snd
 · intro h
   have c:MDifferentiableAt (model 8) (model 8).tangent
     (fun y:E 8=>(show ModelProd (E 8) (E 8) from(y,cx (X y)))) x :=
    mdifferentiableAt_id.prodMk_space (mdifferentiableAt_iff_differentiableAt.mpr h)
   exact((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I:=model 8)).mdifferentiable
    (n:=∞) (by simp)).mdifferentiableAt.comp x c
def fM:CovariantDerivative (model 8) (E 8) (T (m:=8):E 8->Type) where
  toFun X x:=fderiv Rl (fun y:E 8=>cx (X y)) x
  isCovariantDerivativeOnUniv :=
    { add := fun {X Y x} i hY _ =>
        fderiv_add ((eA X x).mp i) ((eA Y x).mp hY)
      leibniz:=fun {X g x} i o _=>by
        let c:E 8->E 8:=fun y=>cx (X y);have hX':bx Rl c x:=(eA X x).mp i;have hg':bx Rl g x:=by rwa[mdifferentiableAt_iff_differentiableAt] at o
        have q:HasFDerivAt (fun y:E 8=>g y•c y)
            (g x•fderiv Rl c x+(fderiv Rl g x).smulRight (c x)) x :=
          hg'.hasFDerivAt.smul hX'.hasFDerivAt
        refine ContinuousLinearMap.ext fun v=>?_;have l:=am (fun L:E 8 →L[Rl] E 8=>L (cx v)) q.fderiv;let j:Rl:=mfderiv (model 8) 𝓘(Rl,Rl) g x v
        have h:j=fderiv Rl g x (cx v):=by
          have:mfderiv 𝓘(Rl,E 8) 𝓘(Rl,Rl) g x=fderiv Rl g x:=mfderiv_eq_fderiv
          exact am (fun L:E 8 →L[Rl] Rl=>L (cx v)) this
        have e:(fderiv Rl g x (cx v))•c x=j•c x:=by rw[h]
        exact l.trans (by
          change g x•(fderiv Rl c x) (cx v)+(fderiv Rl g x (cx v))•c x =g x•(fderiv Rl c x) (cx v)+j•c x;rw[e])}
lemma iI (x:E 8):fM.torsion x=0:=by
 refine ContinuousLinearMap.ext fun v=>ContinuousLinearMap.ext fun w=>?_;let j:E 8:=cx v;let l:E 8:=cx w;let h:∀y:E 8,T (m:=8) y:=fun _=>kR j;let i:∀y:E 8,T (m:=8) y:=fun _=>kR l
 have q:MDifferentiableAt (model 8) (model 8).tangent
   (fun y=>(⟨y,h y⟩:TangentBundle (model 8) (E 8))) x :=
  (eA h x).mpr (differentiableAt_const j)
 have o:MDifferentiableAt (model 8) (model 8).tangent
   (fun y=>(⟨y,i y⟩:TangentBundle (model 8) (E 8))) x :=
  (eA i x).mpr (differentiableAt_const l)
 have F:=fM.torsion_apply q o
 have A:VectorField.mlieBracket (model 8) h i x=0:=by
  have e:∀c:E 8,(ContinuousLinearMap.id Rl (E 8)).inverse c=c:=fun c =>
   by change ((ContinuousLinearEquiv.refl Rl (E 8):E 8 →L[Rl] E 8).inverse) c=c;rw[ContinuousLinearMap.inverse_equiv];rfl
  have D:∀c:E 8,VectorField.mpullbackWithin 𝓘(Rl,E 8) (model 8) id (fun _:E 8=>c) Set.univ =fun _:E 8=>c:=fun c=>by
   funext y;simp[VectorField.mpullbackWithin];exact e c
  simp[VectorField.mlieBracket,VectorField.mlieBracketWithin,VectorField.mpullback,VectorField.lieBracketWithin,h,i,kR,fderivWithin_univ,chartAt_self_eq,D];exact e 0
 have u:(fM i x) (h x)=0:=(by change (fderiv Rl (fun _:E 8=>l) x) j=0;simp[fderiv_const_apply]);have B:(fM h x) (i x)=0:=(by change (fderiv Rl (fun _:E 8=>j) x) l=0;simp[fderiv_const_apply]);change (fM.torsion x) (h x) (i x)=0;rw[F,u,B,A,sub_self,sub_self]
def e7 (i:Fin 3) (v:E 8):E 8 :=toLp 2 <|
  match i with
  | ⟨0,_⟩=>![-(v 1),v 0,-(v 3),v 2,-(v 5),v 4,-(v 7),v 6]
  | ⟨1,_⟩=>![-(v 2),v 3,v 0,-(v 1),-(v 6),v 7,v 4,-(v 5)]
  | ⟨2,_⟩=>![-(v 3),-(v 2),v 1,v 0,-(v 7),-(v 6),v 5,v 4]
def jH (i:Fin 3):E 8 →ₗ[Rl] E 8 where
  toFun:=e7 i
  map_add' u v:=by ext k;fin_cases i<;>fin_cases k<;>simp[e7,add_comm]
  map_smul' r v:=by ext k;fin_cases i<;>fin_cases k<;>simp[e7]
def dE (i:Fin 3):E 8 →L[Rl] E 8 :=(jH i).toContinuousLinearMap
lemma kb (i:Fin 3) (v:E 8):dE i (dE i v)=-v:=by ext k;fin_cases i<;>fin_cases k<;>simp[dE,jH,e7]
lemma ky (v:E 8):dE 0 (dE 1 v)=dE 2 v:=by ext k;fin_cases k<;>simp[dE,jH,e7]
lemma ko (i:Fin 3) (v w:E 8) :
  inner Rl (dE i v) (dE i w)=inner Rl v w:=by
 fin_cases i <;>
  simp[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_eight,
   dE,jH,e7] <;>
  ring
def jl:E 8 →L[Rl] E 8 →L[Rl] Rl:=innerSL Rl
def kE:Hyperkahler (m:=8) (M:=E 8) where
  connection:=fM
  metric _:=jl
  J i _:=dE i
  torsionFree:=iI
  symmetric _ v w:=real_inner_comm (cx w) (cx v)
  positive _ v hv:=real_inner_self_pos.mpr (show cx v≠0 from hv)
  smoothMetric X Y j q:=by rw[contMDiff_iff_contDiff];exact ContDiff.inner Rl ((c9 X).mp j) ((c9 Y).mp q)
  metricParallel X Y j q x v:=by
    let c:E 8->E 8:=fun y=>cx (X y);let e:E 8->E 8:=fun y=>cx (Y y);have hX':bx Rl c x :=(((c9 X).mp j).differentiable (by simp)).differentiableAt;have hY':bx Rl e x :=(((c9 Y).mp q).differentiable (by simp)).differentiableAt;have u:=HasFDerivAt.inner Rl hX'.hasFDerivAt hY'.hasFDerivAt;have h:=am (fun L:E 8 →L[Rl] Rl=>L (cx v)) u.fderiv;simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,real_inner_comm (e x)] at h
    have o:(mfderiv (model 8) 𝓘(Rl,Rl) (fun y:E 8=>inner Rl (c y) (e y)) x v:Rl) =fderiv Rl (fun t:E 8=>inner Rl (c t) (e t)) x (cx v):=by
      have:mfderiv 𝓘(Rl,E 8) 𝓘(Rl,Rl) (fun t:E 8=>inner Rl (c t) (e t)) x =fderiv Rl (fun t:E 8=>inner Rl (c t) (e t)) x:=mfderiv_eq_fderiv
      exact am (fun L:E 8 →L[Rl] Rl=>L (cx v)) this
    have l:inner Rl (c x) ((fderiv Rl e x) (cx v)) +inner Rl (e x) ((fderiv Rl c x) (cx v)) =jl ((fM X x) v) (Y x)+jl (X x) ((fM Y x) v):=(by change inner Rl (c x) ((fderiv Rl e x) (cx v)) +inner Rl (e x) ((fderiv Rl c x) (cx v)) =inner Rl ((fderiv Rl c x) (cx v)) (e x) +inner Rl (c x) ((fderiv Rl e x) (cx v));rw[real_inner_comm ((fderiv Rl c x) (cx v)) (e x),add_comm]);exact o.trans (h.trans l)
  smoothComplex i X j:=by rw[c9];exact(dE i).contDiff.comp ((c9 X).mp j)
  complexParallel i X j x v:=by
    let c:E 8->E 8:=fun y=>cx (X y);have hX':bx Rl c x :=(((c9 X).mp j).differentiable (by simp)).differentiableAt;change fderiv Rl (fun y:E 8=>dE i (c y)) x (cx v) =dE i (fderiv Rl c x (cx v))
    exact am (fun L:E 8 →L[Rl] E 8=>L (cx v))
      ((dE i).hasFDerivAt.comp x hX'.hasFDerivAt).fderiv
  square i _ v:=kb i (cx v)
  quaternion _ v:=ky (cx v)
  orthogonal i _ v w:=ko i (cx v) (cx w)
def d1 (q:Fin 4->Cpx):E 8 :=toLp 2 ![(q 0).re,(q 0).im,(q 1).re,(q 1).im,(q 2).re,(q 2).im,(q 3).re,(q 3).im]
def gQ (p q:Fin 4->Cpx):Cpx :=(p 0*q 1-p 1*q 0)+(p 2*q 3-p 3*q 2)
lemma gs (p q:Fin 4->Cpx) (h:gQ p q=0) :
  inner Rl (dE 1 (d1 p)) (d1 q)=0 ∧inner Rl (dE 2 (d1 p)) (d1 q)=0:=by
 have e:(gQ p q).re=0:=(by rw[h];rfl);have c:(gQ p q).im=0:=by rw[h];rfl
 have i:inner Rl (dE 1 (d1 p)) (d1 q)=(gQ p q).re:=by
  simp[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_eight,
   dE,jH,e7,d1,gQ];ring
 have j:inner Rl (dE 2 (d1 p)) (d1 q)=(gQ p q).im:=by
  simp[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_eight,
   dE,jH,e7,d1,gQ];ring
 exact⟨i.trans e,j.trans c⟩
def dh (z:Fin 3->Cpx):Fin 4->Cpx :=
 let α:Cpx:=z 0+Complex.I*z 2;let β:Cpx:=z 0-Complex.I*z 2;let b:Cpx:=z 1
 ![α*b,β^2*b^2+α^2*(2+14*b^4),2*b^2*(b^2-1)+α^4*(1+2*b^2),β*b]
def dJ (z w:Fin 3->Cpx):Fin 4->Cpx :=
 let α:Cpx:=z 0+Complex.I*z 2;let β:Cpx:=z 0-Complex.I*z 2;let dα:Cpx:=w 0+Complex.I*w 2;let dβ:Cpx:=w 0-Complex.I*w 2;let b:Cpx:=z 1;let c:Cpx:=w 1
 ![dα*b+α*c,2*β*dβ*b^2+2*β^2*b*c +2*α*dα*(2+14*b^4)+56*α^2*b^3*c,4*b*(2*b^2-1)*c+4*α^3*dα*(1+2*b^2)+4*α^4*b*c,dβ*b+β*c]
lemma iH (z u v:Fin 3->Cpx)
  (hz:z 0^2+z 1^2+z 2^2=1)
  (hu:z 0*u 0+z 1*u 1+z 2*u 2=0)
  (hv:z 0*v 0+z 1*v 1+z 2*v 2=0) :
  gQ (dJ z u) (dJ z v)=0:=by
 have G:∀K e O P i L:Cpx,gQ (dJ z ![z 1*O-z 2*e,z 2*K-z 0*O,z 0*e-z 1*K])
     (dJ z ![z 1*L-z 2*i,z 2*P-z 0*L,z 0*i-z 1*P])=0:=by
  intro K e O P i L;set J:Cpx:=Complex.I;have hJ:J^2=-1:=I_sq;set α:Cpx:=z 0+J*z 2;set β:Cpx:=z 0-J*z 2;set b:Cpx:=z 1;have hαβ:α*β=1-b^2:=(by simp only [α,β,b];linear_combination hz-z 2^2*hJ);have ba:∀q j c:Cpx,(z 1*c-z 2*j)+J*(z 0*j-z 1*q) =J*(α*j-b*(q+J*c)):=(by intro q j c;simp only [α,b];linear_combination (z 1*c-z 2*j)*hJ);have bc:∀q j c:Cpx,(z 1*c-z 2*j)-J*(z 0*j-z 1*q) =-J*(β*j-b*(q-J*c)):=(by intro q j c;simp only [β,b];linear_combination (z 1*c-z 2*j)*hJ);have a3:∀q j c:Cpx,z 2*q-z 0*c =(-J/2)*(α*(q-J*c)-β*(q+J*c)):=(by intro q j c;simp only [α,β];linear_combination (z 2*q-z 0*c)*hJ);dsimp only [gQ,dJ,cons_val_zero,cons_val_one,cons_val];change _=(0:Cpx);rw[ba K e O,bc K e O,a3 K e O,ba P i L,bc P i L,a3 P i L];set l:Cpx:=K+J*O;set F:Cpx:=K-J*O;set o:Cpx:=P+J*L;set y:Cpx:=P-J*L
  have Q :
     ((J*(α*e-b*l))*b+α*((-J/2)*(α*F-β*l))) *(2*β*(-J*(β*i-b*y))*b^2 +2*β^2*b*((-J/2)*(α*y-β*o)) +2*α*(J*(α*i-b*o))*(2+14*b^4) +56*α^2*b^3*((-J/2)*(α*y-β*o))) -
     (2*β*(-J*(β*e-b*F))*b^2 +2*β^2*b*((-J/2)*(α*F-β*l)) +2*α*(J*(α*e-b*l))*(2+14*b^4) +56*α^2*b^3*((-J/2)*(α*F-β*l))) *((J*(α*i-b*o))*b+α*((-J/2)*(α*y-β*o))) +
     ((4*b*(2*b^2-1)*((-J/2)*(α*F-β*l)) +4*α^3*(J*(α*e-b*l))*(1+2*b^2) +4*α^4*b*((-J/2)*(α*F-β*l))) *((-J*(β*i-b*y))*b+β*((-J/2)*(α*y-β*o))) -
     ((-J*(β*e-b*F))*b+β*((-J/2)*(α*F-β*l))) *(4*b*(2*b^2-1)*((-J/2)*(α*y-β*o)) +4*α^3*(J*(α*i-b*o))*(1+2*b^2) +4*α^4*b*((-J/2)*(α*y-β*o))))=0:=by
    set m1:Cpx:=α*F-β*l;set S:Cpx:=α*y-β*o;set k1:Cpx:=α*e-b*l;set k2:Cpx:=α*i-b*o;set W:Cpx:=β*e-b*F;set Y:Cpx:=β*i-b*y;set Δ:Cpx:=α*(F*i-e*y)+β*(e*o-l*i)+b*(l*y-F*o);have bi:k1*S-k2*m1=-α*Δ:=(by simp only [m1,S,k1,k2,Δ];ring);have b1:W*S-Y*m1=-β*Δ:=(by simp only [m1,S,W,Y,Δ];ring);have bu:k1*Y-k2*W=b*Δ:=(by simp only [k1,k2,W,Y,Δ];ring);have b0:∀ (K1 K2 L1 L2 M1 M2:Cpx),((J*K1)*b+α*((-J/2)*M1))*(2*β*(-J*L2)*b^2+2*β^2*b*((-J/2)*M2)+2*α*(J*K2)*(2+14*b^4)+56*α^2*b^3*((-J/2)*M2))-(2*β*(-J*L1)*b^2+2*β^2*b*((-J/2)*M1)+2*α*(J*K1)*(2+14*b^4)+56*α^2*b^3*((-J/2)*M1))*((J*K2)*b+α*((-J/2)*M2))=J^2*((K1*M2-K2*M1)*(-β^2*b^2+2*α^2-14*α^2*b^4)+(L1*M2-L2*M1)*(-(α*β*b^2))+(K1*L2-K2*L1)*(-2*β*b^3)):=fun _ _ _ _ _ _=>(by ring);have bj:∀ (K1 K2 L1 L2 M1 M2:Cpx),(4*b*(2*b^2-1)*((-J/2)*M1)+4*α^3*(J*K1)*(1+2*b^2)+4*α^4*b*((-J/2)*M1))*((-J*L2)*b+β*((-J/2)*M2))-((-J*L1)*b+β*((-J/2)*M1))*(4*b*(2*b^2-1)*((-J/2)*M2)+4*α^3*(J*K2)*(1+2*b^2)+4*α^4*b*((-J/2)*M2))=J^2*((K1*M2-K2*M1)*(-2*α^3*β*(1+2*b^2))+(L1*M2-L2*M1)*(-2*b^2*(2*b^2-1)-2*α^4*b^2)+(K1*L2-K2*L1)*(-4*α^3*b*(1+2*b^2))):=fun _ _ _ _ _ _=>(by ring);have av:∀ (A B Z D:Cpx),A*B=1-Z^2->(-A*D)*(-B^2*Z^2+2*A^2-14*A^2*Z^4)+(-B*D)*(-(A*B*Z^2))+(Z*D)*(-2*B*Z^3)+((-A*D)*(-2*A^3*B*(1+2*Z^2))+(-B*D)*(-2*Z^2*(2*Z^2-1)-2*A^4*Z^2)+(Z*D)*(-4*A^3*Z*(1+2*Z^2)))=0:=fun A B Z D h=>(by linear_combination 2*D*(B*Z^2+A^3*(1+3*Z^2))*h);rw[b0 k1 k2 W Y m1 S,bj k1 k2 W Y m1 S,bi,b1,bu,←mul_add,av α β b Δ hαβ,mul_zero]
  exact Q
 have H:∀w:Fin 3->Cpx,z 0*w 0+z 1*w 1+z 2*w 2=0 ->w=![z 1*(z 1*w 0-z 0*w 1)-z 2*(z 0*w 2-z 2*w 0),z 2*(z 2*w 1-z 1*w 2)-z 0*(z 1*w 0-z 0*w 1),z 0*(z 0*w 2-z 2*w 0)-z 1*(z 2*w 1-z 1*w 2)]:=by
  intro w hw;ext k
  fin_cases k
  · dsimp;linear_combination -w 0*hz+z 0*hw
  · dsimp;linear_combination -w 1*hz+z 1*hw
  · dsimp;linear_combination -w 2*hz+z 2*hw
 rw[H u hu,H v hv];exact G _ _ _ _ _ _
lemma jF (x y:Fin 3->Rl)
   (hx:x 0^2+x 1^2+x 2^2=1)
   (hy:y 0^2+y 1^2+y 2^2=1)
   (h:dh (fun k=>(x k:Cpx))=dh (fun k=>(y k:Cpx))) :
   y=x∨y=-x:=by
 have H:=ap h 0;have h1:=ap h 1;have h2:=ap h 2;have h3:=ap h 3;simp only [dh,cons_val_zero,cons_val_one,cons_val] at H h1 h2 h3
 by_cases c:x 1=0
 · have a1:((y 0:Cpx)+Complex.I*y 2)*y 1=0:=by rw[←H,c];simp
   have av:((x 0:Cpx)+Complex.I*x 2)^2*2≠0:=by
     intro L
     have hα:(x 0:Cpx)+Complex.I*x 2=0:=by
       rcases mul_eq_zero.mp L with i|P
       · exact eq_zero_of_pow_eq_zero i
       · norm_num at P
     have D:x 0=0:=(by simpa using am Complex.re hα);have B:x 2=0:=(by simpa using am Complex.im hα);nlinarith
   have e:y 1=0:=by
     rcases mul_eq_zero.mp a1 with hαy|hby'
     · exfalso;have w:y 0=0:=(by simpa using am Complex.re hαy);have A:y 2=0:=(by simpa using am Complex.im hαy);have h1':((x 0:Cpx)+Complex.I*x 2)^2*2=0:=(by simpa[c,w,A] using h1);exact av h1'
     · exact Complex.ofReal_eq_zero.mp hby'
   have i:((x 0:Cpx)+Complex.I*x 2)^2=((y 0:Cpx)+Complex.I*y 2)^2:=by have h1':((x 0:Cpx)+Complex.I*x 2)^2*2 =((y 0:Cpx)+Complex.I*y 2)^2*2:=(by simpa[c,e] using h1);exact mul_right_cancel₀ (by norm_num:(2:Cpx)≠0) h1'
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with heq|j
   · left;ext k
     fin_cases k
     · simpa using(am Complex.re heq).symm
     · simp[c,e]
     · simpa using(am Complex.im heq).symm
   · right;ext k
     fin_cases k
     · have:=am Complex.re j;simp at this ⊢;linarith
     · simp[c,e]
     · have:=am Complex.im j;simp at this ⊢;linarith
 · by_cases hαx:(x 0:Cpx)+Complex.I*x 2=0
   · have D:x 0=0:=(by simpa using am Complex.re hαx);have B:x 2=0:=(by simpa using am Complex.im hαx);have q:((y 0:Cpx)+Complex.I*y 2)*y 1=0:=by simpa[hαx] using H.symm
     have hαy:(y 0:Cpx)+Complex.I*y 2=0:=by
       rcases mul_eq_zero.mp q with hαy|e
       · exact hαy
       · have hby':y 1=0:=Complex.ofReal_eq_zero.mp e;have h1':(0:Cpx)=((y 0:Cpx)+Complex.I*y 2)^2*2:=(by simpa[D,B,hby'] using h1);rcases mul_eq_zero.mp h1'.symm with i|P
         · exact eq_zero_of_pow_eq_zero i
         · norm_num at P
     have w:y 0=0:=(by simpa using am Complex.re hαy);have A:y 2=0:=(by simpa using am Complex.im hαy);have i:y 1^2=x 1^2:=(by nlinarith);rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with heq|j
     · left;ext k;fin_cases k<;>simp[D,B,w,A,heq]
     · right;ext k;fin_cases k<;>simp[D,B,w,A,j]
   · have G:((x 0:Cpx)+Complex.I*x 2)*x 1≠0 :=fx hαx (Complex.ofReal_ne_zero.mpr c);have q:((y 0:Cpx)+Complex.I*y 2)*y 1≠0:=H ▸ G;have e:y 1≠0:=fun W=>q (by simp[W]);let l:Cpx:=((x 0:Cpx)+Complex.I*x 2)*x 1;have u:l*(((x 0:Cpx)-Complex.I*x 2)*x 1) =((x 1^2*(1-x 1^2):Rl):Cpx):=by have a3:x 0^2+x 2^2=1-x 1^2:=(by linarith);apply Complex.ext<;>simp[l,sq]<;>nlinarith
     have v:l*(((x 0:Cpx)-Complex.I*x 2)*x 1) =((y 1^2*(1-y 1^2):Rl):Cpx):=by have ba:y 0^2+y 2^2=1-y 1^2:=(by linarith);have h0':l=((y 0:Cpx)+Complex.I*y 2)*y 1:=H;rw[h0',h3];apply Complex.ext<;>simp[sq]<;>nlinarith
     have O :
         (2*(x 1:Cpx)^2*((x 1:Cpx)^2-1) +((x 0:Cpx)+Complex.I*x 2)^4*(1+2*(x 1:Cpx)^2)) +2*(l*(((x 0:Cpx)-Complex.I*x 2)*x 1)) =
         ((x 0:Cpx)+Complex.I*x 2)^4*(1+2*(x 1:Cpx)^2):=by
       rw[u];push_cast;ring
     have K :
         (2*(y 1:Cpx)^2*((y 1:Cpx)^2-1) +((y 0:Cpx)+Complex.I*y 2)^4*(1+2*(y 1:Cpx)^2)) +2*(l*(((x 0:Cpx)-Complex.I*x 2)*x 1)) =
         ((y 0:Cpx)+Complex.I*y 2)^4*(1+2*(y 1:Cpx)^2):=by
       rw[v];push_cast;ring
     have Q :
         ((x 0:Cpx)+Complex.I*x 2)^4*(1+2*(x 1:Cpx)^2) =
         ((y 0:Cpx)+Complex.I*y 2)^4*(1+2*(y 1:Cpx)^2):=by
       rw[←O,h2,K]
     have Y :
         l^4*((1+2*(x 1:Cpx)^2)*(y 1:Cpx)^4) =
         l^4*((1+2*(y 1:Cpx)^2)*(x 1:Cpx)^4):=by
       have h0':l=((y 0:Cpx)+Complex.I*y 2)*y 1:=H
       calc l^4*((1+2*(x 1:Cpx)^2)*(y 1:Cpx)^4)
           = ((x 0:Cpx)+Complex.I*x 2)^4*(1+2*(x 1:Cpx)^2) *
              ((x 1:Cpx)^4*(y 1:Cpx)^4):=by simp only [l];ring
         _=((y 0:Cpx)+Complex.I*y 2)^4*(1+2*(y 1:Cpx)^2) *((x 1:Cpx)^4*(y 1:Cpx)^4):=by rw[Q]
         _=(((y 0:Cpx)+Complex.I*y 2)*y 1)^4 *((1+2*(y 1:Cpx)^2)*(x 1:Cpx)^4):=by ring
         _=l^4*((1+2*(y 1:Cpx)^2)*(x 1:Cpx)^4):=by rw[←h0']
     have hrat':=mul_left_cancel₀ (pow_ne_zero 4 G) Y;have a0:(1+2*x 1^2)*y 1^4=(1+2*y 1^2)*x 1^4:=(by exact_mod_cast hrat');have bc:0< x 1^2:=sq_pos_of_ne_zero c;have a2:0< y 1^2:=sq_pos_of_ne_zero e
     have S:y 1^2=x 1^2:=by
       have Z:(y 1^2-x 1^2) *(y 1^2+x 1^2+2*x 1^2*y 1^2)=0:=(by linarith);rcases mul_eq_zero.mp Z with hd|hs
       · linarith
       · exfalso;nlinarith
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp S with F|o
     · left;have hαeq:(y 0:Cpx)+Complex.I*y 2=(x 0:Cpx)+Complex.I*x 2 :=mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr c) (by simpa[F] using H.symm);ext k;fin_cases k
       · simpa using am Complex.re hαeq
       · exact F
       · simpa using am Complex.im hαeq
     · right
       have hαeq:(y 0:Cpx)+Complex.I*y 2=-((x 0:Cpx)+Complex.I*x 2):=by
         apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr c)
         have:((y 0:Cpx)+Complex.I*y 2)*(-(x 1:Cpx)) =((x 0:Cpx)+Complex.I*x 2)*(x 1:Cpx):=by simpa[o] using H.symm
         linear_combination -this
       ext k;fin_cases k
       · simpa using am Complex.re hαeq
       · exact o
       · simpa using am Complex.im hαeq
lemma jo (x:Fin 3->Rl) (w:Fin 3->Cpx)
   (O:x 0^2+x 1^2+x 2^2=1)
   (K:(x 0:Cpx)*w 0+(x 1:Cpx)*w 1+(x 2:Cpx)*w 2=0)
   (e:dJ (fun k=>(x k:Cpx)) w=0) :
   w=0:=by
 have u:=ap e 0;have F:=ap e 1;have B:=ap e 2;have A:=ap e 3;simp only [dJ,cons_val_zero,cons_val_one,cons_val,Pi.zero_apply] at u F B A;set α:Cpx:=(x 0:Cpx)+Complex.I*x 2;set β:Cpx:=(x 0:Cpx)-Complex.I*x 2;set dα:Cpx:=w 0+Complex.I*w 2;set dβ:Cpx:=w 0-Complex.I*w 2;set b:Cpx:=(x 1:Cpx)
 have hαβ:α*β=1-b^2:=by
   have:x 0^2+x 2^2=1-x 1^2:=by linarith
   apply Complex.ext<;>simp[α,β,b,sq]<;>linarith
 have l:α*dβ+β*dα+2*b*w 1=0:=by
   have L:(Complex.I:Cpx)^2=-1:=I_sq
   calc α*dβ+β*dα+2*b*w 1
      = 2*((x 0:Cpx)*w 0+b*w 1+(x 2:Cpx)*w 2) -2*(x 2:Cpx)*w 2*((Complex.I:Cpx)^2+1):=by dsimp only [α,β,dα,dβ,b];ring
     _=0:=by rw[K,L];ring
 suffices hall:dα=0∧dβ=0∧w 1=0 by
   rcases hall with⟨eα,eβ,c⟩
   have G:w 0=0:=by
     have:(2:Cpx)*w 0=dα+dβ:=by simp[dα,dβ];ring
     rw[eα,eβ,add_zero] at this;exact(mul_eq_zero.mp this).resolve_left (by norm_num)
   have H:w 2=0:=by
     have:(2:Cpx)*Complex.I*w 2=dα-dβ:=by simp[dα,dβ];ring
     rw[eα,eβ,sub_self] at this;exact(mul_eq_zero.mp this).resolve_left (fx (by norm_num) Complex.I_ne_zero)
   ext k;fin_cases k<;>assumption
 by_cases y:x 1=0
 · have o:b=0:=by simp[b,y]
   have hαne:α≠0:=by
     intro hα0
     have:α*β=0:=by simp[hα0]
     rw[hαβ,o] at this;norm_num at this
   have c:w 1=0:=(mul_eq_zero.mp (by simpa[o] using u)).resolve_left hαne
   have eα:dα=0:=by
     have:4*α*dα=0:=by linear_combination (by simpa[o] using F:2*α*dα*2=0)
     exact(mul_eq_zero.mp this).resolve_left (fx (by norm_num) hαne)
   have eβ:dβ=0 :=(mul_eq_zero.mp (by simpa[o,c,eα] using l)).resolve_left hαne;exact⟨eα,eβ,c⟩
 · have i:b≠0:=Complex.ofReal_ne_zero.mpr y
   have q:2*(2*b^2-1)*w 1=0:=by
     calc 2*(2*b^2-1)*w 1
         = b*(α*dβ+β*dα+2*b*w 1)-α*(dβ*b+β*w 1) -β*(dα*b+α*w 1)+2*w 1*(α*β-(1-b^2)):=by ring
      _=0:=by rw[l,A,u,hαβ];ring
   by_cases v:2*x 1^2=1
   · have j:2*b^2=1:=by have h':=am Complex.ofReal v;push_cast at h';exact h'
     have hαne:α≠0:=by
      intro hα0
      have:2*(α*β)=0:=by simp[hα0]
      rw[hαβ] at this
      have:(1:Cpx)=0:=by linear_combination this+j
      exact one_ne_zero this
     have hz2':-6*α^4*w 1=0:=by
      calc -6*α^4*w 1
           = b*(4*b*(2*b^2-1)*w 1+4*α^3*dα*(1+2*b^2) +4*α^4*b*w 1)-4*α^3*(1+2*b^2)*(dα*b+α*w 1) -(4*b^2*w 1-2*α^4*w 1)*(2*b^2-1):=by ring
         _=0:=by rw[B,u,j];ring
     have c:w 1=0 :=(mul_eq_zero.mp hz2').resolve_left (fx (by norm_num) (pow_ne_zero 4 hαne));have eα:dα=0:=(mul_eq_zero.mp (by simpa[c] using u)).resolve_right i;have eβ:dβ=0:=(mul_eq_zero.mp (by simpa[c] using A)).resolve_right i;exact⟨eα,eβ,c⟩
   · have j:2*b^2-1≠0:=by
      intro D;apply v
      have:2*x 1^2-1=0:=by simp only [b] at D;exact_mod_cast D
      linarith
     have c:w 1=0 :=(mul_eq_zero.mp q).resolve_left (fx (by norm_num) j);have eα:dα=0:=(mul_eq_zero.mp (by simpa[c] using u)).resolve_right i;have eβ:dβ=0:=(mul_eq_zero.mp (by simpa[c] using A)).resolve_right i;exact⟨eα,eβ,c⟩
end kT
namespace kU
open kT
abbrev cv:=(Fin 3->Rl)×(Fin 3->Rl)
def bK (u v:Fin 3->Rl):Rl:=u 0*v 0+u 1*v 1+u 2*v 2
abbrev dD (r:Rl):Type :=
 {p:cv // bK p.1 p.1=1∧bK p.1 p.2=0∧bK p.2 p.2< r^2}
abbrev cZ (r:Rl):Type :=
 {p:cv // bK p.1 p.1=1∧bK p.1 p.2=0∧bK p.2 p.2≤r^2}
private instance (r:Rl):ai (dD r):=inferInstanceAs (ai (Subtype _))
private instance (r:Rl):ai (cZ r) :=inferInstanceAs (ai (Subtype _))
def bU (r:Rl):Setoid (dD r) where
  r p q:=q.1=p.1∨q.1=-p.1
  iseqv :=
    { refl := fun _ => ce rfl
      symm:=fun h=>h.elim (fun e=>ce e.symm) (fun e=>cy (by rw[e,neg_neg]))
      trans:=fun i j=>by
        rcases i with e1|e1<;>rcases j with c|c
        · exact ce (c.trans e1)
        · exact cy (c.trans (am Neg.neg e1))
        · exact cy (c.trans e1)
        · exact ce (by rw[c,e1,neg_neg])}
def c6 (r:Rl):Setoid (cZ r) where
  r p q:=q.1=p.1∨q.1=-p.1
  iseqv :=
    { refl := fun _ => ce rfl
      symm:=fun h=>h.elim (fun e=>ce e.symm) (fun e=>cy (by rw[e,neg_neg]))
      trans:=fun i j=>by
        rcases i with e1|e1<;>rcases j with c|c
        · exact ce (c.trans e1)
        · exact cy (c.trans (am Neg.neg e1))
        · exact cy (c.trans e1)
        · exact ce (by rw[c,e1,neg_neg])}
def kw (r:Rl):Type:=Quotient (bU r)
def ij (r:Rl):Type:=Quotient (c6 r)
private instance (r:Rl):ai (kw r):=inferInstanceAs (ai (Quotient _))
private instance (r:Rl):ai (ij r) :=inferInstanceAs (ai (Quotient _))
def dB:Fin 3->Fin 3|0=>1|1=>2|2=>0
def dA:Fin 3->Fin 3|0=>2|1=>0|2=>1
def eF (r:Rl) (c:Fin 3):Set (kw r) :=lift (fun p:dD r=>p.1.1 c≠0)
  (fun a b h=>propext <| by
   rcases h with e|e
   · rw[am (fun q:cv=>q.1 c) e]
   · rw[am (fun q:cv=>q.1 c) e];simp)
lemma d2 (r:Rl) (c:Fin 3):IsOpen (eF r c):=by change IsOpen (Quotient.mk (bU r) ⁻¹' eF r c);exact isOpen_ne.preimage ((af c).comp (cJ ac))
def cG (r:Rl):Set (E 4) :=
 {v|v 0^2+v 1^2<1 ∧
  v 2^2+v 3^2+(v 0*v 2+v 1*v 3)^2/(1-v 0^2-v 1^2)< r^2}
lemma cq (r:Rl):IsOpen (cG r):=by
 have c:∀i:Fin 4,ak (fun v:E 4=>v i) :=fun i=>(af i).comp (PiLp.continuous_ofLp 2 _);let U1:Set (E 4) := {v|v 0^2+v 1^2<1};have e:IsOpen U1:=bV (((c 0).pow 2).add ((c 1).pow 2)) ag;let g:E 4->Rl:=fun v =>v 2^2+v 3^2+(v 0*v 2+v 1*v 3)^2/(1-v 0^2-v 1^2)
 have j:ContinuousOn g U1:=by
  refine((((c 2).pow 2).add ((c 3).pow 2)).continuousOn).add ?_
  refine ContinuousOn.div ((((c 0).mul (c 2)).add ((c 1).mul (c 3))).pow 2).continuousOn
   ((aO ((c 0).pow 2)).sub ((c 1).pow 2)).continuousOn ?_
  intro v h;change v 0^2+v 1^2<1 at h;linarith
 have heq:cG r=U1∩g ⁻¹' Set.Iio (r^2):=rfl;exact j.isOpen_inter_preimage e isOpen_Iio
def aE (c:Fin 3) (p:cv):E 4 :=
 let s:Rl:=if 0< p.1 c then 1 else -1
 toLp 2 ![s*p.1 (dB c),s*p.1 (dA c),s*p.2 (dB c),s*p.2 (dA c)]
lemma jZ (c:Fin 3) (p:cv) (h:p.1 c≠0) :
   aE c (-p)=aE c p:=by
 ext k;change (aE c (-p)).ofLp k=(aE c p).ofLp k;rcases lt_or_gt_of_ne h with e|i
 · have l:¬(0< p.1 c):=not_lt.mpr (aT e);have j:0 < -p.1 c:=by linarith
   fin_cases k<;>(dsimp [aE];rw[bn j,aR l];ring)
 · have j:¬(0 < -p.1 c):=by linarith
   fin_cases k<;>(dsimp [aE];rw[aR j,bn i];ring)
def d3 (r:Rl) (c:Fin 3):kw r->E 4 :=lift (fun p:dD r=>if p.1.1 c=0 then 0 else aE c p.1)
  (fun a b h=>by
   rcases h with e|e
   · simp[e]
   · have i:b.1.1 c=0↔a.1.1 c=0:=by rw[am (fun q:cv=>q.1 c) e];exact neg_eq_zero
     by_cases j:a.1.1 c=0
     · rw[bn j,bn (i.mpr j)]
     · rw[aR j,aR (mt i.mp j),e,jZ c a.1 j])
def aw (e:Fin 3) (v:E 4):cv :=
 let c:Rl:=√(1-v 0^2-v 1^2);let d:Rl:=-(v 0*v 2+v 1*v 3)/c
 match e with
 | 0=>(![c,v 0,v 1],![d,v 2,v 3])
 | 1=>(![v 1,c,v 0],![v 3,d,v 2])
 | 2=>(![v 0,v 1,c],![v 2,v 3,d])
lemma bY (i:Fin 3) {v:E 4} (l:v 0^2+v 1^2<1) :
  let p:=aw i v
  0< p.1 i∧bK p.1 p.1=1∧bK p.1 p.2=0 ∧bK p.2 p.2=v 2^2+v 3^2 +(v 0*v 2+v 1*v 3)^2/(1-v 0^2-v 1^2):=by
 have h:0<1-v 0^2-v 1^2:=(by linarith);have c:0<√(1-v 0^2-v 1^2):=bo h;have j:√(1-v 0^2-v 1^2)≠0:=bG c;have e:√(1-v 0^2-v 1^2)^2=1-v 0^2-v 1^2 :=sq_sqrt (aT h)
 fin_cases i <;>
  refine⟨c,?_,?_,?_⟩ <;>
  dsimp [aw,bK]
 all_goals first
  | linarith[e]
  | (rw[f3 _ j];ring)
  | (simp_rw[←sq];rw[fG,e];ring)
lemma cl (j:Fin 3) :
  ContDiffOn Rl ∞ (aw j) {v:E 4|v 0^2+v 1^2<1}:=by
 let U1:Set (E 4) := {v|v 0^2+v 1^2<1};have c:∀i:Fin 4,ContDiffOn Rl ∞ (fun v:E 4=>v i) U1:=fun i =>((EuclideanSpace.proj i:E 4 →L[Rl] Rl).contDiff).contDiffOn;have h:ContDiffOn Rl ∞ (fun v:E 4=>1-v 0^2-v 1^2) U1 :=(contDiffOn_const.sub ((c 0).pow 2)).sub ((c 1).pow 2)
 have e:ContDiffOn Rl ∞ (fun v:E 4=>√(1-v 0^2-v 1^2)) U1:=fun v l =>
  (jh (by change v 0^2+v 1^2<1 at l;linarith)).comp_contDiffWithinAt
   v (h v l)
 have u:ContDiffOn Rl ∞
   (fun v:E 4=>-(v 0*v 2+v 1*v 3)/√(1-v 0^2-v 1^2)) U1 :=
  ((((c 0).mul (c 2)).add ((c 1).mul (c 3))).neg).div e fun v l =>
   bG (bo (by change v 0^2+v 1^2<1 at l;linarith))
 have o:=c 0;have q:=c 1;have y:=c 2;have w:=c 3
 fin_cases j <;>
  exact ContDiffOn.prodMk
   (contDiffOn_pi.mpr fun k=>by fin_cases k<;>dsimp [aw]<;>assumption)
   (contDiffOn_pi.mpr fun k=>by fin_cases k<;>dsimp [aw]<;>assumption)
def eP {r:Rl} (h:0< r) (c:Fin 3) (v:E 4):kw r:=by
 classical exact if hv:v∈cG r then
  have e:=bY c hv.1
  Quotient.mk _ ⟨aw c v,e.2.1,e.2.2.1,by linarith[e.2.2.2,hv.2]⟩
 else
  Quotient.mk _ ⟨(![1,0,0],0),by simp[bK],by simp[bK],by simp[bK];exact cS h⟩
lemma iJ (c:Fin 3) {v:E 4} (h:v 0^2+v 1^2<1) :
  aE c (aw c v)=v:=by
 have e:0<√(1-v 0^2-v 1^2):=bo (by linarith);ext k;fin_cases c<;>fin_cases k<;>simp[aE,aw,dB,dA,e]
lemma cP (c:Fin 3) (p:cv) :
 let s:Rl:=if 0< p.1 c then 1 else -1
 aE c p 0=s*p.1 (dB c) ∧
 aE c p 1=s*p.1 (dA c) ∧
 aE c p 2=s*p.2 (dB c) ∧
 aE c p 3=s*p.2 (dA c):=⟨rfl,rfl,rfl,rfl⟩
lemma cH (c:Fin 3) {p:cv}
   (D:bK p.1 p.1=1) (q:bK p.1 p.2=0) (w:p.1 c≠0) :
   aw c (aE c p)=p∨aw c (aE c p)=-p:=by
 set s:Rl:=if 0< p.1 c then 1 else -1;have y:s^2=1:=by dsimp [s];split_ifs<;>norm_num
 have u:0< s*p.1 c:=by
   dsimp [s];split_ifs with h
   · simpa using h
   · have:p.1 c<0:=a4 (not_lt.mp h) w;linarith
 have heq:aw c (aE c p)=(s•p.1,s•p.2):=by
   have A:√(1-(aE c p) 0^2-(aE c p) 1^2) =s*p.1 c:=by
     have F:1-(aE c p) 0^2-(aE c p) 1^2=(s*p.1 c)^2:=by
       have v:(s*p.1 0)^2+(s*p.1 1)^2+(s*p.1 2)^2=1:=by
         dsimp [bK] at D;calc _=s^2*(p.1 0^2+p.1 1^2+p.1 2^2):=by ring
          _=1:=by rw[y];simp_rw[sq];rw[D,one_mul]
       obtain⟨e,i,_,_⟩:=cP c p;rw[e,i];fin_cases c<;>(dsimp [s,dB,dA] at v ⊢;linarith)
     rw[F,sqrt_sq (aT u)]
   have B:-((aE c p) 0*(aE c p) 2 +(aE c p) 1*(aE c p) 3)/(s*p.1 c)=s*p.2 c:=by have hne':s*p.1 c≠0:=bG u;rw[div_eq_iff hne'];have o:(s*p.1 0)*(s*p.2 0)+(s*p.1 1)*(s*p.2 1)+(s*p.1 2)*(s*p.2 2)=0:=(by dsimp [bK] at q;linear_combination s^2*q);obtain⟨e,i,l,j⟩:=cP c p;rw[e,i,l,j];fin_cases c<;>(dsimp [s,dB,dA] at o ⊢;linarith)
   obtain⟨e,i,l,j⟩:=cP c p
   fin_cases c <;>
     (dsimp only [zero_eta,mk_one,reduceFinMk,isValue,dB,dA] at e i l j A B ⊢;
      refine b4 (funext fun k=>?_) (funext fun k=>?_);
      · fin_cases k<;>(dsimp [aw];first|exact A|exact e|exact i)
      · fin_cases k<;>(dsimp [aw];first|exact l|exact j|(rw[A];exact B)))
 rw[heq];dsimp [s];split_ifs
 · left;simp
 · right;ext k<;>simp
lemma cf {r:Rl} (h:0< r) (c:Fin 3) {v:E 4} (e:v∈cG r) :
 eP h c v=Quotient.mk (bU r)
  ⟨aw c v,(bY c e.1).2.1,(bY c e.1).2.2.1,
   by rw[(bY c e.1).2.2.2];exact e.2⟩:=bC e
def aF {r:Rl} (K:0< r) (c:Fin 3) :
    OpenPartialHomeomorph (kw r) (E 4) where
  toFun:=d3 r c
  invFun:=eP K c
  source:=eF r c
  target:=cG r
  map_source':=by
    refine Quotient.ind fun p (i:p.1.1 c≠0)=>?_;have G:d3 r c (Quotient.mk _ p)=aE c p.1:=aR i;rw[G];set s:Rl:=if 0< p.1.1 c then 1 else -1;have D:s^2=1:=by dsimp [s];split_ifs<;>norm_num
    have a0:0<(s*p.1.1 c)^2:=sq_pos_of_ne_zero (fx
      (by dsimp [s];split_ifs<;>norm_num) i)
    have h1:(aE c p.1) 0^2+(aE c p.1) 1^2 =1-(s*p.1.1 c)^2:=by
      have O:=p.2.1;dsimp [bK] at O
      have B:(s*p.1.1 0)^2+(s*p.1.1 1)^2+(s*p.1.1 2)^2=1:=by
        calc _=s^2*(p.1.1 0^2+p.1.1 1^2+p.1.1 2^2):=by ring
          _=1:=by rw[D];simp_rw[sq];rw[O,one_mul]
      obtain⟨F,A,_,_⟩:=cP c p.1;rw[F,A];fin_cases c<;>(dsimp [s,dB,dA] at B ⊢;linarith)
    have e:(aE c p.1) 0^2+(aE c p.1) 1^2<1:=(by linarith);refine⟨e,?_⟩;have Y:=(bY c e).2.2.2;rw[←Y];rcases cH c p.2.1 p.2.2.1 i with H|H
    · rw[H];exact p.2.2.2
    · rw[H]
      have:bK (-p.1).2 (-p.1).2=bK p.1.2 p.1.2:=by change bK (-p.1.2) (-p.1.2)=_;dsimp [bK];ring
      rw[this];exact p.2.2.2
  map_target' v y:=by rw[cf K c y];exact bG (bY c y.1).1
  left_inv':=by
    refine Quotient.ind fun p (i:p.1.1 c≠0)=>?_;have G:d3 r c (Quotient.mk _ p)=aE c p.1:=aR i
    have L:aE c p.1∈cG r:=by
      set s:Rl:=if 0< p.1.1 c then 1 else -1;have D:s^2=1:=by dsimp [s];split_ifs<;>norm_num
      have a0:0<(s*p.1.1 c)^2:=sq_pos_of_ne_zero (fx
        (by dsimp [s];split_ifs<;>norm_num) i)
      have h1:(aE c p.1) 0^2+(aE c p.1) 1^2 =1-(s*p.1.1 c)^2:=by
        have O:=p.2.1;dsimp [bK] at O
        have B:(s*p.1.1 0)^2+(s*p.1.1 1)^2+(s*p.1.1 2)^2=1:=by
          calc _=s^2*(p.1.1 0^2+p.1.1 1^2+p.1.1 2^2):=by ring
            _=1:=by rw[D];simp_rw[sq];rw[O,one_mul]
        obtain⟨F,A,_,_⟩:=cP c p.1;rw[F,A];fin_cases c<;>(dsimp [s,dB,dA] at B ⊢;linarith)
      have e:(aE c p.1) 0^2+(aE c p.1) 1^2<1:=(by linarith);refine⟨e,?_⟩;rw[←(bY c e).2.2.2];rcases cH c p.2.1 p.2.2.1 i with H|H
      · rw[H];exact p.2.2.2
      · rw[H];convert p.2.2.2 using 1;dsimp [bK];ring
    change eP K c (d3 r c (Quotient.mk _ p))=_;rw[G,cf K c L];apply sound;exact(bU r).symm (cH c p.2.1 p.2.2.1 i)
  right_inv' v y:=by rw[cf K c y];have i:=bG (bY c y.1).1;change (if(aw c v).1 c=0 then 0 else aE c (aw c v))=v;rw[aR i,iJ c y.1]
  open_source:=d2 r c
  open_target:=cq r
  continuousOn_toFun:=by
    rw[continuousOn_open_iff (d2 r c)];intro W hW;change IsOpen (Quotient.mk (bU r) ⁻¹' (eF r c∩d3 r c ⁻¹' W));let U:Set (dD r) := {p|p.1.1 c≠0};let Up:Set (dD r) := {p|0< p.1.1 c};let Un:Set (dD r) := {p|p.1.1 c<0}
    have P:IsOpen Up:=bV ag
      ((af c).comp (cJ ac))
    have Z:IsOpen Un:=bV
      ((af c).comp (cJ (ac:ak (bZ:dD r->cv)))) ag
    have w:∀j,ak (fun p:dD r=>p.1.1 j):=fun j=>(af j).comp (cJ ac);have u:∀j,ak (fun p:dD r=>p.1.2 j):=fun j=>(af j).comp (ia ac);have av:ak (fun p:dD r=>(toLp 2 ![p.1.1 (dB c),p.1.1 (dA c),p.1.2 (dB c),p.1.2 (dA c)]:E 4)):=(PiLp.continuous_toLp 2 _).comp (an fun k=>by fin_cases k;exact w _;exact w _;exact u _;exact u _)
    have a1:ak (fun p:dD r=>(toLp 2 ![-p.1.1 (dB c),-p.1.1 (dA c),-p.1.2 (dB c),-p.1.2 (dA c)]:E 4)):=(PiLp.continuous_toLp 2 _).comp (an fun k=>by fin_cases k;exact(w _).neg;exact(w _).neg;exact(u _).neg;exact(u _).neg)
    have q:ContinuousOn (fun p:dD r=>d3 r c (Quotient.mk _ p)) Up :=av.continuousOn.congr fun p (i:0< p.1.1 c)=>by
        change (if p.1.1 c=0 then 0 else aE c p.1)=_;rw[aR (bG i)];ext k;fin_cases k<;>simp[aE,i]
    have o:ContinuousOn (fun p:dD r=>d3 r c (Quotient.mk _ p)) Un :=a1.continuousOn.congr fun p (i:p.1.1 c<0)=>by
        have Q:¬(0< p.1.1 c):=not_lt.mpr (aT i);change (if p.1.1 c=0 then 0 else aE c p.1)=_;rw[aR (ne_of_lt i)];ext k;fin_cases k<;>simp[aE,Q]
    have l:Quotient.mk (bU r) ⁻¹' (eF r c∩d3 r c ⁻¹' W) =(Up∩(fun p=>d3 r c (Quotient.mk _ p)) ⁻¹' W) ∪
          (Un∩(fun p=>d3 r c (Quotient.mk _ p)) ⁻¹' W):=by
      ext p;change (p.1.1 c≠0∧d3 r c (Quotient.mk _ p)∈W) ↔(0< p.1.1 c∧d3 r c (Quotient.mk _ p)∈W) ∨(p.1.1 c<0∧d3 r c (Quotient.mk _ p)∈W);constructor
      · rintro ⟨hne,hw⟩
        rcases lt_or_gt_of_ne hne with h|h
        · exact cy ⟨h,hw⟩
        · exact ce ⟨h,hw⟩
      · rintro (⟨h,hw⟩|⟨h,hw⟩)
        · exact⟨bG h,hw⟩
        · exact⟨ne_of_lt h,hw⟩
    rw[l];exact(q.isOpen_inter_preimage P hW).union (o.isOpen_inter_preimage Z hW)
  continuousOn_invFun:=by
    have S:ContinuousOn (aw c) (cG r) :=(cl c).continuousOn.mono fun v y=>y.1;rw[continuousOn_iff_continuous_domRestrict]
    have l:ak (fun v:(cG r:Set (E 4)) =>(⟨aw c v.1,(bY c v.2.1).2.1,(bY c v.2.1).2.2.1,
          by linarith[(bY c v.2.1).2.2.2,v.2.2]⟩:dD r)) :=
      ae (S.comp_continuous ac fun v=>v.2) _
    exact((gk (s:=bU r)).comp l).congr fun v =>(cf K c v.2).symm
def eT (r:Rl):kw r->Fin 3 :=lift
  (fun p:dD r=>if p.1.1 0≠0 then 0 else if p.1.1 1≠0 then 1 else 2)
  (fun a b h=>by
   have heq:∀i:Fin 3,b.1.1 i=0↔a.1.1 i=0:=fun i=>by
    rcases h with e|e
    · rw[am (fun q:cv=>q.1 i) e]
    · rw[am (fun q:cv=>q.1 i) e];exact neg_eq_zero
   simp only [ne_eq,heq])
lemma kt (r:Rl) (x:kw r):x∈eF r (eT r x):=by
 refine inductionOn x fun p=>?_;change p.1.1 (if p.1.1 0≠0 then 0 else if p.1.1 1≠0 then 1 else 2)≠0
 by_cases e:p.1.1 0≠0
 · rw[bn e];exact e
 · rw[aR e];push Not at e
   by_cases c:p.1.1 1≠0
   · rw[bn c];exact c
   · rw[aR c];push Not at c;intro h;have:=p.2.1;simp[bK,e,c,h] at this
lemma dX (j:Fin 3) :
   ContDiffOn Rl ∞ (aE j) {p:cv|p.1 j≠0}:=by
 intro p (u:p.1 j≠0)
 have e:∀s:Rl,ContDiff Rl ∞ (fun q:cv =>(toLp 2 ![s*q.1 (dB j),s*q.1 (dA j),s*q.2 (dB j),s*q.2 (dA j)]:E 4)):=fun s=>by
   rw[contDiff_euclidean];intro k;fin_cases k
   · exact contDiff_const.mul ((b5 Rl Rl (dB j)).comp iX)
   · exact contDiff_const.mul ((b5 Rl Rl (dA j)).comp iX)
   · exact contDiff_const.mul ((b5 Rl Rl (dB j)).comp es)
   · exact contDiff_const.mul ((b5 Rl Rl (dA j)).comp es)
 rcases lt_or_gt_of_ne u with h|i
 · have c:{q:cv|q.1 j<0}∈nhds p :=
     (bV ((af j).comp az) ag).mem_nhds h
   refine(((e (-1)).contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [c] with q (o:q.1 j<0)
   have l:¬(0< q.1 j):=not_lt.mpr (aT o);ext k;fin_cases k<;>simp[aE,l]
 · have c:{q:cv|0< q.1 j}∈nhds p :=
     (bV ag ((af j).comp az)).mem_nhds i
   refine(((e 1).contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [c] with q (o:0< q.1 j)
   ext k;fin_cases k<;>simp[aE,o]
structure iQ where
  val:Rl
  pos:0< val
abbrev eN (R:iQ):Type:=kw R.val
private instance instChartedMTube (R:iQ):ChartedSpace (E 4) (eN R) where
  atlas:=Set.range (aF R.pos)
  chartAt x:=aF R.pos (eT R.val x)
  mem_chart_source x:=kt R.val x
  chart_mem_atlas x:=⟨eT R.val x,rfl⟩
private instance instIsManifoldMTube (R:iQ):IsManifold (model 4) ∞ (eN R):=by
  have o:HasGroupoid (eN R) (contDiffGroupoid ∞ (model 4)):=by
    have l:∀i j:Fin 3,ContMDiffOn (model 4) (model 4) ∞
        ((aF R.pos i).symm ≫ₕ aF R.pos j)
        ((aF R.pos i).symm ≫ₕ aF R.pos j).source:=fun i j=>by
      rw[contMDiffOn_iff_contDiffOn];let S:Set (E 4):=((aF R.pos i).symm ≫ₕ aF R.pos j).source;have e:S⊆{v:E 4|v 0^2+v 1^2<1}:=fun v h=>h.1.1
      have c:Set.MapsTo (aw i) S {p:cv|p.1 j≠0}:=fun v h=>by
        have w:eP R.pos i v∈eF R.val j:=h.2;rw[cf R.pos i h.1] at w;exact w
      refine((dX j).comp ((cl i).mono e) c).congr
        fun v h=>?_
      change d3 R.val j (eP R.pos i v)=aE j (aw i v);rw[cf R.pos i h.1];exact aR (c h)
    exact⟨by
      rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      have q:ContDiffOn Rl ∞ ((aF R.pos j)∘(aF R.pos i).symm)
          ((aF R.pos i).target∩(aF R.pos i).symm ⁻¹' (aF R.pos j).source) :=
        contMDiffOn_iff_contDiffOn.mp (l i j)
      have u:ContDiffOn Rl ∞ ((aF R.pos i)∘(aF R.pos j).symm)
          ((aF R.pos j).target∩(aF R.pos j).symm ⁻¹' (aF R.pos i).source) :=
        contMDiffOn_iff_contDiffOn.mp (l j i)
      exact mem_groupoid_of_pregroupoid.mpr
        ⟨by simpa [contDiffPregroupoid, inter_comm] using q,
         by simpa[contDiffPregroupoid,inter_comm] using u⟩⟩
  exact {toHasGroupoid:=o}
def bv (p:cv):Fin 3->Cpx :=
 let s:Rl:=√(1+bK p.2 p.2)
 fun k=>((s*p.1 k:Rl):Cpx)+Complex.I*(p.2 k:Cpx)
lemma kp (p:cv):bv (-p)=-bv p:=by
 have h:bK (-p.2) (-p.2)=bK p.2 p.2:=by dsimp [bK];ring
 ext k;change (((√(1+bK (-p.2) (-p.2))*(-p.1 k):Rl):Cpx) +
  Complex.I*((-p.2 k:Rl):Cpx))=_
 rw[h];dsimp [bv];push_cast;ring
lemma iA {p:cv} (j:bK p.1 p.1=1) (c:bK p.1 p.2=0) :
   bv p 0^2+bv p 1^2+bv p 2^2=1:=by
 set s:Rl:=√(1+bK p.2 p.2);have h:0≤1+bK p.2 p.2:=(by dsimp [bK];nlinarith[aq (p.2 0),aq (p.2 1),aq (p.2 2)]);have e:s^2=1+bK p.2 p.2:=sq_sqrt h;have i:s^2*bK p.1 p.1-bK p.2 p.2=1:=(by rw[e,j];ring);apply Complex.ext
 · simp[bv,sq];dsimp [bK] at i;nlinarith[e]
 · simp[bv,sq];dsimp [bK] at c;linear_combination 2*s*c
def cI (p:cv):E 8 :=d1 (dh (bv p))
lemma go (p:cv):cI (-p)=cI p:=by
 have c:∀z:Fin 3->Cpx,dh (-z)=dh z:=fun z=>by
  ext k;fin_cases k<;>dsimp [dh]<;>ring
 dsimp [cI];rw[kp,c]
lemma jN:ContDiff Rl ∞ d1:=by
 rw[contDiff_euclidean]
 intro k;fin_cases k <;>
  first
   | exact Complex.reCLM.contDiff.comp (b5 Rl Cpx _)
   | exact Complex.imCLM.contDiff.comp (b5 Rl Cpx _)
lemma c5:ContDiff Rl ∞ cI:=by
 have q:ContDiff Rl ∞ (fun p:cv=>1+bK p.2 p.2):=by have i:∀k:Fin 3,ContDiff Rl ∞ (fun p:cv=>p.2 k) :=fun k=>(b5 Rl Rl k).comp es;exact contDiff_const.add ((((i 0).mul (i 0)).add ((i 1).mul (i 1))).add ((i 2).mul (i 2)))
 have o:ContDiff Rl ∞ (fun p:cv=>√(1+bK p.2 p.2)):=by rw[contDiff_iff_contDiffAt];intro p;refine(jh ?_).comp p q.contDiffAt;dsimp [bK];nlinarith[aq (p.2 0),aq (p.2 1),aq (p.2 2)]
 have l:ContDiff Rl ∞ bv:=contDiff_pi.mpr fun k =>(ofRealCLM.contDiff.comp (o.mul ((b5 Rl Rl k).comp iX))).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp
     ((b5 Rl Rl k).comp es)))
 have c:∀k:Fin 3,ContDiff Rl ∞ (fun z:Fin 3->Cpx=>z k) :=fun k=>b5 Rl Cpx k;have hα:ContDiff Rl ∞ (fun z:Fin 3->Cpx=>z 0+Complex.I*z 2) :=(c 0).add (contDiff_const.mul (c 2));have hβ:ContDiff Rl ∞ (fun z:Fin 3->Cpx=>z 0-Complex.I*z 2) :=(c 0).sub (contDiff_const.mul (c 2));have e:ContDiff Rl ∞ (fun z:Fin 3->Cpx=>z 1):=c 1
 have j:ContDiff Rl ∞ dh:=contDiff_pi.mpr fun k=>by
  fin_cases k
  · exact hα.mul e
  · exact((hβ.pow 2).mul (e.pow 2)).add
     ((hα.pow 2).mul (contDiff_const.add (contDiff_const.mul (e.pow 4))))
  · exact((contDiff_const.mul (e.pow 2)).mul ((e.pow 2).sub contDiff_const)).add
     ((hα.pow 4).mul (contDiff_const.add (contDiff_const.mul (e.pow 2))))
  · exact hβ.mul e
 exact jN.comp (j.comp l)
lemma gC (z w:Fin 3->Cpx) :
  fderiv Rl dh z w=dJ z w:=by
 have y:∀k:Fin 3,bT (fun t:Rl=>z k+(t:Cpx)*w k) (w k) 0:=fun k=>by
  simpa using((ofRealCLM.hasDerivAt (x:=(0:Rl))).mul_const (w k)).const_add (z k)
 let g:Rl->Fin 3->Cpx:=fun t k=>z k+(t:Cpx)*w k;have L:bT g w 0:=hasDerivAt_pi.mpr y;have u:∀k:Fin 3,ContDiff Rl ∞ (fun q:Fin 3->Cpx=>q k):=fun k=>b5 Rl Cpx k;have hα:bT (fun t=>g t 0+Complex.I*g t 2) (w 0+Complex.I*w 2) 0 :=(y 0).add ((y 2).const_mul Complex.I);have hβ:bT (fun t=>g t 0-Complex.I*g t 2) (w 0-Complex.I*w 2) 0 :=(y 0).sub ((y 2).const_mul Complex.I);have v:bT (fun t=>g t 1) (w 1) 0:=y 1
 have A:bT (dh∘g) (fderiv Rl dh z w) 0:=by
  have B:bx Rl dh (g 0):=by
    refine differentiableAt_pi.mpr fun k=>?_;have G:=((u 0).differentiable (by simp)).differentiableAt (x:=g 0);have c:=((u 1).differentiable (by simp)).differentiableAt (x:=g 0);have K:=((u 2).differentiable (by simp)).differentiableAt (x:=g 0);have F:=G.add (K.const_mul Complex.I);have H:=G.sub (K.const_mul Complex.I)
    fin_cases k
    · exact F.mul c
    · exact((H.pow 2).mul (c.pow 2)).add
       ((F.pow 2).mul (((c.pow 4).const_mul 14).const_add 2))
    · exact(((c.pow 2).const_mul 2).mul ((c.pow 2).sub_const 1)).add
       ((F.pow 4).mul (((c.pow 2).const_mul 2).const_add 1))
    · exact H.mul c
  have o:g 0=z:=(by funext k;simp[g]);rw[o] at B;have hlp':HasFDerivAt dh (fderiv Rl dh z) (g 0):=(by rw[o];exact B.hasFDerivAt);exact hlp'.comp_hasDerivAt 0 L
 ext k;have P:=(hasDerivAt_pi.mp A) k
 have O:bT (fun t=>dh (g t) k) (dJ z w k) 0:=by
  have o:g 0=z:=(by funext j;simp[g]);have l:g 0 0=z 0:=(by simp[g]);have e:g 0 1=z 1:=(by simp[g]);have i:g 0 2=z 2:=(by simp[g]);have D:dJ z w=![(w 0+Complex.I*w 2)*z 1+(z 0+Complex.I*z 2)*w 1,2*(z 0-Complex.I*z 2)*(w 0-Complex.I*w 2)*z 1^2 +(z 0-Complex.I*z 2)^2*(2*z 1*w 1) +2*(z 0+Complex.I*z 2)*(w 0+Complex.I*w 2)*(2+14*z 1^4) +(z 0+Complex.I*z 2)^2*(56*z 1^3*w 1),4*z 1*w 1*(z 1^2-1)+2*z 1^2*(2*z 1*w 1) +4*(z 0+Complex.I*z 2)^3*(w 0+Complex.I*w 2)*(1+2*z 1^2) +(z 0+Complex.I*z 2)^4*(4*z 1*w 1),(w 0-Complex.I*w 2)*z 1+(z 0-Complex.I*z 2)*w 1]:=by ext j;fin_cases j<;>(dsimp [dJ];try ring)
  rw[D]
  fin_cases k
  · have c:=hα.mul v;exact c.congr_deriv (by simp only [l,e,i,zero_eta,isValue,cons_val_zero])
  · have c:=((hβ.pow 2).mul (v.pow 2)).add
      ((hα.pow 2).mul (((v.pow 4).const_mul (14:Cpx)).const_add (2:Cpx)))
    exact c.congr_deriv (by simp only [Pi.pow_apply,l,e,i,mk_one,isValue,cons_val_one,cons_val_zero];ring)
  · have c:=(((v.pow 2).const_mul (2:Cpx)).mul ((v.pow 2).sub_const (1:Cpx))).add
      ((hα.pow 4).mul (((v.pow 2).const_mul (2:Cpx)).const_add (1:Cpx)))
    exact c.congr_deriv (by simp only [Pi.pow_apply,l,e,i,reduceFinMk,isValue,cons_val];try ring)
  · have c:=hβ.mul v;exact c.congr_deriv (by simp only [l,e,i,reduceFinMk,isValue,cons_val])
 exact P.unique O
lemma fW (p u:cv) :
  fderiv Rl cI p u=d1 (dJ (bv p) (fderiv Rl bv p u)):=by
 have A:(d1:(Fin 4->Cpx)->E 8) =
    ({ toFun := d1
       map_add':=fun a b=>by ext k;fin_cases k<;>simp[d1]
       map_smul':=fun r a=>by ext k;fin_cases k<;>simp[d1]} :
     (Fin 4->Cpx) →ₗ[Rl] E 8).toContinuousLinearMap:=rfl
 let i:(Fin 4->Cpx) →L[Rl] E 8 :=
  ({ toFun := d1
     map_add':=fun a b=>by ext k;fin_cases k<;>simp[d1]
     map_smul':=fun r a=>by ext k;fin_cases k<;>simp[d1]} :
    (Fin 4->Cpx) →ₗ[Rl] E 8).toContinuousLinearMap
 have D:ContDiff Rl ∞ (fun q:cv=>1+bK q.2 q.2):=by have h:∀k:Fin 3,ContDiff Rl ∞ (fun q:cv=>q.2 k) :=fun k=>(b5 Rl Rl k).comp es;exact contDiff_const.add ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2)))
 have B:ContDiff Rl ∞ (fun q:cv=>√(1+bK q.2 q.2)) :=contDiff_iff_contDiffAt.mpr fun q =>(jh (by
     dsimp [bK];nlinarith[aq (q.2 0),aq (q.2 1),aq (q.2 2)])).comp
     q D.contDiffAt
 have l:bx Rl bv p :=((contDiff_pi.mpr fun k =>(ofRealCLM.contDiff.comp (B.mul ((b5 Rl Rl k).comp iX))).add
     (contDiff_const.mul (ofRealCLM.contDiff.comp
      ((b5 Rl Rl k).comp es)))).differentiable (by simp)).differentiableAt
 have j:bx Rl dh (bv p):=by
  refine differentiableAt_pi.mpr fun k=>?_;have v:bx Rl (fun z:Fin 3->Cpx=>z 0) (bv p):=differentiableAt_apply 0 (bv p);have e:bx Rl (fun z:Fin 3->Cpx=>z 1) (bv p):=differentiableAt_apply 1 (bv p);have y:bx Rl (fun z:Fin 3->Cpx=>z 2) (bv p):=differentiableAt_apply 2 (bv p);have o:=v.add (y.const_mul Complex.I);have w:=v.sub (y.const_mul Complex.I)
  fin_cases k
  · exact o.mul e
  · exact((w.pow 2).mul (e.pow 2)).add
     ((o.pow 2).mul (((e.pow 4).const_mul 14).const_add 2))
  · exact(((e.pow 2).const_mul 2).mul ((e.pow 2).sub_const 1)).add
     ((o.pow 4).mul (((e.pow 2).const_mul 2).const_add 1))
  · exact w.mul e
 have c:HasFDerivAt cI
    (i.comp ((fderiv Rl dh (bv p)).comp (fderiv Rl bv p))) p :=
  i.hasFDerivAt.comp p (j.hasFDerivAt.comp p l.hasFDerivAt)
 rw[c.fderiv];change d1 (fderiv Rl dh (bv p) (fderiv Rl bv p u))=_;rw[gC]
lemma iG (u e c:Fin 3->Rl) :
  fderiv Rl bv (u,0) (e,c) =fun k=>(e k:Cpx)+Complex.I*(c k:Cpx):=by
 let g:Rl->cv:=fun t=>(u+t•e,t•c)
 have B:bT g (e,c) 0 :=(hasDerivAt_pi.mpr fun k=>by simpa using((hasDerivAt_id (0:Rl)).mul_const (e k)).const_add (u k)).prodMk
   (hasDerivAt_pi.mpr fun k=>by simpa using(hasDerivAt_id (0:Rl)).mul_const (c k))
 have F:bT (fun t:Rl=>1+bK (t•c) (t•c)) 0 0:=by
  have heq:(fun t:Rl=>1+bK (t•c) (t•c)) =
    fun t=>1+bK c c*t^2:=by funext t;simp[bK];ring
  rw[heq];simpa using(((hasDerivAt_pow (𝕜:=Rl) 2 (0:Rl)).const_mul (bK c c)).const_add 1)
 have D:bT (fun t:Rl=>√(1+bK (t•c) (t•c))) 0 0:=by
  have i:=(Real.hasDerivAt_sqrt (show(1:Rl)+bK ((0:Rl)•c) ((0:Rl)•c)≠0 by
   simp[bK])).comp (0:Rl) F
  exact i.congr_deriv (mul_zero _)
 have j:bT (bv∘g) (fun k=>(e k:Cpx)+Complex.I*(c k:Cpx)) 0:=by
  refine hasDerivAt_pi.mpr fun k=>?_;have A:bT (fun t:Rl=>u k+t*e k) (e k) 0:=by have i:=((hasDerivAt_id (0:Rl)).mul_const (e k)).const_add (u k);rwa[one_mul] at i
  have y:bT (fun t:Rl=>√(1+bK (t•c) (t•c))*(u k+t*e k))
    (e k) 0:=by
   have i:=D.mul A;exact i.congr_deriv (by simp[bK])
  have v:bT (fun t:Rl=>t*c k) (c k) 0:=by have i:=(hasDerivAt_id (0:Rl)).mul_const (c k);rwa[one_mul] at i
  have i:bT (fun t:Rl=>((√(1+bK (t•c) (t•c))*(u k+t*e k):Rl):Cpx)) (e k:Cpx) 0:=y.ofReal_comp;have G:bT (fun t:Rl=>Complex.I*((t*c k:Rl):Cpx)) (Complex.I*(c k:Cpx)) 0:=v.ofReal_comp.const_mul Complex.I;exact(i.add G:bT (fun t=>bv (g t) k) _ 0)
 have w:bx Rl bv (u,0):=by
  have hd':ContDiff Rl ∞ (fun q:cv=>1+bK q.2 q.2):=by
   have l:∀k:Fin 3,ContDiff Rl ∞ (fun q:cv=>q.2 k) :=fun k=>(b5 Rl Rl k).comp es
   exact contDiff_const.add
    ((((l 0).mul (l 0)).add ((l 1).mul (l 1))).add ((l 2).mul (l 2)))
  have hs':ContDiff Rl ∞ (fun q:cv=>√(1+bK q.2 q.2)) :=contDiff_iff_contDiffAt.mpr fun q =>(jh (by
     dsimp [bK];nlinarith[aq (q.2 0),aq (q.2 1),aq (q.2 2)])).comp
     q hd'.contDiffAt
  exact((contDiff_pi.mpr fun k =>(ofRealCLM.contDiff.comp (hs'.mul ((b5 Rl Rl k).comp iX))).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp
     ((b5 Rl Rl k).comp es)))).differentiable (by simp)).differentiableAt
 have o:g 0=(u,0):=by ext k<;>simp[g]
 have h:bT (bv∘g) (fderiv Rl bv (u,0) (e,c)) 0 :=
  HasFDerivAt.comp_hasDerivAt 0 (by rw[o];exact w.hasFDerivAt) B
 exact h.unique j
def bO (R:iQ):C(eN R,E 8) :=
 ⟨lift (fun p:dD R.val=>cI p.1)
   (fun a b h=>by
    rcases h with e|e
    · exact am cI e.symm
    · rw[e,go]),
  continuous_coinduced_dom.mpr (c5.continuous.comp ac)⟩
lemma fe (R:iQ):ContMDiff (model 4) (model 8) ∞ (bO R):=by
 intro x;rw[contMDiffAt_iff];refine⟨(bO R).continuous.continuousAt,?_⟩;let c:=eT R.val x;have i:ContDiffOn Rl ∞ (fun v:E 4=>cI (aw c v)) (cG R.val) :=c5.comp_contDiffOn ((cl c).mono fun v l=>l.1);have h:chartAt (E 4) x x∈cG R.val :=(chartAt (E 4) x).map_source (mem_chart_source (E 4) x)
 have e:ContDiffOn Rl ∞ (bO R∘(aF R.pos c).symm) (cG R.val) :=i.congr fun v l=>by
   change bO R (eP R.pos c v)=cI (aw c v);rw[cf R.pos c l];rfl
 have j:ContDiffAt Rl ∞ (extChartAt (model 8) (bO R x)∘bO R ∘(extChartAt (model 4) x).symm) (extChartAt (model 4) x x) :=e.contDiffAt ((cq R.val).mem_nhds h);exact j.contDiffWithinAt
lemma fA (R:iQ) (x:eN R) (w:TangentSpace (model 4) x) :
  let c:=eT R.val x;let e:E 4:=chartAt (E 4) x x;let z:Fin 3->Cpx:=bv (aw c e)
  ∃h:Fin 3->Cpx,z 0^2+z 1^2+z 2^2=1 ∧z 0*h 0+z 1*h 1+z 2*h 2=0 ∧mfderiv (model 4) (model 8) (bO R) x w=d1 (dJ z h):=by
 let c:=eT R.val x;let e:E 4:=chartAt (E 4) x x;have l:e∈cG R.val:=(chartAt (E 4) x).map_source (mem_chart_source (E 4) x);have G:=bY c l.1;let z:Fin 3->Cpx:=bv (aw c e);have hz:z 0^2+z 1^2+z 2^2=1:=iA G.2.1 G.2.2.1
 have D:bx Rl (aw c) e :=((cl c).contDiffAt
   ((bV (((((EuclideanSpace.proj 0:E 4 →L[Rl] Rl).continuous).pow 2).add
    (((EuclideanSpace.proj 1:E 4 →L[Rl] Rl).continuous).pow 2))) ag).mem_nhds
     l.1)).differentiableAt (by simp)
 let i:E 4:=w;let dp:cv:=fderiv Rl (aw c) e i;let h:Fin 3->Cpx:=fderiv Rl bv (aw c e) dp
 have Q:z 0*h 0+z 1*h 1+z 2*h 2=0:=by
  let F:E 4->Cpx:=fun v =>bv (aw c v) 0^2+bv (aw c v) 1^2 +bv (aw c v) 2^2
  have Z:bx Rl bv (aw c e):=by
   have hd':ContDiff Rl ∞ (fun q:cv=>1+bK q.2 q.2):=by
    have A:∀k:Fin 3,ContDiff Rl ∞ (fun q:cv=>q.2 k) :=fun k=>(b5 Rl Rl k).comp es
    exact contDiff_const.add
     ((((A 0).mul (A 0)).add ((A 1).mul (A 1))).add ((A 2).mul (A 2)))
   have hs':ContDiff Rl ∞ (fun q:cv=>√(1+bK q.2 q.2)) :=contDiff_iff_contDiffAt.mpr fun q =>(jh (by
      dsimp [bK];nlinarith[aq (q.2 0),aq (q.2 1),aq (q.2 2)])).comp
      q hd'.contDiffAt
   exact((contDiff_pi.mpr fun k =>(ofRealCLM.contDiff.comp (hs'.mul ((b5 Rl Rl k).comp iX))).add
     (contDiff_const.mul (ofRealCLM.contDiff.comp
      ((b5 Rl Rl k).comp es)))).differentiable
       (by simp)).differentiableAt
  have B:∀k:Fin 3,bT (fun t:Rl=>bv (aw c (e+t•i)) k)
    (h k) 0:=fun k=>by
   have hv:bT (fun t:Rl=>e+t•i) i 0:=by have h1:=((hasDerivAt_id (0:Rl)).smul_const i).const_add e;rwa[one_smul] at h1
   have K:HasFDerivAt (bv∘aw c)
     ((fderiv Rl bv (aw c e)).comp (fderiv Rl (aw c) e))
     (e+(0:Rl)•i):=by
    rw[zero_smul,add_zero];exact Z.hasFDerivAt.comp e D.hasFDerivAt
   exact(hasDerivAt_pi.mp (HasFDerivAt.comp_hasDerivAt (0:Rl) K hv)) k
  have Y:bT (fun t:Rl=>F (e+t•i))
    (2*z 0*h 0+2*z 1*h 1+2*z 2*h 2) 0:=by
   have W:∀k,bv (aw c (e+(0:Rl)•i)) k=z k :=fun k=>by rw[zero_smul,add_zero]
   have j:∀k:Fin 3,bT (fun t:Rl=>bv (aw c (e+t•i)) k^2)
      (2*z k*h k) 0:=fun k=>by
    have hk:=(B k).mul (B k);rw[W k] at hk
    exact(hk.congr_deriv (by ring)).congr_of_eventuallyEq
     (of_forall fun t=>sq (bv (aw c (e+t•i)) k))
   exact((j 0).add (j 1)).add (j 2)
  have S:bT (fun t:Rl=>F (e+t•i)) 0 0:=by
   have o:IsOpen (cG R.val):=cq R.val;have u:ak (fun t:Rl=>e+t•i) :=jm (continuous_id.smul ag)
   have y:∀ᶠ t:Rl in nhds 0,F (e+t•i)=1:=by
    filter_upwards [(o.preimage u).mem_nhds (by simpa using l)] with t ht
    have hp:=bY c ht.1;exact iA hp.2.1 hp.2.2.1
   exact(hasDerivAt_const (0:Rl) (1:Cpx)).congr_of_eventuallyEq y
  have heq:=Y.unique S;linear_combination heq/2
 refine⟨h,hz,Q,?_⟩;have P:MDifferentiableAt (model 4) (model 8) (bO R) x :=((fe R).mdifferentiable (by simp)).mdifferentiableAt
 have H:(mfderiv (model 4) (model 8) (bO R) x:E 4 →L[Rl] E 8) =fderiv Rl (bO R∘(chartAt (E 4) x).symm) e:=by
  simp only [mfderiv,P,↓reduceIte,writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Set.range_id,fderivWithin_univ,Function.comp_id,Function.id_comp]
  rfl
 have y:(bO R∘(chartAt (E 4) x).symm) =ᶠ[nhds e] (cI∘aw c):=by
  filter_upwards [(cq R.val).mem_nhds l] with v hv
  exact am (bO R) (cf R.pos c hv)
 have O:HasFDerivAt (cI∘aw c)
   ((fderiv Rl cI (aw c e)).comp (fderiv Rl (aw c) e)) e :=
  ((c5.differentiable (by simp)).differentiableAt).hasFDerivAt.comp e
   D.hasFDerivAt
 change (mfderiv (model 4) (model 8) (bO R) x:E 4 →L[Rl] E 8) i=_;rw[H,y.fderiv_eq,O.fderiv];change fderiv Rl cI (aw c e) dp=_;rw[fW]
lemma fa {r:Rl} (hr:0< r) (Q:r≤1/2)
    (H:∀a b:cZ r,cI a.1=cI b.1->a.1=b.1∨a.1=-b.1) :
    IsEmbedding (bO ⟨r,hr⟩):=by
  let R:iQ:=⟨r,hr⟩
  let D:ij r->E 8 :=lift (fun p:cZ r=>cI p.1) (fun a b h=>by
      rcases h with e|e
      · exact am cI e.symm
      · rw[e,go])
  have w:ak D :=continuous_coinduced_dom.mpr (c5.continuous.comp
      (ac:ak (bZ:cZ r->cv)))
  have A:b8 D :=Quotient.ind₂ fun a b h=>sound (show(c6 r).r a b from H b a h.symm)
  have B:IsClosed {p:cv|bK p.1 p.1=1∧bK p.1 p.2=0∧bK p.2 p.2≤r^2}:=by
    have o:∀k:Fin 3,ak (fun p:cv=>p.1 k) :=fun k=>(af k).comp az;have l:∀k:Fin 3,ak (fun p:cv=>p.2 k) :=fun k=>(af k).comp aH
    exact(gl ((((o 0).mul (o 0)).add ((o 1).mul (o 1))).add ((o 2).mul (o 2)))
        ag).inter
      ((gl ((((o 0).mul (l 0)).add ((o 1).mul (l 1))).add ((o 2).mul (l 2)))
        ag).inter
       (gi ((((l 0).mul (l 0)).add ((l 1).mul (l 1))).add ((l 2).mul (l 2)))
        ag))
  have F:IsCompact {p:cv|bK p.1 p.1=1∧bK p.1 p.2=0∧bK p.2 p.2≤r^2} :=
    ((isCompact_closedBall (0:Fin 3->Rl) 1).prod
      (isCompact_closedBall (0:Fin 3->Rl) 1)).of_isClosed_subset B fun p hp=>by
      refine⟨?_,?_⟩ <;>
        rw[f2,dist_zero_right,ey eO] <;>
        intro k<;>rw[cF,abs_le]
      · have h1:=hp.1;dsimp [bK] at h1
        fin_cases k<;>constructor <;>
          (dsimp;nlinarith[aq (p.1 0),aq (p.1 1),aq (p.1 2)])
      · have Z:bK p.2 p.2≤1:=le_trans hp.2.2 (by nlinarith);dsimp [bK] at Z
        fin_cases k<;>constructor <;>
          (dsimp;nlinarith[aq (p.2 0),aq (p.2 1),aq (p.2 2)])
  have _:dn (cZ r):=isCompact_iff_compactSpace.mp F
  have _:dn (ij r) :=
    ⟨by have K := isCompact_range (gk : ak (Quotient.mk (c6 r)))
        rwa[Set.range_eq_univ.mpr (@Quotient.mk'_surjective _ (c6 r))] at K⟩
  have L:IsEmbedding D:=(w.isClosedEmbedding A).isEmbedding
  let i:eN R->ij r :=lift
      (fun p:dD r=>Quotient.mk (c6 r) ⟨p.1,p.2.1,p.2.2.1,aT p.2.2.2⟩)
      (fun a b h=>sound h)
  have j:b8 i :=Quotient.ind₂ fun a b h =>@sound _ (bU r) a b (@i9 _ (c6 r) _ _ h)
  have v:ak i :=continuous_coinduced_dom.mpr <|
      (gk:ak (Quotient.mk (c6 r))).comp <|
        ae (ac:ak (bZ:dD r->cv))
          (fun p=>⟨p.2.1,p.2.2.1,aT p.2.2.2⟩)
  have u:IsOpenMap i:=fun U hU=>by
    change IsOpen (Quotient.mk (c6 r) ⁻¹' (i '' U))
    have Y:Quotient.mk (c6 r) ⁻¹' (i '' U) =
        {q:cZ r|∃c:bK q.1.2 q.1.2< r^2,
          Quotient.mk (bU r) ⟨q.1,q.2.1,q.2.2.1,c⟩∈U}:=by
      ext q;constructor
      · rintro ⟨x,hx,heq⟩
        refine inductionOn x (fun p hp he=>?_) hx heq;rcases i9 he with e|e
        · have c:bK q.1.2 q.1.2< r^2:=(by rw[e];exact p.2.2.2);refine⟨c,?_⟩;have P:Quotient.mk (bU r) ⟨q.1,q.2.1,q.2.2.1,c⟩=Quotient.mk _ p :=sound (show(bU r).r _ p from ce e.symm);rwa[P]
        · have hd:bK q.1.2 q.1.2=bK p.1.2 p.1.2:=by have e2:q.1.2=-p.1.2:=am Prod.snd e;rw[e2];dsimp [bK];ring
          have c:bK q.1.2 q.1.2< r^2:=(by rw[hd];exact p.2.2.2);refine⟨c,?_⟩;have P:Quotient.mk (bU r) ⟨q.1,q.2.1,q.2.2.1,c⟩=Quotient.mk _ p :=sound (show(bU r).r _ p from cy (by rw[e,neg_neg]));rwa[P]
      · rintro ⟨c,hmem⟩
        exact⟨Quotient.mk _ ⟨q.1,q.2.1,q.2.2.1,c⟩,hmem,rfl⟩
    rw[Y]
    have hV:IsOpen {q:cZ r|bK q.1.2 q.1.2< r^2}:=by
      have K:∀k:Fin 3,ak (fun q:cZ r=>q.1.2 k) :=fun k=>(af k).comp (ia ac)
      exact bV ((((K 0).mul (K 0)).add ((K 1).mul (K 1))).add ((K 2).mul (K 2)))
        ag
    let G:{q:cZ r // bK q.1.2 q.1.2< r^2}->dD r :=
      fun q=>⟨q.1.1,q.1.2.1,q.1.2.2.1,q.2⟩
    have a3:ak G :=ae (aa ac)
        (fun q=>⟨q.1.2.1,q.1.2.2.1,q.2⟩)
    have hU':IsOpen (G ⁻¹' (Quotient.mk (bU r) ⁻¹' U)) :=(hU.preimage (gk:ak (Quotient.mk (bU r)))).preimage a3;have ho:=hV.isOpenMap_subtype_val _ hU'
    convert ho using 1;ext q;constructor
    · rintro ⟨c,hm⟩;exact⟨⟨q,c⟩,hm,rfl⟩
    · rintro ⟨⟨_,c⟩,hm,rfl⟩;exact⟨c,hm⟩
  have O:IsEmbedding i :=
    { toIsInducing := Topology.isInducing_iff_nhds.mpr fun x => bD
        (v.tendsto x).le_comap fun S hS=>by
          obtain⟨W,a2,a1,a0⟩:=mem_nhds_iff.mp hS;exact⟨i '' W,(u W a1).mem_nhds ⟨x,a0,rfl⟩,fun y ⟨z,hz,he⟩=>a2 (j he ▸ hz)⟩
      injective:=j}
  have av:(bO R:eN R->E 8)=D∘i:=(by funext x;exact inductionOn x fun _=>rfl);rw[av];exact L.comp O
lemma gP
  (bj:∀ (x:Fin 3->Rl) (w:Fin 3->Cpx),x 0^2+x 1^2+x 2^2=1 ->(x 0:Cpx)*w 0+(x 1:Cpx)*w 1+(x 2:Cpx)*w 2=0 ->dJ (fun k=>(x k:Cpx)) w=0->w=0) :
  ∃A:Rl,0< A∧A≤1/2 ∧∀ (c:Fin 3) (v:E 4),v 0^2+v 1^2≤3/4 ->v 2^2+v 3^2≤A^2->b8 (fderiv Rl (cI∘aw c) v):=by
 let D4:Set (E 4) := {v|v 0^2+v 1^2<1}
 have o:IsOpen D4:=bV
  ((((EuclideanSpace.proj 0:E 4 →L[Rl] Rl).continuous).pow 2).add
    (((EuclideanSpace.proj 1:E 4 →L[Rl] Rl).continuous).pow 2)) ag
 let q:Fin 3->E 4->E 8:=fun c v=>cI (aw c v);have Y:∀c,ContDiffOn Rl ∞ (q c) D4:=fun c =>c5.comp_contDiffOn (cl c)
 have O:∀ (c:Fin 3) (v:E 4),v 0^2+v 1^2<1->v 2=0->v 3=0 ->b8 (fderiv Rl (q c) v):=by
  intro c v hv cs eV;refine ker_eq_bot.mp (eq_bot_iff.mpr fun w (W:fderiv Rl (q c) v w=0)=>?_);have da:bx Rl (aw c) v :=((cl c).contDiffAt (o.mem_nhds hv)).differentiableAt (by simp)
  have fc:HasFDerivAt (q c)
      ((fderiv Rl cI (aw c v)).comp (fderiv Rl (aw c) v)) v :=
    ((c5.differentiable (by simp)).differentiableAt).hasFDerivAt.comp v
      da.hasFDerivAt
  rw[fc.fderiv] at W;let B:cv:=fderiv Rl (aw c) v w;change fderiv Rl cI (aw c v) B=0 at W;have gv:(aw c v).2=0:=by ext k;fin_cases c<;>fin_cases k<;>simp[aw,cs,eV]
  have dR:aw c v=((aw c v).1,0):=b4 rfl gv;rw[fW,dR,iG] at W;have d0:bv ((aw c v).1,0)=fun k=>(((aw c v).1 k:Rl):Cpx):=(by funext k;simp[bv,bK]);rw[d0] at W
  have gL:dJ (fun k=>(((aw c v).1 k:Rl):Cpx))
      (fun k=>(B.1 k:Cpx)+Complex.I*(B.2 k:Cpx))=0:=by
    ext k;apply Complex.ext
    · fin_cases k
      · exact ap (am WithLp.ofLp W) 0
      · exact ap (am WithLp.ofLp W) 2
      · exact ap (am WithLp.ofLp W) 4
      · exact ap (am WithLp.ofLp W) 6
    · fin_cases k
      · exact ap (am WithLp.ofLp W) 1
      · exact ap (am WithLp.ofLp W) 3
      · exact ap (am WithLp.ofLp W) 5
      · exact ap (am WithLp.ofLp W) 7
  have fq:bK (aw c v).1 (aw c v).1=1:=(bY c hv).2.1
  have cU:(((aw c v).1 0:Rl):Cpx)*((B.1 0:Cpx)+Complex.I*(B.2 0:Cpx)) +(((aw c v).1 1:Rl):Cpx)*((B.1 1:Cpx)+Complex.I*(B.2 1:Cpx)) +(((aw c v).1 2:Rl):Cpx)*((B.1 2:Cpx)+Complex.I*(B.2 2:Cpx))=0:=by
    have Q:bT (fun t:Rl=>aw c (v+t•w)) B 0:=by have ba:bT (fun t:Rl=>v+t•w) w 0 :=(((hasDerivAt_id (0:Rl)).smul_const w).const_add v).congr_deriv (one_smul Rl w);have bc:HasFDerivAt (aw c) (fderiv Rl (aw c) v) (v+(0:Rl)•w):=(by rw[zero_smul,add_zero];exact da.hasFDerivAt);exact bc.comp_hasDerivAt (0:Rl) ba
    have y:∀k:Fin 3,bT (fun t:Rl=>(aw c (v+t•w)).1 k) (B.1 k) 0 :=fun k=>(hasDerivAt_pi.mp Q.fst) k;have bi:∀k:Fin 3,bT (fun t:Rl=>(aw c (v+t•w)).2 k) (B.2 k) 0 :=fun k=>(hasDerivAt_pi.mp Q.snd) k;have F:ak (fun t:Rl=>v+t•w) :=jm (continuous_id.smul ag);have a2:v+(0:Rl)•w∈D4:=by change (v+(0:Rl)•w) 0^2+(v+(0:Rl)•w) 1^2<1;simpa using hv
    have ej:∀ᶠ t:Rl in nhds (0:Rl),bK (aw c (v+t•w)).1 (aw c (v+t•w)).1=1:=by
      filter_upwards [(o.preimage F).mem_nhds a2] with t D
      exact(bY c D).2.1
    have dv:∀ᶠ t:Rl in nhds (0:Rl),bK (aw c (v+t•w)).1 (aw c (v+t•w)).2=0:=by
      filter_upwards [(o.preimage F).mem_nhds a2] with t D
      exact(bY c D).2.2.1
    let u0:=(aw c v).1;have S:v+(0:Rl)•w=v:=by simp
    have fP:bT (fun t:Rl=>bK (aw c (v+t•w)).1
        (aw c (v+t•w)).1)
        (2*(u0 0*B.1 0+u0 1*B.1 1+u0 2*B.1 2)) 0 :=
      ((((y 0).mul (y 0)).add ((y 1).mul (y 1))).add
        ((y 2).mul (y 2))).congr_deriv (by simp only [S,u0];ring)
    have e2:∀k:Fin 3,(aw c v).2 k=0:=fun k=>by
      fin_cases c<;>fin_cases k<;>simp[aw,cs,eV]
    have gR:bT (fun t:Rl=>bK (aw c (v+t•w)).1
        (aw c (v+t•w)).2)
        (u0 0*B.2 0+u0 1*B.2 1+u0 2*B.2 2) 0 :=
      ((((y 0).mul (bi 0)).add ((y 1).mul (bi 1))).add
        ((y 2).mul (bi 2))).congr_deriv (by simp only [S,u0,e2];ring)
    have dy:=fP.unique ((hasDerivAt_const (0:Rl) (1:Rl)).congr_of_eventuallyEq ej);have du:=gR.unique ((hasDerivAt_const (0:Rl) (0:Rl)).congr_of_eventuallyEq dv);apply Complex.ext
    · simp[u0] at dy ⊢;linarith
    · simp[u0] at du ⊢;linarith
  have eW:=bj (aw c v).1 _ (by dsimp [bK] at fq;linarith) cU gL;have cR:∀k,B.1 k=0:=fun k=>(by simpa using am Complex.re (ap eW k));have cL:∀k,B.2 k=0:=fun k=>(by simpa using am Complex.im (ap eW k));have Q:bT (fun t:Rl=>aw c (v+t•w)) B 0:=by have ba:bT (fun t:Rl=>v+t•w) w 0 :=(((hasDerivAt_id (0:Rl)).smul_const w).const_add v).congr_deriv (one_smul Rl w);have bc:HasFDerivAt (aw c) (fderiv Rl (aw c) v) (v+(0:Rl)•w):=(by rw[zero_smul,add_zero];exact da.hasFDerivAt);exact bc.comp_hasDerivAt (0:Rl) ba
  have H:∀ (j:Fin 4) (t:Rl),v+t•w∈D4 ->(v+t•w) j=match j with
        | 0=>(aw c (v+t•w)).1 (dB c)
        | 1=>(aw c (v+t•w)).1 (dA c)
        | 2=>(aw c (v+t•w)).2 (dB c)
        | 3=>(aw c (v+t•w)).2 (dA c):=fun j t D=>by
    fin_cases c<;>fin_cases j<;>simp[aw,dB,dA]
  have F:ak (fun t:Rl=>v+t•w) :=jm (continuous_id.smul ag);have hl:∀j:Fin 4,bT (fun t:Rl=>(v+t•w).ofLp j) (w.ofLp j) 0:=fun j =>(((hasDerivAt_id (0:Rl)).mul_const (w.ofLp j)).const_add (v.ofLp j)).congr_deriv (one_mul _);have b2:v+(0:Rl)•w∈D4:=(by change (v+(0:Rl)•w) 0^2+(v+(0:Rl)•w) 1^2<1;simpa using hv);have G:=(o.preimage F).mem_nhds b2;have hp0':∀t,v+t•w∈D4->(aw c (v+t•w)).1 (dB c)=(v+t•w).ofLp 0 :=fun t D=>(H 0 t D).symm;have hp1':∀t,v+t•w∈D4->(aw c (v+t•w)).1 (dA c)=(v+t•w).ofLp 1 :=fun t D=>(H 1 t D).symm;have hp2':∀t,v+t•w∈D4->(aw c (v+t•w)).2 (dB c)=(v+t•w).ofLp 2 :=fun t D=>(H 2 t D).symm;have hp3':∀t,v+t•w∈D4->(aw c (v+t•w)).2 (dA c)=(v+t•w).ofLp 3 :=fun t D=>(H 3 t D).symm;ext j;fin_cases j
  · exact((hl 0).unique (((hasDerivAt_pi.mp Q.fst) (dB c)).congr_of_eventuallyEq (by
      filter_upwards [G] with t D;exact(hp0' t D).symm))).trans (cR _)
  · exact((hl 1).unique (((hasDerivAt_pi.mp Q.fst) (dA c)).congr_of_eventuallyEq (by
      filter_upwards [G] with t D;exact(hp1' t D).symm))).trans (cR _)
  · exact((hl 2).unique (((hasDerivAt_pi.mp Q.snd) (dB c)).congr_of_eventuallyEq (by
      filter_upwards [G] with t D;exact(hp2' t D).symm))).trans (cL _)
  · exact((hl 3).unique (((hasDerivAt_pi.mp Q.snd) (dA c)).congr_of_eventuallyEq (by
      filter_upwards [G] with t D;exact(hp3' t D).symm))).trans (cL _)
 have b1:∃A:Rl,0< A∧A≤1/2 ∧∀ (c:Fin 3) (v:E 4),v 0^2+v 1^2≤3/4 ->v 2^2+v 3^2≤A^2->b8 (fderiv Rl (q c) v):=by
  by_contra eU;push Not at eU
  have dz:∀m:ℕ,∃ (c:Fin 3) (v:E 4) (w:E 4),v 0^2+v 1^2≤3/4∧v 2^2+v 3^2≤(1/((m:Rl)+2))^2 ∧‖w‖=1∧fderiv Rl (q c) v w=0:=by
    intro m;let rm:Rl:=1/((m:Rl)+2)
    obtain⟨c,v,fw,cs,e1⟩:=eU rm (by positivity)
      (by rw[div_le_div_iff₀ (by positivity) (by simp)];linarith[Nat.cast_nonneg (α:=Rl) m])
    have dw:∃w:E 4,w≠0∧fderiv Rl (q c) v w=0:=by
      by_contra cw;push Not at cw;refine e1 fun a b fN=>sub_eq_zero.mp ?_
      by_contra fX
      exact cw (a-b) fX (by rw[map_sub,fN,sub_self])
    rcases dw with⟨w,W,fk⟩
    exact⟨c,v,‖w‖⁻¹•w,fw,cs,
      by rw[norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr W)],
      by rw[map_smul,fk,smul_zero]⟩
  choose idxf vf wf hv1f hv2f hwf hfwf using dz
  have dL:IsCompact (closedBall (0:E 4) 2):=isCompact_closedBall 0 2
  have a1:∀m,vf m∈closedBall (0:E 4) 2:=fun m=>by
    rw[f2,dist_zero_right,EuclideanSpace.norm_eq];have h1:=hv1f m;have h2:=hv2f m;have h3:(1/((m:Rl)+2))^2≤1:=by rw[fG,one_pow];exact div_le_one_of_le₀ (by nlinarith[Nat.cast_nonneg (α:=Rl) m]) (by positivity)
    refine le_trans (Real.sqrt_le_sqrt (show ∑i:Fin 4,‖vf m i‖^2≤4 from ?_))
      (by rw[show(4:Rl)=2^2 from by norm_num,sqrt_sq (by norm_num)])
    simp only [sum_univ_four,cF,sq_abs];linarith
  obtain⟨l,_,φ₁,hφ₁,fl⟩:=dL.tendsto_subseq a1
  obtain⟨K,a3,φ₂,hφ₂,fY⟩:=(isCompact_sphere (0:E 4) 1).tendsto_subseq
    (fun m=>show wf (φ₁ m)∈Metric.sphere 0 1 by simp[hwf])
  obtain⟨e,_,φ₃,hφ₃,c1⟩:=(Set.finite_univ (α:=Fin 3)).isCompact.tendsto_subseq
    (fun m=>Set.mem_univ (idxf (φ₁ (φ₂ m))))
  let ψ:ℕ->ℕ:=φ₁∘φ₂∘φ₃;have hψ:StrictMono ψ:=hφ₁.comp (hφ₂.comp hφ₃);have htv':Tendsto (vf∘ψ) atTop (nhds l) :=fl.comp (hφ₂.comp hφ₃).tendsto_atTop;have htw':Tendsto (wf∘ψ) atTop (nhds K):=fY.comp hφ₃.tendsto_atTop
  have a0:∀ᶠ m in atTop,idxf (ψ m)=e:=by
    have:({e}:Set (Fin 3))∈nhds e:=(isOpen_discrete _).mem_nhds rfl
    exact c1.eventually this
  have u:∀i:Fin 4,Tendsto (fun m=>vf (ψ m) i) atTop (nhds (l i)) :=fun i=>((EuclideanSpace.proj i:E 4 →L[Rl] Rl).continuous.tendsto l).comp htv'
  have e0:l 0^2+l 1^2≤3/4 :=le_of_tendsto (((u 0).pow 2).add ((u 1).pow 2))
      (of_forall fun m=>hv1f (ψ m))
  have f1:Tendsto (fun m:ℕ=>(1/((ψ m:Rl)+2))^2) atTop (nhds 0):=by
    have h0:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=Rl)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h1:Tendsto (fun m:ℕ=>1/((m:Rl)+2)) atTop (nhds 0) :=
      h0.congr fun m=>by change 1/(((m+1:ℕ):Rl)+1)=_;push_cast;ring
    have h2:Tendsto (fun m:ℕ=>(1/((m:Rl)+2))^2) atTop (nhds (0^2)) :=h1.pow 2;rw[zero_pow two_ne_zero] at h2;exact h2.comp hψ.tendsto_atTop
  have db:l 2^2+l 3^2≤0 :=le_of_tendsto_of_tendsto (((u 2).pow 2).add ((u 3).pow 2)) f1
      (of_forall fun m=>hv2f (ψ m))
  have b3:l 2=0:=(by nlinarith[aq (l 2),aq (l 3)]);have bu:l 3=0:=by nlinarith[aq (l 2),aq (l 3)]
  have Z:ContinuousOn (fun p:E 4×E 4=>fderiv Rl (q e) p.1 p.2)
      (D4 ×ˢ Set.univ):=by
    have gU:ContinuousOn (fderiv Rl (q e)) D4 :=((Y e).continuousOn_fderiv_of_isOpen o (by simp))
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (gU.prodMap continuousOn_id)
  have c0:Tendsto (fun m=>fderiv Rl (q e) (vf (ψ m)) (wf (ψ m)))
      atTop (nhds (fderiv Rl (q e) l K)):=by
    have fn:ContinuousAt (fun p:E 4×E 4=>fderiv Rl (q e) p.1 p.2) (l,K) :=Z.continuousAt ((o.prod isOpen_univ).mem_nhds ⟨show l 0^2+l 1^2<1 by linarith,trivial⟩);exact fn.tendsto.comp (htv'.prodMk_nhds htw')
  have c2:Tendsto (fun m=>fderiv Rl (q e) (vf (ψ m)) (wf (ψ m)))
      atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [a0] with m hm;rw[←hm,hfwf (ψ m)])
  have cV:fderiv Rl (q e) l K=0:=tendsto_nhds_unique c0 c2
  have b0:K=0:=O e l (by linarith) b3 bu
    (cV.trans (map_zero _).symm)
  rw[b0] at a3;simp at a3
 obtain⟨A,cW,av,P⟩:=b1;exact⟨A,cW,av,P⟩
lemma ii
  (bc:∀x y:Fin 3->Rl,x 0^2+x 1^2+x 2^2=1->y 0^2+y 1^2+y 2^2=1 ->dh (fun k=>(x k:Cpx))=dh (fun k=>(y k:Cpx)) ->y=x∨y=-x)
  (G:Rl) (c2:0< G) (b3:G≤1/2)
  (Y:∀ (i:Fin 3) (v:E 4),v 0^2+v 1^2≤3/4 ->v 2^2+v 3^2≤G^2->b8 (fderiv Rl (cI∘aw i) v)) :
  ∃R:iQ,IsEmbedding (bO R) ∧(∀x:eN R,b8 (mfderiv (model 4) (model 8) (bO R) x)):=by
 let F:Fin 3->E 4->E 8:=fun i=>cI∘aw i;let D4:Set (E 4) := {v|v 0^2+v 1^2<1}
 have a0:IsOpen D4:=bV
  ((((EuclideanSpace.proj 0:E 4 →L[Rl] Rl).continuous).pow 2).add
   (((EuclideanSpace.proj 1:E 4 →L[Rl] Rl).continuous).pow 2)) ag
 have av:∀i,ContDiffOn Rl ∞ (F i) D4:=fun i =>c5.comp_contDiffOn (cl i)
 have fY:∃r:Rl,0< r∧r≤G ∧∀p q:cZ r,cI p.1=cI q.1->q.1=p.1∨q.1=-p.1:=by
  by_contra hA;push Not at hA
  have hm:∀m:ℕ,∃p q:cv,bK p.1 p.1=1∧bK p.1 p.2=0∧bK p.2 p.2≤(G/((m:Rl)+2))^2 ∧bK q.1 q.1=1∧bK q.1 q.2=0∧bK q.2 q.2≤(G/((m:Rl)+2))^2 ∧cI p=cI q∧q≠p∧q≠-p:=by
    intro m;let rm:Rl:=G/((m:Rl)+2)
    obtain⟨p,q,heq,dp,dw⟩:=hA rm (by positivity)
      (div_le_self (aT c2) (by linarith[Nat.cast_nonneg (α:=Rl) m]))
    exact⟨p.1,q.1,p.2.1,p.2.2.1,p.2.2.2,q.2.1,q.2.2.1,q.2.2.2,heq,dp,dw⟩
  choose pf qf hpu hpuy hpy fl fN hqy heqf dp dw using hm
  let B:Set (Fin 3->Rl):=closedBall 0 1;have hK:IsCompact (B ×ˢ B):=(isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  have a3:∀u:Fin 3->Rl,bK u u≤1->u∈B:=fun u hu=>by
    rw[f2,dist_zero_right,ey eO];intro k;rw[cF,abs_le];dsimp [bK] at hu;fin_cases k<;>constructor<;>(dsimp;nlinarith[aq (u 0),aq (u 1),aq (u 2)])
  have bj:∀m:ℕ,(G/((m:Rl)+2))^2≤1:=fun m=>by
    have:G/((m:Rl)+2)≤1:=le_trans
      (div_le_self (aT c2) (by linarith[Nat.cast_nonneg (α:=Rl) m])) (by linarith)
    nlinarith[show 0≤G/((m:Rl)+2) from by positivity]
  obtain⟨l,_,φ₁,hφ₁,iU⟩:=hK.tendsto_subseq fun m =>
    ⟨a3 (pf m).1 (le_of_eq (hpu m)),a3 (pf m).2 (le_trans (hpy m) (bj m))⟩
  obtain⟨o,_,φ₂,hφ₂,dL⟩:=hK.tendsto_subseq fun m =>
    ⟨a3 (qf (φ₁ m)).1 (le_of_eq (fl (φ₁ m))),a3 (qf (φ₁ m)).2 (le_trans (hqy (φ₁ m)) (bj (φ₁ m)))⟩
  let ψ:ℕ->ℕ:=φ₁∘φ₂;have hψ:StrictMono ψ:=hφ₁.comp hφ₂;have htp':Tendsto (pf∘ψ) atTop (nhds l):=iU.comp hφ₂.tendsto_atTop
  have hG:Tendsto (fun m:ℕ=>(G/((ψ m:Rl)+2))^2) atTop (nhds 0):=by
    have h1:Tendsto (fun m:ℕ=>G*(1/(((m+1:ℕ):Rl)+1)))
        atTop (nhds (G*0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=Rl)).comp (Filter.tendsto_add_atTop_nat 1)).const_mul G
    have h2:Tendsto (fun m:ℕ=>G/((m:Rl)+2)) atTop (nhds 0):=(by rw[mul_zero] at h1;refine h1.congr fun m=>?_;push_cast;ring);have h3:Tendsto (fun m:ℕ=>(G/((m:Rl)+2))^2) atTop (nhds (0^2)):=h2.pow 2;rw[zero_pow two_ne_zero] at h3;exact h3.comp hψ.tendsto_atTop
  have fk:ak (fun p:cv=>bK p.2 p.2):=by have hc:∀k:Fin 3,ak (fun p:cv=>p.2 k) :=fun k=>(af k).comp aH;exact(((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
  have fw:ak (fun p:cv=>bK p.1 p.1):=by have hc:∀k:Fin 3,ak (fun p:cv=>p.1 k) :=fun k=>(af k).comp az;exact(((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
  have O:l.2=0:=by
    have g1:bK l.2 l.2≤0 :=le_of_tendsto_of_tendsto ((fk.tendsto l).comp htp') hG
        (of_forall fun m=>hpy (ψ m))
    dsimp [bK] at g1;ext k;fin_cases k <;>
      (dsimp;nlinarith[aq (l.2 0),aq (l.2 1),aq (l.2 2)])
  have a2:o.2=0:=by
    have g1:bK o.2 o.2≤0 :=le_of_tendsto_of_tendsto ((fk.tendsto o).comp dL) hG
        (of_forall fun m=>hqy (ψ m))
    dsimp [bK] at g1;ext k;fin_cases k <;>
      (dsimp;nlinarith[aq (o.2 0),aq (o.2 1),aq (o.2 2)])
  have bi:l.1 0^2+l.1 1^2+l.1 2^2=1:=by
    have h:=tendsto_nhds_unique ((fw.tendsto l).comp htp')
      (tendsto_const_nhds.congr' (of_forall fun m=>(hpu (ψ m)).symm))
    dsimp [bK] at h;linarith
  have dR:o.1 0^2+o.1 1^2+o.1 2^2=1:=by
    have h:=tendsto_nhds_unique ((fw.tendsto o).comp dL)
      (tendsto_const_nhds.congr' (of_forall fun m=>(fl (ψ m)).symm))
    dsimp [bK] at h;linarith
  have H:cI l=cI o :=tendsto_nhds_unique ((c5.continuous.tendsto l).comp htp')
      (((c5.continuous.tendsto o).comp dL).congr'
        (of_forall fun m=>(heqf (ψ m)).symm))
  have eU:dh (fun k=>(l.1 k:Cpx))=dh (fun k=>(o.1 k:Cpx)):=by
    have hN:bv l=fun k=>(l.1 k:Cpx):=(by funext k;simp[bv,O,bK]);have hQ:bv o=fun k=>(o.1 k:Cpx):=(by funext k;simp[bv,a2,bK]);dsimp [cI] at H;rw[hN,hQ] at H;ext k;apply Complex.ext
    · fin_cases k
      · exact ap (am WithLp.ofLp H) 0
      · exact ap (am WithLp.ofLp H) 2
      · exact ap (am WithLp.ofLp H) 4
      · exact ap (am WithLp.ofLp H) 6
    · fin_cases k
      · exact ap (am WithLp.ofLp H) 1
      · exact ap (am WithLp.ofLp H) 3
      · exact ap (am WithLp.ofLp H) 5
      · exact ap (am WithLp.ofLp H) 7
  let qf':ℕ->cv :=
    if o.1=l.1 then fun m=>qf (ψ m) else fun m=>-qf (ψ m)
  have htq':Tendsto qf' atTop (nhds l):=by
    dsimp [qf'];split_ifs with he
    · rwa[show o=l from b4 he (a2.trans O.symm)] at dL
    · have hq:o.1=-l.1:=(bc l.1 o.1 bi dR eU).resolve_left he
      have:-o=l:=b4 (show -o.1=l.1 by rw[hq,neg_neg]) (show -o.2=l.2 by rw[a2,O,neg_zero])
      rw[←this];exact dL.neg
  obtain⟨i,hidx⟩:∃i:Fin 3,1/4< l.1 i^2:=by by_contra P;push Not at P;linarith[P 0,P 1,P 2]
  have Q:l.1 i≠0:=fun h=>(by rw[h] at hidx;norm_num at hidx);let D:E 4:=aE i l
  have eW:D 0^2+D 1^2≤3/4:=by
    set s:Rl:=if 0< l.1 i then 1 else -1;have cs:s^2=1:=(by dsimp [s];split_ifs<;>norm_num);obtain⟨iv,hS,_,_⟩:=cP i l
    have dv:(s*l.1 0)^2+(s*l.1 1)^2+(s*l.1 2)^2=1:=by
      calc _=s^2*(l.1 0^2+l.1 1^2+l.1 2^2):=by ring
        _=1:=by rw[cs,bi,mul_one]
    change aE i l 0^2+aE i l 1^2≤3/4;rw[iv,hS];
    fin_cases i
    · have h0:1/4<(s*l.1 0)^2:=by calc 1/4< l.1 0^2:=hidx
        _=s^2*l.1 0^2:=by rw[cs,one_mul]
        _=(s*l.1 0)^2:=by ring
      dsimp [s,dB,dA] at h0 dv ⊢;linarith
    · have h0:1/4<(s*l.1 1)^2:=by calc 1/4< l.1 1^2:=hidx
        _=s^2*l.1 1^2:=by rw[cs,one_mul]
        _=(s*l.1 1)^2:=by ring
      dsimp [s,dB,dA] at h0 dv ⊢;linarith
    · have h0:1/4<(s*l.1 2)^2:=by calc 1/4< l.1 2^2:=hidx
        _=s^2*l.1 2^2:=by rw[cs,one_mul]
        _=(s*l.1 2)^2:=by ring
      dsimp [s,dB,dA] at h0 dv ⊢;linarith
  have fc:D 2=0:=by fin_cases i<;>simp[D,aE,O]
  have d0:D 3=0:=by fin_cases i<;>simp[D,aE,O]
  have cV:HasStrictFDerivAt (F i) (fderiv Rl (F i) D) D :=((av i).contDiffAt (a0.mem_nhds (show D 0^2+D 1^2<1 by linarith))).hasStrictFDerivAt (by norm_num)
  have g0:b8 (fderiv Rl (F i) D) :=
    Y i D eW (by simp[fc,d0];positivity)
  obtain⟨hl,da,hb⟩:=(isCompact_sphere (0:E 4) 1).exists_isMinOn
    ⟨toLp 2 ![1,0,0,0],by
      rw[Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq];simp[sum_univ_four]⟩
    (fderiv Rl (F i) D).continuous.norm.continuousOn
  let c:Rl:=‖fderiv Rl (F i) D hl‖
  have hJ:0< c:=norm_pos_iff.mpr fun h=>by
    have:=g0 (h.trans (map_zero _).symm)
    rw[this] at da;simp at da
  have hU:∀w:E 4,c*‖w‖≤‖fderiv Rl (F i) D w‖:=fun w=>by
    by_cases hw:w=0
    · simp[hw]
    · have hW:‖w‖⁻¹•w∈Metric.sphere (0:E 4) 1:=(by simp[norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]);have h1:c≤‖fderiv Rl (F i) D (‖w‖⁻¹•w)‖:=hb hW;rw[map_smul,norm_smul,norm_inv,norm_norm] at h1;have h:=(le_inv_mul_iff₀ (norm_pos_iff.mpr hw)).mp h1;rwa[mul_comm] at h
  have gL:∀ᶠ uv:E 4×E 4 in nhds (D,D),‖F i uv.1-F i uv.2-fderiv Rl (F i) D (uv.1-uv.2)‖ ≤(c/2)*‖uv.1-uv.2‖ :=cV.isLittleO.bound (by positivity:0< c/2)
  have a1:ContinuousAt (aE i) l :=((dX i).continuousOn.continuousAt
      ((isOpen_ne.preimage ((af i).comp az)).mem_nhds Q))
  have hf:Tendsto (fun m=>aE i (pf (ψ m))) atTop (nhds D) :=a1.tendsto.comp htp';have ht:Tendsto (fun m=>aE i (qf' m)) atTop (nhds D) :=a1.tendsto.comp htq'
  have b2:∀ᶠ m in atTop,(pf (ψ m)).1 i*l.1 i>0 :=(((((af i).comp az).tendsto l).comp htp').mul_const (l.1 i)
      ).eventually ((bV ag dW).mem_nhds (mul_self_pos.mpr Q))
  have b1:∀ᶠ m in atTop,(qf' m).1 i*l.1 i>0 :=(((((af i).comp az).tendsto l).comp htq').mul_const (l.1 i)
      ).eventually ((bV ag dW).mem_nhds (mul_self_pos.mpr Q))
  have fX:=(hf.prodMk_nhds ht).eventually gL;obtain⟨m,hP,ih,hC⟩:=(b2.and (b1.and fX)).exists;have fn:(pf (ψ m)).1 i≠0:=fun h=>(by simp[h] at hP);have fP:(qf' m).1 i≠0:=fun h=>by simp[h] at ih
  have hqu':bK (qf' m).1 (qf' m).1=1:=by
    dsimp [qf'];split_ifs
    · exact fl (ψ m)
    · convert fl (ψ m) using 1;dsimp [bK];ring
  have hquy':bK (qf' m).1 (qf' m).2=0:=by
    dsimp [qf'];split_ifs
    · exact fN (ψ m)
    · convert fN (ψ m) using 1;dsimp [bK];ring
  have hV:F i (aE i (pf (ψ m)))=cI (pf (ψ m)):=by
    dsimp [F];rcases cH i (hpu (ψ m)) (hpuy (ψ m)) fn with h|h
    · rw[h]
    · rw[h,go]
  have hX:F i (aE i (qf' m))=cI (pf (ψ m)):=by
    dsimp [F]
    have hB:cI (qf' m)=cI (pf (ψ m)):=by
      dsimp [qf'];split_ifs
      · exact(heqf (ψ m)).symm
      · rw[go];exact(heqf (ψ m)).symm
    rcases cH i hqu' hquy' fP with h|h
    · rw[h,hB]
    · rw[h,go,hB]
  dsimp at hC;rw[hV,hX,sub_self,zero_sub,norm_neg] at hC;have hL:=hU (aE i (pf (ψ m))-aE i (qf' m));have e0:‖aE i (pf (ψ m))-aE i (qf' m)‖=0:=(by nlinarith[norm_nonneg (aE i (pf (ψ m))-aE i (qf' m))]);have hj:aE i (pf (ψ m))=aE i (qf' m) :=sub_eq_zero.mp (norm_eq_zero.mp e0);have W:aw i (aE i (pf (ψ m))) =aw i (aE i (qf' m)):=am (aw i) hj
  have ho:qf (ψ m)=pf (ψ m)∨qf (ψ m)=-pf (ψ m):=by
    have h1:qf' m=pf (ψ m)∨qf' m=-pf (ψ m):=by
      rcases cH i (hpu (ψ m)) (hpuy (ψ m)) fn with e1|e1 <;>
        rcases cH i hqu' hquy' fP with e2|e2
      · left;exact e2.symm.trans (W.symm.trans e1)
      · right;rw[←neg_eq_iff_eq_neg];exact e2.symm.trans (W.symm.trans e1)
      · right;exact e2.symm.trans (W.symm.trans e1)
      · left;exact neg_injective (e2.symm.trans (W.symm.trans e1))
    dsimp [qf'] at h1;split_ifs at h1
    · exact h1
    · rcases h1 with e|e
      · right;exact neg_eq_iff_eq_neg.mp e
      · left;exact neg_injective e
  exact ho.elim (dp (ψ m)) (dw (ψ m))
 obtain⟨r,hr,db,eV⟩:=fY;let R:iQ:=⟨r,hr⟩;have cU:r≤1/2:=le_trans db b3;refine⟨R,fa hr cU (fun a b h=>eV b a h.symm),?_⟩
 ·
  intro x
  obtain⟨i,hidx⟩:∃i:Fin 3,x∈eF r i ∧(aF R.pos i x) 0^2+(aF R.pos i x) 1^2≤3/4:=by
    refine inductionOn x fun p=>?_;have hu:=p.2.1;dsimp [bK] at hu;have hM:∃i:Fin 3,1/4≤p.1.1 i^2:=by by_contra P;push Not at P;linarith[P 0,P 1,P 2]
    rcases hM with⟨i,hi⟩
    have hF:p.1.1 i≠0:=fun h=>(by rw[h] at hi;norm_num at hi);refine⟨i,hF,?_⟩
    change (if p.1.1 i=0 then (0:E 4) else aE i p.1) 0^2 +
      (if p.1.1 i=0 then (0:E 4) else aE i p.1) 1^2≤3/4
    rw[aR hF];set s:Rl:=if 0< p.1.1 i then 1 else -1;have cs:s^2=1:=(by dsimp [s];split_ifs<;>norm_num);obtain⟨r0,r1,_,_⟩:=cP i p.1;have gv:(if 0< p.1.1 i then (1:Rl) else -1)=s:=rfl;rw[r0,r1,gv]
    have hz:∀a b:Rl,(s*a)^2+(s*b)^2=a^2+b^2:=fun a b=>by
      calc (s*a)^2+(s*b)^2=s^2*(a^2+b^2):=by ring
        _=a^2+b^2:=by rw[cs,one_mul]
    rw[hz]
    fin_cases i<;>(dsimp only [zero_eta,mk_one,reduceFinMk,isValue,dB,dA] at hi ⊢;linarith)
  let e:=aF R.pos i;let K:E 4:=e x;have dz:K∈cG r:=e.map_source hidx.1
  have hh:K 2^2+K 3^2≤G^2:=by
    have iV:0≤(K 0*K 2+K 1*K 3)^2/(1-K 0^2-K 1^2) :=ic (aq _) (by linarith[dz.1])
    have:r^2≤G^2:=sq_le_sq' (by linarith) db
    linarith[dz.2]
  have cW:(bO R∘(aF R.pos i).symm) =ᶠ[nhds K] F i:=by
    filter_upwards [(cq r).mem_nhds dz] with v hv
    exact am (bO R) (cf R.pos i hv)
  let j:=eT r x;let A:=aF R.pos j;have hR:@chartAt (E 4) _ (eN R) _ (instChartedMTube R) x=A:=rfl;have ba:x∈A.source:=hR ▸ (instChartedMTube R).mem_chart_source x
  have b0:∀ (R0:iQ) (x0:eN R0),(mfderiv (model 4) (model 8) (bO R0) x0:E 4 →L[Rl] E 8) =fderiv Rl (bO R0∘(aF R0.pos (eT R0.val x0)).symm)
         (aF R0.pos (eT R0.val x0) x0):=fun R0 x0=>by
    have hk:MDifferentiableAt (model 4) (model 8) (bO R0) x0 :=((fe R0).mdifferentiable (by simp)).mdifferentiableAt;have hp:chartAt (E 4) x0=aF R0.pos (eT R0.val x0):=rfl;simp only [mfderiv,hk,↓reduceIte,writtenInExtChartAt,extChartAt,hp,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Set.range_id,fderivWithin_univ,Function.comp_id,Function.id_comp]
    rfl
  have hy:=b0 R x
  have Z:∀ (a b:Fin 3) (w:E 4),w∈(aF R.pos a).target ->(aF R.pos a).symm w∈(aF R.pos b).source ->bx Rl ((aF R.pos b)∘(aF R.pos a).symm) w:=by
    intro a b w hT h4;let S:=(aF R.pos a).symm ⁻¹' (aF R.pos b).source∩cG r
    have hY:IsOpen S:=by
      dsimp only [S];rw[inter_comm]
      exact(aF R.pos a).continuousOn_invFun.isOpen_inter_preimage
        (cq r) (d2 r b)
    have fq:Set.MapsTo (aw a) S {p:cv|p.1 b≠0}:=fun u hu=>by
      have h1:eP R.pos a u∈eF r b:=hu.1;rwa[cf R.pos a hu.2] at h1
    have fk:ContDiffOn Rl ∞ ((aF R.pos b)∘(aF R.pos a).symm) S :=((dX b).comp ((cl a).mono fun u hu=>hu.2.1)
        fq).congr fun u hu=>by
        change d3 r b (eP R.pos a u)=aE b (aw a u);rw[cf R.pos a hu.2];exact aR (fq hu)
    exact(fk.contDiffAt (hY.mem_nhds ⟨h4,hT⟩)).differentiableAt (by simp)
  have g4:e.symm K=x:=e.left_inv hidx.1;have c0:bx Rl (A∘e.symm) K:=Z i j K dz (by rw[g4];exact ba)
  have gR:bx Rl (e∘A.symm) (A x) :=
    Z j i (A x) (A.map_source ba) (by rw[A.left_inv ba];exact hidx.1)
  have cw:IsOpen (e.symm ⁻¹' A.source∩cG r):=(by rw[inter_comm];exact e.continuousOn_invFun.isOpen_inter_preimage (cq r) (d2 r j));have cL:IsOpen (A.symm ⁻¹' e.source∩cG r):=by rw[inter_comm];exact A.continuousOn_invFun.isOpen_inter_preimage (cq r) (d2 r i)
  have c1:(fderiv Rl (A∘e.symm) K).comp (fderiv Rl (e∘A.symm) (A x)) =ContinuousLinearMap.id Rl (E 4):=by
    have h1:fderiv Rl ((A∘e.symm)∘(e∘A.symm)) (A x) =(fderiv Rl (A∘e.symm) K).comp (fderiv Rl (e∘A.symm) (A x)):=by
      have heq0:(e∘A.symm) (A x)=K:=by simp[Function.comp_apply,A.left_inv ba,K]
      have ha:=fderiv_comp (A x) (show bx Rl (A∘e.symm) ((e∘A.symm) (A x))
        from heq0.symm ▸ c0) gR
      rwa[heq0] at ha
    have g2:((A∘e.symm)∘(e∘A.symm)) =ᶠ[nhds (A x)] id:=by
      have gU:A.symm (A x)∈e.source:=by rw[A.left_inv ba];exact hidx.1
      filter_upwards [cL.mem_nhds ⟨gU,A.map_source ba⟩] with u hu
      simp only [Function.comp_apply,id_eq,e.left_inv hu.1,A.right_inv hu.2]
    exact h1.symm.trans (g2.fderiv_eq.trans fderiv_fun_id)
  have bu:bx Rl (bO R∘A.symm) (A x):=by
    have hd:(bO R∘A.symm) =ᶠ[nhds (A x)] F j:=by
      filter_upwards [(cq r).mem_nhds (A.map_source ba)] with u hu
      exact am (bO R) (cf R.pos j hu)
    exact(((av j).contDiffAt (a0.mem_nhds (A.map_source ba).1)).differentiableAt
      (by simp)).congr_of_eventuallyEq hd
  have cR:fderiv Rl (F i) K =(fderiv Rl (bO R∘A.symm) (A x)).comp (fderiv Rl (A∘e.symm) K):=by
    have h1:fderiv Rl ((bO R∘A.symm)∘(A∘e.symm)) K =(fderiv Rl (bO R∘A.symm) (A x)).comp (fderiv Rl (A∘e.symm) K):=by
      have heq1:(A∘e.symm) K=A x:=am A g4
      have ha:=fderiv_comp K (show bx Rl (bO R∘A.symm) ((A∘e.symm) K)
        from heq1.symm ▸ bu) c0
      rwa[heq1] at ha
    have g2:((bO R∘A.symm)∘(A∘e.symm)) =ᶠ[nhds K] (bO R∘e.symm):=by
      have f1:e.symm K∈A.source:=by rw[g4];exact ba
      filter_upwards [cw.mem_nhds ⟨f1,dz⟩] with u hu
      simp only [Function.comp_apply,A.left_inv hu.1]
    exact(cW.symm.fderiv_eq).trans (g2.symm.fderiv_eq.trans h1)
  intro hs hx hu;let u₁':E 4:=hs;let u₂':E 4:=hx
  have hu':fderiv Rl (bO R∘A.symm) (A x) u₁' =
      fderiv Rl (bO R∘A.symm) (A x) u₂':=by rw[←hy];exact hu
  let dy:E 4:=fderiv Rl (e∘A.symm) (A x) u₁';let du:E 4:=fderiv Rl (e∘A.symm) (A x) u₂';have hI:fderiv Rl (A∘e.symm) K dy=u₁':=am (fun L=>L u₁') c1;have hH:fderiv Rl (A∘e.symm) K du=u₂':=am (fun L=>L u₂') c1;have hg:fderiv Rl (F i) K dy=fderiv Rl (F i) K du:=(by rw[cR];simp only [ContinuousLinearMap.comp_apply,hI,hH,hu']);have hn:dy=du:=Y i K hidx.2 hh hg;change u₁'=u₂';rw[←hI,←hH,hn]
lemma jk
  (e:∀x y:Fin 3->Rl,x 0^2+x 1^2+x 2^2=1->y 0^2+y 1^2+y 2^2=1 ->dh (fun k=>(x k:Cpx))=dh (fun k=>(y k:Cpx)) ->y=x∨y=-x)
  (i:∀ (x:Fin 3->Rl) (w:Fin 3->Cpx),x 0^2+x 1^2+x 2^2=1 ->(x 0:Cpx)*w 0+(x 1:Cpx)*w 1+(x 2:Cpx)*w 2=0 ->dJ (fun k=>(x k:Cpx)) w=0->w=0) :
  ∃R:iQ,IsEmbedding (bO R) ∧(∀x:eN R,b8 (mfderiv (model 4) (model 8) (bO R) x)):=by
 obtain⟨l,j,h,c⟩:=gP i;exact ii e l j h c
def kP:Type := {v:Fin 3->Rl // ∑i:Fin 3,v i^2=1}
private instance:ai kP:=inferInstanceAs (ai (Subtype _))
def ji:Setoid kP where
  r u v:=u.1=v.1∨u.1=-v.1
  iseqv:=⟨fun _=>ce rfl,fun h=>h.elim (fun e=>ce e.symm) (fun e=>cy (by rw[e,neg_neg])),fun i j=>by
      rcases i with e1|e1<;>rcases j with c|c
      · exact ce (e1.trans c)
      · exact cy (e1.trans c)
      · exact cy (e1.trans (am Neg.neg c))
      · exact ce (by rw[e1,c,neg_neg])⟩
abbrev kS:Type:=Quotient ji
def km (R:iQ):C(kS,eN R) :=
 ⟨lift
   (fun u:kP=>Quotient.mk (bU R.val)
     ⟨(u.1,0),by have:=u.2;rw[sum_univ_three] at this;dsimp [bK];linarith,
      by simp[bK],by simp[bK];exact cS R.pos⟩)
   (fun a b h=>sound <| by
     rcases h with e|e
     · left;exact b4 e.symm rfl
     · right;exact b4 (show b.1=-a.1 by rw[e,neg_neg]) (by simp)),
  continuous_coinduced_dom.mpr <| continuous_quotient_mk'.comp <|
    ae (continuous_subtype_val.prodMk ag) _⟩
def ff:Type := {x:Fin 2->Rl // x 0^2+x 1^2≤1}
private instance:ai ff:=inferInstanceAs (ai (Subtype _))
def dU (x:ff):ff:=⟨-x.1,by simp;exact x.2⟩
def kH (a b:Rl):aQ (Fin 4) (Fin 4) Rl:=fun i j =>
 match i,j with
 | 0,0=>a^2-b^2|0,1=>2*a*b
 | 1,0=>2*a*b|1,1=>b^2-a^2
 | 2,2=>a^2-b^2|2,3=>2*a*b
 | 3,2=>2*a*b|3,3=>b^2-a^2
 | _,_=>0
lemma eb (R:iQ) {N:ℕ} (f:eN R->E N)
  (K:ContMDiff (model 4) (model N) ∞ f) (c:Fin 3) :
  ContDiffOn Rl ∞ (f∘(aF R.pos c).symm) (cG R.val):=fun v G=>by
 let q:eN R:=(aF R.pos c).symm v;let j:Fin 3:=eT R.val q;have H:q∈(aF R.pos c).source:=(aF R.pos c).map_target G;have l:q∈(aF R.pos j).source:=mem_chart_source (E 4) q;have D:ContDiffAt Rl ∞ (f∘(aF R.pos j).symm) ((aF R.pos j) q):=by have F:chartAt (E 4) q=aF R.pos j:=rfl;have A:=(contMDiffAt_iff.mp (K q)).2;simp only [extChartAt,F,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Set.range_id,Function.comp_id,Function.id_comp] at A;exact A.contDiffAt Filter.univ_mem
 have B:ContDiffOn Rl ∞ ((aF R.pos j)∘(aF R.pos c).symm)
   ((aF R.pos c).symm ⁻¹' (aF R.pos j).source∩cG R.val):=by
  have o:Set.MapsTo (aw c)
    ((aF R.pos c).symm ⁻¹' (aF R.pos j).source∩cG R.val)
    {p:cv|p.1 j≠0}:=fun w i=>by
   have L:eP R.pos c w∈eF R.val j:=i.1;rwa[cf R.pos c i.2] at L
  exact((dX j).comp ((cl c).mono fun w i=>i.2.1)
   o).congr fun w i=>by
   change d3 R.val j (eP R.pos c w)=aE j (aw c w);rw[cf R.pos c i.2];exact aR (o i)
 have e:IsOpen ((aF R.pos c).symm ⁻¹' (aF R.pos j).source∩cG R.val):=by
  rw[inter_comm]
  exact(aF R.pos c).continuousOn_invFun.isOpen_inter_preimage
   (cq R.val) (d2 R.val j)
 have h:ContDiffAt Rl ∞ ((aF R.pos j)∘(aF R.pos c).symm) v :=B.contDiffAt (e.mem_nhds ⟨l,G⟩);have u:ContDiffAt Rl ∞ ((f∘(aF R.pos j).symm) ∘((aF R.pos j)∘(aF R.pos c).symm)) v:=D.comp v h
 exact(u.congr_of_eventuallyEq (by
  filter_upwards [e.mem_nhds ⟨l,G⟩] with w i
  have y:(aF R.pos c).symm w∈(aF R.pos j).source:=i.1;exact(am f ((aF R.pos j).left_inv y)).symm)).contDiffWithinAt
def eI (R:iQ) (u q o:Fin 3->Rl)
  (c:(∑i,u i^2=1)∧(∑i,q i^2=1)∧(∑i,o i^2=1) ∧(∑i,u i*q i=0)∧(∑i,u i*o i=0)∧(∑i,q i*o i=0))
  (j:Fin 4) (t:Rl):dD R.val :=
 let e:Fin 3->Rl:=if j=0∨j=2 then q else o;have v:bK u u=1:=by have:=c.1;rw[sum_univ_three] at this;dsimp [bK];linarith
 have l:bK e e=1:=by
  dsimp [e];split_ifs
  · have:=c.2.1;rw[sum_univ_three] at this;dsimp [bK];linarith
  · have:=c.2.2.1;rw[sum_univ_three] at this;dsimp [bK];linarith
 have h:bK u e=0:=by
  dsimp [e];split_ifs
  · have:=c.2.2.2.1;rw[sum_univ_three] at this;dsimp [bK];linarith
  · have:=c.2.2.2.2.1;rw[sum_univ_three] at this;dsimp [bK];linarith
 if j.1<2 then
  ⟨(cos t•u+sin t•e,0),
   by
     dsimp [bK] at v l h ⊢
     calc _=cos t^2*(u 0*u 0+u 1*u 1+u 2*u 2) +
       sin t^2*(e 0*e 0+e 1*e 1+e 2*e 2) +
       2*cos t*sin t*(u 0*e 0+u 1*e 1+u 2*e 2):=by ring
      _=1:=by rw[v,l,h];linarith[dm t],
   by simp[bK],by simp[bK];exact cS R.pos⟩
 else
  ⟨(u,(R.val/2*sin t)•e),v,
   by dsimp [bK] at h ⊢;linear_combination (R.val/2*sin t)*h,
   by
     dsimp [bK] at l ⊢
     have w:(R.val/2*sin t*e 0)*(R.val/2*sin t*e 0) +(R.val/2*sin t*e 1)*(R.val/2*sin t*e 1) +(R.val/2*sin t*e 2)*(R.val/2*sin t*e 2) =(R.val/2)^2*sin t^2:=by
      calc _=(R.val/2*sin t)^2*(e 0*e 0+e 1*e 1+e 2*e 2):=by ring
       _=_:=by rw[l];ring
     rw[w];nlinarith[Real.sin_sq_le_one t,cS R.pos]⟩
def cN (R:iQ) (c:Fin 3) (s:Rl) (h e:Fin 3->Rl) (j:Fin 4):E 4 :=
 match j with
 | 0=>toLp 2 ![s*h (dB c),s*h (dA c),0,0]
 | 1=>toLp 2 ![s*e (dB c),s*e (dA c),0,0]
 | 2=>toLp 2 ![0,0,s*(R.val/2*h (dB c)),s*(R.val/2*h (dA c))]
 | 3=>toLp 2 ![0,0,s*(R.val/2*e (dB c)),s*(R.val/2*e (dA c))]
lemma jE (R:iQ) {N:ℕ} (f:eN R->E N) (hf:ContMDiff (model 4) (model N) ∞ f)
  (u A y:Fin 3->Rl)
  (o:(∑i,u i^2=1)∧(∑i,A i^2=1)∧(∑i,y i^2=1) ∧(∑i,u i*A i=0)∧(∑i,u i*y i=0)∧(∑i,A i*y i=0))
  (h:Fin 3) (s:Rl) (hs:s=1∨s=-1) (W:0< s*u h)
  (i:Fin N) (j:Fin 4) :
  deriv (fun t:Rl=>(f (Quotient.mk (bU R.val)
   (eI R u A y o j t))).ofLp i) 0 =
  (fderiv Rl (f∘(aF R.pos h).symm)
   (toLp 2 ![s*u (dB h),s*u (dA h),0,0])
   (cN R h s A y j)).ofLp i:=by
 let Y:E 4:=toLp 2 ![s*u (dB h),s*u (dA h),0,0];let w:Rl->cv:=fun t=>(eI R u A y o j t).1;let l:Rl->E 4:=fun t =>toLp 2 ![s*(w t).1 (dB h),s*(w t).1 (dA h),s*(w t).2 (dB h),s*(w t).2 (dA h)]
 have S:∀t,w t =
   match j with
   | 0=>(cos t•u+sin t•A,0)
   | 1=>(cos t•u+sin t•y,0)
   | 2=>(u,(R.val/2*sin t)•A)
   | 3=>(u,(R.val/2*sin t)•y):=fun t=>by fin_cases j<;>rfl
 have H:ak (fun t:Rl=>s*(w t).1 h):=by
  simp_rw[S]
  fin_cases j <;>
   (dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul];
    first
    | exact ar ((continuous_cos.mul ag).add
        (continuous_sin.mul ag))
    | exact ag)
 have bi:0< s*(w 0).1 h:=by rw[S 0];fin_cases j<;>simpa using W
 have K:∀ᶠ t:Rl in nhds 0,f (Quotient.mk (bU R.val) (eI R u A y o j t)) =(f∘(aF R.pos h).symm) (l t):=by
  filter_upwards [(bV ag H).mem_nhds bi] with t (Z:0<_)
  have a2:(w t).1 h≠0:=fun e=>by rw[e,mul_zero] at Z;linarith
  have q:(if 0<(w t).1 h then (1:Rl) else -1)=s:=by
   rcases hs with v|v
   · rw[v,one_mul] at Z;exact(bn Z).trans v.symm
   · rw[v] at Z;exact(aR (not_lt.mpr (aT (by linarith)))).trans v.symm
  have a3:d3 R.val h (Quotient.mk _ (eI R u A y o j t))=l t:=by
   change (if(w t).1 h=0 then 0 else aE h (w t))=l t;rw[aR a2];obtain⟨r0,r1,r2,r3⟩:=cP h (w t);ext k;fin_cases k
   · exact r0.trans (by rw[q];rfl)
   · exact r1.trans (by rw[q];rfl)
   · exact r2.trans (by rw[q];rfl)
   · exact r3.trans (by rw[q];rfl)
  have a0:Quotient.mk (bU R.val) (eI R u A y o j t) ∈
     (aF R.pos h).source:=a2
  have b0:=(aF R.pos h).left_inv a0;change f _=f ((aF R.pos h).symm (l t));rw[←a3];exact am f b0.symm
 have bj:l 0=Y:=by
  ext k;change (l 0) k=Y k;dsimp only [l,Y];rw[S 0]
  fin_cases j<;>fin_cases k<;>simp
 have B:∀a b:Rl,bT (fun t:Rl=>s*(cos t*a+sin t*b)) (s*b) 0:=fun a b=>by
  have h1:=(((Real.hasDerivAt_cos 0).mul_const a).add
   ((Real.hasDerivAt_sin 0).mul_const b)).const_mul s
  exact h1.congr_deriv (by rw[Real.sin_zero,Real.cos_zero];ring)
 have Q:∀b:Rl,bT (fun t:Rl=>s*(R.val/2*sin t*b))
     (s*(R.val/2*b)) 0:=fun b =>
  ((((Real.hasDerivAt_sin 0).const_mul (R.val/2)).mul_const b).const_mul s).congr_deriv
   (by rw[Real.cos_zero];ring)
 have av:bT (fun _:Rl=>s*(0:Rl)) 0 0:=by simpa only [mul_zero] using hasDerivAt_const (0:Rl) (0:Rl)
 have D:bT l (cN R h s A y j) 0:=by
  have b1:bT (fun t=>(l t).ofLp) (cN R h s A y j).ofLp 0:=by
   refine hasDerivAt_pi.mpr fun k=>?_;have a1:(fun t=>(l t).ofLp k)=fun t =>(![s*(w t).1 (dB h),s*(w t).1 (dA h),s*(w t).2 (dB h),s*(w t).2 (dA h)]:Fin 4->Rl) k:=rfl;rw[a1];simp_rw[S];have F:∀c:Rl,bT (fun _:Rl=>s*c) 0 0:=fun c =>hasDerivAt_const (0:Rl) (s*c)
   fin_cases j<;>fin_cases k <;>
     (dsimp only [zero_eta,mk_one,reduceFinMk,isValue,cons_val_zero,cons_val_one,cons_val,
        Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,cN,WithLp.ofLp_toLp];
      first|exact B _ _|exact(Q _).congr_deriv (by ring)|exact F _)
  let G:(Fin 4->Rl) →L[Rl] E 4 :=LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 Rl (Fin 4->Rl)).symm.toLinearMap;exact G.hasFDerivAt.comp_hasDerivAt 0 b1
 have O:Y∈cG R.val:=by
  have hu:=o.1;rw[sum_univ_three] at hu;have bu:s^2=1:=by rcases hs with v|v<;>rw[v]<;>norm_num
  have ba:0<(s*u h)^2:=cS W;refine⟨?_,by simp[Y];exact cS R.pos⟩
  have b2:(s*u 0)^2+(s*u 1)^2+(s*u 2)^2=1:=by
   calc _=s^2*(u 0^2+u 1^2+u 2^2):=by ring
     _=1:=by rw[bu,hu,one_mul]
  fin_cases h<;>(change (s*_)^2+(s*_)^2<1;dsimp [dB,dA] at ba ⊢;linarith)
 have P:ContDiffAt Rl ∞ (f∘(aF R.pos h).symm) Y :=(eb R f hf h).contDiffAt ((cq R.val).mem_nhds O)
 have h1:bT ((f∘(aF R.pos h).symm)∘l)
   (fderiv Rl (f∘(aF R.pos h).symm) Y (cN R h s A y j)) 0 :=
  HasFDerivAt.comp_hasDerivAt (0:Rl)
   (by rw[bj];exact(P.differentiableAt (by simp)).hasFDerivAt) D
 have bc:bT (fun t:Rl=>((f∘(aF R.pos h).symm) (l t)).ofLp i)
   ((fderiv Rl (f∘(aF R.pos h).symm) Y (cN R h s A y j)).ofLp i) 0 :=
  (EuclideanSpace.proj i:E N →L[Rl] Rl).hasFDerivAt.comp_hasDerivAt 0 h1
 exact(bc.congr_of_eventuallyEq
  (K.mono fun t Z=>ap (am WithLp.ofLp Z) i)).deriv
lemma ki {u p q:Fin 3->Rl}
   (F:(∑i,u i^2=1)∧(∑i,p i^2=1)∧(∑i,q i^2=1) ∧(∑i,u i*p i=0)∧(∑i,u i*q i=0)∧(∑i,p i*q i=0))
   (v:Fin 3) :
   (p (dB v)*q (dA v)-p (dA v)*q (dB v))^2=u v^2:=by
 obtain⟨Z,Y,hq,G,K,H⟩:=F;rw[sum_univ_three] at Z Y hq G K H
 have w:∀ (y D B o h c l j e:Rl),y^2+D^2+B^2=1->o^2+h^2+c^2=1 ->l^2+j^2+e^2=1->y*o+D*h+B*c=0 ->y*l+D*j+B*e=0->o*l+h*j+c*e=0 ->(h*e-c*j)^2=y^2:=by
   intro y D B o h c l j e hU hP hQ L O W
   have S:(h*e-c*j)^2+(c*l-o*e)^2+(o*j-h*l)^2=1:=by
    calc _=(o^2+h^2+c^2)*(l^2+j^2+e^2) -
      (o*l+h*j+c*e)^2:=by ring
     _=1:=by rw[hP,hQ,W];norm_num
   have Q:y*(c*l-o*e)-D*(h*e-c*j)=0:=(by linear_combination c*O-e*L);have P:y*(o*j-h*l)-B*(h*e-c*j)=0:=(by linear_combination j*L-h*O);have A:y^2*((h*e-c*j)^2+(c*l-o*e)^2 +(o*j-h*l)^2)=(y^2+D^2+B^2)*(h*e-c*j)^2:=(by linear_combination (y*(c*l-o*e)+D*(h*e-c*j))*Q +(y*(o*j-h*l)+B*(h*e-c*j))*P);rw[S,mul_one,hU,one_mul] at A;exact A.symm
 fin_cases v
 · exact w _ _ _ _ _ _ _ _ _ Z Y hq G K H
 · exact w (u 1) (u 2) (u 0) (p 1) (p 2) (p 0) (q 1) (q 2) (q 0)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
 · exact w (u 2) (u 0) (u 1) (p 2) (p 0) (p 1) (q 2) (q 0) (q 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
lemma jT (R:iQ) {N:ℕ}
   (bJ ca b9:ff->Fin 3->Rl)
   (cL:ak bJ) (bi:ak ca) (bc:ak b9)
   (o:∀x:ff,(∑i,bJ x i^2=1)∧(∑i,ca x i^2=1)∧(∑i,b9 x i^2=1) ∧(∑i,bJ x i*ca x i=0)∧(∑i,bJ x i*b9 x i=0) ∧(∑i,ca x i*b9 x i=0))
   (heq:∀x:ff,x.1 0^2+x.1 1^2=1 ->bJ (dU x)=-bJ x ∧(-ca (dU x)=(x.1 0^2-x.1 1^2)•ca x+(2*x.1 0*x.1 1)•b9 x) ∧(-b9 (dU x)=(2*x.1 0*x.1 1)•ca x+(x.1 1^2-x.1 0^2)•b9 x))
   (f:eN R->E N) (hf:ContMDiff (model 4) (model N) ∞ f) :
   ∃M:C(ff,aQ (Fin N) (Fin 4) Rl),(∀x:ff,x.1 0^2+x.1 1^2=1 ->M (dU x)=M x*kH (x.1 0) (x.1 1)) ∧(∀x:ff,
       let p:eN R:=km R (Quotient.mk ji ⟨bJ x,(o x).1⟩)
       Set.range (M x).mulVec =Set.range (fun v=>WithLp.ofLp (mfderiv (model 4) (model N) f p v))):=by
 let MF:ff->aQ (Fin N) (Fin 4) Rl:=fun x i j =>deriv (fun t:Rl=>(f (Quotient.mk (bU R.val)
     (eI R (bJ x) (ca x) (b9 x) (o x) j t))).ofLp i) 0
 have F:∀ (c:Fin 3) (s:Rl),(s=1∨s=-1)-> ∀x,0< s*bJ x c -> ∀i j,MF x i j=(fderiv Rl (f∘(aF R.pos c).symm)
       (toLp 2 ![s*bJ x (dB c),s*bJ x (dA c),0,0])
       (cN R c s (ca x) (b9 x) j)).ofLp i :=
   fun c s Y x q i j=>jE R f hf _ _ _ (o x) c s Y q i j
 have G:ak MF:=by
   refine an fun i=>an fun j =>continuous_iff_continuousAt.mpr fun B=>?_;obtain⟨c,D⟩:∃c:Fin 3,bJ B c≠0:=by by_contra l;push Not at l;have h:=(o B).1;rw[sum_univ_three,l 0,l 1,l 2] at h;norm_num at h
   let s:Rl:=if 0< bJ B c then 1 else -1;have Y:s=1∨s=-1:=by dsimp [s];split_ifs<;>simp
   have S:0< s*bJ B c:=by
     dsimp [s];split_ifs with h
     · simpa using h
     · have:bJ B c<0:=a4 (not_lt.mp h) D;linarith
   let A:ff->E 4:=fun x =>toLp 2 ![s*bJ x (dB c),s*bJ x (dA c),0,0]
   have P:ak A:=(PiLp.continuous_toLp 2 _).comp (an fun k=>by
     fin_cases k
     · exact ar ((af _).comp cL)
     · exact ar ((af _).comp cL)
     · exact ag
     · exact ag)
   have H:ak (fun x:ff=>cN R c s (ca x) (b9 x) j) :=(PiLp.continuous_toLp 2 _).comp (an fun k=>by
       fin_cases j<;>fin_cases k<;>dsimp [cN] <;>
        first
        | exact ag
        | exact ar ((af _).comp bi)
        | exact ar ((af _).comp bc)
        | exact ar (ar ((af _).comp bi))
        | exact ar (ar ((af _).comp bc)))
   have Q:A B∈cG R.val:=by
     have hu:=(o B).1;rw[sum_univ_three] at hu;have dy:s^2=1:=by rcases Y with hse|hse<;>rw[hse]<;>norm_num
     have db:0<(s*bJ B c)^2:=cS S;refine⟨?_,by simp[A];exact cS R.pos⟩
     have dR:(s*bJ B 0)^2+(s*bJ B 1)^2+(s*bJ B 2)^2=1:=by
       calc _=s^2*(bJ B 0^2+bJ B 1^2+bJ B 2^2):=by ring
        _=1:=by rw[dy,hu,one_mul]
     fin_cases c<;>(change (s*_)^2+(s*_)^2<1;dsimp [dB,dA] at db ⊢;linarith)
   have cw:ContDiffOn Rl ∞ (f∘(aF R.pos c).symm) (cG R.val) :=eb R f hf c;have ba:ContinuousAt (fderiv Rl (f∘(aF R.pos c).symm)) (A B) :=(cw.contDiffAt ((cq R.val).mem_nhds Q)).continuousAt_fderiv (by simp)
   have K:ContinuousAt (fun x:ff =>(fderiv Rl (f∘(aF R.pos c).symm) (A x)
        (cN R c s (ca x) (b9 x) j)).ofLp i) B :=
     (EuclideanSpace.proj i:E N →L[Rl] Rl).continuous.continuousAt.comp
       ((ba.comp P.continuousAt).clm_apply H.continuousAt)
   have bu:IsOpen {x:ff|0< s*bJ x c} :=
     bV ag (ar ((af c).comp cL))
   exact K.congr (by
     filter_upwards [bu.mem_nhds S] with x hx
     exact(F c s Y x hx i j).symm)
 refine⟨⟨MF,G⟩,fun x hx=>?_,fun x=>?_⟩
 · obtain⟨W,Z,a3⟩:=heq x hx;obtain⟨c,D⟩:∃c:Fin 3,bJ x c≠0:=by by_contra l;push Not at l;have h:=(o x).1;rw[sum_univ_three,l 0,l 1,l 2] at h;norm_num at h
   let s:Rl:=if 0< bJ x c then 1 else -1;have Y:s=1∨s=-1:=by dsimp [s];split_ifs<;>simp
   have q:0< s*bJ x c:=by
     dsimp [s];split_ifs with h
     · simpa using h
     · have:bJ x c<0:=a4 (not_lt.mp h) D;linarith
   have du:-s=1∨-s=-1:=by rcases Y with hse|hse<;>rw[hse]<;>simp
   have b0:0<(-s)*bJ (dU x) c:=(by rw[W];change 0<(-s)*(-bJ x c);linarith);have cs:(toLp 2 ![(-s)*bJ (dU x) (dB c),(-s)*bJ (dU x) (dA c),0,0]:E 4) =toLp 2 ![s*bJ x (dB c),s*bJ x (dA c),0,0]:=by rw[W];ext k;fin_cases k<;>dsimp<;>ring
   let L:=fderiv Rl (f∘(aF R.pos c).symm)
     (toLp 2 ![s*bJ x (dB c),s*bJ x (dA c),0,0])
   have c0:∀k,-ca (dU x) k =(x.1 0^2-x.1 1^2)*ca x k+2*x.1 0*x.1 1*b9 x k :=fun k=>(by simpa[mul_assoc] using ap Z k);have c1:∀k,-b9 (dU x) k =2*x.1 0*x.1 1*ca x k+(x.1 1^2-x.1 0^2)*b9 x k :=fun k=>by simpa[mul_assoc] using ap a3 k
   have a0:∀j:Fin 4,cN R c (-s) (ca (dU x)) (b9 (dU x)) j =∑b:Fin 4,kH (x.1 0) (x.1 1) b j•cN R c s (ca x) (b9 x) b:=by
     intro j;ext k;have dL:∀y:Rl,(-s)*y=s*(-y):=fun y=>(by ring);have dv:∀y:Rl,(-s)*(R.val/2*y)=s*(R.val/2*(-y)):=fun y=>(by ring);rw[sum_univ_four];simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
     fin_cases j<;>fin_cases k <;>
       (simp only [zero_eta,mk_one,reduceFinMk,isValue,cN,kH,WithLp.ofLp_toLp,cons_val_zero,
         cons_val_one,cons_val,dv,dL,c0,c1];ring)
   ext i j;change MF (dU x) i j=∑b:Fin 4,MF x i b*kH (x.1 0) (x.1 1) b j;rw[F c (-s) du (dU x) b0 i j,cs];change (L (cN R c (-s) (ca (dU x)) (b9 (dU x)) j)).ofLp i=_;rw[a0 j,map_sum,sum_univ_four,sum_univ_four];simp only [map_smul,F c s Y x q i];simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L];ring
 · intro p;let c:Fin 3:=eT R.val p;have D:bJ x c≠0:=(mem_chart_source (E 4) p:p∈eF R.val c);let s:Rl:=if 0< bJ x c then 1 else -1;have Y:s=1∨s=-1:=by dsimp [s];split_ifs<;>simp
   have q:0< s*bJ x c:=by
     dsimp [s];split_ifs with h
     · simpa using h
     · have:bJ x c<0:=a4 (not_lt.mp h) D;linarith
   let v0:E 4:=toLp 2 ![s*bJ x (dB c),s*bJ x (dA c),0,0]
   have av:chartAt (E 4) p p=v0:=by
     change (if bJ x c=0 then 0 else aE c (bJ x,0))=v0;rw[aR D];obtain⟨r0,r1,r2,r3⟩:=cP c (bJ x,0);ext k;fin_cases k
     · exact r0
     · exact r1
     · exact r2.trans (mul_zero s)
     · exact r3.trans (mul_zero s)
   have dp:MDifferentiableAt (model 4) (model N) f p :=(hf.mdifferentiable (by simp)).mdifferentiableAt
   have cW:(mfderiv (model 4) (model N) f p:E 4 →L[Rl] E N) =fderiv Rl (f∘(aF R.pos c).symm) v0:=by
     have dw:chartAt (E 4) p=aF R.pos c:=rfl;simp only [mfderiv,dp,↓reduceIte,writtenInExtChartAt,extChartAt,dw,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Set.range_id,fderivWithin_univ,Function.comp_id,Function.id_comp,←av]
     rfl
   have bj:∀w:Fin 4->Rl,(MF x).mulVec w =(mfderiv (model 4) (model N) f p
        (∑j:Fin 4,w j•cN R c s (ca x) (b9 x) j)).ofLp:=by
     intro w;funext i;have cU:(MF x).mulVec w i=∑j:Fin 4,MF x i j*w j:=rfl
     have cR:(mfderiv (model 4) (model N) f p
        (∑j:Fin 4,w j•cN R c s (ca x) (b9 x) j)).ofLp i =
        (fderiv Rl (f∘(aF R.pos c).symm) v0
          (∑j:Fin 4,w j•cN R c s (ca x) (b9 x) j)).ofLp i:=by
       rw[←cW];rfl
     rw[cU,cR,map_sum,sum_univ_four,sum_univ_four]
     simp only [map_smul,WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,
       smul_eq_mul,F c s Y x q i];ring
   let a1:=ca x (dB c);let a2:=ca x (dA c);let b1:=b9 x (dB c);let b2:=b9 x (dA c)
   have O:a1*b2-a2*b1≠0:=fun h0=>D <| sq_eq_zero_iff.mp <| by
     rw[←ki (o x) c,h0];norm_num
   have b3:s≠0:=by rcases Y with hse|hse<;>rw[hse]<;>norm_num
   have da:R.val/2≠0:=(by linarith[R.pos]);ext y;constructor
   · rintro ⟨w,rfl⟩;exact⟨_,(bj w).symm⟩
   · rintro ⟨v,rfl⟩
     let v4:E 4:=v;let Δ:=a1*b2-a2*b1;let w:Fin 4->Rl :=![s⁻¹*((b2*v4 0-b1*v4 1)/Δ),s⁻¹*((-a2*v4 0+a1*v4 1)/Δ),(s*(R.val/2))⁻¹*((b2*v4 2-b1*v4 3)/Δ),(s*(R.val/2))⁻¹*((-a2*v4 2+a1*v4 3)/Δ)]
     have cV:(∑j:Fin 4,w j•cN R c s (ca x) (b9 x) j:E 4)=v4:=by
       ext k;rw[sum_univ_four];simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul];have dz:R.val≠0:=bG R.pos;have c2:ca x (dB c)*b9 x (dA c) -ca x (dA c)*b9 x (dB c)≠0:=O;have hdn':b9 x (dA c)*ca x (dB c) -b9 x (dB c)*ca x (dA c)≠0:=fun e=>c2 (by linarith)
       fin_cases k <;>
        (simp only [zero_eta,mk_one,reduceFinMk,isValue,w,cN,Δ,a1,a2,b1,b2,WithLp.ofLp_toLp,cons_val_zero,cons_val_one,cons_val,
            mul_zero,add_zero,zero_add];
         field_simp[b3,dz,c2,hdn'];ring)
     exact⟨w,(bj w).trans (am (fun u:E 4=>(mfderiv (model 4) (model N) f p u).ofLp) cV)⟩
end kU
namespace kV
lemma ek {d N:ℕ} (A:aQ (Fin N) (Fin d) Rl) (Q:aQ (Fin d) (Fin d) Rl) :
  plucker (A*Q)=Q.det•plucker A:=by
 funext j;change ((A*Q).submatrix j id).det=Q.det*(A.submatrix j id).det;have h:(A*Q).submatrix j id=A.submatrix j id*Q:=(by ext a b;simp[submatrix,mul_apply]);rw[h,det_mul,mul_comm]
lemma ip (d N:ℕ) :
  ak (plucker:aQ (Fin N) (Fin d) Rl->((Fin d↪Fin N)->Rl)) :=
 an fun j=>Continuous.matrix_det <|
  an fun a=>an fun b =>(af b).comp ((af (j a)).comp dW)
def cM {d N:ℕ} (A:aJ d N):bk d N :=
 ⟨plucker A.1,A.1,A.2,rfl⟩
lemma h5 (d N:ℕ):ak (cM (d:=d) (N:=N)) :=ae ((ip d N).comp ac) _
lemma jU {d N:ℕ} (A:aJ d N):plucker A.1≠0:=by
 have Y:b8 A.1.mulVec:=fun u v Q=>by
  have K:=am A.1ᵀ.mulVec Q;rw[cd,cd,A.2,Matrix.one_mulVec,Matrix.one_mulVec] at K;exact K
 have o:gj A.1ᵀ.mulVec:=fun w =>
  ⟨A.1.mulVec w,by rw[cd,A.2,Matrix.one_mulVec]⟩
 have B:Submodule.span Rl (Set.range fun i:Fin N=>(fun a:Fin d=>A.1 i a))=⊤:=by
  rw[eq_top_iff];intro w _;obtain⟨c,hc⟩:=o w
  have F:w=∑i:Fin N,c i•(fun a:Fin d=>A.1 i a):=by
   funext a;have:=ap hc a
   simpa[mulVec,dotProduct,mul_comm] using this.symm
  rw[F];exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 obtain⟨s,e,H,G⟩:=exists_linearIndependent Rl
  (Set.range fun i:Fin N=>(fun a:Fin d=>A.1 i a))
 rw[B] at H;let b:Module.Basis s Rl (Fin d->Rl):=Module.Basis.mk G (by rw[Subtype.range_coe_subtype];exact le_of_eq H.symm);have l:s.Finite:=Set.Finite.subset (Set.finite_range _) e;let _:Fintype s:=l.fintype
 have y:Fintype.card s=d:=by
  have:=Module.finrank_eq_card_basis b
  simpa[Module.finrank_fintype_fun_eq_card] using this.symm
 let h:Fin d≃s:=(Fintype.equivFinOfCardEq y).symm
 choose rowf hrowf using fun a:Fin d=>e (h a).2
 have hli':LinearIndependent Rl (fun a:Fin d=>fun k:Fin d=>A.1 (rowf a) k):=by
  have K:LinearIndependent Rl (fun a:Fin d=>(h a).1):=G.comp h h.injective
  convert K using 1;funext a;exact hrowf a
 have q:b8 rowf:=fun S W he =>
  hli'.injective (by funext k;rw[he])
 let j:Fin d↪Fin N:=⟨rowf,q⟩;intro O;have Z:(A.1.submatrix j id).det=0:=ap O j;have D:(A.1.submatrix j id)ᵀ.det=0:=(by rwa[det_transpose]);obtain⟨c,P,L⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr D;refine P (funext fun a=>Fintype.linearIndependent_iff.mp hli' c ?_ a);funext k
 have:=ap L k
 simpa[j,mulVec,dotProduct,submatrix,mul_comm] using this
lemma gw {d N:ℕ} (A B:aJ d N)
   (l:Set.range A.1.mulVec=Set.range B.1.mulVec) :
   plucker B.1=plucker A.1∨plucker B.1=-plucker A.1:=by
 let Q:aQ (Fin d) (Fin d) Rl:=A.1ᵀ*B.1
 have h:A.1*Q=B.1:=by
   apply Matrix.ext_of_mulVec_single;intro k;have e:B.1.mulVec (Pi.single k 1)∈Set.range A.1.mulVec:=(by rw[l];exact⟨Pi.single k 1,rfl⟩);rcases e with⟨u,j⟩
   calc (A.1*(A.1ᵀ*B.1)).mulVec (Pi.single k 1)
     = A.1.mulVec (A.1ᵀ.mulVec (B.1.mulVec (Pi.single k 1))):=by simp only [cd]
    _=A.1.mulVec ((A.1ᵀ*A.1).mulVec u):=by rw[←j,←cd]
    _=B.1.mulVec (Pi.single k 1):=by rw[A.2,Matrix.one_mulVec,j]
 have o:Qᵀ*Q=1:=by
   calc Qᵀ*Q=B.1ᵀ*(A.1*Q):=by simp[Q,transpose_mul,Matrix.mul_assoc]
    _=B.1ᵀ*B.1:=by rw[h]
    _=1:=B.2
 have c:Q.det^2=1:=by
   have:=am Matrix.det o
   rw[det_mul,det_transpose,det_one] at this;rwa[sq]
 rw[←h,ek];rcases sq_eq_one_iff.mp c with i|i
 · left;rw[i,one_smul]
 · right;rw[i,neg_one_smul]
def aC (m:ℕ):Rl:=(Nat.centralBinom m:Rl)/(4:Rl)^m
lemma dg (m:ℕ):0≤aC m∧aC m≤1:=by
  refine⟨by unfold aC;positivity,?_⟩;unfold aC;rw[i8 (by positivity)]
  have h:Nat.centralBinom m≤4^m:=by
    calc Nat.centralBinom m=Nat.choose (2*m) m:=rfl
      _≤∑k∈Finset.range (2*m+1),Nat.choose (2*m) k :=single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _=2^(2*m):=Nat.sum_range_choose (2*m)
      _=4^m:=by rw[pow_mul];norm_num
  exact_mod_cast h
lemma fj (m:ℕ) :
  ∑p∈cb m,aC p.1*aC p.2=1:=by
 have j:∀k:ℕ,((k:Rl)+1)*aC (k+1)=((k:Rl)+1/2)*aC k:=by
  intro k;unfold aC;have h:((k+1:ℕ):Rl)*(Nat.centralBinom (k+1):Rl) =2*(2*(k:Rl)+1)*(Nat.centralBinom k:Rl):=by exact_mod_cast Nat.succ_mul_centralBinom_succ k
  push_cast at h;rw[pow_succ];field_simp;linarith
 induction m with
 | zero=>simp[aC,Nat.centralBinom]
 | succ k y =>
  have c:(∑p∈cb (k+1),(p.1:Rl)*(aC p.1*aC p.2)) =∑q∈cb k,(((q.1:Rl)+1/2)*(aC q.1*aC q.2)):=by
   rw[Finset.Nat.sum_antidiagonal_succ];simp only [Nat.cast_zero,zero_mul,zero_add];refine au rfl fun q _=>?_;have w:=j q.1
   calc ((q.1+1:ℕ):Rl)*(aC (q.1+1)*aC q.2)
     = (((q.1:Rl)+1)*aC (q.1+1))*aC q.2:=by push_cast;ring
    _=((q.1:Rl)+1/2)*(aC q.1*aC q.2):=by rw[w];ring
  have i:(∑q∈cb k,(q.1:Rl)*(aC q.1*aC q.2)) =∑q∈cb k,(q.2:Rl)*(aC q.1*aC q.2):=by
   refine Finset.sum_bij (fun q _=>(q.2,q.1))
    (fun q o=>mem_antidiagonal.2 (by have:=(by simpa only [fb] using o);omega))
    (fun _ _ _ _ h=>b4 (am Prod.snd h) (am Prod.fst h))
    (fun q o=>⟨(q.2,q.1),mem_antidiagonal.2
     (by have:=(by simpa only [fb] using o);omega),rfl⟩)
    (fun q _=>by dsimp;ring)
  have A:2*(∑q∈cb k,((q.1:Rl)+1/2)*(aC q.1*aC q.2)) =((k:Rl)+1)*(∑q∈cb k,aC q.1*aC q.2):=by
   calc 2*(∑q∈cb k,((q.1:Rl)+1/2)*(aC q.1*aC q.2))
     = (∑q∈cb k,(q.1:Rl)*(aC q.1*aC q.2)) +(∑q∈cb k,(q.2:Rl)*(aC q.1*aC q.2)) +(∑q∈cb k,aC q.1*aC q.2):=by rw[←i,←sum_add_distrib,←sum_add_distrib,mul_sum];exact au rfl fun q _=>by ring
    _=∑q∈cb k,((k:Rl)+1)*(aC q.1*aC q.2):=by
          rw[←sum_add_distrib,←sum_add_distrib];refine au rfl fun q o=>?_
          have:(q.1:Rl)+(q.2:Rl)=(k:Rl):=by exact_mod_cast (by simpa only [fb] using o)
          calc _=((q.1:Rl)+(q.2:Rl)+1)*(aC q.1*aC q.2):=by ring
           _=_:=by rw[this]
    _=_:=(mul_sum _ _ _).symm
  have e:2*(∑p∈cb (k+1),(p.1:Rl)*(aC p.1*aC p.2)) =((k:Rl)+1)*(∑p∈cb (k+1),aC p.1*aC p.2):=by
   have B:(∑p∈cb (k+1),(p.1:Rl)*(aC p.1*aC p.2)) =∑p∈cb (k+1),(p.2:Rl)*(aC p.1*aC p.2):=by
    refine Finset.sum_bij (fun p _=>(p.2,p.1))
     (fun p l=>mem_antidiagonal.2 (by have:=(by simpa only [fb] using l);omega))
     (fun _ _ _ _ h=>b4 (am Prod.snd h) (am Prod.fst h))
     (fun p l=>⟨(p.2,p.1),mem_antidiagonal.2
         (by have:=(by simpa only [fb] using l);omega),rfl⟩)
     (fun p _=>by dsimp;ring)
   have u:(∑p∈cb (k+1),(p.1:Rl)*(aC p.1*aC p.2)) +(∑p∈cb (k+1),(p.2:Rl)*(aC p.1*aC p.2)) =((k:Rl)+1)*(∑p∈cb (k+1),aC p.1*aC p.2):=by
    rw[←sum_add_distrib,mul_sum];refine au rfl fun p l=>?_
    have:(p.1:Rl)+(p.2:Rl)=(k:Rl)+1:=by exact_mod_cast (by simpa only [fb] using l)
    rw[←add_mul,this]
   linarith
  rw[c] at e;rw[y,mul_one] at A;have v:(0:Rl)<(k:Rl)+1:=(by positivity);nlinarith
lemma gu {θ:Rl} (hθ:0≤θ) (T:aQ (Fin 4) (Fin 4) Rl)
  (y:Tᵀ=T)
  (o:∀w:Fin 4->Rl,0≤dotProduct w (T.mulVec w))
  (O:∀w:Fin 4->Rl,dotProduct w (T.mulVec w)≤θ*dotProduct w w) :
  ∀ (m:ℕ) (i j:Fin 4),|(T^m) i j|≤θ^m:=by
 have u:∀w:Fin 4->Rl,
    dotProduct (T.mulVec w) (T.mulVec w)≤θ^2*dotProduct w w:=fun w=>by
  let v:=T.mulVec w
  by_cases Z:dotProduct v v=0
  · rw[Z];exact cm (aq θ)
      (by simp[dotProduct,sum_univ_four];nlinarith[aq (w 0),aq (w 1),aq (w 2),aq (w 3)])
  have A:∀t:Rl,0≤dotProduct w (T.mulVec w) -2*t*dotProduct w (T.mulVec v)+t^2*dotProduct v (T.mulVec v):=fun t=>by
    have h0:=o (w-t•v);have c:dotProduct v (T.mulVec w)=dotProduct w (T.mulVec v):=by rw[dotProduct_mulVec,dotProduct_comm,←vecMul_transpose,y]
    have Y:dotProduct (w-t•v) (T.mulVec (w-t•v)) =
       dotProduct w (T.mulVec w)-2*t*dotProduct w (T.mulVec v) +t^2*dotProduct v (T.mulVec v):=by
      simp only [Matrix.mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
       smul_dotProduct,dotProduct_smul,smul_eq_mul,c];ring
    linarith
  have W:dotProduct w (T.mulVec v)^2 ≤
      dotProduct w (T.mulVec w)*dotProduct v (T.mulVec v):=by
    by_cases B:dotProduct v (T.mulVec v)=0
    · rw[B,mul_zero]
      by_contra l;push Not at l;have av:dotProduct w (T.mulVec v)≠0:=fun h=>by rw[h] at l;norm_num at l
      have:=A ((dotProduct w (T.mulVec w)+1)/(2*dotProduct w (T.mulVec v)))
      rw[B,mul_zero,add_zero,show 2*((dotProduct w (T.mulVec w)+1)/(2*dotProduct w (T.mulVec v))) *
          dotProduct w (T.mulVec v)=dotProduct w (T.mulVec w)+1 from by field_simp] at this
      linarith
    · have e:0< dotProduct v (T.mulVec v):=a4 (o v) (Ne.symm B)
      have:=A (dotProduct w (T.mulVec v)/dotProduct v (T.mulVec v))
      have L:=fy this (aT e);rw[zero_mul] at L
      have Q:(dotProduct w (T.mulVec w) -2*(dotProduct w (T.mulVec v)/dotProduct v (T.mulVec v)) *
           dotProduct w (T.mulVec v) +
          (dotProduct w (T.mulVec v)/dotProduct v (T.mulVec v))^2 *
           dotProduct v (T.mulVec v))*dotProduct v (T.mulVec v) =
          dotProduct w (T.mulVec w)*dotProduct v (T.mulVec v) -
           dotProduct w (T.mulVec v)^2:=by field_simp;ring
      linarith
  have F:dotProduct w (T.mulVec v)=dotProduct v v:=(by rw[dotProduct_mulVec,←y,vecMul_transpose]);rw[F] at W
  have D:0< dotProduct v v:=a4
    (ew fun i _=>by rw[←sq];exact aq (v i)) (Ne.symm Z)
  have q:0≤dotProduct w w :=
    ew fun i _=>by rw[←sq];exact aq (w i)
  have P:dotProduct w (T.mulVec w)*dotProduct v (T.mulVec v) ≤(θ^2*dotProduct w w)*dotProduct v v:=by
    calc dotProduct w (T.mulVec w)*dotProduct v (T.mulVec v)
       ≤ (θ*dotProduct w w)*(θ*dotProduct v v) :=mul_le_mul (O w) (O v) (o v) (cm hθ q)
      _=(θ^2*dotProduct w w)*dotProduct v v:=by ring
  nlinarith
 have K:∀ (m:ℕ) (w:Fin 4->Rl),
    dotProduct ((T^m).mulVec w) ((T^m).mulVec w)≤(θ^m)^2*dotProduct w w:=by
  intro m;induction m with
  | zero=>intro w;simp
  | succ m ih =>
    intro w;rw[pow_succ',←cd]
    calc dotProduct (T.mulVec ((T^m).mulVec w)) (T.mulVec ((T^m).mulVec w))
       ≤ θ^2*dotProduct ((T^m).mulVec w) ((T^m).mulVec w):=u _
      _≤θ^2*((θ^m)^2*dotProduct w w) :=aY (ih w) (aq θ)
      _=(θ^(m+1))^2*dotProduct w w:=by rw[pow_succ'];ring
 intro m i j;have h1:=K m (Pi.single j 1);have G:(T^m).mulVec (Pi.single j 1) i=(T^m) i j:=(by simp);have H:dotProduct (Pi.single j (1:Rl)) (Pi.single j (1:Rl))=1:=(by simp[dotProduct,Pi.single_apply]);rw[H,mul_one] at h1;have S:((T^m) i j)^2≤(θ^m)^2:=(by rw[←G];refine le_trans ?_ h1;change ((T^m).mulVec (Pi.single j 1) i)^2 ≤∑k:Fin 4,((T^m).mulVec (Pi.single j 1) k)*((T^m).mulVec (Pi.single j 1) k);simp_rw[←sq];exact single_le_sum (fun k _=>aq _) (a5 i));exact abs_le_of_sq_le_sq S (pow_nonneg hθ m)
def bl (T:aQ (Fin 4) (Fin 4) Rl):aQ (Fin 4) (Fin 4) Rl :=fun i j=>∑' m:ℕ,aC m*(T^m) i j
lemma fF {θ:Rl} (hθ0:0≤θ) (hθ1:θ<1)
   (T:aQ (Fin 4) (Fin 4) Rl) (B:Tᵀ=T)
   (O:∀w:Fin 4->Rl,0≤dotProduct w (T.mulVec w))
   (Y:∀w:Fin 4->Rl,dotProduct w (T.mulVec w)≤θ*dotProduct w w) :
   (bl T)ᵀ=bl T ∧
   bl T*(1-T)*bl T=1 ∧
   ∀Q:aQ (Fin 4) (Fin 4) Rl,Qᵀ*Q=1->Q*Qᵀ=1 ->bl (Qᵀ*T*Q)=Qᵀ*bl T*Q:=by
 have A:=gu hθ0 T B O Y;have l:Summable (fun m:ℕ=>θ^m):=summable_geometric_of_lt_one hθ0 hθ1
 have c:∀i j:Fin 4,Summable (fun m:ℕ=>‖aC m*(T^m) i j‖) :=fun i j=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun m=>by
     rw[cF,dV,co (dg m).1];exact le_trans (mul_le_of_le_one_left (ch _) (dg m).2) (A m i j))
    l
 have e:∀i j:Fin 4,Summable (fun m:ℕ=>(T^m) i j):=fun i j =>
   Summable.of_norm_bounded l fun m=>by rw[cF];exact A m i j
 have q:∀m:ℕ,(T^m)ᵀ=T^m:=fun m=>by
   induction m with|zero=>exact transpose_one|succ m Z=>rw[pow_succ,transpose_mul,B,Z,←pow_succ',pow_succ]
 refine⟨?_,?_,?_⟩
 · ext i j;change ∑' m,aC m*(T^m) j i=∑' m,aC m*(T^m) i j;refine tsum_congr fun m=>?_;rw[show(T^m) j i=(T^m)ᵀ i j from rfl,q m]
 ·
   let G:aQ (Fin 4) (Fin 4) Rl:=fun i j=>∑' m:ℕ,(T^m) i j
   have S:bl T*bl T=G:=by
    ext i j;simp only [mul_apply,bl,G]
    have o:∀k:Fin 4,(∑' m,aC m*(T^m) i k)*(∑' m,aC m*(T^m) k j) =∑' m,∑p∈cb m,(aC p.1*aC p.2)*((T^p.1) i k*(T^p.2) k j):=fun k=>by
     rw[tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (c i k) (c k j)];exact tsum_congr fun m=>au rfl fun p _=>by ring
    have u:∀k:Fin 4,Summable (fun m:ℕ =>∑p∈cb m,(aC p.1*aC p.2)*((T^p.1) i k*(T^p.2) k j)):=fun k=>by
     refine Summable.of_norm_bounded l fun m=>?_;rw[cF]
     calc |∑p∈cb m,
           (aC p.1*aC p.2)*((T^p.1) i k*(T^p.2) k j)|
       ≤ ∑p∈cb m,(aC p.1*aC p.2)*(|(T^p.1) i k| *|(T^p.2) k j|):=by refine le_trans (Finset.abs_sum_le_sum_abs _ _) (ft fun p _ =>le_of_eq ?_);rw[dV,co (cm (dg p.1).1 (dg p.2).1),dV]
      _≤∑p∈cb m,(aC p.1*aC p.2)*θ^m:=by
           refine ft fun p hp=>aY ?_
            (cm (dg p.1).1 (dg p.2).1)
           have H:p.1+p.2=m:=(by simpa only [fb] using hp);rw[←H,pow_add];exact mul_le_mul (A p.1 i k) (A p.2 k j) (ch _) (pow_nonneg hθ0 p.1)
      _=θ^m:=by rw[←sum_mul,fj m,one_mul]
    simp_rw[o];rw[←Summable.tsum_finsetSum (fun k _=>u k)];refine tsum_congr fun m=>?_;rw[cg]
    have y:∀p∈cb m,∑k:Fin 4,(aC p.1*aC p.2)*((T^p.1) i k*(T^p.2) k j) =(aC p.1*aC p.2)*(T^m) i j:=fun p hp=>by
     have H:p.1+p.2=m:=(by simpa only [fb] using hp);rw[←mul_sum,←H,pow_add];rfl
    rw[au rfl y,←sum_mul,fj m,one_mul]
   have F:bl T*T=T*bl T:=by
    ext i j;simp only [mul_apply,bl]
    have hl:∀k,(∑' m,aC m*(T^m) i k)*T k j =∑' m,aC m*((T^m) i k*T k j):=fun k=>by
     rw[←tsum_mul_right];exact tsum_congr fun m=>by ring
    have hr:∀k,T i k*(∑' m,aC m*(T^m) k j) =∑' m,aC m*(T i k*(T^m) k j):=fun k=>by
     rw[←tsum_mul_left];exact tsum_congr fun m=>by ring
    simp_rw[hl,hr]
    rw[←Summable.tsum_finsetSum (fun k _=>((c i k).of_norm.mul_right (T k j)).congr
       fun m=>by ring),
      ←Summable.tsum_finsetSum (fun k _=>((c k j).of_norm.mul_left (T i k)).congr
       fun m=>by ring)]
    refine tsum_congr fun m=>?_;simp_rw[←mul_sum];congr 1;change (T^m*T) i j=(T*T^m) i j;rw[←pow_succ,←pow_succ']
   have v:bl T*(1-T)=(1-T)*bl T:=(by rw[Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,F]);rw[v,Matrix.mul_assoc,S];have W:T*G=fun i j=>∑' m:ℕ,(T^(m+1)) i j:=by ext i j;have o:∀k:Fin 4,T i k*(∑' m:ℕ,(T^m) k j)=∑' m:ℕ,T i k*(T^m) k j :=fun k=>(tsum_mul_left).symm;change (∑k:Fin 4,T i k*∑' m:ℕ,(T^m) k j)=∑' m:ℕ,(T^(m+1)) i j;rw[au rfl fun k _=>o k,←Summable.tsum_finsetSum (fun k _=>(e k j).mul_left (T i k))];exact tsum_congr fun m=>by rw[pow_succ'];rfl
   ext i j;rw[Matrix.sub_mul,Matrix.one_mul,W];change (∑' m:ℕ,(T^m) i j)-(∑' m:ℕ,(T^(m+1)) i j)=(1:aQ _ _ Rl) i j;rw[Summable.tsum_eq_zero_add (e i j),pow_zero];ring
 · intro Q L P
   have D:∀m:ℕ,(Qᵀ*T*Q)^m=Qᵀ*T^m*Q:=fun m=>by
    induction m with
    | zero=>rw[pow_zero,pow_zero,Matrix.mul_one,L]
    | succ m Z =>
     rw[pow_succ,Z]
     calc Qᵀ*T^m*Q*(Qᵀ*T*Q)
       = Qᵀ*T^m*(Q*Qᵀ)*T*Q:=by simp only [Matrix.mul_assoc]
      _=Qᵀ*(T^m*T)*Q:=by rw[P,Matrix.mul_one];simp only [Matrix.mul_assoc]
      _=Qᵀ*T^(m+1)*Q:=by rw[←pow_succ]
   ext i j;change ∑' m,aC m*(((Qᵀ*T*Q)^m) i j)=((Qᵀ*bl T)*Q) i j;simp only [D,mul_apply,bl]
   have K:∀m:ℕ,aC m*(∑a,(∑b,Qᵀ i b*(T^m) b a)*Q a j) =∑a,∑b,Qᵀ i b*Q a j*(aC m*(T^m) b a):=fun m=>by
    rw[mul_sum];refine au rfl fun a _=>?_;rw[sum_mul,mul_sum];exact au rfl fun b _=>by ring
   simp_rw[K];rw[Summable.tsum_finsetSum fun a _=>summable_sum fun b _ =>(c b a).of_norm.mul_left _];refine au rfl fun a _=>?_;rw[Summable.tsum_finsetSum fun b _=>(c b a).of_norm.mul_left _,sum_mul];refine au rfl fun b _=>?_;rw[tsum_mul_left];dsimp only [transpose_apply];ring
def cu:Setoid (aK 2) where
  r u v:=v.1=u.1∨v.1=-u.1
  iseqv :=
    { refl := fun _ => ce rfl
      symm:=fun h=>h.elim (fun e=>ce e.symm) (fun e=>cy (by rw[e,neg_neg]))
      trans:=fun i j=>by
        rcases i with e1|e1<;>rcases j with c|c
        · exact ce (c.trans e1)
        · exact cy (c.trans (am Neg.neg e1))
        · exact cy (c.trans e1)
        · exact ce (by rw[c,e1,neg_neg])}
def jf:Type:=Quotient cu
private instance:ai jf:=inferInstanceAs (ai (Quotient _))
lemma hZ (m:ℕ):dn (aK m):=by
 refine isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp ?_)
 have c:IsClosed {v:Fin (m+1)->Rl|∑i:Fin (m+1),v i^2=1} :=
  gl (continuous_finsetSum _ fun i _=>(af i).pow 2) ag
 refine(isCompact_closedBall (0:Fin (m+1)->Rl) 1).of_isClosed_subset c fun v e=>?_;rw[f2,dist_zero_right,ey eO];intro i;rw[cF,←sq_le_one_iff_abs_le_one]
 exact le_trans (single_le_sum (fun j _=>aq (v j)) (a5 i))
  (le_of_eq e)
private instance:dn jf:=by have _:dn (aK 2):=hZ 2;exact Quotient.compactSpace
private instance:T2Space jf:=by
 refine⟨fun x y o=>?_⟩;refine inductionOn₂ x y (fun u v i=>?_) o
 let d:jf->Rl:=lift
  (fun w:aK 2=>min (dist w.1 u.1) (dist w.1 (-u.1)))
  (fun a b h=>by
   rcases h with e|e
   · rw[e]
   · rw[e];have q:dist (-a.1) u.1=dist a.1 (-u.1):=(by simpa using dist_neg_neg a.1 (-u.1));have A:dist (-a.1) (-u.1)=dist a.1 u.1:=dist_neg_neg a.1 u.1;rw[q,A,min_comm])
 have c:ak d:=continuous_coinduced_dom.mpr <|
  (continuous_subtype_val.dist ag).min
   (continuous_subtype_val.dist ag)
 have l:d (Quotient.mk _ u)=0 :=bD (le_trans (min_le_left _ _) (by simp)) (le_min ix ix)
 have j:0< d (Quotient.mk _ v):=lt_min
  (dist_pos.mpr fun e=>i (sound (ce e)))
  (dist_pos.mpr fun e=>i (sound (cy e)))
 exact separated_by_continuous c (ne_of_lt (show d (Quotient.mk cu u)< d (Quotient.mk cu v) from l.symm ▸ j))
abbrev bp:Type := {x:Fin 2->Rl // x 0^2+x 1^2≤1}
private instance:dn bp:=by
 refine isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp ?_)
 have c:IsClosed {x:Fin 2->Rl|x 0^2+x 1^2≤1} :=
  gi (((af 0).pow 2).add ((af 1).pow 2)) ag
 refine(isCompact_closedBall (0:Fin 2->Rl) 1).of_isClosed_subset c fun x (e:x 0^2+x 1^2≤1)=>?_;rw[f2,dist_zero_right,ey eO];intro i;rw[cF,←sq_le_one_iff_abs_le_one]
 fin_cases i<;>(dsimp;nlinarith[aq (x 0),aq (x 1)])
lemma fO:IsPreconnected (Set.univ:Set bp):=by
 have e:Convex Rl {x:Fin 2->Rl|x 0^2+x 1^2≤1}:=by intro x (o:x 0^2+x 1^2≤1) y (l:y 0^2+y 1^2≤1) a b ha hb hab;change (a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2≤1;have c:(a+b)*(a*(x 0^2+x 1^2)+b*(y 0^2+y 1^2)) -((a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2) =a*b*((x 0-y 0)^2+(x 1-y 1)^2):=(by ring);have i:0≤a*b*((x 0-y 0)^2+(x 1-y 1)^2) :=cm (cm ha hb) (add_nonneg (aq _) (aq _));have j:a*(x 0^2+x 1^2)+b*(y 0^2+y 1^2)≤a*1+b*1 :=add_le_add (aY o ha) (aY l hb);rw[hab,one_mul] at c;linarith
 have h:IsPreconnected {x:Fin 2->Rl|x 0^2+x 1^2≤1}:=e.isPreconnected;exact(Subtype.preconnectedSpace h).isPreconnected_univ
def bb (x:bp):bp:=⟨-x.1,by have:=x.2;simp;linarith⟩
def bJ (x:bp):Fin 3->Rl :=![x.1 0,x.1 1,√(1-x.1 0^2-x.1 1^2)]
def ca (x:bp):Fin 3->Rl :=
 let c:=√(1-x.1 0^2-x.1 1^2)
 ![1-x.1 0^2/(1+c),-(x.1 0*x.1 1)/(1+c),-x.1 0]
def b9 (x:bp):Fin 3->Rl :=
 let c:=√(1-x.1 0^2-x.1 1^2)
 ![-(x.1 0*x.1 1)/(1+c),1-x.1 1^2/(1+c),-x.1 1]
lemma fs (x:bp) :
    (∑i,bJ x i^2=1) ∧
    (∑i,ca x i^2=1) ∧
    (∑i,b9 x i^2=1) ∧
    (∑i,bJ x i*ca x i=0) ∧
    (∑i,bJ x i*b9 x i=0) ∧
    (∑i,ca x i*b9 x i=0):=by
  set a:=x.1 0;set b:=x.1 1;set c:=√(1-a^2-b^2);have j:0≤c:=dQ _;have h:c^2=1-a^2-b^2:=sq_sqrt (by linarith[x.2]);have e:1+c≠0:=(by linarith);simp only [sum_univ_three,bJ,ca,b9,cons_val_zero,cons_val_one,cons_val];have l:a^2+b^2=(1-c)*(1+c):=(by linarith);refine⟨by linarith,?_,?_,?_,?_,?_⟩
  · field_simp[e];linear_combination a^2*h
  · field_simp[e];linear_combination b^2*h
  · field_simp[e];linear_combination -a*h
  · field_simp[e];linear_combination -b*h
  · field_simp[e];linear_combination a*b*h
lemma j0:ak bJ:=by have c:ak (fun x:bp=>x.1 0):=(af 0).comp ac;have e:ak (fun x:bp=>x.1 1):=(af 1).comp ac;have h:ak (fun x:bp=>√(1-x.1 0^2-x.1 1^2)) :=bh ((aO (c.pow 2)).sub (e.pow 2));exact an fun k=>by fin_cases k<;>dsimp [bJ]<;>assumption
lemma iN:ak ca:=by
 have h:ak (fun x:bp=>x.1 0):=(af 0).comp ac;have i:ak (fun x:bp=>x.1 1):=(af 1).comp ac
 have c:ak (fun x:bp=>1+√(1-x.1 0^2-x.1 1^2)) :=jm
    (bh ((aO (h.pow 2)).sub (i.pow 2)))
 have e:∀x:bp,1+√(1-x.1 0^2-x.1 1^2)≠0:=fun x =>
   by linarith[dQ (1-x.1 0^2-x.1 1^2)]
 refine an fun k=>?_
 fin_cases k
 · exact aO ((h.pow 2).div c e)
 · exact((h.mul i).neg).div c e
 · exact h.neg
lemma iK:ak b9:=by
 have i:ak (fun x:bp=>x.1 0):=(af 0).comp ac;have h:ak (fun x:bp=>x.1 1):=(af 1).comp ac
 have c:ak (fun x:bp=>1+√(1-x.1 0^2-x.1 1^2)) :=jm
    (bh ((aO (i.pow 2)).sub (h.pow 2)))
 have e:∀x:bp,1+√(1-x.1 0^2-x.1 1^2)≠0:=fun x =>
   by linarith[dQ (1-x.1 0^2-x.1 1^2)]
 refine an fun k=>?_
 fin_cases k
 · exact((i.mul h).neg).div c e
 · exact aO ((h.pow 2).div c e)
 · exact h.neg
lemma eZ (x:bp) (j:x.1 0^2+x.1 1^2=1) :
  let a:=x.1 0;let b:=x.1 1
  bJ (bb x)=-bJ x ∧
  (-ca (bb x)=(a^2-b^2)•ca x+(2*a*b)•b9 x) ∧
  (-b9 (bb x)=(2*a*b)•ca x+(b^2-a^2)•b9 x):=by
 have o:1-x.1 0^2-x.1 1^2=0:=(by linarith);have l:1-(-x.1 0)^2-(-x.1 1)^2=0:=(by linarith);have e:√(1-x.1 0^2-x.1 1^2)=0:=(by rw[o,Real.sqrt_zero]);have c:√(1-(bb x).1 0^2-(bb x).1 1^2)=0:=(by change √(1-(-x.1 0)^2-(-x.1 1)^2)=0;rw[l,Real.sqrt_zero]);have i:(bb x).1 0=-x.1 0:=rfl;have h:(bb x).1 1=-x.1 1:=rfl
 refine⟨by
   ext k;fin_cases k
   · rfl
   · rfl
   · change √(1-(bb x).1 0^2-(bb x).1 1^2) =-√(1-x.1 0^2-x.1 1^2);rw[c,e,neg_zero],
  by
   ext k;fin_cases k
   · change -(1-(bb x).1 0^2/(1+√(1-(bb x).1 0^2-(bb x).1 1^2))) =(x.1 0^2-x.1 1^2)*(1-x.1 0^2/(1+√(1-x.1 0^2-x.1 1^2))) +2*x.1 0*x.1 1*(-(x.1 0*x.1 1)/(1+√(1-x.1 0^2-x.1 1^2)));rw[c,e,i];linear_combination (x.1 0^2+1)*j
   · change -(-((bb x).1 0*(bb x).1 1)/(1+√(1-(bb x).1 0^2-(bb x).1 1^2))) =(x.1 0^2-x.1 1^2)*(-(x.1 0*x.1 1)/(1+√(1-x.1 0^2-x.1 1^2))) +2*x.1 0*x.1 1*(1-x.1 1^2/(1+√(1-x.1 0^2-x.1 1^2)));rw[c,e,i,h];linear_combination (x.1 0*x.1 1)*j
   · change -(-(bb x).1 0)=(x.1 0^2-x.1 1^2)*(-x.1 0)+2*x.1 0*x.1 1*(-x.1 1);rw[i];linear_combination x.1 0*j,
  by
   ext k;fin_cases k
   · change -(-((bb x).1 0*(bb x).1 1)/(1+√(1-(bb x).1 0^2-(bb x).1 1^2))) =2*x.1 0*x.1 1*(1-x.1 0^2/(1+√(1-x.1 0^2-x.1 1^2))) +(x.1 1^2-x.1 0^2)*(-(x.1 0*x.1 1)/(1+√(1-x.1 0^2-x.1 1^2)));rw[c,e,i,h];linear_combination (x.1 0*x.1 1)*j
   · change -(1-(bb x).1 1^2/(1+√(1-(bb x).1 0^2-(bb x).1 1^2))) =2*x.1 0*x.1 1*(-(x.1 0*x.1 1)/(1+√(1-x.1 0^2-x.1 1^2))) +(x.1 1^2-x.1 0^2)*(1-x.1 1^2/(1+√(1-x.1 0^2-x.1 1^2)));rw[c,e,h];linear_combination (x.1 1^2+1)*j
   · change -(-(bb x).1 1)=2*x.1 0*x.1 1*(-x.1 0)+(x.1 1^2-x.1 0^2)*(-x.1 1);rw[h];linear_combination x.1 1*j⟩
def bs (sign:Bool):aQ (Fin 4) (Fin 4) Rl :=jg ![1,1,1,if sign then 1 else -1]
def d8 (a b:Rl):aQ (Fin 4) (Fin 4) Rl :=fun i j =>
  match i,j with
  | 0,0=>a^2-b^2|0,1=>2*a*b
  | 1,0=>2*a*b|1,1=>b^2-a^2
  | 2,2=>a^2-b^2|2,3=>2*a*b
  | 3,2=>2*a*b|3,3=>b^2-a^2
  | _,_=>0
def br (sign:Bool) (a b:Rl):aQ (Fin 4) (Fin 4) Rl :=bs sign*d8 a b*bs sign
lemma j7 {a b:Rl} (h:a^2+b^2=1) :
  (d8 a b)ᵀ=d8 a b∧d8 a b*d8 a b=1∧(d8 a b).det=1:=by
 have q:(d8 a b)ᵀ=d8 a b:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
 have u:(a^2-b^2)^2+(2*a*b)^2=1:=by
  calc _=(a^2+b^2)^2:=by ring
   _=1:=by rw[h];norm_num
 have v:d8 a b*d8 a b=1:=by
  ext i j;rw[mul_apply,sum_univ_four,one_apply]
  fin_cases i<;>fin_cases j <;>
   first
   | (rw[bn rfl];change (a^2-b^2)*(a^2-b^2)+(2*a*b)*(2*a*b)+0*0+0*0=1;linear_combination u)
   | (rw[bn rfl];change (2*a*b)*(2*a*b)+(b^2-a^2)*(b^2-a^2)+0*0+0*0=1;linear_combination u)
   | (rw[bn rfl];change 0*0+0*0+(a^2-b^2)*(a^2-b^2)+(2*a*b)*(2*a*b)=1;linear_combination u)
   | (rw[bn rfl];change 0*0+0*0+(2*a*b)*(2*a*b)+(b^2-a^2)*(b^2-a^2)=1;linear_combination u)
   | (rw[aR (by intro e;exact absurd (am Fin.val e) (by norm_num))];
       first
       | (change (a^2-b^2)*(2*a*b)+(2*a*b)*(b^2-a^2)+0*0+0*0=0;ring)
       | (change (2*a*b)*(a^2-b^2)+(b^2-a^2)*(2*a*b)+0*0+0*0=0;ring)
       | (change 0*0+0*0+(a^2-b^2)*(2*a*b)+(2*a*b)*(b^2-a^2)=0;ring)
       | (change 0*0+0*0+(2*a*b)*(a^2-b^2)+(b^2-a^2)*(2*a*b)=0;ring)
       | simp[d8])
 have o:(d8 a b).det=1:=by
  rw[Matrix.det_succ_row_zero,sum_univ_four]
  have c:((d8 a b).submatrix Fin.succ (0:Fin 4).succAbove).det =(b^2-a^2)*(-((a^2+b^2)^2)):=by
   rw[det_fin_three]
   change (b^2-a^2)*(a^2-b^2)*(b^2-a^2) -(b^2-a^2)*(2*a*b)*(2*a*b)-0*0*(b^2-a^2) +
    0*(2*a*b)*0+0*0*(2*a*b)-0*(a^2-b^2)*0=_;ring
  have l:((d8 a b).submatrix Fin.succ (1:Fin 4).succAbove).det =(2*a*b)*(-((a^2+b^2)^2)):=by
   rw[det_fin_three]
   change (2*a*b)*(a^2-b^2)*(b^2-a^2) -(2*a*b)*(2*a*b)*(2*a*b)-0*0*(b^2-a^2) +
    0*(2*a*b)*0+0*0*(2*a*b)-0*(a^2-b^2)*0=_;ring
  have w:d8 a b 0 2=0:=rfl;have y:d8 a b 0 3=0:=rfl;rw[w,y,c,l];change (-1:Rl)^0*(a^2-b^2)*((b^2-a^2)*(-((a^2+b^2)^2))) +(-1:Rl)^1*(2*a*b)*((2*a*b)*(-((a^2+b^2)^2))) +(-1:Rl)^2*0*_+(-1:Rl)^3*0*_=1
  calc _=(a^2+b^2)^4:=by ring
   _=1:=by rw[h];norm_num
 exact⟨q,v,o⟩
lemma ed (sign:Bool) {a b:Rl} (h:a^2+b^2=1) :
  (br sign a b)ᵀ=br sign a b ∧
  (br sign a b)ᵀ*br sign a b=1 ∧
  br sign a b*(br sign a b)ᵀ=1 ∧
  (br sign a b).det=1:=by
 obtain⟨v,e,w⟩:=j7 h;have o:(bs sign)ᵀ=bs sign:=(by simp[bs]);have c:bs sign*bs sign=1:=by ext i j;cases sign<;>fin_cases i<;>fin_cases j<;>simp[bs,]
 have l:(bs sign).det*(bs sign).det=1:=(by have:=am Matrix.det c;rwa[det_mul,det_one] at this);have q:(br sign a b)ᵀ=br sign a b:=by simp only [br,transpose_mul,o,v];rw[Matrix.mul_assoc]
 have u:br sign a b*br sign a b=1:=by
  calc bs sign*d8 a b*bs sign*(bs sign*d8 a b*bs sign)
    = bs sign*(d8 a b*(bs sign*bs sign)*d8 a b) *bs sign:=by simp only [Matrix.mul_assoc]
   _=1:=by rw[c,Matrix.mul_one,e,Matrix.mul_one,c]
 have y:(br sign a b).det=1:=(by simp only [br,det_mul,w,mul_one,l]);exact⟨q,by rw[q,u],by rw[q,u],y⟩
def aZ:C(bp,jf) :=
 ⟨fun x=>Quotient.mk _ ⟨bJ x,(fs x).1⟩,continuous_quotient_mk'.comp (ae j0 _)⟩
lemma dk:gj aZ:=by
 refine Quotient.ind fun u=>?_;have h:u.1 0^2+u.1 1^2+u.1 2^2=1:=(by simpa[sum_univ_three] using u.2);have c:u.1 0^2+u.1 1^2≤1:=by nlinarith[aq (u.1 2)]
 by_cases e:0≤u.1 2
 · refine⟨⟨![u.1 0,u.1 1],by simpa using c⟩,sound (ce ?_)⟩;funext k;fin_cases k
   · rfl
   · rfl
   · change u.1 2=√(1-u.1 0^2-u.1 1^2);rw[show 1-u.1 0^2-u.1 1^2=u.1 2^2 from by linarith,sqrt_sq e]
 · push Not at e;refine⟨⟨![-u.1 0,-u.1 1],by simp;linarith⟩,sound (cy ?_)⟩;funext k;fin_cases k
   · simp[bJ]
   · simp[bJ]
   · change u.1 2=-√(1-(-u.1 0)^2-(-u.1 1)^2);rw[show 1-(-u.1 0)^2-(-u.1 1)^2=(-u.1 2)^2 from by linarith,sqrt_sq (by linarith),neg_neg]
lemma h6 (x y:bp) :
    aZ x=aZ y↔y=x∨(x.1 0^2+x.1 1^2=1∧y=bb x):=by
  constructor
  · intro h;have c:bJ y=bJ x∨bJ y=-bJ x:=i9 h;rcases c with e|e
    · left;apply ah;funext k;fin_cases k
      · exact ap e 0
      · exact ap e 1
    · right;have l:=ap e 2;change √(1-y.1 0^2-y.1 1^2)=-√(1-x.1 0^2-x.1 1^2) at l;have i:√(1-x.1 0^2-x.1 1^2)=0:=by linarith[dQ (1-x.1 0^2-x.1 1^2),dQ (1-y.1 0^2-y.1 1^2)]
      have j:1-x.1 0^2-x.1 1^2=0:=by
        have:=sq_sqrt (show 0≤1-x.1 0^2-x.1 1^2 from by linarith[x.2])
        rw[i] at this;linarith
      refine⟨by linarith,ah (funext fun k=>?_)⟩
      fin_cases k
      · exact ap e 0
      · exact ap e 1
  · rintro (rfl|⟨hx,rfl⟩)
    · rfl
    · exact sound (cy (eZ x hx).1)
def bH (N:ℕ) (sign:Bool) (x:bp):aQ (Fin N) (Fin 4) Rl :=fun i a =>
  let ε:Rl:=if sign then 1 else -1
  if h1:i.1<3 then
   match a with
   | 0=>-b9 x ⟨i.1,h1⟩
   | 1=>ca x ⟨i.1,h1⟩
   | _=>0
  else if h2:i.1<6 then
   match a with
   | 2=>-b9 x ⟨i.1-3,by omega⟩
   | 3=>ε*ca x ⟨i.1-3,by omega⟩
   | _=>0
  else 0
def c3 {N:ℕ} (Z:6≤N) (sign:Bool):C(bp,aJ 4 N) :=
 ⟨fun x=>⟨bH N sign x,by
    obtain⟨_,y,w,_,_,j⟩:=fs x
    have l:∀f:Fin N->Rl,(∀ i : Fin N, 6 ≤ i.1 → f i = 0) -> ∑i:Fin N,f i=(∑k:Fin 3,f ⟨k.1,by omega⟩) +(∑k:Fin 3,f ⟨k.1+3,by omega⟩):=by
      intro f W;let K:Fin 3↪Fin N:=⟨fun k=>⟨k.1,by omega⟩,fun a b h=>bm (Fin.mk.inj h)⟩
      let H:Fin 3↪Fin N :=
        ⟨fun k=>⟨k.1+3,by omega⟩,fun a b h=>bm (by have:=Fin.mk.inj h;omega)⟩
      have q:Disjoint (univ.map K) (univ.map H):=by
        rw[Finset.disjoint_left];intro i A B;obtain⟨a,_,rfl⟩:=Finset.mem_map.mp A;obtain⟨b,_,h⟩:=Finset.mem_map.mp B
        have:=am Fin.val h;change b.1+3=a.1 at this;omega
      have P:(univ.map K).sum f=∑k:Fin 3,f (K k):=Finset.sum_map univ K f;have L:(univ.map H).sum f=∑k:Fin 3,f (H k):=Finset.sum_map univ H f;rw[show(∑k:Fin 3,f ⟨k.1,by omega⟩)=(univ.map K).sum f from P.symm,show(∑k:Fin 3,f ⟨k.1+3,by omega⟩)=(univ.map H).sum f from L.symm,←Finset.sum_union q]
      symm;refine Finset.sum_subset (Finset.subset_univ _) fun i _ G=>W i ?_
      by_contra S
      by_cases Y:i.1<3
      · exact G (Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨i.1,Y⟩,a5 _,rfl⟩))
      · exact G (Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨⟨i.1-3,by omega⟩,a5 _,bm (by change i.1-3+3=i.1;omega)⟩))
    ext a b;change (∑i:Fin N,bH N sign x i a*bH N sign x i b) =(1:aQ (Fin 4) (Fin 4) Rl) a b
    rw[l _ fun i hi=>by
      have A:¬i.1<3:=(by omega);have B:¬i.1<6:=(by omega);simp[bH,A,B]]
    rw[sum_univ_three] at y w j;have Q:∀k:Fin 3,(⟨k.1,by omega⟩:Fin N).1<3:=fun k=>k.2;have F:∀k:Fin 3,¬(⟨k.1+3,by omega⟩:Fin N).1<3:=fun k=>(by dsimp;omega);have D:∀k:Fin 3,(⟨k.1+3,by omega⟩:Fin N).1<6:=fun k=>by dsimp;omega
    have o:∀k:Fin 3,(⟨k.1+3-3,by omega⟩:Fin 3)=k :=
      fun k=>bm (by dsimp;omega)
    have O:∀k:Fin 3,(⟨k.1,by omega⟩:Fin 3)=k:=fun _=>rfl;simp only [bH,Q,F,D,↓reduceDIte,o,O,sum_univ_three];rw[one_apply];have c:∀ (u v:Fin 4),u.1≠v.1->u≠v:=fun _ _ h e=>h (am Fin.val e);have hε:(if sign then (1:Rl) else -1)^2=1:=(by cases sign<;>norm_num);set ε:Rl:=if sign then 1 else -1
    fin_cases a<;>fin_cases b <;>
      simp only [zero_eta,mk_one,reduceFinMk,isValue,neg_mul,mul_neg,neg_neg,mul_zero,zero_mul,add_zero,zero_add]
    · rw[bn trivial];linear_combination w
    · rw[aR (c 0 1 (by norm_num))];linear_combination -j
    · rw[aR (c 0 2 (by norm_num))];ring
    · rw[aR (c 0 3 (by norm_num))]
    · rw[aR (c 1 0 (by norm_num))];linear_combination -j
    · rw[bn trivial];linear_combination y
    · rw[aR (c 1 2 (by norm_num))];ring
    · rw[aR (c 1 3 (by norm_num))]
    · rw[aR (c 2 0 (by norm_num))];ring
    · rw[aR (c 2 1 (by norm_num))]
    · rw[bn trivial];linear_combination w
    · rw[aR (c 2 3 (by norm_num))];linear_combination -ε*j
    · rw[aR (c 3 0 (by norm_num))];ring
    · rw[aR (c 3 1 (by norm_num))]
    · rw[aR (c 3 2 (by norm_num))];linear_combination -ε*j
    · rw[bn trivial];linear_combination ε^2*y+hε⟩,
  ae (an fun i=>an fun a=>by
   by_cases A:i.1<3
   · simp only [bH,bC A]
     fin_cases a
     · exact((af _).comp iK).neg
     · exact(af _).comp iN
     · exact ag
     · exact ag
   · by_cases B:i.1<6
     · simp only [bH,bM A,bC B]
       fin_cases a
       · exact ag
       · exact ag
       · exact((af _).comp iK).neg
       · exact ar ((af _).comp iN)
     · simp only [bH,bM A,bM B];exact ag) _⟩
lemma el {N:ℕ} (o:6≤N) (sign:Bool) (x:bp)
   (u:x.1 0^2+x.1 1^2=1) :
   (c3 o sign (bb x)).1 =(c3 o sign x).1*br sign (x.1 0) (x.1 1):=by
 obtain⟨_,c,e⟩:=eZ x u
 have he1':∀k,ca (bb x) k =-((x.1 0^2-x.1 1^2)*ca x k+2*x.1 0*x.1 1*b9 x k):=fun k=>by
   have:=ap c k;simp at this;linarith
 have he2':∀k,b9 (bb x) k =-(2*x.1 0*x.1 1*ca x k+(x.1 1^2-x.1 0^2)*b9 x k):=fun k=>by
   have:=ap e k;simp at this;linarith
 have h:∀b a:Fin 4,br sign (x.1 0) (x.1 1) b a =(![1,1,1,if sign then (1:Rl) else -1] b)*d8 (x.1 0) (x.1 1) b a *
     (![1,1,1,if sign then (1:Rl) else -1] a):=fun b a=>by
   simp[br,bs,diagonal_mul,mul_diagonal,mul_assoc]
 ext i a;change bH N sign (bb x) i a =∑b:Fin 4,bH N sign x i b*br sign (x.1 0) (x.1 1) b a;simp_rw[h];rw[sum_univ_four]
 have q:∀b a:Fin 4,d8 (x.1 0) (x.1 1) b a =
     !![x.1 0^2-x.1 1^2,2*x.1 0*x.1 1,0,0;
      2*x.1 0*x.1 1,x.1 1^2-x.1 0^2,0,0;
      0,0,x.1 0^2-x.1 1^2,2*x.1 0*x.1 1;
      0,0,2*x.1 0*x.1 1,x.1 1^2-x.1 0^2] b a:=fun b a=>by
   fin_cases b<;>fin_cases a<;>rfl
 simp_rw[q]
 by_cases j:i.1<3
 · simp only [bH,bC j,he1',he2']
   cases sign<;>fin_cases a<;>(simp;try ring)
 · by_cases l:i.1<6
   · simp only [bH,bM j,bC l,he1',he2']
     cases sign<;>fin_cases a<;>(simp;try ring)
   · simp[bH,bM j,bM l]
lemma jd {Y:Type} [ai Y] (f:C(bp,Y))
  (heq:∀x:bp,x.1 0^2+x.1 1^2=1->f (bb x)=f x) :
  ∃g:C(jf,Y),∀x:bp,g (aZ x)=f x:=by
 have e:IsQuotientMap aZ :=Topology.isQuotientMap_iff_isClosed.mpr ⟨dk,fun s=>⟨fun i=>i.preimage aZ.continuous,fun i=>dk.image_preimage s ▸ aZ.continuous.isClosedMap _ i⟩⟩
 have c:∀x y:bp,aZ x=aZ y->f x=f y:=fun x y h=>by
  rcases(h6 x y).mp h with rfl|⟨l,rfl⟩
  · rfl
  · exact(heq x l).symm
 let g:jf->Y:=fun p=>f (bL (dk p));have j:∀x:bp,g (aZ x)=f x:=fun x =>c _ x (ex (dk (aZ x)));refine⟨⟨g,e.continuous_iff.mpr ?_⟩,j⟩
 convert f.continuous using 1;funext x;exact j x
lemma ie {Y:Type} [ai Y] (f:C(bp×UI,Y))
  (heq:∀ (x:bp) (s:UI),x.1 0^2+x.1 1^2=1->f (bb x,s)=f (x,s)) :
  ∃H:C(jf×UI,Y),∀ (x:bp) (s:UI),H (aZ x,s)=f (x,s):=by
 let q:C(bp×UI,jf×UI):=aZ.prodMap (bt UI)
 have c:gj q:=fun⟨p,s⟩ =>
  let ⟨x,j⟩:=dk p;⟨(x,s),b4 j rfl⟩
 have l:IsQuotientMap q :=Topology.isQuotientMap_iff_isClosed.mpr ⟨c,fun s=>⟨fun h=>h.preimage q.continuous,fun h=>c.image_preimage s ▸ q.continuous.isClosedMap _ h⟩⟩;let H:jf×UI->Y:=fun u=>f (bL (c u))
 have o:∀ (x:bp) (s:UI),H (aZ x,s)=f (x,s):=fun x s=>by
  have i:=ex (c (aZ x,s));set e:=bL (c (aZ x,s));have h:e.2=s:=am Prod.snd i;rcases(h6 e.1 x).mp (am Prod.fst i) with j|⟨v,j⟩
  · change f e=f (x,s);rw[show e=(x,s) from b4 j.symm h]
  · change f e=f (x,s);rw[show e=(e.1,s) from b4 rfl h,j,heq e.1 s v]
 refine⟨⟨H,l.continuous_iff.mpr ?_⟩,o⟩
 convert f.continuous using 1;funext ⟨x,s⟩;exact o x s
def gStd {N:ℕ} (c:6≤N) (sign:Bool):C(jf,bk 4 N) :=
 bL <| jd
  ((⟨cM,h5 4 N⟩:C(aJ 4 N,bk 4 N)).comp
   (c3 c sign))
  (fun x e=>ah <| by
   change plucker (c3 c sign (bb x)).1 =plucker (c3 c sign x).1;rw[el c sign x e,ek,(ed sign e).2.2.2,one_smul])
lemma gStd_disk {N:ℕ} (c:6≤N) (sign:Bool) (x:bp) :
  gStd c sign (aZ x)=cM (c3 c sign x) :=
 ex (jd ((⟨cM,h5 4 N⟩:C(aJ 4 N,bk 4 N)).comp (c3 c sign)) (fun y e=>ah <| by change plucker (c3 c sign (bb y)).1=plucker (c3 c sign y).1;rw[el c sign y e,ek,(ed sign e).2.2.2,one_smul])) x
def bP (u:dc 2):bp :=
  let a:Rl:=2*(u 0:Rl)-1;let b:Rl:=2*(u 1:Rl)-1;let m:Rl:=max |a| |b|;let r:Rl:=√(a^2+b^2)
  ⟨if r=0 then 0 else ![(m/r)*a,(m/r)*b],by
    split_ifs with hr
    · simp
    · have c:r^2=a^2+b^2:=sq_sqrt (by positivity)
      have e:m≤1:=max_le
        (abs_le.mpr ⟨by linarith[(u 0).2.1],by linarith[(u 0).2.2]⟩)
        (abs_le.mpr ⟨by linarith[(u 1).2.1],by linarith[(u 1).2.2]⟩)
      have h:0≤m:=le_max_of_le_left (ch a);dsimp
      have heq:(m/r*a)^2+(m/r*b)^2=m^2:=by
        calc (m/r*a)^2+(m/r*b)^2=m^2*((a^2+b^2)/r^2):=by ring
          _=m^2:=by rw[←c,dl (pow_ne_zero 2 hr),mul_one]
      rw[heq];nlinarith⟩
def cE (x:bp):dc 2 :=
 let a:=x.1 0;let b:=x.1 1;let m:=max |a| |b|;let r:=√(a^2+b^2);let p:Fin 2->Rl:=if m=0 then 0 else ![(r/m)*a,(r/m)*b]
 fun i=>⟨(p i+1)/2,by
  have h:|p i|≤1:=by
   dsimp [p];split_ifs with hm
   · simp
   · have c:0< m:=a4 (le_max_of_le_left (ch a)) (Ne.symm hm);have e:r≤1:=by rw[←sqrt_one];exact Real.sqrt_le_sqrt x.2
     fin_cases i <;>
      (dsimp;rw[dV,co (ic (dQ _) (aT c)),
        div_mul_eq_mul_div,i8 c]
       exact le_trans (mul_le_of_le_one_left (ch _) e)
         (by first|exact le_max_left _ _|exact le_max_right _ _))
  linarith[(abs_le.mp h).1],by
  have h:|p i|≤1:=by
   dsimp [p];split_ifs with hm
   · simp
   · have c:0< m:=a4 (le_max_of_le_left (ch a)) (Ne.symm hm);have e:r≤1:=by rw[←sqrt_one];exact Real.sqrt_le_sqrt x.2
     fin_cases i <;>
      (dsimp;rw[dV,co (ic (dQ _) (aT c)),
        div_mul_eq_mul_div,i8 c]
       exact le_trans (mul_le_of_le_one_left (ch _) e)
         (by first|exact le_max_left _ _|exact le_max_right _ _))
  linarith[(abs_le.mp h).2]⟩
lemma gZ:ak bP:=by
 have D:ak (fun u:dc 2=>2*(u 0:Rl)-1) :=(ar (aa (af 0))).sub ag;have G:ak (fun u:dc 2=>2*(u 1:Rl)-1) :=(ar (aa (af 1))).sub ag;have H:ak (fun u:dc 2=>max |2*(u 0:Rl)-1| |2*(u 1:Rl)-1|) :=D.abs.max G.abs;have F:ak (fun u:dc 2 =>√((2*(u 0:Rl)-1)^2+(2*(u 1:Rl)-1)^2)) :=bh ((D.pow 2).add (G.pow 2))
 have i:∀u:dc 2,ContinuousAt (fun w:dc 2=>(bP w).1) u:=fun u=>by
  by_cases j:√((2*(u 0:Rl)-1)^2+(2*(u 1:Rl)-1)^2)=0
  · rw[Metric.continuousAt_iff];intro ε hε;obtain⟨δ,hδ,hδc⟩:=Metric.continuousAt_iff.mp H.continuousAt ε hε
    have q:max |2*(u 0:Rl)-1| |2*(u 1:Rl)-1|=0:=by
      have K:(2*(u 0:Rl)-1)^2+(2*(u 1:Rl)-1)^2=0:=by
       have:=sq_sqrt (show 0≤(2*(u 0:Rl)-1)^2+(2*(u 1:Rl)-1)^2 from
         by positivity);rw[j] at this;linarith
      have o:2*(u 0:Rl)-1=0:=(by nlinarith[aq (2*(u 0:Rl)-1),aq (2*(u 1:Rl)-1)]);have v:2*(u 1:Rl)-1=0:=(by nlinarith[aq (2*(u 0:Rl)-1),aq (2*(u 1:Rl)-1)]);simp[o,v]
    refine⟨δ,hδ,fun w B=>?_⟩
    have l:max |2*(w 0:Rl)-1| |2*(w 1:Rl)-1| < ε:=by
      have:=hδc B
      rwa[fT,q,sub_zero,co (le_max_of_le_left (ch _))] at this
    have y:(bP u).1=0:=bn j;rw[y,dist_zero_right,pi_norm_lt_iff hε];intro k;rw[cF];dsimp [bP];split_ifs with hrw
    · simpa using hε
    · have e:0<√((2*(w 0:Rl)-1)^2+(2*(w 1:Rl)-1)^2) :=a4 (dQ _) (Ne.symm hrw)
      fin_cases k <;>
       (dsimp;rw[dV,co (ic (le_max_of_le_left (ch _))
         (aT e)),div_mul_eq_mul_div]
        refine eg ((div_le_iff₀ e).mpr ?_) l;refine aY ?_ (le_max_of_le_left (ch _));rw[←Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by
          nlinarith[aq (2*(w 0:Rl)-1),aq (2*(w 1:Rl)-1)]))
  · have A:ContinuousAt (fun w:dc 2 =>(![max |2*(w 0:Rl)-1| |2*(w 1:Rl)-1| /√((2*(w 0:Rl)-1)^2+(2*(w 1:Rl)-1)^2)*(2*(w 0:Rl)-1),max |2*(w 0:Rl)-1| |2*(w 1:Rl)-1| /√((2*(w 0:Rl)-1)^2+(2*(w 1:Rl)-1)^2)*(2*(w 1:Rl)-1)] :
         Fin 2->Rl)) u :=
      continuousAt_pi.mpr fun k=>by
       fin_cases k
       · exact(H.continuousAt.div F.continuousAt j).mul D.continuousAt
       · exact(H.continuousAt.div F.continuousAt j).mul G.continuousAt
    exact A.congr (by
      filter_upwards [(isOpen_ne.preimage F).mem_nhds j] with w (B:_≠0)
      exact(aR B).symm)
 exact ae (continuous_iff_continuousAt.mpr i) _
lemma hD:ak cE:=by
 have B:ak (fun x:bp=>x.1 0):=(af 0).comp ac;have F:ak (fun x:bp=>x.1 1):=(af 1).comp ac;have H:ak (fun x:bp=>max |x.1 0| |x.1 1|):=B.abs.max F.abs;have G:ak (fun x:bp=>√(x.1 0^2+x.1 1^2)) :=bh ((B.pow 2).add (F.pow 2));refine an fun k=>?_
 let j:bp->Rl:=fun x =>(if max |x.1 0| |x.1 1|=0 then (0:Fin 2->Rl)
   else ![√(x.1 0^2+x.1 1^2)/max |x.1 0| |x.1 1| *x.1 0,
         √(x.1 0^2+x.1 1^2)/max |x.1 0| |x.1 1| *x.1 1]) k
 have u:∀x:bp,ContinuousAt j x:=fun x=>by
  by_cases i:max |x.1 0| |x.1 1|=0
  · have l:√(x.1 0^2+x.1 1^2)=0:=by have v:x.1 0=0:=abs_eq_zero.mp (bD (i ▸ le_max_left _ _) (ch _));have w:x.1 1=0:=abs_eq_zero.mp (bD (i ▸ le_max_right _ _) (ch _));simp[v,w]
    rw[Metric.continuousAt_iff];intro ε hε;obtain⟨δ,hδ,hδc⟩:=Metric.continuousAt_iff.mp G.continuousAt ε hε;refine⟨δ,hδ,fun y D=>?_⟩
    have q:√(y.1 0^2+y.1 1^2)<ε:=by
      have:=hδc D
      rwa[fT,l,sub_zero,co (dQ _)] at this
    have o:j x=0:=(by dsimp [j];rw[bn i];rfl);rw[fT,o,sub_zero];dsimp only [j];split_ifs with hmy
    · simpa using hε
    · have e:0< max |y.1 0| |y.1 1| :=a4 (le_max_of_le_left (ch _)) (Ne.symm hmy)
      fin_cases k <;>
       (dsimp;rw[dV,co (ic (dQ _)
         (aT e)),div_mul_eq_mul_div]
        exact eg ((div_le_iff₀ e).mpr
          (aY (by first|exact le_max_left _ _|exact le_max_right _ _)
           (dQ _))) q)
  · have A:ContinuousAt (fun y:bp =>√(y.1 0^2+y.1 1^2)/max |y.1 0| |y.1 1| *y.1 k) x :=(G.continuousAt.div H.continuousAt i).mul
       (by fin_cases k;exact B.continuousAt;exact F.continuousAt)
    exact A.congr (by
      filter_upwards [(isOpen_ne.preimage H).mem_nhds i] with y (D:_≠0)
      dsimp only [j];rw[aR D];fin_cases k<;>rfl)
 exact ae (((continuous_iff_continuousAt.mpr u).add ag).div_const 2) _
lemma eB (x:bp):bP (cE x)=x:=by
 apply ah;let a:=x.1 0;let b:=x.1 1;let m:=max |a| |b|;let r:=√(a^2+b^2);have A:2*(cE x 0:Rl)-1=if m=0 then 0 else r/m*a:=(by change 2*(((if m=0 then (0:Fin 2->Rl) else ![r/m*a,r/m*b]) 0+1)/2)-1=_;split_ifs<;>(dsimp;ring));have v:2*(cE x 1:Rl)-1=if m=0 then 0 else r/m*b:=(by change 2*(((if m=0 then (0:Fin 2->Rl) else ![r/m*a,r/m*b]) 1+1)/2)-1=_;split_ifs<;>(dsimp;ring));dsimp only [bP];rw[A,v]
 by_cases l:m=0
 · have w:a=0:=abs_eq_zero.mp (bD (l ▸ le_max_left _ _) (ch _));have y:b=0:=abs_eq_zero.mp (bD (l ▸ le_max_right _ _) (ch _));simp[l];funext k;fin_cases k;exact w.symm;exact y.symm
 · simp only [aR l];have e:0< m:=a4 (le_max_of_le_left (ch a)) (Ne.symm l)
   have c:0< r:=bo (by
    rcases max_choice |a| |b| with h|h
    · have:0 < |a|:=by linarith
      nlinarith[sq_abs a,aq b]
    · have:0 < |b|:=by linarith
      nlinarith[sq_abs b,aq a])
   have u:0≤r/m:=ic (aT c) (aT e);have q:max |r/m*a| |r/m*b|=r:=by rw[dV,dV,co u,←mul_max_of_nonneg _ _ u];change r/m*m=r;exact div_mul_cancel₀ r l
   have o:√((r/m*a)^2+(r/m*b)^2)=r^2/m:=by
    have B:a^2+b^2=r^2:=(sq_sqrt (by positivity)).symm
    rw[show(r/m*a)^2+(r/m*b)^2=(r^2/m)^2 from by
      calc _=(r/m)^2*(a^2+b^2):=by ring
       _=(r^2/m)^2:=by rw[B];ring,
      sqrt_sq (by positivity)]
   have i:r^2/m≠0:=bG (div_pos (cS c) e);rw[q,o,aR i];have j:r/(r^2/m)*(r/m)=1:=(by field_simp[bG c,bG e]);funext k;fin_cases k<;>(dsimp;rw[←mul_assoc,j,one_mul])
lemma gY {u:dc 2} (w:io u) :
    (bP u).1 0^2+(bP u).1 1^2=1:=by
  let a:Rl:=2*(u 0:Rl)-1;let b:Rl:=2*(u 1:Rl)-1
  have e:max |a| |b|=1:=by
    have j:max |a| |b|≤1:=max_le
      (abs_le.mpr ⟨by linarith[(u 0).2.1],by linarith[(u 0).2.2]⟩)
      (abs_le.mpr ⟨by linarith[(u 1).2.1],by linarith[(u 1).2.2]⟩)
    have o:1≤max |a| |b|:=by
      rcases w with⟨i,h0|h1⟩<;>fin_cases i
      · exact le_trans (by dsimp [a];rw[show(u 0:Rl)=0 from h0];norm_num) (le_max_left _ _)
      · exact le_trans (by dsimp [b];rw[show(u 1:Rl)=0 from h0];norm_num) (le_max_right _ _)
      · exact le_trans (by dsimp [a];rw[show(u 0:Rl)=1 from h1];norm_num) (le_max_left _ _)
      · exact le_trans (by dsimp [b];rw[show(u 1:Rl)=1 from h1];norm_num) (le_max_right _ _)
    exact bD j o
  have c:√(a^2+b^2)≠0:=bG (bo (by
    rcases max_choice |a| |b| with h|h
    · have:|a|=1:=h.symm.trans e;nlinarith[sq_abs a,aq b]
    · have:|b|=1:=h.symm.trans e;nlinarith[sq_abs b,aq a]))
  have v:√(a^2+b^2)^2=a^2+b^2:=sq_sqrt (by positivity);have q:(bP u).1 0=max |a| |b| /√(a^2+b^2)*a:=(by dsimp [bP];rw[aR c];rfl);have l:(bP u).1 1=max |a| |b| /√(a^2+b^2)*b:=(by dsimp [bP];rw[aR c];rfl);rw[q,l,e];field_simp[c];linarith
lemma gr {k:ℕ} {Y:Type} [ai Y]
  (F:Fin (k+1)->Bool->C(dc (k+1),Y))
  (c:∀ (x:dc (k+1)) (i j:Fin (k+1)) (y A:Bool),(x i:Rl)=(if y then 1 else 0)->(x j:Rl)=(if A then 1 else 0) ->
    F i y x=F j A x) :
  ∃g:C(bN (k+1),Y),∀ (x:bN (k+1)) (i:Fin (k+1)) (b:Bool),(x.1 i:Rl)=(if b then 1 else 0)->g x=F i b x.1:=by
 have o:∀x:bN (k+1),∃p:Fin (k+1)×Bool,(x.1 p.1:Rl)=if p.2 then 1 else 0:=fun x=>by
  rcases x.2 with⟨i,B|G⟩
  · exact⟨(i,false),B⟩
  · exact⟨(i,true),G⟩
 let g:bN (k+1)->Y:=fun x =>
  let p:=bL (o x);F p.1 p.2 x.1
 have v:∀ (x:bN (k+1)) (i:Fin (k+1)) (b:Bool),(x.1 i:Rl)=(if b then 1 else 0)->g x=F i b x.1:=fun x i b h=>by
  have w:=ex (o x);exact c x.1 _ i _ b w h
 refine⟨⟨g,continuous_iff_isClosed.mpr fun T D=>?_⟩,v⟩
 let S:Fin (k+1)×Bool->Set (bN (k+1)):=fun p =>
  {x|(x.1 p.1:Rl)=if p.2 then 1 else 0}
 have u:∀p,IsClosed (S p):=fun p =>gl (aa ((af p.1).comp ac))
    ag
 have l:∀p,S p∩g ⁻¹' T=S p∩((fun x:bN (k+1)=>F p.1 p.2 x.1) ⁻¹' T) :=fun p=>by
    ext x;simp only [Set.mem_inter_iff,Set.mem_preimage];exact⟨fun⟨hs,q⟩=>⟨hs,by rwa[←v x p.1 p.2 hs]⟩,fun⟨hs,q⟩=>⟨hs,by rwa[v x p.1 p.2 hs]⟩⟩
 have e:g ⁻¹' T=⋃ p:Fin (k+1)×Bool,(S p∩g ⁻¹' T):=by ext x;simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff];exact⟨fun q=>let ⟨p,w⟩:=o x;⟨p,w,q⟩,fun⟨_,_,q⟩=>q⟩
 rw[e]
 exact isClosed_iUnion_of_finite fun p=>by
  rw[l p];exact(u p).inter (D.preimage ((F p.1 p.2).continuous.comp ac))
abbrev dd:Type := {x:bp // x.1 0^2+x.1 1^2=1}
lemma gc {N:ℕ} (hN:7≤N) (sign:Bool)
   (dp:∀ (k:ℕ),k+4< N-> ∀g:C(bN (k+1),aJ 4 N),∃G:C(dc (k+1),aJ 4 N),∀x:bN (k+1),G x.1=g x)
   (A0 A1:C(bp,aJ 4 N))
   (c0:∀x:bp,x.1 0^2+x.1 1^2=1 ->(A0 (bb x)).1=(A0 x).1*br sign (x.1 0) (x.1 1))
   (c1:∀x:bp,x.1 0^2+x.1 1^2=1 ->(A1 (bb x)).1=(A1 x).1*br sign (x.1 0) (x.1 1)) :
   ∃B:C(dd×UI,aJ 4 N),(∀x:dd,B (x,0)=A0 x.1) ∧(∀x:dd,B (x,1)=A1 x.1) ∧(∀ (x:dd) (s:UI),
       (B (⟨bb x.1,by have:=x.2;simp[bb];linarith⟩,s)).1 =
         (B (x,s)).1*br sign (x.1.1 0) (x.1.1 1)):=by
 let L:aJ 4 N->(x:bp)->x.1 0^2+x.1 1^2=1->aJ 4 N :=fun M x hx=>⟨M.1*br sign (x.1 0) (x.1 1),by
     obtain⟨_,cV,_,_⟩:=ed sign hx
     calc (M.1*br sign (x.1 0) (x.1 1))ᵀ*(M.1*br sign (x.1 0) (x.1 1))
         = (br sign (x.1 0) (x.1 1))ᵀ*(M.1ᵀ*M.1)*br sign (x.1 0) (x.1 1):=by simp[transpose_mul,Matrix.mul_assoc]
       _=1:=by rw[M.2,Matrix.mul_one,cV]⟩
 let o:bp:=⟨![1,0],by norm_num⟩;let b0:bp:=bb o;have bc:o.1 0^2+o.1 1^2=1:=by simp[o]
 obtain⟨g0,c2⟩:=gr (k:=0)
   (fun _ b=>a8 _ (if b then A1 o else A0 o))
   (fun x i j bi bj hi F=>by
     fin_cases i;fin_cases j
     cases bi<;>cases bj
     · rfl
     · exfalso;rw[hi] at F;norm_num at F
     · exfalso;rw[hi] at F;norm_num at F
     · rfl)
 obtain⟨γdc,hγdc⟩:=dp 0 (by omega) g0;let γ:C(UI,aJ 4 N):=⟨fun s=>γdc (fun _=>s),γdc.continuous.comp (an fun _=>dW)⟩;have hγ0:γ 0=A0 o :=(hγdc ⟨fun _=>0,⟨0,ce rfl⟩⟩).trans (c2 ⟨fun _=>0,⟨0,ce rfl⟩⟩ 0 false rfl);have hγ1:γ 1=A1 o :=(hγdc ⟨fun _=>1,⟨0,cy rfl⟩⟩).trans (c2 ⟨fun _=>1,⟨0,cy rfl⟩⟩ 0 true rfl);have av:∀t:UI,(![cos (pi*(t:Rl)),sin (pi*(t:Rl))]:Fin 2->Rl) 0^2 +(![cos (pi*(t:Rl)),sin (pi*(t:Rl))]:Fin 2->Rl) 1^2≤1 :=fun t=>le_of_eq (dm _)
 let e:C(UI,bp) :=
   ⟨fun t=>⟨![cos (pi*(t:Rl)),sin (pi*(t:Rl))],av t⟩,ae (an fun k=>by
      fin_cases k
      · exact continuous_cos.comp (ar ac)
      · exact continuous_sin.comp (ar ac)) av⟩
 have A:e 0=o:=by
   apply ah;funext k;fin_cases k
   · change cos (pi*0)=1;simp
   · change sin (pi*0)=0;simp
 have D:e 1=b0:=by
   apply ah;funext k;fin_cases k
   · change cos (pi*1)=-(1:Rl);simp
   · change sin (pi*1)=-(0:Rl);simp
 let γW:C(UI,aJ 4 N) :=
   ⟨fun s=>L (γ s) o bc,ae
      ((aa γ.continuous).matrix_mul ag) _⟩
 have hγW0:γW 0=A0 b0:=ah (by
   change (γ 0).1*br sign (o.1 0) (o.1 1)=(A0 b0).1;rw[hγ0,c0 o bc])
 have hγW1:γW 1=A1 b0:=ah (by
   change (γ 1).1*br sign (o.1 0) (o.1 1)=(A1 b0).1;rw[hγ1,c1 o bc])
 let F1:Fin 2->Bool->C(dc 2,aJ 4 N):=fun i b =>
   match i,b with
   | 0,false=>γ.comp ⟨fun u=>u 1,af 1⟩
   | 0,true=>γW.comp ⟨fun u=>u 1,af 1⟩
   | 1,false=>A0.comp (e.comp ⟨fun u=>u 0,af 0⟩)
   | 1,true=>A1.comp (e.comp ⟨fun u=>u 0,af 0⟩)
 obtain⟨g1,b2⟩:=gr (k:=1) F1 (fun u i j bi bj hi F=>by
   fin_cases i<;>fin_cases j<;>cases bi<;>cases bj
   · rfl
   · exfalso;rw[hi] at F;norm_num at F
   · exfalso;rw[hi] at F;norm_num at F
   · rfl
   · change γ (u 1)=A0 (e (u 0));rw[show u 0=0 from ah hi,show u 1=0 from ah F,hγ0,A]
   · change γ (u 1)=A1 (e (u 0));rw[show u 0=0 from ah hi,show u 1=1 from ah F,hγ1,A]
   · change γW (u 1)=A0 (e (u 0));rw[show u 0=1 from ah hi,show u 1=0 from ah F,hγW0,D]
   · change γW (u 1)=A1 (e (u 0));rw[show u 0=1 from ah hi,show u 1=1 from ah F,hγW1,D]
   · change A0 (e (u 0))=γ (u 1);rw[show u 1=0 from ah hi,show u 0=0 from ah F,hγ0,A]
   · change A0 (e (u 0))=γW (u 1);rw[show u 1=0 from ah hi,show u 0=1 from ah F,hγW0,D]
   · change A1 (e (u 0))=γ (u 1);rw[show u 1=1 from ah hi,show u 0=0 from ah F,hγ1,A]
   · change A1 (e (u 0))=γW (u 1);rw[show u 1=1 from ah hi,show u 0=1 from ah F,hγW1,D]
   · rfl
   · exfalso;rw[hi] at F;norm_num at F
   · exfalso;rw[hi] at F;norm_num at F
   · rfl)
 obtain⟨Bup,a0⟩:=dp 1 (by omega) g1;have O:∀s:UI,Bup ![0,s]=γ s:=fun s =>(a0 ⟨![0,s],⟨0,ce rfl⟩⟩).trans (b2 ⟨![0,s],⟨0,ce rfl⟩⟩ 0 false rfl);have P:∀s:UI,Bup ![1,s]=γW s:=fun s =>(a0 ⟨![1,s],⟨0,cy rfl⟩⟩).trans (b2 ⟨![1,s],⟨0,cy rfl⟩⟩ 0 true rfl);have Q:∀t:UI,Bup ![t,0]=A0 (e t):=fun t =>(a0 ⟨![t,0],⟨1,ce rfl⟩⟩).trans (b2 ⟨![t,0],⟨1,ce rfl⟩⟩ 1 false rfl);have K:∀t:UI,Bup ![t,1]=A1 (e t):=fun t =>(a0 ⟨![t,1],⟨1,cy rfl⟩⟩).trans (b2 ⟨![t,1],⟨1,cy rfl⟩⟩ 1 true rfl)
 let c:Rl->UI:=fun a =>
   ⟨arccos a/pi,ic (Real.arccos_nonneg a) (aT gf),(i8 gf).mpr (Real.arccos_le_pi a)⟩
 have q:ak c :=ae (Real.continuous_arccos.div_const pi) _
 have l:∀x:dd,0≤x.1.1 1->e (c (x.1.1 0))=x.1:=fun x dz=>by
   have bu:|x.1.1 0|≤1:=(by rw[←sq_le_one_iff_abs_le_one];nlinarith[x.2,aq (x.1.1 1)]);have cw:pi*(c (x.1.1 0):Rl)=arccos (x.1.1 0) :=f3 _ (bG gf);apply ah;funext k;fin_cases k
   · change cos (pi*(c (x.1.1 0):Rl))=x.1.1 0;rw[cw,Real.cos_arccos (abs_le.mp bu).1 (abs_le.mp bu).2]
   · change sin (pi*(c (x.1.1 0):Rl))=x.1.1 1;rw[cw,Real.sin_arccos,show 1-x.1.1 0^2=x.1.1 1^2 from by linarith[x.2],sqrt_sq dz]
 have dv:ak (fun x:bp=>d8 (x.1 0) (x.1 1)):=by
   have h0:ak (fun x:bp=>x.1 0) :=(af 0).comp ac;have h1:ak (fun x:bp=>x.1 1) :=(af 1).comp ac;refine an fun a=>an fun b=>?_
   fin_cases a<;>fin_cases b <;>
     first
     | exact(h0.pow 2).sub (h1.pow 2)
     | exact(h1.pow 2).sub (h0.pow 2)
     | exact(ar h0).mul h1
     | exact ag
 have Z:ak (fun x:bp=>br sign (x.1 0) (x.1 1)) :=(continuous_const.matrix_mul dv).matrix_mul ag
 have w:∀a b:Rl,br sign (-a) (-b)=br sign a b:=fun a b=>by
   ext i j;cases sign<;>fin_cases i<;>fin_cases j<;>simp[br,bs,d8]
 let S:C(dd×UI,aJ 4 N) :=
   ⟨fun p=>Bup ![c (p.1.1.1 0),p.2],Bup.continuous.comp (an fun k=>by
      fin_cases k
      · exact q.comp ((af (0:Fin 2)).comp
          ((ac (p:=fun x:Fin 2->Rl=>x 0^2+x 1^2≤1)).comp
            ((ac (p:=fun x:bp=>x.1 0^2+x.1 1^2=1)).comp
             az)))
      · exact aH)⟩
 have a1:ak bb :=ae ((ac:ak (bZ:bp->Fin 2->Rl)).neg)
     (fun x=>by simp;exact x.2)
 let H:C(dd×UI,Rl) :=
   ⟨fun p=>p.1.1.1 0,(af (0:Fin 2)).comp
     ((ac:ak (bZ:bp->Fin 2->Rl)).comp
       ((ac:ak (bZ:dd->bp)).comp az))⟩
 have ba:∀p:dd×UI,bE 4 N ((Bup ![c (-H p),p.2]).1 *br sign ((bb p.1.1).1 0) ((bb p.1.1).1 1)) :=fun p=>(L (Bup ![c (-H p),p.2]) (bb p.1.1)
     (by have:=p.1.2;simp[bb];linarith)).2
 let a2:C(dd×UI,aJ 4 N) :=
   ⟨fun p=>⟨_,ba p⟩,ae
      ((aa (Bup.continuous.comp (an fun k=>by
          fin_cases k
          · exact q.comp H.continuous.neg
          · exact aH))).matrix_mul (Z.comp (a1.comp
            ((ac:ak (bZ:dd->bp)).comp
             az)))) ba⟩
 have du:c 1=0:=ah (by simp[c])
 have bu:c (-1)=1:=ah (by
   change arccos (-1)/pi=1;rw[Real.arccos_neg_one,dl (bG gf)])
 have v:∀p:dd×UI,p.1.1.1 1=0->S p=a2 p:=fun⟨x,s⟩ hx0=>by
   have dy:x.1.1 0^2=1:=(by have:=x.2;rw[hx0] at this;linarith);apply ah;change (Bup ![c (x.1.1 0),s]).1 =(Bup ![c (-x.1.1 0),s]).1*br sign (-x.1.1 0) (-x.1.1 1);rw[w];rcases sq_eq_one_iff.mp dy with h1|dR
   · rw[h1,hx0,du,bu,O,P];change (γ s).1=(γ s).1*br sign 1 0*br sign 1 0;have b1:=ed sign (a:=1) (b:=0) (by norm_num);have cL:br sign 1 0*br sign 1 0=1:=(by have:=b1.2.1;rwa[b1.1] at this);rw[Matrix.mul_assoc,cL,Matrix.mul_one]
   · rw[dR,neg_neg,hx0,bu,du,P,O,←w,neg_neg,neg_zero];rfl
 let BF:dd×UI->aJ 4 N:=fun p=>if 0≤p.1.1.1 1 then S p else a2 p
 have a3:ak BF:=by
   apply continuous_iff_isClosed.mpr;intro T hT;let SU:Set (dd×UI) := {p|0≤p.1.1.1 1};let SD:Set (dd×UI) := {p|p.1.1.1 1≤0}
   have db:ak (fun p:dd×UI=>p.1.1.1 1) :=(af (1:Fin 2)).comp
       ((ac (p:=fun x:Fin 2->Rl=>x 0^2+x 1^2≤1)).comp
         ((ac (p:=fun x:bp=>x.1 0^2+x.1 1^2=1)).comp
           az))
   have dw:SU∩BF ⁻¹' T=SU∩S ⁻¹' T:=by
     ext p;constructor
     · rintro ⟨h,Y⟩;exact⟨h,by have h':0≤p.1.1.1 1:=h;change (if 0≤p.1.1.1 1 then S p else a2 p)∈T at Y;rwa[bn h'] at Y⟩
     · rintro ⟨h,Y⟩;exact⟨h,by have h':0≤p.1.1.1 1:=h;change (if 0≤p.1.1.1 1 then S p else a2 p)∈T;rwa[bn h']⟩
   have dL:SD∩BF ⁻¹' T=SD∩a2 ⁻¹' T:=by
     ext p;constructor
     · rintro ⟨h,Y⟩;refine⟨h,?_⟩;change BF p∈T at Y;dsimp only [BF] at Y
       by_cases h0:0≤p.1.1.1 1
       · rw[bn h0,v p (bD h h0)] at Y;exact Y
       · rwa[aR h0] at Y
     · rintro ⟨h,Y⟩;refine⟨h,?_⟩;change BF p∈T;dsimp only [BF]
       by_cases h0:0≤p.1.1.1 1
       · rw[bn h0,v p (bD h h0)];exact Y
       · rwa[aR h0]
   have cW:BF ⁻¹' T=(SU∩BF ⁻¹' T)∪(SD∩BF ⁻¹' T):=by
     ext p;constructor
     · intro Y;exact(le_total 0 (p.1.1.1 1)).elim (fun h=>ce ⟨h,Y⟩) (fun h=>cy ⟨h,Y⟩)
     · rintro (⟨_,Y⟩|⟨_,Y⟩)<;>exact Y
   rw[cW,dw,dL]
   exact((gi ag db).inter (hT.preimage S.continuous)).union
     ((gi db ag).inter (hT.preimage a2.continuous))
 refine⟨⟨BF,a3⟩,fun x=>?_,fun x=>?_,fun x s=>?_⟩
 · change BF (x,0)=A0 x.1;dsimp only [BF];split_ifs with h
   · dsimp [S];rw[Q,l x h]
   · let y:dd:=⟨bb x.1,by have:=x.2;simp[bb];linarith⟩;have cU:0≤y.1.1 1:=(by change 0≤-x.1.1 1;linarith);apply ah;change (Bup ![c (y.1.1 0),0]).1*br sign (y.1.1 0) (y.1.1 1)=(A0 x.1).1;rw[Q,l y cU,←c0 y.1 y.2];have cR:bb y.1=x.1:=ah (by simp[y,bb]);rw[cR]
 · change BF (x,1)=A1 x.1;dsimp only [BF];split_ifs with h
   · dsimp [S];rw[K,l x h]
   · let y:dd:=⟨bb x.1,by have:=x.2;simp[bb];linarith⟩;have cU:0≤y.1.1 1:=(by change 0≤-x.1.1 1;linarith);apply ah;change (Bup ![c (y.1.1 0),1]).1*br sign (y.1.1 0) (y.1.1 1)=(A1 x.1).1;rw[K,l y cU,←c1 y.1 y.2];have cR:bb y.1=x.1:=ah (by simp[y,bb]);rw[cR]
 · let y:dd:=⟨bb x.1,by have:=x.2;simp[bb];linarith⟩;change (BF (y,s)).1=(BF (x,s)).1*br sign (x.1.1 0) (x.1.1 1);have b1:=ed sign x.2;have cL:br sign (x.1.1 0) (x.1.1 1)*br sign (x.1.1 0) (x.1.1 1)=1:=by have:=b1.2.1;rwa[b1.1] at this
   by_cases b3:0< x.1.1 1
   · have h1:0≤x.1.1 1:=aT b3;have h2:¬(0≤y.1.1 1):=(by change ¬(0≤-x.1.1 1);linarith);dsimp only [BF];rw[bn h1,aR h2];change (Bup ![c (-(-x.1.1 0)),s]).1*br sign (-(-x.1.1 0)) (-(-x.1.1 1)) =(Bup ![c (x.1.1 0),s]).1*br sign (x.1.1 0) (x.1.1 1);simp only [neg_neg]
   · by_cases cs:x.1.1 1<0
     · have h1:¬(0≤x.1.1 1):=not_le.mpr cs;have h2:0≤y.1.1 1:=(by change 0≤-x.1.1 1;linarith);dsimp only [BF];rw[aR h1,bn h2];change (Bup ![c (-x.1.1 0),s]).1 =(Bup ![c (-x.1.1 0),s]).1*br sign (-x.1.1 0) (-x.1.1 1) *br sign (x.1.1 0) (x.1.1 1);rw[w,Matrix.mul_assoc,cL,Matrix.mul_one]
     · have h0:x.1.1 1=0:=bD (not_lt.mp b3) (not_lt.mp cs);have da:y.1.1 1=0:=by change -x.1.1 1=0;linarith
       dsimp only [BF];rw[bn (le_of_eq h0.symm),bn (le_of_eq da.symm),
         v (y,s) da]
       change (Bup ![c (-(-x.1.1 0)),s]).1*br sign (-(-x.1.1 0)) (-(-x.1.1 1)) =(Bup ![c (x.1.1 0),s]).1*br sign (x.1.1 0) (x.1.1 1);simp only [neg_neg]
lemma gF {N:ℕ} (hN:7≤N) (sign:Bool)
   (bc:∀ (k:ℕ),k+4< N-> ∀g:C(bN (k+1),aJ 4 N),∃G:C(dc (k+1),aJ 4 N),∀x:bN (k+1),G x.1=g x)
   (A0 A1:C(bp,aJ 4 N))
   (bu:∀x:bp,x.1 0^2+x.1 1^2=1 ->(A0 (bb x)).1=(A0 x).1*br sign (x.1 0) (x.1 1))
   (b0:∀x:bp,x.1 0^2+x.1 1^2=1 ->(A1 (bb x)).1=(A1 x).1*br sign (x.1 0) (x.1 1))
   (G0 G1:C(jf,bk 4 N))
   (cw:∀x:bp,G0 (aZ x)=cM (A0 x))
   (b3:∀x:bp,G1 (aZ x)=cM (A1 x)) :
   ∃H:C(jf×UI,bk 4 N),(∀p,H (p,0)=G0 p)∧(∀p,H (p,1)=G1 p):=by
 obtain⟨B,L,K,a1⟩:=gc hN sign bc A0 A1 bu b0
 let c:C(dc 3,dc 2):=⟨fun u=>![u 0,u 1],
   an fun k=>by fin_cases k;exact af 0;exact af 1⟩
 let y:Fin 2->Bool->C(dc 3,dd):=fun a w =>
   ⟨fun u =>
     let v:dc 2:=fun k=>if k=a then (if w then 1 else 0) else c u k
     ⟨bP v,gY ⟨a,by dsimp [v];rw[bn rfl];cases w<;>simp⟩⟩,
    ae (gZ.comp (an fun k=>by
      by_cases hk:k=a
      · simp only [hk,↓reduceIte];exact ag
      · simp only [hk,↓reduceIte];exact(af k).comp c.continuous)) _⟩
 let o:Fin 2->Bool->C(dc 3,aJ 4 N):=fun a w =>B.comp ((y a w).prodMk ⟨fun u=>u 2,af 2⟩);let av:C(dc 2,bp):=⟨bP,gZ⟩
 let F2:Fin 3->Bool->C(dc 3,aJ 4 N):=fun i b =>
   match i with
   | 0=>o 0 b
   | 1=>o 1 b
   | 2=>(if b then A1 else A0).comp (av.comp c)
 have P:∀ (u:dc 3) (a:Fin 2) (w:Bool),(u ⟨a.1,by omega⟩:Rl)=(if w then 1 else 0) ->
     (fun k:Fin 2=>if k=a then (if w then (1:UI) else 0) else c u k)=c u:=by
   intro u a w h;funext k
   by_cases hk:k=a
   · subst hk;rw[bn rfl];apply ah
     fin_cases k
     · have h':(c u 0:Rl)=if w then 1 else 0:=h;cases w<;>simpa using h'.symm
     · have h':(c u 1:Rl)=if w then 1 else 0:=h;cases w<;>simpa using h'.symm
   · exact aR hk
 have l:∀ (u:dc 3) (a:Fin 2) (w:Bool),(u ⟨a.1,by omega⟩:Rl)=(if w then 1 else 0) ->
     ∃Z:(bP (c u)).1 0^2+(bP (c u)).1 1^2=1,o a w u=B (⟨bP (c u),Z⟩,u 2):=by
   intro u a w ha
   have W:io (c u):=⟨a,by
     have ha':(c u a:Rl)=if w then 1 else 0:=by fin_cases a<;>exact ha
     rw[ha'];cases w<;>simp⟩
   refine⟨gY W,?_⟩;change B (y a w u,u 2)=B (⟨bP (c u),_⟩,u 2);congr 2;apply ah;change bP (fun k=>if k=a then (if w then 1 else 0) else c u k)=_;rw[P u a w ha]
 have q:∀ (v:UI) (b1 b2:Bool),(v:Rl)=(if b1 then 1 else 0)->(v:Rl)=(if b2 then 1 else 0)->b1=b2:=by intro v b1 b2 h1 h2;cases b1<;>cases b2<;>first|rfl|(exfalso;rw[h1] at h2;norm_num at h2)
 obtain⟨g2,a3⟩:=gr (k:=2) F2 (fun u i j Q S hi hj=>by
   fin_cases i<;>fin_cases j
   · rw[q (u 0) Q S hi hj]
   · obtain⟨_,e1⟩:=l u 0 Q hi;obtain⟨_,e2⟩:=l u 1 S hj;exact e1.trans e2.symm
   · obtain⟨Z,e1⟩:=l u 0 Q hi;change o 0 Q u=(if S then A1 else A0) (bP (c u));rw[e1]
     cases S
     · rw[show u 2=0 from ah hj,L];rfl
     · rw[show u 2=1 from ah hj,K];rfl
   · obtain⟨_,e1⟩:=l u 1 Q hi;obtain⟨_,e2⟩:=l u 0 S hj;exact e1.trans e2.symm
   · rw[q (u 1) Q S hi hj]
   · obtain⟨Z,e1⟩:=l u 1 Q hi;change o 1 Q u=(if S then A1 else A0) (bP (c u));rw[e1]
     cases S
     · rw[show u 2=0 from ah hj,L];rfl
     · rw[show u 2=1 from ah hj,K];rfl
   · obtain⟨Z,e2⟩:=l u 0 S hj;change (if Q then A1 else A0) (bP (c u))=o 0 S u;rw[e2]
     cases Q
     · rw[show u 2=0 from ah hi,L];rfl
     · rw[show u 2=1 from ah hi,K];rfl
   · obtain⟨Z,e2⟩:=l u 1 S hj;change (if Q then A1 else A0) (bP (c u))=o 1 S u;rw[e2]
     cases Q
     · rw[show u 2=0 from ah hi,L];rfl
     · rw[show u 2=1 from ah hi,K];rfl
   · rw[q (u 2) Q S hi hj])
 obtain⟨Hcube,F⟩:=bc 2 (by omega) g2
 let Hdisk:C(bp×UI,aJ 4 N) :=
   ⟨fun p=>Hcube ![cE p.1 0,cE p.1 1,p.2],Hcube.continuous.comp (an fun k=>by
      fin_cases k
      · exact((af 0).comp hD).comp az
      · exact((af 1).comp hD).comp az
      · exact aH)⟩
 have D:∀ (x:bp) (hx:x.1 0^2+x.1 1^2=1) (s:UI),Hdisk (x,s)=B (⟨x,hx⟩,s):=fun x hx s=>by
   have hm:max |x.1 0| |x.1 1|≠0:=fun h=>by
     have ha:x.1 0=0:=abs_eq_zero.mp (bD (h ▸ le_max_left _ _) (ch _));have hb:x.1 1=0:=abs_eq_zero.mp (bD (h ▸ le_max_right _ _) (ch _));rw[ha,hb] at hx;norm_num at hx
   have a0:√(x.1 0^2+x.1 1^2)=1:=by rw[hx,sqrt_one]
   have W:∃ (a:Fin 2) (w:Bool),(cE x a:Rl)=if w then 1 else 0:=by
     rcases max_choice |x.1 0| |x.1 1| with h|h
     · have O:x.1 0≠0:=fun e=>hm (h.trans (by rw[e,abs_zero]))
       by_cases hp:0< x.1 0
       · refine⟨0,true,?_⟩;change ((if max |x.1 0| |x.1 1|=0 then (0:Fin 2->Rl) else _) 0+1)/2=1;rw[aR hm];dsimp;rw[a0,h,ja hp,one_div,inv_mul_cancel₀ O];norm_num
       · have hn:x.1 0<0:=a4 (not_lt.mp hp) O;refine⟨0,false,?_⟩;change ((if max |x.1 0| |x.1 1|=0 then (0:Fin 2->Rl) else _) 0+1)/2=0;rw[aR hm];dsimp;rw[a0,h,abs_of_neg hn];field_simp[O];ring
     · have O:x.1 1≠0:=fun e=>hm (h.trans (by rw[e,abs_zero]))
       by_cases hp:0< x.1 1
       · refine⟨1,true,?_⟩;change ((if max |x.1 0| |x.1 1|=0 then (0:Fin 2->Rl) else _) 1+1)/2=1;rw[aR hm];dsimp;rw[a0,h,ja hp,one_div,inv_mul_cancel₀ O];norm_num
       · have hn:x.1 1<0:=a4 (not_lt.mp hp) O;refine⟨1,false,?_⟩;change ((if max |x.1 0| |x.1 1|=0 then (0:Fin 2->Rl) else _) 1+1)/2=0;rw[aR hm];dsimp;rw[a0,h,abs_of_neg hn];field_simp[O];ring
   rcases W with⟨a,w,ha⟩
   let u:dc 3:=![cE x 0,cE x 1,s];have Y:c u=cE x:=by funext k;fin_cases k<;>rfl
   have a2:(u ⟨a.1,by omega⟩:Rl)=if w then 1 else 0:=by fin_cases a<;>exact ha
   have A:io u:=⟨⟨a.1,by omega⟩,by rw[a2];cases w<;>simp⟩;have h1:=(F ⟨u,A⟩).trans (a3 ⟨u,A⟩ ⟨a.1,by omega⟩ w a2);have h2:F2 ⟨a.1,by omega⟩ w u=o a w u:=by fin_cases a<;>rfl
   have cs:=P u a w a2;change Hcube u=B (⟨x,hx⟩,s);rw[h1,h2];change B (y a w u,s)=B (⟨x,hx⟩,s);congr 2;apply ah;change bP (fun k=>if k=a then (if w then 1 else 0) else c u k)=x;rw[cs,Y,eB]
 obtain⟨H,hH⟩:=ie
   ((⟨cM,h5 4 N⟩:C(aJ 4 N,bk 4 N)).comp Hdisk)
   (fun x s hx=>ah <| by
     have cL:(bb x).1 0^2+(bb x).1 1^2=1:=(by simp[bb];linarith);change plucker (Hdisk (bb x,s)).1=plucker (Hdisk (x,s)).1;rw[D (bb x) cL s,D x hx s,a1 ⟨x,hx⟩ s,ek,(ed sign hx).2.2.2,one_smul])
 refine⟨H,fun p=>?_,fun p=>?_⟩
 · obtain⟨x,rfl⟩:=dk p;rw[hH x 0,cw x];let u:dc 3:=![cE x 0,cE x 1,0];have A:io u:=⟨2,ce rfl⟩;have h1:Hcube u=A0 (bP (c u)) :=(F ⟨u,A⟩).trans (a3 ⟨u,A⟩ 2 false rfl);have Y:c u=cE x:=by funext k;fin_cases k<;>rfl
   exact am cM (h1.trans (by rw[Y,eB]))
 · obtain⟨x,rfl⟩:=dk p;rw[hH x 1,b3 x];let u:dc 3:=![cE x 0,cE x 1,1];have A:io u:=⟨2,cy rfl⟩;have h1:Hcube u=A1 (bP (c u)) :=(F ⟨u,A⟩).trans (a3 ⟨u,A⟩ 2 true rfl);have Y:c u=cE x:=by funext k;fin_cases k<;>rfl
   exact am cM (h1.trans (by rw[Y,eB]))
lemma fK {N:ℕ} (hN:7≤N)
  (fP:∀ (k:ℕ),k+4< N-> ∀g:C(bN (k+1),aJ 4 N),∃G:C(dc (k+1),aJ 4 N),∀x:bN (k+1),G x.1=g x)
  (G0:C(jf,bk 4 N))
  (M:C(bp,aQ (Fin N) (Fin 4) Rl))
  (c2:∀x:bp,x.1 0^2+x.1 1^2=1 ->M (bb x)=M x*d8 (x.1 0) (x.1 1))
  (a0:∀x:bp,∃A:aJ 4 N,plucker A.1=(G0 (aZ x)).1∧Set.range A.1.mulVec=Set.range (M x).mulVec) :
  ∃ (sign:Bool) (H:C(jf×UI,bk 4 N)),(∀p,H (p,0)=G0 p)∧(∀p,H (p,1)=gStd (by omega:6≤N) sign p):=by
 have _:dn (aK 3):=hZ 3;let S:bp->aQ (Fin 4) (Fin 4) Rl:=fun x=>(M x)ᵀ*M x;have L:ak S:=M.continuous.matrix_transpose.matrix_mul M.continuous;let qf:bp×aK 3->Rl:=fun p=>dotProduct p.2.1 ((S p.1).mulVec p.2.1)
 have F:ak qf:=by
  change ak (fun p:bp×aK 3=>∑a:Fin 4,p.2.1 a*∑b:Fin 4,S p.1 a b*p.2.1 b)
  exact continuous_finsetSum _ fun a _ =>((af a).comp (aa aH)).mul
      (continuous_finsetSum _ fun b _ =>(((af b).comp ((af a).comp
         (L.comp az)))).mul
         ((af b).comp (aa aH)))
 have cL:∀ (x:bp) (w:Fin 4->Rl),
    dotProduct w ((S x).mulVec w)=∑i:Fin N,((M x).mulVec w i)^2:=fun x w=>by
  dsimp [S];rw[←cd,dotProduct_mulVec,vecMul_transpose];exact au rfl fun i _=>(sq _).symm
 have Q:∀p:bp×aK 3,0< qf p:=fun⟨x,w⟩=>by
  change 0< dotProduct w.1 ((S x).mulVec w.1);rw[cL]
  by_contra g0
  have fN:(M x).mulVec w.1=0:=funext fun i=>sq_eq_zero_iff.mp <| bD
    (le_trans (single_le_sum (fun j _=>aq _) (a5 i))
      (by linarith[ew fun j (_:j∈univ)=>aq ((M x).mulVec w.1 j)]))
    (aq _)
  obtain⟨A,_,hr⟩:=a0 x;let LM:(Fin 4->Rl) →ₗ[Rl] (Fin N->Rl):=Matrix.mulVecLin (M x);let LA:(Fin 4->Rl) →ₗ[Rl] (Fin N->Rl):=Matrix.mulVecLin A.1
  have bu:b8 LA:=fun u v g2=>by
    have h:=am A.1ᵀ.mulVec g2;change A.1ᵀ.mulVec (A.1.mulVec u)=A.1ᵀ.mulVec (A.1.mulVec v) at h;rwa[cd,cd,A.2,Matrix.one_mulVec,Matrix.one_mulVec] at h
  have Y:LinearMap.range LM=LinearMap.range LA :=SetLike.ext' hr.symm;have fn:Module.finrank Rl (LinearMap.range LM)=4:=by rw[Y,LinearMap.finrank_range_of_inj bu,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have du:Module.finrank Rl (ker LM)=0:=by
    have:=LinearMap.finrank_range_add_finrank_ker LM
    rw[fn,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this;omega
  have d0:w.1∈(⊥:Submodule Rl (Fin 4->Rl)) :=(Submodule.finrank_eq_zero.mp du) ▸ (show w.1∈ker LM from fN);have dw:w.1=0:=(Submodule.mem_bot Rl).mp d0
  have:=w.2;simp[dw] at this
 have eU:(Set.univ:Set (bp×aK 3)).Nonempty :=
  ⟨(⟨0,by simp⟩,⟨![1,0,0,0],by simp[sum_univ_four]⟩),trivial⟩
 obtain⟨c1,_,cW⟩:=isCompact_univ.exists_isMinOn eU F.continuousOn;obtain⟨D,_,dR⟩:=isCompact_univ.exists_isMaxOn eU F.continuousOn;let c0:Rl:=qf c1;let C:Rl:=qf D+1;have f1:0< c0:=Q c1;have hC:0< C:=by linarith[Q D]
 have a1:∀ (x:bp) (w:Fin 4->Rl),c0*dotProduct w w≤dotProduct w ((S x).mulVec w) ∧
    dotProduct w ((S x).mulVec w)≤qf D*dotProduct w w:=fun x w=>by
  by_cases hw:dotProduct w w=0
  · have dw:w=0:=funext fun a=>sq_eq_zero_iff.mp <| bD
      (le_trans (single_le_sum (fun b _=>aq (w b)) (a5 a))
        (by simpa[dotProduct,sq] using le_of_eq hw)) (aq _)
    simp[dw]
  · have cw:0< dotProduct w w:=a4
      (ew fun a _=>by rw[←sq];exact aq (w a)) (Ne.symm hw)
    let r:Rl:=√(dotProduct w w);have e1:0< r:=bo cw;have eV:r^2=dotProduct w w:=sq_sqrt (aT cw)
    let u:aK 3:=⟨fun a=>w a/r,by
      simp_rw[fG,←sum_div,eV,sq];exact dl (bG cw)⟩
    have a2:c0≤qf (x,u):=cW trivial;have ba:qf (x,u)≤qf D:=dR trivial;have ej:qf (x,u)=dotProduct w ((S x).mulVec w)/dotProduct w w:=by have g1:u.1=r⁻¹•w:=funext fun a=>(by dsimp [u];rw[div_eq_inv_mul]);change dotProduct u.1 ((S x).mulVec u.1)=_;rw[g1,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←mul_inv,←sq,eV,inv_mul_eq_div]
    rw[ej,le_div_iff₀ cw] at a2;rw[ej,div_le_iff₀ cw] at ba;exact⟨a2,ba⟩
 let θ:Rl:=1-c0/C
 have hθ0:0≤θ:=by
  dsimp [θ];rw[sub_nonneg,i8 hC]
  have:c0≤qf D:=cW (a:=D) trivial
  dsimp [C];linarith
 have hθ1:θ<1:=(by dsimp [θ];linarith[div_pos f1 hC]);let T:bp->aQ (Fin 4) (Fin 4) Rl:=fun x=>1-C⁻¹•S x;have bj:ak T:=aO (L.const_smul C⁻¹)
 have q:∀x,(T x)ᵀ=T x:=fun x=>by
  simp[T,S,Matrix.transpose_sub,transpose_smul,transpose_mul]
 have o:∀x w,0≤dotProduct w ((T x).mulVec w):=fun x w=>by
  have fl:=(a1 x w).2
  have gL:0≤dotProduct w w :=
    ew fun a _=>by rw[←sq];exact aq (w a)
  simp only [T,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,sub_nonneg]
  rw[inv_mul_le_iff₀ hC]
  calc dotProduct w ((S x).mulVec w)≤qf D*dotProduct w w:=fl
    _≤C*dotProduct w w:=fy (by dsimp [C];linarith) gL
 have K:∀x w,dotProduct w ((T x).mulVec w)≤θ*dotProduct w w:=fun x w=>by
  have fY:=(a1 x w).1
  simp only [T,θ,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  have:C⁻¹*(c0*dotProduct w w)≤C⁻¹*dotProduct w ((S x).mulVec w) :=aY fY (inv_nonneg.mpr (aT hC))
  rw[div_eq_mul_inv];linarith
 have bi:ak (fun x:bp=>bl (T x)) :=an fun i=>an fun j =>continuous_tsum
      (fun m=>ar
        ((af j).comp ((af i).comp (bj.pow m))))
      (summable_geometric_of_lt_one hθ0 hθ1)
      (fun m x=>by
        rw[cF,dV,co (dg m).1]
        exact le_trans (mul_le_of_le_one_left (ch _) (dg m).2)
         (gu hθ0 (T x) (q x) (o x) (K x) m i j))
 have a3:∀x:bp,bE 4 N ((1/√C)•(M x*bl (T x))):=fun x=>by
  obtain⟨g4,cs,_⟩:=fF hθ0 hθ1 (T x) (q x) (o x) (K x);have fq:C⁻¹•S x=1-T x:=by simp[T]
  calc ((1/√C)•(M x*bl (T x)))ᵀ *
        ((1/√C)•(M x*bl (T x)))
      = ((1/√C)^2)•((bl (T x))ᵀ*S x*bl (T x)):=by simp[S,transpose_smul,transpose_mul,smul_mul,Matrix.mul_smul,smul_smul,sq,Matrix.mul_assoc]
    _=bl (T x)*(C⁻¹•S x)*bl (T x):=by rw[one_div,inv_pow,sq_sqrt (aT hC),g4,Matrix.mul_smul,smul_mul]
    _=1:=by rw[fq,cs]
 let P:C(bp,aJ 4 N) :=
  ⟨fun x=>⟨(1/√C)•(M x*bl (T x)),a3 x⟩,ae
     ((M.continuous.matrix_mul bi).const_smul (1/√C)) a3⟩
 have dp:∀x:bp,x.1 0^2+x.1 1^2=1 ->(P (bb x)).1=(P x).1*d8 (x.1 0) (x.1 1):=fun x hx=>by
  obtain⟨cV,bc,_⟩:=j7 hx;obtain⟨_,_,cR⟩:=fF hθ0 hθ1 (T x) (q x) (o x) (K x)
  have da:T (bb x)=(d8 (x.1 0) (x.1 1))ᵀ*T x*d8 (x.1 0) (x.1 1):=by
    have db:S (bb x)=(d8 (x.1 0) (x.1 1))ᵀ*S x*d8 (x.1 0) (x.1 1):=by dsimp [S];rw[c2 x hx];simp[transpose_mul,Matrix.mul_assoc]
    dsimp [T];rw[db,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,cV,bc,
      Matrix.mul_smul,smul_mul]
  change (1/√C)•(M (bb x)*bl (T (bb x)))=((1/√C)•(M x*bl (T x)))*d8 (x.1 0) (x.1 1);rw[da,c2 x hx,cR _ (by rw[cV,bc]) (by rw[cV,bc])];simp only [cV,←Matrix.mul_assoc,smul_mul];congr 1
  calc M x*d8 (x.1 0) (x.1 1)*d8 (x.1 0) (x.1 1)*bl (T x)*d8 (x.1 0) (x.1 1)
      = M x*(d8 (x.1 0) (x.1 1)*d8 (x.1 0) (x.1 1))*bl (T x)*d8 (x.1 0) (x.1 1):=by simp only [Matrix.mul_assoc]
    _=M x*bl (T x)*d8 (x.1 0) (x.1 1):=by rw[bc,Matrix.mul_one]
 have Z:∀x:bp,plucker (P x).1=(G0 (aZ x)).1∨plucker (P x).1=-(G0 (aZ x)).1:=by
  intro x;obtain⟨A,fk,fX⟩:=a0 x
  have fc:Set.range (P x).1.mulVec=Set.range (M x).mulVec:=by
    ext v;constructor
    · rintro ⟨w,rfl⟩
      exact⟨(1/√C)•(bl (T x)).mulVec w,by
        symm;change ((1/√C)•(M x*bl (T x))).mulVec w=_;rw[Matrix.smul_mulVec,←cd,←mulVec_smul]⟩
    · rintro ⟨w,rfl⟩
      obtain⟨_,cs,_⟩:=fF hθ0 hθ1 (T x) (q x) (o x) (K x);let u:Fin 4->Rl:=√C•((1-T x)*bl (T x)).mulVec w;refine⟨u,?_⟩;change ((1/√C)•(M x*bl (T x))).mulVec u=(M x).mulVec w;dsimp only [u]
      have dL:(M x*bl (T x))*((1-T x)*bl (T x))=M x:=by
        calc M x*bl (T x)*((1-T x)*bl (T x))
          = M x*(bl (T x)*(1-T x)*bl (T x)):=by simp only [Matrix.mul_assoc]
         _=M x:=by rw[cs,Matrix.mul_one]
      rw[Matrix.smul_mulVec,mulVec_smul,smul_smul,one_div,inv_mul_cancel₀ (bG (bo hC)),one_smul,cd,dL]
  rw[←fk];exact gw A (P x) (fX.trans fc.symm)
 let c:bp->Rl:=fun x =>∑j:Fin 4↪Fin N,plucker (P x).1 j*(G0 (aZ x)).1 j
 have B:ak c:=continuous_finsetSum _ fun j _ =>(((af j).comp ((ip 4 N).comp
    (aa P.continuous)))).mul
    ((af j).comp (aa
      (G0.continuous.comp aZ.continuous)))
 have y:∀x:bp,0<∑j:Fin 4↪Fin N,plucker (P x).1 j^2:=fun x=>by
  by_contra g0
  refine jU (P x) (funext fun j=>sq_eq_zero_iff.mp <| bD
    (le_trans (single_le_sum (fun l _=>aq _) (a5 j))
      (by linarith[ew fun l (_:l∈univ)=>aq (plucker (P x).1 l)]))
    (aq _))
 have e:∀x:bp,c x≠0:=fun x=>by
  have hp:=y x;rcases Z x with h|h
  · have:c x=∑j,plucker (P x).1 j^2:=by dsimp [c];simp_rw[←h,sq]
    linarith
  · have:c x=-(∑j,plucker (P x).1 j^2):=by dsimp [c];have hg:(G0 (aZ x)).1=-plucker (P x).1:=(by rw[h,neg_neg]);simp_rw[hg,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,sq]
    linarith
 let x0:bp:=⟨0,by simp⟩;let sign:Bool:=if 0< c x0 then true else false
 have W:∀x:bp,plucker ((P x).1*bs sign)=(G0 (aZ x)).1:=by
  have b0:(∀x,0< c x)∨(∀x,c x<0):=by
    by_cases h0:0< c x0
    · left;intro x
      by_contra dv
      have e2:c x<0:=a4 (not_lt.mp dv) (e x)
      have dy:=fO.intermediate_value (a:=x) (b:=x0) trivial trivial
        B.continuousOn
      obtain⟨z,_,hz⟩:=dy (show(0:Rl)∈Icc (c x) (c x0) from
        ⟨aT e2,aT h0⟩)
      exact e z hz
    · right;intro x;have h0':c x0<0:=a4 (not_lt.mp h0) (e x0)
      by_contra dv
      have fw:0< c x:=a4 (not_lt.mp dv) (Ne.symm (e x))
      have dy:=fO.intermediate_value (a:=x0) (b:=x) trivial trivial
        B.continuousOn
      obtain⟨z,_,hz⟩:=dy (show(0:Rl)∈Icc (c x0) (c x) from
        ⟨aT h0',aT fw⟩)
      exact e z hz
  intro x;rw[ek];have hp:=y x
  by_cases h0:0< c x0
  · have av:sign=true:=bn h0;have e0:0< c x:=b0.resolve_right (fun h=>not_lt.mpr (aT (h x0)) h0) x;have b1:(bs sign).det=1:=(by simp[av,bs,Fin.prod_univ_four]);rw[b1,one_smul];refine(Z x).resolve_right fun b3=>?_;have hg:(G0 (aZ x)).1=-plucker (P x).1:=by rw[b3,neg_neg]
    have:c x=-(∑j,plucker (P x).1 j^2):=by dsimp [c];simp_rw[hg,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,sq]
    linarith
  · have av:sign=false:=aR h0;have eW:c x<0:=b0.resolve_left (fun h=>h0 (h x0)) x;have b1:(bs sign).det=-1:=(by simp[av,bs,Fin.prod_univ_four]);rw[b1,neg_one_smul]
    have b3:plucker (P x).1=-(G0 (aZ x)).1 :=(Z x).resolve_left fun dz=>by
        have:c x=∑j,plucker (P x).1 j^2:=by dsimp [c];simp_rw[←dz,sq]
        linarith
    rw[b3,neg_neg]
 have O:∀x:bp,bE 4 N ((P x).1*bs sign):=fun x=>by
  have gU:(bs sign)ᵀ=bs sign:=(by simp[bs]);have b2:bs sign*bs sign=1:=by ext i j;cases sign<;>fin_cases i<;>fin_cases j<;>simp[bs]
  calc ((P x).1*bs sign)ᵀ*((P x).1*bs sign)
      = bs sign*((P x).1ᵀ*(P x).1)*bs sign:=by simp[transpose_mul,gU,Matrix.mul_assoc]
    _=1:=by rw[(P x).2,Matrix.mul_one,b2]
 let A0:C(bp,aJ 4 N) :=
  ⟨fun x=>⟨(P x).1*bs sign,O x⟩,ae
     ((aa P.continuous).matrix_mul ag) O⟩
 have cU:∀x:bp,x.1 0^2+x.1 1^2=1 ->(A0 (bb x)).1=(A0 x).1*br sign (x.1 0) (x.1 1):=fun x hx=>by
  have b2:bs sign*bs sign=1:=by ext i j;cases sign<;>fin_cases i<;>fin_cases j<;>simp[bs,]
  change (P (bb x)).1*bs sign=((P x).1*bs sign)*(bs sign*d8 (x.1 0) (x.1 1)*bs sign);rw[dp x hx]
  calc (P x).1*d8 (x.1 0) (x.1 1)*bs sign
      = (P x).1*(bs sign*bs sign)*d8 (x.1 0) (x.1 1)*bs sign:=by rw[b2,Matrix.mul_one]
    _=((P x).1*bs sign)*(bs sign*d8 (x.1 0) (x.1 1)*bs sign):=by simp[Matrix.mul_assoc]
 obtain⟨H,gR,gv⟩:=gF hN sign fP A0
  (c3 (by omega:6≤N) sign) cU
  (el (by omega:6≤N) sign) G0 (gStd (by omega:6≤N) sign)
  (fun x=>ah (W x).symm) (gStd_disk (by omega:6≤N) sign)
 exact⟨sign,H,gR,gv⟩
end kV
namespace P4
def bB {k:ℕ} (x:dc (k+1)):Rl :=
 2*‖fun j:Fin (k+1)=>(x j:Rl)-1/2‖
lemma di {k:ℕ} (x:dc (k+1)) :
    0≤bB x∧bB x≤1∧(io x↔bB x=1):=by
  have e:0≤bB x:=cm (by norm_num) (norm_nonneg _);have c:∀j:Fin (k+1),|(x j:Rl)-1/2|≤1/2:=fun j =>abs_le.mpr ⟨by linarith[(x j).2.1],by linarith[(x j).2.2]⟩
  have u:bB x≤1:=by
    have:‖fun j:Fin (k+1)=>(x j:Rl)-1/2‖≤1/2 :=(ey (by norm_num)).mpr fun j=>by simpa[cF] using c j
    dsimp [bB];linarith
  refine⟨e,u,⟨fun⟨j,q⟩=>bD u ?_,fun w=>?_⟩⟩
  · have l:=norm_le_pi_norm (fun i:Fin (k+1)=>(x i:Rl)-1/2) j;rw[cF] at l
    have:|(x j:Rl)-1/2|=1/2:=by rcases q with h|h<;>rw[h]<;>norm_num
    dsimp [bB];linarith
  · have v:‖fun i:Fin (k+1)=>(x i:Rl)-1/2‖=1/2:=by dsimp [bB] at w;linarith
    obtain⟨j,_,q⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i:Fin (k+1)=>‖(x i:Rl)-1/2‖₊)
    have o:|(x j:Rl)-1/2|=1/2:=by
      have:((univ.sup' Finset.univ_nonempty
          (fun i:Fin (k+1)=>‖(x i:Rl)-1/2‖₊):NNReal):Rl) =
          ‖fun i:Fin (k+1)=>(x i:Rl)-1/2‖:=by
        change _=((‖fun i:Fin (k+1)=>(x i:Rl)-1/2‖₊:NNReal):Rl);rw[Pi.nnnorm_def,Finset.sup'_eq_sup]
      rw[←cF,←coe_nnnorm,←q,this,v]
    refine⟨j,?_⟩;rcases eq_or_eq_neg_of_abs_eq o with h|h
    · exact cy (by linarith)
    · exact ce (by linarith)
lemma dN (k:ℕ):ak (bB (k:=k)) :=ar (continuous_norm.comp (an fun j =>(aa (af j)).sub ag))
def ep {k:ℕ} (x:dc (k+1)) (s:Rl) (e:0≤s)
  (h:s*bB x≤1):dc (k+1):=fun j =>
 ⟨1/2+s*((x j:Rl)-1/2),by
  have l:|(x j:Rl)-1/2|≤bB x/2:=by
   have:=norm_le_pi_norm (fun i:Fin (k+1)=>(x i:Rl)-1/2) j
   rw[cF] at this;dsimp [bB];linarith
  have c:|s*((x j:Rl)-1/2)|≤1/2:=(by rw[dV,co e];nlinarith[aY l e]);rw[abs_le] at c;constructor<;>linarith⟩
def eo {k:ℕ} (x:dc (k+1)) (e:0< bB x):bN (k+1) :=
 ⟨ep x (bB x)⁻¹ (inv_nonneg.mpr e.le) (le_of_eq (inv_mul_cancel₀ e.ne')),by
  rw[(di _).2.2];change 2*‖fun j:Fin (k+1)=>1/2+(bB x)⁻¹*((x j:Rl)-1/2)-1/2‖=1
  have c:(fun j:Fin (k+1)=>1/2+(bB x)⁻¹*((x j:Rl)-1/2)-1/2) =
   (bB x)⁻¹•(fun j:Fin (k+1)=>(x j:Rl)-1/2):=by ext j;simp
  rw[c,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr e.le)];have h:‖fun j:Fin (k+1)=>(x j:Rl)-1/2‖=bB x/2:=(by dsimp [bB];ring);rw[h];field_simp[e.ne']⟩
lemma je {k:ℕ} (x:bN (k+1)) :
  eo x.1 (by rw[(di x.1).2.2.mp x.2];norm_num)=x:=by
 apply ah;funext j;apply ah;dsimp [eo,ep];rw[(di x.1).2.2.mp x.2];ring
lemma jI {k:ℕ} {Y:Type} [ai Y]
   (fin_:C(dc (k+1),Y)) (c:C(bN (k+1)×UI,Y))
   (e:∀y:bN (k+1),fin_ y.1=c (y,1)) :
   ∃G:C(dc (k+1),Y),∀y:bN (k+1),G y.1=c (y,0):=by
 let S1:Set (dc (k+1)) := {x|bB x≤1/2};let S2:Set (dc (k+1)) := {x|1/2≤bB x};let u:S1->Y:=fun x=>fin_ (ep x.1 2 (by norm_num) (by have:bB x.1≤1/2:=x.2;linarith))
 let l:S2->Y:=fun x =>
   c (eo x.1 (by have:1/2≤bB x.1:=x.2;linarith),
    ⟨2-2*bB x.1,by linarith[(di x.1).2.1],by have:1/2≤bB x.1:=x.2;linarith⟩)
 have A:ak u:=fin_.continuous.comp (an fun j =>ae (jm (ar
    ((aa ((af j).comp ac)).sub
     ag))) _)
 have B:ak l:=c.continuous.comp ((ae (an fun j =>ae (jm
    ((((dN k).comp ac).inv₀ (fun x=>by have:1/2≤bB x.1:=x.2;change bB x.1≠0;linarith)).mul
     ((aa ((af j).comp ac)).sub
       ag))) _) _).prodMk
   (ae (aO
    (ar ((dN k).comp ac))) _))
 classical
 let G:dc (k+1)->Y:=fun x =>
   if h:bB x≤1/2 then u ⟨x,h⟩ else l ⟨x,le_of_not_ge h⟩
 refine⟨⟨G,?_⟩,fun y=>?_⟩
 · apply continuous_iff_isClosed.mpr;intro F D
   have K:IsClosed (S1∩G ⁻¹' F):=by
    have heq:S1∩G ⁻¹' F=bZ '' (u ⁻¹' F):=by
     ext x;constructor
     · rintro ⟨i,hGx⟩;refine⟨⟨x,i⟩,?_,rfl⟩;have hx':bB x≤1/2:=i;have h':G x∈F:=hGx;dsimp only [G] at h';rwa[bC hx'] at h'
     · rintro ⟨⟨x,i⟩,hgx,rfl⟩;exact⟨i,by have hx':bB x≤1/2:=i;show G x∈F;dsimp only [G];rwa[bC hx']⟩
    rw[heq];exact(gi (dN k) ag).isClosedEmbedding_subtypeVal.isClosedMap _ (D.preimage A)
   have H:IsClosed (S2∩G ⁻¹' F):=by
    have heq:S2∩G ⁻¹' F=bZ '' (l ⁻¹' F):=by
     ext x;constructor
     · rintro ⟨i,hGx⟩;refine⟨⟨x,i⟩,?_,rfl⟩
       by_cases h:bB x≤1/2
       · have w:bB x=1/2:=bD h i;have q:ep x 2 (by norm_num) (by linarith)=(eo x (by linarith)).1:=(by funext j;apply ah;simp[ep,eo,w]);have o:u ⟨x,h⟩=l ⟨x,i⟩:=(by dsimp only [u,l];rw[q,e];exact am c (b4 rfl (ah (by change (1:Rl)=2-2*bB x;linarith))));change l ⟨x,i⟩∈F;rw[←o];have h':G x∈F:=hGx;dsimp only [G] at h';rwa[bC h] at h'
       · have h':G x∈F:=hGx;dsimp only [G] at h';rwa[bM h] at h'
     · rintro ⟨⟨x,i⟩,hgx,rfl⟩;refine⟨i,?_⟩
       by_cases h:bB x≤1/2
       · have w:bB x=1/2:=bD h i;have q:ep x 2 (by norm_num) (by linarith)=(eo x (by linarith)).1:=(by funext j;apply ah;simp[ep,eo,w]);have o:u ⟨x,h⟩=l ⟨x,i⟩:=by dsimp only [u,l];rw[q,e];exact am c (b4 rfl (ah (by change (1:Rl)=2-2*bB x;linarith)))
         show G x∈F;dsimp only [G];rw[bC h,o];exact hgx
       · show G x∈F;dsimp only [G];rw[bM h];exact hgx
    rw[heq];exact(gi ag (dN k)).isClosedEmbedding_subtypeVal.isClosedMap _ (D.preimage B)
   convert K.union H using 1;ext x;simp only [Set.mem_union,Set.mem_inter_iff];change _↔(bB x≤1/2∧_)∨(1/2≤bB x∧_);exact⟨fun h=>(le_total (bB x) (1/2)).imp (fun a=>⟨a,h⟩) (fun a=>⟨a,h⟩),fun h=>h.elim And.right And.right⟩
 · have w:bB y.1=1:=(di y.1).2.2.mp y.2;have v:¬bB y.1≤1/2:=(by linarith);change G y.1=c (y,0);dsimp only [G];rw[bM v];dsimp only [l];exact am c (b4 (je y) (ah (by change 2-2*bB y.1=0;linarith)))
lemma g8 {k m:ℕ} (G:C(dc (k+1),Fin (m+1)->Rl))
   {ε:Rl} (hε:0<ε) :
   ∃ (K:NNReal) (F:dc (k+1)->Fin (m+1)->Rl),LipschitzWith K F∧∀x,‖F x-G x‖<ε:=by
 let A:Subalgebra Rl C(dc (k+1),Rl) :=
   { carrier := {f | ∃ K : NNReal, LipschitzWith K f}
     mul_mem':=fun {f g} ⟨Kf,v⟩ ⟨Kg,hg⟩=>by
       obtain⟨Cf,w⟩:=(isCompact_range f.continuous).isBounded.exists_norm_le;obtain⟨Cg,L⟩:=(isCompact_range g.continuous).isBounded.exists_norm_le;let M:Rl:=max Cf 0*Kg+max Cg 0*Kf;have S:0≤M:=(by positivity);refine⟨⟨M,S⟩,LipschitzWith.of_dist_le_mul fun x y=>?_⟩;simp only [ContinuousMap.mul_apply,fT];have D:|f x|≤max Cf 0:=le_trans (by simpa using w (f x) ⟨x,rfl⟩) (le_max_left _ _);have B:|g y|≤max Cg 0:=le_trans (by simpa using L (g y) ⟨y,rfl⟩) (le_max_left _ _)
       calc |f x*g x-f y*g y|
           = |f x*(g x-g y)+(f x-f y)*g y|:=by ring_nf
         _≤|f x| *|g x-g y| +|f x-f y| *|g y| :=(abs_add_le _ _).trans (add_le_add (dV _ _).le (dV _ _).le)
         _≤max Cf 0*(Kg*dist x y)+(Kf*dist x y)*max Cg 0 :=add_le_add (mul_le_mul D (by simpa[fT] using hg.dist_le_mul x y) (ch _) (le_max_right _ _))
               (mul_le_mul (by simpa[fT] using v.dist_le_mul x y) B (ch _) (by positivity))
         _=M*dist x y:=by dsimp [M];ring
     one_mem':=⟨0,LipschitzWith.const 1⟩
     add_mem':=fun⟨Kf,v⟩ ⟨Kg,hg⟩=>⟨Kf+Kg,v.add hg⟩
     zero_mem':=⟨0,LipschitzWith.const 0⟩
     algebraMap_mem':=fun c=>⟨0,LipschitzWith.const c⟩}
 have u:A.SeparatesPoints:=fun x y H=>by
   have:∃j,x j≠y j:=by by_contra h;push Not at h;exact H (funext h)
   rcases this with⟨j,Q⟩
   let O:C(dc (k+1),Rl):=⟨fun z=>(z j:Rl),aa (af j)⟩
   exact⟨O,⟨O,⟨1,LipschitzWith.of_dist_le_mul fun a b=>by
    rw[NNReal.coe_one,one_mul];exact dist_le_pi_dist a b j⟩,rfl⟩,fun e=>Q (ah e)⟩
 have o:∀i:Fin (m+1),∃ (K:NNReal) (f:dc (k+1)->Rl),LipschitzWith K f∧∀x,|f x-G x i| < ε:=fun i=>by
   let Gi:C(dc (k+1),Rl):=⟨fun x=>G x i,(af i).comp G.continuous⟩;have l:=ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A u;have q:Gi∈A.topologicalClosure:=(by rw[l];trivial);obtain⟨f,⟨K,P⟩,v⟩:=Metric.mem_closure_iff.mp q ε hε
   exact⟨K,f,P,fun x=>eg
    (by rw[←fT];exact(ContinuousMap.dist_apply_le_dist (f:=f) (g:=Gi) x).trans (le_of_eq (dist_comm _ _))) v⟩
 choose K F hlip hclose using o
 refine⟨univ.sup K,fun x i=>F i x,LipschitzWith.of_dist_le_mul fun x y=>?_,fun x=>?_⟩
 · refine(dist_pi_le_iff (cm (NNReal.coe_nonneg _) ix)).mpr fun i =>((hlip i).dist_le_mul x y).trans
     (fy (NNReal.coe_le_coe.mpr (Finset.le_sup (a5 i))) ix)
 · exact(pi_norm_lt_iff hε).mpr fun i=>by simpa[cF] using hclose i x
lemma i4 {k m:ℕ} (a0:k< m) {K:NNReal}
    (F:dc (k+1)->Fin (m+1)->Rl) (hF:LipschitzWith K F) {δ:Rl} (hδ:0<δ) :
    ∃p:Fin (m+1)->Rl,‖p‖≤δ∧∀x,F x≠p:=by
  have u:∀ (c:Fin (m+1)->Rl) (r:Rl),0≤r ->volume (closedBall c r)=ENNReal.ofReal ((2*r)^(m+1)):=(by intro c r hr;rw[closedBall_pi _ hr,volume_pi,MeasureTheory.Measure.pi_pi];simp_rw[Real.volume_closedBall];rw[Finset.prod_const,Finset.card_fin,←ENNReal.ofReal_pow (by positivity)]);let L:Rl:=max (K:Rl) 1;have hL:0< L:=lt_of_lt_of_le zero_lt_one (le_max_right _ _);obtain⟨M,hM⟩:=exists_nat_gt ((2*L)^(m+1)/(2*δ)^(m+1))
  have o:0< M:=Nat.pos_of_ne_zero fun h=>by
    rw[h,Nat.cast_zero] at hM;linarith[div_pos (pow_pos (show 0<2*L by linarith) (m+1)) (pow_pos (show 0<2*δ by linarith) (m+1))]
  have e:(0:Rl)< M:=Nat.cast_pos.mpr o
  let l (q:Fin (k+1)->Fin M):Set (dc (k+1)) :=
    {x|∀j,|(x j:Rl)-((q j:Rl)+1/2)/M|≤1/(2*M)}
  have G:Set.range F⊆⋃ q:Fin (k+1)->Fin M,F '' l q:=by
    rintro _ ⟨x,rfl⟩;refine Set.mem_iUnion.mpr ?_
    have Z:∀j:Fin (k+1),∃a:Fin M,|(x j:Rl)-((a:Rl)+1/2)/M|≤1/(2*M):=fun j=>by
      let n:ℕ:=min (Nat.floor ((x j:Rl)*M)) (M-1);refine⟨⟨n,by omega⟩,abs_le.mpr ?_⟩;have W:=(x j).2.1;have a3:=(x j).2.2;have A:0≤(x j:Rl)*M:=cm W e.le;have av:(x j:Rl)*M≤M:=(by nlinarith);rcases le_total (Nat.floor ((x j:Rl)*M)) (M-1) with P|O
      · have hn:(n:Rl)=(Nat.floor ((x j:Rl)*M):Rl):=(by simp[n,min_eq_left P]);have Y:=Nat.floor_le A;have h2:=(Nat.lt_floor_add_one ((x j:Rl)*M)).le;have h1':(Nat.floor ((x j:Rl)*M):Rl)≤(x j:Rl)*M:=Nat.floor_le A;have h2':(x j:Rl)*M≤(Nat.floor ((x j:Rl)*M):Rl)+1:=(Nat.lt_floor_add_one _).le;have H:|(x j:Rl)-((n:Rl)+1/2)/M|=|(x j:Rl)*M-((n:Rl)+1/2)| /M:=(by rw[show(x j:Rl)-((n:Rl)+1/2)/M=((x j:Rl)*M-((n:Rl)+1/2))/M by field_simp[e.ne'],abs_div,ja e]);rw[←abs_le,H,hn,show(1:Rl)/(2*M)=(1/2)/M by ring,div_le_div_iff_of_pos_right e,abs_le];constructor<;>linarith
      · have hn:(n:Rl)=(M:Rl)-1:=by simp[n,min_eq_right O,Nat.cast_sub o]
        have Y:(M:Rl)-1≤(x j:Rl)*M:=by
          have:((M-1:ℕ):Rl)≤(Nat.floor ((x j:Rl)*M):Rl):=Nat.cast_le.mpr O
          rw[Nat.cast_sub o,Nat.cast_one] at this;exact this.trans (Nat.floor_le A)
        constructor<;>(field_simp[e.ne'];linarith)
    choose q Z using Z;exact⟨q,x,Z,rfl⟩
  have w:∀q,volume (F '' l q)≤ENNReal.ofReal ((2*L/M)^(m+1)):=fun q=>by
    rcases(l q).eq_empty_or_nonempty with he|⟨i,y⟩
    · simp[he]
    · refine(MeasureTheory.measure_mono (s:=F '' l q)
        (t:=closedBall (F i) (L/M)) ?_).trans (le_of_eq ?_)
      · rintro _ ⟨x,hx,rfl⟩
        have hd:dist x i≤1/M:=(dist_pi_le_iff (by positivity)).mpr fun j=>by
          change |(x j:Rl)-(i j:Rl)|≤_;obtain⟨a1,a2⟩:=abs_le.mp (hx j);obtain⟨b1,b2⟩:=abs_le.mp (y j);have heq:1/(2*(M:Rl))+1/(2*M)=1/M:=(by field_simp[e.ne'];ring);exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw[f2]
        calc dist (F x) (F i)≤(K:Rl)*dist x i:=hF.dist_le_mul x i
          _≤L*(1/M):=mul_le_mul (le_max_left _ _) hd ix hL.le
          _=L/M:=by ring
      · rw[u _ _ (by positivity)];congr 2;ring
  have B:volume (Set.range F) <volume (closedBall (0:Fin (m+1)->Rl) δ):=by
    calc volume (Set.range F)
        ≤ ∑q:Fin (k+1)->Fin M,volume (F '' l q) :=(MeasureTheory.measure_mono G).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
      _≤∑_:Fin (k+1)->Fin M,ENNReal.ofReal ((2*L/M)^(m+1)) :=ft fun q _=>w q
      _=ENNReal.ofReal ((M:Rl)^(k+1)*(2*L/M)^(m+1)):=by rw[Finset.sum_const,card_univ,Fintype.card_pi_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow e.le,←ENNReal.ofReal_mul (pow_nonneg e.le _)]
      _< volume (closedBall (0:Fin (m+1)->Rl) δ):=by
          rw[u _ _ hδ.le];refine(ENNReal.ofReal_lt_ofReal_iff (pow_pos (by linarith:0<2*δ) _)).mpr ?_
          have D:(M:Rl)^(k+1)*(2*L/M)^(m+1)=(2*L)^(m+1)/(M:Rl)^(m-k):=by
            rw[fG,mul_div_assoc',div_eq_div_iff (bG (pow_pos e _)) (bG (pow_pos e _))]
            calc (M:Rl)^(k+1)*(2*L)^(m+1)*(M:Rl)^(m-k)
                = (2*L)^(m+1)*((M:Rl)^(k+1)*(M:Rl)^(m-k)):=by ring
              _=(2*L)^(m+1)*(M:Rl)^(m+1):=by rw[←pow_add,show k+1+(m-k)=m+1 by omega]
          have S:(M:Rl)≤(M:Rl)^(m-k):=by have Y:(1:Rl)≤M:=Nat.one_le_cast.mpr o;simpa only [pow_one] using pow_le_pow_right₀ Y (show 1≤m-k by omega)
          rw[D,div_lt_iff₀ (pow_pos e _)];have hM':(2*L)^(m+1)<(2*δ)^(m+1)*M:=(by have:=(div_lt_iff₀ (pow_pos (by linarith:0<2*δ) _)).mp hM;linarith);have Q:0≤(2*δ)^(m+1):=pow_nonneg (by linarith:0≤2*δ) _;exact hM'.trans_le (aY S Q)
  by_contra v;push Not at v
  exact not_le_of_gt B (MeasureTheory.measure_mono fun p hp=>by
    rw[f2,dist_zero_right] at hp;exact v p hp)
lemma fC {a:Rl} (h:a^2≤1):|a|≤1:=by rw[←sq_abs] at h;nlinarith[ch a]
def gI {m:ℕ} (v:Fin (m+1)->Rl) (c:0<∑i,v i^2):aK m :=
 ⟨fun i=>v i/√(∑j,v j^2),by
  simp_rw[fG,←sum_div,sq_sqrt c.le];exact dl c.ne'⟩
lemma kB {k m:ℕ} (av:k< m) (g:C(bN (k+1),aK m)) :
  ∃G:C(dc (k+1),aK m),∀x:bN (k+1),G x.1=g x:=by
 let o:dc (k+1)->Fin (m+1)->Rl:=fun x =>
  if H:0< bB x then bB x•(g (eo x H)).1 else 0
 have P:ak o:=by
  refine continuous_iff_continuousAt.mpr fun x=>?_
  by_cases H:0< bB x
  · let U:Set (dc (k+1)) := {z|0< bB z}
    have bc:ak (fun z:U=>bB z.1•(g (eo z.1 z.2)).1) :=((dN k).comp ac).smul
       (aa (g.continuous.comp (ae (an fun j =>ae (jm
           ((((dN k).comp ac).inv₀ fun z=>(z.2:0< bB z.1).ne').mul
             ((aa ((af j).comp ac)).sub
              ag))) _) _)))
    have B:IsOpen U:=bV ag (dN k);rw[Metric.continuousAt_iff];intro ε hε;obtain⟨δ1,hδ1,Z⟩:=Metric.continuousAt_iff.mp (bc.continuousAt (x:=⟨x,H⟩)) ε hε;obtain⟨δ2,hδ2,h2⟩:=Metric.isOpen_iff.mp B x H;refine⟨min δ1 δ2,lt_min hδ1 hδ2,fun z hz=>?_⟩;have W:z∈U:=h2 (lt_of_lt_of_le hz (min_le_right _ _))
    have:=Z (x:=⟨z,W⟩) (lt_of_lt_of_le hz (min_le_left _ _))
    have hzu':0< bB z:=W;dsimp only [o];rwa[bC hzu',bC H]
  · have a3:bB x=0:=bD (not_lt.mp H) (di x).1;rw[Metric.continuousAt_iff];intro ε hε;obtain⟨δ,hδ,O⟩:=Metric.continuousAt_iff.mp (dN k).continuousAt ε hε;refine⟨δ,hδ,fun z hz=>?_⟩;have a0:bB z<ε:=(by have:=O hz;rw[a3,fT,sub_zero,co (di z).1] at this;exact this);simp only [o,bM H,dist_zero_right];split_ifs with hzp
    · refine(pi_norm_lt_iff hε).mpr fun i=>?_
      have hi:|(g (eo z hzp)).1 i|≤1:=fC
       ((single_le_sum (f:=fun l=>(g (eo z hzp)).1 l^2)
          (fun _ _=>aq _) (a5 i)).trans (g _).2.le)
      rw[Pi.smul_apply,smul_eq_mul,cF,dV,co hzp.le];exact(mul_le_of_le_one_right hzp.le hi).trans_lt a0
    · simpa using hε
 let ε:Rl:=1/(4*((m:Rl)+1));have hε:0<ε:=(by positivity);obtain⟨K,F,hF,a2⟩:=g8 ⟨o,P⟩ hε;obtain⟨p,hp,D⟩:=i4 av F hF hε
 have u:∀x,0<∑i,(F x i-p i)^2:=fun x=>by
  by_contra h;apply D x;funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (bD
    ((single_le_sum (f:=fun l=>(F x l-p l)^2) (fun _ _=>aq _)
      (a5 i)).trans (not_lt.mp h)) (aq _)))
 have Q:ak F:=hF.continuous
 let c:C(dc (k+1),aK m):=⟨fun x=>gI (fun i=>F x i-p i) (u x),ae (an fun i =>(((af i).comp Q).sub ag).div
      (bh (continuous_finsetSum _ fun j _ =>(((af j).comp Q).sub ag).pow 2))
      (fun x=>(bo (u x)).ne')) _⟩
 have L:∀y:bN (k+1),0<∑i,(g y).1 i*(c y.1).1 i:=fun y=>by
  have ba:o y.1=(g y).1:=by have hr:bB y.1=1:=(di y.1).2.2.mp y.2;have e:0< bB y.1:=(by linarith);rw[show o y.1=bB y.1•(g (eo y.1 e)).1 from bC e,je y,hr,one_smul]
  have a1:0<∑i,(g y).1 i*(F y.1 i-p i):=by
    have Y:(∑i,(g y).1 i*(F y.1 i-p i)) =1+∑i,(g y).1 i*((F y.1 i-o y.1 i)-p i):=by
      have Z:(1:Rl)=∑i,(g y).1 i^2:=(g y).2.symm
      conv_rhs=>rw[show(1:Rl)+_=(∑i,(g y).1 i^2)+_ from am (·+_) Z]
      rw[←sum_add_distrib];exact au rfl fun i _=>by rw[ap ba i];ring
    have bj:∀i∈(univ:Finset (Fin (m+1))),-(2*ε)≤(g y).1 i*((F y.1 i-o y.1 i)-p i):=fun i _=>by
      have bi:|(g y).1 i|≤1:=fC
       ((single_le_sum (f:=fun l=>(g y).1 l^2) (fun _ _=>aq _)
          (a5 i)).trans (g y).2.le)
      have Z:|F y.1 i-o y.1 i|≤ε:=(by simpa[cF] using(norm_le_pi_norm (F y.1-o y.1) i).trans (a2 y.1).le);have h2:|p i|≤ε:=by simpa[cF] using(norm_le_pi_norm p i).trans hp
      have h3:|(g y).1 i*((F y.1 i-o y.1 i)-p i)|≤2*ε:=by
       rw[dV]
       calc |(g y).1 i| *|(F y.1 i-o y.1 i)-p i|
           ≤ 1*(|F y.1 i-o y.1 i| +|p i|) :=mul_le_mul bi (abs_sub _ _) (ch _) eO
          _≤2*ε:=by linarith
      exact neg_le_of_abs_le h3
    have bu:-(((m:Rl)+1)*(2*ε))≤∑i,(g y).1 i*((F y.1 i-o y.1 i)-p i):=(by simpa[Finset.sum_const,mul_neg] using ft bj);have b0:((m:Rl)+1)*(2*ε)=1/2:=(by dsimp [ε];field_simp;norm_num);linarith
  have:(∑i,(g y).1 i*(c y.1).1 i) =(∑i,(g y).1 i*(F y.1 i-p i))/√(∑j,(F y.1 j-p j)^2):=by dsimp only [c,gI,coe_mk];simp_rw[←mul_div_assoc];rw[←sum_div]
  rw[this];exact div_pos a1 (bo (u y.1))
 let A (q:bN (k+1)×UI) (i:Fin (m+1)):Rl :=(1-(q.2:Rl))*(g q.1).1 i+(q.2:Rl)*(c q.1.1).1 i
 have S:∀q,0<∑i,A q i^2:=fun q=>by
  have heq:(∑i,A q i^2)=(1-(q.2:Rl))^2+(q.2:Rl)^2 +2*(1-(q.2:Rl))*(q.2:Rl)*∑i,(g q.1).1 i*(c q.1.1).1 i:=by
    calc (∑i,A q i^2)
       = (1-(q.2:Rl))^2*(∑i,(g q.1).1 i^2) +(q.2:Rl)^2*(∑i,(c q.1.1).1 i^2) +2*(1-(q.2:Rl))*(q.2:Rl)*∑i,(g q.1).1 i*(c q.1.1).1 i:=by simp only [A,mul_sum,←sum_add_distrib];exact au rfl fun i _=>by ring
      _=_:=by rw[(g q.1).2,(c q.1.1).2,mul_one,mul_one]
  have b2:0≤2*(1-(q.2:Rl))*(q.2:Rl)*∑i,(g q.1).1 i*(c q.1.1).1 i :=cm (cm (cm (by norm_num) (dZ q.2.2.2)) q.2.2.1) (L q.1).le;have b1:0<(1-(q.2:Rl))^2+(q.2:Rl)^2:=(by nlinarith[aq (2*(q.2:Rl)-1)]);linarith
 have w:∀i,ak (fun q=>A q i):=fun i =>((aO (aa aH)).mul
    ((af i).comp (aa (g.continuous.comp az)))).add
  ((aa aH).mul
    ((af i).comp (aa
      (c.continuous.comp (aa az)))))
 let v:C(bN (k+1)×UI,aK m):=⟨fun q=>gI (A q) (S q),ae (an fun i=>(w i).div
    (bh (continuous_finsetSum _ fun j _=>(w j).pow 2))
    (fun q=>(bo (S q)).ne')) _⟩
 obtain⟨G,hG⟩:=jI c v fun y=>by
  apply ah;funext i;simp[v,gI,A,(c y.1).2]
 exact⟨G,fun y=>(hG y).trans (by apply ah;funext i;simp[v,gI,A,(g y).2])⟩
lemma jz {d N:ℕ} {X:Type} [PseudoMetricSpace X] [dn X]
  (H:C(X×UI,aJ d (N+1))) (A:C(X,aK N))
  (a2:∀ (x:X) (a:Fin d),∑i,(A x).1 i*(H (x,0)).1 i a=0) :
  ∃W:C(X×UI,aK N),(∀x,W (x,0)=A x) ∧∀ (x:X) (t:UI) (a:Fin d),∑i,(W (x,t)).1 i*(H (x,t)).1 i a=0:=by
 let Xm:=ULift.{0} Unit;let ε:Rl:=1/(4*((d:Rl)+1)*((N:Rl)+1));have hε:0<ε:=by positivity
 have a0:∃M:ℕ,0< M∧∀ (x:X) (s t:UI),|(t:Rl)-(s:Rl)|≤1/(M:Rl) -> ∀ (i:Fin (N+1)) (a:Fin d),|(H (x,t)).1 i a-(H (x,s)).1 i a| < ε:=by
  by_contra bu;push Not at bu
  have bj:∀n:ℕ,∃ (x:X) (s t:UI),|(t:Rl)-(s:Rl)|≤1/((n:Rl)+1) ∧∃i a,ε≤|(H (x,t)).1 i a-(H (x,s)).1 i a|:=fun n=>by
   simpa[Nat.cast_add,Nat.cast_one] using bu (n+1) (Nat.succ_pos n)
  choose xs ss ts hdist hbig using bj
  obtain⟨⟨O,y⟩,_,φ,hφ,av⟩:=isCompact_univ.tendsto_subseq (x:=fun n=>(xs n,ss n))
   (fun _=>Set.mem_univ _)
  have G:Tendsto (xs∘φ) atTop (nhds O) :=(continuous_fst.tendsto _).comp av;have K:Tendsto (ss∘φ) atTop (nhds y) :=(continuous_snd.tendsto _).comp av
  have Z:Tendsto (ts∘φ) atTop (nhds y):=by
   rw[tendsto_subtype_rng]
   have h0:Tendsto (fun n=>((ts (φ n):Rl)-(ss (φ n):Rl))) atTop (nhds 0) :=squeeze_zero_norm (fun n=>by simpa[cF] using hdist (φ n))
       ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=Rl)).comp hφ.tendsto_atTop)
   simpa using h0.add ((continuous_subtype_val.tendsto y).comp K)
  have cR:ak (fun q:X×UI=>(H q).1):=aa H.continuous
  have dp:∀ (i:Fin (N+1)) (a:Fin d),∀ᶠ n in atTop,
     |(H (xs (φ n),ts (φ n))).1 i a-(H (xs (φ n),ss (φ n))).1 i a| < ε:=fun i a=>by
   have hc:ak (fun q:X×UI=>(H q).1 i a) :=(af a).comp ((af i).comp cR)
   have hd:Tendsto (fun n=>(H (xs (φ n),ts (φ n))).1 i a-(H (xs (φ n),ss (φ n))).1 i a)
       atTop (nhds 0):=by
     simpa using((hc.tendsto (O,y)).comp (G.prodMk_nhds Z)).sub
       ((hc.tendsto (O,y)).comp (G.prodMk_nhds K))
   exact(Metric.tendsto_nhds.mp hd ε hε).mono fun n hn=>by simpa[fT] using hn
  obtain⟨n,hn⟩:=(Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun a=>dp i a).exists;obtain⟨i,a,dR⟩:=hbig (φ n);linarith[hn i a]
 obtain⟨M,cW,hM⟩:=a0;have P:(0:Rl)< M:=Nat.cast_pos.mpr cW
 let c (r:ℕ) (S:r≤M) (t:UI):UI :=
  ⟨min (t:Rl) ((r:Rl)/M),le_min t.2.1 (by positivity),(min_le_left _ _).trans t.2.2⟩
 have bi:∀r:ℕ,(S:r≤M)-> ∃W:C(X×UI,aK N),(∀x,W (x,0)=A x) ∧∀ (x:X) (t:UI) (a:Fin d),∑i,(W (x,t)).1 i*(H (x,c r S t)).1 i a=0:=by
  intro r;induction r with
  | zero =>
   intro S;refine⟨A.comp ⟨Prod.fst,az⟩,fun _=>rfl,fun x t a=>?_⟩
   have:c 0 S t=0:=ah (bD (by dsimp [c];rw[Nat.cast_zero,zero_div];exact min_le_right _ _) (c 0 S t).2.1)
   rw[this];exact a2 x a
  | succ r ih =>
   intro e;have S:r≤M:=Nat.le_of_succ_le e;obtain⟨W,a3,Q⟩:=ih S;let o:UI:=⟨(r:Rl)/M,by positivity,(i8 P).mpr (by exact_mod_cast S)⟩;let u (x:X):aK N:=W (x,o);let proj (p:X×UI) (i:Fin (N+1)):Rl :=(u p.1).1 i-∑a:Fin d,(∑l,(u p.1).1 l*(H (p.1,c (r+1) e p.2)).1 l a) *(H (p.1,c (r+1) e p.2)).1 i a
   have w:∀ (x:X) (t:UI),(r:Rl)/M≤(t:Rl)-> ∀b:Fin d,∑i,proj (x,t) i*(H (x,c (r+1) e t)).1 i b=0:=fun x t _ b=>by
     set B:=(H (x,c (r+1) e t)).1
     have bc:∀a:Fin d,(∑i,B i a*B i b)=if a=b then 1 else 0:=fun a=>by
       simpa[mul_apply,one_apply] using ap (ap (H (x,c (r+1) e t)).2 a) b
     simp_rw[proj,sub_mul];rw[sum_sub_distrib]
     have c0:(∑i,(∑a,(∑l,(u x).1 l*B l a)*B i a)*B i b)=∑l,(u x).1 l*B l b:=by
       simp_rw[sum_mul];rw[cg]
       have:∀a:Fin d,(∑i,(∑l,(u x).1 l*B l a)*B i a*B i b) =(∑l,(u x).1 l*B l a)*if a=b then 1 else 0:=fun a=>by
        rw[←bc a,mul_sum];exact au rfl fun _ _=>by ring
       refine(au rfl fun a _=>(au rfl fun i _=>by rw[←sum_mul,←sum_mul]).trans (this a)).trans ?_;rw[Finset.sum_eq_single b (fun a _ cU=>by rw[aR cU,mul_zero]) (fun h=>absurd (a5 b) h),bn rfl,mul_one]
     rw[c0,sub_self]
   have L:∀ (x:X) (t:UI),(r:Rl)/M≤(t:Rl)->0<∑i,proj (x,t) i^2:=by
     intro x t b0;set v:=c (r+1) e t
     have c2:|(v:Rl)-(o:Rl)|≤1/(M:Rl):=by
       have h1:(r:Rl)/M≤(v:Rl):=le_min b0 (by
        rw[div_le_div_iff_of_pos_right P];simp)
       have h2:(v:Rl)≤((r:Rl)+1)/M:=(by simp[v,c,Nat.cast_succ]);rw[co (by dsimp [o];linarith)];dsimp [o]
       calc (v:Rl)-r/M≤(r+1)/M-r/M:=by linarith
        _=1/M:=by ring
     have cV:∀a:Fin d,(∑l,(u x).1 l*(H (x,v)).1 l a)^2≤(1/4:Rl)^2/((d:Rl)+1)^2:=by
       intro a;have h0:∑l,(u x).1 l*(H (x,o)).1 l a=0:=by have cw:c r S o=o:=ah (min_eq_left le_rfl);simpa[u,cw] using Q x o a
       have dz:|∑l,(u x).1 l*(H (x,v)).1 l a|≤1/(4*((d:Rl)+1)):=by
        rw[show(∑l,(u x).1 l*(H (x,v)).1 l a) =∑l,(u x).1 l*((H (x,v)).1 l a-(H (x,o)).1 l a) by
          simp_rw[mul_sub,sum_sub_distrib,h0,sub_zero]]
        refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑l:Fin (N+1),|(u x).1 l*((H (x,v)).1 l a-(H (x,o)).1 l a)|
             ≤ ∑_:Fin (N+1),ε:=ft fun l _=>by
               rw[dV]
               have c1:|(u x).1 l|≤1:=fC
                ((single_le_sum (f:=fun j=>(u x).1 j^2) (fun _ _=>aq _)
                 (a5 l)).trans (u x).2.le)
               simpa only [one_mul] using mul_le_mul c1 (hM x o v c2 l a).le (ch _) eO
          _=1/(4*((d:Rl)+1)):=by rw[Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];dsimp [ε];field_simp
       have:(1/(4*((d:Rl)+1)):Rl)^2=(1/4:Rl)^2/((d:Rl)+1)^2:=by field_simp
       rw[←this,←sq_abs];exact pow_le_pow_left₀ (ch _) dz 2
     have cs:(∑i,proj (x,t) i^2) =1-∑a:Fin d,(∑l,(u x).1 l*(H (x,v)).1 l a)^2:=by
       have h1:(∑i,proj (x,t) i^2)=∑i,proj (x,t) i*(u x).1 i:=by
        have:∀i,proj (x,t) i^2=proj (x,t) i*(u x).1 i -∑a:Fin d,(∑l,(u x).1 l*(H (x,v)).1 l a) *(proj (x,t) i*(H (x,v)).1 i a):=fun i=>by
          rw[sq];nth_rw 2 [show proj (x,t) i=(u x).1 i -
             ∑a,(∑l,(u x).1 l*(H (x,v)).1 l a)*(H (x,v)).1 i a from rfl]
          rw[mul_sub,mul_sum];congr 1;exact au rfl fun a _=>by ring
        simp_rw[this,sum_sub_distrib];rw[cg];have dw:(∑a:Fin d,∑i,(∑l,(u x).1 l*(H (x,v)).1 l a) *(proj (x,t) i*(H (x,v)).1 i a))=0 :=cA fun a _=>(by rw[←mul_sum,w x t b0 a,mul_zero]);rw[dw,sub_zero]
       have dy:(∑i,(u x).1 i*(u x).1 i)=1 :=(au rfl fun _ _=>(sq _).symm).trans (u x).2;rw[h1];simp_rw[proj,sub_mul];rw[sum_sub_distrib,dy];congr 1;simp_rw[sum_mul];rw[cg];refine au rfl fun a _=>?_;rw[sq,sum_mul];exact au rfl fun i _=>by rw[mul_sum];exact au rfl fun l _=>by ring
     have dL:(∑a:Fin d,(∑l,(u x).1 l*(H (x,v)).1 l a)^2)≤1/4:=by
       calc _≤∑_:Fin d,(1/4:Rl)^2/((d:Rl)+1)^2:=ft fun a _=>cV a
        _=(d:Rl)*(1/4)^2/((d:Rl)+1)^2:=by simp[Finset.sum_const];ring
        _≤1/4:=by rw[div_le_iff₀ (by positivity)];nlinarith[Nat.cast_nonneg (α:=Rl) d,aq (d:Rl)]
     linarith
   let S1:Set (X×UI) := {p|(p.2:Rl)≤(r:Rl)/M};let S2:Set (X×UI) := {p|(r:Rl)/M≤(p.2:Rl)};let g2:S2->aK N:=fun p=>gI (proj p.1) (L p.1.1 p.1.2 p.2)
   have a1:ak (fun p:X×UI=>H (p.1,c (r+1) e p.2)) :=H.continuous.comp (continuous_fst.prodMk (ae
       ((aa aH).min ag) _))
   have b1:∀i,ak (fun p:S2=>proj p.1 i):=fun i=>by
     have b3:∀l,ak (fun p:S2=>(u p.1.1).1 l):=fun l =>(af l).comp (aa
        (W.continuous.comp ((cJ ac).prodMk ag)))
     have b2:∀ (l:Fin (N+1)) (a:Fin d),ak (fun p:S2=>(H (p.1.1,c (r+1) e p.1.2)).1 l a) :=fun l a=>(af a).comp ((af l).comp
        (a1.comp ac).subtype_val)
     exact(b3 i).sub (continuous_finsetSum _ fun a _ =>(continuous_finsetSum _ fun l _=>(b3 l).mul (b2 l a)).mul (b2 i a))
   have du:ak g2:=ae (an fun i =>(b1 i).div (bh (continuous_finsetSum _ fun j _=>(b1 j).pow 2))
       (fun p=>(bo (L p.1.1 p.1.2 p.2)).ne')) _
   classical
   let W':X×UI->aK N:=fun p =>
     if h:(p.2:Rl)≤(r:Rl)/M then W p else g2 ⟨p,le_of_not_ge h⟩
   have D:∀ (p:X×UI) (Y:(p.2:Rl)=(r:Rl)/M),W p=g2 ⟨p,Y.symm.le⟩:=by
     intro⟨x,t⟩ ht;have cL:t=o:=ah ht
     have da:c (r+1) e o=o:=ah (min_eq_left (by
       dsimp [o];rw[div_le_div_iff_of_pos_right P];simp))
     have ba:c r S o=o:=ah (min_eq_left le_rfl)
     have db:proj (x,o)=(u x).1:=funext fun i=>by
       simp only [proj,da]
       have hz:∀a:Fin d,∑l,(u x).1 l*(H (x,o)).1 l a=0:=fun a=>by
        simpa[u,ba] using Q x o a
       simp[hz]
     subst cL;apply ah;funext i;simp[g2,gI,db,(u x).2,u]
   have dv:ak W':=by
     apply continuous_iff_isClosed.mpr;intro F hF
     have h1:IsClosed (S1∩W' ⁻¹' F):=by
       have:S1∩W' ⁻¹' F=S1∩W ⁻¹' F:=by ext p;simp only [Set.mem_inter_iff,Set.mem_preimage];change ((p.2:Rl)≤_∧_)↔((p.2:Rl)≤_∧_);exact and_congr_right fun Y=>by simp[W',bC Y]
       rw[this];exact(gi (aa aH) ag).inter
        (hF.preimage W.continuous)
     have h2:IsClosed (S2∩W' ⁻¹' F):=by
       have:S2∩W' ⁻¹' F=bZ '' (g2 ⁻¹' F):=by
        ext p;constructor
        · rintro ⟨Y,hWp⟩;refine⟨⟨p,Y⟩,?_,rfl⟩
          by_cases h:(p.2:Rl)≤(r:Rl)/M
          · change g2 ⟨p,Y⟩∈F;rw[←D p (bD h Y)];have h':W' p∈F:=hWp;dsimp only [W'] at h';rwa[bC h] at h'
          · have h':W' p∈F:=hWp;dsimp only [W'] at h';rwa[bM h] at h'
        · rintro ⟨⟨p,Y⟩,hgp,rfl⟩;refine⟨Y,?_⟩
          by_cases h:(p.2:Rl)≤(r:Rl)/M
          · simpa[W',bC h,D p (bD h Y)] using hgp
          · simpa[W',bM h] using hgp
       rw[this];exact(gi ag (aa aH)).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage du)
     convert h1.union h2 using 1;ext p;exact⟨fun h=>(le_total (p.2:Rl) ((r:Rl)/M)).imp (fun a=>⟨a,h⟩) (fun a=>⟨a,h⟩),fun h=>h.elim And.right And.right⟩
   refine⟨⟨W',dv⟩,fun x=>?_,fun x t a=>?_⟩
   · have h0:((0:UI):Rl)≤(r:Rl)/M:=(by change (0:Rl)≤_;positivity);change W' (x,0)=A x;dsimp only [W'];rw[bC h0,a3 x]
   · dsimp only [coe_mk,W'];split_ifs with h
     · have h1:(t:Rl)≤((r+1:ℕ):Rl)/M:=h.trans (by rw[div_le_div_iff_of_pos_right P,Nat.cast_succ];linarith)
       have hc:c (r+1) e t=c r S t:=ah
        (show min (t:Rl) _=min (t:Rl) _ by rw[min_eq_left h1,min_eq_left h])
       rw[hc];exact Q x t a
     · dsimp only [g2,gI];simp_rw[div_mul_eq_mul_div];rw[←sum_div,
        w x t (le_of_not_ge h) a,zero_div]
 obtain⟨W,a3,Q⟩:=bi M le_rfl;refine⟨W,a3,fun x t a=>?_⟩
 have:c M le_rfl t=t:=ah (show min (t:Rl) ((M:Rl)/M)=t by rw[dl P.ne'];exact min_eq_left t.2.2)
 simpa[this] using Q x t a
lemma f4 {d N:ℕ} (A:aJ d (N+1)) (w:aK N)
   (o:∀a:Fin d,∑i,w.1 i*A.1 i a=0) :
   bE (d+1) (N+1) (fun i a=>if c:a.1< d then A.1 i ⟨a.1,c⟩ else w.1 i):=by
 ext a b
 change (∑i:Fin (N+1),(if c:a.1< d then A.1 i ⟨a.1,c⟩ else w.1 i) *
   (if j:b.1< d then A.1 i ⟨b.1,j⟩ else w.1 i))=if a=b then 1 else 0
 by_cases c:a.1< d<;>by_cases j:b.1< d
 · simp only [c,j,↓reduceDIte];have q:(∑i,A.1 i ⟨a.1,c⟩*A.1 i ⟨b.1,j⟩) =if(⟨a.1,c⟩:Fin d)=⟨b.1,j⟩ then 1 else 0:=(by simpa[mul_apply,one_apply] using ap (ap A.2 ⟨a.1,c⟩) ⟨b.1,j⟩);rw[q];by_cases h:a=b
   · subst h;simp
   · rw[aR h,aR fun e=>h (bm (am (fun x:Fin d=>x.1) e))]
 · have l:a≠b:=fun e=>j (e ▸ c);simp only [c,j,↓reduceDIte,aR l];simp_rw[mul_comm (A.1 _ _)];exact o ⟨a.1,c⟩
 · have l:a≠b:=fun e=>c (e.symm ▸ j);simp only [c,j,↓reduceDIte,aR l];exact o ⟨b.1,j⟩
 · have heq:a=b:=bm (by omega);simp only [c,j,↓reduceDIte,bn heq,←sq];exact w.2
lemma jS {d N:ℕ} (G:d< N) (A:aJ d N) :
   ∃w:Fin N->Rl,(∑i,w i^2=1)∧∀a:Fin d,∑i,w i*A.1 i a=0:=by
 let f:(Fin N->Rl) →ₗ[Rl] (Fin d->Rl) :=
   { toFun := fun v a => ∑ i, v i * A.1 i a
     map_add':=fun u v=>funext fun a=>by
       change (∑i,(u i+v i)*A.1 i a)=(∑i,u i*A.1 i a)+∑i,v i*A.1 i a;rw[←sum_add_distrib];exact au rfl fun i _=>add_mul (u i) (v i) (A.1 i a)
     map_smul':=fun c v=>funext fun a=>by
       change (∑i,(c*v i)*A.1 i a)=c*∑i,v i*A.1 i a;rw[mul_sum];exact au rfl fun i _=>mul_assoc c (v i) (A.1 i a)}
 have q:∃v:Fin N->Rl,v≠0∧f v=0:=by
   by_contra e;push Not at e
   have o:b8 f:=fun u v h=>sub_eq_zero.mp (by
    by_contra D;exact absurd (by rw[map_sub,h,sub_self]:f (u-v)=0) (e _ D))
   have:=LinearMap.finrank_le_finrank_of_injective o
   simp at this;omega
 obtain⟨v,F,B⟩:=q
 have y:0<∑i,v i^2:=by
   by_contra h;apply F;funext i
   exact sq_eq_zero_iff.mp (bD ((single_le_sum (f:=fun l=>v l^2)
    (fun _ _=>aq _) (a5 i)).trans (not_lt.mp h)) (aq _))
 refine⟨fun i=>v i/√(∑j,v j^2),?_,fun a=>?_⟩
 · simp_rw[fG,←sum_div,sq_sqrt y.le];exact dl y.ne'
 · simp_rw[div_mul_eq_mul_div,←sum_div,show(∑i,v i*A.1 i a)=0 from ap B a,zero_div]
lemma eH {N:ℕ}:∀ {d:ℕ} (l:d≤N) (A:aJ d N),
   ∃Q:aJ N N,∀ (i:Fin N) (a:Fin d),Q.1 i ⟨a.1,by omega⟩=A.1 i a:=by
 intro d l A
 by_cases c:d< N
 · obtain⟨w,h,e⟩:=jS c A
   let A':aJ (d+1) N:=⟨fun i a=>if ha:a.1< d then A.1 i ⟨a.1,ha⟩ else w i,by
    obtain⟨M,rfl⟩:∃M,N=M+1:=⟨N-1,by omega⟩;exact f4 A ⟨w,h⟩ e⟩
   obtain⟨Q,o⟩:=eH (Nat.succ_le_of_lt c) A';exact⟨Q,fun i a=>(o i a.castSucc).trans (bC a.2)⟩
 · have j:d=N:=(by omega);subst j;exact⟨A,fun _ _=>rfl⟩
termination_by d=>N-d
lemma iE {k N:ℕ}:∀ (d:ℕ),k+d< N ->
  ∀g:C(bN (k+1),aJ d N),∃G:C(dc (k+1),aJ d N),∀x:bN (k+1),G x.1=g x
 | 0,_,g=>⟨⟨fun _=>⟨0,by ext a;exact Fin.elim0 a⟩,ag⟩,
    fun x=>ah (ib fun _ a=>Fin.elim0 a)⟩
 | d+1,hkd,g=>by
  obtain⟨M,rfl⟩:∃M,N=M+1:=⟨N-1,by omega⟩;have b2:ak (fun x=>(g x).1):=aa g.continuous
  have D:∀x:bN (k+1),bE d (M+1) (fun i (a:Fin d)=>(g x).1 i a.castSucc):=fun x=>by
    ext a b;change (∑j,(g x).1 j a.castSucc*(g x).1 j b.castSucc)=if a=b then 1 else 0;simpa[mul_apply,one_apply] using ap (ap (g x).2 a.castSucc) b.castSucc
  let P:C(bN (k+1),aJ d (M+1)) :=
    ⟨fun x=>⟨fun i (a:Fin d)=>(g x).1 i a.castSucc,D x⟩,ae (an fun i=>an fun(a:Fin d) =>show ak (fun x:bN (k+1)=>(g x).1 i a.castSucc) from (af a.castSucc).comp ((af i).comp b2)) D⟩
  obtain⟨y,S⟩:=iE d (by omega) P;let bc:dc (k+1):=fun _=>⟨1/2,by norm_num,by norm_num⟩;let q:aJ d (M+1):=y bc
  let H:C(bN (k+1)×UI,aJ d (M+1)) :=
    ⟨fun p=>y (ep p.1.1 (1-(p.2:Rl)) (dZ p.2.2.2)
        ((mul_le_of_le_one_right (dZ p.2.2.2) (di p.1.1).2.1).trans
          (by linarith[p.2.2.1]))),
     y.continuous.comp (an fun j=>ae
       (jm ((aO (aa aH)).mul
         ((aa ((af j).comp
           (aa az))).sub ag))) _)⟩
  have hgc':ak (fun x=>(g x).1):=aa g.continuous
  have F:∀x:bN (k+1),∑i,(g x).1 i (ay d)^2=1:=fun x=>by
    simpa[mul_apply,one_apply,sq] using ap (ap (g x).2 (ay d)) (ay d)
  let a0:C(bN (k+1),aK M) :=
    ⟨fun x=>⟨fun i=>(g x).1 i (ay d),F x⟩,ae (an fun i =>show ak (fun x:bN (k+1)=>(g x).1 i (ay d)) from (af (ay d)).comp ((af i).comp hgc')) F⟩
  have bj:dn (bN (k+1)):=isCompact_iff_compactSpace.mp <| by
    have:{x:dc (k+1)|io x}={x|bB x=1} :=
      Set.ext fun x=>(di x).2.2
    exact isCompact_univ.of_isClosed_subset (by change IsClosed {x|io x};rw[this];exact gl (dN k) ag) (Set.subset_univ _)
  have bi:∀x:bN (k+1),H (x,0)=P x:=fun x=>by
    rw[←S x];exact am y (funext fun j=>ah (by simp[ep]))
  have Z:∀x:bN (k+1),H (x,1)=q:=fun x =>am y (funext fun j=>ah (by simp[ep,bc]))
  obtain⟨W,b3,L⟩:=jz H a0 fun x a=>by
    rw[bi x];change (∑j,(g x).1 j (ay d)*(g x).1 j a.castSucc)=0;have h1:(ay d:Fin (d+1))≠a.castSucc:=(Fin.castSucc_lt_last a).ne';simpa[mul_apply,one_apply,h1] using ap (ap (g x).2 (ay d)) a.castSucc
  obtain⟨Q,hQ⟩:=eH (show d≤M+1 by omega) q;have ba:Q.1*Q.1ᵀ=1:=mul_eq_one_comm.mpr Q.2;let m:ℕ:=M-d;have hm:k< m:=(by omega);let c (r:Fin (m+1)):Fin (M+1):=⟨d+r.1,by omega⟩
  have A:∀x:bN (k+1),∑r:Fin (m+1),(∑i,Q.1 i (c r)*(W (x,1)).1 i)^2=1:=fun x=>by
    have Y:∑j:Fin (M+1),(∑i,Q.1 i j*(W (x,1)).1 i)^2=1:=by
      calc _=∑i,∑l,(∑j,Q.1 i j*Q.1 l j)*((W (x,1)).1 i*(W (x,1)).1 l):=by
            simp_rw[sq,sum_mul,mul_sum];rw[cg];refine au rfl fun i _=>?_
            rw[cg];refine au rfl fun l _ =>
              au rfl fun j _=>by ring
        _=∑i,(W (x,1)).1 i^2:=au rfl fun i _=>by
            have a3:∀l,(∑j,Q.1 i j*Q.1 l j)=if i=l then 1 else 0:=fun l=>by
              simpa[mul_apply,one_apply] using ap (ap ba i) l
            simp[a3,sq]
        _=1:=(W (x,1)).2
    refine Eq.trans ?_ Y
    have K:=(Finset.sum_filter_add_sum_filter_not univ (fun j:Fin (M+1)=>j.1< d)
      (fun j=>(∑i,Q.1 i j*(W (x,1)).1 i)^2)).symm
    rw[K]
    have hz:∑j∈univ.filter (fun j:Fin (M+1)=>j.1< d),(∑i,Q.1 i j*(W (x,1)).1 i)^2=0:=cA fun j O=>by
      have B:j.1< d:=(mem_filter.mp O).2
      have:(∑i,Q.1 i j*(W (x,1)).1 i)=0:=by
        have ho:=L x 1 ⟨j.1,B⟩;rw[Z x] at ho
        refine Eq.trans ?_ ho;exact au rfl fun i _=>by
          rw[show Q.1 i j=q.1 i ⟨j.1,B⟩ from hQ i ⟨j.1,B⟩,mul_comm]
      rw[this,zero_pow (by norm_num)]
    rw[hz,zero_add]
    exact Finset.sum_bij (fun r _=>c r)
      (fun r _=>mem_filter.mpr ⟨a5 _,by dsimp [c];omega⟩)
      (fun o _ h _ e=>bm (by have:=am Fin.val e;dsimp [c] at this;omega))
      (fun j O=>⟨⟨j.1-d,by have:=(mem_filter.mp O).2;omega⟩,a5 _,
        bm (by have:=(mem_filter.mp O).2;dsimp [c];omega)⟩)
      (fun _ _=>rfl)
  let sub:C(bN (k+1),aK m) :=
    ⟨fun x=>⟨fun r=>∑i,Q.1 i (c r)*(W (x,1)).1 i,A x⟩,ae (an fun r=>continuous_finsetSum _ fun i _ =>ar ((af i).comp (aa
         (W.continuous.comp (aG ag))))) _⟩
  obtain⟨Sub,a1⟩:=kB hm sub
  let u (z:aK m):aK M:=⟨fun i=>∑r,z.1 r*Q.1 i (c r),by
    have cs:∀o h:Fin (m+1),(∑i,Q.1 i (c o)*Q.1 i (c h))=if o=h then 1 else 0 :=
      fun o h=>by
        have:=ap (ap Q.2 (c o)) (c h)
        have heq:(c o=c h)↔(o=h) :=
          ⟨fun e=>bm (by have:=am Fin.val e;dsimp [c] at this;omega),am c⟩
        simpa[mul_apply,one_apply,heq] using this
    calc ∑i,(∑r,z.1 r*Q.1 i (c r))^2
        = ∑o,∑h,z.1 o*z.1 h*∑i,Q.1 i (c o)*Q.1 i (c h):=by
          simp_rw[sq,sum_mul,mul_sum];rw[cg];refine au rfl fun o _=>?_
          rw[cg];refine au rfl fun h _ =>
            au rfl fun i _=>by ring
      _=1:=by simp[cs,←sq,z.2]⟩
  have w:∀ (z:aK m) (a:Fin d),∑i,(u z).1 i*q.1 i a=0:=fun z a=>by
    simp_rw[u,sum_mul];rw[cg];refine cA fun r _=>?_;have bu:c r≠⟨a.1,by omega⟩:=fun e=>(by have:=am Fin.val e;dsimp [c] at this;omega);have h0:(∑i,Q.1 i (c r)*q.1 i a)=0:=(by simp_rw[←hQ _ a];simpa[mul_apply,one_apply,bu] using ap (ap Q.2 (c r)) ⟨a.1,by omega⟩);simp_rw[mul_assoc,←mul_sum,h0,mul_zero]
  let fin_:C(dc (k+1),aJ (d+1) (M+1)) :=
    ⟨fun x=>⟨_,f4 q (u (Sub x)) (w (Sub x))⟩,ae (an fun i=>an fun a=>by
       by_cases v:a.1< d
       · simp only [bC v];exact ag
       · simp only [bM v];exact continuous_finsetSum univ fun(r:Fin (m+1)) _ =>
           ((af r).comp (aa Sub.continuous)).mul
             (ag:ak fun _:dc (k+1)=>Q.1 i (c r))) _⟩
  have b0:ak (fun p=>(H p).1):=aa H.continuous
  let a2:C(bN (k+1)×UI,aJ (d+1) (M+1)) :=
    ⟨fun p=>⟨_,f4 (H p) (W p) (L p.1 p.2)⟩,ae (an fun i=>an fun a=>by
       by_cases v:a.1< d
       · simp only [bC v];exact show ak (fun p:bN (k+1)×UI=>(H p).1 i ⟨a.1,v⟩) from (af (⟨a.1,v⟩:Fin d)).comp ((af i).comp b0)
       · simp only [bM v];exact show ak (fun p:bN (k+1)×UI=>(W p).1 i) from (af i).comp (aa W.continuous))
       (fun p=>f4 (H p) (W p) (L p.1 p.2))⟩
  obtain⟨G,hG⟩:=jI fin_ a2 fun x=>by
    apply ah;ext i a
    change (if v:a.1< d then q.1 i ⟨a.1,v⟩ else (u (Sub x.1)).1 i) =
      (if v:a.1< d then (H (x,1)).1 i ⟨a.1,v⟩ else (W (x,1)).1 i)
    by_cases v:a.1< d
    · rw[bC v,bC v,Z x]
    · rw[bM v,bM v,a1 x];dsimp only [u,sub,coe_mk]
      have av:(W (x,1)).1 i=∑j:Fin (M+1),(∑l,Q.1 l j*(W (x,1)).1 l)*Q.1 i j:=by
        calc (W (x,1)).1 i=∑l,(Q.1*Q.1ᵀ) i l*(W (x,1)).1 l:=by simp[ba,one_apply]
          _=_:=by
              simp_rw[mul_apply,transpose_apply,sum_mul]
              rw[cg];exact au rfl fun j _ =>
               au rfl fun l _=>by ring
      conv_rhs=>rw[av,←Finset.sum_filter_add_sum_filter_not univ (fun j:Fin (M+1)=>j.1< d)]
      have hz:∑j∈univ.filter (fun j:Fin (M+1)=>j.1< d),(∑l,Q.1 l j*(W (x,1)).1 l)*Q.1 i j=0:=cA fun j O=>by
        have B:j.1< d:=(mem_filter.mp O).2;have ho:=L x 1 ⟨j.1,B⟩;rw[Z x] at ho
        have:(∑l,Q.1 l j*(W (x,1)).1 l)=0:=by exact(au rfl fun l _=>by rw[show Q.1 l j=q.1 l ⟨j.1,B⟩ from hQ l ⟨j.1,B⟩,mul_comm]).trans ho
        rw[this,zero_mul]
      rw[hz,zero_add]
      exact Finset.sum_bij (fun r _=>c r)
        (fun r _=>mem_filter.mpr ⟨a5 _,by dsimp [c];omega⟩)
        (fun o _ h _ e=>bm (by have:=am Fin.val e;dsimp [c] at this;omega))
        (fun j O=>⟨⟨j.1-d,by have:=(mem_filter.mp O).2;omega⟩,a5 _,
          bm (by have:=(mem_filter.mp O).2;dsimp [c];omega)⟩)
        (fun _ _=>rfl)
  refine⟨G,fun x=>(hG x).trans ?_⟩;apply ah;ext i a;change (if v:a.1< d then (H (x,0)).1 i ⟨a.1,v⟩ else (W (x,0)).1 i)=(g x).1 i a
  by_cases v:a.1< d
  · rw[bC v,bi x];exact am ((g x).1 i) (bm rfl)
  · have b1:a=ay d:=bm (by have:=a.2;change a.1=d;omega);rw[bM v,b3 x,b1];rfl
end P4
namespace P3
lemma dG (a:Z2):a+a=0:=by
 have h:(2:Z2)=0:=rfl
 calc a+a=2*a:=(two_mul a).symm
  _=0:=by rw[h,zero_mul]
lemma jC (a b:Z2):a-b=a+b:=by rw[sub_eq_add_neg];congr 1;exact CharTwo.neg_eq b
lemma e8 {a b:Z2} (h:a+b=0):a=b:=by
 calc a=a+(b+b):=by rw[dG,add_zero]
  _=(a+b)+b:=(add_assoc a b b).symm
  _=b:=by rw[h,zero_add]
abbrev aA (X:Type) [ai X] (n:ℕ) :=bX X n →₀ Z2
lemma aB {X:Type} [ai X] {n:ℕ} (z:aA X n) :
  z+z=0:=by
 ext σ;exact dG (z σ)
lemma g3 {X:Type} [ai X] {n:ℕ} {e c:aA X n}
  (h:e+c=0):e=c:=by
 ext σ;exact e8 (by simpa using Finsupp.ext_iff.mp h σ)
def aN {X:Type} [ai X] {n:ℕ} :
  aA X (n+1) →ₗ[Z2] aA X n :=
 linearCombination (Z2) fun σ =>∑i:Fin (n+2),ao (σ.comp (face n i)) (1:Z2)
lemma de {X:Type} [ai X] {n:ℕ} (σ:bX X (n+1)) :
  aN (ao σ 1) =∑i:Fin (n+2),ao (σ.comp (face n i)) (1:Z2):=by
 simp[aN]
def ab {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)):aA X n →ₗ[Z2] aA Y n :=
 lmapDomain (Z2) (Z2) fun σ=>f.comp σ
lemma b7 {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)) (σ:bX X n) (a:Z2) :
  ab f (ao σ a)=ao (f.comp σ) a :=
 bA
lemma gJ {X:Type} [ai X] {n:ℕ} (z:aA X n) :
  ab (bt X) z=z:=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>rw[map_add,c,e]
 | single σ a=>simp[b7]
lemma ci {X Y Z:Type} [ai X] [ai Y] [ai Z]
  {n:ℕ} (g:C(Y,Z)) (f:C(X,Y)) (z:aA X n) :
  ab (g.comp f) z=ab g (ab f z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>rw[map_add];simp only [map_add,c,e]
 | single σ a=>simp[b7,comp_assoc]
lemma bw {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)) (z:aA X (n+1)) :
  aN (ab f z)=ab f (aN z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>rw[map_add];simp only [map_add,c,e]
 | single σ a =>
  rw[←bF σ a,map_smul,map_smul,map_smul];simp[b7,de,map_sum,comp_assoc]
def eD {X:Type} [ai X] {n:ℕ} (c:jM X n) :
  aA X n →ₗ[Z2] Z2 :=
 linearCombination (Z2) c
lemma eM {X:Type} [ai X] {n:ℕ}
  (c:jM X n) (z:aA X (n+1)) :
  eD (c8 c) z=eD c (aN z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ e h=>rw[map_add];simp only [map_add,e,h]
 | single σ a =>
  rw[←bF σ a,map_smul,map_smul,map_smul];simp[eD,coboundary,de,map_sum]
lemma jX {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)) (c:jM Y n) (z:aA X n) :
  eD (fv f c) z=eD c (ab f z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ e h=>rw[map_add];simp only [map_add,e,h]
 | single σ a =>
  rw[←bF σ a,map_smul,map_smul,map_smul];simp[eD,pullback,b7]
lemma aP {a b:ℕ} (g:Fin a->Fin b) (t:aD Rl (Fin a)) (j:Fin b) :
  (bQ g t).1 j=∑r:Fin a,if g r=j then t.1 r else 0:=by
 change FunOnFinite.linearMap Rl Rl g t.1 j=_;rw[FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
lemma eE {α M:Type*} [AddCommMonoid M] [Module (Z2) M]
  (s:Finset α) (f:α->M) (τ:α->α)
  (l:∀a∈s,τ a∈s) (c:∀a∈s,τ (τ a)=a)
  (A:∀a∈s,τ a≠a) (j:∀a∈s,f (τ a)=f a) :
  ∑a∈s,f a=0:=by
 classical
 induction s using Finset.strongInduction with
 | H s ih =>
  by_cases D:s.Nonempty
  · obtain⟨a,y⟩:=D;have B:τ a∈s:=l a y;have hne':τ a≠a:=A a y;let s':Finset α:=(s.erase a).erase (τ a);have i:∑x∈s,f x=f a+f (τ a)+∑x∈s',f x:=by rw[←gM s f y,←gM (s.erase a) f (mem_erase.mpr ⟨hne',B⟩),add_assoc]
    have v:f a+f (τ a)=0:=by
     rw[j a y]
     calc f a+f a=(1:Z2)•f a+(1:Z2)•f a:=by simp
       _=((1:Z2)+1)•f a:=(add_smul _ _ _).symm
       _=0:=by rw[dG,zero_smul]
    have u:∑x∈s',f x=0:=by
     refine ih s' ?_ ?_ (fun x e=>c x (cT (cT e)))
       (fun x e=>A x (cT (cT e)))
       (fun x e=>j x (cT (cT e)))
     · refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x e=>cT (cT e),fun heq=>?_⟩
       have F:a∈s':=heq.symm ▸ y;exact(mem_erase.mp (cT F)).1 rfl
     · intro x e;have w:x∈s:=cT (cT e);have o:x≠τ a:=(mem_erase.mp e).1;have q:x≠a:=(mem_erase.mp (cT e)).1;refine mem_erase.mpr ⟨fun h=>q (by rw[←c x w,h,c a y]),mem_erase.mpr ⟨fun h=>o (by rw[←c x w,h]),l x w⟩⟩
    rw[i,v,zero_add,u]
  · rw[Finset.not_nonempty_iff_eq_empty.mp D,Finset.sum_empty]
lemma cK {m:ℕ} (a:Fin (m+2)) (b:Fin (m+1)) :
   (a.succAbove b).1=if b.1< a.1 then b.1 else b.1+1:=by
 by_cases h:b.1< a.1
 · have h':b.castSucc< a:=h;rw[Fin.succAbove_of_castSucc_lt _ _ h',bn h,Fin.val_castSucc]
 · have h':a≤b.castSucc:=not_lt.mp h;rw[Fin.succAbove_of_le_castSucc _ _ h',aR h,Fin.val_succ]
lemma f0 (k:ℕ) :
   ∃ τ:Fin (k+3)×Fin (k+2)->Fin (k+3)×Fin (k+2),(∀p,τ (τ p)=p)∧(∀p,τ p≠p) ∧(∀p,(τ p).1.succAbove∘(τ p).2.succAbove=p.1.succAbove∘p.2.succAbove):=by
 let τ:Fin (k+3)×Fin (k+2)->Fin (k+3)×Fin (k+2):=fun p =>
   if h:p.2.1< p.1.1 then
     (⟨p.2.1,by omega⟩,⟨p.1.1-1,by omega⟩)
   else
     (⟨p.2.1+1,by omega⟩,⟨p.1.1,by omega⟩)
 have e:∀ (i:Fin (k+3)) (j:Fin (k+2)) (h : j.1 < i.1),i.succAbove∘j.succAbove =(⟨j.1,by omega⟩:Fin (k+3)).succAbove ∘(⟨i.1-1,by omega⟩:Fin (k+2)).succAbove:=(by intro i j h;funext r;apply bm;simp only [Function.comp_apply,cK];split_ifs<;>omega);refine⟨τ,?_,?_,?_⟩
 · rintro ⟨⟨iv,hi⟩,⟨jv,hj⟩⟩
   by_cases h:jv< iv
   · have c:τ (⟨iv,hi⟩,⟨jv,hj⟩)=(⟨jv,by omega⟩,⟨iv-1,by omega⟩):=bC h;have l:¬(iv-1< jv):=(by omega);rw[c];dsimp only [τ];rw[bM l];exact b4 (bm (by dsimp;omega)) rfl
   · have c:τ (⟨iv,hi⟩,⟨jv,hj⟩)=(⟨jv+1,by omega⟩,⟨iv,by omega⟩):=bM h;have l:iv< jv+1:=(by omega);rw[c];dsimp only [τ];rw[bC l];rfl
 · rintro ⟨⟨iv,hi⟩,⟨jv,hj⟩⟩ heq
   by_cases h:jv< iv
   · have c:τ (⟨iv,hi⟩,⟨jv,hj⟩)=(⟨jv,by omega⟩,⟨iv-1,by omega⟩):=bC h;rw[c] at heq;have:=am (fun q=>q.1.1) heq;dsimp at this;omega
   · have c:τ (⟨iv,hi⟩,⟨jv,hj⟩)=(⟨jv+1,by omega⟩,⟨iv,by omega⟩):=bM h;rw[c] at heq;have:=am (fun q=>q.1.1) heq;dsimp at this;omega
 · rintro ⟨i,j⟩
   by_cases h:j.1< i.1
   · have c:τ (i,j)=(⟨j.1,by omega⟩,⟨i.1-1,by omega⟩):=bC h;rw[c];exact(e i j h).symm
   · have c:τ (i,j)=(⟨j.1+1,by omega⟩,⟨i.1,by omega⟩):=bM h;rw[c];exact e ⟨j.1+1,by omega⟩ ⟨i.1,by omega⟩ (by dsimp;omega)
lemma bdry_bdry {X:Type} [ai X] {n:ℕ} (z:aA X (n+2)) :
  aN (aN z)=0:=by
 induction z using aV with
 | zero=>simp
 | add _ _ j o=>simp only [map_add,j,o,add_zero]
 | single σ a =>
  rw[←bF σ a,map_smul,map_smul]
  suffices h0:aN (aN (ao σ 1))=0 by rw[h0,smul_zero]
  simp only [de,map_sum,←Finset.sum_product'];obtain⟨τ,h,i,e⟩:=f0 n
  refine eE univ
   (fun p:Fin (n+3)×Fin (n+2) =>ao ((σ.comp (face (n+1) p.1)).comp (face n p.2)) (1:Z2))
   τ (fun _ _=>a5 _) (fun p _=>h p) (fun p _=>i p) fun p _=>?_
  congr 1;ext t;apply am σ;ext k
  have c:∀ (a:Fin (n+2)->Fin (n+3)) (b:Fin (n+1)->Fin (n+2)),(bQ a (bQ b t)).1 k =∑r:Fin (n+1),if a (b r)=k then t.1 r else 0:=by
   intro a b;simp only [aP]
   have j:∀x:Fin (n+2),(if a x=k then ∑y:Fin (n+1),(if b y=x then t.1 y else 0) else 0) =
     ∑y:Fin (n+1),if b y=x then (if a x=k then t.1 y else 0) else 0:=by
    intro x;by_cases q:a x=k<;>simp[q]
   simp_rw[j];rw[cg];simp
  change (bQ (τ p).1.succAbove (bQ (τ p).2.succAbove t)).1 k =(bQ p.1.succAbove (bQ p.2.succAbove t)).1 k;rw[c,c]
  exact au rfl fun r _=>by
   have l:(τ p).1.succAbove ((τ p).2.succAbove r)=p.1.succAbove (p.2.succAbove r) :=ap (e p) r;rw[l]
def ax {X:Type} [ai X] {n:ℕ} (e c:aA X n):Prop :=
 ∃w:aA X (n+1),aN w=e+c
lemma ax.refl {X:Type} [ai X] {n:ℕ} (z:aA X n):ax z z :=
 ⟨0,by rw[map_zero,aB]⟩
lemma ax.symm {X:Type} [ai X] {n:ℕ} {e c:aA X n}
  (h:ax e c):ax c e:=by
 rcases h with⟨w,i⟩;exact⟨w,i.trans (add_comm e c)⟩
lemma ax.trans {X:Type} [ai X] {n:ℕ} {h c e:aA X n}
  (u:ax h c) (o:ax c e):ax h e:=by
 rcases u with⟨l,i⟩
 rcases o with⟨q,j⟩
 refine⟨l+q,?_⟩;rw[map_add,i,j]
 calc (h+c)+(c+e)=h+(c+c)+e:=by abel
  _=h+e:=by rw[aB,add_zero]
lemma ax.add {X:Type} [ai X] {n:ℕ} {h i c e:aA X n}
  (o:ax h i) (u:ax c e):ax (h+c) (i+e):=by
 rcases o with⟨q,l⟩
 rcases u with⟨v,j⟩
 exact⟨q+v,by rw[map_add,l,j];abel⟩
lemma ax.smul {X:Type} [ai X] {n:ℕ} (r:Z2) {e c:aA X n}
  (h:ax e c):ax (r•e) (r•c):=by
 rcases h with⟨w,i⟩;exact⟨r•w,by rw[map_smul,i,smul_add]⟩
lemma ax.map {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)) {e c:aA X n} (h:ax e c) :
  ax (ab f e) (ab f c):=by
 rcases h with⟨w,i⟩;exact⟨ab f w,by rw[bw,i,map_add]⟩
lemma et {X:Type} [ai X] {n:ℕ}
  {u:jM X n} (j:c8 u=0) {e c:aA X n} (h:ax e c) :
  eD u e=eD u c:=by
 rcases h with⟨w,i⟩
 apply e8;rw[←map_add,←i,←eM,j];simp[eD]
lemma kl {X:Type} [ai X] {n:ℕ} (u:jM X (n+1))
  (o:∀z:aA X (n+1),aN z=0->eD u z=0) :
  ∃b:jM X n,c8 b=u:=by
 have l:ker (aN (X:=X) (n:=n))≤ker (eD u):=o
 let e:(aA X (n+1) ⧸ ker (aN (X:=X) (n:=n))) →ₗ[Z2]
   aA X n:=(ker aN).liftQ aN le_rfl
 have i:b8 e:=ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl);let c:(aA X (n+1) ⧸ ker (aN (X:=X) (n:=n))) →ₗ[Z2] Z2 :=(ker aN).liftQ (eD u) l;have _:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩;obtain⟨h,j⟩:=e.exists_leftInverse_of_injective (ker_eq_bot.mpr i);refine⟨fun τ=>c (h (ao τ 1)),?_⟩;ext σ;have q:eD (fun τ=>c (h (ao τ 1)))=c.comp h:=by refine Finsupp.lhom_ext' fun τ=>LinearMap.ext_ring ?_;simp[eD]
 calc c8 (fun τ=>c (h (ao τ 1))) σ
   = eD (fun τ=>c (h (ao τ 1))) (aN (ao σ 1)):=by rw[←eM];simp[eD]
  _=c (h (e (Submodule.Quotient.mk (ao σ 1)))):=by rw[q];rfl
  _=c (Submodule.Quotient.mk (ao σ 1)):=by
       have:=LinearMap.congr_fun j (Submodule.Quotient.mk (ao σ 1))
       simpa using am c this
  _=u σ:=by simp[c,eD]
def bI {m:ℕ} (i:Fin m):aD Rl (Fin m) :=
 ⟨fun j=>if j=i then 1 else 0,
  fun j=>by dsimp;split_ifs<;>norm_num,
  by simp⟩
def bq (n:ℕ) (k:Fin (n+1)) (j:Fin (n+2)) :
  aD Rl (Fin (n+1))×UI :=
 if h:j.1≤k.1 then
  (bI ⟨j.1,eg h k.2⟩,(0:UI))
 else
  (bI ⟨j.1-1,by omega⟩,(1:UI))
def ck (n:ℕ) (k:Fin (n+1)) :
    C(aD Rl (Fin (n+2)),aD Rl (Fin (n+1))×UI) where
  toFun t :=(⟨fun i=>∑j:Fin (n+2),t.1 j*(bq n k j).1.1 i,fun i=>ew fun j _=>cm (t.2.1 j) ((bq n k j).1.2.1 i),
      by
        rw[cg];simp_rw[←mul_sum,(bq n k _).1.2.2,mul_one];exact t.2.2⟩,
     ⟨∑j:Fin (n+2),t.1 j*((bq n k j).2:Rl),ew fun j _=>cm (t.2.1 j) (bq n k j).2.2.1,
      calc ∑j:Fin (n+2),t.1 j*((bq n k j).2:Rl)
          ≤ ∑j:Fin (n+2),t.1 j*1 :=ft fun j _=>aY (bq n k j).2.2.2 (t.2.1 j)
        _=1:=by simp_rw[mul_one];exact t.2.2⟩)
  continuous_toFun:=by
    refine Continuous.prodMk ?_ ?_
    · refine ae (an fun i=>?_) _;exact continuous_finsetSum _ fun j _ =>((af j).comp ac).mul ag
    · refine ae ?_ _;exact continuous_finsetSum _ fun j _ =>((af j).comp ac).mul ag
lemma gW {n:ℕ} {k:Fin (n+1)} {r:Fin (n+2)}
   {l:Fin (n+1)} {e:Fin (n+2)}
   (h:∀a:Fin (n+1),bq n k (r.succAbove a)=bq n l (e.succAbove a)) :
   (ck n k).comp (face n r)=(ck n l).comp (face n e):=by
 have c:∀ (o:Fin (n+1)) (q:Fin (n+2)) (t:aD Rl (Fin (n+1)))
    (φ:aD Rl (Fin (n+1))×UI->Rl),
    ∑j:Fin (n+2),((face n q) t).1 j*φ (bq n o j) =∑a:Fin (n+1),t.1 a*φ (bq n o (q.succAbove a)):=by
   intro o q t φ;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg];refine au rfl fun a _=>?_;simp
 ext t:1;refine b4 (ah (funext fun i=>?_)) (ah ?_)
 · change ∑j,((face n r) t).1 j*(bq n k j).1.1 i =∑j,((face n e) t).1 j*(bq n l j).1.1 i;rw[c k r t (fun p=>p.1.1 i),c l e t (fun p=>p.1.1 i)];exact au rfl fun a _=>by rw[h a]
 · change ∑j,((face n r) t).1 j*((bq n k j).2:Rl) =∑j,((face n e) t).1 j*((bq n l j).2:Rl);rw[c k r t (fun p=>(p.2:Rl)),c l e t (fun p=>(p.2:Rl))];exact au rfl fun a _=>by rw[h a]
def gn {X Y:Type} [ai X] [ai Y]
  (H:C(X×UI,Y)):∀n:ℕ,aA X n →ₗ[Z2] aA Y (n+1)
 | n=>linearCombination (Z2) fun σ =>
   ∑k:Fin (n+1),ao
    (H.comp ((σ.prodMap (bt UI)).comp (ck n k))) (1:Z2)
def eR {X Y:Type} [ai X] [ai Y]
  (H:C(X×UI,Y)) (s:UI):C(X,Y) :=
 H.comp ⟨fun x=>(x,s),aG ag⟩
lemma jQ {X Y:Type} [ai X] [ai Y]
  (H:C(X×UI,Y)) (n:ℕ) (z:aA X (n+1)) :
  aN (gn H (n+1) z)+gn H n (aN z) =ab (eR H 0) z+ab (eR H 1) z:=by
 induction z using aV with
 | zero=>simp
 | add u v D L =>
  calc aN (gn H (n+1) (u+v))+gn H n (aN (u+v))
      = (aN (gn H (n+1) u)+gn H n (aN u)) +
          (aN (gn H (n+1) v)+gn H n (aN v)):=by simp only [map_add];abel
    _=_:=by rw[D,L];simp only [map_add];abel
 | single σ a =>
 rw[←bF σ a];simp only [map_smul,←smul_add];congr 1
 let c:Fin (n+2)×Fin (n+3)->aA Y (n+1):=fun p =>ao
    ((H.comp ((σ.prodMap (bt UI)).comp (ck (n+1) p.1))).comp
      (face (n+1) p.2)) 1
 let K:Fin (n+2)×Fin (n+1)->aA Y (n+1):=fun q =>ao
    (H.comp (((σ.comp (face n q.1)).prodMap (bt UI)).comp (ck n q.2))) 1
 have cw:aN (gn H (n+1) (ao σ 1))=∑p,c p:=by have hp:gn H (n+1) (ao σ 1)=∑k:Fin (n+2),ao (H.comp ((σ.prodMap (bt UI)).comp (ck (n+1) k))) 1:=(by simp[gn]);rw[hp,map_sum];simp_rw[de];exact(Fintype.sum_prod_type c).symm
 have cV:gn H n (aN (ao σ 1))=∑q,K q:=by rw[de,map_sum];have hp:∀i:Fin (n+2),gn H n (ao (σ.comp (face n i)) 1)=∑l:Fin (n+1),K (i,l) :=fun i=>(by simp[gn,K]);simp_rw[hp];exact(Fintype.sum_prod_type K).symm
 rw[cw,cV,b7,b7];let F:Fin (n+2)×Fin (n+3)->Prop:=fun p=>p.2.1=p.1.1∨p.2.1=p.1.1+1;let w:Finset (Fin (n+2)×Fin (n+3)):=univ.filter F;let bu:Finset (Fin (n+2)×Fin (n+3)):=univ.filter fun p=>¬F p;have cL:∑p,c p=(∑p∈w,c p)+(∑p∈bu,c p) :=(Finset.sum_filter_add_sum_filter_not univ F c).symm
 have dv:∑p∈bu,c p=∑q,K q:=by
  symm
  refine Finset.sum_bij (fun(q:Fin (n+2)×Fin (n+1)) _ =>
    if q.1.1≤q.2.1 then (q.2.succ,q.1.castSucc) else (q.2.castSucc,q.1.succ)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨iv,hi⟩,⟨lv,hl⟩⟩ _
    simp only [bu,F,mem_filter,a5,true_and]
    by_cases h:iv≤lv<;>simp[h]<;>omega
  · rintro ⟨⟨i1,hi1⟩,⟨l1,hl1⟩⟩ _ ⟨⟨i2,dy⟩,⟨l2,hl2⟩⟩ _ heq
    by_cases D:i1≤l1<;>by_cases L:i2≤l2<;>simp[D,L] at heq <;>
      (try omega)<;>(ext<;>dsimp<;>omega)
  · rintro ⟨⟨e,hk⟩,⟨A,O⟩⟩ hp
    have hp':¬(A=e∨A=e+1):=(mem_filter.mp hp).2
    by_cases P:A< e
    · refine⟨(⟨A,by omega⟩,⟨e-1,by omega⟩),a5 _,?_⟩;have b3:A≤e-1:=(by omega);dsimp;simp only [b3,↓reduceIte];ext<;>dsimp;omega
    · refine⟨(⟨A-1,by omega⟩,⟨e,by omega⟩),a5 _,?_⟩;have a2:¬(A-1≤e):=(by omega);dsimp;simp only [a2,↓reduceIte];ext<;>dsimp;omega
  · rintro ⟨i,l⟩ _
    dsimp only [c,K];let W:Fin (n+2):=if i.1≤l.1 then l.succ else l.castSucc;let Z:Fin (n+3):=if i.1≤l.1 then i.castSucc else i.succ;have cR:(if i.1≤l.1 then (l.succ,i.castSucc) else (l.castSucc,i.succ))=(W,Z):=by by_cases h:i.1≤l.1<;>simp[W,Z,h]
    rw[cR]
    have bc:∀a:Fin (n+2),bq (n+1) W (Z.succAbove a) =((face n i) (bq n l a).1,(bq n l a).2):=by
      intro⟨av,ha⟩
      have G:∀u:Fin (n+1),(face n i) (bI u)=bI (i.succAbove u):=by
        intro u;ext m;change (bQ i.succAbove (bI u)).1 m=(bI (i.succAbove u)).1 m;rw[aP];dsimp [bI]
        have:(∑x:Fin (n+1),if i.succAbove x=m then (if x=u then (1:Rl) else 0) else 0)=∑x:Fin (n+1),if x=u then (if m=i.succAbove u then (1:Rl) else 0) else 0:=au rfl fun x _=>by by_cases D:x=u;· {subst D;by_cases L:i.succAbove x=m;· {rw[bn L,bn rfl,bn rfl,bn L.symm]};· {rw[aR L,bn rfl,aR (Ne.symm L)]}};· {rw[aR D,aR D];split_ifs<;>rfl}
        rw[this,Finset.sum_ite_eq',bn (a5 u)]
      have a3:∀a':Fin (n+3),bq (n+1) W a' =
          if h:a'.1≤W.1 then (bI ⟨a'.1,eg h W.2⟩,(0:UI))
          else (bI ⟨a'.1-1,by omega⟩,(1:UI)):=fun _=>rfl
      by_cases cs:i.1≤l.1
      · have b2:W.1=l.1+1:=(by dsimp [W];rw[bn cs];rfl);have S:Z.1=i.1:=by dsimp [Z];rw[bn cs];rfl
        by_cases ba:av≤l.1
        · have hc:(Z.succAbove ⟨av,ha⟩).1≤W.1:=by
           rw[cK];split_ifs with hs<;>(try rw[S] at hs)<;>(try rw[b2])<;>dsimp at *<;>omega
          rw[a3,bC hc];dsimp only [bq];rw[bC ba,G];refine b4 (am bI (bm ?_)) rfl;simp only [cK];split_ifs with D L L<;>(try rw[S] at D)<;>omega
        · have hc:¬((Z.succAbove ⟨av,ha⟩).1≤W.1):=by
           rw[cK];split_ifs with hs<;>(try rw[S] at hs)<;>(try rw[b2])<;>dsimp at *<;>omega
          rw[a3,bM hc];dsimp only [bq];rw[bM ba,G];refine b4 (am bI (bm ?_)) rfl;simp only [cK];split_ifs with D L L<;>(try rw[S] at D)<;>(try dsimp at *)<;>omega
      · have b2:W.1=l.1:=(by dsimp [W];rw[aR cs];rfl);have S:Z.1=i.1+1:=by dsimp [Z];rw[aR cs];rfl
        by_cases ba:av≤l.1
        · have hc:(Z.succAbove ⟨av,ha⟩).1≤W.1:=by
           rw[cK];split_ifs with hs<;>(try rw[S] at hs)<;>(try rw[b2])<;>dsimp at *<;>omega
          rw[a3,bC hc];dsimp only [bq];rw[bC ba,G];refine b4 (am bI (bm ?_)) rfl;simp only [cK];split_ifs with D L L<;>(try rw[S] at D)<;>omega
        · have hc:¬((Z.succAbove ⟨av,ha⟩).1≤W.1):=by
           rw[cK];split_ifs with hs<;>(try rw[S] at hs)<;>(try rw[b2])<;>dsimp at *<;>omega
          rw[a3,bM hc];dsimp only [bq];rw[bM ba,G];refine b4 (am bI (bm ?_)) rfl;simp only [cK];split_ifs with D L L<;>(try rw[S] at D)<;>(try dsimp at *)<;>omega
    congr 1;ext t
    have du:(ck (n+1) W ((face (n+1) Z) t)).1 =(face n i) (ck n l t).1:=by
      ext m;change ∑j,((face (n+1) Z) t).1 j*(bq (n+1) W j).1.1 m =((face n i) (ck n l t).1).1 m;have D:∑j:Fin (n+3),((face (n+1) Z) t).1 j*(bq (n+1) W j).1.1 m =∑a:Fin (n+2),t.1 a*((face n i) (bq n l a).1).1 m:=by simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg];refine au rfl fun a _=>?_;rw[Finset.sum_ite_eq univ (Z.succAbove a),bn (a5 _),am (fun p=>p.1.1 m) (bc a)];exact am (t.1 a*·) (aP _ _ _)
      rw[D,show((face n i) (ck n l t).1).1 m=∑u:Fin (n+1),if i.succAbove u=m then ∑a:Fin (n+2),t.1 a*(bq n l a).1.1 u else 0 from aP _ _ _];have dy:(∑u:Fin (n+1),if i.succAbove u=m then ∑a:Fin (n+2),t.1 a*(bq n l a).1.1 u else 0)=∑u,∑a,t.1 a*(if i.succAbove u=m then (bq n l a).1.1 u else 0):=au rfl fun u _=>by {by_cases h:i.succAbove u=m;· {rw[bn h];exact au rfl fun a _=>by rw[bn h]};· {rw[aR h];symm;exact cA fun a _=>by rw[aR h,mul_zero]}}
      rw[dy,cg];refine au rfl fun a _=>?_;rw[←mul_sum];exact am (t.1 a*·) (aP _ _ _)
    have da:(ck (n+1) W ((face (n+1) Z) t)).2=(ck n l t).2:=by
      ext
      change ∑j,((face (n+1) Z) t).1 j*((bq (n+1) W j).2:Rl) =∑a,t.1 a*((bq n l a).2:Rl);simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg];refine au rfl fun a _=>?_;rw[Finset.sum_ite_eq univ (Z.succAbove a),bn (a5 _),am Prod.snd (bc a)]
    exact am H (b4 (am σ du.symm) da.symm)
 let y:Fin (n+2)×Fin (n+3):=(0,0);let B:Fin (n+2)×Fin (n+3):=(ay (n+1),ay (n+2));have cU:y∈w:=(by simp[w,F,y]);have c0:B∈w:=by simp[w,F,B,last]
 have dp:B≠y:=fun h=>by
  have:=am (fun p=>p.2.1) h;simp[y,B,last] at this
 have cW:∑p∈w,c p=c B+c y:=by
  rw[←gM w c cU,←gM (w.erase y) c (mem_erase.mpr ⟨dp,c0⟩)]
  suffices hmid:∑p∈(w.erase y).erase B,c p=0 by
    rw[hmid,add_zero];exact add_comm (c y) (c B)
  let b0:=(w.erase y).erase B
  let τ:Fin (n+2)×Fin (n+3)->Fin (n+2)×Fin (n+3):=fun p =>
    if p.2.1=p.1.1 then
      (⟨p.1.1-1,by omega⟩,p.2)
    else
      (⟨(p.1.1+1) % (n+2),Nat.mod_lt _ (by omega)⟩,p.2)
  have o:∀e hk A O,((⟨e,hk⟩,⟨A,O⟩):Fin (n+2)×Fin (n+3))∈b0 ↔(A=e∧0< e)∨(A=e+1∧e+1< n+2):=by intro e hk A O;simp only [b0,w,F,mem_erase,mem_filter,a5,true_and,y,B,ne_eq,Prod.mk.injEq,Fin.ext_iff];have D:(ay (n+1)).1=n+1:=rfl;have L:(ay (n+2)).1=n+2:=rfl;have h3:(0:Fin (n+2)).1=0:=rfl;have h4:(0:Fin (n+3)).1=0:=rfl;rw[D,L,h3,h4];omega
  refine eE b0 c τ ?_ ?_ ?_ ?_
  · rintro ⟨⟨e,hk⟩,⟨A,O⟩⟩ hp
    rcases(o e hk A O).mp hp with⟨he,bj⟩|⟨he,P⟩
    · dsimp only [τ];rw[bn he,o];right;omega
    · have b1:¬(A=e):=(by omega);have hm:(e+1) % (n+2)=e+1:=Nat.mod_eq_of_lt P;dsimp only [τ];rw[aR b1,o];left;omega
  · rintro ⟨⟨e,hk⟩,⟨A,O⟩⟩ hp
    rcases(o e hk A O).mp hp with⟨he,bj⟩|⟨he,P⟩
    · have b1:¬(A=e-1):=(by omega);have hm:(e-1+1) % (n+2)=e:=(by rw[show e-1+1=e from by omega];exact Nat.mod_eq_of_lt hk);have D:τ (⟨e,hk⟩,⟨A,O⟩)=(⟨e-1,by omega⟩,⟨A,O⟩):=bn he;rw[D];dsimp only [τ];rw[aR b1];ext<;>dsimp;omega
    · have b1:¬(A=e):=(by omega);have hm:(e+1) % (n+2)=e+1:=Nat.mod_eq_of_lt P;have D:τ (⟨e,hk⟩,⟨A,O⟩)=(⟨(e+1) % (n+2),Nat.mod_lt _ (by omega)⟩,⟨A,O⟩):=aR b1;rw[D];dsimp only [τ];rw[bn (by omega)];ext<;>dsimp;omega
  · rintro ⟨⟨e,hk⟩,⟨A,O⟩⟩ hp heq
    have hv:=am (fun p=>p.1.1) heq;rcases(o e hk A O).mp hp with⟨he,bj⟩|⟨he,P⟩
    · dsimp only [τ] at hv;rw[bn he] at hv;dsimp at hv;omega
    · have hm:(e+1) % (n+2)=e+1:=Nat.mod_eq_of_lt P;dsimp only [τ] at hv;rw[aR (show ¬(A=e) from by omega)] at hv;dsimp at hv;omega
  · have Q:∀ (e:ℕ) (dz:e+1< n+2) (r:Fin (n+3)),r.1=e+1 ->(ck (n+1) ⟨e,by omega⟩).comp (face (n+1) r) =(ck (n+1) ⟨e+1,dz⟩).comp (face (n+1) r):=by
      intro e dz ⟨A,O⟩ hrv;dsimp at hrv;refine gW fun⟨av,ha⟩=>?_
      by_cases ba:av≤e
      · have D:((⟨A,O⟩:Fin (n+3)).succAbove ⟨av,ha⟩).1≤e:=(by rw[cK];dsimp;split_ifs<;>omega);have L:((⟨A,O⟩:Fin (n+3)).succAbove ⟨av,ha⟩).1≤e+1:=(by omega);dsimp only [bq];rw[bC D,bC L]
      · have D:¬(((⟨A,O⟩:Fin (n+3)).succAbove ⟨av,ha⟩).1≤e):=(by rw[cK];dsimp;split_ifs<;>omega);have L:¬(((⟨A,O⟩:Fin (n+3)).succAbove ⟨av,ha⟩).1≤e+1):=(by rw[cK];dsimp;split_ifs<;>omega);dsimp only [bq];rw[bM D,bM L]
    rintro ⟨⟨e,hk⟩,⟨A,O⟩⟩ hp
    dsimp only [c];congr 1;simp only [comp_assoc];congr 2;rcases(o e hk A O).mp hp with⟨he,bj⟩|⟨he,P⟩
    · dsimp only [τ];rw[bn he];have bi:(⟨e-1+1,by omega⟩:Fin (n+2))=⟨e,hk⟩:=bm (by dsimp;omega);simpa only [bi] using Q (e-1) (by omega) ⟨A,O⟩ (by dsimp;omega)
    · have hm:(e+1) % (n+2)=e+1:=Nat.mod_eq_of_lt P;dsimp only [τ];rw[aR (show ¬(A=e) from by omega)];have bi:(⟨(e+1) % (n+2),Nat.mod_lt _ (by omega)⟩:Fin (n+2))=⟨e+1,P⟩ :=bm hm;rw[bi];exact(Q e P ⟨A,O⟩ he).symm
 have db:c y=ao ((eR H 1).comp σ) 1:=by
  dsimp only [c,y];congr 1;ext t
  have c1:(ck (n+1) 0 ((face (n+1) 0) t)).1=t:=by
    ext m;change ∑j,((face (n+1) 0) t).1 j*(bq (n+1) 0 j).1.1 m=t.1 m;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg]
    have D:∀a:Fin (n+2),(bq (n+1) 0 ((0:Fin (n+3)).succAbove a)).1.1 m=if a=m then 1 else 0:=by
      intro a;have a2:¬(((0:Fin (n+3)).succAbove a).1≤(0:Fin (n+2)).1):=(by rw[Fin.succAbove_zero];exact Nat.not_le.mpr (Nat.succ_pos a.1));dsimp only [bq];rw[bM a2];have a1:((0:Fin (n+3)).succAbove a).1-1=a.1:=(by rw[Fin.succAbove_zero];rfl);change (if m=⟨((0:Fin (n+3)).succAbove a).1-1,_⟩ then (1:Rl) else 0)=if a=m then 1 else 0;have a0:(m=⟨((0:Fin (n+3)).succAbove a).1-1,by omega⟩)↔(a=m):=⟨fun hm=>bm (by have h:=am Fin.val hm;change m.1=((0:Fin (n+3)).succAbove a).1-1 at h;rw[a1] at h;exact h.symm),fun hm=>bm (by have h:=am Fin.val hm;change m.1=((0:Fin (n+3)).succAbove a).1-1;rw[a1,h])⟩
      by_cases h:a=m<;>[rw[bn h,bn (a0.mpr h)];rw[aR h,aR (mt a0.mp h)]]
    simp_rw[Finset.sum_ite_eq,bn (a5 _),D,mul_ite,mul_one,mul_zero];simp
  have c2:(ck (n+1) 0 ((face (n+1) 0) t)).2=(1:UI):=by
    ext
    change ∑j,((face (n+1) 0) t).1 j*((bq (n+1) 0 j).2:Rl)=1;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg];have D:∀a:Fin (n+2),((bq (n+1) 0 ((0:Fin (n+3)).succAbove a)).2:Rl)=1:=by intro a;have a2:¬(((0:Fin (n+3)).succAbove a).1≤(0:Fin (n+2)).1):=(by rw[Fin.succAbove_zero];exact Nat.not_le.mpr (Nat.succ_pos a.1));dsimp only [bq];rw[bM a2];rfl
    simp_rw[Finset.sum_ite_eq,bn (a5 _),D,mul_one];exact t.2.2
  change H (σ (ck (n+1) 0 ((face (n+1) 0) t)).1,(ck (n+1) 0 ((face (n+1) 0) t)).2)=H (σ t,1);rw[c1,c2]
 have dw:c B=ao ((eR H 0).comp σ) 1:=by
  dsimp only [c,B];congr 1;ext t
  have c1:(ck (n+1) (ay (n+1)) ((face (n+1) (ay (n+2))) t)).1=t:=by
    ext m;change ∑j,((face (n+1) (ay (n+2))) t).1 j *(bq (n+1) (ay (n+1)) j).1.1 m=t.1 m;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg]
    have D:∀a:Fin (n+2),(bq (n+1) (ay (n+1))
          ((ay (n+2)).succAbove a)).1.1 m=if a=m then 1 else 0:=by
      intro a;have b3:((ay (n+2)).succAbove a).1≤(ay (n+1)).1:=(by rw[h9];exact Nat.le_of_lt_succ a.2);dsimp only [bq];rw[bC b3];have a1:((ay (n+2)).succAbove a).1=a.1:=(by rw[h9];rfl);change (if m=⟨((ay (n+2)).succAbove a).1,_⟩ then (1:Rl) else 0)=if a=m then 1 else 0;have a0:(m=⟨((ay (n+2)).succAbove a).1,by omega⟩)↔(a=m):=⟨fun hm=>bm (by have h:=am Fin.val hm;change m.1=((ay (n+2)).succAbove a).1 at h;rw[a1] at h;exact h.symm),fun hm=>bm (by have h:=am Fin.val hm;change m.1=((ay (n+2)).succAbove a).1;rw[a1,h])⟩
      by_cases h:a=m<;>[rw[bn h,bn (a0.mpr h)];rw[aR h,aR (mt a0.mp h)]]
    simp_rw[Finset.sum_ite_eq,bn (a5 _),D,mul_ite,mul_one,mul_zero];simp
  have c2:(ck (n+1) (ay (n+1))
      ((face (n+1) (ay (n+2))) t)).2=(0:UI):=by
    ext
    change ∑j,((face (n+1) (ay (n+2))) t).1 j *((bq (n+1) (ay (n+1)) j).2:Rl)=0;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg]
    have D:∀a:Fin (n+2),((bq (n+1) (ay (n+1))
          ((ay (n+2)).succAbove a)).2:Rl)=0:=by
      intro a;have b3:((ay (n+2)).succAbove a).1≤(ay (n+1)).1:=(by rw[h9];exact Nat.le_of_lt_succ a.2);dsimp only [bq];rw[bC b3];rfl
    simp_rw[Finset.sum_ite_eq,bn (a5 _),D,mul_zero,Finset.sum_const_zero]
  change H (σ (ck (n+1) _ ((face (n+1) _) t)).1,(ck (n+1) _ ((face (n+1) _) t)).2)=H (σ t,0);rw[c1,c2]
 rw[cL,cW,dw,db,dv,add_assoc,aB,add_zero]
lemma d5 {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (H:C(X×UI,Y)) {z:aA X (n+1)} (c:aN z=0) :
  ax (ab (eR H 0) z) (ab (eR H 1) z) :=
 ⟨gn H (n+1) z,by
  have:=jQ H n z
  rw[c,map_zero,add_zero] at this;exact this⟩
lemma gp {X:Type} [ai X] (c:X)
  (z:aA X 1) (e:∀ σ∈z.support,σ=a8 _ c):ax z 0:=by
 let j:bX X 1:=a8 _ c;let o:bX X 2:=a8 _ c
 have l:z=z j•ao j 1:=by
  ext σ;by_cases h:σ=j
  · subst h;simp
  · rw[Finsupp.smul_apply,ef h,smul_zero];exact notMem_support_iff.mp fun v=>h (e σ v)
 have u:aN (ao o 1)=ao j 1:=by have q:∀i:Fin 3,o.comp (face 1 i)=j:=fun _=>(by ext;rfl);rw[de,sum_univ_three,q 0,q 1,q 2,aB,zero_add]
 exact⟨z j•ao o 1,by rw[map_smul,u,add_zero];exact l.symm⟩
lemma gy {X:Type} [ai X] (c:X)
  (z:aA X 2) (j:∀ σ∈z.support,σ=a8 _ c)
  (v:aN z=0):ax z 0:=by
 let o:bX X 1:=a8 _ c;let l:bX X 2:=a8 _ c
 have e:z=z l•ao l 1:=by
  ext σ;by_cases h:σ=l
  · subst h;simp
  · rw[Finsupp.smul_apply,ef h,smul_zero];exact notMem_support_iff.mp fun A=>h (j σ A)
 have y:aN (ao l 1)=ao o 1:=by have q:∀i:Fin 3,l.comp (face 1 i)=o:=fun _=>(by ext;rfl);rw[de,sum_univ_three,q 0,q 1,q 2,aB,zero_add]
 have u:aN z=z l•ao o 1:=(by conv_lhs=>rw[e];rw[map_smul,y]);rw[v] at u;have w:z l=0:=(by simpa using(Finsupp.ext_iff.mp u o).symm);rw[e,w,zero_smul];exact ax.refl 0
lemma e9 {X:Type} [ai X] (c:X)
   (H:C(X×UI,X)) (w:∀x,H (x,0)=x) (y:∀x,H (x,1)=c) :
   (∀z:aA X 1,aN z=0->ax z 0) ∧
   (∀z:aA X 2,aN z=0->ax z 0):=by
 have i:eR H 0=bt X:=(by ext x;exact w x);have j:eR H 1=a8 X c:=by ext x;exact y x
 have e:∀ (k:ℕ) (z:aA X (k+1)) (σ:bX X (k+1)),σ∈(ab (a8 X c) z).support->σ=a8 _ c:=by
   intro k z σ hσ;have v:=mem_support_iff.mp hσ;have u:σ∈Set.range (fun τ:bX X (k+1)=>(a8 X c).comp τ):=by by_contra q;exact v (by change Finsupp.mapDomain _ z σ=0;rw[Finsupp.mapDomain,Finsupp.sum_apply];exact cA fun τ _=>ef fun h=>q ⟨τ,h.symm⟩)
   rcases u with⟨_,rfl⟩;ext;rfl
 refine⟨fun z o=>?_,fun z o=>?_⟩
 · have l:=d5 H o;rw[i,gJ,j] at l;exact l.trans (gp c _ (e 0 z))
 · have l:=d5 H o;rw[i,gJ,j] at l
   exact l.trans (gy c _ (e 1 z)
    (by rw[bw,o,map_zero]))
lemma f5 {X:Type} [ai X] (e:X)
  (H:C(X×UI,X)) (j:∀x,H (x,0)=x) (l:∀x,H (x,1)=e)
  {c:jM X 2} (i:c8 c=0) :
  ∃b:jM X 1,c8 b=c :=
 kl c fun z h=>by
  rw[et i ((e9 e H j l).2 z h),map_zero]
def a7 {m n:ℕ} (v:Fin (n+1)->aD Rl (Fin (m+1))) :
    bX (aD Rl (Fin (m+1))) n where
  toFun t :=
    ⟨fun i=>∑j:Fin (n+1),t.1 j*(v j).1 i,fun i=>ew fun j _=>cm (t.2.1 j) ((v j).2.1 i),
     by
       rw[cg];simp_rw[←mul_sum,(v _).2.2,mul_one];exact t.2.2⟩
  continuous_toFun :=ae
      (an fun i=>continuous_finsetSum _ fun j _ =>((af j).comp ac).mul ag) _
lemma d6 {m n:ℕ} (v:Fin (n+2)->aD Rl (Fin (m+1)))
  (r:Fin (n+2)) :
  (a7 v).comp (face n r)=a7 (v∘r.succAbove):=by
 ext t i;change (∑j,((face n r) t).1 j*(v j).1 i)=∑a,t.1 a*(v (r.succAbove a)).1 i;simp_rw[face,coe_mk,aP,sum_mul,ite_mul,zero_mul];rw[cg];simp
lemma gx (n:ℕ) :
  a7 (m:=n) (n:=n) bI=bt _:=by
 ext t i;simp[a7,bI]
def aS {m n:ℕ} (v:Fin (n+1)->aD Rl (Fin (m+1))) :
   aD Rl (Fin (m+1)) :=
 ⟨fun i=>(∑j:Fin (n+1),(v j).1 i)/(n+1:Rl),fun i=>ic (ew fun j _=>(v j).2.1 i) (by positivity),
  by
    rw[←sum_div,cg];have e:∑j:Fin (n+1),∑i:Fin (m+1),(v j).1 i=(n:Rl)+1:=by have c:∀j,∑i,(v j).1 i=1:=fun j=>(v j).2.2;simp[c]
    rw[e];exact dl (by positivity)⟩
abbrev dT (m k:ℕ):=(Fin (k+1)->aD Rl (Fin (m+1))) →₀ Z2
def c7 (m k:ℕ):dT m k →ₗ[Z2] aA (aD Rl (Fin (m+1))) k :=lmapDomain (Z2) (Z2) a7
def cD (m k:ℕ):dT m (k+1) →ₗ[Z2] dT m k :=linearCombination (Z2) fun v =>∑r:Fin (k+2),ao (v∘r.succAbove) (1:Z2)
lemma jb (m k:ℕ) (z:dT m (k+1)) :
  c7 m k (cD m k z)=aN (c7 m (k+1) z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>rw[map_add];simp only [map_add,c,e]
 | single v a =>
  rw[←bF v a,map_smul,map_smul,map_smul,map_smul];simp[c7,cD,map_sum,de,d6]
def g7 {m k:ℕ} (b:aD Rl (Fin (m+1)))
  (v:Fin (k+1)->aD Rl (Fin (m+1))) :
  Fin (k+2)->aD Rl (Fin (m+1)) :=
 Fin.cons b v
lemma iz {m k:ℕ} (b:aD Rl (Fin (m+1))) :
  b8 (g7 (k:=k) b) :=
 fun _ _ h=>funext fun i=>ap h i.succ
def ee {m k:ℕ} (b:aD Rl (Fin (m+1))) :
  dT m k →ₗ[Z2] dT m (k+1) :=
 lmapDomain (Z2) (Z2) (g7 b)
def kM (m:ℕ):dT m 0 →ₗ[Z2] Z2 :=linearCombination (Z2) fun _=>1
lemma jD {m:ℕ} (b:aD Rl (Fin (m+1))) (z:dT m 0) :
  cD m 0 (ee b z)=z+kM m z•ao (fun _=>b) 1:=by
 induction z using aV with
 | zero=>simp
 | add _ _ h j=>simp only [map_add,h,j,add_smul];abel
 | single v a =>
  have e:g7 b v∘Fin.succ=v:=by funext i;fin_cases i;rfl
  have c:g7 b v∘(1:Fin 2).succAbove=(fun _=>b):=by funext i;fin_cases i;rfl
  rw[←bF v a,map_smul,map_smul,map_smul];change a•_=a•_+(a*_)•_;rw[mul_smul,←smul_add];simp[ee,cD,kM,sum_univ_two,e,c]
lemma fB {m k:ℕ} (b:aD Rl (Fin (m+1))) (z:dT m (k+1)) :
  cD m (k+1) (ee b z)+ee b (cD m k z)=z:=by
 induction z using aV with
 | zero=>simp
 | add u w l o =>
  calc cD m (k+1) (ee b (u+w))+ee b (cD m k (_+_))
    = (cD m (k+1) (ee b u)+ee b (cD m k u)) +(cD m (k+1) (ee b w)+ee b (cD m k w)):=by simp only [map_add];abel
   _=_:=by rw[l,o]
 | single v a =>
  simp only [ee,lmapDomain_apply,bA,cD,←bF _ a,map_smul,aL,one_smul,map_sum,←smul_add];congr 1;rw[sum_univ_succ];have h:g7 b v∘(0:Fin (k+3)).succAbove=v:=(by funext i;simp[g7]);have c:∀r:Fin (k+2),g7 b v∘r.succ.succAbove=g7 b (v∘r.succAbove):=(by intro r;funext i;refine Fin.cases rfl (fun j=>?_) i;simp[g7,Function.comp_apply,Fin.succ_succAbove_succ]);simp_rw[h,c]
  have e:∀x:dT m (k+1),x+x=0:=fun x=>by
   ext w;exact dG (x w)
  rw[add_assoc,e,add_zero]
def fu (m:ℕ):∀k:ℕ,dT m k →ₗ[Z2] dT m k
 | 0=>LinearMap.id
 | k+1=>linearCombination (Z2) fun v =>
  ee (aS v) (fu m k (cD m k (ao v 1)))
lemma jO (m:ℕ) (z:dT m 1):kM m (cD m 0 z)=0:=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>simp only [map_add,c,e,add_zero]
 | single v a =>
  rw[←bF v a,map_smul,map_smul];simp[cD,kM,sum_univ_two,dG]
lemma jJ (m k:ℕ) (z:dT m (k+2)) :
  cD m k (cD m (k+1) z)=0:=by
 induction z using aV with
 | zero=>simp
 | add _ _ i j=>simp only [map_add,i,j,add_zero]
 | single v a =>
  rw[←bF v a,map_smul,map_smul]
  suffices h0:cD m k (cD m (k+1) (ao v 1))=0 by rw[h0,smul_zero]
  simp only [cD,aL,one_smul,map_sum,←Finset.sum_product'];obtain⟨τ,e,h,c⟩:=f0 k
  refine eE univ
   (fun p:Fin (k+3)×Fin (k+2) =>ao ((v∘p.1.succAbove)∘p.2.succAbove) (1:Z2))
   τ (fun _ _=>a5 _) (fun p _=>e p) (fun p _=>h p) fun p _=>?_
  congr 1;exact am (v∘·) (c p)
lemma fS {m k:ℕ} (x:dT m k):x+x=0:=by ext w;exact dG (x w)
lemma iY (m:ℕ):∀ (k:ℕ) (z:dT m (k+1)),cD m k (fu m (k+1) z)=fu m k (cD m k z)
 | 0,z=>by
  induction z using aV with
  | zero=>simp
  | add _ _ c e=>rw[map_add];simp only [map_add,c,e]
  | single v a =>
   rw[←bF v a];simp only [map_smul];congr 1;have c:fu m 1 (ao v 1) =ee (aS v) (cD m 0 (ao v 1)):=(by simp[fu]);rw[c,jD,jO,zero_smul,add_zero];rfl
 | k+1,z=>by
  induction z using aV with
  | zero=>simp
  | add _ _ c e=>rw[map_add];simp only [map_add,c,e]
  | single v a =>
   rw[←bF v a];simp only [map_smul];congr 1;have c:fu m (k+2) (ao v 1) =ee (aS v) (fu m (k+1) (cD m (k+1) (ao v 1))):=(by simp[fu]);rw[c]
   have h:=fB (aS v)
    (fu m (k+1) (cD m (k+1) (ao v 1)))
   rw[iY m k,jJ,map_zero,map_zero,add_zero] at h;exact h
def e3 (m:ℕ):∀k:ℕ,dT m k →ₗ[Z2] dT m (k+1)
 | 0=>0
 | k+1=>linearCombination (Z2) fun v =>
  ee (aS v)
   (ao v 1+fu m (k+1) (ao v 1) +e3 m k (cD m k (ao v 1)))
lemma j6 (m:ℕ):∀ (k:ℕ) (z:dT m (k+1)),cD m (k+1) (e3 m (k+1) z)+e3 m k (cD m k z)=z+fu m (k+1) z
 | 0,z=>by
  induction z using aV with
  | zero=>simp
  | add u w e j =>
   have o:e3 m 0=0:=rfl;simp only [o,LinearMap.zero_apply,add_zero,map_add] at e j ⊢;rw[e,j];abel
  | single v a =>
   have o:e3 m 0=0:=rfl;simp only [o,LinearMap.zero_apply,add_zero,←bF v a,map_smul,←smul_add];congr 1;have e:e3 m 1 (ao v 1) =ee (aS v) (ao v 1+fu m 1 (ao v 1)):=(by simp[e3]);rw[e]
   have i:=fB (aS v)
    (ao v 1+fu m 1 (ao v 1))
   have y:cD m 0 (ao v 1+fu m 1 (ao v 1))=0:=(by rw[map_add,iY m 0];exact fS _);rw[y,map_zero,add_zero] at i;exact i
 | k+1,z=>by
  induction z using aV with
  | zero=>simp
  | add u w e j =>
   calc cD m (k+2) (e3 m (k+2) (u+w))+e3 m (k+1) (cD m (k+1) (u+w))
     = (cD m (k+2) (e3 m (k+2) u)+e3 m (k+1) (cD m (k+1) u)) +(cD m (k+2) (e3 m (k+2) w)+e3 m (k+1) (cD m (k+1) w)):=by simp only [map_add];abel
    _=_:=by rw[e,j];simp only [map_add];abel
  | single v a =>
   rw[←bF v a];simp only [map_smul,←smul_add];congr 1;set c:=cD m (k+1) (ao v 1)
   have e:e3 m (k+2) (ao v 1) =ee (aS v)
         (ao v 1+fu m (k+2) (ao v 1)+e3 m (k+1) c):=by
    simp[e3,c]
   rw[e]
   have i:=fB (aS v)
    (ao v 1+fu m (k+2) (ao v 1)+e3 m (k+1) c)
   have l:cD m (k+1)
     (ao v 1+fu m (k+2) (ao v 1)+e3 m (k+1) c)=0:=by
    rw[map_add,map_add,iY m (k+1)];have q:=j6 m k c;rw[show cD m k c=0 from jJ m k _,map_zero,add_zero] at q;rw[q,fS]
   rw[l,map_zero,add_zero] at i;have h:=fS (e3 m (k+1) c)
   calc _=((ao v 1+fu m (k+2) (ao v 1))+e3 m (k+1) c)+e3 m (k+1) c:=by rw[i]
    _=(ao v 1+fu m (k+2) (ao v 1))+(e3 m (k+1) c+e3 m (k+1) c):=by abel
    _=ao v 1+fu m (k+2) (ao v 1):=by rw[h,add_zero]
def dY {m k:ℕ} (v:Fin (k+1)->aD Rl (Fin (m+1))):Rl :=
 (univ:Finset (Fin (k+1)×Fin (k+1))).sup'
  ⟨(0,0),a5 _⟩ fun p=>dist (v p.1) (v p.2)
lemma er {m k:ℕ} (v:Fin (k+1)->aD Rl (Fin (m+1))) (i j:Fin (k+1)) :
  dist (v i) (v j)≤dY v :=
 Finset.le_sup' (fun p:Fin (k+1)×Fin (k+1)=>dist (v p.1) (v p.2)) (a5 (i,j))
lemma f6 {m k:ℕ} (v:Fin (k+1)->aD Rl (Fin (m+1))):0≤dY v :=
 le_trans ix (er v 0 0)
lemma gV {m k:ℕ} (v:Fin (k+1)->aD Rl (Fin (m+1)))
  (s t:aD Rl (Fin (k+1))) :
  dist (a7 v s) (a7 v t)≤dY v:=by
 change dist (a7 v s).1 (a7 v t).1≤dY v;rw[dist_pi_le_iff (f6 v)];intro i
 have c:∀j:Fin (k+1),
   |(a7 v s).1 i-(v j).1 i|≤dY v:=by
  intro j;have heq:(a7 v s).1 i-(v j).1 i =∑r:Fin (k+1),s.1 r*((v r).1 i-(v j).1 i):=(by simp[a7,mul_sub,sum_sub_distrib,←sum_mul,s.2.2]);rw[heq]
  calc |∑r,s.1 r*((v r).1 i-(v j).1 i)|
       ≤ ∑r,|s.1 r*((v r).1 i-(v j).1 i)|:=Finset.abs_sum_le_sum_abs _ _
   _=∑r,s.1 r*|(v r).1 i-(v j).1 i| :=au rfl fun r _=>by rw[dV,co (s.2.1 r)]
   _≤∑r,s.1 r*dY v:=ft fun r _ =>aY
          (le_trans (by have:=dist_le_pi_dist (v r).1 (v j).1 i;rwa[fT] at this) (er v r j)) (s.2.1 r)
   _=dY v:=by rw[←sum_mul,s.2.2,one_mul]
 have heq:(a7 v s).1 i-(a7 v t).1 i =∑j:Fin (k+1),t.1 j*((a7 v s).1 i-(v j).1 i):=(by simp[a7,mul_sub,sum_sub_distrib,←sum_mul,t.2.2]);rw[fT,heq]
 calc |∑j,t.1 j*((a7 v s).1 i-(v j).1 i)|
   ≤ ∑j,t.1 j*|(a7 v s).1 i-(v j).1 i|:=by refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (au rfl fun j _=>?_));rw[dV,co (t.2.1 j)]
  _≤∑j,t.1 j*dY v :=ft fun j _=>aY (c j) (t.2.1 j)
  _=dY v:=by rw[←sum_mul,t.2.2,one_mul]
lemma ik (m:ℕ):∀ (k:ℕ) (v:Fin (k+1)->aD Rl (Fin (m+1)))
  (w:Fin (k+1)->aD Rl (Fin (m+1))),
  w∈(fu m k (ao v 1)).support ->
  ∀u:Fin (k+1),∃c:aD Rl (Fin (k+1)),w u=a7 v c
 | 0,v,w,hw,u=>by
  have:w=v:=by simpa[fu] using hw
  subst this;exact⟨bI u,by fin_cases u;ext i;simp[a7,bI]⟩
 | k+1,v,w,hw,u=>by
  have y:=iz (k:=k) (aS v)
  have A:∃l∈(fu m k (cD m k (ao v 1))).support,w=g7 (aS v) l:=by
    have e:=mem_support_iff.mp hw;simp only [fu,aL,one_smul,ee,lmapDomain_apply] at e
    by_contra q;apply e
    by_cases D:∃l,g7 (aS v) l=w
    · rcases D with⟨l,rfl⟩
      rw[Finsupp.mapDomain_apply y];exact notMem_support_iff.mp fun h=>q ⟨l,h,rfl⟩
    · rw[Finsupp.mapDomain,Finsupp.sum_apply];exact cA fun τ _=>ef fun h=>D ⟨τ,h.symm⟩
  rcases A with⟨l,B,rfl⟩
  refine Fin.cases ?_ (fun K=>?_) u
  · refine⟨⟨fun _=>1/((k:Rl)+2),fun _=>by positivity,?_⟩,?_⟩
    · have e:((k:Rl)+2)≠0:=(by positivity);rw[Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast;rw[show(k:Rl)+1+1=(k:Rl)+2 from by ring];exact mul_one_div_cancel e
    · ext i;change (aS v).1 i=∑j,(1/((k:Rl)+2))*(v j).1 i;dsimp [aS];rw[div_eq_inv_mul,mul_sum];refine au rfl fun j _=>by push_cast;ring
  · have o:∃r:Fin (k+2),l∈(fu m k (ao (v∘r.succAbove) 1)).support:=by
      simp only [cD,aL,one_smul,map_sum] at B
      by_contra q;refine mem_support_iff.mp B ?_;rw[Finsupp.finsetSum_apply];exact cA fun r _=>notMem_support_iff.mp fun h=>q ⟨r,h⟩
    rcases o with⟨r,H⟩
    obtain⟨G,F⟩:=ik m k (v∘r.succAbove) l H K;exact⟨(face k r) G,F.trans (ContinuousMap.ext_iff.mp (d6 v r) G).symm⟩
lemma jx (m:ℕ):∀ (k:ℕ) (v:Fin (k+1)->aD Rl (Fin (m+1)))
  (w:Fin (k+1)->aD Rl (Fin (m+1))),
  w∈(fu m k (ao v 1)).support ->
  dY w≤((k:Rl)/(k+1))*dY v
 | 0,v,w,hw=>by
  have:w=v:=by simpa[fu] using hw
  subst this;refine Finset.sup'_le _ _ ?_;rintro ⟨a,b⟩ _;fin_cases a;fin_cases b;simp
 | k+1,v,w,hw=>by
  have F:∃e∈(fu m k (cD m k (ao v 1))).support,w=g7 (aS v) e:=by
    have K:=iz (k:=k) (aS v);have B:=mem_support_iff.mp hw;simp only [fu,aL,one_smul,ee,lmapDomain_apply] at B
    by_contra A;apply B
    by_cases L:w∈Set.range (g7 (aS v))
    · rcases L with⟨e,rfl⟩
      rw[Finsupp.mapDomain_apply K];exact notMem_support_iff.mp fun h=>A ⟨e,h,rfl⟩
    · rw[Finsupp.mapDomain,Finsupp.sum_apply];exact cA fun τ _=>ef fun h=>L ⟨τ,h.symm⟩
  rcases F with⟨e,O,rfl⟩
  have u:∃r:Fin (k+2),e∈(fu m k (ao (v∘r.succAbove) 1)).support:=by
    simp only [cD,aL,one_smul,map_sum] at O
    by_contra A
    refine mem_support_iff.mp O ?_;rw[Finsupp.finsetSum_apply];exact cA fun r _=>notMem_support_iff.mp fun h=>A ⟨r,h⟩
  rcases u with⟨r,Y⟩
  have H:dY e≤((k:Rl)/(k+1))*dY v:=by
    refine le_trans (jx m k (v∘r.succAbove) e Y)
      (aY ?_ (by positivity))
    refine Finset.sup'_le _ _ fun p _=>er v _ _
  have hsub':dY e≤(((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v:=by refine le_trans H (fy ?_ (f6 v));have P:(0:Rl)<(k:Rl)+1:=(by positivity);have S:(0:Rl)<(k:Rl)+2:=(by positivity);have h1:(((k+1:ℕ):Rl)/((k+1:ℕ)+1))=((k:Rl)+1)/((k:Rl)+2):=(by push_cast;ring);rw[h1,div_le_div_iff₀ P S];nlinarith
  have o:∀x:aD Rl (Fin (m+1)),(∃c:aD Rl (Fin (k+2)),x=a7 v c) ->dist (aS v) x≤(((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v:=by
    rintro x ⟨c,rfl⟩
    change dist (aS v).1 (a7 v c).1≤_;rw[dist_pi_le_iff (cm (by positivity) (f6 v))];intro i
    have Q:∀j:Fin (k+2),|(aS v).1 i-(v j).1 i| ≤(((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v:=by
      intro j;have q:(0:Rl)<(k:Rl)+2:=(by positivity);have heq:(aS v).1 i-(v j).1 i =(∑l∈univ.erase j,((v l).1 i-(v j).1 i))/((k:Rl)+2):=by have G:∑l:Fin (k+2),((v l).1 i-(v j).1 i) =∑l∈univ.erase j,((v l).1 i-(v j).1 i):=(by rw[←gM _ _ (a5 j),sub_self,zero_add]);rw[←G,sum_sub_distrib];simp only [aS,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have B:((k:Rl)+2)≠0:=bG q;have y:((k+1+1:ℕ):Rl)=(k:Rl)+2:=(by push_cast;ring);rw[y];push_cast;field_simp;ring
      rw[heq,abs_div,ja q,div_le_iff₀ q]
      calc |∑l∈univ.erase j,((v l).1 i-(v j).1 i)|
          ≤ ∑l∈univ.erase j,|(v l).1 i-(v j).1 i|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑_l∈univ.erase j,dY v:=ft fun l _ =>
            le_trans (by have:=dist_le_pi_dist (v l).1 (v j).1 i;rwa[fT] at this) (er v l j)
       _=((k+1:ℕ):Rl)*dY v:=by simp[Finset.card_erase_of_mem (a5 j)]
       _=(((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v*((k:Rl)+2):=by push_cast;field_simp;ring
    have heq:(aS v).1 i-(a7 v c).1 i =∑j:Fin (k+2),c.1 j*((aS v).1 i-(v j).1 i):=(by simp[a7,mul_sub,sum_sub_distrib,←sum_mul,c.2.2]);rw[fT,heq]
    calc |∑j,c.1 j*((aS v).1 i-(v j).1 i)|
       ≤ ∑j,c.1 j*|(aS v).1 i-(v j).1 i|:=by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (le_of_eq (au rfl fun j _=>by rw[dV,co (c.2.1 j)]))
      _≤∑j,c.1 j*((((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v) :=ft fun j _=>aY (Q j) (c.2.1 j)
      _=(((k+1:ℕ):Rl)/((k+1:ℕ)+1))*dY v:=by rw[←sum_mul,c.2.2,one_mul]
  refine Finset.sup'_le _ _ ?_
  rintro ⟨a,b⟩ _
  refine Fin.cases ?_ (fun a'=>?_) a<;>refine Fin.cases ?_ (fun W=>?_) b
  · change dist (aS v) (aS v)≤_;rw[dist_self];exact cm (by positivity) (le_trans ix (er v 0 0))
  · obtain⟨Z,D⟩:=ik m k (v∘r.succAbove) e Y W;exact o (e W) ⟨(face k r) Z,D.trans (by rw[←d6];rfl)⟩
  · obtain⟨Z,D⟩:=ik m k (v∘r.succAbove) e Y a';rw[dist_comm];exact o (e a') ⟨(face k r) Z,D.trans (by rw[←d6];rfl)⟩
  · exact le_trans (er e a' W) hsub'
def sd {X:Type} [ai X] (k:ℕ):aA X k →ₗ[Z2] aA X k :=
 linearCombination (Z2) fun f =>ab f (c7 k k (fu k k (ao bI 1)))
def kK {X:Type} [ai X] (k:ℕ) :
  aA X k →ₗ[Z2] aA X (k+1) :=
 linearCombination (Z2) fun f =>ab f (c7 k (k+1) (e3 k k (ao bI 1)))
lemma kG {X:Type} [ai X] (k:ℕ) (z:aA X (k+1)) :
  aN (sd (k+1) z)=sd k (aN z):=by
 induction z using aV with
 | zero=>simp
 | add _ _ e c=>rw[map_add];simp only [map_add,e,c]
 | single f a =>
  rw[←bF f a];simp only [map_smul];congr 1;have o:sd (k+1) (ao f 1) =ab f (c7 (k+1) (k+1) (fu (k+1) (k+1) (ao bI 1))):=(by simp[sd]);rw[o];rw[bw,←jb,iY,de,map_sum];simp only [cD,sd,aL,one_smul,map_sum];refine au rfl fun r _=>?_
  have v:∀ (l:ℕ) (y:dT k l),ab (face k r) (c7 k l y) =c7 (k+1) l (lmapDomain (Z2) (Z2)
      (fun w=>(face k r)∘w) y):=by
   intro l y
   induction y using aV with
   | zero=>simp
   | add _ _ e c=>rw[map_add];simp only [map_add,e,c]
   | single w b =>
    simp only [c7,lmapDomain_apply,bA,b7];congr 1;ext t i;change ((face k r) (a7 w t)).1 i=∑a,t.1 a*((face k r) (w a)).1 i;simp_rw[face,coe_mk,aP,a7,coe_mk];simp_rw[mul_sum,mul_ite,mul_zero];rw[cg];exact au rfl fun b _=>by split_ifs<;>simp
  have hasd_nat:∀ (l:ℕ) (w:Fin (l+1)->aD Rl (Fin (k+1))),fu (k+1) l (ao ((face k r)∘w) 1) =lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u)
      (fu k l (ao w 1)):=by
   intro l
   induction l with
   | zero=>intro w;simp[fu]
   | succ D A =>
    intro w;have F:aS ((face k r)∘w)=(face k r) (aS w):=(by ext i;dsimp [aS];change (∑a,((face k r) (w a)).1 i)/_=(bQ r.succAbove (aS w)).1 i;simp_rw[face,coe_mk,aP];dsimp [aS];rw[cg,sum_div];exact au rfl fun b _=>by split_ifs<;>simp);simp only [fu,aL,one_smul,cD,map_sum,F];refine au rfl fun j _=>?_;have h:((face k r)∘w)∘j.succAbove=(face k r)∘(w∘j.succAbove):=rfl;rw[h,A (w∘j.succAbove)]
    induction (fu k D (ao (w∘j.succAbove) 1)) using aV with
    | zero=>simp
    | add _ _ e c=>simp only [map_add,e,c]
    | single u b =>
     simp only [ee,lmapDomain_apply,bA];congr 1;funext q;exact Fin.cases rfl (fun _=>rfl) q
  have B:bI∘r.succAbove=(face k r)∘bI:=by
   funext j;ext i;change (bI (r.succAbove j)).1 i=(bQ r.succAbove (bI j)).1 i;rw[aP];dsimp [bI]
   have:(∑x:Fin (k+1),if r.succAbove x=i then (if x=j then (1:Rl) else 0) else 0)=∑x:Fin (k+1),if x=j then (if i=r.succAbove j then (1:Rl) else 0) else 0:=au rfl fun x _=>by by_cases e:x=j;· {subst e;by_cases c:r.succAbove x=i;· {rw[bn c,bn rfl,bn rfl,bn c.symm]};· {rw[aR c,bn rfl,aR (Ne.symm c)]}};· {rw[aR e,aR e];split_ifs<;>rfl}
   rw[this,Finset.sum_ite_eq',bn (a5 j)]
  rw[B,hasd_nat k bI,←v k,←ci]
lemma kL {X:Type} [ai X] (k:ℕ) (z:aA X (k+1)) :
  aN (kK (k+1) z)+kK k (aN z)=z+sd (k+1) z:=by
 induction z using aV with
 | zero=>simp
 | add u w h e =>
  calc aN (kK (k+1) (u+w))+kK k (aN (_+_))
    = (aN (kK (k+1) u)+kK k (aN u))+(aN (kK (k+1) w)+kK k (aN w)):=by simp only [map_add];abel
   _=_:=by rw[h,e];simp only [map_add];abel
 | single f a =>
  rw[←bF f a];simp only [map_smul,←smul_add];congr 1
  have B:∀ (r:Fin (k+2)) (l:ℕ) (o:dT k l),ab (face k r) (c7 k l o) =c7 (k+1) l (lmapDomain (Z2) (Z2) (fun w=>(face k r)∘w) o):=by
   intro r l o
   induction o using aV with
   | zero=>simp
   | add _ _ h e=>rw[map_add];simp only [map_add,h,e]
   | single w b =>
    simp only [c7,lmapDomain_apply,bA,b7];congr 1;ext t i;change ((face k r) (a7 w t)).1 i=∑a,t.1 a*((face k r) (w a)).1 i;simp_rw[face,coe_mk,aP,a7,coe_mk];simp_rw[mul_sum,mul_ite,mul_zero];rw[cg];exact au rfl fun b _=>by split_ifs<;>simp
  have hasd_nat:∀ (r:Fin (k+2)) (l:ℕ) (w:Fin (l+1)->aD Rl (Fin (k+1))),fu (k+1) l (ao ((face k r)∘w) 1) =lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u)
         (fu k l (ao w 1)):=by
   intro r l;induction l with
   | zero=>intro w;simp[fu]
   | succ y v =>
    intro w;have F:aS ((face k r)∘w)=(face k r) (aS w):=(by ext i;dsimp [aS];change (∑a,((face k r) (w a)).1 i)/_=(bQ r.succAbove (aS w)).1 i;simp_rw[face,coe_mk,aP];dsimp [aS];rw[cg,sum_div];exact au rfl fun b _=>by split_ifs<;>simp);simp only [fu,aL,one_smul,cD,map_sum,F];refine au rfl fun j _=>?_;rw[show((face k r)∘w)∘j.succAbove=(face k r)∘(w∘j.succAbove) from rfl,v (w∘j.succAbove)]
    induction (fu k y (ao (w∘j.succAbove) 1)) using aV with
    | zero=>simp
    | add _ _ h e=>simp only [map_add,h,e]
    | single u b =>
        simp only [ee,lmapDomain_apply,bA];congr 1;funext q;exact Fin.cases rfl (fun _=>rfl) q
  have hasdH_nat:∀ (r:Fin (k+2)) (l:ℕ) (w:Fin (l+1)->aD Rl (Fin (k+1))),e3 (k+1) l (ao ((face k r)∘w) 1) =lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u)
         (e3 k l (ao w 1)):=by
   intro r l;induction l with
   | zero=>intro w;simp[e3]
   | succ y v =>
    intro w;have F:aS ((face k r)∘w)=(face k r) (aS w):=by ext i;dsimp [aS];change (∑a,((face k r) (w a)).1 i)/_=(bQ r.succAbove (aS w)).1 i;simp_rw[face,coe_mk,aP];dsimp [aS];rw[cg,sum_div];exact au rfl fun b _=>by split_ifs<;>simp
    have c:∀o:dT k (y+1),ee ((face k r) (aS w))
          (lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u) o) =
         lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u)
          (ee (aS w) o):=by
        intro o;induction o using aV with
        | zero=>simp
        | add _ _ h e=>simp only [map_add,h,e]
        | single u b =>
         simp only [ee,lmapDomain_apply,bA];congr 1;funext q;exact Fin.cases rfl (fun _=>rfl) q
    simp only [e3,aL,one_smul,F,map_add,hasd_nat,cD,map_sum]
    rw[show ∑j:Fin (y+2),ee ((face k r) (aS w))
           ((e3 (k+1) y) (ao (((face k r)∘w)∘j.succAbove) 1)) =
         ∑j:Fin (y+2),lmapDomain (Z2) (Z2) (fun u=>(face k r)∘u)
           (ee (aS w) ((e3 k y) (ao (w∘j.succAbove) 1))) from
        au rfl fun j _=>by
         rw[show((face k r)∘w)∘j.succAbove=(face k r)∘(w∘j.succAbove) from rfl,v,c]]
    rw[←c,←c];simp
  have e:kK k (aN (ao f 1)) =ab f (c7 (k+1) (k+1)
        (e3 (k+1) k (cD (k+1) k (ao bI 1)))):=by
   simp only [de,map_sum,kK,aL,one_smul,cD,map_sum];refine au rfl fun r _=>?_
   have D:bI∘r.succAbove=(face k r)∘bI:=by
    funext j;ext i;change (bI (r.succAbove j)).1 i=(bQ r.succAbove (bI j)).1 i;rw[aP];dsimp [bI]
    have:(∑x:Fin (k+1),if r.succAbove x=i then (if x=j then (1:Rl) else 0) else 0)=∑x:Fin (k+1),if x=j then (if i=r.succAbove j then (1:Rl) else 0) else 0:=au rfl fun x _=>by by_cases h:x=j;· {subst h;by_cases e:r.succAbove x=i;· {rw[bn e,bn rfl,bn rfl,bn e.symm]};· {rw[aR e,bn rfl,aR (Ne.symm e)]}};· {rw[aR h,aR h];split_ifs<;>rfl}
    rw[this,Finset.sum_ite_eq',bn (a5 j)]
   rw[D,hasdH_nat r k bI,←B r (k+1),←ci]
  rw[e];simp only [kK,aL,one_smul,bw,←jb];rw[←map_add,←map_add,j6,map_add,map_add];have A:ab f (c7 (k+1) (k+1) (ao bI 1))=ao f 1:=(by rw[c7,lmapDomain_apply,bA,b7,gx,ContinuousMap.comp_id]);rw[A];simp only [sd,aL,one_smul]
lemma jc {X:Type} [ai X] {k:ℕ} :
  ∀ (r:ℕ) {z:aA X (k+1)},aN z=0->ax z (((sd (k+1))^[r]) z)
 | 0,_,_=>ax.refl _
 | r+1,z,c=>by
  have e:ax z (sd (k+1) z):=⟨kK (k+1) z,by
   have:=kL k z;rw[c,map_zero,add_zero] at this;exact this⟩
  have hz':aN (sd (k+1) z)=0:=(by rw[kG,c,map_zero]);exact e.trans (jc r hz')
lemma jq {X:Type} [ai X] (k:ℕ) :
  ∀ (r:ℕ) (z:aA X (k+1)),aN (((sd (k+1))^[r]) z)=((sd k)^[r]) (aN z)
 | 0,_=>rfl
 | r+1,z=>by simp[Function.iterate_succ_apply,kG,jq k r]
lemma g9 {m k:ℕ} :
  ∀ (r:ℕ) (v w:Fin (k+1)->aD Rl (Fin (m+1))),w∈(((fu m k)^[r]) (ao v 1)).support ->dY w≤((k:Rl)/(k+1))^r*dY v
 | 0,v,w,hw=>by
  have:w=v:=by simpa using hw
  subst this;simp
 | r+1,v,w,hw=>by
  rw[Function.iterate_succ_apply'] at hw
  have i:∃u∈(((fu m k)^[r]) (ao v 1)).support,w∈(fu m k (ao u 1)).support:=by
   set z:=((fu m k)^[r]) (ao v 1)
   by_contra e
   refine mem_support_iff.mp hw ?_
   have:fu m k z=∑u∈z.support,z u•fu m k (ao u 1):=by
    conv_lhs=>rw[←Finsupp.sum_single z]
    simp only [Finsupp.sum,map_sum];refine au rfl fun x _=>by rw[←map_smul,bF]
   rw[this,Finsupp.finsetSum_apply]
   exact cA fun u j=>by
    simp[notMem_support_iff.mp fun h=>e ⟨u,j,h⟩]
  rcases i with⟨u,j,c⟩
  calc dY w≤((k:Rl)/(k+1))*dY u:=jx m k u w c
   _≤((k:Rl)/(k+1))*(((k:Rl)/(k+1))^r*dY v) :=aY (g9 r v u j) (by positivity)
   _=((k:Rl)/(k+1))^(r+1)*dY v:=by rw[pow_succ'];ring
lemma fU {X:Type} [ai X] (k:ℕ) :
  ∀ (r:ℕ) (f:bX X k),((sd k)^[r]) (ao f 1) =ab f (c7 k k (((fu k k)^[r]) (ao bI 1)))
 | 0,f=>by simp[c7,b7,gx]
 | r+1,f=>by
  rw[Function.iterate_succ_apply',fU k r f,Function.iterate_succ_apply']
  induction (((fu k k)^[r]) (ao bI 1)) using aV with
  | zero=>simp
  | add _ _ e h=>rw[map_add];simp only [map_add,e,h]
  | single w a =>
   rw[←bF w a];simp only [map_smul];congr 1;simp only [c7,lmapDomain_apply,bA,b7,sd,aL,one_smul]
   have c:∀ (l:ℕ) (o:dT k l),ab (a7 w) (c7 k l o) =c7 k l (lmapDomain (Z2) (Z2) (fun u=>a7 w∘u) o):=by
    intro l o
    induction o using aV with
    | zero=>simp
    | add _ _ e h=>rw[map_add];simp only [map_add,e,h]
    | single u b =>
     simp only [c7,lmapDomain_apply,bA,b7];congr 1;ext t i;change (∑q,(∑j,t.1 j*(u j).1 q)*(w q).1 i)=∑j,t.1 j*(∑q,(u j).1 q*(w q).1 i);simp_rw[mul_sum,sum_mul];rw[cg];exact au rfl fun j _=>au rfl fun q _=>by ring
   have hasd:∀ (l:ℕ) (u:Fin (l+1)->aD Rl (Fin (k+1))),fu k l (ao (a7 w∘u) 1) =lmapDomain (Z2) (Z2) (fun q=>a7 w∘q)
       (fu k l (ao u 1)):=by
    intro l;induction l with
    | zero=>intro u;simp[fu]
    | succ A v =>
     intro u;have B:aS (a7 w∘u)=a7 w (aS u):=by ext i;let D:Rl:=((A+1:ℕ):Rl)+1;change (∑j,(∑q,(u j).1 q*(w q).1 i))/D=∑q,((∑j,(u j).1 q)/D)*(w q).1 i;rw[cg];refine(sum_div _ _ _).trans (au rfl fun q _=>by rw[←sum_mul,div_mul_eq_mul_div])
     simp only [fu,aL,one_smul,cD,map_sum,B];refine au rfl fun j _=>?_;rw[show(a7 w∘u)∘j.succAbove=a7 w∘(u∘j.succAbove) from rfl,v]
     induction (fu k A (ao (u∘j.succAbove) 1)) using aV with
     | zero=>simp
     | add _ _ e h=>simp only [map_add,e,h]
     | single q b =>
      simp only [ee,lmapDomain_apply,bA];congr 1;funext p;exact Fin.cases rfl (fun _=>rfl) p
   have y:a7 w∘bI=w:=(by funext j;ext i;simp[a7,bI]);rw[ci];change ab f (ab (a7 w) (c7 k k _))=ab f (c7 k k _);rw[c,←hasd,y]
lemma iD {X:Type} [ai X] {k:ℕ}
  {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (W:∀x:X,x∈U∨x∈V)
  (z:aA X k) :
  ∃r:ℕ,∀g∈(((sd k)^[r]) z).support,Set.range g⊆U∨Set.range g⊆V:=by
 have j:∀f:bX X k,∃R:ℕ,∀r≥R,∀g∈(((sd k)^[r]) (ao f 1)).support,Set.range g⊆U∨Set.range g⊆V:=by
  intro f
  have i:∃ δ>(0:Rl),∀s:aD Rl (Fin (k+1)),ball s δ⊆f ⁻¹' U∨ball s δ⊆f ⁻¹' V:=by
    have v:∀s:aD Rl (Fin (k+1)),∃ δ>(0:Rl),ball s (2*δ)⊆f ⁻¹' U∨ball s (2*δ)⊆f ⁻¹' V:=by
     intro s;rcases W (f s) with a0|a2
     · obtain⟨ε,hε,hb⟩:=Metric.isOpen_iff.mp (hU.preimage f.continuous) s a0;exact⟨ε/2,half_pos hε,ce (by rwa[f3 _ two_ne_zero])⟩
     · obtain⟨ε,hε,hb⟩:=Metric.isOpen_iff.mp (hV.preimage f.continuous) s a2;exact⟨ε/2,half_pos hε,cy (by rwa[f3 _ two_ne_zero])⟩
    choose δ hδpos hδsub using v
    obtain⟨F,hF⟩:=isCompact_univ.elim_finite_subcover (fun s=>ball s (δ s))
     (fun s=>Metric.isOpen_ball) (fun s _=>Set.mem_iUnion.mpr ⟨s,Metric.mem_ball_self (hδpos s)⟩)
    have e:F.Nonempty:=by
     by_contra he
     have:(bI 0:aD Rl (Fin (k+1)))∈(∅:Set _):=by simpa[Finset.not_nonempty_iff_eq_empty.mp he] using hF (Set.mem_univ (bI 0))
     exact this
    refine⟨F.inf' e δ,(Finset.lt_inf'_iff e).mpr fun s _=>hδpos s,fun s=>?_⟩;have u:=hF (Set.mem_univ s);simp only [Set.mem_iUnion] at u;obtain⟨c,B,o⟩:=u;have a3:F.inf' e δ≤δ c:=Finset.inf'_le δ B
    have l:ball s (F.inf' e δ)⊆ball c (2*δ c):=fun t ht =>mem_ball.mpr (by
       have h1:dist t s< F.inf' e δ:=mem_ball.mp ht;have h2:dist s c<δ c:=mem_ball.mp o;have h3:dist t c≤dist t s+dist s c:=dist_triangle t s c;linarith)
    exact(hδsub c).imp (fun h=>Set.Subset.trans l h) (fun h=>Set.Subset.trans l h)
  obtain⟨δ,hδ,O⟩:=i;have Q:(k:Rl)/(k+1)<1:=(div_lt_one (by positivity)).mpr (by linarith);have G:Tendsto (fun r:ℕ=>((k:Rl)/(k+1))^r *dY (bI:Fin (k+1)->aD Rl (Fin (k+1)))) atTop (nhds 0):=(by simpa using(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) Q).mul_const _);obtain⟨R,hR⟩:=Metric.tendsto_atTop.mp G δ hδ;refine⟨R,fun r hr g Y=>?_⟩;rw[fU] at Y
  have S:∃w∈(((fu k k)^[r]) (ao bI 1)).support,g=f.comp (a7 w):=by
    set A:=((fu k k)^[r]) (ao bI 1)
    by_contra H
    refine mem_support_iff.mp Y ?_
    have:ab f (c7 k k A) =∑w∈A.support,A w•ao (f.comp (a7 w)) 1:=by
     conv_lhs=>rw[←Finsupp.sum_single A]
     simp only [Finsupp.sum,map_sum];refine au rfl fun x _=>by rw[←bF x (A x),map_smul,map_smul];simp[c7,b7]
    rw[this,Finsupp.finsetSum_apply]
    exact cA fun w hw=>by
     rw[Finsupp.smul_apply,ef (fun h=>H ⟨w,hw,h⟩),smul_zero]
  rcases S with⟨w,hw,rfl⟩
  have D:dY w<δ:=by
    refine eg (g9 r bI w hw) ?_
    have:=hR r hr
    rw[fT,sub_zero,co (cm (by positivity) (f6 _))] at this;exact this
  have q:Set.range (a7 w)⊆ball (a7 w (bI 0)) δ:=by
    rintro _ ⟨t,rfl⟩
    exact mem_ball.mpr (eg (gV w t (bI 0)) D)
  rcases O (a7 w (bI 0)) with h1|h2
  · left;intro y hy;rcases hy with⟨t,rfl⟩;exact h1 (q ⟨t,rfl⟩)
  · right;intro y hy;rcases hy with⟨t,rfl⟩;exact h2 (q ⟨t,rfl⟩)
 choose R hR using j
 refine⟨z.support.sup R,fun g Y=>?_⟩
 have P:((sd k)^[z.support.sup R]) z =∑f∈z.support,z f•((sd k)^[z.support.sup R]) (ao f 1):=by
  let L:aA X k →ₗ[Z2] aA X k:=(sd k:Module.End (Z2) (aA X k))^(z.support.sup R);have a1:∀w:aA X k,((sd k)^[z.support.sup R]) w=L w:=fun w=>(Module.End.pow_apply (sd k) (z.support.sup R) w).symm;simp_rw[a1];conv_lhs=>rw[←Finsupp.sum_single z]
  simp only [Finsupp.sum,map_sum];refine au rfl fun x _=>by rw[←map_smul,bF]
 have Z:∃f∈z.support,g∈(((sd k)^[z.support.sup R]) (ao f 1)).support:=by
  by_contra H
  refine mem_support_iff.mp Y ?_;rw[P,Finsupp.finsetSum_apply]
  exact cA fun f hf=>by
    simp[notMem_support_iff.mp fun h=>H ⟨f,hf,h⟩]
 rcases Z with⟨f,hf,av⟩
 exact hR f (z.support.sup R) (Finset.le_sup hf) g av
def g5 {X:Type} [ai X] {k:ℕ} (S:Set X)
  (z:aA X k) (c:∀g∈z.support,Set.range g⊆S):aA S k :=
 z.support.attach.sum fun g =>ao (⟨fun t=>⟨g.1 t,c g.1 g.2 ⟨t,rfl⟩⟩,g.1.continuous.subtype_mk _⟩) (z g.1)
def aj {X:Type} [ai X] (S:Set X):C(S,X) :=
 ⟨bZ,ac⟩
lemma dC {X:Type} [ai X] {k:ℕ} (S:Set X)
  (z:aA X k) (c:∀g∈z.support,Set.range g⊆S) :
  ab (aj S) (g5 S z c)=z:=by
 simp only [g5,map_sum,b7]
 have:∀g:{g // g∈z.support},
   (aj S).comp ⟨fun t=>⟨g.1 t,c g.1 g.2 ⟨t,rfl⟩⟩,g.1.continuous.subtype_mk _⟩=g.1 :=
  fun _=>by ext;rfl
 simp_rw[this];rw[Finset.sum_attach z.support (fun g=>ao g (z g))];exact Finsupp.sum_single z
lemma iO {X:Type} [ai X] {k:ℕ} {S:Set X}
  {z:aA X (k+1)} (l:∀g∈z.support,Set.range g⊆S) :
  ∀h∈(aN z).support,Set.range h⊆S:=by
 intro h q
 have e:∃g∈z.support,∃i:Fin (k+2),g.comp (face k i)=h:=by
  by_contra c
  refine mem_support_iff.mp q ?_
  have:aN z=∑g∈z.support,z g•aN (ao g 1):=by
   conv_lhs=>rw[←Finsupp.sum_single z]
   simp only [Finsupp.sum,map_sum];refine au rfl fun x _=>by rw[←map_smul,bF]
  rw[this,Finsupp.finsetSum_apply];refine cA fun g j=>?_;simp only [Finsupp.smul_apply,de,Finsupp.finsetSum_apply];rw[cA fun i _=>ef fun o=>c ⟨g,j,i,o.symm⟩,smul_zero]
 rcases e with⟨g,j,i,rfl⟩
 intro y u;rcases u with⟨t,rfl⟩;exact l g j ⟨face k i t,rfl⟩
lemma jA {X:Type} [ai X] {k:ℕ}
   {U V:Set X} (Q:IsOpen U) (P:IsOpen V) (l:∀x:X,x∈U∨x∈V)
   {z:aA X (k+1)} (H:aN z=0) :
   ∃ (F:aA U (k+1)) (D:aA V (k+1)) (d:aA (U∩V:Set X) k),ax z (ab (aj U) F+ab (aj V) D) ∧ab (aj (U∩V:Set X)) d=aN (ab (aj U) F) ∧ab (aj (U∩V:Set X)) d=aN (ab (aj V) D):=by
 classical
 obtain⟨r,O⟩:=iD Q P l z;set z':=((sd (k+1))^[r]) z;have hz':aN z'=0:=(by rw[jq,H];rw[←Module.End.pow_apply (sd k) r 0];exact map_zero _);let v:bX X (k+1)->Prop:=fun g=>Set.range g⊆U;let i:aA X (k+1):=(z'.support.filter v).sum fun g=>ao g (z' g);let w:aA X (k+1):=(z'.support.filter fun g=>¬v g).sum fun g=>ao g (z' g);have e:i+w=z':=by rw[Finset.sum_filter_add_sum_filter_not];exact Finsupp.sum_single z'
 have o:∀g∈i.support,Set.range g⊆U:=by
   intro g B
   by_cases u:g∈z'.support.filter v
   · exact(mem_filter.mp u).2
   · exfalso;refine mem_support_iff.mp B ?_;rw[Finsupp.finsetSum_apply];exact cA fun f A=>ef fun y=>u (y ▸ A)
 have q:∀g∈w.support,Set.range g⊆V:=by
   intro g B
   by_cases u:g∈z'.support.filter (fun g=>¬v g)
   · have G:=mem_filter.mp u;exact(O g G.1).resolve_left G.2
   · exfalso;refine mem_support_iff.mp B ?_;rw[Finsupp.finsetSum_apply];exact cA fun f A=>ef fun y=>u (y ▸ A)
 have c:aN i=aN w :=g3 (by rw[←map_add,e,hz'])
 have j:∀h∈(aN i).support,Set.range h⊆U∩V:=fun h K x L =>
   ⟨iO o h K L,iO q h (c ▸ K) L⟩
 refine⟨g5 U i o,g5 V w q,g5 (U∩V:Set X) (aN i) j,?_,?_,?_⟩
 · rw[dC,dC,e];exact jc r H
 · rw[dC,dC]
 · rw[dC,dC,c]
def gE {X:Type} [ai X]:aA X 0 →ₗ[Z2] Z2 :=
 linearCombination (Z2) fun _=>1
lemma aug0_bdry {X:Type} [ai X] (z:aA X 1):gE (aN z)=0:=by
 induction z using aV with
 | zero=>simp
 | add _ _ c e=>simp only [map_add,c,e,add_zero]
 | single f a =>
  rw[←bF f a,map_smul,map_smul];simp[de,gE,sum_univ_two,dG]
lemma eQ {X:Type} [ai X] (l:a9 X)
  {d:aA X 0} (F:gE d=0):∃w:aA X 1,aN w=d:=by
 obtain⟨c⟩:=l.nonempty;let o:bX X 0:=a8 _ c
 have y:∀g:bX X 0,∃w:aA X 1,aN w=ao g 1+ao o 1:=by
  intro g;obtain⟨γ,hγ0,hγ1⟩:=l.joined c (g (bI 0))
  let e:bX X 1 :=
   ⟨fun t=>γ ⟨t.1 0,t.2.1 0,by
     have G:t.1 0+t.1 1=1:=(by simpa[sum_univ_two] using t.2.2);linarith[t.2.1 1]⟩,
    γ.continuous.comp (ae ((af 0).comp ac) _)⟩
  refine⟨ao e 1,?_⟩;rw[de,sum_univ_two];have u:e.comp (face 0 0)=o:=by ext t;have B:((face 0 0) t).1 0=0:=(by simp[face,aP]);change γ ⟨((face 0 0) t).1 0,_⟩=c;simp_rw[B];exact hγ0
  have q:e.comp (face 0 1)=g:=by
   ext t;have A:t=bI 0:=by ext i;fin_cases i;have h:=t.2.2;rw[sum_univ_one] at h;exact h
   have D:((face 0 1) t).1 0=1:=(by rw[A];simp[face,aP,bI]);change γ ⟨((face 0 1) t).1 0,_⟩=g t;simp_rw[D];exact hγ1.trans (am g A.symm)
  rw[u,q,add_comm]
 choose W hW using y
 refine⟨d.support.sum fun g=>d g•W g,?_⟩;simp_rw[map_sum,map_smul,hW,smul_add,sum_add_distrib,←Finset.sum_smul,bF];have j:∑g∈d.support,d g=0:=(by simpa[gE,Finsupp.linearCombination_apply,Finsupp.sum] using F);have v:(∑g∈d.support,ao g (d g))=d:=Finsupp.sum_single d;rw[v,j,Finsupp.single_zero,add_zero]
lemma mv_H1_zero {X:Type} [ai X] {U V:Set X}
  (S:IsOpen U) (P:IsOpen V) (o:∀x:X,x∈U∨x∈V)
  (G:IsPathConnected (U∩V))
  (H:∀z:aA U 1,aN z=0->ax z 0)
  (K:∀z:aA V 1,aN z=0->ax z 0)
  {z:aA X 1} (Q:aN z=0):ax z 0:=by
 have D:a9 (U∩V:Set X):=isPathConnected_iff_pathConnectedSpace.mp G;obtain⟨A,u,d,j,q,F⟩:=jA S P o Q
 have l:gE d=0:=by
  have B:∀c:aA (U∩V:Set X) 0,gE (ab (aj (U∩V:Set X)) c)=gE c:=by
   intro c;induction c using aV with
   | zero=>simp
   | add _ _ a b=>simp only [map_add,a,b]
   | single _ _=>simp[b7,gE]
  rw[←B d,q,aug0_bdry]
 obtain⟨w,L⟩:=eQ D l;let y:C((U∩V:Set X),U):=⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩;let v:C((U∩V:Set X),V):=⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩
 have hzU':aN (A+ab y w)=0:=by
  have e:b8 (ab (aj U):aA U 0 →ₗ[Z2] aA X 0) :=
   dx fun a b h=>by ext t;exact am (fun f:bX X 0=>f t) h
  apply e;rw[map_zero,map_add,map_add,←bw,←bw,←ci,show(aj U).comp y=aj (U∩V:Set X) from rfl,bw (aj (U∩V:Set X)) w,L,q,aB]
 have hzV':aN (u+ab v w)=0:=by
  have e:b8 (ab (aj V):aA V 0 →ₗ[Z2] aA X 0) :=
   dx fun a b h=>by ext t;exact am (fun f:bX X 0=>f t) h
  apply e;rw[map_zero,map_add,map_add,←bw,←bw,←ci,show(aj V).comp v=aj (U∩V:Set X) from rfl,bw (aj (U∩V:Set X)) w,L,F,aB]
 have i:ab (aj U) A+ab (aj V) u =ab (aj U) (A+ab y w)+ab (aj V) (u+ab v w):=by
  simp only [map_add,←ci,show(aj U).comp y=aj (U∩V:Set X) from rfl,show(aj V).comp v=aj (U∩V:Set X) from rfl]
  calc _=ab (aj U) A+ab (aj V) u +
    (ab (aj (U∩V:Set X)) w+ab (aj (U∩V:Set X)) w):=by rw[aB,add_zero]
   _=_:=by abel
 rw[i] at j;refine j.trans ?_;have B:=(H _ hzU').map (aj U);have O:=(K _ hzV').map (aj V);simp only [map_zero] at B O;simpa using B.add O
lemma mv_H2_surj {X:Type} [ai X] {U V:Set X}
   (W:IsOpen U) (O:IsOpen V) (A:∀x:X,x∈U∨x∈V)
   (o:∀d:aA (U∩V:Set X) 1,aN d=0->ax d 0)
   (v:∀y:aA V 2,aN y=0 -> ∃s:aA (U∩V:Set X) 2,aN s=0 ∧ax y (ab ⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩ s))
   {z:aA X 2} (S:aN z=0) :
   ∃j:aA U 2,aN j=0∧ax z (ab (aj U) j):=by
 obtain⟨j,q,d,l,B,G⟩:=jA W O A S
 have Q:aN d=0:=by
   have c:b8
     (ab (aj (U∩V:Set X)):aA (U∩V:Set X) 0 →ₗ[Z2] aA X 0) :=
    dx fun a b h=>by ext t;exact am (fun f:bX X 0=>f t) h
   apply c;rw[map_zero,←bw,B,bdry_bdry]
 obtain⟨w,L⟩:=o d Q;rw[add_zero] at L;let u:C((U∩V:Set X),U):=⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩;let i:C((U∩V:Set X),V):=⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩
 have hzU':aN (j+ab u w)=0:=by
   have c:b8 (ab (aj U):aA U 1 →ₗ[Z2] aA X 1) :=
    dx fun a b h=>by ext t;exact am (fun f:bX X 1=>f t) h
   apply c;rw[map_zero,map_add,map_add,←bw,←bw,←ci,show(aj U).comp u=aj (U∩V:Set X) from rfl,bw (aj (U∩V:Set X)) w,L,B,aB]
 have hzV':aN (q+ab i w)=0:=by
   have c:b8 (ab (aj V):aA V 1 →ₗ[Z2] aA X 1) :=
    dx fun a b h=>by ext t;exact am (fun f:bX X 1=>f t) h
   apply c;rw[map_zero,map_add,map_add,←bw,←bw,←ci,show(aj V).comp i=aj (U∩V:Set X) from rfl,bw (aj (U∩V:Set X)) w,L,G,aB]
 obtain⟨s,P,K⟩:=v (q+ab i w) hzV';refine⟨j+ab u (w+s),?_,?_⟩
 · rw[map_add,map_add,map_add,←add_assoc,←map_add aN,hzU',bw,P,map_zero,add_zero]
 · have e:ab (aj U) j+ab (aj V) q =ab (aj U) (j+ab u (w+s)) +ab (aj V) (q+ab i w+ab i s):=by
    simp only [map_add,←ci,show(aj U).comp u=aj (U∩V:Set X) from rfl,show(aj V).comp i=aj (U∩V:Set X) from rfl];set a:=ab (aj U) j;set b:=ab (aj V) q;set F:=ab (aj (U∩V:Set X)) w;set D:=ab (aj (U∩V:Set X)) s
    calc a+b=a+b+(F+F)+(D+D):=by
          rw[aB,aB,add_zero,add_zero]
     _=(a+(F+D))+(b+F+D):=by abel
   rw[e] at l
   have H:ax (q+ab i w+ab i s) 0:=by
    have:=K.add (ax.refl (ab i s))
    rwa[aB] at this
   have hV0':=H.map (aj V);rw[map_zero] at hV0';refine l.trans ?_;simpa using(ax.refl (ab (aj U) (j+ab u (w+s)))).add hV0'
end P3
namespace kW
open P3 kV
lemma cc (n:ℕ) (i:Fin (n+2)) (t:aD Rl (Fin (n+1))) (a:Fin (n+2)) :
  ((face n i) t).1 a=∑x:Fin (n+1),if i.succAbove x=a then t.1 x else 0:=by
 simp[face,stdSimplex.map,FunOnFinite.linearMap_apply_apply,Finset.sum_filter];rfl
structure dK where
  bdry_bdry:∀ {X:Type} [ai X] {n:ℕ} (z:aA X (n+2)),
    aN (aN z)=0
  be:∀ {X Y:Type} [ai X] [ai Y] {n:ℕ}
    (f:C(X,Y)) (z:aA X (n+1)),aN (ab f z)=ab f (aN z)
  aI:∀ {X Y Z:Type} [ai X] [ai Y] [ai Z]
    {n:ℕ} (g:C(Y,Z)) (f:C(X,Y)) (z:aA X n),
    ab (g.comp f) z=ab g (ab f z)
  e6:∀ {X:Type} [ai X] {n:ℕ} (z:aA X n),
    ab (bt X) z=z
  aug0_bdry:∀ {X:Type} [ai X] (z:aA X 1),gE (aN z)=0
  iS:∀ {X Y:Type} [ai X] [ai Y]
    (f:C(X,Y)) (z:aA X 0),gE (ab f z)=gE z
  h8:∀ {X Y:Type} [ai X] [ai Y] {n:ℕ}
    (H:C(X×UI,Y)) {z:aA X (n+1)},aN z=0 ->
    ax (ab ⟨fun x=>H (x,0),H.continuous.comp (aG ag)⟩ z)
          (ab ⟨fun x=>H (x,1),H.continuous.comp (aG ag)⟩ z)
  dO:∀ {X:Type} [ai X] (x₀:X) (H:C(X×UI,X)),
    (∀x,H (x,0)=x)->(∀x,H (x,1)=x₀) ->
    (∀z:aA X 1,aN z=0->ax z 0)∧(∀z:aA X 2,aN z=0->ax z 0)
  h7:∀ {X:Type} [ai X] {k:ℕ} {U V:Set X},
    IsOpen U->IsOpen V->(∀x:X,x∈U∨x∈V) ->
    ∀z:aA X (k+1),aN z=0 ->
    ∃ (zU:aA U (k+1)) (zV:aA V (k+1)) (d:aA (U∩V:Set X) k),ax z (ab (aj U) zU+ab (aj V) zV) ∧ab (aj (U∩V:Set X)) d=aN (ab (aj U) zU) ∧ab (aj (U∩V:Set X)) d=aN (ab (aj V) zV)
  iu:∀ {X:Type} [ai X] [a9 X]
    (d:aA X 0),gE d=0-> ∃w:aA X 1,aN w=d
  mv_H1:∀ {X:Type} [ai X] {U V:Set X},
    IsOpen U->IsOpen V->(∀x:X,x∈U∨x∈V)->IsPathConnected (U∩V) ->
    (∀z:aA U 1,aN z=0->ax z 0) ->
    (∀z:aA V 1,aN z=0->ax z 0) ->
    ∀z:aA X 1,aN z=0->ax z 0
  mv_H2:∀ {X:Type} [ai X] {U V:Set X},
    IsOpen U->IsOpen V->(∀x:X,x∈U∨x∈V) ->
    (∀d:aA (U∩V:Set X) 1,aN d=0->ax d 0) ->
    (∀y:aA V 2,aN y=0-> ∃s:aA (U∩V:Set X) 2,aN s=0 ∧ax y (ab ⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩ s)) ->
    ∀z:aA X 2,aN z=0 ->
    ∃u:aA U 2,aN u=0∧ax z (ab (aj U) u)
lemma ax.map (O:dK) {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (f:C(X,Y)) {a b:aA X n} (h:ax a b):ax (ab f a) (ab f b):=by
 rcases h with⟨w,c⟩
 exact⟨ab f w,by rw[O.be,c,map_add]⟩
lemma ev {X:Type} [ai X] {n:ℕ} {a b:aA X n}
  (h:ax (a+b) 0):ax a b:=by
 rcases h with⟨w,c⟩;exact⟨w,by rwa[add_zero] at c⟩
lemma d4 {X:Type} [ai X] (U:Set X) (n:ℕ) :
  b8 (ab (aj U):aA U n →ₗ[Z2] aA X n) :=
 dx fun a b h=>by
  ext t;exact am (fun f:bX X n=>f t) h
structure iZ (X Y:Type) [ai X] [ai Y] where
  toFun:C(X,Y)
  invFun:C(Y,X)
  aU:C(X×UI,X)
  cC:∀x,aU (x,0)=x
  c4:∀x,aU (x,1)=invFun (toFun x)
lemma iZ.homol_inv_to (O:dK) {X Y:Type} [ai X] [ai Y]
  {n:ℕ} (e:iZ X Y) {z:aA X (n+1)} (h:aN z=0) :
  ax z (ab e.invFun (ab e.toFun z)):=by
 have c:=O.h8 e.aU h
 have j:(⟨fun x=>e.aU (x,0),e.aU.continuous.comp (aG ag)⟩:C(X,X)) =
   bt X:=by ext x;exact e.cC x
 have i:(⟨fun x=>e.aU (x,1),e.aU.continuous.comp (aG ag)⟩:C(X,X)) =
   e.invFun.comp e.toFun:=by ext x;exact e.c4 x
 rw[j,O.e6,i,O.aI] at c;exact c
lemma gb {m:ℕ} {v:Fin (m+1)->Rl} (c:0<∑i,v i^2) :
  ∑i,(v i/√(∑j,v j^2))^2=1:=by
 simp_rw[fG,←sum_div,sq_sqrt (aT c),dl (bG c)]
lemma cB (m:ℕ) (k:Fin (m+1)) (h:Rl) (v:h^2=1) :
   let U:Set (aK m) := {u|h*u.1 k>-1/2}
   ∃ (D:U) (H:C(U×UI,U)),(∀x,H (x,0)=x)∧(∀x,H (x,1)=D):=by
 intro U;let c:aK m:=⟨fun i=>if i=k then h else 0,by simp[v]⟩;have w:c∈U:=(by change h*(if k=k then h else 0)>-1/2;simp[←sq,v];norm_num);let e:U×UI->Fin (m+1)->Rl:=fun p i =>(1-(p.2:Rl))*p.1.1.1 i+(p.2:Rl)*c.1 i
 have o:∀p:U×UI,0<∑i,e p i^2:=fun⟨⟨u,hu⟩,s⟩=>by
   change h*u.1 k>-1/2 at hu;have A:∑i,u.1 i*c.1 i=h*u.1 k:=by simp[c,mul_comm]
   have B:∑i,e (⟨u,hu⟩,s) i^2 =(1-(s:Rl))^2+(s:Rl)^2+2*(1-(s:Rl))*(s:Rl)*(h*u.1 k):=by
     calc ∑i,((1-(s:Rl))*u.1 i+(s:Rl)*c.1 i)^2
       = (1-(s:Rl))^2*(∑i,u.1 i^2)+(s:Rl)^2*(∑i,c.1 i^2) +2*(1-(s:Rl))*(s:Rl)*(∑i,u.1 i*c.1 i):=by have y:∀i,((1-(s:Rl))*u.1 i+(s:Rl)*c.1 i)^2=(1-(s:Rl))^2*u.1 i^2+(s:Rl)^2*c.1 i^2+2*(1-(s:Rl))*(s:Rl)*(u.1 i*c.1 i):=fun _=>(by ring);simp_rw[y,sum_add_distrib,←mul_sum]
      _=_:=by rw[u.2,c.2,A,mul_one,mul_one]
   rw[B];have W:0≤(s:Rl):=s.2.1;have av:0≤1-(s:Rl):=by linarith[s.2.2]
   have bc:2*(1-(s:Rl))*(s:Rl)*(h*u.1 k) ≥
      2*(1-(s:Rl))*(s:Rl)*(-1/2) :=
     aY (aT hu) (by positivity)
   nlinarith
 have K:∀p:U×UI,(⟨fun i=>e p i/√(∑j,e p j^2),gb (o p)⟩:aK m)∈U:=by
   rintro ⟨⟨u,hu⟩,s⟩
   change h*u.1 k>-1/2 at hu;let r:=√(∑j,e (⟨u,hu⟩,s) j^2);have hr:0< r:=bo (o _)
   have O:r≤1:=by
     rw[←sqrt_one];refine Real.sqrt_le_sqrt ?_;have Y:(∑i,u.1 i*c.1 i)^2≤(∑i,u.1 i^2)*(∑i,c.1 i^2) :=Finset.sum_mul_sq_le_sq_mul_sq univ u.1 c.1;rw[u.2,c.2,mul_one] at Y;have a0:∑i,u.1 i*c.1 i≤1:=(abs_le.mp (by rwa[←sq_le_one_iff_abs_le_one])).2
     calc ∑j,((1-(s:Rl))*u.1 j+(s:Rl)*c.1 j)^2
       = (1-(s:Rl))^2*(∑j,u.1 j^2)+(s:Rl)^2*(∑j,c.1 j^2) +2*(1-(s:Rl))*(s:Rl)*(∑j,u.1 j*c.1 j):=by have y:∀j,((1-(s:Rl))*u.1 j+(s:Rl)*c.1 j)^2=(1-(s:Rl))^2*u.1 j^2+(s:Rl)^2*c.1 j^2+2*(1-(s:Rl))*(s:Rl)*(u.1 j*c.1 j):=fun _=>(by ring);simp_rw[y,sum_add_distrib,←mul_sum]
      _≤(1-(s:Rl))^2+(s:Rl)^2+2*(1-(s:Rl))*(s:Rl)*1:=by
            rw[u.2,c.2,mul_one,mul_one]
            linarith[aY a0
             (show 0≤2*(1-(s:Rl))*(s:Rl) from by linarith[cm (dZ s.2.2) s.2.1])]
      _=1:=by ring
   change h*(e (⟨u,hu⟩,s) k/r)>-1/2;rw[←mul_div_assoc,gt_iff_lt,lt_div_iff₀ hr];have S:h*e (⟨u,hu⟩,s) k=(1-(s:Rl))*(h*u.1 k)+(s:Rl):=(by dsimp [e,c];rw[bn rfl];linear_combination (s:Rl)*v);rw[S];have W:=s.2.1;have av:0≤1-(s:Rl):=dZ s.2.2
   by_cases L:0≤(1-(s:Rl))*(h*u.1 k)+(s:Rl)
   · linarith
   · push Not at L
     have bi:r^2=(1-(s:Rl))^2*(1-(h*u.1 k)^2) +((1-(s:Rl))*(h*u.1 k)+(s:Rl))^2:=by
      dsimp only [r];rw[sq_sqrt (aT (o (⟨u,hu⟩,s)))];have F:∑j:Fin (m+1),e (⟨u,hu⟩,s) j^2 =(1-(s:Rl))^2*(∑j,u.1 j^2) +2*(1-(s:Rl))*(s:Rl)*(∑j,u.1 j*c.1 j) +(s:Rl)^2*(∑j,c.1 j^2):=(by simp_rw[mul_sum,←sum_add_distrib];refine au rfl fun j _=>by dsimp only [e];ring);have P:∑j:Fin (m+1),u.1 j*c.1 j=h*u.1 k:=(by simp[c,Finset.sum_ite_eq',mul_comm]);rw[F,u.2,c.2,P];ring
     have G:0<1-(s:Rl):=by
      by_contra hc;have:(s:Rl)=1:=by linarith
      rw[this] at L;linarith
     have bj:h*u.1 k<0:=(by nlinarith);have a2:(h*u.1 k)^2<1/4:=(by nlinarith);have a1:((1-(s:Rl))*(h*u.1 k)+(s:Rl))^2 ≤((1-(s:Rl))*(h*u.1 k))^2:=(by nlinarith);have a3:4*((1-(s:Rl))*(h*u.1 k)+(s:Rl))^2< r^2:=by nlinarith[cS G]
     by_contra ba;nlinarith
 have l:ak e:=an fun i =>((aO (aa aH)).mul
     ((af i).comp (aa
      (aa az)))).add
     ((aa aH).mul ag)
 have q:ak (fun p:U×UI=>√(∑j,e p j^2)) :=bh (continuous_finsetSum _ fun j _ =>((af j).comp l).pow 2)
 refine⟨⟨c,w⟩,⟨fun p=>⟨⟨fun i=>e p i/√(∑j,e p j^2),gb (o p)⟩,K p⟩,ae (ae (an fun i =>((af i).comp l).div q
      (fun p=>bG (bo (o p)))) _) _⟩,
   fun x=>?_,fun x=>?_⟩
 · apply ah;apply ah;funext i;have Q:e (x,0)=x.1.1:=(by funext j;simp[e]);change e (x,0) i/√(∑j,e (x,0) j^2)=x.1.1 i;rw[Q,x.1.2,sqrt_one,div_one]
 · apply ah;apply ah;funext i;have Z:e (x,1)=c.1:=(by funext j;simp[e]);change e (x,1) i/√(∑j,e (x,1) j^2)=c.1 i;rw[Z,c.2,sqrt_one,div_one]
def eY (m:ℕ) :
    iZ {u:aK (m+1) // (-1/2:Rl)< u.1 0∧u.1 0<1/2} (aK m):=by
  let Band := {u:aK (m+1) // (-1/2:Rl)< u.1 0∧u.1 0<1/2}
  have e:∀u:Band,0<∑j:Fin (m+1),u.1.1 j.succ^2:=fun u=>by
    have F:u.1.1 0^2+∑j:Fin (m+1),u.1.1 j.succ^2=1:=(by simpa[sum_univ_succ] using u.1.2);have W:u.1.1 0^2<1/4:=(by nlinarith[u.2.1,u.2.2]);linarith
  let L:C(Band,aK m) :=
    ⟨fun u=>⟨fun j=>u.1.1 j.succ/√(∑l:Fin (m+1),u.1.1 l.succ^2),gb (e u)⟩,ae (an fun j:Fin (m+1) =>((af j.succ).comp (aa ac)).div
         (bh (continuous_finsetSum _ fun l _ =>(((af l.succ).comp
             (aa ac)).pow 2)))
         (fun u=>bG (bo (e u)))) _⟩
  let H:C(aK m,Band) :=
    have q:∀v:aK m,∑i:Fin (m+2),(@Fin.cons (m+1) (fun _=>Rl) 0 v.1 i)^2=1:=fun v=>by
      rw[sum_univ_succ];simp[v.2]
    have B:∀v:aK m,(-1/2:Rl)<(⟨Fin.cons 0 v.1,q v⟩:aK (m+1)).1 0 ∧(⟨Fin.cons 0 v.1,q v⟩:aK (m+1)).1 0<1/2:=fun _=>by
      change (-1/2:Rl)<0∧(0:Rl)<1/2;norm_num
    ⟨fun v=>⟨⟨Fin.cons 0 v.1,q v⟩,B v⟩,ae (ae (an fun i =>Fin.cases ag
         (fun j=>(af j).comp ac) i) q) B⟩
  have c:∀ (u:Band) (s:UI),0<((1-(s:Rl))*u.1.1 0)^2+∑j:Fin (m+1),u.1.1 j.succ^2 :=fun u s=>add_pos_of_nonneg_of_pos (aq _) (e u)
  let h:Band×UI->Fin (m+2)->Rl:=fun p =>
    let r:=√(((1-(p.2:Rl))*p.1.1.1 0)^2 +∑j:Fin (m+1),p.1.1.1 j.succ^2)
    Fin.cons ((1-(p.2:Rl))*p.1.1.1 0/r) (fun j=>p.1.1.1 j.succ/r)
  have w:∀p:Band×UI,∑i:Fin (m+2),h p i^2=1:=fun⟨u,s⟩=>by
    have Q:=c u s;rw[sum_univ_succ];simp only [h,Fin.cons_zero,Fin.cons_succ,fG,←sum_div,←add_div];rw[sq_sqrt (aT Q),dl (bG Q)]
  have y:∀p:Band×UI,(-1/2:Rl)< h p 0∧h p 0<1/2:=fun⟨u,s⟩=>by
    have F:u.1.1 0^2+∑j:Fin (m+1),u.1.1 j.succ^2=1:=(by simpa[sum_univ_succ] using u.1.2);have O:u.1.1 0^2<1/4:=(by nlinarith[u.2.1,u.2.2]);have S:0≤1-(s:Rl)∧1-(s:Rl)≤1:=⟨dZ s.2.2,by linarith[s.2.1]⟩;have D:((1-(s:Rl))*u.1.1 0)^2≤u.1.1 0^2:=(by rw[iT];exact mul_le_of_le_one_left (aq _) (by nlinarith));have A:h (u,s) 0^2<(1/2:Rl)^2:=(by simp only [h,Fin.cons_zero,fG,sq_sqrt (aT (c u s))];rw[div_lt_iff₀ (c u s)];nlinarith);have G:|h (u,s) 0| < 1/2:=by have K:|h (u,s) 0| < |(1/2:Rl)|:=sq_lt_sq.mp A;rwa[ja (by norm_num:(0:Rl)<1/2)] at K
    have P:=abs_lt.mp G;exact⟨by linarith[P.1],P.2⟩
  have o:ak (fun p:Band×UI =>√(((1-(p.2:Rl))*p.1.1.1 0)^2 +∑j:Fin (m+1),p.1.1.1 j.succ^2)) :=bh
      ((((aO (aa aH)).mul
          ((af 0).comp (aa
            (aa az)))).pow 2).add
        (continuous_finsetSum _ fun j _ =>(((af j.succ).comp (aa
            (aa az))).pow 2)))
  exact
    { toFun := L
      invFun:=H
      aU:=⟨fun p=>⟨⟨h p,w p⟩,y p⟩,ae (ae (an fun i =>Fin.cases
            (((aO (aa aH)).mul
              ((af 0).comp (aa
                (aa az)))).div o
              (fun p=>bG (bo (c p.1 p.2))))
            (fun j=>((af j.succ).comp (aa
              (aa az))).div o
              (fun p=>bG (bo (c p.1 p.2)))) i) _) _⟩
      cC:=fun u=>by
        apply ah;apply ah;funext i;have K:((1-(0:Rl))*u.1.1 0)^2+∑j:Fin (m+1),u.1.1 j.succ^2=1:=(by simpa[sum_univ_succ] using u.1.2);refine Fin.cases ?_ (fun j=>?_) i
        · change ((1-(0:Rl))*u.1.1 0)/√(((1-(0:Rl))*u.1.1 0)^2+_)=u.1.1 0;rw[K,sqrt_one,div_one];ring
        · change u.1.1 j.succ/√(((1-(0:Rl))*u.1.1 0)^2+_)=u.1.1 j.succ;rw[K,sqrt_one,div_one]
      c4:=fun u=>by
        apply ah;apply ah;funext i;refine Fin.cases ?_ (fun j=>?_) i
        · change ((1-(1:Rl))*u.1.1 0)/_=0;simp
        · change u.1.1 j.succ/√(((1-(1:Rl))*u.1.1 0)^2 +∑l:Fin (m+1),u.1.1 l.succ^2) =u.1.1 j.succ/√(∑l:Fin (m+1),u.1.1 l.succ^2);rw[sub_self,zero_mul,zero_pow two_ne_zero,zero_add]}
lemma dI (m:ℕ) (Z:1≤m):a9 (aK m):=by
 refine PathConnectedSpace.mk ⟨⟨fun i=>if i=0 then 1 else 0,by simp⟩⟩ fun u v=>?_;let D:aK m:=⟨fun i=>if i=0 then 1 else 0,by simp⟩;let e1:aK m:=⟨fun i=>if i=⟨1,by omega⟩ then 1 else 0,by simp⟩
 have l:∀a b:aK m,-1/2<∑i,a.1 i*b.1 i->Joined a b:=fun a b A=>by
  let c:UI->Fin (m+1)->Rl:=fun s i=>(1-(s:Rl))*a.1 i+(s:Rl)*b.1 i
  have w:∀s:UI,0<∑i,c s i^2:=fun s=>by
    have B:∑i,c s i^2 =(1-(s:Rl))^2+(s:Rl)^2+2*(1-(s:Rl))*(s:Rl)*∑i,a.1 i*b.1 i:=by have H:∀i,c s i^2=(1-(s:Rl))^2*a.1 i^2+(s:Rl)^2*b.1 i^2+2*(1-(s:Rl))*(s:Rl)*(a.1 i*b.1 i):=fun _=>(by dsimp [c];ring);simp_rw[H,sum_add_distrib,←mul_sum,a.2,b.2,mul_one]
    rw[B]
    have P:=aY (aT A)
     (show 0≤2*(1-(s:Rl))*(s:Rl) from cm (cm zero_le_two (dZ s.2.2)) s.2.1)
    nlinarith[s.2.1,s.2.2]
  have e:ak c:=an fun i =>((aO ac).mul ag).add
     (continuous_subtype_val.mul ag)
  refine ⟨{ toFun := fun s =>
              ⟨fun i=>c s i/√(∑j,c s j^2),gb (w s)⟩
            continuous_toFun:=ae (an fun i =>((af i).comp e).div
                (bh (continuous_finsetSum _ fun j _ =>((af j).comp e).pow 2))
                (fun s=>bG (bo (w s)))) _
            source':=by apply ah;funext i;change c 0 i/√(∑j,c 0 j^2)=a.1 i;have Q:c 0=a.1:=(by funext j;simp[c]);rw[Q,a.2,sqrt_one,div_one]
            target':=by apply ah;funext i;change c 1 i/√(∑j,c 1 j^2)=b.1 i;have W:c 1=b.1:=(by funext j;simp[c]);rw[W,b.2,sqrt_one,div_one]}⟩
 have o:∀a:aK m,Joined a D:=fun a=>by
  by_cases S:-1/2< a.1 0
  · exact l a D (by simpa[D] using S)
  · have L:a.1 ⟨1,by omega⟩^2≤1-a.1 0^2:=by
     have Y:a.1 0^2+a.1 ⟨1,by omega⟩^2≤∑i,a.1 i^2:=by
      have G:(0:Fin (m+1))≠⟨1,by omega⟩:=fun h=>by
       have:=am Fin.val h;simp at this
      simpa[Finset.sum_pair G] using Finset.sum_le_univ_sum_of_nonneg (s:=({0,⟨1,by omega⟩}:Finset (Fin (m+1))))
        (fun i=>aq (a.1 i))
     linarith[a.2]
    let F:Rl:=if 0≤a.1 ⟨1,by omega⟩ then 1 else -1;have K:F^2=1:=(by dsimp [F];split_ifs<;>norm_num);let q:aK m:=⟨fun i=>if i=⟨1,by omega⟩ then F else 0,by simp[K]⟩;have O:0≤a.1 ⟨1,by omega⟩*F:=by dsimp [F];split_ifs with h<;>linarith
    have y:(⟨1,by omega⟩:Fin (m+1))≠0:=fun h=>(by simpa using am Fin.val h);exact(l a q (by simp[q];linarith)).trans (l q D (by simp[q,D,y.symm];norm_num))
 exact(o u).trans (o v).symm
lemma sph_H1_zero (O:dK) {m:ℕ} (W:2≤m) (z:aA (aK m) 1) (Q:aN z=0) :
  ax z 0:=by
 obtain⟨k,rfl⟩:∃k:ℕ,m=k+2:=⟨m-2,by omega⟩;let U:Set (aK (k+2)) := {u|(1:Rl)*u.1 0>-1/2};let V:Set (aK (k+2)) := {u|(-1:Rl)*u.1 0>-1/2};have q:ak (fun u:aK (k+2)=>u.1 0) :=(af 0).comp ac;have S:IsOpen U:=bV ag (ar q);have P:IsOpen V:=bV ag (ar q)
 have o:∀u:aK (k+2),u∈U∨u∈V:=fun u=>by
  by_cases h:u.1 0>-1/2
  · left;change (1:Rl)*u.1 0>-1/2;linarith
  · right;change (-1:Rl)*u.1 0>-1/2;linarith
 have F:IsPathConnected (U∩V):=by
  let e:=eY (k+1);have v:a9 (aK (k+1)):=dI (k+1) (by omega);let j:aK (k+2):=(e.invFun ⟨fun i=>if i=0 then 1 else 0,by simp⟩).1
  have c:∀b:{u:aK (k+2) // (-1/2:Rl)< u.1 0∧u.1 0<1/2},
      b.1∈U∩V:=fun b =>
    ⟨show(1:Rl)*b.1.1 0>-1/2 by linarith[b.2.1],show(-1:Rl)*b.1.1 0>-1/2 by linarith[b.2.2]⟩
  refine⟨j,c _,fun {y} hy=>?_⟩
  let l:{u:aK (k+2) // (-1/2:Rl)< u.1 0∧u.1 0<1/2} :=
    ⟨y,by have:=hy.1;change (1:Rl)*y.1 0>-1/2 at this;linarith,
       by have:=hy.2;change (-1:Rl)*y.1 0>-1/2 at this;linarith⟩
  obtain⟨γ1⟩:=v.joined ⟨fun i=>if i=0 then 1 else 0,by simp⟩ (e.toFun l)
  have H:JoinedIn (U∩V) j (e.invFun (e.toFun l)).1 :=
    ⟨{ toFun := fun s => (e.invFun (γ1 s)).1
       continuous_toFun:=aa (e.invFun.continuous.comp γ1.continuous)
       source':=by simp[j]
       target':=by simp},fun s=>c _⟩
  have w:JoinedIn (U∩V) l.1 (e.invFun (e.toFun l)).1 :=
    ⟨{ toFun := fun s => (e.aU (l, s)).1
       continuous_toFun:=aa
         (e.aU.continuous.comp (continuous_const.prodMk dW))
       source':=am bZ (e.cC l)
       target':=am bZ (e.c4 l)},fun s=>c _⟩
  exact H.trans w.symm
 obtain⟨L,HU,A,B⟩:=cB (k+2) 0 1 (by norm_num);obtain⟨K,HV,G,D⟩:=cB (k+2) 0 (-1) (by norm_num)
 exact O.mv_H1 S P o F (O.dO L HU A B).1
  (O.dO K HV G D).1 z Q
lemma sph_H2_zero (O:dK) {m:ℕ} (hm:3≤m) (z:aA (aK m) 2) (Z:aN z=0) :
  ax z 0:=by
 obtain⟨k,rfl⟩:∃k:ℕ,m=k+3:=⟨m-3,by omega⟩;let U:Set (aK (k+3)) := {u|(1:Rl)*u.1 0>-1/2};let V:Set (aK (k+3)) := {u|(-1:Rl)*u.1 0>-1/2};have l:ak (fun u:aK (k+3)=>u.1 0) :=(af 0).comp ac;have hU:IsOpen U:=bV ag (ar l);have Q:IsOpen V:=bV ag (ar l)
 have j:∀u:aK (k+3),u∈U∨u∈V:=fun u=>by
  by_cases h:u.1 0>-1/2
  · left;change (1:Rl)*u.1 0>-1/2;linarith
  · right;change (-1:Rl)*u.1 0>-1/2;linarith
 obtain⟨L,HU,v,w⟩:=cB (k+3) 0 1 (by norm_num);obtain⟨G,HV,B,A⟩:=cB (k+3) 0 (-1) (by norm_num)
 have i:∀d:aA (U∩V:Set (aK (k+3))) 1,aN d=0->ax d 0:=by
  intro d S;let Band := {u:aK (k+3) // (-1/2:Rl)< u.1 0∧u.1 0<1/2}
  let c:C((U∩V:Set (aK (k+3))),Band) :=
    ⟨fun x=>⟨x.1,by have:=x.2.1;change (1:Rl)*_>_ at this;linarith,
      by have:=x.2.2;change (-1:Rl)*_>_ at this;linarith⟩,
     ae ac _⟩
  let o:C(Band,(U∩V:Set (aK (k+3)))) :=
    ⟨fun x=>⟨x.1,show(1:Rl)*_>_ by linarith[x.2.1],show(-1:Rl)*_>_ by linarith[x.2.2]⟩,ae ac _⟩
  let e:=eY (k+2);have q:aN (ab c d)=0:=(by rw[O.be,S,map_zero]);have Y:=e.homol_inv_to O q;have K:ax (ab e.toFun (ab c d)) 0 :=sph_H1_zero O (by omega) _ (by rw[O.be,q,map_zero])
  have H:ax (ab c d) 0:=Y.trans (by
    simpa using ax.map O e.invFun K)
  have F:=ax.map O o H;rw[←O.aI,show o.comp c=bt _ from rfl,O.e6,map_zero] at F;exact F
 obtain⟨u,W,D⟩:=O.mv_H2 hU Q j i
  (fun y P=>⟨0,map_zero _,by rw[map_zero];exact(O.dO G HV B A).2 y P⟩)
  z Z
 exact D.trans (by
  simpa using ax.map O (aj U) ((O.dO L HU v w).2 u W))
def ds (c:Rl) (h:c^2=1):bX (aK 1) 1 :=
 ⟨fun t=>⟨![c*cos (pi*t.1 1),c*sin (pi*t.1 1)],by
    rw[sum_univ_two];dsimp;rw[iT,iT,←mul_add,dm,h,mul_one]⟩,
  ae (an fun k=>by
   have e:ak (fun t:aD Rl (Fin 2)=>pi*t.1 1) :=ar ((af 1).comp ac)
   fin_cases k
   · exact ar (continuous_cos.comp e)
   · exact ar (continuous_sin.comp e)) _⟩
def dj:aA (aK 1) 1 :=ao (ds 1 (by norm_num)) 1+ao (ds (-1) (by norm_num)) 1
lemma j1:aN dj=0:=by
 have j:∀ (c:Rl) (e:c^2=1),aN (ao (ds c e) 1) =ao (a8 _ ⟨![-c,0],by simp[sum_univ_two,e]⟩) 1 +ao (a8 _ ⟨![c,0],by simp[sum_univ_two,e]⟩) 1:=by
  intro c e;simp only [aN,aL,one_smul];rw[sum_univ_two]
  have l:(ds c e).comp (face 0 0) =a8 _ ⟨![-c,0],by simp[sum_univ_two,e]⟩:=by
   ext t k;have i:((face 0 0) t).1 1=1:=by have h:=t.2.2;rw[sum_univ_one] at h;rw[cc];rw[sum_univ_one];simpa using h
   fin_cases k<;>(change c*_=_;rw[i];simp)
  have o:(ds c e).comp (face 0 1) =a8 _ ⟨![c,0],by simp[sum_univ_two,e]⟩:=by
   ext t k;have i:((face 0 1) t).1 1=0:=by change (bQ (1:Fin 2).succAbove t).1 1=0;simp[stdSimplex.map,FunOnFinite.linearMap_apply_apply]
   fin_cases k<;>(change c*_=_;rw[i];simp)
  exact congrArg₂ (·+·) (am (fun g=>ao g 1) l) (am (fun g=>ao g 1) o)
 unfold dj;rw[map_add,j 1 (by norm_num),j (-1) (by norm_num)]
 have q:(⟨![-(-1:Rl),0],by simp[sum_univ_two]⟩:aK 1) =
   ⟨![(1:Rl),0],by simp[sum_univ_two]⟩:=by
  apply ah;funext k;fin_cases k<;>norm_num
 have u:(⟨![(-1:Rl),0],by simp[sum_univ_two]⟩:aK 1) =
   ⟨![-(1:Rl),0],by simp[sum_univ_two]⟩:=by
  apply ah;funext k;fin_cases k<;>norm_num
 rw[q,u]
 set x:=ao (a8 (aD Rl (Fin 1))
  (⟨![-(1:Rl),0],by simp[sum_univ_two]⟩:aK 1)) (1:Z2)
 set y:=ao (a8 (aD Rl (Fin 1))
  (⟨![(1:Rl),0],by simp[sum_univ_two]⟩:aK 1)) (1:Z2)
 calc (x+y)+(y+x)=(x+x)+(y+y):=by abel
  _=0:=by rw[aB,aB,add_zero]
lemma jP (O:dK) :
  let U:Set (aK 1) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 1) := {u|(-1:Rl)*u.1 1>-1/2};let D:aD Rl (Fin 1):=⟨fun _=>1,fun _=>eO,by simp⟩
  (∀a b:(U∩V:Set (aK 1)),(0< a.1.1 0∧0< b.1.1 0)∨(a.1.1 0<0∧b.1.1 0<0)->Joined a b) ->
  ∀d:aA (U∩V:Set (aK 1)) 0,gE d=0 ->(by classical exact ∑g∈d.support.filter (fun g=>0<(g D).1.1 0),(d g:Z2))=(0:Z2) -> ∃w:aA (U∩V:Set (aK 1)) 1,aN w=d:=by
 classical
 intro U V D c d K av
 have j:∀x:(U∩V:Set (aK 1)),x.1.1 0≠0:=fun x h0=>by
  have S:=x.1.2;simp[sum_univ_two,h0] at S;have h2:(1:Rl)*x.1.1 1>-1/2:=x.2.1;have h3:(-1:Rl)*x.1.1 1>-1/2:=x.2.2;rcases S with S|S<;>linarith
 let a3:(U∩V:Set (aK 1)):=⟨⟨![1,0],by simp[sum_univ_two]⟩,show(1:Rl)*0>-1/2 by norm_num,show(-1:Rl)*0>-1/2 by norm_num⟩;let ba:(U∩V:Set (aK 1)):=⟨⟨![-1,0],by simp[sum_univ_two]⟩,show(1:Rl)*0>-1/2 by norm_num,show(-1:Rl)*0>-1/2 by norm_num⟩
 have G:a9 {x:(U∩V:Set (aK 1)) // 0< x.1.1 0} :=
  PathConnectedSpace.mk ⟨⟨a3,by change (0:Rl)<1;norm_num⟩⟩ fun a b=>by
   obtain⟨γ⟩:=c a.1 b.1 (ce ⟨a.2,b.2⟩)
   have o:∀s:UI,0<(γ s).1.1 0:=fun s=>by
    by_contra a1
    have W:(γ s).1.1 0<0:=a4 (not_lt.mp a1) (j _)
    have hc:ak (fun t:UI=>(γ t).1.1 0) :=(af 0).comp (aa
      (aa γ.continuous))
    obtain⟨t,_,ht⟩:=isPreconnected_univ.intermediate_value (a:=s) (b:=0)
     trivial trivial hc.continuousOn
     ⟨aT W,aT (by rw[γ.source];exact a.2)⟩
    exact j (γ t) ht
   exact ⟨{ toFun := fun s => ⟨γ s, o s⟩
            continuous_toFun:=γ.continuous.subtype_mk o
            source':=ah γ.source
            target':=ah γ.target}⟩
 have H:a9 {x:(U∩V:Set (aK 1)) // x.1.1 0<0} :=
  PathConnectedSpace.mk ⟨⟨ba,by change (-1:Rl)<0;norm_num⟩⟩ fun a b=>by
   obtain⟨γ⟩:=c a.1 b.1 (cy ⟨a.2,b.2⟩)
   have v:∀s:UI,(γ s).1.1 0<0:=fun s=>by
    by_contra a0
    have Z:0<(γ s).1.1 0:=a4 (not_lt.mp a0) (Ne.symm (j _))
    have hc:ak (fun t:UI=>(γ t).1.1 0) :=(af 0).comp (aa
      (aa γ.continuous))
    obtain⟨t,_,ht⟩:=isPreconnected_univ.intermediate_value (a:=0) (b:=s)
     trivial trivial hc.continuousOn
     ⟨aT (by rw[γ.source];exact a.2),aT Z⟩
    exact j (γ t) ht
   exact ⟨{ toFun := fun s => ⟨γ s, v s⟩
            continuous_toFun:=γ.continuous.subtype_mk v
            source':=ah γ.source
            target':=ah γ.target}⟩
 have e:∀ (g:bX (U∩V:Set (aK 1)) 0) (t:aD Rl (Fin 1)),g t=g D:=fun g t=>am g (by
    ext i;fin_cases i;have:=t.2.2;rw[sum_univ_one] at this;exact this)
 let CR:Set (U∩V:Set (aK 1)) := {x|0< x.1.1 0};let CL:Set (U∩V:Set (aK 1)) := {x|x.1.1 0<0}
 let A (g:bX (U∩V:Set (aK 1)) 0) (hg:0<(g D).1.1 0):bX CR 0 :=
  have Q:∀t,g t∈CR:=fun t=>by show 0<(g t).1.1 0;rw[e g t];exact hg
  ⟨fun t=>⟨g t,Q t⟩,g.continuous.subtype_mk Q⟩
 let B (g:bX (U∩V:Set (aK 1)) 0) (hg:¬(0<(g D).1.1 0)):bX CL 0 :=
  have Q:∀t,g t∈CL:=fun t=>by
   show(g t).1.1 0<0;rw[e g t];exact a4 (not_lt.mp hg) (j _)
  ⟨fun t=>⟨g t,Q t⟩,g.continuous.subtype_mk Q⟩
 let L:=d.support.filter (fun g=>0<(g D).1.1 0);let sL:=d.support.filter (fun g=>¬(0<(g D).1.1 0));let F:aA CR 0:=L.attach.sum fun g =>ao (A g.1 (mem_filter.mp g.2).2) (d g.1);let P:aA CL 0:=sL.attach.sum fun g =>ao (B g.1 (mem_filter.mp g.2).2) (d g.1)
 have q:ab (aj CR) F+ab (aj CL) P=d:=by have hR:ab (aj CR) F=L.sum (fun g=>ao g (d g)):=(by simp only [F,map_sum,ab,lmapDomain_apply,bA];exact Finset.sum_attach L (fun g=>ao g (d g)));have hL:ab (aj CL) P=sL.sum (fun g=>ao g (d g)):=(by simp only [P,map_sum,ab,lmapDomain_apply,bA];exact Finset.sum_attach sL (fun g=>ao g (d g)));rw[hR,hL,Finset.sum_filter_add_sum_filter_not];exact Finsupp.sum_single d
 have l:gE F=0:=by
  have:gE F=L.sum (fun g=>d g):=by simp only [F,map_sum,gE,aL,smul_eq_mul,mul_one];exact Finset.sum_attach L (fun g=>d g)
  exact this.trans av
 have y:gE P=0:=by have h:=am gE q;rw[map_add,O.iS,O.iS,l,zero_add,K] at h;exact h
 obtain⟨wR,a2⟩:=@dK.iu O CR _ G F l;obtain⟨wL,Y⟩:=@dK.iu O CL _ H P y
 exact⟨ab (aj CR) wR+ab (aj CL) wL,by
  rw[map_add,O.be,O.be,a2,Y,q]⟩
lemma jy (O:dK) (z:aA (aK 1) 1) (hz:aN z=0) :
    ax z 0∨ax z dj:=by
  classical
  let U:Set (aK 1) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 1) := {u|(-1:Rl)*u.1 1>-1/2};have cV:ak (fun u:aK 1=>u.1 1) :=(af 1).comp ac;have hU:IsOpen U:=bV ag (ar cV);have hV:IsOpen V:=bV ag (ar cV)
  have cs:∀u:aK 1,u∈U∨u∈V:=fun u=>by
    by_cases h:u.1 1>-1/2
    · left;change (1:Rl)*u.1 1>-1/2;linarith
    · right;change (-1:Rl)*u.1 1>-1/2;linarith
  obtain⟨pU,HU,c1,c2⟩:=cB 1 1 1 (by norm_num);obtain⟨pV,HV,dw,dp⟩:=cB 1 1 (-1) (by norm_num);let iU:C((U∩V:Set (aK 1)),U):=⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩;let iV:C((U∩V:Set (aK 1)),V):=⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩;let i:aA (U∩V:Set (aK 1)) 0->Z2:=fun d =>∑g∈d.support.filter (fun g=>0<(g ⟨fun _=>1,fun _=>eO,by simp⟩).1.1 0),d g
  have j:∀a b:(U∩V:Set (aK 1)),(0< a.1.1 0∧0< b.1.1 0)∨(a.1.1 0<0∧b.1.1 0<0)->Joined a b:=by
    intro a b D
    have a2:∀x:(U∩V:Set (aK 1)),|x.1.1 1| < 1/2∧x.1.1 0^2=1-x.1.1 1^2 :=
      fun x => ⟨abs_lt.mpr ⟨by have := x.2.1; change (1 : Rl) * _ > _ at this; linarith,
                            by have:=x.2.2;change (-1:Rl)*_>_ at this;linarith⟩,
                by have:=x.1.2;simp[sum_univ_two] at this;linarith⟩
    let o:Rl:=if 0< a.1.1 0 then 1 else -1;let A:UI->Rl:=fun s=>(1-(s:Rl))*a.1.1 1+(s:Rl)*b.1.1 1
    have bu:∀s:UI,|A s| < 1/2:=fun s=>by
      have B:=(a2 a).1;have Y:=(a2 b).1;rw[abs_lt] at B Y ⊢;have db:=s.2.1;have dL:0≤1-(s:Rl):=dZ s.2.2;dsimp only [A]
      by_cases h0:(s:Rl)=0
      · rw[h0];exact⟨by linarith,by linarith⟩
      · by_cases h1:(s:Rl)=1
        · rw[h1];exact⟨by linarith,by linarith⟩
        · have a3:0<(s:Rl):=a4 db (Ne.symm h0);have ba:0<1-(s:Rl):=a4 dL (fun e=>h1 (by linarith))
          exact ⟨by linarith [d9 B.1 ba, d9 Y.1 a3],
                 by linarith[d9 B.2 ba,d9 Y.2 a3]⟩
    have l:ak A :=((aO ac).mul ag).add
        (continuous_subtype_val.mul ag)
    have c0:∀s:UI,(⟨![o*√(1-A s^2),A s],by
        have h1:0≤1-A s^2:=(by have:=(abs_lt.mp (bu s));nlinarith);have du:o^2=1:=(by dsimp [o];split_ifs<;>norm_num);simp[sum_univ_two,iT,du,sq_sqrt h1]⟩:aK 1)∈U∩V:=fun s =>
      ⟨show(1:Rl)*A s>-1/2 by linarith[(abs_lt.mp (bu s)).1],show(-1:Rl)*A s>-1/2 by linarith[(abs_lt.mp (bu s)).2]⟩
    refine ⟨{ toFun := fun s => ⟨_, c0 s⟩
              continuous_toFun:=ae (ae
                (an fun k=>by
                  fin_cases k
                  · exact ar (bh
                      (aO (l.pow 2)))
                  · exact l) _) _
              source':=by
                apply ah;apply ah;funext k;have cw:A 0=a.1.1 1:=by simp[A]
                fin_cases k
                · change o*√(1-A 0^2)=a.1.1 0;rw[cw,←(a2 a).2,Real.sqrt_sq_eq_abs];rcases D with⟨B,_⟩|⟨B,_⟩
                  · simp[o,B,ja B]
                  · simp[o,not_lt.mpr (aT B),abs_of_neg B]
                · exact cw
              target':=by
                apply ah;apply ah;funext k;have cU:A 1=b.1.1 1:=by simp[A]
                fin_cases k
                · change o*√(1-A 1^2)=b.1.1 0;rw[cU,←(a2 b).2,Real.sqrt_sq_eq_abs];rcases D with⟨B,Y⟩|⟨B,Y⟩
                  · simp[o,B,ja Y]
                  · simp[o,not_lt.mpr (aT B),abs_of_neg Y]
                · exact cU}⟩
  let L:(U∩V:Set (aK 1)):=⟨⟨![1,0],by simp[sum_univ_two]⟩,show(1:Rl)*0>-1/2 by norm_num,show(-1:Rl)*0>-1/2 by norm_num⟩;let W:(U∩V:Set (aK 1)):=⟨⟨![-1,0],by simp[sum_univ_two]⟩,show(1:Rl)*0>-1/2 by norm_num,show(-1:Rl)*0>-1/2 by norm_num⟩;let v0:aD Rl (Fin 1):=⟨fun _=>1,fun _=>eO,by simp⟩;have v:∀d:aA (U∩V:Set (aK 1)) 0,gE d=0->i d=0-> ∃w:aA (U∩V:Set (aK 1)) 1,aN w=d :=jP O j
  have F:∀ (w:aA (aK 1) 1) (wU:aA U 1) (wV:aA V 1)
      (d:aA (U∩V:Set (aK 1)) 0),
      ax w (ab (aj U) wU+ab (aj V) wV) ->
      ab (aj (U∩V:Set (aK 1))) d=aN (ab (aj U) wU) ->
      ab (aj (U∩V:Set (aK 1))) d=aN (ab (aj V) wV) ->
      i d=0->ax w 0:=by
    intro w wU wV d y Q a0 a1;have b3:gE d=0:=(by rw[←O.iS (aj (U∩V:Set (aK 1))),Q,O.aug0_bdry]);obtain⟨b,Y⟩:=v d b3 a1
    have hU0':aN (wU+ab iU b)=0:=d4 U 0 (by
      rw[map_zero,map_add,map_add,←O.be (aj _),←Q,←Y,O.be iU,←O.aI,show(aj U).comp iU=aj (U∩V:Set (aK 1)) from rfl,aB])
    have hV0':aN (wV+ab iV b)=0:=d4 V 0 (by
      rw[map_zero,map_add,map_add,←O.be (aj _),←a0,←Y,O.be iV,←O.aI,show(aj V).comp iV=aj (U∩V:Set (aK 1)) from rfl,aB])
    have dy:ab (aj U) wU+ab (aj V) wV =ab (aj U) (wU+ab iU b)+ab (aj V) (wV+ab iV b):=by
      simp only [map_add,←O.aI,show(aj U).comp iU=aj (U∩V:Set (aK 1)) from rfl,show(aj V).comp iV=aj (U∩V:Set (aK 1)) from rfl];set x:=ab (aj (U∩V:Set (aK 1))) b
      calc ab (aj U) wU+ab (aj V) wV
          = ab (aj U) wU+ab (aj V) wV+(x+x):=by rw[aB,add_zero]
        _=_:=by abel
    refine y.trans ?_;rw[dy];have h1:=ax.map O (aj U) ((O.dO pU HU c1 c2).1 _ hU0');have h2:=ax.map O (aj V) ((O.dO pV HV dw dp).1 _ hV0');rw[map_zero] at h1 h2;simpa using h1.add h2
  obtain⟨zU,zV,d,y,Q,a0⟩:=O.h7 hU hV cs z hz
  by_cases a1:i d=0
  · exact ce (F z zU zV d y Q a0 a1)
  · right
    have b2:i d=1:=by
      have:∀x:Z2,x=0∨x=1:=fun x=>by fin_cases x;exact ce rfl;exact cy rfl
      exact(this (i d)).resolve_left a1
    have bc:∀t,ds 1 (by norm_num) t∈U:=fun t=>by
        change (1:Rl)*(1*sin (pi*t.1 1))>-1/2
        have:0≤sin (pi*t.1 1):=Real.sin_nonneg_of_nonneg_of_le_pi
          (cm (aT gf) (t.2.1 1))
          (mul_le_of_le_one_right (aT gf)
            (by have h:=t.2.2;rw[sum_univ_two] at h;linarith[t.2.1 0]))
        linarith
    let eU:bX U 1:=⟨fun t=>⟨ds 1 (by norm_num) t,bc t⟩,(ds 1 (by norm_num)).continuous.subtype_mk bc⟩
    have bi:∀t,ds (-1) (by norm_num) t∈V:=fun t=>by
        change (-1:Rl)*((-1)*sin (pi*t.1 1))>-1/2
        have:0≤sin (pi*t.1 1):=Real.sin_nonneg_of_nonneg_of_le_pi
          (cm (aT gf) (t.2.1 1))
          (mul_le_of_le_one_right (aT gf)
            (by have h:=t.2.2;rw[sum_univ_two] at h;linarith[t.2.1 0]))
        linarith
    let eV:bX V 1:=⟨fun t=>⟨ds (-1) (by norm_num) t,bi t⟩,(ds (-1) (by norm_num)).continuous.subtype_mk bi⟩;let cR:bX (U∩V:Set (aK 1)) 0:=a8 _ L;let cL:bX (U∩V:Set (aK 1)) 0:=a8 _ W;let d0:aA (U∩V:Set (aK 1)) 0:=ao cL 1+ao cR 1
    have b1:ab (aj (U∩V:Set (aK 1))) d0 =aN (ab (aj U) (ao eU 1)):=by
      have H:∀t:aD Rl (Fin 1),((face 0 0) t).1 1=1:=fun t=>by
        have h:=t.2.2;rw[sum_univ_one] at h;rw[cc];rw[sum_univ_one];simpa using h
      have G:∀t:aD Rl (Fin 1),((face 0 1) t).1 1=0:=fun t=>by
        rw[cc];rw[sum_univ_one];simp
      simp only [d0,map_add,ab,lmapDomain_apply,bA,aN,aL,one_smul];rw[sum_univ_two]
      refine congrArg₂ (·+·) (am (fun g=>ao g 1) ?_)
        (am (fun g=>ao g 1) ?_)
      · ext t k;fin_cases k<;>(change W.1.1 _=1*_;rw[H t];simp[W])
      · ext t k;fin_cases k<;>(change L.1.1 _=1*_;rw[G t];simp[L])
    have b0:ab (aj (U∩V:Set (aK 1))) d0 =aN (ab (aj V) (ao eV 1)):=by
      have H:∀t:aD Rl (Fin 1),((face 0 0) t).1 1=1:=fun t=>by
        have h:=t.2.2;rw[sum_univ_one] at h;rw[cc];rw[sum_univ_one];simpa using h
      have G:∀t:aD Rl (Fin 1),((face 0 1) t).1 1=0:=fun t=>by
        rw[cc];rw[sum_univ_one];simp
      have da:((aj V).comp eV).comp (face 0 0)=(aj (U∩V:Set (aK 1))).comp cR:=by ext t k;fin_cases k<;>(change (-1:Rl)*_=L.1.1 _;rw[H t];simp[L])
      have dz:((aj V).comp eV).comp (face 0 1)=(aj (U∩V:Set (aK 1))).comp cL:=by ext t k;fin_cases k<;>(change (-1:Rl)*_=W.1.1 _;rw[G t];simp[W])
      simp only [d0,map_add,ab,lmapDomain_apply,bA,aN,aL,one_smul];rw[sum_univ_two,da,dz];abel
    have q:∀a b:aA (U∩V:Set (aK 1)) 0,i (a+b)=i a+i b:=fun a b=>by
      dsimp only [i];let P:bX (U∩V:Set (aK 1)) 0->Prop:=fun g=>0<(g v0).1.1 0;let S:=(a.support∪b.support).filter P;have K:∀c:aA (U∩V:Set (aK 1)) 0,c.support⊆a.support∪b.support -> ∑g∈c.support.filter P,c g=∑g∈S,c g:=fun c hc =>Finset.sum_subset (Finset.filter_subset_filter P hc) fun g hg cW =>notMem_support_iff.mp fun dv =>cW (mem_filter.mpr ⟨dv,(mem_filter.mp hg).2⟩);rw[K (a+b) Finsupp.support_add,K a Finset.subset_union_left,K b Finset.subset_union_right,←sum_add_distrib]
      rfl
    have Z:i d0=1:=by
      rw[q]
      have hL:i (ao cL 1)=0:=by
        have bj:(ao cL (1:Z2)).support={cL} :=
          Finsupp.support_single_subset.antisymm (Finset.singleton_subset_iff.mpr (mem_support_iff.mpr (by simp)))
        have hn:¬(0<(cL v0).1.1 0):=by change ¬((0:Rl) < -1);norm_num
        show ∑g∈(ao cL (1:Z2)).support.filter (fun g=>0<(g v0).1.1 0),(ao cL (1:Z2)) g=0
        rw[bj,Finset.filter_singleton,aR hn,Finset.sum_empty]
      have hR:i (ao cR 1)=1:=by
        have bj:(ao cR (1:Z2)).support={cR} :=
          Finsupp.support_single_subset.antisymm (Finset.singleton_subset_iff.mpr (mem_support_iff.mpr (by simp)))
        show ∑g∈(ao cR (1:Z2)).support.filter (fun g=>0<(g v0).1.1 0),(ao cR (1:Z2)) g=1
        rw[bj];have hp:0<(cR v0).1.1 0:=(by change (0:Rl)<1;norm_num);rw[Finset.filter_singleton,bn hp,Finset.sum_singleton,Finsupp.single_eq_same]
      rw[hL,hR,zero_add]
    have av:dj=ab (aj U) (ao eU 1) +ab (aj V) (ao eV 1):=by simp only [dj,ab,lmapDomain_apply,bA];rfl
    refine ev (F (z+dj) (zU+ao eU 1)
      (zV+ao eV 1) (d+d0) ?_ ?_ ?_ ?_)
    · have heq:ab (aj U) (zU+ao eU 1) +ab (aj V) (zV+ao eV 1) =(ab (aj U) zU+ab (aj V) zV)+dj:=(by rw[map_add,map_add,av];abel);rw[heq];exact y.add (ax.refl dj)
    · rw[map_add,Q,b1,←map_add aN,←map_add]
    · rw[map_add,a0,b0,←map_add aN,←map_add]
    · rw[q,b2,Z];exact CharTwo.add_self_eq_zero 1
def bf (e:Rl) (A:e^2=1):bX bp 2 :=
  ⟨fun t =>
    let r:Rl:=1-t.1 0
    ⟨if r=0 then 0 else
      ![e*r*cos (pi*(t.1 2/r)),e*r*sin (pi*(t.1 2/r))],by
      split_ifs with hr
      · simp
      · dsimp
        have B:0≤r∧r≤1 :=
          ⟨by have h := t.2.2; rw [sum_univ_three] at h; linarith [t.2.1 1, t.2.1 2],
           by linarith[t.2.1 0]⟩
        calc (e*r*cos (pi*(t.1 2/r)))^2 +
              (e*r*sin (pi*(t.1 2/r)))^2
            = e^2*r^2*(cos (pi*(t.1 2/r))^2 +sin (pi*(t.1 2/r))^2):=by ring
          _=r^2:=by rw[A,dm];ring
          _≤1:=by nlinarith⟩,
   ae (continuous_iff_continuousAt.mpr fun t=>by
     have i:ak (fun u:aD Rl (Fin 3)=>1-u.1 0) :=aO ((af 0).comp ac);have l:ak (fun u:aD Rl (Fin 3)=>u.1 2) :=(af 2).comp ac;have q:|e|=1:=by rcases sq_eq_one_iff.mp A with h|h<;>simp[h]
     by_cases v:1-t.1 0=0
     · rw[Metric.continuousAt_iff];intro ε hε;obtain⟨δ,hδ,hδc⟩:=Metric.continuousAt_iff.mp i.continuousAt ε hε;refine⟨δ,hδ,fun u y=>?_⟩;have o:|1-u.1 0| < ε:=by simpa[fT,v] using hδc y
       rw[show(if 1-t.1 0=0 then (0:Fin 2->Rl) else _)=0 from bn v,
         dist_zero_right,pi_norm_lt_iff hε]
       intro k;rw[cF];split_ifs with hru0
       · simpa using hε
       · fin_cases k
         · dsimp;rw[dV,dV,q,one_mul];exact eg (mul_le_of_le_one_right (ch _) (Real.abs_cos_le_one _)) o
         · dsimp;rw[dV,dV,q,one_mul];exact eg (mul_le_of_le_one_right (ch _) (Real.abs_sin_le_one _)) o
     · have j:ContinuousAt (fun u:aD Rl (Fin 3) =>pi*(u.1 2/(1-u.1 0))) t :=continuousAt_const.mul (l.continuousAt.div i.continuousAt v);let D:aD Rl (Fin 3)->Fin 2->Rl:=fun u =>![e*(1-u.1 0)*cos (pi*(u.1 2/(1-u.1 0))),e*(1-u.1 0)*sin (pi*(u.1 2/(1-u.1 0)))]
       have w:ContinuousAt D t:=continuousAt_pi.mpr fun k=>by
         fin_cases k
         · exact(continuousAt_const.mul i.continuousAt).mul
             (continuous_cos.continuousAt.comp j)
         · exact(continuousAt_const.mul i.continuousAt).mul
             (continuous_sin.continuousAt.comp j)
       refine w.congr ?_
       filter_upwards [(isOpen_ne.preimage i).mem_nhds v] with u (y:1-u.1 0≠0)
       rw[aR y]) _⟩
lemma ig (x:bp):∑i:Fin 3,bJ x i^2=1:=by have c:√(1-x.1 0^2-x.1 1^2)^2=1-x.1 0^2-x.1 1^2 :=sq_sqrt (by linarith[x.2]);rw[sum_univ_three];dsimp [bJ];linarith
def zRP2:aA jf 2 :=ao (aZ.comp (bf 1 (by norm_num))) 1 +ao (aZ.comp (bf (-1) (by norm_num))) 1
lemma bdry_zRP2:aN zRP2=0:=by
 let B:=aZ.comp (bf 1 (by norm_num));let v:=aZ.comp (bf (-1) (by norm_num))
 have e:∀ (i:Fin 3) (t:aD Rl (Fin 2)),(((face 1 i) t).1 0,((face 1 i) t).1 2) =
       match i with|0=>(0,t.1 1)|1=>(t.1 0,t.1 1)|2=>(t.1 0,0):=fun i t=>by
  fin_cases i <;>
    (dsimp only [zero_eta,mk_one,reduceFinMk,isValue];
      refine b4 (by dsimp only;rw[cc];simp[sum_univ_two,succAbove])
        (by dsimp only;rw[cc];simp[sum_univ_two,succAbove]))
 have D:B.comp (face 1 0)=v.comp (face 1 0):=by
  ext t;change aZ _=aZ _;have F:=e 0 t;have K:((face 1 0) t).1 0=0:=am Prod.fst F;have H:((face 1 0) t).1 2=t.1 1:=am Prod.snd F;refine sound (show(cu).r _ _ from cy ?_);have G:cos (pi*t.1 1)^2+sin (pi*t.1 1)^2=1 :=dm _
  funext k;fin_cases k <;>
    simp[bf,bJ,K,H,show 1-cos (pi*t.1 1)^2 -sin (pi*t.1 1)^2=0 from by linarith]
 have w:B.comp (face 1 1)=v.comp (face 1 2):=by
  ext t;refine am aZ (ah ?_);have q:=e 1 t;have u:=e 2 t;have A:t.1 0+t.1 1=1:=by simpa[sum_univ_two] using t.2.2
  change (if 1-((face 1 1) t).1 0=0 then (0:Fin 2->Rl) else _) =
    (if 1-((face 1 2) t).1 0=0 then (0:Fin 2->Rl) else _)
  have h:((face 1 1) t).1 0=t.1 0:=am Prod.fst q;have o:((face 1 1) t).1 2=t.1 1:=am Prod.snd q;have j:((face 1 2) t).1 0=t.1 0:=am Prod.fst u;have l:((face 1 2) t).1 2=0:=am Prod.snd u;rw[h,o,j,l];split_ifs with hr
  · rfl
  · have heq:t.1 1=1-t.1 0:=(by linarith);rw[heq,dl hr,zero_div];funext k;fin_cases k<;>simp
 have y:B.comp (face 1 2)=v.comp (face 1 1):=by
  ext t;refine am aZ (ah ?_);have u:=e 2 t;have q:=e 1 t;have A:t.1 0+t.1 1=1:=by simpa[sum_univ_two] using t.2.2
  change (if 1-((face 1 2) t).1 0=0 then (0:Fin 2->Rl) else _) =
    (if 1-((face 1 1) t).1 0=0 then (0:Fin 2->Rl) else _)
  have h:((face 1 1) t).1 0=t.1 0:=am Prod.fst q;have o:((face 1 1) t).1 2=t.1 1:=am Prod.snd q;have j:((face 1 2) t).1 0=t.1 0:=am Prod.fst u;have l:((face 1 2) t).1 2=0:=am Prod.snd u;rw[j,l,h,o];split_ifs with hr
  · rfl
  · have heq:t.1 1=1-t.1 0:=(by linarith);rw[heq,dl hr,zero_div];funext k;fin_cases k<;>simp
 change aN (ao B 1+ao v 1)=0;simp only [map_add,aN,aL,one_smul];rw[sum_univ_three,sum_univ_three];simp only [D,w,y];set a:=ao (v.comp (face 1 0)) (1:Z2);set b:=ao (v.comp (face 1 2)) (1:Z2);set c:=ao (v.comp (face 1 1)) (1:Z2)
 calc (a+b+c)+(a+c+b)=(a+a)+(b+b)+(c+c):=by abel
  _=0:=by simp[aB]
def dt (c:Rl) (j:c^2=1):C(bp,aK 2) :=
 ⟨fun x=>⟨![x.1 1,c*√(1-x.1 0^2-x.1 1^2),x.1 0],by
    have e:√(1-x.1 0^2-x.1 1^2)^2=1-x.1 0^2-x.1 1^2 :=sq_sqrt (by linarith[x.2]);simp[sum_univ_three,iT,j,e]⟩,
  ae (an fun k=>by
   have h:ak (fun x:bp=>x.1 0) :=(af 0).comp ac;have i:ak (fun x:bp=>x.1 1) :=(af 1).comp ac
   fin_cases k
   · exact i
   · exact ar
       (bh ((aO (h.pow 2)).sub (i.pow 2)))
   · exact h) _⟩
def zSph2:aA (aK 2) 2 :=ao ((dt 1 (by norm_num)).comp (bf 1 (by norm_num))) 1 +ao ((dt 1 (by norm_num)).comp (bf (-1) (by norm_num))) 1 +(ao ((dt (-1) (by norm_num)).comp (bf 1 (by norm_num))) 1 +ao ((dt (-1) (by norm_num)).comp (bf (-1) (by norm_num))) 1)
def cQ:C(aK 1,aK 2) :=
 ⟨fun v=>⟨![v.1 1,0,v.1 0],by
    have:=v.2;simp[sum_univ_two] at this;simp[sum_univ_three];linarith⟩,
  ae (an fun k=>by
   fin_cases k<;>dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
     cons_val_zero,cons_val_one,cons_val]
   · exact(af 1).comp ac
   · exact ag
   · exact(af 0).comp ac)
   (fun u=>by have:=u.2;simp[sum_univ_two,sum_univ_three] at this ⊢;linarith)⟩
lemma fh (e:Rl) (o:e^2=1) :
  aN (ao ((dt e o).comp (bf 1 (by norm_num))) 1 +ao ((dt e o).comp (bf (-1) (by norm_num))) 1) =ab cQ dj:=by
 let B:=(dt e o).comp (bf 1 (by norm_num));let q:=(dt e o).comp (bf (-1) (by norm_num))
 have A:∀ (s:Rl) (D:s^2=1),((dt e o).comp (bf s D)).comp (face 1 0) =cQ.comp (ds s D):=fun s D=>by
  ext t k;have K:((face 1 0) t).1 0=0:=(by rw[cc];simp);have L:((face 1 0) t).1 2=t.1 1:=by rw[cc];simp[sum_univ_two]
  have F:(s*1*cos (pi*(t.1 1/1)))^2 +(s*1*sin (pi*(t.1 1/1)))^2=1:=by
    calc _=s^2*(cos (pi*(t.1 1/1))^2 +
        sin (pi*(t.1 1/1))^2):=by ring
       _=1:=by rw[D,dm,one_mul]
  have w:1-(s*cos (pi*t.1 1))^2 -(s*sin (pi*t.1 1))^2=0:=by
    have:(s*cos (pi*t.1 1))^2+(s*sin (pi*t.1 1))^2=1:=by simpa using F
    linarith
  fin_cases k<;>simp[dt,bf,cQ,ds,K,L,w]
 have v:B.comp (face 1 1)=q.comp (face 1 2):=by
  refine aM fun t=>am (dt e o) (ah ?_);have u:t.1 0+t.1 1=1:=(by simpa[sum_univ_two] using t.2.2);have h:((face 1 1) t).1 0=t.1 0:=(by rw[cc];simp[sum_univ_two,succAbove]);have j:((face 1 1) t).1 2=t.1 1:=(by rw[cc];simp[sum_univ_two,succAbove]);have i:((face 1 2) t).1 0=t.1 0:=(by rw[cc];simp[sum_univ_two,succAbove]);have l:((face 1 2) t).1 2=0:=by rw[cc];simp[sum_univ_two,succAbove]
  change (if 1-((face 1 1) t).1 0=0 then (0:Fin 2->Rl) else _) =
    (if 1-((face 1 2) t).1 0=0 then (0:Fin 2->Rl) else _)
  rw[h,j,i,l];split_ifs with hr
  · rfl
  · rw[show t.1 1=1-t.1 0 from by linarith,dl hr,zero_div];funext k;fin_cases k<;>simp
 have y:B.comp (face 1 2)=q.comp (face 1 1):=by
  refine aM fun t=>am (dt e o) (ah ?_);have u:t.1 0+t.1 1=1:=(by simpa[sum_univ_two] using t.2.2);have h:((face 1 1) t).1 0=t.1 0:=(by rw[cc];simp[sum_univ_two,succAbove]);have j:((face 1 1) t).1 2=t.1 1:=(by rw[cc];simp[sum_univ_two,succAbove]);have i:((face 1 2) t).1 0=t.1 0:=(by rw[cc];simp[sum_univ_two,succAbove]);have l:((face 1 2) t).1 2=0:=by rw[cc];simp[sum_univ_two,succAbove]
  change (if 1-((face 1 2) t).1 0=0 then (0:Fin 2->Rl) else _) =
    (if 1-((face 1 1) t).1 0=0 then (0:Fin 2->Rl) else _)
  rw[i,l,h,j];split_ifs with hr
  · rfl
  · rw[show t.1 1=1-t.1 0 from by linarith,dl hr,zero_div];funext k;fin_cases k<;>simp
 change aN (ao B 1+ao q 1)=_;simp only [map_add,aN,aL,one_smul,dj,ab,lmapDomain_apply,bA];rw[sum_univ_three,sum_univ_three];rw[v,y,show B.comp (face 1 0)=cQ.comp (ds 1 (by norm_num)) from A 1 (by norm_num),show q.comp (face 1 0)=cQ.comp (ds (-1) (by norm_num)) from A (-1) (by norm_num)];set G:=ao (cQ.comp (ds 1 (by norm_num))) (1:Z2);set H:=ao (cQ.comp (ds (-1) (by norm_num))) (1:Z2);set b:=ao (q.comp (face 1 2)) (1:Z2);set c:=ao (q.comp (face 1 1)) (1:Z2)
 calc (G+b+c)+(H+c+b)=G+H+(b+b)+(c+c):=by abel
  _=G+H:=by simp[aB]
lemma bdry_zSph2:aN zSph2=0:=by unfold zSph2;rw[map_add,fh 1 (by norm_num),fh (-1) (by norm_num),aB]
lemma fI (O:dK) :
   let U:Set (aK 2) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 2) := {u|(-1:Rl)*u.1 1>-1/2}
   (∀ (z:aA (aK 2) 2) (o:aA U 2) (l:aA V 2) (d:aA (U∩V:Set (aK 2)) 1),ax z (ab (aj U) o+ab (aj V) l) ->ab (aj (U∩V:Set (aK 2))) d=aN (ab (aj U) o) ->ab (aj (U∩V:Set (aK 2))) d=aN (ab (aj V) l) ->ax d 0->ax z 0) ∧
   (∃ (i:aA U 2) (h:aA V 2) (c:C(aK 1,(U∩V:Set (aK 2)))),(aj (U∩V:Set (aK 2))).comp c=cQ ∧zSph2=ab (aj U) i+ab (aj V) h ∧ab (aj (U∩V:Set (aK 2))) (ab c dj) =aN (ab (aj U) i) ∧ab (aj (U∩V:Set (aK 2))) (ab c dj) =aN (ab (aj V) h)):=by
 intro U V;obtain⟨pU,HU,K,L⟩:=cB 2 1 1 (by norm_num);obtain⟨pV,HV,Q,P⟩:=cB 2 1 (-1) (by norm_num);let D:C((U∩V:Set (aK 2)),U):=⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩;let B:C((U∩V:Set (aK 2)),V):=⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩;refine⟨fun z o l d q W H Y=>?_,?_⟩
 · obtain⟨b,Z⟩:=Y;rw[add_zero] at Z
   have hU':aN (o+ab D b)=0:=d4 U 1 (by
     rw[map_zero,map_add,map_add,←O.be (aj _),←W,←Z,O.be D,←O.aI,show(aj U).comp D=aj (U∩V:Set (aK 2)) from rfl,aB])
   have hV':aN (l+ab B b)=0:=d4 V 1 (by
     rw[map_zero,map_add,map_add,←O.be (aj _),←H,←Z,O.be B,←O.aI,show(aj V).comp B=aj (U∩V:Set (aK 2)) from rfl,aB])
   have S:ab (aj U) o+ab (aj V) l =ab (aj U) (o+ab D b)+ab (aj V) (l+ab B b):=by
     simp only [map_add,←O.aI,show(aj U).comp D=aj (U∩V:Set (aK 2)) from rfl,show(aj V).comp B=aj (U∩V:Set (aK 2)) from rfl];set x:=ab (aj (U∩V:Set (aK 2))) b
     calc ab (aj U) o+ab (aj V) l
       = ab (aj U) o+ab (aj V) l+(x+x):=by rw[aB,add_zero]
      _=_:=by abel
   refine q.trans ?_;rw[S];have F:=ax.map O (aj U) ((O.dO pU HU K L).2 _ hU');have A:=ax.map O (aj V) ((O.dO pV HV Q P).2 _ hV');rw[map_zero] at F A;simpa using F.add A
 · let w (s:Rl) (j:s^2=1):bX U 2 :=
     have G:∀t,dt 1 (by norm_num) (bf s j t)∈U:=fun t=>by
       change (1:Rl)*(1*√_)>-1/2;linarith[dQ (1-(bf s j t).1 0^2 -(bf s j t).1 1^2)]
     ⟨fun t=>⟨dt 1 (by norm_num) (bf s j t),G t⟩,((dt 1 (by norm_num)).comp (bf s j)).continuous.subtype_mk G⟩
   let y (s:Rl) (j:s^2=1):bX V 2 :=
     have G:∀t,dt (-1) (by norm_num) (bf s j t)∈V:=fun t=>by
       change (-1:Rl)*((-1)*√_)>-1/2;linarith[dQ (1-(bf s j t).1 0^2 -(bf s j t).1 1^2)]
     ⟨fun t=>⟨dt (-1) (by norm_num) (bf s j t),G t⟩,((dt (-1) (by norm_num)).comp (bf s j)).continuous.subtype_mk G⟩
   have heqUV_m:∀v:aK 1,cQ v∈U∩V:=fun _ =>
     ⟨show(1:Rl)*(0:Rl)>-1/2 by norm_num,show(-1:Rl)*(0:Rl)>-1/2 by norm_num⟩
   let c:C(aK 1,(U∩V:Set (aK 2))) :=
     ⟨fun v=>⟨cQ v,heqUV_m v⟩,cQ.continuous.subtype_mk heqUV_m⟩
   let i:aA U 2:=ao (w 1 (by norm_num)) 1 +ao (w (-1) (by norm_num)) 1;let h:aA V 2:=ao (y 1 (by norm_num)) 1 +ao (y (-1) (by norm_num)) 1;have e:(aj (U∩V:Set (aK 2))).comp c=cQ:=rfl;have F:ab (aj U) i =ao ((dt 1 (by norm_num)).comp (bf 1 (by norm_num))) 1 +ao ((dt 1 (by norm_num)).comp (bf (-1) (by norm_num))) 1:=(by simp only [i,map_add,ab,lmapDomain_apply,bA];rfl);have A:ab (aj V) h =ao ((dt (-1) (by norm_num)).comp (bf 1 (by norm_num))) 1 +ao ((dt (-1) (by norm_num)).comp (bf (-1) (by norm_num))) 1:=(by simp only [h,map_add,ab,lmapDomain_apply,bA];rfl);refine⟨i,h,c,e,by rw[F,A];rfl,?_,?_⟩
   · rw[←O.aI,e,F];exact(fh 1 (by norm_num)).symm
   · rw[←O.aI,e,A];exact(fh (-1) (by norm_num)).symm
lemma sph2_H2_span (O:dK) (z:aA (aK 2) 2) (hz:aN z=0) :
   ax z 0∨ax z zSph2:=by
 let U:Set (aK 2) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 2) := {u|(-1:Rl)*u.1 1>-1/2};have S:ak (fun u:aK 2=>u.1 1) :=(af 1).comp ac;have hU:IsOpen U:=bV ag (ar S);have hV:IsOpen V:=bV ag (ar S)
 have L:∀u:aK 2,u∈U∨u∈V:=fun u=>by
   by_cases h:u.1 1>-1/2
   · left;change (1:Rl)*u.1 1>-1/2;linarith
   · right;change (-1:Rl)*u.1 1>-1/2;linarith
 obtain⟨j,W,Q,c,A,o,K,H⟩:=fI O
 have B:ak (fun u:aK 2 =>(⟨![u.1 1,u.1 2,u.1 0],by
       have:=u.2;simp[sum_univ_three] at this ⊢;linarith⟩:aK 2)) :=
   ae (an fun k=>by
     fin_cases k<;>dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
       cons_val_zero,cons_val_one,cons_val]
     · exact(af 1).comp ac
     · exact(af 2).comp ac
     · exact(af 0).comp ac) _
 have F:ak (fun u:aK 2 =>(⟨![u.1 2,u.1 0,u.1 1],by
       have:=u.2;simp[sum_univ_three] at this ⊢;linarith⟩:aK 2)) :=
   ae (an fun k=>by
     fin_cases k<;>dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
       cons_val_zero,cons_val_one,cons_val]
     · exact(af 2).comp ac
     · exact(af 0).comp ac
     · exact(af 1).comp ac) _
 let q:C((U∩V:Set (aK 2)),{u:aK 2 // (-1/2:Rl)< u.1 0∧u.1 0<1/2}) :=
   ⟨fun x=>⟨⟨![x.1.1 1,x.1.1 2,x.1.1 0],by
       have:=x.1.2;simp[sum_univ_three] at this ⊢;linarith⟩,
     by have h:(1:Rl)*x.1.1 1>-1/2:=x.2.1;change (-1/2:Rl)< x.1.1 1;linarith,
     by have h:(-1:Rl)*x.1.1 1>-1/2:=x.2.2;change x.1.1 1<1/2;linarith⟩,
    ae (B.comp ac) _⟩
 let l:C({u:aK 2 // (-1/2:Rl)< u.1 0∧u.1 0<1/2},(U∩V:Set (aK 2))) :=
   ⟨fun b=>⟨⟨![b.1.1 2,b.1.1 0,b.1.1 1],by
       have:=b.1.2;simp[sum_univ_three] at this ⊢;linarith⟩,
     show(1:Rl)*b.1.1 0>-1/2 by linarith[b.2.1],
     show(-1:Rl)*b.1.1 0>-1/2 by linarith[b.2.2]⟩,
    ae (F.comp ac) _⟩
 have a0:l.comp q=bt _:=by ext x k;fin_cases k<;>rfl
 let e:=eY 1
 have av:l.comp e.invFun=c:=aM fun v=>ah (ah
   (funext fun k=>by
     have hk:=am (fun u:aK 2=>u.1 k) (ap (am DFunLike.coe A) v);have hk':(c v).1.1 k=(cQ v).1 k:=hk;change (l (e.invFun v)).1.1 k=(c v).1.1 k;rw[hk'];fin_cases k<;>(dsimp [l,e,eY,cQ];try rfl)))
 obtain⟨zU,Z,d,w,G,P⟩:=O.h7 hU hV L z hz
 have Y:aN d=0:=d4 (U∩V:Set (aK 2)) 0 (by
   rw[map_zero,←O.be,G,O.bdry_bdry])
 have i:ax d (ab c (ab e.toFun (ab q d))):=by
   have h1:=ax.map O l (e.homol_inv_to O (z:=ab q d)
     (by rw[O.be,Y,map_zero]))
   rwa[←O.aI,a0,O.e6,←O.aI,av] at h1
 rcases jy O (ab e.toFun (ab q d))
     (by rw[O.be,O.be,Y,map_zero,map_zero]) with h0|h1
 · left;refine j z zU Z d w G P (i.trans ?_);simpa using ax.map O c h0
 · right;have y:ax d (ab c dj):=i.trans (ax.map O c h1);have D:ax (d+ab c dj) 0:=by simpa[aB] using y.add (ax.refl (ab c dj))
   refine ev (j (z+zSph2) (zU+W) (Z+Q)
     (d+ab c dj) ?_ ?_ ?_ D)
   · have heq':ab (aj U) (zU+W)+ab (aj V) (Z+Q) =(ab (aj U) zU+ab (aj V) Z)+zSph2:=(by rw[o,map_add,map_add];abel);rw[heq'];exact w.add (ax.refl zSph2)
   · rw[map_add,map_add,map_add,G,K]
   · rw[map_add,map_add,map_add,P,H]
def ct (sign:Bool):Rl:=if sign then 1 else -1
def cn (sign:Bool):C(jf,aK 2) :=
 ⟨lift (fun u:aK 2 =>
     ⟨![ct sign*(2*u.1 1*u.1 2),ct sign*(1-2*u.1 2^2),ct sign*(2*u.1 0*u.1 2)],by
       have j:u.1 0^2+u.1 1^2+u.1 2^2=1:=(by simpa[sum_univ_three] using u.2);have hε:ct sign^2=1:=(by cases sign<;>norm_num[ct]);rw[sum_univ_three];dsimp only [cons_val_zero,cons_val_one,cons_val]
       calc _=ct sign^2*(4*(u.1 0^2+u.1 1^2)*u.1 2^2 +
             (1-2*u.1 2^2)^2):=by ring
         _=1:=by rw[hε,show u.1 0^2+u.1 1^2=1-u.1 2^2 from by linarith];ring⟩)
   (fun a b h=>by
     apply ah;funext k;rcases h with e|e
     · fin_cases k<;>simp[e]
     · fin_cases k<;>simp[e]),
  continuous_coinduced_dom.mpr (ae (an fun k=>by
    have c:∀i:Fin 3,ak (fun u:aK 2=>u.1 i) :=fun i=>(af i).comp ac
    fin_cases k
    · exact ar ((ar (c 1)).mul (c 2))
    · exact ar (aO (ar ((c 2).pow 2)))
    · exact ar ((ar (c 0)).mul (c 2))) _)⟩
lemma i3 (O:dK) :
   ax (ab (cn true) zRP2) zSph2:=by
 let ρ:Rl:=1/√2;have hρ0:0≤ρ:=(by positivity);have hρ1:ρ≤1:=(by dsimp [ρ];rw[i8 (by positivity),←sqrt_one];exact Real.sqrt_le_sqrt (by norm_num));have hρ2:ρ^2=1/2:=by dsimp [ρ];rw[fG,one_pow,sq_sqrt (by norm_num)]
 let e:aD Rl (Fin 3):=⟨![1,0,0],fun i=>by fin_cases i<;>norm_num,
   by simp[sum_univ_three]⟩
 let v:aD Rl (Fin 3):=⟨![0,1,0],fun i=>by fin_cases i<;>norm_num,
   by simp[sum_univ_three]⟩
 let o:aD Rl (Fin 3):=⟨![0,0,1],fun i=>by fin_cases i<;>norm_num,
   by simp[sum_univ_three]⟩
 let j:aD Rl (Fin 3):=⟨![1-ρ,ρ,0],
   fun i=>by fin_cases i<;>dsimp<;>linarith,by simp[sum_univ_three]⟩
 let l:aD Rl (Fin 3):=⟨![1-ρ,0,ρ],
   fun i=>by fin_cases i<;>dsimp<;>linarith,by simp[sum_univ_three]⟩
 let c (p:Fin 3->aD Rl (Fin 3)):bX (aD Rl (Fin 3)) 2 :=
   ⟨fun t=>⟨fun i=>∑a:Fin 3,t.1 a*(p a).1 i,fun i=>ew fun a _=>cm (t.2.1 a) ((p a).2.1 i),by
       rw[cg];simp_rw[←mul_sum,(p _).2.2,mul_one];exact t.2.2⟩,
    ae (an fun i=>continuous_finsetSum _ fun a _ =>((af a).comp ac).mul ag) _⟩
 let q (p:Fin 4->aD Rl (Fin 3)):bX (aD Rl (Fin 3)) 3 :=
   ⟨fun t=>⟨fun i=>∑a:Fin 4,t.1 a*(p a).1 i,fun i=>ew fun a _=>cm (t.2.1 a) ((p a).2.1 i),by
       rw[cg];simp_rw[←mul_sum,(p _).2.2,mul_one];exact t.2.2⟩,
    ae (an fun i=>continuous_finsetSum _ fun a _ =>((af a).comp ac).mul ag) _⟩
 have Q:∀ (p:Fin 4->aD Rl (Fin 3)) (r:Fin 4),(q p).comp (face 2 r)=c (p∘r.succAbove):=fun p r=>by
   ext t i;change (∑a:Fin 4,(bQ r.succAbove t).1 a*(p a).1 i) =∑b:Fin 3,t.1 b*(p (r.succAbove b)).1 i;have dy:∀a:Fin 4,(bQ r.succAbove t).1 a =∑b:Fin 3,if r.succAbove b=a then t.1 b else 0:=cc 2 r t;simp_rw[dy,sum_mul,ite_mul,zero_mul];rw[cg];simp
 have bc:c ![e,v,o]=bt _:=by
   ext t i;change (∑a:Fin 3,t.1 a*(![e,v,o] a).1 i)=t.1 i
   fin_cases i<;>simp[sum_univ_three,e,v,o]
 let P:bX (aK 2) 2:=(cn true).comp (aZ.comp (bf 1 (by norm_num)));let G:bX (aK 2) 2 :=(cn true).comp (aZ.comp (bf (-1) (by norm_num)))
 have cR:P.comp (c ![e,j,v])=G.comp (c ![e,l,o]):=by
   refine aM fun t=>am (fun d=>cn true (aZ d)) (ah ?_);have h0:((c ![e,j,v]) t).1 0=((c ![e,l,o]) t).1 0:=(by simp[c,sum_univ_three,e,v,o,j,l]);have db:((c ![e,j,v]) t).1 2=0:=(by simp[c,sum_univ_three,e,v,j]);have cW:((c ![e,l,o]) t).1 2=1-((c ![e,l,o]) t).1 0:=by have K:t.1 0+t.1 1+t.1 2=1:=(by simpa[sum_univ_three] using t.2.2);change ∑a:Fin 3,t.1 a*(![e,l,o] a).1 2 =1-∑a:Fin 3,t.1 a*(![e,l,o] a).1 0;simp[sum_univ_three,e,l,o];linarith
   change (if 1-((c ![e,j,v]) t).1 0=0 then (0:Fin 2->Rl) else _) =
     (if 1-((c ![e,l,o]) t).1 0=0 then (0:Fin 2->Rl) else _)
   rw[h0,db,cW];split_ifs with hr
   · rfl
   · rw[zero_div,dl hr];funext k;fin_cases k<;>simp
 have cL:P.comp (c ![e,l,o])=G.comp (c ![e,j,v]):=by
   refine aM fun t=>am (fun d=>cn true (aZ d)) (ah ?_);have h0:((c ![e,l,o]) t).1 0=((c ![e,j,v]) t).1 0:=(by simp[c,sum_univ_three,e,v,o,j,l]);have cW:((c ![e,j,v]) t).1 2=0:=(by simp[c,sum_univ_three,e,v,j]);have db:((c ![e,l,o]) t).1 2=1-((c ![e,l,o]) t).1 0:=by have K:t.1 0+t.1 1+t.1 2=1:=(by simpa[sum_univ_three] using t.2.2);change ∑a:Fin 3,t.1 a*(![e,l,o] a).1 2 =1-∑a:Fin 3,t.1 a*(![e,l,o] a).1 0;simp[sum_univ_three,e,l,o];linarith
   change (if 1-((c ![e,l,o]) t).1 0=0 then (0:Fin 2->Rl) else _) =
     (if 1-((c ![e,j,v]) t).1 0=0 then (0:Fin 2->Rl) else _)
   rw[db,h0,cW];split_ifs with hr
   · rfl
   · rw[zero_div,dl hr];funext k;fin_cases k<;>simp
 let L:aA (aK 2) 2 :=ao (P.comp (c ![e,j,l])) 1 +ao (G.comp (c ![e,j,l])) 1;let D:aA (aK 2) 2 :=ao (P.comp (c ![j,v,o])) 1 +ao (P.comp (c ![j,l,o])) 1 +ao (G.comp (c ![j,v,o])) 1 +ao (G.comp (c ![j,l,o])) 1
 have av:ax (ab (cn true) zRP2) (D+L):=by
   let w:aA (aK 2) 3 :=ao (P.comp (q ![e,j,v,o])) 1 +ao (P.comp (q ![e,j,l,o])) 1 +ao (G.comp (q ![e,j,v,o])) 1 +ao (G.comp (q ![e,j,l,o])) 1
   have bu:∀ (q0 q1 q2 q3:aD Rl (Fin 3)),(![q0,q1,q2,q3]∘(0:Fin 4).succAbove=![q1,q2,q3]) ∧(![q0,q1,q2,q3]∘(1:Fin 4).succAbove=![q0,q2,q3]) ∧(![q0,q1,q2,q3]∘(2:Fin 4).succAbove=![q0,q1,q3]) ∧(![q0,q1,q2,q3]∘(3:Fin 4).succAbove=![q0,q1,q2]):=fun _ _ _ _=>by
     refine⟨?_,?_,?_,?_⟩<;>(funext k;fin_cases k<;>rfl)
   refine⟨w,?_⟩
   have Z:∀g:bX (aK 2) 2,aN (ao (g.comp (q ![e,j,v,o])) 1 +ao (g.comp (q ![e,j,l,o])) 1) =ao g 1+ao (g.comp (c ![e,j,l])) 1 +ao (g.comp (c ![j,v,o])) 1 +ao (g.comp (c ![j,l,o])) 1 +ao (g.comp (c ![e,j,v])) 1 +ao (g.comp (c ![e,l,o])) 1:=fun g=>by
     obtain⟨a0,a1,a2,a3⟩:=bu e j v o;obtain⟨b0,b1,b2,b3⟩:=bu e j l o;simp only [map_add,aN,aL,one_smul];rw[sum_univ_four,sum_univ_four];simp only [comp_assoc,Q,a0,a1,a2,a3,b0,b1,b2,b3,bc,ContinuousMap.comp_id];set d:=ao (g.comp (c ![e,j,o])) (1:Z2);have hd:d+d=0:=aB d
     calc _=ao g 1+ao (g.comp (c ![e,j,l])) 1 +
           ao (g.comp (c ![j,v,o])) 1 +
           ao (g.comp (c ![j,l,o])) 1 +
           ao (g.comp (c ![e,j,v])) 1 +
           ao (g.comp (c ![e,l,o])) 1+(d+d):=by abel
       _=_:=by rw[hd,add_zero]
   have hw:w=(ao (P.comp (q ![e,j,v,o])) 1 +ao (P.comp (q ![e,j,l,o])) 1) +(ao (G.comp (q ![e,j,v,o])) 1 +
       ao (G.comp (q ![e,j,l,o])) 1):=by dsimp [w];abel
   have fk:ab (cn true) zRP2=ao P 1+ao G 1:=(by simp only [zRP2,map_add,ab,lmapDomain_apply,bA];rfl);rw[hw,map_add,Z P,Z G,cR,cL,fk];dsimp only [L,D];set r1:=ao (G.comp (c ![e,l,o])) (1:Z2);set r2:=ao (G.comp (c ![e,j,v])) (1:Z2)
   calc _=(ao P 1+ao G 1)+(D+L) +
         (r1+r1)+(r2+r2):=by dsimp only [L,D];abel
     _=_:=by rw[aB,aB,add_zero,add_zero]
 let U:Set (aK 2) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 2) := {u|(-1:Rl)*u.1 1>-1/2}
 have B:∀ (s:Rl) (K:s^2=1) (t:aD Rl (Fin 3)),((cn true) (aZ (bf s K t))).1 1=2*(1-t.1 0)^2-1:=by
   intro s K t
   have fX:(bf s K t).1 0^2+(bf s K t).1 1^2=(1-t.1 0)^2:=by
     dsimp [bf];split_ifs with hr
     · rw[hr];simp
     · dsimp
       calc _=s^2*(1-t.1 0)^2*(cos (pi*(t.1 2/(1-t.1 0)))^2 +
           sin (pi*(t.1 2/(1-t.1 0)))^2):=by ring
         _=(1-t.1 0)^2:=by rw[K,dm,one_mul,mul_one]
   have e2:√(1-(bf s K t).1 0^2-(bf s K t).1 1^2)^2 =1-(1-t.1 0)^2:=(by rw[sq_sqrt (by linarith[(bf s K t).2])];linarith);change ct true*(1-2*√_^2)=_;rw[e2];dsimp [ct];ring
 have bj:∀ (g:bX (aK 2) 2),g=P.comp (c ![e,j,l])∨g=G.comp (c ![e,j,l]) -> ∀t,g t∈V:=by
   rintro g (rfl|rfl) t <;>
     (change (-1:Rl)*((cn true) (aZ (bf _ _ _))).1 1>-1/2;
      rw[B];have K:t.1 0+t.1 1+t.1 2=1:=(by simpa[sum_univ_three] using t.2.2);have hr:1-((c ![e,j,l]) t).1 0=(t.1 1+t.1 2)*ρ:=by change 1-∑a:Fin 3,t.1 a*(![e,j,l] a).1 0=_;simp[sum_univ_three,e,j,l];nlinarith
      have e1:(1-((c ![e,j,l]) t).1 0)^2≤ρ^2:=by
        rw[hr,iT];exact mul_le_of_le_one_left (aq ρ)
          (by nlinarith[t.2.1 0,t.2.1 1,t.2.1 2])
      rw[hρ2] at e1;linarith)
 have F:∀ (p:Fin 3->aD Rl (Fin 3)),(p=![j,v,o]∨p=![j,l,o]) -> ∀ (s:Rl) (K:s^2=1) (t:aD Rl (Fin 3)),((cn true) (aZ (bf s K (c p t))))∈U:=by
   intro p hp s K t;change (1:Rl)*_>-1/2;rw[B];have c0:t.1 0+t.1 1+t.1 2=1:=by simpa[sum_univ_three] using t.2.2
   have fn:ρ≤1-(c p t).1 0:=by
     rcases hp with rfl|rfl
     · have he:(c ![j,v,o] t).1 0=t.1 0*(1-ρ):=(by simp[c,sum_univ_three,j,v,o]);rw[he];nlinarith[t.2.1 0,t.2.1 1,t.2.1 2,hρ0,hρ1]
     · have he:(c ![j,l,o] t).1 0=(t.1 0+t.1 1)*(1-ρ):=(by simp[c,sum_univ_three,j,l,o];ring);rw[he];nlinarith[t.2.1 0,t.2.1 1,t.2.1 2,hρ0,hρ1]
   have fq:ρ^2≤(1-(c p t).1 0)^2:=sq_le_sq' (by linarith) fn;rw[hρ2] at fq;linarith
 let A {W:Set (aK 2)} (g:bX (aK 2) 2) (hg:∀t,g t∈W):bX W 2 :=
   ⟨fun t=>⟨g t,hg t⟩,g.continuous.subtype_mk _⟩
 let zV:aA V 2 :=ao (A _ (bj _ (ce rfl))) 1 +ao (A _ (bj _ (cy rfl))) 1;let zU:aA U 2 :=ao (A (P.comp (c ![j,v,o])) (F _ (ce rfl) 1 (by norm_num))) 1 +ao (A (P.comp (c ![j,l,o])) (F _ (cy rfl) 1 (by norm_num))) 1 +ao (A (G.comp (c ![j,v,o])) (F _ (ce rfl) (-1) (by norm_num))) 1 +ao (A (G.comp (c ![j,l,o])) (F _ (cy rfl) (-1) (by norm_num))) 1;have S:ab (aj V) zV=L:=(by simp only [zV,L,ab,map_add,lmapDomain_apply,bA];rfl);have H:ab (aj U) zU=D:=by simp only [zU,D,ab,map_add,lmapDomain_apply,bA];rfl
 have Y:aN L=ab cQ dj:=by
   have hρ_ne:ρ≠0:=by positivity
   have dR:∀ (s:Rl) (K:s^2=1),(((cn true).comp (aZ.comp (bf s K))).comp
         (c ![e,j,l])).comp (face 1 0)=cQ.comp (ds s K):=fun s K=>by
     ext t k;have c0:t.1 0+t.1 1=1:=(by simpa[sum_univ_two] using t.2.2);have h0:1-(c ![e,j,l] ((face 1 0) t)).1 0=ρ:=(by change 1-∑a:Fin 3,(bQ (0:Fin 3).succAbove t).1 a *(![e,j,l] a).1 0=ρ;simp_rw[show ∀a,(stdSimplex.map (0:Fin 3).succAbove t).1 a=((face 1 0) t).1 a from fun _=>rfl,cc];simp[sum_univ_three,sum_univ_two,succAbove,e,j,l];linear_combination (ρ-1)*c0);have h2:(c ![e,j,l] ((face 1 0) t)).1 2=t.1 1*ρ:=(by change ∑a:Fin 3,(bQ (0:Fin 3).succAbove t).1 a *(![e,j,l] a).1 2=_;simp_rw[show ∀a,(stdSimplex.map (0:Fin 3).succAbove t).1 a=((face 1 0) t).1 a from fun _=>rfl,cc];simp[sum_univ_three,sum_univ_two,succAbove,e,j,l]);let x:=bf s K (c ![e,j,l] ((face 1 0) t))
     have eV:x.1 0=s*ρ*cos (pi*t.1 1):=by
       change (if 1-(c ![e,j,l] ((face 1 0) t)).1 0=0 then (0:Fin 2->Rl)
         else _) 0=_
       rw[h0,h2,aR hρ_ne,mul_div_cancel_right₀ _ hρ_ne];rfl
     have d0:x.1 1=s*ρ*sin (pi*t.1 1):=by
       change (if 1-(c ![e,j,l] ((face 1 0) t)).1 0=0 then (0:Fin 2->Rl)
         else _) 1=_
       rw[h0,h2,aR hρ_ne,mul_div_cancel_right₀ _ hρ_ne];rfl
     have dp:√(1-x.1 0^2-x.1 1^2)=ρ:=by
       have:1-x.1 0^2-x.1 1^2=ρ^2:=by
         rw[eV,d0]
         calc _=1-s^2*ρ^2*(cos (pi*t.1 1)^2 +
             sin (pi*t.1 1)^2):=by ring
           _=ρ^2:=by rw[K,dm,hρ2];norm_num
       rw[this,sqrt_sq hρ0]
     have h2ρ:2*ρ^2=1:=by rw[hρ2];norm_num
     fin_cases k
     · change (1:Rl)*(2*x.1 1*√(1-x.1 0^2-x.1 1^2)) =s*sin (pi*t.1 1);rw[dp,d0];linear_combination s*sin (pi*t.1 1)*h2ρ
     · change (1:Rl)*(1-2*√(1-x.1 0^2-x.1 1^2)^2)=0;rw[dp];linarith
     · change (1:Rl)*(2*x.1 0*√(1-x.1 0^2-x.1 1^2)) =s*cos (pi*t.1 1);rw[dp,eV];linear_combination s*cos (pi*t.1 1)*h2ρ
   have eW:∀t:aD Rl (Fin 2),(1-(c ![e,j,l] ((face 1 1) t)).1 0=t.1 1*ρ ∧(c ![e,j,l] ((face 1 1) t)).1 2=t.1 1*ρ) ∧(1-(c ![e,j,l] ((face 1 2) t)).1 0=t.1 1*ρ ∧(c ![e,j,l] ((face 1 2) t)).1 2=0):=fun t=>by
     have c0:t.1 0+t.1 1=1:=(by simpa[sum_univ_two] using t.2.2);have fc:(2:Fin 3).succAbove 1=1:=rfl;refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
     · dsimp only [c,coe_mk];simp_rw[cc];simp[sum_univ_three,sum_univ_two,e,j,l];nlinarith
     · dsimp only [c,coe_mk];simp_rw[cc];simp[sum_univ_three,sum_univ_two,e,j,l]
     · dsimp only [c,coe_mk];simp_rw[cc];simp[sum_univ_three,sum_univ_two,fc,e,j,l];nlinarith
     · dsimp only [c,coe_mk];simp_rw[cc];simp[sum_univ_three,sum_univ_two,e,j,l]
   have du:(P.comp (c ![e,j,l])).comp (face 1 1) =(G.comp (c ![e,j,l])).comp (face 1 2):=by
     refine aM fun t=>am (fun d=>cn true (aZ d)) (ah ?_);obtain⟨⟨c2,cV⟩,⟨da,c1⟩⟩:=eW t
     change (if 1-(c ![e,j,l] ((face 1 1) t)).1 0=0 then (0:Fin 2->Rl) else _) =
       (if 1-(c ![e,j,l] ((face 1 2) t)).1 0=0 then (0:Fin 2->Rl) else _)
     rw[c2,cV,da,c1];split_ifs with hr
     · rfl
     · rw[dl hr,zero_div];funext k;fin_cases k<;>simp
   have dL:(P.comp (c ![e,j,l])).comp (face 1 2) =(G.comp (c ![e,j,l])).comp (face 1 1):=by
     refine aM fun t=>am (fun d=>cn true (aZ d)) (ah ?_);obtain⟨⟨c2,cV⟩,⟨da,c1⟩⟩:=eW t
     change (if 1-(c ![e,j,l] ((face 1 2) t)).1 0=0 then (0:Fin 2->Rl) else _) =
       (if 1-(c ![e,j,l] ((face 1 1) t)).1 0=0 then (0:Fin 2->Rl) else _)
     rw[da,c1,c2,cV];split_ifs with hr
     · rfl
     · rw[dl hr,zero_div];funext k;fin_cases k<;>simp
   have e0:(P.comp (c ![e,j,l])).comp (face 1 0) =cQ.comp (ds 1 (by norm_num)):=dR 1 (by norm_num);have fl:(G.comp (c ![e,j,l])).comp (face 1 0) =cQ.comp (ds (-1) (by norm_num)):=dR (-1) (by norm_num)
   have bi:∀ (x1 x2 y z:aA (aK 2) 1),(x1+y+z)+(x2+z+y)=x1+x2 :=fun x1 x2 y z=>by
       rw[show(x1+y+z)+(x2+z+y)=x1+x2+(y+y)+(z+z) by abel,aB,aB,add_zero,add_zero]
   have Z:∀ σ:bX (aK 2) 2,aN (ao σ (1:Z2)) =ao (σ.comp (face 1 0)) 1+ao (σ.comp (face 1 1)) 1 +ao (σ.comp (face 1 2)) 1:=fun σ=>by
     simp[aN,sum_univ_three,add_assoc]
   have dv:ab cQ dj =ao (cQ.comp (ds 1 (by norm_num))) 1 +ao (cQ.comp (ds (-1) (by norm_num))) 1:=(by simp[dj,ab,Finsupp.mapDomain_add]);rw[show aN L=aN (ao (P.comp (c ![e,j,l])) 1) +aN (ao (G.comp (c ![e,j,l])) 1) from map_add aN _ _,Z,Z,dv,e0,fl,du,dL];exact bi _ _ _ _
 have ba:aN D=ab cQ dj:=by
   rcases av with⟨w,hw⟩
   have h0:=am aN hw;rw[O.bdry_bdry,map_add,O.be,bdry_zRP2,map_zero,zero_add,map_add,Y] at h0
   have:=am (·+ab cQ dj) h0.symm
   simpa[add_assoc,aB] using this
 obtain⟨cU,eU,ej,fw,cs,cw,dz,dw⟩:=fI O
 refine ev (cU (ab (cn true) zRP2+zSph2)
   (zU+eU) (zV+ej) 0 ?_ ?_ ?_ (ax.refl 0))
 · have heq:ab (aj U) (zU+eU)+ab (aj V) (zV+ej) =(D+L)+zSph2:=by
     rw[map_add (ab (aj U)),map_add (ab (aj V)),
       H,S,cw];abel
   rw[heq];exact av.add (ax.refl zSph2)
 · rw[map_zero,map_add,map_add,H,ba,←dz,←O.aI,cs,aB]
 · rw[map_zero,map_add,map_add,S,Y,←dw,←O.aI,cs,aB]
lemma i0 (O:dK) (sign:Bool) :
   ax (ab (cn sign) zRP2) zSph2:=by
 have B:=i3 O
 cases sign
 ·
   let e:C(aK 2,aK 2) :=
     ⟨fun u=>⟨-u.1,by simpa using u.2⟩,ae continuous_subtype_val.neg (fun u=>by simpa using u.2)⟩
   have y:cn false=e.comp (cn true):=by
     ext p k;refine inductionOn p fun u=>?_
     fin_cases k<;>(change ct false*_=-(ct true*_);dsimp [ct];ring)
   rw[y,O.aI];refine(ax.map O e B).trans ?_;obtain⟨P,o,l,h,A,F,H,G⟩:=fI O;let U:Set (aK 2) := {u|(1:Rl)*u.1 1>-1/2};let V:Set (aK 2) := {u|(-1:Rl)*u.1 1>-1/2}
   let q:C(U,V):=⟨fun x=>⟨e x.1,by
     have:=x.2;change (1:Rl)*x.1.1 1>-1/2 at this;change (-1:Rl)*(-x.1.1 1)>-1/2;linarith⟩,
     (e.continuous.comp ac).subtype_mk (fun x=>by
       have:=x.2;change (1:Rl)*x.1.1 1>-1/2 at this;change (-1:Rl)*(-x.1.1 1)>-1/2;linarith)⟩
   let w:C(V,U):=⟨fun x=>⟨e x.1,by
     have:=x.2;change (-1:Rl)*x.1.1 1>-1/2 at this;change (1:Rl)*(-x.1.1 1)>-1/2;linarith⟩,
     (e.continuous.comp ac).subtype_mk (fun x=>by
       have:=x.2;change (-1:Rl)*x.1.1 1>-1/2 at this;change (1:Rl)*(-x.1.1 1)>-1/2;linarith)⟩
   let anti1:C(aK 1,aK 1) :=
     ⟨fun v=>⟨-v.1,by simpa using v.2⟩,ae continuous_subtype_val.neg (fun v=>by simpa using v.2)⟩
   let i:C(aK 1×UI,aK 1) :=
     ⟨fun p =>
       let c:=cos (pi*(p.2:Rl));let s:=sin (pi*(p.2:Rl))
       ⟨![c*p.1.1 0-s*p.1.1 1,s*p.1.1 0+c*p.1.1 1],by
         have hv:p.1.1 0^2+p.1.1 1^2=1:=(by simpa[sum_univ_two] using p.1.2);have Z:c^2+s^2=1:=dm _;rw[sum_univ_two];dsimp only [cons_val_zero,cons_val_one]
         calc _=(c^2+s^2)*(p.1.1 0^2+p.1.1 1^2):=by ring
           _=1:=by rw[Z,hv,mul_one]⟩,
      by
        let Q:aK 1×UI->Fin 2->Rl:=fun p =>![cos (pi*(p.2:Rl))*p.1.1 0-sin (pi*(p.2:Rl))*p.1.1 1,sin (pi*(p.2:Rl))*p.1.1 0+cos (pi*(p.2:Rl))*p.1.1 1];exact ae (an (f:=Q) fun k=>by
        have L:ak (fun p:aK 1×UI=>pi*(p.2:Rl)) :=(ag:ak fun _:aK 1×UI=>pi).mul (aa (aH:ak (Prod.snd:aK 1×UI->UI)));have hc:=continuous_cos.comp L;have hs:=continuous_sin.comp L;have K:ak (fun p:aK 1×UI=>p.1.1) :=aa (az:ak (Prod.fst:aK 1×UI->aK 1));have W:=(af (0:Fin 2)).comp K;have Y:=(af (1:Fin 2)).comp K
        fin_cases k
        · exact(hc.mul W).sub (hs.mul Y)
        · exact(hs.mul W).add (hc.mul Y)) _⟩
   have S:ax dj (ab anti1 dj):=by
     have hh:=O.h8 i j1
     have W:(⟨fun v=>i (v,0),i.continuous.comp (aG ag)⟩:C(aK 1,aK 1)) =
         bt _:=by ext v k;fin_cases k<;>simp[i]
     have Y:(⟨fun v=>i (v,1),i.continuous.comp (aG ag)⟩:C(aK 1,aK 1)) =
         anti1:=by ext v k;fin_cases k<;>simp[i,anti1]
     rwa[W,O.e6,Y] at hh
   have D:ax (ab h (ab anti1 dj+dj)) 0:=by rw[map_add];simpa[aB] using (ax.map O h S.symm).add (ax.refl (ab h dj))
   refine ev (P (ab e zSph2+zSph2)
     (ab w l+o) (ab q o+l)
     (ab h (ab anti1 dj+dj)) ?_ ?_ ?_ D)
   · have heq:ab e zSph2+zSph2 =ab (aj U) (ab w l+o) +ab (aj V) (ab q o+l):=by
       conv_lhs=>rw[F]
       simp only [map_add,←O.aI,show(aj U).comp w=e.comp (aj V) from rfl,show(aj V).comp q=e.comp (aj U) from rfl];abel
     rw[←heq];exact ax.refl _
   · rw[map_add (ab h),map_add (ab (aj _)),map_add (ab (aj U)),map_add aN,←H];refine am (·+_) ?_;have j:e.comp ((aj (U∩V)).comp h) =((aj (U∩V)).comp h).comp anti1:=by rw[A];ext v k;fin_cases k<;>simp[e,anti1,cQ]
     symm
     calc aN (ab (aj U) (ab w l))
         = aN (ab ((aj U).comp w) l):=by rw[←O.aI]
       _=ab e (aN (ab (aj V) l)):=by rw[show(aj U).comp w=e.comp (aj V) from rfl,O.aI,O.be]
       _=ab (e.comp ((aj (U∩V)).comp h)) dj:=by rw[←G,←O.aI (aj (U∩V)) h,←O.aI e]
       _=ab (aj (U∩V)) (ab h (ab anti1 dj)):=by rw[j,O.aI ((aj (U∩V)).comp h) anti1,O.aI (aj (U∩V)) h]
   · rw[map_add (ab h),map_add (ab (aj _)),map_add (ab (aj V)),map_add aN,←G];refine am (·+_) ?_;have j:e.comp ((aj (U∩V)).comp h) =((aj (U∩V)).comp h).comp anti1:=by rw[A];ext v k;fin_cases k<;>simp[e,anti1,cQ]
     symm
     calc aN (ab (aj V) (ab q o))
         = aN (ab ((aj V).comp q) o):=by rw[←O.aI]
       _=ab e (aN (ab (aj U) o)):=by rw[show(aj V).comp q=e.comp (aj U) from rfl,O.aI,O.be]
       _=ab (e.comp ((aj (U∩V)).comp h)) dj:=by rw[←H,←O.aI (aj (U∩V)) h,←O.aI e]
       _=ab (aj (U∩V)) (ab h (ab anti1 dj)):=by rw[j,O.aI ((aj (U∩V)).comp h) anti1,O.aI (aj (U∩V)) h]
 · exact B
def df:aK 2:=⟨![0,1,0],by simp[sum_univ_three]⟩
lemma jw (O:dK) (z:aA (aK 1×aK 2) 1) (hz:aN z=0) :
   let in1:C(aK 1,aK 1×aK 2) :=
     ⟨fun v=>(v,df),aG ag⟩
   ax z 0∨ax z (ab in1 dj):=by
 intro in1;let U0:Set (aK 2) := {u|(1:Rl)*u.1 0>-1/2};let V0:Set (aK 2) := {u|(-1:Rl)*u.1 0>-1/2};let U:Set (aK 1×aK 2) := {p|p.2∈U0};let V:Set (aK 1×aK 2) := {p|p.2∈V0};have S:ak (fun p:aK 1×aK 2=>p.2.1 0) :=(af 0).comp (aa aH);have hU:IsOpen U:=bV ag (ar S);have hV:IsOpen V:=bV ag (ar S)
 have Q:∀p:aK 1×aK 2,p∈U∨p∈V:=fun p=>by
   by_cases h:p.2.1 0>-1/2
   · left;change (1:Rl)*p.2.1 0>-1/2;linarith
   · right;change (-1:Rl)*p.2.1 0>-1/2;linarith
 have A:a9 (U∩V:Set (aK 1×aK 2)):=by
   have l:=dI 1 (by omega);let e:=eY 1;let o:aK 1:=⟨![1,0],by simp[sum_univ_two]⟩
   let c:aK 1->{u:aK 2 // (-1/2:Rl)< u.1 0∧u.1 0<1/2} ->
      (U∩V:Set (aK 1×aK 2)):=fun v b =>
     ⟨(v,b.1),show(1:Rl)*b.1.1 0>-1/2 by linarith[b.2.1],show(-1:Rl)*b.1.1 0>-1/2 by linarith[b.2.2]⟩
   refine PathConnectedSpace.mk ⟨c o (e.invFun o)⟩ fun x y=>?_
   have Y:∀q:(U∩V:Set (aK 1×aK 2)),Joined (c o (e.invFun o)) q:=fun q=>by
     let B:{u:aK 2 // (-1/2:Rl)< u.1 0∧u.1 0<1/2} :=
      ⟨q.1.2,by have:=q.2.1;change (1:Rl)*_>_ at this;linarith,
            by have:=q.2.2;change (-1:Rl)*_>_ at this;linarith⟩
     obtain⟨γ1⟩:=l.joined o q.1.1;obtain⟨γ2⟩:=l.joined o (e.toFun B)
     have bj:Joined (c o (e.invFun o)) (c q.1.1 (e.invFun (e.toFun B))) :=
      ⟨{ toFun := fun s => c (γ1 s) (e.invFun (γ2 s))
         continuous_toFun:=ae
           (γ1.continuous.prodMk (aa
             (e.invFun.continuous.comp γ2.continuous))) _
         source':=by simp[c]
         target':=by simp[c]}⟩
     have a1:Joined (c q.1.1 B) (c q.1.1 (e.invFun (e.toFun B))) :=
      ⟨{ toFun := fun s => c q.1.1 (e.aU (B, s))
         continuous_toFun:=ae
           (continuous_const.prodMk (aa
             (e.aU.continuous.comp (continuous_const.prodMk dW)))) _
         source':=ah (b4 rfl (am bZ (e.cC B)))
         target':=ah (b4 rfl (am bZ (e.c4 B)))}⟩
     exact bj.trans a1.symm
   exact(Y x).symm.trans (Y y)
 have i:∀ (W0:Set (aK 2)) (pW:W0) (HW:C(W0×UI,W0)),(∀x,HW (x,0)=x)->(∀x,HW (x,1)=pW) ->
     let W:Set (aK 1×aK 2) := {p|p.2∈W0}
     ∀w:aA W 1,aN w=0 ->
     ax (ab (aj W) w) 0∨ax (ab (aj W) w) (ab in1 dj):=by
   intro W0 pW HW h0 F W w hw
   let D:iZ W (aK 1) :=
     { toFun := ⟨fun p => p.1.1, cJ ac⟩
       invFun:=⟨fun v=>⟨(v,pW.1),pW.2⟩,(aG ag).subtype_mk _⟩
       aU:=⟨fun q=>⟨(q.1.1.1,(HW (⟨q.1.1.2,q.1.2⟩,q.2)).1),(HW _).2⟩,ae ((cJ
           (aa az)).prodMk
           (aa (HW.continuous.comp
             ((ae (ia
               (aa az)) _).prodMk aH)))) _⟩
       cC:=fun p=>ah (b4 rfl (am bZ (h0 _)))
       c4:=fun p=>ah (b4 rfl (am bZ (F _)))}
   have av:=ax.map O (aj W) (D.homol_inv_to O hw);rcases jy O (ab D.toFun w) (by rw[O.be,hw,map_zero]) with ha|hb
   · left;refine av.trans ?_;simpa using ax.map O (aj W) (ax.map O D.invFun ha)
   · right;have h1':ax (ab (aj W) w) (ab ((aj W).comp D.invFun) dj):=(by rw[O.aI];exact av.trans (ax.map O (aj W) (ax.map O D.invFun hb)));obtain⟨γ⟩:=(dI 2 (by omega)).joined pW.1 df
     let Hγ:C(aK 1×UI,aK 1×aK 2) :=
      ⟨fun q=>(q.1,γ q.2),continuous_fst.prodMk (γ.continuous.comp aH)⟩
     have h2':=O.h8 Hγ j1
     have a3:(⟨fun v=>Hγ (v,0),Hγ.continuous.comp (aG ag)⟩:C(aK 1,aK 1×aK 2)) =
       (aj W).comp D.invFun:=by ext v<;>simp[Hγ,D,aj]
     have bu:(⟨fun v=>Hγ (v,1),Hγ.continuous.comp (aG ag)⟩:C(aK 1,aK 1×aK 2)) =
       in1:=by ext v<;>simp[Hγ,in1]
     rw[a3,bu] at h2';exact h1'.trans h2'
 obtain⟨zU,zV,d,L,Z,a0⟩:=O.h7 hU hV Q z hz;have P:gE d=0:=(by rw[←O.iS (aj (U∩V:Set (aK 1×aK 2))),Z,O.aug0_bdry]);obtain⟨b,hb⟩:=@dK.iu O _ _ A d P
 let K:C((U∩V:Set (aK 1×aK 2)),U) :=
   ⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩
 let G:C((U∩V:Set (aK 1×aK 2)),V) :=
   ⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩
 have hU':aN (zU+ab K b)=0:=d4 U 0 (by
   rw[map_zero,map_add,map_add,←O.be (aj _),←Z,←hb,O.be K,←O.aI,show(aj U).comp K=aj (U∩V:Set (aK 1×aK 2)) from rfl,aB])
 have hV':aN (zV+ab G b)=0:=d4 V 0 (by
   rw[map_zero,map_add,map_add,←O.be (aj _),←a0,←hb,O.be G,←O.aI,show(aj V).comp G=aj (U∩V:Set (aK 1×aK 2)) from rfl,aB])
 have j:ax z (ab (aj U) (zU+ab K b) +ab (aj V) (zV+ab G b)):=by
   refine L.trans ?_
   have heq:ab (aj U) zU+ab (aj V) zV =ab (aj U) (zU+ab K b) +ab (aj V) (zV+ab G b):=by
     simp only [map_add,←O.aI,show(aj U).comp K=aj (U∩V:Set (aK 1×aK 2)) from rfl,show(aj V).comp G=aj (U∩V:Set (aK 1×aK 2)) from rfl];set x:=ab (aj (U∩V:Set (aK 1×aK 2))) b
     calc _=ab (aj U) zU+ab (aj V) zV+(x+x):=by
           rw[aB,add_zero]
      _=_:=by abel
   rw[←heq];exact ax.refl _
 obtain⟨pU,HU,a2,ba⟩:=cB 2 0 1 (by norm_num);obtain⟨pV,HV,bi,bc⟩:=cB 2 0 (-1) (by norm_num)
 rcases i U0 pU HU a2 ba _ hU' with F|F <;>
   rcases i V0 pV HV bi bc _ hV' with h2|h2
 · left;exact j.trans (by simpa using F.add h2)
 · right;exact j.trans (by simpa using F.add h2)
 · right;exact j.trans (by simpa using F.add h2)
 · left;exact j.trans (by simpa[aB] using F.add h2)
def gX :
    let U:Set (aK 2×aK 2) := {p|(1:Rl)*p.2.1 1>-1/2};let V:Set (aK 2×aK 2) := {p|(-1:Rl)*p.2.1 1>-1/2}
    iZ (U∩V:Set (aK 2×aK 2)) (aK 1×aK 2):=by
  intro U V;let h:=eY 1;let B := {u:aK 2 // -1/2< u.1 0∧u.1 0<1/2}
  let c:C((U∩V:Set (aK 2×aK 2)),B) :=
    ⟨fun x=>⟨⟨![x.1.2.1 1,x.1.2.1 2,x.1.2.1 0],
        by have:=x.1.2.2;simp[sum_univ_three] at this ⊢;linarith⟩,
        by have:=x.2.1;change (1:Rl)*x.1.2.1 1>-1/2 at this;dsimp;linarith,
        by have:=x.2.2;change (-1:Rl)*x.1.2.1 1>-1/2 at this;dsimp;linarith⟩,
     ae (ae
       (an (f:=fun x:(U∩V:Set (aK 2×aK 2)) =>![x.1.2.1 1,x.1.2.1 2,x.1.2.1 0]) fun k=>by
         have j:ak (fun x:(U∩V:Set (aK 2×aK 2))=>x.1.2.1) :=aa (ia ac)
         fin_cases k<;>dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
           cons_val_zero,cons_val_one,cons_val]
         · exact(af 1).comp j
         · exact(af 2).comp j
         · exact(af 0).comp j)
       (fun x=>by have:=x.1.2.2;simp[sum_univ_three] at this ⊢;linarith))
       (fun x => ⟨by have := x.2.1; change (1 : Rl) * x.1.2.1 1 > -1 / 2 at this; dsimp; linarith,
         by have:=x.2.2;change (-1:Rl)*x.1.2.1 1>-1/2 at this;dsimp;linarith⟩)⟩
  let e:C(aK 2×B,(U∩V:Set (aK 2×aK 2))) :=
    ⟨fun q=>⟨(q.1,⟨![q.2.1.1 2,q.2.1.1 0,q.2.1.1 1],by
        have:=q.2.1.2;simp[sum_univ_three] at this ⊢;linarith⟩),
       show(1:Rl)*q.2.1.1 0>-1/2 by linarith[q.2.2.1],
       show(-1:Rl)*q.2.1.1 0>-1/2 by linarith[q.2.2.2]⟩,
     ae (continuous_fst.prodMk (ae
       (an (f:=fun q:aK 2×B=>![q.2.1.1 2,q.2.1.1 0,q.2.1.1 1]) fun k=>by
         have l:ak (fun q:aK 2×B=>q.2.1.1) :=aa (aa aH)
         fin_cases k<;>dsimp only [zero_eta,mk_one,reduceFinMk,isValue,
           cons_val_zero,cons_val_one,cons_val]
         · exact(af 2).comp l
         · exact(af 0).comp l
         · exact(af 1).comp l)
       (fun q=>by have:=q.2.1.2;simp[sum_univ_three] at this ⊢;linarith)))
       (fun q=>⟨show(1:Rl)*q.2.1.1 0>-1/2 by linarith[q.2.2.1],show(-1:Rl)*q.2.1.1 0>-1/2 by linarith[q.2.2.2]⟩)⟩
  exact
    { toFun := ⟨fun x => (h.toFun (c x), x.1.1),
        (h.toFun.continuous.comp c.continuous).prodMk (cJ ac)⟩
      invFun:=⟨fun q=>e (q.2,h.invFun q.1),e.continuous.comp (continuous_snd.prodMk (h.invFun.continuous.comp az))⟩
      aU:=⟨fun p=>e (p.1.1.1,h.aU (c p.1,p.2)),e.continuous.comp ((cJ (aa az)).prodMk
          (h.aU.continuous.comp ((c.continuous.comp az).prodMk aH)))⟩
      cC:=fun x=>by
        apply ah;refine b4 rfl (ah (funext fun k=>?_));have i:=am (fun y:B=>y.1.1) (h.cC (c x))
        fin_cases k<;>[exact ap i 2;exact ap i 0;exact ap i 1]
      c4:=fun x=>by
        apply ah;refine b4 rfl (ah (funext fun k=>?_));have i:=am (fun y:B=>y.1.1) (h.c4 (c x))
        fin_cases k<;>[exact ap i 2;exact ap i 0;exact ap i 1]}
lemma js (O:dK) (z:aA (aK 2×aK 2) 2) (hz:aN z=0) :
   let d7:C(aK 2,aK 2×aK 2) :=
     ⟨fun u=>(u,df),aG ag⟩
   let ez:C(aK 2,aK 2×aK 2) :=
     ⟨fun u=>(df,u),continuous_const.prodMk dW⟩
   ∃a b:Z2,ax z (a•ab d7 zSph2+b•ab ez zSph2):=by
 intro d7 ez;let U0:Set (aK 2) := {u|(1:Rl)*u.1 1>-1/2};let V0:Set (aK 2) := {u|(-1:Rl)*u.1 1>-1/2};let U:Set (aK 2×aK 2) := {p|p.2∈U0};let V:Set (aK 2×aK 2) := {p|p.2∈V0};have bi:ak (fun p:aK 2×aK 2=>p.2.1 1) :=(af 1).comp (aa aH);have hU:IsOpen U:=bV ag (ar bi);have hV:IsOpen V:=bV ag (ar bi)
 have ba:∀p:aK 2×aK 2,p∈U∨p∈V:=fun p=>by
   by_cases h:p.2.1 1>-1/2
   · left;change (1:Rl)*p.2.1 1>-1/2;linarith
   · right;change (-1:Rl)*p.2.1 1>-1/2;linarith
 have A:∀ (W0:Set (aK 2)) (pW:W0) (HW:C(W0×UI,W0)),(∀x,HW (x,0)=x)->(∀x,HW (x,1)=pW) ->
     let W:Set (aK 2×aK 2) := {p|p.2∈W0}
     ∀w:aA W 2,aN w=0 ->
     ∃a:Z2,ax (ab (aj W) w) (a•ab d7 zSph2):=by
   intro W0 pW HW h0 h1 W w hw
   let eW:iZ W (aK 2) :=
     { toFun := ⟨fun p => p.1.1, cJ ac⟩
       invFun:=⟨fun u=>⟨(u,pW.1),pW.2⟩,(aG ag).subtype_mk _⟩
       aU:=⟨fun q=>⟨(q.1.1.1,(HW (⟨q.1.1.2,q.1.2⟩,q.2)).1),(HW _).2⟩,ae ((cJ
           (aa az)).prodMk
           (aa (HW.continuous.comp
             ((ae (ia
               (aa az)) _).prodMk aH)))) _⟩
       cC:=fun p=>ah (b4 rfl (am bZ (h0 _)))
       c4:=fun p=>ah (b4 rfl (am bZ (h1 _)))}
   have bj:=ax.map O (aj W) (eW.homol_inv_to O hw);rcases sph2_H2_span O (ab eW.toFun w) (by rw[O.be,hw,map_zero]) with ha|hb
   · exact⟨0,by
       rw[zero_smul];refine bj.trans ?_;simpa using ax.map O (aj W) (ax.map O eW.invFun ha)⟩
   · refine⟨1,?_⟩;rw[one_smul];obtain⟨γ⟩:=(dI 2 (by omega)).joined pW.1 df
     let Hγ:C(aK 2×UI,aK 2×aK 2) :=
       ⟨fun q=>(q.1,γ q.2),continuous_fst.prodMk (γ.continuous.comp aH)⟩
     have h2':=O.h8 Hγ bdry_zSph2
     have cs:(⟨fun u=>Hγ (u,0),Hγ.continuous.comp (aG ag)⟩:C(aK 2,aK 2×aK 2)) =
        (aj W).comp eW.invFun:=by ext u<;>simp[Hγ,eW,aj]
     have cU:(⟨fun u=>Hγ (u,1),Hγ.continuous.comp (aG ag)⟩:C(aK 2,aK 2×aK 2)) =
        d7:=by ext u<;>simp[Hγ,d7]
     rw[cs,O.aI,cU] at h2';exact(bj.trans (ax.map O (aj W) (ax.map O eW.invFun hb))).trans h2'
 have B:∀ (y:aA (aK 2×aK 2) 2) (Z:aA U 2) (yV:aA V 2)
     (d:aA (U∩V:Set (aK 2×aK 2)) 1),
     ax y (ab (aj U) Z+ab (aj V) yV) ->
     ab (aj (U∩V:Set (aK 2×aK 2))) d=aN (ab (aj U) Z) ->
     ab (aj (U∩V:Set (aK 2×aK 2))) d=aN (ab (aj V) yV) ->
     ax d 0-> ∃a:Z2,ax y (a•ab d7 zSph2):=by
   intro y Z yV d j D P ⟨w,hw⟩;rw[add_zero] at hw
   let iU:C((U∩V:Set (aK 2×aK 2)),U) :=
     ⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩
   let iV:C((U∩V:Set (aK 2×aK 2)),V) :=
     ⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩
   have hU':aN (Z+ab iU w)=0:=d4 U 1 (by
     rw[map_zero,map_add,map_add,←O.be (aj _),←D,←hw,O.be iU,←O.aI,show(aj U).comp iU=aj (U∩V:Set (aK 2×aK 2)) from rfl,aB])
   have hV':aN (yV+ab iV w)=0:=d4 V 1 (by
     rw[map_zero,map_add,map_add,←O.be (aj _),←P,←hw,O.be iV,←O.aI,show(aj V).comp iV=aj (U∩V:Set (aK 2×aK 2)) from rfl,aB])
   obtain⟨pU,HU,b2,b3⟩:=cB 2 1 1 (by norm_num);obtain⟨pV,HV,cL,cw⟩:=cB 2 1 (-1) (by norm_num);obtain⟨a1,b0⟩:=A U0 pU HU b2 b3 _ hU';obtain⟨a2,b1⟩:=A V0 pV HV cL cw _ hV';refine⟨a1+a2,j.trans ?_⟩
   have cR:ab (aj U) Z+ab (aj V) yV =ab (aj U) (Z+ab iU w)+ab (aj V) (yV+ab iV w):=by
     simp only [map_add,←O.aI,show(aj U).comp iU=aj (U∩V:Set (aK 2×aK 2)) from rfl,show(aj V).comp iV=aj (U∩V:Set (aK 2×aK 2)) from rfl];set q:=ab (aj (U∩V:Set (aK 2×aK 2))) w
     calc _=ab (aj U) Z+ab (aj V) yV+(q+q):=by
           rw[aB,add_zero]
       _=_:=by abel
   rw[cR,add_smul];exact b0.add b1
 let c:iZ (U∩V:Set (aK 2×aK 2)) (aK 1×aK 2):=gX;obtain⟨zU,zV,d,j,D,P⟩:=O.h7 hU hV ba z hz;have bu:aN d=0:=by have a3:b8 (ab (aj (U∩V)) (n:=0)) :=dx fun a b h=>aM fun t =>ah (ContinuousMap.congr_fun h t);exact a3 (by rw[←O.be,D,O.bdry_bdry,map_zero])
 have bc:ax d (ab c.invFun (ab c.toFun d)):=by have hh:=O.h8 c.aU bu;have h0:(⟨fun x=>c.aU (x,0),c.aU.continuous.comp (aG ag)⟩:C(_,_)) =bt _:=aM c.cC;have h1:(⟨fun x=>c.aU (x,1),c.aU.continuous.comp (aG ag)⟩:C(_,_)) =c.invFun.comp c.toFun:=aM c.c4;rwa[h0,O.e6,h1,O.aI] at hh
 rcases jw O (ab c.toFun d)
     (by rw[O.be,bu,map_zero]) with h0|h1
 · obtain⟨a,ha⟩:=B z zU zV d j D P
     (bc.trans (by simpa using ax.map O c.invFun h0))
   exact⟨a,0,by simpa using ha⟩
 · obtain⟨_,Y,S,i,G,L,a0,av⟩:=fI O;let l:C(U0,U):=⟨fun u=>⟨(df,u.1),u.2⟩,(continuous_const.prodMk ac).subtype_mk _⟩;let o:C(V0,V):=⟨fun u=>⟨(df,u.1),u.2⟩,(continuous_const.prodMk ac).subtype_mk _⟩
   let e:C((U0∩V0:Set (aK 2)),(U∩V:Set (aK 2×aK 2))) :=
     ⟨fun u=>⟨(df,u.1),u.2.1,u.2.2⟩,(continuous_const.prodMk ac).subtype_mk _⟩
   let in1:C(aK 1,aK 1×aK 2) :=
     ⟨fun v=>(v,df),aG ag⟩
   have K:c.invFun.comp in1=e.comp i:=aM fun v=>ah
     (b4 rfl (ah (funext fun k=>by
       have hk:=am (fun u:aK 2=>u.1 k) (ap (am DFunLike.coe G) v);have hk':(i v).1.1 k=(cQ v).1 k:=hk;change ((c.invFun (v,df)).1.2).1 k=(i v).1.1 k;rw[hk'];fin_cases k<;>(dsimp [c,gX,eY,cQ];try rfl))))
   have Q:ax d (ab e (ab i dj)):=by
     have:=bc.trans (ax.map O c.invFun h1)
     rwa[←O.aI,K,O.aI] at this
   have F:ax (d+ab e (ab i dj)) 0:=by have h:=Q.add (ax.refl (ab e (ab i dj)));rwa[aB] at h
   obtain⟨a,ha⟩:=B (z+ab ez zSph2)
     (zU+ab l Y) (zV+ab o S)
     (d+ab e (ab i dj))
     (by
       have hr:ab ez zSph2 =ab (aj U) (ab l Y) +ab (aj V) (ab o S):=(by rw[L,map_add,←O.aI,←O.aI,←O.aI,←O.aI];rfl);have heq':ab (aj U) (zU+ab l Y) +ab (aj V) (zV+ab o S) =(ab (aj U) zU+ab (aj V) zV)+ab ez zSph2:=(by rw[hr,map_add,map_add];abel);rw[heq'];exact j.add (ax.refl (ab ez zSph2)))
     (by
       rw[map_add,map_add,map_add,D,←O.aI,←O.aI,show(aj (U∩V:Set (aK 2×aK 2))).comp e =ez.comp (aj (U0∩V0:Set (aK 2))) from rfl,O.aI,O.aI ez,a0,←O.be ez,←O.aI,show ez.comp (aj U0)=(aj U).comp l from rfl,O.aI])
     (by
       rw[map_add,map_add,map_add,P,←O.aI,←O.aI,show(aj (U∩V:Set (aK 2×aK 2))).comp e =ez.comp (aj (U0∩V0:Set (aK 2))) from rfl,O.aI,O.aI ez,av,←O.be ez,←O.aI,show ez.comp (aj V0)=(aj V).comp o from rfl,O.aI])
     F
   refine⟨a,1,?_⟩;rw[one_smul];simpa[add_assoc,aB] using ha.add (ax.refl (ab ez zSph2))
lemma fL (d N:ℕ):dn (aJ d N):=by
 let h:Set (aQ (Fin N) (Fin d) Rl) :=Set.univ.pi fun _=>Set.univ.pi fun _=>Icc (-1:Rl) 1;have c:IsCompact h:=gG fun _=>gG fun _=>isCompact_Icc
 have e:IsClosed {A:aQ (Fin N) (Fin d) Rl|Aᵀ*A=1} :=
  gl (continuous_id.matrix_transpose.matrix_mul dW) ag
 refine isCompact_iff_compactSpace.mp (c.of_isClosed_subset e fun A (o:Aᵀ*A=1) i _ a _=>?_)
 show(-1:Rl)≤A i a∧A i a≤1
 rw[←abs_le,←sq_le_one_iff_abs_le_one]
 have j:∑l:Fin N,A l a^2=1:=by
  have:=ap (ap o a) a
  simpa[mul_apply,sq] using this
 exact le_trans (single_le_sum (fun l _=>aq (A l a)) (a5 i))
  (le_of_eq j)
private instance compactSpace_orGr (d N:ℕ):dn (bk d N):=by
  have _:=fL d N;let f:aJ d N->bk d N:=fun A=>⟨plucker A.1,A.1,A.2,rfl⟩;have i:∀A:aJ d N,∃B:aQ (Fin N) (Fin d) Rl,Bᵀ*B=1∧plucker B=plucker A.1 :=fun A=>⟨A.1,A.2,rfl⟩;have h:ak (fun A:aJ d N=>(A.1:Fin N->Fin d->Rl)):=ac
  have c:ak f:=ae
    (an fun j:Fin d↪Fin N=>Continuous.matrix_det <| an fun a:Fin d=>an fun b:Fin d =>(af b).comp ((af (j a)).comp h)) i
  have e:gj f:=fun⟨z,A,hA,hz⟩=>⟨⟨A,hA⟩,ah hz⟩;exact⟨by rw[←Set.range_eq_univ.mpr e];exact isCompact_range c⟩
def cz (a b:Fin 4) (h:a≠b):Fin 2↪Fin 4 :=
 ⟨![a,b],fun i j c=>by fin_cases i<;>fin_cases j<;>simp_all⟩
def fi (z:(Fin 2↪Fin 4)->Rl):Fin 3->Rl :=![z (cz 0 1 (by omega))+z (cz 2 3 (by omega)),z (cz 0 2 (by omega))-z (cz 1 3 (by omega)),z (cz 0 3 (by omega))+z (cz 1 2 (by omega))]
def eu (z:(Fin 2↪Fin 4)->Rl):Fin 3->Rl :=![z (cz 0 1 (by omega))-z (cz 2 3 (by omega)),z (cz 0 2 (by omega))+z (cz 1 3 (by omega)),z (cz 0 3 (by omega))-z (cz 1 2 (by omega))]
lemma ea (P:bk 2 4) :
   (∑i,fi P.1 i^2=1)∧(∑i,eu P.1 i^2=1):=by
 rcases P with⟨_,A,q,rfl⟩
 have j:A 0 0^2+A 1 0^2+A 2 0^2+A 3 0^2=1:=(by simpa[mul_apply,sum_univ_four,sq] using ap (ap q 0) 0);have l:A 0 1^2+A 1 1^2+A 2 1^2+A 3 1^2=1:=(by simpa[mul_apply,sum_univ_four,sq] using ap (ap q 1) 1);have o:A 0 0*A 0 1+A 1 0*A 1 1+A 2 0*A 2 1+A 3 0*A 3 1=0:=by simpa[mul_apply,sum_univ_four] using ap (ap q 0) 1
 have u:∀ (a b:Fin 4) (h:a≠b),plucker A (cz a b h)=A a 0*A b 1-A b 0*A a 1:=fun a b h=>by
   rw[plucker,det_fin_two];change A a 0*A b 1-A a 1*A b 0=A a 0*A b 1-A b 0*A a 1;ring
 have c:(plucker A (cz 0 1 (by omega)))^2+(plucker A (cz 0 2 (by omega)))^2 +(plucker A (cz 0 3 (by omega)))^2+(plucker A (cz 1 2 (by omega)))^2 +(plucker A (cz 1 3 (by omega)))^2+(plucker A (cz 2 3 (by omega)))^2=1:=by
   simp only [u]
   calc _=(A 0 0^2+A 1 0^2+A 2 0^2+A 3 0^2) *
         (A 0 1^2+A 1 1^2+A 2 1^2+A 3 1^2) -
         (A 0 0*A 0 1+A 1 0*A 1 1+A 2 0*A 2 1+A 3 0*A 3 1)^2:=by ring
    _=1:=by rw[j,l,o];norm_num
 have e:plucker A (cz 0 1 (by omega))*plucker A (cz 2 3 (by omega)) -plucker A (cz 0 2 (by omega))*plucker A (cz 1 3 (by omega)) +plucker A (cz 0 3 (by omega))*plucker A (cz 1 2 (by omega))=0:=by simp only [u];ring
 refine⟨?_,?_⟩ <;>
   simp only [sum_univ_three,fi,eu,cons_val_zero,cons_val_one,cons_val]
 · linear_combination c+2*e
 · linear_combination c-2*e
lemma kN (s t:aK 2) (u v:Fin 4->Rl) (i:dotProduct u u=1)
   (h:v 0=-s.1 0*u 1-s.1 1*u 2-s.1 2*u 3 ∧v 1=s.1 0*u 0-s.1 2*u 2+s.1 1*u 3 ∧v 2=s.1 1*u 0+s.1 2*u 1-s.1 0*u 3 ∧v 3=s.1 2*u 0-s.1 1*u 1+s.1 0*u 2)
   (e:v 0=-t.1 0*u 1-t.1 1*u 2-t.1 2*u 3 ∧v 1=t.1 0*u 0+t.1 2*u 2-t.1 1*u 3 ∧v 2=t.1 1*u 0-t.1 2*u 1+t.1 0*u 3 ∧v 3=t.1 2*u 0+t.1 1*u 1-t.1 0*u 2)
   (A:aQ (Fin 4) (Fin 2) Rl)
   (y:∀ (a b:Fin 4) (c:a≠b),plucker A (cz a b c)=u a*v b-u b*v a) :
   fi (plucker A)=s.1∧eu (plucker A)=t.1:=by
 have huu':u 0^2+u 1^2+u 2^2+u 3^2=1:=(by simpa[dotProduct,sum_univ_four,sq] using i);refine⟨funext fun j=>?_,funext fun j=>?_⟩
 · obtain⟨l,o,w,q⟩:=h
   fin_cases j<;>(dsimp [fi];simp only [y,l,o,w,q])
   · linear_combination s.1 0*huu'
   · linear_combination s.1 1*huu'
   · linear_combination s.1 2*huu'
 · obtain⟨l,o,w,q⟩:=e
   fin_cases j<;>(dsimp [eu];simp only [y,l,o,w,q])
   · linear_combination t.1 0*huu'
   · linear_combination t.1 1*huu'
   · linear_combination t.1 2*huu'
lemma kI (s t:aK 2):∃P:bk 2 4,((⟨fi P.1,(ea P).1⟩:aK 2),(⟨eu P.1,(ea P).2⟩:aK 2))=(s,t):=by
  have hs:s.1 0^2+s.1 1^2+s.1 2^2=1:=(by simpa[sum_univ_three] using s.2);have ht:t.1 0^2+t.1 1^2+t.1 2^2=1:=by simpa[sum_univ_three] using t.2
  let L:aQ (Fin 4) (Fin 4) Rl :=
    !![0,-s.1 0,-s.1 1,-s.1 2;
       s.1 0,0,-s.1 2,s.1 1;
       s.1 1,s.1 2,0,-s.1 0;
       s.1 2,-s.1 1,s.1 0,0]
  let R:aQ (Fin 4) (Fin 4) Rl :=
    !![0,-t.1 0,-t.1 1,-t.1 2;
       t.1 0,0,t.1 2,-t.1 1;
       t.1 1,-t.1 2,0,t.1 0;
       t.1 2,t.1 1,-t.1 0,0]
  let M:aQ (Fin 4) (Fin 4) Rl:=(1/2:Rl)•(1-L*R);have a3:M 0 0+M 1 1+M 2 2+M 3 3=2:=(by simp[M,L,R];ring);obtain⟨k,hk⟩:∃k:Fin 4,0< M k k:=by by_contra c;push Not at c;linarith[c 0,c 1,c 2,c 3]
  let r:Rl:=√(M k k);have hr:0< r:=bo hk;have Z:r^2=M k k:=sq_sqrt (aT hk);have Q:r≠0:=bG hr;let u:Fin 4->Rl:=fun i=>M i k/r;let v:Fin 4->Rl:=L.mulVec u;let A:aQ (Fin 4) (Fin 2) Rl:=Matrix.of fun i a=>if a=0 then u i else v i
  have D:L*L=-1:=by
    ext i j;change (L*L) i j=-((1:aQ (Fin 4) (Fin 4) Rl) i j)
    fin_cases i<;>fin_cases j <;>
      (simp[L,mul_apply,sum_univ_four];linarith)
  have O:R*R=-1:=by
    ext i j;change (R*R) i j=-((1:aQ (Fin 4) (Fin 4) Rl) i j)
    fin_cases i<;>fin_cases j <;>
      (simp[R,mul_apply,sum_univ_four];linarith)
  have F:L*R=R*L:=by
    ext i j;fin_cases i<;>fin_cases j <;>
      (simp[L,R,mul_apply,sum_univ_four];ring)
  have y:(L*R)*(L*R)=1:=by
    calc (L*R)*(L*R)=L*(R*L)*R:=by simp[Matrix.mul_assoc]
      _=(L*L)*(R*R):=by rw[←F];simp[Matrix.mul_assoc]
      _=1:=by rw[D,O];simp
  have W:M*M=M:=by
    dsimp only [M];rw[smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,y]
    ext i j;simp[Matrix.smul_apply,Matrix.sub_apply,one_apply];ring
  have H:Lᵀ=-L:=by ext i j;fin_cases i<;>fin_cases j<;>simp[L]
  have Y:Rᵀ=-R:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R]
  have q:Mᵀ=M:=by
    dsimp only [M];rw[transpose_smul,Matrix.transpose_sub,transpose_one,
      transpose_mul,Y,H,neg_mul_neg,←F]
  have l:Lᵀ*L=1:=by rw[H,Matrix.neg_mul,D,neg_neg]
  have h:∀w:Fin 4->Rl,dotProduct w (L.mulVec w)=0:=fun w=>by
    simp[L,mulVec,dotProduct,sum_univ_four];ring
  have G:dotProduct u u=1:=by
    have:∑i:Fin 4,M i k*M i k=M k k:=by
      calc ∑i,M i k*M i k=∑i,M k i*M i k :=
            au rfl fun i _=>by
              have a0:M i k=M k i:=ap (ap q k) i;rw[a0]
        _=(M*M) k k:=rfl
        _=M k k:=by rw[W]
    change (∑i,(M i k/r)*(M i k/r))=1;simp_rw[div_mul_div_comm];rw[←sum_div,this,←sq,Z];exact dl (bG hk)
  have a2:dotProduct v v=1:=by dsimp [v];rw[dotProduct_mulVec,Matrix.vecMul_mulVec,l,Matrix.vecMul_one];exact G
  have hA:Aᵀ*A=1:=by
    have S:¬((1:Fin 2)=0):=(by omega);have av:¬((0:Fin 2)=1):=(by omega);ext a b;change (∑i,A i a*A i b)=if a=b then 1 else 0
    fin_cases a<;>fin_cases b <;>
      dsimp only [zero_eta,mk_one,isValue,A,Matrix.of_apply] <;>
      simp only [↓reduceIte,S,av]
    · exact G
    · exact h u
    · simp_rw[mul_comm (v _) (u _)];exact h u
    · exact a2
  refine⟨⟨plucker A,A,hA,rfl⟩,?_⟩
  have o:v=R.mulVec u:=by
    have a1:L*M=R*M:=by
      dsimp only [M];rw[Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_sub,
        Matrix.mul_one,Matrix.mul_one,←Matrix.mul_assoc,D,Matrix.neg_mul,Matrix.one_mul,
        sub_neg_eq_add,F,←Matrix.mul_assoc,O,Matrix.neg_mul,Matrix.one_mul,
        sub_neg_eq_add,add_comm]
    funext b;have hb:(∑x,L b x*M x k)=∑x,R b x*M x k:=(by simpa[mul_apply] using ap (ap a1 b) k);change (∑x,L b x*(M x k/r))=∑x,R b x*(M x k/r);simp_rw[←mul_div_assoc,←sum_div];exact am (·/r) hb
  have hp:∀ (a b:Fin 4) (K:a≠b),plucker A (cz a b K)=u a*v b-u b*v a :=fun a b K=>by
      rw[plucker,det_fin_two];change u a*v b-v a*u b=u a*v b-u b*v a;ring
  have e:∀B:aQ (Fin 4) (Fin 4) Rl,∀i:Fin 4,(B.mulVec u) i=B i 0*u 0+B i 1*u 1+B i 2*u 2+B i 3*u 3 :=fun B i=>by simp only [mulVec,dotProduct,sum_univ_four]
  have hvL':v 0=-s.1 0*u 1-s.1 1*u 2-s.1 2*u 3 ∧v 1=s.1 0*u 0-s.1 2*u 2+s.1 1*u 3 ∧v 2=s.1 1*u 0+s.1 2*u 1-s.1 0*u 3 ∧v 3=s.1 2*u 0-s.1 1*u 1+s.1 0*u 2 :=
    ⟨by change (L.mulVec u) 0 = _; rw [e]; change 0 * u 0 + -s.1 0 * u 1 + -s.1 1 * u 2 + -s.1 2 * u 3 = _; ring,
     by change (L.mulVec u) 1=_;rw[e];change s.1 0*u 0+0*u 1+-s.1 2*u 2+s.1 1*u 3=_;ring,
     by change (L.mulVec u) 2=_;rw[e];change s.1 1*u 0+s.1 2*u 1+0*u 2+-s.1 0*u 3=_;ring,
     by change (L.mulVec u) 3=_;rw[e];change s.1 2*u 0+-s.1 1*u 1+s.1 0*u 2+0*u 3=_;ring⟩
  have hvR':v 0=-t.1 0*u 1-t.1 1*u 2-t.1 2*u 3 ∧v 1=t.1 0*u 0+t.1 2*u 2-t.1 1*u 3 ∧v 2=t.1 1*u 0-t.1 2*u 1+t.1 0*u 3 ∧v 3=t.1 2*u 0+t.1 1*u 1-t.1 0*u 2 :=
    ⟨by rw [o, e]; change 0 * u 0 + -t.1 0 * u 1 + -t.1 1 * u 2 + -t.1 2 * u 3 = _; ring,
     by rw[o,e];change t.1 0*u 0+0*u 1+t.1 2*u 2+-t.1 1*u 3=_;ring,
     by rw[o,e];change t.1 1*u 0+-t.1 2*u 1+0*u 2+t.1 0*u 3=_;ring,
     by rw[o,e];change t.1 2*u 0+t.1 1*u 1+-t.1 0*u 2+0*u 3=_;ring⟩
  obtain⟨hP,hM⟩:=kN s t u v G hvL' hvR' A hp;exact b4 (ah hP) (ah hM)
def gr24Homeo:bk 2 4≃ₜaK 2×aK 2:=by
 let o:bk 2 4->aK 2×aK 2:=fun P =>(⟨fi P.1,(ea P).1⟩,⟨eu P.1,(ea P).2⟩);have i:∀e:Fin 2↪Fin 4,ak (fun P:bk 2 4=>P.1 e) :=fun e=>(af e).comp ac
 have u:ak o :=(ae (an (f:=fun P:bk 2 4=>fi P.1) fun k=>by
   fin_cases k<;>dsimp [fi,eu]<;>first|exact(i _).add (i _)|exact(i _).sub (i _)) _).prodMk
  (ae (an (f:=fun P:bk 2 4=>eu P.1) fun k=>by
   fin_cases k<;>dsimp [fi,eu]<;>first|exact(i _).add (i _)|exact(i _).sub (i _)) _)
 have v:b8 o:=fun P Q h=>by
  have L:=am (fun x=>x.1.1) h;have O:=am (fun x=>x.2.1) h;have H:=ap L 0;have K:=ap L 1;have B:=ap L 2;have G:=ap O 0;have D:=ap O 1;have F:=ap O 2;dsimp [o,fi,eu] at H K B G D F
  have l:∀ (R:bk 2 4) (a b:Fin 4) (c:a≠b),R.1 (cz b a c.symm)=-R.1 (cz a b c):=fun R a b c=>by
   rcases R with⟨_,A,_,rfl⟩
   change (A.submatrix (cz b a c.symm) id).det=-(A.submatrix (cz a b c) id).det;rw[det_fin_two,det_fin_two];change A b 0*A a 1-A b 1*A a 0=-(A a 0*A b 1-A a 1*A b 0);ring
  apply ah;funext j;have w:j=cz (j 0) (j 1) (fun e=>absurd (j.injective e) (by omega)):=by ext k;fin_cases k<;>rfl
  rw[w]
  have y:∀ (a b:Fin 4) (c:a≠b),P.1 (cz a b c)=Q.1 (cz a b c) :=fun a b c=>by
    fin_cases a<;>fin_cases b <;>
     dsimp only [zero_eta,mk_one,reduceFinMk,isValue] at c ⊢
    all_goals first|exact absurd rfl c|linarith|(rw[l P _ _ (by omega),l Q _ _ (by omega)];linarith)
  exact y (j 0) (j 1) _
 have q:gj o:=fun⟨s,t⟩=>kI s t;exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective o ⟨v,q⟩) u
end kW
namespace kX
open P3 kV kW
abbrev OG (d N:ℕ):Type :=
 {z:(Fin d↪Fin N)->Rl // ∃A:aQ (Fin N) (Fin d) Rl,Aᵀ*A=1∧plucker A=z}
private instance (d N:ℕ):dn (OG d N):=kW.compactSpace_orGr d N
def cM {d N:ℕ} (A:aJ d N):OG d N:=⟨plucker A.1,A.1,A.2,rfl⟩
lemma h5 (d N:ℕ):ak (cM (d:=d) (N:=N)) :=ae ((kV.ip d N).comp ac) _
lemma fL (d N:ℕ):dn (aJ d N):=by
 refine isCompact_iff_compactSpace.mp ?_
 have e:IsClosed {A:aQ (Fin N) (Fin d) Rl|Aᵀ*A=1} :=
  gl (continuous_id.matrix_transpose.matrix_mul dW) ag
 let h:Set (aQ (Fin N) (Fin d) Rl) :=Set.univ.pi fun _=>Set.univ.pi fun _=>Icc (-1:Rl) 1;have c:IsCompact h:=gG fun _=>gG fun _=>isCompact_Icc;refine c.of_isClosed_subset e fun A (o:Aᵀ*A=1) i _ a _=>?_
 show(-1:Rl)≤A i a∧A i a≤1
 rw[←abs_le,←sq_le_one_iff_abs_le_one];have j:∑l:Fin N,A l a^2=1:=by simpa[mul_apply,sq] using ap (ap o a) a
 exact le_trans (single_le_sum (fun l _=>aq (A l a)) (a5 i))
  (le_of_eq j)
lemma eH {d N:ℕ} (hd:d≤N) (A:aJ d N) :
   ∃Q:aJ N N,∀ (i:Fin N) (a:Fin d),Q.1 i ⟨a.1,by omega⟩=A.1 i a:=by
 by_cases K:d< N
 · let f:(Fin N->Rl) →ₗ[Rl] (Fin d->Rl) :=
    { toFun := fun v a => ∑ i, v i * A.1 i a
      map_add':=fun u v=>funext fun a=>by
        change (∑i,(u i+v i)*A.1 i a)=(∑i,u i*A.1 i a)+∑i,v i*A.1 i a;rw[←sum_add_distrib];exact au rfl fun i _=>add_mul (u i) (v i) (A.1 i a)
      map_smul':=fun c v=>funext fun a=>by
        change (∑i,(c*v i)*A.1 i a)=c*∑i,v i*A.1 i a;rw[mul_sum];exact au rfl fun i _=>mul_assoc c (v i) (A.1 i a)}
   have F:∃v:Fin N->Rl,v≠0∧f v=0:=by
    by_contra y;push Not at y
    have D:b8 f:=fun u v h=>sub_eq_zero.mp (by
      by_contra O;exact absurd (by rw[map_sub,h,sub_self]:f (u-v)=0) (y _ O))
    have:=LinearMap.finrank_le_finrank_of_injective D
    simp at this;omega
   obtain⟨v,W,L⟩:=F
   have G:0<∑i,v i^2:=by
    by_contra h;apply W;funext i
    exact sq_eq_zero_iff.mp (bD ((single_le_sum (f:=fun l=>v l^2)
      (fun _ _=>aq _) (a5 i)).trans (not_lt.mp h)) (aq _))
   let w:Fin N->Rl:=fun i=>v i/√(∑j,v j^2);have P:∑i,w i^2=1:=by simp_rw[w,fG,←sum_div,sq_sqrt G.le];exact dl G.ne'
   have H:∀a:Fin d,∑i,w i*A.1 i a=0:=fun a=>by
    simp_rw[w,div_mul_eq_mul_div,←sum_div,show(∑i,v i*A.1 i a)=0 from ap L a,zero_div]
   let B:aQ (Fin N) (Fin (d+1)) Rl:=fun i a=>if o:a.1< d then A.1 i ⟨a.1,o⟩ else w i
   have Z:bE (d+1) N B:=by
    ext a b
    change (∑i,(if o:a.1< d then A.1 i ⟨a.1,o⟩ else w i) *
      (if q:b.1< d then A.1 i ⟨b.1,q⟩ else w i))=if a=b then 1 else 0
    by_cases o:a.1< d<;>by_cases q:b.1< d
    · simp only [o,q,↓reduceDIte];have Y:(∑i,A.1 i ⟨a.1,o⟩*A.1 i ⟨b.1,q⟩) =if(⟨a.1,o⟩:Fin d)=⟨b.1,q⟩ then 1 else 0:=(by simpa[mul_apply,one_apply] using ap (ap A.2 ⟨a.1,o⟩) ⟨b.1,q⟩);rw[Y];by_cases h:a=b
      · subst h;simp
      · rw[aR h,aR fun e=>h (bm (am (fun x:Fin d=>x.1) e))]
    · simp only [o,q,↓reduceDIte,aR (show a≠b from fun e=>q (e ▸ o))];simp_rw[mul_comm (A.1 _ _)];exact H ⟨a.1,o⟩
    · simp only [o,q,↓reduceDIte,aR (show a≠b from fun e=>o (e.symm ▸ q))];exact H ⟨b.1,q⟩
    · simp only [o,q,↓reduceDIte,bn (show a=b from bm (by omega))];simp_rw[←sq];exact P
   obtain⟨Q,hQ⟩:=eH (Nat.succ_le_of_lt K) ⟨B,Z⟩;exact⟨Q,fun i a=>(hQ i a.castSucc).trans (bC a.2)⟩
 · have S:d=N:=(by omega);subst S;exact⟨A,fun _ _=>rfl⟩
termination_by N-d
lemma fJ {d N:ℕ} (B:d< N) (A:aJ d N) :
   ∃Q:aJ N N,Q.1.det=1 ∧∀ (i:Fin N) (a:Fin d),Q.1 i ⟨a.1,by omega⟩=A.1 i a:=by
 obtain⟨Q,y⟩:=eH (aT B) A
 have e:Q.1.det^2=1:=by
   have:=am Matrix.det Q.2
   rwa[det_mul,det_transpose,det_one,←sq] at this
 rcases sq_eq_one_iff.mp e with F|u
 · exact⟨Q,F,y⟩
 · have w:0< N:=(by omega);let c:Fin N:=⟨N-1,by omega⟩;let D:aQ (Fin N) (Fin N) Rl:=jg fun j=>if j=c then -1 else 1
   have v:Dᵀ*D=1:=by
    rw[Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal];ext i j;by_cases o:i=j
    · subst o;simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq];split_ifs<;>norm_num
    · simp[o]
   have l:D.det=-1:=by simp[D,Matrix.det_diagonal,Finset.prod_ite_eq']
   refine⟨⟨Q.1*D,by
    calc (Q.1*D)ᵀ*(Q.1*D)=Dᵀ*(Q.1ᵀ*Q.1)*D:=by
          simp[transpose_mul,Matrix.mul_assoc]
      _=1:=by rw[Q.2,Matrix.mul_one,v]⟩,
    by rw[det_mul,u,l];norm_num,fun i a=>?_⟩
   have q:(⟨a.1,by omega⟩:Fin N)≠c:=fun h=>by
    have:=am Fin.val h;change a.1=N-1 at this;omega
   simp[D,mul_diagonal,q,y i a]
lemma jn {d N:ℕ} (H:d≤N) (Q:aJ N N) (v:Q.1.det=1)
  (i:Fin d↪Fin N) (j:Fin (N-d)↪Fin N) (σ:Perm (Fin N))
  (hσ1:∀a:Fin d,σ ⟨a.1,by omega⟩=i a)
  (hσ2:∀b:Fin (N-d),σ ⟨d+b.1,by omega⟩=j b) :
  let A:aQ (Fin N) (Fin d) Rl:=fun r a=>Q.1 r ⟨a.1,by omega⟩;let B:aQ (Fin N) (Fin (N-d)) Rl:=fun r b=>Q.1 r ⟨d+b.1,by omega⟩
  plucker B j=(Perm.sign σ:ℤ)*plucker A i:=by
 intro A B
 let l:Fin d⊕Fin (N-d)≃Fin N :=
  { toFun := Sum.elim (fun a => ⟨a.1, by omega⟩) (fun b => ⟨d + b.1, by omega⟩)
    invFun:=fun r=>if h:r.1< d then Sum.inl ⟨r.1,h⟩ else Sum.inr ⟨r.1-d,by omega⟩
    left_inv:=fun x=>by
      rcases x with a|b
      · simp[a.2]
      · have h:¬(d+b.1< d):=(by omega);dsimp only [Sum.elim_inr];rw[bM h];exact am Sum.inr (bm (by dsimp;omega))
    right_inv:=fun r=>by
      by_cases h:r.1< d
      · simp[h]
      · simp only [bM h,Sum.elim_inr];exact bm (by change d+(r.1-d)=r.1;omega)}
 let Qp:aQ (Fin d⊕Fin (N-d)) (Fin d⊕Fin (N-d)) Rl :=Q.1.submatrix (σ∘l) l;have q:Qp.det=(Perm.sign σ:ℤ):=by have G:Qp=(Q.1.submatrix σ id).submatrix l l:=rfl;rw[G,Matrix.det_submatrix_equiv_self l,det_permute,v,mul_one]
 let Ai:aQ (Fin d) (Fin d) Rl:=A.submatrix i id;let Aj:aQ (Fin (N-d)) (Fin d) Rl:=A.submatrix j id;let Bj:aQ (Fin (N-d)) (Fin (N-d)) Rl:=B.submatrix j id;let R:aQ (Fin d⊕Fin (N-d)) (Fin d⊕Fin (N-d)) Rl :=fromBlocks Ai 0 Aj 1
 have u:Qpᵀ*R=fromBlocks 1 Ajᵀ 0 Bjᵀ:=by
  ext x y;rcases x with a|b<;>rcases y with c|e
  ·
    simp only [mul_apply,Fintype.sum_sum_type,Qp,R,transpose_apply,submatrix_apply,Function.comp_apply,l,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,hσ1,hσ2,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,Ai,Aj,A]
    have o:=(Equiv.sum_comp l
     (fun r=>Q.1 (σ r) ⟨a.1,by omega⟩*Q.1 (σ r) ⟨c.1,by omega⟩)).trans
     (Equiv.sum_comp σ (fun r=>Q.1 r ⟨a.1,by omega⟩*Q.1 r ⟨c.1,by omega⟩))
    rw[Fintype.sum_sum_type] at o;simp only [l,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,hσ1,hσ2] at o;refine o.trans ?_;have F:=ap (ap Q.2 ⟨a.1,by omega⟩) ⟨c.1,by omega⟩
    have heq:(⟨a.1,by omega⟩:Fin N)=⟨c.1,by omega⟩↔a=c :=
     ⟨fun h=>bm (am (fun x:Fin N=>x.1) h),fun h=>by cases h;rfl⟩
    simpa[mul_apply,one_apply,heq] using F
  · simp[mul_apply,Fintype.sum_sum_type,Qp,R,l,hσ2,Aj,A,one_apply];rfl
  ·
    simp only [mul_apply,Fintype.sum_sum_type,Qp,R,transpose_apply,submatrix_apply,Function.comp_apply,l,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,hσ1,hσ2,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,Ai,Aj,A,Matrix.zero_apply]
    have o:=(Equiv.sum_comp l
     (fun r=>Q.1 (σ r) ⟨d+b.1,by omega⟩*Q.1 (σ r) ⟨c.1,by omega⟩)).trans
     (Equiv.sum_comp σ (fun r=>Q.1 r ⟨d+b.1,by omega⟩*Q.1 r ⟨c.1,by omega⟩))
    rw[Fintype.sum_sum_type] at o;simp only [l,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,hσ1,hσ2] at o;refine o.trans ?_;have F:=ap (ap Q.2 ⟨d+b.1,by omega⟩) ⟨c.1,by omega⟩
    have D:(⟨d+b.1,by omega⟩:Fin N)≠⟨c.1,by omega⟩:=fun h=>by
     have:=am Fin.val h;change d+b.1=c.1 at this;omega
    simpa[mul_apply,one_apply,D] using F
  · simp[mul_apply,Fintype.sum_sum_type,Qp,R,l,hσ2,Bj,B,one_apply];rfl
 have w:=am Matrix.det u;rw[det_mul,det_transpose,q,Matrix.det_fromBlocks_zero₁₂,det_one,mul_one,Matrix.det_fromBlocks_zero₂₁,det_one,one_mul,det_transpose] at w;exact w.symm
lemma eG {d N:ℕ} (y:d≤N) (j:Fin (N-d)↪Fin N) :
  ∃ (i:Fin d↪Fin N) (σ:Perm (Fin N)),(∀a:Fin d,σ ⟨a.1,by omega⟩=i a) ∧(∀b:Fin (N-d),σ ⟨d+b.1,by omega⟩=j b):=by
 let S:Finset (Fin N):=univ \ univ.map j
 have o:S.card=d:=by
  rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,Fintype.card_fin,
    Finset.card_map,card_univ,Fintype.card_fin];omega
 let l:Fin d≃S:=(Fintype.equivFinOfCardEq (by rw[Fintype.card_coe,o])).symm;let i:Fin d↪Fin N:=⟨fun a=>(l a).1,fun a b h=>l.injective (ah h)⟩
 let f:Fin N->Fin N:=fun r =>
  if h:r.1< d then i ⟨r.1,h⟩ else j ⟨r.1-d,by omega⟩
 have q:b8 f:=fun e c h=>by
  by_cases u:e.1< d<;>by_cases v:c.1< d
  · simp only [f,bC u,bC v] at h;exact bm (am (fun x:Fin d=>x.1) (i.injective h))
  · simp only [f,bC u,bM v] at h;have w:=(Finset.mem_sdiff.mp (l ⟨e.1,u⟩).2).2;exact False.elim (w (Finset.mem_map.mpr ⟨_,a5 _,h.symm⟩))
  · simp only [f,bM u,bC v] at h;have w:=(Finset.mem_sdiff.mp (l ⟨c.1,v⟩).2).2;exact False.elim (w (Finset.mem_map.mpr ⟨_,a5 _,h⟩))
  · simp only [f,bM u,bM v] at h
    have:=am Fin.val (j.injective h)
    change e.1-d=c.1-d at this;exact bm (by omega)
 exact⟨i,Equiv.ofBijective f ((Finite.injective_iff_bijective).mp q),fun a=>bC a.2,fun b=>by
    change f ⟨d+b.1,by omega⟩=j b;have h:¬(d+b.1< d):=(by omega);dsimp only [f];rw[bM h];exact am j (bm (by dsimp;omega))⟩
def gg {d N:ℕ} (c:d≤N)
  (z:(Fin d↪Fin N)->Rl):(Fin (N-d)↪Fin N)->Rl:=fun j =>
 let i:=bL (eG c j);let σ:=bL (ex (eG c j))
 ((Perm.sign σ:ℤ):Rl)*z i
lemma f9 {d N:ℕ} (h:d≤N) (Q:aJ N N) (c:Q.1.det=1) :
  let A:aQ (Fin N) (Fin d) Rl:=fun r a=>Q.1 r ⟨a.1,by omega⟩;let B:aQ (Fin N) (Fin (N-d)) Rl:=fun r b=>Q.1 r ⟨d+b.1,by omega⟩
  gg h (plucker A)=plucker B:=by
 intro A B;funext j;have e:=ex (ex (eG h j));exact(jn h Q c _ _ _ e.1 e.2).symm
def fd {d N:ℕ} (cR:1≤d) (hd:d< N) :
  OG d N≃ₜOG (N-d) N:=by
 have v:d≤N:=aT hd
 have W:∀P:OG d N,∃B:aQ (Fin N) (Fin (N-d)) Rl,Bᵀ*B=1∧plucker B=gg v P.1:=by
  intro P;rcases P with⟨_,A,hA,rfl⟩
  obtain⟨Q,y,av⟩:=fJ hd ⟨A,hA⟩;let B:aQ (Fin N) (Fin (N-d)) Rl:=fun r b=>Q.1 r ⟨d+b.1,by omega⟩
  have hB:Bᵀ*B=1:=by
   ext b₁ b₂;have h:=ap (ap Q.2 ⟨d+b₁.1,by omega⟩) ⟨d+b₂.1,by omega⟩
   have heq:(⟨d+b₁.1,by omega⟩:Fin N)=⟨d+b₂.1,by omega⟩↔b₁=b₂ :=
    ⟨fun e=>bm (by have:=am Fin.val e;change d+b₁.1=d+b₂.1 at this;omega),
     fun e=>by cases e;rfl⟩
   change (∑r,B r b₁*B r b₂)=if b₁=b₂ then 1 else 0;simpa[B,mul_apply,one_apply,heq] using h
  have F:(fun r (a:Fin d)=>Q.1 r ⟨a.1,by omega⟩)=A:=(by ext r a;exact av r a);refine⟨B,hB,?_⟩
  have:=f9 v Q y
  dsimp only at this;rw[F] at this;exact this.symm
 let w:OG d N->OG (N-d) N :=fun P=>⟨gg v P.1,W P⟩
 have Z:ak w:=ae (an fun j =>ar ((af (bL (eG v j))).comp
   (ac:ak (bZ:OG d N->_)))) W
 have a3:b8 w:=fun L S h=>by
  apply ah;funext i;have hle':N-d≤N:=(by omega);have cL:N-(N-d)=d:=by omega
  let i':Fin (N-(N-d))↪Fin N :=
   ⟨fun a=>i ⟨a.1,by omega⟩,fun a b e=>bm (am (fun x:Fin d=>x.1) (i.injective e))⟩
  obtain⟨j,σ,hσ1,hσ2⟩:=eG hle' i'
  let τf:Fin N->Fin N:=fun r =>
   if hr:r.1< d then i ⟨r.1,hr⟩ else j ⟨r.1-d,by omega⟩
  have hτinj:b8 τf:=fun u q e=>by
   let l:Fin N->Fin N:=fun r =>
    if hr:r.1< d then ⟨(N-d)+r.1,by omega⟩ else ⟨r.1-d,by omega⟩
   have bj:∀r,σ (l r)=τf r:=fun r=>by
    dsimp [l,τf];split_ifs with hr
    · exact hσ2 ⟨r.1,by omega⟩
    · exact hσ1 ⟨r.1-d,by omega⟩
   have bc:l u=l q:=σ.injective ((bj u).trans (e.trans (bj q).symm));dsimp only [l] at bc;have hv:=am (fun x:Fin N=>x.1) bc
   by_cases h1:u.1< d<;>by_cases h2:q.1< d <;>
    simp only [h1,h2,↓reduceDIte] at hv<;>exact bm (by omega)
  let τ:Perm (Fin N):=Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτinj)
  have O:∀P:OG d N,(w P).1 j=((Perm.sign τ:ℤ):Rl)*P.1 i:=fun P=>by
   rcases P with⟨_,A,hA,rfl⟩
   obtain⟨Q,bi,av⟩:=fJ hd ⟨A,hA⟩;have F:(fun r (a:Fin d)=>Q.1 r ⟨a.1,by omega⟩)=A:=(by ext r a;exact av r a);have h1:(w ⟨plucker A,A,hA,rfl⟩).1 j =plucker (fun r (b:Fin (N-d))=>Q.1 r ⟨d+b.1,by omega⟩) j:=(by change gg v (plucker A) j=_;rw[←F,f9 v Q bi]);rw[h1]
   have h2:=jn v Q bi i j τ (fun a=>bC a.2) (fun b=>by
    change τf ⟨d+b.1,by omega⟩=j b;dsimp [τf];rw[bM (show ¬(d+b.1< d) from by omega)];exact am j (bm (by change d+b.1-d=b.1;omega)))
   dsimp only at h2;rwa[F] at h2
  have heq:(w L).1 j=(w S).1 j:=ap (am bZ h) j;rw[O L,O S] at heq;have a1:((Perm.sign τ:ℤ):Rl)≠0:=by rcases Int.units_eq_one_or (Perm.sign τ) with hs|hs<;>simp[hs]
  exact mul_left_cancel₀ a1 heq
 have Y:gj w:=fun R=>by
  rcases R with⟨_,B,hB,rfl⟩
  have bu:N-d< N:=(by omega);obtain⟨Q0,a0,cs⟩:=fJ bu ⟨B,hB⟩
  let o:Fin N->Fin N:=fun r =>
   if h:r.1< d then ⟨(N-d)+r.1,by omega⟩ else ⟨r.1-d,by omega⟩
  have G:b8 o:=fun u q e=>by
   dsimp only [o] at e
   by_cases h1:u.1< d<;>by_cases h2:q.1< d <;>
    simp only [h1,h2,↓reduceDIte,Fin.ext_iff] at e<;>exact bm (by omega)
  let c:Perm (Fin N) :=Equiv.ofBijective o (Finite.injective_iff_bijective.mp G);let K:Rl:=((Perm.sign c:ℤ):Rl);have H:K^2=1:=by dsimp [K];rcases Int.units_eq_one_or (Perm.sign c) with h|h<;>simp[h]
  let Q1:aQ (Fin N) (Fin N) Rl:=Q0.1.submatrix id c;let D:aQ (Fin N) (Fin N) Rl :=jg fun r=>if r=⟨0,by omega⟩ then K else 1;let Q:aQ (Fin N) (Fin N) Rl:=Q1*D;have b2:Q1ᵀ*Q1=1:=by ext u q;simpa[Q1,mul_apply,one_apply,c.injective.eq_iff] using ap (ap Q0.2 (c u)) (c q)
  have hQ:Qᵀ*Q=1:=by
   have cw:Dᵀ*D=1:=by
    rw[Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal];ext u q;by_cases h:u=q
    · subst h;simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq];split_ifs
      · simpa[sq] using H
      · norm_num
    · simp[h]
   calc Qᵀ*Q=Dᵀ*(Q1ᵀ*Q1)*D:=by simp[Q,transpose_mul,Matrix.mul_assoc]
    _=1:=by rw[b2,Matrix.mul_one,cw]
  have y:Q.det=1:=by
   have ba:Q1.det=K:=by
    have:Q1ᵀ=Q0.1ᵀ.submatrix c id:=rfl
    rw[←det_transpose,this,det_permute,det_transpose,a0,mul_one]
   have b1:D.det=K:=(by simp[D,Matrix.det_diagonal]);rw[det_mul,ba,b1,←sq,H]
  let A:aQ (Fin N) (Fin d) Rl:=fun r a=>Q r ⟨a.1,by omega⟩
  have hA:Aᵀ*A=1:=by
   ext a₁ a₂
   have heq:(⟨a₁.1,by omega⟩:Fin N)=⟨a₂.1,by omega⟩↔a₁=a₂ :=
    ⟨fun e=>bm (am (fun x:Fin N=>x.1) e),fun e=>by cases e;rfl⟩
   change (∑r,A r a₁*A r a₂)=if a₁=a₂ then 1 else 0;simpa[A,mul_apply,one_apply,heq] using ap (ap hQ ⟨a₁.1,by omega⟩) ⟨a₂.1,by omega⟩
  have a2:(fun r (b:Fin (N-d))=>Q r ⟨d+b.1,by omega⟩)=B:=by
   ext r b
   have b0:(⟨d+b.1,by omega⟩:Fin N)≠⟨0,by omega⟩:=fun e=>by
    have:=am Fin.val e;change d+b.1=0 at this;omega
   have b3:c ⟨d+b.1,by omega⟩=⟨b.1,by omega⟩:=(by change o ⟨d+b.1,by omega⟩=_;dsimp [o];rw[bM (show ¬(d+b.1< d) from by omega)];exact bm (by change d+b.1-d=b.1;omega));simp[Q,D,mul_diagonal,b0,Q1,b3,cs r b]
  refine⟨⟨plucker A,A,hA,rfl⟩,ah ?_⟩;change gg v (plucker A)=plucker B
  have:=f9 v ⟨Q,hQ⟩ y
  dsimp only at this;rwa[a2] at this
 exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective w ⟨a3,Y⟩) Z
lemma kJ {d N:ℕ} (i:1≤d) (l:d< N) (Q:aJ N N) (c:Q.1.det=1)
  (A:aJ d N) (B:aJ (N-d) N)
  (q:∀ (r:Fin N) (a:Fin d),Q.1 r ⟨a.1,by omega⟩=A.1 r a)
  (o:∀ (r:Fin N) (b:Fin (N-d)),Q.1 r ⟨d+b.1,by omega⟩=B.1 r b) :
  fd i l (cM A)=cM B:=by
 apply ah;change gg (aT l) (plucker A.1)=plucker B.1;have e:(fun r (a:Fin d)=>Q.1 r ⟨a.1,by omega⟩)=A.1:=(by ext r a;exact q r a);have j:(fun r (b:Fin (N-d))=>Q.1 r ⟨d+b.1,by omega⟩)=B.1:=(by ext r b;exact o r b);have h:=f9 (aT l) Q c;dsimp only at h;rwa[e,j] at h
structure iZ (X Y:Type) [ai X] [ai Y] where
  toFun:C(X,Y)
  invFun:C(Y,X)
  aU:C(X×UI,X)
  cC:∀x,aU (x,0)=x
  c4:∀x,aU (x,1)=invFun (toFun x)
  e5:C(Y×UI,Y)
  gB:∀y,e5 (y,0)=y
  gh:∀y,e5 (y,1)=toFun (invFun y)
def iZ.ofHomeo {X Y:Type} [ai X] [ai Y] (h:X≃ₜY):iZ X Y where
  toFun:=⟨h,h.continuous⟩
  invFun:=⟨h.symm,h.continuous_symm⟩
  aU:=⟨fun p=>p.1,az⟩
  cC _:=rfl
  c4 x:=(h.symm_apply_apply x).symm
  e5:=⟨fun p=>p.1,az⟩
  gB _:=rfl
  gh y:=(h.apply_symm_apply y).symm
def iM:C(aK 2,aK 2×aK 2):=⟨fun u=>(u,df),aG ag⟩
def jp:C(aK 2,aK 2×aK 2):=⟨fun u=>(df,u),continuous_const.prodMk dW⟩
structure dr where
  bdry_bdry:∀ {X:Type} [ai X] {n:ℕ} (c:aA X (n+2)),aN (aN c)=0
  be:∀ {X Y:Type} [ai X] [ai Y] {n:ℕ}
    (f:C(X,Y)) (c:aA X (n+1)),aN (ab f c)=ab f (aN c)
  e6:∀ {X:Type} [ai X] {n:ℕ} (c:aA X n),
    ab (bt X) c=c
  aI:∀ {X Y Z:Type} [ai X] [ai Y] [ai Z]
    {n:ℕ} (g:C(Y,Z)) (f:C(X,Y)) (c:aA X n),
    ab (g.comp f) c=ab g (ab f c)
  htpy:∀ {X Y:Type} [ai X] [ai Y] {n:ℕ}
    (H:C(X×UI,Y)) {z:aA X (n+1)},aN z=0 ->
    ax (ab ⟨fun x=>H (x,0),H.continuous.comp (aG (ag:ak fun _:X=>(0:UI)))⟩ z)
          (ab ⟨fun x=>H (x,1),H.continuous.comp (aG (ag:ak fun _:X=>(1:UI)))⟩ z)
  mv_H1_zero:∀ {X:Type} [ai X] {U V:Set X},
    IsOpen U->IsOpen V->(∀x,x∈U∨x∈V)->a9 (U∩V:Set X) ->
    (∀zU:aA U 1,aN zU=0->ax zU 0) ->
    (∀zV:aA V 1,aN zV=0->ax zV 0) ->
    ∀z:aA X 1,aN z=0->ax z 0
  mv_H2_surj:∀ {X:Type} [ai X] {U V:Set X},
    IsOpen U->IsOpen V->(∀x,x∈U∨x∈V) ->
    (∀d:aA (U∩V:Set X) 1,aN d=0->ax d 0) ->
    ∀z:aA X 2,aN z=0 ->
    ∃ (zU:aA U 2) (zV:aA V 2),aN zU=0∧aN zV=0 ∧ax z (ab (aj U) zU+ab (aj V) zV)
  kf:∀ {m:ℕ},1≤m->a9 (aK m)
  sph_H1_zero:∀ {m:ℕ},2≤m-> ∀z:aA (aK m) 1,aN z=0->ax z 0
  sph_H2_zero:∀ {m:ℕ},3≤m-> ∀z:aA (aK m) 2,aN z=0->ax z 0
  zSph2:aA (aK 2) 2
  bdry_zSph2:aN zSph2=0
  sph2_H2_span:∀z:aA (aK 2) 2,aN z=0->ax z 0∨ax z zSph2
  jB:∀z:aA (aK 2×aK 2) 2,aN z=0-> ∃a b:Z2,ax z (a•ab iM zSph2+b•ab jp zSph2)
  gr24Homeo:OG 2 4≃ₜaK 2×aK 2
  iw:∀P:OG 2 4,((gr24Homeo P).1.1=fi P.1)∧((gr24Homeo P).2.1=eu P.1)
  zRP2:aA jf 2
  bdry_zRP2:aN zRP2=0
  jL:∀sign:Bool,ax (ab (cn sign) zRP2) zSph2
  ke:∀x:bp,(∑i,bJ x i^2=1)∧(∑i,ca x i^2=1)∧(∑i,b9 x i^2=1) ∧(∑i,bJ x i*ca x i=0)∧(∑i,bJ x i*b9 x i=0) ∧(∑i,ca x i*b9 x i=0)
  gStd:∀ {N:ℕ},6≤N->Bool->C(jf,OG 4 N)
  gStd_disk:∀ {N:ℕ} (hN:6≤N) (sign:Bool) (x:bp),
    (gStd hN sign (aZ x)).1=plucker (bH N sign x)
lemma ax.map {X Y:Type} [ai X] [ai Y] {n:ℕ}
  (O:dr) (f:C(X,Y)) {e c:aA X n} (h:ax e c) :
  ax (ab f e) (ab f c):=by
 rcases h with⟨w,i⟩;exact⟨ab f w,by rw[O.be,i,map_add]⟩
lemma iZ.H1_zero {X Y:Type} [ai X] [ai Y]
  (O:dr) (e:iZ X Y) (j:∀w:aA Y 1,aN w=0->ax w 0)
  (z:aA X 1) (c:aN z=0):ax z 0:=by
 have h:=O.htpy e.aU c
 have i:(⟨fun x=>e.aU (x,0),e.aU.continuous.comp (aG (ag:ak fun _=>(0:UI)))⟩:C(X,X)) =
   bt X:=by ext x;exact e.cC x
 have h1':(⟨fun x=>e.aU (x,1),e.aU.continuous.comp (aG (ag:ak fun _=>(1:UI)))⟩:C(X,X)) =
   e.invFun.comp e.toFun:=by ext x;exact e.c4 x
 rw[i,O.e6,h1',O.aI] at h;refine h.trans ?_;simpa using ax.map O e.invFun (j (ab e.toFun z) (by rw[O.be,c,map_zero]))
lemma iZ.H2_zero {X Y:Type} [ai X] [ai Y]
  (O:dr) (e:iZ X Y) (j:∀w:aA Y 2,aN w=0->ax w 0)
  (z:aA X 2) (c:aN z=0):ax z 0:=by
 have h:=O.htpy e.aU c
 have i:(⟨fun x=>e.aU (x,0),e.aU.continuous.comp (aG (ag:ak fun _=>(0:UI)))⟩:C(X,X)) =
   bt X:=by ext x;exact e.cC x
 have h1':(⟨fun x=>e.aU (x,1),e.aU.continuous.comp (aG (ag:ak fun _=>(1:UI)))⟩:C(X,X)) =
   e.invFun.comp e.toFun:=by ext x;exact e.c4 x
 rw[i,O.e6,h1',O.aI] at h;refine h.trans ?_;simpa using ax.map O e.invFun (j (ab e.toFun z) (by rw[O.be,c,map_zero]))
lemma iZ.H2_span {X Y:Type} [ai X] [ai Y]
   (O:dr) (e:iZ X Y) (g:aA Y 2)
   (l:∀w:aA Y 2,aN w=0->ax w 0∨ax w g)
   (z:aA X 2) (h:aN z=0):ax z 0∨ax z (ab e.invFun g):=by
 have c:=O.htpy e.aU h
 have j:(⟨fun x=>e.aU (x,0),e.aU.continuous.comp (aG (ag:ak fun _=>(0:UI)))⟩:C(X,X)) =
    bt X:=by ext x;exact e.cC x
 have h1':(⟨fun x=>e.aU (x,1),e.aU.continuous.comp (aG (ag:ak fun _=>(1:UI)))⟩:C(X,X)) =
    e.invFun.comp e.toFun:=by ext x;exact e.c4 x
 rw[j,O.e6,h1',O.aI] at c;rcases l (ab e.toFun z) (by rw[O.be,h,map_zero]) with i|o
 · left;refine c.trans ?_;simpa using ax.map O e.invFun i
 · right;exact c.trans (ax.map O e.invFun o)
lemma iZ.pathConn {X Y:Type} [ai X] [ai Y]
  (e:iZ X Y) (l:a9 Y):a9 X:=by
 have _:=l;obtain⟨i⟩:=l.nonempty;refine PathConnectedSpace.mk ⟨e.invFun i⟩ fun c h=>?_
 have j:∀x:X,Joined x (e.invFun (e.toFun x)):=fun x =>
  ⟨{ toFun := fun s => e.aU (x, s)
     continuous_toFun:=e.aU.continuous.comp (continuous_const.prodMk dW)
     source':=e.cC x
     target':=e.c4 x}⟩
 exact(j c).trans (((l.joined (e.toFun c) (e.toFun h)).map e.invFun.continuous).trans
  (j h).symm)
lemma j2 {X:Type} [ai X] {g a b:aA X 2}
   (c:ax a 0∨ax a g) (e:ax b 0∨ax b g) :
   ax (a+b) 0∨ax (a+b) g:=by
 rcases c with c|c<;>rcases e with e|e
 · left;simpa using c.add e
 · right;simpa using c.add e
 · right;simpa using c.add e
 · left;simpa[aB] using c.add e
lemma iF {X:Type} [ai X] {U V:Set X}
  (e:∀x,x∈U∨x∈V) (u:a9 U) (o:a9 V)
  (c:X) (i:c∈U) (j:c∈V):a9 X:=by
 refine PathConnectedSpace.mk ⟨c⟩ fun x y=>?_
 have h:∀q:X,Joined q c:=fun q=>by
  rcases e q with l|l
  · exact(u.joined ⟨q,l⟩ ⟨c,i⟩).map ac
  · exact(o.joined ⟨q,l⟩ ⟨c,j⟩).map ac
 exact(h x).trans (h y).symm
def dH {d N:ℕ} (z:(Fin d↪Fin N)->Rl) (f:Fin d->Fin N):Rl :=
 by classical exact if hf:b8 f then z ⟨f,hf⟩ else 0
lemma gA {d N:ℕ} (A:aQ (Fin N) (Fin d) Rl) (f:Fin d->Fin N) :
   dH (plucker A) f=(A.submatrix f id).det:=by
 classical
 dsimp [dH];split_ifs with hf
 · rfl
 · simp only [Injective,not_forall] at hf;rcases hf with⟨h,e,heq,c⟩
   exact(Matrix.det_zero_of_row_eq c (by ext b;simp[heq])).symm
lemma eX {d N:ℕ} (f:Fin d->Fin N) :
   ak (fun z:(Fin d↪Fin N)->Rl=>dH z f):=by
 classical
 dsimp [dH];by_cases c:b8 f
 · simp only [bC c];exact af (⟨f,c⟩:Fin d↪Fin N)
 · simp only [bM c];exact ag
def gK {d N:ℕ} (C:aQ (Fin N) (Fin N) Rl)
  (z:(Fin d↪Fin N)->Rl):(Fin d↪Fin N)->Rl:=fun j =>
 ∑f:Fin d->Fin N,(∏ a:Fin d,C (j a) (f a))*dH z f
lemma fZ {d N:ℕ} (C:aQ (Fin N) (Fin N) Rl) (A:aQ (Fin N) (Fin d) Rl) :
  plucker (C*A)=gK C (plucker A):=by
 funext j
 have c:∀M:aQ (Fin d) (Fin d) Rl,M.det=∑ σ:Perm (Fin d),((Perm.sign σ:ℤ):Rl)*∏ a:Fin d,M a (σ a):=fun M=>by
  rw[←det_transpose,Matrix.det_apply'];refine au rfl fun σ _=>by
   rcases Int.units_eq_one_or (Perm.sign σ) with h|h<;>simp[h]
 simp only [gK,gA,plucker,c,submatrix_apply,id_eq,mul_apply]
 calc ∑ σ:Perm (Fin d),((Perm.sign σ:ℤ):Rl)*∏ a:Fin d,∑r:Fin N,C (j a) r*A r (σ a)
   = ∑ σ:Perm (Fin d),∑f:Fin d->Fin N,((Perm.sign σ:ℤ):Rl)*((∏ a:Fin d,C (j a) (f a))*∏ a:Fin d,A (f a) (σ a)):=by refine au rfl fun σ _=>?_;rw[Fintype.prod_sum,mul_sum];refine au rfl fun f _=>by rw[Finset.prod_mul_distrib]
  _=∑f:Fin d->Fin N,(∏ a:Fin d,C (j a) (f a)) *∑ σ:Perm (Fin d),((Perm.sign σ:ℤ):Rl)*∏ a:Fin d,A (f a) (σ a):=by
       rw[cg]
       refine au rfl fun f _=>by
        rw[mul_sum];refine au rfl fun σ _=>by ring
lemma eh {d N:ℕ} (Q:aJ N N) (A:aJ d N):bE d N (Q.1*A.1):=by
 change (Q.1*A.1)ᵀ*(Q.1*A.1)=1
 calc (Q.1*A.1)ᵀ*(Q.1*A.1)=A.1ᵀ*(Q.1ᵀ*Q.1)*A.1:=by
       simp[transpose_mul,Matrix.mul_assoc]
  _=1:=by rw[Q.2,Matrix.mul_one,A.2]
lemma b6 (N:ℕ) (Q:aJ N N):bE N N Q.1ᵀ:=by change Q.1ᵀᵀ*Q.1ᵀ=1;rw[Matrix.transpose_transpose];exact mul_eq_one_comm.mpr Q.2
lemma kz {d N:ℕ} (Q:aJ N N) (P:OG d N) :
  ∃B:aQ (Fin N) (Fin d) Rl,Bᵀ*B=1∧plucker B=gK Q.1 P.1:=by
 rcases P with⟨_,A,c,rfl⟩
 exact⟨Q.1*A,eh Q ⟨A,c⟩,fZ Q.1 A⟩
def aW {d N:ℕ} (Q:aJ N N) :
   C(OG d N,OG d N) :=
 ⟨fun P=>⟨gK Q.1 P.1,kz Q P⟩,ae (an fun _=>continuous_finsetSum _ fun f _ =>ar ((eX f).comp ac)) _⟩
def e4 {d N:ℕ} :
   C(aJ N N×OG d N,OG d N) :=
 ⟨fun p=>aW p.1 p.2,ae (an fun j=>continuous_finsetSum _ fun f _ =>(continuous_finsetProd _ fun a _ =>(af (f a)).comp ((af (j a)).comp
      ((ac:ak (bZ:aJ N N->_)).comp az))).mul
    ((eX f).comp (aa aH))) _⟩
lemma cO {d N:ℕ} (Q:aJ N N) (A:aJ d N) :
  aW Q (cM A)=cM ⟨Q.1*A.1,eh Q A⟩ :=
 ah (fZ Q.1 A.1).symm
lemma dP {d N:ℕ} (P:OG d N) :
  aW ⟨1,by simp[bE]⟩ P=P:=by
 rcases P with⟨_,A,c,rfl⟩
 change aW _ (cM ⟨A,c⟩)=cM ⟨A,c⟩;rw[cO];apply ah;simp
lemma gH {d N:ℕ} (e c:aJ N N) (P:OG d N) :
  aW e (aW c P)=aW ⟨e.1*c.1,eh e c⟩ P:=by
 rcases P with⟨_,A,h,rfl⟩
 change aW e (aW c (cM ⟨A,h⟩))=aW _ (cM ⟨A,h⟩);rw[cO,cO,cO];apply ah;simp[Matrix.mul_assoc]
lemma hE (O:dr) {d N n:ℕ} (Q:C(UI,aJ N N))
  {z:aA (OG d N) (n+1)} (c:aN z=0) :
  ax (ab (aW (Q 0)) z) (ab (aW (Q 1)) z) :=
 O.htpy (e4.comp ⟨fun p:OG d N×UI=>(Q p.2,p.1),(Q.continuous.comp aH).prodMk az⟩) c
def dq {N:ℕ} (i j:Fin N) (e:Rl) (θ:Rl):aQ (Fin N) (Fin N) Rl :=
 fun r c =>
  if r=i∧c=i then cos θ
  else if r=i∧c=j then -e*sin θ
  else if r=j∧c=i then e*sin θ
  else if r=j∧c=j then cos θ
  else if r=c then 1 else 0
lemma j5 {N:ℕ} (i j:Fin N) (q:i≠j) (l:Rl) (W:l^2=1) (θ:Rl) :
  bE N N (dq i j l θ):=by
 ext a b;change (∑r:Fin N,dq i j l θ r a*dq i j l θ r b)=if a=b then 1 else 0
 have G:∀r:Fin N,r≠i->r≠j ->dq i j l θ r a*dq i j l θ r b =
      if r=a∧r=b then 1 else 0:=fun r F D=>by
  simp only [dq,F,D,false_and,↓reduceIte]
  by_cases P:r=a<;>by_cases S:r=b<;>simp[P,S]
 rw[←gM _ _ (a5 i),←gM _ _ (mem_erase.mpr ⟨q.symm,a5 j⟩)]
 have H:∑r∈(univ.erase i).erase j,dq i j l θ r a*dq i j l θ r b =
    if a=b∧a≠i∧a≠j then 1 else 0:=by
  trans ∑r∈(univ.erase i).erase j,if r=a∧r=b then (1:Rl) else 0
  · refine au rfl fun r Q=>?_;have L:=mem_erase.mp Q;have O:=mem_erase.mp L.2;exact G r O.1 L.1
  · by_cases o:a=b
    · subst o;simp[mem_erase,and_comm]
    · simp only [o,false_and,↓reduceIte];refine cA fun r _=>aR fun h=>o (h.1.symm.trans h.2)
 rw[H];have K:=dm θ
 have F:∀c,dq i j l θ i c =
    if c=i then cos θ else if c=j then -l*sin θ else 0:=fun c=>by
  by_cases u:c=i
  · simp[dq,u]
  · by_cases y:c=j
    · simp[dq,y]
    · simp[dq,u,Ne.symm u,y,q]
 have D:∀c,dq i j l θ j c =
    if c=i then l*sin θ else if c=j then cos θ else 0:=fun c=>by
  by_cases u:c=i
  · simp[dq,u,q.symm]
  · by_cases y:c=j
    · simp[dq,y,q.symm]
    · simp[dq,u,y,Ne.symm y,q.symm]
 rw[F a,F b,D a,D b];have hcs':cos θ^2+l^2*sin θ^2=1:=by rw[W,one_mul];exact K
 by_cases A:a=i<;>by_cases B:a=j <;>
  by_cases v:b=i<;>by_cases w:b=j<;>by_cases o:a=b
 all_goals (try exact absurd (A.symm.trans B) q)
 all_goals (try exact absurd (v.symm.trans w) q)
 all_goals (try exact absurd (A.trans v.symm) o)
 all_goals (try exact absurd (B.trans w.symm) o)
 all_goals (try exact absurd (o.symm.trans A) v)
 all_goals (try exact absurd (o.symm.trans B) w)
 all_goals (try exact absurd (o.trans v) A)
 all_goals (try exact absurd (o.trans w) B)
 all_goals
  simp[A,B,v,w,o,q,q.symm];(try exact fun e=>v e.symm);(try exact fun e=>w e.symm)
  try first|linear_combination hcs'|ring
def il {N:ℕ} (i j:Fin N) (h:i≠j) (e:Rl) (o:e^2=1)
   (θ₁:Rl):C(UI,aJ N N) :=
 ⟨fun s=>⟨dq i j e (θ₁*(s:Rl)),j5 i j h e o _⟩,ae (an fun r=>an fun c=>by
    dsimp only [dq];have l:ak (fun s:UI=>θ₁*(s:Rl)):=ar ac
    split_ifs<;>first
     | exact continuous_cos.comp l
     | exact ar (continuous_sin.comp l)
     | exact ag) _⟩
lemma gd {N:ℕ} (i j:Fin N) (h:i≠j) (e:Rl) (l:e^2=1) (θ₁:Rl) :
  il i j h e l θ₁ 0=⟨1,by simp[bE]⟩:=by
 apply ah;ext r c;change dq i j e (θ₁*0) r c=if r=c then 1 else 0;rw[mul_zero];dsimp only [dq];rw[Real.cos_zero,Real.sin_zero,mul_zero,mul_zero]
 by_cases o:r=c<;>split_ifs<;>simp_all
def bd {d N:ℕ}:C(OG d N,aQ (Fin N) (Fin N) Rl) :=
 match d with
 | 0=>a8 _ 0
 | e+1 =>
  ⟨fun P r s=>((factorial e:Rl)⁻¹) *∑g:Fin e->Fin N,dH P.1 (Fin.cons r g)*dH P.1 (Fin.cons s g),an fun r=>an fun s=>ar <|
    continuous_finsetSum _ fun g _ =>((eX (Fin.cons r g)).comp ac).mul
      ((eX (Fin.cons s g)).comp ac)⟩
lemma dM {d N:ℕ} (A:aJ d N):bd (cM A)=A.1*A.1ᵀ:=by
 cases d with
 | zero=>ext r s;change (0:aQ _ _ Rl) r s=_;simp[mul_apply]
 | succ e =>
  ext r s;change ((factorial e:Rl)⁻¹)*∑g:Fin e->Fin N,dH (plucker A.1) (Fin.cons r g)*dH (plucker A.1) (Fin.cons s g) =∑c:Fin (e+1),A.1 r c*A.1 s c
  have L:∀M:aQ (Fin (e+1)) (Fin (e+1)) Rl,M.det=∑ σ:Perm (Fin (e+1)),((Perm.sign σ:ℤ):Rl)*∏ a:Fin (e+1),M a (σ a):=fun M=>by
   rw[←det_transpose,Matrix.det_apply'];refine au rfl fun σ _=>by
     rcases Int.units_eq_one_or (Perm.sign σ) with h|h<;>simp[h]
  simp only [gA,L,submatrix_apply,id_eq]
  have v:∑g:Fin e->Fin N,(∑ σ:Perm (Fin (e+1)),((Perm.sign σ:ℤ):Rl) *∏ a:Fin (e+1),A.1 (@Fin.cons e (fun _=>Fin N) r g a) (σ a)) *(∑ τ:Perm (Fin (e+1)),((Perm.sign τ:ℤ):Rl) *∏ a:Fin (e+1),A.1 (@Fin.cons e (fun _=>Fin N) s g a) (τ a)) =∑ σ:Perm (Fin (e+1)),A.1 r (σ 0)*A.1 s (σ 0):=by
   simp_rw[sum_mul,mul_sum];rw[cg];simp_rw[cg (s:=univ (α:=Fin e->Fin N))];refine au rfl fun σ _=>?_
   have l:∀ τ:Perm (Fin (e+1)),(∑g:Fin e->Fin N,(((Perm.sign σ:ℤ):Rl)*∏ a:Fin (e+1),A.1 (@Fin.cons e (fun _=>Fin N) r g a) (σ a)) *(((Perm.sign τ:ℤ):Rl)*∏ a:Fin (e+1),A.1 (@Fin.cons e (fun _=>Fin N) s g a) (τ a))) =
       if τ=σ then A.1 r (σ 0)*A.1 s (σ 0) else 0:=fun τ=>by
     simp_rw[Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ];have w:(∑g:Fin e->Fin N,(((Perm.sign σ:ℤ):Rl)*(A.1 r (σ 0)*∏ k:Fin e,A.1 (g k) (σ k.succ))) *(((Perm.sign τ:ℤ):Rl)*(A.1 s (τ 0)*∏ k:Fin e,A.1 (g k) (τ k.succ)))) =((Perm.sign σ:ℤ):Rl)*((Perm.sign τ:ℤ):Rl) *(A.1 r (σ 0)*A.1 s (τ 0)) *∏ k:Fin e,∑i:Fin N,A.1 i (σ k.succ)*A.1 i (τ k.succ):=(by rw[Fintype.prod_sum,mul_sum];refine au rfl fun g _=>by rw[Finset.prod_mul_distrib];ring);rw[w]
     have u:∀k:Fin e,(∑i:Fin N,A.1 i (σ k.succ)*A.1 i (τ k.succ)) =
        if σ k.succ=τ k.succ then 1 else 0:=fun k=>by
       simpa[mul_apply,one_apply] using ap (ap A.2 (σ k.succ)) (τ k.succ)
     simp_rw[u]
     by_cases y:τ=σ
     · subst y;have K:((Perm.sign τ:ℤ):Rl)*((Perm.sign τ:ℤ):Rl)=1:=by rcases Int.units_eq_one_or (Perm.sign τ) with h|h<;>simp[h]
       simp[K]
     · rw[aR y]
       have G:∃k:Fin e,σ k.succ≠τ k.succ:=by
        by_contra j;push Not at j;apply y;refine Equiv.ext fun a=>Fin.cases ?_ (fun k=>(j k).symm) a
        by_contra O
        have F:σ (σ.symm (τ 0))=τ 0:=Equiv.apply_symm_apply _ _;rcases Fin.eq_zero_or_eq_succ (σ.symm (τ 0)) with W|⟨k,Q⟩
        · rw[W] at F;exact O F.symm
        · rw[Q,j k] at F;exact Fin.succ_ne_zero k (τ.injective F)
       rcases G with⟨D,q⟩
       rw[Finset.prod_eq_zero (a5 D) (aR q),mul_zero]
   simp[l]
  rw[v]
  have o:∀c:Fin (e+1),(univ.filter (fun σ:Perm (Fin (e+1))=>σ 0=c)).card =factorial e:=fun c=>by
   let τ₀:=swap (0:Fin (e+1)) c
   let H:Perm (Fin e)≃{σ:Perm (Fin (e+1)) // σ 0=c} :=
     { toFun := fun π => ⟨(Perm.decomposeFin.symm (0, π)).trans τ₀, by
         simp[τ₀,Perm.decomposeFin_symm_apply_zero]⟩
       invFun:=fun σ=>(Perm.decomposeFin (σ.1.trans τ₀.symm)).2
       left_inv:=fun π=>by
         have h:((Perm.decomposeFin.symm (0,π)).trans τ₀).trans τ₀.symm =Perm.decomposeFin.symm (0,π):=Equiv.ext fun x=>τ₀.symm_apply_apply _;dsimp only;rw[h,Perm.decomposeFin.apply_symm_apply]
       right_inv:=fun⟨σ,hσ⟩=>ah <| by
         have O:(Perm.decomposeFin (σ.trans τ₀.symm)).1=0:=by simp[Perm.decomposeFin,τ₀,hσ]
         have S:Perm.decomposeFin.symm
             (0,(Perm.decomposeFin (σ.trans τ₀.symm)).2)=σ.trans τ₀.symm:=by
           conv_rhs=>rw[←Perm.decomposeFin.symm_apply_apply (σ.trans τ₀.symm)]
           exact am Perm.decomposeFin.symm (b4 O.symm rfl)
         dsimp only;rw[S];exact Equiv.ext fun x=>τ₀.apply_symm_apply _}
   have P:=Fintype.card_congr H;rw[Fintype.card_perm,Fintype.card_fin] at P;rw[Fintype.card_subtype] at P;exact P.symm
  have B:(∑ σ:Perm (Fin (e+1)),A.1 r (σ 0)*A.1 s (σ 0)) =(factorial e:Rl)*∑c:Fin (e+1),A.1 r c*A.1 s c:=by
   rw[←Finset.sum_fiberwise_of_maps_to (g:=fun σ:Perm (Fin (e+1))=>σ 0)
     (fun _ _=>a5 _),mul_sum]
   refine au rfl fun c _=>?_
   trans ∑ σ∈univ.filter (fun σ:Perm (Fin (e+1))=>σ 0=c),A.1 r c*A.1 s c
   · refine au rfl fun σ hσ=>by rw[(mem_filter.mp hσ).2]
   · rw[Finset.sum_const,o c,nsmul_eq_mul]
  rw[B,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))]
lemma gT {d N:ℕ} (P:OG d N) :
    (bd P)ᵀ=bd P∧bd P*bd P=bd P:=by
  rcases P with⟨_,A,c,rfl⟩
  have e:bd (⟨plucker A,A,c,rfl⟩:OG d N)=A*Aᵀ:=dM ⟨A,c⟩;rw[e]
  exact ⟨by rw [transpose_mul, Matrix.transpose_transpose],
    by rw[Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,c,Matrix.one_mul]⟩
lemma eS {d N:ℕ} (Q:aJ N N) (P:OG d N) :
  bd (aW Q P)=Q.1*bd P*Q.1ᵀ:=by
 rcases P with⟨_,A,c,rfl⟩
 change bd (aW Q (cM ⟨A,c⟩))=Q.1*bd (cM ⟨A,c⟩)*Q.1ᵀ;rw[cO,dM,dM];simp[transpose_mul,Matrix.mul_assoc]
def fE (m:ℕ):OG 1 (m+1)≃ₜaK m:=by
 let v (i:Fin (m+1)):Fin 1↪Fin (m+1) :=
  ⟨fun _=>i,fun a b _=>Subsingleton.elim a b⟩
 have c:∀P:OG 1 (m+1),∑i:Fin (m+1),P.1 (v i)^2=1:=by intro⟨_,A,w,rfl⟩;have y:=ap (ap w 0) 0;have h0':∑i:Fin (m+1),A i 0^2=1:=(by simpa[mul_apply,sq] using y);rw[←h0'];refine au rfl fun i _=>by change (A.submatrix (v i) id).det^2=A i 0^2;rw[Matrix.det_fin_one];rfl
 let e:OG 1 (m+1)->aK m:=fun P=>⟨fun i=>P.1 (v i),c P⟩;have o:ak e:=ae (an fun i =>(af (v i)).comp (ac:ak (bZ:OG 1 (m+1)->_))) c
 have q:b8 e:=fun P Q h=>by
  apply ah;funext j
  have:j=v (j 0):=by ext a;fin_cases a;rfl
  rw[this];exact ap (am bZ h) (j 0)
 have l:gj e:=fun u=>by
  let A:aQ (Fin (m+1)) (Fin 1) Rl:=fun i _=>u.1 i;have w:Aᵀ*A=1:=by ext a b;fin_cases a;fin_cases b;change (∑i,u.1 i*u.1 i)=1;simpa[sq] using u.2
  refine⟨⟨plucker A,A,w,rfl⟩,ah (funext fun i=>?_)⟩;dsimp [e];rw[plucker,Matrix.det_fin_one];rfl
 exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective e ⟨q,l⟩) o
def d7 {d m:ℕ}:C(OG d m,OG d (m+1)) :=
 ⟨fun P=>⟨fun j =>
    if h:∀a:Fin d,(j a).1< m then
      P.1 ⟨fun a=>⟨(j a).1,h a⟩,fun a b e=>j.injective (bm (am (fun x:Fin m=>x.1) e))⟩
    else 0,by
    rcases P with⟨_,A,q,rfl⟩
    let B:aQ (Fin (m+1)) (Fin d) Rl:=fun i a =>
      if hi:i.1< m then A ⟨i.1,hi⟩ a else 0
    refine⟨B,?_,funext fun j=>?_⟩
    · ext a b;change (∑i,B i a*B i b)=(1:aQ (Fin d) (Fin d) Rl) a b;simpa[B,sum_univ_castSucc,mul_apply,Fin.is_lt] using ap (ap q a) b
    · by_cases h:∀a:Fin d,(j a).1< m
      · rw[bC h];exact am Matrix.det (ib fun a b=>by change B (j a) b=A ⟨(j a).1,h a⟩ b;simp[B,h a])
      · rw[bM h];push Not at h;rcases h with⟨c,l⟩
        have o:¬(j c).1< m:=(by omega);exact Matrix.det_eq_zero_of_row_eq_zero c fun b=>by simp[submatrix,B,o]⟩,
  ae (an fun j=>by
   by_cases h:∀a:Fin d,(j a).1< m
   · simp only [bC h];exact(af _).comp ac
   · simp only [bM h];exact ag) _⟩
lemma g6 {d m:ℕ} (A:aJ d m) :
   d7 (cM A)=cM ⟨fun i a=>if e:i.1< m then A.1 ⟨i.1,e⟩ a else 0,by
    ext a b;have q:(∑i:Fin m,A.1 i a*A.1 i b)=if a=b then 1 else 0:=by simpa[mul_apply,one_apply] using ap (ap A.2 a) b
    change (∑i:Fin (m+1),(if e:i.1< m then A.1 ⟨i.1,e⟩ a else 0) *
     (if e:i.1< m then A.1 ⟨i.1,e⟩ b else 0))=if a=b then 1 else 0
    rw[←q,sum_univ_castSucc];simp only [Fin.val_castSucc,Fin.is_lt,↓reduceDIte,Fin.eta,Fin.val_last,lt_self_iff_false,mul_zero,add_zero]⟩:=by
 apply ah;funext j;dsimp only [d7,cM,plucker,coe_mk]
 by_cases h:∀a:Fin d,(j a).1< m
 · rw[bC h];exact am Matrix.det (ib fun a b=>by change A.1 ⟨(j a).1,h a⟩ b=(if e:(j a).1< m then A.1 ⟨(j a).1,e⟩ b else 0);rw[bC (h a)])
 · rw[bM h];push Not at h;rcases h with⟨c,l⟩
   have o:¬(j c).1< m:=(by omega);exact(Matrix.det_eq_zero_of_row_eq_zero c fun b=>by simp[submatrix,o]).symm
def bS {d m:ℕ} (A:aQ (Fin m) (Fin d) Rl):aQ (Fin (m+1)) (Fin (d+1)) Rl :=
 fun i a =>
  if hi:i.1< m then
   if ha:a.1< d then A ⟨i.1,hi⟩ ⟨a.1,ha⟩ else 0
  else if a.1< d then 0 else 1
lemma gz {d m:ℕ} (A:aJ d m):bE (d+1) (m+1) (bS A.1):=by
 ext a b;change (∑i:Fin (m+1),bS A.1 i a*bS A.1 i b)=if a=b then 1 else 0;rw[sum_univ_castSucc]
 by_cases c:a.1< d<;>by_cases j:b.1< d
 · have heq:(⟨a.1,c⟩:Fin d)=⟨b.1,j⟩↔a=b :=
    ⟨fun e=>bm (am (fun x:Fin d=>x.1) e),fun e=>by cases e;rfl⟩
   simpa[bS,c,j,Fin.is_lt,mul_apply,one_apply,heq] using ap (ap A.2 ⟨a.1,c⟩) ⟨b.1,j⟩
 · have h:a≠b:=fun e=>j (e ▸ c);simp[bS,c,j,h]
 · have h:a≠b:=fun e=>c (e ▸ j);simp[bS,c,j,h]
 · have heq:a=b:=bm (by omega);subst heq;simp[bS,c,Fin.is_lt]
lemma fo {d m:ℕ} (A:aQ (Fin m) (Fin d) Rl) (j:Fin (d+1)↪Fin (m+1)) :
   plucker (bS A) j =
    if h:∃i:Fin (d+1),j i=ay m then
     let i:=bL h
     have o:∀b:Fin d,(j (i.succAbove b)).1< m:=fun b=>by
      have u:j (i.succAbove b)≠ay m:=fun e =>Fin.succAbove_ne i b (j.injective (e.trans (ex h).symm));exact a4 (Nat.lt_succ_iff.mp (j _).2) (fun e=>u (bm e))
     (-1:Rl)^(i.1+d)*plucker A ⟨fun b=>⟨(j (i.succAbove b)).1,o b⟩,fun w y e=>i.succAbove_right_injective (j.injective (bm (am (fun x:Fin m=>x.1) e)))⟩
    else 0:=by
 by_cases h:∃i:Fin (d+1),j i=ay m
 · rw[bC h];set i:=bL h;have l:j i=ay m:=ex h;change ((bS A).submatrix j id).det=_;rw[Matrix.det_succ_row _ i,sum_univ_castSucc]
   have q:∀b:Fin d,((bS A).submatrix j id) i b.castSucc=0:=fun b=>by
    simp[bS,l,b.2]
   have v:((bS A).submatrix j id) i (ay d)=1:=(by simp[bS,l]);have hz':(∑x:Fin d,(-1:Rl)^(i.1+x.castSucc.1)*((bS A).submatrix j id) i x.castSucc *(((bS A).submatrix j id).submatrix i.succAbove x.castSucc.succAbove).det)=0 :=cA fun x _=>(by rw[q x,mul_zero,zero_mul]);rw[hz',zero_add,v,mul_one,Fin.val_last];refine am ((-1:Rl)^((bL h).1+d)*·) (am Matrix.det (ib fun b c=>?_));have o:(j (i.succAbove b)).1< m:=by have u:j (i.succAbove b)≠ay m:=fun e =>Fin.succAbove_ne i b (j.injective (e.trans l.symm));exact a4 (Nat.lt_succ_iff.mp (j _).2) (fun e=>u (bm e))
   change bS A (j (i.succAbove b)) ((ay d).succAbove c)=A ⟨(j (i.succAbove b)).1,_⟩ c;have B:c.castSucc.1< d:=c.2;rw[h9];dsimp only [bS];rw[bC o,bC B];rfl
 · rw[bM h];push Not at h;have o:∀a:Fin (d+1),(j a).1< m:=fun a =>a4 (Nat.lt_succ_iff.mp (j a).2) (fun e=>h a (bm e));exact Matrix.det_eq_zero_of_column_eq_zero (ay d) fun a=>by simp[bS,o a]
def ez {d m:ℕ} :
   C(OG d m,OG (d+1) (m+1)) :=
 ⟨fun P=>⟨fun j =>
     if h:∃c:Fin (d+1),j c=ay m then
       let c:=bL h
       have i:∀b:Fin d,(j (c.succAbove b)).1< m:=fun b=>by
        have l:j (c.succAbove b)≠ay m:=fun e =>Fin.succAbove_ne c b (j.injective (e.trans (ex h).symm));exact a4 (Nat.lt_succ_iff.mp (j _).2) (fun e=>l (bm e))
       (-1:Rl)^(c.1+d)*P.1 ⟨fun b=>⟨(j (c.succAbove b)).1,i b⟩,fun o q e=>c.succAbove_right_injective (j.injective (bm (am (fun x:Fin m=>x.1) e)))⟩
     else 0,by
     rcases P with⟨_,A,u,rfl⟩
     exact⟨bS A,gz ⟨A,u⟩,funext (fo A)⟩⟩,
  ae (an fun j=>by
    by_cases h:∃c:Fin (d+1),j c=ay m
    · simp only [bC h];exact ar ((af _).comp ac)
    · simp only [bM h];exact ag) _⟩
lemma hO {d m:ℕ} (A:aJ d m) :
  ez (cM A)=cM ⟨bS A.1,gz A⟩ :=
 ah (funext fun j=>(fo A.1 j).symm)
def al {d m:ℕ} (P:OG d (m+1)):Rl :=
 bd P (ay m) (ay m)
lemma cX (d m:ℕ):ak (al (d:=d) (m:=m)) :=(af (ay m)).comp ((af (ay m)).comp bd.continuous)
lemma cY {d m:ℕ} (A:aJ d (m+1)) :
  al (cM A)=∑a:Fin d,A.1 (ay m) a^2:=by
 simp[al,dM,mul_apply,sq]
lemma en {d m:ℕ} (P:OG d (m+1)) :
  ∑i:Fin (m+1),bd P i (ay m)^2=al P:=by
 obtain⟨e,j⟩:=gT P;have h:=ap (ap j (ay m)) (ay m);rw[mul_apply] at h;refine(au rfl fun i _=>?_).trans h;have c:bd P (ay m) i=bd P i (ay m) :=(ap (ap e (ay m)) i).symm;rw[sq,c]
lemma jV {d m:ℕ} (P:OG d (m+1)) :
  0≤al P∧al P≤1:=by
 have c:=en P;have h:0≤al P:=(by rw[←c];exact ew fun i _=>aq _);have e:al P^2≤al P:=(by change (bd P (ay m) (ay m))^2≤al P;rw[←c];exact single_le_sum (f:=fun k=>bd P k (ay m)^2) (fun k _=>aq _) (a5 (ay m)));exact⟨h,by nlinarith⟩
lemma ir {d m:ℕ} (Q:OG d m):al (d7 Q)=0:=by
 rcases Q with⟨_,A,c,rfl⟩
 change al (d7 (cM ⟨A,c⟩))=0;rw[g6,cY];simp
lemma eJ {d m:ℕ} (Q:OG d m):al (ez Q)=1:=by
 rcases Q with⟨_,A,c,rfl⟩
 change al (ez (cM ⟨A,c⟩))=1;rw[hO,cY,sum_univ_castSucc];simp[bS]
def ei {d m:ℕ} (j:Fin d↪Fin m):Fin d↪Fin (m+1) :=
 ⟨fun a=>(j a).castSucc,fun _ _ e=>j.injective (Fin.castSucc_inj.mp e)⟩
def eK {d m:ℕ} (j:Fin d↪Fin m):Fin (d+1)↪Fin (m+1) :=
 ⟨lastCases (ay m) (fun a=>(j a).castSucc),fun a b=>by
  refine lastCases ?_ (fun h=>?_) a<;>refine lastCases ?_ (fun c=>?_) b
  · intro _;rfl
  · intro e;simp only [lastCases_last,lastCases_castSucc] at e;exact absurd e (castSucc_ne_last _).symm
  · intro e;simp only [lastCases_last,lastCases_castSucc] at e;exact absurd e (castSucc_ne_last _)
  · intro e;simp only [lastCases_castSucc] at e;exact am Fin.castSucc (j.injective (Fin.castSucc_inj.mp e))⟩
lemma fH {d m:ℕ} (P:OG d (m+1)) (hP:al P<1)
   (s:Rl) (_hs0:0≤s) (_hs1:s≤1) :
   let μ:=s*(2-s);let q:=√(1-μ*al P)
   (0<1-μ*al P) ∧
   ∃B:aJ d (m+1),(∀j:Fin d↪Fin (m+1),plucker B.1 j=(if ay m∈Set.range j then 1-s else 1)/q*P.1 j) ∧
     al (cM B)<1:=by
 intro μ q;have bu:=jV P;have a1:1-μ=(1-s)^2:=by dsimp [μ];ring
 have o:0<1-μ*al P:=by
   have:1-μ*al P=(1-al P)+(1-s)^2*al P:=by dsimp [μ];ring
   rw[this];nlinarith[aq (1-s)]
 have hq:0< q:=bo o;have av:q^2=1-μ*al P:=sq_sqrt (aT o);refine⟨o,?_⟩;obtain⟨A,hA,Z⟩:=P.2;have c:∑a:Fin d,A (ay m) a^2=al P:=(by have:P=cM ⟨A,hA⟩:=ah Z.symm;rw[this,cY]);let r:Fin d->Rl:=fun a=>A (ay m) a;have L:dotProduct r r=al P:=(by simpa[dotProduct,r,sq] using c);let β:Rl:=if al P=0 then 0 else (q⁻¹-1)/al P
 have hβlam:1+β*al P=q⁻¹:=by
   dsimp [β];split_ifs with h0
   · simp[q,h0]
   · rw[div_mul_cancel₀ _ h0];ring
 let D:aQ (Fin (m+1)) (Fin (m+1)) Rl :=jg fun i=>if i=ay m then 1-s else 1;let E:aQ (Fin d) (Fin d) Rl:=fun a b=>r a*r b;let R:aQ (Fin d) (Fin d) Rl:=1+β•E;let B:aQ (Fin (m+1)) (Fin d) Rl:=D*A*R;have u:E*E=al P•E:=by ext a b;change (∑x:Fin d,r a*r x*(r x*r b))=al P*(r a*r b);have hrr':al P=∑x:Fin d,r x*r x:=L.symm;rw[hrr',sum_mul];exact au rfl fun _ _=>by ring
 have S:(D*A)ᵀ*(D*A)=1-μ•E:=by
   ext a b;have ha:(∑i:Fin m,A i.castSucc a*A i.castSucc b)+A (ay m) a*A (ay m) b =(1:aQ (Fin d) (Fin d) Rl) a b:=by simpa[mul_apply,sum_univ_castSucc] using ap (ap hA a) b
   have hl:((D*A)ᵀ*(D*A)) a b=(∑i:Fin m,A i.castSucc a*A i.castSucc b) +(1-s)^2*(A (ay m) a*A (ay m) b):=by
     change (∑i:Fin (m+1),(D*A) i a*(D*A) i b)=_
     have hd:∀i x,(D*A) i x=(if i=ay m then 1-s else 1)*A i x :=
       fun i x=>by simp[D,mul_apply,Matrix.diagonal_apply]
     simp_rw[hd];rw[sum_univ_castSucc];simp only [castSucc_ne_last,↓reduceIte,one_mul];ring
   rw[hl,←a1];change _=(1:aQ (Fin d) (Fin d) Rl) a b-μ*(r a*r b);dsimp only [r];linear_combination ha
 have F:Rᵀ=R:=by
   ext a b;change (if b=a then 1 else 0)+β*(r b*r a)=(if a=b then 1 else 0)+β*(r a*r b)
   by_cases h:a=b<;>simp[h,eq_comm,mul_comm]
 have hB:bE d (m+1) B:=by
   change Bᵀ*B=1
   have v:(2*β-μ+(β^2-2*β*μ-β^2*μ*al P)*al P)•E=0:=by
     by_cases h0:al P=0
     · have a3:∀a,r a=0:=fun a=>sq_eq_zero_iff.mp (bD
         (le_trans (single_le_sum (f:=fun k=>r k^2) (fun k _=>aq _) (a5 a))
          (by linarith[L])) (aq _))
       ext a b;change _*(r a*r b)=0;rw[a3 a,zero_mul,mul_zero]
     · have O:(1+β*al P)^2*(1-μ*al P)=1:=(by rw[hβlam,inv_pow,←av,inv_mul_cancel₀ (bG (cS hq))]);have h2:al P*(2*β-μ +(β^2-2*β*μ-β^2*μ*al P)*al P)=0:=(by linear_combination O);rw[(mul_eq_zero.mp h2).resolve_left h0,zero_smul]
   calc Bᵀ*B=R*(1-μ•E)*R:=by
         have:Bᵀ*B=Rᵀ*((D*A)ᵀ*(D*A))*R:=by simp[B,transpose_mul,Matrix.mul_assoc]
         rw[this,F,S]
     _=1+(2*β-μ+(β^2-2*β*μ-β^2*μ*al P)*al P)•E:=by
         simp only [R,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,smul_mul,Matrix.mul_smul,u,smul_smul]
         ext a b;simp only [Matrix.add_apply,Matrix.sub_apply,one_apply,
          Matrix.smul_apply,smul_eq_mul];ring
     _=1:=by rw[v,add_zero]
 have H:R.det=q⁻¹:=by
   have O:R=1+Matrix.replicateCol (Fin 1) (β•r)*Matrix.replicateRow (Fin 1) r:=(by ext a b;change (if a=b then 1 else 0)+β*(r a*r b)=(if a=b then 1 else 0)+∑_:Fin 1,β*r a*r b;simp[mul_assoc]);rw[O,Matrix.det_one_add_mul_comm];have Q:(1+Matrix.replicateRow (Fin 1) r*Matrix.replicateCol (Fin 1) (β•r)).det =1+dotProduct r (β•r):=(by rw[Matrix.det_fin_one];simp[mul_apply,Matrix.replicateRow,Matrix.replicateCol,dotProduct]);rw[Q]
   have bc:dotProduct r (β•r)=β*al P:=by
     change (∑x:Fin d,r x*(β*r x))=β*al P
     have:(∑x:Fin d,r x*(β*r x))=β*∑x:Fin d,r x^2:=by rw[mul_sum];exact au rfl fun _ _=>by ring
     rw[this];dsimp only [r];rw[c]
   rwa[bc]
 refine⟨⟨B,hB⟩,fun j=>?_,?_⟩
 · have K:=ap (ek (D*A) R) j;rw[H] at K;change plucker B j=q⁻¹*((D*A).submatrix j id).det at K;have Y:(D*A).submatrix j id =(jg fun a=>if j a=ay m then 1-s else 1)*A.submatrix j id:=by ext a b;simp[D,diagonal_mul]
   have G:(∏ a:Fin d,if j a=ay m then 1-s else 1) =
       if ay m∈Set.range j then 1-s else 1:=by
     by_cases hr:ay m∈Set.range j
     · rcases hr with⟨w,l⟩
       rw[bn ⟨w,l⟩,←Finset.mul_prod_erase _ _ (a5 w),bn l]
       have O:∀a∈univ.erase w,(if j a=ay m then 1-s else 1)=1 :=
         fun a ha=>aR fun e=>(mem_erase.mp ha).1 (j.injective (e.trans l.symm))
       rw[Finset.prod_congr rfl O,Finset.prod_const_one,mul_one]
     · rw[aR hr];exact Finset.prod_eq_one fun a _=>aR fun e=>hr ⟨a,e⟩
   rw[K,Y,det_mul,Matrix.det_diagonal,G,←Z];dsimp [plucker];ring
 · rw[cY]
   have W:∀a:Fin d,B (ay m) a=((1-s)*q⁻¹)*r a:=fun a=>by
     have bj:∑x:Fin d,r x*r x=al P:=L
     have ba:B (ay m) a=(1-s)*r a+(1-s)*β*al P*r a:=by
       change (∑x:Fin d,(D*A) (ay m) x*((if x=a then 1 else 0)+β*(r x*r a)))=_;have hda':∀x,(D*A) (ay m) x=(1-s)*r x:=fun x=>(by simp[D,diagonal_mul,r]);simp_rw[hda',mul_add];rw[sum_add_distrib];have bi:(∑x:Fin d,(1-s)*r x*if x=a then 1 else 0)=(1-s)*r a:=(by simp);have a2:(∑x:Fin d,(1-s)*r x*(β*(r x*r a)))=(1-s)*β*(∑x:Fin d,r x^2)*r a:=(by rw[mul_sum,sum_mul];exact au rfl fun _ _=>by ring);rw[bi,a2];dsimp only [r];rw[c]
     rw[ba];calc (1-s)*r a+(1-s)*β*al P*r a
         = (1-s)*(1+β*al P)*r a:=by ring
       _=(1-s)*q⁻¹*r a:=by rw[hβlam]
   have y:(∑a:Fin d,B (ay m) a^2)=(1-s)^2*al P/(1-μ*al P):=by have O:(∑a:Fin d,B (ay m) a^2)=((1-s)*q⁻¹)^2*∑a:Fin d,r a^2:=(by simp_rw[W,iT];rw[←mul_sum]);rw[O];dsimp only [r];rw[c,iT,inv_pow,←av];ring
   rw[y]
   have a0:(1-s)^2*al P<1-μ*al P:=by
     have:(1-μ*al P)-(1-s)^2*al P=1-al P:=by dsimp [μ];ring
     linarith
   exact(div_lt_one o).mpr a0
lemma kD {d m:ℕ} (P:OG d (m+1)) (w:al P<1) :
   ∃c:aQ (Fin m) (Fin d) Rl,cᵀ*c=1 ∧plucker c=fun j=>(√(1-al P))⁻¹*P.1 (ei j):=by
 obtain⟨_,B,l,_⟩:=fH P w 1 eO le_rfl
 have u:∀a:Fin d,B.1 (ay m) a=0:=by
   have o:∑a:Fin d,B.1 (ay m) a^2=0:=by
    have y:al (cM B)=0:=by
     cases d with
     | zero=>rw[cY];simp
     | succ e =>
      change ((factorial e:Rl)⁻¹)*∑g:Fin e->Fin (m+1),dH (plucker B.1) (Fin.cons (ay m) g)*_=0
      have v:∀g:Fin e->Fin (m+1),dH (plucker B.1) (Fin.cons (ay m) g)=0:=fun g=>by
       classical
       dsimp [dH];split_ifs with hf
       · rw[l ⟨Fin.cons (ay m) g,hf⟩,bn ⟨0,rfl⟩];simp
       · rfl
      simp[v]
    rwa[←cY]
   intro a
   exact sq_eq_zero_iff.mp (bD
    (le_trans (single_le_sum (f:=fun k=>B.1 (ay m) k^2) (fun k _=>aq _) (a5 a)) (le_of_eq o))
    (aq _))
 let c:aQ (Fin m) (Fin d) Rl:=fun i a=>B.1 i.castSucc a;refine⟨c,?_,funext fun j=>?_⟩
 · ext a b;change (∑i,c i a*c i b)=(1:aQ (Fin d) (Fin d) Rl) a b;simpa[c,mul_apply,sum_univ_castSucc,u] using ap (ap B.2 a) b
 · have h:=l (ei j);have q:ay m∉Set.range (ei j):=(by rintro ⟨a,ha⟩;exact castSucc_ne_last (j a) ha);rw[aR q,one_div,show(1:Rl)*(2-1)=1 by norm_num,one_mul] at h;exact h
def fg (d m:ℕ) :
  iZ {P:OG d (m+1) // al P<1} (OG d m):=by
 let q:C({P:OG d (m+1) // al P<1},OG d m) :=
  ⟨fun P=>⟨fun j=>(√(1-al P.1))⁻¹*P.1.1 (ei j),kD P.1 P.2⟩,ae (an fun j =>(Continuous.inv₀ (bh (aO
       ((cX d m).comp ac)))
       (fun P=>bG (bo (sub_pos.mpr P.2)))).mul
     ((af (ei j)).comp (aa ac))) _⟩
 let l:C(OG d m,{P:OG d (m+1) // al P<1}) :=
  ⟨fun Q=>⟨d7 Q,by rw[ir];norm_num⟩,ae d7.continuous (fun Q=>by rw[ir];norm_num)⟩
 have v:∀p:{P:OG d (m+1) // al P<1}×UI,
    (∃A:aQ (Fin (m+1)) (Fin d) Rl,Aᵀ*A=1 ∧plucker A=fun j:Fin d↪Fin (m+1) =>(if ay m∈Set.range j then 1-(p.2:Rl) else 1) /
         √(1-(p.2:Rl)*(2-(p.2:Rl))*al p.1.1)*p.1.1.1 j):=fun p=>by
  obtain⟨_,B,i,_⟩:=fH p.1.1 p.1.2 p.2 p.2.2.1 p.2.2.2;exact⟨B.1,B.2,funext i⟩
 have e:∀p:{P:OG d (m+1) // al P<1}×UI,
    al ⟨_,v p⟩<1:=fun p=>by
  obtain⟨_,B,i,F⟩:=fH p.1.1 p.1.2 p.2 p.2.2.1 p.2.2.2
  have:(⟨_,v p⟩:OG d (m+1))=cM B:=ah (funext i).symm
  rwa[this]
 have c:ak (fun p:{P:OG d (m+1) // al P<1}×UI =>
    √(1-(p.2:Rl)*(2-(p.2:Rl))*al p.1.1)):=by
  have y:ak (fun p:{P:OG d (m+1) // al P<1}×UI =>
      (p.2:Rl)):=aa aH
  exact bh (aO
    ((y.mul (aO y)).mul
      ((cX d m).comp (aa az))))
 exact
  { toFun := q
    invFun:=l
    aU:=⟨fun p=>⟨⟨_,v p⟩,e p⟩,ae (ae (an fun j=>by
        classical
        have o:ak (fun p:{P:OG d (m+1) // al P<1}×UI =>
            if ay m∈Set.range j then 1-(p.2:Rl) else 1):=by
          by_cases D:ay m∈Set.range j
          · simp only [bn D];exact aO (aa aH)
          · simp only [aR D];exact ag
        exact(o.div c fun p=>bG (bo
          (fH p.1.1 p.1.2 p.2 p.2.2.1 p.2.2.2).1)).mul
          ((af j).comp (aa
            (aa az)))) _) _⟩
    cC:=fun P=>by apply ah;apply ah;funext j;simp
    c4:=fun P=>by
      apply ah;apply ah;funext j
      change (if ay m∈Set.range j then 1-(1:Rl) else 1) /
          √(1-(1:Rl)*(2-1)*al P.1)*P.1.1 j=(d7 (q P)).1 j
      by_cases h:∀a:Fin d,(j a).1< m
      · have u:ay m∉Set.range j:=(by rintro ⟨a,w⟩;have:=h a;rw[w] at this;exact Nat.lt_irrefl m this);rw[aR u,show(1:Rl)-1*(2-1)*al P.1=1-al P.1 by ring];rw[one_div];dsimp only [d7,coe_mk];rw[bC h];exact am ((√(1-al P.1))⁻¹*P.1.1 ·) (by ext a;rfl)
      · have G:ay m∈Set.range j:=by
          push Not at h;rcases h with⟨a,w⟩
          exact⟨a,bm (by have:=(j a).2;change (j a).1=m;omega)⟩
        rw[bn G,sub_self,zero_div,zero_mul];dsimp only [d7,coe_mk];rw[bM h]
    e5:=⟨fun p=>p.1,az⟩
    gB:=fun _=>rfl
    gh:=fun Q=>by
      apply ah;funext j;have h:∀a:Fin d,(ei j a).1< m:=fun a=>(j a).2;change Q.1 j=(√(1-al (d7 Q)))⁻¹*(d7 Q).1 (ei j);rw[ir,sub_zero,sqrt_one,inv_one,one_mul];dsimp only [d7,coe_mk];rw[bC h];exact am Q.1 (by ext a;rfl)}
def bg {m:ℕ} (u:aK m):aQ (Fin (m+1)) (Fin (m+1)) Rl :=
 let c:Rl:=u.1 (ay m);let e:Fin (m+1)->Rl:=fun i=>if i=ay m then 1 else 0;let v:Fin (m+1)->Rl:=fun i=>if i=ay m then 0 else u.1 i
 fun i j=>(if i=j then 1 else 0)+e i*v j-v i*e j -
  (1-c)*(e i*e j)-(1/(1+c))*(v i*v j)
lemma aX {m:ℕ} (u:aK m) (hu:-1< u.1 (ay m)) :
   bE (m+1) (m+1) (bg u) ∧
   (bg u).mulVec u.1=(fun i=>if i=ay m then 1 else 0) ∧
   (bg u)ᵀ.mulVec (fun i=>if i=ay m then 1 else 0)=u.1 ∧
   (∀w:Fin (m+1)->Rl,w (ay m)=0->dotProduct u.1 w=0 ->(bg u)ᵀ.mulVec w=w):=by
 set c:Rl:=u.1 (ay m);let e:Fin (m+1)->Rl:=fun i=>if i=ay m then 1 else 0;let v:Fin (m+1)->Rl:=fun i=>if i=ay m then 0 else u.1 i;have D:1+c≠0:=(by linarith);have Q:∑i:Fin (m+1),v i*v i=1-c^2:=by have h:=u.2;rw[sum_univ_castSucc] at h ⊢;simp only [v,castSucc_ne_last,↓reduceIte,←sq];linarith
 have av:∀i,e i*v i=0:=fun i=>(by dsimp [e,v];split_ifs<;>simp);have q:∑i:Fin (m+1),v i*e i=0:=by simp[e,v]
 have L:∀i,u.1 i=c*e i+v i:=fun i=>by
   dsimp [e,v,c];split_ifs with hi
   · subst hi;ring
   · ring
 have K:∀w:Fin (m+1)->Rl,(bg u).mulVec w=fun i =>w i+(∑j,v j*w j)*e i-w (ay m)*v i -(1-c)*w (ay m)*e i-(1/(1+c))*(∑j,v j*w j)*v i:=fun w=>by
   funext i;simp only [mulVec,dotProduct,bg]
   change ∑j,((if i=j then 1 else 0)+e i*v j-v i*e j -
     (1-c)*(e i*e j)-(1/(1+c))*(v i*v j))*w j=_
   have o:∑j,e j*w j=w (ay m):=(by simp[e]);simp_rw[sub_mul,add_mul,sum_sub_distrib,sum_add_distrib];simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,a5,↓reduceIte];have h1:∑j,e i*v j*w j=(∑j,v j*w j)*e i:=(by rw[sum_mul];refine au rfl fun _ _=>by ring);have h2:∑j,v i*e j*w j=w (ay m)*v i:=(by rw[←o,sum_mul];refine au rfl fun _ _=>by ring);have h3:∑j,(1-c)*(e i*e j)*w j=(1-c)*w (ay m)*e i:=(by rw[←o,mul_sum,sum_mul];refine au rfl fun _ _=>by ring);have h4:∑j,1/(1+c)*(v i*v j)*w j=1/(1+c)*(∑j,v j*w j)*v i:=(by rw[mul_sum,sum_mul];refine au rfl fun _ _=>by ring);have h3':(∑x,e i*e x*w x)-∑x,c*(e i*e x)*w x=(1-c)*w (ay m)*e i:=(by rw[←sum_sub_distrib,←h3];exact au rfl fun _ _=>by ring);have h4':(∑x,(1+c)⁻¹*(v i*v x)*w x)=(1+c)⁻¹*(∑j,v j*w j)*v i:=(by simpa only [one_div] using h4);simp only [one_div];rw[h1,h2,h3',h4'];ring
 have l:∀w:Fin (m+1)->Rl,(bg u)ᵀ.mulVec w=fun i =>w i+w (ay m)*v i-(∑j,v j*w j)*e i -(1-c)*w (ay m)*e i-(1/(1+c))*(∑j,v j*w j)*v i:=fun w=>by
   funext i;simp only [mulVec,dotProduct,bg]
   change ∑j,((if j=i then 1 else 0)+e j*v i-v j*e i -
     (1-c)*(e j*e i)-(1/(1+c))*(v j*v i))*w j=_
   have o:∑j,e j*w j=w (ay m):=(by simp[e]);simp_rw[sub_mul,add_mul,sum_sub_distrib,sum_add_distrib];simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',a5,↓reduceIte];have h1:∑j,e j*v i*w j=w (ay m)*v i:=(by rw[←o,sum_mul];refine au rfl fun _ _=>by ring);have h2:∑j,v j*e i*w j=(∑j,v j*w j)*e i:=(by rw[sum_mul];refine au rfl fun _ _=>by ring);have h3:∑j,(1-c)*(e j*e i)*w j=(1-c)*w (ay m)*e i:=(by rw[←o,mul_sum,sum_mul];refine au rfl fun _ _=>by ring);have h4:∑j,1/(1+c)*(v j*v i)*w j=1/(1+c)*(∑j,v j*w j)*v i:=(by rw[mul_sum,sum_mul];refine au rfl fun _ _=>by ring);have h3':(∑x,e x*e i*w x)-∑x,c*(e x*e i)*w x=(1-c)*w (ay m)*e i:=(by rw[←sum_sub_distrib,←h3];exact au rfl fun _ _=>by ring);have h4':(∑x,(1+c)⁻¹*(v x*v i)*w x)=(1+c)⁻¹*(∑j,v j*w j)*v i:=(by simpa only [one_div] using h4);simp only [one_div];rw[h1,h2,h3',h4'];ring
 refine⟨?_,?_,?_,?_⟩
 · ext a b;have G:((bg u)ᵀ*bg u) a b =((bg u)ᵀ.mulVec (fun r=>bg u r b)) a:=(by simp[mul_apply,mulVec,dotProduct]);rw[G,l]
   have B:bg u (ay m) b=c*e b+v b:=by
     change (if ay m=b then 1 else 0)+e (ay m)*v b-v (ay m)*e b -
      (1-c)*(e (ay m)*e b)-(1/(1+c))*(v (ay m)*v b)=_
     have F:e (ay m)=1:=bn rfl;have a0:v (ay m)=0:=bn rfl;have Z:(if ay m=b then (1:Rl) else 0)=e b:=by dsimp [e];by_cases h:b=ay m<;>simp[h,eq_comm]
     rw[Z,F,a0];ring
   have y:∑j,v j*bg u j b=-(1-c^2)*e b+c*v b:=by
     have A:∀j,v j*bg u j b =(if j=b then v b else 0)-(v j*v j)*e b -
        (1/(1+c))*(v j*v j)*v b:=fun j=>by
      change v j*((if j=b then 1 else 0)+e j*v b-v j*e b -
        (1-c)*(e j*e b)-(1/(1+c))*(v j*v b))=_
      have O:v j*e j=0:=(by rw[mul_comm];exact av j);have a1:v j*(if j=b then 1 else 0)=if j=b then v b else 0:=by split_ifs with h<;>simp[h]
      linear_combination a1+v b*O-(1-c)*e b*O
     simp_rw[A,sum_sub_distrib];rw[Finset.sum_ite_eq' univ b,bn (a5 b),←sum_mul];have H:(∑x,(1/(1+c))*(v x*v x)*v b)=(1/(1+c))*(∑x,v x*v x)*v b:=(by rw[←sum_mul,←mul_sum]);have hmid':(∑x,(1+c)⁻¹*(v x*v x)*v b)=(1+c)⁻¹*(∑x,v x*v x)*v b:=(by simpa only [one_div] using H);simp only [one_div];rw[hmid',Q];field_simp[D];ring
   rw[B,y]
   change ((if a=b then 1 else 0)+e a*v b-v a*e b -
      (1-c)*(e a*e b)-(1/(1+c))*(v a*v b)) +
     (c*e b+v b)*v a-(-(1-c^2)*e b+c*v b)*e a -
     (1-c)*(c*e b+v b)*e a -
     (1/(1+c))*(-(1-c^2)*e b+c*v b)*v a=(if a=b then (1:Rl) else 0)
   field_simp[D];ring
 · rw[K];funext i;have W:∑j,v j*u.1 j=1-c^2:=(by rw[←Q];refine au rfl fun j _=>by dsimp [v];split_ifs<;>simp);rw[W,show u.1 (ay m)=c from rfl,L i];field_simp[D];ring
 · rw[l];funext i;have F:e (ay m)=1:=bn rfl;change e i+e (ay m)*v i-(∑j,v j*e j)*e i -(1-c)*e (ay m)*e i-1/(1+c)*(∑j,v j*e j)*v i=u.1 i;rw[q,F,L i];ring
 · intro w P S;rw[l];funext i
   have Y:∑j,v j*w j=0:=by
     rw[←S];refine au rfl fun j _=>by
      dsimp [v];split_ifs with hj
      · subst hj;simp[P]
      · rfl
   rw[P,Y];ring
lemma fm (m:ℕ) :
  bg (⟨fun i:Fin (m+1)=>if i=ay m then 1 else 0,by simp⟩:aK m)=1:=by
 ext i j;simp only [bg,↓reduceIte,one_apply]
 by_cases c:i=ay m<;>by_cases e:j=ay m<;>simp[c,e]
lemma ec (m:ℕ) :
  ak (fun u:{u:aK m // -1< u.1 (ay m)} =>
   (⟨bg u.1,(aX u.1 u.2).1⟩:aJ (m+1) (m+1))) :=
 ae (an fun i=>an fun j=>by
  have e:ak (fun u:{u:aK m // -1< u.1 (ay m)}=>u.1.1 (ay m)) :=
   (af (ay m)).comp (aa ac)
  have c:∀k,ak (fun u:{u:aK m // -1< u.1 (ay m)} =>
     if k=ay m then (0:Rl) else u.1.1 k):=fun k=>by
   by_cases h:k=ay m
   · simp only [bn h];exact ag
   · simp only [aR h];exact(af k).comp (aa ac)
  exact((((jm (ar (c j))).sub
   ((c i).mul ag)).sub
   ((aO e).mul ag)).sub
   ((continuous_const.div (jm e) fun u=>by change 1+u.1.1 (ay m)≠0;have:-1< u.1.1 (ay m):=u.2;linarith).mul
     ((c i).mul (c j))))) _
lemma fr {m:ℕ} (u:aK m) (L:-1< u.1 (ay m)) (s:UI) :
   let w:Fin (m+1)->Rl:=fun i =>(1-(s:Rl))*u.1 i+(s:Rl)*(if i=ay m then 1 else 0)
   (0<∑i,w i^2)∧(-1< w (ay m)/√(∑i,w i^2)):=by
 intro w;set c:=u.1 (ay m);have F:=s.2.1;have y:0≤1-(s:Rl):=dZ s.2.2;have q:∑i,w i^2=(1-(s:Rl))^2*(1-c^2)+((1-(s:Rl))*c+(s:Rl))^2:=by have v:=u.2;rw[sum_univ_castSucc] at v ⊢;simp only [w,castSucc_ne_last,↓reduceIte,mul_zero,add_zero,mul_one,iT,←mul_sum];rw[show ∑x:Fin m,u.1 x.castSucc^2=1-c^2 by linarith]
 have H:c^2≤1:=by
   have:c^2≤∑i,u.1 i^2 :=single_le_sum (f:=fun i=>u.1 i^2) (fun _ _=>aq _) (a5 (ay m))
   linarith[u.2]
 have h:0<∑i,w i^2:=by
   rw[q]
   by_cases v:(s:Rl)=1
   · rw[v];norm_num
   · have o:0<1-(s:Rl):=a4 y (fun e=>v (by linarith))
     by_cases D:c=1
     · rw[D];nlinarith
     · have A:c<1:=a4 (by nlinarith) D;nlinarith[cS o,show 0<1-c^2 by nlinarith,aq ((1-(s:Rl))*c+(s:Rl))]
 refine⟨h,?_⟩;have K:0<√(∑i,w i^2):=bo h;rw[lt_div_iff₀ K,neg_one_mul,show w (ay m)=(1-(s:Rl))*c+(s:Rl) by simp[w,c]]
 by_contra l;push Not at l;have G:∑i,w i^2≤((1-(s:Rl))*c+(s:Rl))^2:=(by have:=sq_sqrt (aT h);nlinarith);have j:(1-(s:Rl))^2*(1-c^2)=0:=(by nlinarith[aq (1-(s:Rl))]);rcases mul_eq_zero.mp j with B|B
 · have:(s:Rl)=1:=by nlinarith[sq_eq_zero_iff.mp B]
   rw[this] at l;linarith
 · have:c=1:=by nlinarith
   rw[this] at l;linarith
def em {m:ℕ} (u:aK m) (e:-1< u.1 (ay m)) (s:UI) :
   {v:aK m // -1< v.1 (ay m)} :=
 let w:Fin (m+1)->Rl:=fun i =>(1-(s:Rl))*u.1 i+(s:Rl)*(if i=ay m then 1 else 0);let r:=√(∑i,w i^2)
 ⟨⟨fun i=>w i/r,by
    have c:=(fr u e s).1;simp_rw[fG];rw[←sum_div,sq_sqrt (aT c)];exact dl (bG c)⟩,
  (fr u e s).2⟩
lemma ga {d m:ℕ} (hd:1≤d) (P:OG (d+1) (m+1))
  (hP:al P=1) :
  ∃Q:OG d m,(Q.1=fun j=>P.1 (eK j))∧ez Q=P:=by
 obtain⟨A,hA,b0⟩:=P.2;have H:∑a:Fin (d+1),A (ay m) a^2=1:=by rw[←cY ⟨A,hA⟩,show cM ⟨A,hA⟩=P from ah b0];exact hP
 let v1:aJ 1 (d+1):=⟨fun a _=>A (ay m) a,by
  ext x y;fin_cases x;fin_cases y
  change (∑a,A (ay m) a*A (ay m) a)=1;simpa[sq] using H⟩
 obtain⟨S0,av,ba⟩:=fJ (show 1< d+1 by omega) v1;let τ:Perm (Fin (d+1)):=swap 0 (ay d);let D:aQ (Fin (d+1)) (Fin (d+1)) Rl :=jg fun a=>if a=0 then -1 else 1;let S:aQ (Fin (d+1)) (Fin (d+1)) Rl:=S0.1.submatrix id τ*D
 have q:Sᵀ*S=1:=by
  ext a b;have h1':(∑i,S0.1 i (τ a)*S0.1 i (τ b))=if a=b then 1 else 0:=(by simpa only [mul_apply,transpose_apply,one_apply,τ.injective.eq_iff] using ap (ap S0.2 (τ a)) (τ b));change (∑i,S i a*S i b)=if a=b then 1 else 0
  have bu:∀ (c:Fin (d+1)) (i:Fin (d+1)),S i c=S0.1 i (τ c)*(if c=0 then -1 else 1) :=
    fun c i=>by simp[S,D,mul_diagonal]
  simp_rw[bu a,bu b]
  have O:(∑i,S0.1 i (τ a)*(if a=0 then -1 else 1)*(S0.1 i (τ b)*(if b=0 then -1 else 1))) =
      (if a=0 then -1 else 1)*(if b=0 then -1 else 1)*∑i,S0.1 i (τ a)*S0.1 i (τ b):=by
    rw[mul_sum];exact au rfl fun _ _=>by ring
  rw[O,h1'];by_cases bi:a=b
  · subst bi;rw[bn rfl];by_cases G:a=0<;>simp[G]
  · rw[aR bi,mul_zero]
 have F:S.det=1:=by have W:(0:Fin (d+1))≠ay d:=fun e=>(by have:=am Fin.val e;simp at this;omega);have h1:(S0.1.submatrix id τ).det=-1:=(by rw[←det_transpose];change (S0.1ᵀ.submatrix τ id).det=-1;rw[det_permute,Perm.sign_swap W,det_transpose,av];norm_num);have h2:D.det=-1:=(by simp[D,Matrix.det_diagonal]);rw[det_mul,h1,h2];norm_num
 have u:∀a:Fin (d+1),S a (ay d)=A (ay m) a:=fun a=>by
  have W:ay d≠(0:Fin (d+1)):=fun e=>(by have:=am Fin.val e;simp at this;omega);change (S0.1.submatrix id τ*D) a (ay d)=_;rw[mul_diagonal,aR W,mul_one];change S0.1 a (τ (ay d))=_;rw[Equiv.swap_apply_right];exact ba a 0
 let B:aQ (Fin (m+1)) (Fin (d+1)) Rl:=A*S;have hB:bE (d+1) (m+1) B:=(by change (A*S)ᵀ*(A*S)=1;rw[transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ,hA,Matrix.one_mul,q]);have Z:plucker B=P.1:=(by change plucker (A*S)=P.1;rw[ek,F,one_smul,b0]);have l:B (ay m) (ay d)=1:=by change (∑a,A (ay m) a*S a (ay d))=1;simp_rw[u,←sq];exact H
 have v:∀b:Fin d,B (ay m) b.castSucc=0:=fun b=>by
  have a3:(∑a:Fin (d+1),B (ay m) a^2)=1:=(by rw[←cY ⟨B,hB⟩,show cM ⟨B,hB⟩=P from ah Z];exact hP);rw[sum_univ_castSucc,l,one_pow] at a3
  exact sq_eq_zero_iff.mp (bD ((single_le_sum
    (f:=fun x:Fin d=>B (ay m) x.castSucc^2) (fun _ _=>aq _)
    (a5 b)).trans (by linarith)) (aq _))
 have L:∀k:Fin m,B k.castSucc (ay d)=0:=fun k=>by
  have a0:(∑i:Fin (m+1),B i (ay d)^2)=1:=(by simpa[mul_apply,sq] using ap (ap hB (ay d)) (ay d));rw[sum_univ_castSucc,l,one_pow] at a0
  exact sq_eq_zero_iff.mp (bD ((single_le_sum
    (f:=fun x:Fin m=>B x.castSucc (ay d)^2) (fun _ _=>aq _)
    (a5 k)).trans (by linarith)) (aq _))
 let h:aQ (Fin m) (Fin d) Rl:=fun i a=>B i.castSucc a.castSucc;have w:bE d m h:=by ext a b;change (∑k:Fin m,B k.castSucc a.castSucc*B k.castSucc b.castSucc)=if a=b then 1 else 0;have h1:(∑i:Fin (m+1),B i a.castSucc*B i b.castSucc)=if a=b then 1 else 0:=(by simpa[mul_apply,one_apply,Fin.castSucc_inj] using ap (ap hB a.castSucc) b.castSucc);rw[sum_univ_castSucc,v a,zero_mul,add_zero] at h1;exact h1
 have K:B=bS h:=ib fun i a=>by
  by_cases hi:i.1< m
  · have b2:(⟨i.1,hi⟩:Fin m).castSucc=i:=bm rfl
    by_cases G:a.1< d
    · simp only [bS,hi,G,↓reduceDIte];rfl
    · have Y:a=ay d:=bm (by have:=a.2;change a.1=d;omega);simp only [bS,hi,G,↓reduceDIte];rw[Y,←b2];exact L ⟨i.1,hi⟩
  · have bj:i=ay m:=bm (by have:=i.2;change i.1=m;omega)
    by_cases G:a.1< d
    · have b1:(⟨a.1,G⟩:Fin d).castSucc=a:=bm rfl;simp only [bS,hi,G,↓reduceDIte];rw[bj,←b1];exact v ⟨a.1,G⟩
    · have Y:a=ay d:=bm (by have:=a.2;change a.1=d;omega);simp only [bS,hi,G,↓reduceDIte];rw[bj,Y];exact l
 refine⟨cM ⟨h,w⟩,funext fun j=>?_,ah (by
  change (ez (cM ⟨h,w⟩)).1=P.1;rw[hO];change plucker (bS h)=P.1;rw[←K,Z])⟩
 change plucker h j=P.1 (eK j);rw[←Z,K,fo]
 have o:∃a2:Fin (d+1),eK j a2=ay m :=
  ⟨ay d,lastCases_last (motive:=fun _=>Fin (m+1))⟩
 rw[bC o];have bc:bL o=ay d :=(eK j).injective ((ex o).trans (lastCases_last (motive:=fun _=>Fin (m+1))).symm);have a1:(-1:Rl)^((bL o).1+d)=1:=(by rw[bc,Fin.val_last,←two_mul];exact Even.neg_one_pow ⟨d,by ring⟩);dsimp only;rw[a1,one_mul]
 exact am (plucker h) (Function.Embedding.ext fun b=>bm (by
  have hs:(bL o).succAbove b=b.castSucc:=(by rw[bc,h9]);change (j b).1=(eK j ((bL o).succAbove b)).1;rw[hs];exact(am Fin.val (lastCases_castSucc (motive:=fun _=>Fin (m+1)) (last:=ay m) (cast:=fun a=>(j a).castSucc) b)).symm))
def fQ {d m:ℕ} (P:OG d (m+1)):aK m :=
 ⟨fun i=>if al P≤0 then (if i=ay m then 1 else 0)
      else bd P i (ay m)/√(al P),by
  by_cases h:al P≤0
  · simp[h]
  · push Not at h;simp only [aR (not_le.mpr h),fG,←sum_div,en,sq_sqrt (aT h),dl (bG h)]⟩
lemma cp {d m:ℕ} (P:OG d (m+1)) (l:0< al P) :
  (∀i,(fQ P).1 i=bd P i (ay m)/√(al P)) ∧
  ((fQ P).1 (ay m)=√(al P)) ∧
  (0<(fQ P).1 (ay m)) ∧
  (al (aW ⟨bg (fQ P),(aX (fQ P) (by
    have h:¬al P≤0:=not_le.mpr l;have u:0<√(al P):=bo l;have F:(fQ P).1 (ay m)=√(al P):=(by dsimp only [fQ];rw[aR h];change al P/√(al P)=_;rw[div_eq_iff u.ne',←sq,sq_sqrt l.le]);linarith)).1⟩ P)=1):=by
 have h:¬al P≤0:=not_le.mpr l;have u:0<√(al P):=bo l
 have y:∀i,(fQ P).1 i=bd P i (ay m)/√(al P):=fun i=>by
  dsimp only [fQ];rw[aR h]
 have A:(fQ P).1 (ay m)=√(al P):=(by rw[y];change al P/√(al P)=_;rw[div_eq_iff u.ne',←sq,sq_sqrt l.le]);have D:0<(fQ P).1 (ay m):=A.symm ▸ u;refine⟨y,A,D,?_⟩;obtain⟨B,v,q,_⟩:=aX (fQ P) (by linarith);have w:(bd P).mulVec (fQ P).1=(fQ P).1:=by funext i;simp only [mulVec,dotProduct,y];have c:(∑j,bd P i j*(bd P j (ay m)/√(al P))) =(bd P*bd P) i (ay m)/√(al P):=(by rw[mul_apply,sum_div];exact au rfl fun _ _=>(mul_div_assoc _ _ _).symm);rw[c,(gT P).2]
 let e:Fin (m+1)->Rl:=fun i=>if i=ay m then 1 else 0;change (bd (aW ⟨bg (fQ P),B⟩ P)) (ay m) (ay m)=1
 have o:∀M:aQ (Fin (m+1)) (Fin (m+1)) Rl,M (ay m) (ay m)=dotProduct e (M.mulVec e):=fun M=>by
  simp[e,mulVec,dotProduct]
 rw[o (bd _),eS,←cd,←cd,q,w,v];simp[e,dotProduct]
lemma ju (d m:ℕ) :
  ak (fun P:{P:OG d (m+1) // 0< al P}=>fQ P.1) :=
 ae (an fun i=>by
  have c:ak (fun P:{P:OG d (m+1) // 0< al P} =>
    bd P.1 i (ay m)/√(al P.1)) :=
   ((af (ay m)).comp ((af i).comp
    (bd.continuous.comp ac))).div
    (bh ((cX d m).comp ac))
    (fun P=>bG (bo P.2))
  exact c.congr fun P=>((cp P.1 P.2).1 i).symm) _
def fD {d m:ℕ} (i:1≤d) :
   C({P:OG (d+1) (m+1) // 0< al P},
     OG d m) :=
 let h (P:{P:OG (d+1) (m+1) // 0< al P}) :
     aJ (m+1) (m+1) :=
   ⟨bg (fQ P.1),(aX (fQ P.1) (by linarith[(cp P.1 P.2).2.2.1])).1⟩
 have c:ak h:=(ec m).comp
   (ae (ju (d+1) m) fun P=>by linarith[(cp P.1 P.2).2.2.1])
 have e:ak (fun P:{P:OG (d+1) (m+1) // 0< al P} =>
     aW (h P) P.1):=e4.continuous.comp (c.prodMk ac)
 ⟨fun P=>⟨fun j=>(aW ⟨bg (fQ P.1),(aX (fQ P.1) (by linarith[(cp P.1 P.2).2.2.1])).1⟩ P.1).1 (eK j),by
     obtain⟨Q,l,_⟩:=ga i _ (cp P.1 P.2).2.2.2;rw[←l];exact Q.2⟩,
  ae (an fun j =>(af (eK j)).comp (aa e)) _⟩
lemma fp {d m:ℕ} (c:1≤d)
 (P:{P:OG (d+1) (m+1) // 0< al P}) (j:Fin d↪Fin m) :
 (fD c P).1 j =(aW ⟨bg (fQ P.1),(aX (fQ P.1) (by linarith[(cp P.1 P.2).2.2.1])).1⟩ P.1).1 (eK j):=rfl
lemma jW {d m:ℕ} (D:1≤d) (Q:OG d m)
  (c:0< al (ez Q)) :
  fD D ⟨ez Q,c⟩=Q:=by
 have o:al (ez Q)=1:=eJ Q
 have w:fQ (ez Q)=⟨fun i=>if i=ay m then 1 else 0,by simp⟩:=by
  apply ah;funext i;refine lastCases (by rw[(cp _ c).2.1,o,sqrt_one];simp) (fun k=>?_) i;have B:=en (ez Q);rw[sum_univ_castSucc,o] at B
  have F:bd (ez Q) k.castSucc (ay m)=0 :=sq_eq_zero_iff.mp (bD ((single_le_sum (f:=fun l:Fin m =>bd (ez Q) l.castSucc (ay m)^2)
    (fun _ _=>aq _) (a5 k)).trans
    (by have h:bd (ez Q) (ay m) (ay m)=1:=o;rw[h] at B;linarith)) (aq _))
  rw[(cp _ c).1 k.castSucc,F,zero_div];simp[castSucc_ne_last]
 apply ah;funext j;rw[fp D]
 have y:(⟨bg (fQ (ez Q)),(aX _ (by linarith[(cp _ c).2.2.1])).1⟩:aJ _ _) =
   ⟨1,by simp[bE]⟩:=ah (by dsimp only;rw[w,fm])
 rw[y,dP];rcases Q with⟨_,A,H,rfl⟩
 change (ez (cM ⟨A,H⟩)).1 (eK j)=plucker A j;rw[hO];change plucker (bS A) (eK j)=plucker A j;rw[fo]
 have e:∃u:Fin (d+1),eK j u=ay m :=
  ⟨ay d,lastCases_last (motive:=fun _=>Fin (m+1))⟩
 rw[bC e];have v:bL e=ay d :=(eK j).injective ((ex e).trans (lastCases_last (motive:=fun _=>Fin (m+1))).symm);have q:(-1:Rl)^((bL e).1+d)=1:=(by rw[v,Fin.val_last,←two_mul];exact Even.neg_one_pow ⟨d,by ring⟩);dsimp only;rw[q,one_mul]
 exact am (plucker A) (Function.Embedding.ext fun b=>bm (by
  have G:(bL e).succAbove b=b.castSucc:=(by rw[v,h9]);change (eK j ((bL e).succAbove b)).1=(j b).1;rw[G];exact am Fin.val (lastCases_castSucc (motive:=fun _=>Fin (m+1)) (last:=ay m) (cast:=fun a=>(j a).castSucc) b)))
lemma fV {d N:ℕ} (R:aJ N N) (Q:OG d N) :
  aW ⟨R.1ᵀ,b6 N R⟩ (aW R Q)=Q:=by
 rw[gH];have c:bE N N 1:=by change (1:aQ _ _ Rl)ᵀ*1=1;rw[transpose_one,mul_one]
 rw[show(⟨R.1ᵀ*R.1,eh ⟨R.1ᵀ,b6 N R⟩ R⟩:aJ N N) =
  ⟨1,c⟩ from ah R.2,dP]
lemma iP {d N:ℕ} (R:aJ N N) (Q:OG d N) :
  aW R (aW ⟨R.1ᵀ,b6 N R⟩ Q)=Q:=by
 rw[gH];have c:bE N N 1:=by change (1:aQ _ _ Rl)ᵀ*1=1;rw[transpose_one,mul_one]
 rw[show(⟨R.1*R.1ᵀ,eh R ⟨R.1ᵀ,b6 N R⟩⟩:aJ N N) =
  ⟨1,c⟩ from ah (mul_eq_one_comm.mpr R.2),dP]
def jr {d m:ℕ} (hd:1≤d) :
  iZ {P:OG (d+1) (m+1) // 0< al P}
     (OG d m):=by
 let l (P:{P:OG (d+1) (m+1) // 0< al P}) :
   aJ (m+1) (m+1) :=
  ⟨bg (fQ P.1),(aX (fQ P.1) (by linarith[(cp P.1 P.2).2.2.1])).1⟩
 let qP (P:{P:OG (d+1) (m+1) // 0< al P}) :
   OG (d+1) (m+1):=aW (l P) P.1
 have L:∀P,al (qP P)=1:=fun P=>(cp P.1 P.2).2.2.2;let h:=fD (d:=d) (m:=m) hd
 have A:∀P,ez (h P)=qP P:=fun P=>by
  obtain⟨Q,hQ,hR⟩:=ga hd (qP P) (L P)
  have:h P=Q:=ah hQ.symm;rw[this,hR]
 let F:C(OG d m,
   {P:OG (d+1) (m+1) // 0< al P}) :=
  ⟨fun Q=>⟨ez Q,by rw[eJ];norm_num⟩,ae ez.continuous (fun Q=>by rw[eJ];norm_num)⟩
 let u (p:{P:OG (d+1) (m+1) // 0< al P}×UI) :
   {v:aK m // -1< v.1 (ay m)} :=
  em (fQ p.1.1) (by linarith[(cp p.1.1 p.1.2).2.2.1]) p.2
 have y:ak u:=by
  let w (p:{P:OG (d+1) (m+1) // 0< al P}×UI) (i:Fin (m+1)):Rl :=
   (1-(p.2:Rl))*(fQ p.1.1).1 i+(p.2:Rl)*(if i=ay m then 1 else 0)
  have hw:∀i,ak (fun p=>w p i):=fun i =>((aO (aa aH)).mul
     ((af i).comp (aa
       ((ju (d+1) m).comp az)))).add
   ((aa aH).mul ag)
  have hr:ak (fun p=>√(∑i,w p i^2)) :=bh (continuous_finsetSum _ fun i _=>(hw i).pow 2)
  exact ae (ae (an fun i =>(hw i).div hr fun p=>bG (bo
     (fr (fQ p.1.1) (by linarith[(cp p.1.1 p.1.2).2.2.1]) p.2).1)) _) _
 let c (p:{P:OG (d+1) (m+1) // 0< al P}×UI) :
   aJ (m+1) (m+1) :=
  ⟨(bg (u p).1)ᵀ,b6 _ ⟨_,(aX (u p).1 (u p).2).1⟩⟩
 have j:ak c:=ae
  ((aa ((ec m).comp y)).matrix_transpose) _
 have D:∀p,0< al (aW (c p) (ez (h p.1))):=fun p=>by
  obtain⟨q,G,B⟩:=(h p.1).2;have heq:h p.1=cM ⟨q,G⟩:=ah B.symm;rw[heq,hO,cO,cY]
  have o:((c p).1*bS q) (ay m) (ay d) =(u p).1.1 (ay m):=by
   have O:((c p).1*bS q) (ay m) (ay d) =((bg (u p).1)ᵀ.mulVec (fun i=>if i=ay m then 1 else 0)) (ay m):=by
     simp only [c,mul_apply,mulVec,dotProduct];refine au rfl fun i _=>?_
     by_cases hi:i=ay m
     · subst hi;simp[bS]
     · have S:i.1< m:=a4 (Nat.lt_succ_iff.mp i.2) (fun e=>hi (bm e));simp[bS,S,hi]
   rw[O,(aX (u p).1 (u p).2).2.2.1]
  have K:0<(u p).1.1 (ay m):=by
   dsimp [u,em];apply div_pos
   · have hc:=(cp p.1.1 p.1.2).2.2.1;have a0:=p.2.2.1;have Z:0≤1-(p.2:Rl):=dZ p.2.2.2;simp only [↓reduceIte,mul_one]
     by_cases O:(p.2:Rl)=1
     · rw[O];norm_num
     · have av:0<1-(p.2:Rl):=a4 Z (fun e=>O (by linarith));nlinarith
   · exact bo (fr (fQ p.1.1) (by linarith[(cp p.1.1 p.1.2).2.2.1]) p.2).1
  exact lt_of_lt_of_le (by change 0<((c p).1*bS q) (ay m) (ay d)^2;rw[o];exact cS K)
   (single_le_sum (fun _ _=>aq _) (a5 (ay d)))
 exact
  { toFun := h
    invFun:=F
    aU:=⟨fun p=>⟨aW (c p) (ez (h p.1)),D p⟩,ae (e4.continuous.comp
        (j.prodMk (ez.continuous.comp (h.continuous.comp az)))) _⟩
    cC:=fun P=>by
      apply ah;change aW (c (P,0)) (ez (h P))=P.1;have W:(u (P,0)).1=fQ P.1:=by apply ah;funext i;simp[u,em,(fQ P.1).2]
      have H:c (P,0)=⟨(l P).1ᵀ,b6 _ (l P)⟩ :=
        ah (by dsimp [c,l];rw[W])
      rw[H,A P];exact fV (l P) P.1
    c4:=fun P=>by
      apply ah;dsimp only [coe_mk,F];have Y:(u (P,1)).1=⟨fun i=>if i=ay m then 1 else 0,by simp⟩:=(by apply ah;funext i;simp[u,em]);have H:c (P,1)=⟨1,by simp[bE]⟩:=(by apply ah;dsimp [c];rw[Y,fm,transpose_one]);change aW (c (P,1)) (ez (h P))=ez (h P);rw[H,dP]
    e5:=⟨fun p=>p.1,az⟩
    gB:=fun _=>rfl
    gh:=fun Q=>(jW hd Q (by rw[eJ];norm_num)).symm}
abbrev bz (d m:ℕ):Type :=
 {q:OG d (m+1)×aK m // (bd q.1).mulVec q.2.1=0}
def bW {m:ℕ} (w:aK m) (c:Rl) (e:c^2≤1):aK (m+1) :=
 ⟨lastCases c (fun i=>√(1-c^2)*w.1 i),by
  rw[sum_univ_castSucc];simp only [lastCases_last,lastCases_castSucc,iT,
   ←mul_sum,w.2,mul_one,sq_sqrt (dZ e)];ring⟩
lemma iq {m:ℕ} {X:Type} [ai X]
  (e:C(X,aK m)) (c:C(X,Rl)) (l:∀x,(c x)^2≤1) :
  ak (fun x=>bW (e x) (c x) (l x)) :=
 ae (an fun i=>by
  by_cases h:i=ay (m+1)
  · subst h;simpa only [bW,lastCases_last] using c.continuous
  · obtain⟨k,rfl⟩:=Fin.eq_castSucc_of_ne_last h
    have j:ak (fun x=>√(1-(c x)^2)*(e x).1 k) :=(bh (aO (c.continuous.pow 2))).mul
      ((af k).comp (aa e.continuous))
    exact j.congr fun _=>by simp only [lastCases_castSucc]) _
lemma kd {d m:ℕ} (c:1≤d) (Q:OG d m) :
 ((jr (d:=d) (m:=m) c).invFun Q).1=ez Q:=rfl
lemma eC (d m:ℕ) (Q:OG d m) :
 ((fg d m).invFun Q).1=d7 Q:=rfl
def cr {d m:ℕ} (q:bz d m) (c:Rl) (e:-1< c) (h:c^2≤1) :
  OG (d+1) (m+2) :=
 let u:=bW q.1.2 c h;have i:-1< u.1 (ay (m+1)):=by simpa[u,bW] using e
 aW ⟨(bg u)ᵀ,b6 _ ⟨_,(aX u i).1⟩⟩ (ez q.1.1)
lemma iB {d m:ℕ} (h:aJ d (m+1)) (w:aK m)
  (Y:(bd (cM h)).mulVec w.1=0) (c:Rl) (G:-1< c) (y:c^2≤1) :
  let u:=bW w c y
  let B:aQ (Fin (m+2)) (Fin (d+1)) Rl:=fun i a =>
    if j:a.1< d then
     if W:i.1< m+1 then h.1 ⟨i.1,W⟩ ⟨a.1,j⟩ else 0
    else u.1 i
  ∃Q:bE (d+1) (m+2) B,cr ⟨(cM h,w),Y⟩ c G y=cM ⟨B,Q⟩:=by
 intro u B;have hu:-1< u.1 (ay (m+1)):=(by simpa[u,bW] using G);obtain⟨hR,_,D,q⟩:=aX u hu
 have F:h.1ᵀ.mulVec w.1=0:=by
  have h1:dotProduct (h.1ᵀ.mulVec w.1) (h.1ᵀ.mulVec w.1)=0:=by
    have K:(h.1*h.1ᵀ).mulVec w.1=0:=by rwa[←dM]
    calc dotProduct (h.1ᵀ.mulVec w.1) (h.1ᵀ.mulVec w.1)
       = dotProduct w.1 (h.1.mulVec (h.1ᵀ.mulVec w.1)):=by
          simp only [dotProduct,mulVec,transpose_apply,mul_sum,sum_mul]
          trans ∑a:Fin d,∑i:Fin (m+1),∑k:Fin (m+1),h.1 i a*w.1 i*(h.1 k a*w.1 k)
          · refine au rfl fun a _=>au rfl fun i _ =>au rfl fun k _=>by ring
          · calc ∑a:Fin d,∑i:Fin (m+1),∑k:Fin (m+1),h.1 i a*w.1 i*(h.1 k a*w.1 k)
              = ∑i:Fin (m+1),∑a:Fin d,∑k:Fin (m+1),h.1 i a*w.1 i*(h.1 k a*w.1 k):=cg
             _=∑i:Fin (m+1),∑k:Fin (m+1),∑a:Fin d,w.1 i*(h.1 i a*h.1 k a*w.1 k) :=au rfl fun i _=>sum_comm.trans
                   (au rfl fun k _=>au rfl fun a _=>by ring)
             _=∑i:Fin (m+1),∑a:Fin d,∑k:Fin (m+1),w.1 i*(h.1 i a*(h.1 k a*w.1 k)) :=au rfl fun i _=>sum_comm.trans
                   (au rfl fun a _=>au rfl fun k _=>by ring)
     _=0:=by rw[cd,K,dotProduct_zero]
  funext a
  exact sq_eq_zero_iff.mp (bD
    (le_trans (single_le_sum (f:=fun k=>(h.1ᵀ.mulVec w.1) k^2) (fun k _=>aq _) (a5 a))
     (le_of_eq (by simpa[dotProduct,sq] using h1))) (aq _))
 have o:(bg u)ᵀ*bS h.1=B:=by
  ext i a;have A:((bg u)ᵀ*bS h.1) i a =((bg u)ᵀ.mulVec (fun r=>bS h.1 r a)) i:=(by simp[mul_apply,mulVec,dotProduct]);rw[A]
  by_cases j:a.1< d
  · have P:=q (fun r=>bS h.1 r a) (by simp[bS,j]) (by
     have Z:∑x:Fin (m+1),w.1 x*h.1 x ⟨a.1,j⟩=0:=by
       have:=ap F ⟨a.1,j⟩
       simpa[mulVec,dotProduct,mul_comm] using this
     change (∑x:Fin (m+2),u.1 x*bS h.1 x a)=0;rw[sum_univ_castSucc];have l:u.1 (ay (m+1))*bS h.1 (ay (m+1)) a=0:=(by simp[bS,j]);rw[l,add_zero]
     have v:∀x:Fin (m+1),u.1 x.castSucc*bS h.1 x.castSucc a =√(1-c^2)*w.1 x*h.1 x ⟨a.1,j⟩:=fun x=>by
       have O:u.1 x.castSucc=√(1-c^2)*w.1 x:=(by change (bW w c y).1 x.castSucc=_;exact lastCases_castSucc (motive:=fun _=>Rl) x);have L:bS h.1 x.castSucc a=h.1 x ⟨a.1,j⟩:=(by simp only [bS,Fin.val_castSucc,x.2,j,↓reduceDIte,Fin.eta]);rw[O,L]
     simp_rw[v]
     calc ∑x:Fin (m+1),√(1-c^2)*w.1 x*h.1 x ⟨a.1,j⟩
          = √(1-c^2)*∑x:Fin (m+1),w.1 x*h.1 x ⟨a.1,j⟩:=by rw[mul_sum];exact au rfl fun _ _=>by ring
       _=0:=by rw[Z,mul_zero])
    rw[P];simp only [bS,B,j,↓reduceDIte]
    by_cases W:i.1< m+1<;>simp[W]
  · have heq:(fun r=>bS h.1 r a)=fun r=>if r=ay (m+1) then 1 else 0:=by
     funext r;by_cases S:r=ay (m+1)
     · subst S;simp[bS,j]
     · have H:r.1< m+1:=a4 (Nat.lt_succ_iff.mp r.2) (fun e=>S (bm e));simp[bS,j,H,S]
    rw[heq,D];simp[B,j]
 have Q:bE (d+1) (m+2) B:=(by rw[←o];exact eh ⟨(bg u)ᵀ,b6 _ ⟨_,hR⟩⟩ ⟨_,gz h⟩);refine⟨Q,?_⟩;dsimp [cr];rw[hO,cO];exact ah (am plucker o)
lemma cj {d m:ℕ} (q:bz d m) (c:Rl) (j:-1< c) (l:c^2≤1) :
  al (cr q c j l)=c^2:=by
 rcases q with⟨⟨P,w⟩,u⟩
 obtain⟨i,e,h⟩:=P.2;have o:P=cM ⟨i,e⟩:=ah h.symm;subst o;obtain⟨_,heq⟩:=iB ⟨i,e⟩ w u c j l;rw[heq,cY,sum_univ_castSucc];simp[Fin.is_lt,bW]
lemma j3 {d m:ℕ} (q:bz d m) :
  cr q 1 (by norm_num) (by norm_num)=ez q.1.1:=by
 dsimp [cr]
 have e:bW q.1.2 1 (by norm_num) =
   ⟨fun i=>if i=ay (m+1) then 1 else 0,by simp⟩:=by
  apply ah;funext i;refine lastCases (by simp[bW]) (fun _=>by simp[bW,castSucc_ne_last]) i
 have c:(⟨(bg (bW q.1.2 1 (by norm_num)))ᵀ,b6 _ ⟨_,(aX _ (by simp[bW])).1⟩⟩ :
   aJ (m+2) (m+2))=⟨1,by simp[bE]⟩:=by
  apply ah;dsimp;rw[e,fm,transpose_one]
 rw[c,dP]
lemma kF {d m:ℕ} (hd:1≤d)
  (P:OG (d+1) (m+2)) (h1:al P<1) (l:0< al P)
  (w:aK m) (q:OG d (m+1))
  (hq:q=fD (d:=d) (m:=m+1) hd ⟨P,l⟩)
  (hu:fQ P=bW w (√(al P))
    (by rw[sq_sqrt (aT l)];exact aT h1)) :
  (bd q).mulVec w.1=0:=by
 obtain⟨hR,Z,_,_⟩:=aX (fQ P) (by linarith[(cp P l).2.2.1])
 have A:ez q=aW ⟨bg (fQ P),hR⟩ P:=by
  obtain⟨Q,hQ,F⟩:=ga hd _ (cp P l).2.2.2
  have:q=Q:=by rw[hq];exact ah (funext fun j=>(fp hd _ j).trans (ap hQ j).symm)
  rw[this,F]
 set c:=√(al P);set s:=√(1-al P);have W:c^2=al P:=sq_sqrt (aT l);have S:s^2=1-al P:=sq_sqrt (by linarith);have o:0< s:=bo (by linarith);let e:Fin (m+2)->Rl:=fun i=>if i=ay (m+1) then 1 else 0;let n:Fin (m+2)->Rl:=e-c•(fQ P).1
 have L:(bd P).mulVec n=0:=by
  obtain⟨_,a0⟩:=gT P;have G:(bd P).mulVec e=fun i=>bd P i (ay (m+1)):=by funext i;simp[mulVec,dotProduct,e]
  have O:(bd P).mulVec (fQ P).1=(fQ P).1:=by
    funext i;change (∑j,bd P i j*(fQ P).1 j)=(fQ P).1 i;have heq':(∑j,bd P i j*(fQ P).1 j)=(∑j,bd P i j*bd P j (ay (m+1)))/√(al P):=(by rw[sum_div];exact au rfl fun j _=>by rw[(cp P l).1 j,mul_div_assoc]);rw[heq',(cp P l).1 i];exact am (·/_) (ap (ap a0 i) (ay (m+1)))
  rw[Matrix.mulVec_sub,mulVec_smul,G,O];funext i;simp[(cp P l).1 i,c,f3 _ (bG (bo l))]
 have av:(bg (fQ P)).mulVec n =lastCases 0 (fun k=>-(s*w.1 k)):=by
  dsimp only [n];rw[Matrix.mulVec_sub,mulVec_smul,Z];funext i;refine lastCases ?_ (fun k=>?_) i
  · simp[mulVec,dotProduct,bg,e,(cp P l).2.1,c]
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,castSucc_ne_last,↓reduceIte,mul_zero,sub_zero,lastCases_castSucc,mulVec,dotProduct,bg,mul_ite,mul_one,Finset.sum_ite_eq',a5,(cp P l).2.1];rw[hu];dsimp only [bW];rw[lastCases_castSucc];have H:√(1-c^2)=s:=(by rw[W,←S,sqrt_sq (aT o)]);rw[H];ring
 have D:(bd (ez q)).mulVec (lastCases 0 (fun k=>-(s*w.1 k)))=0:=(by rw[A,eS,←av,←cd,←cd];rw[cd n,hR,Matrix.one_mulVec,L,Matrix.mulVec_zero]);obtain⟨h,v,u⟩:=q.2;have B:q=cM ⟨h,v⟩:=ah u.symm;rw[B,hO,dM] at D;rw[B,dM];funext k;have hk:=ap D k.castSucc
 have y:((bS h*(bS h)ᵀ).mulVec
    (lastCases 0 (fun j=>-(s*w.1 j)))) k.castSucc =
    -s*((h*hᵀ).mulVec w.1 k):=by
  change (∑r:Fin (m+2),(∑b:Fin (d+1),bS h k.castSucc b*bS h r b) *lastCases 0 (fun j=>-(s*w.1 j)) r) =-s*∑i:Fin (m+1),(∑a:Fin d,h k a*h i a)*w.1 i;rw[sum_univ_castSucc,lastCases_last,mul_zero,add_zero,mul_sum];refine au rfl fun i _=>?_;rw[lastCases_castSucc,sum_univ_castSucc];have Y:bS h k.castSucc (ay d)*bS h i.castSucc (ay d)=0:=(by simp only [bS,Fin.val_castSucc,Fin.val_last,lt_self_iff_false,k.2,↓reduceDIte,zero_mul]);rw[Y,add_zero]
  have K:∀a:Fin d,bS h k.castSucc a.castSucc*bS h i.castSucc a.castSucc =h k a*h i a:=fun a=>by
    simp only [bS,Fin.val_castSucc,k.2,i.2,a.2,↓reduceDIte,Fin.eta]
  simp_rw[K];ring
 rw[y] at hk;exact(mul_eq_zero.mp hk).resolve_left (by linarith)
lemma jj {d n:ℕ} (u v:aK n) (e:-1< u.1 (ay n))
  (h:-1< v.1 (ay n)) (c:u=v) (Q:OG d (n+1)) :
  aW ⟨bg u,(aX u e).1⟩
   (aW ⟨(bg v)ᵀ,b6 _ ⟨_,(aX v h).1⟩⟩ Q)=Q:=by
 cases c;exact iP ⟨bg u,(aX u e).1⟩ Q
lemma i7 {d n:ℕ} (u v:aK n) (e:-1< u.1 (ay n))
  (h:-1< v.1 (ay n)) (c:u=v) (Q:OG d (n+1)) :
  aW ⟨(bg u)ᵀ,b6 _ ⟨_,(aX u e).1⟩⟩
   (aW ⟨bg v,(aX v h).1⟩ Q)=Q:=by
 cases c;exact fV ⟨bg u,(aX u e).1⟩ Q
lemma jt {d m:ℕ} (o:1≤d)
  (P:{P:OG (d+1) (m+1) // 0< al P})
  (Q:OG d m)
  (h:aW ⟨bg (fQ P.1),(aX (fQ P.1) (by linarith[(cp P.1 P.2).2.2.1])).1⟩ P.1=ez Q) :
  fD o P=Q:=by
 have c:0< al (ez Q):=(by rw[eJ];norm_num);have e:al (ez Q)=1:=eJ Q
 have q:fQ (ez Q)=⟨fun i=>if i=ay m then 1 else 0,by simp⟩:=by
  apply ah;funext i;refine lastCases (by rw[(cp _ c).2.1,e,sqrt_one];simp) (fun k=>?_) i;have v:=en (ez Q);rw[sum_univ_castSucc,e] at v
  have w:bd (ez Q) k.castSucc (ay m)=0 :=sq_eq_zero_iff.mp (bD ((single_le_sum (f:=fun l:Fin m =>bd (ez Q) l.castSucc (ay m)^2) (fun _ _=>aq _)
    (a5 k)).trans (by have y:bd (ez Q) (ay m) (ay m)=1:=e;rw[y] at v;linarith)) (aq _))
  rw[(cp _ c).1 k.castSucc,w,zero_div];simp[castSucc_ne_last]
 have heq:fD o P=fD o ⟨ez Q,c⟩:=ah (funext fun j=>by
  rw[fp o P j,fp o ⟨ez Q,c⟩ j,h]
  have u:(⟨bg (fQ (ez Q)),(aX _ (by linarith[(cp _ c).2.2.1])).1⟩:aJ _ _) =
    ⟨1,by simp[bE]⟩:=ah (by dsimp only;rw[q,fm])
  rw[u,dP])
 exact heq.trans (jW o Q c)
lemma j4 {d m:ℕ} (hd:1≤d) (q:bz d m) :
  let l:Rl:=√(1/2);have c:0< l:=bo (by norm_num);have j:l^2=1/2:=sq_sqrt (by norm_num);let P:OG (d+1) (m+2) :=cr q l (by linarith) (by linarith);have a0:0< al P:=by rw[cj,j];norm_num
  fD (d:=d) (m:=m+1) hd ⟨P,a0⟩=q.1.1 ∧
  (∀k:Fin (m+1),bd P k.castSucc (ay (m+1)) /(√(al P)*√(1-al P))=q.1.2.1 k):=by
 intro l c j;let S := {P:OG (d+1) (m+2) // al P<1∧0< al P};let Z:=fD (d:=d) (m:=m+1) hd
 let G (q':bz d m):S :=
  ⟨cr q' l (by linarith) (by linarith),
   by rw[cj,j];norm_num,
   by rw[cj,j];norm_num⟩
 let av (P:S):OG d (m+1):=Z ⟨P.1,P.2.2⟩;let K (P:S):Fin (m+1)->Rl:=fun k =>bd P.1 k.castSucc (ay (m+1)) /(√(al P.1)*√(1-al P.1));rcases q with⟨⟨A,w⟩,Q⟩
 obtain⟨h,e,y⟩:=A.2;have Y:A=cM ⟨h,e⟩:=ah y.symm;subst Y;let P:S:=G ⟨(cM ⟨h,e⟩,w),Q⟩;have H:al P.1=l^2:=cj ⟨(cM ⟨h,e⟩,w),Q⟩ l (by linarith) (by linarith);have o:√(al P.1)=l:=(by rw[H,sqrt_sq (aT c)]);have F:√(1-l^2)=l:=(by rw[j,show(1:Rl)-1/2=l^2 by rw[j];norm_num,sqrt_sq c.le]);have u:√(1-al P.1)=l:=(by rw[H,F]);obtain⟨_,W⟩:=iB ⟨h,e⟩ w Q l (by linarith) (by linarith)
 have v:K P=w.1:=by
  funext k;change bd P.1 k.castSucc (ay (m+1)) /(√(al P.1)*√(1-al P.1))=w.1 k;rw[o,u]
  have hp:bd P.1 k.castSucc (ay (m+1))=l*l*w.1 k:=by
   change bd (cr ⟨(cM ⟨h,e⟩,w),Q⟩ l (by linarith) (by linarith)) k.castSucc (ay (m+1))=_;rw[W,dM,mul_apply,sum_univ_castSucc];dsimp only [transpose_apply]
   rw[cA (fun x _=>by
    have hx:(x.castSucc:Fin (d+1)).1< d:=x.2;have hn:¬(ay (m+1)).1< m+1:=Nat.lt_irrefl _;exact mul_eq_zero_of_right _ (by change (if O:(x.castSucc:Fin (d+1)).1< d then if hi:(ay (m+1)).1< m+1 then h ⟨_,hi⟩ ⟨_,O⟩ else 0 else _)=0;rw[bC hx,bM hn])),zero_add]
   have L:¬(ay d).1< d:=Nat.lt_irrefl d
   have hL:(if O:(ay d).1< d then
     if hi:(k.castSucc:Fin (m+2)).1< m+1 then h ⟨k.1,hi⟩ ⟨(ay d).1,O⟩ else 0
     else (bW w l (by linarith)).1 k.castSucc)=(bW w l (by linarith)).1 k.castSucc:=bM L
   have hR:(if O:(ay d).1< d then
     if hi:(ay (m+1)).1< m+1 then h ⟨(ay (m+1)).1,hi⟩ ⟨(ay d).1,O⟩ else 0
     else (bW w l (by linarith)).1 (ay (m+1)))=(bW w l (by linarith)).1 (ay (m+1)):=bM L
   exact(congrArg₂ (·*·) hL hR).trans (by simp only [bW,lastCases_castSucc,lastCases_last,F];ring)
  rw[hp,mul_div_cancel_left₀ _ (fx (bG c) (bG c))]
 have B:fQ P.1=bW w l (by linarith):=by
  have h2:0< al P.1:=P.2.2;apply ah;funext i;refine lastCases (by simp[(cp P.1 h2).2.1,bW,o]) (fun k=>?_) i
  rw[(cp P.1 h2).1 k.castSucc,show(bW w l (by linarith)).1 k.castSucc =√(1-l^2)*w.1 k from lastCases_castSucc (motive:=fun _=>Rl) k,
   F,←ap v k];dsimp only [K]
  rw[o,u];field_simp[c.ne']
 have D:av P=cM ⟨h,e⟩ :=jt hd ⟨P.1,P.2.2⟩ (cM ⟨h,e⟩)
   (jj (fQ P.1) (bW w l (by linarith)) (by linarith[(cp P.1 P.2.2).2.2.1]) (by simp only [bW,lastCases_last];linarith) B (ez (cM ⟨h,e⟩)))
 exact⟨D,ap v⟩
lemma iy {d m:ℕ} {X:Type} [ai X]
  (e:C(X,bz d m)) (c:C(X,Rl))
  (h:∀x,-1< c x) (i:∀x,(c x)^2≤1) :
  ak (fun x=>cr (e x) (c x) (h x) (i x)):=by
 let j:C(X,aK m):=⟨fun x=>(e x).1.2,ia (aa e.continuous)⟩
 have l:ak (fun x:X =>
   (⟨bW (e x).1.2 (c x) (i x),by simp[bW];exact h x⟩ :
    {v:aK (m+1) // -1< v.1 (ay (m+1))})) :=
  ae (iq j c i) _
 exact e4.continuous.comp
  ((ae
    ((aa ((ec (m+1)).comp l)).matrix_transpose)
    (fun x=>b6 _ ⟨_,(aX _ (by simp only [bW,lastCases_last];exact h x)).1⟩)).prodMk
   (ez.continuous.comp (cJ (aa e.continuous))))
lemma ka {d m:ℕ} (v:1≤d)
  (P:OG (d+1) (m+2)) (h:0< al P)
  (q:bz d m) (c:Rl) (u:-1< c) (e:c^2≤1)
  (i:q.1.1=fD (d:=d) (m:=m+1) v ⟨P,h⟩)
  (w:bW q.1.2 c e=fQ P) :
  cr q c u e=P:=by
 obtain⟨Q,y,l⟩:=ga v _ (cp P h).2.2.2;have o:q.1.1=Q:=i.trans (ah (funext fun j =>(fp v ⟨P,h⟩ j).trans (ap y j).symm));change aW _ (ez q.1.1)=P;rw[o,l];exact i7 (bW q.1.2 c e) (fQ P) (by simp only [bW,lastCases_last];linarith) (by linarith[(cp P h).2.2.1]) w P
lemma ks {d m:ℕ} (P:OG (d+1) (m+2))
  (l:al P<1) (j:0< al P) :
  ∑i:Fin (m+1),(bd P i.castSucc (ay (m+1)) /(√(al P)*√(1-al P)))^2=1:=by
 have c:=en P;rw[sum_univ_castSucc] at c
 have e:∑i:Fin (m+1),bd P i.castSucc (ay (m+1))^2 =
   al P*(1-al P):=by change _+al P^2=_ at c;linarith
 have h:(√(al P)*√(1-al P))^2 =al P*(1-al P):=(by rw[iT,sq_sqrt (aT j),sq_sqrt (by linarith)]);simp_rw[fG,←sum_div,e,h];exact dl (by nlinarith)
def kr {d m:ℕ} :
  C({P:OG (d+1) (m+2) // al P<1∧0< al P},aK m):=by
 have h:ak (fun P:{P:OG (d+1) (m+2) // al P<1∧0< al P} =>
   al P.1):=(cX (d+1) (m+1)).comp ac
 have e:ak (fun P:{P:OG (d+1) (m+2) // al P<1∧0< al P} =>
   √(al P.1)*√(1-al P.1)) :=
  (bh h).mul (bh (aO h))
 have c:∀i:Fin (m+1),ak (fun P:{P:OG (d+1) (m+2) // al P<1∧0< al P} =>
   bd P.1 i.castSucc (ay (m+1))):=fun i =>
  (af (ay (m+1))).comp ((af i.castSucc).comp
   (bd.continuous.comp ac))
 exact⟨fun P=>⟨fun i=>bd P.1 i.castSucc (ay (m+1)) /(√(al P.1)*√(1-al P.1)),ks P.1 P.2.1 P.2.2⟩,ae (an fun i=>(c i).div e fun P =>fx (bG (bo P.2.2))
    (bG (bo (sub_pos.mpr P.2.1)))) _⟩
lemma jK {d m:ℕ}
  (P:{P:OG (d+1) (m+2) // al P<1∧0< al P}) :
  fQ P.1=bW (kr P) (√(al P.1))
   (by rw[sq_sqrt (aT P.2.2)];exact aT P.2.1):=by
 have h:√(1-√(al P.1)^2)=√(1-al P.1):=(by rw[sq_sqrt (aT P.2.2)]);have j:√(1-al P.1)≠0:=bG (bo (sub_pos.mpr P.2.1));apply ah;funext i;refine lastCases (by simp[(cp P.1 P.2.2).2.1,bW]) (fun k=>?_) i;rw[(cp P.1 P.2.2).1 k.castSucc];simp only [bW,lastCases_castSucc];change _=√(1-√(al P.1)^2) *(bd P.1 k.castSucc (ay (m+1)) /(√(al P.1)*√(1-al P.1)));have e:∀a b c:Rl,c≠0->a/b=c*(a/(b*c)):=fun a b c l=>(by field_simp);rw[h];exact e _ _ _ j
def kO {d m:ℕ} (c:1≤d) :
   C({P:OG (d+1) (m+2) // al P<1∧0< al P},
     bz d m) :=
 ⟨fun P=>⟨(fD c ⟨P.1,P.2.2⟩,kr P),kF c P.1 P.2.1 P.2.2 (kr P) (fD c ⟨P.1,P.2.2⟩) rfl (jK P)⟩,ae (((fD c).continuous.comp
    (ae ac fun P=>P.2.2)).prodMk kr.continuous) _⟩
def j8 {d m:ℕ} (Z:1≤d) :
    iZ {P:OG (d+1) (m+2) // al P<1∧0< al P}
        (bz d m):=by
  let K := {P:OG (d+1) (m+2) // al P<1∧0< al P};let l:C(K,bz d m):=kO Z
  have w:∀P:K,fQ P.1=bW (l P).1.2 (√(al P.1))
      (by rw[sq_sqrt (aT P.2.2)];exact aT P.2.1):=jK
  let u:Rl:=√(1/2);have B:0< u:=bo (by norm_num);have o:u^2=1/2:=sq_sqrt (by norm_num)
  let y:C(bz d m,K) :=
    ⟨fun q=>⟨cr q u (by linarith) (by linarith),
        by rw[cj,o];constructor<;>norm_num⟩,
     ae (iy (bt _) (a8 _ u) (fun _=>by change -1< u;linarith) (fun _=>by change u^2≤1;linarith)) (fun q=>by have h:=(cj q u (by linarith) (by linarith)).trans o;exact⟨by change al (cr q u _ _)<1;rw[h];norm_num,by change 0< al (cr q u _ _);rw[h];norm_num⟩)⟩
  let v:C(K×UI,Rl) :=
    ⟨fun p=>(1-(p.2:Rl))*√(al p.1.1)+(p.2:Rl)*u,((aO (aa aH)).mul
       (bh ((cX (d+1) (m+1)).comp
         (aa az)))).add
     ((aa aH).mul ag)⟩
  have c:∀p:K×UI,0< v p∧v p<1:=fun p=>by
    have av:0<√(al p.1.1):=bo p.1.2.2;have Q:√(al p.1.1)<1:=(Real.sqrt_lt_sqrt (aT p.1.2.2) p.1.2.1).trans_eq sqrt_one;have H:u<1:=(by nlinarith);have L:=p.2.2.1;have S:0≤1-(p.2:Rl):=dZ p.2.2.2;dsimp [v]
    by_cases h0:(p.2:Rl)=0
    · rw[h0];exact⟨by linarith,by linarith⟩
    · by_cases A:(p.2:Rl)=1
      · rw[A];exact⟨by linarith,by linarith⟩
      · have D:0<(p.2:Rl):=a4 L (Ne.symm h0);have F:0<1-(p.2:Rl):=a4 S (fun e=>A (by linarith));exact ⟨by nlinarith, by linarith [d9 Q F,d9 H D]⟩
  have j:∀p,(v p)^2<1:=fun p=>by have:=c p;nlinarith
  exact
    { toFun := l
      invFun:=y
      aU:=⟨fun p=>⟨cr (l p.1) (v p) (by linarith[(c p).1])
          (aT (j p)),
          by rw[cj];exact⟨j p,cS (c p).1⟩⟩,
        ae (iy (l.comp ⟨Prod.fst,az⟩) v (fun p=>by linarith[(c p).1]) (fun p=>aT (j p)))
          (fun p=>by change al (cr (l p.1) (v p) _ _)<1∧0< al (cr (l p.1) (v p) _ _);rw[cj];exact⟨j p,cS (c p).1⟩)⟩
      cC:=fun P=>ah (ka Z P.1 P.2.2 (l P) (v (P,0))
        (by linarith[(c (P,0)).1]) (aT (j (P,0))) rfl
        (by rw[w P];apply ah;funext i
            have O:v (P,0)=√(al P.1):=(by change (1-(0:Rl))*_+0*_=_;ring);simp[bW,O]))
      c4:=fun P=>by
        apply ah;have W:v (P,1)=u:=by change (1-(1:Rl))*_+1*_=_;ring
        have G:∀ (t:Rl) (A:-1< t) (Y:t^2≤1),t=u ->
            cr (l P) t A Y=(y (l P)).1:=by rintro _ _ _ rfl;rfl
        exact G (v (P,1)) (by linarith[(c (P,1)).1]) (aT (j (P,1))) W
      e5:=⟨fun p=>p.1,az⟩
      gB:=fun _=>rfl
      gh:=fun q=>by
        obtain⟨A,Y⟩:=j4 Z q;exact ah (b4 A.symm (ah (funext fun k=>(Y k).symm)))}
lemma eL {d n:ℕ} (Q:OG d n) :
  (bd (d7 Q)).mulVec (fun i:Fin (n+1)=>if i=ay n then (1:Rl) else 0)=0:=by
 obtain⟨A,o,c⟩:=Q.2;rw[show Q=cM ⟨A,o⟩ from ah c.symm,g6,dM]
 funext i;rw[mulVec,dotProduct,Finset.sum_eq_single (ay n)
  (fun r _ j=>by rw[aR j,mul_zero]) (fun h=>absurd (a5 _) h)]
 rw[bn rfl,mul_one,mul_apply]
 exact cA fun a _=>by
  change _*(if l:(ay n).1< n then A ⟨(ay n).1,l⟩ a else 0)=0;have e:¬(ay n).1< n:=Nat.lt_irrefl n;rw[bM e,mul_zero]
def fR (d m:ℕ) :
  {q:bz d m // -1< q.1.2.1 (ay m)} ≃ₜ
   OG d m×{v:aK m // -1< v.1 (ay m)}:=by
 let y:=fg d m
 let c (v:{v:aK m // -1< v.1 (ay m)}):aJ (m+1) (m+1) :=
  ⟨bg v.1,(aX v.1 v.2).1⟩
 let l (v:{v:aK m // -1< v.1 (ay m)}):aJ (m+1) (m+1) :=
  ⟨(bg v.1)ᵀ,b6 _ (c v)⟩
 have w:∀q:{q:bz d m // -1< q.1.2.1 (ay m)},
   al (aW (c ⟨q.1.1.2,q.2⟩) q.1.1.1)=0:=fun q=>by
  change bd (aW _ q.1.1.1) (ay m) (ay m)=0;rw[eS];let e:Fin (m+1)->Rl:=fun i=>if i=ay m then 1 else 0
  have W:∀M:aQ (Fin (m+1)) (Fin (m+1)) Rl,M (ay m) (ay m)=(M.mulVec e) (ay m):=fun M=>by
   simp[mulVec,dotProduct,e]
  rw[W (_*_*_),←cd,←cd,(aX q.1.1.2 q.2).2.2.1,q.1.2,Matrix.mulVec_zero,Pi.zero_apply]
 have o:∀p:OG d m×{v:aK m // -1< v.1 (ay m)},
   (bd (aW (l p.2) (d7 p.1))).mulVec p.2.1.1=0:=fun p=>by
  rw[eS,←cd,←cd,Matrix.transpose_transpose,(aX p.2.1 p.2.2).2.1];have F:=eL p.1;rw[F,Matrix.mulVec_zero]
 exact
  { toFun := fun q => (y.toFun ⟨aW (c ⟨q.1.1.2, q.2⟩) q.1.1.1, by rw [w q]; norm_num⟩,
      ⟨q.1.1.2,q.2⟩)
    invFun:=fun p=>⟨⟨(aW (l p.2) (d7 p.1),p.2.1),o p⟩,p.2.2⟩
    left_inv:=fun q=>by
      apply ah;apply ah;refine b4 ?_ rfl;dsimp only
      have B:d7 (y.toFun ⟨aW (c ⟨q.1.1.2,q.2⟩) q.1.1.1,
          by rw[w q];norm_num⟩)=aW (c ⟨q.1.1.2,q.2⟩) q.1.1.1:=by
        set Q:=aW (c ⟨q.1.1.2,q.2⟩) q.1.1.1;have F:al Q=0:=w q;apply ah;funext j
        by_cases h:∀a:Fin d,(j a).1< m
        · dsimp only [d7,coe_mk];rw[bC h];let j':Fin d↪Fin m:=⟨fun a=>⟨(j a).1,h a⟩,fun a b e=>j.injective (bm (am (fun x:Fin m=>x.1) e))⟩;change (√(1-al Q))⁻¹*Q.1 (ei j')=Q.1 j;rw[F,sub_zero,sqrt_one,inv_one,one_mul];exact am Q.1 (Function.Embedding.ext fun a=>bm rfl)
        · change (d7 _).1 j=Q.1 j;dsimp only [d7,coe_mk];rw[bM h];push Not at h;rcases h with⟨u,G⟩
          have K:j u=ay m:=bm (by have:=(j u).2;change (j u).1=m;omega);obtain⟨A,P,D⟩:=Q.2;have H:∑a:Fin d,A (ay m) a^2=0:=(by rw[←cY ⟨A,P⟩,show cM ⟨A,P⟩=Q from ah D];exact F);rw[←D];symm;refine Matrix.det_eq_zero_of_row_eq_zero u fun b=>?_
          have Y:=sq_eq_zero_iff.mp (bD
            (le_trans (single_le_sum (f:=fun k=>A (ay m) k^2) (fun k _=>aq _) (a5 b))
              (le_of_eq H)) (aq _))
          simpa[K] using Y
      rw[B,gH];have L:(⟨(l ⟨q.1.1.2,q.2⟩).1*(c ⟨q.1.1.2,q.2⟩).1,eh _ _⟩:aJ _ _)=⟨1,by simp[bE]⟩ :=ah (aX q.1.1.2 q.2).1;rw[L,dP]
    right_inv:=fun p=>by
      refine b4 ?_ rfl;dsimp only;have L:aW (c p.2) (aW (l p.2) (d7 p.1))=d7 p.1:=by rw[gH];have O:(⟨(c p.2).1*(l p.2).1,eh _ _⟩:aJ _ _)=⟨1,by simp[bE]⟩ :=ah (mul_eq_one_comm.mpr (aX p.2.1 p.2.2).1);rw[O,dP]
      have O:y.toFun ⟨aW (c p.2) (aW (l p.2) (d7 p.1)),
          by rw[w ⟨⟨(aW (l p.2) (d7 p.1),p.2.1),o p⟩,p.2.2⟩];norm_num⟩ =
          y.toFun (y.invFun p.1):=am y.toFun (ah (L.trans (eC d m p.1).symm))
      exact O.trans (show y.toFun (y.invFun p.1)=p.1 from(y.gh p.1).symm)
    continuous_toFun:=by
      have S:ak (fun q:{q:bz d m // -1< q.1.2.1 (ay m)} =>
          (⟨q.1.1.2,q.2⟩:{v:aK m // -1< v.1 (ay m)})) :=
        ae (ia
          (aa ac)) _
      exact(y.toFun.continuous.comp (ae (e4.continuous.comp
        (((ec m).comp S).prodMk
          (cJ (aa ac)))) _)).prodMk S
    continuous_invFun:=ae (ae
      ((e4.continuous.comp
        ((ae
            ((aa ((ec m).comp aH)).matrix_transpose) _).prodMk
          (d7.continuous.comp az))).prodMk
        (aa aH)) _) _}
def gN (d m:ℕ) :
  iZ {q:bz d m // -1< q.1.2.1 (ay m)} (OG d m):=by
 let h:=fR d m;let e:aK m:=⟨fun i=>if i=ay m then 1 else 0,by simp⟩;have o:-1< e.1 (ay m):=by simp[e]
 have c:ak (fun p:(OG d m×{v:aK m // -1< v.1 (ay m)})×UI =>
   em p.1.2.1 p.1.2.2 p.2):=by
  let w (p:(OG d m×{v:aK m // -1< v.1 (ay m)})×UI) (i:Fin (m+1)) :=
   (1-(p.2:Rl))*p.1.2.1.1 i+(p.2:Rl)*(if i=ay m then 1 else 0)
  have u:∀i,ak (fun p=>w p i):=fun i =>((aO (aa aH)).mul
    ((af i).comp (aa
     (aa (ia az))))).add
   ((aa aH).mul ag)
  exact ae (ae (an fun i =>(u i).div (bh (continuous_finsetSum _ fun j _=>(u j).pow 2))
    (fun p=>bG (bo (fr p.1.2.1 p.1.2.2 p.2).1))) _) _
 exact
  { toFun := ⟨fun q => (h q).1, cJ h.continuous⟩
    invFun:=⟨fun Q=>h.symm (Q,⟨e,o⟩),h.continuous_symm.comp (aG ag)⟩
    aU:=⟨fun p=>h.symm ((h p.1).1,em (h p.1).2.1 (h p.1).2.2 p.2),h.continuous_symm.comp ((cJ (h.continuous.comp az)).prodMk
        (c.comp ((h.continuous.comp (az:ak (Prod.fst:{q:bz d m // -1< q.1.2.1 (ay m)}×UI->_))).prodMk aH)))⟩
    cC:=fun q=>by
      have l:em (h q).2.1 (h q).2.2 0=(h q).2:=(by apply ah;apply ah;funext i;simp[em,(h q).2.1.2]);change h.symm ((h q).1,em (h q).2.1 (h q).2.2 0)=q;rw[l,Prod.mk.eta,h.symm_apply_apply]
    c4:=fun q=>by
      have l:em (h q).2.1 (h q).2.2 1=⟨e,o⟩:=(by apply ah;apply ah;funext i;simp[em,e]);change h.symm ((h q).1,em (h q).2.1 (h q).2.2 1)=h.symm ((h q).1,⟨e,o⟩);rw[l]
    e5:=⟨fun p=>p.1,az⟩
    gB:=fun _=>rfl
    gh:=fun Q=>by simp}
def kA (d m:ℕ):bz d m≃ₜbz d m where
  toFun q:=⟨(q.1.1,⟨-q.1.2.1,by simpa using q.1.2.2⟩),by change (bd q.1.1).mulVec (-q.1.2.1)=0;rw[Matrix.mulVec_neg,q.2,neg_zero]⟩
  invFun q:=⟨(q.1.1,⟨-q.1.2.1,by simpa using q.1.2.2⟩),by change (bd q.1.1).mulVec (-q.1.2.1)=0;rw[Matrix.mulVec_neg,q.2,neg_zero]⟩
  left_inv q:=by apply ah;exact b4 rfl (ah (by simp))
  right_inv q:=by apply ah;exact b4 rfl (ah (by simp))
  continuous_toFun:=ae
    ((cJ ac).prodMk
      (ae (aa
        (ia ac)).neg _)) _
  continuous_invFun:=ae
    ((cJ ac).prodMk
      (ae (aa
        (ia ac)).neg _)) _
lemma i5 (O:dr) {d m:ℕ} (hm:2≤m)
  (K:a9 (OG d m)) :
  a9 {q:bz d m //
   -1< q.1.2.1 (ay m)∧q.1.2.1 (ay m)<1}:=by
 obtain⟨n,rfl⟩:∃n:ℕ,m=n+1:=⟨m-1,by omega⟩;have Y:1≤n:=(by omega);let h:=fR d (n+1);let B := {v:aK (n+1) // -1< v.1 (ay (n+1))∧v.1 (ay (n+1))<1};have _:a9 (aK n):=O.kf Y
 have S:a9 B:=by
  let o:C(aK n×{c:Rl // -1< c∧c<1},B) :=
   ⟨fun p=>⟨bW p.1 p.2.1 (by nlinarith[p.2.2.1,p.2.2.2]),
       by simp only [bW,lastCases_last];exact p.2.2⟩,
    ae (iq
      (⟨Prod.fst,az⟩:C(aK n×{c:Rl // -1< c∧c<1},aK n))
      (⟨fun p=>p.2.1,aa aH⟩:C(aK n×{c:Rl // -1< c∧c<1},Rl))
      (fun p=>by have u:-1<(p.2:Rl):=p.2.2.1;have L:(p.2:Rl)<1:=p.2.2.2;show(p.2:Rl)^2≤1;nlinarith)) (fun p=>by simp only [bW,lastCases_last];exact p.2.2)⟩
  have l:gj o:=fun⟨v,hv1,hv2⟩=>by
   set c:=v.1 (ay (n+1));have u:0<1-c^2:=(by have:-1< c:=hv1;have:c<1:=hv2;nlinarith);have Z:0<√(1-c^2):=bo u;have P:∑k:Fin (n+1),(v.1 k.castSucc/√(1-c^2))^2=1:=by have hv:=v.2;rw[sum_univ_castSucc] at hv;simp_rw[fG,←sum_div,sq_sqrt (aT u)];rw[show ∑k:Fin (n+1),v.1 k.castSucc^2=1-c^2 by linarith];exact dl (bG u)
   refine⟨(⟨fun k=>v.1 k.castSucc/√(1-c^2),P⟩,⟨c,hv1,hv2⟩),?_⟩;apply ah;apply ah;funext i
   refine lastCases (by simp[o,bW,c])
     (fun _=>by simp[o,bW,f3 _ (bG Z)]) i
  have Q:a9 {c:Rl // -1< c∧c<1} :=
   isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioo (-1:Rl) 1).isPathConnected ⟨0,by norm_num⟩)
  have _:=Q;obtain⟨D⟩:=(inferInstance:Nonempty (aK n));refine PathConnectedSpace.mk ⟨⟨bW D 0 (by norm_num),by simp[bW]⟩⟩ fun A F=>?_;obtain⟨G,rfl⟩:=l A;obtain⟨w,rfl⟩:=l F;exact(PathConnectedSpace.joined G w).map o.continuous
 let f:OG d (n+1)×B ->
   {q:bz d (n+1) // -1< q.1.2.1 (ay (n+1))∧q.1.2.1 (ay (n+1))<1} :=
  fun p=>⟨(h.symm (p.1,⟨p.2.1,p.2.2.1⟩)).1,p.2.2.1,p.2.2.2⟩
 have j:ak f:=ae
  (aa (h.continuous_symm.comp
   (continuous_fst.prodMk (ae
     (aa aH) _)))) _
 have e:gj f:=fun⟨q,u,L⟩ =>
  ⟨((h ⟨q,u⟩).1,⟨q.1.2,u,L⟩),ah (am (fun z:{q:bz d (n+1) // -1< q.1.2.1 (ay (n+1))}=>z.1) (h.symm_apply_apply ⟨q,u⟩))⟩
 have _:=K;have _:=S;obtain⟨H⟩:=(inferInstance:Nonempty (OG d (n+1)×B));refine PathConnectedSpace.mk ⟨f H⟩ fun x y=>?_;obtain⟨W,rfl⟩:=e x;obtain⟨py,rfl⟩:=e y;exact(PathConnectedSpace.joined W py).map j
lemma dF (O:dr) :
  ∀ (k d:ℕ),1≤d->d< k->a9 (OG d k)
 | 0,_,_,h=>absurd h (by omega)
 | 1,_,w,h2=>absurd w (by omega)
 | m+2,d,hd1,hdk=>by
  by_cases w:d=1
  · subst w;exact(iZ.ofHomeo (fE (m+1))).pathConn (O.kf (by omega))
  · by_cases D:d=m+1
    · subst D;have u:m+2-(m+1)=1:=(by omega);have A:=fd (show 1≤m+1 by omega) (show m+1< m+2 by omega);have o:a9 (OG (m+2-(m+1)) (m+2)):=(by rw[u];exact(iZ.ofHomeo (fE (m+1))).pathConn (O.kf (by omega)));exact(iZ.ofHomeo A).pathConn o
    · obtain⟨c,rfl⟩:∃c,d=c+1:=⟨d-1,by omega⟩;have e:1≤c:=by omega
      have B:=(fg (c+1) (m+1)).pathConn
       (dF O (m+1) (c+1) hd1 (by omega))
      have y:=(jr (m:=m+1) e).pathConn
       (dF O (m+1) c e (by omega))
      obtain⟨l⟩:=(dF O m c e (by omega)).nonempty;let q:bz c m:=⟨(d7 l,⟨fun i=>if i=ay m then 1 else 0,by simp⟩),eL l⟩;let j:=cr q (1/2) (by norm_num) (by norm_num);have v:al j=1/4:=by rw[cj];norm_num
      exact iF (U := {P|al P<1}) (V := {P|0< al P})
       (fun P=>by by_cases h:0< al P;exact cy h;exact ce (show al P<1 by linarith))
       B y j (by change al j<1;linarith) (by change 0< al j;linarith)
lemma i6 (O:dr) {d m:ℕ} (F:1≤d) (B:d< m) (G:1≤m) :
  a9 (bz d m):=by
 have y:=dF O m d F B;have A:=(gN d m).pathConn y;let v:=kA d m
 let c:{q:bz d m // q.1.2.1 (ay m)<1} ≃ₜ
   {q:bz d m // -1< q.1.2.1 (ay m)} :=
  { toFun := fun q => ⟨v q.1, by change -1 < -q.1.1.2.1 (ay m); linarith [q.2]⟩
    invFun:=fun q=>⟨v q.1,by change -q.1.1.2.1 (ay m)<1;linarith[q.2]⟩
    left_inv:=fun q=>ah (v.left_inv q.1)
    right_inv:=fun q=>ah (v.left_inv q.1)
    continuous_toFun:=(v.continuous.comp ac).subtype_mk
      (fun q=>by change -1 < -q.1.1.2.1 (ay m);linarith[q.2])
    continuous_invFun:=(v.continuous.comp ac).subtype_mk
      (fun q=>by change -q.1.1.2.1 (ay m)<1;linarith[q.2])}
 have D:=(iZ.ofHomeo c).pathConn A;obtain⟨w⟩:=y.nonempty;let j:aK m:=⟨fun i=>if i=0 then 1 else 0,by simp⟩
 have o:j.1 (ay m)=0 :=
  aR fun e=>by have:=am Fin.val e;simp at this;omega
 let u:bz d m:=((fR d m).symm (w,⟨j,by rw[o];norm_num⟩)).1;have l:-1< u.1.2.1 (ay m)∧u.1.2.1 (ay m)<1:=by change -1< j.1 (ay m)∧j.1 (ay m)<1;rw[o];norm_num
 exact iF
  (U := {q:bz d m| -1< q.1.2.1 (ay m)})
  (V := {q:bz d m|q.1.2.1 (ay m)<1})
  (fun q=>by by_cases h:0≤q.1.2.1 (ay m);exact ce (show -1< q.1.2.1 (ay m) by linarith);exact cy (show q.1.2.1 (ay m)<1 by linarith))
  A D u l.1 l.2
lemma fz (O:dr) {d m:ℕ} (l:1≤d) (j:d< m) (v:2≤m)
  (i:∀w:aA (OG d m) 1,aN w=0->ax w 0)
  (z:aA (bz d m) 1) (u:aN z=0):ax z 0:=by
 have o:ak (fun q:bz d m=>q.1.2.1 (ay m)) :=(af (ay m)).comp (aa
   (ia ac))
 let e:=kA d m
 let c:{q:bz d m // q.1.2.1 (ay m)<1} ≃ₜ
   {q:bz d m // -1< q.1.2.1 (ay m)} :=
  { toFun := fun q => ⟨e q.1, by change -1 < -q.1.1.2.1 (ay m); linarith [q.2]⟩
    invFun:=fun q=>⟨e q.1,by change -q.1.1.2.1 (ay m)<1;linarith[q.2]⟩
    left_inv:=fun q=>ah (e.left_inv q.1)
    right_inv:=fun q=>ah (e.left_inv q.1)
    continuous_toFun:=(e.continuous.comp ac).subtype_mk
      (fun q=>by change -1 < -q.1.1.2.1 (ay m);linarith[q.2])
    continuous_invFun:=(e.continuous.comp ac).subtype_mk
      (fun q=>by change -q.1.1.2.1 (ay m)<1;linarith[q.2])}
 exact O.mv_H1_zero (U := {q:bz d m| -1< q.1.2.1 (ay m)})
  (V := {q:bz d m|q.1.2.1 (ay m)<1})
  (bV ag o) (bV o ag)
  (fun q=>by by_cases h:0≤q.1.2.1 (ay m);exact ce (show -1< q.1.2.1 (ay m) by linarith);exact cy (show q.1.2.1 (ay m)<1 by linarith))
  (i5 O v (dF O m d l j))
  ((gN d m).H1_zero O i)
  ((iZ.ofHomeo c).H1_zero O ((gN d m).H1_zero O i)) z u
lemma f8 (O:dr) :
  ∀ (k d:ℕ),3≤k->1≤d->d< k -> ∀z:aA (OG d k) 1,aN z=0->ax z 0
 | 0,_,h,_,_=>absurd h (by omega)
 | 1,_,h,_,_=>absurd h (by omega)
 | 2,_,h,_,_=>absurd h (by omega)
 | m+3,d,_,hd1,hdk=>by
  by_cases o:d=1
  · subst o;exact(iZ.ofHomeo (fE (m+2))).H1_zero O (O.sph_H1_zero (by omega))
  · by_cases q:d=m+2
    · subst q;have j:m+3-(m+2)=1:=(by omega);have l:∀w:aA (OG (m+3-(m+2)) (m+3)) 1,aN w=0->ax w 0:=(by rw[j];exact(iZ.ofHomeo (fE (m+2))).H1_zero O (O.sph_H1_zero (by omega)));exact(iZ.ofHomeo (fd (by omega) (by omega))).H1_zero O l
    · obtain⟨c,rfl⟩:∃c,d=c+1:=⟨d-1,by omega⟩;have e:1≤c:=by omega
      have i:a9
        ({P:OG (c+1) (m+3)|al P<1} ∩
         {P:OG (c+1) (m+3)|0< al P}:Set _) :=
       (j8 (d:=c) (m:=m+1) e).pathConn
        (i6 O e (by omega) (by omega))
      exact O.mv_H1_zero
       (bV (cX _ _) ag)
       (bV ag (cX _ _))
       (fun P=>by by_cases h:0< al P;exact cy h;exact ce (show al P<1 by linarith))
       i
       ((fg (c+1) (m+2)).H1_zero O
        (f8 O (m+2) (c+1) (by omega) hd1 (by omega)))
       ((jr (m:=m+2) e).H1_zero O
        (f8 O (m+2) c (by omega) e (by omega)))
lemma gm (O:dr) {d m:ℕ} (z:aA (OG d (m+1)) 2)
  (Z:aN z=0)
  (A:∀ σ∈z.support,∀t,(bd (σ t)).mulVec (fun i=>if i=ay m then 1 else 0)=0) :
  ∃L:aA {P:OG (d+1) (m+2) // al P<1} 2,
    aN L=0∧ax (ab ez z) (ab (aj {P|al P<1}) L):=by
 classical
 let e:aK m:=⟨fun i=>if i=ay m then 1 else 0,by simp⟩;let S:Set (OG d (m+1)) := {P|(bd P).mulVec e.1=0}
 let u:C(S,bz d m) :=
  ⟨fun P=>⟨(P.1,e),P.2⟩,ae (continuous_subtype_val.prodMk ag) _⟩
 let G:aA S 2:=z.support.attach.sum fun σ =>ao ⟨fun t=>⟨σ.1 t,A σ.1 σ.2 t⟩,σ.1.continuous.subtype_mk _⟩ (z σ.1)
 have o:ab (aj S) G=z:=by
  trans z.support.sum (fun σ=>ao σ (z σ))
  · simp only [G,map_sum,ab,lmapDomain_apply,bA];exact Finset.sum_attach z.support (fun σ=>ao σ (z σ))
  · exact Finsupp.sum_single z
 have j:aN G=0:=by
  have F:b8 (ab (aj S) (n:=1)) :=dx fun a b h=>by
      exact aM fun t=>ah (ContinuousMap.congr_fun h t)
  exact F (by rw[map_zero,←O.be,o,Z])
 let w:C(UI,Rl):=⟨fun s=>1-(1/2:Rl)*(s:Rl),aO (ar ac)⟩;have q:∀s:UI,-1< w s:=fun s=>(by dsimp [w];linarith[s.2.1,s.2.2]);have l:∀s:UI,(w s)^2≤1:=fun s=>by dsimp [w];nlinarith[s.2.1,s.2.2]
 have B:ak (fun s:UI =>
    (⟨bW e (w s) (l s),by simp[bW];exact q s⟩ :
      {v:aK (m+1) // -1< v.1 (ay (m+1))})) :=
  ae (iq (a8 UI e) w l) _
 let H:C(S×UI,OG (d+1) (m+2)) :=
  ⟨fun p=>cr (u p.1) (w p.2) (q p.2) (l p.2),e4.continuous.comp
     ((ae
        ((aa ((ec (m+1)).comp
         (B.comp aH))).matrix_transpose) _).prodMk
       (ez.continuous.comp (aa az)))⟩
 have hh:=O.htpy H j;have W:(⟨fun p:S=>H (p,0),H.continuous.comp (aG ag)⟩:C(S,_)) =ez.comp (aj S):=by refine aM fun p=>?_;have D:w 0=1:=(by change (1:Rl)-(1/2)*0=1;norm_num);have heq:∀ (c:Rl) (Q:-1< c) (K:c^2≤1),c=1 ->cr (u p) c Q K=ez p.1:=(by rintro _ Q K rfl;exact j3 (u p));exact heq (w 0) (q 0) (l 0) D
 have y:∀p:S,al (H (p,1))<1:=fun p=>by
  have:al (H (p,1))=(w 1)^2:=cj (u p) (w 1) (q 1) (l 1)
  rw[this];change (1-(1/2:Rl)*1)^2<1;norm_num
 let Y:C(S,{P:OG (d+1) (m+2) // al P<1}) :=
  ⟨fun p=>⟨H (p,1),y p⟩,(H.continuous.comp (aG ag)).subtype_mk _⟩
 rw[W,O.aI,o] at hh;exact⟨ab Y G,by rw[O.be,j,map_zero],by rwa[←O.aI]⟩
lemma it (O:dr) {d m:ℕ} (j:1≤d) (D:d< m) (q:3≤m)
  (o:aA (OG (d+1) (m+1)) 2)
  (i:∀w:aA (OG (d+1) (m+1)) 2,aN w=0->ax w 0∨ax w o)
  (e:∀w:aA (OG d (m+1)) 2,aN w=0 ->ax (ab ez w) 0∨ax (ab ez w) (ab d7 o))
  (z:aA (OG (d+1) (m+2)) 2) (K:aN z=0) :
  ax z 0∨ax z (ab d7 o):=by
 let U:Set (OG (d+1) (m+2)) := {P|al P<1};let V:Set (OG (d+1) (m+2)) := {P|0< al P}
 have F:∀w:aA (U∩V:Set _) 1,aN w=0->ax w 0 :=(j8 (d:=d) (m:=m) j).H1_zero O
    (fz O j D (by omega)
     (fun z K=>f8 O m d (by omega) j (by omega) z K))
 obtain⟨H,v,B,u,l⟩:=O.mv_H2_surj
  (bV (cX _ _) ag)
  (bV ag (cX _ _))
  (fun P=>by by_cases h:0< al P;exact cy h;exact ce (show al P<1 by linarith))
  F z K
 have A:ax (ab (aj U) H) 0∨ax (ab (aj U) H) (ab d7 o):=by
  rcases(fg (d+1) (m+1)).H2_span O o i H B with S|y
  · left;simpa using ax.map O (aj U) S
  · right;have q:=ax.map O (aj U) y;rw[←O.aI] at q;rwa[show(aj U).comp (fg (d+1) (m+1)).invFun=d7 from aM fun Q=>eC _ _ Q] at q
 have G:ax (ab (aj V) v) 0∨ax (ab (aj V) v) (ab d7 o):=by
  let c:=jr (d:=d) (m:=m+1) j;have y:=O.htpy c.aU u;have h0':(⟨fun x=>c.aU (x,0),c.aU.continuous.comp (aG ag)⟩:C(_,_)) =bt _:=aM c.cC;have h1':(⟨fun x=>c.aU (x,1),c.aU.continuous.comp (aG ag)⟩:C(_,_)) =c.invFun.comp c.toFun:=aM c.c4;rw[h0',O.e6,h1',O.aI] at y;have L:ax (ab (aj V) v) (ab ez (ab c.toFun v)):=by have q:=ax.map O (aj V) y;rw[←O.aI,←O.aI,show(aj V).comp c.invFun=ez from aM fun Q=>kd j Q,O.aI] at q;exact q
  rcases e (ab c.toFun v) (by rw[O.be,u,map_zero]) with W|Y
  · left;exact L.trans W
  · right;exact L.trans Y
 exact(j2 A G).imp (fun h=>l.trans h) (fun h=>l.trans h)
def f7 (O:dr):(m:ℕ)->aA (OG 2 (m+5)) 2
 | 0=>ab (d7.comp ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩:C(aK 2×aK 2,OG 2 4)).comp iM)) O.zSph2
 | m+1=>ab d7 (f7 O m)
lemma jG (O:dr):∀m,aN (f7 O m)=0
 | 0=>by simp[f7,O.be,O.bdry_zSph2]
 | m+1=>by simp[f7,O.be,jG O m]
lemma jY (O:dr):∀ (m:ℕ) (σ:bX (OG 2 (m+5)) 2),σ∈(f7 O m).support-> ∀t,(bd (σ t)).mulVec (fun i=>if i=ay (m+4) then 1 else 0)=0:=by
 have c:∀ {d n:ℕ} (Q:OG d n),
   (bd (d7 Q)).mulVec (fun i=>if i=ay n then 1 else 0)=0:=fun Q=>eL Q
 intro m σ hσ t
 cases m with
 | zero =>
  have j:∃ τ,((d7.comp ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩ :
    C(aK 2×aK 2,OG 2 4)).comp iM)).comp τ)=σ:=by
   by_contra e;push Not at e;exact(mem_support_iff.mp hσ) (Finsupp.mapDomain_of_notMem_range _ _ fun⟨τ,hτ⟩=>e τ hτ)
  rcases j with⟨τ,rfl⟩
  exact c _
 | succ n =>
  have j:∃ τ,d7.comp τ=σ:=by by_contra e;push Not at e;exact(mem_support_iff.mp hσ) (Finsupp.mapDomain_of_notMem_range _ _ fun⟨τ,hτ⟩=>e τ hτ)
  rcases j with⟨τ,rfl⟩
  exact c _
def dS:aJ 4 4 :=
 ⟨jg ![1,1,1,-1],by
  change (jg _)ᵀ*jg _=1;rw[Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal];ext a b;fin_cases a<;>fin_cases b<;>simp⟩
lemma kn (P:OG 2 4) :
  aW (il (N:=5) 3 4 (by omega) 1 (by norm_num) pi 1) (d7 P) =d7 (aW dS P):=by
 rcases P with⟨_,A,j,rfl⟩
 change aW _ (d7 (cM ⟨A,j⟩))=d7 (aW dS (cM ⟨A,j⟩));rw[g6,cO,cO,g6];refine am cM (ah (ib fun i a=>?_))
 have h:∀r c:Fin 5,dq (N:=5) 3 4 1 (pi*(1:Rl)) r c =
    if r=c then (![1,1,1,-1,(-1:Rl)] r) else 0:=fun r c=>by
  simp only [dq,mul_one,Real.cos_pi,Real.sin_pi,mul_zero]
  by_cases e:r=c
  · subst e;fin_cases r<;>simp
  · simp only [e,↓reduceIte];split_ifs with h1 h2 h3 h4 <;>
     first|rfl|exact absurd (h1.1.trans h1.2.symm) e|exact absurd (h4.1.trans h4.2.symm) e
 change (∑r:Fin 5,dq (N:=5) 3 4 1 (pi*(1:Rl)) i r *(if l:r.1<4 then A ⟨r.1,l⟩ a else 0)) =
  if hi:i.1<4 then (dS.1*A) ⟨i.1,hi⟩ a else 0
 simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq,a5,↓reduceIte]
 fin_cases i<;>simp[dS,diagonal_mul]
def gq:C(aK 2,aK 2) :=
 ⟨fun u=>⟨![u.1 0,u.1 1,-u.1 2],by
    have:=u.2;simp[sum_univ_three] at this ⊢;linarith⟩,
  ae (an fun k=>by
   fin_cases k
   · exact show ak (fun u:aK 2=>u.1 0) from(af 0).comp ac
   · exact show ak (fun u:aK 2=>u.1 1) from(af 1).comp ac
   · exact show ak (fun u:aK 2=>-u.1 2) from((af 2).comp ac).neg)
   (fun u=>by have:=u.2;simp[sum_univ_three] at this ⊢;linarith)⟩
lemma kC (O:dr) (P:OG 2 4) :
   aW (il (N:=5) 3 4 (by omega) 1 (by norm_num) pi 1) (d7 P) =d7 (O.gr24Homeo.symm (gq (O.gr24Homeo P).2,gq (O.gr24Homeo P).1)):=by
 have e:∀ (a b:Fin 4) (c:a≠b),(aW dS P).1 (cz a b c) =(![1,1,1,(-1:Rl)] a*![1,1,1,(-1:Rl)] b)*P.1 (cz a b c):=fun a b c=>by
   rcases P with⟨_,A,q,rfl⟩
   change (aW dS (cM ⟨A,q⟩)).1 _=_;rw[cO];change ((dS.1*A).submatrix (cz a b c) id).det=_*(A.submatrix (cz a b c) id).det;rw[det_fin_two,det_fin_two];change (dS.1*A) a 0*(dS.1*A) b 1-(dS.1*A) a 1*(dS.1*A) b 0 =_*(A a 0*A b 1-A a 1*A b 0);simp only [dS,diagonal_mul];ring
 rw[kn P];congr 1;apply O.gr24Homeo.injective;rw[O.gr24Homeo.apply_symm_apply];obtain⟨l,h⟩:=O.iw (aW dS P);obtain⟨j,i⟩:=O.iw P;refine b4 (ah ?_) (ah ?_)
 · rw[l];funext k;have o:(gq (O.gr24Homeo P).2).1 k=(![1,1,(-1:Rl)] k)*eu P.1 k:=by rw[←i];fin_cases k<;>simp[gq]
   rw[o];fin_cases k<;>(dsimp [fi,eu];rw[e,e];dsimp;ring)
 · rw[h];funext k;have o:(gq (O.gr24Homeo P).1).1 k=(![1,1,(-1:Rl)] k)*fi P.1 k:=by rw[←j];fin_cases k<;>simp[gq]
   rw[o];fin_cases k<;>(dsimp [fi,eu];rw[e,e];dsimp;ring)
lemma kh (O:dr) :
   ax (ab (d7.comp
    ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩ :
     C(aK 2×aK 2,OG 2 4)).comp jp)) O.zSph2) 0 ∨
   ax (ab (d7.comp
    ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩ :
     C(aK 2×aK 2,OG 2 4)).comp jp)) O.zSph2) (f7 O 0):=by
 let e:C(aK 2,OG 2 5) :=d7.comp ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩:C(aK 2×aK 2,OG 2 4)).comp jp);let h:C(aK 2,OG 2 5) :=d7.comp ((⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩:C(aK 2×aK 2,OG 2 4)).comp iM);let c:=il (N:=5) 3 4 (by omega) 1 (by norm_num) pi
 have v:=hE O c (z:=ab e O.zSph2)
   (by rw[O.be,O.bdry_zSph2,map_zero])
 have l:aW (d:=2) (c 0)=bt _ :=
   aM fun P=>by rw[gd,dP];rfl
 have o:(aW (c 1)).comp e=h.comp gq:=aM fun u=>by
   change (aW (c 1)).comp d7 (O.gr24Homeo.symm (df,u))=_;change aW (c 1) (d7 (O.gr24Homeo.symm (df,u)))=_;rw[kC O,O.gr24Homeo.apply_symm_apply]
   have j:gq df=df :=
    ah (funext fun k=>by fin_cases k<;>simp[gq,df])
   change d7 (O.gr24Homeo.symm (gq u,gq df))=d7 (O.gr24Homeo.symm (gq u,df));rw[j]
 have hh':ax (ab e O.zSph2) (ab h (ab gq O.zSph2)):=by have q:ab (aW (c 0)) (ab e O.zSph2)=ab e O.zSph2:=(by rw[l,O.e6]);have y:ab (aW (c 1)) (ab e O.zSph2) =ab h (ab gq O.zSph2):=(by rw[←O.aI (aW (c 1)) e,o,O.aI]);rw[←q,←y];exact v
 rcases O.sph2_H2_span (ab gq O.zSph2)
    (by rw[O.be,O.bdry_zSph2,map_zero]) with ha|hb
 · left;exact hh'.trans (by rcases ha with⟨w,i⟩;rw[add_zero] at i;exact⟨ab h w,by rw[add_zero,O.be,i]⟩)
 · right;exact hh'.trans (by rcases hb with⟨w,i⟩;exact⟨ab h w,by rw[O.be,i,map_add];simp only [h,f7,O.aI]⟩)
lemma iC (O:dr) (z:aA (OG 2 5) 2) (hz:aN z=0) :
  ax z 0∨ax z (f7 O 0):=by
 let U:Set (OG 2 5) := {P|al P<1};let V:Set (OG 2 5) := {P|0< al P}
 have H:∀w:aA (U∩V:Set _) 1,aN w=0->ax w 0 :=(j8 (d:=1) (m:=3) le_rfl).H1_zero O
   (fz O le_rfl (by omega) (by omega)
     (f8 O 3 1 (by omega) le_rfl (by omega)))
 obtain⟨o,zV,v,W,q⟩:=O.mv_H2_surj
  (bV (cX _ _) ag)
  (bV ag (cX _ _))
  (fun P=>by by_cases h:0< al P;exact cy h;exact ce (show al P<1 by linarith))
  H z hz
 have K:ax (ab (aj V) zV) 0:=by
  have D:=(jr (d:=1) (m:=4) le_rfl).H2_zero O
   ((iZ.ofHomeo (fE 3)).H2_zero O (O.sph_H2_zero (by omega))) zV W
  simpa using ax.map O (aj V) D
 have i:=kh O
 have j:ax (ab (aj U) o) 0∨ax (ab (aj U) o) (f7 O 0):=by
  let e:=fg 2 4;have D:=O.htpy e.aU v
  have h0':∀f:C(U,U),(∀x,f x=e.aU (x,0))->ab f o=o:=fun f Z=>by
   rw[show f=bt _ from aM fun x=>(Z x).trans (e.cC x),O.e6]
  have h1':∀f:C(U,U),(∀x,f x=e.aU (x,1)) ->ab f o=ab e.invFun (ab e.toFun o):=fun f Z=>by
   rw[show f=e.invFun.comp e.toFun from aM fun x=>(Z x).trans (e.c4 x),O.aI]
  rw[h0' _ (fun _=>rfl),h1' _ (fun _=>rfl)] at D;have h2:ax (ab (aj U) o) (ab d7 (ab e.toFun o)):=by have F:=ax.map O (aj U) D;rw[←O.aI,show(aj U).comp e.invFun=d7 from aM fun Q=>eC 2 4 Q] at F;exact F
  let B:=ab e.toFun o;have S:aN B=0:=(by simp[B,O.be,v]);let y:C(OG 2 4,aK 2×aK 2):=⟨O.gr24Homeo,O.gr24Homeo.continuous⟩
  let c:C(aK 2×aK 2,OG 2 4) :=
   ⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩
  obtain⟨a,b,G⟩:=O.jB (ab y B) (by rw[O.be,S,map_zero])
  have l:ax (ab d7 B)
     (a•(f7 O 0)+b•ab (d7.comp (c.comp jp)) O.zSph2):=by
   have h3':ax (ab d7 B)
      (ab (d7.comp c) (a•ab iM O.zSph2+b•ab jp O.zSph2)):=by
     have u:(d7.comp c).comp y=d7:=aM fun P =>am d7 (O.gr24Homeo.symm_apply_apply P);have F:=ax.map O (d7.comp c) G;rwa[←O.aI,u] at F
   rw[map_add,map_smul,map_smul,←O.aI (d7.comp c) iM,←O.aI (d7.comp c) jp] at h3';exact h3'
  have A:∀x:Z2,x=0∨x=1:=fun x=>by fin_cases x;exact ce rfl;exact cy rfl
  have L:ax (a•f7 O 0) 0∨ax (a•f7 O 0) (f7 O 0):=by
   rcases A a with rfl|rfl
   · left;rw[zero_smul];exact ax.refl 0
   · right;rw[one_smul];exact ax.refl _
  have Y:ax (b•ab (d7.comp (c.comp jp)) O.zSph2) 0 ∨ax (b•ab (d7.comp (c.comp jp)) O.zSph2) (f7 O 0):=by
   rcases A b with rfl|rfl
   · left;rw[zero_smul];exact ax.refl 0
   · rw[one_smul];exact i
  exact(j2 L Y).imp (fun h=>h2.trans (l.trans h))
   (fun h=>h2.trans (l.trans h))
 exact(j2 j (ce K)).imp (fun h=>q.trans h) (fun h=>q.trans h)
lemma gS (O:dr):∀ (m:ℕ) (z:aA (OG 2 (m+5)) 2),aN z=0->ax z 0∨ax z (f7 O m)
 | 0=>iC O
 | m+1=>it O (d:=1) (m:=m+4) le_rfl (by omega) (by omega)
   (f7 O m) (gS O m)
   (fun w e=>ce (by
    have c:=(iZ.ofHomeo (fE (m+4))).H2_zero O (O.sph_H2_zero (by omega)) w e;simpa using ax.map O ez c))
def kq (O:dr):(m:ℕ)->aA (OG 3 (m+5)) 2
 | 0=>ab ⟨(fd (d:=3) (N:=5) (by omega) (by omega)).symm,
  (fd (by omega) (by omega)).continuous_symm⟩ (f7 O 0)
 | m+1=>ab d7 (kq O m)
lemma kk (O:dr):∀m,aN (kq O m)=0
 | 0=>by simp[kq,O.be,jG]
 | m+1=>by simp[kq,O.be,kk O m]
lemma gO (O:dr):∀ (m:ℕ) (z:aA (OG 3 (m+5)) 2),aN z=0->ax z 0∨ax z (kq O m)
 | 0=>(iZ.ofHomeo (fd (d:=3) (N:=5) (by omega) (by omega))).H2_span O
   (f7 O 0) (iC O)
 | m+1=>it O (d:=2) (m:=m+4) (by omega) (by omega) (by omega)
   (kq O m) (gO O m)
   (fun w j=>by
    rcases gS O m w j with o|q
    · left;simpa using ax.map O ez o
    · have h:=ax.map O ez q
      obtain⟨v,e,c⟩:=gm O (f7 O m) (jG O m)
        (jY O m)
      rcases(fg 3 (m+5)).H2_span O (kq O m) (gO O m) v e with l|u
      · left;refine h.trans (c.trans ?_);simpa using ax.map O (aj {P|al P<1}) l
      · right;refine h.trans (c.trans ?_);have i:=ax.map O (aj {P|al P<1}) u;rwa[←O.aI,show(aj {P|al P<1}).comp (fg _ _).invFun=d7 from aM fun Q=>eC _ _ Q] at i)
lemma j9 (O:dr) (m:ℕ) (σ:bX (OG 3 (m+6)) 2)
  (hσ:σ∈(kq O (m+1)).support) (t:aD Rl (Fin 3)) :
  (bd (σ t)).mulVec (fun i=>if i=ay (m+5) then 1 else 0)=0:=by
 have e:∃ τ,d7.comp τ=σ:=by by_contra c;push Not at c;exact(mem_support_iff.mp hσ) (Finsupp.mapDomain_of_notMem_range _ _ fun⟨τ,hτ⟩=>c τ hτ)
 rcases e with⟨τ,rfl⟩
 exact eL (τ t)
lemma iR (x:bp) :
  (Matrix.of ![-b9 x,ca x,bJ x])ᵀ.det=1:=by
 set c:=√(1-x.1 0^2-x.1 1^2);have j:0≤c:=dQ _;have i:1+c≠0:=(by linarith);have l:c^2=1-x.1 0^2-x.1 1^2:=sq_sqrt (by linarith[x.2]);rw[det_transpose,det_fin_three];have e:(-(-(x.1 0*x.1 1)/(1+c))) *((-(x.1 0*x.1 1)/(1+c))*c-(-x.1 0)*x.1 1) -(-(1-x.1 1^2/(1+c))) *((1-x.1 0^2/(1+c))*c-(-x.1 0)*x.1 0) +(-(-x.1 1)) *((1-x.1 0^2/(1+c))*x.1 1-(-(x.1 0*x.1 1)/(1+c))*x.1 0)=1:=by have h:x.1 0^2+x.1 1^2=1-c^2:=(by linarith);field_simp[i];linear_combination (1+c)*h
 convert e using 1
 simp[bJ,ca,b9,c];ring
lemma gD:IsQuotientMap (fun p:aK 2×UI =>(Quotient.mk (cu) p.1,p.2)):=by
  have F:ak (fun p:aK 2×UI=>(Quotient.mk (cu) p.1,p.2)) :=(continuous_quot_mk.comp az).prodMk aH;have G:gj (fun p:aK 2×UI=>(Quotient.mk (cu) p.1,p.2)) :=fun⟨q,s⟩=>inductionOn q fun u=>⟨(u,s),rfl⟩;refine {surjective:=G,eq_coinduced:=TopologicalSpace.ext_iff.mpr fun W=>?_};rw[isOpen_coinduced];refine⟨fun L=>L.preimage F,fun L=>?_⟩;rw[←isClosed_compl_iff] at L ⊢
  have Q:IsClosed ((fun p:aK 2×UI=>(Quotient.mk (cu) p.1,p.2)) ''
      ((fun p:aK 2×UI=>(Quotient.mk (cu) p.1,p.2)) ⁻¹' Wᶜ)):=by
    have P:dn (aK 2):=isCompact_iff_compactSpace.mp <|
      (gG fun _:Fin 3=>isCompact_Icc (a:=(-1:Rl)) (b:=1)).of_isClosed_subset
        (gl (continuous_finsetSum _ fun i _=>(af i).pow 2) ag)
        fun v (hv:∑i:Fin 3,v i^2=1) i _=>by
          have O:v i^2≤1:=(single_le_sum (f:=fun j=>v j^2) (fun _ _=>aq _) (a5 i)).trans hv.le;exact⟨by nlinarith,by nlinarith⟩
    have S:T2Space jf:=⟨fun p q=>inductionOn₂ p q fun u v K=>by
      have A:u.1≠v.1:=fun e=>K (sound (ce e.symm));have B:u.1≠-v.1:=fun e=>K (sound (cy (by rw[e,neg_neg])));let d:Rl:=min (dist u.1 v.1) (dist u.1 (-v.1))/2;have Z:0< d:=half_pos (lt_min (dist_pos.mpr A) (dist_pos.mpr B));let o (w:aK 2):Set (aK 2) := {z|dist z.1 w.1< d∨dist z.1 (-w.1)< d}
      have c:∀w,IsOpen (Quotient.mk (cu) '' o w):=fun w=>by
        rw[isOpen_coinduced]
        have D:Quotient.mk (cu) ⁻¹' (Quotient.mk (cu) '' o w)=o w:=by
          ext z;refine⟨fun⟨z',hz',hzz'⟩=>?_,fun hz=>⟨z,hz,rfl⟩⟩;rcases i9 hzz' with h|h
          · have:z=z':=ah h;subst this;exact hz'
          · have l:∀y:Fin 3->Rl,dist z.1 y=dist z'.1 (-y):=fun y=>by
              rw[iW,iW,show z.1-y=-(z'.1-(-y)) by rw[h];abel,norm_neg]
            exact hz'.elim (fun O=>cy (by rwa[l,neg_neg])) (fun O=>ce (by rwa[l]))
        change IsOpen (Quotient.mk (cu) ⁻¹' (Quotient.mk (cu) '' o w));rw[D]
        exact(bV (continuous_subtype_val.dist ag) ag).union
          (bV (continuous_subtype_val.dist ag) ag)
      refine⟨_,_,c u,c v,⟨u,ce (by simpa[dist_self] using Z),rfl⟩,
        ⟨v,ce (by simpa[dist_self] using Z),rfl⟩,Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨z₁,hz₁,rfl⟩ ⟨z₂,hz₂,he⟩
      have Y:z₁∈o v:=by
        rcases i9 he with h|h
        · have:z₁=z₂:=ah h;subst this;exact hz₂
        · have l:∀y:Fin 3->Rl,dist z₁.1 y=dist z₂.1 (-y):=fun y=>by
            rw[iW,iW,show z₁.1-y=-(z₂.1-(-y)) by rw[h];abel,norm_neg]
          exact hz₂.elim (fun O=>cy (by rwa[l,neg_neg])) (fun O=>ce (by rwa[l]))
      have a0:dist u.1 v.1≥2*d:=(by dsimp [d];linarith[min_le_left (dist u.1 v.1) (dist u.1 (-v.1))]);have av:dist u.1 (-v.1)≥2*d:=by dsimp [d];linarith[min_le_right (dist u.1 v.1) (dist u.1 (-v.1))]
      have H:∀a b:Fin 3->Rl,dist (-a) b=dist a (-b):=fun a b=>by
        rw[iW,iW,show -a-b=-(a- -b) by abel,norm_neg]
      rcases hz₁ with a1|a1<;>rcases Y with b1|b1
      · linarith[dist_triangle_left u.1 v.1 z₁.1]
      · linarith[dist_triangle_left u.1 (-v.1) z₁.1]
      · linarith[dist_triangle_left (-u.1) v.1 z₁.1,H u.1 v.1]
      · have:dist (-u.1) (-v.1)=dist u.1 v.1:=by rw[H,neg_neg]
        linarith[dist_triangle_left (-u.1) (-v.1) z₁.1]⟩
    have _:=P;have _:=S;exact(@IsCompact.isClosed (jf×UI) _ _ _ (L.isCompact.image F))
  rwa[Set.image_preimage_eq _ G] at Q
lemma ku (O:dr) (sign:Bool)
  (l:aK 2->aQ (Fin 6) (Fin 2) Rl)
  (S:∀u,bE 2 6 (l u))
  (D:∀ (u:aK 2) (j:Fin 6) (a:Fin 2),l u j a =
   if a=0 then (![u.1 0,0,u.1 2,u.1 1,0,0]:Fin 6->Rl) j
   else (![ct sign*(-u.1 1),0,0,ct sign*u.1 0,0,ct sign*u.1 2]:Fin 6->Rl) j)
  (Z:C(jf,OG 2 6))
  (cR:∀u:aK 2,Z (Quotient.mk (cu) u)=cM ⟨l u,S u⟩) :
  ax (ab Z O.zRP2) (f7 O 1):=by
 let ε:Rl:=ct sign;have hε:ε^2=1:=(by cases sign<;>norm_num[ε,ct]);let A:=il (N:=6) 1 2 (by omega) (-1) (by norm_num) (pi/2);let B:=il (N:=6) 2 3 (by omega) (-1) (by norm_num) (pi/2);let F:=il (N:=6) 3 5 (by omega) (-1) (by norm_num) (pi/2)
 have o:∀ (rp:C(UI,aJ 6 6))
   (h0:rp 0=⟨1,by simp[bE]⟩) (w:aA (OG 2 6) 2),
   aN w=0->ax w (ab (aW (rp 1)) w):=fun rp h0 w hw=>by
  have hh:=hE O rp hw;have b3:aW (d:=2) (rp 0)=bt _:=(by ext P;rw[h0,dP];rfl);rwa[b3,O.e6] at hh
 have bi:aN (ab Z O.zRP2)=0:=(by rw[O.be,O.bdry_zRP2,map_zero]);have ba:=o A (gd _ _ _ _ _ _) _ bi;have bj:aN (ab (aW (A 1)) (ab Z O.zRP2))=0:=(by rw[O.be,bi,map_zero]);have a3:=o B (gd _ _ _ _ _ _) _ bj;have bu:aN (ab (aW (B 1)) (ab (aW (A 1)) (ab Z O.zRP2)))=0:=(by rw[O.be,bj,map_zero]);have bc:=o F (gd _ _ _ _ _ _) _ bu;let g4:C(jf,OG 2 6) :=(aW (F 1)).comp ((aW (B 1)).comp ((aW (A 1)).comp Z));have K:ax (ab Z O.zRP2) (ab g4 O.zRP2):=(by simpa only [g4,O.aI] using ba.trans (a3.trans bc));let H:aK 2:=⟨![0,ε,0],by simp[sum_univ_three,hε]⟩;let v:C(aK 2×aK 2,OG 2 6) :=d7.comp (d7.comp ⟨O.gr24Homeo.symm,O.gr24Homeo.continuous_symm⟩)
 have L:g4=v.comp ⟨fun p=>(cn sign p,H),(cn sign).continuous.prodMk ag⟩:=by
  ext p;refine inductionOn p fun u=>?_
  let e:aQ (Fin 4) (Fin 2) Rl:=fun i a =>
   if a=0 then (![u.1 0,u.1 2,u.1 1,0]:Fin 4->Rl) i
   else (![ε*(-u.1 1),0,ε*u.1 0,ε*u.1 2]:Fin 4->Rl) i
  have hu:u.1 0^2+u.1 1^2+u.1 2^2=1:=by simpa[sum_univ_three] using u.2
  have W:bE 2 4 e:=by
   ext a b;change (∑i:Fin 4,e i a*e i b)=if a=b then 1 else 0
   fin_cases a<;>fin_cases b<;>simp[e,sum_univ_four]
   · linear_combination hu
   · ring
   · ring
   · linear_combination ε^2*hu+hε
  have G:g4 (Quotient.mk (cu) u)=d7 (d7 (cM ⟨e,W⟩)):=by
   change aW (F 1) (aW (B 1) (aW (A 1) (Z (Quotient.mk (cu) u))))=_;rw[cR u];rw[cO,cO,cO,g6,g6];congr 1;apply ah;ext i a
   have a0:∀j:Fin 6,l u j a =(if a=0 then (![u.1 0,0,u.1 2,u.1 1,0,0]:Fin 6->Rl) j
        else (![ε*(-u.1 1),0,0,ε*u.1 0,0,ε*u.1 2]:Fin 6->Rl) j):=fun j=>D u j a
   have a2:∀ (p q r c:Fin 6) (Y:Rl),dq p q Y (pi/2*(1:Rl)) r c =
         if r=p∧c=p then 0 else if r=p∧c=q then -Y
         else if r=q∧c=p then Y else if r=q∧c=q then 0
         else if r=c then 1 else 0:=fun p q r c Y=>by
     simp only [dq,mul_one,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_one]
   have cV:∀j:Fin 6,((A 1).1*l u) j a =(if a=0 then (![u.1 0,u.1 2,0,u.1 1,0,0]:Fin 6->Rl) j
        else (![ε*(-u.1 1),0,0,ε*u.1 0,0,ε*u.1 2]:Fin 6->Rl) j):=fun j=>by
     rw[mul_apply,Fin.sum_univ_six];simp only [a0];simp only [show ∀r,(A 1).1 j r=dq 1 2 (-1) (pi/2*(1:Rl)) j r from fun _=>rfl,a2]
     fin_cases a<;>fin_cases j<;>simp
   have b1:∀j:Fin 6,((B 1).1*((A 1).1*l u)) j a =(if a=0 then (![u.1 0,u.1 2,u.1 1,0,0,0]:Fin 6->Rl) j
        else (![ε*(-u.1 1),0,ε*u.1 0,0,0,ε*u.1 2]:Fin 6->Rl) j):=fun j=>by
     rw[mul_apply,Fin.sum_univ_six];simp only [cV,
       show ∀r,(B 1).1 j r=dq 2 3 (-1) (pi/2*(1:Rl)) j r from fun _=>rfl,a2]
     fin_cases a<;>fin_cases j<;>simp
   have b0:∀j:Fin 6,((F 1).1*((B 1).1*((A 1).1*l u))) j a =(if hj:j.1<4 then e ⟨j.1,hj⟩ a else 0):=fun j=>by
     rw[mul_apply,Fin.sum_univ_six];simp only [b1,
       show ∀r,(F 1).1 j r=dq 3 5 (-1) (pi/2*(1:Rl)) j r from fun _=>rfl,a2]
     fin_cases a<;>fin_cases j<;>simp[e]
   change ((F 1).1*((B 1).1*((A 1).1*l u))) i a=_;rw[b0 i];fin_cases i<;>simp
  have av:O.gr24Homeo (cM ⟨e,W⟩) =(cn sign (Quotient.mk (cu) u),H):=by
   obtain⟨hp,hm⟩:=O.iw (cM ⟨e,W⟩)
   have y:∀ (a b:Fin 4) (a1:a≠b),plucker e (cz a b a1)=e a 0*e b 1-e b 0*e a 1:=fun a b a1=>by
     change (e.submatrix (cz a b a1) id).det=_;rw[det_fin_two];change e a 0*e b 1-e a 1*e b 0=_;ring
   refine b4 (ah ?_) (ah ?_)
   · rw[hp];funext k;have cs:(cn sign (Quotient.mk (cu) u)).1 =![ε*(2*u.1 1*u.1 2),ε*(1-2*u.1 2^2),ε*(2*u.1 0*u.1 2)]:=rfl;rw[cs];fin_cases k
     · change plucker e (cz 0 1 _)+plucker e (cz 2 3 _)=ε*(2*u.1 1*u.1 2);rw[y,y];dsimp [e];ring
     · change plucker e (cz 0 2 _)-plucker e (cz 1 3 _)=ε*(1-2*u.1 2^2);rw[y,y];dsimp [e];linear_combination ε*hu
     · change plucker e (cz 0 3 _)+plucker e (cz 1 2 _)=ε*(2*u.1 0*u.1 2);rw[y,y];dsimp [e];ring
   · rw[hm];funext k;have cw:H.1=![0,ε,0]:=rfl;rw[cw];fin_cases k
     · change plucker e (cz 0 1 _)-plucker e (cz 2 3 _)=0;rw[y,y];dsimp [e];ring
     · change plucker e (cz 0 2 _)+plucker e (cz 1 3 _)=ε;rw[y,y];dsimp [e];linear_combination ε*hu
     · change plucker e (cz 0 3 _)-plucker e (cz 1 2 _)=0;rw[y,y];dsimp [e];ring
  rw[G];change (d7 (d7 (cM ⟨e,W⟩))).1 _ =(d7 (d7 (O.gr24Homeo.symm (cn sign (Quotient.mk _ u),H)))).1 _;rw[←av,O.gr24Homeo.symm_apply_apply]
 obtain⟨γ⟩:=(O.kf (m:=2) (by omega)).joined H df;let H3:C(jf×UI,OG 2 6) :=v.comp ⟨fun p=>(cn sign p.1,γ p.2),((cn sign).continuous.comp az).prodMk (γ.continuous.comp aH)⟩;have cL:=O.htpy H3 O.bdry_zRP2;have cU:(⟨fun p=>H3 (p,0),H3.continuous.comp (aG ag)⟩:C(jf,_))=g4:=(by rw[L];ext p;simp[H3,γ.source]);have b2:(⟨fun p=>H3 (p,1),H3.continuous.comp (aG ag)⟩:C(jf,_)) =(v.comp iM).comp (cn sign):=(by ext p;simp[H3,γ.target,iM]);rw[cU,b2] at cL;have hh3':ax (ab g4 O.zRP2) (ab (v.comp iM) (ab (cn sign) O.zRP2)):=(by rwa[←O.aI]);have Q:ax (ab (v.comp iM) (ab (cn sign) O.zRP2)) (f7 O 1):=(by simpa only [f7,v,O.aI] using ax.map O (v.comp iM) (O.jL sign));exact K.trans (hh3'.trans Q)
lemma kx (sign:Bool) (x:bp) :
  let ε:Rl:=ct sign;let u:aQ (Fin 6) (Fin 4) Rl:=bH 6 sign x
  let q:aQ (Fin 6) (Fin 2) Rl:=fun i a =>
    if h:i.1<3 then (if a=0 then bJ x ⟨i.1,h⟩ else 0)
    else (if a=0 then 0 else ε*bJ x ⟨i.1-3,by omega⟩)
  let Q:aQ (Fin 6) (Fin 6) Rl:=fun i c =>
    if hc:c.1<4 then u i ⟨c.1,hc⟩ else q i ⟨c.1-4,by omega⟩
  Q.det=1:=by
 intro ε u q Q;have hε:ε^2=1:=(by cases sign<;>norm_num[ε,ct]);let σ:Perm (Fin 6):=swap 2 4*swap 3 4;have hσ_sign:((Perm.sign σ:ℤ):Rl)=1:=by have y:(2:Fin 6)≠4:=fun e=>(by have:=am Fin.val e;norm_num at this);have B:(3:Fin 6)≠4:=fun e=>(by have:=am Fin.val e;norm_num at this);rw[map_mul,Perm.sign_swap y,Perm.sign_swap B];norm_num
 let F1:aQ (Fin 3) (Fin 3) Rl:=(Matrix.of ![-b9 x,ca x,bJ x])ᵀ;let F2:aQ (Fin 3) (Fin 3) Rl:=F1*jg ![1,ε,ε];let j:Fin 3⊕Fin 3≃Fin 6:=finSumFinEquiv
 have v:(Q.submatrix id σ).submatrix j j=fromBlocks F1 0 0 F2:=by
  have hσf:∀c:Fin 6,σ c=![0,1,4,2,3,5] c:=fun c=>by
    fin_cases c<;>simp[σ,Equiv.swap_apply_def]
  ext r c;change Q (j r) (σ (j c))=(fromBlocks F1 0 0 F2) r c;rw[hσf];rcases r with r|r<;>rcases c with c|c
  · change Q ⟨r.1,by omega⟩ (![0,1,4,2,3,5] ⟨c.1,by omega⟩)=F1 r c
    fin_cases c<;>simp[Q,u,bH,q,F1,r.2]
  · change Q ⟨r.1,by omega⟩ (![0,1,4,2,3,5] ⟨3+c.1,by omega⟩)=0
    fin_cases c<;>simp[Q,u,bH,q,r.2]
  · have o:¬3+r.1<3:=(by omega);change Q ⟨3+r.1,by omega⟩ (![0,1,4,2,3,5] ⟨c.1,by omega⟩)=0
    fin_cases c<;>(dsimp [Q,u,bH,q];rw[bM o];try rw[bC (show 3+r.1<6 by omega)];rfl)
  · have o:¬3+r.1<3:=(by omega);have l:(⟨3+r.1-3,by omega⟩:Fin 3)=r:=bm (by dsimp;omega);change Q ⟨3+r.1,by omega⟩ (![0,1,4,2,3,5] ⟨3+c.1,by omega⟩)=F2 r c
    fin_cases c<;>(dsimp [Q,u,bH,q,F2,F1];rw[mul_diagonal,bM o];(try rw[bC (show 3+r.1<6 by omega)]);rw[l];cases sign<;>simp[ε,ct,mul_comm])
 have w:=am Matrix.det v
 rw[Matrix.det_submatrix_equiv_self j,Matrix.det_fromBlocks_zero₁₂,iR x,one_mul,
  show F2.det=1 by rw[det_mul,iR x,Matrix.det_diagonal];simp[Fin.prod_univ_three,←sq,hε]] at w
 have A:(Q.submatrix id σ).det=Q.det:=(by rw[←det_transpose];change (Qᵀ.submatrix σ id).det=Q.det;rw[det_permute,hσ_sign,one_mul,det_transpose]);exact A.symm.trans w
lemma kg (O:dr) (sign:Bool) (x:bp) :
  let ε:Rl:=ct sign;let q:aQ (Fin 6) (Fin 4) Rl:=bH 6 sign x
  let w:aQ (Fin 6) (Fin 2) Rl:=fun i a =>
    if h:i.1<3 then (if a=0 then bJ x ⟨i.1,h⟩ else 0)
    else (if a=0 then 0 else ε*bJ x ⟨i.1-3,by omega⟩)
  let Q:aQ (Fin 6) (Fin 6) Rl:=fun i c =>
    if hc:c.1<4 then q i ⟨c.1,hc⟩ else w i ⟨c.1-4,by omega⟩
  bE 6 6 Q∧bE 4 6 q∧bE 2 6 w∧Q.det=1:=by
 intro ε q w Q;have hε:ε^2=1:=(by cases sign<;>norm_num[ε,ct]);obtain⟨Y,H,G,j,o,l⟩:=O.ke x
 have W:bE 6 6 Q:=by
  ext c₁ c₂;change (∑i:Fin 6,Q i c₁*Q i c₂)=if c₁=c₂ then 1 else 0;rw[sum_univ_three] at Y H G j o l;have hε':(if sign then (1:Rl) else -1)=ε:=rfl;have u:(∑r:Fin 6,Q r c₁*Q r c₂) =(∑r:Fin 3,Q ⟨r.1,by omega⟩ c₁*Q ⟨r.1,by omega⟩ c₂) +(∑r:Fin 3,Q ⟨r.1+3,by omega⟩ c₁*Q ⟨r.1+3,by omega⟩ c₂):=(by simp[Fin.sum_univ_six,sum_univ_three];ring);rw[u]
  have F:∀ (r:Fin 3) (c:Fin 6),Q ⟨r.1,by omega⟩ c =
      match c with|0=>-b9 x r|1=>ca x r|4=>bJ x r|_=>0 :=
    fun r c=>by fin_cases c<;>simp[Q,q,w,bH,r.2]
  have D:∀ (r:Fin 3) (c:Fin 6),Q ⟨r.1+3,by omega⟩ c =
      match c with|2=>-b9 x r|3=>ε*ca x r|5=>ε*bJ x r|_=>0 :=
    fun r c=>by
      have B:¬r.1+3<3:=(by omega);have Z:r.1+3<6:=(by omega);have hs:∀h,(⟨r.1+3-3,h⟩:Fin 3)=r:=fun _=>bm (by dsimp;omega)
      fin_cases c
      · simp[Q,q,bH,B]
      · simp[Q,q,bH,B]
      · simp[Q,q,bH,B]
      · simp[Q,q,bH,B,hε']
      · simp[Q,w,B]
      · simp[Q,w,B]
  simp only [F,D,sum_univ_three]
  rcases(show ε=1∨ε=-1 from by cases sign;exact cy rfl;exact ce rfl) with hεv|hεv <;>
    (simp only [hεv,one_mul,neg_one_mul]
     fin_cases c₁<;>fin_cases c₂<;>(simp;try first
       | linear_combination G|linear_combination H|linear_combination Y
       | linear_combination l|linear_combination -l
       | linear_combination j|linear_combination -j
       | linear_combination o|linear_combination -o))
 have K:bE 4 6 q:=by
  ext a b;change (∑i:Fin 6,q i a*q i b)=if a=b then 1 else 0;have A:=ap (ap W ⟨a.1,by omega⟩) ⟨b.1,by omega⟩;change (∑i:Fin 6,Q i ⟨a.1,_⟩*Q i ⟨b.1,_⟩)=if(⟨a.1,_⟩:Fin 6)=⟨b.1,_⟩ then 1 else 0 at A;simp only [Q,a.2,b.2,↓reduceDIte] at A;refine A.trans ?_
  by_cases h:a=b
  · subst h;simp
  · have y:(⟨a.1,by omega⟩:Fin 6)≠⟨b.1,by omega⟩:=fun e=>h (bm (am (fun z:Fin 6=>z.1) e));simp[h,y]
 have P:bE 2 6 w:=by
  ext a b;change (∑i:Fin 6,w i a*w i b)=if a=b then 1 else 0;have ha:¬4+a.1<4:=(by omega);have hb:¬4+b.1<4:=(by omega);have L:(⟨4+a.1-4,by omega⟩:Fin 2)=a:=bm (by dsimp;omega);have S:(⟨4+b.1-4,by omega⟩:Fin 2)=b:=bm (by dsimp;omega);have A:=ap (ap W ⟨4+a.1,by omega⟩) ⟨4+b.1,by omega⟩;change (∑i:Fin 6,Q i ⟨4+a.1,_⟩*Q i ⟨4+b.1,_⟩)=if(⟨4+a.1,_⟩:Fin 6)=⟨4+b.1,_⟩ then 1 else 0 at A;simp only [Q,ha,hb,↓reduceDIte,L,S] at A;refine A.trans ?_
  by_cases h:a=b
  · subst h;simp
  · have y:(⟨4+a.1,by omega⟩:Fin 6)≠⟨4+b.1,by omega⟩:=fun e=>h (bm (by have:4+a.1=4+b.1:=am Fin.val e;omega));simp[h,y]
 exact⟨W,K,P,kx sign x⟩
lemma jR (O:dr) (sign:Bool) :
  ax (ab ((⟨fd (d:=4) (N:=6) (by omega) (by omega),(fd (d:=4) (N:=6) (by omega) (by omega)).continuous⟩:C(OG 4 6,OG 2 6)).comp (O.gStd (by omega) sign)) O.zRP2)
    (f7 O 1):=by
 let ε:Rl:=ct sign;have hε:ε^2=1:=by cases sign<;>norm_num[ε,ct]
 have o:∀ (u:aK 2) (s:UI),0<1-2*(s:Rl)*(1-(s:Rl))*u.1 1^2:=by intro u s;have ba:u.1 1^2≤1:=(by have:=u.2;rw[sum_univ_three] at this;nlinarith[aq (u.1 0),aq (u.1 2)]);have hs:2*(s:Rl)*(1-(s:Rl))≤1/2:=(by nlinarith[aq ((s:Rl)-1/2)]);nlinarith[s.2.1,dZ s.2.2,aq (u.1 1)]
 let c (u:aK 2) (s:UI):aQ (Fin 6) (Fin 2) Rl :=
  let r:=√(1-2*(s:Rl)*(1-(s:Rl))*u.1 1^2);let c1:Fin 6->Rl:=![u.1 0,(1-(s:Rl))*u.1 1,u.1 2,(s:Rl)*u.1 1,0,0];let c2:Fin 6->Rl :=![ε*(-(s:Rl)*u.1 1),0,0,ε*u.1 0,ε*((1-(s:Rl))*u.1 1),ε*u.1 2]
  fun i a=>(if a=0 then c1 i else c2 i)/r
 have l:∀u s,bE 2 6 (c u s):=fun u s=>by
  have P:u.1 0^2+u.1 1^2+u.1 2^2=1:=(by simpa[sum_univ_three] using u.2);have hp:=o u s;have W:=sq_sqrt (aT hp);ext a b;change (∑i:Fin 6,c u s i a*c u s i b)=if a=b then 1 else 0;simp only [c,div_mul_div_comm,←sum_div,←sq,W]
  fin_cases a<;>fin_cases b
  · rw[bn rfl,div_eq_one_iff_eq (bG hp)];simp[Fin.sum_univ_six];linear_combination P
  · rw[aR (fun e=>absurd (am Fin.val e) (by norm_num)),div_eq_zero_iff];left;simp[Fin.sum_univ_six];ring
  · rw[aR (fun e=>absurd (am Fin.val e) (by norm_num)),div_eq_zero_iff];left;simp[Fin.sum_univ_six];ring
  · rw[bn rfl,div_eq_one_iff_eq (bG hp)];simp[Fin.sum_univ_six];linear_combination ε^2*P+(1-2*(s:Rl)*(1-(s:Rl))*u.1 1^2)*hε
 have q:ak (fun p:aK 2×UI=>cM ⟨c p.1 p.2,l p.1 p.2⟩) :=(h5 2 6).comp (ae (an fun i=>an fun a=>by
    have P:∀k:Fin 3,ak (fun p:aK 2×UI=>p.1.1 k) :=fun k=>(af k).comp (aa az);have hs:ak (fun p:aK 2×UI=>(p.2:Rl)) :=aa aH
    have hr:ak (fun p:aK 2×UI =>√(1-2*(p.2:Rl)*(1-(p.2:Rl))*p.1.1 1^2)) :=bh (aO
      (((ar hs).mul (aO hs)).mul ((P 1).pow 2)))
    have F:ak (fun p:aK 2×UI =>
      if a=0 then
       (![p.1.1 0,(1-(p.2:Rl))*p.1.1 1,p.1.1 2,(p.2:Rl)*p.1.1 1,0,0]:Fin 6->Rl) i
      else
       (![ε*(-(p.2:Rl)*p.1.1 1),0,0,ε*p.1.1 0,ε*((1-(p.2:Rl))*p.1.1 1),ε*p.1.1 2]:Fin 6->Rl) i):=by
     fin_cases a<;>fin_cases i <;>
      (simp only [zero_eta,mk_one,reduceFinMk,isValue,↓reduceIte,show ¬((1:Fin 2)=0) by omega,cons_val_zero,cons_val_one,
       cons_val];fun_prop)
    exact F.div hr fun p=>bG (bo (o p.1 p.2))) _)
 have w:∀ (u v:aK 2) (s:UI),(cu).r u v ->cM ⟨c u s,l u s⟩=cM ⟨c v s,l v s⟩:=fun u v s Z=>by
  rcases Z with e|e
  · have:u=v:=ah e.symm;rw[this]
  · have G:c u s=c v s*(-1:aQ (Fin 2) (Fin 2) Rl):=by
     rw[Matrix.mul_neg,Matrix.mul_one];ext i a;change c u s i a=-c v s i a;have he:∀k,u.1 k=-v.1 k:=ap (show u.1=-v.1 by rw[e,neg_neg])
     fin_cases a<;>fin_cases i<;>(simp only [c,he,even_two.neg_pow];simp;try ring)
    apply ah;change plucker (c u s)=plucker (c v s);rw[G,ek,show(-1:aQ (Fin 2) (Fin 2) Rl).det=1 by simp[det_fin_two],one_smul]
 have D:=gD
 let H:C(jf×UI,OG 2 6) :=
  ⟨fun p=>Quotient.liftOn p.1 (fun u=>cM ⟨c u p.2,l u p.2⟩)
     (fun u v h=>w u v p.2 h),
   D.continuous_iff.mpr q⟩
 have Y:(⟨fun p=>H (p,0),H.continuous.comp (aG ag)⟩:C(jf,_)) =(⟨fd (d:=4) (N:=6) (by omega) (by omega),(fd (d:=4) (N:=6) (by omega) (by omega)).continuous⟩:C(OG 4 6,OG 2 6)).comp (O.gStd (by omega) sign):=by
  refine aM fun p=>?_;obtain⟨x,rfl⟩:=dk p;change cM ⟨c ⟨bJ x,ig x⟩ 0,_⟩ =fd (d:=4) (N:=6) (by omega) (by omega) (O.gStd (by omega) sign (aZ x));obtain⟨P,a3,a2,av,a1,a0⟩:=O.ke x;obtain⟨hQ,K,L,B⟩:=kg O sign x
  let Q:aQ (Fin 6) (Fin 2) Rl:=fun i a =>
    if h:i.1<3 then (if a=0 then bJ x ⟨i.1,h⟩ else 0)
    else (if a=0 then 0 else ε*bJ x ⟨i.1-3,by omega⟩)
  have A:c ⟨bJ x,ig x⟩ 0=Q :=
    ib fun i a=>by fin_cases i<;>fin_cases a<;>simp[Q,c]
  rw[show O.gStd (by omega) sign (aZ x)=cM ⟨bH 6 sign x,K⟩ from ah (O.gStd_disk (by omega) sign x)];change cM ⟨c ⟨bJ x,ig x⟩ 0,_⟩=_;rw[show(⟨c ⟨bJ x,ig x⟩ 0,l _ 0⟩:aJ 2 6)=⟨Q,L⟩ from ah A]
  exact(kJ (d:=4) (N:=6) (by omega) (by omega) ⟨_,hQ⟩ B ⟨_,K⟩ ⟨Q,L⟩
    (fun _ a=>by simp[a.2])
    (fun i b=>by
     have hn:¬(4+b.1<4):=(by omega);have S:(⟨4+b.1-4,by omega⟩:Fin 2)=⟨b.1,b.2⟩:=bm (by dsimp;omega);dsimp only;rw[bM hn,S])).symm
 let g1:C(jf,OG 2 6) :=
  ⟨fun p=>H (p,1),H.continuous.comp (aG ag)⟩
 have y:ax (ab ((⟨fd (d:=4) (N:=6) (by omega) (by omega),(fd (d:=4) (N:=6) (by omega) (by omega)).continuous⟩:C(OG 4 6,OG 2 6)).comp (O.gStd (by omega) sign)) O.zRP2)
    (ab g1 O.zRP2):=by
  have hh:=O.htpy H O.bdry_zRP2;rwa[Y] at hh
 exact y.trans (ku O sign (fun u=>c u 1) (fun u=>l u 1)
  (fun u j a=>by simp[c,ε]) g1 (fun _=>rfl))
theorem kj (O:dr) {N:ℕ} (hN:6≤N) (sign:Bool)
  (z:aA (OG 4 N) 2) (hz:aN z=0) :
  ax z 0∨ax z (ab (O.gStd hN sign) O.zRP2):=by
 have haux:∀ (m:ℕ) (w:aA (OG 4 (m+6)) 2),aN w=0 ->ax w 0∨ax w (ab (O.gStd (by omega) sign) O.zRP2):=by
  intro m;induction m with
  | zero =>
   intro w hw;let d46:=fd (d:=4) (N:=6) (by omega) (by omega);let toD:C(OG 4 6,OG 2 6):=⟨d46,d46.continuous⟩
   let frD:C(OG 2 6,OG 4 6) :=
     ⟨d46.symm,d46.continuous_symm⟩
   rcases(iZ.ofHomeo d46).H2_span O (f7 O 1) (gS O 1) w hw with h0|h1
   · exact ce h0
   · right;refine h1.trans ?_;have hg:=ax.map O frD (jR O sign).symm;have hft:frD.comp (toD.comp (O.gStd (by omega) sign))=O.gStd (by omega) sign:=(by exact aM fun p=>d46.symm_apply_apply _);rwa[←O.aI,hft] at hg
  | succ k ih =>
   intro w hw
   have hinL_g:d7.comp (O.gStd (N:=k+6) (by omega) sign) =O.gStd (N:=k+7) (by omega) sign:=by
     refine aM fun p=>?_;obtain⟨x,rfl⟩:=dk p;apply ah;funext j;change (d7 (O.gStd (by omega) sign (aZ x))).1 j =(O.gStd (by omega) sign (aZ x)).1 j;rw[O.gStd_disk (N:=k+7) (by omega) sign x];dsimp only [d7,coe_mk]
     by_cases h:∀a:Fin 4,(j a).1< k+6
     · rw[bC h,O.gStd_disk (N:=k+6) (by omega) sign x];refine am Matrix.det (ib fun a b=>?_);change bH (k+6) sign x ⟨(j a).1,h a⟩ b=bH (k+7) sign x (j a) b;dsimp only [bH]
     · rw[bM h];push Not at h;rcases h with⟨a₀,ha₀⟩
       have h1:¬(j a₀).1<3:=(by omega);have h2:¬(j a₀).1<6:=by omega
       symm;refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b=>?_;change bH (k+7) sign x (j a₀) b=0;simp[bH,h1,h2]
   rcases it O (d:=3) (m:=k+5) (by omega) (by omega) (by omega)
       (ab (O.gStd (by omega) sign) O.zRP2) ih
       (fun v hv=>by
        rcases gO O (k+1) v hv with h0|h1
        · left;simpa using ax.map O ez h0
        · have h2:=ax.map O ez h1
          obtain⟨zU,hzU,hUz⟩:=gm O (kq O (k+1)) (kk O (k+1))
            (j9 O k)
          rcases(fg 4 (k+6)).H2_span O _ ih zU hzU with ha|hb
          · left;refine h2.trans (hUz.trans ?_);simpa using ax.map O (aj {P|al P<1}) ha
          · right;refine h2.trans (hUz.trans ?_);have hm:=ax.map O (aj {P|al P<1}) hb;rwa[←O.aI,show(aj {P|al P<1}).comp (fg _ _).invFun=d7 from aM fun Q=>eC _ _ Q] at hm)
       w hw with h0|h1
   · exact ce h0
   · right;rwa[←O.aI,hinL_g] at h1
 obtain⟨m,rfl⟩:∃m:ℕ,N=m+6:=⟨N-6,by omega⟩;exact haux m z hz
end kX
lemma iL:kW.dK where
  bdry_bdry:=P3.bdry_bdry
  be:=P3.bw
  aI:=P3.ci
  e6:=P3.gJ
  aug0_bdry:=P3.aug0_bdry
  iS f c:=by
    induction c using aV with
    | zero=>simp
    | add a b e h=>simp[map_add,e,h]
    | single σ r=>simp[P3.ab,P3.gE]
  h8 H _ hz:=P3.d5 H hz
  dO:=P3.e9
  h7 hU hV hcov _ hz:=P3.jA hU hV hcov hz
  iu d hd:=P3.eQ inferInstance hd
  mv_H1 hU hV hcov hUV hHU hHV _ hz:=P3.mv_H1_zero hU hV hcov hUV hHU hHV hz
  mv_H2 hU hV hcov hUV hV2 _ hz:=P3.mv_H2_surj hU hV hcov hUV hV2 hz
def kQ:kX.dr where
  bdry_bdry:=P3.bdry_bdry
  be:=P3.bw
  e6:=P3.gJ
  aI:=P3.ci
  htpy H _ hz:=P3.d5 H hz
  mv_H1_zero {X _ U V} hU hV hcov hpc hHU hHV _ hz:=by
    have j:(U∩V).Nonempty:=let ⟨p⟩:=hpc.nonempty;⟨p.1,p.2⟩
    have l:IsPathConnected (U∩V):=⟨j.some,j.some_mem,fun {y} hy=>by
      obtain⟨γ⟩:=hpc.joined ⟨j.some,j.some_mem⟩ ⟨y,hy⟩
      exact ⟨{ toContinuousMap := (P3.aj (U ∩ V)).comp γ.toContinuousMap
               source':=am bZ γ.source
               target':=am bZ γ.target},fun t=>(γ t).2⟩⟩
    exact P3.mv_H1_zero hU hV hcov l hHU hHV hz
  mv_H2_surj {X _ U V} hU hV hcov l z hz:=by
    obtain⟨w,q,d,F,o,B⟩:=P3.jA hU hV hcov hz
    have i:∀ {k:ℕ} {S:Set X},
        b8 (P3.ab (P3.aj S):P3.aA S k →ₗ[Z2] P3.aA X k) :=
      fun {_ _}=>dx fun a b h =>
        aM fun t=>ah (am (fun f:bX X _=>(f t:X)) h)
    have A:P3.aN d=0:=i (by rw[map_zero,←P3.bw,o,P3.bdry_bdry]);obtain⟨c,D⟩:=l d A;rw[add_zero] at D;let u:C((U∩V:Set X),U):=⟨fun x=>⟨x.1,x.2.1⟩,a6 _⟩;let v:C((U∩V:Set X),V):=⟨fun x=>⟨x.1,x.2.2⟩,a6 _⟩;refine⟨w+P3.ab u c,q+P3.ab v c,?_,?_,?_⟩
    · apply i;rw[map_zero,←P3.bw,map_add,←P3.ci,show(P3.aj U).comp u=P3.aj (U∩V) from rfl,map_add,P3.bw (P3.aj (U∩V)),D,o,P3.aB]
    · apply i;rw[map_zero,←P3.bw,map_add,←P3.ci,show(P3.aj V).comp v=P3.aj (U∩V) from rfl,map_add,P3.bw (P3.aj (U∩V)),D,B,P3.aB]
    · have e:P3.ab (P3.aj U) (w+P3.ab u c) +P3.ab (P3.aj V) (q+P3.ab v c) =P3.ab (P3.aj U) w+P3.ab (P3.aj V) q:=by
        rw[map_add,map_add,←P3.ci,←P3.ci,show(P3.aj U).comp u=P3.aj (U∩V) from rfl,show(P3.aj V).comp v=P3.aj (U∩V) from rfl]
        calc _=(P3.ab (P3.aj U) w+P3.ab (P3.aj V) q) +
            (P3.ab (P3.aj (U∩V)) c+P3.ab (P3.aj (U∩V)) c):=by abel
          _=_:=by rw[P3.aB,add_zero]
      rwa[e]
  kf hm:=kW.dI _ hm
  sph_H1_zero hm:=kW.sph_H1_zero iL hm
  sph_H2_zero hm:=kW.sph_H2_zero iL hm
  zSph2:=kW.zSph2
  bdry_zSph2:=kW.bdry_zSph2
  sph2_H2_span:=kW.sph2_H2_span iL
  jB:=kW.js iL
  gr24Homeo:=kW.gr24Homeo
  iw _:=⟨rfl,rfl⟩
  zRP2:=kW.zRP2
  bdry_zRP2:=kW.bdry_zRP2
  jL:=kW.i0 iL
  ke:=kV.fs
  gStd:=kV.gStd
  gStd_disk hN sign x:=am bZ (kV.gStd_disk hN sign x)
lemma disproof_main (Q:type_of% @OMA.S_mo_51367.main):False:=by
 obtain⟨c,q,K⟩:=Q 2 (E 8) kT.kE (by norm_num);obtain⟨R,o,P⟩:=kU.jk kT.jF kT.jo;have c1:T2Space (kU.eN R):=o.t2Space;have b3:SecondCountableTopology (kU.eN R):=o.secondCountableTopology
 have a0:∀ (x:kU.eN R) (v w:TangentSpace (model 4) x)
    (k:Fin 3),k∈({(1:Fin 3),2}:Set (Fin 3)) ->
    kT.kE.metric (kU.bO R x)
      (kT.kE.J k (kU.bO R x) (mfderiv (model 4) (model 8) (kU.bO R) x v))
      (mfderiv (model 4) (model 8) (kU.bO R) x w)=0:=by
  intro x v w k hk;obtain⟨du,hz,cW,bi⟩:=kU.fA R x v;obtain⟨dw,_,b2,a2⟩:=kU.fA R x w;have h0:=kT.gs _ _ (kT.iH _ du dw hz cW b2);rw[bi,a2];rcases hk with rfl|hk
  · exact h0.1
  · rw[Set.mem_singleton_iff.mp hk];exact h0.2
 have Y:(1:Fin 3)≠2:=by omega
 obtain⟨w,b,D,L⟩:=@K (kU.eN R) _ c1 b3
  (kU.instChartedMTube R) (kU.instIsManifoldMTube R)
  (kU.bO R) 1 2 Y o (kU.fe R) P a0
 obtain⟨N,a1,G,u,hN,W,ba,i,j,rfl⟩:=D
 have l:∃Z:jM (E 8) 1,c8 Z=c :=P3.f5 (0:E 8)
    ⟨fun p=>(1-(p.2:Rl))•p.1,(aO (aa aH)).smul az⟩
    (fun x=>by simp) (fun x=>by simp) q
 obtain⟨Z,cs⟩:=l
 obtain⟨M',O,B⟩:=kU.jT R
  (fun x=>kV.bJ ⟨x.1,x.2⟩) (fun x=>kV.ca ⟨x.1,x.2⟩) (fun x=>kV.b9 ⟨x.1,x.2⟩)
  (kV.j0.comp (ae ac _))
  (kV.iN.comp (ae ac _))
  (kV.iK.comp (ae ac _))
  (fun x=>kV.fs ⟨x.1,x.2⟩)
  (fun x hx=>kV.eZ ⟨x.1,x.2⟩ hx) a1 W
 let F:C(kV.jf,kU.kS) :=
  ⟨lift (fun u:aK 2=>Quotient.mk kU.ji ⟨u.1,u.2⟩)
    (fun a b h=>sound (h.elim (fun e=>ce e.symm)
      (fun e=>cy (by rw[e,neg_neg])))),
   continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp
     (ae ac _))⟩
 let ι:C(kV.jf,kU.eN R):=(kU.km R).comp F;let G0:C(kV.jf,bk 4 N):=G.comp ι;let M:C(kV.bp,aQ (Fin N) (Fin 4) Rl) :=M'.comp ⟨fun x=>⟨x.1,x.2⟩,ae ac _⟩
 obtain⟨sign,H,cL,cR⟩:=kV.fK (N:=N) (by omega)
  (fun k hk g=>P4.iE 4 hk g) G0 M
  (fun x hx=>O ⟨x.1,x.2⟩ hx)
  (fun x=>by
    obtain⟨A,cU,cV,b0⟩:=ba (ι (kV.aZ x));exact⟨⟨A,cV⟩,cU,b0.trans (B ⟨x.1,x.2⟩).symm⟩)
 have S:P3.eD u (P3.ab (kV.gStd (by omega:6≤N) sign) kW.zRP2)=0:=by
  have hh:=P3.d5 H kW.bdry_zRP2;have cw:P3.eR H 0=G0:=aM cL;have da:P3.eR H 1=kV.gStd (by omega) sign:=aM cR;have a3:=P3.et i hh;rw[cw,da] at a3;rw[←a3,show G0=G.comp ι from rfl,P3.ci,←P3.jX];have bj:fv G u=fv (kU.bO R) c+c8 b:=by ext σ;have h1:=ap L σ;change fv (kU.bO R) c σ-fv G u σ=c8 b σ at h1;rw[P3.jC] at h1;change fv G u σ=fv (kU.bO R) c σ+c8 b σ;rw[←h1,←add_assoc,P3.dG,zero_add]
  have b1:P3.aN (P3.ab ι kW.zRP2)=0:=(by rw[P3.bw,kW.bdry_zRP2,map_zero]);rw[bj,←cs]
  change P3.eD (fv (kU.bO R) (c8 Z)+c8 b)
    (P3.ab ι kW.zRP2)=0
  have av:P3.eD (fv (kU.bO R) (c8 Z)+c8 b)
      (P3.ab ι kW.zRP2) =
      P3.eD (c8 (fv (kU.bO R) Z)) (P3.ab ι kW.zRP2) +
      P3.eD (c8 b) (P3.ab ι kW.zRP2):=by
    have c2:fv (kU.bO R) (c8 Z) =c8 (fv (kU.bO R) Z):=rfl;rw[c2]
    induction (P3.ab ι kW.zRP2) using aV with
    | zero=>simp
    | add x y hx hy=>rw[map_add,map_add,map_add,hx,hy];abel
    | single σ r=>simp[P3.eD,mul_add]
  rw[av,P3.eM,P3.eM,b1,map_zero,map_zero,add_zero]
 obtain⟨bu,c0⟩:=P3.kl u fun z hz=>by
  rcases kX.kj kQ (by omega:6≤N) sign z hz with h0|h1
  · exact(P3.et i h0).trans (map_zero _)
  · exact(P3.et i h1).trans S
 exact j bu c0
end
end Mo51367
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51367.main) :=
  Mo51367.disproof_main
