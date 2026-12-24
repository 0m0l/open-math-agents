import OMAStatements.S_mo_457682
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.RingTheory.MvPolynomial.Basic
open OMA.S_mo_457682
namespace M
open scoped ContDiff Manifold
noncomputable section
section
open Finset
abbrev ru:=ClosedOrientedManifold
abbrev rE n:=EuclideanSpace ℝ (Fin n)
abbrev rx:=OpenPartialHomeomorph
abbrev ry:=Orientation
abbrev rz:=TopologicalSpace
abbrev rA:=ChartedSpace
abbrev rB:=CompactSpace
abbrev rD:=NormedAddCommGroup
abbrev rH:=FiniteDimensional
abbrev rJ:=Submodule
abbrev rP:=T2Space
abbrev rS:=NormedSpace ℝ
alias r_0:=ContinuousLinearMap.comp_apply
alias r_2:=mul_eq_zero_of_right
alias r_3:=Finset.card_image_of_injOn
alias r_4:=MeasureTheory.setIntegral_congr_fun
alias r_5:=MeasureTheory.integral_finsetSum
alias r_6:=inner_add_right
alias r_7:=ContinuousLinearMap.adjoint_inner_right
alias r_8:=hasDerivAt_const
alias rQ:=congrArg
alias rU:=congrFun
alias rV:=funext
alias rW:=mul_assoc
alias rX:=mul_comm
alias rY:=add_comm
alias rZ:=add_assoc
alias r2:=mul_add
alias r3:=add_mul
alias r4:=mul_sub
alias r5:=pow_succ
alias r6:=pow_zero
alias r7:=pow_add
alias r8:=pow_mul
alias r9:=pow_ne_zero
alias r':=one_mul
alias sf:=mul_one
alias sh:=zero_add
alias sj:=add_zero
alias sl:=mul_zero
alias ss:=zero_mul
alias su:=sub_zero
alias sv:=zero_sub
alias sw:=neg_neg
alias sx:=neg_mul
alias sy:=one_ne_zero
alias sz:=two_ne_zero
alias sC:=mul_ne_zero
alias sF:=mul_inv_cancel₀
alias sH:=mul_sum
alias sI:=sum_mul
alias sJ:=sum_congr
alias sL:=sum_add_distrib
alias sN:=sum_sub_distrib
alias sP:=sum_neg_distrib
alias sQ:=sum_eq_zero
alias sS:=sum_eq_single
alias sT:=smul_add
alias sY:=add_smul
alias sZ:=smul_smul
alias s3:=one_smul
alias s4:=zero_smul
alias s5:=smul_zero
alias s6:=neg_smul
alias s7:=smul_mul_assoc
alias s8:=mul_smul_comm
alias s9:=continuous_id
alias ta:=continuous_fst
alias tb:=continuous_snd
alias tc:=continuous_const
alias te:=continuousAt_const
alias tf:=differentiableAt_const
alias tg:=contDiffAt_id
alias th:=contDiffAt_const
alias ti:=contDiff_const
alias tk:=real_inner_smul_right
alias tl:=real_inner_smul_left
alias tp:=real_inner_comm
alias tq:=real_inner_self_eq_norm_sq
alias tt:=norm_nonneg
alias tu:=norm_smul
alias tv:=sq_nonneg
alias tw:=two_mul
alias tx:=sub_eq_zero
alias ty:=eq_comm
alias tz:=true_and
alias tD:=Finset.mem_univ
alias tE:=Finset.sum_apply
alias tF:=Fintype.sum_prod_type
alias tH:=Fintype.card_fin
alias tK:=Matrix.one_apply
alias tL:=PiLp.ext
alias tM:=Fin.ext
alias tS:=hasDerivAt_id
alias tT:=mul_left_comm
alias tU:=le_rfl
end
def fv (k:ℕ):ℕ:=if k % 2=1 then
    Nat.gcd (2*k+1)
      (Nat.gcd (Nat.choose (2*k+2) (k+1)) (Int.natAbs (2*(k:ℤ)+2-4^k)))
  else
    Nat.gcd (2*k+1)
      (Nat.gcd (catalan (k+1)) (Int.natAbs (2*(k:ℤ)+2-4^k)))
def fC {r:ℕ} (α β : rE r):
    rE r:=
  β - (2*inner ℝ β α / inner ℝ α α)•α
structure eX (k:ℕ) where
  x2:ℕ
  x3:Finset (rE x2)
  x4:(0:rE x2)∉x3
  neg_mem:∀ α∈x3,-α∈x3
  reduced:∀ α∈x3,∀ c:ℝ,0<c->c•α∈x3->c=1
  cryst:∀ α∈x3,∀ β∈x3,∃ m:ℤ,2*inner ℝ β α = (m:ℝ)*inner ℝ α α
  x5:∀ α∈x3,∀ β∈x3,fC α β∈x3
  x6:Finset (rE x2)
  sub_subset:x6⊆x3
  x7:∀ α∈x6,-α∈x6
  x8:∀ α∈x6,∀ β∈x6,α + β∈x3->α + β∈x6
  x9:Finset (rE x2)
  w3:x9⊆x3
  w4:∀ α∈x3,α∈x9↔-α ∉ x9
  pos_add_mem:∀ α∈x9,∀ β∈x9,α + β∈x3->α + β∈x9
  w5:(x9 \ x6).card=2*k
  wG:Finset (rE x2 ≃ₗᵢ[ℝ] rE x2)
  wH:Finset (rE x2 ≃ₗᵢ[ℝ] rE x2)
  w6:LinearIsometryEquiv.refl ℝ (rE x2)∈wG
  w7:∀ u∈wG,∀ v∈wG,v.trans u∈wG
  inv_mem_wG:∀ u∈wG,u.symm∈wG
  w8:∀ u∈wG,∀ α∈x3,u α∈x3
  wG_fix_orth:∀ u∈wG,∀ x:rE x2,(∀ α∈x3,inner ℝ x α = 0)->u x=x
  w9:∀ α∈x3,∃ u∈wG,∀ x,u x=fC α x
  v1:LinearIsometryEquiv.refl ℝ (rE x2)∈wH
  v2:∀ u∈wH,∀ v∈wH,v.trans u∈wH
  v3:∀ u∈wH,u.symm∈wH
  v4:wH⊆wG
  v5:∀ u∈wH,∀ α∈x6,u α∈x6
  v6:∀ α∈x6,∃ u∈wH,∀ x,u x=fC α x
  wH_even_flips:∀ u∈wH,Even ((x9 \ x6).filter (fun α ↦ u α ∉ x9)).card
def eT {k:ℕ} (P:eX k)
    (ξ : rE P.x2):ℝ:=
  (P.wH.card:ℝ)⁻¹ *
    ∑ w∈P.wG,(∑ α∈P.x9 \ P.x6,(inner ℝ (w α) ξ)^(2*k)) /
      (∏ α∈P.x9 \ P.x6,inner ℝ (w α) ξ)
structure cw (k:ℕ) (M:ru (4*k)) where
  y4:ℕ
  act:rE y4->M.Carrier->M.Carrier
  v7:ContMDiff ((𝓡 y4).prod (𝓡 (4*k))) (𝓡 (4*k)) ∞
    (fun q:rE y4×M.Carrier ↦ act q.1 q.2)
  v8:∀ x:M.Carrier,act 0 x=x
  v9:∀ u v:rE y4,∀ x:M.Carrier,act (u+v) x=act u (act v x)
  u3:∀(j:Fin y4) (u:rE y4) (x:M.Carrier),act (u+(2*Real.pi)•EuclideanSpace.single j 1) x=act u x
  dir:rE y4
  y5:Finset M.Carrier
  u4:∀ x:M.Carrier,x∉y5->mfderiv (𝓡 1) (𝓡 (4*k))
      (fun s:rE 1 ↦ act (WithLp.ofLp s 0•dir) x) 0
      (EuclideanSpace.single 0 1)≠0
  u5:∀ p∈y5,∀ u:rE y4,act u p=p
  weights:M.Carrier->Fin (2*k)->ℝ
  u6:∀ p∈y5,∀ j:Fin (2*k),weights p j≠0
  u7:∀ p∈y5,∃ b:Module.Basis (Fin (4*k)) ℝ (TangentSpace (𝓡 (4*k)) p),b.orientation=M.orient p/\∀(j:Fin (2*k)) (hj1:2*j.1+1<4*k),HasDerivAt
          (fun t:ℝ ↦ (b.repr (mfderiv (𝓡 (4*k)) (𝓡 (4*k)) (act (t•dir)) p (b ⟨2*j.1,Nat.lt_of_succ_lt hj1⟩)):Fin (4*k)->ℝ))
          (Pi.single ⟨2*j.1+1,hj1⟩ (weights p j)) 0/\
        HasDerivAt
          (fun t:ℝ ↦ (b.repr (mfderiv (𝓡 (4*k)) (𝓡 (4*k)) (act (t•dir)) p (b ⟨2*j.1+1,hj1⟩)):Fin (4*k)->ℝ))
          (Pi.single ⟨2*j.1,Nat.lt_of_succ_lt hj1⟩ (-(weights p j))) 0
def fq {k:ℕ} {M:ru (4*k)}
    (D:cw k M):ℝ:=
  ∑ p∈D.y5,(∑ j:Fin (2*k),(D.weights p j)^(2*k)) /
    (∏ j:Fin (2*k),D.weights p j)
namespace S1_
structure eN {n} (M:ru n) where
 y3:rx M.Carrier (rE n)->rE n->rE n →L[ℝ] rE n →L[ℝ] rE n
 u8:∀ e∈atlas _ _,ContDiffOn ℝ ∞ (y3 e) e.target
 u9:∀ e∈atlas _ _,∀ d∈atlas _ _,∀ p∈e.source∩d.source,∀ v,(fderiv ℝ (d∘e.symm) (e p)).comp (y3 e (e p) v)=(y3 d (d p) (fderiv ℝ (d∘e.symm) (e p) v)).comp (fderiv ℝ (d∘e.symm) (e p))+fderiv ℝ (fderiv ℝ (d∘e.symm)) (e p) v
def eQ {n} (A:rE n->rE n →L[ℝ] rE n →L[ℝ] rE n) (x u v):=fderiv ℝ A x u v-fderiv ℝ A
 x v u+(A x u).comp (A x v)-(A x v).comp (A x u)
def fj {n} (m:ℕ) (A:rE n->rE n →L[ℝ] rE n →L[ℝ] rE n) (x:rE n) (v: Fin (2*m)->rE n):ℝ:=((2:ℝ)^m)⁻¹*∑ σ:Equiv.Perm _,σ.sign.1*LinearMap.trace ℝ
 _ (List.ofFn fun j:Fin m=>(eQ A x (v (σ ⟨2*j.1,(Nat.mul_lt_mul_left zero_lt_two).2 j.2⟩)) (v (σ ⟨2*j.1+1,Nat.mul_le_mul_left 2 j.2⟩))).toLinearMap).prod
structure eY {n} (M:ru n) where
 len:ℕ
 chart:Fin len->rx M.Carrier (rE n)
 y2:∀ i,chart i∈atlas _ _
 vG:Fin len->ℝ
 z8:∀ i,vG i=1\/vG i= -1
 vW:Fin len->M.Carrier->ℝ
 z5:∀ i,ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (vW i)
 z6:∀ i p,0≤vW i p
 z1:∀ i,tsupport (vW i)⊆(chart i).source
 z9:∀ p,∑ i,vW i p=1
 z7:∀ i,∀ p∈tsupport (vW i),∀ h:TangentSpace (𝓡 n) p ≃ₗ[ℝ] rE n,h.toLinearMap=(mfderiv (𝓡 n) (𝓡 n) (chart i) p).toLinearMap->(vG i=1/\Orientation.map (Fin n) h (M.orient p)=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)\/(vG i= -1/\Orientation.map (Fin n) h (M.orient p)= -(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
def ez (k) (M:ru (4*k)) (P:eY M)
 (c:eN M):=∑ i,P.vG i*∫ x in (P.chart i).target,P.vW i ((P.chart i).symm x)*
 fj (2*k) (c.y3 (P.chart i)) x fun j=>EuclideanSpace.single (Fin.cast (rW 2 2 k).symm j) 1
def fy (k) (M:ru (4*k)):=@dite _ (Nonempty (eY M)/\Nonempty (eN M)) (Classical.dec _) (fun h=>(-1)^k/(2*(2* Real.pi)^(2*k))*ez k M h.1.some h.2.some) fun _=>0
def Gr (n:ℕ):Type:=Finset (Fin n)->ℝ
section
open scoped Topology
open Equiv Function Set Filter ContinuousLinearMap Finset MeasureTheory
abbrev Euc (n):=rE n
abbrev pZ (n):=Euc n →L[ℝ] Euc n
abbrev qw (n):=Euc n->Euc n →L[ℝ] pZ n
abbrev MG (n):=Matrix (Fin n) (Fin n) (Gr n)
abbrev MR (n):=Matrix (Fin n) (Fin n) ℝ
abbrev t5 (X Y:Type) [rz X] [rz Y]:=rx X Y
abbrev t6 (n):=Finset (Fin n)
abbrev t7 (m n):=Euc m →L[ℝ] Euc n
abbrev eP {n} (i:Fin n):=EuclideanSpace.proj (𝕜:=ℝ) i
abbrev sB (n):=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis
abbrev sO (n):=(sB n).orientation
lemma kV {n} (i):sB n i=EuclideanSpace.single i 1:=by simp[sB]
lemma ka {n} (i:Fin n) (j):sB n i j=if j=i then 1 else 0:=by
 simp[kV,PiLp.single_apply,ty]
lemma cS {E F} [rD E] [rS E] [rD F] [rS F] {f:E->ℝ} {g:E->F} {x} {r} (hf:ContDiffAt ℝ r f x) (hg:ContDiffAt ℝ r g x):ContDiffAt ℝ r (fun y=>f y•g y) x:=hf.smul hg
lemma c_a {E F} [rD E] [rS E] [rD F] [rS F] {f g:E->F} {x} {r} (u:ContDiffAt ℝ r f x) (v:ContDiffAt ℝ r g x):ContDiffAt ℝ r (fun y=>f y+g y) x:=u.add v
lemma r_1 {V:Type*} [AddCommGroup V] [Module ℝ V] (x:Module.Ray ℝ V): - -x=x:=by induction x using Module.Ray.ind;exact(ray_eq_iff _ _).2 (.inr<|.inr ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩)
lemma r_9 {V:Type*} [AddCommGroup V] [Module ℝ V] {c:ℝ} (hc:c= -1) (v:V) (h:c•v≠0) (m:v≠0):rayOfNeZero ℝ (c•v) h = -rayOfNeZero ℝ v m:=by subst hc;exact(ray_eq_iff _ _).2 (.inr<|.inr ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩)
lemma c_d {E F} [rD E] [rS E] [rD F] [rS F] {f:E->F} {f':E →L[ℝ] F} {g:ℝ->E} {g' t} (u:HasFDerivAt f f' (g t)) (v:HasDerivAt g g' t):HasDerivAt (fun s=>f (g s)) (f' g') t:=u.comp_hasDerivAt t v
lemma c_n {E F} [rD E] [rS E] [rD F] [rS F] (L:E →L[ℝ] F) {x}:ContinuousAt L x:=L.continuous.continuousAt
lemma c_t {X E F} [rz X] [rD E] [rS E] [rD F] [rS F] {f:X->E →L[ℝ] F} {g:X->E} {x} (u:ContinuousAt f x) (v:ContinuousAt g x):ContinuousAt (fun y=>f y (g y)) x:=u.clm_apply v
lemma lT {a:ℕ}:(a:WithTop ℕ∞)≤∞:=WithTop.coe_le_coe.2 le_top
lemma iN:(∞:WithTop ℕ∞)≠0:=by simp
lemma iC {n} {F:Type*} [rD F] [rS F] (L:Euc n →L[ℝ] F)
 (v):L v=∑ i,v i•L (sB n i):=by simpa using rQ L ((sB _).sum_repr v).symm
variable {w1E w1F w1G:Type*} [rD w1E] [rS w1E] [rD w1F]
 [rS w1F] [rD w1G] [rS w1G]
abbrev w1_c:=ContDiffAt (E:=w1E) (F:=w1F) ℝ ∞
abbrev w1_d:=DifferentiableAt (E:=w1E) (F:=w1F) ℝ
abbrev w1_f:=fderiv (E:=w1E) (F:=w1F) ℝ
abbrev qf:=@Finset.mem_powerset
abbrev qT:=@Matrix.mul_apply
abbrev qa:=@Matrix.mul_assoc
abbrev qE:=@sum_add_distrib
abbrev ok:=@smul_mul_assoc
abbrev t8:=@mul_smul_comm
abbrev w1_g:=@sum_congr
abbrev t9:=@congrArg
abbrev w1_M:=@smul_smul
abbrev w1_R:=@sum_eq_single
abbrev ph:=@Matrix.add_apply
abbrev p3:=@LinearMap.toContinuousLinearMap
lemma mc {m:ℕ} {f:w1E->w1F} {x} (h:w1_c f x):∀ᶠ y in 𝓝 x,ContDiffAt ℝ m f y:=(h.of_le lT).eventually (by simp)
lemma i8 {f:w1E->w1F} {x} (h:w1_c f x) (u v):w1_f (w1_f f) x u v=w1_f (w1_f f) x
 v u:=((h.of_le lT:ContDiffAt ℝ 2 _ _).isSymmSndFDerivAt (by simp)).eq u v
lemma i7 (T:w1F →L[ℝ] w1G) {f:w1E->w1F} {x} (h:w1_d f x) (v):w1_f (fun y=>T (f y)) x v=T (w1_f f x v):=t9 (· v) (T.hasFDerivAt.comp x h.hasFDerivAt).fderiv
lemma nD {f:w1E->w1F →L[ℝ] w1G} {x} (h:w1_d f x) (u v):w1_f (fun y=>f y u) x v=w1_f
 f x v u:=i7 (apply ℝ w1G u) h v
lemma pO {f:w1E->w1F} {x} (h:w1_c f x):w1_d f x:=h.differentiableAt iN
lemma n4 {x:w1E} {a:w1F}:w1_d (fun _=>a) x:=by simp
lemma o8 {r} {x:w1E} {a:w1F}:ContDiffAt ℝ r (fun _=>a) x:=th
lemma w1_l {r} (T:w1F →L[ℝ] w1G) {f:w1E->w1F} {x} (h:ContDiffAt ℝ r f x):ContDiffAt ℝ
 r (fun y=>T (f y)) x:=T.contDiff.comp_contDiffAt x h
lemma gB {n} {L:pZ n} (h:L.toLinearMap.det≠0):Bijective L:=(Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h.isUnit)
lemma iD {n} {L:pZ n} (h:Bijective L):L.toLinearMap.det≠0:=(LinearEquiv.ofBijective _ h).isUnit_det'.ne_zero
lemma gx {n} {L:pZ n} (h:Bijective L):∀ᶠ T:pZ n in 𝓝 L,Bijective T:=(continuous_det.continuousAt.eventually_ne (iD h)).mono fun _=>gB
lemma iQ {n} {L:pZ n} (h:Bijective L):L.inverse.comp L=.id ℝ _/\L.comp
 L.inverse=.id ℝ _:=let e:=(LinearEquiv.ofBijective _ h).toContinuousLinearEquiv;by
 simp[show L=e from rfl,inverse_equiv]
lemma il {n} {L:pZ n} (h:Bijective L):w1_c (inverse:pZ n->pZ n) L:=_root_.contDiffAt_map_inverse (LinearEquiv.ofBijective _ h).toContinuousLinearEquiv
def rn {n} (L:pZ n):MR n:=fun i j=>L (sB n j) i
lemma gZ {n} (L:pZ n):rn L=LinearMap.toMatrix (sB n) (sB n) L:=by
 ext;simp[rn,LinearMap.toMatrix_apply,sB]
lemma go {n} (A:pZ n) (B):rn (A.comp B)=rn A*rn B:=by
 simp[gZ,<-LinearMap.toMatrix_comp]
instance iNGr {n}:rD (Gr n):=Pi.normedAddCommGroup
instance iSGr {n}:NormedSpace ℝ (Gr n):=Pi.normedSpace
instance iCGr {n}:CompleteSpace (Gr n):=Pi.complete _
instance iFGr {n}:rH ℝ (Gr n):=Module.Finite.pi
def eS {n} (t:t6 n):Gr n:=Pi.single t 1
lemma w1_s {n} (c) (a:Gr n) (u):(c•a) u=c*a u:=rfl
lemma w1_u {n} {ι : Type*} (t:Finset ι) (f : ι->Gr n) (u):(∑ i∈t,f i) u=∑ i∈t,f i u:=sum_apply ..
lemma w1_e {n} (t u:t6 n):eS t u=if u=t then 1 else 0:=Pi.single_apply ..
abbrev w1_r {n} (s:t6 n):Gr n →L[ℝ] ℝ:=proj s
def gS {n} (s t:t6 n):=if Disjoint s t then (-1:ℝ)^((s×ˢt).filter fun p=>p.2<p.1).card else 0
lemma lK {n} {s t u:t6 n} (h:Disjoint s t):gS (s∪t) u=gS s u*gS t u:=by
 by_cases a:Disjoint s u<;>by_cases b:Disjoint t u<;>simp[gS,a,b,union_product,filter_union,r7,card_union_of_disjoint (disjoint_filter_filter <|disjoint_product.2 <|Or.inl h)]
lemma kF {n} {s t u:t6 n} (h:Disjoint t u):gS s (t∪u)=gS s t*gS s u:=by
 by_cases a:Disjoint s t<;>by_cases b:Disjoint s u<;>simp[gS,a,b,product_union,filter_union,r7,card_union_of_disjoint (disjoint_filter_filter <|disjoint_product.2 <|Or.inr h)]
lemma qg {n} (s t:t6 n):gS t s=(-1)^(s.card*t.card)*gS s t:=by
 by_cases h:Disjoint s t;swap;· simp[gS,h,disjoint_comm]
 rw[gS,gS,if_pos h,if_pos h.symm,show((t×ˢs).filter _).card=((s×ˢt).filter fun p=>¬p.2<p.1).card from card_bij' (fun p _=>p.swap) (fun p _=>p.swap) (fun _ m=>by
  simp only[mem_filter,mem_product]at m⊢;exact⟨m.1.symm,asymm m.2⟩) (fun _ m=>by
  simp only[mem_filter,mem_product,not_lt]at m⊢;exact⟨m.1.symm,m.2.lt_of_ne fun e=>Finset.disjoint_left.1 h (e▸m.1.1) m.1.2⟩) (fun _ _=>rfl) fun _ _=>rfl,<-card_product,<-card_filter_add_card_filter_not (s:=s×ˢt) fun p=>p.2<p.1,r7,mul_right_comm,<-mul_pow];simp
lemma w1_F {n} {i:Fin n} {s} (h:i∉s):gS {i} s=(-1)^(s.filter (· < i)).card:=by
 simp[gS,h,filter_map]
lemma oQ {n} {j:Fin n} {s} (h:j∉s):gS {j} s*gS {j} s=1:=by simp[gS,h,<-mul_pow]
instance i1Gr {n}:One (Gr n):=⟨eS ∅⟩
instance iMGr {n}:Mul (Gr n):=⟨fun a b u=>∑ s∈u.powerset,gS s (u\s)*a s*b (u\s)⟩
lemma w1_x {n} (a:Gr n) (b u):(a*b) u=∑ s∈u.powerset,gS s (u\s)*a s*b (u\s):=rfl
lemma p' {n} (u:t6 n):(1:Gr n) u=if u=∅ then 1 else 0:=w1_e ..
instance iRGr {n}:Ring (Gr n):={Pi.addCommGroup,i1Gr,iMGr with
 one_mul:=fun _=>rV fun _=>by simp[w1_x,p',gS],mul_one:=fun _=>rV fun u=>by
  rw[w1_x,w1_R u (fun _ m h=>by
   simp[p',sdiff_eq_empty_iff_subset,mt (Finset.Subset.antisymm (qf.1 m)) h]) (by simp)]
  simp[gS,p'],zero_mul:=fun _=>rV fun _=>by change ∑ _∈_,_*0*_=(0:ℝ);simp,mul_zero:=fun _=>rV fun _=>sQ fun _ _=>sl _,left_distrib:=fun _ _ _=>rV fun _=>(w1_g rfl fun _ _=>r2 ..).trans qE,right_distrib:=fun a b _=>rV fun _=>(w1_g rfl fun s _=>by change _*(a s+b s)*_=_;ring).trans
  qE,mul_assoc:=fun _ _ _=>rV fun u=>by
  simp only[w1_x,sI,sH,sum_sigma'];refine sum_nbij' (fun p=>⟨p.2,p.1\p.2⟩) (fun q=>⟨q.1∪q.2,q.1⟩) ?_ ?_ ?_ ?_ ?_<;>rintro⟨a,b⟩ m<;>simp only[mem_sigma,qf]at m⊢;exacts[⟨m.2.trans m.1,sdiff_le_sdiff_right m.1⟩,⟨union_subset m.1 (m.2.trans sdiff_subset),Finset.subset_union_left⟩,by simp[union_sdiff_of_subset m.2],by simp[union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right m.2)],by
   rw[show(u\b)\(a\b)=u\a by ext z;have:=@m.2 z;simp only[Finset.mem_sdiff];tauto,<-Finset.sdiff_union_sdiff_cancel m.1 m.2,Finset.union_comm,kF
     (disjoint_sdiff_self_right.mono_left sdiff_subset),show gS a (u\a)=gS b _*gS (a\b) _ by
     nth_rw 1[<-union_sdiff_of_subset m.2];exact lK disjoint_sdiff_self_right];ring]}
instance iGGr {n}:IsTopologicalAddGroup (Gr n):=Pi.topologicalAddGroup
instance iTGr {n}:IsScalarTower ℝ (Gr n) (Gr n):=⟨fun _ _ _=>rV fun _=>by
 simp[w1_x,w1_s,sH,rW,tT]⟩
instance iKGr {n}:SMulCommClass ℝ (Gr n) (Gr n):=⟨fun _ _ _=>rV fun _=>by
 simp[w1_x,w1_s,sH,tT]⟩
def w1_b {n}:Gr n →L[ℝ] Gr n →L[ℝ] Gr n:=p3 ⟨⟨fun a=>p3 ⟨⟨(a*·),r2 a⟩,fun c=>t8 c a⟩,fun a b=>DFunLike.ext _ _ (r3 a b)⟩,fun r a=>DFunLike.ext _ _ (ok r a)⟩
lemma w1_n {n} {f g:w1E->Gr n} {x} (h:w1_d f x) (k:w1_d g x):w1_d (fun y=>f y*g y)
 x:=(w1_b.differentiableAt.comp x h).clm_apply k
instance iUGr {n}:ContinuousMul (Gr n):=⟨show Continuous fun p:Gr n×Gr n=>fun u=>∑ s∈u.powerset,gS s (u\s)*p.1 s*p.2 (u\s) by fun_prop⟩
def gC {n} (c:ℝ):Gr n:=c•1
def gCL (n):=(1:ℝ →L[ℝ] ℝ).smulRight (1:Gr n)
def e1 {n} (i:Fin n):=eS {i}
def qz {n} (a:Gr n):Gr n:=fun s=>(-1)^s.card*a s
def q4 {n} (a:Gr n):=a univ
def IsP {n} (b) (a:Gr n):=∀ s,s.card.bodd≠b->a s=0
abbrev qY {n}:=@IsP n false
abbrev q9 {n}:=@IsP n true
def nA {n} (d) (a:Gr n):=∀ s,s.card≠d->a s=0
lemma qG (k:ℕ):(-1:ℝ)^k=if k.bodd then -1 else 1:=k.rec rfl fun k h=>by cases e:k.bodd<;>simp[r5,h,Nat.bodd_succ,e]
lemma iv {n} (c) (a:Gr n):gC c*a=c•a:=by simp[gC]
lemma iL {n} (a:Gr n) (c):a*gC c=c•a:=by simp[gC]
lemma w1_k {n} {a b:Gr n} {c:ℝ} (h:∀ s t,a s≠0->b t≠0->(-1)^(s.card*t.card) = c):a*b=c•(b*a):=rV fun u=>by
 have d s (m:s∈u.powerset):=Finset.sdiff_sdiff_eq_self (qf.1 m);simp only[w1_x,w1_s,sH]
 refine sum_nbij' (u\·) (u\·) (by simp) (by simp) d d fun s m=>?_;by_cases p:a s=0<;>by_cases q:b
  (u\s)=0<;>simp only[d s m,p,q,sl,ss]
 rw[qg _ s,rX _ s.card,h _ _ p q];ring
lemma gO {n} {a:Gr n} (h:qY a) (b):a*b=b*a:=by
 simpa using w1_k (c:=1) fun s _ p _=>by simp[qG,Nat.bodd_mul,by_contra (p <|h _ ·)]
lemma gP {n} {a b:Gr n} (h:q9 a) (k:q9 b):a*b= -(b*a):=by
 simpa using w1_k (c:=-1) fun s t p q=>by
  simp[qG,Nat.bodd_mul,by_contra (p <|h _ ·),by_contra (q <|k _ ·)]
lemma lB {n b} {a:Gr n} (h:IsP b a):qz a=(if b then -1 else 1:ℝ)•a:=rV fun
 s=>by by_cases c:s.card.bodd=b<;>simp[qz,w1_s,qG,c,h s]
lemma jm {n b c} {a d:Gr n} (h:IsP b a) (k:IsP c d):IsP (xor b c) (a*d):=fun u
 g=>sQ fun s m=>by
 by_cases p:a s=0<;>[simp[p];simp[k _ fun e=>g <|by
  rw[<-card_sdiff_add_card_eq_card (qf.1 m),Nat.bodd_add,e,by_contra (p <|h _ ·),Bool.xor_comm]]]
lemma lP {n}:qY (1:Gr n):=fun s h=>(p' s).trans (if_neg fun e=>h (by simp[e]))
lemma rh {n} (i:Fin n):q9 (e1 i):=fun _ h=>(w1_e ..).trans (if_neg fun e=>h (by
 simp[e]))
lemma kk {n b} {ι : Type*} (t:Finset ι) {f : ι->Gr n} (h:∀ i∈t,IsP b (f i)):IsP b
 (∑ i∈t,f i):=fun s g=>(w1_u ..).trans (sQ fun i m=>h i m s g)
lemma lp {n} (i:Fin n) (a u):(e1 i*a) u=if i∈u then gS {i} (u.erase i)*a (u.erase i)
 else 0:=by
 rw[w1_x];split_ifs with m<;>[simp[e1,w1_e,m,sdiff_singleton_eq_erase];exact sQ fun s k=>by simp[e1,w1_e,show s≠{i} from(m <|qf.1 k <|·▸mem_singleton_self i)]]
lemma nl {n} (i:Fin n) (t):e1 i*eS t=gS {i} t•eS (insert i t):=rV fun u=>by
 rw[lp,w1_s,w1_e,w1_e];by_cases m:i∈t<;>[simpa[gS,m] using fun _ (e:u.erase i=t)=>notMem_erase i u (e▸m);by_cases k:i∈u<;>by_cases e:u=insert i t<;>simp[k,e,m,show u≠_->_->u.erase i≠t from fun a b c=>a (c▸(insert_erase b).symm)]]
lemma w1_8 {n} {i:Fin n} {s} (h:i∉s):eS (insert i s)=gS {i} s•(e1 i*eS s):=by
 rw[nl,w1_M,oQ h,s3]
def w1_p {k m} (v:Fin k->Gr m) (s:t6 k):Gr m:=(List.ofFn fun i=>if i∈s
 then v i else 1).prod
lemma w1_i {m k}:∀ v:Fin k->Gr m,(∀ i,q9 (v i))->∀ i s,v i*w1_p v s=gS {i} s•w1_p v (insert i s):=k.rec (fun _ _ i=>i.elim0) fun _ ih v o i s=>by
 simp only[w1_p,List.ofFn_succ,List.prod_cons];exact Fin.cases (by
  by_cases c:0∈s<;>[rw[if_pos c,<-rW,show v 0*v 0=0 from rV fun u=>self_eq_neg.1 (rU (gP (o 0) (o 0)) u),ss,gS,if_neg (by simp[c]),s4];simp[c,w1_F c,Fin.succ_ne_zero]]) (fun i=>by
  set u:=if 0∈s then v 0 else 1;have g:=ih (v∘Fin.succ) (fun j=>o j.succ) i (univ.filter (Fin.succ ·∈s));simp only[w1_p,mem_filter,tD,tz,Function.comp_apply]at g;simp
   only[Finset.mem_insert,i.succ_ne_zero.symm,false_or];rw[<-rW,show v i.succ*u=(if 0∈s then
   -1 else 1:ℝ)•(u*v i.succ) by dsimp[u];split_ifs<;>simp[gP (o _) (o 0)],ok,rW,g,t8,w1_M];refine congrArg₂ _ ?_ (t9 (u*·) (by simp));by_cases c:i.succ∈s;· simp[gS,c]
  rw[w1_F c,w1_F (by simp[c]),filter_filter,show s.filter _=univ.filter fun x=>x∈s/\x<Fin.succ i by
   ext;simp,Fin.univ_succ,filter_cons];by_cases z:0∈s<;>simp[z,Fin.succ_pos,filter_map,pow_succ']) i
lemma oy {n} (a:Gr n):a=∑ s,a s•eS s:=rV fun u=>by
 simpa[w1_u,w1_s,w1_e,mul_ite] using(Fintype.sum_ite_eq u a).symm
lemma pp {m n} (T U:Gr n →L[ℝ] Gr m) (h:T 1=U 1) (k:∀ i x,T x=U x->T (e1 i * x)=U (e1 i*x)) (a):T a=U a:=by
 have f s:T (eS s)=U (eS s):=s.induction h fun _ _ r g=>by rw[w1_8 r,map_smul,map_smul,k _ _ g]
 rw[oy a];simp[map_sum,map_smul,f]
lemma w1_1 {n a b} {x y:Gr n} (h:nA a x) (k:nA b y):nA (a+b) (x*y):=fun u
 g=>sQ fun s m=>by
 by_cases c:x s=0<;>[simp[c];simp[k _ fun e=>g (by
  rw[<-card_sdiff_add_card_eq_card (qf.1 m),e,by_contra (c <|h _ ·),rY])]]
lemma rj {n} (f:(Fin n->Fin n)->ℝ):(∑ g,f g*q4 (List.ofFn (e1∘g)).prod)=∑ σ:Perm
 (Fin n),σ.sign.1*f σ:=by
 have p {k}:∀ g:Fin k->Fin n,(List.ofFn (e1∘g)).prod=(∏ i,gS {g i} ((Finset.Ioi i).image g))•eS
  (univ.image g):=k.rec (fun _=>by simp;rfl) fun k h g=>by
  rw[List.ofFn_succ,List.prod_cons,show(fun i:Fin k=>(e1∘g) i.succ)=e1∘g∘Fin.succ from rfl,h,t8,Function.comp_apply,nl,w1_M,rX,Fin.prod_univ_succ];simp only[<-Finset.image_image,<-Finset.image_insert];refine congrArg₂ _ (congrArg₂ _ ?_ <|prod_congr rfl fun _ _=>?_) ?_<;>exact
   t9 _ (t9 _ <|Finset.ext <|Fin.cases (by simp) (by simp))
 simp only[q4,p,w1_s,w1_e,mul_ite,sf,sl];rw[<-sum_subset (Finset.subset_univ (univ.map ⟨(⇑·:Perm _->_),DFunLike.coe_injective⟩)) fun g _ k=>if_neg fun e=>k (mem_map.2 ⟨ofBijective g <|Finite.surjective_iff_bijective.1 fun z=>by
  simpa using Finset.ext_iff.1 e z,by simp,rfl⟩),sum_map];refine w1_g rfl fun σ _=>?_;dsimp
 rw[if_pos (by ext;simp),rX,σ.sign_eq_prod_prod_Ioi];push_cast;exact t9 (·*_) (prod_congr rfl fun i _=>by
  rw[w1_F (by simp),filter_image,card_image_of_injective _ σ.injective,<-prod_const,prod_filter]
  exact prod_congr rfl fun _ m=>by
   obtain l|l:=lt_or_gt_of_ne (σ.injective.ne (Finset.mem_Ioi.1 m).ne)<;>simp[l,asymm l])
def iG {n} (v:Euc n) (a:Gr n):Gr n:=∑ j,v j•fun s=>if j∈s then 0 else gS
 {j} s*a (insert j s)
lemma w1_T {n} (v:Euc n) (a s):iG v a s=∑ j,v j*if j∈s then 0 else gS {j} s*a (insert j s):=sum_apply ..
def iGL {n} (v:Euc n):Gr n →L[ℝ] Gr n:=p3 ⟨⟨iG v,fun a b=>rV fun s=>by
 change _=iG v a s+iG v b s;simp only[w1_T,<-qE];refine w1_g rfl fun _ _=>?_;split_ifs;exacts[by
  ring,by change _*(_*(a _+b _))=_;ring]⟩,fun _ _=>rV fun _=>by
 simp[w1_T,w1_s,mul_ite,sH,tT]⟩
lemma w1_N {n} (v:Euc n) (c:ℝ) (a):iG v (c•a)=c•iG v a:=map_smul (iGL v) ..
lemma i' {n} (v:Euc n) (a):q4 (iG v a)=0:=by simp[q4,w1_T]
lemma kj {n} (v:Euc n) (c):iG v (gC c)=0:=rV fun _=>(w1_T ..).trans (sQ fun _ _=>by split_ifs<;>simp[gC,w1_s,p'])
lemma jA {n} (v:Euc n) (i):iG v (e1 i)=gC (v i):=rV fun s=>by
 simp only[w1_T,e1,w1_e,gC,w1_s,p'];rcases eq_empty_or_nonempty s with rfl|h;· simp[gS]
 simp only[h.ne_empty,if_false,sl];exact sQ fun j _=>by
  split_ifs with k e<;>[simp;simpa[k,h.ne_empty] using t9 Finset.card e;simp]
lemma jb {n} (v:Euc n) (a b):iG v (a*b)=iG v a*b+qz a*iG v b:=by
 have f i x:iG v (e1 i*x)=gC (v i)*x-e1 i*iG v x:=eq_sub_iff_add_eq.2 <|rV fun s=>by
  rw[iv];change iG v _ s+(e1 i*_) s=v i*x s;simp only[w1_T,lp];split_ifs with p
  · rw[sH,<-qE,w1_R i (fun j _ e=>by
     by_cases r:j∈s;· simp[r,e]
     simp only[r,mem_insert_of_mem p,mem_erase,and_false,if_true,if_false];set t:=s.erase i
     rw[erase_insert_of_ne e,show gS {j} s=gS {j} {i}*gS {j} t by rw[<-insert_erase p,<-Finset.singleton_union,kF (by simp)],show gS {i} (insert j t)= -gS {j} {i}*gS {i} t by
      rw[<-Finset.singleton_union,kF (by simp[t,r,e]),qg {j}];simp];linear_combination -v j*
      gS {i} t*gS {j} t*x (insert j t)*oQ (notMem_singleton.2 e)) (by simp)];simp only[p,notMem_erase,insert_erase p,if_true,if_false,sl,sh];linear_combination v i*x s*
     oQ (notMem_erase i s)
  · rw[sj,w1_R i (by simp +contextual[p,Ne.symm]) (by simp)];simp[p,<-rW,oQ p]
 have e s:iG v (eS s*b)=iG v (eS s)*b+(-1:ℝ)^s.card•(eS s*iG v b):=s.induction (by
  simp[show eS (∅:t6 n)=1 from rfl,show iG v 1=0 from s3 ℝ (1:Gr n)▸kj v 1]) fun i s r
  g=>by
  rw[w1_8 r,ok,w1_N,w1_N,rW,f,g,f,card_insert_of_notMem r,pow_succ'];simp only[r2,sub_mul,sT,smul_sub,ok,t8,rW,w1_M,sx,r',s6,rX ((-1:ℝ)^_)];abel
 rw[oy (qz a)];nth_rw 1[oy a];nth_rw 2[oy a];simp[qz,sI,ok,show ∀ f:t6 n->_,iG v (∑ s,f s)=∑ s,iG v (f s) from map_sum (iGL v) (s:=univ),w1_N,e,qE,w1_M,rX]
lemma pM {n} (c:Fin n->ℝ):nA 1 (∑ j,c j•e1 j):=fun u h=>(w1_u ..).trans
 (sQ fun j _=>by simp[w1_s,e1,w1_e,show u≠{j} from fun e=>h (by simp[e])])
lemma pN {n} (c:Fin n->ℝ):q9 (∑ j,c j•e1 j):=fun s h=>pM c s (h <|·▸rfl)
def pbG {m n} (L:t7 m n) (a:Gr n):=∑ s,a s•(List.ofFn fun i=>if i∈s then
 ∑ j,L (sB m j) i•e1 j else 1).prod
def pn {m n} (L:t7 m n):Gr n →L[ℝ] Gr m:=p3 ⟨⟨pbG L,fun a b=>by
 change ∑ _,(a _+b _)•_=_;simp[pbG,sY,qE]⟩,fun _ _=>by simp[pbG,w1_s,mul_smul,smul_sum]⟩
lemma w1_6 {m n} (L:t7 m n) (c:ℝ) (a):pbG L (c•a)=c•pbG L a:=map_smul (pn L) ..
lemma w1_7 {m n} {ι : Type*} (L:t7 m n) (t:Finset ι) (f : ι->Gr n):pbG L (∑ i∈t,f i)=∑ i∈t,pbG L (f i):=map_sum (pn L) f t
lemma w1_B {m n} (L:t7 m n) (s):pbG L (eS s)=w1_p (fun i=>∑ j,L (sB m j) i•e1 j) s:=by simp[pbG,w1_e,w1_p]
lemma gL {m n} (L:t7 m n):pbG L 1=1:=(w1_B L ∅).trans (by simp[w1_p])
lemma iS {m n} (L:t7 m n) (c):pbG L (gC c)=gC c:=by rw[gC,w1_6,gL];rfl
lemma i2 {m n} (L:t7 m n) (i):pbG L (e1 i)=∑ j,L (sB m j) i•e1 j:=(w1_B L {i}).trans (by simpa[w1_p,gS] using(w1_i _ (fun j=>pN fun k=>L (sB m k) j) i ∅).symm)
lemma w1_j {m n} (L:t7 m n) (a):pbG L a=∑ s,a s•pbG L (eS s):=by simp_rw[w1_B];rfl
lemma gN {m n} (L:t7 m n) (a b):pbG L (a*b)=pbG L a*pbG L b:=by
 have k i x:pbG L (e1 i*x)=pbG L (e1 i)*pbG L x:=by
  nth_rw 1[oy x];rw[sH,w1_7,w1_j L x,sH];exact w1_g rfl fun _ _=>by rw[t8,w1_6,nl,w1_6,w1_B,t8,i2,w1_B,w1_i _ fun a=>pN fun j=>L (sB m j) a]
 exact pp ((pn L).comp (w1_b.flip b)) ((w1_b.flip (pbG L b)).comp (pn L)) (by
  change pbG L (1*b)=pbG L 1*_;simp[gL]) (fun i x g=>by
  change pbG L (_*b)=pbG L _*_ at g⊢;rw[rW,k,g,k,rW]) a
lemma w1_z {m n} (L:t7 m n) (v i):∑ j,L (sB m j) i*v j=L v i:=by
 simpa[rX] using(t9 (eP i) (iC L v)).symm
lemma it {n} (a):pbG (.id ℝ (Euc n)) a=a:=pp (pn _) (.id ℝ _) (gL _) (fun i x g=>by dsimp[pn]at g⊢;simp[gN,g,i2]) a
lemma w1_2 {m n} (L:t7 m n) (s):nA s.card (pbG L (eS s)):=s.induction (by
 rw[show eS ∅=1 from rfl,gL];exact fun u g=>(p' u).trans (if_neg fun e=>g (by simp[e])))
 fun i s r h=>by
 rw[w1_8 r,w1_6,gN,i2,card_insert_of_notMem r,rY];exact fun u g=>r_2 _ (w1_1 (pM _) h u g)
lemma gE {n} (L:pZ n) (a):q4 (pbG L a)=L.toLinearMap.det*q4 a:=by
 have f k:∀ u:Fin k->Fin n->ℝ,(List.ofFn fun i=>∑ j,u i j•e1 j).prod=∑ g:Fin k->Fin n,(∏ i,u i (g i))•(List.ofFn (e1∘g)).prod:=k.rec (fun _=>by simp) fun _ h u=>by
  simp only[List.ofFn_succ,List.prod_cons,h,sI,sH,ok,t8,smul_sum,w1_M];rw[sum_comm,<-Fintype.sum_prod_type'];exact Fintype.sum_equiv (Fin.consEquiv fun _=>Fin n) _ _ fun⟨_,_⟩=>by
   simp[Fin.consEquiv,Fin.prod_univ_succ,comp_def,rX]
 rw[w1_j,q4,w1_u,w1_R Finset.univ (fun s _ h=>by
  simp[w1_s,w1_2 L s _ (Finset.card_lt_card (ssubset_univ_iff.2 h)).ne']) (by simp)];simp only[w1_s,w1_B,w1_p,tD,if_true,q4,rX (a _)];congr 1;rw[f,w1_u];simp_rw[w1_s];exact(rj _).trans (by
   rw[<-LinearMap.det_toMatrix (sB n),<-gZ,<-Matrix.det_transpose,Matrix.det_apply'];rfl)
lemma gV {m n} (L:t7 m n) (a):pbG L a ∅=a ∅:=by
 rw[w1_j,w1_u,w1_R ∅ (fun s _ h=>by simp[w1_s,w1_2 L s ∅ fun e=>h (card_eq_zero.1 e.symm)]) (by simp)];simp[w1_s,show eS ∅=1 from rfl,gL,p']
lemma ja {l m n r} {L:Euc l->t7 m n} {f:Euc l->Gr n} {x}
 (h:ContDiffAt ℝ r L x) (k:ContDiffAt ℝ r f x):ContDiffAt ℝ r (fun y=>pbG (L y) (f y)) x:=.sum fun s _=>(w1_l (w1_r s) k).smul (by
  simp_rw[List.ofFn_eq_map];exact List.rec o8 (fun i _ g=>by
   simp only[List.map_cons,List.prod_cons];refine(w1_l w1_b ?_).clm_apply g;split_ifs;exacts[.sum fun _ _=>(w1_l (eP i) (h.clm_apply o8)).smul_const _,o8]) (List.finRange n))
lemma lO {m n} (L:t7 m n) (v a):iG v (pbG L a)=pbG L (iG (L v) a):=pp ((iGL v).comp (pn L)) ((pn L).comp (iGL (L v))) (by
 change iG v (pbG L 1)=pbG L (iG _ 1);rw[<-s3 ℝ (1:Gr n),<-gC,iS,kj,kj];exact
  (map_zero (pn L)).symm) (fun i x g=>by
 change iG v (pbG L _)=pbG L (iG _ _) at g⊢;have o:q9 (pbG L (e1 i)):=i2 L i▸pN _;simp
  only[gN,jb,jA,lB (rh i),lB o,if_true,neg_one_smul,sx,<-sub_eq_add_neg,show ∀ y z,pbG L (y-z)=pbG L y-pbG L z from map_sub (pn L),iS,g];congr 2;rw[i2]
 exact(show _=∑ _,iG v _ from map_sum (iGL v) ..).trans (by simp only[w1_N,jA,gC,w1_M,<-sum_smul,w1_z])) a
def dG {n} (f:Euc n->Gr n) (x):=∑ j,e1 j*fderiv ℝ f x (sB n j)
lemma js {n} {f:Euc n->Gr n} {x} (h:w1_c f x):w1_c (dG f) x:=.sum fun _ _=>(w1_l w1_b o8).clm_apply ((h.fderiv_right (by simp)).clm_apply o8)
lemma i3 {n} {f:Euc n->Gr n} {x} (h:w1_d f x):q4 (dG f x)=∑ j,(-1)^j.1*w1_f (f ·
 (univ.erase j)) x (sB n j):=by
 simp only[q4,dG,w1_u,lp,tD,if_true];exact w1_g rfl fun j _=>by
  rw[w1_F (notMem_erase j _),show(univ.erase j).filter _=Finset.Iio j by
   ext;simp +contextual[ne_of_lt],Fin.card_Iio];exact t9 _ (i7 (w1_r _) h _).symm
lemma mo {n} {f:Euc n->ℝ} {x} (h:w1_d f x):dG (gC∘f) x=∑ j,fderiv ℝ f x (sB n j)•e1
 j:=w1_g rfl fun _ _=>(t9 _ (i7 (gCL n) h _)).trans (iL ..)
lemma iV {n} {f g:Euc n->Gr n} {x} (h:w1_d f x) (k:w1_d g x):dG (fun y=>f y+g y) x=dG f x+dG g x:=by
 have d:fderiv ℝ (fun y=>f y+g y) x=_:=(h.hasFDerivAt.add k.hasFDerivAt).fderiv;simp[dG,d,r2,qE];rfl
lemma iy {n} {f g:Euc n->Gr n} {x} (h:w1_d f x) (k:w1_d g x):dG (fun y=>f y-g y) x=dG f x-dG g x:=by
 have d:fderiv ℝ (fun y=>f y-g y) x=_:=(h.hasFDerivAt.sub k.hasFDerivAt).fderiv;simp[dG,d,r4];rfl
lemma i4 {n} {ι : Type*} (t:Finset ι) {f : ι->Euc n->Gr n} {x}:
 (∀ i∈t,DifferentiableAt ℝ (f i) x)->dG (fun y=>∑ i∈t,f i y) x=∑ i∈t,dG (f i) x:=by
 classical
 exact t.induction (fun _=>by simp[dG]) fun i t m g h=>by
  have r j (k:j∈t):=h j (Finset.mem_insert_of_mem k);simp_rw[sum_insert m];rw[iV (h i (mem_insert_self ..)) (.fun_sum r),g r]
lemma iJ {n} {f g:Euc n->Gr n} {x} (h:w1_d f x) (k:w1_d g x):dG (fun y=>f y*g y)
 x=dG f x*g x+qz (f x)*dG g x:=by
 have c j (a:Gr n):e1 j*a=qz a*e1 j:=by
  rw[oy (qz a)];nth_rw 1[oy a];simp only[qz,sH,sI,t8,ok];exact w1_g rfl
   fun s _=>by rw[w1_k (c:=(-1)^s.card) fun t u p q=>by simp[by_contra fun r:t≠{j}=>p (by simp[e1,w1_e,r]),by_contra fun r:u≠s=>q (by simp[w1_e,r])],w1_M,rX]
 simp only[dG,show fderiv ℝ (fun y=>f y*g y) x=_ from ((w1_b.hasFDerivAt.comp x h.hasFDerivAt).clm_apply k.hasFDerivAt).fderiv,sI,sH,<-qE];refine w1_g rfl fun j _=>?_;change e1 j*(_*_+_*_)=_;rw[r2,rY,<-rW,<-rW,c j (f x),rW (qz _)];rfl
lemma w1_E {n} (c):qY (gC (n:=n) c):=fun s h=>r_2 _ (lP s h)
lemma gD {n} {f:Euc n->ℝ} {g:Euc n->Gr n} {x} (h:w1_d f x) (k:w1_d g x):dG
 (fun y=>f y•g y) x=dG (gC∘f) x*g x+f x•dG g x:=by
 simp_rw[<-iv];rw[iJ (f:=fun y=>gC (f y)) ((gCL n).differentiableAt.comp _ h) k,lB (w1_E _)];simp[iv,comp_def]
lemma ri {n} (c:ℝ) {f:Euc n->Gr n} {x} (h:w1_d f x):dG (fun y=>c•f y) x=c•dG f
 x:=by simpa[comp_def,dG] using gD (f:=fun _=>c) n4 h
lemma nj {n} {f:Euc n->Gr n} {x} (h:w1_c f x):dG (dG f) x=0:=by
 have d:=pO (h.fderiv_right (by simp));refine(i4 (f:=fun j y=>e1 j*fderiv ℝ f y (sB n j)) univ fun _ _=>w1_n n4 (d.clm_apply n4)).trans ((show ∀ a:Gr n,a= -a->a=0 from fun _ g=>rV fun _=>self_eq_neg.1 (rU g _)) _ ?_);have E i j:fderiv ℝ (fun y=>e1 j*fderiv ℝ f y (sB n j)) x
  (sB n i)=e1 j*w1_f (w1_f f) x (sB n i) (sB n j):=(i7 (w1_b (e1 j)) (d.clm_apply n4) _).trans
  (t9 _ (nD d ..));simp only[dG,E,<-rW,<-sP];exact
  sum_comm.trans (w1_g rfl fun i _=>w1_g rfl fun j _=>by
   rw[i8 h,gP (rh i) (rh j),sx])
lemma mJ {m n} {φ : Euc m->Euc n} {f:Euc n->Gr n} {x} (h:w1_c φ x) (k:w1_d f (φ x)):dG (fun y=>pbG (w1_f φ y) (f (φ y))) x=pbG (w1_f φ x) (dG f (φ x)):=by
 have p (a:Gr n):=pO (ja (h.fderiv_right (by simp)) (o8 (a:=a)));have z s:dG (fun y=>pbG (w1_f φ y) (eS s)) x=0:=s.induction (by
  change dG (fun _=>pbG _ 1) x=0;simp[gL,dG]) fun i s r g=>by
  have e:dG (fun y=>pbG (w1_f φ y) (e1 i)) x=0:=(w1_g rfl fun j _=>t9 (fun T:_ →L[ℝ] _=>e1 j*T (sB m j)) (EventuallyEq.fderiv_eq ((mc (m:=1) h).mono fun y u=>by
    have d:=u.differentiableAt sy;exact(i2 ..).trans ((w1_g rfl fun _ _=>t9 (·•_) (i7 (eP i) d _).symm).trans (mo (f:=eP i∘φ) ((eP i).differentiableAt.comp _ d)).symm)))).trans (nj (w1_l (gCL m) (w1_l (eP i) h)))
  simp_rw[w1_8 r,w1_6,gN];simp[ri _ (w1_n (p _) (p _)),iJ (p _) (p _),e,g]
 have v:=pO h;have q s:w1_d (fun y=>f (φ y) s) x:=((w1_r s).differentiableAt.comp _ k).comp x v;rw[rV fun y=>w1_j _ (f (φ y)),i4 (f:=fun s y=>f (φ y) s•pbG (w1_f φ y) (eS s)) _ fun s _=>(q s).smul (p _)];simp_rw[fun s=>gD (q s) (p _),z,s5,sj,fun s=>mo (q s),show ∀ s j,fderiv ℝ (fun y=>f (φ y) s) x (sB m j)=fderiv ℝ f (φ x) (fderiv ℝ φ x (sB m j)) s from fun s j=>(i7 (w1_r s) (k.comp x v) _).trans (by rw[w1_f,fderiv_comp x k v];rfl),sI,ok]
 rw[sum_comm];simp_rw[<-t8,<-sH,<-w1_j];refine(w1_g (g:=fun j=>∑ i,fderiv ℝ φ x (sB m j) i•(e1 j*pbG (fderiv ℝ φ x) (fderiv ℝ f (φ x) (sB n i)))) rfl fun j _=>by rw[show fderiv ℝ f (φ x) (fderiv ℝ φ x (sB m j))=_ from iC (fderiv ℝ f (φ x)) _,w1_7];simp only[w1_6,sH,t8];rfl).trans (sum_comm.trans (by
  simp only[dG,w1_f,w1_7,gN,i2,sI,ok]))
def scM {n} (M:MR n):MG n:=fun i j=>gC (M i j)
def pbM {n} (L:pZ n) (M:MG n):MG n:=fun i j=>pbG L (M i j)
def dM {n} (M:Euc n->MG n) (x:Euc n):MG n:=fun i j=>dG (M · i j) x
def aM {n} (A:qw n) (x:Euc n):MG n:=fun i j=>∑ k,A x (sB n k) (sB n j)
 i•e1 k
def omM {n} (A:qw n) (x):=dM (aM A) x+aM A x*aM A x
def cwG {n} (m) (A:qw n) (x):=(omM A x^m).trace
def csG {n} (m) (A B:qw n) (t:ℝ) (x):=((aM B x-aM A x)*omM (fun y=>(1-t)•A y+t•B y) x^(m-1)).trace
lemma mZ {n}:scM (1:MR n)=1:=by ext;simp only[scM,tK,gC];split_ifs<;>simp
lemma gU {n} (A:MR n) (B):scM (A*B)=scM A*scM B:=by
 ext;simp only[scM,qT,iv];simp[gC,sum_smul,w1_M]
lemma ic {n} (L:pZ n) (A B):pbM L (A*B)=pbM L A*pbM L B:=by
 ext;simp[pbM,qT,w1_7,gN]
lemma gX {n} (L:pZ n) (M q):pbM L (M^q)=pbM L M^q:=q.rec (by
 ext;simp only[r6,pbM,tK];split_ifs<;>[exact gL L;exact map_zero (pn L)])
 fun _ g=>by rw[r5,ic,g,r5]
lemma i6 {n b} {A B:Euc n->MG n} {x} (h:∀ i j,w1_d (A · i j) x) (k:∀ i j,w1_d (B · i j) x) (p:∀ i j,IsP b (A x i j)):dM (fun y=>A y*B y) x=dM A x*B x+(if b then -1 else
 1:ℝ)•(A x*dM B x):=Matrix.ext fun i j=>by
 simp only[dM,qT,ph,Matrix.smul_apply];rw[i4 _ fun l _=>w1_n (h i l) (k l j)];simp[iJ (h _ _) (k _ _),lB (p _ _),qE,smul_sum]
lemma jY {n} {A B:MG n} (h:∀ i j,qY (A i j)):(A*B).trace=(B*A).trace:=by
 simp only[Matrix.trace,Matrix.diag,qT];rw[sum_comm];exact w1_g rfl fun _ _=>w1_g rfl fun _ _=>gO (h _ _) _
lemma iZ {n} {A:MG n} (h:∀ i j,qY (A i j)) (q):∀ i j,qY ((A^q) i j):=q.rec
 (fun _ _=>by simp only[r6,tK];split_ifs<;>[exact lP;exact fun _ _=>rfl])
 fun _ g i j=>by rw[r5,qT];exact kk _ fun l _=>jm (g i l) (h l j)
lemma gh {n} {G H:MR n} (h:G*H=1) (k:H*G=1) (A:MG n) (q):
 (scM G*A*scM H)^q=scM G*A^q*scM H:=q.rec (by simp[<-gU,h,mZ]) fun _ g=>by
 rw[r5,g,r5];simp only[qa];rw[<-qa (scM H),<-gU,k,mZ,r']
lemma lX {n} {A:qw n} {x} (h:w1_c A x) (i j):w1_c (aM A · i j) x:=.sum fun _ _=>(w1_l (eP i) ((h.clm_apply o8).clm_apply o8)).smul_const _
lemma w1_A {n} {A:qw n} {x} (h:w1_d A x) (i j):w1_d (aM A · i j) x:=.fun_sum fun _ _=>((eP i).differentiableAt.comp _ ((h.clm_apply n4).clm_apply n4)).smul_const _
lemma i1 {n} {A:qw n} {x} (h:w1_c A x) (i j):w1_c (omM A · i j) x:=(js (lX h i j)).add (.sum (s:=univ) fun l _=>(w1_l w1_b (lX h i l)).clm_apply (lX h l j))
lemma gG {n} {M:Euc n->MG n} {x} (h:∀ i j,w1_c (M · i j) x) (q):∀ i j,w1_c (fun y=>(M y^q) i j) x:=q.rec (fun _ _=>o8) fun _ g i j=>by
 simp only[r5,qT];exact .sum fun l _=>(w1_l w1_b (g i l)).clm_apply (h l j)
lemma io {n m} {A:qw n} {x} (h:w1_c A x):w1_c (cwG m A) x:=.sum (s:=univ) fun i
 _=>gG (i1 h) m i i
lemma ii {n m} {A B:qw n} {x} (h:w1_c A x) (k:w1_c B x) (t):w1_c (csG m A B t)
 x:=.sum (s:=univ) fun i _=>.sum (s:=univ) fun l _=>(w1_l w1_b ((lX k i l).sub (lX h i l))).clm_apply (gG (i1 ((h.const_smul _).add (k.const_smul _))) _ l i)
lemma gM {n} (A:qw n) (x i j):nA 2 (omM A x i j):=fun u h=>by
 change dG _ x u+(∑ l,aM A x i l*aM A x l j) u=0;rw[w1_u,sQ fun l _=>w1_1 (x:=aM A x i l) (y:=aM A x l j) (pM _) (pM _) u h,sj,dG,w1_u];refine sQ fun k _=>?_;rw[lp]
 split_ifs with m<;>[refine r_2 _ ?_;rfl]
 by_cases d:w1_d (aM A · i j) x<;>[exact(i7 (w1_r _) d _).symm.trans (by
  rw[show(fun y=>w1_r (u.erase k) (aM A y i j))=0 from rV fun _=>pM _ _ fun e=>h (by rw[<-card_erase_add_one m,e])];simp);(have z:fderiv ℝ (aM A · i j) x=0:=fderiv_zero_of_not_differentiableAt d;rw[z];rfl)]
lemma pV {n} (A:qw n) (x q i j):qY ((omM A x^q) i j):=iZ (fun a b c h=>gM A x a b c fun e=>h (by rw[e];rfl)) q i j
lemma iO {n} {A:qw n} {x} (h:w1_d A x) (i j):omM A x i j=(2:ℝ)⁻¹•∑ p:Fin n×Fin n,rn (eQ A x (sB n p.1) (sB n p.2)) i j•(e1 p.1*e1 p.2):=by
 let U a b:=w1_f A x (sB n a) (sB n b) (sB n j) i;let V a b:=rn ((A x (sB n a)).comp (A x (sB n b))) i j;let Z a b:=U a b+V a b;have p l:=(h.clm_apply (n4 (a:=sB n l))).clm_apply (n4 (a:=sB n j));have q l:w1_d (fun y=>A y (sB n l) (sB n j) i) x:=(eP i).differentiableAt.comp _ (p l);rw[omM,ph,show dM (aM A) x i j=∑ k,∑ l,U k l•(e1 k*e1 l) from(i4 (f:=fun l y=>A y (sB n l) (sB n j) i•e1 l) _ fun l _=>(q l).smul_const _).trans (sum_comm.trans <|w1_g rfl fun _ _=>w1_g rfl fun l _=>by
   have d:=((q l).hasFDerivAt.smul_const (e1 l)).fderiv
   rw[show fderiv ℝ (fun y=>_•e1 l) x=_ from d,ContinuousLinearMap.smulRight_apply,t8];exact t9 (·•_)
    ((i7 (eP i) (p l) _).trans <|by rw[nD (h.clm_apply n4),nD h];rfl)),show(aM A x*aM A x) i j=∑ k,∑ l,V k l• (e1 k*e1 l) by
   simp_rw[V,go,qT,aM,rn,sI,sH,ok,t8,w1_M,sum_smul];exact sum_comm.trans
    (w1_g rfl fun _ _=>sum_comm),tF,<-qE];simp_rw[<-qE,<-sY,show ∀ a b,rn (eQ A x (sB n a) (sB n b)) i j=Z a b-Z b a from fun a b=>by
   change U a b-U b a+V a b-V b a=U a b+V a b-(U b a+V b a);ring,sub_smul,
  sN,show(∑ a,∑ b,Z b a•(e1 a*e1 b))= -∑ a,∑ b,Z a b•(e1 a*e1 b) from sum_comm.trans
  (by simp_rw[<-sP,<-smul_neg,<-gP (rh _) (rh _)])];rw[sub_neg_eq_add,<-two_smul ℝ,w1_M];norm_num;rfl
lemma j9 {m n} (r:2*m=n) {A:qw n} {x} (h:w1_d A x):q4 (cwG m A x)=
 fj m A x fun j=>EuclideanSpace.single (Fin.cast r j) 1:=by
 subst r;let K a b:=(eQ A x (sB _ a) (sB _ b)).toLinearMap;let T:=LinearMap.toMatrix
  (sB (2*m)) (sB (2*m));have p q:∀ i j,(omM A x^q) i j=((2:ℝ)^q)⁻¹•∑ f:Fin q->_×_,T (List.ofFn fun r=>K (f r).1 (f r).2).prod i j•(List.ofFn fun r=>(e1 (f r).1*e1 (f r).2:Gr _)).prod:=q.rec (fun _ _=>by
  simp[T,tK,Finset.univ_unique]) fun q g i j=>by
  rw[pow_succ',qT,w1_g rfl fun _ _=>by rw[iO h,g,ok,t8,w1_M],<-smul_sum,pow_succ',mul_inv]
  congr 1;simp only[sI,ok];simp only[sH,t8,smul_sum,w1_M];rw[sum_comm,w1_g rfl fun _ _=>sum_comm,<-Fintype.sum_prod_type'];exact Fintype.sum_equiv (Fin.consEquiv fun _:Fin (q+1)=>Fin (2*m)×Fin (2*m)) _ _ fun⟨_,_⟩=>by
   simp[Fin.consEquiv,List.ofFn_succ,T,LinearMap.toMatrix_mul,<-gZ,qT,sum_smul,K]
 have q k:∀ f:Fin (2*k)->Gr (2*m),(List.ofFn fun r:Fin k=>f ⟨2*r.1,by omega⟩*f ⟨2*r.1+1,by
  omega⟩).prod=(List.ofFn f).prod:=k.rec (fun _=>rfl) fun k g f=>by
  rw[List.ofFn_succ,List.prod_cons,rW];exact(t9 (fun z=>f _*(f _*z)) (g (f ·.succ.succ))).trans (by
   change _=(List.ofFn fun t:Fin (2*k+2)=>f t).prod;simp[List.ofFn_succ])
 simp only[cwG,Matrix.trace,Matrix.diag,p,q4,w1_u,w1_s,<-sH,fj,Fin.cast_refl,<-kV];congr 1;let E (g:Fin (2*m)->Fin (2*m)) (r:Fin m):=(g ⟨2*r.1,by omega⟩,g ⟨2*r.1+1,by
  omega⟩);exact sum_comm.trans ((Fintype.sum_bijective E ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e=>rV fun⟨i,_⟩=>by
   obtain⟨k,rfl|rfl⟩:=i.even_or_odd'<;>[exact t9 Prod.fst (rU e ⟨k,by omega⟩);exact t9 Prod.snd (rU e ⟨k,by omega⟩)],by simp[<-sq,<-r8]⟩) _ _ fun g=>(congrArg₂ _ (LinearMap.trace_eq_matrix_trace ℝ (sB _) _) (t9 q4 (q m (e1∘g)).symm)).trans (sI ..)).symm.trans (rj fun g=>LinearMap.trace ℝ _ (List.ofFn fun j=>K (E g j).1 (E g j).2).prod))
lemma gf {n} {A:qw n} {x} (h:w1_c A x):dM (omM A) x=omM A x*aM A x-aM A x*omM A
 x:=by
 have d:=w1_A (pO h);rw[show dM (omM A) x=dM (fun y=>aM A y*aM A y) x from Matrix.ext fun i j=>(iV (pO (js (lX h i j))) (.fun_sum (u:=univ) fun l _=>w1_n (d i l) (d l j))).trans (by rw[nj (lX h i j),sh];rfl),i6 d d fun _ _=>pN _];simp only[if_true,neg_one_smul,omM];noncomm_ring
lemma ot {n} {A:qw n} {x} (h:w1_c A x) (q):dM (omM A ·^q) x=omM A x^q*aM A x-aM A
 x*omM A x^q:=q.rec (by ext;simp[dM,dG]) fun q g=>by
 simp_rw[r5];rw[i6 (fun i j=>pO (gG (i1 h) q i j)) (fun i j=>pO (i1 h i j)) (pV A x q),g,gf h];simp only[Bool.false_eq_true,if_false,s3]
 noncomm_ring
lemma jh {n m} {A:qw n} {x} (h:w1_c A x):dG (cwG m A) x=0:=(show _=(dM (omM A ·^m) x).trace from i4 (f:=fun i y=>(omM A y^m) i i) univ fun i _=>pO (gG (i1 h) m i i)).trans (by
 rw[ot h,Matrix.trace_sub,jY (pV A x m),sub_self])
lemma fm {n m} {A B:qw n} {x} (h:w1_c A x) (k:w1_c B x) (t):HasDerivAt
 (fun s=>cwG m (fun y=>(1-s)•A y+s•B y) x) ((m:ℝ)•dG (csG m A B t) x) t:=by
 rcases m with _|m;· exact(r_8 t (1:MG n).trace).congr_deriv (by simp)
 let C (s:ℝ) y:=(1-s)•A y+s•B y;let D y:=aM B y-aM A y;let F:=C t;let M:=omM F x;have c:w1_c F x:=(h.const_smul _).add (k.const_smul _);have d i j:w1_d (D · i j) x:=(w1_A (pO k) i j).sub (w1_A (pO h) i j);have a s y:aM (C s) y=aM F y+(s-t)•D y:=by
  have m (p q:ℝ):aM (fun z=>p•A z+q•B z) y=p•aM A y+q•aM B y:=by
   ext;simp[aM,sY,smul_sum,qE,w1_M]
  simp only[C,F,D,m,smul_sub];module
 have l z (v:Gr n):HasDerivAt (fun s=>z+(s-t)•v) v t:=((((tS t).sub_const t).smul_const v).const_add z).congr_deriv (by simp)
 have G {U V:ℝ->MG n} {X Y:MG n} (u:∀ i j,HasDerivAt (U · i j) (X i j) t) (v:∀ i j,HasDerivAt (V · i
  j) (Y i j) t) i j:HasDerivAt (fun s=>(U s*V s) i j) ((X*V t+U t*Y) i j) t:=(show HasDerivAt (fun s=>∑ r,_) _ t from .fun_sum fun r _=>(w1_b.hasFDerivAt.comp_hasDerivAt t (u i r)).clm_apply (v r j)).congr_deriv qE;let W:=dM D x+(D x*aM F x+aM F x*D x);have b i j:HasDerivAt (fun s=>aM (C s) x i j) (D x i j) t:=(by simpa only[a,ph,Matrix.smul_apply] using l ..);have w i j:HasDerivAt
  (fun s=>omM (C s) x i j) (W i j) t:=.add (by
   simp_rw[fun s=>show dM (aM (C s)) x i j=dM (aM F) x i j+(s-t)•dM D x i j by
    change dG (aM (C s) · i j) x=_;simp_rw[a s,ph,Matrix.smul_apply];rw[iV (w1_A (pO c) i j) (show w1_d (fun y=>_•D y i j) x from(d i j).const_smul (s-t)),ri (f:=fun y=>D y i j) (s-t) (d i j)];rfl];exact l ..) (G b b i j)
 have p:∀ q,∃ U:MG n,(∀ i j,HasDerivAt (fun s=>(omM (C s) x^(q+1)) i j) (U i j) t)/\∀ r,(U*M^r).trace=(q+1)•(W*M^(r+q)).trace:=Nat.rec ⟨W,by simpa using w,by simp⟩ fun q⟨U,y,z⟩=>⟨U*M+M^(q+1)*W,G y w,fun r=>by rw[r3,Matrix.trace_add,qa,<-pow_succ',z,qa,jY (pV F x _),qa,<-r7,add_right_comm r 1,rZ,<-succ_nsmul]⟩
 let⟨U,y,z⟩:=p m;refine(show HasDerivAt (fun s=>∑ i,_) _ t from .fun_sum fun i _=>y i i).congr_deriv ?_;change U.trace=_;rw[<-sf U,<-r6 M,z,sh,<-Nat.cast_smul_eq_nsmul ℝ];congr 1;have f i j:=pO (gG (i1 c) m i j);have o i j:q9 (D x i j):=fun _ v=>by
  change aM B x i j _-_=0;simp[aM,pN _ _ v]
 rw[show dG (csG (m+1) A B t) x=(dM (fun y=>D y*omM F y^m) x).trace from i4 (f:=fun i y=>(D y* omM F y^m) i i) univ fun i _=>.fun_sum (u:=univ) fun r _=>w1_n (d i r) (f r i),i6 d f o,ot c];simp only[if_true,neg_one_smul,r3,r4,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,<-qa,M,W,show(D x*M^m*aM F x).trace= -(aM F x*D x*M^m).trace by
   rw[qa (aM F x)];simp only[Matrix.trace,Matrix.diag,qT,<-sP];exact sum_comm.trans
    (w1_g rfl fun j _=>w1_g rfl fun i _=>gP (kk _ fun r _=>jm (o i r) (pV F x m r j)) (pN _))];abel
def gj {n} (φ : Euc n->Euc n) (A B:qw n) (x):=ContDiffAt ℝ ∞ φ x/\Bijective
 (fderiv ℝ φ x)/\∀ᶠ y in 𝓝 x,∀ v,(fderiv ℝ φ y).comp (A y v)=(B (φ y) (fderiv ℝ φ y v)).comp
 (fderiv ℝ φ y)+fderiv ℝ (fderiv ℝ φ) y v
lemma w1_G {n} {φ : Euc n->Euc n} {A B x} (h:gj φ A B x):∀ᶠ y in 𝓝 x,scM (rn (w1_f φ y))*aM A y=pbM (w1_f φ y) (aM B (φ y))*scM (rn (w1_f φ y))+dM (scM∘rn∘w1_f φ) y:=by
 filter_upwards[mc (m:=2) h.1,h.2.2] with y c g;ext i j;set J:=fderiv ℝ φ y
 have d:=(c.fderiv_right (m:=1) tU).differentiableAt sy
 have u:=d.clm_apply (n4 (a:=sB n j));rw[show(scM (rn J)*aM A y) i j=∑ k,(J.comp (A y (sB n k))) (sB n j) i•e1 k by
   simp only[qT,scM,rn,aM,iv,smul_sum,w1_M];exact sum_comm.trans (w1_g rfl fun _ _=>by
    rw[<-sum_smul,w1_z];rfl),ph,show dM (scM∘rn∘fderiv ℝ φ) y i j=_ from(mo ((eP i).differentiableAt.comp _ u)).trans (w1_g rfl fun _ _=>t9 (·•_) ((i7 (eP i) u _).trans (t9 (eP i) (nD d ..))))];simp only[g,add_apply,PiLp.add_apply,sY,qE,qT,pbM,aM,scM,rn,w1_7,w1_6,i2,iL,smul_sum,w1_M];congr 1;rw[w1_g rfl fun _ _=>sum_comm,sum_comm];refine
 w1_g rfl fun k _=>?_;simp
  only[<-sum_smul];refine t9 (·•_) ?_;change ((apply ℝ _ (J (sB n j))).comp (B (φ y))) (J (sB n k))
  i=_;rw[<-w1_z _ (J _) i];simp_rw[r_0,apply_apply,<-w1_z (B (φ y) _) (J (sB n j)) i,sI];exact sum_comm.trans (w1_g rfl fun _ _=>w1_g rfl fun _ _=>by ring)
lemma oI {n} {L:pZ n} (h:Bijective L):rn L*rn L.inverse=1/\rn L.inverse*rn
 L=1:=by
 have e:rn (.id ℝ (Euc n))=1:=by ext;simp[rn,tK]
 simp[<-go,(iQ h).1,(iQ h).2,e]
lemma fS {n} {φ : Euc n->Euc n} {A B x} (h:gj φ A B x) (p:w1_d A x) (q: w1_d B (φ x)):pbM (w1_f φ x) (omM B (φ x))=scM (rn (w1_f φ x))*omM A x*scM (rn (w1_f φ x).inverse):=by
 let J y:=scM (rn (w1_f φ y));let P y:=pbM (w1_f φ y) (aM B (φ y));have w:=h.1.fderiv_right
  (m:=(⊤:ℕ∞)) (by simp);have c i l:w1_c (J · i l) x:=w1_l (gCL n) (w1_l (eP i) (w.clm_apply o8))
 have j i l:=pO (c i l);have b:=w1_A q;have u i l:w1_d (P · i l) x:=by
  simp_rw[show ∀ y,P y i l=_ from fun y=>w1_j _ (aM B (φ y) i l)];exact .fun_sum fun s _=>(((w1_r s).differentiableAt.comp _ (b i l)).comp x (pO h.1)).smul (pO (ja w o8))
 have e:dM (fun y=>J y*aM A y) x=dM (fun y=>P y*J y) x:=Matrix.ext fun i r=>(w1_g rfl fun l _=>t9 (fun T:_ →L[ℝ] _=>e1 l*T (sB n l)) (EventuallyEq.fderiv_eq ((w1_G h).mono fun _ z=>rU (rU z i) r))).trans ((iV (.fun_sum (u:=univ) fun l _=>w1_n (u i l) (j l r)) (pO (js (c i r)))).trans (by rw[nj (c i r),sj];rfl))
 rw[i6 j (w1_A p) fun _ _=>w1_E _,if_neg (by simp),s3,show dM (fun y=>P y*J y) x=pbM (w1_f φ x) (dM (aM B) (φ x))*J x-P x*dM J x from Matrix.ext fun i r=>(i4 (f:=fun l y=>P y i l*J y l r) univ fun l _=>w1_n (u i l) (j l r)).trans (by
  simpa only[Matrix.sub_apply,qT,<-sN] using w1_g rfl fun l _=>by
   rw[iJ (u i l) (j l r),lB (show q9 (P x i l) by
    simp only[P,pbM,aM,w1_7,w1_6,i2];exact kk _ fun _ _ _ z=>r_2 _ (pN _ _ z))];dsimp only[P,pbM];rw[mJ h.1 (b i l)];simp only[if_true,neg_one_smul,sx,<-sub_eq_add_neg];rfl),show dM J x=_ from eq_sub_of_add_eq' (w1_G h).self_of_nhds.symm]at e
 refine(Matrix.ext fun _ _=>map_add (pn _) ..).trans (show pbM _ _+pbM _ (_*_)=_ by
  rw[ic,<-sf (_+_),<-mZ,<-(oI h.2.1).1,gU,<-qa];exact t9 (·*_) (sub_eq_zero.1<|(by noncomm_ring:(_+P x*P x)*J x-J x*(_+_)=_).trans (sub_eq_zero.2 e.symm)))
lemma gq {n m} {φ : Euc n->Euc n} {A B x} (h:gj φ A B x) (p:w1_d A x) (q: w1_d B (φ x)):pbG (w1_f φ x) (cwG m B (φ x))=cwG m A x:=by
 let⟨u,v⟩:=oI h.2.1;change pbG _ (∑ _:Fin n,_)=_;rw[w1_7];change (pbM _ (_^m)).trace=_;rw[gX,fS h p q,gh u v,qa,jY (A:=scM _) fun _ _=>w1_E _,qa,<-gU,v,mZ,sf];rfl
lemma fT {n m} {φ : Euc n->Euc n} {A B C D x} (h:gj φ A C x) (k:gj φ B D x) (p:w1_d A x) (q:w1_d B x) (r:w1_d C (φ x)) (u:w1_d D (φ x)) (t):pbG (w1_f φ x) (csG m C D t (φ x))=csG m A B t x:=by
 set L:=w1_f φ x;let U:=scM (rn L);let V:=scM (rn L.inverse);let⟨a,b⟩:=oI h.2.1;have i:V*U=
  1:=(by rw[<-gU,b,mZ]);have g:gj φ (fun y=>(1-t)•A y+t•B y) (fun z=>(1-t)•C z+t•D z)
  x:=⟨h.1,h.2.1,by
  filter_upwards[h.2.2,k.2.2] with _ c d _;simp only[add_apply,smul_apply,comp_add,comp_smul,c,d,add_comp,smul_comp,sT,add_add_add_comm,<-sY,sub_add_cancel,s3]⟩
 have f {X Y:qw n} {z} (v:w1_d X z) (w:w1_d Y z):=(v.const_smul (1-t)).add (w.const_smul t)
 change pbG L (∑ _:Fin n,_)=_;rw[w1_7];change (pbM L (_*_)).trace=_;rw[ic,show pbM L (aM D _- aM C _)=U*(aM B x-aM A x)*V by
   rw[<-sf (pbM L _),<-mZ,<-a,gU,<-qa,show pbM L (_-_)=pbM L _-pbM L _ from Matrix.ext fun _ _=>map_sub (pn L) ..,sub_mul,<-add_sub_add_right_eq_sub _ _ (dM _ x),<-(w1_G k).self_of_nhds,<-(w1_G h).self_of_nhds,<-r4],gX,fS g (f p q) (f r u),
  gh a b];simp only[qa];rw[<-qa V,i,r',jY (A:=U) fun _ _=>w1_E _,qa,qa,show scM _=V from rfl,i,sf];rfl
abbrev oM :=ru
abbrev oj :=@eY
abbrev rq :=@eN
abbrev o4 :=rz
abbrev qo :=rA
abbrev pH :=@ContinuousLinearMap.comp_assoc
abbrev w2_g :=@setIntegral_congr_fun
abbrev o5 :=@image_eq_zero_of_notMem_tsupport
abbrev w2_s :=@mem_of_superset
abbrev qX :=@IntegrableOn.of_forall_sdiff_eq_zero
abbrev w2_i :=@integral_const_mul
abbrev w2_A :=@th
abbrev ox :=@congrArg
abbrev w2_d :=@fderiv ℝ _
abbrev q8 :∀{E F}[rD E][rS E][rD F][NormedSpace ℝ F],(E->F)->E->Prop:=fun f x=>ContDiffAt ℝ ∞ f x
abbrev oV :∀{n},oM n->Type:=fun{n} M=>t5 M.Carrier (Euc n)
abbrev w2_a :∀{n}(M:oM n),Set (oV M):=fun M=>atlas _ M.Carrier
abbrev qM :∀{n},(Euc n->Euc n)->Euc n->ℝ:=fun f x=>(w2_d f x).toLinearMap.det
abbrev w2_c :∀{n},(Euc n->Euc n)->Euc n->Prop:=fun f x=>q8 f x/\Bijective (w2_d f x)
abbrev w2_o :∀{n U V}[AddCommGroup U][Module ℝ U][AddCommGroup V][Module ℝ V],ry ℝ
 U (Fin n)->(U≃ₗ[ℝ]V)->ry ℝ V (Fin n)->ℝ->Prop:=fun o E t s=>(s=1/\Orientation.map (Fin _) E o=t)\/(s=-1/\Orientation.map (Fin _) E o=-t)
lemma w2_m :∀{n X}[o4 X](e:t5 X (Euc n)),MeasurableSet e.target:=fun e=>e.open_target.measurableSet
lemma qx :∀{n}{M:oM n}(P:oj M)(i),Continuous (P.vW i):=fun P i=>(P.z5 i).continuous
lemma qq :∀{n X}[o4 X]{e:t5 X (Euc n)}{s p},IsOpen s->p∈e.source->p∈s->e.target∩e.symm⁻¹'s∈𝓝 (e p):=fun{_ _ _ e _ _} o h q=>inter_mem (e.open_target.mem_nhds (e.map_source h))
 (e.tendsto_symm h (o.mem_nhds q))
lemma w2_k :∀{n}{M:oM n}{e:oV M}{w:M.Carrier->ℝ},tsupport w⊆e.source->IsCompact (e '' tsupport w)/\e '' tsupport w⊆e.target:=fun{_ _ e _} h=>⟨(isClosed_tsupport (f:=_)).isCompact.image_of_continuousOn (e.continuousOn.mono h),image_subset_iff.mpr fun _ m=>e.map_source (h m)⟩
def eC :∀{n},ℝ->Euc n->Euc (n+1):=fun t y=>WithLp.toLp 2 (Fin.cons t y)
lemma pB :∀{n H X}[o4 H]{I:ModelWithCorners ℝ (Euc n) H}[o4 X][qo H X][IsManifold I ∞ X]{e},e∈atlas H X->ContMDiffOn I I ∞ e e.source:=fun h=>contMDiffOn_of_mem_maximalAtlas
 (IsManifold.subset_maximalAtlas h)
lemma kY :∀{n H X}[o4 H]{I:ModelWithCorners ℝ (Euc n) H}[o4 X][qo H X][IsManifold I ∞ X]{e},e∈atlas H X->ContMDiffOn I I ∞ e.symm e.target:=fun h=>contMDiffOn_symm_of_mem_maximalAtlas
 (IsManifold.subset_maximalAtlas h)
lemma qN :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{e},e∈atlas (Euc n) X->∀{p},p∈e.source->MDifferentiableAt (𝓡 n) (𝓡 n) e p:=mdifferentiableAt_atlas
lemma kH :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{e},e∈atlas (Euc n) X->∀{x},x∈e.target->MDifferentiableAt (𝓡 n) (𝓡 n) e.symm x:=mdifferentiableAt_atlas_symm
abbrev q' :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{e},e∈atlas
 (Euc n) X->∀{p},p∈e.source->TangentSpace (𝓡 n) p≃ₗ[ℝ]Euc n:=fun{n _ _ _ _ _} h {_} g=>((mdifferentiable_of_mem_atlas (I:=𝓡 n) h).mfderiv g).toLinearEquiv
lemma ff :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{e},e∈atlas (Euc n)
 X->∀{p},p∈e.source->Bijective (mfderiv (𝓡 n) (𝓡 n) e p)/\Bijective (mfderiv (𝓡 n) (𝓡 n) e.symm (e p)):=fun{_ _ _ _ _ _} h {_} g=>⟨(q' h g).bijective,(q' h g).symm.bijective⟩
lemma jy :∀{n X Y}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X][o4 Y][qo (Euc n) Y]
 [IsManifold (𝓡 n) ∞ Y]{f:X->Y}{e g p}(a:e∈atlas (Euc n) X)(b:g∈atlas (Euc n) Y)(u:p∈e.source)(q:f p∈g.source),ContMDiffAt (𝓡 n) (𝓡 n) ∞ f p->q8 (g∘f∘e.symm) (e p)/\(w2_d (g∘f∘e.symm) (e p)).toLinearMap=(q' b q).toLinearMap.comp ((mfderiv (𝓡 n) (𝓡 n) f p).toLinearMap.comp (q' a u).symm.toLinearMap):=fun{_ _ _ _ _ _ _ _ _ f e g p} a b u q m=>by
 have l:=e.left_inv u;have t:=kH a (e.map_source u);have s{P:_->Prop}(h:P p):P (e.symm (e p)):=l.symm▸h;have d:=s (m.mdifferentiableAt iN);refine⟨contMDiffAt_iff_contDiffAt.mp (((pB b).contMDiffAt (g.open_source.mem_nhds (s (P:=(f ·∈g.source)) q))).comp (e p) ((s (P:=ContMDiffAt _ _ _ f) m).comp (e p) ((kY a).contMDiffAt (e.open_target.mem_nhds (e.map_source u))))),LinearMap.ext fun v=>?_⟩;have c:=mfderiv_comp (e p) (show MDifferentiableAt _ _ g ((f∘e.symm) _) from s (P:=fun x=>MDifferentiableAt _ _ g (f x)) (qN b q)) (d.comp _ t);rw[mfderiv_comp (e p) d t,mfderiv_eq_fderiv,show(f∘e.symm) (e p)=f p from ox f l,l]at c;exact ox (· v) c
lemma gb :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{e f},e∈atlas (Euc n)
 X->f∈atlas (Euc n) X->∀{p},p∈e.source->p∈f.source->w2_c (f∘e.symm) (e p):=fun{_ _ _ _ _ _ _} h i
 {_} g q=>let⟨c,k⟩:=jy h i g q contMDiffAt_id;⟨c,show Bijective (w2_d _ _).toLinearMap by
 rw[id_comp,mfderiv_id]at k;exact k▸(q' i q).bijective.comp (q' h g).symm.bijective⟩
lemma n7 :∀{n X}[o4 X][qo (Euc n) X][IsManifold (𝓡 n) ∞ X]{w:X->ℝ},ContMDiff (𝓡 n)
 𝓘(ℝ,ℝ) ∞ w->∀{e},e∈atlas (Euc n) X->∀{x},x∈e.target->q8 (w∘e.symm) x:=fun{_ _ _ _ _ _} w {e} h
 {_} g=>contMDiffAt_iff_contDiffAt.mp (w.contMDiffAt.comp _ ((kY h).contMDiffAt (e.open_target.mem_nhds g)))
lemma gl :∀{n}{f:Euc n->Euc n}{a},(∀ᶠ x in 𝓝 a,q8 f x)->Bijective (w2_d f a)->∃r W
 g,0<r/\IsOpen W/\f a∈W/\(∀y∈W,w2_c g y)/\(∀x∈Metric.ball a r,f x∈W/\g (f x)=x)/\∀y∈W,g y∈Metric.ball a r/\f (g y)=y:=fun{n f a} d b=>by
 let e{L:pZ n}(o:Bijective L):=(LinearEquiv.ofBijective _ o).toContinuousLinearEquiv;have s:HasStrictFDerivAt f (e b:pZ n) a:=d.self_of_nhds.hasStrictFDerivAt iN;let h:=s.toOpenPartialHomeomorph f;have m:=s.mem_toOpenPartialHomeomorph_source
 rcases Metric.mem_nhds_iff.mp (inter_mem d (inter_mem ((d.self_of_nhds.fderiv_right (m:=0) lT).continuousAt (gx b)) (h.open_source.mem_nhds m)))with⟨r,p,q⟩;have w{x}(t:x∈h.source)
  (v:x∈Metric.ball a r):h x∈h.target∩h.symm⁻¹'Metric.ball a r:=⟨h.map_source t,by
  simpa[h.left_inv t]using v⟩;refine⟨r,_,h.symm,p,h.isOpen_inter_preimage_symm Metric.isOpen_ball,w m (Metric.mem_ball_self p),fun y u=>?_,fun _ u=>let t:=(q u).2.2;⟨w t u,h.left_inv t⟩,fun _ z=>⟨z.2,h.right_inv z.1⟩⟩;rcases q u.2 with⟨g,o,t⟩;have g:q8 f _:=g;have k:HasStrictFDerivAt f (e o:pZ n) _:=g.hasStrictFDerivAt iN;have c:=(k.to_local_left_inverse (h.eventually_left_inverse t)).hasFDerivAt.fderiv;rw[show f _=y from h.right_inv u.1]at c;exact⟨h.contDiffAt_symm u.1 k.hasFDerivAt g,show Bijective (fderiv ℝ _ _)from c▸(e o).symm.bijective⟩
def iH :∀{n},(Euc n->Euc n)->qw n->qw n:=fun{n} f A x=>let L:=compL ℝ (Euc n) (Euc n) (Euc n);let d:=w2_d f x;(L d.inverse).comp ((L.flip d).comp ((A (f x)).comp d)+w2_d (w2_d f) x)
lemma fN :∀{n}{f:Euc n->Euc n}{A x},q8 f x->Bijective (w2_d f x)->q8 A (f x)->q8 (iH f A) x:=fun{n _ _ x} h b a=>by
 have j:q8 (w2_d _) x:=h.fderiv_right tU;let L:=compL ℝ (Euc n) (Euc n) (Euc n);exact
  (L.contDiff.contDiffAt.comp x ((il b).comp x j)).clm_comp (c_a ((L.flip.contDiff.contDiffAt.comp x j).clm_comp ((a.comp x h).clm_comp j)) (j.fderiv_right tU))
lemma fU :∀{n}{f:Euc n->Euc n}(A){x},q8 f x->Bijective (w2_d f x)->gj f
 (iH f A) A x:=fun{_ f} _ {_} h b=>⟨h,b,w2_s ((h.fderiv_right (m:=0) lT).continuousAt (gx b)) fun y u _=>by change(w2_d f y).comp ((w2_d f y).inverse.comp _)=_;rw[<-pH,(iQ u).2];rfl⟩
lemma fY :∀{n}{f:Euc n->Euc n}{A B x},gj f A B x->iH f B x=A x:=fun{_ f _ B x} h=>ContinuousLinearMap.ext fun v=>by
 change(w2_d f x).inverse.comp ((B (f x) (w2_d f x v)).comp (w2_d f x)+w2_d (w2_d f) x v)=_
 rw[<-h.2.2.self_of_nhds v,<-pH,(iQ h.2.1).1];rfl
lemma mb :∀{n}{f g k:Euc n->Euc n}{A B C x},gj f A B x->gj k B C (f x)->g=ᶠ[𝓝 x]k∘f->gj g A C x:=fun{n f g k _ _ C x} h i e=>by
 have u:=(mc (m:=2) h.1).and (h.1.continuousAt (mc (m:=2) i.1));have l{p:Euc n->Euc n}{z}
  (a:ContDiffAt ℝ 2 p z):=And.intro (a.differentiableAt sz) ((a.fderiv_right (m:=1) tU).differentiableAt sy);have j:w2_d g=ᶠ[𝓝 x]fun y=>(w2_d k (f y)).comp (w2_d f y):=(e.eventually_nhds.and u).mono fun y ⟨q,a,b⟩=>(EventuallyEq.fderiv_eq q).trans (fderiv_comp y (l b).1 (l a).1);refine⟨(i.1.comp x h.1).congr_of_eventuallyEq e,show Bijective (w2_d g x) from j.self_of_nhds▸i.2.1.comp h.2.1,(e.and (j.eventually_nhds.and (u.and (h.2.2.and (h.1.continuousAt i.2.2))))).mono fun y ⟨q,r,⟨a,b⟩,m,o⟩ v=>?_⟩;let D:=w2_d f y;let K:=w2_d k (f y);have p:w2_d (w2_d g) y v=K.comp (w2_d (w2_d f) y v)+(w2_d (w2_d k) (f y) (D v)).comp D:=(by
  have t:=ox (· v) ((EventuallyEq.fderiv_eq r).trans (fderiv_clm_comp (c:=w2_d k∘f) ((l b).2.comp y (l a).1) (l a).2));rwa[fderiv_comp y (l b).2 (l a).1]at t);rw[show fderiv ℝ g y=_ from r.self_of_nhds,show g y=k (f y)from q,pH,m v,comp_add,<-pH,o (D v),add_comp,p];change _=(C (k (f y)) (K (D v))).comp _+_;simp only[pH];abel
lemma fG :∀{n H X}[o4 H](I:ModelWithCorners ℝ (Euc n) H)[o4 X][qo H X]
 [IsManifold I ∞ X][rP X][rB X]{J:Type}(U:J->Set X),(∀i,IsOpen (U i))->(∀x,∃i,x∈U i)->∃(l:_)(k:Fin l->J)(f:Fin l->X->ℝ),(∀j,ContMDiff I 𝓘(ℝ,ℝ) ∞ (f j))/\(∀j x,0≤f j x)/\(∀j,tsupport (f j)⊆U (k j))/\∀x,∑j,f j x=1:=fun{_ _ _ _} I {_ _ _ _ _ _} U o c=>by
 rcases isCompact_univ.elim_finite_subcover U o fun x _=>mem_iUnion.mpr (c x)with⟨t,h⟩
 rcases SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ (fun i:t=>U i.1) (fun _=>o _)
  (fun x _=>let⟨i,u,v⟩:=mem_iUnion₂.mp (h trivial);mem_iUnion.mpr ⟨⟨i,u⟩,v⟩)with⟨r,s⟩;let q:=(Fintype.equivFin t).symm;exact⟨_,Subtype.val∘q,fun j=>r (q j),fun _=>(r _).contMDiff,fun _=>r.nonneg _,fun _=>s _,fun x=>(q.sum_comp (r · x)).trans ((finsum_eq_sum_of_fintype _).symm.trans (r.sum_eq_one trivial))⟩
lemma ig :∀{n}(M:oM n),Nonempty (oj M):=fun{n} M=>by
 choose e g U o u v r k using M.smooth_orient;rcases fG (𝓡 n) U o fun p=>⟨p,u p⟩with⟨l,q,f,d,p,s,w⟩;have t(i):=Classical.em (r (q i)=sO n);exact⟨⟨l,e∘q,fun _=>g _,fun i=>@ite _ _ (Classical.propDecidable _) 1 (-1),fun i=>(t i).imp (if_pos ·) (if_neg ·),f,d,p,fun i=>(s i).trans (v _),w,fun i x m E c=>by rw[k _ x (s i m) E c];exact(t i).imp (fun h=>⟨if_pos h,h⟩) fun h=>⟨if_neg h,((sB n).orientation_eq_or_eq_neg _).resolve_left h⟩⟩⟩
lemma kN :∀{n}{M:oM n}(c:rq M){e},e∈w2_a M->∀{x},x∈e.target->q8 (c.y3 e) x:=fun{_ _} c {e} h {_} x=>(c.u8 e h).contDiffAt (e.open_target.mem_nhds x)
lemma qv :∀{n}{M:oM n}(c:rq M){e},e∈w2_a M->∀{p},p∈e.source->DifferentiableAt ℝ
 (c.y3 e) (e p):=fun{_ _} c {e} h {_} p=>(kN c h (e.map_source p)).differentiableAt iN
lemma ky :∀{n}(M:oM n){I:Type}(U:I->Set M.Carrier),(∀s,IsOpen (U s))->(∀p,∃s,p∈U s)->∀(f:I->M.Carrier->Euc n)(A:I->qw n),(∀s,∀e∈w2_a M,∀p∈U s∩e.source,w2_c (f s∘e.symm) (e p))->(∀s,∀p∈U s,q8 (A s) (f s p))->∃(l:_)(k:Fin l->I)(w:Fin l->M.Carrier->ℝ)(c:rq M),(∀i,tsupport (w i)⊆U (k i))/\(∀p,∑i,w i p=1)/\∀e x,c.y3 e x=∑i,w i (e.symm x)•iH (f (k i)∘e.symm) (A (k i))
 x:=fun{n} M {_} U o c f A d a=>by
 rcases fG (𝓡 n) U o c with⟨l,k,w,z,_,s,y⟩;let F(i)(e:oV M):=iH (f (k i)∘e.symm) (A (k i));refine⟨l,k,w,⟨fun e x=>∑i,w i (e.symm x)•F i e x,fun e h x t=>(ContDiffAt.sum fun i _=>?_).contDiffWithinAt,fun e h g i p ⟨u,b⟩ v=>?_⟩,s,y,fun _ _=>rfl⟩
 · by_cases m:e.symm x∈tsupport (w i)
   · rcases d (k i) e h _ ⟨s i m,e.map_target t⟩with⟨r,q⟩;rw[e.right_inv t]at r q;exact cS (n7 (z i) h t) (fN r q (a _ _ (s i m)))
   · exact w2_A.congr_of_eventuallyEq (w2_s ((e.isOpen_inter_preimage_symm (isClosed_tsupport (f:=_)).isOpen_compl).mem_nhds ⟨t,m⟩) fun _ r=>show w i _•F i e _=0 by rw[o5 r.2];ext;simp)
 · let J:=w2_d (g∘e.symm) (e p);have q(j)(x):J (w j p•F j e (e p) v x)=w j p•(F j g (g p) (J v) (J x)+w2_d (w2_d (g∘e.symm)) (e p) v x):=by
    by_cases m:p∈tsupport (w j);swap;· simp[o5 m]
    rcases d (k j) g i p ⟨s j m,b⟩with⟨r,n⟩;rcases gb h i u b with⟨c,t⟩;have G:=fU (F j g) c t;rw[map_smul,show F j e (e p)=_ from fY (mb G (by
     simpa[e.left_inv u]using fU (A (k j)) r n) (w2_s (e.tendsto_symm u (g.open_source.mem_nhds b)) fun _ l=>by simp[g.left_inv l]))];simpa[e.left_inv u]using ox (w j p•· x) (G.2.2.self_of_nhds v)
   ext1 x;simp only[coe_comp,Function.comp_apply,FunLike.coe_sum,tE,map_sum,smul_apply,e.left_inv u];rw[sJ rfl fun j _=>q j x];simp only[g.left_inv b,sT,sL];rw[<-sum_smul,y p,s3];exact ox (·+_) (map_sum (apply ℝ _ (J x)) (fun j=>w j p•F j g (g p) (J v)) univ).symm
lemma g' :∀{n}(M:oM n),Nonempty (rq M):=fun{n} M=>by
 rcases ky M (fun p=>(chartAt (Euc n) p).source) (fun _=>(chartAt _ _).open_source) (fun p=>⟨p,mem_chart_source _ p⟩) (fun p=>chartAt (Euc n) p) 0 (fun _ _ e _ h=>gb e (chart_mem_atlas _ _) h.2 h.1) fun _ _ _=>w2_A with⟨_,_,_,c,_⟩;exact⟨c⟩
lemma gm :∀{n}(M:oM n){I:Type}(U:I->Set M.Carrier),(∀s,IsOpen (U s))->(∀p,∃s,p∈U s)->∀(f:I->M.Carrier->Euc n)(A:I->qw n),(∀s,∀e∈w2_a M,∀p∈U s∩e.source,w2_c (f s∘e.symm) (e p))->(∀s,∀p∈U s,q8 (A s) (f s p))->(∀a b,∀p∈U a∩U b,∃g,gj g (A a) (A b) (f a p)/\f b=ᶠ[𝓝 p]g∘f a)->∃c:rq M,(∀s,∀e∈w2_a M,∀p∈U s∩e.source,c.y3 e (e p)=iH (f s∘e.symm) (A s) (e p))/\∀m
 s,∀e∈w2_a M,∀p∈U s∩e.source,q4 (cwG m (c.y3 e) (e p))=qM (f s∘e.symm) (e p)*q4 (cwG m (A s) (f s p)):=fun{_} M {_} U o v f A l a t=>by
 rcases ky M U o v f A l a with⟨_,k,w,c,s,y,r⟩;have q(i)(e)(h:e∈w2_a M)(p)(u:p∈U i∩e.source):c.y3 e (e p)=iH (f i∘e.symm) (A i) (e p):=(by
  rw[r,e.left_inv u.2,show iH (f i∘e.symm) (A i) (e p)=∑ j,w j p•iH (f i∘e.symm) (A i) (e p) by ext;simp[<-sum_smul,y p]];refine sJ rfl fun j _=>?_
  by_cases m:p∈tsupport (w j);swap;· rw[o5 m];ext;simp
  rcases t i (k j) p ⟨u.1,s j m⟩with⟨_,g,z⟩;rcases l i e h p u with⟨d,b⟩;exact ox (w j p•·)
   (fY (mb (fU (A i) d b) (by simpa[e.left_inv u.2]using g) (e.tendsto_symm u.2 z))));refine⟨c,q,fun m i e h p u=>?_⟩;rcases l i e h p u with⟨d,b⟩;have j:=e.left_inv
   u.2;rw[<-gq ⟨d,b,((show c.y3 e=ᶠ[𝓝 _]iH _ _ from w2_s (qq (o i) u.2 u.1) fun _ z=>by simpa[e.right_inv z.1]using q i e h _ ⟨z.2,e.map_target z.1⟩).and (fU (A i) d b).2.2).mono fun _ ⟨x,z⟩ n=>x.symm▸z n⟩ (qv c h u.2) (by
   simpa[j]using(a i p u.1).differentiableAt iN),gE];simp[j]
lemma fk :∀{n U V W}[AddCommGroup U][Module ℝ U][AddCommGroup V][Module ℝ V]
 [AddCommGroup W][Module ℝ W](e:U≃ₗ[ℝ]V)(f:V≃ₗ[ℝ]W)(o:ry ℝ U (Fin n)),Orientation.map (Fin n) (e.trans f) o=Orientation.map (Fin n) f (Orientation.map (Fin n) e o):=fun _ _ o=>by
 induction o using Module.Ray.ind;rfl
lemma gT :∀{n U}[AddCommGroup U][Module ℝ U](o:ry ℝ U (Fin n))(E F:U≃ₗ[ℝ]Euc n){a b},w2_o o E (sO n) a->w2_o o F (sO n) b->|(F.toLinearMap.comp E.symm.toLinearMap).det|=a*b*
 (F.toLinearMap.comp E.symm.toLinearMap).det:=fun{n _ _ _} o E F {_ _} h i=>by
 let G:=E.symm.trans F;have m:=(fk E G o).symm.trans (ox (Orientation.map _ · o) (LinearEquiv.ext fun x=>ox F (E.symm_apply_apply x)));have p:=abs_of_pos∘((sO n).map_eq_iff_det_pos G (by simp)).mp;have q:=abs_of_neg∘((sO n).map_eq_neg_iff_det_neg G (by
  simp)).mp;rcases h with⟨rfl,u⟩|⟨rfl,u⟩<;>rcases i with⟨rfl,v⟩|⟨rfl,v⟩<;>simp only[u,v,Orientation.map_neg,neg_neg,sf,mul_neg,r',neg_one_mul]at m⊢<;>first|exact p m|exact q m|exact q ((r_1 _).symm.trans (rQ (-·) m))|exact p ((r_1 _).symm.trans ((rQ (-·) m).trans (r_1 _)))
lemma fK :∀{n}{M:oM n}(P:oj M)(i){p},p∈tsupport (P.vW i)->∀{e},e∈w2_a M->p∈e.source->∀{s},(∀E:TangentSpace (𝓡 n) p≃ₗ[ℝ]Euc n,E.toLinearMap=(mfderiv (𝓡 n) (𝓡 n) e p).toLinearMap->w2_o (M.orient p) E (sO n) s)->|qM (P.chart i∘e.symm) (e p)|=s*P.vG i*qM
 (P.chart i∘e.symm) (e p):=fun{_ _} P i {_} m {_} h u {_} o=>by
 have q:=P.z1 i m;have k:=(jy h (P.y2 i) u q contMDiffAt_id).2;rw[id_comp,mfderiv_id]at k;simpa[qM,k]using gT _ (q' h u) (q' (P.y2 i) q) (o _ rfl)
  (P.z7 i _ m _ rfl)
lemma gY :∀{E}[MeasurableSpace E]{m:Measure E}{s t},MeasurableSet s->MeasurableSet t->s⊆t->∀{f:E->ℝ},(∀x∈t,x∉s->f x=0)->∫x in t,f x ∂m=∫x in s,f x ∂m:=fun{_ _ _ _ _} _ t s {_} f=>setIntegral_eq_of_subset_of_forall_sdiff_eq_zero t s fun x h=>f x h.1 h.2
def nZ :∀{n},Fin (n+1)->ℝ×(Fin n->ℝ)≃ᵐEuc (n+1):=fun i=>(MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm.trans (MeasurableEquiv.toLp 2 _)
lemma kz :∀{n}(i:Fin (n+1))(s y),|s|≤‖nZ i (s,y)‖:=fun i s y=>by
 simpa[nZ]using PiLp.norm_apply_le (nZ i (s,y)) i
lemma m9 :∀{n}(i:Fin (n+1))(s y),HasDerivAt (fun t=>nZ i (t,y)) (sB (n+1) i) s:=fun{n}
 i s y=>(EuclideanSpace.equiv (Fin (n+1)) ℝ).symm.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr fun k=>show HasDerivAt _ (sB _ i k) s by
 rw[ka];by_cases h:k=i<;>[subst h;rcases Fin.exists_succAbove_eq h with⟨j,rfl⟩];exacts[by
  simpa[nZ]using hasDerivAt_id' s,by simpa[nZ,Fin.succAbove_ne]using r_8 s (y j)])
lemma m7 :∀{n}(i:Fin (n+1)){H}{f:Euc (n+1)->ℝ},MeasurableSet H->IntegrableOn f H->∀{k:(Fin n->ℝ)->ℝ},(∀y,Integrable (fun s=>H.indicator f (nZ i (s,y)))->∫s,H.indicator f (nZ i (s,y))=k y)->∫x in H,f x=∫y,k y:=fun{_} i {H f} m h {_} q=>by
 have p:MeasurePreserving (nZ i) (volume.prod volume) volume:=(PiLp.volume_preserving_toLp _).comp (volume_preserving_piFinSuccAbove (fun _=>ℝ) i).symm;have u:=p.integrable_comp_of_integrable ((integrable_indicator_iff m).mpr h);exact(integral_indicator m).symm.trans ((p.integral_comp' (H.indicator f)).symm.trans ((integral_prod_symm _ u).trans (integral_congr_ae (u.prod_left_ae.mono q))))
lemma mh :∀{g d:ℝ->ℝ}{a R},a≤R+1->ContinuousOn g (Icc a (R+1))->(∀s,a<s->HasDerivAt g (d s) s)->IntegrableOn d (Set.Ioi a)->(∀s,R<s->g s=0)->∫s in Set.Ioi a,d s=-g a:=fun{_ _ a R} l c h i
 z=>by
 rw[gY (s:=Ioc a (R+1)) measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self fun s (p:a<s) m=>by rw[<-(h s p).deriv,EventuallyEq.deriv_eq (w2_s (isOpen_Ioi.mem_nhds (show R<s by
         have:R+1<s:=not_le.mp fun k=>m ⟨p,k⟩;linarith)) fun _=>z _),deriv_const],<-intervalIntegral.integral_of_le l,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l c
         (fun _ u=>h _ u.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr (i.mono_set Ioc_subset_Ioi_self)),z _ (lt_add_one R),sv]
lemma nP :∀{n}(i:Fin (n+1)){H}{g:Euc (n+1)->ℝ}{R},0≤R->MeasurableSet H->(∀s y,nZ i (s,y)∈H↔nZ i (0,y)∈H)->(∀x∈H,DifferentiableAt ℝ g x)->IntegrableOn (w2_d g · (sB _ i)) H->(∀x,R<‖x‖->g x=0)->∫x in H,w2_d g x (sB _ i)=0:=fun{_} i {H g R} _ m a d h z=>by
 refine(m7 i m h (k:=fun _=>0) fun y v=>?_).trans (by simp);by_cases p:nZ i (0,y)∈H;swap
 · exact integral_eq_zero_of_ae (.of_forall fun s=>indicator_of_notMem (mt (a s y).mp p) _)
 have q(s):=indicator_of_mem ((a s y).mpr p) (w2_d g · (sB _ i));have b(s):HasDerivAt (fun t=>g (nZ i (t,y))) _ s:=(d _ ((a s y).mpr p)).hasFDerivAt.comp_hasDerivAt s (m9 i s y);have w{s}
  (o:R< |s|):=z _ (o.trans_le (kz i s y));have l{s}(o:s < -R):=w (s:=s) (by
  rw[abs_of_neg];all_goals linarith);rw[integral_congr_ae (.of_forall q),<-setIntegral_univ,gY (s:=Set.Ioi (-R-1)) measurableSet_Ioi .univ (subset_univ _) fun s _ n=>by
  rw[<-(b s).deriv,EventuallyEq.deriv_eq (w2_s (isOpen_Iio.mem_nhds (show s < -R by
   have:s≤-R-1:=not_lt.mp n;linarith)) fun _=>l),deriv_const],mh (R:=R) (by linarith) (fun s _=>(b s).continuousAt.continuousWithinAt) (fun s _=>b s) (v.congr (.of_forall q)).integrableOn fun _
   o=>w (o.trans_le (le_abs_self _)),l (by linarith),neg_zero]
lemma fD :∀{n}{q:Euc (n+1)->Gr (n+1)}{R C},0≤R->0≤C->ContinuousOn q {x|0≤x 0}->(∀x,0<x 0->ContDiffAt ℝ 1 q x)->(∀x,0<x 0->∀i,‖w2_d q x (sB (n+1) i)‖≤C)->(∀x,R≤‖x‖->q x=0)->∫x
 in {x|0<x 0},q4 (dG q x)=-∫y,q (eC 0 y) (univ.erase 0):=fun{n q R C} r _ c d b s=>by
 let H:Set (Euc (n+1)):={x|0<x 0};have o:IsOpen H:=isOpen_lt tc (eP 0).continuous
 let g(i)(x):=q x (univ.erase i);let f(i)(x):=w2_d (g i) x (sB _ i);have k{i x}(u:0<x 0):HasFDerivAt
  (g i) _ x:=(proj (univ.erase i):Gr _→L[ℝ]ℝ).hasFDerivAt.comp x ((d x u).differentiableAt sy).hasFDerivAt;have w(i):IntegrableOn (f i) H:=by
  have m:=o.measurableSet.inter (measurableSet_closedBall (x:=0) (ε:=R));exact qX (.of_bound ((measure_mono inter_subset_right).trans_lt (isCompact_closedBall (0:Euc _) R).measure_lt_top) (ContinuousOn.aestronglyMeasurable (fun x u=>(((contDiffAt_pi.mp (d x u.1) _).fderiv_right (m:=0) tU).clm_apply w2_A).continuousAt.continuousWithinAt) m) C ((ae_restrict_mem m).mono fun x u=>by
      change ‖fderiv ℝ (g i) x _‖≤C;rw[(k u.1).fderiv];exact(norm_le_pi_norm (w2_d q x (sB _ i)) _).trans (b x u.1 i))) o.measurableSet fun x u=>by
   have z:g i=ᶠ[𝓝 x](0:Euc _->ℝ):=w2_s (Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun v=>u.2 ⟨u.1,v⟩) fun y v=>rU (s y (le_of_lt (by simpa using v))) _;change w2_d _ x _=0;simp[z.fderiv_eq]
 rw[w2_g o.measurableSet fun x u=>i3 ((d x u).differentiableAt sy),r_5 _ fun i _=>(w i).const_mul _,Fin.sum_univ_succ,add_eq_left.mpr (sQ fun j _=>by
  rw[w2_i,nP j.succ (g:=g j.succ) r o.measurableSet (fun a y=>show 0<nZ j.succ (a,y) 0↔0<nZ j.succ (0,y) 0 by rcases Fin.exists_succAbove_eq j.succ_ne_zero.symm with⟨_,t⟩;simp[nZ,<-t]) (fun _ u=>(k u).differentiableAt) (w _) fun x t=>rU (s x t.le) _,sl])]
 simp only[Fin.val_zero,r6,r'];rw[m7 0 o.measurableSet (w 0) (k:=fun y=>-g 0 (eC 0 (WithLp.toLp 2 y))) fun y u=>by
  have e:(fun a=>H.indicator (f 0) (nZ 0 (a,y)))=(Set.Ioi 0).indicator fun a=>f 0 (nZ 0 (a,y)):=rV fun _=>(by simp[H,indicator,nZ]);rw[e,integral_indicator measurableSet_Ioi];exact
   (mh (R:=R) (by linarith) ((continuous_apply _).comp_continuousOn (c.comp (fun a _=>(m9 0 a y).continuousAt.continuousWithinAt) fun _ m=>show 0≤nZ 0 (_,y) 0 by simpa[nZ]using m.1)) (fun a (v:0<a)=>by
   have p:0<nZ 0 (a,y) 0:=(by simpa[nZ]using v);exact((k (i:=0) p).comp_hasDerivAt a (m9 0 a y)).congr_deriv (ox (· (sB _ 0)) (k (i:=0) p).fderiv).symm) ((integrable_indicator_iff measurableSet_Ioi).mp (e▸u)) fun a v=>rU (s _ (v.le.trans ((le_abs_self a).trans (kz 0 a y)))) _).trans (ox (-g 0 ·) (tL fun j=>Fin.cases rfl (fun _=>rfl) j)),integral_neg,<-(PiLp.volume_preserving_toLp (Fin n)).integral_comp' (f:=MeasurableEquiv.toLp 2 _) (g:=fun z=>g 0 (eC 0 z))];rfl
def jN :∀{n}(M:oM n),(oV M->Euc n->ℝ)->Prop:=fun M a=>(∀e∈w2_a M,ContinuousOn (a e) e.target)/\∀e∈w2_a M,∀f∈w2_a M,∀p∈e.source∩f.source,a e (e p)=qM (f∘e.symm) (e p)*a f (f p)
def i5 :∀{n}(M:oM n),oj M->(oV M->Euc n->ℝ)->ℝ:=fun _ P a=>∑i,P.vG
 i*∫x in(P.chart i).target,P.vW i ((P.chart i).symm x)*a (P.chart i) x
lemma fP :∀{n}{M:oM n}{e},e∈w2_a M->∀{w:M.Carrier->ℝ},Continuous w->tsupport w⊆e.source->∀{g:Euc n->ℝ},ContinuousOn g e.target->IntegrableOn (fun x=>w (e.symm x)*g x) e.target:=fun{_ _ e} _ {_} w s {_} g=>let⟨c,k⟩:=w2_k s;qX ((((w.comp_continuousOn e.continuousOn_symm).mul g).mono k).integrableOn_compact c) (w2_m e) fun _ t=>by simp[o5 fun m=>t.2 ⟨_,m,e.right_inv t.1⟩]
lemma l3 :∀{n}{M:oM n}(P:oj M){I:Type}[Fintype I]{a}(b:I->oV M->Euc n->ℝ),(∀j,∀e∈w2_a M,ContinuousOn (b j e) e.target)->(∀e∈w2_a M,∀x∈e.target,a e x=∑j,b j e x)->i5 M P a=∑j,i5 M P (b j):=fun{_ _} P {_ _ _} b c s=>by
 simp only[i5];rw[sum_comm];refine sJ rfl fun i _=>?_;have h:=P.y2 i;rw[<-sH,<-r_5 _ fun j _=>fP h (qx P i) (P.z1 i) (c j _ h)];exact ox
  _ (w2_g (w2_m _) fun _ t=>by rw[s _ h _ t,sH])
lemma m3 :∀{n}{M:oM n}(P:oj M){a V},IsOpen V->∀{f:Euc n->M.Carrier},ContinuousOn f
 V->InjOn f V->∀{g:Euc n->ℝ}{s},(∀i,∀y∈V,f y∈(P.chart i).source->DifferentiableAt ℝ (P.chart i∘f) y)->(∀i,∀y∈V,f y∈tsupport (P.vW i)->|qM (P.chart i∘f) y| *a (P.chart i) (P.chart i (f y))= P.vG i*s*g y)->(∀i,∀p∈tsupport (P.vW i),p∉f '' V->a (P.chart i) (P.chart i p)=0)->(∀i,IntegrableOn (fun y=>P.vW i (f y)*g y) V)->i5 M P a=s*∫y in V,g y:=fun{_ _} P {a V} o {f} c
 t {g s} d r z q=>by
 refine(sJ rfl fun i _=>?_).trans (by
  rw[<-sH,<-r_5 _ fun i _=>q i];exact ox (s*·) (w2_g o.measurableSet fun _ _=>by
   rw[<-sI,P.z9,r']));let e:=P.chart i;let p:=P.vW i;have w:=
  c.isOpen_inter_preimage o e.open_source;rw[setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (w2_m e) (s:=(e∘f) '' (V∩f⁻¹'e.source)) (image_subset_iff.mpr fun _ h=>e.map_source h.2) (fun x u=>by
  by_cases m:e.symm x∈tsupport p;swap;· change p _*_=0;rw[o5 m,ss]
  have l:=z i _ m fun⟨y,k,b⟩=>u.2 ⟨y,⟨k,show f y∈_ from b.symm▸e.map_target u.1⟩,by
   simp[b,e.right_inv u.1]⟩;rw[e.right_inv u.1]at l;exact r_2 _ l),integral_image_eq_integral_abs_det_fderiv_smul volume w.measurableSet (fun _ h=>(d i _ h.1 h.2).hasFDerivAt.hasFDerivWithinAt) (fun _ k _ b l=>t k.1 b.1 (e.injOn k.2 b.2 l)),w2_g w.measurableSet (g:=fun y=>P.vG i*s*(p (f y)*g y)) fun y h=>by
   change |qM (e∘f) y| *(p (e.symm (e (f y)))*a e (e (f y)))=_;rw[e.left_inv h.2];by_cases m:f y∈tsupport p;swap;· simp[p,o5 m]
   rw[tT,r i y h.1 m];ring,w2_i,<-gY w.measurableSet o.measurableSet
    inter_subset_left fun _ u n=>by simp[p,o5 fun m=>n ⟨u,P.z1 i m⟩]];rcases P.z8 i with h|h<;>simp[p,h,<-rW]
lemma kx :∀{n}{M:oM n}(P Q:oj M){a},jN M a->∀j,(∀e∈w2_a M,∀p∈e.source,p∉tsupport (Q.vW j)->a e (e p)=0)->i5 M P a=Q.vG j*∫y in(Q.chart j).target,a (Q.chart j) y:=fun{_ _}
 P Q {a} h j z=>by
 let e:=Q.chart j;have m:=Q.y2 j;have s:=Q.z1 j;have b:=P.y2;have l:=P.z1;rcases w2_k s with⟨c,k⟩;exact m3 P e.open_target e.continuousOn_symm
  e.symm.injOn (fun i _ t u=>by have d:=(gb m (b i) (e.map_target t) u).1.differentiableAt
                                 iN;rwa[e.right_inv t]at d) (fun i y t u=>by
  have x:=e.map_target t;by_cases v:e.symm y∈tsupport (Q.vW j);swap;· simp[z _ (b i) _ (l i u) v,show a (Q.chart j) y=0 by simpa[e.right_inv t]using z e m _ x v]
  have p:=fK P i u m x (Q.z7 j _ v);have q:=h.2 e m _ (b i) _ ⟨x,l i u⟩
  rw[e.right_inv t]at p q;rw[p,q];ring) (fun i p u n=>z _ (b i) p (l i u) fun v=>n ⟨e p,e.map_source (s v),e.left_inv (s v)⟩) fun i=>qX (((((qx P i).comp_continuousOn e.continuousOn_symm).mul (h.1 e m)).mono k).integrableOn_compact c) (w2_m e) fun _ t=>r_2 _ (by
   simpa[e.right_inv t.1]using z e m _ (e.map_target t.1) fun v=>t.2 ⟨_,v,e.right_inv t.1⟩)
lemma fb :∀{n}(M:oM n)(P:oj M)(q:oV M->Euc n->Gr n),(∀e∈w2_a M,ContDiffOn ℝ 1 (q e) e.target)->(∀e∈w2_a M,∀f∈w2_a M,∀p∈e.source∩f.source,q e (e p)=pbG (w2_d (f∘e.symm) (e p)) (q f (f p)))->i5 M P (fun e x=>q4 (dG (q e) x))=0:=fun{n} M P q a b=>by
 let Z(j)(e:oV M)(y):=P.vW j (e.symm y)•q e y;have g{f:Euc n->Gr n}{x}(h:f=ᶠ[𝓝 x]0):q4 (dG f x)=0:=(by simp[dG,h.fderiv_eq];rfl);have c(j){e}(h:e∈w2_a M){x}(t:x∈e.target):ContDiffAt ℝ 1 (Z j e) x:=((n7 (P.z5 j) h t).of_le lT).smul ((a e h).contDiffAt (e.open_target.mem_nhds t));have d(j){e}(h:e∈w2_a M):ContinuousOn (fun x=>q4 (dG (Z j e) x)) e.target:=fun x t=>(continuousAt_pi.mp (show ContinuousAt (dG (Z j e)) x from tendsto_finsetSum univ fun _ _=>continuousAt_const.mul (((c j h t).fderiv_right (m:=0) tU).clm_apply w2_A).continuousAt) _).continuousWithinAt;refine(l3 P (fun j e x=>q4 (dG (Z j e) x)) (fun j _=>d j) fun e h x t=>by
      simpa[show(fun y=>∑j,Z j e y)=q e from rV fun _=>by simp[Z,<-sum_smul,P.z9],q4]
      using(rU (i4 univ (f:=fun j=>Z j e) fun j _=>(c j h t).differentiableAt sy) univ).trans (tE _ _ _)).trans (sQ fun j _=>?_);let e:=P.chart j
 rcases w2_k (P.z1 j)with⟨k,s⟩;let z:=e.target.indicator (Z j e);have o{y}(u:y∉e '' tsupport (P.vW j)):z=ᶠ[𝓝 y]0:=w2_s (k.isClosed.isOpen_compl.mem_nhds u) fun _ h=>indicator_apply_eq_zero.mpr fun t=>(by simp[Z,o5 fun m=>h ⟨_,m,e.right_inv t⟩]);have v{y}(t:y∈e.target):z=ᶠ[𝓝 y]Z j e:=w2_s (e.open_target.mem_nhds t) fun _ h=>indicator_of_mem h _
 have u:ContDiff ℝ 1 z:=contDiff_iff_contDiffAt.mpr fun y=>(by
  by_cases t:y∈e.target<;>[exact(c j (P.y2 j) t).congr_of_eventuallyEq (v t);exact w2_A.congr_of_eventuallyEq (o fun h=>t (s h))]);rw[kx P P ⟨fun _=>d j,fun f x r i p m=>by
  have w:Z j f=ᶠ[𝓝 (f p)]fun y=>pbG (w2_d (r∘f.symm) y) (Z j r ((r∘f.symm) y)):=w2_s (qq r.open_source m.1 m.2) fun y h=>(by
   change P.vW j _•_=pn (w2_d (r∘f.symm) y) (P.vW j (r.symm (r _))•_);rw[r.left_inv h.2,map_smul,show q f y=_ by simpa[f.right_inv h.1]using b f x r i _ ⟨f.map_target h.1,h.2⟩];rfl)
  rw[show dG (Z j f) (f p)=_ by
   simp only[dG,w.fderiv_eq];exact mJ (f:=Z j r) (gb x i m.1 m.2).1 (by
    rw[Function.comp_apply,f.left_inv m.1];exact(c j i (r.map_source m.2)).differentiableAt
     sy),gE];simp[f.left_inv m.1]⟩ j (fun _ _ _ m h=>g (w2_s (qq (isClosed_tsupport (f:=_)).isOpen_compl m h) fun _ l=>by simp[Z,o5 l.2])),w2_g (w2_m e) fun y t=>show q4 (dG (Z j e) y)=q4 (dG z y)by
   simp only[dG,(v t).fderiv_eq],<-gY (w2_m e) .univ (subset_univ _) fun _ _ t=>g (o fun h=>t (s h))];rcases k.isBounded.exists_pos_norm_le with⟨R,l,w⟩;let E(r)(y):=z y (univ.erase r);have p
   (r):=contDiff_pi.mp u (univ.erase r);have m(r):Integrable fun y=>w2_d (E r) y (sB n r):=(((p r).continuous_fderiv sy).clm_apply tc).integrable_of_hasCompactSupport
   (.of_support_subset_isCompact k fun y h=>by_contra fun t=>h (by
   have x:E r=ᶠ[𝓝 y](0:Euc _->ℝ):=(o t).mono fun _ l=>rU l _;change fderiv ℝ (E r) y _=0
   simp[x.fderiv_eq]));simp_rw[fun y=>i3 (u.differentiable sy y)];rw[r_5 _ fun r _=>(m r).integrableOn.const_mul _,sQ fun r _=>by
   rcases n with _|n<;>[exact r.elim0;rw[w2_i,nP r (g:=E r) l.le .univ (by simp) (fun _ _=>(p r).differentiable sy _) (m r).integrableOn fun _ x=>rU (o fun t=>x.not_ge (w _ t)).self_of_nhds _,sl]],sl]
def mi :∀(k){M:oM (4*k)},rq M->oV M->Euc (4*k)->ℝ:=fun k {_} c e x=>q4 (cwG (2*k) (c.y3 e) x)
lemma kg :∀{n}{M:oM n}(c:rq M){e f},e∈w2_a M->f∈w2_a M->∀{p},p∈e.source∩f.source->gj (f∘e.symm) (c.y3 e) (c.y3 f) (e p):=fun{_ _} c {e f} h i {_} p=>by
 rcases gb h i p.1 p.2 with⟨a,b⟩;exact⟨a,b,w2_s (qq f.open_source p.1 p.2) fun _ u v=>by
  simpa[e.right_inv u.1]using c.u9 e h f i _ ⟨e.map_target u.1,u.2⟩ v⟩
lemma gk :∀(k){M:oM (4*k)}(c:rq M),jN M (mi k c):=fun k {_} c=>⟨fun _ h _ x=>(continuousAt_pi.mp (io (kN c h x)).continuousAt _).continuousWithinAt,fun e h f i _ p=>by rw[mi,<-gq (kg c h i p) (qv c h p.1) (by simpa[e.left_inv p.1]using qv c i p.2),gE];simp[mi,e.left_inv p.1]⟩
lemma jc :∀(k)(M:oM (4*k))(P)(c),ez k M P c=i5 M P (mi k c):=fun _ _ P c=>sJ rfl fun i _=>ox _ (w2_g (w2_m _) fun _ x=>ox _ (j9 (Nat.mul_assoc 2 2 _).symm ((kN c (P.y2 i) x).differentiableAt iN)).symm)
lemma eU :∀(k)(M:oM (4*k))(P)(c),fy k M=((-1:ℝ)^k/(2*(2* Real.pi)^(2*k)))*ez k M P c:=fun k M P c=>by
 have n:Nonempty (oj M)/\Nonempty (rq M):=⟨⟨P⟩,⟨c⟩⟩;rw[fy,dif_pos n];congr 1;let R:=Classical.choice n.1;let b:=Classical.choice n.2;have a:=gk k b;have w(j){e}(h:e∈w2_a M):=((qx P j).comp_continuousOn e.continuousOn_symm).mul (a.1 e h);rw[jc,jc,(l3 R (fun j e x=>P.vW j (e.symm x)*mi k b e x) (fun j _=>w j) fun _ _ _ _=>by
  rw[<-sI,P.z9,r']).trans (sJ rfl fun j _=>kx R P ⟨fun _=>w j,fun e h f i _ p=>by change P.vW j _*_=_*(P.vW j _*_);rw[e.left_inv p.1,f.left_inv p.2,a.2 e h f i _ p];ring⟩ j fun e _ _ p u=>by simp[e.left_inv p,o5 u])];symm;rw[<-tx];let B(e)
  (s:ℝ)(y):=(1-s)•b.y3 e y+s•c.y3 e y;let F(e:oV M)(q:ℝ×_):=q4 (dG (csG (2*k) (b.y3 e) (c.y3 e) q.1) q.2);have f{e}(h:e∈w2_a M):ContinuousOn (F e) ((univ:Set ℝ)×ˢe.target):=fun q ⟨_,t⟩=>by
  let S(U:_->Gr (4*k)):=q8 U q;have m{U V}(u:S U)(v:S V):S (U*V):=contDiffAt_pi.mpr fun _=>.sum
   fun r _=>(w2_A.mul (contDiffAt_pi.mp u r)).mul (contDiffAt_pi.mp v _);have d{U}(u:S U):S fun r=>dG (fun x=>U (r.1,x)) r.2:=.sum fun j _=>m w2_A (((u.fderiv_right tU).clm_apply (w2_A (c:=((0:ℝ),sB _ j)))).congr_of_eventuallyEq ((mc (m:=1) u).mono fun r v=>ox (· (sB _ j)) ((v.differentiableAt sy).hasFDerivAt.comp r.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) r.1 r.2)).fderiv));let K(U:_->MG (4*k)):=∀p r,S (U · p r);have x{U V}(u:K U)(v:K V):K (U*V):=fun p
   r=>show S fun z=>∑j,U z p j*V z j r from .sum fun j _=>m (u p j) (v j r);have g{L:_->Euc (4* k)→L[ℝ]pZ (4*k)}(u:q8 L q):K fun z=>aM (fun _=>L z) z.2:=fun p _=>.sum fun _ _=>((eP p).contDiff.contDiffAt.comp q ((u.clm_apply w2_A).clm_apply w2_A)).smul w2_A;have l(z:rq M):=(kN z h t).comp q contDiffAt_snd;have A:=g (c_a (cS ((w2_A (c:=(1:ℝ))).sub contDiffAt_fst) (l b)) (cS contDiffAt_fst (l c)));have O:K fun z=>omM (B e z.1) z.2:=fun p r=>(d (A p r)).add
   (x A A p r);have Q(z):∀p r,S fun u=>(omM (B e u.1) u.2^z) p r:=Nat.rec (fun _ _=>w2_A) (fun _ i=>by simp_rw[r5];exact x i O) z;have C:S fun u=>csG (2*k) (b.y3 e) (c.y3 e) u.1
   u.2:=(ContDiffAt.sum fun p _=>x (U:=fun u=>aM (c.y3 e) u.2-aM (b.y3 e) u.2) (fun u v=>(g (l c) u v).sub (g (l b) u v)) (Q (2*k-1)) p p).congr_of_eventuallyEq (.of_forall fun _=>by
   simp only[csG,Matrix.trace,Matrix.diag];rfl);exact(continuousAt_pi.mp (d C).continuousAt _).continuousWithinAt
 let I:=Icc (0:ℝ) 1;have y(i):Integrable (fun q:ℝ×_=>P.vW i ((P.chart i).symm q.2)*F (P.chart i) q) ((volume.restrict I).prod (volume.restrict (P.chart i).target)):=(by
  let e:=P.chart i;rcases w2_k (P.z1 i)with⟨K,s⟩;rw[Measure.prod_restrict];exact qX
   ((((qx P i).comp_continuousOn (e.continuousOn_symm.comp continuousOn_snd fun _ h=>s h.2)).mul ((f (P.y2 i)).mono (prod_mono (subset_univ I) s))).integrableOn_compact (isCompact_Icc.prod K)) (measurableSet_Icc.prod (w2_m e)) fun _ h=>by
   simp[e,o5 fun u=>h.2 ⟨h.1.1,_,u,e.right_inv h.1.2⟩]);simp only[i5,<-sN]
 let v:ℝ:=↑(2*k);refine(sJ rfl fun i _=>by
  let e:=P.chart i;have m:=P.y2 i;have q(z):=fP m (qx P i) (P.z1 i)
   ((gk k z).1 _ m);exact((r4 _ _ _).symm.trans (ox (P.vG i*·) ((integral_sub (q c) (q b)).symm.trans ((w2_g (w2_m e) fun x t=>by
   rw[<-r4,show mi k c e x-mi k b e x=v*∫s in I,F e (s,x)by
    rw[integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le zero_le_one,<-intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s=>q4 (cwG (2*k) (B e s) x)) (f':=fun s=>v*F e (s,x)) (fun s _=>hasDerivAt_pi.mp (fm (kN b m t) (kN c m t) s) _) (((f m).comp (continuousOn_id.prodMk continuousOn_const) fun _ _=>⟨trivial,t⟩).intervalIntegrable.const_mul _)];rw[show B e 1=c.y3 e by ext;simp[B],show B e 0=b.y3 e by ext;simp[B]];rfl,<-tT,<-w2_i]).trans ((w2_i _ _).trans (ox (_*·) (integral_integral_swap (y i)).symm)))))).trans (by
   rw[tT,<-w2_i])).trans ?_;rw[<-sH,<-r_5 _ fun i _=>(y i).integral_prod_left.const_mul _];exact r_2 _ (integral_eq_zero_of_ae (.of_forall fun s=>fb M P (fun e=>csG (2*k) (b.y3 e) (c.y3 e) s) (fun _ h _ t=>((ii (kN b h t) (kN c h t) s).of_le lT).contDiffWithinAt) fun e h g i q p=>by
  have r(z:rq M):DifferentiableAt ℝ (z.y3 g) ((g∘e.symm) (e q)):=(by
   simpa[e.left_inv p.1]using qv z i p.2);simpa[e.left_inv p.1]using(fT (kg b h i p) (kg c h i p) (qv b h p.1) (qv c h p.1) (r b) (r c) s).symm))
lemma hZ :∀{k}{I:Type}[Fintype I](A:I->oM (4*k))(N:oM (4*k))(f:∀a,(A a).Carrier->N.Carrier)(s:I->ℝ),(∀a,s a=1\/s a=-1)->(∀a,ContMDiff (𝓡 (4*k)) (𝓡 (4*k)) ∞ (f a))->(∀a,Injective (f a))->(∀a b,a≠b->Disjoint (range (f a)) (range (f b)))->(∀q,∃a p,f a p=q)->(∀a p,∃L,L.toLinearMap= (mfderiv (𝓡 (4*k)) (𝓡 (4*k)) (f a) p).toLinearMap/\w2_o ((A a).orient p) L (N.orient (f a p)) (s a))->fy k N=∑a,s a*fy k (A a):=fun{k I _} A N f s _ m j d v o=>by
 let P(a):=Classical.choice (ig (A a));rcases ig N with⟨Q⟩;rcases g' N with⟨b⟩;let w
  (a)(i):=Function.extend (f a) ((P a).vW i) 0;have p1(a i):=(j a).extend_apply ((P a).vW i)
  0;have p0{a x}(h:a≠x)(i p):w a i (f x p)=0:=Function.extend_apply' _ _ _ fun⟨_,u⟩=>disjoint_left.mp (d a x h) ⟨_,u⟩ ⟨p,rfl⟩;have wc(a i):Continuous (w a i):=continuous_iff_isClosed.mpr fun S h=>(by
  rw[show w a i⁻¹'S=⋃x,f x '' (w a i∘f x⁻¹'S)from Set.ext fun q=>let⟨x,p,r⟩:=v q;⟨fun u=>mem_iUnion.mpr ⟨x,p,show w a i (f x p)∈S from r.symm▸u,r⟩,fun u=>let⟨_,_,t,e⟩:=mem_iUnion.mp u;e▸t⟩];exact isClosed_iUnion_of_finite fun x=>((h.preimage ((eq_or_ne a x).elim (fun e=>e▸by
   simpa[w,comp_def,p1]using qx (P a) i) fun e=>by
   simpa[comp_def,p0 e]using tc)).isCompact.image (m x).continuous).isClosed);have l{a p e g}(u:e∈w2_a (A a))(z:p∈e.source)(x:g∈w2_a N)(y:f a p∈g.source){L:_≃ₗ[ℝ]_}(r:L.toLinearMap= (mfderiv (𝓡 (4*k)) (𝓡 (4*k)) (f a) p).toLinearMap):(w2_d (g∘f a∘e.symm) (e p)).toLinearMap=
  (L.trans (q' x y)).toLinearMap.comp (q' u z).symm.toLinearMap:=(by
  rw[(jy u x z y (m a).contMDiffAt).2,<-r];rfl);rw[eU k N Q b,jc,l3 Q (fun(u:Σ x,Fin (P x).len) e x=>w u.1 u.2 (e.symm x)*mi k b e x) (fun u e h=>((wc u.1 u.2).comp_continuousOn e.continuousOn_symm).mul ((gk k b).1 e h)) fun e _ x _=>by
  rcases v (e.symm x)with⟨a,p,r⟩;rw[<-sI,<-r,Fintype.sum_sigma,sS a (fun _ _ h=>sQ fun _ _=>p0 h _ _) (by simp)];simp[w,p1,(P a).z9],Fintype.sum_sigma,sH]
 refine sJ rfl fun a _=>?_;have fo(g:oV N):=g.open_source.preimage (m a).continuous
 rcases gm (A a) (I:={e//e∈w2_a N}) (f a⁻¹'·.1.source) (fun u=>fo u.1) (fun p=>⟨⟨_,chart_mem_atlas _ _⟩,mem_chart_source _ _⟩) (·.1∘f a) (b.y3 ·.1) (fun u _ e _ h=>⟨(jy e u.2 h.2 h.1 (m a).contMDiffAt).1,let⟨L,r,_⟩:=o a _;show Bijective (w2_d _ _).toLinearMap from l e
  h.2 u.2 h.1 r▸(L.trans (q' u.2 h.1)).bijective.comp (q' e h.2).symm.bijective⟩) (fun u _ h=>kN b u.2 (u.1.map_source h)) (fun u z _ h=>⟨z.1∘u.1.symm,kg b u.2 z.2 h,w2_s ((fo u.1).mem_nhds h.1) fun _ r=>by simp[u.1.left_inv r]⟩)with⟨c,_,k1⟩;rw[eU k (A a) (P a) c,jc,i5,tT (s a)];congr 1;rw[sH];refine sJ rfl fun i _=>?_;let e:=(P a).chart i;have h:=(P a).y2 i;have T:=(P a).z1 i;rw[<-rW];exact m3
  Q e.open_target ((m a).continuous.comp_continuousOn e.continuousOn_symm) (fun _ u _ z q=>e.symm.injOn u z (j a q)) (fun r _ t u=>by
  have z:=(jy h (Q.y2 r) (e.map_target t) u (m a).contMDiffAt).1.differentiableAt iN
  rwa[e.right_inv t]at z) (fun r y t u=>by
  let g:=Q.chart r;let y0:=e.symm y;have t0:=e.map_target t;have x:=Q.y2 r;have q:f a y0∈g.source:=Q.z1 r u;change |qM _ y| *(w a i (g.symm (g (f a y0)))*q4 (cwG _ _ _))=_*_*((P a).vW i y0*q4 (cwG _ _ _));rw[g.left_inv q,show w a i _=_ from p1 a i y0]
  by_cases z:y0∈tsupport ((P a).vW i);swap;· simp[o5 z]
  rcases o a y0 with⟨L,n,p⟩;have c1:=k1 (2*k) ⟨g,x⟩ e h _ ⟨q,t0⟩;have c2:=l h t0 x q n
  rw[e.right_inv t]at c1 c2;change q4 _=qM (g∘f a∘e.symm) y*q4 _ at c1;rw[c1,show |qM (g∘f a∘e.symm) y| =_*_*qM (g∘f a∘e.symm) y by
   rw[qM,c2];exact gT (b:=s a*Q.vG r) _ (q' h t0) (L.trans (q' x q)) ((P a).z7 i _ z _ rfl) (by
    rcases p with⟨o,p⟩|⟨o,p⟩<;>rcases Q.z7 r (f a y0) u (q' x q) rfl with⟨v,l⟩|⟨v,l⟩<;>simp[w2_o,fk,o,v,p,l,r_1])];dsimp only[e,g,y0,comp_def];ring) (fun r q u n=>by
  change w a i _*_=0;rw[(Q.chart r).left_inv (Q.z1 r u)];by_cases z:∃p,f a p=q;swap
  · simp[w,Function.extend_apply' _ _ _ z]
  rcases z with⟨p,rfl⟩;rw[show w a i _=_ from p1 a i p,o5 fun t=>n ⟨_,e.map_source (T t),by
   simp[e.left_inv (T t)]⟩,ss]) fun r=>(fP h (((qx Q r).comp (m a).continuous).mul (qx (P a) i)) (fun _ u=>T (tsupport_mul_subset_right u)) ((gk k c).1 e h)).congr_fun
   (fun _ _=>rW _ _ _) (w2_m e)
lemma dz {k:ℕ} (M:ru (4*k)) (hM:IsEmpty M.Carrier):
    fy k M=0:=by
 rcases ig M with⟨P⟩;rcases g' M with⟨c⟩;simp[eU k M P c,ez,show∀e:oV M,e.target=∅ from fun e=>eq_empty_iff_forall_notMem.mpr fun x _=>hM.elim (e.symm x)]
lemma bF {k:ℕ} {M N:ru (4*k)}
    (f:M.Carrier->N.Carrier) (hf:Function.Bijective f)
    (ho:PreservesSmoothOrientation M.orient N.orient f):
    fy k M=fy k N:=by
 simpa using(hZ (fun _:Unit=>M) N (fun _=>f) 1 (by simp) (fun _=>ho.1) (fun _=>hf.1) (by simp) (fun q=>⟨(),hf.2 q⟩) fun _ p=>let⟨L,a,b⟩:=ho.2 p;⟨L,a,.inl ⟨rfl,b⟩⟩).symm
lemma eR {k:ℕ} {M N:ru (4*k)} (h:IsOrientedNeg M N):
    fy k N = -fy k M:=by
 rcases h with⟨f,b,m,r⟩;simpa using hZ (fun _:Unit=>M) N (fun _=>f) (-1) (by simp) (fun _=>m)
  (fun _=>b.1) (by simp) (fun q=>⟨(),b.2 q⟩) fun _ p=>let⟨L,a,c⟩:=r p;⟨L,a,.inr ⟨rfl,c⟩⟩
lemma eO {k:ℕ} {M N P:ru (4*k)}
    (h:IsOrientedDisjointUnion M N P):
    fy k P=fy k M+fy k N:=by
 rcases h with⟨f,g,b,m,n⟩;simpa using hZ (Bool.rec N M) P (Bool.rec g f) 1 (by simp) (Bool.rec n.1 m.1) (Bool.rec (fun _ _ e=>Sum.inr.inj (b.1 e)) fun _ _ e=>Sum.inl.inj (b.1 e)) (fun x y e=>disjoint_left.mpr fun _ ⟨_,u⟩⟨_,v⟩=>e (by
  cases x<;>cases y<;>[rfl;exact nomatch @b.1 (.inl _) (.inr _) (v.trans u.symm);exact nomatch @b.1 (.inl _) (.inr _) (u.trans v.symm);rfl])) (fun r=>by
  rcases b.2 r with⟨p|p,e⟩;exacts[⟨true,p,e⟩,⟨false,p,e⟩]) (Bool.rec (fun q=>let⟨L,a,c⟩:=n.2 q;⟨L,a,.inl ⟨rfl,c⟩⟩) fun p=>let⟨L,a,c⟩:=m.2 p;⟨L,a,.inl ⟨rfl,c⟩⟩)
abbrev qj:=@ClosedOrientedManifold
abbrev w3_m:=@Eventually.mono
abbrev w3_X:=@contDiffWithinAt_const
abbrev oX:=@LinearEquiv.ofBijective
abbrev n9:=@Module.Ray.someRayVector
abbrev oK:=@Module.Ray.someRayVector_ray
abbrev w3_q:=@fderiv ℝ inferInstance
abbrev o6:=@congrArg
abbrev p7:=@Finset.sum_eq_zero
abbrev qk:=@mul_eq_zero_of_left
abbrev qS:=@mul_eq_zero_of_right
abbrev qL:=@chart_mem_atlas
abbrev p6:=@mem_chart_source
abbrev pz:=@Matrix.mul_apply
abbrev w3_P:=@NormedAddCommGroup
abbrev pW:=@NormedSpace ℝ
abbrev qe:=@TopologicalSpace
abbrev n5:=@r_0
abbrev oR:=@Bijective
abbrev w3_l:=@ContinuousLinearMap.ext
abbrev pu:=@Fin.sum_univ_succ
abbrev oa:=@mfderiv
abbrev pG:=@tsupport
abbrev py:=@image_eq_zero_of_notMem_tsupport
abbrev rd (n:ℕ):=𝓡∂ (n+1)
abbrev nC:=@mem_range_self
abbrev w3_c {α : Sort*} (p:Prop):=@ite α p (Classical.propDecidable p)
abbrev qb (n:ℕ):=EuclideanHalfSpace (n+1)
abbrev qH (n:ℕ):=range (rd n)
abbrev ro {E F} [w3_P E] [pW E] [w3_P F] [pW F] (f:E->F):=ContDiffAt ℝ ∞ f
abbrev oe {n E} [w3_P E] [pW E] (f:Euc (n+1)->E):=fderivWithin ℝ f (qH n)
abbrev qU {n E} [w3_P E] [pW E] (f:Euc (n+1)->E):=ContDiffWithinAt ℝ ∞ f (qH n)
lemma qC {E F} [w3_P E] [pW E] [w3_P F] [pW F] (L:E →L[ℝ] F) {x}:ro L x:=L.contDiff.contDiffAt
lemma ol {E F} [w3_P E] [pW E] [w3_P F] [pW F] {f:E->F} {x} (h:ro f x):
 DifferentiableAt ℝ f x:=h.differentiableAt iN
lemma w3_e {d} {L:pZ d} (h:Injective L):oR L:=⟨h,LinearMap.injective_iff_surjective.mp h⟩
lemma w3_s {α β} [AddCommMonoid β] {t:Finset α} {f g : α -> β}
 (h:∀ x∈t,f x=g x):∑ x∈t,f x=∑ x∈t,g x:=sJ rfl h
lemma o7 {d} {f g:Euc d->Gr d} {x} (h:f =ᶠ[𝓝 x] g):dG f x=dG g x:=w3_s fun _ _=>by rw[h.fderiv_eq]
lemma qh {d} {f:Euc d->Gr d} {x} (h:f =ᶠ[𝓝 x] 0):dG f x=0:=(o7 h).trans<|p7 fun _ _=>by change _*w3_q (fun _=>(0:Gr d)) x _=0;simp
def qs {m n} (s:Fin m->Fin n):Euc n →L[ℝ] Euc m:=LinearMap.toContinuousLinearMap ⟨⟨(WithLp.toLp 2<|·∘s),fun _ _=>rfl⟩,fun _ _=>rfl⟩
def lr {m n} (s:Fin m->Fin n):Euc m →L[ℝ] Euc n:=∑ r,(eP r).smulRight (sB n (s r))
lemma ko {m n} (s:Fin m->Fin n) (u:Euc m) (l:Fin n):
 lr s u l=∑ r,u r*sB n (s r) l:=by
 rw[lr,_root_.sum_apply];exact(map_sum (eP l) _ univ).trans (by simp[eP])
lemma lW {d} (X:qw d) (y:Euc d) (n:ℕ):
 ∀ r s,nA (2*n) ((omM X y^n) r s):=by
 induction n with
 | zero=>intro r s t l;rw[r6,tK];split_ifs<;>[exact Pi.single_eq_of_ne (fun m=>l (by rw[m];rfl)) 1;rfl]
 | succ n I=>intro r s t l;rw[r5];exact(tE t univ _).trans<|p7 fun m _=>p7 fun w o=>(eq_or_ne w.card (2*n)).elim (fun _=>qS _<|gM X y m s _ (by have:=card_sdiff_add_card_eq_card (mem_powerset.mp o);omega)) fun c=>by simp[I r m w c]
lemma mg {d m p} (l:d<2*m) {s:Fin d->Fin p} (I:Injective s) {X:qw d}
 {Z:qw p} {z} (hX:ro X (qs s z))
 (hO:∀ y u n,qs s (Z y u n)=X (qs s y) (qs s u) (qs s n)):
 ∑ r,(omM Z z^m) (s r) (s r)=0:=by
 let L:=qs s;let J:=pn L;let S (V:MG p) (u:MG d):=∀ l,(∀ t,V (s l) (s t)=J (u l t))/\∀ t∉range s,V (s l) t=0
 have z0 {w} (n:w∉range s):L (sB _ w)=0:=tL fun r=>(ka w (s r)).trans (if_neg (n ⟨r,·⟩))
 have si {V} [AddCommMonoid V] (Q:_->V) (h:∀ w∉range s,Q w=0):
  ∑ w,Q w=∑ r,Q (s r):=(sum_subset (subset_univ _) fun _ _ r=>h _ fun⟨w,e⟩=>r (e▸mem_image_of_mem s (mem_univ w))).symm.trans (sum_image fun _ _ _ _=>(I ·))
 have M {V T u n} (d1:S V u) (d2:S T n):S (V*T) (u*n):=fun l=>have e t:(V*T) (s l) t=∑ w,J (u l w)*T (s w) t:=(si _ fun _ n=>qk ((d1 l).2 _ n) _).trans (w3_s fun _ _=>by rw[(d1 l).1])
  ⟨fun t=>(e _).trans<|(w3_s fun w _=>(d2 w).1 t▸(gN L _ _).symm).trans (map_sum J _ _).symm,fun t n=>(e t).trans<|p7 fun w _=>by simp[(d2 w).2 t n]⟩
 have e y:S (aM Z y) (aM X (L y)):=fun l=>have o w t:Z y (sB _ w) t (s l)=X (L y) (L (sB _ w)) (L t) l:=o6 (· l) (hO ..)
  ⟨fun t=>by
   have n u:L (sB _ (s u))=sB d u:=tL fun r=>by
    change sB _ (s u) (s r)=_;simp[I.eq_iff]
   rw[aM,aM,map_sum J];exact(si _ fun _ r=>by rw[o,z0 r];simp).trans (w3_s fun r _=>by
    rw[J.map_smul,o,n,n,show J (e1 r)=e1 (s r) from(i2 L r).trans ((sS (s r) (fun _ _ q=>by change sB _ _ (s r)•_=0;simp[q.symm]) (by simp)).trans (by change sB _ _ (s r)•_=_;simp))]),
   fun _ n=>p7 fun _ _=>by rw[o,z0 n];simp⟩
 have T:S (omM Z z) (omM X (L z)):=fun l=>⟨fun t=>by
  have o:=mJ (qC L) (ol (lX hX l t));simp only[L.fderiv,show ∀ y,pbG L (aM X (L y) l t)=aM Z y (s l) (s t) from fun y=>((e y l).1 t).symm]at o
  exact(congrArg₂ _ o ((M (e z) (e z) l).1 t)).trans (J.map_add ..).symm,fun t n=>by simp[omM,dM,qh (.of_forall fun y=>(e y l).2 t n),(M (e z) (e z) l).2 t n]⟩
 have Q n:S (omM Z z^n) (omM X (L z)^n):=by
  induction n with
  | zero=>exact fun l=>⟨fun t=>by simp[tK,I.eq_iff,apply_ite J,show J 1=1 from gL L],fun _ n=>Matrix.one_apply_ne (n ⟨l,·⟩)⟩
  | succ _ o=>exact r5 (omM Z z) _▸r5 (omM X _) _▸M o T
 exact p7 fun r _=>((Q m r).1 r).trans<|(o6 J<|rV fun t=>lW X _ m r r t (by have:=t.card_le_univ;simp at this;omega)).trans J.map_zero
def mQ {d p} (m:Euc p →L[ℝ] Euc d) (n:Euc d →L[ℝ] Euc p):
 pZ d →L[ℝ] pZ p:=((compL ℝ _ _ _).flip m).comp (compL ℝ _ _ _ n)
def mM {d p} (m:Euc p →L[ℝ] Euc d) (n:Euc d →L[ℝ] Euc p):
 (Euc d →L[ℝ] pZ d) →L[ℝ] Euc p →L[ℝ] pZ p:=((compL ℝ _ _ _).flip m).comp (compL ℝ _ _ _ (mQ m n))
def kB {a b} (A:qw a) (B:qw b):qw (a+b):=fun z=>mM (qs (Fin.castAdd b)) (lr (Fin.castAdd b)) (A (qs (Fin.castAdd b) z))+mM (qs (Fin.natAdd a)) (lr (Fin.natAdd a)) (B (qs (Fin.natAdd a) z))
lemma k_c {a b} {A:qw a} {B:qw b} {z} (u:ro A (qs (Fin.castAdd b) z)) (v:ro B (qs (Fin.natAdd a) z)):ro (kB A B) z:=let f {D P} [rD D] [pW D] [rD P] [pW P] (m:P →L[ℝ] D) (n:D →L[ℝ] P) {g:_->D →L[ℝ] D →L[ℝ] D} (h:ro g z):ro (fun y=>(((compL ℝ _ _ _).flip m).comp (compL ℝ _ _ _ (((compL ℝ _ _ _).flip m).comp (compL ℝ _ _ _ n)))) (g y)) z:=(qC _).comp z h;c_a (f _ _ (u.comp z (qC _))) (f _ _ (v.comp z (qC _)))
lemma ll {a b} (x:Euc (a+b)):lr (Fin.castAdd b) (qs (Fin.castAdd b) x)+lr (Fin.natAdd a) (qs (Fin.natAdd a) x)=x:=tL fun r=>by
 simp only[PiLp.add_apply,ko,ka,qs,mul_ite,sf,sl];exact(Fin.sum_univ_add fun l=>if r=l then x l else 0).symm.trans (by simp)
lemma kw {a b} (x:Euc a) (y:Euc b):
 qs (Fin.castAdd b) (lr (Fin.castAdd b) x+lr (Fin.natAdd a) y)=x/\qs (Fin.natAdd a) (lr (Fin.castAdd b) x+lr (Fin.natAdd a) y)=y:=
 have ne (r:Fin a) (l:Fin b):Fin.castAdd b r≠Fin.natAdd a l:=fun c=>by
  have:=o6 Fin.val c;dsimp at this;omega
 ⟨tL fun r=>by change lr _ x _+lr _ y _=_;simp[ko,Fin.castAdd_inj,ne],tL fun r=>by
   change lr _ x _+lr _ y _=_;simp[ko,Fin.natAdd_inj,fun l=>(ne l r).symm]⟩
lemma l5 {a b} {X:Euc a->Euc a} {Y:Euc b->Euc b} {A1 A2:qw a}
 {B1 B2:qw b} {z:Euc (a+b)} (d1:gj X A1 A2 (qs (Fin.castAdd b) z))
 (d2:gj Y B1 B2 (qs (Fin.natAdd a) z)):gj (fun w=>lr (Fin.castAdd b) (X (qs (Fin.castAdd b) w))+lr (Fin.natAdd a) (Y (qs (Fin.natAdd a) w))) (kB A1 B1) (kB A2 B2) z:=by
 let p:=qs (m:=a) (Fin.castAdd b);let q:=qs (m:=b) (Fin.natAdd a);let i:=lr (n:=a+b) (Fin.castAdd b);let j:=lr (n:=a+b) (Fin.natAdd a);have k1 u v:p (i u+j v)=u:=(kw u v).1;have k2 u v:q (i u+j v)=v:=(kw u v).2;let T w:=i (X (p w))+j (Y (q w));have O:=inter_mem (p.continuous.continuousAt.preimage_mem_nhds (inter_mem (mc (m:=2) d1.1) d1.2.2)) (q.continuous.continuousAt.preimage_mem_nhds (inter_mem (mc (m:=2) d2.1) d2.2.2));have J:w3_q T =ᶠ[𝓝 z] fun w=>mQ p i (w3_q X (p w))+mQ q j (w3_q Y (q w)):=w3_m O fun w ⟨⟨(m:ContDiffAt ℝ 2 X _),_⟩,(n:ContDiffAt ℝ 2 Y _),_⟩=>((i.hasFDerivAt.comp w ((m.differentiableAt sz).hasFDerivAt.comp w p.hasFDerivAt)).add (j.hasFDerivAt.comp w ((n.differentiableAt sz).hasFDerivAt.comp w q.hasFDerivAt))).fderiv
 have I:Injective (w3_q T z):=(injective_iff_map_eq_zero _).mpr fun w m=>by
  have n:i (w3_q X _ (p w))+j (w3_q Y _ (q w))=0:=(o6 (fun S:pZ _=>S w) J.self_of_nhds).symm.trans m;rw[<-ll w,show p w=0 from(map_eq_zero_iff _ d1.2.1.1).mp ((k1 ..).symm.trans ((o6 p n).trans p.map_zero)),show q w=0 from(map_eq_zero_iff _ d2.2.1.1).mp ((k2 ..).symm.trans ((o6 q n).trans q.map_zero)),i.map_zero,j.map_zero,sj]
 refine⟨((qC i).comp _ (d1.1.comp _ (qC p))).add ((qC j).comp _ (d2.1.comp _ (qC q))),w3_e I,w3_m (inter_mem O J.eventually_nhds) fun w ⟨⟨⟨(m:ContDiffAt ℝ 2 X _),a2⟩,(n:ContDiffAt ℝ 2 Y _),b2⟩,(e:w3_q T =ᶠ[𝓝 w] _)⟩ l=>w3_l fun t=>?_⟩
 have d r:w3_q T w r=i (w3_q X (p w) (p r))+j (w3_q Y (q w) (q r)):=o6 (fun S:pZ _=>S r) e.self_of_nhds;change w3_q T w (i _+j _)=i (A2 (p (T w)) (p (w3_q T w l)) (p (w3_q T w t)))+j (B2 (q (T w)) (q (w3_q T w l)) (q (w3_q T w t)))+w3_q (w3_q T) w l t;rw[d,d l,d t,o6 (fun S:_ →L[ℝ] pZ _=>S l t) (e.fderiv_eq.trans (((mQ p i).hasFDerivAt.comp w (((m.fderiv_right tU).differentiableAt sy).hasFDerivAt.comp w p.hasFDerivAt)).add ((mQ q j).hasFDerivAt.comp w (((n.fderiv_right tU).differentiableAt sy).hasFDerivAt.comp w q.hasFDerivAt))).fderiv),add_apply,add_apply];dsimp only[T,mQ,compL_apply,flip_apply,ContinuousLinearMap.comp_apply];rw[add_add_add_comm,<-i.map_add,<-j.map_add];simp only[k1,k2]
 exact congrArg₂ (i · + j ·) (o6 (· (p t)) (a2 (p l))) (o6 (· (q t)) (b2 (q l)))
set_option maxHeartbeats 400000 in
lemma bW {k a b:ℕ} (hk:1≤k) (ha:1≤a) (hb:1≤b)
    (A:ru a) (B:ru b)
    (P:ru (a+b)) (hP:IsOrientedProduct A B P)
    (Q:ru (4*k)) (hab:a+b=4*k) (hQ:Q=hab▸P):
    fy k Q=0:=by
 let _:=hk;subst hQ;rcases hP with ⟨F,h,M,R⟩;let f:=ofBijective F h
 rcases g' A with ⟨C⟩;rcases g' B with ⟨E⟩
 let p:=qs (m:=a) (Fin.castAdd b);let q:=qs (m:=b) (Fin.natAdd a);let i:=lr (n:=a+b) (Fin.castAdd b);let j:=lr (n:=a+b) (Fin.natAdd a);have k1 x y:p (i x+j y)=x:=(kw x y).1;have k2 x y:q (i x+j y)=y:=(kw x y).2;have c:Continuous f.symm:=(M.continuous.homeoOfEquivCompactToT2 (f:=f)).symm.continuous;let u (x:A.Carrier×B.Carrier):=chartAt (Euc a) x.1;let v (x:A.Carrier×B.Carrier):=chartAt (Euc b) x.2;let g x y:=i (u x (f.symm y).1)+j (v x (f.symm y).2);let U x:=f.symm ⁻¹' ((u x).source ×ˢ (v x).source);have o x:IsOpen (U x):=((u x).open_source.prod (v x).open_source).preimage c;let Z x:=kB (C.y3 (u x)) (E.y3 (v x));have N x y (r:y∈U x):ro (C.y3 (u x)) (p (g x y))/\ro (E.y3 (v x)) (q (g x y)):=⟨(C.u8 _ (qL _ _)).contDiffAt ((u x).open_target.mem_nhds ((k1 ..).symm▸(u x).map_source r.1)),(E.u8 _ (qL _ _)).contDiffAt ((v x).open_target.mem_nhds ((k2 ..).symm▸(v x).map_source r.2))⟩
 have G {d} {X:qj d} (D:eN X) {x y r:X.Carrier}
  (s:r∈(chartAt (Euc d) x).source) (t:r∈(chartAt (Euc d) y).source):
  gj (chartAt _ y∘(chartAt _ x).symm) (D.y3 _) (D.y3 _) (chartAt _ x r):=let a:=chartAt (Euc d) x;let m:=gb (qL _ x) (qL _ y) s t
  ⟨m.1,m.2,w3_m ((a.isOpen_inter_preimage_symm (chartAt _ y).open_source).mem_nhds ⟨a.map_source s,(a.left_inv s).symm▸t⟩) fun _ n w=>by
   simpa[a,a.right_inv n.1] using D.u9 a (qL _ x) _ (qL _ y) _
    ⟨a.map_target n.1,n.2⟩ w⟩
 rcases gm P U o (fun _=>⟨_,p6 _ _,p6 _ _⟩) g Z
  (fun x e W y ⟨⟨r,s⟩,t⟩=>by
   let H z:=f ((u x).symm (p z),(v x).symm (q z));let L:=e∘H
   have Y {w} (n:w∈U x):L (g x w)=e w:=by
    simp[L,H,g,k1,k2,(u x).left_inv n.1,(v x).left_inv n.2]
   have d {z} (m:p z∈(u x).target) (n:q z∈(v x).target):
    ContMDiffAt (𝓡 _) (𝓡 _) ∞ H z:=M.contMDiffAt.comp z
     ((((kY (qL _ x.1)).contMDiffAt ((u x).open_target.mem_nhds m)).comp z (qC p).contMDiffAt).prodMk (((kY (qL _ x.2)).contMDiffAt ((v x).open_target.mem_nhds n)).comp z (qC q).contMDiffAt))
   have S:∀ᶠ z in 𝓝 (g x y),ro L z:=let m:p (g x y)∈_:=(k1 ..).symm▸(u x).map_source r
    let n:q (g x y)∈_:=(k2 ..).symm▸(v x).map_source s
    w3_m (inter_mem (inter_mem (((u x).open_target.preimage p.continuous).mem_nhds m) (((v x).open_target.preimage q.continuous).mem_nhds n)) ((d m n).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by simpa[H,g,k1,k2,(u x).left_inv r,(v x).left_inv s] using
       t))))
     fun z ⟨⟨m,n⟩,l⟩=>contMDiffAt_iff_contDiffAt.mp
      (((pB W).contMDiffAt (e.open_source.mem_nhds l)).comp z (d m n))
   have D {d X} [qe X] [rA (Euc d) X] [IsManifold (𝓡 d) ∞ X]
    {m z:X} (n:z∈(chartAt (Euc d) m).source) {O:X->_} (hO:ContMDiff (𝓡 d) (𝓡 _) ∞ O)
    (hy:O z=y) {J:Euc d →L[ℝ] _} {T} (hJ:HasFDerivAt T J (chartAt _ m z))
    (hT:T (chartAt _ m z)=g x y) (hL:∀ l,H (T l)=O ((chartAt _ m).symm l)) l:=by
    let s:=chartAt (Euc d) m;rw[<-hT]at S
    have z0:=o6 (· l) ((ol S.self_of_nhds).hasFDerivAt.comp _ hJ).fderiv
    have z2:MDifferentiableAt (𝓡 d) (𝓡 (a+b)) O (s.symm (s z)):=hO.mdifferentiableAt iN;have z3:=kH (qL _ m) (s.map_source n)
    rw[show L∘T=e∘O∘s.symm from rV fun w=>o6 e (hL w),<-mfderiv_eq_fderiv,mfderiv_comp (s z) (show MDifferentiableAt (𝓡 _) (𝓡 _) e (O (s.symm _)) by
      rw[s.left_inv n,hy];exact qN W t) (z2.comp (s z) z3),mfderiv_comp (s z) z2 z3,Function.comp_apply,s.left_inv n,hy,hT,n5]at z0
    exact z0.symm
   have I:Injective (w3_q L (g x y)):=(injective_iff_map_eq_zero _).mpr fun w z=>by
    rw[<-ll w,map_add,D r (M.comp (contMDiff_id.prodMk contMDiff_const)) (f.apply_symm_apply y) (i.hasFDerivAt.add_const _) rfl (fun _=>by
       dsimp only[H,u,Function.comp_apply];rw[k1,k2,(v x).left_inv s];rfl),D s (M.comp (contMDiff_const.prodMk contMDiff_id)) (f.apply_symm_apply y) (j.hasFDerivAt.const_add _) rfl (fun _=>by
       dsimp only[H,v,Function.comp_apply];rw[k1,k2,(u x).left_inv r];rfl)]at z
    have l:=Prod.mk.inj<|(R (f.symm y).1 (f.symm y).2).1.1 (a₁:=(_,_)) (a₂:=(0,0))<|((map_eq_zero_iff _ (ff W t).1.1).mp ((map_add (oa (𝓡 (a+b)) (𝓡 (a+b)) e y) _ _).trans z)).trans (sj (0:TangentSpace (𝓡 (a+b)) y)▸congrArg₂ (· + ·) (ContinuousLinearMap.map_zero _).symm (ContinuousLinearMap.map_zero _).symm)
    rw[<-ll w,(map_eq_zero_iff _ (ff (qL _ x.1) r).2.1).mp l.1,(map_eq_zero_iff _ (ff (qL _ x.2) s).2.1).mp l.2]
    exact(congrArg₂ (· + ·) i.map_zero j.map_zero).trans (sj 0)
   rcases gl S (w3_e I) with ⟨l,_,J,hl,_,_,hJ,B,_⟩
   have V:g x∘e.symm =ᶠ[𝓝 (e y)] J:=w3_m ((e.isOpen_inter_preimage_symm (((i.continuous.comp_continuousOn ((u x).continuousOn.comp c.fst.continuousOn fun _=>And.left)).add (j.continuous.comp_continuousOn ((v x).continuousOn.comp c.snd.continuousOn fun _=>And.right))).isOpen_inter_preimage (o x) Metric.isOpen_ball)).mem_nhds ⟨e.map_source t,Set.mem_preimage.mpr ((e.left_inv t).symm▸⟨⟨r,s⟩,Metric.mem_ball_self hl⟩)⟩) fun _ ⟨m,n,d⟩=>
    ((Y n).trans (e.right_inv m)▸(B _ d).2).symm
   rcases hJ _ (Y ⟨r,s⟩▸(B _ (Metric.mem_ball_self hl)).1) with ⟨m,n⟩
   exact⟨m.congr_of_eventuallyEq V,by simpa only[w3_q,V.fderiv_eq]using n⟩)
  (fun x y r=>k_c (N x y r).1 (N x y r).2)
  (fun x y z ⟨r,s⟩=>⟨_,l5 ((k1 (u x (f.symm z).1) (v x (f.symm z).2)).symm▸G C r.1 s.1) ((k2 (u x (f.symm z).1) (v x (f.symm z).2)).symm▸G E r.2 s.2),w3_m ((o x).mem_nhds r) fun _ n=>by
    dsimp only[Function.comp_apply,g,i,j]
    rw[(kw ..).1,(kw ..).2,(u x).left_inv n.1,(v x).left_inv n.2]⟩)
  with ⟨D,_,hD⟩
 suffices ∀{d} (X:qj d) (t:d=4*k) (O:eN X),(∀ e∈atlas _ _,∀ z∈e.target,q4 (cwG (2*k) (O.y3 e) z)=0)->fy k (t▸X)=0 from this P hab D fun e S z l=>by
  let y:=e.symm z;let x:=f.symm y;have m:y∈U x:=⟨p6 _ _,p6 _ _⟩;refine(e.right_inv l▸hD (2*k) x e S y ⟨m,e.map_target l⟩).trans (qS _ ?_)
  change (∑ r,(omM (Z x) _^_) r r) univ=0;rw[Fin.sum_univ_add,mg (by omega) (Fin.castAdd_injective a b) (N x y m).1 (fun _ _ _=>k1 ..),mg (by omega) (Fin.natAdd_injective b a) (N x y m).2 (fun _ _ _=>k2 ..),sj]
  rfl
 rintro _ X rfl O l;rcases ig X with ⟨T⟩;rw[eU k X T O,jc,i5]
 exact qS _<|p7 fun r _=>qS _<|(r_4 (T.chart r).open_target.measurableSet fun z s=>qS _ (l _ (T.y2 r) z s)).trans
  (integral_zero ..)
def w3_i {n}:Euc n →L[ℝ] Euc (n+1):=LinearMap.toContinuousLinearMap
 ⟨⟨eC 0,fun _ _=>tL (Fin.cases (sj 0).symm fun _=>rfl)⟩,fun _ _=>tL (Fin.cases (sl _).symm fun _=>rfl)⟩
def w3_t {n}:Euc (n+1) →L[ℝ] Euc n:=qs Fin.succ
lemma qO {n} (r:Fin n):w3_i (sB n r)=sB (n+1) r.succ:=tL<|Fin.cases (by simp[w3_i,eC]) fun _=>by simp[w3_i,eC,Pi.single_apply,Fin.succ_inj]
lemma qB {n} (v:Euc (n+1)):v=v 0•sB (n+1) 0+w3_i (w3_t v):=tL<|Fin.cases (by simp[w3_i,eC]) fun r=>by simp[r.succ_ne_zero];rfl
lemma pE {n} {v:Euc (n+1)} (h:v 0=0):w3_i (w3_t v)=v:=by
 conv_rhs=>rw[qB v,h,s4,sh]
lemma w3_8 {n} {x:Euc (n+1)}:x∈qH n↔0≤x 0:=by
 rw[qH,range_modelWithCornersEuclideanHalfSpace];rfl
lemma pT {n} (y:Euc n):w3_i y∈qH n:=w3_8.mpr tU
lemma n8 {n} {x:Euc (n+1)} (h:0<x 0):qH n∈𝓝 x:=w3_m ((isOpen_lt tc (eP 0).continuous).mem_nhds h) fun _ m=>w3_8.mpr m.le
lemma p9 {n E} [w3_P E] [pW E] {f:Euc (n+1)->E} {x} (h:0<x 0):
 oe f x=w3_q f x:=fderivWithin_of_mem_nhds (n8 h)
lemma qp {n E} [w3_P E] [pW E] {f:Euc (n+1)->E} {x} (h:qU f x)
 (m:x∈qH n):qU (oe f) x:=h.fderivWithin_right (m:=∞) (rd n).uniqueDiffOn tU m
lemma pg {n E} [w3_P E] [pW E] {f:Euc (n+1)->E} {y} (h:qU f (w3_i y)):
 HasFDerivAt (f∘w3_i) ((oe f (w3_i y)).comp w3_i) y:=(h.differentiableWithinAt iN).hasFDerivWithinAt.comp_hasFDerivAt y w3_i.hasFDerivAt
  (.of_forall pT)
lemma q1 {n E} [w3_P E] [pW E] {f:Euc (n+1)->E} {y} (h:qU f (w3_i y)):
 ro (f∘w3_i) y:=contDiffWithinAt_univ.mp (h.comp y w3_i.contDiff.contDiffWithinAt fun _ _=>pT _)
lemma w3_d {n} {T:pZ (n+1)} (h:∀ u,T (w3_i u) 0=0):
 T.toLinearMap.det=T (sB _ 0) 0*(w3_t.comp (T.comp w3_i)).toLinearMap.det:=by
 rw[<-LinearMap.det_toMatrix (sB _),<-gZ,Matrix.det_succ_row_zero,pu,add_eq_left.mpr (p7 fun _ _=>by simp[rn,<-qO,h]),Fin.val_zero,r6,r',<-LinearMap.det_toMatrix (sB n),<-gZ]
 exact o6 (fun M:MR n=>_*M.det) (Matrix.ext fun _ _=>by
  dsimp only[Matrix.submatrix_apply,rn,n5];rw[Fin.succAbove_zero,<-qO];rfl)
lemma w3_p {n T} [Fintype T] {w:T->ℝ} (s:∑ i,w i=1) {f g:T->Euc n->Euc n}
 {C:T->qw n} {k:Euc n->Euc n} {y} (c:ro k y) (b:oR (w3_q k y))
 (h:∀ i,w i≠0->ro (g i) (k y)/\oR (w3_q (g i) (k y))/\f i =ᶠ[𝓝 y] g i∘k) (u):
 (w3_q k y).comp ((∑ i,w i•iH (f i) (C i) y) u)=
  ((∑ i,w i•iH (g i) (C i) (k y)) (w3_q k y u)).comp (w3_q k y)+w3_q (w3_q k) y u:=
 w3_l fun r=>by
  simp only[add_apply,n5,FunLike.coe_sum,tE,smul_apply,map_sum,map_smul];rw[<-s3 ℝ (w3_q (w3_q k) y u r),<-s,sum_smul,<-sL]
  refine w3_s fun i _=>?_;by_cases z:w i=0;· simp[z]
  rcases h i z with ⟨d,m,e⟩;rw[<-sT];refine o6 _ (m.1 ?_)
  have j:w3_q (f i) =ᶠ[𝓝 y] fun a=>(w3_q (g i) (k a)).comp (w3_q k a):=w3_m (inter_mem e.eventually_nhds (inter_mem (mc (m:=1) c) (c.continuousAt.preimage_mem_nhds (mc (m:=1) d)))) fun a ⟨(t:f i =ᶠ[𝓝 a] _),(p:ContDiffAt ℝ 1 _ _),(q:ContDiffAt ℝ 1 _ _)⟩=>t.fderiv_eq.trans
     (fderiv_comp a (q.differentiableAt sy) (p.differentiableAt sy))
  have P {F:Euc n->_} {a} (B:oR (w3_q F a)) p q:w3_q F a (iH F (C i) a p q)=
   C i (F a) (w3_q F a p) (w3_q F a q)+w3_q (w3_q F) a p q:=o6 (fun L:pZ n=>L _) (iQ B).2
  have l:=P (show oR (w3_q (f i) y) from j.self_of_nhds.symm▸m.comp b) u r;rw[j.self_of_nhds,e.self_of_nhds,o6 (fun L:_ →L[ℝ] pZ n=>L u r) (j.fderiv_eq.trans (((ol (d.fderiv_right tU)).hasFDerivAt.comp y (ol c).hasFDerivAt).clm_comp (ol (c.fderiv_right tU)).hasFDerivAt).fderiv)]at l;rw[map_add,P m];exact l.trans ((rZ ..).symm.trans (add_right_comm ..))
def pU {n} (f:Euc (n+1)->Euc (n+1)) (A:qw (n+1)):
 qw (n+1):=fun x=>let J:=oe f x
 (compL ℝ _ _ _ J.inverse).comp (((compL ℝ _ _ _).flip J).comp ((A (f x)).comp J)+oe (oe f) x)
def qJ {n} (A:qw (n+1)) (x:Euc (n+1)):MG (n+1):=Matrix.of (fun i j=>∑ r,e1 r*oe (aM A · i j) x (sB _ r))+aM A x*aM A x
lemma w3_a {n} {A:qw (n+1)} {x} (h:qU A x) (i j):qU (aM A · i j) x:=.sum fun _ _=>((qC (eP i)).comp_contDiffWithinAt x ((h.clm_apply w3_X).clm_apply w3_X)).smul
  w3_X
lemma w3_y {n m} (M:1≤m) {A:qw (n+1)} {B:qw n} {g:Euc n->ℝ} {y}
 (hA:qU A (w3_i y)) (hg:ro g y)
 (ht:∀ᶠ z in 𝓝 y,∀ u w,A (w3_i z) (w3_i u) (w3_i w)=w3_i (B z u w))
 (hn:∀ᶠ z in 𝓝 y,∀ u,A (w3_i z) (w3_i u) (sB _ 0) 0=w3_q g z u):
 (qJ A (w3_i y)^m).trace (univ.erase 0)=q4 (cwG m B y):=by
 let P:=pn (w3_i (n:=n))
 have E0:∀ k,∑ j,(w3_i (sB n j)).ofLp k•e1 j=Fin.cases 0 e1 k:=Fin.cases
  (p7 fun _ _=>s4 ..) fun r=>(sS r (fun _ _ q=>by change sB n _ r•_=0;simp[q.symm]) (by simp)).trans
   (by change sB n r r•_=_;simp)
 have E k:P (e1 k)=Fin.cases 0 e1 k:=(i2 w3_i k).trans (E0 k)
 let W (z:Euc n):Matrix _ _ (Gr n):=fun i j=>∑ l,A (w3_i z) (w3_i (sB n l)) (sB _ j) i•e1
   l
 have a z i j:P (aM A (w3_i z) i j)=W z i j:=by
  rw[aM,map_sum P,pu];simp only[P.map_smul,E,Fin.cases_zero,s5,sh,Fin.cases_succ,<-qO];rfl
 let R:=Matrix.of (fun i j=>dG (W · i j) y)+W y*W y
 have K r:∀ i j,P ((qJ A (w3_i y)^r) i j)=(R^r) i j:=by
  induction r with
  | zero=>intro i j;by_cases e:i=j<;>[simp[e,show P 1=1 from gL (w3_i (n:=n))];simp[Matrix.one_apply_ne e]]
  | succ _ I=>
    intro i j;have pm:∀ u v,P (u*v)=P u*P v:=gN w3_i
    simp only[r5,pz,map_sum P,pm,I];refine w3_s fun l _=>o6 (_ * ·) ?_
    have d:=((P.hasFDerivAt.comp y (pg (w3_a hA l j))).congr_of_eventuallyEq (.of_forall fun z=>(a z l j).symm)).fderiv;simp only[qJ,R,Matrix.add_apply,Matrix.of_apply,pz,map_add,map_sum P,pm,a,pu,E,Fin.cases_zero,ss,sh,Fin.cases_succ,<-qO]
    exact o6 (· + _) (w3_s fun t _=>o6 (e1 t * ·) (o6 (fun L:_ →L[ℝ] Gr n=>L (sB n t)) d).symm)
 have p (j:Fin n):(W · 0 j.succ) =ᶠ[𝓝 y] 0:=w3_m ht fun _ h=>p7 fun _ _=>by rw[<-qO j,h];exact s4 ..
 have v (i j:Fin n):(W · i.succ j.succ) =ᶠ[𝓝 y] (aM B · i j):=w3_m ht fun _ h=>w3_s fun _ _=>by rw[<-qO j,h];rfl
 have Z:∀ j,R 0 j=0:=Fin.cases (by
  have o:q9 (W y 0 0):=kk _ fun l _ u r=>qS _ (rh l u r)
  change dG (W · 0 0) y + ∑ k,W y 0 k*W y k 0=0
  rw[(o7 (w3_m (inter_mem hn (mc (m:=1) hg)) fun _ ⟨h,(c:ContDiffAt ℝ 1 g _)⟩=>(w3_s fun _ _=>o6 (·•e1 _) (h _)).trans (mo (c.differentiableAt sy)).symm)).trans (nj ((qC (gCL n)).comp y hg)),pu,show W y 0 0*W y 0 0=0 from rV fun _=>CharZero.eq_neg_self_iff.mp (rU (gP o o) _)]
  simp[(p _).self_of_nhds]) fun j=>by simp[R,pz,qh (p j),pu,(p _).self_of_nhds]
 have S r:∀ i j:Fin n,(R^r) i.succ j.succ=(omM B y^r) i j:=by
  induction r with
  | zero=>exact fun _ _=>by simp[tK,Fin.succ_inj]
  | succ _ I=>
    intro i j;rw[r5,r5,pz,pu,Z,sl,sh]
    exact w3_s fun l _=>congrArg₂ _ (I i l) (by
     simp[R,omM,dM,pz,pu,(p _).self_of_nhds,o7 (v l j),(v _ _).self_of_nhds])
 obtain⟨r,rfl⟩:=Nat.exists_eq_add_of_le' M
 have u t:(List.ofFn fun j:Fin n=>if j∈t then e1 j else 1).prod=eS t:=by
  simpa[pbG,eS,ka] using it (eS t)
 let w:=(qJ A (w3_i y)^(r+1)).trace
 refine(show pbG w3_i w univ=w (univ.erase 0) from(tE (univ:Finset (Fin n)) (univ:Finset (Finset (Fin (n+1)))) _).trans<| (sS (univ.erase 0) (fun s _ h=>by
   dsimp only[Pi.smul_apply,smul_eq_mul];simp only[List.ofFn_succ,List.prod_cons,E0,Fin.cases_zero,Fin.cases_succ]
   exact(em (0∈s)).elim (fun z=>by rw[if_pos z,ss];exact sl _) fun z=>by
    rw[if_neg z,r',show(List.ofFn fun j:Fin n=>if j.succ∈s then e1 j else 1).prod= eS (univ.filter (Fin.succ ·∈s)) by simpa using u (univ.filter (Fin.succ ·∈s))]
    exact qS _<|Pi.single_eq_of_ne (fun e=>h<|Finset.ext<|Fin.cases (by simp[z]) fun j=>by simpa using Finset.ext_iff.mp e.symm j) 1) (by simp)).trans<|by
   dsimp only[Pi.smul_apply,smul_eq_mul];rw[List.ofFn_succ,List.prod_cons,if_neg (notMem_erase 0 _),r',o6 (fun f:Fin n->Gr n=>(List.ofFn f).prod) (rV fun j=>(if_pos (mem_erase.mpr ⟨j.succ_ne_zero,mem_univ _⟩)).trans (show _=e1 j by rw[E0];rfl)),show(List.ofFn (e1 (n:=n))).prod=eS univ by simpa using u univ];change w (univ.erase 0)*eS (n:=n) univ univ=w (univ.erase 0)
   rw[eS,Pi.single_eq_same,sf]).symm.trans
   (rU ((map_sum P (fun i=>(qJ A (w3_i y)^(r+1)) i i) univ).trans ((w3_s fun i _=>K _ i i).trans<|(pu _).trans<|(add_eq_right.mpr (by
     rw[pow_succ',pz];exact p7 fun _ _=>qk (Z _) _)).trans (w3_s fun j _=>S _ j j))) univ)
lemma pK {n W} [qe W] [rA (qb n) W] [IsManifold (rd n) ∞ W]
 {e:t5 W (qb n)} (h:e∈atlas _ W) {p} (m:p∈e.source):
 p∈(rd n).boundary W↔(rd n) (e p) 0=0:=by
 change (rd n).IsBoundaryPoint p↔_;simp only[ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,(rd n).isInteriorPoint_iff_of_mem_atlas iN h m,e.extend_target,interior_inter,(e.open_target.preimage (rd n).continuous_symm).interior_eq,interior_range_modelWithCornersEuclideanHalfSpace,Set.mem_inter_iff,Set.mem_preimage,e.extend_coe,Function.comp_apply,(rd n).left_inv,e.map_source m,tz,Set.mem_ofPred,not_lt];exact(w3_8.mp (nC _)).ge_iff_eq'
lemma pQ {n W} [qe W] [rA (qb n) W] [IsManifold (rd n) ∞ W]
 {p:W} {e f:t5 W (qb n)} (g:e∈atlas _ W) (h:f∈atlas _ W) (u:p∈e.source)
 (v:p∈f.source):let I:=rd n;let L:=I.extendCoordChange e f;let J:=oe L (I (e p))
 qU L (I (e p))/\oR J/\oR (oa I (𝓡 (n+1)) (I∘e) p)/\J.comp (oa I (𝓡 (n+1)) (I∘e) p)=oa I (𝓡 (n+1)) (I∘f) p/\(p∈I.boundary W->(∀ w,J (w3_i w) 0=0)/\0<J (sB _ 0) 0):=by
 intro I L J;have a {k} (s:k∈atlas _ W):=mdifferentiable_of_mem_atlas (I:=I) s;have D {k} (s:k∈atlas _ W) (q:p∈k.source):oa I (𝓡 _) (I∘k) p=oa I I k p:=(I.hasMFDerivAt.comp p ((a s).mdifferentiableAt q).hasMFDerivAt).mfderiv.trans (id_comp _);let E:=(a g).mfderiv u;let F:=(a h).mfderiv v
 have c:qU L _:=I.contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas g)
  (IsManifold.subset_maximalAtlas h) u v
 have d:MDifferentiableAt I I (f∘e.symm) (e p):=((e.left_inv u).symm ▸(a h).mdifferentiableAt v).comp _ (((a g).2 _ (e.map_source u)).mdifferentiableAt (e.open_target.mem_nhds (e.map_source u)))
 have C:J.comp (oa I (𝓡 _) (I∘e) p)=oa I (𝓡 _) (I∘f) p:=by
  rw[D g u,D h v];dsimp only[oa];rw[<-EventuallyEq.mfderiv_eq (w3_m (e.open_source.mem_nhds u) fun _ s=>o6 f (e.left_inv s):(f∘e.symm)∘e =ᶠ[𝓝 p] f),mfderiv_comp p d ((a g).mdifferentiableAt u)];congr 1;exact w3_l fun _=>by simp only[mfderiv,d,↓reduceIte];rfl
 have B:oR J:=(show J=F.toContinuousLinearMap.comp E.symm.toContinuousLinearMap from w3_l fun w=>by
   have r:=o6 (· (E.symm w)) C;rw[D g u,D h v]at r
   exact o6 J (E.apply_symm_apply w)▸r)▸F.bijective.comp E.symm.bijective
 refine⟨c,B,(D g u).symm▸E.bijective,C,fun b=>?_⟩
 let x:=I (e p);have z:=(pK g u).mp b;have y:=pE z;have m0:I.symm (w3_i (w3_t x))=e p:=by rw[y,I.left_inv]
 have G w:J (w3_i w) 0=0:=by
  have q:eP 0 ∘ L∘w3_i =ᶠ[𝓝 (w3_t x)] (0:Euc n->ℝ):=w3_m
   (((e.isOpen_inter_preimage_symm f.open_source).preimage (I.continuous_symm.comp w3_i.continuous)).mem_nhds ⟨show I.symm _∈_ from m0.symm▸e.map_source u,show e.symm (I.symm _)∈_ by rw[m0,e.left_inv u];exact v⟩)
   fun s ⟨l,r⟩=>(pK h r).mp ((pK g (e.map_target l)).mpr (by rw[e.right_inv l,Function.comp_apply,I.right_inv (pT s)];rfl))
  have r:oe L (w3_i (w3_t x)) (w3_i w) 0=0:=o6 (· w) (((eP 0).hasFDerivAt.comp _ (pg (y.symm▸c:qU L _))).fderiv.symm.trans (q.fderiv_eq.trans (fderiv_const_apply (0:ℝ))))
  rwa [y]at r
 refine⟨G,lt_of_le_of_ne ?_ (left_ne_zero_of_mul (w3_d G▸iD B)).symm⟩
 let k (t:ℝ):=x+t•sB (n+1) 0
 have dk:HasDerivWithinAt k (sB _ 0) (Set.Ici 0) 0:=by
  simpa[k] using((hasDerivWithinAt_id (0:ℝ) _).smul_const (sB (n+1) 0)).const_add x
 have _:=nhdsWithin_Ioi_neBot (tU:(0:ℝ)≤0)
 refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp ((eP 0).hasFDerivAt
  |>.comp_hasDerivWithinAt 0 (((by simpa[k] using(c.differentiableWithinAt iN).hasFDerivWithinAt:
   HasFDerivWithinAt L J _ (k 0))).comp_hasDerivWithinAt 0 dk fun r (t:0≤r)=>w3_8.mpr (by change 0≤x.ofLp 0+r*(sB _ 0).ofLp 0;rw[z,ka,if_pos rfl];linarith)))).mono_left (nhdsWithin_mono 0 fun _ (t:_∈Set.Ioi 0)=>⟨t.le,t.ne'⟩))
  (w3_m (self_mem_nhdsWithin (s:=Set.Ioi 0)) fun _ (t:0<_)=>?_)
 rw[slope_def_field];change 0≤(L (k _) 0-L (k 0) 0)/_;rw[show L (k 0) 0=0 by
  simp only[k,s4,sj];change (I (f (e.symm (I.symm x)))).ofLp 0=0
  rw[I.left_inv,e.left_inv u];exact(pK h v).mp b,su,su]
 exact div_nonneg (w3_8.mp (nC _)) t.le
lemma n6 {d} {U V:Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
 (B:Module.Basis (Fin d) ℝ V) (E:U ≃ₗ[ℝ] V) (o) {s:ℝ}
 (h:(s=1/\Orientation.map (Fin d) E o=B.orientation)\/(s = -1/\Orientation.map (Fin d) E o = -B.orientation)):
 ∃ m:s•B.det.compLinearMap E.toLinearMap≠0,rayOfNeZero ℝ _ m=o:=by
 have m0:B.det.compLinearMap E.toLinearMap≠0:=fun z=>B.det_ne_zero
  (AlternatingMap.ext fun v=>(o6 B.det (rV fun _=>E.apply_symm_apply _)).symm.trans (AlternatingMap.congr_fun z (E.symm∘v)))
 have q a (e:Orientation.map (Fin d) E o=a):Orientation.map (Fin d) E.symm a=o:=e▸(fk E E.symm o).symm.trans ((o6 (Orientation.map (Fin d) · o) (LinearEquiv.ext E.symm_apply_apply)).trans (o6 (· o) (Orientation.map_refl _)))
 have p:rayOfNeZero ℝ _ m0=Orientation.map (Fin d) E.symm B.orientation:=(Orientation.map_apply (Fin d) E.symm B.det B.det_ne_zero).symm
 refine⟨smul_ne_zero (by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩<;>norm_num) m0,?_⟩
 rcases h with ⟨rfl,e⟩|⟨rfl,e⟩<;>refine .trans ?_ (q _ e)
 · exact(by simp only[s3]:_=rayOfNeZero ℝ _ m0).trans p
 · exact(r_9 rfl _ _ m0).trans
    ((o6 (-·) p).trans (Orientation.map_neg ..).symm)
lemma nn {n} (D:pZ n):
 (sB (n+1)).det (Fin.cons (-sB _ 0) fun r=>w3_i (D (sB n r))) = -D.toLinearMap.det:=by
 set v:Fin (n+1)->Euc (n+1):=Fin.cons (-sB _ 0) fun r=>w3_i (D (sB n r))
 rw[Module.Basis.det_apply,Matrix.det_succ_row_zero,pu,add_eq_left.mpr (p7 fun r _=>by
   rw[show((sB (n+1)).toMatrix v 0 r.succ:ℝ)=0 from rfl,sl,ss]),Fin.val_zero,r6,r',show((sB (n+1)).toMatrix v 0 0:ℝ) = -1 by
   change (-sB (n+1) 0).ofLp 0 = -1;simp,<-LinearMap.det_toMatrix (sB n),<-gZ,
  neg_one_mul];exact o6 (-Matrix.det ·) (Matrix.ext fun _ _=>by
  simp only[Matrix.submatrix_apply,Fin.succAbove_zero];rfl)
lemma qm {d} {s:Set (Euc d)} (m:MeasurableSet s) {f:Euc d->Euc d}
 (D:∀ x∈s,DifferentiableAt ℝ f x) (I:InjOn f s) {g h:Euc d->ℝ}
 (z:∀ y∉f '' s,g y=0) (i:IntegrableOn h s)
 (e:∀ x∈s,|(w3_q f x).toLinearMap.det| * g (f x)=h x):
 Integrable g/\∫ y,g y=∫ x in s,h x:=have F x k:=(D x k).hasFDerivAt.hasFDerivWithinAt
 ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m F I g).mpr (i.congr_fun (fun x k=>(e x k).symm) m)).integrable_of_forall_notMem_eq_zero z,(setIntegral_eq_integral_of_forall_compl_eq_zero z).symm.trans ((integral_image_eq_integral_abs_det_fderiv_smul volume m F I g).trans (r_4 m e))⟩
lemma w3_x {n X W} [qe X] [rA (Euc n) X] [IsManifold (𝓡 n) ∞ X]
 [qe W] [rA (qb n) W] [IsManifold (rd n) ∞ W] {e:t5 W (qb n)}
 (g:e∈atlas _ W) {k:t5 X (Euc n)} (h:k∈atlas _ X) {j:X->W}
 (c:ContMDiff (𝓡 n) (rd n) ∞ j) (i:∀ p,Injective (oa (𝓡 n) (rd n) j p))
 (b:∀ p,j p∈(rd n).boundary W) {z} (u:z∈k.target) (v:j (k.symm z)∈e.source):
 let I:=rd n;let f:=w3_t∘I∘e∘j∘k.symm
 ro f z/\oR (w3_q f z)/\w3_i (f z)=I (e (j (k.symm z)))/\∀ l,oa I (𝓡 (n+1)) (I∘e) (j (k.symm z)) (oa (𝓡 n) I j (k.symm z) (oa (𝓡 n) (𝓡 n) k.symm z l))
   = w3_i (w3_q f z l):=by
 intro I f;have s:ro f z:=(qC w3_t).comp z<|contMDiffAt_iff_contDiffAt.mp<|I.contMDiff.contMDiffAt.comp z<|((pB (I:=I) g).contMDiffAt (e.open_source.mem_nhds v)).comp
   z<|c.contMDiffAt.comp z ((kY h).contMDiffAt (k.open_target.mem_nhds u))
 have o:w3_i∘f =ᶠ[𝓝 z] (I∘e)∘j∘k.symm:=w3_m ((k.isOpen_inter_preimage_symm (e.open_source.preimage c.continuous)).mem_nhds ⟨u,v⟩) fun _ m=>pE ((pK g m.2).mp (b _))
 have q l:oa I (𝓡 _) (I∘e) _ (oa (𝓡 n) I j _ (oa (𝓡 n) (𝓡 n) k.symm z l))=
  w3_i (w3_q f z l):=by
  have r:=o6 (· l) (o.fderiv_eq.symm.trans (fderiv_comp z w3_i.differentiableAt (ol s)))
  have d:MDifferentiableAt (𝓡 n) I j (k.symm z):=c.mdifferentiableAt iN
  rwa [<-mfderiv_eq_fderiv,mfderiv_comp z (I.hasMFDerivAt.mdifferentiableAt.comp _ ((mdifferentiable_of_mem_atlas (I:=I) g).mdifferentiableAt v)) (d.comp _ (kH h u)),mfderiv_comp z d (kH h u),w3_i.fderiv]at r
 have J:Injective (w3_q f z):=fun _ _ r=>(k.right_inv u▸(ff h (k.map_target u)).2.1:Injective _) (i _ ((pQ g g v v).2.2.1.1 ((q _).trans (r▸(q _).symm))));exact⟨s,w3_e J,o.self_of_nhds,q⟩
lemma oY {n} (m:ℕ) {A:qw (n+1)} {x} (s:x∈qH n) (c:qU A x):
 qU (fun z=>(qJ A z^m).trace) x:=by
 have M {f g:_->Gr (n+1)} (a:qU f x) (b:qU g x):qU (fun z=>f z*g z) x:=contDiffWithinAt_pi.mpr fun u=>.sum fun t _=>(w3_X.mul (contDiffWithinAt_pi.mp a t)).mul (contDiffWithinAt_pi.mp b (u \ t))
 have p q:∀ a b,qU (fun z=>(qJ A z^q) a b) x:=by
  induction q with
  | zero=>exact fun _ _=>w3_X
  | succ _ I=>
    intro a b;simp only[r5,qJ,pz,Matrix.add_apply,Matrix.of_apply];exact .sum fun _ _=>M (I a _) ((ContDiffWithinAt.sum fun _ _=>M w3_X ((qp (w3_a c _ b) s).clm_apply w3_X)).add (.sum fun _ _=>M (w3_a c _ _) (w3_a c _ b)))
 exact .sum fun a _=>p m a a
lemma mP {n} {f:Euc (n+1)->Gr (n+1)} {K:Set (Euc (n+1))} (c:IsCompact K)
 (s:K⊆qH n) (z:∀{x},x∉K->f =ᶠ[𝓝 x] 0)
 (d:∀ x∈qH n,ContDiffWithinAt ℝ 1 f (qH n) x):
 ∫ x in {x|0<x 0},q4 (dG f x) = -∫ y,f (w3_i y) (univ.erase 0):=by
 obtain⟨C,b⟩:=c.exists_bound_of_continuousOn fun x m=>((d x (s m)).fderivWithin_right (m:=0) (rd n).uniqueDiffOn tU (s m)).continuousWithinAt.mono s
 rcases c.isBounded.exists_pos_norm_le with ⟨R,_,q⟩
 exact fD (by linarith:0≤R+1) (le_max_right C 0)
  (fun x m=>(d x (w3_8.mpr m)).continuousWithinAt.mono fun _=>w3_8.mpr)
  (fun x m=>(d x (w3_8.mpr m.le)).contDiffAt (n8 m)) (fun x (m:0<x 0) l=>(em (x∈K)).elim (fun k=>by
    have e:oe f x=fderiv ℝ f x:=p9 m;dsimp only[w2_d];rw[<-e];refine(le_opNorm (oe f x) _).trans ?_
    rw[show‖sB (n+1) l‖=1 by simp[kV],sf]
    exact le_max_of_le_left (b x k)) fun k=>by
    simp[show fderiv ℝ f x=0 from(z k).fderiv_eq.trans (fderiv_const_apply (0:Gr _))])
  fun x m=>(z fun k=>by linarith [q x k]).self_of_nhds
lemma jq {s b p d:ℝ} (S:s=1\/s = -1) (B:b=1\/b = -1) (P:p=1\/p = -1)
 (h:0<b*p*(s * -d)) : |d| = s*(-b*p)*d:=
 have u : |s*(-b*p)| = 1:=by
  rcases S with rfl|rfl<;>rcases B with rfl|rfl<;>rcases P with rfl|rfl<;>norm_num
 by rw[<-r' |d|,<-u,<-abs_mul];exact abs_of_pos (by rwa [show s*(-b*p)*d= b*p*(s * -d) by ring])
set_option maxHeartbeats 400000 in
lemma c' {k:ℕ} (hk:1≤k) {M N:ru (4*k)}
    (h:OrientedBordant M N):fy k M=fy k N:=by
 let n:=4*k;let I:=rd n;let H:Set (Euc (n+1)):={x|0<x 0};let u0:Finset (Fin (n+1)):=univ.erase 0;have oH:IsOpen H:=isOpen_lt tc (eP 0).continuous
 rcases h with ⟨W,_,_,_,_,_,oW,sW,iM,iN0,i0,bd,hM,hN⟩
 choose ec hc Uc Uo pc Us oc ho using sW
 rcases fG I Uc Uo (fun p=>⟨p,pc p⟩) with ⟨_,iw,w,hw,_,ws,w1⟩
 let e i:=ec (iw i);have E i:e i∈atlas _ W:=hc (iw i);have K0 i:pG (w i)⊆(e i).source:=(ws i).trans (Us (iw i));have ks {i p} (m:w i p≠0):p∈(e i).source:=K0 i (subset_tsupport _ m);let f a b:Euc (n+1)->_:=I.extendCoordChange (e a) (e b);let q a (x:Euc (n+1)):=(e a).symm (I.symm x);let T a:Set _:=I.symm ⁻¹' (e a).target;have oT a:IsOpen (T a):=(e a).open_target.preimage I.continuous_symm;let S a:=qH n∩T a
 have np {L:pZ (n+1)} (m:∀ u,L (w3_i u) 0=0) v:L v 0=v 0*L (sB _ 0) 0:=by
  conv_lhs=>rw[qB v]
  simp[m]
 have Im {a x} (m:x∈S a):q a x∈(e a).source/\I (e a (q a x))=x/\(q a x∈I.boundary W↔x 0=0):=have r:=(o6 I ((e a).right_inv m.2)).trans (I.right_inv m.1)
  ⟨(e a).map_target m.2,r,by have t:=pK (E a) ((e a).map_target m.2);rwa [r]at t⟩
 have ov {a b x} (m:x∈S a) (p:q a x∈(e b).source):
  f a b x∈S b/\q b (f a b x)=q a x/\f b a (f a b x)=x/\(f a b x 0=0↔x 0=0):=⟨⟨nC _,show I.symm (I (e b _))∈_ by rw[I.left_inv];exact(e b).map_source p⟩,show(e b).symm (I.symm (I (e b (q a x))))=_ by rw[I.left_inv,(e b).left_inv p],show I (e a ((e b).symm (I.symm (I (e b (q a x))))))=_ by
    rw[I.left_inv,(e b).left_inv p,(Im m).2.1],
   (pK (E b) p).symm.trans (Im m).2.2⟩
 have tj a b {x} (m:x∈S a) (p:q a x∈(e b).source):qU (f a b) x/\oR (oe (f a b) x)/\(x 0=0->(∀ u,oe (f a b) x (w3_i u) 0=0)/\0<oe (f a b) x (sB _ 0) 0):=by
  rcases Im m with ⟨s,r,t⟩;rcases pQ (E a) (E b) s p with ⟨c,d,_,_,l⟩
  rw[r]at c d l;exact⟨c,d,l∘t.mpr⟩
 have sm i a {x} (m:x∈S a):qU (w i∘q a) x:=(contMDiffWithinAt_iff_contDiffWithinAt.mp ((((hw i).comp_contMDiffOn (kY (E a))) _ m.2).comp x ((I.contMDiffOn_symm x m.1).mono inter_subset_left) fun _=>And.right)).mono_of_mem_nhdsWithin
  (inter_mem_nhdsWithin _ ((oT a).mem_nhds m.2))
 have nz i {a x} (t:x∈T a) (m:q a x∉pG (w i)):∀ᶠ z in 𝓝 x,q a z∉pG (w i):=(((e a).continuousOn_symm.continuousAt ((e a).open_target.mem_nhds t)).comp I.continuous_symm.continuousAt).preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds m)
 have sp {X} [w3_P X] [pW X] i a {x} (s:x∈S a) {l:_->X}
  (g:q a x∈pG (w i)->qU l x):qU (fun z=>w i (q a z)•l z) x:=(em _).elim (fun m=>(sm i a s).smul (g m)) fun m=>w3_X.congr_of_eventuallyEq
   (nhdsWithin_le_nhds (w3_m (nz i s.2 m) fun _ u=>smul_eq_zero_of_left (py u) _))
   (smul_eq_zero_of_left (py m) _)
 let s i:ℝ:=w3_c (oc (iw i)=sO (n+1)) 1 (-1)
 have hs i:s i=1\/s i = -1:=(em _).imp (if_pos ·) (if_neg ·)
 have u1 i (a:ℝ):s i*(s i*a)=a:=by rcases hs i with r|r<;>simp[r]
 have wo i {p} (m:p∈pG (w i)) (L:TangentSpace I p ≃ₗ[ℝ] _) (r):
  (s i=1/\Orientation.map _ L (oW p)=sO (n+1))\/(s i = -1/\Orientation.map _ L (oW p) = -sO (n+1)):=ho (iw i) p (ws i m) L r▸((sB _).orientation_eq_or_eq_neg (oc (iw i))).elim
   (fun c=>.inl ⟨if_pos c,c⟩) fun c=>.inr ⟨if_neg (sO _ |>.ne_neg_self<|·.symm.trans c),c⟩
 let j0 a c x:ℝ:=oe (f a c) x (sB _ 0) 0;let g i x:ℝ:=(∑ r,w r (q i x)*Real.log (j0 i r x^2+x 0^2))/2;have cg i {x} (m:x∈S i):qU (g i) x:=(ContDiffWithinAt.sum fun r _=>sp r i m fun l=>((((qC (eP 0)).comp_contDiffWithinAt x ((qp (tj i r m (K0 r l)).1 m.1).clm_apply w3_X)).pow 2).add ((eP 0).contDiff.contDiffWithinAt.pow 2)).log<|(eq_or_ne (x 0) 0).elim (fun z=>by simpa[z] using((tj i r m (K0 r l)).2.2 z).2.ne') fun z=>(add_pos_of_nonneg_of_pos (tv _) (sq_pos_of_ne_zero z)).ne').div_const 2
 have eg i j {x} (m:x∈S i) (z:x 0=0) (p:q i x∈(e j).source):
  g i x=g j (f i j x)+Real.log (j0 i j x):=by
  rcases ov m p with ⟨l,k,_,z0⟩
  rw[show Real.log (j0 i j x)=(∑ r,w r (q i x)*Real.log (j0 i j x^2))/2 by
   rw[<-sI,w1,r',Real.log_pow];norm_num,<-add_div,<-sL]
  refine o6 (· / 2) (w3_s fun r _=>?_);rw[k,<-r2,z,z0.mpr z];simp only[zero_pow sz,sj]
  by_cases a:q i x∈pG (w r);swap;· simp[py a]
  rcases Im m with ⟨c,o,_⟩;rcases (pQ (E i) (E j) c p).2.2.1.2 (sB _ 0) with ⟨u,hu⟩
  have d {a b} t1 t2:oe (f a b) _ (oa I (𝓡 _) (I∘e a) _ u)=_:=o6 (· u) (pQ (E a) (E b) t1 t2).2.2.2.1
  have t:=(tj j r l (k.symm▸K0 r a)).2.2 (z0.mpr z);have e1:=d c p;have e2:=d c (K0 r a);rw[o,hu]at e1 e2
  rw[show j0 i r x=j0 j r (f i j x)*j0 i j x from(o6 (· 0) (e2.trans ((d p (K0 r a)).symm.trans (o6 _ e1.symm)))).trans ((np t.1 _).trans (rX ..)),mul_pow,Real.log_mul (sq_pos_of_pos t.2).ne' (sq_pos_of_pos ((tj i j m p).2.2 z).2).ne']
 let Ai i:qw (n+1):=fun x=>(oe (g i) x).smulRight ((eP 0).smulRight (sB _ 0));let A j:qw (n+1):=fun x=>∑ i,w i (q j x)•pU (f j i) (Ai i) x
 have cA j {x} (m:x∈S j):qU (A j) x:=.sum fun i _=>sp i j m fun p=>by
  rcases tj j i m (K0 i p) with ⟨c,b,_⟩;have J:=qp c m.1
  let L:=compL ℝ (Euc (n+1)) (Euc (n+1)) (Euc (n+1))
  exact((qC L).comp_contDiffWithinAt x ((il b).comp_contDiffWithinAt x J)).clm_comp
   ((((qC L.flip).comp_contDiffWithinAt x J).clm_comp ((((qp (cg i (ov m (K0 i p)).1) (nC _)).smulRight w3_X).comp x c fun _ _=>nC _).clm_comp J)).add (qp J m.1))
 let O a b:={x∈T a|q a x∈(e b).source};have oO a b:IsOpen (O a b):=((e a).isOpen_inter_preimage_symm (e b).open_source).preimage I.continuous_symm;let U a b:=O a b∩H;have oU a b:IsOpen (U a b):=(oO a b).inter oH;have mU {a b z} (m:z∈U a b):z∈S a:=⟨w3_8.mpr m.2.le,m.1.1⟩
 have Um {a b z} (m:z∈U a b):f a b z∈U b a/\f b a (f a b z)=z:=let⟨l,r,t,z⟩:=ov (mU m) m.1.2
  ⟨⟨⟨l.2,r.symm▸(Im (mU m)).1⟩,(w3_8.mp l.1).lt_of_ne' (m.2.ne'<|z.mp ·)⟩,t⟩
 have gA j i {z} (m:z∈U j i):gj (f j i) (A j) (A i) z:=by
  have c {a b u} (l:u∈U a b):ro (f a b) u/\oR (w3_q (f a b) u):=let t:=tj a b (mU l) l.1.2;⟨t.1.contDiffAt (n8 l.2),p9 (f:=f a b) l.2▸t.2.1⟩
  have p {L D u} (l:u∈H):pU L D u=iH L D u:=have o:oe L =ᶠ[𝓝 u] w3_q L:=w3_m (oH.mem_nhds l) fun _=>p9
   by dsimp only[pU,iH];rw[o.self_of_nhds,(p9 (f:=oe L) l).trans o.fderiv_eq]
  refine⟨(c m).1,(c m).2,w3_m ((oU j i).mem_nhds m) fun y l=>?_⟩
  have d:=(Um l).1;have r:=(ov (mU l) l.1.2).2.1;simp only[A,p l.2,p d.2,r]
  exact w3_p (w1 _) (c l).1 (c l).2 fun t u=>have a:_∈U i t:=⟨⟨d.1.1,r.symm▸ks u⟩,d.2⟩
   ⟨(c a).1,(c a).2,w3_m ((oU j i).mem_nhds l) fun _ b=>o6 (I∘e t) (ov (mU b) b.1.2).2.1.symm⟩
 let C j x:=(qJ (A j) x^(2*k)).trace
 have oq {j x} (m:x∈H):C j x=cwG (2*k) (A j) x:=o6 (fun M:MG (n+1)=>(M^(2*k)).trace) (Matrix.ext fun a b=>by
   dsimp only[qJ,omM,dM,dG,Matrix.add_apply,Matrix.of_apply]
   exact o6 (· + _) (w3_s fun r _=>o6 (e1 r * ·) (o6 (fun L:_ →L[ℝ] _=>L _) (p9 m))))
 let X a b:=w3_t∘f a b∘w3_i;let D a b:=w3_i ⁻¹' O a b;have oD a b:IsOpen (D a b):=(oO a b).preimage w3_i.continuous
 have hX a b {z} (m:z∈D a b):ro (X a b) z/\oR (w3_q (X a b) z)/\w3_i (X a b z)=f a b (w3_i z)/\∀ r,oe (f a b) (w3_i z) (w3_i r)=w3_i (w3_q (X a b) z r):=by
  have l {u} (t:u∈D a b):=pE ((ov ⟨pT u,t.1⟩ t.2).2.2.2.mpr rfl)
  rcases tj a b ⟨pT z,m.1⟩ m.2 with ⟨c,d,p⟩;have u:=(qC w3_t).comp z (q1 c)
  have j r:oe (f a b) (w3_i z) (w3_i r)=w3_i (w3_q (X a b) z r):=by
   have t:=o6 (· r) ((pg c).fderiv.symm.trans ((EventuallyEq.fderiv_eq (w3_m ((oD a b).mem_nhds m) fun _ v=>(l v).symm)).trans (fderiv_comp z w3_i.differentiableAt (ol u))))
   rwa [n5,n5,w3_i.fderiv]at t
  have v:=w3_d (p rfl).1▸iD d
  rw[show w3_t.comp ((oe (f a b) (w3_i z)).comp w3_i)=w3_q (X a b) z from w3_l fun r=>by
   rw[n5,n5,j];rfl]at v
  exact⟨u,gB (right_ne_zero_of_mul v),l m,j⟩
 let J j:qw n:=fun y=>∑ i,w i (q j (w3_i y))•iH (X j i) 0 y
 have bdy j {y} (t:w3_i y∈T j):
  C j (w3_i y) u0=q4 (cwG (2*k) (J j) y)/\ro (J j) y:=by
  have a:=eventually_all.mpr fun i=>show ∀ᶠ z in 𝓝 y,let a:=w i (q j (w3_i z))
   let R:=pU (f j i) (Ai i) (w3_i z)
   (∀ u v,a•R (w3_i u) (w3_i v)=a•w3_i (iH (X j i) 0 z u v))/\∀ u,a*R (w3_i u) (sB _ 0) 0=a*w3_q (g j∘w3_i) z u from by
   by_cases r:q j (w3_i y)∈pG (w i);swap
   · exact w3_m (w3_i.continuous.continuousAt.preimage_mem_nhds (nz i t r)) fun _ m=>⟨fun _ _=>by simp[py m],fun _=>by simp[py m]⟩
   refine w3_m ((oD j i).mem_nhds ⟨t,K0 i r⟩) fun z m=>?_
   let G u:=oe (f j i) (w3_i u);rcases tj j i ⟨pT z,m.1⟩ m.2 with ⟨c1,b1,o⟩
   rcases o rfl with ⟨t0,p0⟩;rcases hX j i m with ⟨c2,b2,_,jr⟩
   have dJ:=pg (qp c1 (pT z))
   have rl u v:G z (pU (f j i) (Ai i) (w3_i z) (w3_i u) v)=
    Ai i (f j i (w3_i z)) (G z (w3_i u)) (G z v)+w3_q (G · v) z u:=(o6 (fun L:pZ _=>L _) (iQ b1).2).trans<|o6 (_ + ·)<|(o6 (fun L:_ →L[ℝ] pZ _=>L u v) dJ.fderiv).symm.trans (nD dJ.differentiableAt v u).symm
   refine⟨fun u v=>o6 (_•·) (b1.1 ?_),fun u=>o6 (_ * ·) (mul_right_cancel₀ p0.ne' ?_)⟩
   · have d:=ol (c2.fderiv_right tU);have l:=rl u (w3_i v)
     dsimp only[w3_q]at l
     rw[show Ai i _ _ (G z (w3_i v))=0 by
       change (oe (g i) (f j i (w3_i z)) (G z (w3_i u))•(eP 0).smulRight (sB (n+1) 0))
        (G z (w3_i v))=0
       rw[smul_apply,ContinuousLinearMap.smulRight_apply,jr v,show(eP 0) (w3_i _)=0 from rfl,s4,s5],sh,
      EventuallyEq.fderiv_eq (w3_m ((oD j i).mem_nhds m) fun _ l=>(hX j i l).2.2.2 v),i7 w3_i (f:=(w3_q (X j i) · v)) ((apply ℝ (Euc n) v).differentiableAt.comp z d) u,nD d v u]at l
     rw[l,jr,show iH (X j i) 0 z u v=(w3_q (X j i) z).inverse (w3_q (w3_q (X j i)) z u v) from o6 (w3_q (X j i) z).inverse (sh _)];exact o6 w3_i (o6 (fun T:pZ n=>T (w3_q (w3_q (X j i)) z u v)) (iQ b2).2).symm
   · have d:=(apply ℝ _ (sB _ 0)).hasFDerivAt.comp z dJ;let L:=G z (sB _ 0) 0
     have v:=o6 (· u)<|(EventuallyEq.fderiv_eq (w3_m ((oD j i).mem_nhds m) fun u l=>eg j i ⟨pT u,l.1⟩ rfl l.2)).trans ((((cg i (ov ⟨pT z,m.1⟩ m.2).1).differentiableWithinAt iN).hasFDerivWithinAt.comp_hasFDerivAt z (pg c1) (.of_forall fun a=>(nC _:f j i (w3_i a)∈qH n))).add (((eP 0).hasFDerivAt.comp z d).log p0.ne')).fderiv
     have l:=(np t0 _).symm.trans (o6 (· 0) (rl u (sB _ 0)))
     simp only[PiLp.add_apply,Ai,smul_apply,ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,smul_eq_mul,ka,↓reduceIte,sf,eP]at l;dsimp only[add_apply,smul_apply,n5,smul_eq_mul,eP,w3_q]at v l⊢
     have d0:=(o6 (fun x:Euc _=>x.ofLp 0) (o6 (· u) d.fderiv)).symm
     dsimp only[add_apply,smul_apply,n5,smul_eq_mul,eP]at d0
     rw[l,show fderiv ℝ (g j∘w3_i) z u=_ from v.trans (o6 (_+L⁻¹ * ·) d0),r3,mul_right_comm L⁻¹,inv_mul_cancel₀ p0.ne',r'];rfl
  refine⟨w3_y (Nat.mul_pos zero_lt_two hk) (cA j ⟨pT y,t⟩) (q1 (cg j ⟨pT y,t⟩)) (w3_m a fun _ l _ _=>by
    simp only[A,J,FunLike.coe_sum,tE,smul_apply,map_sum,map_smul]
    exact w3_s fun i _=>(l i).1 ..) (w3_m a fun _ l _=>by
    simp only[A,FunLike.coe_sum,tE,smul_apply,show ∀ x:_->Euc (n+1),(∑ i,x i) 0=∑ i,x i 0 from(map_sum (eP 0) · univ)]
    exact(w3_s fun i _=>(l i).2 _).trans (by rw[<-sI,w1,r'])),.sum fun i _=>(em (q j (w3_i y)∈pG (w i))).elim (fun m=>let r:=hX j i ⟨t,K0 i m⟩
    cS (q1 (sm i j ⟨pT y,t⟩)) (fN r.1 r.2.1 th)) fun m=>contDiffAt_const.congr_of_eventuallyEq (w3_m (w3_i.continuous.continuousAt.preimage_mem_nhds (nz i t m)) fun _ u=>by change w i _•_=0;rw[py u];ext;simp)⟩
 let B c:qj n:=cond c N M;let b c:ℝ:=cond c (-1) 1;let F:∀ c,(B c).Carrier->W:=Bool.rec iM iN0
 let oB:∀ c (p:(B c).Carrier),ry ℝ _ (Fin n):=Bool.rec M.orient (-N.orient ·)
 have ib c:InducesBoundaryOrientation (oB c) oW (F c):=Bool.rec hM hN c
 have Fi c:Injective (F c):=by
  cases c<;>intro _ _ r<;>[exact Sum.inl.inj (i0 r);exact Sum.inr.inj (i0 r)]
 have Fb c p:F c p∈I.boundary W:=bd▸by cases c<;>[exact⟨.inl p,rfl⟩;exact⟨.inr p,rfl⟩]
 have ft c i {d} (l:d∈atlas (Euc n) (B c).Carrier) {z} (u:z∈d.target)
  (v:F c (d.symm z)∈(e i).source):=w3_x (E i) l (ib c).1 (fun p=>((ib c).2 p).1) (Fb c) u v
 have ex c:∃ L:eN (B c),∀ j {d} (_:d∈atlas _ _) {z},z∈d.target->F c (d.symm z)∈(e j).source->let l:=w3_t∘I∘e j∘F c∘d.symm
  (w3_q l z).toLinearMap.det*C j (w3_i (l z)) u0=mi k L d z:=by
  let l j:(B c).Carrier->Euc n:=w3_t∘I∘e j∘F c
  have y0 {j p} (m:F c p∈(e j).source):w3_i (l j p)=I (e j (F c p))/\w3_i (l j p)∈T j:=have r:=pE ((pK (E j) m).mp (Fb c p))
   ⟨r,show I.symm (w3_i _)∈_ by rw[r,I.left_inv];exact(e j).map_source m⟩
  rcases gm (B c) (fun j=>F c ⁻¹' (e j).source)
   (fun j=>(e j).open_source.preimage (ib c).1.continuous)
   (fun p=>let⟨j,_,r⟩:=exists_ne_zero_of_sum_ne_zero ((w1 (F c p)).symm▸sy)
    ⟨j,ks r⟩) l J (fun j d a _ ⟨u,v⟩=>let t:=ft c j a (d.map_source v) ((d.left_inv v).symm▸u);⟨t.1,t.2.1⟩)
   (fun j _ m=>(bdy j (y0 m).2).2) (fun i j p ⟨u,v⟩=>have m:l i p∈D i j:=⟨(y0 u).2,show(e i).symm (I.symm _)∈_ by
     rw[(y0 u).1,I.left_inv,(e i).left_inv u];exact v⟩
    ⟨X i j,⟨(hX i j m).1,(hX i j m).2.1,w3_m ((oD i j).mem_nhds m) fun y a=>by
     rcases hX i j a with ⟨c1,c2,r,_⟩;rcases ov ⟨pT y,a.1⟩ a.2 with ⟨l,k,_⟩
     exact(show J j (X i j y)=∑ t,w t (q i (w3_i y))•iH (X j t) 0 (X i j y) by
      dsimp only[J];simp only[r,k])▸w3_p (w1 _) c1 c2 fun t z=>have d:=hX j t ⟨r.symm▸l.2,by rw[r,k];exact ks z⟩
      ⟨d.1,d.2.1,w3_m ((oD i j).mem_nhds a) fun _ o=>o6 (w3_t∘I∘e t) ((o6 (q j) (hX i j o).2.2.1).trans (ov ⟨pT _,o.1⟩ o.2).2.1).symm⟩⟩,w3_m ((((e i).open_source.inter (e j).open_source).preimage (ib c).1.continuous).mem_nhds ⟨u,v⟩) fun _ a=>show w3_t (I (e j _))=w3_t (I (e j ((e i).symm (I.symm _)))) by
      rw[(y0 a.1).1,I.left_inv,(e i).left_inv a.1]⟩) with ⟨L,_,hL⟩
  exact⟨L,fun j d a z u v=>(o6 (_ * ·) (bdy j (y0 v).2).1).trans<|by
   have r:=(hL (2*k) j d a (d.symm z) ⟨v,d.map_target u⟩).symm;rwa [d.right_inv u]at r⟩
 let cB c:=(ex c).choose;let P c:=Classical.choice (ig (B c));let Y i x:Gr (n+1):=w3_c (x∈S i) (w i (q i x)•C i x) 0;let K i:=(I∘e i) '' pG (w i)
 have hK i:IsCompact (K i)/\K i⊆S i/\(∀{x},x∉K i->Y i =ᶠ[𝓝 x] 0)/\∀ x∈qH n,ContDiffWithinAt ℝ 1 (Y i) (qH n) x:=by
  have c:IsCompact (K i):=(isClosed_tsupport _).isCompact.image_of_continuousOn
   (I.continuous.comp_continuousOn ((e i).continuousOn.mono (K0 i)))
  have l:K i⊆S i:=fun _ ⟨_,m,r⟩=>r▸⟨nC _,show I.symm (I _)∈_ by rw[I.left_inv];exact(e i).map_source (K0 i m)⟩
  have z {x} (a:x∉K i):Y i =ᶠ[𝓝 x] 0:=w3_m (c.isClosed.isOpen_compl.mem_nhds a) fun _ m=>(em _).elim (fun t=>(if_pos t).trans (by simp[py (m ⟨_,·,(Im t).2.1⟩)])) fun t=>if_neg t
  exact⟨c,l,z,fun x _=>(em (x∈S i)).elim (fun t=>(((sm i i t).smul (oY _ t.1 (cA i t))).of_le lT).congr_of_eventuallyEq (w3_m (inter_mem_nhdsWithin _ ((oT i).mem_nhds t.2)) fun _ m=>if_pos m) (if_pos t)) fun t=>w3_X.congr_of_eventuallyEq (nhdsWithin_le_nhds (z (t<|l ·))) (if_neg t)⟩
 have iz:∑ i,s i * ∫ x in H,q4 (dG (Y i) x)=0:=by
  let u i j:=w i∘q j;let V a:=T a∩H;let L a j i x:ℝ:=w3_c (x∈V a) (u j a x*q4 (dG (gC∘u i a) x*C a x)) 0;have sV {a x} (m:x∈V a):x∈S a:=⟨w3_8.mpr m.2.le,m.1⟩;have dg i j {z} (m:z∈V j):DifferentiableAt ℝ (gC∘u i j:_->Gr (n+1)) z:=ol ((qC (gCL _)).comp _ ((sm i j (sV m)).contDiffAt (n8 m.2)))
  have zL {a j i x} (r:∀ m:x∈V a,q a x∈pG (w j)->q a x∈pG (w i)->False):
   L a j i x=0:=(em (x∈V a)).elim (fun m=>(if_pos m).trans<|(em (q a x∈pG (w j))).elim (fun p=>by
    rw[qh (f:=gC∘u i a) (w3_m (nz i m.1 (r m p)) fun _ o=>smul_eq_zero_of_left (py o) (1 : Gr _)),ss];exact sl _) fun p=>qk (py p) _) fun m=>if_neg m
  have iF j i:Integrable (L j j i):=by
   rcases hK j with ⟨c,l,_⟩
   refine(((ContinuousOn.integrableOn_compact c fun z m=>(((sm j j (l m)).continuousWithinAt.mul ((continuous_apply Finset.univ).continuousAt.comp_continuousWithinAt (((ContDiffWithinAt.sum fun _ _=>((qp (sm i j (l m)) (l m).1).clm_apply w3_X).smul w3_X).continuousWithinAt).mul (oY _ (l m).1 (cA j (l m))).continuousWithinAt))).mono fun _ a=>(l a).1)).mono_set inter_subset_left).congr_fun (fun z ⟨m,(a:z∈H)⟩=>((if_pos ⟨(l m).2,a⟩).trans<|o6 (fun v:Gr _=>_*(v*_) _) <| (mo (ol ((sm i j (l m)).contDiffAt (n8 a)))).trans<|w3_s fun r _=>o6 (· (sB _ r)•e1 r) (p9 a:oe (u i j) z=_).symm).symm) (c.measurableSet.inter oH.measurableSet)).integrable_of_forall_notMem_eq_zero fun _ a=>zL fun m p _=>a ⟨⟨_,p,(Im (sV m)).2.1⟩,m.2⟩
  have ij i j:Integrable (L i j i)/\s i * ∫ x,L i j i x=s j * ∫ z,L j j i z:=by
   have v:=qm (g:=L i j i) (oU j i).measurableSet (fun _ m=>ol (gA j i m).1)
    (fun _ a _ d r=>(Um a).2▸(Um d).2▸o6 (f i j) r) (fun _ a=>zL fun m p _=>let r:=Um ⟨⟨m.1,K0 j p⟩,m.2⟩;a ⟨_,r.1,r.2⟩)
    ((iF j i).integrableOn.const_mul (s i*s j)) fun z m=>by
     have l:=(Um m).1;rcases Im (mU m) with ⟨p,o,_⟩;have k:=(ov (mU m) m.1.2).2.1
     change _*L i j i _=_*L j j i _
     by_cases m0:q j z∈pG (w j)/\q j z∈pG (w i);swap
     · rw[zL (x:=z) fun _ p r=>m0 ⟨p,r⟩,zL (x:=f j i z) fun _ p r=>m0 ⟨k▸p,k▸r⟩,sl,sl]
     rw[show L i j i _=w j (q i _)*_ from if_pos ⟨l.1.1,l.2⟩,show L j j i _=w j _*_ from if_pos ⟨m.1.1,m.2⟩,k]
     rcases pQ (E j) (E i) p m.1.2 with ⟨_,_,d,r,_⟩
     let R:=oX _ d;let Q:=oX _ (pQ (E i) (E i) m.1.2 m.1.2).2.2.1
     rw[(o6 (fun K:_ →ₗ[ℝ] _=>|K.det| = s j*s i*K.det) (LinearMap.ext fun a=>by
       rw[<-(p9 m.2:oe (f j i) z=_),<-o]
       exact(o6 (oe (f j i) _) (R.apply_symm_apply a)).symm.trans (o6 (· (R.symm a)) r))).mpr (gT (oW _) R Q (wo j m0.1 R rfl) (wo i m0.2 Q rfl)),rX (s j),<-show(w3_q (f j i) z).toLinearMap.det * q4 (dG (gC∘u i i) _*C i _)=q4 (dG (gC∘u i j) z*C j z) by
      rw[<-gE,gN,<-mJ (gA j i m).1 (dg i i ⟨l.1.1,l.2⟩),o7 (f:=fun a=>pbG (w3_q (f j i) a) ((gC∘u i i) (f j i a))) (g:=gC∘u i j) (w3_m ((oU j i).mem_nhds m) fun _ a=>(iS ..).trans (o6 (gC∘w i) (ov (mU a) a.1.2).2.1)),oq l.2,oq m.2,gq (gA j i m) (ol ((cA j (mU m)).contDiffAt (n8 m.2))) (ol ((cA i (mU l)).contDiffAt (n8 l.2)))],rW (s i*s j),
      tT _ (w j (q j z))]
   exact⟨v.1,by rw[v.2,integral_const_mul,rW (s i),u1,setIntegral_eq_integral_of_forall_compl_eq_zero fun z (a:z∉U j i)=>zL fun m _ p=>a ⟨⟨m.1,K0 i p⟩,m.2⟩]⟩
  refine(w3_s fun i _=>?_).trans<|(w3_s fun i _=>w3_s (t:=univ) fun j _=>(ij i j).2).trans<|
   sum_comm.trans<|p7 fun j _=>?_
  · rw[<-sH,<-r_5 _ fun j _=>(ij i j).1,<-integral_indicator oH.measurableSet]
    refine o6 (_*integral volume ·) (rV fun x=>?_)
    by_cases l:x∈H;swap
    · exact(indicator_of_notMem l _).trans (p7 fun _ _=>if_neg (l ·.2)).symm
    rw[indicator_of_mem l];by_cases t:x∈T i;swap
    · exact(o6 q4 (qh ((hK i).2.2.1 fun r=>t ((hK i).2.1 r).2))).trans
       (p7 fun _ _=>if_neg (t ·.1)).symm
    have c:=(cA i (sV ⟨t,l⟩)).contDiffAt (n8 l)
    rw[w3_s fun j _=>(if_pos ⟨t,l⟩:L i j i x=_),<-sI,show ∑ j,u j i x=1 from w1 _,r',o7 (f:=Y i) (w3_m ((oT i |>.inter oH).mem_nhds ⟨t,l⟩) fun _ m=>(if_pos (sV m)).trans (o6 (u i i _•·) (oq m.2))),gD (ol ((sm i i (sV ⟨t,l⟩)).contDiffAt (n8 l))) (ol (io c)),jh c,s5,sj,oq l]
  · rw[<-sH,<-r_5 _ fun i _=>iF j i]
    refine qS _ ((o6 (integral volume) (rV fun z=>?_)).trans (integral_zero ..))
    by_cases m:z∈V j;swap;· exact p7 fun _ _=>if_neg m
    have d:=(i4 univ (x:=z) fun i _=>dg i j m).symm.trans<|(o6 (dG · z) (rV fun _=>by change (∑ i,w i _•1)=_;rw[<-sum_smul,w1,s3])).trans<|p7 fun _ _=>by rw[fderiv_const_apply,zero_apply,sl]
    rw[w3_s fun i _=>(if_pos m:L j j i z=_),<-sH];exact qS _
     ((tE Finset.univ Finset.univ _).symm.trans (o6 (fun a:Gr _=>a univ) ((sI ..).symm.trans (qk d _))))
 have bs:∑ i,s i * ∫ y,Y i (w3_i y) u0=∑ c,-b c*i5 (B c) (P c) (mi k (cB c)):=by
  let R c j p:ℝ:=@dite _ (∃ x,F c x=p) (Classical.propDecidable _)
   (fun d=>(P c).vW j d.choose) fun _=>0
  have r1 c j x:R c j (F c x)=(P c).vW j x:=have d:∃ y,F c y=F c x:=⟨x,rfl⟩;(dif_pos d).trans (o6 _ (Fi c d.choose_spec));let G i c j y:=R c j (q i (w3_i y))*Y i (w3_i y) u0
  let Q c j i z:=(P c).vW j (((P c).chart j).symm z) *
   (w i (F c (((P c).chart j).symm z))*mi k (cB c) ((P c).chart j) z)
  have iT c j i:IntegrableOn (Q c j i) ((P c).chart j).target:=(fP ((P c).y2 j) (((P c).z5 j).continuous.mul ((hw i).continuous.comp (ib c).1.continuous)) (fun _ m=>(P c).z1 j (tsupport_mul_subset_left m)) ((gk k (cB c)).1 _ ((P c).y2 j))).congr_fun (fun _ _=>rW ..)
   ((P c).chart j).open_target.measurableSet
  have pt i c j:Integrable (G i c j)/\s i * ∫ y,G i c j y=
   -b c*((P c).vG j * ∫ z in ((P c).chart j).target,Q c j i z):=by
   let d:=(P c).chart j;have a:=(P c).y2 j;let V:={z∈d.target|F c (d.symm z)∈(e i).source};have vm:MeasurableSet V:=(d.isOpen_inter_preimage_symm ((e i).open_source.preimage (ib c).1.continuous)).measurableSet;let l:=w3_t∘I∘e i∘F c∘d.symm;let t:=s i*(-b c*(P c).vG j);have fi {z} (m:z∈V):=(ft c i a m.1 m.2).2.2.1
   have v:=qm (g:=G i c j) vm (fun _ m=>ol (ft c i a m.1 m.2).1)
    (fun _ x _ y r=>d.symm.injOn x.1 y.1<|Fi c<|by
     have u:=o6 (q i<|w3_i ·) r;dsimp only[q]at u
     rwa [fi x,fi y,I.left_inv,I.left_inv,(e i).left_inv x.2,(e i).left_inv y.2]at u)
    (fun y o=>by
     by_cases m:w3_i y∈T i;swap
     · dsimp only[G,Y,w3_c];rw[if_neg (m ·.2)];exact sl _
     by_cases r:∃ x,F c x=q i (w3_i y);swap;· exact qk (dif_neg r) _
     exact qk ((dif_pos r).trans<|py fun p=>have u:=(P c).z1 j p
      o ⟨d r.choose,⟨d.map_source u,by
       rw[d.left_inv u,r.choose_spec];exact(e i).map_target m⟩,show w3_t (I (e i (F c (d.symm _))))=y by
        rw[d.left_inv u,r.choose_spec,(Im ⟨pT y,m⟩).2.1];rfl⟩) _)
    (((iT c j i).mono_set (sep_subset ..)).const_mul t) fun z m=>by
     let p:=d.symm z;rw[rX];change G i c j (l z)*_=t*Q c j i z
     rw[show G i c j (l z)=(P c).vW j p*(w i (F c p)*C i (w3_i (l z)) u0) by
      dsimp only[G,Y,w3_c];rw[show q i (w3_i (l z))=F c p by
        dsimp only[q];rw[fi m,I.left_inv,(e i).left_inv m.2],r1,
       if_pos ⟨pT _,show I.symm (w3_i (l z))∈(e i).target by
        rw[fi m,I.left_inv];exact(e i).map_source m.2⟩]
      rfl]
     by_cases p0:p∈pG ((P c).vW j)/\F c p∈pG (w i);swap
     · rcases not_and_or.mp p0 with r|r<;>simp[Q,p,d,py r]
     let L:=oX _ (ff a (d.map_target m.1)).1;let Z:=oX _ (pQ (E i) (E i) m.2 m.2).2.2.1;let D:=w3_q l z
     have bn:b c≠0:=by cases c<;>simp[b]
     have sn:(P c).vG j≠0:=by rcases (P c).z8 j with r|r<;>simp[r]
     have hL:((sB n).det.compLinearMap L.toLinearMap) (L.symm∘sB n)=1:=(o6 (sB n).det (rV fun _=>L.apply_symm_apply _)).trans (sB n).det_self
     rcases n6 (sB n) L _ ((P c).z7 j p p0.1 L rfl) with ⟨m1,e1⟩
     rcases n6 (sB _) Z _ (wo i p0.2 Z rfl) with ⟨m2,e2⟩
     have b0:=((ib c).2 p).2 (b c•_) (smul_ne_zero bn m1) _ m2
      (by cases c
          · exact(by simp only[b,cond,s3]:_=rayOfNeZero ℝ _ m1).trans e1
          · exact(r_9 rfl _ _ m1).trans
             (o6 (-·) e1)) e2 (Z.symm (-sB _ 0)) (L.symm∘sB n)
      ⟨e i,E i,m.2,by
        have r:=Z.apply_symm_apply (-sB _ 0);change (Z _).ofLp 0<0;rw[r];simp⟩
      (by simp only[AlternatingMap.smul_apply,smul_eq_mul,hL,sf];exact sC bn sn)
     have w0 r:Z (oa (𝓡 n) I (F c) p (L.symm (sB n r)))=w3_i (D (sB n r)):=(o6 (Z<|oa (𝓡 n) I (F c) p ·) (L.injective<|by
       have ev:d∘d.symm =ᶠ[𝓝 z] id:=w3_m (d.open_target.mem_nhds m.1) fun _ u=>d.right_inv u
       have e0:=o6 (· (sB n r)) ((mfderiv_comp z (qN a (d.map_target m.1)) (kH a m.1)).symm.trans ev.mfderiv_eq)
       rw[mfderiv_id]at e0;exact e0.trans (L.apply_symm_apply _).symm)).symm.trans
       ((ft c i a m.1 m.2).2.2.2 _)
     simp only[AlternatingMap.smul_apply,smul_eq_mul,hL,sf,AlternatingMap.compLinearMap_apply]at b0
     rw[show(sB (n+1)).det _ = -D.toLinearMap.det from(o6 (sB _).det (rV (Fin.cases (Z.apply_symm_apply _) w0))).trans (nn D)]at b0
     rw[jq (hs i) (by cases c<;>simp[b]) ((P c).z8 j) b0,tT _ t,rW ((P c).vW j p),rW (w i _),rX (C i _ _),(ex c).choose_spec i a m.1 m.2]
   exact⟨v.1,by rw[v.2,integral_const_mul,<-rW,u1,rW,gY vm d.open_target.measurableSet (sep_subset ..) fun _ u o=>qS _ (qk (py (o ⟨u,K0 i ·⟩)) _)]⟩
  have y1 i y:Y i (w3_i y) u0=∑ c,∑ j,G i c j y:=by
   by_cases m:w3_i y∈T i;swap
   · dsimp only[G,Y,w3_c];rw[if_neg (m ·.2)]
     exact(p7 fun _ _=>p7 fun _ _=>qS _ rfl).symm
   have r0 c x:∑ j,R (!c) j (F c x)=0:=p7 fun _ _=>dif_neg fun⟨_,r⟩=>by
    cases c<;>[exact Sum.inr_ne_inl (i0 r);exact Sum.inl_ne_inr (i0 r)]
   simp only[G,<-sI];refine(r' _).symm.trans (o6 (· * _) ?_)
   rcases bd▸(Im ⟨pT y,m⟩).2.2.mpr rfl with ⟨x|x,r⟩<;>rw[<-r,Fintype.sum_bool]
   · rw[Sum.elim_inl,show ∑ j,R true j (iM x)=0 from r0 false x,sh]
     exact((w3_s fun _ _=>r1 false _ x).trans ((P false).z9 x)).symm
   · rw[Sum.elim_inr,show ∑ j,R false j (iN0 x)=0 from r0 true x,sj]
     exact((w3_s fun _ _=>r1 true _ x).trans ((P true).z9 x)).symm
  refine(w3_s fun i _=>by
   rw[rV (y1 i),r_5 _ fun c _=>integrable_finsetSum _ fun j _=>(pt i c j).1,sH];exact w3_s fun c _=>by
    rw[r_5 _ fun j _=>(pt i c j).1,sH]).trans<|
   (w3_s fun i _=>w3_s (t:=univ) fun c _=>w3_s (t:=univ) fun j _=>(pt i c j).2).trans<|sum_comm.trans<|w3_s fun c _=>by
    simp only[i5,sH];rw[sum_comm];exact w3_s fun j _=>by
     rw[<-sH,<-sH,<-r_5 _ fun i _=>iT c j i];exact o6 _ (o6 _ (r_4 ((P c).chart j).open_target.measurableSet fun _ _=>by simp only[Q,<-sH,<-sI,w1,r']))
 have z:∑ c,-b c*i5 (B c) (P c) (mi k (cB c))=0:=neg_eq_zero.mp<|by
  rw[<-bs,<-sP,<-iz];exact w3_s fun i _=>by
   rw[mP (hK i).1 (fun _ m=>((hK i).2.1 m).1) (hK i).2.2.1 (hK i).2.2.2,mul_neg]
 simp only[Fintype.sum_bool,b,B,cond,sw,r',neg_one_mul,add_neg_eq_zero]at z;rw[eU k M (P false) (cB false),eU k N (P true) (cB true),jc,jc,z]
lemma ap {k:ℕ} (hk:1≤k) (S:AddSubgroup ℝ)
    (hhom:∀ M:ru (4*k),IsCompactHomogeneous M->fy k M∈S)
    (M:ru (4*k)) (hM:GeneratedByHomogeneous M):
    fy k M∈S:=by
 suffices ∀{n} (X:qj n),GeneratedByHomogeneous X->∀ e:n=4*k,fy k (e▸X)∈S from this M hM rfl
 intro _ _ h;induction h with
 | homogeneous h=>rintro rfl;exact hhom _ h
 | empty h=>rintro rfl;exact(dz _ h).symm▸S.zero_mem
 | neg _ h i=>rintro rfl;exact(eR h).symm▸S.neg_mem (i rfl)
 | sum _ _ h i j=>rintro rfl;exact(eO h).symm▸S.add_mem (i rfl) (j rfl)
 | bordant _ h i=>rintro rfl;exact c' hk h▸i rfl
 | @prod a b A B P _ _ hP iA iB=>
  have Z {c} (X:qj 0) (Y:qj (4*k)) (Q:qj c) (e:c=4*k)
   (m:fy k Y∈S) (f:X.Carrier×Y.Carrier->Q.Carrier) (F:oR f)
   (s:ContMDiff ((𝓡 0).prod (𝓡 (4*k))) (𝓡 c) ∞ f)
   (o:∀ x y,oR (oa (𝓡 (4*k)) (𝓡 c) (f ⟨x,·⟩) y)/\∀ v,(n9 (X.orient x)).1 Fin.elim0*(n9 (Y.orient y)).1 v≠0->0<(n9 (X.orient x)).1 Fin.elim0*(n9 (Y.orient y)).1 v * (n9 (Q.orient (f (x,y)))).1 fun j=>oa (𝓡 (4*k)) (𝓡 c) (f ⟨x,·⟩) y (v (Fin.cast e j))):fy k (e▸Q)∈S:=by
   subst e;have:DiscreteTopology X.Carrier:=discreteTopology_iff_isOpen_singleton.mpr fun x=>(Set.ext fun _=>⟨(·.symm▸p6 _ x),fun r=>(chartAt (Euc 0) x).injOn r (p6 _ x) (Subsingleton.elim ..)⟩:{x}=_)▸(chartAt _ x).open_source
   have:=finite_of_compact_of_discrete (X:=X.Carrier);let _:=Fintype.ofFinite X.Carrier;let d x:=(n9 (X.orient x)).1 Fin.elim0;let g x:ℝ:=w3_c (0<d x) 1 (-1);have n x:d x≠0:=(n9 (X.orient x)).2∘fun r=>AlternatingMap.ext fun v=>Subsingleton.elim v Fin.elim0▸r
   rw[hZ (fun _:X.Carrier=>Y) Q (fun x y=>f (x,y)) g (fun _=>(em _).imp (if_pos ·) (if_neg ·)) (fun _=>s.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ _ _ r=>(Prod.mk.inj (F.1 r)).2) (fun _ _ l=>disjoint_left.mpr fun _ ⟨_,p⟩ ⟨_,q⟩=>l (Prod.mk.inj (F.1 (p.trans q.symm))).1) (fun q=>let⟨⟨x,y⟩,r⟩:=F.2 q;⟨x,y,r⟩) fun x y=>by
     let L:=oX _ (o x y).1;let u:=n9 (Y.orient y);let v:=n9 (Q.orient (f (x,y)));let p:=u.1.compLinearMap L.symm.toLinearMap;let q:=(sB (4*k)).map (oX _ (ff (qL _ (f (x,y))) (p6 _ _)).1).symm;have E:=AlternatingMap.eq_smul_basis_det q
     have z:p q≠0:=fun l=>u.2<|AlternatingMap.ext fun w=>by
      have r:=AlternatingMap.congr_fun (E p) (L∘w);rw[show p q=0 from l,s4]at r
      exact(o6 (· = 0) (o6 u.1 (rV fun _=>L.symm_apply_apply _))).mp r
     have t:=(o x y).2 (L.symm∘q) (sC (n x) z)
     simp only[Function.comp_apply,show(fun j=>oa (𝓡 _) (𝓡 _) (f ⟨x,·⟩) y (L.symm (q j)))= q from rV fun _=>L.apply_symm_apply _,Fin.cast_refl,id_eq,rW]at t
     have R w c (l:0<p q*w q):Orientation.map _ L (Y.orient y)=rayOfNeZero ℝ w c:=(show _=rayOfNeZero ℝ p _ by
       rw[<-oK (Y.orient y)];exact Orientation.map_apply ..).trans<|(ray_eq_iff ..).mpr<|.inr<|.inr ⟨w q^2,p q*w q,sq_pos_of_ne_zero (right_ne_zero_of_mul l.ne'),l,by
        exact((o6 _ (E p)).trans (by simp only[sZ];congr 1;ring)).trans
         (o6 _ (E w)).symm⟩
     exact⟨L,rfl,(em _).imp (fun l=>⟨if_pos l,(R _ v.2 (pos_of_mul_pos_right t l.le)).trans (oK _)⟩) fun l=>⟨if_neg l,(R (-v.1) (neg_ne_zero.mpr v.2) (pos_of_mul_pos_right (a:=-d x) (by change 0 < -d x*(_ * -v.1 q);rwa [mul_neg,neg_mul_neg]) (neg_nonneg.mpr (not_lt.mp l)))).trans (by rw[<-oK (Q.orient _)];rfl)⟩⟩]
   exact S.sum_mem fun _ _=>by dsimp only[g,w3_c];split_ifs<;>simp[m,S.neg_mem m]
  have J {X:qj 0} (x:X.Carrier) {V W} [AddCommMonoid W] {p:TangentSpace (𝓡 0) x->W}
   (z:p 0=0) {q:V->W} (h:oR fun t:_×V=>p t.1+q t.2):oR q:=have:Subsingleton (TangentSpace (𝓡 0) x):=⟨fun _ _=>(ff (qL _ x) (p6 _ x)).1.1 (tL fun i=>i.elim0)⟩
   ⟨fun _ _ r=>(Prod.mk.inj (h.1 (o6 (p 0 + ·) r))).2,fun w=>let⟨⟨u,v⟩,r⟩:=h.2 w;⟨v,by simpa[Subsingleton.elim u 0,z] using r⟩⟩
  intro e;rcases a.eq_zero_or_pos with rfl|ha
  · obtain rfl:b=4*k:=(sh b).symm.trans e;rcases hP with ⟨f,F,s,o⟩
    exact Z A B P e (iB rfl) f F s fun x y=>⟨J x (map_zero _) (o x y).1,fun v n=>by
     have r:=(o x y).2 _ _ _ _ _ _ (oK _) (oK _) (oK _) Fin.elim0 v n
     rwa [show Fin.append (fun i=>oa (𝓡 0) (𝓡 _) (f ⟨·,y⟩) x (Fin.elim0 i)) _=_ from rV fun j=>(o6 _ (tM (sh _).symm:j=Fin.natAdd 0 (Fin.cast e j))).trans (Fin.append_right ..)]at r⟩
  · rcases b.eq_zero_or_pos with rfl|hb
    · obtain rfl:a=4*k:=e;rcases hP with ⟨f,F,s,o⟩
      exact Z B A P rfl (iA rfl) (f∘Prod.swap) (F.comp (prodComm ..).bijective)
       (s.comp (contMDiff_snd.prodMk contMDiff_fst)) fun y x=>⟨J y (map_zero _) ⟨fun _ _ r=>Prod.swap_inj.mp ((o x y).1.1 ((rY ..).trans (r.trans (rY ..)))),fun w=>let⟨t,r⟩:=(o x y).1.2 w;⟨t.swap,(rY ..).trans r⟩⟩,fun v n=>by
        have r:=(o x y).2 _ _ _ _ _ _ (oK _) (oK _) (oK _) v Fin.elim0 (by rwa [rX])
        rw[show Fin.append _ (fun i=>oa (𝓡 0) (𝓡 _) (f ⟨x,·⟩) y (Fin.elim0 i))=_ from rV (Fin.append_left _ _)]at r
        exact rX ((n9 (B.orient y)).1 _) ((n9 (A.orient x)).1 v)▸r⟩
    · exact(bW hk ha hb A B P hP (e▸P) e rfl).symm▸S.zero_mem
lemma oP {n} v a:iG (n:=n) v a ∅=∑ j,v j*a {j}:=(tE ..).trans (by simp[gS])
lemma w4_s {m} (f:Fin (2*m)->ℝ) :∑ i,f i=∑ j:Fin m,(f ⟨2*j.1,by omega⟩+f ⟨2*j.1+1,by
 omega⟩):=by
 rw[<-((finProdFinEquiv.trans (finCongr (rX m 2))).sum_comp f),tF];simp[finProdFinEquiv,Fin.sum_univ_two,rY 1]
lemma w4_e {r}:Continuous (uncurry (eC (n:=r))):=(PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases ta fun _=>by fun_prop))
lemma w4_k q :∃ e:ℝ×Euc q≃ᵐEuc (q+1),⇑e=uncurry eC/\MeasurePreserving e (volume.prod volume)
 :=open MeasurableEquiv PiLp in ⟨((refl ℝ).prodCongr (MeasurableEquiv.toLp 2 _).symm).trans ((piFinSuccAbove (fun _=>ℝ) 0).symm.trans (MeasurableEquiv.toLp 2 _)),by
 ext _ i;cases i using Fin.cases<;>rfl,((MeasurePreserving.id _).prod (volume_preserving_ofLp _)).trans ((volume_preserving_piFinSuccAbove _ 0).symm.trans (volume_preserving_toLp _))⟩
lemma ou:volume (Set.univ:Set (Euc 0))=1:=((PiLp.volume_preserving_ofLp _).measure_preimage .univ).trans ((Measure.pi_univ _).trans prod_empty)
def eqM {n} (A:qw n) (M:_->_) x :=omM A x-scM (rn (M x))
def bvG {n} m (A:qw n) (M X T:_->_) (x:Euc n):=(∑ q∈range m,(iG (X x) (T x) ∅^(q+1))⁻¹•(T x*dG T x^q))*(eqM A M x^m).trace
lemma iU {n m} {A:qw n} {μ X θ x} (a:ContDiffAt ℝ ∞ A x) (b:ContDiffAt ℝ ∞ μ x)
  (c:ContDiffAt ℝ ∞ X x) (d:ContDiffAt ℝ ∞ θ x) (s:iG (X x) (θ x) ∅≠0) :ContDiffAt ℝ ∞ (bvG m A μ X θ) x:=by
 let C (f:_->Gr n):=ContDiffAt ℝ ∞ f x;have M {f g} (u:C f) (v:C g):C fun y=>f y*g y:=(w1_b.contDiff.comp_contDiffAt x u).clm_apply v
 unfold bvG;simp_rw[oP]at*;exact M (.sum fun q _=>(((ContDiffAt.sum fun j _=>((eP j).contDiff.comp_contDiffAt x c).mul (contDiffAt_pi.mp d _)).pow _).inv (r9 _ s)).smul (M d (Nat.rec th (fun _ t=>by
  simpa[r5]using M t (js d)) q))) (.sum fun i _=>gG (fun u v=>(i1 a u v).sub (((gCL n).comp (eP u)).contDiff.comp_contDiffAt x (b.clm_apply (by fun_prop)))) m i i)
lemma fV {n m φ} {A:qw n} {A' μ μ' X X' θ θ' x} (h:gj φ A A' x) (a: DifferentiableAt ℝ A x) (b:DifferentiableAt ℝ A' (φ x)) (c:(fderiv ℝ φ x).comp (μ x)=(μ' (φ x)).comp (fderiv ℝ φ x)) (d:fderiv ℝ φ x (X x)=X' (φ x)) (e:DifferentiableAt ℝ θ' (φ x)) (f : ∀ᶠ y in 𝓝 x,pbG (fderiv ℝ φ y) (θ' (φ y)) = θ y) :pbG (fderiv ℝ φ x) (bvG m A' μ' X' θ' (φ x))=
 bvG m A μ X θ x:=open Matrix in by
 let L:=fderiv ℝ φ x;let P:=pn L;let S (T:pZ n):=scM (rn T);have g:=f.self_of_nhds;let⟨j,k⟩:=iQ h.2.1;have I {U V} (w:U.comp V=.id _ _):rn (n:=n) U*rn V=1:=(by
  rw[<-go,w,gZ];exact LinearMap.toMatrix_id _);have p (q:ℕ):pbG L (dG θ' (φ x)^q)=dG θ x^
  q:=q.rec (gL L) fun _ r=>(by rw[r5,gN,r,<-mJ h.1 e];exact rQ _ (by simp
  only[dG,EventuallyEq.fderiv_eq f]));rw[bvG,bvG,gN,show pbG L=P from rfl,map_sum,sJ rfl fun q _=>(map_smul P ..).trans (by change _•pbG L _=_;rw[gN,g,p,show iG (X' _) _ ∅=_ by rw[<- d,<-gV L (iG _ _),<-lO,g]]),show P (_:MG n).trace=(pbM L (_^m)).trace from map_sum P ..,gX,show pbM L _=S L*eqM A μ x*S L.inverse by(rw[show pbM L (eqM A' μ' _)=pbM L (omM A' _)-S (μ' _) from ext fun _ _=>(map_sub P ..).trans (rQ _ (iS L _)),fS h a b,eqM,r4,sub_mul];congr 1;simp_rw[S,<-gU];rw[<- go,c,go,rW,I k,sf]),gh (I k) (I j),<-jY (A:=S _) fun _ _ _ w=>
  r_2 _ (lP _ w),<-rW,<-gU,I j,mZ,r']
lemma gn {m n} (h:2*m=n) {A:qw n} {μ X θ x} (a:ContDiffAt ℝ ∞ A x) (b: DifferentiableAt ℝ μ x) (c:DifferentiableAt ℝ X x) (d:ContDiffAt ℝ ∞ θ x) (o:∀ᶠ y in 𝓝 x,nA 1 (θ y)) (z:iG (X x) (θ x) ∅≠0) (L:iG (X x) (dG θ x) = -dG (fun y=>gC (iG (X y) (θ y) ∅)) x) (H:dM (scM∘rn∘μ) x+aM A x*scM (rn (μ x))-scM (rn (μ x))*aM A x= -fun i j=>iG (X x) (omM A x i j)):q4 (dG (bvG m A μ X θ) x)=-q4 (cwG m A x):=open Matrix
 in by
 subst h;rcases m with _|l;(· exact neg_zero.symm);let m:=l+1;let T:=θ;let s y:=iG (X y) (T y) ∅;
  let v:=X x;let I:=iGL v;let D k:=dG k x-iG v (k x);let E:=eqM A μ;let U y:=gC (s y)-dG T y;let R:=aM A x;let O:=omM A x;let Y y:=∑ q∈range m,(s y^(q+1))⁻¹•(T y*dG T y^q);let Q (C:_->MG _):MG _:=fun i j=>D (C · i j);let F (k:Euc (2*m)->Gr (2*m)):=DifferentiableAt ℝ k x;let sa:=@
  tE;have p:=d.differentiableAt iN;have f:F (dG T):=(js d).differentiableAt iN;have M {k t}
  (u:F k) (w:F t):F fun y=>k y*t y:=w1_n u w;have N {k t} (u:F k) (w:F t):D (fun y=>k y*t y)=D k*t x+qz (k x)*D t:=(by
  dsimp[D];rw[iJ u w,jb];noncomm_ring);have q:DifferentiableAt ℝ s x:=(by
  simp_rw[s,oP];exact .fun_sum fun j _=>((eP j).differentiableAt.comp x c).mul (differentiableAt_pi.mp p _));have g:=(gCL (2*m)).differentiableAt.comp x q;have P {w:Gr (2*m)} (k:nA 2 w) (i:ℕ):nA (2*i) (w^i):=i.rec (fun _ t=>by simp[p',mt card_eq_zero.mpr t]) fun _ t
  =>(by simpa[r5,Nat.mul_succ]using w1_1 t k);have Z {i} {w:Gr (2*m)} (k:nA i w) (t:i>2*m):
  w=0:=rV fun u=>k u (by have:=card_le_univ u;simp at this;omega);have W {y} (k:∀ᶠ u in 𝓝 y,nA 1 (T u)) (t:DifferentiableAt ℝ T y):nA 2 (dG T y):=fun u l=>(sa ..).trans (sQ fun j _=>if n:j∈u then by rw[lp,if_pos n];change _*fderiv ℝ (fun w i=>T w i) y _ _=0;simp[fderiv_pi (differentiableAt_pi.mp t),EventuallyEq.fderiv_eq (k.mono fun _ w=>w (u.erase j) (by
  have:=card_erase_add_one n;omega):_=ᶠ[_]0)] else by simp[lp,n]);have K:(fun y=>Y y*U y)=ᶠ[𝓝 x]T
  :=(q.continuousAt.eventually_ne z).mp (o.eventually_nhds.mp (((d.of_le (lT (a:=1))).eventually (by
  simp)).mono fun y t k w=>by
  let e i:=(s y^i)⁻¹•(T y*dG T y^i);simpa[e,T,Z (w1_1 k.self_of_nhds (P (W k (t.differentiableAt sy)) m)) (by omega)]using((sI ..).trans (sJ rfl fun i _=>by
   simp_rw[e,U,r4,s7,iL,sZ,rW,<-r5];congr 2;rw[r5];
    field_simp)).trans (sum_range_sub' e m)));have r (i:ℕ):F fun y=>dG T y^i:=i.rec (tf _) fun _ t=>(by simpa[r5]using M t f);have V:F Y:=.fun_sum fun i _=>((q.pow _).inv (r9 _ z)).smul (M p (r i));have C:s x•(D Y+1)=(D Y+1)*dG T x:=(by
  have C:D (fun y=>Y y*U y)=D T:=(by simp only[D,dG,K.fderiv_eq,K.self_of_nhds]);rw[N (t:=U) V (g.sub f),show D U=0 by
   change dG U x-I _=0;rw[show dG U x=_ from iy (f:=gC∘s) (g:=dG T) g f,nj d,map_sub];change _-0-(iG v _-iG v _)=0;rw[su,kj,sv,L,sw];exact sub_self _,sl,sj,show D T=-U x by
   simp[D,U,show iG v (T x)=gC (s x) from rV fun u=>if e:u=∅ then e▸(sf _).symm else(sa ..).trans ((sQ fun j _=>by(dsimp;split_ifs with k<;>[exact sl _;simp[T,o.self_of_nhds _ (by
    rw[card_insert_of_notMem k];exact mt Nat.succ.inj (mt card_eq_zero.mp e))]])).trans (by change 0=s x*(1:Gr _) u;simp[p',e]))]]at C;simpa[U,r4,iL,tx]using show(D Y+1)*U x=0 by rw[r3,r',C];abel);have G (i:ℕ):s x^i•(D Y+1)=(D Y+1)*dG T x^i:=i.rec (by simp) fun _ t=>(by rw[r5,r5,mul_smul,<-rW,<-t,s7,<-C]);have y:=
  G (m+1);have
  da i j:=(i1 a i j).differentiableAt iN;have db i j:=((gCL (2*m)).comp (eP i)).differentiableAt.comp x (b.clm_apply (tf (sB _ j)));have de i j:=(da i j).sub (db i j);have ao
  :=gM A x;let B i y:=E y^(i+1);have fe i j u (k:0<u.card):E x i j u=O i j u:=(by
  change O _ _ _-_*_=_;simp[p',mt card_eq_zero.mpr k.ne']);have pe:=iZ (A:=E x) fun i j u k=>(by change omM A x i j u-_*_=0;rw[ao i j u fun e=>k (by rw[e];rfl),lP u k];ring);have e1:Q E=E x
  *R-R*E x:=(by
  let K:=scM∘rn∘μ;let G:MG _:=fun i j=>iG v (O i j);rw[show Q E=dM (omM A) x-dM K x-G from ext fun i j=>congrArg₂ (·-·) (iy (da i j) (db i j)) ((map_sub I (O i j) (K x i j)).trans (sub_eq_self.mpr (kj ..))),gf a,show dM K x=-G-_ from eq_sub_of_add_eq (by
   rwa[add_sub_assoc]at H)];dsimp[E,eqM,O,R,K];noncomm_ring);have ep (i:ℕ):(∀ j k,F (B i · j k))/\Q (B i)=B i x*R-R*B i x:=i.rec (by
  simpa[B]using⟨de,e1⟩) fun i t=>(by simp_rw[B,r5 _ (i+1)];exact⟨fun j n=>by
  simp only[mul_apply];exact .fun_sum fun k _=>M (t.1 j k) (de k n),(ext fun j n=>by
  dsimp[Q,D];simp_rw[mul_apply];rw[i4 .univ (f:=fun k y=>(E y^(i+1)) j k*E y k n) fun k _=>M (t.1 j k) (de k n),show iG v _=_ from map_sum I _ .univ,<- sN];exact(sJ rfl fun k _=>(N (t.1 j k) (de k n)).trans (rQ (_+·*_) ((lB (pe (i+1) j k)).trans (s3 ℝ _)))).trans sL).trans (by
  change Q (B i)*E x+B i x*Q E=_;rw[t.2,e1];dsimp[B];noncomm_ring)⟩);have ho (i:ℕ):∀ j n,nA (2*i)
  ((O^i) j n):=i.rec (fun j n u k=>if e:j=n then by
  rw[r6,e,one_apply_eq,p',if_neg (mt (rQ card) k)]else by
  rw[r6,one_apply_ne e];rfl) fun _ t j n u k=>(by
  rw[r5];exact(sa u univ _).trans (sQ fun e _=>w1_1 (t j e) (ao e n) u (by rwa[<-Nat.mul_succ])));have hl (i:ℕ):∀ j n u,2*i≤u.card->(E x ^i) j n u=(O^i) j n u:=i.rec (fun _ _ _ _=>rfl) fun i t j n u k=>(by
  have S (C H:MG (2*m)):(C*H) j n u=_:=sa u .univ fun e=>C j e*H e n;rw[r5,r5,S,S];rw[Nat.mul_succ]at k;exact sJ rfl fun e _=>sJ rfl fun w s=>by
   have:=card_sdiff_add_card_eq_card (mem_powerset.mp s);have c:=fe e n (u\w);rcases lt_trichotomy
    w.card (2*i) with h|h|h<;>[simp[c (by omega),O,ao e n (u\w) (by omega)];rw[t j e w h.ge,c (by
    omega)];simp[t j e w h.le,ho i j e w h.ne']]);rw[Z (P (W o p) (m+1)) (by omega),sl,smul_eq_zero]at y;let⟨u,t⟩:=ep l;rw[show bvG m A μ X θ=fun y=>Y y*(E y^m).trace from rfl,show q4 (dG _ x)=q4 (D _) from(su _).symm.trans (rQ _ (i' ..).symm),N (t:=fun y=>(E y^m).trace) V (.fun_sum fun i _=>u i i),eq_neg_of_add_eq_zero_left (y.resolve_left (r9 _ z)),show D (fun y=>(E y^m).trace)=0 by
    dsimp[D,trace];rw[i4 .univ fun i _=>u i i,show iG v _=_ from map_sum I _ .univ,<-sN];exact(rQ trace t).trans ((trace_sub ..).trans (sub_eq_zero.mpr (jY (pe m)))),sl,sj,neg_one_mul];exact
   rQ (-·) ((sa Finset.univ .univ _).trans ((sJ rfl fun i _=>hl m i i Finset.univ (by
   simp;omega)).trans (sa Finset.univ .univ _).symm))
def y7 {m n} (h:2*m=n) (c:Fin m->ℝ) (x:Euc n):Gr n:=∑ j,c j•(x ⟨2*j.1,by omega⟩•e1 ⟨2*j.1+1,by omega⟩-x ⟨2*j.1+1,by omega⟩•e1 ⟨2*j.1,by omega⟩)
lemma cd_θLoc {m n} (h:2*m=n) c:ContDiff ℝ ∞ (y7 h c):=by unfold y7;fun_prop
lemma p5θLoc {m n} (h:2*m=n) c x:nA 1 (y7 h c x):=fun u g=>(tE ..).trans (sQ fun _ _=>by change _*(_*eS _ u-_*eS _ u)=0;simp[eS,show ∀ i,u≠{i} by rintro _ rfl;exact g rfl])
lemma y6 {m n} (_:1≤m) (h:2*m=n) c x:q4 (dG (fun y=>gC (‖y‖^2)) x * y7 h c x*dG (y7 h c) x^(m-1))=2^m*(m-1).factorial*(∏ j,c j)*‖x‖^2:=by
 subst h;rcases m with _|m;(· omega);let M:=m+1
 let p (j:Fin M):Fin (2*M):=⟨2*j.1,by omega⟩;let q (j:Fin M):Fin (2*M):=⟨2*j.1+1,by omega⟩;let B j:=e1 (p j)*e1 (q j);let d j:=2*c j;let W:=∑ j,d j•B j;let G:=∑ i,(2*x i)•e1 i;let e (T:Finset (Fin M)):=filter (fun i:Fin (2*M)=>(⟨i.1/2,by omega⟩:Fin M)∈T) univ;have N:=hasStrictFDerivAt_norm_sq x;have O j:=gP (rh (q j)) (rh (p j))
 have F j (a:Gr (2*M)) u:(B j*a) u=
   if p j∈u/\q j∈u then a ((u.erase (p j)).erase (q j)) else 0:=by
  dsimp only[B];rw[rW,lp,lp];by_cases k:p j∈u/\q j∈u
  · rw[if_pos k,if_pos k.1,if_pos (mem_erase.mpr ⟨by simp[p,q,Fin.ext_iff],k.2⟩),<-rW,show gS {p j} _*gS {q j} _=1 by
      rw[w1_F (notMem_erase (p j) _),w1_F (notMem_erase (q j) _),<-r7]
      refine Even.neg_one_pow ⟨_,rQ ((filter (· < p j) (u.erase (p j))).card+card ·) (Finset.ext fun⟨rv,hr⟩=>?_)⟩
      rcases j with ⟨jv,hj⟩;dsimp only[M]at hr hj
      by_cases h:⟨rv,hr⟩∈u<;>simp only[mem_filter,mem_erase,ne_eq,<-Fin.val_fin_lt,Fin.ext_iff,p,q,h,and_true,and_false];swap;· simp
      omega,r']
  · by_cases l:p j∈u<;>simp[l,not_and.mp k]
 have R (r:ℕ):∀ T,(W^r) (e T)=if T.card=r then r.factorial * ∏ j∈T,d j else 0:=r.rec (fun T=>if k:T = ∅ then by simp[k,e,p']
   else let⟨j,l⟩:=nonempty_iff_ne_empty.mpr k
    by simp[k,p',ne_empty_of_mem (show p j∈e T by simp[e,p,l])]) fun r ih T=>by
   rw[pow_succ',sI];refine(tE ..).trans ?_
   have A j:((e T).erase (p j)).erase (q j)=e (T.erase j):=Finset.ext fun a=>by
    rcases a with ⟨av,ha⟩;rcases j with ⟨jv,hj⟩;dsimp only[M]at ha hj
    by_cases h:(⟨av/2,by omega⟩:Fin M)∈T<;>simp only[e,p,q,mem_erase,mem_filter,tD,tz,ne_eq,Fin.ext_iff,h,and_true,and_false];omega
   have P j:p j∈e T/\q j∈e T↔j∈T:=have h1:(⟨2*j.1/2,by omega⟩:Fin M)=j:=tM (by dsimp;omega)
    have h2:(⟨(2*j.1+1)/2,by omega⟩:Fin M)=j:=tM (by dsimp;omega)
    ⟨fun k=>h1▸(mem_filter.mp k.1).2,fun k=>⟨mem_filter.mpr ⟨mem_univ _,h1.symm▸k⟩,mem_filter.mpr ⟨mem_univ _,h2.symm▸k⟩⟩⟩
   have E j:(d j•B j*W^r) (e T)=if j∈T then d j*(W^r) (e (T.erase j)) else 0:=by
    rw[s7,w1_s,F,A];by_cases k:j∈T<;>simp[k,(P j).mpr,mt (P j).mp]
   rw[sJ rfl fun j _=>E j,<-sum_filter,filter_mem_eq_inter,Finset.univ_inter]
   split_ifs with g
   · rw[sJ rfl fun j k=>by
      rw[ih,if_pos (by rw[card_erase_of_mem k,g];rfl),tT,mul_prod_erase _ d k],
     sum_const,g,nsmul_eq_mul,Nat.factorial_succ];push_cast;ring
   · exact sQ fun j k=>r_2 _
      (by rw[ih,if_neg (by have:=card_erase_add_one k;omega)])
 have eW:qY W:=kk _ fun _ _ _ k=>r_2 _ (jm (rh _) (rh _) _ k)
 have iW:iG x W=(2:ℝ)•y7 rfl c x:=by
  change iGL x W=_;simp only[W,y7,map_sum,map_smul,d,smul_sum,sZ,B];refine sJ rfl fun j _=>?_
  rw[show iGL x (e1 (p j)*e1 (q j))=_ from jb x ..,lB (rh _),if_pos rfl,jA,jA,iv,neg_one_smul,sx,iL,smul_sub,sZ,sZ,sub_eq_add_neg];simp only[<-s6,sT,sZ];congr 2<;>congr 1<;>ring
 have er (r:ℕ):qY (W^r):=r.rec lP fun _ t=>by rw[r5];exact jm t eW
 have iP (r:ℕ):iG x (W^(r+1))=(r+1:ℝ)•(iG x W*W^r):=r.rec (by simp) fun r ih=>by
  rw[r5 (n:=r+1),jb,ih,lB (er (r+1)),if_neg Bool.false_ne_true,s3,s7,gO (er (r+1))];push_cast;simp only[sY,s3,r5,<-rW]
 have gI (a:Gr (2*M)):(G*iG x a) univ=2*‖x‖^2*a univ:=by
  dsimp only[G];rw[sI,EuclideanSpace.norm_sq_eq,sH,sI];refine(w1_u ..).trans (sJ rfl fun i _=>?_)
  rw[s7,w1_s,lp,if_pos (tD _),show iG x a (univ.erase i)=_ from tE ..,sS i (fun l _ ne=>by simp[gS,mem_erase,ne]) (by simp)];simp only[Real.norm_eq_abs,sq_abs,Pi.smul_apply,smul_eq_mul,if_neg (Finset.notMem_erase i univ),insert_erase (tD i)];linear_combination 2*x i^2*a univ*oQ (notMem_erase i univ)
 let s (i j:Fin (2*M)):=(eP i).smulRight (e1 j);let L j:=c j•(s (p j) (q j)-s (q j) (p j))
 have dN:dG (fun y=>gC (‖y‖^2)) x=G:=(mo (f:=(‖·‖^2)) N.differentiableAt).trans
  (by simp[G,N.hasFDerivAt.fderiv,kV,PiLp.inner_apply,PiLp.single_apply])
 have dT:dG (y7 rfl c) x=W:=(i4 .univ (f:=fun j=>⇑(L j)) fun j _=>(L j).differentiableAt).trans
   (sJ rfl fun j _=>by
    rw[dG,(L j).fderiv];change ∑ i,e1 i*(c j•(sB _ i (p j)•e1 (q j) - sB _ i (q j)•e1 (p j)))=_
    simp only[s8,r4,sN,<-smul_sum,ka,ite_smul,s4,s3,mul_ite,sl,sum_ite_eq,tD,if_true,O j,sub_neg_eq_add,<-two_smul ℝ,sZ,rX (c j),B,d])
 have eq:=gI (W^(m+1));rw[iP m,iW,s7,sZ,s8,w1_s,rQ (W^(m+1)) (Finset.ext fun _=>by simp[e]:_=e univ),R (m+1),if_pos (card_fin M),Nat.factorial_succ,prod_mul_distrib,prod_const,card_fin]at eq;rw[Nat.add_sub_cancel,dN,dT,rW,q4];refine mul_left_cancel₀ (show(2*(M:ℝ))≠0 by positivity) ?_;dsimp only[M]at eq⊢;push_cast at eq⊢;linear_combination eq
def lv s :=Real.smoothTransition ((4/3)*(1-s))
lemma fH:ContDiff ℝ ∞ lv/\(∀ s≤1/4,lv s=1)/\(∀ s≥1,lv s=0)/\∀ s,0≤lv s/\lv s≤1:=open Real.smoothTransition in⟨Real.smoothTransition.contDiff.comp (by fun_prop),fun _ _ =>one_of_one_le (by linarith),fun _ _=>zero_of_nonpos (by linarith),fun _=>⟨nonneg _,le_one _⟩⟩
lemma fO {m n} (_:1≤m) (h:2*m=n) :∫ x:Euc n,-deriv lv (‖x‖^2)*((‖x‖^2)^(m-1))⁻¹=Real.pi^m/(m-1).factorial:=open Real ENNReal intervalIntegral
 Metric in by
 subst h;rcases m with _|m;(· omega);let⟨c,a,b,_⟩:=fH;let N:=2*(m+1);let g s:=-deriv lv
  s*(s^m)⁻¹;let P:=Real.pi;let I q:=∫ t in -(P/2)..P/2,cos t^q;let B q:=ball (0:Euc q);let V q:=volume.real (B q 1);have K {q s} (o:0<s):volume (B q s)=.ofReal (s^q)*volume (B q 1):=(by
  simpa using volume.addHaar_ball_of_pos (0:Euc q) o);have W (q:ℕ):(q+1:ℝ)*I q*I (q+1)=2*P:=q.rec (by simp[I,P];ring) fun q i=>(by
  rw[show I (q+2)=(q+1)/(q+2)*I q by simp[I,P,integral_cos_pow],<-i];push_cast;field_simp;ring);have
  R q:V (q+1)=V q*I (q+1):=(by
  let f (u:ℝ):=(1-u^2).sqrt;obtain⟨_,e,o⟩:=w4_k q;have s:∫ u in (-1)..1,f u^q=I (q+1):=(by
   simpa[P]using(integral_comp_mul_deriv (a:=-(P/2)) (b:=P/2) (fun t _=>hasDerivAt_sin t) continuous_cos.continuousOn (g:=(f ·^q)) (by fun_prop)).symm.trans (integral_congr fun t k=>by
     rw[Set.uIcc_of_le (by linarith[pi_pos])]at k;simp[f,<-cos_eq_sqrt_one_sub_sin_sq k.1 k.2,<- r5]));
  dsimp[V,Measure.real];rw[<-o.measure_preimage measurableSet_ball.nullMeasurableSet,e,Measure.prod_apply (measurableSet_ball.preimage w4_e.measurable),lintegral_congr fun u=>show _=(Set.Ioo (-1) 1).indicator (fun u=>.ofReal (f u^q)*volume (B q 1)) u by(rw[show Prod.mk u⁻¹'_=B q (f u) by ext y;simp[B,f,lt_sqrt (tt _),<-sq_lt_one_iff₀ (tt _),EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,eC,uncurry,lt_sub_iff_add_lt'],indicator];split_ifs with k<;>[exact K (sqrt_pos.mpr (by nlinarith[k.1,k.2]));simp[B,f,sqrt_eq_zero'.mpr (by rcases not_and_or.mp k with h|h<;>nlinarith:1-u^2≤0)]]),lintegral_indicator
  measurableSet_Ioo,lintegral_mul_const _ (by fun_prop),toReal_mul,<-
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun _=>by positivity) (by fun_prop),<-
  integral_Ioc_eq_integral_Ioo,<-integral_of_le (by norm_num),s,rX]);have M (q:ℕ):V (2*q)=P^q/
  q.factorial:=q.rec (by simp[V,Measure.real,ou,show B 0 1=Set.univ by ext x;simp[B,Subsingleton.elim x 0]]) fun q i=>(by
  have:=W (2*q+1);push_cast at*;rw[Nat.mul_succ,R,R,i,rW,show I _*I _=P/(q+1) by
   field_simp;linarith];simp[Nat.factorial_succ,r5];field_simp);have d:=(contDiff_infty_iff_deriv.mp c).2;let em:=@Eventually.mono
 have Z {s u} (k:lv=ᶠ[𝓝 s]fun _=>u):g s
  =0:=(by simp[g,k.deriv_eq]);have z {s} (k:1<s):g s=0:=Z (em (Ioi_mem_nhds k) fun _ u=>b _ u.le);have C:ContDiff ℝ 1 g:=contDiff_iff_contDiffAt.mpr fun s=>if k:s<1/4 then
  contDiffAt_const.congr_of_eventuallyEq (em (Iio_mem_nhds k) fun _ w=>Z (em (Iio_mem_nhds w) fun _ u=>a _ u.le))else(d.neg.of_le lT).contDiffAt.mul ((contDiffAt_id.pow _).inv (r9 _ fun e:s=0=>k (by linarith)));have D:=C.continuous_deriv_one;have F:=C.differentiable sy;have q:=D.comp (tb (X:=Euc N));have z4:g 4=0:=z (by norm_num);rw[Nat.add_sub_cancel,show(∫ x:Euc N,_)=∫ x,g (‖x‖^2) from rfl,<- setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B N 2) fun _ k=>z (by simp[B]at k;nlinarith),r_4 measurableSet_ball fun y k=>show g _=-∫ t in Ioc 0 4,(Ioi (‖y‖^2)).indicator (deriv g) t by(rw[setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,sup_of_le_right (tv _),<-integral_of_le (by simp at k;nlinarith[tt y]),integral_deriv_eq_sub (fun t _=>F t) (D.intervalIntegrable ..),z4,sv,sw]),MeasureTheory.integral_neg,integral_integral_swap (by rw[Measure.prod_restrict];exact(((q.norm.continuousOn.integrableOn_compact ((isCompact_closedBall 0 2).prod isCompact_Icc)).mono_set (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)).mono' (q.aestronglyMeasurable.indicator (isOpen_lt (by fun_prop) tb).measurableSet) (.of_forall fun _=>norm_indicator_le_norm_self ..))),r_4 measurableSet_Ioc fun t
  k=>show _=V N*(t^(m+1)*deriv g t) by
   rw[show(fun y:Euc N=>indicator _ _ t)=(B N t.sqrt).indicator fun _=>deriv g t from rV fun _=>by simp[B,indicator,lt_sqrt (tt _)],setIntegral_indicator measurableSet_ball,Set.inter_eq_right.mpr (ball_subset_ball (sqrt_le_iff.mpr ⟨zero_le_two,by linarith[k.2]⟩)),setIntegral_const,smul_eq_mul,Measure.real,K (sqrt_pos.mpr k.1),toReal_mul,toReal_ofReal (by
   positivity),r8,sq_sqrt k.1.le];dsimp only[V,Measure.real];ring,
  MeasureTheory.integral_const_mul,<-integral_of_le (by norm_num),integral_mul_deriv_eq_deriv_mul (fun t _=>hasDerivAt_pow (m+1) t) (fun t _=>(F t).hasDerivAt) (Continuous.intervalIntegrable (by
  fun_prop) ..) (D.intervalIntegrable ..)];simp only[z4,sl,zero_pow m.succ_ne_zero,ss,su,sv,mul_neg,sw,Nat.add_sub_cancel,rW,intervalIntegral.integral_const_mul];rw[integral_of_le (by norm_num),r_4 measurableSet_Ioc fun t k=>show t^m*g t=-deriv lv t by(dsimp[g];rw[tT,sF (r9 m k.1.ne'),sf]),<-
  integral_of_le (by norm_num),intervalIntegral.integral_neg,integral_deriv_eq_sub (fun t _=>c.differentiable iN t) (d.continuous.intervalIntegrable ..),b 4 (by norm_num),a 0 (by norm_num),M];simp[P,Nat.factorial_succ];field_simp
def iK {k} (w:Fin (2*k)->ℝ):pZ (4*k):=LinearMap.toContinuousLinearMap ⟨⟨fun y=>WithLp.toLp 2 fun i=>let a:=w ⟨i.1/2,by omega⟩;if _:i.1%2=
 0 then -a*y ⟨i.1+1,by omega⟩ else a*y ⟨i.1-1,by omega⟩,by intros;ext;dsimp;split_ifs<;>ring⟩,by
 intros;ext;dsimp;split_ifs<;>ring⟩
lemma fE {k} w y j :iK (k:=k) w y ⟨2*j.1,by omega⟩=-w j*y ⟨2*j.1+1,by omega⟩/\iK w y ⟨2*j.1+1,by omega⟩=w j*y ⟨2*j.1,by omega⟩:=by simp[iK,Nat.add_mod,Nat.mul_add_div]
lemma eZ {k} w :LinearMap.trace ℝ (Euc (4*k)) ((iK w).toLinearMap^(2*k))=2*(-1)^k*∑ j,w j^(2*k):=by
 let R:=iK w;have r:=fE w;let L:=R.toLinearMap;have p (q:ℕ):∀ y (j:Fin (2*k)),let a:=(- w j^2)^q;(L^(2*q)) y ⟨2*j.1,by omega⟩=a*y ⟨2*j.1,by omega⟩/\(L^(2*q)) y ⟨2*j.1+1,by omega⟩=a*y ⟨2* j.1+1,by omega⟩:=q.rec (by simp) fun _ h y j=>(by
  rw[Nat.mul_succ,r7];simp only[Module.End.mul_apply,h,r5];constructor<;>change _*R (R y)
   _=_<;>[rw[(r _ j).1,(r _ j).2];rw[(r _ j).2,(r _ j).1]]<;>ring);let e:=finCongr (by omega:2*(2*k)
  =4*k);let F i:=(L^(2*k)) (sB _ i) i;rw[LinearMap.trace_eq_matrix_trace ℝ (sB _),show((L^(2* k)).toMatrix _ _).trace=∑ i,F i by simp[Matrix.trace,F];rfl,<-e.sum_comp F,rW,sH,sH];exact(w4_s (F∘e)).trans (sJ rfl fun j _=>by
  simp only[F,Function.comp_apply,e,finCongr_apply,Fin.cast_mk,(p k _ j).1,(p k _ j).2,ka,if_true,sf,neg_eq_neg_one_mul (w j^2),mul_pow,<-r8];ring)
def oh r:Set (Euc r):=WithLp.ofLp ⁻¹' Set.univ.pi fun _=>Icc 0 (2*Real.pi)
lemma w4_c {r}:IsCompact (oh r):=(PiLp.homeomorph 2 _).isClosedEmbedding
 |>.isCompact_preimage (isCompact_univ_pi fun _=>isCompact_Icc)
lemma qu {r F} [rD F] {g:Euc r->F} (h:Continuous g):
 IntegrableOn g (oh r):=h.continuousOn.integrableOn_compact w4_c
def om {r} {F:Type} [rD F] [rS F]
 (g:Euc r->F):F:=(2*Real.pi)⁻¹^r•∫ u in oh r,g u
lemma w4_0:oh 0=Set.univ:=Set.ext fun _=>by simp[oh]
lemma w4_f {r F} [rD F] [rS F] {g:Euc (r+1)->F}
 (h:Continuous g):om g=(2*Real.pi)⁻¹•∫ t in (0:ℝ)..2*Real.pi,om (g∘eC t):=by
 obtain⟨e,q,m⟩:=w4_k r;simp_rw[om,intervalIntegral.integral_of_le Real.two_pi_pos.le,<-integral_Icc_eq_integral_Ioc,integral_smul,sZ,<-pow_succ'];congr 1
 rw[<-m.setIntegral_preimage_emb e.measurableEmbedding,q,show uncurry eC ⁻¹' oh (r+1)= Icc 0 (2*Real.pi) ×ˢ oh r from Set.ext fun⟨_,_⟩=>by
   simp only[oh,Set.mem_preimage,mem_univ_pi,mem_prod]
   exact Fin.forall_fin_succ.trans (by simp[uncurry,eC])]
 exact setIntegral_prod _ ((h.comp w4_e).continuousOn.integrableOn_compact (isCompact_Icc.prod w4_c))
lemma pv {r F} [rD F] [rS F] {g:Euc (r+1)->F}
 (h:Continuous g):Continuous fun t=>om (g∘eC t):=continuous_const.smul
 (continuous_parametric_integral_of_continuous (f:=fun t u=>g (eC t u)) (h.comp w4_e) w4_c)
lemma fJ {r F} [rD F] [rS F] [CompleteSpace F] (c:F):
 om (r:=r) (fun _=>c)=c:=r.rec (by
  rw[om,w4_0,setIntegral_const,Measure.real,ou];simp) fun _ ih=>by
 rw[w4_f tc];simp only[comp_def,ih,intervalIntegral.integral_const,su,sZ];rw[inv_mul_cancel₀ Real.two_pi_pos.ne',s3]
lemma gg {r F G} [rD F] [rS F] [CompleteSpace F]
 [rD G] [rS G] [CompleteSpace G] (L:F →L[ℝ] G) {g:Euc r->F}
 (h:Continuous g):L (om g)=om (L∘g):=by
 rw[om,om,map_smul,<-L.integral_comp_comm (qu h)];rfl
lemma gu {r F} [rD F] [rS F] {f g:Euc r->F}
 (a:Continuous f) (b:Continuous g):om (fun u=>f u+g u)=om f+om g:=by
 rw[om,om,om,<-sT,<-integral_add (qu a) (qu b)]
lemma gc {r} {g:Euc r->ℝ} (h:Continuous g) (p:∀ u,0<g u):0<om g:=by
 induction r with
 | zero=>rw[om,r6,s3,w4_0,show g=fun _=>g 0 from rV fun u=>rQ g (Subsingleton.elim u 0),setIntegral_const,Measure.real,ou];simpa using p 0
 | succ _ i=>
  have q t:=i (h.comp (w4_e.comp (.prodMk_right t))) fun u=>p (eC t u);rw[w4_f h];exact mul_pos (inv_pos.mpr Real.two_pi_pos) (intervalIntegral.integral_pos Real.two_pi_pos (pv h).continuousOn (fun _ _=>(q _).le) ⟨0,by simp[Real.two_pi_pos.le],q 0⟩)
lemma gw {r F} [rD F] [rS F] {g:Euc r->F}
 (c:Continuous g) (p:∀ u j,g (u+(2*Real.pi)•sB r j)=g u) v:
 om (fun u=>g (u+v))=om g:=open intervalIntegral in by
 induction r with
 | zero=>exact rQ om (rV fun _=>rQ g (by rw[Subsingleton.elim v 0,sj]))
 | succ r i=>
  let P:=2*Real.pi;let h t:=om (g∘eC t);have a:=(pv c).intervalIntegrable (μ:=volume)
  have q t:h (t+P)=h t:=rQ om (rV fun u=>(rQ g (by
   ext l;cases l using Fin.cases<;>simp[eC,P])).trans (p _ 0))
  rw[w4_f (g:=fun u=>g (u+v)) (c.comp (continuous_id.add tc)),w4_f c]
  simp_rw[show ∀ t,om ((fun u=>g (u+v))∘eC t)=h (t+v 0) from fun t=>(rQ om (rV fun _=>rQ g (by ext l;cases l using Fin.cases<;>rfl))).trans (i (c.comp (w4_e.comp (.prodMk_right _))) (fun u j=>(rQ g (by
    ext l;cases l using Fin.cases<;>[simp[eC]; simp only[uncurry,comp_apply,eC,PiLp.add_apply,PiLp.smul_apply,Fin.cons_succ,ka,smul_eq_mul,mul_ite,sf,sl,Fin.succ_inj]])).trans (p _ j.succ)) (WithLp.toLp 2 (Fin.tail v)))]
  rw[integral_comp_add_right,sh,<-integral_add_adjacent_intervals (a _ P) (a P _),show ∫ t in P..P+v 0,h t=_ by simpa[rY (v 0),q] using
    (integral_comp_add_right h P (a:=0) (b:=v 0)).symm,rY,
   integral_add_adjacent_intervals (a 0 _) (a _ P)]
lemma gF {r n F} [rD F] [rS F] [CompleteSpace F] {U}
 (o:IsOpen U) {g:Euc r->Euc n->F} (h:∀ u,∀ x∈U,ContDiffAt ℝ ∞ (uncurry g) (u,x))
 {x} (w:x∈U):ContDiffAt ℝ ∞ (fun y=>om (g · y)) x:=open Metric in by
 let I:=inr ℝ (Euc r) (Euc n)
 have D {G} [rD G] [rS G] [CompleteSpace G] {f:Euc r->Euc n->G}
  (h:∀ u,∀ y∈U,ContDiffAt ℝ ∞ (uncurry f) (u,y)):
  let d u y:=(fderiv ℝ (uncurry f) (u,y)).comp I
  (∀ u,∀ y∈U,ContDiffAt ℝ ∞ (uncurry d) (u,y))/\∀ y∈U,HasFDerivAt (fun z=>om (f · z)) (om (d · y)) y:=by
  intro d;have b u {y} (v:y∈U):=((compL ℝ _ _ G).flip I).contDiff.comp_contDiffAt _
   ((h u y v).fderiv_right (m:=∞) (by exact_mod_cast le_top))
  have c {y} (v:y∈U):Continuous (f · y):=continuous_iff_continuousAt.mpr fun u=>(h u y v).continuousAt.comp (f:=(·,y)) (by fun_prop)
  refine⟨fun _ _=>b _,fun y v=>?_⟩;have N:=o.mem_nhds v
  have k:Continuous (d · y):=continuous_iff_continuousAt.mpr fun u=>(b u v).continuousAt.comp (f:=(·,y)) (by fun_prop)
  let⟨z,p,s⟩:=nhds_basis_closedBall.mem_iff.mp N;let⟨_,e⟩:=(w4_c.prod (isCompact_closedBall y z)).exists_bound_of_continuousOn fun q m=>(b q.1 (s m.2)).continuousAt.continuousWithinAt;exact(hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=fun z u=>d u z) (closedBall_mem_nhds y p) (Eventually.mono N fun _ v=>(c v).aestronglyMeasurable) (qu (c v)) k.aestronglyMeasurable ((ae_restrict_mem w4_c.measurableSet).mono fun u m z v=>e (u,z) ⟨m,v⟩) (integrableOn_const w4_c.measure_lt_top.ne) (.of_forall fun u _ v=>((h u _ (s v)).differentiableAt iN).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..))).const_smul _
 have N:=o.mem_nhds w;refine contDiffAt_infty.mpr fun j=>?_
 induction j generalizing F x with
 | zero=>exact contDiffAt_zero.mpr ⟨U,N,fun _ v=>((D h).2 _ v).continuousAt.continuousWithinAt⟩
 | succ _ i=>exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨U,N,(D h).2⟩,i (D h).1 w N⟩
abbrev px {E F:Type} [rD E] [rS E]
    [rD F] [rS F] (f:E->F) (x:E):=ContDiffAt ℝ ∞ f x
abbrev oo {E F:Type} [rD E] [rS E]
    [rD F] [rS F] (f:E->F) (x:E):=DifferentiableAt ℝ f x
abbrev kr {n:ℕ} (L:pZ n):ℝ:=L.toLinearMap.det
abbrev nF {n:ℕ} (M:ru n):=atlas (Euc n) M.Carrier
abbrev jI:=@Filter.Eventually.mono
abbrev nL:=@ContinuousLinearMap.ext
abbrev jg:=@Finset.sum_apply
def l7 {V} [rD V] [rS V] (A B:V →L[ℝ] V):(V →L[ℝ] V) →L[ℝ] V →L[ℝ] V:=(compL ℝ _ _ _ A).comp ((compL ℝ _ _ _).flip B)
lemma lN {k:ℕ} {M:Type*} [AddCommMonoid M] (f:Fin (4*k)->M):
    ∑ i,f i=∑ j:Fin (2*k),(f ⟨2*j.1,by omega⟩+f ⟨2*j.1+1,by omega⟩):=by
  rw[<-((finProdFinEquiv:Fin (2*k)×Fin 2 ≃ _).trans (finCongr (by omega))).sum_comp f,tF];exact sJ rfl fun _ _=>by simp[Fin.sum_univ_two,finProdFinEquiv,rY 1]
lemma w5_ns {n:ℕ}:ContDiff ℝ ∞ fun z:Euc n=>‖z‖^2:=by
  simpa[EuclideanSpace.norm_sq_eq] using
    ContDiff.sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>(eP i).contDiff.pow 2
lemma lY {n:ℕ} {f:Euc n->ℝ} {x:Euc n} {c:ℝ} (h:f =ᶠ[𝓝 x] fun _=>c):
    dG (gC (n:=n)∘f) x=0:=by
  simp[dG,(show gC (n:=n)∘f =ᶠ[𝓝 x] fun _=>gC c from h.mono fun _=>rQ gC).fderiv_eq]
lemma ju {ε r:ℝ} (hε : 0 < ε) (h : ε≤r):lv (r^2 / ε^2)=0:=fH.2.2.1 _ ((one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith))
lemma kO {n:ℕ} (a:Fin n->ℝ) (j:Fin n):(∑ i,a i•(e1 i:Gr n)) {j}=a j:=(jg _ _ _).trans<|by simp[w1_s,e1,w1_e]
lemma ma {n:ℕ} (v:Euc n) (a:Fin n->ℝ):
    iG v (∑ i,a i•e1 i) ∅ = ∑ i,a i*v i:=by
  rw[oP];exact sJ rfl fun j _=>by rw[kO,rX]
lemma mf {n:ℕ} {G:Type} [rD G] [rS G]
    (L:Euc n →L[ℝ] G) (v):∑ p,v p•L (sB n p)=L v:=by simpa using(iC L v).symm
abbrev nH {n:ℕ} (A:qw n) (X:Euc n->Euc n) (x:Euc n):pZ n:=fderiv ℝ X x+A x (X x)
abbrev j7 {n:ℕ} (L S:pZ n):pZ n:=L.adjoint.comp (S.comp L)
abbrev kW {n:ℕ} (X:Euc n->Euc n) (G:Euc n->pZ n) (x:Euc n):
    Gr n:=∑ l,inner ℝ (X x) (G x (sB n l))•e1 l
abbrev kU (k:ℕ) (A:qw (4*k)) (X:Euc (4*k)->Euc (4*k))
    (G:Euc (4*k)->pZ (4*k)):=bvG (2*k) A (nH A X) X (kW X G)
lemma lG {n:ℕ} (v:Euc n) (S:pZ n):
    iG v (∑ l,inner ℝ v (S (sB n l))•e1 l) ∅ = inner ℝ v (S v):=by
  rw[ma,<-mf S v];simp[inner_sum,tk,rX]
lemma mX {n:ℕ} (L H:pZ n) (v:Euc n):
    pbG L (∑ l,inner ℝ (L v) (H (sB n l))•e1 l)=
      ∑ l,inner ℝ v (j7 L H (sB n l))•e1 l:=by
  change pn L _=_;simp only[map_sum,map_smul,show ∀ l,pn L (e1 l)=_ from i2 L,smul_sum,sZ];rw[sum_comm];refine sJ rfl fun j _=>?_;rw[<-sum_smul];congr 1;simp only[j7,r_0,r_7]
  conv_rhs=>rw[<-mf H (L (sB n j))]
  simp[inner_sum,tk,rX]
lemma kT {E F G:Type} [rD E] [rS E]
    [rD F] [rS F] [rD G] [rS G]
    {g:E×F->G} {a:E} {x:F} (h:px g (a,x)):
    px (fun q:E×F=>fderiv ℝ (fun y=>g (q.1,y)) q.2) (a,x):=
  (((compL ℝ F (E×F) G).flip (.inr ℝ E F)).contDiff.contDiffAt.comp (a,x) (h.fderiv_right (m:=(⊤:ℕ∞)) (by simp))).congr_of_eventuallyEq<|(mc (m:=1) h).mono
    fun q hq=>((hq.differentiableAt sy).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
lemma mu {n:ℕ} {G:Type} [rD G] [rS G]
    {F:ℝ×Euc n->G} {x:Euc n} (hF:ContDiffAt ℝ 2 F (0,x)) (v:Euc n):
    HasDerivAt (fun t=>fderiv ℝ (fun y=>F (t,y)) x v)
      (fderiv ℝ (fun y=>deriv (fun t=>F (t,y)) 0) x v) 0:=by
  have ev:=hF.eventually (by simp);have dF:=((hF.fderiv_right (m:=1) (by norm_num)).differentiableAt sy).hasFDerivAt;have er:(fun y=>deriv (fun t=>F (t,y)) 0) =ᶠ[𝓝 x] fun y=>fderiv ℝ F (0,y) (1,0):=((continuous_const.prodMk s9).continuousAt.eventually ev).mono fun y h=>((h.differentiableAt sz).hasFDerivAt.comp_hasDerivAt 0 ((tS 0).prodMk (r_8 0 y))).deriv
  rw[show fderiv ℝ (fun y=>deriv (fun t=>F (t,y)) 0) x v= fderiv ℝ (fderiv ℝ F) (0,x) (0,v) (1,0) from rQ (· v) (er.fderiv_eq.trans ((apply ℝ G ((1:ℝ),(0:Euc n))).hasFDerivAt.comp x (dF.comp x (hasFDerivAt_prodMk_right 0 x))).fderiv),<-(hF.isSymmSndFDerivAt (by simp)).eq (1,0) (0,v)]
  exact((apply ℝ G ((0:ℝ),v)).hasFDerivAt.comp_hasDerivAt 0 (dF.comp_hasDerivAt 0 ((tS 0).prodMk (r_8 0 x)))).congr_of_eventuallyEq
    (((continuous_id.prodMk tc).continuousAt.eventually ev).mono fun t h=>rQ (· v) ((h.differentiableAt sz).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv)
lemma mn {n:ℕ} {φ : Euc n->Euc n} {A B:qw n} {X Y:Euc n->Euc n} {x:Euc n}
    (h:gj φ A B x) (dX:oo X x) (dY:oo Y (φ x))
    (hX:(fun y=>fderiv ℝ φ y (X y)) =ᶠ[𝓝 x] Y∘φ):
    (fderiv ℝ φ x).comp (nH A X x)=(nH B Y (φ x)).comp (fderiv ℝ φ x):=nL fun w=>by
  have h1:=rQ (· w)<|(((h.1.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).differentiableAt iN).hasFDerivAt.clm_apply dX.hasFDerivAt).fderiv.symm.trans
    (hX.fderiv_eq.trans (dY.hasFDerivAt.comp x (h.1.differentiableAt iN).hasFDerivAt).fderiv)
  have h2:=rQ (· w) (h.2.2.self_of_nhds (X x))
  simp only[add_apply,map_add,r_0,nH,show fderiv ℝ φ x (X x)=Y (φ x) from hX.self_of_nhds,i8 h.1 (X x) w]at h1 h2⊢;rw[h2,<-h1];abel
lemma jG {n:ℕ} (v:Euc n) (p q:Fin n):
    iGL v (e1 p*e1 q)=v p•e1 q-v q•e1 p:=by
  change iG v _=_;rw[jb,jA,jA,lB (rh p),iv,if_pos rfl,neg_one_smul,sx,iL];abel
lemma jH {n:ℕ} {a:Euc n->Fin n->ℝ} {x:Euc n} (da:∀ i,oo (a · i) x):
    dG (fun y=>∑ i,a y i•e1 i) x=∑ i,∑ j,fderiv ℝ (a · i) x (sB n j)•(e1 j*e1 i):=by
  rw[i4 .univ (f:=fun i y=>a y i•e1 i) fun i _=>(da i).smul (tf _)]
  exact sJ rfl fun i _=>by
    rw[gD (da i) (tf _),mo (da i),sI];simp[dG,s7]
lemma lb {n:ℕ} {A:qw n} {F:ℝ×Euc n->Euc n} {X:Euc n->Euc n} {x:Euc n}
    (hA:px A x) (hF:px F (0,x)) (h0:(fun y=>F (0,y)) =ᶠ[𝓝 x] id)
    (hX:∀ᶠ y in 𝓝 x,HasDerivAt (fun t=>F (t,y)) (X y) 0) (cX:px X x)
    (hG:∀ᶠ t in 𝓝 (0:ℝ),gj (fun y=>F (t,y)) A A x):
    dM (scM∘rn∘nH A X) x+aM A x*scM (rn (nH A X x)) -
      scM (rn (nH A X x))*aM A x = -(fun i j=>iG (X x) (omM A x i j)):=by
  have dX:(fun y=>deriv (fun t=>F (t,y)) 0) =ᶠ[𝓝 x] X:=hX.mono fun _ h=>h.deriv;have f0:fderiv ℝ (fun y=>F (0,y)) x = .id ℝ _:=h0.fderiv_eq.trans fderiv_id;have x0:F (0,x)=x:=h0.self_of_nhds;have dA:=hA.differentiableAt iN;have dX1:=(cX.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).differentiableAt iN;have dm:=dX1.add (dA.clm_apply (cX.differentiableAt iN))
  have m1 (u):HasDerivAt (fun t=>fderiv ℝ (fun y=>F (t,y)) x u) (fderiv ℝ X x u) 0:=by
    simpa[dX.fderiv_eq] using mu (hF.of_le lT) u
  have dmu (v w):fderiv ℝ (nH A X) x v w=fderiv ℝ X x (A x v w) -
      fderiv ℝ A x (X x) v w+fderiv ℝ A x v (X x) w-A x v (fderiv ℝ X x w):=by
    have hd:(fun y=>deriv (fun t=>fderiv ℝ (fun z=>F (t,z)) y w) 0) =ᶠ[𝓝 x]
        (fderiv ℝ X · w):=(dX.eventually_nhds.and ((continuous_const.prodMk s9).continuousAt.eventually (mc (m:=2) hF))).mono
      fun _ ⟨e,h⟩=>(mu h w).deriv.trans (rQ (· w) (EventuallyEq.fderiv_eq (𝕜:=ℝ) e))
    have hm:=(mu (((kT hF).clm_apply th).of_le lT) v).congr_of_eventuallyEq
      (((continuous_id.prodMk tc).continuousAt.eventually (mc (m:=2) hF)).mono fun _ h=>(nD (((h.comp x (contDiffAt_const.prodMk tg)).fderiv_right (m:=1) (by norm_num)).differentiableAt sy) w v).symm)
    rw[hd.fderiv_eq,nD dX1 w v]at hm;have m0:HasDerivAt (fun t=>A (F (t,x))) (fderiv ℝ A x (X x)) (0:ℝ):=by have h:=c_d (g:=fun t=>F (t,x)) (x0.symm▸dA.hasFDerivAt) hX.self_of_nhds;rwa[x0]at h
    have m1':HasDerivAt (fun t=>A (F (t,x)) (fderiv ℝ (fun y=>F (t,y)) x v))
        (A x (fderiv ℝ X x v)+fderiv ℝ A x (X x) v) 0:=by
      have h:=m0.clm_apply (m1 v);rwa [x0,f0,id_apply,rY]at h
    have m2:HasDerivAt (fun t=>A (F (t,x)) (fderiv ℝ (fun y=>F (t,y)) x v) (fderiv ℝ (fun y=>F (t,y)) x w)) (A x v (fderiv ℝ X x w)+(A x (fderiv ℝ X x v) w+fderiv ℝ A x (X x) v w)) 0:=by
      have h:=m1'.clm_apply (m1 w);rwa [x0,f0,id_apply,rY]at h
    have e1:=(m1 (A x v w)).unique<|(m2.add hm).congr_of_eventuallyEq
      (hG.mono fun _ h=>rQ (· w) (h.2.2.self_of_nhds v))
    have df:=rQ (fun L:Euc n →L[ℝ] pZ n=>L v w)
      (dX1.hasFDerivAt.add ((hA.differentiableAt iN).hasFDerivAt.clm_apply (cX.differentiableAt iN).hasFDerivAt)).fderiv
    change fderiv ℝ (nH A X) x v w=_ at df;simp only[add_apply,flip_apply,r_0]at df;rw[df,eq_sub_of_add_eq' e1.symm];abel
  have c1 (L:Euc n →L[ℝ] ℝ) (v):∑ p,L (sB n p)*v p=L v:=by
    simpa[rX] using mf L v
  have cE (E:pZ n) (v i):∑ l,E (sB n l) i*v l=E v i:=c1 ((eP i).comp E) v;ext i m
  have rhs:iG (X x) (omM A x i m)=∑ j,eQ A x (X x) (sB n j) (sB n m) i•e1 j:=by
    let R (u v):=eQ A x u v (sB n m) i;have u {F} [rD F] [rS F] (L:Euc n →L[ℝ] F) (g:F →ₗ[ℝ] ℝ):∑ p,g (L (sB n p))*X x p=g (L (X x)):=by rw[iC L (X x),map_sum];simp[rX]
    have rL (v):∑ p,R (sB n p) v*X x p=R (X x) v:=by
      simp only[R,eQ,sub_apply,add_apply,r_0,PiLp.sub_apply,PiLp.add_apply,sub_mul,r3,sN,sL]
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (u (fderiv ℝ A x) ⟨⟨fun L=>L v (sB n m) i,fun _ _=>rfl⟩,fun _ _=>rfl⟩) (u (fderiv ℝ A x v) ⟨⟨fun L=>L (sB n m) i,fun _ _=>rfl⟩,fun _ _=>rfl⟩)) (u (A x) ⟨⟨fun L=>L (A x v (sB n m)) i,fun _ _=>rfl⟩,fun _ _=>rfl⟩)) (u (A x) ⟨⟨fun L=>A x v (L (sB n m)) i,fun _ _=>by simp⟩,fun _ _=>by simp⟩)
    have sk (p q):R (sB n p) (sB n q) = -R (sB n q) (sB n p):=by simp[R,eQ];ring
    change iGL (X x) _=_;rw[iO dA,map_smul,tF];simp only[rn,map_sum,map_smul,jG,smul_sub,sZ,sN];rw[sum_comm (f:=fun p j=>(R (sB n p) (sB n j)*X x p)•e1 j)]
    have rR (j):∑ p,R (sB n j) (sB n p)*X x p = -R (X x) (sB n j):=((sJ rfl fun p _=>by rw[sk j p,sx]).trans (sP _)).trans (rQ (-·) (rL _))
    simp only[<-sum_smul];rw[sJ rfl fun j _=>rQ (·•e1 j) (rL (sB n j)),sJ rfl fun j _=>rQ (·•e1 j) (rR j)]
    simp only[<-sN,<-sub_smul,smul_sum,sZ]
    exact sJ rfl fun _ _=>rQ (·•_) (by ring)
  have dfi:=(eP i).hasFDerivAt.comp x (dm.hasFDerivAt.clm_apply (hasFDerivAt_const (sB n m) _));change dG (gC∘fun y=>nH A X y (sB n m) i) x+_-_ = -(iG (X x) (omM A x i m));rw[rhs,mo (f:=fun y=>nH A X y (sB n m) i) dfi.differentiableAt];simp only[Matrix.mul_apply,aM,scM,rn,sI,sH,s7,s8,iL,iv,sZ,<-sP,<-s6];rw[sum_comm (f:=fun l j=>(A x _ _ _*_)•e1 j),sum_comm (f:=fun l j=>(A x (sB n j) (sB n m) l*_)•e1 j)];simp only[<-sum_smul,<-sL,<-sN,<-sY,<-sub_smul]
  refine sJ rfl fun j _=>rQ (·•e1 j) ?_
  rw[show(fun y=>nH A X y (sB n m) i)=fun y=>eP i (nH A X y (sB n m)) from rfl,i7 (f:=fun y=>nH A X y (sB n m)) (eP i) (dm.clm_apply (tf _)),nD (f:=nH A X) dm,show eP i (fderiv ℝ (nH A X) x (sB n j) (sB n m))=fderiv ℝ (nH A X) x (sB n j) (sB n m) i from rfl,cE (A x (sB n j)),show ∑ l,A x (sB n j) (sB n m) l*nH A X x (sB n l) i=_ from (sJ rfl fun _ _=>rX _ _).trans (cE (nH A X x) _ i),dmu];simp[nH,eQ];ring
lemma jX {n:ℕ} {a:Euc n->Fin n->ℝ} {F:ℝ×Euc n->Euc n} {X:Euc n->Euc n}
    {x:Euc n} (ha:∀ i,px (a · i) x) (hF:px F (0,x))
    (h0:(fun y=>F (0,y)) =ᶠ[𝓝 x] id)
    (hX:∀ᶠ y in 𝓝 x,HasDerivAt (fun t=>F (t,y)) (X y) 0) (cX:px X x)
    (hI:∀ᶠ t in 𝓝 (0:ℝ),pbG (fderiv ℝ (fun y=>F (t,y)) x) (∑ i,a (F (t,x)) i•e1 i)= ∑ i,a x i•e1 i):
    iG (X x) (dG (fun y=>∑ i,a y i•e1 i) x)=
      -dG (fun y=>gC (iG (X y) (∑ i,a y i•e1 i) ∅)) x:=by
  have da (i):=(ha i).differentiableAt iN;have x0:F (0,x)=x:=h0.self_of_nhds;have dX:(fun y=>deriv (fun t=>F (t,y)) 0) =ᶠ[𝓝 x] X:=hX.mono fun _ h=>h.deriv;have f0:fderiv ℝ (fun y=>F (0,y)) x = .id ℝ _:=h0.fderiv_eq.trans fderiv_id
  have key (j):fderiv ℝ (a · j) x (X x) + ∑ i,a x i*fderiv ℝ X x (sB n j) i=0:=by
    have hd:HasDerivAt (fun t=>∑ i,a (F (t,x)) i*fderiv ℝ (fun y=>F (t,y)) x (sB n j) i)
        (∑ i,(fderiv ℝ (a · i) x (X x)*sB n j i+a x i*fderiv ℝ X x (sB n j) i)) 0:=
      .fun_sum fun i _=>by
        have dm:=(HasFDerivAt.comp_hasDerivAt (f:=fun t=>F (t,x)) (0:ℝ) (show HasFDerivAt (fun y=>a y i) _ (F (0,x)) by rw[x0];exact(da i).hasFDerivAt) hX.self_of_nhds).mul ((eP i).hasFDerivAt.comp_hasDerivAt 0 (show HasDerivAt (fun t=>fderiv ℝ (fun y=>F (t,y)) x (sB n j)) (fderiv ℝ X x (sB n j)) 0 by rw[<-dX.fderiv_eq];exact mu (hF.of_le lT) (sB n j)));dsimp only[comp_def]at dm;rwa [x0,f0,id_apply]at dm
    simpa[sL,ka] using(hd.congr_of_eventuallyEq (hI.mono fun t h=>by
      have h1:(pn (fderiv ℝ (fun y=>F (t,y)) x) _) {j}=_:=rU h {j};rw[map_sum,kO,w1_u]at h1
      exact h1.symm.trans (sJ rfl fun i _=>by
        rw[map_smul];change a _ i*pbG _ (e1 i) {j}=_;rw[i2,kO]))).unique
      (r_8 0 (a x j))
  have hf:HasFDerivAt (fun y=>∑ i,a y i*X y i) _ x:=.fun_sum fun i _=>(da i).hasFDerivAt.mul ((eP i).hasFDerivAt.comp x (cX.differentiableAt iN).hasFDerivAt);simp_rw[ma];change iGL (X x) _ = -dG (gC∘fun y=>∑ i,a y i*X y i) x;rw[jH da,mo (f:=fun y=>∑ i,a y i*X y i) hf.differentiableAt,show fderiv ℝ (fun y=>∑ i,a y i*X y i) x=_ from hf.fderiv];simp only[map_sum,map_smul,jG,smul_sub,sZ,sN,_root_.sum_apply,add_apply,smul_apply,r_0,smul_eq_mul,<-sP,<-s6,show ∀(v:Euc n) i,eP i v=v i from fun _ _=>rfl]
  rw[show(∑ i,∑ j,(fderiv ℝ (a · i) x (sB n j)*X x j)•e1 i)= ∑ j,fderiv ℝ (a · j) x (X x)•e1 j from sJ rfl fun j _=>by
      rw[<-sum_smul];congr 1;simpa[rX] using mf (fderiv ℝ (a · j) x) (X x),
    sum_comm (f:=fun i j=>(fderiv ℝ (a · i) x (sB n j)*X x i)•e1 j)]
  simp only[<-sum_smul,<-sN,<-sub_smul]
  exact sJ rfl fun j _=>rQ (·•e1 j)<|by
    simp only[neg_add_rev,sL,sP,rX (X x _)];linarith [key j]
lemma kX {k:ℕ} {M:ru (4*k)} (D:cw k M)
    {e f:t5 M.Carrier (Euc (4*k))} (u) {x} (hx:x∈e.target)
    (hu:D.act u (e.symm x)∈f.source):
    ∀ᶠ y in 𝓝 x,y∈e.target/\D.act u (e.symm y)∈f.source:=
  (e.isOpen_inter_preimage_symm (f.open_source.preimage (D.v7.continuous.comp (.prodMk_right u)))).mem_nhds ⟨hx,hu⟩
lemma lz {k:ℕ} {M:ru (4*k)} (D:cw k M)
    {e f:t5 M.Carrier (Euc (4*k))} (he:e∈nF M) (hf:f∈nF M) (u) {x}
    (hx:x∈e.target) (hu:D.act u (e.symm x)∈f.source):
    px (fun q:Euc D.y4×Euc (4*k)=>f (D.act q.1 (e.symm q.2))) (u,x)/\px (f∘D.act u∘e.symm) x/\Bijective (fderiv ℝ (f∘D.act u∘e.symm) x)/\px (fun q:Euc D.y4×Euc (4*k)=>fderiv ℝ (f∘D.act q.1∘e.symm) q.2) (u,x):=by
  have jt {e' f'} (he':e'∈nF M) (hf':f'∈nF M) (v) {y} (hy:y∈e'.target)
      (hv:D.act v (e'.symm y)∈f'.source):
      px (fun q:Euc D.y4×Euc (4*k)=>f' (D.act q.1 (e'.symm q.2))) (v,y):=
    contMDiffAt_iff_contDiffAt.mp<|((pB hf').contMDiffAt (f'.open_source.mem_nhds hv)).comp
      (v,y)<|D.v7.contMDiffAt.comp (v,y)<|ContMDiffAt.prodMk (I':=𝓡 D.y4)
      (J':=𝓡 (4*k)) contDiffAt_fst.contMDiffAt<|((kY he').contMDiffAt (e'.open_target.mem_nhds hy)).comp (v,y) contDiffAt_snd.contMDiffAt
  have j1:=jt he hf u hx hu;have cx:px (f∘D.act u∘e.symm) x:=j1.comp x (contDiffAt_const.prodMk tg)
  have ci:px (e∘D.act (-u)∘f.symm) (f (D.act u (e.symm x))):=(jt hf he (-u) (f.map_source hu) (by simp[f.left_inv hu,<-D.v9,D.v8,e.map_target hx])).comp _
      (contDiffAt_const.prodMk tg)
  refine⟨j1,cx,gB fun h0=>sy (α:=ℝ) ?_,kT j1⟩
  have dt:=rQ kr ((fderiv_comp x (ci.differentiableAt iN) (cx.differentiableAt iN)).symm.trans ((show(e∘D.act (-u)∘f.symm) ∘(f∘D.act u∘e.symm) =ᶠ[𝓝 x] id from(kX D u hx hu).mono fun _ ⟨hy,h⟩=>by
        simp[f.left_inv h,<-D.v9,D.v8,e.right_inv hy]).fderiv_eq.trans fderiv_id))
  rwa [show kr ((fderiv ℝ _ _).comp _)=_ from LinearMap.det_comp _ _,h0,sl,show kr (.id ℝ _)=1 from LinearMap.det_id,ty]at dt
lemma m8 {k:ℕ} (hn:2*(2*k)=4*k) {w:Fin (2*k)->ℝ} (hw:∀ j,w j≠0)
    {S:pZ (4*k)} (hS:S.toLinearMap.IsSymmetric)
    (hP:∀ v,v≠0->0< inner ℝ v (S v)) (hC:S.comp (iK w)=(iK w).comp S):
    ∃ T:Euc (4*k) ≃L[ℝ] Euc (4*k),0<kr (T:pZ (4*k))/\(∀ u,inner ℝ (iK w (T u)) (S (iK w (T u)))=‖u‖^2)/\∀ u,(∑ l,inner ℝ (iK w (T u)) (S (T (sB _ l)))•e1 l)=
        y7 hn (fun j=>(w j)⁻¹) u:=by
  let eb:=hS.eigenvectorBasis finrank_euclideanSpace_fin;let ev:=hS.eigenvalues finrank_euclideanSpace_fin;have hev (i):S (eb i)=ev i•eb i:=hS.apply_eigenvectorBasis _ i;have oi:=orthonormal_iff_ite.mp eb.orthonormal
  have vp (i):0<ev i:=by
    simpa[hev,tk,oi] using hP _ (eb.orthonormal.ne_zero i)
  let mkD (b:Module.Basis (Fin (4*k)) ℝ (Euc (4*k))) (d:Fin (4*k)->ℝ):pZ (4*k):=(b.constr ℝ fun i=>d i•b i).toContinuousLinearMap
  have dD (b) {d} (hd:∀ i,0<d i):0<kr (mkD b d):=by
    rw[kr,<-LinearMap.det_toMatrix b,show LinearMap.toMatrix b b _=Matrix.diagonal d from Matrix.ext fun i j=>by by_cases e:i=j<;>simp[mkD,LinearMap.toMatrix_apply,e],Matrix.det_diagonal];exact prod_pos fun i _=>hd i
  let Hi:=mkD eb.toBasis fun i=>(√(ev i))⁻¹;let Δ:=mkD (sB _) fun i=>|w ⟨i.1/2,by omega⟩|⁻¹;have hHi (i):Hi (eb i)=(√(ev i))⁻¹•eb i:=by simp[Hi,mkD]
  have hΔ (i) : Δ (sB _ i) = |w ⟨i.1/2,by omega⟩|⁻¹•sB _ i:=by simp[Δ,mkD]
  have hHS (a c):inner ℝ (Hi a) (S (Hi c))=inner ℝ a c:=by
    rw[<-eb.sum_repr a,<-eb.sum_repr c];simp only[map_sum,map_smul,hHi,hev,sZ,sum_inner,inner_sum,tl,tk,oi];refine sJ rfl fun i _=>sJ rfl fun _ _=>?_
    split_ifs with h;swap;· ring
    cases h;field_simp [(Real.sqrt_pos.mpr (vp i)).ne'];rw[Real.sq_sqrt (vp i).le]
  have hHJ (v):iK w (Hi v)=Hi (iK w v):=by
    rw[<-eb.sum_repr v];simp only[map_sum,map_smul];refine sJ rfl fun i _=>rQ _<|ext_inner_left ℝ fun u=>?_
    rw[<-eb.sum_repr u];simp only[sum_inner,tl]
    refine sJ rfl fun l _=>rQ (_ * ·) ?_
    have hl:inner ℝ (eb l) (Hi (iK w (eb i)))=
        (√(ev l))⁻¹ * inner ℝ (eb l) (iK w (eb i)):=by
      conv_lhs=>rw[<-eb.sum_repr (iK w (eb i))]
      simp[hHi,inner_sum,tk,oi,rX,eb.repr_apply_apply]
    rw[hHi,map_smul,tk,hl]
    by_cases h0:inner ℝ (eb l) (iK w (eb i))=0;· simp[h0]
    have e:=rQ (fun E:pZ (4*k)=>inner ℝ (eb l) (E (eb i))) hC;simp only[r_0,show inner ℝ (eb l) (S _)=inner ℝ (S (eb l)) _ from(hS (eb l) _).symm,hev,map_smul,tl,tk]at e;rw[mul_right_cancel₀ h0 e]
  have Δc (u i) : Δ u i = |w ⟨i.1/2,by omega⟩|⁻¹ * u i:=by
    have h : Δ u i=∑ l,(u l•Δ (sB _ l)) i:=(rQ (· i) (iC Δ u)).trans (_root_.map_sum (eP i) _ .univ)
    simp only[hΔ,PiLp.smul_apply,ka,smul_eq_mul,mul_ite,sf,sl,sum_ite_eq,tD,↓reduceIte]at h;exact h.trans (rX _ _)
  have hd:0<kr (Hi.comp Δ):=by
    change 0<(Hi.toLinearMap.comp Δ.toLinearMap).det;rw[LinearMap.det_comp]
    exact mul_pos (dD _ fun i=>inv_pos.mpr (Real.sqrt_pos.mpr (vp i)))
      (dD _ fun _=>inv_pos.mpr (abs_pos.mpr (hw _)))
  have w2 (j):(w j * |w j|⁻¹)^2=1:=by
    rw[mul_pow,inv_pow,sq_abs,sF (r9 2 (hw j))]
  have wi (j):w j * |w j|⁻¹ * |w j|⁻¹ = (w j)⁻¹:=mul_left_cancel₀ (hw j) (by rw[sF (hw j)];linear_combination w2 j);refine⟨(LinearEquiv.ofBijective _ (gB hd.ne')).toContinuousLinearEquiv,hd,fun u=>?_,fun u=>?_⟩
  · change inner ℝ (iK w (Hi (Δ u))) (S (iK w (Hi (Δ u))))=_
    simp only[hHJ,hHS,tq,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs];rw[lN,lN];refine sJ rfl fun j _=>?_;simp only[(fE w (Δ u) j).1,(fE w (Δ u) j).2,Δc,show 2*j.1/2=j.1 by omega,show(2*j.1+1)/2=j.1 by omega];linear_combination (u ⟨2*j.1,by omega⟩^2+u ⟨2*j.1+1,by omega⟩^2)*w2 j
  · change (∑ l,inner ℝ (iK w (Hi (Δ u))) (S (Hi (Δ (sB _ l))))•e1 l)=_
    simp only[hHJ,hHS,hΔ,tk,show ∀(v:Euc (4*k)) l,inner ℝ v (sB _ l)=v l from fun _ _=>by simp[kV,EuclideanSpace.inner_single_right]];rw[lN,y7];refine sJ rfl fun j _=>?_;simp only[(fE w (Δ u) j).1,(fE w (Δ u) j).2,Δc,smul_sub,sZ,show 2*j.1/2=j.1 by omega,show(2*j.1+1)/2=j.1 by omega];rw[rY,sub_eq_add_neg,<-s6];congr 2<;>[linear_combination u ⟨2*j.1,by omega⟩*wi j; linear_combination -u ⟨2*j.1+1,by omega⟩*wi j]
lemma lk {n r:ℕ} (ε:ℝ) (L:pZ n) {a:Gr n} (ha:nA r a):
    pbG (ε•L) a=(ε^r)•pbG L a:=by
  have fp (s:Finset (Fin n)) (f:Fin n->Gr n) (l:List (Fin n)):
      (l.map fun i=>if i∈s then ε•f i else 1).prod=
        (ε^(l.filter (·∈s)).length)•(l.map fun i=>if i∈s then f i else 1).prod:=by
    induction l with
    | nil=>simp
    | cons i xs ih=>by_cases h:i∈s<;>simp[h,ih,smul_mul_smul_comm,pow_succ']
  simp only[pbG,smul_sum];refine sJ rfl fun s _=>?_
  by_cases h:s.card=r;swap;· simp[ha s h]
  have ef:(fun i=>if i∈s then ∑ j,((ε•L) (sB n j)) i•e1 j else (1:Gr n))=
      fun i=>if i∈s then ε•∑ j,L (sB n j) i•e1 j else 1:=rV fun _=>by
    simp[smul_sum,sZ]
  rw[List.ofFn_eq_map,List.ofFn_eq_map,ef,fp,show((List.finRange n).filter (·∈s)).length= r from(List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm.trans ((rQ card (by ext;simp)).trans h),smul_comm]
set_option maxHeartbeats 400000 in
lemma kc {k:ℕ} (hk:1≤k) (hn:2*(2*k)=4*k) {w:Fin (2*k)->ℝ}
  (hw:∀ j,w j≠0) {A:qw (4*k)} {X:Euc (4*k)->Euc (4*k)}
  {G:Euc (4*k)->pZ (4*k)} {x0:Euc (4*k)} {U:Set (Euc (4*k))}
  (hUo:IsOpen U) (hx0:x0∈U) (hrc:∀{y},y∈U->px A y/\px X y/\px G y)
  (hX0:X x0=0) (T:Euc (4*k) ≃L[ℝ] Euc (4*k)) {J:pZ (4*k)}
  (hJ:(T.symm:pZ (4*k)).comp ((fderiv ℝ X x0).comp (T:pZ (4*k)))=J)
  (htr:LinearMap.trace ℝ _ ((fderiv ℝ X x0).toLinearMap^(2*k))= 2*(-1:ℝ)^k * ∑ j,w j^(2*k))
  (h1:∀ u,inner ℝ (J u) (j7 (T:pZ (4*k)) (G x0) (J u))=‖u‖^2)
  (h2:∀ u,kW J (fun _=>j7 (T:pZ (4*k)) (G x0)) u= y7 hn (fun j=>(w j)⁻¹) u):
  Tendsto (fun ε:ℝ=>∫ u in Metric.ball (0:Euc (4*k)) 2,ε^(4*k)*kr (T:pZ (4*k)) * q4 (dG (gC∘fun x=>lv (‖T.symm (x-x0)‖^2 / ε^2)) (x0 + ε•T u) * kU k A X G (x0 + ε•T u))) (𝓝[>] 0)
   (𝓝 (-(2*(-1:ℝ)^k*(2*Real.pi)^(2*k)*(∑ j,w j^(2*k)) / ∏ j,w j))):=by
 let n:=4*k;let TL:pZ n:=(T:pZ n);let TI:pZ n:=(T.symm:pZ n);let ψ (ε:ℝ) (u:Euc n):=x0 + ε•T u;let cl (t:ℝ):=max 0 (min 1 t);let cut0:=gC (n:=n)∘fun z:Euc n=>lv (‖z‖^2);let cJ:=l7 TI TL;let pJ:=l7 TL.adjoint TL;let X1 (ε:ℝ) (u:Euc n):Euc n:=∫ t in Icc (0:ℝ) 1,cJ (fderiv ℝ X (ψ (cl t * ε) u)) u;let G1 (ε:ℝ) (u:Euc n):pZ n:=pJ (G (ψ ε u));let θ1 (ε:ℝ) (u:Euc n):=kW (X1 ε) (G1 ε) u;let d1 (ε:ℝ) (u:Euc n):Gr n:=∑ l,∑ j,(inner ℝ (cJ (fderiv ℝ X (ψ ε u)) (sB n j)) (G1 ε u (sB n l))+ε * inner ℝ (X1 ε u) (pJ (fderiv ℝ G (ψ ε u) (T (sB n j))) (sB n l)))•(e1 j*e1 l);let s1 (ε:ℝ) (u:Euc n):ℝ:=inner ℝ (X1 ε u) (G1 ε u (X1 ε u));let M1 (ε:ℝ) (u:Euc n):MG n:=(ε^2)•pbM TL (omM A (ψ ε u))-scM (rn (nH A X (ψ ε u)));let Φ0 (ε:ℝ) (u:Euc n):ℝ:=q4 (dG cut0 u * ((∑ q∈range (2*k),(s1 ε u^(q+1))⁻¹•(θ1 ε u*d1 ε u^q)) * (M1 ε u^(2*k)).trace));let Φ (ε:ℝ) (u:Euc n):ℝ:=@ite _ (1/3<‖u‖/\‖u‖<3/2) (Classical.propDecidable _) (Φ0 ε u) 0
 have x10 (u):X1 0 u=J u:=by
  have cj:cJ (fderiv ℝ X x0)=J:=hJ;simp[X1,ψ,cj,Measure.real,Real.volume_Icc]
 have s10 (u):s1 0 u=‖u‖^2:=by simpa[s1,x10,G1,pJ,l7,j7,TL,ψ] using h1 u
 have sq1 {r:ℝ} (p:1<r):(1:ℝ)<r^2:=by nlinarith only[p]
 have sq4 {r:ℝ} (p:0≤r) (q:r<1/2):r^2<1/4:=by nlinarith only[p,q]
 have dc0 {u:Euc n} (h:‖u‖<1/2\/1<‖u‖):dG cut0 u=0:=h.elim
  (fun l=>lY (c:=1) (jI (w5_ns.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (sq4 (tt u) l))) fun _ (r:_<_)=>fH.2.1 _ r.le))
  fun l=>lY (c:=0) (jI (w5_ns.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (sq1 l))) fun _ (r:_<_)=>fH.2.2.1 _ r.le)
 have Φe (ε u) : Φ ε u=if 1/2≤‖u‖/\‖u‖≤1 then Φ0 ε u else 0:=by
  dsimp only[Φ];by_cases h:1/2≤‖u‖/\‖u‖≤1
  · rw[if_pos ⟨by linarith only[h.1],by linarith only[h.2]⟩,if_pos h]
  · rw[if_neg h];split_ifs;swap;· rfl
    change q4 (dG cut0 u*_)=0
    rw[dc0 (if l:(1:ℝ)/2≤‖u‖ then .inr (not_le.mp (h ⟨l,·⟩)) else .inl (not_le.mp l)),ss];rfl
 rcases Metric.eventually_nhds_iff.mp (((continuous_const.add T.continuous).continuousAt (x:=(0:Euc n))).preimage_mem_nhds (hUo.mem_nhds (by simpa using hx0))) with ⟨r0,hr0,hrb⟩
 let eA:=r0/3;have heA:0<eA:=by positivity
 have sb {ε} {u:Euc n} (hε : ε∈Icc 0 eA) (hu:‖u‖≤2) : ψ ε u∈U:=by
  simpa[ψ] using hrb (show dist (ε•u) 0<r0 by
   rw[dist_zero_right,tu,Real.norm_of_nonneg hε.1]
   have p:=mul_le_mul hε.2 hu (tt u) heA.le;dsimp only[eA]at p;linarith only[p,hr0])
 have clm (t) {ε} (hε : ε∈Icc 0 eA):cl t * ε∈Icc 0 eA:=⟨mul_nonneg (le_max_left ..) hε.1,(mul_le_of_le_one_left hε.1 (max_le zero_le_one (min_le_left ..))).trans hε.2⟩;have cψj (ε u):px (fun q:ℝ×Euc n=>ψ q.1 q.2) (ε,u):=contDiffAt_const.add (contDiffAt_fst.smul (TL.contDiff.contDiffAt.comp _ contDiffAt_snd))
 have ca {E:Type} [rz E] {ε u} {g:Euc n->E} (hg:ContinuousAt g (ψ ε u)):
   ContinuousAt (fun q:ℝ×Euc n=>g (ψ q.1 q.2)) (ε,u):=
  ContinuousAt.comp (g:=g) hg (cψj ε u).continuousAt
 let Ann:Set (Euc n):={u|1/3≤‖u‖/\‖u‖≤3/2}
 have hAk:IsCompact Ann:=(isCompact_closedBall (0:Euc n) 2).of_isClosed_subset
  ((isClosed_le tc continuous_norm).inter (isClosed_le continuous_norm tc))
  fun _ h=>mem_closedBall_zero_iff.mpr (by linarith only[h.2])
 let KA:Set (ℝ×Euc n):=Icc 0 eA ×ˢ Ann;have:rB KA:=isCompact_iff_compactSpace.mp (isCompact_Icc.prod hAk)
 have cX0:Continuous fun q:KA=>X1 q.1.1 q.1.2:=continuous_parametric_integral_of_continuous (s:=Icc (0:ℝ) 1)
   (f:=fun(q:KA) t=>cJ (fderiv ℝ X (ψ (cl t*q.1.1) q.1.2)) q.1.2)
   (continuous_iff_continuousAt.mpr fun rt=>by
    have p1:Continuous fun r:KA×ℝ=>cl r.2*r.1.1.1:=(continuous_const.max (continuous_const.min tb)).mul
      ((continuous_fst.comp continuous_subtype_val).comp ta)
    have p2:Continuous fun r:KA×ℝ=>r.1.1.2:=(continuous_snd.comp continuous_subtype_val).comp ta;have cp:ContinuousAt (fun r:KA×ℝ=>ψ (cl r.2*r.1.1.1) r.1.1.2) rt:=continuousAt_const.add (p1.continuousAt.smul (TL.continuous.comp p2).continuousAt);have cd:=((hrc (sb (clm rt.2 rt.1.2.1) (by linarith only[rt.1.2.2.2]))).2.1.fderiv_right (m:=1) lT).continuousAt;have cf:ContinuousAt (fun r:KA×ℝ=>fderiv ℝ X (ψ (cl r.2*r.1.1.1) r.1.1.2)) rt:=cd.comp_of_eq cp rfl
    exact((cJ.continuous.continuousAt.comp_of_eq cf rfl).clm_apply p2.continuousAt))
   isCompact_Icc
 have:rB Ann:=isCompact_iff_compactSpace.mp hAk
 have cs1:Continuous fun q:Icc 0 eA×Ann=>s1 q.1.1 q.2.1:=by
  have cx:=TL.continuous.comp (cX0.comp (.subtype_mk ((continuous_subtype_val.comp ta).prodMk (continuous_subtype_val.comp tb)) fun q=>⟨q.1.2,q.2.2⟩));have cG0:Continuous fun q:Icc 0 eA×Ann=>G (ψ q.1.1 q.2.1):=continuous_iff_continuousAt.mpr fun q=>ContinuousAt.comp (g:=G) (hrc (sb q.1.2 (by linarith only[q.2.2.2]))).2.2.continuousAt (continuousAt_const.add ((continuous_subtype_val.comp ta).continuousAt.smul (TL.continuous.comp (continuous_subtype_val.comp tb)).continuousAt));have cl {X E F} [rz X] [rD E] [rS E] [rD F] [rS F] {f:X->E →L[ℝ] F} {g:X->E} (u:Continuous f) (v:Continuous g):Continuous (fun y=>f y (g y)):=u.clm_apply v;exact(cx.inner (cl cG0 cx)).congr fun q=>by simp[s1,G1,pJ,l7,TL,r_7]
 obtain⟨d,hd,hdW⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cs1) (1/18) (by norm_num)
 have hsp {a:Icc 0 eA} (ha:a.1<d) (u:Ann):0<s1 a.1 u.1:=by
  have h0:=hdW (a:=⟨⟨0,tU,heA.le⟩,u⟩) (b:=⟨a,u⟩) (by simpa[Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg a.2.1]using⟨ha,hd⟩);change dist (s1 0 u.1) (s1 a.1 u.1)<_ at h0;rw[Real.dist_eq,s10,abs_lt]at h0;have p:=u.2.1;have q:=h0.2;nlinarith only[p,q]
 let ε1:=min eA (d/2);have hε1:0 < ε1:=lt_min heA (half_pos hd)
 have cΦ : Continuous (fun q:Icc 0 ε1×Euc n=>Φ q.1.1 q.2):=continuous_iff_continuousAt.mpr fun⟨a,u⟩=>by
   by_cases h:1/3<‖u‖/\‖u‖<3/2
   · have hA:a.1∈Icc 0 eA:=⟨a.2.1,a.2.2.trans (min_le_left ..)⟩
     have hu:u∈Ann:=⟨h.1.le,h.2.le⟩;have hU:=sb hA (by linarith only[h.2]);obtain⟨cAq,cXq,cGq⟩:=hrc hU;have hs:0<s1 a.1 u:=hsp (a:=⟨a.1,hA⟩) (have p:=a.2.2.trans (min_le_right eA (d/2));by linarith only[p,hd]) ⟨u,hu⟩;have pj:ContinuousAt (fun q:Icc 0 ε1×Euc n=>(q.1.1,q.2)) (a,u):=(continuous_subtype_val.comp ta).continuousAt.prodMk continuousAt_snd;have hmem:∀ᶠ q:Icc 0 ε1×Euc n in 𝓝 (a,u),(q.1.1,q.2)∈KA:=(continuousAt_snd.norm.eventually (Filter.inter_mem (isOpen_Ioi.mem_nhds (x:=‖u‖) h.1) (isOpen_Iio.mem_nhds (x:=‖u‖) h.2))).mono fun q hq=>⟨⟨q.1.2.1,q.1.2.2.trans (min_le_left ..)⟩,hq.1.le,hq.2.le⟩;have cx:ContinuousAt (fun q:Icc 0 ε1×Euc n=>X1 q.1.1 q.2) (a,u):=tendsto_nhds.mpr fun V hVo hV=>let⟨U,hUo,hU⟩:=isOpen_induced_iff.mp (hVo.preimage cX0);Filter.mem_of_superset (Filter.inter_mem (pj (hUo.mem_nhds ((Set.ext_iff.mp hU ⟨(a.1,u),hA,hu⟩).mpr hV))) hmem) fun _ ⟨h1,h2⟩=>(Set.ext_iff.mp hU ⟨_,h2⟩).mp h1;have cG1:=pJ.continuous.continuousAt.comp (ca cGq.continuousAt);have cdX:=ca (cXq.fderiv_right (m:=1) lT).continuousAt;have cdG:=ca (cGq.fderiv_right (m:=1) lT).continuousAt
     have cM (i m):ContinuousAt (fun q:ℝ×Euc n=>M1 q.1 q.2 i m) (a.1,u):=((continuousAt_fst.pow 2).smul ((pn TL).continuous.continuousAt.comp (ca (i1 cAq i m).continuousAt))).sub
      (((gCL n).comp (eP i)).continuous.continuousAt.comp ((cdX.add (c_t (ca cAq.continuousAt) (ca cXq.continuousAt))).clm_apply continuousAt_const))
     have pm (r:ℕ):∀ i m,ContinuousAt (fun q:ℝ×Euc n=>(M1 q.1 q.2^r) i m)
       (a.1,u):=r.rec (fun _ _=>continuousAt_const) fun r ih i m=>
      (show(fun q:ℝ×Euc n=>(M1 q.1 q.2^(r+1)) i m)=fun q=>∑ l,(M1 q.1 q.2^r) i l*M1 q.1 q.2 l m from rV fun _=>by
        simp[r5,Matrix.mul_apply]) ▸
       tendsto_finsetSum _ fun l _=>(ih i l).mul (cM l m)
     have ct:ContinuousAt (fun q:Icc 0 ε1×Euc n=>θ1 q.1.1 q.2) (a,u):=tendsto_finsetSum _ fun l _=>ContinuousAt.smul (ContinuousAt.inner (𝕜:=ℝ) cx ((cG1.comp_of_eq pj rfl).clm_apply (continuousAt_const (y:=sB n l)))) (continuousAt_const (y:=e1 l));have cd':ContinuousAt (fun q:Icc 0 ε1×Euc n=>d1 q.1.1 q.2) (a,u):=tendsto_finsetSum _ fun _ _=>tendsto_finsetSum _ fun _ _=>(((((cJ.continuous.continuousAt.comp cdX).clm_apply continuousAt_const).inner (cG1.clm_apply continuousAt_const)).comp_of_eq pj rfl).add ((continuous_subtype_val.comp ta).continuousAt.mul (cx.inner (((pJ.continuous.continuousAt.comp (c_t cdG continuousAt_const)).clm_apply continuousAt_const).comp_of_eq pj rfl)))).smul continuousAt_const;have cs0:ContinuousAt (fun q:Icc 0 ε1×Euc n=>s1 q.1.1 q.2) (a,u):=by have h1:=ContinuousAt.inner (𝕜:=ℝ) (TL.continuous.continuousAt.comp cx) (c_t ((ca cGq.continuousAt).comp_of_eq pj rfl) (TL.continuous.continuousAt.comp cx));exact h1.congr (.of_forall fun _=>by simp[s1,G1,pJ,l7,TL,r_7])
     have csm:ContinuousAt (fun q:Icc 0 ε1×Euc n=>∑ r∈range (2*k),(s1 q.1.1 q.2^(r+1))⁻¹•(θ1 q.1.1 q.2*d1 q.1.1 q.2^r)) (a,u):=tendsto_finsetSum _ fun r _=>((cs0.pow (r+1)).inv₀ (r9 _ hs.ne')).smul (ct.mul (cd'.pow r));have ctrp {X Y E:Type} [rz X] [rz Y] [rz E] [AddCommMonoid E] [ContinuousAdd E] {g:Y->Matrix (Fin n) (Fin n) E} {f:X->Y} {z} (hf:ContinuousAt f z) (hg:∀ i,ContinuousAt (fun y=>g y i i) (f z)):ContinuousAt (fun x=>(g (f x)).trace) z:=tendsto_finsetSum .univ fun i _=>(hg i).comp hf;have ctr:=ctrp (g:=fun q:ℝ×Euc n=>M1 q.1 q.2^(2*k)) pj fun i=>pm (2*k) i i;have cdc:ContinuousAt (fun q:Icc 0 ε1×Euc n=>dG cut0 q.2) (a,u):=(js ((gCL n).contDiff.comp (fH.1.comp w5_ns)).contDiffAt).continuousAt.comp (continuousAt_snd (p:=(a,u)));have c0:ContinuousAt (fun q:Icc 0 ε1×Euc n=>Φ0 q.1.1 q.2) (a,u):=ContinuousAt.comp (g:=q4) (continuous_apply Finset.univ).continuousAt (cdc.mul (csm.mul ctr));exact c0.congr (((continuousAt_snd (p:=(a,u))).norm.eventually (Filter.inter_mem (isOpen_Ioi.mem_nhds h.1) (isOpen_Iio.mem_nhds h.2))).mono fun _ hq=>(if_pos hq).symm)
   · have out:∀ᶠ q:Icc 0 ε1×Euc n in 𝓝 (a,u),¬(1/2≤‖q.2‖/\‖q.2‖≤1):=by
      by_cases l:(1:ℝ)/3<‖u‖
      · exact((continuousAt_snd (p:=(a,u))).norm.eventually (isOpen_Ioi.mem_nhds (by have p:=not_lt.mp (h ⟨l,·⟩);linarith only[p]:(1:ℝ)<‖u‖))).mono fun _ r c=>not_lt_of_ge c.2 r
      · exact((continuousAt_snd (p:=(a,u))).norm.eventually (isOpen_Iio.mem_nhds (by have p:=not_lt.mp l;linarith only[p]:‖u‖<1/2))).mono fun _ r c=>not_lt_of_ge c.1 r
     exact(continuousAt_const (y:=(0:ℝ))).congr (out.mono fun q hq=>(Φe q.1.1 q.2|>.trans (if_neg hq)).symm)
 let θL:=y7 hn fun j=>(w j)⁻¹;let c0:=2*(-1:ℝ)^k * ∑ j,w j^(2*k)
 have h00:(∫ u in Metric.closedBall 0 2,Φ 0 u)=
   -(c0*(2*Real.pi)^(2*k) / ∏ j,w j):=by
  let C:=(2:ℝ)^(2*k)*(2*k-1).factorial*(∏ j,(w j)⁻¹)*c0;let f (u:Euc n):=deriv lv (‖u‖^2)*((‖u‖^2)^(2*k-1))⁻¹ * C;let J0:=fderiv ℝ X x0
  have sp (m:ℕ):scM (rn J0)^m=
    scM (LinearMap.toMatrix (sB n) (sB n) (J0.toLinearMap^m))
  :=m.rec (by simp[mZ]) fun m ih=>by
    rw[r5,ih,<-gU,r5,Module.End.mul_eq_comp,LinearMap.toMatrix_comp (sB n) (sB n) (sB n),gZ]
  have tr0:((-scM (rn J0))^(2*k)).trace=gC c0:=by
   rw[Even.neg_pow ⟨k,by omega⟩,sp,Matrix.trace];simp only[Matrix.diag,scM,gC,<-sum_smul];exact rQ (·•_) ((LinearMap.trace_eq_matrix_trace ℝ (sB n) _).symm.trans htr)
  have hdθ (u):nA 2 (dG θL u):=fun s hs=>(jg s _ _).trans<|sQ fun j _=>w1_1 (fun _ h=>Pi.single_eq_of_ne (M:=fun _=>ℝ) (by rintro rfl;exact h rfl) 1)
    (fun v (hv:v.card≠1)=>by have hf:=(((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Finset (Fin n)=>ℝ) v).hasFDerivAt.comp u ((cd_θLoc hn fun m=>(w m)⁻¹).differentiable iN u).hasFDerivAt).fderiv).symm;rw[show(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Finset (Fin n)=>ℝ) v∘θL)=fun _=>(0:ℝ) from rV fun z=>p5θLoc hn _ z v hv,fderiv_const_apply (0:ℝ)]at hf;exact(rQ (· (sB n j)) hf).trans rfl) s hs
  have hp (u) (m:ℕ):nA (2*m) (dG θL u^m):=m.rec
   (fun _ h=>by simp[p',mt card_eq_zero.mpr h]) fun _ ih=>by
    simpa[r5,Nat.mul_succ] using w1_1 ih (hdθ u)
  have fz {u:Euc n} (h:¬(1/2≤‖u‖/\‖u‖≤1)):f u=0:=by
   have:deriv lv (‖u‖^2)=0:=by
    by_cases l:(1:ℝ)/2≤‖u‖
    · exact((r_8 _ 0).congr_of_eventuallyEq<|jI (isOpen_Ioi.mem_nhds (sq1 (lt_of_not_ge (h ⟨l,·⟩)))) fun _ (r:_<_)=>fH.2.2.1 _ r.le).deriv
    · exact((r_8 _ 1).congr_of_eventuallyEq<|jI (isOpen_Iio.mem_nhds (sq4 (tt u) (lt_of_not_ge l))) fun _ (r:_<_)=>fH.2.1 _ r.le).deriv
   simp[f,this]
  rw[r_4 measurableSet_closedBall fun u _=>show Φ 0 u=f u by
    rw[Φe];split_ifs with hu;swap;· exact(fz hu).symm
    have m0:M1 0 u = -scM (rn (fderiv ℝ X x0)):=by simp[M1,nH,ψ,hX0]
    have d0:d1 0 u=dG θL u:=by
     have di (l):=((innerSL ℝ (j7 TL (G x0) (sB n l))).hasFDerivAt.comp u J.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun z=>tp _ (J z));rw[show θL=_ from rV fun z=>(h2 z).symm,jH fun l=>(di l).differentiableAt]
     exact sJ rfl fun l _=>sJ rfl fun j _=>rQ (·•_)<|by
      rw[(di l).fderiv];change _=inner ℝ _ (J (sB n j));rw[tp,<-hJ];simp[cJ,G1,pJ,l7,j7,ψ,TL,TI]
    have dn:=w5_ns.differentiable iN u
    have dsc:dG cut0 u=deriv lv (‖u‖^2)•dG (gC∘fun z:Euc n=>‖z‖^2) u:=by
     change dG (gC∘lv∘_) u=_;rw[mo ((fH.1.comp w5_ns).differentiable iN u),mo dn,smul_sum]
     exact sJ rfl fun _ _=>by
      rw[sZ,((fH.1.differentiable iN _).hasDerivAt.comp_hasFDerivAt u dn.hasFDerivAt).fderiv];simp[rX]
    have t0:θ1 0 u=θL u:=by simpa[θ1,kW,x10,G1,pJ,l7,j7,TL,ψ]using h2 u
    dsimp only[Φ0];rw[m0,tr0,t0,d0];simp_rw[s10];rw[iL,dsc,s8,s7,sH];have hjg:(∑ q∈range (2*k),dG (gC∘fun z:Euc n=>‖z‖^2) u*((‖u‖^2)^(q+1))⁻¹•(θL u*dG θL u^q)) Finset.univ=∑ q∈range (2*k),(dG (gC∘fun z:Euc n=>‖z‖^2) u*((‖u‖^2)^(q+1))⁻¹•(θL u*dG θL u^q)) Finset.univ:=jg _ _ _;refine(rQ (c0 * ·) (rQ (deriv lv (‖u‖^2) * ·) hjg)).trans ?_;rw[sS (2*k-1) (fun q hq ne=>by
      rw[s8];exact r_2 _ (w1_1 (mo dn▸pM _) (w1_1 (p5θLoc hn _ u) (hp u q)) _ (by simp[n];have:=mem_range.mp hq;omega))) (by simp;omega),s8]
    change c0*(deriv lv (‖u‖^2)*(_*q4 (dG (fun z=>gC (‖z‖^2)) u*(θL u*_))))=f u;have nz:‖u‖^2≠0:=by have p:=hu.1;nlinarith only[p]
    rw[<-rW (dG _ u),y6 (by omega) hn _ u,show 2*k-1+1=2*k by omega,show(‖u‖^2)^(2*k)=(‖u‖^2)^(2*k-1)*‖u‖^2 by
      rw[<-r5];congr 1;omega,mul_inv];have h1:(‖u‖^2)⁻¹*‖u‖^2=1:=inv_mul_cancel₀ nz;dsimp only[f,C];linear_combination c0*deriv lv (‖u‖^2)*((‖u‖^2)^(2*k-1))⁻¹*(2:ℝ)^(2*k)*(2*k-1).factorial*(∏ j,(w j)⁻¹)*h1,
  <-gY measurableSet_closedBall .univ (subset_univ _) fun u _ hnb=>fz fun h=>hnb (mem_closedBall_zero_iff.mpr (by linarith only[h.2])),setIntegral_univ,show f=fun u:Euc n=>-C*(-deriv lv (‖u‖^2)*((‖u‖^2)^(2*k-1))⁻¹) from
    rV fun _=>by dsimp only[f];ring,
   integral_const_mul,fO (by omega) hn]
  have:((2*k-1).factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have:(∏ j,w j)≠0:=prod_ne_zero_iff.mpr fun j _=>hw j;simp only[C,c0,prod_inv_distrib,mul_pow,div_eq_mul_inv];field_simp
 have evI:∀ᶠ ε in 𝓝[>] (0:ℝ),0 < ε/\ε≤ε1:=eventually_nhdsWithin_iff.mpr
  (jI (isOpen_Iio.mem_nhds hε1) fun _ (a:_<_) (b:0<_)=>⟨b,a.le⟩)
 have td:Tendsto (fun ε=>∫ u in Metric.closedBall (0:Euc n) 2,Φ ε u) (𝓝[>] 0) (𝓝 (∫ u in Metric.closedBall (0:Euc n) 2,Φ 0 u)):=by
  have cp:Continuous fun a:Icc 0 ε1=>∫ u in Metric.closedBall (0:Euc n) 2,Φ a.1 u:=continuous_parametric_integral_of_continuous cΦ (isCompact_closedBall (0:Euc n) 2);exact tendsto_nhds.mpr fun V hVo hV=>let⟨U,hUo,hU⟩:=isOpen_induced_iff.mp (hVo.preimage cp);Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds ((Set.ext_iff.mp hU ⟨0,tU,hε1.le⟩).mpr hV))) evI) fun ε ⟨h1,h2,h3⟩=>(Set.ext_iff.mp hU ⟨ε,h2.le,h3⟩).mp h1
 refine(td.congr' (evI.mono fun ε ⟨h2,hε⟩=>?_)).trans_eq (rQ 𝓝 (h00.trans (by ring)))
 refine(gY Metric.isOpen_ball.measurableSet measurableSet_closedBall Metric.ball_subset_closedBall (f:=Φ ε) fun u _ hb=>by rw[Φe,if_neg fun h=>hb (mem_ball_zero_iff.mpr (by linarith only[h.2]))]).trans ?_
 refine r_4 Metric.isOpen_ball.measurableSet fun u hu=>?_
 have ne:=h2.ne';have hA : ε∈Icc 0 eA:=⟨h2.le,hε.trans (min_le_left ..)⟩;rw[Φe];split_ifs with h;swap
 · symm
   let rq (x:Euc (4*k)):ℝ:=‖T.symm (x-x0)‖^2/ε^2;have cc:Continuous rq:=((T.symm.continuous.comp (continuous_id.sub tc)).norm.pow 2).div_const (ε^2);have eqr:rq (x0+ε•T u)=‖u‖^2:=by simp[rq,tu,abs_of_pos h2,mul_pow,ne]
   have ev0:∃ c:ℝ,(fun x:Euc (4*k)=>lv (rq x)) =ᶠ[𝓝 (x0+ε•T u)] fun _=>c:=by
    by_cases l:(1:ℝ)/2≤‖u‖
    · have h1:(1:ℝ)<rq (x0+ε•T u):=eqr.symm▸sq1 (lt_of_not_ge (h ⟨l,·⟩))
      exact⟨0,Filter.mem_of_superset ((isOpen_Ioi.preimage cc).mem_nhds h1) fun y (r:1<rq y)=>fH.2.2.1 (rq y) r.le⟩
    · have h1:rq (x0+ε•T u)<1/4:=eqr.symm▸sq4 (tt u) (lt_of_not_ge l)
      exact⟨1,Filter.mem_of_superset ((isOpen_Iio.preimage cc).mem_nhds h1) fun y (r:rq y<1/4)=>fH.2.1 (rq y) r.le⟩
   obtain⟨c,hc⟩:=ev0;have qz (a b:Gr (4*k)) (ha:a=0):ε^(4*k)*kr (T:pZ (4*k))*q4 (a*b)=0:=by rw[ha,ss];exact r_2 _ rfl
   exact qz (dG (gC∘fun x=>lv (‖T.symm (x-x0)‖^2/ε^2)) (x0+ε•T u)) (kU k A X G (x0+ε•T u)) (lY (f:=fun x=>lv (‖T.symm (x-x0)‖^2/ε^2)) (x:=x0+ε•T u) (c:=c) hc)
 symm
 have xeq {z:Euc n} (hz:‖z‖≤2):X1 ε z = ε⁻¹•T.symm (X (ψ ε z)):=by
  have dg (t) (ht:t∈Icc (0:ℝ) 1):HasDerivAt (fun s=>T.symm (X (ψ (s*ε) z))) (ε•TI (fderiv ℝ X (ψ (t*ε) z) (T z))) t:=by
   have hd:=TI.hasFDerivAt.comp_hasDerivAt t (((hrc (sb ⟨mul_nonneg ht.1 h2.le,(mul_le_of_le_one_left h2.le ht.2).trans hA.2⟩ hz)).2.1.differentiableAt iN).hasFDerivAt.comp_hasDerivAt t ((((tS t).mul_const ε).smul_const (T z)).const_add x0));exact hd.congr_deriv (by rw[r' ε,map_smul,map_smul])
  have ci:ContinuousOn (fun t:ℝ=>ε•TI (fderiv ℝ X (ψ (t*ε) z) (T z))) (Set.uIcc 0 1):=fun t ht=>by rw[Set.uIcc_of_le zero_le_one]at ht;have cψs:ContinuousAt (fun s:ℝ=>ψ (s*ε) z) t:=continuousAt_const.add ((continuousAt_id.mul (continuousAt_const (y:=ε))).smul (continuousAt_const (y:=T z)));have cdx:ContinuousAt (fun s:ℝ=>fderiv ℝ X (ψ (s*ε) z)) t:=ContinuousAt.comp_of_eq (g:=fderiv ℝ X) (((hrc (sb ⟨mul_nonneg ht.1 h2.le,(mul_le_of_le_one_left h2.le ht.2).trans hA.2⟩ hz)).2.1.fderiv_right (m:=1) lT).continuousAt) cψs rfl;exact((continuousAt_const (y:=ε)).smul (ContinuousAt.comp (g:=TI) TI.continuous.continuousAt (c_t cdx (continuousAt_const (y:=T z))))).continuousWithinAt
  dsimp only[X1];rw[eq_inv_smul_iff₀ ne,<-integral_smul,integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_congr (g:=fun t=>ε•TI (fderiv ℝ X (ψ (t*ε) z) (T z))) fun t ht=>by rw[Set.uIcc_of_le zero_le_one]at ht;exact rQ (fun a=>ε•TI (fderiv ℝ X (ψ (a*ε) z) (T z))) (by simp[cl,min_eq_right ht.2,max_eq_right ht.1]),
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>dg t (by rwa [Set.uIcc_of_le zero_le_one]at ht)) ci.intervalIntegrable]
  simp[ψ,hX0]
 have xev:X1 ε =ᶠ[𝓝 u] fun z=>ε⁻¹•T.symm (X (ψ ε z)):=jI (Metric.isOpen_ball.mem_nhds hu) fun z hz=>xeq (mem_ball_zero_iff.mp hz).le;obtain⟨cA,cX,cG⟩:=hrc (sb hA (by linarith only[h.2]));let L:pZ n:=ε•TL;let X2 (z:Euc n):=ε⁻¹•T.symm (X (ψ ε z));have cψ : ContDiff ℝ ∞ (ψ ε):=contDiff_const.add (TL.contDiff.const_smul ε);have fψ (z):fderiv ℝ (ψ ε) z=L:=((TL.hasFDerivAt.const_smul ε).const_add x0).fderiv
 have lx (z):L (X2 z)=X (ψ ε z):=by
  change ε•T (ε⁻¹•T.symm _)=_;rw[map_smul,T.apply_symm_apply,smul_inv_smul₀ ne]
 have pθ (z):pbG L (kW X G (ψ ε z))=(ε^2)•kW X2 (G1 ε) z:=by
  dsimp only[kW];rw[<-lx z,mX,smul_sum];exact sJ rfl fun l _=>by
   rw[show j7 L (G (ψ ε z))=(ε^2)•G1 ε z from nL fun _=>ext_inner_left ℝ fun _=>by simp[j7,L,G1,pJ,l7,r_7,tk];ring,smul_apply,tk,sZ]
 have dψ:=(fψ u▸(cψ.differentiable iN u).hasFDerivAt:HasFDerivAt (ψ ε) L u);have hfa {E F G} [rD E] [rS E] [rD F] [rS F] [rD G] [rS G] {c:E->F →L[ℝ] G} {c'} {y:F} {z} (hc:HasFDerivAt c c' z):HasFDerivAt (fun x=>c x y) ((ContinuousLinearMap.apply ℝ G y).comp c') z:=(hc.clm_apply (hasFDerivAt_const y z)).congr_fderiv (nL fun _=>by simp)
 have hi {E F} [rD E] [rS E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g:E->F} {f' g' z} (hf:HasFDerivAt f f' z) (hg:HasFDerivAt g g' z):DifferentiableAt ℝ (fun y=>inner ℝ (f y) (g y)) z/\∀ v,fderiv ℝ (fun y=>inner ℝ (f y) (g y)) z v=inner ℝ (f' v) (g z)+inner ℝ (f z) (g' v):=⟨(hf.inner ℝ hg).differentiableAt,fun v=>(rQ (· v) (hf.inner ℝ hg).fderiv).trans (rY _ _)⟩
 have di (l):=hi (f:=X2) (g:=fun z=>G1 ε z (sB n l)) ((TI.hasFDerivAt.comp u ((cX.differentiableAt iN).hasFDerivAt.comp u dψ)).const_smul ε⁻¹) (TL.adjoint.hasFDerivAt.comp u (hfa ((cG.differentiableAt iN).hasFDerivAt.comp u dψ) (y:=TL (sB n l))))
 have dt1:dG ((ε^2)•kW X2 (G1 ε)) u=(ε^2)•d1 ε u:=by
  change dG (fun z=>(ε^2)•kW X2 (G1 ε) z) u=_;rw[gD (f:=fun _=>ε^2) (g:=kW X2 (G1 ε)) (tf _) (.fun_sum fun l _=>(di l).1.smul (tf _)),lY (c:=ε^2) (.of_forall fun _=>rfl),ss,sh,jH fun l=>(di l).1]
  refine rQ ((ε^2)•·) (sJ rfl fun l _=>sJ rfl fun j _=>rQ (·•(e1 j*e1 l)) ?_)
  rw[(di l).2,xev.self_of_nhds]
  exact congrArg₂ (· + ·) (rQ (inner ℝ · (G1 ε u (sB n l))) (by simp only[r_0,smul_apply,map_smul,inv_smul_smul₀ ne,L,cJ,l7,TL,TI,compL_apply,flip_apply])) (by simp only[r_0,apply_apply,smul_apply,map_smul,tk,L,pJ,l7,TL,compL_apply,flip_apply];rfl)
 rw[show ε^n*kr TL=kr L by
  change _=(ε•TL.toLinearMap).det
  simp[LinearMap.det_smul,Module.finrank_eq_card_basis (sB n)],<-gE,gN]
 refine rQ q4 (congrArg₂ (· * ·) ?_ ?_)
 · have h0:=(mJ (x:=u) (f:=gC∘fun x=>lv (‖T.symm (x-x0)‖^2 / ε^2)) cψ.contDiffAt ((gCL n).differentiableAt.comp _ ((fH.1.comp ((w5_ns.comp (T.symm.contDiff.comp (contDiff_id.sub ti))).div_const _)).differentiable iN _))).symm
   have h0':pbG L (dG (gC∘fun x=>lv (‖T.symm (x-x0)‖^2/ε^2)) (ψ ε u))=dG (fun y=>pbG L (gC (lv (‖T.symm (ψ ε y-x0)‖^2/ε^2)))) u:=by simpa only[w1_f,fψ,Function.comp_apply]using h0
   exact h0'.trans (rQ (dG · u) (rV fun y=>by dsimp only[cut0,Function.comp_apply];rw[iS];exact rQ (gC∘lv) (by simp[ψ,tu,abs_of_pos h2,mul_pow,ne])))
 · rw[kU,bvG,gN];refine congrArg₂ (· * ·) ?_ ?_
   · have dp:pbG L (dG (kW X G) (ψ ε u))=(ε^2)•d1 ε u:=((rQ (fun a=>pbG a (dG (kW X G) (ψ ε u))) (fψ u)).symm.trans (mJ (x:=u) (f:=kW X G) cψ.contDiffAt (.fun_sum fun l _=>((cX.differentiableAt iN).inner ℝ (hfa (cG.differentiableAt iN).hasFDerivAt (y:=sB n l)).differentiableAt).smul (tf (e1 l)))).symm).trans ((rQ (dG · u) (rV fun y=>(rQ (fun a=>pbG a (kW X G (ψ ε y))) (fψ y)).trans (pθ y))).trans dt1)
     have pq (r:ℕ):pbG L (dG (kW X G) (ψ ε u)^r)=(ε^2)^r•d1 ε u^r:=r.rec ((gL L).trans (one_smul ℝ _).symm) fun _ ih=>by rw[pow_succ,gN,ih,dp,smul_mul_smul_comm,<-pow_succ,<-pow_succ]
     have is:iG (X (ψ ε u)) (kW X G (ψ ε u)) ∅=ε^2*s1 ε u:=by rw[<-lx u,<-gV L (iG _ _),<-lO,pθ];exact(rQ (· ∅) (map_smul (iGL (X2 u)) (ε^2) (kW X2 (G1 ε) u))).trans (rQ (ε^2*·) ((lG _ _).trans (by dsimp only[s1];rw[xev.self_of_nhds])))
     have pθu:pbG L (kW X G (ψ ε u))=(ε^2)•θ1 ε u:=(pθ u).trans (by dsimp only[θ1,kW];rw[xev.self_of_nhds]);have eqs {q:ℕ} (a b:Gr n) {s:ℝ} (ha:pbG L a=(ε^2)•θ1 ε u) (hb:pbG L b=(ε^2)^q•d1 ε u^q) (hs:s=ε^2*s1 ε u):(s^(q+1))⁻¹•pbG L (a*b)=(s1 ε u^(q+1))⁻¹•(θ1 ε u*d1 ε u^q):=by rw[gN,ha,hb,hs,smul_mul_smul_comm,sZ,mul_pow,<-pow_succ',mul_inv_rev,inv_mul_cancel_right₀ (r9 _ (sq_pos_of_pos h2).ne')]
     change pn L _=_;rw[map_sum];exact sJ rfl fun q _=>(map_smul (pn L) _ _).trans (eqs _ _ pθu (pq q) is)
   · change pn L (∑ i,(eqM A (nH A X) (ψ ε u)^(2*k)) i i)=_;rw[map_sum,show(∑ i,pn L ((eqM A (nH A X) (ψ ε u)^(2*k)) i i))=(pbM L (eqM A (nH A X) (ψ ε u)^(2*k))).trace from rfl,gX]
     exact rQ (fun E:MG n=>(E^(2*k)).trace) (Matrix.ext fun i m=>(map_sub (pn L) ..).trans (congrArg₂ (· - ·) (lk ε TL (gM A _ i m)) (iS L _)))
lemma lU {k:ℕ} {E:Type} [rD E] [rS E] [CompleteSpace E]
    {M:ru (4*k)} (D:cw k M) (P:eY M)
    (b:(Euc (4*k)->Euc (4*k))->Euc (4*k)->E)
    (hb:∀(i u) {e x},e∈nF M->x∈e.target->D.act u (e.symm x)∈(P.chart i).source->px (fun q:Euc D.y4×Euc (4*k)=>b (P.chart i∘D.act q.1∘e.symm) q.2) (u,x)):
    let a e u x:=∑ i,P.vW i (D.act u (e.symm x))•b (P.chart i∘D.act u∘e.symm) x
    (∀{e x},e∈nF M->x∈e.target->px (fun y=>om (a e · y)) x/\Continuous (a e · x))/\∀(w) {e f x},e∈nF M->f∈nF M->x∈e.target->D.act w (e.symm x)∈f.source->∀(S:E →L[ℝ] E) (K:E),(∀ i u,D.act (u+w) (e.symm x)∈(P.chart i).source->S (b (P.chart i∘D.act u∘f.symm) (f (D.act w (e.symm x))))+K= b (P.chart i∘D.act (u+w)∘e.symm) x)->
        S (om (a f · (f (D.act w (e.symm x)))))+K=om (a e · x):=by
  intro a
  have aj {e x} (he:e∈nF M) (u) (hx:x∈e.target):
      px (fun q:Euc D.y4×Euc (4*k)=>a e q.1 q.2) (u,x):=.sum fun i _=>by
    have c2:ContinuousAt (fun q:Euc D.y4×Euc (4*k)=>D.act q.1 (e.symm q.2))
        (u,x):=D.v7.continuous.continuousAt.comp
      (continuousAt_fst.prodMk ((e.continuousAt_symm hx).comp continuousAt_snd))
    by_cases h:D.act u (e.symm x)∈tsupport (P.vW i)
    · have hu:=P.z1 i h
      exact(((n7 (P.z5 i) (P.y2 i) ((P.chart i).map_source hu)).comp (u,x) (lz D he (P.y2 i) u hx hu).1).congr_of_eventuallyEq (jI (c2.preimage_mem_nhds ((P.chart i).open_source.mem_nhds hu)) fun _ (hq:_∈_)=>(rQ (P.vW i) ((P.chart i).left_inv hq)).symm)).smul (hb i u he hx hu)
    · exact contDiffAt_const.congr_of_eventuallyEq<|jI
        (c2.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds h))
        fun _ (hy:_∉_)=>by dsimp only;rw[image_eq_zero_of_notMem_tsupport hy,s4]
  have ca {e y} (he:e∈nF M) (hy:y∈e.target):Continuous (a e · y):=continuous_iff_continuousAt.mpr fun u=>((aj he u hy).comp (g:=fun q:_×_=>a e q.1 q.2) u (contDiffAt_id.prodMk th)).continuousAt
  refine⟨fun{e _} he hx=>⟨gF (g:=a e) e.open_target (fun u _=>aj he u) hx,ca he hx⟩,fun w {e f x} he hf hx hw S K hSK=>?_⟩
  have cf:=ca hf (f.map_source hw)
  rw[gg S cf,<-fJ (r:=D.y4) K,<-gu (S.continuous.comp cf) tc,<-gw (ca he hx) (fun u j=>sJ rfl fun _ _=>by
      rw[show D.act (u+(2*Real.pi)•sB _ j)=D.act u from rV fun _=>by rw[kV,D.u3]]) w]
  refine rQ om (rV fun u=>?_);change S (a f u _)+K=a e (u+w) x
  conv_lhs=>arg 2;rw[<-s3 ℝ K,<-P.z9 (D.act (u+w) (e.symm x))]
  simp only[a,f.left_inv hw,<-D.v9,map_sum,map_smul,sum_smul,<-sL,<-sT];exact sJ rfl fun i _=>if hi:P.vW i (D.act (u+w) (e.symm x))=0 then by simp[hi]
    else rQ _ (hSK i u (P.z1 i (subset_tsupport _ hi)))
lemma j6 {k:ℕ} (M:ru (4*k)) (D:cw k M)
    (P:eY M):
    ∃ G:t5 M.Carrier (Euc (4*k))->Euc (4*k)->pZ (4*k),(∀{e},e∈nF M->∀{x},x∈e.target->px (G e) x)/\(∀(w) {e f},e∈nF M->f∈nF M->∀{x},x∈e.target->D.act w (e.symm x)∈f.source->j7 (fderiv ℝ (f∘D.act w∘e.symm) x) (G f (f (D.act w (e.symm x))))=G e x)/\∀{e},e∈nF M->∀{x},x∈e.target->(G e x).toLinearMap.IsSymmetric/\∀ v,v≠0->0< inner ℝ v (G e x v):=by
  let n:=4*k;let adj:pZ n →L[ℝ] pZ n:=(ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Euc n) (F:=Euc n)).toContinuousLinearEquiv.toContinuousLinearMap;let bG (ψ : Euc n->Euc n) (y):pZ n:=(fderiv ℝ ψ y).adjoint.comp (fderiv ℝ ψ y);let G (e:t5 M.Carrier (Euc n)) (x):pZ n:=om fun u=>∑ i,P.vW i (D.act u (e.symm x))•bG (P.chart i∘D.act u∘e.symm) x
  obtain⟨hc,hs⟩:=lU D P bG fun i u {_ x} he hx hu=>have d:=(lz D he (P.y2 i) u hx hu).2.2.2
    (adj.contDiff.contDiffAt.comp (u,x) d).clm_comp d
  refine⟨G,fun{_} he {_} hx=>(hc he hx).1,fun w {e f} he hf {x} hx hw=>by
      let L:=fderiv ℝ (f∘D.act w∘e.symm) x;refine(sj _).symm.trans (hs w he hf hx hw (l7 L.adjoint L) 0 fun i u hu=>(sj _).trans<|nL fun _=>?_)
      have fc:=(show P.chart i∘D.act (u+w)∘e.symm =ᶠ[𝓝 x] (P.chart i∘D.act u∘f.symm)∘(f∘D.act w∘e.symm) from(kX D w hx hw).mono fun _ ⟨_,h⟩=>by simp[f.left_inv h,<-D.v9]).fderiv_eq.trans
        (fderiv_comp x ((lz D hf (P.y2 i) u (f.map_source hw) (by simpa[f.left_inv hw,<-D.v9] using hu)).2.1.differentiableAt iN) ((lz D he hf w hx hw).2.1.differentiableAt iN))
      dsimp only[bG,l7,compL_apply,flip_apply,ContinuousLinearMap.comp_apply];rw[fc,adjoint_comp];rfl,
    fun{e} he {x} hx=>by
      have ea (a b u):inner ℝ a ((∑ i,P.vW i (D.act u (e.symm x)) •bG (P.chart i∘D.act u∘e.symm) x) b)=∑ i,P.vW i (D.act u (e.symm x)) *
            inner ℝ (fderiv ℝ (P.chart i∘D.act u∘e.symm) x a)
              (fderiv ℝ (P.chart i∘D.act u∘e.symm) x b):=by
        simp[bG,_root_.sum_apply,inner_sum,tk,r_7]
      have ip (a b):inner ℝ a (G e x b)=om fun u=>inner ℝ a
          ((∑ i,P.vW i (D.act u (e.symm x))•bG (P.chart i∘D.act u∘e.symm) x) b):=
        gg ((innerSL ℝ a).comp (apply ℝ _ b)) (hc he hx).2
      exact⟨fun a b=>(tp b _).trans<|(ip b a).trans<|(rQ om (rV fun _=>by simp_rw[ea,tp])).trans (ip a b).symm,fun v hv=>(ip v v).symm▸gc (continuous_const.inner ((hc he hx).2.clm_apply tc)) fun u=>by
            rw[ea];let q:=D.act u (e.symm x)
            have⟨i,hi⟩:∃ i,0<P.vW i q:=by_contra fun h=>by
              linarith [P.z9 q,sum_nonpos (s:=.univ) fun i _=>not_lt.mp (h ⟨i,·⟩)]
            exact sum_pos' (fun i _=>mul_nonneg (P.z6 i q) real_inner_self_nonneg)
              ⟨i,mem_univ _,mul_pos hi (real_inner_self_pos.mpr fun h0=>hv<|(lz D he (P.y2 i) u hx (P.z1 i (subset_tsupport _ hi.ne'))).2.2.1.1 (h0.trans (map_zero _).symm))⟩⟩⟩
lemma la {k:ℕ} (M:ru (4*k)) (D:cw k M) (P:eY M):
  ∃ conn:eN M,∀(w) {e f},e∈nF M->f∈nF M->∀{x},x∈e.target->D.act w (e.symm x)∈f.source->iH (f∘D.act w∘e.symm) (conn.y3 f) x=conn.y3 e x:=by
 let n:=4*k;have cp {X E F} [rD X] [rS X] [rD E] [rS E] [rD F] [rS F] {f:X->E →L[ℝ] F} {g:X->E} {z} (u:px f z) (v:px g z):px (fun q=>f q (g q)) z:=u.clm_apply v;let mk1 {p:ℕ} (b:Fin p->Fin p->ℝ):pZ p:=∑ s,(eP s).smulRight (∑ l,b s l•sB p l);let mk (b:Fin n->Fin n->Fin n->ℝ):Euc n →L[ℝ] pZ n:=∑ r,(smulRightL ℝ (Euc n) (pZ n) (eP r)) (mk1 (b r));have pa {α} (g:α->Euc n) (s:Finset α) (l):(∑ a∈s,g a).ofLp l=∑ a∈s,(g a).ofLp l:=map_sum (eP l) g s
 have mka (b) (v z:Euc n) (l):mk b v z l=∑ r,v r*∑ s,z s*b r s l:=by
  have h1 (r):(smulRightL ℝ (Euc n) (pZ n) (eP r)) (mk1 (b r)) v=v r•mk1 (b r):=rfl;have h2 (r s):((eP s).smulRight (∑ j,b r s j•sB n j)) z=z s•∑ j,b r s j•sB n j:=rfl
  simp only[mk,_root_.sum_apply,h1,smul_apply];rw[pa];refine sJ rfl fun r _=>?_;rw[PiLp.smul_apply,smul_eq_mul];refine rQ (v r * ·) ?_;simp only[mk1,_root_.sum_apply,h2];rw[pa];simp only[PiLp.smul_apply,smul_eq_mul,pa,ka,mul_ite,sf,sl,sum_ite_eq,tD,if_true]
 have mke (E:Euc n →L[ℝ] pZ n):mk (fun r s l=>E (sB n r) (sB n s) l)=E:=nL fun v=>nL fun z=>tL fun l=>by
  rw[mka];conv_rhs=>rw[iC E v];simp only[_root_.sum_apply,smul_apply]
  refine(sJ rfl fun r _=>?_).trans (pa _ _ l).symm;rw[PiLp.smul_apply,smul_eq_mul];refine rQ (v r * ·) ?_;conv_rhs=>rw[iC (E (sB n r)) z];rw[pa];simp only[PiLp.smul_apply,smul_eq_mul,ka]
 have hu (r s l):=@lU k ℝ _ _ _ M D P (fun ψ y=>iH ψ 0 y (sB n r) (sB n s) l) fun i u {e x} he hx h=>by
  obtain⟨_,_,hb,hd⟩:=lz D he (P.y2 i) u hx h;exact((eP l).contDiff.contDiffAt.comp (u,x) (cp ((il hb).comp (u,x) hd) (cp (cp (kT hd) th) th))).congr_of_eventuallyEq (.of_forall fun _=>rQ (fun z:Euc n=>z l) (rQ _ (sh _)))
 let c (r s l) (g:t5 M.Carrier (Euc n)) (y):ℝ:=om fun u=>∑ i,P.vW i (D.act u (g.symm y))•iH (P.chart i∘D.act u∘g.symm) 0 y (sB n r) (sB n s) l
 let cf (g:t5 M.Carrier (Euc n)) (y):Euc n →L[ℝ] pZ n:=mk (c · · · g y)
 have os {α:Type} [Fintype α] [DecidableEq α] (g:α->Euc D.y4->ℝ) (cg:∀ a,Continuous (g a)):(∑ a,om (g a))=om fun u=>∑ a,g a u:=Finset.induction_on Finset.univ (by simp[fJ (r:=D.y4) (0:ℝ)]) fun a t na ih=>by rw[Finset.sum_insert na,ih,<-gu (cg a) (continuous_finsetSum _ fun m _=>cg m)];simp[Finset.sum_insert na]
 have aCs (w) {e f} (he:e∈nF M) (hf:f∈nF M) {x} (hx:x∈e.target) (hw:D.act w (e.symm x)∈f.source):iH (f∘D.act w∘e.symm) (cf f) x=cf e x:=by
  let φ:=f∘D.act w∘e.symm;let L:=fderiv ℝ φ x;have aw:=lz D he hf w hx hw;let I:=Fin n×Fin n×Fin n;let coef (r s l) (p:I):ℝ:=L (sB n r) p.1*L (sB n s) p.2.1*L.inverse (sB n p.2.2) l
  have eq (E:Euc n →L[ℝ] pZ n) (r s l):iH φ (fun _=>E) x (sB n r) (sB n s) l=(∑ p:I,coef r s l p*E (sB n p.1) (sB n p.2.1) p.2.2)+L.inverse (fderiv ℝ (fderiv ℝ φ) x (sB n r) (sB n s)) l:=by
   change L.inverse (E (L _) (L _)+_) l=_;rw[map_add,PiLp.add_apply];refine rQ (· + _) ?_
   conv_lhs=>rw[<-mke E,iC L.inverse (mk _ _ _)]
   rw[pa];simp only[PiLp.smul_apply,smul_eq_mul,mka,mul_sum,sum_mul,coef]
   trans ∑ a,∑ b,∑ j,L (sB n r) a*L (sB n s) b*L.inverse (sB n j) l*E (sB n a) (sB n b) j
   · rw[Finset.sum_comm];refine sJ rfl fun a _=>by rw[Finset.sum_comm];exact sJ rfl fun b _=>sJ rfl fun j _=>by ring
   · symm;rw[Fintype.sum_prod_type];exact sJ rfl fun _ _=>Fintype.sum_prod_type _
  refine(mke _).symm.trans (rQ mk (rV fun r=>rV fun s=>rV fun l=>(eq (cf f (φ x)) r s l).trans ?_))
  have ca (p:I):=((hu p.1 p.2.1 p.2.2).1 hf (f.map_source hw)).2
  have h1:(∑ p:I,coef r s l p*c p.1 p.2.1 p.2.2 f (φ x))=om fun u=>∑ p:I,coef r s l p*∑ i,P.vW i (D.act u (f.symm (φ x)))•iH (P.chart i∘D.act u∘f.symm) 0 (φ x) (sB n p.1) (sB n p.2.1) p.2.2:=by
   simp_rw[show ∀ p:I,coef r s l p*c p.1 p.2.1 p.2.2 f (φ x)=om fun u=>coef r s l p*_ from fun p=>gg (ContinuousLinearMap.mul ℝ ℝ (coef r s l p)) (ca p)];exact os _ fun p=>tc.mul (ca p)
  rw[show cf f (φ x)=mk (c · · · f (φ x)) from rfl]
  simp only[mka,ka,ite_mul,one_mul,zero_mul,sum_ite_eq',tD,if_true];rw[h1,<-fJ (r:=D.y4) (L.inverse (fderiv ℝ (fderiv ℝ φ) x (sB n r) (sB n s)) l),<-gu (f:=fun u=>∑ p:I,coef r s l p*∑ i,P.vW i (D.act u (f.symm (φ x)))•iH (P.chart i∘D.act u∘f.symm) 0 (φ x) (sB n p.1) (sB n p.2.1) p.2.2) (continuous_finsetSum _ fun p _=>tc.mul (ca p)) tc];symm;refine(gw ((hu r s l).1 he hx).2 (fun u j=>sJ rfl fun _ _=>by rw[show D.act (u+(2*Real.pi)•sB _ j)=D.act u from rV fun _=>by rw[kV,D.u3]]) w).symm.trans (rQ om (rV fun u=>?_))
  have hp0:D.act u (f.symm (φ x))=D.act (u+w) (e.symm x):=by simp only[φ,Function.comp_apply,f.left_inv hw,<-D.v9]
  have hsum:(∑ p:I,coef r s l p*∑ i,P.vW i (D.act u (f.symm (φ x)))•iH (P.chart i∘D.act u∘f.symm) 0 (φ x) (sB n p.1) (sB n p.2.1) p.2.2)+L.inverse (fderiv ℝ (fderiv ℝ φ) x (sB n r) (sB n s)) l=∑ i,P.vW i (D.act (u+w) (e.symm x))*(∑ p:I,coef r s l p*iH (P.chart i∘D.act u∘f.symm) 0 (φ x) (sB n p.1) (sB n p.2.1) p.2.2+L.inverse (fderiv ℝ (fderiv ℝ φ) x (sB n r) (sB n s)) l):=by
   simp_rw[hp0,smul_eq_mul,Finset.mul_sum];rw[Finset.sum_comm];conv_lhs=>arg 2;rw[<-one_mul (L.inverse _ l),<-P.z9 (D.act (u+w) (e.symm x)),Finset.sum_mul]
   rw[<-sL];exact sJ rfl fun i _=>by simp only[Finset.mul_sum,mul_add];exact rQ (· + _) (sJ rfl fun p _=>by ring)
  symm;refine hsum.trans (sJ rfl fun i _=>?_)
  by_cases hi:P.vW i (D.act (u+w) (e.symm x))=0
  · simp only[hi,zero_mul,zero_smul]
  · have hu':=P.z1 i (subset_tsupport _ hi);have au:=lz D hf (P.y2 i) u (f.map_source hw) (by rwa[f.left_inv hw,<-D.v9])
    have tr:=rQ (fun E:Euc n →L[ℝ] pZ n=>E (sB n r) (sB n s) l) (fY (mb (g:=P.chart i∘D.act (u+w)∘e.symm) (fU (iH (P.chart i∘D.act u∘f.symm) 0) aw.2.1 aw.2.2.1) (fU (0:qw n) au.2.1 au.2.2.1) ((kX D w hx hw).mono fun _ ⟨_,h⟩=>by simp[f.left_inv h,<-D.v9])))
    exact(rQ (P.vW i (D.act (u+w) (e.symm x)) * ·) ((eq (iH (P.chart i∘D.act u∘f.symm) 0 (φ x)) r s l).symm.trans tr.symm)).trans (smul_eq_mul ..).symm
 have c1 {X} [rD X] [rS X] {b:X->Fin n->Fin n->ℝ} {z} (h:∀ s l,px (fun y=>b y s l) z):px (fun y=>mk1 (b y)) z:=.sum fun s _=>(smulRightL ℝ (Euc n) (Euc n) (eP s)).contDiff.contDiffAt.comp z (.sum fun l _=>(h s l).smul th);have c2 {X V} [rD X] [rS X] [rD V] [rS V] (r:Fin n) {g:X->V} {z} (h:px g z):px (fun y=>(smulRightL ℝ (Euc n) V (eP r)) (g y)) z:=(smulRightL ℝ (Euc n) V (eP r)).contDiff.contDiffAt.comp z h
 refine⟨⟨cf,fun e he x hx=>((Finset.sum_induction _ (s:=Finset.univ) (fun g:Euc n->Euc n →L[ℝ] pZ n=>px g x) (fun _ _=>c_a) th fun r _=>c2 r (c1 (b:=fun y s l=>c r s l e y) fun s l=>((hu r s l).1 he hx).1)).congr_of_eventuallyEq (.of_forall fun y=>(Finset.sum_apply y Finset.univ fun r y=>(smulRightL ℝ (Euc n) (pZ n) (eP r)) (mk1 (c r · · e y))).symm)).contDiffWithinAt,fun e he f hf q ⟨hq,hq'⟩ v=>by
  have ev:f∘D.act 0∘e.symm =ᶠ[𝓝 (e q)] f∘e.symm:=jI (e.open_target.mem_nhds (e.map_source hq)) fun _ _=>by simp[D.v8]
  have h0:=aCs 0 he hf (e.map_source hq) (by rwa[D.v8,e.left_inv hq]);dsimp only[iH,w2_d]at h0;rw[ev.fderiv_eq,(show fderiv ℝ (f∘D.act 0∘e.symm) =ᶠ[𝓝 (e q)] fderiv ℝ (f∘e.symm) from ev.eventually_nhds.mono fun _=>EventuallyEq.fderiv_eq).fderiv_eq,show(f∘D.act 0∘e.symm) (e q)=(f∘e.symm) (e q) from ev.self_of_nhds]at h0;have tr:=gb he hf hq hq';have gv:=(fU (cf f) tr.1 tr.2).2.2.self_of_nhds v
  have h0':iH (f∘e.symm) (cf f) (e q)=cf e (e q):=h0;rwa[h0',show(f∘e.symm) (e q)=f q from rQ f (e.left_inv hq)]at gv⟩,aCs⟩
abbrev pS {k:ℕ} {M:ru (4*k)}
    (D:cw k M) (e:t5 M.Carrier (Euc (4*k))) (x:Euc (4*k)):=
  deriv (fun t:ℝ=>e (D.act (t•D.dir) (e.symm x))) 0
lemma m' {k:ℕ} (hk:1≤k) (hn:2*(2*k)=4*k)
    (M:ru (4*k)) (D:cw k M)
    (conn:eN M) (G:t5 M.Carrier (Euc (4*k))->Euc (4*k)->pZ (4*k))
    (hjt:∀{e},e∈nF M->∀{x},x∈e.target->px (fun q:ℝ×Euc (4*k)=>e (D.act (q.1•D.dir) (e.symm q.2))) (0,x)/\px (pS D e) x)
    (Gc:∀{e},e∈nF M->∀{x},x∈e.target->px (G e) x)
    (Ginv:∀(w) {e f},e∈nF M->f∈nF M->∀{x},x∈e.target->D.act w (e.symm x)∈f.source->j7 (fderiv ℝ (f∘D.act w∘e.symm) x) (G f (f (D.act w (e.symm x))))=G e x)
    (Gsp:∀{e},e∈nF M->∀{x},x∈e.target->(G e x).toLinearMap.IsSymmetric/\∀ v,v≠0->0< inner ℝ v (G e x v))
    (p:M.Carrier) (hp:p∈D.y5):
    ∃(ep:t5 M.Carrier (Euc (4*k))) (O:Set M.Carrier) (T:Euc (4*k) ≃L[ℝ] Euc (4*k))
      (sp:ℝ),ep∈nF M/\IsOpen O/\p∈O/\O⊆ep.source/\(sp=1\/sp = -1)/\0<sp*kr (T:pZ (4*k))/\(∀ q∈O,∀ h:TangentSpace (𝓡 (4*k)) q ≃ₗ[ℝ] Euc (4*k),h.toLinearMap=(mfderiv (𝓡 (4*k)) (𝓡 (4*k)) ep q).toLinearMap->sp=1/\Orientation.map (Fin (4*k)) h (M.orient q)=(sB (4*k)).orientation\/sp = -1/\Orientation.map (Fin (4*k)) h (M.orient q) = -(sB (4*k)).orientation)/\Tendsto (fun ε:ℝ=>∫ u in Metric.ball (0:Euc (4*k)) 2,ε^(4*k)*kr (T:pZ (4*k)) * q4 (dG (gC∘fun x=>lv (‖T.symm (x-ep p)‖^2 / ε^2)) (ep p + ε•T u) * kU k (conn.y3 ep) (pS D ep) (G ep) (ep p + ε•T u))) (𝓝[>] 0)
        (𝓝 (-(2*(-1:ℝ)^k*(2*Real.pi)^(2*k) * (∑ j,D.weights p j^(2*k)) / ∏ j,D.weights p j))):=by
  let n:=4*k;let w:=D.weights p;let J:=iK w
  rcases M.smooth_orient p with ⟨ep,hep,O,hOo,hpO,hOs,o,hO⟩
  have hps:=hOs hpO;have hpt:=ep.map_source hps;let φ (t:ℝ) (x:Euc n):=ep (D.act (t•D.dir) (ep.symm x));let Ep:TangentSpace (𝓡 n) p ≃ₗ[ℝ] Euc n:=LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) ep p).toLinearMap (ff hep hps).1
  rcases D.u7 p hp with ⟨b,hbo,hbf⟩
  let B:Euc n ≃L[ℝ] Euc n:=((sB n).equiv (b.map Ep) (.refl _)).toContinuousLinearEquiv
  have hBi (i):B (sB n i)=Ep (b i):=by
    change ((sB n).equiv (b.map Ep) (.refl _)) (sB n i)=_;rw[Module.Basis.equiv_apply,Equiv.refl_apply,Module.Basis.map_apply]
  have fx (t) : φ t (ep p)=ep p:=by simp[φ,ep.left_inv hps,D.u5 p hp]
  let L (t:ℝ) (v:Euc n):=B.symm (fderiv ℝ (φ t) (ep p) (B v))
  have dLv (v):HasDerivAt (L · v) (B.symm (fderiv ℝ (pS D ep) (ep p) (B v))) 0:=(B.symm:pZ n).hasFDerivAt.comp_hasDerivAt 0
      (mu (F:=fun q=>φ q.1 q.2) ((hjt hep hpt).1.of_le lT) (B v))
  have dXp:(B.symm:pZ n).comp ((fderiv ℝ (pS D ep) (ep p)).comp (B:pZ n))=J:=by
    refine ContinuousLinearMap.coe_inj.mp<|(sB n).ext fun i=>tL fun l=>?_
    have hi (r):HasDerivAt (fun t:ℝ=>b.repr (mfderiv (𝓡 n) (𝓡 n) (D.act (t•D.dir)) p (b r)) l) (B.symm (fderiv ℝ (pS D ep) (ep p) (B (sB n r))) l) 0:=
      ((eP l).hasFDerivAt.comp_hasDerivAt 0 (dLv (sB n r))).congr_of_eventuallyEq
        (.of_forall fun t=>by
          have fp0:=D.u5 p hp (t•D.dir)
          have md:MDifferentiableAt (𝓡 n) (𝓡 n) (D.act (t•D.dir)) p:=(D.v7.contMDiffAt.mdifferentiableAt iN).comp p
              ((mdifferentiableAt_const (I:=𝓡 n)).prodMk mdifferentiableAt_id)
          let u:=mfderiv (𝓡 n) (𝓡 n) (D.act (t•D.dir)) p (b r)
          have e1:fderiv ℝ (φ t) (ep p) (B (sB n r))=Ep u:=by
            rw[hBi,<-mfderiv_eq_fderiv]
            refine(rQ (· (b r))<|(mfderiv_comp p (((lz D hep hep (t•D.dir) hpt (by rwa [ep.left_inv hps,fp0])).2.1.differentiableAt iN).mdifferentiableAt) (qN hep hps)).symm.trans ((show φ t∘ep =ᶠ[𝓝 p] ep∘D.act (t•D.dir) from jI (ep.open_source.mem_nhds hps) fun _ h=>by
                  simp[φ,ep.left_inv h]).mfderiv_eq.trans (mfderiv_comp p (fp0.symm▸qN hep hps) md))).trans ?_
            change mfderiv (𝓡 n) (𝓡 n) ep (D.act (t•D.dir) p) u=Ep u;dsimp only[u]
            revert md;generalize D.act (t•D.dir) p=q at fp0;cases fp0;exact fun _=>rfl
          symm;change (B.symm (fderiv ℝ (φ t) (ep p) (B (sB n r)))) l=_
          have es:(∑ m,b.repr u m•sB n m) l=∑ m,b.repr u m*sB n m l:=_root_.map_sum (eP l) (fun m=>b.repr u m•sB n m) .univ
          rw[e1,show B.symm (Ep u)=∑ m,b.repr u m•sB n m by
            conv_lhs=>rw[<-b.sum_repr u]
            simp only[map_sum,map_smul,<-hBi,ContinuousLinearEquiv.symm_apply_apply],es]
          simp;rfl)
    have pr (r:Fin n):r=⟨2*(r.1/2),by omega⟩\/r=⟨2*(r.1/2)+1,by omega⟩:=if _:r.1 % 2=0 then .inl (tM (by dsimp;omega)) else .inr (tM (by dsimp;omega));have bf:=hbf ⟨i.1/2,by omega⟩ (by omega);dsimp only[ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
    (rcases pr i with ei|ei<;>rw[ei]<;>[rw[(hi _).unique (hasDerivAt_pi.mp bf.1 l)]; rw[(hi _).unique (hasDerivAt_pi.mp bf.2 l)]])<;>
      (rcases pr l with el|el<;>rw[el]<;>[rw[(fE w _ ⟨l.1/2,by omega⟩).1]; rw[(fE w _ ⟨l.1/2,by omega⟩).2]]<;>
        (simp only[Pi.single_apply,ka];split_ifs<;>simp only[Fin.ext_iff,sf,sl]at *<;>first|rfl|omega|exact rQ w (tM (by dsimp;omega)) | exact rQ (-w ·) (tM (by dsimp;omega))))
  let S:=j7 (B:pZ n) (G ep (ep p))
  have hSc:S.comp J=J.comp S:=nL fun v=>ext_inner_left ℝ fun u=>by
    have dL (z):HasDerivAt (L · z) (J z) 0:=rQ (· z) dXp▸dLv z
    have L0 (z):L 0 z=z:=by
      have f0:fderiv ℝ (φ 0) (ep p) = .id ℝ _:=((show φ 0 =ᶠ[𝓝 (ep p)] id from jI (ep.open_target.mem_nhds hpt) fun _ h=>by
          simp[φ,D.v8,ep.right_inv h]).fderiv_eq (𝕜:=ℝ)).trans fderiv_id
      simp[L,f0]
    have eq:=(((dL u).inner ℝ (S.hasFDerivAt.comp_hasDerivAt 0 (dL v))).congr_of_eventuallyEq<|jI ((D.v7.continuous.comp ((continuous_id.smul tc).prodMk tc)).continuousAt.preimage_mem_nhds (ep.open_source.mem_nhds (show D.act ((0:ℝ)•D.dir) p∈ep.source by simp[D.v8,hps]))) fun t (ht:_∈_)=>by
          have gi:=rQ (fun E:pZ n=>inner ℝ (B u) (E (B v)))
            (Ginv (t•D.dir) hep hep hpt (by rwa [ep.left_inv hps]))
          simp only[S,j7,r_0,r_7]at gi⊢;rw[show ep (D.act (t•D.dir) (ep.symm (ep p)))=ep p from fx t]at gi
          exact gi.symm.trans (by simp[L,r_7];rfl)).unique (r_8 0 _)
    have sk:inner ℝ (J u) (S v) = -inner ℝ u (J (S v)):=by
      simp only[EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
      rw[lN,lN,<-sP];exact sJ rfl fun j _=>by
        simp[J,(fE w u j).1,(fE w u j).2,(fE w (S v) j).1,(fE w (S v) j).2];ring
    simp only[comp_def,L0,r_0]at eq⊢;linarith
  rcases m8 hn (D.u6 p hp) (fun _ _=>by
      simp[S,j7,adjoint_inner_left,r_7,show ∀ a c,inner ℝ (G ep (ep p) a) c=_ from(Gsp hep hpt).1])
    (fun _ hv=>by simpa[S,j7,r_7] using(Gsp hep hpt).2 _ (by simpa))
    hSc with ⟨T0,hdT0,hT1,hT2⟩
  let T:=T0.trans B;have⟨sp,hsp⟩:∃ s:ℝ,(s=1/\o=(sB n).orientation)\/(s = -1/\o = -(sB n).orientation):=Or.elim ((sB n).orientation_eq_or_eq_neg o) (fun h=>⟨1,.inl ⟨rfl,h⟩⟩) fun h=>⟨-1,.inr ⟨rfl,h⟩⟩
  have so {q} (hq:q∈O) (E:TangentSpace (𝓡 n) q ≃ₗ[ℝ] Euc n)
      (hE:E.toLinearMap=(mfderiv (𝓡 n) (𝓡 n) ep q).toLinearMap):
      (sp=1/\Orientation.map (Fin n) E (M.orient q)=(sB n).orientation)\/(sp = -1/\Orientation.map (Fin n) E (M.orient q) = -(sB n).orientation):=
    hsp.imp (fun h=>⟨h.1,(hO q hq E hE).trans h.2⟩) fun h=>⟨h.1,(hO q hq E hE).trans h.2⟩
  have dBp:0<sp*kr (B:pZ n):=by
    let be:=b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n->ℝ)).symm
    have hbe (i):be.symm (sB n i)=b i:=by
      simp[be,kV,Module.Basis.equivFun_symm_apply,Pi.single_apply]
    have od:=gT (M.orient p) be Ep (.inl ⟨rfl,by
      rw[<-hbo,show b=(sB n).map be.symm from DFunLike.coe_injective (rV fun i=>(hbe i).symm),Module.Basis.orientation_map,<-fk,LinearEquiv.symm_trans_self,Orientation.map_refl];rfl⟩) (so hpO Ep rfl)
    rw[r',rQ LinearMap.det ((sB n).ext fun i=>(rQ Ep (hbe i)).trans (hBi i).symm)]at od;exact od▸abs_pos.mpr (iD (L:=(B:pZ n)) B.bijective)
  exact⟨ep,O,T,sp,hep,hOo,hpO,hOs,hsp.imp (·.1) (·.1),by
    rw[show kr (T:pZ n)=kr (B:pZ n)*kr (T0:pZ n) from LinearMap.det_comp _ _,<-rW];exact mul_pos dBp hdT0,
    fun _=>so,kc hk hn (D.u6 p hp) ep.open_target hpt
      (fun{_} h=>⟨(conn.u8 ep hep).contDiffAt (ep.open_target.mem_nhds h),(hjt hep h).2,Gc hep h⟩)
      ((r_8 0 _).congr_of_eventuallyEq (.of_forall fx)).deriv T
      (J:=(T0.symm:pZ n).comp (J.comp (T0:pZ n)))
      (nL fun u=>by simpa[T] using rQ (fun E:pZ n=>T0.symm (E (T0 u))) dXp)
      (by have cp (m:ℕ):(fderiv ℝ (pS D ep) (ep p)).toLinearMap^m=
            B.toLinearEquiv.conj (J.toLinearMap^m):=m.rec (by ext;simp) fun m ih=>by
              rw[pow_succ',ih,pow_succ'];ext1 v;simpa[Module.End.mul_eq_comp] using
                rQ (fun E:pZ n=>B (E ((J.toLinearMap^m) (B.symm v)))) dXp
          rw[cp,LinearMap.trace_conj',eZ])
      (fun u=>by simpa[S,T,j7,r_7] using hT1 u)
      (fun u=>by simpa[kW,S,T,j7,r_7] using hT2 u)⟩
lemma bk {k:ℕ} (hk:1≤k)
  (M:ru (4*k)) (D:cw k M):
  fy k M=fq D:=by
 classical
 let n:=4*k;let F:=D.y5;let FB:={p // p∈F};have hn:2*(2*k)=n:=by omega
 have:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩;have⟨P⟩:=ig M;have c_p {E F G} [rD E] [rS E] [rD F] [rS F] [rD G] [rS G] {f:E->F →L[ℝ] G} {g:E->F} {x} (u:ContDiffAt ℝ ∞ f x) (v:ContDiffAt ℝ ∞ g x):ContDiffAt ℝ ∞ (fun y=>f y (g y)) x:=u.clm_apply v
 rcases la M D P with ⟨conn,aCs⟩;rcases j6 M D P with ⟨G,Gc,Ginv,Gsp⟩
 have nt0 {e:t5 M.Carrier (Euc n)} {q} (hq:q∈e.source):
   ∀ᶠ t:ℝ in 𝓝 0,D.act (t•D.dir) q∈e.source:=
  (D.v7.continuous.comp ((continuous_id.smul tc).prodMk tc)).continuousAt.preimage_mem_nhds
   (e.open_source.mem_nhds (by simp[D.v8,hq]))
 let φt (e:t5 M.Carrier (Euc n)) (t:ℝ) (x):=e (D.act (t•D.dir) (e.symm x));let X:=pS D
 have hφ {e} (he:e∈nF M) {x} (hx:x∈e.target):
   px (fun q:ℝ×Euc n=>φt e q.1 q.2) (0,x)/\(φt e 0 =ᶠ[𝓝 x] id)/\px (X e) x/\HasDerivAt (φt e · x) (X e x) 0:=by
  have a0:px (fun q:Euc D.y4×Euc n=>e (D.act q.1 (e.symm q.2)))
    ((0:ℝ)•D.dir,x):=(s4 ℝ D.dir).symm ▸
   (lz D he he 0 hx (by simp[D.v8,e.map_target hx])).1
  have jt:px (fun q:ℝ×Euc n=>φt e q.1 q.2) (0,x):=ContDiffAt.comp
   (g:=fun q:Euc D.y4×Euc n=>e (D.act q.1 (e.symm q.2))) (0,x) a0
   ((contDiffAt_fst.smul th).prodMk contDiffAt_snd)
  have da {y} {m:WithTop ℕ∞} (hm:m≠0)
    (h:ContDiffAt ℝ m (fun q:ℝ×Euc n=>φt e q.1 q.2) (0,y)):=
   (h.differentiableAt hm).hasFDerivAt.comp_hasDerivAt (f:=(·,y)) 0
    ((tS 0).prodMk (r_8 0 y))
  exact⟨jt,jI (e.open_target.mem_nhds hx) fun _ h=>by simp[φt,D.v8,e.right_inv h],(((jt.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).comp x (contDiffAt_const.prodMk tg)).clm_apply (th (c:=((1:ℝ),(0:Euc n))))).congr_of_eventuallyEq
    (((continuous_const.prodMk s9).continuousAt.eventually (mc (m:=1) jt)).mono fun _ h=>(da sy h).deriv),
   show HasDerivAt (φt e · x) (deriv (φt e · x) 0) 0 from(da iN jt).deriv.symm▸da iN jt⟩
 have xU (u) {e f} (he:e∈nF M) (hf:f∈nF M) {x} (hx:x∈e.target)
   (hu:D.act u (e.symm x)∈f.source):
   fderiv ℝ (f∘D.act u∘e.symm) x (X e x)=X f (f (D.act u (e.symm x))):=
  (((show HasFDerivAt (f∘D.act u∘e.symm) _ (φt e 0 x) by
   simp only[φt,s4,D.v8,e.right_inv hx]
   exact((lz D he hf u hx hu).2.1.differentiableAt iN).hasFDerivAt).comp_hasDerivAt 0 (hφ he hx).2.2.2).congr_of_eventuallyEq (jI (nt0 (e.map_target hx)) fun _ ht=>by
    simp[φt,f.left_inv hu,e.left_inv ht,<-D.v9,rY u])).unique
   (hφ hf (f.map_source hu)).2.2.2
 have xN {e} (he:e∈nF M) {x} (hx:x∈e.target) (hnf:e.symm x∉F):
   X e x≠0:=fun h0=>D.u4 _ hnf<|by
  have hq:=e.map_target hx;let γ (s:Euc 1):=D.act (WithLp.ofLp s 0•D.dir) (e.symm x);have hγ : MDifferentiableAt (𝓡 1) (𝓡 n) γ 0:=(D.v7.contMDiffAt.mdifferentiableAt iN).comp 0 ((((eP 0).contDiff.smul ti).contMDiff.contMDiffAt.mdifferentiableAt iN).prodMk mdifferentiableAt_const);have g0 : γ 0=e.symm x:=by simp[γ,D.v8]
  have mde:MDifferentiableAt (𝓡 n) (𝓡 n) e (γ 0):=g0.symm▸qN he hq;have hm:=((((s4 ℝ (sB 1 0)).symm ▸(mdifferentiableAt_iff_differentiableAt.mp (mde.comp 0 hγ)).hasFDerivAt: HasFDerivAt (e∘γ) _ ((0:ℝ)•sB 1 0)).comp_hasDerivAt 0 ((tS (0:ℝ)).smul_const (sB 1 0))).congr_of_eventuallyEq (.of_forall fun _=>by simp[γ,φt])).unique (hφ he hx).2.2.2;rw[s3,s4,<-mfderiv_eq_fderiv,h0,mfderiv_comp 0 mde hγ,kV]at hm;exact(ff he hq).1.1 ((g0▸show mfderiv (𝓡 n) (𝓡 n) e (γ 0) _=0 from hm).trans (map_zero _).symm)
 let θ (e):=kW (X e) (G e);let bv (e):=kU k (conn.y3 e) (X e) (G e)
 have tP (w) {e f} (he:e∈nF M) (hf:f∈nF M) {x} (hx:x∈e.target)
   (hw:D.act w (e.symm x)∈f.source):
   pbG (fderiv ℝ (f∘D.act w∘e.symm) x) (θ f (f (D.act w (e.symm x)))) = θ e x:=by
  dsimp only[θ,kW];rw[<-xU w he hf hx hw,mX,Ginv w he hf hx hw]
 have tN {e} (he:e∈nF M) {x} (hx:x∈e.target) (hnf:e.symm x∉F):=(lG (X e x) (G e x)).symm▸((Gsp he hx).2 _ (xN he hx hnf)).ne';have cθ {e} (he:e∈nF M) {x} (hx:x∈e.target):px (θ e) x:=.sum fun _ _=>((hφ he hx).2.2.1.inner ℝ (c_p (Gc he hx) th)).smul th;have cA {e} (he:e∈nF M) {x} (hx:x∈e.target):=(conn.u8 e he).contDiffAt (e.open_target.mem_nhds hx);have cbv {e} (he:e∈nF M) {x} (hx:x∈e.target) (hnf:e.symm x∉F):px (bv e) x:=iU (cA he hx) (c_a ((hφ he hx).2.2.1.fderiv_right (m:=(⊤:ℕ∞)) (by simp)) (c_p (cA he hx) (hφ he hx).2.2.1)) (hφ he hx).2.2.1 (cθ he hx) (tN he hx hnf)
 have bvg {e f} (he:e∈nF M) (hf:f∈nF M) {q} (hq:q∈e.source)
   (hq':q∈f.source):pbG (fderiv ℝ (f∘e.symm) (e q)) (bv f (f q))=bv e (e q):=by
  have nh:=(e.isOpen_inter_preimage_symm f.open_source).mem_nhds
   ⟨e.map_source hq,by change _∈f.source;rwa [e.left_inv hq]⟩
  have tr:=gb he hf hq hq'
  have gr:gj (f∘e.symm) (conn.y3 e) (conn.y3 f) (e q):=⟨tr.1,tr.2,jI nh fun _ ⟨hy,h⟩ v=>by
    simpa[e.right_inv hy] using conn.u9 e he f hf _ ⟨e.map_target hy,h⟩ v⟩
  have f0 {y} (hy:y∈e.target):fderiv ℝ (f∘D.act 0∘e.symm) y=fderiv ℝ (f∘e.symm) y:=(show f∘D.act 0∘e.symm =ᶠ[𝓝 y] f∘e.symm from jI (e.open_target.mem_nhds hy) fun _ _=>by simp[D.v8]).fderiv_eq
  have xev:(fun y=>fderiv ℝ (f∘e.symm) y (X e y)) =ᶠ[𝓝 (e q)] X f∘(f∘e.symm):=jI nh fun _ ⟨hy,h⟩=>by
    simpa[<-f0 hy,D.v8] using xU 0 he hf hy (by simpa[D.v8])
  have ef:(f∘e.symm) (e q)=f q:=rQ f (e.left_inv hq)
  exact ef▸fV gr ((cA he (e.map_source hq)).differentiableAt iN)
   (ef.symm▸(cA hf (f.map_source hq')).differentiableAt iN)
   (mn gr ((hφ he (e.map_source hq)).2.2.1.differentiableAt iN) (ef.symm▸(hφ hf (f.map_source hq')).2.2.1.differentiableAt iN) xev) xev.self_of_nhds
   (ef.symm▸(cθ hf (f.map_source hq')).differentiableAt iN)
   (jI nh fun _ ⟨hy,h⟩=>by
    simpa[<-f0 hy,D.v8] using tP 0 he hf hy (by rwa [D.v8]))
 have bvt {e} (he:e∈nF M) {x} (hx:x∈e.target) (hnf:e.symm x∉F):
   q4 (dG (bv e) x) = -mi k conn e x:=by
  obtain⟨jt,f0,cx,_⟩:=hφ he hx;have ca:=cA he hx;have dx:=jI (e.open_target.mem_nhds hx) fun _ h=>(hφ he h).2.2.2
  exact gn hn ca ((c_a (cx.fderiv_right (m:=(⊤:ℕ∞)) (by simp)) (c_p ca cx)).differentiableAt iN) (cx.differentiableAt iN) (cθ he hx)
   (.of_forall fun _=>pM _) (tN he hx hnf)
   (jX (fun _=>cx.inner ℝ (c_p (Gc he hx) th)) jt f0 dx cx (jI (nt0 (e.map_target hx)) fun _=>tP _ he he hx))
   (lb ca jt f0 dx cx (jI (nt0 (e.map_target hx)) fun _ ht=>have aw:=lz D he he _ hx ht
    ⟨aw.2.1,aw.2.2.1,((fU _ aw.2.1 aw.2.2.1).2.2.and (kX D _ hx ht)).mono fun _ ⟨gy,hy,hy'⟩ v=>aCs _ he he hy hy'▸gy v⟩))
 let res (p):=2*(-1:ℝ)^k*(2*Real.pi)^(2*k) *
  (∑ j,D.weights p j^(2*k)) / ∏ j,D.weights p j
 choose ep O T sp hfp using fun b:FB=>m' hk hn M D conn G
  (fun{_} he {_} hx=>⟨(hφ he hx).1,(hφ he hx).2.2.1⟩) (@Gc) Ginv (@Gsp) b.1 b.2
 let nrm (b q):=‖(T b).symm (ep b q-ep b b.1)‖;let Vb (b s):={q∈O b|nrm b q<s};let ψb (b y):=(ep b).symm (ep b b.1+T b y)
 have ψin (b) {q} (hq:q∈O b) : ψb b ((T b).symm (ep b q-ep b b.1))=q:=by
  simp[ψb,(ep b).left_inv ((hfp b).2.2.2.1 hq)]
 have Vbo (b s):IsOpen (Vb b s):=isOpen_iff_mem_nhds.mpr fun _ ⟨hq,hs⟩=>inter_mem
  ((hfp b).2.1.mem_nhds hq) (((T b).symm.continuous.continuousAt.comp (((ep b).continuousAt ((hfp b).2.2.2.1 hq)).sub te)).norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hs))
 have sW (b) {W} (hW:IsOpen W) (hbW:b.1∈W):∃ s>0,(∀ y∈Metric.closedBall 0 s,ep b b.1+T b y∈(ep b).target/\ψb b y∈W)/\Vb b s⊆W:=by
  have hps:=(hfp b).2.2.2.1 (hfp b).2.2.1
  rcases Metric.eventually_nhds_iff.mp ((continuous_const.add (T b).continuous).continuousAt.preimage_mem_nhds (((ep b).isOpen_inter_preimage_symm hW).mem_nhds (show ep b b.1+T b 0∈_ by simp[hps,(ep b).left_inv hps,hbW])))
   with ⟨d,hd,h⟩
  exact⟨d/2,half_pos hd,fun _ hy=>h (by
   have:=mem_closedBall_zero_iff.mp hy;rw[dist_zero_right];linarith),fun _ ⟨hq,hl⟩=>ψin b hq ▸(h (by rw[dist_zero_right];linarith)).2⟩
 have pI {d:ℝ} (hd:0<d):∀ᶠ ε in 𝓝[>] (0:ℝ),3 * ε < d:=nhdsWithin_le_nhds
  (jI (isOpen_Iio.mem_nhds (by positivity:0<d/3)) fun _ (h:_<_)=>by linarith)
 obtain⟨r0,hr0,hrt,hrd⟩:∃ r0>(0:ℝ),(∀ b,∀ y∈Metric.closedBall 0 (3*r0),ep b b.1+T b y∈(ep b).target/\ψb b y∈O b)/\∀ b b',b≠b'->Disjoint (Vb b (3*r0)) (Vb b' (3*r0)):=(Filter.Eventually.and (self_mem_nhdsWithin:∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε)<|(eventually_all.mpr fun b=>let⟨_,hs,h,_⟩:=sW b (hfp b).2.1 (hfp b).2.2.1
    (pI hs).mono fun _ l _ hy=>h _ (Metric.closedBall_subset_closedBall l.le hy)).and<| eventually_all.mpr fun b=>eventually_all.mpr fun b'=>if ne:b=b' then .of_forall fun _ h=>(h ne).elim else by
     rcases t2_separation (Subtype.coe_ne_coe.mpr ne) with ⟨A,B,hA,hB,ha,hb,hd⟩
     rcases sW b hA ha with ⟨_,s1,_,h1⟩;rcases sW b' hB hb with ⟨_,s2,_,h2⟩
     exact((pI s1).and (pI s2)).mono fun _ ⟨l1,l2⟩ _=>hd.mono (fun _ ⟨q,l⟩=>h1 ⟨q,l.trans l1⟩) fun _ ⟨q,l⟩=>h2 ⟨q,l.trans l2⟩).exists
 let cut (ε) (b:FB) (q):ℝ:=@ite _ (q∈O b) (Classical.propDecidable _) (lv (nrm b q^2 / ε^2)) 0;let χ (ε q):=1 - ∑ b:FB,cut ε b q
 have cz {ε} (h0:0 < ε) (hl : ε≤r0) (b) {q} (hq:q∉{q∈O b|nrm b q≤ε}):
   cut ε b =ᶠ[𝓝 q] 0:=by
  have ht {y} (hy:y∈Metric.closedBall (0:Euc n) ε):=hrt b y (Metric.closedBall_subset_closedBall (by linarith) hy)
  have eqs:{q∈O b|nrm b q≤ε} = ψb b '' Metric.closedBall 0 ε:=Set.ext fun _=>⟨fun⟨ho,h⟩=>⟨_,mem_closedBall_zero_iff.mpr h,ψin b ho⟩,fun⟨_,hy,e⟩=>e ▸⟨(ht hy).2,by
     simpa[nrm,ψb,(ep b).right_inv (ht hy).1] using mem_closedBall_zero_iff.mp hy⟩⟩
  exact jI ((eqs▸((isCompact_closedBall (0:Euc n) ε).image_of_continuousOn fun _ hy=>(((ep b).continuousAt_symm (ht hy).1).comp (f:=fun z=>ep b b.1+T b z) (continuousAt_const.add (T b).continuous.continuousAt)).continuousWithinAt).isClosed).isOpen_compl.mem_nhds hq) fun _ hr=>by
    dsimp only[cut,Pi.zero_apply];split_ifs with ho;exacts [ju h0 (not_le.mp fun l=>hr ⟨ho,l⟩).le,rfl]
 have cU {ε} (h0:0 < ε) (hl : ε≤r0) (b) {e} (he:e∈nF M) {x} (hx:x∈e.target):
   px (cut ε b∘e.symm) x:=by
  by_cases hq:e.symm x∈O b
  · exact((fH.1.comp ((w5_ns.comp (T b).symm.contDiff).div_const _)).contDiffAt.comp x ((e.right_inv hx▸(gb he (hfp b).1 (e.map_target hx) ((hfp b).2.2.2.1 hq)).1).sub th)).congr_of_eventuallyEq (jI ((e.continuousAt_symm hx).preimage_mem_nhds ((hfp b).2.1.mem_nhds hq)) fun _ h=>if_pos h)
  · exact contDiffAt_const.congr_of_eventuallyEq ((e.continuousAt_symm hx).eventually (cz h0 hl b (hq ·.1)))
 have cdj {ε} (h0:0 < ε) (hl : ε≤r0) {b b'} (ne:b≠b') {q} (hq:q∈Vb b (3*r0)):
   cut ε b' q=0:=by
  dsimp only[cut];split_ifs with ho;swap;· rfl
  exact ju h0 (by linarith [not_lt.mp fun l=>disjoint_left.mp (hrd b b' ne) hq ⟨ho,l⟩])
 have c1 {ε} (h0:0 < ε) {b q} (hq:q∈Vb b (ε / 2)):cut ε b q=1:=(if_pos hq.1).trans<|fH.2.1 _ ((div_le_iff₀ (sq_pos_of_pos h0)).mpr (by nlinarith [hq.2,tt ((T b).symm (ep b q-ep b b.1))]))
 have χ01 {ε} (h0:0 < ε) (hl : ε≤r0) (q):0≤χ ε q/\χ ε q≤1:=by
  have c01 (b):0≤cut ε b q/\cut ε b q≤1:=by
   dsimp only[cut];split_ifs<;>[exact fH.2.2.2 _;exact⟨tU,zero_le_one⟩]
  refine⟨sub_nonneg.mpr ?_,sub_le_self _ (sum_nonneg fun b _=>(c01 b).1)⟩
  by_cases ex:∃ b,q∈Vb b (3*r0)
  · rcases ex with ⟨b,hb⟩
    rw[sS b (fun _ _ ne=>cdj h0 hl ne.symm hb) (by simp)];exact(c01 b).2
  · rw[sQ fun b _=>by
    dsimp only[cut];split_ifs with ho;swap;· rfl
    exact ju h0 (by linarith [not_lt.mp fun l=>ex ⟨b,ho,l⟩])];exact zero_le_one
 have χz {ε} (h0:0 < ε) (hl : ε≤r0) (b) {q} (hq:q∈Vb b (ε / 2)) : χ ε q=0:=by
  dsimp only[χ];rw[sS b (fun _ _ ne=>cdj h0 hl ne.symm ⟨hq.1,by linarith [hq.2]⟩) (by simp),c1 h0 hq,sub_self]
 have cχ {ε} (h0:0 < ε) (hl : ε≤r0) {e} (he:e∈nF M) {x} (hx:x∈e.target):
   px (χ ε∘e.symm) x:=contDiffAt_const.sub (.sum fun b _=>cU h0 hl b he hx)
 have evG:∀ᶠ ε in 𝓝[>] (0:ℝ),0 < ε/\ε≤r0:=eventually_nhdsWithin_iff.mpr<|jI (isOpen_Iio.mem_nhds hr0) fun _ (a:_<_) b=>⟨b,a.le⟩;have v0 {ε} (h0:0 < ε) (b):b.1∈Vb b (ε / 2):=⟨(hfp b).2.2.1,by simp[nrm,h0]⟩
 have nhF {ε} (h0:0 < ε) {e:t5 M.Carrier (Euc n)} {x} (hx:x∈e.target)
   (hf:e.symm x∈F):=
  (e.isOpen_inter_preimage_symm (Vbo ⟨_,hf⟩ (ε / 2))).mem_nhds ⟨hx,v0 h0 ⟨_,hf⟩⟩
 have cv {ε} (h0:0 < ε) (hl : ε≤r0) {b} {e:t5 M.Carrier (Euc n)} {x} (hx:x∈e.target)
   (h:e.symm x∈Vb b (ε / 2)) (b'):dG (gC (n:=n)∘cut ε b'∘e.symm) x=0:=by
  have nh:=(e.isOpen_inter_preimage_symm (Vbo b (ε / 2))).mem_nhds ⟨hx,h⟩
  exact if e':b'=b then e'▸lY (c:=1) (jI nh fun _ ⟨_,hz⟩=>c1 h0 hz)
   else lY (c:=0) (jI nh fun _ ⟨_,hz⟩=>cdj h0 hl (Ne.symm e') ⟨hz.1,by linarith [hz.2]⟩)
 let aF (ε) (b:FB) (e:t5 M.Carrier (Euc n)) (x):ℝ:=q4 (dG (gC∘cut ε b∘e.symm) x*bv e x)
 have caF {ε} (h0:0 < ε) (hl : ε≤r0) (b) {e} (he:e∈nF M):
   ContinuousOn (aF ε b e) e.target:=fun x hx=>ContinuousAt.continuousWithinAt<|
  if hf:e.symm x∈F then (te (y:=(0:ℝ))).congr
   (jI (nhF h0 hx hf) fun _ ⟨ht,h⟩=>by
    change 0=q4 _;rw[cv h0 hl ht h b,ss];rfl)
  else (continuous_apply Finset.univ).continuousAt.comp
   ((js ((gCL n).contDiff.contDiffAt.comp x (cU h0 hl b he hx))).continuousAt.mul (cbv he hx hf).continuousAt)
 have hR:Tendsto (fun ε =>i5 M P (fun e x=>χ ε (e.symm x)*mi k conn e x))
   (𝓝[>] 0) (𝓝 (∑ p∈F,res p)):=by
  rw[show ∑ p∈F,res p = -∑ b:FB,-res b.1 by rw[<-sP,<-Finset.sum_coe_sort];exact sJ rfl fun _ _=>(neg_neg _).symm]
  have hb1 (b:FB) {ε} (h0:0<ε) (hl:ε≤r0):(∫ u in Metric.ball (0:Euc n) 2,ε^n*kr (T b:pZ n)*q4 (dG (gC∘fun x=>lv (‖(T b).symm (x-ep b b.1)‖^2/ε^2)) (ep b b.1+ε•T b u)*bv (ep b) (ep b b.1+ε•T b u)))=i5 M P (aF ε b):=by
   obtain⟨hep,hOo,_,hOs,hsc,dTp,hso,_⟩:=hfp b;let ψe (u:Euc n):=ep b b.1 + ε•T b u;let fe (u):=(ep b).symm (ψe u);let Le:pZ n:=ε•(T b:pZ n)
   let g (u:Euc n):=ε^n*kr (T b:pZ n) *
    q4 (dG (gC∘fun x=>lv (‖(T b).symm (x-ep b b.1)‖^2 / ε^2)) (ψe u) * bv (ep b) (ψe u))
   have htu {u} (hu:‖u‖≤2) : ψe u∈(ep b).target/\fe u∈O b:=by
    simpa[ψe,fe,ψb] using hrt b (ε•u) (mem_closedBall_zero_iff.mpr (by rw[tu,Real.norm_of_nonneg h0.le];nlinarith))
   have hb {u} (hu:u∈Metric.ball (0:Euc n) 2):=htu (mem_ball_zero_iff.mp hu).le;have dψ (u):HasFDerivAt ψe Le u:=(((T b:pZ n).hasFDerivAt.const_smul ε).const_add _)
   have ga {u} (hu:‖u‖≤2):g u=kr Le*aF ε b (ep b) (ψe u):=by
    have eg:(gC (n:=n)∘cut ε b∘(ep b).symm) =ᶠ[𝓝 (ψe u)]
      gC∘fun x=>lv (‖(T b).symm (x-ep b b.1)‖^2 / ε^2):=
     jI (((ep b).isOpen_inter_preimage_symm hOo).mem_nhds (htu hu)) fun _ ⟨hxt,hxo⟩=>rQ gC ((if_pos hxo).trans (by simp[nrm,(ep b).right_inv hxt]))
    rw[show kr Le = ε^n*kr (T b:pZ n) by
     change (ε•(T b:pZ n).toLinearMap).det=_
     rw[LinearMap.det_smul,Module.finrank_eq_card_basis (sB n),Fintype.card_fin]]
    exact rQ (_ * ·) (rQ q4 (rQ (· * _) (by simp only[dG];exact sJ rfl fun j _=>by rw[eg.fderiv_eq])))
   have cfe:ContinuousOn fe (Metric.closedBall 0 2):=fun u hu=>(((ep b).continuousAt_symm (htu (mem_closedBall_zero_iff.mp hu)).1).comp (dψ u).continuousAt).continuousWithinAt
   exact(one_mul (∫ u in Metric.ball (0:Euc n) 2,g u)).symm.trans (m3 P Metric.isOpen_ball (cfe.mono Metric.ball_subset_closedBall) (fun u1 h1 u2 h2 e=>(T b).injective<|smul_right_injective _ h0.ne'<|add_left_cancel<|by have:=rQ (ep b) e;dsimp only[fe,ψe]at this;rwa[(ep b).right_inv (hb h1).1,(ep b).right_inv (hb h2).1]at this) (a:=aF ε b) (g:=g) (s:=1) (fun i u hu hs=>((show px (P.chart i∘(ep b).symm) (ψe u) by have:=(gb hep (P.y2 i) (hOs (hb hu).2) hs).1;rwa[(ep b).right_inv (hb hu).1]at this).differentiableAt iN).comp u (dψ u).differentiableAt) (fun i u hu hm=>by
     have hs:=P.z1 i hm;have hi:=P.y2 i;have ht:=hb hu;have epf:ep b (fe u) = ψe u:=(ep b).right_inv ht.1;have tr:=gb hep hi (hOs ht.2) hs;rw[epf]at tr;have sg:=fK P i hm hep (hOs ht.2) (hso _ ht.2);rw[epf]at sg
     have fd:fderiv ℝ (P.chart i∘fe) u=
       (fderiv ℝ (P.chart i∘(ep b).symm) (ψe u)).comp Le:=
      (fderiv_comp u (tr.1.differentiableAt iN) (dψ u).differentiableAt).trans
       (by rw[(dψ u).fderiv])
     have dLe:kr Le = ε^n*kr (T b:pZ n):=by
      change (ε•(T b:pZ n).toLinearMap).det=_;rw[LinearMap.det_smul,Module.finrank_eq_card_basis (sB n),Fintype.card_fin]
     have sLe:|kr Le|=sp b*kr Le:=by rw[dLe];rcases hsc with h1|h1<;>rw[h1]at dTp⊢<;>[exact(abs_of_pos (mul_pos (pow_pos h0 n) (by linarith))).trans (by ring);exact(abs_of_neg (mul_neg_of_pos_of_neg (pow_pos h0 n) (by linarith))).trans (by ring)]
     have at0:aF ε b (ep b) (ψe u)=
       qM (P.chart i∘(ep b).symm) (ψe u)*aF ε b (P.chart i) (P.chart i (fe u)):=by
      dsimp only[aF];rw[<-gE,gN];refine rQ q4 (congrArg₂ (· * ·) ?_ ?_)
      · simp only[dG,(show gC∘cut ε b∘(ep b).symm =ᶠ[𝓝 (ψe u)] fun y=>pbG (fderiv ℝ (P.chart i∘(ep b).symm) y) ((gC∘cut ε b∘(P.chart i).symm) ((P.chart i∘(ep b).symm) y)) from jI (((ep b).isOpen_inter_preimage_symm (P.chart i).open_source).mem_nhds ⟨ht.1,hs⟩) fun _ ⟨_,h⟩=>by
          simp[iS,(P.chart i).left_inv h]).fderiv_eq]
        exact mJ (x:=ψe u) (f:=gC∘cut ε b∘(P.chart i).symm) tr.1
         (((gCL n).contDiff.contDiffAt.comp _ (cU h0 hl b hi ((P.chart i).map_source hs))).differentiableAt iN)
      · simpa[epf] using(bvg hep hi (hOs ht.2) hs).symm
     dsimp only[qM,w2_d];rw[fd,show((fderiv ℝ (P.chart i∘(ep b).symm) (ψe u)).comp Le).toLinearMap=(fderiv ℝ (P.chart i∘(ep b).symm) (ψe u)).toLinearMap.comp Le.toLinearMap from rfl,LinearMap.det_comp,abs_mul,show(fderiv ℝ _ _).toLinearMap.det= qM _ _ from rfl,sg,show Le.toLinearMap.det=kr Le from rfl,sLe,ga (mem_ball_zero_iff.mp hu).le,at0]
     rcases hsc with hs1|hs1<;>rw[hs1]<;>ring) (fun i q hm hnf=>by
     dsimp only[aF];rw[show gC∘cut ε b∘(P.chart i).symm=gC∘fun x=>cut ε b ((P.chart i).symm x) from rfl,lY (c:=0) (((P.chart i).continuousAt_symm ((P.chart i).map_source (P.z1 i hm))).eventually (cz h0 hl b fun⟨ho,l⟩=>by rw[(P.chart i).left_inv (P.z1 i hm)]at ho l;exact hnf ⟨ε⁻¹•(T b).symm (ep b q-ep b b.1),mem_ball_zero_iff.mpr (by
        rw[tu,norm_inv,Real.norm_eq_abs,abs_of_pos h0,inv_mul_lt_iff₀ h0];have:‖(T b).symm (ep b q-ep b b.1)‖≤ε:=l;linarith),by dsimp only[fe,ψe];rw[map_smul,(T b).apply_symm_apply,smul_inv_smul₀ h0.ne',add_sub_cancel,(ep b).left_inv (hOs ho)]⟩)),ss];rfl) (fun i=>((((P.z5 i).continuous.comp_continuousOn cfe).mul ((((caF h0 hl b hep).comp (continuous_const.add ((T b).continuous.const_smul ε)).continuousOn fun _ hz=>(htu (mem_closedBall_zero_iff.mp hz)).1).const_mul _).congr fun _ hz=>ga (mem_closedBall_zero_iff.mp hz))).integrableOn_compact (isCompact_closedBall 0 2)).mono_set Metric.ball_subset_closedBall)).symm
  have hb2 {ε} (h0:0<ε) (hl:ε≤r0):-(∑ b:FB,i5 M P (aF ε b))=i5 M P (fun e x=>χ ε (e.symm x)*mi k conn e x):=by
   let ζ (e:t5 M.Carrier (Euc n)) (x):Gr n:=χ ε (e.symm x)•bv e x
   have st:=fb M P ζ (fun e he x hx=>ContDiffAt.contDiffWithinAt<|if hf:e.symm x∈F then contDiffAt_const.congr_of_eventuallyEq (jI (nhF h0 hx hf) fun _ ⟨_,h⟩=>by dsimp only[ζ];rw[χz h0 hl _ h,s4])
     else (cS (cχ h0 hl he hx) (cbv he hx hf)).of_le lT)
    fun e he f hf q ⟨hq,hq'⟩=>by
     dsimp only[ζ];rw[e.left_inv hq,f.left_inv hq',<-bvg he hf hq hq'];exact(map_smul (pn (fderiv ℝ (f∘e.symm) (e q))) (χ ε q) (bv f (f q))).symm
   have hdζ {e} (he:e∈nF M) {x} (hx:x∈e.target):
     q4 (dG (ζ e) x) = -(χ ε (e.symm x)*mi k conn e x) - ∑ b,aF ε b e x:=by
    by_cases hf:e.symm x∈F
    · have ev : ζ e =ᶠ[𝓝 x] 0:=jI (nhF h0 hx hf) fun _ ⟨_,h⟩=>by
       dsimp only[ζ,Pi.zero_apply];rw[χz h0 hl _ h,s4]
      rw[show ∑ b,aF ε b e x=0 from sQ fun b _=>by
        dsimp only[aF];rw[cv h0 hl hx (v0 h0 ⟨_,hf⟩) b,ss];rfl,
       su,χz h0 hl ⟨_,hf⟩ (v0 h0 _),ss,neg_zero]
      simp[dG,ev.fderiv_eq];rfl
    · have dc (b):=(cU h0 hl b he hx).differentiableAt iN
      have dχ : HasFDerivAt (χ ε∘e.symm) (-∑ b,fderiv ℝ (cut ε b∘e.symm) x) x:=((hasFDerivAt_const (1:ℝ) x).sub (.fun_sum fun b _=>(dc b).hasFDerivAt)).congr_fderiv (sv _);change dG (fun y=>(χ ε∘e.symm) y•bv e y) x Finset.univ=_
      rw[gD (f:=χ ε∘e.symm) dχ.differentiableAt ((cbv he hx hf).differentiableAt iN),mo dχ.differentiableAt,dχ.fderiv,show(∑ j,(-∑ b,fderiv ℝ (cut ε b∘e.symm) x) (sB n j)•e1 j)= -∑ b,dG (gC∘cut ε b∘e.symm) x by
        simp only[_root_.neg_apply,_root_.sum_apply,s6,sP,sum_smul]
        rw[sum_comm];exact rQ (-·) (sJ rfl fun b _=>(mo (dc b)).symm),
       sx,sI]
      change -((∑ b,dG _ x*bv e x:Gr n) Finset.univ)+_*q4 (dG (bv e) x)=_;rw[show(∑ b:FB,dG (gC∘cut ε b∘e.symm) x*bv e x) Finset.univ=∑ b,aF ε b e x from Finset.sum_apply _ _ _,bvt he hx hf];dsimp only[q4,aF];simp only[Function.comp_apply];ring
   let bI (o:Option FB) (e:t5 M.Carrier (Euc n)) (x):ℝ:=o.casesOn (-(χ ε (e.symm x)*mi k conn e x)) fun b=>-aF ε b e x
   have ts:=l3 P (a:=fun e x=>q4 (dG (ζ e) x)) bI (fun o _ he=>o.casesOn ((ContinuousOn.mul (fun _ hx=>(cχ h0 hl he hx).continuousAt.continuousWithinAt) ((gk k conn).1 _ he)).neg) fun b=>(caF h0 hl b he).neg)
    fun e he x hx=>by rw[Fintype.sum_option,hdζ he hx];simp[bI,sub_eq_add_neg]
   rw[st,Fintype.sum_option]at ts
   have tn (a:t5 M.Carrier (Euc n)->Euc n->ℝ):
     i5 M P (fun e x=>-a e x) = -i5 M P a:=by
    simp only[i5,mul_neg,integral_neg,sP]
   rw[show i5 M P (bI none) = -i5 M P (fun e x=>χ ε (e.symm x)*mi k conn e x) from tn _,show(∑ b:FB,i5 M P (bI (some b))) = -∑ b:FB,i5 M P (aF ε b) by exact(sJ rfl fun b _=>tn (aF ε b)).trans (Finset.sum_neg_distrib _)]at ts;linarith
  exact(Tendsto.neg<|tendsto_finsetSum _ fun b _=>(hfp b).2.2.2.2.2.2.2.congr' (evG.mono fun _ h=>hb1 b h.1 h.2)).congr' (evG.mono fun _ h=>hb2 h.1 h.2)
 have hL:Tendsto (fun ε =>i5 M P (fun e x=>χ ε (e.symm x)*mi k conn e x))
   (𝓝[>] 0) (𝓝 (i5 M P (mi k conn))):=tendsto_finsetSum _ fun i _=>
  Tendsto.const_mul _<|by
   let e:=P.chart i;have he:=P.y2 i
   have ae:∀ᵐ x ∂volume.restrict e.target,e.symm x∉F:=by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet,ae_restrict_of_ae (compl_mem_ae_iff.mpr (((F.finite_toSet.inter_of_left e.source).image e).measure_zero volume))] with x hx hnx hf using hnx ⟨_,⟨hf,e.map_target hx⟩,e.right_inv hx⟩
   exact tendsto_integral_filter_of_dominated_convergence
    (fun x=>‖P.vW i (e.symm x)*mi k conn e x‖)
    (evG.mono fun ε ⟨h0,hl⟩=>(((P.z5 i).continuous.comp_continuousOn e.continuousOn_symm).mul ((show ContinuousOn (χ ε∘e.symm) e.target from fun _ hx=>(cχ h0 hl he hx).continuousAt.continuousWithinAt).mul ((gk k conn).1 _ he))).aestronglyMeasurable e.open_target.measurableSet)
    (evG.mono fun ε ⟨h0,hl⟩=>(ae_restrict_mem e.open_target.measurableSet).mono fun x _=>by
     have c:=χ01 h0 hl (e.symm x);rw[<-rW,rX (P.vW i _),rW,norm_mul,Real.norm_of_nonneg c.1]
     exact mul_le_of_le_one_left (tt _) c.2)
    ((fP he (P.z5 i).continuous (P.z1 i) ((gk k conn).1 _ he)).norm)
    (ae.mono fun x hnf=>tendsto_const_nhds.congr'<|((eventually_all.mpr fun b:FB=>by
     by_cases ho:e.symm x∈O b
     · refine eventually_nhdsWithin_iff.mpr (jI (isOpen_Iio.mem_nhds (norm_pos_iff.mpr fun h0=>hnf ?_)) fun _ (h1:_<_) h2=>show cut _ b _=0 from(if_pos ho).trans (ju h2 h1.le))
       have hb:b.1=e.symm x:=by
        simpa[h0,ψb,(ep b).left_inv ((hfp b).2.2.2.1 (hfp b).2.2.1)] using ψin b ho
       exact hb▸b.2
     · exact .of_forall fun _=>show cut _ b _=0 from if_neg ho).mono fun _ h=>by
       symm;change P.vW i _*((1 - ∑ b,cut _ b _)*_)=_
       rw[sQ fun b _=>h b,su,r']))
 rw[eU k M P conn,jc,tendsto_nhds_unique hL hR,sH,fq];refine sJ rfl fun p hp=>?_
 have:(2*Real.pi)^(2*k)≠0:=by positivity
 have:(∏ j,D.weights p j)≠0:=prod_ne_zero_iff.mpr fun j _=>D.u6 p hp j;have s1:(-1:ℝ)^k*(-1:ℝ)^k=1:=by rw[<-r7,<-tw,r8];simp
 dsimp only[res];field_simp;linear_combination (∑ j,D.weights p j^(2*k))*s1
end
end S1_
open S1_ (fy bF bk ap dz eO eR)
namespace S2_
section S2
section
open Subgroup Finset ContMDiffAt
abbrev aI:=@closure_le
abbrev bV:=@mem_image
abbrev f9 {a} [Group a] (s:Subgroup a):=normalizer (s:Set a)
abbrev dy:=@mem_set_normalizer_iff
abbrev dB:=@card_image_of_injective
abbrev dO:=@mem_image_of_mem
abbrev eD:=@mdifferentiableAt
abbrev mU:=@mem_univ
end
section
open ContinuousLinearMap HasDerivAt Or Orientation Real
abbrev g0:=@smulRight
abbrev g1:=@toLinearMap
abbrev aD:=@map_refl
abbrev a9:=@comp_apply
abbrev bx:=@congr_of_eventuallyEq
abbrev bz:=@congr_deriv
abbrev bC:=@resolve_right
abbrev cE:=@ext
end
section
open HasMFDerivAt ClosedOrientedManifold IsOpen IsClosed LinearEquiv
abbrev ay:=@comp
abbrev aB:=@ext
abbrev bw:=@congr_of_eventuallyEq
abbrev bE:=@isCompact
abbrev bI:=@hasFDerivAt
abbrev bK:=@smooth_orient
abbrev bY:=@mem_nhds
abbrev b4:=@toLinearMap
abbrev eB:=@Carrier
abbrev eE:=@congr_mfderiv
abbrev eF:=@closure_subset_iff
end
section
open ContMDiff MDifferentiableAt ContinuousAt LinearMap
abbrev bt:=@toContinuousLinearMap
abbrev bG:=@continuous
abbrev bU:=@contMDiffAt
abbrev bX:=@hasMFDerivAt
abbrev bZ:=@subtypeVal_comp_iff
abbrev dK:=@injective_iff_surjective_of_finrank_eq_finrank
abbrev ed:=@preimage_mem_nhds
abbrev lE:=@ext
end
section
open LinearIsometryEquiv Subtype HasFDerivAt ContDiff
abbrev bH:=@hasMFDerivAt
abbrev bO:=@inner_map_map
abbrev bT:=@contDiffAt
abbrev vS:=@val
abbrev iE:=@ext
end
open Filter Set Submodule Function MeasureTheory WithLp Complex Module End EuclideanSpace
 TopologicalSpace MulAction QuotientGroup IsManifold Finset Fintype Metric
open Equiv (Perm)
open ContinuousLinearMap (smulRightL smulRight_apply apply compL continuous_det comp_zero)
section
open OpenPartialHomeomorph
abbrev g4:=@Finset.mem_sdiff
abbrev g5:=@Finset.univ
abbrev g6:=@tendsto_const_nhds
abbrev g7:=@contDiff_fst
abbrev g8:=@contDiff_snd
abbrev g9:=@isCompact_univ
abbrev h3:=@mul_inv_cancel_left
abbrev h4:=@mem_eigenspace_iff
abbrev h5:=@comp_apply
abbrev h6:=@map_zero
abbrev h7:=@add_zero
abbrev h8:=@mem_of_superset
abbrev h9:=@smul_add
abbrev k1:=@neg_zero
abbrev k2:=@congrFun
abbrev k3:=@lt_of_le_of_ne
abbrev k4:=@map_neg
abbrev k5:=@one_mul
abbrev k6:=@mul_inv_cancel_right
abbrev k7:=@map_mul
abbrev k8:=@neg_neg
lemma g3:∀{a}{x y z:a},x=y->x=z->y=z:=fun p q=>p.symm.trans q
abbrev Y:=ℝ
abbrev Z:=ℕ
abbrev J:=ℂ
abbrev f0:=@inner Y
abbrev f2:=@inner J
abbrev f3:=@finrank Y
abbrev f4:=@toLp 2
abbrev ag:=@contMDiff_const
abbrev ah:=@real_inner_self_eq_norm_sq
abbrev al:=@orthogonalProjectionOnto
abbrev ao:=@starProjection_add_starProjection_orthogonal
abbrev aq:=@mem_iUnion₂
abbrev aw:=@finrank_eq_card_basis
abbrev aA:=@AddSubgroup
abbrev aE:=@chartAt
abbrev aN:=@mul_smul
abbrev aQ:=@smul_smul
abbrev aS:=@map_smul
abbrev aT:=@one_smul
abbrev aU:=@zero_smul
abbrev aW:=@mul_inv_cancel
abbrev aY:=@mul_one
abbrev aZ:=@map_add
abbrev a2:=@mem_ball_self
abbrev a3:=@T2Space
abbrev a4:=@isOpen_iff_mem_nhds
abbrev a5:=@real_inner_self_pos
abbrev a6:=@isCompact_iff_compactSpace
abbrev a7:=@neg_ne_zero
abbrev a8:=@sub_eq_zero
abbrev bc:=@inv_smul_eq_iff
abbrev bd:=@mul_mem
abbrev bf:=@inv_mem
abbrev bh:=@isClosed_eq
abbrev bm:=@neg_eq_iff_eq_neg
abbrev bp:=@Set.subset_biUnion_of_mem
abbrev bu:=@Continuous.continuousAt
abbrev bB:=@HasMFDerivAt.mfderiv
abbrev bJ:=@ContinuousLinearMap.hasFDerivAt
abbrev bP:=@TangentSpace
abbrev bQ:=@inv_inv
abbrev b3:=@_root_.sum_apply
abbrev b5:=TopologicalSpace
abbrev b6:=@ChartedSpace
abbrev b7:=@ContMDiffSMul
abbrev b8:=@Subgroup
abbrev b9:=NormedAddCommGroup
abbrev cb:=@NormedSpace
abbrev cc:=ConnectedSpace
abbrev ce:=@MulAction
abbrev f8 {a} [Group a] [b5 a] (s:b8 a):=IsClosed (s:Set a)
abbrev ci:=@IsOpen
abbrev ck:=@ContDiffAt
abbrev co:=@HasDerivAt
abbrev ct:=@Tendsto
abbrev cu:=@Injective
abbrev D:=@congrArg
abbrev cy:=@mulInvariantVectorField
abbrev cz:=@isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
abbrev cB:=@mfderiv_comp
abbrev cC:=@mdifferentiableAt_atlas_symm
abbrev cD:=@contMDiffAt_of_mem_maximalAtlas
abbrev cG:=@contMDiffAt_symm_of_mem_maximalAtlas
abbrev cJ:=@subset_maximalAtlas
abbrev cL:=@contMDiff_id
abbrev cO:=@contMDiff_fst
abbrev cR:=@contMDiff_snd
abbrev cT:=@tc
abbrev cU:=@continuous_subtype_val
abbrev cZ:=@continuous_const_mul
abbrev c2:=@inner_smul_right
abbrev c3:=@inner_smul_left
abbrev c4:=@inner_add_left
abbrev c5:=@inner_add_right
abbrev c6:=@inner_neg_left
abbrev c7:=@inner_neg_right
abbrev c8:=@inner_sub_right
abbrev c9:=@inner_sub_left
abbrev db:=@inner_zero_left
abbrev dc:=@inner_right_of_mem_orthogonal
abbrev de:=@inner_left_of_mem_orthogonal
abbrev dg:=@mul_assoc
abbrev dh:=@neg_smul
abbrev di:=@smul_neg
abbrev dk:=@smul_comm
abbrev X:=@smul_mem
abbrev dn:=@iterate_succ_apply'
abbrev dq:=@LinearMap.smul_apply
abbrev du:=@LinearMap.add_apply
abbrev dw:=@Submodule.coe_smul
abbrev dx:=@tendsto_zero_iff_norm_tendsto_zero
abbrev dC:=@inv_mul_cancel₀
abbrev dD:=@mul_div_cancel₀
abbrev dE:=@add_sub_cancel
abbrev dF:=@sub_eq_add_neg
abbrev dG:=@eq_neg_of_add_eq_zero_left
abbrev dH:=@le_antisymm
abbrev dL:=@hasDerivAt_const
abbrev dN:=@hasDerivAt_id'
abbrev dQ:=@mem_filter
abbrev dU:=@norm_nonneg
abbrev dV:=@bk
abbrev dX:=@bF
abbrev dY:=@sq_pos_of_pos
abbrev d3:=@sub_self
abbrev d5:=@add_comm
abbrev d6:=@funext
abbrev d7:=@measure_mono_null
abbrev d8:=@AddCommGroup
abbrev d9:=@stabilizer
abbrev eb:=@mfderiv_id
abbrev ec:=@Complex.ext
abbrev ee:=@mem_orthogonal'
abbrev eh:=@g1
abbrev ek:=@QuotientGroup.mk
abbrev eo:=@add_mem
abbrev er:=@sub_mem
abbrev eu:=@neg_mem
abbrev ew:=@eventually_of_mem
abbrev eG:=@left_inv
abbrev eH:=@map_source
abbrev eI:=@open_target
abbrev eJ:=@OrthonormalBasis.repr_apply_apply
abbrev eK:=@open_source
end
lemma cS:∀{a}{p:a->Prop}{x y:Subtype p},x=y->x.1=y.1:=fun h=>h▸rfl
abbrev o9 (n) {a b} [d8 a] [Module Y a] [d8 b] [Module Y b]:=Orientation.map (R:=Y) (M:=a)
 (N:=b) (Fin n)
abbrev E n:=EuclideanSpace Y (Fin n)
abbrev S n:=Submodule Y (E n)
abbrev CM:=ClosedOrientedManifold
abbrev R (n:Z):=𝓡 n
abbrev f5:=𝓘(Y,Y)
abbrev f6 n:=E n →L[Y] E n
abbrev f7 n:=E n ≃ₗᵢ[Y] E n
abbrev uR {X9} [b9 X9] [cb Y X9] (v:X9):=g0 (.id Y Y) v
abbrev cF:=@DFunLike.congr_fun
abbrev sX:=@Subtype.ext
abbrev nz:=@exists_mem_ne_zero_of_ne_bot
abbrev oF:=@Eventually.of_forall
abbrev sB:=@stdOrthonormalBasis
abbrev mS:=@mem_chart_source
abbrev cA:=@chart_mem_atlas
abbrev dT:=@mdifferentiableAt_atlas
abbrev cV:=@contMDiff_subtype_val
abbrev dR {n} {A B9} [b5 A] [b6 (E n) A] [b5 B9] [b6 (E n) B9] (f:A->B9)
:=mfderiv (R n) (R n) f
abbrev hD:=@HasMFDerivAt
abbrev fA:=@MDifferentiableAt
abbrev cI:=@ContMDiff
abbrev oB:=@OrthonormalBasis
lemma rK {d} (x y:E d):inner Y x y=inner Y y x:=real_inner_comm y x
abbrev rL:=@real_inner_smul_left
abbrev rR:=@real_inner_smul_right
lemma tN:(∞:WithTop ℕ∞)≠0:=nofun
lemma tZ:ct (fun n:Z=>((n:Y)+1)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add g6)
lemma k0:∀{a:Type}[b9 a][cb Y a]{f:Y->a},(∀t,co f 0 t)->∀s,f s=f 0:=fun h
 s=>is_const_of_deriv_eq_zero (fun t=>(h t).differentiableAt) (fun t=>(h t).deriv) s 0
lemma oZ {m} {c:S m} {u} (a:u∈c) (b:u∈cᗮ):u=0:=(mem_bot Y).mp (inf_orthogonal_eq_bot c▸show u∈c⊓cᗮ from⟨a,b⟩)
lemma oN:∀{a b:Type}[b5 a][b5 b]{e:OpenPartialHomeomorph a b} {x},x∈e.source->e.source∈
 nhds x:=fun h=>bY (eK _) h
lemma cM:∀{n}{M:Type}[b5 M][b6 (E n) M][IsManifold (R n) ∞ M]{x y:M},y∈(aE (E n) x).source->ContMDiffAt (R n) (R n) ∞ (aE (E n) x) y:=fun h=>cD (StructureGroupoid.chart_mem_maximalAtlas _ _) h
lemma cY:∀{n}{M:Type}[b5 M][b6 (E n) M][IsManifold (R n) ∞ M]{x:M} {z},z∈(aE (E n) x).target->ContMDiffAt (R n) (R n) ∞ (aE (E n) x).symm z:=fun h=>contMDiffOn_chart_symm.contMDiffAt
 (bY (eI _) h)
lemma oT:∀{n}{b a c:Type}[d8 b][Module Y b][d8 a][Module Y a][d8 c][Module Y c](f:b≃ₗ[Y]a) (g:a≃ₗ[Y]c) (o:Orientation Y b (Fin n)),o9 n (f.trans g) o=o9 n g (o9 n f o):=fun _ _ o=>by
 induction o using Ray.ind;rfl
lemma oG:∀{n}{a b:Orientation Y (E n) (Fin n)}{f g:E n≃ₗ[Y]E n},0<(b4 f).det*(b4 g).det->(o9 n f a=b↔o9 n g a=b):=fun{n a b _ _} h=>by
 have d:=(Fintype.card_fin n).trans (finrank_euclideanSpace_fin (𝕜:=Y)).symm
 rcases Orientation.eq_or_eq_neg b a d with rfl|rfl<;>[simp only[Orientation.map_eq_iff_det_pos _ _ d];simp only[Orientation.map_eq_neg_iff_det_neg _ _ d]]<;>
  exact⟨fun _=>by nlinarith,fun _=>by nlinarith⟩
def cH {n} {M:Type} [b5 M] [b6 (E n) M] [IsManifold (R n) ∞ M] {e : OpenPartialHomeomorph M (E n)} (b:e∈atlas (E n) M) {x} (a:x∈e.source):bP (R n) x≃ₗ[Y]E n:=
 have d:=dT (I:=R n) b a;have g:=cC (I:=R n) b ((eH e) a)
 .ofLinearMap (g1 (dR e x)) (g1 (dR e.symm (e x))) (by
   have c:=g3 (cB (e x) (((eG e) a).symm▸d) g)
    ((EventuallyEq.mfderiv_eq (ew (bY (eI e) ((eH e) a)) fun _=>e.right_inv)).trans eb)
   rw[(eG e) a]at c;exact D eh c)
  (D eh (g3 (cB x g d) ((EventuallyEq.mfderiv_eq (ew (oN a) fun _=>(eG e))).trans eb)))
lemma pC {b:Type} [b5 b] [cc b]:∀{pr:b->Prop}{a},pr a->(∀x,∀ᶠ y in nhds x,pr y↔pr x)->∀x,
 pr x:=fun{pr a} h u x=>
 show x∈{z|pr z} from IsClopen.eq_univ ⟨isOpen_compl_iff.mp (a4.mpr fun z q=>(u z).mono fun _ e=>mt e.mp q),a4.mpr fun z q=>(u z).mono fun _ e=>e.mpr q⟩ ⟨a,h⟩▸⟨⟩
lemma dS:∀{n}{M:Type}[b5 M][b6 (E n) M](s:Opens M) (x:s) (v:bP (R n) x),dR (vS:s->M) x v=
 v:=by
 classical
 rintro n _ _ _ s x v;let e:=aE (E n) x.1;let c:=aE (E n) x
 rw[show dR vS x=if fA (R n) (R n) vS x then fderivWithin Y (writtenInExtChartAt (R n) (R n) x vS) (range (R n)) (c x) else 0 from rfl,if_pos (eD (bU (cV (I:=R n) (U:=s))) tN),ModelWithCorners.range_eq_univ,fderivWithin_univ];exact cF ((EventuallyEq.fderiv_eq (ew (bY (eI c) ((eH c) (mS _ x))) fun _ z=>(D e (e.subtypeRestr_symm_apply ⟨x⟩ z)).trans (e.right_inv z.1))).trans (fderiv_fun_id (𝕜:=Y))) v
def rC:∀{n}(M:CM n)(j:Set (eB M)),ci j->IsClosed j->CM n:=fun{n} M j uo uc=>
 let s:Opens (eB M):=⟨j,uo⟩
 @ClosedOrientedManifold.mk n s _ _ _ _ (a6.mp (bE uc)) (fun x=>M.orient x.1) fun x=>by
  have⟨e,l,t,z,d,a,o,B⟩:=bK M x.1;have k:=a d;let i {y}:=cH (x:=y) l;let c:=aE (E n) x.1;have b:=mS (E n) x.1;have f:=cA (E n) x.1;let g {y} (v:y∈t) (w:y∈c.source):=(i (a v)).symm.trans (cH f w);let p (y):=(fderiv Y (c∘e.symm) (e y)).det
  have r {y} (v:y∈t) (w:y∈c.source):(b4 (g v w)).det=p y:=by
   have q:=cB (e y) (((eG e) (a v)).symm▸dT (I:=R n) f w)
    (cC (I:=R n) l ((eH e) (a v)))
   rw[mfderiv_eq_fderiv,(eG e) (a v)]at q;exact D (LinearMap.det∘eh) q.symm
  refine⟨aE (E n) x,cA _ x,(↑) ⁻¹'interior (t∩c.source∩{y|0<p y*p x.1}),isOpen_interior.preimage cU,mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem (bY z d) (oN b)) (ed ((bu (continuous_det.mul cT)).comp (((((cM (x:=x.1) (((eG e) k).symm▸b)).comp (e x.1) (cG (I:=R n) (cJ l) ((eH e) k))).contDiffAt).fderiv_right (m:=∞) (by simp)).continuousAt.comp (e.continuousOn.continuousAt (oN k)))) (bY isOpen_Ioi (mul_self_pos.mpr (r d b▸(g d b).isUnit_det'.ne_zero))))),fun _ y=>⟨⟨⟩,(interior_subset y).1.2⟩,o9 n (g d b) o,fun y A h C=>?_⟩
  have⟨⟨yv,yc⟩,yp⟩:=interior_subset A;dsimp only;rw[show h=(i (a yv)).trans (g yv yc) from aB fun u=>(LinearMap.congr_fun C u).trans (((cF (cB y (dT f yc) (eD (bU (cV (I:=R n) (U:=s))) tN)) u).trans (D (dR c y.1) (dS s y u))).trans (D (cH f yc) ((i (a yv)).symm_apply_apply _).symm))];exact(oT _ _ _).trans ((oG (by rwa[r yv yc,r d b])).mpr (D _ (B y.1 yv (i (a yv)) rfl)))
lemma dA (m n):∀{G M:Type}[b5 G][b6 (E m) G][Group G][b5 M][b6 (E n) M][ce G M][b7 (R m) (R n) ∞ G M](a:G) (x:M),fA (R n) (R n) (a•·:M->M) x:=by
 rintro _ _ _ _ _ _ _ _ _ _ _
 exact eD (bU ((ag (I':=R m)).smul cL)) tN
def sE (m) {n}:∀{G M:Type}[b5 G][b6 (E m) G][Group G][b5 M][b6 (E n) M][ce G M][b7 (R m) (R n) ∞ G M](a:G) (x:M),bP (R n) x≃ₗ[Y]bP (R n) (a•x):=by
 rintro G M _ _ _ _ _ _ _ a x
 have p (b c:G) (y:M) (e:b*c=1):(g1 (dR (n:=n) (b•·) (c•y))).comp (dR (n:=n) (c•·) y).toLinearMap = .id:=by
  have q:=(cB y (dA m n b _) (dA m n c y)).symm
  rw[show((b•·)∘(c•·):M->M)=id from d6 fun _=>by simp[<-aN,e],
   eb]at q
  exact lE fun v=>cF q v
 exact .ofLinearMap (g1 (dR (a•·) x)) (g1 (dR (a⁻¹•·) (a•x))) (by
  have h:=p a a⁻¹ (a•x) (aW a);rwa[inv_smul_smul]at h)
  (p a⁻¹ a x (inv_mul_cancel a))
lemma tG:∀(m)(G:Type)[b5 G][b6 (E m) G][Group G][LieGroup (R m) ∞ G],IsTopologicalGroup
 G:=fun m _=>topologicalGroup_of_lieGroup (R m) ∞
lemma bN {b M:Type} [Semiring b] [AddCommMonoid M] [Module b M]:∀{a:Submodule b M}{x},x∈
 a->x≠0->a≠⊥:=fun{a x} h n=>a.ne_bot_iff.mpr ⟨x,h,n⟩
def zH (k:Z) (a:aA Y):=∀(M:CM (4*k))[Nonempty (eB M)](m:Z)(G:Type)[b5 G][a3 G]
  [b6 (E m) G][Group G][LieGroup (R m) ∞ G][CompactSpace G][cc G][ce G (eB M)][b7 (R m) (R (4* k)) ∞ G (eB M)],IsPretransitive G (eB M)->fy k M∈a
lemma rN:∀{k} S9,zH k S9->∀M,IsCompactHomogeneous M->fy k M∈S9:=fun{k} S9 hc M
 hM=>by
 classical
 rcases hM with⟨_,m,G,_,_,_,_,_,_,_,_,_,ht⟩
 have:=tG m G;have _:=ChartedSpace.locallyConnectedSpace (E m) G;have _:=M.t2Space;let i:=Subgroup.connectedComponentOfOne G;let d:Opens G:=⟨i,isOpen_connectedComponent⟩;let W:Group d:=i.toGroup;have _:CompactSpace d:=a6.mp (bE (isClosed_connectedComponent (x:=(1:G))));have C:cI (R m) (R m) ∞ (vS:d->G):=cV (U:=d);let b (y:eB M):=range fun a:d=>a.1•y;have T (y):y∈b y:=⟨⟨1,i.one_mem⟩,aT G y⟩;have cl (y):IsClosed (b y):=(isCompact_range (bG (C.smul (ag (I':=R (4*k)))))).isClosed
 have A (y):ci (b y):=isClosed_compl_iff.mp (by
  convert ((bE (a4.mpr fun g ⟨a,e⟩=>h8 (bY (isOpenMap_mul_right g _ d.2) ⟨1,i.one_mem,k5 g⟩) fun _ ⟨h,hh,r⟩=>r▸⟨⟨_,i.mul_mem hh a.2⟩,by simp[aN,e]⟩:ci {g:G|g•y∈b y}).isClosed_compl).image (bG ((cL (I:=R m) (n:=∞)).smul (ag (I':=R (4*k)) (c:=y))))).isClosed
  exact Set.ext fun z=>⟨fun h=>let⟨g,e⟩:=ht.exists_smul_eq y z;⟨g,fun q=>h (e▸q),e⟩,fun⟨g,q,e⟩ h=>q
   (by change g•y∈b y;dsimp at e;rwa[e])⟩)
 have K {y z} (h:z∈b y):b z⊆b y:=by
  rintro _ ⟨c,rfl⟩;obtain⟨a,rfl⟩:=h;exact⟨⟨_,i.mul_mem c.2 a.2⟩,aN c.1 a.1 y⟩
 have H {l j:Set (eB M)} {uo uc wo wc} (h:l⊆j):PreservesSmoothOrientation (rC M l uo uc).orient (rC M j wo wc).orient fun z=>⟨z.1,h z.2⟩:=
  let sU:Opens (eB M):=⟨l,uo⟩;let sW:Opens (eB M):=⟨j,wo⟩;let f (z:sU):sW:=⟨z.1,h z.2⟩;have cm:=(bZ sW f).mp (cV (U:=sU))
  ⟨cm,fun z:sU=>⟨.refl Y (E (4*k)),show .id=g1 (dR (n:=4*k) f z) from lE fun v=>(g3 (dS sU z v) (cF (cB z (eD (bU (cV (I:=R (4*k)) (U:=sW))) tN) (eD (bU cm) tN)) v)).trans (dS sW (f z) _),cF (aD (R:=Y) (M:=E (4*k)) _) _⟩⟩
 let F (y):=rC M (b y) (A y) (cl y)
 have md (y):fy k (F y)∈S9:=by
  let sU:Opens (eB M):=⟨b y,A y⟩;let N9:=F y
  let V:@ce d (eB N9) W.toMonoid:=
   {smul:=fun a z=>⟨a.1•z.1,K z.2 ⟨a,rfl⟩⟩,one_smul:=fun _=>sX (aT G _),mul_smul:=fun a c _=>sX (aN a.1 c.1 _)}
  exact @hc N9 ⟨⟨y,T y⟩⟩ m d _ _ _ W
   {contMDiff_mul:=(bZ d fun p:d×d=>⟨_,i.mul_mem p.1.2 p.2.2⟩).mp ((C.comp cO).mul (C.comp cR)),contMDiff_inv:=(bZ d fun a:d=>⟨_,i.inv_mem a.2⟩).mp C.inv} _
   (isConnected_iff_connectedSpace.mp isConnected_connectedComponent) V ⟨(bZ sU fun q:d×sU=>V.smul q.1 q.2).mp ((C.comp cO).smul ((cV (I:=R (4*k)) (U:=sU)).comp cR))⟩ ⟨by
    rintro⟨_,a,rfl⟩ ⟨_,c,rfl⟩;exact⟨⟨_,i.mul_mem c.2 (i.inv_mem a.2)⟩,sX (g3 (aN _ a.1 y) (by rw[inv_mul_cancel_right]))⟩⟩
 have⟨L,hF⟩:=g9.elim_finite_subcover b A fun y _=>mem_iUnion.mpr ⟨y,T y⟩
 let o (s:Finset (eB M)):=rC M (⋃y∈s,b y) (isOpen_biUnion fun y _=>A y)
  (s.finite_toSet.isClosed_biUnion fun y _=>cl y)
 have nd (s:Finset (eB M)):fy k (o s)∈S9:=Finset.induction_on s ((dz (o ∅) ⟨fun x=>by simpa using x.2⟩).symm▸ S9.zero_mem) fun y s _ ih=>by
   let j:=⋃z∈s,b z;let l:=⋃z∈insert y s,b z;have B:b y⊆l:=bp (mem_insert_self y s)
   have t:j⊆l:=fun _ q=>let⟨_,w,r⟩:=aq.mp q
    bp (mem_insert_of_mem w) r
   have O {x} (q:x∈l):x∈b y∪j:=by simpa[l,j] using q
   by_cases h:y∈j
   · have⟨z,w,yz⟩:=aq.mp h
     have Q:l⊆j:=fun _ q=>(O q).elim (fun r=>bp w (K yz r)) id
     rwa[dX (M:=o (insert y s)) (N:=o s) (fun z=>⟨z.1,Q z.2⟩) ⟨fun _ _ r=>sX (Subtype.mk.inj r),fun z=>⟨⟨z.1,t z.2⟩,rfl⟩⟩ (H Q)]
   · have X {u} (p:u∈b y) (q:u∈j):False:=let⟨z,w,uz⟩:=aq.mp q
      let⟨a,e⟩:=p;h (aq.mpr ⟨z,w,K uz ⟨⟨_,i.inv_mem a.2⟩,by simp[<-e]⟩⟩)
     rw[eO (M:=F y) (N:=o s) (P:=o (insert y s)) ⟨fun z=>⟨z.1,B z.2⟩,fun z=>⟨z.1,t z.2⟩,⟨fun p q r=>by
       have e:=cS r;rcases p with p|p<;>rcases q with q|q
       exacts [D _ (sX e),(X p.2 (e.symm▸q.2)).elim,(X q.2 (e▸p.2)).elim,D _ (sX e)],
      fun z=>(O z.2).elim (fun p=>⟨.inl ⟨z.1,p⟩,rfl⟩)
       fun p=>⟨.inr ⟨z.1,p⟩,rfl⟩⟩,H B,H t⟩]
     exact eo (md y) ih
 let S:Opens (eB M):=⟨_,isOpen_biUnion fun y (_:y∈L)=>A y⟩;exact dX (M:=o L) vS ⟨Subtype.val_injective,fun z=>⟨⟨z,hF ⟨⟩⟩,rfl⟩⟩ ⟨cV (U:=S),fun z=>⟨.refl _ _,lE fun v=>(dS S z v).symm,cF (aD _) _⟩⟩▸nd L
section LG
variable {m:ℕ} {G:Type} [TopologicalSpace G] [ChartedSpace (rE m) G]
 [Group G] [LieGroup (𝓡 m) ∞ G]
lemma dM (a b:G):fA (R m) (R m) (a*·) b:=eD (bU (contMDiff_mul_left (I:=R m))) tN
lemma dJ (a:G):fA (R m) (R m) (fun x=>a*x*a⁻¹) 1:=eD (bU (((ag (I:=R m)).mul cL).mul ag))
 tN
lemma mW (v:E m):cI (R m) (R m).tangent 1 (fun g:G=>(cy (I:=R m) v g:TangentBundle (R m) G)):=(@contMDiff_mulInvariantVectorField Y _ (E m) _ (E m) _ _ (R m) G _ _ _ (.of_le (n:=∞) (by
 rw[minSmoothness_of_isRCLikeNormedField];exact WithTop.coe_le_coe.mpr le_top)) v).of_le (by simp)
lemma mV (v:E m) (g h:G) (r:Y):dR (g*·) h (r•cy v h)=r•cy v (g*h):=by
 have c:=(cB (1:G) (dM (m:=m) g _) (dM (m:=m) h 1)).symm
 rw[aY,show(g*·)∘(h*·)=(g*h*·) from d6 fun _=>(dg _ _ _).symm]at c
 exact(aS _ r _).trans (D (r•·) (cF c v))
variable (G) in
lemma xC [a3 G] (v:E m):∃f:Y->G,f 0=1∧IsMIntegralCurve (I:=R m) f (cy v):=by
 have⟨f,h,c⟩:=exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (x₀:=(1:G)) 0
  (bU (mW v))
 have⟨d,e,a⟩:=isMIntegralCurveAt_iff'.mp c;simp only[Real.ball_eq_Ioo,zero_sub,zero_add]at a
 exact exists_isMIntegralCurve_of_isMIntegralCurveOn (mW v) e (fun g=>⟨fun t=>g*f t,by
  simp[h],fun t b=>((bX (dM g _)).comp_hasMFDerivWithinAt t (a t b)).congr_mfderiv (cE (mV v g (f t)))⟩) 1
variable (G) in
def lC [a3 G] (v:E m):Y->G:=(xC G v).choose
lemma lQ [a3 G] (v:E m):lC G v 0=1∧IsMIntegralCurve (I:=R m) (lC G v) (cy v):=(xC G v).choose_spec
lemma hU [a3 G]:∀{v:E m}{f:Y->G},(∀s t,f (s+t)=f s*f t)->hD f5 (R m) f 0 (uR v)->f=lC G
 v:=fun{v f} d h=>
 have e:f 0=1:=mul_left_cancel (a:=f 0) (by simpa using(d 0 0).symm)
 cz (t₀:=0) (mW v) (fun t=>by
  have b:hD (R m) (R m) (f t*·) (f (t-t)) (dR (f t*·) 1):=by
   rw[d3,e];exact bX (dM (f t) 1)
  have c:=ay (g:=f) (f:=(· - t)) t (by rw[d3];exact h)
   (bH ((dN t).sub_const t).hasFDerivAt)
  exact(eE (b.comp t c) (cE fun r:Y=>by
   change dR (f t*·) 1 ((r*1:Y)•v)=r•dR (f t*·) 1 v
   rw[aY r]
   exact aS (dR (f t*·) 1) r v)).congr_of_eventuallyEq (oF fun s=>by dsimp;rw[<-d,dE])) (lQ v).2 (e.trans (lQ v).1.symm)
lemma lM [a3 G] (v:E m) (t:Y):lC G v t=lC G (t•v) 1:=by
 simpa using k2 (cz (t₀:=0) (mW (t•v)) (fun r=>eE ((lQ v).2.comp_mul t r) (cE fun q:Y=>D (q•·) (aS (dR (lC G v (r*t)*·) 1) t v).symm)) (lQ _).2 (by simp[(lQ v).1,(lQ (t•v)).1])) 1
lemma lA [a3 G] (v:E m) (s t:Y):lC G v (s+t)=lC G v s*lC G v t:=by
 simpa[d5] using k2 (cz (t₀:=0) (mW v) ((lQ v).2.comp_add s) (fun r=>eE ((bX (dM _ _)).comp r ((lQ v).2 r)) (cE (mV v (lC G v s) (lC G v r)))) (by simp[(lQ v).1])) t
lemma m1 {a:Type} [b9 a] [cb Y a]:∀{f g:a->G}{x:a}{A b:a→L[Y]E m},hD 𝓘(Y,a) (R m) f x
 A->hD 𝓘(Y,a) (R m) g x b->f x=1->g x=1->hD 𝓘(Y,a) (R m) (fun z=>f z*g z) x (A+b):=fun{f g x A b} d1
 d2 d c=>
 have u:=eD (bU (contMDiff_mul (R m) ∞) (x:=((1:G),1))) tN;have p:(f x,g x)=(1,1):=Prod.ext d c
 (eE ((p.symm▸bX u).comp x (d1.prodMk d2))) (cE fun v=>by
  dsimp;rw[p];refine(mfderiv_prod_eq_add_apply u (v:=(A v,b v))).trans ?_
  rw[show(·*(1:G))=id from d6 aY,show((1:G)*·)=id from d6 k5,eb (I:=R m)];rfl)
def lD (g:G):f6 m:=dR (fun x=>g*x*g⁻¹) 1
omit [LieGroup (𝓡 m) ∞ G] in
lemma d1:lD (m:=m) (1:G) = .id Y (E m):=by
 unfold lD dR;rw[show(fun x=>_*x*_)=id from d6 (by simp),eb];rfl
lemma sD:cI (R m) 𝓘(Y,f6 m) ∞ (lD (m:=m) (G:=G)):=fun g=>
 have p:cI ((R m).prod (R m)) (R m) ∞ (Prod.fst:G×G->G):=cO;have c:=mS (E m) (1:G)
 (ContMDiffAt.mfderiv (I:=R m) (I':=R m) (fun a x:G=>a*x*a⁻¹) (fun _=>1) (bU ((p.mul cR).mul p.inv)) contMDiffAt_const (by simp)).congr_of_eventuallyEq
  (oF fun a=>cE fun v=>((cF (inTangentCoordinates_eq (I:=R m) (I':=R m) (fun _:G=>1) (fun b=>b*1* b⁻¹) lD (x₀:=g) c (by simp[c])) v).trans (by
    dsimp
    simp only[aY,aW,tangentCoordChange_self (I:=R m) (x:=(1:G)) (z:=(1:G)) (by simp[c])])).symm)
lemma dP (g h:G):lD (m:=m) (g*h)=(lD g).comp (lD h):=by
 have c:=cB (1:G) (show fA (R m) (R m) _ (h*1*h⁻¹) by
  rw[aY,aW];exact dJ (m:=m) g) (dJ (m:=m) h)
 rwa[show(fun x=>g*x*g⁻¹)∘(fun x=>h*x*h⁻¹)=fun x=>g*h*x*(g*h)⁻¹ from d6 fun _=>by simp[dg],aY,aW]
  at c
variable [CompactSpace G] (G)
lemma xI:∃a:E m≃L[Y]E m,∀(g:G)(u v:E m),f0 (a (lD g u)) (a (lD g v))=f0 (a u) (a v):=by
 let d:=Fin m->Y;have:=tG m G;let _:=borel G;have _:BorelSpace G:=⟨rfl⟩;let μ:=Measure.haarMeasure (⟨⟨Set.univ,g9⟩,by simp⟩:PositiveCompacts G);have _:IsFiniteMeasure μ:=⟨Measure.haarMeasure_self.trans_lt ENNReal.one_lt_top⟩;let f (u v:E m) (g:G):Y:=f0 (lD g⁻¹ u) (lD g⁻¹ v)
 have p (u v):Continuous (f u v):=
  have c (w):=((apply Y (E m) w).continuous.comp (bG (sD (m:=m)))).comp continuous_inv
  (c u).inner (c v)
 have k (u v):=(p u v).integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)
 let q:InnerProductSpace.Core Y d:=⟨⟨⟨fun u v=>∫g,f (f4 u) (f4 v) g∂μ⟩,fun _ _=>by
  simp[f,rK],
   fun _=>integral_nonneg fun _=>real_inner_self_nonneg,fun _ _ _=>by
    simpa[f,toLp_add,c4] using integral_add (k _ _) (k _ _),
   fun _ _ r=>by simpa[f,toLp_smul,rL] using integral_const_mul r _⟩,fun u A=>by_contra fun s=>(isOpen_Ioi.preimage (p _ _)).measure_ne_zero μ ⟨1,by
    simpa[f,d1] using a5.mpr fun h=>s (D ofLp h)⟩ (d7 (fun _ (h:0<_)=>h.ne') ((integral_eq_zero_iff_of_nonneg_ae (oF fun _=>real_inner_self_nonneg) (k _ _)).mp A))⟩
 let e:=q.toNormedAddCommGroup;let n:=e.toSeminormedAddCommGroup;let j:@InnerProductSpace Y d _ n:=.ofCore q.toCore;let b:=(@sB Y _ d e j _).reindex (finCongr (finrank_fin_fun Y));let l:=WithLp.linearEquiv 2 Y d;let a:=(l.trans ((@OrthonormalBasis.toBasis _ Y _ d e j _ b).equivFun.trans l.symm)).toContinuousLinearEquiv
 have t (x y):f0 (a x) (a y)=∫g,f x y g∂μ:=by
  have o (z):b.repr z.ofLp=a z:=by ext i;exact b.coe_toBasis_repr_apply z.ofLp i
  rw[<-o x,<-o y];exact @bO Y d _ n j (E m) _ _ b.repr x.ofLp y.ofLp
 refine⟨a,fun h u v=>?_⟩
 simpa[t,show f (lD h u) (lD h v)=fun g=>f u v (h⁻¹*g) from d6 fun _=>by simp[f,mul_inv_rev,dP]]
  using integral_mul_left_eq_self (f u v) h⁻¹
def hI:E m≃L[Y]E m:=(xI G).choose
abbrev hJ:=(hI (m:=m) G).symm
abbrev jK:f6 m:=hJ (m:=m) G
variable {G}
def aL (g:G):f6 m:=(hI (m:=m) G:f6 m).comp ((lD g).comp (jK G))
lemma aM (g h:G):aL (m:=m) (g*h)=(aL g).comp (aL h):=cE fun v=>D (hI G) ((cF (dP g h) (hJ G v)).trans (D (lD g) ((hI G).symm_apply_apply _).symm))
def C (g:G):f7 m:=
 have c (a b) (e:a*b=1):(g1 (aL a)).comp (g1 (aL b)) = .id:=lE fun v=>g3 (cF (aM a b) v) (by simp[e,aL,d1])
 ⟨.ofLinearMap (g1 (aL g)) (g1 (aL g⁻¹)) (c g g⁻¹ (aW g)) (c g⁻¹ g (inv_mul_cancel g)),fun v=>(sq_eq_sq₀ (dU _) (dU _)).mp (by
   simpa[aL,hI,hJ,ah] using(xI G).choose_spec g (hJ G v) (hJ G v))⟩
lemma a1:C (m:=m) (1:G) = .refl _ _:=iE fun _=>by simp[C,aL,d1]
lemma am (g h:G):C (m:=m) (g*h)=(C h).trans (C g):=iE fun v=>cF (aM g h) v
lemma gI (g:G) (v:E m):C g (C g⁻¹ v)=v:=by simpa[a1] using(cF (am g g⁻¹) v).symm
lemma ac (v:E m):Continuous fun g:G=>C g v:=(apply Y (E m) v).continuous.comp (bG (contMDiff_const.clm_comp ((sD (m:=m)).clm_comp ag)))
variable (G) in
def Q:E m→L[Y]f6 m:=(mfderiv (R m) 𝓘(Y,f6 m) (aL (m:=m) (G:=G)) 1).comp (jK G)
variable [T2Space G]
variable (G) in
def B (v:E m):G:=lC G (hJ G v) 1
lemma W:B G (0:E m)=1:=by simpa[B,lM (G:=G) 0 0] using(lQ (G:=G) (0:E m)).1
lemma ea (v:E m) (s t:Y):B G ((s+t)•v)=B G (s•v)*B G (t•v):=by simp only[B,aS,<-lM,lA]
lemma en (v:E m):B G (-v)=(B G v)⁻¹:=(inv_eq_of_mul_eq_one_right (by
 simpa[W] using(ea (G:=G) v 1 (-1)).symm)).symm
lemma em (w:E m):cI f5 (R m) ∞ (fun t:Y=>B G (t•w)):=by
 let v:=(hJ G) w;let a:=lC G v;have⟨i,l⟩:=lQ (G:=G) v;let e:=aE (E m) (1:G);have b:=mS (E m) (1:G);have n:=(eH e) b;let f (y z):=e (e.symm y*z);let g (y):=dR (f y) 1 v
 have A:ck Y ∞ g (e 1):=(apply Y (E m) v).contDiff.contDiffAt.comp (e 1)
  ((ContMDiffAt.mfderiv (I:=R m) (I':=R m) f (fun _=>1) ((cM (x:=1) (by simp[(eG e) b,b])).comp (e 1,1) (((cY n).comp (e 1,1) (bU (cO (I:=R m)))).mul (bU cR))) contMDiffAt_const (by simp)).contDiffAt.congr_of_eventuallyEq (oF fun y=>cE fun u=> ((cF (inTangentCoordinates_eq (I:=R m) (I':=R m) (fun _:E m=>(1:G)) (f · (1:G)) (fun y=>dR (f y) 1) (x₀:=e 1) b ⟨⟩) u).trans (by
     have q:=tangentCoordChange_self (I:=R m) (x:=(1:G)) (z:=1) (v:=u) (by simp[b]);rw[tangentBundleCore_coordChange_model_space];exact D (dR (f y) 1) q)).symm))
 have c:=ed (l 0).continuousAt (oN (i.symm▸b:lC G v 0∈e.source));let d:=smulRightL Y Y (E m) (.id Y Y)
 have o {t} (h:a t∈e.source):HasFDerivAt (e∘a) (d (g (e (a t)))) t:=(bI ((bX (dT (I:=R m) (cA _ 1) h)).comp t (l t))).congr_fderiv
   (cE fun r:Y=>by
    change dR e (a t) (r•dR (a t*·) 1 v)=r•g (e (a t))
    have j:=cF (cB (1:G) (by simpa only[aY] using dT (I:=R m) (cA _ 1) h) (dM (a t) 1)).symm v;rw[aY]at j
    exact((dR e _).map_smul r _).trans (by dsimp[g,f];rw[(eG e) h];exact D (r•·) j))
 have p (k:Z):ck Y k (e∘a) 0:=by
  induction k with
  | zero=>exact contDiffAt_zero.mpr ⟨_,c,fun _ t=>(o t).continuousAt.continuousWithinAt⟩
  | succ k ih=>exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨d∘g∘e∘a,⟨_,c,fun _=>o⟩,(bT d.contDiff).comp 0 (ContDiffAt.comp 0 (g:=g) (f:=e∘a) ((i.symm▸A).of_le (WithTop.coe_le_coe.mpr le_top)) ih)⟩
 simpa only[B,aS,<-lM] using show cI f5 (R m) ∞ a from fun t=>((bU (contMDiff_mul_left (I:=R m) (G:=G))).comp t ((((cY n).comp_of_eq (contDiffAt_infty.mpr p).contMDiffAt (D e i)).congr_of_eventuallyEq (ew c fun _ s=>((eG e) s).symm)).comp_of_eq (bT (contDiff_id.sub contDiff_const)).contMDiffAt (d3 t))).congr_of_eventuallyEq (oF fun s=>by
  change _=a t*a (s-t);rw[<-lA,dE])
variable (G) in
lemma d0 (v:E m):hD f5 (R m) (fun s:Y=>B G (s•v)) 0 (uR (hJ G v)):=eE (bw ((lQ (hJ G v)).2 0) (oF fun _=>by simp[B,<-lM])) (cE fun r:Y=>by
   change r•mfderiv (R m) (R m) (lC G _ 0*·) 1 _=r•_
   rw[(lQ _).1,show((1:G)*·)=id from d6 k5,eb];rfl)
lemma ei {u v:E m} (h:∀ r:Y,B G (r•u)=B G (r•v)):u=v:=(hJ G).injective (g3 (aT Y _) ((cF (g3 (bB (d0 G u)) (bB (bw (d0 G v) (oF h)))) (1:Y)).trans (aT Y _)))
lemma gR:∀{N:b8 G},f8 N->∀{o:Type}[b9 o][cb Y o]{g:o->G}{H:o→L[Y]E m},g 0=1->hD 𝓘(Y,o) (R m) g 0 H->∀{x:Z->o}{u:o},ct x atTop (nhds 0)->(∀n,x n≠0)->(∀n,g (x n)∈N)->ct (fun n=>‖x n‖⁻¹•x n) atTop (nhds u)->∀(t:Y),B G (t•hI G (H u))∈N:=by
 rintro N hK o _ _ g H K gd x u S xn xK xu t
 have:=tG m G;let e:=aE (E m) (1:G);have F:=mS (E m) (1:G);let d:=e 1;have V:=(eG e) F;have Q:=cY ((eH e) F);let w:=hI G (H u);let b (s:Y):=B G (s•w);let M (q:Y×E m×E m):=b (-q.1)*e.symm q.2.2*b q.1*e.symm q.2.1;let v:=((0:Y),d,d);have m0:M v∈e.source:=by simp[M,v,b,d,W,V,e]
 have ms:ContMDiffAt 𝓘(Y,Y×E m×E m) (R m) ∞ M v:=(((bU ((em w).comp g7.neg.contMDiff)).mul (Q.comp v (bT (g8.comp g8)).contMDiffAt)).mul (bU ((em w).comp g7.contMDiff))).mul
   (Q.comp v (bT (g7.comp g8)).contMDiffAt)
 have⟨O,U9,hU,hl⟩:=(((cM m0).comp v ms).contDiffAt.of_le (m:=1) (by simp)).exists_lipschitzOnWith;have⟨r,hr,rb⟩:=Metric.mem_nhds_iff.mp (inter_mem hU (ed ms.continuousAt (oN m0)))
 have U {a:Y} {z y} (ha : |a| < r) (hz:dist z d<r) (hy:dist y d<r):=rb (a:=(a,z,y)) (mem_ball.mpr (max_lt (by simpa[v]) (max_lt hz hy)))
 let s (n):=‖x n‖;have C (n):0<s n:=norm_pos_iff.mpr (xn n);have T:=dx.mp S;let c (n):=b (-s n)*g (x n);let d1 (n):=dist (e (c n)) d;have g2:=bI (((show B G ((0:Y)•-w)*g 0=1 by simp[W,K]).symm▸ bX (dT (I:=R m) (cA _ 1) F)).comp (0,0) (m1 (x:=((0:Y),(0:o))) ((d0 G (-w)).comp (0,0) (bH hasFDerivAt_fst)) (gd.comp (0,0) (bH hasFDerivAt_snd)) (by simp[W]) K));let B9:Y×o→L[Y]E m:=(dR e 1).comp ((uR (-(hJ G w))).comp (.fst Y Y o)+H.comp (.snd Y Y o))
 have c0:ct (fun n=>(s n)⁻¹*d1 n) atTop (nhds 0):=(norm_zero (E:=E m)▸((h7 (0:E m)▸((by
  simpa[c,b,d,W,K,di,dh,Prod.norm_def,s,abs_of_pos (C _)] using
    (g2.isLittleO.comp_tendsto (T.prodMk_nhds S)).norm_right.tendsto_inv_smul_nhds_zero:ct _ _ (nhds (0:E m))).add ((show dR e 1 ((1:Y)•-(hJ G w)+H u)=0 by
      rw[aT,hJ,(hI G).symm_apply_apply,neg_add_cancel];exact h6 _)▸ (B9.continuous.tendsto (1,u)).comp (g6.prodMk_nhds xu)))).congr (f₂:=fun n=>(s n)⁻¹•(e (c n)-d)) fun n=>by
    dsimp only[h5,s,c,b,d];rw[dh,smul_sub,sub_add,sub_eq_self,a8]
    exact((D (fun z:G=>(s n)⁻¹•dR (aE (E m) z) z (s n•-(hJ G w)+H (x n))) (by
     simp[W,K]:B G ((0:Y)•-w)*g 0=1)).trans (B9.map_smul (s n)⁻¹ (s n,x n)).symm).trans
     (D B9 (Prod.ext (dC (C n).ne') rfl))).norm).congr fun n=>by
   rw[norm_smul,Real.norm_of_nonneg (by positivity),<-dist_eq_norm]
 have c1:ct c atTop (nhds 1):=aY (1:G)▸(((D (B G) (aU Y w)).trans W:b 0=1)▸((bG (em w)).tendsto 0).comp (k1 (G:=Y)▸T.neg)).mul (K▸gd.continuousAt.tendsto.comp S)
 have⟨N9,hN⟩:=exists_nat_gt (|t| / r);have np:(0:Y)<N9+1:=by positivity
 let q:=|t| / (N9+1);have qr:q<r:=by rw[div_lt_iff₀ np,mul_comm,<-div_lt_iff₀ hr];linarith
 let k (n):=⌊q/s n⌋₊;let h (n) (j:Z):=b (-((j:Y)*s n))*g (x n)^j;have X (n):(k n:Y)*s n≤q:=(le_div_iff₀ (C n)).mp (Nat.floor_le (by positivity));let P (n):=(O:Y)*q*((s n)⁻¹*d1 n);have d2:=mul_zero ((O:Y)*q)▸c0.const_mul _
 have ev:∀ᶠ n in atTop,h n (k n)∈e.source∧dist (e (h n (k n))) d≤P n:=by
  filter_upwards [c1 (oN F),c1 (ed (e.continuousOn.continuousAt (oN F)) (ball_mem_nhds d hr)),d2 (bY isOpen_Iio hr)] with n cs cr dr
  have mj {j} (hj:j≤k n):(O:Y)*j*d1 n≤P n:=by
   dsimp[P];rw[<-dg,<-div_eq_mul_inv,mul_div_assoc];gcongr;exact(Nat.cast_le.mpr hj).trans ((le_div_iff₀ (C n)).mpr (X n))
  have nd (j) (hj:j≤k n):h n j∈e.source∧dist (e (h n j)) d≤O*j*d1 n:=by
   induction j with
   | zero=>rw[show h n 0=1 by simp[h,b,W]];exact⟨F,by simp[d]⟩
   | succ j ih=>
    have j1:=Nat.le_of_succ_le hj;have⟨hs,hn⟩:=ih j1;have d':=(hn.trans (mj j1)).trans_lt dr;let A:=e (h n j)
    have aj : |(j:Y)*s n| < r:=(abs_of_nonneg (by positivity)).trans_lt
     (((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j1) (C n).le).trans (X n)).trans_lt qr)
    have eq:h n (j+1)=M (j*s n,A,e (c n)):=by
     dsimp only[M,A];rw[(eG e) cs,(eG e) hs];simp only[h,c,b,pow_succ',Nat.cast_succ,add_mul,k5,d5 ((j:Y)*s n),ea,dh,en];group
    have mv:=hl.dist_le_mul _ (U aj d' cr).1 _ (U aj d' (by rwa[dist_self])).1;simp only[h5,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]at mv
    rw[show e (M (j*s n,A,d))=A by
     dsimp only[M,A];rw[V,(eG e) hs];simp[b,en]]at mv
    exact⟨eq▸(U aj d' cr).2,by
     have:=dist_triangle (e (h n (j+1))) A d;rw[eq,Nat.cast_succ]at *;linarith⟩
  exact(nd _ le_rfl).imp_right fun h=>h.trans (mj le_rfl)
 have bq:b q∈N:=hK.mem_of_tendsto ((aY (b q)▸(((bG (em w)).tendsto q).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le' (sub_zero q▸g6.sub T) g6 (oF fun n=>by
    linarith [(div_lt_iff₀ (C n)).mp (Nat.lt_floor_add_one (q/s n))]) (oF X))).mul ((V▸Q.continuousAt.tendsto.comp (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (oF fun _=>dist_nonneg) (ev.mono fun _ p=>p.2) d2))).congr' (ev.mono fun _ p=>(eG e) p.1))).congr fun _=>by simp[h,b,<-dg,en]) (oF fun n=>pow_mem (xK n) (k n))
 have pw (j:Z):b (j*q)=b q^j:=by
  induction j with|zero=>simp[b,W]|succ j i=>simp[pow_succ,<-i,b,add_mul,ea]
 have hm:b |t|∈N:=by simpa[q,dD _ np.ne',<-pw] using pow_mem bq (N9+1)
 rcases le_total 0 t with l|l
 · rwa[abs_of_nonneg l]at hm
 · simpa[b,abs_of_nonpos l,dh,en] using bf hm
lemma gJ (g:G) (v:E m):g*B G v*g⁻¹=B G (C g v):=by
 simpa[B] using k2 (hU (f:=fun t=>g*B G (t•v)*g⁻¹) (fun s t=>by simp[ea,dg]) (eE ((bX (show fA (R m) (R m) _ (B G ((0:Y)•v)) by rw[aU,W];exact dJ (m:=m) g)).comp 0 (d0 G v)) (cE fun r:Y=>by
   change dR _ (B G ((0:Y)•v)) (r•_)=r•_;rw[aU,W]
   exact(aS (lD g) r _).trans (D (r•·) ((hI G).symm_apply_apply _).symm)))) 1
lemma dZ (u v:E m):co (fun s:Y=>C (B G (s•u)) v) (Q G u v) 0:=
 have a:fA (R m) 𝓘(Y,f6 m) (aL (m:=m)) (B G ((0:Y)•u)):=by
  rw[aU,W];exact eD (bU (contMDiff_const.clm_comp ((sD (m:=m)).clm_comp ag))) tN
 show co ((apply Y (E m) v)∘aL (m:=m)∘fun s=>B G (s•u)) _ 0 from bz (((bJ (apply Y (E m) v)).comp (0:Y) (bI ((bX a).comp 0 (d0 G u)))).hasDerivAt) (by
   change apply Y (E m) v (mfderiv (R m) 𝓘(Y,f6 m) (aL (m:=m)) (B G ((0:Y)•u)) ((1:Y)•hJ G u))=_
   rw[aU,W,aT];rfl)
lemma dd (u v:E m) (t:Y):co (fun s:Y=>C (B G (s•u)) v) (C (B G (t•u)) (Q G u v)) t:=bx
 (bz ((bJ (aL (B G (t•u)))).comp_hasDerivAt t (HasDerivAt.scomp (h:=(· - t)) t ((d3 t).symm▸dZ u v) ((dN t).sub_const t))) (by rw[aT];rfl)) (oF fun s=>by
   change aL _ v=aL _ (aL (B G ((s-t)•u)) v);rw[<-a9,<-aM,<-ea,dE])
lemma af (u:E m):Q G u u=0:=(dZ u u).unique (bx (dL (0:Y) u) (oF fun _=>(ei fun _=>by
  rw[<-aS,<-gJ,eq_mul_inv_iff_mul_eq,<-ea,<-ea,d5]).symm))
lemma ak (u v:E m):Q G u v = -Q G v u:=dG (by simpa[af] using af (G:=G) (u+v))
lemma aa (g:G) (u v:E m):C g (Q G u v)=Q G (C g u) (C g v):=((bJ (aL g)).comp_hasDerivAt 0 (dZ u v)).unique
  (bx (dZ (C g u) (C g v)) (oF fun s=>by
   change aL g (aL _ v)=aL _ (aL g v)
   simp only[<-aS,<-gJ,<-a9,<-aM,inv_mul_cancel_right]))
lemma aj (u v w:E m):Q G u (Q G v w)=Q G (Q G u v) w+Q G v (Q G u w):=by
 let a:=B G ((0:Y)•u);simpa[a,d5,W,a1] using(dZ u (Q G v w)).unique
  (bx (((Q G).isBoundedBilinearMap.hasFDerivAt (C a v,C a w)).comp_hasDerivAt 0 ((dZ u v).prodMk (dZ u w))) (oF fun s=>aa (B G (s•u)) v w))
lemma au (u v w:E m):inner Y (Q G u v) w = -inner Y v (Q G u w):=by
 have h:=((dZ (G:=G) u v).inner Y (dZ u w)).unique
  (bx (dL (0:Y) _) (oF fun s=>bO (C (B G (s•u))) v w))
 simp[W,a1]at h;linarith
lemma kG {u v:E m} (h:Q G u v=0) (s:Y):C (B G (s•u)) v=v:=(k0 (f:=fun q=>C (B G (q• u)) v) (fun q=>by simpa[h] using dd (G:=G) u v q) s).trans
  (by simp[W,a1]:C (B G ((0:Y)•u)) v=v)
lemma az (u v:E m):Q G u v=0↔∀s t:Y,B G (s•u)*B G (t•v)=B G (t•v)*B G (s•u):=⟨fun h s _=>eq_mul_of_mul_inv_eq (by rw[gJ,aS,kG h s]),fun c=>(dZ u v).unique (bx (dL (0:Y) v) (oF fun s=>(ei fun t=>by
   rw[<-aS,<-gJ,c s t,k6]).symm))⟩
lemma d2 (u v:E m):hD f5 (R m) (fun r:Y=>B G (r•u)*B G (r•v)) 0 (uR (hJ G (u+v))):=eE
 (m1 (d0 G u) (d0 G v) (by simp[W]) (by simp[W])) (cE fun r=>by
   change r•hJ G u+r•hJ G v=r•_;rw[aZ,h9])
lemma eA {u v:E m} (h:Q G u v=0):B G (u+v)=B G u*B G v:=by
 simpa[B] using(k2 (hU (fun s t=>by
  simp only[ea,dg];exact D (_*·) (by rw[<-dg,(az u v).mp h t s,dg])) (d2 u v)) 1).symm
variable (G)
def cP:∀{d},(Fin d->E m)->E d->G
 | 0,_,_=>1
 | _+1,b,x=>B G (x.ofLp 0•b 0)*cP (b∘Fin.succ) (f4 (x.ofLp∘Fin.succ))
lemma cQ {d} (b:Fin d->E m):cP G b 0=1∧cI (R d) (R m) ∞ (cP G b)∧hD (R d) (R m) (cP G b) 0
  ((jK G).comp (∑i,g0 (proj i) (b i)))∧
 (∀{f:b8 G},(∀i (t:Y),B G (t•b i)∈f)->∀x,cP G b x∈f)∧((∀i j,Q G (b i) (b j)=0)->∀x,cP G b x=B G (∑i,x.ofLp i•b i)):=by
 induction d with
 | zero=>exact⟨rfl,ag,eE (hasMFDerivAt_const (I:=R 0) (1:G) 0) (cE fun x=>by
  change 0=jK G (∑i:Fin 0,x.ofLp i•b i);simp),fun _ _=>one_mem _,fun _ _=>by simp[cP,W]⟩
 | succ d ih=>
  let a:E (d+1)→L[Y]Y:=proj 0
  let pr:E (d+1)→L[Y]E d:=bt
   ⟨⟨fun x=>f4 (x.ofLp∘Fin.succ),fun _ _=>rfl⟩,fun _ _=>rfl⟩
  have⟨e,g,l,h,k⟩:=ih (b∘Fin.succ)
  exact⟨by simp[cP,W,e],
   ((em (b 0)).comp a.contDiff.contMDiff).mul (g.comp pr.contDiff.contMDiff),eE (m1 ((d0 G (b 0)).comp 0 (bH (bJ a))) (ay 0 l (bH (bJ pr))) (by simp[W]) e) (cE fun x=>by
     change a x•(hJ G) (b 0)+(hJ G) ((∑i,g0 (proj i) (b i.succ)) (pr x))=(hJ G) ((∑i,g0 (proj i) (b i)) x)
     rw[<-(hJ G).map_smul,<-aZ,b3,b3,Fin.sum_univ_succ];rfl),
   fun hb _=>bd (hb 0 _) (h (fun i=>hb i.succ) _),fun c x=>by
    change B G _*cP G _ _=_;rw[Fin.sum_univ_succ,eA (by simp[map_sum,c]),k fun i j=>c i.succ j.succ]
    rfl⟩
variable {G}
variable (m) in
def sA (a:b8 G) (b:f8 a):S m:=⟨⟨⟨{v|∀t:Y,B G (t•v)∈a},fun{u v} hu hv t=>by
  have p (n:Z):(0:Y)<((n:Y)+1)⁻¹:=by positivity
  have q:=gR b (g:=fun r=>B G (r•u)*B G (r•v)) (by simp[W]) (d2 u v) tZ
   (fun n=>(p n).ne') (fun _=>bd (hu _) (hv _)) (u:=1) (g6.congr fun n=>by
    rw[smul_eq_mul,Real.norm_of_nonneg (p n).le,dC (p n).ne']) t
  change B G (t•hI G ((1:Y)•_))∈a at q
  simpa[h9] using q⟩,fun _=>by simp[W,one_mem _]⟩,fun _ _ h _=>by rw[aQ];exact h _⟩
lemma sG {a:b8 G} {c:f8 a} {g} (b:g∈a) {v} (d:v∈sA m a c):C g v∈sA m
 a c:=by
 intro t;rw[<-aS,<-gJ];exact bd (bd b (d t)) (bf b)
lemma aP {a:S m} {u v} (h:∀ s:Y,C (B G (s•u)) v∈a):Q G u v∈
 a:=a.closed_of_finiteDimensional.mem_of_tendsto ((dZ u v).tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨tZ,oF fun n:Z=>show((n:Y)+1)⁻¹≠0 by positivity⟩))
  (oF fun _=>X _ _ (er (h _) (h 0)))
lemma oS {d} {a:S m} (b:oB (Fin d) Y a) (x):(∑i,g0 (proj i) (b i).1) x=(b.repr.symm x).1:=by
 simpa only[b3,smulRight_apply,PiLp.proj_apply,coe_sum,dw,LinearIsometryEquiv.apply_symm_apply]
  using cS (b.sum_repr (b.repr.symm x))
lemma sO (k:S m) {a b} (g:oB (Fin a) Y kᗮ) (d:oB (Fin b) Y k) :
 let f (p:E a×E b):=cP G (fun i=>(g i).1) p.1*cP G (fun j=>(d j).1) p.2
 ∃U9,ci U9∧0∈U9∧∀V9,ci V9->V9⊆U9->ci (f '' V9):=by
 intro f;have⟨u,K,H,_⟩:=cQ G fun i=>(g i).1;have⟨t,s2,C,_⟩:=cQ G fun j=>(d j).1
 have B:=(K.comp (g7 (E:=E a) (F:=E b)).contMDiff).mul
  (s2.comp g8.contMDiff)
 have l:f 0=1:=by simp[f,u,t]
 let n:=(kᗮ.subtype.comp g.repr.symm.toLinearMap).coprod (k.subtype.comp d.repr.symm.toLinearMap)
 have A:cu n:=(injective_iff_map_eq_zero n).mpr fun⟨x,y⟩ h=>by
  let r:=g.repr.symm x;let v:=d.repr.symm y;have z:=oZ ((dG h:r.1 = -v.1).symm▸eu v.2) r.2
  exact Prod.ext (g.repr.symm.map_eq_zero_iff.mp (sX z)) (d.repr.symm.map_eq_zero_iff.mp (sX (by
   simpa[n,r,z] using h)))
 let c:=aE (E m) (1:G);have s:=mS (E m) (1:G);let M:E m≃ₗ[Y]E m:=cH (cA _ 1) s
 let L:(E a×E b)≃L[Y]E m:=(LinearEquiv.ofBijective n ⟨A,(dK (by
   simpa[aw g.toBasis,aw d.toBasis,d5] using k.finrank_add_finrank_orthogonal)).mp A⟩).toContinuousLinearEquiv.trans
  ((hJ G).trans M.toContinuousLinearEquiv)
 have N:HasFDerivAt (c∘f) (L:_→L[Y]_) 0:=(bI ((bX (show fA (R m) (R m) c (f 0) by
  rw[l]
  exact dT (I:=R m) (cA _ 1) s)).comp (0,0) (m1 (H.comp (0,0) (bH hasFDerivAt_fst)) (C.comp (0,0) (bH hasFDerivAt_snd)) u t))).congr_fderiv (cE fun q=>by
    change dR c (f 0) (jK G _+jK G _)=_;rw[l]
    exact D (dR c 1) (g3 (aZ (jK G) _ _) (D (jK G) (congrArg₂ (·+·) (oS g q.1) (oS d q.2)))))
 have w:=((cM (x:=1) (l.symm▸s)).comp 0 (bU B)).contDiffAt.hasStrictFDerivAt' N tN;let o:=w.toOpenPartialHomeomorph (c∘f);refine⟨o.source∩f ⁻¹'c.source,(eK o).inter ((eK c).preimage (bG B)),⟨w.mem_toOpenPartialHomeomorph_source,by simp[l,c]⟩,fun V9 vo vu=> (Set.ext fun _=>⟨fun⟨p,hp,e⟩=>⟨e▸(vu hp).2,p,hp,D c e⟩,fun⟨gs,p,hp,e⟩=>⟨p,hp,c.injOn (vu hp).2 gs e⟩⟩:f '' V9=c.source∩c ⁻¹'(o '' V9))▸c.continuousOn.isOpen_inter_preimage (eK c) (o.isOpen_image_of_subset_source vo fun _ p=>(vu p).1)⟩
variable (G) in
def cn (a:S m):b8 G:=.closure (B G '' (a:Set (E m)))
lemma eC {a:S m} {v} (h:v∈a):B G v∈cn G a:=Subgroup.subset_closure ⟨v,h,rfl⟩
lemma kL {a:b8 G} (l:f8 a) {z:S m} (e:sA m a l=z) {b} (o:oB (Fin b) Y z):cn G z≤a∧∃W9,ci W9∧(1:G)∈W9∧
  ∀g∈W9∩a,∃y:E b,‖y‖<1∧g=cP G (fun j=>(o j).1) y:=by
 subst e;let A:=sA m a l;let c:=sB Y Aᗮ;let k (i):=(c i).1
 have⟨d,T,W⟩:∃d>0,∀x,x≠0->‖x‖<d->cP G k x∉a:=by_contra fun h=>by
  choose x ne C F using fun n:Z=>(by_contra fun q=>h ⟨((n:Y)+1)⁻¹,by positivity,
   fun y p r s=>q ⟨y,p,r,s⟩⟩:∃y,y≠0∧‖y‖<((n:Y)+1)⁻¹∧cP G k y∈a)
  have⟨u,O,f,Q,K⟩:=(isCompact_sphere (0:E _) 1).tendsto_subseq
   (x:=fun n=>‖x n‖⁻¹•x n) fun n=>mem_sphere_zero_iff_norm.mpr (by simp[norm_smul,ne n])
  have⟨U,_,V,_⟩:=cQ G k;let y:=c.repr.symm u
  exact one_ne_zero (by rw[<-mem_sphere_zero_iff_norm.mp O,<-c.repr.symm.norm_map u,coe_norm,oZ (show y.1∈A from fun t=>by
    rw[<-(hI G).apply_symm_apply y.1,<-oS c u]
    exact gR l U V ((dx.mpr (squeeze_zero (fun _=>dU _) (fun n=>(C n).le) tZ)).comp Q.tendsto_atTop)
     (fun n=>ne (f n)) (fun n=>F (f n)) K t) y.2,norm_zero])
 have⟨U9,H,L,M⟩:=sO (G:=G) A c o;refine⟨(aI a).mpr fun _ ⟨w,v,e⟩=>e▸aT Y w▸v 1,_,M _ (H.inter (isOpen_ball.prod isOpen_ball)) inter_subset_left,⟨(0,0),⟨L,a2 T,a2 zero_lt_one⟩,by simp[(cQ G _).1]⟩,?_⟩
 rintro _ ⟨⟨⟨x,y⟩,⟨_,D,B⟩,rfl⟩,N⟩
 rw[show x=0 from by_contra fun P=>W x P (by simpa using D) (by simpa using bd N (bf ((cQ G _).2.2.2.1 (fun j=>(o j).2) y)))];exact⟨y,by simpa using B,by simp[(cQ G _).1]⟩
lemma oH:∀{A:Type}[b5 A][Group A][IsTopologicalGroup A](b:b8 A) {c:Set A},ci c->(1:A)∈
 c->c⊆b->ci (b:Set A)∧f8 b:=by
 rintro A _ _ _ b c g w1 d
 exact have f (a:A):(a*·) '' c∈nhds a:=(by simpa using bY (isOpenMap_mul_left a _ g) ⟨1,w1,rfl⟩)
 ⟨a4.mpr fun a h=>h8 (f a) fun _ ⟨_,z,e⟩=>e▸bd h (d z),isOpen_compl_iff.mp (a4.mpr fun a (h:a∉b)=>h8 (f a) fun _ ⟨_,z,e⟩ (q:_∈b)=>h (by simpa[<-e] using bd q (bf (d z))))⟩
lemma cN {a:b8 G} (b:f8 a):f8 (cn G (sA m a b))∧cn G (sA m a b)≤a∧
  ∃c,ci c∧(1:G)∈c∧c∩a⊆cn G (sA m a b):=by
 have:=tG m G;let i:=sB Y (sA m a b);have⟨le,c,d,w1,k⟩:=kL (m:=m) b rfl i
 have f:c∩a⊆cn G _:=fun _ h=>let⟨_,_,e⟩:=k _ h
  e▸(cQ G _).2.2.2.1 (fun j t=>eC (X _ t (i j).2)) _
 exact⟨show IsClosed _ from(Set.ext fun g=>⟨fun h=>⟨⟨g,le h⟩,h,rfl⟩,fun⟨_,h,e⟩=>e▸h⟩: _=vS '' _)▸ b.isClosedEmbedding_subtypeVal.isClosedMap _ (oH ((cn G _).subgroupOf a) (d.preimage cU) w1 fun z h=>f ⟨h,z.2⟩).2,le,c,d,w1,f⟩
omit [LieGroup (𝓡 m) ∞ G] [CompactSpace G] [T2Space G] in
lemma xP [IsManifold (R m) ∞ G] [cc G] {n} (M:CM n) [ce G (eB M)] [b7 (R m) (R n) ∞ G (eB M)] (g:G) (x:(eB M)):o9 n (sE m g x) (M.orient x)=M.orient (g•x):=by
 let l:=M.orient;revert g
 exact pC ((show ∀z,x=z->∀f:bP (R n) x≃ₗ[Y]bP (R n) z,(∀v,(f v:E n)=v)->o9 n f (l x)=l z by
    rintro _ rfl f hf;simp[show f = .refl _ _ from aB hf]) _ (aT G x).symm (sE m (1:G) x) fun v=>by
   change mfderiv (R n) (R n) ((1:G)•·) x v=v
   rw[show((1:G)•·:eB M->_)=id from d6 (aT G),eb];rfl) fun a=>by
  have⟨e,s,_,_,K,Ue,o,X⟩:=bK M x;have h:=Ue K;have⟨c,t,H,U,j,u,q,W⟩:=bK M (a•x);let k:=aE (E m) a;have ak:=mS (E m) a;let r (p:E m×E n):=c (k.symm p.1•e.symm p.2);let i:=(k a,e x);have T:ck Y ∞ r i:=((cD (cJ t) (by simp[i,(eG k) ak,(eG e) h,u j])).comp (I:=𝓘(Y,E m×E n)) i (((cY ((eH k) ak)).comp i (bT g7).contMDiffAt).smul ((cG (cJ s) ((eH e) h)).comp i (bT g8).contMDiffAt))).contDiffAt;let Q:=(compL Y (E n) (E m×E n) (E n)).flip (.inr Y _ _);let L {b:G} (d:b•x∈H):=(cH s h).symm.trans ((sE m b x).trans (cH t (u d)))
  have B {b} (F:b∈k.source) (d:b•x∈H) (fd:ck Y (1:Z) r (k b,e x)):(b4 (L d)).det=(Q (fderiv Y r (k b,e x))).det:=by
   have S:=cC (I:=R n) s ((eH e) h)
   have P:=cB (e x) (g:=c)
    (by rw[h5,(eG e) h];exact dT t (u d)) ((dA m n b _).comp (e x) S)
   rw[cB (e x) (dA m n b _) S]at P
   have w:=g3 P ((mfderiv_eq_fderiv.trans (D (fderiv Y · (e x)) (d6 fun _=>by
    simp[r,(eG k) F]))).trans ((fd.differentiableAt one_ne_zero).hasFDerivAt.comp (e x) (hasFDerivAt_prodMk_right (k b) (e x))).fderiv)
   dsimp[h5]at w;rw[(eG e) h]at w;exact D (LinearMap.det∘eh) w
  have N:=(k.continuousOn.continuousAt (oN ak)).prodMk (te (y:=e x))
  have O {b} (d:b•x∈H):(o9 n (sE m b x) (l x)=l (b•x))↔o9 n (L d) o=q:=by
   let C:=cH t (u d);rw[<-(o9 n C).injective.eq_iff,<-oT,W _ d C rfl,<-X x K (cH s h) rfl,<-oT]
   exact iff_of_eq (D (o9 n · (l x)=q) (aB fun _=>by simp[L,C]))
  have A:ck Y (1:Z) r i:=T.of_le (by simp)
  filter_upwards [oN ak,ed (bu (bG ((cL (I:=R m) (n:=∞)).smul (ag (I':=R n))))) (bY U j),ed N (A.eventually (by simp)),ed (((bu (continuous_det.comp Q.continuous)).comp ((T.fderiv_right (m:=∞) (by
    simp)).continuousAt.comp (x:=a) N)).mul te) (bY isOpen_Ioi (mul_self_pos.mpr (B ak j A▸(L j).isUnit_det'.ne_zero)))]
      with b F d fd V
  exact(O d).trans ((oG (B F d fd▸B ak j A▸V)).trans (O j).symm)
lemma hS {n} (M:CM n) [ce G (eB M)] [b7 (R m) (R n) ∞ G (eB M)] (ht:IsPretransitive G (eB M)) (x:(eB M)):∃(A:f8 (d9 G x)) (k:E m→L[Y]E n),
  let K9:=d9 G x;let e:=sA m K9 A
  (∀v,hD f5 (R n) (fun t:Y=>B G (t•v)•x) 0 (uR (k v)))∧(∀{g},g∈K9->(∀{v},v∈eᗮ->C g v∈eᗮ)∧∀v,dR (g•·) x (k v)=k (C g v))∧(∀v,k v=0↔v∈e)∧f3 eᗮ=n∧Bijective (fun w:eᗮ=>k w.1):=by
 have S:cI (R m) (R n) ∞ (·•x:G->eB M):=contMDiff_id.smul (ag (I':=R n))
 have A:f8 (d9 G x):=bh (bG S) cT;let e:=sA m _ A
 let f1:=mfderiv (R m) (R n) (·•x:G->_) 1;let k:E m→L[Y]E n:=f1.comp (jK G)
 have o (v):hD f5 (R n) (fun t:Y=>B G (t•v)•x) 0 (uR (k v)):=eE ((show hD (R m) (R n) (·•x) (B G ((0:Y)•v)) _ by
   rw[aU,W];exact bX (eD (bU S) tN)).comp (0:Y) (d0 G v)) (cE fun r:Y=>aS f1 r _)
 have V (v):k v=0↔v∈e:=⟨fun h0=>by
   let f (r:Y):=B G (r•v)•x;let c:=aE (E n) x;have F:f 0=x:=by simp[f,W]
   have fd (r):hD f5 (R n) f r 0:=by
    have P:hD (R n) (R n) (B G (r•v)•·) (f (r-r)) (dR (B G (r•v)•·) x):=by
     rw[d3,F];exact bX (dA m n (B G (r•v)) x)
    have Q:=ay (g:=f) (f:=(· - r)) r (by rw[d3];exact o v)
     (bH ((dN r).sub_const r).hasFDerivAt)
    exact(eE (P.comp r Q) (cE fun q:Y=>by
     change dR (B G (r•v)•·) x ((q*1:Y)•k v)=0;rw[h0,smul_zero]
     exact h6 _)).congr_of_eventuallyEq (oF fun _=>by simp only[f,h5];rw[<-aN,<-ea,dE])
   have⟨d,N,O⟩:=Metric.mem_nhds_iff.mp (ed (fd 0).continuousAt (oN (F.symm▸mS (E n) x:f 0∈ c.source)))
   have cd {r} (hr:r∈ball 0 d):HasFDerivAt (c∘f) (0:Y→L[Y]E n) r:=(bI ((bX (dT (I:=R n) (cA _ x) (O hr))).comp r (fd r))).congr_fderiv
     (comp_zero _)
   exact pC (pr:=(f ·=x)) F fun t=>ew (ball_mem_nhds t N) fun s hs=>by
    have T:s-t∈ball 0 d:=by simpa[dist_eq_norm] using hs
    have cf:(c∘f) (s-t)=(c∘f) 0:=(convex_ball 0 d).is_const_of_fderivWithin_eq_zero
     (fun _ r=>(cd r).differentiableAt.differentiableWithinAt) (fun _ r=>(cd r).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt r)) T (a2 N)
    rw[show f s=B G (t•v)•f (s-t) by simp[f,<-aN,<-ea],
     (c.injOn (O T) (O (a2 N)) cf).trans F],
  fun K=>g3 (aT Y _) (cF (g3 (bB (o v)) (bB (bw (hasMFDerivAt_const (I:=f5) (I':=R n) x 0) (oF K)))) (1:Y))⟩
 have H:cu fun w:eᗮ=>k w.1:=fun a b h=>sX (a8.mp (oZ ((V _).mp (by simp[h])) (er a.2 b.2)));let a:=f3 eᗮ;let fL:=(g1 k).comp eᗮ.subtype
 have fn:a=n:=dH
  (by simpa[a] using LinearMap.finrank_le_finrank_of_injective (f:=fL) H)
  (by_contra fun ne=>by
   have lt:a<n:=not_le.mp ne;have:=tG m G;let b1:=sB Y eᗮ;let b2:=sB Y e;have⟨U9,uo,u0,op⟩:=sO (G:=G) e b1 b2
   have⟨F9,hF⟩:=g9.elim_finite_subcover _
    (fun g:G=>isOpenMap_mul_left g _ (op U9 uo Subset.rfl)) fun g _=>mem_iUnion.mpr ⟨g,1,⟨(0,0),u0,by simp[(cQ G _).1]⟩,aY g⟩
   let pr:E n→L[Y]E a:=bt ⟨⟨fun z=>f4 fun i=>z.ofLp ⟨i.1,i.2.trans lt⟩,fun _ _=>rfl⟩,fun _ _=>rfl⟩;let p:=LinearMap.ker (g1 (proj (𝕜:=Y) (⟨a,lt⟩:Fin n)));let c:=aE (E n) x;let l (g:G) (z:E n):=g•cP G (fun i=>(b1 i).1) (pr z)•x;refine(eI c).measure_ne_zero Measure.addHaar ⟨c x,(eH c) (mS (E n) x)⟩ (d7 (t:=⋃g∈F9,(c∘l g) '' ((p:Set (E n))∩l g ⁻¹'c.source)) (fun q X=>?_) ((measure_biUnion_null_iff F9.countable_toSet).mpr fun g _=>?_))
   · have⟨h,he⟩:=ht.exists_smul_eq x (c.symm q)
     have⟨g,hg,_,⟨⟨u,y⟩,_,e1⟩,e2⟩:=aq.mp (hF (mem_univ h));let z:E n:=f4 fun j=>if hj:j.1<a then u.ofLp ⟨j.1,hj⟩ else 0
     have U:l g z=c.symm q:=by
      dsimp[l]at e1 e2⊢;rw[show pr z=u by ext i;exact dif_pos i.2,<-he,<-e2,<-e1,aN,aN,
       show cP G _ y•x=x from(cQ G _).2.2.2.1 (fun j=>(b2 j).2) y]
     exact aq.mpr ⟨g,hg,z,⟨by simp[p,z],show l g z∈_ from U.symm▸c.map_target X⟩,by
      simp[U,c.right_inv X]⟩
   · have sp:cI (R n) (R n) ∞ (l g):=(ag (I':=R m)).smul
      (((cQ G _).2.1.comp pr.contDiff.contMDiff).smul ag)
     exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun z ⟨_,hz⟩=>((dT (I:=R n) (cA _ x) hz).comp z (eD (bU sp) tN)).differentiableAt.differentiableWithinAt) (d7 inter_subset_left (Measure.addHaar_submodule _ p fun t=>by
      simpa[p] using(t.symm▸mem_top:single ⟨a,lt⟩ (1:Y)∈p))))
 exact⟨A,k,o,fun{g} hg=>⟨fun{v} K=>(ee e _).mpr fun u hu=>rK u _▸gI g u▸(bO (C g) (C g⁻¹ u) v).trans (dc (sG (bf hg) hu) K),fun v=>by
    have d1:hD (R n) (R n) (g•·) (B G ((0:Y)•v)•x) (dR (g•·) x):=by
     rw[aU,W,aT];exact bX (dA m n g x)
    exact(D (dR (g•·) x) (aT Y _)).symm.trans ((cF ((g3 (bB (o (C g v))) (bB (bw (d1.comp 0 (o v)) (oF fun _=>by
      dsimp[h5]
      rw[<-aS,<-gJ,aN,aN,bc.mpr hg.symm])))).symm) (1:Y)).trans (aT Y _))⟩,V,fn,H,(dK (f:=fL) (by simpa using fn)).mp H⟩
variable (G)
def Ab (A:S m):=∀u∈A,∀v∈A,Q G u v=0
def Mx (A:S m):=∀v,(∀u∈A,Q G u v=0)->v∈A
omit [T2Space G] in
lemma mA (a:S m):∃A≤a,Ab G A∧∀B9≤a,Ab G B9->f3 B9≤f3 A:=by
 classical
 have⟨A,as,c,b⟩:=Nat.findGreatest_spec (P:=fun d=>∃A≤a,Ab G A∧f3 A=d)
  m.zero_le ⟨⊥,bot_le,fun _ h _ _=>by simp[(mem_bot Y).mp h],finrank_bot Y _⟩
 exact⟨A,as,c,fun B9 bs bb=>b▸Nat.le_findGreatest (by simpa using B9.finrank_le) ⟨B9,bs,bb,rfl⟩⟩
variable {G}
lemma nS {A:S m} {g:G} (h:∀ u∈A,C g⁻¹ u∈A):g∈f9 (cn G A):=by
 have d {a:G} (i:∀u∈A,C a u∈A):cn G A≤(cn G A).comap (MulAut.conj a):=(aI _).mpr (by
  rintro _ ⟨u,b,rfl⟩;exact show _*_*_∈_ from(gJ a u).symm▸eC (i u b))
 have j:A.map (C g⁻¹).toLinearMap=A:=eq_of_le_of_finrank_eq
  (fun _ ⟨u,b,e⟩=>e▸h u b) ((C g⁻¹).toLinearEquiv.finrank_map_eq A)
 exact dy.mpr fun t=>⟨fun c=>d (fun v f=>by
  obtain⟨u,b,rfl⟩:=j▸f;exact(gI g u).symm▸b) c,fun c=>by simpa[MulAut.conj_apply,dg] using d h c⟩
lemma jL:∀{a:b8 G}(b:f8 a){A:S m}{x},closure (range fun t:Y=>B G (t•x))=cn G A->∀{g:G},C g⁻¹ x∈sA m a b->∀{u},u∈A->C g⁻¹ u∈sA m a b:=fun{a} b{_ _} c{g} e{_} d s=>by
 have:=tG m G;change B G _∈a;rw[<-aS,<-gJ,bQ]
 exact(eF (b.preimage ((cZ g⁻¹).mul cT))).mpr (by rintro _ ⟨r,rfl⟩;have q:=e r;rwa[<-aS,<-gJ,bQ]at q)
  (c.superset (eC (X _ s d)))
lemma mT {A:S m} (ab:Ab G A) (mx:Mx G A) :
 let k:=cn G A;let p:=f9 k;let r:=f3 A
 ∃(e:Fin r->E m) (c:Fin r->Y) (T:f8 p),
  let x:=∑j,c j•e j
  (∀a∈k,∀b∈k,a*b=b*a)∧(∀j,e j∈A)∧(∀j,B G ((2*Real.pi)•e j)=1)∧closure (range fun t:Y=>B G (t•x))=k∧(∀g∈p,∀u∈A,C g u∈A)∧(∀g,g∈Subgroup.centralizer (k:Set G)↔∀u∈A,C g u=u)∧sA m p T=A:=by
 have:=tG m G;intro k p r;let F:=sB Y A;let o:=F.repr.symm;let f (x:E r):=B G (o x).1
 have fe (x):cP G (fun i=>(F i).1) x=f x:=((cQ G _).2.2.2.2 (fun i j=>ab _ (F i).2 _ (F j).2) x).trans
  (by simpa only[b3,smulRight_apply,PiLp.proj_apply] using D (B G) (oS F x))
 have K (x y):f (x+y)=f x*f y:=eA (ab _ (o x).2 _ (o y).2)▸by dsimp only[f];rw[aZ];rfl
 have P (x):f (-x)=(f x)⁻¹:=by simp[f,en]
 have Q:(k:Set G)=range f:=Subset.antisymm ((aI ⟨⟨⟨range f,by
   rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact⟨x+y,K x y⟩⟩,⟨0,by simp[f,W]⟩⟩,by
   rintro _ ⟨x,rfl⟩;exact⟨-x,P x⟩⟩).mpr fun _ ⟨v,H,e⟩=>⟨F.repr ⟨v,H⟩,by simp[f,o,<-e]⟩)
  fun _ ⟨x,e⟩=>e▸eC (o x).2
 have cm:∀a∈k,∀b∈k,a*b=b*a:=fun _ ha _ hb=>by
  obtain⟨x,rfl⟩:=Q.subset ha;obtain⟨y,rfl⟩:=Q.subset hb;rw[<-K,d5,K]
 have c0:=k.isClosed_topologicalClosure
 have ba:sA m _ c0=A:=dH (fun v H=>mx v fun u l=>(az u v).mpr fun s t=>(eF (bh (cZ _) (continuous_mul_const _))).mpr (cm _ (eC (X _ s l))) (H t))
  fun _ H t=>subset_closure (eC (X _ t H))
 have U:f8 k:=by simpa[ba] using(cN (m:=m) c0).1
 have V:sA m k U=A:=dH (fun _ v=>ba▸fun t=>subset_closure (v t))
  fun _ v t=>eC (X _ t v)
 let L:aA (E r):=⟨⟨⟨{x|f x=1},fun a b=>by change f _=1;rw[K,a,b,aY]⟩,by simp[f,W]⟩,fun a=>by
  change f _=1;rw[P,a,inv_one]⟩
 have sp:span Y (L:Set (E r)) = ⊤:=by_contra fun nt=>by
  have _:=ChartedSpace.secondCountable_of_sigmaCompact (E m) G;have⟨w,hw,wn⟩:=nz (mt orthogonal_eq_bot_iff.mp nt);let u:=‖w‖⁻¹•w;have⟨_,W9,wo,w1,sb⟩:=kL U V F;let z (n:Z):=f ((n:Y)•u);have⟨g,_,q,N,hl⟩:=g9.tendsto_subseq (x:=z) fun _=>⟨⟩
  rcases ((aW g▸(hl.comp (tendsto_add_atTop_nat 1)).mul hl.inv).eventually (bY wo w1)).exists with⟨n,hn⟩
  let d:=(q (n+1):Y)-q n;let v:=d•u;have⟨y,yb,ey⟩:=sb (f v) ⟨by rwa[show f v=z (q (n+1))*(z (q n))⁻¹ by simp[z,v,d,<-P,<-K,dF,sub_smul]],Q.superset ⟨v,rfl⟩⟩
  have ho:inner Y v (v-y)=0:=de (subset_span (show f (v-y)=1 by rw[dF,K,P,ey,fe,aW]))
   (X _ _ (X _ _ hw))
  have d1:1≤d:=by linarith [show(q n:Y)+1≤q (n+1) by exact_mod_cast N n.lt_succ_self]
  have dp:=zero_lt_one.trans_le d1;have nv:‖v‖=d:=by simp[v,u,norm_smul,abs_of_pos dp,dC (norm_ne_zero_iff.mpr wn)]
  rw[c8,ah,nv]at ho;nlinarith [(nv▸real_inner_le_norm v y).trans_lt (mul_lt_of_lt_one_right dp yb)]
 have⟨B9,bL,bs,bl⟩:=exists_linearIndependent Y (L:Set (E r));have _:=bl.setFinite.fintype;let b0:=Basis.mk bl (by rw[Subtype.range_coe,bs,sp]);let eq:B9≃Fin r:=equivFinOfCardEq (by simp[<-aw b0]);let O:=b0.reindex eq;have p2:=Real.two_pi_pos.ne';let e (j):=(2*Real.pi)⁻¹•(o (O j)).1;have eL (j):O j∈L:=by simpa[O,b0] using bL (eq.symm j).2
 have⟨c,hc⟩:=(dense_iInter_of_isOpen (f:=fun M:countableBasis (Fin r->Y)=>⋃(t:Y) (z:Fin r->ℤ),(fun(c:Fin r->Y) j=>t*c j-z j) ⁻¹'M.1) (fun M=>isOpen_iUnion fun _=>isOpen_iUnion fun _=>(isOpen_of_mem_countableBasis M.2).preimage (by fun_prop)) fun M a=> Metric.mem_closure_iff.mpr fun q N=>by
   have⟨u,l⟩:=nonempty_of_mem_countableBasis M.2;let w (j):=q⁻¹*a j-u j;let z (j):=round (w j);refine⟨fun j=>q*(z j+u j),aq.mpr ⟨q⁻¹,z,by simpa[inv_mul_cancel_left₀ N.ne']⟩,(dist_pi_lt_iff N).mpr fun j=>?_⟩
   rw[Real.dist_eq,show a j-q*(z j+u j)=q*(w j-z j) by
    simp[w,mul_sub,N.ne'];ring,abs_mul,abs_of_pos N]
   nlinarith [abs_sub_round (w j)]).nonempty
 have eA (j):e j∈A:=X _ _ (o _).2
 have nm {g} (hg:g∈p) {u} (l:u∈A):C g u∈A:=V▸fun s=>by
  rw[<-aS,<-gJ];exact(dy.mp hg _).mp (eC (X _ s l))
 have T:f8 p:=show IsClosed _ from (Set.ext fun _=>⟨fun h=>nS fun u=>(mem_iInter₂.mp h u ·),fun h=>mem_iInter₂.mpr fun _=>nm (bf h)⟩:(⋂u∈A,{g|C g⁻¹ u∈A})=p)▸isClosed_biInter fun u
  _=>A.closed_of_finiteDimensional.preimage ((ac u).comp continuous_inv)
 have na:sA m p T=A:=dH (fun v H=>mx v fun u l=>by
  rw[ak,neg_eq_zero]
  exact oZ (aP fun s=>nm (H s) l) ((ee A _).mpr fun w hw=>by rw[ak,c6,au];simp[ab u l w hw]))
  fun _ v s=>Subgroup.le_normalizer ((V▸v) s)
 exact⟨e,c,T,cm,eA,fun j=>by
   dsimp only[e];rw[aQ,mul_inv_cancel₀ p2,aT];exact eL j,
  Subset.antisymm ((eF U).mpr fun _ ⟨t,ht⟩=>ht▸eC (X _ t (sum_mem fun _ _=>X _ _ (eA _)))) fun _
   h=>by
   obtain⟨x,rfl⟩:=Q.subset h;let g (u:Fin r->Y):=f (∑j,u j•O j);refine mem_closure_iff_nhds.mpr fun V9 hV=>?_
   rcases (isBasis_countableBasis (Fin r->Y)).mem_nhds_iff.mp (ed (bu (((bG ((cQ G _).2.1)).congr fe).comp (by fun_prop):Continuous g)) (show V9∈nhds (g (O.repr x)) by dsimp only[g];rwa[O.sum_repr x])) with⟨M,hU,_,uV⟩
   have⟨t,z,hz⟩:=aq.mp (mem_iInter.mp hc ⟨M,hU⟩);refine⟨g fun j=>t*c j-z j,uV hz,t*(2*Real.pi),?_⟩
   simp only[g,sub_smul,sum_sub_distrib]
   rw[dF,K,P,inv_eq_one.mpr (L.sum_mem fun j _=>by
    simpa only[Int.cast_smul_eq_zsmul] using L.zsmul_mem (eL j) (z j)),aY]
   simp only[f,e,o,map_sum,aS,coe_sum,dw,smul_sum,aQ];congr 2;ext j;rw[<-dg,mul_right_comm t,mul_inv_cancel_right₀ p2],
  fun _ h _=>nm h,fun g=>⟨fun hg u l=>ei fun s=>by
    rw[<-aS,<-gJ,<-hg _ (eC (X _ s l)),k6],
   fun hf t ht=>((aI (.centralizer {g})).mpr (by
    rintro _ ⟨u,l,rfl⟩ _ rfl;exact eq_mul_of_mul_inv_eq (by rw[gJ,hf u l])) ht g rfl).symm⟩,
  na⟩
abbrev EC d:=EuclideanSpace J (Fin d)
def H {d}:E d→L[Y]EC d:=bt ⟨⟨fun v=>f4 fun i=>v.ofLp i,fun _ _=>by
 ext;simp⟩,fun _ _=>by ext;simp⟩
def O {d}:EC d→ₗ[Y]E d:=⟨⟨fun z=>f4 fun i=>(z.ofLp i).re,fun _ _=>rfl⟩,fun _ _=>by
 ext;simp⟩
def pI {d}:EC d→ₗ[Y]E d:=⟨⟨fun z=>f4 fun i=>(z.ofLp i).im,fun _ _=>rfl⟩,fun _ _=>by
 ext;simp⟩
def jC {d} (z:EC d):EC d:=f4 fun i=>starRingEnd J (z.ofLp i)
lemma cK {d} (z:EC d):z=H (O z)+I•H (pI z):=by ext;apply ec<;>simp[H]<;>rfl
lemma jQ {d} (z:EC d):jC z=H (O z)-I•H (pI z):=by ext;apply ec<;>simp[jC,H]<;>rfl
lemma rT {d} (v:E d):O (H v)=v:=by ext;exact ofReal_re _
lemma iT {d} (v:E d):pI (H v)=0:=by ext i;exact ofReal_im (v.ofLp i)
lemma rS {d} (c:J) (z:EC d):O (c•z)=c.re•O z-c.im•pI z:=by ext;exact mul_re _ _
lemma iR {d} (c:J) (z:EC d):pI (c•z)=c.re•pI z+c.im•O z:=by ext;exact mul_im _ _
lemma rI {d} (z:EC d):O (I•z) = -pI z:=by simp[rS]
lemma iI {d} (z:EC d):pI (I•z)=O z:=by simp[iR]
lemma jJ {d} (z:EC d):jC (jC z)=z:=by ext;simp[jC]
lemma jZ {d} {z:EC d} (h:z≠0):jC z≠0:=fun e=>h (by rw[<-jJ z,e];ext;simp[jC])
lemma jT {d} (v:E d):jC (H v)=H v:=by ext;simp[jC,H]
lemma nT {d} (u v:E d):f2 (H u) (H v)=f0 u v:=by
 simp[inner_eq_star_dotProduct,dotProduct,H]
def cX {d} (f:f6 d):EC d→ₗ[J]EC d:=⟨⟨fun z=>H (f (O z))+I•H (f (pI z)),fun _ _=>by simp only[aZ,h9];exact add_add_add_comm ..⟩,fun _ _=>by ext;apply ec<;>simp[H,rS,iR]<;>ring⟩
lemma xR {d} (f:f6 d) (z):O (cX f z)=f (O z):=by simp[cX,rT,iT,rI]
lemma xJ {d} (f:f6 d) (z):pI (cX f z)=f (pI z):=by simp[cX,rT,iT,iI]
abbrev gC (g:G):=cX (aL (m:=m) g)
variable (G) in
def V:EC m→ₗ[J]EC m→ₗ[J]EC m:=⟨⟨fun z=>cX (Q G (O z))+I•cX (Q G (pI z)),fun _ _=>lE fun _=>by ext;apply ec<;>simp[cX,H]<;>ring⟩,fun _ _=>lE fun _=>by ext;apply ec<;>simp[cX,H,rS,iR]<;>ring⟩
omit [T2Space G] in
lemma aR (u v:E m):V G (H u) (H v)=H (Q G u v):=by simp[V,cX,rT,iT]
lemma aF (z:EC m):V G z z=0:=by rw[cK z];simp[aR,af,ak (pI z) (O z)]
lemma aK (z w:EC m):V G z w = -V G w z:=dG (by simpa[aF] using aF (G:=G) (z+w))
lemma aJ (x y z:EC m):V G x (V G y z)=V G (V G x y) z+V G y (V G x z):=by
 rw[cK x,cK y,cK z];simp only[aZ,aS,du,dq,aR]
 conv_lhs=>simp +singlePass only[aj]
 ext;apply ec<;>simp[H]<;>ring
lemma aO (z v w:EC m):inner J (V G z v) w = -inner J v (V G (jC z) w):=by
 conv_lhs=>rw[cK z]
 rw[jQ z,cK v,cK w];simp only[aZ,map_sub,aS,du,LinearMap.sub_apply,dq,c4,c5,c8,c3,c2,aR,nT,au];apply ec<;>simp<;>ring
variable (G) in
def wt (A:S m) (a:E m):Submodule J (EC m):=⟨⟨⟨{z|∀u∈A,V G (H u) z=((inner Y a u:J)*I)•z},fun x y u h=>by rw[aZ,x u h,y u h,h9]⟩,fun _ _=>by simp⟩,fun _ {_} x u h=>by rw[aS,x u h,dk]⟩
section
omit [T2Space G]
lemma wU {u:E m} {z:EC m} {r:Y}:V G (H u) z=((r:J)*I)•z↔Q G u (O z) = -r•pI z∧Q G u (pI z)=r•O z:=⟨fun h=>⟨by simpa[V,cX,rT,iT,rI,rS] using D O h,
   by simpa[V,cX,rT,iT,iI,iR] using D pI h⟩,fun⟨a,b⟩=>by
   rw[show V G (H u) z=H (-r•pI z)+I•H (r•O z) by simp[V,cX,rT,iT,a,b]]
   ext;apply ec<;>simpa[H] using .inl rfl⟩
lemma mE:∀{A:S m}{a z},z∈wt G A a↔∀u∈A,Q G u (O z) = -f0 a u•pI z∧Q G u (pI z)=f0
 a u•O z:=forall₂_congr fun _ _=>wU
lemma jW {A:S m} {a z} (h:z∈wt G A a):jC z∈wt G A (-a):=mE.mpr fun u b=>by
 simp[jQ,rT,iT,rI,iI,(mE.mp h u b).1,(mE.mp h u b).2]
end
lemma cW:∀{A:S m}{a b z w},z∈wt G A a->w∈wt G A b->V G z w∈wt G A (a+b):=fun c d u
 h=>by
 simp[aJ,c u h,d u h,<-add_smul,c4,add_mul]
lemma gW {A:S m} {g:G} (f:∀ u∈A,C g⁻¹ u∈A) {a z} (b:z∈wt G A a):gC g z∈wt G
 A (C g a)∧(z≠0->gC g z≠0):=⟨mE.mpr fun u c=>by
 have⟨x,y⟩:=mE.mp b _ (f u c);have d (v):Q G u (aL g v)=C g (Q G (C g⁻¹ u) v):=by change Q G u (C g v)=_;rw[aa,gI]
 simp only[xR,xJ,d,x,y,aS,<-bO (C g) a (C g⁻¹ u),gI];exact⟨rfl,rfl⟩,fun h e=>h (by
  rw[cK z,(C g).map_eq_zero_iff.mp (by simpa[xR,C] using D O e:C g (O z)=0),(C g).map_eq_zero_iff.mp (by simpa[xJ,C] using D pI e:C g (pI z)=0)];simp)⟩
lemma wO:∀{A:S m}{a b},a∈A->b∈A->a≠b->∀{z w},z∈wt G A a->w∈wt G A b->f2 z w=0:=fun{_ a b} d c ne{z w} f g=>by
 have e:=aO (G:=G) (H (a-b)) z w;rw[jT,f _ (er d c),g _ (er d c)]at e;simp only[c3,c2,k7,conj_ofReal,conj_I]at e
 exact(mul_eq_zero.mp (show(f0 (a-b) (a-b):J)*I*f2 z w=0 by
  simp only[c9,ofReal_sub];linear_combination -e)).resolve_left (by simp[a8,ne])
lemma wN:∀{A:S m}(f:Fin (m+1)->E m)(z:Fin (m+1)->EC m),cu f->(∀i,f i∈A)->(∀i,z i∈wt G A (f i))->(∀i,z i≠0)->False:=fun _ z e b a d=>not_lt.mpr ((linearIndependent_iff.mpr fun(c:Fin (m+1)->J) hc i=>by
  have h:=g3 (sum_inner (𝕜:=J) .univ (fun j=>c j•z j) (z i)) (by rw[hc,db])
  rw[sum_eq_single i (fun j _ ne=>(c3 ..).trans (by simp[wO (b j) (b i) (e.ne ne) (a j) (a i)])) (by
   simp)]at h
  simpa using bC (mul_eq_zero.mp (g3 (c3 ..) h)) (inner_self_ne_zero.mpr (d i))).fintype_card_le_finrank) (by simp)
lemma wI:∀{A:S m}{a b},a∈A->b∈A->a≠0->∀{z w},z∈wt G A a->w∈wt G A b->w≠0->∃q:Z,(V G z)^[q]
 w≠0∧V G z ((V G z)^[q] w)=0∧∀n:Z,(V G z)^[n] w∈wt G A (b+(n:Y)•a):=fun{A a b} r p s{z w} l o g=>by
 classical
 let d:=V G z
 have f (n:Z):d^[n] w∈wt G A (b+(n:Y)•a):=by
  induction n with
  | zero=>simpa using o
  | succ _ ih=>
   simpa[dn,Nat.cast_succ,add_smul,add_left_comm,d5] using cW l ih
 have c:∃k,d^[k+1] w=0:=by_contra fun h=>wN
  (fun i=>b+((i.1+1:Z):Y)•a) (fun i=>d^[i.1+1] w) (fun i j e=>Fin.ext (by
   have:=bC (smul_eq_zero.mp (a8.mpr (add_left_cancel e)▸sub_smul _ _ a)) s
   exact_mod_cast (by push_cast at this;linarith:(i.1:Y)=j.1)))
  (fun _=>eo p (X _ _ r)) (fun _=>f _) fun i=>(h ⟨i.1,·⟩)
 let q:=Nat.find c;exact⟨q,q.eq_zero_or_pos.elim (fun e=>e▸g) fun h e=>Nat.find_min c (Nat.sub_lt h one_pos) (Nat.sub_add_cancel h▸e),g3 (dn _ q w) (Nat.find_spec c),f⟩
variable (G)
def Rt (A:S m) (a:E m):=a∈A∧a≠0∧wt G A a≠⊥
def sW (A b:S m) (a:E m):=∃z∈wt G A a,z≠0∧O z∈b∧pI z∈b
variable {G}
lemma wP:∀{A:S m},Mx G A->∀{a},a∈A->a≠0->∀{z},z∈wt G A a->z≠0->0<‖O z‖∧‖pI z‖=‖O z‖∧f0
 (O z) (pI z)=0∧Q G (O z) (-pI z)=‖O z‖^2•a∧V G z (jC z)=((2*‖O z‖^2:Y)*I)•H a:=fun{A} p{a} e r{z} b
 q=>by
 have f:=cK z;have j:=jQ z;set x:=O z;set y:=pI z
 have c:=wO e (eu e) (fun h=>r (by simpa[<-two_smul Y] using D (a+·) h)) b (jW b)
 rw[j,f]at c;simp only[c4,c8,c3,c2,nT,conj_I,rK y,ah]at c;have i:‖x‖^2=‖y‖^2:=by have:=D re c;simp[sq]at this⊢;linarith
 have o:0<‖x‖:=norm_pos_iff.mpr fun g=>q (by
  simp[f,x,y,g,show y=0 by simpa[g] using i.symm])
 have s:‖y‖=‖x‖:=by nlinarith [dU y]
 have k:Q G x (-y)=‖x‖^2•a:=cS (ext_inner_right Y (x:=(⟨_,p _ fun u d=>by
   have⟨n,l⟩:=mE.mp b u d
   dsimp only[x,y];rw[aj,n,k4,k4,l];simp[af]⟩:A)) (y:=⟨_,X _ _ e⟩) fun⟨u,d⟩=>by
   change f0 (Q G x (-y)) u=_;rw[f0,au,ak x u,(mE.mp b u d).1]
   simp[y,rL,rR,i,sq,mul_comm])
 refine⟨o,s,by have:=D im c;simp[sq]at this;linarith [rK x y],k,?_⟩
 rw[j,f]
 simp only[aZ,map_sub,aS,du,dq,aR,af,ak y x,show Q G x y=_ by simpa using D (-·) k,h6,k4,
  di,smul_zero];push_cast;module
lemma s2:∀{A:S m}{a b},a∈A->b∈A->a≠0->∀{c:Y},0<c->∀{z w},z∈wt G A a->V G z (jC z)=((2*c:Y)* I)•H a->w∈wt G A b->w≠0->V G z w=0->∃q:Z,2*f0 b a=q*f0 a a:=fun{_ a b} f x y{c} u{z w} p
 B r t s=>by
 let v (j):=(V G (jC z))^[j] w;have⟨q,n,i,l⟩:=wI (eu f) x (a7.mpr y) (jW p) r t;let d:=f0 a a;let e:=f0 b a
 have g (k):V G (V G z (jC z)) (v k) = -((2*c*(e-k*d):Y):J)•v k:=by
  rw[B,aS,dq,l k a f,aQ];simp only[c4,rL,c6];congr 1;push_cast;linear_combination 2*c*((e:J)-k*d)*I_mul_I
 have o (j):V G z (v (j+1)) = -((c*(j+1)*(2*e-j*d):Y):J)•v j:=by
  induction j with
  | zero=>simpa[v,aJ,s,dg,mul_left_comm] using g 0
  | succ j ih=>
   have h:=g (j+1);simp only[v,dn]at h ih⊢;rw[aJ,h,ih,aS,<-add_smul];congr 1;push_cast;ring
 exact⟨q,a8.mp (by
  simpa[-ofReal_mul,v,d,dn,i,n,u.ne',q.cast_add_one_ne_zero] using o q)⟩
lemma w1 {A:S m}:Mx G A->∀{a},Rt G A a->∀{z w},z∈wt G A a->z≠0->w∈wt G A a->∃c:J,w=c•
 z:=fun b {_} ha {z w} hz hn hw=>by
 have⟨j,_,_,_,n⟩:=wP b ha.1 ha.2.1 hz hn;let c:=f2 z w/f2 z z;let v:=w-c•z;have d:=er hw (X _ c hz);refine⟨c,a8.mp (by_contra fun i=>?_)⟩
 let y:=V G (jC z) v;have e:=mE.mp (show y∈wt G A 0 by simpa[y,v] using cW (jW hz) d)
 have f {u} (k:u∈A):inner J y (H u)=0:=by
  have g:f2 v z=0:=inner_eq_zero_symm.mp (by
   simp[v,c,c8,c2,hn])
  rw[aO,jJ,aK z,hz u k];simp[c2,g]
 have⟨q,l⟩:=s2 (eu ha.1) ha.1 (a7.mpr ha.2.1) (dY j) (jW hz)
  (by rw[aK,jJ,n,k4,di]) d i
  (inner_self_eq_zero.mp (by
   change inner J y y=0;nth_rw 2 [cK y]
   simp[c5,c2,f (b _ fun u h=>by simpa using(e u h).1),f (b _ fun u h=>by simpa using(e u h).2)]))
 simp only[c7,c6,k8]at l;nlinarith [a5.mpr ha.2.1,q.cast_nonneg (α:=Y)]
lemma xW:∀{u:E m}{z:EC m}{r:Y},V G (H u) z=((r:J)*I)•z->∀(s:Y),gC (B G (s•u)) z=exp ((r* s:Y)*I)•z:=fun{u z r} c s=>by
 have⟨b,a⟩:=wU.mp c
 simpa[aQ,<-exp_add,show gC (B G (0:E m)) z=z by simp[cX,W (G:=G),aL,d1,<-cK]]
  using D (exp ((r*s:Y)*I)•·) (k0 (f:=fun t:Y=>exp (-((r:J)*t*I))•gC (B G (t•u)) z) (fun t=>bz (((hasDerivAt_exp _).comp t (((dN t).ofReal_comp.const_mul (r:J)).mul_const I).neg).smul (bz (((bJ H).comp_hasDerivAt t (dd (G:=G) u (O z) t)).add (((bJ H).comp_hasDerivAt t (dd (G:=G) u (pI z) t)).const_smul I)) (by
     change H (C _ _)+I•H (C _ _)=((r:J)*I)•gC (B G (t•u)) z
     ext;apply ec<;>simp[cX,H,b,a,C]))) (by
    change exp _•_+(exp _ * -_)•_=0
    simp[aQ])) s)
lemma dW {A:S m}:Ab G A->Mx G A->∀(x:E m)(g:S m),g≤Aᗮ->(∀u∈A,∀w∈g,Q G u w∈g)->∃(s:Z) (a:Fin s->E m) (B9:oB (Fin s×Bool) Y g),∀j,Rt G A (a j)∧
  0≤f0 (a j) x∧H (B9 (j,false)).1 - I•H (B9 (j,true)).1∈wt G A (a j):=by
 classical
 intro ab mx x g wA wi;let l:=sB Y A;generalize wd:f3 g=d
 induction d using Nat.strongRecOn generalizing g with|ind d ih=>
 rcases eq_or_ne d 0 with rfl|d0
 · exact⟨0,Fin.elim0,.mk (v:=fun p:Fin 0×Bool=>p.1.elim0) ⟨fun p=>p.1.elim0,fun{p}=>p.1.elim0⟩ (eq_of_le_of_finrank_eq le_top (by simp[wd])).ge,fun j:Fin 0=>j.elim0⟩
 have⟨w0,d4,b2⟩:=nz (fun b:g = ⊥ =>d0 (by simp[<-wd,b]))
 let WC:Submodule J (EC m):=⟨⟨⟨{z|O z∈g∧pI z∈g},fun a b=>⟨by
  simpa using eo a.1 b.1,by simpa using eo a.2 b.2⟩⟩,by simp⟩,fun c {_} h=>⟨(rS c _).symm▸er (X _ _ h.1) (X _ _ h.2),(iR c _).symm▸eo (X _ _ h.2) (X _ _ h.1)⟩⟩
 have F (r:Y) (w:EC m):=RCLike.real_smul_eq_coe_smul (K:=J) r w
 have st (S9:Finset (Fin (f3 A))):∃o≤WC,o≠⊥ ∧(∀u∈A,∀z∈o,V G (H u) z∈o)∧∀i∈S9,∃r:Y,∀z∈o,V G
  (H (l i).1) z=((r:J)*I)•z:=Finset.induction_on S9 ⟨WC,le_rfl,bN ⟨rT w0▸d4,by simp[iT]⟩ fun h=>b2 (by simpa[rT] using D O h),fun u n _ z=>⟨by simpa[V,cX,rT,iT,rI] using wi u n _ z.1,
    by simpa[V,cX,rT,iT,iI] using wi u n _ z.2⟩,by simp⟩
   fun j S9 _ ⟨o,uW,ub,ui,ue⟩=>by
   let T9:o→ₗ[J]o:=⟨⟨fun z=>⟨-I•V G (H (l j).1) z.1,X _ _ (ui _ (l j).2 _ z.2)⟩,fun _ _=>by
    ext;simp⟩,fun c _=>by ext;simp[dk (-I) c]⟩
   have _:=nontrivial_iff_ne_bot.mpr ub;have hsym:LinearMap.IsSymmetric (𝕜:=ℂ) T9:=fun(a b:o)=>by change f2 (-I•V G (H (l j).1) a.1) b.1=f2 a.1 (-I•V G (H (l j).1) b.1);simp[c3,c2,aO,jT]
   obtain⟨W,he,en⟩:=hsym.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
   refine⟨_,(map_subtype_le o _).trans uW,bN ⟨W,he,rfl⟩ fun h=>en (sX h),fun u n _ ⟨z,L,e⟩=>e▸⟨⟨_,ui u n _ z.2⟩,h4.mpr (sX (by
     have q:=cS (h4.mp L);dsimp[T9]at q⊢
     rw[aJ,aR,ab _ (l j).2 u n,h6,h6,LinearMap.zero_apply,zero_add,F,<-aS,<-F,q,F,aS,<-F])),rfl⟩,fun i hi=>(mem_insert.mp hi).elim (fun e=>e▸⟨_,fun _ ⟨z,L,e2⟩=>by
     subst e2;have q:=D (fun x:o=>I•x.1) (h4.mp L);dsimp[T9]at q
     rw[F,aQ,aQ,mul_neg,I_mul_I,k8,aT,mul_comm]at q;exact q⟩) fun hi=>let⟨q,hq⟩:=ue i hi;⟨q,fun _ z=>hq _ (map_subtype_le o _ z)⟩⟩
 have⟨o,uW,ub,_,ue⟩:=st .univ;have⟨M,L,C⟩:=nz ub
 choose rv hr using fun i=>ue i (mU i);let a1:=l.repr.symm (f4 rv)
 have B:M∈wt G A a1.1:=fun u n=>by
  have ir (i):rv i=f0 a1.1 (l i).1:=by
   rw[f0,rK _ (l i).1,<-coe_inner,<-eJ l];simp[a1]
  rw[show u=∑i,l.repr ⟨u,n⟩ i•(l i).1 by
   simpa only[coe_sum,dw] using(cS (l.sum_repr ⟨u,n⟩)).symm,map_sum,map_sum,LinearMap.sum_apply,
    inner_sum,ofReal_sum,sum_mul,sum_smul]
  exact sum_congr rfl fun i _=>by
   rw[aS,F,aS,dq,hr _ M L,ir,eJ l,coe_inner,rR,ofReal_mul,aQ,dg];rfl
 have N:=uW L;have P:a1.1≠0:=fun h0=>C (by
  have h:=mE.mp (h0▸B)
  rw[cK M,oZ (mx _ fun u q=>by simpa using(h u q).1) (wA N.1),oZ (mx _ fun u q=>by simpa using(h u q).2) (wA N.2)];simp)
 have⟨a0,z,b0,U,zw,zn,zW,e0⟩:=if h:0≤f0 a1.1 x then(⟨a1.1,M,a1.2,P,B,C,N,h⟩: ∃a z,a∈A∧a≠0∧z∈ wt G A a∧z≠0∧z∈WC∧0≤f0 a x)
  else⟨-a1.1,jC M,eu a1.2,a7.mpr P,jW B,jZ C,⟨N.1,eu N.2⟩,by simp;linarith⟩
 have⟨rp,bn,c1,_,_⟩:=wP mx b0 U zw zn;let q:=‖O z‖⁻¹;let f (b:Bool):=if b then -(q•pI z) else q•O z
 have nf (b):‖f b‖=1:=by cases b<;>simp[f,q,norm_smul,bn,dC rp.ne']
 have of:f0 (f false) (f true)=0:=by simp[f,rL,rR,c1]
 have fW (b):f b∈g:=by cases b<;>simp[f,X _ _ zW.1,X _ _ zW.2]
 let W':S m:=⟨⟨⟨{w∈g|∀b,f0 (f b) w=0},fun a c=>⟨eo a.1 c.1,fun b=>by simp[c5,a.2 b,c.2 b]⟩⟩,by simp⟩,fun r {_} a=>⟨X _ r a.1,fun b=>by simp[rR,a.2 b]⟩⟩
 have⟨s',a',t,c0⟩:=ih _ (wd▸finrank_lt_finrank_of_lt (k3 (fun _ h=>h.1) fun e=>by
  simpa[nf false] using(e.symm▸fW false:f false∈W').2 false)) W'
  (fun _ h=>wA h.1) (fun u n w ⟨hw,ow⟩=>⟨wi u n w hw,fun b=>by
   have⟨u1,u2⟩:=mE.mp zw u n;have o1:f0 (pI z) w=0:=by simpa[f,q,rL,rp.ne'] using ow true
   have o2:f0 (O z) w=0:=by simpa[f,q,rL,rp.ne'] using ow false
   have a0 (y):=bm.mp (au (G:=G) u y w).symm
   cases b<;>simp[f,q,rL,a0,u1,u2,o1,o2]⟩) rfl
 let v (p:Fin (s'+1)×Bool):g:=Fin.cases ⟨f p.2,fW p.2⟩ (fun i=>⟨(t (i,p.2)).1,(t _).2.1⟩) p.1
 let B1:oB (Fin (s'+1)×Bool) Y g:=.mk (v:=v) ⟨fun⟨i,b⟩=>Fin.cases (nf b) (fun j=>t.orthonormal.1 (j,b)) i,fun{p q} ne=>by
   rcases p with⟨i,a⟩;rcases q with⟨j,b⟩
   induction i using Fin.cases<;>induction j using Fin.cases
   · cases a<;>cases b;exacts [(ne rfl).elim,of,(rK _ _).trans of,(ne rfl).elim]
   · exact(t _).2.2 a
   · exact(rK _ _).trans ((t _).2.2 b)
   · exact t.orthonormal.2 fun e=>ne (by simpa[Prod.ext_iff] using e)⟩ (fun⟨w,hw⟩ _=>by
  let r0:=f0 (f false) w;let r1:=f0 (f true) w
  have mw:w-r0•f false-r1•f true∈W':=⟨er (er hw (X _ _ (fW _))) (X _ _ (fW _)),fun b=>by
   cases b<;>simp[r0,r1,c8,rR,nf,of,(rK _ _).trans of]⟩
  rw[show(⟨w,hw⟩:g)=r0•v (0,false)+r1•v (0,true)+∑p,t.repr ⟨_,mw⟩ p•v (p.1.succ,p.2) from sX (by
    have e:=cS (t.sum_repr ⟨_,mw⟩);simp only[AddMemClass.coe_add,coe_sum,dw,v,Fin.cases_zero,Fin.cases_succ]at e⊢
    rw[e,sub_sub,dE])]
  have sp (p) (r:Y):=X _ r (subset_span (R:=Y) (mem_range_self (f:=v) p))
  exact eo (eo (sp _ _) (sp _ _)) (sum_mem fun _ _=>sp _ _))
 have b1 (p):B1 p=v p:=k2 (OrthonormalBasis.coe_mk _ _) p
 exact⟨s'+1,Fin.cons a0 a',B1,fun j=>Fin.cases ⟨⟨b0,U,bN zw zn⟩,e0,by
  rw[b1,b1];simpa[v,f,dk I q,<-h9,<-cK z] using X _ (q:J) zw⟩ (fun k=>by rw[b1,b1];exact c0 k) j⟩
lemma tA {n r} (M:CM n):∀[ce G (eB M)][b7 (R m) (R n) ∞ G (eB M)](e:Fin r->E m),(∀i j,Q G (e i) (e j)=0)->(∀j,B G ((2*Real.pi)•e j)=1)->∀(c:Fin r->Y)(a:eB M){d}{b:E m→L[Y]E n},(∀v,hD 𝓘(Y,Y) (R n) (fun t:Y=>B G (t•v)•a) 0 (uR (b v)))->(∀v,b v=0↔v∈sA m (d9 G a) d)->
 let f (u:E r) (x:eB M):=B G (∑j,u.ofLp j•e j)•x
 cI ((R r).prod (R n)) (R n) ∞ (fun q:E r×(eB M)=>f q.1 q.2)∧(∀x,f 0 x=x)∧(∀u v x,f (u+v) x=f u (f v x))∧(∀j u x,f (u+(2*Real.pi)•single j 1) x=f u x)∧∀g:G,mfderiv (R 1) (R n) (fun s:E 1=>f (s.ofLp 0•f4 c) (g•a)) 0 (single 0 1)=0->C g⁻¹ (∑j,c j•e j)∈sA m (d9 G a) d:=by
 rintro _ _ e k o c a d b w l f
 have h (u v:E r):B G (∑j,(u+v).ofLp j•e j)=B G (∑j,u.ofLp j•e j)*B G (∑j,v.ofLp j•e j):=by
  simp only[PiLp.add_apply,add_smul,sum_add_distrib];exact eA (by simp[map_sum,k])
 refine⟨(((cQ G e).2.1.comp cO).smul cR).congr fun q=>by
   change f q.1 q.2=cP G e q.1•q.2;rw[(cQ G e).2.2.2.2 k],fun _=>by simp[f,W],
  fun _ _ _=>by dsimp only[f];rw[h,aN],fun j _ _=>by
   dsimp only[f];rw[d5,h,show B G _=1 by simp[o j],k5],
  fun g p=>(l _).mp (by
   let y:=C g⁻¹ (∑j,c j•e j)
   have q:=g3 (cF (bB (bw ((show hD (R n) (R n) (g•·) (B G ((0:E 1).ofLp 0•y)•a) _ by
    rw[PiLp.zero_apply,aU,W,aT]
    exact bX (dA m n g a)).comp (0:E 1) ((w y).comp 0 (bH (bJ (proj (𝕜:=Y) (0:Fin 1)))))) (f₁:=fun s:E 1=>f (s.ofLp 0•f4 c) (g•a)) (oF fun _=>by
      dsimp[f,y];simp only[aN,<-smul_sum,<-aS,<-gJ,bQ,smul_inv_smul]))) (single 0 1)) p
   change sE m g a ((single 0 (1:Y)).ofLp 0•b y)=0 at q
   exact(sE m g a).map_eq_zero_iff.mp (by simpa[y] using q))⟩
lemma dI {A:S m}:Mx G A->∀{a b},Rt G A a->Rt G A b->∃z:ℤ,2*f0 b a=z*f0 a a:=fun
 j {_ _} ha hb=>by
 have⟨z,c,d⟩:=nz ha.2.2;have⟨i,_,_,_,n⟩:=wP j ha.1 ha.2.1 c d;have⟨w,k,g⟩:=nz hb.2.2;have⟨p,f,h,e⟩:=wI ha.1 hb.1 ha.2.1 c k g
 have⟨q,l⟩:=s2 ha.1 (eo hb.1 (X _ _ ha.1)) ha.2.1 (dY i) c n
  (e p) f h
 simp only[c4,rL]at l;exact⟨q-2*p,by push_cast;linarith⟩
lemma rO:∀{A:S m},Mx G A->∀{a b},Rt G A a->Rt G A b->Rt G A (a+b)->∀{z q},z∈wt G A
 a->z≠0->q∈wt G A b->q≠0->V G z q≠0:=fun{_} g{a b} c j n{z _} d o i f=>by
 intro k;have⟨e,_,_,_,l⟩:=wP g c.1 c.2.1 d o;have⟨s,_⟩:=s2 c.1 j.1 c.2.1 (dY e) d l i f k;have⟨w,h,p⟩:=nz n.2.2;have⟨_,t⟩:=w1 g j i f (neg_add_cancel_left a b▸cW (jW d) h)
 have⟨r,u⟩:=s2 (eu c.1) n.1 (a7.mpr c.2.1) (dY e) (jW d)
  (by rw[aK,jJ,l,k4,di]) h p
  (inner_self_eq_zero.mp ((aO (jC z) w _).trans (by simp[jJ,t,k])))
 simp only[c4,c7,c6,k8]at u;nlinarith [a5.mpr c.2.1,s.cast_nonneg (α:=Y),r.cast_nonneg (α:=Y)]
lemma r1 {A:S m}:Mx G A->∀{a},Rt G A a->∀{q:Y},0<q->Rt G A (q•a)->q=1:=by
 intro e a c q n d
 have h {b} (f:Rt G A b):¬Rt G A ((2:Y)•b):=fun h2=>
  let⟨_,hz,zn⟩:=nz f.2.2;rO e f f (by rwa[<-two_smul Y]) hz zn hz zn (aF _)
 have⟨i,p⟩:=dI e c d;have⟨j,o⟩:=dI e d c;have k:=a5.mpr c.2.1;simp only[rL,rR]at p o;have g:2*q=i:=mul_right_cancel₀ k.ne' (by linarith)
 have l:i*j=4:=Int.cast_injective (α:=Y) (mul_right_cancel₀ (mul_pos n k).ne' (by
  push_cast;rw[<-g];nlinarith))
 have:0 < i:=mod_cast (by linarith:(0:Y)< i);have:i≤4:=Int.le_of_dvd (by omega) ⟨j,l.symm⟩
 rcases (by omega:i=1∨i=2∨i=3∨i=4) with rfl|rfl|rfl|rfl<;>push_cast at g
 exacts [(h d (by rwa[aQ,g,aT])).elim,by linarith,by omega,
  (h c (by rwa[show q=2 by linarith]at d)).elim]
lemma rM {A:S m}:Mx G A->∀{a},Rt G A a->∀{z},z∈wt G A a->z≠0->
 let g:=B G ((Real.pi/‖a‖)•(‖O z‖⁻¹•O z))
 g∈f9 (cn G A)∧∀u∈A,C g u=fC a u:=fun l {a} ha {z} hz hn=>by
 have⟨h,_,_,j,_⟩:=wP l ha.1 ha.2.1 hz hn;let c:=‖O z‖⁻¹;let b:=c•O z;let e:=-(c•pI z);let s:=Real.pi/‖a‖
 have f {u} (d:u∈A):Q G b u = -f0 a u•e:=by
  simp[b,e,ak _ u,(mE.mp hz u d).1,dk c]
 have k:C (B G (s•b)) a = -a:=by
  let w:=H a+I•H (‖a‖•e);rw[k4,bm]at j
  simpa[w,s,dD _ (norm_ne_zero_iff.mpr ha.2.1),xR,xJ,rT,iT,rI,C] using D O (xW (u:=b) (z:=w) (r:=‖a‖) (wU.mpr ⟨by simp[w,rT,iT,rI,iI,f ha.1,aQ,sq],by
    rw[show pI w=‖a‖•e by simp[w,iT,iI,rT],show O w=a by simp[w,rT,rI,iT],
     show Q G b _ = -(‖a‖•c•c•Q G (O z) (pI z)) by simp[b,e,dk ‖a‖],
     j];simp only[di,k8,aQ,c]
    rw[sq,inv_mul_cancel_left₀ h.ne',dC h.ne',aY]⟩) s)
 have i {u} (d:u∈A):C (B G (s•b)) u=fC a u:=by
  let q:=inner Y a u/inner Y a a
  rw[fC,<-sub_add_cancel u (q•a),aZ,kG ((f (er d (X _ q ha.1))).trans (by
   simp[q,c8,rR,ha.2.1])),aS,k,sub_add_cancel,rK u a];dsimp[q];rw[two_mul,add_div];module
 exact⟨inv_mem_iff.mp (nS fun _ d=>by rw[bQ,i d];exact er d (X _ _ ha.1)),fun _=>i⟩
lemma zO [cc G] {A:S m}:Ab G A->Mx G A->∀(g:G){u},u∈A->(∀a,Rt G A a->f0 a u=0)->C g
 u=u:=by
 intro f s g u i t;have:=tG m G;have e (v):Q G v u=0:=by
  have⟨_,_,c,pr⟩:=dW f s 0 Aᗮ le_rfl fun a ha w _=>(ee A _).mpr
   fun b B=>rK b _▸(au a w b).trans (by simp[f a ha b B])
  have r (j b):Q G (c (j,b)).1 u=0:=by
   have⟨l,k⟩:=mE.mp (pr j).2.2 u i;rw[t _ (pr j).1]at l k;rw[ak,neg_eq_zero]
   cases b<;>[simpa[rT,rI,iT] using l;simpa[iT,iI,rT] using k]
  let q:=al Aᗮ v
  rw[<-ao (K:=A) v,aZ,add_apply,show Aᗮ.starProjection v=∑p,c.repr q p•(c p).1 by
    change (q:E m)=_;simpa only[coe_sum,dw] using(cS (c.sum_repr q)).symm]
  simpa[map_sum,aS,r] using f _ (al A v).2 u i
 have⟨_,_,_,n,d,o⟩:=@cN m G _ _ _ _ _ _ ⊤ isClosed_univ;have z:g∈(cn G _:Set G):=(IsClopen.eq_univ (oH (cn G _) n d fun _ q=>o ⟨q,⟨⟩⟩).symm ⟨1,one_mem _⟩).symm▸mem_univ g
 induction z using Subgroup.closure_induction with
 | mem _ h=>rcases h with⟨v,_,rfl⟩;exact aT Y v▸kG (e v) 1
 | one=>simp[a1]
 | mul _ _ _ _ x y=>simp[am,x,y]
 | inv a _ h=>have:=gI a⁻¹ u;rwa[bQ,h]at this
lemma rG:∀{A:S m}{x},x∈A->closure (range fun t:Y=>B G (t•x))=cn G A->{a|Rt G A a}.Finite∧∀{a},Rt G A a->f0 a x≠0:=fun{_ x} f e=>⟨by_contra fun k=>by
   let g:=@Infinite.natEmbedding _ (infinite_coe_iff.mpr k)
   choose z b j using fun i:Fin (m+1)=>nz (g i).2.2.2
   exact wN (fun i=>(g i).1) z (fun _ _ h=>Fin.ext (g.injective (sX h))) (fun i=>(g i).2.1) b j,
  fun{a} ha h0=>by
   have⟨z,b,d⟩:=nz ha.2.2;have c:=g3 ((eF (bh ((H.continuous.comp (ac _)).add ((H.continuous.comp (ac _)).const_smul I)) cT)).mpr (by rintro _ ⟨t,rfl⟩;simpa[cX,C,h0] using xW (b x f) t) (e.superset (eC (X _ (Real.pi/f0 a a) ha.1)))) (xW (b a ha.1) _);rw[dD _ (inner_self_ne_zero.mpr ha.2.1),exp_pi_mul_I,neg_one_smul]at c
   exact d (by simpa[<-two_smul J] using add_eq_zero_iff_eq_neg.mpr c)⟩
lemma fX {A:S m}:Mx G A->∀{b:b8 G}(d:f8 b){f},sA m (f9 (cn G A)) f=A->∀{a},
 a∈sA m b d->closure (range fun t:Y=>B G (t•a))=cn G A->∀{g:G},C g⁻¹ a∈sA m b d->∃h∈b,g*h∈f9 (cn G A):=by
 intro o b d f c a l j g n;have:=tG m G;let e:=sA m b d;let y:=C g⁻¹ a;have⟨q,k,_⟩:=cN (m:=m) d
 have⟨h,i,p⟩:=(bE q).exists_isMinOn ⟨1,one_mem _⟩
  ((ac a).inner (𝕜:=Y) (cT (y:=y))).continuousOn
 have z:Q G a (C h⁻¹ y)=0:=(C h).injective (by
  rw[aa,gI,h6];exact ext_inner_right Y fun v=>by
   let u:=al e v;rw[db,<-ao (K:=e) v,c5,show inner Y _ (eᗮ.starProjection v)=0 from dc (aP fun s=>sG (sG (k i) l s) n) (al eᗮ v).2,h7]
   have x:=IsLocalMin.hasDerivAt_eq_zero
    (oF fun s=>by simpa[W,a1,am] using p (bd (eC (X _ s u.2)) i))
    ((dZ (G:=G) u.1 (C h a)).inner Y (dL 0 y))
   rwa[inner_zero_right,zero_add,au,ak u.1,c7,<-au,<-c6,<-ak]at x)
 exact⟨h,k i,nS fun _ v=>c▸jL f j (c.symm▸by
  rw[mul_inv_rev,am]
  exact o _ fun u w=>(az u _).mpr fun s t=>(eF (bh (continuous_mul_const _) (cZ _))).mpr (by
   rintro _ ⟨r,rfl⟩;exact(az _ _).mp z r t) (j.superset (eC (X _ s w)))) v⟩
lemma aX:∀{c:S m},Ab G c->(∀C9:S m,Ab G C9->f3 C9≤f3 c)->Mx G c:=fun{c} b
 x v h=>by_contra fun n=>not_lt.mpr (x (c⊔span Y {v}) fun _ p _ q=>by
  rcases mem_sup.mp p,mem_sup.mp q with⟨⟨a,g,_,i,rfl⟩,d,f,_,s2,rfl⟩
  rcases mem_span_singleton.mp i,mem_span_singleton.mp s2 with⟨⟨_,rfl⟩,_,rfl⟩
  simp[b a g d f,h a g,ak v d,h d f,af])
 (finrank_lt_finrank_of_lt (k3 le_sup_left fun e=>n (e▸mem_sup_right (mem_span_singleton_self v))))
lemma pP {d} (u v:E d):O (H u-I•H v)=u:=by simp[rT,rI,iT]
lemma pJ {d} (u v:E d):pI (H u-I•H v) = -v:=by simp[iT,iI,rT]
lemma wC {A:S m}:let f:=Rt G A;Ab G A->Mx G A->∀{t},(∀{a},f a->f0 a t≠0)->∀{K9:b8 G}{W},let F:=sA m K9 W;let y:=sW G A F
 A≤F->∀{k},f3 Fᗮ=4*k->∃(aM:Fin (2*k)->E m) (BM:oB (Fin (2*k)×Bool) Y Fᗮ),cu aM∧(∀j,f (aM j)∧ let z:=H (BM (j,false)).1 - I•H (BM (j,true)).1
   z∈wt G A (aM j)∧z≠0)∧
  (∀v,(f v∧0<f0 v t)∧¬y v↔∃j,aM j=v)∧∀{a b},f a->f b->f (a+b)->y a->y b->y (a+b):=by
 intro f ab P t rg K9 W d y C k fM;have⟨sM,aM,BM,Q⟩:=dW ab P t dᗮ (orthogonal_le C) fun u B w hw=>(ee d _).mpr fun v T=>(au u w v).trans (by rw[de (aP fun s=>sG (C B s) T) hw,k1])
 obtain rfl:sM=2*k:=Nat.eq_of_mul_eq_mul_right two_pos (g3 (by
  simpa[d,fM,card_bool] using aw BM.toBasis:4*k=_) (by ring))
 have n (j):=(Q j).1;have x (j):=(Q j).2.2;let l (j):=H (BM (j,false)).1 - I•H (BM (j,true)).1;have mp (j):=k3 (Q j).2.1 (rg (n j)).symm;have X:=BM.orthonormal;have r (j):l j≠0:=fun h=>X.ne_zero (j,false) (sX (by simpa[l,pP] using D O h))
 have U {j z} (c:z∈wt G A (aM j)) (ho:inner J (l j) z=0):z=0:=
  let⟨q,e⟩:=w1 P (n j) (x j) (r j) c
  (by simpa[e,c2,l] using ho:q=0∨_).elim (by simp[e,·]) (by simp[e,·])
 exact⟨aM,BM,fun i j e=>by_contra fun ne=>r i (U (e▸(x i)) (by
   have o (u v):f0 (BM (j,u)).1 (BM (i,v)).1=0:=X.2 fun h=>ne (Prod.mk.inj h).1.symm
   simp[l,c9,c8,c3,c2,nT,o])),fun j=>⟨n j,x j,r j⟩,fun v=>⟨fun⟨⟨hr,hx⟩,hs⟩=>by_contra fun no=>hs (by
    have⟨z,c,g⟩:=nz hr.2.2
    have V {u} (B:∀p,f0 (BM p).1 u=0):u∈d:=by
     have u0:(dᗮ.starProjection u:E m)=0:=cS (BM.repr.map_eq_zero_iff.mp (by
      ext p;simpa[eJ BM] using B p))
     rw[<-ao (K:=d) u,u0,h7];exact(al d u).2
    have ir (p):f2 (H (BM p).1) z=0:=by
     have N:=wO (n p.1).1 hr.1 (fun h=>no ⟨p.1,h⟩) (x p.1) c
     have L:=wO (eu (n p.1).1) hr.1 (fun h=>by
      linarith [show 0 < -f0 (aM p.1) t by simpa[<-h] using hx,mp p.1]) (jW (x p.1)) c
     rw[jQ,pP,pJ]at L;simp only[k4,c9,c3,c6,conj_I]at N L
     rcases p with⟨i,_|_⟩
     exacts [by
      linear_combination (N+L)/2,by linear_combination -I*(N-L)/2+f2 (H (BM (i,true)).1) z*
       I_sq]
    have M (p):=cK z▸ir p;simp only[c5,c2,nT]at M
    exact⟨z,c,g,V fun p=>by simpa using D re (M p),
     V fun p=>by simpa using D im (M p)⟩),fun⟨j,e⟩=>e▸⟨⟨n j,mp j⟩,fun⟨z,c,g,zr,zi⟩=>g (U c (by
    rw[cK z];simp[l,c9,c5,c3,c2,nT,de zr (BM _).2,de zi (BM _).2]))⟩⟩,fun ha hb rb ⟨z,c,r,zr,zi⟩ ⟨q,hq,qn,qr,qi⟩=> have hS {u v} (B:u∈d) (T:v∈d):=aP fun s=>sG (B s) T
   ⟨_,cW c hq,rO P ha hb rb c r hq qn,by
    change O (_+I•_)∈_;rw[aZ,rI,xR,xJ,<-dF];exact er (hS zr qr) (hS zi qi),
    by change pI (_+I•_)∈_;rw[aZ,iI,xJ,xR];exact eo (hS zr qi) (hS zi qr)⟩⟩
def fI (k):Fin (2*k)×Bool≃Fin (4*k):=⟨fun⟨i,b⟩=>⟨2*i.1+cond b 1 0,by
 cases b<;>dsimp<;>omega⟩,fun i=>(⟨i.1/2,by omega⟩,i.1 % 2=1),fun⟨_,b⟩=>Prod.ext (Fin.ext (by cases b<;>dsimp<;>omega)) (by cases b<;>simp),fun i=>Fin.ext (by by_cases h:i.1 % 2=1<;>simp[h]<;>omega)⟩
open Matrix Equiv LinearMap in
lemma bD:∀{d V9}[d8 V9][Module Y V9](f:V9→ₗ[Y]V9),0<f.det->∀(c:Basis (Fin d×Bool) Y V9)(p:Perm (Fin d))(r:Fin d->Bool)(a b:Fin d->Y),(∀j,f (c (j,false))=a j•c (p j,false)+b j•c (p j,true))->(∀j,f (c (j,true))=(if r j then(1:Y) else -1)•(-(b j•c (p j,false))+a j•c (p j,true)))->Even (g5.filter (¬r ·)).card:=fun f h c p r a b q n=>by
 let g (j):Y:=if r j then 1 else -1
 let k:Bool≃Fin 2:=⟨(cond · 1 0),(·≠0),fun x=>by cases x<;>rfl,fun i=>by fin_cases i<;>rfl⟩
 let e:=c.reindex ((prodComm _ _).trans (k.prodCongr (.refl _)));let M (j):=!![a j,-g j*b j;b j,g j*a j]
 have u (x:Fin 2) (j):f (e (x,j))=M j 0 x•e (0,p j)+M j 1 x•e (1,p j):=by
  fin_cases x<;>cases hr:r j<;>simp[e,k,q,n,g,M,hr,aQ]
 rw[<-LinearMap.det_toMatrix e,show toMatrix e e f=(blockDiagonal M).submatrix (prodCongrRight fun _=>p.symm) _root_.id from Matrix.ext fun⟨x,i⟩ ⟨_,j⟩=>by
   by_cases l:p.symm i=j<;>fin_cases x<;>
    simp[toMatrix_apply,u,Finsupp.single_apply,p.eq_symm_apply.symm.trans eq_comm,l,blockDiagonal_apply],
  det_permute,Perm.sign_prodCongrRight,Fin.prod_univ_two,Int.units_mul_self,Units.val_one,
   Int.cast_one,k5,det_blockDiagonal]at h
 simp only[show ∀j,(M j).det=g j*(a j^2+b j^2) from fun _=>by
  simp[M,det_fin_two]
  ring,prod_mul_distrib,g,prod_ite,prod_const_one,k5,prod_const]at h
 exact bC (Nat.even_or_odd _) fun o=>by
  have:=pos_of_mul_pos_left h (prod_nonneg fun _ _=>by positivity);rw[o.neg_one_pow]at this;linarith
lemma eV:∀[cc G]{s}{c A:S m},Mx G A->∀{aM:Fin s->E m}(a:oB (Fin s×Bool) Y c),(∀j,Rt G A (aM j)∧let z:=H (a (j,false)).1 - I•H (a (j,true)).1;z∈wt G A (aM j)∧z≠0)->∀{g:G},(∀u∈A,C g⁻¹ u∈A)->∀(n:∀v∈c,C g v∈c),0<((C g).toLinearMap.restrict n).det->∀(p:Perm (Fin s))(r:Fin s->Bool),(∀j,(if r j
 then C g (aM j) else -C g (aM j))=aM (p j))->Even (g5.filter (¬r ·)).card:=by
 rintro _ _ _ _ k _ a b g o _ t p r l
 let e (j):=H (a (j,false)).1 - I•H (a (j,true)).1
 choose d i using fun j=>w1 k (b (p j)).1 (b (p j)).2.1 (b (p j)).2.2 (w:=if r j then gC g (e j)
  else jC (gC g (e j))) (by
   have f:=(gW o (b j).2.1).1;rw[<-l j];split_ifs<;>[exact f;exact jW f])
 exact bD _ t a.toBasis p r (fun j=>(d j).re) (fun j=>(d j).im) (fun j=>sX (by
   have h:=D O (i j);rw[rS,pP,pJ,di,sub_neg_eq_add]at h
   cases q:r j<;>[rw[if_neg (q▸nofun),jQ,pP,xR,pP]at h;rw[if_pos q,xR,pP]at h]<;>exact h))
  fun j=>sX (by
   have h:=D pI (i j);rw[iR,pP,pJ,di]at h
   cases q:r j
   · rw[if_neg (q▸nofun),jQ,pJ,xJ,pJ,k4,k8]at h
     simpa[q,h,C] using d5 (-((d j).re•(a (p j,true)).1)) _
   · rw[if_pos q,xJ,pJ,k4,bm]at h;simp[h,C])
def rE' (a:S m) (g:G) (c:∀ v∈a,C g v∈a) (b:∀ v∈a,C g⁻¹ v∈a) :
 a≃ₗ[Y]a:=.ofLinearMap ((C g).toLinearMap.restrict c) ((C g⁻¹).toLinearMap.restrict b)
  (lE fun _=>sX (gI g _)) (lE fun u=>sX (by dsimp;simpa only[bQ] using gI g⁻¹ u.1))
lemma nO {A:S m} {r} (c:A ≃ₗᵢ[Y] E r) {e:b8 G} (k:∀ g∈e,∀ u∈A,C g u∈A) :
 let d:=A.subtypeₗᵢ.comp c.symm.toLinearIsometry
 ∃f:e→*f7 r,(∀n x,d (f n x)=C n.1 (d x))∧(∀a,f a=1↔∀u∈A,C a.1 u=u)∧∀(n:e){a},Rt G A a->Rt G
  A (C n.1 a):=by
 intro d;have j:=d.injective;have l (n:e):=k _ (e.inv_mem n.2);have i {v} (h:v∈A):d (c ⟨v,h⟩)=v:=cS (c.symm_apply_apply _);let f:e→*f7 r:=⟨⟨fun n=>⟨c.symm.toLinearEquiv.trans ((rE' A n.1 (k _ n.2) (l n)).trans c.toLinearEquiv),fun x=>(c.norm_map _).trans (((C n.1).norm_map _).trans (c.symm.norm_map x))⟩,iE fun x=>j ((i _).trans (cF a1 _))⟩,fun a b=>iE fun x=>j ((i _).trans ((cF (am a.1 b.1) _).trans ((i _).trans (D (C a.1) (i _))).symm))⟩;have u (n x):d (f n x)=C n.1 (d x):=i _
 exact⟨f,u,fun a=>⟨fun h v o=>by rw[<-i o,<-u a,h];rfl,
   fun h=>iE fun x=>j ((u a x).trans (h _ (c.symm x).2))⟩,fun n _ ha=>⟨k _ n.2 _ ha.1,fun h=>ha.2.1 ((C n.1).map_eq_zero_iff.mp h),let⟨_,hz,zn⟩:=nz ha.2.2;let w:=gW (l n) hz;bN w.1 (w.2 zn)⟩⟩
end LG
lemma qF:∀{G X9}[Group G][DecidableEq X9]{b:b8 G}[Fintype (G⧸b)](u:G⧸b->X9),(∀n a,u (ek (n*a))=u (ek n)↔ u (ek a)=u (ek 1))->∀v:X9->Y,
 ((g5.filter (u ·=u (ek 1))).card:Y)*∑y∈g5.image u,v y=∑q,v (u q):=by
 rintro G _ _ _ b _ u c v;let f (x):=g5.filter (u ·=u (ek x))
 rw[<-sum_fiberwise_of_maps_to (g:=u) fun _ _=>dO _ (mU _),mul_sum];refine sum_congr rfl fun _ hy=>?_;obtain⟨q,_,rfl⟩:=bV.mp hy
 obtain⟨n,rfl⟩:=q.exists_rep
 rw[sum_congr rfl fun _ z=>D v (dQ.mp z).2,sum_const,nsmul_eq_mul,show(f 1).card=(f n).card by
   rw[<-card_coe,<-card_coe]
   exact card_congr ((toPerm n:Perm _).subtypeEquiv fun q=>Quotient.inductionOn q fun a=>by
     simp only[f,dQ,mU,true_and];exact(c n a).symm)]
abbrev nM {k} (M:CM (4*k)) (b:Bool):CM (4*k):=⟨(eB M),fun x=>if b then
 M.orient x else -M.orient x,fun x=>
   let⟨e,he,U9,uo,xU,Ue,o,ho⟩:=bK M x
   ⟨e,he,U9,uo,xU,Ue,if b then o else -o,fun y hy f hf=>by
    cases b;exacts [((M.orient y).map_neg f).trans (D (-·) (ho y hy f hf)),ho y hy f hf]⟩⟩
lemma nR {k} {a:aA Y} (M:CM (4*k)) (b) (h:fy k (nM M b)∈a) :
 fy k M∈a:=by
 have p:PreservesSmoothOrientation (nM M b).orient (nM M b).orient id:=⟨cL,fun _=>⟨.refl _ _,by
  rw[eb];rfl,by rw[aD];rfl⟩⟩
 cases b
 · rwa[eR (M:=nM M false) (N:=M) ⟨id,bijective_id,p⟩,neg_mem_iff]
 · rwa[<-dX (N:=M) id bijective_id p]
lemma wQ:∀{r d}[DecidableEq (E r)]{O g:Finset (E r)}{c:Fin d->E r},cu c->O\g=Finset.image c
 .univ->(∀j,-c j∉O)->(∀{x},x∈g-> -x∈g)->(∀j,c j∈O∧c j∉g)->∀{u:f7 r},(∀j,u (c j)∉O-> -u (c j)∈O)->(∀x∈g,u⁻¹ x∈g)->∃p:Perm (Fin d),∀j,(if u (c j)∈O then u (c j) else -u (c j))=c (p j):=by
 rintro r _ _ O g c o A z v s u w t
 let y (j):=if u (c j)∈O then u (c j) else -u (c j)
 choose f k using fun j=>bV.mp (A▸show y j∈O\g by
  have l:u (c j)∉g:=fun h=>(s j).2 (u.symm_apply_apply (c j)▸t _ h);dsimp[y];split_ifs with n<;>rw[g4]
  exacts [⟨n,l⟩,⟨w j n,fun h=>l (k8 (u _)▸v h)⟩])
 refine⟨.ofBijective f (Finite.injective_iff_bijective.mp fun i j e=>?_),fun _=>(k _).2.symm⟩
 have h:=(k i).2.symm.trans ((D c e).trans (k j).2);have q {a b} (r:u (c a) = -u (c b)):=z b (u.injective (r.trans (k4 u _).symm)▸(s a).1);dsimp[y]at h;split_ifs at h;exacts [o (u.injective h),(q h).elim,(q h.symm).elim,o (u.injective (neg_inj.mp h))]
lemma mC:∀{k:Z},1≤k->∀(c0:aA Y),(∀(P9:eX k)(x:E P9.x2),(∀a∈P9.x3,f0 a x≠0)->eT P9 x∈c0)->zH k c0:=fun{k} hk c0 e1=>by
 classical
 rintro M ⟨o⟩ m G _ _ _ _ _ _ _ _ _ ht;let K9:=d9 G o
 have⟨hK,D9,dv,kd,kv,fM,bj⟩:=hS (m:=m) M ht o;let S0:=sA m K9 hK;have⟨A,b0,ab,e7⟩:=mA G S0;have⟨AG,_,b2,e0⟩:=mA (m:=m) G ⊤
 rcases lt_or_eq_of_le (e0 A le_top ab) with lt|eq
 · have⟨e,c,_,_,eA,ep,xc,_⟩:=mT b2 (aX b2 fun B9=>e0 B9 le_top)
   have⟨sm,a0,ad',pr,vl⟩:=tA M e (fun i j=>b2 _ (eA i) _ (eA j)) ep c o dv kv
   rw[dV hk M ⟨_,fun u x=>B G (∑j,u.ofLp j•e j)•x,sm,a0,ad',pr,f4 c,∅,fun x _ hv=> let⟨g,eg⟩:=ht.exists_smul_eq o x
    not_lt.mpr (e7 (AG.map (C g⁻¹).toLinearMap) (fun _ ⟨_,N,e⟩=>e▸jL hK xc (vl g (eg.symm▸hv)) N) (by rintro _ ⟨u,N,rfl⟩ _ ⟨v,hv,rfl⟩;dsimp;rw[<-aa,b2 u N v hv,h6]))
     (by rwa[f3,(C g⁻¹).toLinearEquiv.finrank_map_eq]),nofun,fun _ _=>1,nofun,nofun⟩,fq,Finset.sum_empty];exact c0.zero_mem
 have mx:=aX ab fun B9 b=>eq▸e0 B9 le_top b;have d4 (g:G) (x:eB M):=dA m (4*k) g x;let T9:=cn G A;let r:=f3 A;have TK:=(Subgroup.closure_mono (image_mono b0)).trans (cN (m:=m) hK).2.1;have⟨e,c,nc,e6,eA,ep,xc,nm,e4,e3⟩:=mT ab mx;let x1:=∑j,c j•e j;have xA:x1∈A:=sum_mem fun _ _=>X A _ (eA _);have⟨rF,rg⟩:=rG xA xc;let br:A≃ₗᵢ[Y]E r:=(sB Y A).repr;let H:=A.subtypeₗᵢ.comp br.symm.toLinearIsometry;have ip:=H.inner_map_map;have ij:=H.injective;have ib {v} (h:v∈A):H (br ⟨v,h⟩)=v:=cS (br.symm_apply_apply _);let S:=br ⟨x1,xA⟩;let V:=(rF.preimage ij.injOn).toFinset;have mr {x}:x∈V↔Rt G A (H x):=Finite.mem_toFinset _;have P {x}:=(mr (x:=x)).mp
 have nr {x} (h:x∈V) : -x∈V:=let⟨a,b,c⟩:=P h;let⟨_,d,f⟩:=nz c
  mr.mpr (H.map_neg x▸⟨eu a,a7.mpr b,bN (jW d) (jZ f)⟩)
 let sR:=V.filter fun x=>sW G A S0 (H x);let L:=V.filter (0<f0 · S)
 have sn {x} (h:x∈sR) : -x∈sR:=let⟨a,z,hz,zn,u,v⟩:=dQ.mp h
  dQ.mpr ⟨nr a,jC z,H.map_neg x▸jW hz,jZ zn,u,eu v⟩
 have ix (x):f0 x S=f0 (H x) x1:=g3 (ip x S) (by rw[ib xA]);have rr {x} (h:x∈V):f0 x S≠0:=(ix x).symm▸rg (P h)
 have pf {x} (h:x∈V):x∉L↔-x∈L:=by
  rw[dQ,dQ,and_iff_right h,and_iff_right (nr h),show f0 (-x) S=_ from c6 x S,neg_pos,not_lt,(rr h).le_iff_lt]
 have⟨aM,U,ai,m0,cp,sK⟩:=wC ab mx rg b0 fM;have r0 (j):=(m0 j).1;have w2 (j):=(m0 j).2.1;let bM (j):=br ⟨aM j,(r0 j).1⟩;have bi:cu bM:=fun _ _ e=>ai (by have:=D H e;rwa[ib,ib]at this)
 let qR:=L\sR;have cq:qR=Finset.image bM .univ:=Finset.ext fun x=>by
  rw[g4,dQ,dQ,bV,mr,ix]
  exact⟨fun⟨h,s⟩=>let⟨j,e⟩:=(cp _).mp ⟨h,fun q=>s ⟨h.1,q⟩⟩;⟨j,mU j,ij (by rwa[ib])⟩,
   fun⟨j,_,e⟩=>let⟨h,s⟩:=(cp (H x)).mpr ⟨j,by rw[<-e,ib]⟩;⟨h,fun q=>s q.2⟩⟩
 have:=tG m G;let NG:=f9 T9;let ZG:=Subgroup.centralizer (T9:Set G);let Q9:=NG⧸(ZG⊓K9).subgroupOf NG
 let _:=@ofFinite Q9 (by
  have⟨_,_,wo,e5,sb⟩:=(cN (m:=m) nc).2;have:=a6.mp (bE nc)
  exact @finite_of_compact_of_discrete _ _ Quotient.compactSpace (discreteTopology_iff.mpr (oH ((ZG⊓K9).subgroupOf NG) (wo.preimage cU) e5 fun b hb=>by
    have q:b.1∈T9:=D (b.1∈cn G ·) e3▸sb ⟨hb,b.2⟩
    exact⟨fun _ a=>e6 _ a _ q,TK q⟩).1))
 let mk:NG->Q9:=ek;have ni (n:NG):=nm _ (NG.inv_mem n.2)
 rcases nO br nm with⟨K,ra,rk,nt⟩
 let gQ:Q9->_:=Quotient.lift K fun a b h=>eq_of_inv_mul_eq_one (map_inv K a▸k7 K a⁻¹ b▸(rk _).mpr ((e4 _).mp (leftRel_apply.mp h).1))
 let T:Q9->_:=Quotient.lift (·.1•o) fun a b h=>by
  rw[<-h3 a.1 b.1,aN];exact D (a.1•·) (leftRel_apply.mp h).2.symm
 let uQ:Finset Q9:=.univ;let wG:=uQ.image gQ;let fx:=uQ.image T;let wH:=(uQ.filter (T ·=o)).image gQ
 have qI {Y9} (u:Q9->Y9) {y}:y∈uQ.image u↔∃n:NG,u (mk n)=y:=⟨by
  rintro h;rcases bV.mp h with⟨q,_,rfl⟩;obtain⟨n,rfl⟩:=q.exists_rep;exact⟨n,rfl⟩,
   fun⟨n,e⟩=>e▸dO u (mU _)⟩
 have mG:=@qI _ gQ;have mF:=@qI _ T
 have mH {w}:w∈wH↔∃n:NG,n.1∈K9∧K n=w:=⟨by
  rintro h;rcases bV.mp h with⟨q,m,rfl⟩;obtain⟨n,rfl⟩:=q.exists_rep;exact⟨n,(dQ.mp m).2,rfl⟩,
   fun⟨n,h,e⟩=>e▸dO gQ (dQ.mpr ⟨mU (mk n),h⟩)⟩
 let De:S0ᗮ≃ₗ[Y]E (4*k):=.ofBijective ((g1 D9).comp S0ᗮ.subtype) bj;let is:=fI k;let B0:=(U.toBasis.reindex is).map De;let ob:=if B0.orientation=M.orient o then true else false;let N9:=nM M ob;refine nR M ob ?_
 have wm (u) (N:u∈wG) (x) (F:x∈V):u x∈V:=
  let⟨n,e⟩:=mG.mp N;mr.mpr (e▸(ra n x).symm▸nt n (P F))
 have ws (u) (N:u∈wH) (x) (F:x∈sR):u x∈sR:=by
  obtain⟨n,nk,rfl⟩:=mH.mp N;have⟨y,z,hz,zn,a,b⟩:=dQ.mp F;exact dQ.mpr (let w:=gW (ni n) hz;⟨mr.mpr ((ra n x).symm▸nt n (P y)),_,(ra n x).symm▸w.1,w.2 zn,xR (aL n.1) z▸sG nk a,xJ (aL n.1) z▸sG nk b⟩)
 have wi (u) (h:u∈wH):=
  let⟨a,k,e⟩:=mH.mp h;mH.mpr ⟨a⁻¹,K9.inv_mem k,e▸map_inv K a⟩
 have hg:wH⊆wG:=fun _ h=>let⟨n,_,e⟩:=mH.mp h;mG.mpr ⟨n,e⟩;have bS (j):=g4.mp (cq.symm▸dO bM (mU j));have bR (j):=filter_subset _ _ (bS j).1
 have wp {u} (N:u∈wH):=wQ bi cq (fun j h=>(pf (bR j)).mpr h (bS j).1) sn bS
  (fun j=>(pf (wm u (hg N) _ (bR j))).mp) (ws _ (wi u N))
 have fc:=(Fintype.card_fin (4*k)).trans (finrank_euclideanSpace_fin (𝕜:=Y)).symm
 have ev (w) (hw:w∈wH):Even (qR.filter (w ·∉L)).card:=by
  have⟨p,hp⟩:=wp hw;obtain⟨n,nk,rfl⟩:=mH.mp hw;rw[cq,filter_image,dB _ bi]
  simpa only[h5,decide_eq_true_eq] using eV mx U m0 (ni n) (fun _=>(kd nk).1) (by
   let W:E (4*k)≃ₗ[Y]E (4*k):=sE m n.1 o;let o0:Orientation Y (E _) _:=N9.orient o;rw[<-LinearMap.det_conj _ De,show _ ∘ₗ _ ∘ₗ _=(b4 W) from lE fun v=>g3 ((kd nk).2 (De.symm v).1) (D W (De.apply_symm_apply v))]
   exact(o0.map_eq_iff_det_pos W fc).mp ((xP N9 n.1 o).trans (show _=o0 from nk.symm▸rfl))) p (fun j=>K n (bM j)∈L) fun j=>by
    have h:=D H (hp j);rw[apply_ite H,k4,ra n,ib]at h;simpa only[decide_eq_true_eq,bM,ib] using h
 have mR {x} (ha:Rt G A (H x)) {z} (hz:z∈wt G A (H x)) (hn:z≠0) (y):=ij ((ra ⟨_,(rM mx ha hz hn).1⟩ y).trans (((rM mx ha hz hn).2 (H y) (br.symm y).2).trans (by
  change fC _ _=H (fC x y);simp only[fC,ip,map_sub,aS])))
 have e2 (x) (F:x∈V):∃u∈wG,∀y,u y=fC x y:=
  let⟨_,hz,nz'⟩:=nz (P F).2.2;⟨_,mG.mpr ⟨_,rfl⟩,mR (P F) hz nz'⟩
 have o1:=mH.mpr ⟨1,K9.one_mem,K.map_one⟩;let act (u:E r) (x:eB M):=B G (∑j,u.ofLp j•e j)•x;have⟨sm,a0,ad',pd,vl⟩:=tA N9 e (fun i j=>ab _ (eA i) _ (eA j)) ep c o dv kv;let np (p):NG:=if h:p∈fx then(mF.mp h).choose else 1;have c1 {p} (h:p∈fx):(np p).1•o=p:=by dsimp only[np];rw[dif_pos h];exact(mF.mp h).choose_spec
 let O (p j):=f0 (K (np p) (bM j)) S
 have bg:=dV hk N9
  ⟨r,act,sm,a0,ad',pd,f4 c,fx,fun x F hv=>by
    obtain⟨g,rfl⟩:=ht.exists_smul_eq o x;have⟨h,e8,hn⟩:=fX mx hK e3 (b0 xA) xc (vl g hv)
    exact F (mF.mpr ⟨⟨g*h,hn⟩,(aN g h o).trans (D (g•·) e8)⟩),
   fun _ hp u=>by
    obtain⟨n,rfl⟩:=mF.mp hp;change B G _•n.1•o=_;rw[<-aN,<-h3 n.1 (B G _),dg n.1,aN];have q:∑j,u.ofLp j•e j∈A:=sum_mem fun _ _=>X A _ (eA _);have q2:=(dy.mp (NG.inv_mem n.2) _).mp (eC q)
    rw[bQ]at q2;exact D (n.1•·) (show _•o=o from TK q2),
   O,fun _ _ j=>rr (wm _ (mG.mpr ⟨_,rfl⟩) _ (bR j)),fun p hp=>by
     let n:=np p;let s0:E (4*k)≃ₗ[Y]_:=sE m n.1 o;let b:=B0.map s0
     have no:B0.orientation=N9.orient o:=by
      dsimp only[N9,ob,nM];by_cases h:B0.orientation=M.orient o
      · rw[if_pos h,if_pos rfl];exact h
      · rw[if_neg h,if_neg nofun];exact(Orientation.eq_or_eq_neg _ _ fc).resolve_left h
     refine⟨b,c1 hp▸(B0.orientation_map _).trans ((D _ no).trans (xP N9 n.1 o)),fun j _=>?_⟩
     let y:=C n.1⁻¹ x1;have yA:=(ni n) x1 xA
     have an:f0 (aM j) y=O p j:=g3 (bO (C n.1) (aM j) y)
      (by rw[gI n.1,<-ib (r0 j).1,<-ra];exact(ix _).symm)
     have bo:=U.orthonormal
     have e9 (w:S0ᗮ) (l):b.repr (s0 (De w)) l=f0 (U (is.symm l)).1 w.1:=by
      simp only[b,B0,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Basis.repr_reindex_apply,U.coe_toBasis_repr_apply,eJ U];rfl
     have fe (t:Y):act (t•f4 c)∘(n.1•·)=(n.1•·)∘(B G (t•y)•·):=d6 fun _=>by
       dsimp[act,y,x1];rw[<-aS,<-gJ,bQ,aN,aN,smul_inv_smul,smul_sum];simp only[aQ];rfl
     have dr (i a r0) (h:Q G y (U i).1=r0•(U a).1):co (fun t:Y=>(b.repr (dR (act (t•f4 c)) p (b (is i))): _->Y)) (Pi.single (is a) r0) 0:=hasDerivAt_pi.mpr fun l=>bz (bx ((dL (0:Y) (U (is.symm l)).1).inner Y (dZ (G:=G) y (U i).1)) (oF fun t=>by
       have gK:=b0 yA t;let b1:=U i;have h0:=cB o (d4 n.1 _) (d4 (B G (t•y)) o);rw[<-fe t]at h0
       exact(D (fun v=>b.repr v l) (by
        rw[<-c1 hp,show b (is i)=s0 (De b1) from D (s0∘De) ((U.toBasis.reindex_apply is _).trans (D U (is.symm_apply_apply i)))]
        exact(cF (g3 (cB o (d4 _ _) (d4 n.1 o)) h0) (De b1)).trans (by
         rw[show _•o=o from gK];exact D s0 ((kd gK).2 b1.1)))).trans
        (e9 ⟨_,(kd gK).1 b1.2⟩ l))) (by
      rw[db,h7,h,rR,Pi.single_apply];split_ifs with el
      · rw[el,is.symm_apply_apply,<-coe_inner,ah,bo.1,one_pow,aY]
      · rw[<-coe_inner,bo.2 (by rintro rfl;exact el (is.apply_symm_apply l).symm),mul_zero])
     have⟨u1,u2⟩:=mE.mp (w2 j) y yA;rw[pP,pJ,di,dh,k8,an]at u1;rw[pJ,pP,k4,an,bm,<-dh]at u2
     exact⟨dr (j,false) (j,true) _ u1,dr (j,true) (j,false) _ u2⟩⟩
 let tm (w:f7 r):=(∑x∈qR,f0 (w x) S^(2*k))/∏x∈qR,f0 (w x) S;let rs (p):=(∑j,O p j^(2*k))/∏j,O p j
 have cf:=qF T (fun n a=>show(n.1*a.1)•o=n.1•o↔a.1•o=(1:G)•o by
  rw[aN,smul_left_cancel_iff,aT]) rs
 rw[show T (mk 1)=o from aT G o,show(uQ.filter _).card=wH.card from(r_3 fun x h1 y h2=>Quotient.inductionOn₂ x y (fun a b h1 h2 e=>QuotientGroup.eq.mpr ⟨(e4 _).mpr ((rk (a⁻¹*b)).mp (by
   rw[k7,map_inv,inv_mul_eq_one];exact e)),(aN a.1⁻¹ b.1 o).trans ((D (a.1⁻¹•·) (dQ.mp h2).2).trans (bc.mpr (dQ.mp h1).2.symm))⟩) h1 h2).symm,sum_congr (g:=fun q=>tm (gQ q)) rfl fun q _=>Quotient.inductionOn q fun n=>by
   let p0:=T (mk n);let n0:=np p0;let u:=K (n0⁻¹*n);let w:=K n0;have N:u∈wH:=mH.mpr ⟨n0⁻¹*n,(aN n0.1⁻¹ n.1 o).trans (bc.mpr (c1 (mF.mpr ⟨n,rfl⟩)).symm),rfl⟩;have⟨p,hp⟩:=wp N;have ef:=ev u N;rw[cq,filter_image,dB _ bi]at ef
   have sg (j):f0 (w (u (bM j))) S=(if u (bM j)∉L then -1 else 1)*f0 (w (bM (p j))) S:=by
    rw[<-hp j];by_cases h:u (bM j)∈L<;>simp[h]
   dsimp[rs,O,n0,w,tm]
   rw[show gQ _=u.trans w from show K n=w*u by rw[<-k7,h3],
    cq,sum_image bi.injOn,prod_image bi.injOn]
   exact congrArg₂ (·/·) (g3 (Equiv.sum_comp p (O p0 ·^(2*k))) (sum_congr rfl fun j _=>by
      dsimp;rw[sg];split_ifs<;>[rw[k5];rw[pow_mul,pow_mul,neg_one_mul,neg_sq]]))
    (Eq.symm (by dsimp;simp only[sg,prod_mul_distrib,prod_ite,prod_const,one_pow,ef.neg_one_pow,k5];exact Equiv.prod_comp p (O p0))),
   <-qF gQ (fun n a=>show K (n*a)=K n↔K a=K 1 by
    rw[k7,mul_eq_left,map_one]) tm]at cf
 have wn:(wH.card:Y)≠0:=Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,o1⟩).ne'
 rw[bg,fq,(mul_left_cancel₀ wn (cf.trans ((D (_*·) (mul_inv_cancel_left₀ wn _).symm).trans (mul_left_comm _ _ _)))).trans (nsmul_eq_mul _ (_:Y)).symm]
 let P9:eX k:=⟨r,V,fun h=>(P h).2.1 (h6 H),fun _=>nr,fun _ F _ hq ax=>r1 mx (P F) hq (aS H _ _▸P ax),fun _ F _ hy=>by rw[<-ip,<-ip];exact dI mx (P F) (P hy),
   fun _ F _ hy=>let⟨_,N,e⟩:=e2 _ F
   e _▸wm _ N _ hy,sR,filter_subset _ _,fun _=>sn,fun _ F _ hy xy=>dQ.mpr ⟨xy,(aZ H _ _).symm▸sK (P (dQ.mp F).1) (P (dQ.mp hy).1) (aZ H _ _▸P xy) (dQ.mp F).2 (dQ.mp hy).2⟩,L,filter_subset _ _,fun
    _ h=>(not_iff_comm.mp (pf h)).symm,fun x F y hy xy=>dQ.mpr ⟨xy,by
    rw[show f0 (x+y) S=_ from c4 x y S]
    exact add_pos (dQ.mp F).2 (dQ.mp hy).2⟩,
   (D card cq).trans ((dB _ bi).trans (Finset.card_fin _)),wG,wH,mG.mpr ⟨1,K.map_one⟩,fun _ a _
    b=>let⟨x,r⟩:=mG.mp a;let⟨y,s⟩:=mG.mp b;mG.mpr ⟨x*y,r▸s▸k7 K x y⟩,fun _ a=>let⟨x,r⟩:=mG.mp a
   mG.mpr ⟨x⁻¹,r▸map_inv K x⟩,wm,fun _ N x ho=>let⟨n,e⟩:=mG.mp N
   e▸ij ((ra n x).trans (zO ab mx n.1 (br.symm x).2 fun a ha=>(rK a (H x)).trans (by
    rw[<-ib ha.1];exact(ip x _).trans (ho _ (mr.mpr (by rwa[ib])))))),e2,o1,
   fun _ a _ b=>let⟨x,h⟩:=mH.mp a;let⟨y,g⟩:=mH.mp b
   mH.mpr ⟨x*y,K9.mul_mem h.1 g.1,h.2▸g.2▸k7 K x y⟩,wi,hg,ws,fun _ F=>let⟨z,h⟩:=(dQ.mp F).2
   ⟨_,mH.mpr ⟨_,X S0 _ h.2.2.1 _,rfl⟩,mR (P (dQ.mp F).1) h.1 h.2.1⟩,ev⟩
 exact c0.nsmul_mem (e1 P9 S fun _=>rr) _
end S2
end S2_
lemma aC {k:ℕ} (hk:1≤k)
    (S:AddSubgroup ℝ)
    (hr:∀(P:eX k) ξ,(∀ α∈P.x3,inner ℝ α ξ≠0)->eT P ξ∈S)
    (M:ru (4*k)) (hM:IsCompactHomogeneous M):
    fy k M∈S:=
  S2_.rN S (S2_.mC hk S hr) M hM
namespace S3_
section
open Finset Polynomial Equiv
open scoped RealInnerProductSpace
open Function (Injective)
open Fintype (card)
variable {r:ℕ} {I:Type*} [Fintype I] [DecidableEq I]
abbrev w1_1:=fv
abbrev w1_2:=@fC
alias w1_7:=Nat.Prime
abbrev w1_u:=(univ:Finset I).erase
abbrev w1_x:Finset (I×I):=(univ×ˢuniv).filter fun q=>q.1≠q.2
alias ⟨oy,w1_b⟩:=mem_filter
alias ⟨n4,o8⟩:=mem_sdiff
alias ⟨w1_5,p'⟩:=mem_inter
alias ⟨_,pO⟩:=prod_ne_zero_iff
alias w1_A:=congr_arg
alias w1_j:=sL
alias t6:=sN
alias t9:=tp
alias w1_E:=LinearIsometryEquiv.ext
alias pl:=card_inter_add_card_sdiff
alias t7:=mul_left_cancel₀
alias os:=div_eq_mul_inv
alias w1_F:=filter_subset
alias w1_R:=add_sum_erase
alias w1_B:=dvd_of_mul_right_dvd
alias t8:=dvd_of_mul_left_dvd
alias w1_M:=tT
alias w1_N:=natDegree_sum_le_of_forall_le
alias w1_T:=mul_div_assoc
lemma w1_s:∀{A B} [AddCommMonoid B] {s:Finset A}{f g:A->B},(∀x∈s,f x=g x)->s.sum f=s.sum g:=sJ rfl
lemma w1_z:∀{d k},d∣2*k+1->d∣(2*k+2).choose (k+1):=fun{_ k} h=>(Nat.Coprime.coprime_dvd_left h (by simp[tw,rZ])).dvd_of_dvd_mul_left (k.succ_mul_centralBinom_succ.symm▸(h.mul_left 2).mul_right _:_∣(k+1)*_)
lemma jo:∀k,w1_1 k∣2*k+1:=fun _=>by
 rw[w1_1,fv];split_ifs<;>apply Nat.gcd_dvd_left
lemma lH:∀k,w1_1 k∣(2*(k:ℤ)+2-4^k).natAbs:=fun _=>by
 rw[w1_1,fv];split_ifs<;>exact(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
lemma jd:∀k,w1_1 k∣(2*k+2).choose (k+1):=(w1_z<|jo ·)
lemma h':∀{k},k%2=0->w1_1 k∣catalan (k+1):=fun h=>by
 simp[fv,h,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)]
lemma hmg7:w1_1 7=3:=rfl
lemma n1p:∀k,(-1:ℝ)^(2*k)=1:=fun _=>by simp[r8]
abbrev Euc (s):=rE s
abbrev oJ (s):=Euc s ≃ₗᵢ[ℝ] Euc s
lemma ipM:∀(u:oJ r) a z,⟪u a,z⟫=⟪a,u.symm z⟫:=fun u _ _=>by
 rw[<-u.symm.inner_map_map,u.symm_apply_apply]
lemma bc {P} :(¬P->False)->P:=Classical.byContradiction
lemma gz:∀{A}{S:Finset A}{f:A≃A},(∀x∈S,f x∈S)->∀{x},x∈S->f.symm x∈S:=fun{_ _ f} h {_} m
 =>by obtain⟨_,_,rfl⟩:=surjOn_of_injOn_of_card_le f h f.injective.injOn tU m;simpa
lemma w1_d:∀{A}{S:Finset A}{f:A->ℝ} (g:A->A),(∀x∈S,g x∈S)->(∀x∈S,g (g x)=x)->(∀x∈S,f (g x)= -f x)->S.sum f=0:=fun g m i n=>sum_involution (fun x _=>g x) (fun x u=>by simp[n x u]) (fun x u o e =>o (by linarith[e▸n x u])) m i
lemma l4:∀(S:Finset (Euc r)),(∀v∈S,v≠0)->∃z,∀v∈S,⟪v,z⟫≠0:=fun S=>by classical exact S.induction (fun _=>⟨0,by simp⟩) fun a S _ i h=>let⟨z,g⟩:=i fun _ m=>h _ (mem_insert_of_mem m)
  let⟨t,n⟩:=Infinite.exists_notMem_finset ((insert a S).image fun v=> -⟪v,z⟫/⟪v,a⟫)
  ⟨z+t•a,fun v m e=>by
   rw[r_6,inner_smul_right]at e;exact n<|mem_image.2 ⟨v,m,(div_eq_iff fun o=>by
    rcases mem_insert.1 m with rfl|m<;>simp_all).2 (by linarith)⟩⟩
def oz (y x a:Euc r):=C ⟪a,y⟫*X+C ⟪a,x⟫
lemma km:∀(y x a:Euc r) t,(oz y x a).eval t=⟪a,t•y+x⟫:=fun _ _ _ t=>by
 simp[oz,r_6,inner_smul_right,rX t]
lemma mO:∀(y x a:Euc r),(oz y x a).natDegree≤ if ⟪a,y⟫=0 then 0 else 1:=fun _ _ _=>by
 rw[oz];split_ifs with h;exacts[by simp[h],natDegree_linear_le]
lemma w1_p:∀{A} (s:Finset A) (a b:A->ℝ),let P:=∏i∈s,(C (a i)*X+C (b i));P.natDegree≤#s/\P.coeff #s=s.prod a:=fun s a b=>have h i _:=@natDegree_linear_le ℝ (a i) (b i) _;⟨(natDegree_prod_le ..).trans (by
  simpa using sum_le_card_nsmul s _ 1 h),by simpa using coeff_prod_of_natDegree_le (s:=s) _ 1 h⟩
lemma w1_k:∀{d},card I=d+1->∀{u:I->ℝ},Injective u->∀{P:ℝ[X]},P.natDegree≤d->∑s,P.eval (u s)/
 ∏j∈w1_u s,(u j-u s)=(-1)^d*P.coeff d:=fun{d} c {u} f {P} h=>by
 have g s:=w1_p (w1_u s) (fun _=> -1) u;dsimp only at g;simp only[show ∀s:I,#(w1_u s)=d by
  simp[c],prod_const,<-sub_eq_neg_add,C_neg,C_1,neg_one_mul]at g;have q:=w1_A (·.coeff d)<|eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P-∑s,C (P.eval (u s)/∏j∈w1_u s,(u j-u s))*∏j∈w1_u s,(C (u j)-X)) f
  (fun i=>by
   simp only[eval_sub,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_X,tx];rw[sS i (fun _ _ n=>by simp[prod_eq_zero (mem_erase.2 ⟨n.symm,mem_univ i⟩)]) (by simp),div_mul_cancel₀ _ (pO fun _ o=>sub_ne_zero.2 (f.ne (ne_of_mem_erase o)))])
  (c▸Nat.lt_succ_of_le ((natDegree_sub_le ..).trans<|max_le h<|w1_N (s:=univ) _ fun s _=>(natDegree_C_mul_le ..).trans (g s).1));simp only[coeff_sub,finsetSum_coeff,coeff_C_mul,(g _).2,<-sI,coeff_zero,tx]at q;rw[q,w1_M,<-r7,<-tw,n1p,sf]
lemma w1_l:∀{d a},card I=d+1->∀{u:I->ℝ},Injective u->a≤d->∑s,u s^a/∏j∈w1_u s,(u j-u s)=if a=
 d then(-1)^d else 0:=fun{_ a} c {_} f h=>by
 simpa[coeff_X_pow,@eq_comm _ a]using w1_k c f (P:=X^a) (by simpa)
structure RSys (r) where
 (R:Finset (Euc r)) (n0:0∉R) (neg:∀a∈R,-a∈R) (red:∀a∈R,∀c:ℝ,0<c->c•a∈R->c=1) (cry:∀a∈R,∀b∈R,∃m:ℤ,2*⟪ b,a⟫=m*⟪a,a⟫) (rf:∀a∈R,∀b∈R,w1_2 a b∈R)
def RSys.IsPos (S:RSys r) (p):=p⊆S.R/\∀a∈S.R,a∈p↔-a∉p
def RSys.IsCl (S:RSys r) (H):=H⊆S.R/\(∀a∈H,-a∈H)/\∀a∈H,∀b∈H,a+b∈S.R->a+b∈H
lemma RSys.ne0:∀(S:RSys r) {a},a∈S.R->a≠0:=fun S {_} h=>(S.n0<|·▸h)
lemma RSys.pos:∀(S:RSys r) {a},a∈S.R->0<⟪a,a⟫:=fun S {_} h=>real_inner_self_pos.2 (S.ne0 h)
def m4 (S:RSys r) (z):=S.R.filter (0<⟪·,z⟫)
lemma ie:∀(S:RSys r) {z},(∀a∈S.R,⟪a,z⟫≠0)->S.IsPos (m4 S z):=fun S {_} h=>⟨w1_F ..,fun a m=>by simpa[m4,m,S.neg a m]using⟨le_of_lt,(lt_of_le_of_ne · (h a m).symm)⟩⟩
lemma w1_c:∀(S:RSys r) {a b},a∈S.R->b∈S.R->∀{c:ℝ},b=c•a->b=a\/b= -a:=fun S {a _} u v {c} h=>by
 rcases lt_trichotomy c 0 with l|rfl|l
 exacts[.inr (by
  rw[h,<-sw c,s6,S.red _ u _ (neg_pos.2 l) (by simpa[h]using S.neg _ v),s3]),(S.ne0 v (by simp[h])).elim,.inl (by simp[h,S.red _ u c l (h▸v)])]
lemma kn:∀{a b:Euc r},a≠0->(¬∃c:ℝ,b=c•a)->⟪b,a⟫^2<⟪a,a⟫*⟪b,b⟫:=fun{a b} h n=>by
 rw[t9,tq,tq,<-mul_pow,sq_lt_sq,<-Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact(norm_inner_le_norm a b).lt_of_ne (mt ((norm_inner_eq_norm_tfae ℝ a b).out 0 2).1 (by tauto))
lemma w1_r:∀a:Euc r,⇑(Submodule.reflection (ℝ ∙ a)ᗮ)=w1_2 a:=fun a=>open Submodule in by
 ext;simp[reflection_orthogonal_apply,reflection_singleton_apply,fC,t9 a,two_nsmul]
 ring
lemma gt:∀{a:Euc r},a≠0->w1_2 a a= -a:=fun{a} _=>w1_r a▸Submodule.reflection_orthogonalComplement_singleton_eq_neg a
lemma gH:∀{a:Euc r},a≠0->∀x,w1_2 a (w1_2 a x)=x:=fun _ _=>by simp[<-w1_r]
def pF {a:Euc r} (h:a≠0) :oJ r:=by
 refine⟨⟨⟨⟨w1_2 a,?_⟩,?_⟩,_,gH h,gH h⟩,?_⟩<;>simp[<-w1_r]
lemma iq:∀(S:RSys r) {q},(∀a∈S.R,⟪a,a⟫=2*q)->∀{a b},a∈S.R->b∈S.R->b≠a->b≠-a->∃m:ℤ,(m= -1 \/m=0\/m=1)/\⟪b,a⟫=m*q:=fun S {q} c {a b} u v e f=>by
 obtain⟨m,g⟩:=S.cry a u b v;rw[c a u,w1_M]at g;have w:=t7 sz g;have l:=kn (S.ne0 u)
  fun⟨_,d⟩=>(w1_c S u v d).elim e f;have:m^2<4:=mod_cast(by
  nlinarith[c a u▸S.pos u,c a u▸c b v▸w▸l]:(m:ℝ)^2<4)
 have: -2<m/\m<2:=⟨by nlinarith,by nlinarith⟩;exact⟨m,by lia,w⟩
def RSys.slSub:∀(S:RSys r) {q},(∀a∈S.R,⟪a,a⟫=2*q)->∀{H},S.IsCl H->RSys r:=fun S {_} c {_} h
 =>⟨_,(S.n0<|h.1 ·),h.2.1,fun _ u _ l m=>S.red _ (h.1 u) _ l (h.1 m),fun _ u _ v=>S.cry _ (h.1 u) _ (h.1 v),fun a u b v=>by
   obtain⟨s,n,p⟩:=h;have x:=s u;have o:=S.ne0 x;by_cases e:b=a\/b= -a
   · rcases e with rfl|rfl;exacts[(gt o).symm▸n _ u,gt o▸(gH o a).symm▸u]
   obtain⟨m,g,w⟩:=iq S c x (s v) (e∘.inl) (e∘.inr);have d:=S.rf a x b (s v);rw[w1_2,fC,c a x,w,w1_M,mul_div_cancel_right₀ _ (c a x▸S.pos x).ne']at d⊢
   rcases g with rfl|rfl|rfl<;>simp_all [sub_eq_add_neg]⟩
structure WGrp (S:RSys r) (W:Finset (oJ r)):Prop where
 (one:1∈W) (mul:∀{u v},u∈W->v∈W->u*v∈W) (inv:∀{u},u∈W->u⁻¹∈W) (map:∀{u},u∈W->∀a∈S.R,u a∈S.R) (rf:∀{a} (h:a∈S.R),pF (S.ne0 h)∈W)
lemma WGrp.orb:∀{S:RSys r}{W},WGrp S W->∀{B} [DecidableEq B] T (f:_->B) y,(∀w∈W,f w∈T)->(∀b∈T,∃g∈W,∀w∈W,f w=y↔f (g*w)=b)->∀F:B->ℝ,∑w∈W,F (f w)=#(W.filter (f ·=y))*∑b∈T,F b:=fun{_ W} h {_ _} _
 f y t k F=>by
 rw[<-sum_fiberwise_of_maps_to t,sH];refine w1_s fun b m=>?_;obtain⟨g,u,e⟩:=k b m;rw[w1_s fun _ d=>w1_A F (oy d).2,sum_const,nsmul_eq_mul,card_equiv (.mulLeft g) fun w=>⟨fun d=>w1_b ⟨h.mul u (oy d).1,(e _ (oy d).1).1 (oy d).2⟩,fun d=>let⟨l,r⟩:=oy (p:=(f ·=b)) d;
     let v:w∈W:=(by simpa using h.mul (h.inv u) l);w1_b ⟨v,(e w v).2 r⟩⟩]
lemma qQ:∀(S:RSys r) {p H},S.IsPos p->H⊆S.R->(∀a∈H,-a∈H)->2*#p=#S.R/\2*#(p\H)=#S.R-#H:=fun
 S {p H} u v n=>by classical
 have f U (s:U⊆S.R) (g:∀a∈U,-a∈U):2*#(p∩U)=#U:=by
  rw[<-pl U p,inter_comm U,tw,add_right_inj];exact card_equiv (.neg _) fun a=>⟨fun l=>o8 ⟨g a (w1_5 l).2,(u.2 _ (u.1 (w1_5 l).1)).1 (w1_5 l).1⟩,fun l=>let m:=sw a▸g _ (n4 l).1;p' ⟨(u.2 a (s m)).2 (n4 l).2,m⟩⟩
 have:=inter_eq_left.2 u.1▸f _ Subset.rfl S.neg;have:=f H v n;have:=pl p H;omega
def q3 (p:Finset (Euc r)) (u:oJ r):=(-1:ℝ)^#(p.filter (u ·∉p))
def bTm (k) (s:Finset (Euc r)) (w:oJ r) (z):=(∑a∈s,⟪w a,z⟫^(2*k))/∏a∈s,⟪
 w a,z⟫
lemma w1_e:∀{S:RSys r}{p q H}{u:oJ r},S.IsPos p->S.IsPos q->H⊆S.R->(∀a∈H,-a∈H)->(∀a∈S.R,u a∈S.R)->(∀a∈H,u a∈H)->let s:ℝ:=(-1)^#((p\H).filter (u ·∉q))
 (∀x,∏a∈p\H,⟪u a,x⟫=s*∏a∈q\H,⟪a,x⟫)/\∀k (w:oJ r) z,bTm k (p\H) (w*u) z=s*bTm k (q\H) w z:=by
 intro S p q H u d g v c f t s;classical
 let y a:=if u a∈q then u a else -u a;set A:=p\H;have l {a} (m:a∈A) b:=(n4 m).2 (u.symm_apply_apply a▸gz (f:=u.toEquiv) t b);have o {a b} (m:a∈A) (r:b∈A) (e:u a= -u b):=(d.2 _ (d.1 (n4 r).1)).1 (n4 r).1 (u.injective (e.trans (map_neg u b).symm)▸(n4 m).1)
 have i:Set.InjOn y A:=fun _ m _ r e=>by
  dsimp[y]at e;split_ifs at e;exacts[u.injective e,(o m r e).elim,(o r m e.symm).elim,u.injective (neg_injective e)]
 have j:A.image y=q\H:=eq_of_subset_of_card_le (image_subset_iff.2 fun a m=>o8<|by
  dsimp[y];split_ifs with h;exacts[⟨h,l m⟩,⟨bc (h∘(g.2 _ (f a (d.1 (n4 m).1))).2),(l m<|sw (u a)▸c _ ·)⟩])
  (by linarith[r_3 i,(qQ S d v c).2,(qQ S g v c).2])
 have e x:∏a∈A,⟪u a,x⟫=s*∏a∈q\H,⟪a,x⟫:=by
  dsimp only[s];rw[<-j,prod_image i,<-prod_const,prod_filter,<-prod_mul_distrib];exact prod_congr rfl fun _ _=>by dsimp[y];split_ifs<;>simp
 refine⟨e,fun k w z=>?_⟩;simp_rw[bTm,show ∀a,(w*u) a=w (u a) from fun _=>rfl,ipM w,e,<-j,sum_image i];rw[w1_s fun a _=>show⟪u a,w.symm z⟫^(2*k)=⟪y a,w.symm z⟫^(2*k) by
  dsimp[y];split_ifs<;>simp,os,mul_inv,<-inv_pow,inv_neg,inv_one,w1_M,<-os]
lemma w1_g:∀(S:RSys r) {p} (h:S.IsPos p) {g} (m:g∈p),q3 p (pF (S.ne0 (h.1 m)))= -1:=fun
 S {p} h {g} m=>by classical
 have v:=h.1 m;have z:=S.ne0 v;let s:=pF z;have n {a} u:=(h.2 a (h.1 u)).1 u;have r:s g= -g:=gt z;have e x:s (s x)=x:=gH z x;rw[q3,<-prod_const,<-mul_prod_erase _ _ (w1_b ⟨m,r.symm▸n m⟩),neg_one_mul,neg_inj];exact prod_involution (fun a _=> -s a) (by simp)
  (fun a d _ q=>let⟨k,d⟩:=mem_erase.1 d;let u:=(oy d).1;(w1_c S v (h.1 u) (by
   simpa[s,pF,fC,sZ,w1_T,<-two_smul ℝ]using w1_A ((2⁻¹:ℝ)•(a+·)) q.symm)).elim k (n m<|·▸u))
  (fun a d=>let⟨k,d⟩:=mem_erase.1 d;let⟨u,w⟩:=oy d;mem_erase.2 ⟨fun q=>k (by
   simpa[r,e]using w1_A (-s ·) q),w1_b ⟨bc (w∘(h.2 _ (S.rf _ v _ (h.1 u))).2),by rw[map_neg,e];exact n u⟩⟩)
  fun _ _=>by simp[e]
lemma w1_f:∀{S:RSys r}{p},S.IsPos p->∀{u:oJ r},(∀a∈S.R,u a∈S.R)->∀x,∏a∈p,⟪u a,x⟫=q3 p u*
 ∏a∈p,⟪a,x⟫:=fun{_ _} h {_} f x=>by
 simpa[q3]using(w1_e (H:=∅) h h (empty_subset _) nofun f nofun).1 x
lemma pX:∀{S:RSys r}{W p H},WGrp S W->S.IsPos p->∀g:_->ℝ,∀{z},(∀a∈S.R,⟪a,z⟫≠0)->∑w∈W,q3
 p w*(∏b∈p∩H,⟪w b,z⟫)*g w=(∏a∈p,⟪a,z⟫)*∑w∈W,g w/∏a∈p\H,⟪w a,z⟫:=fun{_ _ p _} u v g {_} h=>by
 rw[sH];exact w1_s fun w m=>by
  rw[mul_div_assoc',eq_div_iff (pO fun _ d=>h _ (u.map m _ (v.1 (n4 d).1))),mul_right_comm,rW (q3 p w),prod_inter_mul_prod_sdiff,w1_f v (u.map m),<-rW,q3,<-r7,<-tw,n1p,r']
lemma kt:∀{S:RSys r}{W U p H},WGrp S W->∀(v:S.IsPos p),U⊆W->∀F:_->_->ℝ,(∀s:oJ r,∀w x,s.symm x=x->F (s*w) x=F w x)->∀{a x} (m:a∈p),(∀w∈U,pF (S.ne0 (v.1 m))*w∈U)->⟪a,x⟫=0->∑w∈U,q3 p
 w*(∏b∈p∩H,⟪w b,x⟫)*F w x=0:=fun{S _ _ p _} u v d F f {a x} m t e=>by
 have o:=v.1 m;let s:=pF (S.ne0 o);have k:s∈_:=u.rf o;obtain⟨z,h⟩:=l4 _ fun _=>S.ne0;have y:
  s.symm x=x:=sub_eq_self.2 (by simp[t9 a,e]);refine w1_d (s*·) t (fun _ _=>w1_E fun _=>gH (S.ne0 o) _) fun w l=>?_;have i:=w1_f v (u.map (u.mul k (d l))) z;simp_rw[show ∀b,(s*w) b=s (w b) from fun _=>rfl,ipM s]at i⊢;rw[w1_f v (u.map (d l))]at i;simp_rw[<-ipM s]at i;rw[w1_f v (S.rf a o),w1_g S v m]at i;simp[y,f s w x y,t7 (pO fun _ c=>h _ (v.1 c)) (by
   linarith:_*q3 p (s*w)=_* -q3 p w)]
lemma w1_i:∀{k}{S:RSys r}{W p H},WGrp S W->S.IsPos p->2*k≤#(p\H)->∀{x y},(∀a∈S.R,⟪a,x⟫≠0)->(∀a∈S.R,⟪a,y⟫≠0)->∑w∈W,bTm k (p\H) w x=if 2*k=#(p\H)then ∑w∈W,bTm k (p\H) w y else 0:=fun{k S W p H}
 u v c {x y} f g=>by classical
 have:=pl p H;let B t:=∑w∈W,bTm k (p\H) w t;let e (t a b:Euc r):=⟪b,t⟫•a-⟪a,t⟫•b;obtain⟨z,h⟩:=l4 ((S.R∪({x,y}:Finset _).biUnion fun t=>p.biUnion fun a=>p.image (e t a)).filter (·≠0)) fun _
  m=>(oy m).2;have d {a} m:=h a (w1_b ⟨mem_union_left _ m,S.ne0 m⟩);have q {t} (l:∀a∈S.R,⟪a,t⟫≠0)
  (s:t∈({x,y}:Finset _)):B t=if 2*k=#(p\H)then B z else 0:=by
  let m (w:oJ r) a:_ ⊕ ℕ->_:=(w<|·.elim id fun _=>a);have j w a:=w1_p ((p∩H).disjSum (range (2*k))) (⟪m w a ·,z⟫) (⟪m w a ·,t⟫);dsimp only at j;simp only[m,card_disjSum,card_range,prod_disjSum,Sum.elim_inl,Sum.elim_inr,id,prod_const]at j;let Q:=∑w∈W,∑a∈p\H,C (q3 p w)*((∏i∈p∩H,oz z t (w i))*oz z t (w a)^(2*k));have p0:Q.natDegree≤#(p∩H)+2*k:=w1_N _ _ fun w _=>w1_N _ _ fun a _=>(natDegree_C_mul_le ..).trans (j w a).1;let o:Option p->ℝ:=(·.elim 0 fun a=> -⟪a.1,t⟫/⟪a.1,z⟫)
  have n (a:p):o a≠0:=by simp[o,l _ (v.1 a.2),d (v.1 a.2)]
  have i:=w1_k (I:=Option p) (d:=#p) (by simp) (by
   rintro (_|a) (_|b) w;exacts[rfl,(n b w.symm).elim,(n a w).elim,w1_A some<|Subtype.ext<|bc fun r=>h (e t a b) (w1_b ⟨mem_union_right _<|mem_biUnion.2 ⟨t,s,mem_biUnion.2 ⟨a,a.2,mem_image_of_mem _ b.2⟩⟩,sub_ne_zero.2 fun i=>(w1_c S (v.1 b.2) (v.1 a.2) (by
       rw[mul_smul,ty,inv_smul_eq_iff₀ (l _ (v.1 b.2)),i]:a.1=(_⁻¹*_)•_)).elim r ((v.2 _ (v.1 b.2)).1 b.2<|·▸a.2)⟩) (by
         dsimp[o]at w;rw[div_eq_div_iff (d (v.1 a.2)) (d (v.1 b.2))]at w
         simp[e,inner_sub_left,inner_smul_left];linarith)]) (p0.trans (by omega));simp only[Fintype.sum_option,Q,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,km,<-rW,<-sH,show o none=0 from rfl,s4,sh]at i;rw[sQ fun a _=>div_eq_zero_iff.2<|.inl<|kt u v Subset.rfl (fun b r=>∑i∈p\H,⟪b i,r⟫^(2*k)) (fun s _ _ r=>by
   simp[ipM s,r]) a.2 (fun _=>u.mul (u.rf (v.1 a.2))) (by
   simp[o,r_6,inner_smul_right,div_mul_cancel₀ _ (d (v.1 a.2))]),sj,pX u v _ l,show ∏j∈w1_u none,(o j-0)=(-1)^#p*(∏a∈p,⟪a,t⟫)/∏a∈p,⟪a,z⟫ by
    rw[w1_u,<-map_some_eraseNone,univ_option,eraseNone_insertNone,prod_map]
    simp[o,neg_div,prod_neg,prod_div_distrib,w1_T,prod_attach _ (⟪·,t⟫),prod_attach _ (⟪·,z⟫)],
   div_div_eq_mul_div,rW,rX ((-1)^#p),mul_div_mul_left _ _ (pO fun _ m=>l _ (v.1 m)),div_eq_iff (by simp),mul_right_comm ((-1:ℝ)^#p),<-r7,<-tw,n1p,r',rX]
     at i;refine t7 (pO fun _ m=>d (v.1 m)) (i.trans ?_);
  rw[mul_ite,sl];split_ifs
  · simp_rw[show #p=#(p∩H)+2*k by omega,sH,rW,finsetSum_coeff,coeff_C_mul,oz,(j _ _).2,<-sH,<-rW];exact pX u v _ @d
  · simpa[Q,<-rW,<-sH]using coeff_eq_zero_of_natDegree_lt (p0.trans_lt (by omega:_<#p))
 exact(q f (by simp)).trans (by split_ifs with o;exacts[(if_pos o▸q g (by simp)).symm,rfl])
lemma ik:∀{k}{S:RSys r}{W p H},WGrp S W->S.IsPos p->#(p\H)=2*k->∀{x y},(∀a∈S.R,⟪a,x⟫≠0)
 ->(∀a∈S.R,⟪a,y⟫≠0)->∑w∈W,bTm k (p\H) w x=∑w∈W,bTm k (p\H) w y:=fun{_ _ _ _ _} u v c {_ _} f g=>by
 simpa[c]using w1_i u v c.ge f g
def q6 (W:Finset (oJ r)) (H:Finset (Euc r)):=W.filter fun w=>∀a∈H,w a∈H
def ng (k) (S:RSys r) (W p H):=∀z,(∀a∈S.R,⟪a,z⟫≠0)->∃m:ℤ,∑w∈W,bTm k (p\H) w z=m*#(q6 W H)*w1_1 k
def RSys.Good (S:RSys r) (k):=∀W p H,WGrp S W->S.IsPos p->S.IsCl H->#(p\H)=2*k->ng k S
 W p H
lemma mm:∀{k} (S:RSys r) {W p q H},S.IsPos p->S.IsPos q->S.IsCl H->ng k S W p H->ng
 k S W q H:=fun{k} _ {_ _ _ _} u v c g z h=>let⟨m,e⟩:=g z h;⟨(-1)^_*m,by
  simp_rw[fun w:oJ r=>sf w▸(w1_e (u:=1) v u c.1 c.2.1 (fun _=>id) fun _=>id).2 k w z,<-sH,e];push_cast;ring⟩
lemma mL:∀{k}{S:RSys r}{W p H g},WGrp S W->S.IsPos p->S.IsCl H->g∈p\H->(∀a∈p∩H,w1_2 g a∈p ∩H)->ng k S W p H:=fun{k S _ p H g} u v c m f z _=>⟨0,by
  have l:=v.1 (n4 m).1;let s:=pF (S.ne0 l);simpa using w1_d (·*s) (fun _ x=>u.mul x (u.rf l))
   (fun _ _=>w1_E fun _=>w1_A _ (gH (S.ne0 l) _)) fun w _=>by
    have d {a} x y:=w1_5 (f a (p' ⟨x,y⟩))
    rw[(w1_e v v c.1 c.2.1 (S.rf g l) fun a b=>if i:a∈p then(d i b).2 else by
     simpa[show w1_2 g (-a)= -_ from map_neg s a]using c.2.1 _ (d (bc (i∘(v.2 _ (c.1 b)).2)) (c.2.1 a b)).2).2,show(p\H).filter (s ·∉p)=p.filter (s ·∉p) by
      ext;simpa[and_assoc]using fun x y i=>y (d x i).1,<-q3,w1_g S v (n4 m).1,neg_one_mul]⟩
def oCl (U A:Finset (Euc r)):=A⊆U/\∀a∈A,∀b∈U\A,⟪a,b⟫=0
def RSys.Irred (S:RSys r):=S.R.Nonempty/\∀A,oCl S.R A->A.Nonempty->(S.R\A).Nonempty->False
def RSys.oSub (S:RSys r) :∀{A},oCl S.R A->RSys r:=fun h=>
 have f a u b v:w1_2 a b∈_:=bc fun n=>let m:=S.rf a (h.1 u) b (h.1 v);
  let q:=o8 ⟨m,n⟩;(S.pos m).ne'<|by
   nth_rw 1 [w1_2];rw[fC];simp[inner_sub_left,inner_smul_left,h.2 _ u _ q,h.2 _ v _ q]
 ⟨_,(S.n0<|h.1 ·),fun a u=>gt (S.ne0 (h.1 u))▸f a u a u,fun _ m _ l t=>S.red _ (h.1 m) _ l (h.1 t),fun _ u _ v=>S.cry _ (h.1 u) _ (h.1 v),f⟩
lemma ln:∀{U A:Finset (Euc r)},oCl U A->oCl U (U\A):=fun h=>⟨sdiff_subset,fun b u a _=>t9 a b▸h.2 a (by aesop) b u⟩
lemma p4:∀(S:RSys r) {X},(X∩S.R).Nonempty->∃A,∃c:oCl S.R A,(X∩A).Nonempty/\(S.oSub c).Irred:=fun S {_} ⟨g,m⟩=>by classical
 obtain⟨A,l,k⟩:=exists_min_image (S.R.powerset.filter fun A=>oCl S.R A/\g∈A) (#·)
  ⟨S.R,w1_b ⟨by simp,⟨Subset.rfl,by simp⟩,(w1_5 m).2⟩⟩;obtain⟨_,c,e⟩:=oy l;have f U (o:oCl A U) s
  :=(k U<|w1_b ⟨mem_powerset.2 (o.1.trans c.1),⟨o.1.trans c.1,fun a p q d=>if t:q∈A then o.2 a p q (o8 ⟨t,(n4 d).2⟩)else c.2 a (o.1 p) q (o8 ⟨(n4 d).1,t⟩)⟩,s⟩).not_gt;refine⟨A,c,⟨g,p' ⟨(w1_5 m).1,e⟩⟩,⟨g,e⟩,fun B b u v=>?_⟩;have:0<#B/\0<#(A\B)
  /\#(A\B)+#B=#A:=⟨u.card_pos,v.card_pos,card_sdiff_add_card_eq_card b.1⟩;exact if s:g∈B then f B b
   s (by omega)else f _ (ln b) (o8 ⟨e,s⟩) (by omega)
def w1_G:∀{G} [Group G] (S:Finset G),1∈S->(∀{a b},a∈S->b∈S->a*b∈S)->Subgroup G:=fun S e p=>⟨⟨⟨S,@p⟩,e⟩,fun{a} m=>by simpa using gz (f:=.mulLeft a) (fun _=>p m) e⟩
lemma fZ:∀{k},1≤k->∀{P:eX k},(∀S:RSys P.x2,S.Irred->S.Good k)->∀z,(∀a∈P.x3,⟪a,z⟫≠0)->∃m:ℤ,eT P z=m*w1_1 k:=fun{k} _ {P} i z f=>by classical
 let J:=P.x9\P.x6;have s:J⊆P.x3:=sdiff_subset.trans P.w3;let R:RSys _:=⟨_,P.x4,P.neg_mem,P.reduced,P.cryst,P.x5⟩;obtain⟨A,a,n,y⟩:=p4 R (X:=J) (card_pos.1 (by rw[inter_eq_left.2 s,P.w5];lia));have c0 {S:Finset (oJ P.x2)} o:(#S:ℝ)≠0:=mod_cast(card_pos.2 ⟨1,o⟩).ne';let G:=w1_G P.wG P.w6 (P.w7 _ · _);let Cl (S: Finset (oJ P.x2)):=∀{a b},a∈S->b∈S->a*b∈S
 have lg {X Y} (o:X⊆Y) (e:1∈X) (p:Cl X) (q:Cl Y):#X∣#Y:=by
  have d:=(w1_G X e p).card_dvd_of_le (K:=w1_G Y (o e) q) o;erw[Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_coe_finset,Set.ncard_coe_finset]at d;exact d
 have ip {U} (o:oCl R.R U):(R.oSub o).IsPos (P.x9∩U)/\(P.x9∩U)\(P.x6∩U)=J∩U:=⟨⟨inter_subset_right,fun x (m:x∈U)=>by
   simpa[m,show -x∈U from(R.oSub o).neg x m]using P.w4 x (o.1 m)⟩,by ext;simp[J];tauto⟩
 have rg {U} (o:oCl R.R U) {g} m x u:=ipM g x z▸f _ (P.w8 g m x (o.1 u));have av {W} (o:W⊆P.wG)
  (F:_->ℝ):#W*P.wG.sum F=∑g∈P.wG,∑u∈W,F (g*u):=by
  rw[sum_comm,<-nsmul_eq_mul,<-sum_const];exact w1_s fun u m=>(sum_equiv (.mulRight u) (fun _=>(G.mul_mem_cancel_right (o m)).symm) fun _ _=>rfl).symm
 have mw {U V} (o:oCl R.R U) (q:V⊆R.R\U):WGrp (R.oSub o) (P.wG.filter fun w=>(∀x∈U,w x∈U)/\∀x∈V,w x= x):=let e:1∈P.wG.filter _:=w1_b ⟨P.w6,fun _=>id,fun _ _=>rfl⟩;let p {u v} x d:u*v∈P.wG.filter _:=w1_b ⟨G.mul_mem' (oy x).1 (oy d).1,fun _ t=>(oy x).2.1 _ ((oy d).2.1 _ t),fun _ t=>(w1_A u ((oy d).2.2 _ t)).trans ((oy x).2.2 _ t)⟩;⟨e,p,(w1_G _ e p).inv_mem',fun x=>(oy x).2.1,fun{x} m=> let⟨u,d,e⟩:=P.w9 x (o.1 m);w1_b ⟨(w1_E e:u=pF _)▸d,(R.oSub o).rf x m,fun v t=>sub_eq_self.2 (by simp[t9 x,o.2 x m v (q t)])⟩⟩;by_cases r:(J∩(R.R\A)).Nonempty
 · have v {U} (o:oCl R.R U) (l:(J∩U).Nonempty):∑g∈P.wG,(∑b∈J\U,⟪g b,z⟫^(2*k))/∏x∈J,⟪g x,z⟫=0:=by
    have w:=mw o Subset.rfl;refine t7 (c0 w.1) ?_;rw[av (w1_F ..),sl];refine sQ fun
     g m=>?_;rw[w1_s fun u d=>by
     have e x t:⟪(g*u) x,z⟫=⟪g x,z⟫:=w1_A (⟪g ·,z⟫) ((oy d).2.2 x (o8 ⟨s (n4 t).1,(n4 t).2⟩));rw[<-prod_inter_mul_prod_sdiff J U,os,mul_inv,w1_M,w1_s fun _ t=>w1_A (·^(2*k)) (e _ t),prod_congr rfl e],<-sI];exact mul_eq_zero_of_left (by
     simpa[bTm,(ip o).2,l.card_pos.ne,l.ne_empty,os,<-sH,<-ipM g]using w1_i (k:=0) (H:=P.x6∩U) w (ip o).1 (by lia) (rg o m) (rg o m)) _
   exact⟨0,by simp_rw[eT,show P.x9\P.x6=J from rfl,<-sum_inter_add_sum_sdiff J A,add_div,w1_j,v a n,show J∩A=J\(R.R\A) by ext x;have:=@s x;simp[R];tauto,v (ln a) r];simp⟩
 have t:J⊆A:=fun x m=>bc fun c=>r ⟨x,p' ⟨m,o8 ⟨s m,c⟩⟩⟩;have w:=mw a (empty_subset _);let H:=P.x6∩A;obtain⟨g,l⟩:=n;have j:=(w1_5 l).1;have sn:=(R.oSub a).neg;obtain⟨pa,ea⟩:=ip a;have z0
  :=rg a P.w6;obtain⟨c,p⟩:=lg (w1_F ..) w.1 w.2 G.mul_mem'
 obtain⟨q,b⟩:=lg (Y:=q6 _ H) (fun b m=>by
  have o:=P.w8 b (P.v4 m);have v (d:b g∈_):=(n4 j).2 (by
   simpa using P.v5 _ (P.v3 b m) _ d);have u x (d:x∈A):b x∈A:=bc fun c=>y.2 (A.filter (b ·∈A)) ⟨w1_F ..,fun _ d e q=>let⟨l,r⟩:=n4 q;b.inner_map_map _ e▸a.2 _ (oy d).2 _ (o8 ⟨o e (a.1 l),(r<|w1_b ⟨l,·⟩)⟩)⟩
   ⟨g,w1_b ⟨t j,if d:b g∈P.x9 then t (o8 ⟨d,v⟩)else sw (b g)▸sn _ (t (o8 ⟨bc (d∘(P.w4 _ (o g (s j))).2),(v<|sw (b g)▸P.x7 _ ·)⟩))⟩⟩
   ⟨x,o8 ⟨d,fun d=>c (oy d).2⟩⟩
  exact w1_b ⟨w1_b ⟨P.v4 m,u,nofun⟩,fun x d=>p' ((w1_5 d).imp (P.v5 b m x) (u x))⟩) P.v1 (P.v2 _ · _)
  fun u v=>w1_b ⟨w.2 (oy u).1 (oy v).1,fun _ d=>(oy u).2 _ ((oy v).2 _ d)⟩;have o:=ea.trans
  (inter_eq_left.2 t);have h:=(w1_A (#·) o).trans P.w5;obtain⟨d,e⟩:=i _ y _
  _ H w pa ⟨inter_subset_right,fun _ m=>p' ((w1_5 m).imp (P.x7 _) (sn _)),fun _ u _ v m=>p' ⟨P.x8 _ (w1_5 u).1 _ (w1_5 v).1 (a.1 m),m⟩⟩ h z z0;exact⟨d*c*q,(inv_mul_eq_iff_eq_mul₀ (c0 P.v1)).2<|t7 (c0 w.1)<|by
  rw[av (w1_F ..),w1_s fun g m=>by simp_rw[show P.x9\P.x6=_ from o.symm,show ∀u x,⟪(g*u) x,z⟫=_ from fun u x=>ipM g (u x) z];exact(ik w pa h (rg a m) z0).trans e,sum_const,nsmul_eq_mul,p,b];push_cast;ring⟩
lemma p8:∀(a b:ℝ) m,(a-b)^(2*m)+(a+b)^(2*m)=∑s∈range (m+1),2*(2*m).choose (2*s)*(a^2)^(m-s)*(b^2)^s:=fun a b m=>by
 have q n (f:_->ℝ):(∀k,f (2*k+1)=0)->(range (2*n+1)).sum f=
  ∑s∈range (n+1),f (2*s):=by induction n<;>simp_all [Nat.mul_succ,sum_range_succ]
 rw[sub_eq_neg_add,rY a,add_pow,add_pow,<-w1_j,q m _ fun k=>by rw[Odd.neg_pow ⟨k,rfl⟩];ring];exact w1_s fun _ _=>by simp[<-r8,Nat.mul_sub];ring
lemma evA1:∀{k},1≤k->card I=2*k+1->∀{u:I->ℝ},Injective u->∑s,(∑i∈w1_u s,(u i-u s)^(2*k))/∏i∈w1_u s,(u i-u s)=2*k+1:=fun{k} _ d {u} f=>by
 simp_rw[fun s=>show ∑i∈w1_u s,(u i-u s)^(2*k)=∑i,(u s-u i)^(2*k) by
  rw[<-w1_R _ _ (mem_univ s),sub_self,zero_pow (by lia),sh]
  exact w1_s fun _ _=>by rw[<-neg_sub,neg_pow,n1p,r'],sum_div]
 have g i:((X-C (u i))^(2*k)).natDegree=2*k:=by simp
 rw[sum_comm,w1_s fun i _=>show _=(1:ℝ) by
  simpa[n1p,g i▸((monic_X_sub_C _).pow _).coeff_natDegree]using w1_k d f (g i).le];simp[d]
lemma evD1:∀{k},1≤k->card I=k+1->∀{x:I->ℝ},Injective (x ·^2)->∑s,(∑i∈w1_u s,((x i-x s)^(2*k) +(x i+x s)^(2*k)))/∏i∈w1_u s,(x i^2-x s^2)=(-1:ℝ)^k*(2*k+2-4^k):=fun{k} _ d {x} f=>by
 have e s:∑i∈w1_u s,((x i-x s)^(2*k)+(x i+x s)^(2*k))=(∑i,((x i-x s)^(2*k)+(x i+x s)^(2*k)))-4^k*(x s^2)^k:=eq_sub_of_add_eq'<|by rw[<-w1_R _ _ (mem_univ s),sub_self,zero_pow (by lia),sh,<-tw,mul_pow,<-r8,r8 2];norm_num
 simp_rw[e,sub_div,t6,sum_div,w1_T,<-sH,w1_l d f tU]
 rw[sum_comm,w1_s fun _ _=>show _=2*(-1:ℝ)^k by
  simp_rw[p8,sum_div,w1_T,sum_comm (s:=univ),<-sH];rw[sS k (fun _ m n=>by
   rw[w1_l d f (by have:=mem_range.1 m;lia),if_neg n,sl]) (by simp),w1_l d f tU];simp];simp[d];ring
lemma w1_n:∀{m},2≤m->card I=m+2->∀{u:I->ℝ},Injective u->∀c:ℕ->ℝ,let g i a:=∑t∈range (2*m+1),c t*u i^(2*m-t)*u a^t
 ∑q∈w1_x,(∑i∈(w1_u q.1).erase q.2,(g i q.1+g i q.2))/∏i∈(w1_u q.1).erase q.2,((u i-u q.1)*(u i-u q.2))=2*(c (m-1)-2*c m+c (m+1)):=by
 intro m h d u f c g;let L s:=∏j∈w1_u s,(u j-u s);let v k:=∑i,u i^k/L i;let G a b:=(u b-u a)^2/L b/L a;let F a b:=(∑i∈(w1_u a).erase b,g i a)/∏i∈(w1_u a).erase b,((u i-u a)*(u i-u b))
 rw[w1_s fun q _=>show _=F q.1 q.2+F q.2 q.1 by
   dsimp only[F];simp_rw[erase_right_comm,rX (u _-u q.2),<-add_div,w1_j],w1_j,show ∑q∈w1_x,F
    q.2 q.1=∑q∈w1_x,F q.1 q.2 from sum_equiv (.prodComm I I) (fun _=>by simp[ne_comm]) fun _ _=>rfl,<-tw,sum_filter,sum_product];congr 1
 rw[w1_s fun a _=>show _=∑b,g b a*G a b by
  have z:∑b,(u b-u a)^2/L b=0:=by
   have p:((X-C (u a))^2).natDegree≤2:=by simp
   simpa[L,coeff_eq_zero_of_natDegree_lt (p.trans_lt (by lia:2<m+1))]using w1_k d f (p.trans (by
    lia))
  let H b:=(g b a-∑i∈w1_u a,g i a)*G a b;rw[<-sum_filter,filter_ne,w1_s fun b l=>show _=H b by
   have n:=ne_of_mem_erase l;dsimp only[F,H];rw[<-mul_div_mul_left _ _ (r9 2 (sub_ne_zero.2 (f.ne n))),show(u b-u a)^2*∏i∈_,_= -(L b*L a) by
     dsimp only[L];rw[prod_mul_distrib,<-mul_prod_erase _ _ (mem_erase.2 ⟨n.symm,mem_univ a⟩),<-mul_prod_erase _ _ l,erase_right_comm];ring,<-w1_R _ (g · a) l,div_neg,<-div_div];ring,<-sh (∑b∈_,_),<-show H a=0 by simp[H,G],w1_R _ H (mem_univ a)]
  simp_rw[H,sub_mul,t6,<-sH,G,<-sum_div,z,zero_div,sl,su]];have k s r (o:s≤2/\s+r =m+1):∑t∈range (2*m+1),c t*(v (t+s)*v (2*m-t+(2-s)))=c r:=(sS r (fun t j _=>by
   rcases(by have:=mem_range.1 j;lia:t+s<m+1\/2*m-t+(2-s)<m+1) with l|l
    <;>simp[v,L,w1_l d f l.le,l.ne]) (by simp;lia)).trans<|by
   have:r+s=m+1/\2*m-r+(2-s)=m+1:=by lia
   simp[v,L,this,w1_l d f tU,<-r7,<-tw]
 rw[<-k 2 _ (by lia),<-k 1 _ (by lia),<-k 0 _ (by lia)];simp_rw[G,div_div,g,<-w1_T,sI,sum_div,sum_comm (t:=range _),sH,<-t6,<-w1_j];refine w1_s fun _ _=>?_;simp_rw[v,sI,sH,<-t6,<-w1_j];exact w1_s fun _ _=>w1_s fun _ _=>by simp only[r7,pow_one];ring
lemma evA2:∀{k},2≤k->card I=k+2->∀{u:I->ℝ},Injective u->∑q∈w1_x,(∑i∈(w1_u q.1).erase q.2,((u i-u q.1)^(2*k)+(u i-u q.2)^(2*k)))/∏i∈(w1_u q.1).erase q.2,((u i-u q.1)*(u i-u q.2))=2*(-1:ℝ)^(k+1)
 *(2*k+2).choose (k+1):=fun{k} h d {u} f=>by
 simp_rw[fun a b:ℝ=>show(a-b)^(2*k)=∑t∈range (2*k+1),(-1)^t*(2*k).choose t*a^(2*k-t)*b^t by
  rw[sub_eq_neg_add,add_pow];exact w1_s fun _ _=>by rw[neg_pow];ring]
 rw[w1_n h d f];match k,h with |k+2,_=>simp[Nat.mul_add,Nat.choose_succ_succ,r5];ring
lemma evD2:∀{b},2≤b->card I=b+2->∀{x:I->ℝ},Injective (x ·^2)->∑q∈w1_x,(∑i∈(w1_u q.1).erase q.2,((x i-x q.1)^(4*b)+(x i+x q.1)^(4*b)+((x i-x q.2)^(4*b)+(x i+x q.2)^(4*b))))/∏i∈(w1_u q.1).erase q.2,((x i^2-x q.1^2)*(x i^2-x q.2^2))= -8*catalan (2*b+1):=fun{b} h d {x} f=>by
 set n:=2*b;simp_rw[show 4*b=2*n by lia,p8];rw[w1_n h d f];have a:=(2*n).choose_succ_right_eq n;have c:=(2*n).choose_succ_right_eq (n+1);have s:=succ_mul_catalan_eq_centralBinom (n+1)▸n.succ_mul_centralBinom_succ;rw[Nat.centralBinom]at s
 suffices (2*n).choose (n+2)+catalan (n+1)=(2*n).choose n by
  rw[show 2*(b+1)=n+2 by lia,<-Nat.choose_symm (by lia:2*(b-1)≤_),show 2*n-2*(b-1)=n+2 by lia,<-this,Nat.cast_add];ring
 zify[show n≤2*n by lia,show n+1≤2*n by lia]at a c s⊢;exact t7 (by positivity:((n+2:ℤ)*(n+1))≠0)
  (by nlinarith[w1_A (·*(n+1:ℤ)) c,w1_A (·*((n:ℤ)-1)) a])
def sgn (b:Bool) :ℝ:=ite b 1 (-1)
lemma qA b :sgn b*sgn b=1/\sgn b^2=1/\sgn b≠0:=by cases b<;>simp[sgn]
lemma n' b :-sgn b=sgn (!b):=by cases b<;>simp[sgn]
lemma sEq {a b} :sgn a=sgn b->a=b:=by cases a<;>cases b<;>norm_num[sgn]
lemma w2_g a b :sgn a*sgn b=sgn (a==b):=by cases a<;>cases b<;>simp[sgn]
def scC (t:Fin 4) :ℝ:=ite (t=3) 2 1
lemma qD t :0<scC t:=by rw[scC];split_ifs<;>norm_num
def eb {n} (i:Fin n) :Euc n:= .single i 1
def xi {n} (c:Fin n->ℝ) :Euc n:= .toLp 2 c
abbrev qW :=@real_inner_smul_left
abbrev oC :=@real_inner_smul_right
lemma kh {n} x i :⟪x,eb (n:=n) i⟫=x.ofLp i:=by simp[eb,PiLp.inner_apply]
lemma kA {n} i j :⟪eb i,eb (n:=n) j⟫=ite (i=j) 1 0:=by rw[kh];simp[eb,ty]
lemma jj {n} i c :⟪eb (n:=n) i,xi c⟫=c i:=by rw[tp,kh];rfl
lemma qc {n x y} :(∀i,⟪x,eb (n:=n) i⟫=⟪y,eb i⟫)->x=y:=by intro;ext;simp_all[kh]
def dv {n} a b (i j:Fin n):=sgn a•eb j+sgn b•eb i
abbrev pm {n} b (i j:Fin n):=dv true b i j
lemma og {n a b i j} (h:i≠j) l:
 ⟪dv a b i j,eb (n:=n) l⟫=ite (l=j) (sgn a) (ite (l=i) (sgn b) 0):=by
 rw[kh];split_ifs<;>simp_all[dv,eb,h.symm]
lemma o' {n} a b i j c :⟪dv a b i j,xi (n:=n) c⟫=sgn a*c j+sgn b*c i:=by
 simp[dv,inner_add_left,qW,jj]
lemma pk {n} a b i j :-dv (n:=n) a b i j=dv (!a) (!b) i j:=by simp[dv,<-n',rY]
lemma w2_d {n a b i j} :dv (n:=n) a b i j=dv b a j i:=rY ..
def aR n :=univ.offDiag.image fun(i,j)=>pm (n:=n) false i j
def dR n :=(univ ×ˢ univ.offDiag).image fun((a,b),i,j)=>dv (n:=n) a b i j
def scR c n :=univ.image fun(a,i)=>(sgn a*c)•eb (n:=n) i
def clR t n :=ite (t=0) (aR n) (ite (t=1) (dR n) (dR n∪scR (scC t) n))
lemma dM {n x} :x∈dR n↔∃a b i j,i≠j/\x=dv a b i j:=by simp[dR,ty]
lemma dNm {n x} :x∈dR n->⟪x,x⟫=2:=by
 rw[dM];rintro⟨_,_,_,_,g,rfl⟩;nth_rw 2[dv];norm_num[r_6,oC,og g,g,qA]
lemma qd {n a b c d i j u v} :i≠j->u≠v->dv (n:=n) a b i j=dv c d u v->(a,b,i,j)=(c,d,u,v)\/(a,b,i,j)=(d,c,v,u):=fun h g e=>by
 have f l:=rQ (⟪·,eb l⟫) e;have p:=f j;have q:=f i
 simp only[og h,og g]at p q;split_ifs at p q<;>first|simp_all[qA];done|simp_all[sEq p,sEq q]
lemma w2_a {n} (f:_->_) :(univ.offDiag.image fun(i,j)=>dv (n:=n) (f j) (!f i) i j).card=n*(n-1):=by
 rw[r_3 fun(i,_)a(_,_)b e=>by
 rcases qd (by simpa using a) (by simpa using b) e with _|_<;>cases q:f i<;>simp_all]
 simp[mul_tsub]
lemma dCd n :(dR n).card=2*(n*(n-1)):=by
 let h:(dR n).sum _=_:=(card_eq_sum_card_image ..).symm;rw[sJ rfl fun _ m=>let⟨a,b,i,j,g,e⟩:=dM.1 m;card_eq_two.2 ⟨((a,b),i,j),((b,a),j,i),by simp[g],ext fun((_,_),_)=>by simpa[e]using⟨fun⟨p,q⟩=>by simpa[and_assoc]using qd p g q,by rintro(h|h)<;>simp_all[g.symm,w2_d]⟩⟩]at h;simp[mul_tsub]at h⊢;omega
lemma rm t n :(clR t n).card=ite (t=0) (n*(n-1)) (ite (t=1) (2*(n*(n-1))) (2*n*n)):=by
 rw[clR];split_ifs;exacts[w2_a fun _=>true,dCd n,by
  rw[scR,card_union_of_disjoint (disjoint_right.2<|forall_mem_image.2 fun(b,_)_ d=>by
 let o:=dNm d;rw[qW,oC,kA,scC]at o;split_ifs at o<;>cases b<;>norm_num[sgn]at o),dCd,card_image_of_injective _ fun(a,i)(b,j)e=>by
 have o:=rQ (·.ofLp i) e;by_cases i=j<;>cases a<;>cases b<;>simp[*,eb,sgn]at o⊢<;>linarith[qD t]];cases n<;>simp;ring]
lemma w2_c {t n x} :x∈clR t n↔(∃a b i j,i≠j/\(t=0->a≠b)/\dv a b i j=x)\/1<t/\∃b i,(sgn b*scC t)•eb i=x:=by
 fin_cases t<;>first|simp[clR,dM,scR,ty (b:=x)];done|simpa[clR,aR]using fun _ _ h e=>⟨_,_,Ne.symm h,w2_d.trans e⟩
lemma w2_m {t n i j} b (h:i≠j) (g:t=0->b=false:=by intro;rfl):
 pm b i j∈clR t n:=w2_c.2 (.inl ⟨_,_,_,_,h,(g ·▸nofun),rfl⟩)
lemma w2_s {t n} i (h:1<t:=by omega) :scC t•eb i∈clR t n:=w2_c.2
 (.inr ⟨h,true,i,by simp[sgn]⟩)
lemma qP {x y a b} :0<x->x<y->(0<sgn a*y+sgn b*x↔a):=fun _ _=>by
 cases a<;>cases b<;>simp[sgn]<;>linarith
lemma oA {n i l c} :(c:ℝ)≠0->fC (c•eb i) (eb (n:=n) l)=sgn (l !=i)•eb l:=fun _=>by simp only[fC,qW,oC,kA];by_cases l=i<;>simp[*,sgn,sZ,(by field_simp:2*c/(c*c)*c=2),two_smul]
lemma qK {n i j} a b (h:i≠j) l :fC (dv a b i j) (eb (n:=n) l)=
 sgn (ite (l=i\/l=j) (a !=b) true)•eb (swap i j l):=by
 rw[fC,dNm (dM.2 ⟨_,_,_,_,h,rfl⟩),tp,og h];by_cases l=i<;>by_cases
  l=j<;>cases a<;>cases b<;>first|simp_all;done|norm_num[*,dv,sgn,swap_apply_of_ne_of_ne]
lemma jV {n} b {i j} (h:i≠j) l:
 fC (pm b i j) (eb (n:=n) l)=ite (l=i\/l=j) (-sgn b) 1•eb (swap i j l):=by
 cases b<;>split_ifs<;>simp[*,qK _ _ h,sgn]
lemma iY {n S t W} :(S:RSys n).R=clR t n->WGrp S W->∀f:Perm _,∃g∈W,∀l,g (eb l)=eb (f l):=fun E G f=>f.swap_induction_on ⟨1,G.one,fun _=>rfl⟩ fun _ _ _ h⟨_,u,e⟩=>⟨_,G.mul (G.rf (E▸w2_m _ h)) u,fun _=>by simpa[pF,e,sgn]using jV false h _⟩
lemma w2_i {n S H i j} (h:(S:RSys n).IsCl H) a b :dv a b i j∈H↔pm (a==b) i j∈H:=by
 have f {c d}m:=pk c d i j▸h.2.1 _ m;cases a<;>cases b<;>first|rfl|exact⟨f,f⟩
lemma jn {n S t H} :(S:RSys n).R=clR t n->S.IsCl H->let e i j:=i=j\/pm false i j∈H\/pm true i j∈H;let d i:=∃j≠i,pm false i j∈H/\pm true i j∈H;
 let s i:=(t=2\/t=3)/\scC t•eb i∈H;Equivalence e/\(∀{i j},d i->i≠j->e i j->pm false i j∈H/\pm true i j∈H/\d j)/\(∀i,¬d i->∃f:_->_,∀{a b},e i a->e i b->a≠b->dv (f b) (!f a) a b∈H/\dv (f b) (f a) a b∉H)/\(∀{i j},s i->e i j->s j/\(i≠j->d i))/\(∀{i j},t=2->s i->s j->e i j)/\(∀{i j},i≠j->pm true i j∈H->t≠0)/\∀z,((m4 S (xi (·.1+1))∩H).filter (⟪·,eb z⟫≠0)).card<=
 ite (d z) 2 1*((univ.filter (e z)).card-1)+ite (s z) 1 0:=by
 classical
 let k:=false;let c:=true;intro E K e d s;have Z {i j}(m:pm c i j∈H):t≠0:=fun r=>by
  obtain⟨_,_,_,q⟩:=by simpa[E,clR,r,aR]using K.1 m
  have o:=rQ (⟪·,xi 1⟫) q;norm_num[c,o',sgn]at o
 have A o {x y z}(a:x∈H)(b:y∈H)(r:z∈clR t n)(q:x+sgn o•y=z:=by
  norm_num[k,c,dv,scC,sgn,two_smul,rZ,Fin.ext_iff]):z∈H:=q▸K.2.2 _ a _ (by
  cases o<;>simp[sgn,b,K.2.1]) (by rwa[E,q])
 have L b {i j}(m:pm b i j∈H):pm b j i∈H:=by simpa using(w2_i K b true).1 (w2_d▸m)
 have T {a b i j l}(h:i≠l)(x:pm a i j∈H)(y:pm b j l∈H):=A (!b) y x (w2_m (a !=b) h fun r=>by
  cases a<;>cases b<;>first|rfl|cases Z ‹_› r) (by cases a<;>cases b<;>simp[dv,sgn,rZ])
 have Y {i j}:e i j->_:=Or.imp Eq.symm (Or.imp (L k) (L c));have D {i j}:
  d i->i≠j->e i j->_/\_/\d j:=fun⟨m,_,x,y⟩h g=>let⟨a,b⟩:pm k i j∈H/\pm c i j∈H:=(if o:m=j then
  o▸⟨x,y⟩else(g.resolve_left h).elim (fun u=>let p:=T h y (T o (L k x) u);⟨u,p⟩) fun u=>let p:=T h x (T o (L c y) u);⟨p,u⟩);⟨a,b,i,h,L k a,L c b⟩
 refine⟨⟨fun _=> .inl rfl,Y,fun{i _ l}a b=>if h:i=l then .inl h else by
  rcases a,b with⟨rfl|a,rfl|b⟩;exacts[.inl rfl,.inr b,.inr a,.inr<|by
   rcases a,b with⟨a|a,b|b⟩<;>have p:=T h a b;exacts[.inl p,.inr p,.inr p,.inl p]]⟩,D,fun i u=>?_,fun{i j}⟨u,v⟩g=>if h:i=j then⟨⟨u,h▸v⟩,absurd h⟩else ?_,fun o x y=>(em _).imp_right fun h=>.inl (A k y.2 x.2 (w2_m k h) (by simp[o,dv,scC,sgn])),fun _=>Z,fun z=>?_⟩
 · let f a:=ite (pm c i a∈H/\a≠i) k c;have g {a}(h:a≠i)(q:e i a):dv (f a) k i a∈H:=by
    dsimp[f];split_ifs with r;exacts[pk c c i a▸K.2.1 _ r.1,by have:=h.symm;tauto]
   refine⟨f,fun{a b}x y h=>?_⟩;let e:f i=c:=if_neg (·.2 rfl);have m:dv (f b) (!f a) a b∈H:=if o:a=i then by rw[o,e];exact g (o▸h.symm) y else if p:b=i then by
    rw[p,e,w2_d];simpa[pk,k]using K.2.1 _ (g o x)else A k (g p y) (g o x) (w2_c.2 (.inl ⟨_,_,_,_,h,fun r=>by have o x:¬pm c i x∈H:=(Z · r);simp[f,o,k,c],rfl⟩))
    (by cases f a<;>simp[dv,sgn,rZ]);exact⟨m,fun p=> let q:d a:=⟨b,h.symm,by rw[w2_i K]at m p;cases x:f b<;>cases y:f a<;>simp_all⟩
 u (if o:a=i then o▸q else(D q o (Y x)).2.2)⟩
 · have⟨b,m⟩:∃b,pm b i j∈H:=(g.resolve_left h).elim (⟨k,·⟩) (⟨c,·⟩)
   let f q x y:s j/\(i≠j->d i):=⟨⟨u,q⟩,fun _=>⟨j,Ne.symm h,x,y⟩⟩;obtain rfl|rfl:=u
   · have q:=A (!b) m v (w2_s j) (by cases b<;>simp[dv,scC,sgn])
     exact f q (A k q v (w2_m _ h)) (A c q v (w2_m c h nofun))
   cases b;exacts[let q:=A c m v (w2_m c h nofun);f (A c m q (w2_s j)) m q,
 let q:=A k m v (w2_m _ h);f (A c q m (w2_s j)) q m]
 let f y b:=ite (z<y) (pm b z y) (pm b y z);let U:=((univ.filter (e z)).erase z).biUnion
  fun y=>(univ.filter (pm · z y∈H)).image (f y);have v b x (r:x≠z)(w:pm b z x∈H):f x b∈U:=mem_biUnion.2 ⟨x,by cases b<;>simp[r,e,w],mem_image_of_mem _ (by simp[w])⟩
 refine(card_le_card fun _ m=>?_).trans<|(card_union_le U (ite (s z) {scC t•eb z} ∅)).trans ?_
 · obtain⟨⟨⟨r,p⟩,u⟩,o⟩:=by simpa[m4,E]using m
   obtain⟨a,b,i,j,h,-,rfl⟩|⟨_,b,i,rfl⟩:=w2_c.1 r
   · apply mem_union_left;clear m r;wlog l:i<j generalizing a b i j
     · let x:=h.symm;let y:=h.lt_or_gt.resolve_left l;rw[w2_d (i:=i)]at p u o⊢
       apply this b a j i<;>assumption
     obtain rfl:=(qP i.1.cast_add_one_pos (by simp[l]:(_:ℝ)<j.1+1)).1 (by rwa[o']at p)
     obtain rfl|rfl:z=i\/z=j:=bc (o<|by simp[og l.ne,not_or.1 ·])
     exacts[by simpa[f,l]using v b j l.ne' u,by simpa[f,l.asymm]using v b i l.ne (L b u)]
   obtain rfl:i=z:=bc (o<|by simp[qW,kA,·]);cases b
   · simp[qW,jj,sgn]at p;linarith[mul_pos (qD t) i.1.cast_add_one_pos]
   rw[if_pos ⟨by omega,by simpa[sgn]using u⟩];simp[sgn]
 refine add_le_add ?_ (by split_ifs<;>rfl);rw[rX,<-card_erase_of_mem (by simp[e]:z∈_)]
 exact card_biUnion_le_card_mul _ _ _ fun y m=>card_image_le.trans<|by
  split_ifs with q;exacts[card_le_univ _,card_le_one.2 fun a p b r=>bc fun o=> q ⟨y,(mem_erase.1 m).1,by simp at p r;cases a<;>cases b<;>tauto⟩]
lemma w2_k {n S t} (E:(S:RSys n).R=clR t n) (c:Fin n->ℕ) (p:∀ l,0<c l:=by
 intro;first|split_ifs<;>omega|omega) (g:c.Injective:=by
 intro _ _ q;dsimp at q;ext;first|split_ifs at q<;>(first|subst_vars;rfl|omega)|omega):
 (∀a∈S.R,⟪a,xi (c ·)⟫≠0)/\((↑)∘c:_->ℝ).Injective:=⟨fun _ m e=>by
 obtain⟨a,b,i,j,h,_,rfl⟩|⟨_,_,i,rfl⟩:=w2_c.1 (E▸m)
 · exact h<|g<|by rw[o']at e;have:=p i;cases a<;>cases b<;>dsimp[sgn]at e<;>norm_cast at e<;>omega
 simp[qW,jj,qA,(qD t).ne',(p i).ne']at e,Nat.cast_injective.comp g⟩
lemma w2_o {n k S t V p H} :(S:RSys n).R=clR t n->7<=k->WGrp S V->S.IsPos p->S.IsCl H->(p\H).card=2*k->let P (w:oJ n):=∃(f:_->Bool)(e:Perm _),(∀l,t=0->f l)/\∀l,w (eb l)=sgn (f l)•eb (e l)
 (∀W z,WGrp S W->2*(2*k)=S.R.card-H.card->ite (t=0) 6 (ite (t=1) 5 4)<=n->(∀w∈W,P w)->ite (t=0) (n-4) (2*n-ite (t=1) 7 6)< ((m4 S (xi (·.1+1))∩H).filter (⟪·,eb z⟫≠0)).card->ng k S W p H)->ng k S V p H:=by
 classical
 open Subgroup in
 intro E k7 O P K r U I;let D:=@mem_filter
 let N:=closure {pF (S.ne0 m)|(a)(m:a∈S.R)};let W:=V.filter (·∈N)
 let G:WGrp S W:=⟨by simp[W,O.one],fun _ _=>by simp_all[W,O.mul,mul_mem],fun _=>by
 simp_all[W,O.inv],fun a=>O.map (D.1 a).1,fun h=>D.2 ⟨O.rf h,subset_closure ⟨_,h,rfl⟩⟩⟩
 suffices g:ng k S W p H from fun z a=>by
  obtain⟨m,y⟩:=g z a;let Q:Subgroup _:=⟨⟨⟨V,O.mul⟩,O.one⟩,fun{u}=>O.inv (u:=u)⟩;let A:=N.subgroupOf Q;let B:Subgroup Q:=⟨⟨⟨{u|∀x∈H,u.1 x∈H},fun a b _=>a _∘b _⟩,fun _=>id⟩,fun{u}a _=>gz (f:=u.1.toEquiv) a⟩;have:A.Normal:=⟨fun _ q u=>(closure_le (N.comap (MulAut.conj u.1).toMonoidHom)).2 (by rintro _⟨_,s,rfl⟩;exact subset_closure ⟨_,O.map u.2 _ s,by ext;simp[pF,fC,ipM u.1.symm]⟩) q⟩;let L:=@Set.ncard_coe_finset;let c f [DecidablePred f]:_=Nat.card {u:Q//f u.1}:=(L<|V.filter f).symm.trans<|Nat.card_congr ⟨fun u=>⟨⟨u,(D.1 u.2).1⟩,(D.1 u.2).2⟩,fun u=>⟨u.1.1,D.2 ⟨u.1.2,u.2⟩⟩,fun _=>rfl,fun _=>rfl⟩
  let d:(W.card:ℝ)*(q6 V H).card*(A⊔B).index=(q6 W H).card*V.card:=mod_cast by
   let qv:{u:Q//(∀x∈H,u.1 x∈H)/\u.1∈N}≃↥(A.subgroupOf B):=⟨fun u=>⟨⟨u.1,u.2.1⟩,u.2.2⟩,fun u=>⟨u.1.1,u.1.2,u.2⟩,fun _=>rfl,fun _=>rfl⟩;have e1:Nat.card {u:Q//(∀x∈H,u.1 x∈H)/\u.1∈N}*A.relIndex B=Nat.card B:=(Nat.card_congr qv).symm▸(A.subgroupOf B).card_mul_index;have e2:A.relIndex B*(A⊔B).index=A.index:=relIndex_sup_left (K:=A) (H:=B)▸A.relIndex_mul_index (le_sup_left:A<=A⊔B);have cW:W.card=Nat.card A:=c _;have cB:(q6 V H).card=Nat.card B:=c _;have cI:(q6 W H).card=Nat.card {u:Q//(∀x∈H,u.1 x∈H)/\u.1∈N}:=by simp only[W,q6,filter_filter,c];exact Nat.card_congr (Equiv.subtypeEquivRight fun _=>and_comm)
   rw[cW,cB,cI,(L V).symm.trans A.card_mul_index.symm,<-e1,<-e2];ring
  refine⟨m*(A⊔B).index,mul_left_cancel₀ (Nat.cast_ne_zero.2<|card_ne_zero.2 ⟨1,G.one⟩) ?_⟩
  rw[<-nsmul_eq_mul,<-sum_const,sJ rfl fun w q=>(sum_equiv (f:=fun u=>bTm _ _ (u*w) z) (.mulRight w) (fun _=>(Q.mul_mem_cancel_right (D.1 q).1).symm) fun _ _=>rfl).symm,sum_comm,sJ rfl fun u s=>by
  refine .trans ?_ (ik G P r (fun _ x=>ipM u _ z▸a _ (O.map s _ x)) a)
  simp_rw[bTm,<-ipM u];rfl,sum_const,y,nsmul_eq_mul];push_cast;linear_combination -m*fv k*d
 let J w (m:w∈W):U w:=closure_induction (by
  rintro _⟨_,s,rfl⟩;obtain⟨_,_,_,_,o,r,rfl⟩|⟨_,_,_,rfl⟩:=w2_c.1 (E▸s);exacts[⟨_,_,by
  simp+contextual[r],qK _ _ o⟩,⟨_,1,by omega,fun _=>oA (by simp[qA,(qD t).ne'])⟩])
  ⟨_,1,fun _ _=>rfl,by simp[sgn]⟩ (fun _ _ _ _⟨a,e,p,f⟩⟨b,d,q,g⟩=>⟨fun l=>b l==a (d l),e*d,by simp_all,by simp[g,f,sZ,w2_g]⟩) (fun u _⟨a,e,p,f⟩=>⟨a∘e.symm,e.symm,fun _=>p _,fun _=>u.injective (by simp[f,sZ,qA]:u (u.symm _)=_)⟩) (D.1 m).2
 have b {q}(x:S.IsPos q):=(qQ S x K.1 K.2.1).2;have l:=r▸b P;have u:ite (t=0) 6 (ite (t=1) 5 4)<=n:=by
  have o:=E▸l;rw[rm]at o;split_ifs at o⊢<;>rcases n with _|_|_|_|_|_|_<;>omega
 rcases em (∃z,_) with ⟨z,w⟩|w;· exact I W z G l u J w
 let c (l:Fin n):ℝ:=↑(l.1+1);let q:=m4 S (xi c);let B:=ite (t=0) {false} univ
 have A:=(w2_k E (·.1+1)).1;let X:=ie S A;refine mm S X P K fun _ d=>⟨0,mul_left_cancel₀ (prod_ne_zero_iff.2 fun _ m=>A _ (X.1 m)) ?_⟩;rw[ik G X (by have:=b X;omega) d A]
 simp only[bTm,Int.cast_zero,ss,sl];rw[<-pX G X _ A];simp only[sH];rw[sum_comm];refine sQ fun g o=>?_
 rw[<-sum_fiberwise_of_maps_to fun _=>(G.map · _<|X.1 (mem_sdiff.1 o).1)]
 refine sQ fun y v=>?_;let M:=W.filter (· g=y);rw[sJ rfl fun _ m=>by
 rw[(D.1 m).2],<-sI,mul_eq_zero];left;let s:=univ.filter (⟪y,eb ·⟫=0)
 have:n-2<=s.card:=by
  have⟨i,j,a⟩:∃i j,univ\{i,j}⊆s:=by
   obtain⟨_,_,i,j,o,_,rfl⟩|⟨_,_,i,rfl⟩:=w2_c.1 (E▸v);exacts[⟨i,j,fun _=>by
   simp+contextual[s,og o]⟩,⟨i,i,fun _=>by simp+contextual[s,qW,kA,ty]⟩]
  have a:=card_le_card a;by_cases i=j<;>simp[*,card_sdiff]at a<;>omega
 let⟨r,O⟩:=s.card_pos.1 (by split_ifs at u<;>omega);let d:=Function.update c r;let Q:=∑x∈M,C (q3 q x)*∏a∈q∩H,oz (eb r) (xi (d 0)) (x a)
 have Y v:Q.eval v=∑x∈M,q3 q x*∏a∈q∩H,⟪x a,xi (d v)⟫:=by simp[Q,eval_finsetSum,eval_prod,km,(by ext l;by_cases l=r<;>simp[*,d,xi,eb]:v•eb r+xi (d 0)=xi (d v))]
 have L {v a}(m:a∈S.R)(o:⟪y,a⟫=0)(j:⟪a,xi (d v)⟫=0):Q.eval v=0:=by
  wlog i:a∈q generalizing a;· exact this (S.neg _ m) (by simpa) (by simpa) (bc (i<|(X.2 _ m).2 ·))
  simpa only[Y,Pi.one_apply,sf]using kt G X (filter_subset ..) 1 (fun _ _ _ _=>rfl) i (fun x s=>D.2 ⟨G.mul (G.rf m) (D.1 s).1,by simp[pF,w1_2,fC,(D.1 s).2,o]⟩) j
 let f:B×s.erase r⊕PLift (1<t)->ℤ:=Sum.elim (fun x=>cond x.1 (-(x.2.1.1+1)) (x.2.1.1+1)) fun _=>0
 have e:=Y (c r);dsimp[d]at e;rw[Function.update_eq_self]at e;rw[<-e,Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=(f ·)) (Int.cast_injective.comp ?_) ?_ ((natDegree_sum_le_of_forall_le M _ fun x m=>(natDegree_C_mul_le ..).trans<|(natDegree_prod_le ..).trans<|let⟨_,e,_,z⟩:=J x (D.1 m).1
 let l:=e.symm r;(sum_le_sum fun a _=>(mO ..).trans_eq (by
 simp[<-x.inner_map_map a (eb l),l,z,oC,qA]:_=ite (⟪a,eb l⟫=0) 0 1)).trans
 (not_lt.1 (w ⟨l,by simpa[q,c,card_filter]using ·⟩))).trans_lt<|by
 fin_cases t<;>simp[-mem_erase,B,O]at u⊢<;>omega),eval_zero]
 · rintro(⟨⟨⟨⟩,_⟩,_,_⟩|_)(⟨⟨⟨⟩,_⟩,_,_⟩|_)h<;>dsimp[f]at h<;>first|omega|congr 2;ext;dsimp;omega|congr 1;apply Subsingleton.elim
 rintro(⟨⟨b,o⟩,l,m⟩|p);exacts[let⟨e,m⟩:=mem_erase.1 m;L (E▸w2_m b e (by simpa[B,·]using o))
  (by simp[dv,r_6,oC,(D.1 m).2,(D.1 O).2]) (by cases b<;>simp[d,f,c,sgn,o',e]),L (E▸w2_s r p.1) (by simp[oC,(D.1 O).2]) (by simp[d,f,qW,jj])]
set_option maxHeartbeats 400000 in
lemma iX {n k S t} :(S:RSys n).R=clR t n->7<=k->S.Good k:=fun E k7 _ _ H O P K r=>w2_o E k7 O P K r fun W z G l u y C=>by
 classical
 let D:=@mem_filter;let U {a}(m:a∈S.R):=w2_c.1 (E▸m);let B:=ite (t=0) {false} univ
 choose F T h y using fun w=>y (ite (w∈W) w 1) (by split_ifs<;>simp[*,G.one])
 have Z {w}m:=if_pos m▸y w;have j (r:Perm (Fin n)):∃g∈W,∀w∈W,∀l,T (g*w) l=r (T w l):=let⟨g,a,q⟩:=iY E G r;⟨g,a,fun w b l=>bc fun o=>by
  have h:=Z (G.mul a b) l;change g (w _)=_ at h;rw[Z b,map_smul,q]at h
  simpa[eb,Ne.symm o,qA]using rQ (·.ofLp (r (T w l))) h⟩
 have x {g}u v (r:g∈clR t n)(m:g∉H):=let r:=E▸r;let f:=pF (S.ne0 r);let q:=ie S (w2_k E fun l=>ite (l=u) 1 (ite (l=v) 2 (l.1+3))).1;fun Q (X:∀a,_->_->_->f a∈_/\0<⟪f a,_⟫)=>mm (k:=k) S q P K<|mL G q K (mem_sdiff.2 ⟨D.2 ⟨r,Q⟩,m⟩) fun a s=>by
  rw[mem_inter,m4,D]at s⊢;exact if o:⟪a,g⟫=0 then by simpa[pF,w1_2,fC,o]using s else
  let⟨u,v⟩:=X a s.2 s.1.2 o;⟨⟨S.rf _ r _ s.1.1,v⟩,u⟩
 have M:=jn E K;extract_lets e d s at M;obtain⟨X,V,a,f,_,v,M⟩:=M;have C:=C.trans_le (M z);let M:=univ.filter (e z);let Q:=Mᶜ;have b:=tH n;have p:Q.card+_=n:=b▸M.card_compl_add_card;have Y {l}:l∈M↔l∉Q:=by simp[Q]
 have N {i j}(q:e i j):i∈Q↔j∈Q:=by simpa[Q,M]using not_congr ⟨(X.3 · q),(X.3 · (X.2 q))⟩
 have A {a b i j}:dv a b i j∈H->e i j:=by rw[w2_i K];cases a==b;exacts[Or.inr∘Or.inl,Or.inr∘Or.inr]
 have J {b l}(h:1<t):(sgn b*scC t)•eb l∈H↔s l:=by
  cases b<;>simp[s,sgn,(by omega:t=2\/t=3)];exact⟨(by simpa using K.2.1 _ ·),K.2.1 _⟩
 have w (o:t≠0):=bc fun g:¬d z=>by
  have(q:s z):M.card<=1:=card_le_card fun _ m=>mem_singleton.2<|bc (g<|(f q (D.1 m).2).2<|Ne.symm ·)
  have⟨c,w⟩:M.card=n/\n=ite (t=1) 5 4:=by
   simp only[M,s,g,o,if_false]at this p u C⊢;split_ifs at u C⊢<;>first|omega|have:=this ‹_›;omega
  obtain⟨f,g⟩:=a z g;have v i:=(D.1<|eq_univ_of_card M (by simp[c])▸mem_univ i).2;have:=w2_a f▸card_le_card (image_subset_iff.2 fun _ m=>(g (v _) (v _) (mem_offDiag.1 m).2.2).1);rw[E,rm]at l;split_ifs at l w<;>subst w<;>omega
 by_cases O:∃u,1<t/\¬s u/\∀j≠u,e u j->d u
 · obtain⟨u,l,c,w⟩:=O;refine x u u (w2_s u) (c ⟨by omega,·⟩) (by simp[qW,jj,qD]) fun a m
   q o=>?_;obtain⟨x,y,i,j,h,-,rfl⟩|⟨_,b,i,rfl⟩:=U (K.1 m)
   · wlog r:u=i generalizing x y i j
     · rw[w2_d]at m q o⊢;exact this y x j i h.symm m q o (bc (o<|by simp[oC,og h.symm,r,·]))
     subst r;rw[(by simp only[dv,map_add,map_smul];simp[pF,oA (qD t).ne',bne_iff_ne.2 h.symm,sZ,w2_g]:pF _ (dv x y u j)=dv x (!y) u j)]
     let p:=V (w j h.symm (A m)) h (A m);exact⟨(w2_i K x (!y)).2 ((x==!y).rec p.1 p.2.1),by
 simp[o',h.symm]at q⊢;cases x<;>cases y<;>dsimp[sgn]at q⊢<;>linarith[j.1.cast_nonneg (α:=ℝ)]⟩
   cases c ((bc (o<|by simp[qW,oC,kA,·]):i=u)▸(J l).1 m)
 have y:Q.card<=2:=by
  dsimp[M,s]at p C;split_ifs at u C<;>first|omega|let⟨_,g,_,q⟩:=‹d z›;cases v g.symm q ‹_›
 by_cases g:∃u∈Q,∃v∈Q,u≠v/\¬(e u v/\(t≠0->d u))
 · obtain⟨u,a,v,d,o,g⟩:=g;have R:{u,v}=Q:=eq_of_subset_of_card_le (by simp[subset_iff,a,d]) (by
   rwa[card_pair o]);simp_rw[<-R]at N;let b:=ite (pm false u v∈H) true false
   let c m r:=g ⟨.inr (.inl m),r⟩;have C:pm b u v∉H:=by
    dsimp[b];split_ifs with m;exacts[(c m fun _=>⟨v,o.symm,m,·⟩),m]
   refine x u v (w2_m b o fun r=>if_neg (c · (absurd r))) C (by
 rw[o'];cases b<;>norm_num[o.symm,sgn]) fun a m q r=>?_
   obtain⟨x,y,i,j,h,_,rfl⟩|⟨z,_,i,rfl⟩:=U (K.1 m)
   · rw[pm]at r;nth_rw 2[dv]at r;simp only[r_6,oC,og h]at r
     have d:=N (A m);simp at d;have e:=bc fun e=>r (by have d:=mt d.2 e;simp[ty]at e d;simp[e,d]);have p:=(w2_i K x y).1 m;have w:=(w2_i K y x).1 (w2_d▸m);dsimp[b]at C r
     split_ifs at C with g<;>rcases e,d.1 e with⟨rfl|rfl,rfl|rfl⟩<;>first|cases h rfl|
     cases x<;>cases y<;>first|cases C p|cases C w|simp[g,h,sgn]at r
   have l:i=u\/i=v:=bc (r<|by rw[qW,tp];simp[og o,not_or.1 ·]);have x:=(J z).1 m
   have y:=bc fun w=>O ⟨swap u v i,z,w,fun a n j=>by
 obtain rfl:a=i:=by rcases l with rfl|rfl<;>(simp at n;simpa[n]using N j)
 cases w (f x (X.2 j)).1⟩
   have w:b=_:=if_neg fun j=>c j fun _=>(f (l.elim (·▸x) (by simpa[·]using y)) (A j)).2 o
   rw[map_smul,(by simp[pF,w,qK _ _ o,sgn]:pF _ _=eb (swap u v i))];exact⟨(J z).2 y,by
 rcases l with rfl|rfl<;>simp[qW,jj,o.symm]at q⊢<;>linarith⟩
 have C {i j}o (q:i∈Q↔j∈Q):=if h:i∈Q then bc (g ⟨i,h,j,q.1 h,o,·⟩)else let a:=(D.1 (Y.2 h)).2
 ⟨X.3 (X.2 a) (D.1 (Y.2 (mt q.2 h))).2,fun r=>if c:z=i then c▸w r else(V (w r) c a).2.2⟩
 have L {a b i j}o (r:t=0->a≠b):dv a b i j∈H↔_:=⟨N∘A,fun q=>(w2_i K a b).2<|let⟨l,c⟩:=C o q
  if w:t=0 then beq_eq_false_iff_ne.2 (r w)▸(l.resolve_left o).resolve_right (v o · w)
  else let p:=V (c w) o l;(a==b).rec p.1 p.2.1⟩;have X h b l:=(J (b:=b) h).2<|bc (O ⟨l,h,·,fun _
 o w=>(C o.symm (N w)).2 (by omega)⟩);clear V a f
 let f (x:(_×Fin n)×_):=pm x.2 x.1.1 x.1.2;let c l:ℝ:=↑(l.1+ite (l∈Q) (n+1) 1);obtain⟨r,e:c.Injective⟩:=w2_k E fun l=>l.1+ite (l∈Q) (n+1) 1;let O:=ie S r
 have w {a b i j}(x:i∉Q)(y:j∈Q):0<⟪dv a b i j,xi c⟫↔a:=by
  rw[o'];exact qP (Nat.cast_pos.2<|by simp[x]) (Nat.cast_lt.2<|by simp[x,y];omega)
 let q:=(M ×ˢ Q) ×ˢ B;have s:m4 S (xi c)\H=q.image f:=by
  ext;rw[mem_sdiff,m4,D,E];constructor
  · rintro⟨⟨r,m⟩,g⟩;obtain⟨a,b,i,j,o,y,rfl⟩|⟨h,b,i,rfl⟩:=w2_c.1 r
    · clear r;wlog d:j∈Q generalizing a b i j
      · have x:=bc (g<|(L o y).2<|iff_of_false · d);let r:=o.symm;let d:=Ne.symm∘y
        rw[w2_d (i:=i)]at m g⊢;apply this b a j i<;>assumption
      have p:i∉Q:=(g<|(L o y).2<|by simp[d,·]);obtain rfl:=(w p d).1 m;exact mem_image.2 ⟨((i,j),b),by by_cases h:t=0<;>simp[h,q,Y,p,d,B];simpa using y h,rfl⟩
    cases g (X h b i)
  simp only[mem_image,q,mem_product,Y];rintro⟨_,⟨⟨a,d⟩,m⟩,rfl⟩
  exact⟨⟨w2_m _ (a<|·▸d) (by simpa[B,·]using m),(w a d).2 rfl⟩,fun r=>a<|(N (A r)).2 d⟩
 have z:Set.InjOn f q:=fun((i,j),_)p((u,l),_)r m=>by
  simp only[mem_coe,q,mem_product,Y]at p r;rcases qd (p.1.1<|·▸p.1.2:i≠j)
   (r.1.1<|·▸r.1.2:u≠l) m with h|h<;>cases h;exacts[rfl,(r.1.1 p.1.2).elim]
 have a:=l.trans (qQ S O K.1 K.2.1).2.symm;have l:Q.card*M.card=ite (t=0) (2*k) k:=by
  have c:=a;rw[s,r_3 z]at c;split_ifs with h<;>simp[h,q,B,rX]at c⊢<;>omega
 have J {w}(m:w∈W)x y i j:w (dv x y i j)=dv (x==F w j) (y==F w i) (T w i) (T w j):=by
  simp[dv,Z m,sZ,w2_g]
 let E w:=(T w).injective;have I:q6 W H=W.filter fun w=>∀j∈Q,T w j∈Q:=filter_congr fun w m=>let g:=E w;⟨fun q j v=>bc fun r=>not_le.2 (by split_ifs at l<;>nlinarith only[l,y,k7]:Q.card<
 M.card)<|card_le_card_of_injOn (T w) (fun i x=>bc fun c=>Y.1 x<|(N<|A<|by
  simpa using gz (f:=w.toEquiv) q (J m ..▸(L (g.ne (Y.1 x<|·▸v:i≠j)) (by
  simp+contextual[h w])).2 (iff_of_false c r):w (pm false i j)∈H)).2 v) g.injOn,fun q a r=>by
  obtain⟨_,_,i,j,o,c,rfl⟩|⟨h,_,_,rfl⟩:=U (K.1 r)
  · exact J m ..▸(L (g.ne o) (by simp+contextual[h w,c])).2 (by simp[fun l=>(⟨(by
 simpa using gz q ·),q l⟩:T w l∈Q↔_),N (A r)])
  rw[map_smul,Z m,sZ,mul_right_comm,w2_g];exact X h _ _⟩;refine mm S O P K fun _ X=>?_
 have d ⦃i j⦄:=@e i j∘(sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1
 let U i r:=(c i-c r)^(2*k)+ite (t=0) 0 ((c i+c r)^(2*k));let V i r:=ite (t=0) (c i-c r)
  (c i^2-c r^2);let R Z:=ite (t=0) 1 ((-1)^k)*((∑i∈univ\Z,∑r∈Z,U i r)/∏i∈univ\Z,∏r∈Z,V i r)
 have w u (m:u∈W):bTm k (q.image f) u (xi c)=R (Q.image (T u)):=by
  have o i r:(∑b∈B,⟪u (pm b i r),xi c⟫^(2*k))=U (T u i) (T u r)/\∏b∈B,⟪u (pm b i r),xi c⟫=-1*
  V (T u i) (T u r):=by
   by_cases o:t=0<;>simp[o,B,U,V,J m,o',h,r8]<;>[skip;cases F u r<;>cases F u i]<;>dsimp[sgn]<;>constructor<;>ring
  dsimp only[R];rw[(by ext;simp[Y,<-(T u).eq_symm_apply]:univ\Q.image (T u)=M.image (T u)),bTm,sum_image z,prod_image z];simp only[q,f,sum_product,prod_product,o,prod_mul_distrib,prod_const,card_product,rX M.card,l,sum_image (E u).injOn,prod_image (E u).injOn]
  split_ifs<;>[rw[n1p];simp[div_eq_inv_mul,<-inv_pow]]<;>ring
 rw[ik G O (by omega) X r,s,sJ rfl w];clear x s w;have Z (a r:ℤ){d}{y w x s}{u:ℝ}(h:d∣r.natAbs)(f:s=u)(g:w=s)(p:y*u=x*(a*r)):∃m:ℤ,y*w=m*x*d:=let⟨b,h⟩:=Int.ofNat_dvd_left.2 h;⟨a*b,by rw[g,f,p,h];push_cast;ring⟩
 obtain⟨u,h⟩|⟨u,v,o,h⟩:=Or.imp card_eq_one.1 card_eq_two.1 (by
 cases h:Q.card<;>rw[h]at l<;>split_ifs at l<;>omega)
 · simp[h]at p l;simp_rw[I,h,image_singleton,mem_singleton,forall_eq];rw[G.orb univ (T · u) u (by simp) (fun a _=>let⟨g,m,q⟩:=j (swap u a);⟨g,m,by simp+contextual[q,swap_apply_eq_iff]⟩) (R {·})];simp_rw[R,sdiff_singleton_eq_erase];split_ifs at l with q;exacts[Z 1 (_:ℕ) (jo k) (evA1 (k:=k) (by omega) (by omega) e) (by simp[q,U,V]) (by push_cast;ring),Z 1 _ (lH k) (rQ ((-1)^k*·)<|evD1 (k:=k) (by omega) (by omega) d) (by simp[q,U,V,<-sH]) (by simp[<-rW (_^k),<-mul_pow])]
 simp[h,o]at p l;let g w:=(T w u,T w v);let X:=(univ ×ˢ univ).filter fun x:_×Fin n=>x.1≠x.2;have O:=G.orb X g (u,v) (fun w _=>by simp[X,g,(E w).ne o]) fun(a,b)m=>let s:=swap u a;let⟨x,y,q⟩:=j (swap (s v) b*s);⟨x,y,fun w r=>by simp[s,g,q w r,swap_apply_eq_iff,swap_apply_of_ne_of_ne (by simpa[s]using s.injective.ne o) (D.1 m).2]⟩
 let y x:=x=(u,v)\/x=(v,u);have C:=O fun x=>ite (y x) 1 0;rw[sum_boole,sum_boole]at C;simp[(by
 ext;simp+contextual[X,y,or_imp,o,o.symm]:X.filter y={(u,v),(v,u)}),o,(by
 ext w;rw[I,h];simp[y,g];exact fun _=>⟨by tauto,by
 rintro⟨a|a,b|b⟩<;>first|cases o<|E w (a.trans b.symm)|tauto⟩:W.filter (y<|g ·)=q6 W H)]at C
 simp_rw[h,image_insert,image_singleton];rw[O fun x=>R {x.1,x.2},C,sJ rfl fun x m=>by
 simp only[R,sum_pair (D.1 m).2,prod_pair (D.1 m).2,(by ext;simp[and_comm]:univ\{x.1,x.2}=(univ.erase x.1).erase x.2)];rfl]
 split_ifs at l with q
 · exact Z ((-1)^(k+1)) (_:ℕ) (jd k) (evA2 (k:=k) (by omega) (by omega) e) (by simp[q,U,V];rfl) (by rw[Nat.choose_succ_succ];push_cast;ring)
 subst l;exact Z (-4) (_:ℕ) (h' (by omega)) (evD2 (b:=M.card) (by omega) (by omega) d)
  (by simp[q,U,V,<-Nat.mul_assoc];rfl) (by push_cast;ring)
def f4S:Finset (Euc 4):=scR 1 4∪univ.image fun e:Fin 4->Bool=>xi fun i=>sgn (e i)/2
def f4R:Finset (Euc 4):=dR 4∪f4S
def oE (a b:ℕ):Prop:=1<=a/\(b=a*(a+1)\/4<=a/\b=2*a*(a-1)\/a=6/\b=72\/a=7/\b=126\/a=8/\b=240)
def w3_P:Finset (Fin 4×Fin 4):={(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}
lemma w3_l {q} (m:q∈w3_P):q.1<q.2:=by fin_cases m<;>simp
lemma w3_m:let Q:Finset ((Bool×Bool)×_):=univ ×ˢ w3_P;
  let g x:=dv x.1.1 x.1.2 x.2.1 x.2.2;dR 4=Q.image g/\Set.InjOn g ↑Q:=by
 intro Q g;refine(and_iff_right_of_imp fun j=>(eq_of_subset_of_card_le (image_subset_iff.2 fun _ m=>dM.2 ⟨_,_,_,_,(w3_l (mem_product.1 m).2).ne,rfl⟩) (by rw[r_3 j];simp[Q,dCd,w3_P])).symm).2 fun⟨⟨_,_⟩,_,_⟩ p ⟨⟨_,_⟩,_,_⟩ q e=>?_;have a:=w3_l (mem_product.1 p).2;have b:=w3_l (mem_product.1 q).2
 (rcases qd a.ne b.ne e with _|_<;>simp_all);omega
lemma w3_a {P:Euc 4->Prop} (h:∀ a b,∀ q∈w3_P,P (dv a b q.1 q.2)):
    ∀ x∈dR 4,P x:=fun _ m=>let⟨_,p,e⟩:=mem_image.1 (w3_m.1▸m);e▸h _ _ _ (mem_product.1 p).2
lemma w3_i (c:Bool) (l:Fin 4):sgn c•eb l∈f4S:=mem_union_left _ (mem_image.2 ⟨(c,l),by simp⟩)
def w3_p:Euc 4 →ₗ[ℝ] Euc 4 where
 toFun x:=let f:=x.ofLp;xi fun i=>![f 0+f 1,f 0-f 1,f 2+f 3,f 2-f 3] i/2
 map_add' _ _:=by ext i;fin_cases i<;>simp[xi]<;>ring
 map_smul' _ _:=by ext i;fin_cases i<;>simp[xi]<;>ring
lemma w3_q:Function.LeftInverse ((2:ℝ)•w3_p ·) w3_p/\∀ x y,⟪w3_p x,y⟫ = ⟪x,w3_p y⟫:=⟨fun _=>by ext i;fin_cases i<;>simp[w3_p,xi]<;>ring,fun _ _=>by simp[PiLp.inner_apply,Fin.sum_univ_four,w3_p,xi];ring⟩
lemma w3_s:(dR 4).image w3_p=f4S:=eq_of_subset_of_card_le (image_subset_iff.2<|w3_a fun a b q h=>by
 refine if s:q=(0,1)\/q=(2,3) then mem_union_left _ (mem_image.2 ⟨(b,if a=b then q.1 else q.2),by simp,?_⟩) else mem_union_right _
  (mem_image.2 ⟨![b,if q.1=0 then b else !b,a,if q.2=2 then a else !a],by simp,?_⟩)
 all_goals ext l;fin_cases l<;>fin_cases h<;>simp_all<;>cases a<;>cases b<;>simp[w3_p,dv,eb,xi,sgn]<;>norm_num)<|(card_union_le ..).trans<|(add_le_add card_image_le card_image_le).trans<|by
  simp[r_3 w3_q.1.injective.injOn,dCd]
lemma w3_d {S:RSys 4} {H} (hH:S.IsCl H) (f:Euc 4 →ₗ[ℝ] Euc 4)
    [DecidablePred (f ·∈H)] (fr:∀{a},a∈dR 4->f a∈S.R):
    let u x:=f x∈H;let c:=((dR 4).filter u).card;(c<9\/c=12\/c=24)/\(c=8->∀ i,∃ j,u (pm false i j)/\u (pm true i j))/\(c=12->∃ v∈f4S,∀ x∈dR 4,u x↔⟪x,v⟫=0):=by
 intro u c;let U:Finset (Fin 4):={0,1,2,3};let w i j:=(if u (pm false i j) then 1 else 0)+if u (pm true i j) then 1 else 0;have g x:u (-x)↔u x:=by constructor<;>intro m<;>simpa[u] using hH.2.1 _ m
 have n {b i j}:u (dv false b i j)↔u (pm (!b) i j):=by simpa[pk] using g (pm (!b) i j)
 have r {b i j} (m:u (pm b i j)):u (pm b j i):=by
  cases b<;>[simpa[dv,sgn,rY] using(g _).2 m;simpa[u,dv,rY] using m]
 have p {a b i j l} (d:i≠l) (x:u (pm a i j)) (y:u (pm b j l)):u (pm (b != a) i l):=by
  have o:f (pm b j l)+f (if b then -pm a i j else pm a i j)=f (pm (b != a) i l):=by
   rw[<-map_add];congr 1;cases b<;>cases a<;>simp[dv,sgn]<;>abel
  exact show f _∈H from o▸hH.2.2 _ y _ (by cases b<;>[exact x;exact(g _).2 x])
   (o.symm▸fr (dM.2 ⟨_,_,_,_,d,rfl⟩))
 have z {i j} (_:i<j):w j i=w i j:=by simp[w,show ∀ b,u (pm b j i)↔_ from fun _=>⟨r,r⟩]
 have v {b i j l} (k:i≠l) (y:u (pm b j l)):w i j<=w i l:=by
  have q a (h:u (pm a i j)):=p k h y;cases b<;>dsimp[w]<;>split_ifs<;>first|omega|exact absurd (q false ‹_›) ‹_›|exact absurd (q true ‹_›) ‹_›
 have t:∀ q∈w3_P,w q.1 q.2<3/\(w q.1 q.2=0\/∀ l∈U,l≠q.1->l≠q.2->w l q.1=w l q.2):=fun q _=>⟨by dsimp[w];split_ifs<;>omega,if x:u (pm false q.1 q.2) then .inr fun _ _ a b=>(v b x).antisymm (v a (r x))
  else if y:u (pm true q.1 q.2) then .inr fun _ _ a b=>(v b y).antisymm (v a (r y))
  else .inl (by simp[w,x,y])⟩
 have k:c=2*∑ q∈w3_P,w q.1 q.2:=by
  dsimp[c];rw[w3_m.1,card_filter,sum_image w3_m.2,sum_product,sum_comm,sH]
  exact sJ rfl fun q _=>by
   dsimp[w,u,pm]at n⊢;simp only[tF,Fintype.sum_bool]
   by_cases a:f (dv true false q.1 q.2)∈H<;>by_cases b:f (dv true true q.1 q.2)∈H<;>simp[n,a,b]
 have m l:l∈U:=by fin_cases l<;>simp[U]
 generalize e:w=W at k t z;simp only[w3_P,U,sum_insert,sum_singleton,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,Prod.mk.injEq,ne_eq,Fin.reduceEq,not_false_eq_true,not_true_eq_false,and_false,false_and,or_self,true_implies,false_implies,z,Fin.reduceLT]at k t
 refine⟨by omega,fun _ i=>?_,fun _=>?_⟩
 · have d:=m i;obtain⟨j,_,h⟩:∃ j∈U,W i j=2:=by fin_cases d<;>simp[U,z]<;>omega
   rw[<-e]at h;dsimp[w]at h;split_ifs at h<;>first|omega|exact⟨j,‹_›,‹_›⟩
 · obtain⟨v,s,h⟩:∃ v∈f4S,∀ b,∀ q∈w3_P,u (pm b q.1 q.2)↔⟪pm b q.1 q.2,v⟫=0:=if o:W 0 1=1 then by
    let s l:=if l=0\/u (pm false 0 l) then true else false
    have q {l} (j:l≠0):u (pm (!s l) 0 l):=by
     have d:=m l;have:W 0 l=1:=by fin_cases d<;>[contradiction;omega;omega;omega]
     rw[<-e]at this;dsimp[w]at this;simp only[s,j,false_or]
     split_ifs at this⊢<;>first|omega|assumption
    refine⟨_,mem_union_right _ (mem_image.2 ⟨s,by simp,rfl⟩),fun b y m=>?_⟩
    obtain⟨c,h⟩:w y.1 y.2=1/\u (pm (s y.2 != s y.1) y.1 y.2):=⟨e▸by fin_cases m<;>dsimp<;>omega,let n:=((Fin.zero_le _).trans_lt (w3_l m)).ne'
      if h:y.1=0 then by simpa[h,s] using q n else by
      have:=p (w3_l m).ne (r (q h)) (q n);revert this;cases s y.1<;>cases s y.2<;>simp⟩
    clear k t e;dsimp[w]at c;rw[o'];generalize s y.2=a,s y.1=d at h⊢
    cases b<;>cases a<;>cases d<;>norm_num[sgn]<;>first|exact h |
     (split_ifs at c<;>first|omega|assumption|contradiction)
    else by
    let z:Fin 4:=if W 0 1=0 then if W 0 2=0 then 0 else 1 else if W 0 2=0 then 2 else 3;refine⟨_,w3_i true z,fun b p m=>?_⟩
    have:w p.1 p.2=if z=p.1\/z=p.2 then 0 else 2:=e▸by
     by_cases a:W 0 1=0<;>by_cases d:W 0 2=0<;>fin_cases m<;>simp[z,a,d]<;>omega
    clear_value z;clear k t e o;dsimp[w]at this;rw[inner_smul_right,og (w3_l m).ne]
    cases b<;>split_ifs at this⊢<;>norm_num[sgn]<;>omega
   exact⟨v,s,w3_a fun a b q m=>by cases a<;>[rw[<-sw (dv ..),pk,g,inner_neg_left,neg_eq_zero];skip]<;>exact h _ q m⟩
def w3_c:Fin 4->ℝ:=![-3,5,2,1]
def w3_t (a b x y:ℝ):ℝ:=let l:=[b+x,b-x,b+y,b-y,a+x,a-x,a+y,a-y,a,b]++[x+y,-x-y,x-y,y-x].map ((a+b+ ·)/2);(l.map (·^14)).sum/l.prod
lemma w3_e:(∑ q∈w3_P,∑ s:Bool×Bool,let c:=w3_c∘(swap 0 q.1*swap 1 q.2)
    w3_t (sgn s.1*c 1) (sgn s.2*c 0) (c 2) (c 3))=78:=by
 simp[w3_P,tF,swap_apply_def,w3_c];norm_num[sgn,w3_t]
lemma i9 {k:ℕ} {S:RSys 4} (hS:S.R=f4R) (hk:k=7\/13 <= k):S.Good k:=fun W p H hW hp hH hc=>by
 classical have l {a} (m:a∈dR 4):a∈S.R:=by simp[hS,f4R,m]
 have e {a} (m:a∈f4S):a∈S.R:=by simp[hS,f4R,m]
 have P {y} (s:y∈f4S):=mem_image.1 (w3_s.symm▸s);have g {s}:=w3_q.1.injective.injOn (s:=s)
 have M {x} (h:x∈f4S):⟪x,x⟫=1:=by
  rcases P h with⟨a,m,rfl⟩;have:=dNm m;nth_rw 2[<-w3_q.1 a]at this
  rw[inner_smul_right,<-w3_q.2]at this;linarith
 have z {x y c} (a:x∈H) (b:y∈H) (o:x+y=c) (r:c∈S.R):=o▸hH.2.2 _ a _ b (o.symm▸r);have j:Disjoint (dR 4) f4S:=disjoint_left.2 fun _ a b=>by linarith[dNm a,M b]
 have C p [DecidablePred p]:=j.mono (filter_subset p _) (filter_subset p _)
 have U {w} (u:w∈W) {a} (m:a∈dR 4):=(mem_union.1 (hS▸hW.map u a (l m))).resolve_right
  fun s=>by linarith[dNm m,M s,w.inner_map_map a a]
 have i {w} (u:w∈W) {a} (m:a∈f4S):=(mem_union.1 (hS▸hW.map u a (e m))).resolve_left
  fun d=>by linarith[M m,dNm d,w.inner_map_map a a]
 have N {q} (h:S.IsPos q):=(qQ S h hH.1 hH.2.1).2;have K:=N hp;rw[hc,hS,f4R,card_union_of_disjoint j,<-w3_s,r_3 g,dCd]at K;obtain rfl:k=7:=by omega
 let G (f:Euc 4 →ₗ[ℝ] Euc 4):=(dR 4).filter (f ·∈H)
 have B:=w3_d hH w3_p fun m=>e (w3_s▸mem_image_of_mem _ m)
 have:(G w3_p).card+(G .id).card=20:=by
  simp only[G,LinearMap.id_apply];rw[<-r_3 g,<-filter_image (p:=(·∈H)),w3_s,rY,<-card_union_of_disjoint (C _),<-filter_union,<-f4R,<-hS,filter_mem_eq_inter,inter_eq_right.2 hH.1];omega
 have A:(G w3_p).card=12:=by
  have q:=w3_d hH .id l;have:=q.1;have:=B.1;dsimp[G]at *;by_contra
  rcases q.2.2 (by omega) with⟨v,s,g⟩
  have o:w3_p v=0:=qc fun i=>by
   rcases B.2.1 (by omega) i with⟨_,x,y⟩;rcases P (w3_i true i) with⟨a,d,e⟩
   rw[<-w3_q.1 a,e]at d;rw[inner_zero_left,tp,<-w3_q.2]
   simpa[sgn,inner_smul_left] using(g _ d).1 (z y (hH.2.1 _ x) (by
    dsimp;rw[<-map_neg,<-map_add,<-map_smul];congr 1;simp[dv,sgn,two_smul];abel) (l d))
  have:=M s;rw[<-w3_q.1 v,o]at this;simp at this
 have v (q:Perm _) a b:∃ g∈W,∀ l,g (eb l)=
   (if l=0 then -sgn b else if l=1 then sgn a else 1)•eb (q l):=by
  let r (c:Bool) i:oJ 4:=if c then 1 else pF (S.ne0 (e (w3_i true i)))
  have f c i:r c i∈W/\∀ l,r c i (eb l)=(if l=i then sgn c else 1)•eb l:=by
   cases c<;>[refine⟨hW.rf (e (w3_i true i)),fun l=>?_⟩;simp[r,hW.one,sgn]]
   change fC _ _=_;rw[show sgn true=1 from rfl,s3,fC,kA,kA,if_pos rfl]
   split_ifs<;>simp[*,sgn,two_smul]
  exact q.swap_induction_on ⟨r (!b) 0*r a 1,hW.mul (f ..).1 (f ..).1,fun l=>by
   fin_cases l<;>simp[(f (!b) 0).2,(f a 1).2,n']⟩ fun _ _ _ n ⟨g,u,e⟩=>let m:=l (dM.2 ⟨true,false,_,_,n,rfl⟩);⟨pF (S.ne0 m)*g,hW.mul (hW.rf m) u,fun x=>by
    change pF (S.ne0 m) (g (eb x))=_;rw[e,map_smul,show pF (S.ne0 m) _=_ from jV false n _]
    simp[sgn,Perm.mul_apply]⟩
 let K:Euc 4:=pm false 0 1;have J:K=xi ![-1,1,0,0]:=by ext l;fin_cases l<;>simp[K,dv,eb,xi,sgn]
 have y:∀ x∈dR 4,∃ g∈W,g K=x:=w3_a fun a b q m=>let⟨g,u,e⟩:=v (swap 0 q.1*swap 1 q.2) a b
  ⟨g,u,by fin_cases m<;>simp[K,dv,sgn,e,swap_apply_def]⟩
 rcases B.2.2 A with⟨_,s,o⟩;rcases P s with⟨L,D,rfl⟩
 have b {y} (s:y∈f4S):y∈H↔⟪y,L⟫=0:=let⟨a,d,e⟩:=P s;by simpa[<-e,w3_q.2] using o a d
 rcases y _ D with⟨E,n,x⟩;have t:E.symm∈W:=hW.inv n
 have Q {y} (s:y∈f4S):_↔⟪y,K⟫=0:=(b (i n s)).trans (by simp[<-x])
 have O {a} (d:a∈dR 4):a∈H↔|⟪a,L⟫|≠1:=by
  have f:∀ x∈dR 4,E x∈H->|⟪x,K⟫|≠1:=w3_a fun u v q t h o=>by
   have k:⟪sgn (!u)•eb q.2,K⟫=0/\⟪sgn v•eb q.1,K⟫≠0:=by
    revert o;fin_cases t<;>cases u<;>cases v<;>simp[J,o',jj,sgn]<;>norm_num
   exact k.2 ((Q (w3_i ..)).1 (z h ((Q (w3_i ..)).2 k.1) (by
    rw[<-E.map_add];congr 1;simp[dv,<-n']) (e (i n (w3_i ..)))))
  suffices (dR 4).filter (E ·∈H)=(dR 4).filter (|⟪·,K⟫|≠1) by
   simpa[U t d,<-x,ipM] using Finset.ext_iff.1 this (E.symm a)
  exact eq_of_subset_of_card_le (fun _=>by simp +contextual[f]) ((show _=8 by
   rw[w3_m.1,card_filter,sum_image w3_m.2,sum_product,sum_comm];simp only[tF,Fintype.sum_bool];simp[w3_P,J,o']
   dsimp[sgn];norm_num).trans_le ((by omega:_<=(G .id).card).trans (card_le_card_of_injOn E.symm (fun _ m=>let p:=mem_filter.1 m;mem_filter.2 ⟨U t p.1,by simpa using p.2⟩) E.symm.injective.injOn)))
 let Z:=xi w3_c;let V M:=f4R.filter (⟪·,M⟫=1)
 let R (c:Bool) a:=⟪a,Z⟫≠0/\(0<⟪a,Z⟫/\(if c then ⟪a,K⟫≠0 else |⟪a,K⟫| = 1)↔⟪a,K⟫=1)
 have q:∀ b∈dR 4,R false b/\R true (w3_p b):=w3_a fun u v _ m=>by
  fin_cases m<;>cases u<;>cases v<;>(dsimp[R,Z];simp only[w3_q.2,J];dsimp[w3_p];simp only[o'];dsimp[w3_c,xi,sgn];norm_num)
 have R a (r:a∈S.R):⟪a,Z⟫≠0:=(mem_union.1 (by rwa[hS]at r)).elim (fun d=>(q _ d).1.1)
  fun s=>let⟨_,d,e⟩:=P s;by rw[<-e];exact(q _ d).2.1
 have Y:=ie S (z:=E Z) fun _ m=>by simpa[ipM] using R _ (hW.map t _ m)
 have c:m4 S (E Z)\H=V L:=ext fun a=>by
  simp only[m4,V,hS,mem_sdiff,mem_filter,and_assoc,and_congr_right_iff]
  intro r;rcases mem_union.1 r with d|s
  · rw[O d,not_ne_iff,<-x];simpa[ipM] using(q _ (U t d)).1.2
  · rcases P (i t s) with⟨_,d,e⟩;rw[b s,<-x];simpa[e,ipM] using(q _ d).2.2
 let F M z:=(∑ a∈V M,⟪a,z⟫^14)/∏ a∈V M,⟪a,z⟫
 have X {u} (v:u∈W) M z:F (u M) z=F M (u.symm z):=by
  dsimp[F];rw[<-show(V M).image u=V (u M) from ext fun a=>by
   simp only[V,<-hS,mem_image,mem_filter];exact⟨fun⟨_,⟨r,o⟩,e⟩=>e▸⟨hW.map v _ r,by simpa using o⟩,fun⟨r,o⟩=>⟨u.symm a,⟨hW.map (hW.inv v) _ r,by simpa[ipM] using o⟩,by simp⟩⟩]
  have i {s}:=u.injective.injOn (s:=s);simp[sum_image i,prod_image i,ipM]
 have o (q:Perm _) s t:F (dv s t (q 0) (q 1)) Z=
   w3_t (sgn s*w3_c (q 1)) (sgn t*w3_c (q 0)) (w3_c (q 2)) (w3_c (q 3)):=by
  rcases v q s t with⟨u,v,e⟩
  rw[show dv s t (q 0) (q 1)=u K by simp[K,dv,sgn,e],X v]
  generalize p:sgn s*w3_c (q 1)=a,r:sgn t*w3_c (q 0)=b
  rw[show u.symm Z=xi ![-b,a,w3_c (q 2),w3_c (q 3)] from qc fun l=>by rw[kh (xi _),ipM,u.symm_symm,e,inner_smul_right,kh];dsimp[Z,xi];(fin_cases l<;>simp[<-p,<-r])]
  dsimp[F,V,w3_t];let k (a:ℝ):=a^14;change (∑ a∈_,k _)/_=(List.map k _).sum/_;clear_value k;rw[f4R,filter_union,sum_union (C _),prod_union (C _),<-w3_s];simp only[sum_filter,prod_filter,sum_image g,prod_image g,w3_q.2,w3_m.1,sum_image w3_m.2,prod_image w3_m.2,sum_product,prod_product,sum_comm (t:=w3_P),prod_comm (t:=w3_P),J];simp[w3_P];dsimp[w3_p];simp only[tF,Fintype.prod_prod_type,Fintype.sum_bool,Fintype.prod_bool,o'];dsimp[xi,sgn];norm_num;simp only[rZ,rW];congr 1
  · repeat
     congr 1
     · congr 1;ring
  · repeat
     congr 1
     · ring
 refine mm S Y hp hH fun z h=>⟨13,?_⟩
 rw[ik hW Y (by have:=N hp;have:=N Y;omega) h R,sJ rfl fun w u=>show _=F (w L) Z by simp[bTm,c,X u,F,ipM],hW.orb (dR 4) (· L) L (fun _ m=>U m D) (fun _ d=>by rcases y _ d with⟨g,u,rfl⟩;exact
   ⟨g*E.symm,hW.mul u t,fun _ _=>by simp[<-x,E.symm_apply_eq]⟩) (F · Z),
  show(∑ M∈dR 4,F M Z)=78 by
   rw[w3_m.1,sum_image w3_m.2,sum_product,sum_comm,<-w3_e];refine sJ rfl fun q m=>sJ rfl fun _ _=>?_;dsimp only[Function.comp]
   rw[<-o (swap 0 q.1*swap 1 q.2)];exact rQ (F · Z) (by fin_cases m<;>simp[swap_apply_def]),
  show(q6 W H).card=2*(W.filter (· L=L)).card by
  let r:=S.ne0 (l D);let s:=pF r;have e:s L = -L:=gt r
  have d {a c} (o:s a=c):(W.filter (· L=a)).card<=(W.filter (· L=c)).card:=card_le_card_of_injOn (s * ·) (fun _ m=>let p:=mem_filter.1 m
    mem_filter.2 ⟨hW.mul (hW.rf (l D)) p.1,o▸rQ s p.2⟩)
    fun _ _ _ _=>mul_left_cancel
  have h {w} (u:w∈W):(∀ a∈H,w a∈H)↔w L=L\/w L = -L:=⟨fun h=>by
   have f c d:⟪E.symm (w L),xi fun i=>sgn (![true,true,c,d] i)/2⟫=0:=by
    have m:_∈f4S:=mem_union_right _ (mem_image.2 ⟨![true,true,c,d],by simp,rfl⟩);rw[tp];simpa[ipM] using(b (i (hW.inv u) (i n m))).1 (gz (f:=w.toEquiv) h ((Q m).2 (by rw[tp];simp only[K,o'];norm_num[sgn])))
   have:=U t (U u D);rw[<-x]at f this;simp only[<-x,<-map_neg,<-E.symm_apply_eq];revert f
   generalize E.symm (w (E K))=y at this⊢;revert y this;exact w3_a fun a b _ m k=>by
    have:_/\_/\_:=⟨k true true,k true false,k false true⟩;simp only[o']at this;fin_cases m<;>cases a<;>cases b<;>(dsimp[sgn]at this;norm_num only[and_false,false_and]at this)<;>[exact .inr (pk (n:=4) true false 0 1).symm;exact .inl rfl],
   fun h a m=>by
   have k : |⟪w a,L⟫| = |⟪a,L⟫|:=by
    rcases h with e|e<;>simpa[e] using rQ abs (w.inner_map_map a L)
   exact(mem_union.1 (show a∈f4R from hS▸hH.1 m)).elim
    (fun d=>(O (U u d)).2 (k.symm▸(O d).1 m))
    fun r=>(b (i u r)).2 (by simpa[(b r).1 m] using k)⟩
  rw[tw,q6];nth_rw 2[(d e).antisymm (d (by simp[e]))]
  simp only[card_filter,<-sL];exact sJ rfl fun w u=>by
   simp only[h u];by_cases a:w L=L
   · rw[if_pos (.inl a),if_pos a,if_neg fun c:w L = -L=>r (by
      simpa[<-two_smul ℝ] using eq_neg_iff_add_eq_zero.1 (a.symm.trans c))]
   · by_cases c:w L = -L<;>[rw[if_pos (.inr c),if_neg a,if_pos c];simp[a,c]],hmg7]
 push_cast;ring
lemma kI {d C k:ℕ} (hE:d=6/\C=72\/d=7/\C=126\/d=8/\C=240)
    (hk:k=7\/k=19\/k=22\/61 <= k) (L:List (ℕ×ℕ)) (hL:∀ x∈L,oE x.1 x.2)
    (hr:(L.map Prod.fst).sum <= d) (hc:(L.map Prod.snd).sum+4*k=C):False:=by
 let P s t:=t<=4*s-2\/t<12*s-23/\t<3*s+16\/39<t/\t<3*s+26\/55<t/\t<=12*s\/6<s/\t=126\/s=8/\(t<129\/t=240)
 have:(L.map Prod.fst).sum<9->P (L.map Prod.fst).sum (L.map Prod.snd).sum:=by
  clear hr hc;induction L with|nil=>simp[P]|cons x M i=>
   rcases x with⟨a,b⟩;intro u;simp only[List.map_cons,List.sum_cons,P]at u⊢
   have:=i (fun _ m=>hL _ (.tail _ m)) (by omega);dsimp[P]at this
   rcases hL _ (.head _) with⟨_,e|⟨_,e⟩|_⟩<;>[dsimp at e;dsimp at e;omega]<;>(rw[e];rcases a with _|_|_|_|_|_|_|_|_|_<;>omega)
 have:=this (by omega);dsimp[P]at this;omega
def w4_e {r n} (e:Fin n->Euc r):Euc n →ₗ[ℝ] Euc r:=⟨⟨fun x=>∑ i,x.ofLp i•e i,fun _ _=>by simp[sY,sL]⟩,fun _ _=>by simp[mul_smul,smul_sum]⟩
abbrev pD {r n} (q:ℝ) (e:Fin n->Euc r):=∀ i j,⟪e i,e j⟫ = if i=j then q else 0
abbrev qZ {r n} (q:ℝ) (e:Fin n->Euc r):=∑ i,e i=0/\∀ i j,⟪e i,e j⟫ = q *
 ((if i=j then 1 else 0)-(n:ℝ)⁻¹)
abbrev oL {r} (A:Set (Euc r)):=Module.finrank ℝ (Submodule.span ℝ A)
abbrev li:=@real_inner_comm
abbrev ke:=@inner_add_left
abbrev je:=@inner_add_right
abbrev k9:=@real_inner_smul_left
abbrev nJ:=@real_inner_smul_right
abbrev kP:=@real_inner_add_add_self
abbrev lZ:=@real_inner_sub_sub_self
abbrev nW:=@Submodule.subset_span ℝ
def nG:=@Submodule.span ℝ
abbrev mN:=@mem_image
abbrev lR:=@card_filter
abbrev kf:=@inner_neg_left
abbrev ns:=@Submodule.mem_span
abbrev lf:=@Fin.sum_univ_succ
abbrev l':=@linearIndependent_of_ne_zero_of_inner_eq_zero ℝ
abbrev kb:=@mem_image_of_mem
abbrev lV:=@forall_mem_image
abbrev j3:=@card_image_of_injective
abbrev j2:=@real_inner_self_nonneg
lemma m5 {q:ℝ} (h:0<q) {a:ℤ} (e:0 <= a*q):0 <= a:=by
 exact_mod_cast nonneg_of_mul_nonneg_left e h
lemma lw {n} {i:Fin n} (h:2 <= n):(⟨1-i.1 % 2,by omega⟩:Fin n)≠i:=by
 simp[Fin.ext_iff];omega
lemma l9 {r n} {f:Fin n->Euc r} {p:rJ ℝ _} (h:∀ i,f i∈p) (c:_->ℝ):
 ∑ i,c i•f i∈p:=sum_mem fun i _=>p.smul_mem _<|h i
lemma ql {r n} (e:Fin n->Euc r) (i:Fin n):w4_e e (eb i)=e i:=by simp[w4_e,eb]
lemma pY {r n} (e:Fin n->Euc r) (a b:Bool) (i j:Fin n):w4_e e (dv a b i j)=sgn
 a•e j+sgn b•e i:=by simp[dv,ql]
lemma w4_q {q:ℝ} (h:q≠0) {a b:ℤ} (e:(a:ℝ)*q=b*q):a=b:=Int.cast_inj.1<|mul_right_cancel₀ h e
lemma pL {r} {x y:Euc r} (h : ⟪x-y,x-y⟫ = 0):x=y:=sub_eq_zero.1 (by
 simpa using h)
lemma w4_0 {r n} {e:Fin n->Euc r} {y:Euc r} (h:∀ i,⟪y,e i⟫ = 0) (x:Euc n):
 ⟪w4_e e x,y⟫ = 0:=by rw[li];simp[w4_e,inner_sum,nJ,h]
lemma q7 {r n} {q:ℝ} {e:Fin n->Euc r} (o:pD q e) (x y:Euc n) : ⟪w4_e e x,w4_e
 e y⟫ = q * ⟪x,y⟫:=by
 simp[w4_e,sum_inner,inner_sum,k9,nJ,o];simp[PiLp.inner_apply,sH];ac_rfl
lemma qy {r n} {q:ℝ} (hq:0<q) {e:Fin n->Euc r} (o:pD q e):oL (Set.range e)=n/\n≤r:=by
 have l:=l' (fun i h=>by simpa[h,hq.ne]using o i i) fun _ _ h=>if_neg h▸o _ _;simpa
  using And.intro (finrank_span_eq_card l) l.fintype_card_le_finrank
lemma w4_D {r n} {q:ℝ} (hq:0<q) {f:Fin n->Euc r} (o:pD q f) (x:Euc r):
 let u:=x-∑i,(⟪x,f i⟫/q)•f i;(∀i,⟪u,f i⟫=0)/\⟪u,u⟫=⟪x,x⟫-(∑i,(⟪x,f i⟫/q)^2)*q:=⟨fun _=>by
  simp[inner_sub_left,sum_inner,k9,o,hq.ne'],by
  simp only[lZ,sum_inner,inner_sum,k9,nJ,o];simp[sI,sq,rW,hq.ne'];ring⟩
def q5 {r n} (f:Fin n->Euc r) (s:Fin n->Bool):=∑ i,(sgn (s i) /
2)•f i
lemma j4 {r n} {q:ℝ} {f:Fin n->Euc r} (o:pD q f) (s:Fin n->Bool) (i:Fin n) : ⟪q5 f s,f i⟫ = sgn (s i)/2*q:=by simp[q5,sum_inner,k9,o]
lemma kD {r n} {f:Fin n->Euc r} {w} (h:∀ i,⟪w,f i⟫ = 0) (s:Fin n->Bool) : ⟪w,q5 f s⟫ = 0:=by simp[q5,inner_sum,nJ,h]
lemma kZ {r n} (f:Fin n->Euc r) (s:Fin n->Bool):q5 f (!s ·) = -q5 f s:=by
 simp[q5,<-n',neg_div]
lemma kK {r n} {q:ℝ} {f:Fin n->Euc r} (o:pD q f) (s t:Fin n->Bool) : ⟪q5
 f s,q5 f t⟫ = (n-2*(univ.filter fun i=>s i≠t i).card)/4*q:=by
 rw[q5,sum_inner,lR,show(_-_:ℝ)=∑i,(1-if s i≠t i then 2 else 0) by simp[sH],sum_div,sI];exact sJ rfl fun i _=>by
  rw[k9,li,j4 o];cases s i<;>cases t i<;>simp[sgn]<;>ring
lemma nU {r n} {S:RSys r} {f:Fin n->Euc r} (h:(dR n).image (w4_e f)⊆S.R) (a b: Bool) {i j} (ne:i≠j):sgn a•f j+sgn b•f i∈S.R:=pY f a b i j▸h (kb _<|dM.2 ⟨_,_,_,_,ne,rfl⟩)
lemma l8 {r} {S:RSys r} {x} (h:x∈S.R) (b:Bool):sgn b•x∈S.R:=by
 cases b<;>simp[sgn,h,S.neg _ h]
lemma me {r n} {A:Finset _} (h:2 <= n) {f:Fin n->Euc r} (s:(dR n).image (w4_e f)⊆A) (i):f i∈nG ↑A:=by
 have m b:=nW<|s<|kb _<|dM.2 ⟨true,b,_,i,lw h,rfl⟩;convert(nG _).smul_mem 2⁻¹ (add_mem (m true)<|m false);simp[pY,sgn];module
lemma n3 {r n k} {S:RSys r} {R₀:Finset (Euc n)} {q:ℝ} (hq:0<q) (e:Fin n->Euc r) (hR:S.R=R₀.image (w4_e e)) (hG:∀ T:RSys n,T.R=R₀->T.Good k) (hc':(2≤n/\pD q e/\dR n⊆R₀)\/1≤n/\R₀=aR n/\qZ q e):S.Good k:=fun W p H U V Q c x v=>by classical
 have u:=hq.ne';let f:=w4_e e;let g:=q⁻¹•f.adjoint;let F(y:Finset _):={a∈R₀|f a∈y};have A x y:⟪f x,y
  ⟫=q*⟪x,g y⟫:=(by simp[g,nJ,f.adjoint_inner_right,u]);have M{a}(i:a∈R₀):f a∈S.R:=hR▸kb f i
 have⟨C,h⟩:(∀a∈R₀,g (f a)=a)/\∀i,e i∈nG ↑S.R:=by
  rcases hc' with⟨l,o,s⟩|⟨_,rfl,s,o⟩;
   (· exact⟨fun a _=>ext_inner_left ℝ fun x=>by nlinarith[A x (f a),q7 o x a],me l<|hR▸image_subset_image s⟩);exact⟨lV.2 fun _ _=>qc fun i=>mul_left_cancel₀ u (by
   rw[li,<-A,li];simp[f,ql,dv,sgn,ke,o,kA];ring),fun i=>by
   simpa[s,<-Nat.cast_smul_eq_nsmul (R:=ℝ),inv_smul_smul₀ (show(n:ℝ)≠0 by positivity)]using(nG ↑ S.R).smul_mem (n:ℝ)⁻¹ (show∑j,(e i-e j)∈_ from sum_mem fun j _=>if z:j=i then by simp[z]else
   nW (by simpa[f,pY,sgn,sub_eq_add_neg]using M (kb _ (by simp[z]:(j,i)∈_))))⟩
 have G{y}(i:y∈S.R):g y∈R₀/\f (g y)=y:=(by obtain⟨a,m,rfl⟩:=mN.1<|hR▸i;rw[C a m];exact⟨m,rfl⟩);have K{w:oJ r} i x:f (g<|w<|f x)=w (f x):=ns.1 (l9 h _) (((f∘ₗg).eqLocus 1).comap w.toLinearMap) fun _ m=>(G<|U.map i _ m).2;have X{a}(i:a∈R₀) x:g (fC (f a)<|f x)=
  fC a x+g (f x)-x:=(by
 simp only[fC,A,C a i,tT _ q,mul_div_mul_left _ _ u,map_sub,map_smul];abel);have
  R{a}(i:a∈R₀):=(by simpa[C a i]using(G<|S.neg _<|M i).1:-a∈R₀);have o x:f (g<|f x)=f x:=K U.one x;
 have q0 x y:⟪g y,x-g (f x)⟫=0:=mul_left_cancel₀ u (by rw[li,<-A];simp[o])
 let L w:oJ n:=if i:w∈W then LinearIsometry.toLinearIsometryEquiv ⟨g∘ₗw.toLinearMap∘ₗf+(1-g∘ₗf),fun x=>by
  simp only[norm_eq_sqrt_real_inner];dsimp;rw[kP,q0,show⟪g (w _),_⟫=⟪g (f x),_⟫from mul_left_cancel₀ u (by rw[<-A,<-A,K i,o,w.inner_map_map]),<-q0,<-kP,add_sub_cancel]⟩ rfl else
   1
 have B{a b}(i:a∈W)(j:b∈W):L (a*b)=L a*L b:=(by ext;simp[L,i,j,U.mul i j,K j,o]);have O:L 1=1:=(by
 ext;simp[L,U.one]);have J{y}(t:y⊆S.R):(F y).image f=y:=(by
 ext;rw[mN];exact⟨by rintro⟨_,a,rfl⟩;exact(mem_filter.1 a).2,fun m=>⟨_,mem_filter.2 ⟨(G<|t m).1,by rwa[(G<|t m).2]⟩,(G<|t m).2⟩⟩);have E:F p\F H=F (p\H):=(by ext;simp[F];tauto);have I{y}:
  Set.InjOn f ↑(F y):=fun _ a _ b r=>C _ (mem_filter.1 a).1▸C _ (mem_filter.1 b).1▸congr_arg g r;let
  ⟨m,P⟩:=hG ⟨R₀,fun m=>S.n0<|by simpa using M m,fun _=>R,fun _ m _ l i=>S.red _ (M m) _ l<|by
  simpa using M i,fun _ i _ m=>(S.cry _ (M i) _<|M m).imp fun _ r=>by rw[A,A,C _ i]at r;nlinarith,fun _ i _ m=>by simpa[X i,C _ m]using(G<|S.rf _ (M i) _<|M m).1⟩ rfl _ (F p) (F H) ⟨O▸kb L U.one,fun a b=>by
 obtain⟨_,i,rfl⟩:=mN.1 a;obtain⟨_,j,rfl⟩:=mN.1 b;exact B i j▸kb L (U.mul i j),fun a=>by
 obtain⟨_,i,rfl⟩:=mN.1 a;exact eq_inv_of_mul_eq_one_left (by rw[<-B (U.inv i) i,inv_mul_cancel,O]
  )▸kb L (U.inv i),fun a _ b=>by
 obtain⟨_,i,rfl⟩:=mN.1 a;simpa[L,i,C _ b]using(G<|U.map i _<|M b).1,fun i=>mN.2 ⟨_,U.rf<|M i,by ext;simp only[L,dif_pos (U.rf<|M i)];simp[pF,X i]⟩⟩ ⟨filter_subset ..,fun _ i=>by simp[F,i,R i,V.2 _ (M i)]⟩ ⟨filter_subset ..,by simp +contextual[F,R,Q.2.1],fun _ _ _ _ l=>by
  simp_all[F,Q.2.2 _ _ _ _ (map_add f _ _▸M l)]⟩ (by rw[E,<-r_3 I,J (sdiff_subset.trans V.1),c]) (f.adjoint x) fun _ i=>f.adjoint_inner_right _ _▸v _ (M i);have Z:=U.orb _ L 1 (fun _=>kb L)<|lV.2 fun _ i=>⟨_,i,fun _ j=>by simp[B i j]⟩
 exact⟨m,by
  rw[(sJ rfl fun _ i=>by
   rw[bTm];nth_rw 1 2 [<-J (sdiff_subset.trans V.1)];symm;simp[sum_image I,prod_image I,bTm,f.adjoint_inner_right,L,i,K i,o]).trans (Z (bTm k (F<|p\H) · (f.adjoint x))),<-E,P,show(#(q6 W H):ℝ)=_*#(q6 (W.image L)<|F H) by
   push_cast[q6,lR];exact(sJ rfl fun _ i=>if_congr (by
   nth_rw 1 [<-J Q.1];rw[lV];simp +contextual[F,L,i,C,K i,fun a b=>(G<|U.map i _<|M (a:=a) b).1]) rfl rfl).trans (Z (if∀a∈F H,· a∈F H then 1 else 0))];ring⟩
lemma w4_c {r} {S:RSys r} (ir:S.Irred) {A} (hA:A⊆S.R) (ne:A.Nonempty) (pr:A ≠S.R):∃ a∈A,∃ b∈S.R \ A,⟪a,b⟫≠0:=bc fun h=>ir.2 A ⟨hA,by aesop⟩ ne<|sdiff_nonempty.2<|pr∘hA.antisymm
lemma w4_f {r} {S:RSys r} {q:ℝ} (hq:0<q) {u v} (hu:u∈S.R) (hv:v∈S.R) (un: ⟪u,u⟫ = 2*q) (vu : ⟪v,u⟫ = -q):v+u∈S.R:=by
 have:=S.rf u hu v hv;rw[w1_2,fC,un,vu]at this;simpa[hq.ne']
lemma qt {r} {S:RSys r} {a b} (ha:a∈S.R) (hb:b∈S.R) (le : ⟪a,a⟫≤⟪b,b⟫) (nz: ⟪a,b⟫≠0):∃ d:ℤ,(d=1\/d=2\/d=3)/\⟪b,b⟫ = d * ⟪a,a⟫/\(d=1\/2 * ⟪a,b⟫ = d * ⟪a,a⟫\/2 * ⟪a,b⟫ = -d * ⟪a,a⟫):=by
 wlog g:0<⟪a,b⟫
 · simpa[neg_eq_iff_eq_neg,or_comm]using this ha (S.neg _ hb) (by simpa using le) (by simpa) (by
    simpa using nz.lt_of_le (not_lt.1 g))
 have:=S.pos ha;by_cases p:∃t:ℝ,b=t•a;· obtain⟨t,rfl⟩:=p;simp[S.red _ ha t (by
 nlinarith[nJ a a t]) hb]
 let⟨d,u⟩:=S.cry _ ha _ hb;let⟨n,v⟩:=S.cry _ hb _ ha;rw[li]at u;have:(0:ℝ)<n:=(by nlinarith);have
  :0<n/\n<=d/\d*n<4:=mod_cast(⟨this,by nlinarith,by nlinarith[li a b▸kn (S.ne0 ha) p]⟩:_/\(n:ℝ)<=d/\(d:ℝ)*n<4);obtain rfl:n=1:=(by nlinarith);exact⟨d,by omega,by simpa[u]using v.symm,.inr
  <|.inl u⟩
lemma w4_2 {r} {S:RSys r} (ir:S.Irred):S.R.card≤25\/∃ q>0,(∃ a∈S.R,⟪a,a⟫= q)/\∀ x∈S.R,⟪x,x⟫ = q\/⟪x,x⟫ = 2*q:=by classical
 let⟨a,o,M⟩:=S.R.exists_min_image (fun x=>⟪x,x⟫) ir.1;let q:=⟪a,a⟫;have h:=S.pos o;have I P {x}(u:x∈S.R)(b:P x)(c:∀u∈S.R,P u->∀v∈S.R,¬P v->⟪u,v⟫=0){y}(m:y∈S.R):=bc fun _:¬P y=>ir.2 (S.R.filter P) ⟨by simp,by aesop⟩ ⟨x,by aesop⟩ ⟨y,by aesop⟩;have Z{x}:=I (fun x=>∃y∈S.R,⟪y,y⟫=q/\⟪y,x⟫≠0) o ⟨a,o,rfl,h.ne'⟩ (fun u t ⟨y,b,e,_⟩ _ _ k=>bc fun _=>k ⟨pF (S.ne0 t) y,S.rf u t y b,by simpa using e,by simp[pF,fC,inner_sub_left,k9];aesop⟩) (y:=x);by_cases E:∃s∈S.R,⟪s,s⟫=q/\∃c∈S.R,⟪
 c,c⟫=3*q/\2*⟪s,c⟫=-3*q
 · obtain⟨s,b,n,c,t,C,p⟩:=E;let F(z:ℤ×ℤ):=(z.1+z.2:ℝ)•s+(z.2:ℝ)•c
   refine .inl ((card_mono fun _=>I (·∈(Icc (-2) 2×ˢIcc (-2) 2).image F) b (mN.2 ⟨(1,0),by
    simp[F]⟩) fun _ _ f x R k=>bc fun y=>k ?_).trans<|card_image_le.trans<|by simp);let⟨_,Y,N,l⟩:=Z
    R;let⟨d,D,P,_⟩:=qt Y R (N▸M x R) l;have K:=S.cry;let⟨m,A⟩:=K _ b _ R;let⟨j,B⟩:=K _ t _ R;let⟨u,G⟩:=K _ R _ b;let⟨v,V⟩:=K _ R _ t;rw[N]at P;simp only[n,C,P,li s x,li c x]at A B G V;let
    w:=m^2+3*m*j+3*j^2;have J:⟪x-F (m+j,m+2*j),x-F (m+j,m+2*j)⟫=↑(d-w)*q:=(by
    simp only[F,lZ,ke,je,k9,nJ,P,n,C,li s c,li s x,li c x];push_cast[w];linear_combination(2*m+3*j)*((m+2*j)*p-A)-(m+2*j)*B);have:0<w:=bc fun _=>by
    obtain⟨rfl,rfl⟩:m=0/\j=0:=⟨by nlinarith[tv (m+2*j)],by nlinarith[tv (2*m+3*j)]⟩;rcases mN.1 f with⟨_,_,rfl⟩;simp_all[F,ke,k9]
   obtain rfl:d=w:=(Int.le_of_dvd ‹_› ⟨u*(m+3*j)+v*j,w4_q h.ne' (by
    push_cast[w];linear_combination(m+3*j)*(G-A)+j*(V-B))⟩).antisymm (by linarith[m5 h (J▸j2)]
    );exact pL (by simpa using J)▸kb F (by
    simp;constructor<;>constructor<;>nlinarith[show w<=3 by omega,tv m,tv (m+3*j)])
 exact .inr ⟨q,h,⟨a,o,rfl⟩,fun x m=>by
  let⟨y,b,e,z⟩:=Z m;rcases qt b m (e▸M x m) z with⟨_,rfl|rfl|rfl,l,c⟩<;>simp_all
  cases E y b e _ (S.neg _ m) (by simpa) (by simp[c])⟩
lemma rc {P:ℕ->Prop} {B} (h:∃ n,P n) (b:∀ n,P n->n≤B):∃ n,P n/\∀ m,P m
 ->m≤n:=by
 classical let⟨_,p⟩:=h;exact⟨_,Nat.findGreatest_spec (b _ p) p,fun _ q=>Nat.le_findGreatest (b _ q) q⟩
lemma qV {r n} {S:RSys r} {q:ℝ} (hq:0<q) (hn:2≤n) {f:Fin n->Euc r} (hf: pD q f) (sb:(dR n).image (w4_e f)⊆S.R) {x} (xr:x∈S.R) (xn : ⟪x,x⟫≤2*q) {i} (nz : ⟪x,f i⟫≠0):(∃ b,(∀ k,⟪x-sgn b•f i,f k⟫ = 0)/\⟪x-sgn b•f i,x-sgn b•f i⟫ = ⟪x,x⟫ - q)\/x∈(dR n).image (w4_e f)\/∃ s,(∀ k,⟪x-q5 f s,f k⟫ = 0)/\⟪x-q5 f s,x-q5 f s⟫
 = ⟪x,x⟫ - n/4*q/\∀ k,2 * ⟪x,f k⟫ = sgn (s k)*q:=by
 have M b {k}(h:i≠k):∃m:ℤ,⟪x,f k⟫+sgn b*⟪x,f i⟫=m*q:=(S.cry _ (nU sb true b h) _ xr).imp fun _ e
  =>(by
 simp only[ke,je,k9,nJ,hf,h,h.symm,if_true,if_false,sgn,ite_mul]at e⊢;split_ifs at e⊢<;>linarith);let⟨a,_⟩:=M true (lw hn).symm;let⟨b,_⟩:=M false (lw hn).symm;choose z w g
  using fun k=>show∃z:ℤ,z%2=(a-b)%2/\⟪x,f k⟫=z/2*q from if h:i=k then⟨_,rfl,by
 simp_all[sgn];linarith⟩else let⟨m,_⟩:=M false h;⟨a-b+2*m,by omega,by simp_all[sgn];linarith⟩
 let s k:=0<z k;let⟨o,D⟩:=w4_D hq hf x;simp_rw[g,mul_div_cancel_right₀ _ hq.ne',div_pow,<-sum_div]
  at o D;have B k:-3<z k/\z k<3:=(by
 have:=single_le_sum (fun k _=>tv<|z k)<|mem_univ k;have:=m5 hq (a:=8-∑k,z k^2) (by
 push_cast;linarith[D▸j2 (x:=x-_)]);constructor<;>nlinarith);by_cases(a-b)%2=0
 · have E{k}(h:z k≠0):(z k:ℝ)=2*sgn (s k):=by
    rcases(by have:=B k;have:=w k;omega:z k=2\/z k=-2)with e|e<;>simp[s,e,sgn]
   have y:z i≠0:=fun e=>nz (by simp[g,e]);by_cases p:∃j≠i,z j≠0;
    (· obtain⟨j,l,e⟩:=p;have m:=dM.2 ⟨s i,s j,j,i,l,rfl⟩;exact .inr<|.inl<|(pL (x:=x)<|le_antisymm (by
      rw[lZ,q7 hf,dNm m,pY,je,nJ,nJ,g,g,E y,E e];nlinarith[qA (s i),qA (s j)]) j2).symm▸kb _ m);rw[Fintype.sum_eq_single i (by aesop),E y]at o;exact .inl ⟨_,by
    simpa using o,by simp only[lZ,k9,nJ,hf,if_true,g,E y];nlinarith[qA (s i)]⟩
 have Z k:(z k:ℝ)=sgn (s k):=by
  rcases(by have:=B k;have:=w k;omega:z k=1\/z k=-1)with e|e<;>simp[s,e,sgn]
 simp_rw[Z,(qA _).2.1]at o D;exact .inr<|.inr ⟨s,o,by norm_num at D;simpa[q5]using D,fun k=>by
  linarith[Z k▸g k]⟩
lemma pR {r n} {S:RSys r} {q:ℝ} (hq:0<q) (hn:2≤n) {f:Fin n->Euc r} (hf: pD q f) (sb:(dR n).image (w4_e f)⊆S.R) {u} (un : ⟪u,u⟫ = q) (uo:∀ i,⟪u,f i⟫ = 0) {i b}
 (hu:sgn b•f i+u∈S.R):let g (k:Fin (n+1)):=if h:k.1<n then f ⟨k.1,h⟩else u;pD q
 g/\(dR (n+1)).image (w4_e g)⊆S.R:=by
 have T{a c d}(h:a≠c)(m:sgn d•f a+u∈S.R) e:sgn e•f c+u∈S.R:=(by
 convert w4_f hq (nU sb e (!d) h) m (by rw[<-pY,q7 hf,dNm (dM.2 ⟨_,_,_,_,h,rfl⟩),rX]) (by simp only[ke,je,k9,nJ,hf,uo,h,if_true,if_false,<-n'];nlinarith[qA d])using 1;simp[<-n'];abel);have U x y c:sgn y•f c+sgn x•u∈S.R:=(by
 have:=l8 ((if h:i=c then T (lw hn) (T (lw hn).symm (h▸hu) b)else T h hu)<|x==y) x;cases x
  <;>cases y<;>simpa[sgn]);exact⟨fun a c=>by
 dsimp;split_ifs<;>simp only[hf,un,uo,li u]<;>simp[hq.ne,hq.ne']<;>omega,lV.2 fun _ d=>by
 obtain⟨_,_,_,_,h,rfl⟩:=dM.1 d;rw[pY];split_ifs;exacts[nU sb _ _ (by simpa[Fin.ext_iff]using h
  ),U ..,rY (sgn _•u) _▸U ..,by omega]⟩
lemma po {r n} {S:RSys r} {q:ℝ} (hq:0<q) (hn:2≤n) (f:Fin n->Euc r) (hf: pD q f) (h0:f ⟨1,by omega⟩-f ⟨0,by omega⟩∈S.R) (h1:f ⟨1,by omega⟩+f ⟨0,by omega⟩ ∈S.R) (hc:∀ k (h:k+1<n),1≤k->f ⟨k+1,h⟩-f ⟨k,by omega⟩∈S.R):(dR n).image (w4_e f)⊆S.R:=Nat.le_induction (fun _ _ a b _=>lV.2 fun _ d=>by
 obtain⟨x,y,i,j,_,rfl⟩:=dM.1 d;have:=S.neg _ a;have:=S.neg _ b;fin_cases i,j,x,y<;>simp_all[pY,sgn,sub_eq_add_neg,rY]) (fun m l I f hf a b c=>by
  have o:pD q (f ·.castSucc):=(by simp[pD,hf]);convert(pR hq l o (I _ o a b fun _ _=>c _ _) (if_pos rfl▸hf ..) (fun i=>if_neg i.castSucc_ne_last.symm▸hf ..) (i:=⟨m-1,by omega⟩) (b:=false)<|by simpa[sgn,sub_eq_neg_add,Fin.last,show m-1+1=m by omega]using c (m-1) (by omega) (by omega)).2
   ;split_ifs;exacts[rfl,congr_arg f (by ext;dsimp;omega)]) n hn f hf h0 h1 hc
def pA {r} (S:RSys r) (q:ℝ) (l:ℕ):=oL (S.R:Set (Euc r))=l/\oE l S.R.card
/\ ((∃ e:Fin (l+1)->Euc r,qZ q e/\S.R=(aR (l+1)).image (w4_e e))\/(4≤l/\∃ e:Fin l
->Euc r,pD q e/\S.R=(dR l).image (w4_e e))\/l=6/\S.R.card=72\/l=7/\S.R.card=126\/
l=8/\S.R.card=240)
lemma w4_X {r} {S:RSys r} (ir:S.Irred) {q:ℝ} (hq:0<q) (hN:∀ a∈S.R,⟪a,a⟫ = 2 * q) (ex:∃ n,4≤n/\∃ f:Fin n->Euc r,pD q f/\(dR n).image (w4_e f)⊆S.R):∃ l,pA S
 q l:=by classical
 have F{a b}(u:a∈S.R) v:=w4_f hq v u<|hN b v;have d:=hq.ne';let⟨n,⟨l,f,I,B⟩,M⟩:=rc ex fun _ ⟨_,_,o,_⟩=>(qy hq o).2;let D:=(dR n).image<|w4_e f;have C:#D=_:=(j3 _ fun x y e=>pL<|by
 simpa[d,map_sub,e]using q7 I (x-y) (x-y)).trans<|dCd n;have N{g:Fin n->_}(o:pD q g) s {u} p k {i b} h:=(M (n+1) ⟨by omega,_,pR hq (by omega) o s (u:=u) p k (i:=i) (b:=b) h⟩).not_gt
  n.lt_succ_self;have O:=me (A:=S.R) (by omega) B;by_cases E:D=S.R
 · exact⟨n,by
    rw[oL,Submodule.span_eq_span (E▸lV.2 fun _ _=>l9 (nW (s:=Set.range f) ⟨·,rfl⟩) _) (Set.range_subset_iff.2 O)];exact(qy hq I).1,by simp_all[oE,rW];omega,.inr<|.inl ⟨l,f,I,E.symm⟩⟩
 rcases n with _|m;· omega
 have H{x i}(R:x∈S.R)(K:x∉D)(z:⟪x,f i⟫≠0):∃s w,x=q5 f s+w/\(∀k,⟪w,f k⟫=0)/\4*⟪w,w⟫=↑(7-(m:ℤ))*q:=by
  rcases qV hq (by omega) I B R (hN x R).le z with⟨_,p,_⟩|c|⟨s,p,_,_⟩
  exacts[(N I B (by linarith[hN x R]) p<|add_sub_cancel _ x▸R).elim,(K c).elim,⟨s,_,by abel,p,by
   push_cast at *;linarith[hN x R]⟩]
 let⟨_,a,_,y,z⟩:=w4_c ir B (card_pos.1 (by rw[C];simp;omega)) E;rw[mem_sdiff]at y;obtain⟨t,u,rfl,J,U⟩:=H y.1 y.2 (not_forall.1 fun h=>let⟨_,_,e⟩:=mN.1 a;z<|e▸w4_0 h _).choose_spec;let v(s:_->_):=#
  {i|s i≠t i};have V s:v (!s ·)+v s=m+1:=(by
 simpa[v]using card_filter_add_card_filter_not (s:=univ) fun i=>s i=t i);have P{s}(h:v s%2=0):q5 f
  s+u∈S.R:=(by
 have p:∀k A,#A=2*k->q5 f (fun i=>(i∈A)!=t i)+u∈S.R:=Nat.rec (by simp +contextual[y.1]) fun _ K A
  h=>(by
 obtain⟨i,p,j,g,e⟩:=one_lt_card.1 (by omega:1<#A);convert F (K ((A.erase j).erase i) (by
 simp_all;omega)) (nU B (!t j) (!t i) e) (by
 simp[p,g,e,ke,je,nJ,j4 I,J,<-n'];nlinarith[qA (t i),qA (t j)])using 1;rw[add_right_comm,add_left_inj,<-sub_eq_iff_eq_add',q5,q5,<-sN,Fintype.sum_eq_add i j e fun _ h=>by simp[h.1,h.2]];simp[p,g,e,e.symm,<-n',neg_div];module);convert p (v s/2) {i|s i≠t i} (by change v s=_;omega)using 3;ext i;cases z:t i<;>cases w:s i<;>simp[z,w]);have p s:⟪q5
  f s,u⟫=0:=li u _▸kD J _;have W{s w x}(k:∀i,⟪w,f i⟫=0):⟪q5 f s+w,q5 f x+u⟫=(↑(m+1)-2*#{i| s i≠x i})/4*q+⟪w,u⟫:=by simp[ke,je,kK I,p,kD k]
 have X{w s}(g:v s%2=m%2)(R:q5 f s+w∈S.R)(o:∀i,⟪w,f i⟫=0)(wn:4*⟪w,w⟫=↑(7-(m:ℤ))*q)(e:⟪w+u,w+u⟫=q)
  :=by
  let c i:=if i=0 then s i else !s i
  exact N I B e (by simp[ke,o,J]) (i:=0) (b:=s 0) (by
   convert F R (P (s:=c) (by
    have H:=V s;simp only[v,lR,lf]at H g⊢;cases z:s 0<;>cases z':t 0<;>simp[c,z,z',Fin.succ_ne_zero]at H g⊢<;>omega)) (by
    rw[W o,show#{i|s i≠c i}=m by simp[c,lR,lf]];push_cast at U wn⊢;linarith[kP w u▸e]
     )using 1;simp[c,q5,lf,<-n',neg_div];module)
 rcases(by have:=m5 hq (by linarith[j2 (x:=u)]);omega:m=6\/m=3\/m=7\/m=4\/m=5)with rfl|rfl|h
  <;>push_cast at U
 · exact(X (by simp[v]) y.1 J (by push_cast;exact U) (by rw[kP];linarith)).elim
 · let g(i:Fin 4):=q5 f fun j=>((j.1==0)!=(i.1==j.1))!=t j
   have G:pD q g:=fun i j=>if e:i=j then by
    rw[kK I];simp[e]else by
    rw[kK I,if_neg e,show univ.filter _={i,j} by
    ext k;simp only[mem_filter,mem_univ,tz,mem_insert,mem_singleton,ne_eq,Bool.bne_left_inj,Bool.bne_right_inj,ty (a:=i.1),ty (a:=j.1),beq_eq_beq,Fin.val_inj];by_cases o:k=i<;>simp[o,e],card_pair e];push_cast;ring
   have R b i:sgn b•g i+u∈S.R:=(by
    have:=P (s:=fun j=>((j.1==0)!=(i.1==j.1))!=(b==t j)) (by
    simp only[v,ne_eq,show∀a c:Bool,(a !=(b==c))=c↔(a !=b)=true from fun a c=>by
    cases a<;>cases b<;>cases c<;>simp];rw[lR,Fin.sum_univ_four];fin_cases i<;>cases b<;>simp);cases b<;>simpa[g,sgn,<-kZ,Bool.bne_not]using this);refine(N G (lV.2 fun _ x=>by
    obtain⟨a,b,i,j,e,rfl⟩:=dM.1 x;convert F (R a j) (S.neg _<|R (!b) i) (by
    simp only[inner_neg_right,ke,je,k9,nJ,G,e.symm,if_false];simp only[g,p,kD J];linarith)using 1;simp[pY,<-n']) (by linarith) (fun _=>kD J _)<|R true 0).elim
 let Q:=(univ.filter (v ·%2=0)).image (q5 f ·+u);let G:=if m=5 then insert (2•u) Q else Q;have mG{x}:x∈G↔x∈Q\/m=5/\x=2•u:=by
  dsimp[G];split_ifs with w<;>simp only[w,mem_insert,tz,false_and,false_or,or_comm]
 have c:#Q=2^m:=by
  rw[j3 _ fun _ _ e=>rV fun i=>sEq (by simpa[ke,j4 I,J,d]using congr_arg (⟪·,f i⟫) e),lR,<-(Fin.consEquiv _).sum_comp,Fintype.sum_prod_type_right,sum_const_nat fun _ _=>(by
   simp only[Fin.consEquiv_apply,v,lR,lf,Fin.cons_zero,Fin.cons_succ,Fintype.sum_bool];cases t
    0<;>simp<;>split_ifs<;>omega:_=1)];simp
 have oD{x}(o:x∈D):⟪x,u⟫=0:=let⟨_,_,e⟩:=mN.1 o;e▸w4_0 J _
 have Z{w'}(R:w'∈S.R)(c:w'∉D)(n:¬(⟪w',u⟫=0/\∀j,⟪w',f j⟫=0)):w'∈G\/ -w'∈G:=(by
 wlog o:⟪w',u⟫<=0 generalizing w';
  (· simpa[or_comm]using this (S.neg _ R) (fun e=>by have:=oD e;rw[kf]at this;linarith) (fun e=>by have:=e.1;rw[kf]at this;linarith) (by rw[kf];linarith));refine .inr ?_;let⟨i,b⟩:=S.cry _ y.1 w' R;rw[hN _ y.1]at b;have:(4:ℝ)<=m:=mod_cast(by omega:4<=m);by_cases e:∃j,⟪w',f j⟫≠0;(· obtain⟨s,w,rfl,x,wn⟩:=H R c e.choose_spec;rw[W x]at b;let a:=2*i+v s+3-m;have L:⟪w+u,w+u⟫=a*q:=(by rw[kP];push_cast[a,v]at *;linarith);have:0<=a/\a<2:=⟨m5 hq<|L▸j2,by exact_mod_cast(show(a:ℝ)<2 by rw[ke,p]at o;push_cast at wn;nlinarith[kP w u▸L])⟩;have:a=0:=bc fun _=>(X (by omega) R x wn (by simpa[show a=1 by omega]using L)).elim;exact mG.2 (.inl (mN.2 ⟨(!s ·),by
    simp;have:=V s;omega,by rw[eq_neg_of_add_eq_zero_left (by simpa[this]using L:w+u=0),kZ];abel⟩)));simp only[not_exists,not_not]at e;rw[je,kD e]at b;have L:⟪w'+2•u,w'+2•u⟫=↑(9-(m:ℤ)+4 *i)*q:=(by simp only[two_smul,ke,je,li w',hN w' R];push_cast;linarith);obtain⟨rfl,rfl|rfl⟩:i=-1/\(m=4\/m=5):=(by
 have:=m5 hq<|L▸j2;have:i<0:=mod_cast(by nlinarith[o.lt_of_ne fun e'=>n ⟨e',e⟩]:(i:ℝ)<0);omega
  );(· exact(X (s:=t) (w:=w'+u) (by simp[v]) (add_left_comm w' _ u▸F R y.1 (by
    rw[je,kD e];norm_num at b;linarith)) (by simp[ke,J,e]) (by
    rw[kP,hN w' R];norm_num at U b⊢;linarith) (by norm_num at L;simpa[two_smul,rZ]using L)).elim);exact mG.2<|.inr ⟨rfl,neg_eq_of_add_eq_zero_right (by norm_num at L;simpa using L)⟩)
 have Y:(↑(D∪(G∪G.image (-·))):Set (Euc r))⊆nG (insert u<|Set.range f):=by
  have u1:=nW (s:=insert u<|Set.range f)<|.inl rfl;have f1:=l9 fun i=>nW (s:=insert u<|Set.range f)<|.inr ⟨i,rfl⟩;rintro _ o;simp only[mem_coe,mem_union,mN,mG,Q,D]at o;rcases o with
   ⟨_,_,rfl⟩|(⟨_,_,rfl⟩|⟨_,rfl⟩)|⟨_,⟨_,_,rfl⟩|⟨_,rfl⟩,rfl⟩<;>simp only[SetLike.mem_coe,neg_mem_iff];exacts[f1 _,add_mem (f1 _) u1,nsmul_mem u1 2,add_mem (f1 _) u1,nsmul_mem u1 2]
 have gR:G⊆S.R:=fun _ o=>by
  rcases mG.1 o with o|⟨rfl,rfl⟩;· obtain⟨_,q,rfl⟩:=mN.1 o;exact P (mem_filter.1 q).2
  convert F y.1 (P (s:=(!t ·))<|by simp[v]) (by
   rw[W J,show#{i|t i≠!t i}=6 by simp];norm_num at U⊢;linarith)using 1;rw[kZ,two_smul];abel
 have R:D∪(G∪G.image (-·))=S.R:=bc fun e=>(by
 let⟨a,aK,x,xR,nz⟩:=w4_c ir (union_subset B<|union_subset gR<|image_subset_iff.2 fun _ o=>S.neg _<|gR o) ⟨_,mem_union.2<|.inl a⟩ e;simp only[mem_sdiff,mem_union,not_or]at xR;exact(Z xR.1 xR.2.1 fun n=>nz<|li a x▸ns.1 (Y aK) (innerSL ℝ x).ker (by rintro _ (rfl|⟨_,rfl⟩);exacts[n.1,n.2 _])).elim xR.2.2.1 fun o=>xR.2.2.2<|mN.2 ⟨_,o,sw x⟩);have s:oL (S.R:Set (Euc r))=oL (insert u<|Set.range f):=(by rw[oL,Submodule.span_eq_span (R▸Y) (Set.insert_subset (add_sub_cancel_left _ u▸sub_mem (nW y.1) (l9 O _))<|Set.range_subset_iff.2 O)]);have dj{A B: Finset (Euc r)} o:=card_union_of_disjoint (s:=A) (t:=B)<|disjoint_left.2 o;rcases h with rfl|h
 · have e:u=0:=(by simpa[d]using U);have:#S.R=240:=(by
    rw[<-R,show G=Q from if_neg (by norm_num1),union_eq_left.2 (image_subset_iff.2 fun _ b=>by
    obtain⟨s,o,rfl⟩:=mN.1 b;exact mN.2 ⟨(!s ·),mem_filter.2 ⟨mem_univ _,by
    have:=V s;have:=(mem_filter.1 o).2;omega⟩,by simp[e,kZ]⟩),dj (lV.2 fun _ o b=>by
    obtain⟨s,_,n⟩:=mN.1 b;obtain⟨a,_,_,j,i,rfl⟩:=dM.1 o;have:=congr_arg (⟪·,f j⟫) n;simp
     only[pY,e,sj,ke,k9,j4 I,I,i,if_true,if_false,sgn]at this;split_ifs at this<;>linarith),C,c];rfl);exact⟨8,s.trans (by
    rw[e,oL,Submodule.span_insert_zero];exact(qy hq I).1),by simp[oE,this],.inr<|.inr<|.inr
    <|.inr ⟨rfl,this⟩⟩
 have u0:0<⟪u,u⟫:=by rcases h with rfl|rfl<;>norm_num1 at U<;>linarith
 have S'{x}(o:x∈G):0<⟪x,u⟫:=by
  rcases mG.1 o with o|⟨_,rfl⟩;· obtain⟨_,_,rfl⟩:=mN.1 o;simpa[ke,p]using u0
  rw[two_smul,ke];linarith
 have sc:#S.R=#D+(#G+#G):=(by rw[<-R,dj fun _ o b=>(mem_union.1 b).elim (fun b=>by
  linarith[oD o,S' b]) fun b=>by
  obtain⟨_,w,rfl⟩:=mN.1 b;have:=oD o;rw[kf]at this;linarith[S' w],dj fun _ a b=>by
  obtain⟨_,w,rfl⟩:=mN.1 b;have:=S' a;rw[kf]at this;linarith[S' w],j3 _ neg_injective])
 have rk:oL (S.R:Set (Euc r))=m+2:=s.trans (by
  rw[oL,<-Option.range_elim];simpa using finrank_span_eq_card (l' (v:=(Option.elim · u f)) (Option.forall.2 ⟨by rintro rfl;simp at u0,fun i z=>by simpa[show f i=0 from z,hq.ne]using I i i⟩) (by
   rintro(_|i) (_|j) o;exacts[(o rfl).elim,J _,li u _▸J _,(I i j).trans<|if_neg<|o∘congr_arg some])))
 have nq:2•u∉Q:=fun o=>(by
 obtain⟨_,_,e⟩:=mN.1 o;have:=congr_arg (⟪·,u⟫) e;simp only[two_smul,ke,p]at this;linarith);rcases h with rfl|rfl
 · rw[show G=Q from if_neg (by norm_num1),C,c]at sc;exact⟨6,rk,by simp[oE,sc],.inr<|.inr<|.inl ⟨rfl,sc⟩⟩
 rw[show G=_ from if_pos rfl,card_insert_of_notMem nq,C,c]at sc;exact⟨7,rk,by simp[oE,sc],.inr
  <|.inr<|.inr<|.inl ⟨rfl,sc⟩⟩
open Submodule
lemma kp {r} (x y:Euc r) : ⟪y,x⟫ = ⟪x,y⟫:=tp x y
lemma nK {r} (c:ℝ) (x y:Euc r) : ⟪c•x,y⟫ = c * ⟪x,y⟫:=tl ..
lemma nN {r} (c:ℝ) (x y:Euc r) : ⟪x,c•y⟫ = c * ⟪x,y⟫:=inner_smul_right ..
lemma kM {A:Type*} {x y:A} {s:Finset A} (h:x∈s) (e:y=x):y∈s:=e▸h
lemma jU {r} {S:RSys r} {a b} (u:a∈S.R) (v:b∈S.R) {c:ℝ}
    (h:2 * ⟪b,a⟫ = c * ⟪a,a⟫):b-c•a∈S.R:=
 kM (S.rf a u b v) (by rw[w1_2,fC,h,mul_div_cancel_right₀ _ (S.pos u).ne'])
lemma mI {r n} {S:RSys r} (i:S.Irred) {X:Finset (Euc n)} {f:Fin n->Euc r}
    (s:X.image (w4_e f)⊆S.R) (o:(X.image (w4_e f)).Nonempty) (p:X.image (w4_e f)≠S.R):
  ∃ x∈S.R,x∉X.image (w4_e f)/\∃ k,⟪x,f k⟫≠0:=by
 classical
 obtain⟨_,a,x,m,z⟩:=w4_c i s o p;obtain⟨y,_,rfl⟩:=mem_image.1 a
 exact⟨x,(mem_sdiff.1 m).1,(mem_sdiff.1 m).2,bc fun h=>z (w4_0 (fun k=>bc (h ⟨k,·⟩)) y)⟩
lemma lF {r n A} (c:ℝ) (f:Fin n->Euc r) (b:Bool) (i:Fin n):
  (sgn b*c)•f i∈(A∪scR c n).image (w4_e f):=
 mem_image.2 ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ (b,i))),by simp[ql]⟩
lemma ps {r} {S:RSys r} (O:S.Irred) {q:ℝ} (hq:0<q)
    (N:∀ a∈S.R,⟪a,a⟫ = 2*q):∃ l,pA S q l:=by
 classical
 have D {a b} (u:a∈S.R) (v:b∈S.R) (c:⟪a,b⟫=q):a-b∈S.R:=by
  simpa using jU v u (c:=1) (by linarith[N b v])
 let P l (h:Fin l->Euc r):=(∀ i,h i∈S.R)/\∀ i j,⟪h i,h j⟫=(1+if i=j then 1 else 0)*q;let U {l} (h:Fin l->Euc r):=((l:ℝ)+1)⁻¹•∑ k,h k;have nz (l:ℕ):(l:ℝ)+1≠0:=by positivity
 have u {l h} (p:P l h) i:⟪h i,U h⟫=q:=by
  simp[U,nN,inner_sum,p.2,<-sI,sL,inv_mul_cancel_left₀ (nz l)]
 have L {l h} (p:P l h):LinearIndependent ℝ h:=Fintype.linearIndependent_iff.2 fun c z i=>by
  simpa[inner_sub_right,sum_inner,nK,p.2,u p,r3,r2,sL,hq.ne']using
   congr_arg (⟪·,h i-U h⟫) z
 have s1:∃ h,P 1 h:=let⟨a,m⟩:=O.1
  ⟨![a],by simpa,fun i j=>by simpa[Subsingleton.elim i j,one_add_one_eq_two]using N a m⟩
 obtain⟨l,⟨h,p⟩,M⟩:=rc (P:=fun l=>∃ h,P l h) ⟨1,s1⟩ fun _ ⟨_,p⟩=>by
  simpa using(L p).fintype_card_le_finrank
 have hl:=M 1 s1;let b:Fin (l+1)->Euc r:=Fin.cons 0 h;let R:=univ.offDiag.image fun x:Fin (l+1)×_=>b x.2-b x.1;have B {i j} (n:i≠j):b j-b i∈R:=mem_image.2 ⟨(i,j),by simp[n],rfl⟩
 have sb:R⊆S.R:=image_subset_iff.2 fun⟨i,j⟩ m=>by
  have n:=(mem_offDiag.1 m).2.2;cases i using Fin.cases<;>cases j using Fin.cases<;>simp only[b,Fin.cons_zero,Fin.cons_succ,su,sv];exacts[(n rfl).elim,p.1 _,S.neg _ (p.1 _),D (p.1 _) (p.1 _) (by simp[p.2,Fin.succ_inj.not.1 n.symm])]
 if Q:R=S.R then
  let e i:=b i-U h;have g k:b k∈span ℝ (Set.range h):=Fin.cases (zero_mem _) (subset_span ⟨·,rfl⟩) k
  have A:qZ q e:=⟨by simp[e,b,U,Fin.sum_univ_succ,<-Nat.cast_smul_eq_nsmul ℝ,sZ,sF (nz l)],fun i j=>by
   have t:⟪U h,U h⟫=l*((l:ℝ)+1)⁻¹ * q:=by
    simp only[U,nK,sum_inner,u p,sum_const,card_univ,tH,nsmul_eq_mul];ring
   simp only[e,inner_sub_left,inner_sub_right,t,Nat.cast_succ];cases i using Fin.cases<;>cases j using Fin.cases<;>simp only[b,Fin.cons_zero,Fin.cons_succ,inner_zero_left,inner_zero_right,u p,kp (h _) (U h),p.2,Fin.succ_ne_zero,(Fin.succ_ne_zero _).symm,Fin.succ_inj,if_true,if_false]<;>(field_simp;ring)⟩
  have F {i j c d} (n:i≠j) (w:b j-b i=b d-b c):d=j:=bc fun v=>by
   have:=congr_arg (⟪·,e j⟫) (show e j-e i=e d-e c by simp[e,w])
   simp only[inner_sub_left,A.2,if_true,if_neg n,if_neg v]at this;split_ifs at this<;>nlinarith
  exact⟨l,by rw[oL,show span ℝ (S.R:Set (Euc r))=_ from le_antisymm (span_le.2 fun _ x=>let⟨_,_,w⟩:=mem_image.1 (Q▸x);w▸sub_mem (g _) (g _)) (span_le.2 (Set.range_subset_iff.2 (subset_span<|p.1 ·))),finrank_span_eq_card (L p),tH],⟨hl,.inl<|by
    rw[<-Q,r_3 fun⟨i,j⟩ m _ _ w=>let n:=(mem_offDiag.1 m).2.2
     Prod.ext (F n.symm (by rw[<-neg_sub,w,neg_sub])).symm (F n w).symm,offDiag_card,card_univ,tH];exact Nat.sub_eq_of_eq_add (by ring)⟩,
   .inl ⟨e,A,by ext;simp[<-Q,R,aR,pY,sgn,e]⟩⟩
 else
 obtain⟨_,a,x,m,hk⟩:=w4_c O sb ⟨_,B (Fin.succ_ne_zero ⟨0,hl⟩)⟩ Q;obtain⟨xr,nx⟩:=mem_sdiff.1 m
 obtain⟨i,z⟩:∃ i,⟪x,h i⟫≠0:=bc fun w=>hk (by obtain⟨_,_,rfl⟩:=mem_image.1 a;simp[inner_sub_left,show ∀ k,⟪b k,x⟫=0 from Fin.cases (by simp[b]) fun j=>kp x _▸bc (w ⟨j,·⟩)])
 have C {c d} (n:c≠d):⟪x,b d-b c⟫∈({-q,0,q}:Set ℝ):=by
  obtain⟨_,rfl|rfl|rfl,v⟩:=iq S N (sb (B n)) xr (nx<| · ▸ B n)
   (fun k=>nx (kM (B n.symm) (by rw[k];module)))<;>simp[v]
 let g:=if⟪x,h i⟫=q then x else -x;have G:g∈S.R:=by dsimp[g];split_ifs;exacts[xr,S.neg x xr]
 have E {c d} (n:c≠d):⟪g,b d-b c⟫∈({-q,0,q}:Set ℝ):=by
  rcases C n with v|v|v<;>dsimp[g]<;>split_ifs<;>simp_all
 have g0:⟪g,h i⟫=q:=by
  rcases C (Fin.succ_ne_zero i).symm with v|v|v<;>simp[b]at v
  exacts[by simp[g,v,if_neg (show -q≠q by linarith)],(z v).elim,by simp[g,v]]
 let I:=univ.filter (⟪g,h ·⟫=q);have J j:⟪g,h j⟫=if j∈I then q else 0:=by
  rcases E (Fin.succ_ne_zero j).symm with d|d|d<;>simp only[b,Fin.cons_succ,Fin.cons_zero,su,I,mem_filter,mem_univ,tz]at d⊢
  · rcases E (Fin.succ_inj.not.2 fun k:j=i=>by linarith[k▸d])with v|v|v<;>simp[b,inner_sub_right,g0,d]at v<;>linarith
  exacts[by rw[d,if_neg (by linarith)],by rw[d,if_pos rfl]]
 have W {v} (y:v∈S.R) (s:∀ j,⟪v,h j⟫=q):False:=((M (l+1) ⟨Fin.snoc h v,Fin.lastCases (by simpa) (by simpa using p.1 ·),fun c d=>by cases c using Fin.lastCases<;>cases d using Fin.lastCases<;>simp only[Fin.snoc_last,Fin.snoc_castSucc,N v y,s,kp v,p.2,Fin.castSucc_inj,Fin.castSucc_ne_last,(Fin.castSucc_ne_last _).symm,if_true,if_false]<;>ring⟩).not_gt (lt_add_one l)).elim
 if c : #I=1 then
  obtain⟨o,v⟩:=card_eq_one.1 c;simp only[v,mem_singleton]at J;exact(W (D (p.1 o) G (by rw[kp,J,if_pos rfl])) fun j=>by simp[inner_sub_left,p.2,J,ty];split_ifs<;>ring).elim
 else if v:∀ o,o∈I then exact(W G fun j=>by simp[J,v j]).elim else
 obtain⟨a,ia,d,id,ad⟩:=one_lt_card.1 (lt_of_le_of_ne (card_pos.2 ⟨i,by simp[I,g0]⟩) (Ne.symm c))
 obtain⟨o,ho⟩:∃ o,o∉I:=bc fun w=>v fun j=>bc (w ⟨j,·⟩);let s:=h a+h d-h o
 have ao:a≠o:=(ho<| · ▸ ia);have od:d≠o:=(ho<| · ▸ id)
 let f:=(2⁻¹:ℝ)•![h a-h d+h o,h a-h d-h o,s,s-g-g]
 have F:pD q f:=fun c k=>by fin_cases c<;>fin_cases k<;>dsimp[f,s]<;>simp only[inner_add_left,r_6,inner_sub_left,inner_sub_right,nK,nN,p.2,kp g (h _),J,ia,id,ho,N g G,if_true,ad,ad.symm,ao,ao.symm,od,od.symm,if_false]<;>ring
 exact w4_X O hq N ⟨4,tU,f,F,po hq (by omega) f F (kM (S.neg _ (p.1 o)) (by ext;simp[f,s];ring)) (kM (D (p.1 a) (p.1 d) (by simp[p.2,ad])) (by ext;simp[f,s];ring)) fun k _ _=>by rcases(show k=1\/k=2 by omega)with rfl|rfl<;>[exact kM (p.1 d) (by ext;simp[f,s];ring);exact kM (S.neg g G) (by ext;simp[f,s];ring)]⟩
lemma kE {r k m} (K:7≤k) (hm:2≤m) {S:RSys r} (O:S.Irred) (t:Bool) {q:ℝ}
    (hq:0<q):
  let c:ℝ :=if t then 2 else 1;let J n (f:Fin n->Euc r):=(dR n∪scR c n).image (w4_e f);let M n (f:Fin n->Euc r):=pD q f/\(∀ i,c•f i∈S.R)/\(dR n).image (w4_e f)⊆S.R
  (∃ f,M m f)->S.Good k\/∃ n,m<=n/\∃ e,M n e/\J n e⊆S.R/\(∀ g,¬M (n+1) g)/\(∀{y i},y∈S.R->⟪y,y⟫=q\/⟪y,y⟫=2*q->y∉J n e->⟪y,e i⟫≠0->⟪y,y⟫=q/\∃ p,let u:=y-q5 e p
    (∀ a,⟪u,e a⟫=0)/\4*⟪u,u⟫=(4-(n:ℝ))*q/\∀ a,2*⟪y,e a⟫=sgn (p a)*q)/\
   ∃ x∈S.R,x∉J n e/\∃ i,⟪x,e i⟫≠0:=by
 classical
 intro c J M sd;obtain⟨n,⟨hn,e,he,u,v⟩,mx⟩:=rc (P:=fun n=>m<=n/\∃ e,M n e) ⟨m,tU,sd⟩
  fun _ ⟨_,_,o,_⟩=>(qy hq o).2;have n2:2<=n:=by omega
 have se:J n e⊆S.R:=image_subset_iff.2 fun _ w=>(mem_union.1 w).elim (v<|mem_image_of_mem _ ·)
  fun z=>by obtain⟨⟨b,i⟩,_,rfl⟩:=mem_image.1 z;simpa[ql,mul_smul]using l8 (u i) b
 if Q:J n e=S.R then exact .inl (n3 hq e (R₀:=clR (if t then 3 else 2) n) (by cases t<;>exact Q.symm) (fun _ h=>iX h K) (.inl ⟨n2,he,by cases t<;>exact subset_union_left⟩))
 else
 have nm g h:=(mx (n+1) ⟨by omega,g,h⟩).not_gt (lt_add_one n);refine .inr ⟨n,hn,e,⟨he,u,v⟩,se,nm,fun{y i} yr yn ny hi=> ?_,mI O se ⟨_,lF c e true ⟨0,by omega⟩⟩ Q⟩
 rcases qV hq n2 he v yr (by rcases yn with h|h<;>linarith) hi with ⟨b,wo,wn⟩|d|⟨s,wo,wn,sp⟩
 · refine yn.elim (fun yn=> ?_) fun yn=> ?_
   · have z:=pL (by linarith:⟪y-sgn b•e i,_⟫=0);cases t
     · exact(ny (by simpa[J,c,<-z]using lF (A:=dR n) 1 e b i)).elim
     linarith[S.red y yr 2 two_pos (by simpa[c,z,smul_comm (2:ℝ)]using l8 (u i) b)]
   obtain⟨g,hg⟩:=pR hq n2 he v (by linarith) wo (by simpa using yr:sgn b•e i+_∈S.R)
   refine(nm _ ⟨g,fun _=> ?_,hg⟩).elim;split_ifs;· exact u _
   have o:=wo i;rw[inner_sub_left,nK,he,if_pos rfl]at o
   exact kM (S.neg _ (jU yr (l8 (u i) b) (c:=c) (by
    rw[yn,nK,nK,kp y];linear_combination 2*c*(sgn b*o+q*(qA b).1)))) (by module)
 · exact(ny (image_subset_image subset_union_left d)).elim
 · refine yn.elim (⟨·,s,wo,by linarith,sp⟩) fun yn=> ?_
   cases t<;>[obtain⟨z,w⟩:=S.cry y yr _ (u i);obtain⟨z,w⟩:=S.cry _ (u i) y yr]<;>(dsimp[c]at w;simp only[nK,nN,yn,he,if_true,kp y]at w;have:(2*z:ℝ)=sgn (s i):=(by nlinarith[sp i]);exact absurd (by cases h:s i<;>simp[h,sgn]at this⊢<;>exact_mod_cast this:2*z=ite (s i) 1 (-1)) (by split_ifs<;>omega))
lemma w4_B {r k} (K:k=7\/13≤k) {S:RSys r} (O:S.Irred) {q:ℝ} (hq:0<q)
    (N:∀ a∈S.R,⟪a,a⟫ = q\/⟪a,a⟫ = 2*q) (h1:∃ a∈S.R,⟪a,a⟫ = q)
    (h2:∃ a∈S.R,⟪a,a⟫ = 2*q):S.Good k:=by
 classical
 have q2:=half_pos hq;obtain⟨t,ht,a,ha,z⟩:=w4_c O (filter_subset _ S.R)
  (let⟨x,m⟩:=h1;⟨x,mem_filter.2 m⟩) fun w=>let⟨_,u,v⟩:=h2;by linarith[(mem_filter.1 (w▸u)).2]
 obtain⟨rt,mt⟩:=mem_filter.1 ht;obtain⟨ar,na⟩:=mem_sdiff.1 ha
 have an:=(N a ar).resolve_left (na<|mem_filter.2 ⟨ar,·⟩)
 obtain⟨s,sr,sn,sa⟩:∃ s∈S.R,⟪s,s⟫=q/\⟪s,a⟫ = -q:=by
  rcases qt rt ar (by linarith) z with⟨_,_,d,rfl|e|e⟩;exacts[by push_cast at d;linarith,⟨-t,S.neg t rt,by simpa using mt,by rw[inner_neg_left];linarith⟩,⟨t,rt,mt,by linarith⟩]
 have o2:pD (q/2) ![(2⁻¹:ℝ)•a,s+(2⁻¹:ℝ)•a]:=fun i j=>by fin_cases i<;>fin_cases j<;>dsimp<;>simp only[inner_add_left,r_6,nK,nN,sn,an,sa,kp s a]<;>ring
 refine(kE (by omega) tU O true q2 ⟨_,o2,Fin.forall_fin_two.2 ⟨by simpa using ar,kM (jU sr ar (c:= -2) (by linarith[kp s a])) (by dsimp;module)⟩,po q2 tU _ o2 (by simpa using sr) (kM (w4_f hq ar sr an sa) (by dsimp;module)) (by omega)⟩).elim id
  fun⟨n,hn,h,⟨hh,uh,dh⟩,_,_,xC,y,yr,ny,i,hi⟩=> ?_
 have yn:=(N y yr).resolve_left fun w=>by linarith[(xC yr (.inr (by linarith)) ny hi).1]
 have I k (z:⟪y,h k⟫≠0):∃ c,2*(sgn c*⟪y,h k⟫) = -q:=by
  obtain⟨l,e⟩:=S.cry _ (uh k) y yr;rw[if_pos rfl,nK,nN,nN,hh,if_pos rfl]at e
  have V c:(l:ℝ)*sgn c<2:=by
   have:=real_inner_self_pos.2 (sub_ne_zero.2 fun w:y=_=>ny (w▸lF 2 h c k));simp only[inner_sub_left,inner_sub_right,nK,nN,yn,hh,if_true,kp y (h k)]at this
   nlinarith[(qA c).1,congr_arg (sgn c * ·) e]
  have:l<2:=by exact_mod_cast(by simpa[sgn]using V true:(l:ℝ)<2)
  have: -2<l:=by exact_mod_cast(by have:=V false;simp[sgn]at this;linarith:(-2:ℝ)<l)
  rcases(show l = -1\/l=0\/l=1 by omega)with rfl|rfl|rfl<;>push_cast at e
  exacts[⟨true,by dsimp[sgn];linarith⟩,(z (by linarith)).elim,⟨false,by dsimp[sgn];linarith⟩]
 obtain⟨j,ji⟩:∃ j:Fin n,j≠i:=⟨⟨if i.1=0 then 1 else 0,by split_ifs<;>omega⟩,fun e=>by
  have:=congr_arg Fin.val e;dsimp at this;split_ifs at this<;>omega⟩
 obtain⟨c,di⟩:=I i hi;obtain⟨b,dv⟩:=I j fun z=>by
  obtain⟨l,e⟩:=S.cry y yr _ (nU dh c true ji);rw[yn,inner_add_left,nK,nK,kp y,kp y,z]at e;have:(2*l:ℝ) = -1:=by nlinarith
  norm_cast at this;omega
 have P d:=nU dh c d ji;set u:=sgn c•h i;set v:=sgn b•h j
 have o3:pD q ![u-v,u+v,u+v+y]:=fun a d=>by fin_cases a<;>fin_cases d<;>dsimp[u,v]<;>simp only[inner_add_left,r_6,inner_sub_left,inner_sub_right,nK,nN,hh,yn,if_true,ji,ji.symm,if_false,kp y (h i),kp y (h j)]<;>nlinarith[(qA c).1,(qA b).1]
 refine(kE (by omega) (by omega) O false hq ⟨_,o3,fun a=>by
  dsimp;rw[s3];fin_cases a;exacts[by simpa[u,v,<-n',sub_eq_add_neg]using P (!b),P b,w4_f hq yr (P b) yn (by rw[inner_add_left,nK,nK,kp y,kp y];linarith)],po hq (by omega) _ o3 (kM (l8 (uh j) b) (by dsimp[v];module))
   (kM (l8 (uh i) c) (by dsimp[u];module)) fun a _ _=>by
    rcases(show a=1 by omega)with rfl;simpa using yr⟩).elim id
  fun⟨m,hm,e,⟨he,es,sd⟩,se,nm,xB,x,xR,nx,_,h0⟩=> ?_
 obtain⟨xn,s0,uo,un,sp⟩:=xB xR (N x xR) nx h0;set w:=x-q5 e s0;change 4*⟪w,w⟫=_ at un;let F (A:Finset _) a:=if a∈A then !s0 a else s0 a;have xE:x=q5 e s0+w:=by simp[w]
 have fl:∀ A,q5 e (F A)+w∈S.R:=Finset.induction (by simpa[F,<-xE]using xR) fun a A na ih=>kM (jU (by simpa using es a) ih (c:=sgn (s0 a)) (by simp only[inner_add_left,j4 he,uo,he,if_true,F,if_neg na];ring)) (eq_of_sub_eq_zero (by
    rw[<-sub_add,add_sub_add_right_eq_sub,q5,q5,<-sN,sS a (fun _ _ n=>by simp[F,n]) (by simp)]
    simp only[F,mem_insert_self,if_true,if_neg na,<-n',neg_div,s6];module))
 have:m<=4:=by exact_mod_cast(show(m:ℝ)<=4 by nlinarith[real_inner_self_nonneg (x:=w)])
 rcases(show m=3\/m=4 by omega)with rfl|rfl
 · rw[Nat.cast_ofNat]at un;obtain⟨g,hg⟩:=pR hq (by omega) he sd (u:=(2:ℝ)•w)
    (by rw[nK,nN];linarith) (fun a=>by simp[nK,uo]) (i:=2) (b:=s0 2)
    (kM (S.neg _ (jU xR (nU sd (s0 1) (s0 0) (i:=0) (j:=1) (by omega)) (c:=2) (by
     rw[xn,inner_add_left,nK,nK,kp x,kp x]
     linear_combination sgn (s0 1)*sp 1+sgn (s0 0)*sp 0+q*((qA (s0 1)).1+(qA (s0 0)).1)))) (by simp[xE,q5,Fin.sum_univ_three];module))
   refine(nm _ ⟨g,fun _=> ?_,hg⟩).elim;dsimp;rw[s3];split_ifs;· simpa using es _
   exact kM (w4_f q2 xR (by simpa[F,kZ]using fl univ) (by linarith) (by
    simp only[xE,inner_add_left,r_6,inner_neg_left,inner_neg_right,kp w,kD uo]at xn⊢;linarith)) (by simp[xE];module)
 have fu {z}:z∈f4R<->z∈dR 4∪scR 1 4\/∃ p:Fin 4->Bool,z=xi fun a=>sgn (p a)/2:=by
  simp[f4R,f4S,ty,or_assoc]
 rw[inner_self_eq_zero.1 (by rw[Nat.cast_ofNat]at un;linarith:⟪w,w⟫=0)]at fl
 have fs:f4R.image (w4_e e)⊆S.R:=image_subset_iff.2 fun _ d=>(fu.1 d).elim
  (se<|mem_image_of_mem _ ·) fun⟨p,c⟩=>c▸kM (by simpa using fl (univ.filter fun a=>p a≠s0 a))
   (congr_arg (q5 e) (rV fun a=>by
    simp only[F,mem_filter,mem_univ,tz];cases p a<;>cases s0 a<;>simp))
 refine n3 hq e (bc fun f=> ?_) (fun _ h=>i9 h K) (.inl ⟨by omega,he,subset_union_left⟩)
 obtain⟨z,ur,nu,_,ha⟩:=mI O fs ⟨_,mem_image_of_mem _ (fu.2 (.inr ⟨s0,rfl⟩))⟩ (ne_comm.1 f)
 obtain⟨_,p,_,wn,_⟩:=xB ur (N z ur) (nu<|image_subset_image (fun _=>fu.2∘.inl) ·) ha
 exact nu (pL (y:=q5 e p) (by dsimp at wn;linarith)▸mem_image_of_mem _ (fu.2 (.inr ⟨p,rfl⟩)))
lemma w4_l {r} {S:RSys r} {q:ℝ} (u:0<q) (N:∀ a∈S.R,⟪a,a⟫ = 2*q):
  ∃ L:List (ℕ×ℕ),(∀ x∈L,oE x.1 x.2)/\(L.map Prod.fst).sum<=oL (S.R:Set (Euc r))/\(L.map Prod.snd).sum = #S.R:=by
 classical
 induction h : #S.R using Nat.strong_induction_on generalizing S with|_ _ ih=>refine S.R.eq_empty_or_nonempty.elim (fun e=>⟨[],by simp,by simp,by simp[<-h,e]⟩) fun o=>let⟨A,c,_,i⟩:=p4 S (X:=S.R) (by simpa);let⟨l,K,k,_⟩:=ps i u (N · <|c.1 ·)
  have:=card_sdiff_add_card_eq_card c.1;have:0 < #A:=i.1.card_pos
  let⟨L,m,d,f⟩:=ih #(S.R \ A) (by omega) (S:=S.oSub (ln c)) (N · <|sdiff_subset ·) rfl
  ⟨(l,#A) :: L,List.forall_mem_cons.2 ⟨k,m⟩,by
   let B:Set (Euc r):=(S.R \ A:Finset _);have g:=finrank_sup_add_finrank_inf_eq (span ℝ (A:Set (Euc r))) (span ℝ B);rw[<-span_union,<-coe_union,union_sdiff_of_subset c.1,(isOrtho_span.2 c.2).disjoint.eq_bot,finrank_bot,sj,show Module.finrank ℝ (span ℝ (A:Set (Euc r)))=l from K]at g
   change _<=Module.finrank ℝ (span ℝ B)at d;simp[oL];omega,by change _ = #(S.R \ A)at f;simp[f];omega⟩
lemma w4_k {r k} (K:k=7\/k=19\/k=22\/61≤k) {S:RSys r} (i:S.Irred):
  S.Good k :=(w4_2 i).elim (fun _ _ _ _ _ p h _=>by have:=qQ S p h.1 h.2.1;omega) fun⟨q,u,a,N⟩=>
 if b:∃ x∈S.R,⟪x,x⟫=2*q then w4_B (by omega) i u N a b else by
  have v:=half_pos u
  have M x (h:x∈S.R):⟪x,x⟫=2*(q/2):=by linarith[(N x h).resolve_right (b ⟨x,h,·⟩)]
  rcases ps i v M with⟨_,R,_,⟨e,o,E⟩|⟨_,e,o,E⟩|E⟩
  · exact n3 v e E (fun _ h=>iX (t:=0) h (by omega)) (.inr ⟨by omega,rfl,o⟩)
  · exact n3 v e E (fun _ h=>iX (t:=1) h (by omega)) (.inl ⟨by omega,o,Subset.rfl⟩)
  exact fun _ _ H _ p h _=>let⟨L,c,d,f⟩:=w4_l (S:=S.slSub M h) v (M · <|h.1 ·)
   (kI E K L c (d.trans (R▸finrank_mono (span_mono (coe_subset.2 h.1)))) (by have:=qQ S p h.1 h.2.1;change _ = #H at f;omega)).elim
end
lemma aV {k:ℕ}
    (hk:k=7\/k=19\/k=22\/61≤k) (P:eX k)
    (ξ:Euc P.x2) (hξ:∀ α∈P.x3,inner ℝ α ξ≠0):
    ∃ z:ℤ,eT P ξ = (z:ℝ)*(fv k:ℝ):=
 fZ (by omega) (fun _=>w4_k hk) ξ hξ
end S3_
namespace S4_
open scoped Matrix Matrix.Norms.Frobenius
abbrev jf :=@mul_assoc
abbrev ls :=@congrArg
abbrev mB :=@Function.Injective
abbrev l0 :=@TopologicalSpace
abbrev nw :=@CompactSpace
abbrev kC {α β} [AddCommMonoid β] {s:Finset α} {f g : α -> β}:=Finset.sum_congr (f:=f) (g:=g) (rfl:s=s)
section
open Finset Polynomial
abbrev nQ {m} (i:Fin m):=univ.erase i
abbrev ld {m} (x:Fin m->ℝ) i :=∏j∈nQ i,(x i-x j)
lemma nb {m} :∀{x:Fin m->ℝ},mB x->∀{a b},a≠b->∏j∈(nQ a).erase b,(x a-x j)=ld x
 a/(x a-x b):=fun{x} h {a b} n=>eq_div_of_mul_eq (sub_ne_zero.mpr (h.ne n)) (rX _ (x a-x b)▸mul_prod_erase _ (x a-x ·) (mem_erase.mpr ⟨n.symm,mem_univ _⟩))
lemma mq {m} :∀(i:Fin m)(f:_->ℝ),f i=0->∑j∈nQ i,f j=∑j,f j:=fun i _ h=>by rw[<-add_sum_erase _ _ (mem_univ i),h,sh]
lemma jD k :Even (2*k):=⟨k,tw k⟩
lemma ku {m d} :∀{x:Fin m->ℝ},mB x->d<m->∀t,∑i,(x i-t)^d/ld x i=if d=m-1 then 1
 else 0:=fun{x} u l t=>by
 let f i:=∏j∈nQ i,(X-C (x j))
 have g i:(f i).natDegree=m-1:=by
  rw[natDegree_prod_of_monic _ _ fun _ _=>monic_X_sub_C _];simp
 have q:=ls (coeff · (m-1)) (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∑i,C ((x i-t)^d/ld x i)*f i-(X-C t)^d) u (fun r=>by
  simp only[f,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_X];rw[sS r (fun _ _ n=>by
   simp[prod_eq_zero (mem_erase.mpr ⟨n.symm,mem_univ _⟩)]) (by simp),div_mul_cancel₀ _ (prod_ne_zero_iff.mpr fun _ q=>sub_ne_zero.mpr (u.ne (mem_erase.mp q).1.symm)),sub_self]) ((tH m).symm▸(natDegree_sub_le ..).trans_lt (max_lt ((natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le ..).trans (g i).le).trans_lt (by omega)) (by simpa using l))))
 rw[coeff_sub,finsetSum_coeff,kC fun i _=>by rw[coeff_C_mul,<-g i,<-leadingCoeff,(monic_prod_of_monic _ _ fun _ _=>monic_X_sub_C _).leadingCoeff,sf],coeff_zero,tx]
  at q;rw[q];split_ifs with h
 · simpa[leadingCoeff,h] using((monic_X_sub_C t).pow d).leadingCoeff
 · exact coeff_eq_zero_of_natDegree_lt (by simp;omega)
lemma l6 {m d} :∀{x:Fin (m+1)->ℝ},mB x->d≤m->∑i,x i^d/ld x i=if d=m then 1 else 0:=fun h l=>by
 simpa using ku h (d:=d) (by omega) 0
lemma lh {m} :∀(x:Fin m->ℝ) i s,∏j∈s,(x j-x i)=(-1)^s.card*∏j∈s,(x i-x j):=fun _ _ _=>by
 rw[<-prod_const,<-prod_mul_distrib];exact prod_congr rfl fun _ _=>by ring
lemma mz {a b p q} :∀{x:Fin (a+1)->ℝ},mB x->∀{y:Fin (b+1)->ℝ},mB y->p+q=a+b->(∑i,∑j,x i^p*y j^q/(ld x i*ld y j))=if p=a then 1 else 0:=by
 intro x u y v _;simp_rw[<-div_mul_div_comm,<-sH];rw[<-sI];rcases lt_trichotomy p a with l|rfl|l
 · simp[l6 u l.le,l.ne]
 · simp[show q=b by omega,l6,u,v]
 · simp[l6 v (d:=q) (by omega),show q≠b/\p≠a by omega]
lemma kq {a b} :∀{x:Fin (a+1)->ℝ},mB x->∀{y:Fin (b+1)->ℝ},mB y->(∑i,∑j,(y j-x i)^(a+b)/(ld x i*ld y j))=(-1)^a*(a+b).choose a:=by
 intro x u y v;simp_rw[sub_eq_add_neg,rY (y _),add_pow,sum_div,show ∀(a b g:ℝ)(r s c:ℕ),(-a)^r*b^s*c/g=(-1)^r*c*(a^r*b^s/g) by intros;rw[neg_eq_neg_one_mul,mul_pow];ring]
 rw[(kC fun _ _=>sum_comm).trans sum_comm];simp_rw[<-sH];rw[sS a (fun r m n=>by
  rw[mz u v (by simp at m;omega),if_neg n,sl]) (by simp),mz u v (by omega)];simp
lemma dl {k a b} :2≤a->∀_:a≤b,a+b=2*k+1->∀c:Fin (b+1)->ℝ,mB c->let e:Fin (a+1)->Fin (b+1):=fun i=>⟨i.1,by omega⟩;∑i,∑l∈nQ (e i),((∑j∈nQ i,(c (e j)-c (e i))^(2*k)) +∑s∈(nQ l).erase (e i),(c l-c s)^(2*k)) /((∏j∈nQ i,(c (e j)-c (e i)))*∏s∈(nQ l).erase (e i),(c l-c s))= -(2*k+1).choose a:=fun _ _ o c u=>by
 intro e;let d i:=c (e i);have v:mB d:=u.comp fun _ _=>tM∘Fin.mk.inj;let ε:=(-1:ℝ)^a;have y:ε*(-1)^a=1:=by rw[<-r7,<-tw,(jD a).neg_one_pow]
 have f{m}{x:Fin (m+1)->ℝ}(h:mB x)(w:1<m) t:∑j,(x j-t)/ld x j=0:=by
  simpa[w.ne] using ku h (d:=1) (by omega) t
 let p i:=∑j,(d j-d i)^(2*k);let q l:=∑s,(c l-c s)^(2*k);let D:=ld d;let L:=ld c;have z:2*k≠0:=by omega
 refine(kC fun i _=>(kC fun l r=>show _=ε*(p i/D i *((c l-d i)/L l)-q l/L l*((d i-c l)/D i)-(c l-d i)^(a+b)/(D i*L l)) by
  have w:=(mem_erase.mp r).1;have m:e i∈nQ l:=mem_erase.mpr ⟨w.symm,mem_univ _⟩;rw[lh d i,show(nQ i).card=a by
    simp,mq i _ (by simp[z]),nb u w,jf,div_mul_eq_div_div,div_eq_inv_mul _ ε,inv_eq_of_mul_eq_one_right (y:ε*ε=1),eq_sub_of_add_eq' ((add_sum_erase _ _ m).trans (mq l _ (by simp[z]))),o,pow_succ',div_mul_eq_div_div,div_div_eq_mul_div];dsimp[d];ring).trans (mq (e i) _ (by simp[d,o]))).trans ?_
 simp_rw[<-sH,sN,<-sH,L,D,f u (by omega),sl,sum_const_zero,sv];rw[sum_comm];simp_rw[<-sH,f v (by omega),sl,sum_const_zero,neg_zero,sv,kq v u,o,mul_neg,<-jf,y,r']
end
section
open Finset Matrix Complex Filter Topology EuclideanSpace WithLp Module Function
open ContinuousLinearMap (toLinearMap)
abbrev mY :=@LinearMap.toContinuousLinearMap
abbrev lS n :=rE n
abbrev mD m n :=Matrix (Fin m) (Fin n) ℂ
abbrev ly {a b c d}:=@Matrix.mul_assoc (Fin a) (Fin b) (Fin c) (Fin d) ℂ _
abbrev lc :=@isUnit_iff_isUnit_det
lemma nV {m} :∀{A:mD m m},IsUnit A->A⁻¹*A=1/\A*A⁻¹=1/\IsUnit A⁻¹:=fun h=>let d:=(lc _).mp h;⟨nonsing_inv_mul _ d,mul_nonsing_inv _ d,isUnit_nonsing_inv_iff.mpr h⟩
lemma jp {m} :∀{A:mD m m},(∀v,A*ᵥv=0->v=0)->IsUnit A:=fun h=>(lc _).mpr (Ne.isUnit fun e=>let⟨v,n,q⟩:=exists_mulVec_eq_zero_iff.mpr e;n (h v q))
abbrev lL :=ru
abbrev j8 :=rx
structure OAD (n:ℕ) (X:Type) [l0 X] where
 Idx:Type
 chart:Idx->j8 X (lS n)
 t3:∀x,∃i,x∈(chart i).source
 t4:∀i j z,z∈(chart i).target->(chart i).symm z∈(chart j).source->ContDiffAt ℝ ∞ (chart j∘(chart i).symm) z
 pos_det:∀i j z,z∈(chart i).target->(chart i).symm z∈(chart j).source->0<(fderiv ℝ (chart j∘(chart i).symm) z).toLinearMap.det
abbrev nI :=OAD
section
variable {n:ℕ} {X:Type} [t:l0 X]
def lm (_:nI n X):=X
instance (A:nI n X):l0 (lm A):=t
instance [h:rP X] (A:nI n X):rP (lm A):=h
instance [h:nw X] (A:nI n X):nw (lm A):=h
instance (A:nI n X):rA (lS n) (lm A):=⟨.range A.chart,fun x=>A.chart (A.t3 x).choose,fun x=>(A.t3 x).choose_spec,fun _=>⟨_,rfl⟩⟩
instance (A:nI n X):IsManifold (𝓡 n) ∞ (lm A) where
 compatible:=by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact mem_groupoid_of_pregroupoid.mpr ⟨fun _ h=>(A.t4 i j _ h.1.1 h.1.2).contDiffWithinAt,fun _ h=>(A.t4 j i _ h.1.1 h.1.2).contDiffWithinAt⟩
instance (A:nI n X):IsManifold (𝓡 n) 1 (lm A):=.of_le (n:=∞) (by simp)
abbrev kQ (A:nI n X) (i:A.Idx) :j8 (lm A) (lS n):=A.chart i
lemma jB (A:nI n X) :∀i {y:lm A},y∈(A.chart i).source->0<(mfderiv (𝓡 n) (𝓡 n) (kQ A i) y).toLinearMap.det:=fun i{y} h=>let m:=(A.t3 y).choose_spec;let c:=A.chart _;by
 simp only[mfderiv,show MDifferentiableAt _ _ (kQ A i) y from mdifferentiableAt_atlas (I:=𝓡 n) (⟨i,rfl⟩:kQ A i∈atlas _ _) h,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ];
  exact A.pos_det _ i _ (c.map_source m) ((c.left_inv m).symm▸h)
def OAD.y9 [rP X] [nw X] (A:nI n X) :lL n:=let o:=(basisFun (Fin n) ℝ).toBasis.orientation;⟨lm A,fun _=>o,fun x:lm A=>let e:=kQ A (A.t3 x).choose;⟨e,show e∈atlas _ _ from⟨_,rfl⟩,e.source,e.open_source,(A.t3 x).choose_spec,subset_rfl,o,fun _ m h q=>(Orientation.map_eq_iff_det_pos o h (by simp)).mpr (q▸jB A _ m)⟩⟩
end
lemma aG {V:Type} [AddCommGroup V] [Module ℂ V]
 [rH ℂ V] :∀L:V≃ₗ[ℂ]V,have _:rH ℝ V:=.trans ℝ ℂ V;0<(L.toLinearMap.restrictScalars ℝ).det:=fun L=>by
 have _:rH ℝ V:=.trans ℝ ℂ V;let b:=finBasis ℂ V;let r M:=(toLin b b M).restrictScalars ℝ;let φ M:=(r M).det;have p A B:φ (A*B)=φ A*φ B:=by dsimp[φ,r];rw[toLin_mul b b b];exact LinearMap.det_comp (r A) (r B)
 have s M (h:M.det≠0):0<φ (M*M):=p M M▸mul_self_pos.mpr (left_ne_zero_of_mul_eq_one (by
  rw[<-p,mul_nonsing_inv _ h.isUnit];simp[φ,r]));rw[<-toLin_toMatrix b b L.toLinearMap];exact diagonal_transvection_induction_of_det_ne_zero (0<φ ·) _ (by
   simpa using L.isUnit_det'.ne_zero) (fun D h=>let z i:=exp (log (D i)/2)
   have e:diagonal D=diagonal z*diagonal z:=by
    rw[diagonal_mul_diagonal];exact ls diagonal (rV fun i=>by rw[<-exp_add,add_halves,exp_log fun q=>h (by rw[det_diagonal];exact prod_eq_zero (mem_univ i) q)])
   e▸s _ fun d=>h (by rw[e,det_mul,d,ss])) (fun t=>by
   rw[TransvectionStruct.toMatrix,<-add_halves t.c,<-transvection_mul_transvection_same _ _ t.hij];
    exact s _ (by simp[t.hij])) fun _ _ _ _=>(p _ _▸mul_pos · ·)
section
variable {E m n p:Type} [rD E] [rS E] [Fintype m] [Fintype n]
lemma fw :∀{f:E->Matrix m n ℂ},(∀i j,ContDiff ℝ ∞ fun x=>f x i j)->ContDiff ℝ ∞
 f:=fun h=>(mY (⟨⟨id,fun _ _=>rfl⟩,fun _ _=>rfl⟩:(_->_->ℂ)→ₗ[ℝ]Matrix m n ℂ)).contDiff.comp (contDiff_pi.mpr fun i=>contDiff_pi.mpr (h i))
lemma ds :∀(i:m)(j:n),ContDiff ℝ ∞ (· i j:Matrix m n ℂ->ℂ):=fun i j=>(mY (⟨⟨(· i j),fun _ _=>rfl⟩,fun _ _=>rfl⟩:Matrix m n ℂ→ₗ[ℝ]_)).contDiff
lemma ej [Fintype p] :∀{f:E->Matrix m n ℂ}{g:E->Matrix n p ℂ}{x},ContDiffAt
 ℝ ∞ f x->ContDiffAt ℝ ∞ g x->ContDiffAt ℝ ∞ (fun y=>f y*g y) x:=fun u v=>(fw fun i k=>.sum fun j _=>((ds i j).comp contDiff_fst).mul ((ds j k).comp contDiff_snd)).contDiffAt.comp _ (u.prodMk v)
lemma c_ct :ContDiff ℝ ∞ (·ᴴ:Matrix m n ℂ->_):=fw fun i j=>conjCLE.contDiff.comp (ds j i)
end
lemma ch {M} :∀{A:mD M M},IsUnit A->ContDiffAt ℝ ∞ (·⁻¹) A:=fun h=>by
 simp_rw[nonsing_inv_eq_ringInverse];exact contDiffAt_ringInverse ℝ h.unit
lemma j' {m} :∀A:mD m m,‖A‖^2=(Aᴴ*A).trace.re:=fun _=>by
 rw[frobenius_norm_def,<-Real.rpow_natCast,<-Real.rpow_mul (by positivity)];norm_num;simp_rw[trace,Matrix.diag,mul_apply,conjTranspose_apply,re_sum,star_def,<-normSq_eq_conj_mul_self,ofReal_re,normSq_eq_norm_sq];exact sum_comm
lemma kS {n} :∀{v:Fin n->ℂ},star v⬝ᵥv=0->v=0:=fun{v} h=>ls ofLp (inner_self_eq_zero.mp (by
 rw[inner_eq_star_dotProduct (x:=toLp 2 v),dotProduct_comm];exact h))
def fB k :(Fin (2*k)->ℂ)≃L[ℝ]lS (4*k):=LinearEquiv.toContinuousLinearEquiv
 ⟨⟨⟨fun v=>toLp 2 fun r=>if r.1 % 2=0 then(v ⟨r.1/2,by omega⟩).re else(v ⟨r.1/2,by omega⟩).im,fun _
 _=>by
  ext;dsimp;split_ifs<;>simp⟩,fun _ _=>by ext;dsimp;split_ifs<;>simp⟩,fun z j=>⟨ofLp z ⟨2*j.1,by
   omega⟩,ofLp z ⟨2*j.1+1,by omega⟩⟩,fun v=>rV fun j=>by
    refine Complex.ext ?_ ?_<;>dsimp<;>split_ifs<;>first|omega|exact ls _ (ls v (tM (by
     dsimp;omega))),fun z=>by
      ext;change(if _ then _ else _)=_;split_ifs<;>exact ls (ofLp z) (tM (by dsimp;omega))⟩
abbrev jP :=fB
lemma aH {k}:∀{f g:(Fin (2*k)->ℂ)->Fin (2*k)->ℂ}{v},DifferentiableAt ℂ f v->DifferentiableAt ℂ g (f v)->g∘f=ᶠ[𝓝 v]id->f∘g=ᶠ[𝓝 (f v)]id->0<(fderiv ℝ (jP k∘f∘(jP k).symm) (jP k v)).toLinearMap.det:=fun{f g v} u w a b=>by
 let C:=jP k;have e:g (f v)=v:=a.self_of_nhds;have d{p q:(Fin (2*k)->ℂ)->_}{x} i j (h:p∘q=ᶠ[𝓝 x]id):=ls toLinearMap ((fderiv_comp x i j).symm.trans (h.fderiv_eq.trans (fderiv_id (𝕜:=ℂ))));have s:=C.symm_apply_apply v;rw[(C.hasFDerivAt.comp _ ((s▸u.hasFDerivAt.restrictScalars ℝ).comp _ C.symm.hasFDerivAt)).fderiv,s];exact(LinearMap.det_conj _ C.toLinearEquiv).symm▸aG (.ofLinearMap _ (fderiv ℂ g (f v)).toLinearMap (by simpa[e] using d (e.symm▸u) w b) (d w u a))
def OAD.y8 {k} {X:Type} [l0 X] [rP X]
 [nw X] (A:nI (4*k) X) :∀r:ℝ->X->X,Continuous r.uncurry->(∀x,r 0 x=x)->(∀s t x,r (s+t) x=r s (r t x))->(∀t x,r (t+2*Real.pi) x=r t x)->(∀i j t z,z∈(A.chart i).target->r t ((A.chart i).symm z)∈(A.chart j).source->ContDiffAt ℝ ∞ (fun q:ℝ×_=>A.chart j (r q.1 ((A.chart i).symm q.2))) (t,z))->∀(F:Finset X)(J:X->A.Idx)(w:X->Fin (2*k)->ℝ),(∀p∈F,∀j,w p j≠0)->(∀x,x∉F->∃i,x∈(A.chart i).source/\¬HasDerivAt (fun t=>A.chart i (r t x)) 0 0)->(∀p∈F,p∈(A.chart (J p)).source/\A.chart (J p) p=0/\(A.chart (J p)).target=.univ/\∀t,r t p=p)->(∀p∈F,∀t v,A.chart (J p) (r t ((A.chart (J p)).symm (jP k v)))=jP k fun j=>exp ⟨0,w p j*t⟩*v j)->cw k A.y9:=fun r c o
 g P S F J w W N Q R=>let u:lS 1:=single 0 1;let K:=lm A;let π:lS 1→L[ℝ]ℝ:=proj 0
 let O:=𝓡 (4*k);let ρ (t:ℝ)(x:K):K:=r t x;let U:=NormedSpace.fromTangentSpace (𝕜:=ℝ);have T i:kQ A i∈atlas (lS _) K:=⟨i,rfl⟩;have l t:π (t•u)=t:=by simp[π,u]
 have B{n}(v:lS n):=s3 ℝ v▸(tS (0:ℝ)).smul_const v;have M:ContMDiff ((𝓡 1).prod O) O ∞ fun q:_×K=>ρ (π q.1) q.2:=fun⟨s,x⟩=>let m:=(A.t3 x).choose_spec;let d:=A.chart _;contMDiffAt_iff.mpr ⟨(c.comp (π.continuous.prodMap s9)).continuousAt,((S _ _ (π s) (d x) (d.map_source m) ((d.left_inv m).symm▸(A.t3 (r (π s) x)).choose_spec)).comp (s,d x) (π.contDiff.prodMap contDiff_id).contDiffAt).contDiffWithinAt⟩
 ⟨1,fun s=>ρ (π s),M,o,fun s t=>g (π s) (π t),fun j s x=>by
    rw[Fin.eq_zero j];change r _ _=_;simpa[π] using P (π s) x,u,F,fun(x:K) h v=>let⟨i,m,n⟩:=N x h;
     have γ:=(M.comp (contMDiff_id.prodMk contMDiff_const) 0).mdifferentiableAt (by simp);have e:=mdifferentiableAt_atlas (I:=O) (T i) ((o x).symm▸m:r 0 x∈_);n (by
   rw[rV fun s:lS 1=>ls (ρ · x) (l _)]at v;let d:=U (kQ A i (ρ 0 x))
   exact(((e.hasMFDerivAt.comp 0 γ.hasMFDerivAt).hasFDerivAt.comp_hasDerivAt_of_eq (E:=lS _) 0 (B u) (by simp)).congr_deriv ((ls d ((ls (mfderiv O O (kQ A i) (ρ 0 x)) v).trans (map_zero _))).trans (map_zero d))).congr_of_eventuallyEq (.of_forall fun _=>ls (A.chart i).toFun (ls (r · x) (l _).symm))),fun p h s=>(Q p h).2.2.2 (π s),w,W,fun(p:K) h=>by
  have⟨m,e,_,L⟩:=Q p h;let q:=kQ A (J p);have D:=mdifferentiable_of_mem_atlas (I:=O) (T (J p));let E:=((D.mfderiv m).trans (U _)).1;let b:=(basisFun (Fin (4*k)) ℝ).toBasis;let a:=b.map E.symm;have g:=(b.orientation_map E.symm).trans ((Orientation.map _ E).symm_apply_eq.mpr ((Orientation.map_eq_iff_det_pos _ _ (by simp)).mpr (jB A _ m)).symm);have S{i:K->lS (4*k)}{j x}(n:x=p)(o:HasMFDerivAt O O i p j):HasMFDerivAt O O i x j:=by rwa[n]
  refine⟨a,g,fun c s=>?_⟩;let α:Fin (4*k):=⟨2*c.1,by omega⟩;let β:Fin _:=⟨_,s⟩
  let y z:=jP k (Pi.single c z);let v:ℂ:=w p c*I
  have G z:ofLp (y z)=Pi.single α z.re+Pi.single β z.im:=by
   ext;change(if _ then _ else _)=_;simp only[Pi.add_apply,Pi.single_apply,Fin.ext_iff,α,β];
    split_ifs<;>first|omega|simp
  let f:ℂ→L[ℝ]_:=mY ⟨⟨ofLp∘y,fun _ _=>by simp[G,Pi.single_add];abel⟩,fun _ _=>by simp[G,<-Pi.single_smul']⟩
  have Z z:=(((tS 0).ofReal_comp.const_mul v).cexp.mul_const z).congr_deriv (by
   simp:_=v*z)
  have H z:=(f.hasFDerivAt.comp_hasDerivAt 0 (Z z)).congr_of_eventuallyEq (.of_forall fun t=>let d:=exp (v*t)*z;ls ofLp ((((S (q.left_inv m) ((S (L _) (D.mdifferentiableAt m).hasMFDerivAt).comp p ((M.comp ((contMDiff_const (c:=t•u)).prodMk contMDiff_id) p).mdifferentiableAt (by simp)).hasMFDerivAt)).comp (q p) (D.mdifferentiableAt_symm (q.map_source m)).hasMFDerivAt).hasFDerivAt.comp_hasDerivAt_of_eq (E:=lS _) 0 (B (y z)) (e.trans (by simp))).unique ((B (y d)).congr_of_eventuallyEq (.of_forall fun _=>by
     change q (r (π (t•u)) (q.symm (_•jP k _)))=_•jP k _;rw[l,<-map_smul,<-map_smul];exact(R p h t _).trans (ls (jP k) (rV fun o=>by
       rcases eq_or_ne o c with rfl|n<;>simp[*,v,d,mk_eq_add_mul_I,jf,rX,tT]))))))
  have V z i(n:ofLp (y z)=Pi.single i 1):=(H z).congr_of_eventuallyEq (.of_forall fun t=>ls (fun x=>(a.repr (mfderiv O O (ρ (π (t•u))) p x):_->ℝ)) (ls E.symm (by
   simpa[b] using ls (toLp 2) n.symm):a i=_))
  exact⟨(V 1 _ (by simp[G,α])).congr_deriv (by simp[f,G,v,β]),(V I _ (by simp[G,β])).congr_deriv (by
   simp[f,G,v,α])⟩⟩
abbrev iu (d m:ℕ):={P:mD m m//Pᴴ=P/\P*P=P/\P.trace=d}
instance (d m):nw (iu d m):=isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded (let c:=continuous_id;(isClosed_eq c_ct.continuous c).inter ((isClosed_eq (c.mul c) c).inter (isClosed_eq (mY (traceLinearMap _ ℂ ℂ)).continuous tc))) (isBounded_iff_forall_norm_le.mpr ⟨d+1,fun A ⟨x,y,z⟩=>by nlinarith[sq_nonneg (‖A‖-1),j' A,show(Aᴴ*A).trace.re=d by simp[x,y,z]]⟩))
section
lemma eM :∀{F:mD m d},(∀v,F*ᵥv=0->v=0)->IsUnit (Fᴴ*F):=fun h=>jp fun v
 q=>h v (kS (by simp[star_mulVec,<-dotProduct_mulVec,mulVec_mulVec,q]))
def fR (F:mD m d) :mD m m:=F*(Fᴴ*F)⁻¹*Fᴴ
abbrev nX :=@fR
lemma fh :∀{F:mD m d},(∀v,F*ᵥv=0->v=0)->(nX F)ᴴ=nX F/\nX F*nX
 F=nX F/\(nX F).trace=d:=fun{F} h=>have u:=nV (eM h);⟨by simp[fR,conjTranspose_nonsing_inv,ly],by
  simp only[fR,ly];rw[<-ly Fᴴ,<-ly _ (Fᴴ*F),u.1,Matrix.one_mul],by
   rw[nX,fR,trace_mul_comm,<-ly,u.2.1];simp⟩
lemma et :∀(P:iu d m)(F:mD m d),(∀v,F*ᵥv=0->v=0)->P.1*F=F->P.1=nX
 F:=fun P F i h=>by
 have⟨a,b,c⟩:=fh i;have⟨x,y,z⟩:=P.2;have p:P.1*nX F=nX F:=by simp only[fR,<-ly,h]
 exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simp[j',sub_mul,r4,x,y,z,a,b,c,p,show nX F*P.1=nX F by simpa[a,x] using ls (·ᴴ) p])))
end
end
section
open Finset Matrix Complex Filter Topology Function Set
abbrev n1 m n :=Matrix (Fin m) (Fin n) ℂ
abbrev jz :=ru
abbrev ki :=fy
abbrev lq :=@congrArg
abbrev jF :=@Subtype.ext
abbrev kJ :=@Finset.mem_univ.{0}
abbrev j5 {α β γ} {f g : α -> β -> γ} (h:f=g) a b :=rU (rU h a) b
abbrev nE (a t:ℝ) :ℂ:=exp ⟨0,a*t⟩
abbrev m6 :=@ej
abbrev sp_ :=@continuous_subtype_val
abbrev jk :=rz
abbrev kl k :=Fin (2*k)->ℂ
abbrev kR {X} [jk X] (r:ℝ->X->X):=Continuous r.uncurry/\(∀x,r 0 x=x)/\(∀a b x,r (a+b) x=r a (r b x))/\∀t x,r (t+2*Real.pi) x=r t x
lemma jE :∀{α β}[jk α]{x}{f g:α->β}{s},IsOpen s->x∈s->(∀y∈s,f y=g y)->f=ᶠ[nhds x] g:=fun o m h=>eventuallyEq_iff_exists_mem.mpr ⟨_,o.mem_nhds m,h⟩
lemma lu :∀a t,nE a t=exp (a*t*I):=fun _ _=>by simp[nE,mk_eq_add_mul_I]
lemma k' :∀a,ContDiff ℝ ∞ (nE a):=fun a=>rV (lu a)▸((contDiff_const.mul ofRealCLM.contDiff).mul ti).cexp
lemma gp :∀{d m}{F:n1 m d},IsUnit (Fᴴ*F)->ContDiffAt ℝ ∞ fR F:=fun u=>let i:=tg;let c:=c_ct.contDiffAt;
 m6 (m6 i ((ch u).comp (f:=fun X=>Xᴴ*X) _ (m6 c i))) c
lemma fF {k} {X ι : Type*} [jk X] :∀c:ι->rx X _,(∀a,(c a).target=univ)->∀r:_->_->kl k->_,(∀a b w,(c a).symm (fB k w)∈(c b).source->c b ((c a).symm (fB k w))=fB k (r a b w)/\DifferentiableAt ℂ (r a b) w)->∀a b z,(c a).symm
 z∈(c b).source->0<(fderiv ℝ (c b∘(c a).symm) z).toLinearMap.det:=fun c g r q a b z m=>by
  let V:=fB k;have u i x:x∈(c i).target:=(g i).symm▸trivial;
   have o i j:=(c j).open_source.preimage (continuousOn_univ.mp (g i▸(c i).continuousOn_invFun));have f {i j w}(h:(c i).symm (V w)∈(c j).source):(c j).symm (V (r i j w))∈(c i).source:=by
    rw[<-(q i j w h).1,(c j).left_inv h];exact(c i).map_target (u i _)
  have L {i j v} h:r j i∘r i j=ᶠ[nhds v] id:=jE ((o i j).preimage V.continuous) h fun w (h:(c i).symm _∈_)=>V.injective (by
    rw[Function.comp_apply,<-(q j i _ (f h)).1,<-(q i j w h).1,(c j).left_inv h,(c i).right_inv (u i _)];rfl);rw[(jE (o a b) m fun y h=>by
    simpa[V]using(q a b (V.symm y) (by simpa[V]using h)).1:_=ᶠ[nhds z] V∘r a b∘V.symm).fderiv_eq,<-V.apply_symm_apply z];rw[<-V.apply_symm_apply z]at m;exact aH (q a b _ m).2 (q b a _ (f m)).2 (L m) (L (f m))
lemma fQ :∀{d m}{g:n1 m m},gᴴ*g=1->∀P:iu d m,let Q:=g*P.1*gᴴ;Qᴴ=Q/\Q*Q=Q/\Q.trace=d:=fun{_ _ g} u P=>⟨by
  simp[P.2.1,rW],by
  simp only[rW];rw[<-rW gᴴ,u,r',<-rW P.1,P.2.2.1],by
  rw[trace_mul_comm,<-rW,u,r',P.2.2.2]⟩
def hY m (c:Fin m->ℝ) (t:ℝ) :n1 m m:=diagonal fun i=>nE (c i)
 t
lemma jM :∀{m n}(a:Fin m->ℝ) (b:Fin n->ℝ) t (A:n1 m n) i j,(hY m a t*A*(hY n b t)ᴴ) i j=nE (a i-b j) t*A i j:=fun _ _ _ _ _ _=>by
  simpa[hY,diagonal_mul,mul_diagonal,lu,<-exp_conj,mul_right_comm _ _ (exp _),<-exp_add]using
   .inl (lq exp (by ring))
lemma fa :∀m (c:Fin m->ℤ),let U:=hY m (c ·);(∀t,(U t)ᴴ*U t=1)/\U 0=1/\(∀s t,U (s+t)=U s*U t)/\(∀t,U (t+2*Real.pi)=U t)/\ContDiff ℝ ∞ U:=fun _ _=>⟨fun _=>by
  simp[hY,<-diagonal_one,lu,<-exp_conj,<-exp_add],by
  simp[hY,<-diagonal_one,lu],fun _ _=>by
  simp[hY,lu,<-exp_add,r2,r3],fun _=>by
  simp[hY,lu,r2,r3,exp_add,rW _ (2*(Real.pi:ℂ))],fw fun _ _=>by
  dsimp[hY,Matrix.diagonal];split_ifs;exacts[k' _,ti]⟩
def nY {d m} {g:n1 m m} (u:gᴴ * g=1) (P:iu d m) :iu d
 m:=⟨g*P.1*gᴴ,fQ u P⟩
def mK {d m} (c:Fin m->ℤ) t :=nY (d:=d) ((fa m c).1 t)
lemma lI :∀{d m}(c:Fin m->ℤ),let r:=mK (d:=d) c;kR r/\∀t P i j,(r t P).1 i j=nE (c i-c j) t*P.1 i j:=fun c=>have⟨_,o,a,p,s⟩:=fa _ c;let f:=s.continuous.fst';
 ⟨⟨((f.mul sp_.snd').mul f.matrix_conjTranspose).subtype_mk _,fun _=>jF (by
  simp[mK,nY,o]),fun _ _ _=>jF (by simp[mK,nY,a,rW]),fun _ _=>jF (by
  simp[mK,nY,p])⟩,fun t P=>jM _ _ t P.1⟩
lemma fg :∀{k},1≤k->∀{X:Type}[jk X][rP X][rB X](A:OAD (4*k) X) [Fintype A.Idx],(∀i,(A.chart i).target=univ)->∀r:ℝ->X->X,Continuous
 r.uncurry->(∀x,r 0 x=x)->(∀a b x,r (a+b) x=r a (r b x))->(∀t x,r (t+2*Real.pi) x=r t x)->(∀i j t z,z∈(A.chart i).target->r t ((A.chart i).symm z)∈(A.chart j).source->ContDiffAt ℝ ∞ (fun q=>A.chart j (r q.1 ((A.chart i).symm q.2))) (t,z))->∀w:_->_->ℝ,(∀i l,w i l≠0)->Injective (fun i=>(A.chart i).symm 0)->(∀i t,r t ((A.chart i).symm 0)∈(A.chart i).source)->(∀i t v,A.chart i (r t ((A.chart i).symm (fB k v)))=fB k fun l=>nE (w i l) t*v l)->fy k A.y9=
 ∑i,(∑l,w i l^(2*k))/∏l,w i l:=fun{k} h {X} _ _ _ A _ g r c O E P M w W N S H=>by
  have _:=Classical.decEq X;let V:=fB k;let C:=A.chart;let p i:=(C i).symm 0;
   let y x:=if o:∃i,p i=x then o.choose else(A.t3 x).choose;have q i:y (p i)=i:=by have e:∃j,p j=p i:=⟨i,rfl⟩;simpa[y,e]using N e.choose_spec
  exact(bk h _ (A.y8 r c O E P M (univ.image p) y (w∘y) (fun _ _=>W _) (fun x n=>by
    rcases A.t3 x with⟨j,m⟩;refine⟨j,m,fun d=> ?_⟩;let v:=V.symm (C j x);
     have e:(C j).symm (V v)=x:=by simp[V,v,(C j).left_inv m]
    obtain⟨l,z⟩:=ne_iff.mp fun o:v=0=>n (by simp[p,<-e,o]);rw[<-e]at d;exact sC (sC (ofReal_ne_zero.mpr (W j l)) I_ne_zero) z ((by
      simpa[lu,rW,rX I]using((ofRealCLM.hasDerivAt (x:=0)).const_mul ((w j l:ℂ)* I)).cexp.mul_const (v l):
      HasDerivAt (nE (w j l) · *v l) _ 0).unique (hasDerivAt_pi.mp (by simpa[V,C,comp_def,H]using V.symm.hasFDerivAt.comp_hasDerivAt (0:ℝ) d) l))) (Finset.forall_mem_image.mpr fun i _=>by
    have u:0∈(C i).target:=(g i).symm▸trivial;have o:=(C i).right_inv u;have m:=(C i).map_target u;
     rw[q i];exact⟨m,o,g i,fun t=>(C i).injOn (S i t) m ((by
      simpa[<-Pi.zero_def]using H i t 0:C i _=0).trans o.symm)⟩) (Finset.forall_mem_image.mpr fun i _=>by simp[q i,H i]))).trans
   ((sum_image fun _ _ _ _ o=>N o).trans (sJ rfl fun i _=>by
     change(∑l,w (y _) l^_)/∏l,w (y _) l=_;rw[q i]))
def nB :∀{k},1≤k->∀{X ι:Type}[jk X][rP X][rB X][Fintype ι]{s:ι->Set X},(∀i,IsOpen (s i))->(∀x,∃i,x∈s i)->∀{f:ι->X->kl k}{g:ι->kl k->X},(∀i,ContinuousOn (f i) (s i))->(∀i,Continuous (g i))->(∀i u,g i u∈s i)->(∀i x,x∈s i->g i (f i x)=x)->(∀i u,f i (g i u)=u)->∀{r:_->_->_},kR r->(∀i j u,g i u∈s j->let q x:=f j (g i x);ContDiffAt ℝ ∞ q
 u/\DifferentiableAt ℂ q u)->∀w:ι->_->ℝ,(∀i l,w i l≠0)->(∀i j,g j 0∈s i->i=j)->(∀i t x,(r t x∈s i↔x∈s i)/\(x∈s i->f i (r t x)=fun l=>nE (w i l) t*f i x l))->Σ' A:OAD (4*k) X,ki k
 A.y9=∑i,(∑l,w i l^(2*k))/∏l,w i l:=fun{k} h {X ι} _ _ _ _ {s} o v {f g} c d m l R {r} a K w
 W N S=>let V:=fB k;let I:=V.symm.contDiff;let J:=V.contDiff;let D i:rx X (rE (4*k)):=⟨⟨⟨V∘f i,g i∘V.symm,s i,univ,fun _ _=>trivial,fun _ _=>m i _,fun x u=>by simp[V,l i x u],fun _ _=>by simp[V,R]⟩,J.continuous.comp_continuousOn (c i),((d i).comp I.continuous).continuousOn⟩,o i,isOpen_univ⟩;let A:OAD (4*k) X:=⟨ι,D,v,fun i j z _ u=>J.contDiffAt.comp z ((K i j _ u).1.comp z I.contDiffAt),fun i j z _=>fF D (fun _=>rfl) _ (fun a b u x=>let e:=V.symm_apply_apply u;⟨lq (D b∘g a) e,(K a b u (e▸x)).2⟩) i j z⟩;let _:Fintype A.Idx:=‹Fintype ι›;⟨A,fg h A (fun _=>rfl) _ a.1 a.2.1 a.2.2.1 a.2.2.2 (fun i j t y _ u=>let b:=(S j t _).1.mp u;have e:=(K i j _ b).1.comp (t,y) (I.comp contDiff_snd).contDiffAt;(J.contDiffAt.comp (t,y) (contDiffAt_pi.mpr fun n=>((k' (w j n)).comp contDiff_fst).contDiffAt.mul (contDiffAt_pi.mp e n))).congr_of_eventuallyEq (jE ((o j).preimage (((d i).comp I.continuous).comp tb)) b fun p q=>by
  dsimp[A,D];exact lq V ((S j p.1 _).2 q))) w W (fun i j e=>N i j (by
  change g i _=g j _ at e;rw[map_zero]at e;exact e▸m i 0)) (fun i t=>by
  change r t (g i _)∈s i;rw[map_zero];exact(S i t _).1.mpr (m i 0)) fun i t u=>lq V (by
  change f i (r t (g i (V.symm _)))=_;rw[V.symm_apply_apply,(S i t _).2 (m i u),R])⟩
end
section
open Finset Matrix Complex Filter Topology Function Set AddSubgroup
abbrev ml {m} (v:Fin m->ℂ) :n1 m 1:=of fun i _=>v i
def lJ {m} (v:Fin m->ℂ):=fR (ml v)
abbrev lo {m} (Q:n1 m m) i j :=Q i j/Q j j
lemma jR :∀{m}(v:Fin m->ℂ) i l,lJ v i l=v i*star (v l)/ ↑(∑r,normSq (v r)):=fun _ _
 _=>by
  simp[lJ,fR,mul_apply,<-normSq_eq_conj_mul_self,div_eq_mul_inv,mul_right_comm]
lemma jO :∀{m}{v:Fin m->ℂ}{r},v r≠0->(∀u,ml v*ᵥ u=0->u=0)/\lJ v r r≠0/\(∀i,lo (lJ v) i r=v i/v r)/\ContinuousAt (@lJ m) v:=fun{_ v r} h=>have s:∑i,(normSq (v i):ℂ)≠0:=(by
  exact_mod_cast (sum_pos' (fun _ _=>normSq_nonneg _) ⟨r,kJ r,normSq_pos.mpr h⟩).ne');
 have n u (e:ml v*ᵥ u=0):u=0:=rV fun⟨0,_⟩=>(by simpa[mulVec,dotProduct,h]using rU e r);⟨n,by
  simp[jR,h,s],fun _=>by
  rw[lo,jR,jR,ofReal_sum,div_div_div_cancel_right₀ s,mul_div_mul_right _ _ (star_ne_zero.mpr h)],((gp (eM n)).comp (g:=fR) v (fw fun _ _=>contDiff_apply ..).contDiffAt).continuousAt⟩
def jS {m} {v:Fin m->ℂ} {r} (h:v r=1) :iu 1 m:=⟨lJ v,fh (jO (h▸sy)).1⟩
lemma jw :∀{m}{M:iu 1 m}{r}{f:Fin m->ℂ},M.1 r r≠0->(∀i,f i=lo M.1 i r)->lJ f=
 M.1:=fun{_ M r _} n e=>lq lJ (rV e)▸(et M _ (jO (r:=r) (by simp[n])).1 (Matrix.ext fun i _=>by
  simpa[mul_apply,mul_div_assoc,sum_div]using lq (· /M.1 r r) (j5 M.2.2.1 i r))).symm
lemma lj :∀{m}(c:Fin m->ℤ) t (M:iu 1 m) j,let Q:=(mK c t M).1;Q j j=M.1 j j/\∀i,lo Q i j=nE (c i-c j) t*lo M.1 i j:=fun c t M j=>have e:=(lI c).2 t M;
 have d:=(e j j).trans (by simp[lu]);⟨d,fun _=>by rw[lo,d,e,mul_div_assoc]⟩
lemma jx :∀{n}{v:Fin n->ℂ}{i},lJ v i i≠0->v i≠0:=fun o r=>o (by simp[jR,r])
lemma my :∀{W}[jk W]{f:W->ℂ},Continuous f->IsOpen {x|f x≠0}:=(isOpen_compl_singleton (x:=0)).preimage
lemma jl :∀{k n}{f:kl k->Fin n->ℂ},(∀r,ContDiff ℂ ∞ (f · r))->(∀{i}(c:∀z,f z i=1),Continuous fun z=>jS (c z))/\∀i j {u},lJ (f u) j j≠0->ContDiffAt ℂ ∞ (fun x=>lo (lJ (f x)) i j) u:=fun p=>⟨fun c=> .subtype_mk (continuous_iff_continuousAt.mpr fun _=>(jO (c _▸sy)).2.2.2.comp (contDiff_pi.mpr p).continuous.continuousAt) _,fun i j {_} z=>let d:=jx z;((p i).contDiffAt.div (p j).contDiffAt d).congr_of_eventuallyEq (jE (my (p j).continuous) d fun _ r=>(jO r).2.2.1 i)⟩
lemma sm_ :∀k a,2≤a->a≤k->∃M:jz (4*k),ki k M= -(2*k+1).choose a:=fun k a I h=>by
 let b:=2*k+1-a;let J:Fin (a+1)->Fin (b+1):=Fin.castLE (by omega);
  have E {W m}[jk W]{f:W->iu 1 m}(c:Continuous f) i j:=(ds i j).continuous.comp (sp_.comp c);let H:={q:iu 1 (a+1)×iu 1 (b+1) | ∀j l,∑i,q.1.1 i j*q.2.1 (J i) l=0};have _:rB H:=isCompact_iff_compactSpace.mp (show IsClosed H by
   simp only[H,ofPred_forall];exact isClosed_iInter fun j=>isClosed_iInter fun l=>isClosed_eq (continuous_finsetSum _ fun i _=>(E ta i j).mul (E tb (J i) l)) tc).isCompact;
  let X:=Σ i:Fin (a+1),(univ.erase (J i):Finset _);let P (S:X):=univ.erase S.1;let Q (S:X):=(univ.erase S.2.1).erase (J S.1);have K (S:X):S.2.1≠J S.1:=(mem_erase.mp S.2.2).1;let e S:P S ⊕ Q S ≃ Fin (2*k):=Fintype.equivFinOfCardEq (by
   rw[Fintype.card_sum,Fintype.card_coe,Fintype.card_coe];simp[P,Q,(K S).symm,b];omega);
  let L S (z:kl k) i:=if m:i∈P S then z (e S (.inl ⟨i,m⟩))else 1;let B S (z:kl k) l:=if m:l∈Q S then z (e S (.inr ⟨l,m⟩))else if l=S.2.1 then 1 else 0;let U S z l:=if l=J S.1 then -∑i∈P S,L S z i*B S z (J i)else B S z l;have V S z:L S z S.1=1/\U S z S.2.1=1/\∑i,L S z i*U S z (J i)=0:=⟨by
   simp[L,P],by
   simp[U,B,Q,K S],by
   rw[<-add_sum_erase _ _ (kJ S.1),sJ rfl fun _ m=>lq _ (if_neg (by
   simp[J,(mem_erase.mp m).1]))];simp[L,U,P]⟩;have C S r:ContDiff ℂ ∞ (L S · r):=by
   dsimp[L];split_ifs;exacts[contDiff_apply ..,ti]
 have G S r:ContDiff ℂ ∞ (U S · r):=by
  have q l:ContDiff ℂ ∞ (B S · l):=by
   dsimp[B];split_ifs;exacts[contDiff_apply ..,ti,ti]
  dsimp[U];split_ifs;exacts[.neg (.sum fun i _=>(C S i).mul (q _)),q r]
 let T S (q:H) l:=((e S).symm l).elim (fun x=>lo q.1.1.1 x.1 S.1) fun x=>lo q.1.2.1 x.1 S.2.1
 let g S (z:kl k):H:=let p:=V S z;⟨(jS p.1,jS p.2.1),fun j l=>by
  simp only[jS,jR,div_mul_div_comm,<-sum_div];simp_rw[mul_mul_mul_comm (L S z _) _ (U S z _),<-sI,p.2.2,ss,zero_div]⟩
 have O:=lI (d:=1) (m:=a+1) (·.1);have Y:=lI (d:=1) (m:=b+1) (-·.1);
  let R t (q:H):H:=⟨(mK (·.1) t q.1.1,mK (-·.1) t q.1.2),fun j l=>by
   rw[sJ rfl fun i _=>show _=nE (l.1-j.1) t*(q.1.1.1 i j*q.1.2.1 (J i) l) by
    rw[O.2,Y.2,mul_mul_mul_comm];simp only[lu,<-exp_add];exact lq (exp · *_) (by simp[J];ring),<-sH,q.2 j l,sl]⟩
 let w S l:=((e S).symm l).elim (fun p=>(p.1.1:ℝ)-S.1.1) fun p=>S.2.1.1-p.1.1
 have x:=E (W:=H) sp_.fst;have y:=E (W:=H) sp_.snd;rcases nB (X:=H) (ι:=X) (s:=fun S=>{q | q.1.1.1 S.1 S.1≠0/\q.1.2.1 S.2.1 S.2.1≠0}) (f:=T) (g:=g) (r:=R) (by omega) (fun S=>(my (x S.1 _)).inter (my (y S.2.1 _))) (fun q=>by
   have d {m}(N:iu 1 m):=exists_ne_zero_of_sum_ne_zero (N.2.2.2.trans_ne (by simp));rcases d
    q.1.1 with⟨r,_,c⟩;rcases d q.1.2 with⟨l,_,f⟩;refine if p:l=J r then ?_ else⟨⟨r,l,mem_erase.mpr ⟨p,kJ l⟩⟩,c,f⟩;have z:=p▸q.2 r l;rw[<-add_sum_erase _ _ (kJ r)]at z;obtain⟨i,n,t⟩:=exists_ne_zero_of_sum_ne_zero fun m=>sC c (p▸f) (by
     rwa[m,sj]at z);
    refine⟨⟨r,J i,by simp[J,(mem_erase.mp n).1]⟩,c,fun u=>right_ne_zero_of_mul t ?_⟩;have g:∑s,normSq (q.1.2.1 (J i) s)=0:=by
     simpa[u,mul_apply,show∀s,q.1.2.1 s (J i)=star (q.1.2.1 (J i) s)from fun s=>(j5 q.1.2.2.1 s _).symm,star_def,mul_conj]using lq re (j5 q.1.2.2.2.1 (J i) (J i))
   simpa using(sum_eq_zero_iff_of_nonneg fun _ _=>normSq_nonneg _).mp g (J r) (kJ _))
  (fun S _ z=>(continuousAt_pi.mpr fun l=>by
    dsimp[T];cases(e S).symm l<;>[exact(x _ _).continuousAt.div (x _ _).continuousAt z.1;exact(y _ _).continuousAt.div (y _ _).continuousAt z.2]).continuousWithinAt)
  (fun S=>(((jl (C S)).1 fun z=>(V S z).1).prodMk ((jl (G S)).1 fun z=>(V S z).2.1)).subtype_mk _)
  (fun S z=>⟨(jO ((V S z).1▸sy)).2.1,(jO ((V S z).2.1▸sy)).2.1⟩)
  (fun S q c=>by
   have A i:L S (T S q) i=lo q.1.1.1 i S.1:=by by_cases n:i=S.1<;>simp[n,L,T,P,c.1]
   have D l (n:l≠J S.1):B S (T S q) l=lo q.1.2.1 l S.2.1:=by
    by_cases r:l=S.2.1<;>simp[r,n,B,T,Q,c.2]
   exact jF (Prod.ext (jF (jw c.1 A)) (jF (jw c.2 fun l=>if n:l=J S.1 then by
    have r:=lq (· /(q.1.1.1 S.1 S.1*q.1.2.1 S.2.1 S.2.1)) (q.2 S.1 S.2.1);rw[<-add_sum_erase _ _ (kJ S.1),add_div,sum_div,zero_div]at r;dsimp only[U];
     rw[if_pos n,neg_eq_iff_add_eq_zero,sJ rfl fun i m=>congrArg₂ (· * ·) (A i) (D _ (by
      simp[J,(mem_erase.mp m).1]))];simpa[n,P,<-div_mul_div_comm,c.1,rY]using r
    else(if_neg n).trans (D l n)))))
  (fun S z=>rV fun l=>by
   have p:=V S z;have a:=(jO (p.1▸sy)).2.2.1;have d:=(jO (p.2.1▸sy)).2.2.1;
    dsimp only[T,g,jS];obtain⟨r|r,rfl⟩:=(e S).surjective l<;>simp only[Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,a,d,p.1,p.2.1,div_one]
   · exact dif_pos r.2
   · simp only[U,B,if_neg (mem_erase.mp r.2).1,dif_pos r.2])
  ⟨let v:=sp_.comp tb;((O.1.1.comp (continuous_fst.prodMk v.fst)).prodMk (Y.1.1.comp (continuous_fst.prodMk v.snd))).subtype_mk _,fun _=>jF (Prod.ext (O.1.2.1 _) (Y.1.2.1 _)),fun _
   _ _=>jF (Prod.ext (O.1.2.2.1 ..) (Y.1.2.2.1 ..)),fun _ _=>jF (Prod.ext (O.1.2.2.2 ..) (Y.1.2.2.2 ..))⟩
  (fun S D u z=>have q:ContDiffAt ℂ ∞ (fun x=>T D (g S x)) u:=contDiffAt_pi.mpr fun l=>(by
    dsimp only[T,g,jS];cases(e D).symm l<;>[exact(jl (C S)).2 _ _ z.1;exact(jl (G S)).2 _ _ z.2]);
   ⟨q.restrict_scalars ℝ,q.differentiableAt (by simp)⟩) w
  (fun S l=>by
   dsimp only[w];rcases(e S).symm l with⟨_,p⟩|⟨_,p⟩<;>simp only[Sum.elim_inl,Sum.elim_inr,sub_ne_zero,ne_eq,Nat.cast_inj,<-Fin.ext_iff]
   · exact(mem_erase.mp p).1
   · exact(mem_erase.mp (mem_erase.mp p).2).1.symm)
  (fun S D z=>by
   rcases S with⟨u,v,_⟩;rcases D with⟨i,l,_⟩;
    have p:u=i:=by_contra fun r=>jx z.1 (by simp[L,P,r]);subst p;exact Sigma.ext rfl (heq_of_eq (jF (by_contra fun r=>jx z.2 (by
     dsimp only[U];split_ifs<;>simp+contextual [B,L,r])))))
  (fun D t q=>let u:=lj (·.1) t q.1.1 D.1;let v:=lj (-·.1) t q.1.2 D.2.1;⟨by
    change _/\_↔_;rw[u.1,v.1];rfl,fun _=>rV fun l=>by
     dsimp only[T,R,w];cases(e D).symm l
     · exact u.2 _
     · simp[v.2,neg_add_eq_sub]⟩)with⟨A,B⟩
 refine⟨A.y9,B.trans ?_⟩;rw[<-dl I (b:=b) (by omega) (by omega) (fun i=>(i:ℝ)) fun _ _ o=>tM (Nat.cast_injective o),Fintype.sum_sigma];
  refine sJ rfl fun i _=> ?_;rw[<-sum_coe_sort (univ.erase _)];exact sJ rfl fun l _=>congrArg₂ _ (by
   rw[<-(e ⟨i,l⟩).sum_comp,Fintype.sum_sum_type,<-sum_coe_sort (univ.erase _),<-sum_coe_sort ((univ.erase _).erase _)];simp[w];rfl) (by
   rw[<-(e ⟨i,l⟩).prod_comp,Fintype.prod_sum_type,<-prod_coe_sort (univ.erase _),<-prod_coe_sort ((univ.erase _).erase _)];simp[w];rfl)
end
end S4_
lemma mn_ :¬∀n (M:ru n),GeneratedByHomogeneous M:=by
  intro hall;obtain⟨M,hM⟩:=S4_.sm_ 7 3 (by omega) (by omega);let S:=AddSubgroup.zmultiples ((3:ℤ):ℝ)
  have hS:∀N:ru (4*7),IsCompactHomogeneous N->fy 7 N∈S:=by
    refine aC (k:=7) (by omega) S fun P ξ hξ=>?_
    obtain⟨z,hz⟩:=S3_.aV (k:=7) (.inl rfl) P ξ hξ;have hq:fv 7=3:=by decide
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z,by rw[hz,hq,zsmul_eq_mul];push_cast;ring⟩
  have hm:=ap (k:=7) (by omega) S hS M (hall (4*7) M);change fy 7 M=_ at hM;rw[hM,show Nat.choose (2*7+1) 3=455 by decide,AddSubgroup.mem_zmultiples_iff]at hm;obtain⟨z,hz⟩:=hm;rw[zsmul_eq_mul]at hz;exact(by omega:¬(z*3=-455)) (by exact_mod_cast hz)
end
end M
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457682.main) := M.mn_
