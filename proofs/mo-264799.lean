import OMAStatements.S_mo_264799
noncomputable section
namespace MO264799
open Sum (inl inr)
open Real (pi sqrt)
open Fin (last)
open Matrix (reindex fromBlocks)
open Finset (univ range)
open Metric (sphere closedBall)
open ContinuousMap (const fst snd)
open Function (Injective Surjective Bijective)
open Equiv (sumCongr prodCongr)
open Complex (exp)
open WithLp (ofLp)
open Fintype (card)
open ContinuousMap (coe_mk comp_apply)
open Matrix (of_apply reindex_apply submatrix_apply)
open Equiv (trans_apply coe_fn_mk)
abbrev J0:=unitInterval
abbrev J:=ℂ
abbrev J1:=ℝ
abbrev J2 (n:ℕ):=Matrix (Fin n) (Fin n) J
abbrev O:=Fin
abbrev J3 {m n:ℕ}:=@finSumFinEquiv m n
abbrev J4 {m n:ℕ}:=@finProdFinEquiv m n
abbrev J5:=TopologicalSpace
abbrev J6:=CompactSpace
abbrev J7:=T2Space
abbrev J8:=Fintype
abbrev J9:=DecidableEq
abbrev Ja:=Matrix
abbrev Jb:=Complex.I
abbrev Jc {α:Type} [J5 α]:=@IsClosed α _
abbrev Jd (α:Type) [J5 α]:=ContinuousMap.id α
abbrev Je {m n α:Type}:=@Matrix.of m n α
abbrev Jf (α:Type):=Equiv.refl α
abbrev Jg (α:Type):=Equiv.Perm α
alias Jh:=continuous_const
alias Ji:=continuous_subtype_val
alias Jj:=continuous_fst
alias Jk:=continuous_snd
alias Jl:=continuous_id
alias Jm:=continuous_pi
alias Jn:=continuous_apply
alias Jo:=continuous_norm
alias Jp:=continuous_finsetSum
alias Jq:=continuous_quotient_mk'
alias Jr:=Complex.continuous_ofReal
alias Js:=Complex.continuous_exp
alias Jt:=Real.continuous_sqrt
alias Ju:=Real.continuous_cos
alias Jv:=Real.continuous_sin
alias Jw:=continuous_finsetProd
alias Jx:=continuousOn_const
alias Jy:=continuous_neg
alias Jz:=PiLp.continuous_toLp
alias JA:=PiLp.continuous_ofLp
alias JB:=Matrix.mul_assoc
alias JC:=Matrix.mul_apply
alias JD:=Matrix.smul_mul
alias JE:=Matrix.mul_smul
alias JF:=Matrix.one_apply
alias JG:=Matrix.of_apply
alias JH:=Matrix.smul_apply
alias JI:=Matrix.zero_apply
alias JJ:=Matrix.add_apply
alias JK:=Matrix.sub_apply
alias JL:=Matrix.submatrix_apply
alias JM:=Matrix.reindex_apply
alias JN:=Matrix.mulVec_mulVec
alias JO:=Matrix.one_mulVec
alias JP:=Matrix.det_mul
alias JQ:=Matrix.det_one
alias JR:=Matrix.mul_one
alias JS:=Matrix.one_mul
alias JT:=Matrix.mul_zero
alias JU:=Matrix.zero_mul
alias JV:=Matrix.sub_mul
alias JW:=Matrix.mul_sub
alias JX:=Equiv.symm_apply_apply
alias JY:=Equiv.apply_symm_apply
alias JZ:=Equiv.symm_symm
alias Q0:=Equiv.trans_apply
alias Q1:=ContinuousMap.ext
alias Q4:=ContinuousMap.comp_apply
alias Q5:=ContinuousMap.coe_mk
alias Q6:=Subtype.ext
alias Q7:=RingHom.comp_apply
alias Q8:=RingHom.id_apply
alias Q9:=Quotient.exists_rep
alias Qa:=Quotient.sound
alias Qb:=Quotient.exact
alias Qc:=Finset.sum_congr
alias Qd:=Finset.mem_univ
alias Qe:=Finset.mul_sum
alias Qf:=Finset.sum_mul
alias Qg:=Finset.sum_add_distrib
alias Qh:=Finset.sum_const_zero
alias Qi:=Finset.sum_ite_eq
alias Qj:=Finset.sum_ite_eq'
alias Qk:=Finset.smul_sum
alias Ql:=Finset.sum_eq_single
alias Qm:=Finset.sum_eq_zero
alias Qn:=Finset.sum_singleton
alias Qo:=Fintype.sum_sum_type
alias Qp:=Fintype.sum_prod_type
alias Qq:=Real.norm_of_nonneg
alias Qr:=Real.sq_sqrt
alias Qs:=Real.sqrt_nonneg
alias Qt:=Real.sqrt_pos
alias Qu:=Real.norm_eq_abs
alias Qv:=Real.pi_pos
alias Qw:=Complex.ofReal_one
alias Qx:=Complex.ofReal_zero
alias Qy:=Metric.mem_sphere
alias Qz:=Metric.mem_closedBall
alias QA:=dist_zero_right
alias QB:=norm_smul
alias QC:=norm_nonneg
alias QD:=norm_zero
alias QE:=norm_one
alias QF:=smul_smul
alias QG:=one_smul
alias QH:=zero_smul
alias QI:=smul_zero
alias QJ:=smul_add
alias QK:=add_smul
alias QL:=smul_eq_mul
alias QM:=map_add
alias QN:=map_sub
alias QO:=map_mul
alias QP:=map_zero
alias QQ:=map_one
alias QR:=map_zsmul
alias QS:=map_natCast
alias QT:=congrArg
alias QU:=congrFun
alias QV:=Prod.ext
alias QW:=Or.inl
alias QX:=Or.inr
alias QY:=PiLp.norm_single
alias QZ:=PiLp.single_apply
alias U2:=Fin.ext
alias U3:=Fin.sum_univ_castSucc
alias U4:=Nat.cast_add
alias U5:=Nat.cast_zero
alias U7:=Nat.cast_one
alias U8:=AddEquiv.trans_apply
alias U9:=AddEquiv.apply_symm_apply
alias Ua:=Homeomorph.symm_apply_apply
alias Ub:=isClosed_le
alias Uc:=isClosed_eq
alias Ud:=if_pos
alias Ue:=if_neg
alias Uf:=dif_pos
alias Ug:=dif_neg
alias Uh:=le_antisymm
alias Ui:=le_of_not_ge
alias Uj:=le_total
alias Uk:=mul_inv_cancel₀
alias Ul:=inv_mul_cancel₀
alias Um:=mul_nonneg
alias Un:=sq_nonneg
alias Uo:=mul_pow
alias Up:=inv_pow
alias Uq:=sub_eq_zero
alias Ur:=eq_add_of_sub_eq'
alias Us:=mul_one
alias Ut:=one_mul
alias Uu:=add_zero
alias Uv:=zero_add
alias Uw:=mul_zero
alias Ux:=zero_mul
alias Uy:=mul_assoc
alias Uz:=add_assoc
alias UA:=add_comm
alias UB:=mul_comm
alias UC:=sub_self
alias UD:=sub_zero
alias UE:=neg_neg
alias UF:=neg_zero
alias UG:=mul_add
alias UH:=add_mul
alias UI:=sub_mul
alias UJ:=mul_sub
alias UK:=add_neg_cancel
alias UL:=neg_add_cancel
alias UM:=add_sub_cancel
alias UN:=ite_true
alias UO:=ite_false
alias UP:=one_pow
alias UQ:=zero_pow
alias UR:=sub_eq_add_neg
alias US:=norm_mul
alias UT:=Subsingleton.elim
alias UU:=lt_of_le_of_ne
alias UV:=isClosed_singleton
alias UW:=Finset.sum_subset
alias UX:=map_intCast
alias UY:=Complex.norm_real
alias UZ:=Fin.prod_univ_two
alias V1:=Fin.prod_univ_three
alias V2:=inv_nonneg
alias V3:=zero_lt_one
alias V4:=norm_eq_zero
alias V5:=false_and
alias V7:=true_and
alias V8:=zero_ne_one
alias V9:=Finset.prod_mul_distrib
alias Va:=mul_ne_zero
alias Vb:=pow_succ
alias Vc:=Sum.map_inl
alias Vd:=Sum.map_inr
alias Ve:=Finset.mem_range
alias Vf:=Finset.mem_product
alias Vg:=Finset.mem_insert
alias Vh:=Finset.mem_singleton
alias Vi:=Finset.sum_pair
alias Vj:=Finset.subset_univ
alias Vk:=Finset.card_range
alias Vl:=Finset.card_image_of_injective
alias Vn:=Finset.prod_eq_zero
alias Vo:=Fintype.prod_prod_type
alias Vp:=Set.mem_ofPred_eq
alias Vq:=Matrix.conjTranspose_eq_transpose_of_trivial
alias Vr:=Matrix.sum_apply
alias Vs:=norm_inv
alias Vt:=Fin.val_ne_of_ne
alias Vu:=not_or
alias Vv:=inv_one
alias Vw:=sub_ne_zero
alias Vx:=add_left_cancel
alias Vy:=Real.sin_sq_add_cos_sq
alias Vz:=Complex.ofReal_ne_zero
alias VA:=Equiv.apply_eq_iff_eq
alias VB:=Sum.inl_injective
alias VC:=Sum.inr_injective
alias VD:=Sum.inl.injEq
alias VE:=Sum.inr.injEq
alias VF:=inv_lt_one_of_one_lt₀
alias VG:=Prod.ext_iff
alias VH:=intervalIntegral.integral_smul
alias VI:=nhdsWithin_le_nhds
alias VJ:=isCompact_closedBall
alias VK:=isCompact_iff_compactSpace
alias VL:=ContinuousOn.union_of_isClosed
alias VM:=Matrix.mem_specialOrthogonalGroup_iff
alias VN:=Matrix.mem_unitaryGroup_iff'
alias VO:=Matrix.star_eq_conjTranspose
alias VP:=Matrix.fromCols_apply_inl
alias VQ:=Matrix.fromCols_apply_inr
alias VR:=Matrix.fromRows_apply_inl
alias VS:=Matrix.fromRows_apply_inr
alias VT:=Set.disjoint_left
alias VU:=Function.comp_apply
alias VV:=Finset.mem_filter
alias VW:=Equiv.sumCongr_apply
alias VX:=Int.cast_zero
alias VY:=Set.mem_univ
alias VZ:=Fin.sum_univ_one
alias Y0:=Fin.succ_ne_zero
alias Y1:=Complex.real_smul
alias Y2:=Set.uIcc_of_le
alias Y3:=Continuous.if_le
alias Y4:=ContinuousMap.restrict_apply
alias Y5:=ContinuousMap.const_apply
alias Y6:=Finset.prod_const_one
alias Y7:=Complex.normSq_eq_norm_sq
alias Y8:=Set.not_disjoint_iff
alias Y9:=Equiv.sum_comp
alias Ya:=Equiv.refl_apply
alias Yb:=Matrix.trace_one
alias Yc:=Set.mem_singleton_iff
alias Yd:=Nat.cast_nonneg
alias Ye:=Complex.exp_int_mul
alias Yf:=Complex.exp_add
alias Yg:=Matrix.neg_mul
alias Yh:=Fin.ext_iff
alias Yi:=Finset.sum_nonneg
alias Yj:=Set.mem_inter_iff
alias Yk:=Matrix.kroneckerMap_apply
alias Yl:=Real.cos_sq_add_sin_sq
alias Ym:=Complex.ofReal_neg
alias Yn:=ContinuousMap.exists_restrict_eq
alias Yo:=Equiv.symm_trans_apply
alias Yp:=Equiv.sumCongr_symm
alias Yq:=Matrix.trace_zero
alias Yr:=intervalIntegral.integral_const
alias Ys:=intervalIntegral.integral_add
alias Yt:=intervalIntegral.integral_sub
alias Yu:=intervalIntegral.integral_mul_const
alias Yv:=Complex.I_ne_zero
alias Yw:=intervalIntegral.integral_of_le
alias Yx:=intervalIntegral.integral_congr
alias Yy:=Matrix.adjugate_mul
alias Yz:=Complex.normSq_apply
alias YA:=Finset.sum_eq_zero_iff_of_nonneg
alias YB:=Metric.continuousAt_iff
alias YC:=Int.eq_one_or_neg_one_of_mul_eq_one
alias YD:=Matrix.mem_orthogonalGroup_iff
section
open scoped Matrix
lemma z2 {X m n:Type}[J5 X] {f:X->Ja m n J}:Continuous f ↔ ∀ i j,Continuous (fun x=>f x i j):=by
 constructor
 . intro a i j;exact(Jn j).comp ((Jn i).comp a)
 . intro h;exact Jm (fun i=>Jm (fun j=>h i j))
lemma zb {X:Type}[J5 X] {l m n:ℕ} {A:X->Ja (O l) (O m) J} {B:X->Ja (O m) (O n) J}(a:Continuous A) (b:Continuous B):Continuous (fun x=>A x*B x):=by rw[z2];intro i j;simp only[JC];refine Jp (univ:Finset (O m)) (fun k _=>?_);exact((z2.mp a) i k).mul ((z2.mp b) k j)
lemma qJ {X:Type}[J5 X] {n:ℕ} {A:X->J2 n}(a:Continuous A):Continuous (fun x=>(A x).det):=by have b:=z2.mp a;simp only[Matrix.det_apply];refine Jp (univ:Finset (Jg (O n))) (fun d _=>?_);have c:Continuous (fun x:X=>∏ i:O n,A x (d i) i):=Jw (univ:Finset (O n)) (fun i _=>b (d i) i);exact Jh.smul c
lemma wv {X:Type}[J5 X] {n:ℕ} {A:X->J2 n}(a:Continuous A):Continuous (fun x=>(A x).adjugate):=by
 rw[z2];intro i j;have b:=z2.mp a;simp only[Matrix.adjugate_apply]
 have d:Continuous (fun x=>(A x).updateRow j (Pi.single i 1)):=by
  rw[z2];intro r c
  by_cases f:r=j
  . subst f;simp only[Matrix.updateRow_self];exact Jh
  . simp only[Matrix.updateRow_ne f];exact b r c
 exact qJ d
lemma jE {X:Type}[J5 X] {n:ℕ} {A:X->J2 n}(b:Continuous A) (a:∀ x,(A x).det≠0):Continuous (fun x=>(A x)⁻¹):=by
 have c:(fun x=>(A x)⁻¹)=fun x=>(A x).det⁻¹•(A x).adjugate:=by funext x;rw[Matrix.inv_def,Ring.inverse_eq_inv']
 rw[c];exact((qJ b).inv₀ a).smul (wv b)
lemma zM {X:Type}[J5 X] {l m n o:Type}(b:m≃ l) (a:n≃ o) {A:X->Ja m n J}(c:Continuous A):Continuous (fun x=>reindex b a (A x)):=by rw[z2];intro i j;exact(z2.mp c) (b.symm i) (a.symm j)
lemma jK {X:Type}[J5 X] {l m n o:Type} {A:X->Ja n l J} {B:X->Ja n m J} {C:X->Ja o l J} {D:X->Ja o m J}(c:Continuous A) (d:Continuous B) (b:Continuous C) (a:Continuous D):Continuous (fun x=>fromBlocks (A x) (B x) (C x) (D x)):=by
 rw[z2];intro i j;rcases i with i | i <;> rcases j with j | j
 . exact(z2.mp c) i j
 . exact(z2.mp d) i j
 . exact(z2.mp b) i j
 . exact(z2.mp a) i j
lemma q9 {l m n f d g:Type}[J8 m][J8 d](c:l≃ f) (a:m≃ d) (b:n≃ g) (A:Ja l m J) (B:Ja m n J):reindex c a A*reindex a b B=reindex c b (A*B):=by ext i j;simp only[JC,JM,JL];rw[<- Y9 a];simp only[JX]
lemma kw {m n:Type}[J9 m][J9 n](e:m≃ n):reindex e e (1:Ja m m J)=1:=by
 ext i j;simp only[JM,JL,JF]
 by_cases h:i=j
 . subst h;simp
 . have b:e.symm i≠e.symm j:=fun a=>h (e.symm.injective a)
   simp[h,b]
def zs {d a b c:ℕ}(A:Ja (O d) (O b) J) (B:Ja (O d) (O c) J) (C:Ja (O a) (O b) J) (D:Ja (O a) (O c) J):Ja (O (d+a)) (O (b+c)) J:=reindex J3 J3 (fromBlocks A B C D)
lemma zI {g f a b c d:ℕ}(A:Ja (O g) (O a) J) (B:Ja (O g) (O b) J) (C:Ja (O f) (O a) J) (D:Ja (O f) (O b) J) (A':Ja (O a) (O c) J) (B':Ja (O a) (O d) J) (C':Ja (O b) (O c) J) (D':Ja (O b) (O d) J):zs A B C D*zs A' B' C' D'=zs (A*A'+B*C') (A*B'+B*D') (C*A'+D*C') (C*B'+D*D'):=by unfold zs;rw[q9,Matrix.fromBlocks_multiply]
lemma qS {b a:ℕ}:zs (1:J2 b) 0 0 (1:J2 a)=1:=by unfold zs;rw[Matrix.fromBlocks_one,kw]
lemma qW {X:Type}[J5 X] {d c a b:ℕ} {A:X->Ja (O d) (O a) J} {B:X->Ja (O d) (O b) J} {C:X->Ja (O c) (O a) J} {D:X->Ja (O c) (O b) J}(h:Continuous A) (i:Continuous B) (g:Continuous C) (f:Continuous D):Continuous (fun x=>zs (A x) (B x) (C x) (D x)):=zM _ _ (jK h i g f)
def z0 {d a b c:ℕ}(A:Ja (O d) (O b) J) (B:Ja (O a) (O c) J):Ja (O (d+a)) (O (b+c)) J:=zs A 0 0 B
lemma zi {d a b c:ℕ}(A:Ja (O d) (O b) J) (B:Ja (O a) (O c) J) (i:O (d+a)) (j:O (b+c)):z0 A B i j=
  match J3.symm i,J3.symm j with
  | inl i₁,inl j₁=>A i₁ j₁
  | inr i₂,inr j₂=>B i₂ j₂
  | _,_=>0:=by
 change fromBlocks A 0 0 B (J3.symm i) (J3.symm j)=_
 cases J3.symm i <;> cases J3.symm j <;> rfl
lemma zD {g f a b c d:ℕ}(A:Ja (O g) (O a) J) (B:Ja (O f) (O b) J) (A':Ja (O a) (O c) J) (B':Ja (O b) (O d) J):z0 A B*z0 A' B'=z0 (A*A') (B*B'):=by unfold z0;rw[zI];simp
lemma zJ {X:Type}[J5 X] {d c a b:ℕ} {A:X->Ja (O d) (O a) J} {B:X->Ja (O c) (O b) J}(f:Continuous A) (g:Continuous B):Continuous (fun x=>z0 (A x) (B x)):=qW f Jh Jh g
def qc {d b a c:ℕ}(A:Ja (O d) (O b) J) (B:Ja (O a) (O c) J):Ja (O (d*a)) (O (b*c)) J:=reindex J4 J4 (Matrix.kroneckerMap (·*·) A B)
lemma y7 {d b a c:ℕ}(A:Ja (O d) (O b) J) (B:Ja (O a) (O c) J) (i:O (d*a)) (j:O (b*c)):qc A B i j=A (J4.symm i).1 (J4.symm j).1*B (J4.symm i).2 (J4.symm j).2:=rfl
lemma xc {g a f d b c:ℕ}(A:Ja (O g) (O a) J) (B:Ja (O d) (O b) J) (C:Ja (O a) (O f) J) (D:Ja (O b) (O c) J):qc A B*qc C D=qc (A*C) (B*D):=by unfold qc;rw[q9];congr 1;ext⟨i₁,i₂⟩ ⟨j₁,j₂⟩;simp only[JC,Yk,Qp];rw[Qf];refine Qc rfl (fun h _=>?_);rw[Qe];refine Qc rfl (fun i _=>?_);ring
lemma vv {X:Type}[J5 X] {d a c b:ℕ} {A:X->Ja (O d) (O a) J} {B:X->Ja (O c) (O b) J}(f:Continuous A) (g:Continuous B):Continuous (fun x=>qc (A x) (B x)):=by refine zM _ _ ?_;rw[z2];intro ⟨h,i⟩ ⟨j,k⟩;exact((z2.mp f) h j).mul ((z2.mp g) i k)
def y1 {n m:ℕ}(e:O n≃ O m):Ja (O n) (O m) J:=fun i j=>if e i=j then 1 else 0
lemma xd {n m:ℕ}(e:O n≃ O m):y1 e*y1 e.symm=1:=by
 ext i j;simp only[JC,y1,JF];rw[Ql (e i)]
 . simp[JX]
 . intro k _ a;have:e i≠k:=a.symm;simp[this]
 . intro h;exact absurd (Qd (e i)) h
lemma kL {n m:ℕ}(e:O n≃ O m):y1 e.symm*y1 e=1:=by have:=xd e.symm;simpa using this
lemma jU {n m:ℕ}(e:O n≃ O m) (A:J2 m):y1 e*A*y1 e.symm=reindex e.symm e.symm A:=by
 ext i j;simp only[JC,y1,JM,JL,JZ];rw[Ql (e j)]
 . rw[Ql (e i)]
   . simp
   . intro k _ a;have:e i≠k:=a.symm;simp[this]
   . intro h;exact absurd (Qd (e i)) h
 . intro k _ a
   have:e.symm k≠j:=fun h=>a (by rw[<- h,JY])
   simp[this]
 . intro h;exact absurd (Qd (e j)) h
structure G2 (X:Type) [J5 X](n:ℕ) where
 val:C(X,J2 n)
 inv:C(X,J2 n)
 mul_inv:∀ x,val x*inv x=1
 inv_mul:∀ x,inv x*val x=1
namespace G2
variable {X Y:Type} [J5 X] [J5 Y]
def Z2 (n:ℕ):G2 X n where
 val:=const X 1
 inv:=const X 1
 mul_inv _:=by simp
 inv_mul _:=by simp
def symm {n:ℕ}(G:G2 X n):G2 X n where
 val:=G.inv
 inv:=G.val
 mul_inv:=G.inv_mul
 inv_mul:=G.mul_inv
def mul {n:ℕ}(G H:G2 X n):G2 X n where
 val:=⟨fun x=>G.val x*H.val x,zb G.val.continuous H.val.continuous⟩
 inv:=⟨fun x=>H.inv x*G.inv x,zb H.inv.continuous G.inv.continuous⟩
 mul_inv x:=by
  calc
   (G.val x*H.val x)*(H.inv x*G.inv x)
     = G.val x*(H.val x*H.inv x)*G.inv x:=by simp[JB]
   _ = G.val x*1*G.inv x:=by rw[H.mul_inv]
   _ = 1:=by simp[G.mul_inv]
 inv_mul x:=by
  calc
   (H.inv x*G.inv x)*(G.val x*H.val x)
     = H.inv x*(G.inv x*G.val x)*H.val x:=by simp[JB]
   _ = H.inv x*1*H.val x:=by rw[G.inv_mul]
   _ = 1:=by simp[H.inv_mul]
def comp {n:ℕ}(G:G2 X n) (f:C(Y,X)):G2 Y n where
 val:=G.val.comp f
 inv:=G.inv.comp f
 mul_inv y:=G.mul_inv (f y)
 inv_mul y:=G.inv_mul (f y)
def directSum {n m:ℕ}(G:G2 X n) (H:G2 X m):G2 X (n+m) where
 val:=⟨fun x=>z0 (G.val x) (H.val x),
  zJ G.val.continuous H.val.continuous⟩
 inv:=⟨fun x=>z0 (G.inv x) (H.inv x),
  zJ G.inv.continuous H.inv.continuous⟩
 mul_inv x:=by
  change z0 (G.val x) (H.val x)*z0 (G.inv x) (H.inv x)=1;rw[zD,G.mul_inv,H.mul_inv];exact qS
 inv_mul x:=by
  change z0 (G.inv x) (H.inv x)*z0 (G.val x) (H.val x)=1;rw[zD,G.inv_mul,H.inv_mul];exact qS
def ofDetNeZero {n:ℕ}(A:C(X,J2 n))
  (a:∀ x,(A x).det≠0):G2 X n where
 val:=A
 inv:=⟨fun x=>(A x)⁻¹,jE A.continuous a⟩
 mul_inv x:=Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr (a x))
 inv_mul x:=Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.mpr (a x))
lemma det_ne_zero {n:ℕ}(G:G2 X n) (x:X):(G.val x).det≠0:=Matrix.det_ne_zero_of_left_inverse (G.inv_mul x)
end G2
structure Id (X:Type) [J5 X] where
 n:ℕ
 P:C(X,J2 n)
 idem:∀ x,P x*P x=P x
namespace Id
variable {X Y Z:Type} [J5 X] [J5 Y] [J5 Z]
def Z0:Id X where
 n:=0
 P:=const X 0
 idem _:=by simp
def Z1:Id X where
 n:=1
 P:=const X 1
 idem _:=by simp
def t (k:ℕ):Id X where
 n:=k
 P:=const X 1
 idem _:=by simp
def zm (k:ℕ):Id X where
 n:=k
 P:=const X 0
 idem _:=by simp
def compl (A:Id X):Id X where
 n:=A.n
 P:=⟨fun x=>1-A.P x,Jh.sub A.P.continuous⟩
 idem x:=by
  change(1-A.P x)*(1-A.P x)=1-A.P x;simp only[sub_mul,mul_sub,one_mul,mul_one,A.idem x];abel
def add (A B:Id X):Id X where
 n:=A.n+B.n
 P:=⟨fun x=>z0 (A.P x) (B.P x),
  zJ A.P.continuous B.P.continuous⟩
 idem x:=by
  change z0 (A.P x) (B.P x)*z0 (A.P x) (B.P x)=z0 (A.P x) (B.P x);rw[zD,A.idem x,B.idem x]
def mul (A B:Id X):Id X where
 n:=A.n*B.n
 P:=⟨fun x=>qc (A.P x) (B.P x),
  vv A.P.continuous B.P.continuous⟩
 idem x:=by
  change qc (A.P x) (B.P x)*qc (A.P x) (B.P x)=qc (A.P x) (B.P x);rw[xc,A.idem x,B.idem x]
def pullback (f:C(Y,X)) (A:Id X):Id Y where
 n:=A.n
 P:=A.P.comp f
 idem y:=A.idem (f y)
end Id
def IE {X:Type}[J5 X](A B:Id X):Prop:=∃ (U:C(X,Ja (O A.n) (O B.n) J)) (V:C(X,Ja (O B.n) (O A.n) J)),(∀ x,U x*V x=A.P x)/\(∀ x,V x*U x=B.P x)
namespace IE
variable {X Y:Type} [J5 X] [J5 Y]
lemma Z3 (A:Id X):IE A A:=⟨A.P,A.P,A.idem,A.idem⟩
lemma symm {A B:Id X}(h:IE A B):IE B A:=by rcases h with ⟨U,V,a,b⟩;exact ⟨V,U,b,a⟩
lemma trans {A B C:Id X}(a:IE A B) (b:IE B C):IE A C:=by
 rcases a with ⟨c,d,j,h⟩;rcases b with ⟨f,g,i,k⟩
 refine ⟨⟨fun x=>c x*f x,zb c.continuous f.continuous⟩,
       ⟨fun x=>g x*d x,zb g.continuous d.continuous⟩,?_,?_⟩
 . intro x
   calc
    (c x*f x)*(g x*d x)
      = c x*(f x*g x)*d x:=by simp[JB]
    _ = c x*(d x*c x)*d x:=by rw[i,h]
    _ = (c x*d x)*(c x*d x):=by simp[JB]
    _ = A.P x:=by rw[j,A.idem]
 . intro x
   calc
    (g x*d x)*(c x*f x)
      = g x*(d x*c x)*f x:=by simp[JB]
    _ = g x*(f x*g x)*f x:=by rw[h,i]
    _ = (g x*f x)*(g x*f x):=by simp[JB]
    _ = C.P x:=by rw[k,C.idem]
lemma pullback (f:C(Y,X)) {A B:Id X}(h:IE A B):IE (A.pullback f) (B.pullback f):=by rcases h with ⟨U,V,a,b⟩;exact ⟨U.comp f,V.comp f,fun y=>a (f y),fun y=>b (f y)⟩
lemma add {c b d a:Id X}(g:IE c d) (f:IE b a):IE (c.add b) (d.add a):=by
 rcases g with ⟨h,i,m,n⟩;rcases f with ⟨j,k,p,q⟩
 refine ⟨⟨fun x=>z0 (h x) (j x),
     zJ h.continuous j.continuous⟩,
    ⟨fun x=>z0 (i x) (k x),
     zJ i.continuous k.continuous⟩,?_,?_⟩
 . intro x;change z0 (h x) (j x)*z0 (i x) (k x)=z0 (c.P x) (b.P x);rw[zD,m,p]
 . intro x;change z0 (i x) (k x)*z0 (h x) (j x)=z0 (d.P x) (a.P x);rw[zD,n,q]
lemma mul {c b d a:Id X}(g:IE c d) (f:IE b a):IE (c.mul b) (d.mul a):=by
 rcases g with ⟨h,i,m,n⟩;rcases f with ⟨j,k,p,q⟩
 refine ⟨⟨fun x=>qc (h x) (j x),
     vv h.continuous j.continuous⟩,
    ⟨fun x=>qc (i x) (k x),
     vv i.continuous k.continuous⟩,?_,?_⟩
 . intro x;change qc (h x) (j x)*qc (i x) (k x)=qc (c.P x) (b.P x);rw[xc,m,p]
 . intro x;change qc (i x) (k x)*qc (h x) (j x)=qc (d.P x) (a.P x);rw[xc,n,q]
lemma og {A B:Id X}(a:A.n=B.n) (G:G2 X A.n) (h:∀ x,B.P x=reindex (Equiv.cast (congrArg O a)) (Equiv.cast (congrArg O a)) (G.inv x*A.P x*G.val x)):IE A B:=by
 cases A with
 | mk nA PA hPA=>
 cases B with
 | mk nB PB hPB=>
 dsimp only at a;subst a;have b:∀ x,PB x=G.inv x*PA x*G.val x:=(by intro x;simpa using h x)
 refine ⟨⟨fun x=>PA x*G.val x,zb PA.continuous G.val.continuous⟩,
       ⟨fun x=>G.inv x*PA x,zb G.inv.continuous PA.continuous⟩,
       ?_,?_⟩
 . intro x
   calc
    (PA x*G.val x)*(G.inv x*PA x)
      = PA x*(G.val x*G.inv x)*PA x:=by simp[JB]
    _ = PA x*1*PA x:=by rw[G.mul_inv]
    _ = PA x:=by simp[hPA]
 . intro x
   calc
    (G.inv x*PA x)*(PA x*G.val x)
      = G.inv x*(PA x*PA x)*G.val x:=by simp[JB]
    _ = G.inv x*PA x*G.val x:=by rw[hPA]
    _ = PB x:=(b x).symm
lemma op {A B:Id X}(e:O A.n≃ O B.n) (h:∀ x i j,A.P x i j=B.P x (e i) (e j)):IE A B:=by
 have a:∀ x,y1 e*B.P x*y1 e.symm=A.P x:=by intro x;rw[jU];ext i j;exact(h x i j).symm
 refine ⟨⟨fun x=>A.P x*y1 e,zb A.P.continuous Jh⟩,
       ⟨fun x=>y1 e.symm*A.P x,zb Jh A.P.continuous⟩,
       ?_,?_⟩
 . intro x
   calc
    (A.P x*y1 e)*(y1 e.symm*A.P x)
      = A.P x*(y1 e*y1 e.symm)*A.P x:=by simp[JB]
    _ = A.P x*1*A.P x:=by rw[xd]
    _ = A.P x:=by simp[A.idem]
 . intro x
   calc
    (y1 e.symm*A.P x)*(A.P x*y1 e)
      = y1 e.symm*(A.P x*A.P x)*y1 e:=by simp[JB]
    _ = y1 e.symm*(y1 e*B.P x*y1 e.symm)*y1 e:=by
       rw[A.idem,a]
    _ = (y1 e.symm*y1 e)*B.P x*(y1 e.symm*y1 e):=by
       simp[JB]
    _ = B.P x:=by rw[kL];simp
lemma ofOrthogonalSumSame {n:ℕ}(PA PB PC:C(X,J2 n)) (b:∀ x,PA x*PA x=PA x) (a:∀ x,PB x*PB x=PB x) (g:∀ x,PC x*PC x=PC x) (d:∀ x,PA x*PB x=0) (f:∀ x,PB x*PA x=0) (c:∀ x,PC x=PA x+PB x):IE ⟨n,PC,g⟩ ((Id.mk n PA b).add ⟨n,PB,a⟩):=by
 let h:X->Ja (O n) (O (n+n)) J:=fun x=>reindex (Jf _) J3 (Matrix.fromCols (PA x) (PB x))
 let k:X->Ja (O (n+n)) (O n) J:=fun x=>reindex J3 (Jf _) (Matrix.fromRows (PA x) (PB x))
 have m:Continuous h:=by
   refine zM _ _ ?_;rw[z2];intro i j;rcases j with j | j
   . exact(z2.mp PA.continuous) i j
   . exact(z2.mp PB.continuous) i j
 have p:Continuous k:=by
   refine zM _ _ ?_;rw[z2];intro i j;rcases i with i | i
   . exact(z2.mp PA.continuous) i j
   . exact(z2.mp PB.continuous) i j
 refine ⟨⟨h,m⟩,⟨k,p⟩,?_,?_⟩
 . intro x
   change h x*k x=PC x;rw[c x];dsimp only[h,k];rw[q9]
   have q:Matrix.fromCols (PA x) (PB x)*Matrix.fromRows (PA x) (PB x)=
      PA x+PB x:=by
     ext i j;simp only[JC,Qo,VP,VQ,VR,VS,JJ];change(PA x*PA x) i j+(PB x*PB x) i j=PA x i j+PB x i j;rw[b,a]
   exact q
 . intro x
   change k x*h x=z0 (PA x) (PB x);dsimp only[h,k,z0,zs];rw[q9];congr 1;ext i j;rcases i with i | i <;> rcases j with j | j
   . change(PA x*PA x) i j=PA x i j;rw[b]
   . change(PA x*PB x) i j=0;rw[d];rfl
   . change(PB x*PA x) i j=0;rw[f];rfl
   . change(PB x*PB x) i j=PB x i j;rw[a]
lemma add_compl_equiv_triv (A:Id X):IE (A.add A.compl) (Id.t A.n):=by
 refine IE.symm ?_
 exact ofOrthogonalSumSame A.P A.compl.P (Id.t A.n).P A.idem A.compl.idem (Id.t A.n).idem
  (fun x=>by change A.P x*(1-A.P x)=0;rw[mul_sub,_root_.mul_one,A.idem,sub_self])
  (fun x=>by change(1-A.P x)*A.P x=0;rw[sub_mul,_root_.one_mul,A.idem,sub_self])
  (fun x=>by change(1:J2 A.n)=A.P x+(1-A.P x);abel)
lemma add_zeroMat_equiv (A:Id X) (k:ℕ):IE (A.add (Id.zm k)) A:=by
 let a:X->Ja (O (A.n+k)) (O A.n) J:=fun x=>reindex J3 (Jf _) (Matrix.fromRows (A.P x) 0)
 let b:X->Ja (O A.n) (O (A.n+k)) J:=fun x=>reindex (Jf _) J3 (Matrix.fromCols (A.P x) 0)
 have c:Continuous a:=by
   refine zM _ _ ?_;rw[z2];intro i j;rcases i with i | i
   . exact(z2.mp A.P.continuous) i j
   . exact Jh
 have d:Continuous b:=by
   refine zM _ _ ?_;rw[z2];intro i j;rcases j with j | j
   . exact(z2.mp A.P.continuous) i j
   . exact Jh
 refine ⟨⟨a,c⟩,⟨b,d⟩,?_,?_⟩
 . intro x
   change a x*b x=z0 (A.P x) (0:J2 k);dsimp only[a,b,z0,zs];rw[q9];congr 1;ext i j;rcases i with i | i <;> rcases j with j | j
   . change(A.P x*A.P x) i j=A.P x i j;rw[A.idem]
   . simp[JC]
   . simp[JC]
   . simp[JC]
 . intro x;change b x*a x=A.P x;dsimp only[a,b];rw[q9];ext i j;simp only[JM,Equiv.refl_symm,JL,JC,Qo,VP,VQ,VR,VS,JI,mul_zero,Qh,add_zero];change(A.P x*A.P x) i j=A.P x i j;rw[A.idem]
lemma ac (A B:Id X):IE (A.add B) (B.add A):=by
 let e:O (A.n+B.n)≃ O (B.n+A.n):=J3.symm.trans ((Equiv.sumComm (O A.n) (O B.n)).trans J3);refine op e ?_;intro x (i:O (A.n+B.n)) (j:O (A.n+B.n));change z0 (A.P x) (B.P x) i j=z0 (B.P x) (A.P x) (e i) (e j);rw[zi,zi]
 have a:∀ k,J3.symm (e k)=
   (Equiv.sumComm (O A.n) (O B.n)) (J3.symm k):=by
  intro k;simp[e]
 rw[a i,a j]
 cases J3.symm i <;> cases J3.symm j <;> rfl
lemma aa (A B C:Id X):IE ((A.add B).add C) (A.add (B.add C)):=by
 let e:O ((A.n+B.n)+C.n)≃ O (A.n+(B.n+C.n)):=(J3.symm.trans (sumCongr J3.symm (Jf _))).trans
     ((Equiv.sumAssoc (O A.n) (O B.n) (O C.n)).trans ((sumCongr (Jf _) J3).trans J3))
 refine op e ?_;intro x (i:O ((A.n+B.n)+C.n)) (j:O ((A.n+B.n)+C.n));change z0 (z0 (A.P x) (B.P x)) (C.P x) i j=z0 (A.P x) (z0 (B.P x) (C.P x)) (e i) (e j);rw[zi,zi]
 have d:∀ k (i₁:O (A.n+B.n)) (a:O A.n),J3.symm k=inl i₁->J3.symm i₁=inl a ->
     J3.symm (e k)=inl a:=by
   intro k i₁ a s r;simp only[e,Q0,JX,VW,s,Vc,r,Equiv.sumAssoc_apply_inl_inl,Ya]
 have f:∀ k (i₁:O (A.n+B.n)) (b:O B.n),J3.symm k=inl i₁->J3.symm i₁=inr b ->
     J3.symm (e k)=inr (J3 (inl b)):=by
   intro k i₁ b s r;simp only[e,Q0,JX,VW,s,Vc,r,Equiv.sumAssoc_apply_inl_inr,Vd]
 have h:∀ k (c:O C.n),J3.symm k=inr c ->
     J3.symm (e k)=inr (J3 (inr c)):=by
   intro k c s;simp only[e,Q0,JX,VW,s,Vd,Ya,Equiv.sumAssoc_apply_inr]
 rcases s:J3.symm i with i₁ | t
 . rcases r:J3.symm i₁ with u | v
   . rw[d i i₁ u s r]
     rcases h3:J3.symm j with g | m
     . rcases h4:J3.symm g with p | q
       . rw[d j g p h3 h4];dsimp only;rw[zi,r,h4]
       . rw[f j g q h3 h4];dsimp only;rw[zi,r,h4]
     . rw[h j m h3]
   . rw[f i i₁ v s r]
     rcases h3:J3.symm j with g | m
     . rcases h4:J3.symm g with p | q
       . rw[d j g p h3 h4];dsimp only;rw[zi,r,h4]
       . rw[f j g q h3 h4];dsimp only;rw[zi,zi,r,h4,JX,JX]
     . rw[h j m h3];dsimp only;rw[zi,JX,JX]
 . rw[h i t s]
   rcases h3:J3.symm j with g | m
   . rcases h4:J3.symm g with p | q
     . rw[d j g p h3 h4]
     . rw[f j g q h3 h4];dsimp only;rw[zi,JX,JX]
   . rw[h j m h3];dsimp only;rw[zi,JX,JX]
lemma add_zero (A:Id X):IE (A.add Id.Z0) A:=add_zeroMat_equiv A 0
lemma zero_add (A:Id X):IE (Id.Z0.add A) A:=(ac Id.Z0 A).trans (add_zero A)
lemma triv_add (k m:ℕ):IE ((Id.t k:Id X).add (Id.t m)) (Id.t (k+m)):=by refine op (Jf _) (fun x i j=>?_);change z0 (1:J2 k) (1:J2 m) i j=(1:Ja (O (k+m)) (O (k+m)) J) i j;change zs (1:J2 k) 0 0 (1:J2 m) i j=_;rw[qS]
lemma mul_comm (A B:Id X):IE (A.mul B) (B.mul A):=by
 let e:O (A.n*B.n)≃ O (B.n*A.n):=J4.symm.trans ((Equiv.prodComm (O A.n) (O B.n)).trans J4);refine op e ?_;intro x (i:O (A.n*B.n)) (j:O (A.n*B.n));change qc (A.P x) (B.P x) i j=qc (B.P x) (A.P x) (e i) (e j);rw[y7,y7]
 have a:∀ k,J4.symm (e k)=
   (Equiv.prodComm (O A.n) (O B.n)) (J4.symm k):=by
  intro k;simp[e]
 rw[a i,a j];simp only[Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap];ring
lemma mul_assoc (A B C:Id X):IE ((A.mul B).mul C) (A.mul (B.mul C)):=by
 let e:O ((A.n*B.n)*C.n)≃ O (A.n*(B.n*C.n)):=(J4.symm.trans (prodCongr J4.symm (Jf _))).trans
   ((Equiv.prodAssoc (O A.n) (O B.n) (O C.n)).trans ((prodCongr (Jf _) J4).trans J4))
 refine op e ?_;intro x (i:O ((A.n*B.n)*C.n)) (j:O ((A.n*B.n)*C.n));change qc (qc (A.P x) (B.P x)) (C.P x) i j=qc (A.P x) (qc (B.P x) (C.P x)) (e i) (e j);rw[y7,y7,y7,y7]
 have a:∀ k,J4.symm (e k)=((J4.symm (J4.symm k).1).1,J4 ((J4.symm (J4.symm k).1).2,
    (J4.symm k).2)):=by
  intro k;dsimp only[e];rw[Q0,Q0,Q0,JX];rfl
 rw[a i,a j];simp only[JX];ring
lemma one_mul (A:Id X):IE (Id.Z1.mul A) A:=by let e:O (1*A.n)≃ O A.n:=J4.symm.trans (Equiv.uniqueProd (O A.n) (O 1));refine op e ?_;intro x (i:O (1*A.n)) (j:O (1*A.n));change qc (1:J2 1) (A.P x) i j=A.P x (e i) (e j);rw[y7];have a:(J4.symm i).1=(0:O 1):=UT _ _;have b:(J4.symm j).1=(0:O 1):=UT _ _;have c:e i=(J4.symm i).2:=rfl;have d:e j=(J4.symm j).2:=rfl;rw[a,b,c,d];simp
lemma mul_add (A B C:Id X):IE (A.mul (B.add C)) ((A.mul B).add (A.mul C)):=by
 let e:O (A.n*(B.n+C.n))≃ O (A.n*B.n+A.n*C.n):=(J4.symm.trans (prodCongr (Jf _) J3.symm)).trans
    ((Equiv.prodSumDistrib (O A.n) (O B.n) (O C.n)).trans ((sumCongr J4 J4).trans J3))
 refine op e ?_;intro x (i:O (A.n*(B.n+C.n))) (j:O (A.n*(B.n+C.n)));change qc (A.P x) (z0 (B.P x) (C.P x)) i j=z0 (qc (A.P x) (B.P x)) (qc (A.P x) (C.P x)) (e i) (e j);rw[y7,zi,zi]
 have a:∀ k (b:O B.n),J3.symm (J4.symm k).2=inl b ->
    J3.symm (e k)=inl (J4 ((J4.symm k).1,b)):=by
   intro k b f;dsimp only[e];rw[Q0,Q0,Q0,JX];change(sumCongr J4 J4) ((Equiv.prodSumDistrib (O A.n) (O B.n) (O C.n)) ((J4.symm k).1,J3.symm (J4.symm k).2))=_;rw[f];rfl
 have d:∀ k (c:O C.n),J3.symm (J4.symm k).2=inr c ->
    J3.symm (e k)=inr (J4 ((J4.symm k).1,c)):=by
   intro k c f;dsimp only[e];rw[Q0,Q0,Q0,JX];change(sumCongr J4 J4) ((Equiv.prodSumDistrib (O A.n) (O B.n) (O C.n)) ((J4.symm k).1,J3.symm (J4.symm k).2))=_;rw[f];rfl
 rcases hi:J3.symm (J4.symm i).2 with g | h <;>
   rcases hj:J3.symm (J4.symm j).2 with m | p
 . rw[a i g hi,a j m hj];dsimp only;rw[y7,JX,JX]
 . rw[a i g hi,d j p hj];dsimp only;rw[mul_zero]
 . rw[d i h hi,a j m hj];dsimp only;rw[mul_zero]
 . rw[d i h hi,d j p hj];dsimp only;rw[y7,JX,JX]
lemma exists_glConj {A B:Id X}(h:IE A B):∃ G:G2 X (A.n+B.n),∀ x,G.val x*z0 (A.P x) (0:J2 B.n)*G.inv x=z0 (0:J2 A.n) (B.P x):=by
 rcases h with ⟨U,V,j,k⟩
 let b:C(X,Ja (O A.n) (O B.n) J):=⟨fun x=>A.P x*U x*B.P x,
   zb (zb A.P.continuous U.continuous) B.P.continuous⟩
 let a:C(X,Ja (O B.n) (O A.n) J):=⟨fun x=>B.P x*V x*A.P x,
   zb (zb B.P.continuous V.continuous) A.P.continuous⟩
 have i:∀ x,b x*a x=A.P x:=by
  intro x;change(A.P x*U x*B.P x)*(B.P x*V x*A.P x)=A.P x
  calc
   (A.P x*U x*B.P x)*(B.P x*V x*A.P x)
     = A.P x*U x*(B.P x*B.P x)*V x*A.P x:=by simp[JB]
   _ = A.P x*U x*(V x*U x)*V x*A.P x:=by rw[B.idem,k]
   _ = A.P x*(U x*V x)*(U x*V x)*A.P x:=by simp[JB]
   _ = A.P x*A.P x*A.P x*A.P x:=by rw[j]
   _ = A.P x:=by simp[A.idem]
 have f:∀ x,a x*b x=B.P x:=by
  intro x;change(B.P x*V x*A.P x)*(A.P x*U x*B.P x)=B.P x
  calc
   (B.P x*V x*A.P x)*(A.P x*U x*B.P x)
     = B.P x*V x*(A.P x*A.P x)*U x*B.P x:=by simp[JB]
   _ = B.P x*V x*(U x*V x)*U x*B.P x:=by rw[A.idem,j]
   _ = B.P x*(V x*U x)*(V x*U x)*B.P x:=by simp[JB]
   _ = B.P x*B.P x*B.P x*B.P x:=by rw[k]
   _ = B.P x:=by simp[B.idem]
 have m:∀ x,A.P x*b x=b x:=fun x=>by change A.P x*(A.P x*U x*B.P x)=A.P x*U x*B.P x;rw[<- JB,<- JB,A.idem]
 have p:∀ x,b x*B.P x=b x:=fun x=>by change(A.P x*U x*B.P x)*B.P x=A.P x*U x*B.P x;rw[JB,B.idem]
 have q:∀ x,B.P x*a x=a x:=fun x=>by change B.P x*(B.P x*V x*A.P x)=B.P x*V x*A.P x;rw[<- JB,<- JB,B.idem]
 have d:∀ x,a x*A.P x=a x:=fun x=>by change(B.P x*V x*A.P x)*A.P x=B.P x*V x*A.P x;rw[JB,A.idem]
 let c:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>zs (1-A.P x) (b x) (a x) (1-B.P x),
   qW (Jh.sub A.P.continuous) b.continuous
     a.continuous (Jh.sub B.P.continuous)⟩
 have g:∀ x,c x*c x=1:=by intro x;change zs (1-A.P x) (b x) (a x) (1-B.P x)*zs (1-A.P x) (b x) (a x) (1-B.P x)=1;rw[zI];have r:(1-A.P x)*(1-A.P x)+b x*a x=1:=(by simp only[sub_mul,mul_sub,_root_.one_mul,_root_.mul_one,A.idem,i];abel);have s:(1-A.P x)*b x+b x*(1-B.P x)=0:=(by rw[JV,JS,JW,JR,m,p];abel);have t:a x*(1-A.P x)+(1-B.P x)*a x=0:=(by rw[JW,JR,JV,JS,d,q];abel);have u:a x*b x+(1-B.P x)*(1-B.P x)=1:=(by simp only[sub_mul,mul_sub,_root_.one_mul,_root_.mul_one,B.idem,f];abel);rw[r,s,t,u];exact qS
 refine ⟨⟨c,c,g,g⟩,fun x=>?_⟩;change zs (1-A.P x) (b x) (a x) (1-B.P x)*zs (A.P x) 0 0 0*zs (1-A.P x) (b x) (a x) (1-B.P x)=zs 0 0 0 (B.P x);rw[zI,zI];have v:(1-A.P x)*A.P x=0:=(by rw[JV,JS,A.idem,sub_self]);have w:a x*(1-A.P x)=0:=(by rw[JW,JR,d,sub_self]);simp[v,d,f,w]
end IE
def vd {X:Type}[J5 X](p q:Id X×Id X):Prop:=∃ k:ℕ,IE ((p.1.add q.2).add (Id.t k)) ((q.1.add p.2).add (Id.t k))
lemma z0J {X:Type}[J5 X](p:Id X×Id X):vd p p:=⟨0,IE.Z3 _⟩
lemma z0K {X:Type}[J5 X] {p q:Id X×Id X}(h:vd p q):vd q p:=by rcases h with ⟨k,a⟩;exact ⟨k,a.symm⟩
lemma x7 {X:Type}[J5 X] {p q r:Id X×Id X}(f:vd p q) (g:vd q r):vd p r:=by
 rcases f with ⟨i,v⟩;rcases g with ⟨h,w⟩;have x:=v.add w
 have j:∀(a b c d:Id X),IE (((a.add b).add (Id.t i)).add ((c.add d).add (Id.t h)))
    ((a.add d).add ((c.add b).add (Id.t (i+h)))):=by
  intro a b c d;have E:=(IE.aa a b (Id.t i)).add (IE.aa c d (Id.t h));have y:=IE.aa a (b.add (Id.t i)) (c.add (d.add (Id.t h)));have W:IE (c.add (d.add (Id.t h))) (d.add (c.add (Id.t h))):=((IE.aa _ _ _).symm.trans ((IE.ac c d).add (IE.Z3 _))).trans (IE.aa _ _ _);have R:IE ((b.add (Id.t i)).add (d.add (c.add (Id.t h)))) (d.add ((b.add (Id.t i)).add (c.add (Id.t h)))):=((IE.aa _ _ _).symm.trans ((IE.ac _ d).add (IE.Z3 _))).trans (IE.aa _ _ _)
  have D:IE ((b.add (Id.t i)).add (c.add (Id.t h)))
    ((c.add b).add ((Id.t i).add (Id.t h))):=by
   have H:=IE.aa b (Id.t i) (c.add (Id.t h));have M:IE ((Id.t i).add (c.add (Id.t h))) (c.add ((Id.t i).add (Id.t h))):=((IE.aa _ _ _).symm.trans ((IE.ac _ c).add (IE.Z3 _))).trans (IE.aa _ _ _)
   have Q:IE (b.add (c.add ((Id.t i).add (Id.t h)))) ((c.add b).add ((Id.t i).add (Id.t h))):=(IE.aa _ _ _).symm.trans
     ((IE.ac b c).add (IE.Z3 _))
   exact H.trans (((IE.Z3 _).add M).trans Q)
  have P:=(((IE.Z3 _).add W).trans R).trans ((IE.Z3 _).add D);exact((E.trans (y.trans ((IE.Z3 _).add P))).trans (IE.aa _ _ _).symm).trans ((IE.Z3 _).add ((IE.Z3 _).add (IE.triv_add i h)))
 have S:=j p.1 q.2 q.1 r.2
 have U:IE (((q.1.add p.2).add (Id.t i)).add ((r.1.add q.2).add (Id.t h)))
   ((r.1.add p.2).add ((q.1.add q.2).add (Id.t (i+h)))):=by
  have V:IE (((q.1.add p.2).add (Id.t i)).add ((r.1.add q.2).add (Id.t h))) (((p.2.add q.1).add (Id.t i)).add ((q.2.add r.1).add (Id.t h))):=((IE.ac q.1 p.2).add (IE.Z3 _)).add
    ((IE.ac r.1 q.2).add (IE.Z3 _))
  exact(V.trans (j p.2 q.1 q.2 r.1)).trans ((IE.ac p.2 r.1).add ((IE.ac q.2 q.1).add (IE.Z3 _)))
 have z:IE ((p.1.add r.2).add ((q.1.add q.2).add (Id.t (i+h)))) ((r.1.add p.2).add ((q.1.add q.2).add (Id.t (i+h)))):=(S.symm.trans x).trans U;have m:=z.add (IE.Z3 (q.1.add q.2).compl)
 have k:IE (((q.1.add q.2).add (Id.t (i+h))).add (q.1.add q.2).compl)
   (Id.t ((q.1.add q.2).n+(i+h))):=by
  have y:IE (((q.1.add q.2).add (Id.t (i+h))).add (q.1.add q.2).compl) (((q.1.add q.2).add (q.1.add q.2).compl).add (Id.t (i+h))):=(IE.aa _ _ _).trans
    (((IE.Z3 _).add (IE.ac _ _)).trans (IE.aa _ _ _).symm)
  exact(y.trans ((IE.add_compl_equiv_triv _).add (IE.Z3 _))).trans (IE.triv_add _ _)
 refine ⟨(q.1.add q.2).n+(i+h),?_⟩;have u:IE ((p.1.add r.2).add (Id.t ((q.1.add q.2).n+(i+h)))) (((p.1.add r.2).add ((q.1.add q.2).add (Id.t (i+h)))).add (q.1.add q.2).compl):=((IE.Z3 _).add k.symm).trans (IE.aa _ _ _).symm;have s:IE (((r.1.add p.2).add ((q.1.add q.2).add (Id.t (i+h)))).add (q.1.add q.2).compl) ((r.1.add p.2).add (Id.t ((q.1.add q.2).n+(i+h)))):=(IE.aa _ _ _).trans ((IE.Z3 _).add k);exact(u.trans m).trans s
def z04 (X:Type) [J5 X]:Setoid (Id X×Id X) where
 r:=vd
 iseqv:=⟨z0J,z0K,x7⟩
def K (X:Type) [J5 X]:Type:=Quotient (z04 X)
namespace K
variable {X Y Z:Type} [J5 X] [J5 Y] [J5 Z]
def mk (A B:Id X):K X:=Quotient.mk (z04 X) (A,B)
def e (A:Id X):K X:=mk A Id.Z0
lemma kb (u:K X):∃ A B:Id X,u=mk A B:=by rcases Q9 u with ⟨⟨A,B⟩,h⟩;exact ⟨A,B,h.symm⟩
lemma kt {A B C D:Id X}:mk A B=mk C D ↔ ∃ k:ℕ,IE ((A.add D).add (Id.t k)) ((C.add B).add (Id.t k)):=Quotient.eq (r:=z04 X)
lemma T {A B:Id X}(h:IE A B):e A=e B:=by rw[e,e,kt];exact ⟨0,(h.add (IE.Z3 _)).add (IE.Z3 _)⟩
lemma kh {A B:Id X}:e A=e B ↔ ∃ k:ℕ,IE (A.add (Id.t k)) (B.add (Id.t k)):=by
 rw[e,e,kt];constructor
 . rintro⟨k,a⟩;refine ⟨k,?_⟩;exact(((IE.add_zero A).symm.add (IE.Z3 _)).trans a).trans ((IE.add_zero B).add (IE.Z3 _))
 . rintro⟨k,a⟩;refine ⟨k,?_⟩;exact(((IE.add_zero A).add (IE.Z3 _)).trans a).trans ((IE.add_zero B).symm.add (IE.Z3 _))
lemma add_wd {h g i f:Id X×Id X}(j:vd h i) (k:vd g f):vd (h.1.add g.1,h.2.add g.2) (i.1.add f.1,i.2.add f.2):=by
 rcases j with ⟨m,q⟩;rcases k with ⟨n,r⟩;have s:=q.add r
 have p:∀(a b c d:Id X),IE (((a.add b).add (Id.t m)).add ((c.add d).add (Id.t n)))
    (((a.add c).add (b.add d)).add (Id.t (m+n))):=by
  intro a b c d;have u:=(IE.aa a b (Id.t m)).add (IE.aa c d (Id.t n));have v:=IE.aa a (b.add (Id.t m)) (c.add (d.add (Id.t n)));have w:IE ((b.add (Id.t m)).add (c.add (d.add (Id.t n)))) (c.add ((b.add (Id.t m)).add (d.add (Id.t n)))):=((IE.aa _ _ _).symm.trans ((IE.ac _ c).add (IE.Z3 _))).trans (IE.aa _ _ _)
  have x:IE ((b.add (Id.t m)).add (d.add (Id.t n)))
    ((b.add d).add ((Id.t m).add (Id.t n))):=by
   have y:=IE.aa b (Id.t m) (d.add (Id.t n));have z:IE ((Id.t m).add (d.add (Id.t n))) (d.add ((Id.t m).add (Id.t n))):=((IE.aa _ _ _).symm.trans ((IE.ac _ d).add (IE.Z3 _))).trans (IE.aa _ _ _);exact(y.trans ((IE.Z3 _).add z)).trans (IE.aa _ _ _).symm
  have E:=(v.trans ((IE.Z3 _).add (w.trans ((IE.Z3 _).add x)))).trans
   (IE.aa _ _ _).symm
  exact((u.trans E).trans (IE.aa _ _ _).symm).trans ((IE.Z3 _).add (IE.triv_add m n))
 exact ⟨m+n,((p _ _ _ _).symm.trans s).trans (p _ _ _ _)⟩
lemma neg_wd {p q:Id X×Id X}(h:vd p q):vd (p.2,p.1) (q.2,q.1):=by rcases h with ⟨k,a⟩;refine ⟨k,?_⟩;exact(((IE.ac p.2 q.1).add (IE.Z3 _)).trans a.symm).trans ((IE.ac p.1 q.2).add (IE.Z3 _))
lemma mul_left_wd (A:Id X) {p q:Id X×Id X}(h:vd p q):vd (A.mul p.1,A.mul p.2) (A.mul q.1,A.mul q.2):=by
 rcases h with ⟨k,d⟩;have a:=(IE.Z3 A).mul d
 have dist:∀(B C:Id X),IE (A.mul ((B.add C).add (Id.t k)))
   (((A.mul B).add (A.mul C)).add (A.mul (Id.t k))):=by
  intro B C;exact(IE.mul_add A (B.add C) (Id.t k)).trans ((IE.mul_add A B C).add (IE.Z3 _))
 have b:IE (((A.mul p.1).add (A.mul q.2)).add (A.mul (Id.t k))) (((A.mul q.1).add (A.mul p.2)).add (A.mul (Id.t k))):=((dist p.1 q.2).symm.trans a).trans (dist q.1 p.2);have c:=b.add (IE.Z3 (A.mul (Id.t k)).compl);refine ⟨(A.mul (Id.t k)).n,?_⟩;exact(((IE.aa _ _ _).trans ((IE.Z3 _).add (IE.add_compl_equiv_triv _))).symm.trans (c.trans ((IE.aa _ _ _).trans ((IE.Z3 _).add (IE.add_compl_equiv_triv _)))))
lemma mul_comm_rel (p q:Id X×Id X):vd ((p.1.mul q.1).add (p.2.mul q.2),(p.1.mul q.2).add (p.2.mul q.1)) ((q.1.mul p.1).add (q.2.mul p.2),(q.1.mul p.2).add (q.2.mul p.1)):=by refine ⟨0,?_⟩;have a:IE ((p.1.mul q.1).add (p.2.mul q.2)) ((q.1.mul p.1).add (q.2.mul p.2)):=(IE.mul_comm p.1 q.1).add (IE.mul_comm p.2 q.2);have b:IE ((p.1.mul q.2).add (p.2.mul q.1)) ((q.1.mul p.2).add (q.2.mul p.1)):=((IE.mul_comm p.1 q.2).add (IE.mul_comm p.2 q.1)).trans (IE.ac _ _);exact(a.add b.symm).add (IE.Z3 _)
lemma mul_wd {b d c a:Id X×Id X}(f:vd b c) (g:vd d a):vd ((b.1.mul d.1).add (b.2.mul d.2),(b.1.mul d.2).add (b.2.mul d.1)) ((c.1.mul a.1).add (c.2.mul a.2),(c.1.mul a.2).add (c.2.mul a.1)):=by have i:vd ((b.1.mul d.1).add (b.2.mul d.2),(b.1.mul d.2).add (b.2.mul d.1)) ((b.1.mul a.1).add (b.2.mul a.2),(b.1.mul a.2).add (b.2.mul a.1)):=add_wd (mul_left_wd b.1 g) (neg_wd (mul_left_wd b.2 g));have j:vd ((a.1.mul b.1).add (a.2.mul b.2),(a.1.mul b.2).add (a.2.mul b.1)) ((a.1.mul c.1).add (a.2.mul c.2),(a.1.mul c.2).add (a.2.mul c.1)):=add_wd (mul_left_wd a.1 f) (neg_wd (mul_left_wd a.2 f));exact x7 i (x7 (mul_comm_rel b a) (x7 j (mul_comm_rel a c)))
instance:Zero (K X):=⟨mk Id.Z0 Id.Z0⟩
instance:One (K X):=⟨mk Id.Z1 Id.Z0⟩
instance:Add (K X):=
 ⟨Quotient.lift₂ (fun p q=>mk (p.1.add q.1) (p.2.add q.2))
  (fun _ _ _ _ f g=>kt.mpr (add_wd f g))⟩
instance:Neg (K X):=
 ⟨Quotient.lift (fun p=>mk p.2 p.1)
  (fun _ _ h=>kt.mpr (neg_wd h))⟩
instance:Mul (K X):=
 ⟨Quotient.lift₂
  (fun p q=>mk ((p.1.mul q.1).add (p.2.mul q.2)) ((p.1.mul q.2).add (p.2.mul q.1)))
  (fun _ _ _ _ f g=>kt.mpr (mul_wd f g))⟩
lemma mk_add (A B C D:Id X):mk A B+mk C D=mk (A.add C) (B.add D):=rfl
lemma mk_neg (A B:Id X):-mk A B=mk B A:=rfl
lemma mk_mul (A B C D:Id X):mk A B*mk C D=mk ((A.mul C).add (B.mul D)) ((A.mul D).add (B.mul C)):=rfl
lemma k2 (A B:Id X):e (A.add B)=e A+e B:=by rw[e,e,e,mk_add,kt];exact ⟨0,((IE.Z3 _).add (IE.add_zero Id.Z0)).add (IE.Z3 _)⟩
lemma ofIdem_zero:e (Id.Z0:Id X)=0:=rfl
lemma ks:e (Id.Z1:Id X)=1:=rfl
lemma ku (A B:Id X):e (A.mul B)=e A*e B:=by
 rw[e,e,e,mk_mul,kt]
 have a:∀ C:Id X,IE (C.mul Id.Z0) Id.Z0:=fun C=>
  IE.op (Equiv.cast (by simp[Id.mul,Id.Z0]))
   (fun _ i _=>Fin.elim0 (by simpa[Id.mul,Id.Z0] using i))
 have b:∀ C:Id X,IE (Id.Z0.mul C) Id.Z0:=fun C=>(IE.mul_comm _ _).trans (a C)
 have c:IE ((A.mul B).add (Id.Z0.mul Id.Z0)) (A.mul B):=((IE.Z3 _).add (a Id.Z0)).trans (IE.add_zero _);have d:IE ((A.mul Id.Z0).add (Id.Z0.mul B)) Id.Z0:=((a A).add (b B)).trans (IE.add_zero _);refine ⟨0,?_⟩;exact(((IE.Z3 _).add d).trans ((IE.add_zero _).trans (c.symm.trans (IE.add_zero _).symm))).add (IE.Z3 _)
lemma ko (A B:Id X):mk A B=e A+(-e B):=by rw[e,e,mk_neg,mk_add,kt];refine ⟨0,?_⟩;exact(((IE.Z3 A).add (IE.zero_add B)).trans ((IE.add_zero A).symm.add (IE.Z3 B))).add (IE.Z3 _)
lemma k_mul_comm (a b:K X):a*b=b*a:=by rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;exact kt.mpr (mul_comm_rel (A,B) (C,D))
lemma k_add_assoc (a b c:K X):(a+b)+c=a+(b+c):=by
 rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rcases kb c with ⟨E,F,rfl⟩;rw[mk_add,mk_add,mk_add,mk_add,kt]
 exact ⟨0,((IE.aa _ _ _).add (IE.aa _ _ _).symm).add
  (IE.Z3 _)⟩
lemma k_right_distrib (a b c:K X):(a+b)*c=a*c+b*c:=by
 rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rcases kb c with ⟨E,F,rfl⟩;rw[mk_add,mk_mul,mk_mul,mk_mul,mk_add,kt];have d:∀ P Q R:Id X,IE ((P.add Q).mul R) ((P.mul R).add (Q.mul R)):=(by intro P Q R;exact((IE.mul_comm _ _).trans (IE.mul_add R P Q)).trans ((IE.mul_comm R P).add (IE.mul_comm R Q)))
 have f:∀ P Q R S:Id X,
   IE ((P.add Q).add (R.add S)) ((P.add R).add (Q.add S)):=by
  intro P Q R S;have g:=IE.aa P Q (R.add S);have h:IE (Q.add (R.add S)) (R.add (Q.add S)):=((IE.aa _ _ _).symm.trans ((IE.ac Q R).add (IE.Z3 S))).trans (IE.aa _ _ _);exact(g.trans ((IE.Z3 P).add h)).trans (IE.aa _ _ _).symm
 have i:=((d A C E).add (d B D F)).trans (f _ _ _ _);have j:=((d A C F).add (d B D E)).trans (f _ _ _ _);exact ⟨0,(i.add j.symm).add (IE.Z3 _)⟩
lemma k_left_distrib (a b c:K X):a*(b+c)=a*b+a*c:=by rw[k_mul_comm a (b+c),k_right_distrib,k_mul_comm b a,k_mul_comm c a]
lemma k_neg_mul (a b:K X):(-a)*b=-(a*b):=by rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rw[mk_neg,mk_mul,mk_mul,mk_neg,kt];exact ⟨0,((IE.ac _ _).add (IE.ac _ _)).add (IE.Z3 _)⟩
lemma k_mul_neg (a b:K X):a*(-b)=-(a*b):=by rw[k_mul_comm,k_neg_mul,k_mul_comm]
lemma k_one_mul (a:K X):1*a=a:=by
 rcases kb a with ⟨A,B,rfl⟩;change mk ((Id.Z1.mul A).add (Id.Z0.mul B)) ((Id.Z1.mul B).add (Id.Z0.mul A))=mk A B;rw[kt]
 have f:∀ C:Id X,IE (Id.Z0.mul C) Id.Z0:=fun C=>
  IE.op (Equiv.cast (by simp[Id.mul,Id.Z0]))
   (fun _ i _=>Fin.elim0 (by simpa[Id.mul,Id.Z0] using i))
 have g:IE ((Id.Z1.mul A).add (Id.Z0.mul B)) A:=((IE.one_mul A).add (f B)).trans (IE.add_zero A);have h:IE ((Id.Z1.mul B).add (Id.Z0.mul A)) B:=((IE.one_mul B).add (f A)).trans (IE.add_zero B);exact ⟨0,(g.add h.symm).add (IE.Z3 _)⟩
instance:CommRing (K X) where
 add_assoc:=k_add_assoc
 zero_add a:=by
  rcases kb a with ⟨A,B,rfl⟩;change mk (Id.Z0.add A) (Id.Z0.add B)=mk A B;rw[kt];exact ⟨0,((IE.zero_add A).add (IE.zero_add B).symm).add (IE.Z3 _)⟩
 add_zero a:=by
  rcases kb a with ⟨A,B,rfl⟩;change mk (A.add Id.Z0) (B.add Id.Z0)=mk A B;rw[kt];exact ⟨0,((IE.add_zero A).add (IE.add_zero B).symm).add (IE.Z3 _)⟩
 add_comm a b:=by
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rw[mk_add,mk_add,kt];exact ⟨0,((IE.ac A C).add (IE.ac D B)).add (IE.Z3 _)⟩
 neg_add_cancel a:=by
  rcases kb a with ⟨A,B,rfl⟩;change mk (B.add A) (A.add B)=mk Id.Z0 Id.Z0;rw[kt];refine ⟨0,?_⟩
  exact(((IE.add_zero _).trans (IE.ac B A)).trans
   (IE.zero_add _).symm).add (IE.Z3 _)
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 mul_comm:=k_mul_comm
 one_mul:=k_one_mul
 mul_one a:=by rw[k_mul_comm,k_one_mul]
 left_distrib:=k_left_distrib;right_distrib:=k_right_distrib
 zero_mul a:=by
  rcases kb a with ⟨A,B,rfl⟩
  change mk ((Id.Z0.mul A).add (Id.Z0.mul B))
   ((Id.Z0.mul B).add (Id.Z0.mul A))=mk Id.Z0 Id.Z0
  rw[kt];refine ⟨0,?_⟩
  exact(((IE.add_zero _).trans (IE.ac _ _)).trans
   (IE.zero_add _).symm).add (IE.Z3 _)
 mul_zero a:=by
  rw[k_mul_comm];rcases kb a with ⟨A,B,rfl⟩
  change mk ((Id.Z0.mul A).add (Id.Z0.mul B))
   ((Id.Z0.mul B).add (Id.Z0.mul A))=mk Id.Z0 Id.Z0
  rw[kt];refine ⟨0,?_⟩
  exact(((IE.add_zero _).trans (IE.ac _ _)).trans
   (IE.zero_add _).symm).add (IE.Z3 _)
 mul_assoc a b c:=by
  have d:∀ A B C:Id X,
    (e A*e B)*e C=e A*(e B*e C):=by
   intro A B C;rw[<- ku,<- ku,<- ku,<- ku];exact T (IE.mul_assoc A B C)
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rcases kb c with ⟨E,F,rfl⟩;rw[ko A B,ko C D,ko E F]
  simp only[k_left_distrib,k_right_distrib,k_neg_mul,k_mul_neg,
   d,k_add_assoc]
lemma k6 (k:ℕ):e (Id.t k:Id X)=(k:K X):=by
 induction k with
 | zero=>
   rw[U5,<- ofIdem_zero];exact T (IE.op (Jf _) (fun _ i _=>Fin.elim0 i))
 | succ k ih=>
   rw[Nat.cast_succ,<- ih,<- ks,<- k2];exact T (IE.triv_add k 1).symm
lemma k3 (k:ℕ):e (Id.zm k:Id X)=0:=by rw[<- ofIdem_zero];exact T ((IE.zero_add _).symm.trans (IE.add_zeroMat_equiv Id.Z0 k))
lemma ofIdem_add_compl (A:Id X):e A+e A.compl=(A.n:K X):=by rw[<- k2,<- k6];exact T (IE.add_compl_equiv_triv A)
lemma ki (u:K X):∃ (A:Id X) (r:ℕ),u=e A-(r:K X):=by rcases kb u with ⟨A,B,rfl⟩;refine ⟨A.add B.compl,B.n,?_⟩;rw[ko,k2,<- ofIdem_add_compl B];ring
def l (f:C(Y,X)):K X →+* K Y where
 toFun:=Quotient.lift (fun p=>mk (p.1.pullback f) (p.2.pullback f))
  (fun _ _ ⟨k,hk⟩=>kt.mpr ⟨k,hk.pullback f⟩)
 map_one':=rfl
 map_mul' a b:=by
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rfl
 map_zero':=rfl
 map_add' a b:=by
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;rfl
lemma k8 (f:C(Y,X)) (A:Id X):l f (e A)=e (A.pullback f):=rfl
lemma kf:l (Jd X)=RingHom.id (K X):=by ext u;rcases kb u with ⟨A,B,rfl⟩;rfl
lemma o (g:C(Z,Y)) (f:C(Y,X)):l (f.comp g)=(l g).comp (l f):=by ext u;rcases kb u with ⟨A,B,rfl⟩;rfl
lemma idemEquiv_of_close_same {n:ℕ}(PA PB:C(X,J2 n)) (a:∀ x,PA x*PA x=PA x) (b:∀ x,PB x*PB x=PB x) (c:∀ x,(PB x*PA x+(1-PB x)*(1-PA x)).det≠0):IE ⟨n,PA,a⟩ ⟨n,PB,b⟩:=by
 let W:C(X,J2 n):=⟨fun x=>PB x*PA x+(1-PB x)*(1-PA x),
    (zb PB.continuous PA.continuous).add
     (zb (Jh.sub PB.continuous) (Jh.sub PA.continuous))⟩
 let G:=G2.ofDetNeZero W c;have d:∀ x,W x*PA x=PB x*W x:=by intro x;change(PB x*PA x+(1-PB x)*(1-PA x))*PA x=PB x*(PB x*PA x+(1-PB x)*(1-PA x));have g:(1-PA x)*PA x=0:=(by rw[sub_mul,one_mul,a,sub_self]);have h:PB x*(1-PB x)=0:=(by rw[mul_sub,mul_one,b,sub_self]);rw[add_mul,JB,a,JB,g,mul_zero,add_zero,mul_add,<- JB,b,<- JB,h,zero_mul,add_zero]
 refine IE.og rfl G.symm (fun x=>?_);simp only[Equiv.cast_refl,JM,Equiv.refl_symm,G2.symm];have f:W x*G.inv x=1:=G.mul_inv x
 calc
  PB x=PB x*(W x*G.inv x):=by rw[f,mul_one]
  _ = (PB x*W x)*G.inv x:=by rw[JB]
  _ = (W x*PA x)*G.inv x:=by rw[d]
lemma kn [J6 X](P:Id (X×J0)):IE (P.pullback ⟨fun x=>(x,0),Jl.prodMk Jh⟩) (P.pullback ⟨fun x=>(x,1),Jl.prodMk Jh⟩):=by
 let a (t:J0):Id X:=P.pullback ⟨fun x=>(x,t),Jl.prodMk Jh⟩;let S:Set J0:={t | IE (a 0) (a t)}
 have i:∀ t:J0,∃ U:Set J0,
    IsOpen U/\t∈U/\∀ s∈U,IE (a t) (a s):=by
  intro t;let W:X×J0->J2 P.n:=fun p=>P.P (p.1,p.2)*P.P (p.1,t)+(1-P.P (p.1,p.2))*(1-P.P (p.1,t))
  have q:Continuous W:=(by have E:Continuous (fun p:X×J0=>P.P (p.1,p.2)):=P.P.continuous;have R:Continuous (fun p:X×J0=>P.P (p.1,t)):=P.P.continuous.comp (Jj.prodMk Jh);exact(zb E R).add (zb (Jh.sub E) (Jh.sub R)));let r:Set (X×J0):={p | (W p).det=0};have d:Jc r:=isClosed_eq (qJ q) Jh;have b:Jc (Prod.snd '' r):=(d.isCompact.image Jk).isClosed;refine ⟨(Prod.snd '' r)ᶜ,b.isOpen_compl,?_,?_⟩
  . rintro⟨⟨x,s⟩,y,f⟩;dsimp only at f;subst f;have j:(W (x,s)).det=0:=y;have D:W (x,s)=1:=(by dsimp only[W];simp only[sub_mul,mul_sub,one_mul,mul_one,P.idem];abel);rw[D,JQ] at j;exact one_ne_zero j
  . intro s f;refine idemEquiv_of_close_same (a t).P (a s).P (a t).idem (a s).idem ?_;intro x w;exact f ⟨(x,s),w,rfl⟩
 have k:IsOpen S:=by rw[isOpen_iff_forall_mem_open];intro t z;rcases i t with ⟨U,c,v,h⟩;exact ⟨U,fun s f=>z.trans (h s f),c,v⟩
 have g:IsOpen Sᶜ:=by rw[isOpen_iff_forall_mem_open];intro t z;rcases i t with ⟨U,c,v,h⟩;refine ⟨U,fun s f Q=>z (Q.trans (h s f).symm),c,v⟩
 have m:IsClopen S:=⟨isOpen_compl_iff.mp g,k⟩;have H:(0:J0)∈S:=IE.Z3 _;have u:S=Set.univ:=m.eq_univ ⟨0,H⟩;have M:(1:J0)∈S:=u ▸ VY 1;exact M
lemma km [J6 Y] {f g:C(Y,X)}(H:C(Y×J0,X)) (b:∀ y,H (y,0)=f y) (a:∀ y,H (y,1)=g y):l f=l g:=by
 have c:∀(A:Id X),e (A.pullback f)=e (A.pullback g):=by
  intro A;have h:=kn (A.pullback H)
  cases A with | mk n PA hPA=>
  have d:(Id.pullback H ⟨n,PA,hPA⟩).pullback ⟨fun y=>(y,0),Jl.prodMk Jh⟩=
    Id.pullback f ⟨n,PA,hPA⟩:=by
   have i:(PA.comp H).comp ⟨fun y=>(y,0),Jl.prodMk Jh⟩=PA.comp f:=Q1 (fun y=>congrArg PA (b y));dsimp only[Id.pullback];congr 1
  have j:(Id.pullback H ⟨n,PA,hPA⟩).pullback ⟨fun y=>(y,1),Jl.prodMk Jh⟩=
    Id.pullback g ⟨n,PA,hPA⟩:=by
   have i:(PA.comp H).comp ⟨fun y=>(y,1),Jl.prodMk Jh⟩=PA.comp g:=Q1 (fun y=>congrArg PA (a y));dsimp only[Id.pullback];congr 1
  rw[d,j] at h;exact T h
 ext u;rcases kb u with ⟨A,B,rfl⟩;rw[ko,map_add,map_neg,k8,k8,map_add,map_neg,k8,k8,c A,c B]
lemma trace_directSumRect {n m:ℕ}(A:J2 n) (B:J2 m):(z0 A B).trace=A.trace+B.trace:=by simp only[Matrix.trace,Matrix.diag,z0,zs,JM,JL];rw[<- Y9 J3];simp[Qo,fromBlocks]
lemma trace_kronRect {n m:ℕ}(A:J2 n) (B:J2 m):(qc A B).trace=A.trace*B.trace:=by simp only[Matrix.trace,Matrix.diag,qc,JM,JL,Yk];rw[<- Y9 J4];simp only[JX,Qp];rw[Qf];refine Qc rfl (fun i _=>?_);rw[Qe]
def traceAt (c:X):K X →+* J where
 toFun:=Quotient.lift (fun p=>(p.1.P c).trace-(p.2.P c).trace)
  (fun p q ⟨k,U,V,hUV,hVU⟩=>by
   have d:(((p.1.add q.2).add (Id.t k)).P c).trace=
     (((q.1.add p.2).add (Id.t k)).P c).trace:=by
    rw[<- hUV c,<- hVU c,Matrix.trace_mul_comm]
   change(p.1.P c).trace-(p.2.P c).trace=(q.1.P c).trace-(q.2.P c).trace
   have f:(((p.1.add q.2).add (Id.t k)).P c).trace=
     (p.1.P c).trace+(q.2.P c).trace+(k:J):=by
    change(z0 (z0 (p.1.P c) (q.2.P c)) (1:J2 k)).trace=_;rw[trace_directSumRect,trace_directSumRect,Yb,Fintype.card_fin]
   have g:(((q.1.add p.2).add (Id.t k)).P c).trace=
     (q.1.P c).trace+(p.2.P c).trace+(k:J):=by
    change(z0 (z0 (q.1.P c) (p.2.P c)) (1:J2 k)).trace=_;rw[trace_directSumRect,trace_directSumRect,Yb,Fintype.card_fin]
   rw[f,g] at d
   linear_combination d)
 map_one':=by
  change((1:J2 1)).trace-((0:J2 0)).trace=1;simp
 map_zero':=by
  change((0:J2 0)).trace-((0:J2 0)).trace=0;simp
 map_add' a b:=by
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;change(z0 (A.P c) (C.P c)).trace-(z0 (B.P c) (D.P c)).trace=((A.P c).trace-(B.P c).trace)+((C.P c).trace-(D.P c).trace);rw[trace_directSumRect,trace_directSumRect];ring
 map_mul' a b:=by
  rcases kb a with ⟨A,B,rfl⟩;rcases kb b with ⟨C,D,rfl⟩;change(z0 (qc (A.P c) (C.P c)) (qc (B.P c) (D.P c))).trace-(z0 (qc (A.P c) (D.P c)) (qc (B.P c) (C.P c))).trace=((A.P c).trace-(B.P c).trace)*((C.P c).trace-(D.P c).trace);rw[trace_directSumRect,trace_directSumRect,trace_kronRect,trace_kronRect,trace_kronRect,trace_kronRect];ring
lemma kq {n:ℕ}(M:J2 n) (a:M*M=M):∃ r:ℕ,∃ (U:Ja (O n) (O r) J) (V:Ja (O r) (O n) J),U*V=M/\V*U=1:=by
 let f:(O n->J) →ₗ[J](O n->J):=Matrix.mulVecLin M;have p:∀ v,f (f v)=f v:=(by intro v;change M.mulVec (M.mulVec v)=M.mulVec v;rw[JN,a])
 let R:=LinearMap.range f;let r:=Module.finrank J R;let h:(O r->J) ≃ₗ[J] R:=(Module.finBasisOfFinrankEq J R rfl).equivFun.symm;let b:R →ₗ[J](O n->J):=R.subtype;let c:(O n->J) →ₗ[J] R:=f.rangeRestrict;have d:∀ x:R,c (b x)=x:=(by rintro⟨v,⟨w,rfl⟩⟩;apply Q6;exact p w)
 let k:(O r->J) →ₗ[J](O n->J):=b.comp h.toLinearMap;let m:(O n->J) →ₗ[J](O r->J):=h.symm.toLinearMap.comp c;refine ⟨r,LinearMap.toMatrix' k,LinearMap.toMatrix' m,?_,?_⟩
 . rw[<- LinearMap.toMatrix'_comp];have g:k.comp m=f:=(by apply LinearMap.ext;intro v;change b (h (h.symm (c v)))=f v;rw[h.apply_symm_apply];rfl);rw[g];ext i j;simp[f,LinearMap.toMatrix'_apply,Matrix.mulVec_single]
 . rw[<- LinearMap.toMatrix'_comp];have g:m.comp k=LinearMap.id:=(by apply LinearMap.ext;intro v;change h.symm (c (b (h v)))=v;rw[d,h.symm_apply_apply]);rw[g,LinearMap.toMatrix'_id]
lemma unit_idem_equiv_triv (A:Id Unit):∃ r:ℕ,IE A (Id.t r):=by
 rcases kq (A.P ()) (A.idem ()) with ⟨r,U,V,a,b⟩;refine ⟨r,const Unit U,const Unit V,?_,?_⟩
 . intro u
   cases u
   exact a
 . intro u
   cases u
   exact b
def k4:K Unit ≃+* ℤ:=by
 have c:Surjective (Int.castRingHom (K Unit)):=by intro u;rcases ki u with ⟨A,m,rfl⟩;rcases unit_idem_equiv_triv A with ⟨r,h⟩;refine ⟨(r:ℤ)-(m:ℤ),?_⟩;rw[map_sub,map_natCast,map_natCast,<- k6 r,T h]
 have f:Injective (Int.castRingHom (K Unit)):=by intro a b g;have d:traceAt () (a:K Unit)=traceAt () (b:K Unit):=congrArg (traceAt ()) g;rw[map_intCast,map_intCast] at d;exact Int.cast_injective d
 exact(RingEquiv.ofBijective (Int.castRingHom (K Unit)) ⟨f,c⟩).symm
lemma kg (z:ℤ):k4 (z:K Unit)=z:=by simp[k4]
lemma unitEquivInt_symm_apply (z:ℤ):k4.symm z=(z:K Unit):=by simp[k4]
def k1 (a:X):K X →+* ℤ:=k4.toRingHom.comp (l (const Unit a))
lemma kr (a:X) (z:ℤ):k1 a (z:K X)=z:=by simp[k1]
lemma kl (a:X) (n:ℕ):k1 a (n:K X)=n:=by simp[k1]
lemma kd (f:C(Y,X)) (a:Y) (u:K X):k1 a (l f u)=k1 (f a) u:=by dsimp only[k1,RingHom.comp_apply];congr 1;rw[<- Q7,<- o];rfl
lemma rankAt_traceAt (a:X) (u:K X):(k1 a u:J)=traceAt a u:=by
 have b:traceAt a u=traceAt () (l (const Unit a) u):=by rcases kb u with ⟨A,B,rfl⟩;rfl
 rw[b]
 have c:l (const Unit a) u=
   ((k4 (l (const Unit a) u):ℤ):K Unit):=by
  rw[<- unitEquivInt_symm_apply,RingEquiv.symm_apply_apply]
 conv_rhs=>rw[c]
 simp[k1]
abbrev N (X:Type) [J5 X](a:X):Ideal (K X):=RingHom.ker (k1 a)
lemma k0 {a:X} {u:K X}:u∈N X a ↔ k1 a u=0:=RingHom.mem_ker
def k5 {b:Y} {a:X}(f:C(Y,X)) (c:f b=a) :
  N X a →+ N Y b where
 toFun u:=⟨l f u.1,by
  rw[k0,kd,c]
  exact k0.mp u.2⟩
 map_zero':=Q6 (map_zero (l f))
 map_add' u v:=Q6 (map_add (l f) u.1 v.1)
end K
end
section
open scoped Matrix Classical
namespace G2
variable {X:Type} [J5 X]
def rotMat (n:ℕ) (a:J1):Ja (O (n+n)) (O (n+n)) J:=zs ((Real.cos a:J)•(1:J2 n)) ((-(Real.sin a:J))•(1:J2 n)) ((Real.sin a:J)•(1:J2 n)) ((Real.cos a:J)•(1:J2 n))
lemma rotMat_mul_neg (n:ℕ) (a:J1):rotMat n a*rotMat n (-a)=1:=by unfold rotMat;rw[zI];have b:((Real.cos a:J)*(Real.cos a:J)+(Real.sin a:J)*(Real.sin a:J))=1:=(by norm_cast;rw[<- sq,<- sq];exact Yl a);simp only[Real.cos_neg,Real.sin_neg,Ym,neg_neg,JE,mul_one,smul_smul,<- add_smul];have c:(Real.cos a:J)*(Real.cos a:J)+-(Real.sin a:J)*-(Real.sin a:J)=1:=(by linear_combination b);have d:(Real.cos a:J)*(Real.sin a:J)+-(Real.sin a:J)*(Real.cos a:J)=0:=(by ring);have f:(Real.sin a:J)*(Real.cos a:J)+(Real.cos a:J)*-(Real.sin a:J)=0:=(by ring);have g:(Real.sin a:J)*(Real.sin a:J)+(Real.cos a:J)*(Real.cos a:J)=1:=(by linear_combination b);rw[c,d,f,g,one_smul,zero_smul];exact qS
lemma continuous_rotMat (n:ℕ):Continuous (fun a:J1=>rotMat n a):=by unfold rotMat;have b:Continuous (fun a:J1=>(Real.cos a:J)):=Jr.comp Ju;have c:Continuous (fun a:J1=>(Real.sin a:J)):=Jr.comp Jv;exact qW (b.smul Jh) (c.neg.smul Jh) (c.smul Jh) (b.smul Jh)
def rotGL (n:ℕ) (f:C(X,J1)):G2 X (n+n) where
 val:=⟨fun x=>rotMat n (f x),(continuous_rotMat n).comp f.continuous⟩
 inv:=⟨fun x=>rotMat n (-f x),(continuous_rotMat n).comp f.continuous.neg⟩
 mul_inv x:=rotMat_mul_neg n (f x)
 inv_mul x:=by
  have:=rotMat_mul_neg n (-f x);simpa[neg_neg] using this
def whiteheadHomotopy {n:ℕ}(G:G2 X n):G2 (X×J0) (n+n):=
 let c:G2 (X×J0) (n+n):=(G.directSum (G2.Z2 n)).comp fst;let a:G2 (X×J0) (n+n):=(G.symm.directSum (G2.Z2 n)).comp fst
 let b:C(X×J0,J1):=⟨fun p=>(pi/2)*(p.2:J1),
  Jh.mul (Ji.comp Jk)⟩
 let R:G2 (X×J0) (n+n):=rotGL n b
 (c.mul R).mul (a.mul R.symm)
lemma whiteheadHomotopy_zero {n:ℕ}(G:G2 X n) (x:X):(whiteheadHomotopy G).val (x,0)=1:=by change(z0 (G.val x) 1*rotMat n ((pi/2)*0))*(z0 (G.inv x) 1*rotMat n (-((pi/2)*0)))=1;simp only[mul_zero,neg_zero,rotMat,Real.cos_zero,Real.sin_zero,Qw,Qx,one_smul,zero_smul,qS,mul_one];rw[zD,G.mul_inv,mul_one];exact qS
lemma whiteheadHomotopy_one {n:ℕ}(G:G2 X n) (x:X):(whiteheadHomotopy G).val (x,1)=z0 (G.val x) (G.inv x):=by change(z0 (G.val x) 1*rotMat n ((pi/2)*1))*(z0 (G.inv x) 1*rotMat n (-((pi/2)*1)))=z0 (G.val x) (G.inv x);simp only[mul_one,rotMat,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_neg,Real.sin_neg,Qx,Qw,Ym,neg_neg,zero_smul,one_smul,neg_smul,z0];rw[zI,zI,zI];simp only[mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul,mul_neg,neg_zero,neg_neg]
end G2
lemma z0k {X:Type}[J5 X][J6 X][J7 X] {C:Set X}(a:Jc C) {n:ℕ}(H:G2 (C×J0) n) (b:∀ c:C,H.val (c,0)=1):∃ G:G2 X n,∀ c:C,G.val c=H.val (c,1):=by
 let F:Set (X×J0):=(C ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0:J0)});have h7:Jc (C ×ˢ (Set.univ:Set J0)):=a.prod isClosed_univ;have h8:Jc ((Set.univ:Set X) ×ˢ {(0:J0)}):=isClosed_univ.prod UV;have hF:Jc F:=h7.union h8
 have W:∀ i j:O n,∃ g:C(X×J0,J),(∀(c:C) (t:J0),g (c.1,t)=H.val (c,t) i j) /\
    (∀ x:X,g (x,0)=(1:J2 n) i j):=by
  intro i j
  let d:X×J0->J:=fun p=>if h:p.1∈C then H.val (⟨p.1,h⟩,p.2) i j
    else (1:J2 n) i j
  have hk:ContinuousOn d (C ×ˢ Set.univ):=by
    have h3:Continuous (fun q:C×J0=>H.val q i j):=(z2.mp H.val.continuous) i j;rw[continuousOn_iff_continuous_domRestrict];let e:↑(C ×ˢ (Set.univ:Set J0))->C×J0:=fun q=>(⟨q.1.1,q.2.1⟩,q.1.2)
    have he:Continuous e:=((Jj.comp Ji).subtype_mk _).prodMk
        (Jk.comp Ji)
    have R:(C ×ˢ (Set.univ:Set J0)).domRestrict d=
        (fun q=>H.val q i j)∘e:=by
      funext q;simp only[Set.domRestrict_apply,d,VU,e,q.2.1,dite_true]
    rw[R];exact h3.comp he
  have hl:ContinuousOn d (Set.univ ×ˢ {(0:J0)}):=by
    have R:Set.EqOn d (fun _=>(1:J2 n) i j)
        (Set.univ ×ˢ {(0:J0)}):=by
      intro p hp;have ht:p.2=0:=hp.2;dsimp only[d];rw[ht];split_ifs with h
      . rw[b ⟨p.1,h⟩]
      . rfl
    exact Jx.congr R
  have h9:ContinuousOn d F:=hk.union_of_isClosed hl h7 h8
  let D:C(F,J1):=⟨fun q=>(d q.1).re,
      Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp h9)⟩
  let M:C(F,J1):=⟨fun q=>(d q.1).im,
      Complex.continuous_im.comp (continuousOn_iff_continuous_domRestrict.mp h9)⟩
  rcases Yn hF D with ⟨z,h1⟩;rcases Yn hF M with ⟨E,h2⟩
  refine ⟨⟨fun p=>(z p:J)+(E p:J)*Jb,
      (Jr.comp z.continuous).add
        ((Jr.comp E.continuous).mul Jh)⟩,?_,?_⟩
  . intro c t
    have m:(c.1,t)∈F:=QW ⟨c.2,VY t⟩;have Q:z (c.1,t)=(H.val (c,t) i j).re:=(by have:=ContinuousMap.congr_fun h1 ⟨(c.1,t),m⟩;simpa[Y4,D,d,c.2] using this);have P:E (c.1,t)=(H.val (c,t) i j).im:=(by have:=ContinuousMap.congr_fun h2 ⟨(c.1,t),m⟩;simpa[Y4,M,d,c.2] using this);apply Complex.ext
    . simp[Q]
    . simp[P]
  . intro x
    have m:(x,(0:J0))∈F:=QX ⟨VY x,rfl⟩
    have S:d (x,0)=(1:J2 n) i j:=by
      dsimp only[d];split_ifs with h
      . rw[b ⟨x,h⟩]
      . rfl
    have Q:z (x,0)=((1:J2 n) i j).re:=(by have:=ContinuousMap.congr_fun h1 ⟨(x,0),m⟩;simpa[Y4,D,S] using this);have P:E (x,0)=((1:J2 n) i j).im:=(by have:=ContinuousMap.congr_fun h2 ⟨(x,0),m⟩;simpa[Y4,M,S] using this);apply Complex.ext
    . simp[Q]
    . simp[P]
 choose g hgC hg0 using W
 let f:C(X×J0,J2 n):=⟨fun p i j=>g i j p,z2.mpr (fun i j=>(g i j).continuous)⟩;have U:∀(c:C) (t:J0),f (c.1,t)=H.val (c,t):=(by intro c t;ext i j;exact hgC i j c t)
 have hb:∀ x:X,f (x,0)=1:=by intro x;ext i j;exact hg0 i j x
 let u:Set (X×J0):={p | (f p).det=0};have k:Jc u:=Uc (qJ f.continuous) Jh;let w:Set X:=Prod.fst '' u;have r:Jc w:=(k.isCompact.image Jj).isClosed;have h4:Disjoint w C:=(by rw[VT];rintro x ⟨⟨x',t⟩,hg,rfl⟩ ha;have y:(f (x',t)).det=0:=hg;rw[U ⟨x',ha⟩ t] at y;exact H.det_ne_zero (⟨x',ha⟩,t) y)
 rcases exists_continuous_zero_one_of_isClosed r a h4 with
  ⟨ρ,hh,hi,v⟩
 let s:C(X,J0):=⟨fun x=>⟨ρ x,v x⟩,ρ.continuous.subtype_mk v⟩;let V:C(X,J2 n):=f.comp ⟨fun x=>(x,s x),Jl.prodMk s.continuous⟩
 have h5:∀ x:X,(V x).det≠0:=by
  intro x
  by_cases hx:x∈w
  . have hc:s x=0:=Q6 (hh hx);change(f (x,s x)).det≠0;rw[hc,hb x,JQ];exact one_ne_zero
  . intro h6;exact hx ⟨(x,s x),h6,rfl⟩
 refine ⟨G2.ofDetNeZero V h5,fun c=>?_⟩;have hd:s c.1=1:=Q6 (hi c.2);change f (c.1,s c.1)=H.val (c,1);rw[hd,U c 1]
def xt {X:Type}(C:Set X) (x y:X):Prop:=x=y\/(x∈C/\y∈C)
def wX {X:Type}(C:Set X):Setoid X where
 r:=xt C
 iseqv:=⟨fun _=>QW rfl,
  fun h=>h.elim (fun e=>QW e.symm) (fun⟨a,b⟩=>QX ⟨b,a⟩),
  fun d c=>by
   rcases d with rfl | ⟨a,b⟩
   . exact c
   . rcases c with rfl | ⟨_,f⟩
     . exact QX ⟨a,b⟩
     . exact QX ⟨a,f⟩⟩
def zE {X:Type}[J5 X](C:Set X):Type:=Quotient (wX C)
instance {X:Type} [J5 X](C:Set X):J5 (zE C):=
 instTopologicalSpaceQuotient
def za {X:Type}[J5 X](C:Set X):C(X,zE C):=⟨Quotient.mk (wX C),Jq⟩
lemma ve {X:Type}[J5 X](C:Set X):Topology.IsQuotientMap (za C):=⟨⟨rfl⟩,Quotient.mk_surjective⟩
lemma zx {X:Type}[J5 X](C:Set X) {x y:X}:za C x=za C y ↔ x=y\/(x∈C/\y∈C):=Quotient.eq (r:=wX C)
lemma zp {X:Type}[J5 X] {C:Set X} {x y:X}(a:x∈C) (b:y∈C):za C x=za C y:=(zx C).mpr (QX ⟨a,b⟩)
def qx {X Z:Type}[J5 X][J5 Z] {C:Set X}(f:C(X,Z)) (a:∀ x∈C,∀ y∈C,f x=f y) :
  C(zE C,Z) where
 toFun:=Quotient.lift f (fun _ _ h=>Or.elim h (QT f) (fun⟨b,c⟩=>a _ b _ c))
 continuous_toFun:=(ve C).continuous_iff.mpr f.continuous
lemma ks {X Z:Type}[J5 X][J5 Z] {C:Set X}(f:C(X,Z)) (a:∀ x∈C,∀ y∈C,f x=f y) (x:X):qx f a (za C x)=f x:=rfl
lemma xO {X Z:Type}[J5 X][J5 Z] {C:Set X}(f:C(X,Z)) (a:∀ x∈C,∀ y∈C,f x=f y):(qx f a).comp (za C)=f:=Q1 (ks f a)
instance {X:Type} [J5 X] [J6 X](C:Set X) :
  J6 (zE C):=
 Quotient.compactSpace
lemma w6 {X:Type}[J5 X][J6 X][J7 X] {C:Set X}(c:Jc C):J7 (zE C):=by
 refine ⟨fun a b Q=>?_⟩;rcases Q9 a with ⟨x,rfl⟩;rcases Q9 b with ⟨y,rfl⟩;have h4:x≠y:=fun h=>Q (QT (Quotient.mk (wX C)) h)
 have w:¬(x∈C/\y∈C):=fun h=>Q ((zx C).mpr (QX h))
 have d:∀ U:Set X,IsOpen U->(∀ u∈U,∀ v,xt C u v->v∈U) ->
     IsOpen (za C '' U):=by
   intro U hU h1;rw[<- (ve C).isOpen_preimage]
   have h0:za C ⁻¹' (za C '' U)=U:=by
     ext z;constructor
     . rintro⟨u,j,k⟩;exact h1 u j z ((zx C).mp k)
     . intro hz;exact ⟨z,hz,rfl⟩
   rw[h0];exact hU
 by_cases n:x∈C
 . have p:y ∉ C:=fun hy=>w ⟨n,hy⟩
   have m:Disjoint C ({y}:Set X):=Set.disjoint_singleton_right.mpr p;rcases normal_separation c UV m with ⟨U,V,r,s,P,H,t⟩;have W:IsOpen (V ∩ Cᶜ):=s.inter c.isOpen_compl
   refine ⟨za C '' U,za C '' (V ∩ Cᶜ),
     d U r (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨_,hv⟩=>P hv)),
     d (V ∩ Cᶜ) W (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨g,_⟩=>absurd g i.2)),
     ⟨x,P n,rfl⟩,⟨y,⟨H rfl,p⟩,rfl⟩,?_⟩
   rw[VT];rintro _ ⟨u,j,rfl⟩ ⟨v,⟨q,D⟩,k⟩;rcases(zx C).mp k with rfl | ⟨E,_⟩
   . exact VT.mp t j q
   . exact D E
 . by_cases p:y∈C
   . have m:Disjoint ({x}:Set X) C:=Set.disjoint_singleton_left.mpr n
     rcases normal_separation UV c m with ⟨U,V,r,s,M,S,t⟩;have R:IsOpen (U ∩ Cᶜ):=r.inter c.isOpen_compl
     refine ⟨za C '' (U ∩ Cᶜ),za C '' V,
       d (U ∩ Cᶜ) R (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨g,_⟩=>absurd g i.2)),
       d V s (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨_,hv⟩=>S hv)),
       ⟨x,⟨M rfl,n⟩,rfl⟩,⟨y,S p,rfl⟩,?_⟩
     rw[VT];rintro _ ⟨u,⟨j,g⟩,rfl⟩ ⟨v,q,k⟩;rcases(zx C).mp k with rfl | ⟨_,h3⟩
     . exact VT.mp t j q
     . exact g h3
   . rcases t2_separation h4 with ⟨U,V,r,s,M,H,t⟩
     have R:IsOpen (U ∩ Cᶜ):=r.inter c.isOpen_compl;have W:IsOpen (V ∩ Cᶜ):=s.inter c.isOpen_compl
     refine ⟨za C '' (U ∩ Cᶜ),za C '' (V ∩ Cᶜ),
       d (U ∩ Cᶜ) R (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨g,_⟩=>absurd g i.2)),
       d (V ∩ Cᶜ) W (fun u i v f=>f.elim (fun e=>e ▸ i) (fun⟨g,_⟩=>absurd g i.2)),
       ⟨x,⟨M,n⟩,rfl⟩,⟨y,⟨H,p⟩,rfl⟩,?_⟩
     rw[VT];rintro _ ⟨u,⟨j,g⟩,rfl⟩ ⟨v,⟨q,D⟩,k⟩;rcases(zx C).mp k with rfl | ⟨E,_⟩
     . exact VT.mp t j q
     . exact D E
def yi {X:Type}[J5 X](C:Set X):C(C,X):=⟨Subtype.val,Ji⟩
lemma vP {X:Type}[J5 X][J6 X][J7 X] {C:Set X}(f:Jc C) (a:X) (b:a∈C) (u:K.N X a) (d:K.l (yi C) u.1=0):∃ w:K.N (zE C) (za C a),K.l (za C) w.1=u.1:=by
 rcases K.ki u.1 with ⟨A,r,h6⟩;have h7:K.e (A.pullback (yi C))=K.e (Id.t r):=(by have h1:=d;rw[h6,QN,K.k8,QS,Uq] at h1;rw[K.k6];exact h1);rcases K.kh.mp h7 with ⟨k,hk⟩;let i:Id X:=A.add (Id.t k);let s:ℕ:=r+k;let m:ℕ:=i.n;let N:ℕ:=m+s
 let j:C(X,J2 N):=⟨fun x=>z0 (i.P x) (0:J2 s),
   zJ i.P.continuous Jh⟩
 let h8:Id X:=⟨N,j,(i.add (Id.zm s)).idem⟩;let p:J2 N:=z0 (0:J2 m) (1:J2 s);have hb:IE (i.pullback (yi C)) (Id.t s):=hk.trans (IE.triv_add r k);have hc:∃ G₀:G2 C N,∀ c:C,G₀.val c*j c.1*G₀.inv c=p:=hb.exists_glConj
 rcases hc with ⟨G₀,h0⟩
 let g:C(X,Ja (O (N+N)) (O (N+N)) J):=⟨fun x=>z0 (j x) (0:J2 N),
   zJ j.continuous Jh⟩
 let E:Id X:=⟨N+N,g,(h8.add (Id.zm N)).idem⟩;let Q:G2 (C×J0) (N+N):=G2.whiteheadHomotopy G₀;rcases z0k f Q (G2.whiteheadHomotopy_zero G₀) with ⟨G,hG⟩
 let R:Id X:=⟨N+N,
   ⟨fun x=>G.val x*g x*G.inv x,
    zb (zb G.val.continuous g.continuous)
      G.inv.continuous⟩,
   fun x=>by
    change(G.val x*g x*G.inv x)*(G.val x*g x*G.inv x)=G.val x*g x*G.inv x
    calc
      (G.val x*g x*G.inv x)*(G.val x*g x*G.inv x)
        = G.val x*g x*(G.inv x*G.val x)*g x*G.inv x:=by
         simp[JB]
      _ = G.val x*(g x*g x)*G.inv x:=by
         rw[G.inv_mul];simp[JB]
      _ = G.val x*g x*G.inv x:=by rw[E.idem]⟩
 have h4:∀ x∈C,R.P x=z0 p (0:J2 N):=by
  intro x h;have h5:G.val x=z0 (G₀.val ⟨x,h⟩) (G₀.inv ⟨x,h⟩):=(by have:=hG ⟨x,h⟩;rw[G2.whiteheadHomotopy_one] at this;exact this)
  have S:G.inv x=z0 (G₀.inv ⟨x,h⟩) (G₀.val ⟨x,h⟩):=by
   have h9:G.val x*z0 (G₀.inv ⟨x,h⟩) (G₀.val ⟨x,h⟩)=1:=by rw[h5,zD,G₀.mul_inv,G₀.inv_mul];exact qS
   calc
    G.inv x=G.inv x*1:=by rw[Us]
    _ = G.inv x*(G.val x*z0 (G₀.inv ⟨x,h⟩) (G₀.val ⟨x,h⟩)):=by rw[h9]
    _ = (G.inv x*G.val x)*z0 (G₀.inv ⟨x,h⟩) (G₀.val ⟨x,h⟩):=by
        rw[JB]
    _ = z0 (G₀.inv ⟨x,h⟩) (G₀.val ⟨x,h⟩):=by rw[G.inv_mul,Ut]
  change G.val x*z0 (j x) (0:J2 N)*G.inv x=z0 p (0:J2 N);rw[h5,S,zD,zD,Uw,Ux,h0 ⟨x,h⟩]
 have z:∀ x∈C,∀ y∈C,R.P x=R.P y:=fun x h y hy=>by rw[h4 x h,h4 y hy]
 let D:C(zE C,Ja (O (N+N)) (O (N+N)) J):=qx R.P z
 let W:Id (zE C):=
  ⟨N+N,D,fun q=>by
   rcases Q9 q with ⟨x,rfl⟩
   exact R.idem x⟩
 have U:W.pullback (za C)=R:=by have hP:D.comp (za C)=R.P:=xO R.P z;dsimp only[Id.pullback,W];congr 1
 have V:IE E R:=by refine IE.og rfl G.symm (fun x=>?_);change G.val x*g x*G.inv x=reindex (Equiv.cast rfl) (Equiv.cast rfl) (G.val x*g x*G.inv x);rfl
 have hd:K.e R-(s:K X)=u.1:=by rw[<- K.T V];have M:E=(i.add (Id.zm s)).add (Id.zm N):=rfl;have h2:K.e E=K.e A+(k:K X):=(by rw[M];dsimp only[i];rw[K.k2,K.k3,Uu,K.k2,K.k3,Uu,K.k2,K.k6]);rw[h2,h6];dsimp only[s];push_cast;ring
 let v:K (zE C):=K.e W-(s:K (zE C));have H:K.l (za C) v=u.1:=(by dsimp only[v];rw[QN,K.k8,U,QS,hd]);have h3:v∈K.N (zE C) (za C a):=(by rw[K.k0,<- K.kd (za C) a v,H];exact K.k0.mp u.2);exact ⟨⟨v,h3⟩,H⟩
def qn {Y Z:Type}(b:Y) (a:Z):Set (Y×Z):={p | p.1=b\/p.2=a}
lemma x4 {Y Z:Type}[J5 Y][J5 Z][T1Space Y][T1Space Z](b:Y) (a:Z):Jc (qn b a):=by have c:Jc ({p:Y×Z | p.1=b}):=UV.preimage Jj;have d:Jc ({p:Y×Z | p.2=a}):=UV.preimage Jk;exact c.union d
abbrev qe {Y Z:Type}[J5 Y][J5 Z](b:Y) (a:Z):Type:=zE (qn b a)
def zm {Y Z:Type}[J5 Y][J5 Z](b:Y) (a:Z):C(Y×Z,qe b a):=za (qn b a)
def zo {Y Z:Type}[J5 Y][J5 Z](b:Y) (a:Z):qe b a:=zm b a (b,a)
lemma qP {Y Z:Type}[J5 Y][J5 Z](b:Y) (a:Z) (y:Y):zm b a (y,a)=zo b a:=zp (QX rfl) (QW rfl)
lemma qK {Y Z:Type}[J5 Y][J5 Z](a:Y) (b:Z) (z:Z):zm a b (a,z)=zo a b:=zp (QW rfl) (QW rfl)
lemma xP {Y Z:Type}[J5 Y][J5 Z][T1Space Y][T1Space Z](b:Y) (a:Z) (u:K (Y×Z)) (c:K.l ⟨fun y:Y=>(y,a),Jl.prodMk Jh⟩ u=0) (d:K.l ⟨fun z:Z=>(b,z),Jh.prodMk Jl⟩ u=0):K.l (yi (qn b a)) u=0:=by
 rcases K.ki u with ⟨A,r,h8⟩;let fY:C(Y,Y×Z):=⟨fun y=>(y,a),Jl.prodMk Jh⟩;let fZ:C(Z,Y×Z):=⟨fun z=>(b,z),Jh.prodMk Jl⟩;have hn:K.e (A.pullback fY)=K.e (Id.t r):=(by rw[h8,QN,K.k8,QS,Uq] at c;rwa[K.k6]);have ho:K.e (A.pullback fZ)=K.e (Id.t r):=(by rw[h8,QN,K.k8,QS,Uq] at d;rwa[K.k6]);rcases K.kh.mp hn with ⟨x,hc⟩;rcases K.kh.mp ho with ⟨E,hd⟩;let k:ℕ:=x+E;let s:ℕ:=r+k;let v:Id (Y×Z):=A.add (Id.t k);let m:ℕ:=v.n;let N:ℕ:=m+s
 let i:C(Y×Z,J2 N):=⟨fun p=>z0 (v.P p) (0:J2 s),
    zJ v.P.continuous Jh⟩
 let U:Id (Y×Z):=⟨N,i,(v.add (Id.zm s)).idem⟩;let Q:J2 N:=z0 (0:J2 m) (1:J2 s)
 have hf:IE (v.pullback fY) (Id.t s):=((((IE.Z3 _).add (IE.triv_add x E).symm).trans (IE.aa _ _ _).symm).trans (hc.add (IE.Z3 _))).trans
    (((IE.aa _ _ _).trans ((IE.Z3 _).add (IE.triv_add x E))).trans (IE.triv_add r k))
 have hg:IE (v.pullback fZ) (Id.t s):=((((IE.Z3 _).add ((IE.triv_add (X:=Z) x E).symm.trans (IE.ac _ _))).trans (IE.aa _ _ _).symm).trans (hd.add (IE.Z3 _))).trans
    (((IE.aa _ _ _).trans ((IE.Z3 _).add ((IE.ac _ _).trans (IE.triv_add x E)))).trans (IE.triv_add r k))
 have h5:∃ G₁:G2 Y N,∀ y:Y,G₁.val y*i (y,a)*G₁.inv y=Q:=hf.exists_glConj;have h6:∃ G₂:G2 Z N,∀ z:Z,G₂.val z*i (b,z)*G₂.inv z=Q:=hg.exists_glConj
 rcases h5 with ⟨G₁,h3⟩;rcases h6 with ⟨G₂,h4⟩;let M:J2 N:=G₁.val b*G₂.inv a;let j:J2 N:=G₂.val a*G₁.inv b
 have h9:M*j=1:=by
  calc
    G₁.val b*G₂.inv a*(G₂.val a*G₁.inv b)=G₁.val b*(G₂.inv a*G₂.val a)*G₁.inv b:=by simp[JB]
    _ = 1:=by rw[G₂.inv_mul,Us,G₁.mul_inv]
 have V:j*M=1:=by
  calc
    G₂.val a*G₁.inv b*(G₁.val b*G₂.inv a)=G₂.val a*(G₁.inv b*G₁.val b)*G₂.inv a:=by simp[JB]
    _ = 1:=by rw[G₁.inv_mul,Us,G₂.mul_inv]
 have hp:M*Q*j=Q:=by
  have hr:G₂.inv a*Q*G₂.val a=i (b,a):=by
    rw[<- h4 a];calc _ = (G₂.inv a*G₂.val a)*i (b,a)*(G₂.inv a*G₂.val a):=by simp[JB]
      _ = _:=by rw[G₂.inv_mul,Ut,Us]
  calc
    G₁.val b*G₂.inv a*Q*(G₂.val a*G₁.inv b)=G₁.val b*(G₂.inv a*Q*G₂.val a)*G₁.inv b:=by simp[JB]
    _ = Q:=by rw[hr,h3 b]
 let h:G2 Z N:=⟨⟨fun z=>M*G₂.val z,zb Jh G₂.val.continuous⟩,
   ⟨fun z=>G₂.inv z*j,zb G₂.inv.continuous Jh⟩,
   fun z=>by
         change M*G₂.val z*(G₂.inv z*j)=1;calc _ = M*(G₂.val z*G₂.inv z)*j:=by simp[JB]
         _ = 1:=by rw[G₂.mul_inv,Us,h9],
   fun z=>by
         change G₂.inv z*j*(M*G₂.val z)=1;calc _ = G₂.inv z*(j*M)*G₂.val z:=by simp[JB]
         _ = 1:=by rw[V,Us,G₂.inv_mul]⟩
 have S:h.val a=G₁.val b:=by change G₁.val b*G₂.inv a*G₂.val a=_;rw[JB,G₂.inv_mul,Us]
 have w:h.inv a=G₁.inv b:=by change G₂.inv a*(G₂.val a*G₁.inv b)=_;rw[<- JB,G₂.inv_mul,Ut]
 have W:∀ z:Z,h.val z*i (b,z)*h.inv z=Q:=fun z=>by
  change M*G₂.val z*i (b,z)*(G₂.inv z*j)=Q
  calc
    _ = M*(G₂.val z*i (b,z)*G₂.inv z)*j:=by simp[JB]
    _ = Q:=by rw[h4 z,hp]
 let h0:Set (qn b a):={q | q.1.2=a};let h1:Set (qn b a):={q | q.1.1=b};have ha:Jc h0:=UV.preimage (Jk.comp Ji);have hb:Jc h1:=UV.preimage (Jj.comp Ji);have hh:h0 ∪ h1=Set.univ:=(by ext q;simp only[Set.mem_union,VY,iff_true,h0,h1,Vp];exact q.2.symm)
 have h2:∀(H:C(Y,J2 N)) (f₂:C(Z,J2 N)),f₂ a=H b ->
    Continuous (fun q:qn b a=>if q.1.2=a then H q.1.1 else f₂ q.1.2):=fun H f₂ hu=>by
  rw[<- continuousOn_univ,<- hh];refine VL ?_ ?_ ha hb
  . exact(H.continuous.comp (Jj.comp Ji)).continuousOn.congr fun q hq=>by
      have hs:q.1.2=a:=hq;simp[hs]
  . exact(f₂.continuous.comp (Jk.comp Ji)).continuousOn.congr fun q hq=>by
      have ht:q.1.1=b:=hq;simp only[VU];split_ifs with hz;rw[ht,hz,hu];rfl
 let f:qn b a->J2 N:=fun q=>if q.1.2=a then G₁.val q.1.1 else h.val q.1.2
 let g:qn b a->J2 N:=fun q=>if q.1.2=a then G₁.inv q.1.1 else h.inv q.1.2
 let GW:G2 (qn b a) N:=⟨⟨f,h2 G₁.val h.val S⟩,⟨g,h2 G₁.inv h.inv w⟩,
   fun q=>by change f q*g q=1;dsimp only[f,g];split_ifs;exact G₁.mul_inv _;exact h.mul_inv _,
   fun q=>by change g q*f q=1;dsimp only[f,g];split_ifs;exact G₁.inv_mul _;exact h.inv_mul _⟩
 let R:Id (qn b a):=(Id.zm m).add (Id.t s)
 have h7:IE (U.pullback (yi (qn b a))) R:=
  IE.og rfl GW.symm fun⟨⟨y,z⟩,hmem⟩=>by
    change Q=f ⟨(y,z),hmem⟩*i (y,z)*g ⟨(y,z),hmem⟩;dsimp only[f,g];split_ifs with hz
    . rw[hz];exact(h3 y).symm
    . have hy:y=b:=hmem.resolve_right hz;rw[hy];exact(W z).symm
 have D:=K.T h7;have hi:K.e (U.pullback (yi (qn b a)))=K.l (yi (qn b a)) (K.e A)+(k:K (qn b a)):=(by rw[<- K.k8,show U=v.add (Id.zm s) from rfl];dsimp only[v];rw[K.k2,K.k3,Uu,K.k2,K.k6,QM,QS]);have hj:K.e R=(s:K (qn b a)):=(by dsimp only[R];rw[K.k2,K.k3,Uv,K.k6]);rw[hi,hj] at D;rw[h8,QN,QS];dsimp only[s] at D;push_cast at D;linear_combination D
lemma qg {Y Z:Type}[J5 Y][J5 Z](b:Y) (a:Z):Injective (K.k5 (zm b a) (rfl:zm b a (b,a)=zo b a)):=by
 intro H M h
 suffices ha:∀ w:K.N (qe b a) (zo b a),
    K.l (zm b a) w.1=0->w=0 by
  have hb:K.l (zm b a) (H-M).1=0:=(by change K.l (zm b a) (H.1-M.1)=0;rw[QN,Uq];exact QT Subtype.val h);exact Uq.mp (ha (H-M) hb)
 intro w hw;apply Q6;rcases K.ki w.1 with ⟨A,r,he⟩;have hg:K.e (A.pullback (zm b a))=K.e (Id.t r):=(by have h1:=hw;rw[he,QN,K.k8,QS,Uq] at h1;rw[K.k6];exact h1);rcases K.kh.mp hg with ⟨k,hk⟩;let u:Id (qe b a):=A.add (Id.t k);let s:ℕ:=r+k;let m:ℕ:=u.n;let N:ℕ:=m+s
 let d:C(qe b a,J2 N):=⟨fun q=>z0 (u.P q) (0:J2 s),
    zJ u.P.continuous Jh⟩
 let v:Id (qe b a):=⟨N,d,(u.add (Id.zm s)).idem⟩;let Q:J2 N:=z0 (0:J2 m) (1:J2 s);have hl:IE (u.pullback (zm b a)) (Id.t s):=hk.trans (IE.triv_add r k);have hm:∃ G:G2 (Y×Z) N,∀ p:Y×Z,G.val p*d (zm b a p)*G.inv p=Q:=hl.exists_glConj
 rcases hm with ⟨G,hf⟩;let c:J2 N:=d (zo b a);have W:∀ p∈qn b a,G.val p*c*G.inv p=Q:=(by intro p hp;have hn:zm b a p=zo b a:=zp hp (QW rfl);have:=hf p;rw[hn] at this;exact this)
 have i:∀ p∈qn b a,G.inv p*Q*G.val p=c:=by
  intro p hp;rw[<- W p hp]
  calc
    G.inv p*(G.val p*c*G.inv p)*G.val p
      = (G.inv p*G.val p)*c*(G.inv p*G.val p):=by simp[JB]
    _ = c:=by rw[G.inv_mul,Ut,Us]
 let ho:G2 (Y×Z) N:=G.comp ⟨fun p=>(p.1,a),Jj.prodMk Jh⟩;let hq:G2 (Y×Z) N:=G.comp ⟨fun p=>(b,p.2),Jh.prodMk Jk⟩;let hr:G2 (Y×Z) N:=G.comp (const (Y×Z) (b,a));let V:G2 (Y×Z) N:=(ho.mul hr.symm).mul hq;let f:G2 (Y×Z) N:=V.symm.mul G
 have g:∀ p∈qn b a,f.val p=1:=by
  rintro⟨y,z⟩ (hy | hz)
  . dsimp only at hy;rw[hy];change(G.inv (b,z)*(G.val (b,a)*G.inv (b,a)))*G.val (b,z)=1;rw[G.mul_inv,Us,G.inv_mul]
  . dsimp only at hz
    rw[hz];change(G.inv (b,a)*(G.val (b,a)*G.inv (y,a)))*G.val (y,a)=1
    calc
      (G.inv (b,a)*(G.val (b,a)*G.inv (y,a)))*G.val (y,a)
        = (G.inv (b,a)*G.val (b,a))*(G.inv (y,a)*G.val (y,a)):=by
          simp[JB]
      _ = 1:=by rw[G.inv_mul,G.inv_mul,Ut]
 have j:∀ p∈qn b a,f.inv p=1:=by
  intro p hp
  calc
    f.inv p=f.val p*f.inv p:=by rw[g p hp,Ut]
    _ = 1:=f.mul_inv p
 let h0:C(qe b a,J2 N):=
  qx f.val (fun x hx y hy=>by rw[g x hx,g y hy])
 let h3:C(qe b a,J2 N):=
  qx f.inv (fun x hx y hy=>by rw[j x hx,j y hy])
 let hh:G2 (qe b a) N:=⟨h0,h3,
   fun q=>by rcases Q9 q with ⟨p,rfl⟩;exact f.mul_inv p,
   fun q=>by rcases Q9 q with ⟨p,rfl⟩;exact f.inv_mul p⟩
 let E:Id (qe b a):=⟨N,const _ c,fun _=>v.idem (zo b a)⟩
 have R:IE v E:=by
  refine IE.og rfl hh.symm (fun q=>?_);rcases Q9 q with ⟨⟨y,z⟩,rfl⟩;change c=f.val (y,z)*d (zm b a (y,z))*f.inv (y,z)
  have hi:f.val (y,z)*d (zm b a (y,z))*f.inv (y,z)=
      V.inv (y,z)*Q*V.val (y,z):=by
    change(V.inv (y,z)*G.val (y,z))*d (zm b a (y,z))*(G.inv (y,z)*V.val (y,z))=_
    calc
      (V.inv (y,z)*G.val (y,z))*d (zm b a (y,z)) *
         (G.inv (y,z)*V.val (y,z))
        = V.inv (y,z)*(G.val (y,z)*d (zm b a (y,z))*G.inv (y,z)) *
          V.val (y,z):=by simp[JB]
      _ = V.inv (y,z)*Q*V.val (y,z):=by rw[hf (y,z)]
  rw[hi];change c=(G.inv (b,z)*(G.val (b,a)*G.inv (y,a)))*Q*((G.val (y,a)*G.inv (b,a))*G.val (b,z));have h6:G.inv (y,a)*Q*G.val (y,a)=c:=i (y,a) (QX rfl);have h7:G.val (b,a)*c*G.inv (b,a)=Q:=W (b,a) (QW rfl);have h8:G.inv (b,z)*Q*G.val (b,z)=c:=i (b,z) (QW rfl);symm
  calc
    (G.inv (b,z)*(G.val (b,a)*G.inv (y,a)))*Q *
        ((G.val (y,a)*G.inv (b,a))*G.val (b,z))
      = G.inv (b,z)*G.val (b,a)*(G.inv (y,a)*Q*G.val (y,a)) *
         G.inv (b,a)*G.val (b,z):=by simp[JB]
    _ = G.inv (b,z)*(G.val (b,a)*c*G.inv (b,a))*G.val (b,z):=by
        rw[h6];simp[JB]
    _ = G.inv (b,z)*Q*G.val (b,z):=by rw[h7]
    _ = c:=h8
 rcases K.kq c (v.idem (zo b a)) with ⟨t,U,Vm,ht,hu⟩;have D:IE E (Id.t t):=⟨const _ U,const _ Vm,fun _=>ht,fun _=>hu⟩;have h4:v=u.add (Id.zm s):=rfl;have hd:w.1=(((t:ℤ)-(s:ℤ):ℤ):K (qe b a)):=by have h1:K.e v=(t:K (qe b a)):=(by rw[K.T (R.trans D),K.k6]);have h2:K.e v=K.e A+(k:K (qe b a)):=(by rw[h4];dsimp only[u];rw[K.k2,K.k3,Uu,K.k2,K.k6]);rw[he];dsimp only[s];push_cast;linear_combination h1-h2
 have S:K.k1 (zo b a) w.1=0:=K.k0.mp w.2;rw[hd,K.kr] at S;rw[hd,S,VX];rfl
lemma jL {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z](b:Y) (a:Z) (u:K.N (Y×Z) (b,a)) (c:K.l ⟨fun y:Y=>(y,a),Jl.prodMk Jh⟩ u.1=0) (d:K.l ⟨fun z:Z=>(b,z),Jh.prodMk Jl⟩ u.1=0):∃! w:K.N (qe b a) (zo b a),K.l (zm b a) w.1=u.1:=by have h:K.l (yi (qn b a)) u.1=0:=xP b a u.1 c d;rcases vP (x4 b a) (b,a) (QW rfl) u h with ⟨w,g⟩;refine ⟨w,g,fun i f=>?_⟩;apply qg b a;apply Q6;exact f.trans g.symm
lemma xu {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {a:Y} {b:Z}(u:K.N Y a) (v:K.N Z b):∃! w:K.N (qe a b) (zo a b),K.l (zm a b) w.1=K.l fst u.1*K.l snd v.1:=by
 let d:K.N (Y×Z) (a,b):=
  ⟨K.l fst u.1*K.l snd v.1,by
   rw[K.k0,QO,K.kd,K.kd];have j:K.k1 a u.1=0:=K.k0.mp u.2
   simp[j]⟩
 have k:K.l ⟨fun y:Y=>(y,b),Jl.prodMk Jh⟩ d.1=0:=by
  let f:C(Y,Y×Z):=⟨fun y=>(y,b),Jl.prodMk Jh⟩;change K.l f (K.l fst u.1*K.l snd v.1)=0;rw[QO]
  have m:K.l f (K.l snd v.1)=0:=by
   rw[<- Q7,<- K.o]
   have c:ContinuousMap.snd.comp f=
     (const Unit b).comp (const Y ()):=by
    ext y;rfl
   rw[c,K.o,Q7];have h:K.l (const Unit b) v.1=0:=(map_eq_zero_iff K.k4 K.k4.injective).mp (K.k0.mp v.2);rw[h,QP]
  rw[m,Uw]
 have n:K.l ⟨fun z:Z=>(a,z),Jh.prodMk Jl⟩ d.1=0:=by
  let g:C(Z,Y×Z):=⟨fun z=>(a,z),Jh.prodMk Jl⟩;change K.l g (K.l fst u.1*K.l snd v.1)=0;rw[QO]
  have p:K.l g (K.l fst u.1)=0:=by
   rw[<- Q7,<- K.o]
   have c:ContinuousMap.fst.comp g=
     (const Unit a).comp (const Z ()):=by
    ext z;rfl
   rw[c,K.o,Q7];have i:K.l (const Unit a) u.1=0:=(map_eq_zero_iff K.k4 K.k4.injective).mp (K.k0.mp u.2);rw[i,QP]
  rw[p,Ux]
 exact jL a b d k n
def zq {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(u:K.N Y b) (v:K.N Z a):K.N (qe b a) (zo b a):=(xu u v).choose
lemma zO {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(u:K.N Y b) (v:K.N Z a):K.l (zm b a) (zq u v).1=K.l fst u.1*K.l snd v.1:=(xu u v).choose_spec.1
lemma vc {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {d:Y} {c:Z}(a b:K.N Y d) (v:K.N Z c):zq (a+b) v=zq a v+zq b v:=by apply qg d c;apply Q6;change K.l (zm d c) (zq (a+b) v).1=K.l (zm d c) ((zq a v).1+(zq b v).1);rw[QM,zO,zO,zO];change K.l fst (a.1+b.1)*K.l snd v.1=_;rw[QM,UH]
lemma vB {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {a:Y} {b:Z}(v:K.N Z b):zq (0:K.N Y a) v=0:=by apply qg a b;apply Q6;change K.l (zm a b) (zq (0:K.N Y a) v).1=K.l (zm a b) 0;rw[zO,QP];change K.l fst 0*_ = 0;rw[QP,Ux]
lemma jG {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(k:ℤ) (u:K.N Y b) (v:K.N Z a):zq (k•u) v=k•zq u v:=by apply qg b a;apply Q6;change K.l (zm b a) (zq (k•u) v).1=K.l (zm b a) (k•(zq u v).1);rw[QR,zO,zO];change K.l fst (k•u.1)*K.l snd v.1=_;rw[QR,smul_mul_assoc]
lemma vj {Y Z:Type}[J5 Y][J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(k:ℤ) (u:K.N Y b) (v:K.N Z a):zq u (k•v)=k•zq u v:=by apply qg b a;apply Q6;change K.l (zm b a) (zq u (k•v)).1=K.l (zm b a) (k•(zq u v).1);rw[QR,zO,zO];change K.l fst u.1*K.l snd (k•v.1)=_;rw[QR,mul_smul_comm]
def ww {d i c h:Type}[J5 d][J5 i][J5 c][J5 h] {j:d} {k:i} {b:c} {a:h}(f:C(d,c)) (m:f j=b) (g:C(i,h)) (n:g k=a):C(qe j k,qe b a):=qx ((zm b a).comp (f.prodMap g))
 (fun p v q w=>by
  have t:(zm b a) ((f.prodMap g) p)=zo b a:=by
   rcases v with r | s
   . change zm b a (f p.1,g p.2)=zo b a;rw[r,m];exact qK b a (g p.2)
   . change zm b a (f p.1,g p.2)=zo b a;rw[s,n];exact qP b a (f p.1)
  have u:(zm b a) ((f.prodMap g) q)=zo b a:=by
   rcases w with r | s
   . change zm b a (f q.1,g q.2)=zo b a;rw[r,m];exact qK b a (g q.2)
   . change zm b a (f q.1,g q.2)=zo b a;rw[s,n];exact qP b a (f q.1)
  exact t.trans u.symm)
lemma jd {h j c i:Type}[J5 h][J5 j][J5 c][J5 i] {d:h} {k:j} {b:c} {a:i}(f:C(h,c)) (m:f d=b) (g:C(j,i)) (n:g k=a):ww f m g n (zo d k)=zo b a:=by change zm b a (f d,g k)=zo b a;rw[m,n];rfl
lemma wI {d h a b:Type}[J5 d][J5 h][J6 d][J7 d][J6 h][J7 h][J5 a][J5 b][J6 a][J7 a][J6 b][J7 b] {c:d} {i:h} {k:a} {j:b}(f:C(d,a)) (m:f c=k) (g:C(h,b)) (n:g i=j) (u:K.N a k) (v:K.N b j):K.k5 (ww f m g n) (jd f m g n) (zq u v)=zq (K.k5 f m u) (K.k5 g n v):=by
 apply qg c i;apply Q6;change K.l (zm c i) (K.l (ww f m g n) (zq u v).1)=K.l (zm c i) (zq (K.k5 f m u) (K.k5 g n v)).1;rw[<- Q7,<- K.o]
 have q:(ww f m g n).comp (zm c i)=
   (zm k j).comp (f.prodMap g):=by
  ext p;rfl
 rw[q,K.o,Q7,zO,zO,QO,<- Q7,<- K.o,<- Q7,<- K.o];have r:ContinuousMap.fst.comp (f.prodMap g)=f.comp fst:=(by ext p;rfl);have s:ContinuousMap.snd.comp (f.prodMap g)=g.comp snd:=(by ext p;rfl);rw[r,s,K.o,K.o];rfl
end
section
open scoped Matrix
variable {X Y:Type} [J5 X] [J5 Y]
lemma jH {m n d c:Type}(b:m≃ d) (a:n≃ c):reindex b a (0:Ja m n J)=0:=by ext i j;simp[JM,JL]
lemma kx {m n d c:Type}(b:m≃ d) (a:n≃ c) (A B:Ja m n J):reindex b a (A+B)=reindex b a A+reindex b a B:=by ext i j;simp[JM,JL]
lemma z8 {c a b:Type}[J8 a] {f:X->Ja c a J} {g:X->Ja a b J}(d:Continuous f) (h:Continuous g):Continuous (fun x=>f x*g x):=by rw[z2] at d h ⊢;intro i j;simp only[JC];exact Jp univ (fun k _=>(d i k).mul (h k j))
def j9 {ι:Type}[J8 ι] {N:ℕ}(e:ι≃ O N)
  (P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):Id X where
 n:=N
 P:=⟨fun x=>reindex e e (P x),zM e e P.continuous⟩
 idem x:=by
  change reindex e e (P x)*reindex e e (P x)=reindex e e (P x);rw[q9,a x]
def K.L {ι:Type}[J8 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):K X:=K.e (j9 (Fintype.equivFin ι) P a)
lemma K.kj {a b:Type}[J8 a][J8 b](d:C(X,Ja a a J)) (f:∀ x,d x*d x=d x) (c:C(X,Ja b b J)) (g:∀ x,c x*c x=c x) (U:C(X,Ja a b J)) (V:C(X,Ja b a J)) (h:∀ x,U x*V x=d x) (i:∀ x,V x*U x=c x):K.L d f=K.L c g:=by
 let j:=Fintype.equivFin a;let k:=Fintype.equivFin b;apply K.T
 refine ⟨⟨fun x=>reindex j k (U x),zM j k U.continuous⟩,
   ⟨fun x=>reindex k j (V x),zM k j V.continuous⟩,
   fun x=>?_,fun x=>?_⟩
 . change reindex j k (U x)*reindex k j (V x)=reindex j j (d x);rw[q9,h x]
 . change reindex k j (V x)*reindex j k (U x)=reindex k k (c x);rw[q9,i x]
lemma K.ka {ι:Type}[J8 ι](P Q:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x) (b:∀ x,Q x*Q x=Q x) (h:∀ x,P x=Q x):K.L P a=K.L Q b:=
 K.kj P a Q b P P a (fun x=>by rw[a x,h x])
lemma K.k9 {b c:Type}[J8 b][J8 c](e:b≃ c) (a:C(X,Ja b b J)) (f:∀ x,a x*a x=a x) (d:C(X,Ja c c J)) (g:∀ x,d x*d x=d x) (h:∀ x i j,d x (e i) (e j)=a x i j):K.L a f=K.L d g:=by
 have m:Continuous (fun x=>Je (fun(i:b) (j:c)=>a x i (e.symm j))):=by rw[z2];intro i j;exact(z2.mp a.continuous) i (e.symm j)
 have n:Continuous (fun x=>Je (fun(i:c) (j:b)=>a x (e.symm i) j)):=by rw[z2];intro i j;exact(z2.mp a.continuous) (e.symm i) j
 refine K.kj a f d g ⟨_,m⟩ ⟨_,n⟩ (fun x=>?_) (fun x=>?_)
 . ext i j;simp only[Q5,JC,JG];rw[e.symm.sum_comp (fun k=>a x i k*a x k j)];simpa[JC] using QU (QU (f x) i) j
 . ext i j;simp only[Q5,JC,JG];have p:=QU (QU (f x) (e.symm i)) (e.symm j);simp only[JC] at p;rw[p,<- h x (e.symm i) (e.symm j),e.apply_symm_apply,e.apply_symm_apply]
lemma K.k7 (A:Id X):K.L A.P A.idem=K.e A:=by
 let e:=Fintype.equivFin (O A.n);apply K.T
 refine ⟨⟨fun x=>reindex e (Jf (O A.n)) (A.P x),
    zM e (Jf (O A.n)) A.P.continuous⟩,
   ⟨fun x=>reindex (Jf (O A.n)) e (A.P x),
    zM (Jf (O A.n)) e A.P.continuous⟩,
   fun x=>?_,fun x=>?_⟩
 . change reindex e (Jf (O A.n)) (A.P x)*reindex (Jf (O A.n)) e (A.P x)=reindex e e (A.P x);rw[q9,A.idem x]
 . change reindex (Jf (O A.n)) e (A.P x)*reindex e (Jf (O A.n)) (A.P x)=A.P x;rw[q9,A.idem x];ext i j;rfl
lemma K.kk {ι:Type}[J8 ι]:K.L (const X (0:Ja ι ι J)) (fun _=>JU 0)=0:=by rw[<- K.k3 (X:=X) (card ι),<- K.k7];exact K.kj _ _ _ _ (const X 0) (const X 0) (fun _=>JU 0) (fun _=>JU 0)
lemma K.ke {ι:Type}[J8 ι](b a:C(X,Ja ι ι J)) (c:∀ x,b x*b x=b x) (d:∀ x,a x*a x=a x) (f:∀ x,b x*a x=0) (g:∀ x,a x*b x=0):K.L ⟨fun x=>b x+a x,b.continuous.add a.continuous⟩
   (fun x=>by
    change(b x+a x)*(b x+a x)=b x+a x
    rw[UH,UG,UG,c x,d x,f x,g x,Uu,Uv])=
   K.L b c+K.L a d:=by
 let e:=Fintype.equivFin ι;dsimp only[K.L];rw[<- K.k2];apply K.T;let h:C(X,Ja (O (card ι)) (O (card ι)) J):=⟨fun x=>reindex e e (b x),zM e e b.continuous⟩;let i:C(X,Ja (O (card ι)) (O (card ι)) J):=⟨fun x=>reindex e e (a x),zM e e a.continuous⟩
 let j:C(X,Ja (O (card ι)) (O (card ι)) J):=⟨fun x=>reindex e e (b x+a x),
   zM e e (b.continuous.add a.continuous)⟩
 have k:∀ x,h x*h x=h x:=fun x=>by change reindex e e (b x)*reindex e e (b x)=reindex e e (b x);rw[q9,c x]
 have m:∀ x,i x*i x=i x:=fun x=>by change reindex e e (a x)*reindex e e (a x)=reindex e e (a x);rw[q9,d x]
 have n:∀ x,h x*i x=0:=fun x=>by change reindex e e (b x)*reindex e e (a x)=0;rw[q9,f x,jH]
 have p:∀ x,i x*h x=0:=fun x=>by change reindex e e (a x)*reindex e e (b x)=0;rw[q9,g x,jH]
 have q:∀ x,j x*j x=j x:=fun x=>by change reindex e e (b x+a x)*reindex e e (b x+a x)=reindex e e (b x+a x);rw[q9,UH,UG,UG,c x,d x,f x,g x,Uu,Uv]
 exact IE.ofOrthogonalSumSame h i j k m q n p (fun x=>kx e e (b x) (a x))
lemma K.kp (f:C(Y,X)) {ι:Type}[J8 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):K.l f (K.L P a)=K.L (P.comp f) (fun y=>a (f y)):=by dsimp only[K.L];rw[K.k8];rfl
def zg {a b:Type}(A:Ja a a J) (B:Ja b b J):Ja (a×b) (a×b) J:=Je fun p q=>A p.1 q.1*B p.2 q.2
lemma qz {f g:Type}[J8 f][J8 g](c a:Ja f f J) (d b:Ja g g J):zg c d*zg a b=zg (c*a) (d*b):=by
 ext p q;simp only[zg,JC,JG,Qp]
 calc
  ∑ k₁,∑ k₂,c p.1 k₁*d p.2 k₂*(a k₁ q.1*b k₂ q.2)
    = ∑ k₁,∑ k₂,(c p.1 k₁*a k₁ q.1)*(d p.2 k₂*b k₂ q.2):=by
     refine Qc rfl fun k₁ _=>Qc rfl fun k₂ _=>?_;ring
  _ = (∑ k₁,c p.1 k₁*a k₁ q.1)*(∑ k₂,d p.2 k₂*b k₂ q.2):=by
     simp only[<- Qe,<- Qf]
lemma vC {a b:Type} {f:X->Ja a a J} {g:X->Ja b b J}(d:Continuous f) (c:Continuous g):Continuous (fun x=>zg (f x) (g x)):=by rw[z2] at d c ⊢;intro p q;exact(d p.1 q.1).mul (c p.2 q.2)
lemma K.kc {c d:Type}[J8 c][J8 d](b:C(X,Ja c c J)) (f:∀ x,b x*b x=b x) (a:C(X,Ja d d J)) (g:∀ x,a x*a x=a x):K.L ⟨fun x=>zg (b x) (a x),vC b.continuous a.continuous⟩ (fun x=>by change zg (b x) (a x)*zg (b x) (a x)=zg (b x) (a x);rw[qz,f x,g x])=K.L b f*K.L a g:=by let h:=Fintype.equivFin c;let i:=Fintype.equivFin d;let j:=j9 h b f;let k:=j9 i a g;change K.L _ _ = K.e j*K.e k;rw[<- K.ku,<- K.k7 (j.mul k)];let e:(c×d)≃ O (card c*card d):=(prodCongr h i).trans J4;refine K.k9 e _ _ (j.mul k).P (j.mul k).idem (fun x p q=>?_);change qc (j.P x) (k.P x) (J4 (h p.1,i p.2)) (J4 (h q.1,i q.2))=b x p.1 q.1*a x p.2 q.2;rw[y7];change b x (h.symm (J4.symm (J4 (h p.1,i p.2))).1) (h.symm (J4.symm (J4 (h q.1,i q.2))).1)*a x (i.symm (J4.symm (J4 (h p.1,i p.2))).2) (i.symm (J4.symm (J4 (h q.1,i q.2))).2)=b x p.1 q.1*a x p.2 q.2;simp only[JX]
lemma K.ofMat_subblock {c ι:Type}[J8 c][J8 ι][J9 ι](j:c->ι) (m:Injective j) (Q:C(X,Ja c c J)) (h:∀ x,Q x*Q x=Q x) (P:C(X,Ja ι ι J)) (d:∀ x,P x*P x=P x) (g:∀ x a b,P x (j a) (j b)=Q x a b) (f:∀ x i₁ i₂,(i₁ ∉ Set.range j\/i₂ ∉ Set.range j)->P x i₁ i₂=0):K.L P d=K.L Q h:=by
 have n:Continuous (fun x=>Je (fun(i:ι) (b:c)=>P x i (j b))):=by rw[z2];intro i b;exact(z2.mp P.continuous) i (j b)
 have p:Continuous (fun x=>Je (fun(a:c) (i:ι)=>P x (j a) i)):=by rw[z2];intro a i;exact(z2.mp P.continuous) (j a) i
 refine K.kj P d Q h ⟨_,n⟩ ⟨_,p⟩ (fun x=>?_) (fun x=>?_)
 . ext i₁ i₂
   simp only[Q5,JC,JG];have q:=QU (QU (d x) i₁) i₂;simp only[JC] at q;rw[<- q]
   have r:∑ k∈Finset.univ.image j,P x i₁ k*P x k i₂=
     ∑ k:ι,P x i₁ k*P x k i₂:=by
    refine UW (Vj _) (fun k _ u=>?_);have s:k ∉ Set.range j:=(by rintro⟨a,rfl⟩;exact u (Finset.mem_image_of_mem j (Qd a)));rw[f x i₁ k (QX s),Ux]
   rw[<- r,Finset.sum_image (fun a _ b _ t=>m t)]
 . ext a b;simp only[Q5,JC,JG];have q:=QU (QU (d x) (j a)) (j b);simp only[JC] at q;rw[q,g x a b]
def qd {ι:Type}[J8 ι][J9 ι](a:Jg ι):Ja ι ι J:=Je fun i j=>if a i=j then 1 else 0
lemma zP {ι:Type}[J8 ι][J9 ι](a b:Jg ι):qd a*qd b=qd (a.trans b):=by
 ext i j;simp only[JC,qd,JG,Q0];rw[Ql (a i)]
 . by_cases h:b (a i)=j <;> simp[h]
 . intro k _ c;have:a i≠k:=c.symm;simp[this]
 . intro h;exact absurd (Qd (a i)) h
lemma wJ {ι:Type}[J8 ι][J9 ι]:qd (Jf ι)=1:=by ext i j;simp only[qd,JG,Ya,JF]
lemma jf {ι:Type}[J8 ι][J9 ι](a:Jg ι) (M:Ja ι ι J):qd a*M=Je fun i j=>M (a i) j:=by
 ext i j;simp only[JC,qd,JG];rw[Ql (a i)]
 . simp
 . intro k _ b;have:a i≠k:=b.symm;simp[this]
 . intro h;exact absurd (Qd (a i)) h
lemma kM {ι:Type}[J8 ι][J9 ι](a:Jg ι) (M:Ja ι ι J):M*qd a=Je fun i j=>M i (a.symm j):=by
 ext i j;simp only[JC,qd,JG];rw[Ql (a.symm j)]
 . simp
 . intro k _ c
   have:a k≠j:=fun h=>c (by rw[<- h,JX])
   simp[this]
 . intro h;exact absurd (Qd (a.symm j)) h
def ω₃:J:=(-1+(sqrt 3:J)*Jb)/2
lemma ω₃_sq_add_ω₃_add_one:ω₃^2+ω₃+1=0:=by
 have b:(sqrt 3:J)^2=3:=by norm_cast;exact Qr (by norm_num:(0:J1)<=3)
 dsimp only[ω₃];ring_nf;rw[Complex.I_sq,b];ring
lemma ω₃_cube:ω₃^3=1:=by linear_combination (ω₃-1)*ω₃_sq_add_ω₃_add_one
def z4 {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J):O 2->Ja ι ι J
 | 0=>((1:J)/2)•(1+U)
 | 1=>((1:J)/2)•(1-U)
def z6 {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J):O 3->Ja ι ι J
 | 0=>((1:J)/3)•(1+V+V*V)
 | 1=>((1:J)/3)•(1+ω₃•V+(ω₃^2)•(V*V))
 | 2=>((1:J)/3)•(1+(ω₃^2)•V+ω₃•(V*V))
lemma qT {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J) (a:U*U=1) (r s:O 2):z4 U r*z4 U s=if r=s then z4 U r else 0:=by
 fin_cases r <;> fin_cases s <;>
  (try rw[Ud rfl]) <;> (try rw[Ue (by decide)]) <;>
  (dsimp only[z4]
   simp only[JD,JE,UH,UG,UI,UJ,Ut,Us,a];ext i j;simp only[JJ,JK,JH,JI,QL]
   ring)
lemma z0L {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J):z4 U 0+z4 U 1=1:=by ext i j;simp only[z4,JJ,JH,JK,QL];ring
lemma q7 {a b:Type}[J8 a][J9 a][J8 b][J9 b](d:Ja a a J) (c:Ja b b J) (A:Ja a b J) (h:d*A=A*c) (r:O 2):z4 d r*A=A*z4 c r:=by
 fin_cases r <;>
  simp only[z4,JD,JE,Matrix.add_mul,Matrix.mul_add,JV,JW,JS,JR,h]
lemma y5 {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J) (a:V*V*V=1) (r s:O 3):z6 V r*z6 V s=if r=s then z6 V r else 0:=by
 have f:V*V*(V*V)=V:=by
  calc
    V*V*(V*V)=(V*V*V)*V:=by simp[JB]
    _ = V:=by rw[a,Ut]
 have d:V*(V*V)=1:=by rw[<- JB,a]
 have b:=ω₃_sq_add_ω₃_add_one;have c:=ω₃_cube
 fin_cases r <;> fin_cases s <;>
  (try rw[Ud rfl]) <;> (try rw[Ue (by decide)]) <;>
  (dsimp only[z6]
   simp only[JD,JE,UH,UG,Ut,Us,a,d,f];ext i j;simp only[JJ,JH,JI,QL]
   first
   | ring1
   | linear_combination (1/9*((1:Ja ι ι J) i j+V i j+(V*V) i j))*b
   | linear_combination (1/9*(V i j*ω₃+(V*V) i j))*(ω₃-1)*b
   | linear_combination (1/9*(V i j+(V*V) i j*ω₃))*(ω₃-1)*b
   | linear_combination (1/9*(V i j*(ω₃+1)+(V*V) i j))*b
   | linear_combination (1/9*(V i j+(V*V) i j*(ω₃+1)))*b
   | linear_combination
       (1/9*((1:Ja ι ι J) i j*0+V i j*(ω₃^2+ω₃+1)+(V*V) i j*0))*b
   | (have g:ω₃^4=ω₃:=by linear_combination ω₃*c
      have h:ω₃^2=-ω₃-1:=(by linear_combination b);ring_nf;simp only[c,g,h]
      ring))
lemma qj {c d:Type}[J8 c][J9 c][J8 d][J9 d](a:Ja c c J) (b:Ja d d J) (A:Ja c d J) (h:a*A=A*b) (r:O 3):z6 a r*A=A*z6 b r:=by
 have f:a*a*A=A*(b*b):=by
  calc
   a*a*A=a*(a*A):=JB _ _ _
   _ = a*(A*b):=by rw[h]
   _ = (a*A)*b:=(JB _ _ _).symm
   _ = (A*b)*b:=by rw[h]
   _ = A*(b*b):=JB _ _ _
 fin_cases r <;>
  simp only[z6,JD,JE,Matrix.add_mul,Matrix.mul_add,JS,JR,h,f]
lemma jM {ι:Type}[J8 ι][J9 ι](a b:Ja ι ι J):z4 (a*b) 0=z4 a 0*z4 b 0+z4 a 1*z4 b 1/\z4 (a*b) 1=z4 a 0*z4 b 1+z4 a 1*z4 b 0:=by
 constructor <;>
 . dsimp only[z4];simp only[JD,JE,UH,UG,UI,UJ,Ut,Us];ext i j;simp only[JJ,JK,JH,QL];ring
lemma xQ {ι:Type}[J8 ι][J9 ι](a b:Ja ι ι J) (c:a*b=b*a):z6 (a*b) 0=z6 a 0*z6 b 0+z6 a 1*z6 b 2+z6 a 2*z6 b 1/\z6 (a*b) 1=z6 a 0*z6 b 1+z6 a 1*z6 b 0+z6 a 2*z6 b 2:=by
 have k:(a*b)*(a*b)=(a*a)*(b*b):=by
   calc
    (a*b)*(a*b)=a*(b*a)*b:=by simp[JB]
    _ = a*(a*b)*b:=by rw[c]
    _ = (a*a)*(b*b):=by simp[JB]
 have f:=ω₃_sq_add_ω₃_add_one;have d:=ω₃_cube;have g:ω₃^4=ω₃:=(by linear_combination ω₃*d);have h:ω₃^2=-ω₃-1:=(by linear_combination f);constructor <;>
 . dsimp only[z6];rw[k];simp only[JD,JE,UH,UG,Ut,Us];ext i j;simp only[JJ,JH,QL];ring_nf;simp only[d,g,h];ring
lemma kN {ι:Type}[J8 ι][J9 ι](b a c:Ja ι ι J):z4 (b*a*c) 0=z4 b 0*z4 a 0*z4 c 0+z4 b 0*z4 a 1*z4 c 1+z4 b 1*z4 a 0*z4 c 1+z4 b 1*z4 a 1*z4 c 0/\z4 (b*a*c) 1=z4 b 1*z4 a 1*z4 c 1+z4 b 1*z4 a 0*z4 c 0+z4 b 0*z4 a 1*z4 c 0+z4 b 0*z4 a 0*z4 c 1:=by
 have d:=jM b a;have f:=jM (b*a) c;constructor
 . rw[f.1,d.1,d.2,UH,UH];abel
 . rw[f.2,d.1,d.2,UH,UH];abel
def yA {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J) (b:U*U=1) (P:C(X,Ja ι ι J)) (c:∀ x,P x*P x=P x) (a:∀ x,U*P x=P x*U):K X:=K.L ⟨fun x=>z4 U 0*P x,z8 Jh P.continuous⟩
  (fun x=>by
   change z4 U 0*P x*(z4 U 0*P x)=z4 U 0*P x
   calc
    z4 U 0*P x*(z4 U 0*P x)
      = z4 U 0*(P x*z4 U 0)*P x:=by simp[JB]
    _ = z4 U 0*(z4 U 0*P x)*P x:=by rw[<- q7 U U (P x) (a x) 0]
    _ = (z4 U 0*z4 U 0)*(P x*P x):=by simp[JB]
    _ = z4 U 0*P x:=by rw[qT U b 0 0,Ud rfl,c x]) -
 K.L ⟨fun x=>z4 U 1*P x,z8 Jh P.continuous⟩
  (fun x=>by
   change z4 U 1*P x*(z4 U 1*P x)=z4 U 1*P x
   calc
    z4 U 1*P x*(z4 U 1*P x)
      = z4 U 1*(P x*z4 U 1)*P x:=by simp[JB]
    _ = z4 U 1*(z4 U 1*P x)*P x:=by rw[<- q7 U U (P x) (a x) 1]
    _ = (z4 U 1*z4 U 1)*(P x*P x):=by simp[JB]
    _ = z4 U 1*P x:=by rw[qT U b 1 1,Ud rfl,c x])
def yB {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J) (b:V*V*V=1) (P:C(X,Ja ι ι J)) (c:∀ x,P x*P x=P x) (a:∀ x,V*P x=P x*V):K X:=K.L ⟨fun x=>z6 V 0*P x,z8 Jh P.continuous⟩
  (fun x=>by
   change z6 V 0*P x*(z6 V 0*P x)=z6 V 0*P x
   calc
    z6 V 0*P x*(z6 V 0*P x)
      = z6 V 0*(P x*z6 V 0)*P x:=by simp[JB]
    _ = z6 V 0*(z6 V 0*P x)*P x:=by rw[<- qj V V (P x) (a x) 0]
    _ = (z6 V 0*z6 V 0)*(P x*P x):=by simp[JB]
    _ = z6 V 0*P x:=by rw[y5 V b 0 0,Ud rfl,c x]) -
 K.L ⟨fun x=>z6 V 1*P x,z8 Jh P.continuous⟩
  (fun x=>by
   change z6 V 1*P x*(z6 V 1*P x)=z6 V 1*P x
   calc
    z6 V 1*P x*(z6 V 1*P x)
      = z6 V 1*(P x*z6 V 1)*P x:=by simp[JB]
    _ = z6 V 1*(z6 V 1*P x)*P x:=by rw[<- qj V V (P x) (a x) 1]
    _ = (z6 V 1*z6 V 1)*(P x*P x):=by simp[JB]
    _ = z6 V 1*P x:=by rw[y5 V b 1 1,Ud rfl,c x])
lemma xe {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J) (h:U*U=1) (b a:C(X,Ja ι ι J)) (f:∀ x,b x*b x=b x) (g:∀ x,a x*a x=a x) (i:∀ x,b x*a x=0) (j:∀ x,a x*b x=0) (c:∀ x,U*b x=b x*U) (d:∀ x,U*a x=a x*U):yA U h ⟨fun x=>b x+a x,b.continuous.add a.continuous⟩
    (fun x=>by
     change(b x+a x)*(b x+a x)=b x+a x
     rw[UH,UG,UG,f x,g x,i x,j x,Uu,Uv])
    (fun x=>by
     change U*(b x+a x)=(b x+a x)*U
     rw[UG,UH,c x,d x])=
    yA U h b f c+yA U h a g d:=by
 have k:∀ r:O 2,K.L ⟨fun x=>z4 U r*(b x+a x),
       z8 Jh (b.continuous.add a.continuous)⟩
     (fun x=>by
       change z4 U r*(b x+a x)*(z4 U r*(b x+a x))=_
       have m:z4 U r*(b x+a x)=(b x+a x)*z4 U r:=
        q7 U U (b x+a x) (by rw[UG,UH,c x,d x]) r
       calc
        z4 U r*(b x+a x)*(z4 U r*(b x+a x))
          = z4 U r*((b x+a x)*z4 U r)*(b x+a x):=by simp[JB]
        _ = (z4 U r*z4 U r)*((b x+a x)*(b x+a x)):=by
           rw[<- m];simp[JB]
        _ = z4 U r*(b x+a x):=by
           have n:(b x+a x)*(b x+a x)=b x+a x:=by rw[UH,UG,UG,f x,g x,i x,j x,Uu,Uv]
           rw[qT U h r r,Ud rfl,n])=
    K.L ⟨fun x=>z4 U r*b x,z8 Jh b.continuous⟩
     (fun x=>by
       change z4 U r*b x*(z4 U r*b x)=_
       calc
        z4 U r*b x*(z4 U r*b x)
          = z4 U r*(b x*z4 U r)*b x:=by simp[JB]
        _ = (z4 U r*z4 U r)*(b x*b x):=by
           rw[<- q7 U U (b x) (c x) r];simp[JB]
        _ = z4 U r*b x:=by rw[qT U h r r,Ud rfl,f x]) +
    K.L ⟨fun x=>z4 U r*a x,z8 Jh a.continuous⟩
     (fun x=>by
       change z4 U r*a x*(z4 U r*a x)=_
       calc
        z4 U r*a x*(z4 U r*a x)
          = z4 U r*(a x*z4 U r)*a x:=by simp[JB]
        _ = (z4 U r*z4 U r)*(a x*a x):=by
           rw[<- q7 U U (a x) (d x) r];simp[JB]
        _ = z4 U r*a x:=by rw[qT U h r r,Ud rfl,g x]):=by
  intro r;rw[<- K.ke]
  . exact K.ka _ _ _ _ (fun x=>UG _ _ _)
  . intro x
    change z4 U r*b x*(z4 U r*a x)=0
    calc
     z4 U r*b x*(z4 U r*a x)
       = z4 U r*(b x*z4 U r)*a x:=by simp[JB]
     _ = (z4 U r*z4 U r)*(b x*a x):=by
        rw[<- q7 U U (b x) (c x) r];simp[JB]
     _ = 0:=by rw[i x,JT]
  . intro x
    change z4 U r*a x*(z4 U r*b x)=0
    calc
     z4 U r*a x*(z4 U r*b x)
       = z4 U r*(a x*z4 U r)*b x:=by simp[JB]
     _ = (z4 U r*z4 U r)*(a x*b x):=by
        rw[<- q7 U U (a x) (d x) r];simp[JB]
     _ = 0:=by rw[j x,JT]
 dsimp only[yA];have p:=k 0;have q:=k 1;change(K.L ⟨fun x=>z4 U 0*(b x+a x),_⟩ _)-(K.L ⟨fun x=>z4 U 1*(b x+a x),_⟩ _)=_;rw[p,q];ring
lemma js {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J) (h:V*V*V=1) (b a:C(X,Ja ι ι J)) (f:∀ x,b x*b x=b x) (g:∀ x,a x*a x=a x) (i:∀ x,b x*a x=0) (j:∀ x,a x*b x=0) (d:∀ x,V*b x=b x*V) (c:∀ x,V*a x=a x*V):yB V h ⟨fun x=>b x+a x,b.continuous.add a.continuous⟩
    (fun x=>by
     change(b x+a x)*(b x+a x)=b x+a x
     rw[UH,UG,UG,f x,g x,i x,j x,Uu,Uv])
    (fun x=>by
     change V*(b x+a x)=(b x+a x)*V
     rw[UG,UH,d x,c x])=
    yB V h b f d+yB V h a g c:=by
 have k:∀ r:O 3,K.L ⟨fun x=>z6 V r*(b x+a x),
       z8 Jh (b.continuous.add a.continuous)⟩
     (fun x=>by
       change z6 V r*(b x+a x)*(z6 V r*(b x+a x))=_
       have m:z6 V r*(b x+a x)=(b x+a x)*z6 V r:=
        qj V V (b x+a x) (by rw[UG,UH,d x,c x]) r
       calc
        z6 V r*(b x+a x)*(z6 V r*(b x+a x))
          = z6 V r*((b x+a x)*z6 V r)*(b x+a x):=by simp[JB]
        _ = (z6 V r*z6 V r)*((b x+a x)*(b x+a x)):=by
           rw[<- m];simp[JB]
        _ = z6 V r*(b x+a x):=by
           have n:(b x+a x)*(b x+a x)=b x+a x:=by rw[UH,UG,UG,f x,g x,i x,j x,Uu,Uv]
           rw[y5 V h r r,Ud rfl,n])=
    K.L ⟨fun x=>z6 V r*b x,z8 Jh b.continuous⟩
     (fun x=>by
       change z6 V r*b x*(z6 V r*b x)=_
       calc
        z6 V r*b x*(z6 V r*b x)
          = z6 V r*(b x*z6 V r)*b x:=by simp[JB]
        _ = (z6 V r*z6 V r)*(b x*b x):=by
           rw[<- qj V V (b x) (d x) r];simp[JB]
        _ = z6 V r*b x:=by rw[y5 V h r r,Ud rfl,f x]) +
    K.L ⟨fun x=>z6 V r*a x,z8 Jh a.continuous⟩
     (fun x=>by
       change z6 V r*a x*(z6 V r*a x)=_
       calc
        z6 V r*a x*(z6 V r*a x)
          = z6 V r*(a x*z6 V r)*a x:=by simp[JB]
        _ = (z6 V r*z6 V r)*(a x*a x):=by
           rw[<- qj V V (a x) (c x) r];simp[JB]
        _ = z6 V r*a x:=by rw[y5 V h r r,Ud rfl,g x]):=by
  intro r;rw[<- K.ke]
  . exact K.ka _ _ _ _ (fun x=>UG _ _ _)
  . intro x
    change z6 V r*b x*(z6 V r*a x)=0
    calc
     z6 V r*b x*(z6 V r*a x)
       = z6 V r*(b x*z6 V r)*a x:=by simp[JB]
     _ = (z6 V r*z6 V r)*(b x*a x):=by
        rw[<- qj V V (b x) (d x) r];simp[JB]
     _ = 0:=by rw[i x,JT]
  . intro x
    change z6 V r*a x*(z6 V r*b x)=0
    calc
     z6 V r*a x*(z6 V r*b x)
       = z6 V r*(a x*z6 V r)*b x:=by simp[JB]
     _ = (z6 V r*z6 V r)*(a x*b x):=by
        rw[<- qj V V (a x) (c x) r];simp[JB]
     _ = 0:=by rw[j x,JT]
 dsimp only[yB];have p:=k 0;have q:=k 1;change(K.L ⟨fun x=>z6 V 0*(b x+a x),_⟩ _)-(K.L ⟨fun x=>z6 V 1*(b x+a x),_⟩ _)=_;rw[p,q];ring
lemma xv {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J) (a:U*U=1) (Q:C(X,Ja ι ι J)) (b:∀ x,Q x*Q x=Q x) (f:∀ x,Q x*U*Q x=0) (P:C(X,Ja ι ι J)) (g:∀ x,P x*P x=P x) (c:∀ x,U*P x=P x*U) (d:∀ x,P x=Q x+U*Q x*U):yA U a P g c=0:=by
 have h:∀ r:O 2,K.L ⟨fun x=>z4 U r*P x,z8 Jh P.continuous⟩
      (fun x=>by
       change z4 U r*P x*(z4 U r*P x)=_
       calc
         z4 U r*P x*(z4 U r*P x)
           = z4 U r*(P x*z4 U r)*P x:=by simp[JB]
         _ = (z4 U r*z4 U r)*(P x*P x):=by
            rw[<- q7 U U (P x) (c x) r];simp[JB]
         _ = z4 U r*P x:=by rw[qT U a r r,Ud rfl,g x])=
    K.L Q b:=by
  intro r
  refine K.kj _ _ Q b ⟨fun x=>z4 U r*Q x,z8 Jh Q.continuous⟩ ⟨fun x=>(2:J)•(Q x*z4 U r),
      by rw[z2];intro i j;exact((z2.mp (z8 Q.continuous Jh)) i j).const_smul (2:J)⟩
    (fun x=>?_) (fun x=>?_)
  . change z4 U r*Q x*((2:J)•(Q x*z4 U r))=z4 U r*P x
    rw[d x]
    have k:z4 U r*Q x*((2:J)•(Q x*z4 U r))=
       (2:J)•(z4 U r*Q x*z4 U r):=by
      rw[JE];congr 1
      calc
       z4 U r*Q x*(Q x*z4 U r)
         = z4 U r*(Q x*Q x)*z4 U r:=by simp[JB]
       _ = z4 U r*Q x*z4 U r:=by rw[b x]
    rw[k];have m:∀ A:Ja ι ι J,U*(U*A)=A:=fun A=>by rw[<- JB,a,Ut]
    fin_cases r <;>
    . dsimp only[z4];simp only[JD,JE,QF,UH,UG,UI,UJ,Ut,Us,JB,m];ext i j;simp only[JJ,JK,JH,QL];ring
  . change(2:J)•(Q x*z4 U r)*(z4 U r*Q x)=Q x
    have n:(2:J)•(Q x*z4 U r)*(z4 U r*Q x)=
       (2:J)•(Q x*z4 U r*Q x):=by
      rw[JD];congr 1
      calc
       Q x*z4 U r*(z4 U r*Q x)
         = Q x*(z4 U r*z4 U r)*Q x:=by simp[JB]
       _ = Q x*z4 U r*Q x:=by rw[qT U a r r,Ud rfl]
    rw[n];fin_cases r <;>
    . dsimp only[z4];simp only[JD,JE,QF,UH,UG,UI,UJ,Us,b x,f x];ext i j;simp only[JJ,JK,JH,JI,QL];ring
 dsimp only[yA];rw[h 0,h 1,UC]
lemma xw {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J) (a:V*V*V=1) (Q:C(X,Ja ι ι J)) (b:∀ x,Q x*Q x=Q x) (g:∀ x,Q x*V*Q x=0) (c:∀ x,Q x*(V*V)*Q x=0) (P:C(X,Ja ι ι J)) (h:∀ x,P x*P x=P x) (d:∀ x,V*P x=P x*V) (f:∀ x,P x=Q x+V*Q x*(V*V)+(V*V)*Q x*V):yB V a P h d=0:=by
 have u:V*V*(V*V)=V:=by
  calc
    V*V*(V*V)=(V*V*V)*V:=by simp[JB]
    _ = V:=by rw[a,Ut]
 have s:V*(V*V)=1:=by rw[<- JB,a]
 have m:=ω₃_cube;have n:ω₃^4=ω₃:=(by linear_combination ω₃*m)
 have k:∀ r:O 3,K.L ⟨fun x=>z6 V r*P x,z8 Jh P.continuous⟩
      (fun x=>by
        change z6 V r*P x*(z6 V r*P x)=_
        calc
          z6 V r*P x*(z6 V r*P x)
            = z6 V r*(P x*z6 V r)*P x:=by simp[JB]
          _ = (z6 V r*z6 V r)*(P x*P x):=by
             rw[<- qj V V (P x) (d x) r];simp[JB]
          _ = z6 V r*P x:=by rw[y5 V a r r,Ud rfl,h x])=
    K.L Q b:=by
  intro r
  refine K.kj _ _ Q b ⟨fun x=>z6 V r*Q x,z8 Jh Q.continuous⟩ ⟨fun x=>(3:J)•(Q x*z6 V r),
      by rw[z2];intro i j;exact((z2.mp (z8 Q.continuous Jh)) i j).const_smul (3:J)⟩
    (fun x=>?_) (fun x=>?_)
  . change z6 V r*Q x*((3:J)•(Q x*z6 V r))=z6 V r*P x
    rw[f x]
    have q:z6 V r*Q x*((3:J)•(Q x*z6 V r))=
        (3:J)•(z6 V r*Q x*z6 V r):=by
      rw[JE];congr 1
      calc
        z6 V r*Q x*(Q x*z6 V r)
          = z6 V r*(Q x*Q x)*z6 V r:=by simp[JB]
        _ = z6 V r*Q x*z6 V r:=by rw[b x]
    rw[q];have p:∀ A:Ja ι ι J,V*(V*(V*A))=A:=fun A=>by rw[<- JB,<- JB,a,Ut]
    fin_cases r <;>
    . dsimp only[z6]
      simp only[JD,JE,QF,UH,UG,Ut,Us,JB,p];ext i j;simp only[JJ,JH,QL]
      first
      | ring1
      | (ring_nf;simp only[m,n];ring)
  . change(3:J)•(Q x*z6 V r)*(z6 V r*Q x)=Q x
    have t:(3:J)•(Q x*z6 V r)*(z6 V r*Q x)=
        (3:J)•(Q x*z6 V r*Q x):=by
      rw[JD];congr 1
      calc
        Q x*z6 V r*(z6 V r*Q x)
          = Q x*(z6 V r*z6 V r)*Q x:=by simp[JB]
        _ = Q x*z6 V r*Q x:=by rw[y5 V a r r,Ud rfl]
    rw[t];fin_cases r <;>
    . dsimp only[z6];simp only[JD,JE,QF,UH,UG,Us,b x,g x,c x];ext i j;simp only[JJ,JH,JI,QL];ring
 dsimp only[yB];rw[k 0,k 1,UC]
def qv {α ι:Type}[J8 α](A:α->Ja ι ι J):Ja (α->ι) (α->ι) J:=Je fun i j=>∏ a:α,A a (i a) (j a)
def z1 {α ι:Type}[J8 α](A:Ja ι ι J):Ja (α->ι) (α->ι) J:=qv (fun _=>A)
def zK {α b c:Type}[J8 α](A:Ja b c J):Ja (α->b) (α->c) J:=Je fun i j=>∏ a:α,A (i a) (j a)
lemma xH {α ι:Type}[J8 α][J8 ι][J9 α](A B:α->Ja ι ι J):qv A*qv B=qv (fun a=>A a*B a):=by
 ext i j;simp only[qv,JC,JG];symm;rw[Fintype.prod_sum (fun a k=>A a (i a) k*B a k (j a))];exact Qc rfl fun k _=>V9
lemma jt {α d b c:Type}[J8 α][J8 b][J9 α](A:Ja d b J) (B:Ja b c J):zK (α:=α) A*zK (α:=α) B=zK (α:=α) (A*B):=by
 ext i j;simp only[zK,JC,JG];symm;rw[Fintype.prod_sum (fun a k=>A (i a) k*B k (j a))];exact Qc rfl fun k _=>V9
lemma qD {α ι:Type}[J8 α][J8 ι][J9 α](A B:Ja ι ι J):z1 (α:=α) A*z1 (α:=α) B=z1 (α:=α) (A*B):=xH _ _
lemma vD {α ι:Type}[J8 α] {f:α->X->Ja ι ι J}(b:∀ a,Continuous (f a)):Continuous (fun x=>qv (fun a=>f a x)):=by rw[z2];intro i j;exact Jw univ (fun a _=>(z2.mp (b a)) (i a) (j a))
lemma wR {α b c:Type}[J8 α] {f:X->Ja b c J}(d:Continuous f):Continuous (fun x=>zK (α:=α) (f x)):=by rw[z2] at d ⊢;intro i j;exact Jw univ (fun a _=>d (i a) (j a))
lemma zw {α ι:Type}[J8 α] {f:X->Ja ι ι J}(a:Continuous f):Continuous (fun x=>z1 (α:=α) (f x)):=vD (fun _=>a)
def qa {α ι:Type}(b:Jg α):Jg (α->ι) where
 toFun f:=f∘b
 invFun f:=f∘b.symm
 left_inv f:=by ext a;simp
 right_inv f:=by ext a;simp
lemma zF {α ι:Type}(b c:Jg α):(qa (ι:=ι) b).trans (qa c)=qa (c.trans b):=by ext f a;rfl
lemma wh {α ι:Type}:qa (ι:=ι) (Jf α)=Jf (α->ι):=by ext f a;rfl
lemma zU {α c d:Type}[J8 α][J9 α][J8 c][J9 c][J8 d][J9 d](b:Jg α) (A:Ja c d J):qd (qa (ι:=c) b)*zK (α:=α) A=zK (α:=α) A*qd (qa (ι:=d) b):=by
 ext i j;simp only[JC,qd,zK,JG,qa,coe_fn_mk];rw[Ql (i∘b),Ql (j∘b.symm)]
 . have f:(j∘b.symm)∘b=j:=funext fun a=>by simp
   simp only[UN,Ut,f,Us]
   exact Fintype.prod_equiv b (fun a=>A (i (b a)) (j a)) (fun a=>A (i a) (j (b.symm a)))
    (fun a=>by simp)
 . intro k _ g
   have m:k∘b≠j:=fun h=>g (by ext a;simpa using QU h (b.symm a))
   simp[m]
 . intro h;exact absurd (Qd _) h
 . intro k _ g;have:i∘b≠k:=g.symm;simp[this]
 . intro h;exact absurd (Qd _) h
lemma vq {α ι:Type}[J8 α][J9 α][J8 ι][J9 ι](b:Jg α) (A:α->Ja ι ι J):qd (qa (ι:=ι) b)*qv A*qd (qa (ι:=ι) b.symm)=qv (fun a=>A (b.symm a)):=by
 rw[jf,kM];ext i j;simp only[qv,JG,qa,coe_fn_mk,Equiv.coe_fn_symm_mk,VU]
 exact Fintype.prod_equiv b (fun a=>A a (i (b a)) (j (b a)))
  (fun a=>A (b.symm a) (i a) (j a)) (fun a=>by simp)
def w7:Jg (O 2):=Equiv.swap 0 1
lemma jg:w7.trans w7=Jf (O 2):=by
 ext a;fin_cases a <;> decide
def zk (ι:Type) [J8 ι][J9 ι]:Ja (O 2->ι) (O 2->ι) J:=qd (qa (ι:=ι) w7)
lemma w0 (ι:Type) [J8 ι][J9 ι]:zk ι*zk ι=1:=by dsimp only[zk];rw[zP,zF,jg,wh,wJ]
lemma yo {ι:Type}[J8 ι][J9 ι](A:Ja ι ι J):zk ι*z1 (α:=O 2) A=z1 (α:=O 2) A*zk ι:=zU w7 A
def qX {ι:Type}[J8 ι][J9 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):K X:=yA (zk ι) (w0 ι) ⟨fun x=>z1 (α:=O 2) (P x),zw P.continuous⟩
 (fun x=>by change z1 (P x)*z1 (P x)=z1 (P x);rw[qD,a x])
 (fun x=>zU w7 (P x))
lemma jZ {a b:Type}[J8 a][J9 a][J8 b][J9 b](d:C(X,Ja a a J)) (f:∀ x,d x*d x=d x) (c:C(X,Ja b b J)) (g:∀ x,c x*c x=c x) (U:C(X,Ja a b J)) (V:C(X,Ja b a J)) (h:∀ x,U x*V x=d x) (i:∀ x,V x*U x=c x):qX d f=qX c g:=by
 have k:∀(r:O 2) (x:X),(z4 (zk a) r*z1 (α:=O 2) (d x))*(z4 (zk a) r*z1 (α:=O 2) (d x))=
    z4 (zk a) r*z1 (α:=O 2) (d x):=fun r x=>by
  calc
    _ = (z4 (zk a) r*z4 (zk a) r)*(z1 (d x)*z1 (d x)):=by
        rw[JB,<- JB (z1 (d x)),<- q7 _ _ _ (yo (d x)) r];simp[JB]
    _ = _:=by rw[qT _ (w0 a) r r,Ud rfl,qD,f x]
 have m:∀(r:O 2) (x:X),(z4 (zk b) r*z1 (α:=O 2) (c x))*(z4 (zk b) r*z1 (α:=O 2) (c x))=
    z4 (zk b) r*z1 (α:=O 2) (c x):=fun r x=>by
  calc
    _ = (z4 (zk b) r*z4 (zk b) r)*(z1 (c x)*z1 (c x)):=by
        rw[JB,<- JB (z1 (c x)),<- q7 _ _ _ (yo (c x)) r];simp[JB]
    _ = _:=by rw[qT _ (w0 b) r r,Ud rfl,qD,g x]
 have j:∀ r:O 2,K.L ⟨fun x=>z4 (zk a) r*z1 (d x),
        z8 Jh (zw d.continuous)⟩ (k r)=
    K.L ⟨fun x=>z4 (zk b) r*z1 (c x),
        z8 Jh (zw c.continuous)⟩ (m r):=by
  intro r
  refine K.kj _ _ _ _ ⟨fun x=>z4 (zk a) r*zK (α:=O 2) (U x),
      z8 Jh (wR U.continuous)⟩
    ⟨fun x=>z4 (zk b) r*zK (α:=O 2) (V x),
      z8 Jh (wR V.continuous)⟩
    (fun x=>?_) (fun x=>?_)
  . change z4 (zk a) r*zK (α:=O 2) (U x)*(z4 (zk b) r*zK (α:=O 2) (V x))=z4 (zk a) r*z1 (α:=O 2) (d x)
    have n:zk a*zK (α:=O 2) (U x)=zK (α:=O 2) (U x)*zk b:=zU w7 (U x)
    calc
      z4 (zk a) r*zK (α:=O 2) (U x) *
         (z4 (zk b) r*zK (α:=O 2) (V x))
        = z4 (zk a) r*(zK (α:=O 2) (U x)*z4 (zk b) r) *
          zK (α:=O 2) (V x):=by simp[JB]
      _ = (z4 (zk a) r*z4 (zk a) r) *
          (zK (α:=O 2) (U x)*zK (α:=O 2) (V x)):=by
          rw[<- q7 (zk a) (zk b) (zK (α:=O 2) (U x)) n r];simp[JB]
      _ = z4 (zk a) r*z1 (α:=O 2) (d x):=by
          rw[qT _ (w0 a) r r,Ud rfl,jt,h x];rfl
  . change z4 (zk b) r*zK (α:=O 2) (V x)*(z4 (zk a) r*zK (α:=O 2) (U x))=z4 (zk b) r*z1 (α:=O 2) (c x)
    have n:zk b*zK (α:=O 2) (V x)=zK (α:=O 2) (V x)*zk a:=zU w7 (V x)
    calc
      z4 (zk b) r*zK (α:=O 2) (V x) *
         (z4 (zk a) r*zK (α:=O 2) (U x))
        = z4 (zk b) r*(zK (α:=O 2) (V x)*z4 (zk a) r) *
          zK (α:=O 2) (U x):=by simp[JB]
      _ = (z4 (zk b) r*z4 (zk b) r) *
          (zK (α:=O 2) (V x)*zK (α:=O 2) (U x)):=by
          rw[<- q7 (zk b) (zk a) (zK (α:=O 2) (V x)) n r];simp[JB]
      _ = z4 (zk b) r*z1 (α:=O 2) (c x):=by
          rw[qT _ (w0 b) r r,Ud rfl,jt,i x];rfl
 dsimp only[qX,yA];exact congrArg₂ (·-·) (j 0) (j 1)
def zY (A:Id X):K X:=qX A.P A.idem
lemma xY {A B:Id X}(h:IE A B):zY A=zY B:=
 by rcases h with ⟨U,V,a,b⟩;exact jZ A.P A.idem B.P B.idem U V a b
lemma jV {c ι:Type}[J8 c][J9 c][J8 ι][J9 ι](j:c->ι) (m:Injective j) (Q:C(X,Ja c c J)) (h:∀ x,Q x*Q x=Q x) (P:C(X,Ja ι ι J)) (d:∀ x,P x*P x=P x) (g:∀ x a b,P x (j a) (j b)=Q x a b) (f:∀ x i₁ i₂,(i₁ ∉ Set.range j\/i₂ ∉ Set.range j)->P x i₁ i₂=0):qX P d=qX Q h:=by
 have n:Continuous (fun x=>Je (fun(i:ι) (b:c)=>P x i (j b))):=by rw[z2];intro i b;exact(z2.mp P.continuous) i (j b)
 have p:Continuous (fun x=>Je (fun(a:c) (i:ι)=>P x (j a) i)):=by rw[z2];intro a i;exact(z2.mp P.continuous) (j a) i
 refine jZ P d Q h ⟨_,n⟩ ⟨_,p⟩ (fun x=>?_) (fun x=>?_)
 . ext i₁ i₂
   simp only[Q5,JC,JG];have q:=QU (QU (d x) i₁) i₂;simp only[JC] at q;rw[<- q]
   have r:∑ k∈Finset.univ.image j,P x i₁ k*P x k i₂=
     ∑ k:ι,P x i₁ k*P x k i₂:=by
    refine UW (Vj _) (fun k _ u=>?_);have s:k ∉ Set.range j:=(by rintro⟨a,rfl⟩;exact u (Finset.mem_image_of_mem j (Qd a)));rw[f x i₁ k (QX s),Ux]
   rw[<- r,Finset.sum_image (fun a _ b _ t=>m t)]
 . ext a b;simp only[Q5,JC,JG];have q:=QU (QU (d x) (j a)) (j b);simp only[JC] at q;rw[q,g x a b]
lemma vQ {p q r:Prop}[Decidable p][Decidable q][Decidable r](h:(p/\q) ↔ r):(if p then (1:J) else 0)*(if q then 1 else 0)=if r then 1 else 0:=by
 by_cases a:p <;> by_cases b:q <;> simp[a,b,<- h]
lemma jT {ι:Type}[J8 ι][J9 ι](M:Ja ι ι J) (a:M*M=M) (r s:O 2):(z4 (zk ι) r*z1 (α:=O 2) M)*(z4 (zk ι) s*z1 (α:=O 2) M)=if r=s then z4 (zk ι) r*z1 (α:=O 2) M else 0:=by
 calc
  _ = (z4 (zk ι) r*z4 (zk ι) s)*(z1 (α:=O 2) M*z1 (α:=O 2) M):=by
     rw[JB,<- JB (z1 (α:=O 2) M),<- q7 _ _ _ (yo M) s];simp[JB]
  _ = _:=by rw[qT _ (w0 _) r s,qD,a];split_ifs <;> simp
lemma ju {ι:Type}[J8 ι][J9 ι](U:Ja ι ι J) (b:U*U=1) (P Q:C(X,Ja ι ι J)) (f:∀ x,P x*P x=P x) (d:∀ x,U*P x=P x*U) (g:∀ x,Q x*Q x=Q x) (c:∀ x,U*Q x=Q x*U) (a:∀ x,P x=Q x):yA U b P f d=yA U b Q g c:=
 congrArg₂ (·-·) (K.ka _ _ _ _ fun x=>by change z4 U 0*P x=z4 U 0*Q x;rw[a x])
  (K.ka _ _ _ _ fun x=>by change z4 U 1*P x=z4 U 1*Q x;rw[a x])
lemma kH {ι:Type}[J8 ι][J9 ι](k d:C(X,Ja ι ι J)) (m:∀ x,k x*k x=k x) (n:∀ x,d x*d x=d x) (p:∀ x,k x*d x=0) (q:∀ x,d x*k x=0):qX ⟨fun x=>k x+d x,k.continuous.add d.continuous⟩
    (fun x=>by
      change(k x+d x)*(k x+d x)=k x+d x
      rw[UH,UG,UG,m x,n x,p x,q x,Uu,Uv])=
    qX k m+qX d n:=by
 let U:=zk ι;have H:U*U=1:=w0 ι;let D:O 2->X->Ja ι ι J:=fun b x=>if b=0 then k x else d x
 have hg:∀ b,Continuous (D b):=fun b=>by
  fin_cases b
  . exact k.continuous
  . exact d.continuous
 have hd:∀ b c x,D b x*D c x=if b=c then D b x else 0:=fun b c x=>by
  fin_cases b <;> fin_cases c <;> simp[D,m x,n x,p x,q x]
 let T:(O 2->O 2)->C(X,Ja (O 2->ι) (O 2->ι) J):=fun f=>⟨fun x=>qv (fun a=>D (f a) x),vD (fun a=>hg (f a))⟩
 have y:∀ f g x,T f x*T g x=if f=g then T f x else 0:=by
  intro f g x;change qv (fun a=>D (f a) x)*qv (fun a=>D (g a) x)=_;rw[xH]
  by_cases hh:f=g
  . subst hh;rw[Ud rfl];congr 1;ext a;simp[hd]
  . rw[Ue hh]
    have hp:∃ a:O 2,f a≠g a:=by
      by_contra hall
      push Not at hall;exact hh (funext hall)
    rcases hp with ⟨hb,hk⟩;ext i j;simp only[qv,JG,JI];refine Vn (Qd hb) ?_;rw[hd (f hb) (g hb) x,Ue hk,JI]
 have v:∀ f x,T f x*T f x=T f x:=fun f x=>by rw[y,Ud rfl]
 have M:∀ f x,U*T f x*U=T (f∘w7) x:=by
  intro f x
  have hq:w7.symm=w7:=by ext a;fin_cases a <;> decide
  have h:=vq (ι:=ι) w7 (fun a=>D (f a) x);rw[hq] at h;exact h
 let s:O 2->O 2:=fun _=>0
 let t:O 2->O 2:=fun _=>1
 let r:O 2->O 2:=fun a=>a
 let w:O 2->O 2:=r∘w7;have h3:r≠w:=by intro h;exact absurd (QU h 0) (by decide)
 have z:s≠t:=by intro h;exact absurd (QU h 0) (by decide)
 have Q:s≠r:=by intro h;exact absurd (QU h 1) (by decide)
 have P:s≠w:=by intro h;exact absurd (QU h 0) (by decide)
 have S:t≠r:=by intro h;exact absurd (QU h 0) (by decide)
 have V:t≠w:=by intro h;exact absurd (QU h 1) (by decide)
 let u:C(X,Ja (O 2->ι) (O 2->ι) J):=⟨fun x=>T r x+T w x,(T r).continuous.add (T w).continuous⟩;have E:∀ x,u x*u x=u x:=fun x=>by change(T r x+T w x)*(T r x+T w x)=T r x+T w x;rw[UH,UG,UG,v,v,y _ _ x,Ue h3,y _ _ x,Ue h3.symm,Uu,Uv]
 have h4:∀ x,U*u x=u x*U:=fun x=>by
  have h1:U*T r x*U=T w x:=M r x
  have h2:U*T w x*U=T r x:=by
    have:=M w x
    have hc:w∘w7=r:=by ext a;fin_cases a <;> decide
    rwa[hc] at this
  calc
    U*(T r x+T w x)=(U*T r x*U+U*T w x*U)*U:=by
       simp only[UH,UG,JB,H,Us]
    _ = (T w x+T r x)*U:=by rw[h1,h2]
    _ = (T r x+T w x)*U:=by rw[UA]
 have h8:yA U H u E h4=0:=by
  refine xv U H (T r) (v r) (fun x=>?_) u E h4
    (fun x=>by change T r x+T w x=T r x+U*T r x*U;rw[M r x])
  calc
    T r x*U*T r x
      = (T r x*(U*T r x*U))*U:=by simp only[JB,H,Us]
    _ = (T r x*T w x)*U:=by rw[M r x]
    _ = 0:=by rw[y _ _ x,Ue h3,JU]
 have ha:∀ x,z1 (α:=O 2) (k x+d x)=(T s x+T t x)+u x:=by intro x;ext i j;simp only[z1,qv,u,T,D,Q5,JJ,JG,UZ,s,t,r,w,VU,w7];have hn:(Equiv.swap (0:O 2) 1) 0=1:=(by decide);have ho:(Equiv.swap (0:O 2) 1) 1=0:=(by decide);simp only[hn,ho,UN,UO,Fin.reduceEq];ring
 have he:∀ x,T s x=z1 (α:=O 2) (k x):=fun x=>by ext i j;simp[T,D,s,z1,qv]
 have hf:∀ x,T t x=z1 (α:=O 2) (d x):=fun x=>by ext i j;simp[T,D,t,z1,qv]
 have h6:∀ x,U*T s x=T s x*U:=fun x=>by rw[he x];exact zU w7 (k x)
 have h7:∀ x,U*T t x=T t x*U:=fun x=>by rw[hf x];exact zU w7 (d x)
 let h0:C(X,Ja (O 2->ι) (O 2->ι) J):=⟨fun x=>T s x+T t x,(T s).continuous.add (T t).continuous⟩;have h9:∀ x,h0 x*h0 x=h0 x:=fun x=>by change(T s x+T t x)*(T s x+T t x)=T s x+T t x;rw[UH,UG,UG,v,v,y _ _ x,Ue z,y _ _ x,Ue z.symm,Uu,Uv]
 have hi:∀ x,U*h0 x=h0 x*U:=fun x=>by change U*(T s x+T t x)=(T s x+T t x)*U;rw[UG,UH,h6 x,h7 x]
 let R:C(X,Ja (O 2->ι) (O 2->ι) J):=⟨fun x=>h0 x+u x,h0.continuous.add u.continuous⟩;have W:∀ x,R x*R x=R x:=fun x=>by change((T s x+T t x)+u x)*((T s x+T t x)+u x)=(T s x+T t x)+u x;rw[<- ha x,qD,UH,UG,UG,m x,n x,p x,q x,Uu,Uv]
 have h5:∀ x,U*R x=R x*U:=fun x=>by change U*((T s x+T t x)+u x)=((T s x+T t x)+u x)*U;rw[<- ha x];exact zU w7 (k x+d x)
 have hj:yA U H R W h5=yA U H (T s) (v s) h6+yA U H (T t) (v t) h7:=by
  have h1:=xe U H h0 u h9 E
    (fun x=>by change(T s x+T t x)*(T r x+T w x)=0;simp only[UH,UG,y _ _ x,Ue Q,Ue P,Ue S,Ue V,Uu])
    (fun x=>by change(T r x+T w x)*(T s x+T t x)=0;simp only[UH,UG,y _ _ x,Ue Q.symm,Ue S.symm,Ue P.symm,Ue V.symm,Uu])
    hi h4
  have h2:=xe U H (T s) (T t) (v s) (v t)
    (fun x=>by rw[y _ _ x,Ue z]) (fun x=>by rw[y _ _ x,Ue z.symm]) h6 h7
  change yA U H ⟨fun x=>h0 x+u x,_⟩ _ _ = _;rw[h1,h2,h8,Uu]
 dsimp only[qX]
 calc
  yA _ _ _ _ _ = yA U H R W h5:=ju U H _ R _ _ W h5 ha
  _ = yA U H (T s) (v s) h6+yA U H (T t) (v t) h7:=hj
  _ = _:=congrArg₂ (·+·) (ju U H (T s) _ _ _ _ _ he) (ju U H (T t) _ _ _ _ _ hf)
lemma xx (A B:Id X) :
  let P₁:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (A.P x) (0:J2 B.n),
     zJ A.P.continuous Jh⟩
  let f:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (0:J2 A.n) (B.P x),
     zJ Jh B.P.continuous⟩
  (∀ x,P₁ x*P₁ x=P₁ x)/\(∀ x,f x*f x=f x) /\
  (∀ x,P₁ x*f x=0)/\(∀ x,f x*P₁ x=0)/\(∀ x,(A.add B).P x=P₁ x+f x) /\
  (∀ x a b,P₁ x (J3 (inl a)) (J3 (inl b))=A.P x a b) /\
  (∀ x c d,c ∉ Set.range (fun a:O A.n=>J3 (inl a))\/d ∉ Set.range (fun a:O A.n=>J3 (inl a))->P₁ x c d=0) /\
  (∀ x a b,f x (J3 (inr a)) (J3 (inr b))=B.P x a b) /\
  (∀ x c d,c ∉ Set.range (fun b:O B.n=>J3 (inr b)) \/
     d ∉ Set.range (fun b:O B.n=>J3 (inr b))->f x c d=0):=by
 dsimp only
 refine ⟨fun x=>by change z0 (A.P x) 0*z0 (A.P x) 0=_;rw[zD,A.idem x,JU];rfl,
  fun x=>by change z0 0 (B.P x)*z0 0 (B.P x)=_;rw[zD,JU,B.idem x];rfl,
  fun x=>by change z0 (A.P x) 0*z0 0 (B.P x)=0;rw[zD,JT,JU];ext i j;rw[zi];cases J3.symm i <;> cases J3.symm j <;> rfl,
  fun x=>by change z0 0 (B.P x)*z0 (A.P x) 0=0;rw[zD,JU,JT];ext i j;rw[zi];cases J3.symm i <;> cases J3.symm j <;> rfl,
  fun x=>by apply Matrix.ext;intro(i:O (A.n+B.n)) (j:O (A.n+B.n));change z0 (A.P x) (B.P x) i j=z0 (A.P x) (0:J2 B.n) i j+z0 (0:J2 A.n) (B.P x) i j;rw[zi,zi,zi];cases J3.symm i <;> cases J3.symm j <;> simp,
  fun x a b=>by simp[zi],
  fun x c d h=>by
   change z0 (A.P x) (0:J2 B.n) c d=0;rw[zi];rcases h with g | k
   . cases hi:J3.symm c with
     | inl a=>exact absurd ⟨a,by dsimp only;rw[<- hi,JY]⟩ g
     | inr b=>cases J3.symm d <;> rfl
   . cases hi:J3.symm d with
     | inl a=>exact absurd ⟨a,by dsimp only;rw[<- hi,JY]⟩ k
     | inr b=>cases J3.symm c <;> rfl,
  fun x a b=>by simp[zi],
  fun x c d h=>by
   change z0 (0:J2 A.n) (B.P x) c d=0;rw[zi];rcases h with g | k
   . cases hi:J3.symm c with
     | inl a=>cases J3.symm d <;> rfl
     | inr b=>exact absurd ⟨b,by dsimp only;rw[<- hi,JY]⟩ g
   . cases hi:J3.symm d with
     | inl a=>cases J3.symm c <;> rfl
     | inr b=>exact absurd ⟨b,by dsimp only;rw[<- hi,JY]⟩ k⟩
lemma xf (A B:Id X):zY (A.add B)=zY A+zY B:=by
 let c:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (A.P x) (0:J2 B.n),
   zJ A.P.continuous Jh⟩
 let d:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (0:J2 A.n) (B.P x),
   zJ Jh B.P.continuous⟩
 rcases xx A B with ⟨f,g,j,k,h,m,p,q,r⟩;have s:qX c f=zY A:=jV (fun a:O A.n=>J3 (inl a)) (J3.injective.comp VB) A.P A.idem c f m p;have t:qX d g=zY B:=jV (fun b:O B.n=>J3 (inr b)) (J3.injective.comp VC) B.P B.idem d g q r
 have i:zY (A.add B)=qX ⟨fun x=>c x+d x,c.continuous.add d.continuous⟩
    (fun x=>by change(c x+d x)*(c x+d x)=c x+d x;rw[<- h x];exact(A.add B).idem x):=by
  dsimp only[zY,qX];exact ju _ _ _ _ _ _ _ _ fun x=>by change z1 ((A.add B).P x)=z1 (c x+d x);rw[h x];rfl
 rw[i,kH c d f g j k,s,t]
lemma z0l (A B:Id X):zY (A.mul B)=zY A*zY B:=by
 let v:C(X,Ja (O (A.n*B.n)) (O (A.n*B.n)) J):=(A.mul B).P;let y:=O 2->O A.n;let z:=O 2->O B.n;let e:(O 2->O (A.n*B.n))≃ (y×z):=(Equiv.arrowCongr (Jf (O 2)) J4.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _);let d:Ja (y×z) (y×z) J:=zg (zk (O A.n)) 1;let f:Ja (y×z) (y×z) J:=zg 1 (zk (O B.n));have H:d*f=zg (zk (O A.n)) (zk (O B.n)):=(by rw[qz,Us,Ut])
 have M:∀ r:O 2,z4 d r=zg (z4 (zk (O A.n)) r) 1:=fun r=>by
  fin_cases r <;> (ext p q;simp only[z4,d,zg,JH,JJ,JK,JF,JG,VG,QL];by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;> simp[h1,h2])
 have Q:∀ r:O 2,z4 f r=zg 1 (z4 (zk (O B.n)) r):=fun r=>by
  fin_cases r <;> (ext p q;simp only[z4,f,zg,JH,JJ,JK,JF,JG,VG,QL];by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;> simp[h1,h2])
 let t:O 2->C(X,Ja y y J):=fun r=>⟨fun x=>z4 (zk (O A.n)) r*z1 (A.P x),z8 Jh (zw A.P.continuous)⟩
 let u:O 2->C(X,Ja z z J):=fun r=>⟨fun x=>z4 (zk (O B.n)) r*z1 (B.P x),z8 Jh (zw B.P.continuous)⟩
 have w:∀ r s x,t r x*t s x=if r=s then t r x else 0:=fun r s x=>jT (A.P x) (A.idem x) r s
 have h0:∀ r s x,u r x*u s x=if r=s then u r x else 0:=fun r s x=>jT (B.P x) (B.idem x) r s
 have b:∀ r x,t r x*t r x=t r x:=fun r x=>by rw[w,Ud rfl]
 have c:∀ r x,u r x*u r x=u r x:=fun r x=>by rw[h0,Ud rfl]
 have S:∀(r:O 2) (x:X) (i j:O 2->O (A.n*B.n)),(z4 (d*f) r*zg (z1 (α:=O 2) (A.P x)) (z1 (α:=O 2) (B.P x))) (e i) (e j)=
     (z4 (zk (O (A.n*B.n))) r*z1 (α:=O 2) (v x)) i j:=fun r x i j=>by
  have E:∀(i j:O 2->O (A.n*B.n)),zg (z1 (α:=O 2) (A.P x)) (z1 (α:=O 2) (B.P x)) (e i) (e j)=z1 (v x) i j:=fun i j=>by simp only[zg,z1,qv,JG,e,Q0];exact V9.symm
  have h6:∀(i j:O 2->O (A.n*B.n)),(d*f) (e i) (e j)=zk (O (A.n*B.n)) i j:=fun i j=>by
    rw[H];dsimp only[zg,zk,qd,of_apply,qa,coe_fn_mk,e,trans_apply]
    exact vQ ⟨fun⟨h1,h2⟩=>funext fun a=>J4.symm.injective (QV (QU h1 a) (QU h2 a)),
     fun h=>⟨funext fun a=>by subst h;rfl,funext fun a=>by subst h;rfl⟩⟩
  have h7:((d*f)*zg (z1 (α:=O 2) (A.P x)) (z1 (α:=O 2) (B.P x))) (e i) (e j)=(zk (O (A.n*B.n))*z1 (α:=O 2) (v x)) i j:=by
    rw[JC,JC,<- e.sum_comp];exact Qc rfl fun k _=>by rw[h6 i k,E k j]
  fin_cases r <;> (dsimp only[z4];simp only[JD,UH,UI,Ut,JH,JJ,JK,QL,E,h7])
 have U:∀ W R x,(z4 d W*z4 f R)*zg (z1 (α:=O 2) (A.P x)) (z1 (α:=O 2) (B.P x))=zg (t W x) (u R x):=fun W R x=>by rw[M W,Q R,qz,Us,Ut,qz];rfl
 have V:=jM d f;have h3:∀(r:O 2) (x:X),(z4 (zk (O (A.n*B.n))) r*z1 (α:=O 2) (v x))*(z4 (zk (O (A.n*B.n))) r*z1 (α:=O 2) (v x))=z4 (zk (O (A.n*B.n))) r*z1 (α:=O 2) (v x):=fun r x=>(jT (v x) ((A.mul B).idem x) r r).trans (Ud rfl)
 have D:∀(r g m:O 2),z4 (d*f) r=z4 d 0*z4 f g+z4 d 1*z4 f m->K.L ⟨fun x=>z4 (zk (O (A.n*B.n))) r*z1 (α:=O 2) (v x),z8 Jh (zw v.continuous)⟩ (h3 r)=
    K.L (t 0) (b 0)*K.L (u g) (c g)+K.L (t 1) (b 1)*K.L (u m) (c m):=fun r g m h8=>by
  rw[<- K.kc (t 0) (b 0) (u g) (c g),<- K.kc (t 1) (b 1) (u m) (c m),<- K.ke]
  . exact K.k9 e _ _ _ _ fun x i j=>by
     dsimp only[coe_mk];rw[<- S r x i j,h8,UH,U 0 g x,U 1 m x]
  . intro x;change zg (t 0 x) (u g x)*zg (t 1 x) (u m x)=0;rw[qz,w 0 1 x,Ue (by decide)];ext p q;simp[zg]
  . intro x;change zg (t 1 x) (u m x)*zg (t 0 x) (u g x)=0;rw[qz,w 1 0 x,Ue (by decide)];ext p q;simp[zg]
 dsimp only[zY,qX,yA]
 exact(congrArg₂ (·-·) (D 0 0 1 V.1) (D 1 1 0 V.2)).trans (by
  change _ = (K.L (t 0) (b 0)-K.L (t 1) (b 1))*(K.L (u 0) (c 0)-K.L (u 1) (c 1));ring)
lemma z0m:zY (Id.Z1:Id X)=1:=by
 let b:C(X,J2 1):=(Id.Z1:Id X).P;have d:(univ:Finset (O 2->O 1))={fun _=>0}:=(by ext f;simp[funext_iff])
 have p:∀(x:X) (i j:O 2->O 1),
   (z4 (zk (O 1)) 0*z1 (α:=O 2) (b x)) i j=b x 0 0:=by
  intro x i j;have h:i=fun _=>0:=funext fun a=>UT _ _
  have k:j=fun _=>0:=funext fun a=>UT _ _
  subst h;subst k;have g:qa w7 (fun _:O 2=>(0:O 1))=fun _=>0:=rfl
  simp only[z4,zk,qd,z1,qv,b,Id.Z1,Y5,JH,JJ,JC,JG,JF,QL,d,Qn,g,UN,Y6];ring
 have q:∀(x:X) (i j:O 2->O 1),
   (z4 (zk (O 1)) 1*z1 (α:=O 2) (b x)) i j=0:=by
  intro x i j;have h:i=fun _=>0:=funext fun a=>UT _ _
  have k:j=fun _=>0:=funext fun a=>UT _ _
  subst h;subst k;have g:qa w7 (fun _:O 2=>(0:O 1))=fun _=>0:=rfl
  simp only[z4,zk,qd,z1,qv,b,Id.Z1,Y5,JH,JK,JC,JG,JF,QL,d,Qn,g,UN,Y6];ring
 let r:(O 2->O 1)≃ O 1:={
   toFun:=fun _=>0
   invFun:=fun _ _=>0
   left_inv:=fun f=>funext fun _=>UT _ _
   right_inv:=fun a=>UT _ _ }
 dsimp only[zY,qX,yA]
 have m:K.L ⟨fun x=>z4 (zk (O 1)) 0*z1 (α:=O 2) (b x),
   z8 Jh (zw b.continuous)⟩
   (fun x=>by
    change z4 (zk (O 1)) 0*z1 (b x)*(z4 (zk (O 1)) 0*z1 (b x))=_
    calc
     _ = (z4 (zk (O 1)) 0*z4 (zk (O 1)) 0)*(z1 (b x)*z1 (b x)):=by
        rw[JB,<- JB (z1 (b x)),<- q7 _ _ _ (yo (b x)) 0];simp[JB]
     _ = _:=by have c:b x*b x=b x:=(Id.Z1:Id X).idem x;rw[qT _ (w0 _) 0 0,Ud rfl,qD,c];rfl)=1:=by
  rw[<- K.ks,<- K.k7 (Id.Z1:Id X)];exact K.k9 r _ _ b (Id.Z1:Id X).idem (fun x i j=>(p x i j).symm)
 have n:K.L ⟨fun x=>z4 (zk (O 1)) 1*z1 (α:=O 2) (b x),
   z8 Jh (zw b.continuous)⟩
   (fun x=>by
    change z4 (zk (O 1)) 1*z1 (b x)*(z4 (zk (O 1)) 1*z1 (b x))=_
    calc
     _ = (z4 (zk (O 1)) 1*z4 (zk (O 1)) 1)*(z1 (b x)*z1 (b x)):=by
        rw[JB,<- JB (z1 (b x)),<- q7 _ _ _ (yo (b x)) 1];simp[JB]
     _ = _:=by have c:b x*b x=b x:=(Id.Z1:Id X).idem x;rw[qT _ (w0 _) 1 1,Ud rfl,qD,c];rfl)=0:=by
  rw[<- K.kk (X:=X) (ι:=O 2->O 1)];exact K.ka _ _ _ _ (fun x=>by ext i j;exact q x i j)
 exact(congrArg₂ (·-·) m n).trans (UD 1)
lemma kg:zY (Id.Z0:Id X)=0:=by
 let a:C(X,J2 0):=(Id.Z0:Id X).P;have b:∀(r:O 2) (x:X),z4 (zk (O 0)) r*z1 (α:=O 2) (a x)=0:=(by intro r x;ext i;exact Fin.elim0 (i 0))
 dsimp only[zY,qX,yA]
 have c:K.L ⟨fun x=>z4 (zk (O 0)) 0*z1 (α:=O 2) (a x),
   z8 Jh (zw a.continuous)⟩
   (fun x=>by change(z4 (zk (O 0)) 0*z1 (α:=O 2) (a x))*(z4 (zk (O 0)) 0*z1 (α:=O 2) (a x))=z4 (zk (O 0)) 0*z1 (α:=O 2) (a x);rw[b 0 x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 2->O 0)];exact K.ka _ _ _ _ (b 0)
 have d:K.L ⟨fun x=>z4 (zk (O 0)) 1*z1 (α:=O 2) (a x),
   z8 Jh (zw a.continuous)⟩
   (fun x=>by change(z4 (zk (O 0)) 1*z1 (α:=O 2) (a x))*(z4 (zk (O 0)) 1*z1 (α:=O 2) (a x))=z4 (zk (O 0)) 1*z1 (α:=O 2) (a x);rw[b 1 x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 2->O 0)];exact K.ka _ _ _ _ (b 1)
 exact(congrArg₂ (·-·) c d).trans (UC 0)
def wi:K X →+* K X where
 toFun:=Quotient.lift (fun p:Id X×Id X=>zY p.1-zY p.2)
  (fun⟨A₁,B₁⟩ ⟨A₂,B₂⟩ h=>by
   have b:K.mk A₁ B₁=K.mk A₂ B₂:=Qa h;rcases K.kt.mp b with ⟨k,c⟩;have a:=xY c;simp only[xf] at a
   linear_combination a)
 map_one':=by
  change zY Id.Z1-zY Id.Z0=1;rw[z0m,kg,UD]
 map_mul' u v:=by
  rcases K.kb u with ⟨A₁,B₁,rfl⟩;rcases K.kb v with ⟨A₂,B₂,rfl⟩;change zY ((A₁.mul A₂).add (B₁.mul B₂))-zY ((A₁.mul B₂).add (B₁.mul A₂))=(zY A₁-zY B₁)*(zY A₂-zY B₂);simp only[xf,z0l];ring
 map_zero':=by
  change zY Id.Z0-zY Id.Z0=0;exact UC _
 map_add' u v:=by
  rcases K.kb u with ⟨A₁,B₁,rfl⟩;rcases K.kb v with ⟨A₂,B₂,rfl⟩;change zY (A₁.add A₂)-zY (B₁.add B₂)=(zY A₁-zY B₁)+(zY A₂-zY B₂);simp only[xf];ring
lemma wn (A:Id X):wi (K.e A)=zY A:=by change zY A-zY Id.Z0=zY A;rw[kg,UD]
lemma z0C {ι:Type}[J8 ι][J9 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):wi (K.L P a)=qX P a:=by
 dsimp only[K.L];rw[wn];let e:=Fintype.equivFin ι;let A:=j9 e P a
 have b:Continuous (fun x=>Je (fun(i:O (card ι)) (j:ι)=>
    P x (e.symm i) j)):=by
   rw[z2];intro i j;exact(z2.mp P.continuous) (e.symm i) j
 have c:Continuous (fun x=>Je (fun(i:ι) (j:O (card ι))=>
    P x i (e.symm j))):=by
   rw[z2];intro i j;exact(z2.mp P.continuous) i (e.symm j)
 refine jZ A.P A.idem P a ⟨_,b⟩ ⟨_,c⟩ (fun x=>?_) (fun x=>?_)
 . change Je (fun(i:O (card ι)) (j:ι)=>P x (e.symm i) j)*Je (fun(i:ι) (j:O (card ι))=>P x i (e.symm j))=reindex e e (P x);ext i j;simp only[JC,JG,JM,JL];simpa[JC] using QU (QU (a x) (e.symm i)) (e.symm j)
 . change Je (fun(i:ι) (j:O (card ι))=>P x i (e.symm j))*Je (fun(i:O (card ι)) (j:ι)=>P x (e.symm i) j)=P x;ext i j;simp only[JC,JG];rw[e.symm.sum_comp (fun k=>P x i k*P x k j)];simpa[JC] using QU (QU (a x) i) j
lemma xg (f:C(Y,X)) (u:K X):wi (K.l f u)=K.l f (wi u):=by
 rcases K.kb u with ⟨A,B,rfl⟩;rw[K.ko,QM,map_neg,QM,map_neg,K.k8,K.k8,wn,wn,QM,map_neg,wn,wn];have a:∀ C:Id X,zY (C.pullback f)=K.l f (zY C):=fun C=>by dsimp only[zY,qX,yA];rw[QN,K.kp,K.kp];rfl
 rw[a A,a B,QM,map_neg]
lemma z0n (u:K X):∃ z:K X,wi u-u^2=2*z:=by
 have h:∀ A:Id X,∃ z:K X,zY A-(K.e A)^2=2*z:=by
  intro A
  let d:C(X,Ja (O 2->O A.n) (O 2->O A.n) J):=⟨fun x=>z4 (zk (O A.n)) 0*z1 (A.P x),
     z8 Jh (zw A.P.continuous)⟩
  let c:C(X,Ja (O 2->O A.n) (O 2->O A.n) J):=⟨fun x=>z4 (zk (O A.n)) 1*z1 (A.P x),
     z8 Jh (zw A.P.continuous)⟩
  have k:∀ x,d x*d x=d x:=fun x=>by
   change z4 (zk (O A.n)) 0*z1 (A.P x)*(z4 (zk (O A.n)) 0*z1 (A.P x))=_
   calc
     z4 (zk (O A.n)) 0*z1 (α:=O 2) (A.P x)*(z4 (zk (O A.n)) 0*z1 (α:=O 2) (A.P x))
       = (z4 (zk (O A.n)) 0*z4 (zk (O A.n)) 0)*(z1 (α:=O 2) (A.P x)*z1 (α:=O 2) (A.P x)):=by
          rw[JB,<- JB (z1 (A.P x)),<- q7 _ _ _ (yo (A.P x)) 0];simp[JB]
     _ = d x:=by rw[qT _ (w0 _) 0 0,Ud rfl,qD,A.idem x];rfl
  have g:∀ x,c x*c x=c x:=fun x=>by
   change z4 (zk (O A.n)) 1*z1 (A.P x)*(z4 (zk (O A.n)) 1*z1 (A.P x))=_
   calc
     z4 (zk (O A.n)) 1*z1 (α:=O 2) (A.P x)*(z4 (zk (O A.n)) 1*z1 (α:=O 2) (A.P x))
       = (z4 (zk (O A.n)) 1*z4 (zk (O A.n)) 1)*(z1 (α:=O 2) (A.P x)*z1 (α:=O 2) (A.P x)):=by
          rw[JB,<- JB (z1 (A.P x)),<- q7 _ _ _ (yo (A.P x)) 1];simp[JB]
     _ = c x:=by rw[qT _ (w0 _) 1 1,Ud rfl,qD,A.idem x];rfl
  have q:K.L d k+K.L c g=(K.e A)^2:=by
   rw[<- K.ke d c k g]
   . rw[sq,<- K.k7 A,<- K.kc A.P A.idem A.P A.idem]
     let e:(O 2->O A.n)≃ (O A.n×O A.n):={
         toFun:=fun f=>(f 0,f 1)
         invFun:=fun p a=>if a=0 then p.1 else p.2
         left_inv:=fun f=>by ext a;fin_cases a <;> rfl
         right_inv:=fun⟨a,b⟩=>rfl }
     refine K.k9 e _ _ _ _ (fun x i j=>?_);have m:d x+c x=z1 (α:=O 2) (A.P x):=(by change z4 (zk (O A.n)) 0*z1 (A.P x)+z4 (zk (O A.n)) 1*z1 (A.P x)=_;rw[<- UH,z0L,Ut]);change zg (A.P x) (A.P x) (e i) (e j)=(d x+c x) i j;rw[m];simp[zg,z1,qv,e,UZ]
   . intro x
     change z4 (zk (O A.n)) 0*z1 (A.P x)*(z4 (zk (O A.n)) 1*z1 (A.P x))=0
     calc
       z4 (zk (O A.n)) 0*z1 (α:=O 2) (A.P x)*(z4 (zk (O A.n)) 1*z1 (α:=O 2) (A.P x))
         = (z4 (zk (O A.n)) 0*z4 (zk (O A.n)) 1)*(z1 (α:=O 2) (A.P x)*z1 (α:=O 2) (A.P x)):=by
           rw[JB,<- JB (z1 (A.P x)),<- q7 _ _ _ (yo (A.P x)) 1];simp[JB]
       _ = 0:=by rw[qT _ (w0 _) 0 1,Ue (by decide),JU]
   . intro x
     change z4 (zk (O A.n)) 1*z1 (A.P x)*(z4 (zk (O A.n)) 0*z1 (A.P x))=0
     calc
       z4 (zk (O A.n)) 1*z1 (α:=O 2) (A.P x)*(z4 (zk (O A.n)) 0*z1 (α:=O 2) (A.P x))
         = (z4 (zk (O A.n)) 1*z4 (zk (O A.n)) 0)*(z1 (α:=O 2) (A.P x)*z1 (α:=O 2) (A.P x)):=by
           rw[JB,<- JB (z1 (A.P x)),<- q7 _ _ _ (yo (A.P x)) 0];simp[JB]
       _ = 0:=by rw[qT _ (w0 _) 1 0,Ue (by decide),JU]
  refine ⟨-K.L c g,?_⟩;change K.L d k-K.L c g-(K.e A)^2=2*(-K.L c g);rw[<- q];ring
 rcases K.kb u with ⟨A,B,rfl⟩;rw[K.ko,QM,map_neg,wn,wn];rcases h A with ⟨t,r⟩;rcases h B with ⟨v,s⟩;refine ⟨t-v+K.e B*(K.e A-K.e B),?_⟩;linear_combination r-s
lemma z0o (L:Id X) (c:∃ (u v:X->O L.n->J),∀ x i j,L.P x i j=u x i*v x j):wi (K.e L)=(K.e L)^2:=by
 rcases c with ⟨u,v,s⟩
 have d:∀ x,zk (O L.n)*z1 (α:=O 2) (L.P x)=
   z1 (α:=O 2) (L.P x):=by
  intro x;rw[zk,jf];ext i j;simp only[z1,qv,JG,qa,coe_fn_mk,VU,UZ,s,w7];have k:(Equiv.swap (0:O 2) 1) 0=1:=(by decide);have m:(Equiv.swap (0:O 2) 1) 1=0:=(by decide);simp only[k,m];ring
 have g:∀ x,z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x)=
   z1 (α:=O 2) (L.P x):=fun x=>by
  dsimp only[z4];rw[JD,UH,Ut,d x];ext i j;simp only[JH,JJ,QL];ring
 have h:∀ x,z4 (zk (O L.n)) 1*z1 (α:=O 2) (L.P x)=0:=fun x=>by dsimp only[z4];rw[JD,UI,Ut,d x,UC,QI]
 rw[wn];dsimp only[zY,qX,yA]
 have q:K.L ⟨fun x=>z4 (zk (O L.n)) 1*z1 (α:=O 2) (L.P x),
   z8 Jh (zw L.P.continuous)⟩
   (fun x=>by change(z4 (zk (O L.n)) 1*z1 (α:=O 2) (L.P x))*(z4 (zk (O L.n)) 1*z1 (α:=O 2) (L.P x))=z4 (zk (O L.n)) 1*z1 (α:=O 2) (L.P x);rw[h x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 2->O L.n)];exact K.ka _ _ _ _ h
 have r:K.L ⟨fun x=>z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x),
   z8 Jh (zw L.P.continuous)⟩
   (fun x=>by change(z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x))*(z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x))=z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x);rw[g x,qD,L.idem x])=
   (K.e L)^2:=by
  rw[sq,<- K.k7 L,<- K.kc L.P L.idem L.P L.idem]
  let e:(O 2->O L.n)≃ (O L.n×O L.n):={
    toFun:=fun f=>(f 0,f 1)
    invFun:=fun p a=>if a=0 then p.1 else p.2
    left_inv:=fun f=>by ext a;fin_cases a <;> rfl
    right_inv:=fun⟨a,b⟩=>rfl }
  refine K.k9 e _ _ _ _ (fun x i j=>?_);change zg (L.P x) (L.P x) (e i) (e j)=(z4 (zk (O L.n)) 0*z1 (α:=O 2) (L.P x)) i j;rw[g x];simp[zg,z1,qv,e,UZ]
 exact(congrArg₂ (·-·) r q).trans (UD _)
def zz:Jg (O 3):=(Equiv.swap (1:O 3) 2).trans (Equiv.swap 0 1)
lemma z0v:zz.trans (zz.trans zz)=Jf (O 3):=by
 ext a;fin_cases a <;> decide
def zd (ι:Type) [J8 ι][J9 ι]:Ja (O 3->ι) (O 3->ι) J:=qd (qa (ι:=ι) zz)
lemma yE (ι:Type) [J8 ι][J9 ι]:zd ι*zd ι*zd ι=1:=by dsimp only[zd];rw[zP,zP,zF,zF,z0v,wh,wJ]
lemma yV {ι:Type}[J8 ι][J9 ι](A:Ja ι ι J):zd ι*z1 (α:=O 3) A=z1 (α:=O 3) A*zd ι:=zU zz A
def qY {ι:Type}[J8 ι][J9 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):K X:=yB (zd ι) (yE ι) ⟨fun x=>z1 (α:=O 3) (P x),zw P.continuous⟩
 (fun x=>by change z1 (P x)*z1 (P x)=z1 (P x);rw[qD,a x])
 (fun x=>zU zz (P x))
lemma x0 {a b:Type}[J8 a][J9 a][J8 b][J9 b](d:C(X,Ja a a J)) (f:∀ x,d x*d x=d x) (c:C(X,Ja b b J)) (g:∀ x,c x*c x=c x) (U:C(X,Ja a b J)) (V:C(X,Ja b a J)) (h:∀ x,U x*V x=d x) (i:∀ x,V x*U x=c x):qY d f=qY c g:=by
 have k:∀(r:O 3) (x:X),(z6 (zd a) r*z1 (α:=O 3) (d x))*(z6 (zd a) r*z1 (α:=O 3) (d x))=
    z6 (zd a) r*z1 (α:=O 3) (d x):=fun r x=>by
  calc
    _ = (z6 (zd a) r*z6 (zd a) r)*(z1 (d x)*z1 (d x)):=by
        rw[JB,<- JB (z1 (d x)),<- qj _ _ _ (yV (d x)) r];simp[JB]
    _ = _:=by rw[y5 _ (yE a) r r,Ud rfl,qD,f x]
 have m:∀(r:O 3) (x:X),(z6 (zd b) r*z1 (α:=O 3) (c x))*(z6 (zd b) r*z1 (α:=O 3) (c x))=
    z6 (zd b) r*z1 (α:=O 3) (c x):=fun r x=>by
  calc
    _ = (z6 (zd b) r*z6 (zd b) r)*(z1 (c x)*z1 (c x)):=by
        rw[JB,<- JB (z1 (c x)),<- qj _ _ _ (yV (c x)) r];simp[JB]
    _ = _:=by rw[y5 _ (yE b) r r,Ud rfl,qD,g x]
 have j:∀ r:O 3,K.L ⟨fun x=>z6 (zd a) r*z1 (d x),
        z8 Jh (zw d.continuous)⟩ (k r)=
    K.L ⟨fun x=>z6 (zd b) r*z1 (c x),
        z8 Jh (zw c.continuous)⟩ (m r):=by
  intro r
  refine K.kj _ _ _ _ ⟨fun x=>z6 (zd a) r*zK (α:=O 3) (U x),
      z8 Jh (wR U.continuous)⟩
    ⟨fun x=>z6 (zd b) r*zK (α:=O 3) (V x),
      z8 Jh (wR V.continuous)⟩
    (fun x=>?_) (fun x=>?_)
  . change z6 (zd a) r*zK (α:=O 3) (U x)*(z6 (zd b) r*zK (α:=O 3) (V x))=z6 (zd a) r*z1 (α:=O 3) (d x)
    have n:zd a*zK (α:=O 3) (U x)=zK (α:=O 3) (U x)*zd b:=zU zz (U x)
    calc
      z6 (zd a) r*zK (α:=O 3) (U x) *
         (z6 (zd b) r*zK (α:=O 3) (V x))
        = z6 (zd a) r*(zK (α:=O 3) (U x)*z6 (zd b) r) *
          zK (α:=O 3) (V x):=by simp[JB]
      _ = (z6 (zd a) r*z6 (zd a) r) *
          (zK (α:=O 3) (U x)*zK (α:=O 3) (V x)):=by
          rw[<- qj (zd a) (zd b) (zK (α:=O 3) (U x)) n r];simp[JB]
      _ = z6 (zd a) r*z1 (α:=O 3) (d x):=by
          rw[y5 _ (yE a) r r,Ud rfl,jt,h x];rfl
  . change z6 (zd b) r*zK (α:=O 3) (V x)*(z6 (zd a) r*zK (α:=O 3) (U x))=z6 (zd b) r*z1 (α:=O 3) (c x)
    have n:zd b*zK (α:=O 3) (V x)=zK (α:=O 3) (V x)*zd a:=zU zz (V x)
    calc
      z6 (zd b) r*zK (α:=O 3) (V x) *
         (z6 (zd a) r*zK (α:=O 3) (U x))
        = z6 (zd b) r*(zK (α:=O 3) (V x)*z6 (zd a) r) *
          zK (α:=O 3) (U x):=by simp[JB]
      _ = (z6 (zd b) r*z6 (zd b) r) *
          (zK (α:=O 3) (V x)*zK (α:=O 3) (U x)):=by
          rw[<- qj (zd b) (zd a) (zK (α:=O 3) (V x)) n r];simp[JB]
      _ = z6 (zd b) r*z1 (α:=O 3) (c x):=by
          rw[y5 _ (yE b) r r,Ud rfl,jt,i x];rfl
 dsimp only[qY,yB];exact congrArg₂ (·-·) (j 0) (j 1)
lemma vt {ι:Type}[J8 ι][J9 ι](M:Ja ι ι J) (a:M*M=M) (r s:O 3):(z6 (zd ι) r*z1 (α:=O 3) M)*(z6 (zd ι) s*z1 (α:=O 3) M)=if r=s then z6 (zd ι) r*z1 (α:=O 3) M else 0:=by
 calc
  _ = (z6 (zd ι) r*z6 (zd ι) s)*(z1 (α:=O 3) M*z1 (α:=O 3) M):=by
     rw[JB,<- JB (z1 (α:=O 3) M),<- qj _ _ _ (yV M) s];simp[JB]
  _ = _:=by rw[y5 _ (yE _) r s,qD,a];split_ifs <;> simp
lemma vk {ι:Type}[J8 ι][J9 ι](P:C(X,Ja ι ι J)) (b:∀ x,P x*P x=P x):K.L ⟨fun x=>z6 (zd ι) 1*z1 (α:=O 3) (P x),z8 Jh (zw P.continuous)⟩ (fun x=>(vt (P x) (b x) 1 1).trans (Ud rfl))=K.L ⟨fun x=>z6 (zd ι) 2*z1 (α:=O 3) (P x),z8 Jh (zw P.continuous)⟩ (fun x=>(vt (P x) (b x) 2 2).trans (Ud rfl)):=by
 let d:Jg (O 3):=Equiv.swap 1 2;let S:Ja (O 3->ι) (O 3->ι) J:=qd (qa (ι:=ι) d)
 have c:S*S=1:=by
   dsimp only[S];rw[zP,zF]
   have j:d.trans d=Jf (O 3):=by ext a;fin_cases a <;> decide
   rw[j,wh,wJ]
 have f:S*zd ι=(zd ι*zd ι)*S:=by
   dsimp only[S,zd];rw[zP,zP,zP,zF,zF,zF]
   have h:zz.trans d=d.trans (zz.trans zz):=by ext a;fin_cases a <;> decide
   rw[h]
 have i:S*(zd ι*zd ι)=zd ι*S:=by
   calc
    S*(zd ι*zd ι)=(S*zd ι)*zd ι:=(JB _ _ _).symm
    _ = (zd ι*zd ι*S)*zd ι:=by rw[f]
    _ = zd ι*zd ι*(S*zd ι):=by simp[JB]
    _ = zd ι*zd ι*(zd ι*zd ι*S):=by rw[f]
    _ = (zd ι*zd ι*zd ι)*(zd ι*S):=by simp[JB]
    _ = zd ι*S:=by rw[yE,Ut]
 have g:S*z6 (zd ι) 1=z6 (zd ι) 2*S:=by dsimp only[z6];simp only[JE,JD,UG,UH,Us,Ut,f,i];congr 1;abel
 have n:z6 (zd ι) 1*S=S*z6 (zd ι) 2:=by
   calc
    z6 (zd ι) 1*S=(S*S)*z6 (zd ι) 1*S:=by rw[c,Ut]
    _ = S*(S*z6 (zd ι) 1)*S:=by simp[JB]
    _ = S*(z6 (zd ι) 2*S)*S:=by rw[g]
    _ = S*z6 (zd ι) 2*(S*S):=by simp[JB]
    _ = S*z6 (zd ι) 2:=by rw[c,Us]
 refine K.kj _ _ _ _ ⟨fun x=>z6 (zd ι) 1*z1 (α:=O 3) (P x)*S,
    z8
      (z8 Jh (zw P.continuous))
      Jh⟩
   ⟨fun x=>S*(z6 (zd ι) 1*z1 (α:=O 3) (P x)),
    z8 Jh
      (z8 Jh (zw P.continuous))⟩
   (fun x=>?_) (fun x=>?_)
 . change z6 (zd ι) 1*z1 (α:=O 3) (P x)*S*(S*(z6 (zd ι) 1*z1 (α:=O 3) (P x)))=z6 (zd ι) 1*z1 (α:=O 3) (P x)
   calc
    z6 (zd ι) 1*z1 (α:=O 3) (P x)*S*(S*(z6 (zd ι) 1*z1 (α:=O 3) (P x)))
      = z6 (zd ι) 1*z1 (α:=O 3) (P x)*(S*S)*(z6 (zd ι) 1*z1 (α:=O 3) (P x)):=by
       simp[JB]
    _ = z6 (zd ι) 1*z1 (α:=O 3) (P x)*(z6 (zd ι) 1*z1 (α:=O 3) (P x)):=by rw[c,Us]
    _ = (z6 (zd ι) 1*z6 (zd ι) 1)*(z1 (α:=O 3) (P x)*z1 (α:=O 3) (P x)):=by
       rw[JB,<- JB (z1 (α:=O 3) (P x)),<- qj _ _ _ (yV (P x)) 1];simp[JB]
    _ = z6 (zd ι) 1*z1 (α:=O 3) (P x):=by
       rw[y5 _ (yE ι) 1 1,Ud rfl,qD,b x]
 . change S*(z6 (zd ι) 1*z1 (α:=O 3) (P x))*(z6 (zd ι) 1*z1 (α:=O 3) (P x)*S)=z6 (zd ι) 2*z1 (α:=O 3) (P x)
   calc
    S*(z6 (zd ι) 1*z1 (α:=O 3) (P x))*(z6 (zd ι) 1*z1 (α:=O 3) (P x)*S)
      = S*(z6 (zd ι) 1*z1 (α:=O 3) (P x)*(z6 (zd ι) 1*z1 (α:=O 3) (P x)))*S:=by
       simp[JB]
    _ = S*(z6 (zd ι) 1*z1 (α:=O 3) (P x))*S:=by
       have k:z6 (zd ι) 1*z1 (α:=O 3) (P x)*(z6 (zd ι) 1*z1 (α:=O 3) (P x))=
         z6 (zd ι) 1*z1 (α:=O 3) (P x):=by
        calc
         _ = (z6 (zd ι) 1*z6 (zd ι) 1)*(z1 (α:=O 3) (P x)*z1 (α:=O 3) (P x)):=by
            rw[JB,<- JB (z1 (α:=O 3) (P x)),<- qj _ _ _ (yV (P x)) 1];simp[JB]
         _ = _:=by rw[y5 _ (yE ι) 1 1,Ud rfl,qD,b x]
       rw[k]
    _ = (S*z6 (zd ι) 1)*(z1 (α:=O 3) (P x)*S):=by simp[JB]
    _ = (z6 (zd ι) 2*S)*(S*z1 (α:=O 3) (P x)):=by
       have m:z1 (α:=O 3) (P x)*S=S*z1 (α:=O 3) (P x):=(zU d (P x)).symm;rw[g,m]
    _ = z6 (zd ι) 2*(S*S)*z1 (α:=O 3) (P x):=by simp[JB]
    _ = z6 (zd ι) 2*z1 (α:=O 3) (P x):=by rw[c,Us]
def zZ (A:Id X):K X:=qY A.P A.idem
lemma xZ {A B:Id X}(h:IE A B):zZ A=zZ B:=
 by rcases h with ⟨U,V,a,b⟩;exact x0 A.P A.idem B.P B.idem U V a b
lemma jW {c ι:Type}[J8 c][J9 c][J8 ι][J9 ι](j:c->ι) (m:Injective j) (Q:C(X,Ja c c J)) (h:∀ x,Q x*Q x=Q x) (P:C(X,Ja ι ι J)) (d:∀ x,P x*P x=P x) (g:∀ x a b,P x (j a) (j b)=Q x a b) (f:∀ x i₁ i₂,(i₁ ∉ Set.range j\/i₂ ∉ Set.range j)->P x i₁ i₂=0):qY P d=qY Q h:=by
 have n:Continuous (fun x=>Je (fun(i:ι) (b:c)=>P x i (j b))):=by rw[z2];intro i b;exact(z2.mp P.continuous) i (j b)
 have p:Continuous (fun x=>Je (fun(a:c) (i:ι)=>P x (j a) i)):=by rw[z2];intro a i;exact(z2.mp P.continuous) (j a) i
 refine x0 P d Q h ⟨_,n⟩ ⟨_,p⟩ (fun x=>?_) (fun x=>?_)
 . ext i₁ i₂
   simp only[Q5,JC,JG];have q:=QU (QU (d x) i₁) i₂;simp only[JC] at q;rw[<- q]
   have r:∑ k∈Finset.univ.image j,P x i₁ k*P x k i₂=
     ∑ k:ι,P x i₁ k*P x k i₂:=by
    refine UW (Vj _) (fun k _ u=>?_);have s:k ∉ Set.range j:=(by rintro⟨a,rfl⟩;exact u (Finset.mem_image_of_mem j (Qd a)));rw[f x i₁ k (QX s),Ux]
   rw[<- r,Finset.sum_image (fun a _ b _ t=>m t)]
 . ext a b;simp only[Q5,JC,JG];have q:=QU (QU (d x) (j a)) (j b);simp only[JC] at q;rw[q,g x a b]
lemma jv {ι:Type}[J8 ι][J9 ι](V:Ja ι ι J) (a:V*V*V=1) (P Q:C(X,Ja ι ι J)) (d:∀ x,P x*P x=P x) (b:∀ x,V*P x=P x*V) (f:∀ x,Q x*Q x=Q x) (c:∀ x,V*Q x=Q x*V) (h:∀ x,P x=Q x):yB V a P d b=yB V a Q f c:=congrArg₂ (·-·)
 (K.ka _ _ _ _ fun x=>by change z6 V 0*P x=z6 V 0*Q x;rw[h x])
 (K.ka _ _ _ _ fun x=>by change z6 V 1*P x=z6 V 1*Q x;rw[h x])
lemma xh {p q:Prop}[Decidable p][Decidable q]:(if p then (1:J) else 0)*(if q then 1 else 0)=if p/\q then 1 else 0:=by
 by_cases a:p <;> by_cases b:q <;> simp[a,b]
lemma kX {p q s r:Prop}[Decidable p][Decidable q][Decidable s][Decidable r](h:((p/\q)/\s) ↔ r):(if p then (1:J) else 0)*(if q then 1 else 0)*(if s then 1 else 0)=if r then 1 else 0:=by
 by_cases a:p <;> by_cases b:q <;> by_cases c:s <;> simp[a,b,c,<- h]
lemma kI {ι:Type}[J8 ι][J9 ι](k d:C(X,Ja ι ι J)) (m:∀ x,k x*k x=k x) (n:∀ x,d x*d x=d x) (p:∀ x,k x*d x=0) (q:∀ x,d x*k x=0):qY ⟨fun x=>k x+d x,k.continuous.add d.continuous⟩
    (fun x=>by
      change(k x+d x)*(k x+d x)=k x+d x
      rw[UH,UG,UG,m x,n x,p x,q x,Uu,Uv])=
    qY k m+qY d n:=by
 let V:=zd ι;have M:V*V*V=1:=yE ι;let D:O 2->X->Ja ι ι J:=fun b x=>if b=0 then k x else d x
 have hx:∀ b,Continuous (D b):=fun b=>by fin_cases b;exact k.continuous;exact d.continuous
 have hs:∀ b c x,D b x*D c x=if b=c then D b x else 0:=fun b c x=>by
  fin_cases b <;> fin_cases c <;> simp[D,m x,n x,p x,q x]
 let T:(O 3->O 2)->C(X,Ja (O 3->ι) (O 3->ι) J):=fun f=>⟨fun x=>qv (fun a=>D (f a) x),vD (fun a=>hx (f a))⟩
 have w:∀ f g x,T f x*T g x=if f=g then T f x else 0:=fun f g x=>by
  change qv (fun a=>D (f a) x)*qv (fun a=>D (g a) x)=_;rw[xH]
  by_cases hy:f=g
  . subst hy;rw[Ud rfl];congr 1;ext a;simp[hs]
  . rw[Ue hy];have hJ:∃ a:O 3,f a≠g a:=(by by_contra hall;push Not at hall;exact hy (funext hall));rcases hJ with ⟨hH,hE⟩;ext i j;simp only[qv,JG,JI];exact Vn (Qd hH) (by rw[hs _ _ x,Ue hE,JI])
 have u:∀ f x,T f x*T f x=T f x:=fun f x=>by rw[w,Ud rfl]
 have hB:qd (qa (ι:=ι) zz.symm)=V*V:=by
  dsimp only[V,zd];rw[zP,zF,show zz.symm=zz.trans zz by ext a;fin_cases a <;> decide]
 have y:∀ f x,V*T f x*(V*V)=T (f∘zz.symm) x:=fun f x=>by rw[<- hB];exact vq (ι:=ι) zz (fun a=>D (f a) x)
 have hF:V*(V*V)=1:=by rw[<- JB,M]
 have hg:∀ f x,(V*V)*T f x*V=T (f∘zz) x:=fun f x=>by
  have U:=y (f∘zz.symm) x;rw[show(f∘zz.symm)∘zz.symm=f∘zz by funext a;dsimp only[Function.comp_apply];congr 1;fin_cases a <;> decide] at U
  calc
    (V*V)*T f x*V=V*(V*T f x*(V*V))*(V*V):=by
         have h4:V*V*(V*V)=V:=by calc _ = (V*V*V)*V:=by simp[JB]
             _ = V:=by rw[M,Ut]
         calc
          _ = (V*V)*T f x*(V*V*(V*V)):=by rw[h4]
          _ = _:=by simp[JB]
    _ = T (f∘zz) x:=by rw[y f x,U]
 let r:O 3->O 2:=fun _=>0
 let s:O 3->O 2:=fun _=>1
 let t:O 3->O 2:=fun a=>if a=0 then 1 else 0
 let gB:O 3->O 2:=fun a=>if a=0 then 0 else 1
 let z (g:O 3->O 2):C(X,Ja (O 3->ι) (O 3->ι) J):=⟨fun x=>T g x+T (g∘zz.symm) x+T (g∘zz) x,((T g).continuous.add (T _).continuous).add (T _).continuous⟩
 have ht:∀ g:O 3->O 2,g≠g∘zz.symm->g≠g∘zz->g∘zz.symm≠g∘zz->(∀ x,z g x*z g x=z g x)/\(∀ x,V*z g x=z g x*V) /\
    (∀ hM hA,yB V M (z g) hM hA=0):=fun g U h2 h3=>by
  have hM:∀ x,z g x*z g x=z g x:=fun x=>by change(T g x+T (g∘zz.symm) x+T (g∘zz) x)*(T g x+T (g∘zz.symm) x+T (g∘zz) x)=T g x+T (g∘zz.symm) x+T (g∘zz) x;simp only[UH,UG,u,w _ _ x,Ue U,Ue U.symm,Ue h2,Ue h2.symm,Ue h3,Ue h3.symm,Uu,Uv]
  have hA:∀ x,V*z g x=z g x*V:=fun x=>by
    have c2:=y (g∘zz.symm) x;have c3:=y (g∘zz) x;rw[show(g∘zz.symm)∘zz.symm=g∘zz by funext a;dsimp only[Function.comp_apply];congr 1;fin_cases a <;> decide] at c2;rw[show(g∘zz)∘zz.symm=g by funext a;dsimp only[Function.comp_apply];congr 1;fin_cases a <;> decide] at c3;change V*(T g x+T (g∘zz.symm) x+T (g∘zz) x)=(T g x+T (g∘zz.symm) x+T (g∘zz) x)*V
    calc
      _ = (V*T g x*(V*V)+V*T (g∘zz.symm) x*(V*V)+V*T (g∘zz) x*(V*V))*V:=by
          simp only[UH,UG,JB,M,Us]
      _ = (T (g∘zz.symm) x+T (g∘zz) x+T g x)*V:=by rw[y g x,c2,c3]
      _ = _:=by abel_nf
  refine ⟨hM,hA,fun hN hG=>xw V M (T g) (u g) (fun x=>?_) (fun x=>?_) (z g) hN hG
    (fun x=>by change T g x+T (g∘zz.symm) x+T (g∘zz) x=_;rw[y g x,hg g x])⟩
  . calc
      T g x*V*T g x=(T g x*(V*T g x*(V*V)))*V:=by simp only[JB,M,Us]
      _ = 0:=by rw[y g x,w _ _ x,Ue U,JU]
  . calc
      T g x*(V*V)*T g x=(T g x*((V*V)*T g x*V))*(V*V):=by simp only[JB,hF,Us]
      _ = 0:=by rw[hg g x,w _ _ x,Ue h2,JU]
 rcases ht t (fun h=>absurd (QU h 0) (by decide)) (fun h=>absurd (QU h 0) (by decide)) (fun h=>absurd (QU h 1) (by decide)) with ⟨h6,hl,hq⟩;rcases ht gB (fun h=>absurd (QU h 0) (by decide)) (fun h=>absurd (QU h 0) (by decide)) (fun h=>absurd (QU h 1) (by decide)) with ⟨he,hu,hr⟩;let Q:=z t;let MB:=z gB
 have hp:∀ x,z1 (α:=O 3) (k x+d x)=((T r x+T s x)+Q x)+MB x:=fun x=>by
  ext i j;simp only[z1,qv,Q,MB,z,T,D,Q5,JJ,JG,V1,r,s,t,gB,VU]
  simp only[show zz 0=1 by decide,show zz 1=2 by decide,show zz 2=0 by decide,
    show zz.symm 0=2 by decide,show zz.symm 1=0 by decide,show zz.symm 2=1 by decide,
    UN,UO,Fin.reduceEq];ring
 have hm:∀ x,T r x=z1 (α:=O 3) (k x):=fun x=>by ext i j;simp[T,D,r,z1,qv]
 have hn:∀ x,T s x=z1 (α:=O 3) (d x):=fun x=>by ext i j;simp[T,D,s,z1,qv]
 have h7:∀ x,V*T r x=T r x*V:=fun x=>by rw[hm x];exact zU zz (k x)
 have h8:∀ x,V*T s x=T s x*V:=fun x=>by rw[hn x];exact zU zz (d x)
 have hd:∀(f g:O 3->O 2) (x:X),f≠g->T f x*T g x=0:=fun f g x h=>by rw[w,Ue h]
 have h9:r≠s:=fun h=>absurd (QU h 0) (by decide)
 have v:∀ x,(T r x+T s x)*Q x=0/\Q x*(T r x+T s x)=0:=fun x=>
  ⟨by change(T r x+T s x)*(T t x+T (t∘zz.symm) x+T (t∘zz) x)=0
      simp only[UH,UG,w _ _ x,
        show r≠t from fun h=>absurd (QU h 0) (by decide),
        show r≠t∘zz.symm from fun h=>absurd (QU h 1) (by decide),
        show r≠t∘zz from fun h=>absurd (QU h 2) (by decide),
        show s≠t from fun h=>absurd (QU h 1) (by decide),
        show s≠t∘zz.symm from fun h=>absurd (QU h 0) (by decide),
        show s≠t∘zz from fun h=>absurd (QU h 0) (by decide),UO,Uu],
   by change(T t x+T (t∘zz.symm) x+T (t∘zz) x)*(T r x+T s x)=0
      simp only[UH,UG,w _ _ x,
        show t≠r from fun h=>absurd (QU h 0) (by decide),
        show t∘zz.symm≠r from fun h=>absurd (QU h 1) (by decide),
        show t∘zz≠r from fun h=>absurd (QU h 2) (by decide),
        show t≠s from fun h=>absurd (QU h 1) (by decide),
        show t∘zz.symm≠s from fun h=>absurd (QU h 0) (by decide),
        show t∘zz≠s from fun h=>absurd (QU h 0) (by decide),UO,Uu]⟩
 have S:∀ x,((T r x+T s x)+Q x)*MB x=0/\MB x*((T r x+T s x)+Q x)=0:=fun x=>by
  have H:∀(f:O 3->O 2),f=r\/f=s\/f=t\/f=t∘zz.symm\/f=t∘zz ->
      f≠gB/\f≠gB∘zz.symm/\f≠gB∘zz:=fun f hf=>by
    rcases hf with rfl | rfl | rfl | rfl | rfl
    . exact ⟨fun h=>absurd (QU h 1) (by decide),fun h=>absurd (QU h 0) (by decide),fun h=>absurd (QU h 0) (by decide)⟩
    . exact ⟨fun h=>absurd (QU h 0) (by decide),fun h=>absurd (QU h 1) (by decide),fun h=>absurd (QU h 2) (by decide)⟩
    . exact ⟨fun h=>absurd (QU h 0) (by decide),fun h=>absurd (QU h 2) (by decide),fun h=>absurd (QU h 1) (by decide)⟩
    . exact ⟨fun h=>absurd (QU h 2) (by decide),fun h=>absurd (QU h 0) (by decide),fun h=>absurd (QU h 0) (by decide)⟩
    . exact ⟨fun h=>absurd (QU h 1) (by decide),fun h=>absurd (QU h 0) (by decide),fun h=>absurd (QU h 0) (by decide)⟩
  have h0:=H r (QW rfl);have U:=H s (QX (QW rfl));have hh:=H t (QX (QX (QW rfl)));have hi:=H (t∘zz.symm) (QX (QX (QX (QW rfl))));have hj:=H (t∘zz) (QX (QX (QX (QX rfl))));constructor
  . change((T r x+T s x)+(T t x+T (t∘zz.symm) x+T (t∘zz) x))*(T gB x+T (gB∘zz.symm) x+T (gB∘zz) x)=0;simp only[UH,UG,w _ _ x,h0.1,h0.2.1,h0.2.2,U.1,U.2.1,U.2.2,hh.1,hh.2.1,hh.2.2,hi.1,hi.2.1,hi.2.2,hj.1,hj.2.1,hj.2.2,UO,Uu]
  . change(T gB x+T (gB∘zz.symm) x+T (gB∘zz) x)*((T r x+T s x)+(T t x+T (t∘zz.symm) x+T (t∘zz) x))=0;simp only[UH,UG,w _ _ x,h0.1.symm,h0.2.1.symm,h0.2.2.symm,U.1.symm,U.2.1.symm,U.2.2.symm,hh.1.symm,hh.2.1.symm,hh.2.2.symm,hi.1.symm,hi.2.1.symm,hi.2.2.symm,hj.1.symm,hj.2.1.symm,hj.2.2.symm,UO,Uu]
 let E:C(X,Ja (O 3->ι) (O 3->ι) J):=⟨fun x=>T r x+T s x,(T r).continuous.add (T s).continuous⟩;let P:C(X,Ja (O 3->ι) (O 3->ι) J):=⟨fun x=>E x+Q x,E.continuous.add Q.continuous⟩;let W:C(X,Ja (O 3->ι) (O 3->ι) J):=⟨fun x=>P x+MB x,P.continuous.add MB.continuous⟩;have hb:∀ x,E x*E x=E x:=fun x=>by change(T r x+T s x)*(T r x+T s x)=T r x+T s x;rw[UH,UG,UG,u,u,hd _ _ x h9,hd _ _ x h9.symm,Uu,Uv]
 have ho:∀ x,V*E x=E x*V:=fun x=>by change V*(T r x+T s x)=(T r x+T s x)*V;rw[UG,UH,h7 x,h8 x]
 have hk:∀ x,P x*P x=P x:=fun x=>by change(E x+Q x)*(E x+Q x)=E x+Q x;rw[UH,UG,UG,hb x,h6 x];dsimp only[E,coe_mk];rw[(v x).1,(v x).2,Uu,Uv]
 have hw:∀ x,V*P x=P x*V:=fun x=>by change V*(E x+Q x)=(E x+Q x)*V;rw[UG,UH,ho x,hl x]
 have R:∀ x,W x*W x=W x:=fun x=>by change(((T r x+T s x)+Q x)+MB x)*(((T r x+T s x)+Q x)+MB x)=((T r x+T s x)+Q x)+MB x;rw[<- hp x,qD,UH,UG,UG,m x,n x,p x,q x,Uu,Uv]
 have h5:∀ x,V*W x=W x*V:=fun x=>by change V*(((T r x+T s x)+Q x)+MB x)=(((T r x+T s x)+Q x)+MB x)*V;rw[<- hp x];exact zU zz (k x+d x)
 have hC:yB V M W R h5=yB V M (T r) (u r) h7+yB V M (T s) (u s) h8:=by have U:=js V M P MB hk he (fun x=>(S x).1) (fun x=>(S x).2) hw hu;have h2:=js V M E Q hb h6 (fun x=>(v x).1) (fun x=>(v x).2) ho hl;have h3:=js V M (T r) (T s) (u r) (u s) (fun x=>hd _ _ x h9) (fun x=>hd _ _ x h9.symm) h7 h8;change yB V M ⟨fun x=>P x+MB x,_⟩ _ _ = _;rw[U,h2,h3,hq h6 hl,hr he hu,Uu,Uu]
 dsimp only[qY]
 calc
  yB _ _ _ _ _ = yB V M W R h5:=jv V M _ W _ _ R h5 hp
  _ = yB V M (T r) (u r) h7+yB V M (T s) (u s) h8:=hC
  _ = _:=congrArg₂ (·+·) (jv V M (T r) _ _ _ _ _ hm) (jv V M (T s) _ _ _ _ _ hn)
lemma xi (A B:Id X):zZ (A.add B)=zZ A+zZ B:=by
 let c:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (A.P x) (0:J2 B.n),
   zJ A.P.continuous Jh⟩
 let d:C(X,Ja (O (A.n+B.n)) (O (A.n+B.n)) J):=⟨fun x=>z0 (0:J2 A.n) (B.P x),
   zJ Jh B.P.continuous⟩
 rcases xx A B with ⟨f,g,j,k,h,m,p,q,r⟩;have s:qY c f=zZ A:=jW (fun a:O A.n=>J3 (inl a)) (J3.injective.comp VB) A.P A.idem c f m p;have t:qY d g=zZ B:=jW (fun b:O B.n=>J3 (inr b)) (J3.injective.comp VC) B.P B.idem d g q r
 have i:zZ (A.add B)=qY ⟨fun x=>c x+d x,c.continuous.add d.continuous⟩
    (fun x=>by change(c x+d x)*(c x+d x)=c x+d x;rw[<- h x];exact(A.add B).idem x):=by
  dsimp only[zZ,qY];exact jv _ _ _ _ _ _ _ _ fun x=>by change z1 ((A.add B).P x)=z1 (c x+d x);rw[h x];rfl
 rw[i,kI c d f g j k,s,t]
lemma z0p (A B:Id X):zZ (A.mul B)=zZ A*zZ B:=by
 let E:C(X,Ja (O (A.n*B.n)) (O (A.n*B.n)) J):=(A.mul B).P;let R:=O 3->O A.n;let D:=O 3->O B.n;let e:(O 3->O (A.n*B.n))≃ (R×D):=(Equiv.arrowCongr (Jf (O 3)) J4.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _);let d:Ja (R×D) (R×D) J:=zg (zd (O A.n)) 1;let f:Ja (R×D) (R×D) J:=zg 1 (zd (O B.n));have H:d*f=zg (zd (O A.n)) (zd (O B.n)):=(by rw[qz,Us,Ut]);have h9:d*f=f*d:=(by rw[H,qz,Ut,Us])
 have h0:∀ r:O 3,z6 d r=zg (z6 (zd (O A.n)) r) 1:=by
  intro r;have he:d*d=zg (zd (O A.n)*zd (O A.n)) 1:=(by rw[qz,Ut]);fin_cases r <;>
  . dsimp only[z6]
    rw[he];ext p q;simp only[d,zg,JH,JJ,JF,JG,VG,QL]
    by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;> simp[h1,h2]
 have h3:∀ r:O 3,z6 f r=zg 1 (z6 (zd (O B.n)) r):=by
  intro r;have hf:f*f=zg 1 (zd (O B.n)*zd (O B.n)):=(by rw[qz,Ut]);fin_cases r <;>
  . dsimp only[z6]
    rw[hf];ext p q;simp only[f,zg,JH,JJ,JF,JG,VG,QL]
    by_cases h1:p.1=q.1 <;> by_cases h2:p.2=q.2 <;> simp[h1,h2]
 let u:O 3->C(X,Ja R R J):=fun r=>⟨fun x=>z6 (zd (O A.n)) r*z1 (A.P x),z8 Jh (zw A.P.continuous)⟩
 let v:O 3->C(X,Ja D D J):=fun r=>⟨fun x=>z6 (zd (O B.n)) r*z1 (B.P x),z8 Jh (zw B.P.continuous)⟩
 have M:∀ r s x,u r x*u s x=if r=s then u r x else 0:=fun r s x=>vt (A.P x) (A.idem x) r s
 have Q:∀ r s x,v r x*v s x=if r=s then v r x else 0:=fun r s x=>vt (B.P x) (B.idem x) r s
 have b:∀ r x,u r x*u r x=u r x:=fun r x=>by rw[M,Ud rfl]
 have c:∀ r x,v r x*v r x=v r x:=fun r x=>by rw[Q,Ud rfl]
 have W:∀(x:X) (i j:O 3->O (A.n*B.n)),zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (B.P x)) (e i) (e j)=z1 (E x) i j:=fun x i j=>by simp only[zg,z1,qv,JG,e,Q0];exact V9.symm
 have S:∀(i j:O 3->O (A.n*B.n)),(d*f) (e i) (e j)=zd (O (A.n*B.n)) i j:=fun i j=>by
  rw[H];dsimp only[zg,zd,qd,of_apply,qa,coe_fn_mk,e,trans_apply]
  exact vQ ⟨fun⟨h1,h2⟩=>funext fun a=>J4.symm.injective (QV (QU h1 a) (QU h2 a)),
    fun h=>⟨funext fun a=>by subst h;rfl,funext fun a=>by subst h;rfl⟩⟩
 have hj:∀(x:X) (i j:O 3->O (A.n*B.n)),((d*f)*zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (B.P x))) (e i) (e j)=(zd (O (A.n*B.n))*z1 (α:=O 3) (E x)) i j:=fun x i j=>by
  rw[JC,JC,<- e.sum_comp];exact Qc rfl fun k _=>by rw[S i k,W x k j]
 have hc:∀(i j:O 3->O (A.n*B.n)),((d*f)*(d*f)) (e i) (e j)=(zd (O (A.n*B.n))*zd (O (A.n*B.n))) i j:=fun i j=>by
  rw[JC,JC,<- e.sum_comp];exact Qc rfl fun k _=>by rw[S i k,S k j]
 have hg:∀(x:X) (i j:O 3->O (A.n*B.n)),(((d*f)*(d*f))*zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (B.P x))) (e i) (e j)=((zd (O (A.n*B.n))*zd (O (A.n*B.n)))*z1 (α:=O 3) (E x)) i j:=fun x i j=>by
  rw[JC,JC,<- e.sum_comp];exact Qc rfl fun k _=>by rw[hc i k,W x k j]
 have h4:∀(r:O 3) (x:X) (i j:O 3->O (A.n*B.n)),(z6 (d*f) r*zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (B.P x))) (e i) (e j)=(z6 (zd (O (A.n*B.n))) r*z1 (α:=O 3) (E x)) i j:=fun r x i j=>by
  fin_cases r <;> (dsimp only[z6];simp only[JD,UH,Ut,JH,JJ,QL,W,hj,hg])
 have U:∀ y z x,(z6 d y*z6 f z)*zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (B.P x))=zg (u y x) (v z x):=fun y z x=>by rw[h0 y,h3 z,qz,Us,Ut,qz];rfl
 have h7:=xQ d f h9
 have w:∀(y h5 z h6:O 3),(y≠z\/h5≠h6)->∀ x,zg (u y x) (v h5 x)*zg (u z x) (v h6 x)=0:=fun y h5 z h6 hk x=>by
  rw[qz];rcases hk with hr | hs
  . rw[M _ _ x,Ue hr];ext p q;simp[zg]
  . rw[Q _ _ x,Ue hs];ext p q;simp[zg]
 have h8:∀(r:O 3) (x:X),(z6 (zd (O (A.n*B.n))) r*z1 (α:=O 3) (E x))*(z6 (zd (O (A.n*B.n))) r*z1 (α:=O 3) (E x))=z6 (zd (O (A.n*B.n))) r*z1 (α:=O 3) (E x):=fun r x=>(vt (E x) ((A.mul B).idem x) r r).trans (Ud rfl)
 have V:∀(r g m t:O 3),z6 (d*f) r=z6 d 0*z6 f g+z6 d 1*z6 f m+z6 d 2*z6 f t->K.L ⟨fun x=>z6 (zd (O (A.n*B.n))) r*z1 (α:=O 3) (E x),z8 Jh (zw E.continuous)⟩ (h8 r)=
    K.L (u 0) (b 0)*K.L (v g) (c g)+K.L (u 1) (b 1)*K.L (v m) (c m)+K.L (u 2) (b 2)*K.L (v t) (c t):=fun r g m t hl=>by
  rw[<- K.kc (u 0) (b 0) (v g) (c g),<- K.kc (u 1) (b 1) (v m) (c m),<- K.kc (u 2) (b 2) (v t) (c t),<- K.ke,<- K.ke]
  . exact K.k9 e _ _ _ _ fun x i j=>by
     dsimp only[coe_mk];rw[<- h4 r x i j,hl,UH,UH,U 0 g x,U 1 m x,U 2 t x]
  . intro x;change(zg (u 0 x) (v g x)+zg (u 1 x) (v m x))*zg (u 2 x) (v t x)=0;rw[UH,w 0 g 2 t (QW (by decide)) x,w 1 m 2 t (QW (by decide)) x,Uu]
  . intro x;change zg (u 2 x) (v t x)*(zg (u 0 x) (v g x)+zg (u 1 x) (v m x))=0;rw[UG,w 2 t 0 g (QW (by decide)) x,w 2 t 1 m (QW (by decide)) x,Uu]
  . intro x;exact w 0 g 1 m (QW (by decide)) x
  . intro x;exact w 1 m 0 g (QW (by decide)) x
 have hh:K.L (u 1) (b 1)=K.L (u 2) (b 2):=vk A.P A.idem;have hi:K.L (v 1) (c 1)=K.L (v 2) (c 2):=vk B.P B.idem;dsimp only[zZ,qY,yB];have hd:=congrArg₂ (·-·) (V 0 0 2 1 h7.1) (V 1 1 0 2 h7.2);rw[<- hh,<- hi] at hd
 exact hd.trans (by
  change _ = (K.L (u 0) (b 0)-K.L (u 1) (b 1))*(K.L (v 0) (c 0)-K.L (v 1) (c 1))
  ring)
lemma z0q:zZ (Id.Z1:Id X)=1:=by
 let b:C(X,J2 1):=(Id.Z1:Id X).P;have d:(univ:Finset (O 3->O 1))={fun _=>0}:=(by ext f;simp[funext_iff])
 have p:∀(x:X) (i j:O 3->O 1),
   (z6 (zd (O 1)) 0*z1 (α:=O 3) (b x)) i j=b x 0 0:=by
  intro x i j;have g:i=fun _=>0:=funext fun a=>UT _ _
  have h:j=fun _=>0:=funext fun a=>UT _ _
  subst g;subst h;have k:qa zz (fun _:O 3=>(0:O 1))=fun _=>0:=rfl
  simp only[z6,zd,qd,z1,qv,b,Id.Z1,Y5,JH,JJ,JC,JG,JF,QL,d,Qn,k,UN,Y6];ring
 have q:∀(x:X) (i j:O 3->O 1),
   (z6 (zd (O 1)) 1*z1 (α:=O 3) (b x)) i j=0:=by
  intro x i j;have g:i=fun _=>0:=funext fun a=>UT _ _
  have h:j=fun _=>0:=funext fun a=>UT _ _
  subst g;subst h;have k:qa zz (fun _:O 3=>(0:O 1))=fun _=>0:=rfl
  simp only[z6,zd,qd,z1,qv,b,Id.Z1,Y5,JH,JJ,JC,JG,JF,QL,d,Qn,k,UN,Y6];linear_combination (1/3:J)*ω₃_sq_add_ω₃_add_one
 let r:(O 3->O 1)≃ O 1:={
   toFun:=fun _=>0
   invFun:=fun _ _=>0
   left_inv:=fun f=>funext fun _=>UT _ _
   right_inv:=fun a=>UT _ _ }
 dsimp only[zZ,qY,yB]
 have m:K.L ⟨fun x=>z6 (zd (O 1)) 0*z1 (α:=O 3) (b x),
   z8 Jh (zw b.continuous)⟩
   (fun x=>by
    change z6 (zd (O 1)) 0*z1 (b x)*(z6 (zd (O 1)) 0*z1 (b x))=_
    calc
     _ = (z6 (zd (O 1)) 0*z6 (zd (O 1)) 0)*(z1 (b x)*z1 (b x)):=by
        rw[JB,<- JB (z1 (b x)),<- qj _ _ _ (yV (b x)) 0];simp[JB]
     _ = _:=by have c:b x*b x=b x:=(Id.Z1:Id X).idem x;rw[y5 _ (yE _) 0 0,Ud rfl,qD,c];rfl)=1:=by
  rw[<- K.ks,<- K.k7 (Id.Z1:Id X)];exact K.k9 r _ _ b (Id.Z1:Id X).idem (fun x i j=>(p x i j).symm)
 have n:K.L ⟨fun x=>z6 (zd (O 1)) 1*z1 (α:=O 3) (b x),
   z8 Jh (zw b.continuous)⟩
   (fun x=>by
    change z6 (zd (O 1)) 1*z1 (b x)*(z6 (zd (O 1)) 1*z1 (b x))=_
    calc
     _ = (z6 (zd (O 1)) 1*z6 (zd (O 1)) 1)*(z1 (b x)*z1 (b x)):=by
        rw[JB,<- JB (z1 (b x)),<- qj _ _ _ (yV (b x)) 1];simp[JB]
     _ = _:=by have c:b x*b x=b x:=(Id.Z1:Id X).idem x;rw[y5 _ (yE _) 1 1,Ud rfl,qD,c];rfl)=0:=by
  rw[<- K.kk (X:=X) (ι:=O 3->O 1)];exact K.ka _ _ _ _ (fun x=>by ext i j;exact q x i j)
 exact(congrArg₂ (·-·) m n).trans (UD 1)
lemma kh:zZ (Id.Z0:Id X)=0:=by
 let a:C(X,J2 0):=(Id.Z0:Id X).P;have b:∀(r:O 3) (x:X),z6 (zd (O 0)) r*z1 (α:=O 3) (a x)=0:=(by intro r x;ext i;exact Fin.elim0 (i 0))
 dsimp only[zZ,qY,yB]
 have c:K.L ⟨fun x=>z6 (zd (O 0)) 0*z1 (α:=O 3) (a x),
   z8 Jh (zw a.continuous)⟩
   (fun x=>by change(z6 (zd (O 0)) 0*z1 (α:=O 3) (a x))*(z6 (zd (O 0)) 0*z1 (α:=O 3) (a x))=z6 (zd (O 0)) 0*z1 (α:=O 3) (a x);rw[b 0 x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 3->O 0)];exact K.ka _ _ _ _ (b 0)
 have d:K.L ⟨fun x=>z6 (zd (O 0)) 1*z1 (α:=O 3) (a x),
   z8 Jh (zw a.continuous)⟩
   (fun x=>by change(z6 (zd (O 0)) 1*z1 (α:=O 3) (a x))*(z6 (zd (O 0)) 1*z1 (α:=O 3) (a x))=z6 (zd (O 0)) 1*z1 (α:=O 3) (a x);rw[b 1 x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 3->O 0)];exact K.ka _ _ _ _ (b 1)
 exact(congrArg₂ (·-·) c d).trans (UC 0)
def wz:K X →+* K X where
 toFun:=Quotient.lift (fun p:Id X×Id X=>zZ p.1-zZ p.2)
  (fun⟨A₁,B₁⟩ ⟨A₂,B₂⟩ h=>by
   have b:K.mk A₁ B₁=K.mk A₂ B₂:=Qa h;rcases K.kt.mp b with ⟨k,c⟩;have a:=xZ c;simp only[xi] at a
   linear_combination a)
 map_one':=by
  change zZ Id.Z1-zZ Id.Z0=1;rw[z0q,kh,UD]
 map_mul' u v:=by
  rcases K.kb u with ⟨A₁,B₁,rfl⟩;rcases K.kb v with ⟨A₂,B₂,rfl⟩;change zZ ((A₁.mul A₂).add (B₁.mul B₂))-zZ ((A₁.mul B₂).add (B₁.mul A₂))=(zZ A₁-zZ B₁)*(zZ A₂-zZ B₂);simp only[xi,z0p];ring
 map_zero':=by
  change zZ Id.Z0-zZ Id.Z0=0;exact UC _
 map_add' u v:=by
  rcases K.kb u with ⟨A₁,B₁,rfl⟩;rcases K.kb v with ⟨A₂,B₂,rfl⟩;change zZ (A₁.add A₂)-zZ (B₁.add B₂)=(zZ A₁-zZ B₁)+(zZ A₂-zZ B₂);simp only[xi];ring
lemma v9 (A:Id X):wz (K.e A)=zZ A:=by change zZ A-zZ Id.Z0=zZ A;rw[kh,UD]
lemma z0D {ι:Type}[J8 ι][J9 ι](P:C(X,Ja ι ι J)) (a:∀ x,P x*P x=P x):wz (K.L P a)=qY P a:=by
 dsimp only[K.L];rw[v9];let e:=Fintype.equivFin ι;let A:=j9 e P a
 have b:Continuous (fun x=>Je (fun(i:O (card ι)) (j:ι)=>
    P x (e.symm i) j)):=by
   rw[z2];intro i j;exact(z2.mp P.continuous) (e.symm i) j
 have c:Continuous (fun x=>Je (fun(i:ι) (j:O (card ι))=>
    P x i (e.symm j))):=by
   rw[z2];intro i j;exact(z2.mp P.continuous) i (e.symm j)
 refine x0 A.P A.idem P a ⟨_,b⟩ ⟨_,c⟩ (fun x=>?_) (fun x=>?_)
 . change Je (fun(i:O (card ι)) (j:ι)=>P x (e.symm i) j)*Je (fun(i:ι) (j:O (card ι))=>P x i (e.symm j))=reindex e e (P x);ext i j;simp only[JC,JG,JM,JL];simpa[JC] using QU (QU (a x) (e.symm i)) (e.symm j)
 . change Je (fun(i:ι) (j:O (card ι))=>P x i (e.symm j))*Je (fun(i:O (card ι)) (j:ι)=>P x (e.symm i) j)=P x;ext i j;simp only[JC,JG];rw[e.symm.sum_comp (fun k=>P x i k*P x k j)];simpa[JC] using QU (QU (a x) i) j
lemma xj (f:C(Y,X)) (u:K X):wz (K.l f u)=K.l f (wz u):=by
 rcases K.kb u with ⟨A,B,rfl⟩;rw[K.ko,QM,map_neg,QM,map_neg,K.k8,K.k8,v9,v9,QM,map_neg,v9,v9];have a:∀ C:Id X,zZ (C.pullback f)=K.l f (zZ C):=fun C=>by dsimp only[zZ,qY,yB];rw[QN,K.kp,K.kp];rfl
 rw[a A,a B,QM,map_neg]
lemma z0r (L:Id X) (d:∃ (u v:X->O L.n->J),∀ x i j,L.P x i j=u x i*v x j):wz (K.e L)=(K.e L)^3:=by
 rcases d with ⟨u,v,y⟩
 have g:∀ x,zd (O L.n)*z1 (α:=O 3) (L.P x)=
   z1 (α:=O 3) (L.P x):=by
  intro x;rw[zd,jf];ext i j;simp only[z1,qv,JG,qa,coe_fn_mk,VU,V1,y];have z:zz 0=1:=(by decide);have E:zz 1=2:=(by decide);have W:zz 2=0:=(by decide);simp only[z,E,W];ring
 have k:∀ x,(zd (O L.n)*zd (O L.n))*z1 (α:=O 3) (L.P x)=
   z1 (α:=O 3) (L.P x):=fun x=>by
  rw[JB,g x,g x]
 have q:∀ x,z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x)=
   z1 (α:=O 3) (L.P x):=fun x=>by
  dsimp only[z6];rw[JD,UH,UH,Ut,g x,k x];ext i j;simp only[JH,JJ,QL];ring
 have s:∀ x,z6 (zd (O L.n)) 1*z1 (α:=O 3) (L.P x)=0:=fun x=>by dsimp only[z6];rw[JD,UH,UH,Ut,JD,JD,g x,k x];ext i j;simp only[JH,JJ,JI,QL];linear_combination (1/3*z1 (α:=O 3) (L.P x) i j)*ω₃_sq_add_ω₃_add_one
 rw[v9];dsimp only[zZ,qY,yB]
 have t:K.L ⟨fun x=>z6 (zd (O L.n)) 1*z1 (α:=O 3) (L.P x),
   z8 Jh (zw L.P.continuous)⟩
   (fun x=>by change(z6 (zd (O L.n)) 1*z1 (α:=O 3) (L.P x))*(z6 (zd (O L.n)) 1*z1 (α:=O 3) (L.P x))=z6 (zd (O L.n)) 1*z1 (α:=O 3) (L.P x);rw[s x,JU])=0:=by
  rw[<- K.kk (X:=X) (ι:=O 3->O L.n)];exact K.ka _ _ _ _ s
 have w:K.L ⟨fun x=>z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x),
   z8 Jh (zw L.P.continuous)⟩
   (fun x=>by change(z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x))*(z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x))=z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x);rw[q x,qD,L.idem x])=
   (K.e L)^3:=by
  have m:(K.e L)^3=(K.e L*K.e L)*K.e L:=(by ring);rw[m,<- K.k7 L,<- K.kc L.P L.idem L.P L.idem,<- K.kc _ _ L.P L.idem]
  let e:(O 3->O L.n)≃ ((O L.n×O L.n)×O L.n):={
    toFun:=fun f=>((f 0,f 1),f 2)
    invFun:=fun p a=>match a with | 0=>p.1.1 | 1=>p.1.2 | 2=>p.2
    left_inv:=fun f=>by ext a;fin_cases a <;> rfl
    right_inv:=fun⟨⟨a,b⟩,c⟩=>rfl }
  refine K.k9 e _ _ _ _ (fun x i j=>?_);change zg (zg (L.P x) (L.P x)) (L.P x) (e i) (e j)=(z6 (zd (O L.n)) 0*z1 (α:=O 3) (L.P x)) i j;rw[q x];simp[zg,z1,qv,e,V1,Uy]
 exact(congrArg₂ (·-·) w t).trans (UD _)
def πU6:Jg (O 2×O 3):=prodCongr w7 (Jf (O 3))
def πV6:Jg (O 2×O 3):=prodCongr (Jf (O 2)) zz
def πVrow6 (a:O 2):Jg (O 2×O 3) where
 toFun p:=(p.1,if p.1=a then zz p.2 else p.2)
 invFun p:=(p.1,if p.1=a then zz.symm p.2 else p.2)
 left_inv:=fun⟨r,c⟩=>by by_cases h:r=a <;> simp[h]
 right_inv:=fun⟨r,c⟩=>by by_cases h:r=a <;> simp[h]
def πUcol6 (b:O 3):Jg (O 2×O 3) where
 toFun p:=(if p.2=b then w7 p.1 else p.1,p.2)
 invFun p:=(if p.2=b then w7 p.1 else p.1,p.2)
 left_inv:=fun⟨r,c⟩=>by
  by_cases h:c=b <;> simp[h]
  exact QU (QT DFunLike.coe jg) r
 right_inv:=fun⟨r,c⟩=>by
  by_cases h:c=b <;> simp[h]
  exact QU (QT DFunLike.coe jg) r
def ya (A:Id X):C(X,Ja ((O 2×O 3)->O A.n) ((O 2×O 3)->O A.n) J):=⟨fun x=>z1 (α:=O 2×O 3) (A.P x),zw A.P.continuous⟩
lemma xz (A:Id X) (x:X):ya A x*ya A x=ya A x:=by change z1 (α:=O 2×O 3) (A.P x)*z1 (α:=O 2×O 3) (A.P x)=z1 (α:=O 2×O 3) (A.P x);rw[qD,A.idem x]
lemma wY (A:Id X) (a:Jg (O 2×O 3)) (x:X):qd (qa (ι:=O A.n) a)*ya A x=ya A x*qd (qa (ι:=O A.n) a):=zU a (A.P x)
def U6 (n:ℕ):Ja ((O 2×O 3)->O n) ((O 2×O 3)->O n) J:=qd (qa (ι:=O n) πU6)
def V6 (n:ℕ):Ja ((O 2×O 3)->O n) ((O 2×O 3)->O n) J:=qd (qa (ι:=O n) πV6)
lemma xA (n:ℕ):U6 n*U6 n=1:=by
 dsimp only[U6];rw[zP,zF]
 have h:πU6.trans πU6=Jf (O 2×O 3):=by
  ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)
 rw[h,wh,wJ]
lemma jl (n:ℕ):V6 n*V6 n*V6 n=1:=by
 dsimp only[V6];rw[zP,zP,zF,zF]
 have h:πV6.trans (πV6.trans πV6)=Jf (O 2×O 3):=by
  ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)
 rw[h,wh,wJ]
lemma jw (n:ℕ):U6 n*V6 n=V6 n*U6 n:=by
 dsimp only[U6,V6];rw[zP,zP,zF,zF]
 have h:πV6.trans πU6=πU6.trans πV6:=by
  ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)
 rw[h]
lemma z0A (A:Id X) (x:X):U6 A.n*ya A x=ya A x*U6 A.n:=wY A πU6 x
lemma z0B (A:Id X) (x:X):V6 A.n*ya A x=ya A x*V6 A.n:=wY A πV6 x
def ki (A:Id X) (s:O 3):C(X,Ja ((O 2×O 3)->O A.n) ((O 2×O 3)->O A.n) J):=⟨fun x=>z6 (V6 A.n) s*ya A x,
 z8 Jh (ya A).continuous⟩
lemma jN (A:Id X) (s:O 3) (x:X):ki A s x*ki A s x=ki A s x:=by
 change z6 (V6 A.n) s*ya A x*(z6 (V6 A.n) s*ya A x)=z6 (V6 A.n) s*ya A x
 calc
  _ = (z6 (V6 A.n) s*z6 (V6 A.n) s)*(ya A x*ya A x):=by
     rw[JB,<- JB (ya A x),<- qj (V6 A.n) (V6 A.n) (ya A x) (wY A πV6 x) s];simp[JB]
  _ = z6 (V6 A.n) s*ya A x:=by rw[y5 (V6 A.n) (jl A.n) s s,Ud rfl,xz]
lemma kF (A:Id X) (s:O 3) (x:X):U6 A.n*ki A s x=ki A s x*U6 A.n:=by
 change U6 A.n*(z6 (V6 A.n) s*ya A x)=(z6 (V6 A.n) s*ya A x)*U6 A.n
 calc
  U6 A.n*(z6 (V6 A.n) s*ya A x)
    = (U6 A.n*z6 (V6 A.n) s)*ya A x:=(JB _ _ _).symm
  _ = z6 (V6 A.n) s*(U6 A.n*ya A x):=by
     rw[<- qj (V6 A.n) (V6 A.n) (U6 A.n) (jw A.n).symm s,JB]
  _ = z6 (V6 A.n) s*ya A x*U6 A.n:=by rw[z0A A x,JB]
def kj (A:Id X) (r:O 2):C(X,Ja ((O 2×O 3)->O A.n) ((O 2×O 3)->O A.n) J):=⟨fun x=>z4 (U6 A.n) r*ya A x,
 z8 Jh (ya A).continuous⟩
lemma jO (A:Id X) (r:O 2) (x:X):kj A r x*kj A r x=kj A r x:=by
 change z4 (U6 A.n) r*ya A x*(z4 (U6 A.n) r*ya A x)=z4 (U6 A.n) r*ya A x
 calc
  _ = (z4 (U6 A.n) r*z4 (U6 A.n) r)*(ya A x*ya A x):=by
     rw[JB,<- JB (ya A x),<- q7 (U6 A.n) (U6 A.n) (ya A x) (wY A πU6 x) r];simp[JB]
  _ = z4 (U6 A.n) r*ya A x:=by rw[qT (U6 A.n) (xA A.n) r r,Ud rfl,xz]
lemma kG (A:Id X) (r:O 2) (x:X):V6 A.n*kj A r x=kj A r x*V6 A.n:=by
 change V6 A.n*(z4 (U6 A.n) r*ya A x)=(z4 (U6 A.n) r*ya A x)*V6 A.n
 calc
  V6 A.n*(z4 (U6 A.n) r*ya A x)
    = (V6 A.n*z4 (U6 A.n) r)*ya A x:=(JB _ _ _).symm
  _ = z4 (U6 A.n) r*(V6 A.n*ya A x):=by
     rw[<- q7 (U6 A.n) (U6 A.n) (V6 A.n) (jw A.n) r,JB]
  _ = z4 (U6 A.n) r*ya A x*V6 A.n:=by rw[z0B A x,JB]
lemma z0f (A:Id X):wi (wz (K.e A))=yA (U6 A.n) (xA A.n) (ki A 0) (jN A 0) (kF A 0)-yA (U6 A.n) (xA A.n) (ki A 1) (jN A 1) (kF A 1):=by
 let α:=O 2×O 3;let W:=α->O A.n;let m:=ya A;have hD:∀ x,m x*m x=m x:=xz A;let U:=U6 A.n;let V:=V6 A.n
 let g:O 2->Ja W W J:=fun a=>qd (qa (ι:=O A.n) (πVrow6 a))
 have D:U*U=1:=xA A.n;have hE:V*V*V=1:=jl A.n;have hN:U*V=V*U:=jw A.n
 have h2:∀ a:O 2,g a*g a*g a=1:=fun a=>by
  dsimp only[g];rw[zP,zP,zF,zF,
    show(πVrow6 a).trans ((πVrow6 a).trans (πVrow6 a))=Jf α by ext⟨r,c⟩ <;> (fin_cases a <;> fin_cases r <;> fin_cases c <;> decide),
    wh,wJ]
 have h3:g 0*g 1=g 1*g 0:=by
  dsimp only[g];rw[zP,zP,zF,zF,
    show(πVrow6 1).trans (πVrow6 0)=(πVrow6 0).trans (πVrow6 1) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have h8:V=g 0*g 1:=by
  dsimp only[V,V6,g];rw[zP,zF,
    show(πVrow6 1).trans (πVrow6 0)=πV6 by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have hx:U*g 0=g 1*U:=by
  dsimp only[U,U6,g];rw[zP,zP,zF,zF,
    show(πVrow6 0).trans πU6=πU6.trans (πVrow6 1) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have hy:U*g 1=g 0*U:=by
  dsimp only[U,U6,g];rw[zP,zP,zF,zF,
    show(πVrow6 1).trans πU6=πU6.trans (πVrow6 0) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 let R:O 3->O 3->C(X,Ja W W J):=fun r s=>⟨fun x=>z6 (g 0) r*z6 (g 1) s*m x,z8 Jh m.continuous⟩
 have H:∀ r s,z6 (g 0) r*z6 (g 1) s=z6 (g 1) s*z6 (g 0) r:=fun r s=>qj _ _ _ (qj _ _ _ h3.symm s).symm r
 have w:∀ E y q v x,R E y x*R q v x=if (E=q/\y=v) then R E y x else 0:=fun E y q v x=>by
  change z6 (g 0) E*z6 (g 1) y*m x*(z6 (g 0) q*z6 (g 1) v*m x)=_;have hF:m x*z6 (g 0) q=z6 (g 0) q*m x:=(qj _ _ (m x) (wY A (πVrow6 0) x) q).symm;have hG:m x*z6 (g 1) v=z6 (g 1) v*m x:=(qj _ _ (m x) (wY A (πVrow6 1) x) v).symm
  have hi:z6 (g 0) E*z6 (g 1) y*m x*(z6 (g 0) q*z6 (g 1) v*m x)=
      (z6 (g 0) E*z6 (g 0) q)*(z6 (g 1) y*z6 (g 1) v)*(m x*m x):=by
    calc
      _ = z6 (g 0) E*z6 (g 1) y*(m x*z6 (g 0) q)*z6 (g 1) v*m x:=by simp[JB]
      _ = z6 (g 0) E*(z6 (g 1) y*z6 (g 0) q)*(m x*z6 (g 1) v)*m x:=by rw[hF];simp[JB]
      _ = _:=by rw[<- H q y,hG];simp[JB]
  rw[hi,y5 _ (h2 0) E q,y5 _ (h2 1) y v,hD x]
  by_cases hr:E=q <;> by_cases hs:y=v <;> simp[hr,hs,R]
 have z:∀ r s x,R r s x*R r s x=R r s x:=fun r s x=>by rw[w,Ud ⟨rfl,rfl⟩]
 have S:∀ r s x,U*R r s x=R s r x*U:=fun r s x=>by
  change U*(z6 (g 0) r*z6 (g 1) s*m x)=(z6 (g 0) s*z6 (g 1) r*m x)*U
  calc
    _ = (U*z6 (g 0) r)*z6 (g 1) s*m x:=by simp[JB]
    _ = z6 (g 1) r*(U*z6 (g 1) s)*m x:=by rw[(qj _ _ U hx.symm r).symm];simp[JB]
    _ = (z6 (g 1) r*z6 (g 0) s)*(U*m x):=by rw[(qj _ _ U hy.symm s).symm];simp[JB]
    _ = _:=by rw[<- H s r,z0A A x];simp[JB];rfl
 have Q:∀ r:O 3,yA U D (R r r) (z r r) (S r r)=wi (K.L ⟨fun x=>z6 (zd (O A.n)) r*z1 (A.P x),
      z8 Jh (zw A.P.continuous)⟩
      (fun x=>(vt (A.P x) (A.idem x) r r).trans (Ud rfl))):=fun r=>by
  rw[z0C];let u:W≃ (O 2->(O 3->O A.n)):=Equiv.curry (O 2) (O 3) (O A.n);have hH:∀ i j:W,zk (O 3->O A.n) (u i) (u j)=U i j:=fun i j=>by simp only[zk,U,U6,qd,JG,qa,coe_fn_mk,u];exact if_congr ⟨fun h=>funext fun⟨a,b⟩=>QU (QU h a) b,fun h=>funext fun a=>funext fun b=>QU h (a,b)⟩ rfl rfl
  have hj:∀ x (i j:W),z1 (α:=O 2) (z6 (zd (O A.n)) r*z1 (A.P x)) (u i) (u j)=R r r x i j:=fun x i j=>by
    let eP:(O 2->(O 3->O A.n))≃ ((O 3->O A.n)×(O 3->O A.n)):=
      ⟨fun f=>(f 0,f 1),fun p a=>if a=0 then p.1 else p.2,fun f=>by ext a;fin_cases a <;> rfl,fun⟨_,_⟩=>rfl⟩
    let t:=u.trans eP;have hk:∀ i j:W,zg (1:Ja (O 3->O A.n) (O 3->O A.n) J) 1 (t i) (t j)=(1:Ja W W J) i j:=fun i j=>by simp only[zg,JG,JF,xh,<- VG,t.apply_eq_iff_eq]
    have h9:∀ i j:W,zg (zd (O A.n)) 1 (t i) (t j)=g 0 i j:=fun i j=>by
      dsimp only[zg,zd,g,qd,of_apply,Matrix.one_apply,qa,coe_fn_mk,t,trans_apply,u,eP,πVrow6]
      exact vQ ⟨fun⟨h0,h1⟩=>funext fun⟨a,c⟩=>by fin_cases a;exact QU h0 c;exact QU h1 c,
        fun h=>⟨funext fun c=>by simpa[Equiv.curry] using QU h (0,c),funext fun c=>by simpa[Equiv.curry] using QU h (1,c)⟩⟩
    have ha:∀ i j:W,zg 1 (zd (O A.n)) (t i) (t j)=g 1 i j:=fun i j=>by
      dsimp only[zg,zd,g,qd,of_apply,Matrix.one_apply,qa,coe_fn_mk,t,trans_apply,u,eP,πVrow6]
      exact vQ ⟨fun⟨h0,h1⟩=>funext fun⟨a,c⟩=>by fin_cases a;exact QU h0 c;exact QU h1 c,
        fun h=>⟨funext fun c=>by simpa[Equiv.curry] using QU h (0,c),funext fun c=>by simpa[Equiv.curry] using QU h (1,c)⟩⟩
    have hd:∀ i j:W,zg (zd (O A.n)*zd (O A.n)) 1 (t i) (t j)=(g 0*g 0) i j:=fun i j=>by
      rw[show zg (zd (O A.n)*zd (O A.n)) (1:Ja (O 3->O A.n) (O 3->O A.n) J)=zg (zd (O A.n)) 1*zg (zd (O A.n)) 1 by rw[qz,Ut],
        JC,JC,<- t.sum_comp]
      exact Qc rfl fun k _=>by rw[h9 i k,h9 k j]
    have he:∀ i j:W,zg 1 (zd (O A.n)*zd (O A.n)) (t i) (t j)=(g 1*g 1) i j:=fun i j=>by
      rw[show zg (1:Ja (O 3->O A.n) (O 3->O A.n) J) (zd (O A.n)*zd (O A.n))=zg 1 (zd (O A.n))*zg 1 (zd (O A.n)) by rw[qz,Ut],
        JC,JC,<- t.sum_comp]
      exact Qc rfl fun k _=>by rw[ha i k,ha k j]
    have hl:∀ i j:W,zg (z6 (zd (O A.n)) r) 1 (t i) (t j)=z6 (g 0) r i j:=fun i j=>by
      fin_cases r <;> (dsimp only[z6];simp only[zg,JG,JH,JJ,QL];rw[<- hk i j,<- h9 i j,<- hd i j];simp only[zg,JG];ring)
    have hm:∀ i j:W,zg 1 (z6 (zd (O A.n)) r) (t i) (t j)=z6 (g 1) r i j:=fun i j=>by
      fin_cases r <;> (dsimp only[z6];simp only[zg,JG,JH,JJ,QL];rw[<- hk i j,<- ha i j,<- he i j];simp only[zg,JG];ring)
    have ht:∀ i j:W,zg (z1 (α:=O 3) (A.P x)) (z1 (α:=O 3) (A.P x)) (t i) (t j)=m x i j:=fun i j=>by change(∏ c:O 3,A.P x (i (0,c)) (j (0,c)))*(∏ c:O 3,A.P x (i (1,c)) (j (1,c)))=∏ p:O 2×O 3,A.P x (i p) (j p);rw[Vo,UZ]
    have hn:zg (z6 (zd (O A.n)) r*z1 (A.P x)) (z6 (zd (O A.n)) r*z1 (A.P x)) (t i) (t j)=R r r x i j:=by
      let I3:Ja (O 3->O A.n) (O 3->O A.n) J:=1;let Q3:Ja (O 3->O A.n) (O 3->O A.n) J:=z6 (zd (O A.n)) r;let T3:Ja (O 3->O A.n) (O 3->O A.n) J:=z1 (α:=O 3) (A.P x);rw[show zg (Q3*T3) (Q3*T3)=(zg Q3 I3*zg I3 Q3)*zg T3 T3 by rw[qz,Us,Ut,qz]];change((zg Q3 I3*zg I3 Q3)*zg T3 T3) (t i) (t j)=(z6 (g 0) r*z6 (g 1) r*m x) i j;rw[JC,JC,<- t.sum_comp];refine Qc rfl fun k _=>?_
      rw[JC,JC,<- t.sum_comp,ht k j];congr 1;exact Qc rfl fun l _=>by rw[hl i l,hm l k]
    rw[<- hn];simp[zg,z1,qv,UZ,t,eP,u]
  have h4:∀ x i j,(zk (O 3->O A.n)*z1 (α:=O 2) (z6 (zd (O A.n)) r*z1 (α:=O 3) (A.P x))) (u i) (u j)=(U*R r r x) i j:=fun x i j=>by
    rw[JC,JC,<- u.sum_comp];exact Qc rfl fun k _=>by rw[hH i k,hj x k j]
  dsimp only[qX,yA];refine congrArg₂ (·-·) (K.k9 u _ _ _ _ fun x i j=>?_) (K.k9 u _ _ _ _ fun x i j=>?_)
  . change(z4 (zk (O 3->O A.n)) 0*z1 (α:=O 2) (z6 (zd (O A.n)) r*z1 (α:=O 3) (A.P x))) (u i) (u j)=(z4 U 0*R r r x) i j;dsimp only[z4];simp only[JD,UH,Ut,JH,JJ,QL,hj,h4]
  . change(z4 (zk (O 3->O A.n)) 1*z1 (α:=O 2) (z6 (zd (O A.n)) r*z1 (α:=O 3) (A.P x))) (u i) (u j)=(z4 U 1*R r r x) i j;dsimp only[z4];simp only[JD,UI,Ut,JH,JK,QL,hj,h4]
 have hc:=xQ (g 0) (g 1) h3;rw[<- h8] at hc
 have h6:∀ r s:O 3,r≠s ->
    let M:C(X,Ja W W J):=⟨fun x=>R r s x+R s r x,(R r s).continuous.add (R s r).continuous⟩
    (∀ x,M x*M x=M x)/\(∀ x,U*M x=M x*U)/\(∀ hM h4,yA U D M hM h4=0):=fun r s hb=>by
  dsimp only;have hM:∀ x,(R r s x+R s r x)*(R r s x+R s r x)=R r s x+R s r x:=fun x=>by rw[UH,UG,UG,z,z,w,Ue (fun h=>hb h.1),w,Ue (fun h=>hb.symm h.1),Uu,Uv]
  have h4:∀ x,U*(R r s x+R s r x)=(R r s x+R s r x)*U:=fun x=>by rw[UG,UH,S r s x,S s r x,UA]
  refine ⟨hM,h4,fun hI hB=>xv U D (R r s) (z r s) (fun x=>?_) _ hI hB
    (fun x=>by change R r s x+R s r x=R r s x+U*R r s x*U;rw[S r s x,JB,D,Us])⟩
  calc
    R r s x*U*R r s x=(R r s x*R s r x)*U:=by rw[JB,S r s x,JB]
    _ = 0:=by rw[w,Ue (fun h=>hb h.1),JU]
 have h7:∀(k d r s:O 3),r≠s->d≠r->d≠s->(∀ x,ki A k x=R d d x+(R r s x+R s r x)) ->
    yA (U6 A.n) (xA A.n) (ki A k) (jN A k) (kF A k)=yA U D (R d d) (z d d) (S d d):=fun k d r s hb hv hw ho=>by
  rcases h6 r s hb with ⟨hM,h4,hJ⟩;let M:C(X,Ja W W J):=⟨fun x=>R r s x+R s r x,(R r s).continuous.add (R s r).continuous⟩
  have h1:yA (U6 A.n) (xA A.n) (ki A k) (jN A k) (kF A k)=yA U D ⟨fun x=>R d d x+M x,(R d d).continuous.add M.continuous⟩
        (fun x=>by change(R d d x+(R r s x+R s r x))*(R d d x+(R r s x+R s r x))=R d d x+(R r s x+R s r x);rw[<- ho x];exact jN A k x)
        (fun x=>by change U*(R d d x+(R r s x+R s r x))=(R d d x+(R r s x+R s r x))*U;rw[<- ho x];exact kF A k x):=
    ju U D (ki A k) _ _ _ _ _ ho
  rw[h1,xe U D (R d d) M (z d d) hM
      (fun x=>by change R d d x*(R r s x+R s r x)=0;rw[UG,w,Ue (fun h=>hv h.1),w,Ue (fun h=>hw h.1),Uu])
      (fun x=>by change(R r s x+R s r x)*R d d x=0;rw[UH,w,Ue (fun h=>hv.symm h.1),w,Ue (fun h=>hw.symm h.1),Uu])
      (S d d) h4,hJ hM h4,Uu]
 have hz:=h7 0 0 1 2 (by decide) (by decide) (by decide) (fun x=>by change z6 V 0*m x=R 0 0 x+(R 1 2 x+R 2 1 x);rw[hc.1,UH,UH,Uz];rfl);have hA:=h7 1 2 0 1 (by decide) (by decide) (by decide) (fun x=>by change z6 V 1*m x=R 2 2 x+(R 0 1 x+R 1 0 x);rw[hc.2,UH,UH,UA];rfl);rw[v9];dsimp only[zZ,qY,yB];rw[QN,hz,hA,Q 0,Q 2,<- vk A.P A.idem];rfl
lemma z0g (A:Id X):wz (wi (K.e A))=yB (V6 A.n) (jl A.n) (kj A 0) (jO A 0) (kG A 0)-yB (V6 A.n) (jl A.n) (kj A 1) (jO A 1) (kG A 1):=by
 let α:=O 2×O 3;let D:=α->O A.n;let q:=ya A;have hF:∀ x,q x*q x=q x:=xz A;let U:=U6 A.n;let V:=V6 A.n
 let d:O 3->Ja D D J:=fun b=>qd (qa (ι:=O A.n) (πUcol6 b))
 have hK:U*U=1:=xA A.n;have y:V*V*V=1:=jl A.n;have hO:U*V=V*U:=jw A.n
 have h4:∀ b:O 3,d b*d b=1:=fun b=>by
  dsimp only[d];rw[zP,zF,
    show(πUcol6 b).trans (πUcol6 b)=Jf α by ext⟨r,c⟩ <;> (fin_cases b <;> fin_cases r <;> fin_cases c <;> decide),
    wh,wJ]
 have hd:∀ b₁ b₂:O 3,d b₁*d b₂=d b₂*d b₁:=fun b₁ b₂=>by
  dsimp only[d];rw[zP,zP,zF,zF,
    show(πUcol6 b₂).trans (πUcol6 b₁)=(πUcol6 b₁).trans (πUcol6 b₂) by ext⟨r,c⟩ <;> (fin_cases b₁ <;> fin_cases b₂ <;> fin_cases r <;> fin_cases c <;> decide)]
 have he:U=d 0*d 1*d 2:=by
  dsimp only[U,U6,d];rw[zP,zP,zF,zF,
    show(πUcol6 2).trans ((πUcol6 1).trans (πUcol6 0))=πU6 by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have hw:V*d 0=d 1*V:=by
  dsimp only[V,V6,d];rw[zP,zP,zF,zF,
    show(πUcol6 0).trans πV6=πV6.trans (πUcol6 1) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have hx:V*d 1=d 2*V:=by
  dsimp only[V,V6,d];rw[zP,zP,zF,zF,
    show(πUcol6 1).trans πV6=πV6.trans (πUcol6 2) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 have hy:V*d 2=d 0*V:=by
  dsimp only[V,V6,d];rw[zP,zP,zF,zF,
    show(πUcol6 2).trans πV6=πV6.trans (πUcol6 0) by ext⟨r,c⟩ <;> (fin_cases r <;> fin_cases c <;> decide)]
 let S:O 2->O 2->O 2->C(X,Ja D D J):=fun a b c=>⟨fun x=>z4 (d 0) a*z4 (d 1) b*z4 (d 2) c*q x,z8 Jh q.continuous⟩
 have s:∀(i j:O 3) (a b:O 2),z4 (d i) a*z4 (d j) b=z4 (d j) b*z4 (d i) a:=fun i j a b=>q7 _ _ _ (q7 _ _ _ (hd j i) b).symm a
 have W:∀ E b₁ v u b₂ w x,S E b₁ v x*S u b₂ w x=if (E=u/\b₁=b₂/\v=w) then S E b₁ v x else 0:=fun E b₁ v u b₂ w x=>by
  change z4 (d 0) E*z4 (d 1) b₁*z4 (d 2) v*q x*(z4 (d 0) u*z4 (d 1) b₂*z4 (d 2) w*q x)=_;have hG:q x*z4 (d 0) u=z4 (d 0) u*q x:=(q7 _ _ (q x) (wY A (πUcol6 0) x) u).symm;have hm:q x*z4 (d 1) b₂=z4 (d 1) b₂*q x:=(q7 _ _ (q x) (wY A (πUcol6 1) x) b₂).symm;have hn:q x*z4 (d 2) w=z4 (d 2) w*q x:=(q7 _ _ (q x) (wY A (πUcol6 2) x) w).symm
  have ho:z4 (d 0) E*z4 (d 1) b₁*z4 (d 2) v*q x*(z4 (d 0) u*z4 (d 1) b₂*z4 (d 2) w*q x)=
      (z4 (d 0) E*z4 (d 0) u)*(z4 (d 1) b₁*z4 (d 1) b₂)*(z4 (d 2) v*z4 (d 2) w)*(q x*q x):=by
    calc
      _ = z4 (d 0) E*z4 (d 1) b₁*z4 (d 2) v*(q x*z4 (d 0) u)*z4 (d 1) b₂*z4 (d 2) w*q x:=by simp[JB]
      _ = z4 (d 0) E*z4 (d 1) b₁*(z4 (d 2) v*z4 (d 0) u)*(q x*z4 (d 1) b₂)*z4 (d 2) w*q x:=by rw[hG];simp[JB]
      _ = z4 (d 0) E*(z4 (d 1) b₁*z4 (d 0) u)*(z4 (d 2) v*z4 (d 1) b₂)*(q x*z4 (d 2) w)*q x:=by rw[s 2 0 v u,hm];simp[JB]
      _ = _:=by rw[s 1 0 b₁ u,s 2 1 v b₂,hn];simp[JB]
  rw[ho,qT _ (h4 0) E u,qT _ (h4 1) b₁ b₂,qT _ (h4 2) v w,hF x]
  by_cases ha:E=u <;> by_cases hb:b₁=b₂ <;> by_cases hc:v=w <;> simp[ha,hb,hc,S]
 have R:∀ a b c x,S a b c x*S a b c x=S a b c x:=fun a b c x=>by rw[W,Ud ⟨rfl,rfl,rfl⟩]
 have z:∀ a b c x,V*S a b c x=S c a b x*V:=fun a b c x=>by
  change V*(z4 (d 0) a*z4 (d 1) b*z4 (d 2) c*q x)=(z4 (d 0) c*z4 (d 1) a*z4 (d 2) b*q x)*V
  calc
    _ = (V*z4 (d 0) a)*z4 (d 1) b*z4 (d 2) c*q x:=by simp[JB]
    _ = z4 (d 1) a*(V*z4 (d 1) b)*z4 (d 2) c*q x:=by rw[(q7 _ _ V hw.symm a).symm];simp[JB]
    _ = z4 (d 1) a*z4 (d 2) b*(V*z4 (d 2) c)*q x:=by rw[(q7 _ _ V hx.symm b).symm];simp[JB]
    _ = (z4 (d 1) a*z4 (d 2) b*z4 (d 0) c)*(V*q x):=by rw[(q7 _ _ V hy.symm c).symm];simp[JB]
    _ = _:=by rw[JB (z4 (d 1) a),s 2 0 b c,<- JB (z4 (d 1) a),s 1 0 a c,z0B A x];simp[JB];rfl
 have Q:∀ a:O 2,yB V y (S a a a) (R a a a) (z a a a)=wz (K.L ⟨fun x=>z4 (zk (O A.n)) a*z1 (A.P x),
      z8 Jh (zw A.P.continuous)⟩
      (fun x=>(jT (A.P x) (A.idem x) a a).trans (Ud rfl))):=fun a=>by
  rw[z0D];let t:D≃ (O 3->(O 2->O A.n)):=⟨fun f c r=>f (r,c),fun g p=>g p.2 p.1,fun f=>by ext⟨r,c⟩;rfl,fun g=>by ext c r;rfl⟩;have hp:∀ i j:D,zd (O 2->O A.n) (t i) (t j)=V i j:=fun i j=>by simp only[zd,V,V6,qd,JG,qa,coe_fn_mk,t,πV6];exact if_congr ⟨fun h=>funext fun⟨r,c⟩=>QU (QU h c) r,fun h=>funext fun c=>funext fun r=>QU h (r,c)⟩ rfl rfl
  have hz:∀ i j:D,(zd (O 2->O A.n)*zd (O 2->O A.n)) (t i) (t j)=(V*V) i j:=fun i j=>by
    rw[JC,JC,<- t.sum_comp];exact Qc rfl fun k _=>by rw[hp i k,hp k j]
  have hk:∀ x (i j:D),z1 (α:=O 3) (z4 (zk (O A.n)) a*z1 (A.P x)) (t i) (t j)=S a a a x i j:=fun x i j=>by
    let M2:Ja (O 2->O A.n) (O 2->O A.n) J:=z4 (zk (O A.n)) a*z1 (A.P x)
    let eP:(O 3->(O 2->O A.n))≃ (((O 2->O A.n)×(O 2->O A.n))×(O 2->O A.n)):=
      ⟨fun f=>((f 0,f 1),f 2),fun p c=>match c with | 0=>p.1.1 | 1=>p.1.2 | 2=>p.2,fun f=>by ext c;fin_cases c <;> rfl,fun⟨⟨_,_⟩,_⟩=>rfl⟩
    let H:=t.trans eP;have hB:∀ i j:D,zg (zg (1:Ja (O 2->O A.n) (O 2->O A.n) J) 1) 1 (H i) (H j)=(1:Ja D D J) i j:=fun i j=>by simp only[zg,JG,JF,xh,<- VG,H.apply_eq_iff_eq]
    have hH:∀(b:O 3) (i j:D),
        (match b with
         | 0=>zg (zg (zk (O A.n)) 1) 1
         | 1=>zg (zg 1 (zk (O A.n))) 1
         | 2=>zg (zg 1 1) (zk (O A.n))) (H i) (H j)=d b i j:=fun b i j=>by
      fin_cases b <;>
      . dsimp only[zg,zk,d,qd,of_apply,Matrix.one_apply,qa,coe_fn_mk,H,trans_apply,t,eP,πUcol6]
        exact kX ⟨fun⟨⟨h0,h1⟩,h2⟩=>funext fun⟨r,c⟩=>by fin_cases c;exact QU h0 r;exact QU h1 r;exact QU h2 r,
          fun h=>⟨⟨funext fun r=>by simpa using QU h (r,0),funext fun r=>by simpa using QU h (r,1)⟩,funext fun r=>by simpa using QU h (r,2)⟩⟩
    have hf:∀(b:O 3) (i j:D),
        (match b with
         | 0=>zg (zg (z4 (zk (O A.n)) a) 1) 1
         | 1=>zg (zg 1 (z4 (zk (O A.n)) a)) 1
         | 2=>zg (zg 1 1) (z4 (zk (O A.n)) a)) (H i) (H j)=z4 (d b) a i j:=fun b i j=>by
      have hb:=hH b i j;fin_cases b <;> fin_cases a <;>
      . dsimp only[z4] at hb ⊢;simp only[zg,JG,JH,JJ,JK,QL];rw[<- hB i j,<- hb];simp only[zg,JG];ring
    have hv:∀ i j:D,zg (zg (z1 (α:=O 2) (A.P x)) (z1 (α:=O 2) (A.P x))) (z1 (α:=O 2) (A.P x)) (H i) (H j)=q x i j:=fun i j=>by change((∏ r:O 2,A.P x (i (r,0)) (j (r,0)))*(∏ r:O 2,A.P x (i (r,1)) (j (r,1))))*(∏ r:O 2,A.P x (i (r,2)) (j (r,2)))=∏ p:O 2×O 3,A.P x (i p) (j p);rw[Vo];simp only[UZ,V1];ring
    have hq:zg (zg M2 M2) M2 (H i) (H j)=S a a a x i j:=by
      let I2:Ja (O 2->O A.n) (O 2->O A.n) J:=1;let Q2:Ja (O 2->O A.n) (O 2->O A.n) J:=z4 (zk (O A.n)) a;let T2:Ja (O 2->O A.n) (O 2->O A.n) J:=z1 (α:=O 2) (A.P x)
      rw[show zg (zg M2 M2) M2=((zg (zg Q2 I2) I2*zg (zg I2 Q2) I2)*zg (zg I2 I2) Q2) *
            zg (zg T2 T2) T2 by simp only[qz,Us,Ut,M2,Q2,I2,T2]]
      change(((zg (zg Q2 I2) I2*zg (zg I2 Q2) I2)*zg (zg I2 I2) Q2)*zg (zg T2 T2) T2) (H i) (H j)=(z4 (d 0) a*z4 (d 1) a*z4 (d 2) a*q x) i j;rw[JC,JC,<- H.sum_comp];refine Qc rfl fun k _=>?_
      rw[JC,JC,<- H.sum_comp,hv k j];congr 1;refine Qc rfl fun l _=>?_
      rw[JC,JC,<- H.sum_comp];exact congrArg₂ (·*·) (Qc rfl fun m _=>congrArg₂ (·*·) (hf 0 i m) (hf 1 m l)) (hf 2 l k)
    rw[<- hq];simp[zg,z1,qv,V1,H,eP,t,M2,Uy]
  have h5:∀ x i j,(zd (O 2->O A.n)*z1 (α:=O 3) (z4 (zk (O A.n)) a*z1 (α:=O 2) (A.P x))) (t i) (t j)=(V*S a a a x) i j:=fun x i j=>by
    rw[JC,JC,<- t.sum_comp];exact Qc rfl fun k _=>by rw[hp i k,hk x k j]
  have hr:∀ x i j,((zd (O 2->O A.n)*zd (O 2->O A.n))*z1 (α:=O 3) (z4 (zk (O A.n)) a*z1 (α:=O 2) (A.P x))) (t i) (t j)=((V*V)*S a a a x) i j:=fun x i j=>by
    rw[JC,JC,<- t.sum_comp];exact Qc rfl fun k _=>by rw[hz i k,hk x k j]
  dsimp only[qY,yB];refine congrArg₂ (·-·) (K.k9 t _ _ _ _ fun x i j=>?_) (K.k9 t _ _ _ _ fun x i j=>?_)
  . change(z6 (zd (O 2->O A.n)) 0*z1 (α:=O 3) (z4 (zk (O A.n)) a*z1 (α:=O 2) (A.P x))) (t i) (t j)=(z6 V 0*S a a a x) i j;dsimp only[z6];simp only[JD,UH,Ut,JH,JJ,QL,hk,h5,hr]
  . change(z6 (zd (O 2->O A.n)) 1*z1 (α:=O 3) (z4 (zk (O A.n)) a*z1 (α:=O 2) (A.P x))) (t i) (t j)=(z6 V 1*S a a a x) i j;dsimp only[z6];simp only[JD,UH,Ut,JH,JJ,QL,hk,h5,hr]
 have hj:=kN (d 0) (d 1) (d 2);rw[<- he] at hj
 have h7:∀ a b:O 2,a≠b ->
    let M:C(X,Ja D D J):=⟨fun x=>S a b b x+S b a b x+S b b a x,((S a b b).continuous.add (S b a b).continuous).add (S b b a).continuous⟩
    (∀ x,M x*M x=M x)/\(∀ x,V*M x=M x*V)/\(∀ hM h5,yB V y M hM h5=0):=fun a b h8=>by
  dsimp only;have hs:V*(V*V)=1:=by rw[<- JB,y]
  have hM:∀ x,(S a b b x+S b a b x+S b b a x)*(S a b b x+S b a b x+S b b a x)=S a b b x+S b a b x+S b b a x:=fun x=>by simp only[UH,UG,R,W,h8,h8.symm,V5,and_false,UO,Uu,Uv]
  have h5:∀ x,V*(S a b b x+S b a b x+S b b a x)=(S a b b x+S b a b x+S b b a x)*V:=fun x=>by rw[UG,UG,UH,UH,z a b b x,z b a b x,z b b a x];abel
  have hm:∀ x,V*S a b b x*(V*V)=S b a b x:=fun x=>by rw[z a b b x,JB,hs,Us]
  have hn:∀ x,(V*V)*S a b b x*V=S b b a x:=fun x=>by
    calc
      _ = V*(V*S a b b x)*V:=by simp[JB]
      _ = (V*S b a b x)*(V*V):=by rw[z a b b x];simp[JB]
      _ = S b b a x:=by rw[z b a b x,JB,hs,Us]
  refine ⟨hM,h5,fun hI hE=>xw V y (S a b b) (R a b b) (fun x=>?_) (fun x=>?_) _ hI hE
    (fun x=>by change S a b b x+S b a b x+S b b a x=_;rw[hm x,hn x])⟩
  . calc
      S a b b x*V*S a b b x=(S a b b x*S b a b x)*V:=by rw[JB,z a b b x,JB]
      _ = 0:=by rw[W,Ue (fun h=>h8 h.1),JU]
  . calc
      S a b b x*(V*V)*S a b b x=(S a b b x*S b b a x)*(V*V):=by
          rw[JB,JB,z a b b x,<- JB V,z b a b x];simp[JB]
      _ = 0:=by rw[W,Ue (fun h=>h8 h.1),JU]
 have h9:∀(a b:O 2),a≠b->(∀ x,kj A a x=S a a a x+(S a b b x+S b a b x+S b b a x)) ->
    yB (V6 A.n) (jl A.n) (kj A a) (jO A a) (kG A a)=yB V y (S a a a) (R a a a) (z a a a):=fun a b h8 ht=>by
  rcases h7 a b h8 with ⟨hM,h5,hJ⟩;let M:C(X,Ja D D J):=⟨fun x=>S a b b x+S b a b x+S b b a x,((S a b b).continuous.add (S b a b).continuous).add (S b b a).continuous⟩
  have h1:yB (V6 A.n) (jl A.n) (kj A a) (jO A a) (kG A a)=yB V y ⟨fun x=>S a a a x+M x,(S a a a).continuous.add M.continuous⟩
        (fun x=>by change(S a a a x+(S a b b x+S b a b x+S b b a x))*(S a a a x+(S a b b x+S b a b x+S b b a x))=S a a a x+(S a b b x+S b a b x+S b b a x);rw[<- ht x];exact jO A a x)
        (fun x=>by change V*(S a a a x+(S a b b x+S b a b x+S b b a x))=(S a a a x+(S a b b x+S b a b x+S b b a x))*V;rw[<- ht x];exact kG A a x):=
    jv V y (kj A a) _ _ _ _ _ ht
  rw[h1,js V y (S a a a) M (R a a a) hM
      (fun x=>by change S a a a x*(S a b b x+S b a b x+S b b a x)=0;simp only[UG,W,h8,V5,and_false,UO,Uu])
      (fun x=>by change(S a b b x+S b a b x+S b b a x)*S a a a x=0;simp only[UH,W,h8.symm,V5,and_false,UO,Uu])
      (z a a a) h5,hJ hM h5,Uu]
 have hC:=h9 0 1 (by decide) (fun x=>by change z4 U 0*q x=S 0 0 0 x+(S 0 1 1 x+S 1 0 1 x+S 1 1 0 x);rw[hj.1,UH,UH,UH,Uz,Uz];change S 0 0 0 x+(S 0 1 1 x+(S 1 0 1 x+S 1 1 0 x))=_;rw[<- Uz (S 0 1 1 x)]);have hD:=h9 1 0 (by decide) (fun x=>by change z4 U 1*q x=S 1 1 1 x+(S 1 0 0 x+S 0 1 0 x+S 0 0 1 x);rw[hj.2,UH,UH,UH,Uz,Uz];change S 1 1 1 x+(S 1 0 0 x+(S 0 1 0 x+S 0 0 1 x))=_;rw[<- Uz (S 1 0 0 x)]);rw[wn];dsimp only[zY,qX,yA];rw[QN,hC,hD,Q 0,Q 1];rfl
lemma xk (A:Id X):wi (wz (K.e A))=wz (wi (K.e A)):=by
 let U:=U6 A.n;let V:=V6 A.n;have j:U*U=1:=xA A.n;have g:V*V*V=1:=jl A.n;have p:U*V=V*U:=jw A.n;let q:=ya A;let b:=ki A;let c:=kj A;have d:=jN A;have h:=kF A;have f:=jO A;have i:=kG A;have k:=z0f A;have m:=z0g A
 have a:∀(r:O 2) (s:O 3),K.L ⟨fun x=>z4 U r*b s x,z8 Jh (b s).continuous⟩
    (fun x=>by
     change z4 U r*b s x*(z4 U r*b s x)=z4 U r*b s x
     calc
      _ = (z4 U r*z4 U r)*(b s x*b s x):=by
         rw[JB,<- JB (b s x),<- q7 U U (b s x) (h s x) r];simp[JB]
      _ = _:=by rw[qT U j r r,Ud rfl,d s x])=
   K.L ⟨fun x=>z6 V s*c r x,z8 Jh (c r).continuous⟩
    (fun x=>by
     change z6 V s*c r x*(z6 V s*c r x)=z6 V s*c r x
     calc
      _ = (z6 V s*z6 V s)*(c r x*c r x):=by
         rw[JB,<- JB (c r x),<- qj V V (c r x) (i r x) s];simp[JB]
      _ = _:=by rw[y5 V g s s,Ud rfl,f r x]):=by
  intro r s;refine K.ka _ _ _ _ (fun x=>?_);change z4 U r*(z6 V s*q x)=z6 V s*(z4 U r*q x);have t:z4 U r*z6 V s=z6 V s*z4 U r:=q7 U U (z6 V s) (qj V V U p.symm s).symm r;rw[<- JB,t,JB]
 rw[k,m];dsimp only[yA,yB];rw[a 0 0,a 1 0,a 0 1,a 1 1];ring
lemma z05 (u:K X):wi (wz u)=wz (wi u):=by rcases K.kb u with ⟨A,B,rfl⟩;rw[K.ko,QM,map_neg,QM,map_neg,QM,map_neg,QM,map_neg,xk A,xk B]
lemma z0w (a:X) (u:K X):K.k1 a (wi u)=K.k1 a u:=by let c:C(Unit,X):=const Unit a;have b:K.l c (wi u)=wi (K.l c u):=(xg c u).symm;have d:K.l c u=((K.k1 a u:ℤ):K Unit):=(by apply K.k4.injective;rw[UX];rfl);have f:wi (((K.k1 a u:ℤ):K Unit))=((K.k1 a u:ℤ):K Unit):=UX wi _;change K.k4 (K.l c (wi u))=K.k1 a u;rw[b,d,f,UX,Int.cast_id]
lemma z0x (a:X) (u:K X):K.k1 a (wz u)=K.k1 a u:=by let c:C(Unit,X):=const Unit a;have b:K.l c (wz u)=wz (K.l c u):=(xj c u).symm;have d:K.l c u=((K.k1 a u:ℤ):K Unit):=(by apply K.k4.injective;rw[UX];rfl);have f:wz (((K.k1 a u:ℤ):K Unit))=((K.k1 a u:ℤ):K Unit):=UX wz _;change K.k4 (K.l c (wz u))=K.k1 a u;rw[b,d,f,UX,Int.cast_id]
def yx (a:X):K.N X a →+ K.N X a where
 toFun u:=⟨wi u.1,by rw[K.k0,z0w];exact K.k0.mp u.2⟩
 map_zero':=Q6 (QP wi)
 map_add' u v:=Q6 (QM wi u.1 v.1)
def yG (a:X):K.N X a →+ K.N X a where
 toFun u:=⟨wz u.1,by rw[K.k0,z0x];exact K.k0.mp u.2⟩
 map_zero':=Q6 (QP wz)
 map_add' u v:=Q6 (QM wz u.1 v.1)
lemma vR {b:Y} {a:X}(f:C(Y,X)) (c:f b=a) (u:K.N X a):yx b (K.k5 f c u)=K.k5 f c (yx a u):=Q6 (xg f u.1)
lemma vS {b:Y} {a:X}(f:C(Y,X)) (c:f b=a) (u:K.N X a):yG b (K.k5 f c u)=K.k5 f c (yG a u):=Q6 (xj f u.1)
lemma kO {Z:Type}[J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(u:K.N Y b) (v:K.N Z a):yx (zo b a) (zq u v)=zq (yx b u) (yx a v):=by apply qg b a;apply Q6;change K.l (zm b a) (wi (zq u v).1)=K.l (zm b a) (zq (yx b u) (yx a v)).1;rw[<- xg,zO,zO,QO,xg,xg];rfl
lemma kP {Z:Type}[J5 Z][J6 Y][J7 Y][J6 Z][J7 Z] {b:Y} {a:Z}(u:K.N Y b) (v:K.N Z a):yG (zo b a) (zq u v)=zq (yG b u) (yG a v):=by apply qg b a;apply Q6;change K.l (zm b a) (wz (zq u v).1)=K.l (zm b a) (zq (yG b u) (yG a v)).1;rw[<- xj,zO,zO,QO,xj,xj];rfl
end
section
open scoped Matrix unitInterval
abbrev S1:Type:=sphere (0:J) 1
def yz:S1:=⟨1,by simp⟩
def z5 (a:J1):S1:=
 ⟨exp ((a:J)*Jb),by
  rw[Qy,QA,Complex.norm_exp_ofReal_mul_I]⟩
lemma zr:Continuous z5:=(Js.comp ((Jr).mul Jh)).subtype_mk _
lemma yr (z:S1):‖(z:J)‖=1:=by have h:=z.2;simp only[Qy,QA] at h;exact h
lemma q0 (z:S1):(z:J)≠0:=by intro h;have:=yr z;rw[h,QD] at this;exact V8 this
lemma z0y (z:S1):(z:J)*starRingEnd J (z:J)=1:=by
 have a:Complex.normSq (z:J)=1:=by rw[Y7,yr z];norm_num
 rw[Complex.mul_conj,a,Qw]
lemma xR (z:S1):(z:J)⁻¹=starRingEnd J (z:J):=by
 have h:=z0y z
 calc
  (z:J)⁻¹=(z:J)⁻¹*((z:J)*starRingEnd J (z:J)):=by rw[h,Us]
  _ = ((z:J)⁻¹*(z:J))*starRingEnd J (z:J):=(Uy _ _ _).symm
  _ = starRingEnd J (z:J):=by rw[Ul (q0 z),Ut]
lemma zn:Continuous (fun z:S1=>(z:J)):=Ji
lemma qO:Continuous (fun z:S1=>(z:J)⁻¹):=by
 have a:(fun z:S1=>(z:J)⁻¹)=fun z:S1=>starRingEnd J (z:J):=
  funext xR
 rw[a];exact Complex.continuous_conj.comp zn
lemma vT:(0:J0)≠1:=fun h=>V8 (QT Subtype.val h)
def kQ:Setoid (J0×S1) where
 r p q:=p=q\/(p.1=0/\q.1=0)\/(p.1=1/\q.1=1)
 iseqv:=⟨fun _=>QW rfl,
  fun h=>by rcases h with rfl | ⟨b,a⟩ | ⟨b,a⟩;exact QW rfl;exact QX (QW ⟨a,b⟩);exact QX (QX ⟨a,b⟩),
  fun b a=>by
   rcases b with rfl | ⟨c,d⟩ | ⟨c,d⟩
   . exact a
   . rcases a with rfl | ⟨f,g⟩ | ⟨f,g⟩
     . exact QX (QW ⟨c,d⟩)
     . exact QX (QW ⟨c,g⟩)
     . exact absurd (d.symm.trans f) vT
   . rcases a with rfl | ⟨f,g⟩ | ⟨f,g⟩
     . exact QX (QX ⟨c,d⟩)
     . exact absurd (d.symm.trans f) vT.symm
     . exact QX (QX ⟨c,g⟩)⟩
def S2:Type:=Quotient kQ
instance:J5 S2:=instTopologicalSpaceQuotient
instance:J6 S2:=Quotient.compactSpace
def q6:C(J0×S1,S2):=⟨Quotient.mk kQ,Jq⟩
lemma zV (q:S2):∃ t z,q=q6 (t,z):=by rcases Q9 q with ⟨⟨t,z⟩,rfl⟩;exact ⟨t,z,rfl⟩
def q3:S2:=q6 (0,yz)
def z06:S2:=q6 (1,yz)
lemma z08 (z:S1):q6 (0,z)=q3:=Qa (QX (QW ⟨rfl,rfl⟩))
lemma z0s (z:S1):q6 (1,z)=z06:=Qa (QX (QX ⟨rfl,rfl⟩))
lemma jX:Topology.IsQuotientMap q6:=⟨⟨rfl⟩,Quotient.mk_surjective⟩
lemma wD (p q:J0×S1):q6 p=q6 q ↔ p=q\/(p.1=0/\q.1=0)\/(p.1=1/\q.1=1):=Quotient.eq (r:=kQ)
instance:J7 S2:=by
 classical
 refine ⟨fun k f hF=>?_⟩;let x:Set (J0×S1):={p | p.1=0};let y:Set (J0×S1):={p | p.1=1};have hg:Jc x:=isClosed_singleton.preimage Jj;have hh:Jc y:=isClosed_singleton.preimage Jj;let i (q:S2):Set (J0×S1):=q6 ⁻¹' {q}
 have b:∀ q:S2,Jc (i q):=fun q=>by
   rcases zV q with ⟨t,z,rfl⟩;let p:J0×S1:=(t,z)
   by_cases h0:p.1=0
   . have:i (q6 p)=x:=by
       ext r;simp only[i,Set.mem_preimage,Yc,wD,x,Vp];constructor
       . rintro (rfl | ⟨hr,_⟩ | ⟨_,a⟩);exact h0;exact hr;exact absurd (h0.symm.trans a) vT
       . intro hr;exact QX (QW ⟨hr,h0⟩)
     rw[this];exact hg
   . by_cases h1:p.1=1
     . have:i (q6 p)=y:=by
         ext r;simp only[i,Set.mem_preimage,Yc,wD,y,Vp];constructor
         . rintro (rfl | ⟨_,d⟩ | ⟨hr,_⟩);exact h1;exact absurd (h1.symm.trans d) vT.symm;exact hr
         . intro hr;exact QX (QX ⟨hr,h1⟩)
       rw[this];exact hh
     . have:i (q6 p)={p}:=by
         ext r;simp only[i,Set.mem_preimage,Yc,wD];constructor
         . rintro (rfl | ⟨_,d⟩ | ⟨_,a⟩);rfl;exact absurd d h0;exact absurd a h1
         . rintro rfl;exact QW rfl
       rw[this];exact isClosed_singleton
 have hv:Disjoint (i k) (i f):=by rw[VT];intro p a D;exact hF (a.symm.trans D)
 have hi:∀ U:Set (J0×S1),IsOpen U ->
     (x ⊆ U\/Disjoint x U)->(y ⊆ U\/Disjoint y U) ->
     IsOpen (q6 '' U)/\q6 ⁻¹' (q6 '' U)=U:=by
   intro U hU hB hC
   have hj:q6 ⁻¹' (q6 '' U)=U:=by
     ext p;simp only[Set.mem_preimage,Set.mem_image];constructor
     . rintro⟨r,hm,hD⟩
       rcases(wD r p).mp hD with rfl | ⟨h7,d⟩ | ⟨P,a⟩
       . exact hm
       . rcases hB with he | g
         . exact he d
         . exact absurd hm (VT.mp g h7)
       . rcases hC with he | g
         . exact he a
         . exact absurd hm (VT.mp g P)
     . intro hp;exact ⟨p,hp,rfl⟩
   refine ⟨?_,hj⟩;rw[<- jX.isOpen_preimage,hj];exact hU
 let E:Set (J0×S1):=i k;let j:Set (J0×S1):=i f;let hx:Set (J0×S1):=E;let hk:Set (J0×S1):=j ∪ (if Disjoint E x then x else ∅) ∪ (if Disjoint E y then y else ∅)
 have H:Jc hk:=by
   refine((b f).union ?_).union ?_
   . split_ifs;exact hg;exact isClosed_empty
   . split_ifs;exact hh;exact isClosed_empty
 have h8:Disjoint hx hk:=by
   refine Disjoint.union_right (Disjoint.union_right hv ?_) ?_
   . split_ifs with h;exact h;exact Set.disjoint_empty _
   . split_ifs with h;exact h;exact Set.disjoint_empty _
 rcases normal_separation (b k) H h8 with ⟨W,hn,ho,hq,m,n,s⟩;let h5:Set (J0×S1):=hnᶜ ∪ (if Disjoint j x then x else ∅) ∪ (if Disjoint j y then y else ∅)
 have R:Jc h5:=by
   refine(hq.isClosed_compl.union ?_).union ?_
   . split_ifs;exact hg;exact isClosed_empty
   . split_ifs;exact hh;exact isClosed_empty
 have S:Disjoint j h5:=by
   refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
   . rw[VT];intro p hy hc;exact hc (n (QW (QW hy)))
   . split_ifs with h;exact h;exact Set.disjoint_empty _
   . split_ifs with h;exact h;exact Set.disjoint_empty _
 rcases normal_separation (b f) R S with ⟨u,hL,hs,_,v,c,w⟩
 have h6:Disjoint W u:=by
   rw[VT];intro p M Q;have hc:p∈hnᶜ:=fun hz=>VT.mp s M hz
   exact VT.mp w Q (c (QW (QW hc)))
 have V:x ⊆ W\/Disjoint x W:=by
   by_cases g:Disjoint E x
   . right;rw[VT];intro p d M;exact VT.mp s M (n (QW (QX (by simp[g,d]))))
   . left;rw[Y8] at g;rcases g with ⟨p,a,d⟩;intro r h7;have P:r∈E:=(by change q6 r=k;have h9:q6 p=k:=a;rw[<- h9,wD];exact QX (QW ⟨h7,d⟩));exact m P
 have h2:y ⊆ W\/Disjoint y W:=by
   by_cases g:Disjoint E y
   . right;rw[VT];intro p a M;exact VT.mp s M (n (QX (by simp[g,a])))
   . left;rw[Y8] at g;rcases g with ⟨p,a,hf⟩;intro r P;have hl:r∈E:=(by change q6 r=k;have h9:q6 p=k:=a;rw[<- h9,wD];exact QX (QX ⟨P,hf⟩));exact m hl
 have h3:x ⊆ u\/Disjoint x u:=by
   by_cases g:Disjoint j x
   . right;rw[VT];intro p d Q;exact VT.mp w Q (c (QW (QX (by simp[g,d]))))
   . left;rw[Y8] at g;rcases g with ⟨p,D,d⟩;intro r h7;have hA:r∈j:=(by change q6 r=f;have ha:q6 p=f:=D;rw[<- ha,wD];exact QX (QW ⟨h7,d⟩));exact v hA
 have h4:y ⊆ u\/Disjoint y u:=by
   by_cases g:Disjoint j y
   . right;rw[VT];intro p a Q;exact VT.mp w Q (c (QX (by simp[g,a])))
   . left;rw[Y8] at g;rcases g with ⟨p,D,hf⟩;intro r P;have hl:r∈j:=(by change q6 r=f;have ha:q6 p=f:=D;rw[<- ha,wD];exact QX (QX ⟨P,hf⟩));exact v hl
 rcases hi W ho V h2 with ⟨hG,hI⟩;rcases hi u hs h3 h4 with ⟨hH,hw⟩;refine ⟨q6 '' W,q6 '' u,hG,hH,?_,?_,?_⟩
 . rcases zV k with ⟨t,z,rfl⟩;exact ⟨(t,z),m rfl,rfl⟩
 . rcases zV f with ⟨t,z,rfl⟩;exact ⟨(t,z),v rfl,rfl⟩
 . rw[VT];rintro q ⟨p,a,rfl⟩ hE;have D:p∈q6 ⁻¹' (q6 '' u):=hE;rw[hw] at D;exact VT.mp h6 a D
def kY {Z:Type}[J5 Z](f:C(J0×S1,Z)) (b:∀ z₁ z₂:S1,f (0,z₁)=f (0,z₂))
  (a:∀ z₁ z₂:S1,f (1,z₁)=f (1,z₂)):C(S2,Z) where
 toFun:=Quotient.lift f (fun p q h=>by
  rcases h with rfl | ⟨c,d⟩ | ⟨g,i⟩
  . rfl
  . rcases p with ⟨j,z₁⟩;rcases q with ⟨k,z₂⟩;dsimp only at c d;subst c;subst d;exact b z₁ z₂
  . rcases p with ⟨j,z₁⟩;rcases q with ⟨k,z₂⟩;dsimp only at g i;subst g;subst i
    exact a z₁ z₂)
 continuous_toFun:=jX.continuous_iff.mpr f.continuous
lemma z09 {Z:Type}[J5 Z](f:C(J0×S1,Z)) (b:∀ z₁ z₂:S1,f (0,z₁)=f (0,z₂)) (a:∀ z₁ z₂:S1,f (1,z₁)=f (1,z₂)) (p:J0×S1):kY f b a (q6 p)=f p:=rfl
lemma x1 {X:Type}[J5 X][J6 X][J7 X]:Topology.IsQuotientMap (Prod.map (id:X->X) q6):=by have a:Continuous (Prod.map (id:X->X) q6):=Jl.prodMap q6.continuous;have b:Surjective (Prod.map (id:X->X) q6):=Function.surjective_id.prodMap Quotient.mk_surjective;exact a.isClosedMap.isQuotientMap a b
def wZ {X Z:Type}[J5 X][J6 X][J7 X][J5 Z](f:C(X×(J0×S1),Z)) (d:∀ x z₁ z₂,f (x,(0,z₁))=f (x,(0,z₂)))
  (c:∀ x z₁ z₂,f (x,(1,z₁))=f (x,(1,z₂))):C(X×S2,Z) where
 toFun p:=Quotient.lift (fun q=>f (p.1,q)) (fun a b h=>by
  rcases h with rfl | ⟨g,i⟩ | ⟨j,k⟩
  . rfl
  . rcases a with ⟨m,z₁⟩;rcases b with ⟨n,z₂⟩;dsimp only at g i;subst g;subst i;exact d p.1 z₁ z₂
  . rcases a with ⟨m,z₁⟩;rcases b with ⟨n,z₂⟩;dsimp only at j k;subst j;subst k
    exact c p.1 z₁ z₂) p.2
 continuous_toFun:=x1.continuous_iff.mpr f.continuous
lemma z0T {X Z:Type}[J5 X][J6 X][J7 X][J5 Z](f:C(X×(J0×S1),Z)) (b:∀ x z₁ z₂,f (x,(0,z₁))=f (x,(0,z₂))) (a:∀ x z₁ z₂,f (x,(1,z₁))=f (x,(1,z₂))) (x:X) (p:J0×S1):wZ f b a (x,q6 p)=f (x,p):=rfl
lemma jx {Y:Type}[J5 Y][J6 Y] {N:ℕ}(P:C(Y×J0,J2 N)) (a:∀ y t,P (y,t)*P (y,t)=P (y,t)):∃ G:G2 (Y×J0) N,(∀ y,G.val (y,0)=1)/\(∀ y t,G.val (y,t)*P (y,t)*G.inv (y,t)=P (y,0)):=by
 let W:Y×J0×J0->J2 N:=fun p=>P (p.1,p.2.1)*P (p.1,p.2.2)+(1-P (p.1,p.2.1))*(1-P (p.1,p.2.2))
 have u:Continuous W:=by have j:Continuous (fun p:Y×J0×J0=>P (p.1,p.2.1)):=P.continuous.comp (Jj.prodMk (Jj.comp Jk));have Q:Continuous (fun p:Y×J0×J0=>P (p.1,p.2.2)):=P.continuous.comp (Jj.prodMk (Jk.comp Jk));exact(zb j Q).add (zb (Jh.sub j) (Jh.sub Q))
 have v:∀ y t,W (y,t,t)=1:=fun y t=>by dsimp only[W];simp only[UI,UJ,Ut,Us,a];abel
 have S:∀ y s t,W (y,s,t)*P (y,t)=P (y,s)*W (y,s,t):=fun y s t=>by dsimp only[W];have j:(1-P (y,t))*P (y,t)=0:=(by rw[UI,Ut,a,UC]);have Q:P (y,s)*(1-P (y,s))=0:=(by rw[UJ,Us,a,UC]);rw[UH,JB,a,JB,j,Uw,Uu,UG,<- JB,a,<- JB,Q,Ux,Uu]
 let ha:Set (Y×J0×J0):={p | (W p).det=0};have i:Jc ha:=Uc (qJ u) Jh;let n:Set (J0×J0):=Prod.snd '' ha;have g:IsCompact n:=i.isCompact.image Jk
 have w:∃ M:ℕ,0 < M/\∀ y (s t:J0),
    |(s:J1)-(t:J1)|<=(1:J1)/(M:J1)->(W (y,s,t)).det≠0:=by
  by_cases U:n.Nonempty
  . have H:Continuous (fun p:J0×J0=>|(p.1:J1)-(p.2:J1)|):=continuous_abs.comp ((Ji.comp Jj).sub (Ji.comp Jk))
    rcases g.exists_isMinOn U H.continuousOn with ⟨c,h3,he⟩;have hb:0 < |(c.1:J1)-(c.2:J1)|:=(by rw[abs_pos,Vw];intro hg;have h6:c.1=c.2:=Q6 hg;rcases h3 with ⟨⟨y,s,t⟩,h,h4⟩;dsimp only at h4;have hs:s=c.1:=QT Prod.fst h4;have ht:t=c.2:=QT Prod.snd h4;have R:(W (y,s,t)).det=0:=h;rw[hs,ht,h6,v,JQ] at R;exact one_ne_zero R)
    rcases exists_nat_one_div_lt hb with ⟨m,hm⟩;refine ⟨m+1,Nat.succ_pos m,fun y s t h8 h=>?_⟩;have q:(s,t)∈n:=⟨(y,s,t),h,rfl⟩;have V:|(c.1:J1)-(c.2:J1)|<=|(s:J1)-(t:J1)|:=he q
    have ho:|(s:J1)-(t:J1)| < |(c.1:J1)-(c.2:J1)|:=
      lt_of_le_of_lt h8 (by simpa[U4,U7] using hm)
    linarith
  . rw[Set.not_nonempty_iff_eq_empty] at U;refine ⟨1,Nat.one_pos,fun y s t _ h=>?_⟩;have q:(s,t)∈n:=⟨(y,s,t),h,rfl⟩;rw[U] at q;exact q
 rcases w with ⟨M,h9,hM⟩;have d:(0:J1)<(M:J1):=Nat.cast_pos.mpr h9
 let b (k:ℕ):C(J0,J0):=⟨fun t=>⟨min (t:J1) ((k:J1)/(M:J1)),
    ⟨le_min t.2.1 (div_nonneg (Yd k) d.le),le_trans (min_le_left _ _) t.2.2⟩⟩,
    Continuous.subtype_mk (Ji.min Jh)
      (fun t=>⟨le_min t.2.1 (div_nonneg (Yd k) d.le),le_trans (min_le_left _ _) t.2.2⟩)⟩
 have f:∀ k,b k 0=0:=fun k=>by apply Q6;change min (0:J1) ((k:J1)/(M:J1))=0;exact min_eq_left (div_nonneg (Yd k) d.le)
 have x:∀ t,b 0 t=0:=fun t=>by apply Q6;change min (t:J1) (((0:ℕ):J1)/(M:J1))=0;rw[U5,zero_div];exact min_eq_right t.2.1
 have z:∀ t,b M t=t:=fun t=>by apply Q6;change min (t:J1) ((M:J1)/(M:J1))=(t:J1);rw[div_self d.ne'];exact min_eq_left t.2.2
 have r:∀(k:ℕ) (t:J0),
    |(b k t:J1)-(b (k+1) t:J1)|<=1/(M:J1):=by
  intro k t;change |min (t:J1) ((k:J1)/(M:J1))-min (t:J1) (((k+1:ℕ):J1)/(M:J1))|<=1/(M:J1)
  have V:(k:J1)/(M:J1)<=((k+1:ℕ):J1)/(M:J1):=(by apply div_le_div_of_nonneg_right _ d.le;exact_mod_cast Nat.le_succ k);have hi:((k+1:ℕ):J1)/(M:J1)-(k:J1)/(M:J1)=1/(M:J1):=(by push_cast;ring);have j:min (t:J1) ((k:J1)/(M:J1))<=min (t:J1) (((k+1:ℕ):J1)/(M:J1)):=min_le_min_left (t:J1) V;rw[abs_of_nonpos (sub_nonpos.mpr j),neg_sub]
  by_cases D:(t:J1)<=(k:J1)/(M:J1)
  . rw[min_eq_left D,min_eq_left (D.trans V),UC];exact div_nonneg zero_le_one d.le
  . push Not at D;rw[min_eq_right D.le];have Q:min (t:J1) (((k+1:ℕ):J1)/(M:J1))<=((k+1:ℕ):J1)/(M:J1):=min_le_right _ _;linarith
 have hc:∀ k,∃ G:G2 (Y×J0) N,(∀ y,G.val (y,0)=1) /\
    (∀ y t,G.val (y,t)*P (y,b k t)=P (y,0)*G.val (y,t)):=by
  intro k
  induction k with
  | zero=>
    refine ⟨G2.Z2 N,fun _=>rfl,fun y t=>?_⟩;change 1*P (y,b 0 t)=P (y,0)*1;rw[x t,Ut,Us]
  | succ k ih=>
    rcases ih with ⟨Gk,hf,E⟩
    let h0:C(Y×J0,J2 N):=⟨fun p=>W (p.1,b k p.2,b (k+1) p.2),
       u.comp (Jj.prodMk (((b k).continuous.comp Jk).prodMk ((b (k+1)).continuous.comp Jk)))⟩
    have h7:∀ p:Y×J0,(h0 p).det≠0:=fun⟨y,t⟩=>hM y (b k t) (b (k+1) t) (r k t)
    let hd:G2 (Y×J0) N:=G2.ofDetNeZero h0 h7;refine ⟨Gk.mul hd,fun y=>?_,fun y t=>?_⟩
    . change Gk.val (y,0)*W (y,b k 0,b (k+1) 0)=1;rw[hf y,f k,f (k+1),v,Ut]
    . change(Gk.val (y,t)*W (y,b k t,b (k+1) t))*P (y,b (k+1) t)=P (y,0)*(Gk.val (y,t)*W (y,b k t,b (k+1) t))
      calc
       Gk.val (y,t)*W (y,b k t,b (k+1) t)*P (y,b (k+1) t)
         = Gk.val (y,t)*(W (y,b k t,b (k+1) t)*P (y,b (k+1) t)):=JB _ _ _
       _ = (Gk.val (y,t)*P (y,b k t))*W (y,b k t,b (k+1) t):=by
          rw[S,JB]
       _ = P (y,0)*(Gk.val (y,t)*W (y,b k t,b (k+1) t)):=by
          rw[E y t,JB]
 rcases hc M with ⟨G,hh,h5⟩;refine ⟨G,hh,fun y t=>?_⟩;have j:=h5 y t;rw[z t] at j;rw[j,JB,G.mul_inv,Us]
def zL (t:J0):J:=((Real.cos (pi/2*(t:J1)):J1):J)
def zH (t:J0):J:=((Real.sin (pi/2*(t:J1)):J1):J)
lemma qo:Continuous zL:=Jr.comp (Ju.comp (Jh.mul Ji))
lemma qp:Continuous zH:=Jr.comp (Jv.comp (Jh.mul Ji))
lemma yj (t:J0):zL t^2+zH t^2=1:=by dsimp only[zL,zH];norm_cast;exact Yl _
lemma vU:zL 0=1:=by dsimp only[zL];simp
lemma vV:zH 0=0:=by dsimp only[zH];simp
lemma jm:zL 1=0:=by dsimp only[zL];simp[Real.cos_pi_div_two]
lemma jn:zH 1=1:=by dsimp only[zH];simp[Real.sin_pi_div_two]
def zu {r:ℕ}(t:J0) (A Ainv:J2 r):Ja (O (r+r)) (O (r+r)) J:=zs ((zL t^2)•(1:J2 r)) ((zL t*zH t)•Ainv) ((zL t*zH t)•A) ((zH t^2)•(1:J2 r))
lemma xS {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):zu t A Ainv*zu t A Ainv=zu t A Ainv:=by
 have c:=yj t;dsimp only[zu];rw[zI];congr 1
 . simp only[JD,JE,QF,Ut,b,<- QK];congr 1;linear_combination (zL t^2)*c
 . simp only[JD,JE,QF,Ut,Us,<- QK];congr 1;linear_combination (zL t*zH t)*c
 . simp only[JD,JE,QF,Ut,Us,<- QK];congr 1;linear_combination (zL t*zH t)*c
 . simp only[JD,JE,QF,Ut,a,<- QK];congr 1;linear_combination (zH t^2)*c
lemma wF {r:ℕ}(A Ainv:J2 r):zu 0 A Ainv=zs (1:J2 r) 0 0 0:=by simp[zu,vU,vV]
lemma je {r:ℕ}(A Ainv:J2 r):zu 1 A Ainv=zs 0 0 0 (1:J2 r):=by simp[zu,jm,jn]
def zS {r:ℕ}(t:J0) (A Ainv:J2 r):Ja (O (r+r)) (O (r+r)) J:=zs (zL t•(1:J2 r)) ((-zH t)•Ainv) (zH t•A) (zL t•(1:J2 r))
def zG {r:ℕ}(t:J0) (A Ainv:J2 r):Ja (O (r+r)) (O (r+r)) J:=zs (zL t•(1:J2 r)) (zH t•Ainv) ((-zH t)•A) (zL t•(1:J2 r))
def qu {r:ℕ}(t:J0) (A Ainv:J2 r):Ja (O (r+r)) (O (r+r)) J:=zs (zL t•Ainv) ((-zH t)•(1:J2 r)) (zH t•(1:J2 r)) (zL t•A)
def q4 {r:ℕ}(t:J0) (A Ainv:J2 r):Ja (O (r+r)) (O (r+r)) J:=zs (zL t•A) (zH t•(1:J2 r)) ((-zH t)•(1:J2 r)) (zL t•Ainv)
def zc (r:ℕ):Ja (O (r+r)) (O (r+r)) J:=zs (1:J2 r) 0 0 0
lemma ye {m n:ℕ}(A:J2 m) (B:Ja (O m) (O n) J) (C:Ja (O n) (O m) J) (D:J2 n) (a b:O m):zs A B C D (J3 (inl a)) (J3 (inl b))=A a b:=by rw[zs,JM,JL,JX,JX];rfl
lemma yW {m n:ℕ}(A:J2 m) (B:Ja (O m) (O n) J) (C:Ja (O n) (O m) J) (D:J2 n) (a:O m) (b:O n):zs A B C D (J3 (inl a)) (J3 (inr b))=B a b:=by rw[zs,JM,JL,JX,JX];rfl
lemma yX {m n:ℕ}(A:J2 m) (B:Ja (O m) (O n) J) (C:Ja (O n) (O m) J) (D:J2 n) (a:O n) (b:O m):zs A B C D (J3 (inr a)) (J3 (inl b))=C a b:=by rw[zs,JM,JL,JX,JX];rfl
lemma wj {m n:ℕ}(A:J2 m) (B:Ja (O m) (O n) J) (C:Ja (O n) (O m) J) (D:J2 n) (a b:O n):zs A B C D (J3 (inr a)) (J3 (inr b))=D a b:=by rw[zs,JM,JL,JX,JX];rfl
def jy (r k:ℕ):O ((r+k)+(r+k))≃ O ((r+r)+(k+k)):=(J3.symm.trans (sumCongr J3.symm J3.symm)).trans <| (Equiv.mk (α:=(O r ⊕ O k) ⊕ (O r ⊕ O k)) (β:=(O r ⊕ O r) ⊕ (O k ⊕ O k))
 (fun s=>match s with
  | inl (inl a)=>inl (inl a)
  | inl (inr b)=>inr (inl b)
  | inr (inl a)=>inl (inr a)
  | inr (inr b)=>inr (inr b))
 (fun s=>match s with
  | inl (inl a)=>inl (inl a)
  | inl (inr a)=>inr (inl a)
  | inr (inl b)=>inl (inr b)
  | inr (inr b)=>inr (inr b))
 (fun s=>by rcases s with (a | b) | (a | b) <;> rfl)
 (fun s=>by rcases s with (a | b) | (a | b) <;> rfl)).trans
 ((sumCongr J3 J3).trans J3)
lemma vE {r k:ℕ}(t:J0) (A Ai:J2 r) (B Bi:J2 k) (i j:O ((r+k)+(r+k))):zu t (z0 A B) (z0 Ai Bi) i j=z0 (zu t A Ai) (zu t B Bi) (jy r k i) (jy r k j):=by
 obtain⟨h,rfl⟩:=J3.surjective i;obtain⟨m,rfl⟩:=J3.surjective j;rcases h with c | c <;> rcases m with d | d <;>
 . obtain⟨f,rfl⟩:=J3.surjective c
   obtain⟨g,rfl⟩:=J3.surjective d
   rcases f with a | b <;> rcases g with n | p <;>
    simp only[jy,Q0,JX,VW,Vc,Vd,coe_fn_mk,zu,ye,yW,yX,wj,zi,JH,QL,JF,VA,VD,VE,reduceCtorEq,UO,Uw]
lemma k2 {Y:Type}[J5 Y] {r:ℕ} {t:Y->J0} {A Ainv:Y->J2 r}(a:Continuous t) (c:Continuous A) (b:Continuous Ainv):Continuous (fun y=>zu (t y) (A y) (Ainv y)):=qW (((qo.comp a).pow 2).smul Jh) (((qo.comp a).mul (qp.comp a)).smul b) (((qo.comp a).mul (qp.comp a)).smul c) (((qp.comp a).pow 2).smul Jh)
lemma yK {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):zS t A Ainv*zG t A Ainv=1:=by
 have c:=yj t;dsimp only[zS,zG];rw[zI,<- qS];congr 1
 . simp only[JD,JE,QF,Ut,b,<- QK];rw[show zL t*zL t+-zH t*-zH t=1 by linear_combination c,QG]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zH t*zL t+zL t*-zH t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zL t*zH t+-zH t*zL t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,a,<- QK];rw[show zH t*zH t+zL t*zL t=1 by linear_combination c,QG]
lemma yu {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):zG t A Ainv*zS t A Ainv=1:=by
 have c:=yj t;dsimp only[zS,zG];rw[zI,<- qS];congr 1
 . simp only[JD,JE,QF,Ut,b,<- QK];rw[show zL t*zL t+zH t*zH t=1 by linear_combination c,QG]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show -zH t*zL t+zL t*zH t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zL t*-zH t+zH t*zL t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,a,<- QK];rw[show -zH t*-zH t+zL t*zL t=1 by linear_combination c,QG]
lemma vF {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):qu t A Ainv*q4 t A Ainv=1:=by
 have c:=yj t;dsimp only[qu,q4];rw[zI,<- qS];congr 1
 . simp only[JD,JE,QF,Ut,b,<- QK];rw[show zL t*zL t+-zH t*-zH t=1 by linear_combination c,QG]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zH t*zL t+zL t*-zH t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zL t*zH t+-zH t*zL t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,a,<- QK];rw[show zH t*zH t+zL t*zL t=1 by linear_combination c,QG]
lemma vG {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):q4 t A Ainv*qu t A Ainv=1:=by
 have c:=yj t;dsimp only[qu,q4];rw[zI,<- qS];congr 1
 . simp only[JD,JE,QF,Ut,a,<- QK];rw[show zL t*zL t+zH t*zH t=1 by linear_combination c,QG]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show -zH t*zL t+zL t*zH t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zL t*-zH t+zH t*zL t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,b,<- QK];rw[show -zH t*-zH t+zL t*zL t=1 by linear_combination c,QG]
lemma ys {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1):zS t A Ainv*zc r*zG t A Ainv=zu t A Ainv:=by
 dsimp only[zS,zG,zc,zu];rw[zI,zI];simp only[JT,JU,QI,Uu,JR,JD,JE,QF,Ut,a];congr 1 <;> (congr 1;ring)
lemma wT {r:ℕ}(t:J0) {A Ainv:J2 r}(a:Ainv*A=1):qu t A Ainv*zc r*q4 t A Ainv=zu t A Ainv:=by
 dsimp only[qu,q4,zc,zu];rw[zI,zI];simp only[JT,JU,QI,Uu,JR,JD,JE,QF,Ut,a];congr 1 <;> (congr 1;ring)
lemma vh {r:ℕ}(t:J0) {A Ainv:J2 r}(a:A*Ainv=1) (b:Ainv*A=1):q4 t A Ainv*zS t A Ainv=zs A 0 0 Ainv:=by
 have c:=yj t;dsimp only[q4,zS];rw[zI];congr 1
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show zL t*zL t+zH t*zH t=1 by linear_combination c,QG]
 . simp only[JD,JE,QF,Us,a,<- QK];rw[show -zH t*zL t+zL t*zH t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,b,<- QK];rw[show zL t*-zH t+zH t*zL t=0 by ring,QH]
 . simp only[JD,JE,QF,Ut,Us,<- QK];rw[show -zH t*-zH t+zL t*zL t=1 by linear_combination c,QG]
lemma ym {Y:Type}[J5 Y] {r:ℕ} {t:Y->J0} {A Ai:Y->J2 r}(a:Continuous t) (c:Continuous A) (b:Continuous Ai):Continuous (fun y=>zS (t y) (A y) (Ai y)):=qW ((qo.comp a).smul Jh) ((qp.comp a).neg.smul b) ((qp.comp a).smul c) ((qo.comp a).smul Jh)
lemma y8 {Y:Type}[J5 Y] {r:ℕ} {t:Y->J0} {A Ai:Y->J2 r}(a:Continuous t) (c:Continuous A) (b:Continuous Ai):Continuous (fun y=>zG (t y) (A y) (Ai y)):=qW ((qo.comp a).smul Jh) ((qp.comp a).smul b) ((qp.comp a).neg.smul c) ((qo.comp a).smul Jh)
lemma wK {Y:Type}[J5 Y] {r:ℕ} {t:Y->J0} {A Ai:Y->J2 r}(a:Continuous t) (c:Continuous A) (b:Continuous Ai):Continuous (fun y=>qu (t y) (A y) (Ai y)):=qW ((qo.comp a).smul b) ((qp.comp a).neg.smul Jh) ((qp.comp a).smul Jh) ((qo.comp a).smul c)
lemma wp {Y:Type}[J5 Y] {r:ℕ} {t:Y->J0} {A Ai:Y->J2 r}(a:Continuous t) (c:Continuous A) (b:Continuous Ai):Continuous (fun y=>q4 (t y) (A y) (Ai y)):=qW ((qo.comp a).smul c) ((qp.comp a).smul Jh) ((qp.comp a).neg.smul Jh) ((qo.comp a).smul b)
def zj {X:Type}[J5 X][J6 X][J7 X] {r:ℕ}
  (f:G2 (X×S1) r):Id (X×S2) where
 n:=r+r
 P:=wZ
  ⟨fun p=>zu p.2.1 (f.val (p.1,p.2.2)) (f.inv (p.1,p.2.2)),by
   have a:Continuous (fun p:X×J0×S1=>zL p.2.1):=qo.comp (Jj.comp Jk);have b:Continuous (fun p:X×J0×S1=>zH p.2.1):=qp.comp (Jj.comp Jk);have h:Continuous (fun p:X×J0×S1=>f.val (p.1,p.2.2)):=f.val.continuous.comp (Jj.prodMk (Jk.comp Jk));have g:Continuous (fun p:X×J0×S1=>f.inv (p.1,p.2.2)):=f.inv.continuous.comp (Jj.prodMk (Jk.comp Jk))
   exact qW ((a.pow 2).smul Jh) ((a.mul b).smul g) ((a.mul b).smul h) ((b.pow 2).smul Jh)⟩
  (fun x c d=>by change zu 0 _ _ = zu 0 _ _;rw[wF,wF])
  (fun x c d=>by change zu 1 _ _ = zu 1 _ _;rw[je,je])
 idem p:=by
  rcases p with ⟨x,q⟩;rcases zV q with ⟨t,z,rfl⟩;change zu t (f.val (x,z)) (f.inv (x,z))*zu t (f.val (x,z)) (f.inv (x,z))=zu t (f.val (x,z)) (f.inv (x,z));exact xS t (f.mul_inv (x,z)) (f.inv_mul (x,z))
lemma yN {X:Type}[J5 X][J6 X][J7 X] {r:ℕ} {a b:G2 (X×S1) r}(H:G2 ((X×S1)×J0) r) (d:∀ p,H.val (p,0)=a.val p) (c:∀ p,H.val (p,1)=b.val p):K.e (zj a)=K.e (zj b):=by
 let s:G2 ((X×J0)×S1) r:=H.comp ⟨fun q=>((q.1.1,q.2),q.1.2),
   ((Jj.comp Jj).prodMk Jk).prodMk
     (Jk.comp Jj)⟩
 let f:Id ((X×S2)×J0):=(zj s).pullback ⟨fun q=>((q.1.1,q.2),q.1.2),
   ((Jj.comp Jj).prodMk Jk).prodMk
     (Jk.comp Jj)⟩
 have g:∀ p,H.inv (p,0)=a.inv p:=fun p=>by
  calc
   H.inv (p,0)=a.inv p*(a.val p*H.inv (p,0)):=by
      rw[<- JB,a.inv_mul,Ut]
   _ = a.inv p:=by rw[<- d p,H.mul_inv,Us]
 have h:∀ p,H.inv (p,1)=b.inv p:=fun p=>by
  calc
   H.inv (p,1)=b.inv p*(b.val p*H.inv (p,1)):=by
      rw[<- JB,b.inv_mul,Ut]
   _ = b.inv p:=by rw[<- c p,H.mul_inv,Us]
 have m:f.pullback ⟨fun q=>(q,0),Jl.prodMk Jh⟩=zj a:=by dsimp only[f,Id.pullback,zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t (H.val ((x,z),0)) (H.inv ((x,z),0)) i j=zu t (a.val (x,z)) (a.inv (x,z)) i j;rw[d,g]
 have n:f.pullback ⟨fun q=>(q,1),Jl.prodMk Jh⟩=zj b:=by dsimp only[f,Id.pullback,zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t (H.val ((x,z),1)) (H.inv ((x,z),1)) i j=zu t (b.val (x,z)) (b.inv (x,z)) i j;rw[c,h]
 have k:=K.kn f;rw[m,n] at k;exact K.T k
lemma wk {X:Type}[J5 X][J6 X][J7 X] {r:ℕ}(M:G2 X r):K.e (zj (M.comp fst))=(r:K (X×S2)):=by
 let a:G2 (X×S2) (r+r):=⟨wZ
    ⟨fun p=>zS p.2.1 (M.val p.1) (M.inv p.1),
      ym (Jj.comp Jk)
       (M.val.continuous.comp Jj) (M.inv.continuous.comp Jj)⟩
    (fun _ _ _=>rfl) (fun _ _ _=>rfl),
   wZ
    ⟨fun p=>zG p.2.1 (M.val p.1) (M.inv p.1),
      y8 (Jj.comp Jk)
       (M.val.continuous.comp Jj) (M.inv.continuous.comp Jj)⟩
    (fun _ _ _=>rfl) (fun _ _ _=>rfl),
   fun⟨x,q⟩=>by
     rcases zV q with ⟨t,z,rfl⟩;exact yK t (M.mul_inv x) (M.inv_mul x),
   fun⟨x,q⟩=>by
     rcases zV q with ⟨t,z,rfl⟩
     exact yu t (M.mul_inv x) (M.inv_mul x)⟩
 have b:IE ((Id.t r:Id (X×S2)).add (Id.zm r))
    (zj (M.comp fst)):=by
  refine IE.og rfl a.symm (fun⟨x,q⟩=>?_);simp only[JM];rcases zV q with ⟨t,z,rfl⟩;change zu t (M.val x) (M.inv x)=zS t (M.val x) (M.inv x)*zc r*zG t (M.val x) (M.inv x);exact(ys t (M.mul_inv x)).symm
 rw[<- K.T b,K.k2,K.k6,K.k3,Uu]
lemma x8 {X:Type}[J5 X][J6 X][J7 X] {r:ℕ}(M:G2 X r) (f:G2 (X×S1) r):K.e (zj ((M.comp fst).mul f))=K.e (zj f):=by
 let G:G2 (X×S2) (r+r):=((G2.Z2 r:G2 (X×S2) r).directSum (M.comp fst));apply K.T;refine IE.og rfl G (fun⟨x,q⟩=>?_);simp only[JM];rcases zV q with ⟨t,z,rfl⟩;change zu t (f.val (x,z)) (f.inv (x,z))=zs (1:J2 r) 0 0 (M.inv x)*zu t (M.val x*f.val (x,z)) (f.inv (x,z)*M.inv x)*zs (1:J2 r) 0 0 (M.val x);dsimp only[zu];rw[zI,zI];simp only[JT,JU,Uu,Uv,JS,JR,JE,<- JB,M.inv_mul];congr 1 <;> simp[JB,M.inv_mul]
lemma x2 {X:Type}[J5 X][J6 X][J7 X] {r:ℕ}(f:G2 (X×S1) r) (M:G2 X r):K.e (zj (f.mul (M.comp fst)))=K.e (zj f):=by
 let G:G2 (X×S2) (r+r):=((M.comp fst).directSum (G2.Z2 r:G2 (X×S2) r));apply K.T;refine IE.og rfl G.symm (fun⟨x,q⟩=>?_);simp only[JM];rcases zV q with ⟨t,z,rfl⟩;change zu t (f.val (x,z)) (f.inv (x,z))=zs (M.val x) 0 0 (1:J2 r)*zu t (f.val (x,z)*M.val x) (M.inv x*f.inv (x,z))*zs (M.inv x) 0 0 (1:J2 r);dsimp only[zu];rw[zI,zI];simp only[JT,JU,QI,Uu,Uv,JS,JR,JD,JE];congr 1
 . rw[M.mul_inv]
 . rw[<- JB,M.mul_inv,JS]
 . rw[JB,M.mul_inv,JR]
lemma wA {X:Type}[J5 X][J6 X][J7 X] {f g:ℕ}(k:G2 (X×S1) f) (h:G2 (X×S1) g):K.e (zj (k.directSum h))=K.e (zj k)+K.e (zj h):=by
 rw[<- K.k2];let m:O ((f+g)+(f+g))≃ ((O f ⊕ O g) ⊕ (O f ⊕ O g)):=J3.symm.trans (sumCongr J3.symm J3.symm);let r:((O f ⊕ O f) ⊕ (O g ⊕ O g))≃ O ((f+f)+(g+g)):=(sumCongr J3 J3).trans J3
 let n:((O f ⊕ O g) ⊕ (O f ⊕ O g))≃ ((O f ⊕ O f) ⊕ (O g ⊕ O g)):=
  { toFun:=fun s=>match s with
     | inl (inl a)=>inl (inl a)
     | inl (inr b)=>inr (inl b)
     | inr (inl a)=>inl (inr a)
     | inr (inr b)=>inr (inr b)
    invFun:=fun s=>match s with
     | inl (inl a)=>inl (inl a)
     | inl (inr a)=>inr (inl a)
     | inr (inl b)=>inl (inr b)
     | inr (inr b)=>inr (inr b)
    left_inv:=fun s=>by rcases s with (a | b) | (a | b) <;> rfl
    right_inv:=fun s=>by rcases s with (a | a) | (b | b) <;> rfl }
 let e:O ((f+g)+(f+g))≃ O ((f+f)+(g+g)):=(m.trans n).trans r;rw[<- K.k7,<- K.k7];refine K.k9 e _ _ _ _ (fun⟨x,q⟩ i j=>?_);rcases zV q with ⟨t,z,rfl⟩
 have p:∀ {m₁ m₂:ℕ}(A:J2 m₁) (B:Ja (O m₁) (O m₂) J) (C:Ja (O m₂) (O m₁) J) (D:J2 m₂) (u v:O (m₁+m₂)),
    zs A B C D u v=match J3.symm u,J3.symm v with
     | inl a,inl b=>A a b
     | inl a,inr b=>B a b
     | inr a,inl b=>C a b
     | inr a,inr b=>D a b:=by
  intro m₁ m₂ A B C D u v;change fromBlocks A B C D (J3.symm u) (J3.symm v)=_
  cases J3.symm u <;> cases J3.symm v <;> rfl
 obtain⟨w,rfl⟩:=m.symm.surjective i;obtain⟨y,rfl⟩:=m.symm.surjective j;change z0 (zu t (k.val (x,z)) (k.inv (x,z))) (zu t (h.val (x,z)) (h.inv (x,z))) (r (n (m (m.symm w)))) (r (n (m (m.symm y))))=zu t (z0 (k.val (x,z)) (h.val (x,z))) (z0 (k.inv (x,z)) (h.inv (x,z))) (m.symm w) (m.symm y);rw[JY,JY]
 rcases w with (a | b) | (a | b) <;> rcases y with (c | d) | (c | d) <;>
  simp only[r,m,n,Q0,Yo,VW,Yp,JZ,coe_fn_mk,Vc,Vd,zu,zi,p,JX,JH,JF,QL,Uw,VA,VD,VE,reduceCtorEq,UO]
lemma vl:(J3 (m:=1) (n:=1)).symm 0=inl 0:=by decide
lemma vm:(J3 (m:=1) (n:=1)).symm 1=inr 0:=by decide
def vH:G2 (Unit×S1) 1 where
 val:=⟨fun p=>Je fun _ _=>(p.2:J),by
  rw[z2];intro _ _;exact zn.comp Jk⟩
 inv:=⟨fun p=>Je fun _ _=>(p.2:J)⁻¹,by
  rw[z2];intro _ _;exact qO.comp Jk⟩
 mul_inv p:=by
  ext i j;fin_cases i;fin_cases j;rw[JC,VZ];change(p.2:J)*(p.2:J)⁻¹=1;exact Uk (q0 p.2)
 inv_mul p:=by
  ext i j;fin_cases i;fin_cases j;rw[JC,VZ];change(p.2:J)⁻¹*(p.2:J)=1;exact Ul (q0 p.2)
def jo:G2 (Unit×S1) 1:=vH.symm
def vn:C(S2,Unit×S2):=⟨fun q=>((),q),Jh.prodMk Jl⟩
def qq:Id S2:=(zj vH).pullback vn
def wE:Id S2:=(zj jo).pullback vn
lemma vW (t:J0) (z:S1) (i j:O 2):qq.P (q6 (t,z)) i j=(if i.val=0 then zL t else zH t*(z:J))*(if j.val=0 then zL t else zH t*(z:J)⁻¹):=by
 have a:qq.P (q6 (t,z))=zu t (vH.val ((),z)) (vH.inv ((),z)):=rfl;have b:(z:J)*(z:J)⁻¹=1:=Uk (q0 z);rw[a];dsimp only[zu,zs,reindex_apply,submatrix_apply];fin_cases i <;> fin_cases j <;> (simp[fromBlocks,vl,vm,vH];first | ring1 | linear_combination -zH t^2*b)
lemma kJ (t:J0) (z:S1) (i j:O 2):wE.P (q6 (t,z)) i j=(if i.val=0 then zL t else zH t*(z:J)⁻¹)*(if j.val=0 then zL t else zH t*(z:J)):=by
 have a:wE.P (q6 (t,z))=zu t (jo.val ((),z)) (jo.inv ((),z)):=rfl;have b:(z:J)*(z:J)⁻¹=1:=Uk (q0 z);rw[a];dsimp only[zu,zs,reindex_apply,submatrix_apply];fin_cases i <;> fin_cases j <;> (simp[fromBlocks,vl,vm,jo,G2.symm,vH];first | ring1 | linear_combination -zH t^2*b)
lemma kR:K.e qq+K.e wE=(2:K S2):=by
 have b:K.e qq+K.e wE=
    K.l vn (K.e (zj (vH.directSum jo))):=by
  rw[wA,QM,K.k8,K.k8];rfl
 rw[b]
 have c:K.e (zj (G2.Z2 (1+1):G2 (Unit×S1) (1+1)))=
    K.e (zj (vH.directSum jo)):=by
  refine yN (G2.whiteheadHomotopy vH) (fun p=>?_) (fun p=>?_)
  . exact G2.whiteheadHomotopy_zero vH p
  . exact G2.whiteheadHomotopy_one vH p
 rw[<- c];have a:(G2.Z2 (1+1):G2 (Unit×S1) (1+1))=(G2.Z2 (1+1):G2 Unit (1+1)).comp fst:=rfl;rw[a,wk,QS];norm_num
lemma kS:K.e qq*K.e wE=1:=by
 rw[<- K.ku,<- K.ks];apply K.T
 let a:C(S2,Ja (O (2*2)) (O 1) J):=kY ⟨fun p=>Je fun i _=>
      let (i1,i2):=J4.symm i
      (if i1.val=0 then zL p.1 else zH p.1*(p.2:J)) *
      (if i2.val=0 then zL p.1 else zH p.1*(p.2:J)⁻¹),by
    rw[z2];intro i _;rcases J4.symm i with ⟨i1,i2⟩;dsimp only;refine Continuous.mul ?_ ?_
    . split_ifs
      . exact qo.comp Jj
      . exact(qp.comp Jj).mul (zn.comp Jk)
    . split_ifs
      . exact qo.comp Jj
      . exact(qp.comp Jj).mul (qO.comp Jk)⟩
    (fun c d=>by
      ext i _;rcases J4.symm i with ⟨i1,i2⟩
      fin_cases i1 <;> fin_cases i2 <;> simp[vU,vV])
    (fun c d=>by
      ext i _;rcases J4.symm i with ⟨i1,i2⟩
      fin_cases i1 <;> fin_cases i2 <;>
        simp[jm,jn,Uk (q0 c),Uk (q0 d)])
 let b:C(S2,Ja (O 1) (O (2*2)) J):=kY ⟨fun p=>Je fun _ j=>
      let (j1,j2):=J4.symm j
      (if j1.val=0 then zL p.1 else zH p.1*(p.2:J)⁻¹) *
      (if j2.val=0 then zL p.1 else zH p.1*(p.2:J)),by
    rw[z2];intro _ j;rcases J4.symm j with ⟨j1,j2⟩;dsimp only;refine Continuous.mul ?_ ?_
    . split_ifs
      . exact qo.comp Jj
      . exact(qp.comp Jj).mul (qO.comp Jk)
    . split_ifs
      . exact qo.comp Jj
      . exact(qp.comp Jj).mul (zn.comp Jk)⟩
    (fun c d=>by
      ext _ j;rcases J4.symm j with ⟨j1,j2⟩
      fin_cases j1 <;> fin_cases j2 <;> simp[vU,vV])
    (fun c d=>by
      ext _ j;rcases J4.symm j with ⟨j1,j2⟩
      fin_cases j1 <;> fin_cases j2 <;>
        simp[jm,jn,Ul (q0 c),Ul (q0 d)])
 let g:S2->J2 2:=fun q=>qq.P q
 let f:S2->J2 2:=fun q=>wE.P q
 have h:∀ t z,a (q6 (t,z))*b (q6 (t,z))=
    qc (g (q6 (t,z))) (f (q6 (t,z))):=by
   intro t z;ext i j;rw[JC,y7,VZ];simp only[a,b,z09,Q5,JG,g,f];rw[vW,kJ];ring
 refine ⟨a,b,fun q=>?_,fun q=>?_⟩
 . rcases zV q with ⟨t,z,rfl⟩;exact h t z
 . rcases zV q with ⟨t,z,rfl⟩
   ext i j;fin_cases i;fin_cases j;change(b (q6 (t,z))*a (q6 (t,z))) 0 0=1;rw[JC,<- J4.sum_comp];simp only[Qp,Fin.sum_univ_two,b,a,z09,Q5,JG,JX];have m:(z:J)*(z:J)⁻¹=1:=Uk (q0 z);have k:=yj t;simp only[Fin.val_zero,Fin.val_one,Nat.one_ne_zero,UN,UO]
   calc
    (zL t*zL t)*(zL t*zL t) +
        (zL t*(zH t*(z:J)))*(zL t*(zH t*(z:J)⁻¹)) +
        ((zH t*(z:J)⁻¹*zL t)*(zH t*(z:J)*zL t) +
        (zH t*(z:J)⁻¹*(zH t*(z:J)))*(zH t*(z:J)*(zH t*(z:J)⁻¹)))
      = (zL t^2)^2+(zL t^2*zH t^2)*((z:J)*(z:J)⁻¹)+((zL t^2*zH t^2)*((z:J)*(z:J)⁻¹) +
        (zH t^2)^2*((z:J)*(z:J)⁻¹)*((z:J)*(z:J)⁻¹)):=by ring
    _ = (zL t^2+zH t^2)^2:=by rw[m];ring
    _ = 1:=by rw[k,UP]
def b1:K.N S2 q3:=
 ⟨K.e qq-1,by
  rw[K.k0,QN,QQ];have a:(qq.P q3).trace=1:=(by have b:qq.P q3=zs (1:J2 1) 0 0 0:=wF _ _;rw[b];change(z0 (1:J2 1) (0:J2 1)).trace=1;rw[K.trace_directSumRect,Yb,Yq];simp);have c:((K.k1 q3 (K.e qq):ℤ):J)=1:=(by rw[K.rankAt_traceAt];change(qq.P q3).trace-(0:J2 0).trace=1;rw[a,Yq,UD]);have d:K.k1 q3 (K.e qq)=1:=(by exact_mod_cast c)
  rw[d,UC]⟩
lemma z0M:b1.1=K.e qq-1:=rfl
lemma kk:b1.1^2=0:=by
 have a:=kR;have b:=kS;rw[z0M]
 calc
  (K.e qq-1)^2
    = K.e qq*(K.e qq+K.e wE-2) +
     (1-K.e qq*K.e wE):=by ring
  _ = 0:=by rw[a,b];ring
lemma z0N:wi (K.e qq)=(K.e qq)^2:=by
 refine z0o qq ⟨fun q i=>
   let p:=Quotient.out q
   if i.val=0 then zL p.1 else zH p.1*(p.2:J),
  fun q j=>
   let p:=Quotient.out q
   if j.val=0 then zL p.1 else zH p.1*(p.2:J)⁻¹,
  fun q i j=>?_⟩
 have a:q6 (Quotient.out q)=q:=Quotient.out_eq q
 conv_lhs=>rw[<- a]
 exact vW (Quotient.out q).1 (Quotient.out q).2 i j
lemma z0O:wz (K.e qq)=(K.e qq)^3:=by
 refine z0r qq ⟨fun q i=>
   let p:=Quotient.out q
   if i.val=0 then zL p.1 else zH p.1*(p.2:J),
  fun q j=>
   let p:=Quotient.out q
   if j.val=0 then zL p.1 else zH p.1*(p.2:J)⁻¹,
  fun q i j=>?_⟩
 have a:q6 (Quotient.out q)=q:=Quotient.out_eq q
 conv_lhs=>rw[<- a]
 exact vW (Quotient.out q).1 (Quotient.out q).2 i j
lemma z0E:yx q3 b1=(2:ℤ)•b1:=by apply Q6;change wi (K.e qq-1)=(2:ℤ)•(K.e qq-1);rw[QN,QQ,z0N];have a:(K.e qq-1)^2=0:=kk;rw[zsmul_eq_mul];push_cast;linear_combination a
lemma z0F:yG q3 b1=(3:ℤ)•b1:=by apply Q6;change wz (K.e qq-1)=(3:ℤ)•(K.e qq-1);rw[QN,QQ,z0O];have a:(K.e qq-1)^2=0:=kk;rw[zsmul_eq_mul];push_cast;linear_combination (K.e qq+2)*a
def yP {X:Type}[J5 X](Q:Id X):G2 (X×S1) Q.n where
 val:=⟨fun p=>(p.2:J)•Q.P p.1+(1-Q.P p.1),
  ((zn.comp Jk).smul (Q.P.continuous.comp Jj)).add
   (Jh.sub (Q.P.continuous.comp Jj))⟩
 inv:=⟨fun p=>(p.2:J)⁻¹•Q.P p.1+(1-Q.P p.1),
  ((qO.comp Jk).smul (Q.P.continuous.comp Jj)).add
   (Jh.sub (Q.P.continuous.comp Jj))⟩
 mul_inv p:=by
  change((p.2:J)•Q.P p.1+(1-Q.P p.1))*((p.2:J)⁻¹•Q.P p.1+(1-Q.P p.1))=1;have a:Q.P p.1*(1-Q.P p.1)=0:=(by rw[UJ,Us,Q.idem,UC]);have b:(1-Q.P p.1)*Q.P p.1=0:=(by rw[UI,Ut,Q.idem,UC]);have c:(1-Q.P p.1)*(1-Q.P p.1)=1-Q.P p.1:=(by rw[UI,Ut,a,UD]);rw[UH,UG,UG,JD,JE,QF,Uk (q0 p.2),QG,Q.idem,JD,a,QI,JE,b,QI,c];abel
 inv_mul p:=by
  change((p.2:J)⁻¹•Q.P p.1+(1-Q.P p.1))*((p.2:J)•Q.P p.1+(1-Q.P p.1))=1;have a:Q.P p.1*(1-Q.P p.1)=0:=(by rw[UJ,Us,Q.idem,UC]);have b:(1-Q.P p.1)*Q.P p.1=0:=(by rw[UI,Ut,Q.idem,UC]);have c:(1-Q.P p.1)*(1-Q.P p.1)=1-Q.P p.1:=(by rw[UI,Ut,a,UD]);rw[UH,UG,UG,JD,JE,QF,Ul (q0 p.2),QG,Q.idem,JD,a,QI,JE,b,QI,c];abel
lemma we {X:Type}[J5 X][J6 X][J7 X](Q:Id X):K.e (zj (yP Q))=(Q.n:K (X×S2))+K.l fst (K.e Q)*K.l snd b1.1:=by
 let d:Id S2:=(zj (G2.Z2 1:G2 (Unit×S1) 1)).pullback vn;have H:K.e d=1:=(by have h1:K.e d=K.l vn (K.e (zj ((G2.Z2 1:G2 Unit 1).comp fst))):=rfl;rw[h1,wk,QS,U7])
 let e:O (Q.n+Q.n)≃ (O Q.n×O 2):=J3.symm.trans
    { toFun:=fun s=>match s with | inl a=>(a,0) | inr a=>(a,1)
      invFun:=fun p=>if p.2=0 then inl p.1 else inr p.1
      left_inv:=fun s=>by cases s <;> rfl
      right_inv:=fun⟨a,b⟩=>by fin_cases b <;> rfl }
 let k:C(S2,J2 2):=qq.P;let h:C(S2,J2 2):=d.P;let c:C(X,J2 Q.n):=Q.compl.P;have y:∀ q,k q*k q=k q:=qq.idem
 have E:∀ q,h q*h q=h q:=d.idem;have m:∀ x,c x*c x=c x:=Q.compl.idem
 let f:C(X×S2,Ja (O Q.n×O 2) (O Q.n×O 2) J):=⟨fun p=>zg (Q.P p.1) (k p.2),
    vC (Q.P.continuous.comp Jj) (k.continuous.comp Jk)⟩
 let g:C(X×S2,Ja (O Q.n×O 2) (O Q.n×O 2) J):=⟨fun p=>zg (c p.1) (h p.2),
    vC (c.continuous.comp Jj) (h.continuous.comp Jk)⟩
 have W:∀ p,f p*f p=f p:=fun p=>by change zg (Q.P p.1) (k p.2)*zg (Q.P p.1) (k p.2)=zg (Q.P p.1) (k p.2);rw[qz,Q.idem,y]
 have R:∀ p,g p*g p=g p:=fun p=>by change zg (c p.1) (h p.2)*zg (c p.1) (h p.2)=zg (c p.1) (h p.2);rw[qz,m,E]
 have U:∀ p,f p*g p=0:=fun p=>by change zg (Q.P p.1) (k p.2)*zg (1-Q.P p.1) (h p.2)=0;rw[qz];have S:Q.P p.1*(1-Q.P p.1)=0:=(by rw[UJ,Us,Q.idem,UC]);rw[S];ext u v;simp[zg]
 have V:∀ p,g p*f p=0:=fun p=>by change zg (1-Q.P p.1) (h p.2)*zg (Q.P p.1) (k p.2)=0;rw[qz];have S:(1-Q.P p.1)*Q.P p.1=0:=(by rw[UI,Ut,Q.idem,UC]);rw[S];ext u v;simp[zg]
 have h0:K.L f W=K.l fst (K.e Q)*K.l snd (K.e qq):=by rw[K.k8,K.k8,<- K.k7,<- K.k7];exact K.kc (Q.P.comp fst) (fun p=>Q.idem p.1) (k.comp snd) (fun p=>y p.2)
 have h2:K.L g R=K.l fst (K.e Q.compl)*K.l snd (K.e d):=by rw[K.k8,K.k8,<- K.k7,<- K.k7];exact K.kc (c.comp fst) (fun p=>m p.1) (h.comp snd) (fun p=>E p.2)
 have h3:K.e (zj (yP Q))=K.L f W+K.L g R:=by
  rw[<- K.k7,<- K.ke f g W R U V];refine K.k9 e _ _ _ _ (fun⟨x,q⟩ i j=>?_);rcases zV q with ⟨t,z,rfl⟩;change(zg (Q.P x) (k (q6 (t,z)))+zg (c x) (h (q6 (t,z)))) (e i) (e j)=zu t ((z:J)•Q.P x+(1-Q.P x)) ((z:J)⁻¹•Q.P x+(1-Q.P x)) i j;have r:∀ a b:O 2,k (q6 (t,z)) a b=(if a.val=0 then zL t else zH t*(z:J))*(if b.val=0 then zL t else zH t*(z:J)⁻¹):=vW t z
  have w:∀ a b:O 2,h (q6 (t,z)) a b=
      (if a.val=0 then zL t else zH t)*(if b.val=0 then zL t else zH t):=by
    intro a b;have h4:h (q6 (t,z))=zu t (1:J2 1) 1:=rfl;rw[h4];dsimp only[zu,zs,reindex_apply,submatrix_apply];fin_cases a <;> fin_cases b <;> (simp[fromBlocks,vl,vm];try ring1)
  have M:∀(A B C D:J2 Q.n) (u v:O (Q.n+Q.n)),
      zs A B C D u v=match J3.symm u,J3.symm v with
       | inl a,inl b=>A a b
       | inl a,inr b=>B a b
       | inr a,inl b=>C a b
       | inr a,inr b=>D a b:=by
    intro A B C D u v;change fromBlocks A B C D (J3.symm u) (J3.symm v)=_
    cases J3.symm u <;> cases J3.symm v <;> rfl
  dsimp only[zu];rw[M,JJ,zg,zg,JG,JG];dsimp only[e,trans_apply,coe_fn_mk]
  cases hi:J3.symm i with
  | inl a=>
    cases hj:J3.symm j with
    | inl b=>
      dsimp only[c,Id.compl,coe_mk];rw[r,w];simp[JK,JH];ring
    | inr b=>
      dsimp only[c,Id.compl,coe_mk];rw[r,w];simp[JK,JH,JJ];ring
  | inr a=>
    cases hj:J3.symm j with
    | inl b=>
      dsimp only[c,Id.compl,coe_mk];rw[r,w];simp[JK,JH,JJ];ring
    | inr b=>
      dsimp only[c,Id.compl,coe_mk];rw[r,w];simp[JK,JH];have hz:(z:J)*(z:J)⁻¹=1:=Uk (q0 z);linear_combination Q.P x a b*zH t^2*hz
 have h5:K.l fst (K.e Q)+K.l fst (K.e Q.compl)=
    (Q.n:K (X×S2)):=by
  rw[<- QM,K.ofIdem_add_compl,QS]
 rw[h3,h0,h2,H,QQ,Us,z0M,QN,QQ];linear_combination h5
lemma x9 {X:Type}[J5 X][J6 X][J7 X](A:Id (X×S2)):∃ (r:ℕ) (f:G2 (X×S1) r) (B:Id X),K.e A=K.e (zj f)-K.l fst (K.e B):=by
 let r:ℕ:=A.n;let iN:C(X,X×S2):=⟨fun x=>(x,q3),Jl.prodMk Jh⟩;let hQ:Id X:=A.pullback iN;let a:C(X,J2 r):=hQ.P;have R:∀ x,a x*a x=a x:=hQ.idem
 let B:Id X:=hQ.compl;let D:Id (X×S2):=A.add (B.pullback fst);let DP:C(X×S2,Ja (O (r+r)) (O (r+r)) J):=D.P;have hz:∀ p,DP p*DP p=DP p:=D.idem
 have he:∀ x,a x*(1-a x)=0/\(1-a x)*a x=0/\(1-a x)*(1-a x)=1-a x:=fun x=>
  have h1:a x*(1-a x)=0:=by rw[UJ,Us,R,UC]
  ⟨h1,by rw[UI,Ut,R,UC],by rw[UI,Ut,h1,UD]⟩
 let c:C(X,Ja (O (r+r)) (O (r+r)) J):=⟨fun x=>zs (a x) (1-a x) (1-a x) (a x),
    qW a.continuous (Jh.sub a.continuous)
      (Jh.sub a.continuous) a.continuous⟩
 have hB:∀ x,c x*c x=1:=fun x=>by
  change zs (a x) (1-a x) (1-a x) (a x)*zs (a x) (1-a x) (1-a x) (a x)=1;rcases he x with ⟨l4,l5,l6⟩;rw[zI,<- qS];congr 1 <;> simp only[R,l4,l5,l6,Uu,UM,sub_add_cancel]
 let lf:G2 X (r+r):=⟨c,c,hB,hB⟩
 let C:Id (X×S2):=⟨r+r,⟨fun p=>c p.1*DP p*c p.1,
    zb (zb (c.continuous.comp Jj) DP.continuous)
      (c.continuous.comp Jj)⟩,
   fun p=>by
     change c p.1*DP p*c p.1*(c p.1*DP p*c p.1)=c p.1*DP p*c p.1
     calc
       _ = c p.1*DP p*(c p.1*c p.1)*DP p*c p.1:=by simp[JB]
       _ = c p.1*(DP p*DP p)*c p.1:=by rw[hB,Us];simp[JB]
       _ = _:=by rw[hz]⟩
 have lg:K.e C=K.e D:=
  K.T (IE.og (A:=D) (B:=C) rfl (lf.comp fst) (fun _=>by simp only[JM];rfl)).symm
 have lb:∀ x,C.P (x,q3)=zc r:=fun x=>by
  change zs (a x) (1-a x) (1-a x) (a x)*zs (a x) 0 0 (1-a x)*zs (a x) (1-a x) (1-a x) (a x)=zs 1 0 0 0;rcases he x with ⟨l4,l5,l6⟩;rw[zI,zI];congr 1 <;> simp only[JT,JU,Uu,Uv,R,l4,l5,l6,UM]
 let hq:C(X×J0,Ja (O (r+r)) (O (r+r)) J):=⟨fun p=>C.P (p.1,q6 (p.2,yz)),
    C.P.continuous.comp (Jj.prodMk (q6.continuous.comp (Jk.prodMk Jh)))⟩
 rcases jx hq (fun x t=>C.idem _) with ⟨GS_hom,_,hH⟩;let b:G2 X (r+r):=GS_hom.comp ⟨fun x=>(x,1),Jl.prodMk Jh⟩;have hR:∀ x,b.val x*C.P (x,z06)*b.inv x=zc r:=fun x=>by have h:=hH x 1;change b.val x*C.P (x,z06)*b.inv x=C.P (x,q3) at h;rw[h,lb x]
 let d (s:J0):J0:=
  ⟨(s:J1)/2,by constructor <;> linarith [s.2.1,s.2.2]⟩
 let w (s:J0):J0:=
  ⟨1-(s:J1)/2,by constructor <;> linarith [s.2.1,s.2.2]⟩
 have hS:Continuous d:=(Ji.div_const 2).subtype_mk _;have hT:Continuous w:=(Jh.sub (Ji.div_const 2)).subtype_mk _
 let PN:C((X×S1)×J0,Ja (O (r+r)) (O (r+r)) J):=⟨fun p=>C.P (p.1.1,q6 (d p.2,p.1.2)),
    C.P.continuous.comp ((Jj.comp Jj).prodMk (q6.continuous.comp ((hS.comp Jk).prodMk (Jk.comp Jj))))⟩
 let PS:C((X×S1)×J0,Ja (O (r+r)) (O (r+r)) J):=⟨fun p=>b.val p.1.1*C.P (p.1.1,q6 (w p.2,p.1.2))*b.inv p.1.1,
    zb (zb (b.val.continuous.comp (Jj.comp Jj)) (C.P.continuous.comp ((Jj.comp Jj).prodMk (q6.continuous.comp ((hT.comp Jk).prodMk (Jk.comp Jj))))))
      (b.inv.continuous.comp (Jj.comp Jj))⟩
 rcases jx PN (fun p s=>C.idem _) with ⟨GN,l7,hn⟩
 rcases jx PS (fun p s=>by
  let q:X×S2:=(p.1,q6 (w s,p.2));change b.val p.1*C.P q*b.inv p.1*(b.val p.1*C.P q*b.inv p.1)=b.val p.1*C.P q*b.inv p.1
  calc
    b.val p.1*C.P q*b.inv p.1*(b.val p.1*C.P q*b.inv p.1)
      = b.val p.1*C.P q*(b.inv p.1*b.val p.1)*C.P q*b.inv p.1:=by simp[JB]
    _ = b.val p.1*(C.P q*C.P q)*b.inv p.1:=by rw[b.inv_mul,Us];simp[JB]
    _ = b.val p.1*C.P q*b.inv p.1:=by rw[C.idem]) with ⟨GM,hGM0,hGM_conj⟩
 have hM:d 0=0:=Q6 (by change(0:J1)/2=0;norm_num);have hN:w 0=1:=Q6 (by change 1-(0:J1)/2=1;norm_num);have hU:∀ p:X×S1,PN (p,0)=zc r:=fun⟨x,z⟩=>by change C.P (x,q6 (d 0,z))=zc r;rw[hM,z08,lb x]
 have hV:∀ p:X×S1,PS (p,0)=zc r:=fun⟨x,z⟩=>by change b.val x*C.P (x,q6 (w 0,z))*b.inv x=zc r;rw[hN,z0s,hR x]
 have hC:d 1=w 1:=by apply Q6;change(1:J1)/2=1-(1:J1)/2;ring
 let y:G2 (X×S1) (r+r):=GN.comp ⟨fun p=>(p,1),Jl.prodMk Jh⟩;let FM:G2 (X×S1) (r+r):=(GM.comp ⟨fun p=>(p,1),Jl.prodMk Jh⟩).mul (b.comp fst);have hW:∀ p:X×S1,y.val p*C.P (p.1,q6 (d 1,p.2))*y.inv p=zc r:=fun p=>(hn p 1).trans (hU p)
 have hX:∀ p:X×S1,FM.val p*C.P (p.1,q6 (d 1,p.2))*FM.inv p=zc r:=fun p=>by
  have h:=(hGM_conj p 1).trans (hV p);dsimp only[PS,coe_mk] at h;rw[<- hC] at h;change GM.val (p,1)*b.val p.1*C.P (p.1,q6 (d 1,p.2))*(b.inv p.1*GM.inv (p,1))=zc r
  calc
    GM.val (p,1)*b.val p.1*C.P (p.1,q6 (d 1,p.2))*(b.inv p.1*GM.inv (p,1))
      = GM.val (p,1)*(b.val p.1*C.P (p.1,q6 (d 1,p.2))*b.inv p.1)*GM.inv (p,1):=by
          simp[JB]
    _ = zc r:=h
 let h5:G2 ((X×S1)×J0) (r+r):=GM.mul ((b.comp fst).comp fst)
 have hw:∀(p:X×S1) (s:J0),h5.val (p,s)*C.P (p.1,q6 (w s,p.2))*h5.inv (p,s)=zc r:=fun p s=>by
  have h:=(hGM_conj p s).trans (hV p);dsimp only[PS,coe_mk] at h;change GM.val (p,s)*b.val p.1*C.P (p.1,q6 (w s,p.2))*(b.inv p.1*GM.inv (p,s))=zc r
  calc
    _ = GM.val (p,s)*(b.val p.1*C.P (p.1,q6 (w s,p.2))*b.inv p.1)*GM.inv (p,s):=by simp[JB]
    _ = zc r:=h
 let T:G2 (X×S1) (r+r):=FM.mul y.symm
 have S:∀ p:X×S1,T.val p*zc r=zc r*T.val p:=fun p=>by
  have h1:T.val p*zc r*T.inv p=zc r:=by
    change(FM.val p*y.inv p)*zc r*(y.val p*FM.inv p)=zc r
    calc
      _ = FM.val p*(y.inv p*(y.val p*C.P (p.1,q6 (d 1,p.2))*y.inv p)*y.val p)*FM.inv p:=by rw[hW p];simp[JB]
      _ = FM.val p*((y.inv p*y.val p)*C.P (p.1,q6 (d 1,p.2))*(y.inv p*y.val p))*FM.inv p:=by simp[JB]
      _ = zc r:=by rw[y.inv_mul,Ut,Us,hX p]
  calc
    T.val p*zc r=(T.val p*zc r*T.inv p)*T.val p:=by rw[JB,T.inv_mul,Us]
    _ = zc r*T.val p:=by rw[h1]
 have k:∀ p:X×S1,T.inv p*zc r=zc r*T.inv p:=fun p=>by
  calc
    T.inv p*zc r=T.inv p*(zc r*T.val p)*T.inv p:=by simp[JB,T.mul_inv]
    _ = (T.inv p*T.val p)*zc r*T.inv p:=by rw[<- S p];simp[JB]
    _ = zc r*T.inv p:=by rw[T.inv_mul,Ut]
 let hd (A:Ja (O (r+r)) (O (r+r)) J):J2 r:=Je fun i j=>A (J3 (inl i)) (J3 (inl j))
 have g:∀(A:Ja (O (r+r)) (O (r+r)) J),A*zc r=zc r*A ->
    zc r*A=zs (hd A) 0 0 0:=fun A hA=>by
  have hI:∀(M:Ja (O (r+r)) (O (r+r)) J) (i j:O r),(zc r*M) (J3 (inl i)) (J3 (inl j))=M (J3 (inl i)) (J3 (inl j))/\(zc r*M) (J3 (inl i)) (J3 (inr j))=M (J3 (inl i)) (J3 (inr j))/\(M*zc r) (J3 (inl i)) (J3 (inr j))=0/\(zc r*M) (J3 (inr i)) (J3 (inl j))=0 /\
      (zc r*M) (J3 (inr i)) (J3 (inr j))=0:=fun M i j=>by
    simp only[JC,<- J3.sum_comp,Qo,zc,ye,yW,yX,wj,JI,Ux,Uw,Qh,Uu,JF,ite_mul,Ut,Qi,Qd,UN,and_self]
  ext u v;obtain⟨su,rfl⟩:=(J3 (m:=r) (n:=r)).surjective u;obtain⟨sv,rfl⟩:=(J3 (m:=r) (n:=r)).surjective v;rcases su with i | i <;> rcases sv with j | j
  . rw[ye];exact(hI A i j).1
  . rw[yW,JI,<- hA];exact(hI A i j).2.2.1
  . rw[yX,JI];exact(hI A i j).2.2.2.1
  . rw[wj,JI];exact(hI A i j).2.2.2.2
 have ho:∀ {A B:J2 r},zs A (0:J2 r) 0 0=zs B 0 0 0->A=B:=fun h=>by ext i j;have h':=QU (QU h (J3 (inl i))) (J3 (inl j));rw[ye,ye] at h';exact h'
 have W:zc r*zc r=zc r:=by dsimp only[zc];rw[zI];simp
 let f:G2 (X×S1) r:=
  ⟨⟨fun p=>hd (T.val p),by rw[z2];intro i j;exact(z2.mp T.val.continuous) _ _⟩,
   ⟨fun p=>hd (T.inv p),by rw[z2];intro i j;exact(z2.mp T.inv.continuous) _ _⟩,
   fun p=>ho (by
     have h:=congrArg₂ (·*·) (g (T.val p) (S p)) (g (T.inv p) (k p));rw[zI] at h;simp only[JT,JU,Uu] at h
     exact h.symm.trans (by
       calc
         zc r*T.val p*(zc r*T.inv p)=zc r*(T.val p*zc r)*T.inv p:=by simp[JB]
         _ = (zc r*zc r)*(T.val p*T.inv p):=by rw[S p];simp[JB]
         _ = zc r:=by rw[W,T.mul_inv,Us])),
   fun p=>ho (by
     have h:=congrArg₂ (·*·) (g (T.inv p) (k p)) (g (T.val p) (S p));rw[zI] at h;simp only[JT,JU,Uu] at h
     exact h.symm.trans (by
       calc
         zc r*T.inv p*(zc r*T.val p)=zc r*(T.inv p*zc r)*T.val p:=by simp[JB]
         _ = (zc r*zc r)*(T.inv p*T.val p):=by rw[k p];simp[JB]
         _ = zc r:=by rw[W,T.inv_mul,Us]))⟩
 have lj:∀(t:J0) (p:X×S1),
    qu t (f.val p) (f.inv p)*zc r*T.val p=zS t (f.val p) (f.inv p)*zc r:=fun t p=>by
  rw[JB,g (T.val p) (S p)];change qu t (f.val p) (f.inv p)*zs (f.val p) 0 0 0=zS t (f.val p) (f.inv p)*zc r;dsimp only[qu,zS,zc];rw[zI,zI];simp only[JT,Uu,JD,f.inv_mul,JS,JR]
 have hY:∀(t:J0) (p:X×S1),
    T.inv p*zc r*q4 t (f.val p) (f.inv p)=zc r*zG t (f.val p) (f.inv p):=fun t p=>by
  rw[k p,g (T.inv p) (k p)];change zs (f.inv p) 0 0 0*q4 t (f.val p) (f.inv p)=zc r*zG t (f.val p) (f.inv p);dsimp only[q4,zG,zc];rw[zI,zI];simp only[JU,JE,f.inv_mul,JS,JR]
 let sN (t:J0):J0:=⟨min 1 (2*(t:J1)),⟨le_min zero_le_one (by linarith [t.2.1]),min_le_left _ _⟩⟩;let sS (t:J0):J0:=⟨min 1 (2-2*(t:J1)),⟨le_min zero_le_one (by linarith [t.2.2]),min_le_left _ _⟩⟩;have hh:Continuous sN:=(Jh.min (Jh.mul Ji)).subtype_mk _;have hi:Continuous sS:=(Jh.min (Jh.sub (Jh.mul Ji))).subtype_mk _;have hZ:∀ t:J0,(t:J1)<=1/2->d (sN t)=t:=fun t ht=>Q6 (by change min (1:J1) (2*(t:J1))/2=(t:J1);rw[min_eq_right (by linarith)];ring)
 have l0:∀ t:J0,1/2<=(t:J1)->w (sS t)=t:=fun t ht=>Q6 (by change 1-min (1:J1) (2-2*(t:J1))/2=(t:J1);rw[min_eq_right (by linarith)];ring)
 have hj:∀ t:J0,(t:J1)=1/2->sN t=1:=fun t ht=>Q6 (by change min (1:J1) (2*(t:J1))=1;rw[ht];norm_num)
 have hk:∀ t:J0,(t:J1)=1/2->sS t=1:=fun t ht=>Q6 (by change min (1:J1) (2-2*(t:J1))=1;rw[ht];norm_num)
 have hJ:sN 0=0:=Q6 (by change min (1:J1) (2*0)=0;norm_num);have hK:sS 1=0:=Q6 (by change min (1:J1) (2-2*1)=0;norm_num);let h9:X×J0×S1->Ja (O (r+r)) (O (r+r)) J:=fun p=>GN.inv ((p.1,p.2.2),sN p.2.1)*zc r*zG p.2.1 (f.val (p.1,p.2.2)) (f.inv (p.1,p.2.2))
 let h3:X×J0×S1->Ja (O (r+r)) (O (r+r)) J:=fun p=>h5.inv ((p.1,p.2.2),sS p.2.1)*zc r*q4 p.2.1 (f.val (p.1,p.2.2)) (f.inv (p.1,p.2.2))
 let ha:X×J0×S1->Ja (O (r+r)) (O (r+r)) J:=fun p=>zS p.2.1 (f.val (p.1,p.2.2)) (f.inv (p.1,p.2.2))*zc r*GN.val ((p.1,p.2.2),sN p.2.1)
 let h4:X×J0×S1->Ja (O (r+r)) (O (r+r)) J:=fun p=>qu p.2.1 (f.val (p.1,p.2.2)) (f.inv (p.1,p.2.2))*zc r*h5.val ((p.1,p.2.2),sS p.2.1)
 have hE:∀ p:X×J0×S1,(p.2.1:J1)=1/2->h9 p=h3 p:=fun⟨x,t,z⟩ ht=>by dsimp only[h9,h3];rw[hj t ht,hk t ht];have hF:h5.inv ((x,z),1)=y.inv (x,z)*T.inv (x,z):=(by change FM.inv (x,z)=y.inv (x,z)*(y.val (x,z)*FM.inv (x,z));rw[<- JB,y.inv_mul,Ut]);rw[hF,show GN.inv ((x,z),1)=y.inv (x,z) from rfl,JB (y.inv (x,z)),<- hY t (x,z)];simp[JB]
 have hG:∀ p:X×J0×S1,(p.2.1:J1)=1/2->ha p=h4 p:=fun⟨x,t,z⟩ ht=>by dsimp only[ha,h4];rw[hj t ht,hk t ht];have l9:h5.val ((x,z),1)=T.val (x,z)*y.val (x,z):=(by change FM.val (x,z)=(FM.val (x,z)*y.inv (x,z))*y.val (x,z);rw[JB,y.inv_mul,Us]);rw[l9,show GN.val ((x,z),1)=y.val (x,z) from rfl,<- lj t (x,z)];simp[JB]
 have hb:∀(hu hv:X×J0×S1->Ja (O (r+r)) (O (r+r)) J),Continuous hu->Continuous hv->(∀ p,(p.2.1:J1)=1/2->hu p=hv p) ->
    Continuous (fun p=>if (p.2.1:J1)<=1/2 then hu p else hv p):=fun hu hv h1 h2 lo=>by
  let l1:Set (X×J0×S1):={p | (p.2.1:J1)<=1/2};let l2:Set (X×J0×S1):={p | 1/2<=(p.2.1:J1)};have lk:Jc l1:=Ub (Ji.comp (Jj.comp Jk)) Jh;have ll:Jc l2:=Ub Jh (Ji.comp (Jj.comp Jk));have lc:l1 ∪ l2=Set.univ:=(by ext p;simpa[l1,l2] using Uj (p.2.1:J1) (1/2));rw[<- continuousOn_univ,<- lc]
  exact VL (h1.continuousOn.congr fun p hp=>Ud hp)
    (h2.continuousOn.congr fun p hp=>by split_ifs with lq;exact lo p (Uh lq hp);rfl) lk ll
 have hf:Continuous (fun p:X×J0×S1=>p.2.1):=Jj.comp Jk;have h0:Continuous (fun p:X×J0×S1=>(p.1,p.2.2)):=Jj.prodMk (Jk.comp Jk);let H:=fun p=>if (p.2.1:J1)<=1/2 then h9 p else h3 p
 let Q:=fun p=>if (p.2.1:J1)<=1/2 then ha p else h4 p
 have hr:Continuous H:=hb h9 h3
  (zb (zb (GN.inv.continuous.comp (h0.prodMk (hh.comp hf))) Jh) (y8 hf (f.val.continuous.comp h0) (f.inv.continuous.comp h0)))
  (zb (zb (h5.inv.continuous.comp (h0.prodMk (hi.comp hf))) Jh) (wp hf (f.val.continuous.comp h0) (f.inv.continuous.comp h0))) hE
 have hs:Continuous Q:=hb ha h4
  (zb (zb (ym hf (f.val.continuous.comp h0) (f.inv.continuous.comp h0)) Jh) (GN.val.continuous.comp (h0.prodMk (hh.comp hf))))
  (zb (zb (wK hf (f.val.continuous.comp h0) (f.inv.continuous.comp h0)) Jh) (h5.val.continuous.comp (h0.prodMk (hi.comp hf)))) hG
 have hO:∀ p,GN.inv (p,0)=1:=fun p=>by calc _ = GN.val (p,0)*GN.inv (p,0):=by rw[l7 p,Ut]
  _ = 1:=GN.mul_inv (p,0)
 have hP:∀ p,GM.inv (p,0)=1:=fun p=>by calc _ = GM.val (p,0)*GM.inv (p,0):=by rw[hGM0 p,Ut]
  _ = 1:=GM.mul_inv (p,0)
 let U:C(X×S2,Ja (O (r+r)) (O (r+r)) J):=wZ ⟨H,hr⟩
  (fun x h7 h8=>by
    have h:∀ z,H (x,(0,z))=zc r:=fun z=>by dsimp only[H,h9];rw[Ud (by norm_num:((0:J0):J1)<=1/2),hJ,hO];simp[zG,vU,vV,qS]
    exact(h h7).trans (h h8).symm)
  (fun x h7 h8=>by
    have h:∀ z,H (x,(1,z))=b.inv x*zc r*zs 0 (1:J2 r) (-1) 0:=fun z=>by dsimp only[H,h3];rw[Ue (by norm_num:¬ ((1:J0):J1)<=1/2),hK];change(b.inv x*GM.inv ((x,z),0))*zc r*_ = _;rw[hP,Us];simp[q4,jm,jn]
    exact(h h7).trans (h h8).symm)
 let V:C(X×S2,Ja (O (r+r)) (O (r+r)) J):=wZ ⟨Q,hs⟩
  (fun x h7 h8=>by
    have h:∀ z,Q (x,(0,z))=zc r:=fun z=>by dsimp only[Q,ha];rw[Ud (by norm_num:((0:J0):J1)<=1/2),hJ,l7];simp[zS,vU,vV,qS]
    exact(h h7).trans (h h8).symm)
  (fun x h7 h8=>by
    have h:∀ z,Q (x,(1,z))=zs 0 (-1:J2 r) 1 0*zc r*b.val x:=fun z=>by dsimp only[Q,h4];rw[Ue (by norm_num:¬ ((1:J0):J1)<=1/2),hK];change _*zc r*(GM.val ((x,z),0)*b.val x)=_;rw[hGM0,Ut];simp[qu,jm,jn]
    exact(h h7).trans (h h8).symm)
 have hl:∀(G Ginv E Einv M:Ja (O (r+r)) (O (r+r)) J),Ginv*G=1->Einv*E=1->G*M*Ginv=zc r ->
    (Ginv*zc r*Einv)*(E*zc r*G)=M:=fun G Ginv E Einv M l3 lp la=>by
  calc
    _ = Ginv*zc r*(Einv*E)*zc r*G:=by simp[JB]
    _ = Ginv*(zc r*zc r)*G:=by rw[lp,Us];simp[JB]
    _ = (Ginv*G)*M*(Ginv*G):=by rw[W,<- la];simp[JB]
    _ = M:=by rw[l3,Ut,Us]
 have hm:∀(G Ginv E Einv:Ja (O (r+r)) (O (r+r)) J),
    G*Ginv=1->(E*zc r*G)*(Ginv*zc r*Einv)=E*zc r*Einv:=fun G Ginv E Einv l3=>by
  calc
    _ = E*zc r*(G*Ginv)*zc r*Einv:=by simp[JB]
    _ = E*(zc r*zc r)*Einv:=by rw[l3,Us];simp[JB]
    _ = _:=by rw[W]
 have hy:IE C (zj f):=⟨U,V,fun⟨x,q⟩=>by
  rcases zV q with ⟨t,z,rfl⟩;change H (x,(t,z))*Q (x,(t,z))=C.P (x,q6 (t,z));dsimp only[H,Q];split_ifs with ht
  . exact hl _ _ _ _ _ (GN.inv_mul _) (yu t (f.mul_inv _) (f.inv_mul _)) (by
      have h:=(hn (x,z) (sN t)).trans (hU (x,z));change GN.val _*C.P (x,q6 (d (sN t),z))*GN.inv _ = _ at h;rwa[hZ t ht] at h)
  . exact hl _ _ _ _ _ (h5.inv_mul _) (vG t (f.mul_inv _) (f.inv_mul _)) (by
      have h:=hw (x,z) (sS t);rwa[l0 t (Ui ht)] at h),
  fun⟨x,q⟩=>by
  rcases zV q with ⟨t,z,rfl⟩;change Q (x,(t,z))*H (x,(t,z))=zu t (f.val (x,z)) (f.inv (x,z));dsimp only[H,Q];split_ifs with ht
  . exact(hm _ _ _ _ (GN.mul_inv _)).trans (ys t (f.mul_inv _))
  . exact(hm _ _ _ _ (h5.mul_inv _)).trans (wT t (f.inv_mul _))⟩
 refine ⟨r,f,B,?_⟩;have lm:K.e D=K.e A+K.l fst (K.e B):=(by dsimp only[D];rw[K.k2,K.k8]);have ln:K.e C=K.e (zj f):=K.T hy;linear_combination -lm-lg+ln
lemma jI {X E S:Type}[J5 X][J5 E][J5 S](d:E) (mk:C(X×J0×E,S)) (h:∀ x e,mk (x,0,e)=mk (x,0,d)) (m:∀ x e,mk (x,1,e)=mk (x,1,d)) {r:ℕ}(c a:G2 (X×E) r) (U V:C(S,Ja (O (r+r)) (O (r+r)) J)) (g:∀ x t e,U (mk (x,t,e))*V (mk (x,t,e))=zu t (c.val (x,e)) (c.inv (x,e))) (f:∀ x t e,V (mk (x,t,e))*U (mk (x,t,e))=zu t (a.val (x,e)) (a.inv (x,e))):∃ (ML MR:G2 X r) (H:G2 ((X×E)×J0) r),(∀ p,H.val (p,0)=c.val p)/\(∀ p,H.val (p,1)=ML.val p.1*a.val p*MR.val p.1):=by
 have h4:zc r*zc r=zc r:=by dsimp only[zc];rw[zI];simp
 let R (x:X) (t:J0) (z:E):=zG t (c.val (x,z)) (c.inv (x,z))*U (mk (x,t,z))*zS t (a.val (x,z)) (a.inv (x,z));let W (x:X) (t:J0) (z:E):=zG t (a.val (x,z)) (a.inv (x,z))*V (mk (x,t,z))*zS t (c.val (x,z)) (c.inv (x,z));let n (x:X) (t:J0) (z:E):=q4 t (c.val (x,z)) (c.inv (x,z))*U (mk (x,t,z))*qu t (a.val (x,z)) (a.inv (x,z));let h5 (x:X) (t:J0) (z:E):=q4 t (a.val (x,z)) (a.inv (x,z))*V (mk (x,t,z))*qu t (c.val (x,z)) (c.inv (x,z))
 have hk:∀ {E1 E1i E2 E2i U0 V0:Ja (O (r+r)) (O (r+r)) J},E1*E1i=1->E1i*E1=1->E2*E2i=1->E2i*E2=1->U0*V0=E1*zc r*E1i->V0*U0=E2*zc r*E2i ->
     (E1i*U0*E2)*(E2i*V0*E1)=zc r/\(E2i*V0*E1)*(E1i*U0*E2)=zc r:=by
   intro E1 E1i E2 E2i U0 V0 hH hI hJ hK h1 h2
   have hl:∀(A Ai B Bi X Y:Ja (O (r+r)) (O (r+r)) J),Ai*A=1->B*Bi=1->X*Y=A*zc r*Ai->(Ai*X*B)*(Bi*Y*A)=zc r:=
     fun A Ai B Bi X Y hL hb hM=>by
       calc
         _ = Ai*X*(B*Bi)*Y*A:=by simp[JB]
         _ = (Ai*A)*zc r*(Ai*A):=by rw[hb,Us];simp only[JB];rw[<- JB X,hM];simp[JB]
         _ = zc r:=by rw[hL,Ut,Us]
   exact ⟨hl _ _ _ _ _ _ hI hJ h1,hl _ _ _ _ _ _ hK hH h2⟩
 have h6:∀ x t z,R x t z*W x t z=zc r/\W x t z*R x t z=zc r:=fun x t z=>hk (yK t (c.mul_inv _) (c.inv_mul _)) (yu t (c.mul_inv _) (c.inv_mul _))
     (yK t (a.mul_inv _) (a.inv_mul _)) (yu t (a.mul_inv _) (a.inv_mul _))
     ((g x t z).trans (ys t (c.mul_inv _)).symm)
     ((f x t z).trans (ys t (a.mul_inv _)).symm)
 have h0:∀ x t z,n x t z*h5 x t z=zc r/\h5 x t z*n x t z=zc r:=fun x t z=>hk (vF t (c.mul_inv _) (c.inv_mul _)) (vG t (c.mul_inv _) (c.inv_mul _))
     (vF t (a.mul_inv _) (a.inv_mul _)) (vG t (a.mul_inv _) (a.inv_mul _))
     ((g x t z).trans (wT t (c.inv_mul _)).symm)
     ((f x t z).trans (wT t (a.inv_mul _)).symm)
 let w (M:Ja (O (r+r)) (O (r+r)) J):J2 r:=Je fun i j=>M (J3 (inl i)) (J3 (inl j))
 have h7:∀ A B:Ja (O (r+r)) (O (r+r)) J,w (A*zc r*B)=w A*w B:=fun A B=>by
   ext i j;dsimp only[w,of_apply];rw[JC,JC,<- J3.sum_comp,Qo]
   have hB:∀ u v:O (r+r),(A*zc r) u v=
       match J3.symm v with | inl b=>A u (J3 (inl b)) | inr _=>0:=fun u v=>by
     rw[JC,<- J3.sum_comp,Qo];obtain⟨sv,rfl⟩:=J3.surjective v;rcases sv with b | b
     . simp only[zc,ye,yX,JI,Uw,Qh,Uu,JF,mul_ite,Us,Qj,Qd,UN,JX]
     . simp only[zc,yW,wj,JI,Uw,Qh,Uu,JX]
   simp only[hB,JX,Ux,Qh,Uu];rfl
 have hi:w (zc r)=1:=by ext i j;dsimp only[w,of_apply,zc];rw[ye]
 have h8:∀ M N:Ja (O (r+r)) (O (r+r)) J,M*N=zc r->N*M=zc r->w M*w N=1/\w N*w M=1:=fun M N hs ht=>
   ⟨by rw[<- h7 M N,show M*zc r*N=zc r by
         calc
           M*zc r*N=M*(N*M)*N:=by rw[<- ht]
           _ = (M*N)*(M*N):=by simp[JB]
           _ = zc r:=by rw[hs,h4],hi],
    by rw[<- h7 N M,show N*zc r*M=zc r by
         calc
           N*zc r*M=N*(M*N)*M:=by rw[<- hs]
           _ = (N*M)*(N*M):=by simp[JB]
           _ = zc r:=by rw[ht,h4],hi]⟩
 have hu:∀ x t z,w (n x t z)*a.val (x,z)=c.val (x,z)*w (R x t z):=fun x t z=>by
   have h1:=vh t (c.mul_inv (x,z)) (c.inv_mul (x,z))
   have h2:zG t (a.val (x,z)) (a.inv (x,z))*qu t (a.val (x,z)) (a.inv (x,z))=
       zs (a.inv (x,z)) 0 0 (a.val (x,z)):=by
     have hC:=vh t (a.mul_inv (x,z)) (a.inv_mul (x,z));have hv:zs (a.val (x,z)) 0 0 (a.inv (x,z))*zs (a.inv (x,z)) 0 0 (a.val (x,z))=1:=(by rw[zI,<- qS];simp[a.mul_inv,a.inv_mul])
     calc
       _ = _*(zs (a.val (x,z)) 0 0 (a.inv (x,z))*zs (a.inv (x,z)) 0 0 (a.val (x,z))):=by rw[hv,Us]
       _ = zG t (a.val (x,z)) (a.inv (x,z)) *
             (qu t (a.val (x,z)) (a.inv (x,z))*q4 t (a.val (x,z)) (a.inv (x,z))) *
             zS t (a.val (x,z)) (a.inv (x,z))*zs (a.inv (x,z)) 0 0 (a.val (x,z)):=by rw[<- hC];simp[JB]
       _ = _:=by rw[vF t (a.mul_inv _) (a.inv_mul _),Us,yu t (a.mul_inv _) (a.inv_mul _),Ut]
   have hp:n x t z=zs (c.val (x,z)) 0 0 (c.inv (x,z))*R x t z *
       zs (a.inv (x,z)) 0 0 (a.val (x,z)):=by
     dsimp only[n,R]
     calc
       _ = q4 t (c.val (x,z)) (c.inv (x,z)) *
              (zS t (c.val (x,z)) (c.inv (x,z))*zG t (c.val (x,z)) (c.inv (x,z))) *
              U (mk (x,t,z)) *
              (zS t (a.val (x,z)) (a.inv (x,z))*zG t (a.val (x,z)) (a.inv (x,z))) *
              qu t (a.val (x,z)) (a.inv (x,z)):=by
             rw[yK t (c.mul_inv _) (c.inv_mul _),yK t (a.mul_inv _) (a.inv_mul _),Us,Us]
       _ = (q4 t (c.val (x,z)) (c.inv (x,z))*zS t (c.val (x,z)) (c.inv (x,z))) *
             (zG t (c.val (x,z)) (c.inv (x,z))*U (mk (x,t,z))*zS t (a.val (x,z)) (a.inv (x,z))) *
             (zG t (a.val (x,z)) (a.inv (x,z))*qu t (a.val (x,z)) (a.inv (x,z))):=by simp[JB]
       _ = _:=by rw[h1,h2]
   have hj:∀(A D E F:J2 r) (B:Ja (O (r+r)) (O (r+r)) J),
       w (zs A 0 0 D*B*zs E 0 0 F)=A*w B*E:=fun A D E F B=>by
     ext i j;dsimp only[w,of_apply];rw[JC,JC,<- J3.sum_comp,Qo];simp only[yX,JI,Uw,Qh,Uu];refine Qc rfl fun k _=>?_
     rw[JC,JC,<- J3.sum_comp,Qo];simp only[ye,yW,JI,Ux,Qh,Uu];rfl
   have ho:=QT w hp;rw[hj] at ho;rw[ho,JB,a.inv_mul,Us]
 have Q:∀ {Y:Type} [J5 Y] {F:Y->Ja (O (r+r)) (O (r+r)) J},
     Continuous F->Continuous (fun y=>w (F y)):=fun hF=>by
   rw[z2];intro i j;exact(z2.mp hF) _ _
 have hm:Continuous (fun q:(X×E)×J0=>mk (q.1.1,q.2,q.1.2)):=mk.continuous.comp ((Jj.comp Jj).prodMk (Jk.prodMk (Jk.comp Jj)));have P:=fun x t z=>h8 _ _ (h6 x t z).1 (h6 x t z).2
 have hn:=fun x t z=>h8 _ _ (h0 x t z).1 (h0 x t z).2
 have ha:∀ x z,R x 0 z=R x 0 d:=fun x z=>by dsimp only[R];simp[zG,zS,vU,vV,qS,h]
 have hc:∀ x z,n x 1 z=n x 1 d:=fun x z=>by dsimp only[n];simp[q4,qu,jm,jn,m]
 have hd:Continuous (Prod.fst:(X×E)×J0->X×E):=Jj;have he:=c.val.continuous.comp hd;have hf:=c.inv.continuous.comp hd;have hg:=a.val.continuous.comp hd;have hh:=a.inv.continuous.comp hd;have hq:=U.continuous.comp hm;have hr:=V.continuous.comp hm
 let Ap:G2 ((X×E)×J0) r:=⟨⟨fun q=>w (R q.1.1 q.2 q.1.2),Q (zb (zb (y8 Jk he hf) hq) (ym Jk hg hh))⟩,
    ⟨fun q=>w (W q.1.1 q.2 q.1.2),Q (zb (zb (y8 Jk hg hh) hr) (ym Jk he hf))⟩,
    fun q=>(P q.1.1 q.2 q.1.2).1,fun q=>(P q.1.1 q.2 q.1.2).2⟩
 let Am:G2 ((X×E)×J0) r:=⟨⟨fun q=>w (n q.1.1 q.2 q.1.2),Q (zb (zb (wp Jk he hf) hq) (wK Jk hg hh))⟩,
    ⟨fun q=>w (h5 q.1.1 q.2 q.1.2),Q (zb (zb (wp Jk hg hh) hr) (wK Jk he hf))⟩,
    fun q=>(hn q.1.1 q.2 q.1.2).1,fun q=>(hn q.1.1 q.2 q.1.2).2⟩
 let h9:C(J0,J0):=
   ⟨fun s=>⟨(1+s.1)/2,by constructor <;> linarith [s.2.1,s.2.2]⟩,
     ((Jh.add Ji).div_const 2).subtype_mk fun s=>by dsimp;constructor <;> linarith [s.2.1,s.2.2]⟩
 let h3:C(J0,J0):=
   ⟨fun s=>⟨(1-s.1)/2,by constructor <;> linarith [s.2.1,s.2.2]⟩,
     ((Jh.sub Ji).div_const 2).subtype_mk fun s=>by dsimp;constructor <;> linarith [s.2.1,s.2.2]⟩
 let H:G2 ((X×E)×J0) r:=((Am.comp ⟨fun q=>(q.1,h9 q.2),Jj.prodMk (h9.continuous.comp Jk)⟩).mul (a.comp fst)).mul
     (Ap.symm.comp ⟨fun q=>(q.1,h3 q.2),Jj.prodMk (h3.continuous.comp Jk)⟩)
 let ML:G2 X r:=Am.comp ⟨fun x=>((x,d),1),(Jl.prodMk Jh).prodMk Jh⟩;let MR:G2 X r:=Ap.symm.comp ⟨fun x=>((x,d),0),(Jl.prodMk Jh).prodMk Jh⟩;refine ⟨ML,MR,H,fun⟨x,z⟩=>?_,fun⟨x,z⟩=>?_⟩
 . have hG:h9 0=h3 0:=Q6 (by change(1+(0:J1))/2=(1-(0:J1))/2;ring);change w (n x (h9 0) z)*a.val (x,z)*w (W x (h3 0) z)=c.val (x,z);rw[hG,hu x (h3 0) z,JB,(P x (h3 0) z).1,Us]
 . have hw:h9 1=1:=Q6 (by change(1+(1:J1))/2=1;ring)
   have hx:h3 1=0:=Q6 (by change(1-(1:J1))/2=0;ring);change w (n x (h9 1) z)*a.val (x,z)*w (W x (h3 1) z)=w (n x 1 d)*a.val (x,z)*w (W x 0 d);rw[hw,hx,hc x z]
   have hy:w (W x 0 z)=w (W x 0 d):=by
     calc
       w (W x 0 z)=w (W x 0 d)*(w (R x 0 d)*w (W x 0 z)):=by
           rw[<- JB,(P x 0 d).2,Ut]
       _ = w (W x 0 d):=by rw[<- ha x z,(P x 0 z).1,Us]
   rw[hy]
lemma jF {X:Type}[J5 X][J6 X][J7 X] {r:ℕ}(a b:G2 (X×S1) r) (h:IE (zj a) (zj b)):∃ (ML MR:G2 X r) (H:G2 ((X×S1)×J0) r),(∀ p,H.val (p,0)=a.val p)/\(∀ p,H.val (p,1)=ML.val p.1*b.val p*MR.val p.1):=by
 rcases h with ⟨U,V,c,d⟩
 exact jI yz ⟨fun p=>(p.1,q6 p.2),Jj.prodMk (q6.continuous.comp Jk)⟩
  (fun _ _=>by simp[z08]) (fun _ _=>by simp[z0s]) a b U V
  (fun x t z=>c (x,q6 (t,z))) (fun x t z=>d (x,q6 (t,z)))
end
section
open scoped Matrix unitInterval
open MeasureTheory
def zy (f:J1->J):J:=((2*pi)⁻¹:J1)•∫ θ in (0:J1)..(2*pi),f θ
def zW {m n:ℕ}(F:J1->Ja (O m) (O n) J):Ja (O m) (O n) J:=Je fun i j=>zy (fun a=>F a i j)
lemma yH:(0:J1)<2*pi:=by positivity
lemma wG:(2*pi:J1)≠0:=yH.ne'
lemma v2 (c:J):zy (fun _=>c)=c:=by dsimp only[zy];rw[Yr,UD,QF,Ul wG,QG]
lemma vX:zy (fun _=>0)=0:=by rw[v2]
lemma kl {f g:J1->J}(a:Continuous f) (b:Continuous g):zy (fun θ=>f θ+g θ)=zy f+zy g:=by dsimp only[zy];rw[Ys (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),QJ]
lemma wV {f g:J1->J}(a:Continuous f) (b:Continuous g):zy (fun θ=>f θ-g θ)=zy f-zy g:=by dsimp only[zy];rw[Yt (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),smul_sub]
lemma yO (c:J) (f:J1->J):zy (fun θ=>c*f θ)=c*zy f:=by dsimp only[zy];rw[intervalIntegral.integral_const_mul,Y1,Y1];ring
lemma y4 (f:J1->J) (c:J):zy (fun θ=>f θ*c)=zy f*c:=by dsimp only[zy];rw[Yu,Y1,Y1];ring
lemma yv {ι:Type*}(s:Finset ι) (f:ι->J1->J) (a:∀ i∈s,Continuous (f i)):zy (fun θ=>∑ i∈s,f i θ)=∑ i∈s,zy (f i):=by dsimp only[zy];rw[intervalIntegral.integral_finsetSum (fun i b=>(a i b).intervalIntegrable _ _),Qk]
lemma w8 {f g:J1->J}(h:∀ θ,f θ=g θ):zy f=zy g:=by congr 1;exact funext h
lemma xr {f:J1->J} {C:J1}(c:∀ θ,‖f θ‖<=C):‖zy f‖<=C:=by
 dsimp only[zy];rw[QB,Qq (V2.mpr yH.le)]
 have d:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*pi)
  (f:=f) (C:=C) (fun θ _=>c θ)
 rw[UD,abs_of_pos yH] at d
 calc
  (2*pi)⁻¹*‖∫ θ in (0:J1)..(2*pi),f θ‖
    <= (2*pi)⁻¹*(C*(2*pi)):=mul_le_mul_of_nonneg_left d (V2.mpr yH.le)
  _ = C:=by field_simp[wG]
lemma wB {Y:Type}[J5 Y] {f:Y->J1->J}(a:Continuous (Function.uncurry f)):Continuous (fun y=>zy (f y)):=by change Continuous (fun y=>(2*pi)⁻¹•∫ θ in (0:J1)..(2*pi),f y θ);exact(Jh:Continuous fun _:Y=>(2*pi)⁻¹).smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' a 0 (2*pi))
lemma xs {Y:Type}[J5 Y] {m n:ℕ} {F:Y->J1->Ja (O m) (O n) J}(a:Continuous (Function.uncurry F)):Continuous (fun y=>zW (F y)):=by rw[z2];intro i j;exact wB ((z2.mp a) i j)
lemma yy {m n k:ℕ}(A:Ja (O m) (O n) J) {F:J1->Ja (O n) (O k) J}(a:Continuous F):A*zW F=zW (fun θ=>A*F θ):=by
 ext i j;simp only[JC,zW,JG];symm;rw[yv univ (fun l θ=>A i l*F θ l j) (fun l _=>Jh.mul ((z2.mp a) l j))];refine Qc rfl fun l _=>yO (A i l) (fun θ=>F θ l j)
lemma wo {m n k:ℕ} {F:J1->Ja (O m) (O n) J}(a:Continuous F) (B:Ja (O n) (O k) J):zW F*B=zW (fun θ=>F θ*B):=by
 ext i j;simp only[JC,zW,JG];symm;rw[yv univ (fun l θ=>F θ i l*B l j) (fun l _=>((z2.mp a) i l).mul Jh)];refine Qc rfl fun l _=>y4 (fun θ=>F θ i l) (B l j)
lemma kT {m n:ℕ} {F G:J1->Ja (O m) (O n) J}(b:Continuous F) (a:Continuous G):zW (fun θ=>F θ+G θ)=zW F+zW G:=by ext i j;simp only[zW,JG,JJ];exact kl ((z2.mp b) i j) ((z2.mp a) i j)
lemma kU {m n:ℕ} {F G:J1->Ja (O m) (O n) J}(b:Continuous F) (a:Continuous G):zW (fun θ=>F θ-G θ)=zW F-zW G:=by ext i j;simp only[zW,JG,JK];exact wV ((z2.mp b) i j) ((z2.mp a) i j)
lemma v3 (k:ℤ) (a:J1):(z5 a:J)^k=exp ((k:J)*((a:J)*Jb)):=by change(exp ((a:J)*Jb))^k=_;rw[<- Ye]
lemma z0P (a b:J1):(z5 (a+b):J)=(z5 a:J)*(z5 b:J):=by change exp (((a+b:J1):J)*Jb)=exp ((a:J)*Jb)*exp ((b:J)*Jb);push_cast;rw[UH,Yf]
lemma ky (a:J1):(z5 (-a):J)=(z5 a:J)⁻¹:=by change exp (((-a:J1):J)*Jb)=(exp ((a:J)*Jb))⁻¹;push_cast;rw[neg_mul,Complex.exp_neg]
lemma vY:Function.Periodic z5 (2*pi):=fun a=>by apply Q6;change exp (((a+2*pi:J1):J)*Jb)=exp ((a:J)*Jb);push_cast;rw[UH,Yf,Complex.exp_two_pi_mul_I,Us]
lemma xl:Surjective z5:=fun z=>by refine ⟨Complex.arg (z:J),?_⟩;apply Q6;have h:=Complex.norm_mul_exp_arg_mul_I (z:J);rw[yr z,Qw,Ut] at h;exact h
lemma wq (k:ℤ):zy (fun a=>(z5 a:J)^k)=if k=0 then 1 else 0:=by
 by_cases f:k=0
 . subst f;simp only[zpow_zero,UN,v2]
 . simp only[f,UO]
   have i:((k:J)*Jb)≠0:=Va (Int.cast_ne_zero.mpr f) Yv;let F:J1->J:=fun a=>((k:J)*Jb)⁻¹*exp ((k:J)*((a:J)*Jb))
   have b:∀ a∈Set.uIcc (0:J1) (2*pi),
     HasDerivAt F ((z5 a:J)^k) a:=fun a _=>by
    have g:HasDerivAt (fun t:J1=>(t:J)) 1 a:=Complex.ofRealCLM.hasDerivAt;have n:HasDerivAt (fun t:J1=>((k:J)*Jb)*(t:J)) ((k:J)*Jb) a:=(by simpa using g.const_mul ((k:J)*Jb));have p:HasDerivAt (fun t:J1=>exp (((k:J)*Jb)*(t:J))) (exp (((k:J)*Jb)*(a:J))*((k:J)*Jb)) a:=n.cexp;have j:=p.const_mul ((k:J)*Jb)⁻¹;have m:(fun t:J1=>((k:J)*Jb)⁻¹*exp (((k:J)*Jb)*(t:J)))=F:=(by ext t;dsimp only[F];congr 2;ring);rw[m] at j
    have h:((k:J)*Jb)⁻¹*(exp (((k:J)*Jb)*(a:J))*((k:J)*Jb))=
      (z5 a:J)^k:=by
     rw[v3];have q:((k:J)*Jb)*(a:J)=(k:J)*((a:J)*Jb):=(by ring);rw[q,mul_left_comm,Ul i,Us]
    rwa[h] at j
   have c:Continuous (fun a:J1=>(z5 a:J)^k):=by
    have:(fun a:J1=>(z5 a:J)^k)=fun(a:J1)=>exp ((k:J)*((a:J)*Jb)):=
     funext (v3 k)
    rw[this];exact Js.comp (Jh.mul (Jr.mul Jh))
   dsimp only[zy];rw[intervalIntegral.integral_eq_sub_of_hasDerivAt b (c.intervalIntegrable _ _)];have d:F (2*pi)=F 0:=by dsimp only[F];congr 1;have g:(k:J)*(((2*pi:J1):J)*Jb)=(k:J)*(2*pi*Jb):=(by push_cast;ring);rw[g,Ye,Complex.exp_two_pi_mul_I,one_zpow];simp
   rw[d,UC,QI]
lemma va {f:J1->J}(b:Function.Periodic f (2*pi)) (a:J1):zy (fun θ=>f (a-θ))=zy f:=by dsimp only[zy];congr 1;rw[intervalIntegral.integral_comp_sub_left f a,UD];have h:=b.intervalIntegral_add_eq (a-2*pi) 0;have c:a-2*pi+2*pi=a:=(by ring);rw[c,Uv] at h;exact h
lemma vw {u:J}(b:‖u‖<1):zy (fun a=>(z5 a:J)/((z5 a:J)-u))=1:=by
 have j:∀ a:J1,1-u*(z5 a:J)⁻¹≠0:=fun a h=>by have W:u*(z5 a:J)⁻¹=1:=(Uq.mp h).symm;have R:‖u*(z5 a:J)⁻¹‖=‖u‖:=(by rw[US,Vs,yr,Vv,Us]);rw[W,QE] at R;linarith
 have k:∀ a:J1,(z5 a:J)/((z5 a:J)-u)=(1-u*(z5 a:J)⁻¹)⁻¹:=fun a=>by have y:(z5 a:J)≠0:=q0 _;have v:(z5 a:J)-u=(z5 a:J)*(1-u*(z5 a:J)⁻¹):=(by rw[UJ,Us,mul_left_comm,Uk y,Us]);rw[v,div_mul_eq_div_div,div_self y,one_div]
 have m:0<1-‖u‖:=sub_pos.mpr b
 have p:∀ K:ℕ,‖zy (fun a=>(z5 a:J)/((z5 a:J)-u))-1‖ <=
   ‖u‖^K/(1-‖u‖):=by
  intro K
  have d:zy (fun a=>∑ n∈range (K+1),u^n*(z5 a:J)^(-(n:ℤ)))=1:=by
   rw[yv]
   . rw[Ql 0]
     . simp[v2]
     . intro n _ D;rw[yO,wq];have z:(-(n:ℤ))≠0:=neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr D);simp[z]
     . intro h;exact absurd (Ve.mpr (Nat.succ_pos K)) h
   . intro n _;have:(fun a:J1=>u^n*(z5 a:J)^(-(n:ℤ)))=fun a=>u^n*((z5 a:J)⁻¹)^n:=(by ext a;rw[zpow_neg,zpow_natCast,Up]);rw[this];exact Jh.mul ((qO.comp zr).pow n)
  have f:Continuous (fun a:J1=>(z5 a:J)/((z5 a:J)-u)):=by
   have:(fun a:J1=>(z5 a:J)/((z5 a:J)-u))=fun a=>(1-u*(z5 a:J)⁻¹)⁻¹:=
     funext k
   rw[this];exact(Jh.sub (Jh.mul (qO.comp zr))).inv₀ j
  have g:Continuous (fun a:J1=>∑ n∈range (K+1),u^n*(z5 a:J)^(-(n:ℤ))):=by
   refine Jp _ fun n _=>?_
   have:(fun a:J1=>u^n*(z5 a:J)^(-(n:ℤ)))=fun a=>u^n*((z5 a:J)⁻¹)^n:=(by ext a;rw[zpow_neg,zpow_natCast,Up]);rw[this];exact Jh.mul ((qO.comp zr).pow n)
  rw[<- d,<- wV f g];refine xr fun a=>?_
  let r:J:=u*(z5 a:J)⁻¹;have c:‖r‖=‖u‖:=(by dsimp only[r];rw[US,Vs,yr,Vv,Us])
  have s:(z5 a:J)/((z5 a:J)-u)-∑ n∈range (K+1),u^n*(z5 a:J)^(-(n:ℤ))=
     r^(K+1)*(1-r)⁻¹:=by
   rw[k a];have t:(∑ n∈range (K+1),r^n)*(1-r)=1-r^(K+1):=(by have h:=geom_sum_mul r (K+1);linear_combination -h)
   have i:∑ n∈range (K+1),u^n*(z5 a:J)^(-(n:ℤ))=
       ∑ n∈range (K+1),r^n:=by
     refine Qc rfl fun n _=>?_
     dsimp only[r];rw[Uo,zpow_neg,zpow_natCast,Up]
   rw[i];have q:1-r≠0:=j a;apply mul_right_cancel₀ q;rw[UI,Ul q,t,Uy,Ul q,Us];ring
  rw[s,US,norm_pow,c,Vs];have w:1-‖u‖<=‖1-r‖:=(by have:=norm_sub_norm_le (1:J) r;rw[QE,c] at this;exact this)
  calc
   ‖u‖^(K+1)*‖1-r‖⁻¹
     <= ‖u‖^(K+1)*(1-‖u‖)⁻¹:=mul_le_mul_of_nonneg_left (inv_anti₀ m w) (pow_nonneg (QC u) _)
   _<=‖u‖^K*(1-‖u‖)⁻¹:=by
       apply mul_le_mul_of_nonneg_right _ (V2.mpr m.le);rw[Vb];exact mul_le_of_le_one_right (pow_nonneg (QC u) K) b.le
   _ = ‖u‖^K/(1-‖u‖):=div_eq_mul_inv _ _
 have x:‖zy (fun a=>(z5 a:J)/((z5 a:J)-u))-1‖<=0:=by have E:Filter.Tendsto (fun K:ℕ=>‖u‖^K/(1-‖u‖)) Filter.atTop (nhds (0/(1-‖u‖))):=(tendsto_pow_atTop_nhds_zero_of_lt_one (QC u) b).div_const (1-‖u‖);rw[zero_div] at E;exact ge_of_tendsto E (Filter.Eventually.of_forall p)
 exact Uq.mp (norm_le_zero_iff.mp x)
lemma jz {u:J}(b:‖u‖<1):zy (fun a=>u/((z5 a:J)-u))=0:=by
 have c:∀ a:J1,(z5 a:J)-u≠0:=fun a h=>by have f:(z5 a:J)=u:=Uq.mp h;have g:=yr (z5 a);rw[f] at g;linarith
 have d:(fun a:J1=>u/((z5 a:J)-u))=
   fun a=>(z5 a:J)/((z5 a:J)-u)-1:=by
  ext a;rw[eq_sub_iff_add_eq,div_add_one (c a)];congr 1;ring
 rw[d,wV _ Jh,vw b,v2,UC];exact(zn.comp zr).div ((zn.comp zr).sub Jh) c
lemma vr {a b c d:J1}(h:a<=b) (g:c<=d) {f:J1->J1->J}(i:ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)):(∫ x in a..b,∫ y in c..d,f x y)=∫ y in c..d,∫ x in a..b,f x y:=by
 simp_rw[Yw h,Yw g]
 have k:Integrable (Function.uncurry f)
   ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))):=by
  rw[Measure.prod_restrict];have j:IsCompact (Set.Icc a b ×ˢ Set.Icc c d):=isCompact_Icc.prod isCompact_Icc;have m:Set.Ioc a b ×ˢ Set.Ioc c d ⊆ Set.Icc a b ×ˢ Set.Icc c d:=Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self;exact(i.integrableOn_compact j).mono_set m
 exact MeasureTheory.integral_integral_swap k
lemma xI {b r₂:J1}(f:0 < b) (d:b<=r₂) {F F':J->J}(c:∀ w:J,b<=‖w‖->‖w‖<=r₂->HasDerivAt F (F' w) w) (i:ContinuousOn F' {w:J | b<=‖w‖/\‖w‖<=r₂}):zy (fun a=>F ((r₂:J)*(z5 a:J)))=zy (fun a=>F ((b:J)*(z5 a:J))):=by
 let g:J1->J1->J:=fun r a=>F ((r:J)*(z5 a:J))
 let h:J1->J1->J:=fun r a=>(z5 a:J)*F' ((r:J)*(z5 a:J))
 have n:∀ r∈Set.Icc b r₂,∀ a:J1,
   b<=‖(r:J)*(z5 a:J)‖/\‖(r:J)*(z5 a:J)‖<=r₂:=fun r k a=>by
  rw[US,UY,Qq (lt_of_lt_of_le f k.1).le,yr,Us];exact k
 have j:ContinuousOn (Function.uncurry h) (Set.Icc b r₂ ×ˢ Set.Icc 0 (2*pi)):=by have h1:Continuous (fun p:J1×J1=>(z5 p.2:J)):=(zn.comp zr).comp Jk;have h2:Continuous (fun p:J1×J1=>(p.1:J)*(z5 p.2:J)):=(Jr.comp Jj).mul h1;refine h1.continuousOn.mul (i.comp h2.continuousOn fun p hp=>n p.1 hp.1 p.2)
 have z:=vr d yH.le j
 have E:∀ r∈Set.Icc b r₂,∫ a in (0:J1)..(2*pi),h r a=0:=fun r k=>by
  have U:0 < r:=lt_of_lt_of_le f k.1;have h6:((r:J)*Jb)≠0:=Va (Vz.mpr U.ne') Yv
  have u:∀ a∈Set.uIcc (0:J1) (2*pi),
    HasDerivAt (fun t:J1=>((r:J)*Jb)⁻¹*g r t) (h r a) a:=fun a _=>by
   have D:=n r k a
   have H:HasDerivAt (fun t:J1=>(r:J)*(z5 t:J))
     ((r:J)*((z5 a:J)*Jb)) a:=by
    have h0:HasDerivAt (fun t:J1=>(t:J)*Jb) Jb a:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=a)).mul_const Jb);have h7:HasDerivAt (fun t:J1=>(z5 t:J)) ((z5 a:J)*Jb) a:=h0.cexp;exact h7.const_mul (r:J)
   have M:=(c _ D.1 D.2).comp a H;have h8:=M.const_mul ((r:J)*Jb)⁻¹
   have v:((r:J)*Jb)⁻¹*(F' ((r:J)*(z5 a:J))*((r:J)*((z5 a:J)*Jb)))=
     h r a:=by
    dsimp only[h]
    calc
     ((r:J)*Jb)⁻¹*(F' ((r:J)*(z5 a:J))*((r:J)*((z5 a:J)*Jb)))
       = (((r:J)*Jb)⁻¹*((r:J)*Jb))*((z5 a:J)*F' ((r:J)*(z5 a:J))):=by ring
     _ = (z5 a:J)*F' ((r:J)*(z5 a:J)):=by rw[Ul h6,Ut]
   rwa[v] at h8
  have y:IntervalIntegrable (h r) volume 0 (2*pi):=(by refine ContinuousOn.intervalIntegrable ?_;rw[Y2 yH.le];have q:ContinuousOn ((Function.uncurry h)∘fun a:J1=>(r,a)) (Set.Icc 0 (2*pi)):=j.comp (Jh.prodMk Jl).continuousOn (fun a S=>⟨k,S⟩);exact q);rw[intervalIntegral.integral_eq_sub_of_hasDerivAt u y];have V:g r (2*pi)=g r 0:=by dsimp only[g];have h9:z5 (2*pi)=z5 0:=(by simpa using vY 0);rw[h9]
  rw[V,UC]
 have h3:(∫ r in b..r₂,∫ a in (0:J1)..(2*pi),h r a)=0:=by have Q:Set.EqOn (fun r=>∫ a in (0:J1)..(2*pi),h r a) (fun _=>0) (Set.uIcc b r₂):=(by rw[Y2 d];exact E);rw[Yx Q,intervalIntegral.integral_zero]
 have W:∀ a∈Set.Icc (0:J1) (2*pi),
   (∫ r in b..r₂,h r a)=g r₂ a-g b a:=fun a S=>by
  have u:∀ r∈Set.uIcc b r₂,HasDerivAt (fun s:J1=>g s a) (h r a) r:=fun r k=>by rw[Y2 d] at k;have D:=n r k a;have H:HasDerivAt (fun s:J1=>(s:J)*(z5 a:J)) (z5 a:J) r:=(by simpa using (Complex.ofRealCLM.hasDerivAt (x:=r)).mul_const (z5 a:J));have M:=(c _ D.1 D.2).comp r H;have v:F' ((r:J)*(z5 a:J))*(z5 a:J)=h r a:=UB _ _;rwa[v] at M
  have y:IntervalIntegrable (fun r=>h r a) volume b r₂:=(by refine ContinuousOn.intervalIntegrable ?_;rw[Y2 d];have q:ContinuousOn ((Function.uncurry h)∘fun r:J1=>(r,a)) (Set.Icc b r₂):=j.comp (Jl.prodMk Jh).continuousOn (fun r k=>⟨k,S⟩);exact q);exact intervalIntegral.integral_eq_sub_of_hasDerivAt u y
 have h4:(∫ a in (0:J1)..(2*pi),∫ r in b..r₂,h r a)=
   (∫ a in (0:J1)..(2*pi),g r₂ a)-(∫ a in (0:J1)..(2*pi),g b a):=by
  have Q:Set.EqOn (fun a=>∫ r in b..r₂,h r a) (fun a=>g r₂ a-g b a) (Set.uIcc 0 (2*pi)):=(by rw[Y2 yH.le];exact W);rw[Yx Q]
  have m:∀ r∈Set.Icc b r₂,Continuous (fun a=>g r a):=fun r k=>by
   have P:ContinuousOn F {w:J | b<=‖w‖/\‖w‖<=r₂}:=fun w hw=>(c w hw.1 hw.2).continuousAt.continuousWithinAt
   exact P.comp_continuous (Jh.mul (zn.comp zr)) (fun a=>n r k a)
  exact Yt ((m r₂ ⟨d,le_rfl⟩).intervalIntegrable _ _) ((m b ⟨le_rfl,d⟩).intervalIntegrable _ _)
 rw[h3,h4] at z;have R:(∫ a in (0:J1)..(2*pi),g r₂ a)=∫ a in (0:J1)..(2*pi),g b a:=Uq.mp z.symm;dsimp only[zy];rw[R]
def zT (M:ℕ) (t:J1):J1:=((M+1:J1)⁻¹)*‖∑ r∈range (M+1),(z5 t:J)^r‖^2
lemma vI (M:ℕ) (t:J1):0<=zT M t:=
 Um (V2.mpr (by positivity)) (Un _)
lemma yQ (M:ℕ):Continuous (zT M):=Jh.mul ((Jo.comp (Jp _ fun r _=>(zn.comp zr).pow r)).pow 2)
lemma jp (M:ℕ) (t:J1):((zT M t:J1):J)=(((M+1:J1)⁻¹:J1):J)*∑ r∈range (M+1),∑ s∈range (M+1),(z5 t:J)^((r:ℤ)-(s:ℤ)):=by
 dsimp only[zT];push_cast;congr 1;let S:J:=∑ r∈range (M+1),(z5 t:J)^r;have a:((‖S‖:J)^2)=S*starRingEnd J S:=(by rw[Complex.mul_conj,Y7];push_cast;rfl);rw[a]
 have b:starRingEnd J S=∑ s∈range (M+1),(z5 t:J)^(-(s:ℤ)):=by
  dsimp only[S];rw[map_sum];refine Qc rfl fun s _=>?_
  rw[map_pow,<- xR,zpow_neg,zpow_natCast,Up]
 rw[b,Qf];refine Qc rfl fun r _=>?_
 rw[Qe];refine Qc rfl fun s _=>?_
 rw[UR,zpow_add₀ (q0 _),zpow_natCast]
lemma jq (M:ℕ):zy (fun t=>(zT M t:J))=1:=by
 have c:(fun t=>(zT M t:J))=fun t=>(((M+1:J1)⁻¹:J1):J)*∑ r∈range (M+1),∑ s∈range (M+1),(z5 t:J)^((r:ℤ)-(s:ℤ)):=
  funext (jp M)
 rw[c,yO]
 have a:∀(r s:ℕ),Continuous (fun t:J1=>(z5 t:J)^((r:ℤ)-(s:ℤ))):=fun r s=>by
  have:(fun t:J1=>(z5 t:J)^((r:ℤ)-(s:ℤ)))=fun(t:J1)=>exp ((((r:ℤ)-(s:ℤ):ℤ):J)*((t:J)*Jb)):=
    funext (v3 _)
  rw[this];exact Js.comp (Jh.mul (Jr.mul Jh))
 rw[yv _ _ (fun r _=>Jp _ fun s _=>a r s)]
 have b:∑ r∈range (M+1),
    zy (fun t=>∑ s∈range (M+1),(z5 t:J)^((r:ℤ)-(s:ℤ)))=(M+1:J):=by
  trans ∑ r∈range (M+1),(1:J)
  . refine Qc rfl fun r i=>?_
    rw[yv _ _ (fun s _=>a r s)];rw[Ql r]
    . rw[UC,wq];simp
    . intro s _ f;rw[wq];have d:(r:ℤ)-(s:ℤ)≠0:=Vw.mpr (by exact_mod_cast f.symm);simp[d]
    . intro h;exact absurd i h
  . simp
 rw[b];have g:((M:J)+1)≠0:=(by exact_mod_cast Nat.succ_ne_zero M);push_cast;exact Ul g
lemma xJ {M:ℕ} {t a:J1}(b:0 < a) (c:a<=‖(z5 t:J)-1‖):zT M t<=4/((M+1:J1)*a^2):=by
 have g:((z5 t:J)-1)*(∑ r∈range (M+1),(z5 t:J)^r)=
    (z5 t:J)^(M+1)-1:=by
  rw[UB];exact geom_sum_mul (z5 t:J) (M+1)
 have f:‖(z5 t:J)^(M+1)-1‖<=2:=by
  calc
    ‖(z5 t:J)^(M+1)-1‖<=‖(z5 t:J)^(M+1)‖+‖(1:J)‖:=norm_sub_le _ _
    _ = 1+1:=by rw[norm_pow,yr,UP,QE]
    _ = 2:=by norm_num
 have h:a*‖∑ r∈range (M+1),(z5 t:J)^r‖<=2:=by
  calc
    a*‖∑ r∈range (M+1),(z5 t:J)^r‖
      <= ‖(z5 t:J)-1‖*‖∑ r∈range (M+1),(z5 t:J)^r‖:=mul_le_mul_of_nonneg_right c (QC _)
    _ = ‖((z5 t:J)-1)*∑ r∈range (M+1),(z5 t:J)^r‖:=(US _ _).symm
    _ = ‖(z5 t:J)^(M+1)-1‖:=by rw[g]
    _<=2:=f
 have d:‖∑ r∈range (M+1),(z5 t:J)^r‖<=2/a:=(le_div_iff₀' b).mpr h;dsimp only[zT]
 have i:‖∑ r∈range (M+1),(z5 t:J)^r‖^2<=(2/a)^2:=
  sq_le_sq' (by linarith [QC (∑ r∈range (M+1),(z5 t:J)^r),div_nonneg zero_le_two b.le]) d
 calc
  (M+1:J1)⁻¹*‖∑ r∈range (M+1),(z5 t:J)^r‖^2
    <= (M+1:J1)⁻¹*(2/a)^2:=mul_le_mul_of_nonneg_left i (by positivity)
  _ = 4/((M+1:J1)*a^2):=by field_simp[b.ne'];norm_num
def yL (z w:S1):S1:=
 ⟨(z:J)*(w:J),by rw[Qy,QA,US,yr,yr,Us]⟩
lemma vo:Continuous (fun p:S1×S1=>yL p.1 p.2):=((zn.comp Jj).mul (zn.comp Jk)).subtype_mk _
def vJ {Y:Type}[J5 Y](f:C(Y×S1,J)) (k:ℤ):C(Y,J) where
 toFun y:=zy (fun u=>(z5 u:J)^(-k)*f (y,z5 u))
 continuous_toFun:=wB (by
  have a:Continuous (fun p:Y×J1=>(z5 p.2:J)^(-k)):=by
   have:(fun p:Y×J1=>(z5 p.2:J)^(-k))=fun p=>exp (((-k:ℤ):J)*((p.2:J)*Jb)):=
    funext fun p=>v3 (-k) p.2
   rw[this];exact Js.comp (Jh.mul ((Jr.comp Jk).mul Jh))
  exact a.mul (f.continuous.comp (Jj.prodMk (zr.comp Jk))))
def k3 {Y:Type}[J5 Y](M:ℕ) (f:C(Y×S1,J)) (k:O (2*M+1)):C(Y,J) where
 toFun y:=
  let j:ℤ:=(k.val:ℤ)-(M:ℤ)
  ((((M+1:J1)-|((j:J1))|)/(M+1:J1):J1):J)*vJ f j y
 continuous_toFun:=Jh.mul (vJ f _).continuous
def vi {Y:Type}[J5 Y](M:ℕ) (f:C(Y×S1,J)) (y:Y) (z:S1):J:=∑ k:O (2*M+1),(z:J)^((k.val:ℤ)-(M:ℤ))*k3 M f k y
lemma kK {Y:Type}[J5 Y](M:ℕ) (f:C(Y×S1,J)) (y:Y) (z:S1):vi M f y z=zy (fun t=>(zT M t:J)*f (y,yL z (z5 (-t)))):=by
 rcases xl z with ⟨c,rfl⟩
 have v:∀ n:ℤ,zy (fun t=>(z5 t:J)^n*f (y,yL (z5 c) (z5 (-t))))=
     (z5 c:J)^n*vJ f n y:=fun n=>by
  let g:J1->J:=fun u=>(z5 u:J)^(-n)*f (y,z5 u)
  have w:Function.Periodic g (2*pi):=fun u=>by dsimp only[g];have i:z5 (u+2*pi)=z5 u:=vY u;rw[i]
  have V:∀ t:J1,(z5 t:J)^n*f (y,yL (z5 c) (z5 (-t)))=
     (z5 c:J)^n*g (c-t):=fun t=>by
   dsimp only[g];have h6:yL (z5 c) (z5 (-t))=z5 (c-t):=(by apply Q6;change(z5 c:J)*(z5 (-t):J)=(z5 (c-t):J);rw[UR,z0P]);rw[h6,<- Uy,v3,v3,v3,<- Yf];congr 2;push_cast;ring
  rw[w8 V,yO,va w c];rfl
 have H:zy (fun t=>(zT M t:J)*f (y,yL (z5 c) (z5 (-t))))=(((M+1:J1)⁻¹:J1):J)*∑ r∈range (M+1),∑ s∈range (M+1),
       (z5 c:J)^((r:ℤ)-(s:ℤ))*vJ f ((r:ℤ)-(s:ℤ)) y:=by
  have j:(fun t=>(zT M t:J)*f (y,yL (z5 c) (z5 (-t))))=fun t=>(((M+1:J1)⁻¹:J1):J)*∑ r∈range (M+1),∑ s∈range (M+1),
        ((z5 t:J)^((r:ℤ)-(s:ℤ))*f (y,yL (z5 c) (z5 (-t)))):=by
   ext t;rw[jp,Uy,Qf];congr 1;refine Qc rfl fun r _=>by rw[Qf]
  have m:∀ r s:ℕ,Continuous (fun t:J1=>
     (z5 t:J)^((r:ℤ)-(s:ℤ))*f (y,yL (z5 c) (z5 (-t)))):=fun r s=>by
   have i:Continuous (fun t:J1=>(z5 t:J)^((r:ℤ)-(s:ℤ))):=by
     have:(fun t:J1=>(z5 t:J)^((r:ℤ)-(s:ℤ)))=fun(t:J1)=>exp ((((r:ℤ)-(s:ℤ):ℤ):J)*((t:J)*Jb)):=
       funext (v3 _)
     rw[this];exact Js.comp (Jh.mul (Jr.mul Jh))
   exact i.mul (f.continuous.comp (Jh.prodMk (vo.comp (Jh.prodMk (zr.comp Jy)))))
  rw[j,yO,yv _ _ (fun r _=>Jp _ fun s _=>m r s)];congr 1;refine Qc rfl fun r _=>?_
  rw[yv _ _ (fun s _=>m r s)];refine Qc rfl fun s _=>v _
 rw[H];dsimp only[vi,k3,coe_mk]
 have x:∀(h:ℤ->J),(((M+1:J1)⁻¹:J1):J)*∑ r∈range (M+1),∑ s∈range (M+1),h ((r:ℤ)-(s:ℤ))=∑ k:O (2*M+1),((((M+1:J1)-|(((k.val:ℤ)-(M:ℤ):ℤ):J1)|)/(M+1:J1):J1):J) *
       h ((k.val:ℤ)-(M:ℤ)):=by
  intro h
  have Q:∀ k:O (2*M+1),(((range (M+1) ×ˢ range (M+1)).filter (fun p:ℕ×ℕ=>(p.1:ℤ)-(p.2:ℤ)=(k.val:ℤ)-(M:ℤ))).card:J1)=
       (M+1:J1)-|(((k.val:ℤ)-(M:ℤ):ℤ):J1)|:=by
   intro k
   let S:=(range (M+1) ×ˢ range (M+1)).filter
     (fun p:ℕ×ℕ=>(p.1:ℤ)-(p.2:ℤ)=(k.val:ℤ)-(M:ℤ))
   by_cases hb:k.val<=M
   . have hS:S.card=k.val+1:=by
       have q:S=(range (k.val+1)).image (fun r=>(r,r+(M-k.val))):=by
        ext⟨r,s⟩;simp only[S,VV,Vf,Ve,Finset.mem_image];constructor
        . rintro⟨⟨W,R⟩,j⟩;refine ⟨r,by omega,QV rfl (by omega)⟩
        . rintro⟨r',hc,d⟩;have i:=QT Prod.fst d;have h2:=QT Prod.snd d;dsimp at i h2;refine ⟨⟨by omega,by omega⟩,by omega⟩
       rw[q,Vl _ (fun a b D=>QT Prod.fst D),Vk]
     rw[hS];have h7:(((k.val:ℤ)-(M:ℤ):ℤ):J1)<=0:=by exact_mod_cast (show(k.val:ℤ)-(M:ℤ)<=0 by omega)
     rw[abs_of_nonpos h7];push_cast;ring
   . have hS:S.card=2*M+1-k.val:=by
       have q:S=(range (2*M+1-k.val)).image (fun s=>(s+(k.val-M),s)):=by
        ext⟨r,s⟩;simp only[S,VV,Vf,Ve,Finset.mem_image];constructor
        . rintro⟨⟨W,R⟩,j⟩;refine ⟨s,by omega,QV (by omega) rfl⟩
        . rintro⟨s',hd,d⟩;have i:=QT Prod.fst d;have h2:=QT Prod.snd d;dsimp at i h2;refine ⟨⟨by omega,by omega⟩,by omega⟩
       rw[q,Vl _ (fun a b D=>QT Prod.snd D),Vk]
     rw[hS];have h8:(0:J1)<=(((k.val:ℤ)-(M:ℤ):ℤ):J1):=by exact_mod_cast (show(0:ℤ)<=(k.val:ℤ)-(M:ℤ) by omega)
     rw[abs_of_nonneg h8];have h4:((2*M+1-k.val:ℕ):J1)=(2*(M:J1)+1)-(k.val:J1):=by have h5:k.val<=2*M+1:=(by omega);rw[Nat.cast_sub h5];push_cast;ring
     rw[h4];push_cast;ring
  have P:∑ r∈range (M+1),∑ s∈range (M+1),h ((r:ℤ)-(s:ℤ))=∑ k:O (2*M+1),((((range (M+1) ×ˢ range (M+1)).filter (fun p:ℕ×ℕ=>(p.1:ℤ)-(p.2:ℤ)=(k.val:ℤ)-(M:ℤ))).card:J1):J) *
        h ((k.val:ℤ)-(M:ℤ)):=by
   rw[<- Finset.sum_product']
   rw[<- Finset.sum_fiberwise_of_maps_to (g:=fun p:ℕ×ℕ=>
       if i:p.1+M-p.2<2*M+1 then (⟨p.1+M-p.2,i⟩:O (2*M+1)) else ⟨0,by omega⟩)
     (fun _ _=>Qd _)]
   refine Qc rfl fun k _=>?_
   have U:(range (M+1) ×ˢ range (M+1)).filter
       (fun p:ℕ×ℕ=>(if i:p.1+M-p.2<2*M+1 then (⟨p.1+M-p.2,i⟩:O (2*M+1)) else ⟨0,by omega⟩)=k)=
       (range (M+1) ×ˢ range (M+1)).filter
       (fun p:ℕ×ℕ=>(p.1:ℤ)-(p.2:ℤ)=(k.val:ℤ)-(M:ℤ)):=by
     ext⟨r,s⟩;simp only[VV,Vf,Ve];constructor
     . rintro⟨⟨W,R⟩,j⟩;have E:r+M-s<2*M+1:=(by omega);rw[Uf E] at j;have hv:=QT Fin.val j;dsimp at hv;exact ⟨⟨W,R⟩,by omega⟩
     . rintro⟨⟨W,R⟩,j⟩;have E:r+M-s<2*M+1:=(by omega);refine ⟨⟨W,R⟩,?_⟩;rw[Uf E];apply U2;dsimp;omega
   rw[U];trans ∑ _p∈(range (M+1) ×ˢ range (M+1)).filter (fun p:ℕ×ℕ=>(p.1:ℤ)-(p.2:ℤ)=(k.val:ℤ)-(M:ℤ)),h ((k.val:ℤ)-(M:ℤ))
   . refine Qc rfl fun p hp=>?_
     rw[(VV.mp hp).2]
   . rw[Finset.sum_const,nsmul_eq_mul];norm_cast
  rw[P,Qe];refine Qc rfl fun k _=>?_
  rw[Q k,<- Uy];congr 1;push_cast;rw[div_eq_inv_mul]
 rw[x (fun n=>(z5 c:J)^n*vJ f n y)];refine Qc rfl fun k _=>by ring
lemma kt {Y:Type}[J5 Y][J6 Y](f:C(Y×S1,J)) {a:J1}(b:0 < a):∃ M:ℕ,∀ y z,‖vi M f y z-f (y,z)‖ < a:=by
 have hd:∃ δ:J1,0<δ/\∀(y:Y) (z w:S1),‖(w:J)-1‖<δ ->
    ‖f (y,yL z w)-f (y,z)‖ < a/2:=by
  let i:Set ((Y×S1)×S1):={p | a/2<=‖f (p.1.1,yL p.1.2 p.2)-f p.1‖};have m:Continuous (fun p:(Y×S1)×S1=>‖f (p.1.1,yL p.1.2 p.2)-f p.1‖):=Jo.comp ((f.continuous.comp ((Jj.comp Jj).prodMk (vo.comp ((Jk.comp Jj).prodMk Jk)))).sub (f.continuous.comp Jj));have n:Jc i:=Ub Jh m
  by_cases c:i.Nonempty
  . have H:IsCompact (Prod.snd '' i):=n.isCompact.image Jk
    have hf:Continuous (fun w:S1=>‖(w:J)-1‖):=Jo.comp (zn.sub Jh);rcases H.exists_isMinOn (c.image _) hf.continuousOn with ⟨h,h7,hb⟩;have h9:0<‖(h:J)-1‖:=(by rw[norm_pos_iff,Vw];intro E;have hg:h=yz:=Q6 E;rcases h7 with ⟨⟨⟨y,z⟩,w⟩,R,k⟩;dsimp only at k;subst k;rw[hg] at R;have Q:yL z yz=z:=Q6 (Us (z:J));change a/2<=‖f (y,yL z yz)-f (y,z)‖ at R;rw[Q,UC,QD] at R;linarith);refine ⟨‖(h:J)-1‖,h9,fun y z w W=>?_⟩
    by_contra hge;push Not at hge
    have d:w∈Prod.snd '' i:=⟨((y,z),w),hge,rfl⟩;have hh:‖(h:J)-1‖<=‖(w:J)-1‖:=hb d;linarith
  . rw[Set.not_nonempty_iff_eq_empty] at c
    refine ⟨1,V3,fun y z w _=>?_⟩
    by_contra hge;push Not at hge
    have d:((y,z),w)∈i:=hge;rw[c] at d;exact d
 rcases hd with ⟨δ,hl,h8⟩
 have P:∃ B:J1,0 < B/\∀ p:Y×S1,‖f p‖<=B:=by
  by_cases c:(Set.univ:Set (Y×S1)).Nonempty
  . rcases isCompact_univ.exists_isMaxOn c (Jo.comp f.continuous).continuousOn with ⟨D,_,hc⟩;refine ⟨‖f D‖+1,by positivity,fun p=>?_⟩;have ht:‖f p‖<=‖f D‖:=hc (VY p);linarith
  . refine ⟨1,V3,fun p=>absurd ⟨p,VY p⟩ c⟩
 rcases P with ⟨B,hp,hB⟩;have g:0 < a*δ^2/(16*B):=(by positivity);rcases exists_nat_one_div_lt g with ⟨M,hM⟩;refine ⟨M,fun y z=>?_⟩;rw[kK];have E:f (y,z)=zy (fun t=>(zT M t:J)*f (y,z)):=(by rw[y4,jq,Ut])
 have s:Continuous (fun t:J1=>(zT M t:J)*f (y,yL z (z5 (-t)))):=(Jr.comp (yQ M)).mul
    (f.continuous.comp (Jh.prodMk (vo.comp (Jh.prodMk (zr.comp Jy)))))
 have u:Continuous (fun t:J1=>(zT M t:J)*f (y,z)):=(Jr.comp (yQ M)).mul Jh
 conv_lhs=>rw[E,<- wV s u]
 have q:(fun t:J1=>(zT M t:J)*f (y,yL z (z5 (-t)))-(zT M t:J)*f (y,z))=
    fun t=>(zT M t:J)*(f (y,yL z (z5 (-t)))-f (y,z)):=by
  ext t;ring
 rw[q]
 have hi:∀ t:J1,‖(zT M t:J)*(f (y,yL z (z5 (-t)))-f (y,z))‖ <=
    zT M t*(a/2)+8*B/((M+1:J1)*δ^2):=fun t=>by
  rw[US,UY,Qq (vI M t)]
  by_cases W:‖(z5 (-t):J)-1‖<δ
  . have E:=h8 y z (z5 (-t)) W;have h2:zT M t*‖f (y,yL z (z5 (-t)))-f (y,z)‖<=zT M t*(a/2):=mul_le_mul_of_nonneg_left E.le (vI M t);linarith [show(0:J1)<=8*B/((M+1:J1)*δ^2) by positivity]
  . push Not at W
    have S:δ<=‖(z5 t:J)-1‖:=by
      have he:‖(z5 (-t):J)-1‖=‖(z5 t:J)-1‖:=by
       rw[ky]
       calc
         ‖(z5 t:J)⁻¹-1‖=‖(z5 t:J)‖*‖(z5 t:J)⁻¹-1‖:=by rw[yr,Ut]
         _ = ‖(z5 t:J)*((z5 t:J)⁻¹-1)‖:=(US _ _).symm
         _ = ‖1-(z5 t:J)‖:=by rw[UJ,Uk (q0 _),Us]
         _ = ‖(z5 t:J)-1‖:=norm_sub_rev _ _
      rwa[<- he]
    have U:=xJ (M:=M) hl S
    have ha:‖f (y,yL z (z5 (-t)))-f (y,z)‖<=2*B:=
      le_trans (norm_sub_le _ _) (by linarith [hB (y,yL z (z5 (-t))),hB (y,z)])
    have hn:zT M t*‖f (y,yL z (z5 (-t)))-f (y,z)‖ <=
       8*B/((M+1:J1)*δ^2):=by
      calc
       zT M t*‖f (y,yL z (z5 (-t)))-f (y,z)‖
         <= (4/((M+1:J1)*δ^2))*(2*B):=
           mul_le_mul U ha (QC _) (by positivity)
       _ = 8*B/((M+1:J1)*δ^2):=by ring
    linarith [Um (vI M t) (by linarith:(0:J1)<=a/2)]
 dsimp only[zy];rw[QB,Qq (V2.mpr yH.le)]
 have j:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) yH.le
  (f:=fun t=>(zT M t:J)*(f (y,yL z (z5 (-t)))-f (y,z)))
 have V:IntervalIntegrable (fun t=>‖(zT M t:J)*(f (y,yL z (z5 (-t)))-f (y,z))‖) volume 0 (2*pi):=(Jo.comp ((Jr.comp (yQ M)).mul ((f.continuous.comp (Jh.prodMk (vo.comp (Jh.prodMk (zr.comp Jy))))).sub Jh))).intervalIntegrable _ _;have h0:IntervalIntegrable (fun t=>zT M t*(a/2)+8*B/((M+1:J1)*δ^2)) volume 0 (2*pi):=(((yQ M).mul Jh).add Jh).intervalIntegrable _ _;have h3:=intervalIntegral.integral_mono_on yH.le V h0 (fun t _=>hi t)
 have r:∫ t in (0:J1)..(2*pi),zT M t=2*pi:=by
  have U:=jq M;dsimp only[zy] at U;have v:=QT Complex.re U;rw[Y1,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Ux,UD,Complex.one_re,intervalIntegral.integral_ofReal (f:=zT M)] at v;rw[Complex.ofReal_re] at v;have h2:(2*pi)⁻¹*(∫ t in (0:J1)..(2*pi),zT M t)=1:=v
  calc
    ∫ t in (0:J1)..(2*pi),zT M t
      = (2*pi)*((2*pi)⁻¹*∫ t in (0:J1)..(2*pi),zT M t):=by
       field_simp[wG]
    _ = 2*pi:=by rw[h2,Us]
 have x:(∫ t in (0:J1)..(2*pi),(zT M t*(a/2)+8*B/((M+1:J1)*δ^2)))=
    (2*pi)*(a/2+8*B/((M+1:J1)*δ^2)):=by
  have h4:IntervalIntegrable (fun t=>zT M t*(a/2)) volume 0 (2*pi):=((yQ M).mul Jh).intervalIntegrable _ _;have h5:IntervalIntegrable (fun _=>8*B/((M+1:J1)*δ^2)) volume 0 (2*pi):=Jh.intervalIntegrable _ _;rw[Ys h4 h5,Yu,r,Yr,UD,QL];ring
 have ho:8*B/((M+1:J1)*δ^2) < a/2:=by
  have hk:1/((M:J1)+1) < a*δ^2/(16*B):=(by simpa[U4,U7] using hM);have h6:(0:J1)<((M:J1)+1)*δ^2:=(by positivity);rw[div_lt_iff₀ h6];have hr:16*B < a*δ^2*((M:J1)+1):=by have:=(div_lt_div_iff₀ (by positivity:(0:J1)<(M:J1)+1) (by positivity:(0:J1)<16*B)).mp hk;linarith
  linarith
 calc
  (2*pi)⁻¹*‖∫ t in (0:J1)..(2*pi),
       (zT M t:J)*(f (y,yL z (z5 (-t)))-f (y,z))‖
    <= (2*pi)⁻¹*(∫ t in (0:J1)..(2*pi),(zT M t*(a/2)+8*B/((M+1:J1)*δ^2))):=mul_le_mul_of_nonneg_left (le_trans j h3) (V2.mpr yH.le)
  _ = a/2+8*B/((M+1:J1)*δ^2):=by rw[x];field_simp[wG]
  _ < a:=by linarith
lemma xB {Y:Type}[J5 Y][J6 Y] {N:ℕ}(F:G2 (Y×S1) N):∃ (M:ℕ) (c:O (2*M+1)->C(Y,J2 N)),∀(y:Y) (z:S1) (s:J0),((1-(s:J))•F.val (y,z)+(s:J)•(∑ k:O (2*M+1),(z:J)^((k.val:ℤ)-(M:ℤ))•c k y)).det≠0:=by
 have hc:∃ ε:J1,0<ε/\∀(p:Y×S1) (E:J2 N),
    (∀ i j,‖E i j‖<ε)->(F.val p+E).det≠0:=by
  let v:Set (J2 N):={E | ∀ i j,‖E i j‖<=1}
  have w:IsCompact v:=by
    have h1:IsCompact {E:O N->O N->J | ∀ i j,‖E i j‖<=1}:=by
      have S:{E:O N->O N->J | ∀ i j,‖E i j‖<=1}=
         Set.pi Set.univ fun _=>Set.pi Set.univ fun _=>closedBall (0:J) 1:=by
       ext E;simp[Qz,QA]
      rw[S];exact isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>VJ 0 1
    exact h1
  let u:Set ((Y×S1)×J2 N):={q | q.2∈v/\(F.val q.1+q.2).det=0}
  have x:IsCompact u:=by
    have hl:Jc {q:(Y×S1)×J2 N | (F.val q.1+q.2).det=0}:=Uc (qJ ((F.val.continuous.comp Jj).add Jk))
       Jh
    have H:u=(Set.univ ×ˢ v) ∩ {q | (F.val q.1+q.2).det=0}:=(by ext⟨p,E⟩;simp[u]);rw[H];exact(isCompact_univ.prod w).inter_right hl
  by_cases h9:N=0
  . subst h9;refine ⟨1,V3,fun p E _=>by simp[Matrix.det_isEmpty]⟩
  . have h5:0 < N:=Nat.pos_of_ne_zero h9
    let i0:O N:=⟨0,h5⟩;let m (E:J2 N):J1:=(univ:Finset (O N×O N)).sup' ⟨(i0,i0),Qd _⟩ (fun q=>‖E q.1 q.2‖)
    have t:Continuous m:=by
      have h1:∀ s:Finset (O N×O N),(hs:s.Nonempty) ->
         Continuous (fun E:J2 N=>s.sup' hs (fun q=>‖E q.1 q.2‖)):=by
       intro s
       induction s using Finset.induction_on with
       | empty=>intro hs;exact absurd hs Finset.not_nonempty_empty
       | insert a s ha ih=>
         intro _
         by_cases hs:s.Nonempty
         . have S:(fun E:J2 N=>(insert a s).sup' (Finset.insert_nonempty a s) (fun q=>‖E q.1 q.2‖))=
             fun E=>max ‖E a.1 a.2‖ (s.sup' hs (fun q=>‖E q.1 q.2‖)):=by
            ext E;exact Finset.sup'_insert (s:=s) (b:=a) hs (fun q=>‖E q.1 q.2‖)
           rw[S];exact(Jo.comp ((Jn a.2).comp (Jn a.1))).max (ih hs)
         . rw[Finset.not_nonempty_iff_eq_empty] at hs;subst hs;change Continuous (fun E:J2 N=>({a}:Finset (O N×O N)).sup' _ (fun q=>‖E q.1 q.2‖));simp_rw[Finset.sup'_singleton];exact Jo.comp ((Jn a.2).comp (Jn a.1))
      exact h1 _ _
    by_cases U:u.Nonempty
    . rcases x.exists_isMinOn U (t.comp Jk).continuousOn with ⟨⟨R,n⟩,P,hj⟩
      have hd:0 < m n:=by
       by_contra hle;push Not at hle
       have hn:n=0:=(by ext i j;have he:‖n i j‖<=m n:=Finset.le_sup' (f:=fun q:O N×O N=>‖n q.1 q.2‖) (Qd (i,j));exact norm_le_zero_iff.mp (le_trans he hle));have h6:(F.val R).det=0:=(by have:=P.2;rw[hn,Uu] at this;exact this);have D:(F.val R).det*(F.inv R).det=1:=(by rw[<- JP,F.mul_inv,JQ]);rw[h6,Ux] at D;exact V8 D
      refine ⟨min 1 (m n),lt_min V3 hd,fun p E hE W=>?_⟩;have V:E∈v:=fun i j=>le_trans (hE i j).le (min_le_left _ _)
      have r:(p,E)∈u:=⟨V,W⟩;have ht:m n<=m E:=hj r;have hu:m E < m n:=(Finset.sup'_lt_iff _).mpr fun q _=>lt_of_lt_of_le (hE q.1 q.2) (min_le_right _ _)
      linarith
    . rw[Set.not_nonempty_iff_eq_empty] at U;refine ⟨1,V3,fun p E hE W=>?_⟩;have r:(p,E)∈u:=⟨fun i j=>(hE i j).le,W⟩;rw[U] at r;exact r
 rcases hc with ⟨ε,hr,h8⟩;have h2:∀ i j:O N,∃ M:ℕ,∀ y z,‖vi M ⟨fun p=>F.val p i j,(z2.mp F.val.continuous) i j⟩ y z-F.val (y,z) i j‖<ε:=fun i j=>kt ⟨fun p=>F.val p i j,(z2.mp F.val.continuous) i j⟩ hr
 choose Mfun hMfun using h2
 let g:ℕ:=(univ:Finset (O N×O N)).sup (fun q=>Mfun q.1 q.2);have hf:∀ i j,Mfun i j<=g:=fun i j=>Finset.le_sup (f:=fun q:O N×O N=>Mfun q.1 q.2) (Qd (i,j))
 let h (i j:O N) (k:O (2*g+1)):C(Y,J):=if h1:g-Mfun i j<=k.val/\k.val<=g+Mfun i j then
    k3 (Mfun i j) ⟨fun p=>F.val p i j,(z2.mp F.val.continuous) i j⟩
      ⟨k.val-(g-Mfun i j),by omega⟩
  else const Y 0
 let c (k:O (2*g+1)):C(Y,J2 N):=
  ⟨fun y=>Je fun i j=>h i j k y,by
    rw[z2];intro i j;exact(h i j k).continuous⟩
 refine ⟨g,c,fun y z s=>?_⟩
 have hg:(1-(s:J))•F.val (y,z)+(s:J)•(∑ k:O (2*g+1),(z:J)^((k.val:ℤ)-(g:ℤ))•c k y)=
    F.val (y,z)+(s:J)•((∑ k:O (2*g+1),(z:J)^((k.val:ℤ)-(g:ℤ))•c k y)-F.val (y,z)):=by
  ext i j;simp[JJ,JK,JH];ring
 rw[hg];refine h8 (y,z) _ fun i j=>?_
 have Q:(∑ k:O (2*g+1),(z:J)^((k.val:ℤ)-(g:ℤ))•c k y) i j=
    vi (Mfun i j) ⟨fun p=>F.val p i j,(z2.mp F.val.continuous) i j⟩ y z:=by
  rw[Vr];simp only[JH,QL,c,Q5,JG];dsimp only[vi];have hM:=hf i j;let d:ℕ:=g-Mfun i j
  have hh:∑ k:O (2*g+1),(z:J)^((k.val:ℤ)-(g:ℤ))*h i j k y=∑ k∈Finset.univ.filter (fun k:O (2*g+1)=>d<=k.val/\k.val<=g+Mfun i j),
       (z:J)^((k.val:ℤ)-(g:ℤ))*h i j k y:=by
    rw[<- Finset.sum_filter_add_sum_filter_not _ (fun k:O (2*g+1)=>d<=k.val/\k.val<=g+Mfun i j)]
    have h0:∑ k∈Finset.univ.filter (fun k:O (2*g+1)=>¬ (d<=k.val/\k.val<=g+Mfun i j)),(z:J)^((k.val:ℤ)-(g:ℤ))*h i j k y=0:=
      Qm fun k hk=>by
       have hi:=(VV.mp hk).2;dsimp only[h];rw[Ug hi];simp
    rw[h0,Uu]
  rw[hh]
  refine Finset.sum_bij (fun k hk=>⟨k.val-d,by have:=(VV.mp hk).2;omega⟩)
    (fun _ _=>Qd _)
    (fun a ha b hb hq=>by
      have hz:=(VV.mp ha).2;have hA:=(VV.mp hb).2
      have hv:=QT Fin.val hq;dsimp at hv;apply U2;omega)
    (fun k _=>⟨⟨k.val+d,by dsimp only[d];omega⟩,VV.mpr ⟨Qd _,by dsimp only[d];omega⟩,by apply U2;dsimp;omega⟩)
    (fun k hk=>by
      have ho:=(VV.mp hk).2;dsimp only[h];rw[Uf ho]
      congr 2;dsimp only[d];omega)
 simp only[JH,JK,QL,Q,US,UY,Qq s.2.1];have hp:=hMfun i j y z
 calc
  (s:J1)*‖vi (Mfun i j) ⟨fun p=>F.val p i j,_⟩ y z-F.val (y,z) i j‖
    <= 1*‖vi (Mfun i j) ⟨fun p=>F.val p i j,_⟩ y z-F.val (y,z) i j‖:=mul_le_mul_of_nonneg_right s.2.2 (QC _)
  _<ε:=by rw[Ut];exact hp
def zt {d N:ℕ}(M:O d->O d->J2 N):Ja (O (d*N)) (O (d*N)) J:=Je fun u v=>
 let (a,i):=J4.symm u;let (b,j):=J4.symm v
 M a b i j
lemma qh {d N:ℕ}(M:O d->O d->J2 N) (a b:O d) (i j:O N):zt M (J4 (a,i)) (J4 (b,j))=M a b i j:=by simp only[zt,JG,JX]
lemma qM {Y:Type}[J5 Y] {d N:ℕ} {M:Y->O d->O d->J2 N}(c:∀ a b,Continuous (fun y=>M y a b)):Continuous (fun y=>zt (M y)):=by rw[z2];intro u v;rcases h1:J4.symm u with ⟨a,i⟩;rcases h2:J4.symm v with ⟨b,j⟩;simp only[zt,JG,h1,h2];exact(z2.mp (c a b)) i j
lemma y9 {d N:ℕ}:zt (fun a b:O d=>if a=b then (1:J2 N) else 0)=1:=by
 ext u v;obtain⟨⟨a,i⟩,rfl⟩:=J4.surjective u;obtain⟨⟨b,j⟩,rfl⟩:=J4.surjective v;simp only[qh,JF,VA,Prod.mk.injEq]
 by_cases c:a=b <;> simp[c,JF]
lemma qk {d N:ℕ}(g f:O d->O d->J2 N):zt g*zt f=zt (fun a c=>∑ b:O d,g a b*f b c):=by
 ext u v;obtain⟨⟨a,i⟩,rfl⟩:=J4.surjective u;obtain⟨⟨c,j⟩,rfl⟩:=J4.surjective v;rw[JC,qh,Vr,<- J4.sum_comp,Qp];refine Qc rfl fun b _=>?_
 rw[JC];refine Qc rfl fun k _=>?_
 rw[qh,qh]
lemma jP {d N:ℕ}(f c:O d->O d->J2 N):zt f+zt c=zt (fun a b=>f a b+c a b):=by ext u v;obtain⟨⟨a,i⟩,rfl⟩:=J4.surjective u;obtain⟨⟨b,j⟩,rfl⟩:=J4.surjective v;simp only[JJ,qh]
lemma vz {d N:ℕ}(c:J) (M:O d->O d->J2 N):c•zt M=zt (fun a b=>c•M a b):=by ext u v;obtain⟨⟨a,i⟩,rfl⟩:=J4.surjective u;obtain⟨⟨b,j⟩,rfl⟩:=J4.surjective v;simp only[JH,qh]
def zX {X:Type}[J5 X] {d' N:ℕ}(a:O (d'+2)->C(X,J2 N)) :
  C(X,Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J) where
 toFun x:=zt (d:=d'+1) fun i j=>if i.val < d'/\i=j then (-1:J2 N)
  else if i.val=d'/\j.val=d' then a ⟨d'+1,by omega⟩ x
  else 0
 continuous_toFun:=qM fun i j=>by
  split_ifs
  . exact Jh
  . exact(a _).continuous
  . exact Jh
def qC {X:Type}[J5 X] {d' N:ℕ}(a:O (d'+2)->C(X,J2 N)) :
  C(X,Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J) where
 toFun x:=zt (d:=d'+1) fun i j=>if i.val < d'/\j.val=i.val+1 then (1:J2 N)
  else if i.val=d' then a ⟨j.val,by omega⟩ x
  else 0
 continuous_toFun:=qM fun i j=>by
  split_ifs
  . exact Jh
  . exact(a _).continuous
  . exact Jh
def y2 {X:Type}[J5 X] {d' N:ℕ}(a:O (d'+2)->C(X,J2 N)) (x:X) (w:J):J2 N:=∑ k:O (d'+2),w^k.val•a k x
lemma z0a {d' N:ℕ}(w s:J):(zt (d:=d'+1) fun i j=>if j.val<=i.val then (s*w)^(i.val-j.val)•(1:J2 N) else 0)*(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if i.val=j.val+1 then (-(s*w))•(1:J2 N) else 0)=1/\(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if i.val=j.val+1 then (-(s*w))•(1:J2 N) else 0)*(zt (d:=d'+1) fun i j=>if j.val<=i.val then (s*w)^(i.val-j.val)•(1:J2 N) else 0)=1:=by
 constructor
 . rw[qk,<- y9];congr 1;ext i j r c
   rw[Vr]
   by_cases a:i=j
   . subst a
     rw[Ql i]
     . simp
     . intro k _ q
       have t:(if k.val<=i.val then (s*w)^(i.val-k.val)•(1:J2 N) else 0) *
         (if k=i then (1:J2 N) else if k.val=i.val+1 then (-(s*w))•1 else 0)=0:=by
        split_ifs with g P S <;> first | omega | simp
       rw[t,JI]
     . intro h;exact absurd (Qd i) h
   . rw[Ue a,JI]
     by_cases g:j.val < i.val
     . have W:j.val+1 < d'+1:=by omega
       let k1:O (d'+1):=⟨j.val+1,W⟩
       have b:∀ k:O (d'+1),k≠j->k≠k1->((if k.val<=i.val then (s*w)^(i.val-k.val)•(1:J2 N) else 0) *
          (if k=j then (1:J2 N) else if k.val=j.val+1 then (-(s*w))•1 else 0)) r c=0:=by
        intro k H n;have u:k.val≠j.val+1:=fun M=>n (U2 M)
        simp[H,u]
       rw[<- UW (s₁:={j,k1}) (Vj _) (fun k _ p=>by
        simp only[Vg,Vh,Vu] at p
        exact b k p.1 p.2)]
       have f:j≠k1:=fun h=>by have:=QT Fin.val h;dsimp[k1] at this;omega
       rw[Vi f];have z:j.val<=i.val:=g.le;have v:k1.val<=i.val:=g;have m:i.val-j.val=(i.val-k1.val)+1:=(by dsimp[k1];omega);simp only[z,v,f.symm,UN,UO,k1,Us,JE,JD,QF,JH,QL,m,Vb];ring
     . refine Qm fun k _=>?_
       have x:(if k.val<=i.val then (s*w)^(i.val-k.val)•(1:J2 N) else 0) *
         (if k=j then (1:J2 N) else if k.val=j.val+1 then (-(s*w))•1 else 0)=0:=by
        split_ifs with t E Q <;> first | (subst E;exact absurd (U2 (by omega)) a) | omega | simp
       rw[x,JI]
 . rw[qk,<- y9];congr 1;ext i j r c
   rw[Vr]
   by_cases a:i=j
   . subst a
     rw[Ql i]
     . simp
     . intro k _ q
       have x:(if i=k then (1:J2 N) else if i.val=k.val+1 then (-(s*w))•1 else 0) *
         (if i.val<=k.val then (s*w)^(k.val-i.val)•(1:J2 N) else 0)=0:=by
        split_ifs with t E Q <;> first | (subst t;exact absurd rfl q) | omega | simp
       rw[x,JI]
     . intro h;exact absurd (Qd i) h
   . rw[Ue a,JI]
     by_cases g:j.val < i.val
     . let k1:O (d'+1):=⟨i.val-1,by omega⟩
       have b:∀ k:O (d'+1),k≠i->k≠k1->((if i=k then (1:J2 N) else if i.val=k.val+1 then (-(s*w))•1 else 0) *
          (if j.val<=k.val then (s*w)^(k.val-j.val)•(1:J2 N) else 0)) r c=0:=by
        intro k q n;have u:i.val≠k.val+1:=fun M=>n (U2 (by dsimp[k1];omega))
        simp[q.symm,u]
       rw[<- UW (s₁:={i,k1}) (Vj _) (fun k _ p=>by
        simp only[Vg,Vh,Vu] at p
        exact b k p.1 p.2)]
       have y:i≠k1:=fun h=>by have:=QT Fin.val h;dsimp[k1] at this;omega
       rw[Vi y];have R:j.val<=i.val:=g.le;have f:j.val<=k1.val:=(by dsimp[k1];omega);have D:i.val=k1.val+1:=(by dsimp[k1];omega);have m:i.val-j.val=(k1.val-j.val)+1:=(by dsimp[k1];omega);rw[Ud rfl,Ud R,Ue y,Ud D,Ud f];simp only[Ut,JE,JD,QF,JH,QL,m,Vb];ring
     . refine Qm fun k _=>?_
       have x:(if i=k then (1:J2 N) else if i.val=k.val+1 then (-(s*w))•1 else 0) *
         (if j.val<=k.val then (s*w)^(k.val-j.val)•(1:J2 N) else 0)=0:=by
        split_ifs with t E Q <;> first | (subst t;exact absurd (U2 (by omega)) a) | omega | simp
       rw[x,JI]
lemma z0b {d' N:ℕ}(a:O (d'+1)->J2 N) (s:J):(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if h:i.val=d'/\j.val < d' then (-s)•a ⟨j.val+1,by omega⟩ else 0)*(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if h:i.val=d'/\j.val < d' then s•a ⟨j.val+1,by omega⟩ else 0)=1/\(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if h:i.val=d'/\j.val < d' then s•a ⟨j.val+1,by omega⟩ else 0)*(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N) else if h:i.val=d'/\j.val < d' then (-s)•a ⟨j.val+1,by omega⟩ else 0)=1:=by
 have g:∀ c:J,(zt (d:=d'+1) fun i j=>if i=j then (1:J2 N)
      else if h:i.val=d'/\j.val < d' then (-c)•a ⟨j.val+1,by omega⟩ else 0) *
    (zt (d:=d'+1) fun i j=>if i=j then (1:J2 N)
      else if h:i.val=d'/\j.val < d' then c•a ⟨j.val+1,by omega⟩ else 0)=1:=by
  intro c;rw[qk,<- y9];congr 1;ext i j r c';rw[Vr]
  by_cases b:i=j
  . subst b
    rw[Ql i]
    . simp
    . intro k _ p
      have m:(if i=k then (1:J2 N) else if h:i.val=d'/\k.val < d' then (-c)•a ⟨k.val+1,by omega⟩ else 0) *
        (if k=i then (1:J2 N) else if h:k.val=d'/\i.val < d' then c•a ⟨i.val+1,by omega⟩ else 0)=0:=by
       split_ifs with q t u v <;> first | (subst q;exact absurd rfl p) | omega | simp
      rw[m,JI]
    . intro h;exact absurd (Qd i) h
  . rw[Ue b,JI]
    by_cases f:i.val=d'/\j.val < d'
    . rw[<- UW (s₁:={i,j}) (Vj _) (fun k _ n=>by
       simp only[Vg,Vh,Vu] at n
       have m:(if i=k then (1:J2 N) else if h:i.val=d'/\k.val < d' then (-c)•a ⟨k.val+1,by omega⟩ else 0) *
         (if k=j then (1:J2 N) else if h:k.val=d'/\j.val < d' then c•a ⟨j.val+1,by omega⟩ else 0)=0:=by
        split_ifs <;> first | (exfalso;exact n.1 (Eq.symm ‹_›)) | (exfalso;exact n.2 ‹_›) | omega | simp
       rw[m,JI])]
      rw[Vi b];simp[b,Ne.symm b,f.1,f.2,UA]
    . refine Qm fun k _=>?_
      have m:(if i=k then (1:J2 N) else if h:i.val=d'/\k.val < d' then (-c)•a ⟨k.val+1,by omega⟩ else 0) *
        (if k=j then (1:J2 N) else if h:k.val=d'/\j.val < d' then c•a ⟨j.val+1,by omega⟩ else 0)=0:=by
       split_ifs <;> first | (exfalso;exact b (‹i=k›.trans ‹k=j›)) | (exfalso;exact f (‹i=k› ▸ ‹k.val=d'/\j.val < d'›)) | (exfalso;exact f (‹k=j› ▸ ‹i.val=d'/\k.val < d'›)) | omega | simp
      rw[m,JI]
 refine ⟨g s,?_⟩;simpa only [UE] using g (-s)
lemma z0c {d' N:ℕ}:(zt (d:=d'+1) fun i j=>if (i.val=0/\j.val=d')\/(j.val < d'/\i.val=j.val+1) then (1:J2 N) else 0)*(zt (d:=d'+1) fun i j=>if (i.val=d'/\j.val=0)\/(i.val < d'/\j.val=i.val+1) then (1:J2 N) else 0)=1/\(zt (d:=d'+1) fun i j=>if (i.val=d'/\j.val=0)\/(i.val < d'/\j.val=i.val+1) then (1:J2 N) else 0)*(zt (d:=d'+1) fun i j=>if (i.val=0/\j.val=d')\/(j.val < d'/\i.val=j.val+1) then (1:J2 N) else 0)=1:=by
 constructor
 . rw[qk,<- y9];congr 1;ext i j r c
   rw[Vr];let k0:O (d'+1):=if h0:i.val=0 then ⟨d',by omega⟩ else ⟨i.val-1,by omega⟩
   rw[Ql k0]
   . by_cases g:i.val=0
     . have b:k0=⟨d',by omega⟩:=by simp only[k0,g,dite_true]
       rw[b]
       by_cases a:i=j
       . subst a;simp[g]
       . have u:j.val≠0:=fun h=>a (U2 (g.trans h.symm))
         simp[g,a,u]
     . have b:k0=⟨i.val-1,by omega⟩:=by simp only[k0,g,dite_false]
       rw[b];have n:i.val-1 < d':=(by omega);have s:i.val=i.val-1+1:=(by omega)
       by_cases a:i=j
       . subst a;rw[Ud (QX ⟨n,s⟩),Ud (QX ⟨n,s⟩),Us,Ud rfl]
       . have y:j.val≠i.val-1+1:=fun h=>a (U2 (by omega))
         have x:i.val < d'+1:=i.isLt
         rw[Ud (QX ⟨n,s⟩),Ue (by rintro (⟨p,_⟩ | ⟨_,q⟩) <;> (dsimp only at *;omega)),
          Uw,Ue a,JI]
   . intro k _ f
     have h0:(if (i.val=0/\k.val=d')\/(k.val < d'/\i.val=k.val+1) then (1:J2 N) else 0)=0:=by
       rw[Ue];rintro (⟨p,q⟩ | ⟨p,q⟩)
       . apply f;apply U2;dsimp only[k0];rw[Uf p];exact q
       . apply f;apply U2;dsimp only[k0];rw[Ug (by omega)];dsimp;omega
     rw[h0,Ux,JI]
   . intro h;exact absurd (Qd k0) h
 . rw[qk,<- y9];congr 1;ext i j r c
   rw[Vr];let k0:O (d'+1):=if h0:i.val=d' then ⟨0,by omega⟩ else ⟨i.val+1,by omega⟩
   rw[Ql k0]
   . by_cases m:i.val=d'
     . have b:k0=⟨0,by omega⟩:=by simp only[k0,m,dite_true]
       rw[b]
       by_cases a:i=j
       . subst a;simp[m]
       . have v:j.val≠d':=fun h=>a (U2 (m.trans h.symm))
         simp[m,a,v]
     . have b:k0=⟨i.val+1,by omega⟩:=by simp only[k0,m,dite_false]
       rw[b];have t:i.val < d':=(by omega)
       by_cases a:i=j
       . subst a;simp[t]
       . have w:i.val≠j.val:=fun h=>a (U2 h)
         simp[t,a,w,show i.val+1≠0 by omega]
   . intro k _ f
     have h0:(if (i.val=d'/\k.val=0)\/(i.val < d'/\k.val=i.val+1) then (1:J2 N) else 0)=0:=by
       rw[Ue];rintro (⟨p,q⟩ | ⟨p,q⟩)
       . apply f;apply U2;dsimp only[k0];rw[Uf p];exact q
       . apply f;apply U2;dsimp only[k0];rw[Ug (by omega)];dsimp;omega
     rw[h0,Ux,JI]
   . intro h;exact absurd (Qd k0) h
lemma x5 {X:Type}[J5 X] {d' N:ℕ}(a:O (d'+2)->C(X,J2 N)) (x:X) (w:J) :
   let bCoeff (j:O (d'+1)):J2 N:=∑ l:O (d'+2),if j.val<=l.val then w^(l.val-j.val)•a l x else 0
   (zt (d:=d'+1) fun i j=>if i=j then (1:J2 N)
     else if h:i.val=d'/\j.val < d' then (-1:J)•bCoeff ⟨j.val+1,by omega⟩ else 0) *
   (w•zX a x+qC a x) *
   (zt (d:=d'+1) fun i j=>if j.val<=i.val then (1*w)^(i.val-j.val)•(1:J2 N) else 0) *
   (zt (d:=d'+1) fun i j=>if (i.val=0/\j.val=d')\/(j.val < d'/\i.val=j.val+1) then (1:J2 N) else 0)=zt (d:=d'+1) fun i j=>
       if i=j then (if i.val < d' then (1:J2 N) else y2 a x w) else 0:=by
 intro bCoeff;let L:Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J:=w•zX a x+qC a x;let R1:Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J:=zt (d:=d'+1) fun i j=>if j.val<=i.val then (1*w)^(i.val-j.val)•(1:J2 N) else 0
 let U1:Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J:=zt (d:=d'+1) fun i j=>if i=j then (1:J2 N)
     else if h:i.val=d'/\j.val < d' then (-1:J)•bCoeff ⟨j.val+1,by omega⟩ else 0
 let u:Ja (O ((d'+1)*N)) (O ((d'+1)*N)) J:=zt (d:=d'+1) fun i j=>if (i.val=0/\j.val=d')\/(j.val < d'/\i.val=j.val+1) then (1:J2 N) else 0
 change U1*L*R1*u=_
 have hl:L*R1=zt (d:=d'+1) fun i j=>if i.val < d' then (if j.val=i.val+1 then (1:J2 N) else 0)
     else bCoeff j:=by
   dsimp only[L,zX,qC,coe_mk,R1];rw[vz,jP,qk];congr 1;ext i j r c;rw[Vr]
   by_cases b:i.val < d'
   . let g:O (d'+1):=⟨i.val+1,by omega⟩
     have q:i≠g:=fun h=>by have:=QT Fin.val h;dsimp[g] at this;omega
     rw[<- UW (s₁:={i,g}) (Vj _) (fun k _ t=>by
       simp only[Vg,Vh,Vu] at t;have h1:k.val≠i.val+1:=fun hv=>t.2 (U2 hv)
       have h0:(w•(if i.val < d'/\i=k then (-1:J2 N) else if i.val=d'/\k.val=d' then a ⟨d'+1,by omega⟩ x else 0) +
           (if i.val < d'/\k.val=i.val+1 then (1:J2 N) else if i.val=d' then a ⟨k.val,by omega⟩ x else 0))=0:=by
         simp[b,show i≠k from Ne.symm t.1,h1,show i.val≠d' by omega]
       rw[h0,Ux,JI])]
     rw[Vi q,Ud b];have s:i.val≠d':=(by omega);have v:i.val≠i.val+1:=(by omega)
     by_cases D:j.val<=i.val
     . have y:j.val<=g.val:=by dsimp[g];omega
       have m:j.val≠i.val+1:=(by omega);have z:i.val+1-j.val=(i.val-j.val)+1:=(by omega);rw[Ue m,Ud D,Ud y];have f:g.val=i.val+1:=rfl;simp only[b,s,q,v,f,V7,V5,UN,UO,Ut,Uv,Uu,QI,smul_neg,Yg,JD,JE,JJ,Matrix.neg_apply,JH,QL,JI,z,Vb];ring
     . by_cases H:j.val=i.val+1
       . have y:j.val<=g.val:=by dsimp[g];omega
         have h4:i.val+1-j.val=0:=(by omega);have f:g.val=i.val+1:=rfl;rw[Ud H,Ue D,Ud y];simp[b,s,q,v,f,h4]
       . have y:¬ j.val<=g.val:=by dsimp[g];omega
         simp[b,D,y,H,q,s]
   . have n:i.val=d':=by omega
     rw[Ue b];dsimp only[bCoeff]
     conv_rhs=>rw[Vr,U3]
     simp only[Fin.coe_castSucc]
     have hc:(if j.val<=d'+1 then w^(d'+1-j.val)•a ⟨d'+1,by omega⟩ x else 0) r c=
         (w•a ⟨d'+1,by omega⟩ x*((1*w)^(d'-j.val)•(1:J2 N))) r c:=by
       have hd:j.val<=d'+1:=(by omega);have z:d'+1-j.val=(d'-j.val)+1:=(by omega);simp only[hd,UN,Ut,JD,JE,JR,QF,JH,QL,z,Vb];ring
     have h5:∑ k:O (d'+1),((w•(if i.val < d'/\i=k then (-1:J2 N)
             else if i.val=d'/\k.val=d' then a ⟨d'+1,by omega⟩ x else 0) +
           (if i.val < d'/\k.val=i.val+1 then (1:J2 N)
             else if i.val=d' then a ⟨k.val,by omega⟩ x else 0)) *
           (if j.val<=k.val then (1*w)^(k.val-j.val)•(1:J2 N) else 0)) r c=
         (∑ k:O (d'+1),(if j.val<=k.val then w^(k.val-j.val)•a k.castSucc x else 0) r c) +
         (w•a ⟨d'+1,by omega⟩ x*((1*w)^(d'-j.val)•(1:J2 N))) r c:=by
       have M:∀ k:O (d'+1),((w•(if i.val < d'/\i=k then (-1:J2 N)
              else if i.val=d'/\k.val=d' then a ⟨d'+1,by omega⟩ x else 0) +
             (if i.val < d'/\k.val=i.val+1 then (1:J2 N)
              else if i.val=d' then a ⟨k.val,by omega⟩ x else 0)) *
             (if j.val<=k.val then (1*w)^(k.val-j.val)•(1:J2 N) else 0)) r c=
           (if j.val<=k.val then w^(k.val-j.val)•a k.castSucc x else 0) r c +
           (if k.val=d' then (w•a ⟨d'+1,by omega⟩ x*((1*w)^(d'-j.val)•(1:J2 N))) r c else 0):=fun k=>by
         have he:(⟨k.val,by omega⟩:O (d'+2))=k.castSucc:=rfl;simp only[b,n,he,V5,UO,V7,UN,UH,JJ]
         by_cases h9:k.val=d'
         . have W:j.val<=k.val:=by omega
           have Q:j.val<=d':=(by omega);simp[h9,W,Q,JE,JR,UA]
         . simp only[h9,UO,QI,Ux,Uv,Uu]
           by_cases W:j.val<=k.val
           . simp[W,JE,JR]
           . simp[W]
       simp_rw[M,Qg];congr 1;rw[Ql (⟨d',by omega⟩:O (d'+1))]
       . simp
       . intro k _ t;rw[Ue (fun hv=>t (U2 hv))]
       . intro h;exact absurd (Qd _) h
     rw[h5,<- hc];rfl
 have hf:U1*(L*R1)=zt (d:=d'+1) fun i j=>if i.val < d' then (if j.val=i.val+1 then (1:J2 N) else 0)
     else if j.val=0 then y2 a x w else 0:=by
   rw[hl];dsimp only[U1];rw[qk];congr 1;ext i j r c;rw[Vr]
   by_cases b:i.val < d'
   . rw[Ud b,Ql i]
     . simp[b]
     . intro k _ V
       have h0:(if i=k then (1:J2 N) else if h:i.val=d'/\k.val < d' then (-1:J)•bCoeff ⟨k.val+1,by omega⟩ else 0)=0:=by simp[Ne.symm V,show i.val≠d' by omega]
       rw[h0,Ux,JI]
     . intro h;exact absurd (Qd i) h
   . have n:i.val=d':=by omega
     rw[Ue b]
     by_cases P:j.val=0
     . rw[Ud P,Ql i]
       . simp only[UN,Ut,b,UO];dsimp only[bCoeff,y2];rw[Vr,Vr];refine Qc rfl fun l _=>by simp[P]
       . intro k _ V;have E:k.val < d':=(by have:=Vt V;omega);have m:j.val≠k.val+1:=(by omega);simp[E,m]
       . intro h;exact absurd (Qd i) h
     . rw[Ue P,JI]
       let k0:O (d'+1):=⟨j.val-1,by omega⟩;have S:i≠k0:=fun h=>by have:=QT Fin.val h;dsimp[k0] at this;omega
       rw[<- UW (s₁:={i,k0}) (Vj _) (fun k _ t=>by
         simp only[Vg,Vh,Vu] at t;have E:k.val < d':=(by have:=Vt t.1;omega);have m:j.val≠k.val+1:=fun h=>t.2 (U2 (by dsimp[k0];omega))
         simp[E,m])]
       rw[Vi S];have h6:k0.val < d':=(by dsimp[k0];omega);have U:j.val=k0.val+1:=(by dsimp[k0];omega);have h7:(⟨k0.val+1,by omega⟩:O (d'+1))=j:=U2 U.symm;simp[b,n,S,h6,U,h7]
 rw[JB U1,hf];dsimp only[u];rw[qk];congr 1;ext i j r c;rw[Vr]
 by_cases b:i.val < d'
 . let k0:O (d'+1):=⟨i.val+1,by omega⟩
   rw[Ql k0]
   . by_cases p:i=j
     . subst p;simp[b,k0]
     . have h8:k0.val≠0:=by dsimp[k0];omega
       have R:i.val≠j.val:=fun h=>p (U2 h)
       simp[b,p,k0,h8,R]
   . intro k _ hh
     have h1:k.val≠i.val+1:=fun h=>hh (U2 h)
     simp[b,h1]
   . intro h;exact absurd (Qd k0) h
 . have n:i.val=d':=by omega
   rw[Ql (⟨0,by omega⟩:O (d'+1))]
   . by_cases p:i=j
     . subst p;simp[b,n]
     . have Q:j.val≠d':=fun h=>p (U2 (n.trans h.symm))
       simp[b,n,p,Q]
   . intro k _ hm
     have hg:k.val≠0:=fun h=>hm (U2 h)
     simp[b,hg]
   . intro h;exact absurd (Qd _) h
lemma qU {X:Type}[J5 X][J6 X][J7 X] {d' N:ℕ}(a:O (d'+2)->C(X,J2 N)) (f:G2 (X×S1) N) (g:∀ x z,f.val (x,z)=y2 a x (z:J)):∃ (L:G2 (X×S1) ((d'+1)*N)),(∀ x z,L.val (x,z)=(z:J)•zX a x+qC a x)/\K.e (zj L)=K.e (zj f)+((d'*N:ℕ):K (X×S2)):=by
 let d:ℕ:=d'+1;let y (x:X) (w:J) (j:O d):J2 N:=∑ l:O (d'+2),if j.val<=l.val then w^(l.val-j.val)•a l x else 0
 have V:∀ j:O d,Continuous (fun p:X×S1=>y p.1 (p.2:J) j):=fun j=>
  Jp _ fun l _=>by
    split_ifs
    . exact((zn.comp Jk).pow _).smul ((a l).continuous.comp Jj)
    . exact Jh
 let M:G2 ((X×S1)×J0) (d*N):=⟨⟨fun q=>zt (d:=d) fun i j=>
      if j.val<=i.val then (((q.2:J)*(q.1.2:J))^(i.val-j.val))•(1:J2 N) else 0,
    qM fun i j=>by
      split_ifs
      . exact(((Jr.comp (Ji.comp Jk)).mul (zn.comp (Jk.comp Jj))).pow _).smul Jh
      . exact Jh⟩,
   ⟨fun q=>zt (d:=d) fun i j=>
      if i=j then (1:J2 N)
      else if i.val=j.val+1 then (-((q.2:J)*(q.1.2:J)))•(1:J2 N)
      else 0,
    qM fun i j=>by
      split_ifs
      . exact Jh
      . exact(((Jr.comp (Ji.comp Jk)).mul (zn.comp (Jk.comp Jj))).neg).smul Jh
      . exact Jh⟩,
   fun q=>(z0a (q.1.2:J) (q.2:J)).1,
   fun q=>(z0a (q.1.2:J) (q.2:J)).2⟩
 let Q:G2 ((X×S1)×J0) (d*N):=⟨⟨fun q=>zt (d:=d) fun i j=>
      if i=j then (1:J2 N)
      else if h:i.val=d'/\j.val < d' then (-(q.2:J))•y q.1.1 (q.1.2:J) ⟨j.val+1,by omega⟩
      else 0,
    qM fun i j=>by
      split_ifs
      . exact Jh
      . exact(Jr.comp (Ji.comp Jk)).neg.smul
          ((V _).comp Jj)
      . exact Jh⟩,
   ⟨fun q=>zt (d:=d) fun i j=>
      if i=j then (1:J2 N)
      else if h:i.val=d'/\j.val < d' then (q.2:J)•y q.1.1 (q.1.2:J) ⟨j.val+1,by omega⟩
      else 0,
    qM fun i j=>by
      split_ifs
      . exact Jh
      . exact(Jr.comp (Ji.comp Jk)).smul
          ((V _).comp Jj)
      . exact Jh⟩,
   fun q=>(z0b (y q.1.1 (q.1.2:J)) (q.2:J)).1,
   fun q=>(z0b (y q.1.1 (q.1.2:J)) (q.2:J)).2⟩
 let E:Ja (O (d*N)) (O (d*N)) J:=zt (d:=d) fun i j=>if (i.val=0/\j.val=d')\/(j.val < d'/\i.val=j.val+1) then (1:J2 N) else 0
 let m:Ja (O (d*N)) (O (d*N)) J:=zt (d:=d) fun i j=>if (i.val=d'/\j.val=0)\/(i.val < d'/\j.val=i.val+1) then (1:J2 N) else 0
 let h0:G2 X (d*N):=⟨const X E,const X m,
   fun _=>z0c.1,fun _=>z0c.2⟩
 let n:G2 (X×S1) (d*N):=⟨⟨fun p=>zt (d:=d) fun i j=>
      if i=j then (if i.val < d' then (1:J2 N) else f.val p) else 0,
    qM fun i j=>by
      split_ifs
      . exact Jh
      . exact f.val.continuous
      . exact Jh⟩,
   ⟨fun p=>zt (d:=d) fun i j=>
      if i=j then (if i.val < d' then (1:J2 N) else f.inv p) else 0,
    qM fun i j=>by
      split_ifs
      . exact Jh
      . exact f.inv.continuous
      . exact Jh⟩,
   fun p=>by
     change zt _*zt _ = 1;rw[qk,<- y9];congr 1;ext i j r c;rw[Vr,Ql i]
     . by_cases W:i=j
       . subst W;by_cases hi:i.val < d' <;> simp[hi,f.mul_inv]
       . simp[W]
     . intro k _ hd;simp[hd.symm]
     . intro h;exact absurd (Qd i) h,
   fun p=>by
     change zt _*zt _ = 1;rw[qk,<- y9];congr 1;ext i j r c;rw[Vr,Ql i]
     . by_cases W:i=j
       . subst W;by_cases hi:i.val < d' <;> simp[hi,f.inv_mul]
       . simp[W]
     . intro k _ hd;simp[hd.symm]
     . intro h;exact absurd (Qd i) h⟩
 let U:G2 (X×S1) (d*N):=Q.comp ⟨fun p=>(p,1),Jl.prodMk Jh⟩;let D:G2 (X×S1) (d*N):=M.comp ⟨fun p=>(p,1),Jl.prodMk Jh⟩;let L:G2 (X×S1) (d*N):=((U.symm.mul n).mul (h0.symm.comp fst)).mul D.symm
 have h4:∀ x z,L.val (x,z)=(z:J)•zX a x+qC a x:=fun x z=>by
  have P:=x5 a x (z:J);rw[<- g x z] at P;have hD:n.val (x,z)=zt (d:=d) fun i j=>if i=j then (if i.val < d' then (1:J2 N) else f.val (x,z)) else 0:=rfl
  change U.inv (x,z)*n.val (x,z)*m*D.inv (x,z)=_;rw[hD,<- P];have hn:U.inv (x,z)*U.val (x,z)=1:=U.inv_mul (x,z);have ho:D.val (x,z)*D.inv (x,z)=1:=D.mul_inv (x,z);have hp:E*m=1:=h0.mul_inv x
  calc
    U.inv (x,z)*(U.val (x,z)*((z:J)•zX a x+qC a x)*D.val (x,z)*E)*m*D.inv (x,z)
      = (U.inv (x,z)*U.val (x,z))*((z:J)•zX a x+qC a x)*D.val (x,z)*(E*m)*D.inv (x,z):=by
        simp[JB]
    _ = ((z:J)•zX a x+qC a x)*(D.val (x,z)*D.inv (x,z)):=by
        rw[hn,hp,Ut,Us,JB]
    _ = (z:J)•zX a x+qC a x:=by rw[ho,Us]
 let H:G2 ((X×S1)×J0) (d*N):=((Q.mul (L.comp fst)).mul M).mul ((h0.comp fst).comp fst)
 have hr:∀ p,H.val (p,0)=(L.mul (h0.comp fst)).val p:=fun⟨x,z⟩=>by
  have hs:Q.val ((x,z),0)=1:=by
    dsimp only[Q,coe_mk];rw[<- y9];congr 1;ext i j r c;split_ifs <;> simp
  have ht:M.val ((x,z),0)=1:=by
    dsimp only[M,coe_mk];rw[<- y9];congr 1;ext i j r c
    by_cases W:i=j
    . subst W;simp
    . rw[Ue W]
      split_ifs with hB
      . have S:i.val-j.val≠0:=by have:=Vt W;omega
        simp[UQ S]
      . rfl
  change Q.val ((x,z),0)*L.val (x,z)*M.val ((x,z),0)*E=L.val (x,z)*E;rw[hs,ht,Ut,Us]
 have hu:∀ p,H.val (p,1)=n.val p:=fun⟨x,z⟩=>by change U.val (x,z)*L.val (x,z)*D.val (x,z)*E=n.val (x,z);rw[h4 x z];have P:=x5 a x (z:J);rw[<- g x z] at P;exact P
 have he:K.e (zj L)=K.e (zj n):=by rw[<- x2 L h0];exact yN H hr hu
 have hf:K.e (zj n)=K.e (zj f)+((d'*N:ℕ):K (X×S2)):=by
  let R:G2 (X×S1) (d'*N+N):=(G2.Z2 (d'*N)).directSum f;have h9:K.e (zj R)=K.e (zj f)+((d'*N:ℕ):K (X×S2)):=(by rw[wA,UA];congr 1;have hc:(G2.Z2 (d'*N):G2 (X×S1) (d'*N))=(G2.Z2 (d'*N):G2 X (d'*N)).comp fst:=rfl;rw[hc,wk]);rw[<- h9]
  let h5:O d×O N≃ O (d'*N) ⊕ O N:={
      toFun:=fun p=>if h:p.1.val < d' then inl (J4 (⟨p.1.val,h⟩,p.2)) else inr p.2
      invFun:=fun s=>match s with
        | inl k=>let (a,i):=J4.symm k;(⟨a.val,by have:=a.isLt;dsimp only[d];omega⟩,i)
        | inr i=>(⟨d',by dsimp only[d];omega⟩,i)
      left_inv:=fun⟨a,i⟩=>by
        by_cases h:a.val < d'
        . simp[h,JX]
        . have hg:a=⟨d',by dsimp only[d];omega⟩:=
           U2 (by dsimp only;have:=a.isLt;dsimp only[d] at this;omega)
          simp[h,hg]
      right_inv:=fun s=>by
        cases s with
        | inl k=>
          rcases hk:J4.symm k with ⟨a,i⟩;have hh:a.val < d':=a.isLt;simp only[hk,hh,dite_true];congr 1;have h1:(⟨a.val,hh⟩:O d')=a:=U2 rfl;rw[h1,<- hk,JY]
        | inr i=>simp }
  let e0:O (d*N)≃ O (d'*N+N):=(J4.symm.trans h5).trans J3;let e:O (d*N+d*N)≃ O ((d'*N+N)+(d'*N+N)):=(J3.symm.trans (sumCongr e0 e0)).trans J3
  have h6:∀ p u v,R.val p (e0 u) (e0 v)=n.val p u v /\
      R.inv p (e0 u) (e0 v)=n.inv p u v:=by
    intro p u v;obtain⟨⟨a,i⟩,rfl⟩:=J4.surjective u;obtain⟨⟨b,j⟩,rfl⟩:=J4.surjective v;dsimp only[R,n,G2.directSum,G2.Z2,coe_mk,e0,h5,trans_apply,coe_fn_mk];rw[JX,JX,qh,qh]
    by_cases ha:a.val < d' <;> by_cases hb:b.val < d'
    . simp only[ha,hb,dite_true,zi,JX,JF,VA,Prod.mk.injEq,Yh]
      by_cases h2:a=b
      . subst h2;simp[JF]
      . have S:a.val≠b.val:=fun h=>h2 (U2 h)
        simp[h2,S]
    . have S:a≠b:=fun h=>by subst h;exact hb ha
      simp[ha,hb,S,zi]
    . have S:a≠b:=fun h=>by subst h;exact ha hb
      simp[ha,hb,S,zi]
    . have hv:a.val=d':=by omega
      have hw:b.val=d':=(by omega);have h2:a=b:=U2 (hv.trans hw.symm);simp[ha,hb,h2,zi]
  rw[<- K.k7,<- K.k7];refine K.k9 e _ _ _ _ (fun⟨x,q⟩ u v=>?_);rcases zV q with ⟨t,z,rfl⟩;change zu t (R.val (x,z)) (R.inv (x,z)) (e u) (e v)=zu t (n.val (x,z)) (n.inv (x,z)) u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v
  rcases su with u1 | u1 <;> rcases sv with v1 | v1 <;>
    simp only[e,Q0,zu,JX,VW,Vc,Vd,ye,yW,yX,wj,JH,JF,QL,VA,(h6 (x,z) u1 v1).1,(h6 (x,z) u1 v1).2]
 exact ⟨L,h4,he.trans hf⟩
def qr {N:ℕ}(A:J2 N) (Linv:S1->J2 N):J2 N:=zW (fun a=>(z5 a:J)•(Linv (z5 a)*A))
def yY {N:ℕ}(A:J2 N) (Linv:S1->J2 N):J2 N:=zW (fun a=>(z5 a:J)•(A*Linv (z5 a)))
lemma km {N:ℕ}(A B:J2 N) (Linv:C(S1,J2 N)) (b:∀ z:S1,((z:J)•A+B)*Linv z=1) (a:∀ z:S1,Linv z*((z:J)•A+B)=1):yY A Linv*A=A*qr A Linv/\yY A Linv*B=B*qr A Linv:=by
 have d:Continuous (fun c:J1=>Linv (z5 c)):=Linv.continuous.comp zr;have h:Continuous (fun c:J1=>(z5 c:J)•(A*Linv (z5 c))):=(zn.comp zr).smul (zb Jh d);have i:Continuous (fun c:J1=>(z5 c:J)•(Linv (z5 c)*A)):=(zn.comp zr).smul (zb d Jh);constructor
 . dsimp only[yY,qr];rw[wo h A,yy A i];congr 1;funext c;simp only[JD,JE,JB]
 . dsimp only[yY,qr]
   rw[wo h B,yy B i]
   have f:(fun c:J1=>(z5 c:J)•(A*Linv (z5 c))*B)=
     fun c=>(z5 c:J)•A-((z5 c:J)^2)•(A*Linv (z5 c)*A):=by
    funext c;have j:B=((z5 c:J)•A+B)-(z5 c:J)•A:=(by abel)
    calc
     (z5 c:J)•(A*Linv (z5 c))*B
       = (z5 c:J)•(A*(Linv (z5 c)*(((z5 c:J)•A+B)-(z5 c:J)•A))):=by
        conv_lhs=>rw[j]
        simp only[JD,JB]
     _ = (z5 c:J)•(A*(1-(z5 c:J)•(Linv (z5 c)*A))):=by
        rw[UJ,a (z5 c),JE]
     _ = (z5 c:J)•A-((z5 c:J)^2)•(A*Linv (z5 c)*A):=by
        rw[UJ,Us,JE,smul_sub,QF,sq,JB]
   have g:(fun c:J1=>B*((z5 c:J)•(Linv (z5 c)*A)))=
     fun c=>(z5 c:J)•A-((z5 c:J)^2)•(A*Linv (z5 c)*A):=by
    funext c;have j:B=((z5 c:J)•A+B)-(z5 c:J)•A:=(by abel)
    calc
     B*((z5 c:J)•(Linv (z5 c)*A))
       = (z5 c:J)•(((((z5 c:J)•A+B)-(z5 c:J)•A)*Linv (z5 c))*A):=by
        conv_lhs=>rw[j]
        simp only[JE,JB]
     _ = (z5 c:J)•((1-(z5 c:J)•(A*Linv (z5 c)))*A):=by
        rw[UI,b (z5 c),JD]
     _ = (z5 c:J)•A-((z5 c:J)^2)•(A*Linv (z5 c)*A):=by
        rw[UI,Ut,JD,smul_sub,QF,sq]
   rw[f,g]
lemma jA {α β b:Type}[J5 α][J5 β][J5 b] {f:α->β->b}(c:Continuous (Function.uncurry f)) (a:α):Continuous (f a):=c.comp (Jh.prodMk Jl)
lemma z0h {N:ℕ}(A B:J2 N) (Linv:C(S1,J2 N)) (d:∀ z:S1,((z:J)•A+B)*Linv z=1) (f:∀ z:S1,Linv z*((z:J)•A+B)=1):qr A Linv*qr A Linv=qr A Linv/\yY A Linv*yY A Linv=yY A Linv:=by
 let Q:=qr A Linv;let P:=yY A Linv;have ⟨hPA,hPB⟩:=km A B Linv d f;have h5:Continuous (fun n:J1=>Linv (z5 n)):=Linv.continuous.comp zr;have hV:Continuous (fun n:J1=>(z5 n:J)•(Linv (z5 n)*A)):=(zn.comp zr).smul (zb h5 Jh)
 have hL:∃ r:J1,1 < r/\∀ w:J,1<=‖w‖->‖w‖<=r->(w•A+B).det≠0:=by
  let h0:Set J:={w | 1<=‖w‖/\‖w‖<=2/\(w•A+B).det=0};have h8:Continuous (fun w:J=>(w•A+B).det):=qJ ((Jl.smul Jh).add Jh)
  have h9:IsCompact h0:=by
    have l7:Jc h0:=(Ub Jh Jo).inter
        ((Ub Jo Jh).inter (Uc h8 Jh))
    have hf:h0 ⊆ closedBall (0:J) 2:=fun w hw=>by rw[Qz,QA];exact hw.2.1
    exact(VJ (0:J) 2).of_isClosed_subset l7 hf
  by_cases hv:h0.Nonempty
  . rcases h9.exists_isMinOn hv Jo.continuousOn with ⟨U,h7,l6⟩
    have lc:1<‖U‖:=by refine UU h7.1 (fun he=>?_);let hx:S1:=⟨U,by rw[Qy,QA];exact he.symm⟩;have v:(U•A+B).det*(Linv hx).det=1:=(by rw[<- JP,d hx,JQ]);rw[h7.2.2,Ux] at v;exact V8 v
    refine ⟨(1+‖U‖)/2,by linarith,fun w v E hm=>?_⟩;have D:w∈h0:=⟨v,by linarith [h7.2.1],hm⟩;have lb:‖U‖<=‖w‖:=l6 D;linarith
  . rw[Set.not_nonempty_iff_eq_empty] at hv;refine ⟨2,by norm_num,fun w v E hm=>?_⟩;have D:w∈h0:=⟨v,E,hm⟩;rw[hv] at D;exact D
 rcases hL with ⟨r,W,V⟩;let q (w:J):J2 N:=w•A+B;let g (w:J):J2 N:=(q w).det⁻¹•(q w).adjugate
 have H:∀ w:J,1<=‖w‖->‖w‖<=r->q w*g w=1/\g w*q w=1:=fun w v E=>by
  have hd:=V w v E;constructor
  . dsimp only[g];rw[JE,Matrix.mul_adjugate,QF,Ul hd,QG]
  . dsimp only[g];rw[JD,Yy,QF,Ul hd,QG]
 have ha:∀ z:S1,g (z:J)=Linv z:=fun z=>by
  have v:=(H (z:J) (by rw[yr]) (by rw[yr];exact W.le)).2
  calc
    g (z:J)=g (z:J)*(q (z:J)*Linv z):=by rw[d z,Us]
    _ = Linv z:=by rw[<- JB,v,Ut]
 have s:ContinuousOn g {w:J | 1<=‖w‖/\‖w‖<=r}:=by have R:Continuous q:=(Jl.smul Jh).add Jh;have hy:Continuous (fun w=>(q w).det):=qJ R;have hz:Continuous (fun w=>(q w).adjugate):=wv R;exact(hy.continuousOn.inv₀ fun w hw=>V w hw.1 hw.2).smul hz.continuousOn
 have S:∀ w:J,1<=‖w‖->‖w‖<=r->∀ i j:O N,
    HasDerivAt (fun u=>g u i j) (-(g w*A*g w) i j) w:=by
  intro w v E i j;have hn:(q w).det≠0:=V w v E;have hO:IsOpen {u:J | (q u).det≠0}:=isOpen_ne.preimage (qJ ((Jl.smul Jh).add Jh));have hg:ContinuousAt g w:=(by have R:Continuous q:=(Jl.smul Jh).add Jh;exact((qJ R).continuousAt.inv₀ hn).smul (wv R).continuousAt);rw[hasDerivAt_iff_tendsto_slope_zero]
  have hP:Filter.Tendsto (fun h:J=>-(g (w+h)*A*g w) i j) (nhdsWithin 0 {0}ᶜ)
      (nhds (-(g w*A*g w) i j)):=by
    have hA:Filter.Tendsto (fun h:J=>g (w+h)) (nhdsWithin 0 {0}ᶜ) (nhds (g w)):=hg.tendsto.comp ((Jh.add Jl).tendsto' 0 w (Uu w) |>.mono_left VI);have l8:Continuous (fun M:J2 N=>-(M*A*g w) i j):=((z2.mp (zb (zb Jl Jh) Jh)) i j).neg;exact(l8.tendsto _).comp hA
  refine hP.congr' ?_
  have l9:∀ᶠ h:J in nhdsWithin 0 {0}ᶜ,(q (w+h)).det≠0/\h≠0:=by
    have D:{u:J | (q u).det≠0}∈nhds w:=hO.mem_nhds hn;have hA:∀ᶠ h:J in nhds (0:J),(q (w+h)).det≠0:=((Jh.add Jl).tendsto' 0 w (Uu w)).eventually D;exact(hA.filter_mono VI).and self_mem_nhdsWithin
  filter_upwards [l9] with h ⟨hdet_wh,hh0⟩
  have hq:g (w+h)*q (w+h)=1:=by dsimp only[g];rw[JD,Yy,QF,Ul hdet_wh,QG]
  have hQ:g (w+h)-g w=(-h)•(g (w+h)*A*g w):=by
    have hr:q (w+h)-q w=h•A:=by dsimp only[q];ext r c;simp[JJ,JK,JH];ring
    have hR:∀ M₁ M₂:J2 N,-(M₁*(h•A)*M₂)=(-h)•(M₁*A*M₂):=
      fun M₁ M₂=>by rw[JE,JD,<- neg_smul]
    calc
      g (w+h)-g w
        = g (w+h)*(q w*g w)-(g (w+h)*q (w+h))*g w:=by
          rw[(H w v E).1,hq,Us,Ut]
      _ = g (w+h)*(q w-q (w+h))*g w:=by
          rw[JW,JV,JB,JB]
      _ = -(g (w+h)*(q (w+h)-q w)*g w):=by
          rw[<- neg_sub (q (w+h)) (q w),Matrix.mul_neg,Yg]
      _ = (-h)•(g (w+h)*A*g w):=by rw[hr];exact hR _ _
  have hW:=QU (QU hQ i) j;simp only[JK,JH,QL,neg_mul] at hW;rw[QL,hW,mul_neg,<- Uy,Ul hh0,Ut]
 have hB:Q=zW (fun m=>((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A)):=by
  ext i j
  have v:Q i j=zy (fun n=>((1:J1)*(z5 n:J))•(g ((1:J1)*(z5 n:J))*A) i j):=by
    dsimp only[Q,qr,zW];rw[JG];refine w8 fun n=>?_
    rw[Qw,Ut,ha];rfl
  rw[v];dsimp only[zW];rw[JG];symm;refine xI V3 W.le (F:=fun w=>w*(g w*A) i j) (F':=fun w=>(g w*A) i j-w*(g w*A*g w*A) i j) (fun w hJ hK=>?_) ?_
  . have hM:HasDerivAt (fun u=>(g u*A) i j) (-(g w*A*g w*A) i j) w:=by
      have hZ:(fun u=>(g u*A) i j)=fun u=>∑ k:O N,g u i k*A k j:=(by ext u;rw[JC]);rw[hZ];have hd:=HasDerivAt.fun_sum (u:=univ) fun k _=>(S w hJ hK i k).mul_const (A k j)
      have l0:-(g w*A*g w*A) i j=∑ k:O N,-(g w*A*g w) i k*A k j:=by
        rw[JC,<- Finset.sum_neg_distrib];refine Qc rfl fun k _=>by simp
      rw[l0];exact hd
    have hS:=(hasDerivAt_id w).mul hM
    rw[show(g w*A) i j-w*(g w*A*g w*A) i j=
        1*(g w*A) i j+w*-(g w*A*g w*A) i j by ring]
    exact hS
  . have hb:Continuous (fun M:J2 N=>M i j):=(Jn j).comp (Jn i)
    have ho:∀ {F G:J->J2 N},ContinuousOn F {w:J | 1<=‖w‖/\‖w‖<=r}->ContinuousOn G {w:J | 1<=‖w‖/\‖w‖<=r}->ContinuousOn (fun w=>F w*G w) {w:J | 1<=‖w‖/\‖w‖<=r}:=fun {F G} hF hG=>(zb Jj Jk).comp_continuousOn (hF.prodMk hG)
    have v:ContinuousOn (fun w=>(g w*A) i j) {w:J | 1<=‖w‖/\‖w‖<=r}:=hb.comp_continuousOn (ho s Jx);have E:ContinuousOn (fun w=>(g w*A*g w*A) i j) {w:J | 1<=‖w‖/\‖w‖<=r}:=hb.comp_continuousOn (ho (ho (ho s Jx) s) Jx);exact v.sub (continuousOn_id.mul E)
 have h4:Q*Q=Q:=by
  have x:∀ m:J1,‖(r:J)*(z5 m:J)‖=r:=fun m=>by rw[US,UY,Qq (V3.trans W).le,yr,Us]
  have hh:Continuous (fun m:J1=>g ((r:J)*(z5 m:J))):=s.comp_continuous (Jh.mul (zn.comp zr))
      fun m=>⟨by rw[x];exact W.le,by rw[x]⟩
  have hX:Continuous (fun m:J1=>((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A)):=(Jh.mul (zn.comp zr)).smul (zb hh Jh);have y:∀ m n:J1,(r:J)*(z5 m:J)-(z5 n:J)≠0:=fun m n h=>by have E:=QT norm (Uq.mp h);rw[x,yr] at E;linarith
  have l1:∀(m n:J1),
      let w:J:=(r:J)*(z5 m:J);let z:J:=(z5 n:J)
      w•(g w*A)*(z•(Linv (z5 n)*A))=
        (w/(w-z))•(z•(Linv (z5 n)*A))-(z/(w-z))•(w•(g w*A)):=by
    intro m n w z;have hJ:1<=‖w‖:=(by rw[x];exact W.le);have hK:‖w‖<=r:=(by rw[x]);have hY:w-z≠0:=y m n
    have hC:(w-z)•(g w*A*Linv (z5 n))=Linv (z5 n)-g w:=by
      have hf:q w-q z=(w-z)•A:=by dsimp only[q];ext a b;simp[JK,JJ,JH];ring
      calc
        (w-z)•(g w*A*Linv (z5 n))
          = g w*((w-z)•A)*Linv (z5 n):=by simp[JE,JD]
        _ = g w*(q w-q z)*Linv (z5 n):=by rw[hf]
        _ = (g w*q w)*Linv (z5 n)-g w*(q z*Linv (z5 n)):=by
           rw[JW,JV,JB,JB]
        _ = Linv (z5 n)-g w:=by rw[(H w hJ hK).2,d (z5 n),Ut,Us]
    have l2:g w*A*Linv (z5 n)=(w-z)⁻¹•(Linv (z5 n)-g w):=by rw[<- hC,QF,Ul hY,QG]
    calc
      w•(g w*A)*(z•(Linv (z5 n)*A))
        = (w*z)•((g w*A*Linv (z5 n))*A):=by
          simp only[JD,JE,QF,JB,UB z w]
      _ = (w*z*(w-z)⁻¹)•(Linv (z5 n)*A-g w*A):=by
          rw[l2,JD,QF,JV]
      _ = (w/(w-z))•(z•(Linv (z5 n)*A))-(z/(w-z))•(w•(g w*A)):=by
          rw[smul_sub,QF,QF];congr 1 <;> (congr 1;field_simp[hY])
  ext i j
  have la:(Q*Q) i j=zy (fun m=>zy (fun n=>(((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A) *
          ((z5 n:J)•(Linv (z5 n)*A))) i j)):=by
    rw[show Q*Q=zW (fun m=>((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A))*Q by rw[<- hB],
      wo hX Q]
    dsimp only[zW];rw[JG];refine w8 fun m=>?_;dsimp only[Q,qr];rw[yy _ hV];rfl
  rw[la];let T1:J1->J1->J:=fun m n=>(((r:J)*(z5 m:J))/((r:J)*(z5 m:J)-(z5 n:J)))*((z5 n:J)•(Linv (z5 n)*A)) i j
  let T2:J1->J1->J:=fun m n=>((z5 n:J)/((r:J)*(z5 m:J)-(z5 n:J)))*(((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A)) i j
  have hj:Continuous (fun p:J1×J1=>(r:J)*(z5 p.1:J)):=Jh.mul ((zn.comp zr).comp Jj);have hk:Continuous (fun p:J1×J1=>(z5 p.2:J)):=(zn.comp zr).comp Jk;have h6:Continuous (Function.uncurry T1):=(hj.div (hj.sub hk) fun p=>y p.1 p.2).mul ((z2.mp hV) i j |>.comp Jk);have hp:Continuous (Function.uncurry T2):=(hk.div (hj.sub hk) fun p=>y p.1 p.2).mul ((z2.mp hX) i j |>.comp Jj)
  have hD:∀ m,zy (fun n=>(((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A)*((z5 n:J)•(Linv (z5 n)*A))) i j)=
      zy (T1 m)-zy (T2 m):=fun m=>by
    rw[show(fun n=>(((r:J)*(z5 m:J))•(g ((r:J)*(z5 m:J))*A)*((z5 n:J)•(Linv (z5 n)*A))) i j)=fun n=>T1 m n-T2 m n from
      funext fun n=>by rw[l1 m n];simp only[JK,JH,QL,T1,T2]]
    exact wV (jA h6 m) (jA hp m)
  rw[w8 hD,wV (wB h6) (wB hp)]
  have hE:zy (fun m=>zy (T2 m))=0:=by
    have hT:∀ m,zy (T2 m)=0:=fun m=>by
      dsimp only[T2];rw[y4];have hu:‖((r:J)*(z5 m:J))⁻¹‖<1:=(by rw[Vs,x];exact VF W);have hw:(r:J)*(z5 m:J)≠0:=Va (Vz.mpr (V3.trans W).ne') (q0 _);let u:J:=((r:J)*(z5 m:J))⁻¹
      have he:(fun n=>(z5 n:J)/((r:J)*(z5 m:J)-(z5 n:J)))=
          fun n=>u/((z5 (0-n):J)-u):=funext fun n=>by
        dsimp only[u];rw[zero_sub,ky];have v:=y m n;have hs:=q0 (z5 n)
        have E:(z5 n:J)⁻¹-((r:J)*(z5 m:J))⁻¹≠0:=fun h=>v <|
          Uq.mpr (by simpa using (QT Inv.inv (Uq.mp h)).symm)
        rw[div_eq_div_iff v E,UJ,Uk hs,UB _ (_-_),UI,Uk hw]
      have l4:Function.Periodic (fun t=>u/((z5 t:J)-u)) (2*pi):=fun t=>by change u/((z5 (t+2*pi):J)-u)=_;rw[vY]
      rw[he,va l4 0,jz hu,Ux]
    rw[w8 hT,vX]
  have hH:zy (fun m=>zy (T1 m))=Q i j:=by
    have hU:zy (fun m=>zy (T1 m))=zy (fun n=>zy (fun m=>T1 m n)):=(by dsimp only[zy];rw[VH,smul_comm];congr 1;rw[vr yH.le yH.le h6.continuousOn,<- VH]);rw[hU];dsimp only[Q,qr,zW];rw[JG];refine w8 fun n=>?_;dsimp only[T1];rw[y4]
    have hu:‖(r:J)⁻¹*(z5 n:J)‖<1:=(by rw[US,Vs,UY,Qq (V3.trans W).le,yr,Us];exact VF W);have hI:(r:J)≠0:=Vz.mpr (V3.trans W).ne'
    have he:(fun m=>((r:J)*(z5 m:J))/((r:J)*(z5 m:J)-(z5 n:J)))=
        fun m=>(z5 m:J)/((z5 m:J)-(r:J)⁻¹*(z5 n:J)):=funext fun m=>by
      have v:=y m n
      have E:(z5 m:J)-(r:J)⁻¹*(z5 n:J)≠0:=fun h=>v <|
        Uq.mpr (by have:=QT ((r:J)*·) (Uq.mp h);rwa[<- Uy,Uk hI,Ut] at this)
      field_simp[hI,v,E]
    rw[he,vw hu,Ut]
  rw[hH,hE,UD]
 have hl:P*P=P:=by
  have l5:(P*P-P)*((yz:J)•A+B)=0:=by have v:(P*P-P)*A=A*(Q*Q-Q):=(by rw[UI,JB,hPA,<- JB,hPA,JB,UJ]);have E:(P*P-P)*B=B*(Q*Q-Q):=(by rw[UI,JB,hPB,<- JB,hPB,JB,UJ]);rw[UG,JE,v,E,h4,UC,JT,JT,QI,Uu]
  have h3:P*P-P=0:=by
    calc
      P*P-P=(P*P-P)*(((yz:J)•A+B)*Linv yz):=by rw[d yz,Us]
      _ = ((P*P-P)*((yz:J)•A+B))*Linv yz:=(JB _ _ _).symm
      _ = 0:=by rw[l5,Ux]
  exact Uq.mp h3
 exact ⟨h4,hl⟩
lemma xT {N:ℕ}(A B:J2 N) (Linv:C(S1,J2 N)) (g:∀ z:S1,((z:J)•A+B)*Linv z=1) (d:qr A Linv*qr A Linv=qr A Linv) (f:yY A Linv*yY A Linv=yY A Linv) (m:yY A Linv*A=A*qr A Linv) (k:yY A Linv*B=B*qr A Linv) (t:J0) (z:S1):(((z:J)•A+(t:J)•B)*qr A Linv+((t:J)•((z:J)•A)+B)*(1-qr A Linv)).det≠0:=by
 let Q:=qr A Linv;let P:=yY A Linv;have q:Continuous (fun n:J1=>Linv (z5 n)):=Linv.continuous.comp zr
 by_cases hj:(t:J1)=1
 . have hr:(t:J)=1:=by exact_mod_cast hj
   rw[hr,QG,QG];have h0:((z:J)•A+B)*Q+((z:J)•A+B)*(1-Q)=(z:J)•A+B:=(by rw[<- UG,UM,Us]);change(((z:J)•A+B)*Q+((z:J)•A+B)*(1-Q)).det≠0;rw[h0];intro M;have D:((z:J)•A+B).det*(Linv z).det=1:=(by rw[<- JP,g z,JQ]);rw[M,Ux] at D;exact V8 D
 . have h6:(t:J1)<1:=UU t.2.2 hj
   have h7:∀ a b:S1,(a:J)-(t:J)*(b:J)≠0:=fun a b h=>by have h2:=QT norm (Uq.mp h);rw[yr,US,UY,Qq t.2.1,yr,Us] at h2;linarith
   have E:∀ n:J1,(z:J)-(t:J)*(z5 n:J)≠0:=fun n=>h7 z (z5 n)
   have R:∀ n:J1,(z5 n:J)-(t:J)*(z:J)≠0:=fun n=>h7 (z5 n) z
   let x:J2 N:=zW (fun n=>((z5 n:J)/((z:J)-(t:J)*(z5 n:J)))•Linv (z5 n));let v:J2 N:=zW (fun n=>((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•Linv (z5 n));have hd:Continuous (fun n:J1=>((z5 n:J)/((z:J)-(t:J)*(z5 n:J)))•Linv (z5 n)):=((zn.comp zr).div (Jh.sub (Jh.mul (zn.comp zr))) E).smul q;have he:Continuous (fun n:J1=>((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•Linv (z5 n)):=((zn.comp zr).div ((zn.comp zr).sub Jh) R).smul q
   have hf:((z:J)•A+(t:J)•B)*x=P:=by
    dsimp only[x];rw[yy _ hd]
    have H:(fun n:J1=>((z:J)•A+(t:J)•B)*(((z5 n:J)/((z:J)-(t:J)*(z5 n:J)))•Linv (z5 n)))=fun n=>(z5 n:J)•(A*Linv (z5 n)) +
         (((t:J)*(z5 n:J))/((z:J)-(t:J)*(z5 n:J)))•(1:J2 N):=by
     funext n
     have W:(z:J)•A+(t:J)•B=
         ((z:J)-(t:J)*(z5 n:J))•A+(t:J)•((z5 n:J)•A+B):=by
       ext a b;simp[JJ,JH];ring
     rw[W,JE,UH,JD,JD,g (z5 n),QJ,QF,QF];congr 1
     . congr 1;have h8:(z:J)-(z5 n:J)*(t:J)≠0:=(by rw[UB];exact E n);field_simp[E n,h8]
     . congr 1;ring
    have h9:Continuous (fun n:J1=>(z5 n:J)•(A*Linv (z5 n))):=(zn.comp zr).smul (zb Jh q);have ha:Continuous (fun n:J1=>(((t:J)*(z5 n:J))/((z:J)-(t:J)*(z5 n:J)))•(1:J2 N)):=((Jh.mul (zn.comp zr)).div (Jh.sub (Jh.mul (zn.comp zr))) E).smul Jh;rw[H,kT h9 ha]
    have hg:zW (fun n=>
       (((t:J)*(z5 n:J))/((z:J)-(t:J)*(z5 n:J)))•(1:J2 N))=0:=by
     ext i j;dsimp only[zW];rw[JG,JI];simp only[JH,QL];rw[y4];let u:J:=(t:J)*(z:J)⁻¹;have hu:‖u‖<1:=(by dsimp only[u];rw[US,UY,Qq t.2.1,Vs,yr,Vv,Us];exact h6)
     have h0:(fun n:J1=>((t:J)*(z5 n:J))/((z:J)-(t:J)*(z5 n:J)))=
         fun n=>u/((z5 (0-n):J)-u):=by
       ext n;dsimp only[u];rw[zero_sub,ky];have D:=E n;have hz:=q0 z;have hs:=q0 (z5 n)
       have h2:(z5 n:J)⁻¹-(t:J)*(z:J)⁻¹≠0:=fun h=>by
         apply D;have h3:=QT (fun c=>(z:J)*(z5 n:J)*c) (Uq.mp h);have h4:(z:J)*(z5 n:J)*(z5 n:J)⁻¹=(z:J):=(by rw[Uy,Uk hs,Us])
         have h5:(z:J)*(z5 n:J)*((t:J)*(z:J)⁻¹)=(t:J)*(z5 n:J):=by
           calc
            (z:J)*(z5 n:J)*((t:J)*(z:J)⁻¹)
              = ((z:J)*(z:J)⁻¹)*((t:J)*(z5 n:J)):=by ring
            _ = (t:J)*(z5 n:J):=by rw[Uk hz,Ut]
         rw[h4,h5] at h3;exact Uq.mpr h3
       field_simp[D,hz,hs,h2]
     rw[h0];have hn:Function.Periodic (fun s=>u/((z5 s:J)-u)) (2*pi):=fun s=>by change u/((z5 (s+2*pi):J)-u)=u/((z5 s:J)-u);rw[vY]
     rw[va hn 0,jz hu,Ux]
    rw[hg,Uu];rfl
   have hh:((t:J)•((z:J)•A)+B)*v=1-P:=by
    dsimp only[v];rw[yy _ he]
    have H:(fun n:J1=>((t:J)•((z:J)•A)+B)*(((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•Linv (z5 n)))=fun n=>((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•(1:J2 N) -
         (z5 n:J)•(A*Linv (z5 n)):=by
     funext n
     have W:(t:J)•((z:J)•A)+B=
         ((z5 n:J)•A+B)-((z5 n:J)-(t:J)*(z:J))•A:=by
       ext a b;simp[JJ,JK,JH];ring
     rw[W,JE,UI,g (z5 n),JD,smul_sub,QF];congr 1;congr 1;field_simp[R n]
    have h9:Continuous (fun n:J1=>((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•(1:J2 N)):=((zn.comp zr).div ((zn.comp zr).sub Jh) R).smul Jh;have ha:Continuous (fun n:J1=>(z5 n:J)•(A*Linv (z5 n))):=(zn.comp zr).smul (zb Jh q);rw[H,kU h9 ha]
    have ho:zW (fun n=>
       ((z5 n:J)/((z5 n:J)-(t:J)*(z:J)))•(1:J2 N))=1:=by
     ext i j;dsimp only[zW];rw[JG];simp only[JH,QL];rw[y4];have hu:‖(t:J)*(z:J)‖<1:=(by rw[US,UY,Qq t.2.1,yr,Us];exact h6);rw[vw hu,Ut]
    rw[ho];rfl
   let Nt:J2 N:=Q*x*P+(1-Q)*v*(1-P)
   have hi:(((z:J)•A+(t:J)•B)*Q+((t:J)•((z:J)•A)+B)*(1-Q))*Nt=1:=by
    have hk:Q*(1-Q)=0:=by rw[UJ,Us,d,UC]
    have hy:(1-Q)*Q=0:=by rw[UI,Ut,d,UC]
    have hA:(1-Q)*(1-Q)=1-Q:=by rw[UI,Ut,hk,UD]
    have hB:P*((z:J)•A+(t:J)•B)=((z:J)•A+(t:J)•B)*Q:=by rw[UG,UH,JE,JD,JE,JD,m,k]
    have hC:(1-P)*((t:J)•((z:J)•A)+B)=((t:J)•((z:J)•A)+B)*(1-Q):=by rw[UI,Ut,UJ,Us,UG,UH,JE,JE,JD,JD,m,k]
    have S:∀(w r p y:J2 N),r*r=r->p*p=p->p*w=w*r->w*y=p->w*r*(r*y*p)=p:=
     fun w r p y hq hp hE hF=>by
       calc
         w*r*(r*y*p)=w*(r*r)*y*p:=by simp[JB]
         _ = (p*w)*y*p:=by rw[hq,<- hE]
         _ = p*(w*y)*p:=by simp[JB]
         _ = p:=by rw[hF,hp,hp]
    have hb:=S ((z:J)•A+(t:J)•B) Q P x d f hB hf
    have hc:=S ((t:J)•((z:J)•A)+B) (1-Q) (1-P) v hA
     (by rw[UI,Ut,UJ,Us,f,UC,UD]) hC hh
    have U:((z:J)•A+(t:J)•B)*Q*((1-Q)*v*(1-P))=0:=by
     calc
       _ = ((z:J)•A+(t:J)•B)*(Q*(1-Q))*v*(1-P):=by simp[JB]
       _ = 0:=by rw[hk,JT,Ux,Ux]
    have V:((t:J)•((z:J)•A)+B)*(1-Q)*(Q*x*P)=0:=by
     calc
       _ = ((t:J)•((z:J)•A)+B)*((1-Q)*Q)*x*P:=by simp[JB]
       _ = 0:=by rw[hy,JT,Ux,Ux]
    dsimp only[Nt];rw[UH,UG,UG,hb,hc,U,V,Uu,Uv,UM]
   intro M;have D:=QT Matrix.det hi;rw[JP,M,Ux,JQ] at D;exact V8 D
lemma j0 {N:ℕ}(A B:J2 N) (Linv:C(S1,J2 N)) (a:∀ z:S1,((z:J)•A+B)*Linv z=1) (b:∀ z:S1,Linv z*((z:J)•A+B)=1) :
  let Q:=qr A Linv;let P:=yY A Linv
  Q*Q=Q/\P*P=P/\P*A=A*Q/\P*B=B*Q/\(∀(t:J0) (z:S1),(((z:J)•A+(t:J)•B)*Q+((t:J)•((z:J)•A)+B)*(1-Q)).det≠0):=
 let ⟨hPA,hPB⟩:=km A B Linv a b;let ⟨hQ,hP⟩:=z0h A B Linv a b
 ⟨hQ,hP,hPA,hPB,fun t z=>xT A B Linv a hQ hP hPA hPB t z⟩
def qi {X:Type}[J5 X] {N:ℕ}(A B:C(X,J2 N)) (L:G2 (X×S1) N)
  (a:∀ x z,L.val (x,z)=(z:J)•A x+B x):Id X where
 n:=N
 P:=⟨fun x=>qr (A x) (fun z=>L.inv (x,z)),
  xs ((zn.comp (zr.comp Jk)).smul (zb (L.inv.continuous.comp (Jj.prodMk (zr.comp Jk))) (A.continuous.comp Jj)))⟩
 idem x:=(j0 (A x) (B x) ⟨fun z=>L.inv (x,z),L.inv.continuous.comp (Jh.prodMk Jl)⟩
   (fun z=>by rw[<- a x z];exact L.mul_inv (x,z))
   (fun z=>by rw[<- a x z];exact L.inv_mul (x,z))).1
lemma xK {X:Type}[J5 X][J6 X][J7 X] {N:ℕ}(A B:C(X,J2 N)) (L:G2 (X×S1) N) (a:∀ x z,L.val (x,z)=(z:J)•A x+B x):K.e (zj L)=(N:K (X×S2))+K.l fst (K.e (qi A B L a))*K.l snd b1.1:=by
 let Q:=qi A B L a;let b:C(X,J2 N):=Q.P;have c:∀ x,b x*b x=b x:=Q.idem
 let f:C((X×S1)×J0,J2 N):=⟨fun q=>(((q.1.2:J)•A q.1.1+(q.2:J)•B q.1.1)*b q.1.1 +
    ((q.2:J)•((q.1.2:J)•A q.1.1)+B q.1.1)*(1-b q.1.1)),by
   have r:Continuous (fun q:(X×S1)×J0=>A q.1.1):=A.continuous.comp (Jj.comp Jj);have s:Continuous (fun q:(X×S1)×J0=>B q.1.1):=B.continuous.comp (Jj.comp Jj);have u:Continuous (fun q:(X×S1)×J0=>b q.1.1):=b.continuous.comp (Jj.comp Jj);have v:Continuous (fun q:(X×S1)×J0=>(q.1.2:J)):=zn.comp (Jk.comp Jj);have y:Continuous (fun q:(X×S1)×J0=>(q.2:J)):=Jr.comp (Ji.comp Jk)
   exact(zb ((v.smul r).add (y.smul s)) u).add (zb ((y.smul (v.smul r)).add s) (Jh.sub u))⟩
 have g:∀ q:(X×S1)×J0,(f q).det≠0:=fun⟨⟨x,z⟩,t⟩=>(j0 (A x) (B x) ⟨fun w=>L.inv (x,w),L.inv.continuous.comp (Jh.prodMk Jl)⟩
   (fun w=>by rw[<- a x w];exact L.mul_inv (x,w))
   (fun w=>by rw[<- a x w];exact L.inv_mul (x,w))).2.2.2.2 t z
 let H:G2 ((X×S1)×J0) N:=G2.ofDetNeZero f g
 let d:C(X,J2 N):=⟨fun x=>A x*b x+B x*(1-b x),
   (zb A.continuous b.continuous).add
    (zb B.continuous (Jh.sub b.continuous))⟩
 have k:∀ x:X,(d x).det≠0:=fun x=>by have h:=g ((x,yz),0);have E:f ((x,yz),0)=d x:=(by change((1:J)•A x+(0:J)•B x)*b x+((0:J)•((1:J)•A x)+B x)*(1-b x)=_;simp[d]);rwa[E] at h
 let M:G2 X N:=G2.ofDetNeZero d k;let i:G2 (X×S1) N:=yP Q;have S:∀ p:X×S1,H.val (p,0)=((M.comp fst).mul i).val p:=fun⟨x,z⟩=>by have n:b x*(1-b x)=0:=(by rw[UJ,Us,c x,UC]);have W:(1-b x)*b x=0:=(by rw[UI,Ut,c x,UC]);have R:(1-b x)*(1-b x)=1-b x:=(by rw[UI,Ut,n,UD]);change((z:J)•A x+(0:J)•B x)*b x+((0:J)•((z:J)•A x)+B x)*(1-b x)=(A x*b x+B x*(1-b x))*((z:J)•b x+(1-b x));simp only[QH,Uu,Uv];rw[UH,UG,UG,JE,JE,JB,c x,JB,n,JT,JB,W,JT,QI,JB,R,Uu,Uv,JD]
 have U:∀ p:X×S1,H.val (p,1)=L.val p:=fun⟨x,z⟩=>by change((z:J)•A x+(1:J)•B x)*b x+((1:J)•((z:J)•A x)+B x)*(1-b x)=L.val (x,z);rw[QG,QG,<- UG,UM,Us,a x z]
 have D:K.e (zj ((M.comp fst).mul i))=K.e (zj L):=yN H S U;have m:K.e (zj ((M.comp fst).mul i))=K.e (zj i):=x8 M i;have j:K.e (zj i)=(N:K (X×S2))+K.l fst (K.e Q)*K.l snd b1.1:=we Q;rw[<- D,m,j]
lemma kz {X:Type}[J5 X][J6 X] {N:ℕ}(A B:C(X×J0,J2 N)) (L:G2 ((X×J0)×S1) N) (q:∀ x t z,L.val ((x,t),z)=(z:J)•A (x,t)+B (x,t)) (c f d k:C(X,J2 N)) (a b:G2 (X×S1) N) (g:∀ x z,a.val (x,z)=(z:J)•c x+f x) (h:∀ x z,b.val (x,z)=(z:J)•d x+k x) (n:∀ x,A (x,0)=c x) (r:∀ x,B (x,0)=f x) (m:∀ x,A (x,1)=d x) (s:∀ x,B (x,1)=k x):K.e (qi c f a g)=K.e (qi d k b h):=by
 let u:Id (X×J0):=qi A B L (fun p z=>q p.1 p.2 z)
 have w:∀ x z,L.inv ((x,0),z)=a.inv (x,z):=fun x z=>by
  have W:L.val ((x,0),z)=a.val (x,z):=by rw[q x 0 z,n x,r x,<- g x z]
  calc
   L.inv ((x,0),z)=a.inv (x,z)*(a.val (x,z)*L.inv ((x,0),z)):=by
      rw[<- JB,a.inv_mul,Ut]
   _ = a.inv (x,z):=by rw[<- W,L.mul_inv,Us]
 have y:∀ x z,L.inv ((x,1),z)=b.inv (x,z):=fun x z=>by
  have W:L.val ((x,1),z)=b.val (x,z):=by rw[q x 1 z,m x,s x,<- h x z]
  calc
   L.inv ((x,1),z)=b.inv (x,z)*(b.val (x,z)*L.inv ((x,1),z)):=by
      rw[<- JB,b.inv_mul,Ut]
   _ = b.inv (x,z):=by rw[<- W,L.mul_inv,Us]
 have R:u.pullback ⟨fun x=>(x,0),Jl.prodMk Jh⟩=qi c f a g:=by
  dsimp only[u,Id.pullback,qi];congr 1;ext x i j;change qr (A (x,0)) (fun z=>L.inv ((x,0),z)) i j=qr (c x) (fun z=>a.inv (x,z)) i j;have v:(fun z=>L.inv ((x,0),z))=fun z=>a.inv (x,z):=funext (w x)
  rw[n x,v]
 have D:u.pullback ⟨fun x=>(x,1),Jl.prodMk Jh⟩=qi d k b h:=by
  dsimp only[u,Id.pullback,qi];congr 1;ext x i j;change qr (A (x,1)) (fun z=>L.inv ((x,1),z)) i j=qr (d x) (fun z=>b.inv (x,z)) i j;have v:(fun z=>L.inv ((x,1),z))=fun z=>b.inv (x,z):=funext (y x)
  rw[m x,v]
 have E:=K.kn u;rw[R,D] at E;exact K.T E
lemma k4 {X:Type}[J5 X] {N:ℕ}(A B:C(X,J2 N)) (L:G2 (X×S1) N) (b:∀ x z,L.val (x,z)=(z:J)•A x+B x) (ML MR:G2 X N) (A' B':C(X,J2 N)) (L':G2 (X×S1) N) (a:∀ x z,L'.val (x,z)=(z:J)•A' x+B' x) (c:∀ x,A' x=ML.val x*A x*MR.val x) (d:∀ x,B' x=ML.val x*B x*MR.val x):K.e (qi A' B' L' a)=K.e (qi A B L b):=by
 have h:∀ x z,L'.inv (x,z)=MR.inv x*L.inv (x,z)*ML.inv x:=fun x z=>by
  have q:L'.val (x,z)=ML.val x*L.val (x,z)*MR.val x:=by rw[a x z,c x,d x,b x z,UG,UH,JE,JD]
  have k:(MR.inv x*L.inv (x,z)*ML.inv x)*L'.val (x,z)=1:=by
   rw[q]
   calc
     MR.inv x*L.inv (x,z)*ML.inv x*(ML.val x*L.val (x,z)*MR.val x)
       = MR.inv x*L.inv (x,z)*(ML.inv x*ML.val x)*L.val (x,z)*MR.val x:=by simp[JB]
     _ = MR.inv x*(L.inv (x,z)*L.val (x,z))*MR.val x:=by rw[ML.inv_mul,Us];simp[JB]
     _ = 1:=by rw[L.inv_mul,Us,MR.inv_mul]
  calc
   L'.inv (x,z)=(MR.inv x*L.inv (x,z)*ML.inv x)*(L'.val (x,z)*L'.inv (x,z)):=by
       rw[<- JB,k,Ut]
   _ = MR.inv x*L.inv (x,z)*ML.inv x:=by rw[L'.mul_inv,Us]
 apply K.T;let m:G2 X (qi A B L b).n:=MR;refine(IE.og (A:=qi A B L b) (B:=qi A' B' L' a) rfl m fun x=>?_).symm;simp only[JM];change qr (A' x) (fun z=>L'.inv (x,z))=MR.inv x*qr (A x) (fun z=>L.inv (x,z))*MR.val x;dsimp only[qr]
 have g:Continuous (fun f:J1=>(z5 f:J)•(L.inv (x,z5 f)*A x)):=(zn.comp zr).smul
   (zb (L.inv.continuous.comp (Jh.prodMk zr)) Jh)
 rw[yy (MR.inv x) g,wo (zb Jh g) (MR.val x)];congr 1;ext f i j;rw[h x (z5 f),c x]
 have p:MR.inv x*L.inv (x,z5 f)*ML.inv x*(ML.val x*A x*MR.val x)=
   MR.inv x*(L.inv (x,z5 f)*A x)*MR.val x:=by
  calc
   MR.inv x*L.inv (x,z5 f)*ML.inv x*(ML.val x*A x*MR.val x)
     = MR.inv x*L.inv (x,z5 f)*(ML.inv x*ML.val x)*A x*MR.val x:=by simp[JB]
   _ = MR.inv x*(L.inv (x,z5 f)*A x)*MR.val x:=by rw[ML.inv_mul,Us];simp[JB]
 rw[p,JE,JD]
lemma xa {d':ℕ}(k:ℕ) (b:k<=d'+1) :
   let d:=d'+1;let a:O (d'+2)->C(Unit,J2 1):=fun l=>const Unit (if l.val=k then (1:J2 1) else 0)
   ∀(Linv:S1->Ja (O (d*1)) (O (d*1)) J),(∀ z:S1,((z:J)•zX a ()+qC a ())*Linv z=1)->(∀ z:S1,Linv z*((z:J)•zX a ()+qC a ())=1)->qr (zX a ()) Linv=zt (d:=d) fun i j=>
         if i=j/\i.val < k then (1:J2 1) else 0:=by
 intro d a Linv hm hf
 let M (z:S1):Ja (O (d*1)) (O (d*1)) J:=zt (d:=d) fun i j=>if j.val < k then
       if i.val<=j.val then ((z:J)^(-((j.val-i.val:ℕ):ℤ)))•(1:J2 1) else 0
     else if j.val < d' then
       if j.val < i.val then (-((z:J)^(i.val-j.val)))•(1:J2 1) else 0
     else 0
 have ha:∀ z:S1,((z:J)•zX a ()+qC a ())*M z=(z:J)•zX a ():=fun z=>by
   have hz:(z:J)≠0:=q0 z;dsimp only[zX,qC,coe_mk,M];rw[vz,jP,qk];congr 1;ext i j r c;rw[Vr]
   by_cases w:i.val < d'
   . let V:O d:=⟨i.val+1,by omega⟩
     have W:i≠V:=fun h=>by have:=QT Fin.val h;dsimp[V] at this;omega
     rw[<- UW (s₁:={i,V}) (Vj _) (fun l _ U=>by
       simp only[Vg,Vh,Vu] at U;have R:l.val≠i.val+1:=fun hv=>U.2 (U2 hv)
       have h0:((z:J)•(if i.val < d'/\i=l then (-1:J2 1)
           else if i.val=d'/\l.val=d' then a ⟨d'+1,by omega⟩ () else 0) +
           (if i.val < d'/\l.val=i.val+1 then (1:J2 1)
           else if i.val=d' then a ⟨l.val,by omega⟩ () else 0))=0:=by
         simp[w,show i≠l from Ne.symm U.1,R,show i.val≠d' by omega]
       rw[h0,Ux,JI])]
     rw[Vi W];have h3:i.val≠d':=(by omega);have D:i.val≠i.val+1:=(by omega);have y:V.val=i.val+1:=rfl;simp only[w,h3,W,D,y,V7,V5,UN,UO,Uu,Uv,smul_neg,Yg,JD,Ut,JJ,Matrix.neg_apply,JH,QL,QI,JI]
     by_cases g:j.val < k
     . simp only[g,UN]
       by_cases f:i=j
       . subst f;simp[show ¬ i.val+1<=i.val by omega]
       . rw[Ue f]
         by_cases q:i.val < j.val
         . have R:i.val<=j.val:=q.le
           have h2:i.val+1<=j.val:=(by omega);have h7:(-((j.val-i.val:ℕ):ℤ))=(-((j.val-(i.val+1):ℕ):ℤ))-1:=(by omega);rw[Ud R,Ud h2];simp only[JH,QL,h7,zpow_sub_one₀ hz,JI]
           have E:(z:J)*((z:J)^(-((j.val-(i.val+1):ℕ):ℤ))*(z:J)⁻¹*(1:J2 1) r c)=
              (z:J)^(-((j.val-(i.val+1):ℕ):ℤ))*(1:J2 1) r c:=by
             calc
              _ = ((z:J)*(z:J)⁻¹)*((z:J)^(-((j.val-(i.val+1):ℕ):ℤ))*(1:J2 1) r c):=by ring
              _ = _:=by rw[Uk hz,Ut]
           rw[E];ring
         . have R:¬ i.val<=j.val:=fun h=>f (U2 (Uh h (not_lt.mp q)))
           rw[Ue R,Ue (show ¬ i.val+1<=j.val by omega)];simp
     . simp only[g,UO]
       by_cases m:j.val < d'
       . simp only[m,UN]
         by_cases f:i=j
         . subst f;rw[Ue (lt_irrefl i.val),Ud (by omega:i.val < i.val+1)];simp[show i.val+1-i.val=1 by omega]
         . rw[Ue f]
           by_cases s:j.val < i.val
           . rw[Ud s,Ud (by omega:j.val < i.val+1)];simp only[JH,QL,show i.val+1-j.val=(i.val-j.val)+1 by omega,Vb,JI];ring
           . rw[Ue s,Ue (show ¬ j.val < i.val+1 by have:i.val≠j.val:=fun hv=>f (U2 hv);omega)];simp
       . have f:i≠j:=fun h=>by subst h;exact m w
         simp[m,f]
   . have x:i.val=d':=by omega
     by_cases h6:k=d
     . have g:j.val < k:=h6 ▸ j.isLt
       have p:a ⟨d'+1,by omega⟩ ()=1:=by dsimp only[a];simp[show d'+1=k from h6.symm]
       have H:∀ l:O d,a ⟨l.val,by omega⟩ ()=0:=fun l=>by dsimp only[a];simp[show l.val≠k by omega]
       rw[Ql (⟨d',by omega⟩:O d)]
       . have h4:a ⟨d',by omega⟩ ()=0:=H ⟨d',by omega⟩
         simp only[w,x,g,p,h4,V5,V7,UO,UN,Uu,JD,Ut]
         by_cases m:j.val=d'
         . simp[m,show d'<=j.val by omega,show j.val-d'=0 by omega]
         . simp[m,show ¬ d'<=j.val by omega]
       . intro l _ U;simp[w,x,show l.val≠d' from fun h=>U (U2 h),H l]
       . intro h;exact absurd (Qd _) h
     . have h8:k < d:=by omega
       have p:a ⟨d'+1,by omega⟩ ()=0:=by dsimp only[a];simp[show d'+1≠k by omega]
       let t:O d:=⟨k,h8⟩;rw[Ql t]
       . have hc:a ⟨t.val,by omega⟩ ()=1:=by dsimp only[a,t];simp
         simp only[w,x,p,hc,V5,UO,UN,QI,Uv,Ut,JH,JI,QL,Uw]
         by_cases g:j.val < k
         . simp[g,show ¬ t.val<=j.val by dsimp[t];omega]
         . by_cases m:j.val < d'
           . simp[g,m,show ¬ j.val < t.val by dsimp[t];omega]
           . simp[g,m]
       . intro l _ hg;have hd:a ⟨l.val,by omega⟩ ()=0:=(by dsimp only[a];simp[show l.val≠k from fun h=>hg (U2 h)]);simp[w,x,p,hd]
       . intro h;exact absurd (Qd t) h
 have h5:∀ z:S1,(z:J)•(Linv z*zX a ())=M z:=fun z=>by
   calc
     (z:J)•(Linv z*zX a ())
       = Linv z*((z:J)•zX a ()):=(JE _ _ _).symm
     _ = Linv z*(((z:J)•zX a ()+qC a ())*M z):=by rw[ha z]
     _ = M z:=by rw[<- JB,hf z,Ut]
 ext u v;obtain⟨⟨i,r⟩,rfl⟩:=J4.surjective u;obtain⟨⟨j,c⟩,rfl⟩:=J4.surjective v;dsimp only[qr,zW];rw[JG,qh]
 have Q:(fun n:J1=>((z5 n:J)•(Linv (z5 n)*zX a ())) (J4 (i,r)) (J4 (j,c)))=
     fun n=>M (z5 n) (J4 (i,r)) (J4 (j,c)):=by
   ext n;rw[h5 (z5 n)]
 rw[Q];dsimp only[M];simp_rw[qh]
 by_cases g:j.val < k
 . simp only[g,UN]
   by_cases f:i=j
   . subst f;simp only[le_refl,tsub_self,U5,UF,zpow_zero,QG,v2,g,and_self,UN]
   . by_cases q:i.val<=j.val
     . have P:(-((j.val-i.val:ℕ):ℤ))≠0:=by have:i.val≠j.val:=fun h=>f (U2 h);omega
       simp only[q,f,V5,UN,UO,JH,QL,y4,wq,P,Ux,JI]
     . simp only[q,f,V5,UO,JI,vX]
 . simp only[g,UO]
   have S:¬ (i=j/\i.val < k):=(by rintro⟨rfl,h⟩;exact g h);rw[Ue S,JI]
   by_cases m:j.val < d'
   . simp only[m,UN]
     by_cases s:j.val < i.val
     . simp only[s,UN,JH,QL,neg_mul]
       have P:((i.val-j.val:ℕ):ℤ)≠0:=by omega
       have he:(fun n:J1=>-((z5 n:J)^(i.val-j.val)*(1:J2 1) r c))=
           fun n=>(-(1:J2 1) r c)*(z5 n:J)^((i.val-j.val:ℕ):ℤ):=by ext n;rw[zpow_natCast];ring
       rw[he,yO,wq,Ue P,Uw]
     . simp only[s,UO,JI,vX]
   . simp only[m,UO,JI,vX]
lemma vK {X:Type}[J5 X][J6 X][J7 X](Q:Id X) (m:ℕ) :
   let d':=2*m;let d:=d'+1
   let a:O (d'+2)->C(X,J2 Q.n):=fun l=>if l.val=m+1 then Q.P
     else if l.val=m then Q.compl.P
     else const X 0
   ∀(L:G2 (X×S1) (d*Q.n))
     (hL:∀ x z,L.val (x,z)=(z:J)•zX a x+qC a x),
     K.e (qi (zX a) (qC a) L hL)=(m*Q.n:K X)+K.e Q:=by
 intro d' d a L hL;let q (k:ℕ):O (d'+2)->C(Unit,J2 1):=fun l=>const Unit (if l.val=k then (1:J2 1) else 0)
 let a1:=q (m+1);let a0:=q m
 have hv:∀(k:ℕ),k<=d'+1->∃ (Lk:G2 (Unit×S1) (d*1)),(∀ u z,Lk.val (u,z)=(z:J)•zX (q k) u+qC (q k) u)/\qr (zX (q k) ()) (fun z=>Lk.inv ((),z))=
       zt (d:=d) fun i j=>if i=j/\i.val < k then (1:J2 1) else 0:=fun k hk=>by
   let hx:G2 (Unit×S1) 1:=
     ⟨⟨fun p=>Je fun _ _=>(p.2:J)^k,by rw[z2];intro _ _;exact(zn.comp Jk).pow _⟩,
      ⟨fun p=>Je fun _ _=>((p.2:J)⁻¹)^k,by rw[z2];intro _ _;exact(qO.comp Jk).pow _⟩,
      fun p=>by ext i j;fin_cases i;fin_cases j;rw[JC,VZ];change(p.2:J)^k*((p.2:J)⁻¹)^k=1;rw[<- Uo,Uk (q0 p.2),UP],
      fun p=>by ext i j;fin_cases i;fin_cases j;rw[JC,VZ];change((p.2:J)⁻¹)^k*(p.2:J)^k=1;rw[<- Uo,Ul (q0 p.2),UP]⟩
   rcases qU (q k) hx (fun _ z=>by
     ext i j;fin_cases i;fin_cases j;dsimp only[hx,y2,q,coe_mk];rw[Vr,Ql (⟨k,by omega⟩:O (d'+2))]
     . simp
     . intro l _ hl;simp[show l.val≠k from fun h=>hl (U2 h)]
     . intro h;exact absurd (Qd _) h) with ⟨Lk,hLk,_⟩
   exact ⟨Lk,hLk,xa (d':=d') k hk (fun z=>Lk.inv ((),z))
     (fun z=>by rw[<- hLk () z];exact Lk.mul_inv ((),z)) (fun z=>by rw[<- hLk () z];exact Lk.inv_mul ((),z))⟩
 rcases hv (m+1) (by omega) with ⟨L1,hM,hN⟩;rcases hv m (by omega) with ⟨L0,hO,hP⟩
 have hF:∀ x:X,(qi (zX a) (qC a) L hL).P x=zt (d:=d) fun i j=>
       if i=j then (if i.val < m then (1:J2 Q.n) else if i.val=m then Q.P x else 0) else 0:=by
   intro x;let f (M:Ja (O (d*1)) (O (d*1)) J) (i j:O d):J:=M (J4 (i,0)) (J4 (j,0));let w (z:S1):Ja (O (d*Q.n)) (O (d*Q.n)) J:=zt (d:=d) fun i j=>f (L1.inv ((),z)) i j•Q.P x+f (L0.inv ((),z)) i j•(1-Q.P x)
   have h7:Q.P x*(1-Q.P x)=0:=by rw[UJ,Us,Q.idem,UC]
   have hp:(1-Q.P x)*Q.P x=0:=by rw[UI,Ut,Q.idem,UC]
   have hq:(1-Q.P x)*(1-Q.P x)=1-Q.P x:=by rw[UI,Ut,h7,UD]
   have E:∀ l:O (d'+2),a l x=
       (a1 l () 0 0)•Q.P x+(a0 l () 0 0)•(1-Q.P x):=fun l=>by
     dsimp only[a,a1,a0,q]
     by_cases U:l.val=m+1
     . simp[U,show l.val≠m by omega]
     . by_cases h0:l.val=m
       . simp[U,h0,Id.compl]
       . simp[U,h0]
   have hb:∀ z:S1,L.val (x,z)=zt (d:=d) fun i j=>
         f (L1.val ((),z)) i j•Q.P x+f (L0.val ((),z)) i j•(1-Q.P x):=fun z=>by
     rw[hL x z];dsimp only[zX,qC,coe_mk];rw[vz,jP];congr 1;ext i j r c;rw[hM () z,hO () z];dsimp only[f,zX,qC,coe_mk,a1,a0];simp only[JJ,JH,QL,qh]
     by_cases hi:i.val < d'
     . have y:i.val≠d':=by omega
       by_cases h4:i=j
       . subst h4;simp[hi,y,show i.val≠i.val+1 by omega,JK];ring
       . by_cases hA:j.val=i.val+1
         . simp[hi,y,h4,hA,JK]
         . simp[hi,y,h4,hA]
     . have hB:i.val=d':=by omega
       have V:=QU (QU (E ⟨d'+1,by omega⟩) r) c;have hg:=QU (QU (E ⟨j.val,by omega⟩) r) c;dsimp only[a1,a0] at V hg;simp only[JJ,JH,QL] at V hg
       by_cases hC:j.val=d'
       . simp only[hi,V5,UO];simp only[hB,V7,UN];rw[hg];simp only[hC,UN,V];ring
       . simp only[hi,V5,UO];simp only[hB,V7,UN];rw[hg];simp only[hC,UO,QI,Uv,JI,Uw]
   have hw:∀ c1 c0 d1 d0:J,(c1•Q.P x+c0•(1-Q.P x))*(d1•Q.P x+d0•(1-Q.P x))=
       (c1*d1)•Q.P x+(c0*d0)•(1-Q.P x):=fun c1 c0 d1 d0=>by
     rw[UH,UG,UG,JD,JE,QF,Q.idem,JD,JE,QF,h7,QI,Uu,JD,JE,QF,hp,QI,Uv,JD,JE,QF,hq]
   have W:∀(A B:Ja (O (d*1)) (O (d*1)) J) (i j:O d),(A*B) (J4 (i,0)) (J4 (j,0))=
       ∑ l:O d,f A i l*f B l j:=fun A B i j=>by
     rw[JC,<- J4.sum_comp,Qp];simp only[VZ];rfl
   have hr:∀ z:S1,L.inv (x,z)=w z:=fun z=>by
     have hG:w z*L.val (x,z)=1:=by
       rw[hb z];dsimp only[w];rw[qk,<- y9];congr 1;ext i j r c;rw[Vr];simp_rw[hw,JJ,JH,QL,Qg,<- Qf,<- W,L1.inv_mul ((),z),L0.inv_mul ((),z),JF,VA,Prod.mk.injEq,and_true]
       by_cases h4:i=j <;> simp[h4,JK]
     calc
       L.inv (x,z)=w z*(L.val (x,z)*L.inv (x,z)):=by rw[<- JB,hG,Ut]
       _ = w z:=by rw[L.mul_inv,Us]
   have h8:zX a x=zt (d:=d) fun i j=>
         f (zX a1 ()) i j•Q.P x+f (zX a0 ()) i j•(1-Q.P x):=by
     dsimp only[zX,coe_mk];congr 1;ext i j r c;dsimp only[f];rw[qh,qh]
     by_cases hi:i.val < d'/\i=j
     . rcases hi with ⟨hH,rfl⟩;simp[hH,JK];ring
     . by_cases hD:i.val=d'/\j.val=d'
       . have V:=QU (QU (E ⟨d'+1,by omega⟩) r) c;simp only[JJ,JH,QL] at V;simp[hi,hD,V]
       . simp[hi,hD]
   ext u v;obtain⟨⟨i,r⟩,rfl⟩:=J4.surjective u;obtain⟨⟨j,c⟩,rfl⟩:=J4.surjective v;change zy (fun g=>((z5 g:J)•(L.inv (x,z5 g)*zX a x)) (J4 (i,r)) (J4 (j,c)))=_;rw[qh]
   have hh:∀ g:J1,((z5 g:J)•(L.inv (x,z5 g)*zX a x)) (J4 (i,r)) (J4 (j,c))=((z5 g:J)•(L1.inv ((),z5 g)*zX a1 ())) (J4 (i,0)) (J4 (j,0))*Q.P x r c +
       ((z5 g:J)•(L0.inv ((),z5 g)*zX a0 ())) (J4 (i,0)) (J4 (j,0))*(1-Q.P x) r c:=fun g=>by
     rw[hr (z5 g),h8];dsimp only[w];rw[qk,vz,qh,JH,Vr];simp_rw[hw,JJ,JH,QL,Qg,<- Qf];rw[<- W (L1.inv ((),z5 g)) (zX a1 ()) i j,<- W (L0.inv ((),z5 g)) (zX a0 ()) i j];change(z5 g:J)*((L1.inv ((),z5 g)*zX a1 ()) (J4 (i,0)) (J4 (j,0))*Q.P x r c+(L0.inv ((),z5 g)*zX a0 ()) (J4 (i,0)) (J4 (j,0))*(1-Q.P x) r c)=((z5 g:J)*(L1.inv ((),z5 g)*zX a1 ()) (J4 (i,0)) (J4 (j,0)))*Q.P x r c+((z5 g:J)*(L0.inv ((),z5 g)*zX a0 ()) (J4 (i,0)) (J4 (j,0)))*(1-Q.P x) r c;ring
   rw[w8 hh];have hJ:Continuous (fun g:J1=>((z5 g:J)•(L1.inv ((),z5 g)*zX a1 ())) (J4 (i,0)) (J4 (j,0))*Q.P x r c):=((z2.mp ((zn.comp zr).smul (zb (L1.inv.continuous.comp (Jh.prodMk zr)) Jh))) _ _).mul Jh;have hK:Continuous (fun g:J1=>((z5 g:J)•(L0.inv ((),z5 g)*zX a0 ())) (J4 (i,0)) (J4 (j,0))*(1-Q.P x) r c):=((z2.mp ((zn.comp zr).smul (zb (L0.inv.continuous.comp (Jh.prodMk zr)) Jh))) _ _).mul Jh;rw[kl hJ hK,y4,y4];have hj:=QU (QU hN (J4 (i,0))) (J4 (j,0));have hm:=QU (QU hP (J4 (i,0))) (J4 (j,0));rw[qh] at hj hm;change qr (zX a1 ()) (fun z=>L1.inv ((),z)) (J4 (i,0)) (J4 (j,0))*Q.P x r c+qr (zX a0 ()) (fun z=>L0.inv ((),z)) (J4 (i,0)) (J4 (j,0))*(1-Q.P x) r c=_;rw[hj,hm]
   by_cases h4:i=j
   . subst h4
     by_cases he:i.val < m
     . have hs:i.val < m+1:=by omega
       simp[he,hs,JK]
     . by_cases hE:i.val=m
       . have hs:i.val < m+1:=by omega
         simp[he,hE,hs]
       . have hz:¬ i.val < m+1:=by omega
         simp[he,hE,hz]
   . simp[h4]
 let h9:Id X:=((Id.t (m*Q.n)).add Q).add (Id.zm (m*Q.n));have hn:K.e h9=(m*Q.n:K X)+K.e Q:=(by dsimp only[h9];rw[K.k2,K.k2,K.k6,K.k3,Uu];push_cast;rfl);rw[<- hn,<- K.k7,<- K.k7]
 let hy:O d×O Q.n≃ O (m*Q.n+Q.n) ⊕ O (m*Q.n):={
     toFun:=fun p=>
       if U:p.1.val < m then inl (J3 (inl (J4 (⟨p.1.val,U⟩,p.2))))
       else if h2:p.1.val=m then inl (J3 (inr p.2))
       else inr (J4 (⟨p.1.val-(m+1),by have:=p.1.isLt;dsimp only[d,d'] at this;omega⟩,p.2))
     invFun:=fun s=>match s with
       | inl u=>match J3.symm u with
         | inl k=>let (a,i):=J4.symm k;(⟨a.val,by have:=a.isLt;dsimp only[d,d'];omega⟩,i)
         | inr i=>(⟨m,by dsimp only[d,d'];omega⟩,i)
       | inr k=>let (a,i):=J4.symm k;(⟨a.val+(m+1),by have:=a.isLt;dsimp only[d,d'];omega⟩,i)
     left_inv:=fun⟨a,i⟩=>by
       by_cases U:a.val < m
       . simp[U,JX]
       . by_cases h2:a.val=m
         . have ha:a=⟨m,by dsimp only[d,d'];omega⟩:=U2 h2;simp[U,h2,ha]
         . simp only[U,h2,dite_false,JX];congr 1;apply U2;dsimp;omega
     right_inv:=fun s=>by
       cases s with
       | inl u=>
         cases hu:J3.symm u with
         | inl k=>
           rcases hk:J4.symm k with ⟨a,i⟩;have he:a.val < m:=a.isLt;simp only[hu,hk,he,dite_true];congr 1;have U:(⟨a.val,he⟩:O m)=a:=U2 rfl;rw[U,<- hk,JY,<- hu,JY]
         | inr i=>
           simp only[hu,lt_irrefl,dite_false,dite_true];congr 1;rw[<- hu,JY]
       | inr k=>
         rcases hk:J4.symm k with ⟨a,i⟩;have U:¬ a.val+(m+1) < m:=(by omega);have h2:a.val+(m+1)≠m:=(by omega);simp only[hk,U,h2,dite_false];congr 1;have h3:(⟨a.val+(m+1)-(m+1),by have:=a.isLt;omega⟩:O m)=a:=U2 (by dsimp only;omega)
         rw[h3,<- hk,JY] }
 let e:O (d*Q.n)≃ O ((m*Q.n+Q.n)+m*Q.n):=(J4.symm.trans hy).trans J3;refine K.k9 e _ _ _ _ (fun x u v=>?_);change h9.P x (e u) (e v)=(qi (zX a) (qC a) L hL).P x u v;rw[hF x];obtain⟨⟨a,r⟩,rfl⟩:=J4.surjective u;obtain⟨⟨b,c⟩,rfl⟩:=J4.surjective v;rw[qh];change z0 (z0 (1:Ja (O (m*Q.n)) (O (m*Q.n)) J) (Q.P x)) (0:Ja (O (m*Q.n)) (O (m*Q.n)) J) (e (J4 (a,r))) (e (J4 (b,c)))=_;dsimp only[e,hy,trans_apply,coe_fn_mk];rw[JX,JX]
 by_cases R:a.val < m <;> by_cases D:b.val < m
 . simp only[R,D,dite_true,zi,JX,JF,VA,Prod.mk.injEq,Yh]
   by_cases ho:a=b
   . subst ho;simp[JF,Yh]
   . have y:a.val≠b.val:=fun h=>ho (U2 h)
     simp[ho,y]
 . have y:a≠b:=fun h=>by subst h;exact D R
   by_cases H:b.val=m <;> simp[R,D,H,y,zi]
 . have y:a≠b:=fun h=>by subst h;exact R D
   by_cases S:a.val=m <;> simp[R,D,S,y,zi]
 . by_cases S:a.val=m <;> by_cases H:b.val=m
   . have ho:a=b:=U2 (S.trans H.symm);simp[R,D,S,H,ho,zi]
   . have y:a≠b:=fun h=>by subst h;exact H S
     simp[R,D,S,H,y,zi]
   . have y:a≠b:=fun h=>by subst h;exact S H
     simp[R,D,S,H,y,zi]
   . simp[R,D,S,H,zi]
def yb (X:Type) [J5 X](k:ℤ) (N:ℕ):G2 (X×S1) N where
 val:=⟨fun p=>((p.2:J)^k)•(1:J2 N),by
  have a:Continuous (fun p:X×S1=>(p.2:J)^k):=by
   cases k with
   | ofNat n=>
     have:(fun p:X×S1=>(p.2:J)^Int.ofNat n)=fun p=>(p.2:J)^n:=(by ext p;exact zpow_natCast _ _);rw[this];exact(zn.comp Jk).pow n
   | negSucc n=>
     have:(fun p:X×S1=>(p.2:J)^Int.negSucc n)=fun p=>((p.2:J)⁻¹)^(n+1):=(by ext p;rw[zpow_negSucc,Up]);rw[this];exact(qO.comp Jk).pow (n+1)
  exact a.smul Jh⟩
 inv:=⟨fun p=>((p.2:J)^(-k))•(1:J2 N),by
  have a:Continuous (fun p:X×S1=>(p.2:J)^(-k)):=by
   cases (-k) with
   | ofNat n=>
     have:(fun p:X×S1=>(p.2:J)^Int.ofNat n)=fun p=>(p.2:J)^n:=(by ext p;exact zpow_natCast _ _);rw[this];exact(zn.comp Jk).pow n
   | negSucc n=>
     have:(fun p:X×S1=>(p.2:J)^Int.negSucc n)=fun p=>((p.2:J)⁻¹)^(n+1):=(by ext p;rw[zpow_negSucc,Up]);rw[this];exact(qO.comp Jk).pow (n+1)
  exact a.smul Jh⟩
 mul_inv p:=by
  change(((p.2:J)^k)•(1:J2 N))*(((p.2:J)^(-k))•1)=1;rw[JD,JE,QF,Us,<- zpow_add₀ (q0 p.2),UK,zpow_zero,QG]
 inv_mul p:=by
  change(((p.2:J)^(-k))•(1:J2 N))*(((p.2:J)^k)•1)=1;rw[JD,JE,QF,Us,<- zpow_add₀ (q0 p.2),UL,zpow_zero,QG]
lemma wL {X:Type}[J5 X][J6 X][J7 X] {N:ℕ}(f g:G2 (X×S1) N):K.e (zj (f.mul g))+(N:K (X×S2))=K.e (zj f)+K.e (zj g):=by
 have h:K.e (zj (G2.Z2 (N+N):G2 (X×S1) (N+N)))=K.e (zj (g.directSum g.symm)):=yN (G2.whiteheadHomotopy g)
   (G2.whiteheadHomotopy_zero g) (G2.whiteheadHomotopy_one g)
 let H:G2 ((X×S1)×J0) (N+N):=((f.directSum (G2.Z2 N)).comp fst).mul
   ((G2.whiteheadHomotopy g).mul (((G2.Z2 N).directSum g).comp fst))
 have c:∀ p,H.val (p,0)=(f.directSum g).val p:=fun p=>by change z0 (f.val p) 1*(g.whiteheadHomotopy.val (p,0)*z0 1 (g.val p))=z0 (f.val p) (g.val p);rw[G2.whiteheadHomotopy_zero g p,Ut];change zs (f.val p) 0 0 1*zs 1 0 0 (g.val p)=zs (f.val p) 0 0 (g.val p);rw[zI];simp
 have d:∀ p,H.val (p,1)=((f.mul g).directSum (G2.Z2 N)).val p:=fun p=>by change z0 (f.val p) 1*(g.whiteheadHomotopy.val (p,1)*z0 1 (g.val p))=z0 (f.val p*g.val p) 1;rw[G2.whiteheadHomotopy_one g p];change zs (f.val p) 0 0 1*(zs (g.val p) 0 0 (g.inv p)*zs 1 0 0 (g.val p))=zs (f.val p*g.val p) 0 0 1;rw[zI,zI];simp[g.inv_mul]
 have a:=yN H c d;rw[wA,wA] at a;have b:(G2.Z2 N:G2 (X×S1) N)=(G2.Z2 N:G2 X N).comp fst:=rfl;rw[b,wk] at a;exact a.symm
lemma ku {X:Type}[J5 X][J6 X][J7 X](m N:ℕ):K.e (zj (yb X (-(m:ℤ)) N))=(N:K (X×S2))-((m*N:ℕ):K (X×S2))*K.l snd b1.1:=by
 have d:K.e (zj (yb X (m:ℤ) N))=
    (N:K (X×S2))+((m*N:ℕ):K (X×S2))*K.l snd b1.1:=by
  induction m with
  | zero=>
    have f:zj (yb X (0:ℤ) N)=zj ((G2.Z2 N:G2 X N).comp fst):=(by dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t ((z:J)^(0:ℤ)•(1:J2 N)) ((z:J)^(-(0:ℤ))•1) i j=zu t 1 1 i j;simp);simp only[U5];rw[f,wk];simp
  | succ m ih=>
    have b:zj (yb X ((m+1:ℕ):ℤ) N)=
      zj ((yb X (m:ℤ) N).mul (yb X 1 N)):=by
     dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t (((z:J)^((m+1:ℕ):ℤ))•(1:J2 N)) (((z:J)^(-((m+1:ℕ):ℤ)))•1) i j=zu t ((((z:J)^(m:ℤ))•1)*(((z:J)^(1:ℤ))•1)) ((((z:J)^(-1:ℤ))•1)*(((z:J)^(-(m:ℤ)))•1)) i j
     have c:(((z:J)^(m:ℤ))•(1:J2 N))*(((z:J)^(1:ℤ))•1)=
       ((z:J)^((m+1:ℕ):ℤ))•1:=by
      rw[JD,JE,QF,Us,<- zpow_add₀ (q0 z)];push_cast;rfl
     have g:(((z:J)^(-1:ℤ))•(1:J2 N))*(((z:J)^(-(m:ℤ)))•1)=
       ((z:J)^(-((m+1:ℕ):ℤ)))•1:=by
      rw[JD,JE,QF,Us,<- zpow_add₀ (q0 z)];congr 1;congr 1;push_cast;ring
     rw[c,g]
    have k:K.e (zj (yb X 1 N))=
      (N:K (X×S2))+(N:K (X×S2))*K.l snd b1.1:=by
     have f:zj (yb X 1 N)=zj (yP (Id.t N:Id X)):=(by dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t (((z:J)^(1:ℤ))•(1:J2 N)) (((z:J)^(-1:ℤ))•1) i j=zu t ((z:J)•1+(1-1)) ((z:J)⁻¹•1+(1-1)) i j;simp);rw[f,we (Id.t N),K.k6,QS];rfl
    have a:=wL (yb X (m:ℤ) N) (yb X 1 N);rw[<- b,ih,k] at a;have h:(((m+1)*N:ℕ):K (X×S2))=((m*N:ℕ):K (X×S2))+(N:K (X×S2)):=(by push_cast;ring);rw[h];linear_combination a
 have b:zj ((yb X (m:ℤ) N).mul (yb X (-(m:ℤ)) N))=
    zj ((G2.Z2 N:G2 X N).comp fst):=by
  dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;change zu t ((((z:J)^(m:ℤ))•(1:J2 N))*(((z:J)^(-(m:ℤ)))•1)) ((((z:J)^(-(-(m:ℤ))))•1)*(((z:J)^(-(m:ℤ)))•1)) i j=zu t 1 1 i j;have c:(((z:J)^(m:ℤ))•(1:J2 N))*(((z:J)^(-(m:ℤ)))•1)=1:=(by rw[JD,JE,QF,Us,<- zpow_add₀ (q0 z),UK,zpow_zero,QG]);have g:(((z:J)^(-(-(m:ℤ))))•(1:J2 N))*(((z:J)^(-(m:ℤ)))•1)=1:=(by rw[UE];exact c);rw[c,g]
 have a:=wL (yb X (m:ℤ) N) (yb X (-(m:ℤ)) N);rw[b,wk,d] at a;linear_combination -a
lemma kA {X:Type}[J5 X][J6 X][J7 X](u:K (X×S2)):∃ a b:K X,u=K.l fst a+K.l fst b*K.l snd b1.1:=by
 have r:∀ A:Id (X×S2),
   ∃ a b:K X,K.e A=K.l fst a+K.l fst b*K.l snd b1.1:=by
  intro A;rcases x9 A with ⟨N,f,B,hA⟩;rcases xB f with ⟨M,c,V⟩
  let P:C((X×S1)×J0,J2 N):=⟨fun q=>(1-(q.2:J))•f.val q.1 +
    (q.2:J)•(∑ k:O (2*M+1),(q.1.2:J)^((k.val:ℤ)-(M:ℤ))•c k q.1.1),by
    have y:Continuous (fun q:(X×S1)×J0=>(q.2:J)):=Jr.comp (Ji.comp Jk)
    have E:Continuous (fun q:(X×S1)×J0=>
      ∑ k:O (2*M+1),(q.1.2:J)^((k.val:ℤ)-(M:ℤ))•c k q.1.1):=by
     refine Jp _ fun k _=>?_
     have h0:Continuous (fun q:(X×S1)×J0=>(q.1.2:J)^((k.val:ℤ)-(M:ℤ))):=by
      cases ((k.val:ℤ)-(M:ℤ)) with
      | ofNat n=>
        have:(fun q:(X×S1)×J0=>(q.1.2:J)^Int.ofNat n)=fun q=>(q.1.2:J)^n:=(by ext q;exact zpow_natCast _ _);rw[this];exact(zn.comp (Jk.comp Jj)).pow n
      | negSucc n=>
        have:(fun q:(X×S1)×J0=>(q.1.2:J)^Int.negSucc n)=fun q=>((q.1.2:J)⁻¹)^(n+1):=(by ext q;rw[zpow_negSucc,Up]);rw[this];exact(qO.comp (Jk.comp Jj)).pow (n+1)
     exact h0.smul ((c k).continuous.comp (Jj.comp Jj))
    exact((Jh.sub y).smul (f.val.continuous.comp Jj)).add (y.smul E)⟩
  let H:G2 ((X×S1)×J0) N:=G2.ofDetNeZero P (fun⟨⟨x,z⟩,s⟩=>V x z s);let d:G2 (X×S1) N:=H.comp ⟨fun p=>(p,1),Jl.prodMk Jh⟩
  have h3:K.e (zj f)=K.e (zj d):=
   yN H (fun⟨x,z⟩=>by change(1-(0:J))•f.val (x,z)+(0:J)•_ = _;simp)
    (fun _=>rfl)
  let g:G2 (X×S1) N:=(yb X (M:ℤ) N).mul d;let a:O (2*M+2)->C(X,J2 N):=fun l=>if h:l.val<2*M+1 then c ⟨l.val,h⟩ else const X 0
  have v:∀ x z,g.val (x,z)=y2 a x (z:J):=fun x z=>by
   change(((z:J)^(M:ℤ))•(1:J2 N))*((1-(1:J))•f.val (x,z)+(1:J)•∑ k:O (2*M+1),(z:J)^((k.val:ℤ)-(M:ℤ))•c k x)=∑ l:O (2*M+2),(z:J)^l.val•a l x;rw[UC,QH,Uv,QG,JD,Ut,Qk];have W:(z:J)^(last (2*M+1)).val•a (last (2*M+1)) x=0:=by dsimp only[a];rw[Ug (by simp)];simp
   conv_rhs=>rw[U3,W,Uu]
   refine Qc rfl fun k _=>?_
   dsimp only[a];rw[Fin.val_castSucc,Uf k.isLt,QF,<- zpow_add₀ (q0 z)];have S:(M:ℤ)+((k.val:ℤ)-(M:ℤ))=(k.val:ℤ):=(by ring);rw[S,zpow_natCast]
  rcases qU a g v with ⟨L,hL,h5⟩;have m:=xK (zX a) (qC a) L hL
  have D:K.e (zj d)+(N:K (X×S2))=
    K.e (zj g)+K.e (zj (yb X (-(M:ℤ)) N)):=by
   have R:zj d=zj ((yb X (-(M:ℤ)) N).mul g):=by
    dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩;have hv:((yb X (-(M:ℤ)) N).mul g).val (x,z)=d.val (x,z):=(by change(((z:J)^(-(M:ℤ)))•1)*((((z:J)^(M:ℤ))•1)*d.val (x,z))=d.val (x,z);rw[<- JB,JD,JE,QF,Us,<- zpow_add₀ (q0 z),UL,zpow_zero,QG,Ut])
    have hi:((yb X (-(M:ℤ)) N).mul g).inv (x,z)=d.inv (x,z):=by
     change(d.inv (x,z)*(((z:J)^(-(M:ℤ)))•1))*(((z:J)^(-(-(M:ℤ))))•1)=d.inv (x,z)
     have w:(((z:J)^(-(M:ℤ)))•(1:J2 N)) *
        (((z:J)^(-(-(M:ℤ))))•1)=1:=by
      rw[JD,JE,QF,Us,<- zpow_add₀ (q0 z),UE,UL,zpow_zero,QG]
     rw[JB,w,Us]
    change zu t (d.val (x,z)) (d.inv (x,z)) i j=zu t (((yb X (-(M:ℤ)) N).mul g).val (x,z)) (((yb X (-(M:ℤ)) N).mul g).inv (x,z)) i j;rw[hv,hi]
   rw[R,wL,UA]
  rw[ku M N] at D;let Q:=qi (zX a) (qC a) L hL;refine ⟨(N:K X)-K.e B,K.e Q-((M*N:ℕ):K X),?_⟩;rw[hA,h3,QN,QS,QN,QS];have U:(((2*M+1)*N:ℕ):K (X×S2))=((2*M*N:ℕ):K (X×S2))+(N:K (X×S2)):=(by push_cast;ring);rw[U] at m;linear_combination D-h5+m
 rcases K.kb u with ⟨A,B,rfl⟩;rw[K.ko];rcases r A with ⟨a1,h6,y⟩;rcases r B with ⟨a2,h7,h2⟩;refine ⟨a1-a2,h6-h7,?_⟩;rw[y,h2,QN,QN];ring
lemma wg {X Y:Type}[J5 X][J5 Y](a:Y) (u:K Y):K.l (const X a) u=((K.k1 a u:ℤ):K X):=by
 have c:const X a=(const Unit a).comp (const X ()):=by ext x;rfl
 rw[c,K.o,Q7];have b:K.l (const Unit a) u=((K.k1 a u:ℤ):K Unit):=(by rw[<- K.unitEquivInt_symm_apply];exact(K.k4.symm_apply_apply _).symm);rw[b,UX]
lemma k5 {X:Type}[J5 X][J6 X][J7 X](a b:K X) (h:K.l fst a+K.l fst b*K.l snd b1.1=0):a=0/\b=0:=by
 have ha:a=0:=by let iN:C(X,X×S2):=⟨fun x=>(x,q3),Jl.prodMk Jh⟩;have h1:=QT (K.l iN) h;rw[QM,QO,QP,<- Q7,<- K.o,<- Q7,<- K.o,<- Q7,<- K.o] at h1;have l9:ContinuousMap.fst.comp iN=Jd X:=(by ext x;rfl);have la:ContinuousMap.snd.comp iN=const X q3:=(by ext x;rfl);have hV:K.l (const X q3) b1.1=0:=(by rw[wg,show K.k1 q3 b1.1=0 from b1.2,VX]);rw[l9,la,K.kf,Q8,hV,Uw,Uu] at h1;exact h1
 refine ⟨ha,?_⟩;rw[ha,QP,Uv] at h;rcases K.kb b with ⟨R,Q,rfl⟩;rw[K.ko,<- UR] at h ⊢;rw[QN,UI,Uq] at h;have lk:=we R;have ll:=we Q
 have lm:K.e (zj (yP R))+(Q.n:K (X×S2))=
    K.e (zj (yP Q))+(R.n:K (X×S2)):=by
  linear_combination lk-ll+h
 let h7:Id X:=R.add (Id.zm Q.n);let h3:Id X:=(Id.zm R.n).add Q;have hD:K.e (zj (yP h7))=K.e (zj (yP R))+(Q.n:K (X×S2)):=(by rw[we h7,we R,K.k2,K.k3,Uu];change((R.n+Q.n:ℕ):K (X×S2))+_ = _;push_cast;ring);have hB:K.e (zj (yP h3))=K.e (zj (yP Q))+(R.n:K (X×S2)):=(by rw[we h3,we Q,K.k2,K.k3,Uv];change((R.n+Q.n:ℕ):K (X×S2))+_ = _;push_cast;ring);have hK:K.e (zj (yP h7))=K.e (zj (yP h3)):=(by rw[hD,hB,lm]);have l2:K.mk (zj (yP h7)) Id.Z0=K.mk (zj (yP h3)) Id.Z0:=hK;rw[K.kt] at l2;rcases l2 with ⟨k,hk⟩;let V:Id X:=h7.add (Id.zm k);let h0:Id X:=h3.add (Id.zm k)
 have h8:∀(C D:Id (X×S2)),IE ((C.add Id.Z0).add (Id.t k)) ((D.add Id.Z0).add (Id.t k)) ->
    IE (C.add (zj (G2.Z2 k))) (D.add (zj (G2.Z2 k))):=by
  intro C D lv
  have hm:IE ((Id.t k:Id (X×S2)).add (Id.zm k)) (zj (G2.Z2 k)):=by
    have h1:(G2.Z2 k:G2 (X×S1) k)=(G2.Z2 k:G2 X k).comp fst:=rfl;rw[h1];let M:G2 X k:=G2.Z2 k
    let lb:G2 (X×S2) (k+k):=⟨wZ
        ⟨fun p=>zS p.2.1 (M.val p.1) (M.inv p.1),
          ym (Jj.comp Jk)
            (M.val.continuous.comp Jj) (M.inv.continuous.comp Jj)⟩
        (fun _ _ _=>rfl) (fun _ _ _=>rfl),
       wZ
        ⟨fun p=>zG p.2.1 (M.val p.1) (M.inv p.1),
          y8 (Jj.comp Jk)
            (M.val.continuous.comp Jj) (M.inv.continuous.comp Jj)⟩
        (fun _ _ _=>rfl) (fun _ _ _=>rfl),
       fun⟨x,q⟩=>by rcases zV q with ⟨t,z,rfl⟩;exact yK t (M.mul_inv x) (M.inv_mul x),
       fun⟨x,q⟩=>by rcases zV q with ⟨t,z,rfl⟩;exact yu t (M.mul_inv x) (M.inv_mul x)⟩
    refine IE.og rfl lb.symm (fun⟨x,q⟩=>?_);simp only[JM];rcases zV q with ⟨t,z,rfl⟩;change zu t (M.val x) (M.inv x)=zS t (M.val x) (M.inv x)*zc k*zG t (M.val x) (M.inv x);exact(ys t (M.mul_inv x)).symm
  have ln:IE C (C.add Id.Z0):=(IE.add_zero C).symm;have lo:IE (D.add Id.Z0) D:=IE.add_zero D;have h1:IE (C.add (Id.t k)) (D.add (Id.t k)):=(ln.add (IE.Z3 _)).trans (lv.trans (lo.add (IE.Z3 _)));have h2:IE ((C.add (Id.t k)).add (Id.zm k)) ((D.add (Id.t k)).add (Id.zm k)):=h1.add (IE.Z3 _);exact((IE.Z3 _).add hm.symm).trans ((IE.aa C _ _).symm.trans (h2.trans ((IE.aa D _ _).trans ((IE.Z3 _).add hm))))
 have hr:∀(P:Id X),
    IE (zj (yP (P.add (Id.zm k)))) ((zj (yP P)).add (zj (G2.Z2 k))):=by
  intro P
  have ld:zj (yP (P.add (Id.zm k)))=zj ((yP P).directSum (G2.Z2 k)):=by
    dsimp only[zj];congr 1;ext⟨x,q⟩ i j;rcases zV q with ⟨t,z,rfl⟩
    have hI:∀ w:J,w•zs (P.P x) (0:Ja (O P.n) (O k) J) 0 0+((1:Ja (O (P.n+k)) (O (P.n+k)) J)-zs (P.P x) 0 0 0)=
        zs (w•P.P x+(1-P.P x)) (0:Ja (O P.n) (O k) J) 0 1:=fun w=>by
      ext u v;obtain⟨su,rfl⟩:=(J3 (m:=P.n) (n:=k)).surjective u;obtain⟨sv,rfl⟩:=(J3 (m:=P.n) (n:=k)).surjective v
      cases su <;> cases sv <;>
        simp only[ye,yW,yX,wj,JJ,JK,JH,JF,VA,VD,VE,reduceCtorEq,UO,QL,JI,Uw,UD,Uv,Uu]
    have hv:(yP (P.add (Id.zm k))).val (x,z)=((yP P).directSum (G2.Z2 k)).val (x,z):=hI (z:J);have hi:(yP (P.add (Id.zm k))).inv (x,z)=((yP P).directSum (G2.Z2 k)).inv (x,z):=hI (z:J)⁻¹;change zu t ((yP (P.add (Id.zm k))).val (x,z)) ((yP (P.add (Id.zm k))).inv (x,z)) i j=zu t (((yP P).directSum (G2.Z2 k)).val (x,z)) (((yP P).directSum (G2.Z2 k)).inv (x,z)) i j;rw[hv,hi];rfl
  rw[ld]
  exact IE.op (jy P.n k) (fun⟨x,q⟩ i j=>by
    rcases zV q with ⟨t,z,rfl⟩
    exact vE t ((yP P).val (x,z)) ((yP P).inv (x,z)) (1:J2 k) 1 i j)
 have hW:IE (zj (yP V)) (zj (yP h0)):=(hr h7).trans ((h8 _ _ hk).trans (hr h3).symm);let N:ℕ:=(R.n+Q.n)+k;let hc:G2 (X×S1) N:=yP V;let h4:G2 (X×S1) N:=yP h0;rcases jF hc h4 hW with ⟨ML,MR,H,lw,lx⟩
 let S:G2 ((X×J0)×S1) N:=H.comp ⟨fun q=>((q.1.1,q.2),q.1.2),
    ((Jj.comp Jj).prodMk Jk).prodMk (Jk.comp Jj)⟩
 rcases xB S with ⟨m,c,hT⟩;let y:ℕ:=2*m;let d:ℕ:=y+1
 have he:∀(a:O (y+2)->C(X×J0,J2 N)) (q:G2 ((X×J0)×S1) N) (hq:∀ x t z,q.val ((x,t),z)=y2 a (x,t) (z:J)) (a₀ a₁:O (y+2)->C(X,J2 N)) (ha0:∀ l x,a l (x,0)=a₀ l x) (ha1:∀ l x,a l (x,1)=a₁ l x) (L₀ L₁:G2 (X×S1) (d*N)) (hL₀:∀ x z,L₀.val (x,z)=(z:J)•zX a₀ x+qC a₀ x) (hL₁:∀ x z,L₁.val (x,z)=(z:J)•zX a₁ x+qC a₁ x),
    K.e (qi (zX a₀) (qC a₀) L₀ hL₀)=K.e (qi (zX a₁) (qC a₁) L₁ hL₁):=by
  intro a q hq a₀ a₁ ha0 ha1 L₀ L₁ hL₀ hL₁;rcases qU a q (fun p z=>hq p.1 p.2 z) with ⟨Lbig,l1,_⟩;refine kz (zX a) (qC a) Lbig (fun x t z=>l1 (x,t) z) (zX a₀) (qC a₀) (zX a₁) (qC a₁) L₀ L₁ hL₀ hL₁ ?_ ?_ ?_ ?_
  . intro x;dsimp only[zX,coe_mk];congr 1;ext i j r c;split_ifs <;> simp[ha0]
  . intro x;dsimp only[qC,coe_mk];congr 1;ext i j r c;split_ifs <;> simp[ha0]
  . intro x;dsimp only[zX,coe_mk];congr 1;ext i j r c;split_ifs <;> simp[ha1]
  . intro x;dsimp only[qC,coe_mk];congr 1;ext i j r c;split_ifs <;> simp[ha1]
 let l3:C(X,J2 N):=V.P;let l4:C(X,J2 N):=V.compl.P;let l5:C(X,J2 N):=h0.P;let l6:C(X,J2 N):=h0.compl.P;let hC:O (y+2)->C(X,J2 N):=fun l=>if l.val=m+1 then l3 else if l.val=m then l4 else const X 0
 let U:O (y+2)->C(X,J2 N):=fun l=>if l.val=m+1 then l5 else if l.val=m then l6 else const X 0
 let s:O (y+2)->C(X,J2 N):=fun l=>⟨fun x=>ML.val x*U l x*MR.val x,
    zb (zb ML.val.continuous (U l).continuous) MR.val.continuous⟩
 let W (t:J0):O (y+2)->C(X,J2 N):=fun l=>if h:l.val<2*m+1 then (c ⟨l.val,h⟩).comp ⟨fun x=>(x,t),Jl.prodMk Jh⟩
  else const X 0
 let E:O (y+2)->C(X×J0,J2 N):=fun l=>if h:l.val<2*m+1 then c ⟨l.val,h⟩ else const (X×J0) 0
 let hM (s_fix:J0):G2 ((X×J0)×S1) N:=
  let hd:C(((X×J0)×S1),J2 N):=⟨fun q=>((q.2:J)^m)•((1-(q.1.2:J))•S.val ((q.1.1,s_fix),q.2) +
        (q.1.2:J)•(∑ k:O (2*m+1),(q.2:J)^((k.val:ℤ)-(m:ℤ))•c k (q.1.1,s_fix))),by
      have lp:Continuous (fun q:(X×J0)×S1=>(q.2:J)^m):=(zn.comp Jk).pow m;have ht:Continuous (fun q:(X×J0)×S1=>(q.1.2:J)):=Jr.comp (Ji.comp (Jk.comp Jj));have hH:Continuous (fun q:(X×J0)×S1=>S.val ((q.1.1,s_fix),q.2)):=S.val.continuous.comp (((Jj.comp Jj).prodMk Jh).prodMk Jk)
      have hp:Continuous (fun q:(X×J0)×S1=>
          ∑ k:O (2*m+1),(q.2:J)^((k.val:ℤ)-(m:ℤ))•c k (q.1.1,s_fix)):=by
        refine Jp _ fun k _=>?_
        have lr:Continuous (fun q:(X×J0)×S1=>(q.2:J)^((k.val:ℤ)-(m:ℤ))):=by
          cases ((k.val:ℤ)-(m:ℤ)) with
          | ofNat n=>
            have:(fun q:(X×J0)×S1=>(q.2:J)^Int.ofNat n)=fun q=>(q.2:J)^n:=(by ext q;exact zpow_natCast _ _);rw[this];exact(zn.comp Jk).pow n
          | negSucc n=>
            have:(fun q:(X×J0)×S1=>(q.2:J)^Int.negSucc n)=fun q=>((q.2:J)⁻¹)^(n+1):=(by ext q;rw[zpow_negSucc,Up]);rw[this];exact(qO.comp Jk).pow (n+1)
        exact lr.smul ((c k).continuous.comp ((Jj.comp Jj).prodMk Jh))
      exact lp.smul (((Jh.sub ht).smul hH).add (ht.smul hp))⟩
  G2.ofDetNeZero hd (fun⟨⟨x,u⟩,z⟩=>by
    dsimp only[hd,coe_mk];rw[Matrix.det_smul,Fintype.card_fin]
    exact Va (pow_ne_zero _ (pow_ne_zero _ (q0 z))) (hT (x,s_fix) z u))
 let hw:G2 ((X×J0)×S1) N:=
  let hd:C(((X×J0)×S1),J2 N):=⟨fun q=>y2 E q.1 (q.2:J),
      Jp _ fun l _=>((zn.comp Jk).pow l.val).smul ((E l).continuous.comp Jj)⟩
  G2.ofDetNeZero hd (fun⟨⟨x,t⟩,z⟩=>by
    have h1:=hT (x,t) z 1
    have ls:hd ((x,t),z)=((z:J)^m)•((1-(1:J))•S.val ((x,t),z) +
        (1:J)•(∑ k:O (2*m+1),(z:J)^((k.val:ℤ)-(m:ℤ))•c k (x,t))):=by
      dsimp only[hd,coe_mk,y2];rw[UC,QH,Uv,QG,Qk];have hx:(z:J)^(last (y+1)).val•E (last (y+1)) (x,t)=0:=by dsimp only[E,y];rw[Ug (by simp)];simp
      conv_lhs=>rw[U3,hx,Uu]
      refine Qc rfl fun k _=>?_
      dsimp only[E,y];rw[Fin.val_castSucc,Uf k.isLt];have lf:(m:ℤ)+((k.val:ℤ)-(m:ℤ))=(k.val:ℤ):=(by ring)
      conv_rhs=>rw[QF,<- zpow_natCast,<- zpow_add₀ (q0 z),lf,zpow_natCast]
    rw[ls,Matrix.det_smul,Fintype.card_fin]
    exact Va (pow_ne_zero _ (pow_ne_zero _ (q0 z))) h1)
 have hs:∀(RP RC:C(X,J2 N)) (g:G2 (X×S1) N) (_:∀ x (z:S1),g.val (x,z)=(z:J)•RP x+RC x),
    let aR:O (y+2)->C(X,J2 N):=fun l=>if l.val=m+1 then RP else if l.val=m then RC else const X 0
    ∀ x z,((yb X (m:ℤ) N).mul g).val (x,z)=y2 aR x (z:J):=by
  intro RP RC g hg aR x z;change(((z:J)^(m:ℤ))•(1:J2 N))*g.val (x,z)=∑ l:O (y+2),(z:J)^l.val•aR l x;rw[hg x z];have h1:(⟨m+1,by omega⟩:O (y+2))≠⟨m,by omega⟩:=fun h=>by have:=QT Fin.val h;dsimp at this;omega
  rw[<- UW (s₁:={⟨m+1,by omega⟩,⟨m,by omega⟩}) (Vj _) (fun l _ hl=>by
    simp only[Vg,Vh,Vu] at hl;have lg:l.val≠m+1:=fun hv=>hl.1 (U2 hv)
    have lh:l.val≠m:=fun hv=>hl.2 (U2 hv)
    dsimp only[aR];rw[Ue lg,Ue lh];simp)]
  rw[Vi h1];dsimp only[aR];rw[Ud rfl,Ue (by omega),Ud rfl,JD,Ut,QJ,QF,zpow_natCast,Vb]
 have hn:∀ x z,((yb X (m:ℤ) N).mul hc).val (x,z)=y2 hC x (z:J):=hs l3 l4 hc (fun _ _=>rfl);have ho:∀ x z,((yb X (m:ℤ) N).mul h4).val (x,z)=y2 U x (z:J):=hs l5 l6 h4 (fun _ _=>rfl)
 have hf:∀ x z,(((ML.comp fst).mul ((yb X (m:ℤ) N).mul h4)).mul (MR.comp fst)).val (x,z)=
      y2 s x (z:J):=fun x z=>by
  change ML.val x*(((yb X (m:ℤ) N).mul h4).val (x,z))*MR.val x=_;rw[ho x z];dsimp only[y2,s,coe_mk];rw[Qe,Qf];refine Qc rfl fun l _=>by simp[JE,JD]
 rcases qU hC ((yb X (m:ℤ) N).mul hc) hn with ⟨hU,hG,_⟩;rcases qU U ((yb X (m:ℤ) N).mul h4) ho with ⟨hJ,hA,_⟩
 rcases qU s
  (((ML.comp fst).mul ((yb X (m:ℤ) N).mul h4)).mul (MR.comp fst))
  hf with ⟨LR2c,hLR2c,_⟩
 rcases qU (W 0) (hw.comp ⟨fun p=>((p.1,0),p.2),(Jj.prodMk Jh).prodMk Jk⟩)
  (fun x z=>by
    change y2 E (x,0) (z:J)=y2 (W 0) x (z:J)
    dsimp only[y2,E,W];refine Qc rfl fun l _=>by split_ifs <;> rfl) with ⟨LP0,hLP0,_⟩
 rcases qU (W 1) (hw.comp ⟨fun p=>((p.1,1),p.2),(Jj.prodMk Jh).prodMk Jk⟩)
  (fun x z=>by
    change y2 E (x,1) (z:J)=y2 (W 1) x (z:J)
    dsimp only[y2,E,W];refine Qc rfl fun l _=>by split_ifs <;> rfl) with ⟨LP1,hLP1,_⟩
 have hh:∀(s_fix:J0) (aR:O (y+2)->C(X,J2 N)) (LR LP:G2 (X×S1) (d*N)) (hLR:∀ x z,LR.val (x,z)=(z:J)•zX aR x+qC aR x) (hLP:∀ x z,LP.val (x,z)=(z:J)•zX (W s_fix) x+qC (W s_fix) x) (hH:∀ x (z:S1),((z:J)^m)•S.val ((x,s_fix),z)=y2 aR x (z:J)),
    K.e (qi (zX aR) (qC aR) LR hLR)=K.e (qi (zX (W s_fix)) (qC (W s_fix)) LP hLP):=by
  intro s_fix aR LR LP hLR hLP hH
  let hE:O (y+2)->C(X×J0,J2 N):=fun l=>⟨fun p=>(1-(p.2:J))•aR l p.1+(p.2:J)•W s_fix l p.1,
      ((Jh.sub (Jr.comp (Ji.comp Jk))).smul ((aR l).continuous.comp Jj)).add
        ((Jr.comp (Ji.comp Jk)).smul ((W s_fix l).continuous.comp Jj))⟩
  refine he hE (hM s_fix) (fun x u z=>?_) aR (W s_fix)
    (fun l x=>by dsimp only[hE,coe_mk];simp)
    (fun l x=>by dsimp only[hE,coe_mk];simp) LR LP hLR hLP
  change((z:J)^m)•((1-(u:J))•S.val ((x,s_fix),z)+(u:J)•(∑ k:O (2*m+1),(z:J)^((k.val:ℤ)-(m:ℤ))•c k (x,s_fix)))=∑ l:O (y+2),(z:J)^l.val•((1-(u:J))•aR l x+(u:J)•W s_fix l x)
  have hN:((z:J)^m)•(∑ k:O (2*m+1),(z:J)^((k.val:ℤ)-(m:ℤ))•c k (x,s_fix))=y2 (W s_fix) x (z:J):=by
    dsimp only[y2];rw[Qk];have hx:(z:J)^(last (y+1)).val•W s_fix (last (y+1)) x=0:=by dsimp only[W,y];rw[Ug (by simp)];simp
    conv_rhs=>rw[U3,hx,Uu]
    refine Qc rfl fun k _=>?_
    dsimp only[W,y];rw[Fin.coe_castSucc,Uf k.isLt,QF,<- zpow_natCast,<- zpow_add₀ (q0 z),
      show(m:ℤ)+((k.val:ℤ)-(m:ℤ))=(k.val:ℤ) by ring,zpow_natCast];rfl
  rw[QJ,smul_comm ((z:J)^m),smul_comm ((z:J)^m),hH x z,hN];dsimp only[y2];simp_rw[QJ,Qg,Qk,smul_comm ((z:J)^_)]
 have hO:=hh 0 hC hU LP0 hG hLP0 (fun x z=>by
  have h:=hn x z;change(((z:J)^(m:ℤ))•(1:J2 N))*hc.val (x,z)=_ at h
  rw[JD,Ut,zpow_natCast] at h;rw[show S.val ((x,0),z)=hc.val (x,z) from lw (x,z),h])
 have hP:K.e (qi (zX (W 0)) (qC (W 0)) LP0 hLP0)=K.e (qi (zX (W 1)) (qC (W 1)) LP1 hLP1):=he E hw (fun _ _ _=>rfl) (W 0) (W 1)
    (fun l x=>by dsimp only[E,W];split_ifs <;> rfl)
    (fun l x=>by dsimp only[E,W];split_ifs <;> rfl) LP0 LP1 hLP0 hLP1
 have hQ:=hh 1 s LR2c LP1 hLR2c hLP1 (fun x z=>by
  have h:=hf x z;change ML.val x*((((z:J)^(m:ℤ))•(1:J2 N))*h4.val (x,z))*MR.val x=_ at h;rw[JD,Ut,zpow_natCast,JE,JD] at h
  rw[show S.val ((x,1),z)=ML.val x*h4.val (x,z)*MR.val x from lx (x,z),h])
 have hR:K.e (qi (zX s) (qC s) LR2c hLR2c)=
    K.e (qi (zX U) (qC U) hJ hA):=by
  let hb (f:O d->G2 X N):G2 X (d*N):=⟨⟨fun x=>zt (d:=d) fun i j=>if i=j then (f i).val x else 0,
      qM fun i j=>by split_ifs;exact(f i).val.continuous;exact Jh⟩,
     ⟨fun x=>zt (d:=d) fun i j=>if i=j then (f i).inv x else 0,
      qM fun i j=>by split_ifs;exact(f i).inv.continuous;exact Jh⟩,
     fun x=>by
       change zt _*zt _ = 1;rw[qk,<- y9];congr 1;ext i j r c;rw[Vr,Ql i]
       . by_cases hj:i=j
         . subst hj;simp[(f i).mul_inv]
         . simp[hj]
       . intro l _ hl;simp[hl.symm]
       . intro h;exact absurd (Qd i) h,
     fun x=>by
       change zt _*zt _ = 1;rw[qk,<- y9];congr 1;ext i j r c;rw[Vr,Ql i]
       . by_cases hj:i=j
         . subst hj;simp[(f i).inv_mul]
         . simp[hj]
       . intro l _ hl;simp[hl.symm]
       . intro h;exact absurd (Qd i) h⟩
  let hy:G2 X (d*N):=hb fun i=>if i.val < y then MR.symm else ML
  let hz:G2 X (d*N):=hb fun _=>MR
  refine k4 (zX U) (qC U) hJ hA hy hz (zX s) (qC s) LR2c hLR2c ?_ ?_
  . intro x
    dsimp only[zX,hy,hz,hb,coe_mk];rw[qk,qk];congr 1;ext i j r c;rw[Vr,Ql j]
    . simp only[UN]
      have hF:(∑ l:O d,(if i=l then (if i.val < y then MR.symm else ML).val x else 0)*(if l.val < y/\l=j then (-1:J2 N)
            else if l.val=y/\j.val=y then U ⟨y+1,by omega⟩ x else 0))*MR.val x=
          ((if i.val < y then MR.symm else ML).val x *
          (if i.val < y/\i=j then (-1:J2 N)
            else if i.val=y/\j.val=y then U ⟨y+1,by omega⟩ x else 0))*MR.val x:=by
        congr 1;rw[Ql i]
        . simp
        . intro l _ hl;simp[hl.symm]
        . intro h;exact absurd (Qd i) h
      rw[hF]
      by_cases hi:i.val < y
      . by_cases hj:i=j
        . subst hj;simp[hi,G2.symm,MR.inv_mul]
        . simp[hi,hj,show i.val≠y by omega]
      . have hS:i.val=y:=by omega
        by_cases lu:j.val=y <;> simp[hi,hS,lu,s]
    . intro l _ hl;simp[hl]
    . intro h;exact absurd (Qd j) h
  . intro x
    dsimp only[qC,hy,hz,hb,coe_mk];rw[qk,qk];congr 1;ext i j r c;rw[Vr,Ql j]
    . simp only[UN]
      have hF:(∑ l:O d,(if i=l then (if i.val < y then MR.symm else ML).val x else 0)*(if l.val < y/\j.val=l.val+1 then (1:J2 N)
            else if l.val=y then U ⟨j.val,by omega⟩ x else 0))*MR.val x=
          ((if i.val < y then MR.symm else ML).val x *
          (if i.val < y/\j.val=i.val+1 then (1:J2 N)
            else if i.val=y then U ⟨j.val,by omega⟩ x else 0))*MR.val x:=by
        congr 1;rw[Ql i]
        . simp
        . intro l _ hl;simp[hl.symm]
        . intro h;exact absurd (Qd i) h
      rw[hF]
      by_cases hi:i.val < y
      . by_cases l7:j.val=i.val+1
        . simp[hi,l7,G2.symm,MR.inv_mul]
        . simp[hi,l7,show i.val≠y by omega]
      . have hS:i.val=y:=by omega
        simp[hi,hS,s]
    . intro l _ hl;simp[hl]
    . intro h;exact absurd (Qd j) h
 have hY:=vK V m hU hG;have hZ:=vK h0 m hJ hA
 have li:K.e V=K.e h0:=by
  have h1:(m*N:K X)+K.e V=(m*N:K X)+K.e h0:=by
    calc
      (m*N:K X)+K.e V
        = K.e (qi (zX hC) (qC hC) hU hG):=hY.symm
      _ = K.e (qi (zX (W 0)) (qC (W 0)) LP0 hLP0):=hO
      _ = K.e (qi (zX (W 1)) (qC (W 1)) LP1 hLP1):=hP
      _ = K.e (qi (zX s) (qC s) LR2c hLR2c):=hQ.symm
      _ = K.e (qi (zX U) (qC U) hJ hA):=hR
      _ = (m*N:K X)+K.e h0:=hZ
  exact Vx h1
 have l0:K.e R=K.e Q:=by have h1:K.e V=K.e R:=(by dsimp only[V,h7];rw[K.k2,K.k2,K.k3,K.k3,Uu,Uu]);have h2:K.e h0=K.e Q:=(by dsimp only[h0,h3];rw[K.k2,K.k2,K.k3,K.k3,Uv,Uu]);rw[<- h1,li,h2]
 exact Uq.mpr l0
def z0d {X:Type}[J5 X][J6 X][J7 X](c:X):K.N X c ≃+ K.N (qe c q3) (zo c q3):=AddEquiv.ofBijective ({
    toFun:=fun u=>zq u b1
    map_zero':=vB b1
    map_add':=fun u v=>vc u v b1 }:K.N X c →+ K.N (qe c q3) (zo c q3))
 ⟨by
   intro u v W
   have f:(zq (u-v) b1).1=0:=by
     have s:zq (u-v) b1=0:=by
      rw[UR,vc,
       show zq (-v) b1=-(zq v b1) by
        apply eq_neg_of_add_eq_zero_left
        rw[<- vc,UL,vB]]
      have t:zq u b1=zq v b1:=W;rw[t,UK]
     rw[s];rfl
   have p:=QT (K.l (zm c q3)) f;rw[zO,QP] at p;have y:K.l fst (0:K X)+K.l fst (u-v).1*K.l snd b1.1=0:=(by rw[QP,Uv];exact p);have z:=(k5 0 (u-v).1 y).2;exact Uq.mp (Q6 z),
  by
   intro w;let k:K (X×S2):=K.l (zm c q3) w.1;rcases kA k with ⟨a,b,j⟩
   have R:a=0:=by
     let m:C(X,X×S2):=⟨fun x=>(x,q3),Jl.prodMk Jh⟩;have f:=QT (K.l m) j;have E:K.l m k=0:=by dsimp only[k];rw[<- Q7,<- K.o];have g:(zm c q3).comp m=const X (zo c q3):=(by ext x;exact qP c q3 x);rw[g,wg,show K.k1 (zo c q3) w.1=0 from w.2,VX]
     rw[E,QM,QO,<- Q7,<- K.o,<- Q7,<- K.o,<- Q7,<- K.o] at f;have h:ContinuousMap.fst.comp m=Jd X:=(by ext x;rfl);have i:ContinuousMap.snd.comp m=const X q3:=(by ext x;rfl)
     rw[h,i,K.kf,Q8,wg,
      show K.k1 q3 b1.1=0 from b1.2,VX,Uw,Uu] at f
     exact f.symm
   rw[R,QP,Uv] at j
   have d:b∈K.N X c:=by
     let n:C(S2,X×S2):=⟨fun q=>(c,q),Jh.prodMk Jl⟩;have f:=QT (K.l n) j;have E:K.l n k=0:=by dsimp only[k];rw[<- Q7,<- K.o];have g:(zm c q3).comp n=const S2 (zo c q3):=(by ext q;exact qK c q3 q);rw[g,wg,show K.k1 (zo c q3) w.1=0 from w.2,VX]
     rw[E,QO,<- Q7,<- K.o,<- Q7,<- K.o] at f;have h:ContinuousMap.fst.comp n=const S2 c:=(by ext q;rfl);have i:ContinuousMap.snd.comp n=Jd S2:=(by ext q;rfl);rw[h,i,K.kf,Q8,wg] at f
     have p:K.l (fst:C(Unit×S2,Unit)) (0:K Unit)+K.l (fst:C(Unit×S2,Unit)) ((K.k1 c b:ℤ):K Unit) *
       K.l (snd:C(Unit×S2,S2)) b1.1=0:=by
      rw[QP,Uv,UX,<- UX (K.l (snd:C(Unit×S2,S2))),<- QO,<- f,QP]
     have y:=(k5 (X:=Unit) 0 ((K.k1 c b:ℤ):K Unit) p).2;have z:K.k1 c b=0:=(by have:=QT K.k4 y;rw[K.kg,QP] at this;exact this);exact z
   refine ⟨⟨b,d⟩,?_⟩
   have r:K.k5 (zm c q3) (rfl:zm c q3 (c,q3)=zo c q3) (zq ⟨b,d⟩ b1)=
      K.k5 (zm c q3) (rfl:zm c q3 (c,q3)=zo c q3) w:=by
     apply Q6;change K.l (zm c q3) (zq ⟨b,d⟩ b1).1=k;rw[zO,j]
   exact qg c q3 r⟩
lemma kZ {X:Type}[J5 X][J6 X][J7 X](a:X) (u:K.N X a):z0d a u=zq u b1:=rfl
end
section
open scoped Matrix
lemma z0t:(0:J0)≠1:=fun h=>V8 (QT Subtype.val h)
abbrev qs {A B:Type}[J5 A][J5 B](h:A ≃ₜ B):C(A,B):=⟨h,h.continuous⟩
instance smash_t2Space {Y Z:Type} [J5 Y] [J6 Y] [J7 Y]
  [J5 Z] [J6 Z] [J7 Z](b:Y) (a:Z) :
  J7 (qe b a):=
 w6 (x4 b a)
lemma k6 (c:J) (a:c≠0):∃ γ:C(J0,J),γ 0=c/\γ 1=1/\∀ t,γ t≠0:=by
 by_cases g:c.im=0/\c.re<0
 . let f:J1->J:=fun t=>if t<=(1/2:J1) then ((1-2*t:J1):J)*c+((2*t:J1):J)*Jb
     else ((2-2*t:J1):J)*Jb+((2*t-1:J1):J)*1
   have k:Continuous f:=by
     refine Y3 ?_ ?_ Jl Jh (fun t u=>by
       rw[u];norm_num)
     . exact((Jr.comp (Jh.sub (Jh.mul Jl))).mul Jh).add
        ((Jr.comp (Jh.mul Jl)).mul Jh)
     . exact((Jr.comp (Jh.sub (Jh.mul Jl))).mul Jh).add
        ((Jr.comp ((Jh.mul Jl).sub Jh)).mul Jh)
   refine ⟨⟨fun t=>f t.1,k.comp Ji⟩,?_,?_,fun t=>?_⟩
   . change f 0=c;dsimp only[f];rw[Ud (by norm_num)];simp
   . change f 1=1;dsimp only[f];rw[Ue (by norm_num)];norm_num
   . change f t.1≠0;dsimp only[f]
     by_cases m:(t:J1)<=1/2
     . rw[Ud m];intro d;have i:=QT Complex.im d;have b:=QT Complex.re d;simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_re,Complex.mul_re,Complex.zero_im,Complex.zero_re,g.1] at i b;have q:(t:J1)=0:=(by linarith);rw[q] at b;linarith [g.2]
     . rw[Ue m];intro d;have b:=QT Complex.re d;simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.zero_re] at b;linarith
 . refine ⟨⟨fun t=>((1-(t:J1):J1):J)*c+((t:J1):J),
       ((Jr.comp (Jh.sub Ji)).mul Jh).add
        (Jr.comp Ji)⟩,
     by simp,by simp,fun t d=>?_⟩
   change((1-(t:J1):J1):J)*c+((t:J1):J)=0 at d;have i:=QT Complex.im d;have b:=QT Complex.re d;simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.mul_re,Complex.zero_im,Complex.zero_re,Ux,Uu,UD] at i b
   by_cases n:(t:J1)=1
   . rw[n] at b;linarith
   . have r:0<1-(t:J1):=UU (sub_nonneg.mpr t.2.2) (fun h=>n (by linarith));have j:c.im=0:=(mul_eq_zero.mp i).resolve_left r.ne';have s:0<=c.re:=(by by_contra hlt;push Not at hlt;exact g ⟨j,hlt⟩);have p:(t:J1)=0:=(by nlinarith [t.2.1]);rw[p] at b;apply a;apply Complex.ext <;> simp[j];linarith
def k7 {r:ℕ}(b a:G2 J0 r) (h:b.val 1=a.val 0):G2 J0 r:=
 let c:C(J0,J0):=
   ⟨fun t=>⟨min (2*t.1) 1,⟨le_min (by linarith [t.2.1]) zero_le_one,min_le_right _ _⟩⟩,
     ((Jh.mul Ji).min Jh).subtype_mk _⟩
 let d:C(J0,J0):=
   ⟨fun t=>⟨max (2*t.1-1) 0,⟨le_max_right _ _,max_le (by linarith [t.2.2]) zero_le_one⟩⟩,
     (((Jh.mul Ji).sub Jh).max Jh).subtype_mk _⟩
 have g:b.inv 1=a.inv 0:=by
   calc
     b.inv 1=a.inv 0*(a.val 0*b.inv 1):=by rw[<- JB,a.inv_mul,Ut]
     _ = a.inv 0:=by rw[<- h,b.mul_inv,Us]
 ⟨⟨fun t=>if t.1<=(1/2:J1) then b.val (c t) else a.val (d t),
   Y3 (b.val.continuous.comp c.continuous) (a.val.continuous.comp d.continuous)
     Ji Jh (fun t f=>by
       have i:c t=1:=Q6 (by dsimp[c];rw[f];norm_num);have j:d t=0:=Q6 (by dsimp[d];rw[f];norm_num)
       rw[i,j,h])⟩,
  ⟨fun t=>if t.1<=(1/2:J1) then b.inv (c t) else a.inv (d t),
   Y3 (b.inv.continuous.comp c.continuous) (a.inv.continuous.comp d.continuous)
     Ji Jh (fun t f=>by
       have i:c t=1:=Q6 (by dsimp[c];rw[f];norm_num);have j:d t=0:=Q6 (by dsimp[d];rw[f];norm_num)
       rw[i,j,g])⟩,
  fun t=>by
    change(if t.1<=(1/2:J1) then b.val (c t) else a.val (d t))*(if t.1<=(1/2:J1) then b.inv (c t) else a.inv (d t))=1
    by_cases f:t.1<=(1/2:J1)
    . rw[Ud f,Ud f,b.mul_inv]
    . rw[Ue f,Ue f,a.mul_inv],
  fun t=>by
    change(if t.1<=(1/2:J1) then b.inv (c t) else a.inv (d t))*(if t.1<=(1/2:J1) then b.val (c t) else a.val (d t))=1
    by_cases f:t.1<=(1/2:J1)
    . rw[Ud f,Ud f,b.inv_mul]
    . rw[Ue f,Ue f,a.inv_mul]⟩
lemma kn {r:ℕ}(a b:G2 J0 r) (h:a.val 1=b.val 0):(k7 a b h).val 0=a.val 0:=by
 change(if (0:J0).1<=(1/2:J1) then _ else _)=a.val 0
 have c:(0:J0).1<=(1/2:J1):=by change(0:J1)<=1/2;norm_num
 rw[Ud c];congr 1;apply Q6;change min (2*(0:J1)) 1=(0:J1);norm_num
lemma kB {r:ℕ}(b a:G2 J0 r) (h:b.val 1=a.val 0):(k7 b a h).val 1=a.val 1:=by
 change(if (1:J0).1<=(1/2:J1) then _ else _)=a.val 1
 have c:¬ (1:J0).1<=(1/2:J1):=by change ¬ (1:J1)<=1/2;norm_num
 rw[Ue c];congr 1;apply Q6;change max (2*(1:J1)-1) 0=(1:J1);norm_num
lemma j4 {r:ℕ}(A Ainv:J2 r) (a:A*Ainv=1) (b:Ainv*A=1):∃ γ:G2 J0 r,γ.val 0=A/\γ.val 1=1:=by
 induction r with
 | zero=>
   refine ⟨G2.Z2 0,?_,rfl⟩;ext i;exact Fin.elim0 i
 | succ r ih=>
   have hu:∃ j₀:O (r+1),A 0 j₀≠0:=by
     by_contra hall;push Not at hall
     have hg:=QU (QU a 0) 0;rw[JC,Matrix.one_apply_eq] at hg
     have hv:∑ k:O (r+1),A 0 k*Ainv k 0=0:=
       Qm fun k _=>by rw[hall k,Ux]
     rw[hv] at hg;exact V8 hg
   rcases hu with ⟨j₀,hb⟩
   let s (N:Ja (O (r+1)) (O (r+1)) J) (hN:N*N=0):G2 J0 (r+1):=
     have w:∀ c:J,(1+c•N)*(1+(-c)•N)=1:=fun c=>by rw[UH,UG,UG,Ut,Us,JD,JE,JE,Ut,hN,QI,QI,Uu,neg_smul,Uz,UL,Uu]
     ⟨⟨fun t=>1+(t:J)•N,Jh.add ((Jr.comp Ji).smul Jh)⟩,
      ⟨fun t=>1+(-(t:J))•N,Jh.add ((Jr.comp Ji).neg.smul Jh)⟩,
      fun t=>w (t:J),fun t=>by change(1+(-(t:J))•N)*(1+(t:J)•N)=1;simpa only [UE] using w (-(t:J))⟩
   have hh:∃ (γ₁:G2 J0 (r+1)),γ₁.val 0=A/\γ₁.val 1 0 0≠0:=by
     by_cases h9:A 0 0≠0
     . exact ⟨⟨const _ A,const _ Ainv,fun _=>a,fun _=>b⟩,rfl,h9⟩
     . push Not at h9
       have hl:j₀≠0:=fun h=>hb (h ▸ h9)
       let q:Ja (O (r+1)) (O (r+1)) J:=Matrix.single j₀ 0 (1:J)
       have hm:q*q=0:=by
         ext i j;rw[JC,JI];refine Qm fun k _=>?_;simp only[q,Matrix.single_apply]
         split_ifs with a b
         . exact absurd (a.2.trans b.1.symm) hl.symm
         . simp
         . simp
         . simp
       let hn:G2 J0 (r+1):=⟨const _ A,const _ Ainv,fun _=>a,fun _=>b⟩;refine ⟨hn.mul (s q hm),by change A*(1+(0:J)•q)=A;simp,?_⟩;change(A*(1+(1:J)•q)) 0 0≠0;rw[UG,Us,QG,JJ,h9,Uv,JC,Ql j₀]
       . simp[q];exact hb
       . intro k _ hk;simp[q,hk.symm]
       . intro h;exact absurd (Qd j₀) h
   rcases hh with ⟨γ₁,hf,h4⟩;let B:=γ₁.val 1;let hz:=γ₁.inv 1;let d:Ja (O (r+1)) (O (r+1)) J:=Je fun i j=>if i≠0/\j=0 then -(B i 0/B 0 0) else 0
   have ho:d*d=0:=by
     ext i j;rw[JC,JI];refine Qm fun k _=>?_
     dsimp only[d,of_apply];by_cases P:k=0
     . subst P;simp
     . simp[P]
   let n:Ja (O (r+1)) (O (r+1)) J:=Je fun i j=>if i=0/\j≠0 then -(B 0 j/B 0 0) else 0
   have hp:n*n=0:=by
     ext i j;rw[JC,JI];refine Qm fun k _=>?_
     dsimp only[n,of_apply];by_cases P:k=0
     . subst P;simp
     . simp[P]
   let hq:G2 J0 (r+1):=⟨const _ B,const _ hz,fun _=>γ₁.mul_inv 1,fun _=>γ₁.inv_mul 1⟩;let g:G2 J0 (r+1):=((s d ho).mul hq).mul (s n hp);have hc:g.val 0=B:=(by change(1+(0:J)•d)*B*(1+(0:J)•n)=B;simp);let D:=g.val 1;let y:=g.inv 1
   have m:∀ i j:O (r+1),((1+d)*B) i j=if i=0 then B 0 j else B i j-(B i 0/B 0 0)*B 0 j:=fun i j=>by
     rw[UH,Ut,JJ]
     have w:(d*B) i j=if i=0 then 0 else -(B i 0/B 0 0)*B 0 j:=by
       rw[JC,Ql (0:O (r+1))]
       . dsimp only[d,of_apply];by_cases S:i=0 <;> simp[S]
       . intro k _ hk;dsimp only[d,of_apply];simp[hk]
       . intro h;exact absurd (Qd _) h
     rw[w];by_cases S:i=0 <;> simp[S,UR]
   have u:∀ i j:O (r+1),D i j=((1+d)*B) i j-(if j=0 then 0 else ((1+d)*B) i 0*(B 0 j/B 0 0)):=fun i j=>by
     change((1+(1:J)•d)*B*(1+(1:J)•n)) i j=_;rw[QG,QG,UG,Us,JJ]
     have w:(((1+d)*B)*n) i j=if j=0 then 0 else ((1+d)*B) i 0*(-(B 0 j/B 0 0)):=by
       rw[JC,Ql (0:O (r+1))]
       . dsimp only[n,of_apply];by_cases hj:j=0 <;> simp[hj]
       . intro k _ hk;dsimp only[n,of_apply];simp[hk]
       . intro h;exact absurd (Qd _) h
     rw[w];by_cases hj:j=0 <;> simp[hj,UR]
   have hs:D 0 0=B 0 0:=(by rw[u,m];simp);have ha:B 0 0≠0:=h4;have hA:∀ j:O (r+1),j≠0->D 0 j=0:=fun j hj=>by rw[u,m,m];simp only[UN,hj,UO];rw[mul_div_cancel₀ _ ha,UC]
   have U:∀ i:O (r+1),i≠0->D i 0=0:=fun i S=>by rw[u,m];simp only[S,UO,UN,UD];rw[div_mul_cancel₀ _ ha,UC]
   let M:J2 r:=Je fun i j=>D i.succ j.succ
   let z:J2 r:=Je fun i j=>y i.succ j.succ
   have V:∀ i:O (r+1),i≠0->y i 0=0:=fun i S=>by
     have h0:(y*D) i 0=0:=(by change(g.inv 1*g.val 1) i 0=0;rw[g.inv_mul 1,Matrix.one_apply_ne S]);rw[JC,Ql (0:O (r+1))] at h0
     . rw[hs] at h0;exact(mul_eq_zero.mp h0).resolve_right h4
     . intro k _ hk;rw[U k hk,Uw]
     . intro h;exact absurd (Qd _) h
   have hE:M*z=1:=(by ext i j;have h:(D*y) i.succ j.succ=(1:Ja (O (r+1)) (O (r+1)) J) i.succ j.succ:=QU (QU (g.mul_inv 1) i.succ) j.succ;rw[JC,Fin.sum_univ_succ,U i.succ (Y0 i),Ux,Uv] at h;simpa[M,z,JC,JF] using h);have hF:z*M=1:=(by ext i j;have h:(y*D) i.succ j.succ=(1:Ja (O (r+1)) (O (r+1)) J) i.succ j.succ:=QU (QU (g.inv_mul 1) i.succ) j.succ;rw[JC,Fin.sum_univ_succ,V i.succ (Y0 i),Ux,Uv] at h;simpa[M,z,JC,JF] using h);rcases k6 (B 0 0) h4 with ⟨H,hC,hD,Q⟩;rcases ih M z hE hF with ⟨p,hx,hy⟩;let f (c:J) (K:J2 r):Ja (O (r+1)) (O (r+1)) J:=Je fun i j=>Fin.cases (Fin.cases c (fun _=>0) j) (fun W=>Fin.cases 0 (fun R=>K W R) j) i
   have E:∀ h5 h6 h7 h8,f h5 h7*f h6 h8=f (h5*h6) (h7*h8):=fun h5 h6 h7 h8=>by
     ext i j;rw[JC,Fin.sum_univ_succ]
     refine Fin.cases ?_ (fun W=>?_) i <;> refine Fin.cases ?_ (fun R=>?_) j <;>
       simp[f,JC]
   have v:f 1 1=1:=by
     ext i j;refine Fin.cases ?_ (fun W=>?_) i <;> refine Fin.cases ?_ (fun R=>?_) j
     . simp[f]
     . simp[f,JF,(Y0 R).symm]
     . simp[f,JF,Y0 W]
     . simp[f,JF]
   let x:G2 J0 (r+1):=
     ⟨⟨fun t=>f (H t) (p.val t),by
         rw[z2];intro i j;refine Fin.cases ?_ (fun W=>?_) i <;> refine Fin.cases ?_ (fun R=>?_) j
         . exact H.continuous
         . exact Jh
         . exact Jh
         . exact(z2.mp p.val.continuous) W R⟩,
      ⟨fun t=>f (H t)⁻¹ (p.inv t),by
         rw[z2];intro i j;refine Fin.cases ?_ (fun W=>?_) i <;> refine Fin.cases ?_ (fun R=>?_) j
         . exact H.continuous.inv₀ Q
         . exact Jh
         . exact Jh
         . exact(z2.mp p.inv.continuous) W R⟩,
      fun t=>by
            change f (H t) (p.val t)*f (H t)⁻¹ (p.inv t)=1;rw[E,Uk (Q t),p.mul_inv t,v],
      fun t=>by
            change f (H t)⁻¹ (p.inv t)*f (H t) (p.val t)=1
            rw[E,Ul (Q t),p.inv_mul t,v]⟩
   have hd:x.val 0=D:=by
     ext i j;change f (H 0) (p.val 0) i j=D i j;rw[hC,hx];refine Fin.cases ?_ (fun W=>?_) i <;> refine Fin.cases ?_ (fun R=>?_) j
     . exact hs.symm
     . exact(hA R.succ (Y0 R)).symm
     . exact(U W.succ (Y0 W)).symm
     . rfl
   have he:x.val 1=1:=(by change f (H 1) (p.val 1)=1;rw[hD,hy,v]);let ht:=k7 γ₁ g hc.symm;have hw:ht.val 1=x.val 0:=(by rw[kB,hd]);refine ⟨k7 ht x hw,?_,?_⟩
   . rw[kn,kn,hf]
   . rw[kB,he]
def qE:C(J0,S1):=⟨fun t=>z5 (2*pi*t.1),zr.comp (Jh.mul Ji)⟩
lemma yC:Surjective qE:=fun z=>by rcases xl z with ⟨a,rfl⟩;let u:J1:=Int.fract (a/(2*pi));have d:0<=u:=Int.fract_nonneg _;have f:u<=1:=(Int.fract_lt_one _).le;refine ⟨⟨u,⟨d,f⟩⟩,?_⟩;apply Q6;change exp (((2*pi*u:J1):J)*Jb)=exp ((a:J)*Jb);have b:2*pi*u=a-(⌊a/(2*pi)⌋:ℤ)*(2*pi):=(by dsimp only[u];rw[Int.fract];field_simp[wG]);rw[b];push_cast;rw[UI,Complex.exp_sub];have c:exp (((⌊a/(2*pi)⌋:ℤ):J)*((2*pi:J)*Jb))=1:=(by rw[Ye,Complex.exp_two_pi_mul_I,one_zpow]);rw[Uy,c,div_one]
lemma xU (b a:J0):qE b=qE a ↔ b=a\/(b=0/\a=1)\/(b=1/\a=0):=by
 constructor
 . intro h
   have d:exp (((2*pi*b.1:J1):J)*Jb)=
      exp (((2*pi*a.1:J1):J)*Jb):=by
     have:=QT Subtype.val h;simpa[qE,z5] using this
   rw[Complex.exp_eq_exp_iff_exists_int] at d;rcases d with ⟨k,q⟩;have g:=QT Complex.im q;have i:((2*pi:J1):J)=2*(pi:J):=(by push_cast;rfl);rw[<- i] at g;simp only[Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im,Complex.intCast_re,Complex.intCast_im,Us,Uw,Ux,Uu] at g;have c:b.1-a.1=(k:J1):=by have:(2*pi)*(b.1-a.1)=(2*pi)*(k:J1):=(by linarith);exact mul_left_cancel₀ wG this
   have n:k<=1:=by have:(k:J1)<=1:=(by linarith [b.2.2,a.2.1]);exact_mod_cast this
   have p:-1<=k:=by have:(-1:J1)<=(k:J1):=(by linarith [b.2.1,a.2.2]);exact_mod_cast this
   have f:k=-1\/k=0\/k=1:=(by omega);rcases f with rfl | rfl | rfl
   . right;left;push_cast at c;have j:b.1=0:=(by linarith [b.2.1,a.2.2]);have m:a.1=1:=(by linarith [b.2.1,a.2.2]);exact ⟨Q6 j,Q6 m⟩
   . left;push_cast at c;apply Q6;linarith
   . right;right;push_cast at c;have j:b.1=1:=(by linarith [b.2.2,a.2.1]);have m:a.1=0:=(by linarith [b.2.2,a.2.1]);exact ⟨Q6 j,Q6 m⟩
 . rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
   . rfl
   . apply Q6;change exp _ = exp _;simp[Complex.exp_two_pi_mul_I]
   . apply Q6;change exp _ = exp _;simp[Complex.exp_two_pi_mul_I]
lemma z00 (u:K.N S1 yz):u=0:=by
 apply Q6;rcases K.ki u.1 with ⟨A,r,hz⟩;have hs:K.k1 yz (K.e A)=r:=(by have h0:K.k1 yz u.1=0:=K.k0.mp u.2;rw[hz,QN,K.kl,Uq] at h0;exact h0)
 let Q:C(J0×J0,J0):=⟨fun q=>⟨q.1.1*q.2.1,⟨Um q.1.2.1 q.2.2.1,mul_le_one₀ q.1.2.2 q.2.2.1 q.2.2.2⟩⟩,
   ((Ji.comp Jj).mul (Ji.comp Jk)).subtype_mk _⟩
 let W:Id (J0×J0):=A.pullback (qE.comp Q);have ha:=K.kn W;have hP:W.pullback ⟨fun t=>(t,1),Jl.prodMk Jh⟩=A.pullback qE:=(by dsimp only[W,Id.pullback];congr 1;ext t i j;have hm:Q (t,1)=t:=Q6 (Us t.1);change A.P (qE (Q (t,1))) i j=A.P (qE t) i j;rw[hm]);let S:Id J0:=⟨A.n,const _ (A.P yz),fun _=>A.idem yz⟩;have hQ:W.pullback ⟨fun t=>(t,0),Jl.prodMk Jh⟩=S:=by dsimp only[W,Id.pullback,S];congr 1;ext t i j;have hm:Q (t,0)=0:=Q6 (Uw t.1);have h0:qE 0=yz:=(by apply Q6;change exp _ = 1;simp);change A.P (qE (Q (t,0))) i j=A.P yz i j;rw[hm,h0]
 rw[hQ,hP] at ha;rcases K.kq (A.P yz) (A.idem yz) with ⟨m,U0,V0,hI,hJ⟩;have E:IE S (Id.t m):=⟨const _ U0,const _ V0,fun _=>hI,fun _=>hJ⟩;have hR:m=r:=by have hK:=K.T (ha.symm.trans E);have hn:=QT (K.k1 (0:J0)) hK;rw[K.k6,K.kl] at hn;have h0:qE 0=yz:=(by apply Q6;change exp _ = 1;simp);have hL:K.k1 (0:J0) (K.e (A.pullback qE))=K.k1 yz (K.e A):=(by change K.k1 (0:J0) (K.l qE (K.e A))=_;rw[K.kd,h0]);rw[hL,hs] at hn;exact Int.ofNat.inj hn.symm
 subst hR;have ht:IE (A.pullback qE) (Id.t m):=ha.symm.trans E;rcases ht.exists_glConj with ⟨G0,hX⟩;let G:G2 J0 (A.n+m):=G0;let c:Ja (O (A.n+m)) (O (A.n+m)) J:=z0 (0:J2 A.n) (1:J2 m);have hG:∀ t,G.val t*z0 (A.P (qE t)) (0:J2 m)*G.inv t=c:=fun t=>hX t
 let C:Ja (O (A.n+m)) (O (A.n+m)) J:=G.val 1*G.inv 0;let f:Ja (O (A.n+m)) (O (A.n+m)) J:=G.val 0*G.inv 1
 have ho:C*f=1:=by
  calc
    G.val 1*G.inv 0*(G.val 0*G.inv 1)
      = G.val 1*(G.inv 0*G.val 0)*G.inv 1:=by simp[JB]
    _ = 1:=by rw[G.inv_mul 0,Us,G.mul_inv 1]
 have hx:f*C=1:=by
  calc
    G.val 0*G.inv 1*(G.val 1*G.inv 0)
      = G.val 0*(G.inv 1*G.val 1)*G.inv 0:=by simp[JB]
    _ = 1:=by rw[G.inv_mul 1,Us,G.mul_inv 0]
 have hd:C*c=c*C:=by
  have hS:qE 0=qE 1:=(xU 0 1).mpr (QX (QW ⟨rfl,rfl⟩));have hC:=hG 0;have hb:=hG 1;rw[<- hS] at hb
  have hT:z0 (A.P (qE 0)) (0:J2 m)=G.inv 0*c*G.val 0:=by
    calc
      z0 (A.P (qE 0)) (0:J2 m)
        = (G.inv 0*G.val 0)*z0 (A.P (qE 0)) (0:J2 m)*(G.inv 0*G.val 0):=by
         rw[G.inv_mul 0,Ut,Us]
      _ = G.inv 0*(G.val 0*z0 (A.P (qE 0)) (0:J2 m)*G.inv 0)*G.val 0:=by
         simp only[JB]
      _ = G.inv 0*c*G.val 0:=by rw[hC]
  rw[hT] at hb
  calc
    C*c=G.val 1*G.inv 0*c*(G.val 0*G.inv 0):=by
        rw[G.mul_inv 0,Us]
    _ = (G.val 1*(G.inv 0*c*G.val 0)*(G.inv 1*G.val 1))*G.inv 0:=by
        rw[G.inv_mul 1,Us];simp only[JB]
    _ = (G.val 1*(G.inv 0*c*G.val 0)*G.inv 1)*(G.val 1*G.inv 0):=by
        simp only[JB]
    _ = c*C:=by rw[hb]
 have U:∀ u v:O (A.n+m),c u v=
    match J3.symm u,J3.symm v with
    | inr a,inr b=>(1:J2 m) a b
    | _,_=>0:=fun u v=>by dsimp only[c];rw[zi];cases J3.symm u <;> cases J3.symm v <;> rfl
 have s:∀(M:Ja (O (A.n+m)) (O (A.n+m)) J),M*c=c*M->M=z0 (Je fun i j=>M (J3 (inl i)) (J3 (inl j)))
      (Je fun i j=>M (J3 (inr i)) (J3 (inr j))):=fun M hy=>by
  ext u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v;rw[zi,JX,JX];rcases su with i | i <;> rcases sv with j | j
  . rfl
  . have h:=QU (QU hy (J3 (inl i))) (J3 (inr j));rw[JC,JC,<- J3.sum_comp,<- J3.sum_comp,Qo,Qo] at h;simp only[U,JX,Uw,Ux,Qh,Uv,JF,mul_ite,Us,Qj,Qd,UN] at h;exact h
  . have h:=QU (QU hy (J3 (inr i))) (J3 (inl j));rw[JC,JC,<- J3.sum_comp,<- J3.sum_comp,Qo,Qo] at h;simp only[U,JX,Uw,Ux,Qh,Uv,JF,ite_mul,Ut,Qi,Qd,UN] at h;exact h.symm
  . rfl
 let h5:J2 A.n:=Je fun i j=>C (J3 (inl i)) (J3 (inl j))
 let h6:J2 m:=Je fun i j=>C (J3 (inr i)) (J3 (inr j))
 let w:J2 A.n:=Je fun i j=>f (J3 (inl i)) (J3 (inl j))
 let x:J2 m:=Je fun i j=>f (J3 (inr i)) (J3 (inr j))
 have V:C=z0 h5 h6:=s C hd
 have h7:f*c=c*f:=by
  calc
    f*c=f*c*(C*f):=by rw[ho,Us]
    _ = f*(c*C)*f:=by simp[JB]
    _ = (f*C)*c*f:=by rw[<- hd];simp[JB]
    _ = c*f:=by rw[hx,Ut]
 have D:f=z0 w x:=s f h7
 have h3:∀(hc:J2 A.n) (P₂:J2 m),z0 hc P₂=1->hc=1/\P₂=1:=fun hc P₂ h=>
  ⟨by ext i j;simpa[zi,JF] using QU (QU h (J3 (inl i))) (J3 (inl j)),
   by ext i j;simpa[zi,JF] using QU (QU h (J3 (inr i))) (J3 (inr j))⟩
 have ⟨hM₁1,hM₂1⟩:=h3 (h5*w) (h6*x) (by rw[<- zD,<- V,<- D,ho]);have ⟨hM₁2,hM₂2⟩:=h3 (w*h5) (x*h6) (by rw[<- zD,<- D,<- V,hx]);rcases j4 h5 w hM₁1 hM₁2 with ⟨R,hh,hi⟩;rcases j4 h6 x hM₂1 hM₂2 with ⟨y,hj,hk⟩
 let p:C(J0,J0):=
  ⟨fun t=>⟨1-t.1,⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩,
    (Jh.sub Ji).subtype_mk _⟩
 let d:G2 J0 (A.n+m):=(R.comp p).directSum (y.comp p)
 have hU:d.val 0=1:=by
  have hu:p 0=1:=Q6 (by change(1:J1)-0=1;norm_num);change z0 (R.val (p 0)) (y.val (p 0))=1;rw[hu,hi,hk];ext u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v;rw[zi,JX,JX];have hD:∀(a:O A.n) (b:O m),Fin.castAdd m a≠Fin.natAdd A.n b:=fun a b h=>by have:=QT Fin.val h;dsimp at this;omega
  have hE:∀(a:O m) (b:O A.n),Fin.natAdd A.n a≠Fin.castAdd m b:=fun a b h=>by have:=QT Fin.val h;dsimp at this;omega
  cases su <;> cases sv <;> simp[JF,hD,hE]
 have hV:d.val 1=C:=by have hv:p 1=0:=Q6 (by change(1:J1)-1=0;norm_num);change z0 (R.val (p 1)) (y.val (p 1))=C;rw[hv,hh,hj,V]
 have hg:∀ t,d.inv t*c*d.val t=c:=fun t=>by change z0 (R.inv (p t)) (y.inv (p t))*z0 0 1*z0 (R.val (p t)) (y.val (p t))=z0 0 1;rw[zD,zD,Uw,Ux,Us,y.inv_mul]
 let H:G2 J0 (A.n+m):=d.symm.mul G
 have h8:H.val 0=H.val 1:=by
  have hp:d.inv 0=1:=by
    calc
      d.inv 0=d.inv 0*d.val 0:=by rw[hU,Us]
      _ = 1:=d.inv_mul 0
  have hr:d.inv 1=f:=by
    calc
      d.inv 1=d.inv 1*(d.val 1*f):=by rw[hV,ho,Us]
      _ = f:=by rw[<- JB,d.inv_mul 1,Ut]
  change d.inv 0*G.val 0=d.inv 1*G.val 1;rw[hp,Ut,hr]
  calc
    G.val 0=G.val 0*(G.inv 1*G.val 1):=by rw[G.inv_mul 1,Us]
    _ = f*G.val 1:=(JB _ _ _).symm
 have hq:Topology.IsQuotientMap qE:=qE.continuous.isClosedMap.isQuotientMap qE.continuous yC
 have h9:H.inv 0=H.inv 1:=by
  calc
    H.inv 0=H.inv 1*(H.val 1*H.inv 0):=by rw[<- JB,H.inv_mul 1,Ut]
    _ = H.inv 1:=by rw[<- h8,H.mul_inv 0,Us]
 let h4 (F:C(J0,Ja (O (A.n+m)) (O (A.n+m)) J)) (hF:F 0=F 1):{ G:C(S1,Ja (O (A.n+m)) (O (A.n+m)) J) // ∀ t,G (qE t)=F t }:=
  have he:∀ t,F (yC (qE t)).choose=F t:=fun t=>by
    rcases(xU _ t).mp (yC (qE t)).choose_spec with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    . rw[h]
    . rw[h1,h2,hF]
    . rw[h1,h2,<- hF]
  ⟨⟨fun z=>F (yC z).choose,hq.continuous_iff.mpr (by convert F.continuous using 1;funext t;exact he t)⟩,he⟩
 have g:=h4 H.val h8;have k:=h4 H.inv h9
 let hH:G2 S1 (A.n+m):=⟨g.1,k.1,
   fun z=>by rcases yC z with ⟨t,rfl⟩;rw[g.2,k.2,H.mul_inv],
   fun z=>by rcases yC z with ⟨t,rfl⟩;rw[g.2,k.2,H.inv_mul]⟩
 have hw:IE (A.add (Id.zm m)) ((Id.zm A.n).add (Id.t m)):=by
  refine IE.og rfl hH.symm fun z=>?_
  simp only[JM];rcases yC z with ⟨t,rfl⟩;change c=g.1 (qE t)*z0 (A.P (qE t)) (0:J2 m)*k.1 (qE t);rw[g.2,k.2];change c=(d.inv t*G.val t)*z0 (A.P (qE t)) (0:J2 m)*(G.inv t*d.val t)
  calc
    c=d.inv t*c*d.val t:=(hg t).symm
    _ = d.inv t*(G.val t*z0 (A.P (qE t)) (0:J2 m)*G.inv t)*d.val t:=by rw[<- hG t]
    _ = (d.inv t*G.val t)*z0 (A.P (qE t)) (0:J2 m)*(G.inv t*d.val t):=by
        simp only[JB]
 have hW:K.e A=(m:K S1):=by have h1:=K.T hw;rw[K.k2,K.k2,K.k3,K.k3,K.k6,Uu,Uv] at h1;exact h1
 change u.1=0;rw[hz,hW,UC]
abbrev z7 (n:ℕ):=EuclideanSpace J1 (O n)
abbrev z3 (n:ℕ):=sphere (0:z7 (n+1)) 1
abbrev zh (n:ℕ):=closedBall (0:z7 n) 1
instance eucSphere_t2Space (n:ℕ):J7 (z3 n):=
 inferInstanceAs (J7 (sphere (0:z7 (n+1)) 1))
instance eucSphere_compactSpace (n:ℕ):J6 (z3 n):=
 inferInstanceAs (J6 (sphere (0:z7 (n+1)) 1))
def ze (n:ℕ):Set (zh n):={v | ‖(v:z7 n)‖=1}
lemma kV (n:ℕ):Jc (ze n):=Uc (Jo.comp Ji) Jh
lemma zN {n:ℕ}(v:zh n):‖(v:z7 n)‖<=1:=by simpa only [Qz,QA] using v.2
lemma y0 {n:ℕ}(x:z3 n):‖(x:z7 (n+1))‖^2=1:=by
 have h:‖(x:z7 (n+1))‖=1:=by simpa only [Qy,QA] using x.2
 rw[h,UP]
lemma q8 {n:ℕ}(v:z7 n):‖v‖^2=∑ i:O n,(v i)^2:=by
 rw[EuclideanSpace.norm_eq,Qr (Yi fun _ _=>Un _)];exact Qc rfl fun i _=>Qu (v i) ▸ sq_abs (v i)
def w9 {n:ℕ}(i:O n):z7 n:=PiLp.single 2 i (1:J1)
lemma jB {n:ℕ}(i:O n):‖w9 i‖=1:=by dsimp only[w9];rw[QY,QE]
lemma wl {n:ℕ}(i j:O n):w9 i j=if j=i then 1 else 0:=QZ 2 J1 i 1 j
def z9 (n:ℕ):z3 n:=
 ⟨w9 (last n),by
  rw[Qy,QA,jB]⟩
def vf {k:ℕ}(a:1<=k):zh k:=
 ⟨w9 ⟨0,a⟩,by
  rw[Qz,QA,jB]⟩
lemma yZ {k:ℕ}(a:1<=k):vf a∈ze k:=jB ⟨0,a⟩
def yn {k:ℕ}(v:z7 k) (y:J1):z7 (k+1):=WithLp.toLp 2 (Fin.snoc (ofLp v) y)
lemma vL {k:ℕ}(v:z7 k) (y:J1):yn v y (last k)=y:=by simp[yn]
lemma wM {k:ℕ}(v:z7 k) (y:J1) (j:O k):yn v y j.castSucc=v j:=by simp[yn]
lemma xC {k:ℕ}(v:z7 k) (y:J1):‖yn v y‖^2=‖v‖^2+y^2:=by rw[q8,q8,U3];simp[wM,vL]
def z0R (C:Type) (p q:J0×C):Prop:=p=q\/(p.1=0/\q.1=0)\/(p.1=1/\q.1=1)
def k8 (C:Type):Setoid (J0×C) where
 r:=z0R C
 iseqv:={
  refl:=fun _=>QW rfl
  symm:=by rintro a b (rfl | ⟨d,f⟩ | ⟨d,f⟩);exact QW rfl;exact QX (QW ⟨f,d⟩);exact QX (QX ⟨f,d⟩)
  trans:=by
   rintro a b c (rfl | ⟨d,f⟩ | ⟨d,f⟩) (rfl | ⟨g,h⟩ | ⟨g,h⟩)
   . exact QW rfl
   . exact QX (QW ⟨g,h⟩)
   . exact QX (QX ⟨g,h⟩)
   . exact QX (QW ⟨d,f⟩)
   . exact QX (QW ⟨d,h⟩)
   . exact absurd (f.symm.trans g) z0t
   . exact QX (QX ⟨d,f⟩)
   . exact absurd (g.symm.trans f) z0t
   . exact QX (QX ⟨d,h⟩) }
def vx (C:Type) [J5 C]:Type:=Quotient (k8 C)
instance {C:Type} [J5 C]:J5 (vx C):=
 inferInstanceAs (J5 (Quotient (k8 C)))
instance {C:Type} [J5 C] [J6 C]:J6 (vx C):=
 Quotient.compactSpace
def yk {C:Type}[J5 C]:C(J0×C,vx C):=⟨Quotient.mk (k8 C),Jq⟩
lemma k9 {C:Type}[J5 C]:Topology.IsQuotientMap (yk (C:=C)):=isQuotientMap_quotient_mk'
def xm {C Z:Type}[J5 C][J5 Z](f:C(J0×C,Z)) (b:∀ c₁ c₂:C,f (0,c₁)=f (0,c₂)) (a:∀ c₁ c₂:C,f (1,c₁)=f (1,c₂)):C(vx C,Z):=
 ⟨Quotient.lift f (by
   rintro⟨g,c₁⟩ ⟨i,c₂⟩ (h | ⟨c,d⟩ | ⟨c,d⟩)
   . rw[h]
   . dsimp at c d;subst c;subst d;exact b c₁ c₂
   . dsimp at c d;subst c;subst d;exact a c₁ c₂),
  k9.continuous_iff.mpr f.continuous⟩
def qF:S1 ≃ₜ z3 1:=by
 let b:S1->z7 2:=fun z=>WithLp.toLp 2 ![Complex.re (z:J),Complex.im (z:J)]
 have c:Continuous b:=
  (Jz 2 (fun _:O 2=>J1)).comp (Jm fun i=>by
    fin_cases i
    . exact Complex.continuous_re.comp zn
    . exact Complex.continuous_im.comp zn)
 have h:∀ z:S1,b z∈sphere (0:z7 2) 1:=fun z=>by
  rw[Qy,QA];have m:‖b z‖^2=1:=by rw[q8,Fin.sum_univ_two];have k:‖(z:J)‖^2=1:=(by rw[yr,UP]);rw[<- Y7,Yz] at k;simpa[b,sq] using k
  have n:0<=‖b z‖:=QC _;nlinarith
 let f:C(S1,z3 1):=⟨fun z=>⟨b z,h z⟩,c.subtype_mk h⟩;let a:z3 1->J:=fun x=>((x:z7 2) 0:J)+((x:z7 2) 1:J)*Jb
 have d:Continuous a:=(Jr.comp ((Jn (0:O 2)).comp ((JA 2 (fun _:O 2=>J1)).comp Ji))).add
    ((Jr.comp ((Jn (1:O 2)).comp ((JA 2 (fun _:O 2=>J1)).comp Ji))).mul Jh)
 have j:∀ x:z3 1,a x∈sphere (0:J) 1:=fun x=>by
  rw[Qy,QA];have m:‖a x‖^2=1:=by rw[<- Y7,Yz];have p:=y0 x;rw[q8,Fin.sum_univ_two] at p;have q:(a x).re=(x:z7 2) 0:=(by simp[a]);have r:(a x).im=(x:z7 2) 1:=(by simp[a]);rw[q,r];simpa[sq] using p
  have n:0<=‖a x‖:=QC _;nlinarith
 let g:C(z3 1,S1):=⟨fun x=>⟨a x,j x⟩,d.subtype_mk j⟩
 exact
  { toFun:=f
    invFun:=g
    left_inv:=fun z=>Q6 (Complex.ext (by simp[f,b,g,a]) (by simp[f,b,g,a]))
    right_inv:=fun x=>Q6 (by
      ext i;fin_cases i <;> simp[f,b,g,a])
    continuous_toFun:=f.continuous
    continuous_invFun:=g.continuous }
def z0i (k:ℕ):C(J0×z3 k,z3 (k+1)):=
 ⟨fun p=>⟨yn (Real.sin (pi*p.1.1)•(p.2:z7 (k+1))) (Real.cos (pi*p.1.1)),by
   rw[Qy,QA];have a:‖yn (Real.sin (pi*p.1.1)•(p.2:z7 (k+1))) (Real.cos (pi*p.1.1))‖^2=1:=(by rw[xC,QB,Uo,Qu,sq_abs,y0 p.2,Us,Vy]);have b:0<=‖yn (Real.sin (pi*p.1.1)•(p.2:z7 (k+1))) (Real.cos (pi*p.1.1))‖:=QC _
   nlinarith⟩,
  ((Jz 2 (fun _:O (k+2)=>J1)).comp (Jm fun i=>by
   refine Fin.lastCases ?_ (fun j=>?_) i
   . simp only[Fin.snoc_last];exact Ju.comp (Jh.mul (Ji.comp Jj))
   . simp only[Fin.snoc_castSucc]
     exact(Jv.comp (Jh.mul (Ji.comp Jj))).mul ((Jn j).comp ((JA 2 (fun _:O (k+1)=>J1)).comp (Ji.comp Jk))))).subtype_mk _⟩
def yF (k:ℕ):C(vx (z3 k),z3 (k+1)):=xm (z0i k)
 (fun a b=>Q6 (by
  ext i;refine Fin.lastCases ?_ (fun j=>?_) i
  . change yn _ _ (last _)=yn _ _ (last _);simp[vL]
  . change yn _ _ j.castSucc=yn _ _ j.castSucc;simp[wM]))
 (fun a b=>Q6 (by
  ext i;refine Fin.lastCases ?_ (fun j=>?_) i
  . change yn _ _ (last _)=yn _ _ (last _);simp[vL]
  . change yn _ _ j.castSucc=yn _ _ j.castSucc;simp[wM]))
lemma w1 (k:ℕ) (t:J0) (v:z3 k):((yF k (yk (t,v)):z3 (k+1)):z7 (k+2)) (last (k+1))=Real.cos (pi*t.1):=by change yn (Real.sin (pi*t.1)•(v:z7 (k+1))) (Real.cos (pi*t.1)) (last (k+1))=_;exact vL _ _
lemma yt (k:ℕ) (t:J0) (v:z3 k) (j:O (k+1)):((yF k (yk (t,v)):z3 (k+1)):z7 (k+2)) j.castSucc=Real.sin (pi*t.1)*(v:z7 (k+1)) j:=by change yn (Real.sin (pi*t.1)•(v:z7 (k+1))) (Real.cos (pi*t.1)) j.castSucc=_;rw[wM];rfl
def qb (k:ℕ):vx (z3 k) ≃ₜ z3 (k+1):=by
 have W:Bijective (yF k):=by
  constructor
  . intro P S h
    rcases Q9 P with ⟨⟨a,g⟩,rfl⟩;rcases Q9 S with ⟨⟨b,m⟩,rfl⟩;have w:Real.cos (pi*a.1)=Real.cos (pi*b.1):=(by have z:=QT (fun x:z3 (k+1)=>(x:z7 (k+2)) (last (k+1))) h;change((yF k (yk (a,g)):z3 (k+1)):z7 (k+2)) (last (k+1))=((yF k (yk (b,m)):z3 (k+1)):z7 (k+2)) (last (k+1)) at z;rwa[w1,w1] at z)
    have ht:a=b:=by
      have z:pi*a.1∈Set.Icc 0 pi:=
        ⟨Um Qv.le a.2.1,by nlinarith [Qv,a.2.2]⟩
      have R:pi*b.1∈Set.Icc 0 pi:=
        ⟨Um Qv.le b.2.1,by nlinarith [Qv,b.2.2]⟩
      have U:=Real.injOn_cos z R w;exact Q6 (mul_left_cancel₀ Qv.ne' U)
    subst ht
    by_cases p:a=0
    . exact Qa (QX (QW ⟨p,p⟩))
    . by_cases q:a=1
      . exact Qa (QX (QX ⟨q,q⟩))
      . have D:0 < Real.sin (pi*a.1):=by
         have H:0 < a.1:=UU a.2.1 (fun h=>p (Q6 h.symm));have h7:a.1<1:=UU a.2.2 (fun h=>q (Q6 h));exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Qv H) (by nlinarith [Qv])
        have hv:g=m:=(by apply Q6;ext j;have M:=QT (fun x:z3 (k+1)=>(x:z7 (k+2)) j.castSucc) h;change((yF k (yk (a,g)):z3 (k+1)):z7 (k+2)) j.castSucc=((yF k (yk (a,m)):z3 (k+1)):z7 (k+2)) j.castSucc at M;rw[yt,yt] at M;exact mul_left_cancel₀ D.ne' M);rw[hv]
  . intro x
    let y:J1:=(x:z7 (k+2)) (last (k+1));have h4:∑ j:O (k+1),((x:z7 (k+2)) j.castSucc)^2=1-y^2:=(by have E:=y0 x;rw[q8,U3] at E;linarith)
    have h9:y^2<=1:=by
      have V:0<=∑ j:O (k+1),((x:z7 (k+2)) j.castSucc)^2:=Yi fun _ _=>Un _
      linarith
    have n:|y|<=1:=by
      rw[abs_le];constructor <;> nlinarith
    have h0:-1<=y:=(abs_le.mp n).1;have Q:y<=1:=(abs_le.mp n).2
    let t:J0:=⟨Real.arccos y/pi,
      ⟨div_nonneg (Real.arccos_nonneg y) Qv.le,
       (div_le_one Qv).mpr (Real.arccos_le_pi y)⟩⟩
    have d:Real.cos (pi*t.1)=y:=by dsimp only[t];rw[mul_div_cancel₀ _ Qv.ne',Real.cos_arccos h0 Q]
    by_cases c:Real.sin (pi*t.1)=0
    . have h5:y^2=1:=by
        have:=Vy (pi*t.1);rw[c,d] at this;linarith
      refine ⟨yk (t,z9 k),Q6 ?_⟩;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
      . rw[w1];exact d
      . rw[yt,c,Ux];have r:∑ l:O (k+1),((x:z7 (k+2)) l.castSucc)^2=0:=(by linarith);have h3:((x:z7 (k+2)) j.castSucc)^2=0:=(YA fun _ _=>Un _).mp r j (Qd j);exact(sq_eq_zero_iff.mp h3).symm
    . let v:z7 (k+1):=WithLp.toLp 2 fun j=>(Real.sin (pi*t.1))⁻¹*(x:z7 (k+2)) j.castSucc
      have s:v∈sphere (0:z7 (k+1)) 1:=by
        rw[Qy,QA]
        have E:‖v‖^2=1:=by
         rw[q8];have u:∑ j:O (k+1),((x:z7 (k+2)) j.castSucc)^2=Real.sin (pi*t.1)^2:=(by have R:=Vy (pi*t.1);rw[d] at R;linarith)
         calc
          ∑ j:O (k+1),(v j)^2
            = ∑ j:O (k+1),(Real.sin (pi*t.1)^2)⁻¹*((x:z7 (k+2)) j.castSucc)^2:=by
             refine Qc rfl fun j _=>by dsimp[v];ring
          _ = (Real.sin (pi*t.1)^2)⁻¹*Real.sin (pi*t.1)^2:=by
             rw[<- Qe,u]
          _ = 1:=Ul (pow_ne_zero 2 c)
        have V:0<=‖v‖:=QC _;nlinarith
      refine ⟨yk (t,⟨v,s⟩),Q6 ?_⟩;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
      . rw[w1];exact d
      . rw[yt];dsimp[v];exact mul_inv_cancel_left₀ c _
 exact(yF k).continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (yF k) W)
lemma z0G (k:ℕ) (t:J0) (v:z3 k):((qb k (yk (t,v)):z3 (k+1)):z7 (k+2)) (last (k+1))=Real.cos (pi*t.1):=w1 k t v
lemma z0u (k:ℕ) (t:J0) (v:z3 k) (j:O (k+1)):((qb k (yk (t,v)):z3 (k+1)):z7 (k+2)) j.castSucc=Real.sin (pi*t.1)*(v:z7 (k+1)) j:=yt k t v j
lemma xV (k:ℕ) (q:vx (z3 k)):qb k q=yF k q:=rfl
lemma wt (k:ℕ) (v:z3 k):qb k (yk (0,v))=z9 (k+1):=by
 rw[xV];apply Q6;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 . rw[w1];change Real.cos (pi*(0:J1))=w9 (last (k+1)) (last (k+1));rw[wl];simp
 . rw[yt];change Real.sin (pi*(0:J1))*(v:z7 (k+1)) j=w9 (last (k+1)) j.castSucc;rw[wl];simp[Fin.castSucc_ne_last]
def qG:S2 ≃ₜ z3 2:=by
 let g:C(S2,vx (z3 1)):=kY ⟨fun p=>yk (p.1,qF p.2),
  yk.continuous.comp (Jj.prodMk (qF.continuous.comp Jk))⟩
  (fun b c=>Qa (QX (QW ⟨rfl,rfl⟩)))
  (fun b c=>Qa (QX (QX ⟨rfl,rfl⟩)))
 let a:C(vx (z3 1),S2):=xm ⟨fun p=>q6 (p.1,qF.symm p.2),
  q6.continuous.comp (Jj.prodMk (qF.symm.continuous.comp Jk))⟩
  (fun d f=>Qa (QX (QW ⟨rfl,rfl⟩)))
  (fun d f=>Qa (QX (QX ⟨rfl,rfl⟩)))
 let h:S2 ≃ₜ vx (z3 1):={
  toFun:=g
  invFun:=a
  left_inv:=fun q=>by
   rcases zV q with ⟨t,z,rfl⟩;change q6 (t,qF.symm (qF z))=q6 (t,z);rw[qF.symm_apply_apply]
  right_inv:=fun q=>by
   rcases Q9 q with ⟨⟨t,v⟩,rfl⟩;change yk (t,qF (qF.symm v))=yk (t,v);rw[qF.apply_symm_apply]
  continuous_toFun:=g.continuous
  continuous_invFun:=a.continuous }
 exact h.trans (qb 1)
lemma ql:qG q3=z9 2:=wt 1 (qF yz)
def yR (k:ℕ):C(zh k,z3 k):=⟨fun v=>⟨yn ((2*sqrt (1-‖(v:z7 k)‖^2))•(v:z7 k))
  (2*‖(v:z7 k)‖^2-1),by
  rw[Qy,QA];have a:0<=1-‖(v:z7 k)‖^2:=(by nlinarith [zN v,QC (v:z7 k)])
  have b:‖yn ((2*sqrt (1-‖(v:z7 k)‖^2))•(v:z7 k))
     (2*‖(v:z7 k)‖^2-1)‖^2=1:=by
    rw[xC,QB,Uo,Qu,sq_abs,Uo,Qr a];ring
  have c:0<=‖yn ((2*sqrt (1-‖(v:z7 k)‖^2))•(v:z7 k)) (2*‖(v:z7 k)‖^2-1)‖:=QC _
  nlinarith⟩,
 ((Jz 2 (fun _:O (k+1)=>J1)).comp (Jm fun i=>by
  refine Fin.lastCases ?_ (fun j=>?_) i
  . simp only[Fin.snoc_last];exact(Jh.mul ((Jo.comp Ji).pow 2)).sub Jh
  . simp only[Fin.snoc_castSucc]
    exact(Jh.mul (Jt.comp (Jh.sub ((Jo.comp Ji).pow 2)))).mul ((Jn j).comp ((JA 2 (fun _:O k=>J1)).comp Ji)))).subtype_mk _⟩
lemma wN (k:ℕ) (v:zh k):((yR k v:z3 k):z7 (k+1)) (last k)=2*‖(v:z7 k)‖^2-1:=vL _ _
lemma wa (k:ℕ) (v:zh k) (j:O k):((yR k v:z3 k):z7 (k+1)) j.castSucc=2*sqrt (1-‖(v:z7 k)‖^2)*(v:z7 k) j:=by change yn ((2*sqrt (1-‖(v:z7 k)‖^2))•(v:z7 k)) (2*‖(v:z7 k)‖^2-1) j.castSucc=_;rw[wM];rfl
lemma vA {k:ℕ}(v:zh k) (a:v∈ze k):yR k v=z9 k:=by
 have b:‖(v:z7 k)‖=1:=a;apply Q6;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 . rw[wN,b];change 2*(1:J1)^2-1=w9 (last k) (last k);rw[wl];norm_num
 . rw[wa,b];change 2*sqrt (1-(1:J1)^2)*(v:z7 k) j=w9 (last k) j.castSucc;rw[wl];simp[Fin.castSucc_ne_last]
def xL (k:ℕ):C(zE (ze k),z3 k):=qx (yR k) (fun x a y b=>(vA x a).trans (vA y b).symm)
def zf (k:ℕ) (a:1<=k):zE (ze k) ≃ₜ z3 k:=by
 have t:Bijective (xL k):=by
  constructor
  . intro E W h
    rcases Q9 E with ⟨b,rfl⟩;rcases Q9 W with ⟨c,rfl⟩;have Q:2*‖(b:z7 k)‖^2-1=2*‖(c:z7 k)‖^2-1:=(by have g:=QT (fun x:z3 k=>(x:z7 (k+1)) (last k)) h;change((yR k b:z3 k):z7 (k+1)) (last k)=((yR k c:z3 k):z7 (k+1)) (last k) at g;rwa[wN,wN] at g);have u:‖(b:z7 k)‖=‖(c:z7 k)‖:=(by nlinarith [QC (b:z7 k),QC (c:z7 k)])
    by_cases g:‖(b:z7 k)‖=1
    . exact zp g (u.symm.trans g)
    . have V:‖(b:z7 k)‖<1:=UU (zN b) g
      have w:0<2*sqrt (1-‖(b:z7 k)‖^2):=by have:0<1-‖(b:z7 k)‖^2:=(by nlinarith [QC (b:z7 k)]);positivity
      have P:b=c:=(by apply Q6;ext j;have z:=QT (fun x:z3 k=>(x:z7 (k+1)) j.castSucc) h;change((yR k b:z3 k):z7 (k+1)) j.castSucc=((yR k c:z3 k):z7 (k+1)) j.castSucc at z;rw[wa,wa,u] at z;exact mul_left_cancel₀ (u ▸ w.ne') z);rw[P]
  . intro x
    let y:J1:=(x:z7 (k+1)) (last k);have n:∑ j:O k,((x:z7 (k+1)) j.castSucc)^2=1-y^2:=(by have R:=y0 x;rw[q8,U3] at R;linarith)
    have h0:y^2<=1:=by
      have D:0<=∑ j:O k,((x:z7 (k+1)) j.castSucc)^2:=Yi fun _ _=>Un _
      linarith
    by_cases q:y=1
    . refine ⟨za (ze k) (vf a),?_⟩
      change yR k (vf a)=x;rw[vA _ (yZ a)];apply Q6;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
      . change w9 (last k) (last k)=y;rw[wl];simp[q]
      . have r:∑ l:O k,((x:z7 (k+1)) l.castSucc)^2=0:=by rw[n,q];norm_num
        have H:((x:z7 (k+1)) j.castSucc)^2=0:=(YA fun _ _=>Un _).mp r j (Qd j);change w9 (last k) j.castSucc=(x:z7 (k+1)) j.castSucc;rw[wl,sq_eq_zero_iff.mp H];simp[Fin.castSucc_ne_last]
    . have S:y<1:=UU (by nlinarith) q
      have m:0 < sqrt (2*(1-y)):=Qt.mpr (by linarith);let v:z7 k:=WithLp.toLp 2 fun j=>(sqrt (2*(1-y)))⁻¹*(x:z7 (k+1)) j.castSucc
      have p:‖v‖^2=(1+y)/2:=by
        rw[q8];have M:2*(1-y)≠0:=(by linarith)
        calc
         ∑ j:O k,(v j)^2
           = (2*(1-y))⁻¹*∑ j:O k,((x:z7 (k+1)) j.castSucc)^2:=by
            rw[Qe];refine Qc rfl fun j _=>?_
            dsimp[v];rw[Uo,Up,Qr (by linarith)]
         _ = (2*(1-y))⁻¹*(1-y^2):=by rw[n]
         _ = (1+y)/2:=by field_simp[M];ring
      have d:v∈closedBall (0:z7 k) 1:=(by rw[Qz,QA];have D:0<=‖v‖:=QC _;nlinarith);refine ⟨za (ze k) ⟨v,d⟩,Q6 ?_⟩;ext i;refine Fin.lastCases ?_ (fun j=>?_) i
      . change((yR k ⟨v,d⟩:z3 k):z7 (k+1)) (last k)=y;rw[wN];change 2*‖v‖^2-1=y;rw[p];ring
      . change((yR k ⟨v,d⟩:z3 k):z7 (k+1)) j.castSucc=(x:z7 (k+1)) j.castSucc
        rw[wa];change 2*sqrt (1-‖v‖^2)*v j=(x:z7 (k+1)) j.castSucc;have s:2*sqrt (1-‖v‖^2)=sqrt (2*(1-y)):=by rw[p];have g:1-(1+y)/2=(1-y)/2:=(by ring);rw[g];have U:(2:J1)=sqrt 4:=(by norm_num);rw[U,<- Real.sqrt_mul (by norm_num:(0:J1)<=4)];congr 1;ring
        rw[s];dsimp[v];exact mul_inv_cancel_left₀ m.ne' _
 exact(xL k).continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (xL k) t)
lemma vM {k:ℕ}(a:1<=k) (v:zh k):((zf k a (za (ze k) v):z3 k):z7 (k+1)) (last k)=2*‖(v:z7 k)‖^2-1:=wN k v
lemma jQ {k:ℕ}(a:1<=k) (v:zh k) (j:O k):((zf k a (za (ze k) v):z3 k):z7 (k+1)) j.castSucc=2*sqrt (1-‖(v:z7 k)‖^2)*(v:z7 k) j:=wa k v j
lemma qm {k:ℕ}(b:1<=k) (v:zh k) (a:v∈ze k):zf k b (za (ze k) v)=z9 k:=vA v a
def qN {a b:ℕ}(u:z7 a) (v:z7 b):z7 (a+b):=WithLp.toLp 2 (Fin.append (ofLp u) (ofLp v))
lemma wx {a b:ℕ}(u:z7 a) (v:z7 b):‖qN u v‖^2=‖u‖^2+‖v‖^2:=by rw[q8,q8,q8,Fin.sum_univ_add];simp[qN]
def yf (a b:ℕ) (p:zh a×zh b):z7 (a+b):=
 let r:=‖qN p.1.1 p.2.1‖
 if r=0 then 0 else (max ‖p.1.1‖ ‖p.2.1‖/r)•qN p.1.1 p.2.1
lemma vp (a b:ℕ) (p:zh a×zh b):‖yf a b p‖=max ‖p.1.1‖ ‖p.2.1‖:=by
 dsimp only[yf]
 by_cases c:‖qN p.1.1 p.2.1‖=0
 . rw[Ud c,QD];have d:=wx p.1.1 p.2.1;rw[c,UQ two_ne_zero] at d;have f:‖p.1.1‖=0:=(by nlinarith [QC p.1.1,QC p.2.1]);have g:‖p.2.1‖=0:=(by nlinarith [QC p.1.1,QC p.2.1]);rw[f,g,max_self]
 . rw[Ue c,QB,Qq (div_nonneg (le_max_of_le_left (QC _)) (QC _)),div_mul_cancel₀ _ c]
lemma kW (a b:ℕ):Continuous (yf a b):=by
 have c:Continuous (fun p:z7 a×z7 b=>qN p.1 p.2):=
   (Jz 2 (fun _:O (a+b)=>J1)).comp (Jm fun i=>by
    refine Fin.addCases ?_ ?_ i
    . intro v;simp only[Fin.append_left];exact(Jn v).comp ((JA 2 (fun _:O a=>J1)).comp Jj)
    . intro w;simp only[Fin.append_right]
      exact(Jn w).comp ((JA 2 (fun _:O b=>J1)).comp Jk))
 rw[continuous_iff_continuousAt];intro p
 by_cases f:‖qN p.1.1 p.2.1‖=0
 . rw[YB];intro j u
   refine ⟨j,u,fun q n=>?_⟩;have g:yf a b p=0:=(by dsimp only[yf];rw[Ud f]);have s:p.1.1=0:=by have h:=wx p.1.1 p.2.1;rw[f,UQ two_ne_zero] at h;exact V4.mp (by nlinarith [QC p.1.1,QC p.2.1])
   have t:p.2.1=0:=by have h:=wx p.1.1 p.2.1;rw[f,UQ two_ne_zero] at h;exact V4.mp (by nlinarith [QC p.1.1,QC p.2.1])
   rw[g,QA,vp];have r:‖q.1.1‖ < j:=(by have:=lt_of_le_of_lt (le_max_left (dist q.1 p.1) (dist q.2 p.2)) n;change dist q.1.1 p.1.1 < j at this;rwa[s,QA] at this);have k:‖q.2.1‖ < j:=(by have:=lt_of_le_of_lt (le_max_right (dist q.1 p.1) (dist q.2 p.2)) n;change dist q.2.1 p.2.1 < j at this;rwa[t,QA] at this);exact max_lt r k
 . have m:IsOpen {q:zh a×zh b | ‖qN q.1.1 q.2.1‖≠0}:=isOpen_ne.preimage (Jo.comp (c.comp ((Ji.comp Jj).prodMk (Ji.comp Jk))))
   have d:ContinuousAt (fun q:zh a×zh b=>
      (max ‖q.1.1‖ ‖q.2.1‖/‖qN q.1.1 q.2.1‖)•qN q.1.1 q.2.1) p:=by
    have r:Continuous (fun q:zh a×zh b=>max ‖q.1.1‖ ‖q.2.1‖):=(Jo.comp (Ji.comp Jj)).max
       (Jo.comp (Ji.comp Jk))
    have k:Continuous (fun q:zh a×zh b=>qN q.1.1 q.2.1):=c.comp ((Ji.comp Jj).prodMk (Ji.comp Jk));exact((r.continuousAt.div (Jo.comp k).continuousAt f).smul k.continuousAt)
   refine d.congr ?_
   filter_upwards [m.mem_nhds f] with q n
   dsimp only[yf];rw[Ue n]
def qt (a b:ℕ):C(zh a×zh b,zh (a+b)):=
 ⟨fun p=>⟨yf a b p,by
   rw[Qz,QA,vp]
   exact max_le (zN p.1) (zN p.2)⟩,
  (kW a b).subtype_mk _⟩
def zv (a b:ℕ):zh a×zh b ≃ₜ zh (a+b):=by
 let d (z:z7 (a+b)):z7 a:=WithLp.toLp 2 fun i=>z (Fin.castAdd b i)
 let g (z:z7 (a+b)):z7 b:=WithLp.toLp 2 fun j=>z (Fin.natAdd a j)
 have p:∀ z,qN (d z) (g z)=z:=fun z=>by
  ext i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp[qN,d,g]
 have H:Bijective (qt a b):=by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z=>
    let M:=max ‖d z.1‖ ‖g z.1‖
    if hM:M=0 then (⟨0,Metric.mem_closedBall_self zero_le_one⟩,⟨0,Metric.mem_closedBall_self zero_le_one⟩)
    else (⟨(‖z.1‖/M)•d z.1,by
         rw[Qz,QA,QB,Qq (div_nonneg (QC _) (le_max_of_le_left (QC _)))];have s:‖z.1‖<=1:=zN z;have m:0 < M:=UU (le_max_of_le_left (QC _)) (Ne.symm hM)
         calc
          ‖z.1‖/M*‖d z.1‖<=‖z.1‖/M*M:=
             mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (QC _) m.le)
          _ = ‖z.1‖:=div_mul_cancel₀ _ hM
          _<=1:=s⟩,
        ⟨(‖z.1‖/M)•g z.1,by
         rw[Qz,QA,QB,Qq (div_nonneg (QC _) (le_max_of_le_left (QC _)))];have s:‖z.1‖<=1:=zN z;have m:0 < M:=UU (le_max_of_le_left (QC _)) (Ne.symm hM)
         calc
          ‖z.1‖/M*‖g z.1‖<=‖z.1‖/M*M:=
             mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (QC _) m.le)
          _ = ‖z.1‖:=div_mul_cancel₀ _ hM
          _<=1:=s⟩),?_,?_⟩
  . intro ⟨u,v⟩
    dsimp only
    by_cases t:‖qN u.1 v.1‖=0
    . have w:=wx u.1 v.1;rw[t,UQ two_ne_zero] at w
      have x:u.1=0:=V4.mp (by nlinarith [QC u.1,QC v.1]);have y:v.1=0:=V4.mp (by nlinarith [QC u.1,QC v.1]);have S:(qt a b (u,v)).1=0:=(by change yf a b (u,v)=0;dsimp[yf];rw[Ud t]);simp only[S];have U:max ‖d (0:z7 (a+b))‖ ‖g (0:z7 (a+b))‖=0:=by have E:d (0:z7 (a+b))=0:=(by ext i;rfl);have Q:g (0:z7 (a+b))=0:=(by ext j;rfl);rw[E,Q,QD,QD,max_self]
      rw[Uf U];exact QV (Q6 x.symm) (Q6 y.symm)
    . have m:0 < max ‖u.1‖ ‖v.1‖:=by
       by_contra hle;push Not at hle
       have x:‖u.1‖=0:=Uh (le_trans (le_max_left _ _) hle) (QC _);have y:‖v.1‖=0:=Uh (le_trans (le_max_right _ _) hle) (QC _);have w:=wx u.1 v.1;rw[x,y] at w;apply t;nlinarith [QC (qN u.1 v.1)]
      let c:J1:=max ‖u.1‖ ‖v.1‖/‖qN u.1 v.1‖;have k:0 < c:=div_pos m (UU (QC _) (Ne.symm t));have r:(qt a b (u,v)).1=c•qN u.1 v.1:=(by change yf a b (u,v)=_;dsimp[yf];rw[Ue t]);have V:d (qt a b (u,v)).1=c•u.1:=(by rw[r];ext i;simp[d,qN]);have hR:g (qt a b (u,v)).1=c•v.1:=(by rw[r];ext j;simp[g,qN]);have D:max ‖d (qt a b (u,v)).1‖ ‖g (qt a b (u,v)).1‖=c*max ‖u.1‖ ‖v.1‖:=(by rw[V,hR,QB,QB,Qq k.le,mul_max_of_nonneg _ _ k.le]);have R:max ‖d (qt a b (u,v)).1‖ ‖g (qt a b (u,v)).1‖≠0:=(by rw[D];exact Va k.ne' m.ne');rw[Ug R];have h4:‖(qt a b (u,v)).1‖=max ‖u.1‖ ‖v.1‖:=vp a b (u,v);have n:‖(qt a b (u,v)).1‖/max ‖d (qt a b (u,v)).1‖ ‖g (qt a b (u,v)).1‖*c=1:=(by rw[h4,D];field_simp[k.ne',m.ne'])
      exact QV
       (Q6 (by
        change(‖(qt a b (u,v)).1‖/max ‖d (qt a b (u,v)).1‖ ‖g (qt a b (u,v)).1‖)•d (qt a b (u,v)).1=u.1
        conv_lhs=>rhs;rw[V]
        rw[QF,n,QG]))
       (Q6 (by
        change(‖(qt a b (u,v)).1‖/max ‖d (qt a b (u,v)).1‖ ‖g (qt a b (u,v)).1‖)•g (qt a b (u,v)).1=v.1
        conv_lhs=>rhs;rw[hR]
        rw[QF,n,QG]))
  . intro z
    dsimp only;let M:=max ‖d z.1‖ ‖g z.1‖
    by_cases hM:M=0
    . rw[Uf hM]
      have h5:d z.1=0:=V4.mp (Uh (le_trans (le_max_left _ _) hM.le) (QC _));have h6:g z.1=0:=V4.mp (Uh (le_trans (le_max_right _ _) hM.le) (QC _))
      have W:z.1=0:=by
       rw[<- p z.1,h5,h6];ext i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp[qN]
      apply Q6;change yf a b _ = z.1;rw[W];dsimp only[yf]
      have h0:qN (0:z7 a) (0:z7 b)=0:=by
       ext i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp[qN]
      rw[h0,QD,Ud rfl]
    . rw[Ug hM]
      have m:0 < M:=UU (le_max_of_le_left (QC _)) (Ne.symm hM);have q:‖z.1‖≠0:=fun h=>by have W:=V4.mp h;apply hM;dsimp only[M];rw[W];have E:d (0:z7 (a+b))=0:=(by ext i;rfl);have Q:g (0:z7 (a+b))=0:=(by ext j;rfl);rw[E,Q,QD,QD,max_self]
      let c:J1:=‖z.1‖/M;have k:0 < c:=div_pos (UU (QC _) (Ne.symm q)) m
      have P:qN (c•d z.1) (c•g z.1)=c•z.1:=by
       ext i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp[qN,d,g]
      apply Q6;change yf a b _ = z.1;dsimp only[yf];rw[P,QB,Qq k.le,Ue (Va k.ne' q),QB,QB,Qq k.le,<- mul_max_of_nonneg _ _ k.le,QF];have E:c*M/(c*‖z.1‖)*c=1:=(by dsimp only[c];field_simp[k.ne',hM,q]);rw[E,QG]
 exact(qt a b).continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (qt a b) H)
lemma ja (a b:ℕ) (p:zh a×zh b):‖(zv a b p:z7 (a+b))‖=max ‖(p.1:z7 a)‖ ‖(p.2:z7 b)‖:=vp a b p
def vy (a b:ℕ) (d:1<=a) (c:1<=b):{ h:qe (z9 a) (z9 b) ≃ₜ z3 (a+b) // h (zo (z9 a) (z9 b))=z9 (a+b)/\∀(u:zh a) (v:zh b),h (zm (z9 a) (z9 b) (zf a d (za (ze a) u),zf b c (za (ze b) v)))=zf (a+b) (by omega) (za (ze (a+b)) (zv a b (u,v))) }:=by
 have t:1<=a+b:=by omega
 let qA:C(zh a,z3 a):=(qs (zf a d)).comp (za (ze a));let qB:C(zh b,z3 b):=(qs (zf b c)).comp (za (ze b));let j:C(zh a×zh b,z3 a×z3 b):=qA.prodMap qB;have S:Surjective qA:=fun x=>by rcases(zf a d).surjective x with ⟨q,hq⟩;rcases Q9 q with ⟨u,rfl⟩;exact ⟨u,hq⟩
 have U:Surjective qB:=fun y=>by rcases(zf b c).surjective y with ⟨q,hq⟩;rcases Q9 q with ⟨v,rfl⟩;exact ⟨v,hq⟩
 have g:Surjective j:=fun⟨x,y⟩=>by rcases S x with ⟨u,V⟩;rcases U y with ⟨v,hv⟩;exact ⟨(u,v),QV V hv⟩
 have Q:Topology.IsQuotientMap j:=j.continuous.isClosedMap.isQuotientMap j.continuous g
 have r:∀ u:zh a,qA u=z9 a ↔ u∈ze a:=fun u=>by
  constructor
  . intro h
    have P:za (ze a) u=za (ze a) (vf d):=(zf a d).injective (h.trans (qm d _ (yZ d)).symm);rcases(zx (ze a)).mp P with rfl | ⟨V,_⟩
    . exact yZ d
    . exact V
  . intro V;exact qm d u V
 have s:∀ v:zh b,qB v=z9 b ↔ v∈ze b:=fun v=>by
  constructor
  . intro h
    have P:za (ze b) v=za (ze b) (vf c):=(zf b c).injective (h.trans (qm c _ (yZ c)).symm);rcases(zx (ze b)).mp P with rfl | ⟨hD,_⟩
    . exact yZ c
    . exact hD
  . intro hv;exact qm c v hv
 let E:C(zh a×zh b,z3 (a+b)):=((qs (zf (a+b) t)).comp (za (ze (a+b)))).comp
    (qs (zv a b))
 have H:∀ p:zh a×zh b,
    p.1∈ze a\/p.2∈ze b ↔ zv a b p∈ze (a+b):=fun p=>by
  change ‖p.1.1‖=1\/‖p.2.1‖=1 ↔ ‖(zv a b p:z7 (a+b))‖=1;rw[ja];have h1:=zN p.1;have h2:=zN p.2;constructor
  . rintro (V | hv)
    . exact Uh (max_le h1 h2) (V ▸ le_max_left _ _)
    . exact Uh (max_le h1 h2) (hv ▸ le_max_right _ _)
  . intro hm
    rcases max_choice ‖p.1.1‖ ‖p.2.1‖ with h | h
    . left;linarith
    . right;linarith
 have k:∀ p:zh a×zh b,E p=z9 (a+b) ↔ p.1∈ze a\/p.2∈ze b:=fun p=>by
  rw[H p];constructor
  . intro h
    have P:za (ze (a+b)) (zv a b p)=za (ze (a+b)) (vf t):=(zf (a+b) t).injective (h.trans (qm t _ (yZ t)).symm);rcases(zx (ze (a+b))).mp P with he | ⟨hm,_⟩
    . rw[he];exact yZ t
    . exact hm
  . intro hm;exact qm t _ hm
 let D:z3 a×z3 b->z3 (a+b):=fun xy=>E (g xy).choose
 have i:∀ p,D (j p)=E p:=fun p=>by
  dsimp only[D];set p':=(g (j p)).choose;have h3:j p'=j p:=(g (j p)).choose_spec;have h1:zf a d (za (ze a) p'.1)=zf a d (za (ze a) p.1):=QT Prod.fst h3;have h2:zf b c (za (ze b) p'.2)=zf b c (za (ze b) p.2):=QT Prod.snd h3;have hA:=(zx (ze a)).mp ((zf a d).injective h1);have hB:=(zx (ze b)).mp ((zf b c).injective h2);rcases hA with hE | ⟨hr,h6⟩
  . rcases hB with hF | ⟨ht,h7⟩
    . rw[QV hE hF]
    . rw[(k p').mpr (QX ht),(k p).mpr (QX h7)]
  . rw[(k p').mpr (QW hr),(k p).mpr (QW h6)]
 let m:C(z3 a×z3 b,z3 (a+b)):=
  ⟨D,Q.continuous_iff.mpr (by convert E.continuous using 1;funext p;exact i p)⟩
 have n:∀ xy∈qn (z9 a) (z9 b),m xy=z9 (a+b):=fun xy hC=>by
  rcases g xy with ⟨p,rfl⟩;change D (j p)=z9 (a+b);rw[i,k];rcases hC with hx | hy
  . left;exact(r p.1).mp hx
  . right;exact(s p.2).mp hy
 let M:C(qe (z9 a) (z9 b),z3 (a+b)):=qx m (fun x hx y hy=>(n x hx).trans (n y hy).symm)
 have hk:Bijective M:=by
  constructor
  . intro hl hn hs
    rcases Q9 hl with ⟨hg,rfl⟩;rcases Q9 hn with ⟨hh,rfl⟩;rcases g hg with ⟨W,rfl⟩;rcases g hh with ⟨R,rfl⟩;have hc:E W=E R:=(by have:m (j W)=m (j R):=hs;simpa[m,i] using this);have hd:za (ze (a+b)) (zv a b W)=za (ze (a+b)) (zv a b R):=(zf (a+b) t).injective hc;rcases(zx (ze (a+b))).mp hd with he | ⟨h6,h7⟩
    . rw[(zv a b).injective he]
    . refine zp ?_ ?_
      . rcases(H W).mpr h6 with h | h
        . exact QW ((r W.1).mpr h)
        . exact QX ((s W.2).mpr h)
      . rcases(H R).mpr h7 with h | h
        . exact QW ((r R.1).mpr h)
        . exact QX ((s R.2).mpr h)
  . intro z;rcases(zf (a+b) t).surjective z with ⟨qw,hG⟩;rcases Q9 qw with ⟨w,rfl⟩;let p:=(zv a b).symm w;refine ⟨zm (z9 a) (z9 b) (j p),?_⟩;change m (j p)=z;rw[show m (j p)=E p from i p];change zf (a+b) t (za (ze (a+b)) (zv a b p))=z;dsimp only[p];rw[(zv a b).apply_symm_apply];exact hG
 refine ⟨M.continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective M hk),
  n (z9 a,z9 b) (QW rfl),fun u v=>i (u,v)⟩
def yg (a b:ℕ) (d:1<=a) (c:1<=b):qe (z9 a) (z9 b) ≃ₜ z3 (a+b):=(vy a b d c).1
lemma w2 (a b:ℕ) (d:1<=a) (c:1<=b):yg a b d c (zo (z9 a) (z9 b))=z9 (a+b):=(vy a b d c).2.1
lemma xM (a b:ℕ) (d:1<=a) (c:1<=b) (u:zh a) (v:zh b):yg a b d c (zm (z9 a) (z9 b) (zf a d (za (ze a) u),zf b c (za (ze b) v)))=zf (a+b) (by omega) (za (ze (a+b)) (zv a b (u,v))):=
 (vy a b d c).2.2 u v
def ko {X Y Z:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y][J5 Z][J6 Z][J7 Z](c:X) (a:Y) (b:Z):{ h:qe (zo c a) b ≃ₜ qe c (zo a b) // ∀ x y z,h (zm (zo c a) b (zm c a (x,y),z))=zm c (zo a b) (x,zm a b (y,z)) }:=by
 let n:C((X×Y)×Z,qe (zo c a) b):=(zm (zo c a) b).comp ((zm c a).prodMap (Jd Z))
 let t:C((X×Y)×Z,qe c (zo a b)):=(zm c (zo a b)).comp
    (((Jd X).prodMap (zm a b)).comp ⟨fun p=>(p.1.1,(p.1.2,p.2)),
        (Jj.comp Jj).prodMk ((Jk.comp Jj).prodMk Jk)⟩)
 have d:Surjective n:=fun s=>by rcases Q9 s with ⟨⟨s1,z⟩,rfl⟩;rcases Q9 s1 with ⟨⟨x,y⟩,rfl⟩;exact ⟨((x,y),z),rfl⟩
 have v:Surjective t:=fun s=>by rcases Q9 s with ⟨⟨x,s2⟩,rfl⟩;rcases Q9 s2 with ⟨⟨y,z⟩,rfl⟩;exact ⟨((x,y),z),rfl⟩
 have k:∀ p:(X×Y)×Z,n p=zo (zo c a) b ↔ p.1.1=c\/p.1.2=a\/p.2=b:=fun⟨⟨x,y⟩,z⟩=>by
  constructor
  . intro h
    rcases(zx (qn (zo c a) b)).mp h with i | ⟨i,_⟩
    . exact QX (QX (QT Prod.snd i))
    . rcases i with q | r
      . rcases(zx (qn c a)).mp q with g | ⟨g,_⟩
        . exact QW (QT Prod.fst g)
        . rcases g with g | g;exact QW g;exact QX (QW g)
      . exact QX (QX r)
  . rintro (q | E | r)
    . dsimp only at q;rw[q];change zm (zo c a) b (zm c a (c,y),z)=_;rw[qK];exact qK _ _ _
    . dsimp only at E;rw[E];change zm (zo c a) b (zm c a (x,a),z)=_;rw[qP];exact qK _ _ _
    . dsimp only at r;rw[r];exact qP _ _ _
 have m:∀ p:(X×Y)×Z,t p=zo c (zo a b) ↔ p.1.1=c\/p.1.2=a\/p.2=b:=fun⟨⟨x,y⟩,z⟩=>by
  constructor
  . intro h
    rcases(zx (qn c (zo a b))).mp h with i | ⟨i,_⟩
    . exact QW (QT Prod.fst i)
    . rcases i with q | W
      . exact QW q
      . rcases(zx (qn a b)).mp W with g | ⟨g,_⟩
        . exact QX (QW (QT Prod.fst g))
        . rcases g with g | g;exact QX (QW g);exact QX (QX g)
  . rintro (q | E | r)
    . dsimp only at q;rw[q];exact qK _ _ _
    . dsimp only at E;rw[E];change zm c (zo a b) (x,zm a b (a,z))=_;rw[qK];exact qP _ _ _
    . dsimp only at r;rw[r];change zm c (zo a b) (x,zm a b (y,b))=_;rw[qP];exact qP _ _ _
 have u:∀ p₁ p₂:(X×Y)×Z,n p₁=n p₂ ↔ t p₁=t p₂:=fun p₁ p₂=>by
  have hL:n p₁=n p₂ ↔ p₁=p₂\/((p₁.1.1=c\/p₁.1.2=a\/p₁.2=b)/\(p₂.1.1=c\/p₂.1.2=a\/p₂.2=b)):=by
    constructor
    . intro h
      rcases(zx (qn (zo c a) b)).mp h with i | ⟨i,g⟩
      . have H:=QT Prod.fst i;have r:=QT Prod.snd i
        rcases(zx (qn c a)).mp H with h0 | ⟨P,S⟩
        . exact QW (QV h0 r)
        . exact QX ⟨by rcases P with h | h;exact QW h;exact QX (QW h),
           by rcases S with h | h;exact QW h;exact QX (QW h)⟩
      . exact QX ⟨(k p₁).mp (zp i (QW rfl)),
          (k p₂).mp (zp g (QW rfl))⟩
    . rintro (rfl | ⟨i,g⟩)
      . rfl
      . rw[(k p₁).mpr i,(k p₂).mpr g]
  have hR:t p₁=t p₂ ↔ p₁=p₂\/((p₁.1.1=c\/p₁.1.2=a\/p₁.2=b)/\(p₂.1.1=c\/p₂.1.2=a\/p₂.2=b)):=by
    constructor
    . intro h
      rcases(zx (qn c (zo a b))).mp h with i | ⟨i,g⟩
      . have q:=QT Prod.fst i;have H:=QT Prod.snd i
        rcases(zx (qn a b)).mp H with W | ⟨U,V⟩
        . have E:p₁.1.2=p₂.1.2:=QT (Prod.fst:Y×Z->Y) W;have r:p₁.2=p₂.2:=QT (Prod.snd:Y×Z->Z) W;exact QW (QV (QV q E) r)
        . exact QX ⟨QX (by rcases U with h | h;exact QW h;exact QX h),
           QX (by rcases V with h | h;exact QW h;exact QX h)⟩
      . exact QX ⟨(m p₁).mp (zp i (QW rfl)),
          (m p₂).mp (zp g (QW rfl))⟩
    . rintro (rfl | ⟨i,g⟩)
      . rfl
      . rw[(m p₁).mpr i,(m p₂).mpr g]
  rw[hL,hR]
 have w:Topology.IsQuotientMap n:=n.continuous.isClosedMap.isQuotientMap n.continuous d;let f:qe (zo c a) b->qe c (zo a b):=fun s=>t (d s).choose
 have j:∀ p,f (n p)=t p:=fun p=>(u _ p).mp (d (n p)).choose_spec
 have R:Continuous f:=
  w.continuous_iff.mpr (by convert t.continuous using 1;funext p;exact j p)
 have D:Bijective f:=by
  constructor
  . intro M Q h;rcases d M with ⟨p₁,rfl⟩;rcases d Q with ⟨p₂,rfl⟩;rw[j,j] at h;exact(u p₁ p₂).mpr h
  . intro s;rcases v s with ⟨p,rfl⟩;exact ⟨n p,j p⟩
 refine ⟨R.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f D),fun x y z=>?_⟩;exact j ((x,y),z)
def wC {X Y Z:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y][J5 Z][J6 Z][J7 Z](b:X) (c:Y) (a:Z):qe (zo b c) a ≃ₜ qe b (zo c a):=(ko b c a).1
lemma xn {X Y Z:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y][J5 Z][J6 Z][J7 Z](c:X) (a:Y) (b:Z) (x:X) (y:Y) (z:Z):wC c a b (zm (zo c a) b (zm c a (x,y),z))=zm c (zo a b) (x,zm a b (y,z)):=(ko c a b).2 x y z
lemma xD {X Y Z:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y][J5 Z][J6 Z][J7 Z](b:X) (c:Y) (a:Z):wC b c a (zo (zo b c) a)=zo b (zo c a):=xn b c a b c a
def y3 {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y] {a:X} {b:Y}(h:X ≃ₜ Y) (c:h a=b) :
  K.N Y b ≃+ K.N X a where
 toFun:=K.k5 (qs h) c
 invFun:=K.k5 (qs h.symm) (show h.symm b=a by rw[<- c,h.symm_apply_apply])
 left_inv u:=by
  apply Q6;change K.l (qs h.symm) (K.l (qs h) u.1)=u.1;rw[<- Q7,<- K.o];have d:(qs h).comp (qs h.symm)=Jd Y:=(by ext y;exact h.apply_symm_apply y);rw[d,K.kf,Q8]
 right_inv u:=by
  apply Q6;change K.l (qs h) (K.l (qs h.symm) u.1)=u.1;rw[<- Q7,<- K.o];have d:(qs h.symm).comp (qs h)=Jd X:=(by ext x;exact h.symm_apply_apply x);rw[d,K.kf,Q8]
 map_add':=QM (K.k5 (qs h) c)
lemma x6 {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y] {b:X} {a:Y}(h:X ≃ₜ Y) (c:h b=a) (u:K.N Y a):y3 h c u=K.k5 (qs h) c u:=rfl
lemma yS {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y] {a:X} {b:Y}(h:X ≃ₜ Y) (c:h a=b) (u:K.N X a):(y3 h c).symm u=K.k5 (qs h.symm) (show h.symm b=a by rw[<- c,h.symm_apply_apply]) u:=rfl
def jC {X Y Z:Type}[J5 X][J5 Y][J5 Z](b:X) {c:Y} {a:Z}(h:Y ≃ₜ Z) (d:h c=a) :
  qe b c ≃ₜ qe b a where
 toFun:=ww (Jd X) rfl (qs h) d
 invFun:=ww (Jd X) rfl (qs h.symm) (show h.symm a=c by rw[<- d,h.symm_apply_apply])
 left_inv s:=by
  rcases Q9 s with ⟨⟨x,y⟩,rfl⟩;change zm b c (x,h.symm (h y))=zm b c (x,y);rw[h.symm_apply_apply]
 right_inv s:=by
  rcases Q9 s with ⟨⟨x,z⟩,rfl⟩;change zm b a (x,h (h.symm z))=zm b a (x,z);rw[h.apply_symm_apply]
 continuous_toFun:=(ww (Jd X) rfl (qs h) d).continuous
 continuous_invFun:=(ww (Jd X) rfl (qs h.symm) (show h.symm a=c by rw[<- d,h.symm_apply_apply])).continuous
lemma j5 {X Y Z:Type}[J5 X][J5 Y][J5 Z](a:X) {c:Y} {b:Z}(h:Y ≃ₜ Z) (d:h c=b):jC a h d (zo a c)=zo a b:=jd (Jd X) rfl (qs h) d
def yq:K.N (z3 2) (z9 2):=(y3 qG ql).symm b1
lemma kp:yx (z9 2) yq=(2:ℤ)•yq:=by dsimp only[yq,yS];rw[vR,z0E,QR]
lemma kq:yG (z9 2) yq=(3:ℤ)•yq:=by dsimp only[yq,yS];rw[vS,z0F,QR]
def wb {X:Type}[J5 X][J6 X][J7 X](a:X):K.N X a ≃+ K.N (qe a (z9 2)) (zo a (z9 2)):=(z0d a).trans (y3 (jC a qG ql) (j5 a qG ql)).symm
lemma w3 {X:Type}[J5 X][J6 X][J7 X](a:X) (u:K.N X a):wb a u=zq u yq:=by
 apply(y3 (jC a qG ql) (j5 a qG ql)).injective;dsimp only[wb,AddEquiv.trans_apply];rw[U9,kZ]
 have b:=wI (Jd X) (rfl:Jd X a=a)
  (qs qG) ql u yq
 change zq u b1=K.k5 (ww (Jd X) rfl (qs qG) ql) (jd (Jd X) rfl (qs qG) ql) (zq u yq);rw[b]
 have c:K.k5 (Jd X) rfl u=u:=
  Q6 (by change K.l (Jd X) u.1=u.1;rw[K.kf];rfl)
 have d:K.k5 (qs qG) ql yq=b1:=(y3 qG ql).apply_symm_apply b1;rw[c,d]
lemma map_const_eq_rankAt' {X Y:Type}[J5 X][J5 Y](a:Y) (u:K Y):K.l (const X a) u=(K.k1 a u:K X):=by
 have b:const X a=(const Unit a).comp (const X ()):=by ext x;rfl
 rw[b,K.o,Q7];have c:K.l (const Unit a) u=(K.k1 a u:K Unit):=(by apply K.k4.injective;rw[K.kg];rfl);rw[c,UX]
def z0e:ℤ →+ K.N S2 q3 where
 toFun k:=k•b1
 map_zero':=zero_zsmul b1
 map_add' a b:=add_zsmul b1 a b
lemma kv:Bijective z0e:=by
 constructor
 . intro a b j
   have g:(a-b)•b1=0:=by rw[sub_zsmul];exact Uq.mpr j
   have c:K.l (fst:C(Unit×S2,Unit)) (0:K Unit)+K.l (fst:C(Unit×S2,Unit)) ((a-b:ℤ):K Unit) *
     K.l (snd:C(Unit×S2,S2)) b1.1=0:=by
    rw[QP,Uv,UX,<- zsmul_eq_mul,<- QR];change K.l snd ((a-b)•b1).1=0;rw[g];exact QP _
   have m:=(k5 (X:=Unit) 0 ((a-b:ℤ):K Unit) c).2;have i:=QT K.k4 m;rw[K.kg,QP] at i;exact Uq.mp i
 . intro w
   rcases kA (K.l (snd:C(Unit×S2,S2)) w.1) with ⟨a,b,f⟩
   have n:a=0:=by
    let h:C(Unit,Unit×S2):=const Unit ((),q3);have d:=QT (K.l h) f;rw[<- Q7,<- K.o,QM,QO,<- Q7,<- K.o,<- Q7,<- K.o,<- Q7,<- K.o] at d;have p:(snd:C(Unit×S2,S2)).comp h=const Unit q3:=(by ext;rfl);have q:(fst:C(Unit×S2,Unit)).comp h=Jd Unit:=(by ext)
    rw[p,q,K.kf,Q8,map_const_eq_rankAt',map_const_eq_rankAt',
     show K.k1 q3 w.1=0 from w.2,show K.k1 q3 b1.1=0 from b1.2] at d
    simp only[VX,Uw,Uu] at d;exact d.symm
   rw[n,QP,Uv] at f;let k:ℤ:=K.k4 b;have r:b=(k:K Unit):=(by apply K.k4.injective;rw[K.kg]);rw[r,UX] at f;have c:=QT (K.l vn) f;rw[<- Q7,<- K.o,QO,UX,<- Q7,<- K.o] at c;have s:(snd:C(Unit×S2,S2)).comp vn=Jd S2:=(by ext;rfl);rw[s,K.kf,Q8,<- zsmul_eq_mul] at c;exact ⟨k,Q6 c.symm⟩
def z0j:ℤ ≃+ K.N S2 q3:=AddEquiv.ofBijective z0e kv
def vg:ℤ ≃+ K.N (z3 2) (z9 2):=z0j.trans (y3 qG ql).symm
lemma xb:vg 1=yq:=by dsimp only[vg,yq,AddEquiv.trans_apply];congr 1;exact one_zsmul b1
def wW (k:ℕ) (a:1<=k):K.N (z3 k) (z9 k) ≃+ K.N (z3 (k+2)) (z9 (k+2)):=(wb (z9 k)).trans
 (y3 (yg k 2 a (by omega)) (w2 k 2 a (by omega))).symm
lemma xo {X:Type}[J5 X][J6 X][J7 X] {a b:X}(h:∀ u:K.N X a,u=0) (v:K.N X b):v=0:=by let r:ℤ:=K.k1 a v.1;have d:v.1-(r:K X)∈K.N X a:=(by rw[K.k0,QN,K.kr,UC]);have g:v.1-(r:K X)=0:=QT Subtype.val (h ⟨v.1-(r:K X),d⟩);have c:v.1=(r:K X):=Uq.mp g;have f:r=0:=(by have:=K.k0.mp v.2;rw[c,K.kr] at this;exact this);apply Q6;rw[c,f,VX];rfl
lemma wU:∀ m:ℕ,∀ u:K.N (z3 (2*m+1)) (z9 (2*m+1)),u=0
 | 0=>fun u=>by
   have hS1':∀ v:K.N (z3 1) (qF yz),v=0:=fun v=>by apply(y3 qF rfl).injective;rw[QP];exact z00 _
   exact xo hS1' u
 | m+1=>fun u=>by have a:2*(m+1)+1=(2*m+1)+2:=(by omega);apply(wW (2*m+1) (by omega)).symm.injective;rw[QP];exact wU m _
def zC:(n:ℕ)->K.N (z3 (2*(n+1))) (z9 (2*(n+1)))
 | 0=>yq
 | n+1=>wW (2*(n+1)) (by omega) (zC n)
def qQ:(n:ℕ)->ℤ ≃+ K.N (z3 (2*(n+1))) (z9 (2*(n+1)))
 | 0=>vg
 | n+1=>(qQ n).trans (wW (2*(n+1)) (by omega))
lemma yU:∀ n:ℕ,qQ n 1=zC n
 | 0=>xb
 | n+1=>by dsimp only[qQ,zC,AddEquiv.trans_apply];rw[yU n]
lemma yl (n:ℕ) (k:ℤ):qQ n k=k•zC n:=by rw[<- yU n,<- QR];congr 1;simp
lemma j6:∀ n:ℕ,yx (z9 (2*(n+1))) (zC n)=((2:ℤ)^(n+1))•zC n
 | 0=>by simpa only [zC,Uv,pow_one] using kp
 | n+1=>by dsimp only[zC,wW,AddEquiv.trans_apply];rw[w3,yS,vR,kO,j6 n,kp,jG,vj,QR,QR,QF,<- Vb]
lemma j7:∀ n:ℕ,yG (z9 (2*(n+1))) (zC n)=((3:ℤ)^(n+1))•zC n
 | 0=>by simpa only [zC,Uv,pow_one] using kq
 | n+1=>by dsimp only[zC,wW,AddEquiv.trans_apply];rw[w3,yS,vS,kP,j7 n,kq,jG,vj,QR,QR,QF,<- Vb]
lemma j3 {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y](c:X) (d:Y):Injective (K.l (zm c d)):=by
 intro a b i;have f:K.l (zm c d) (a-b)=0:=(by rw[QN,i,UC]);have j:K.k1 (zo c d) (a-b)=0:=(by have h:=QT (K.k1 (c,d)) f;rw[K.kd,QP] at h;exact h)
 have g:K.k5 (zm c d) rfl (⟨a-b,j⟩:K.N (qe c d) (zo c d))=
   K.k5 (zm c d) rfl 0:=by
  apply Q6;change K.l (zm c d) (a-b)=K.l (zm c d) 0;rw[f,QP]
 exact Uq.mp (QT Subtype.val (qg c d g))
lemma jr {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y](c:X) (d:Y):Injective (K.l ((zm c d).prodMap (Jd S2))):=by
 intro f g m;let q:=(zm c d).prodMap (Jd S2);have i:K.l q (f-g)=0:=(by rw[QN,m,UC]);rcases kA (f-g) with ⟨a,b,h⟩;rw[h,QM,QO,<- Q7,<- K.o,<- Q7,<- K.o,<- Q7,<- K.o] at i
 have j:(fst:C(qe c d×S2,qe c d)).comp q=
  (zm c d).comp (fst:C((X×Y)×S2,X×Y)):=by ext;rfl
 have k:(snd:C(qe c d×S2,S2)).comp q=
  (snd:C((X×Y)×S2,S2)):=by ext;rfl
 rw[j,k] at i;simp only[K.o,Q7] at i;rcases k5 (K.l (zm c d) a) (K.l (zm c d) b) i with ⟨n,p⟩;have r:a=0:=j3 c d (by rw[n,QP]);have s:b=0:=j3 c d (by rw[p,QP]);rw[r,s,QP,Ux,Uu] at h;exact Uq.mp h
lemma jh {X Y:Type}[J5 X][J6 X][J7 X][J5 Y][J6 Y][J7 Y](d:X) (c:Y) (u:K.N X d) (v:K.N Y c):K.k5 (qs (wC d c (z9 2))) (xD d c (z9 2)) (zq u (zq v yq))=zq (zq u v) yq:=by
 apply qg (zo d c) (z9 2);apply Q6;let n:=qG;have j:Injective (K.l ((Jd (qe d c)).prodMap (qs n))):=by let m:qe d c×S2 ≃ₜ qe d c×z3 2:=Homeomorph.prodCongr (Homeomorph.refl _) n;intro a b H;have:=QT (K.l (qs m.symm)) H;rw[<- Q7,<- K.o,<- Q7,<- K.o] at this;have M:((Jd (qe d c)).prodMap (qs n)).comp (qs m.symm)=Jd _:=(by apply Q1;intro ⟨s,z⟩;exact QV rfl (n.apply_symm_apply z));rw[M,K.kf,Q8,Q8] at this;exact this
 apply j;apply jr d c;let k:C((X×Y)×S2,X):=ContinuousMap.fst.comp fst;let f:C((X×Y)×S2,Y):=ContinuousMap.snd.comp fst;let g:C((X×Y)×S2,z3 2):=(qs n).comp snd;let h:C((X×Y)×S2,qe d c×S2):=(zm d c).prodMap (Jd S2);let i:C(qe d c×S2,qe d c×z3 2):=(Jd (qe d c)).prodMap (qs n);change K.l h (K.l i (K.l (zm (zo d c) (z9 2)) (K.l (qs (wC d c (z9 2))) (zq u (zq v yq)).1)))=K.l h (K.l i (K.l (zm (zo d c) (z9 2)) (zq (zq u v) yq).1))
 have t:K.l h (K.l i (K.l (zm (zo d c) (z9 2)) (zq (zq u v) yq).1))=
   (K.l k u.1*K.l f v.1)*K.l g yq.1:=by
  rw[zO,QO,QO]
  have w:K.l h (K.l i (K.l fst (zq u v).1))=
    K.l ((ContinuousMap.fst.comp i).comp h) (zq u v).1:=by
   simp only[K.o,Q7]
  have E:K.l h (K.l i (K.l snd yq.1))=
    K.l ((ContinuousMap.snd.comp i).comp h) yq.1:=by
   simp only[K.o,Q7]
  have R:(ContinuousMap.fst.comp i).comp h=(zm d c).comp fst:=(by ext;rfl);have D:(ContinuousMap.snd.comp i).comp h=g:=(by ext;rfl);rw[w,E,R,D,K.o,Q7,zO,QO];simp only[k,f,K.o,Q7]
 have p:((qs (wC d c (z9 2))).comp (zm (zo d c) (z9 2))).comp (i.comp h)=(zm d (zo c (z9 2))).comp
    (k.prodMk ((zm c (z9 2)).comp (f.prodMk g))):=by
  ext⟨⟨x,y⟩,q⟩;exact xn d c (z9 2) x y (n q)
 have W:K.l h (K.l i (K.l (zm (zo d c) (z9 2)) (K.l (qs (wC d c (z9 2))) (zq u (zq v yq)).1)))=
   K.l k u.1*(K.l f v.1*K.l g yq.1):=by
  have r:K.l h (K.l i (K.l (zm (zo d c) (z9 2)) (K.l (qs (wC d c (z9 2))) (zq u (zq v yq)).1)))=K.l (((qs (wC d c (z9 2))).comp (zm (zo d c) (z9 2))).comp
     (i.comp h)) (zq u (zq v yq)).1:=by
   simp only[K.o,Q7]
  rw[r,p,K.o,Q7,zO,QO];have Q:ContinuousMap.fst.comp (k.prodMk ((zm c (z9 2)).comp (f.prodMk g)))=k:=(by ext;rfl)
  have P:ContinuousMap.snd.comp (k.prodMk ((zm c (z9 2)).comp (f.prodMk g)))=
    (zm c (z9 2)).comp (f.prodMk g):=by ext;rfl
  have w:K.l (k.prodMk ((zm c (z9 2)).comp (f.prodMk g))) (K.l fst u.1)=
    K.l k u.1:=by rw[<- Q7,<- K.o,Q]
  have E:K.l (k.prodMk ((zm c (z9 2)).comp (f.prodMk g))) (K.l snd (zq v yq).1)=
    K.l ((zm c (z9 2)).comp (f.prodMk g)) (zq v yq).1:=by
   rw[<- Q7,<- K.o,P]
  rw[w,E];rw[K.o (f.prodMk g) (zm c (z9 2)),Q7,zO,QO];have S:ContinuousMap.fst.comp (f.prodMk g)=f:=(by ext;rfl);have U:ContinuousMap.snd.comp (f.prodMk g)=g:=(by ext;rfl);rw[<- Q7,<- K.o,S,<- Q7,<- K.o,U]
 rw[W,t,Uy]
lemma jR (n:ℕ):∀ {X:Type}[J5 X][J6 X][J7 X](a:X),Bijective (fun u:K.N X a=>zq u (zC n)):=by
 induction n with
 | zero=>
   intro X _ _ _ a;have g:(fun u:K.N X a=>zq u (zC 0))=wb a:=(by funext u;exact(w3 a u).symm);rw[g];exact(wb a).bijective
 | succ n ih=>
   intro X _ _ _ a;let h:=yg (2*(n+1)) 2 (by omega) (by omega);let b:=w2 (2*(n+1)) 2 (by omega) (by omega);let c:=y3 (jC a h b) (j5 a h b)
   let d:=y3 (wC a (z9 (2*(n+1))) (z9 2))
    (xD a (z9 (2*(n+1))) (z9 2))
   have j:∀ u:K.N X a,
     d (c (zq u (zC (n+1))))=zq (zq u (zC n)) yq:=fun u=>by
    have q:c (zq u (zC (n+1)))=
      zq u (zq (zC n) yq):=by
     have k:=wI (Jd X) (rfl:Jd X a=a)
      (qs h) b u (zC (n+1))
     change K.k5 (ww (Jd X) rfl (qs h) b) (jd (Jd X) rfl (qs h) b) (zq u (zC (n+1)))=_;rw[k];have p:K.k5 (Jd X) rfl u=u:=
   Q6 (by change K.l (Jd X) u.1=u.1;rw[K.kf];rfl)
     have m:K.k5 (qs h) b (zC (n+1))=zq (zC n) yq:=(by dsimp only[zC,wW,AddEquiv.trans_apply];rw[<- x6 h b,U9,w3]);rw[p,m]
    rw[q];exact jh a (z9 (2*(n+1))) u (zC n)
   have f:Bijective (fun u:K.N X a=>d (c (zq u (zC (n+1))))):=by
    have g:(fun u:K.N X a=>d (c (zq u (zC (n+1)))))=(fun v=>wb (zo a (z9 (2*(n+1)))) v) ∘
      (fun u=>zq u (zC n)):=by
     funext u;rw[j u];exact(w3 _ _).symm
    rw[g];exact(wb _).bijective.comp (ih a)
   have i:Bijective (fun w=>d (c w)):=d.bijective.comp c.bijective;exact(Function.Bijective.of_comp_iff' i _).mp f
lemma jS (f:ℤ ≃+ K.N (z3 16) (z9 16)) (d:f 1=zC 7) (a:ℤ ≃+ K.N (z3 32) (z9 32)) (b:∀ k:ℤ,a k=k•zC 15):∃ c:ℤ,(c=1\/c=-1) /\
   K.k5 (qs (yg 16 16 (by omega) (by omega)).symm)
    (show(yg 16 16 (by omega) (by omega)).symm (z9 32)=zo (z9 16) (z9 16) by
     rw[<- w2 16 16 (by omega) (by omega),Ua])
    (zq (zC 7) (zC 7))=c•zC 15:=by
 let p:=yg 16 16 (by omega) (by omega);let i:=w2 16 16 (by omega) (by omega)
 let j:K.N (z3 16) (z9 16) →+ K.N (qe (z9 16) (z9 16)) (zo (z9 16) (z9 16)):={
   toFun:=fun u=>zq u (zC 7)
   map_zero':=vB _
   map_add':=fun t v=>vc t v _ }
 let q:K.N (z3 16) (z9 16) ≃+ K.N (qe (z9 16) (z9 16)) (zo (z9 16) (z9 16)):=AddEquiv.ofBijective j (jR 7 (z9 16));let g:ℤ ≃+ ℤ:=(f.trans q).trans ((y3 p i).symm.trans a.symm)
 have w:g 1*g.symm 1=1:=by
  have r:∀ k:ℤ,g k=k*g 1:=fun k=>by have:=QR g k (1:ℤ);simpa[zsmul_eq_mul,UB] using this
  have h:=r (g.symm 1);rw[g.apply_symm_apply] at h;linarith
 have n:g 1=1\/g 1=-1:=YC w;refine ⟨g 1,n,?_⟩;have s:g 1=a.symm ((y3 p i).symm (zq (zC 7) (zC 7))):=(by dsimp only[g];rw[U8,U8,U8,d];rfl);have m:=QT a s;rw[a.apply_symm_apply,b (g 1),yS] at m;exact m.symm
lemma xp:∃ c:ℤ,(c=1\/c=-1) /\
   K.k5 (qs (yg 16 16 (by omega) (by omega)).symm)
    (show(yg 16 16 (by omega) (by omega)).symm (z9 32)=zo (z9 16) (z9 16) by
     rw[<- w2 16 16 (by omega) (by omega),Ua])
    (zq (zC 7) (zC 7))=c•zC 15:=
 jS (qQ 7) (yU 7)
  (qQ 15) (yl 15)
def yp {C:Type}[J5 C] {r:ℕ}(f:G2 C r):Id (vx C):=⟨r+r,
 xm
  ⟨fun p=>zu p.1 (f.val p.2) (f.inv p.2),
   k2 Jj (f.val.continuous.comp Jk) (f.inv.continuous.comp Jk)⟩
  (fun _ _=>by dsimp only[coe_mk];rw[wF,wF])
  (fun _ _=>by dsimp only[coe_mk];rw[je,je]),
 fun q=>by rcases Q9 q with ⟨⟨t,c⟩,rfl⟩;exact xS t (f.mul_inv c) (f.inv_mul c)⟩
lemma xW {C:Type}[J5 C](N:ℕ):IE (yp (G2.Z2 (X:=C) N)) (Id.t N):=by
 let F:G2 (vx C) (N+N):=⟨xm ⟨fun p=>zS p.1 (1:J2 N) 1,
     ym Jj Jh Jh⟩
     (fun _ _=>rfl) (fun _ _=>rfl),
   xm ⟨fun p=>zG p.1 (1:J2 N) 1,
     y8 Jj Jh Jh⟩
     (fun _ _=>rfl) (fun _ _=>rfl),
   fun q=>by rcases Q9 q with ⟨⟨t,c⟩,rfl⟩;exact yK t (Ut 1) (Ut 1),
   fun q=>by rcases Q9 q with ⟨⟨t,c⟩,rfl⟩;exact yu t (Ut 1) (Ut 1)⟩
 have b:IE (yp (G2.Z2 (X:=C) N)) ((Id.t N).add (Id.zm N)):=by
  have a:zc N*zc N=zc N:=by dsimp only[zc];rw[zI];simp
  refine ⟨⟨fun q=>F.val q*zc N,zb F.val.continuous Jh⟩,
    ⟨fun q=>zc N*F.inv q,zb Jh F.inv.continuous⟩,
    fun q=>?_,fun q=>?_⟩
  . rcases Q9 q with ⟨⟨t,c⟩,rfl⟩
    change(zS t 1 1*zc N)*(zc N*zG t 1 1)=zu t 1 1
    calc
     (zS t 1 1*zc N)*(zc N*zG t 1 1)
       = zS t 1 1*(zc N*zc N)*zG t 1 1:=by simp only[JB]
     _ = zu t 1 1:=by rw[a];exact ys t (Ut 1)
  . rcases Q9 q with ⟨⟨t,c⟩,rfl⟩
    change(zc N*zG t 1 1)*(zS t 1 1*zc N)=z0 (1:J2 N) (0:J2 N)
    calc
     (zc N*zG t 1 1)*(zS t 1 1*zc N)
       = zc N*(zG t 1 1*zS t 1 1)*zc N:=by simp only[JB]
     _ = zc N:=by rw[yu t (Ut 1) (Ut 1),Us,a]
     _ = z0 1 0:=rfl
 exact b.trans (IE.add_zeroMat_equiv (Id.t N) N)
lemma ka {C:Type}[J5 C] {r k:ℕ}(g:G2 C r):IE (yp (g.directSum (G2.Z2 k))) ((yp g).add (yp (G2.Z2 k))):=by
 refine IE.op (jy r k) fun q i j=>?_
 rcases Q9 q with ⟨⟨t,c⟩,rfl⟩;exact vE t (g.val c) (g.inv c) 1 1 i j
lemma jb {C:Type}[J5 C](a:C) {N:ℕ}(g:G2 C N) (h:IE (yp g) (yp (G2.Z2 (X:=C) N))):∃ H:G2 (C×J0) N,(∀ c,H.val (c,0)=1)/\(∀ c,H.val (c,1)=g.val c):=by
 rcases h with ⟨U,V,z,W⟩
 rcases jI (X:=Unit) (E:=C) (S:=vx C) a
  ⟨fun p=>yk p.2,yk.continuous.comp Jk⟩
  (fun _ _=>Qa (QX (QW ⟨rfl,rfl⟩)))
  (fun _ _=>Qa (QX (QX ⟨rfl,rfl⟩)))
  (g.comp snd) (G2.Z2 (X:=Unit×C) N) U V
  (fun _ t c=>z (yk (t,c))) (fun _ t c=>W (yk (t,c))) with ⟨ML,MR,H1,hH10,hH11⟩
 let b:G2 (C×J0) N:=H1.comp ⟨fun q=>(((),q.1),q.2),(Jh.prodMk Jj).prodMk Jk⟩;let k:=ML.val ()*MR.val ();let n:=MR.inv ()*ML.inv ()
 have x:k*n=1:=by
  calc
    ML.val ()*MR.val ()*(MR.inv ()*ML.inv ())
      = ML.val ()*(MR.val ()*MR.inv ())*ML.inv ():=by simp[JB]
    _ = 1:=by rw[MR.mul_inv,Us,ML.mul_inv]
 have y:n*k=1:=by
  calc
    MR.inv ()*ML.inv ()*(ML.val ()*MR.val ())
      = MR.inv ()*(ML.inv ()*ML.val ())*MR.val ():=by simp[JB]
    _ = 1:=by rw[ML.inv_mul,Us,MR.inv_mul]
 rcases j4 k n x y with ⟨j,v,w⟩;have r:∀ c,b.val (c,0)=g.val c:=fun c=>hH10 ((),c)
 have u:∀ c,b.val (c,1)=k:=fun c=>by change H1.val (((),c),1)=ML.val ()*MR.val ();rw[hH11 ((),c)];change ML.val ()*1*MR.val ()=_;rw[Us]
 let f:C(J0,J0):=
  ⟨fun s=>⟨max (1-2*s.1) 0,⟨le_max_right _ _,max_le (by linarith [s.2.1]) zero_le_one⟩⟩,
    ((Jh.sub (Jh.mul Ji)).max Jh).subtype_mk
      fun s=>by dsimp;exact ⟨le_max_right _ _,max_le (by linarith [s.2.1]) zero_le_one⟩⟩
 let d:C(J0,J0):=
  ⟨fun s=>⟨min (2-2*s.1) 1,⟨le_min (by linarith [s.2.2]) zero_le_one,min_le_right _ _⟩⟩,
    ((Jh.sub (Jh.mul Ji)).min Jh).subtype_mk
      fun s=>by dsimp;exact ⟨le_min (by linarith [s.2.2]) zero_le_one,min_le_right _ _⟩⟩
 have i:∀ q:C×J0,q.2.1=(1/2:J1)->j.val (f q.2)=b.val (q.1,d q.2):=fun⟨c,s⟩ hs=>by
  rw[show f s=0 from Q6 (by dsimp[f];rw[hs];norm_num),
    show d s=1 from Q6 (by dsimp[d];rw[hs];norm_num),v,u c]
 have m:∀ q:C×J0,q.2.1=(1/2:J1)->j.inv (f q.2)=b.inv (q.1,d q.2):=fun⟨c,s⟩ hs=>by
  calc
    j.inv (f s)=b.inv (c,d s)*(b.val (c,d s)*j.inv (f s)):=by rw[<- JB,b.inv_mul,Ut]
    _ = b.inv (c,d s):=by rw[<- i (c,s) hs,j.mul_inv,Us]
 refine ⟨⟨⟨fun q=>if q.2.1<=(1/2:J1) then j.val (f q.2) else b.val (q.1,d q.2),
    Y3 (j.val.continuous.comp (f.continuous.comp Jk))
      (b.val.continuous.comp (Jj.prodMk (d.continuous.comp Jk)))
      (Ji.comp Jk) Jh i⟩,
   ⟨fun q=>if q.2.1<=(1/2:J1) then j.inv (f q.2) else b.inv (q.1,d q.2),
    Y3 (j.inv.continuous.comp (f.continuous.comp Jk))
      (b.inv.continuous.comp (Jj.prodMk (d.continuous.comp Jk)))
      (Ji.comp Jk) Jh m⟩,
   fun q=>by simp only[Q5];split_ifs;exact j.mul_inv _;exact b.mul_inv _,
   fun q=>by simp only[Q5];split_ifs;exact j.inv_mul _;exact b.inv_mul _⟩,
  fun c=>by
    change(if (0:J0).1<=(1/2:J1) then j.val (f 0) else _)=1
    rw[Ud (by change(0:J1)<=1/2;norm_num),
      show f 0=1 from Q6 (by change max (1-2*(0:J1)) 0=1;norm_num),w],
  fun c=>by
    change(if (1:J0).1<=(1/2:J1) then _ else b.val (c,d 1))=g.val c
    rw[Ue (by change ¬ (1:J1)<=1/2;norm_num),
      show d 1=0 from Q6 (by change min (2-2*(1:J1)) 1=0;norm_num),r c]⟩
lemma jJ {r:ℕ}(g:G2 (z3 16) r):∃ (k:ℕ) (H:G2 (z3 16×J0) (r+k)),(∀ c,H.val (c,0)=1)/\(∀ c,H.val (c,1)=z0 (g.val c) (1:J2 k)):=by
 let a:vx (z3 16):=yk (0,z9 16);have m:J7 (vx (z3 16)):=(qb 16).symm.t2Space;have b:∀ u:K.N (vx (z3 16)) a,u=0:=fun u=>by let f:=qb 16;have w:f a=z9 17:=wt 16 (z9 16);have h:=@y3 (vx (z3 16)) (z3 17) _ _ m _ _ _ a (z9 17) f w;apply h.symm.injective;rw[QP];exact wU 8 _
 have n:K.k1 a (K.e (yp g))=(r:ℤ):=by
  have d:(yp g).pullback (const Unit a)=
    ((Id.t r).add (Id.zm r)):=by
   dsimp only[Id.pullback,yp,Id.t,Id.zm,Id.add];congr 1;ext⟨⟩ u v;change zu 0 (g.val (z9 16)) (g.inv (z9 16)) u v=z0 (1:J2 r) (0:J2 r) u v;rw[wF];rfl
  change K.k4 (K.e ((yp g).pullback (const Unit a)))=(r:ℤ);rw[d,K.k2,K.k6,K.k3,Uu];exact K.kg r
 have i:K.e (yp g)=K.e (Id.t r):=by have j:K.e (yp g)-K.e (Id.t r)∈K.N (vx (z3 16)) a:=(by rw[K.k0,QN,n,K.k6,K.kl,UC]);exact Uq.mp (QT Subtype.val (b ⟨_,j⟩))
 rcases K.kh.mp i with ⟨k,x⟩;have p:IE (yp (g.directSum (G2.Z2 k))) (yp (G2.Z2 (r+k))):=(ka g).trans <| ((IE.Z3 _).add (xW k)).trans <| x.trans <| (IE.triv_add r k).trans (xW (r+k)).symm
 rcases jb (z9 16) (g.directSum (G2.Z2 k)) p with ⟨H,q,s⟩;exact ⟨k,H,q,s⟩
end
section
open scoped Matrix
abbrev z01 {A B:Type}[J5 A][J5 B](h:A ≃ₜ B):C(A,B):=⟨h,h.continuous⟩
def yc (v:z7 16) (y:J1):z7 17:=WithLp.toLp 2 (Fin.snoc (α:=fun _=>J1) (ofLp v) y)
lemma y6 (v:z7 16) (y:J1):yc v y (last 16)=y:=by exact Fin.snoc_last (α:=fun _=>J1) y (ofLp v)
lemma yM (v:z7 16) (y:J1) (j:O 16):yc v y j.castSucc=v j:=by exact Fin.snoc_castSucc (α:=fun _=>J1) y (ofLp v) j
lemma yI (v:z7 16) (y:J1):‖yc v y‖^2=‖v‖^2+y^2:=by rw[q8,q8,U3];simp only[yM,y6]
lemma jc {Y:Type}[J5 Y] {f:Y->z7 16} {g:Y->J1}(a:Continuous f) (b:Continuous g):Continuous (fun y=>yc (f y) (g y)):=
 (Jz 2 (fun _:O 17=>J1)).comp (Jm fun i=>by
  refine Fin.lastCases ?_ (fun j=>?_) i
  . simp only[Fin.snoc_last];exact b
  . simp only[Fin.snoc_castSucc]
    exact(Jn j).comp ((JA 2 (fun _:O 16=>J1)).comp a))
def wy:ze 32 ≃ₜ z3 31:=by
 have c:∀ p:ze 32,(p.1:z7 32)∈sphere (0:z7 32) 1:=fun p=>by rw[Qy,QA];exact p.2
 have a:∀ x:z3 31,(x:z7 32)∈closedBall (0:z7 32) 1:=fun x=>by rw[Qz,QA];exact le_of_eq (by simpa only [Qy,QA] using x.2)
 have b:∀ x:z3 31,(⟨x.1,a x⟩:zh 32)∈ze 32:=fun x=>by change ‖x.1‖=1;simpa only [Qy,QA] using x.2
 exact
  { toFun:=fun p=>⟨p.1.1,c p⟩
    invFun:=fun x=>⟨⟨x.1,a x⟩,b x⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    continuous_toFun:=(Ji.comp Ji).subtype_mk c
    continuous_invFun:=(Ji.subtype_mk a).subtype_mk b }
lemma wO {X Z:Type}[J5 X][J5 Z] {A B:Set X}(h:Jc A) (i:Jc B) (c:∀ x,x∈A\/x∈B) {f:X->Z}(d:Continuous (fun a:A=>f a.1)) (g:Continuous (fun b:B=>f b.1)):Continuous f:=by
 rw[continuous_iff_isClosed];intro S q
 have v:Jc (f ⁻¹' S ∩ A):=by
   have j:Jc ((fun a:A=>f a.1) ⁻¹' S):=q.preimage d;have k:Jc ((Subtype.val:A->X) '' ((fun a:A=>f a.1) ⁻¹' S)):=h.isClosedMap_subtype_val _ j;convert k using 1;ext x;simp only[Yj,Set.mem_preimage,Set.mem_image,Subtype.exists];constructor
   . rintro⟨m,r⟩;exact ⟨x,r,m,rfl⟩
   . rintro⟨y,s,n,rfl⟩;exact ⟨n,s⟩
 have w:Jc (f ⁻¹' S ∩ B):=by
   have j:Jc ((fun b:B=>f b.1) ⁻¹' S):=q.preimage g;have k:Jc ((Subtype.val:B->X) '' ((fun b:B=>f b.1) ⁻¹' S)):=i.isClosedMap_subtype_val _ j;convert k using 1;ext x;simp only[Yj,Set.mem_preimage,Set.mem_image,Subtype.exists];constructor
   . rintro⟨m,t⟩;exact ⟨x,t,m,rfl⟩
   . rintro⟨y,u,n,rfl⟩;exact ⟨n,u⟩
 convert v.union w using 1;ext x;simp only[Set.mem_union,Yj,Set.mem_preimage];constructor
 . intro p;rcases c x with z | E;exact QW ⟨p,z⟩;exact QX ⟨p,E⟩
 . rintro (⟨p,_⟩ | ⟨p,_⟩) <;> exact p
def yh (w:zh 32) (a:(1/2:J1)<=‖(w:z7 32)‖):ze 32:=
 have c:‖(w:z7 32)‖≠0:=by linarith
 have b:‖‖(w:z7 32)‖⁻¹•(w:z7 32)‖=1:=by rw[QB,Qq (V2.mpr (QC _)),Ul c]
 ⟨⟨‖w.1‖⁻¹•w.1,by rw[Qz,QA,b]⟩,b⟩
def yT {Z:Type}[J5 Z](d:C(zh 32,Z)) (c:C(ze 32×J0,Z)) (f:∀ v:ze 32,d v.1=c (v,0)):C(zh 32,Z):=by
 let m (w:zh 32):Z:=if h:‖(w:z7 32)‖<=(1/2:J1) then
    d ⟨(2:J1)•w.1,by
     rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
     linarith⟩
  else
    have z:(1/2:J1)<=‖(w:z7 32)‖:=Ui h
    c (yh w z,⟨2*‖w.1‖-1,⟨by linarith,by linarith [zN w]⟩⟩)
 let A:Set (zh 32):={w | ‖(w:z7 32)‖<=(1/2:J1)};let B:Set (zh 32):={w | (1/2:J1)<=‖(w:z7 32)‖};have D:Jc A:=Ub (Jo.comp Ji) Jh;have H:Jc B:=Ub Jh (Jo.comp Ji)
 have t:∀ a:A,m a.1=d ⟨(2:J1)•a.1.1,by
    have M:‖(a.1:z7 32)‖<=(1/2:J1):=a.2;rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
    linarith⟩:=fun a=>Uf a.2
 have u:∀ b:B,m b.1=c (yh b.1 b.2,⟨2*‖b.1.1‖-1,⟨by have s:(1/2:J1)<=‖(b.1:z7 32)‖:=b.2;linarith,by linarith [zN b.1]⟩⟩):=fun b=>by
  have s:(1/2:J1)<=‖(b.1:z7 32)‖:=b.2;dsimp only[m]
  by_cases h:‖(b.1:z7 32)‖<=(1/2:J1)
  . rw[Uf h]
    have E:‖(b.1:z7 32)‖=(1/2:J1):=Uh h s
    have x:(yh b.1 b.2).1=⟨(2:J1)•b.1.1,by
      rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
      linarith⟩:=by
     apply Q6;change ‖b.1.1‖⁻¹•b.1.1=(2:J1)•b.1.1;rw[E];norm_num
    have W:(⟨2*‖b.1.1‖-1,⟨by linarith,by linarith [zN b.1]⟩⟩:J0)=0:=
     Q6 (by change 2*‖b.1.1‖-1=0;linarith)
    rw[W,<- x];exact f (yh b.1 b.2)
  . rw[Ug h]
 have p:Continuous (fun a:A=>m a.1):=by
  have q:∀ a:A,(2:J1)•a.1.1∈closedBall (0:z7 32) 1:=fun a=>by have M:‖(a.1:z7 32)‖<=(1/2:J1):=a.2;rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)];linarith
  have Q:Continuous (fun a:A=>d ⟨(2:J1)•a.1.1,q a⟩):=d.continuous.comp (((Jh (y:=(2:J1))).smul (Ji.comp Ji)).subtype_mk q);exact Q.congr fun a=>(t a).symm
 have r:Continuous (fun b:B=>m b.1):=by
  have R:∀ b:B,‖(b.1:z7 32)‖≠0:=fun b=>by have s:(1/2:J1)<=‖(b.1:z7 32)‖:=b.2;linarith
  have g:∀ b:B,‖b.1.1‖⁻¹•b.1.1∈closedBall (0:z7 32) 1:=fun b=>(yh b.1 b.2).1.2
  have i:∀ b:B,(⟨‖b.1.1‖⁻¹•b.1.1,g b⟩:zh 32)∈ze 32:=fun b=>(yh b.1 b.2).2
  have j:Continuous (fun b:B=>yh b.1 b.2):=((((Jo.comp (Ji.comp Ji)).inv₀ R).smul (Ji.comp Ji)).subtype_mk g).subtype_mk i
  have k:∀ b:B,2*‖b.1.1‖-1∈J0:=fun b=>
    ⟨by have s:(1/2:J1)<=‖(b.1:z7 32)‖:=b.2;linarith,by linarith [zN b.1]⟩
  have n:Continuous (fun b:B=>(⟨2*‖b.1.1‖-1,k b⟩:J0)):=((Jh.mul (Jo.comp (Ji.comp Ji))).sub Jh).subtype_mk k;exact(c.continuous.comp (j.prodMk n)).congr fun b=>(u b).symm
 exact ⟨m,wO D H (fun w=>Uj ‖w.1‖ (1/2)) p r⟩
lemma w4 {Z:Type}[J5 Z](c:C(zh 32,Z)) (a:C(ze 32×J0,Z)) (b:∀ v:ze 32,c v.1=a (v,0)) (w:zh 32) (d:‖(w:z7 32)‖<=(1/2:J1)) :
  yT c a b w=c ⟨(2:J1)•w.1,by
   rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
   linarith⟩:=by
 dsimp only[yT,coe_mk];exact Uf d
lemma yw {Z:Type}[J5 Z](d:C(zh 32,Z)) (b:C(ze 32×J0,Z)) (a:∀ v:ze 32,d v.1=b (v,0)) (w:zh 32) (c:(1/2:J1)<=‖(w:z7 32)‖):yT d b a w=b (yh w c,⟨2*‖w.1‖-1,⟨by linarith,by linarith [zN w]⟩⟩):=by
 dsimp only[yT,coe_mk]
 by_cases h:‖(w:z7 32)‖<=(1/2:J1)
 . rw[Uf h]
   have g:‖(w:z7 32)‖=(1/2:J1):=Uh h c
   have f:(yh w c).1=⟨(2:J1)•w.1,by
     rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
     linarith⟩:=by
    apply Q6;change ‖w.1‖⁻¹•w.1=(2:J1)•w.1;rw[g];norm_num
   have i:(⟨2*‖w.1‖-1,⟨by linarith,by linarith [zN w]⟩⟩:J0)=0:=
    Q6 (by change 2*‖w.1‖-1=0;linarith)
   rw[i,<- f];exact a (yh w c)
 . rw[Ug h]
lemma v4 {Z:Type}[J5 Z](c:C(zh 32,Z)) (a:C(ze 32×J0,Z)) (b:∀ v:ze 32,c v.1=a (v,0)) (w:zh 32) (d:w∈ze 32):yT c a b w=a (⟨w,d⟩,1):=by
 have f:‖(w:z7 32)‖=1:=d;have g:(1/2:J1)<=‖(w:z7 32)‖:=(by linarith);rw[yw c a b w g];congr 1;apply QV
 . apply Q6;apply Q6;change ‖w.1‖⁻¹•w.1=w.1;rw[f,Vv,QG]
 . apply Q6;change 2*‖w.1‖-1=1;linarith
def z0S (g:C(ze 32,z3 16)):(z3 16 ⊕ zh 32)->(z3 16 ⊕ zh 32)->Prop
 | inl y₁,inl y₂=>y₁=y₂
 | inl y,inr w=>∃ hw:w∈ze 32,g ⟨w,hw⟩=y
 | inr w,inl y=>∃ hw:w∈ze 32,g ⟨w,hw⟩=y
 | inr w₁,inr w₂=>
    w₁=w₂\/∃ (h₁:w₁∈ze 32) (h₂:w₂∈ze 32),g ⟨w₁,h₁⟩=g ⟨w₂,h₂⟩
def kb (g:C(ze 32,z3 16)):Setoid (z3 16 ⊕ zh 32) where
 r:=z0S g
 iseqv:=
  { refl:=fun a=>by cases a with | inl _=>rfl | inr _=>exact QW rfl
    symm:=by
     intro a b h;cases a <;> cases b
     . exact h.symm
     . exact h
     . exact h
     . rcases h with rfl | ⟨n,p,t⟩;exact QW rfl;exact QX ⟨p,n,t.symm⟩
    trans:=by
     intro a b c i d;cases a <;> cases b <;> cases c
     . exact i.trans d
     . subst i;exact d
     . rcases i with ⟨j,f⟩;rcases d with ⟨m,k⟩;exact f.symm.trans k
     . rcases i with ⟨j,f⟩;rcases d with rfl | ⟨m,q,k⟩;exact ⟨j,f⟩;exact ⟨q,k.symm.trans f⟩
     . rcases i with ⟨j,f⟩;subst d;exact ⟨j,f⟩
     . rcases i with ⟨j,f⟩;rcases d with ⟨m,k⟩;exact QX ⟨j,m,f.trans k.symm⟩
     . rcases i with rfl | ⟨j,m,f⟩;exact d;rcases d with ⟨s,k⟩;exact ⟨j,f.trans k⟩
     . rcases i with rfl | ⟨j,m,f⟩
       . exact d
       . rcases d with rfl | ⟨s,q,k⟩;exact QX ⟨j,m,f⟩;exact QX ⟨j,q,f.trans k⟩ }
def qy (g:C(ze 32,z3 16)):Type:=Quotient (kb g)
instance (g:C(ze 32,z3 16)):J5 (qy g):=
 inferInstanceAs (J5 (Quotient (kb g)))
instance (g:C(ze 32,z3 16)):J6 (qy g):=
 Quotient.compactSpace
def z0Q (g:C(ze 32,z3 16)):C(z3 16 ⊕ zh 32,qy g):=⟨Quotient.mk (kb g),Jq⟩
def zl (g:C(ze 32,z3 16)):C(z3 16,qy g):=(z0Q g).comp ⟨inl,continuous_inl⟩
def qV (g:C(ze 32,z3 16)):C(zh 32,qy g):=(z0Q g).comp ⟨inr,continuous_inr⟩
lemma wm (g:C(ze 32,z3 16)) (w:zh 32) (a:w∈ze 32):qV g w=zl g (g ⟨w,a⟩):=Qa ⟨a,rfl⟩
lemma j8 (g:C(ze 32,z3 16)):Injective (zl g):=fun _ _ h=>Qb h
def kc {Z:Type}[J5 Z](g:C(ze 32,z3 16)) (f:C(z3 16,Z)) (i:C(zh 32,Z)) (c:∀(w:zh 32) (d:w∈ze 32),i w=f (g ⟨w,d⟩)):C(qy g,Z):=
 ⟨Quotient.lift (Sum.elim f i) (by
   intro a b h;cases a <;> cases b
   . exact QT f h
   . rcases h with ⟨d,rfl⟩;exact(c _ d).symm
   . rcases h with ⟨d,rfl⟩;exact c _ d
   . dsimp only[Sum.elim];rcases h with rfl | ⟨j,k,m⟩;rfl;rw[c _ j,c _ k,m]),
  isQuotientMap_quotient_mk'.continuous_iff.mpr (Continuous.sumElim f.continuous i.continuous)⟩
instance hopfX_t2Space (g:C(ze 32,z3 16)):J7 (qy g):=by
 have W:∀ a b:qy g,a≠b->∃ f:C(qy g,J1),f a≠f b:=by
  intro a b r
  have i:∀ p:qy g,(∃ y:z3 16,p=zl g y) \/
      (∃ w:zh 32,‖(w:z7 32)‖<1/\p=qV g w):=fun p=>by
    rcases Q9 p with ⟨s,rfl⟩
    cases s with
    | inl y=>exact QW ⟨y,rfl⟩
    | inr w=>
      by_cases k:‖(w:z7 32)‖=1
      . exact QW ⟨g ⟨w,k⟩,wm g w k⟩
      . exact QX ⟨w,lt_of_le_of_ne (zN w) k,rfl⟩
  have j:∀(c:zh 32) (hw₁:‖(c:z7 32)‖<1) (q:qy g),
      qV g c≠q->∃ f:C(qy g,J1),f (qV g c)≠f q:=fun c hw₁ q h3=>by
    have z:∃ ε:J1,0<ε/\ε<=1-‖c.1‖ /\
        (∀ w₂:zh 32,q=qV g w₂->ε<=dist w₂.1 c.1):=by
      rcases i q with ⟨m,rfl⟩ | ⟨w₂,n,rfl⟩
      . refine ⟨1-‖c.1‖,by linarith,le_rfl,fun w₂ P=>?_⟩;rcases Qb P with ⟨S,_⟩;have h1:‖w₂.1‖=1:=S;have R:‖w₂.1‖-‖c.1‖<=dist w₂.1 c.1:=(by rw[dist_eq_norm];exact norm_sub_norm_le _ _);linarith
      . have D:c≠w₂:=fun h=>h3 (by rw[h])
        have E:0 < dist w₂.1 c.1:=dist_pos.mpr (fun h=>D (Q6 h.symm));refine ⟨min (1-‖c.1‖) (dist w₂.1 c.1),lt_min (by linarith) E,min_le_left _ _,fun h5 P=>?_⟩;rcases Qb P with rfl | ⟨h4,_,_⟩
        . exact min_le_right _ _
        . exact absurd (show ‖w₂.1‖=1 from h4) n.ne
    rcases z with ⟨ε,t,h6,U⟩
    let H:C(zh 32,J1):=
      ⟨fun w=>max 0 (ε-dist w.1 c.1),
        Jh.max (Jh.sub (Ji.dist Jh))⟩
    let f:C(qy g,J1):=kc g (const _ 0) H (fun w k=>by
      change max 0 (ε-dist w.1 c.1)=0;have R:‖w.1‖-‖c.1‖<=dist w.1 c.1:=(by rw[dist_eq_norm];exact norm_sub_norm_le _ _);have hh:‖w.1‖=1:=k
      exact max_eq_left (by linarith))
    refine ⟨f,?_⟩;have h0:f (qV g c)=ε:=(by change max 0 (ε-dist c.1 c.1)=ε;rw[dist_self,sub_zero,max_eq_right t.le])
    have h2:f q=0:=by
      rcases i q with ⟨m,rfl⟩ | ⟨w₂,_,rfl⟩
      . rfl
      . change max 0 (ε-dist w₂.1 c.1)=0;exact max_eq_left (by linarith [U w₂ rfl])
    rw[h0,h2];exact t.ne'
  rcases i a with ⟨d,rfl⟩ | ⟨c,hw₁,rfl⟩
  . rcases i b with ⟨m,rfl⟩ | ⟨w₂,n,rfl⟩
    . have M:d≠m:=fun h=>r (by rw[h])
      let x:C(z3 16,J1):=
        ⟨fun y=>dist y.1 d.1,Ji.dist Jh⟩
      let Q:C(ze 32×J0,J1):=
        ⟨fun p=>p.2.1*x (g p.1),
          (Ji.comp Jk).mul (x.continuous.comp (g.continuous.comp Jj))⟩
      let H:C(zh 32,J1):=yT (const _ 0) Q (fun v=>by
        change(0:J1)=(0:J1)*x (g v);ring)
      let f:C(qy g,J1):=kc g x H (fun w k=>by
        change yT _ _ _ w=x (g ⟨w,k⟩)
        rw[v4];change(1:J1)*x (g ⟨w,k⟩)=x (g ⟨w,k⟩);ring)
      refine ⟨f,?_⟩;change dist d.1 d.1≠dist m.1 d.1;rw[dist_self];exact(dist_pos.mpr (fun h=>M (Q6 h.symm))).ne
    . rcases j w₂ n (zl g d) r.symm with ⟨f,hf⟩;exact ⟨f,hf.symm⟩
  . exact j c hw₁ b r
 exact ⟨fun a b r=>by
  rcases W a b r with ⟨f,V⟩;rcases t2_separation V with ⟨u,v,hu,hv,ha,hb,hd⟩
  exact ⟨f ⁻¹' u,f ⁻¹' v,hu.preimage f.continuous,hv.preimage f.continuous,ha,hb,hd.preimage f⟩⟩
def kd:z7 32:=PiLp.single 2 (⟨0,by omega⟩:O 32) (1:J1)
lemma xE:‖kd‖=1:=by dsimp only[kd];rw[QY,QE]
def xX:zh 32:=
 ⟨kd,by rw[Qz,QA,xE]⟩
lemma vu:xX∈ze 32:=xE
lemma wu {a b:ℕ}:z0 (1:J2 a) (1:J2 b)=1:=by
 ext u v;obtain⟨d,rfl⟩:=J3.surjective u;obtain⟨f,rfl⟩:=J3.surjective v;rw[zi,JX,JX];rcases d with i | i <;> rcases f with j | j
 . simp[JF]
 . have c:J3 (inl i)≠J3 (inr j):=fun h=>by
    have:=J3.injective h;cases this
   simp only[JF,c,UO]
 . have c:J3 (inr i)≠J3 (inl j):=fun h=>by
    have:=J3.injective h;cases this
   simp only[JF,c,UO]
 . simp[JF]
def qZ (g:C(ze 32,z3 16)):qy g:=zl g (z9 16)
def wr (g:C(ze 32,z3 16)):Set (qy g):=Set.range (zl g)
lemma xF (g:C(ze 32,z3 16)):Jc (wr g):=(isCompact_range (zl g).continuous).isClosed
def wc (g:C(ze 32,z3 16)):C(qy g,zE (ze 32)):=
 let a:zE (ze 32):=za (ze 32) xX;have b:∀(w:zh 32),w∈ze 32->za (ze 32) w=a:=fun _ c=>zp c vu
 kc g (const _ a) (za (ze 32)) b
def wd (g:C(ze 32,z3 16)):C(qy g,z3 32):=
 (z01 (zf 32 (by omega))).comp (wc g)
lemma vN (g:C(ze 32,z3 16)) (y:z3 16):wd g (zl g y)=z9 32:=
 qm (by omega) xX vu
lemma vO (g:C(ze 32,z3 16)):wd g (qZ g)=z9 32:=vN g (z9 16)
lemma ke (g:C(ze 32,z3 16)) (w:zh 32):wd g (qV g w)=zf 32 (by omega) (za (ze 32) w):=rfl
def v5 (g:C(ze 32,z3 16)):{ h:zE (wr g) ≃ₜ z3 32 // ∀ p:qy g,h (za (wr g) p)=wd g p }:=by
 let f:C(zE (wr g),z3 32):=
  qx (wd g) (fun p R q r=>by
    rcases R with ⟨j,rfl⟩;rcases r with ⟨i,rfl⟩;rw[vN,vN])
 have u:Bijective f:=by
  constructor
  . intro a b s
    rcases Q9 a with ⟨v,rfl⟩;rcases Q9 b with ⟨x,rfl⟩;rcases Q9 v with ⟨y,rfl⟩;rcases Q9 x with ⟨t,rfl⟩
    cases y with
    | inl j=>
      cases t with
      | inl i=>exact zp ⟨j,rfl⟩ ⟨i,rfl⟩
      | inr c=>
        have n:wd g (zl g j)=wd g (qV g c):=s;rw[vN,ke] at n;have r:=(zf 32 (by omega)).injective (n.symm.trans (vN g j).symm);rcases(zx (ze 32)).mp r with E | ⟨k,_⟩
        . have k:c∈ze 32:=by rw[E];exact vu
          exact zp ⟨j,rfl⟩ ⟨g ⟨c,k⟩,(wm g c k).symm⟩
        . exact zp ⟨j,rfl⟩ ⟨g ⟨c,k⟩,(wm g c k).symm⟩
    | inr d=>
      cases t with
      | inl i=>
        have n:wd g (qV g d)=wd g (zl g i):=s;rw[vN,ke] at n;have r:=(zf 32 (by omega)).injective (n.trans (vN g i).symm);rcases(zx (ze 32)).mp r with E | ⟨m,_⟩
        . have m:d∈ze 32:=by rw[E];exact vu
          exact zp ⟨g ⟨d,m⟩,(wm g d m).symm⟩ ⟨i,rfl⟩
        . exact zp ⟨g ⟨d,m⟩,(wm g d m).symm⟩ ⟨i,rfl⟩
      | inr c=>
        have n:wd g (qV g d)=wd g (qV g c):=s;rw[ke,ke] at n;have r:=(zf 32 (by omega)).injective n;rcases(zx (ze 32)).mp r with rfl | ⟨m,k⟩
        . rfl
        . exact zp ⟨g ⟨d,m⟩,(wm g d m).symm⟩ ⟨g ⟨c,k⟩,(wm g c k).symm⟩
  . intro z;rcases(zf 32 (by omega)).surjective z with ⟨D,W⟩;rcases Q9 D with ⟨w,rfl⟩;exact ⟨za (wr g) (qV g w),W⟩
 exact ⟨f.continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f u),fun _=>rfl⟩
lemma z0z (g:C(ze 32,z3 16)) (u:K.N (qy g) (qZ g)) (a:K.k5 (zl g) rfl u=0):∃ w:K.N (z3 32) (z9 32),K.k5 (wd g) (vO g) w=u:=by
 have d:K.l (yi (wr g)) u.1=0:=by let c:z3 16 ≃ₜ wr g:=(by let f:C(z3 16,wr g):=⟨fun y=>⟨zl g y,⟨y,rfl⟩⟩,(zl g).continuous.subtype_mk _⟩;have i:Bijective f:=⟨fun _ _ h=>j8 g (QT Subtype.val h),fun⟨_,y,s⟩=>⟨y,Q6 s⟩⟩;exact f.continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f i));have b:(yi (wr g)).comp (z01 c)=zl g:=(by ext y;rfl);have j:K.l (z01 c) (K.l (yi (wr g)) u.1)=0:=(by rw[<- Q7,<- K.o,b];exact QT Subtype.val a);have k:=QT (K.l (z01 c.symm)) j;rw[<- Q7,<- K.o,QP] at k;have q:(z01 c).comp (z01 c.symm)=Jd _:=(by apply Q1;intro p;exact c.apply_symm_apply p);rw[q,K.kf,Q8] at k;exact k
 rcases vP (xF g) (qZ g) ⟨z9 16,rfl⟩ u d with ⟨m,n⟩;let h:=(v5 g).1;have b:∀ p,h (za (wr g) p)=wd g p:=(v5 g).2
 have j:h (za (wr g) (qZ g))=z9 32:=(b (qZ g)).trans (vO g);let _:J7 (zE (wr g)):=w6 (xF g);let w:K.N (z3 32) (z9 32):=(y3 h j).symm m;refine ⟨w,Q6 ?_⟩;change K.l (wd g) (K.l (z01 h.symm) m.1)=u.1;rw[<- Q7,<- K.o];have r:(z01 h.symm).comp (wd g)=za (wr g):=(by apply Q1;intro p;change h.symm (wd g p)=za (wr g) p;rw[<- b p,h.symm_apply_apply]);rw[r,n]
lemma kC (g:C(ze 32,z3 16)) (u:K.N (z3 16) (z9 16)):∃ x:K.N (qy g) (qZ g),K.k5 (zl g) rfl x=u:=by
 rcases K.ki u.1 with ⟨A,r,he⟩;have h5:K.k1 (z9 16) (K.e A)=r:=(by have Q:K.k1 (z9 16) u.1=0:=K.k0.mp u.2;rw[he,QN,K.kl,Uq] at Q;exact Q);let z:ze 32:=wy.symm (z9 31);let _:J6 (ze 32):=wy.symm.compactSpace;have R:∀ v:K.N (ze 32) z,v=0:=fun v=>by have Q:wy z=z9 31:=wy.apply_symm_apply _;apply(y3 wy Q).symm.injective;rw[QP];exact wU 15 _
 have S:K.k1 z (K.e (A.pullback g))=r:=by
  have h1:K.k1 (g z) (K.e A)=K.k1 (z9 16) (K.e A):=by
   have hm:∃ γ:C(J0,z3 16),γ 0=g z/\γ 1=z9 16:=by
     rcases Q9 ((qb 15).symm (g z)) with ⟨⟨j,v0⟩,ho⟩
     have d:∀ s:J0,(1-s.1)*j.1∈J0:=fun s=>
       ⟨Um (by linarith [s.2.2]) j.2.1,mul_le_one₀ (by linarith [s.2.1]) j.2.1 j.2.2⟩
     let γ:C(J0,z3 16):=⟨fun s=>qb 15 (yk (⟨(1-s.1)*j.1,d s⟩,v0)),
        (qb 15).continuous.comp (yk.continuous.comp ((((Jh.sub Ji).mul Jh).subtype_mk d).prodMk Jh))⟩
     refine ⟨γ,?_,?_⟩
     . have h3:(⟨(1-(0:J1))*j.1,d 0⟩:J0)=j:=
        Q6 (by change(1-(0:J1))*j.1=j.1;ring)
       change qb 15 ⟦(⟨(1-(0:J1))*j.1,d 0⟩,v0)⟧=g z;rw[h3,ho,(qb 15).apply_symm_apply]
     . have h3:(⟨(1-(1:J1))*j.1,d 1⟩:J0)=0:=
        Q6 (by change(1-(1:J1))*j.1=0;ring)
       change qb 15 (yk (⟨(1-(1:J1))*j.1,d 1⟩,v0))=z9 16;rw[h3];exact wt 15 v0
   rcases hm with ⟨γ,hj,hl⟩;let H:C(Unit×J0,z3 16):=⟨fun q=>γ q.2,γ.continuous.comp Jk⟩;have hH:K.l (const Unit (g z))=K.l (const Unit (z9 16)):=K.km H (fun _=>hj) (fun _=>hl);exact QT K.k4 (QT (fun f=>f (K.e A)) hH)
  change K.k1 z (K.l g (K.e A))=r;rw[K.kd,h1,h5]
 have hf:K.e (A.pullback g)=K.e (Id.t r):=by have d:K.e (A.pullback g)-K.e (Id.t r)∈K.N (ze 32) z:=(by rw[K.k0,QN,S,K.k6,K.kl,UC]);exact Uq.mp (QT Subtype.val (R ⟨_,d⟩))
 rcases K.kh.mp hf with ⟨k,hk⟩;let c:Id (z3 16):=A.add (Id.t k);let s:ℕ:=r+k;let m:ℕ:=c.n;let N:ℕ:=m+s;have hn:IE (c.pullback g) (Id.t s):=hk.trans (IE.triv_add r k);rcases hn.exists_glConj with ⟨hb,h4⟩;let a:G2 (ze 32) N:=hb;let h:J2 N:=z0 (0:J2 m) (1:J2 s);have h7:∀ v:ze 32,a.val v*z0 (c.P (g v)) (0:J2 s)*a.inv v=h:=fun v=>h4 v
 let W:G2 (ze 32×J0) (N+N):=G2.whiteheadHomotopy a;let b:Ja (O (N+N)) (O (N+N)) J:=z0 h (0:J2 N);have i:b*b=b:=(by dsimp only[b,h];rw[zD,zD];simp)
 let U:C(z3 16,Ja (O (N+N)) (O (N+N)) J):=⟨fun y=>z0 (z0 (c.P y) (0:J2 s)) (0:J2 N),
   zJ (zJ c.P.continuous Jh) Jh⟩
 let hg:C(ze 32×J0,Ja (O (N+N)) (O (N+N)) J):=⟨fun q=>W.inv q*b*W.val q,
   zb (zb W.inv.continuous Jh) W.val.continuous⟩
 have V:∀ v:ze 32,W.inv (v,0)=1:=fun v=>by
  have Q:W.val (v,0)=1:=G2.whiteheadHomotopy_zero a v
  calc
   W.inv (v,0)=W.inv (v,0)*W.val (v,0):=by rw[Q,Us]
   _ = 1:=W.inv_mul (v,0)
 let D:C(zh 32,Ja (O (N+N)) (O (N+N)) J):=
  yT (const _ b) hg (fun v=>by
   change b=W.inv (v,0)*b*W.val (v,0)
   rw[G2.whiteheadHomotopy_zero a v,V v,Ut,Us])
 have h8:∀(w:zh 32) (hw:w∈ze 32),D w=U (g ⟨w,hw⟩):=fun w hw=>by
  dsimp only[D];rw[v4];let v:ze 32:=⟨w,hw⟩;have hc:W.val (v,1)=z0 (a.val v) (a.inv v):=G2.whiteheadHomotopy_one a v
  have h2:W.inv (v,1)=z0 (a.inv v) (a.val v):=by
   have hh:W.val (v,1)*z0 (a.inv v) (a.val v)=1:=by rw[hc,zD,a.mul_inv,a.inv_mul,wu]
   calc
     W.inv (v,1)=W.inv (v,1)*(W.val (v,1)*z0 (a.inv v) (a.val v)):=by rw[hh,Us]
     _ = z0 (a.inv v) (a.val v):=by rw[<- JB,W.inv_mul,Ut]
  change W.inv (v,1)*b*W.val (v,1)=z0 (z0 (c.P (g v)) 0) 0;rw[hc,h2];dsimp only[b];rw[zD,zD,Uw,Ux];congr 1
  calc
   a.inv v*h*a.val v
     = a.inv v*(a.val v*z0 (c.P (g v)) 0*a.inv v)*a.val v:=by rw[<- h7 v]
   _ = (a.inv v*a.val v)*z0 (c.P (g v)) 0*(a.inv v*a.val v):=by simp only[JB]
   _ = z0 (c.P (g v)) 0:=by rw[a.inv_mul,Ut,Us]
 let AX:Id (qy g):=
  ⟨N+N,kc g U D h8,fun p=>by
   rcases Q9 p with ⟨q,rfl⟩
   cases q with
   | inl y=>
     change U y*U y=U y;dsimp only[U,coe_mk];rw[zD,zD,c.idem y,Uw,Uw]
   | inr w=>
     change D w*D w=D w;dsimp only[D]
     by_cases hw:‖(w:z7 32)‖<=(1/2:J1)
     . rw[w4 _ _ _ w hw];exact i
     . have hd:(1/2:J1)<=‖(w:z7 32)‖:=Ui hw
       rw[yw _ _ _ w hd]
       let q:ze 32×J0:=
        (yh w hd,⟨2*‖w.1‖-1,⟨by linarith,by linarith [zN w]⟩⟩)
       change(W.inv q*b*W.val q)*(W.inv q*b*W.val q)=W.inv q*b*W.val q
       calc
        (W.inv q*b*W.val q)*(W.inv q*b*W.val q)
          = W.inv q*b*(W.val q*W.inv q)*b*W.val q:=by simp only[JB]
        _ = W.inv q*(b*b)*W.val q:=by rw[W.mul_inv,Us];simp only[JB]
        _ = W.inv q*b*W.val q:=by rw[i]⟩
 have M:AX.pullback (zl g)=((c.add (Id.zm s)).add (Id.zm N)):=rfl;have E:K.l (zl g) (K.e AX-(s:K (qy g)))=u.1:=(by rw[QN,QS,K.k8,M,K.k2,K.k2,K.k3,K.k3,Uu,Uu];dsimp only[c,s];rw[K.k2,K.k6,U4,he];ring);have hi:K.e AX-(s:K (qy g))∈K.N (qy g) (qZ g):=(by rw[K.k0];have h1:=QT (K.k1 (z9 16)) E;rw[K.kd] at h1;exact h1.trans (K.k0.mp u.2));exact ⟨⟨K.e AX-(s:K (qy g)),hi⟩,Q6 E⟩
lemma z07 (g:C(ze 32,z3 16)):Injective (K.k5 (wd g) (vO g)):=by
 intro lk ll lm
 suffices h0:∀ w:K.N (z3 32) (z9 32),K.k5 (wd g) (vO g) w=0->w=0 by
  exact Uq.mp (h0 (lk-ll) (by rw[QN,lm,UC]))
 intro w lw;let h9:zE (ze 32):=za (ze 32) xX
 have hH:zf 32 (by omega) h9=z9 32:=
  qm (by omega) xX vu
 let _:J7 (zE (ze 32)):=w6 (kV 32);let eB:=y3 (zf 32 (by omega)) hH;let wQ:K.N (zE (ze 32)) h9:=eB w
 suffices lh:wQ=0 by exact eB.injective (by rw[QP];exact lh)
 have hF:K.l (wc g) wQ.1=0:=by have h1:K.l (wd g) w.1=0:=QT Subtype.val lw;dsimp only[wQ,eB,x6,wd] at h1 ⊢;change K.l (wc g) (K.l (z01 (zf 32 (by omega))) w.1)=0;rw[<- Q7,<- K.o];exact h1
 rcases K.ki wQ.1 with ⟨A,r,l5⟩;have lE:K.k1 h9 (K.e A)=r:=(by have ld:K.k1 h9 wQ.1=0:=K.k0.mp wQ.2;rw[l5,QN,K.kl,Uq] at ld;exact ld);let ρ:C(zh 32,zh 32):=yT (Jd (zh 32)) ⟨fun p=>p.1.1,Ji.comp Jj⟩ (fun _=>rfl);have hg:∀(v:zh 32) (hv:v∈ze 32),ρ v=v:=fun v hv=>v4 _ _ _ v hv
 have hY:∀(v:zh 32) (hv:‖(v:z7 32)‖<=(1/2:J1)),
    ρ v=⟨(2:J1)•v.1,by
      rw[Qz,QA,QB,Qq (by norm_num:(0:J1)<=2)]
      linarith⟩:=fun v hv=>w4 _ _ _ v hv
 have hR:∀(v:zh 32) (hge:(1/2:J1)<=‖(v:z7 32)‖),ρ v=(yh v hge).1:=fun v hge=>yw _ _ _ v hge
 let hp:C(zE (ze 32),zE (ze 32)):=
  qx ((za (ze 32)).comp ρ) (fun x hx y hy=>by
    change za (ze 32) (ρ x)=za (ze 32) (ρ y)
    rw[hg x hx,hg y hy];exact zp hx hy)
 have hI:K.l hp=RingHom.id _:=by
  have he:∀ q:zh 32×J0,
      (1-q.2.1)•q.1.1+q.2.1•(ρ q.1).1∈closedBall (0:z7 32) 1:=fun⟨v,t⟩=>by
    rw[Qz,QA]
    calc
      ‖(1-t.1)•v.1+t.1•(ρ v).1‖
        <= ‖(1-t.1)•v.1‖+‖t.1•(ρ v).1‖:=norm_add_le _ _
      _ = (1-t.1)*‖v.1‖+t.1*‖(ρ v).1‖:=by
          rw[QB,QB,Qq (by linarith [t.2.2]),Qq t.2.1]
      _<=(1-t.1)*1+t.1*1:=by
          nlinarith [zN v,zN (ρ v),t.2.1,t.2.2]
      _ = 1:=by ring
  let hC:C(zh 32×J0,zE (ze 32)):=(za (ze 32)).comp
      ⟨fun q=>⟨(1-q.2.1)•q.1.1+q.2.1•(ρ q.1).1,he q⟩,
        (((Jh.sub (Ji.comp Jk)).smul (Ji.comp Jj)).add ((Ji.comp Jk).smul (Ji.comp (ρ.continuous.comp Jj)))).subtype_mk he⟩
  have hh:Surjective ((za (ze 32)).prodMap (Jd J0)):=
    fun⟨q,t⟩=>by rcases Q9 q with ⟨v,rfl⟩;exact ⟨(v,t),rfl⟩
  have hS:Topology.IsQuotientMap ((za (ze 32)).prodMap (Jd J0)):=((za (ze 32)).prodMap (Jd J0)).continuous.isClosedMap.isQuotientMap
      ((za (ze 32)).prodMap (Jd J0)).continuous hh
  let hD:zE (ze 32)×J0->zE (ze 32):=fun p=>hC (hh p).choose
  have hu:∀ q:zh 32×J0,hD (za (ze 32) q.1,q.2)=hC q:=fun⟨v,t⟩=>by
    dsimp only[hD];set q':=(hh (za (ze 32) v,t)).choose;have hP:(za (ze 32) q'.1,q'.2)=(za (ze 32) v,t):=(hh (za (ze 32) v,t)).choose_spec;have ht:q'.2=t:=QT Prod.snd hP;rcases(zx (ze 32)).mp (QT Prod.fst hP) with hv | ⟨h1,h2⟩
    . have lc:q'=(v,t):=QV hv ht;change hC q'=hC (v,t);rw[lc]
    . have lo:(⟨(1-q'.2.1)•q'.1.1+q'.2.1•(ρ q'.1).1,he q'⟩:zh 32)=q'.1:=by
        apply Q6;dsimp only;rw[hg q'.1 h1,<- QK];simp
      have lp:(⟨(1-t.1)•v.1+t.1•(ρ v).1,he (v,t)⟩:zh 32)=v:=(by apply Q6;dsimp only;rw[hg v h2,<- QK];simp);change za (ze 32) ⟨(1-q'.2.1)•q'.1.1+q'.2.1•(ρ q'.1).1,he q'⟩=za (ze 32) ⟨(1-t.1)•v.1+t.1•(ρ v).1,he (v,t)⟩;rw[lo,lp];exact zp h1 h2
  let H:C(zE (ze 32)×J0,zE (ze 32)):=
    ⟨hD,hS.continuous_iff.mpr (by convert hC.continuous using 1;funext q;exact hu q)⟩
  have lq:∀ q,H (q,0)=Jd _ q:=fun q=>by rcases Q9 q with ⟨v,rfl⟩;change hD (za (ze 32) v,(0:J0))=za (ze 32) v;rw[hu (v,0)];change za (ze 32) _ = za (ze 32) v;congr 1;apply Q6;change(1-(0:J1))•v.1+(0:J1)•(ρ v).1=v.1;simp
  have lr:∀ q,H (q,1)=hp q:=fun q=>by rcases Q9 q with ⟨v,rfl⟩;change hD (za (ze 32) v,(1:J0))=za (ze 32) (ρ v);rw[hu (v,1)];change za (ze 32) _ = za (ze 32) (ρ v);congr 1;apply Q6;change(1-(1:J1))•v.1+(1:J1)•(ρ v).1=(ρ v).1;simp
  have hZ:K.l (Jd _)=K.l hp:=K.km H lq lr;rw[K.kf] at hZ;exact hZ.symm
 have li:K.e (A.pullback (wc g))=K.e (Id.t r):=by rw[l5,QN,K.k8,QS,Uq] at hF;rw[K.k6];exact hF
 rcases K.kh.mp li with ⟨k,hk⟩;let U:Id (zE (ze 32)):=A.add (Id.t k);let s:ℕ:=r+k;let m:ℕ:=U.n;let N:ℕ:=m+s;have ls:IE (U.pullback (wc g)) (Id.t s):=hk.trans (IE.triv_add r k);rcases ls.exists_glConj with ⟨G0,lz⟩;let G:G2 (qy g) N:=G0;let f:J2 N:=z0 (0:J2 m) (1:J2 s);have hG:∀ p:qy g,G.val p*z0 (U.P (wc g p)) (0:J2 s)*G.inv p=f:=fun p=>lz p
 let V:J2 N:=G.val (qZ g);let d:J2 N:=G.inv (qZ g)
 let ho:Id (zE (ze 32)):=⟨N,⟨fun q=>V*z0 (U.P q) (0:J2 s)*d,
    zb (zb Jh (zJ U.P.continuous Jh)) Jh⟩,
   fun q=>by
     change(V*z0 (U.P q) 0*d)*(V*z0 (U.P q) 0*d)=_
     calc
       (V*z0 (U.P q) 0*d)*(V*z0 (U.P q) 0*d)
         = V*z0 (U.P q) 0*(d*V)*z0 (U.P q) 0*d:=by simp only[JB]
       _ = V*(z0 (U.P q) 0*z0 (U.P q) 0)*d:=by rw[G.inv_mul,Us];simp only[JB]
       _ = V*z0 (U.P q) 0*d:=by rw[zD,U.idem q,Uw]⟩
 have hz:ho.P h9=f:=hG (qZ g)
 have l0:K.e ho=K.e U:=by
  have hU:IE ho (U.add (Id.zm s)):=
    IE.og rfl ⟨const _ V,const _ d,fun _=>G.mul_inv _,fun _=>G.inv_mul _⟩ (fun q=>by
      simp only[JM];change z0 (U.P q) 0=d*(V*z0 (U.P q) 0*d)*V
      calc
        z0 (U.P q) 0=(d*V)*z0 (U.P q) 0*(d*V):=by rw[G.inv_mul,Ut,Us]
        _ = d*(V*z0 (U.P q) 0*d)*V:=by simp only[JB])
  rw[K.T hU,K.k2,K.k3,Uu]
 let c:G2 (qy g) N:=G.mul ⟨const _ d,const _ V,fun _=>G.inv_mul _,fun _=>G.mul_inv _⟩
 have hq:∀ p:qy g,c.val p*ho.P (wc g p)*c.inv p=f:=fun p=>by
  change(G.val p*d)*(V*z0 (U.P (wc g p)) 0*d)*(V*G.inv p)=f
  calc
    _ = G.val p*(d*V)*z0 (U.P (wc g p)) 0*(d*V)*G.inv p:=by simp only[JB]
    _ = f:=by rw[G.inv_mul,Us,Us];exact hG p
 have hd:∀ y:z3 16,c.val (zl g y)*f=f*c.val (zl g y):=fun y=>by
  have h1:=hq (zl g y);rw[show wc g (zl g y)=h9 from rfl,hz] at h1
  calc
    c.val (zl g y)*f=(c.val (zl g y)*f*c.inv (zl g y))*c.val (zl g y):=by simp only[JB,c.inv_mul,Us]
    _ = f*c.val (zl g y):=by rw[h1]
 have hj:∀ y:z3 16,c.inv (zl g y)*f=f*c.inv (zl g y):=fun y=>by
  calc
    c.inv (zl g y)*f=c.inv (zl g y)*(f*c.val (zl g y))*c.inv (zl g y):=by simp only[JB,c.mul_inv,Us]
    _ = (c.inv (zl g y)*c.val (zl g y))*f*c.inv (zl g y):=by rw[<- hd y];simp only[JB]
    _ = f*c.inv (zl g y):=by rw[c.inv_mul,Ut]
 have h3:∀ M:J2 N,M*f=f*M->M=z0 (Je fun i j=>M (J3 (inl i)) (J3 (inl j)))
      (Je fun i j=>M (J3 (inr i)) (J3 (inr j))):=fun M hM=>by
  have hL:∀ u v:O N,f u v=match J3.symm u,J3.symm v with
      | inr a,inr b=>(1:J2 s) a b | _,_=>0:=fun u v=>by
    dsimp only[f];rw[zi];cases J3.symm u <;> cases J3.symm v <;> rfl
  ext u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v;rw[zi,JX,JX];rcases su with i | i <;> rcases sv with j | j
  . rfl
  . have h:=QU (QU hM (J3 (inl i))) (J3 (inr j));rw[JC,JC,<- J3.sum_comp,<- J3.sum_comp,Qo,Qo] at h;simpa[hL,JF] using h
  . have h:=QU (QU hM (J3 (inr i))) (J3 (inl j));rw[JC,JC,<- J3.sum_comp,<- J3.sum_comp,Qo,Qo] at h;simpa[hL,JF] using h.symm
  . rfl
 have ha:∀ y,(Je fun i j:O m=>c.val (zl g y) (J3 (inl i)) (J3 (inl j)))*(Je fun i j:O m=>c.inv (zl g y) (J3 (inl i)) (J3 (inl j)))=1/\(Je fun i j:O m=>c.inv (zl g y) (J3 (inl i)) (J3 (inl j)))*(Je fun i j:O m=>c.val (zl g y) (J3 (inl i)) (J3 (inl j)))=1/\(Je fun i j:O s=>c.val (zl g y) (J3 (inr i)) (J3 (inr j)))*(Je fun i j:O s=>c.inv (zl g y) (J3 (inr i)) (J3 (inr j)))=1/\(Je fun i j:O s=>c.inv (zl g y) (J3 (inr i)) (J3 (inr j))) *
      (Je fun i j:O s=>c.val (zl g y) (J3 (inr i)) (J3 (inr j)))=1:=fun y=>by
  have l1:=c.mul_inv (zl g y);rw[h3 _ (hd y),h3 _ (hj y),zD] at l1;have l2:=c.inv_mul (zl g y);rw[h3 _ (hj y),h3 _ (hd y),zD] at l2
  exact ⟨by ext i j;simpa[zi,JF] using QU (QU l1 (J3 (inl i))) (J3 (inl j)),
    by ext i j;simpa[zi,JF] using QU (QU l2 (J3 (inl i))) (J3 (inl j)),
    by ext i j;simpa[zi,JF] using QU (QU l1 (J3 (inr i))) (J3 (inr j)),
    by ext i j;simpa[zi,JF] using QU (QU l2 (J3 (inr i))) (J3 (inr j))⟩
 have hQ:∀ {k:ℕ}(emb:O k->O N) (F:C(qy g,J2 N)),
    Continuous (fun y:z3 16=>Je fun i j:O k=>F (zl g y) (emb i) (emb j)):=fun emb F=>by
  rw[z2];intro i j;exact(z2.mp (F.continuous.comp (zl g).continuous)) _ _
 let g1:G2 (z3 16) m:=⟨⟨_,hQ (fun i=>J3 (inl i)) c.val⟩,⟨_,hQ (fun i=>J3 (inl i)) c.inv⟩,
   fun y=>(ha y).1,fun y=>(ha y).2.1⟩
 let g2:G2 (z3 16) s:=⟨⟨_,hQ (fun i=>J3 (inr i)) c.val⟩,⟨_,hQ (fun i=>J3 (inr i)) c.inv⟩,
   fun y=>(ha y).2.2.1,fun y=>(ha y).2.2.2⟩
 rcases jJ g1 with ⟨Q,hE,l6,l7⟩;rcases jJ g2 with ⟨W,hw,l8,l9⟩
 let h5:O ((m+s)+(Q+W))≃ O ((m+Q)+(s+W)):=(J3.symm.trans (sumCongr J3.symm J3.symm)).trans <| (Equiv.mk (α:=(O m ⊕ O s) ⊕ (O Q ⊕ O W)) (β:=(O m ⊕ O Q) ⊕ (O s ⊕ O W))
      (fun s=>match s with
        | inl (inl a)=>inl (inl a) | inl (inr b)=>inr (inl b)
        | inr (inl a)=>inl (inr a) | inr (inr b)=>inr (inr b))
      (fun s=>match s with
        | inl (inl a)=>inl (inl a) | inl (inr a)=>inr (inl a)
        | inr (inl b)=>inl (inr b) | inr (inr b)=>inr (inr b))
      (fun s=>by rcases s with (a | b) | (a | b) <;> rfl)
      (fun s=>by rcases s with (a | b) | (a | b) <;> rfl)).trans
      ((sumCongr J3 J3).trans J3)
 let h8:Id (zE (ze 32)):=ho.add ((Id.zm Q).add (Id.t W));let E (M:Ja (O ((m+s)+(Q+W))) (O ((m+s)+(Q+W))) J):=reindex h5 h5 M;have h4:∀ A B,E A*E B=E (A*B):=fun A B=>by ext i j;simp only[E,JM,JL,JC];exact h5.symm.sum_comp (fun x=>A (h5.symm i) x*B x (h5.symm j))
 have hl:E 1=1:=by ext i j;simp[E,JM,JF]
 have hr:∀(A1:J2 m) (A2:J2 s) (B1:J2 Q) (B2:J2 W),E (z0 (z0 A1 A2) (z0 B1 B2))=
      z0 (z0 A1 B1) (z0 A2 B2):=fun A1 A2 B1 B2=>by
  ext u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v;rcases su with u1 | u1 <;> rcases sv with v1 | v1 <;>
  . obtain⟨lC,rfl⟩:=J3.surjective u1;obtain⟨lD,rfl⟩:=J3.surjective v1
    rcases lC with a | b <;> rcases lD with a' | b' <;>
      simp only[E,h5,Yo,JZ,Yp,JX,VW,Vc,Vd,Equiv.coe_fn_symm_mk,JM,JL,zi]
 let hb:Id (zE (ze 32)):=⟨(m+Q)+(s+W),
   ⟨fun q=>E (h8.P q),zM h5 h5 h8.P.continuous⟩,
   fun q=>(h4 _ _).trans (QT E (h8.idem q))⟩
 let Q':Ja (O ((m+Q)+(s+W))) (O ((m+Q)+(s+W))) J:=z0 (0:Ja (O (m+Q)) (O (m+Q)) J) (1:Ja (O (s+W)) (O (s+W)) J)
 have hN:E (z0 f (z0 (0:J2 Q) (1:J2 W)))=Q':=by
  dsimp only[f,Q'];rw[hr];congr 1
  . ext u v;obtain⟨su,rfl⟩:=J3.surjective u;obtain⟨sv,rfl⟩:=J3.surjective v;rw[zi,JX,JX];cases su <;> cases sv <;> rfl
  . exact wu
 have lf:hb.P h9=Q':=by change E (z0 (ho.P h9) (z0 0 1))=Q';rw[hz,hN]
 let S:G2 (qy g) ((m+s)+(Q+W)):=c.directSum (G2.Z2 (Q+W))
 let z:G2 (qy g) ((m+Q)+(s+W)):=⟨⟨fun p=>E (S.val p),zM h5 h5 S.val.continuous⟩,
   ⟨fun p=>E (S.inv p),zM h5 h5 S.inv.continuous⟩,
   fun p=>by change E (S.val p)*E (S.inv p)=1;rw[h4,S.mul_inv,hl],
   fun p=>by change E (S.inv p)*E (S.val p)=1;rw[h4,S.inv_mul,hl]⟩
 have hs:∀ p:qy g,z.val p*hb.P (wc g p)*z.inv p=Q':=fun p=>by
  let M:Ja (O ((m+s)+(Q+W))) (O ((m+s)+(Q+W))) J:=h8.P (wc g p);change E (S.val p)*E M*E (S.inv p)=Q';rw[h4 (S.val p) M,h4 _ (S.inv p)]
  have lj:S.val p*M*S.inv p=
      z0 f (z0 (0:J2 Q) (1:J2 W)):=by
    change z0 (c.val p) 1*z0 (ho.P (wc g p)) (z0 0 1)*z0 (c.inv p) 1=_;rw[zD,zD,Ut,Us,hq p]
  rw[lj,hN]
 let H:G2 (z3 16×J0) ((m+Q)+(s+W)):=hE.directSum hw;have l3:∀ y,H.val (y,0)=1:=fun y=>by change z0 (hE.val (y,0)) (hw.val (y,0))=1;rw[l6 y,l8 y,wu]
 have hT:∀ y,H.inv (y,0)=1:=fun y=>by calc H.inv (y,0)=H.inv (y,0)*H.val (y,0):=by rw[l3 y,Us]
            _ = 1:=H.inv_mul (y,0)
 have l4:∀ y,H.val (y,1)=z.val (zl g y):=fun y=>by change z0 (hE.val (y,1)) (hw.val (y,1))=E (z0 (c.val (zl g y)) 1);rw[l7 y,l9 y,h3 _ (hd y),show(1:Ja (O (Q+W)) (O (Q+W)) J)=z0 (1:J2 Q) (1:J2 W) from wu.symm,hr];rfl
 have hV:∀ q,H.inv q*Q'*H.val q=Q':=fun q=>by change z0 (hE.inv q) (hw.inv q)*z0 0 1*z0 (hE.val q) (hw.val q)=z0 0 1;rw[zD,zD,Uw,Ux,Us,hw.inv_mul]
 let R:C(zh 32,Ja (O ((m+Q)+(s+W))) (O ((m+Q)+(s+W))) J):=yT (z.val.comp (qV g))
    ⟨fun q=>H.inv (g q.1,q.2)*z.val (zl g (g q.1)),
      zb (H.inv.continuous.comp ((g.continuous.comp Jj).prodMk Jk))
        (z.val.continuous.comp ((zl g).continuous.comp (g.continuous.comp Jj)))⟩
    (fun v=>by change z.val (qV g v.1)=H.inv (g v,0)*z.val (zl g (g v));rw[wm g v.1 v.2,hT,Ut])
 let D:C(zh 32,Ja (O ((m+Q)+(s+W))) (O ((m+Q)+(s+W))) J):=yT (z.inv.comp (qV g))
    ⟨fun q=>z.inv (zl g (g q.1))*H.val (g q.1,q.2),
      zb (z.inv.continuous.comp ((zl g).continuous.comp (g.continuous.comp Jj)))
        (H.val.continuous.comp ((g.continuous.comp Jj).prodMk Jk))⟩
    (fun v=>by change z.inv (qV g v.1)=z.inv (zl g (g v))*H.val (g v,0);rw[wm g v.1 v.2,l3,Us])
 have hm:∀ v:zh 32,v∈ze 32->R v=1:=fun v hv=>by dsimp only[R];rw[v4];change H.inv (g ⟨v,hv⟩,1)*z.val (zl g (g ⟨v,hv⟩))=1;rw[<- l4,H.inv_mul]
 have hn:∀ v:zh 32,v∈ze 32->D v=1:=fun v hv=>by dsimp only[D];rw[v4];change z.inv (zl g (g ⟨v,hv⟩))*H.val (g ⟨v,hv⟩,1)=1;rw[l4,z.inv_mul]
 let GQ:G2 (zE (ze 32)) ((m+Q)+(s+W)):=⟨qx R (fun x hx y hy=>(hm x hx).trans (hm y hy).symm),
   qx D (fun x hx y hy=>(hn x hx).trans (hn y hy).symm),
   fun q=>by
     rcases Q9 q with ⟨v,rfl⟩;change R v*D v=1
     by_cases hv:‖(v:z7 32)‖<=(1/2:J1)
     . dsimp only[R,D];rw[w4 _ _ _ v hv,w4 _ _ _ v hv];exact z.mul_inv _
     . have hge:=Ui hv;dsimp only[R,D];rw[yw _ _ _ v hge,yw _ _ _ v hge]
       let y':=g (yh v hge);let t':J0:=⟨2*‖v.1‖-1,⟨by linarith,by linarith [zN v]⟩⟩;change(H.inv (y',t')*z.val (zl g y'))*(z.inv (zl g y')*H.val (y',t'))=1
       calc
         _ = H.inv (y',t')*(z.val (zl g y')*z.inv (zl g y'))*H.val (y',t'):=by simp only[JB]
         _ = 1:=by rw[z.mul_inv,Us,H.inv_mul],
   fun q=>by
     rcases Q9 q with ⟨v,rfl⟩;change D v*R v=1
     by_cases hv:‖(v:z7 32)‖<=(1/2:J1)
     . dsimp only[R,D];rw[w4 _ _ _ v hv,w4 _ _ _ v hv];exact z.inv_mul _
     . have hge:=Ui hv;dsimp only[R,D];rw[yw _ _ _ v hge,yw _ _ _ v hge]
       let y':=g (yh v hge);let t':J0:=⟨2*‖v.1‖-1,⟨by linarith,by linarith [zN v]⟩⟩;change(z.inv (zl g y')*H.val (y',t'))*(H.inv (y',t')*z.val (zl g y'))=1
       calc
         _ = z.inv (zl g y')*(H.val (y',t')*H.inv (y',t'))*z.val (zl g y'):=by simp only[JB]
         _ = 1:=by rw[H.mul_inv,Us,z.inv_mul]⟩
 have hB:IE (hb.pullback hp) ((Id.zm (m+Q)).add (Id.t (s+W))):=by
  refine IE.og rfl GQ.symm (fun q=>by
    simp only[JM];rcases Q9 q with ⟨v,rfl⟩
    by_cases hv:‖(v:z7 32)‖<=(1/2:J1)
    . change Q'=R v*hb.P (za (ze 32) (ρ v))*D v;rw[hY v hv];dsimp only[R,D];rw[w4 _ _ _ v hv,w4 _ _ _ v hv];exact(hs (qV g _)).symm
    . have hge:=Ui hv
      change Q'=R v*hb.P (za (ze 32) (ρ v))*D v;rw[hR v hge];dsimp only[R,D];rw[yw _ _ _ v hge,yw _ _ _ v hge];have lv:za (ze 32) (yh v hge).1=h9:=zp (yh v hge).2 vu;let y':=g (yh v hge);let t':J0:=⟨2*‖v.1‖-1,⟨by linarith,by linarith [zN v]⟩⟩;change Q'=(H.inv (y',t')*z.val (zl g y'))*hb.P (za (ze 32) (yh v hge).1)*(z.inv (zl g y')*H.val (y',t'));rw[lv];symm
      calc
        (H.inv (y',t')*z.val (zl g y'))*hb.P h9*(z.inv (zl g y')*H.val (y',t'))
          = H.inv (y',t')*(z.val (zl g y')*hb.P (wc g (zl g y'))*z.inv (zl g y'))*H.val (y',t'):=by simp only[JB];rfl
        _ = Q':=by rw[hs,hV])
 have h7:K.e hb=(s+W:K (zE (ze 32))):=by
  rw[show K.e hb=K.e (hb.pullback hp) by rw[<- K.k8,hI,Q8],
    K.T hB,K.k2,K.k3,K.k6,Uv,U4]
 have hJ:K.e hb=K.e h8:=(K.T (IE.op h5 fun q i j=>by
  exact congrArg₂ (h8.P q) (h5.symm_apply_apply i).symm (h5.symm_apply_apply j).symm)).symm
 rw[hJ] at h7;dsimp only[h8] at h7;rw[K.k2,K.k2,K.k3,K.k6,Uv,l0] at h7;dsimp only[U,s] at h7;rw[K.k2,K.k6,U4] at h7;apply Q6;change wQ.1=0;rw[l5];linear_combination h7
end
section
open scoped Matrix
abbrev mC {A B:Type}[J5 A][J5 B](h:A ≃ₜ B):C(A,B):=⟨h,h.continuous⟩
def q5 (y:z7 17):z7 16:=WithLp.toLp 2 (fun j:O 16=>y j.castSucc)
lemma jD (y:z7 17) (j:O 16):q5 y j=y j.castSucc:=rfl
lemma vs (y:z7 17):yc (q5 y) (y (last 16))=y:=by
 ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 . exact y6 _ _
 . exact yM _ _ j
lemma wH (y:z7 17):‖q5 y‖^2+(y (last 16))^2=‖y‖^2:=by rw[<- yI,vs]
lemma xN:Continuous q5:=(Jz 2 (fun _:O 16=>J1)).comp (Jm fun j=>(Jn j.castSucc).comp (JA 2 (fun _:O 17=>J1)))
def v6:z3 16:=
 ⟨yc 0 (-1),by
  rw[Qy,QA];have a:‖yc 0 (-1)‖^2=1:=(by rw[yI];norm_num)
  nlinarith [QC (yc 0 (-1))]⟩
lemma v7:((z9 16:z3 16):z7 17) (last 16)=1:=by have h:((z9 16:z3 16):z7 17) (last 16)=(PiLp.single 2 (last 16) (1:J1):z7 17) (last 16):=rfl;rw[h,QZ];simp
lemma xG:q5 ((z9 16:z3 16):z7 17)=0:=by ext j;change(PiLp.single 2 (last 16) (1:J1):z7 17) j.castSucc=0;rw[QZ,Ue (Fin.castSucc_ne_last j)]
lemma v8:((z9 16:z3 16):z7 17)=yc 0 1:=by rw[<- vs ((z9 16:z3 16):z7 17),xG,v7]
lemma z02:((v6:z3 16):z7 17) (last 16)=-1:=y6 0 (-1)
def qH:C(z3 16,z3 16):=by
 have a:∀ y:z3 16,yc (q5 y.1) (- y.1 (last 16))∈sphere (0:z7 17) 1:=fun y=>by rw[Qy,QA];have b:‖yc (q5 y.1) (- y.1 (last 16))‖^2=1:=(by rw[yI,neg_sq,wH,y0]);nlinarith [QC (yc (q5 y.1) (- y.1 (last 16)))]
 exact ⟨fun y=>⟨yc (q5 y.1) (- y.1 (last 16)),a y⟩,
  (jc (xN.comp Ji) (((Jn (last 16)).comp ((JA 2 (fun _:O 17=>J1)).comp Ji)).neg)).subtype_mk a⟩
lemma vb (y:z3 16):(qH y:z7 17)=yc (q5 y.1) (- y.1 (last 16)):=rfl
lemma x3:qH.comp qH=Jd (z3 16):=by
 apply Q1;intro y;apply Q6;ext i;change(qH (qH y):z7 17) i=y.1 i;rw[vb,vb];refine Fin.lastCases ?_ (fun j=>?_) i
 . rw[y6,y6,UE]
 . rw[yM,jD,yM,jD]
lemma kr:qH (z9 16)=v6:=by apply Q6;rw[vb,xG,v7];rfl
lemma ji (u:K (z3 16)) (b a:z3 16):K.k1 b u=K.k1 a u:=by
 have g:∀ y:z3 16,K.k1 y u=K.k1 (z9 16) u:=fun y=>by
  rcases Q9 ((qb 15).symm y) with ⟨⟨d,j⟩,n⟩
  have c:∀ s:J0,(1-s.1)*d.1∈J0:=fun s=>
   ⟨Um (by linarith [s.2.2]) d.2.1,mul_le_one₀ (by linarith [s.2.1]) d.2.1 d.2.2⟩
  let i:C(J0,z3 16):=⟨fun s=>qb 15 (yk (⟨(1-s.1)*d.1,c s⟩,j)),
    (qb 15).continuous.comp (yk.continuous.comp ((((Jh.sub Ji).mul Jh).subtype_mk c).prodMk Jh))⟩
  have k:i 0=y:=by
   have h:(⟨(1-(0:J1))*d.1,c 0⟩:J0)=d:=
    Q6 (by change(1-(0:J1))*d.1=d.1;ring)
   change qb 15 ⟦(⟨(1-(0:J1))*d.1,c 0⟩,j)⟧=y;rw[h,n,(qb 15).apply_symm_apply]
  have m:i 1=z9 16:=by
   have h:(⟨(1-(1:J1))*d.1,c 1⟩:J0)=0:=
    Q6 (by change(1-(1:J1))*d.1=0;ring)
   change qb 15 (yk (⟨(1-(1:J1))*d.1,c 1⟩,j))=z9 16;rw[h];exact wt 15 j
  let H:C(Unit×J0,z3 16):=⟨fun q=>i q.2,i.continuous.comp Jk⟩;have p:K.l (const Unit y)=K.l (const Unit (z9 16)):=K.km H (fun _=>k) (fun _=>m);exact QT K.k4 (QT (fun f=>f u) p)
 exact(g b).trans (g a).symm
def qI:C(z3 16,z3 16):=by
 let A:Set (z3 16):={y | (0:J1)<=y.1 (last 16)};let B:Set (z3 16):={y | y.1 (last 16)<=(0:J1)};have v:Jc A:=Ub Jh ((Jn (last 16)).comp ((JA 2 (fun _:O 17=>J1)).comp Ji));have w:Jc B:=Ub ((Jn (last 16)).comp ((JA 2 (fun _:O 17=>J1)).comp Ji)) Jh
 let c (y:z3 16):z7 17:=if y.1 (last 16)<=0 then
    yc ((2*sqrt (- y.1 (last 16))/sqrt (1-y.1 (last 16)))•q5 y.1)
     (1+2*y.1 (last 16))
  else
    (z9 16:z3 16).1
 have j:∀ y:z3 16,y.1 (last 16)<=0->‖yc ((2*sqrt (- y.1 (last 16))/sqrt (1-y.1 (last 16)))•q5 y.1)
     (1+2*y.1 (last 16))‖=1:=fun y R=>by
  set z:=y.1 (last 16);have q:0<1-z:=(by linarith);have r:‖q5 y.1‖^2=1-z^2:=(by linarith [wH y.1,y0 y])
  have x:‖yc ((2*sqrt (- z)/sqrt (1-z))•q5 y.1) (1+2*z)‖^2=1:=by
    rw[yI,QB,Uo,Qu,sq_abs,div_pow,Uo,
     Qr (by linarith:0 <=-z),Qr q.le,r]
    have E:1-z≠0:=q.ne';field_simp;ring
  nlinarith [QC (yc ((2*sqrt (- z)/sqrt (1-z))•q5 y.1) (1+2*z))]
 have m:∀ y:z3 16,c y∈sphere (0:z7 17) 1:=fun y=>by
  dsimp only[c];split_ifs with h
  . rw[Qy,QA];exact j y h
  . exact(z9 16).2
 have s:∀ a:A,c a.1=(z9 16:z3 16).1:=fun a=>by
  dsimp only[c];split_ifs with h
  . have u:a.1.1 (last 16)=0:=Uh h a.2;rw[u,UF,Real.sqrt_zero,Uw,zero_div,QH,Uu,v8]
  . rfl
 have t:∀ b:B,c b.1=yc ((2*sqrt (- b.1.1 (last 16))/sqrt (1-b.1.1 (last 16)))•q5 b.1.1) (1+2*b.1.1 (last 16)):=fun b=>Ud b.2
 have n:Continuous (fun a:A=>c a.1):=Jh.congr fun a=>(s a).symm
 have p:Continuous (fun b:B=>c b.1):=by
  have d:Continuous (fun b:B=>b.1.1 (last 16)):=(Jn (last 16)).comp
     ((JA 2 (fun _:O 17=>J1)).comp (Ji.comp Ji))
  have k:∀ b:B,sqrt (1-b.1.1 (last 16))≠0:=fun b=>by have W:b.1.1 (last 16)<=0:=b.2;exact(Qt.mpr (by linarith)).ne'
  have f:Continuous (fun b:B=>2*sqrt (- b.1.1 (last 16))/sqrt (1-b.1.1 (last 16))):=(Jh.mul (Jt.comp d.neg)).div
     (Jt.comp (Jh.sub d)) k
  have g:Continuous (fun b:B=>(2*sqrt (- b.1.1 (last 16))/sqrt (1-b.1.1 (last 16)))•q5 b.1.1):=f.smul (xN.comp (Ji.comp Ji));exact(jc g (Jh.add (Jh.mul d))).congr fun b=>(t b).symm
 have i:Continuous c:=wO v w (fun y=>Uj 0 (y.1 (last 16))) n p;exact ⟨fun y=>⟨c y,m y⟩,i.subtype_mk m⟩
lemma jj (y:z3 16) (a:0<=y.1 (last 16)):qI y=z9 16:=by
 apply Q6;change(if y.1 (last 16)<=0 then _ else (z9 16:z3 16).1)=(z9 16:z3 16).1
 split_ifs with h
 . have b:y.1 (last 16)=0:=Uh h a;rw[b,UF,Real.sqrt_zero,Uw,zero_div,QH,Uu,v8]
 . rfl
lemma jk (y:z3 16) (a:y.1 (last 16)<=0):(qI y:z7 17)=yc ((2*sqrt (- y.1 (last 16))/sqrt (1-y.1 (last 16)))•q5 y.1) (1+2*y.1 (last 16)):=by
 change(if y.1 (last 16)<=0 then _ else _)=_
 rw[Ud a]
lemma kD:K.l qI=RingHom.id (K (z3 16)):=by
 have h:∀ p:z3 16×J0,
   0<‖(1-p.2.1)•p.1.1+p.2.1•(qI p.1).1‖:=fun⟨y,s⟩=>by
  have E:(7/16:J1)<=‖(1-s.1)•y.1+s.1•(qI y).1‖^2:=by
   set z:=y.1 (last 16);have m:‖q5 y.1‖^2=1-z^2:=(by linarith [wH y.1,y0 y]);have P:-1<=z/\z<=1:=by have t:z^2<=1:=(by nlinarith [Un ‖q5 y.1‖]);exact ⟨by nlinarith,by nlinarith⟩
   by_cases W:z<=0
   . set c:=2*sqrt (- z)/sqrt (1-z)
     have v:0<=c:=div_nonneg (Um (by norm_num) (Qs _)) (Qs _);have b:(qI y).1=yc (c•q5 y.1) (1+2*z):=jk y W;have w:c^2*‖q5 y.1‖^2+(1+2*z)^2=1:=(by have t:=y0 (qI y);rw[b,yI,QB,Uo,Qq v] at t;exact t)
     have f:‖(1-s.1)•y.1+s.1•(qI y).1‖^2=
       (1-s.1)^2+s.1^2+2*s.1*(1-s.1)*(c*‖q5 y.1‖^2+z*(1+2*z)):=by
      rw[q8,U3];have g:((1-s.1)•y.1+s.1•(qI y).1) (last 16)=(1-s.1)*z+s.1*(1+2*z):=(by change(1-s.1)*y.1 (last 16)+s.1*(qI y).1 (last 16)=_;rw[b,y6])
      have i:∑ j:O 16,(((1-s.1)•y.1+s.1•(qI y).1) j.castSucc)^2=
        ((1-s.1)+s.1*c)^2*‖q5 y.1‖^2:=by
       rw[q8,Qe];refine Qc rfl fun j _=>?_
       have x:((1-s.1)•y.1+s.1•(qI y).1) j.castSucc=((1-s.1)+s.1*c)*(q5 y.1 j):=(by change(1-s.1)*y.1 j.castSucc+s.1*(qI y).1 j.castSucc=_;rw[b,yM];change(1-s.1)*q5 y.1 j+s.1*(c*q5 y.1 j)=_;ring);rw[x,Uo]
      rw[g,i];nlinarith [m,w]
     have Q:-(1/8:J1)<=c*‖q5 y.1‖^2+z*(1+2*z):=(by have t:0<=c*‖q5 y.1‖^2:=Um v (Un _);nlinarith [Un (z+1/4)]);have R:s.1*(1-s.1)<=1/4:=(by nlinarith [Un (s.1-1/2)]);have k:0<=s.1*(1-s.1):=Um s.2.1 (by linarith [s.2.2]);rw[f];nlinarith
   . have u:0<=z:=Ui W
     have b:(qI y).1=yc 0 1:=by rw[jj y u,v8]
     have f:‖(1-s.1)•y.1+s.1•(qI y).1‖^2=
       (1-s.1)^2+s.1^2+2*s.1*(1-s.1)*z:=by
      rw[q8,U3];have g:((1-s.1)•y.1+s.1•(qI y).1) (last 16)=(1-s.1)*z+s.1:=(by change(1-s.1)*y.1 (last 16)+s.1*(qI y).1 (last 16)=_;rw[b,y6];ring)
      have i:∑ j:O 16,(((1-s.1)•y.1+s.1•(qI y).1) j.castSucc)^2=
        (1-s.1)^2*‖q5 y.1‖^2:=by
       rw[q8,Qe];refine Qc rfl fun j _=>?_
       have x:((1-s.1)•y.1+s.1•(qI y).1) j.castSucc=(1-s.1)*q5 y.1 j:=(by change(1-s.1)*y.1 j.castSucc+s.1*(qI y).1 j.castSucc=_;rw[b,yM];change(1-s.1)*q5 y.1 j+s.1*0=_;ring);rw[x,Uo]
      rw[g,i];nlinarith [m]
     have k:0<=s.1*(1-s.1):=Um s.2.1 (by linarith [s.2.2]);rw[f];nlinarith [Un (s.1-1/2)]
  nlinarith [QC ((1-s.1)•y.1+s.1•(qI y).1)]
 let a:C(z3 16×J0,z7 17):=⟨fun p=>(1-p.2.1)•p.1.1+p.2.1•(qI p.1).1,
   ((Jh.sub (Ji.comp Jk)).smul (Ji.comp Jj)).add
     ((Ji.comp Jk).smul (Ji.comp (qI.continuous.comp Jj)))⟩
 have d:∀ p:z3 16×J0,‖a p‖≠0:=fun p=>(h p).ne'
 have n:∀ p:z3 16×J0,
   ‖a p‖⁻¹•a p∈sphere (0:z7 17) 1:=fun p=>by
  rw[Qy,QA,QB,Qq (V2.mpr (QC _)),Ul (d p)]
 let H:C(z3 16×J0,z3 16):=⟨fun p=>⟨‖a p‖⁻¹•a p,n p⟩,
   (((Jo.comp a.continuous).inv₀ d).smul a.continuous).subtype_mk n⟩
 have D:∀ y:z3 16,H (y,0)=Jd (z3 16) y:=fun y=>by apply Q6;change ‖(1-(0:J1))•y.1+(0:J1)•(qI y).1‖⁻¹•((1-(0:J1))•y.1+(0:J1)•(qI y).1)=y.1;have q:‖y.1‖=1:=(by simpa only [Qy,QA] using y.2);simp[q]
 have M:∀ y:z3 16,H (y,1)=qI y:=fun y=>by apply Q6;change ‖(1-(1:J1))•y.1+(1:J1)•(qI y).1‖⁻¹•((1-(1:J1))•y.1+(1:J1)•(qI y).1)=(qI y).1;have q:‖(qI y).1‖=1:=(by simpa only [Qy,QA] using (qI y).2);simp[q]
 have r:=K.km H D M;rw[K.kf] at r;exact r.symm
def z0H:O 16:=⟨0,by omega⟩
def wf:z7 16:=EuclideanSpace.single z0H (1:J1)
lemma qf:‖wf‖=1:=by change ‖(PiLp.single 2 z0H (1:J1):z7 16)‖=1;rw[QY,QE]
def wS:z3 15:=⟨wf,by rw[Qy,QA];exact qf⟩
def yd:zh 16:=⟨wf,by rw[Qz,QA,qf]⟩
def yD:Set (zh 16×zh 16):={p | ‖p.1.1‖=1\/‖p.2.1‖=1}
lemma w5 (p:zh 16×zh 16):zv 16 16 p∈ze 32 ↔ p∈yD:=by
 change ‖(zv 16 16 p:z7 32)‖=1 ↔ ‖p.1.1‖=1\/‖p.2.1‖=1;rw[ja];have c:‖p.1.1‖<=1:=zN p.1;have d:‖p.2.1‖<=1:=zN p.2;constructor
 . intro b
   rcases Uj ‖p.1.1‖ ‖p.2.1‖ with a | a
   . rw[max_eq_right a] at b;exact QX b
   . rw[max_eq_left a] at b;exact QW b
 . rintro (h | h)
   . rw[h];exact max_eq_left d
   . rw[h];exact max_eq_right c
structure HopfData where
 gProd:C(yD,z3 16)
 g32:C(ze 32,z3 16)
 hg32_prod:∀(p:zh 16×zh 16) (hp:p∈yD),
  g32 ⟨zv 16 16 p,(w5 p).mpr hp⟩=gProd ⟨p,hp⟩
 hgProd_u_e0:∀ u:zh 16,
  (gProd ⟨(u,yd),QX qf⟩:z7 17)=
   yc (sqrt (2-‖u.1‖^2)•u.1) (‖u.1‖^2-1)
 hgProd_e0_v:∀ v:zh 16,
  (gProd ⟨(yd,v),QW qf⟩:z7 17)=
   yc (sqrt (2-‖v.1‖^2)•v.1) (1-‖v.1‖^2)
 hgProd_hemPlus:∀(p:zh 16×zh 16) (hu:‖p.1.1‖=1),
  (0:J1)<=(gProd ⟨p,QW hu⟩:z7 17) (last 16)
 hgProd_hemMinus:∀(p:zh 16×zh 16) (hv:‖p.2.1‖=1),
  (gProd ⟨p,QX hv⟩:z7 17) (last 16)<=(0:J1)
def yJ (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (u:z3 15):Ja (O 16) (O 16) J1:=(s u:Ja (O 16) (O 16) J1)*(s wS:Ja (O 16) (O 16) J1)ᵀ
def vZ (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (u:z3 15) (v:z7 16):z7 16:=WithLp.toLp 2 (yJ s u *ᵥ ofLp v)
lemma jY (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (a:Continuous s):Continuous (fun p:z3 15×z7 16=>vZ s p.1 p.2):=by
 have b:Continuous (fun u:z3 15=>(s u:Ja (O 16) (O 16) J1)):=Ji.comp a
 have c:Continuous (yJ s):=Jm fun i=>Jm fun j=>by
  have f:(fun u:z3 15=>yJ s u i j)=
    fun u=>∑ k:O 16,(s u:Ja (O 16) (O 16) J1) i k*(s wS:Ja (O 16) (O 16) J1) j k:=by
   funext u;rfl
  rw[f];exact Jp _ fun k _=>((Jn k).comp ((Jn i).comp b)).mul Jh
 refine(Jz 2 (fun _:O 16=>J1)).comp (Jm fun i=>?_)
 have d:(fun p:z3 15×z7 16=>(yJ s p.1 *ᵥ ofLp p.2) i)=
   fun p=>∑ j:O 16,yJ s p.1 i j*p.2 j:=by funext p;rfl
 rw[d];refine Jp _ fun j _=>?_
 exact(((Jn j).comp ((Jn i).comp c)).comp Jj).mul ((Jn j).comp ((JA 2 (fun _:O 16=>J1)).comp Jk))
def ws (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (p:zh 16×zh 16):z7 16:=if h0:‖p.1.1‖=0 then 0 else (sqrt (2-‖p.1.1‖^2)*‖p.1.1‖) •
 vZ s ⟨‖p.1.1‖⁻¹•p.1.1,by
  rw[Qy,QA,QB,Qq (V2.mpr (QC _)),Ul h0]⟩ p.2.1
lemma xq (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (u:z3 15) (v:z7 16):‖vZ s u v‖=‖v‖:=by
 have c:∀ w:z3 15,(s w:Ja (O 16) (O 16) J1)*(s w:Ja (O 16) (O 16) J1)ᵀ=1:=fun w=>(YD (O 16) J1).mp (VM.mp (s w).2).1
 have a:∀ w:z3 15,(s w:Ja (O 16) (O 16) J1)ᵀ*(s w:Ja (O 16) (O 16) J1)=1:=fun w=>by have h:=VN.mp (VM.mp (s w).2).1;simpa only [VO,Vq] using h
 have b:(yJ s u)ᵀ*yJ s u=1:=by
  dsimp only[yJ];rw[Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
   (s wS:Ja (O 16) (O 16) J1)*(s u:Ja (O 16) (O 16) J1)ᵀ *
      ((s u:Ja (O 16) (O 16) J1)*(s wS:Ja (O 16) (O 16) J1)ᵀ)
     = (s wS:Ja (O 16) (O 16) J1)*((s u:Ja (O 16) (O 16) J1)ᵀ*(s u:Ja (O 16) (O 16) J1)) *
      (s wS:Ja (O 16) (O 16) J1)ᵀ:=by simp only[JB]
   _ = 1:=by rw[a u,Us,c wS]
 have f:‖vZ s u v‖^2=‖v‖^2:=by
  rw[q8,q8];have d:∀ w:O 16->J1,(∑ i:O 16,w i^2)=dotProduct w w:=fun w=>by simp only[dotProduct,sq]
  change(∑ i:O 16,(yJ s u *ᵥ ofLp v) i^2)=∑ i:O 16,(ofLp v) i^2;rw[d,d]
  calc
   (yJ s u *ᵥ ofLp v) ⬝ᵥ (yJ s u *ᵥ ofLp v)
     = ((yJ s u *ᵥ ofLp v) ᵥ* yJ s u) ⬝ᵥ ofLp v:=Matrix.dotProduct_mulVec _ _ _
   _ = ((yJ s u)ᵀ *ᵥ (yJ s u *ᵥ ofLp v)) ⬝ᵥ ofLp v:=by rw[Matrix.mulVec_transpose]
   _ = (((yJ s u)ᵀ*yJ s u) *ᵥ ofLp v) ⬝ᵥ ofLp v:=by rw[JN]
   _ = ofLp v ⬝ᵥ ofLp v:=by rw[b,JO]
 nlinarith [QC (vZ s u v),QC v]
lemma kf (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (a:Continuous s):Continuous (ws s):=by
 have f:=jY s a;rw[continuous_iff_continuousAt];intro d
 by_cases n:‖d.1.1‖=0
 . rw[YB]
   intro R M;refine ⟨R/2,by linarith,fun p W=>?_⟩;have v:ws s d=0:=Uf n;rw[v,QA]
   have D:‖ws s p‖<=2*‖p.1.1‖:=by
    dsimp only[ws];split_ifs with E
    . rw[QD];positivity
    . rw[QB,Qq (Um (Qs _) (QC _)),xq]
      have q:sqrt (2-‖p.1.1‖^2)<=2:=by
       have r:2-‖p.1.1‖^2<=2^2:=by nlinarith [QC p.1.1]
       calc
         sqrt (2-‖p.1.1‖^2)<=sqrt (2^2):=Real.sqrt_le_sqrt r
         _ = 2:=Real.sqrt_sq (by norm_num)
      have w:‖p.2.1‖<=1:=zN p.2;have j:sqrt (2-‖p.1.1‖^2)*‖p.1.1‖<=2*‖p.1.1‖:=mul_le_mul_of_nonneg_right q (QC _)
      calc
       sqrt (2-‖p.1.1‖^2)*‖p.1.1‖*‖p.2.1‖
         <= (2*‖p.1.1‖)*1:=mul_le_mul j w (QC _) (by positivity)
       _ = 2*‖p.1.1‖:=Us _
   have H:‖p.1.1‖<=dist p d:=by have y:d.1.1=0:=V4.mp n;have E:‖p.1.1‖=dist p.1 d.1:=(by change ‖p.1.1‖=dist p.1.1 d.1.1;rw[y,QA]);rw[E];exact le_max_left (dist p.1 d.1) (dist p.2 d.2)
   linarith
 . let U:Set (zh 16×zh 16):={p | ‖p.1.1‖≠0}
   have h:IsOpen U:=isOpen_ne.preimage (Jo.comp (Ji.comp Jj));have i:d∈U:=n;have b:∀ x:U,‖x.1.1.1‖⁻¹•x.1.1.1∈sphere (0:z7 16) 1:=fun x=>by rw[Qy,QA,QB,Qq (V2.mpr (QC _)),Ul x.2]
   let t:U->z7 16:=fun x=>(sqrt (2-‖x.1.1.1‖^2)*‖x.1.1.1‖)•vZ s ⟨‖x.1.1.1‖⁻¹•x.1.1.1,b x⟩ x.1.2.1
   have g:Continuous t:=by have m:Continuous (fun x:U=>x.1.1.1):=Ji.comp (Jj.comp Ji);have z:Continuous (fun x:U=>x.1.2.1):=Ji.comp (Jk.comp Ji);have c:Continuous (fun x:U=>‖x.1.1.1‖):=Jo.comp m;have k:Continuous (fun x:U=>(⟨‖x.1.1.1‖⁻¹•x.1.1.1,b x⟩:z3 15)):=((c.inv₀ (fun x=>x.2)).smul m).subtype_mk b;exact((Jt.comp (Jh.sub (c.pow 2))).mul c).smul (f.comp (k.prodMk z))
   have u:ContinuousOn (ws s) U:=
    continuousOn_iff_continuous_domRestrict.mpr (g.congr fun x=>by
      change t x=ws s x.1;dsimp only[t,ws];rw[Ug x.2])
   exact(u d i).continuousAt (h.mem_nhds i)
def z0I (s:sphere (0:EuclideanSpace J1 (O 16)) 1->Matrix.specialOrthogonalGroup (O 16) J1) (c:Continuous s) (d:∀ x,OMA.S_mo_264799.orbitPoint 16 (s x) z0H=x):HopfData:=by
 have U:∀ u:z3 15,(s u:Ja (O 16) (O 16) J1)*(s u:Ja (O 16) (O 16) J1)ᵀ=1:=fun u=>(YD (O 16) J1).mp (VM.mp (s u).2).1
 have M:∀ u:z3 15,(s u:Ja (O 16) (O 16) J1)ᵀ*(s u:Ja (O 16) (O 16) J1)=1:=fun u=>by have h:=VN.mp (VM.mp (s u).2).1;simpa only [VO,Vq] using h
 let m:=vZ s;have D:∀(u:z3 15) (v:z7 16),‖m u v‖=‖v‖:=xq s
 have n:∀ u:z3 15,m u wf=u.1:=fun u=>by
  have V:(s wS:Ja (O 16) (O 16) J1) *ᵥ ofLp wf=ofLp wf:=QT ofLp (d wS)
  have hb:(s wS:Ja (O 16) (O 16) J1)ᵀ *ᵥ ofLp wf=ofLp wf:=by
    calc
      (s wS:Ja (O 16) (O 16) J1)ᵀ *ᵥ ofLp wf
        = (s wS:Ja (O 16) (O 16) J1)ᵀ *ᵥ ((s wS:Ja (O 16) (O 16) J1) *ᵥ ofLp wf):=by rw[V]
      _ = ((s wS:Ja (O 16) (O 16) J1)ᵀ*(s wS:Ja (O 16) (O 16) J1)) *ᵥ ofLp wf:=by rw[JN]
      _ = ofLp wf:=by rw[M wS,JO]
  have j:(s u:Ja (O 16) (O 16) J1) *ᵥ ofLp wf=ofLp u.1:=QT ofLp (d u);dsimp only[m,vZ,yJ];rw[<- JN,hb,j]
 have z:∀ v:z7 16,m wS v=v:=fun v=>by dsimp only[m,vZ,yJ];rw[U wS,JO]
 have H:Continuous (fun p:z3 15×z7 16=>m p.1 p.2):=jY s c
 let i (p:zh 16×zh 16) (j:‖p.1.1‖=1):z7 17:=
  yc (sqrt (2-‖p.2.1‖^2)•m ⟨p.1.1,by rw[Qy,QA];exact j⟩ p.2.1)
    (1-‖p.2.1‖^2)
 let r:=ws s;let g (p:zh 16×zh 16):z7 17:=yc (r p) (‖p.1.1‖^2-1)
 have E:Continuous g:=jc (kf s c)
    (((Jo.comp (Ji.comp Jj)).pow 2).sub Jh)
 have Q:∀(p:zh 16×zh 16) (j:‖p.1.1‖=1),‖i p j‖=1:=fun p j=>by have W:‖p.2.1‖<=1:=zN p.2;have hc:0<=2-‖p.2.1‖^2:=(by nlinarith [QC p.2.1]);have hd:‖i p j‖^2=1:=(by dsimp only[i];rw[yI,QB,Qq (Qs _),Uo,Qr hc,D];ring);nlinarith [QC (i p j)]
 have P:∀(p:zh 16×zh 16),‖p.2.1‖=1->‖g p‖=1:=fun p W=>by
  have j:‖p.1.1‖<=1:=zN p.1;have he:0<=2-‖p.1.1‖^2:=(by nlinarith [QC p.1.1])
  have hd:‖g p‖^2=1:=by
    dsimp only[g,r,ws];split_ifs with V
    . rw[yI,V];norm_num
    . rw[yI,QB,Qq (Um (Qs _) (QC _)),Uo,Uo,Qr he,xq,W];ring
  nlinarith [QC (g p)]
 have k:∀(p:zh 16×zh 16) (j:‖p.1.1‖=1) (W:‖p.2.1‖=1),
    i p j=g p:=fun p j W=>by
  dsimp only[i,g,r,ws,m];have h6:‖p.1.1‖≠0:=(by linarith);rw[Ug h6];have h8:sqrt (2-‖p.2.1‖^2)=1:=(by rw[W];norm_num);have h9:sqrt (2-‖p.1.1‖^2)*‖p.1.1‖=1:=(by rw[j];norm_num);have h5:1-‖p.2.1‖^2=‖p.1.1‖^2-1:=(by rw[j,W];ring)
  have hf:(⟨p.1.1,by rw[Qy,QA];exact j⟩:z3 15)=
      ⟨‖p.1.1‖⁻¹•p.1.1,by
        rw[Qy,QA,QB,Qq (V2.mpr (QC _)),Ul h6]⟩:=
    Q6 (by change p.1.1=‖p.1.1‖⁻¹•p.1.1;rw[j,Vv,QG])
  rw[h8,h9,QG,QG,h5,hf]
 let f (p:yD):z7 17:=if j:‖p.1.1.1‖=1 then i p.1 j else g p.1
 have t:∀ p:yD,f p∈sphere (0:z7 17) 1:=fun p=>by
  rw[Qy,QA];dsimp only[f];split_ifs with j
  . exact Q p.1 j
  . rcases p.2 with h1 | h2
    . exact absurd h1 j
    . exact P p.1 h2
 have R:Continuous f:=by
  let PA:Set yD:={p | ‖p.1.1.1‖=1};let PB:Set yD:={p | ‖p.1.2.1‖=1};have hh:Jc PA:=Uc (Jo.comp (Ji.comp (Jj.comp Ji))) Jh;have hi:Jc PB:=Uc (Jo.comp (Ji.comp (Jk.comp Ji))) Jh
  have h3:Continuous (fun a:PA=>f a.1):=by
    have S:∀ a:PA,a.1.1.1.1∈sphere (0:z7 16) 1:=fun a=>by rw[Qy,QA];exact a.2
    have h7:Continuous (fun q:z3 15×zh 16=>‖q.2.1‖^2):=(Jo.comp (Ji.comp Jk)).pow 2;exact((jc ((Jt.comp ((Jh (y:=(2:J1))).sub h7)).smul (H.comp (Continuous.prodMap Jl Ji))) ((Jh (y:=(1:J1))).sub h7)).comp (((Ji.comp (Jj.comp (Ji.comp Ji))).subtype_mk S).prodMk (Jk.comp (Ji.comp Ji)))).congr fun a=>(show f a.1=i a.1.1 a.2 from Uf a.2).symm
  have h4:Continuous (fun b:PB=>f b.1):=
    (E.comp (Ji.comp Ji)).congr fun b=>by
      dsimp only[f];split_ifs with j;exact(k b.1.1 j b.2).symm;rfl
  exact wO hh hi (fun p=>p.2) h3 h4
 let gProd:C(yD,z3 16):=⟨fun p=>⟨f p,t p⟩,R.subtype_mk t⟩
 let g32:C(ze 32,z3 16):=gProd.comp ⟨fun w=>⟨(zv 16 16).symm w.1,
    (w5 _).mp (by rw[(zv 16 16).apply_symm_apply];exact w.2)⟩,
    ((zv 16 16).symm.continuous.comp Ji).subtype_mk _⟩
 refine ⟨gProd,g32,fun p hp=>by dsimp only[g32,comp_apply,coe_mk];congr 1;exact Q6 ((zv 16 16).symm_apply_apply p),
  fun u=>by
    change f ⟨(u,yd),QX qf⟩=_;rw[show f ⟨(u,yd),QX qf⟩=g (u,yd) by dsimp only[f];split_ifs with j;exact k (u,yd) j qf;rfl];dsimp only[g,r,ws];congr 1;split_ifs with V
    . rw[V4.mp V,QI]
    . change(sqrt (2-‖u.1‖^2)*‖u.1‖)•m _ wf=_;rw[n];change(sqrt (2-‖u.1‖^2)*‖u.1‖)•(‖u.1‖⁻¹•u.1)=_;rw[QF,Uy,Uk V,Us],
  fun v=>by
    change f ⟨(yd,v),QW qf⟩=_;have hj:‖yd.1‖=1:=qf;dsimp only[f];rw[Uf hj];dsimp only[i];congr 1;exact QT _ (z v.1),
  fun p j=>by
    change(0:J1)<=(f ⟨p,QW j⟩) (last 16);dsimp only[f];rw[Uf j];dsimp only[i];rw[y6];nlinarith [zN p.2,QC p.2.1],
  fun p W=>by
    change(f ⟨p,QX W⟩) (last 16)<=(0:J1);rw[show f ⟨p,QX W⟩=g p by dsimp only[f];split_ifs with j;exact k p j W;rfl]
    dsimp only[g];rw[y6];nlinarith [zN p.1,QC p.1.1]⟩
lemma z03 (D:HopfData) (x:K.N (qy D.g32) (qZ D.g32)) (c:K.k5 (zl D.g32) rfl x=zC 7):∃ ε:ℤ,(ε=1\/ε=-1)/\x.1^2=ε•(K.k5 (wd D.g32) (vO D.g32) (zC 15)).1:=by
 let g32:=D.g32;let gProd:=D.gProd;let d:Set (z3 16):={z | (0:J1)<=z.1 (last 16)};let hL:Set (z3 16):={z | z.1 (last 16)<=(0:J1)};have hd:Jc d:=Ub Jh ((Jn (last 16)).comp ((JA 2 (fun _:O 17=>J1)).comp Ji));have hy:Jc hL:=Ub ((Jn (last 16)).comp ((JA 2 (fun _:O 17=>J1)).comp Ji)) Jh;let n:Set (qy g32):=zl g32 '' d;let m:Set (qy g32):=zl g32 '' hL;have h6:Jc n:=(hd.isCompact.image (zl g32).continuous).isClosed;have h5:Jc m:=(hy.isCompact.image (zl g32).continuous).isClosed;have h7:qZ g32∈n:=⟨z9 16,by change(0:J1)<=_;rw[v7];norm_num,rfl⟩;let hf:qy g32:=zl g32 v6;have U:hf∈m:=⟨v6,by change _<=(0:J1);rw[z02];norm_num,rfl⟩;let _:J6 d:=VK.mp hd.isCompact;let li:d:=⟨z9 16,by change(0:J1)<=_;rw[v7];norm_num⟩
 have l0:K.l (Jd d)=K.l (const d li):=by
  have lM:∀ q:d×J0,‖(1-q.2.1)•q5 q.1.1.1‖^2<=1:=fun⟨a,s⟩=>by rw[QB,Uo,Qq (by linarith [s.2.2])];have h1:‖q5 a.1.1‖^2<=1:=(by linarith [wH a.1.1,y0 a.1,Un (a.1.1 (last 16))]);have h2:(1-s.1)^2<=1:=(by nlinarith [s.2.1,s.2.2]);nlinarith [Un ‖q5 a.1.1‖]
  let M (q:d×J0):=yc ((1-q.2.1)•q5 q.1.1.1) (sqrt (1-‖(1-q.2.1)•q5 q.1.1.1‖^2))
  have hR:∀ q,M q∈sphere (0:z7 17) 1:=fun q=>by
    rw[Qy,QA];have pa:‖M q‖^2=1:=by dsimp only[M];rw[yI,Qr (by linarith [lM q])];ring
    nlinarith [QC (M q)]
  have l8:∀ q,(⟨M q,hR q⟩:z3 16)∈d:=fun q=>by change(0:J1)<=M q (last 16);dsimp only[M];rw[y6];exact Qs _
  have hM:Continuous (fun q:d×J0=>(1-q.2.1)•q5 q.1.1.1):=(Jh.sub (Ji.comp Jk)).smul
      (xN.comp (Ji.comp (Ji.comp Jj)))
  exact K.km ⟨fun q=>⟨⟨M q,hR q⟩,l8 q⟩,
      ((jc hM (Jt.comp (Jh.sub ((Jo.comp hM).pow 2)))).subtype_mk hR).subtype_mk l8⟩
    (fun a=>Q6 <| Q6 <| by
      change yc ((1-(0:J1))•q5 a.1.1) (sqrt (1-‖(1-(0:J1))•q5 a.1.1‖^2))=a.1.1
      rw[UD,QG,show 1-‖q5 a.1.1‖^2=(a.1.1 (last 16))^2 by linarith [wH a.1.1,y0 a.1],
        Real.sqrt_sq a.2,vs])
    (fun a=>Q6 <| Q6 <| by
      change yc ((1-(1:J1))•q5 a.1.1) (sqrt (1-‖(1-(1:J1))•q5 a.1.1‖^2))=(z9 16:z3 16).1
      rw[UC,QH,QD,UQ (by norm_num),UD,Real.sqrt_one,v8])
 have h9:∀(S:Set (qy g32)) (hS:Jc S) (e:d ≃ₜ S),(yi S).comp (mC e)=(zl g32).comp ((yi d).comp (Jd d))\/(yi S).comp (mC e)=((zl g32).comp qH).comp (yi d) ->
    K.l (yi S) x.1=0:=fun S hS e lJ=>by
  let _:J6 S:=VK.mp hS.isCompact
  have h0:K.l (mC e) (K.l (yi S) x.1)=0:=by
    have lK:∀ p:z3 16,K.l (const Unit p) (K.l (zl g32) x.1)=0:=fun p=>
      K.k4.injective (by
        change K.k1 p (K.l (zl g32) x.1)=K.k4 0
        rw[ji _ p (z9 16),K.kd,QP];exact K.k0.mp x.2)
    have lL:∀ u:K d,u=K.l (const d li) u:=fun u=>by have h:=QT (fun f=>f u) l0;rwa[K.kf,Q8] at h
    rw[<- Q7,<- K.o];rcases lJ with hc | hc
    . rw[hc,ContinuousMap.comp_id,K.o,Q7,lL (K.l (yi d) (K.l (zl g32) x.1)),<- Q7,<- K.o,
        show(yi d).comp (const d li)=(const Unit (z9 16)).comp (const d ()) from rfl,
        K.o,Q7,lK _,QP]
    . rw[hc,K.o,Q7,lL (K.l (yi d) (K.l ((zl g32).comp qH) x.1)),<- Q7,<- K.o,<- Q7,<- K.o,
        show((zl g32).comp qH).comp ((yi d).comp (const d li))=((zl g32).comp (const Unit v6)).comp (const d ()) from Q1 fun _=>QT (zl g32) kr,
        K.o,Q7,K.o,Q7,lK _,QP]
  have h1:=QT (K.l (mC e.symm)) h0
  rw[<- Q7,<- K.o,QP,
    show(mC e).comp (mC e.symm)=Jd S from Q1 fun p=>e.apply_symm_apply p,
    K.kf,Q8] at h1
  exact h1
 have hG:K.l (yi n) x.1=0:=by
  let f:C(d,n):=⟨fun a=>⟨zl g32 a.1,⟨a.1,a.2,rfl⟩⟩,
    ((zl g32).continuous.comp Ji).subtype_mk _⟩
  exact h9 n h6 (f.continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨fun a b h=>Q6 (j8 g32 (QT Subtype.val h)),
      fun⟨_,z,hz,lg⟩=>⟨⟨z,hz⟩,Q6 lg⟩⟩)) (QW rfl)
 have hB:K.l (yi m) x.1=0:=by
  have hJ:∀ y:z3 16,qH (qH y)=y:=fun y=>QU (QT DFunLike.coe x3) y
  let f:C(d,m):=
    ⟨fun a=>⟨zl g32 (qH a.1),⟨qH a.1,by change(qH a.1).1 (last 16)<=0;rw[vb,y6];have ha:(0:J1)<=a.1.1 (last 16):=a.2;linarith,rfl⟩⟩,
      ((zl g32).continuous.comp (qH.continuous.comp Ji)).subtype_mk _⟩
  exact h9 m h5 (f.continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f
    ⟨fun a b h=>Q6 (by have:=QT qH (j8 g32 (QT Subtype.val h));rwa[hJ,hJ] at this),
      fun⟨_,z,hz,lg⟩=>⟨⟨qH z,by change(0:J1)<=(qH z).1 (last 16);rw[vb,y6];have pb:z.1 (last 16)<=0:=hz;linarith⟩,
        Q6 (by change zl g32 (qH (qH z))=_;exact(QT (zl g32) (hJ z)).trans lg)⟩⟩)) (QX rfl)
 let r:C(qy g32,zE n):=za n;let E:C(qy g32,zE m):=za m;let g:zE n:=r (qZ g32);let k:zE m:=E hf;let _:J7 (zE n):=w6 h6;let _:J7 (zE m):=w6 h5;obtain⟨hF,ln⟩:=vP h6 (qZ g32) h7 x hG;have hT:x.1∈K.N (qy g32) hf:=(by rw[K.k0];change K.k1 (zl g32 v6) x.1=0;rw[<- K.kd,ji _ v6 (z9 16),K.kd];exact K.k0.mp x.2);obtain⟨hx,lo⟩:=vP h5 hf U ⟨x.1,hT⟩ hB;let Δ:C(qy g32,qe g k):=(zm g k).comp (r.prodMk E)
 have hΔ_img:∀ p∈wr g32,Δ p=zo g k:=fun p hp=>by
  rcases hp with ⟨z,rfl⟩;rcases Uj (0:J1) (z.1 (last 16)) with hz | hz
  . have h1:r (zl g32 z)=g:=zp ⟨z,hz,rfl⟩ h7;change zm g k (r (zl g32 z),E (zl g32 z))=zo g k;rw[h1];exact qK g k _
  . have h2:E (zl g32 z)=k:=zp ⟨z,hz,rfl⟩ U;change zm g k (r (zl g32 z),E (zl g32 z))=zo g k;rw[h2];exact qP g k _
 let lb:=(v5 g32).1;have l9:∀ p,lb (za (wr g32) p)=wd g32 p:=(v5 g32).2
 let δ:C(z3 32,qe g k):=(qx Δ (fun p hp q hq=>(hΔ_img p hp).trans (hΔ_img q hq).symm)).comp (mC lb.symm);have hU:δ.comp (wd g32)=Δ:=(by apply Q1;intro p;dsimp only[δ,comp_apply,mC,coe_mk];rw[<- l9 p,lb.symm_apply_apply];rfl);have lF:x.1^2=K.l (wd g32) (K.l δ (zq hF hx).1):=by rw[<- Q7,<- K.o,hU];dsimp only[Δ];rw[K.o,Q7,zO,QO,<- Q7,<- K.o,<- Q7,<- K.o];have h1:ContinuousMap.fst.comp (r.prodMk E)=r:=(by ext p;rfl);have h2:ContinuousMap.snd.comp (r.prodMk E)=E:=(by ext p;rfl);rw[h1,h2,ln,lo,sq]
 have hn:∀ u:zh 16,u∈ze 16->r (zl g32 (gProd ⟨(u,yd),QX qf⟩))=g:=fun u hu=>
  zp ⟨gProd ⟨(u,yd),QX qf⟩,by change(0:J1)<=(gProd ⟨(u,yd),QX qf⟩:z7 17) (last 16);rw[D.hgProd_u_e0 u,y6,show ‖u.1‖=1 from hu];norm_num,rfl⟩ h7
 let h4:C(z3 16,zE n):=(qx ⟨fun u=>r (zl g32 (gProd ⟨(u,yd),QX qf⟩)),
      r.continuous.comp ((zl g32).continuous.comp (gProd.continuous.comp ((Jl.prodMk Jh).subtype_mk _)))⟩
    (fun u hu v hv=>(hn u hu).trans (hn v hv).symm)).comp (mC (zf 16 (by omega)).symm)
 have hj:∀ u:zh 16,h4 (zf 16 (by omega) (za (ze 16) u))=r (zl g32 (gProd ⟨(u,yd),QX qf⟩)):=fun u=>by dsimp only[h4,comp_apply,mC,coe_mk];rw[(zf 16 (by omega)).symm_apply_apply];rfl
 have V:h4 (z9 16)=g:=by rw[<- qm (by omega) yd qf,hj yd];exact hn yd qf
 have ho:∀ v:zh 16,v∈ze 16->E (zl g32 (gProd ⟨(yd,v),QW qf⟩))=k:=fun v hv=>
  zp ⟨gProd ⟨(yd,v),QW qf⟩,by change(D.gProd ⟨(yd,v),QW qf⟩:z7 17) (last 16)<=(0:J1);rw[D.hgProd_e0_v v,y6,show ‖v.1‖=1 from hv];norm_num,rfl⟩ U
 let R:C(z3 16,zE m):=(qx ⟨fun v=>E (zl g32 (gProd ⟨(yd,v),QW qf⟩)),
      E.continuous.comp ((zl g32).continuous.comp (gProd.continuous.comp ((Jh.prodMk Jl).subtype_mk _)))⟩
    (fun u hu v hv=>(ho u hu).trans (ho v hv).symm)).comp (mC (zf 16 (by omega)).symm)
 have hk:∀ v:zh 16,R (zf 16 (by omega) (za (ze 16) v))=E (zl g32 (gProd ⟨(yd,v),QW qf⟩)):=fun v=>by dsimp only[R,comp_apply,mC,coe_mk];rw[(zf 16 (by omega)).symm_apply_apply];rfl
 have W:R (z9 16)=k:=by rw[<- qm (by omega) yd qf,hk yd];exact ho yd qf
 have hg:∀ w:z3 16,w.1 (last 16)<=0 ->
    ∃ u:zh 16,zf 16 (by omega) (za (ze 16) u)=qI w /\
      ‖u.1‖^2=1+w.1 (last 16)/\sqrt (2-‖u.1‖^2)•u.1=q5 w.1:=fun w lA=>by
  set t:=w.1 (last 16);have lp:0<1-t:=(by linarith);have lc:‖q5 w.1‖^2=1-t^2:=(by linarith [wH w.1,y0 w]);have p0:-1<=t:=(by nlinarith [Un ‖q5 w.1‖]);have hQ:‖(sqrt (1-t))⁻¹•q5 w.1‖^2=1+t:=(by rw[QB,Uo,Qq (V2.mpr (Qs _)),Up,Qr lp.le,lc];have pc:1-t≠0:=lp.ne';field_simp;ring);let u:zh 16:=⟨(sqrt (1-t))⁻¹•q5 w.1,by rw[Qz,QA];nlinarith [QC ((sqrt (1-t))⁻¹•q5 w.1)]⟩
  refine ⟨u,
    Q6 (by
      ext i;refine Fin.lastCases ?_ (fun j=>?_) i
      . rw[vM (by omega) u,jk w lA,y6,hQ];ring
      . rw[jQ (by omega) u j,jk w lA,yM,hQ]
        change 2*sqrt (1-(1+t))*((sqrt (1-t))⁻¹*q5 w.1 j)=(2*sqrt (- t)/sqrt (1-t))*q5 w.1 j
        rw[show 1-(1+t)=- t by ring,div_eq_mul_inv];ring),
    hQ,by change sqrt (2-‖(sqrt (1-t))⁻¹•q5 w.1‖^2)•((sqrt (1-t))⁻¹•q5 w.1)=_;rw[hQ,show 2-(1+t)=1-t by ring,QF,Uk (Qt.mpr lp).ne',QG]⟩
 have hP:h4.comp qI=r.comp (zl g32):=by
  apply Q1;intro z;change h4 (qI z)=r (zl g32 z)
  by_cases hz:0<=z.1 (last 16)
  . rw[jj z hz,V];exact(zp (C:=n) ⟨z,hz,rfl⟩ h7).symm
  . rcases hg z (Ui hz) with ⟨u,lB,lT,lC⟩;rw[<- lB,hj u];congr 2;apply Q6;rw[D.hgProd_u_e0 u,lC,lT,show 1+z.1 (last 16)-1=z.1 (last 16) by ring,vs]
 have hV:R.comp (qI.comp qH)=E.comp (zl g32):=by
  apply Q1;intro z;change R (qI (qH z))=E (zl g32 z);have hC:(qH z).1 (last 16)=- z.1 (last 16):=(by rw[vb,y6]);have ld:q5 (qH z).1=q5 z.1:=(by ext j;rw[jD,vb,yM,jD])
  by_cases hz:z.1 (last 16)<=0
  . rw[jj (qH z) (by rw[hC];linarith),W];exact(zp (C:=m) ⟨z,hz,rfl⟩ U).symm
  . rcases hg (qH z) (by rw[hC];linarith [Ui hz]) with ⟨v,lB,lc,lC⟩;rw[<- lB,hk v];congr 2;apply Q6;rw[D.hgProd_e0_v v,lC,ld,lc,hC,show 1-(1+- z.1 (last 16))=z.1 (last 16) by ring,vs]
 have lG:K.k5 h4 V hF=zC 7:=by apply Q6;change K.l h4 hF.1=(zC 7).1;have h1:K.l qI (K.l h4 hF.1)=(zC 7).1:=(by rw[<- Q7,<- K.o,hP,K.o,Q7,ln];exact QT Subtype.val c);rw[kD,Q8] at h1;exact h1
 have lH:∃ c₂:ℤ,(c₂=1\/c₂=-1)/\K.k5 R W hx=c₂•zC 7:=by
  let hh:K.N (z3 16) (z9 16) →+ K.N (z3 16) (z9 16):=
    { toFun:=fun u=>⟨K.l qH u.1,by
        rw[K.k0,K.kd,kr,ji _ v6 (z9 16)]
        exact K.k0.mp u.2⟩
      map_zero':=Q6 (QP _)
      map_add':=fun a b=>Q6 (QM _ a.1 b.1) }
  have hW:∀ u,hh (hh u)=u:=fun u=>by apply Q6;change K.l qH (K.l qH u.1)=u.1;rw[<- Q7,<- K.o,x3,K.kf,Q8]
  have l1:K.k5 R W hx=hh (zC 7):=by
    apply Q6;change K.l R hx.1=K.l qH (zC 7).1;have h1:K.l qH (K.l R hx.1)=(zC 7).1:=by have h2:K.l (qI.comp qH) (K.l R hx.1)=(zC 7).1:=(by rw[<- Q7,<- K.o,hV,K.o,Q7,lo];exact QT Subtype.val c);rw[K.o,Q7,kD,Q8] at h2;exact h2
    have h3:=QT (K.l qH) h1;rw[<- Q7,<- K.o,x3,K.kf,Q8] at h3;exact h3
  let e7:=qQ 7;let c₂:ℤ:=e7.symm (hh (zC 7));have hD:hh (zC 7)=c₂•zC 7:=(by have h:=e7.apply_symm_apply (hh (zC 7));rw[yl 7 c₂] at h;exact h.symm);have lN:c₂*c₂=1:=by have h1:hh (hh (zC 7))=(c₂*c₂)•zC 7:=(by rw[hD,QR,hD,QF]);rw[hW] at h1;have h2:e7 1=e7 (c₂*c₂):=(by rw[yU 7,yl 7 (c₂*c₂)];exact h1);exact(e7.injective h2).symm
  exact ⟨c₂,YC lN,l1.trans hD⟩
 obtain⟨c₂,l6,lh⟩:=lH
 have hX:∀(u:zh 16) (t:J0),
    (1-t.1)•u.1+t.1•wf∈closedBall (0:z7 16) 1:=fun u t=>by
  rw[Qz,QA]
  calc
    ‖(1-t.1)•u.1+t.1•wf‖
      <= ‖(1-t.1)•u.1‖+‖t.1•wf‖:=norm_add_le _ _
    _ = (1-t.1)*‖u.1‖+t.1*‖wf‖:=by
        rw[QB,QB,Qq (by linarith [t.2.2]),Qq t.2.1]
    _<=(1-t.1)*1+t.1*1:=by nlinarith [zN u,qf,t.2.1,t.2.2]
    _ = 1:=by ring
 let Q (u:zh 16) (t:J0):zh 16:=⟨(1-t.1)•u.1+t.1•wf,hX u t⟩;have hN:Continuous (fun p:zh 16×J0=>Q p.1 p.2):=(((Jh.sub (Ji.comp Jk)).smul (Ji.comp Jj)).add ((Ji.comp Jk).smul Jh)).subtype_mk fun p=>hX p.1 p.2
 let M:C((zh 16×zh 16)×J0,qe g k):=(zm g k).comp
    ((r.comp ((qV g32).comp ((mC (zv 16 16)).comp ⟨fun q=>(q.1.1,Q q.1.2 q.2),(Jj.comp Jj).prodMk
          (hN.comp ((Jk.comp Jj).prodMk Jk))⟩))).prodMk
     (E.comp ((qV g32).comp ((mC (zv 16 16)).comp ⟨fun q=>(Q q.1.1 q.2,q.1.2),(hN.comp ((Jj.comp Jj).prodMk Jk)).prodMk
          (Jk.comp Jj)⟩))))
 have hO:∀(p:zh 16×zh 16) (t:J0),p∈yD ->
    M (p,t)=zo g k:=fun⟨u,v⟩ t hp=>by
  rcases hp with hu | hv
  . have lr:(u,Q v t)∈yD:=QW hu;have ls:zv 16 16 (u,Q v t)∈ze 32:=(w5 _).mpr lr;have lu:r (qV g32 (zv 16 16 (u,Q v t)))=g:=(by rw[wm g32 _ ls,D.hg32_prod (u,Q v t) lr];apply zp _ h7;exact ⟨gProd ⟨(u,Q v t),lr⟩,D.hgProd_hemPlus (u,Q v t) hu,rfl⟩);change zm g k (r (qV g32 (zv 16 16 (u,Q v t))),_)=zo g k;rw[lu];exact qK g k _
  . have lv:(Q u t,v)∈yD:=QX hv;have lw:zv 16 16 (Q u t,v)∈ze 32:=(w5 _).mpr lv;have lx:E (qV g32 (zv 16 16 (Q u t,v)))=k:=(by rw[wm g32 _ lw,D.hg32_prod (Q u t,v) lv];apply zp _ U;exact ⟨gProd ⟨(Q u t,v),lv⟩,D.hgProd_hemMinus (Q u t,v) hv,rfl⟩);change zm g k (_,E (qV g32 (zv 16 16 (Q u t,v))))=zo g k;rw[lx];exact qP g k _
 let π:C(zh 16×zh 16,qe (z9 16) (z9 16)):=(zm (z9 16) (z9 16)).comp
    (((mC (zf 16 (by omega))).comp (za (ze 16))).prodMap
     ((mC (zf 16 (by omega))).comp (za (ze 16))))
 have hE:Surjective π:=fun z=>by
  rcases Q9 z with ⟨⟨s1,s2⟩,rfl⟩;rcases(zf 16 (by omega)).surjective s1 with ⟨q1,lu⟩;rcases(zf 16 (by omega)).surjective s2 with ⟨q2,lx⟩;rcases Q9 q1 with ⟨u,rfl⟩;rcases Q9 q2 with ⟨v,rfl⟩
  exact ⟨(u,v),by
    change zm (z9 16) (z9 16)
      (zf 16 (by omega) ⟦u⟧,zf 16 (by omega) ⟦v⟧)=
      zm (z9 16) (z9 16) (s1,s2)
    rw[lu,lx]⟩
 have P:∀ p:zh 16×zh 16,
    π p=zo (z9 16) (z9 16) ↔ p∈yD:=fun⟨u,v⟩=>by
  have h1:∀ w:zh 16,zf 16 (by omega) (za (ze 16) w)=z9 16 ↔ ‖w.1‖=1:=fun w=>
    ⟨fun lX=>by have lI:=QT (fun z:z3 16=>z.1 (last 16)) lX;rw[vM (by omega) w,v7] at lI;nlinarith [QC w.1],
     fun hw=>qm (by omega) w hw⟩
  change za (qn (z9 16) (z9 16)) _ = za (qn (z9 16) (z9 16)) (z9 16,z9 16) ↔ _;rw[zx]
  exact ⟨by rintro (he | ⟨hl | hr,_⟩);exact QW ((h1 u).mp (QT Prod.fst he));exact QW ((h1 u).mp hl);exact QX ((h1 v).mp hr),
    by rintro (hu | hv);exact QX ⟨QW ((h1 u).mpr hu),QW rfl⟩;exact QX ⟨QX ((h1 v).mpr hv),QW rfl⟩⟩
 let lj:C((zh 16×zh 16)×J0,qe (z9 16) (z9 16)×J0):=π.prodMap (Jd J0);have hi:Surjective lj:=fun⟨z,t⟩=>by rcases hE z with ⟨p,rfl⟩;exact ⟨(p,t),rfl⟩
 have la:Topology.IsQuotientMap lj:=lj.continuous.isClosedMap.isQuotientMap lj.continuous hi;let hY:qe (z9 16) (z9 16)×J0->qe g k:=fun q=>M (hi q).choose
 have hK:∀(p:zh 16×zh 16) (t:J0),hY (π p,t)=M (p,t):=fun p t=>by
  dsimp only[hY];set q':=(hi (π p,t)).choose;have lk:(π q'.1,q'.2)=(π p,t):=(hi (π p,t)).choose_spec;have ht:q'.2=t:=QT Prod.snd lk;have l5:π q'.1=π p:=QT Prod.fst lk
  by_cases hp:p∈yD
  . have ly:q'.1∈yD:=(P q'.1).mp (l5.trans ((P p).mpr hp));change M (q'.1,q'.2)=M (p,t);rw[hO q'.1 q'.2 ly,hO p t hp]
  . have ly:q'.1 ∉ yD:=fun h=>hp ((P p).mp (l5.symm.trans ((P q'.1).mpr h)))
    have lz:(zf 16 (by omega) (za (ze 16) q'.1.1),
        zf 16 (by omega) (za (ze 16) q'.1.2))=
        (zf 16 (by omega) (za (ze 16) p.1),
         zf 16 (by omega) (za (ze 16) p.2)):=
      (zx (qn (z9 16) (z9 16))).mp l5 |>.elim id
        fun⟨lQ,_⟩=>absurd ((P q'.1).mp (zp lQ (QW rfl))) ly
    have h1:q'.1.1=p.1:=(zx (ze 16)).mp ((zf 16 (by omega)).injective (QT Prod.fst lz)) |>.elim id fun⟨_,hb⟩=>absurd (QW hb) hp
    have h2:q'.1.2=p.2:=(zx (ze 16)).mp ((zf 16 (by omega)).injective (QT Prod.snd lz)) |>.elim id fun⟨_,hb⟩=>absurd (QX hb) hp
    have lO:q'=(p,t):=QV (QV h1 h2) ht;change M q'=M (p,t);rw[lO]
 let H:C(qe (z9 16) (z9 16)×J0,qe g k):=
  ⟨hY,la.continuous_iff.mpr (by convert M.continuous using 1;funext⟨p,t⟩;exact hK p t)⟩
 let hm:=yg 16 16 (by omega) (by omega);have ll:∀ u:zh 16,Q u 0=u:=fun u=>Q6 (by change(1-(0:J1))•u.1+(0:J1)•wf=u.1;simp)
 have lm:∀ u:zh 16,Q u 1=yd:=fun u=>Q6 (by change(1-(1:J1))•u.1+(1:J1)•wf=wf;simp)
 have lV:∀ z,H (z,0)=(δ.comp (mC hm)) z:=fun z=>by rcases hE z with ⟨⟨u,v⟩,rfl⟩;change hY (π (u,v),(0:J0))=δ (hm (π (u,v)));rw[hK (u,v) 0];change zm g k (r (qV g32 (zv 16 16 (u,Q v 0))),E (qV g32 (zv 16 16 (Q u 0,v))))=_;have h2:hm (π (u,v))=wd g32 (qV g32 (zv 16 16 (u,v))):=xM 16 16 (by omega) (by omega) u v;rw[ll,ll,h2];exact(QU (QT DFunLike.coe hU) (qV g32 (zv 16 16 (u,v)))).symm
 have lW:∀ z,H (z,1)=ww h4 V R W z:=fun z=>by rcases hE z with ⟨⟨u,v⟩,rfl⟩;change hY (π (u,v),(1:J0))=zm g k (h4 (zf 16 (by omega) (za (ze 16) u)),R (zf 16 (by omega) (za (ze 16) v)));rw[hK (u,v) 1,hj u,hk v];change zm g k (r (qV g32 (zv 16 16 (u,Q v 1))),E (qV g32 (zv 16 16 (Q u 1,v))))=_;have ls:zv 16 16 (u,yd)∈ze 32:=(w5 _).mpr (QX qf);have lw:zv 16 16 (yd,v)∈ze 32:=(w5 _).mpr (QW qf);rw[lm,lm,wm g32 _ ls,D.hg32_prod (u,yd) (QX qf),wm g32 _ lw,D.hg32_prod (yd,v) (QW qf)]
 obtain⟨lD,l7,lE⟩:=xp;refine ⟨c₂*lD,by rcases l6 with rfl | rfl <;> rcases l7 with rfl | rfl <;> decide,?_⟩;have h1:=QT (fun f=>f (zq hF hx).1) (K.km H lV lW);have lP:K.l (ww h4 V R W) (zq hF hx).1=c₂•(zq (zC 7) (zC 7)).1:=(by have h:=QT Subtype.val (wI h4 V R W hF hx);rwa[lG,lh,vj] at h);rw[lP] at h1;have h2:=QT (K.l (mC hm.symm)) h1;have lf:K.l (mC hm.symm) (zq (zC 7) (zC 7)).1=lD•(zC 15).1:=QT Subtype.val lE
 rw[<- Q7,<- K.o,QR,
  show(δ.comp (mC hm)).comp (mC hm.symm)=δ from Q1 fun z=>by change δ (hm (hm.symm z))=δ z;rw[hm.apply_symm_apply],
  lf,QF] at h2
 rw[lF,h2,QR];rfl
lemma kE (D:HopfData) (m:K.N (z3 16) (z9 16)) (f:K.N (z3 32) (z9 32)) (p:ℤ ≃+ K.N (z3 16) (z9 16)) (R:∀ k,p k=k•m) (n:ℤ ≃+ K.N (z3 32) (z9 32)) (r:∀ k,n k=k•f) (t j E g i:ℤ) (P:2*t=j) (U:j=2^8) (S:E=3^8) (M:g=2^16) (H:i=3^16) (W:yx (z9 16) m=j•m) (v:yG (z9 16) m=E•m) (s:yx (z9 32) f=g•f) (q:yG (z9 32) f=i•f) (Q:∀ x:K.N (qy D.g32) (qZ D.g32),K.k5 (zl D.g32) (rfl:zl D.g32 (z9 16)=qZ D.g32) x=m->∃ ε:ℤ,(ε=1\/ε=-1)/\x.1^2=ε•(K.k5 (wd D.g32) (vO D.g32) f).1):False:=by
 let g32:=D.g32;let V:K.N (qy g32) (qZ g32) →+ K.N (z3 16) (z9 16):=K.k5 (zl g32) (rfl:zl g32 (z9 16)=qZ g32);let h7:K.N (z3 32) (z9 32) →+ K.N (qy g32) (qZ g32):=K.k5 (wd g32) (vO g32);obtain⟨x,hh⟩:=kC g32 m;have h2:V x=m:=hh;let y:K.N (qy g32) (qZ g32):=h7 f;obtain⟨ε,h9,hc⟩:=Q x h2;have he:x.1^2=ε•y.1:=hc
 have hp:V y=0:=Q6 <| by
  change K.l (zl g32) (K.l (wd g32) f.1)=0
  rw[<- Q7,<- K.o,
   show(wd g32).comp (zl g32)=(const Unit (z9 32)).comp (const (z3 16) ()) from Q1 (vN g32),
   K.o,Q7,
   K.k4.injective ((K.k0.mp f.2).trans (QP K.k4).symm),QP]
 have hf:yx (qZ g32) y=g•y:=by dsimp only[y,h7];rw[vR,s,QR]
 have hg:yG (qZ g32) y=i•y:=by dsimp only[y,h7];rw[vS,q,QR]
 have h3:∀ u:K.N (qy g32) (qZ g32),V u=0->∃ c:ℤ,u=c•y:=fun u hu=>by obtain⟨w,hw⟩:=z0z g32 u hu;refine ⟨n.symm w,?_⟩;rw[show w=n.symm w•f from (r (n.symm w) ▸ n.apply_symm_apply w).symm,QR] at hw;exact hw.symm
 have h5:∀ c₁ c₂:ℤ,c₁•y=c₂•y->c₁=c₂:=fun c₁ c₂ h=>
  n.injective (by rw[r,r];exact z07 g32 (by rw[QR,QR];exact h))
 obtain⟨a,hA⟩:=h3 (yx (qZ g32) x-j•x) (by
  have hi:V (yx (qZ g32) x)=yx (z9 16) (V x):=(vR (zl g32) (rfl:zl g32 (z9 16)=qZ g32) x).symm
  rw[QN,QR,hi,h2,W,UC])
 have ha:yx (qZ g32) x=j•x+a•y:=Ur hA
 obtain⟨b,hB⟩:=h3 (yG (qZ g32) x-E•x) (by
  have hj:V (yG (qZ g32) x)=yG (z9 16) (V x):=(vS (zl g32) (rfl:zl g32 (z9 16)=qZ g32) x).symm
  rw[QN,QR,hj,h2,v,UC])
 have hb:yG (qZ g32) x=E•x+b•y:=Ur hB;obtain⟨z,hz⟩:=z0n x.1;have hl:z∈K.N (qy g32) (qZ g32):=by rw[K.k0];have h0:K.k1 (qZ g32) (2*z)=0:=(by have hq:K.k1 (qZ g32) (wi x.1)=0:=K.k0.mp (yx (qZ g32) x).2;rw[<- hz,QN,map_pow,K.k0.mp x.2,hq];norm_num);rw[QO,map_ofNat] at h0;omega
 let zR:K.N (qy g32) (qZ g32):=⟨z,hl⟩
 have h8:(2:ℤ)•zR=j•x+(a-ε)•y:=Q6 <| by
  change(2:ℤ)•z=j•x.1+(a-ε)•y.1;have hm:wi x.1=j•x.1+a•y.1:=QT Subtype.val ha;rw[two_zsmul,<- two_mul,<- hz,hm,he,sub_smul];abel
 have hr:V zR=t•m:=by have hn:=QT V h8;rw[QR,QM,QR,QR,h2,hp,QI,Uu] at hn;have hk:V zR=p.symm (V zR)•m:=(R (p.symm (V zR)) ▸ p.apply_symm_apply (V zR)).symm;rw[hk,QF] at hn;have hx:p (2*p.symm (V zR))=p j:=(by rw[R,R];exact hn);have ho:p.symm (V zR)=t:=(by have:=p.injective hx;omega);rw[hk,ho]
 obtain⟨d,hD⟩:=h3 (zR-t•x) (by rw[QN,QR,hr,h2,UC]);have hd:2*d=a-ε:=(by rw[Ur hD,QJ,QF,QF,P] at h8;exact h5 _ _ (Vx h8))
 have h6:E*a+g*b=j*b+i*a:=h5 _ _ <| by
  have h1:yx (qZ g32) (yG (qZ g32) x)=yG (qZ g32) (yx (qZ g32) x):=Q6 (z05 x.1);rw[hb,QM,QR,QR,ha,hf,QJ,QF,QF,QF,Uz,<- QK] at h1;rw[QM,QR,QR,hb,hg,QJ,QF,QF,QF,Uz,<- QK] at h1;rw[UB E j,UB b g,UB a i] at h1;exact Vx h1
 rw[U,S,M,H] at h6;rcases h9 with rfl | rfl <;> omega
end
end MO264799
open MO264799 in
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_264799.main):=by
 intro hmain
 obtain⟨s,hs_cont,hs_orb⟩:=hmain 16 (by omega) ⟨4,by norm_num⟩;let D:HopfData:=z0I s hs_cont hs_orb
 exact kE D (zC 7) (zC 15) (qQ 7) (yl 7) (qQ 15) (yl 15) (2^7) (2^8) (3^8) (2^16) (3^16)
  (by norm_num) rfl rfl rfl rfl
  (j6 7) (j7 7)
  (j6 15) (j7 15)
  (fun x hx=>z03 D x hx)
end
