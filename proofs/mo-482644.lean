import OMAStatements.S_mo_482644
import Mathlib

namespace OMA.P_mo_482644

open OMA.S_mo_482644
open Finset Matrix LinearMap Submodule
noncomputable section
abbrev R:=ℝ
abbrev R2:=ℝ × ℝ
abbrev F3:=Fin 3
abbrev F6:=Fin 62
abbrev F1:=Fin 31
abbrev F8:=Fin 58
abbrev F9:=Fin 59
abbrev R3:=Fin 3->ℝ
abbrev E8:=Fin 58->ℝ
abbrev E9:=Fin 59->ℝ
abbrev E6:=Fin 62->ℝ
abbrev FS:=Finset (Fin 62)
abbrev M3:=Matrix (Fin 3) (Fin 3) ℝ
abbrev PE:=@ProjectivelyEquivalent
abbrev VE:=@IsVertexEnumeration
abbrev LI:=@LinearIndependent
abbrev Fc:=@Fin.cons
abbrev VH:=@vertexHull
abbrev M1:=@map_smul
abbrev M2:=@map_add
abbrev Oi:=@Or.inl
abbrev Oj:=@Or.inr
abbrev Q0:=@Pi.smul_apply
abbrev Q1:=@Pi.add_apply
abbrev Q2:=@Pi.zero_apply
abbrev Q3:=@Pi.neg_apply
abbrev Sm:=@smul_eq_mul
abbrev Q4:=@Finset.sum_apply
abbrev Cz:=@Matrix.cons_val_zero
abbrev Co:=@Matrix.cons_val_one
abbrev Mi:=@Finset.mem_insert
abbrev Ms:=@Finset.mem_singleton
abbrev Si:=@Finset.sum_insert
abbrev Sp:=@Finset.sum_pair
abbrev Mu:=@Finset.mem_univ
abbrev Cf:=@congr_fun
abbrev Ca:=@congr_arg
abbrev Q5:=@le_of_lt
abbrev Q6:=@ne_of_gt
abbrev sC:=@subset_convexHull
abbrev Ss:=@Finset.sum_subset
abbrev Su:=@Finset.subset_univ
abbrev Mf:=@Finset.mem_filter
abbrev Sa:=@Finset.sum_add_distrib
abbrev Q7:=@Finset.sum_sub_distrib
abbrev Sg:=@Finset.sum_congr
abbrev Q8:=@Finset.sum_mul
abbrev Q9:=@Finset.mul_sum
abbrev Qa:=@mul_pos
abbrev Qb:=@mul_nonneg
abbrev Qc:=@mul_ne_zero
abbrev Qd:=@inv_mul_cancel₀
abbrev Qe:=@add_neg_cancel
abbrev Qf:=@neg_smul
abbrev Qg:=@smul_smul
abbrev Qh:=@add_assoc
abbrev Qi:=@add_zero
abbrev Qj:=@zero_smul
abbrev Qk:=@smul_zero
abbrev Ql:=@sub_eq_add_neg
abbrev Fe:=@Fin.ext
abbrev Qm:=@Fin.sum_univ_three
abbrev Qn:=@Matrix.mulVec_smul
abbrev Qo:=@Matrix.mulVec_mulVec
abbrev Qp:=@Matrix.mulVec_zero
abbrev Qq:=@Matrix.mulVec_sum
abbrev Qr:=@Matrix.one_mulVec
abbrev Qs:=@Matrix.nonsing_inv_mul
abbrev Qu:=@Module.finrank_fin_fun
abbrev Qw:=@Finset.mem_of_mem_erase
abbrev Qx:=@Finset.ne_of_mem_erase
abbrev Qy:=@Finset.sum_comm
abbrev Qz:=@Finset.sum_eq_zero
abbrev W0:=@Finset.sum_nonneg
abbrev W1:=@Finset.smul_sum
abbrev W2:=@Finset.sum_neg_distrib
abbrev W3:=@lt_of_le_of_ne
abbrev W4:=@lt_or_gt_of_ne
abbrev Mz:=@mul_zero
abbrev Zm:=@zero_mul
abbrev W5:=@mul_eq_zero
abbrev Iu:=@isUnit_iff_ne_zero
abbrev Mr:=@LinearMap.mem_range_self
abbrev W6:=@List.mem_finRange
abbrev W7:=@List.all_eq_true
abbrev Ch:=@convex_convexHull
abbrev W8:=@Finset.affineCombination_eq_linear_combination
abbrev W9:=@Finset.sum_add_sum_compl
abbrev Wb:=@Set.mem_ofPred_eq
def _D:Set (R2):=
 {z | 0 < z.1/\0 < z.2 ∧
  33*z.1^2*z.2+6*z.2+8*z.1*z.2^2+6*z.1=42*z.1*z.2}
def z0:R2:=(3/7,6/7)
lemma _g:z0∈_D:=by simp only[_D,z0,Wb];norm_num
lemma _aj {z:R2} (hz:z∈_D):421/1000<=z.1/\z.1<=431/1000/\854/1000<=z.2/\z.2<=878/1000:=by
 rcases hz with ⟨hx,hy,heq⟩;have h1:(23094/10000:R)*(3*z.2)<=4*z.2^2+3:=by nlinarith [sq_nonneg (2*z.2-173205/100000)]
 have h2:(46904/10000:R)*(2*z.1)<=11*z.1^2+2:=by nlinarith [sq_nonneg (11*z.1-46904/10000)]
 have w:33*z.1^2+6<=(42-6*(23094/10000))*z.1:=by nlinarith
 have q:8*z.2^2+6<=(42-6*(46904/10000))*z.2:=by nlinarith
 refine ⟨?_,?_,?_,?_⟩<;>nlinarith
lemma _al:IsCompact _D:=by
 have q:_D=(Set.Icc (421/1000:R) (431/1000) ×ˢ Set.Icc (854/1000:R) (878/1000)) ∩
  {z:R2 | 33*z.1^2*z.2+6*z.2+8*z.1*z.2^2+6*z.1 =
   42*z.1*z.2}:=by
  ext z;constructor
  . intro hz;have hb:=_aj hz;exact ⟨⟨⟨hb.1,hb.2.1⟩,⟨hb.2.2.1,hb.2.2.2⟩⟩,hz.2.2⟩
  . rintro ⟨⟨⟨hx1,_⟩,⟨hy1,_⟩⟩,heq⟩;exact ⟨by linarith,by linarith,heq⟩
 rw[q];refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq ?_ ?_)<;>fun_prop
lemma _a6:(Prod.fst '' _D).Infinite:=by
 have k:Set.Icc (425/1000:R) (428/1000)⊆Prod.fst '' _D:=by
  intro x hx;let f:R->R:=fun y=>
   33*x^2*y+6*y+8*x*y^2+6*x-42*x*y
  have h:ContinuousOn f (Set.Icc (866/1000) (9/10)):=by fun_prop
  have w:f (866/1000)<=0:=by dsimp[f];nlinarith [hx.1,hx.2,sq_nonneg (x-4264/10000)]
  have q:0<=f (9/10):=by dsimp[f];nlinarith [hx.1,hx.2,sq_nonneg (x-4264/10000)]
  have h0:(0:R)∈Set.Icc (f (866/1000)) (f (9/10)):=⟨w,q⟩;obtain ⟨y,hy,hfy⟩:=intermediate_value_Icc (by norm_num:(866/1000:R)<=9/10) h h0;refine ⟨(x,y),⟨by linarith [hx.1],by linarith [hy.1],?_⟩,rfl⟩
  dsimp[f] at hfy;linarith
 exact (Set.Icc_infinite (by norm_num:(425/1000:R) < 428/1000)).mono k
def _a (a b c:R3):R:=
 a 0*(b 1*c 2-b 2*c 1) -
 a 1*(b 0*c 2-b 2*c 0) +
 a 2*(b 0*c 1-b 1*c 0)
lemma _z (a b c:R3):_a b a c=-_a a b c:=by simp only[_a];ring
lemma _M (a b c:R3):_a a c b=-_a a b c:=by simp only[_a];ring
lemma _7 (a c:R3):_a a a c=0:=by simp only[_a];ring
lemma _ae (a b:R3):_a a b b=0:=by simp only[_a];ring
lemma _af (a b:R3):_a a b a=0:=by simp only[_a];ring
lemma _B (t:R) (a b c:R3):_a (t•a) b c=t*_a a b c:=by simp only[_a,Q0,Sm];ring
lemma _v (t:R) (a b c:R3):_a a (t•b) c=t*_a a b c:=by simp only[_a,Q0,Sm];ring
lemma _l (t:R) (a b c:R3):_a a b (t•c)=t*_a a b c:=by simp only[_a,Q0,Sm];ring
lemma _F (a b c:R3):_a (-a) b c=-_a a b c:=by simp only[_a,Q3];ring
lemma _I (a b c:R3):_a a (-b) c=-_a a b c:=by simp only[_a,Q3];ring
lemma _H (a b c:R3):_a a b (-c)=-_a a b c:=by simp only[_a,Q3];ring
lemma _X (M:M3) (a b c:R3):_a (M.mulVec a) (M.mulVec b) (M.mulVec c)=M.det*_a a b c:=by simp only[_a,Matrix.mulVec,dotProduct,Qm,det_fin_three];ring
lemma _ai (a b c d:R3):_a b c d•a-_a a c d•b+_a a b d•c-_a a b c•d=0:=by
 ext r;fin_cases r <;>
  simp only[_a,Pi.sub_apply,Q1,Q0,Sm,Q2,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>ring
lemma _Q {a b c:R3} {r1 r2 r3:R} (hne:r1≠0\/r2≠0\/r3≠0) (q:r1•a+r2•b+r3•c=0):_a a b c=0:=by
 have h0:r1*a 0+r2*b 0+r3*c 0=0:=by simpa[Q1,Q0] using Cf q 0
 have h1:r1*a 1+r2*b 1+r3*c 1=0:=by simpa[Q1,Q0] using Cf q 1
 have h2:r1*a 2+r2*b 2+r3*c 2=0:=by simpa[Q1,Q0] using Cf q 2
 rcases hne with hr | hr | hr
 . apply mul_left_cancel₀ hr;simp only[_a,Mz];linear_combination (b 1*c 2-b 2*c 1)*h0-(b 0*c 2-b 2*c 0)*h1 +
    (b 0*c 1-b 1*c 0)*h2
 . apply mul_left_cancel₀ hr;simp only[_a,Mz];linear_combination -(a 1*c 2-a 2*c 1)*h0+(a 0*c 2-a 2*c 0)*h1 -
    (a 0*c 1-a 1*c 0)*h2
 . apply mul_left_cancel₀ hr;simp only[_a,Mz];linear_combination (a 1*b 2-a 2*b 1)*h0-(a 0*b 2-a 2*b 0)*h1 +
    (a 0*b 1-a 1*b 0)*h2
def V (z:R2) (i:F1):R3:=
 let x:=z.1
 let y:=z.2
 match i.val with
 | 0=>![0,0,1]
 | 1=>![1,0,0]
 | 2=>![0,1,0]
 | 3=>![1,1,1]
 | 4=>![1,0,1]
 | 5=>![0,1,1]
 | 6=>![1,1,0]
 | 7=>![1,-1,0]
 | 8=>![1,2,1]
 | 9=>![1,2,0]
 | 10=>![1,3,1]
 | 11=>![1,3,0]
 | 12=>![0,3,1]
 | 13=>![3,0,1]
 | 14=>![1,4,1]
 | 15=>![0,4,1]
 | 16=>![3,-4,0]
 | 17=>![1,4,0]
 | 18=>![-1,7,2]
 | 19=>![0,11,2]
 | 20=>![2,-11,0]
 | 21=>![1,-4,0]
 | 22=>![x,1,1]
 | 23=>![x,1,x]
 | 24=>![x^2,1,x]
 | 25=>![0,11*x^2+2,2*x]
 | 26=>![y,1,1]
 | 27=>![y,1,y]
 | 28=>![y^2,1,y]
 | 29=>![0,4*y^2+3,3*y]
 | 30=>![-11*x^2+7*x-2,28*x,8*x]
 | _=>![0,0,0]
def G (z:R2) (k:F6):R3:=
 if k.val % 2=0 then V z ⟨k.val/2,by omega⟩ else -V z ⟨k.val/2,by omega⟩
lemma _a8 (i:F1):Continuous (fun z=>V z i):=by
 refine continuous_pi fun r=>?_
 fin_cases i<;>fin_cases r<;>dsimp[V]<;>fun_prop
lemma _S (k:F6):Continuous (fun z=>G z k):=by
 dsimp[G];split_ifs
 . exact _a8 _
 . exact (_a8 _).neg
lemma _6 (z:R2) (i:F1):G z ⟨2*i.val,by omega⟩=V z i:=by simp[G]
lemma _ap (z:R2) (i:F1):G z ⟨2*i.val+1,by omega⟩=-V z i:=by
 have h1:(2*i.val+1) % 2≠0:=by omega
 have h2:(2*i.val+1)/2=i.val:=by omega
 simp[G,h2]
lemma _aw (z:R2):∑ k:F6,G z k=0:=by
 let e:F1 × Fin 2 ≃ F6:=
  { toFun:=fun p=>⟨2*p.1.val+p.2.val,by omega⟩
    invFun:=fun k=>(⟨k.val/2,by omega⟩,⟨k.val % 2,by omega⟩)
    left_inv:=fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩=>by ext<;>dsimp<;>omega
    right_inv:=fun ⟨k,hk⟩=>by ext;dsimp;omega }
 rw[<-e.sum_comp,Fintype.sum_prod_type];apply Qz;intro i _;rw[Fin.sum_univ_two];dsimp[e];rw[_6,_ap,Qe]
lemma _C (t:R):max t 0-max (-t) 0=t:=by rcases le_or_gt 0 t with h | h<;>[rw[max_eq_left h,max_eq_right (by linarith)];rw[max_eq_right (Q5 h),max_eq_left (by linarith)]]<;>ring
lemma _R (z:R2):G z 0=![0,0,1]/\G z 1=![0,0,-1]/\G z 2=![1,0,0]/\G z 3=![-1,0,0]/\G z 4=![0,1,0]/\G z 5=![0,-1,0]:=by refine ⟨?_,?_,?_,?_,?_,?_⟩<;>simp[G,V]
inductive C0 where
 | c (a:Int)
 | u (a0 a1 a2:Int)
 | v (b0 b1 b2:Int)
def C0.eval (u v:R):C0->R
 | .c a=>(a:R)
 | .u a0 a1 a2=>(a0:R)+(a1:R)*u+(a2:R)*u^2
 | .v b0 b1 b2=>(b0:R)+(b1:R)*v+(b2:R)*v^2
def _L (i:F1):C0 × C0 × C0:=
 match i.val with
 | 0=>(.c 0,.c 0,.c 1)
 | 1=>(.c 1,.c 0,.c 0)
 | 2=>(.c 0,.c 1,.c 0)
 | 3=>(.c 1,.c 1,.c 1)
 | 4=>(.c 1,.c 0,.c 1)
 | 5=>(.c 0,.c 1,.c 1)
 | 6=>(.c 1,.c 1,.c 0)
 | 7=>(.c 1,.c (-1),.c 0)
 | 8=>(.c 1,.c 2,.c 1)
 | 9=>(.c 1,.c 2,.c 0)
 | 10=>(.c 1,.c 3,.c 1)
 | 11=>(.c 1,.c 3,.c 0)
 | 12=>(.c 0,.c 3,.c 1)
 | 13=>(.c 3,.c 0,.c 1)
 | 14=>(.c 1,.c 4,.c 1)
 | 15=>(.c 0,.c 4,.c 1)
 | 16=>(.c 3,.c (-4),.c 0)
 | 17=>(.c 1,.c 4,.c 0)
 | 18=>(.c (-1),.c 7,.c 2)
 | 19=>(.c 0,.c 11,.c 2)
 | 20=>(.c 2,.c (-11),.c 0)
 | 21=>(.c 1,.c (-4),.c 0)
 | 22=>(.u 426 5 0,.c 1000,.c 1000)
 | 23=>(.u 426 5 0,.c 1000,.u 426 5 0)
 | 24=>(.u 181476 4260 25,.c 1000000,.u 426000 5000 0)
 | 25=>(.c 0,.u 3996236 46860 275,.u 852000 10000 0)
 | 26=>(.v 866 12 0,.c 1000,.c 1000)
 | 27=>(.v 866 12 0,.c 1000,.v 866 12 0)
 | 28=>(.v 749956 20784 144,.c 1000000,.v 866000 12000 0)
 | 29=>(.c 0,.v 5999824 83136 576,.v 2598000 36000 0)
 | 30=>(.u (-1014236) (-11860) (-275),.u 11928000 140000 0,.u 3408000 40000 0)
 | _=>(.c 0,.c 0,.c 0)
def _w (i:F1):R:=
 match i.val with
 | 22 | 23 | 26 | 27=>1000
 | 24 | 25 | 28 | 29 | 30=>1000000
 | _=>1
lemma _r (i:F1):0 < _w i:=by fin_cases i<;>norm_num [_w]
lemma _3 (i:F1) (u v:R):let (c0,c1,c2):=_L i
 ![c0.eval u v,c1.eval u v,c2.eval u v] =
  _w i•V ((426+5*u)/1000,(866+12*v)/1000) i:=by
 fin_cases i<;>ext r<;>fin_cases r <;>
  simp[_w,C0.eval,V]<;>ring
structure P5 where
 a:Int:=0
 b:Int:=0
 c:Int:=0
 d:Int:=0
 e:Int:=0
 f:Int:=0
 g:Int:=0
 h:Int:=0
 i:Int:=0
 j:Int:=0
 k:Int:=0
 l:Int:=0
 m:Int:=0
 n:Int:=0
 o:Int:=0
 p:Int:=0
 q:Int:=0
 r:Int:=0
 s:Int:=0
 t:Int:=0
 u:Int:=0
 deriving DecidableEq
def P5.eval (u v:R) (p:P5):R:=
 (p.a:R)+(p.b:R)*u+(p.c:R)*u^2+(p.d:R)*u^3 +
  (p.e:R)*u^4+(p.f:R)*u^5 +
 ((p.g:R)+(p.h:R)*u+(p.i:R)*u^2+(p.j:R)*u^3 +
  (p.k:R)*u^4)*v +
 ((p.l:R)+(p.m:R)*u+(p.n:R)*u^2+(p.o:R)*u^3)*v^2 +
 ((p.p:R)+(p.q:R)*u+(p.r:R)*u^2)*v^3 +
 ((p.s:R)+(p.t:R)*u)*v^4 +
 (p.u:R)*v^5
def P5.add (p q:P5):P5:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,
  p.g+q.g,p.h+q.h,p.i+q.i,p.j+q.j,p.k+q.k,
  p.l+q.l,p.m+q.m,p.n+q.n,p.o+q.o,
  p.p+q.p,p.q+q.q,p.r+q.r,
  p.s+q.s,p.t+q.t,
  p.u+q.u⟩
def P5.sub (p q:P5):P5:=
 ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,p.e-q.e,p.f-q.f,
  p.g-q.g,p.h-q.h,p.i-q.i,p.j-q.j,p.k-q.k,
  p.l-q.l,p.m-q.m,p.n-q.n,p.o-q.o,
  p.p-q.p,p.q-q.q,p.r-q.r,
  p.s-q.s,p.t-q.t,
  p.u-q.u⟩
def P5.p12 (k:Int) (p:P5):P5:=
 if k == 0 then {} else if k == 1 then p else
 ⟨k*p.a,k*p.b,k*p.c,k*p.d,k*p.e,k*p.f,
  k*p.g,k*p.h,k*p.i,k*p.j,k*p.k,
  k*p.l,k*p.m,k*p.n,k*p.o,
  k*p.p,k*p.q,k*p.r,
  k*p.s,k*p.t,
  k*p.u⟩
def P5.p9 (c:C0) (p:P5):P5:=
 match c with
 | .c a=>p.p12 a
 | .u a0 a1 a2=>
  ⟨a0*p.a,
   a0*p.b+a1*p.a,
   a0*p.c+a1*p.b+a2*p.a,
   a0*p.d+a1*p.c+a2*p.b,
   a0*p.e+a1*p.d+a2*p.c,
   a0*p.f+a1*p.e+a2*p.d,
   a0*p.g,
   a0*p.h+a1*p.g,
   a0*p.i+a1*p.h+a2*p.g,
   a0*p.j+a1*p.i+a2*p.h,
   a0*p.k+a1*p.j+a2*p.i,
   a0*p.l,
   a0*p.m+a1*p.l,
   a0*p.n+a1*p.m+a2*p.l,
   a0*p.o+a1*p.n+a2*p.m,
   a0*p.p,
   a0*p.q+a1*p.p,
   a0*p.r+a1*p.q+a2*p.p,
   a0*p.s,
   a0*p.t+a1*p.s,
   a0*p.u⟩
 | .v b0 b1 b2=>
  ⟨b0*p.a,b0*p.b,b0*p.c,b0*p.d,b0*p.e,b0*p.f,
   b0*p.g+b1*p.a,b0*p.h+b1*p.b,b0*p.i+b1*p.c,b0*p.j+b1*p.d,b0*p.k+b1*p.e,
   b0*p.l+b1*p.g+b2*p.a,b0*p.m+b1*p.h+b2*p.b,b0*p.n+b1*p.i+b2*p.c,b0*p.o+b1*p.j+b2*p.d,
   b0*p.p+b1*p.l+b2*p.g,b0*p.q+b1*p.m+b2*p.h,b0*p.r+b1*p.n+b2*p.i,
   b0*p.s+b1*p.p+b2*p.l,b0*p.t+b1*p.q+b2*p.m,
   b0*p.u+b1*p.s+b2*p.p⟩
def C0.t:C0->P5
 | .c a=>{ a:=a }
 | .u a0 a1 a2=>{ a:=a0,b:=a1,c:=a2 }
 | .v b0 b1 b2=>{ a:=b0,g:=b1,l:=b2 }
def P5.p11 (p:P5):Prop:=
 p.e=0/\p.f=0/\p.j=0/\p.k=0/\p.n=0/\p.o=0 ∧
 p.q=0/\p.r=0/\p.s=0/\p.t=0/\p.u=0
def P5.p6 (c:C0) (p:P5):Prop:=
 match c with
 | .c _=>True
 | .u _ a1 a2=>
  (a1=0\/(p.f=0/\p.k=0/\p.o=0/\p.r=0/\p.t=0/\p.u=0)) ∧
  (a2=0\/(p.e=0/\p.f=0/\p.j=0/\p.k=0/\p.n=0/\p.o=0 ∧
   p.q=0/\p.r=0/\p.s=0/\p.t=0/\p.u=0))
 | .v _ b1 b2=>
  (b1=0\/(p.f=0/\p.k=0/\p.o=0/\p.r=0/\p.t=0/\p.u=0)) ∧
  (b2=0\/(p.e=0/\p.f=0/\p.j=0/\p.k=0/\p.n=0/\p.o=0 ∧
   p.q=0/\p.r=0/\p.s=0/\p.t=0/\p.u=0))
def P5.p5 (c:C0) (p:P5):Bool:=
 match c with
 | .c _=>true
 | .u _ a1 a2=>
  (a1 == 0 || (p.f == 0 && p.k == 0 && p.o == 0 && p.r == 0 && p.t == 0 && p.u == 0)) &&
  (a2 == 0 || (p.e == 0 && p.f == 0 && p.j == 0 && p.k == 0 && p.n == 0 && p.o == 0 &&
   p.q == 0 && p.r == 0 && p.s == 0 && p.t == 0 && p.u == 0))
 | .v _ b1 b2=>
  (b1 == 0 || (p.f == 0 && p.k == 0 && p.o == 0 && p.r == 0 && p.t == 0 && p.u == 0)) &&
  (b2 == 0 || (p.e == 0 && p.f == 0 && p.j == 0 && p.k == 0 && p.n == 0 && p.o == 0 &&
   p.q == 0 && p.r == 0 && p.s == 0 && p.t == 0 && p.u == 0))
lemma P5.p3 {c:C0} {p:P5} (h:p.p5 c=true):p.p6 c:=by cases c<;>simp[P5.p5,P5.p6] at h ⊢<;>tauto
lemma P5.p10 (u v:R) (p q:P5):(p.add q).eval u v=p.eval u v+q.eval u v:=by simp only[P5.add,P5.eval,Int.cast_add];ring
lemma P5.p8 (u v:R) (p q:P5):(p.sub q).eval u v=p.eval u v-q.eval u v:=by simp only[P5.sub,P5.eval,Int.cast_sub];ring
lemma P5.p7 (u v:R) (k:Int) (p:P5):(p.p12 k).eval u v=(k:R)*p.eval u v:=by
 unfold P5.p12;split_ifs with h0 h1
 . simp[beq_iff_eq.mp h0,P5.eval]
 . simp[beq_iff_eq.mp h1]
 . simp only[P5.eval,Int.cast_mul];ring
lemma C0.toP5_eval (u v:R) (c:C0):c.t.eval u v=c.eval u v:=by cases c<;>simp[C0.t,C0.eval,P5.eval]
lemma P5.p4 (u v:R) (c:C0) (p:P5) (h:p.p6 c):(p.p9 c).eval u v=c.eval u v*p.eval u v:=by
 cases c with
 | c a=>simp[P5.p9,C0.eval,P5.p7]
 | u a0 a1 a2=>
  rcases h with ⟨h1,h2⟩;rcases h1 with rfl | ⟨h50,h41,h32,h23,h14,h05⟩ <;>
  rcases h2 with rfl | ⟨h40,h50',h31,h41',h22,h32',h13,h23',h04,h14',h05'⟩ <;>
  simp_all [P5.p9,C0.eval,P5.eval]<;>ring
 | v b0 b1 b2=>
  rcases h with ⟨h1,h2⟩;rcases h1 with rfl | ⟨h50,h41,h32,h23,h14,h05⟩ <;>
  rcases h2 with rfl | ⟨h40,h50',h31,h41',h22,h32',h13,h23',h04,h14',h05'⟩ <;>
  simp_all [P5.p9,C0.eval,P5.eval]<;>ring
def _a7 (i j k:F1):P5:=
 let (a0,a1,a2):=_L i
 let (b0,b1,b2):=_L j
 let (c0,c1,c2):=_L k
 let m0:=(P5.p9 b1 c2.t).sub (P5.p9 b2 c1.t)
 let m1:=(P5.p9 b0 c2.t).sub (P5.p9 b2 c0.t)
 let m2:=(P5.p9 b0 c1.t).sub (P5.p9 b1 c0.t)
 ((P5.p9 a0 m0).sub (P5.p9 a1 m1)).add (P5.p9 a2 m2)
def _0 (i j k:F1):Bool:=
 let (a0,a1,a2):=_L i
 let (b0,b1,b2):=_L j
 let (c0,c1,c2):=_L k
 let m0:=(P5.p9 b1 c2.t).sub (P5.p9 b2 c1.t)
 let m1:=(P5.p9 b0 c2.t).sub (P5.p9 b2 c0.t)
 let m2:=(P5.p9 b0 c1.t).sub (P5.p9 b1 c0.t)
 c2.t.p5 b1 && c1.t.p5 b2 &&
 c2.t.p5 b0 && c0.t.p5 b2 &&
 c1.t.p5 b0 && c0.t.p5 b1 &&
 m0.p5 a0 && m1.p5 a1 && m2.p5 a2
lemma _2 (i j k:F1) (q:_0 i j k=true) (u v:R):(_a7 i j k).eval u v = _w i*_w j*_w k * _a (V ((426+5*u)/1000,(866+12*v)/1000) i) (V ((426+5*u)/1000,(866+12*v)/1000) j) (V ((426+5*u)/1000,(866+12*v)/1000) k):=by
 have hi:=_3 i u v;have hj:=_3 j u v;have hk:=_3 k u v;unfold _0 at q;unfold _a7;rcases hpi:_L i with ⟨a0,a1,a2⟩;rcases hpj:_L j with ⟨b0,b1,b2⟩;rcases hpk:_L k with ⟨c0,c1,c2⟩;rw[hpi] at hi q;rw[hpj] at hj q;rw[hpk] at hk q;simp only[Bool.and_eq_true] at q;rcases q with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩;rw[P5.p10,P5.p8,P5.p4 _ _ _ _ (P5.p3 h7),P5.p4 _ _ _ _ (P5.p3 h8),P5.p4 _ _ _ _ (P5.p3 h9),P5.p8,P5.p8,P5.p8,P5.p4 _ _ _ _ (P5.p3 h1),P5.p4 _ _ _ _ (P5.p3 h2),P5.p4 _ _ _ _ (P5.p3 h3),P5.p4 _ _ _ _ (P5.p3 h4),P5.p4 _ _ _ _ (P5.p3 h5),P5.p4 _ _ _ _ (P5.p3 h6),C0.toP5_eval,C0.toP5_eval,C0.toP5_eval];dsimp only at hi hj hk;have w:_a ![a0.eval u v,a1.eval u v,a2.eval u v] ![b0.eval u v,b1.eval u v,b2.eval u v] ![c0.eval u v,c1.eval u v,c2.eval u v] = _w i*_w j*_w k * _a (V ((426+5*u)/1000,(866+12*v)/1000) i) (V ((426+5*u)/1000,(866+12*v)/1000) j) (V ((426+5*u)/1000,(866+12*v)/1000) k):=by rw[hi,hj,hk,_B,_v,_l];ring
 rw[<-w];simp only[_a,Cz,Co,Matrix.cons_val]
def P5.err (p:P5):Nat:=
 p.b.natAbs+p.c.natAbs+p.d.natAbs+p.e.natAbs+p.f.natAbs +
 p.g.natAbs+p.h.natAbs+p.i.natAbs+p.j.natAbs+p.k.natAbs +
 p.l.natAbs+p.m.natAbs+p.n.natAbs+p.o.natAbs +
 p.p.natAbs+p.q.natAbs+p.r.natAbs +
 p.s.natAbs+p.t.natAbs +
 p.u.natAbs
lemma _ac {c:Int} {t:R} (ht:|t|<=1):|(c:R)*t|<=(c.natAbs:R):=by
 rw[abs_mul,<-Int.cast_abs,<-Int.natCast_natAbs]
 calc (c.natAbs:R)*|t|<=(c.natAbs:R)*1:=
  mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  _=(c.natAbs:R):=mul_one _
lemma _5 {t:R} (ht:|t|<=1) (n:ℕ):|t^n|<=1:=by rw[abs_pow];exact pow_le_one₀ (abs_nonneg t) ht
lemma _a1 {u v:R} (hu:|u|<=1) (hv:|v|<=1) (a b:ℕ):
 |u^a*v^b|<=1:=by
 rw[abs_mul]
 calc |u^a| * |v^b|<=1*1:=
  mul_le_mul (_5 hu a) (_5 hv b) (abs_nonneg _) zero_le_one
  _=1:=one_mul 1
lemma P5.p0 (p:P5) {u v:R} (hu:|u|<=1) (hv:|v|<=1):
 |p.eval u v-(p.a:R)|<=(p.err:R):=by
 have q1:p.eval u v-(p.a:R) =
  (p.b:R)*(u^1*v^0)+(p.c:R)*(u^2*v^0) +
  (p.d:R)*(u^3*v^0)+(p.e:R)*(u^4*v^0) +
  (p.f:R)*(u^5*v^0)+(p.g:R)*(u^0*v^1) +
  (p.h:R)*(u^1*v^1)+(p.i:R)*(u^2*v^1) +
  (p.j:R)*(u^3*v^1)+(p.k:R)*(u^4*v^1) +
  (p.l:R)*(u^0*v^2)+(p.m:R)*(u^1*v^2) +
  (p.n:R)*(u^2*v^2)+(p.o:R)*(u^3*v^2) +
  (p.p:R)*(u^0*v^3)+(p.q:R)*(u^1*v^3) +
  (p.r:R)*(u^2*v^3)+(p.s:R)*(u^0*v^4) +
  (p.t:R)*(u^1*v^4)+(p.u:R)*(u^0*v^5):=by
  simp only[P5.eval];ring
 rw[q1]
 have w:∀ (c:Int) (a b:ℕ),|(c:R)*(u^a*v^b)|<=(c.natAbs:R):=
  fun c a b=>_ac (_a1 hu hv a b)
 have z:∀ x y:R,|x+y|<=|x|+|y|:=abs_add_le
 have q0:∀ (x y a b:R),|x|<=a->|y|<=b->|x+y|<=a+b:=
  fun x y a b hx hy=>(z x y).trans (add_le_add hx hy)
 simp only[P5.err,Nat.cast_add]
 repeat' first | exact w _ _ _ | refine q0 _ _ _ _ ?_ (w _ _ _)
lemma P5.p2 {p:P5} {u v:R} (hu:|u|<=1) (hv:|v|<=1) (q:p.err < p.a.natAbs) (hc:0 < p.a):0 < p.eval u v:=by
 have hb:=p.p0 hu hv;have h1:(p.err:R) < (p.a.natAbs:R):=Nat.cast_lt.mpr q;have h2:(p.a.natAbs:R)=(p.a:R):=by rw[<-Int.cast_natCast,Int.natAbs_of_nonneg (Q5 hc)]
 have h3:=(abs_le.mp hb).1;linarith
lemma P5.p1 {p:P5} {u v:R} (hu:|u|<=1) (hv:|v|<=1) (w:p.err < p.a.natAbs) (hc:p.a < 0):p.eval u v < 0:=by
 have hb:=p.p0 hu hv;have h1:(p.err:R) < (p.a.natAbs:R):=Nat.cast_lt.mpr w;have h2:(p.a.natAbs:R)=-(p.a:R):=by
  have q:(p.a.natAbs:ℤ)=-p.a:=by omega
  have hr:((p.a.natAbs:ℤ):R)=((-p.a:ℤ):R):=congrArg Int.cast q;simpa using hr
 have h3:=(abs_le.mp hb).2;linarith
def _ar (i j k:F1):Bool:=
 if i.val == 21 && j.val == 29 && k.val == 30 then true
 else
  _0 i j k &&
  let p:=_a7 i j k
  decide (p={}) || (p.err < p.a.natAbs)
def _aa:Bool:=
 (List.finRange 31).all fun i=>
  (List.finRange 31).all fun j=>
   if i.val < j.val then
    (List.finRange 31).all fun k=>
     if j.val < k.val then _ar i j k else true
   else true
set_option maxHeartbeats 4000000 in
lemma _ak:_aa=true:=by decide
lemma _am {i j k:F1} (hij:i.val < j.val) (hjk:j.val < k.val):_ar i j k=true:=by have h:=_ak;unfold _aa at h;rw[W7] at h;have h1:=h i (W6 i);rw[W7] at h1;have h2:=h1 j (W6 j);rw[if_pos hij,W7] at h2;have h3:=h2 k (W6 k);rwa [if_pos hjk] at h3
lemma _m (i j k:F1) (w:_0 i j k=true) (q:_a7 i j k={}):_a (V z0 i) (V z0 j) (V z0 k)=0:=by
 let u:R:=(1000*z0.1-426)/5;let v:R:=(1000*z0.2-866)/12;have p:(426+5*u)/1000=z0.1:=by dsimp[u];ring
 have t:(866+12*v)/1000=z0.2:=by dsimp[v];ring
 have h:=_2 i j k w u v;rw[q,p,t] at h;have h0:P5.eval u v {}=0:=by simp[P5.eval]
 rw[h0] at h;have hs:0 < _w i*_w j*_w k:=
  Qa (Qa (_r i) (_r j)) (_r k)
 exact (W5.mp h.symm).resolve_left (Q6 hs)
lemma _h {z:R2} (hz:z∈_D) {i j k:F1} (hij:i.val < j.val) (hjk:j.val < k.val):(_a (V z i) (V z j) (V z k)=0<->_a (V z0 i) (V z0 j) (V z0 k)=0) ∧ (0 < _a (V z i) (V z j) (V z k)<->0 < _a (V z0 i) (V z0 j) (V z0 k)) ∧ (_a (V z i) (V z j) (V z k) < 0<->_a (V z0 i) (V z0 j) (V z0 k) < 0):=by
 by_cases n:i.val=21/\j.val=29/\k.val=30
 . rcases n with ⟨hi,hj,hk⟩;rw[show i=⟨21,by omega⟩ from Fe hi,show j=⟨29,by omega⟩ from Fe hj,show k=⟨30,by omega⟩ from Fe hk]
   have p:∀ w∈_D,_a (V w ⟨21,by omega⟩) (V w ⟨29,by omega⟩) (V w ⟨30,by omega⟩)=0:=fun w hw=>by
    simp only[_a,V,Cz,Co,Matrix.cons_val];linear_combination 4*hw.2.2
   rw[p z hz,p z0 _g];simp
 . have y:=_am hij hjk;have b:(i.val == 21 && j.val == 29 && k.val == 30)=false:=by simp only[Bool.and_eq_false_iff,beq_eq_false_iff_ne];tauto
   simp only[_ar,b,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at y;rcases y with ⟨f,p | t⟩
   . have e:∀ w:R2,_a (V w i) (V w j) (V w k)=0:=fun w=>by
      let u:=(1000*w.1-426)/5;let v:=(1000*w.2-866)/12;have h:=_2 i j k f u v;rw[p,show (426+5*u)/1000=w.1 by dsimp[u];ring,show (866+12*v)/1000=w.2 by dsimp[v];ring,show P5.eval u v {}=0 by simp[P5.eval]] at h
      exact (W5.mp h.symm).resolve_left (Q6 (Qa (Qa (_r i) (_r j)) (_r k)))
     rw[e z,e z0];simp
   . have q:∀ w∈_D,(0 < (_a7 i j k).a->0 < _a (V w i) (V w j) (V w k))/\((_a7 i j k).a < 0->_a (V w i) (V w j) (V w k) < 0):=fun w hw=>by
      have hb:=_aj hw;let u:=(1000*w.1-426)/5;let v:=(1000*w.2-866)/12;have hu:|u|<=1:=by rw[abs_le];dsimp[u];constructor<;>linarith
      have hv:|v|<=1:=by rw[abs_le];dsimp[v];constructor<;>linarith
      have h:=_2 i j k f u v;rw[show (426+5*u)/1000=w.1 by dsimp[u];ring,show (866+12*v)/1000=w.2 by dsimp[v];ring] at h
      have hs:0 < _w i*_w j*_w k:=Qa (Qa (_r i) (_r j)) (_r k);exact ⟨fun hc=>by have hp:=P5.p2 hu hv t hc;rw[h] at hp;exact (pos_iff_pos_of_mul_pos hp).mp hs,
       fun hc=>by have hn:=P5.p1 hu hv t hc;rw[h] at hn;nlinarith⟩
     have x:(_a7 i j k).a≠0:=fun h0=>by rw[h0] at t;simp at t
     rcases W4 x with g | m
     . have:=(q z hz).2 g;have:=(q z0 _g).2 g
       exact ⟨⟨fun h=>by linarith,fun h=>by linarith⟩,⟨fun h=>by linarith,fun h=>by linarith⟩,⟨fun _=>by assumption,fun _=>by assumption⟩⟩
     . have:=(q z hz).1 m;have:=(q z0 _g).1 m
       exact ⟨⟨fun h=>by linarith,fun h=>by linarith⟩,⟨fun _=>by assumption,fun _=>by assumption⟩,⟨fun h=>by linarith,fun h=>by linarith⟩⟩
lemma _a9 {z:R2} (hz:z∈_D) (i j k:F1):(_a (V z i) (V z j) (V z k)=0<->_a (V z0 i) (V z0 j) (V z0 k)=0) ∧ (0 < _a (V z i) (V z j) (V z k)<->0 < _a (V z0 i) (V z0 j) (V z0 k)) ∧ (_a (V z i) (V z j) (V z k) < 0<->_a (V z0 i) (V z0 j) (V z0 k) < 0):=by
 by_cases hij:i=j
 . subst hij;simp[_7]
 by_cases hjk:j=k
 . subst hjk;simp[_ae]
 by_cases hik:i=k
 . subst hik;simp[_af]
 have h1:i.val≠j.val:=fun h=>hij (Fe h)
 have h2:j.val≠k.val:=fun h=>hjk (Fe h)
 have h3:i.val≠k.val:=fun h=>hik (Fe h)
 have q:∀ a b:R,((a=0<->b=0)/\(0 < a<->0 < b)/\(a < 0<->b < 0)) → ((-a=0<->-b=0)/\(0 < -a<->0 < -b)/\(-a < 0<->-b < 0)):=by intro a b ⟨h0,hp,hn⟩;exact ⟨by simp[h0],by simp[hn],by simp[hp]⟩
 rcases W4 h1 with h1' | h1' <;>
 rcases W4 h2 with h2' | h2' <;>
 rcases W4 h3 with h3' | h3'
 . exact _h hz h1' h2'
 . omega
 ·
  have h:=q _ _ (_h hz h3' h2');rwa [<-_M (V z i),<-_M (V z0 i)] at h
 ·
  have h:=q _ _ (q _ _ (_h hz h3' h1'));simp only[neg_neg] at h;have e1:∀ w,_a (V w i) (V w j) (V w k)=_a (V w k) (V w i) (V w j):=fun w=>by
   rw[_M,_z,neg_neg]
  rwa [<-e1 z,<-e1 z0] at h
 ·
  have h:=q _ _ (_h hz h1' h3');rwa [<-_z (V z j),<-_z (V z0 j)] at h
 ·
  have h:=_h hz h2' h3';have e1:∀ w,_a (V w i) (V w j) (V w k)=_a (V w j) (V w k) (V w i):=fun w=>by
   rw[_z,_M,neg_neg]
  rwa [<-e1 z,<-e1 z0] at h
 . omega
 ·
  have h:=q _ _ (_h hz h2' h1');have e1:∀ w,_a (V w i) (V w j) (V w k)=-_a (V w k) (V w j) (V w i):=fun w=>by
   rw[_z,_M,_z,neg_neg]
  rwa [<-e1 z,<-e1 z0] at h
def _4:Bool:=
 (List.finRange 31).all fun i=>
  (List.finRange 31).all fun j=>
   if i.val < j.val then
    (List.finRange 31).any fun k=>
     let p:=_a7 i j k
     !decide (p={}) && (p.err < p.a.natAbs) && _0 i j k
   else true
set_option maxHeartbeats 2000000 in
lemma _a4:_4=true:=by decide
lemma _p {z:R2} (hz:z∈_D) {i j:F1} (hij:i≠j):∃ k:F1,_a (V z i) (V z j) (V z k)≠0:=by
 wlog hlt:i.val < j.val generalizing i j
 . have m:j.val < i.val:=by have:=Fin.val_ne_of_ne hij;omega
   obtain ⟨k,hk⟩:=this hij.symm m;exact ⟨k,by rw[_z];exact neg_ne_zero.mpr hk⟩
 have h:=_a4;unfold _4 at h;rw[W7] at h;have h1:=h i (W6 i);rw[W7] at h1;have h2:=h1 j (W6 j);rw[if_pos hlt,List.any_eq_true] at h2;obtain ⟨k,_,hk⟩:=h2;simp only[Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hk;rcases hk with ⟨⟨_,q⟩,p⟩;refine ⟨k,?_⟩;have hb:=_aj hz;let u:=(1000*z.1-426)/5;let v:=(1000*z.2-866)/12;have hu:|u|<=1:=by rw[abs_le];dsimp[u];constructor<;>linarith
 have hv:|v|<=1:=by rw[abs_le];dsimp[v];constructor<;>linarith
 have x:(426+5*u)/1000=z.1:=by dsimp[u];ring
 have n:(866+12*v)/1000=z.2:=by dsimp[v];ring
 have w:=_2 i j k p u v;rw[x,n] at w;have f:(_a7 i j k).a≠0:=by intro h0;rw[h0] at q;simp at q
 intro t;rw[t,Mz] at w;rcases W4 f with e | g
 . exact absurd w (ne_of_lt (P5.p1 hu hv q e))
 . exact absurd w (Q6 (P5.p2 hu hv q g))
lemma _ad {z:R2} (hz:z∈_D) (i:F1):V z i≠0:=by
 have q:i≠⟨if i.val=0 then 1 else 0,by split_ifs<;>omega⟩:=by intro h;have:=Ca Fin.val h;dsimp at this;split_ifs at this<;>omega
 obtain ⟨k,hk⟩:=_p hz q;intro h0;rw[h0] at hk;simp[_a] at hk
lemma _8 {z:R2} (hz:z∈_D) {i j:F1} (hij:i≠j) (a:R):V z i≠a•V z j:=by obtain ⟨k,hk⟩:=_p hz hij;intro h;rw[h,_B,_7,Mz] at hk;exact hk rfl
def _e {N:ℕ} (g:Fin N->R3) (S:Finset (Fin N)):Prop:=
 ∃ c:Fin N->R,(∀ k∈S,0 < c k)/\(∀ k∉S,c k=0)/\∑ k,c k•g k=0
lemma _j {N:ℕ} {g:Fin N->R3} {S:Finset (Fin N)} {c:Fin N->R} (hp:∀ k∈S,0 < c k) (hs:∑ k∈S,c k•g k=0):_e g S:=
 ⟨fun k=>if k∈S then c k else 0,fun k hk=>by simp[hk,hp k hk],fun k hk=>by simp[hk],by
  rw[<-Ss (Su S)]
  . exact (Sg rfl fun k hk=>by simp[hk]).trans hs
  . intro k _ hk;simp[hk]⟩
lemma _1 {N:ℕ} {g:Fin N->R3} {S:Finset (Fin N)} {c:Fin N->R} (h:(∀ k∈S,0 < c k)\/(∀ k∈S,c k < 0)) (hs:∑ k∈S,c k•g k=0):_e g S:=
 h.elim (fun hp=>_j hp hs) (fun hn=>_j (c:=fun k=>-c k) (fun k hk=>neg_pos.mpr (hn k hk))
  (by simp_rw[Qf,W2,hs,neg_zero]))
lemma _A {N:ℕ} {g:Fin N->R3} {S B:Finset (Fin N)} (h:_e g S) (hSB:S⊆B):∃ c:Fin N->R,(∀ k∈S,0 < c k)/\(∀ k∉S,c k=0)/\∑ k∈B,c k•g k=0:=by
 rcases h with ⟨c,hp,h0,hs⟩;refine ⟨c,hp,h0,?_⟩;rw[<-Ss (Su B)] at hs
 . exact hs
 . intro k _ hk;rw[h0 k (fun hS=>hk (hSB hS)),Qj]
lemma _Z {N:ℕ} {g:Fin N->R3} {c:Fin N->R} {B:Finset (Fin N)} (hnn:∀ k,0<=c k) (hB:∀ k∉B,c k=0) (hs:∑ k∈B,c k•g k=0):_e g (univ.filter fun k=>0 < c k):=
 ⟨c,fun _ hk=>(Mf.mp hk).2,
  fun k hk=>le_antisymm (not_lt.mp fun h=>hk (Mf.mpr ⟨Mu k,h⟩)) (hnn k),by
  rw[<-Ss (Su B)];exact hs;intro k _ hk;rw[hB k hk,Qj]⟩
lemma _a3 {N:ℕ} {g:Fin N->R3} {S T:Finset (Fin N)} (hS:_e g S) (hT:_e g T):_e g (S∪T):=by
 rcases hS with ⟨c1,p,v,t⟩;rcases hT with ⟨c2,q,w,e⟩;refine ⟨fun k=>c1 k+c2 k,?_,?_,?_⟩
 . intro k hk;rcases mem_union.mp hk with h | h
   . have:0<=c2 k:=by by_cases h2:k∈T;exact Q5 (q k h2);rw[w k h2]
     linarith [p k h]
   . have:0<=c1 k:=by by_cases h1:k∈S;exact Q5 (p k h1);rw[v k h1]
     linarith [q k h]
 . intro k hk;simp only[mem_union,not_or] at hk;dsimp;rw[v k hk.1,w k hk.2,Qi]
 . simp_rw[add_smul,Sa,t,e,Qi]
lemma _9 {N:ℕ} {g:Fin N->R3} {S:Finset (Fin N)} (hS:_e g S) {k0:Fin N} (hk0:k0∈S):∃ T⊆S,k0∈T/\_e g T/\LI R (fun x:↥(T.erase k0)=>g x.val):=by
 suffices ∀ n (S:Finset (Fin N)),S.card=n->_e g S->k0∈S →
  ∃ T⊆S,k0∈T/\_e g T/\LI R (fun x:↥(T.erase k0)=>g x.val) from
  this S.card S rfl hS hk0
 intro n;induction n using Nat.strong_induction_on with
 | h n ih=>
  intro S q3 y hk0;by_cases hli:LI R (fun x:↥(S.erase k0)=>g x.val)
  . exact ⟨S,Subset.rfl,hk0,y,hli⟩
  ·
   rw[Fintype.not_linearIndependent_iff] at hli;obtain ⟨r,m,i_ne,q1⟩:=hli;obtain ⟨r',hsum',p⟩:∃ r':↥(S.erase k0)->R,
    (∑ x,r' x•g x.val=0)/\∃ x,0 < r' x:=by
    rcases W4 q1 with hlt | hgt
    . exact ⟨fun x=>-r x,by simp only[Qf,W2,m,neg_zero],⟨i_ne,neg_pos.mpr hlt⟩⟩
    . exact ⟨r,m,⟨i_ne,hgt⟩⟩
   rcases y with ⟨c,hcp,hc0,hcs⟩;let P:Finset ↥(S.erase k0):=univ.filter (fun x=>0 < r' x)
   have q8:P.Nonempty:=by obtain ⟨x,hx⟩:=p;exact ⟨x,Mf.mpr ⟨Mu x,hx⟩⟩
   obtain ⟨xm,e,a⟩:=Finset.exists_min_image P (fun x=>c x.val/r' x) q8
   have v:0 < r' xm:=(Mf.mp e).2;let t:=c xm.val/r' xm;have f:0 < t:=div_pos (hcp xm.val (Qw xm.prop)) v;let q:Fin N->R:=fun k=>
    if hk:k∈S.erase k0 then r' ⟨k,hk⟩ else 0
   let c':Fin N->R:=fun k=>c k-t*q k
   have q2:∀ k,0<=c' k:=by
    intro k;by_cases hk:k∈S.erase k0
    . dsimp only[c',q];rw[dif_pos hk];by_cases hrp:0 < r' ⟨k,hk⟩
      . have qa:t<=c k/r' ⟨k,hk⟩:=
         a ⟨k,hk⟩ (Mf.mpr ⟨Mu _,hrp⟩)
        have:=(le_div_iff₀ hrp).mp qa
        linarith
      . have qc:0<=c k:=Q5 (hcp k (Qw hk));have:t*r' ⟨k,hk⟩<=0:=mul_nonpos_of_nonneg_of_nonpos (Q5 f) (not_lt.mp hrp);linarith
    . dsimp only[c',q];rw[dif_neg hk,Mz,sub_zero];by_cases hkS:k∈S
      . exact Q5 (hcp k hkS)
      . rw[hc0 k hkS]
   have q0:0 < c' k0:=by dsimp only[c',q];rw[dif_neg (Finset.notMem_erase k0 S),Mz,sub_zero];exact hcp k0 hk0
   have q9:c' xm.val=0:=by dsimp only[c',q,t];rw[dif_pos xm.prop,div_mul_cancel₀ _ (Q6 v),sub_self]
   let S':Finset (Fin N):=S.filter (fun k=>0 < c' k)
   have w:S'⊆S:=Finset.filter_subset _ _;have u:S'.card < n:=by
    rw[<-q3];refine card_lt_card ⟨w,fun q6=>?_⟩
    have q7:=q6 (Qw xm.prop);have:=(Mf.mp q7).2;linarith
   have b:_e g S':=by
    refine ⟨c',fun k hk=>(Mf.mp hk).2,fun k hk=>?_,?_⟩
    . by_cases hkS:k∈S
      . have qb:¬ (0 < c' k):=fun h=>hk (Mf.mpr ⟨hkS,h⟩)
        linarith [q2 k]
      . dsimp only[c',q];rw[dif_neg (fun h=>hkS (Qw h)),Mz,sub_zero,hc0 k hkS]
    . have d:∑ k:Fin N,q k•g k=0:=by
       rw[<-Ss (Su (S.erase k0))]
       . rw[<-Finset.sum_coe_sort (S.erase k0)];convert hsum' using 2 with x;dsimp[q];simp[x.prop]
       . intro k _ hk;dsimp[q];rw[dif_neg hk,Qj]
      simp only[c',sub_smul,mul_smul,Q7,<-W1,hcs,d,Qk,sub_zero]
   obtain ⟨T,hTS',q4,z,q5⟩:=ih S'.card u S' rfl b
    (Mf.mpr ⟨hk0,q0⟩)
   exact ⟨T,hTS'.trans w,q4,z,q5⟩
lemma _W {z:R2} (hz:z∈_D) (a b c:F6):(_a (G z a) (G z b) (G z c)=0<->_a (G z0 a) (G z0 b) (G z0 c)=0) ∧ (0 < _a (G z a) (G z b) (G z c)<->0 < _a (G z0 a) (G z0 b) (G z0 c)) ∧ (_a (G z a) (G z b) (G z c) < 0<->_a (G z0 a) (G z0 b) (G z0 c) < 0):=by
 have hV:=_a9 hz ⟨a.val/2,by omega⟩ ⟨b.val/2,by omega⟩ ⟨c.val/2,by omega⟩
 have q:∀ x y:R,((x=0<->y=0)/\(0 < x<->0 < y)/\(x < 0<->y < 0)) → ((-x=0<->-y=0)/\(0 < -x<->0 < -y)/\(-x < 0<->-y < 0)):=by intro x y ⟨h0,hp,hn⟩;exact ⟨by simp[h0],by simp[hn],by simp[hp]⟩
 simp only[G];split_ifs
 . exact hV
 . simpa[_H] using q _ _ hV
 . simpa[_I] using q _ _ hV
 . simpa[_I,_H] using hV
 . simpa[_F] using q _ _ hV
 . simpa[_F,_H] using hV
 . simpa[_F,_I] using hV
 . simpa[_F,_I,_H] using q _ _ hV
lemma _at {z:R2} (hz:z∈_D) (k:F6):G z k≠0:=by
 dsimp[G];split_ifs
 . exact _ad hz _
 . exact neg_ne_zero.mpr (_ad hz _)
lemma _ao {z1 z2:R2} (hz1:z1∈_D) (hz2:z2∈_D) {T:FS} {k0:F6} (hk0:k0∈T) (w1:_e (G z1) T) (hli:LI R (fun x:↥(T.erase k0)=>G z1 x.val)):_e (G z2) T:=by
 have v:∀ a b c:F6,(_a (G z1 a) (G z1 b) (G z1 c)=0<->_a (G z2 a) (G z2 b) (G z2 c)=0) ∧ (0 < _a (G z1 a) (G z1 b) (G z1 c)<->0 < _a (G z2 a) (G z2 b) (G z2 c)) ∧ (_a (G z1 a) (G z1 b) (G z1 c) < 0<->_a (G z2 a) (G z2 b) (G z2 c) < 0):=fun a b c=>by
  have h1:=_W hz1 a b c;have h2:=_W hz2 a b c;exact ⟨h1.1.trans h2.1.symm,h1.2.1.trans h2.2.1.symm,h1.2.2.trans h2.2.2.symm⟩
 have qv:(T.erase k0).card<=3:=by have:=hli.fintype_card_le_finrank;simp only[Fintype.card_coe,Qu] at this;exact this
 rcases _A w1 Subset.rfl with ⟨c,hcp,_,hcs⟩;have w:c k0•G z1 k0+∑ x∈T.erase k0,c x•G z1 x=0:=by rw[add_sum_erase T (fun x=>c x•G z1 x) hk0];exact hcs
 have ql:∀ {a x y:R} {p q r:F6} (sgn:R),(sgn=1\/sgn=-1) → a*x=(sgn*_a (G z1 p) (G z1 q) (G z1 r))*y->0 < x->0 < y → (a < 0->sgn*_a (G z2 p) (G z2 q) (G z2 r) < 0)/\(0 < a->0 < sgn*_a (G z2 p) (G z2 q) (G z2 r)):=by
  intro a x y p q r sgn w3 heq hx hy;rcases w3 with rfl | rfl
  . exact ⟨fun ha=>by rw[one_mul];exact (v p q r).2.2.mp (by nlinarith),fun ha=>by rw[one_mul];exact (v p q r).2.1.mp (by nlinarith)⟩
  . exact ⟨fun ha=>by rw[neg_one_mul,neg_lt_zero];exact (v p q r).2.1.mp (by nlinarith),fun ha=>by rw[neg_one_mul,neg_pos];exact (v p q r).2.2.mp (by nlinarith)⟩
 match q3:(T.erase k0).card with
 | 0=>rw[card_eq_zero.mp q3,sum_empty,Qi] at w;exact absurd (smul_eq_zero.mp w) (not_or.mpr ⟨Q6 (hcp k0 hk0),_at hz1 k0⟩)
 | 1=>
  obtain ⟨k1,hk1⟩:=card_eq_one.mp q3;rw[hk1,sum_singleton] at w;have w6:k1≠k0:=Qx (hk1.symm ▸ mem_singleton_self k1);have qq:k0.val/2=k1.val/2:=by
   by_contra qu;have q9:(⟨k0.val/2,by omega⟩:F1)≠⟨k1.val/2,by omega⟩:=fun h=>qu (Ca Fin.val h)
   have t:G z1 k0=(-(c k1/c k0))•G z1 k1:=by
    have:=Q6 (hcp k0 hk0);ext r;have:=Cf w r
    simp only[Q1,Q0,Q2,Sm] at this ⊢;field_simp;linarith
   dsimp[G] at t;split_ifs at t
   . exact _8 hz1 q9 _ t
   . exact _8 hz1 q9 (c k1/c k0) (by simpa[smul_neg,Qf] using t)
   . exact _8 hz1 q9 (c k1/c k0) (by simpa[Qf] using Ca Neg.neg t)
   . exact _8 hz1 q9 (-(c k1/c k0)) (by simpa[smul_neg] using Ca Neg.neg t)
  have w5:G z2 k0+G z2 k1=0:=by
   dsimp[G];rw[show (⟨k0.val/2,by omega⟩:F1)=⟨k1.val/2,by omega⟩ from Fe qq]
   split_ifs<;>first | omega | exact Qe _ | exact neg_add_cancel _
  exact _j (c:=fun _=>1) (by simp) (by rw[<-Finset.insert_erase hk0,hk1,Sp w6.symm];simp[w5])
 | 2=>
  obtain ⟨k1,k2,h12,hT2⟩:=card_eq_two.mp q3;rw[hT2,Sp h12] at w;have g:k1∈T.erase k0:=hT2.symm ▸ mem_insert_self _ _;have f:k2∈T.erase k0:=hT2.symm ▸ mem_insert_of_mem (mem_singleton_self _);have qj:=Qw g;have qe:=Qw f;have q0:=Qx g;have q1:=Qx f;have qo:∀ x y:R,x•G z1 k1+y•G z1 k2=0->x=0/\y=0:=fun x y hxy=>by
   have m:=Fintype.linearIndependent_iff.mp hli (fun u=>if u.val=k1 then x else y)
   have hz:∑ u:↥(T.erase k0),(if u.val=k1 then x else y)•G z1 u.val=0:=by rw[Finset.sum_coe_sort (T.erase k0) (fun u=>(if u=k1 then x else y)•G z1 u),hT2,Sp h12];simp[h12.symm,hxy]
   exact ⟨by simpa using m hz ⟨k1,g⟩,by simpa[h12.symm] using m hz ⟨k2,f⟩⟩
  have q8:k1.val/2≠k2.val/2:=fun heq=>by
   have qw:(1:R)•G z1 k1+(1:R)•G z1 k2=0:=by
    simp only[one_smul];dsimp[G];rw[show (⟨k1.val/2,by omega⟩:F1)=⟨k2.val/2,by omega⟩ from Fe heq]
    split_ifs<;>first | omega | exact Qe _ | exact neg_add_cancel _
   exact one_ne_zero (qo 1 1 qw).1
  obtain ⟨dV,hdV⟩:=_p hz1 (show (⟨k1.val/2,by omega⟩:F1)≠⟨k2.val/2,by omega⟩ from fun h=>q8 (Ca Fin.val h))
  let d:F6:=⟨2*dV.val,by omega⟩
  have q2:_a (G z1 k1) (G z1 k2) (G z1 d)≠0:=by rw[_6 z1 dV];dsimp[G];split_ifs<;>simp[_F,_I,hdV]
  have qb:_a (G z1 k0) (G z1 k1) (G z1 k2)=0:=_Q (Oi (Q6 (hcp k0 hk0))) (by simpa[Qh] using w);let a0:=_a (G z1 k1) (G z1 k2) (G z1 d);let a1:=-_a (G z1 k0) (G z1 k2) (G z1 d);let a2:=_a (G z1 k0) (G z1 k1) (G z1 d);have qd:a0•G z1 k0+a1•G z1 k1+a2•G z1 k2=0:=by have h:=_ai (G z1 k0) (G z1 k1) (G z1 k2) (G z1 d);rw[qb,Qj,sub_zero] at h;dsimp[a0,a1,a2];simpa[Ql,Qf,Qh] using h
  have qt:(a0*c k1-a1*c k0)•G z1 k1+(a0*c k2-a2*c k0)•G z1 k2=0:=by ext r;have qi:=Cf qd r;have qg:=Cf w r;simp only[Q1,Q0,Q2,Sm] at qi qg ⊢;linear_combination a0*qg-c k0*qi
  obtain ⟨h1,h2⟩:=qo _ _ qt;have qk:a0*c k1=(-(1:R)*_a (G z1 k0) (G z1 k2) (G z1 d))*c k0:=by dsimp[a1] at h1;linarith
  have qf:a0*c k2=((1:R)*_a (G z1 k0) (G z1 k1) (G z1 d))*c k0:=by dsimp[a2] at h2;linarith
  let b0:=_a (G z2 k1) (G z2 k2) (G z2 d);let b1:=-_a (G z2 k0) (G z2 k2) (G z2 d);let b2:=_a (G z2 k0) (G z2 k1) (G z2 d);have q6:b0•G z2 k0+b1•G z2 k1+b2•G z2 k2=0:=by have h:=_ai (G z2 k0) (G z2 k1) (G z2 k2) (G z2 d);rw[(v k0 k1 k2).1.mp qb,Qj,sub_zero] at h;dsimp[b0,b1,b2];simpa[Ql,Qf,Qh] using h
  have qh:=ql (-1) (Oj rfl) qk (hcp k1 qj) (hcp k0 hk0);have qa:=ql 1 (Oi rfl) qf (hcp k2 qe) (hcp k0 hk0);have e:T={k0,k1,k2}:=by rw[<-Finset.insert_erase hk0,hT2]
  refine _1 (c:=fun k=>if k=k0 then b0 else if k=k1 then b1 else b2) ?_
   (by rw[e,Si (by simp[q0.symm,q1.symm]),Sp h12];simp[q0,q1,h12.symm,<-Qh,q6])
  rcases W4 q2 with ha0 | ha0
  . have q5:b0 < 0:=(v k1 k2 d).2.2.mp ha0;have q7:b1 < 0:=by simpa[b1] using qh.1 ha0
    have q4:b2 < 0:=by simpa[b2] using qa.1 ha0
    exact Oj fun k hk=>by rw[e] at hk;simp only[Mi,Ms] at hk;rcases hk with rfl | rfl | rfl<;>simp[q0,q1,h12.symm,q5,q7,q4]
  . have q5:0 < b0:=(v k1 k2 d).2.1.mp ha0;have q7:0 < b1:=by simpa[b1] using qh.2 ha0
    have q4:0 < b2:=by simpa[b2] using qa.2 ha0
    exact Oi fun k hk=>by rw[e] at hk;simp only[Mi,Ms] at hk;rcases hk with rfl | rfl | rfl<;>simp[q0,q1,h12.symm,q5,q7,q4]
 | 3=>
  obtain ⟨k1,k2,k3,h12,h13,h23,hT3⟩:=card_eq_three.mp q3;rw[hT3,Si (by simp[h12,h13]),Sp h23] at w;have g:k1∈T.erase k0:=by rw[hT3];simp
  have f:k2∈T.erase k0:=by rw[hT3];simp
  have qc:k3∈T.erase k0:=by rw[hT3];simp
  have qj:=Qw g;have qe:=Qw f;have qx:=Qw qc;have q0:=Qx g;have q1:=Qx f;have qm:=Qx qc;have qn:∀ x y z:R,x•G z1 k1+y•G z1 k2+z•G z1 k3=0->x=0/\y=0/\z=0:=fun x y z w0=>by
   have m:=Fintype.linearIndependent_iff.mp hli (fun u=>if u.val=k1 then x else if u.val=k2 then y else z)
   have hz:∑ u:↥(T.erase k0),(if u.val=k1 then x else if u.val=k2 then y else z)•G z1 u.val=0:=by
    rw[Finset.sum_coe_sort (T.erase k0) (fun u=>(if u=k1 then x else if u=k2 then y else z)•G z1 u),hT3,Si (by simp[h12,h13]),Sp h23]
    simp[h12.symm,h13.symm,h23.symm,<-Qh,w0]
   exact ⟨by simpa using m hz ⟨k1,g⟩,by simpa[h12.symm] using m hz ⟨k2,f⟩,by simpa[h13.symm,h23.symm] using m hz ⟨k3,qc⟩⟩
  let a0:=_a (G z1 k1) (G z1 k2) (G z1 k3);let a1:=-_a (G z1 k0) (G z1 k2) (G z1 k3);let a2:=_a (G z1 k0) (G z1 k1) (G z1 k3);let a3:=-_a (G z1 k0) (G z1 k1) (G z1 k2);have q2:a0≠0:=fun h0=>by
   let M:M3:=Matrix.of ![G z1 k1,G z1 k2,G z1 k3];have qz:M.det=0:=by simp only[M,det_fin_three,of_apply,Cz,Co,Matrix.cons_val];simp only[a0,_a] at h0;linarith
   obtain ⟨r,qp,j,hj⟩:=Fintype.not_linearIndependent_iff.mp fun qy=>
    not_isUnit_zero (by rw[<-qz,<-Matrix.isUnit_iff_isUnit_det];exact (linearIndependent_rows_iff_isUnit (A:=M)).mp (by simpa[M] using qy))
   obtain ⟨r0,r1,r2⟩:=qn (r 0) (r 1) (r 2) (by simpa[Qm] using qp);fin_cases j<;>exact hj (by assumption)
  have qd:a0•G z1 k0+a1•G z1 k1+a2•G z1 k2+a3•G z1 k3=0:=by dsimp[a0,a1,a2,a3];simpa[Ql,Qf,Qh] using _ai (G z1 k0) (G z1 k1) (G z1 k2) (G z1 k3)
  have qr:(a0*c k1-a1*c k0)•G z1 k1+(a0*c k2-a2*c k0)•G z1 k2+(a0*c k3-a3*c k0)•G z1 k3=0:=by ext r;have qi:=Cf qd r;have qg:=Cf w r;simp only[Q1,Q0,Q2,Sm] at qi qg ⊢;linear_combination a0*qg-c k0*qi
  obtain ⟨h1,h2,h3⟩:=qn _ _ _ qr;have qk:a0*c k1=(-(1:R)*_a (G z1 k0) (G z1 k2) (G z1 k3))*c k0:=by dsimp[a1] at h1;linarith
  have qf:a0*c k2=((1:R)*_a (G z1 k0) (G z1 k1) (G z1 k3))*c k0:=by dsimp[a2] at h2;linarith
  have w4:a0*c k3=(-(1:R)*_a (G z1 k0) (G z1 k1) (G z1 k2))*c k0:=by dsimp[a3] at h3;linarith
  let b0:=_a (G z2 k1) (G z2 k2) (G z2 k3);let b1:=-_a (G z2 k0) (G z2 k2) (G z2 k3);let b2:=_a (G z2 k0) (G z2 k1) (G z2 k3);let b3:=-_a (G z2 k0) (G z2 k1) (G z2 k2);have q6:b0•G z2 k0+b1•G z2 k1+b2•G z2 k2+b3•G z2 k3=0:=by dsimp[b0,b1,b2,b3];simpa[Ql,Qf,Qh] using _ai (G z2 k0) (G z2 k1) (G z2 k2) (G z2 k3)
  have qh:=ql (-1) (Oj rfl) qk (hcp k1 qj) (hcp k0 hk0);have qa:=ql 1 (Oi rfl) qf (hcp k2 qe) (hcp k0 hk0);have w2:=ql (-1) (Oj rfl) w4 (hcp k3 qx) (hcp k0 hk0);have e:T={k0,k1,k2,k3}:=by rw[<-Finset.insert_erase hk0,hT3]
  refine _1 (c:=fun k=>if k=k0 then b0 else if k=k1 then b1 else if k=k2 then b2 else b3) ?_
   (by rw[e,Si (by simp[q0.symm,q1.symm,qm.symm]),Si (by simp[h12,h13]),Sp h23];simp[q0,q1,qm,h12.symm,h13.symm,h23.symm,<-Qh,q6])
  rcases W4 q2 with ha0 | ha0
  . have q5:b0 < 0:=(v k1 k2 k3).2.2.mp ha0;have q7:b1 < 0:=by simpa[b1] using qh.1 ha0
    have q4:b2 < 0:=by simpa[b2] using qa.1 ha0
    have qs:b3 < 0:=by simpa[b3] using w2.1 ha0
    exact Oj fun k hk=>by rw[e] at hk;simp only[Mi,Ms] at hk;rcases hk with rfl | rfl | rfl | rfl<;>simp[q0,q1,qm,h12.symm,h13.symm,h23.symm,q5,q7,q4,qs]
  . have q5:0 < b0:=(v k1 k2 k3).2.1.mp ha0;have q7:0 < b1:=by simpa[b1] using qh.2 ha0
    have q4:0 < b2:=by simpa[b2] using qa.2 ha0
    have qs:0 < b3:=by simpa[b3] using w2.2 ha0
    exact Oi fun k hk=>by rw[e] at hk;simp only[Mi,Ms] at hk;rcases hk with rfl | rfl | rfl | rfl<;>simp[q0,q1,qm,h12.symm,h13.symm,h23.symm,q5,q7,q4,qs]
 | n+4=>omega
lemma _ab {z:R2} (hz:z∈_D) (S:FS):_e (G z) S<->_e (G z0) S:=by
 have p:∀ z1 z2,z1∈_D->z2∈_D->_e (G z1) S->_e (G z2) S:=by
  intro z1 z2 hz1 hz2 g;by_cases hE:S=∅
  . subst hE;exact ⟨0,by simp,by simp,by simp⟩
  . have b:S.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hE;have m:∀ k∈S,∃ T⊆S,k∈T/\_e (G z2) T:=by
     intro k hk;obtain ⟨T,hTS,hkT,t,n⟩:=_9 g hk;exact ⟨T,hTS,hkT,_ao hz1 hz2 hkT t n⟩
    choose f e hfk w using m;have v:∀ A:FS,A⊆S->A.Nonempty → _e (G z2) (A.biUnion fun k=>if hk:k∈S then f k hk else ∅):=by
     intro A;induction A using Finset.induction_on with
     | empty=>intro _ h;exact absurd h Finset.not_nonempty_empty
     | insert a B ha ih=>
      intro hAS _;have q:a∈S:=hAS (mem_insert_self a B);rw[Finset.biUnion_insert,dif_pos q];by_cases hB:B=∅
      . subst hB;simp[w a q]
      . exact _a3 (w a q)
         (ih (fun x hx=>hAS (mem_insert_of_mem hx)) (Finset.nonempty_iff_ne_empty.mpr hB))
    have y:(S.biUnion fun k=>if hk:k∈S then f k hk else ∅)=S:=by
     ext k;simp only[Finset.mem_biUnion];constructor
     . rintro ⟨a,q,hka⟩;rw[dif_pos q] at hka;exact e a q hka
     . intro hkS;exact ⟨k,hkS,by rw[dif_pos hkS];exact hfk k hkS⟩
    rw[<-y];exact v S Subset.rfl b
 exact ⟨p z z0 hz _g,p z0 z _g hz⟩
def _d (j:F8):F6:=
 ⟨if j.val=0 then 3 else j.val+4,by split_ifs<;>omega⟩
lemma _T:Function.Injective _d:=by intro a b h;have hv:=Ca Fin.val h;dsimp[_d] at hv;split_ifs at hv<;>ext<;>omega
lemma _s (j:F8):_d j≠0/\_d j≠1/\_d j≠2/\_d j≠4:=by
 refine ⟨?_,?_,?_,?_⟩<;>intro h<;>have hv:=Ca Fin.val h <;>
  dsimp[_d] at hv<;>split_ifs at hv<;>omega
lemma _x {k:F6} (h0:k≠0) (h1:k≠1) (h2:k≠2) (h4:k≠4):∃ j:F8,_d j=k:=by
 have v:k.val≠0:=fun h=>h0 (Fe h)
 have t:k.val≠1:=fun h=>h1 (Fe h)
 have w:k.val≠2:=fun h=>h2 (Fe h)
 have p:k.val≠4:=fun h=>h4 (Fe h)
 by_cases hk3:k.val=3
 . exact ⟨⟨0,by omega⟩,Fe (by simp[_d,hk3])⟩
 . refine ⟨⟨k.val-4,by omega⟩,Fe ?_⟩
   dsimp[_d];have q:k.val-4≠0:=by omega
   simp[q];omega
def L (z:R2) (k:F6) (j:F8):R:=
 let g:=G z (_d j)
 if k=_d j then 1
 else if k=0 then (g 0+g 1-g 2-1)/2
 else if k=1 then (g 0+g 1+g 2-1)/2
 else if k=2 then -g 0
 else if k=4 then -g 1
 else 0
lemma _au:Continuous L:=by
 refine continuous_pi fun k=>continuous_pi fun j=>?_
 dsimp only[L];split_ifs
 . exact continuous_const
 . have h:=_S (_d j);fun_prop
 . have h:=_S (_d j);fun_prop
 . have h:=_S (_d j);fun_prop
 . have h:=_S (_d j);fun_prop
 . exact continuous_const
lemma _a2 {a0:Type*} [AddCommGroup a0] (j:F8) (f:F6->a0) (hf:∀ k,k≠_d j->k≠0->k≠1->k≠2->k≠4->f k=0):∑ k:F6,f k=f (_d j)+(f 0+(f 1+(f 2+f 4))):=by
 have q:=_s j;let S:FS:={_d j,0,1,2,4};rw[<-Ss (Su S)]
 . rw[Si (by simp[q.1,q.2.1,q.2.2.1,q.2.2.2]),Si (by decide),Si (by decide),Sp (by decide)]
 . intro k _ hk;simp only[S,Mi,Ms,not_or] at hk;exact hf k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
lemma _av (z:R2) (j:F8):L z (_d j) j=1/\L z 0 j=(G z (_d j) 0+G z (_d j) 1-G z (_d j) 2-1)/2 ∧ L z 1 j=(G z (_d j) 0+G z (_d j) 1+G z (_d j) 2-1)/2/\L z 2 j=-G z (_d j) 0/\L z 4 j=-G z (_d j) 1:=by have q:=_s j;refine ⟨by simp[L],?_,?_,?_,?_⟩<;>simp only[L,↓reduceIte,q.1.symm,q.2.1.symm,q.2.2.1.symm,q.2.2.2.symm,show (1:F6)≠0 by decide,show (2:F6)≠0 by decide,show (2:F6)≠1 by decide,show (4:F6)≠0 by decide,show (4:F6)≠1 by decide,show (4:F6)≠2 by decide]<;>ring
lemma _b0 (z:R2) (j:F8):∑ k:F6,L z k j=0:=by
 rw[_a2 j _ (fun k h1 h2 h3 h4 h5=>by simp[L,h1,h2,h3,h4,h5])]
 have ⟨e1,e2,e3,e4,e5⟩:=_av z j;rw[e1,e2,e3,e4,e5];ring
lemma _ag (z:R2) (j:F8):∑ k:F6,L z k j•G z k=0:=by
 rw[_a2 j _ (fun k h1 h2 h3 h4 h5=>by simp[L,h1,h2,h3,h4,h5])]
 have ⟨e1,e2,e3,e4,e5⟩:=_av z j;rw[e1,e2,e3,e4,e5];have ⟨hG0,hG1,hG2,_,hG4,_⟩:=_R z;ext r;fin_cases r<;>simp only[hG0,hG1,hG2,hG4,Q1,Q0,Q2,Sm,Cz,Co,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>ring
def _t (p:F6->E8) (g:F6->R3):Prop:=
 ∀ c:E6,
  (∑ k,c k=0/\∑ k,c k•p k=0)<->∃ lam:R3,∀ k,c k=∑ r,lam r*g k r
lemma _n (z:R2):_t (L z) (G z):=by
 intro c;constructor
 . rintro ⟨q0,q4⟩;let v:R3:=![c 2,c 4,c 0];let c':E6:=fun k=>c k - ∑ r,v r*G z k r
   have ⟨hG0,hG1,hG2,_,hG4,_⟩:=_R z;have m:c' 0=0:=by simp[c',v,hG0,Qm]
   have g:c' 2=0:=by simp[c',v,hG2,Qm]
   have f:c' 4=0:=by simp[c',v,hG4,Qm]
   have n:∑ k:F6,c' k=0:=by
    simp only[c',Q7,q0,zero_sub,neg_eq_zero];rw[Qy];apply Qz;intro r _;rw[<-Q9];have d:∑ k:F6,G z k r=0:=by simpa using Cf (_aw z) r
    rw[d,Mz]
   have t:∀ j:F8,c' (_d j)=-c' 1*L z 1 j:=by
    intro j;have h1:∑ k:F6,c' k*L z k j=0:=by
     have q5:∑ k:F6,c k*L z k j=0:=by simpa[Q4,Q0,Sm] using Cf q4 j
     simp only[c',sub_mul,Q7,q5,zero_sub,neg_eq_zero];have:∑ k:F6,(∑ r,v r*G z k r)*L z k j =
      ∑ r:F3,v r*∑ k:F6,L z k j*G z k r:=by
      simp_rw[Q8,Q9];rw[Qy];refine Sg rfl fun r _=>Sg rfl fun k _=>by ring
     rw[this];apply Qz;intro r _;have u:∑ k:F6,L z k j*G z k r=0:=by simpa[Q4,Q0,Sm] using Cf (_ag z j) r
     rw[u,Mz]
    rw[_a2 j _ (fun k h1 h2 h3 h4 h5=>by simp[L,h1,h2,h3,h4,h5]),m,g,f,(_av z j).1] at h1
    linarith
   have e:∑ j:F8,L z 1 j=-30:=by
    have w:∑ j:F8,G z (_d j)=-![1,1,0]:=by
     have q3:=_aw z;let P:FS:={0,1,2,4};have p:univ.image _d=Pᶜ:=by
      ext k;simp only[Finset.mem_image,Mu,true_and,mem_compl,P,Mi,Ms,not_or];constructor
      . rintro ⟨j,rfl⟩;exact _s j
      . rintro ⟨h0,h1,h2,h4⟩;exact _x h0 h1 h2 h4
     have q:∑ k∈P,G z k+∑ k∈Pᶜ,G z k=0:=by rw[W9,q3]
     have q2:∑ k∈Pᶜ,G z k=∑ j:F8,G z (_d j):=by rw[<-p,Finset.sum_image (fun a _ b _ h=>_T h)]
     rw[q2] at q;have hP:∑ k∈P,G z k=![1,1,0]:=by dsimp[P];rw[Si (by decide),Si (by decide),Sp (by decide),hG0,hG1,hG2,hG4];ext r;fin_cases r<;>simp
     rw[hP] at q;exact eq_neg_of_add_eq_zero_right q
    have q8:∀ j:F8,L z 1 j = (G z (_d j) 0+G z (_d j) 1+G z (_d j) 2-1)/2:=by intro j;have q6:=_s j;simp[L,q6.2.1.symm]
    simp_rw[q8,<-Finset.sum_div,Q7,Sa];have h0:∑ j:F8,G z (_d j) 0=-1:=by simpa[Q4] using Cf w 0
    have h1:∑ j:F8,G z (_d j) 1=-1:=by simpa[Q4] using Cf w 1
    have h2:∑ j:F8,G z (_d j) 2=0:=by simpa[Q4] using Cf w 2
    rw[h0,h1,h2];norm_num
   have y:c' 1=0:=by
    let P:FS:={0,1,2,4};have p:univ.image _d=Pᶜ:=by
     ext k;simp only[Finset.mem_image,Mu,true_and,mem_compl,P,Mi,Ms,not_or];constructor
     . rintro ⟨j,rfl⟩;exact _s j
     . rintro ⟨h0,h1,h2,h4⟩;exact _x h0 h1 h2 h4
    have q:∑ k∈P,c' k+∑ k∈Pᶜ,c' k=0:=by rw[W9,n]
    have hP:∑ k∈P,c' k=c' 1:=by dsimp[P];rw[Si (by decide),Si (by decide),Sp (by decide),m,g,f,zero_add,Qi,Qi]
    have q7:∑ k∈Pᶜ,c' k=-c' 1*(-30):=by
     rw[<-p,Finset.sum_image (fun a _ b _ h=>_T h)]
     simp_rw[t,<-Q9,e]
    rw[hP,q7] at q;linarith
   refine ⟨v,fun k=>?_⟩
   have q1:c' k=0:=by
    by_cases h0:k=0;· subst h0;exact m
    by_cases h1:k=1;· subst h1;exact y
    by_cases h2:k=2;· subst h2;exact g
    by_cases h4:k=4;· subst h4;exact f
    obtain ⟨j,rfl⟩:=_x h0 h1 h2 h4;rw[t j,y,neg_zero,Zm]
   dsimp[c'] at q1;linarith
 . rintro ⟨v,x⟩;constructor
   . simp_rw[x];rw[Qy];apply Qz;intro r _;rw[<-Q9];have d:∑ k:F6,G z k r=0:=by simpa using Cf (_aw z) r
     rw[d,Mz]
   . ext j;simp only[Q4,Q0,Sm,Q2,x];have:∑ k:F6,(∑ r,v r*G z k r)*L z k j =
      ∑ r:F3,v r*∑ k:F6,L z k j*G z k r:=by
      simp_rw[Q8,Q9];rw[Qy];refine Sg rfl fun r _=>Sg rfl fun k _=>by ring
     rw[this];apply Qz;intro r _;have u:∑ k:F6,L z k j*G z k r=0:=by simpa[Q4,Q0,Sm] using Cf (_ag z j) r
     rw[u,Mz]
def _N (p:F6->E8):(E6) →ₗ[R] (E9):=
 { toFun:=fun v=>∑ k,v k•Fc 1 (p k)
   map_add':=fun u v=>by simp_rw[Q1,add_smul,Sa]
   map_smul':=fun a v=>by simp_rw[Q0,Sm,mul_smul,<-W1,RingHom.id_apply] }
lemma _K {p:F6->E8} {g:F6->R3} (t:_t p g) {w:E6} (hw:∑ k,w k•g k=0):∃ (l:(E8) →ₗ[R] R) (c:R),∀ k,w k=c-l (p k):=by
 let M:=_N p;let f0:(E6) →ₗ[R] R:=
  { toFun:=fun v=>∑ k,v k*w k
    map_add':=fun u v=>by simp_rw[Q1,add_mul,Sa]
    map_smul':=fun a v=>by
     simp_rw[Q0,Sm,mul_assoc,<-Q9,RingHom.id_apply] }
 have f:ker M<=ker f0:=by
  intro v hv;rw[mem_ker] at hv ⊢;have z:∑ k,v k=0:=by
   have:=Cf hv 0
   simpa[M,_N,Q4,Q0] using this
  have b:∑ k,v k•p k=0:=by ext j;have:=Cf hv j.succ;simpa[M,_N,Q4,Q0] using this
  obtain ⟨lam,e⟩:=(t v).mp ⟨z,b⟩;dsimp[f0];simp_rw[e,Q8];rw[Qy];apply Qz;intro r _;have:∑ k:F6,lam r*g k r*w k=lam r*∑ k:F6,w k*g k r:=by rw[Q9];refine Sg rfl fun k _=>by ring
  rw[this];have n:∑ k:F6,w k*g k r=0:=by simpa[Q4,Q0,Sm] using Cf hw r
  rw[n,Mz]
 let ψ:LinearMap.range M →ₗ[R] R:=
  (ker M).liftQ f0 f ∘ₗ M.quotKerEquivRange.symm.toLinearMap
 obtain ⟨Ψ,hΨ⟩:=ψ.exists_extend;let l:(E8) →ₗ[R] R:=
  { toFun:=fun x=>-Ψ (Fc 0 x)
    map_add':=fun x y=>by
     have h:(Fc (0:R) (x+y):E9) = (Fc (0:R) x:E9)+(Fc (0:R) y:E9):=by ext i;refine Fin.cases ?_ ?_ i<;>simp
     rw[h,M2,neg_add]
    map_smul':=fun a x=>by
     have h:(Fc (0:R) (a•x):E9) = a•(Fc (0:R) x:E9):=by ext i;refine Fin.cases ?_ ?_ i<;>simp
     rw[h,M1,RingHom.id_apply,Sm,Sm,mul_neg] }
 refine ⟨l,Ψ (Fc 1 0),fun k=>?_⟩
 have m:M (Pi.single k 1)=Fc 1 (p k):=by simp[M,_N,Pi.single_apply]
 have hφk:f0 (Pi.single k 1)=w k:=by simp[f0,Pi.single_apply]
 have hΨk:Ψ (Fc 1 (p k))=w k:=by
  rw[<-m,<-hφk];have h1:Ψ (M (Pi.single k 1))=ψ ⟨M (Pi.single k 1),Mr M _⟩:=by
   have:=LinearMap.congr_fun hΨ ⟨M (Pi.single k 1),Mr M _⟩
   simpa using this
  rw[h1];dsimp[ψ];have h2:M.quotKerEquivRange.symm ⟨M (Pi.single k 1),Mr M _⟩ = Submodule.Quotient.mk (Pi.single k 1):=by apply M.quotKerEquivRange.injective;simp
  rw[h2,Submodule.liftQ_apply]
 have q:(Fc (1:R) (p k):E9) = (Fc (1:R) (0:E8):E9)+(Fc (0:R) (p k):E9):=by ext i;refine Fin.cases ?_ ?_ i<;>simp
 rw[<-hΨk,q,M2];dsimp[l];ring
lemma _G {d:ℕ} (l:(Fin d->R) →ₗ[R] R) (c:R):Convex R {v:Fin d->R | l v<=c}:=by
 intro v1 hv1 v2 hv2 a b ha hb hab;simp only[Wb,M2,M1,Sm] at hv1 hv2 ⊢
 calc a*l v1+b*l v2<=a*c+b*c:=
  add_le_add (mul_le_mul_of_nonneg_left hv1 ha) (mul_le_mul_of_nonneg_left hv2 hb)
  _=c:=by linear_combination c*hab
lemma _f {d n:ℕ} (p:Fin n->Fin d->R) (l:(Fin d->R) →ₗ[R] R) (c:R) (hle:∀ k,l (p k)<=c):{x∈VH p | l x=c}=convexHull R (p '' {k | l (p k)=c}):=by
 ext x;constructor
 . rintro ⟨hx,hlx⟩;rw[VH,vertexHull,convexHull_range_eq_exists_affineCombination] at hx;obtain ⟨s,w,hw0,hw1,rfl⟩:=hx;have e:∑ k∈s,w k*(c-l (p k))=0:=by
    have h:l (s.affineCombination R p w)=∑ k∈s,w k*l (p k):=by rw[W8 _ _ _ hw1,map_sum];simp[M1,Sm]
    rw[h] at hlx;simp_rw[mul_sub,Q7,<-Q8,hw1,one_mul,hlx,sub_self]
   have q:∀ k∈s,w k*(c-l (p k))=0:=by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k hk=>
     Qb (hw0 k hk) (sub_nonneg.mpr (hle k)))).mp e
   have z:∀ k∈s,w k≠0->p k∈p '' {k | l (p k)=c}:=by intro k hk f;refine ⟨k,?_,rfl⟩;have:=(W5.mp (q k hk)).resolve_left f;show l (p k)=c;linarith
   rw[W8 _ _ _ hw1];have v:s.filter (fun k=>w k≠0)⊆s:=Finset.filter_subset _ _
   have m:∑ k∈s.filter (fun k=>w k≠0),w k=1:=by rw[<-hw1,Finset.sum_filter];refine Sg rfl fun k _=>by split_ifs<;>simp_all
   have g:∑ k∈s,w k•p k=∑ k∈s.filter (fun k=>w k≠0),w k•p k:=by rw[Finset.sum_filter];refine Sg rfl fun k _=>by split_ifs<;>simp_all
   rw[g];exact Ch R _ |>.sum_mem
    (fun k hk=>hw0 k (v hk)) m
    (fun k hk=>sC R _ (z k (v hk) (Mf.mp hk).2))
 . intro hx;refine ⟨convexHull_mono (Set.image_subset_range p _) hx,?_⟩;have t:Convex R {y:Fin d->R | l y=c}:=by
    intro y1 hy1 y2 hy2 a b _ _ hab;simp only[Wb,M2,M1,Sm] at hy1 hy2 ⊢;rw[hy1,hy2];linear_combination c*hab
   exact convexHull_min (by rintro _ ⟨k,hk,rfl⟩;exact hk) t hx
lemma _q {p:F6->E8} {g:F6->R3} (v:_t p g) {S:FS}:(∃ (l:(E8) →ₗ[R] R) (c:R),(∀ k,l (p k)<=c)/\∀ k,l (p k)=c<->k∈S)<->_e g Sᶜ:=by
 constructor
 . rintro ⟨l,c,hle,f⟩;refine ⟨fun k=>c-l (p k),?_,?_,?_⟩
   . intro k hk;have m:l (p k)≠c:=fun h=>(mem_compl.mp hk) ((f k).mp h)
     exact sub_pos.mpr (W3 (hle k) m)
   . intro k hk;have t:k∈S:=by simpa using hk
     dsimp;rw[(f k).mpr t,sub_self]
   . ext r;have q:∑ k:F6,g k r=0/\∑ k:F6,g k r•p k=0:=by
      refine (v (fun k=>g k r)).mpr ⟨Pi.single r 1,fun k=>?_⟩
      simp[Pi.single_apply]
     have e:∑ k:F6,g k r*l (p k)=0:=by
      have:=Ca l q.2
      rw[map_sum,map_zero] at this;simpa[M1,Sm] using this
     simp only[Q4,Q0,Sm,Q2,sub_mul,Q7,<-Q9,q.1,Mz,zero_sub,neg_eq_zero];simpa[mul_comm] using e
 . rintro ⟨w,hwp,hw0,hws⟩;obtain ⟨l,c,hlc⟩:=_K v hws;refine ⟨l,c,?_,?_⟩
   . intro k;have n:0<=w k:=by
      by_cases hk:k∈Sᶜ
      . exact Q5 (hwp k hk)
      . rw[hw0 k hk]
     linarith [hlc k]
   . intro k;constructor
     . intro heq;by_contra t;have:=hwp k (mem_compl.mpr t);linarith [hlc k]
     . intro t;have:=hw0 k (by simpa using t);linarith [hlc k]
lemma _y {p:F6->E8} {g:F6->R3} (t:_t p g) (m:∀ k:F6,_e g ({k}ᶜ)):VE p:=by
 have v:∀ k:F6,∃ (l:(E8) →ₗ[R] R) (c:R),(∀ j,l (p j)<=c)/\∀ j,l (p j)=c<->j=k:=by intro k;obtain ⟨l,c,hle,q⟩:=(_q t (S:={k})).mpr (m k);exact ⟨l,c,hle,fun j=>(q j).trans Ms⟩
 constructor
 . intro a b hab;obtain ⟨l,c,_,q⟩:=v a;exact ((q b).mp (by rw[<-hab];exact (q a).mpr rfl)).symm
 . ext x;constructor
   . rintro ⟨k,rfl⟩;obtain ⟨l,c,hle,q⟩:=v k;have d:l (p k)=c:=(q k).mpr rfl;refine ⟨sC R _ ⟨k,rfl⟩,fun y hy z hz f=>?_⟩
     have h:∀ u∈VH p,l u<=c:=by intro u hu;exact convexHull_min (by rintro _ ⟨j,rfl⟩;exact hle j) (_G l c) hu
     rcases f with ⟨a,b,ha,hb,hab,e⟩;have q0:l y=c:=by
      have h1:=h y hy;have h2:=h z hz;have h3:a*l y+b*l z=c:=by
       have:=Ca l e
       simpa[M2,M1,Sm,d] using this
      by_contra hne;have q1:l y < c:=W3 h1 hne;have h4:a*l y+b*l z < a*c+b*c:=
       add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left q1 ha) (mul_le_mul_of_nonneg_left h2 (Q5 hb))
      have h5:a*c+b*c=c:=by linear_combination c*hab
      linarith
     have w:y∈{u∈VH p | l u=c}:=⟨hy,q0⟩
     rw[_f p l c hle] at w;have n:p '' {j | l (p j)=c}={p k}:=by
      ext u;simp only[Set.mem_image,Wb,Set.mem_singleton_iff,q];constructor
      . rintro ⟨j,rfl,rfl⟩;rfl
      . rintro rfl;exact ⟨k,rfl,rfl⟩
     rw[n,convexHull_singleton] at w;exact w
   . intro hx;exact extremePoints_convexHull_subset hx
def _o (g:F6->R3):Set (FS):=
 {S | S=∅\/S=univ\/_e g Sᶜ}
open Classical in
def _k {p:F6->E8} {g:F6->R3} (v:_t p g) (n:∀ k:F6,_e g ({k}ᶜ)):↥(faces (VH p)) ≃o ↥(_o g):=by
 have q3:Function.Injective p:=(_y v n).1;have q:∀ (S:FS) (k:F6),p k∈convexHull R (p '' (S:Set (F6)))<->k∈S:=by
  intro S k;constructor
  . intro hk;by_contra hkS;obtain ⟨l,c,hle,e⟩:=(_q v (S:={k})).mpr (n k);have q0:∀ j∈S,l (p j) < c:=fun j hj=>
     W3 (hle j) (fun h=>hkS (by
      have:j=k:=Ms.mp ((e j).mp h)
      rwa [<-this]))
    have u:l (p k) < c:=by
     rw[_root_.convexHull_eq] at hk;obtain ⟨ι,t,w,z,hw0,hw1,hz,hcm⟩:=hk;rw[<-hcm];have q5:t.Nonempty:=by by_contra h;rw[Finset.not_nonempty_iff_eq_empty] at h;rw[h,sum_empty] at hw1;norm_num at hw1
     rw[Finset.centerMass_eq_of_sum_1 _ _ hw1,map_sum]
     calc ∑ i∈t,l (w i•z i)
      = ∑ i∈t,w i*l (z i):=by simp[M1,Sm]
      _ < ∑ i∈t,w i*c:=by
       refine Finset.sum_lt_sum (fun i hi=>?_) ?_
       . rcases hz i hi with ⟨j,hj,hzj⟩;rw[<-hzj];exact mul_le_mul_of_nonneg_left (Q5 (q0 j hj)) (hw0 i hi)
       . obtain ⟨i₀,hi₀,d⟩:∃ i∈t,0 < w i:=by
          by_contra a;push Not at a;have h0:∑ i∈t,w i<=0:=Finset.sum_nonpos a;linarith
         rcases hz i₀ hi₀ with ⟨j,hj,hzj⟩;exact ⟨i₀,hi₀,by rw[<-hzj];exact mul_lt_mul_of_pos_left (q0 j hj) d⟩
      _=c:=by rw[<-Q8,hw1,one_mul]
    have q4:l (p k)=c:=(e k).mpr (mem_singleton_self k);linarith
  . intro hk;exact sC R _ ⟨k,hk,rfl⟩
 let f:↥(faces (VH p))->↥(_o g):=fun F=>
  ⟨univ.filter (fun k=>p k∈F.val),by
   rcases F.prop with hE | ⟨l,c,hle,hEq⟩
   . left;ext k;simp[hE]
   . by_cases hS:univ.filter (fun k=>p k∈F.val)=univ
     . right;left;exact hS
     . by_cases hE2:univ.filter (fun k=>p k∈F.val)=∅
       . left;exact hE2
       . right;right;rw[<-_q v];refine ⟨l,c,fun k=>hle _ (sC R _ ⟨k,rfl⟩),fun k=>?_⟩
         simp only[Mf,Mu,true_and,hEq,Wb];exact ⟨fun h=>⟨sC R _ ⟨k,rfl⟩,h⟩,fun h=>h.2⟩⟩
 let m:↥(_o g)->↥(faces (VH p)):=fun S=>
  ⟨convexHull R (p '' (S.val:Set (F6))),by
   rcases S.prop with hE | hU | q1
   . left;simp[hE]
   . right;refine ⟨0,0,fun _ _=>le_refl 0,?_⟩
     ext x;simp[hU,VH,vertexHull]
   . right;obtain ⟨l,c,hle,e⟩:=(_q v).mpr q1;refine ⟨l,c,?_,?_⟩
     . intro x hx;exact convexHull_min (by rintro _ ⟨k,rfl⟩;exact hle k) (_G l c) hx
     . rw[_f p l c hle];congr 2;ext k;exact (e k).symm⟩
 refine
  { toFun:=f
    invFun:=m
    left_inv:=fun F=>by
     apply Subtype.ext;dsimp[f,m];rcases F.prop with hE | ⟨l,c,hle,hEq⟩
     . simp[hE]
     . rw[hEq,_f p l c (fun k=>hle _ (sC R _ ⟨k,rfl⟩))]
       congr 2;ext k;have q2:({j:F6 | l (p j)=c}:Set (F6)) = ((univ.filter (fun j:F6=>l (p j)=c)):Set (F6)):=by ext j;simp
       rw[q2];simp only[Finset.mem_coe,Mf,Mu,true_and];exact q (univ.filter (fun j:F6=>l (p j)=c)) k |>
        fun h=>by simpa using h
    right_inv:=fun S=>by
     ext k;dsimp[f,m];simp[q]
    map_rel_iff':=fun {F₁ F2}=>by
     constructor
     . intro y;have b:∀ F:↥(faces (VH p)),F.val=convexHull R (p '' ((f F).val:Set (F6))):=by
        intro F;rcases F.prop with hE | ⟨l,c,hle,hEq⟩
        . simp[f,hE]
        . rw[hEq,_f p l c (fun k=>hle _ (sC R _ ⟨k,rfl⟩))]
          congr 2;ext k;simp only[f,Finset.mem_coe,Mf,Mu,true_and,Wb,hEq];exact ⟨fun h=>⟨sC R _ ⟨k,rfl⟩,h⟩,fun h=>h.2⟩
       show F₁.val⊆F2.val
       rw[b F₁,b F2];exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr y))
     . intro y k hk;exact Mf.mpr ⟨Mu k,y (Mf.mp hk).2⟩ }
lemma _c {z:R2} (_hz:z∈_D) (k:F6):_e (G z) ({k}ᶜ):=by
 let i0:F1:=⟨k.val/2,by omega⟩
 let q:F3->F1:=if i0.val < 3 then ![⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩] else ![⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩]
 have w:∀ r:F3,q r≠i0:=fun r=>by
  dsimp[q];split_ifs<;>(fin_cases r<;>intro h<;>have:=Ca Fin.val h<;>dsimp[i0] at *<;>omega)
 let v:=G z k;let d:R3:=if i0.val < 3 then ![v 0+v 1-v 2,v 2-v 1,v 2-v 0] else ![v 2,v 0,v 1];have m:∑ r:F3,d r•V z (q r)=v:=by dsimp[q,d];split_ifs<;>(ext s;fin_cases s<;>simp[Qm,V,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk])
 let bp (j:F6):R:=∑ r:F3,if j=⟨2*(q r).val,by omega⟩ then max (d r) 0 else if j=⟨2*(q r).val+1,by omega⟩ then max (-d r) 0 else 0
 have t:∀ j,0<=bp j:=fun j=>W0 fun r _=>by split_ifs<;>positivity
 have e:bp k=0:=Qz fun r _=>by
  have h1:k≠⟨2*(q r).val,by omega⟩:=fun h=>w r (Fe (by have:=Ca Fin.val h;dsimp[i0] at *;omega))
  have h2:k≠⟨2*(q r).val+1,by omega⟩:=fun h=>w r (Fe (by have:=Ca Fin.val h;dsimp[i0] at *;omega))
  simp[h1,h2]
 have p:∑ j:F6,bp j•G z j=v:=by
  simp_rw[bp,Finset.sum_smul];rw[Qy,<-m];refine Sg rfl fun r _=>?_
  let e0:F6:=⟨2*(q r).val,by omega⟩;let e1:F6:=⟨2*(q r).val+1,by omega⟩
  have g:e0≠e1:=fun h=>by have:=Ca Fin.val h;dsimp[e0,e1] at this;omega
  rw[<-Ss (Su ({e0,e1}:FS))]
  . rw[Sp g];simp only[↓reduceIte,g.symm,e0,e1,_6,_ap,smul_neg];rw[<-Ql,<-sub_smul,_C]
  . intro j _ hj;simp only[Mi,Ms,not_or] at hj;simp[e0,e1,hj.1,hj.2]
 refine _j (c:=fun j=>1+bp j) (fun j _=>by linarith [t j]) ?_
 have f:∑ j∈({k}:FS)ᶜ,G z j=-v:=by
  have:=W9 ({k}:FS) (G z)
  rw[_aw z,sum_singleton] at this;exact eq_neg_of_add_eq_zero_right this
 have n:∑ j∈({k}:FS)ᶜ,bp j•G z j=v:=by
  have:=W9 ({k}:FS) (fun j=>bp j•G z j)
  rw[p,sum_singleton,e,Qj,zero_add] at this;exact this
 simp_rw[add_smul,one_smul,Sa,f,n,neg_add_cancel]
lemma _i {z:R2} (hz:z∈_D):VE (L z):=
 _y (_n z) (_c hz)
lemma _a0 {z:R2} (hz:z∈_D):L z∈realizations (L z0):=by
 refine ⟨_i hz,?_⟩
 have q:_o (G z0)=_o (G z):=by ext S;simp only[_o,Wb,_ab hz]
 exact ⟨(_k (_n z0) (_c _g)).trans
  ((OrderIso.setCongr _ _ q).trans
   (_k (_n z) (_c hz)).symm)⟩
open Classical in
lemma _b {q:F6->E8} (hq:VE q) (k:F6):{q k}∈faces (VH q):=by
 let S:Set (E8):=q '' ({k}ᶜ:Set (F6));have n:q k∉convexHull R S:=by
  intro q7;rw[_root_.convexHull_eq] at q7;obtain ⟨ι,t,w,z,hw0,hw1,hz,hcm⟩:=q7;let t':=t.filter (fun i=>w i≠0)
  have v:t'⊆t:=Finset.filter_subset _ _;have a:∑ i∈t',w i=1:=by rw[<-hw1,Finset.sum_filter];refine Sg rfl fun i _=>by split_ifs<;>simp_all
  have q2:∑ i∈t',w i•z i=q k:=by rw[<-hcm,Finset.centerMass_eq_of_sum_1 _ _ hw1,Finset.sum_filter];refine Sg rfl fun i _=>by split_ifs<;>simp_all
  have qb:t'.Nonempty:=by by_contra h;rw[Finset.not_nonempty_iff_eq_empty] at h;rw[h,sum_empty] at a;norm_num at a
  obtain ⟨i₀,hi₀⟩:=qb;have m:0 < w i₀:=
   W3 (hw0 i₀ (v hi₀)) (Ne.symm (Mf.mp hi₀).2)
  have e:z i₀≠q k:=by rcases hz i₀ (v hi₀) with ⟨j,hj,hzj⟩;rw[<-hzj];intro heq;exact hj (hq.1 heq)
  have q3:w i₀ < 1:=by
   have qf:w i₀<=1:=by rw[<-a];exact Finset.single_le_sum (fun i hi=>hw0 i (v hi)) hi₀
   refine W3 qf fun heq=>e ?_
   have q4:∑ i∈t'.erase i₀,w i=0:=by
    have:=add_sum_erase t' w hi₀
    linarith
   have q8:∀ i∈t'.erase i₀,w i=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i hi=>hw0 i (v (Qw hi)))).mp q4
   have qc:∑ i∈t',w i•z i=w i₀•z i₀:=by
    rw[<-add_sum_erase t' (fun i=>w i•z i) hi₀]
    have:∑ i∈t'.erase i₀,w i•z i=0:=
     Qz fun i hi=>by rw[q8 i hi,Qj]
    rw[this,Qi]
   rw[qc,heq,one_smul] at q2;exact q2
  let b:=1-w i₀;have p:0 < b:=sub_pos.mpr q3;let y:E8:=∑ i∈t'.erase i₀,(w i/b)•z i;have d:y∈VH q:=by
   have q6:∑ i∈t'.erase i₀,w i/b=1:=by
    rw[<-Finset.sum_div];have:=add_sum_erase t' w hi₀;have:∑ i∈t'.erase i₀,w i=b:=by dsimp[b];linarith
    rw[this,div_self (Q6 p)]
   exact (Ch R (Set.range q)).sum_mem
    (fun i hi=>div_nonneg (hw0 i (v (Qw hi))) (Q5 p))
    q6
    (fun i hi=>by
     rcases hz i (v (Qw hi)) with ⟨j,_,hzj⟩;rw[<-hzj];exact sC R _ ⟨j,rfl⟩)
  have g:z i₀∈VH q:=by rcases hz i₀ (v hi₀) with ⟨j,_,hzj⟩;rw[<-hzj];exact sC R _ ⟨j,rfl⟩
  have qa:q k∈openSegment R (z i₀) y:=by
   refine ⟨w i₀,b,m,p,by dsimp[b];ring,?_⟩
   rw[<-q2,<-add_sum_erase t' (fun i=>w i•z i) hi₀]
   congr 1;dsimp[y];rw[W1];refine Sg rfl fun i _=>?_
   rw[Qg,mul_div_cancel₀ _ (Q6 p)]
  have qe:q k∈(VH q).extremePoints R:=by rw[<-hq.2];exact ⟨k,rfl⟩
  exact e (qe.2 g d qa)
 have q1:IsClosed (convexHull R S):=
  ((Set.toFinite S).isCompact_convexHull (𝕜:=R)).isClosed
 obtain ⟨f,u,hlt,hgt⟩:=
  geometric_hahn_banach_point_closed (Ch R S) q1 n
 let l:(E8) →ₗ[R] R:=-f.toLinearMap;let c:R:=l (q k);have q0:∀ j:F6,l (q j)<=c:=by
  intro j;by_cases hjk:j=k
  . subst hjk;exact le_refl _
  . have q9:q j∈convexHull R S:=sC R S ⟨j,hjk,rfl⟩;have h1:=hgt (q j) q9;dsimp[l,c];linarith
 have q5:∀ j:F6,l (q j)=c<->j=k:=by
  intro j;constructor
  . intro heq;by_contra hjk;have q9:q j∈convexHull R S:=sC R S ⟨j,hjk,rfl⟩;have h1:=hgt (q j) q9;dsimp[l,c] at heq;linarith
  . rintro rfl;rfl
 right;refine ⟨l,c,?_,?_⟩
 . intro x hx;exact convexHull_min (by rintro _ ⟨j,rfl⟩;exact q0 j) (_G l c) hx
 . rw[_f q l c q0];have qd:q '' {j | l (q j)=c}={q k}:=by
    ext x;simp only[Set.mem_image,Wb,Set.mem_singleton_iff,q5];exact ⟨by rintro ⟨j,rfl,rfl⟩;rfl,by rintro rfl;exact ⟨k,rfl,rfl⟩⟩
   rw[qd,convexHull_singleton]
lemma _Y {q:F6->E8} (hq:VE q) (F:↥(faces (VH q))):(F.val≠∅/\∀ G:↥(faces (VH q)),G<=F->G.val=∅\/G=F) ↔ ∃ k:F6,F.val={q k}:=by
 constructor
 . rintro ⟨hne,e⟩;rcases F.prop with hE | ⟨l,c,hle,hEq⟩
   . exact absurd hE hne
   . have w:F.val=convexHull R (q '' {k | l (q k)=c}):=by
      rw[hEq,_f q l c (fun k=>hle _ (sC R _ ⟨k,rfl⟩))]
     have p:({k | l (q k)=c}:Set (F6)).Nonempty:=by by_contra h;rw[Set.not_nonempty_iff_eq_empty] at h;rw[h,Set.image_empty,convexHull_empty] at w;exact hne w
     obtain ⟨k,hk⟩:=p;have t:q k∈F.val:=by rw[w];exact sC R _ ⟨k,hk,rfl⟩
     let G:↥(faces (VH q)):=⟨{q k},_b hq k⟩;have v:G<=F:=Set.singleton_subset_iff.mpr t;rcases e G v with hGE | f
     . exact absurd hGE (Set.singleton_ne_empty _)
     . exact ⟨k,Ca Subtype.val f.symm⟩
 . rintro ⟨k,hk⟩;refine ⟨by rw[hk];exact Set.singleton_ne_empty _,fun G v=>?_⟩
   have g:G.val⊆{q k}:=hk ▸ v;rcases Set.subset_singleton_iff_eq.mp g with hE | hEq
   . exact Oi hE
   . exact Oj (Subtype.ext (hEq.trans hk.symm))
lemma _E {S:FS} (h0:(0:F6)∈S) (h1:(1:F6)∈S) (h2:(2:F6)∈S) (h3:(3:F6)∈S) (h4:(4:F6)∈S) (h5:(5:F6)∈S):_e (G z0) S:=by
 let B:FS:={0,1,2,3,4,5};have hB:_e (G z0) B:=_j (c:=fun _=>1) (by simp) (by
  dsimp[B];rw[Si (by decide),Si (by decide),Si (by decide),Si (by decide),Sp (by decide)];ext r;fin_cases r<;>simp[G,V])
 have t:B⊆S:=fun k hk=>by
  simp only[B,Mi,Ms] at hk;rcases hk with rfl | rfl | rfl | rfl | rfl | rfl<;>assumption
 have p:∀ k∈S,_e (G z0) (insert k B):=fun k _=>by
  by_cases hkB:k∈B
  . rw[insert_eq_of_mem hkB];exact hB
  . let v:=-G z0 k;let w:E6:=fun j=>
     if j=k then 1 else if j=2 then 1+max (v 0) 0 else if j=3 then 1+max (-v 0) 0
     else if j=4 then 1+max (v 1) 0 else if j=5 then 1+max (-v 1) 0
     else if j=0 then 1+max (v 2) 0 else if j=1 then 1+max (-v 2) 0 else 0
    have q:k≠0/\k≠1/\k≠2/\k≠3/\k≠4/\k≠5:=by simp only[B,Mi,Ms,not_or] at hkB;exact ⟨hkB.1,hkB.2.1,hkB.2.2.1,hkB.2.2.2.1,hkB.2.2.2.2.1,hkB.2.2.2.2.2⟩
    have m:w k=1:=by simp[w]
    have f:w 0=1+max (v 2) 0:=by simp[w,q.1.symm]
    have z:w 1=1+max (-v 2) 0:=by simp[w,q.2.1.symm]
    have y:w 2=1+max (v 0) 0:=by simp[w,q.2.2.1.symm]
    have n:w 3=1+max (-v 0) 0:=by simp[w,q.2.2.2.1.symm]
    have g:w 4=1+max (v 1) 0:=by simp[w,q.2.2.2.2.1.symm]
    have e:w 5=1+max (-v 1) 0:=by simp[w,q.2.2.2.2.2.symm]
    refine _j (c:=w) (fun j hj=>by
     simp only[Mi,B,Ms] at hj;rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp only[m,f,z,y,n,g,e]<;>positivity) ?_
    rw[Si hkB];dsimp[B];rw[Si (by decide),Si (by decide),Si (by decide),Si (by decide),Sp (by decide),m,f,z,y,n,g,e,(_R z0).1,(_R z0).2.1,(_R z0).2.2.1,(_R z0).2.2.2.1,(_R z0).2.2.2.2.1,(_R z0).2.2.2.2.2];ext r;fin_cases r <;>
     simp only[Q1,Q0,Sm,Q2,Cz,Co,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
     first
     | (have hm:=_C (v 0);dsimp[v] at hm ⊢;linarith)
     | (have hm:=_C (v 1);dsimp[v] at hm ⊢;linarith)
     | (have hm:=_C (v 2);dsimp[v] at hm ⊢;linarith)
 have h:∀ A:FS,A⊆S->_e (G z0) (A∪B):=fun A=>by
  induction A using Finset.induction_on with
  | empty=>intro _;simpa using hB
  | insert a T _ ih=>
   intro hAS;rw[show insert a T∪B=insert a B∪(T∪B) by ext x;simp;tauto]
   exact _a3 (p a (hAS (mem_insert_self a T))) (ih fun x hx=>hAS (mem_insert_of_mem hx))
 rw[<-Finset.union_eq_left.mpr t];exact h S Subset.rfl
lemma _V {q:F6->E8} (hq:q∈realizations (L z0)):∃ (s0:F6 ≃ F6) (q6:F6->R3),_t (q ∘ s0) q6/\∀ S:FS,_e q6 S<->_e (G z0) S:=by
 rcases hq with ⟨qo,⟨e⟩⟩;have f:VE (L z0):=_i _g;have qa:∀ k:F6,∃ j:F6,(e ⟨{L z0 k},_b f k⟩).val={q j}:=by
  intro k;have ha:(⟨{L z0 k},_b f k⟩:↥(faces (VH (L z0)))).val≠∅ ∧ ∀ G:↥(faces (VH (L z0))),G<=⟨{L z0 k},_⟩->G.val=∅\/G=⟨{L z0 k},_⟩:=
   (_Y f _).mpr ⟨k,rfl⟩
  have qc:(e ⟨∅,Oi rfl⟩).val=∅:=by
   have q4:e ⟨∅,Oi rfl⟩<=⟨∅,Oi rfl⟩:=by have h1:⟨∅,Oi rfl⟩<=e.symm ⟨∅,Oi rfl⟩:=Set.empty_subset _;simpa using e.monotone h1
   exact Set.subset_empty_iff.mp q4
  let aK:↥(faces (VH (L z0))):=
   ⟨{L z0 k},_b f k⟩
  have w8:(e aK).val≠∅ ∧ ∀ G:↥(faces (VH q)),G<=e aK->G.val=∅\/G=e aK:=by
   refine ⟨fun h0=>ha.1 ?_,fun G hG=>?_⟩
   . have h1:e aK=e ⟨∅,Oi rfl⟩:=Subtype.ext (h0.trans qc.symm);exact Ca Subtype.val (e.injective h1)
   . have w6:e.symm G<=aK:=by
      rw[<-e.map_rel_iff];simpa using hG
     rcases ha.2 (e.symm G) w6 with hE | hEq
     . left;have:e.symm G=⟨∅,Oi rfl⟩:=Subtype.ext hE;have:=Ca e this;simpa[qc] using Ca Subtype.val this
     . right;have:=Ca e hEq;simpa using this
  exact (_Y qo _).mp w8
 choose sf hsf using qa;have w7:Function.Injective sf:=by
  intro a b hab;have qt:e ⟨{L z0 a},_b f a⟩ = e ⟨{L z0 b},_b f b⟩:=
   Subtype.ext (by rw[hsf a,hsf b,hab])
  have w5:=Ca Subtype.val (e.injective qt);exact f.1 (Set.singleton_eq_singleton_iff.mp w5)
 let s0:F6 ≃ F6:=Equiv.ofBijective sf (Finite.injective_iff_bijective.mp w7);let q':F6->E8:=q ∘ s0;have g:VH q'=VH q:=by dsimp[VH,vertexHull,q'];congr 1;ext x;simp[s0.surjective.range_comp]
 let f0:↥(_o (G z0)) ≃o ↥(faces (VH q)):=
  (_k (_n z0) (_c _g)).symm.trans e
 have qm:∀ (S:↥(_o (G z0))) (k:F6),q' k∈(f0 S).val<->k∈S.val:=by
  intro S k;have qs:(f0 ⟨{k},Oj (Oj (_c _g k))⟩).val={q' k}:=by
   dsimp[f0,q',s0];have h1:((_k (_n z0) (_c _g)).symm ⟨{k},Oj (Oj (_c _g k))⟩).val={L z0 k}:=by simp[_k]
   have h2:(_k (_n z0) (_c _g)).symm ⟨{k},Oj (Oj (_c _g k))⟩ = ⟨{L z0 k},_b f k⟩:=Subtype.ext h1;rw[h2];exact hsf k
  have qv:q' k∈(f0 S).val ↔ f0 ⟨{k},Oj (Oj (_c _g k))⟩<=f0 S:=by
   show q' k∈(f0 S).val<->(f0 ⟨{k},_⟩).val⊆(f0 S).val
   rw[qs,Set.singleton_subset_iff]
  rw[qv,f0.map_rel_iff];exact Finset.singleton_subset_iff
 let q1:ℕ->ℕ:=fun r=>if r=58 then 0 else if r=57 then 2 else if r=56 then 4 else 61-r
 let cS:F9->FS:=fun r=>(univ.filter fun k:F6=>k.val < q1 r.val)ᶜ
 have t:∀ r:F9,cS r∈_o (G z0):=fun r=>by
  dsimp[cS,q1];split_ifs with h58 h57 h56
  . exact Oj (Oi (by ext k;simp))
  . refine Oj (Oj ?_);rw[compl_compl]
    refine _j (c:=fun _=>1) (by simp) ?_
    rw[show (univ.filter fun k:F6=>k.val < 2)={0,1} by decide,Sp (by decide)];simp[G]
  . refine Oj (Oj ?_);rw[compl_compl]
    refine _j (c:=fun _=>1) (by simp) ?_
    rw[show (univ.filter fun k:F6=>k.val < 4)={0,1,2,3} by decide,Si (by decide),Si (by decide),Sp (by decide)]
    ext s;fin_cases s<;>simp[G,V]
  . refine Oj (Oj ?_);rw[compl_compl]
    exact _E (by simp;omega) (by simp;omega) (by simp;omega) (by simp;omega) (by simp;omega) (by simp;omega)
 have q9:∀ (r:ℕ) (hr:r+1 < 59),cS ⟨r,by omega⟩ ⊂ cS ⟨r+1,hr⟩:=fun r hr=>by
  have wb:q1 (r+1) < q1 r:=by dsimp[q1];split_ifs<;>omega
  have q4:q1 (r+1) < 62:=by dsimp[q1];split_ifs<;>omega
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk=>by simp only[cS,mem_compl,Mf,Mu,true_and] at hk ⊢;omega,fun qt=>?_⟩
  have h1:(⟨q1 (r+1),q4⟩:F6)∈cS ⟨r+1,hr⟩:=by simp[cS]
  rw[<-qt] at h1;simp only[cS,mem_compl,Mf,Mu,true_and] at h1;omega
 let sH:Set (E8)->Submodule R (E9):=
  fun A=>Submodule.span R ((fun x:E8=>Fc (1:R) x) '' A)
 have z:∀ (r:ℕ) (hr:r+1 < 59),Module.finrank R (sH (f0 ⟨cS ⟨r,by omega⟩,t _⟩).val) < Module.finrank R (sH (f0 ⟨cS ⟨r+1,hr⟩,t _⟩).val):=by
  intro r hr;let F₁:=f0 ⟨cS ⟨r,by omega⟩,t _⟩
  let F2:=f0 ⟨cS ⟨r+1,hr⟩,t _⟩;have qp:=q9 r hr;have qk:F₁.val⊆F2.val:=f0.monotone (Q5 qp);have qe:sH F₁.val<=sH F2.val:=
   span_mono (Set.image_mono qk)
  apply finrank_lt_finrank_of_lt;refine W3 qe fun hEq=>?_
  have w3:F₁.val≠F2.val:=fun h=>
   (ne_of_lt qp) (Ca Subtype.val (f0.injective (Subtype.ext h)))
  obtain ⟨y,hy2,hy1⟩:∃ y∈F2.val,y∉F₁.val:=by by_contra qr;push Not at qr;exact w3 (Set.Subset.antisymm qk qr)
  rcases F₁.prop with hE | ⟨l,c,q4,qq⟩
  ·
   have qx:(61:F6)∈cS ⟨r,by omega⟩:=by simp only[cS,q1,mem_compl,Mf,Mu,true_and];split_ifs<;>omega
   have qb:=(qm ⟨cS ⟨r,by omega⟩,t _⟩ 61).mpr qx
   rw[hE] at qb;exact qb
  . have q7:F2.val⊆VH q:=by
     rcases F2.prop with hE2 | ⟨_,_,_,qz⟩
     . simp[hE2]
     . rw[qz];exact fun x hx=>hx.1
    have wa:l y < c:=
     W3 (q4 y (q7 hy2)) (fun h=>hy1 (by rw[qq];exact ⟨q7 hy2,h⟩))
    let Ψ:(E9) →ₗ[R] R:=
     { toFun:=fun v=>c*v 0-l (Fin.tail v)
       map_add':=fun u v=>by
        have:Fin.tail (u+v)=Fin.tail u+Fin.tail v:=by ext i;simp[Fin.tail]
        rw[this,M2];simp;ring
       map_smul':=fun a v=>by
        have:Fin.tail (a•v)=a•Fin.tail v:=by ext i;simp[Fin.tail]
        rw[this,M1];simp;ring }
    have ql:∀ v∈sH F₁.val,Ψ v=0:=by
     intro v hv;refine span_induction (p:=fun v _=>Ψ v=0)
      (fun w hw=>?_) (map_zero Ψ)
      (fun a b _ _ ha hb=>by rw[M2,ha,hb,Qi])
      (fun a b _ hb=>by rw[M1,hb,Qk]) hv
     rcases hw with ⟨x,hx,rfl⟩;have w9:l x=c:=by rw[qq] at hx;exact hx.2
     simp[Ψ,w9]
    have qw:Fc (1:R) y∈sH F₁.val:=by rw[hEq];exact Submodule.subset_span ⟨y,hy2,rfl⟩
    have hΨy:=ql _ qw;simp[Ψ] at hΨy;linarith
 have q3:∀ r:F9,r.val+1<=Module.finrank R (sH (f0 ⟨cS r,t r⟩).val):=by
  intro ⟨r,hr⟩;induction r with
  | zero=>
   have qx:(61:F6)∈cS ⟨0,hr⟩:=by dsimp[cS,q1];simp
   have qb:=(qm ⟨cS ⟨0,hr⟩,t _⟩ 61).mpr qx;have w4:(Fc (1:R) (q' 61):E9)≠0:=by intro h;have:=Cf h 0;simp at this
   have qc:sH (f0 ⟨cS ⟨0,hr⟩,t _⟩).val≠⊥:=by intro h;exact w4 ((Submodule.mem_bot R).mp (h ▸ Submodule.subset_span ⟨q' 61,qb,rfl⟩))
   exact Nat.pos_of_ne_zero (fun h0=>qc (Submodule.finrank_eq_zero.mp h0))
  | succ m ih=>exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (z m hr))
 let M:=_N q';have q8:sH (f0 ⟨cS ⟨58,by omega⟩,t _⟩).val<=LinearMap.range M:=by
  rw[Submodule.span_le];rintro _ ⟨x,hx,rfl⟩;have q5:x∈VH q':=by
   rw[g];rcases (f0 ⟨cS ⟨58,by omega⟩,t _⟩).prop with hE | ⟨_,_,_,hEq⟩
   . rw[hE] at hx;exact hx.elim
   . rw[hEq] at hx;exact hx.1
  rw[VH,vertexHull,convexHull_range_eq_exists_affineCombination] at q5;obtain ⟨s,w,_,hw1,rfl⟩:=q5;refine ⟨fun k=>if k∈s then w k else 0,?_⟩
  rw[W8 _ _ _ hw1];have hs:M (fun k=>if k∈s then w k else 0)=∑ k∈s,w k•Fc (1:R) (q' k):=by
   dsimp[M,_N];rw[<-Ss (Su s)]
   . exact Sg rfl fun k hk=>by simp[hk]
   . intro k _ hk;simp[hk]
  rw[hs];ext i;refine Fin.cases ?_ (fun j=>?_) i
  . simpa[Q4,Q0] using hw1
  . simp[Q4,Q0]
 have qn:LinearMap.range M=⊤:=by
  apply Submodule.eq_top_of_finrank_eq;rw[Qu];have h1:59<=Module.finrank R (LinearMap.range M):=
   (q3 ⟨58,by omega⟩).trans (Submodule.finrank_mono q8)
  have h2:Module.finrank R (LinearMap.range M)<=59:=by
   have:=Submodule.finrank_le (LinearMap.range M)
   rw[Qu] at this;exact this
  omega
 have qi:Module.finrank R (ker M)=3:=by have h:=finrank_range_add_finrank_ker M;rw[qn,finrank_top,Qu,Qu] at h;omega
 let b:Module.Basis (F3) R (ker M):=
  (Module.finBasis R (ker M)).reindex (finCongr qi)
 let q6:F6->R3:=fun k r=>(b r).val k
 have q0:_t q' q6:=by
  intro c;have qf:(∑ k,c k=0/\∑ k,c k•q' k=0)<->c∈ker M:=by
   rw[mem_ker];constructor
   . rintro ⟨h0,h1⟩;ext i;refine Fin.cases ?_ ?_ i
     . simpa[M,_N,Q4,Q0] using h0
     . intro j;simpa[M,_N,Q4,Q0] using Cf h1 j
   . intro hM0;refine ⟨?_,?_⟩
     . simpa[M,_N,Q4,Q0] using Cf hM0 0
     . ext j;simpa[M,_N,Q4,Q0] using Cf hM0 j.succ
  rw[qf];constructor
  . intro hc;let qh:R3:=b.repr ⟨c,hc⟩;refine ⟨qh,fun k=>?_⟩
    have w0:=b.sum_repr ⟨c,hc⟩;have w1:(∑ r:F3,qh r•(b r).val)=c:=by have h1:(∑ r:F3,qh r•b r).val=c:=Ca Subtype.val w0;simpa only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul] using h1
    have hk:=Cf w1 k;simpa[q6,Q4,Q0,Sm] using hk.symm
  . rintro ⟨qh,qy⟩;have hc:c=(∑ r:F3,qh r•b r).val:=by
     ext k;simp[q6,qy,Q4,Q0,Sm]
    rw[hc];exact (∑ r:F3,qh r•b r).prop
 have n:∀ k,q' k∈VH q:=fun k=>by rw[<-g];exact sC R _ ⟨k,rfl⟩
 have qd:∀ S:FS,_e q6 S<->_e (G z0) S:=fun S=>by
  by_cases hE:S=∅
  . subst hE;exact ⟨fun _=>⟨0,by simp,by simp,by simp⟩,fun _=>⟨0,by simp,by simp,by simp⟩⟩
  by_cases hU:S=univ
  . subst hU;exact ⟨fun _=>_E (Mu _) (Mu _) (Mu _) (Mu _) (Mu _) (Mu _),
     fun _=>by rw[show (univ:FS)=(∅:FS)ᶜ by simp,<-_q q0];exact ⟨0,1,fun _=>by norm_num,fun _=>by norm_num⟩⟩
  have q2:Sᶜ≠∅:=fun h=>hU (by simpa using Ca Compl.compl h)
  have qg:Sᶜ≠univ:=fun h=>hE (by simpa using Ca Compl.compl h)
  rw[show S=Sᶜᶜ by simp,<-_q q0];constructor
  . rintro ⟨l,c,q4,w2⟩;let F:↥(faces (VH q)):=⟨{x∈VH q | l x=c},Oj ⟨l,c,fun x hx=>convexHull_min (by rintro _ ⟨k,rfl⟩;exact q4 k) (_G l c) (g ▸ hx),rfl⟩⟩
    let T:=f0.symm F;have qj:T.val=Sᶜ:=by ext k;rw[<-qm T k,OrderIso.apply_symm_apply];simp only[F,Wb,<-w2 k];exact ⟨fun h=>h.2,fun h=>⟨n k,h⟩⟩
    rcases T.prop with h1 | h2 | h3
    . exact absurd (qj.symm.trans h1) q2
    . exact absurd (qj.symm.trans h2) qg
    . rw[qj,compl_compl] at h3;simpa using h3
  . intro qu;have d:Sᶜ∈_o (G z0):=Oj (Oj (by simpa using qu));let F:=f0 ⟨Sᶜ,d⟩;rcases F.prop with hE2 | ⟨l,c,q4,hEq⟩
    . obtain ⟨k,hk⟩:=Finset.nonempty_iff_ne_empty.mpr q2;have:=(qm ⟨Sᶜ,d⟩ k).mpr hk;rw[hE2] at this;exact this.elim
    . refine ⟨l,c,fun k=>q4 _ (n k),fun k=>?_⟩
      rw[<-qm ⟨Sᶜ,d⟩ k];simp only[F,hEq,Wb];exact ⟨fun h=>⟨n k,h⟩,fun h=>h.2⟩
 exact ⟨s0,q6,q0,qd⟩
def _u (a b:R3):R3:=
 ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
lemma _a5 (u a b:R3):_a u a b=u 0*_u a b 0+u 1*_u a b 1+u 2*_u a b 2:=by simp only[_a,_u,Cz,Co,Matrix.cons_val];ring
lemma _as {u a b c d v:R3} (hu:u≠0) (h1:_a u a b=0) (h2:_a u c d=0) (hv:v≠0) (hv1:_a v a b=0) (hv2:_a v c d=0) (k:_u (_u a b) (_u c d)≠0):∃ s:R,s≠0/\u=s•v:=by
 let n1:=_u a b;let n2:=_u c d;let w:=_u n1 n2;have p:∀ x:R3,_a x a b=0->_a x c d=0 → ∀ i j:F3,x i*w j=x j*w i:=by
  intro x hx1 hx2 i j;rw[_a5] at hx1 hx2;change x 0*n1 0+x 1*n1 1+x 2*n1 2=0 at hx1;change x 0*n2 0+x 1*n2 1+x 2*n2 2=0 at hx2;fin_cases i<;>fin_cases j <;>
   simp only[w,_u,Cz,Co,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
   first | rfl | linear_combination n2 2*hx1-n1 2*hx2 | linear_combination n1 2*hx2-n2 2*hx1 | linear_combination n1 1*hx2-n2 1*hx1 | linear_combination n2 1*hx1-n1 1*hx2 | linear_combination n2 0*hx1-n1 0*hx2 | linear_combination n1 0*hx2-n2 0*hx1
 obtain ⟨r,hr⟩:∃ r:F3,w r≠0:=by by_contra t;push Not at t;exact k (funext t)
 have q:u=(u r/w r)•w:=by ext j;simp only[Q0,Sm];rw[div_mul_eq_mul_div,eq_div_iff hr];exact p u h1 h2 j r
 have h:v=(v r/w r)•w:=by ext j;simp only[Q0,Sm];rw[div_mul_eq_mul_div,eq_div_iff hr];exact p v hv1 hv2 j r
 have f:u r≠0:=by intro h0;rw[h0,zero_div,Qj] at q;exact hu q
 have e:v r≠0:=by intro h0;rw[h0,zero_div,Qj] at h;exact hv h
 refine ⟨u r/v r,div_ne_zero f e,?_⟩
 calc u=(u r/w r)•w:=q
  _=(u r/v r)•((v r/w r)•w):=by rw[Qg];congr 1;field_simp[hr,e]
  _=(u r/v r)•v:=by rw[<-h]
lemma _ax {u:R3} (hu:u≠0) {a b c d v:R3} (h1:_a u a b=0) (h2:_a u c d=0) (hv:v≠0) (hv1:_a v a b=0) (hv2:_a v c d=0) (q:_u (_u a b) (_u c d)≠0):∃ s:R,s≠0/\u=s•v:=
 _as hu h1 h2 hv hv1 hv2 q
set_option maxHeartbeats 800000 in
lemma _ay {g_q:F6->R3} (qg:∀ S:FS,_e g_q S<->_e (G z0) S):∃ (z:R2),z∈_D/\∃ (A:(R3) ≃ₗ[R] (R3)) (c:E6),(∀ k,0 < c k)/\∀ k,A (g_q k)=c k•G z k:=by
 have wl:∀ k:F6,g_q k≠0:=fun k h0=>by
  have h1:_e g_q {k}:=_j (c:=fun _=>1) (by simp) (by simp[h0])
  rcases _A ((qg {k}).mp h1) Subset.rfl with ⟨c,hcp,_,p⟩;rw[sum_singleton] at p;exact absurd (smul_eq_zero.mp p) (not_or.mpr ⟨Q6 (hcp k (by simp)),_at _g k⟩)
 have wo:∀ i:F1,∃ a0:R,0 < a0 ∧ g_q ⟨2*i.val+1,by omega⟩=(-a0)•g_q ⟨2*i.val,by omega⟩:=fun i=>by
  let e0:F6:=⟨2*i.val,by omega⟩;let e1:F6:=⟨2*i.val+1,by omega⟩
  have wb:e0≠e1:=fun h=>by have:=Ca Fin.val h;dsimp[e0,e1] at this;omega
  have w6:_e (G z0) {e0,e1}:=_j (c:=fun _=>1) (by simp)
   (by rw[Sp wb];simp[e0,e1,_6,_ap])
  rcases _A ((qg {e0,e1}).mpr w6) Subset.rfl with ⟨c,hcp,_,p⟩;rw[Sp wb] at p;have hs:0 < c e0:=hcp e0 (by simp);have wj:0 < c e1:=hcp e1 (by simp);refine ⟨c e0/c e1,div_pos hs wj,?_⟩;ext r;have hr:=Cf p r;simp only[Q1,Q0,Sm,Q2] at hr ⊢;have:c e1≠0:=Q6 wj;field_simp;linarith
 choose a0 hap hae using wo;let w:F1->R3:=fun i=>g_q ⟨2*i.val,by omega⟩
 have q5:∀ i j k:F1,_a (w i) (w j) (w k)=0<->_a (V z0 i) (V z0 j) (V z0 k)=0:=by
  intro i j k;by_cases hij:i=j;· subst hij;simp[_7]
  by_cases hjk:j=k;· subst hjk;simp[_ae]
  by_cases hik:i=k;· subst hik;simp[_af]
  have wg:∀ (g1 g2:F6->R3) (β:F1->R),(∀ m:F1,0 < β m) → (∀ m:F1,g1 ⟨2*m.val+1,by omega⟩=(-β m)•g1 ⟨2*m.val,by omega⟩) → (∀ S,_e g1 S->_e g2 S) → (∀ m:F1,∃ γ:R,0 < γ/\g2 ⟨2*m.val+1,by omega⟩=(-γ)•g2 ⟨2*m.val,by omega⟩) → _a (g1 ⟨2*i.val,by omega⟩) (g1 ⟨2*j.val,by omega⟩) (g1 ⟨2*k.val,by omega⟩)=0 → _a (g2 ⟨2*i.val,by omega⟩) (g2 ⟨2*j.val,by omega⟩) (g2 ⟨2*k.val,by omega⟩)=0:=by
   intro g1 g2 β hβp hβeq h12 hγ ww;let M:M3:=
    Matrix.of ![g1 ⟨2*i.val,by omega⟩,g1 ⟨2*j.val,by omega⟩,g1 ⟨2*k.val,by omega⟩]
   have wk:M.det=0:=by simp only[M,det_fin_three,of_apply,Cz,Co,Matrix.cons_val];simp only[_a] at ww;linarith
   have w4:¬ LI R ![g1 ⟨2*i.val,by omega⟩,g1 ⟨2*j.val,by omega⟩,g1 ⟨2*k.val,by omega⟩]:=fun hli=>
    not_isUnit_zero (by rw[<-wk,<-Matrix.isUnit_iff_isUnit_det];exact (linearIndependent_rows_iff_isUnit (A:=M)).mp (by simpa[M] using hli))
   obtain ⟨r,wu,idx,w0⟩:=Fintype.not_linearIndependent_iff.mp w4;have wc:r 0•g1 ⟨2*i.val,by omega⟩+r 1•g1 ⟨2*j.val,by omega⟩ + r 2•g1 ⟨2*k.val,by omega⟩=0:=by simpa[Qm] using wu
   let pick (m:F1) (t:R):F6:=if 0<=t then ⟨2*m.val,by omega⟩ else ⟨2*m.val+1,by omega⟩
   let wt (m:F1) (t:R):R:=if 0<=t then t else (-t) / β m;have w7:∀ m t,wt m t•g1 (pick m t)=t•g1 ⟨2*m.val,by omega⟩:=fun m t=>by
    dsimp[wt,pick];split_ifs with h
    . rfl
    . rw[hβeq m,Qg];congr 1;have:=Q6 (hβp m);field_simp
   have f:∀ m t,(pick m t).val/2=m.val:=fun m t=>by dsimp[pick];split_ifs<;>simp<;>omega
   have qa:pick i (r 0)≠pick j (r 1):=fun h=>hij (Fe (by rw[<-f i (r 0),<-f j (r 1),h]))
   have q9:pick i (r 0)≠pick k (r 2):=fun h=>hik (Fe (by rw[<-f i (r 0),<-f k (r 2),h]))
   have qd:pick j (r 1)≠pick k (r 2):=fun h=>hjk (Fe (by rw[<-f j (r 1),<-f k (r 2),h]))
   let B:FS:={pick i (r 0),pick j (r 1),pick k (r 2)};let c1:E6:=fun x=>
    if x=pick i (r 0) then wt i (r 0) else if x=pick j (r 1) then wt j (r 1)
    else if x=pick k (r 2) then wt k (r 2) else 0
   have wf:∀ m t,0<=wt m t:=fun m t=>by
    dsimp[wt];split_ifs with h;exact h;exact div_nonneg (by linarith) (Q5 (hβp m))
   have wm:_e g1 (univ.filter fun x=>0 < c1 x):=_Z (B:=B)
    (fun x=>by dsimp[c1];split_ifs<;>first | exact wf _ _ | exact le_refl 0)
    (fun x hx=>by simp only[B,Mi,Ms,not_or] at hx;simp[c1,hx.1,hx.2.1,hx.2.2])
    (by rw[Si (by simp[qa,q9]),Sp qd];simp only[c1,↓reduceIte,qa.symm,q9.symm,qd.symm,w7];rw[<-Qh];exact wc)
   have wv:(univ.filter fun x=>0 < c1 x)⊆B:=fun x hx=>by
    have kb:=(Mf.mp hx).2;by_contra qt;simp only[B,Mi,Ms,not_or] at qt;simp[c1,qt.1,qt.2.1,qt.2.2] at kb
   rcases _A (h12 _ wm) wv with ⟨c2,qy,_,qz⟩;rw[Si (by simp[qa,q9]),Sp qd] at qz;obtain ⟨γi,hγip,hγieq⟩:=hγ i;obtain ⟨γj,hγjp,hγjeq⟩:=hγ j;obtain ⟨γk,hγkp,hγkeq⟩:=hγ k;let sgn (t γ:R):R:=if 0<=t then 1 else -γ;have qx:∀ m t γ,g2 ⟨2*m.val+1,by omega⟩=(-γ)•g2 ⟨2*m.val,by omega⟩ → g2 (pick m t)=sgn t γ•g2 ⟨2*m.val,by omega⟩:=fun m t γ h=>by dsimp[pick,sgn];split_ifs<;>simp[h]
   rw[qx i (r 0) γi hγieq,qx j (r 1) γj hγjeq,qx k (r 2) γk hγkeq,Qg,Qg,Qg,<-Qh] at qz;have qh:∀ m t,t≠0->0 < wt m t:=fun m t ht=>by
    dsimp[wt];split_ifs with h;exact W3 h ht.symm;exact div_pos (by linarith) (hβp m)
   have qf:∀ t γ,0 < γ->sgn t γ≠0:=fun t γ h=>by dsimp[sgn];split_ifs<;>linarith
   refine _Q ?_ qz
   fin_cases idx
   . exact Oi (Qc (Q6 (qy _ (Mf.mpr ⟨Mu _,by simp only[c1,↓reduceIte];exact qh i _ w0⟩))) (qf _ _ hγip))
   . exact Oj (Oi (Qc (Q6 (qy _ (Mf.mpr ⟨Mu _,by simp only[c1,qa.symm,↓reduceIte];exact qh j _ w0⟩))) (qf _ _ hγjp)))
   . exact Oj (Oj (Qc (Q6 (qy _ (Mf.mpr ⟨Mu _,by simp only[c1,q9.symm,qd.symm,↓reduceIte];exact qh k _ w0⟩))) (qf _ _ hγkp)))
  exact ⟨fun h0=>by simpa[_6] using wg g_q (G z0) a0 hap hae (fun S=>(qg S).mp) (fun _=>⟨1,one_pos,by simp[_6,_ap]⟩) h0,
   fun h0=>wg (G z0) g_q (fun _=>1) (fun _=>one_pos) (fun _=>by simp[_6,_ap]) (fun S=>(qg S).mpr) (fun m=>⟨a0 m,hap m,hae m⟩) (by simpa[_6] using h0)⟩
 let M0:M3:=(Matrix.of ![w 1,w 2,w 0]).transpose;have w1:M0.det≠0:=by
  have h0:_a (V z0 1) (V z0 2) (V z0 0)=1:=by simp[_a,V]
  have wb:_a (w 1) (w 2) (w 0)≠0:=fun h=>by rw[(q5 1 2 0).mp h] at h0;norm_num at h0
  rw[det_transpose];intro h;apply wb;simp only[det_fin_three,of_apply,Cz,Co,Matrix.cons_val] at h;simp only[_a];linarith
 let w3:M3:=M0⁻¹;have q0:w3*M0=1:=Qs M0 (Iu.mpr w1);have q4:M0.mulVec ![1,0,0]=w 1/\M0.mulVec ![0,1,0]=w 2/\M0.mulVec ![0,0,1]=w 0:=by refine ⟨?_,?_,?_⟩<;>ext r<;>fin_cases r<;>simp[M0,Matrix.mulVec,dotProduct,Qm]
 let u0:F1->R3:=fun i=>w3.mulVec (w i)
 have qq:u0 0=![0,0,1]:=by dsimp[u0];rw[<-q4.2.2,Qo,q0,Qr]
 have qo:u0 1=![1,0,0]:=by dsimp[u0];rw[<-q4.1,Qo,q0,Qr]
 have qp:u0 2=![0,1,0]:=by dsimp[u0];rw[<-q4.2.1,Qo,q0,Qr]
 have q7:w3.det≠0:=fun h0=>by have:=Ca Matrix.det q0;rw[det_mul,h0,Zm,det_one] at this;exact zero_ne_one this
 have qe:∀ i j k:F1,_a (u0 i) (u0 j) (u0 k)=0<->_a (V z0 i) (V z0 j) (V z0 k)=0:=fun i j k=>by
  rw[<-q5 i j k];dsimp[u0];rw[_X,W5,or_iff_right q7]
 have e:u0 3 0≠0/\u0 3 1≠0/\u0 3 2≠0:=⟨
  fun h=>by have:=(qe 3 0 2).mp (by rw[qq,qp];simp[_a,h]);simp[_a,V] at this,
  fun h=>by have:=(qe 3 0 1).mp (by rw[qq,qo];simp[_a,h]);simp[_a,V] at this,
  fun h=>by have:=(qe 3 1 2).mp (by rw[qo,qp];simp[_a,h]);simp[_a,V] at this⟩
 let D:M3:=Matrix.diagonal ![(u0 3 0)⁻¹,(u0 3 1)⁻¹,(u0 3 2)⁻¹];have we:D.det≠0:=by simp[D,det_diagonal,Fin.prod_univ_three,e.1,e.2.1,e.2.2]
 let Am:M3:=D*w3;have q1:Am.det≠0:=by rw[det_mul];exact Qc we q7
 let u:F1->R3:=fun i=>Am.mulVec (w i)
 have wp:∀ i:F1,u i≠0:=fun i h0=>wl ⟨2*i.val,by omega⟩ (by
  have h1:=Ca Am⁻¹.mulVec h0;dsimp[u] at h1;rw[Qo,Qs _ (Iu.mpr q1),Qr,Qp] at h1;exact h1)
 have qb:∀ i j k:F1,_a (u i) (u j) (u k)=0<->_a (V z0 i) (V z0 j) (V z0 k)=0:=fun i j k=>by
  rw[<-q5 i j k];dsimp[u];rw[_X,W5,or_iff_right q1]
 have q2:∀ i:F1,u i=D.mulVec (u0 i):=fun i=>by dsimp[u,u0,Am];rw[Qo]
 have p0:∃ s:R,s≠0/\u 0=s•![0,0,1]:=⟨(u0 3 2)⁻¹,inv_ne_zero e.2.2,by rw[q2,qq];ext r;fin_cases r<;>simp[D,mulVec_diagonal]⟩
 have p1:∃ s:R,s≠0/\u 1=s•![1,0,0]:=⟨(u0 3 0)⁻¹,inv_ne_zero e.1,by rw[q2,qo];ext r;fin_cases r<;>simp[D,mulVec_diagonal]⟩
 have p2:∃ s:R,s≠0/\u 2=s•![0,1,0]:=⟨(u0 3 1)⁻¹,inv_ne_zero e.2.1,by rw[q2,qp];ext r;fin_cases r<;>simp[D,mulVec_diagonal]⟩
 have wn:u 3=![1,1,1]:=by rw[q2];ext r;fin_cases r<;>simp[D,mulVec_diagonal,e.1,e.2.1,e.2.2]
 have p3:∃ s:R,s≠0/\u 3=s•![1,1,1]:=⟨1,one_ne_zero,by simp[wn]⟩
 have p:∀ {i a b:F1} {va vb:R3},_a (V z0 i) (V z0 a) (V z0 b)=0->(∃ s:R,s≠0/\u a=s•va)->(∃ s:R,s≠0/\u b=s•vb) → _a (u i) va vb=0:=by rintro i a b va vb h0 ⟨sa,hsa,hua⟩ ⟨sb,hsb,hub⟩;have h:=(qb i a b).mpr h0;rw[hua,hub,_v,_l] at h;exact (W5.mp ((W5.mp h).resolve_left hsa)).resolve_left hsb
 have n:∀ (i a b c d:F1) {va vb vc vd} (v:R3),(∃ s:R,s≠0/\u a=s•va)->(∃ s:R,s≠0/\u b=s•vb) → (∃ s:R,s≠0/\u c=s•vc)->(∃ s:R,s≠0/\u d=s•vd) → (h1:_a (V z0 i) (V z0 a) (V z0 b)=0:=by exact _m _ _ _ rfl rfl) →
  (h2:_a (V z0 i) (V z0 c) (V z0 d)=0:=by exact _m _ _ _ rfl rfl) →
  (hv:v≠0:=by intro h;simp[funext_iff,Fin.forall_fin_succ] at h) →
  (hv1:_a v va vb=0:=by simp[_a];try ring) →
  (hv2:_a v vc vd=0:=by simp[_a];try ring) →
  (hcr:_u (_u va vb) (_u vc vd)≠0:=by intro h;simp[funext_iff,Fin.forall_fin_succ,_u] at h;try norm_num at h) →
  ∃ s:R,s≠0/\u i=s•v:=fun i _ _ _ _ _ _ _ _ _ ha hb hc hd h1 h2 hv hv1 hv2 hcr=>
  _ax (wp i) (p h1 ha hb) (p h2 hc hd) hv hv1 hv2 hcr
 have p4:=n 4 0 1 3 2 ![1,0,1] p0 p1 p3 p2;have p5:=n 5 0 2 3 1 ![0,1,1] p0 p2 p3 p1;have p6:=n 6 0 3 1 2 ![1,1,0] p0 p3 p1 p2;have p7:=n 7 4 5 1 2 ![1,-1,0] p4 p5 p1 p2;have p8:=n 8 5 6 3 2 ![1,2,1] p5 p6 p3 p2;have p9:=n 9 0 8 1 2 ![1,2,0] p0 p8 p1 p2;have h8:=n 10 5 9 3 2 ![1,3,1] p5 p9 p3 p2;have kc:=n 11 0 10 1 2 ![1,3,0] p0 h8 p1 p2;have hg:=n 12 10 1 0 2 ![0,3,1] h8 p1 p0 p2;have kg:=n 13 12 7 0 1 ![3,0,1] hg p7 p0 p1;have wy:=n 14 5 11 3 2 ![1,4,1] p5 kc p3 p2;have wx:=n 15 14 1 0 2 ![0,4,1] wy p1 p0 p2;have k1:=n 16 15 13 1 2 ![3,-4,0] wx kg p1 p2;have wz:=n 17 0 14 1 2 ![1,4,0] p0 wy p1 p2;have hj:=n 18 15 6 12 7 ![-1,7,2] wx p6 hg p7;have k8:=n 19 18 17 0 2 ![0,11,2] hj wz p0 p2;have kd:=n 20 19 4 1 2 ![2,-11,0] k8 p4 p1 p2;have k0:=n 21 15 4 1 2 ![1,-4,0] wx p4 p1 p2;have wh:∀ (i:F1),_a (V z0 i) (V z0 3) (V z0 1)=0->_a (V z0 i) (V z0 1) (V z0 2)≠0->_a (V z0 i) (V z0 0) (V z0 2)≠0 → u i 1=u i 2/\u i 2≠0/\u i 0≠0:=fun i hl hz hx=>by
  have h1:=p hl p3 p1;simp only[_a,Cz,Co,Matrix.cons_val] at h1;refine ⟨by linarith,fun h0=>hz ((qb i 1 2).mp ?_),fun h0=>hx ((qb i 0 2).mp ?_)⟩
  . rcases p1 with ⟨s1,_,hu1⟩;rcases p2 with ⟨s2,_,hu2⟩;rw[hu1,hu2,_v,_l];simp[_a,h0]
  . rcases p0 with ⟨s0,_,hu0⟩;rcases p2 with ⟨s2,_,hu2⟩;rw[hu0,hu2,_v,_l];simp[_a,h0]
 have qm:=wh 22 (_m _ _ _ rfl rfl) (by simp[_a,V,z0]) (by simp[_a,V,z0]);let x:R:=u 22 0/u 22 2;have qj:x≠0:=div_ne_zero qm.2.2 qm.2.1;have wq:∃ s:R,s≠0/\u 22=s•![x,1,1]:=⟨u 22 2,qm.2.1,by ext r;fin_cases r<;>simp[x,qm.1,mul_div_cancel₀ _ qm.2.1]⟩
 have ke:=n 23 0 22 3 2 ![x,1,x] p0 wq p3 p2;have hy:=n 24 22 2 23 1 ![x^2,1,x] wq p2 ke p1;have k2:=n 25 24 20 0 2 ![0,11*x^2+2,2*x] hy kd p0 p2
  (hv:=fun h=>by have:=Cf h 2;simp at this;exact qj this)
  (hcr:=fun h=>qj (by have:=Cf h 2;simp[_u] at this;nlinarith))
 have qk:=wh 26 (_m _ _ _ rfl rfl) (by simp[_a,V,z0]) (by simp[_a,V,z0]);let y:R:=u 26 0/u 26 2;have qv:y≠0:=div_ne_zero qk.2.2 qk.2.1;have ws:∃ s:R,s≠0/\u 26=s•![y,1,1]:=⟨u 26 2,qk.2.1,by ext r;fin_cases r<;>simp[y,qk.1,mul_div_cancel₀ _ qk.2.1]⟩
 have ka:=n 27 0 26 3 2 ![y,1,y] p0 ws p3 p2;have k6:=n 28 26 2 27 1 ![y^2,1,y] ws p2 ka p1;have hw:=n 29 28 16 0 2 ![0,4*y^2+3,3*y] k6 k1 p0 p2
  (hv:=fun h=>by have:=Cf h 2;simp at this;exact qv this)
  (hcr:=fun h=>qv (by have:=Cf h 2;simp[_u] at this;nlinarith))
 have kf:=n 30 25 17 18 1 ![-11*x^2+7*x-2,28*x,8*x] k2 wz hj p1
  (hv:=fun h=>by have:=Cf h 2;simp at this;exact qj this)
  (hcr:=fun h=>qj (by have:=Cf h 2;simp[_u] at this;nlinarith))
 have wd:33*x^2*y+6*y+8*x*y^2+6*x=42*x*y:=by rcases k0 with ⟨s21,h7,hf⟩;rcases hw with ⟨s29,h9,he⟩;rcases kf with ⟨s30,h5,hh⟩;have h:=(qb 21 29 30).mpr (by simp[_a,V,z0];norm_num);rw[hf,he,hh,_B,_v,_l] at h;have hd:=(W5.mp ((W5.mp ((W5.mp h).resolve_left h7)).resolve_left h9)).resolve_left h5;simp only[_a,Cz,Co,Matrix.cons_val] at hd;linarith
 have qc:∀ S:FS,_e (fun k=>Am.mulVec (g_q k)) S<->_e (G z0) S:=fun S=>by
  rw[<-qg S];constructor<;>rintro ⟨c,hcp,hc0,p⟩<;>refine ⟨c,hcp,hc0,?_⟩
  . have h1:=Ca Am⁻¹.mulVec p;rw[Qp,Qq] at h1;simpa[Qn,Qo,Qs _ (Iu.mpr q1)] using h1
  . have h1:=Ca Am.mulVec p;rw[Qp,Qq] at h1;simpa[Qn] using h1
 have qi:∀ i:F1,Am.mulVec (g_q ⟨2*i.val+1,by omega⟩)=(-a0 i)•u i:=fun i=>by
  rw[hae i,Qn]
 have ⟨s0,_,hu0⟩:=p0;have ⟨s1,_,hu1⟩:=p1;have ⟨s2,_,hu2⟩:=p2;have ⟨s5,_,hu5⟩:=p5;have ⟨s22,_,ho⟩:=wq;have ⟨s26,_,hn⟩:=ws;have h3:Am.mulVec (g_q 7)=(-a0 3)•![1,1,1]:=by simpa[wn] using qi 3
 have g:0 < s0/\0 < s1/\0 < s2:=by
  have hG:_e (G z0) {0,2,4,7}:=_j (c:=fun _=>1) (by simp) (by
   rw[Si (by decide),Si (by decide),Sp (by decide)];ext r;fin_cases r<;>simp[G,V])
  rcases _A ((qc _).mpr hG) Subset.rfl with ⟨c,hcp,_,p⟩;rw[Si (by decide),Si (by decide),Sp (by decide)] at p;change c 0•u 0+(c 2•u 1+(c 4•u 2+c 7•Am.mulVec (g_q 7)))=0 at p;rw[hu0,hu1,hu2,h3] at p;have wr:=Cf p 0;have qw:=Cf p 1;have k5:=Cf p 2;simp only[Q1,Q0,Sm,Q2,Cz,Co,Matrix.cons_val] at wr qw k5;have:=hcp 0 (by decide);have:=hcp 2 (by decide);have:=hcp 4 (by decide);have:=hcp 7 (by decide);have:=hap 3;refine ⟨?_,?_,?_⟩<;>nlinarith
 have h4:0 < s5:=by
  have hG:_e (G z0) {2,10,7}:=_j (c:=fun _=>1) (by simp) (by
   rw[Si (by decide),Sp (by decide)];ext r;fin_cases r<;>simp[G,V])
  rcases _A ((qc _).mpr hG) Subset.rfl with ⟨c,hcp,_,p⟩;rw[Si (by decide),Sp (by decide)] at p;change c 2•u 1+(c 10•u 5+c 7•Am.mulVec (g_q 7))=0 at p;rw[hu1,hu5,h3] at p;have qw:=Cf p 1;simp only[Q1,Q0,Sm,Q2,Cz,Co] at qw;have:=hcp 10 (by decide);have:=hcp 7 (by decide);have:=hap 3;nlinarith
 have ql:∀ (i:F1) (v sv:R),u i=sv•![v,1,1] → _e (G z0) {6,10,⟨2*i.val+1,by omega⟩}->6≠(⟨2*i.val+1,by omega⟩:F6) → 10≠(⟨2*i.val+1,by omega⟩:F6)->0 < v:=fun i v sv hui hG h6 h10=>by
  let k:F6:=⟨2*i.val+1,by omega⟩
  rcases _A ((qc _).mpr hG) Subset.rfl with ⟨c,hcp,_,p⟩;rw[Si (by simp[show (6:F6)≠10 by decide,h6]),Sp h10] at p
  change c 6•u 3+(c 10•u 5+c k•Am.mulVec (g_q k))=0 at p;rw[wn,hu5,qi i,hui] at p;have wr:=Cf p 0;have qw:=Cf p 1;simp only[Q1,Q0,Sm,Q2,Cz,Co] at wr qw;have:=hcp 6 (by simp);have:=hcp 10 (by simp);have:=hcp k (by simp[k]);have:=hap i;have:0 < c k*a0 i*sv:=by nlinarith
  nlinarith
 have w8:0 < x:=ql 22 x s22 ho
  (_j (c:=fun k=>if k=6 then 3 else if k=10 then 4 else 7) (fun _ _=>by split_ifs<;>norm_num)
   (by rw[Si (by decide),Sp (by decide)];ext r;fin_cases r<;>simp[G,V,z0]<;>norm_num))
  (by decide) (by decide)
 have w5:0 < y:=ql 26 y s26 hn
  (_j (c:=fun k=>if k=6 then 6 else if k=10 then 1 else 7) (fun _ _=>by split_ifs<;>norm_num)
   (by rw[Si (by decide),Sp (by decide)];ext r;fin_cases r<;>simp[G,V,z0]<;>norm_num))
  (by decide) (by decide)
 let z:R2:=(x,y);have hz:z∈_D:=⟨w8,w5,wd⟩;have w9:∀ i:F1,∃ s:R,s≠0/\u i=s•V z i:=fun i=>by
  fin_cases i
  all_goals assumption
 choose s hs_ne q6 using w9;have qs:∀ i:F1,0 < s i:=fun i=>by
  by_cases hi0:i=0;· subst hi0;have h:=Cf (q6 0) 2;rw[hu0] at h;simp[V] at h;rw[<-h];exact g.1
  by_cases hi1:i=1;· subst hi1;have h:=Cf (q6 1) 0;rw[hu1] at h;simp[V] at h;rw[<-h];exact g.2.1
  by_cases hi2:i=2;· subst hi2;have h:=Cf (q6 2) 1;rw[hu2] at h;simp[V] at h;rw[<-h];exact g.2.2
  let a:=V z i 0;let b:=V z i 1;let c:=V z i 2;let q3:F6:=⟨2*i.val+1,by omega⟩
  have q:∀ m:F6,m.val < 6->m≠q3:=fun m hm h=>by
   have kh:3<=i.val:=by have:i.val≠0:=fun h=>hi0 (Fe h);have:i.val≠1:=fun h=>hi1 (Fe h);have:i.val≠2:=fun h=>hi2 (Fe h);omega
   have:=Ca Fin.val h;dsimp[q3] at this;omega
  let wt:E6:=fun k=>
   if k=q3 then 1 else if k=2 then max a 0 else if k=3 then max (-a) 0
   else if k=4 then max b 0 else if k=5 then max (-b) 0
   else if k=0 then max c 0 else if k=1 then max (-c) 0 else 0
  let B:FS:={q3,0,1,2,3,4,5};have qn:q3∉({0,1,2,3,4,5}:FS):=by
   simp only[Mi,Ms,not_or];exact ⟨(q 0 (by decide)).symm,(q 1 (by decide)).symm,(q 2 (by decide)).symm,
    (q 3 (by decide)).symm,(q 4 (by decide)).symm,(q 5 (by decide)).symm⟩
  have wa:∑ k∈B,wt k•G z k=0:=by
   dsimp[B];rw[Si qn,Si (by decide),Si (by decide),Si (by decide),Si (by decide),Sp (by decide)];have ⟨hG0,hG1,hG2,hG3,hG4,hG5⟩:=_R z;rw[show wt q3=1 by simp[wt],show wt 0=max c 0 by simp[wt,q 0 (by decide)],show wt 1=max (-c) 0 by simp[wt,q 1 (by decide)],show wt 2=max a 0 by simp[wt,q 2 (by decide)],show wt 3=max (-a) 0 by simp[wt,q 3 (by decide)],show wt 4=max b 0 by simp[wt,q 4 (by decide)],show wt 5=max (-b) 0 by simp[wt,q 5 (by decide)],_ap z i,hG0,hG1,hG2,hG3,hG4,hG5]
   ext r;fin_cases r<;>simp only[Q1,Q0,Q3,Sm,Q2,Cz,Co,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>linarith [_C a,_C b,_C c]
  have w2:_e (G z) (univ.filter fun k=>0 < wt k):=_Z (B:=B)
   (fun k=>by dsimp[wt];split_ifs<;>positivity)
   (fun k hk=>by simp only[B,Mi,Ms,not_or] at hk;simp[wt,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.1,hk.2.2.2.2.2.1,hk.2.2.2.2.2.2]) wa
  have wv:(univ.filter fun k=>0 < wt k)⊆B:=fun k hk=>by
   have k7:=(Mf.mp hk).2;by_contra q8;simp only[B,Mi,Ms,not_or] at q8;simp[wt,q8.1,q8.2.1,q8.2.2.1,q8.2.2.2.1,q8.2.2.2.2.1,q8.2.2.2.2.2.1,q8.2.2.2.2.2.2] at k7
  rcases _A ((qc _).mpr ((_ab hz _).mp w2)) wv with ⟨d,hdp,hd0,hds⟩;dsimp[B] at hds;rw[Si qn,Si (by decide),Si (by decide),Si (by decide),Si (by decide),Sp (by decide)] at hds;have hu:Am.mulVec (g_q q3)=(-a0 i)•(s i•V z i):=by rw[qi i,q6 i]
  have k9:Am.mulVec (g_q 1)=(-a0 0)•(s0•![0,0,1]):=by simpa[hu0] using qi 0
  have k3:Am.mulVec (g_q 3)=(-a0 1)•(s1•![1,0,0]):=by simpa[hu1] using qi 1
  have k4:Am.mulVec (g_q 5)=(-a0 2)•(s2•![0,1,0]):=by simpa[hu2] using qi 2
  change d q3•Am.mulVec (g_q q3)+(d 0•u 0+(d 1•Am.mulVec (g_q 1)+(d 2•u 1+(d 3•Am.mulVec (g_q 3)+(d 4•u 2+d 5•Am.mulVec (g_q 5))))))=0 at hds;rw[hu,hu0,k9,hu1,k3,hu2,k4] at hds;have wi:0 < d q3:=hdp q3 (Mf.mpr ⟨Mu _,by simp[wt]⟩)
  have qr:∀ {v sp αp dp dn:R},v≠0->0 < sp->0 < αp → (v < 0->dp=0/\0 < dn)->(0 < v->dn=0/\0 < dp) → d q3*(-a0 i*(s i*v))+dp*sp+dn*(-αp*sp)=0->0 < s i:=by
   intro v sp αp dp dn hv hsp hαp hq qg heq;have hαi:=hap i;rcases W4 hv with h | h
   . obtain ⟨h0,hp⟩:=hq h;rw[h0] at heq;exact pos_of_mul_pos_right (show 0 < d q3*a0 i*(-v)*s i by nlinarith [Qa (Qa hp hαp) hsp]) (Q5 (Qa (Qa wi hαi) (neg_pos.mpr h)))
   . obtain ⟨h0,hp⟩:=qg h;rw[h0] at heq;exact pos_of_mul_pos_right (show 0 < d q3*a0 i*v*s i by nlinarith [Qa hp hsp]) (Q5 (Qa (Qa wi hαi) h))
  have hi:a≠0\/b≠0\/c≠0:=by by_contra h;push Not at h;exact _ad hz i (by ext r;fin_cases r<;>[exact h.1;exact h.2.1;exact h.2.2])
  have qu:∀ (m1 m2:F6),wt m1<=0->0 < wt m2->d m1=0/\0 < d m2:=fun _ _ h1 h2=>
   ⟨hd0 _ (by simp[h1]),hdp _ (Mf.mpr ⟨Mu _,h2⟩)⟩
  rcases hi with ha | hb | hc
  . have hr:=Cf hds 0;simp only[Q1,Q0,Sm,Q2,Cz] at hr;exact qr ha g.2.1 (hap 1)
     (fun h=>qu 2 3 (by simp[wt,q 2 (by decide)];linarith) (by simp[wt,q 3 (by decide)];linarith))
     (fun h=>qu 3 2 (by simp[wt,q 3 (by decide)];linarith) (by simp[wt,q 2 (by decide)];linarith)) (by dsimp[a];linarith)
  . have hr:=Cf hds 1;simp only[Q1,Q0,Sm,Q2,Cz,Co] at hr;exact qr hb g.2.2 (hap 2)
     (fun h=>qu 4 5 (by simp[wt,q 4 (by decide)];linarith) (by simp[wt,q 5 (by decide)];linarith))
     (fun h=>qu 5 4 (by simp[wt,q 5 (by decide)];linarith) (by simp[wt,q 4 (by decide)];linarith)) (by dsimp[b];linarith)
  . have hr:=Cf hds 2;simp only[Q1,Q0,Sm,Q2,Matrix.cons_val] at hr;exact qr hc g.1 (hap 0)
     (fun h=>qu 0 1 (by simp[wt,q 0 (by decide)];linarith) (by simp[wt,q 1 (by decide)];linarith))
     (fun h=>qu 1 0 (by simp[wt,q 1 (by decide)];linarith) (by simp[wt,q 0 (by decide)];linarith)) (by dsimp[c];linarith)
 let Ae:(R3) ≃ₗ[R] (R3):=LinearEquiv.ofLinearMap (Matrix.toLin' Am) (Matrix.toLin' Am⁻¹)
  (LinearMap.ext fun v=>by simp[Qo,mul_nonsing_inv _ (Iu.mpr q1)])
  (LinearMap.ext fun v=>by simp[Qo,Qs _ (Iu.mpr q1)])
 let c:E6:=fun k=>if k.val % 2=0 then s ⟨k.val/2,by omega⟩ else a0 ⟨k.val/2,by omega⟩*s ⟨k.val/2,by omega⟩
 refine ⟨z,hz,Ae,c,fun k=>by dsimp[c];split_ifs<;>[exact qs _;exact Qa (hap _) (qs _)],fun k=>?_⟩
 let i:F1:=⟨k.val/2,by omega⟩
 by_cases hpar:k.val % 2=0
 . rw[show k=⟨2*i.val,by omega⟩ from Fe (by dsimp[i];omega)]
   dsimp[Ae,c,G];simp only[show (2*i.val) % 2=0 by omega,↓reduceIte,show (2*i.val)/2=i.val by omega];exact q6 i
 . rw[show k=⟨2*i.val+1,by omega⟩ from Fe (by dsimp[i];omega)]
   dsimp[Ae,c];rw[if_neg (by omega),show (⟨(2*i.val+1)/2,by omega⟩:F1)=i from Fe (show (2*i.val+1)/2=i.val by omega),_ap,hae i,Qn]
   change (-a0 i)•u i=(a0 i*s i)•(-V z i);rw[q6 i,Qg,smul_neg,neg_mul,Qf]
lemma _J {p q:F6->E8} {gp gq:F6->R3} (hp:_t p gp) (hq:_t q gq) (A:(R3) ≃ₗ[R] (R3)) (c:E6) (hc:∀ k,0 < c k) (hEq:∀ k,A (gq k)=c k•gp k):PE (VH p) (VH q):=by
 let Mp:=_N p;let Mq:(E6) →ₗ[R] (E9):=
  { toFun:=fun v=>∑ k,(v k*c k)•Fc 1 (q k)
    map_add':=fun u v=>by simp_rw[Q1,add_mul,add_smul,Sa]
    map_smul':=fun a v=>by simp_rw[Q0,Sm,mul_assoc,mul_smul,<-W1,RingHom.id_apply] }
 have f:∀ {r:F6->E8} {gr:F6->R3},_t r gr->∀ u:E6,(∑ k,u k•Fc (1:R) (r k)=0)<->∃ lam:R3,∀ k,u k=∑ j,lam j*gr k j:=fun hr u=>by
  rw[<-hr u];constructor
  . intro h0;refine ⟨by simpa[Q4,Q0] using Cf h0 0,?_⟩
    ext j;simpa[Q4,Q0] using Cf h0 j.succ
  . rintro ⟨h0,h1⟩;ext i;refine Fin.cases (by simpa[Q4,Q0] using h0) (fun j=>by simpa[Q4,Q0] using Cf h1 j) i
 have z:∀ (B:(R3) →ₗ[R] (R3)) (u v:R3),∑ r,((LinearMap.toMatrix' B).transpose.mulVec u) r*v r=∑ r,u r*(B v) r:=fun B u v=>by
  have hB:∀ s,(B v) s=∑ r,LinearMap.toMatrix' B s r*v r:=fun s=>by
   simpa[Matrix.mulVec,dotProduct] using (Cf (toMatrix'_mulVec B v) s).symm
  simp_rw[hB,Matrix.mulVec,dotProduct,transpose_apply,Q8,Q9];rw[Qy];exact Sg rfl fun r _=>Sg rfl fun s _=>by ring
 have m:ker Mp=ker Mq:=by
  ext v;simp only[mem_ker];change (∑ k,v k•Fc 1 (p k)=0)<->(∑ k,(v k*c k)•Fc 1 (q k)=0);rw[f hp v,f hq (fun k=>v k*c k)];constructor
  . rintro ⟨lam,q3⟩;refine ⟨(LinearMap.toMatrix' A.toLinearMap).transpose.mulVec lam,fun k=>?_⟩
    rw[z A.toLinearMap lam (gq k),LinearEquiv.coe_coe,hEq k,q3 k,Q8];exact Sg rfl fun r _=>by simp[Q0];ring
  . rintro ⟨mu,hmu⟩;refine ⟨(LinearMap.toMatrix' A.symm.toLinearMap).transpose.mulVec mu,fun k=>?_⟩
    have b:A.symm (gp k)=(c k)⁻¹•gq k:=A.injective (by rw[A.apply_symm_apply,M1,hEq k,Qg,Qd (Q6 (hc k)),one_smul]);rw[z A.symm.toLinearMap mu (gp k),LinearEquiv.coe_coe,b];have h2:∑ r,mu r*((c k)⁻¹•gq k) r=(c k)⁻¹*(v k*c k):=by rw[hmu k,Q9];exact Sg rfl fun r _=>by simp[Q0];ring
    rw[h2,mul_comm (v k),<-mul_assoc,Qd (Q6 (hc k)),one_mul]
 let eR:LinearMap.range Mp ≃ₗ[R] LinearMap.range Mq:=
  Mp.quotKerEquivRange.symm.trans ((quotEquivOfEq _ _ m).trans Mq.quotKerEquivRange)
 obtain ⟨Cp,hCp⟩:=Submodule.exists_isCompl (LinearMap.range Mp);obtain ⟨Cq,hCq⟩:=Submodule.exists_isCompl (LinearMap.range Mq);let eC:Cp ≃ₗ[R] Cq:=LinearEquiv.ofFinrankEq Cp Cq (by
  have:=finrank_add_eq_of_isCompl hCp;have:=finrank_add_eq_of_isCompl hCq;have:=eR.finrank_eq;omega)
 let g:(E9) ≃ₗ[R] (E9):=
  (prodEquivOfIsCompl _ _ hCp).symm.trans ((eR.prodCongr eC).trans (prodEquivOfIsCompl _ _ hCq))
 have e:∀ k:F6,g (Fc 1 (p k))=c k•Fc 1 (q k):=fun k=>by
  have h1:g (Mp (Pi.single k 1))=Mq (Pi.single k 1):=by
   have q5:(prodEquivOfIsCompl _ _ hCp).symm (Mp (Pi.single k 1))=(⟨Mp (Pi.single k 1),Mr Mp _⟩,0):=
    (prodEquivOfIsCompl _ _ hCp).injective (by rw[LinearEquiv.apply_symm_apply];exact (Qi _).symm)
   have q4:eR ⟨Mp (Pi.single k 1),Mr Mp _⟩=⟨Mq (Pi.single k 1),Mr Mq _⟩:=by dsimp[eR];rw[show Mp.quotKerEquivRange.symm ⟨Mp (Pi.single k 1),_⟩=Submodule.Quotient.mk (Pi.single k 1) from Mp.quotKerEquivRange.injective (by simp)];rfl
   dsimp[g];rw[q5];simp only[map_zero,q4];exact Qi _
  simpa[Mp,_N,Mq,Pi.single_apply] using h1
 have n:∀ (p1 q1:F6->E8) (d:E6) (hd:∀ k,0 < d k) (T:(E9) ≃ₗ[R] (E9)) (hT:∀ k,T (Fc 1 (p1 k))=d k•Fc 1 (q1 k)) (x:E8),x∈VH p1->∃ y∈VH q1,∃ a:R,a≠0/\T (Fc 1 x)=a•Fc 1 y:=fun p1 q1 d hd T hT x hx=>by
  rw[VH,vertexHull,convexHull_range_eq_exists_affineCombination] at hx;obtain ⟨s,w,hw0,hw1,rfl⟩:=hx;let a:R:=∑ k∈s,w k*d k;have t:0 < a:=by
   obtain ⟨k0,hk0,q2⟩:∃ k∈s,0 < w k:=by by_contra h;push Not at h;linarith [Finset.sum_nonpos h]
   exact lt_of_lt_of_le (Qa q2 (hd k0)) (Finset.single_le_sum (fun k hk=>Qb (hw0 k hk) (Q5 (hd k))) hk0)
  refine ⟨∑ k∈s,(w k*d k/a)•q1 k,(Ch R (Set.range q1)).sum_mem
   (fun k hk=>div_nonneg (Qb (hw0 k hk) (Q5 (hd k))) (Q5 t))
   (by rw[<-Finset.sum_div];exact div_self (Q6 t)) (fun k _=>sC R _ ⟨k,rfl⟩),
   a,Q6 t,?_⟩
  have q0:Fc (1:R) (s.affineCombination R p1 w)=∑ k∈s,w k•Fc 1 (p1 k):=by rw[W8 _ _ _ hw1];ext i;refine Fin.cases (by simp[Q4,hw1]) (fun j=>by simp[Q4]) i
  rw[q0,map_sum];simp_rw[M1,hT,Qg];ext i;refine Fin.cases (by simp[Q4,a]) (fun j=>by
   simp only[Q4,Q0,Sm,Fin.cons_succ,Q9];exact Sg rfl fun k _=>by field_simp[Q6 t]) i
 refine ⟨g,n p q c hc g e,fun y hy=>?_⟩
 obtain ⟨x,hx,a,ha,heq⟩:=n q p (fun k=>(c k)⁻¹) (fun k=>inv_pos.mpr (hc k)) g.symm
  (fun k=>g.injective (by rw[g.apply_symm_apply,M1,e k,Qg,Qd (Q6 (hc k)),one_smul])) y hy
 exact ⟨x,hx,a⁻¹,inv_ne_zero ha,by have h1:=Ca g heq;rw[g.apply_symm_apply,M1] at h1;simpa[Qg,Qd ha] using Ca (a⁻¹•·) h1.symm⟩
lemma _an {d:ℕ} (P:Set (Fin d->R)):PE P P:=
 ⟨LinearEquiv.refl R _,fun x hx=>⟨x,hx,1,one_ne_zero,by simp⟩,
  fun y hy=>⟨y,hy,1,one_ne_zero,by simp⟩⟩
lemma _aq {d:ℕ} {P Q:Set (Fin d->R)} (h:PE P Q):PE Q P:=by
 rcases h with ⟨g,h1,h2⟩;refine ⟨g.symm,?_,?_⟩
 . intro y hy;obtain ⟨x,hx,a,ha,hgx⟩:=h2 y hy;refine ⟨x,hx,a⁻¹,inv_ne_zero ha,?_⟩;apply g.injective;rw[g.apply_symm_apply,M1,hgx,Qg,Qd ha,one_smul]
 . intro x hx;obtain ⟨y,hy,a,ha,hgx⟩:=h1 x hx;refine ⟨y,hy,a⁻¹,inv_ne_zero ha,?_⟩;apply g.injective;rw[g.apply_symm_apply,M1,hgx,Qg,Qd ha,one_smul]
lemma _ah {d:ℕ} {P Q R:Set (Fin d->R)} (h1:PE P Q) (h2:PE Q R):PE P R:=by
 rcases h1 with ⟨g1,h1f,h1b⟩;rcases h2 with ⟨g2,h2f,h2b⟩;refine ⟨g1.trans g2,?_,?_⟩
 . intro x hx;obtain ⟨y,hy,a1,ha1,hgy⟩:=h1f x hx;obtain ⟨z,hz,a2,ha2,hgz⟩:=h2f y hy;refine ⟨z,hz,a1*a2,Qc ha1 ha2,?_⟩;simp[hgy,M1,hgz,Qg]
 . intro z hz;obtain ⟨y,hy,a2,ha2,hgz⟩:=h2b z hz;obtain ⟨x,hx,a1,ha1,hgy⟩:=h1b y hy;refine ⟨x,hx,a1*a2,Qc ha1 ha2,?_⟩;simp[hgy,M1,hgz,Qg]
lemma _P {p q:F6->E8} (hp:VE p) (hq:VE q) (q5:PE (VH p) (VH q)):∃ (g:(E9) ≃ₗ[R] (E9)) (s0:F6 ≃ F6) (a:E6),(∀ k,a k≠0)/\∀ k,g (Fc 1 (p k))=a k•Fc 1 (q (s0 k)):=by
 rcases q5 with ⟨g,q1,q2⟩;have e:∀ x∈VH p,g (Fc 1 x) 0≠0:=by intro x hx;obtain ⟨y,_,a,ha,hgx⟩:=q1 x hx;rw[hgx];simpa using ha
 have w:∀ x1∈VH p,∀ x2∈VH p,0 < g (Fc 1 x1) 0*g (Fc 1 x2) 0:=by
  intro x1 hx1 x2 hx2;by_contra hle;push Not at hle;have h1:=e x1 hx1;have h2:=e x2 hx2;have qf:g (Fc 1 x1) 0*g (Fc 1 x2) 0 < 0:=
   W3 hle (Qc h1 h2)
  let u1:=g (Fc 1 x1) 0;let u2:=g (Fc 1 x2) 0;let t:=u1/(u1-u2);have q9:u1-u2≠0:=by intro h;have q4:u1=u2:=sub_eq_zero.mp h;change u1*u2 < 0 at qf;rw[q4] at qf;linarith [sq_nonneg u2]
  have qm:0<=t/\t<=1:=by
   rcases W4 h1 with h1n | h1p
   . have qo:0 < u2:=by nlinarith
     have qi:u1-u2 < 0:=by linarith
     exact ⟨div_nonneg_of_nonpos (Q5 h1n) (Q5 qi),
      (div_le_one_of_neg qi).mpr (by linarith)⟩
   . have qp:u2 < 0:=by nlinarith
     have qe:0 < u1-u2:=by linarith
     exact ⟨div_nonneg (Q5 h1p) (Q5 qe),
      (div_le_one qe).mpr (by linarith)⟩
  have ql:(1-t)•x1+t•x2∈VH p:=
   (Ch R (Set.range p)) hx1 hx2 (by linarith) qm.1 (by ring)
  have q7:Fc (1:R) ((1-t)•x1+t•x2) = (1-t)•Fc 1 x1+t•Fc 1 x2:=by
   ext i;refine Fin.cases ?_ ?_ i
   . simp
   . intro j;simp
  have q6:g (Fc 1 ((1-t)•x1+t•x2)) 0=0:=by rw[q7,M2,M1,M1];simp only[Q1,Q0,Sm];change (1-t)*u1+t*u2=0;dsimp[t];field_simp[q9];ring
  exact e _ ql q6
 have m:∀ k:F6,∃ j:F6,∃ a:R,a≠0 ∧ g (Fc 1 (p k))=a•Fc 1 (q j):=by
  intro k;have q8:p k∈VH p:=sC R _ ⟨k,rfl⟩;obtain ⟨y,hy,a,ha,hgk⟩:=q1 (p k) q8;have f:y∈(VH q).extremePoints R:=by
   refine ⟨hy,fun y1 hy1 y2 hy2 qa=>?_⟩
   obtain ⟨x1,hx1,a1,ha1,hg1⟩:=q2 y1 hy1;obtain ⟨x2,hx2,a2,ha2,hg2⟩:=q2 y2 hy2;rcases qa with ⟨t1,t2,ht1,ht2,qd,q3⟩;have qg:0 < a*a1:=by
    have:=w (p k) q8 x1 hx1
    simpa[hgk,hg1] using this
   have qh:0 < a*a2:=by
    have:=w (p k) q8 x2 hx2
    simpa[hgk,hg2] using this
   let l1:=a*t1/a1;let l2:=a*t2/a2;have qc:∀ {u v:R},0 < a*u->0 < v->u≠0->0 < a*v/u:=fun hu hv hne=>by
    rw[div_pos_iff];rcases W4 hne with h | h<;>[exact Oj ⟨by nlinarith,h⟩;exact Oi ⟨by nlinarith,h⟩]
   have qk:0 < l1:=qc qg ht1 ha1;have qj:0 < l2:=qc qh ht2 ha2;have q0:Fc (1:R) (p k)=l1•Fc 1 x1+l2•Fc 1 x2:=by
    apply g.injective;rw[M2,M1,M1,hgk,hg1,hg2,Qg,Qg];have h1:l1*a1=a*t1:=div_mul_cancel₀ _ ha1;have h2:l2*a2=a*t2:=div_mul_cancel₀ _ ha2;rw[h1,h2];ext i;refine Fin.cases ?_ ?_ i
    . simp;linear_combination -a*qd
    . intro r;simp only[Q0,Q1,Sm,Fin.cons_succ];have hr:=Cf q3 r;simp only[Q1,Q0,Sm] at hr;rw[<-hr];ring
   have b:l1+l2=1:=by have:=Cf q0 0;simpa using this.symm
   have n:p k∈openSegment R x1 x2:=by
    refine ⟨l1,l2,qk,qj,b,?_⟩
    ext r;have:=Cf q0 r.succ;simpa using this.symm
   have z:p k∈(VH p).extremePoints R:=by rw[<-hp.2];exact ⟨k,rfl⟩
   have c:x1=p k:=z.2 hx1 hx2 n;rw[c,hgk] at hg1;have qb:a=a1:=by have:=Cf hg1 0;simpa using this
   rw[qb] at hg1;ext r;have hr:=Cf hg1 r.succ;simp only[Q0,Sm,Fin.cons_succ] at hr;exact (mul_left_cancel₀ ha1 hr).symm
  rw[<-hq.2] at f;obtain ⟨j,rfl⟩:=f;exact ⟨j,a,ha,hgk⟩
 choose sf a ha hga using m;have qn:Function.Injective sf:=by
  intro k1 k2 q4;have h1:=hga k1;have h2:=hga k2;rw[q4] at h1;have h3:g (Fc 1 (p k1))=(a k1/a k2)•g (Fc 1 (p k2)):=by rw[h1,h2,Qg,div_mul_cancel₀ _ (ha k2)]
  rw[<-M1] at h3;have h4:=g.injective h3;have d:a k1/a k2=1:=by have:=Cf h4 0;simpa using this.symm
  rw[d,one_smul] at h4;exact hp.1 (by ext r;exact Cf h4 r.succ)
 exact ⟨g,Equiv.ofBijective sf (Finite.injective_iff_bijective.mp qn),a,ha,hga⟩
def _U (u0 u1 u2 u3 u4:R3):R:=
 (_a u0 u2 u3*_a u1 u2 u4)/(_a u0 u2 u4*_a u1 u2 u3)
lemma _O {z1 z2:R2} (hz1:z1∈_D) (hz2:z2∈_D) (n:PE (VH (L z1)) (VH (L z2))):∃ s0:F6 ≃ F6,z1.1=_U (G z2 (s0 0)) (G z2 (s0 2)) (G z2 (s0 4)) (G z2 (s0 44)) (G z2 (s0 6)):=by
 obtain ⟨g,s0,a,ha,hga⟩:=
  _P (_i hz1) (_i hz2) n
 have b:∀ r:F3,∃ lam:R3,∀ k:F6,G z1 k r*a k=∑ s,lam s*G z2 (s0 k) s:=by
  intro r;have x:∑ k:F6,G z1 k r•Fc 1 (L z1 k)=0:=by
   have h:=(_n z1 (fun k=>G z1 k r)).mpr ⟨Pi.single r 1,fun k=>by simp[Pi.single_apply]⟩
   ext i;refine Fin.cases ?_ ?_ i
   . simpa[Q4,Q0] using h.1
   . intro j;simpa[Q4,Q0] using Cf h.2 j
  have y:∑ k:F6,(G z1 k r*a k)•Fc 1 (L z2 (s0 k))=0:=by
   have:=Ca g x
   rw[map_zero,map_sum] at this;simpa[M1,hga,Qg] using this
  have f:∑ j:F6,(G z1 (s0.symm j) r*a (s0.symm j))•Fc 1 (L z2 j)=0:=by rw[<-s0.sum_comp];simpa using y
  have h0:∑ j:F6,G z1 (s0.symm j) r*a (s0.symm j)=0:=by simpa[Q4,Q0] using Cf f 0
  have h1:∑ j:F6,(G z1 (s0.symm j) r*a (s0.symm j))•L z2 j=0:=by ext m;simpa[Q4,Q0] using Cf f m.succ
  obtain ⟨lam,c⟩:=(_n z2 _).mp ⟨h0,h1⟩;exact ⟨lam,fun k=>by simpa using c (s0 k)⟩
 choose mr hmr using b;let M:M3:=Matrix.of mr;have q:∀ k:F6,a k•G z1 k=M.mulVec (G z2 (s0 k)):=by intro k;ext r;simp only[Q0,Sm,M,Matrix.mulVec,dotProduct,of_apply];rw[mul_comm,hmr r k]
 have e:_a (G z1 0) (G z1 2) (G z1 4)=1:=by simp[_a,G,V]
 have w:M.det≠0:=by have h:=_X M (G z2 (s0 0)) (G z2 (s0 2)) (G z2 (s0 4));rw[<-q 0,<-q 2,<-q 4,_B,_v,_l,e,mul_one] at h;have q1:a 0*(a 2*a 4)≠0:=Qc (ha 0) (Qc (ha 2) (ha 4));intro hd;rw[hd,Zm] at h;exact q1 h
 refine ⟨s0,?_⟩
 have d:_U (G z1 0) (G z1 2) (G z1 4) (G z1 44) (G z1 6)=z1.1:=by
  have q6:_a (G z1 0) (G z1 4) (G z1 44)=-z1.1:=by simp[_a,G,V]
  have q0:_a (G z1 2) (G z1 4) (G z1 6)=1:=by simp[_a,G,V]
  have q2:_a (G z1 0) (G z1 4) (G z1 6)=-1:=by simp[_a,G,V]
  have q5:_a (G z1 2) (G z1 4) (G z1 44)=1:=by simp[_a,G,V]
  simp[_U,q6,q0,q2,q5]
 rw[<-d];have t:∀ i j k:F6,_a (G z1 i) (G z1 j) (G z1 k) = (M.det/(a i*a j*a k))*_a (G z2 (s0 i)) (G z2 (s0 j)) (G z2 (s0 k)):=by intro i j k;have h:=_X M (G z2 (s0 i)) (G z2 (s0 j)) (G z2 (s0 k));rw[<-q i,<-q j,<-q k,_B,_v,_l] at h;have z:a i*a j*a k≠0:=Qc (Qc (ha i) (ha j)) (ha k);rw[div_mul_eq_mul_div,eq_div_iff z];linear_combination h
 dsimp[_U];rw[t 0 4 44,t 2 4 6,t 0 4 6,t 2 4 44];have p:_a (G z2 (s0 0)) (G z2 (s0 4)) (G z2 (s0 6))≠0:=by
  intro h0;have:=t 0 4 6;rw[h0,Mz] at this;have:_a (G z1 0) (G z1 4) (G z1 6)=-1:=by simp[_a,G,V]
  linarith
 have v:_a (G z2 (s0 2)) (G z2 (s0 4)) (G z2 (s0 44))≠0:=by
  intro h0;have:=t 2 4 44;rw[h0,Mz] at this;have:_a (G z1 2) (G z1 4) (G z1 44)=1:=by simp[_a,G,V]
  linarith
 have q3:=ha 0;have q8:=ha 2;have q7:=ha 4;have q4:=ha 6;have u:=ha 44;field_simp[w,q3,q8,q7,q4,u,p,v]
theorem _az:∃ (d n:ℕ) (p:Fin (n+1)->Fin d->R),VE p ∧ (let R:=Quot (fun q r:↥(realizations p)=>
 PE (VH q.val) (VH r.val))
 CompactSpace R/\¬ DiscreteTopology R):=by
 refine ⟨58,61,L z0,_i _g,?_⟩
 let rel:↥(realizations (L z0))->↥(realizations (L z0))->Prop:=
  fun q r=>PE (VH q.val) (VH r.val)
 let R:=Quot rel
 let Φ:↥_D->R:=fun z=>Quot.mk rel ⟨L z.val,_a0 z.prop⟩
 have hΦ_cont:Continuous Φ:=
  continuous_quot_mk.comp ((_au.comp continuous_subtype_val).subtype_mk _)
 have hΦ_surj:Function.Surjective Φ:=by
  intro r
  refine Quot.inductionOn r fun q=>?_
  obtain ⟨s0,g_q,e,f⟩:=_V q.prop
  obtain ⟨z,hz,A,c,hc,hEq⟩:=_ay f
  have v:PE (VH (L z)) (VH (q.val ∘ s0)):=
   _J (_n z) e A c hc hEq
  have u:VH (q.val ∘ s0)=VH q.val:=by dsimp[VH,vertexHull];congr 1;ext x;simp[s0.surjective.range_comp]
  rw[u] at v
  exact ⟨⟨z,hz⟩,Quot.sound v⟩
 have k:CompactSpace R:=by
  have:CompactSpace ↥_D:=isCompact_iff_compactSpace.mp _al
  rw[<-isCompact_univ_iff,<-Set.range_eq_univ.mpr hΦ_surj,<-Set.image_univ]
  exact isCompact_univ.image hΦ_cont
 refine ⟨k,fun m=>?_⟩
 have:CompactSpace R:=k
 have:DiscreteTopology R:=m
 have:Finite R:=Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
 have w:∀ q1 q2:↥(realizations (L z0)),Quot.mk rel q1=Quot.mk rel q2->rel q1 q2:=by
  intro q1 q2 heq
  have q0:=Quot.eq.mp heq
  clear heq
  induction q0 with
  | rel a b h=>exact h
  | refl a=>exact _an _
  | symm a b _ ih=>exact _aq ih
  | trans a b c _ _ ih1 ih2=>exact _ah ih1 ih2
 choose rep q4 using hΦ_surj
 have q5:Prod.fst '' _D ⊆
  ⋃ r:R,Set.range (fun t:Fin 5->F6=>
   _U (G (rep r).val (t 0)) (G (rep r).val (t 1)) (G (rep r).val (t 2))
    (G (rep r).val (t 3)) (G (rep r).val (t 4))):=by
  rintro _ ⟨z,hz,rfl⟩
  let r:R:=Φ ⟨z,hz⟩
  have y:Φ ⟨z,hz⟩=Φ (rep r):=(q4 r).symm
  have g:PE (VH (L z)) (VH (L (rep r).val)):=
   w _ _ y
  obtain ⟨s0,hcr⟩:=_O hz (rep r).prop g
  refine Set.mem_iUnion.mpr ⟨r,![s0 0,s0 2,s0 4,s0 44,s0 6],?_⟩
  simpa[Cz,Co,Matrix.cons_val] using hcr.symm
 have q3:(Prod.fst '' _D).Finite:=
  (Set.finite_iUnion fun _=>Set.finite_range _).subset q5
 exact _a6 q3
end
end OMA.P_mo_482644

theorem OMA.solution : type_of% @OMA.S_mo_482644.main := OMA.P_mo_482644._az
