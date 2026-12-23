/- Disproof of `itp-broadcast-channel` (non-tightness of Marton's inner bound).
   Formalizes Huang-Liu-Liu (arXiv:2608.19869) + Anantharam-Gohari-Nair (2019)
   cardinality reduction + kernel-verified rational witness & simplex B&B certificate. -/

import OMAStatements.S_itp_broadcast_channel
import Mathlib
private abbrev E:=ℝ
private abbrev _T:=Fintype
private abbrev P0:=PLift
private abbrev _a:=@Finset.sum_congr
private abbrev _b:=@Fintype.sum_prod_type
private abbrev _c:=@Fintype.sum_equiv
private abbrev _d:=@Finset.sum_nonneg
private abbrev _e:=@Finset.sum_le_sum
private abbrev _f:=@Finset.sum_eq_zero
private abbrev _g:=@Finset.sum_add_distrib
private abbrev _h:=@Finset.sum_sub_distrib
private abbrev _i:=@Finset.sum_mul
private abbrev _j:=@Finset.mul_sum
private abbrev _k:=@Finset.sum_comm
private abbrev _l:=@Finset.sum_div
private abbrev _m:=@mul_le_mul_of_nonneg_left
private abbrev _n:=@mul_le_mul_of_nonneg_right
private abbrev _o:=@div_le_div_of_nonneg_right
private abbrev _p:=@mul_nonneg
private abbrev _q:=@div_nonneg
private abbrev _r:=@le_of_lt
private abbrev _s:=@ne_of_gt
private abbrev _t:=@Prod.mk.injEq
private abbrev _u:=@congrArg
private abbrev _v:=@Prod.ext
private abbrev _w:=@Nat.cast_sum
private abbrev _x:=@Nat.cast_mul
private abbrev _y:=@Real.log_mul
private abbrev _z:=@Real.log_div
private abbrev _A:=@Fin.sum_univ_three
private abbrev _B:=@Fin.sum_univ_four
private abbrev _D:=@Finset.single_le_sum
private abbrev _E:=@Finset.sum_const_zero
private abbrev _G:=@Nat.cast_nonneg
private abbrev _H:=@Nat.zero_le
private abbrev _I:=@Nat.mod_lt
private abbrev _J:=@Equiv.prodComm
private abbrev _K:=@Equiv.prodCongr
private abbrev _O:=@Equiv.refl
private abbrev _P:=@lt_of_lt_of_le
private abbrev _Q:=@lt_of_le_of_ne
private abbrev _S:=@Finset.mem_univ
private abbrev _U:=@mul_pos
private abbrev _V:=@mul_one
private abbrev _W:=@mul_assoc
private abbrev _X:=@if_pos
private abbrev _Y:=@if_neg
private abbrev _0:=@div_pos
private abbrev _1:=@add_nonneg
private abbrev _2:=@Ne.symm
private abbrev _3:=@Nat.mul_le_mul_left
private abbrev _4:=@Fintype.card_fin
private abbrev _5:=@Nat.mod_eq_of_lt
private abbrev _7:=@Real.log_le_sub_one_of_pos
private abbrev _8:=@Finset.sum_eq_zero_iff_of_nonneg
private abbrev _9:=@nonneg_of_mul_nonneg_right
private abbrev A0:=@add_div
private abbrev A1:=@sub_div
private abbrev A2:=@mul_div_assoc
private abbrev A3:=@div_mul_eq_mul_div
private abbrev A4:=@mul_comm
private abbrev A5:=@add_comm
private abbrev A6:=@add_assoc
private abbrev A7:=@mul_add
private abbrev A8:=@add_mul
private abbrev A9:=@mul_sub
private abbrev B0:=@sub_mul
private abbrev B1:=@one_mul
private abbrev B2:=@zero_mul
private abbrev B3:=@mul_zero
private abbrev B4:=@add_zero
private abbrev B5:=@zero_add
private abbrev B6:=@le_trans
private abbrev B7:=@lt_trans
private abbrev B8:=@le_antisymm
private abbrev B9:=@div_le_iff₀
private abbrev C0:=@le_div_iff₀
private abbrev C1:=@mul_div_cancel₀
private abbrev C2:=@div_mul_cancel₀
private abbrev C3:=@Nat.cast_pos
private abbrev C4:=@Int.natCast_pos
private abbrev C5:=@HasDerivAt
private abbrev C6:=@hasDerivAt_id
private abbrev C7:=@DecidableEq
private abbrev C8:=@Matrix.cons_val_zero
private abbrev C9:=@Matrix.cons_val_one
private abbrev D0:=@finProdFinEquiv
private abbrev D1:=@hasDerivAt_const
private abbrev D3:=@interior_subset
private abbrev D4:=@abs_nonneg
private abbrev D6:=@eq_or_lt_of_le
private abbrev D7:=@continuous_const
private abbrev D8:=@div_self
private abbrev D9:=@sub_sub_cancel
private abbrev E0:=@Fintype.sum_option
private abbrev E1:=@sub_nonneg
private abbrev E2:=@abs_of_pos
private abbrev E4:=@le_refl
private abbrev E5:=@pow_succ
private abbrev E6:=@Finset.card_univ
private abbrev E7:=@congr_fun
private abbrev E8:=@sq_nonneg
private abbrev E9:=@Equiv.prodProdProdComm
private abbrev F8:=@Finset.sum_singleton
private abbrev F9:=@Finset.univ_unique
private abbrev G0:=@Nat.cast_ne_zero
private abbrev G1:=@Int.toNat_of_nonneg
private abbrev G4:=@Fin.default_eq_zero
private abbrev G5:=@Finset.mem_filter
private abbrev G6:=@mul_le_mul_of_nonpos_right
private abbrev G7:=@decide_eq_true_eq
private abbrev G8:=@Finset.sum_ite_eq'
private abbrev G9:=@Finset.sum_pos
open Finset Fintype
open Real (log negMulLog exp log_pos log_nonneg log_nonpos log_neg log_one log_zero log_inv log_pow log_le_log log_lt_log exp_pos exp_log log_exp)
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel Filter Topology
namespace N0
noncomputable def yw {i d e:ℕ} (W:Fin i->Fin d×Fin e->E):Fin (i*i)->Fin (d*d)×Fin (e*e)->E:=fun x y=>
   let j:=D0.symm x;let g:=D0.symm y.1;let h:=D0.symm y.2
   W j.1 (g.1,h.1)*W j.2 (g.2,h.2)
lemma tA {j d g:ℕ} {W:Fin j->Fin d×Fin g->E} (i:IsBC W):IsBC (yw W):=by
 constructor
 . intro x y;exact _p (i.1 _ _) (i.1 _ _)
 . intro x
   let e:(Fin (d*d)×Fin (g*g)) ≃
       ((Fin d×Fin g)×(Fin d×Fin g)):=(_K D0.symm D0.symm).trans
       (E9 (Fin d) (Fin d) (Fin g) (Fin g))
   have h:∑y:Fin (d*d)×Fin (g*g),yw W x y=∑p:(Fin d×Fin g)×(Fin d×Fin g),W (D0.symm x).1 p.1*W (D0.symm x).2 p.2:=by refine _c e _ _ fun y=>?_;rfl
   rw[h,_b];simp_rw[<-_j,i.2,_V,i.2]
lemma vQ {h d m n:ℕ} (b1:0 < m) (b4:0 < n) (h1:m<=h) (h2:n<=d) (o:Fin h->Fin d->E) (ε:E) (b5:((1:E)/((h*d:ℕ):E))*∑m₁:Fin h,∑m₂:Fin d,o m₁ m₂<=ε):∃ (a:Fin h) (b:Fin d),((1:E)/((m*n:ℕ):E)) *∑i:Fin m,∑j:Fin n,o ⟨(i.1+a.1) % h,_I _ (_P b1 h1)⟩ ⟨(j.1+b.1) % d,_I _ (_P b4 h2)⟩<=ε:=by
 have u:0 < h:=_P b1 h1;have v:0 < d:=_P b4 h2;have z:(0:E) < ((h*d:ℕ):E):=(by positivity);have q:(0:E) < ((m*n:ℕ):E):=by positivity
 let f:Fin h×Fin d->E:=fun ab=>∑i:Fin m,∑j:Fin n,o ⟨(i.1+ab.1.1) % h,_I _ u⟩
         ⟨(j.1+ab.2.1) % d,_I _ v⟩
 have a1:∀{M:ℕ} (hM:0 < M) (k:ℕ) (g:Fin M->E),∑a:Fin M,g ⟨(k+a.1) % M,_I _ hM⟩=∑x:Fin M,g x:=by
   intro M hM k g
   let e:Fin M ≃ Fin M:=
     { toFun := fun a => ⟨(k + a.1) % M, _I _ hM⟩
       invFun:=fun x=>⟨(x.1+(M-k % M)) % M,_I _ hM⟩
       left_inv:=fun a=>by
         apply Fin.ext;dsimp;have hk:k % M < M:=_I k hM;have ha:a.1 < M:=a.2
         have h1:(k+a.1) % M=(k % M+a.1) % M:=by rw[Nat.add_mod,_5 ha]
         rw[h1]
         by_cases a2:k % M+a.1 < M
         . rw[_5 a2]
           have:k % M+a.1+(M-k % M)=M+a.1:=by omega
           rw[this,Nat.add_mod_left,_5 ha]
         . have b2:M<=k % M+a.1:=(by omega);have a3:k % M+a.1-M < M:=by omega
           have r:(k % M+a.1) % M=k % M+a.1-M:=by rw[Nat.mod_eq_sub_mod b2,_5 a3]
           rw[r]
           have:k % M+a.1-M+(M-k % M)=a.1:=by omega
           rw[this,_5 ha]
       right_inv:=fun x=>by
         apply Fin.ext;dsimp;have hk:k % M < M:=_I k hM;have hx:x.1 < M:=x.2
         have h1:(k+(x.1+(M-k % M)) % M) % M=(k % M+(x.1+(M-k % M)) % M) % M:=by rw[Nat.add_mod,Nat.mod_mod,<-Nat.add_mod]
         rw[h1]
         by_cases a2:x.1+(M-k % M) < M
         . rw[_5 a2]
           have:k % M+(x.1+(M-k % M))=M+x.1:=by omega
           rw[this,Nat.add_mod_left,_5 hx]
         . have b2:M<=x.1+(M-k % M):=(by omega);have a3:x.1+(M-k % M)-M < M:=by omega
           have r:(x.1+(M-k % M)) % M=x.1+(M-k % M)-M:=by rw[Nat.mod_eq_sub_mod b2,_5 a3]
           rw[r]
           have:k % M+(x.1+(M-k % M)-M)=x.1:=by omega
           rw[this,_5 hx] }
   exact _c e _ _ fun _=>rfl
 have b8:∑ab:Fin h×Fin d,f ab=((m*n:ℕ):E)*∑m₁:Fin h,∑m₂:Fin d,o m₁ m₂:=by
   dsimp only[f];rw[_b]
   have b3:∑a:Fin h,∑b:Fin d,∑i:Fin m,∑j:Fin n,o ⟨(i.1+a.1) % h,_I _ u⟩
           ⟨(j.1+b.1) % d,_I _ v⟩=∑i:Fin m,∑j:Fin n,∑a:Fin h,∑b:Fin d,o ⟨(i.1+a.1) % h,_I _ u⟩
           ⟨(j.1+b.1) % d,_I _ v⟩:=by
     calc ∑a:Fin h,∑b:Fin d,∑i:Fin m,∑j:Fin n,
             o ⟨(i.1+a.1) % h,_I _ u⟩
                 ⟨(j.1+b.1) % d,_I _ v⟩
         =∑a:Fin h,∑i:Fin m,∑b:Fin d,∑j:Fin n,o ⟨(i.1+a.1) % h,_I _ u⟩
                 ⟨(j.1+b.1) % d,_I _ v⟩:=by
             refine _a rfl fun a _=>_k
       _=∑i:Fin m,∑a:Fin h,∑b:Fin d,∑j:Fin n,o ⟨(i.1+a.1) % h,_I _ u⟩
                 ⟨(j.1+b.1) % d,_I _ v⟩:=_k
       _=∑i:Fin m,∑a:Fin h,∑j:Fin n,∑b:Fin d,o ⟨(i.1+a.1) % h,_I _ u⟩
                 ⟨(j.1+b.1) % d,_I _ v⟩:=by
             refine _a rfl fun i _=>_a rfl fun a _=>_k
       _=∑i:Fin m,∑j:Fin n,∑a:Fin h,∑b:Fin d,o ⟨(i.1+a.1) % h,_I _ u⟩
                 ⟨(j.1+b.1) % d,_I _ v⟩:=by
             refine _a rfl fun i _=>_k
   rw[b3]
   have r:∀(i:Fin m) (j:Fin n),∑a:Fin h,∑b:Fin d,o ⟨(i.1+a.1) % h,_I _ u⟩
             ⟨(j.1+b.1) % d,_I _ v⟩=∑x:Fin h,∑y:Fin d,o x y:=by
     intro i j;simp_rw[a1 v j.1];exact a1 u i.1 (fun x=>∑y:Fin d,o x y)
   simp_rw[r,sum_const,E6,_4,nsmul_eq_mul];push_cast;ring
 have b0:∑ab:Fin h×Fin d,f ab<=((h*d:ℕ):E)*(((m*n:ℕ):E)*ε):=by
   rw[b8]
   have b1:∑m₁:Fin h,∑m₂:Fin d,o m₁ m₂<=((h*d:ℕ):E)*ε:=by
     have:=_m b5 z.le
     rwa [<-_W,mul_one_div_cancel z.ne',B1]at this
   have:=_m b1 q.le
   linarith
 by_contra hall
 push Not at hall
 have c0:∀ab:Fin h×Fin d,((m*n:ℕ):E)*ε < f ab:=by
   intro ab;have a2:=hall ab.1 ab.2
   have:=mul_lt_mul_of_pos_left a2 q
   rwa [<-_W,mul_one_div_cancel q.ne',B1]at this
 have c1:(Finset.univ:Finset (Fin h×Fin d)).Nonempty:=⟨(⟨0,u⟩,⟨0,v⟩),_S _⟩
 have a0:∑_ab:Fin h×Fin d,((m*n:ℕ):E)*ε <
     ∑ab:Fin h×Fin d,f ab:=Finset.sum_lt_sum_of_nonempty c1 (fun ab _=>c0 ab)
 rw[sum_const,E6,card_prod,_4,_4,nsmul_eq_mul]at a0;push_cast at b0 a0;linarith
lemma uA {M M':ℕ} (i:0 < M') (j:M'<=M) (a:Fin M):Function.Injective (fun m:Fin M'=> (⟨(m.1+a.1) % M,_I _ (_P i j)⟩:Fin M)):=by
 intro m₁ m₂ h;have d:(m₁.1+a.1) % M=(m₂.1+a.1) % M:=_u Fin.val h;have n:0 < M:=_P i j;ext
 by_cases h1:m₁.1+a.1 < M <;> by_cases h2:m₂.1+a.1 < M
 . rw[_5 h1,_5 h2]at d;omega
 . have g:m₂.1+a.1-M < M:=by omega
   rw[_5 h1,Nat.mod_eq_sub_mod (by omega),_5 g]at d
   omega
 . have e:m₁.1+a.1-M < M:=by omega
   rw[Nat.mod_eq_sub_mod (by omega),_5 e,_5 h2]at d
   omega
 . have e:m₁.1+a.1-M < M:=(by omega);have g:m₂.1+a.1-M < M:=by omega
   rw[Nat.mod_eq_sub_mod (by omega),_5 e,Nat.mod_eq_sub_mod (by omega),_5 g]at d
   omega
lemma q6 {kX g j:ℕ} {W:Fin kX->Fin g×Fin j->E} (hW:IsBC W) (b8:Fin kX) {k n:ℕ} (k2:2*k<=n) {b2 b3 v z:ℕ} (h3:0 < v) (h4:0 < z) (h1:v<=b2) (h2:z<=b3) (c3:Fin b2->Fin b3->Fin k->Fin (kX*kX)) (a3:(Fin k->Fin (g*g))->Fin b2) (b0:(Fin k->Fin (j*j))->Fin b3) (ε:E) (i1:((1:E)/((b2*b3:ℕ):E)) *∑m₁:Fin b2,∑m₂:Fin b3,∑y:Fin k->Fin (g*g)×Fin (j*j),(if a3 (fun i=>(y i).1)≠m₁\/b0 (fun i=>(y i).2)≠m₂ then ∏ i:Fin k,yw W (c3 m₁ m₂ i) (y i) else 0)<=ε):∃ (b1:Fin v->Fin z->Fin n->Fin kX) (a0:(Fin n->Fin g)->Fin v) (a1:(Fin n->Fin j)->Fin z),((1:E)/((v*z:ℕ):E)) *∑d:Fin v,∑e:Fin z,∑y:Fin n->Fin g×Fin j,(if a0 (fun i=>(y i).1)≠d\/a1 (fun i=>(y i).2)≠e then ∏ i:Fin n,W (b1 d e i) (y i) else 0)<=ε:=by
 classical
 let d0:Fin b2->Fin b3->E:=fun m₁ m₂=>∑y:Fin k->Fin (g*g)×Fin (j*j),
     if a3 (fun i=>(y i).1)≠m₁\/b0 (fun i=>(y i).2)≠m₂
     then ∏ i:Fin k,yw W (c3 m₁ m₂ i) (y i) else 0
 obtain ⟨a,b,hab⟩:=vQ h3 h4 h1 h2 d0 ε i1;have j2:0 < b2:=_P h3 h1;have k0:0 < b3:=_P h4 h2;let o:Fin v->Fin b2:=fun m=>⟨(m.1+a.1) % b2,_I _ j2⟩;let u:Fin z->Fin b3:=fun m=>⟨(m.1+b.1) % b3,_I _ k0⟩;have d2:Function.Injective o:=uA h3 h1 a;have d3:Function.Injective u:=uA h4 h2 b
 let b4:Fin b2->Fin v:=fun m=>
   if h:∃ m':Fin v,o m'=m then h.choose else ⟨0,h3⟩
 let b5:Fin b3->Fin z:=fun m=>
   if h:∃ m':Fin z,u m'=m then h.choose else ⟨0,h4⟩
 have d5:∀m':Fin v,b4 (o m')=m':=by intro m';have d1:∃ x:Fin v,o x=o m':=⟨m',rfl⟩;simp only[b4,dif_pos d1];exact d2 d1.choose_spec
 have d7:∀m':Fin z,b5 (u m')=m':=by intro m';have d1:∃ x:Fin z,u x=u m':=⟨m',rfl⟩;simp only[b5,dif_pos d1];exact d3 d1.choose_spec
 let b1:Fin v->Fin z->Fin n->Fin kX:=fun d e i=>
   if h:i.1 < 2*k then
     let q:Fin k:=⟨i.1/2,by omega⟩
     let xp:=D0.symm (c3 (o d) (u e) q)
     if i.1 % 2=0 then xp.1 else xp.2
   else b8
 let h5:(Fin n->Fin g)->(Fin k->Fin (g*g)):=fun y₁ q=>D0 (y₁ ⟨2*q.1,by omega⟩,y₁ ⟨2*q.1+1,by omega⟩)
 let h7:(Fin n->Fin j)->(Fin k->Fin (j*j)):=fun y₂ q=>D0 (y₂ ⟨2*q.1,by omega⟩,y₂ ⟨2*q.1+1,by omega⟩)
 let a0:(Fin n->Fin g)->Fin v:=fun y₁=>b4 (a3 (h5 y₁));let a1:(Fin n->Fin j)->Fin z:=fun y₂=>b5 (b0 (h7 y₂));refine⟨b1,a0,a1,?_⟩
 have h9:∀(d:Fin v) (e:Fin z),∑y:Fin n->Fin g×Fin j,(if a0 (fun i=>(y i).1)≠d\/a1 (fun i=>(y i).2)≠e
        then ∏ i:Fin n,W (b1 d e i) (y i) else 0)<=d0 (o d) (u e):=by
   intro d e
   let c0:(Fin k×Fin 2) ⊕ Fin (n-2*k) ≃ Fin n:=
     { toFun := fun s => match s with
         | Sum.inl (q,r)=>⟨2*q.1+r.1,by omega⟩
         | Sum.inr t=>⟨2*k+t.1,by omega⟩
       invFun:=fun i=>
         if h:i.1 < 2*k then
           Sum.inl (⟨i.1/2,by omega⟩,⟨i.1 % 2,_I _ (by omega)⟩)
         else
           Sum.inr ⟨i.1-2*k,by omega⟩
       left_inv:=fun s=>by
         cases s with
         | inl qr=>
           rcases qr with ⟨q,r⟩;have k1:2*q.1+r.1 < 2*k:=by omega
           simp only[dif_pos k1,Sum.inl.injEq,_t]
           exact⟨Fin.ext (by dsimp;omega),Fin.ext (by dsimp;omega)⟩
         | inr t=>
           have c2:¬ (2*k+t.1 < 2*k):=(by omega);simp only[dif_neg c2,Sum.inr.injEq]
           exact Fin.ext (by dsimp;omega)
       right_inv:=fun i=>by
         by_cases h:i.1 < 2*k
         . simp only[dif_pos h]
           exact Fin.ext (by dsimp;omega)
         . simp only[dif_neg h]
           exact Fin.ext (by dsimp;omega) }
   let a2:(Fin n->Fin g×Fin j) ≃
       ((Fin k->Fin (g*g)×Fin (j*j))×(Fin (n-2*k)->Fin g×Fin j)):=
     { toFun := fun y =>
         (fun q=>(D0 ((y ⟨2*q.1,by omega⟩).1,(y ⟨2*q.1+1,by omega⟩).1),D0 ((y ⟨2*q.1,by omega⟩).2,(y ⟨2*q.1+1,by omega⟩).2)),fun t=>y ⟨2*k+t.1,by omega⟩)
       invFun:=fun yp i=>
         if h:i.1 < 2*k then
           let q:Fin k:=⟨i.1/2,by omega⟩
           let j0:=D0.symm (yp.1 q).1;let j1:=D0.symm (yp.1 q).2
           if i.1 % 2=0 then (j0.1,j1.1) else (j0.2,j1.2)
         else yp.2 ⟨i.1-2*k,by omega⟩
       left_inv:=fun y=>by
         funext i
         by_cases h:i.1 < 2*k
         . simp only[dif_pos h]
           by_cases hmod:i.1 % 2=0
           . simp only[hmod,↓reduceIte,Equiv.symm_apply_apply]
             have hi:(⟨2*(i.1/2),by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
             rw[hi]
           . simp only[hmod,↓reduceIte,Equiv.symm_apply_apply]
             have hi:(⟨2*(i.1/2)+1,by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
             rw[hi]
         . simp only[dif_neg h]
           have hi:(⟨2*k+(i.1-2*k),by omega⟩:Fin n)=i:=Fin.ext (by dsimp;omega)
           rw[hi]
       right_inv:=fun yp=>by
         ext q
         . have h0:2*q.1 < 2*k:=(by omega);have h1:2*q.1+1 < 2*k:=(by omega);have d9:(2*q.1) % 2=0:=(by omega);have e0:(2*q.1+1) % 2≠0:=by omega
           have e1:(⟨(2*q.1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
           have e2:(⟨(2*q.1+1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
           simp only[dif_pos h0,dif_pos h1,d9,e0,↓reduceIte,e1,e2,Prod.mk.eta,Equiv.apply_symm_apply]
         . have h0:2*q.1 < 2*k:=(by omega);have h1:2*q.1+1 < 2*k:=(by omega);have d9:(2*q.1) % 2=0:=(by omega);have e0:(2*q.1+1) % 2≠0:=by omega
           have e1:(⟨(2*q.1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
           have e2:(⟨(2*q.1+1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
           simp only[dif_pos h0,dif_pos h1,d9,e0,↓reduceIte,e1,e2,Prod.mk.eta,Equiv.apply_symm_apply]
         . have c2:¬ (2*k+q.1 < 2*k):=(by omega);simp only[dif_neg c2]
           have ht:(⟨2*k+q.1-2*k,by omega⟩:Fin (n-2*k))=q:=Fin.ext (by dsimp;omega)
           rw[ht]
         . have c2:¬ (2*k+q.1 < 2*k):=(by omega);simp only[dif_neg c2]
           have ht:(⟨2*k+q.1-2*k,by omega⟩:Fin (n-2*k))=q:=Fin.ext (by dsimp;omega)
           rw[ht] }
   have c4:∀y:Fin n->Fin g×Fin j,(∏ i:Fin n,W (b1 d e i) (y i))=(∏ q:Fin k,yw W (c3 (o d) (u e) q) ((a2 y).1 q)) *(∏ t:Fin (n-2*k),W b8 ((a2 y).2 t)):=by
     intro y
     rw[<-Fintype.prod_equiv c0 (fun s=>W (b1 d e (c0 s)) (y (c0 s)))
       (fun i=>W (b1 d e i) (y i)) (fun _=>rfl)]
     rw[Fintype.prod_sum_type,Fintype.prod_prod_type];congr 1
     . refine Finset.prod_congr rfl fun q _=>?_;rw[Fin.prod_univ_two];have h0:2*q.1 < 2*k:=by omega
       have h1:2*q.1+1 < 2*k:=(by omega);have d9:(2*q.1) % 2=0:=(by omega);have e0:(2*q.1+1) % 2≠0:=by omega
       have e1:(⟨(2*q.1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
       have e2:(⟨(2*q.1+1)/2,by omega⟩:Fin k)=q:=Fin.ext (by dsimp;omega)
       simp only[c0,Equiv.coe_fn_mk,b1,yw,a2,Fin.val_zero,Fin.val_one,Nat.add_zero,dif_pos h0,dif_pos h1,d9,e0,↓reduceIte,e1,e2,Equiv.symm_apply_apply]
     . refine Finset.prod_congr rfl fun t _=>?_;have c2:¬ (2*k+t.1 < 2*k):=by omega
       simp only[c0,Equiv.coe_fn_mk,b1,a2,dif_neg c2]
   have c1:∀y:Fin n->Fin g×Fin j,(a0 (fun i=>(y i).1)≠d\/a1 (fun i=>(y i).2)≠e)->(a3 (fun q=>((a2 y).1 q).1)≠o d\/b0 (fun q=>((a2 y).1 q).2)≠u e):=by
     intro y h
     rcases h with h1n | h2n
     . left;intro heq;apply h1n;change b4 (a3 (fun q=>((a2 y).1 q).1))=d;rw[heq,d5]
     . right;intro heq;apply h2n;change b5 (b0 (fun q=>((a2 y).1 q).2))=e;rw[heq,d7]
   calc ∑y:Fin n->Fin g×Fin j,
         (if a0 (fun i=>(y i).1)≠d\/a1 (fun i=>(y i).2)≠e
          then ∏ i:Fin n,W (b1 d e i) (y i) else 0)
       <=∑y:Fin n->Fin g×Fin j,(if a3 (fun q=>((a2 y).1 q).1)≠o d\/b0 (fun q=>((a2 y).1 q).2)≠u e
          then (∏ q:Fin k,yw W (c3 (o d) (u e) q) ((a2 y).1 q)) *(∏ t:Fin (n-2*k),W b8 ((a2 y).2 t)) else 0):=by
         refine _e fun y _=>?_;rw[c4 y];split_ifs with ha hb
         . exact le_rfl
         . exact absurd (c1 y ha) hb
         . exact _p (Finset.prod_nonneg fun q _=>(tA hW).1 _ _)
             (Finset.prod_nonneg fun t _=>hW.1 _ _)
         . exact le_rfl
     _=∑yp:(Fin k->Fin (g*g)×Fin (j*j))×
             (Fin (n-2*k)->Fin g×Fin j),(if a3 (fun q=>(yp.1 q).1)≠o d\/b0 (fun q=>(yp.1 q).2)≠u e
          then (∏ q:Fin k,yw W (c3 (o d) (u e) q) (yp.1 q)) *(∏ t:Fin (n-2*k),W b8 (yp.2 t)) else 0):=_c a2 _ _ fun _=>rfl
     _=d0 (o d) (u e):=by
         rw[_b];dsimp only[d0];refine _a rfl fun y1 _=>?_;split_ifs with h
         . rw[<-_j]
           have i2:∑y2:Fin (n-2*k)->Fin g×Fin j,∏ t:Fin (n-2*k),W b8 (y2 t)=1:=by rw[<-Fintype.prod_sum (fun (_:Fin (n-2*k)) y=>W b8 y)];simp[hW.2 b8]
           rw[i2,_V]
         . simp
 have e3:∑d:Fin v,∑e:Fin z,∑y:Fin n->Fin g×Fin j,(if a0 (fun i=>(y i).1)≠d\/a1 (fun i=>(y i).2)≠e
        then ∏ i:Fin n,W (b1 d e i) (y i) else 0)<=∑d:Fin v,∑e:Fin z,d0 (o d) (u e):=_e fun d _=>_e fun e _=>h9 d e
 have h8:(0:E)<=(1:E)/((v*z:ℕ):E):=(by positivity);exact (_m e3 h8).trans hab
lemma wS {kX a0 a1:ℕ} {W:Fin kX->Fin a0×Fin a1->E} (hW:IsBC W) (b2:Fin kX) {d e g h:E} (a2:IsBCAchievable (yw W) d e) (r:0<=g) (u:0<=h) (b4:g=0\/g < d/2) (b5:h=0\/h < e/2):IsBCAchievable W g h:=by
 refine⟨r,u,fun ε hε=>?_⟩;obtain ⟨hR1_nn,hR2_nn,hcode⟩:=a2;obtain ⟨N₀,hN₀⟩:=hcode ε hε
 have v:∃ N₁:ℕ,∀n≥N₁,(n:E)*g<=((n/2:ℕ):E)*d:=by
   rcases b4 with rfl | hlt
   . refine⟨0,fun n _=>?_⟩;simp[_p (_G _) hR1_nn]
   . have i:0 < d-2*g:=(by linarith);obtain ⟨K,hK⟩:=exists_nat_gt (d/(d-2*g))
     refine⟨2*K+2,fun n hn=>?_⟩
     have o:((n:E)-1)/2<=((n/2:ℕ):E):=by
       have q:n<=2*(n/2)+1:=by omega
       have:(n:E)<=2*((n/2:ℕ):E)+1:=by exact_mod_cast q
       linarith
     have j:(d/(d-2*g)) < (n:E):=by
       have:(K:E) < (n:E):=by exact_mod_cast (show K < n by omega)
       linarith
     have b1:d < (n:E)*(d-2*g):=by
       have:=mul_lt_mul_of_pos_right j i
       rwa [C2 _ i.ne']at this
     have m:(n:E)*g<=((n:E)-1)/2*d:=(by linarith);exact m.trans (_n o hR1_nn)
 have y:∃ N₂:ℕ,∀n≥N₂,(n:E)*h<=((n/2:ℕ):E)*e:=by
   rcases b5 with rfl | hlt
   . refine⟨0,fun n _=>?_⟩;simp[_p (_G _) hR2_nn]
   . have i:0 < e-2*h:=(by linarith);obtain ⟨K,hK⟩:=exists_nat_gt (e/(e-2*h))
     refine⟨2*K+2,fun n hn=>?_⟩
     have o:((n:E)-1)/2<=((n/2:ℕ):E):=by
       have q:n<=2*(n/2)+1:=by omega
       have:(n:E)<=2*((n/2:ℕ):E)+1:=by exact_mod_cast q
       linarith
     have j:(e/(e-2*h)) < (n:E):=by
       have:(K:E) < (n:E):=by exact_mod_cast (show K < n by omega)
       linarith
     have b1:e < (n:E)*(e-2*h):=by
       have:=mul_lt_mul_of_pos_right j i
       rwa [C2 _ i.ne']at this
     have m:(n:E)*h<=((n:E)-1)/2*e:=(by linarith);exact m.trans (_n o hR2_nn)
 obtain ⟨N₁,v⟩:=v;obtain ⟨N₂,y⟩:=y;refine⟨max (2*N₀) (max N₁ N₂),fun n hn=>?_⟩
 have z:N₀<=n/2:=by
   have:2*N₀<=n:=B6 (le_max_left _ _) hn
   omega
 have b3:2*(n/2)<=n:=by omega
 have a3:Nat.max 1 (Nat.floor ((2:E)^((n:E)*g)))<=Nat.max 1 (Nat.floor ((2:E)^(((n/2:ℕ):E)*d))):=by
   refine max_le_max le_rfl (Nat.floor_mono ?_)
   exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
     (v n (B6 (B6 (le_max_left _ _) (le_max_right _ _)) hn))
 have b0:Nat.max 1 (Nat.floor ((2:E)^((n:E)*h)))<=Nat.max 1 (Nat.floor ((2:E)^(((n/2:ℕ):E)*e))):=by
   refine max_le_max le_rfl (Nat.floor_mono ?_)
   exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
     (y n (B6 (B6 (le_max_right _ _) (le_max_right _ _)) hn))
 obtain ⟨enc,dec₁,dec₂,herr⟩:=hN₀ (n/2) z
 exact q6 hW b2 b3 (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
   (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) a3 b0 enc dec₁ dec₂ ε herr
lemma vG {z j m:ℕ} {W:Fin z->Fin j×Fin m->E} (hW:IsBC W) (v:Fin z) {d e:E} (i:(d,e) ∈ bcCapacityRegion (yw W)):(d/2,e/2) ∈ bcCapacityRegion W:=by
 rw[bcCapacityRegion,Metric.mem_closure_iff]at i ⊢;intro ε hε
 obtain ⟨⟨R₁',R₂'⟩,hach',hdist'⟩:=i (ε/2) (by linarith)
 have o:0<=R₁':=hach'.1;have q:0<=R₂':=hach'.2.1;let g:E:=max (1/2) (1-ε/(2*(R₁'+R₂'+1)))
 have u:0 < g:=_P (by norm_num) (le_max_left _ _)
 have y:g < 1:=by
   dsimp only[g]
   refine max_lt (by norm_num) ?_
   have:0 < ε/(2*(R₁'+R₂'+1)):=_0 hε (by linarith)
   linarith
 have n:0<=1-g:=by linarith
 have h:1-g<=ε/(2*(R₁'+R₂'+1)):=by
   have:1-ε/(2*(R₁'+R₂'+1))<=g:=le_max_right _ _
   linarith
 refine⟨(g*(R₁'/2),g*(R₂'/2)),?_,?_⟩
 . refine wS hW v hach'
     (by positivity) (by positivity) ?_ ?_
   . rcases D6 o with rfl | hpos
     . left;ring
     . right;nlinarith
   . rcases D6 q with rfl | hpos
     . left;ring
     . right;nlinarith
 . rw[Prod.dist_eq,max_lt_iff]at hdist' ⊢;rcases hdist' with ⟨hd1,hd2⟩;dsimp only at hd1 hd2 ⊢;simp_rw[Real.dist_eq]at hd1 hd2 ⊢;constructor
   . have h1:|d/2-R₁'/2| < ε/4:=by
       rw[show d/2-R₁'/2=(d-R₁')/2 by ring,abs_div,E2 (by norm_num:(0:E) < 2)]
       linarith
     have h2:|R₁'/2-g*(R₁'/2)| < ε/2:=by
       rw[show R₁'/2-g*(R₁'/2)=(1-g)*(R₁'/2) by ring,abs_of_nonneg (by positivity)]
       calc (1-g)*(R₁'/2)
           <=(ε/(2*(R₁'+R₂'+1)))*(R₁'/2):=_n h (by positivity)
         _ < (ε/(2*(R₁'+R₂'+1)))*(R₁'+R₂'+1):=mul_lt_mul_of_pos_left (by linarith) (_0 hε (by linarith))
         _=ε/2:=by field_simp
     have r:|d/2-g*(R₁'/2)|<=|d/2-R₁'/2|+|R₁'/2-g*(R₁'/2)|:=by
       have:=abs_add_le (d/2-R₁'/2) (R₁'/2-g*(R₁'/2))
       simpa [sub_add_sub_cancel] using this
     linarith
   . have h1:|e/2-R₂'/2| < ε/4:=by
       rw[show e/2-R₂'/2=(e-R₂')/2 by ring,abs_div,E2 (by norm_num:(0:E) < 2)]
       linarith
     have h2:|R₂'/2-g*(R₂'/2)| < ε/2:=by
       rw[show R₂'/2-g*(R₂'/2)=(1-g)*(R₂'/2) by ring,abs_of_nonneg (by positivity)]
       calc (1-g)*(R₂'/2)
           <=(ε/(2*(R₁'+R₂'+1)))*(R₂'/2):=_n h (by positivity)
         _ < (ε/(2*(R₁'+R₂'+1)))*(R₁'+R₂'+1):=mul_lt_mul_of_pos_left (by linarith) (_0 hε (by linarith))
         _=ε/2:=by field_simp
     have r:|e/2-g*(R₂'/2)|<=|e/2-R₂'/2|+|R₂'/2-g*(R₂'/2)|:=by
       have:=abs_add_le (e/2-R₂'/2) (R₂'/2-g*(R₂'/2))
       simpa [sub_add_sub_cancel] using this
     linarith
theorem vO (i:∀(r g h:ℕ) (W:Fin r->Fin g×Fin h->E),IsBC W->martonInnerBound W ⊆ bcCapacityRegion W) {r g h:ℕ} (W:Fin r->Fin g×Fin h->E) (v:IsBC W) (u:Fin r) {d e M:E} (j:(d,e) ∈ martonInnerBound (yw W)) (n:∀p ∈ martonInnerBound W,p.1+p.2<=M) (y:2*M < d+e):¬ (type_of% @OMA.S_itp_broadcast_channel.main):=by
 intro hmain
 have q:(d,e) ∈ bcCapacityRegion (yw W):=i _ _ _ (yw W) (tA v) j;have o:(d/2,e/2) ∈ bcCapacityRegion W:=vG v u q
 have m:(d/2,e/2) ∈ martonInnerBound W:=by rw[<-hmain r g h W v];exact o
 have z:=n (d/2,e/2) m;linarith
end N0
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N0 Filter Topology
namespace N1
def zm {α:Type*} [_T α] (p:α->E):Prop:=(∀a,0<=p a)/\∑a,p a=1
noncomputable def z7 {α:Type*} [_T α] (p:α->E):E:=∑a,negMulLog (p a)
noncomputable def yN {α d:Type*} [_T α] [_T d] (p:α×d->E):E:=z7 (push Prod.fst p)+z7 (push Prod.snd p)-z7 p
noncomputable def y6 {α d e:Type*} [_T α] [_T d] [_T e] (p:α×d×e->E):E:=z7 (push (fun t=>(t.1,t.2.2)) p)+z7 (push (fun t=>(t.2.1,t.2.2)) p)
   - z7 p-z7 (push (fun t=>t.2.2) p)
lemma t0 {α:Type*} [_T α] (p:α->E):ent p=z7 p/log 2:=by unfold ent z7;rw[_l]
lemma xX {α d:Type*} [_T α] [_T d] (p:α×d->E):mi p=yN p/log 2:=by unfold mi yN;simp only[t0];ring
lemma x8 {α d e:Type*} [_T α] [_T d] [_T e] (p:α×d×e->E):cmi p=y6 p/log 2:=by unfold cmi y6;simp only[t0];ring
lemma yr {α d:Type*} [_T α] (f:α->d) {p:α->E} (e:∀a,0<=p a) (b:d):0<=push f p b:=by
 classical
 unfold push
 exact _d fun a _=>by split_ifs <;> [exact e a;exact le_rfl]
lemma rJ {α d:Type*} [_T α] [_T d] (f:α->d) (p:α->E):∑b:d,push f p b=∑a:α,p a:=by
 classical
 unfold push;rw[_k];refine _a rfl fun a _=>?_;rw[Finset.sum_ite_eq];simp
lemma zg {α e:Type*} [_T α] [_T e] (f:α->e) {p:α->E} (d:zm p):zm (push f p):=⟨yr f d.1,(rJ f p).trans d.2⟩
lemma rr {α:Type*} [_T α] {p:α->E} (d:zm p) (a:α):p a<=1:=by
 calc p a<=∑a',p a':=_D (fun a' _=>d.1 a') (_S a)
   _=1:=d.2
lemma z6 {α d i:Type*} [_T α] [_T d] (g:d->i) (f:α->d) (p:α->E):push g (push f p)=push (g ∘ f) p:=by
 classical
 ext c;unfold push
 have e:∀b:d,(if g b=c then ∑a:α,if f a=b then p a else 0 else 0)=∑a:α,if g b=c then if f a=b then p a else 0 else 0:=fun b=>by
   split_ifs <;> simp
 simp_rw[e];rw[_k];refine _a rfl fun a _=>?_
 have h:∀b:d,(if g b=c then if f a=b then p a else 0 else 0)=
     if b=f a then if g (f a)=c then p a else 0 else 0:=by
   intro b
   by_cases hbf:b=f a
   . subst hbf;simp
   . rw[_Y hbf,_Y (_2 hbf)];split_ifs <;> rfl
 simp_rw[h];rw[Finset.sum_ite_eq'];simp
lemma zi {α d:Type*} [_T α] (e:α ≃ d) (p:α->E) (b:d):push e p b=p (e.symm b):=by
 classical
 unfold push
 have h:∀a:α,(if e a=b then p a else 0)=if a=e.symm b then p a else 0:=by intro a;simp[<-e.eq_symm_apply]
 simp_rw[h];rw[Finset.sum_ite_eq'];simp
lemma zb {α d:Type*} [_T α] [_T d] (e:α ≃ d) (p:α->E):z7 (push e p)=z7 p:=by unfold z7;simp_rw[zi];exact _c e.symm _ _ fun _=>rfl
lemma pD {α:Type*} [_T α] {p:α->E} (d:zm p):0<=z7 p:=_d fun a _=>Real.negMulLog_nonneg (d.1 a) (rr d a)
lemma z8 {α:Type*} [_T α] (a:α) (f:α->E) [DecidablePred (·=a)] :(∑x:α,if x=a then f x else 0)=f a:=by
 rw[Finset.sum_eq_single a]
 . simp
 . intro b _ hb;simp[hb]
 . intro h;exact absurd (_S a) h
lemma xY {α d:Type*} [_T α] [_T d] (p:α×d->E) (a:α):push Prod.fst p a=∑b:d,p (a,b):=by
 classical
 unfold push;rw[_b]
 have h:∀a':α,∑b:d,(if a'=a then p (a',b) else 0)=
     if a'=a then ∑b:d,p (a',b) else 0:=fun a'=>by
   by_cases ha:a'=a
   . simp only[ha,↓reduceIte]
   . simp only[ha,↓reduceIte,_E]
 simp_rw[h];exact z8 a (fun a'=>∑b:d,p (a',b))
lemma xj {α d:Type*} [_T α] [_T d] (p:α×d->E) (b:d):push Prod.snd p b=∑a:α,p (a,b):=by
 classical
 unfold push;rw[_b,_k]
 have h:∀b':d,∑a:α,(if b'=b then p (a,b') else 0)=
     if b'=b then ∑a:α,p (a,b') else 0:=fun b'=>by
   by_cases hb:b'=b
   . simp only[hb,↓reduceIte]
   . simp only[hb,↓reduceIte,_E]
 simp_rw[h];exact z8 b (fun b'=>∑a:α,p (a,b'))
lemma tU {α:Type*} [_T α] {p q:α->E} (r:zm p) (u:zm q) (g:∀a,p a≠0->0 < q a):0<=∑a,(if p a=0 then 0 else p a*log (p a/q a)):=by
 have e:∀a:α,p a-q a<=if p a=0 then 0 else p a*log (p a/q a):=by
   intro a
   by_cases h0:p a=0
   . simp only[h0,↓reduceIte,zero_sub];exact neg_nonpos.mpr (u.1 a)
   . simp only[h0,↓reduceIte];have j:0 < p a:=_Q (r.1 a) (_2 h0);have m:0 < q a:=g a h0;have i:log (q a/p a)<=q a/p a-1:=_7 (_0 m j)
     have h:log (p a/q a)=-log (q a/p a):=by rw[<-log_inv,inv_div]
     rw[h];have o:=_m i j.le;have n:p a*(q a/p a-1)=q a-p a:=by field_simp
     linarith
 have d:=_e fun a (_:a ∈ Finset.univ)=>e a;rw[_h,r.2,u.2,sub_self]at d;exact d
lemma yT {α d:Type*} [_T α] [_T d] {p:α×d->E} (m:zm p):0<=yN p:=by
 let h:=push Prod.fst p;let i:=push Prod.snd p;have n:zm h:=zg Prod.fst m;have o:zm i:=zg Prod.snd m;let q:α×d->E:=fun z=>h z.1*i z.2
 have hq:zm q:=by refine⟨fun z=>_p (n.1 z.1) (o.1 z.2),?_⟩;rw[_b];simp_rw[q,<-_j,o.2,_V];exact n.2
 have j:∀z:α×d,p z≠0->0 < q z:=by
   intro z hz;have e:0 < p z:=_Q (m.1 z) (_2 hz)
   have hx:p z<=h z.1:=by rw[show h z.1=∑b:d,p (z.1,b) from xY p z.1];exact _D (fun b _=>m.1 (z.1,b)) (_S z.2)
   have hy:p z<=i z.2:=by rw[show i z.2=∑a:α,p (a,z.2) from xj p z.2];exact _D (fun a _=>m.1 (a,z.2)) (_S z.1)
   exact _U (_P e hx) (_P e hy)
 have a2:=tU m hq j
 have a1:∑z:α×d,(if p z=0 then 0 else p z*log (p z/q z))=yN p:=by
   unfold yN z7
   have g:∀z:α×d,(if p z=0 then 0 else p z*log (p z/q z))=-negMulLog (p z)-p z*log (h z.1)-p z*log (i z.2):=by
     intro z
     by_cases h0:p z=0
     . simp[h0,negMulLog]
     . simp only[h0,↓reduceIte,negMulLog];have e:0 < p z:=_Q (m.1 z) (_2 h0);have r:0 < q z:=j z h0;have y:0 < h z.1:=pos_of_mul_pos_left r (o.1 z.2);have a0:0 < i z.2:=pos_of_mul_pos_right r (n.1 z.1);rw[_z e.ne' r.ne',_y y.ne' a0.ne'];ring
   simp_rw[g,_h,sum_neg_distrib]
   have u:∑z:α×d,p z*log (h z.1)=-∑a:α,negMulLog (h a):=by
     rw[_b];simp_rw[<-_i,negMulLog,neg_mul,sum_neg_distrib,neg_neg]
     refine _a rfl fun a _=>by dsimp only[h];rw[xY p a]
   have v:∑z:α×d,p z*log (i z.2)=-∑b:d,negMulLog (i b):=by
     rw[_b,_k];simp_rw[<-_i,negMulLog,neg_mul,sum_neg_distrib,neg_neg]
     refine _a rfl fun b _=>by dsimp only[i];rw[xj p b]
   rw[u,v];ring
 linarith
lemma xJ {Q A:Type*} [_T Q] [_T A] (e:Q->E) (r:Q->A->E) (h:∀q,zm (r q)):z7 (fun g:Q×A=>e g.1*r g.1 g.2)=z7 e+∑q,e q*z7 (r q):=by
 unfold z7;rw[_b]
 have d:∀q a,negMulLog (e q*r q a)=negMulLog (e q)*r q a+e q*negMulLog (r q a):=by intro q a;rw[Real.negMulLog_mul];ring
 simp_rw[d,_g,<-_j,(h _).2,_V]
lemma yQ {α h g:Type*} [_T α] [_T h] [_T g] {p:α×h×g->E} (z:zm p):0<=y6 p:=by
 classical
 let j:=push (fun t:α×h×g=>t.2.2) p;have q:∀c,0<=j c:=yr _ z.1
 by_cases hne:Nonempty (α×h)
 . obtain ⟨⟨a₀,b₀⟩⟩:=hne
   let cond:g->α×h->E:=fun c m=>
     if j c=0 then (if m=(a₀,b₀) then 1 else 0) else p (m.1,m.2,c)/j c
   have n:∀c:g,∑m:α×h,p (m.1,m.2,c)=j c:=by
     intro c
     let e:α×h×g ≃ (α×h)×g:=
       { toFun := fun t => ((t.1, t.2.1), t.2.2)
         invFun:=fun s=>(s.1.1,s.1.2,s.2)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     have h1:j=push Prod.snd (push e p):=by rw[z6];rfl
     rw[h1,xj];refine _a rfl fun m _=>?_;rw[zi];rfl
   have d:∀c,zm (cond c):=by
     intro c
     by_cases r:j c=0
     . refine⟨fun m=>by dsimp only[cond];rw[_X r];split_ifs <;> norm_num,?_⟩
       simp[cond,r]
     . have a0:0 < j c:=_Q (q c) (_2 r)
       refine⟨fun m=>by dsimp only[cond];rw[_Y r];exact _q (z.1 _) a0.le,?_⟩
       dsimp only[cond];simp_rw[_Y r,<-_l,n c,D8 r]
   have i:∀(c:g) (m:α×h),j c*cond c m=p (m.1,m.2,c):=by
     intro c m
     by_cases r:j c=0
     . rw[r,B2]
       have a1:p (m.1,m.2,c)<=j c:=by rw[<-n c];exact _D (fun x _=>z.1 (x.1,x.2,c)) (_S m)
       linarith[z.1 (m.1,m.2,c)]
     . dsimp only[cond];rw[_Y r,C1 _ r]
   have h1:z7 p=z7 j+∑c,j c*z7 (cond c):=by
     let e:α×h×g ≃ g×(α×h):=
       { toFun := fun t => (t.2.2, (t.1, t.2.1))
         invFun:=fun s=>(s.2.1,s.2.2,s.1)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[<-zb e p]
     have u:push e p=fun s:g×(α×h)=>j s.1*cond s.1 s.2:=by ext ⟨c,m⟩;rw[zi];exact (i c m).symm
     rw[u];exact xJ j cond d
   have h2:z7 (push (fun t:α×h×g=>(t.1,t.2.2)) p)=z7 j+∑c,j c*z7 (push Prod.fst (cond c)):=by
     rw[<-zb (_J α g)]
     have u:push (_J α g) (push (fun t:α×h×g=>(t.1,t.2.2)) p)=fun s:g×α=>j s.1*push Prod.fst (cond s.1) s.2:=by
       ext ⟨c,a⟩;rw[zi,xY,_j];simp_rw[i]
       let e:α×h×g ≃ (α×g)×h:=
         { toFun := fun t => ((t.1, t.2.2), t.2.1)
           invFun:=fun s=>(s.1.1,s.2,s.1.2)
           left_inv:=fun _=>rfl
           right_inv:=fun _=>rfl }
       have o:push (fun t:α×h×g=>(t.1,t.2.2)) p=push Prod.fst (push e p):=by rw[z6];rfl
       rw[o,xY];refine _a rfl fun b _=>?_;rw[zi];rfl
     rw[u];exact xJ j (fun c=>push Prod.fst (cond c)) (fun c=>zg Prod.fst (d c))
   have h3:z7 (push (fun t:α×h×g=>(t.2.1,t.2.2)) p)=z7 j+∑c,j c*z7 (push Prod.snd (cond c)):=by
     rw[<-zb (_J h g)]
     have u:push (_J h g) (push (fun t:α×h×g=>(t.2.1,t.2.2)) p)=fun s:g×h=>j s.1*push Prod.snd (cond s.1) s.2:=by
       ext ⟨c,b⟩;rw[zi];dsimp only[Equiv.prodComm_symm,Equiv.prodComm_apply,Prod.swap];rw[xj (cond c) b,_j];simp_rw[i]
       let e:α×h×g ≃ (h×g)×α:=
         { toFun := fun t => ((t.2.1, t.2.2), t.1)
           invFun:=fun s=>(s.2,s.1.1,s.1.2)
           left_inv:=fun _=>rfl
           right_inv:=fun _=>rfl }
       have o:push (fun t:α×h×g=>(t.2.1,t.2.2)) p=push Prod.fst (push e p):=by rw[z6];rfl
       rw[o,xY];refine _a rfl fun a _=>?_;rw[zi];rfl
     rw[u];exact xJ j (fun c=>push Prod.snd (cond c)) (fun c=>zg Prod.snd (d c))
   have v:y6 p=∑c,j c*yN (cond c):=by unfold y6 yN;rw[h1,h2,h3];simp_rw[A9,A7,_h,_g];ring
   rw[v];exact _d fun c _=>_p (q c) (yT (d c))
 . have y:IsEmpty (α×h×g):=⟨fun t=>hne ⟨(t.1,t.2.1)⟩⟩;have r:∑t:α×h×g,p t=0:=_f fun t _=>(y.false t).elim;linarith[z.2]
lemma rW {α m:Type*} [_T α] [_T m] {p:α×m->E} (n:zm p):0<=z7 p-z7 (push Prod.snd p):=by
 classical
 let e:=push Prod.snd p;have g:∀b,0<=e b:=yr _ n.1
 by_cases hne:Nonempty α
 . obtain ⟨a₀⟩:=hne
   let cond:m->α->E:=fun b a=>
     if e b=0 then (if a=a₀ then 1 else 0) else p (a,b)/e b
   have d:∀b,zm (cond b):=by
     intro b
     by_cases h:e b=0
     . refine⟨fun a=>by dsimp only[cond];rw[_X h];split_ifs <;> norm_num,?_⟩
       simp[cond,h]
     . have o:0 < e b:=_Q (g b) (_2 h)
       refine⟨fun a=>by dsimp only[cond];rw[_Y h];exact _q (n.1 _) o.le,?_⟩
       dsimp only[cond];simp_rw[_Y h,<-_l];have q:∑a:α,p (a,b)=e b:=(xj p b).symm;rw[q,D8 h]
   have i:∀b a,e b*cond b a=p (a,b):=by
     intro b a
     by_cases h:e b=0
     . rw[h,B2]
       have v:p (a,b)<=e b:=by rw[show e b=∑a':α,p (a',b) from xj p b];exact _D (fun a' _=>n.1 (a',b)) (_S a)
       linarith[n.1 (a,b)]
     . dsimp only[cond];rw[_Y h,C1 _ h]
   have r:z7 p=z7 e+∑b,e b*z7 (cond b):=by
     rw[<-zb (_J α m) p]
     have u:push (_J α m) p=fun s:m×α=>e s.1*cond s.1 s.2:=by ext ⟨b,a⟩;rw[zi];exact (i b a).symm
     rw[u];exact xJ e cond d
   rw[r];have y:0<=∑b,e b*z7 (cond b):=_d fun b _=>_p (g b) (pD (d b));linarith
 . have j:IsEmpty (α×m):=⟨fun z=>hne ⟨z.1⟩⟩;have h:∑z:α×m,p z=0:=_f fun z _=>(j.false z).elim;linarith[n.2]
lemma q3 {α:Type*} [_T α] [Nonempty α] {p:α->E} (g:zm p):z7 p<=log (Fintype.card α:E):=by
 have d:(0:E) < (Fintype.card α:E):=C3.mpr Fintype.card_pos;let u:α->E:=fun _=>1/(Fintype.card α:E)
 have m:zm u:=by
   refine⟨fun _=>by positivity,?_⟩
   simp[u,sum_const,nsmul_eq_mul,d.ne']
 have j:=tU g m (fun _ _=>by dsimp only[u];positivity)
 have i:∑a:α,(if p a=0 then 0 else p a*log (p a/u a))=log (Fintype.card α:E)-z7 p:=by
   unfold z7
   have e:∀a:α,(if p a=0 then 0 else p a*log (p a/u a))=p a*log (Fintype.card α:E)-negMulLog (p a):=by
     intro a
     by_cases h0:p a=0
     . simp[h0,negMulLog]
     . simp only[h0,↓reduceIte,negMulLog,u];have h:0 < p a:=_Q (g.1 a) (_2 h0)
       rw[show p a/(1/(Fintype.card α:E))=p a*(Fintype.card α:E) by field_simp]
       rw[_y h.ne' d.ne'];ring
   simp_rw[e,_h,<-_i,g.2,B1]
 linarith
lemma ug {X:Type*} [_T X] [C7 X] {N:ℕ} (hN:0 < N) {P:X×Fin N->E} (q:zm P) (i:X):
   let G:X×Fin N->Option (Fin N):=fun xk=>if xk.1=i then some xk.2 else none;let h:=push Prod.fst P i
   z7 (push G P)<=Real.binEntropy h+h*log N:=by
 classical
 intro G h;have m:0<=h:=yr Prod.fst q.1 i;have e:∑k:Fin N,P (i,k)=h:=(xY P i).symm
 have d:∀k:Fin N,push G P (some k)=P (i,k):=by
   intro k;dsimp only[push,G];rw[_b]
   have j:∀x:X,∑k':Fin N,(if (if x=i then some k' else none)=some k then P (x,k') else 0)=
       if x=i then P (x,k) else 0:=by
     intro x
     by_cases hx:x=i
     . subst hx;simp only[↓reduceIte,Option.some.injEq];exact z8 k (fun k'=>P (x,k'))
     . simp[hx]
   simp_rw[j];exact z8 i (fun x=>P (x,k))
 have o:push G P none=1-h:=by have n:=rJ G P;rw[E0,q.2]at n;simp_rw[d,e]at n;linarith
 unfold z7;rw[E0,o];simp_rw[d];rw[Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
 have a0:∑k:Fin N,negMulLog (P (i,k))<=negMulLog h+h*log N:=by
   by_cases h0:h=0
   . have u:∀k:Fin N,P (i,k)=0:=by
       intro k;have v:P (i,k)<=∑k':Fin N,P (i,k'):=_D (fun k' _=>q.1 (i,k')) (_S k);linarith[q.1 (i,k)]
     simp[h0,u,negMulLog]
   . have g:0 < h:=_Q m (_2 h0);let r:Fin N->E:=fun k=>P (i,k)/h
     have z:zm r:=by refine⟨fun k=>_q (q.1 _) g.le,?_⟩;dsimp only[r];rw[<-_l,e,D8 g.ne']
     have:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
     have v:=q3 z;rw[_4]at v
     have y:∑k:Fin N,negMulLog (P (i,k))=negMulLog h+h*z7 r:=by
       unfold z7
       have ht:∀k:Fin N,negMulLog (P (i,k))=negMulLog h*r k+h*negMulLog (r k):=by
         intro k
         have:P (i,k)=h*r k:=by dsimp only[r];field_simp
         rw[this,Real.negMulLog_mul];ring
       simp_rw[ht,_g,<-_j,z.2,_V]
     rw[y];nlinarith
 linarith
noncomputable def zc {Q U V X d e:Type*} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] (P:Q×U×V×X->E) (W:X->d×e->E):E:=
 let g:(Q×U×V×X)×(d×e)->E:=fun z=>P z.1*W z.1.2.2.2 z.2
 yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) g)+y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) g) -
 y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
lemma uo {Q U V X O:Type*} [_T Q] [_T U] [_T V] [_T X] [_T O] [C7 O] {P:Q×U×V×X->E} (hP:zm P) (G:X->O):
   let Wdet:X->O×O->E:=fun x oo=>if oo=(G x,G x) then 1 else 0
   zc P Wdet<=z7 (push (fun t=>G t.2.2.2) P):=by
 classical
 intro Wdet;let d:Q×U×V×O->E:=push (fun t:Q×U×V×X=>(t.1,t.2.1,t.2.2.1,G t.2.2.2)) P;have i:zm d:=zg _ hP;let g:(Q×U×V×X)×(O×O)->E:=fun z=>P z.1*Wdet z.1.2.2.2 z.2
 have h1:push (fun z:(Q×U×V×X)×(O×O)=>((z.1.1,z.1.2.1),z.2.1)) g=push (fun s:Q×U×V×O=>((s.1,s.2.1),s.2.2.2)) d:=by
   dsimp only[d];rw[z6];ext b;dsimp only[push,g,Wdet,Function.comp_def];rw[_b];refine _a rfl fun t _=>?_
   have:∀oo:O×O,(if ((t.1,t.2.1),oo.1)=b then
         P t*(if oo=(G t.2.2.2,G t.2.2.2) then 1 else 0) else 0)=
       if oo=(G t.2.2.2,G t.2.2.2) then
         (if ((t.1,t.2.1),G t.2.2.2)=b then P t else 0) else 0:=by
     intro oo
     by_cases h:oo=(G t.2.2.2,G t.2.2.2)
     . subst h;simp
     . simp[h]
   simp_rw[this]
   convert z8 (G t.2.2.2,G t.2.2.2) (fun _=>if ((t.1,t.2.1),G t.2.2.2)=b then P t else 0)
 have h2:push (fun z:(Q×U×V×X)×(O×O)=>(z.1.2.2.1,z.2.2,z.1.1)) g=push (fun s:Q×U×V×O=>(s.2.2.1,s.2.2.2,s.1)) d:=by
   dsimp only[d];rw[z6];ext b;dsimp only[push,g,Wdet,Function.comp_def];rw[_b];refine _a rfl fun t _=>?_
   have:∀oo:O×O,(if (t.2.2.1,oo.2,t.1)=b then
         P t*(if oo=(G t.2.2.2,G t.2.2.2) then 1 else 0) else 0)=
       if oo=(G t.2.2.2,G t.2.2.2) then
         (if (t.2.2.1,G t.2.2.2,t.1)=b then P t else 0) else 0:=by
     intro oo
     by_cases h:oo=(G t.2.2.2,G t.2.2.2)
     . subst h;simp
     . simp[h]
   simp_rw[this]
   convert z8 (G t.2.2.2,G t.2.2.2) (fun _=>if (t.2.2.1,G t.2.2.2,t.1)=b then P t else 0)
 have h3:push (fun t:Q×U×V×X=>(t.2.1,t.2.2.1,t.1)) P=push (fun s:Q×U×V×O=>(s.2.1,s.2.2.1,s.1)) d:=by rw[z6];rfl
 have hO:push (fun t:Q×U×V×X=>G t.2.2.2) P=push (fun s:Q×U×V×O=>s.2.2.2) d:=by rw[z6];rfl
 have q:0<=y6 (push (fun s:Q×U×V×O=>(s.2.1,s.2.2.1,(s.1,s.2.2.2))) d):=yQ (zg _ i)
 have r:0<=z7 (push (fun s:Q×U×V×O=>(s.2.2.2,(s.1,s.2.1,s.2.2.1))) d) -
     z7 (push Prod.snd (push (fun s:Q×U×V×O=>(s.2.2.2,(s.1,s.2.1,s.2.2.1))) d)):=rW (zg _ i)
 have j:z7 (push (fun s:Q×U×V×O=>(s.2.2.2,(s.1,s.2.1,s.2.2.1))) d)=z7 (push (fun s:Q×U×V×O=>(s.2.1,s.2.2.1,(s.1,s.2.2.2))) d):=by
   let e:(O×(Q×U×V)) ≃ (U×V×(Q×O)):=
     { toFun := fun x => (x.2.2.1, x.2.2.2, (x.2.1, x.1))
       invFun:=fun y=>(y.2.2.2,(y.2.2.1,y.1,y.2.1))
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw[<-zb e,z6];rfl
 have n:z7 (push (fun s:Q×U×V×O=>(s.1,s.2.1,s.2.2.1)) d)=z7 (push (fun s:Q×U×V×O=>(s.2.1,s.2.2.1,s.1)) d):=by
   let e:(Q×U×V) ≃ (U×V×Q):=
     { toFun := fun x => (x.2.1, x.2.2, x.1)
       invFun:=fun y=>(y.2.2,y.1,y.2.1)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw[<-zb e,z6];rfl
 have v:z7 (push (fun s:Q×U×V×O=>(s.1,s.2.1)) d)=z7 (push (fun s:Q×U×V×O=>(s.2.1,s.1)) d):=by rw[<-zb (_J Q U),z6];rfl
 have m:z7 (push (fun s:Q×U×V×O=>((s.1,s.2.1),s.2.2.2)) d)=z7 (push (fun s:Q×U×V×O=>(s.2.1,(s.1,s.2.2.2))) d):=by
   let e:((Q×U)×O) ≃ (U×(Q×O)):=
     { toFun := fun x => (x.1.2, (x.1.1, x.2))
       invFun:=fun y=>((y.2.1,y.1),y.2.2)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw[<-zb e,z6];rfl
 have o:z7 (push (fun s:Q×U×V×O=>(s.2.2.1,s.2.2.2,s.1)) d)=z7 (push (fun s:Q×U×V×O=>(s.2.2.1,(s.1,s.2.2.2))) d):=by
   let e:(V×O×Q) ≃ (V×(Q×O)):=
     { toFun := fun x => (x.1, (x.2.2, x.2.1))
       invFun:=fun y=>(y.1,y.2.2,y.2.1)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw[<-zb e,z6];rfl
 have u:z7 (push (fun s:Q×U×V×O=>(s.2.2.2,s.1)) d)=z7 (push (fun s:Q×U×V×O=>(s.1,s.2.2.2)) d):=by rw[<-zb (_J O Q),z6];rfl
 unfold zc;dsimp only;rw[h1,h2,h3,hO];unfold yN y6 at q ⊢;simp only[z6]at q r ⊢;dsimp only[Function.comp_def]at q r ⊢;rw[j,n]at r;rw[v,m,o,u];linarith
noncomputable def zN {S X d e:Type*} [C7 S] (g:S->E) (Wst:S->X->d×e->E):X->(S×d)×(S×e)->E:=fun x yz=>if yz.1.1=yz.2.1 then g yz.1.1*Wst yz.1.1 x (yz.1.2,yz.2.2) else 0
lemma ve {S X e d:Type*} [_T S] [C7 S] [_T e] [_T d] {g:S->E} (h:zm g) {Wst:S->X->e×d->E} (j:∀q,IsBC (Wst q)):IsBC (zN g Wst):=by
 constructor
 . intro x yz;unfold zN;split_ifs
   . exact _p (h.1 _) ((j _).1 _ _)
   . exact le_rfl
 . intro x;rw[_b]
   have m:∀y1:S×e,∑y2:S×d,zN g Wst x (y1,y2)=g y1.1*∑o2:d,Wst y1.1 x (y1.2,o2):=by
     intro ⟨q1,o1⟩;rw[_b]
     have o:∀q2:S,∑o2:d,zN g Wst x ((q1,o1),(q2,o2))=
         if q2=q1 then g q1*∑o2:d,Wst q1 x (o1,o2) else 0:=by
       intro q2
       by_cases hqq:q2=q1
       . subst hqq;simp only[↓reduceIte,zN,_j]
       . have i:q1≠q2:=_2 hqq;simp[hqq,zN,i]
     simp_rw[o];exact z8 q1 _
   simp_rw[m];rw[_b]
   have n:∀q:S,∑o1:e,g q*∑o2:d,Wst q x (o1,o2)=g q:=by intro q;rw[<-_j,<-_b,(j q).2 x,_V]
   simp_rw[n];exact h.2
theorem w9 {S Q U V X g d:Type*} [_T S] [C7 S] [_T Q] [_T U] [_T V] [_T X] [_T g] [_T d] {j:S->E} (a3:zm j) {Wst:S->X->g×d->E} (hW:∀q,IsBC (Wst q)) {P:Q×U×V×X->E} (hP:zm P):zc P (zN j Wst)=∑q:S,j q*zc P (Wst q):=by
 classical
 let o:(Q×U×V×X)×((S×g)×(S×d))->E:=fun z=>P z.1*zN j Wst z.1.2.2.2 z.2;let h:S->(Q×U×V×X)×(g×d)->E:=fun q z=>P z.1*Wst q z.1.2.2.2 z.2
 have n:∀q,zm (h q):=by intro q;refine⟨fun z=>_p (hP.1 z.1) ((hW q).1 _ _),?_⟩;rw[_b];simp_rw[h,<-_j,(hW q).2,_V];exact hP.2
 let p1:=push (fun z=>((z.1.1,z.1.2.1),z.2.1)) o;let r1:S->(Q×U)×g->E:=fun q=>push (fun z=>((z.1.1,z.1.2.1),z.2.1)) (h q);have a0:∀q,zm (r1 q):=fun q=>zg _ (n q)
 have b0:∀(r:Q×U) (q:S) (m:g),p1 (r,(q,m))=j q*r1 q (r,m):=by
   intro r q m;dsimp only[p1,r1,push,o,h]
   conv_lhs=>rw[_b]
   conv_rhs=>rw[_b,_j]
   refine _a rfl fun t _=>?_
   conv_lhs=>rw[_b]
   conv_rhs=>rw[_b,_j]
   have hL:∑y1:S×g,∑y2:S×d,(if ((t.1,t.2.1),y1)=(r,(q,m)) then P t*zN j Wst t.2.2.2 (y1,y2) else 0)=
       if (t.1,t.2.1)=r then j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)) else 0:=by
     have hA:∀y1:S×g,∑y2:S×d,(if ((t.1,t.2.1),y1)=(r,(q,m)) then P t*zN j Wst t.2.2.2 (y1,y2) else 0)=
         if y1=(q,m) then
           (if (t.1,t.2.1)=r then ∑y2:S×d,P t*zN j Wst t.2.2.2 ((q,m),y2) else 0)
         else 0:=by
       intro y1
       by_cases hy:y1=(q,m)
       . subst hy
         by_cases hqu:(t.1,t.2.1)=r <;> simp[hqu]
       . rw[_Y hy]
         refine _f fun y2 _=>by simp[hy]
     simp_rw[hA];rw[z8 (q,m) (fun _=>if (t.1,t.2.1)=r then ∑y2:S×d,P t*zN j Wst t.2.2.2 ((q,m),y2) else 0)]
     by_cases hqu:(t.1,t.2.1)=r
     . rw[_X hqu,_X hqu,_b]
       have hB:∀q2:S,∑i:d,P t*zN j Wst t.2.2.2 ((q,m),(q2,i))=
           if q2=q then j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)) else 0:=by
         intro q2
         by_cases hqq:q2=q
         . subst hqq;simp only[↓reduceIte,zN,_j]
           refine _a rfl fun i _=>by ring
         . have c4:q≠q2:=_2 hqq;simp[hqq,zN,c4]
       simp_rw[hB];exact z8 q (fun _=>j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)))
     . rw[_Y hqu,_Y hqu]
   have hR:∑o1':g,j q*∑i:d,(if ((t.1,t.2.1),o1')=(r,m) then P t*Wst q t.2.2.2 (o1',i) else 0)=
       if (t.1,t.2.1)=r then j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)) else 0:=by
     have hA:∀o1':g,j q*∑i:d,(if ((t.1,t.2.1),o1')=(r,m) then P t*Wst q t.2.2.2 (o1',i) else 0)=
         if o1'=m then
           (if (t.1,t.2.1)=r then j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)) else 0)
         else 0:=by
       intro o1'
       by_cases ho:o1'=m
       . subst ho
         by_cases hqu:(t.1,t.2.1)=r <;> simp[hqu,_j]
       . rw[_Y ho]
         have:∑i:d,(if ((t.1,t.2.1),o1')=(r,m) then P t*Wst q t.2.2.2 (o1',i) else 0)=0:=_f fun i _=>by simp[ho]
         rw[this,B3]
     simp_rw[hA];exact z8 m (fun _=>if (t.1,t.2.1)=r then j q*(P t*∑i:d,Wst q t.2.2.2 (m,i)) else 0)
   dsimp only
   convert hL.trans hR.symm
 have c2:yN p1=∑q:S,j q*yN (r1 q):=by
   have u:z7 p1=z7 j+∑q,j q*z7 (r1 q):=by
     let e:((Q×U)×(S×g)) ≃ (S×((Q×U)×g)):=
       { toFun := fun x => (x.2.1, (x.1, x.2.2))
         invFun:=fun y=>(y.2.1,(y.1,y.2.2))
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[<-zb e p1]
     have a2:push e p1=fun s=>j s.1*r1 s.1 s.2:=by ext ⟨q,⟨r,m⟩⟩;rw[zi];exact b0 r q m
     rw[a2];exact xJ j r1 a0
   have b3:z7 (push Prod.snd p1)=z7 j+∑q,j q*z7 (push Prod.snd (r1 q)):=by
     have a2:push Prod.snd p1=fun s:S×g=>j s.1*push Prod.snd (r1 s.1) s.2:=by ext ⟨q,m⟩;rw[xj,xj,_j];exact _a rfl fun r _=>b0 r q m
     rw[a2];exact xJ j (fun q=>push Prod.snd (r1 q)) (fun q=>zg Prod.snd (a0 q))
   have b2:∀q:S,push Prod.fst p1=push Prod.fst (r1 q):=by
     intro q;ext r;dsimp only[p1,r1];rw[z6,z6];dsimp only[push,o,h]
     conv_lhs=>rw[_b]
     conv_rhs=>rw[_b]
     refine _a rfl fun t _=>?_
     by_cases hqu:(t.1,t.2.1)=r
     . simp only[Function.comp_def,hqu,↓reduceIte,<-_j,(ve a3 hW).2,(hW q).2]
     . simp[hqu]
   unfold yN;rw[u,b3]
   have c1:z7 (push Prod.fst p1)=∑q:S,j q*z7 (push Prod.fst (r1 q)):=by simp_rw[<-b2,<-_i,a3.2,B1]
   rw[c1];simp_rw[A9,A7,_h,_g];ring
 let p2:=push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) o;let r2:S->V×d×Q->E:=fun q=>push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) (h q);have a1:∀q,zm (r2 q):=fun q=>zg _ (n q)
 have b1:∀(v:V) (q:S) (i:d) (w:Q),p2 (v,(q,i),w)=j q*r2 q (v,i,w):=by
   intro v q i w;dsimp only[p2,r2,push,o,h]
   conv_lhs=>rw[_b]
   conv_rhs=>rw[_b,_j]
   refine _a rfl fun t _=>?_
   conv_lhs=>rw[_b]
   conv_rhs=>rw[_b,_j]
   have hL:∑y1:S×g,∑y2:S×d,(if (t.2.2.1,y2,t.1)=(v,(q,i),w) then P t*zN j Wst t.2.2.2 (y1,y2) else 0)=
       if t.2.2.1=v/\t.1=w then j q*(P t*∑m:g,Wst q t.2.2.2 (m,i)) else 0:=by
     rw[_k]
     have hA:∀y2:S×d,∑y1:S×g,(if (t.2.2.1,y2,t.1)=(v,(q,i),w) then P t*zN j Wst t.2.2.2 (y1,y2) else 0)=
         if y2=(q,i) then
           (if t.2.2.1=v/\t.1=w then ∑y1:S×g,P t*zN j Wst t.2.2.2 (y1,(q,i)) else 0)
         else 0:=by
       intro y2
       by_cases hy:y2=(q,i)
       . subst hy
         by_cases hvw:t.2.2.1=v/\t.1=w <;> simp[hvw]
       . rw[_Y hy]
         refine _f fun y1 _=>by simp[hy]
     simp_rw[hA];rw[z8 (q,i) (fun _=>if t.2.2.1=v/\t.1=w then ∑y1:S×g,P t*zN j Wst t.2.2.2 (y1,(q,i)) else 0)]
     by_cases hvw:t.2.2.1=v/\t.1=w
     . rw[_X hvw,_X hvw,_b]
       have hB:∀q1:S,∑m:g,P t*zN j Wst t.2.2.2 ((q1,m),(q,i))=
           if q1=q then j q*(P t*∑m:g,Wst q t.2.2.2 (m,i)) else 0:=by
         intro q1
         by_cases hqq:q1=q
         . subst hqq;simp only[↓reduceIte,zN,_j]
           refine _a rfl fun m _=>by ring
         . simp[hqq,zN]
       simp_rw[hB];exact z8 q (fun _=>j q*(P t*∑m:g,Wst q t.2.2.2 (m,i)))
     . rw[_Y hvw,_Y hvw]
   have hR:∑m:g,j q*∑o2':d,(if (t.2.2.1,o2',t.1)=(v,i,w) then P t*Wst q t.2.2.2 (m,o2') else 0)=
       if t.2.2.1=v/\t.1=w then j q*(P t*∑m:g,Wst q t.2.2.2 (m,i)) else 0:=by
     rw[<-_j,_k]
     have hA:∀o2':d,∑m:g,(if (t.2.2.1,o2',t.1)=(v,i,w) then P t*Wst q t.2.2.2 (m,o2') else 0)=
         if o2'=i then
           (if t.2.2.1=v/\t.1=w then P t*∑m:g,Wst q t.2.2.2 (m,i) else 0)
         else 0:=by
       intro o2'
       by_cases ho:o2'=i
       . subst ho
         by_cases hvw:t.2.2.1=v/\t.1=w <;> simp[hvw,_j]
       . rw[_Y ho]
         exact _f fun m _=>by simp[ho]
     simp_rw[hA];rw[z8 i (fun _=>if t.2.2.1=v/\t.1=w then P t*∑m:g,Wst q t.2.2.2 (m,i) else 0)]
     by_cases hvw:t.2.2.1=v/\t.1=w <;> simp[hvw]
   dsimp only
   convert hL.trans hR.symm
 have b8:y6 p2=∑q:S,j q*y6 (r2 q):=by
   have u:z7 p2=z7 j+∑q,j q*z7 (r2 q):=by
     let e:(V×(S×d)×Q) ≃ (S×(V×d×Q)):=
       { toFun := fun x => (x.2.1.1, (x.1, x.2.1.2, x.2.2))
         invFun:=fun y=>(y.2.1,(y.1,y.2.2.1),y.2.2.2)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[<-zb e p2]
     have a2:push e p2=fun s=>j s.1*r2 s.1 s.2:=by ext ⟨q,⟨v,i,w⟩⟩;rw[zi];exact b1 v q i w
     rw[a2];exact xJ j r2 a1
   have b5:z7 (push (fun t:V×(S×d)×Q=>(t.2.1,t.2.2)) p2)=z7 j+∑q,j q*z7 (push (fun t:V×d×Q=>(t.2.1,t.2.2)) (r2 q)):=by
     let e:((S×d)×Q) ≃ (S×(d×Q)):=
       { toFun := fun x => (x.1.1, (x.1.2, x.2))
         invFun:=fun y=>((y.1,y.2.1),y.2.2)
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
     rw[<-zb e]
     have a2:push e (push (fun t:V×(S×d)×Q=>(t.2.1,t.2.2)) p2)=fun s=>j s.1*push (fun t:V×d×Q=>(t.2.1,t.2.2)) (r2 s.1) s.2:=by
       ext ⟨q,⟨i,w⟩⟩;rw[zi]
       have hL:push (fun t:V×(S×d)×Q=>(t.2.1,t.2.2)) p2 ((q,i),w)=∑v:V,p2 (v,(q,i),w):=by
         have:(fun t:V×(S×d)×Q=>(t.2.1,t.2.2))=Prod.snd:=rfl
         rw[this,xj]
       have hR:push (fun t:V×d×Q=>(t.2.1,t.2.2)) (r2 q) (i,w)=∑v:V,r2 q (v,i,w):=by
         have:(fun t:V×d×Q=>(t.2.1,t.2.2))=Prod.snd:=rfl
         rw[this,xj]
       change push (fun t:V×(S×d)×Q=>(t.2.1,t.2.2)) p2 ((q,i),w)=j q*push (fun t:V×d×Q=>(t.2.1,t.2.2)) (r2 q) (i,w);rw[hL,hR,_j];exact _a rfl fun v _=>b1 v q i w
     rw[a2]
     exact xJ j (fun q=>push (fun t:V×d×Q=>(t.2.1,t.2.2)) (r2 q))
       (fun q=>zg (fun t:V×d×Q=>(t.2.1,t.2.2)) (a1 q))
   have b4:∀q:S,push (fun t=>(t.1,t.2.2)) p2=push (fun t=>(t.1,t.2.2)) (r2 q):=by
     intro q;ext ⟨v,w⟩;dsimp only[p2,r2];rw[z6,z6];dsimp only[push,o,h]
     conv_lhs=>rw[_b]
     conv_rhs=>rw[_b]
     refine _a rfl fun t _=>?_
     by_cases hvw:(t.2.2.1,t.1)=(v,w)
     . simp only[Function.comp_def,hvw,↓reduceIte,<-_j,(ve a3 hW).2,(hW q).2]
     . simp[hvw]
   have c0:∀q:S,push (fun t=>t.2.2) p2=push (fun t=>t.2.2) (r2 q):=by
     intro q;ext w;dsimp only[p2,r2];rw[z6,z6];dsimp only[push,o,h]
     conv_lhs=>rw[_b]
     conv_rhs=>rw[_b]
     refine _a rfl fun t _=>?_
     by_cases hw:t.1=w
     . simp only[Function.comp_def,hw,↓reduceIte,<-_j,(ve a3 hW).2,(hW q).2]
     . simp[hw]
   unfold y6;rw[u,b5]
   have c3:z7 (push (fun t=>(t.1,t.2.2)) p2)=∑q:S,j q*z7 (push (fun t=>(t.1,t.2.2)) (r2 q)):=by simp_rw[<-b4,<-_i,a3.2,B1]
   have h3:z7 (push (fun t=>t.2.2) p2)=∑q:S,j q*z7 (push (fun t=>t.2.2) (r2 q)):=by simp_rw[<-c0,<-_i,a3.2,B1]
   rw[c3,h3];simp_rw[A9,A7,_h,_g];ring
 unfold zc;dsimp only;change yN p1+y6 p2-y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)=∑q:S,j q*(yN (r1 q)+y6 (r2 q)-y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P));rw[c2,b8];simp_rw[A9,A7,_h,_g,<-_i,a3.2,B1]
lemma xV {α j:Type*} [_T α] [_T j] (f:α->j) (m:Function.Injective f) (p:α->E):z7 (push f p)=z7 p:=by
 classical
 unfold z7
 have d:∀b:j,push f p b=if h:∃ a:α,f a=b then p h.choose else 0:=by
   intro b;unfold push
   by_cases h:∃ a:α,f a=b
   . rw[dif_pos h]
     have o:∀a:α,(if f a=b then p a else 0)=
         if a=h.choose then p a else 0:=by
       intro a
       by_cases ha:a=h.choose
       . subst ha;simp[h.choose_spec]
       . have e:f a≠b:=fun heq=>ha (m (heq.trans h.choose_spec.symm));simp[ha,e]
     simp_rw[o];exact z8 h.choose p
   . rw[dif_neg h]
     exact _f fun a _=>by
       have e:f a≠b:=fun heq=>h ⟨a,heq⟩;simp[e]
 have i:∑b:j,negMulLog (push f p b)=∑b ∈ Finset.univ.image f,negMulLog (push f p b):=by
   symm;refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb=>?_
   have n:¬ ∃ a:α,f a=b:=by intro ⟨a,ha⟩;exact hb (Finset.mem_image.mpr ⟨a,_S a,ha⟩)
   rw[d b,dif_neg n,Real.negMulLog_zero]
 rw[i,Finset.sum_image (fun a₁ _ a₂ _ h=>m h)];refine _a rfl fun a _=>?_;have g:∃ a':α,f a'=f a:=⟨a,rfl⟩;rw[d (f a),dif_pos g,m g.choose_spec]
lemma yv {Q U V X j d n q:Type*} [_T Q] [_T U] [_T V] [_T X] [_T j] [_T d] [_T n] [_T q] [C7 n] [C7 q] (P:Q×U×V×X->E) (W:X->j×d->E) (e:j->n) (g:d->q) (r:Function.Injective e) (u:Function.Injective g):
   let W':X->n×q->E:=fun x o=>push (fun y:j×d=>(e y.1,g y.2)) (W x) o
   zc P W'=zc P W:=by
 classical
 intro W';let i:(Q×U×V×X)×(j×d)->E:=fun z=>P z.1*W z.1.2.2.2 z.2;let m:(Q×U×V×X)×(n×q)->E:=fun z=>P z.1*W' z.1.2.2.2 z.2
 have v:m=push (fun z:(Q×U×V×X)×(j×d)=>(z.1,(e z.2.1,g z.2.2))) i:=by
   ext ⟨t,o⟩;dsimp only[m,W',push,i];rw[_j]
   conv_rhs=>rw[_b]
   have h1:∀t':Q×U×V×X,∑y:j×d,(if (t',(e y.1,g y.2))=(t,o) then P t'*W t'.2.2.2 y else 0)=
       if t'=t then ∑y:j×d,if (e y.1,g y.2)=o then P t*W t.2.2.2 y else 0 else 0:=by
     intro t'
     by_cases ht:t'=t
     . subst ht;rw[_X rfl]
       refine _a rfl fun y _=>by simp only[_t,true_and]
     . rw[_Y ht]
       exact _f fun y _=>by simp[ht]
   symm
   trans ∑t':Q×U×V×X,
       if t'=t then ∑y:j×d,if (e y.1,g y.2)=o then P t*W t.2.2.2 y else 0 else 0
   . refine _a rfl fun t' _=>?_
     convert h1 t'
   . rw[z8 t (fun _=>∑y:j×d,if (e y.1,g y.2)=o then P t*W t.2.2.2 y else 0)]
     refine _a rfl fun y _=>by split_ifs <;> ring
 unfold zc;dsimp only
 change yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) m)+y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) m) -
   y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i)+y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i) -
   y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
 rw[v];unfold yN y6;simp only[z6];dsimp only[Function.comp_def]
 rw[show push (fun z:(Q×U×V×X)×(j×d)=>((z.1.1,z.1.2.1),e z.2.1)) i=push (fun p:(Q×U)×j=>(p.1,e p.2)) (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) i) by
       rw[z6];rfl]
 rw[show push (fun z:(Q×U×V×X)×(j×d)=>e z.2.1) i=push e (push (fun z=>z.2.1) i) by rw[z6];rfl]
 rw[show push (fun z:(Q×U×V×X)×(j×d)=>(z.1.2.2.1,g z.2.2,z.1.1)) i=push (fun p:V×d×Q=>(p.1,g p.2.1,p.2.2)) (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) i) by
       rw[z6];rfl]
 rw[show push (fun z:(Q×U×V×X)×(j×d)=>(g z.2.2,z.1.1)) i=push (fun p:d×Q=>(g p.1,p.2)) (push (fun z=>(z.2.2,z.1.1)) i) by
       rw[z6];rfl]
 rw[xV (fun p:(Q×U)×j=>(p.1,e p.2))
     (fun ⟨a1,a2⟩ ⟨b1,b2⟩ h=>by simp only[_t]at h;exact _v h.1 (r h.2))]
 rw[xV e r]
 rw[xV (fun p:V×d×Q=>(p.1,g p.2.1,p.2.2))
     (fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ h=>by
       simp only[_t]at h;exact _v h.1 (_v (u h.2.1) h.2.2))]
 rw[xV (fun p:d×Q=>(g p.1,p.2))
     (fun ⟨a1,a2⟩ ⟨b1,b2⟩ h=>by simp only[_t]at h;exact _v (u h.1) h.2)]
noncomputable def zq {X d e:Type*} [_T X] [C7 X] [_T d] [_T e] (W:X->d×e->E) (N:ℕ):Option X->(X×Fin N)->(d ⊕ Option (Fin N))×(e ⊕ Option (Fin N))->E
 | none,xk=>push (fun y:d×e=>(Sum.inl y.1,Sum.inl y.2)) (W xk.1)
 | some i,xk=>
     let g:=if xk.1=i then some xk.2 else none
     push (fun o:Option (Fin N)×Option (Fin N)=>(Sum.inr o.1,Sum.inr o.2))
       (fun o=>if o=(g,g) then 1 else 0)
noncomputable def xl {X d e:Type*} [_T X] [C7 X] [_T d] [_T e] (W:X->d×e->E) (N:ℕ) (g:Option X->E):(X×Fin N)-> (Option X×(d ⊕ Option (Fin N)))×(Option X×(e ⊕ Option (Fin N)))->E:=zN g (zq W N)
lemma y7 {X d e:Type*} [_T X] [C7 X] [_T d] [_T e] {W:X->d×e->E} (g:IsBC W) (N:ℕ) (q:Option X):IsBC (zq W N q):=by
 cases q with
 | none=>
   refine⟨fun xk o=>yr _ (g.1 xk.1) o,fun xk=>(rJ _ _).trans (g.2 xk.1)⟩
 | some i=>
   refine⟨fun xk o=>yr _ (fun oo=>by split_ifs <;> norm_num) o,fun xk=>?_⟩
   dsimp only[zq];rw[rJ];exact z8 _ (fun _=>(1:E))
lemma qS {X d e:Type*} [_T X] [C7 X] [_T d] [_T e] {W:X->d×e->E} (i:IsBC W) (N:ℕ) {h:Option X->E} (g:zm h):IsBC (xl W N h):=ve g (y7 i N)
theorem wK {Q U V X d e:Type*} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T d] [C7 d] [_T e] [C7 e] {W:X->d×e->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {π:Option X->E} (a2:zm π) {P:Q×U×V×(X×Fin N)->E} (hP:zm P):
   let Pbase:Q×U×V×X->E:=push (fun t:Q×U×V×(X×Fin N)=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) P;let r:X->E:=push (fun t:Q×U×V×(X×Fin N)=>t.2.2.2.1) P
   zc P (xl W N π)<=π none*zc Pbase W+∑i:X,π (some i)*(Real.binEntropy (r i)+r i*log N):=by
 classical
 intro Pbase r;rw[xl,w9 a2 (y7 hW N) hP,E0]
 have u:zc P (zq W N none)=zc Pbase W:=by
   have h1:=yv P (fun h:X×Fin N=>W h.1)
     (Sum.inl:d->d ⊕ Option (Fin N)) (Sum.inl:e->e ⊕ Option (Fin N))
     Sum.inl_injective Sum.inl_injective
   dsimp only at h1;change zc P (fun h o=>push (fun y:d×e=>(Sum.inl y.1,Sum.inl y.2)) (W h.1) o)=_;rw[h1];unfold zc;dsimp only
   have g:push (fun z:(Q×U×V×(X×Fin N))×(d×e)=>((z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1),z.2)) (fun z=>P z.1*W z.1.2.2.2.1 z.2)=fun z:(Q×U×V×X)×(d×e)=>Pbase z.1*W z.1.2.2.2 z.2:=by
     ext ⟨t,y⟩;dsimp only[push,Pbase];rw[_i,_b];refine _a rfl fun s _=>?_
     have:∀y':d×e,(if ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),y')=(t,y) then P s*W s.2.2.2.1 y' else 0)=
         if y'=y then
           (if (s.1,s.2.1,s.2.2.1,s.2.2.2.1)=t then P s*W t.2.2.2 y else 0)
         else 0:=by
       intro y'
       by_cases hy:y'=y
       . subst hy
         by_cases hs:(s.1,s.2.1,s.2.2.1,s.2.2.2.1)=t
         . have hx:s.2.2.2.1=t.2.2.2:=_u (fun a=>a.2.2.2) hs;simp[hx]
         . simp[hs]
       . simp[hy]
     simp_rw[this];rw[z8 y (fun _=>if (s.1,s.2.1,s.2.2.1,s.2.2.2.1)=t then P s*W t.2.2.2 y else 0)];split_ifs <;> ring
   have hA:push (fun z:(Q×U×V×(X×Fin N))×(d×e)=>((z.1.1,z.1.2.1),z.2.1))
       (fun z=>P z.1*W z.1.2.2.2.1 z.2)=push (fun z:(Q×U×V×X)×(d×e)=>((z.1.1,z.1.2.1),z.2.1))
         (fun z=>Pbase z.1*W z.1.2.2.2 z.2):=by
     rw[<-g,z6];rfl
   have hB:push (fun z:(Q×U×V×(X×Fin N))×(d×e)=>(z.1.2.2.1,z.2.2,z.1.1))
       (fun z=>P z.1*W z.1.2.2.2.1 z.2)=push (fun z:(Q×U×V×X)×(d×e)=>(z.1.2.2.1,z.2.2,z.1.1))
         (fun z=>Pbase z.1*W z.1.2.2.2 z.2):=by
     rw[<-g,z6];rfl
   have hC:push (fun t:Q×U×V×(X×Fin N)=>(t.2.1,t.2.2.1,t.1)) P=push (fun t:Q×U×V×X=>(t.2.1,t.2.2.1,t.1)) Pbase:=by dsimp only[Pbase];rw[z6];rfl
   rw[hA,hB,hC]
 have v:∀i:X,zc P (zq W N (some i))<=Real.binEntropy (r i)+r i*log N:=by
   intro i;let G:X×Fin N->Option (Fin N):=fun h=>if h.1=i then some h.2 else none
   have h1:=yv P
     (fun h (oo:Option (Fin N)×Option (Fin N))=>if oo=(G h,G h) then 1 else 0)
     (Sum.inr:Option (Fin N)->d ⊕ Option (Fin N))
     (Sum.inr:Option (Fin N)->e ⊕ Option (Fin N))
     Sum.inr_injective Sum.inr_injective
   dsimp only at h1
   change zc P (fun h o=>push (fun oo:Option (Fin N)×Option (Fin N)=>(Sum.inr oo.1,Sum.inr oo.2))
       (fun oo=>if oo=(G h,G h) then 1 else 0) o)<=_
   rw[h1];have n:=uo hP G;have a0:zm (push (fun t:Q×U×V×(X×Fin N)=>t.2.2.2) P):=zg _ hP;have q:=ug hN a0 i
   have j:push (fun t:Q×U×V×(X×Fin N)=>G t.2.2.2) P=push G (push (fun t:Q×U×V×(X×Fin N)=>t.2.2.2) P):=by rw[z6];rfl
   have m:push Prod.fst (push (fun t:Q×U×V×(X×Fin N)=>t.2.2.2) P)=r:=by rw[z6];rfl
   rw[j]at n;rw[m]at q;exact n.trans q
 rw[u];have a1:∑i:X,π (some i)*zc P (zq W N (some i))<=∑i:X,π (some i)*(Real.binEntropy (r i)+r i*log N):=_e fun i _=>_m (v i) (a2.1 (some i));linarith
end N1
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N0 N1 Filter Topology
namespace N2
def uX {e:Type*} [_T e] (f:(e->E)->E) (d g:e->E):Prop:=∀p,zm p->f p<=f d+∑i,g i*(p i-d i)
noncomputable def zR {e:Type*} (d:e->E) (L:E) (i:e):E:=L+log ((1-d i)/d i)
noncomputable def zS {e:Type*} [_T e] (d g:e->E) (r:e) (L:E):E:=(1+∑i,(g r-g i)/zR d L i)⁻¹
noncomputable def zM {e:Type*} [_T e] (d g:e->E) (r:e) (L:E) (i:e):E:=zS d g r L*(g r-g i)/zR d L i
theorem uM {x d L:E} (q:0<=x) (o:x<=1) (g:0 < d) (e:d < 1):Real.binEntropy x+L*x<=Real.binEntropy d+L*d+(L+log ((1-d)/d))*(x-d):=by
 have h:ConcaveOn E (Set.Icc (0:E) 1) Real.binEntropy:=Real.strictConcave_binEntropy.concaveOn
 by_cases hxeq:x=d
 . subst hxeq;simp
 . by_cases hlt:x < d
   . have n:=h.le_slope_of_hasDerivAt
       (show x ∈ Set.Icc (0:E) 1 from ⟨q,o⟩)
       (show d ∈ Set.Icc (0:E) 1 from ⟨_r g,_r e⟩)
       hlt (Real.hasDerivAt_binEntropy (_s g) (ne_of_lt e))
     have i:0 < d-x:=sub_pos.mpr hlt;rw[slope_def_field,C0 i]at n
     have j:log (1-d)-log d=log ((1-d)/d):=(_z (by linarith) (_s g)).symm
     rw[<-j];nlinarith[n]
   . have m:d < x:=_Q (le_of_not_gt hlt) (_2 hxeq)
     have n:=h.slope_le_of_hasDerivAt
       (show d ∈ Set.Icc (0:E) 1 from ⟨_r g,_r e⟩)
       (show x ∈ Set.Icc (0:E) 1 from ⟨q,o⟩)
       m (Real.hasDerivAt_binEntropy (_s g) (ne_of_lt e))
     have i:0 < x-d:=sub_pos.mpr m;rw[slope_def_field,B9 i]at n
     have j:log (1-d)-log d=log ((1-d)/d):=(_z (by linarith) (_s g)).symm
     rw[<-j];nlinarith[n]
theorem uh {z:Type*} [_T z] {f:(z->E)->E} {d g:z->E} {r:z} (a2:zm d) (b4:∀i,0 < d i) (c0:∀i,d i < 1) (b0:uX f d g) (hr:∀i,g i<=g r):(∃ L0:E,∀L,L0<=L-> 0 < zS d g r L/\(∀i,0<=zM d g r L i)/\zS d g r L+∑i,zM d g r L i=1/\∀p,zm p-> zS d g r L*f p+∑i,zM d g r L i*(Real.binEntropy (p i)+L*p i)<=zS d g r L*f d+∑i,zM d g r L i*(Real.binEntropy (d i)+L*d i))/\Tendsto (zS d g r) atTop (𝓝 1)/\∀i,Tendsto (fun L=>zM d g r L i) atTop (𝓝 0):=by
 have q:∀i:z,Tendsto (fun L=>zR d L i) atTop atTop:=fun i=>tendsto_atTop_add_const_right atTop _ tendsto_id
 have e:∀i:z,Tendsto (fun L=>(g r-g i)/zR d L i) atTop (𝓝 0):=by intro i;have h:=(q i).inv_tendsto_atTop;simpa [div_eq_mul_inv] using h.const_mul (g r-g i)
 have n:Tendsto (zS d g r) atTop (𝓝 1):=by
   have a0:Tendsto (fun L=>∑i,(g r-g i)/zR d L i) atTop (𝓝 0):=by simpa using tendsto_finsetSum (Finset.univ:Finset z) (fun i _=>e i)
   have h1:Tendsto (fun L=>1+∑i,(g r-g i)/zR d L i) atTop (𝓝 1):=by simpa using a0.const_add 1
   have h2:=h1.inv₀ one_ne_zero;rw[inv_one]at h2;exact h2
 have u:∀i,Tendsto (fun L=>zM d g r L i) atTop (𝓝 0):=by
   intro i;have h:=n.mul (e i);rw[B3]at h
   exact h.congr fun L=>by simp only[zM,A2]
 refine⟨?_,n,u⟩
 refine⟨1+∑j,|log ((1-d j)/d j)|,fun L hL=>?_⟩
 have hA:∀i,0 < zR d L i:=by
   intro i
   have hi:|log ((1-d i)/d i)|<=∑j,|log ((1-d j)/d j)|:=_D (f:=fun j=>|log ((1-d j)/d j)|)
       (fun j _=>D4 _) (_S i)
   have c2:=neg_abs_le (log ((1-d i)/d i));unfold zR;linarith
 have c1:0<=∑i,(g r-g i)/zR d L i:=_d fun i _=>_q (E1.mpr (hr i)) (hA i).le;have a3:0 < 1+∑i,(g r-g i)/zR d L i:=(by linarith);have m:0 < zS d g r L:=inv_pos.mpr a3
 have o:∀i,0<=zM d g r L i:=fun i=>_q (_p m.le (E1.mpr (hr i))) (hA i).le
 have v:zS d g r L+∑i,zM d g r L i=1:=by
   have a0:∑i,zM d g r L i=zS d g r L*∑i,(g r-g i)/zR d L i:=by
     rw[_j]
     exact _a rfl fun i _=>by simp only[zM,A2]
   rw[a0,<-mul_one_add,A4];exact mul_inv_cancel₀ a3.ne'
 refine⟨m,o,v,fun p hp=>?_⟩
 have y:∑i:z,(p i-d i)=0:=by rw[_h,hp.2,a2.2,sub_self]
 have hf:=_m (b0 p hp) m.le
 have b5:∀i:z,zM d g r L i*(Real.binEntropy (p i)+L*p i)<=zM d g r L i*(Real.binEntropy (d i)+L*d i)+zM d g r L i*zR d L i*(p i-d i):=by intro i;have ht:=uM (L:=L) (hp.1 i) (rr hp i) (b4 i) (c0 i);have c3:=_m ht (o i);unfold zR;nlinarith
 have a1:=_e fun i (_:i ∈ Finset.univ)=>b5 i;rw[_g]at a1
 have b3:∀i:z,zS d g r L*g i+zM d g r L i*zR d L i=zS d g r L*g r:=by intro i;unfold zM;have b2:zR d L i≠0:=(hA i).ne';field_simp [b2];ring
 have b1:∑i:z,(zS d g r L*g i+zM d g r L i*zR d L i) *(p i-d i)=0:=by simp_rw[b3,<-_j,y,B3]
 have b8 :
     zS d g r L*(∑i,g i*(p i-d i))+∑i,zM d g r L i*zR d L i*(p i-d i)=0:=by
   rw[_j,<-_g]
   have:∀i:z,zS d g r L*(g i*(p i-d i))+zM d g r L i*zR d L i*(p i-d i)=(zS d g r L*g i+zM d g r L i*zR d L i) *(p i-d i):=fun i=>by ring
   simp_rw[this];exact b1
 linarith
noncomputable def zl {Q U V X d e:Type*} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] (P:Q×U×V×X->E) (W:X->d×e->E):E:=
 let g:(Q×U×V×X)×(d×e)->E:=fun z=>P z.1*W z.1.2.2.2 z.2
 y6 (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) g)+yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) g) -
 y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P)
lemma zk {Q U V X d e:Type*} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] (P:Q×U×V×X->E) (W:X->d×e->E):
   let Pswap:Q×V×U×X->E:=fun t=>P (t.1,t.2.2.1,t.2.1,t.2.2.2);let Wswap:X->e×d->E:=fun x y=>W x (y.2,y.1)
   zl P W=zc Pswap Wswap:=by
 intro Pswap Wswap
 let i:(Q×V×U×X)×(e×d) ≃ (Q×U×V×X)×(d×e):=
   { toFun := fun z => ((z.1.1, z.1.2.2.1, z.1.2.1, z.1.2.2.2), (z.2.2, z.2.1))
     invFun:=fun z=>((z.1.1,z.1.2.2.1,z.1.2.1,z.1.2.2.2),(z.2.2,z.2.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 let j:(Q×V×U×X) ≃ (Q×U×V×X):=
   { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
     invFun:=fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2)
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 have v:(fun z:(Q×V×U×X)×(e×d)=>Pswap z.1*Wswap z.1.2.2.2 z.2)=push i.symm (fun z:(Q×U×V×X)×(d×e)=>P z.1*W z.1.2.2.2 z.2):=by ext z;rw[zi];rfl
 have hp:Pswap=push j.symm P:=(by ext t;rw[zi];rfl);unfold zl zc
 dsimp only;rw[v,hp,z6,z6,z6];have m:(fun z:(Q×V×U×X)×(e×d)=>((z.1.1,z.1.2.1),z.2.1)) ∘ i.symm=fun z:(Q×U×V×X)×(d×e)=>((z.1.1,z.1.2.2.1),z.2.2):=rfl;have n:(fun z:(Q×V×U×X)×(e×d)=>(z.1.2.2.1,z.2.2,z.1.1)) ∘ i.symm=fun z:(Q×U×V×X)×(d×e)=>(z.1.2.1,z.2.1,z.1.1):=rfl
 have o:y6 (push ((fun t:Q×V×U×X=>(t.2.1,t.2.2.1,t.1)) ∘ j.symm) P)=y6 (push (fun t:Q×U×V×X=>(t.2.1,t.2.2.1,t.1)) P):=by
   let h:(U×V×Q) ≃ (V×U×Q):=
     { toFun := fun x => (x.2.1, x.1, x.2.2)
       invFun:=fun x=>(x.2.1,x.1,x.2.2)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   have g:push ((fun t:Q×V×U×X=>(t.2.1,t.2.2.1,t.1)) ∘ j.symm) P=push h (push (fun t:Q×U×V×X=>(t.2.1,t.2.2.1,t.1)) P):=by rw[z6];rfl
   rw[g];unfold y6;rw[zb h];simp only[z6];have q:(fun t:V×U×Q=>(t.1,t.2.2)) ∘ h=fun t:U×V×Q=>(t.2.1,t.2.2):=rfl;have r:(fun t:V×U×Q=>(t.2.1,t.2.2)) ∘ h=fun t:U×V×Q=>(t.1,t.2.2):=rfl;have u:(fun t:V×U×Q=>t.2.2) ∘ h=fun t:U×V×Q=>t.2.2:=rfl;rw[<-Function.comp_assoc,<-Function.comp_assoc,<-Function.comp_assoc,q,r,u];ring
 rw[m,n,o];ring
theorem tI {S Q U V X d g:Type*} [_T S] [C7 S] [_T Q] [_T U] [_T V] [_T X] [_T d] [_T g] {m:S->E} (r:zm m) {Wst:S->X->d×g->E} (v:∀q,IsBC (Wst q)) {P:Q×U×V×X->E} (u:zm P):zl P (zN m Wst)=∑q:S,m q*zl P (Wst q):=by
 let Pswap:Q×V×U×X->E:=fun t=>P (t.1,t.2.2.1,t.2.1,t.2.2.2)
 have i:zm Pswap:=by
   let e:(Q×V×U×X) ≃ (Q×U×V×X):=
     { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
       invFun:=fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   exact⟨fun t=>u.1 _,(_c e _ _ fun _=>rfl).trans u.2⟩
 let WstSwap:S->X->g×d->E:=fun q x o=>Wst q x (o.2,o.1);have j:∀q,IsBC (WstSwap q):=fun q=>⟨fun x o=>(v q).1 x (o.2,o.1),fun x=>(_c (_J g d) _ _ fun _=>rfl).trans ((v q).2 x)⟩
 have n:(fun x (y:(S×g)×(S×d))=>zN m Wst x (y.2,y.1))=zN m WstSwap:=by
   ext x ⟨⟨q2,o2⟩,⟨q1,o1⟩⟩;unfold zN WstSwap
   by_cases h:q1=q2
   . subst h;simp
   . have z:q2≠q1:=_2 h;simp[h,z]
 rw[zk P (zN m Wst)];rw[n,w9 r j i];refine _a rfl fun q _=>?_;rw[zk P (Wst q)]
noncomputable def zA {X d e:Type*} (W:X->d×e->E):(X×X)->(d×d)×(e×e)->E:=fun x y=>W x.1 (y.1.1,y.2.1)*W x.2 (y.1.2,y.2.2)
lemma qz {X d g:Type*} [_T d] [_T g] {W:X->d×g->E} (h:IsBC W):IsBC (zA W):=by
 constructor
 . intro x y;exact _p (h.1 _ _) (h.1 _ _)
 . intro x;let e:((d×d)×(g×g)) ≃ ((d×g)×(d×g)):=E9 d d g g;rw[_c e (zA W x) (fun p=>W x.1 p.1*W x.2 p.2) (fun _=>rfl)];rw[_b];simp_rw[<-_j,h.2,_V,h.2]
lemma ri {S X d e:Type*} [C7 S] (j:S->E) (Wst:S->X->d×e->E):
   let g:(S×d)×(S×d) ≃ (S×S)×(d×d):=E9 S d S d;let h:(S×e)×(S×e) ≃ (S×S)×(e×e):=E9 S e S e;let i:S×S->E:=fun s=>j s.1*j s.2;let Wst2:S×S->X×X->(d×d)×(e×e)->E:=fun s x o=>Wst s.1 x.1 (o.1.1,o.2.1)*Wst s.2 x.2 (o.1.2,o.2.2)
   ∀x y,zA (zN j Wst) x y=zN i Wst2 x (g y.1,h y.2):=by
 intro g h i Wst2 x ⟨⟨⟨q1a,o1a⟩,⟨q1b,o1b⟩⟩,⟨⟨q2a,o2a⟩,⟨q2b,o2b⟩⟩⟩;unfold zA zN;dsimp only[g,h,i,Wst2,Equiv.prodProdProdComm_apply]
 by_cases h1:q1a=q2a <;> by_cases h2:q1b=q2b
 . subst h1;subst h2;simp;ring
 . subst h1;simp[h2]
 . subst h2;simp[h1]
 . simp[h1,h2]
lemma vZ {X:Type*} [_T X] [C7 X] {N:ℕ} (hN:0 < N) {d:X->E} (b0:zm d) (i:X):
   let p:Fin N×Option (Fin N)->E:=push (fun xk:X×Fin N=>(xk.2,if xk.1=i then some xk.2 else none))
       (fun xk=>d xk.1/(N:E))
   yN p=d i*log N:=by
 classical
 intro p;have g:(0:E) < (N:E):=C3.mpr hN
 have e:∀(k:Fin N) (o:Option (Fin N)),p (k,o)=match o with
       | none=>(1-d i)/(N:E)
       | some k'=>if k'=k then d i/(N:E) else 0:=by
   intro k o;dsimp only[p,push];rw[_b,_k]
   have h1:∀k'':Fin N,∑x:X,(if (k'',if x=i then some k'' else none)=(k,o) then d x/(N:E) else 0)=
       if k''=k then ∑x:X,if (if x=i then some k else none)=o then d x/(N:E) else 0 else 0:=by
     intro k''
     by_cases hk:k''=k
     . subst hk;simp only[_t,true_and,↓reduceIte]
     . rw[_Y hk];exact _f fun x _=>by simp[hk]
   simp_rw[h1];rw[z8 k (fun _=>∑x:X,if (if x=i then some k else none)=o then d x/(N:E) else 0)]
   cases o with
   | none=>
     have v:∀x:X,(if (if x=i then some k else none)=none then d x/(N:E) else 0)=
         if x=i then 0 else d x/(N:E):=fun x=>by by_cases hx:x=i <;> simp[hx]
     simp_rw[v]
     have a2:∑x:X,(if x=i then 0 else d x/(N:E))=(∑x:X,d x/(N:E))-d i/(N:E):=by
       have z:(∑x:X,if x=i then 0 else d x/(N:E))+(∑x:X,if x=i then d x/(N:E) else 0)=∑x:X,d x/(N:E):=by
         rw[<-_g]
         exact _a rfl fun x _=>by by_cases hx:x=i <;> simp[hx]
       rw[z8 i (fun x=>d x/(N:E))]at z;linarith
     rw[a2,<-_l,b0.2];ring
   | some k'=>
     dsimp only
     by_cases m:k'=k
     . subst m;rw[_X rfl]
       have y:∀x:X,(if (if x=i then some k' else none)=some k' then d x/(N:E) else 0)=
           if x=i then d x/(N:E) else 0:=fun x=>by by_cases hx:x=i <;> simp[hx]
       simp_rw[y];exact z8 i (fun x=>d x/(N:E))
     . rw[_Y m]
       exact _f fun x _=>by
         have a3:some k≠some k':=fun h=>m (Option.some.inj h).symm
         by_cases hx:x=i <;> simp[hx,a3]
 have a0:push Prod.fst p=fun _=>1/(N:E):=by ext k;rw[xY,E0];simp_rw[e,z8 k (fun _=>d i/(N:E))];ring
 have a1:push Prod.snd p=fun o=>match o with
     | none=>1-d i
     | some _=>d i/(N:E):=by
   ext o;rw[xj]
   cases o with
   | none=>
     simp_rw[e,sum_const,E6,_4,nsmul_eq_mul];field_simp [g.ne']
   | some k'=>
     simp_rw[e]
     have h:∀k:Fin N,(if k'=k then d i/(N:E) else 0)=
         if k=k' then d i/(N:E) else 0:=fun k=>by
       by_cases hk:k=k'
       . subst hk;simp
       . have m:k'≠k:=_2 hk;simp[hk,m]
     simp_rw[h];exact z8 k' (fun _=>d i/(N:E))
 have q:z7 (push Prod.fst p)=log N:=by rw[a0];unfold z7;simp only[sum_const,E6,_4,nsmul_eq_mul,negMulLog,one_div,log_inv];field_simp [g.ne']
 have r:z7 (push Prod.snd p)=Real.binEntropy (d i)+d i*log N:=by
   rw[a1];unfold z7;rw[E0,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub];simp only[sum_const,E6,_4,nsmul_eq_mul]
   have h1:(N:E)*negMulLog (d i/(N:E))=negMulLog (d i)+d i*log N:=by rw[div_eq_mul_inv,Real.negMulLog_mul];simp only[negMulLog,log_inv];field_simp [g.ne']
   linarith
 have n:z7 p=Real.binEntropy (d i)+log N:=by
   unfold z7;rw[_b]
   have u:∀k:Fin N,∑o:Option (Fin N),negMulLog (p (k,o))=(Real.binEntropy (d i)+log N)/(N:E):=by
     intro k;rw[E0];simp_rw[e]
     have j:∑k':Fin N,negMulLog (if k'=k then d i/(N:E) else 0)=negMulLog (d i/(N:E)):=by
       have h:∀k':Fin N,negMulLog (if k'=k then d i/(N:E) else 0)=
           if k'=k then negMulLog (d i/(N:E)) else 0:=fun k'=>by
         by_cases hk:k'=k <;> simp[hk,Real.negMulLog_zero]
       simp_rw[h];exact z8 k (fun _=>negMulLog (d i/(N:E)))
     rw[j,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub];rw[div_eq_mul_inv,div_eq_mul_inv,Real.negMulLog_mul,Real.negMulLog_mul];simp only[negMulLog,log_inv];field_simp [g.ne'];ring
   simp_rw[u,sum_const,E6,_4,nsmul_eq_mul];field_simp [g.ne']
 unfold yN;rw[q,r,n];ring
lemma wh {A B C:Type*} [_T A] [_T B] [_T C] {p:(A×B)×C->E} (m:zm p):yN (push (fun z:(A×B)×C=>(z.1.1,z.2)) p)<=yN p:=by
 have g:0<=y6 (push (fun z:(A×B)×C=>(z.1.2,z.2,z.1.1)) p):=yQ (zg _ m);unfold yN;unfold y6 at g;simp only[z6]at g ⊢;dsimp only[Function.comp_def]at g ⊢
 have h:z7 (push (fun z:(A×B)×C=>(z.1.2,z.1.1)) p)=z7 (push Prod.fst p):=by rw[<-zb (_J B A),z6];rfl
 have i:z7 (push (fun z:(A×B)×C=>(z.2,z.1.1)) p)=z7 (push (fun z:(A×B)×C=>(z.1.1,z.2)) p):=by rw[<-zb (_J C A),z6];rfl
 have j:z7 (push (fun z:(A×B)×C=>(z.1.2,z.2,z.1.1)) p)=z7 p:=by
   let e:(B×C×A) ≃ ((A×B)×C):=
     { toFun := fun x => ((x.2.2, x.1), x.2.1)
       invFun:=fun y=>(y.1.2,y.2,y.1.1)
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   have d:push (⇑e ∘ fun z:(A×B)×C=>(z.1.2,z.2,z.1.1)) p=p:=by ext z;rw[<-z6,zi];change push e.symm p (e.symm z)=p z;rw[zi];rfl
   rw[<-zb e,z6,d]
 rw[h,i,j]at g;linarith
lemma vY {A B C:Type*} [_T A] [_T B] [_T C] {p:A×(B×C)->E} (m:zm p):yN (push (fun z:A×(B×C)=>(z.1,z.2.1)) p)<=yN p:=by
 let e:(B×C)×A->E:=push (_J A (B×C)) p;have j:zm e:=zg _ m;have h:=wh j
 have n:yN e=yN p:=by unfold yN;dsimp only[e];rw[zb,z6,z6];have g:Prod.fst ∘ _J A (B×C)=Prod.snd:=rfl;have i:Prod.snd ∘ _J A (B×C)=Prod.fst:=rfl;rw[g,i];ring
 have o:yN (push (fun z:(B×C)×A=>(z.1.1,z.2)) e)=yN (push (fun z:A×(B×C)=>(z.1,z.2.1)) p):=by
   dsimp only[e];rw[z6]
   have d:push (fun z:A×(B×C)=>(z.2.1,z.1)) p=push (_J A B) (push (fun z:A×(B×C)=>(z.1,z.2.1)) p):=by rw[z6];rfl
   change yN (push (fun z:A×(B×C)=>(z.2.1,z.1)) p)=_;rw[d];unfold yN;rw[zb (_J A B)]
   have g:push Prod.fst (push (_J A B) (push (fun z:A×(B×C)=>(z.1,z.2.1)) p))=push Prod.snd (push (fun z:A×(B×C)=>(z.1,z.2.1)) p):=by rw[z6];rfl
   have i:push Prod.snd (push (_J A B) (push (fun z:A×(B×C)=>(z.1,z.2.1)) p))=push Prod.fst (push (fun z:A×(B×C)=>(z.1,z.2.1)) p):=by rw[z6];rfl
   rw[g,i];ring
 linarith
lemma wX {X:Type*} [_T X] [C7 X] {N:ℕ} (hN:0 < N) {e:X×X->E} (c0:zm e) (i j:X):
   let p:(Fin N×Fin N)×(Option (Fin N)×Option (Fin N))->E:=push (fun z:(X×X)×(Fin N×Fin N)=>(z.2,(if z.1.1=i then some z.2.1 else none,if z.1.2=j then some z.2.2 else none)))
       (fun z=>e z.1/((N:E)*(N:E)))
   yN p=(push Prod.fst e i+push Prod.snd e j)*log N:=by
 classical
 intro p;have d:(0:E) < (N:E):=C3.mpr hN;have d0:(0:E) < (N:E)*(N:E):=_U d d;let v:X×X->Bool×Bool:=fun x=>(decide (x.1=i),decide (x.2=j));let b:Bool×Bool->E:=push v e;have hb:zm b:=zg v c0
 have d1:b (true,false)+b (true,true)=push Prod.fst e i:=by
   have a2:b (true,false)+b (true,true)=∑b2:Bool,b (true,b2):=by rw[Fintype.sum_bool];ring
   rw[a2,<-xY b true];dsimp only[b];rw[z6,xY];unfold push;rw[_b]
   have:∀x1:X,∑x2:X,(if (Prod.fst ∘ v) (x1,x2)=true then e (x1,x2) else 0)=
       if x1=i then ∑x2:X,e (x1,x2) else 0:=by
     intro x1
     by_cases hx:x1=i
     . subst hx;simp only[Function.comp_def,v,decide_true,↓reduceIte]
     . simp only[Function.comp_def,v,decide_eq_false hx,Bool.false_eq_true,↓reduceIte,_E,_Y hx]
   trans ∑x1:X,if x1=i then ∑x2:X,e (x1,x2) else 0
   . exact _a rfl fun x1 _=>by convert this x1
   . exact z8 i (fun x1=>∑x2:X,e (x1,x2))
 have d2:b (false,true)+b (true,true)=push Prod.snd e j:=by
   have a2:b (false,true)+b (true,true)=∑b1:Bool,b (b1,true):=by rw[Fintype.sum_bool];ring
   rw[a2,<-xj b true];dsimp only[b];rw[z6,xj];unfold push;rw[_b,_k]
   have:∀x2:X,∑x1:X,(if (Prod.snd ∘ v) (x1,x2)=true then e (x1,x2) else 0)=
       if x2=j then ∑x1:X,e (x1,x2) else 0:=by
     intro x2
     by_cases hx:x2=j
     . subst hx;simp only[Function.comp_def,v,decide_true,↓reduceIte]
     . simp only[Function.comp_def,v,decide_eq_false hx,Bool.false_eq_true,↓reduceIte,_E,_Y hx]
   trans ∑x2:X,if x2=j then ∑x1:X,e (x1,x2) else 0
   . exact _a rfl fun x2 _=>by convert this x2
   . exact z8 j (fun x2=>∑x1:X,e (x1,x2))
 have n:∀(m g:Fin N) (o1 r:Option (Fin N)),p ((m,g),(o1,r))=match o1,r with
       | none,none=>b (false,false)/((N:E)*(N:E))
       | none,some k2'=>if k2'=g then b (false,true)/((N:E)*(N:E)) else 0
       | some k1',none=>if k1'=m then b (true,false)/((N:E)*(N:E)) else 0
       | some k1',some k2'=>
           if k1'=m/\k2'=g then b (true,true)/((N:E)*(N:E)) else 0:=by
   intro m g o1 r;dsimp only[p,push];rw[_b,_k]
   have h1:∀kk:Fin N×Fin N,∑x:X×X,(if (kk,(if x.1=i then some kk.1 else none,if x.2=j then some kk.2 else none))=((m,g),(o1,r)) then e x/((N:E)*(N:E)) else 0)=
       if kk=(m,g) then
         ∑x:X×X,if (if x.1=i then some m else none,if x.2=j then some g else none)=(o1,r)
           then e x/((N:E)*(N:E)) else 0
       else 0:=by
     intro kk
     by_cases hkk:kk=(m,g)
     . subst hkk;simp only[_t,true_and,↓reduceIte]
     . rw[_Y hkk];exact _f fun x _=>by simp[hkk]
   simp_rw[h1]
   rw[z8 (m,g) (fun _=>∑x:X×X,if (if x.1=i then some m else none,if x.2=j then some g else none)=(o1,r)
       then e x/((N:E)*(N:E)) else 0)]
   have u:∀b1 b2:Bool,b (b1,b2)/((N:E)*(N:E))=∑x:X×X,if (decide (x.1=i),decide (x.2=j))=(b1,b2) then e x/((N:E)*(N:E)) else 0:=by
     intro b1 b2;dsimp only[b,push,v];rw[_l]
     refine _a rfl fun x _=>by split_ifs <;> simp
   cases o1 with
   | none=>
     cases r with
     | none=>
       rw[u false false];refine _a rfl fun x _=>?_
       by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2]
     | some k2'=>
       dsimp only
       by_cases hk2:k2'=g
       . subst hk2;rw[_X rfl,u false true];refine _a rfl fun x _=>?_
         by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2]
       . rw[_Y hk2]
         exact _f fun x _=>by
           have a0:some g≠some k2':=fun h=>hk2 (Option.some.inj h).symm
           by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2,a0]
   | some k1'=>
     cases r with
     | none=>
       dsimp only
       by_cases hk1:k1'=m
       . subst hk1;rw[_X rfl,u true false];refine _a rfl fun x _=>?_
         by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2]
       . rw[_Y hk1]
         exact _f fun x _=>by
           have a0:some m≠some k1':=fun h=>hk1 (Option.some.inj h).symm
           by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2,a0]
     | some k2'=>
       dsimp only
       by_cases hk:k1'=m/\k2'=g
       . rcases hk with ⟨rfl,rfl⟩;rw[_X ⟨rfl,rfl⟩,u true true];refine _a rfl fun x _=>?_
         by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2]
       . rw[_Y hk]
         exact _f fun x _=>by
           by_cases hx1:x.1=i <;> by_cases hx2:x.2=j <;> simp[hx1,hx2]
           intro h1e h2e;exact (hk ⟨h1e.symm,h2e.symm⟩).elim
 have b0:z7 (push Prod.fst p)=2*log N:=by
   have c2:push Prod.fst p=fun _=>1/((N:E)*(N:E)):=by
     ext ⟨m,g⟩;rw[xY,_b,E0]
     have b8:∑r:Option (Fin N),p ((m,g),(none,r))=(b (false,false)+b (false,true))/((N:E)*(N:E)):=by rw[E0];simp_rw[n,z8 g (fun _=>b (false,true)/((N:E)*(N:E)))];ring
     have c1:∑k1':Fin N,∑r:Option (Fin N),p ((m,g),(some k1',r))=(b (true,false)+b (true,true))/((N:E)*(N:E)):=by
       have h1:∀k1':Fin N,∑r:Option (Fin N),p ((m,g),(some k1',r))=
           if k1'=m then (b (true,false)+b (true,true))/((N:E)*(N:E)) else 0:=by
         intro k1';rw[E0];simp_rw[n]
         by_cases hk1:k1'=m
         . subst hk1;simp only[↓reduceIte,true_and];rw[z8 g (fun _=>b (true,true)/((N:E)*(N:E)))];ring
         . simp[hk1]
       simp_rw[h1];exact z8 m _
     rw[b8,c1]
     have q:b (false,false)+b (false,true)+(b (true,false)+b (true,true))=1:=by have h:=hb.2;rw[_b,Fintype.sum_bool]at h;simp only[Fintype.sum_bool]at h;linarith
     rw[<-A0,q]
   rw[c2];unfold z7;simp only[sum_const,E6,card_prod,_4,nsmul_eq_mul,negMulLog,one_div,log_inv,_y d.ne' d.ne'];push_cast;field_simp [d.ne'];ring
 have b3:z7 (push Prod.snd p)=z7 b+(push Prod.fst e i+push Prod.snd e j)*log N:=by
   have c4:∀o1 r:Option (Fin N),push Prod.snd p (o1,r)=match o1,r with
       | none,none=>b (false,false)
       | none,some _=>b (false,true)/(N:E)
       | some _,none=>b (true,false)/(N:E)
       | some _,some _=>b (true,true)/((N:E)*(N:E)):=by
     intro o1 r;rw[xj,_b]
     cases o1 with
     | none=>
       cases r with
       | none=>
         simp_rw[n,sum_const,E6,_4,nsmul_eq_mul];field_simp [d.ne']
       | some k2'=>
         have h1:∀m:Fin N,∑g:Fin N,p ((m,g),(none,some k2'))=b (false,true)/((N:E)*(N:E)):=by
           intro m;simp_rw[n]
           have:∀g:Fin N,(if k2'=g then b (false,true)/((N:E)*(N:E)) else 0)=
               if g=k2' then b (false,true)/((N:E)*(N:E)) else 0:=fun g=>by
             by_cases h:g=k2'
             . subst h;simp
             . have h':k2'≠g:=_2 h;simp[h,h']
           simp_rw[this];exact z8 k2' _
         simp_rw[h1,sum_const,E6,_4,nsmul_eq_mul];field_simp [d.ne']
     | some k1'=>
       cases r with
       | none=>
         have h1:∀m:Fin N,∑g:Fin N,p ((m,g),(some k1',none))=
             if m=k1' then b (true,false)/(N:E) else 0:=by
           intro m;simp_rw[n]
           by_cases hk:m=k1'
           . subst hk;simp only[↓reduceIte,sum_const,E6,_4,nsmul_eq_mul];field_simp [d.ne']
           . have a0:k1'≠m:=_2 hk;simp[hk,a0]
         simp_rw[h1];exact z8 k1' _
       | some k2'=>
         have h1:∀m:Fin N,∑g:Fin N,p ((m,g),(some k1',some k2'))=
             if m=k1' then b (true,true)/((N:E)*(N:E)) else 0:=by
           intro m;simp_rw[n]
           by_cases hk:m=k1'
           . subst hk;simp only[↓reduceIte,true_and]
             have:∀g:Fin N,(if k2'=g then b (true,true)/((N:E)*(N:E)) else 0)=
                 if g=k2' then b (true,true)/((N:E)*(N:E)) else 0:=fun g=>by
               by_cases h:g=k2'
               . subst h;simp
               . have h':k2'≠g:=_2 h;simp[h,h']
             simp_rw[this];exact z8 k2' _
           . have a0:k1'≠m:=_2 hk;simp[hk,a0]
         simp_rw[h1];exact z8 k1' _
   unfold z7;rw[_b,E0];simp_rw[E0,c4,sum_const,E6,_4,nsmul_eq_mul]
   have q:∑z:Bool×Bool,negMulLog (b z)=negMulLog (b (false,false))+negMulLog (b (false,true))+negMulLog (b (true,false))+negMulLog (b (true,true)):=by rw[_b,Fintype.sum_bool];simp only[Fintype.sum_bool];ring
   rw[q,<-d1,<-d2]
   have y:∀x:E,(N:E)*negMulLog (x/(N:E))=negMulLog x+x*log N:=by intro x;rw[div_eq_mul_inv,Real.negMulLog_mul];simp only[negMulLog,log_inv];field_simp [d.ne']
   have a1:∀x:E,(N:E)*((N:E)*negMulLog (x/((N:E)*(N:E))))=negMulLog x+2*x*log N:=by intro x;rw[div_eq_mul_inv,Real.negMulLog_mul];simp only[negMulLog,log_inv,_y d.ne' d.ne'];field_simp [d.ne'];ring
   rw[A7,y (b (false,true)),y (b (true,false)),a1 (b (true,true))];ring
 have a3:z7 p=z7 b+2*log N:=by
   unfold z7;rw[_b]
   have b4:∀kk:Fin N×Fin N,∑oo:Option (Fin N)×Option (Fin N),negMulLog (p (kk,oo))=(z7 b+2*log N)/((N:E)*(N:E)):=by
     intro ⟨m,g⟩;rw[_b,E0];simp_rw[E0,n]
     have d3:∑k2':Fin N,negMulLog (if k2'=g then b (false,true)/((N:E)*(N:E)) else 0)=negMulLog (b (false,true)/((N:E)*(N:E))):=by
       have h:∀k2':Fin N,negMulLog (if k2'=g then b (false,true)/((N:E)*(N:E)) else 0)=
           if k2'=g then negMulLog (b (false,true)/((N:E)*(N:E))) else 0:=fun k2'=>by
         by_cases hk:k2'=g <;> simp[hk,Real.negMulLog_zero]
       simp_rw[h];exact z8 g _
     have d5:∑k1':Fin N,(negMulLog (if k1'=m then b (true,false)/((N:E)*(N:E)) else 0)+∑k2':Fin N,negMulLog (if k1'=m/\k2'=g then b (true,true)/((N:E)*(N:E)) else 0))=negMulLog (b (true,false)/((N:E)*(N:E)))+negMulLog (b (true,true)/((N:E)*(N:E))):=by
       have h:∀k1':Fin N,(negMulLog (if k1'=m then b (true,false)/((N:E)*(N:E)) else 0)+∑k2':Fin N,negMulLog (if k1'=m/\k2'=g then b (true,true)/((N:E)*(N:E)) else 0))=
           if k1'=m then
             negMulLog (b (true,false)/((N:E)*(N:E)))+negMulLog (b (true,true)/((N:E)*(N:E)))
           else 0:=by
         intro k1'
         by_cases hk1:k1'=m
         . subst hk1;simp only[↓reduceIte,true_and];congr 1
           have h2:∀k2':Fin N,negMulLog (if k2'=g then b (true,true)/((N:E)*(N:E)) else 0)=
               if k2'=g then negMulLog (b (true,true)/((N:E)*(N:E))) else 0:=fun k2'=>by
             by_cases hk2:k2'=g <;> simp[hk2,Real.negMulLog_zero]
           simp_rw[h2];exact z8 g _
         . simp[hk1,Real.negMulLog_zero]
       simp_rw[h];exact z8 m _
     rw[d3,d5]
     have o:∀x:E,negMulLog (x/((N:E)*(N:E)))=(negMulLog x+2*x*log N)/((N:E)*(N:E)):=by intro x;rw[div_eq_mul_inv,Real.negMulLog_mul];simp only[negMulLog,log_inv,_y d.ne' d.ne'];field_simp [d.ne'];ring
     rw[o (b (false,false)),o (b (false,true)),o (b (true,false)),o (b (true,true))]
     have q:b (false,false)+b (false,true)+b (true,false)+b (true,true)=1:=by have h:=hb.2;rw[_b,Fintype.sum_bool]at h;simp only[Fintype.sum_bool]at h;linarith
     have b5:z7 b=negMulLog (b (false,false))+negMulLog (b (false,true))+negMulLog (b (true,false))+negMulLog (b (true,true)):=by unfold z7;rw[_b,Fintype.sum_bool];simp only[Fintype.sum_bool];ring
     rw[b5];have c3:negMulLog (b (false,false))+2*b (false,false)*log N+(negMulLog (b (false,true))+2*b (false,true)*log N)+(negMulLog (b (true,false))+2*b (true,false)*log N+(negMulLog (b (true,true))+2*b (true,true)*log N))=(negMulLog (b (false,false))+negMulLog (b (false,true))+negMulLog (b (true,false))+negMulLog (b (true,true)))+2*(b (false,false)+b (false,true)+b (true,false)+b (true,true))*log N:=by ring
     rw[<-A0,<-A0,<-A0,c3,q];ring
   simp_rw[b4,sum_const,E6,card_prod,_4,nsmul_eq_mul];push_cast;field_simp [d.ne'];rfl
 unfold yN;rw[b0,b3,a3];ring
end N2
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N0 N1 N2 Filter Topology
namespace N3
lemma wl {K A:Type*} [_T K] [_T A] {d:K->E} (e:zm d) {s:A->E} (h:zm s):z7 (fun g:K×A=>d g.1*s g.2)=z7 d+z7 s:=by rw[xJ d (fun _=>s) (fun _=>h),<-_i,e.2,B1]
lemma y8 {K A B:Type*} [_T K] [_T A] (d:K->E) (r:A->E) (g:A->B):push (fun s:K×A=>(s.1,g s.2)) (fun s=>d s.1*r s.2)=fun kb=>d kb.1*push g r kb.2:=by
 classical
 ext ⟨k,b⟩;dsimp only[push];rw[_b,_j]
 have h:∀k':K,∑a:A,(if (k',g a)=(k,b) then d k'*r a else 0)=
     if k'=k then ∑a:A,d k*(if g a=b then r a else 0) else 0:=fun k'=>by
   by_cases hk:k'=k
   . subst hk;rw[_X rfl]
     exact _a rfl fun a _=>by simp only[_t,true_and,mul_ite,B3]
   . rw[_Y hk];exact _f fun a _=>by simp[hk]
 simp_rw[h];exact z8 k _
lemma yq {A X d e:Type*} [_T A] [_T X] [_T d] [_T e] {P:A->E} (g:zm P) {W:X->d×e->E} (h:IsBC W) (f:A->X):zm (fun z:A×(d×e)=>P z.1*W (f z.1) z.2):=⟨fun z=>_p (g.1 _) (h.1 _ _),by
   rw[_b];simp_rw[<-_j,h.2,_V];exact g.2⟩
lemma vk {A B:Type*} [_T A] [_T B] (e:A ≃ B) {p:B->E} (d:zm p):zm (fun a=>p (e a)):=⟨fun _=>d.1 _,(_c e _ _ fun _=>rfl).trans d.2⟩
lemma qA {A B:Type*} [_T A] [_T B] {p:A->E} (e:zm p) {q:B->E} (g:zm q):zm (fun d:A×B=>p d.1*q d.2):=⟨fun _=>_p (e.1 _) (g.1 _),by
   rw[_b];simp_rw[<-_j,g.2,_V];exact e.2⟩
lemma tB {N:ℕ} (e:0 < N):zm (fun _:Fin N×Fin N=>(1:E)/((N:E)*(N:E))):=⟨fun _=>by positivity,by
   have d:(N:E)≠0:=(by positivity);simp only[sum_const,E6,card_prod,_4,nsmul_eq_mul]
   push_cast;field_simp [d]⟩
lemma vR {A B A' B':Type*} [_T A] [_T B] [_T A'] [_T B'] (d:A ≃ A') (e:B ≃ B') (p:A×B->E):yN (push (_K d e) p)=yN p:=by
 unfold yN;rw[zb]
 have g:push Prod.fst (push (_K d e) p)=push d (push Prod.fst p):=by simp only[z6];rfl
 have h:push Prod.snd (push (_K d e) p)=push e (push Prod.snd p):=by simp only[z6];rfl
 rw[g,h,zb,zb]
lemma uZ {A B C A' B' C':Type*} [_T A] [_T B] [_T C] [_T A'] [_T B'] [_T C'] (e:A ≃ A') (g:B ≃ B') (d:C ≃ C') (p:A×B×C->E):y6 (push (_K e (_K g d)) p)=y6 p:=by
 unfold y6;rw[zb];have h:push (fun t:A'×B'×C'=>(t.1,t.2.2)) (push (_K e (_K g d)) p)=push (_K e d) (push (fun t:A×B×C=>(t.1,t.2.2)) p):=by simp only[z6];rfl
 have i:push (fun t:A'×B'×C'=>(t.2.1,t.2.2)) (push (_K e (_K g d)) p)=push (_K g d) (push (fun t:A×B×C=>(t.2.1,t.2.2)) p):=(by simp only[z6];rfl);have j:push (fun t:A'×B'×C'=>t.2.2) (push (_K e (_K g d)) p)=push d (push (fun t:A×B×C=>t.2.2) p):=(by simp only[z6];rfl);rw[h,i,j,zb,zb,zb]
lemma ym {Q U V X g h Q' U' V' X' d e:Type*} [_T Q] [_T U] [_T V] [_T X] [_T g] [_T h] [_T Q'] [_T U'] [_T V'] [_T X'] [_T d] [_T e] (m:Q ≃ Q') (n:U ≃ U') (o:V ≃ V') (u:X ≃ X') (i:g ≃ d) (j:h ≃ e) (P:Q×U×V×X->E) (W:X->g×h->E):
   let P':Q'×U'×V'×X'->E:=fun t=>P (m.symm t.1,n.symm t.2.1,o.symm t.2.2.1,u.symm t.2.2.2);let W':X'->d×e->E:=fun x y=>W (u.symm x) (i.symm y.1,j.symm y.2)
   zc P' W'=zc P W:=by
 intro P' W';let r:=_K m (_K n (_K o u));let q:=_K r (_K i j);have a0:P'=push r P:=by ext t;rw[zi];rfl
 have v:(fun z:(Q'×U'×V'×X')×(d×e)=>P' z.1*W' z.1.2.2.2 z.2)=push q (fun z:(Q×U×V×X)×(g×h)=>P z.1*W z.1.2.2.2 z.2):=by ext z;rw[zi];rfl
 unfold zc;dsimp only;rw[v,a0]
 have h1:push (fun z:(Q'×U'×V'×X')×(d×e)=>((z.1.1,z.1.2.1),z.2.1))
     (push q (fun z=>P z.1*W z.1.2.2.2 z.2))=push (_K (_K m n) i)
       (push (fun z:(Q×U×V×X)×(g×h)=>((z.1.1,z.1.2.1),z.2.1))
         (fun z=>P z.1*W z.1.2.2.2 z.2)):=by simp only[z6];rfl
 have h2:push (fun z:(Q'×U'×V'×X')×(d×e)=>(z.1.2.2.1,z.2.2,z.1.1))
     (push q (fun z=>P z.1*W z.1.2.2.2 z.2))=push (_K o (_K j m))
       (push (fun z:(Q×U×V×X)×(g×h)=>(z.1.2.2.1,z.2.2,z.1.1))
         (fun z=>P z.1*W z.1.2.2.2 z.2)):=by simp only[z6];rfl
 have h3:push (fun t:Q'×U'×V'×X'=>(t.2.1,t.2.2.1,t.1)) (push r P)=push (_K n (_K o m))
       (push (fun t:Q×U×V×X=>(t.2.1,t.2.2.1,t.1)) P):=by simp only[z6];rfl
 rw[h1,h2,h3,vR,uZ,uZ]
lemma yL {Q U V X g h Q' U' V' X' d e:Type*} [_T Q] [_T U] [_T V] [_T X] [_T g] [_T h] [_T Q'] [_T U'] [_T V'] [_T X'] [_T d] [_T e] (n:Q ≃ Q') (o:U ≃ U') (q:V ≃ V') (m:X ≃ X') (i:g ≃ d) (j:h ≃ e) (P:Q×U×V×X->E) (W:X->g×h->E):
   let P':Q'×U'×V'×X'->E:=fun t=>P (n.symm t.1,o.symm t.2.1,q.symm t.2.2.1,m.symm t.2.2.2);let W':X'->d×e->E:=fun x y=>W (m.symm x) (i.symm y.1,j.symm y.2)
   zl P' W'=zl P W:=by
 intro P' W';rw[zk P' W',zk P W]
 exact ym n q o m j i
   (fun t=>P (t.1,t.2.2.1,t.2.1,t.2.2.2)) (fun x y=>W x (y.2,y.1))
lemma vp {A K R B C:Type*} [_T A] [_T K] [_T R] [_T B] [_T C] {j:K->E} (i:zm j) {r:R->E} (o:zm r) (d:A ≃ K×R) (p:A->E) (n:p=push d.symm (fun s=>j s.1*r s.2)) (e:C ≃ K×B) (f:A->C) (g:R->B) (h:∀s,e (f (d.symm s))=(s.1,g s.2)):z7 (push f p)=z7 j+z7 (push g r):=by rw[<-zb e,n,z6,z6];have m:(⇑e ∘ f) ∘ ⇑d.symm=fun s:K×R=>(s.1,g s.2):=funext h;rw[m,y8];exact wl i (zg _ o)
lemma vo {U V Q K:Type*} [_T U] [_T V] [_T Q] [_T K] {r:U×V×Q->E} (i:zm r) {g:K->E} (e:zm g):y6 (fun t:U×V×(Q×K)=>g t.2.2.2*r (t.1,t.2.1,t.2.2.1))=y6 r:=by
 let p:U×V×(Q×K)->E:=fun t=>g t.2.2.2*r (t.1,t.2.1,t.2.2.1);let h:(U×V×(Q×K)) ≃ (K×(U×V×Q)):=⟨fun t=>(t.2.2.2,(t.1,t.2.1,t.2.2.1)),fun s=>(s.2.1,s.2.2.1,(s.2.2.2,s.1)),fun _=>rfl,fun _=>rfl⟩
 have d:p=push h.symm (fun s:K×(U×V×Q)=>g s.1*r s.2):=by ext t;rw[zi];rfl
 have j:z7 p=z7 g+z7 r:=by rw[d,zb];exact wl e i
 have m:=vp e i h p d
   ⟨fun x:U×(Q×K)=>(x.2.2,(x.1,x.2.1)),fun y=>(y.2.1,(y.2.2,y.1)),fun _=>rfl,fun _=>rfl⟩
   (fun t=>(t.1,t.2.2)) (fun t=>(t.1,t.2.2)) fun _=>rfl
 have n:=vp e i h p d
   ⟨fun x:V×(Q×K)=>(x.2.2,(x.1,x.2.1)),fun y=>(y.2.1,(y.2.2,y.1)),fun _=>rfl,fun _=>rfl⟩
   (fun t=>(t.2.1,t.2.2)) (fun t=>(t.2.1,t.2.2)) fun _=>rfl
 have o:=vp e i h p d (_J Q K)
   (fun t=>t.2.2) (fun t=>t.2.2) fun _=>rfl
 unfold y6
 change z7 (push (fun t=>(t.1,t.2.2)) p)+z7 (push (fun t=>(t.2.1,t.2.2)) p) -
   z7 p-z7 (push (fun t=>t.2.2) p)=_
 rw[j,m,n,o];ring
lemma tJ {Q K U V X h d:Type} [_T Q] [_T K] [_T U] [_T V] [_T X] [_T h] [_T d] {P:Q×U×V×X->E} (hP:zm P) {j:K->E} (m:zm j) {W:X->h×d->E} (hW:IsBC W):
   let P':(Q×K)×U×V×X->E:=fun t=>j t.1.2*P (t.1.1,t.2.1,t.2.2.1,t.2.2.2)
   zc P' W=zc P W:=by
 classical
 intro P';let J:(Q×U×V×X)×(h×d)->E:=fun z=>P z.1*W z.1.2.2.2 z.2;have hJ:zm J:=yq hP hW (fun t=>t.2.2.2);let J':((Q×K)×U×V×X)×(h×d)->E:=fun z=>P' z.1*W z.1.2.2.2 z.2;let eP:((Q×K)×U×V×X) ≃ (K×(Q×U×V×X)):=⟨fun t=>(t.1.2,(t.1.1,t.2.1,t.2.2.1,t.2.2.2)),fun s=>((s.2.1,s.1),s.2.2.1,s.2.2.2.1,s.2.2.2.2),fun _=>rfl,fun _=>rfl⟩;let o:(((Q×K)×U×V×X)×(h×d)) ≃ (K×((Q×U×V×X)×(h×d))):=⟨fun z=>(z.1.1.2,((z.1.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2),z.2)),fun s=>(((s.2.1.1,s.1),s.2.1.2.1,s.2.1.2.2.1,s.2.1.2.2.2),s.2.2),fun _=>rfl,fun _=>rfl⟩;have a2:P'=push eP.symm (fun s=>j s.1*P s.2):=by ext t;rw[zi];rfl
 have a1:J'=push o.symm (fun s=>j s.1*J s.2):=by ext z;rw[zi];dsimp only[P',J,J',o,Equiv.symm_symm,Equiv.coe_fn_mk];ring
 have i:∀{B:Type} (g:(Q×U×V×X)×(h×d)->B),push (fun z:((Q×K)×U×V×X)×(h×d)=>(z.1.1.2,g (o z).2)) J'=fun kb=>j kb.1*push g J kb.2:=fun g=>by rw[a1,z6];exact y8 j J g
 have a3:yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) J')=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) J):=by
   unfold yN;simp only[z6];dsimp only[Function.comp_def]
   have e1:z7 (push (fun z:((Q×K)×U×V×X)×(h×d)=>((z.1.1.1,z.1.1.2),z.1.2.1)) J')=z7 j+z7 (push (fun z:(Q×U×V×X)×(h×d)=>(z.1.1,z.1.2.1)) J):=by let e:((Q×K)×U) ≃ (K×(Q×U)):=⟨fun x=>(x.1.2,(x.1.1,x.2)),fun y=>((y.2.1,y.1),y.2.2),fun _=>rfl,fun _=>rfl⟩;rw[<-zb e,z6];exact (i (fun z=>(z.1.1,z.1.2.1)) ▸ wl m (zg _ hJ))
   have e2:z7 (push (fun z:((Q×K)×U×V×X)×(h×d)=>(((z.1.1.1,z.1.1.2),z.1.2.1),z.2.1)) J')=z7 j+z7 (push (fun z:(Q×U×V×X)×(h×d)=>((z.1.1,z.1.2.1),z.2.1)) J):=by let e:(((Q×K)×U)×h) ≃ (K×((Q×U)×h)):=⟨fun x=>(x.1.1.2,((x.1.1.1,x.1.2),x.2)),fun y=>(((y.2.1.1,y.1),y.2.1.2),y.2.2),fun _=>rfl,fun _=>rfl⟩;rw[<-zb e,z6];exact (i (fun z=>((z.1.1,z.1.2.1),z.2.1)) ▸ wl m (zg _ hJ))
   have e3:push (fun z:((Q×K)×U×V×X)×(h×d)=>z.2.1) J'=push (fun z:(Q×U×V×X)×(h×d)=>z.2.1) J:=by
     have hc:push (fun z:((Q×K)×U×V×X)×(h×d)=>z.2.1) J'=push Prod.snd (push (fun z=>(z.1.1.2,(o z).2.2.1)) J'):=(by rw[z6];rfl);rw[hc,i (fun z=>z.2.1)];ext b;rw[xj];dsimp only;rw[<-_i,m.2,B1]
   rw[e1,e2,e3];ring
 have r:y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J')=y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J):=by
   let e:(V×d×(Q×K)) ≃ (K×(V×d×Q)):=⟨fun x=>(x.2.2.2,(x.1,x.2.1,x.2.2.1)),fun y=>(y.2.1,y.2.2.1,(y.2.2.2,y.1)),fun _=>rfl,fun _=>rfl⟩
   have a0:push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J'=fun t:V×d×(Q×K)=>j t.2.2.2*push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J (t.1,t.2.1,t.2.2.1):=by
     ext ⟨v,y2,q,k⟩;have h1:=congrFun (i (fun z=>(z.1.2.2.1,z.2.2,z.1.1))) (k,(v,y2,q));have h2:push (fun z=>(z.1.1.2,(o z).2.1.2.2.1,(o z).2.2.2,(o z).2.1.1)) J'=push e (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J'):=by rw[z6];rfl
     rw[h2,zi]at h1;exact h1
   rw[a0];exact vo (zg _ hJ) m
 have n:y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P')=y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P):=by
   let e:(U×V×(Q×K)) ≃ (K×(U×V×Q)):=⟨fun x=>(x.2.2.2,(x.1,x.2.1,x.2.2.1)),fun y=>(y.2.1,y.2.2.1,(y.2.2.2,y.1)),fun _=>rfl,fun _=>rfl⟩
   have a0:push (fun t=>(t.2.1,t.2.2.1,t.1)) P'=fun t:U×V×(Q×K)=>j t.2.2.2*push (fun t=>(t.2.1,t.2.2.1,t.1)) P (t.1,t.2.1,t.2.2.1):=by
     ext ⟨u,v,q,k⟩
     have h1:push e (push (fun t=>(t.2.1,t.2.2.1,t.1)) P') (k,(u,v,q))=j k*push (fun t=>(t.2.1,t.2.2.1,t.1)) P (u,v,q):=by rw[a2,z6,z6];exact congrFun (y8 j P (fun t=>(t.2.1,t.2.2.1,t.1))) (k,(u,v,q))
     rw[zi]at h1;exact h1
   rw[a0];exact vo (zg _ hP) m
 unfold zc;dsimp only;exact congrArg₂ (·-·) (congrArg₂ (·+·) a3 r) n
noncomputable def zE {Q U V X:Type*} (Pseed:Q×U×V×(X×X)->E) (N:ℕ):(Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N))->E:=fun t=>
   if t.1.2.1=t.2.2.2.1.2/\t.1.2.2=t.2.2.2.2.2 then
     Pseed (t.1.1,t.2.1,t.2.2.1,(t.2.2.2.1.1,t.2.2.2.2.1))/((N:E)*(N:E))
   else 0
lemma yk {Q U V X:Type*} [_T Q] [_T U] [_T V] [_T X] (Pseed:Q×U×V×(X×X)->E) (N:ℕ):zE Pseed N=push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=> ((s.2.1,s.1),s.2.2.1,s.2.2.2.1,((s.2.2.2.2.1,s.1.1),(s.2.2.2.2.2,s.1.2)))) (fun s=>(1/((N:E)*(N:E)))*Pseed s.2):=by
 classical
 ext ⟨⟨q,k1,k2⟩,u,v,⟨x1,j1⟩,⟨x2,j2⟩⟩;dsimp only[zE,push]
 by_cases h:k1=j1/\k2=j2
 . rcases h with ⟨rfl,rfl⟩;rw[_X ⟨rfl,rfl⟩,Finset.sum_eq_single ((k1,k2),(q,u,v,(x1,x2)))]
   . simp;ring
   . intro s _ hs;rw[_Y];intro heq;apply hs;rcases s with ⟨⟨a1,a2⟩,⟨sq,su,sv,⟨sx1,sx2⟩⟩⟩;simp only[_t]at heq;rcases heq with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨rfl,_⟩,⟨rfl,_⟩⟩;rfl
   . intro h;exact (h (_S _)).elim
 . rw[_Y h];symm;refine _f fun s _=>?_;rw[_Y];intro heq;apply h;rcases s with ⟨⟨a1,a2⟩,⟨sq,su,sv,⟨sx1,sx2⟩⟩⟩;simp only[_t]at heq;exact⟨heq.1.2.1.symm.trans heq.2.2.2.1.2,heq.1.2.2.symm.trans heq.2.2.2.2.2⟩
lemma wF {Q U V X:Type*} [_T Q] [_T U] [_T V] [_T X] {Pseed:Q×U×V×(X×X)->E} (e:zm Pseed) {N:ℕ} (d:0 < N):zm (zE Pseed N):=by rw[yk];exact zg _ (qA (tB d) e)
lemma qc {A B X Y:Type*} [_T A] [_T Y] (P:A->E) (W:X->Y->E) (f:A->B) (d:B->X):push (fun z:A×Y=>(f z.1,z.2)) (fun z=>P z.1*W (d (f z.1)) z.2)=fun z:B×Y=>push f P z.1*W (d z.1) z.2:=by
 classical
 ext ⟨b,y⟩;dsimp only[push];rw[_b,_i];refine _a rfl fun a _=>?_
 rw[Finset.sum_eq_single y (fun y' _ hy=>by simp[hy]) (fun h=>(h (_S _)).elim)]
 by_cases h:f a=b
 . subst h;simp
 . simp[h]
lemma vr {X d g:Type} [_T X] [C7 X] [_T d] [_T g] (W:X->d×g->E) (N:ℕ) (s:Option X) (x:X×Fin N) (o:(g ⊕ Option (Fin N))×(d ⊕ Option (Fin N))):zq W N s x (o.2,o.1)=zq (fun x y=>W x (y.2,y.1)) N s x o:=by
 classical
 rcases o with ⟨o2,o1⟩;cases s with
 | none=>
   dsimp only[zq,push]
   exact _c (_J d g) _ _ fun ⟨y1,y2⟩=>by
     by_cases h:(Sum.inl y1,Sum.inl y2)=(o1,o2)
     . rcases Prod.mk.inj h with ⟨rfl,rfl⟩;simp
     . have m:(Sum.inl y2,Sum.inl y1)≠(o2,o1):=fun e=>h (_v (Prod.mk.inj e).2 (Prod.mk.inj e).1);simp[h,m]
 | some i=>
   dsimp only[zq,push]
   exact _c (_J (Option (Fin N)) (Option (Fin N))) _ _ fun ⟨a,b⟩=>by
     by_cases h:(Sum.inr a,Sum.inr b)=(o1,o2)
     . rcases Prod.mk.inj h with ⟨rfl,rfl⟩;simp only[Equiv.prodComm_apply,Prod.swap_prod_mk,↓reduceIte]
       by_cases hab:(a,b)=(if x.1=i then some x.2 else none,if x.1=i then some x.2 else none)
       . rcases Prod.mk.inj hab with ⟨h1,h2⟩;simp[h1,h2]
       . have j:(b,a)≠(if x.1=i then some x.2 else none,if x.1=i then some x.2 else none):=fun e=>hab (_v (Prod.mk.inj e).2 (Prod.mk.inj e).1);simp[hab,j]
     . have m:(Sum.inr b,Sum.inr a)≠(o2,o1):=fun e=>h (_v (Prod.mk.inj e).2 (Prod.mk.inj e).1);simp[h,m]
lemma rH {A X d e B C:Type*} [_T A] [_T d] [_T e] {P:A->E} {W:X->d×e->E} (m:IsBC W) (i:A->X) (g:A->B) (h:d×e->C) (f:X->C) (n:∀x y,W x y≠0->h y=f x):push (fun z:A×(d×e)=>(g z.1,h z.2)) (fun z=>P z.1*W (i z.1) z.2)=push (fun a:A=>(g a,f (i a))) P:=by
 classical
 ext ⟨b,c⟩;dsimp only[push];rw[_b];refine _a rfl fun a _=>?_
 have j:∀y,(if (g a,h y)=(b,c) then P a*W (i a) y else 0)=
     if (g a,f (i a))=(b,c) then P a*W (i a) y else 0:=fun y=>by
   by_cases hw:W (i a) y=0
   . simp[hw]
   . rw[n _ _ hw]
 simp_rw[j];split_ifs
 . rw[<-_j,m.2,_V]
 . exact _E
lemma wQ {Q U V X d g:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T d] [C7 d] [_T g] [C7 g] {W:X->d×g->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {Pseed:Q×U×V×(X×X)->E} (hP:zm Pseed):
   let O1:=d ⊕ Option (Fin N);let O2:=g ⊕ Option (Fin N);let Wst2_nn:(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun x o=>zq W N none x.1 (o.1.1,o.2.1)*zq W N none x.2 (o.1.2,o.2.2)
   zc (zE Pseed N) Wst2_nn=zc Pseed (zA W):=by
 classical
 intro O1 O2 Wst2_nn;let pK:Fin N×Fin N->E:=fun _=>1/((N:E)*(N:E));have v:zm pK:=tB hN
 have q:Wst2_nn=fun x o=>push (fun y:(d×d)×(g×g)=>((Sum.inl y.1.1,Sum.inl y.1.2),(Sum.inl y.2.1,Sum.inl y.2.2)))
       (zA W (x.1.1,x.2.1)) o:=by
   ext ⟨⟨x1,k1⟩,⟨x2,k2⟩⟩ ⟨⟨o1a,o1b⟩,⟨o2a,o2b⟩⟩;dsimp only[Wst2_nn,zq,zA,push];rw[_i];simp_rw[_j];symm
   rw[_c (E9 d d g g) _
       (fun p:(d×g)×(d×g)=>if ((Sum.inl p.1.1,Sum.inl p.2.1),(Sum.inl p.1.2,Sum.inl p.2.2))=((o1a,o1b),(o2a,o2b)) then W x1 p.1*W x2 p.2 else 0)
       (fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>by dsimp only[E9,Equiv.coe_fn_mk];split_ifs <;> simp_all),_b]
   refine _a rfl fun y1 _=>_a rfl fun y2 _=>?_
   by_cases h1:(Sum.inl y1.1,Sum.inl y1.2)=(o1a,o2a)
   . rcases Prod.mk.inj h1 with ⟨rfl,rfl⟩
     by_cases h2:(Sum.inl y2.1,Sum.inl y2.2)=(o1b,o2b)
     . rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩;simp
     . have n:(((Sum.inl y1.1,Sum.inl y2.1),(Sum.inl y1.2,Sum.inl y2.2)):(O1×O1)×(O2×O2))≠ ((Sum.inl y1.1,o1b),(Sum.inl y1.2,o2b)):=fun e=>h2 (_v (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj (Prod.mk.inj e).2).2);simp[h2,n]
   . have n:((Sum.inl y1.1,Sum.inl y2.1),(Sum.inl y1.2,Sum.inl y2.2))≠((o1a,o1b),(o2a,o2b)):=fun e=>h1 (_v (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj (Prod.mk.inj e).2).1);simp[h1,n]
 rw[q]
 have m:=yv (zE Pseed N) (fun x:(X×Fin N)×(X×Fin N)=>zA W (x.1.1,x.2.1))
   (fun y:d×d=>(Sum.inl y.1,Sum.inl y.2):d×d->O1×O1)
   (fun y:g×g=>(Sum.inl y.1,Sum.inl y.2):g×g->O2×O2)
   (fun _ _ h=>_v (Sum.inl.inj (_u Prod.fst h)) (Sum.inl.inj (_u Prod.snd h)))
   (fun _ _ h=>_v (Sum.inl.inj (_u Prod.fst h)) (Sum.inl.inj (_u Prod.snd h)))
 dsimp only at m;rw[m];let Pbase:(Q×(Fin N×Fin N))×U×V×(X×X)->E:=fun t=>pK t.1.2*Pseed (t.1.1,t.2.1,t.2.2.1,t.2.2.2);let fX:(Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N))->(Q×(Fin N×Fin N))×U×V×(X×X):=fun t=>(t.1,t.2.1,t.2.2.1,(t.2.2.2.1.1,t.2.2.2.2.1))
 have i:push fX (zE Pseed N)=Pbase:=by rw[yk,z6];let e:((Fin N×Fin N)×(Q×U×V×(X×X))) ≃ ((Q×(Fin N×Fin N))×U×V×(X×X)):=⟨fun s=>((s.2.1,s.1),s.2.2.1,s.2.2.2.1,s.2.2.2.2),fun t=>(t.1.2,(t.1.1,t.2.1,t.2.2.1,t.2.2.2)),fun _=>rfl,fun _=>rfl⟩;ext t;change push e _ t=_;rw[zi];rfl
 have j:zc (zE Pseed N) (fun x:(X×Fin N)×(X×Fin N)=>zA W (x.1.1,x.2.1))=zc Pbase (zA W):=by
   unfold zc;dsimp only;have u:=qc (zE Pseed N) (zA W) fX (fun t=>t.2.2.2);rw[i]at u
   have hA:push (fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((d×d)×(g×g))=>((z.1.1,z.1.2.1),z.2.1)) (fun z=>zE Pseed N z.1*zA W (z.1.2.2.2.1.1,z.1.2.2.2.2.1) z.2)=push (fun z:((Q×(Fin N×Fin N))×U×V×(X×X))×((d×d)×(g×g))=>((z.1.1,z.1.2.1),z.2.1)) (fun z=>Pbase z.1*zA W z.1.2.2.2 z.2):=by rw[<-u,z6];rfl
   have hB:push (fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((d×d)×(g×g))=>(z.1.2.2.1,z.2.2,z.1.1)) (fun z=>zE Pseed N z.1*zA W (z.1.2.2.2.1.1,z.1.2.2.2.2.1) z.2)=push (fun z:((Q×(Fin N×Fin N))×U×V×(X×X))×((d×d)×(g×g))=>(z.1.2.2.1,z.2.2,z.1.1)) (fun z=>Pbase z.1*zA W z.1.2.2.2 z.2):=by rw[<-u,z6];rfl
   have r:push (fun t=>(t.2.1,t.2.2.1,t.1)) (zE Pseed N)=push (fun t=>(t.2.1,t.2.2.1,t.1)) Pbase:=(by rw[<-i,z6];rfl);rw[hA,hB,r]
 rw[j];exact tJ hP v (qz hW)
lemma tj {Q U V X d e:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T d] [C7 d] [_T e] [C7 e] {W:X->d×e->E} (m:IsBC W) {N:ℕ} (n:0 < N) {Pseed:Q×U×V×(X×X)->E} (q:zm Pseed):
   let O1:=d ⊕ Option (Fin N);let O2:=e ⊕ Option (Fin N);let Wst2_nn:(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun x o=>zq W N none x.1 (o.1.1,o.2.1)*zq W N none x.2 (o.1.2,o.2.2)
   zc (zE Pseed N) Wst2_nn=zc Pseed (zA W)/\zl (zE Pseed N) Wst2_nn=zl Pseed (zA W):=by
 classical
 intro O1 O2 Wst2_nn;refine⟨wQ m n q,?_⟩;rw[zk,zk];let j:(Q×V×U×(X×X)) ≃ (Q×U×V×(X×X)):=⟨fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun _=>rfl,fun _=>rfl⟩;let Pswap:Q×V×U×(X×X)->E:=fun t=>Pseed (j t);have g:zm Pswap:=vk j q;let Wswap:X->e×d->E:=fun x y=>W x (y.2,y.1);have h:IsBC Wswap:=⟨fun x y=>m.1 x (y.2,y.1),fun x=>(_c (_J e d) _ _ fun _=>rfl).trans (m.2 x)⟩
 have i:(fun x (o:(O2×O2)×(O1×O1))=>Wst2_nn x (o.2,o.1))=fun x o=>zq Wswap N none x.1 (o.1.1,o.2.1)*zq Wswap N none x.2 (o.1.2,o.2.2):=by ext x ⟨⟨o2a,o2b⟩,⟨o1a,o1b⟩⟩;dsimp only[Wst2_nn];rw[vr W N none x.1 (o2a,o1a),vr W N none x.2 (o2b,o1b)]
 change zc (zE Pswap N) (fun x o=>Wst2_nn x (o.2,o.1))=zc Pswap (zA Wswap);rw[i];exact wQ h n g
lemma xK {X Y A B:Type} [_T X] [_T Y] [_T A] [_T B] {p:X×Y->E} (u:zm p) (f1:X->A) (f2:Y->B):yN (push (fun z:X×Y=>(f1 z.1,f2 z.2)) p)<=yN p:=by
 let n:(A×X)×Y->E:=push (fun z:X×Y=>((f1 z.1,z.1),z.2)) p
 have d:yN n=yN p:=by
   unfold yN;dsimp only[n];simp only[z6]
   rw[xV (fun z:X×Y=>((f1 z.1,z.1),z.2))
       (fun ⟨_,_⟩ ⟨_,_⟩ h=>by simp only[_t]at h;exact _v h.1.2 h.2)]
   have v:push (Prod.fst ∘ fun z:X×Y=>((f1 z.1,z.1),z.2)) p=push (fun x=>(f1 x,x)) (push Prod.fst p):=by
     conv_rhs=>rw[z6]
     rfl
   rw[v,xV (fun x=>(f1 x,x)) (fun _ _ h=>_u Prod.snd h)];rfl
 have g:yN (push (fun z:X×Y=>(f1 z.1,z.2)) p)<=yN p:=by rw[<-d];have q:zm n:=zg _ u;have h:=wh q;dsimp only[n]at h ⊢;rw[z6]at h;exact h
 let j:=push (fun z:X×Y=>(f1 z.1,z.2)) p;let o:A×(B×Y)->E:=push (fun z:A×Y=>(z.1,(f2 z.2,z.2))) j
 have e:yN o=yN j:=by
   unfold yN;dsimp only[o];simp only[z6]
   rw[xV (fun z:A×Y=>(z.1,(f2 z.2,z.2)))
       (fun ⟨_,_⟩ ⟨_,_⟩ h=>by simp only[_t]at h;exact _v h.1 h.2.2)]
   have h2:push (Prod.snd ∘ fun z:A×Y=>(z.1,(f2 z.2,z.2))) j=push (fun y=>(f2 y,y)) (push Prod.snd j):=by
     conv_rhs=>rw[z6]
     rfl
   rw[h2,xV (fun y=>(f2 y,y)) (fun _ _ h=>_u Prod.snd h)];rfl
 have i:yN (push (fun z:A×Y=>(z.1,f2 z.2)) j)<=yN j:=by rw[<-e];have r:zm o:=zg _ (zg _ u);have h:=vY r;dsimp only[o]at h ⊢;rw[z6]at h;exact h
 have m:push (fun z:X×Y=>(f1 z.1,f2 z.2)) p=push (fun z:A×Y=>(z.1,f2 z.2)) j:=by dsimp only[j];rw[z6];rfl
 rw[m];exact i.trans g
lemma uE {X d e:Type} [_T X] [C7 X] [_T d] [_T e] {W:X->d×e->E} (g:IsBC W) (N:ℕ) (s:Option X×Option X):
   let O1:=d ⊕ Option (Fin N);let O2:=e ⊕ Option (Fin N)
   IsBC (fun (x:(X×Fin N)×(X×Fin N)) (o:(O1×O1)×(O2×O2))=>zq W N s.1 x.1 (o.1.1,o.2.1)*zq W N s.2 x.2 (o.1.2,o.2.2)):=by
 intro O1 O2;refine⟨fun _ _=>_p ((y7 g N s.1).1 _ _) ((y7 g N s.2).1 _ _),fun x=>?_⟩;dsimp only
 rw[_c (E9 O1 O1 O2 O2)
     (fun y:(O1×O1)×(O2×O2)=>zq W N s.1 x.1 (y.1.1,y.2.1)*zq W N s.2 x.2 (y.1.2,y.2.2))
     (fun p=>zq W N s.1 x.1 p.1*zq W N s.2 x.2 p.2) (fun _=>rfl),_b]
 have h:∀y1:O1×O2,∑y2:O1×O2,zq W N s.1 x.1 y1*zq W N s.2 x.2 y2=zq W N s.1 x.1 y1:=fun _=>by rw[<-_j,(y7 g N s.2).2,_V]
 simp_rw[h];exact (y7 g N s.1).2 x.1
lemma xi {X d g:Type} [_T X] [C7 X] [_T d] [_T g] (W:X->d×g->E) (N:ℕ) (i:X) (x:X×Fin N) (m:d ⊕ Option (Fin N)) (n:g ⊕ Option (Fin N)) (h:zq W N (some i) x (m,n)≠0):m=Sum.inr (if x.1=i then some x.2 else none)/\n=Sum.inr (if x.1=i then some x.2 else none):=by
 dsimp only[zq,push]at h;by_contra hbad;apply h
 exact _f fun oo _=>by
   by_cases hoo:oo=(if x.1=i then some x.2 else none,if x.1=i then some x.2 else none)
   . subst hoo;have j:(Sum.inr (if x.1=i then some x.2 else none),Sum.inr (if x.1=i then some x.2 else none))≠(m,n):=fun e=>hbad ⟨(_u Prod.fst e).symm,(_u Prod.snd e).symm⟩;simp[j]
   . simp[hoo]
lemma wi {Q U V X i m:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T i] [C7 i] [_T m] [C7 m] {W:X->i×m->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {Pseed:Q×U×V×(X×X)->E} (hP:zm Pseed) (j:X):
   let O1:=i ⊕ Option (Fin N);let O2:=m ⊕ Option (Fin N);let Wst2:Option X×Option X->(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun s x o=>zq W N s.1 x.1 (o.1.1,o.2.1)*zq W N s.2 x.2 (o.1.2,o.2.2);let Js:=fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))=>zE Pseed N z.1*Wst2 (none,some j) z.1.2.2.2 z.2;let v:=push Prod.snd (push (fun t:Q×U×V×(X×X)=>t.2.2.2) Pseed)
   v j*log N<=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) Js)/\v j*log N<=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) Js):=by
 classical
 intro O1 O2 Wst2 Js v;have a0:zm Js:=yq (wF hP hN) (uE hW N _) (fun t=>t.2.2.2);let n:Fin N×Option (Fin N)->E:=push (fun r:X×Fin N=>(r.2,if r.1=j then some r.2 else none)) (fun r=>v r.1/(N:E));have u:yN n=v j*log N:=vZ hN (zg _ (zg _ hP)) j
 have g:∀(q:((O1×O1)×(O2×O2))->Option (Fin N)),(∀(x:(X×Fin N)×(X×Fin N)) (o:(O1×O1)×(O2×O2)),Wst2 (none,some j) x o≠0->q o=if x.2.1=j then some x.2.2 else none)->push (fun z=>(z.1.1.2.2,q z.2)) Js=n:=fun q hsupp=>by
   have a1:IsBC (Wst2 (none,some j)):=uE hW N _;dsimp only[Js]
   rw[rH (P:=zE Pseed N) a1 (fun t=>t.2.2.2) (fun t=>t.1.2.2) q
       (fun x=>if x.2.1=j then some x.2.2 else none) hsupp,yk,z6]
   have y:push ((fun a:(Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N))=>(a.1.2.2,if a.2.2.2.2.1=j then some a.2.2.2.2.2 else none)) ∘
       fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>((s.2.1,s.1),s.2.2.1,s.2.2.2.1,((s.2.2.2.2.1,s.1.1),(s.2.2.2.2.2,s.1.2))))
       (fun s=>(1/((N:E)*(N:E)))*Pseed s.2)=push (fun r:X×Fin N=>(r.2,if r.1=j then some r.2 else none))
         (push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>(s.2.2.2.2.2,s.1.2))
           (fun s=>(1/((N:E)*(N:E)))*Pseed s.2)):=by rw[z6];rfl
   rw[y];congr 1;ext ⟨x2,k2⟩
   have hm:push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>(s.2.2.2.2.2,s.1.2))
       (fun s=>(1/((N:E)*(N:E)))*Pseed s.2) (x2,k2)=push (fun kx:(Fin N×Fin N)×X=>(kx.2,kx.1.2))
         (push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>(s.1,s.2.2.2.2.2))
           (fun s=>(1/((N:E)*(N:E)))*Pseed s.2)) (x2,k2):=by rw[z6];rfl
   rw[hm,y8 (fun _:Fin N×Fin N=>1/((N:E)*(N:E))) Pseed (fun t:Q×U×V×(X×X)=>t.2.2.2.2)];dsimp only[push];rw[_b,_b];dsimp only
   have a2:push (fun t:Q×U×V×(X×X)=>t.2.2.2.2) Pseed x2=v x2:=by dsimp only[v];rw[z6];rfl
   trans ∑_k1:Fin N,(1/((N:E)*(N:E))*v x2)
   . refine _a rfl fun _ _=>?_
     rw[Finset.sum_eq_single k2 (fun b _ hb=>_f fun _ _=>by simp[hb])
         (fun h=>(h (_S _)).elim)]
     rw[Finset.sum_eq_single x2 (fun b _ hb=>by simp[hb]) (fun h=>(h (_S _)).elim)]
     simp only[↓reduceIte];exact _u _ a2
   . simp only[sum_const,E6,_4,nsmul_eq_mul];have a3:(N:E)≠0:=by positivity
     field_simp [a3]
 let d:O1×O1->Option (Fin N):=fun o=>match o.2 with | Sum.inl _=>none | Sum.inr a=>a
 let e:O2×O2->Option (Fin N):=fun o=>match o.2 with | Sum.inl _=>none | Sum.inr a=>a
 have h1:push (fun z=>(z.1.1.2.2,d z.2.1)) Js=n:=g (fun o=>d o.1) fun x o h=>by
     dsimp only[d];rw[(xi W N j x.2 o.1.2 o.2.2 (right_ne_zero_of_mul h)).1]
 have h2:push (fun z=>(z.1.1.2.2,e z.2.2)) Js=n:=g (fun o=>e o.2) fun x o h=>by
     dsimp only[e];rw[(xi W N j x.2 o.1.2 o.2.2 (right_ne_zero_of_mul h)).2]
 constructor
 . rw[<-u,<-h1]
   have h:=xK (zg (fun z=>((z.1.1,z.1.2.1),z.2.1)) a0)
     (fun x:(Q×(Fin N×Fin N))×U=>x.1.2.2) d;rw[z6]at h;exact h
 . rw[<-u,<-h2]
   have h:=xK (zg (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) a0)
     (fun x:(Q×(Fin N×Fin N))×V=>x.1.2.2) e;rw[z6]at h;exact h
lemma us {Q U V X e g:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T e] [C7 e] [_T g] [C7 g] {W:X->e×g->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {Pseed:Q×U×V×(X×X)->E} (hP:zm Pseed) (i:X):
   let O1:=e ⊕ Option (Fin N);let O2:=g ⊕ Option (Fin N);let Wst2:Option X×Option X->(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun s x o=>zq W N s.1 x.1 (o.1.1,o.2.1)*zq W N s.2 x.2 (o.1.2,o.2.2);let Js:=fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))=>zE Pseed N z.1*Wst2 (some i,none) z.1.2.2.2 z.2;let p1:=push Prod.fst (push (fun t:Q×U×V×(X×X)=>t.2.2.2) Pseed)
   p1 i*log N<=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) Js)/\p1 i*log N<=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) Js):=by
 classical
 intro O1 O2 Wst2 Js p1;let d:Q×U×V×(X×X) ≃ Q×U×V×(X×X):=⟨fun t=>(t.1,t.2.1,t.2.2.1,t.2.2.2.swap),fun t=>(t.1,t.2.1,t.2.2.1,t.2.2.2.swap),fun ⟨_,_,_,_,_⟩=>rfl,fun ⟨_,_,_,_,_⟩=>rfl⟩;let Psw:Q×U×V×(X×X)->E:=fun t=>Pseed (d t);have m:=wi hW hN (vk d hP) i
 have n:push Prod.snd (push (fun t:Q×U×V×(X×X)=>t.2.2.2) Psw) i=p1 i:=by simp only[p1,Psw,z6];unfold push;exact _c d _ _ fun ⟨_,_,_,_,_⟩=>rfl
 dsimp only at m;rw[n]at m
 let eZ:(((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))) ≃
          (((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))):=⟨fun z=>(((z.1.1.1,z.1.1.2.swap),z.1.2.1,z.1.2.2.1,z.1.2.2.2.swap),(z.2.1.swap,z.2.2.swap)),fun z=>(((z.1.1.1,z.1.1.2.swap),z.1.2.1,z.1.2.2.1,z.1.2.2.2.swap),(z.2.1.swap,z.2.2.swap)),fun ⟨⟨⟨_,_,_⟩,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩=>rfl,fun ⟨⟨⟨_,_,_⟩,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩=>rfl⟩
 let JsSw:=fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))=>zE Psw N z.1*Wst2 (none,some i) z.1.2.2.2 z.2
 have j:JsSw=push eZ Js:=by
   ext ⟨⟨⟨q,k1,k2⟩,u,v,x1,x2⟩,⟨o11,o12⟩,⟨o21,o22⟩⟩;rw[zi];simp only[JsSw,Js,eZ,Wst2,zE,Psw,d,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,Prod.swap]
   by_cases h:k1=x1.2/\k2=x2.2
   . rcases h with ⟨h1,h2⟩;simp only[h1,h2,and_self,↓reduceIte];ring
   . have h':¬(k2=x2.2/\k1=x1.2):=fun ⟨a,b⟩=>h ⟨b,a⟩;simp only[h,h',↓reduceIte,B2]
 let a0:((Q×(Fin N×Fin N))×U) ≃ ((Q×(Fin N×Fin N))×U):=⟨fun a=>((a.1.1,a.1.2.swap),a.2),fun a=>((a.1.1,a.1.2.swap),a.2),fun ⟨⟨_,_,_⟩,_⟩=>rfl,fun ⟨⟨_,_,_⟩,_⟩=>rfl⟩;let a1:((Q×(Fin N×Fin N))×V) ≃ ((Q×(Fin N×Fin N))×V):=⟨fun a=>((a.1.1,a.1.2.swap),a.2),fun a=>((a.1.1,a.1.2.swap),a.2),fun ⟨⟨_,_,_⟩,_⟩=>rfl,fun ⟨⟨_,_,_⟩,_⟩=>rfl⟩
 have r:yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) JsSw)=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) Js):=by rw[j,<-vR a0 (_J O1 O1),z6,z6];rfl
 have y:yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) JsSw)=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) Js):=by rw[j,<-vR a1 (_J O2 O2),z6,z6];rfl
 exact⟨r ▸ m.1,y ▸ m.2⟩
lemma ut {Q U V X n q:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T n] [C7 n] [_T q] [C7 q] {W:X->n×q->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {Pseed:Q×U×V×(X×X)->E} (hP:zm Pseed) (i j:X):
   let O1:=n ⊕ Option (Fin N);let O2:=q ⊕ Option (Fin N);let Wst2:Option X×Option X->(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun s x o=>zq W N s.1 x.1 (o.1.1,o.2.1)*zq W N s.2 x.2 (o.1.2,o.2.2);let Js:=fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))=>zE Pseed N z.1*Wst2 (some i,some j) z.1.2.2.2 z.2;let m:=push (fun t:Q×U×V×(X×X)=>t.2.2.2) Pseed;let p1:=push Prod.fst m;let p2:=push Prod.snd m
   p1 i*log N+p2 j*log N<=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) Js)/\p1 i*log N+p2 j*log N<=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) Js):=by
 classical
 intro O1 O2 Wst2 Js m p1 p2;have a0:zm Js:=yq (wF hP hN) (uE hW N _) (fun t=>t.2.2.2)
 let r:(Fin N×Fin N)×(Option (Fin N)×Option (Fin N))->E:=push (fun z:(X×X)×(Fin N×Fin N)=>(z.2,(if z.1.1=i then some z.2.1 else none,if z.1.2=j then some z.2.2 else none)))
     (fun z=>m z.1/((N:E)*(N:E)))
 have v:yN r=p1 i*log N+p2 j*log N:=by rw[wX hN (zg _ hP) i j];ring
 have g:∀(u:((O1×O1)×(O2×O2))->Option (Fin N)×Option (Fin N)),(∀(x:(X×Fin N)×(X×Fin N)) (o:(O1×O1)×(O2×O2)),Wst2 (some i,some j) x o≠0->u o=(if x.1.1=i then some x.1.2 else none,if x.2.1=j then some x.2.2 else none))->push (fun z=>(z.1.1.2,u z.2)) Js=r:=fun u hsupp=>by
   have a1:IsBC (Wst2 (some i,some j)):=uE hW N _;dsimp only[Js]
   rw[rH (P:=zE Pseed N) a1 (fun t=>t.2.2.2) (fun t=>t.1.2) u
       (fun x=>(if x.1.1=i then some x.1.2 else none,if x.2.1=j then some x.2.2 else none)) hsupp,yk,z6]
   have y:push ((fun a:(Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N))=>(a.1.2,(if a.2.2.2.1.1=i then some a.2.2.2.1.2 else none,
                if a.2.2.2.2.1=j then some a.2.2.2.2.2 else none))) ∘
       fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>((s.2.1,s.1),s.2.2.1,s.2.2.2.1,((s.2.2.2.2.1,s.1.1),(s.2.2.2.2.2,s.1.2))))
       (fun s=>(1/((N:E)*(N:E)))*Pseed s.2)=push (fun z:(X×X)×(Fin N×Fin N)=>(z.2,(if z.1.1=i then some z.2.1 else none,if z.1.2=j then some z.2.2 else none)))
         (push (_J (Fin N×Fin N) (X×X))
           (push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>(s.1,s.2.2.2.2))
             (fun s=>(1/((N:E)*(N:E)))*Pseed s.2))):=by
     rw[z6,z6];rfl
   rw[y,y8 (fun _:Fin N×Fin N=>1/((N:E)*(N:E))) Pseed (fun t:Q×U×V×(X×X)=>t.2.2.2)];congr 1;ext ⟨xx,kk⟩;rw[zi];simp only[m,Equiv.prodComm_symm,Equiv.prodComm_apply,Prod.swap];ring
 let d:O1×O1->Option (Fin N)×Option (Fin N):=fun o=>(match o.1 with | Sum.inl _=>none | Sum.inr a=>a,match o.2 with | Sum.inl _=>none | Sum.inr b=>b)
 let e:O2×O2->Option (Fin N)×Option (Fin N):=fun o=>(match o.1 with | Sum.inl _=>none | Sum.inr a=>a,match o.2 with | Sum.inl _=>none | Sum.inr b=>b)
 have h1:push (fun z=>(z.1.1.2,d z.2.1)) Js=r:=g (fun o=>d o.1) fun x o h=>by
     dsimp only[d];rw[(xi W N i x.1 o.1.1 o.2.1 (left_ne_zero_of_mul h)).1,(xi W N j x.2 o.1.2 o.2.2 (right_ne_zero_of_mul h)).1]
 have h2:push (fun z=>(z.1.1.2,e z.2.2)) Js=r:=g (fun o=>e o.2) fun x o h=>by
     dsimp only[e];rw[(xi W N i x.1 o.1.1 o.2.1 (left_ne_zero_of_mul h)).2,(xi W N j x.2 o.1.2 o.2.2 (right_ne_zero_of_mul h)).2]
 constructor
 . rw[<-v,<-h1]
   have h:=xK (zg (fun z=>((z.1.1,z.1.2.1),z.2.1)) a0)
     (fun x:(Q×(Fin N×Fin N))×U=>x.1.2) d;rw[z6]at h;exact h
 . rw[<-v,<-h2]
   have h:=xK (zg (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) a0)
     (fun x:(Q×(Fin N×Fin N))×V=>x.1.2) e;rw[z6]at h;exact h
theorem th {Q U V X b3 b4:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T b3] [C7 b3] [_T b4] [C7 b4] {W:X->b3×b4->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {n:Option X->E} (d5:zm n) {Pseed:Q×U×V×(X×X)->E} (hP:zm Pseed) {a1:X->E} (e0:∀i,push (fun t:Q×U×V×(X×X)=>t.2.2.2.1) Pseed i+push (fun t:Q×U×V×(X×X)=>t.2.2.2.2) Pseed i=2*a1 i) {m:E} (h3:m<=zc Pseed (zA W)) (h4:m<=zl Pseed (zA W)):
   let C:=y6 (push (fun t:Q×U×V×(X×X)=>(t.2.1,t.2.2.1,t.1)) Pseed);let c3:=n none^2*m+2*∑i:X,n (some i)*(a1 i*log N)-(1-n none^2)*C
   c3<=zc (zE Pseed N) (zA (xl W N n))/\c3<=zl (zE Pseed N) (zA (xl W N n)):=by
 classical
 intro C c3;have r:zm (zE Pseed N):=wF hP hN;let O1:=b3 ⊕ Option (Fin N);let O2:=b4 ⊕ Option (Fin N);let d:Option X×Option X->E:=fun s=>n s.1*n s.2;have b8:zm d:=qA d5 d5;let Wst2:Option X×Option X->(X×Fin N)×(X×Fin N)->(O1×O1)×(O2×O2)->E:=fun s x o=>zq W N s.1 x.1 (o.1.1,o.2.1)*zq W N s.2 x.2 (o.1.2,o.2.2);have a0:∀s,IsBC (Wst2 s):=uE hW N;let d7:=E9 (Option X) O1 (Option X) O1;let d9:=E9 (Option X) O2 (Option X) O2;have d0:(fun x y=>zN d Wst2 x (d7.symm.symm y.1,d9.symm.symm y.2))=zA (xl W N n):=by ext x y;exact (ri n (zq W N) x y).symm
 have b1:zc (zE Pseed N) (zA (xl W N n))=∑s:Option X×Option X,d s*zc (zE Pseed N) (Wst2 s):=by
   have b0:=ym (_O _) (_O _) (_O _) (_O _)
     d7.symm d9.symm (zE Pseed N) (zN d Wst2)
   dsimp only[Equiv.refl_symm,Equiv.coe_refl,id_eq]at b0;rw[d0]at b0;rw[b0,w9 b8 a0 r]
 have b2:zl (zE Pseed N) (zA (xl W N n))=∑s:Option X×Option X,d s*zl (zE Pseed N) (Wst2 s):=by
   have b0:=yL (_O _) (_O _) (_O _) (_O _)
     d7.symm d9.symm (zE Pseed N) (zN d Wst2)
   dsimp only[Equiv.refl_symm,Equiv.coe_refl,id_eq]at b0;rw[d0]at b0;rw[b0,tI b8 a0 r]
 have c4:y6 (push (fun t=>(t.2.1,t.2.2.1,t.1)) (zE Pseed N))=C:=by
   let pK:Fin N×Fin N->E:=fun _=>1/((N:E)*(N:E))
   have a2:push (fun t=>(t.2.1,t.2.2.1,t.1)) (zE Pseed N)=fun t:U×V×(Q×(Fin N×Fin N))=>pK t.2.2.2*push (fun s:Q×U×V×(X×X)=>(s.2.1,s.2.2.1,s.1)) Pseed (t.1,t.2.1,t.2.2.1):=by
     let e:((Fin N×Fin N)×(U×V×Q)) ≃ (U×V×(Q×(Fin N×Fin N))):=⟨fun s=>(s.2.1,s.2.2.1,(s.2.2.2,s.1)),fun t=>(t.2.2.2,(t.1,t.2.1,t.2.2.1)),fun _=>rfl,fun _=>rfl⟩;rw[yk,z6]
     have hc:push ((fun t:(Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N))=>(t.2.1,t.2.2.1,t.1)) ∘
         fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>((s.2.1,s.1),s.2.2.1,s.2.2.2.1,((s.2.2.2.2.1,s.1.1),(s.2.2.2.2.2,s.1.2))))
         (fun s=>pK s.1*Pseed s.2)=push e (push (fun s:(Fin N×Fin N)×(Q×U×V×(X×X))=>(s.1,(s.2.2.1,s.2.2.2.1,s.2.1)))
           (fun s=>pK s.1*Pseed s.2)):=by rw[z6];rfl
     rw[hc,y8 pK Pseed (fun t:Q×U×V×(X×X)=>(t.2.1,t.2.2.1,t.1))];ext ⟨u,v,q,k⟩;rw[zi];rfl
   rw[a2];exact vo (zg _ hP) (tB hN)
 obtain ⟨hnn1,hnn2⟩:=tj hW hN hP;let c0:=push (fun t:Q×U×V×(X×X)=>t.2.2.2) Pseed;let p1:=push Prod.fst c0;let p2:=push Prod.snd c0;have d2:p1=push (fun t:Q×U×V×(X×X)=>t.2.2.2.1) Pseed:=by dsimp only[p1,c0];rw[z6];rfl
 have d3:p2=push (fun t:Q×U×V×(X×X)=>t.2.2.2.2) Pseed:=by dsimp only[p2,c0];rw[z6];rfl
 let h:Option X->E | none=>0 | some i=>p1 i*log N
 let g:Option X->E | none=>0 | some j=>p2 j*log N
 have b5:∀(s:Option X×Option X),
     let Js:=fun z:((Q×(Fin N×Fin N))×U×V×((X×Fin N)×(X×Fin N)))×((O1×O1)×(O2×O2))=>zE Pseed N z.1*Wst2 s z.1.2.2.2 z.2
     h s.1+g s.2<=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) Js)/\h s.1+g s.2<=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) Js):=fun ⟨s1,s2⟩=>by
   cases s1 with
   | none=>cases s2 with
     | none=>
       have e3:=yq r (a0 (none,none)) (fun t=>t.2.2.2);simp only[h,g,B4];exact⟨yT (zg _ e3),yT (zg _ e3)⟩
     | some j=>simp only[h,g,B5];exact wi hW hN hP j
   | some i=>cases s2 with
     | none=>simp only[h,g,B4];exact us hW hN hP i
     | some j=>exact ut hW hN hP i j
 have a3:∀(val:Option X×Option X->E),m<=val (none,none)->(∀s,s≠(none,none)->h s.1+g s.2-C<=val s)->c3<=∑s:Option X×Option X,d s*val s:=fun val h0 hother=>by
   have h1:∑s:Option X×Option X,d s*(if s=(none,none) then m else h s.1+g s.2-C)<=∑s:Option X×Option X,d s*val s:=_e fun s _=>_m
       (by split_ifs with hs;exact hs ▸ h0;exact hother s hs) (b8.1 s)
   have h2:∑s:Option X×Option X,d s*(if s=(none,none) then m else h s.1+g s.2-C)=c3:=by
     have e1:∀s:Option X×Option X,d s*(if s=(none,none) then m else h s.1+g s.2-C)=(if s=(none,none) then d (none,none)*(m+C) else 0)+d s*h s.1+d s*g s.2-d s*C:=fun s=>by
       by_cases hs:s=(none,none)
       . subst hs;simp[h,g];ring
       . simp[hs];ring
     simp_rw[e1,_h,_g];rw[z8 (none,none) (fun _=>d (none,none)*(m+C))];have d1:∑s:Option X×Option X,d s*C=C:=by rw[<-_i,b8.2,B1]
     have c1:∑s:Option X×Option X,d s*h s.1=∑i:X,n (some i)*(p1 i*log N):=by
       rw[_b]
       simp_rw[show ∀s1,∑s2,d (s1,s2)*h s1=n s1*h s1 from fun s1=>by
         simp_rw[d,_W,<-_j,<-_i,d5.2,B1],E0,h,B3,B5]
     have c2:∑s:Option X×Option X,d s*g s.2=∑j:X,n (some j)*(p2 j*log N):=by
       rw[_b,_k]
       simp_rw[show ∀s2,∑s1,d (s1,s2)*g s2=n s2*g s2 from fun s2=>by
         simp_rw[d,show ∀s1,n s1*n s2*g s2=n s1*(n s2*g s2) from fun _=>by ring,<-_i,d5.2,B1],E0,g,B3,B5]
     have e2:(∑i:X,n (some i)*(p1 i*log N))+(∑j:X,n (some j)*(p2 j*log N))=2*∑i:X,n (some i)*(a1 i*log N):=by
       rw[<-_g,_j];refine _a rfl fun i _=>?_;have hm:=e0 i;rw[<-d2,<-d3]at hm
       calc n (some i)*(p1 i*log N)+n (some i)*(p2 i*log N)
           =n (some i)*((p1 i+p2 i)*log N):=by ring
         _=2*(n (some i)*(a1 i*log N)):=by rw[hm];ring
     rw[d1,c1,c2];dsimp only[c3,d];linarith
   linarith
 constructor
 . rw[b1];refine a3 _ (hnn1 ▸ h3) fun s _=>?_;unfold zc;dsimp only;rw[c4];linarith[(b5 s).1,yQ (zg (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) (yq r (a0 s) (fun t=>t.2.2.2)))]
 . rw[b2];refine a3 _ (hnn2 ▸ h4) fun s _=>?_;unfold zl;dsimp only;rw[c4];linarith[(b5 s).2,yQ (zg (fun z=>(z.1.2.1,z.2.1,z.1.1)) (yq r (a0 s) (fun t=>t.2.2.2)))]
lemma uI {Q U V X g j:Type} [_T Q] [_T U] [_T V] [_T X] [C7 X] [_T g] [C7 g] [_T j] [C7 j] {W:X->g×j->E} (hW:IsBC W) {N:ℕ} (hN:0 < N) {z:Option X->E} (a0:zm z) {P:Q×U×V×(X×Fin N)->E} (hP:zm P):
   let Pbase:Q×U×V×X->E:=push (fun t:Q×U×V×(X×Fin N)=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) P;let pX:X->E:=push (fun t:Q×U×V×(X×Fin N)=>t.2.2.2.1) P
   zl P (xl W N z)<=z none*zl Pbase W+∑i:X,z (some i)*(Real.binEntropy (pX i)+pX i*log N):=by
 intro Pbase pX;let Wswap:X->j×g->E:=fun x y=>W x (y.2,y.1);have r:IsBC Wswap:=⟨fun x y=>hW.1 x (y.2,y.1),fun x=>(_c (_J j g) _ _ fun _=>rfl).trans (hW.2 x)⟩;let n:(Q×V×U×(X×Fin N)) ≃ (Q×U×V×(X×Fin N)):=⟨fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun _=>rfl,fun _=>rfl⟩;let Pswap:Q×V×U×(X×Fin N)->E:=fun t=>P (n t)
 have d:(fun x (y:(Option X×(j ⊕ Option (Fin N)))×(Option X×(g ⊕ Option (Fin N))))=>xl W N z x (y.2,y.1))=xl Wswap N z:=by
   ext x ⟨⟨q2,o2⟩,⟨q1,o1⟩⟩;unfold xl zN;dsimp only
   by_cases hq:q2=q1
   . subst hq;rw[_X rfl,_X rfl,vr W N q2 x (o2,o1)]
   . rw[_Y (_2 hq),_Y hq]
 have h1:=wK r hN a0 (vk n hP);dsimp only at h1
 have m:push (fun t:Q×V×U×(X×Fin N)=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) Pswap=fun t:Q×V×U×X=>Pbase (t.1,t.2.2.1,t.2.1,t.2.2.2):=by
   ext ⟨q,v,u,x⟩;dsimp only[push,Pbase,Pswap]
   exact _c n _ _ fun ⟨tq,tv,tu,tx,tk⟩=>by
     by_cases h:(tq,tv,tu,tx)=(q,v,u,x)
     . rcases Prod.mk.inj h with ⟨rfl,h2⟩;rcases Prod.mk.inj h2 with ⟨rfl,h3⟩;rcases Prod.mk.inj h3 with ⟨rfl,rfl⟩;simp[n]
     . have h':(tq,tu,tv,tx)≠(q,u,v,x):=fun e=>by
         apply h;simp only[_t]at e ⊢;exact⟨e.1,e.2.2.1,e.2.1,e.2.2.2⟩
       simp[n,h,h']
 have o:push (fun t:Q×V×U×(X×Fin N)=>t.2.2.2.1) Pswap=pX:=by ext x;exact _c n _ _ fun _=>rfl
 rw[m,o]at h1;rw[zk,zk];change zc Pswap (fun x y=>xl W N z x (y.2,y.1))<=_;rw[d];exact h1
theorem wd (k0:∀(kX kY₁ kY₂:ℕ) (W:Fin kX->Fin kY₁×Fin kY₂->E),IsBC W->martonInnerBound W ⊆ bcCapacityRegion W) {X d5 d7:Type} [_T X] [C7 X] [Nonempty X] [_T d5] [C7 d5] [_T d7] [C7 d7] (W:X->d5×d7->E) (hW:IsBC W) (α:E) (hα0:0<=α) (hα1:α<=1) (f:(X->E)->E) (hf:∀(kQ kU kV:ℕ) (P:Fin kQ×Fin kU×Fin kV×X->E),zm P->α*zc P W+(1-α)*zl P W<=f (push (fun t=>t.2.2.2) P)) (j g:X->E) (hpstar:zm j) (hpos:∀i,0 < j i) (hlt:∀i,j i < 1) (hgrad:uX f j g) {kQ kU kV:ℕ} (Pseed:Fin kQ×Fin kU×Fin kV×(X×X)->E) (d9:zm Pseed) (hmarg:∀i,push (fun t:Fin kQ×Fin kU×Fin kV×(X×X)=>t.2.2.2.1) Pseed i+push (fun t:Fin kQ×Fin kU×Fin kV×(X×X)=>t.2.2.2.2) Pseed i=2*j i) (u:E) (hM1:u<=zc Pseed (zA W)) (hM2:u<=zl Pseed (zA W)) (hgap:2*f j < u):¬ (type_of% @OMA.S_itp_broadcast_channel.main):=by
 classical
 obtain ⟨r,-,hr⟩:=Finset.exists_max_image Finset.univ g ⟨Classical.arbitrary X,_S _⟩;obtain ⟨⟨L0,hL0⟩,hlam_tend,hdel_tend⟩:=uh hpstar hpos hlt hgrad (fun i=>hr i (_S i));have b4:Tendsto (fun n:ℕ=>log ((n+2:ℕ):E)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2));let C:E:=y6 (push (fun t:Fin kQ×Fin kU×Fin kV×(X×X)=>(t.2.1,t.2.2.1,t.1)) Pseed);let a3:ℕ->E:=fun n=>zS j g r (log ((n+2:ℕ):E));let b2:ℕ->X->E:=fun n i=>zM j g r (log ((n+2:ℕ):E)) i;have b3:Tendsto a3 atTop (𝓝 1):=hlam_tend.comp b4;have h8:∀i:X,Tendsto (fun n=>b2 n i) atTop (𝓝 0):=fun i=>(hdel_tend i).comp b4
 have d0:Tendsto (fun n:ℕ=>a3 n^2*u-2*a3 n*f j -
       2*∑i:X,b2 n i*Real.binEntropy (j i)-(1-a3 n^2)*C)
     atTop (𝓝 (u-2*f j)):=by
   have hsq:Tendsto (fun n=>a3 n^2) atTop (𝓝 (1:E)):=(by simpa using b3.pow 2);have h1:Tendsto (fun n=>a3 n^2*u) atTop (𝓝 u):=by simpa using hsq.mul_const u
   have h2:Tendsto (fun n=>2*a3 n*f j) atTop (𝓝 (2*f j)):=by simpa using (b3.const_mul 2).mul_const (f j)
   have h3:Tendsto (fun n=>2*∑i:X,b2 n i*Real.binEntropy (j i)) atTop (𝓝 0):=by simpa using (tendsto_finsetSum (Finset.univ:Finset X) (fun i _=>(h8 i).mul_const (Real.binEntropy (j i)))).const_mul 2
   have h4:Tendsto (fun n=>(1-a3 n^2)*C) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:E))).sub hsq).mul_const C
   simpa using ((h1.sub h2).sub h3).sub h4
 obtain ⟨n,hLn,hstrict⟩:=((b4.eventually (eventually_ge_atTop L0)).and
   (d0.eventually (lt_mem_nhds (sub_pos.mpr hgap)))).exists
 let N:ℕ:=n+2;have hN:0 < N:=(by omega);obtain ⟨hlam_pos,hdel_nn,hsum_one,hmax_phi⟩:=hL0 (log (N:E)) hLn
 let π:Option X->E:=fun q=>match q with | none=>a3 n | some i=>b2 n i
 have hπ:zm π:=⟨fun q=>by cases q;exact hlam_pos.le;exact hdel_nn _,by rw[E0];exact hsum_one⟩
 let U1:E:=a3 n*f j+∑i:X,b2 n i*(Real.binEntropy (j i)+j i*log (N:E));let R2_lb:E:=a3 n^2*u+2*∑i:X,b2 n i*(j i*log (N:E))-(1-a3 n^2)*C
 have c3:2*U1 < R2_lb:=by
   have hsplit:∑i:X,b2 n i*(Real.binEntropy (j i)+j i*log (N:E))=(∑i:X,b2 n i*Real.binEntropy (j i))+∑i:X,b2 n i*(j i*log (N:E)):=by
     rw[<-_g];exact _a rfl fun i _=>by ring
   dsimp only[U1,R2_lb,N];rw[hsplit];linarith
 let X':=X×Fin N;let b0:=Option X×(d5 ⊕ Option (Fin N));let m:=Option X×(d7 ⊕ Option (Fin N));let eX:=equivFin X';let h5:=equivFin b0;let h7:=equivFin m;let W':Fin (Fintype.card X')->Fin (Fintype.card b0)×Fin (Fintype.card m)->E:=fun x y=>xl W N π (eX.symm x) (h5.symm y.1,h7.symm y.2)
 have hW':IsBC W':=
   let hT:=qS hW N hπ
   ⟨fun _ _=>hT.1 _ _,fun _=>(_c (_K h5.symm h7.symm) _ _ fun _=>rfl).trans (hT.2 _)⟩
 have d:0 < log 2:=log_pos (by norm_num)
 have j2:∀p ∈ martonInnerBound W',p.1+p.2<=U1/log 2:=by
   refine closure_minimal ?_ (isClosed_le (continuous_fst.add continuous_snd) D7);rintro ⟨r1,r2⟩ ⟨_,_,kQ',kU',kV',P,hP_nn,hP_sum,_,_,hsum1,hsum2⟩;let eP:=_K (_O (Fin kQ')) (_K (_O (Fin kU')) (_K (_O (Fin kV')) eX));let P_X':Fin kQ'×Fin kU'×Fin kV'×X'->E:=fun t=>P (eP t);have b5:zm P_X':=vk eP ⟨hP_nn,hP_sum⟩;have k1:(fun t:Fin kQ'×Fin kU'×Fin kV'×Fin (Fintype.card X')=>P_X' (t.1,t.2.1,t.2.2.1,eX.symm t.2.2.2))=P:=by ext t;simp[P_X',eP]
   have i1:zc P W'=zc P_X' (xl W N π):=by
     have b1:=ym (_O (Fin kQ')) (_O (Fin kU')) (_O (Fin kV'))
       eX h5 h7 P_X' (xl W N π)
     dsimp only[Equiv.refl_symm,Equiv.coe_refl,id_eq]at b1;rwa [k1]at b1
   have i2:zl P W'=zl P_X' (xl W N π):=by
     have b1:=yL (_O (Fin kQ')) (_O (Fin kU')) (_O (Fin kV'))
       eX h5 h7 P_X' (xl W N π)
     dsimp only[Equiv.refl_symm,Equiv.coe_refl,id_eq]at b1;rwa [k1]at b1
   have a1:=wK hW hN hπ b5;have a2:=uI hW hN hπ b5;dsimp only[π]at a1 a2;let Pbase:=push (fun t:Fin kQ'×Fin kU'×Fin kV'×X'=>(t.1,t.2.1,t.2.2.1,t.2.2.2.1)) P_X';let pX:=push (fun t:Fin kQ'×Fin kU'×Fin kV'×X'=>t.2.2.2.1) P_X'
   have h9:push (fun t:Fin kQ'×Fin kU'×Fin kV'×X=>t.2.2.2) Pbase=pX:=by dsimp only[Pbase,pX];rw[z6];rfl
   have hf_le:α*zc Pbase W+(1-α)*zl Pbase W<=f pX:=by rw[<-h9];exact hf kQ' kU' kV' Pbase (zg _ b5)
   have hphi_le:a3 n*f pX+∑i:X,b2 n i*(Real.binEntropy (pX i)+pX i*log (N:E))<=U1:=by have h:=hmax_phi pX (zg _ b5);simp_rw[A4 (log (N:E))]at h;exact h
   have c1:α*zc P W'+(1-α)*zl P W'<=U1:=by
     rw[i1,i2]
     have:=_m hf_le hlam_pos.le
     have:=_m a1 hα0
     have:=_m a2 (E1.mpr hα1)
     linarith
   dsimp only at hsum1 hsum2 ⊢;rw[xX,x8,x8]at hsum1;rw[x8,xX,x8]at hsum2;have h1:r1+r2<=zc P W'/log 2:=by unfold zc;dsimp only;rw[A1,A0];exact hsum1
   have h2:r1+r2<=zl P W'/log 2:=(by unfold zl;dsimp only;rw[A1,A0];exact hsum2);have hcomb1:=_m h1 hα0
   have hcomb2:=_m h2 (E1.mpr hα1);have o:=_o c1 d.le;have hrhs:α*(zc P W'/log 2)+(1-α)*(zl P W'/log 2)=(α*zc P W'+(1-α)*zl P W')/log 2:=(by ring);have hlhs:α*(r1+r2)+(1-α)*(r1+r2)=r1+r2:=(by ring);change r1+r2<=U1/log 2;linarith
 have d1:(0,0) ∈ martonInnerBound W':=by
   let x0:=eX (Classical.arbitrary X,⟨0,hN⟩);let P0:Fin 1×Fin 1×Fin 1×Fin (Fintype.card X')->E:=fun t=>if t.2.2.2=x0 then 1 else 0
   have hP0:zm P0:=⟨fun _=>by dsimp only[P0];split_ifs <;> norm_num,by
     dsimp only[P0];simp_rw[_b];simp[Finset.sum_ite_eq']⟩
   let J0:(Fin 1×Fin 1×Fin 1×Fin (Fintype.card X'))×
       (Fin (Fintype.card b0)×Fin (Fintype.card m))->E:=fun z=>P0 z.1*W' z.1.2.2.2 z.2
   have hJ0:zm J0:=yq hP0 hW' (fun t=>t.2.2.2)
   have k2:0<=mi (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) J0):=by rw[xX];exact _q (yT (zg _ hJ0)) d.le
   have hmi2_nn:0<=mi (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) J0):=by rw[xX];exact _q (yT (zg _ hJ0)) d.le
   have hcmi1_nn:0<=cmi (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) J0):=by rw[x8];exact _q (yQ (zg _ hJ0)) d.le
   have hcmi2_nn:0<=cmi (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J0):=by rw[x8];exact _q (yQ (zg _ hJ0)) d.le
   have hcmiuv_zero:cmi (push (fun t:Fin 1×Fin 1×Fin 1×Fin (Fintype.card X')=>(t.2.1,t.2.2.1,t.1)) P0)=0:=by
     rw[x8]
     have c0:∀{A:Type} [_T A] [Subsingleton A] [Nonempty A] (p:A->E),zm p->z7 p=0:=fun {A} _ _ _ p hp=>by
       unfold z7;let a0:=Classical.arbitrary A;have hs:∀f:A->E,∑a,f a=f a0:=fun f=>Finset.sum_eq_single a0 (fun b _ hb=>(hb (Subsingleton.elim b a0)).elim) (fun h=>(h (_S _)).elim);have h1:=hp.2;rw[hs]at h1;rw[hs,h1,Real.negMulLog_one]
     let puv:=push (fun t:Fin 1×Fin 1×Fin 1×Fin (Fintype.card X')=>(t.2.1,t.2.2.1,t.1)) P0;have b8:zm puv:=zg _ hP0;change y6 puv/log 2=0;unfold y6;rw[c0 _ (zg _ b8),c0 _ (zg _ b8),c0 _ b8,c0 _ (zg _ b8)];ring
   exact subset_closure ⟨le_rfl,le_rfl,1,1,1,P0,hP0.1,hP0.2,k2,hmi2_nn,
     by dsimp only;linarith,by dsimp only;linarith⟩
 have hU1_nn:0<=U1:=by have h0:=_n (j2 (0,0) d1) d.le;rw[C2 _ d.ne']at h0;dsimp only at h0;linarith
 obtain ⟨hR2_1,hR2_2⟩:=th hW hN hπ d9 hmarg hM1 hM2;dsimp only[π]at hR2_1 hR2_2;let eQ2:=equivFin (Fin kQ×(Fin N×Fin N));let eX2:=(_K eX eX).trans D0;let j0:=(_K h5 h5).trans D0;let j1:=(_K h7 h7).trans D0;let eP2:=_K eQ2.symm (_K (_O (Fin kU)) (_K (_O (Fin kV)) eX2.symm))
 let P2:Fin (Fintype.card (Fin kQ×(Fin N×Fin N)))×Fin kU×Fin kV×
     Fin (Fintype.card X'*Fintype.card X')->E:=fun t=>zE Pseed N (eP2 t)
 have hP2:zm P2:=vk eP2 (wF d9 hN)
 have v:(fun x y=>zA (xl W N π) (eX2.symm x) (j0.symm y.1,j1.symm y.2))=yw W':=by ext x ⟨y1,y2⟩;rfl
 have e0:zc P2 (yw W')=zc (zE Pseed N) (zA (xl W N π)):=by
   have b1:=ym eQ2 (_O (Fin kU)) (_O (Fin kV)) eX2 j0 j1
     (zE Pseed N) (zA (xl W N π))
   dsimp only at b1;rwa [v]at b1
 have hv2_eq:zl P2 (yw W')=zl (zE Pseed N) (zA (xl W N π)):=by
   have b1:=yL eQ2 (_O (Fin kU)) (_O (Fin kV)) eX2 j0 j1
     (zE Pseed N) (zA (xl W N π))
   dsimp only at b1;rwa [v]at b1
 let J2:(Fin (Fintype.card (Fin kQ×(Fin N×Fin N)))×Fin kU×Fin kV×
     Fin (Fintype.card X'*Fintype.card X'))×
     (Fin (Fintype.card b0*Fintype.card b0)×Fin (Fintype.card m*Fintype.card m))->E:=fun z=>P2 z.1*yw W' z.1.2.2.2 z.2
 have hJ2:zm J2:=yq hP2 (tA hW') (fun t=>t.2.2.2);let I1:E:=yN (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) J2);let I2:E:=yN (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) J2);have hI1_nn:0<=I1:=yT (zg _ hJ2);have hI2_nn:0<=I2:=yT (zg _ hJ2);have hS_pos:0 < R2_lb:=by linarith
 have hR2_le_sum:R2_lb<=I1+I2:=by
   have h1:R2_lb<=zc P2 (yw W'):=e0.symm ▸ hR2_1
   have hcv_le:y6 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J2)<=I2:=by
     have hmiq:0<=yN (push (fun z=>(z.1.1,z.2.2)) J2):=yT (zg _ hJ2);unfold I2 yN y6;unfold yN at hmiq;simp only[z6]at hmiq ⊢;dsimp only[Function.comp_def]at hmiq ⊢
     have e1:z7 (push (fun z=>(z.1.2.2.1,z.1.1)) J2)=z7 (push (fun z=>(z.1.1,z.1.2.2.1)) J2):=by rw[<-zb (_J _ _),z6];rfl
     have e2:z7 (push (fun z=>(z.2.2,z.1.1)) J2)=z7 (push (fun z=>(z.1.1,z.2.2)) J2):=by rw[<-zb (_J _ _),z6];rfl
     have e3:z7 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) J2)=z7 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) J2):=by
       let e:(Fin kV×Fin (Fintype.card m*Fintype.card m)×Fin (Fintype.card (Fin kQ×(Fin N×Fin N)))) ≃
           ((Fin (Fintype.card (Fin kQ×(Fin N×Fin N)))×Fin kV)×Fin (Fintype.card m*Fintype.card m)):=⟨fun x=>((x.2.2,x.1),x.2.1),fun y=>(y.1.2,y.2,y.1.1),fun _=>rfl,fun _=>rfl⟩
       rw[<-zb e,z6];rfl
     rw[e1,e2,e3];linarith
   have hcuv_nn:=yQ (zg (fun t=>(t.2.1,t.2.2.1,t.1)) hP2);unfold zc at h1;dsimp only at h1;linarith
 let d2:E:=min I1 R2_lb/log 2;let d3:E:=(R2_lb-min I1 R2_lb)/log 2;have c2:d2+d3=R2_lb/log 2:=by dsimp only[d2,d3];ring
 have hR_mem:(d2,d3) ∈ martonInnerBound (yw W'):=by
   refine subset_closure ⟨_q (le_min hI1_nn hS_pos.le) d.le,_q (E1.mpr (min_le_right _ _)) d.le,Fintype.card (Fin kQ×(Fin N×Fin N)),kU,kV,P2,hP2.1,hP2.2,?_,?_,?_,?_⟩
   . rw[xX];exact _o (min_le_left _ _) d.le
   . rw[xX];refine _o ?_ d.le
     rcases le_total I1 R2_lb with h | h <;> [rw[min_eq_left h];rw[min_eq_right h]] <;> linarith
   . rw[c2,xX,x8,x8];have o:=_o (e0.symm ▸ hR2_1) d.le
     unfold zc at o;dsimp only at o;conv_rhs at o=>rw[A1,A0]
     exact o
   . rw[c2,x8,xX,x8];have o:=_o (hv2_eq.symm ▸ hR2_2) d.le
     unfold zl at o;dsimp only at o;conv_rhs at o=>rw[A1,A0]
     exact o
 have c4:2*(U1/log 2) < d2+d3:=by rw[c2,<-A2];exact div_lt_div_of_pos_right c3 d
 exact vO k0 W' hW' (eX (Classical.arbitrary X,⟨0,hN⟩)) hR_mem j2 c4
end N3
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel
namespace N4
noncomputable def z7 {α:Type*} [_T α] (p:α->E):E:=∑a,negMulLog (p a)
lemma pE {α:Type*} [_T α] (p:α->E):ent p=z7 p/log 2:=by simp[ent,z7,_l]
lemma w8 {α:Type*} [_T α] (p q:α->E) (t:E) (d:0<=t) (e:t<=1) (g:∀a,0<=p a) (h:∀a,0<=q a):t*z7 p+(1-t)*z7 q<=z7 (fun a=>t*p a+(1-t)*q a):=by
 simp only[z7,_j,<-_g]
 exact _e fun a _=>Real.concaveOn_negMulLog.2 (g a) (h a) d (E1.mpr e) (by ring)
lemma tK {c x:E} (d:0<=c) (e:0<=x):negMulLog (c*x)=c*negMulLog x+negMulLog c*x:=by
 simp only[negMulLog]
 rcases D6 d with rfl | hc';· simp
 rcases D6 e with rfl | hx';· simp
 rw[_y hc'.ne' hx'.ne'];ring
noncomputable def uq (t:E):E:=-negMulLog (1+t)-t
lemma os:uq 0=0:=by simp[uq,negMulLog]
lemma qT:ConvexOn E (Set.Ici (-1:E)) uq:=by
 refine⟨convex_Ici (-1:E),fun x hx y hy a b ha hb hab=>?_⟩
 have h:=Real.concaveOn_negMulLog.neg.2 (show 0<=1+x by linarith[Set.mem_Ici.mp hx])
   (show 0<=1+y by linarith[Set.mem_Ici.mp hy]) ha hb hab
 simp only[Pi.neg_apply,smul_eq_mul,uq]at h ⊢
 have:a*(1+x)+b*(1+y)=1+(a*x+b*y):=by nlinarith
 rw[this]at h;linarith
lemma wE {α:Type*} [_T α] (p t:α->E) (e:∀i,0<=p i) (g:∀i,0<=1+t i) (d:∑i,p i*t i=0):z7 (fun i=>p i*(1+t i))=z7 p+∑i,p i*t i*(-log (p i))-∑i,p i*uq (t i):=by
 have h:∀i,negMulLog (p i*(1+t i))=negMulLog (p i)+p i*t i*(-log (p i))-p i*uq (t i)-p i*t i:=fun i=>by
   rw[A4 (p i),tK (g i) (e i)];simp only[uq,negMulLog];ring
 simp only[z7,h,_h,_g,d,sub_zero]
def zO {d e:ℕ} (q:Fin d×Fin e×Fin 3->E) (x:Fin 3):E:=∑u:Fin d,∑v:Fin e,q (u,v,x)
def zw {d e:ℕ} (q:Fin d×Fin e×Fin 3->E) (u:Fin d):E:=∑v:Fin e,∑x:Fin 3,q (u,v,x)
def xQ {d e:ℕ} (q:Fin d×Fin e×Fin 3->E) (v:Fin e):E:=∑u:Fin d,∑x:Fin 3,q (u,v,x)
def za {d e:ℕ} (q:Fin d×Fin e×Fin 3->E) (g:Fin d×Fin e):E:=∑x:Fin 3,q (g.1,g.2,x)
def zx {d e:ℕ} (TY:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (y:Fin 3):E:=∑x:Fin 3,zO q x*TY x y
def zT {d e:ℕ} (TZ:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (z:Fin 3):E:=∑x:Fin 3,zO q x*TZ x z
def zp {d e:ℕ} (TY:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (g:Fin d×Fin 3):E:=∑v:Fin e,∑x:Fin 3,q (g.1,v,x)*TY x g.2
def zt {d e:ℕ} (TZ:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (g:Fin e×Fin 3):E:=∑u:Fin d,∑x:Fin 3,q (u,g.1,x)*TZ x g.2
noncomputable def xH (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) {d e:ℕ} (q:Fin d×Fin e×Fin 3->E):E:=(1-α)*z7 (zx TY q)+α*z7 (zT TZ q)+z7 (za q)-z7 (zp TY q)-z7 (zt TZ q)+∑x:Fin 3,zO q x*a x
def zj {α:Type*} [_T α] (q:α->E):Prop:=(∀i,0<=q i)/\∑i,q i=1
def ze {d e:ℕ} (q:Fin d×Fin e×Fin 3->E):Fin e×Fin d×Fin 3->E:=fun z=>q (z.2.1,z.1,z.2.2)
lemma zr {e g:ℕ} {q:Fin e×Fin g×Fin 3->E} (d:zj q):zj (ze q):=⟨fun _=>d.1 _,(_c
   ⟨fun z=>(z.2.1,z.1,z.2.2),fun z=>(z.2.1,z.1,z.2.2),fun _=>rfl,fun _=>rfl⟩
   (ze q) q fun _=>rfl).trans d.2⟩
lemma zZ {m n:ℕ} (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) (q:Fin m×Fin n×Fin 3->E):xH TZ TY (1-α) a (ze q)=xH TY TZ α a q:=by
 have d:zO (ze q)=zO q:=funext fun x=>by simp[zO,ze];exact _k
 have i:zx TZ (ze q)=zT TZ q:=funext fun z=>by simp[zx,zT,d]
 have j:zT TY (ze q)=zx TY q:=funext fun y=>by simp[zx,zT,d]
 have e:z7 (za (ze q))=z7 (za q):=_c (_J _ _) _ _ fun _=>rfl;have g:zp TZ (ze q)=zt TZ q:=rfl;have h:zt TY (ze q)=zp TY q:=rfl;simp only[xH,d,i,j,e,g,h];ring
lemma G_T_swapUV' {d e:ℕ} (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) (q:Fin e×Fin d×Fin 3->E):xH TY TZ α a (ze q)=xH TZ TY (1-α) a q:=by simpa [D9] using zZ TZ TY (1-α) a q
lemma qC (d e i j t:E) (v:0<=d) (y:0<=e) (m:0 < i) (g:0 < j) (z:0<=t) (a0:t<=1):(t*d+(1-t)*e)*log ((t*d+(1-t)*e)/(t*i+(1-t)*j))<=t*(d*log (d/i))+(1-t)*(e*log (e/j)):=by
 set b:=t*i+(1-t)*j;have u:0<=1-t:=E1.mpr a0
 have r:0 < b:=by
   rcases D6 z with rfl | ht0';· simpa [b] using g
   . linarith[_U ht0' m,_p u g.le]
 set o:=t*i/b;set q:=(1-t)*j/b;have hw:o+q=1:=by dsimp [o,q];rw[<-A0,D8 r.ne']
 have h:=Real.concaveOn_negMulLog.neg.2 (_q v m.le) (_q y g.le)
   (by positivity) (by positivity) hw
 have n:o*(d/i)+q*(e/j)=(t*d+(1-t)*e)/b:=by dsimp [o,q];field_simp [m.ne',g.ne',r.ne']
 simp only[Pi.neg_apply,smul_eq_mul,n,negMulLog,neg_mul,neg_neg]at h;have a3:=_m h r.le;have hL:b*((t*d+(1-t)*e)/b*log ((t*d+(1-t)*e)/b))=(t*d+(1-t)*e)*log ((t*d+(1-t)*e)/b):=by field_simp [r.ne']
 have hR:b*(o*(d/i*log (d/i))+q*(e/j*log (e/j)))=t*(d*log (d/i))+(1-t)*(e*log (e/j)):=by dsimp [o,q];field_simp [m.ne',g.ne',r.ne']
 linarith
lemma wY {d e:ℕ} {q:Fin d×Fin e×Fin 3->E} (g:zj q):∑x:Fin 3,zO q x=1:=by
 have:∑x:Fin 3,zO q x=∑u:Fin d,∑v:Fin e,∑x:Fin 3,q (u,v,x):=by simp only[zO];rw[_k];exact _a rfl fun _ _=>_k
 rw[this];simpa [_b] using g.2
lemma tF {e g:ℕ} {q:Fin e×Fin g×Fin 3->E} (d:zj q) (u):0<=zw q u:=_d fun _ _=>_d fun _ _=>d.1 _
lemma uG {g h:ℕ} {T:Fin 3->Fin 3->E} (d:∀x y,0 < T x y) {q:Fin g×Fin h×Fin 3->E} (e:zj q) (u y):0<=zp T q (u,y):=_d fun _ _=>_d fun _ _=>_p (e.1 _) (d _ _).le
lemma uH {g h:ℕ} {T:Fin 3->Fin 3->E} (d:∀x z,0 < T x z) {q:Fin g×Fin h×Fin 3->E} (e:zj q) (vz):0<=zt T q vz:=_d fun _ _=>_d fun _ _=>_p (e.1 _) (d _ _).le
lemma xv {g i:ℕ} {T:Fin 3->Fin 3->E} (d:∀x y,0 < T x y) {q:Fin g×Fin i×Fin 3->E} (e:zj q) (y):0 < zx T q y:=by
 have j:=wY e
 obtain ⟨x0,hx0⟩:∃ x:Fin 3,0 < zO q x:=by by_contra h;push Not at h;linarith[Finset.sum_nonpos (s:=Finset.univ) fun x _=>h x]
 exact _P (_U hx0 (d x0 y)) (_D (f:=fun x=>zO q x*T x y)
   (fun x _=>_p (_d fun _ _=>_d fun _ _=>e.1 _)
     (d x y).le) (_S x0))
lemma vJ {e g:ℕ} {T:Fin 3->Fin 3->E} (d:∀x,∑y,T x y=1) (q:Fin e×Fin g×Fin 3->E) (u):∑y:Fin 3,zp T q (u,y)=zw q u:=by
 simp only[zp,zw];rw[_k];refine _a rfl fun v _=>?_;rw[_k]
 exact _a rfl fun x _=>by rw[<-_j,d x,_V]
lemma uQ {d e:ℕ} (T:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (y):∑u:Fin d,zp T q (u,y)=zx T q y:=by simp only[zp,zx,zO,_i];rw[_a rfl (fun _ _=>_k),_k]
lemma u8 {h i:ℕ} {q:Fin h×Fin i×Fin 3->E} (d:zj q) {u} (e:zw q u=0) (v x):q (u,v,x)=0:=by have g:=(_8 fun v _=>_d fun x _=>d.1 (u,v,x)).mp e v (_S v);exact (_8 fun x _=>d.1 (u,v,x)).mp g x (_S x)
lemma wt {j m:ℕ} {T:Fin 3->Fin 3->E} (d:∀x z,0 < T x z) {q:Fin j×Fin m×Fin 3->E} (e:zj q) {v z} (g:zt T q (v,z)=0) (u x):q (u,v,x)=0:=by have h:=(_8 fun u _=>_d fun x _=>_p (e.1 (u,v,x)) (d x z).le).mp g u (_S u);have i:=(_8 fun x _=>_p (e.1 (u,v,x)) (d x z).le).mp h x (_S x);exact (mul_eq_zero.mp i).resolve_right (d x z).ne'
lemma uc {h v:ℕ} (TY:Fin 3->Fin 3->E) (d:∀x y,0 < TY x y) (e:∀x,∑y,TY x y=1) (q:Fin h×Fin v×Fin 3->E) (i:zj q):z7 (zw q)+z7 (zx TY q)-z7 (zp TY q)=∑u:Fin h,∑y:Fin 3,zp TY q (u,y)*log (zp TY q (u,y)/(zw q u*zx TY q y)):=by
 have g:∀u y,zp TY q (u,y)*log (zp TY q (u,y)/(zw q u*zx TY q y))=-negMulLog (zp TY q (u,y))-zp TY q (u,y)*log (zw q u) -
       zp TY q (u,y)*log (zx TY q y):=fun u y=>by
   rcases D6 (uG d i u y) with h0 | hpos
   . rw[<-h0];simp[negMulLog]
   . have j:0 < zw q u:=by
       rw[<-vJ e q u];exact _P hpos (_D (fun y' _=>uG d i u y') (_S y))
     have m:=xv d i y;rw[_z hpos.ne' (_U j m).ne',_y j.ne' m.ne'];simp only[negMulLog];ring
 simp_rw[g,_h]
 have n:∑u:Fin h,∑y:Fin 3,-negMulLog (zp TY q (u,y))=-z7 (zp TY q):=by simp[z7,_b,sum_neg_distrib]
 have o:∑u:Fin h,∑y:Fin 3,zp TY q (u,y)*log (zw q u)=-z7 (zw q):=by simp only[<-_i,vJ e,z7,negMulLog,sum_neg_distrib,neg_mul,neg_neg]
 have r:∑u:Fin h,∑y:Fin 3,zp TY q (u,y)*log (zx TY q y)=-z7 (zx TY q):=by rw[_k];simp only[<-_i,uQ,z7,negMulLog,sum_neg_distrib,neg_mul,neg_neg]
 rw[n,o,r];ring
lemma oS {o h:ℕ} (TZ:Fin 3->Fin 3->E) (d:∀x z,0 < TZ x z) (e:∀x,∑z,TZ x z=1) (q:Fin o×Fin h×Fin 3->E) (n:zj q):z7 (xQ q)+z7 (zT TZ q)-z7 (zt TZ q)=∑v:Fin h,∑z:Fin 3,zt TZ q (v,z)*log (zt TZ q (v,z)/(xQ q v*zT TZ q z)):=by
 have g:zO (ze q)=zO q:=funext fun x=>by simp[zO,ze];exact _k
 have i:zw (ze q)=xQ q:=rfl
 have j:zx TZ (ze q)=zT TZ q:=funext fun z=>by simp[zx,zT,g]
 have m:zp TZ (ze q)=zt TZ q:=rfl;simpa [i,j,m] using uc TZ d e (ze q) (zr n)
lemma ru {kU kV:ℕ} (T:Fin 3->Fin 3->E) (n:∀x y,0 < T x y) (o:∀x,∑y,T x y=1) (d e:Fin kU×Fin kV×Fin 3->E) (g:zj d) (j:zj e) (r:zw e=zw d) (t:E) (a3:0<=t) (b0:t<=1):z7 (zw fun z=>t*d z+(1-t)*e z)+z7 (zx T fun z=>t*d z+(1-t)*e z) - z7 (zp T fun z=>t*d z+(1-t)*e z)<=t*(z7 (zw d)+z7 (zx T d)-z7 (zp T d))+(1-t)*(z7 (zw e)+z7 (zx T e)-z7 (zp T e)):=by
 let i:=fun z=>t*d z+(1-t)*e z;change z7 (zw i)+z7 (zx T i)-z7 (zp T i)<=_
 have a2:zj i:=⟨fun z=>_1 (_p a3 (g.1 z)) (_p (E1.mpr b0) (j.1 z)),
   by simp only[i,_g,<-_j,g.2,j.2];ring⟩
 have m:zw i=zw d:=funext fun u=>by
   simp only[zw,i,_g,<-_j]
   have:=E7 r u;simp only[zw]at this;rw[this];ring
 have b1:∀y,zx T i y=t*zx T d y+(1-t)*zx T e y:=fun y=>by
   simp only[zx,zO,i,_g,<-_j,A8,_W]
 have a1:∀uy,zp T i uy=t*zp T d uy+(1-t)*zp T e uy:=fun uy=>by
   simp only[zp,i,A8,_g,_W,<-_j]
 rw[uc T n o i a2,uc T n o d g,uc T n o e j];simp only[_j,<-_g];refine _e fun u _=>_e fun y _=>?_
 rcases D6 (tF g u) with hU0 | hUpos
 . have h0:∀q:Fin kU×Fin kV×Fin 3->E,zj q->zw q u=0->zp T q (u,y)=0:=fun q hq h=>_f fun v _=>_f fun x _=>by simp[u8 hq h v x]
   rw[h0 i a2 (m ▸ hU0.symm),h0 d g hU0.symm,h0 e j (r ▸ hU0.symm)];simp
 . have a0:=qC (zp T d (u,y)) (zp T e (u,y))
     (zw d u*zx T d y) (zw d u*zx T e y) t
     (uG n g u y) (uG n j u y)
     (_U hUpos (xv n g y)) (_U hUpos (xv n j y)) a3 b0
   rw[<-a1 (u,y),show t*(zw d u*zx T d y)+(1-t)*(zw d u*zx T e y)=zw i u*zx T i y by rw[m,b1];ring]at a0
   simpa only [r] using a0
lemma vt {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (e:∀x y,0 < TY x y) (m:∀x,∑y,TY x y=1) (g:∀x z,0 < TZ x z) (n:∀x,∑z,TZ x z=1) (α:E) (c1:0<=α) (c2:α<=1) (a:Fin 3->E) (d i:Fin kU×Fin kV×Fin 3->E) (r:zj d) (a0:zj i) (q:za d=za i) (t:E) (a2:0<=t) (a3:t<=1):xH TY TZ α a (fun z=>t*d z+(1-t)*i z)<=t*xH TY TZ α a d+(1-t)*xH TY TZ α a i:=by
 let j:=fun z=>t*d z+(1-t)*i z
 have o:za j=za d:=funext fun uv=>by
   simp only[za,j,_g,<-_j]
   have:=E7 q uv;simp only[za]at this;rw[<-this];ring
 have b0:zw i=zw d:=funext fun u=>by
   change ∑v,za i (u,v)=∑v,za d (u,v);rw[q]
 have b8:zw j=zw d:=funext fun u=>by
   change ∑v,za j (u,v)=∑v,za d (u,v);rw[o]
 have b1:xQ i=xQ d:=funext fun v=>by
   change ∑u,za i (u,v)=∑u,za d (u,v);rw[q]
 have c0:xQ j=xQ d:=funext fun v=>by
   change ∑u,za j (u,v)=∑u,za d (u,v);rw[o]
 have b2:∀x,zO j x=t*zO d x+(1-t)*zO i x:=fun x=>by
   simp only[zO,j,_g,<-_j]
 have c3:t*z7 (zx TY d)+(1-t)*z7 (zx TY i)<=z7 (zx TY j):=by
   have h:=w8 (zx TY d) (zx TY i) t a2 a3
     (fun y=>(xv e r y).le) (fun y=>(xv e a0 y).le)
   rwa [show (fun y=>t*zx TY d y+(1-t)*zx TY i y)=zx TY j from
     funext fun y=>by simp only[zx,b2,A8,_g,_W,<-_j]]at h
 have c4:t*z7 (zT TZ d)+(1-t)*z7 (zT TZ i)<=z7 (zT TZ j):=by
   have h:=w8 (zT TZ d) (zT TZ i) t a2 a3
     (fun z=>(xv g r z).le) (fun z=>(xv g a0 z).le)
   rwa [show (fun z=>t*zT TZ d z+(1-t)*zT TZ i z)=zT TZ j from
     funext fun z=>by simp only[zT,b2,A8,_g,_W,<-_j]]at h
 have b3:=ru TY e m d i r a0 b0 t a2 a3
 have b4:z7 (xQ j)+z7 (zT TZ j)-z7 (zt TZ j)<=t*(z7 (xQ d)+z7 (zT TZ d)-z7 (zt TZ d))+(1-t)*(z7 (xQ i)+z7 (zT TZ i)-z7 (zt TZ i)):=by
   have h:=ru TZ g n (ze d) (ze i)
     (zr r) (zr a0) b1 t a2 a3
   have a1:(fun z=>t*ze d z+(1-t)*ze i z)=ze j:=rfl
   have hs:∀p:Fin kU×Fin kV×Fin 3->E,zx TZ (ze p)=zT TZ p:=fun p=>funext fun z=>by
       simp only[zx,zT,zO,ze]
       exact _a rfl fun x _=>_u (·*TZ x z) _k
   have hu:∀p:Fin kU×Fin kV×Fin 3->E,zw (ze p)=xQ p:=fun _=>rfl;have d0:∀p:Fin kU×Fin kV×Fin 3->E,zp TZ (ze p)=zt TZ p:=fun _=>rfl;simpa only [a1,hs,hu,d0] using h
 have b5:∑x:Fin 3,zO j x*a x=t*(∑x:Fin 3,zO d x*a x)+(1-t)*(∑x:Fin 3,zO i x*a x):=by simp only[b2,A8,_g,_W,<-_j]
 change xH TY TZ α a j<=_;simp only[xH,o,q,b5];rw[b8,b0]at b3;rw[c0,b1]at b4;nlinarith[_m c3 c1,_m c4 (E1.mpr c2)]
lemma qZ {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (m:∀x y,0 < TY x y) (n:∀x,∑y,TY x y=1) (o:∀x z,0 < TZ x z) (r:∀x,∑z,TZ x z=1) (α:E) (b5:0<=α) (b8:α<=1) (a:Fin 3->E) (q:Fin kU×Fin kV×Fin 3->E) (hq:zj q) (u0:Fin kU) (v0:Fin kV):∃ x0:Fin 3,
     let q':Fin kU×Fin kV×Fin 3->E:=fun z=>
       if z.1=u0/\z.2.1=v0 then (if z.2.2=x0 then za q (u0,v0) else 0) else q z
     zj q'/\za q'=za q/\xH TY TZ α a q<=xH TY TZ α a q':=by
 let g:Fin 3->Fin kU×Fin kV×Fin 3->E:=fun x0 z=>
   if z.1=u0/\z.2.1=v0 then (if z.2.2=x0 then za q (u0,v0) else 0) else q z
 have e:∀x0,za (g x0)=za q:=fun x0=>funext fun uv=>by
   by_cases h:uv.1=u0/\uv.2=v0
   . rcases h with ⟨rfl,rfl⟩;simp[za,g]
   . simp[za,g,h]
 have d:∀x0,zj (g x0):=fun x0=>⟨fun z=>by dsimp [g];split_ifs;exact _d fun _ _=>hq.1 _;exact le_rfl;exact hq.1 z,
    by have hs:∀p:Fin kU×Fin kV×Fin 3->E,∑z,p z=∑uv,za p uv:=fun p=>by simp only[za,_b]
       rw[hs,e,<-hs,hq.2]⟩
 have b1:0<=za q (u0,v0):=_d fun x _=>hq.1 (u0,v0,x)
 rcases D6 b1 with hm0 | hmpos
 . refine⟨0,d 0,e 0,le_of_eq (_u (xH TY TZ α a) ?_).symm⟩;ext ⟨u,v,x⟩;dsimp [g];split_ifs with h1 h2
   . rcases h1 with ⟨rfl,rfl⟩;have hx:=(_8 fun x' _=>hq.1 (u,v,x')).mp hm0.symm x (_S x);rw[<-hm0,hx]
   . rcases h1 with ⟨rfl,rfl⟩;exact ((_8 fun x' _=>hq.1 (u,v,x')).mp hm0.symm x (_S x)).symm
   . rfl
 . let w:Fin 3->E:=fun x=>q (u0,v0,x)/za q (u0,v0);have i:∀x,0<=w x:=fun x=>_q (hq.1 _) hmpos.le
   have a1:w 0+w 1+w 2=1:=by
     have:∑x:Fin 3,w x=1:=by simp only[w,<-_l];exact D8 hmpos.ne'
     simpa [_A] using this
   have b0:q=fun z=>w 0*g 0 z+w 1*g 1 z+w 2*g 2 z:=by
     ext ⟨u,v,x⟩;dsimp [g]
     by_cases h:u=u0/\v=v0
     . rcases h with ⟨rfl,rfl⟩;fin_cases x <;> simp[w,C2 _ hmpos.ne']
     . simp only[h,↓reduceIte]
       have:w 0*q (u,v,x)+w 1*q (u,v,x)+w 2*q (u,v,x)=(w 0+w 1+w 2)*q (u,v,x):=by ring
       rw[this,a1,B1]
   have h3:xH TY TZ α a q<=w 0*xH TY TZ α a (g 0)+w 1*xH TY TZ α a (g 1)+w 2*xH TY TZ α a (g 2):=by
     by_cases hw0:w 0=1
     . have c1:w 1=0:=(by linarith[i 1,i 2]);have c2:w 2=0:=by linarith[i 1,i 2]
       rw[show q=g 0 by rw[b0];ext z;simp[hw0,c1,c2],hw0,c1,c2];simp
     . have j:0 < 1-w 0:=by linarith[i 1,i 2,_Q (by linarith[i 1,i 2]) hw0]
       let t1:=w 1/(1-w 0);have b2:0<=t1:=_q (i 1) j.le
       have b3:t1<=1:=(div_le_one j).mpr (by linarith[i 2])
       have b4:1-t1=w 2/(1-w 0):=(by dsimp [t1];field_simp [j.ne'];linarith);let a0:=fun z=>t1*g 1 z+(1-t1)*g 2 z
       have a3:zj a0:=⟨fun z=>_1 (_p b2 ((d 1).1 z)) (_p (E1.mpr b3) ((d 2).1 z)),
          by simp only[a0,_g,<-_j,(d 1).2,(d 2).2];ring⟩
       have a2:za a0=za q:=funext fun uv=>by
         simp only[za,a0,_g,<-_j];have h1:=E7 (e 1) uv;have h2:=E7 (e 2) uv;simp only[za]at h1 h2;rw[h1,h2];ring
       have c0:q=fun z=>w 0*g 0 z+(1-w 0)*a0 z:=by rw[b0];ext z;dsimp [a0];rw[b4];dsimp [t1];field_simp [j.ne'];ring
       have d1:=vt TY TZ m n o r α b5 b8 a
         (g 0) a0 (d 0) a3 (by rw[e,a2]) (w 0) (i 0) (by linarith)
       have c4:=vt TY TZ m n o r α b5 b8 a
         (g 1) (g 2) (d 1) (d 2) (by rw[e,e]) t1 b2 b3
       have c3:=_m c4 j.le
       have d0:(1-w 0)*(t1*xH TY TZ α a (g 1)+(1-t1)*xH TY TZ α a (g 2))=w 1*xH TY TZ α a (g 1)+w 2*xH TY TZ α a (g 2):=by rw[b4];dsimp [t1];field_simp [j.ne']
       rw[c0];linarith
   rcases Finset.exists_max_image Finset.univ (fun x=>xH TY TZ α a (g x))
     ⟨0,_S 0⟩ with ⟨x0,_,hx0⟩
   refine⟨x0,d x0,e x0,h3.trans ?_⟩;change _<=xH TY TZ α a (g x0);have h0:=hx0 0 (_S 0);have h1:=hx0 1 (_S 1);have h2:=hx0 2 (_S 2);have hb:w 0*xH TY TZ α a (g 0)+w 1*xH TY TZ α a (g 1)+w 2*xH TY TZ α a (g 2)<=(w 0+w 1+w 2)*xH TY TZ α a (g x0):=by nlinarith[i 0,i 1,i 2,h0,h1,h2]
   rwa [a1,B1]at hb
lemma zP {m n:ℕ} (TY TZ:Fin 3->Fin 3->E) (d:∀x y,0 < TY x y) (e:∀x,∑y,TY x y=1) (g:∀x z,0 < TZ x z) (i:∀x,∑z,TZ x z=1) (α:E) (a1:0<=α) (a2:α<=1) (a:Fin 3->E) (q:Fin m×Fin n×Fin 3->E) (hq:zj q):∃ f:Fin m×Fin n->Fin 3,
     let j:Fin m×Fin n×Fin 3->E:=fun z=>
       if z.2.2=f (z.1,z.2.1) then za q (z.1,z.2.1) else 0
     zj j/\xH TY TZ α a q<=xH TY TZ α a j:=by
 suffices h:∀S:Finset (Fin m×Fin n),∃ (j:Fin m×Fin n×Fin 3->E) (f:Fin m×Fin n->Fin 3),zj j/\za j=za q/\xH TY TZ α a q<=xH TY TZ α a j/\∀uv ∈ S,∀x,j (uv.1,uv.2,x)=if x=f uv then za q uv else 0 by
   rcases h Finset.univ with ⟨j,f,hq',_,hle,hdet⟩;have o:j=fun z=>if z.2.2=f (z.1,z.2.1) then za q (z.1,z.2.1) else 0:=funext fun ⟨u,v,x⟩=>hdet (u,v) (_S _) x;exact⟨f,o ▸ hq',o ▸ hle⟩
 intro S;induction S using Finset.induction_on with
 | empty=>exact⟨q,fun _=>0,hq,rfl,le_rfl,fun _ h=>absurd h (Finset.notMem_empty _)⟩
 | @insert uv0 S hnot ih=>
   rcases ih with ⟨q1,f1,hq1,hm1,hle1,hdet1⟩
   rcases qZ TY TZ d e g i α a1 a2 a q1 hq1 uv0.1 uv0.2 with
     ⟨x0,hq2,hm2,hle2⟩
   refine⟨_,fun uv=>if uv=uv0 then x0 else f1 uv,hq2,hm2.trans hm1,hle1.trans hle2,fun uv huv x=>?_⟩
   rcases Finset.mem_insert.mp huv with rfl | hS
   . simp[hm1]
   . have r:uv≠uv0:=fun h=>hnot (h ▸ hS);have a0:¬(uv.1=uv0.1/\uv.2=uv0.2):=fun ⟨h1,h2⟩=>r (_v h1 h2);simp only[a0,r,↓reduceIte];exact hdet1 uv hS x
def xI {d e:ℕ} (q:Fin (d+1)×Fin e×Fin 3->E) (u0:Fin (d+1)):Fin d×Fin e×Fin 3->E:=fun z=>q (u0.succAbove z.1,z.2.1,z.2.2)
lemma x9 {n kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) (q:Fin (n+1)×Fin kV×Fin 3->E) (hq:zj q) (u0:Fin (n+1)) (h0:zw q u0=0):zj (xI q u0)/\xH TY TZ α a (xI q u0)=xH TY TZ α a q:=by
 have e:=u8 hq h0
 have d:∀f:Fin (n+1)->E,f u0=0->∑u:Fin n,f (u0.succAbove u)=∑u:Fin (n+1),f u:=fun f hf=>by
   linarith[Fin.sum_univ_succAbove f u0]
 have m:zj (xI q u0):=⟨fun _=>hq.1 _,by
   simp only[xI,_b];rw[d (fun u=>∑v,∑x,q (u,v,x)) h0];simpa [_b] using hq.2⟩
 have g:zO (xI q u0)=zO q:=funext fun x=>d (fun u=>∑v,q (u,v,x)) (_f fun v _=>e v x)
 have o:zx TY (xI q u0)=zx TY q:=funext fun y=>by simp[zx,g]
 have r:zT TZ (xI q u0)=zT TZ q:=funext fun z=>by simp[zT,g]
 have j:zt TZ (xI q u0)=zt TZ q:=funext fun ⟨v,z⟩=>d (fun u=>∑x,q (u,v,x)*TZ x z) (_f fun x _=>by simp[e v x])
 have h:z7 (za (xI q u0))=z7 (za q):=by
   simp only[z7,_b,za,xI]
   exact d (fun u=>∑v,negMulLog (∑x,q (u,v,x))) (_f fun v _=>by simp[e v])
 have i:z7 (zp TY (xI q u0))=z7 (zp TY q):=by
   simp only[z7,_b,zp,xI]
   exact d (fun u=>∑y,negMulLog (∑v,∑x,q (u,v,x)*TY x y))
     (_f fun y _=>by simp[e])
 exact⟨m,by simp only[xH,g,o,r,j,h,i]⟩
noncomputable def x5 {d e:ℕ} (TY:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (g:Fin d->E) (y:Fin 3):E:=(∑u:Fin d,zp TY q (u,y)*g u)/zx TY q y
noncomputable def xr {d e:ℕ} (TZ:Fin 3->Fin 3->E) (q:Fin d×Fin e×Fin 3->E) (g:Fin d->E) (z:Fin 3):E:=(∑u:Fin d,zp TZ q (u,z)*g u)/zT TZ q z
noncomputable def zJ {e g:ℕ} (TZ:Fin 3->Fin 3->E) (q:Fin e×Fin g×Fin 3->E) (h:Fin e->E) (d:Fin g×Fin 3):E:=
 if zt TZ q d=0 then 0
 else (∑u:Fin e,(∑x:Fin 3,q (u,d.1,x)*TZ x d.2)*h u)/zt TZ q d
noncomputable def tt {e g:ℕ} (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) (q:Fin e×Fin g×Fin 3->E) (d:Fin e->E):E:=(1-α)*(∑y:Fin 3,(zx TY q y*x5 TY q d y)*(-log (zx TY q y)))+α*(∑z:Fin 3,(zT TZ q z*xr TZ q d z)*(-log (zT TZ q z)))+(∑uv:Fin e×Fin g,(za q uv*d uv.1)*(-log (za q uv))) -
 (∑uy:Fin e×Fin 3,(zp TY q uy*d uy.1)*(-log (zp TY q uy))) -
 (∑vz:Fin g×Fin 3,(zt TZ q vz*zJ TZ q d vz)*(-log (zt TZ q vz)))+∑x:Fin 3,(∑u:Fin e,∑v:Fin g,q (u,v,x)*d u)*a x
lemma um {g m:ℕ} {T:Fin 3->Fin 3->E} (i:∀x y,0 < T x y) {q:Fin g×Fin m×Fin 3->E} (j:zj q) (e:Fin g->E) (d:E) (y:Fin 3):zx T (fun z=>q z*(1+d*e z.1)) y=zx T q y*(1+d*x5 T q e y):=by
 conv_lhs=>rw[<-uQ]
 have h:∀u,zp T (fun z=>q z*(1+d*e z.1)) (u,y)=zp T q (u,y)*(1+d*e u):=fun u=>by
   simp only[zp,_i];exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
 simp_rw[h];simp only[A7,_V,_g,uQ,x5];rw[<-_W,A4 (zx T q y) d,_W,C1 _ (xv i j y).ne',_j]
 congr 1;exact _a rfl fun _ _=>by ring
lemma tG {h i:ℕ} {TZ:Fin 3->Fin 3->E} (e:∀x z,0 < TZ x z) {q:Fin h×Fin i×Fin 3->E} (m:zj q) (j:Fin h->E) (g:E) (d:Fin i×Fin 3):zt TZ (fun z=>q z*(1+g*j z.1)) d=zt TZ q d*(1+g*zJ TZ q j d):=by
 rcases d with ⟨v,z⟩
 by_cases h0:zt TZ q (v,z)=0
 . rw[h0,B2]
   exact _f fun u _=>_f fun x _=>by simp[wt e m h0 u x]
 . simp only[zJ,h0,↓reduceIte];rw[A7,_V,<-_W,A4 (zt TZ q (v,z)) g,_W,C1 _ h0,_j];simp only[zt,<-_g];refine _a rfl fun u _=>?_;rw[_i,_j,<-_g]
   exact _a rfl fun _ _=>by ring
lemma wa {i n:ℕ} {T:Fin 3->Fin 3->E} (g:∀x y,0 < T x y) {q:Fin i×Fin n×Fin 3->E} (h:zj q) {m:Fin i->E} {j:E} (e:zj (fun z=>q z*(1+j*m z.1))) (y:Fin 3):0<=1+j*x5 T q m y:=by have d:=(xv g e y).le;rw[um g h]at d;exact _9 d (xv g h y)
lemma yb {j m:ℕ} {TZ:Fin 3->Fin 3->E} (d:∀x z,0 < TZ x z) {q:Fin j×Fin m×Fin 3->E} (i:zj q) {o:Fin j->E} {n:E} (g:zj (fun z=>q z*(1+n*o z.1))) (h:Fin m×Fin 3):0<=1+n*zJ TZ q o h:=by
 by_cases h0:zt TZ q h=0
 . simp[zJ,h0]
 . have e:=uH d g h;rw[tG d i]at e;exact _9 e (_Q (uH d i h) (_2 h0))
lemma wP {e:Type*} [_T e] (d:E) (f g h:e->E):∑i,f i*(d*g i)*h i=d*∑i,(f i*g i)*h i:=by
 rw[_j];exact _a rfl fun _ _=>by ring
lemma yA {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (h:∀x y,0 < TY x y) (m:∀x,∑y,TY x y=1) (d:∀x z,0 < TZ x z) (n:∀x,∑z,TZ x z=1) (α:E) (a:Fin 3->E) (q:Fin kU×Fin kV×Fin 3->E) (o:zj q) (g:Fin kU->E) (j:∑u:Fin kU,zw q u*g u=0) (e:E) (a2:∀u:Fin kU,0<=1+e*g u):
   let i:Fin kU×Fin kV×Fin 3->E:=fun z=>q z*(1+e*g z.1)
   zj i/\xH TY TZ α a i=xH TY TZ α a q+e*tt TY TZ α a q g+(∑vz:Fin kV×Fin 3,zt TZ q vz*uq (e*zJ TZ q g vz)) -
     (1-α)*(∑y:Fin 3,zx TY q y*uq (e*x5 TY q g y)) -
     α*(∑z:Fin 3,zT TZ q z*uq (e*xr TZ q g z)):=by
 intro i
 have r:zj i:=⟨fun z=>_p (o.1 z) (a2 z.1),by
   have h1:∑z,i z=(∑z,q z)+e*∑u,zw q u*g u:=by
     simp only[i,A7,_V,_g,zw,_b];congr 1;simp only[_j,_i]
     exact _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by ring
   rw[h1,o.2,j,B3,B4]⟩
 refine⟨r,?_⟩
 have b3:∀uv,za i uv=za q uv*(1+e*g uv.1):=fun _=>by simp only[za,i,_i]
 have b4:∀uy,zp TY i uy=zp TY q uy*(1+e*g uy.1):=fun _=>by
   simp only[zp,i,_i];exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
 have b8:∑uv:Fin kU×Fin kV,za q uv*(e*g uv.1)=0:=by
   have:∑uv:Fin kU×Fin kV,za q uv*(e*g uv.1)=e*∑u,zw q u*g u:=by
     simp only[_b,za,zw,_j,_i]
     exact _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by ring
   rw[this,j,B3]
 have a1:∀(T:Fin 3->Fin 3->E),(∀x,∑y,T x y=1)->∑uy:Fin kU×Fin 3,zp T q uy*(e*g uy.1)=0:=fun T hTs=>by
   have:∑uy:Fin kU×Fin 3,zp T q uy*(e*g uy.1)=e*∑u,zw q u*g u:=by
     simp only[_b,<-_i,vJ hTs,_j]
     exact _a rfl fun _ _=>by ring
   rw[this,j,B3]
 have b5:∀(T:Fin 3->Fin 3->E),(∀x y,0 < T x y)->(∀x,∑y,T x y=1)->∑y:Fin 3,zx T q y*(e*x5 T q g y)=0:=fun T hT hTs=>by
   have ht:∀y,zx T q y*(e*x5 T q g y)=∑u,zp T q (u,y)*(e*g u):=fun y=>by
     dsimp [x5];rw[<-_W,A4 (zx T q y) e,_W,C1 _ (xv hT o y).ne',_j]
     exact _a rfl fun _ _=>by ring
   simp_rw[ht];rw[_k];simpa [_b] using a1 T hTs
 have c0:∑vz:Fin kV×Fin 3,zt TZ q vz*(e*zJ TZ q g vz)=0:=by
   have ht:∀vz:Fin kV×Fin 3,zt TZ q vz*(e*zJ TZ q g vz)=∑u,(∑x,q (u,vz.1,x)*TZ x vz.2)*(e*g u):=fun ⟨v,z⟩=>by
     by_cases h0:zt TZ q (v,z)=0
     . rw[h0,B2]
       exact (_f fun u _=>by simp[wt d o h0 u]).symm
     . simp only[zJ,h0,↓reduceIte];rw[<-_W,A4 (zt TZ q (v,z)) e,_W,C1 _ h0,_j]
       exact _a rfl fun _ _=>by ring
   simp_rw[ht,_b];rw[_a rfl (fun _ _=>_k),_k]
   have:∑u:Fin kU,∑v:Fin kV,∑z:Fin 3,(∑x,q (u,v,x)*TZ x z)*(e*g u)=∑u:Fin kU,∑z:Fin 3,zp TZ q (u,z)*(e*g u):=_a rfl fun u _=>by
       rw[_k];exact _a rfl fun _ _=>by simp only[zp,_i]
   rw[this];simpa [_b] using a1 TZ n
 have c1:=wE (zx TY q) (fun y=>e*x5 TY q g y)
   (fun y=>(xv h o y).le) (wa h o r) (b5 TY h m)
 have c2:=wE (zT TZ q) (fun z=>e*xr TZ q g z)
   (fun z=>(xv d o z).le) (wa d o r) (b5 TZ d n)
 have a3:=wE (za q) (fun uv=>e*g uv.1)
   (fun uv=>_d fun _ _=>o.1 _) (fun uv=>a2 uv.1) b8
 have b0:=wE (zp TY q) (fun uy=>e*g uy.1)
   (fun uy=>uG h o uy.1 uy.2) (fun uy=>a2 uy.1) (a1 TY m)
 have b1:=wE (zt TZ q) (fun vz=>e*zJ TZ q g vz)
   (uH d o) (yb d o r) c0
 have a0:(∑uv:Fin kU×Fin kV,za q uv*uq (e*g uv.1))=∑uy:Fin kU×Fin 3,zp TY q uy*uq (e*g uy.1):=by simp only[_b,<-_i,vJ m];rfl
 have b2:∑x:Fin 3,zO i x*a x=(∑x,zO q x*a x)+e*∑x,(∑u,∑v,q (u,v,x)*g u)*a x:=by
   simp only[zO,i,A7,_V,_g,A8,_j];congr 1;refine _a rfl fun x _=>?_;simp only[_i,_j]
   exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
 rw[xH,show zx TY i=_ from funext (um h o g e),
   show zT TZ i=fun z=>zT TZ q z*(1+e*xr TZ q g z) from funext (um d o g e),
   show za i=_ from funext b3,show zp TY i=_ from funext b4,
   show zt TZ i=_ from funext (tG d o g e),c1,c2,a3,b0,b1,wP,wP,wP,wP,wP,a0,b2]
 simp only[xH,tt];ring
lemma pI {t:E} (e:-1<=t):0<=uq t:=by
 simp only[uq,negMulLog,neg_mul,neg_neg]
 rcases D6 (show 0<=1+t by linarith) with h0 | hpos
 . rw[<-h0];simp;linarith
 . have d:=_7 (inv_pos.mpr hpos);rw[log_inv]at d
   have:=_m d hpos.le
   have:(1+t)*((1+t)⁻¹-1)=-t:=by field_simp [hpos.ne'];ring
   linarith
lemma o6 {t:E} (e:-1<=t):uq t<=t^2:=by
 simp only[uq,negMulLog,neg_mul,neg_neg]
 rcases D6 (show 0<=1+t by linarith) with h0 | hpos
 . rw[show t=-1 by linarith];norm_num
 . have d:log (1+t)<=t:=(by linarith[_7 hpos]);nlinarith[_m d hpos.le]
lemma tH {h i:ℕ} {TZ:Fin 3->Fin 3->E} (d:∀x z,0 < TZ x z) {q:Fin h×Fin i×Fin 3->E} (g:zj q) {m:Fin h->E} {j:E} (e:zj (fun z=>q z*(1+j*m z.1))):0<=∑vz:Fin i×Fin 3,zt TZ q vz*uq (j*zJ TZ q m vz):=_d fun vz _=>_p (uH d g vz)
   (pI (by linarith[yb d g e vz]))
lemma xU {k:ℕ} {w e:Fin k->E} (i:∀u,0 < w u) (g:∑u,w u*e u=0) (d:∃ u,e u≠0):∃ u,e u < 0:=by
 by_contra h;push Not at h;rcases d with ⟨u1,hu1⟩
 linarith[_P (_U (i u1) (_Q (h u1) hu1.symm))
   (_D (fun u _=>_p (i u).le (h u)) (_S u1))]
lemma wq {k:ℕ} {d:Fin k->E} (e:∃ u,d u < 0):∃ u0,d u0 < 0/\∀u,d u < 0->-(d u0)⁻¹<=-(d u)⁻¹:=by
 rcases e with ⟨u,hu⟩
 rcases Finset.exists_min_image (Finset.univ.filter fun i=>d i < 0) (fun i=>-(d i)⁻¹)
   ⟨u,G5.mpr ⟨_S u,hu⟩⟩ with ⟨u0,hm,hmin⟩
 exact⟨u0,(G5.mp hm).2,fun i hi=>hmin i (G5.mpr ⟨_S i,hi⟩)⟩
lemma yU {k:ℕ} {d:Fin k->E} {h:E} (g:0 < h) (e:∀u,d u < 0->h<=-(d u)⁻¹) (u:Fin k):0<=1+h*d u:=by
 by_cases hu:d u < 0
 . have:=G6 (e u hu) hu.le
   have:-(d u)⁻¹*d u=-1:=by field_simp [hu.ne]
   linarith
 . push Not at hu;linarith[_p g.le hu]
lemma xT {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (m:∀x y,0 < TY x y) (n:∀x,∑y,TY x y=1) (g:∀x z,0 < TZ x z) (o:∀x,∑z,TZ x z=1) (α:E) (a:Fin 3->E) (q:Fin (kU+1)×Fin kV×Fin 3->E) (hq:zj q) (e:Fin (kU+1)->E) (a1:∃ u,zw q u > 0/\e u≠0) (i:∀x:Fin 3,∑u:Fin (kU+1),∑v:Fin kV,q (u,v,x)*e u=0):∃ q':Fin kU×Fin kV×Fin 3->E,zj q'/\xH TY TZ α a q<=xH TY TZ α a q':=by
 by_cases hzero:∃ u0:Fin (kU+1),zw q u0=0
 . rcases hzero with ⟨u0,hu0⟩;rcases x9 TY TZ α a q hq u0 hu0 with ⟨hpmf',heq⟩;exact⟨xI q u0,hpmf',le_of_eq heq.symm⟩
 push Not at hzero
 have j:∀u,0 < zw q u:=fun u=>_Q (tF hq u) (_2 (hzero u))
 have d:∑u,zw q u*e u=0:=by
   have:∑u,zw q u*e u=∑x,∑u,∑v,q (u,v,x)*e u:=by simp only[zw,_i];rw[_a rfl (fun _ _=>_k),_k]
   rw[this];exact _f fun x _=>i x
 have a2:∃ u,e u≠0:=by rcases a1 with ⟨u,_,hu⟩;exact⟨u,hu⟩
 have r:∀ ψ:Fin (kU+1)->E,(∑u,zw q u*ψ u=0)->(∀x,∑u,∑v,q (u,v,x)*ψ u=0)->(∃ u,ψ u < 0)->0<=tt TY TZ α a q ψ->∃ q':Fin kU×Fin kV×Fin 3->E,zj q'/\xH TY TZ α a q<=xH TY TZ α a q':=by
   intro ψ hψ_zero hψ_X hψ_neg hdG;rcases wq hψ_neg with ⟨u0,hψ0,hu0_min⟩;let ε:=-(ψ u0)⁻¹;have h:0 < ε:=neg_pos.mpr (inv_lt_zero.mpr hψ0);have b0:=yU h hu0_min
   have a3:1+ε*ψ u0=0:=(by dsimp [ε];field_simp [hψ0.ne];ring);rcases yA TY TZ m n g o α a q hq ψ hψ_zero ε b0 with ⟨hpmfε,hGε⟩
   have hc:∀(T:Fin 3->Fin 3->E) y,x5 T q ψ y=0:=fun T y=>by
     dsimp [x5]
     have b4:∑u,zp T q (u,y)*ψ u=0:=by
       simp only[zp,_i];rw[_a rfl (fun _ _=>_k),_k]
       have:∀x,∑u,∑v,q (u,v,x)*T x y*ψ u=(∑u,∑v,q (u,v,x)*ψ u)*T x y:=fun x=>by
         simp only[_i]
         exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
       simp_rw[this,hψ_X,B2,_E]
     rw[b4,zero_div]
   have b8:xH TY TZ α a q<=xH TY TZ α a (fun z=>q z*(1+ε*ψ z.1)):=by rw[hGε];simp only[hc TY,show xr TZ q ψ=x5 TZ q ψ from rfl,hc TZ,B3,os,_E,sub_zero];nlinarith[_p h.le hdG,tH g hq hpmfε]
   have b2:zw (fun z=>q z*(1+ε*ψ z.1)) u0=0:=by simp only[zw,a3,B3,_E]
   rcases x9 TY TZ α a _ hpmfε u0 b2 with ⟨hpmf',heq'⟩;exact⟨xI _ u0,hpmf',b8.trans (le_of_eq heq'.symm)⟩
 by_cases hd:0<=tt TY TZ α a q e
 . exact r e d i (xU j d a2) hd
 . push Not at hd
   have b5:∑u,zw q u*(-e u)=0:=by simp[mul_neg,sum_neg_distrib,d]
   have c2:∀x,∑u,∑v,q (u,v,x)*(-e u)=0:=fun x=>by simp[mul_neg,sum_neg_distrib,i x]
   have b3:∃ u,-e u < 0:=xU j b5 (by rcases a2 with ⟨u,hu⟩;exact⟨u,neg_ne_zero.mpr hu⟩)
   have a0:0<=tt TY TZ α a q (fun u=>-e u):=by
     have c0:∀y,x5 TY q (fun u=>-e u) y=-x5 TY q e y:=fun _=>by
       simp[x5,mul_neg,sum_neg_distrib,neg_div]
     have c1:∀z,xr TZ q (fun u=>-e u) z=-xr TZ q e z:=fun _=>by
       simp[xr,mul_neg,sum_neg_distrib,neg_div]
     have b1:∀vz,zJ TZ q (fun u=>-e u) vz=-zJ TZ q e vz:=fun _=>by
       dsimp [zJ];split_ifs <;> simp[mul_neg,sum_neg_distrib,neg_div]
     have:tt TY TZ α a q (fun u=>-e u)=-tt TY TZ α a q e:=by simp only[tt,c0,c1,b1,mul_neg,neg_mul,sum_neg_distrib];ring
     linarith
   exact r (fun u=>-e u) b5 c2 b3 a0
lemma wp {m n:ℕ} (h:n < m) (f:(Fin m->E) →ₗ[E] (Fin n->E)):∃ x:Fin m->E,x≠0/\f x=0:=by
 by_contra h0;push Not at h0
 have d:Function.Injective f:=by rw[<-LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro x hx;by_contra hne;exact h0 x hne hx
 have e:=LinearMap.finrank_le_finrank_of_injective d;simp only[Module.finrank_fin_fun]at e;omega
lemma u4 (TY TZ:Fin 3->Fin 3->E) (e:∀x y,0 < TY x y) (g:∀x,∑y,TY x y=1) (h:∀x z,0 < TZ x z) (i:∀x,∑z,TZ x z=1) (α:E) (a:Fin 3->E):∀(j m:ℕ) (q:Fin j×Fin m×Fin 3->E),zj q-> ∃ (d:ℕ) (n:Fin d×Fin m×Fin 3->E),d<=3/\zj n/\xH TY TZ α a q<=xH TY TZ α a n:=by
 intro j;induction j with
 | zero=>intro m q hq;exact⟨0,q,by omega,hq,le_rfl⟩
 | succ j ih=>
   intro m q hq
   by_cases hle:j+1<=3
   . exact⟨j+1,q,hle,hq,le_rfl⟩
   . by_cases hz:∃ u0:Fin (j+1),zw q u0=0
     . rcases hz with ⟨u0,hu0⟩;rcases x9 TY TZ α a q hq u0 hu0 with ⟨hq1,heq1⟩;rcases ih m (xI q u0) hq1 with ⟨d,n,hkU',hq',hG'⟩;exact⟨d,n,hkU',hq',heq1.symm.le.trans hG'⟩
     . push Not at hz
       let f:(Fin (j+1)->E) →ₗ[E] (Fin 3->E):=
         { toFun := fun φ x => ∑ u, ∑ v, q (u, v, x) * φ u
           map_add':=fun _ _=>funext fun _=>by simp only[Pi.add_apply,A7,_g]
           map_smul':=fun _ _=>funext fun _=>by
             simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,_j]
             exact _a rfl fun _ _=>_a rfl fun _ _=>by ring }
       rcases wp (by omega) f with ⟨φ,hφ_ne,hφ_ker⟩
       rcases Function.ne_iff.mp hφ_ne with ⟨u,hu⟩
       rcases xT TY TZ e g h i α a q hq φ
         ⟨u,_Q (tF hq u) (_2 (hz u)),hu⟩ (fun x=>E7 hφ_ker x) with ⟨q1,hq1,hG1⟩
       rcases ih m q1 hq1 with ⟨d,n,hkU',hq',hG'⟩;exact⟨d,n,hkU',hq',hG1.trans hG'⟩
lemma qg (TY TZ:Fin 3->Fin 3->E) (d:∀x y,0 < TY x y) (e:∀x,∑y,TY x y=1) (g:∀x z,0 < TZ x z) (h:∀x,∑z,TZ x z=1) (α:E) (a:Fin 3->E) {n m:ℕ} (q:Fin n×Fin m×Fin 3->E) (r:zj q):∃ (i j:ℕ) (o:Fin i×Fin j×Fin 3->E),i<=3/\j<=3/\zj o/\xH TY TZ α a q<=xH TY TZ α a o:=by
 rcases u4 TY TZ d e g h α a n m q r with ⟨i,q1,hkU',hq1,hG1⟩
 rcases u4 TZ TY g h d e (1-α) a m i (ze q1)
   (zr hq1) with ⟨j,q2,hkV',hq2,hG2⟩
 refine⟨i,j,ze q2,hkU',hkV',zr hq2,?_⟩;rw[zZ]at hG2;rw[G_T_swapUV'];linarith
lemma wG {y i:ℕ} (TZ:Fin 3->Fin 3->E) (e:∀x z,0 < TZ x z) (q:Fin y×Fin i×Fin 3->E) (hq:zj q) (g:Fin y->E) (m:E) (n:∀vz,0<=1+m*zJ TZ q g vz):∑z:Fin 3,zT TZ q z*uq (m*xr TZ q g z)<=∑vz:Fin i×Fin 3,zt TZ q vz*uq (m*zJ TZ q g vz):=by
 rw[_b,_k];refine _e fun z _=>?_;have d:0 < zT TZ q z:=xv e hq z
 have h:∑v:Fin i,zt TZ q (v,z)=zT TZ q z:=by simp only[zt,zT,zO,_i];rw[_k,_a rfl (fun _ _=>_k),_k]
 let w:Fin i->E:=fun v=>zt TZ q (v,z)/zT TZ q z
 have hj:=qT.map_sum_le (t:=Finset.univ) (w:=w) (p:=fun v=>m*zJ TZ q g (v,z))
   (fun v _=>_q (uH e hq (v,z)) d.le)
   (by simp only[w,<-_l,h,D8 d.ne'])
   (fun v _=>Set.mem_Ici.mpr (by linarith[n (v,z)]))
 have o:∑v:Fin i,w v*(m*zJ TZ q g (v,z))=m*xr TZ q g z:=by
   have r:∑v:Fin i,zt TZ q (v,z)*zJ TZ q g (v,z)=∑u:Fin y,zp TZ q (u,z)*g u:=by
     have ht:∀v:Fin i,zt TZ q (v,z)*zJ TZ q g (v,z)=∑u:Fin y,(∑x:Fin 3,q (u,v,x)*TZ x z)*g u:=fun v=>by
       by_cases h0:zt TZ q (v,z)=0
       . rw[h0,B2]
         exact (_f fun u _=>by simp[wt e hq h0 u]).symm
       . simp only[zJ,h0,↓reduceIte,C1 _ h0]
     simp_rw[ht];rw[_k]
     exact _a rfl fun _ _=>by simp only[zp,_i]
   dsimp [w,xr]
   have:∑v:Fin i,zt TZ q (v,z)/zT TZ q z*(m*zJ TZ q g (v,z))=m*((∑v:Fin i,zt TZ q (v,z)*zJ TZ q g (v,z))/zT TZ q z):=by
     rw[_l,_j];exact _a rfl fun _ _=>by ring
   rw[this,r]
 simp only[smul_eq_mul]at hj;rw[o]at hj;have j:=_m hj d.le;rw[_j]at j
 exact j.trans_eq (_a rfl fun _ _=>by dsimp [w];field_simp [d.ne'])
lemma w7 {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (g:∀x y,0 < TY x y) (r:∀x,∑y,TY x y=1) (e:∀x z,0 < TZ x z) (v:∀x,∑z,TZ x z=1) (α:E) (b3:0<=α) (a3:α<=1) (a:Fin 3->E) (q:Fin kU×Fin kV×Fin 3->E) (hq:zj q) (h:Fin kU->E) (o:∑u:Fin kU,zw q u*h u=0) (b2:∀ ε:E,zj (fun w=>q w*(1+ε*h w.1))-> xH TY TZ α a (fun w=>q w*(1+ε*h w.1))<=xH TY TZ α a q):tt TY TZ α a q h=0:=by
 let M:E:=1+∑u:Fin kU,|h u|
 have a1:0 < M:=(by linarith[_d fun u (_:u ∈ Finset.univ)=>D4 (h u)]);let C:E:=1+(1-α)*(∑y:Fin 3,zx TY q y*(x5 TY q h y)^2)+α*(∑z:Fin 3,zT TZ q z*(xr TZ q h z)^2)
 have m:0 < C:=by have h1:0<=∑y,zx TY q y*(x5 TY q h y)^2:=_d fun y _=>_p (xv g hq y).le (E8 _);have h2:0<=∑z,zT TZ q z*(xr TZ q h z)^2:=_d fun z _=>_p (xv e hq z).le (E8 _);nlinarith[E1.mpr a3]
 have n:∀ ε:E,|ε|<=(2*M)⁻¹->ε*tt TY TZ α a q h<=C*ε^2:=by
   intro ε hε_abs
   have b1:∀u:Fin kU,0<=1+ε*h u:=fun u=>by
     have b4:|h u|<=M:=by
       linarith[_D (f:=fun i=>|h i|) (fun _ _=>D4 _) (_S u)]
     have h1:|ε*h u|<=1/2:=by
       rw[abs_mul];calc |ε| * |h u|<=(2*M)⁻¹*M:=mul_le_mul hε_abs b4 (D4 _) (by positivity)
         _=1/2:=by field_simp [a1.ne']
     linarith[(abs_le.mp h1).1]
   rcases yA TY TZ g r e v α a q hq h o ε b1 with ⟨hpmfε,hGε⟩;have b8:=b2 ε hpmfε
   have a0:∀(T:Fin 3->Fin 3->E) (hT:∀x y,0 < T x y),∑y,zx T q y*uq (ε*x5 T q h y)<=ε^2*∑y,zx T q y*(x5 T q h y)^2:=fun T hT=>by
     refine (_e fun y _=>_m
       (o6 (by linarith[wa hT hq hpmfε y])) (xv hT hq y).le).trans_eq ?_
     rw[_j];exact _a rfl fun _ _=>by ring
   rw[hGε]at b8;have b5:=tH e hq hpmfε;have b0:∑z,zT TZ q z*uq (ε*xr TZ q h z)<=ε^2*∑z,zT TZ q z*(xr TZ q h z)^2:=a0 TZ e;dsimp [C];nlinarith[_m (a0 TY g) (E1.mpr a3),_m b0 b3,E8 ε]
 by_contra hne;let d:=tt TY TZ α a q h
 let a2:=min ((2*M)⁻¹) (|d|/(2*C))
 have j:0 < a2:=lt_min (by positivity) (_0 (abs_pos.mpr hne) (by positivity))
 have h3:C*a2<=|d|/2:=by
   have:=_m (min_le_right ((2*M)⁻¹) (|d|/(2*C))) m.le
   have:C*(|d|/(2*C))=|d|/2:=by field_simp [m.ne']
   linarith
 rcases lt_or_gt_of_ne hne with hlt | hgt
 . have:=n (-a2) (by rw[abs_neg,E2 j];exact min_le_left _ _)
   rw[abs_of_neg hlt]at h3;nlinarith
 . have:=n a2 (by rw[E2 j];exact min_le_left _ _)
   rw[E2 hgt]at h3;nlinarith
lemma vB {r kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (e:∀x y,0 < TY x y) (g:∀x,∑y,TY x y=1) (i:∀x z,0 < TZ x z) (j:∀x,∑z,TZ x z=1) (α:E) (n:0<=α) (o:α<=1) (a:Fin 3->E) (q:Fin r×Fin kV×Fin 3->E) (hq:zj q) (m:∀q':Fin r×Fin kV×Fin 3->E,zj q'->xH TY TZ α a q'<=xH TY TZ α a q) (v:Fin r->E) (d:∑u:Fin r,zw q u*v u=0):tt TY TZ α a q v=0:=w7 TY TZ e g i j α n o a q hq v d
   (fun _ h=>m _ h)
def wv {d e:ℕ} (_hkU:d<=3) (_hkV:e<=3) (q:Fin d×Fin e×Fin 3->E):Fin 3×Fin 3×Fin 3->E:=fun z=>
   if hu:(z.1:ℕ) < d then
     if hv:(z.2.1:ℕ) < e then q (⟨z.1,hu⟩,⟨z.2.1,hv⟩,z.2.2) else 0
   else 0
lemma qb {r o:ℕ} (g:r<=3) (m:o<=3) (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E) (q:Fin r×Fin o×Fin 3->E) (hq:zj q):zj (wv g m q)/\xH TY TZ α a (wv g m q)=xH TY TZ α a q:=by
 have d:∀{k:ℕ} (hk:k<=3) (f:Fin k->E),∑i:Fin 3,(if h:(i:ℕ) < k then f ⟨i,h⟩ else 0)=∑i:Fin k,f i:=by
   intro k hk f
   have b1:(Finset.univ.filter fun i:Fin 3=>(i:ℕ) < k)=Finset.univ.image (Fin.castLE hk):=by ext i;simp only[G5,_S,true_and,Finset.mem_image];exact⟨fun hi=>⟨⟨i,hi⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩=>hj ▸ j.isLt⟩
   rw[<-Finset.sum_filter_of_ne (p:=fun i:Fin 3=>(i:ℕ) < k)
     (fun i _ hi=>by by_contra h;exact hi (dif_neg h)),b1,Finset.sum_image fun _ _ _ _ h=>Fin.castLE_injective hk h]
   exact _a rfl fun j _=>by simp[Fin.castLE,j.isLt]
 have b0:zj (wv g m q):=⟨fun z=>by dsimp [wv];split_ifs <;> [exact hq.1 _;exact le_rfl;exact le_rfl],by
     simp only[_b,wv]
     have h1:∀u:Fin 3,∑v:Fin 3,∑x:Fin 3,(if e:(u:ℕ) < r then if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0 else 0)=
         if e:(u:ℕ) < r then ∑v:Fin o,∑x:Fin 3,q (⟨u,e⟩,v,x) else 0:=fun u=>by
       by_cases e:(u:ℕ) < r
       . simp only[e,↓reduceDIte]
         have h2:∀v:Fin 3,∑x:Fin 3,(if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0)=
             if n:(v:ℕ) < o then ∑x:Fin 3,q (⟨u,e⟩,⟨v,n⟩,x) else 0:=fun v=>by split_ifs <;> simp
         simp_rw[h2];exact d m (fun v=>∑x:Fin 3,q (⟨u,e⟩,v,x))
       . simp[e]
     simp_rw[h1];rw[d g (fun u=>∑v:Fin o,∑x:Fin 3,q (u,v,x))];simpa [_b] using hq.2⟩
 have a0:zO (wv g m q)=zO q:=funext fun x=>by
   simp only[zO,wv]
   have h1:∀u:Fin 3,∑v:Fin 3,(if e:(u:ℕ) < r then if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0 else 0)=
       if e:(u:ℕ) < r then ∑v:Fin o,q (⟨u,e⟩,v,x) else 0:=fun u=>by
     by_cases e:(u:ℕ) < r
     . simp only[e,↓reduceDIte];exact d m (fun v=>q (⟨u,e⟩,v,x))
     . simp[e]
   simp_rw[h1];exact d g (fun u=>∑v:Fin o,q (u,v,x))
 have b2:zx TY (wv g m q)=zx TY q:=funext fun y=>by simp[zx,a0]
 have b3:zT TZ (wv g m q)=zT TZ q:=funext fun z=>by simp[zT,a0]
 have a1:z7 (za (wv g m q))=z7 (za q):=by
   simp only[z7,_b,za,wv]
   have h1:∀u:Fin 3,∑v:Fin 3,negMulLog (∑x:Fin 3,(if e:(u:ℕ) < r then if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0 else 0))=
       if e:(u:ℕ) < r then ∑v:Fin o,negMulLog (∑x:Fin 3,q (⟨u,e⟩,v,x)) else 0:=fun u=>by
     by_cases e:(u:ℕ) < r
     . simp only[e,↓reduceDIte]
       have h2:∀v:Fin 3,negMulLog (∑x:Fin 3,
           if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0)=
           if n:(v:ℕ) < o then negMulLog (∑x:Fin 3,q (⟨u,e⟩,⟨v,n⟩,x)) else 0:=fun v=>by
         split_ifs <;> simp
       simp_rw[h2];exact d m (fun v=>negMulLog (∑x:Fin 3,q (⟨u,e⟩,v,x)))
     . simp[e]
   simp_rw[h1];exact d g (fun u=>∑v:Fin o,negMulLog (∑x:Fin 3,q (u,v,x)))
 have a2:z7 (zp TY (wv g m q))=z7 (zp TY q):=by
   simp only[z7,_b,zp,wv]
   have h1:∀u:Fin 3,∑y:Fin 3,negMulLog (∑v:Fin 3,∑x:Fin 3,(if e:(u:ℕ) < r then if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0 else 0)*TY x y)=
       if e:(u:ℕ) < r then ∑y:Fin 3,negMulLog (∑v:Fin o,∑x:Fin 3,q (⟨u,e⟩,v,x)*TY x y) else 0:=fun u=>by
     by_cases e:(u:ℕ) < r
     . simp only[e,↓reduceDIte];refine _a rfl fun y _=>_u negMulLog ?_
       have h2:∀v:Fin 3,∑x:Fin 3,(if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0)*TY x y=
           if n:(v:ℕ) < o then ∑x:Fin 3,q (⟨u,e⟩,⟨v,n⟩,x)*TY x y else 0:=fun v=>by
         split_ifs <;> simp
       simp_rw[h2];exact d m (fun v=>∑x:Fin 3,q (⟨u,e⟩,v,x)*TY x y)
     . simp[e]
   simp_rw[h1];exact d g (fun u=>∑y:Fin 3,negMulLog (∑v:Fin o,∑x:Fin 3,q (u,v,x)*TY x y))
 have a3:z7 (zt TZ (wv g m q))=z7 (zt TZ q):=by
   simp only[z7,_b,zt,wv]
   have h1:∀v:Fin 3,∑z:Fin 3,negMulLog (∑u:Fin 3,∑x:Fin 3,(if e:(u:ℕ) < r then if n:(v:ℕ) < o then q (⟨u,e⟩,⟨v,n⟩,x) else 0 else 0)*TZ x z)=
       if n:(v:ℕ) < o then ∑z:Fin 3,negMulLog (∑u:Fin r,∑x:Fin 3,q (u,⟨v,n⟩,x)*TZ x z) else 0:=fun v=>by
     by_cases n:(v:ℕ) < o
     . simp only[n,↓reduceDIte];refine _a rfl fun z _=>_u negMulLog ?_
       have h2:∀u:Fin 3,∑x:Fin 3,(if e:(u:ℕ) < r then q (⟨u,e⟩,⟨v,n⟩,x) else 0)*TZ x z=
           if e:(u:ℕ) < r then ∑x:Fin 3,q (⟨u,e⟩,⟨v,n⟩,x)*TZ x z else 0:=fun u=>by
         split_ifs <;> simp
       simp_rw[h2];exact d g (fun u=>∑x:Fin 3,q (u,⟨v,n⟩,x)*TZ x z)
     . simp[n]
   simp_rw[h1];exact d m (fun v=>∑z:Fin 3,negMulLog (∑u:Fin r,∑x:Fin 3,q (u,v,x)*TZ x z))
 exact⟨b0,by simp only[xH,a0,b2,b3,a1,a2,a3]⟩
lemma qv (TY TZ:Fin 3->Fin 3->E) (α:E) (a:Fin 3->E):Continuous (fun q:Fin 3×Fin 3×Fin 3->E=>xH TY TZ α a q):=by
 have d:∀{g:Type} [_T g] (F:(Fin 3×Fin 3×Fin 3->E)->g->E),(∀i,Continuous (fun q=>F q i))->Continuous (fun q=>z7 (F q)):=fun F hF=>continuous_finsetSum _ fun i _=>Real.continuous_negMulLog.comp (hF i);have e:∀x:Fin 3,Continuous (fun q:Fin 3×Fin 3×Fin 3->E=>zO q x):=fun x=>continuous_finsetSum _ fun u _=>continuous_finsetSum _ fun v _=>continuous_apply (u,v,x);unfold xH
 refine (((((D7.mul (d (zx TY) fun y=>continuous_finsetSum _ fun x _=>(e x).mul D7)).add
   (D7.mul (d (zT TZ) fun z=>continuous_finsetSum _ fun x _=>(e x).mul D7))).add
   (d za fun uv=>continuous_finsetSum _ fun x _=>continuous_apply (uv.1,uv.2,x))).sub
   (d (zp TY) fun uy=>continuous_finsetSum _ fun v _=>continuous_finsetSum _ fun x _=>(continuous_apply (uy.1,v,x)).mul D7)).sub
   (d (zt TZ) fun vz=>continuous_finsetSum _ fun u _=>continuous_finsetSum _ fun x _=>(continuous_apply (u,vz.1,x)).mul D7)).add
   (continuous_finsetSum _ fun x _=>(e x).mul D7)
lemma t6 {α:Type*} [_T α]:IsCompact {q:α->E | zj q}:=by
 have d:{q:α->E | zj q} ⊆ Set.pi Set.univ (fun _:α=>Set.Icc (0:E) 1):=fun q hq i _=>⟨hq.1 i,hq.2 ▸ _D (fun j _=>hq.1 j) (_S i)⟩
 have e:IsClosed {q:α->E | ∀i,0<=q i}:=by
   rw[show {q:α->E | ∀i,0<=q i}=⋂ i:α,{q:α->E | 0<=q i} by ext;simp]
   exact isClosed_iInter fun i=>isClosed_le D7 (continuous_apply i)
 exact (isCompact_univ_pi fun _=>isCompact_Icc).of_isClosed_subset
   (e.inter (isClosed_eq (continuous_finsetSum _ fun i _=>continuous_apply i) D7)) d
theorem w6 (TY TZ:Fin 3->Fin 3->E) (d:∀x y,0 < TY x y) (g:∀x,∑y,TY x y=1) (e:∀x z,0 < TZ x z) (j:∀x,∑z,TZ x z=1) (α:E) (d5:0 < α) (d7:α < 1) (a:Fin 3->E):∃ (o r:ℕ) (f:Fin o×Fin r->Fin 3) (q':Fin o×Fin r×Fin 3->E),1<=o/\1<=r/\o+r<=4/\zj q'/\(∀u v x,q' (u,v,x)=if x=f (u,v) then za q' (u,v) else 0)/\∀(kU kV:ℕ) (q:Fin kU×Fin kV×Fin 3->E),zj q-> xH TY TZ α a q<=xH TY TZ α a q':=by
 classical
 have hne:({q:Fin 3×Fin 3×Fin 3->E | zj q}).Nonempty:=⟨fun z=>if z=(0,0,0) then 1 else 0,fun z=>by dsimp;split_ifs <;> norm_num,by simp⟩
 rcases t6.exists_isMaxOn hne (qv TY TZ α a).continuousOn with ⟨q0,hq0_pmf,hq0_max⟩;let M:E:=xH TY TZ α a q0
 have m:∀(kU kV:ℕ) (q:Fin kU×Fin kV×Fin 3->E),zj q->xH TY TZ α a q<=M:=by intro kU kV q hq;rcases qg TY TZ d g e j α a q hq with ⟨kU1,kV1,q1,hkU1,hkV1,hq1,hle1⟩;rcases qb hkU1 hkV1 TY TZ α a q1 hq1 with ⟨hq1p,heq1p⟩;exact hle1.trans (heq1p.symm.le.trans (hq0_max hq1p))
 let P:ℕ->Prop:=fun s=>∃ (kU kV:ℕ) (q:Fin kU×Fin kV×Fin 3->E),kU+kV=s/\zj q/\xH TY TZ α a q=M;have d9:P 6:=⟨3,3,q0,rfl,hq0_pmf,rfl⟩;let s0:=Nat.find ⟨6,d9⟩;have n:∀s < s0,¬P s:=fun s hs=>Nat.find_min ⟨6,d9⟩ hs;rcases Nat.find_spec ⟨6,d9⟩ with ⟨kU,kV,q,hsum_s0,hq_pmf,hq_eqM⟩
 have d1:1<=kU:=by by_contra h;obtain rfl:kU=0:=(by omega);have h0:=hq_pmf.2;simp at h0
 have d2:1<=kV:=by by_contra h;obtain rfl:kV=0:=(by omega);have h0:=hq_pmf.2;simp at h0
 have d3:kU+kV<=4:=by
   by_contra hgt;have h7:4 < kU+kV:=by omega
   have b5:∀u:Fin kU,0 < zw q u:=fun u=>by
     rcases D6 (tF hq_pmf u) with h0 | hpos
     . obtain ⟨o,rfl⟩:∃ o,kU=o+1:=⟨kU-1,by omega⟩
       rcases x9 TY TZ α a q hq_pmf u h0.symm with ⟨hq',heq'⟩
       exact absurd ⟨o,kV,xI q u,rfl,hq',heq'.trans hq_eqM⟩ (n (o+kV) (by omega))
     . exact hpos
   have b8:∀v:Fin kV,0 < xQ q v:=fun v=>by
     rcases D6 (tF (zr hq_pmf) v) with h0 | hpos
     . obtain ⟨r,rfl⟩:∃ r,kV=r+1:=⟨kV-1,by omega⟩
       rcases x9 TZ TY (1-α) a (ze q) (zr hq_pmf) v h0.symm with ⟨hq',heq'⟩
       have hG:xH TY TZ α a (ze (xI (ze q) v))=M:=by rw[G_T_swapUV',heq',zZ,hq_eqM]
       exact absurd ⟨kU,r,ze (xI (ze q) v),rfl,zr hq',hG⟩ (n (kU+r) (by omega))
     . exact hpos
   let b0:(Fin (kU+kV)->E)->Fin kU->E:=fun vec u=>vec (finSumFinEquiv (Sum.inl u));let b3:(Fin (kU+kV)->E)->Fin kV->E:=fun vec v=>vec (finSumFinEquiv (Sum.inr v))
   let L:(Fin (kU+kV)->E) →ₗ[E] (Fin 4->E):=
     { toFun := fun vec i =>
         if hi:(i:ℕ) < 3 then
           (∑u,∑v,q (u,v,⟨i,hi⟩)*b0 vec u)-(∑v,∑u,q (u,v,⟨i,hi⟩)*b3 vec v)
         else ∑u,zw q u*b0 vec u
       map_add':=fun _ _=>funext fun i=>by
         dsimp [b0,b3];split_ifs
         . simp only[A7,_g];ring
         . simp only[A7,_g]
       map_smul':=fun _ _=>funext fun i=>by
         dsimp [b0,b3];split_ifs
         . simp only[_j,A9]
           congr 1 <;> exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
         . simp only[_j];exact _a rfl fun _ _=>by ring }
   rcases wp h7 L with ⟨vec,hvec_ne,hvec_ker⟩;let φ:=b0 vec;let ψ:=b3 vec
   have a1:∀x:Fin 3,(∑u,∑v,q (u,v,x)*φ u)=∑v,∑u,q (u,v,x)*ψ v:=fun x=>by
     have h:=E7 hvec_ker ⟨x.1,by omega⟩;dsimp [L]at h;simp only[x.isLt]at h;exact sub_eq_zero.mp h
   have a0:∑u,zw q u*φ u=0:=by
     have h:=E7 hvec_ker ⟨3,by omega⟩;dsimp [L]at h;simpa using h
   have a3:∑v,xQ q v*ψ v=0:=by
     have h1:∑v,xQ q v*ψ v=∑x,∑v,∑u,q (u,v,x)*ψ v:=by simp only[xQ,_i];rw[_a rfl (fun _ _=>_k),_k]
     have h2:∑u,zw q u*φ u=∑x,∑u,∑v,q (u,v,x)*φ u:=by simp only[zw,_i];rw[_a rfl (fun _ _=>_k),_k]
     rw[h1];simp_rw[<-a1];rw[<-h2,a0]
   have c0:φ≠0:=by
     intro hφ0
     have b2:ψ≠0:=fun hψ0=>hvec_ne (funext fun idx=>by
       rcases finSumFinEquiv.surjective idx with ⟨u | v,rfl⟩
       . exact E7 hφ0 u
       . exact E7 hψ0 v)
     obtain ⟨r,rfl⟩:∃ r,kV=r+1:=⟨kV-1,by omega⟩
     have e2:∀x:Fin 3,∑v,∑u,(ze q) (v,u,x)*ψ v=0:=fun x=>by
       have:=(a1 x).symm;simp only[hφ0,Pi.zero_apply,B3,_E]at this;exact this
     rcases Function.ne_iff.mp b2 with ⟨v,hv⟩
     rcases xT TZ TY e j d g (1-α) a
         (ze q) (zr hq_pmf) ψ ⟨v,b8 v,hv⟩ e2 with ⟨q',hq',hGe⟩
     have hG:xH TY TZ α a (ze q')=M:=by have k2:=m kU r (ze q') (zr hq');rw[zZ,hq_eqM]at hGe;rw[G_T_swapUV']at k2 ⊢;linarith
     exact n (kU+r) (by omega) ⟨kU,r,ze q',rfl,zr hq',hG⟩
   have b2:ψ≠0:=by
     intro hψ0
     obtain ⟨o,rfl⟩:∃ o,kU=o+1:=⟨kU-1,by omega⟩
     have e1:∀x:Fin 3,∑u,∑v,q (u,v,x)*φ u=0:=fun x=>by
       have:=a1 x;simp only[hψ0,Pi.zero_apply,B3,_E]at this;exact this
     rcases Function.ne_iff.mp c0 with ⟨u,hu⟩
     rcases xT TY TZ d g e j α a
         q hq_pmf φ ⟨u,b5 u,hu⟩ e1 with ⟨q',hq',hGe⟩
     exact n (o+kV) (by omega)
       ⟨o,kV,q',rfl,hq',B8 (m o kV q' hq') (hq_eqM.symm.le.trans hGe)⟩
   rcases wq (xU b5 a0 (Function.ne_iff.mp c0)) with ⟨u0,hφ0_neg,hu0_min⟩;rcases wq (xU b8 a3 (Function.ne_iff.mp b2)) with ⟨v0,hψ0_neg,hv0_min⟩;let e3:=-(φ u0)⁻¹;let h3:=-(ψ v0)⁻¹;let ε:=min e3 h3;have b4:0 < ε:=lt_min (neg_pos.mpr (inv_lt_zero.mpr hφ0_neg)) (neg_pos.mpr (inv_lt_zero.mpr hψ0_neg));have h4:=yU b4 (fun u hu=>(min_le_left _ _).trans (hu0_min u hu));have h5:=yU b4 (fun v hv=>(min_le_right _ _).trans (hv0_min v hv));rcases yA TY TZ d g e j α a q hq_pmf φ a0 ε h4 with ⟨hq1_pmf,hG1⟩
   rcases yA TZ TY e j d g (1-α) a (ze q) (zr hq_pmf)
     ψ a3 ε h5 with ⟨hq2_pmf,hG2⟩
   have k0:tt TY TZ α a q φ=0:=vB TY TZ d g e j α d5.le d7.le a
       q hq_pmf (fun q' hq'=>(m kU kV q' hq').trans_eq hq_eqM.symm) φ a0
   have k1:tt TZ TY (1-α) a (ze q) ψ=0:=vB TZ TY e j d g (1-α) (by linarith) (by linarith) a
       (ze q) (zr hq_pmf) (fun q' hq'=>by
         rw[zZ,<-G_T_swapUV'];exact (m kU kV (ze q') (zr hq')).trans_eq hq_eqM.symm)
       ψ a3
   have hj1:=wG TZ e q hq_pmf φ ε (yb e hq_pmf hq1_pmf)
   have h9:=wG TY d (ze q) (zr hq_pmf) ψ ε
     (yb d (zr hq_pmf) hq2_pmf)
   have a2:zO (ze q)=zO q:=funext fun x=>by simp[zO,ze];exact _k
   have b1:zT TY (ze q)=zx TY q:=funext fun y=>by simp[zx,zT,a2]
   have c1:zx TZ (ze q)=zT TZ q:=funext fun z=>by simp[zx,zT,a2]
   have c4:∀(T:Fin 3->Fin 3->E) y,x5 T (ze q) ψ y=x5 T q φ y:=fun T y=>by
     dsimp [x5]
     rw[show zx T (ze q) y=zx T q y by simp[zx,a2]]
     congr 1;simp only[zp,ze,_i];rw[_a rfl (fun _ _=>_k),_k]
     have hL:∀x,∑v,∑u,q (u,v,x)*T x y*ψ v=(∑v,∑u,q (u,v,x)*ψ v)*T x y:=fun _=>by
       simp only[_i];exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
     have hR:∀x,∑u,∑v,q (u,v,x)*T x y*φ u=(∑u,∑v,q (u,v,x)*φ u)*T x y:=fun _=>by
       simp only[_i];exact _a rfl fun _ _=>_a rfl fun _ _=>by ring
     simp_rw[hL,<-a1,<-hR];rw[_k];exact _a rfl fun _ _=>_k
   have j0:xH TY TZ α a (fun z=>q z*(1+ε*φ z.1))<=M:=m kU kV _ hq1_pmf
   have j1:xH TZ TY (1-α) a (fun z=>ze q z*(1+ε*ψ z.1))<=M:=by rw[<-G_T_swapUV'];exact m kU kV _ (zr hq2_pmf)
   rw[k0,B3,B4,hq_eqM]at hG1;rw[k1,B3,B4,zZ,hq_eqM,b1,c1]at hG2;have h8:∀y,xr TY (ze q) ψ y=x5 TY q φ y:=c4 TY;have j2:∀z,x5 TZ (ze q) ψ z=xr TZ q φ z:=c4 TZ;simp_rw[h8,j2]at hG2;rw[b1]at h9;simp_rw[h8]at h9;have c2:xH TY TZ α a (fun z=>q z*(1+ε*φ z.1))=M:=by nlinarith
   have c3:xH TZ TY (1-α) a (fun z=>ze q z*(1+ε*ψ z.1))=M:=by nlinarith
   rcases min_cases e3 h3 with ⟨hε_eq,_⟩ | ⟨hε_eq,_⟩
   . obtain ⟨o,rfl⟩:∃ o,kU=o+1:=⟨kU-1,by omega⟩
     have d0:1+ε*φ u0=0:=by dsimp [ε];rw[hε_eq];dsimp [e3];field_simp [hφ0_neg.ne];ring
     have i1:zw (fun z=>q z*(1+ε*φ z.1)) u0=0:=by simp only[zw,d0,B3,_E]
     rcases x9 TY TZ α a _ hq1_pmf u0 i1 with ⟨hq',heq'⟩
     exact n (o+kV) (by omega) ⟨o,kV,xI _ u0,rfl,hq',heq'.trans c2⟩
   . obtain ⟨r,rfl⟩:∃ r,kV=r+1:=⟨kV-1,by omega⟩
     have d0:1+ε*ψ v0=0:=by dsimp [ε];rw[hε_eq];dsimp [h3];field_simp [hψ0_neg.ne];ring
     have i2:zw (fun z=>ze q z*(1+ε*ψ z.1)) v0=0:=by simp only[zw,d0,B3,_E]
     rcases x9 TZ TY (1-α) a _ hq2_pmf v0 i2 with ⟨hq',heq'⟩
     exact n (kU+r) (by omega)
       ⟨kU,r,ze (xI _ v0),rfl,zr hq',by rw[G_T_swapUV',heq',c3]⟩
 rcases zP TY TZ d g e j α d5.le d7.le a q hq_pmf with
   ⟨f,hq'_pmf,hq'_ge⟩
 let q':Fin kU×Fin kV×Fin 3->E:=fun z=>if z.2.2=f (z.1,z.2.1) then za q (z.1,z.2.1) else 0
 have e0:za q'=za q:=funext fun uv=>by simp[za,q']
 exact⟨kU,kV,f,q',d1,d2,d3,hq'_pmf,fun u v x=>by simp[q',e0],fun kU1 kV1 q1 hq1=>(m kU1 kV1 q1 hq1).trans (hq_eqM.symm.le.trans hq'_ge)⟩
end N4
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N4
namespace N5
noncomputable section
def xy (t:E):E:=2*(t+t^3/3+t^5/5+t^7/7+t^9/9+t^11/11)
lemma vW {t:E} (v:-1 < t) (y:t < 1):C5 (fun x=>log ((1+x)/(1-x))-xy x) (2*t^12/(1-t^2)) t:=by
 have i:0 < 1+t:=(by linarith);have h:0 < 1-t:=by linarith
 have h1:C5 (fun x=>log (1+x)) (1/(1+t)) t:=by
   have:=(C6 t).const_add (1:E)
   simpa [one_div] using this.log (_s i)
 have h2:C5 (fun x=>log (1-x)) (-(1/(1-t))) t:=by
   have:=(D1 t (1:E)).sub (C6 t)
   have m:=this.log (_s h);simpa [neg_div,one_div] using m
 have d:C5 (fun x=>log ((1+x)/(1-x))) (1/(1+t)+1/(1-t)) t:=by
   have u:∀ᶠ x in nhds t,log ((1+x)/(1-x))=log (1+x)-log (1-x):=by
     filter_upwards [isOpen_Ioo.mem_nhds (⟨v,y⟩:t ∈ Set.Ioo (-1:E) 1)] with x hx
     rw[_z (by linarith[hx.1]) (by linarith[hx.2])]
   have e:C5 (fun x=>log (1+x)-log (1-x)) (1/(1+t) - -(1/(1-t))) t:=h1.sub h2;rw[sub_neg_eq_add]at e;exact e.congr_of_eventuallyEq u
 have hp:C5 xy (2*(1+t^2+t^4+t^6+t^8+t^10)) t:=by
   unfold xy;have z:C5 (fun x:E=>x) 1 t:=C6 t
   have d3:C5 (fun x:E=>x^3/3) (t^2) t:=by simpa [A4] using ((hasDerivAt_pow 3 t).div_const 3)
   have d5:C5 (fun x:E=>x^5/5) (t^4) t:=by simpa [A4] using ((hasDerivAt_pow 5 t).div_const 5)
   have d7:C5 (fun x:E=>x^7/7) (t^6) t:=by simpa [A4] using ((hasDerivAt_pow 7 t).div_const 7)
   have d9:C5 (fun x:E=>x^9/9) (t^8) t:=by simpa [A4] using ((hasDerivAt_pow 9 t).div_const 9)
   have r:C5 (fun x:E=>x^11/11) (t^10) t:=by simpa [A4] using ((hasDerivAt_pow 11 t).div_const 11)
   exact (((((z.add d3).add d5).add d7).add d9).add r).const_mul 2
 have g:=d.sub hp
 have j:1/(1+t)+1/(1-t)-2*(1+t^2+t^4+t^6+t^8+t^10)=2*t^12/(1-t^2):=by
   have n:1+t≠0:=_s i;have o:1-t≠0:=_s h;have q:1-t^2≠0:=(by nlinarith);field_simp [n,o,q]
   ring
 rwa [j]at g
lemma yy {t:E} (n:0<=t) (z:t<=1/5):0<=log ((1+t)/(1-t))-xy t/\log ((1+t)/(1-t))-xy t<=(25/156:E)*t^13:=by
 let f:E->E:=fun x=>log ((1+x)/(1-x))-xy x;have v:f 0=0:=by simp[f,xy]
 have e:∀x ∈ Set.Icc (0:E) t,C5 f (2*x^12/(1-x^2)) x:=fun x hx=>vW (by linarith[hx.1]) (by linarith[hx.2])
 have q:ContinuousOn f (Set.Icc 0 t):=fun x hx=>(e x hx).continuousAt.continuousWithinAt;constructor
 . have j:MonotoneOn f (Set.Icc 0 t):=by
     refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) q
       (fun x hx=>(e x (D3 hx)).differentiableAt.differentiableWithinAt) ?_
     intro x hx;have d:=D3 hx;rw[(e x d).deriv];have u:0 < 1-x^2:=by nlinarith[d.1,d.2,z]
     positivity
   have:=j (Set.left_mem_Icc.mpr n) (Set.right_mem_Icc.mpr n) n
   rwa [v]at this
 . let g:E->E:=fun x=>(25/156:E)*x^13-f x;have a0:g 0=0:=by simp[g,v]
   have i:∀x ∈ Set.Icc (0:E) t,C5 g ((25/12:E)*x^12-2*x^12/(1-x^2)) x:=by
     intro x hx
     have d1:C5 (fun y:E=>(25/156:E)*y^13) ((25/12:E)*x^12) x:=by
       have h:(25/156:E)*((13:ℕ)*x^(13-1))=(25/12:E)*x^12:=by norm_num;ring
       rw[<-h];exact (hasDerivAt_pow 13 x).const_mul (25/156:E)
     exact d1.sub (e x hx)
   have o:ContinuousOn g (Set.Icc 0 t):=fun x hx=>(i x hx).continuousAt.continuousWithinAt
   have j:MonotoneOn g (Set.Icc 0 t):=by
     refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) o
       (fun x hx=>(i x (D3 hx)).differentiableAt.differentiableWithinAt) ?_
     intro x hx;have d:=D3 hx;rw[(i x d).deriv];have r:x<=1/5:=B6 d.2 z;have u:24/25<=1-x^2:=by nlinarith[d.1,r]
     have m:0 < 1-x^2:=by linarith
     have a2:2*x^12/(1-x^2)<=(25/12:E)*x^12:=by
       rw[B9 m];have a1:0<=x^12:=by positivity
       nlinarith
     linarith
   have:=j (Set.left_mem_Icc.mpr n) (Set.right_mem_Icc.mpr n) n
   dsimp [g]at this;linarith[a0]
lemma rt {r:E} (a0:(2/3:E)<=r) (a1:r<=3/2):
   let t:=(r-1)/(r+1)
   xy t-(25/156:E)*|t|^13<=log r/\log r<=xy t+(25/156:E)*|t|^13:=by
 intro t;have u:0 < r:=by linarith
 have j:0 < r+1:=by linarith
 have e:(1+t)/(1-t)=r:=by dsimp [t];have y:r+1≠0:=_s j;field_simp [y];ring
 have i:|t|<=1/5:=by
   dsimp [t];rw[abs_le];constructor
   . rw[C0 j];linarith
   . rw[B9 j];linarith
 by_cases ht0:0<=t
 . have v:=yy ht0 (by rwa [abs_of_nonneg ht0]at i)
   rw[e]at v;rw[abs_of_nonneg ht0];have h:0<=(25/156:E)*t^13:=by positivity
   constructor <;> linarith
 . push Not at ht0
   have o:0<=-t:=(by linarith);have q:-t<=1/5:=(by rwa [abs_of_neg ht0]at i);have v:=yy o q
   have d:xy (-t)=-xy t:=by unfold xy;ring
   have g:log ((1+-t)/(1 - -t))=-log r:=by
     rw[<-e]
     have z:(1+-t)/(1 - -t)=((1+t)/(1-t))⁻¹:=by
       have m:1-t≠0:=(by linarith);have n:1+t≠0:=(by linarith);field_simp [m,n];ring
     rw[z,log_inv]
   rw[g,d]at v;rw[abs_of_neg ht0];have h:0<=(25/156:E)*(-t)^13:=by positivity
   constructor <;> linarith
def u3:E:=10^12
def z3:Fin 3->Fin 3->E
 | 0,0=>385361043864/u3
 | 0,1=>358548005177/u3
 | 0,2=>256090950959/u3
 | 1,0=>790302113033/u3
 | 1,1=>91025394735/u3
 | 1,2=>118672492232/u3
 | 2,0=>113168779849/u3
 | 2,1=>520687239901/u3
 | 2,2=>366143980250/u3
def z4:Fin 3->Fin 3->E
 | 0,0=>390396602690/u3
 | 0,1=>207292393713/u3
 | 0,2=>402311003597/u3
 | 1,0=>293627666338/u3
 | 1,1=>40944965497/u3
 | 1,2=>665427368165/u3
 | 2,0=>396880111705/u3
 | 2,1=>507497881167/u3
 | 2,2=>95622007128/u3
def xL:Fin 3->Fin 3×Fin 3->E:=fun x yz=>z3 x yz.1*z4 x yz.2
def zh:E:=546388044486/u3
def zf:Fin 3->E
 | 0=>0
 | 1=>-393210549796/u3
 | 2=>-149290191142/u3
def zo:Fin 3->E
 | 0=>704504835923/u3
 | 1=>172563088231/u3
 | 2=>122932075846/u3
lemma zB:∀x y:Fin 3,0 < z3 x y:=by intro x y;fin_cases x <;> fin_cases y <;> norm_num [z3,u3]
lemma zC:∀x:Fin 3,∑y:Fin 3,z3 x y=1:=by intro x;fin_cases x <;> simp[_A,z3,u3] <;> norm_num
lemma zD:∀x z:Fin 3,0 < z4 x z:=by intro x z;fin_cases x <;> fin_cases z <;> norm_num [z4,u3]
lemma zI:∀x:Fin 3,∑z:Fin 3,z4 x z=1:=by intro x;fin_cases x <;> simp[_A,z4,u3] <;> norm_num
lemma vj:IsBC xL:=by
 constructor
 . intro x yz;exact _p (_r (zB x yz.1)) (_r (zD x yz.2))
 . intro x;simp only[xL,_b,<-_j,zI,_V,zC]
lemma wM:∀x:Fin 3,0 < zo x:=by intro x;fin_cases x <;> norm_num [zo,u3]
lemma vU:∑x:Fin 3,zo x=1:=by simp[_A,zo,u3];norm_num
lemma wD {α:Type*} [_T α] (p q:α->E) (o:zj p) (d:∀i,0 < q i) (e:∑i,q i=1):z7 p<=∑i,p i*(-log (q i)):=by
 have j:∀i,negMulLog (p i)-p i*(-log (q i))<=q i-p i:=by
   intro i
   rcases D6 (o.1 i) with h0 | hpos
   . rw[<-h0];simp[negMulLog];exact _r (d i)
   . have g:log (q i/p i)<=q i/p i-1:=_7 (_0 (d i) hpos);rw[_z (_s (d i)) (_s hpos)]at g;have n:=_m g (_r hpos);have m:p i≠0:=_s hpos;have r:p i*(q i/p i-1)=q i-p i:=(by field_simp [m]);simp only[negMulLog]
     linarith
 have h:=_e (s:=Finset.univ) (fun i _=>j i);rw[_h,_h,e,o.2,sub_self]at h;exact sub_nonpos.mp h
def yY (B_upper:E) (p:Fin 3->E):E:=zh*z7 (fun y=>∑x:Fin 3,p x*z3 x y)+(1-zh)*z7 (fun z=>∑x:Fin 3,p x*z4 x z)+B_upper-∑x:Fin 3,p x*zf x
def y9 (x:Fin 3):E:=
 let d:Fin 3->E:=fun y=>∑x':Fin 3,zo x'*z3 x' y;let e:Fin 3->E:=fun z=>∑x':Fin 3,zo x'*z4 x' z
 zh*(∑y:Fin 3,z3 x y*(-log (d y)))+(1-zh)*(∑z:Fin 3,z4 x z*(-log (e z)))-zf x
lemma xF:0 < zh:=by norm_num [zh,u3]
lemma xc:zh < 1:=by norm_num [zh,u3]
lemma te (B_upper:E) (p:Fin 3->E) (hp:zj p):yY B_upper p<=yY B_upper zo+∑x:Fin 3,y9 x*(p x-zo x):=by
 let pY:Fin 3->E:=fun y=>∑x:Fin 3,p x*z3 x y;let pZ:Fin 3->E:=fun z=>∑x:Fin 3,p x*z4 x z;let h:Fin 3->E:=fun y=>∑x:Fin 3,zo x*z3 x y;let i:Fin 3->E:=fun z=>∑x:Fin 3,zo x*z4 x z
 have j:zj pY:=by refine⟨fun y=>_d fun x _=>_p (hp.1 x) (_r (zB x y)),?_⟩;simp only[pY];rw[_k];simp only[<-_j,zC,_V,hp.2]
 have m:zj pZ:=by refine⟨fun z=>_d fun x _=>_p (hp.1 x) (_r (zD x z)),?_⟩;simp only[pZ];rw[_k];simp only[<-_j,zI,_V,hp.2]
 have o:∀y,0 < h y:=fun y=>G9 (fun x _=>_U (wM x) (zB x y)) univ_nonempty;have v:∀z,0 < i z:=fun z=>G9 (fun x _=>_U (wM x) (zD x z)) univ_nonempty
 have r:∑y:Fin 3,h y=1:=by simp only[h];rw[_k];simp only[<-_j,zC,_V,vU]
 have a0:∑z:Fin 3,i z=1:=by simp only[i];rw[_k];simp only[<-_j,zI,_V,vU]
 have b0:=wD pY h j o r;have b1:=wD pZ i m v a0
 have d:∀q:Fin 3->E,∑y:Fin 3,(∑x:Fin 3,q x*z3 x y)*(-log (h y))=∑x:Fin 3,q x*∑y:Fin 3,z3 x y*(-log (h y)):=fun q=>by
   simp only[_i,_j];rw[_k]
   refine _a rfl fun x _=>_a rfl fun y _=>by ring
 have e:∀q:Fin 3->E,∑z:Fin 3,(∑x:Fin 3,q x*z4 x z)*(-log (i z))=∑x:Fin 3,q x*∑z:Fin 3,z4 x z*(-log (i z)):=fun q=>by
   simp only[_i,_j];rw[_k]
   refine _a rfl fun x _=>_a rfl fun z _=>by ring
 have n:z7 h=∑y:Fin 3,h y*(-log (h y)):=by
   simp only[z7,negMulLog];refine _a rfl fun y _=>by ring
 have u:z7 i=∑z:Fin 3,i z*(-log (i z)):=by
   simp only[z7,negMulLog];refine _a rfl fun z _=>by ring
 have h1:yY B_upper zo+∑x:Fin 3,y9 x*(p x-zo x)=zh*(∑y:Fin 3,pY y*(-log (h y)))+(1-zh)*(∑z:Fin 3,pZ z*(-log (i z)))+B_upper-∑x:Fin 3,p x*zf x:=by
   have a2:∑x:Fin 3,y9 x*(p x-zo x)=(∑x:Fin 3,y9 x*p x)-(∑x:Fin 3,y9 x*zo x):=by
     rw[<-_h];refine _a rfl fun x _=>by ring
   have g:∀q:Fin 3->E,∑x:Fin 3,y9 x*q x=zh*(∑x:Fin 3,q x*∑y:Fin 3,z3 x y*(-log (h y)))+(1-zh)*(∑x:Fin 3,q x*∑z:Fin 3,z4 x z*(-log (i z))) -
       ∑x:Fin 3,q x*zf x:=fun q=>by
     rw[_j,_j,<-_g,<-_h];refine _a rfl fun x _=>?_;dsimp only[y9,h,i];ring
   dsimp [yY,pY,pZ];rw[n,u,d zo,e zo,d p,e p,a2,g p,g zo];ring
 rw[h1];unfold yY;have a3:=_r xF;have a1:0<=1-zh:=E1.mpr (_r xc);nlinarith[_m b0 a3,_m b1 a1]
lemma pd (B_upper:E) (g:∀(d e:ℕ) (f:Fin d×Fin e->Fin 3) (h:Fin d×Fin e×Fin 3->E),1<=d->1<=e->d+e<=4->zj h-> (∀u v x,h (u,v,x)=if x=f (u,v) then za h (u,v) else 0)-> xH z3 z4 zh zf h<=B_upper):∀(i j:ℕ) (q:Fin i×Fin j×Fin 3->E),zj q-> xH z3 z4 zh zf q<=B_upper:=by
 rcases w6 z3 z4 zB zC zD zI
     zh xF xc zf with
   ⟨d,e,f,h,hkU',hkV',hsum',hq'_pmf,hq'_det,hq'_max⟩
 intro i j q hq;exact (hq'_max i j q hq).trans (g d e f h hkU' hkV' hsum' hq'_pmf hq'_det)
end
def zd:ℤ:=10^10
def yS:ℤ:=6931471803
def yR:ℤ:=6931471808
def zH (a b:ℤ):ℤ:=a/b
def zv (a b:ℤ):ℤ:=-((-a)/b)
lemma xu {a b:ℤ} (e:0 < b):((zH a b:ℤ):E)<=(a:E)/(b:E):=by
 have d:(0:E) < (b:E):=Int.cast_pos.mpr e;rw[C0 d]
 have h:(zH a b)*b<=a:=by dsimp [zH];have g:=Int.mul_ediv_add_emod a b;have i:=Int.emod_nonneg a (_s e);linarith
 exact_mod_cast h
lemma xq {a b:ℤ} (e:0 < b):(a:E)/(b:E)<=((zv a b:ℤ):E):=by
 have d:(0:E) < (b:E):=Int.cast_pos.mpr e;rw[B9 d]
 have h:a<=(zv a b)*b:=by dsimp [zv];have g:=Int.mul_ediv_add_emod (-a) b;have i:=Int.emod_nonneg (-a) (_s e);linarith
 exact_mod_cast h
lemma vi {a b:ℤ} (d:0<=a) (e:0 < b):0<=zH a b:=Int.ediv_nonneg d (_r e)
lemma vh {a b:ℤ} (i:0<=a) (g:0 < b):0<=zv a b:=by
 have d:(0:E)<=(a:E):=(by exact_mod_cast i);have e:(0:E)<=(b:E):=(by exact_mod_cast (_r g));have h:(0:E)<=((zv a b:ℤ):E):=B6 (_q d e) (xq g)
 exact_mod_cast h
def u7 (e:ℤ):ℤ:=
 let d:=zH (e*e) zd;let h:=zH (d*e) zd;let i:=zH (h*d) zd;let j:=zH (i*d) zd;let m:=zH (j*d) zd;let g:=zH (m*d) zd
 2*(e+zH h 3+zH i 5+zH j 7+zH m 9+zH g 11)
def u6 (e:ℤ):ℤ:=
 let d:=zv (e*e) zd;let h:=zv (d*e) zd;let i:=zv (h*d) zd;let j:=zv (i*d) zd;let m:=zv (j*d) zd;let g:=zv (m*d) zd
 2*(e+zv h 3+zv i 5+zv j 7+zv m 9+zv g 11)
def vN (d:ℤ):ℤ:=if d < 0 then -u6 (-d) else u7 d
def vM (d:ℤ):ℤ:=if d < 0 then -u7 (-d) else u6 d
lemma xC:(0:ℤ) < zd:=by decide
lemma ys:(0:E) < (zd:E):=by norm_num [zd]
lemma tm {v:ℤ} (a0:0<=v):((u7 v:ℤ):E)/(zd:E)<=xy ((v:E)/(zd:E)):=by
 set S:E:=(zd:E);set x:E:=(v:E)/S;have hS:0 < S:=ys
 have hx:0<=x:=_q (by exact_mod_cast a0) (_r hS)
 set u:ℤ:=zH (v*v) zd;set t3:ℤ:=zH (u*v) zd;set t5:ℤ:=zH (t3*u) zd;set t7:ℤ:=zH (t5*u) zd;set t9:ℤ:=zH (t7*u) zd;set a1:ℤ:=zH (t9*u) zd;have d:0<=u:=vi (_p a0 a0) xC;have j:0<=t3:=vi (_p d a0) xC;have n:0<=t5:=vi (_p j d) xC;have q:0<=t7:=vi (_p n d) xC;have a3:0<=t9:=vi (_p q d) xC
 have e:(u:E)/S<=x^2:=by have h1:(u:E)<=((v*v:ℤ):E)/S:=xu xC;have h2:(u:E)/S<=(((v*v:ℤ):E)/S)/S:=_o h1 (_r hS);push_cast at h2;convert h2 using 1;dsimp [x];ring
 have g:∀(a b:ℤ) (xa xb:E),0<=a->0<=b->(a:E)/S<=xa->(b:E)/S<=xb->((zH (a*b) zd:ℤ):E)/S<=xa*xb:=by
   intro a b xa xb ha hb hxa hxb;have h1:((zH (a*b) zd:ℤ):E)<=((a*b:ℤ):E)/S:=xu xC;have h2:((zH (a*b) zd:ℤ):E)/S<=(((a*b:ℤ):E)/S)/S:=_o h1 (_r hS);have h3:(((a*b:ℤ):E)/S)/S=((a:E)/S)*((b:E)/S):=by push_cast;ring
   rw[h3]at h2
   exact h2.trans (mul_le_mul hxa hxb (_q (by exact_mod_cast hb) (_r hS))
     (B6 (_q (by exact_mod_cast ha) (_r hS)) hxa))
 have i:(t3:E)/S<=x^3:=by
   have:=g u v (x^2) x d a0 e (E4 x);simpa [E5] using this
 have m:(t5:E)/S<=x^5:=by
   have:=g t3 u (x^3) (x^2) j d i e;convert this using 1;ring
 have o:(t7:E)/S<=x^7:=by
   have:=g t5 u (x^5) (x^2) n d m e;convert this using 1;ring
 have r:(t9:E)/S<=x^9:=by
   have:=g t7 u (x^7) (x^2) q d o e;convert this using 1;ring
 have z:(a1:E)/S<=x^11:=by
   have:=g t9 u (x^9) (x^2) a3 d r e;convert this using 1;ring
 have h:∀(a k:ℤ) (y:E),0 < k->(a:E)/S<=y->((zH a k:ℤ):E)/S<=y/(k:E):=by
   intro a k y hk hy;have b1:(0:E) < (k:E):=Int.cast_pos.mpr hk;have h1:=_o (xu hk:((zH a k:ℤ):E)<=(a:E)/(k:E)) (_r hS);have h2:(a:E)/(k:E)/S=((a:E)/S)/(k:E):=by ring
   rw[h2]at h1;exact h1.trans (_o hy (_r b1))
 have d3:=h t3 3 (x^3) (by decide) i
 have d5:=h t5 5 (x^5) (by decide) m
 have d7:=h t7 7 (x^7) (by decide) o
 have d9:=h t9 9 (x^9) (by decide) r
 have b0:=h a1 11 (x^11) (by decide) z
 unfold u7 xy;change ((2*(v+zH t3 3+zH t5 5+zH t7 7+zH t9 9+zH a1 11):ℤ):E)/S<=_;push_cast at d3 d5 d7 d9 b0 ⊢;have a2:2*((v:E)+(zH t3 3:E)+(zH t5 5:E)+(zH t7 7:E)+(zH t9 9:E)+(zH a1 11:E))/S=2*(x+(zH t3 3:E)/S+(zH t5 5:E)/S+(zH t7 7:E)/S+(zH t9 9:E)/S+(zH a1 11:E)/S):=by dsimp [x];ring
 rw[a2];linarith[d3,d5,d7,d9,b0]
lemma tD {q:ℤ} (a2:0<=q):xy ((q:E)/(zd:E))<=((u6 q:ℤ):E)/(zd:E):=by
 set S:E:=(zd:E);set x:E:=(q:E)/S;have hS:0 < S:=ys
 have hx:0<=x:=_q (by exact_mod_cast a2) (_r hS)
 set o:ℤ:=zv (q*q) zd;set t3:ℤ:=zv (o*q) zd;set t5:ℤ:=zv (t3*o) zd;set t7:ℤ:=zv (t5*o) zd;set t9:ℤ:=zv (t7*o) zd;set u:ℤ:=zv (t9*o) zd;have e:0<=o:=vh (_p a2 a2) xC;have z:0<=t3:=vh (_p e a2) xC;have a0:0<=t5:=vh (_p z e) xC;have a1:0<=t7:=vh (_p a0 e) xC;have b0:0<=t9:=vh (_p a1 e) xC
 have d:x^2<=(o:E)/S:=by have h1:((q*q:ℤ):E)/S<=(o:E):=xq xC;have h2:(((q*q:ℤ):E)/S)/S<=(o:E)/S:=_o h1 (_r hS);push_cast at h2;convert h2 using 1;dsimp [x];ring
 have g:∀(a b:ℤ) (xa xb:E),0<=xa->0<=xb->xa<=(a:E)/S->xb<=(b:E)/S->xa*xb<=((zv (a*b) zd:ℤ):E)/S:=by
   intro a b xa xb hxa0 hxb0 hxa hxb;have h1:((a*b:ℤ):E)/S<=((zv (a*b) zd:ℤ):E):=xq xC;have h2:(((a*b:ℤ):E)/S)/S<=((zv (a*b) zd:ℤ):E)/S:=_o h1 (_r hS);have h3:(((a*b:ℤ):E)/S)/S=((a:E)/S)*((b:E)/S):=by push_cast;ring
   rw[h3]at h2;exact (mul_le_mul hxa hxb hxb0 (B6 hxa0 hxa)).trans h2
 have i:x^3<=(t3:E)/S:=by
   have:=g o q (x^2) x (by positivity) hx d (E4 x);simpa [E5] using this
 have j:x^5<=(t5:E)/S:=by
   have:=g t3 o (x^3) (x^2) (by positivity) (by positivity) i d;convert this using 1;ring
 have m:x^7<=(t7:E)/S:=by
   have:=g t5 o (x^5) (x^2) (by positivity) (by positivity) j d;convert this using 1;ring
 have n:x^9<=(t9:E)/S:=by
   have:=g t7 o (x^7) (x^2) (by positivity) (by positivity) m d;convert this using 1;ring
 have r:x^11<=(u:E)/S:=by
   have:=g t9 o (x^9) (x^2) (by positivity) (by positivity) n d;convert this using 1;ring
 have h:∀(a k:ℤ) (y:E),0 < k->y<=(a:E)/S->y/(k:E)<=((zv a k:ℤ):E)/S:=by
   intro a k y hk hy;have b1:(0:E) < (k:E):=Int.cast_pos.mpr hk;have h1:=_o (xq hk:(a:E)/(k:E)<=((zv a k:ℤ):E)) (_r hS);have h2:(a:E)/(k:E)/S=((a:E)/S)/(k:E):=by ring
   rw[h2]at h1;exact (_o hy (_r b1)).trans h1
 have d3:=h t3 3 (x^3) (by decide) i
 have d5:=h t5 5 (x^5) (by decide) j
 have d7:=h t7 7 (x^7) (by decide) m
 have d9:=h t9 9 (x^9) (by decide) n
 have a3:=h u 11 (x^11) (by decide) r
 unfold u6 xy;change _<=((2*(q+zv t3 3+zv t5 5+zv t7 7+zv t9 9+zv u 11):ℤ):E)/S;push_cast at d3 d5 d7 d9 a3 ⊢;have v:2*((q:E)+(zv t3 3:E)+(zv t5 5:E)+(zv t7 7:E)+(zv t9 9:E)+(zv u 11:E))/S=2*(x+(zv t3 3:E)/S+(zv t5 5:E)/S+(zv t7 7:E)/S+(zv t9 9:E)/S+(zv u 11:E)/S):=by dsimp [x];ring
 rw[v];linarith[d3,d5,d7,d9,a3]
lemma qd {x y:E} (e:x<=y):xy x<=xy y:=by have d:∀n:ℕ,x^(2*n+1)<=y^(2*n+1):=fun n=>(Odd.pow_le_pow ⟨n,rfl⟩).mpr e;unfold xy;have h:x^3<=y^3:=d 1;have i:x^5<=y^5:=d 2;have j:x^7<=y^7:=d 3;have m:x^9<=y^9:=d 4;have g:x^11<=y^11:=d 5;linarith
lemma pr (g:ℤ):((vN g:ℤ):E)/(zd:E)<=xy ((g:E)/(zd:E)):=by
 unfold vN;split_ifs with h
 . have e:0<=-g:=(by omega);have i:=tD e
   have d:xy (((-g:ℤ):E)/(zd:E))=-xy ((g:E)/(zd:E)):=by unfold xy;push_cast;ring
   rw[d]at i;push_cast;rw[neg_div];linarith
 . exact tm (by omega)
lemma pF (g:ℤ):xy ((g:E)/(zd:E))<=((vM g:ℤ):E)/(zd:E):=by
 unfold vM;split_ifs with h
 . have e:0<=-g:=(by omega);have i:=tm e
   have d:xy (((-g:ℤ):E)/(zd:E))=-xy ((g:E)/(zd:E)):=by unfold xy;push_cast;ring
   rw[d]at i;push_cast;rw[neg_div];linarith
 . exact tD (by omega)
def xE (a b:ℕ):ℕ->ℕ×ℕ
 | 0=>(0,a)
 | fuel+1=>
   if 3*a < 2*b then
     let d:=xE (2*a) b fuel
     (d.1+1,d.2)
   else (0,a)
lemma qH (a b d:ℕ):(xE a b d).2=a*2^(xE a b d).1:=by
 induction d generalizing a with
 | zero=>simp[xE]
 | succ d ih=>
   unfold xE;split_ifs
   . dsimp;rw[ih (2*a)];ring
   . simp
def zG (g d:ℕ):ℤ×ℤ:=
 let e:=xE g d 64;let k:ℤ:=e.1;let a:ℤ:=e.2;let b:ℤ:=d;let i:=zH ((a-b)*zd) (a+b);let h:=zv ((a-b)*zd) (a+b)
 (vN i-2-k*yR,vM h+2-k*yS)
def zL (d e:ℕ):ℤ×ℤ:=
 if d=0 then (0,0)
 else
   let g:=zG d e
   (zH ((d:ℤ)*(-g.2)) (e:ℤ),zv ((d:ℤ)*(-g.1)) (e:ℤ))
lemma wr (g d:ℕ) (c0:0 < g) (b8:0 < d) (c2:2*d<=3*(xE g d 64).2) (c3:2*(xE g d 64).2<=3*d):((zG g d).1:E)/(zd:E)<=log ((g:E)/(d:E))/\log ((g:E)/(d:E))<=((zG g d).2:E)/(zd:E):=by
 set e:=xE g d 64;have c1:e.2=g*2^e.1:=qH g d 64;set r:E:=(e.2:E)/(d:E);have h:(0:E) < (d:E):=C3.mpr b8;have a3:(0:E) < (g:E):=C3.mpr c0
 have b0:(2/3:E)<=r:=by
   dsimp [r];rw[div_le_div_iff₀ (by norm_num) h];have:2*d<=e.2*3:=by omega
   exact_mod_cast this
 have b1:r<=3/2:=by
   dsimp [r];rw[div_le_div_iff₀ h (by norm_num)];have:e.2*2<=3*d:=by omega
   exact_mod_cast this
 have n:log r=log ((g:E)/(d:E))+(e.1:E)*log 2:=by
   dsimp [r];rw[c1];push_cast
   rw[mul_div_right_comm,_y (_s (_0 a3 h)) (by positivity),log_pow]
 have hb:=rt b0 b1;set t:E:=(r-1)/(r+1)
 have b2:|t|<=1/5:=by
   dsimp [t];rw[abs_le];have b3:0 < r+1:=by linarith
   constructor <;> [rw[C0 b3];rw[B9 b3]] <;> linarith
 have j:(25/156:E)*|t|^13<=2/(zd:E):=by
   have h1:|t|^13<=(1/5:E)^13:=pow_le_pow_left₀ (D4 _) b2 13
   have h2:(25/156:E)*(1/5:E)^13<=2/(zd:E):=(by norm_num [zd]);nlinarith
 have hS:(0:E) < (zd:E):=ys;have i:(0:ℤ) < (e.2:ℤ)+(d:ℤ):=by omega
 have a2:t=(((e.2:ℤ)-(d:ℤ):ℤ):E)/(((e.2:ℤ)+(d:ℤ):ℤ):E):=by dsimp [t,r];push_cast;field_simp [_s h]
 set q:ℤ:=zH (((e.2:ℤ)-(d:ℤ))*zd) ((e.2:ℤ)+(d:ℤ));set o:ℤ:=zv (((e.2:ℤ)-(d:ℤ))*zd) ((e.2:ℤ)+(d:ℤ))
 have a1:(q:E)/(zd:E)<=t:=by
   have h1:=xu i (a:=((e.2:ℤ)-(d:ℤ))*zd);have h2:=_o h1 (_r hS)
   have h3:((((e.2:ℤ)-(d:ℤ))*zd:ℤ):E)/(((e.2:ℤ)+(d:ℤ):ℤ):E)/(zd:E)=t:=by rw[a2];push_cast;field_simp [_s hS]
   rwa [h3]at h2
 have m:t<=(o:E)/(zd:E):=by
   have h1:=xq i (a:=((e.2:ℤ)-(d:ℤ))*zd);have h2:=_o h1 (_r hS)
   have h3:((((e.2:ℤ)-(d:ℤ))*zd:ℤ):E)/(((e.2:ℤ)+(d:ℤ):ℤ):E)/(zd:E)=t:=by rw[a2];push_cast;field_simp [_s hS]
   rwa [h3]at h2
 have b5:((vN q:ℤ):E)/(zd:E)<=xy t:=(pr q).trans (qd a1);have b4:xy t<=((vM o:ℤ):E)/(zd:E):=(qd m).trans (pF o)
 have y:(yS:E)/(zd:E)<=log 2:=by
   have:=Real.log_two_gt_d9;norm_num [yS,zd]at *;linarith
 have v:log 2<=(yR:E)/(zd:E):=by
   have:=Real.log_two_lt_d9;norm_num [yR,zd]at *;linarith
 have u:(0:E)<=(e.1:E):=_G _;dsimp [zG];change ((vN q-2-(e.1:ℤ)*yR:ℤ):E)/(zd:E)<=_/\_<=((vM o+2-(e.1:ℤ)*yS:ℤ):E)/(zd:E);push_cast;have z:((vN q:E)-2-(e.1:E)*(yR:E))/(zd:E)=(vN q:E)/(zd:E)-2/(zd:E)-(e.1:E)*((yR:E)/(zd:E)):=(by ring);have a0:((vM o:E)+2-(e.1:E)*(yS:E))/(zd:E)=(vM o:E)/(zd:E)+2/(zd:E)-(e.1:E)*((yS:E)/(zd:E)):=(by ring);rw[z,a0]
 constructor
 . nlinarith[hb.1,n,b5,j,_m v u]
 . nlinarith[hb.2,n,b4,j,_m y u]
lemma wu (e d:ℕ) (g:0 < d) (m:e≠0->2*d<=3*(xE e d 64).2/\2*(xE e d 64).2<=3*d):((zL e d).1:E)/(zd:E)<=negMulLog ((e:E)/(d:E))/\negMulLog ((e:E)/(d:E))<=((zL e d).2:E)/(zd:E):=by
 unfold zL;split_ifs with h0
 . subst h0;simp[negMulLog]
 . have o:0 < e:=Nat.pos_of_ne_zero h0;rcases m h0 with ⟨hr1,hr2⟩;rcases wr e d o g hr1 hr2 with ⟨hlo,hhi⟩;have v:(0:E) < (zd:E):=ys;have i:(0:ℤ) < (d:ℤ):=C4.mpr g;have h:(0:E) < (d:E):=C3.mpr g;have j:(0:E)<=(e:E):=_G _;simp only[negMulLog];constructor
   . have q:=xu i (a:=(e:ℤ)*-(zG e d).2);have n:=_o q (_r v);have r:(((e:ℤ)*-(zG e d).2:ℤ):E)/(((d:ℤ):E))/(zd:E)=-((e:E)/(d:E))*(((zG e d).2:E)/(zd:E)):=(by push_cast;ring);rw[r]at n
     have u:-((e:E)/(d:E))*(((zG e d).2:E)/(zd:E))<=-((e:E)/(d:E))*log ((e:E)/(d:E)):=by nlinarith[_q j (_r h)]
     exact n.trans u
   . have q:=xq i (a:=(e:ℤ)*-(zG e d).1);have n:=_o q (_r v);have r:(((e:ℤ)*-(zG e d).1:ℤ):E)/(((d:ℤ):E))/(zd:E)=-((e:E)/(d:E))*(((zG e d).1:E)/(zd:E)):=(by push_cast;ring);rw[r]at n
     have u:-((e:E)/(d:E))*log ((e:E)/(d:E))<=-((e:E)/(d:E))*(((zG e d).1:E)/(zd:E)):=by nlinarith[_q j (_r h)]
     exact u.trans n
end N5
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N4 N5 N1 N2
namespace N6
def yx:ℕ:=10^12
def td:ℕ:=10^24
def y5:ℕ:=10^36
def xR:ℕ:=28951
def xo:ℕ:=100000
def rN:Fin 3->Fin 3->ℕ
 | 0,0=>385361043864
 | 0,1=>358548005177
 | 0,2=>256090950959
 | 1,0=>790302113033
 | 1,1=>91025394735
 | 1,2=>118672492232
 | 2,0=>113168779849
 | 2,1=>520687239901
 | 2,2=>366143980250
def rO:Fin 3->Fin 3->ℕ
 | 0,0=>390396602690
 | 0,1=>207292393713
 | 0,2=>402311003597
 | 1,0=>293627666338
 | 1,1=>40944965497
 | 1,2=>665427368165
 | 2,0=>396880111705
 | 2,1=>507497881167
 | 2,2=>95622007128
def xS:Fin 3->ℕ
 | 0=>704504835923
 | 1=>172563088231
 | 2=>122932075846
def yG:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ
 | 0,0,0,1,1=>2
 | 0,0,1,0,1=>1384478680
 | 0,0,2,1,0=>1384478680
 | 0,0,3,1,1=>15902736192
 | 0,1,0,1,0=>16
 | 0,1,1,0,0=>10209427117
 | 0,1,2,1,2=>23193325149
 | 0,1,3,1,0=>117244957226
 | 0,2,0,0,1=>16
 | 0,2,1,2,1=>23193325149
 | 0,2,2,0,0=>10209427117
 | 0,2,3,0,1=>117244957226
 | 0,3,0,0,0=>55
 | 0,3,1,2,0=>81553873546
 | 0,3,2,0,2=>81553873546
 | 0,3,3,0,0=>411998751962
 | 1,0,0,0,0=>732352219
 | 1,0,3,1,1=>14837590966
 | 1,1,0,2,2=>42
 | 1,1,3,0,0=>166
 | 1,2,0,2,2=>18
 | 1,2,3,0,0=>70
 | 1,3,0,2,2=>18184877091
 | 1,3,3,0,0=>71171567749
 | _,_,_,_,_=>0
def yH:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ
 | 0,0,0,1,1=>3
 | 0,0,1,0,1=>1422792872
 | 0,0,2,1,0=>1422792872
 | 0,0,3,1,1=>16393806593
 | 0,1,0,1,0=>25
 | 0,1,1,0,0=>10187677513
 | 0,1,2,1,2=>23143812089
 | 0,1,3,1,0=>117357754072
 | 0,2,0,0,1=>25
 | 0,2,1,2,1=>23143812089
 | 0,2,2,0,0=>10187677513
 | 0,2,3,0,1=>117357754072
 | 0,3,0,0,0=>88
 | 0,3,1,2,0=>81614505516
 | 0,3,2,0,2=>81614505516
 | 0,3,3,0,0=>413588568366
 | 1,0,0,0,0=>720151199
 | 1,0,2,1,1=>18
 | 1,0,3,1,1=>14244922559
 | 1,1,0,2,2=>45
 | 1,1,3,0,0=>171
 | 1,2,0,2,2=>26
 | 1,2,3,0,0=>100
 | 1,3,0,2,2=>18173758170
 | 1,3,1,0,0=>1
 | 1,3,2,0,0=>88
 | 1,3,3,0,0=>69425708399
 | _,_,_,_,_=>0
lemma tX:∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x1:Fin 3,∑x2:Fin 3,yG wc u v x1 x2=yx:=by decide
lemma tY:∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x1:Fin 3,∑x2:Fin 3,yH wc u v x1 x2=yx:=by decide
lemma qJ (d:Fin 3):∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x2:Fin 3,yG wc u v d x2=xS d:=by fin_cases d <;> decide
lemma qK (d:Fin 3):∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x1:Fin 3,yG wc u v x1 d=xS d:=by fin_cases d <;> decide
lemma qL (d:Fin 3):∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x2:Fin 3,yH wc u v d x2=xS d:=by fin_cases d <;> decide
lemma qM (d:Fin 3):∑wc:Fin 2,∑u:Fin 4,∑v:Fin 4,∑x1:Fin 3,yH wc u v x1 d=xS d:=by fin_cases d <;> decide
def yE (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:Fin 2) (u v:Fin 4):ℕ:=∑x1,∑x2,Pq d u v x1 x2
def xO (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:Fin 2) (u:Fin 4) (e g:Fin 3):ℕ:=∑v,∑x1,∑x2,Pq d u v x1 x2*rN x1 e*rN x2 g
def xP (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:Fin 2) (v:Fin 4) (e g:Fin 3):ℕ:=∑u,∑x1,∑x2,Pq d u v x1 x2*rO x1 e*rO x2 g
def wH (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:Fin 2) (e g:Fin 3):ℕ:=∑u,xO Pq d u e g
def wJ (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:Fin 2) (e g:Fin 3):ℕ:=∑v,xP Pq d v e g
def re (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d e:Fin 3):ℕ:=∑wc,wH Pq wc d e
def rf (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d e:Fin 3):ℕ:=∑wc,wJ Pq wc d e
def zU (e d:ℕ):Bool:=
 if e=0 then true else
   let a:=(xE e d 64).2;decide (2*d<=3*a/\2*a<=3*d)
def qk (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ):ℤ:=(∑y1,∑y2,(zL (re Pq y1 y2) y5).1) -
 (∑wc,∑u,∑y1,∑y2,(zL (xO Pq wc u y1 y2) y5).2)+(∑wc,∑z1,∑z2,(zL (wJ Pq wc z1 z2) y5).1) -
 (∑wc,∑v,∑z1,∑z2,(zL (xP Pq wc v z1 z2) y5).2)+(∑wc,∑u,∑v,(zL (yE Pq wc u v) yx).1)
def ql (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ):ℤ:=(∑z1,∑z2,(zL (rf Pq z1 z2) y5).1) -
 (∑wc,∑v,∑z1,∑z2,(zL (xP Pq wc v z1 z2) y5).2)+(∑wc,∑y1,∑y2,(zL (wH Pq wc y1 y2) y5).1) -
 (∑wc,∑u,∑y1,∑y2,(zL (xO Pq wc u y1 y2) y5).2)+(∑wc,∑u,∑v,(zL (yE Pq wc u v) yx).1)
def o7 (y:Fin 3):ℕ:=∑x,xS x*rN x y
def o8 (z:Fin 3):ℕ:=∑x,xS x*rO x z
def u5:ℤ:=
 let d:ℤ:=∑y,(zL (o7 y) td).2;let e:ℤ:=∑z,(zL (o8 z) td).2;let g:ℤ:=(xS 1:ℤ)*(-393210549796)+(xS 2:ℤ)*(-149290191142)
 zv (546388044486*d) (yx:ℤ)+zv ((yx-546388044486:ℤ)*e) (yx:ℤ)+(-10647120000)-zH (zd*g) (td:ℤ)
lemma qo:∀y:Fin 3,zU (o7 y) td=true:=by decide
lemma qp:∀z:Fin 3,zU (o8 z) td=true:=by decide
lemma rS:∀y1 y2:Fin 3,zU (re yG y1 y2) y5=true:=by decide
lemma rT:∀z1 z2:Fin 3,zU (rf yG z1 z2) y5=true:=by decide
lemma r4:∀wc:Fin 2,∀y1 y2:Fin 3,zU (wH yG wc y1 y2) y5=true:=by decide
lemma r5:∀wc:Fin 2,∀z1 z2:Fin 3,zU (wJ yG wc z1 z2) y5=true:=by decide
lemma vv:∀wc:Fin 2,∀u:Fin 4,∀y1 y2:Fin 3,zU (xO yG wc u y1 y2) y5=true:=by decide
lemma vw:∀wc:Fin 2,∀v:Fin 4,∀z1 z2:Fin 3,zU (xP yG wc v z1 z2) y5=true:=by decide
lemma vu:∀wc:Fin 2,∀u v:Fin 4,zU (yE yG wc u v) yx=true:=by decide
lemma rU:∀y1 y2:Fin 3,zU (re yH y1 y2) y5=true:=by decide
lemma rV:∀z1 z2:Fin 3,zU (rf yH z1 z2) y5=true:=by decide
lemma r6:∀wc:Fin 2,∀y1 y2:Fin 3,zU (wH yH wc y1 y2) y5=true:=by decide
lemma r7:∀wc:Fin 2,∀z1 z2:Fin 3,zU (wJ yH wc z1 z2) y5=true:=by decide
lemma vy:∀wc:Fin 2,∀u:Fin 4,∀y1 y2:Fin 3,zU (xO yH wc u y1 y2) y5=true:=by decide
lemma vA:∀wc:Fin 2,∀v:Fin 4,∀z1 z2:Fin 3,zU (xP yH wc v z1 z2) y5=true:=by decide
lemma vx:∀wc:Fin 2,∀u v:Fin 4,zU (yE yH wc u v) yx=true:=by decide
lemma pU :2*u5*(xo:ℤ) < (xR:ℤ)*qk yG+((xo-xR:ℕ):ℤ)*qk yH:=by decide
lemma pV :2*u5*(xo:ℤ) < (xR:ℤ)*ql yG+((xo-xR:ℕ):ℤ)*ql yH:=by decide
noncomputable section
lemma ur {e d:ℕ} (h:zU e d=true) (g:e≠0):2*d<=3*(xE e d 64).2/\2*(xE e d 64).2<=3*d:=by simpa [zU,g] using h
lemma wA (x y:Fin 3):z3 x y=(rN x y:E)/(yx:E):=by fin_cases x <;> fin_cases y <;> norm_num [z3,rN,u3,yx]
lemma wB (x z:Fin 3):z4 x z=(rO x z:E)/(yx:E):=by fin_cases x <;> fin_cases z <;> norm_num [z4,rO,u3,yx]
lemma yd (x:Fin 3):zo x=(xS x:E)/(yx:E):=by fin_cases x <;> norm_num [zo,xS,u3,yx]
lemma rK (T:Fin 3->Fin 3->E) (Tn:Fin 3->Fin 3->ℕ) (j:∀x y,T x y=(Tn x y:E)/(yx:E)) (r:Fin 3->ℕ) (m:∀y,r y=∑x,xS x*Tn x y) (h:∀y,zU (r y) td=true) {c:E} {k:ℤ} (e:0<=c) (g:c=(k:E)/(yx:E)):c*N4.z7 (fun y=>∑x,zo x*T x y)<=(zv (k*∑y,(zL (r y) td).2) (yx:ℤ):E)/(zd:E):=by
 have d:(td:E)=(yx:E)*(yx:E):=by norm_num [yx,td]
 have i:N4.z7 (fun y=>∑x,zo x*T x y)<=((∑y,(zL (r y) td).2:ℤ):E)/(zd:E):=by
   simp only[N4.z7,Int.cast_sum,_l];refine _e fun y _=>?_
   have n:(∑x,zo x*T x y)=(r y:E)/(td:E):=by
     simp only[yd,j,m,_w,_x,_l]
     exact _a rfl fun x _=>by rw[d];ring
   rw[n];exact (wu (r y) td (by decide) (ur (h y))).2
 calc c*N4.z7 _<=c*(((∑y,(zL (r y) td).2:ℤ):E)/(zd:E)):=
       _m i e
   _=(((k*∑y,(zL (r y) td).2:ℤ):E)/((yx:ℤ):E))/(zd:E):=by rw[g];push_cast;ring
   _<=_:=_o (xq (by decide)) (_r ys)
lemma ud :yY (-10647120/10^7) zo<=(u5:E)/(zd:E):=by
 have g:=rK z3 rN wA o7 (fun _=>rfl) qo
   (_r xF) (k:=546388044486) (by norm_num [zh,u3,yx])
 have h:=rK z4 rO wB o8 (fun _=>rfl) qp
   (E1.mpr (_r xc)) (k:=yx-546388044486) (by norm_num [zh,u3,yx])
 set d:ℤ:=(xS 1:ℤ)*(-393210549796)+(xS 2:ℤ)*(-149290191142)
 have i:(zH (zd*d) (td:ℤ):E)/(zd:E)<=∑x:Fin 3,zo x*zf x:=by
   have e:=_o (xu (by decide:(0:ℤ) < td) (a:=zd*d)) (_r ys)
   rwa [show (((zd*d:ℤ):E)/((td:ℤ):E))/(zd:E)=∑x:Fin 3,zo x*zf x by
     simp only[_A,zo,zf,u3,td,d,xS,zd];push_cast;norm_num]at e
 have j:(-10647120/10^7:E)=(-10647120000:E)/(zd:E):=(by norm_num [zd]);unfold yY u5;dsimp only;push_cast
 simp only[A0,A1];linarith
def x7 (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ):Fin 2×Fin 4×Fin 4×(Fin 3×Fin 3)->E:=fun t=>(Pq t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2:E)/(yx:E)
def xf:(Fin 2×Fin 2)×Fin 4×Fin 4×(Fin 3×Fin 3)->E:=fun t=>
   if t.1.1=0 then ((xR:E)/(xo:E))*x7 yG (t.1.2,t.2)
   else (((xo-xR:ℕ):E)/(xo:E))*x7 yH (t.1.2,t.2)
lemma yD (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (d:∑e:Fin 2,∑u:Fin 4,∑v:Fin 4,∑g:Fin 3,∑h:Fin 3,Pq e u v g h=yx):zm (x7 Pq):=by
 refine⟨fun _=>_q (_G _) (_G _),?_⟩;simp only[x7,_b,<-_l]
 rw[show (∑e,∑u,∑v,∑g,∑h,(Pq e u v g h:E))=yx by exact_mod_cast d,D8 (by norm_num [yx])]
lemma uF:zm xf:=by
 have d:=yD yG tX;have e:=yD yH tY
 refine⟨fun t=>by dsimp [xf];split_ifs <;> exact _p (_q (_G _) (_G _)) (by first | exact d.1 _ | exact e.1 _),?_⟩
 rw[_b,_b,Fin.sum_univ_two];simp only[xf,Fin.isValue,↓reduceIte,one_ne_zero,<-_j]
 rw[show (∑wc,∑t,x7 yG (wc,t))=1 by simpa [_b] using d.2,
   show (∑wc,∑t,x7 yH (wc,t))=1 by simpa [_b] using e.2]
 norm_num [xR,xo]
lemma uY (f:Fin 3×Fin 3->Fin 3) (e:∀x,∑wc,∑u,∑v,∑a,∑b,(if f (a,b)=x then x7 yG (wc,u,v,a,b) else 0)=zo x) (g:∀x,∑wc,∑u,∑v,∑a,∑b,(if f (a,b)=x then x7 yH (wc,u,v,a,b) else 0)=zo x):push (fun t=>f t.2.2.2) xf=zo:=by
 ext x;unfold push;rw[_b,_b,Fin.sum_univ_two];simp only[xf,Fin.isValue,↓reduceIte,one_ne_zero,_b]
 have d:∀(c:E) (P:Fin 2×Fin 4×Fin 4×(Fin 3×Fin 3)->E),(∑wc,∑u,∑v,∑a,∑b,@ite _ (f (a,b)=x) (Classical.propDecidable _) (c*P (wc,u,v,a,b)) 0)=c*∑wc,∑u,∑v,∑a,∑b,if f (a,b)=x then P (wc,u,v,a,b) else 0:=fun c P=>by
   simp only[_j]
   refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by split_ifs <;> ring
 rw[d,d,e,g];norm_num [xR,xo];ring
lemma rn:push (fun t=>t.2.2.2.1) xf=zo:=by
 refine uY Prod.fst ?_ ?_ <;> intro x
 . simp_rw[_k (s:=Finset.univ) (t:=Finset.univ) (f:=fun a b=>if a=x then x7 yG (_,_,_,a,b) else 0),z8 x];simp only[x7,<-_l,yd];congr 1;exact_mod_cast qJ x
 . simp_rw[_k (s:=Finset.univ) (t:=Finset.univ) (f:=fun a b=>if a=x then x7 yH (_,_,_,a,b) else 0),z8 x];simp only[x7,<-_l,yd];congr 1;exact_mod_cast qL x
lemma ro:push (fun t=>t.2.2.2.2) xf=zo:=by
 refine uY Prod.snd ?_ ?_ <;> intro x
 . simp_rw[z8 x];simp only[x7,<-_l,yd];congr 1;exact_mod_cast qK x
 . simp_rw[z8 x];simp only[x7,<-_l,yd];congr 1;exact_mod_cast qM x
lemma wO {A B C:Type*} [_T A] [_T B] [_T C] {d:A×B->E} {P:A->E} (e:push Prod.fst d=P) (f:A->C):push (fun z:A×B=>f z.1) d=push f P:=by rw[<-e,z6];rfl
lemma xG {Q U V X e g:Type*} [_T Q] [_T U] [_T V] [_T X] [_T e] [_T g] (P:Q×U×V×X->E) (W:X->e×g->E) (j:IsBC W):
   let d:(Q×U×V×X)×(e×g)->E:=fun z=>P z.1*W z.1.2.2.2 z.2
   zc P W=N1.z7 (push (fun z=>z.2.1) d) -
     N1.z7 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) d)+N1.z7 (push (fun z=>(z.2.2,z.1.1)) d) -
     N1.z7 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) d)+N1.z7 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P):=by
 intro d;classical
 have i:push Prod.fst d=P:=by
   ext t;simp only[push,d];rw[_b]
   have:∀a:Q×U×V×X,(∑y:e×g,if a=t then P a*W a.2.2.2 y else 0)=if a=t then P a else 0:=fun a=>by
     by_cases h:a=t <;> simp[h,<-_j,j.2]
   simp_rw[this,z8 t]
 unfold zc yN y6;dsimp only;simp only[z6];dsimp only[Function.comp_def];rw[wO i (fun t=>(t.1,t.2.1)),wO i (fun t=>(t.2.2.1,t.1)),wO i (fun t=>t.1)]
 rw[show N1.z7 (push (fun t:Q×U×V×X=>(t.1,t.2.1)) P)=N1.z7 (push (fun t:Q×U×V×X=>(t.2.1,t.1)) P) by
   rw[<-zb (_J Q U),z6];rfl]
 ring
lemma vD {A B C:Type*} [_T A] [_T B] [_T C] (e:A ≃ B) (d:A->E) (h:B->E) (j:∀a,d a=h (e a)) (g:A->C) (f:B->C) (i:∀a,g a=f (e a)):push g d=push f h:=by
 ext c;simp only[push];exact _c e _ _ fun a=>by rw[j,i]
lemma qW {X d e:Type*} [_T d] [_T e] {W:X->d×e->E} (g:IsBC W):IsBC (fun x (y:e×d)=>W x (y.2,y.1)):=⟨fun x y=>g.1 x (y.2,y.1),fun x=>(_c (_J e d) _ (W x) (fun _=>rfl)).trans (g.2 x)⟩
lemma vC {Q U V X e g:Type*} [_T Q] [_T U] [_T V] [_T X] [_T e] [_T g] (P:Q×U×V×X->E) (W:X->e×g->E) (m:IsBC W):
   let d:(Q×U×V×X)×(e×g)->E:=fun z=>P z.1*W z.1.2.2.2 z.2
   zl P W=N1.z7 (push (fun z=>z.2.2) d) -
     N1.z7 (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) d)+N1.z7 (push (fun z=>(z.2.1,z.1.1)) d) -
     N1.z7 (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) d)+N1.z7 (push (fun t=>(t.2.1,t.2.2.1,t.1)) P):=by
 intro d;classical
 rw[zk,xG _ _ (qW m)];let j:((Q×V×U×X)×(g×e)) ≃ ((Q×U×V×X)×(e×g)):=⟨fun z=>((z.1.1,z.1.2.2.1,z.1.2.1,z.1.2.2.2),(z.2.2,z.2.1)),fun z=>((z.1.1,z.1.2.2.1,z.1.2.1,z.1.2.2.2),(z.2.2,z.2.1)),fun _=>rfl,fun _=>rfl⟩;let i:(Q×V×U×X) ≃ (Q×U×V×X):=⟨fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun _=>rfl,fun _=>rfl⟩;let h:(V×U×Q) ≃ (U×V×Q):=⟨fun t=>(t.2.1,t.1,t.2.2),fun t=>(t.2.1,t.1,t.2.2),fun _=>rfl,fun _=>rfl⟩
 refine congrArg₂ (·+·) (congrArg₂ (·-·) (congrArg₂ (·+·) (congrArg₂ (·-·) ?_ ?_) ?_) ?_) ?_
 all_goals first | (congr 1;apply vD j <;> intro _ <;> rfl) | (rw[<-zb h,z6];congr 1;apply vD i <;> intro _ <;> rfl)
lemma qX {Q U V X d e:Type} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] {P:Q×U×V×X->E} (g:zm P) {W:X->d×e->E} (h:IsBC W):zm (fun z:(Q×U×V×X)×(d×e)=>P z.1*W z.1.2.2.2 z.2):=by
 refine⟨fun _=>_p (g.1 _) (h.1 _ _),?_⟩;simp only[_b,<-_j]
 have:∀x:X,∑y1:d,∑y2:e,W x (y1,y2)=1:=fun x=>by simpa [_b] using h.2 x
 simp_rw[this,_V];simpa [_b] using g.2
lemma vd {A B C D:Type} [_T A] [_T B] [_T C] [_T D] {e:E} {f0 f1:B->E} (m:zm f0) (n:zm f1) {fm:A->E} (i:A ≃ Fin 2×B) (o:∀a,fm a=(if (i a).1=0 then e*f0 (i a).2 else (1-e)*f1 (i a).2)) (g:A->C) (g0:B->D) (j:C ≃ Fin 2×D) (r:∀a,j (g a)=((i a).1,g0 (i a).2)):N1.z7 (push g fm)=N1.z7 (fun q:Fin 2=>if q=0 then e else 1-e)+e*N1.z7 (push g0 f0)+(1-e)*N1.z7 (push g0 f1):=by
 classical
 let w:Fin 2->E:=fun q=>if q=0 then e else 1-e;rw[<-zb j,z6]
 have u:push (j ∘ g) fm=fun p:Fin 2×D=>w p.1*(if p.1=0 then push g0 f0 else push g0 f1) p.2:=by
   ext ⟨q,d⟩;simp only[push,Function.comp_def,r,o,w];rw[_c i _ (fun x:Fin 2×B=>if (x.1,g0 x.2)=(q,d) then (if x.1=0 then e*f0 x.2 else (1-e)*f1 x.2) else 0) (fun _=>rfl),_b]
   have v:∀q':Fin 2,(∑b:B,if (q',g0 b)=(q,d) then (if q'=0 then e*f0 b else (1-e)*f1 b) else 0)=
       if q'=q then (if q=0 then e else 1-e)*∑b:B,if g0 b=d then (if q=0 then f0 b else f1 b) else 0 else 0:=fun q'=>by
     by_cases h:q'=q
     . subst h;simp only[↓reduceIte,_t,true_and,_j]
       refine _a rfl fun b _=>by split_ifs <;> ring
     . simp[h]
   simp_rw[v,z8 q];fin_cases q <;> simp[push]
 rw[u]
 have h:=xJ w (fun q=>if q=0 then push g0 f0 else push g0 f1)
   (fun q=>by fin_cases q <;> simpa using zg g0 (by first | exact m | exact n))
 rw[Fin.sum_univ_two]at h;simpa [w,A6] using h
lemma u9 {Q U V X d e:Type} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] (P0 P1:Q×U×V×X->E) (r:zm P0) (u:zm P1) (W:X->d×e->E) (v:IsBC W) (g:E) (y:0<=g) (a0:g<=1):
   let Pmix:(Fin 2×Q)×U×V×X->E:=fun t=>
     if t.1.1=0 then g*P0 (t.1.2,t.2) else (1-g)*P1 (t.1.2,t.2)
   g*zc P0 W+(1-g)*zc P1 W<=zc Pmix W:=by
 intro Pmix;classical
 rw[xG Pmix W v,xG P0 W v,xG P1 W v];let j0:(Q×U×V×X)×(d×e)->E:=fun z=>P0 z.1*W z.1.2.2.2 z.2;let j1:(Q×U×V×X)×(d×e)->E:=fun z=>P1 z.1*W z.1.2.2.2 z.2;let q:((Fin 2×Q)×U×V×X)×(d×e)->E:=fun z=>Pmix z.1*W z.1.2.2.2 z.2;have j:=qX r v;have m:=qX u v;let o:(((Fin 2×Q)×U×V×X)×(d×e)) ≃ (Fin 2×((Q×U×V×X)×(d×e))):=⟨fun z=>(z.1.1.1,((z.1.1.2,z.1.2),z.2)),fun x=>(((x.1,x.2.1.1),x.2.1.2),x.2.2),fun _=>rfl,fun _=>rfl⟩;let eP:((Fin 2×Q)×U×V×X) ≃ (Fin 2×(Q×U×V×X)):=⟨fun t=>(t.1.1,(t.1.2,t.2)),fun x=>((x.1,x.2.1),x.2.2),fun _=>rfl,fun _=>rfl⟩
 have n:∀z,q z=if (o z).1=0 then g*j0 (o z).2 else (1-g)*j1 (o z).2:=fun z=>by
   dsimp [q,j0,j1,Pmix,o];split_ifs <;> ring
 have h:push (fun z=>z.2.1) q=fun y1=>g*push (fun z=>z.2.1) j0 y1+(1-g)*push (fun z=>z.2.1) j1 y1:=by
   ext y1;unfold push
   rw[_c o _ (fun x=>if x.2.2.1=y1 then (if x.1=0 then g*j0 x.2 else (1-g)*j1 x.2) else 0) (fun z=>by rw[n];rfl),_b,Fin.sum_univ_two]
   simp only[Fin.isValue,↓reduceIte,one_ne_zero,_j]
   congr 1 <;> refine _a rfl fun _ _=>by split_ifs <;> ring
 have i:g*N1.z7 (push (fun z=>z.2.1) j0)+(1-g)*N1.z7 (push (fun z=>z.2.1) j1)<=N1.z7 (push (fun z=>z.2.1) q):=by rw[h];exact w8 _ _ g y a0 (yr _ j.1) (yr _ m.1)
 have a1:=vd j m o n (fun z=>((z.1.1,z.1.2.1),z.2.1)) (fun z=>((z.1.1,z.1.2.1),z.2.1))
   ⟨fun x=>(x.1.1.1,((x.1.1.2,x.1.2),x.2)),fun x=>(((x.1,x.2.1.1),x.2.1.2),x.2.2),fun _=>rfl,fun _=>rfl⟩ (fun _=>rfl)
 have a2:=vd j m o n (fun z=>(z.2.2,z.1.1)) (fun z=>(z.2.2,z.1.1))
   ⟨fun x=>(x.2.1,(x.1,x.2.2)),fun x=>(x.2.1,(x.1,x.2.2)),fun _=>rfl,fun _=>rfl⟩ (fun _=>rfl)
 have a3:=vd j m o n (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) (fun z=>(z.1.2.2.1,z.2.2,z.1.1))
   ⟨fun x=>(x.2.2.1,(x.1,x.2.1,x.2.2.2)),fun x=>(x.2.1,x.2.2.1,(x.1,x.2.2.2)),fun _=>rfl,fun _=>rfl⟩ (fun _=>rfl)
 have b0:=vd r u (fm:=Pmix) eP (fun _=>rfl) (fun t=>(t.2.1,t.2.2.1,t.1)) (fun t=>(t.2.1,t.2.2.1,t.1))
   ⟨fun x=>(x.2.2.1,(x.1,x.2.1,x.2.2.2)),fun x=>(x.2.1,x.2.2.1,(x.1,x.2.2.2)),fun _=>rfl,fun _=>rfl⟩ (fun _=>rfl)
 change _<=N1.z7 (push (fun z=>z.2.1) q)-N1.z7 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) q)+N1.z7 (push (fun z=>(z.2.2,z.1.1)) q)-N1.z7 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) q)+N1.z7 (push (fun t=>(t.2.1,t.2.2.1,t.1)) Pmix);rw[a1,a2,a3,b0];linarith[i]
lemma qB {Q U V X:Type*} [_T Q] [_T U] [_T V] [_T X] {P:Q×U×V×X->E} (d:zm P):zm (fun t:Q×V×U×X=>P (t.1,t.2.2.1,t.2.1,t.2.2.2)):=⟨fun _=>d.1 _,(_c ⟨fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun t=>(t.1,t.2.2.1,t.2.1,t.2.2.2),fun _=>rfl,fun _=>rfl⟩ _ P (fun _=>rfl)).trans d.2⟩
lemma rg {Q U V X d e:Type} [_T Q] [_T U] [_T V] [_T X] [_T d] [_T e] (P0 P1:Q×U×V×X->E) (j:zm P0) (m:zm P1) (W:X->d×e->E) (n:IsBC W) (g:E) (h:0<=g) (i:g<=1):
   let Pmix:(Fin 2×Q)×U×V×X->E:=fun t=>
     if t.1.1=0 then g*P0 (t.1.2,t.2) else (1-g)*P1 (t.1.2,t.2)
   g*zl P0 W+(1-g)*zl P1 W<=zl Pmix W:=by
 intro Pmix;rw[zk P0 W,zk P1 W,zk Pmix W];exact u9 _ _ (qB j) (qB m) _ (qW n) g h i
def xN:(Fin 3×Fin 3)->(Fin 3×Fin 3)×(Fin 3×Fin 3)->E:=fun x y=>xL x.1 (y.1.1,y.2.1)*xL x.2 (y.1.2,y.2.2)
lemma wZ (d g e h:Fin 3):∑z1:Fin 3,∑z2:Fin 3,xN (d,g) ((e,h),(z1,z2))=z3 d e*z3 g h:=by simp only[xN,xL];simp_rw[mul_mul_mul_comm (z3 d e),<-_j,zI,_V,zI,_V]
lemma ue (d e g h:Fin 3):∑y1:Fin 3,∑y2:Fin 3,xN (d,e) ((y1,y2),(g,h))=z4 d g*z4 e h:=by simp only[xN,xL];simp_rw[mul_mul_mul_comm (z3 d _),<-_i,<-_j,zC,_V,zC,B1]
lemma vI:IsBC xN:=by refine⟨fun _ _=>_p (vj.1 _ _) (vj.1 _ _),fun ⟨x1,x2⟩=>?_⟩;simp only[_b,wZ,<-_j,zC,_V]
lemma yW:(y5:E)=(yx:E)*(yx:E)*(yx:E):=by norm_num [yx,y5]
lemma yf {α:Type*} [_T α] (P:Prop) [Decidable P] (f:α->E):(∑a:α,if P then f a else 0)=if P then ∑a:α,f a else 0:=by
 by_cases h:P <;> simp[h]
abbrev oE:=Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ
def qn (Pq:oE):(Fin 2×Fin 4×Fin 4×(Fin 3×Fin 3))×((Fin 3×Fin 3)×(Fin 3×Fin 3))->E:=fun z=>x7 Pq z.1*xN z.1.2.2.2 z.2
lemma rD (Pq:oE) (d:Fin 2) (u:Fin 4) (e g:Fin 3):push (fun z=>((z.1.1,z.1.2.1),z.2.1)) (qn Pq) ((d,u),(e,g))=(xO Pq d u e g:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t,and_assoc];simp_rw[ite_and,yf,z8,<-_j,wZ];simp only[x7,wA,xO,_w,_x,_l]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma rE (Pq:oE) (d:Fin 2) (u:Fin 4) (e g:Fin 3):push (fun z=>(z.1.2.1,z.2.1,z.1.1)) (qn Pq) (u,(e,g),d)=(xO Pq d u e g:E)/(y5:E):=by
 rw[<-rD Pq d u e g];unfold push
 exact _a rfl fun _ _=>by simp only[_t,and_comm,and_left_comm,and_assoc]
lemma pG (Pq:oE) (d:Fin 2) (e g:Fin 3):push (fun z=>(z.2.1,z.1.1)) (qn Pq) ((e,g),d)=(wH Pq d e g:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t,and_comm];simp_rw[ite_and,yf,z8,<-_j,wZ];simp only[x7,wA,wH,xO,_w,_x,_l]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma on (Pq:oE) (d e:Fin 3):push (fun z=>z.2.1) (qn Pq) (d,e)=(re Pq d e:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t];simp_rw[ite_and,yf,z8,<-_j,wZ];simp only[x7,wA,re,wH,xO,_w,_x,_l]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma rF (Pq:oE) (e:Fin 2) (v:Fin 4) (g h:Fin 3):push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) (qn Pq) (v,(g,h),e)=(xP Pq e v g h:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t]
 simp_rw[show ∀(i:Fin 4) (a b:Fin 3) (d:Fin 2),(i=v/\(a=g/\b=h)/\d=e)↔(d=e/\i=v/\a=g/\b=h) by tauto]
 simp_rw[ite_and,yf,z8,<-_j,ue];simp only[x7,wB,xP,_w,_x,_l]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma rG (Pq:oE) (d:Fin 2) (v:Fin 4) (e g:Fin 3):push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) (qn Pq) ((d,v),(e,g))=(xP Pq d v e g:E)/(y5:E):=by
 rw[<-rF Pq d v e g];unfold push
 exact _a rfl fun _ _=>by simp only[_t,and_comm,and_left_comm,and_assoc]
lemma pH (Pq:oE) (e:Fin 2) (g h:Fin 3):push (fun z=>(z.2.2,z.1.1)) (qn Pq) ((g,h),e)=(wJ Pq e g h:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t]
 simp_rw[show ∀(a b:Fin 3) (d:Fin 2),((a=g/\b=h)/\d=e)↔(d=e/\a=g/\b=h) by tauto]
 simp_rw[ite_and,yf,z8,<-_j,ue];rw[_k];simp only[x7,wB,wJ,xP,_w,_x,_l]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma oq (Pq:oE) (d e:Fin 3):push (fun z=>z.2.2) (qn Pq) (d,e)=(rf Pq d e:E)/(y5:E):=by
 unfold push;simp only[qn,_b,_t];simp_rw[ite_and,yf,z8,<-_j,ue];simp only[x7,wB,rf,wJ,xP,_w,_x,_l];refine _a rfl fun _ _=>?_;rw[_k]
 refine _a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>_a rfl fun _ _=>by rw[yW];ring
lemma rC (Pq:oE) (e:Fin 2) (u v:Fin 4):push (fun t=>(t.2.1,t.2.2.1,t.1)) (x7 Pq) (u,v,e)=(yE Pq e u v:E)/(yx:E):=by
 unfold push;simp only[_b,_t]
 simp_rw[show ∀(g h:Fin 4) (d:Fin 2),(g=u/\h=v/\d=e)↔(d=e/\g=u/\h=v) by tauto]
 simp_rw[ite_and,yf,z8,x7,yE,_w,_l]
lemma wW {α g:Type*} [_T α] [_T g] (e:α ≃ g) (p:g->E) (f:α->ℕ) (D:ℕ) (h:0 < D) (i:∀a,p (e a)=(f a:E)/(D:E)) (d:∀a,zU (f a) D=true):((∑a,(zL (f a) D).1:ℤ):E)/(zd:E)<=N1.z7 p:=by rw[N1.z7,<-_c e (fun a=>negMulLog (p (e a))) _ (fun _=>rfl)];simp only[i,Int.cast_sum,_l];exact _e fun a _=>(wu _ D h (ur (d a))).1
lemma uN {α g:Type*} [_T α] [_T g] (e:α ≃ g) (p:g->E) (f:α->ℕ) (D:ℕ) (h:0 < D) (i:∀a,p (e a)=(f a:E)/(D:E)) (d:∀a,zU (f a) D=true):N1.z7 p<=((∑a,(zL (f a) D).2:ℤ):E)/(zd:E):=by rw[N1.z7,<-_c e (fun a=>negMulLog (p (e a))) _ (fun _=>rfl)];simp only[i,Int.cast_sum,_l];exact _e fun a _=>(wu _ D h (ur (d a))).2
lemma wU (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (q:∀y1 y2:Fin 3,zU (re Pq y1 y2) y5=true) (e:∀wc:Fin 2,∀u:Fin 4,∀y1 y2:Fin 3,zU (xO Pq wc u y1 y2) y5=true) (h:∀wc:Fin 2,∀z1 z2:Fin 3,zU (wJ Pq wc z1 z2) y5=true) (g:∀wc:Fin 2,∀v:Fin 4,∀z1 z2:Fin 3,zU (xP Pq wc v z1 z2) y5=true) (d:∀wc:Fin 2,∀u v:Fin 4,zU (yE Pq wc u v) yx=true):(qk Pq:E)/(zd:E)<=zc (x7 Pq) xN:=by
 rw[xG (x7 Pq) xN vI]
 have i:=wW (_O (Fin 3×Fin 3)) (push (fun z=>z.2.1) (qn Pq)) (fun p=>re Pq p.1 p.2) y5 (by decide) (fun ⟨y1,y2⟩=>by dsimp;exact on Pq y1 y2) (fun ⟨y1,y2⟩=>q y1 y2)
 have j:=uN (_O _) (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) (qn Pq)) (fun p:(Fin 2×Fin 4)×Fin 3×Fin 3=>xO Pq p.1.1 p.1.2 p.2.1 p.2.2) y5 (by decide) (fun ⟨⟨wc,u⟩,⟨y1,y2⟩⟩=>by dsimp;exact rD Pq wc u y1 y2) (fun ⟨⟨wc,u⟩,⟨y1,y2⟩⟩=>e wc u y1 y2)
 have m:=wW ⟨fun p:Fin 2×Fin 3×Fin 3=>(p.2,p.1),fun p=>(p.2,p.1),fun _=>rfl,fun _=>rfl⟩ (push (fun z=>(z.2.2,z.1.1)) (qn Pq)) (fun p=>wJ Pq p.1 p.2.1 p.2.2) y5 (by decide) (fun ⟨wc,z1,z2⟩=>by dsimp;exact pH Pq wc z1 z2) (fun ⟨wc,z1,z2⟩=>h wc z1 z2)
 have n:=uN ⟨fun p:Fin 2×Fin 4×Fin 3×Fin 3=>(p.2.1,p.2.2,p.1),fun p=>(p.2.2,p.1,p.2.1),fun _=>rfl,fun _=>rfl⟩ (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) (qn Pq)) (fun p=>xP Pq p.1 p.2.1 p.2.2.1 p.2.2.2) y5 (by decide) (fun ⟨wc,v,z1,z2⟩=>by dsimp;exact rF Pq wc v z1 z2) (fun ⟨wc,v,z1,z2⟩=>g wc v z1 z2)
 have o:=wW ⟨fun p:Fin 2×Fin 4×Fin 4=>(p.2.1,p.2.2,p.1),fun p=>(p.2.2,p.1,p.2.1),fun _=>rfl,fun _=>rfl⟩ (push (fun t=>(t.2.1,t.2.2.1,t.1)) (x7 Pq)) (fun p=>yE Pq p.1 p.2.1 p.2.2) yx (by decide) (fun ⟨wc,u,v⟩=>by dsimp;exact rC Pq wc u v) (fun ⟨wc,u,v⟩=>d wc u v)
 unfold qn at i j m n;simp only[_b,Int.cast_sum]at i j m n o;unfold qk;push_cast;simp only[A0,A1];linarith
lemma wy (Pq:Fin 2->Fin 4->Fin 4->Fin 3->Fin 3->ℕ) (q:∀z1 z2:Fin 3,zU (rf Pq z1 z2) y5=true) (g:∀wc:Fin 2,∀v:Fin 4,∀z1 z2:Fin 3,zU (xP Pq wc v z1 z2) y5=true) (h:∀wc:Fin 2,∀y1 y2:Fin 3,zU (wH Pq wc y1 y2) y5=true) (e:∀wc:Fin 2,∀u:Fin 4,∀y1 y2:Fin 3,zU (xO Pq wc u y1 y2) y5=true) (d:∀wc:Fin 2,∀u v:Fin 4,zU (yE Pq wc u v) yx=true):(ql Pq:E)/(zd:E)<=zl (x7 Pq) xN:=by
 rw[vC (x7 Pq) xN vI]
 have i:=wW (_O (Fin 3×Fin 3)) (push (fun z=>z.2.2) (qn Pq)) (fun p=>rf Pq p.1 p.2) y5 (by decide) (fun ⟨z1,z2⟩=>by dsimp;exact oq Pq z1 z2) (fun ⟨z1,z2⟩=>q z1 z2)
 have j:=uN (_O _) (push (fun z=>((z.1.1,z.1.2.2.1),z.2.2)) (qn Pq)) (fun p:(Fin 2×Fin 4)×Fin 3×Fin 3=>xP Pq p.1.1 p.1.2 p.2.1 p.2.2) y5 (by decide) (fun ⟨⟨wc,v⟩,⟨z1,z2⟩⟩=>by dsimp;exact rG Pq wc v z1 z2) (fun ⟨⟨wc,v⟩,⟨z1,z2⟩⟩=>g wc v z1 z2)
 have m:=wW ⟨fun p:Fin 2×Fin 3×Fin 3=>(p.2,p.1),fun p=>(p.2,p.1),fun _=>rfl,fun _=>rfl⟩ (push (fun z=>(z.2.1,z.1.1)) (qn Pq)) (fun p=>wH Pq p.1 p.2.1 p.2.2) y5 (by decide) (fun ⟨wc,y1,y2⟩=>by dsimp;exact pG Pq wc y1 y2) (fun ⟨wc,y1,y2⟩=>h wc y1 y2)
 have n:=uN ⟨fun p:Fin 2×Fin 4×Fin 3×Fin 3=>(p.2.1,p.2.2,p.1),fun p=>(p.2.2,p.1,p.2.1),fun _=>rfl,fun _=>rfl⟩ (push (fun z=>(z.1.2.1,z.2.1,z.1.1)) (qn Pq)) (fun p=>xO Pq p.1 p.2.1 p.2.2.1 p.2.2.2) y5 (by decide) (fun ⟨wc,u,y1,y2⟩=>by dsimp;exact rE Pq wc u y1 y2) (fun ⟨wc,u,y1,y2⟩=>e wc u y1 y2)
 have o:=wW ⟨fun p:Fin 2×Fin 4×Fin 4=>(p.2.1,p.2.2,p.1),fun p=>(p.2.2,p.1,p.2.1),fun _=>rfl,fun _=>rfl⟩ (push (fun t=>(t.2.1,t.2.2.1,t.1)) (x7 Pq)) (fun p=>yE Pq p.1 p.2.1 p.2.2) yx (by decide) (fun ⟨wc,u,v⟩=>by dsimp;exact rC Pq wc u v) (fun ⟨wc,u,v⟩=>d wc u v)
 unfold qn at i j m n;simp only[_b,Int.cast_sum]at i j m n o;unfold ql;push_cast;simp only[A0,A1];linarith
lemma uz {val:E} {d e:ℤ} {v0 v1:E} (i:((xR:E)/xo)*v0+(1-(xR:E)/xo)*v1<=val) (o:(d:E)/zd<=v0) (q:(e:E)/zd<=v1) (h:(2*u5*(xo:ℤ)) < (xR:ℤ)*d+((xo-xR:ℕ):ℤ)*e):2*yY (-10647120/10^7) zo < val:=by
 rw[show (1:E)-(xR:E)/xo=((xo-xR:ℕ):E)/xo by norm_num [xR,xo]]at i
 have r:=ud;have g:2*(u5:E)*xo < (xR:E)*d+((xo-xR:ℕ):E)*e:=(by exact_mod_cast h);have v:(zd:E)≠0:=_s ys
 have u:(xo:E)≠0:=by norm_num [xo]
 have n:2*((u5:E)/zd) < ((xR:E)/xo)*((d:E)/zd)+(((xo-xR:ℕ):E)/xo)*((e:E)/zd):=by
   calc _=2*(u5:E)*xo/((zd:E)*xo):=by field_simp
     _ < _:=div_lt_div_of_pos_right g (_U ys (by norm_num [xo]:(0:E) < xo))
     _=_:=by field_simp
 have j:=_m o (by norm_num [xR,xo]:(0:E)<=(xR:E)/xo)
 have m:=_m q (by norm_num [xR,xo]:(0:E)<=((xo-xR:ℕ):E)/xo)
 linarith
lemma rm :(fun t:(Fin 2×Fin 2)×Fin 4×Fin 4×(Fin 3×Fin 3)=> if t.1.1=0 then (xR:E)/xo*x7 yG (t.1.2,t.2) else (1-(xR:E)/xo)*x7 yH (t.1.2,t.2))=xf:=by
 funext t;dsimp only[xf]
 rw[show (1:E)-(xR:E)/xo=((xo-xR:ℕ):E)/xo by norm_num [xR,xo]]
theorem un :2*yY (-10647120/10^7) zo < zc xf xN:=uz
   (rm ▸ u9 _ _ (yD _ tX) (yD _ tY) xN vI
     ((xR:E)/xo) (by norm_num [xR,xo]) (by norm_num [xR,xo]))
   (wU _ rS vv r5 vw vu)
   (wU _ rU vy r7 vA vx)
   pU
theorem vX :2*yY (-10647120/10^7) zo < zl xf xN:=uz
   (rm ▸ rg _ _ (yD _ tX) (yD _ tY) xN vI
     ((xR:E)/xo) (by norm_num [xR,xo]) (by norm_num [xR,xo]))
   (wy _ rT vw r4 vv vu)
   (wy _ rV vA r6 vy vx)
   pV
end
end N6
end
section
open scoped BigOperators
open OMA.S_itp_broadcast_channel N1 N2 N3
open N4 N5 N6
namespace N7
noncomputable section
lemma rp {α:Type*} [_T α] (p:α->E):N4.z7 p=N1.z7 p:=rfl
lemma wk {Q A:Type*} [_T Q] [_T A] {w:Q->E} (j:∀q,0<=w q) {r:Q->A->E} (e:∀q a,0<=r q a) (d:∀q,w q≠0->∑a,r q a=1):N1.z7 (fun p:Q×A=>w p.1*r p.1 p.2)=N1.z7 w+∑q:Q,w q*N1.z7 (r q):=by
 unfold N1.z7;rw[_b,<-_g];refine _a rfl fun q _=>?_
 by_cases hq:w q=0
 . simp[hq,negMulLog]
 . have i:0 < w q:=_Q (j q) (_2 hq)
   have h:∀a:A,negMulLog (w q*r q a)=r q a*negMulLog (w q)+w q*negMulLog (r q a):=fun a=>by
     by_cases ha:r q a=0
     . simp[ha,negMulLog]
     . have g:0 < r q a:=_Q (e q a) (_2 ha);simp only[negMulLog];rw[_y (_s i) (_s g)];ring
   simp_rw[h,_g,<-_i,d q hq,B1,<-_j]
lemma tr {n g i:ℕ} (P:Fin n×Fin g×Fin i×Fin 3->E) (w:Fin n->E) (b0:∀q,0<=w q) (Pq:Fin n->Fin g×Fin i×Fin 3->E) (e:∀q uvx,P (q,uvx)=w q*Pq q uvx) (a1:∀q uvx,0<=Pq q uvx) (m:∀q,w q≠0->∑uvx,Pq q uvx=1) (M:Fin 3->Fin 3->E) (r:∀x y,0 < M x y) (a0:∀x,∑y,M x y=1) (J:(Fin n×Fin g×Fin i×Fin 3)×(Fin 3×Fin 3)->E) (d:Fin 3×Fin 3->Fin 3) (j:∀t o,∑yz:Fin 3×Fin 3,(if d yz=o then J (t,yz) else 0)=P t*M t.2.2.2 o):N1.z7 (push (fun z=>(d z.2,z.1.1)) J)=N1.z7 w+∑q:Fin n,w q*N1.z7 (fun o=>∑x:Fin 3,zO (Pq q) x*M x o):=by
 classical
 rw[<-zb (_J (Fin 3) (Fin n)),z6]
 have b1:push (⇑(_J (Fin 3) (Fin n)) ∘
     fun z:(Fin n×Fin g×Fin i×Fin 3)×(Fin 3×Fin 3)=>(d z.2,z.1.1)) J=fun p:Fin n×Fin 3=>w p.1*∑x:Fin 3,zO (Pq p.1) x*M x p.2:=by
   ext ⟨q,o⟩;dsimp only[push,zO,Function.comp_def,Equiv.prodComm_apply,Prod.swap_prod_mk];rw[_b]
   have hL:∀t:Fin n×Fin g×Fin i×Fin 3,∑yz:Fin 3×Fin 3,(if (t.1,d yz)=(q,o) then J (t,yz) else 0)=
       if t.1=q then P t*M t.2.2.2 o else 0:=fun t=>by
     by_cases ht:t.1=q
     . subst ht;rw[_X rfl,<-j t o]
       refine _a rfl fun yz _=>by
         by_cases hs:d yz=o
         . have h':(t.1,d yz)=(t.1,o):=_v rfl hs;rw[_X h',_X hs]
         . have a3:(t.1,d yz)≠(t.1,o):=fun h=>hs (_u Prod.snd h);rw[_Y a3,_Y hs]
     . rw[_Y ht];exact _f fun yz _=>by
         have a3:(t.1,d yz)≠(q,o):=fun h=>ht (_u Prod.fst h);rw[_Y a3]
   rw[_a rfl fun t _=>by convert hL t];rw[_b]
   have a2:∀q':Fin n,∑uvx:Fin g×Fin i×Fin 3,(if q'=q then P (q',uvx)*M uvx.2.2 o else 0)=
       if q'=q then ∑uvx:Fin g×Fin i×Fin 3,P (q',uvx)*M uvx.2.2 o else 0:=fun q'=>by
     by_cases h:q'=q
     . subst h;simp only[↓reduceIte]
     . rw[_Y h];exact _f fun _ _=>by rw[_Y h]
   rw[_a rfl fun q' _=>by convert a2 q'];rw[z8 q]
   simp_rw[e,_W,<-_j];congr 1
   calc ∑uvx:Fin g×Fin i×Fin 3,Pq q uvx*M uvx.2.2 o
       =∑u:Fin g,∑v:Fin i,∑x:Fin 3,Pq q (u,v,x)*M x o:=by rw[_b];simp_rw[_b]
     _=∑u:Fin g,∑x:Fin 3,∑v:Fin i,Pq q (u,v,x)*M x o:=_a rfl fun _ _=>_k
     _=∑x:Fin 3,∑u:Fin g,∑v:Fin i,Pq q (u,v,x)*M x o:=_k
     _=∑x:Fin 3,(∑u:Fin g,∑v:Fin i,Pq q (u,v,x))*M x o:=_a rfl fun _ _=>by simp_rw[_i]
 rw[b1]
 exact wk b0
   (fun q o=>_d fun x _=>_p (_d fun u _=>_d fun v _=>a1 q (u,v,x)) (_r (r x o)))
   (fun q hq=>by
     rw[_k];simp_rw[<-_j,a0,_V]
     have:=m q hq
     rw[_b]at this;simp_rw[_b]at this
     calc ∑x:Fin 3,∑u:Fin g,∑v:Fin i,Pq q (u,v,x)
         =∑u:Fin g,∑x:Fin 3,∑v:Fin i,Pq q (u,v,x):=_k
       _=∑u:Fin g,∑v:Fin i,∑x:Fin 3,Pq q (u,v,x):=_a rfl fun _ _=>_k
       _=1:=this)
lemma tp {n m i:ℕ} (P:Fin n×Fin m×Fin i×Fin 3->E) (w:Fin n->E) (a1:∀q,0<=w q) (Pq:Fin n->Fin m×Fin i×Fin 3->E) (d:∀q uvx,P (q,uvx)=w q*Pq q uvx) (r:∀q uvx,0<=Pq q uvx) (o:∀q,w q≠0->∑uvx,Pq q uvx=1) (b0:∀t y,∑yz:Fin 3×Fin 3,(if yz.1=y then P t*xL t.2.2.2 yz else 0)=P t*z3 t.2.2.2 y) (b1:∀t z,∑yz:Fin 3×Fin 3,(if yz.2=z then P t*xL t.2.2.2 yz else 0)=P t*z4 t.2.2.2 z):
   let g:(Fin n×Fin m×Fin i×Fin 3)×(Fin 3×Fin 3)->E:=fun z=>P z.1*xL z.1.2.2.2 z.2
   N1.z7 (push (fun t:Fin n×Fin m×Fin i×Fin 3=>(t.2.1,t.2.2.1,t.1)) P)=N1.z7 w+∑q:Fin n,w q*N1.z7 (za (Pq q))/\N1.z7 (push (fun z=>((z.1.1,z.1.2.1),z.2.1)) g)=N1.z7 w+∑q:Fin n,w q*N1.z7 (zp z3 (Pq q))/\N1.z7 (push (fun z=>(z.1.2.2.1,z.2.2,z.1.1)) g)=N1.z7 w+∑q:Fin n,w q*N1.z7 (zt z4 (Pq q)):=by
 classical
 intro g;refine⟨?_,?_,?_⟩
 . let e:(Fin m×Fin i×Fin n) ≃ (Fin n×(Fin m×Fin i)):=
     { toFun := fun t => (t.2.2, (t.1, t.2.1)), invFun := fun s => (s.2.1, s.2.2, s.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   rw[<-zb e,z6]
   have a0:push (⇑e ∘ fun t:Fin n×Fin m×Fin i×Fin 3=>(t.2.1,t.2.2.1,t.1)) P=fun p:Fin n×(Fin m×Fin i)=>w p.1*za (Pq p.1) p.2:=by
     ext ⟨q,⟨u,v⟩⟩;dsimp only[push,za,Function.comp_def,e,Equiv.coe_fn_mk];rw[_b]
     have j:∀q':Fin n,∑uvx:Fin m×Fin i×Fin 3,(if (q',uvx.1,uvx.2.1)=(q,u,v) then P (q',uvx) else 0)=
         if q'=q then ∑uvx:Fin m×Fin i×Fin 3,(if (uvx.1,uvx.2.1)=(u,v) then P (q',uvx) else 0) else 0:=fun q'=>by
       by_cases h:q'=q
       . subst h;rw[_X rfl]
         refine _a rfl fun uvx _=>by
           by_cases huv:(uvx.1,uvx.2.1)=(u,v)
           . rw[_X (by simp only[_t]at huv ⊢;exact⟨trivial,huv.1,huv.2⟩),_X huv]
           . rw[_Y (fun heq=>huv (by simp only[_t]at heq;exact _v heq.2.1 heq.2.2)),_Y huv]
       . rw[_Y h];exact _f fun uvx _=>by
           rw[_Y (fun heq=>h (_u Prod.fst heq))]
     rw[_a rfl fun q' _=>by convert j q'];rw[z8 q]
     simp_rw[d];rw[_b];simp_rw[_b]
     have hu:∀u':Fin m,∑v':Fin i,∑x:Fin 3,(if (u',v')=(u,v) then w q*Pq q (u',v',x) else 0)=
         if u'=u then ∑x:Fin 3,w q*Pq q (u',v,x) else 0:=fun u'=>by
       by_cases a2:u'=u
       . subst a2;rw[_X rfl]
         have hv:∀v':Fin i,∑x:Fin 3,(if (u',v')=(u',v) then w q*Pq q (u',v',x) else 0)=
             if v'=v then ∑x:Fin 3,w q*Pq q (u',v',x) else 0:=fun v'=>by
           by_cases a3:v'=v
           . subst a3;simp only[↓reduceIte]
           . rw[_Y a3];exact _f fun _ _=>by rw[_Y (fun h=>a3 (_u Prod.snd h))]
         simp_rw[hv];exact z8 v _
       . rw[_Y a2];exact _f fun _ _=>_f fun _ _=>by
           rw[_Y (fun h=>a2 (_u Prod.fst h))]
     simp_rw[hu,z8 u,<-_j]
   rw[a0]
   exact wk a1 (fun q (uv:Fin m×Fin i)=>_d fun x _=>r q (uv.1,uv.2,x))
     (fun q hq=>by
       have:=o q hq
       rw[_b]at this;simp_rw[_b]at this;rw[_b];exact this)
 . let e:((Fin n×Fin m)×Fin 3) ≃ (Fin n×(Fin m×Fin 3)):=Equiv.prodAssoc (Fin n) (Fin m) (Fin 3);rw[<-zb e,z6]
   have a0:push (⇑e ∘ fun z:(Fin n×Fin m×Fin i×Fin 3)×(Fin 3×Fin 3)=>((z.1.1,z.1.2.1),z.2.1)) g=fun p:Fin n×(Fin m×Fin 3)=>w p.1*zp z3 (Pq p.1) p.2:=by
     ext ⟨q,⟨u,y⟩⟩;dsimp only[push,g,zp,Function.comp_def,e,Equiv.prodAssoc,Equiv.coe_fn_mk];rw[_b]
     have hL:∀t:Fin n×Fin m×Fin i×Fin 3,∑yz:Fin 3×Fin 3,(if (t.1,t.2.1,yz.1)=(q,u,y) then P t*xL t.2.2.2 yz else 0)=
         if (t.1,t.2.1)=(q,u) then P t*z3 t.2.2.2 y else 0:=fun t=>by
       by_cases ht:(t.1,t.2.1)=(q,u)
       . rw[_X ht,<-b0 t y]
         refine _a rfl fun yz _=>by
           by_cases hy:yz.1=y
           . rw[_X (by simp only[_t]at ht ⊢;exact⟨ht.1,ht.2,hy⟩),_X hy]
           . rw[_Y (fun h=>hy (by simp only[_t]at h;exact h.2.2)),_Y hy]
       . rw[_Y ht];exact _f fun yz _=>by
           rw[_Y (fun h=>ht (by simp only[_t]at h;exact _v h.1 h.2.1))]
     rw[_a rfl fun t _=>by convert hL t];rw[_b];simp_rw[_b]
     have j:∀q':Fin n,∑u':Fin m,∑v:Fin i,∑x:Fin 3,(if (q',u')=(q,u) then P (q',u',v,x)*z3 x y else 0)=
         if q'=q then ∑v:Fin i,∑x:Fin 3,P (q',u,v,x)*z3 x y else 0:=fun q'=>by
       by_cases hq':q'=q
       . subst hq';rw[_X rfl]
         have a2:∀u':Fin m,∑v:Fin i,∑x:Fin 3,(if (q',u')=(q',u) then P (q',u',v,x)*z3 x y else 0)=
             if u'=u then ∑v:Fin i,∑x:Fin 3,P (q',u',v,x)*z3 x y else 0:=fun u'=>by
           by_cases hu'':u'=u
           . subst hu'';simp only[↓reduceIte]
           . rw[_Y hu''];exact _f fun _ _=>_f fun _ _=>by
               rw[_Y (fun h=>hu'' (_u Prod.snd h))]
         simp_rw[a2];exact z8 u _
       . rw[_Y hq'];exact _f fun _ _=>_f fun _ _=>_f fun _ _=>by
           rw[_Y (fun h=>hq' (_u Prod.fst h))]
     rw[_a rfl fun q' _=>by convert j q'];rw[z8 q]
     simp_rw[d,_W,<-_j]
   rw[a0]
   exact wk a1
     (fun q (uy:Fin m×Fin 3)=>_d fun v _=>_d fun x _=>_p (r q (uy.1,v,x)) (_r (zB x uy.2)))
     (fun q hq=>by
       rw[_b]
       have h1:∀u:Fin m,∑y:Fin 3,∑v:Fin i,∑x:Fin 3,Pq q (u,v,x)*z3 x y=∑v:Fin i,∑x:Fin 3,Pq q (u,v,x):=fun u=>by
         rw[_k];refine _a rfl fun v _=>?_
         rw[_k];refine _a rfl fun x _=>by rw[<-_j,zC,_V]
       simp_rw[h1];have:=o q hq;rw[_b]at this;simp_rw[_b]at this;exact this)
 . let e:(Fin i×Fin 3×Fin n) ≃ (Fin n×(Fin i×Fin 3)):=
     { toFun := fun t => (t.2.2, (t.1, t.2.1)), invFun := fun s => (s.2.1, s.2.2, s.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   rw[<-zb e,z6]
   have a0:push (⇑e ∘ fun z:(Fin n×Fin m×Fin i×Fin 3)×(Fin 3×Fin 3)=>(z.1.2.2.1,z.2.2,z.1.1)) g=fun p:Fin n×(Fin i×Fin 3)=>w p.1*zt z4 (Pq p.1) p.2:=by
     ext ⟨q,⟨v,z⟩⟩;dsimp only[push,g,zt,Function.comp_def,e,Equiv.coe_fn_mk];rw[_b]
     have hL:∀t:Fin n×Fin m×Fin i×Fin 3,∑yz:Fin 3×Fin 3,(if (t.1,t.2.2.1,yz.2)=(q,v,z) then P t*xL t.2.2.2 yz else 0)=
         if (t.1,t.2.2.1)=(q,v) then P t*z4 t.2.2.2 z else 0:=fun t=>by
       by_cases ht:(t.1,t.2.2.1)=(q,v)
       . rw[_X ht,<-b1 t z]
         refine _a rfl fun yz _=>by
           by_cases hz:yz.2=z
           . rw[_X (by simp only[_t]at ht ⊢;exact⟨ht.1,ht.2,hz⟩),_X hz]
           . rw[_Y (fun h=>hz (by simp only[_t]at h;exact h.2.2)),_Y hz]
       . rw[_Y ht];exact _f fun yz _=>by
           rw[_Y (fun h=>ht (by simp only[_t]at h;exact _v h.1 h.2.1))]
     rw[_a rfl fun t _=>by convert hL t];rw[_b];simp_rw[_b]
     have j:∀q':Fin n,∑u:Fin m,∑v':Fin i,∑x:Fin 3,(if (q',v')=(q,v) then P (q',u,v',x)*z4 x z else 0)=
         if q'=q then ∑u:Fin m,∑x:Fin 3,P (q',u,v,x)*z4 x z else 0:=fun q'=>by
       by_cases hq':q'=q
       . subst hq';rw[_X rfl];refine _a rfl fun u _=>?_
         have a3:∀v':Fin i,∑x:Fin 3,(if (q',v')=(q',v) then P (q',u,v',x)*z4 x z else 0)=
             if v'=v then ∑x:Fin 3,P (q',u,v',x)*z4 x z else 0:=fun v'=>by
           by_cases hv'':v'=v
           . subst hv'';simp only[↓reduceIte]
           . rw[_Y hv''];exact _f fun _ _=>by rw[_Y (fun h=>hv'' (_u Prod.snd h))]
         simp_rw[a3];exact z8 v _
       . rw[_Y hq'];exact _f fun _ _=>_f fun _ _=>_f fun _ _=>by
           rw[_Y (fun h=>hq' (_u Prod.fst h))]
     rw[_a rfl fun q' _=>by convert j q'];rw[z8 q]
     simp_rw[d,_W,<-_j]
   rw[a0]
   exact wk a1
     (fun q (vz:Fin i×Fin 3)=>_d fun u _=>_d fun x _=>_p (r q (u,vz.1,x)) (_r (zD x vz.2)))
     (fun q hq=>by
       rw[_b]
       have h1:∀v:Fin i,∑z:Fin 3,∑u:Fin m,∑x:Fin 3,Pq q (u,v,x)*z4 x z=∑u:Fin m,∑x:Fin 3,Pq q (u,v,x):=fun v=>by
         rw[_k];refine _a rfl fun u _=>?_
         rw[_k];refine _a rfl fun x _=>by rw[<-_j,zI,_V]
       simp_rw[h1];rw[_k];have:=o q hq;rw[_b]at this;simp_rw[_b]at this;exact this)
theorem uf {B_upper:E} (d1:∀(b0 b1:ℕ) (f:Fin b0×Fin b1->Fin 3) (q':Fin b0×Fin b1×Fin 3->E),1<=b0->1<=b1->b0+b1<=4->zj q'-> (∀u v x,q' (u,v,x)=if x=f (u,v) then za q' (u,v) else 0)-> xH z3 z4 zh zf q'<=B_upper) (n kU kV:ℕ) (P:Fin n×Fin kU×Fin kV×Fin 3->E) (hP:zm P):zh*zc P xL+(1-zh)*zl P xL<=yY B_upper (push (fun t:Fin n×Fin kU×Fin kV×Fin 3=>t.2.2.2) P):=by
 classical
 have b5:∀(q:Fin kU×Fin kV×Fin 3->E),zj q->xH z3 z4 zh zf q<=B_upper:=by
   intro q hq
   obtain ⟨b0,b1,f,q',hkU',hkV',hsum',hq'_pmf,hdet',hle⟩:=w6 z3 z4 zB zC zD zI
       zh xF xc zf
   exact (hle kU kV q hq).trans (d1 b0 b1 f q' hkU' hkV' hsum' hq'_pmf hdet')
 let w:Fin n->E:=push (fun t:Fin n×Fin kU×Fin kV×Fin 3=>t.1) P;have j:zm w:=zg _ hP;let Pq:Fin n->Fin kU×Fin kV×Fin 3->E:=fun q uvx=>if w q=0 then 0 else P (q,uvx)/w q
 have b4:∀q:Fin n,w q=∑uvx:Fin kU×Fin kV×Fin 3,P (q,uvx):=fun q=>by
   dsimp only[w,push];rw[_b]
   have h1:∀q':Fin n,∑uvx:Fin kU×Fin kV×Fin 3,(if q'=q then P (q',uvx) else 0)=
       if q'=q then ∑uvx:Fin kU×Fin kV×Fin 3,P (q',uvx) else 0:=fun q'=>by
     by_cases h:q'=q
     . subst h;simp only[↓reduceIte]
     . rw[_Y h];exact _f fun _ _=>by rw[_Y h]
   rw[_a rfl fun q' _=>by convert h1 q'];exact z8 q _
 have i:∀q uvx,P (q,uvx)=w q*Pq q uvx:=fun q uvx=>by
   dsimp only[Pq];by_cases hq:w q=0
   . rw[_X hq,hq,B2]
     exact (_8 (fun uvx' _=>hP.1 (q,uvx'))).mp (by rw[<-b4 q,hq]) uvx (_S uvx)
   . rw[_Y hq];field_simp [hq]
 have r:∀q uvx,0<=Pq q uvx:=fun q uvx=>by
   dsimp only[Pq];split_ifs
   . exact le_rfl
   . exact _q (hP.1 _) (j.1 q)
 have m:∀q,w q≠0->∑uvx,Pq q uvx=1:=fun q hq=>by
   dsimp only[Pq];simp only[hq,↓reduceIte,<-_l,<-b4 q,D8 hq]
 let d:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)->E:=fun z=>P z.1*xL z.1.2.2.2 z.2
 have b2:∀t y,∑yz:Fin 3×Fin 3,(if yz.1=y then P t*xL t.2.2.2 yz else 0)=P t*z3 t.2.2.2 y:=fun t y=>by
   dsimp only[xL];rw[_b]
   have h1:∀y':Fin 3,∑z':Fin 3,(if y'=y then P t*(z3 t.2.2.2 y'*z4 t.2.2.2 z') else 0)=
       if y'=y then P t*z3 t.2.2.2 y' else 0:=fun y'=>by
     by_cases hy:y'=y
     . subst hy;simp only[↓reduceIte,<-_W,<-_j,zI,_V]
     . rw[_Y hy];exact _f fun _ _=>by rw[_Y hy]
   simp_rw[h1];exact z8 y (fun y'=>P t*z3 t.2.2.2 y')
 have b3:∀t z,∑yz:Fin 3×Fin 3,(if yz.2=z then P t*xL t.2.2.2 yz else 0)=P t*z4 t.2.2.2 z:=fun t z=>by
   dsimp only[xL];rw[_b,_k]
   have h1:∀z':Fin 3,∑y':Fin 3,(if z'=z then P t*(z3 t.2.2.2 y'*z4 t.2.2.2 z') else 0)=
       if z'=z then P t*z4 t.2.2.2 z' else 0:=fun z'=>by
     by_cases hz:z'=z
     . subst hz;simp only[↓reduceIte]
       calc ∑y':Fin 3,P t*(z3 t.2.2.2 y'*z4 t.2.2.2 z')
           =P t*z4 t.2.2.2 z'*∑y':Fin 3,z3 t.2.2.2 y':=by
               rw[_j];refine _a rfl fun _ _=>by ring
         _=P t*z4 t.2.2.2 z':=by rw[zC,_V]
     . rw[_Y hz];exact _f fun _ _=>by rw[_Y hz]
   simp_rw[h1];exact z8 z (fun z'=>P t*z4 t.2.2.2 z')
 have c0:=xG P xL vj;have c1:=vC P xL vj;dsimp only at c0 c1;let pX:Fin 3->E:=push (fun t:Fin n×Fin kU×Fin kV×Fin 3=>t.2.2.2) P
 have a0:∀(M:Fin 3->Fin 3->E) (c4:Fin 3×Fin 3->Fin 3),(∀t o,∑yz:Fin 3×Fin 3,(if c4 yz=o then P t*xL t.2.2.2 yz else 0)=P t*M t.2.2.2 o)->push (fun z:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)=>c4 z.2) d=fun o=>∑x:Fin 3,pX x*M x o:=fun M c4 hM=>by
   ext o;dsimp only[push,d,pX];rw[_b]
   rw[_a rfl fun t _=>by convert hM t o];simp_rw[_i];rw[_k]
   refine _a rfl fun t _=>?_
   have:∀x:Fin 3,(if t.2.2.2=x then P t else 0)*M x o=
       if x=t.2.2.2 then P t*M t.2.2.2 o else 0:=fun x=>by
     by_cases hx:x=t.2.2.2
     . subst hx;simp only[↓reduceIte]
     . rw[_Y (_2 hx),_Y hx,B2]
   rw[_a rfl fun x _=>by convert this x];exact (z8 t.2.2.2 (fun _=>P t*M t.2.2.2 o)).symm
 have hY:=a0 z3 Prod.fst b2;have hZ:=a0 z4 Prod.snd b3;have d2:N1.z7 (push (fun z=>(z.2.1,z.1.1)) d)=N1.z7 w+∑q:Fin n,w q*N1.z7 (zx z3 (Pq q)):=tr P w j.1 Pq i r m z3 zB zC d Prod.fst b2;have d3:N1.z7 (push (fun z=>(z.2.2,z.1.1)) d)=N1.z7 w+∑q:Fin n,w q*N1.z7 (zT z4 (Pq q)):=tr P w j.1 Pq i r m z4 zD zI d Prod.snd b3;obtain ⟨hQUV,hQUY,hQVZ⟩:=tp P w j.1 Pq i r m b2 b3
 have a2:N1.z7 (push (fun z:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)=>(z.1.2.1,z.2.1,z.1.1)) d)=N1.z7 (push (fun z:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)=>((z.1.1,z.1.2.1),z.2.1)) d):=by
   let e:(Fin kU×Fin 3×Fin n) ≃ ((Fin n×Fin kU)×Fin 3):=
     { toFun := fun t => ((t.2.2, t.1), t.2.1), invFun := fun s => (s.1.2, s.2, s.1.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   rw[<-zb e,z6];rfl
 have a3:N1.z7 (push (fun z:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)=>((z.1.1,z.1.2.2.1),z.2.2)) d)=N1.z7 (push (fun z:(Fin n×Fin kU×Fin kV×Fin 3)×(Fin 3×Fin 3)=>(z.1.2.2.1,z.2.2,z.1.1)) d):=by
   let e:((Fin n×Fin kV)×Fin 3) ≃ (Fin kV×Fin 3×Fin n):=
     { toFun := fun t => (t.1.2, t.2, t.1.1), invFun := fun s => ((s.2.2, s.1), s.2.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   rw[<-zb e,z6];rfl
 have c2:∑x:Fin 3,pX x*zf x=∑q:Fin n,w q*∑x:Fin 3,zO (Pq q) x*zf x:=by
   have b8:∀x:Fin 3,pX x=∑q:Fin n,w q*zO (Pq q) x:=fun x=>by
     dsimp only[pX,push,zO];rw[_b];refine _a rfl fun q _=>?_;rw[_b];simp_rw[_b,i];have h1:∀u:Fin kU,∑v:Fin kV,∑x':Fin 3,(if x'=x then w q*Pq q (u,v,x') else 0)=∑v:Fin kV,w q*Pq q (u,v,x):=fun u=>_a rfl fun v _=>z8 x (fun x'=>w q*Pq q (u,v,x'));simp_rw[h1,<-_j]
   simp_rw[b8,_i,_j];rw[_k]
   refine _a rfl fun _ _=>_a rfl fun _ _=>by ring
 have d0:∑q:Fin n,w q*xH z3 z4 zh zf (Pq q)<=B_upper:=by
   calc ∑q:Fin n,w q*xH z3 z4 zh zf (Pq q)
       <=∑q:Fin n,w q*B_upper:=_e fun q _=>by
         by_cases hq:w q=0
         . simp[hq]
         . exact _m (b5 (Pq q) ⟨r q,m q hq⟩) (j.1 q)
     _=B_upper:=by rw[<-_i,j.2,B1]
 have c3:zh*zc P xL+(1-zh)*zl P xL=zh*N1.z7 (fun y=>∑x:Fin 3,pX x*z3 x y)+(1-zh)*N1.z7 (fun z=>∑x:Fin 3,pX x*z4 x z)+(∑q:Fin n,w q*xH z3 z4 zh zf (Pq q)) -
     ∑x:Fin 3,pX x*zf x:=by
   rw[c0,c1,a2,a3,hY,hZ,d2,d3,hQUV,hQUY,hQVZ,c2];simp only[xH,rp,A7,A9,_g,_h]
   have a1:∀(c:E) (g:Fin n->E),∑q:Fin n,w q*(c*g q)=c*∑q:Fin n,w q*g q:=fun c g=>by
     rw[_j];refine _a rfl fun _ _=>by ring
   rw[a1 (1-zh),a1 zh];ring
 rw[c3];unfold yY;simp only[rp];linarith
theorem qx (y:∀(e g:ℕ) (f:Fin e×Fin g->Fin 3) (r:Fin e×Fin g×Fin 3->E),1<=e->1<=g->e+g<=4->zj r-> (∀u v x,r (u,v,x)=if x=f (u,v) then za r (u,v) else 0)-> xH z3 z4 zh zf r<=-10647120/10^7):¬ (type_of% @OMA.S_itp_broadcast_channel.main):=by
 intro hmain
 let B_upper:E:=-10647120/10^7;let o:(Fin 2×Fin 2) ≃ Fin 4:=D0;let Pseed:Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)->E:=fun t=>xf (o.symm t.1,t.2.1,t.2.2.1,t.2.2.2)
 have d:zm Pseed:=by let q:(Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)) ≃ ((Fin 2×Fin 2)×Fin 4×Fin 4×(Fin 3×Fin 3)):=_K o.symm (_O _);exact⟨fun _=>uF.1 _,(_c q _ _ fun _=>rfl).trans uF.2⟩
 have j:zc Pseed (zA xL)=zc xf xN:=ym o (_O _) (_O _) (_O _) (_O _) (_O _) xf xN;have m:zl Pseed (zA xL)=zl xf xN:=yL o (_O _) (_O _) (_O _) (_O _) (_O _) xf xN
 have h:∀i:Fin 3,push (fun t:Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)=>t.2.2.2.1) Pseed i+push (fun t:Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)=>t.2.2.2.2) Pseed i=2*zo i:=fun i=>by
   let q:(Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)) ≃ ((Fin 2×Fin 2)×Fin 4×Fin 4×(Fin 3×Fin 3)):=_K o.symm (_O _)
   have z:push (fun t:Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)=>t.2.2.2.1) Pseed i=zo i:=by rw[<-congrFun rn i];dsimp only[push,Pseed];exact _c q _ _ fun _=>rfl
   have h2:push (fun t:Fin 4×Fin 4×Fin 4×(Fin 3×Fin 3)=>t.2.2.2.2) Pseed i=zo i:=by rw[<-congrFun ro i];dsimp only[push,Pseed];exact _c q _ _ fun _=>rfl
   rw[z,h2];ring
 let n:E:=min (zc xf xN) (zl xf xN)
 exact wd
   (fun kX kY₁ kY₂ W hW=>(hmain kX kY₁ kY₂ W hW).symm.subset)
   xL vj zh (_r xF) (_r xc)
   (yY B_upper) (uf y)
   zo y9 ⟨fun i=>_r (wM i),vU⟩
   wM (fun i=>by fin_cases i <;> norm_num [zo,u3])
   (fun p hp=>te B_upper p hp)
   Pseed d h n (by rw[j];exact min_le_left _ _) (by rw[m];exact min_le_right _ _)
   (lt_min un vX) hmain
end
end N7
end
section
namespace N8
open N4 N5
def S9:ℤ:=1000000000
def uP:ℤ:=693147180
def uO:ℤ:=693147181
def ya (k:ℕ):ℤ:=(if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 3898638 else 11650615) else (if k < 3 then 19342960 else 26976585)) else (if k < 6 then (if k < 5 then 34552379 else 42071211) else (if k < 7 then 49533933 else 56941374))) else (if k < 12 then (if k < 10 then (if k < 9 then 64294348 else 71593651) else (if k < 11 then 78840059 else 86034335)) else (if k < 14 then (if k < 13 then 93177222 else 100269451) else (if k < 15 then 107311733 else 114304769)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 121249241 else 128145820) else (if k < 19 then 134995162 else 141797909)) else (if k < 22 then (if k < 21 then 148554692 else 155266126) else (if k < 23 then 161932818 else 168555359))) else (if k < 28 then (if k < 26 then (if k < 25 then 175134330 else 181670301) else (if k < 27 then 188163830 else 194615465)) else (if k < 30 then (if k < 29 then 201025744 else 207395192) else (if k < 31 then 213724327 else 220013656))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 226263676 else 232474876) else (if k < 35 then 238647735 else 244782724)) else (if k < 38 then (if k < 37 then 250880304 else 256940928) else (if k < 39 then 262965043 else 268953085))) else (if k < 44 then (if k < 42 then (if k < 41 then 274905483 else 280822660) else (if k < 43 then 286705030 else 292553000)) else (if k < 46 then (if k < 45 then 298366970 else 304147333) else (if k < 47 then 309894475 else 315608776)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 321290610 else 326940342) else (if k < 51 then 332558335 else 338144942)) else (if k < 54 then (if k < 53 then 343700511 else 349225387) else (if k < 55 then 354719907 else 360184401))) else (if k < 60 then (if k < 58 then (if k < 57 then 365619197 else 371024616) else (if k < 59 then 376400973 else 381748579)) else (if k < 62 then (if k < 61 then 387067740 else 392358758) else (if k < 63 then 397621928 else 402857542)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 408065887 else 413247246) else (if k < 67 then 418401897 else 423530113)) else (if k < 70 then (if k < 69 then 428632165 else 433708318) else (if k < 71 then 438758834 else 443783970))) else (if k < 76 then (if k < 74 then (if k < 73 then 448783980 else 453759115) else (if k < 75 then 458709620 else 463635738)) else (if k < 78 then (if k < 77 then 468537709 else 473415768) else (if k < 79 then 478270146 else 483101073)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 487908775 else 492693473) else (if k < 83 then 497455387 else 502194732)) else (if k < 86 then (if k < 85 then 506911722 else 511606566) else (if k < 87 then 516279472 else 520930643))) else (if k < 92 then (if k < 90 then (if k < 89 then 525560281 else 530168584) else (if k < 91 then 534755748 else 539321966)) else (if k < 94 then (if k < 93 then 543867428 else 548392323) else (if k < 95 then 552896835 else 557381148))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 561845441 else 566289893) else (if k < 99 then 570714679 else 575119972)) else (if k < 102 then (if k < 101 then 579505944 else 583872763) else (if k < 103 then 588220596 else 592549607))) else (if k < 108 then (if k < 106 then (if k < 105 then 596859959 else 601151811) else (if k < 107 then 605425321 else 609680647)) else (if k < 110 then (if k < 109 then 613917942 else 618137357) else (if k < 111 then 622339044 else 626523150)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 630689823 else 634839207) else (if k < 115 then 638971444 else 643086676)) else (if k < 118 then (if k < 117 then 647185042 else 651266681) else (if k < 119 then 655331727 else 659380316))) else (if k < 124 then (if k < 122 then (if k < 121 then 663412579 else 667428649) else (if k < 123 then 671428654 else 675412723)) else (if k < 126 then (if k < 125 then 679380982 else 683333557) else (if k < 127 then 687270570 else 691192143)))))))
def yl (k:ℕ):ℤ:=ya k+5
def uU (k:ℕ):Bool:=
 let m:=257+2*k
 if k < 64 then
   let b:=zG m 256;let a:=(xE m 256 64).2;decide (ya k*10<=b.1/\b.2<=yl k*10/\2*256<=3*a/\2*a<=3*256)
 else
   let b:=zG m 512;let a:=(xE m 512 64).2;decide (ya k*10<=b.1+yS/\b.2+yR<=yl k*10/\2*512<=3*a/\2*a<=3*512)
def ww:ℕ->ℕ->Bool
 | _,0=>true
 | a,n+1=>uU a && ww (a+1) n
lemma w5 {a n:ℕ} (h:ww a n=true):∀k,a<=k->k < a+n->uU k=true:=by
 induction n generalizing a with
 | zero=>intro k h1 h2;omega
 | succ n ih=>
   unfold ww at h;rw[Bool.and_eq_true]at h;intro k h1 h2
   by_cases hk:k=a
   . subst hk;exact h.1
   . exact ih h.2 k (by omega) (by omega)
lemma pW:ww 0 32=true:=by decide
lemma o0:ww 32 32=true:=by decide
lemma o3:ww 64 32=true:=by decide
lemma o4:ww 96 32=true:=by decide
lemma pC (k:Fin 128):uU k.val=true:=by
 by_cases h1:k.val < 32
 . exact w5 pW k.val (by omega) (by omega)
 . by_cases h2:k.val < 64
   . exact w5 o0 k.val (by omega) (by omega)
   . by_cases h3:k.val < 96
     . exact w5 o3 k.val (by omega) (by omega)
     . exact w5 o4 k.val (by omega) (by omega)
def vK (g e:ℕ):ℤ×ℕ×ℕ:=
 let i:=Nat.log2 g;let h:=Nat.log2 e
 if i<=h then
   let k:=h-i;let a:=g <<< k
   if a < e then (-(Int.ofNat (k+1)),a <<< 1,e)
   else (-(Int.ofNat k),a,e)
 else
   let k:=i-h;let d:=e <<< k
   if g < d then (Int.ofNat (k-1),g,e <<< (k-1))
   else (Int.ofNat k,g,d)
def zF (r n:ℕ):ℤ×ℤ:=
 let (sk,a,d):=vK r n;let i:=min 127 ((128*(a-d))/d);let h:=257+2*i;let v:ℤ:=(256*a:ℤ)-(h*d:ℤ);let y:ℤ:=(h*d:ℤ);let g:=zH (S9*v) y;let e:=zv (S9*v) y;let q:=g-zv (g*g) (2*S9)+zH (g*g*g) (3*S9*S9)-1;let o:=e-zH (e*e) (2*S9)+zv (e*e*e) (3*S9*S9)+1;let m:=ya i+q;let j:=yl i+o
 if 0<=sk then
   (m+sk*uP,j+sk*uO)
 else
   let u:=-sk
   (m-u*uO,j-u*uP)
def zQ (d e:ℕ):ℤ×ℤ:=
 if d=0 then (0,0)
 else
   let (lLo,lHi):=zF d e
   (zH (-(d:ℤ)*lHi) (e:ℤ),zv (-(d:ℤ)*lLo) (e:ℤ))
noncomputable section
lemma yX:(0:E) < (S9:E):=by norm_num [S9]
lemma tE:(uP:E)/(S9:E)<=log 2/\log 2<=(uO:E)/(S9:E):=by have d:=Real.log_two_gt_d9;have e:=Real.log_two_lt_d9;constructor <;> norm_num [uP,uO,S9] at*<;> linarith
lemma ph (k:Fin 128):(ya k.val:E)/(S9:E)<=log (((257+2*k.val:ℕ):E)/(256:E))/\log (((257+2*k.val:ℕ):E)/(256:E))<=(yl k.val:E)/(S9:E):=by
 have g:=pC k;unfold uU at g;dsimp only at g;split_ifs at g with hk
 . simp only[G7]at g;rcases g with ⟨hlo,hhi,h23,h32⟩
   have i:=wr (257+2*k.val) 256 (by omega) (by norm_num) h23 h32
   have n:(ya k.val:E)*10<=((zG (257+2*k.val) 256).1:E):=(by exact_mod_cast hlo);have m:((zG (257+2*k.val) 256).2:E)<=(yl k.val:E)*10:=(by exact_mod_cast hhi);have o:(zd:E)=10*(S9:E):=(by norm_num [zd,S9]);have h:=yX
   rw[o]at i;constructor
   . have:(ya k.val:E)/(S9:E)<=((zG (257+2*k.val) 256).1:E)/(10*(S9:E)):=by
       rw[div_le_div_iff₀ h (by positivity)];nlinarith
     exact this.trans i.1
   . have:((zG (257+2*k.val) 256).2:E)/(10*(S9:E))<=(yl k.val:E)/(S9:E):=by
       rw[div_le_div_iff₀ (by positivity) h];nlinarith
     exact i.2.trans this
 . simp only[G7]at g;rcases g with ⟨hlo,hhi,h23,h32⟩
   have i:=wr (257+2*k.val) 512 (by omega) (by norm_num) h23 h32
   have e:(yS:E)/(zd:E)<=log 2:=by
     have:=Real.log_two_gt_d9;norm_num [yS,zd]at *;linarith
   have d:log 2<=(yR:E)/(zd:E):=by
     have:=Real.log_two_lt_d9;norm_num [yR,zd]at *;linarith
   have j:log (((257+2*k.val:ℕ):E)/(256:E))=log (((257+2*k.val:ℕ):E)/(512:E))+log 2:=by
     rw[<-_y (by positivity) (by norm_num)]
     congr 1;ring
   rw[j]
   have n:(ya k.val:E)*10<=((zG (257+2*k.val) 512).1:E)+(yS:E):=by exact_mod_cast hlo
   have m:((zG (257+2*k.val) 512).2:E)+(yR:E)<=(yl k.val:E)*10:=by exact_mod_cast hhi
   have o:(zd:E)=10*(S9:E):=(by norm_num [zd,S9]);have h:=yX
   rw[o]at i e d;constructor
   . have:(ya k.val:E)/(S9:E)<=((zG (257+2*k.val) 512).1:E)/(10*(S9:E))+(yS:E)/(10*(S9:E)):=by
       rw[<-A0,div_le_div_iff₀ h (by positivity)];nlinarith
     linarith[i.1,e]
   . have:((zG (257+2*k.val) 512).2:E)/(10*(S9:E))+(yR:E)/(10*(S9:E))<=(yl k.val:E)/(S9:E):=by
       rw[<-A0,div_le_div_iff₀ (by positivity) h];nlinarith
     linarith[i.2,d]
lemma tQ {u:E} (r:|u|<=1/256):(u-u^2/2+u^3/3)-1/(S9:E)<=log (1+u)/\log (1+u)<=(u-u^2/2+u^3/3)+1/(S9:E):=by
 have d:∀t ∈ Set.Icc (-(1/256:E)) (1/256),C5 (fun x=>log (1+x)-(x-x^2/2+x^3/3))
       (-(t^3)/(1+t)) t:=by
   intro t ht;have m:1+t≠0:=by linarith[ht.1]
   have o:C5 (fun x=>log (1+x)) (1/(1+t)) t:=by
     have:=((C6 t).const_add 1).log m
     simpa [one_div] using this
   have q:C5 (fun x=>x-x^2/2+x^3/3) (1-t+t^2) t:=by
     have y:C5 (fun x:E=>x) 1 t:=C6 t
     have z:C5 (fun x:E=>x^2/2) t t:=by simpa using ((hasDerivAt_pow 2 t).div_const 2)
     have hc:C5 (fun x:E=>x^3/3) (t^2) t:=by simpa using ((hasDerivAt_pow 3 t).div_const 3)
     exact (y.sub z).add hc
   refine (o.sub q).congr_deriv ?_;field_simp;ring
 have e:∀t ∈ Set.Icc (-(1/256:E)) (1/256),
     |-(t^3)/(1+t)|<=(1/256:E)^3/(255/256:E):=by
   intro t ht;have m:(255/256:E)<=1+t:=by linarith[ht.1]
   have i:|t|<=1/256:=abs_le.mpr ht
   rw[abs_div,abs_neg,abs_pow,E2 (by linarith:0 < 1+t)]
   have n:|t|^3<=(1/256:E)^3:=pow_le_pow_left₀ (D4 t) i 3
   calc |t|^3/(1+t)<=(1/256:E)^3/(1+t):=
         _o n (by linarith)
     _<=(1/256:E)^3/(255/256:E):=div_le_div_of_nonneg_left (by positivity) (by norm_num) m
 have j:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=fun x=>log (1+x)-(x-x^2/2+x^3/3))
   (f':=fun t=>-(t^3)/(1+t))
   (s:=Set.Icc (-(1/256:E)) (1/256))
   (C:=(1/256:E)^3/(255/256:E))
   (fun t ht=>(d t ht).hasDerivWithinAt)
   (fun t ht=>by rw[Real.norm_eq_abs];exact e t ht)
   (convex_Icc _ _)
   (show (0:E) ∈ Set.Icc (-(1/256:E)) (1/256) by constructor <;> norm_num)
   (abs_le.mp r)
 have v:log (1+(0:E))-((0:E)-(0:E)^2/2+(0:E)^3/3)=0:=(by norm_num);rw[v,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs]at j
 have h:(1/256:E)^3/(255/256:E)*|u|<=1/(S9:E):=by
   have:(1/256:E)^3/(255/256:E)*|u|<=(1/256:E)^3/(255/256:E)*(1/256:E):=_m r (by positivity)
   linarith[show (1/256:E)^3/(255/256:E)*(1/256:E)<=1/(S9:E) by norm_num [S9]]
 have g:|log (1+u)-(u-u^2/2+u^3/3)|<=1/(S9:E):=j.trans h
 have:=abs_le.mp g
 constructor <;> linarith
lemma ts {a b:E} (e:a<=b):a-a^2/2+a^3/3<=b-b^2/2+b^3/3:=by
 have h:(b-b^2/2+b^3/3)-(a-a^2/2+a^3/3)=(b-a)*(1-(a+b)/2+(a^2+a*b+b^2)/3):=by ring
 have d:0<=1-(a+b)/2+(a^2+a*b+b^2)/3:=by nlinarith[E8 (a-1/2),E8 (b-1/2),E8 (a+b-1)]
 nlinarith
lemma tN {g e:ℕ} (y:0 < g) (r:0 < e):
   let (sk,a,d):=vK g e
   0 < d/\d<=a/\a < 2*d/\(g:E)/(e:E)=((a:E)/(d:E))*(2:E)^sk:=by
 dsimp only[vK]
 have h:∀n k:ℕ,((n <<< k:ℕ):E)=(n:E)*(2:E)^k:=by intro n k;rw[Nat.shiftLeft_eq];push_cast;rfl
 have m:∀n:ℕ,0 < n->2^Nat.log2 n<=n:=fun n hn=>(Nat.log2_self_le (Nat.ne_of_gt hn));have j:∀n:ℕ,n < 2^(Nat.log2 n+1):=fun n=>Nat.lt_log2_self;split_ifs with h1 h2 h3 <;> dsimp only
 . refine⟨r,?_,?_,?_⟩
   . have a0:2^(Nat.log2 e+1)<=(g <<< (Nat.log2 e-Nat.log2 g)) <<< 1:=by
       rw[Nat.shiftLeft_eq,Nat.shiftLeft_eq]
       have:=m g y
       have i:Nat.log2 e+1=Nat.log2 g+(Nat.log2 e-Nat.log2 g)+1:=(by omega);rw[i,E5,pow_add]
       calc 2^Nat.log2 g*2^(Nat.log2 e-Nat.log2 g)*2
           <=g*2^(Nat.log2 e-Nat.log2 g)*2:=by gcongr
         _=g*2^(Nat.log2 e-Nat.log2 g)*2^1:=by ring
     exact _r ((j e).trans_le a0)
   . rw[Nat.shiftLeft_eq];omega
   . rw[h,h,zpow_neg,Int.ofNat_eq_natCast,zpow_natCast,E5]
     have:(2:E)^(Nat.log2 e-Nat.log2 g)≠0:=by positivity
     field_simp;ring
 . refine⟨r,le_of_not_gt h2,?_,?_⟩
   . have q:=j g;have u:=m e r;rw[Nat.shiftLeft_eq];have i:Nat.log2 g+1+(Nat.log2 e-Nat.log2 g)=Nat.log2 e+1:=by omega
     calc g*2^(Nat.log2 e-Nat.log2 g)
         < 2^(Nat.log2 g+1)*2^(Nat.log2 e-Nat.log2 g):=by gcongr
       _=2^(Nat.log2 e+1):=by rw[<-pow_add,i]
       _=2*2^Nat.log2 e:=by rw[E5];ring
       _<=2*e:=by gcongr
   . rw[h,zpow_neg,Int.ofNat_eq_natCast,zpow_natCast]
     have:(2:E)^(Nat.log2 e-Nat.log2 g)≠0:=by positivity
     field_simp
 . have o:0 < e <<< (Nat.log2 g-Nat.log2 e-1):=by
     rw[Nat.shiftLeft_eq];positivity
   refine⟨o,?_,?_,?_⟩
   . have z:=j e;have v:=m g y;rw[Nat.shiftLeft_eq];have i:Nat.log2 e+1+(Nat.log2 g-Nat.log2 e-1)=Nat.log2 g:=by omega
     have a1:e*2^(Nat.log2 g-Nat.log2 e-1) < 2^Nat.log2 g:=by
       calc e*2^(Nat.log2 g-Nat.log2 e-1)
           < 2^(Nat.log2 e+1)*2^(Nat.log2 g-Nat.log2 e-1):=by gcongr
         _=2^Nat.log2 g:=by rw[<-pow_add,i]
     exact _r (a1.trans_le v)
   . rw[Nat.shiftLeft_eq]at h3 ⊢;have i:Nat.log2 g-Nat.log2 e=(Nat.log2 g-Nat.log2 e-1)+1:=by omega
     rw[i,E5]at h3;linarith
   . rw[h,Int.ofNat_eq_natCast,zpow_natCast]
     have:(2:E)^(Nat.log2 g-Nat.log2 e-1)≠0:=by positivity
     field_simp
 . have o:0 < e <<< (Nat.log2 g-Nat.log2 e):=by
     rw[Nat.shiftLeft_eq];positivity
   refine⟨o,le_of_not_gt h3,?_,?_⟩
   . have q:=j g;have u:=m e r;rw[Nat.shiftLeft_eq];have i:Nat.log2 e+(Nat.log2 g-Nat.log2 e)=Nat.log2 g:=by omega
     calc g < 2^(Nat.log2 g+1):=q
       _=2*2^Nat.log2 g:=by rw[E5];ring
       _=2*(2^Nat.log2 e*2^(Nat.log2 g-Nat.log2 e)):=by rw[<-pow_add,i]
       _<=2*(e*2^(Nat.log2 g-Nat.log2 e)):=by gcongr
   . rw[h,Int.ofNat_eq_natCast,zpow_natCast]
     have:(2:E)^(Nat.log2 g-Nat.log2 e)≠0:=by positivity
     field_simp
lemma w4 {a3 z:ℕ} (h8:0 < a3) (e3:0 < z):((zF a3 z).1:E)/(S9:E)<=log ((a3:E)/(z:E))/\log ((a3:E)/(z:E))<=((zF a3 z).2:E)/(S9:E):=by
 have i2:=tN h8 e3;unfold zF;rcases h:vK a3 z with ⟨sk,a,d⟩;rw[h]at i2;rcases i2 with ⟨hd_pos,hda,ha2d,heq⟩;dsimp only;set i:=min 127 (128*(a-d)/d)
 have c3:i < 128:=Nat.lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 have c2:i<=128*(a-d)/d:=min_le_right _ _
 have c1:128*(a-d)/d<=i:=by
   have hlt:128*(a-d) < 128*d:=Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
   have:128*(a-d)/d < 128:=Nat.div_lt_of_lt_mul (by linarith)
   exact le_min (by omega) (E4 _)
 have v:i=128*(a-d)/d:=B8 c2 c1;set j:=257+2*i;have d1:0 < j:=(by omega);have y:(0:ℤ) < (j*d:ℤ):=(by positivity);have e2:(0:E) < (d:E):=C3.mpr hd_pos
 have haR:(0:E) < (a:E):=C3.mpr (_P hd_pos hda);have h7:(0:E) < (j:E):=C3.mpr d1;set u:E:=((256*(a:E)-(j:E)*(d:E))/((j:E)*(d:E)))
 have b1:|u|<=1/256:=by
   have k2:i*d<=128*(a-d):=by rw[v];exact Nat.div_mul_le_self _ _
   have hdiv2:128*(a-d) < (i+1)*d:=by rw[v,A4 (128*(a-d)/d+1)];exact Nat.lt_mul_div_succ _ hd_pos
   have j0:2*i*d<=256*(a-d):=(by linarith);have k0:256*(a-d)<=(2*i+2)*d:=(by linarith);have c4:((a-d:ℕ):E)=(a:E)-(d:E):=Nat.cast_sub hda
   have h1R:(2*(i:E))*(d:E)<=256*((a:E)-(d:E)):=by rw[<-c4];exact_mod_cast j0
   have h2R:256*((a:E)-(d:E))<=(2*(i:E)+2)*(d:E):=by rw[<-c4];exact_mod_cast k0
   have r:(j:E)=257+2*(i:E):=(by push_cast [j];ring);have i1:-(d:E)<=256*(a:E)-(j:E)*(d:E):=(by rw[r];linarith);have h9:256*(a:E)-(j:E)*(d:E)<=(d:E):=(by rw[r];linarith);have hm_ge:(256:E)<=(j:E):=(by rw[r];linarith[_G (α:=E) i]);rw[abs_le]
   constructor
   . rw[C0 (_U h7 e2)];nlinarith
   . rw[B9 (_U h7 e2)];nlinarith
 have b2:=yX;set ua:ℤ:=(256*a:ℤ)-(j*d:ℤ);set ub:ℤ:=(j*d:ℤ);set g:=zH (S9*ua) ub;set e:=zv (S9*ua) ub
 have d0:(g:E)/(S9:E)<=u:=by
   have h1:=xu y (a:=S9*ua);have h2:=_o h1 (_r b2)
   have h3:((S9*ua:ℤ):E)/(ub:E)/(S9:E)=u:=by dsimp only[u,ua,ub];push_cast;field_simp
   rwa [h3]at h2
 have a2:u<=(e:E)/(S9:E):=by
   have h1:=xq y (a:=S9*ua);have h2:=_o h1 (_r b2)
   have h3:((S9*ua:ℤ):E)/(ub:E)/(S9:E)=u:=by dsimp only[u,ua,ub];push_cast;field_simp
   rwa [h3]at h2
 have o:log ((a:E)/(d:E))=log (((257+2*i:ℕ):E)/(256:E))+log (1+u):=by
   have j1:0 < 1+u:=by linarith[(abs_le.mp b1).1]
   rw[<-_y (by positivity) (_s j1)]
   congr 1;dsimp only[u,j];push_cast;field_simp;ring
 have e0:=ph ⟨i,c3⟩;have d9:=tQ b1;have b5:=ts d0;have b4:=ts a2;set a1:=g-zv (g*g) (2*S9)+zH (g*g*g) (3*S9*S9)-1;set a0:=e-zH (e*e) (2*S9)+zv (e*e*e) (3*S9*S9)+1
 have h4:(a1:E)/(S9:E)<=log (1+u):=by
   have h2:((g*g:ℤ):E)/((2*S9:ℤ):E)<=(zv (g*g) (2*S9):E):=xq (by norm_num [S9])
   have h3:(zH (g*g*g) (3*S9*S9):E)<=((g*g*g:ℤ):E)/((3*S9*S9:ℤ):E):=xu (by norm_num [S9])
   have j2:((g:E)/(S9:E))^2/2<=(zv (g*g) (2*S9):E)/(S9:E):=by
     have q:=_o h2 (_r b2)
     have b8:((g*g:ℤ):E)/((2*S9:ℤ):E)/(S9:E)=((g:E)/(S9:E))^2/2:=by push_cast;ring
     rwa [b8]at q
   have k1:(zH (g*g*g) (3*S9*S9):E)/(S9:E)<=((g:E)/(S9:E))^3/3:=by
     have q:=_o h3 (_r b2)
     have c0:((g*g*g:ℤ):E)/((3*S9*S9:ℤ):E)/(S9:E)=((g:E)/(S9:E))^3/3:=by push_cast;ring
     rwa [c0]at q
   have e1:(a1:E)/(S9:E)=(g:E)/(S9:E)-(zv (g*g) (2*S9):E)/(S9:E)+(zH (g*g*g) (3*S9*S9):E)/(S9:E)-1/(S9:E):=by dsimp only[a1];push_cast;ring
   rw[e1];linarith[b5,d9.1]
 have h0:log (1+u)<=(a0:E)/(S9:E):=by
   have h2:(zH (e*e) (2*S9):E)<=((e*e:ℤ):E)/((2*S9:ℤ):E):=xu (by norm_num [S9])
   have h3:((e*e*e:ℤ):E)/((3*S9*S9:ℤ):E)<=(zv (e*e*e) (3*S9*S9):E):=xq (by norm_num [S9])
   have j2:(zH (e*e) (2*S9):E)/(S9:E)<=((e:E)/(S9:E))^2/2:=by
     have q:=_o h2 (_r b2)
     have b8:((e*e:ℤ):E)/((2*S9:ℤ):E)/(S9:E)=((e:E)/(S9:E))^2/2:=by push_cast;ring
     rwa [b8]at q
   have k1:((e:E)/(S9:E))^3/3<=(zv (e*e*e) (3*S9*S9):E)/(S9:E):=by
     have q:=_o h3 (_r b2)
     have c0:((e*e*e:ℤ):E)/((3*S9*S9:ℤ):E)/(S9:E)=((e:E)/(S9:E))^3/3:=by push_cast;ring
     rwa [c0]at q
   have e1:(a0:E)/(S9:E)=(e:E)/(S9:E)-(zH (e*e) (2*S9):E)/(S9:E)+(zv (e*e*e) (3*S9*S9):E)/(S9:E)+1/(S9:E):=by dsimp only[a0];push_cast;ring
   rw[e1];linarith[b4,d9.2]
 have n:((ya i+a1:ℤ):E)/(S9:E)<=log ((a:E)/(d:E)):=by
   rw[o]
   have:((ya i+a1:ℤ):E)/(S9:E)=(ya i:E)/(S9:E)+(a1:E)/(S9:E):=by push_cast;ring
   rw[this];linarith[e0.1,h4]
 have m:log ((a:E)/(d:E))<=((yl i+a0:ℤ):E)/(S9:E):=by
   rw[o]
   have:((yl i+a0:ℤ):E)/(S9:E)=(yl i:E)/(S9:E)+(a0:E)/(S9:E):=by push_cast;ring
   rw[this];linarith[e0.2,h0]
 have b3:log ((a3:E)/(z:E))=log ((a:E)/(d:E))+(sk:E)*log 2:=by
   rw[heq,_y (by positivity) (by positivity),Real.log_zpow]
 rw[b3];have b0:=tE;generalize ya i+a1=d5 at n ⊢;generalize yl i+a0=d3 at m ⊢;split_ifs with hsk
 . have d7:(0:E)<=(sk:E):=(by exact_mod_cast hsk);constructor
   . have:((d5+sk*uP:ℤ):E)/(S9:E)=(d5:E)/(S9:E)+(sk:E)*((uP:E)/(S9:E)):=by
       push_cast;ring
     rw[this];exact add_le_add n (_m b0.1 d7)
   . have:((d3+sk*uO:ℤ):E)/(S9:E)=(d3:E)/(S9:E)+(sk:E)*((uO:E)/(S9:E)):=by
       push_cast;ring
     rw[this];exact add_le_add m (_m b0.2 d7)
 . have h5:(0:E)<=((-sk:ℤ):E):=by exact_mod_cast (show (0:ℤ)<=-sk by omega)
   have d2:(sk:E)=-((-sk:ℤ):E):=(by push_cast;ring);rw[d2]
   constructor
   . have:((d5 - -sk*uO:ℤ):E)/(S9:E)=(d5:E)/(S9:E)-((-sk:ℤ):E)*((uO:E)/(S9:E)):=by
       push_cast;ring
     rw[this]
     have:=_m b0.2 h5
     linarith[n]
   . have:((d3 - -sk*uP:ℤ):E)/(S9:E)=(d3:E)/(S9:E)-((-sk:ℤ):E)*((uP:E)/(S9:E)):=by
       push_cast;ring
     rw[this]
     have:=_m b0.1 h5
     linarith[m]
lemma xn (d e:ℕ) (g:0 < e):((zQ d e).1:E)/(S9:E)<=negMulLog ((d:E)/(e:E))/\negMulLog ((d:E)/(e:E))<=((zQ d e).2:E)/(S9:E):=by
 unfold zQ;split_ifs with h0
 . subst h0;simp[negMulLog]
 . have o:0 < d:=Nat.pos_of_ne_zero h0;have n:=w4 o g;have i:(0:ℤ) < (e:ℤ):=C4.mpr g;have m:=yX;have j:(0:E)<=(d:E):=_G d;have h:(0:E) < (e:E):=C3.mpr g;dsimp only;constructor
   . have q:=_o (xu i (a:=-(d:ℤ)*(zF d e).2)) (_r m);have r:((-(d:ℤ)*(zF d e).2:ℤ):E)/((e:ℤ):E)/(S9:E)=-((d:E)/(e:E))*(((zF d e).2:E)/(S9:E)):=(by push_cast;ring);rw[r]at q
     rw[negMulLog];nlinarith[_q j (_r h),n.2]
   . have q:=_o (xq i (a:=-(d:ℤ)*(zF d e).1)) (_r m);have r:((-(d:ℤ)*(zF d e).1:ℤ):E)/((e:ℤ):E)/(S9:E)=-((d:E)/(e:E))*(((zF d e).1:E)/(S9:E)):=(by push_cast;ring);rw[r]at q
     rw[negMulLog];nlinarith[_q j (_r h),n.1]
lemma qR {t:E} (g:0 < t):C5 negMulLog (-log t-1) t:=by
 have e:t≠0:=_s g;have h:C5 (fun x=>-x*log x) (-1*log t+-t*t⁻¹) t:=((C6 t).neg.mul (Real.hasDerivAt_log e))
 have d:(fun x=>-x*log x)=negMulLog:=by
   funext x;simp[negMulLog]
 rw[d]at h
 exact h.congr_deriv (by field_simp;ring)
lemma pk {c d t:E} (e:d≠0):C5 (fun x=>(x-c)^2/(2*d)) ((t-c)/d) t:=by
 have h:=(((C6 t).sub_const c).pow 2).div_const (2*d)
 exact h.congr_deriv (by dsimp only[id];field_simp;ring)
lemma qV {c d t:E} (e:d≠0):C5 (fun x=>(x-c)^3/(6*d)) ((t-c)^2/(2*d)) t:=by
 have h:=(((C6 t).sub_const c).pow 3).div_const (6*d)
 exact h.congr_deriv (by dsimp only[id];field_simp;ring)
lemma pe {c d t:E} (e:d≠0):C5 (fun x=>(c-x)^2/(2*d)) (-(c-t)/d) t:=by
 have h:=(((C6 t).const_sub c).pow 2).div_const (2*d)
 exact h.congr_deriv (by dsimp only[id];field_simp;ring)
lemma qQ {c d t:E} (e:d≠0):C5 (fun x=>(c-x)^3/(6*d)) (-((c-t)^2/(2*d))) t:=by
 have h:=(((C6 t).const_sub c).pow 3).div_const (6*d)
 exact h.congr_deriv (by dsimp only[id];field_simp;ring)
end
end N8
end
section
namespace N9
open N5 N8
def xW (k:ℕ):ℕ×ℕ:=cond (Nat.ble 64 k) (cond (Nat.ble 96 k) (cond (Nat.ble 112 k) (cond (Nat.ble 120 k) (cond (Nat.ble 124 k) (cond (Nat.ble 126 k) (cond (Nat.ble 127 k) ((689233266,3913899)) ((685303988,3929278))) (cond (Nat.ble 125 k) ((681359209,3944779)) ((677398808,3960401)))) (cond (Nat.ble 122 k) (cond (Nat.ble 123 k) ((673422660,3976148)) ((669430638,3992022))) (cond (Nat.ble 121 k) ((665422617,4008021)) ((661398467,4024150))))) (cond (Nat.ble 116 k) (cond (Nat.ble 118 k) (cond (Nat.ble 119 k) ((657358057,4040410)) ((653301257,4056800))) (cond (Nat.ble 117 k) ((649227931,4073326)) ((645137946,4089985)))) (cond (Nat.ble 114 k) (cond (Nat.ble 115 k) ((641031164,4106782)) ((636907447,4123717))) (cond (Nat.ble 113 k) ((632766654,4140793)) ((628608644,4158010)))))) (cond (Nat.ble 104 k) (cond (Nat.ble 108 k) (cond (Nat.ble 110 k) (cond (Nat.ble 111 k) ((624433273,4175371)) ((620240394,4192879))) (cond (Nat.ble 109 k) ((616029862,4210532)) ((611801526,4228336)))) (cond (Nat.ble 106 k) (cond (Nat.ble 107 k) ((607555235,4246291)) ((603290836,4264399))) (cond (Nat.ble 105 k) ((599008174,4282662)) ((594707092,4301082))))) (cond (Nat.ble 100 k) (cond (Nat.ble 102 k) (cond (Nat.ble 103 k) ((590387431,4319661)) ((586049030,4338401))) (cond (Nat.ble 101 k) ((581691724,4357306)) ((577315350,4376374)))) (cond (Nat.ble 98 k) (cond (Nat.ble 99 k) ((572919738,4395612)) ((568504720,4415018))) (cond (Nat.ble 97 k) ((564070123,4434597)) ((559615772,4454351))))))) (cond (Nat.ble 80 k) (cond (Nat.ble 88 k) (cond (Nat.ble 92 k) (cond (Nat.ble 94 k) (cond (Nat.ble 95 k) ((555141492,4474280)) ((550647102,4494390))) (cond (Nat.ble 93 k) ((546132422,4514680)) ((541597267,4535155)))) (cond (Nat.ble 90 k) (cond (Nat.ble 91 k) ((537041450,4555817)) ((532464783,4576667))) (cond (Nat.ble 89 k) ((527867074,4597709)) ((523248128,4618946))))) (cond (Nat.ble 84 k) (cond (Nat.ble 86 k) (cond (Nat.ble 87 k) ((518607749,4640379)) ((513945736,4662013))) (cond (Nat.ble 85 k) ((509261886,4683850)) ((504555995,4705891)))) (cond (Nat.ble 82 k) (cond (Nat.ble 83 k) ((499827854,4728141)) ((495077251,4750603))) (cond (Nat.ble 81 k) ((490303973,4773278)) ((485507800,4796173)))))) (cond (Nat.ble 72 k) (cond (Nat.ble 76 k) (cond (Nat.ble 78 k) (cond (Nat.ble 79 k) ((480688514,4819286)) ((475845889,4842625))) (cond (Nat.ble 77 k) ((470979700,4866189)) ((466089714,4889986)))) (cond (Nat.ble 74 k) (cond (Nat.ble 75 k) ((461175700,4914014)) ((456237418,4938282))) (cond (Nat.ble 73 k) ((451274629,4962789)) ((446287087,4987542))))) (cond (Nat.ble 68 k) (cond (Nat.ble 70 k) (cond (Nat.ble 71 k) ((441274545,5012542)) ((436236751,5037794))) (cond (Nat.ble 69 k) ((431173449,5063302)) ((426084380,5089069)))) (cond (Nat.ble 66 k) (cond (Nat.ble 67 k) ((420969279,5115101)) ((415827880,5141399))) (cond (Nat.ble 65 k) ((410659909,5167971)) ((405465093,5194816)))))))) (cond (Nat.ble 32 k) (cond (Nat.ble 48 k) (cond (Nat.ble 56 k) (cond (Nat.ble 60 k) (cond (Nat.ble 62 k) (cond (Nat.ble 63 k) ((400243149,5221944)) ((394993793,5249356))) (cond (Nat.ble 61 k) ((389716736,5277057)) ((384411683,5305053)))) (cond (Nat.ble 58 k) (cond (Nat.ble 59 k) ((379078337,5333346)) ((373716394,5361943))) (cond (Nat.ble 57 k) ((368325546,5390848)) ((362905478,5420068))))) (cond (Nat.ble 52 k) (cond (Nat.ble 54 k) (cond (Nat.ble 55 k) ((357455873,5449605)) ((351976408,5479465))) (cond (Nat.ble 53 k) ((346466752,5509656)) ((340926571,5540181)))) (cond (Nat.ble 50 k) (cond (Nat.ble 51 k) ((335355526,5571045)) ((329753271,5602255))) (cond (Nat.ble 49 k) ((324119453,5633818)) ((318453716,5665737)))))) (cond (Nat.ble 40 k) (cond (Nat.ble 44 k) (cond (Nat.ble 46 k) (cond (Nat.ble 47 k) ((312755695,5698021)) ((307025020,5730675))) (cond (Nat.ble 45 k) ((301261315,5763705)) ((295464197,5797118)))) (cond (Nat.ble 42 k) (cond (Nat.ble 43 k) ((289633277,5830920)) ((283768158,5865119))) (cond (Nat.ble 41 k) ((277868436,5899722)) ((271933700,5934736))))) (cond (Nat.ble 36 k) (cond (Nat.ble 38 k) (cond (Nat.ble 39 k) ((265963533,5970167)) ((259957509,6006024))) (cond (Nat.ble 37 k) ((253915194,6042315)) ((247836148,6079046)))) (cond (Nat.ble 34 k) (cond (Nat.ble 35 k) ((241719921,6116227)) ((235566056,6153865))) (cond (Nat.ble 33 k) ((229374086,6191970)) ((223143536,6230550))))))) (cond (Nat.ble 16 k) (cond (Nat.ble 24 k) (cond (Nat.ble 28 k) (cond (Nat.ble 30 k) (cond (Nat.ble 31 k) ((216873923,6269613)) ((210564754,6309169))) (cond (Nat.ble 29 k) ((204215526,6349228)) ((197825728,6389798)))) (cond (Nat.ble 26 k) (cond (Nat.ble 27 k) ((191394837,6430891)) ((184922323,6472514))) (cond (Nat.ble 25 k) ((178407642,6514681)) ((171850241,6557401))))) (cond (Nat.ble 20 k) (cond (Nat.ble 22 k) (cond (Nat.ble 23 k) ((165249557,6600684)) ((158605015,6644542))) (cond (Nat.ble 21 k) ((151916027,6688988)) ((145181994,6734033)))) (cond (Nat.ble 18 k) (cond (Nat.ble 19 k) ((138402307,6779687)) ((131576342,6825965))) (cond (Nat.ble 17 k) ((124703463,6872879)) ((117783020,6920443)))))) (cond (Nat.ble 8 k) (cond (Nat.ble 12 k) (cond (Nat.ble 14 k) (cond (Nat.ble 15 k) ((110814351,6968669)) ((103796778,7017573))) (cond (Nat.ble 13 k) ((96729611,7067167)) ((89612143,7117468)))) (cond (Nat.ble 10 k) (cond (Nat.ble 11 k) ((82443654,7168489)) ((75223406,7220248))) (cond (Nat.ble 9 k) ((67950646,7272760)) ((60624606,7326040))))) (cond (Nat.ble 4 k) (cond (Nat.ble 6 k) (cond (Nat.ble 7 k) ((53244499,7380107)) ((45809521,7434978))) (cond (Nat.ble 5 k) ((38318849,7490672)) ((30771643,7547206)))) (cond (Nat.ble 2 k) (cond (Nat.ble 3 k) ((23167044,7604599)) ((15504171,7662873))) (cond (Nat.ble 1 k) ((7782125,7722046)) ((0,7782125))))))))
def zn (k:ℕ):ℕ:=cond (Nat.ble 128 k) 693147165 (xW k).1
def yV (d:ℕ):ℕ->Bool
 | 0=>true
 | n+1=>
   let k:=d+n;let (lo9,hi9):=zF (128+k) 128;let v:=zn k;decide ((v:ℤ)<=lo9/\hi9<=((v+30:ℕ):ℤ)) && yV d n
lemma ps:yV 1 32=true:=by decide
lemma pt:yV 33 32=true:=by decide
lemma pv:yV 65 32=true:=by decide
lemma pz:yV 97 32=true:=by decide
lemma ot:∀k:Fin 128,zn k.1<=zn (k.1+1):=by decide
def xs (n:ℕ):ℕ:=
 if n≥340282366920938463463374607431768211456 then Nat.log2 n
 else
   let g:=if n≥18446744073709551616 then (n/18446744073709551616,64) else (n,0);let e:=if g.1≥4294967296 then (g.1/4294967296,g.2+32) else g;let d:=if e.1≥65536 then (e.1/65536,e.2+16) else e;let i:=if d.1≥256 then (d.1/256,d.2+8) else d;let h:=if i.1≥16 then (i.1/16,i.2+4) else i;let j:=if h.1≥4 then (h.1/4,h.2+2) else h
   if j.1≥2 then j.2+1 else j.2
def xD (n:ℕ):ℕ:=cond (Nat.ble 256 n)
   (cond (Nat.ble 65536 n) (xs n)
     (let m:=n/256
      8+cond (Nat.ble 16 m)
        (cond (Nat.ble 64 m) (cond (Nat.ble 128 m) 7 6) (cond (Nat.ble 32 m) 5 4))
        (cond (Nat.ble 4 m) (cond (Nat.ble 8 m) 3 2) (cond (Nat.ble 2 m) 1 0))))
   (cond (Nat.ble 16 n)
     (cond (Nat.ble 64 n) (cond (Nat.ble 128 n) 7 6) (cond (Nat.ble 32 n) 5 4))
     (cond (Nat.ble 4 n) (cond (Nat.ble 8 n) 3 2) (cond (Nat.ble 2 n) 1 0)))
def up (a b:ℕ):ℕ×ℕ:=
 if a=0\/b=0\/a≥b then (0,0)
 else
   let i:=xs (b/a);let h:=a*2^i;let (a',e):=if h≥b then (h,i) else (h*2,i+1);let g:=(a'-b)*128;let d:=g/b
   let (loT,hiT):=
     if d≥128 then (zn 128,zn 128+30)
     else
       let j:=g-d*b;let v0:=zn d;let v1:=zn (d+1);let l:=v0+(j*(v1-v0))/b
       (l,l+7662)
   (e*693147180-hiT,e*693147181-loT)
def tP (b e d:ℕ):ℕ:=cond (Nat.ble 128 d) 693147165
   (let p:=xW d;p.1+((e-d*b)*p.2)/b)
def tO (b e d:ℕ):ℕ:=cond (Nat.ble 128 d) 693147195
   (let p:=xW d;p.1+((e-d*b)*p.2)/b+7662)
def uS (b h e:ℕ):ℕ×ℕ:=
 let d:=(h-b)*128;let g:=d/b
 (e*693147180-tO b d g,e*693147181-tP b d g)
def zK (a b:ℕ):ℕ×ℕ:=cond (Nat.beq a 0) (0,0) <|
 cond (Nat.ble b a) (0,0) <|
   let e:=xD (b/a);let d:=a*2^e
   cond (Nat.ble b d) (uS b d e) (uS b (d*2) (e+1))
def rB (a b g e:ℕ):ℕ:=
 let d:=(g-b)*128
 (a*(e*693147180-tO b d (d/b)))/b
def y4 (a b:ℕ):ℕ:=cond (Nat.beq a 0) 0 <|
 cond (Nat.ble b a) 0 <|
   let e:=xD (b/a);let d:=a*2^e
   cond (Nat.ble b d) (rB a b d e) (rB a b (d*2) (e+1))
def rA (a b g e:ℕ):ℕ:=
 let d:=(g-b)*128
 (a*(e*693147181-tP b d (d/b))+b-1)/b
def vT (a b:ℕ):ℕ:=cond (Nat.beq a 0) 0 <|
 cond (Nat.ble b a) 0 <|
   let e:=xD (b/a);let d:=a*2^e
   cond (Nat.ble b d) (rA a b d e) (rA a b (d*2) (e+1))
def ye (a b:ℕ):ℤ:=
 if a=0\/b=0 then 0
 else if a≥b then
   let k:=xs (a/b);let g:=b*2^k;let e:=(a-g)*128;let d:=e/g
   let h:=
     if d≥128 then zn 128
     else
       let i:=e-d*g;let v0:=zn d;let v1:=zn (d+1)
       v0+(i*(v1-v0))/g
   (h:ℤ)+(k:ℤ)*693147180
 else
   -((zK a b).2:ℤ)
noncomputable section
lemma yB (m r d:ℕ) (j:0 < m) (g:m < 2^(2*d)):
   let p:=if m≥2^d then (m/2^d,r+d) else (m,r)
   0 < p.1/\p.1 < 2^d/\p.1*2^(p.2-r)<=m/\m < (p.1+1)*2^(p.2-r)/\r<=p.2:=by
 dsimp only;split_ifs with h
 . have e:0 < 2^d:=by positivity
   refine⟨Nat.div_pos h e,?_,?_,?_,by omega⟩
   . rw[Nat.div_lt_iff_lt_mul e,<-pow_add,<-two_mul];exact g
   . rw[Nat.add_sub_cancel_left];exact Nat.div_mul_le_self m (2^d)
   . dsimp only;rw[Nat.add_sub_cancel_left,A8,B1];have i:=Nat.div_add_mod m (2^d);have n:=_I m e;have o:2^d*(m/2^d)=(m/2^d)*2^d:=A4 _ _;omega
 . simp only[Nat.sub_self,pow_zero,_V]
   exact⟨j,by omega,E4 _,by omega,E4 _⟩
lemma wf {g d r1 r2 N:ℕ} (o:r1<=r2) (n:d*2^(r2-r1)<=g) (m:g < (d+1)*2^(r2-r1)) (i:g*2^r1<=N) (h:N < (g+1)*2^r1):d*2^r2<=N/\N < (d+1)*2^r2:=by
 have e:2^r2=2^(r2-r1)*2^r1:=(by rw[<-pow_add,Nat.sub_add_cancel o]);constructor
 . calc d*2^r2=(d*2^(r2-r1))*2^r1:=by rw[e,_W]
     _<=g*2^r1:=Nat.mul_le_mul_right _ n
     _<=N:=i
 . have j:g+1<=(d+1)*2^(r2-r1):=m
   calc N < (g+1)*2^r1:=h
     _<=((d+1)*2^(r2-r1))*2^r1:=Nat.mul_le_mul_right _ j
     _=(d+1)*2^r2:=by rw[e,_W]
lemma wg {n:ℕ} (hn:1<=n):2^xs n<=n/\n < 2^(xs n+1):=by
 by_cases hbig:n≥340282366920938463463374607431768211456
 . rw[xs,_X hbig]
   exact⟨Nat.log2_self_le (by omega),Nat.lt_log2_self⟩
 . rw[xs,_Y hbig];have a3:(2:ℕ)^(2*64)=340282366920938463463374607431768211456:=by decide
   have u:(2:ℕ)^64=18446744073709551616:=(by decide);have r:(2:ℕ)^32=4294967296:=(by decide);have q:(2:ℕ)^16=65536:=(by decide);have b1:(2:ℕ)^8=256:=(by decide);have b0:(2:ℕ)^4=16:=(by decide);have c0:(2:ℕ)^2=4:=by decide
   have o:=yB n 0 64 (by omega) (by rw[a3];omega)
   rw[u]at o;set d:=if n≥18446744073709551616 then (n/18446744073709551616,64) else (n,0)
   have i:=yB d.1 d.2 32 o.1 (by rw[show 2*32=64 by rfl,u];exact o.2.1)
   rw[r]at i;set m:=if d.1≥4294967296 then (d.1/4294967296,d.2+32) else d
   have h:=yB m.1 m.2 16 i.1 (by rw[show 2*16=32 by rfl,r];exact i.2.1)
   rw[q]at h;set j:=if m.1≥65536 then (m.1/65536,m.2+16) else m
   have h8:=yB j.1 j.2 8 h.1 (by rw[show 2*8=16 by rfl,q];exact h.2.1)
   rw[b1]at h8;set p8:=if j.1≥256 then (j.1/256,j.2+8) else j
   have z:=yB p8.1 p8.2 4 h8.1 (by rw[show 2*4=8 by rfl,b1];exact h8.2.1)
   rw[b0]at z;set p4:=if p8.1≥16 then (p8.1/16,p8.2+4) else p8
   have y:=yB p4.1 p4.2 2 z.1 (by rw[show 2*2=4 by rfl,b0];exact z.2.1)
   rw[c0]at y;set e:=if p4.1≥4 then (p4.1/4,p4.2+2) else p4
   have a2:d.1*2^d.2<=n/\n < (d.1+1)*2^d.2:=by simpa only [Nat.sub_zero] using ⟨o.2.2.1,o.2.2.2.1⟩
   have a1:=wf i.2.2.2.2 i.2.2.1 i.2.2.2.1 a2.1 a2.2;have a0:=wf h.2.2.2.2 h.2.2.1 h.2.2.2.1 a1.1 a1.2;have b8:=wf h8.2.2.2.2 h8.2.2.1 h8.2.2.2.1 a0.1 a0.2;have b4:=wf z.2.2.2.2 z.2.2.1 z.2.2.2.1 b8.1 b8.2;have b2:=wf y.2.2.2.2 y.2.2.1 y.2.2.2.1 b4.1 b4.2
   have g:e.1=1\/e.1=2\/e.1=3:=by
     have:=y.1;have:=y.2.1;omega
   have b3:2^(if e.1≥2 then e.2+1 else e.2)<=n/\n < 2^((if e.1≥2 then e.2+1 else e.2)+1):=by
     rcases g with h1' | h2' | h3'
     . rw[h1',_Y (by omega)];rw[h1']at b2;simpa [E5,A4] using b2
     . rw[h2',_X (by omega)]
       have b5:2^(e.2+1)=2*2^e.2:=(by rw[E5,A4]);have v:2^(e.2+1+1)=4*2^e.2:=(by rw[E5,E5];ring);rw[h2']at b2;omega
     . rw[h3',_X (by omega)]
       have b5:2^(e.2+1)=2*2^e.2:=(by rw[E5,A4]);have v:2^(e.2+1+1)=4*2^e.2:=(by rw[E5,E5];ring);rw[h3']at b2;omega
   exact b3
lemma yM (d n:ℕ) (h:yV d n=true):∀k,d<=k->k < d+n-> (zn k:E)/(S9:E)<=log (1+(k:E)/128)/\log (1+(k:E)/128)<=((zn k+30:ℕ):E)/(S9:E):=by
 induction n with
 | zero=>intro k h1 h2;omega
 | succ m ih=>
   unfold yV at h;dsimp only at h;rw[Bool.and_eq_true,G7]at h;intro k hk1 hk2
   by_cases hlast:k=d+m
   . subst hlast;have e:(0:ℕ) < 128+(d+m):=by omega
     have i:=w4 e (by norm_num:(0:ℕ) < 128)
     have g:((128+(d+m):ℕ):E)/((128:ℕ):E)=1+((d+m:ℕ):E)/128:=by push_cast;field_simp
     rw[g]at i
     have o:(zn (d+m):E)<=((zF (128+(d+m)) 128).1:E):=by exact_mod_cast h.1.1
     have j:((zF (128+(d+m)) 128).2:E)<=((zn (d+m)+30:ℕ):E):=by exact_mod_cast h.1.2
     constructor
     . exact (_o o (by norm_num [S9])).trans i.1
     . exact i.2.trans (_o j (by norm_num [S9]))
   . exact ih h.2 k hk1 (by omega)
lemma ul (k:ℕ) (d:k<=128):(zn k:E)/(S9:E)<=log (1+(k:E)/128)/\log (1+(k:E)/128)<=((zn k+30:ℕ):E)/(S9:E):=by
 by_cases h0:k=0
 . subst h0;norm_num [zn,xW,S9]
 . by_cases h1:k < 33
   . exact yM 1 32 ps k (by omega) h1
   . by_cases h2:k < 65
     . exact yM 33 32 pt k (by omega) h2
     . by_cases h3:k < 97
       . exact yM 65 32 pv k (by omega) h3
       . exact yM 97 32 pz k (by omega) (by omega)
lemma p5 {u v t:E} (j:0 < u) (m:0 < v) (d:0<=t) (q:t<=1):(1-t)*log u+t*log v<=log ((1-t)*u+t*v):=by
 have e:0 < (1-t)*u+t*v:=by
   by_cases ht:t=0
   . subst ht;linarith
   . have:0 < t:=_Q d (_2 ht)
     nlinarith
 have g:=_7 (_0 j e);have h:=_7 (_0 m e);rw[_z (_s j) (_s e)]at g;rw[_z (_s m) (_s e)]at h
 have n:=_m g (by linarith:0<=1-t)
 have o:=_m h d
 have i:(1-t)*(u/((1-t)*u+t*v)-1)+t*(v/((1-t)*u+t*v)-1)=0:=by field_simp [_s e];ring
 linarith
lemma q7 {u v t:E} (hu:1<=u) (c0:u<=v) (b1:0<=t) (b2:t<=1):log ((1-t)*u+t*v)<=(1-t)*log u+t*log v+(v-u)^2/8:=by
 let m:E->E:=fun s=>log ((1-s)*u+s*v)-((1-s)*log u+s*log v)-(1/2)*s*(1-s)*(v-u)^2
 have i:∀s ∈ Set.Icc (0:E) 1,1<=(1-s)*u+s*v:=fun s hs=>by
   nlinarith[hs.1,hs.2]
 have o:m 0=0:=(by simp[m]);have q:m 1=0:=(by simp[m]);let a1:E->E:=fun s=>(v-u)/((1-s)*u+s*v)-(log v-log u)-(1/2)*(1-2*s)*(v-u)^2
 have d:∀s ∈ Set.Icc (0:E) 1,C5 m (a1 s) s:=fun s hs=>by
   have hp:(1-s)*u+s*v≠0:=by linarith[i s hs]
   have h:C5 (fun x=>(1-x)*u+x*v) (v-u) s:=by
     have h1:=((D1 s (1:E)).sub (C6 s)).mul_const u;have h2:=(C6 s).mul_const v
     exact (h1.add h2).congr_deriv (by ring)
   have a3:=h.log hp
   have h2:C5 (fun x=>(1-x)*log u+x*log v) (log v-log u) s:=by
     have ha:=((D1 s (1:E)).sub (C6 s)).mul_const (log u);have hb:=(C6 s).mul_const (log v)
     exact (ha.add hb).congr_deriv (by ring)
   have h3:C5 (fun x=>(1/2)*x*(1-x)*(v-u)^2) ((1/2)*(1-2*s)*(v-u)^2) s:=by
     have hq:C5 (fun x=>x*(1-x)) (1-2*s) s:=((C6 s).mul ((D1 s (1:E)).sub (C6 s))).congr_deriv
         (by simp only[Pi.sub_apply,id_eq];ring)
     have hm:=(hq.const_mul (1/2)).mul_const ((v-u)^2)
     have b3:(fun x=>(1/2)*(x*(1-x))*(v-u)^2)=(fun x=>(1/2)*x*(1-x)*(v-u)^2):=by
       funext x;ring
     rw[b3]at hm;exact hm
   exact (a3.sub h2).sub h3
 have j:MonotoneOn a1 (Set.Icc 0 1):=by
   apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
   . refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) (by fun_prop)
     refine continuousOn_const.div (by fun_prop) (fun s hs=>by linarith[i s hs])
   . intro s hs;have g:s ∈ Set.Icc (0:E) 1:=D3 hs;have hp:(1-s)*u+s*v≠0:=by linarith[i s g]
     have h:C5 (fun x=>(1-x)*u+x*v) (v-u) s:=(((D1 s (1:E)).sub (C6 s)).mul_const u |>.add ((C6 s).mul_const v)).congr_deriv (by ring)
     have y:=(D1 s (v-u)).div h hp
     have z:C5 (fun x=>(1/2)*(1-2*x)*(v-u)^2) (-(v-u)^2) s:=by
       have:C5 (fun x=>1-2*x) (-2) s:=((D1 s (1:E)).sub ((C6 s).const_mul 2)).congr_deriv (by ring)
       exact ((this.const_mul (1/2)).mul_const ((v-u)^2)).congr_deriv (by ring)
     exact ((y.sub (D1 s _)).sub z).differentiableAt.differentiableWithinAt
   . intro s hs;have g:s ∈ Set.Icc (0:E) 1:=D3 hs;have hp:1<=(1-s)*u+s*v:=i s g;have b0:(1-s)*u+s*v≠0:=by linarith
     have h:C5 (fun x=>(1-x)*u+x*v) (v-u) s:=(((D1 s (1:E)).sub (C6 s)).mul_const u |>.add ((C6 s).mul_const v)).congr_deriv (by ring)
     have y:=((D1 s (v-u)).div h b0).congr_deriv (by ring:(0*((1-s)*u+s*v)-(v-u)*(v-u))/((1-s)*u+s*v)^2=-(v-u)^2/((1-s)*u+s*v)^2)
     have z:C5 (fun x=>(1/2)*(1-2*x)*(v-u)^2) (-(v-u)^2) s:=by
       have:C5 (fun x=>1-2*x) (-2) s:=((D1 s (1:E)).sub ((C6 s).const_mul 2)).congr_deriv (by ring)
       exact ((this.const_mul (1/2)).mul_const ((v-u)^2)).congr_deriv (by ring)
     have a0:C5 a1 (-(v-u)^2/((1-s)*u+s*v)^2-0 - -(v-u)^2) s:=(y.sub (D1 s _)).sub z;rw[a0.deriv];have b5:1<=((1-s)*u+s*v)^2:=by nlinarith
     have b4:(v-u)^2/((1-s)*u+s*v)^2<=(v-u)^2:=by
       rw[B9 (by positivity)];nlinarith[E8 (v-u)]
     linarith[show -(v-u)^2/((1-s)*u+s*v)^2=-((v-u)^2/((1-s)*u+s*v)^2) by ring]
 have e:ContinuousOn m (Set.Icc 0 1):=fun s hs=>(d s hs).continuousAt.continuousWithinAt
 rcases exists_hasDerivAt_eq_zero (zero_lt_one) e (by rw[o,q])
     (fun s hs=>d s (Set.Ioo_subset_Icc_self hs)) with ⟨c,hc_mem,hφ'c⟩
 have n:m t<=0:=by
   by_cases htc:t<=c
   . have r:AntitoneOn m (Set.Icc 0 c):=by
       apply antitoneOn_of_deriv_nonpos (convex_Icc 0 c)
       . exact e.mono (Set.Icc_subset_Icc_right (_r hc_mem.2))
       . intro s hs;exact (d s ⟨(D3 hs).1,(D3 hs).2.trans (_r hc_mem.2)⟩).differentiableAt.differentiableWithinAt
       . intro s hs;have g:s ∈ Set.Icc (0:E) 1:=⟨(D3 hs).1,(D3 hs).2.trans (_r hc_mem.2)⟩;rw[(d s g).deriv,<-hφ'c];exact j g (Set.Ioo_subset_Icc_self hc_mem) (D3 hs).2
     have:=r ⟨E4 0,_r hc_mem.1⟩ ⟨b1,htc⟩ b1
     linarith[o]
   . push Not at htc
     have a2:MonotoneOn m (Set.Icc c 1):=by
       apply monotoneOn_of_deriv_nonneg (convex_Icc c 1)
       . exact e.mono (Set.Icc_subset_Icc_left (_r hc_mem.1))
       . intro s hs;exact (d s ⟨(_r hc_mem.1).trans (D3 hs).1,(D3 hs).2⟩).differentiableAt.differentiableWithinAt
       . intro s hs;have g:s ∈ Set.Icc (0:E) 1:=⟨(_r hc_mem.1).trans (D3 hs).1,(D3 hs).2⟩;rw[(d s g).deriv,<-hφ'c];exact j (Set.Ioo_subset_Icc_self hc_mem) g (D3 hs).1
     have:=a2 ⟨_r htc,b2⟩ ⟨_r hc_mem.2,E4 1⟩ b2
     linarith[q]
 have b8:t*(1-t)<=1/4:=(by nlinarith[E8 (t-1/2)]);dsimp only[m]at n
 nlinarith[E8 (v-u)]
lemma uD {j e:ℕ} (hb:0 < e) (c2:e<=j) (d5:j<=2*e):
   let h:=(j-e)*128;let g:=h/e
   let (d0,c1):=
     if g≥128 then (zn 128,zn 128+30)
     else
       let d:=h-g*e;let v0:=zn g;let v1:=zn (g+1);let l:=v0+(d*(v1-v0))/e
       (l,l+7662)
   (d0:E)/(S9:E)<=log ((j:E)/(e:E))/\log ((j:E)/(e:E))<=(c1:E)/(S9:E):=by
 dsimp only;have r:(0:E) < (e:E):=C3.mpr hb;split_ifs with hge
 . have a0:j=2*e:=by
     have h1:128*e<=(j-e)*128:=by
       have:=Nat.div_mul_le_self ((j-e)*128) e
       nlinarith
     omega
   have b5:((j:E)/(e:E))=1+(128:E)/128:=by rw[a0];push_cast;field_simp;ring
   rw[b5];exact ul 128 (E4 128)
 . push Not at hge
   set h:=(j-e)*128;set g:=h/e;set d:=h-g*e;set v0:=zn g;set v1:=zn (g+1);have c0:g*e<=h:=Nat.div_mul_le_self h e
   have o:d < e:=by have d3:=Nat.div_add_mod h e;have d2:=_I h hb;have hc:e*(h/e)=g*e:=A4 _ _;dsimp only[d];omega
   have n:h=g*e+d:=(by dsimp only[d];omega);have i:v0<=v1:=ot ⟨g,hge⟩
   set t:E:=(d:E)/(e:E);have z:0<=t:=(by positivity);have b8:t<=1:=(by rw[div_le_one r];exact_mod_cast _r o);set u:E:=1+(g:E)/128
   set v:E:=1+((g+1:ℕ):E)/128
   have b1:(j:E)/(e:E)=(1-t)*u+t*v:=by
     have h1:(h:E)=(g:E)*(e:E)+(d:E):=by exact_mod_cast n
     have h2:(h:E)=((j:E)-(e:E))*128:=by dsimp only[h];rw[_x,Nat.cast_sub c2];norm_num
     dsimp only[t,u,v];push_cast;field_simp [_s r];linarith
   have c3:1<=u:=by dsimp [u];linarith[show (0:E)<=(g:E)/128 by positivity]
   have c4:u<=v:=by dsimp [u,v];push_cast;linarith
   have b3:=ul g (by omega)
   have b4:=ul (g+1) (by omega)
   have b0:(((d*(v1-v0))/e:ℕ):E)<=t*((v1:E)-(v0:E)):=by
     have h1:((d*(v1-v0))/e)*e<=d*(v1-v0):=Nat.div_mul_le_self _ _
     have h2:(((d*(v1-v0))/e:ℕ):E)*(e:E)<=(d:E)*((v1:E)-(v0:E)):=by have q:((v1-v0:ℕ):E)=(v1:E)-(v0:E):=Nat.cast_sub i;rw[<-q];exact_mod_cast h1
     dsimp only[t];rw[A3,C0 r];exact h2
   have a3:t*((v1:E)-(v0:E))-1<=(((d*(v1-v0))/e:ℕ):E):=by
     have h1:d*(v1-v0) < ((d*(v1-v0))/e+1)*e:=by
       have:=Nat.div_add_mod (d*(v1-v0)) e
       have:=_I (d*(v1-v0)) hb
       nlinarith
     have h2:(d:E)*((v1:E)-(v0:E)) < ((((d*(v1-v0))/e:ℕ):E)+1)*(e:E):=by have q:((v1-v0:ℕ):E)=(v1:E)-(v0:E):=Nat.cast_sub i;rw[<-q];exact_mod_cast h1
     dsimp only[t];rw[sub_le_iff_le_add,A3,B9 r];linarith
   rw[b1];have b2:(0:E) < (S9:E):=by norm_num [S9]
   constructor
   . have a1:=p5 (by linarith:0 < u) (by linarith:0 < v) z b8
     have y:((v0+(d*(v1-v0))/e:ℕ):E)/(S9:E)<=(1-t)*((v0:E)/(S9:E))+t*((v1:E)/(S9:E)):=by
       push_cast
       have:(1-t)*((v0:E)/(S9:E))+t*((v1:E)/(S9:E))=((1-t)*(v0:E)+t*(v1:E))/(S9:E):=by ring
       rw[this,div_le_div_iff_of_pos_right b2];linarith
     have m:(1-t)*((v0:E)/(S9:E))+t*((v1:E)/(S9:E))<=(1-t)*log u+t*log v:=add_le_add (_m b3.1 (by linarith)) (_m b4.1 z)
     exact y.trans (m.trans a1)
   . have d7:=q7 c3 c4 z b8
     have d9:(v-u)^2/8<=7630/(S9:E):=by
       have a2:v-u=1/128:=(by dsimp [u,v];push_cast;ring);rw[a2];norm_num [S9]
     have m:(1-t)*log u+t*log v<=(1-t)*(((v0+30:ℕ):E)/(S9:E))+t*(((v1+30:ℕ):E)/(S9:E)):=add_le_add (_m b3.2 (by linarith)) (_m b4.2 z)
     have d1:(1-t)*(((v0+30:ℕ):E)/(S9:E))+t*(((v1+30:ℕ):E)/(S9:E))+7630/(S9:E)<=((v0+(d*(v1-v0))/e+7662:ℕ):E)/(S9:E):=by
       push_cast
       have:(1-t)*(((v0:E)+30)/(S9:E))+t*(((v1:E)+30)/(S9:E))+7630/(S9:E)=((1-t)*((v0:E)+30)+t*((v1:E)+30)+7630)/(S9:E):=by ring
       rw[this,div_le_div_iff_of_pos_right b2];linarith
     linarith
lemma tn {a b:ℕ} (h:b < a):Nat.ble a b=false:=Bool.eq_false_iff.mpr fun h'=>by have:=Nat.ble_eq.mp h';omega
lemma rR {a b:ℕ} (h:a≠b):Nat.beq a b=false:=Bool.eq_false_iff.mpr fun h'=>h (Nat.beq_eq.mp h')
lemma p6:∀n:Fin 64,xD n.1=xs n.1:=by decide
lemma p7:∀n:Fin 64,xD (n.1+64)=xs (n.1+64):=by decide
lemma p9:∀n:Fin 64,xD (n.1+128)=xs (n.1+128):=by decide
lemma pa:∀n:Fin 64,xD (n.1+192)=xs (n.1+192):=by decide
lemma t4 (n:ℕ) (d:n < 256):xD n=xs n:=by
 by_cases h1:n < 64
 . exact p6 ⟨n,h1⟩
 . by_cases h2:n < 128
   . simpa [Nat.sub_add_cancel (show 64<=n by omega)] using p7 ⟨n-64,by omega⟩
   . by_cases h3:n < 192
     . simpa [Nat.sub_add_cancel (show 128<=n by omega)] using p9 ⟨n-128,by omega⟩
     . simpa [Nat.sub_add_cancel (show 192<=n by omega)] using pa ⟨n-192,by omega⟩
lemma tg (n:ℕ):xD n=xs n:=by
 by_cases h1:n < 256
 . exact t4 n h1
 . by_cases h2:n < 65536
   . have hm:n/256 < 256:=(by omega);have i:1<=n/256:=(by omega);have d:=wg i
     have j:=wg (show 1<=n by omega)
     have g:xD (n/256)=xs (n/256):=t4 (n/256) hm
     have h:xD n=8+xD (n/256):=by
       unfold xD
       have m:Nat.ble 256 n=true:=Nat.ble_eq.mpr (by omega)
       have o:Nat.ble 65536 n=false:=tn (by omega)
       have u:Nat.ble 256 (n/256)=false:=tn (by omega)
       simp only[m,o,u,cond_true,cond_false]
     rw[h,g];set k:=xs (n/256);set r:=xs n
     have z:2^(8+k)<=n:=by
       rw[pow_add];have e:(2:ℕ)^8=256:=by decide
       rw[e];have:=Nat.mul_div_le n 256;have:=_3 256 d.1;omega
     have y:n < 2^(8+k+1):=by
       rw[show 8+k+1=8+(k+1) by omega,pow_add]
       have e:(2:ℕ)^8=256:=by decide
       rw[e];have v:=Nat.div_add_mod n 256;have a0:=_I n (by omega:0 < 256)
       have:=_3 256 (show n/256+1<=2^(k+1) by omega);omega
     by_contra hne
     rcases lt_or_gt_of_ne hne with hlt | hgt
     . have q:2^(8+k+1)<=2^r:=Nat.pow_le_pow_right (by omega) (by omega)
       omega
     . have q:2^(r+1)<=2^(8+k):=Nat.pow_le_pow_right (by omega) (by omega)
       omega
   . unfold xD
     have m:Nat.ble 256 n=true:=Nat.ble_eq.mpr (by omega)
     have o:Nat.ble 65536 n=true:=Nat.ble_eq.mpr (by omega)
     simp only[m,o,cond_true]
lemma qD:∀k:Fin 64,(xW k.1).1=zn k.1/\(xW k.1).2=zn (k.1+1)-zn k.1:=by decide
lemma qE:∀k:Fin 64,(xW (k.1+64)).1=zn (k.1+64)/\(xW (k.1+64)).2=zn (k.1+65)-zn (k.1+64):=by decide
lemma vl (k:ℕ) (d:k < 128):(xW k).1=zn k/\(xW k).2=zn (k+1)-zn k:=by
 by_cases h1:k < 64
 . exact qD ⟨k,h1⟩
 . have h:=qE ⟨k-64,by omega⟩
   rwa [Nat.sub_add_cancel (by omega:64<=k),show k-64+65=k+1 by omega]at h
lemma qe:zn 128=693147165:=rfl
lemma pg (b e d:ℕ):tP b e d=if d≥128 then zn 128 else zn d+((e-d*b)*(zn (d+1)-zn d))/b:=by
 unfold tP
 by_cases hi:128<=d
 . simp only[Nat.ble_eq.mpr hi,cond_true,hi,↓reduceIte,qe]
 . have g:=vl d (by omega)
   simp only[tn (by omega:d < 128),cond_false,hi,↓reduceIte,g.1,g.2]
lemma pf (b e d:ℕ):tO b e d=if d≥128 then zn 128+30 else zn d+((e-d*b)*(zn (d+1)-zn d))/b+7662:=by
 unfold tO
 by_cases hi:128<=d
 . simp only[Nat.ble_eq.mpr hi,cond_true,hi,↓reduceIte,qe]
 . have g:=vl d (by omega)
   simp only[tn (by omega:d < 128),cond_false,hi,↓reduceIte,g.1,g.2]
lemma tV (b h e:ℕ):uS b h e=(let g:=(h-b)*128;let d:=g/b
      let (loT,hiT):=if d≥128 then (zn 128,zn 128+30)
        else let l:=zn d+((g-d*b)*(zn (d+1)-zn d))/b;(l,l+7662)
      (e*693147180-hiT,e*693147181-loT)):=by
 unfold uS;dsimp only;rw[pf,pg];split_ifs <;> rfl
lemma rx (a b:ℕ):zK a b=up a b:=by
 unfold zK up
 by_cases ha:a=0
 . subst ha;simp only[Nat.beq_refl,cond_true,true_or,↓reduceIte]
 by_cases hba:b<=a
 . simp only[rR ha,Nat.ble_eq.mpr hba,cond_false,cond_true,ha,hba,or_true,↓reduceIte]
 . have d:b≠0:=by omega
   simp only[rR ha,tn (by omega:a < b),cond_false,ha,d,ge_iff_le,hba,or_self,↓reduceIte,tg]
   set g:=xs (b/a);set e:=a*2^g
   by_cases hge:b<=e
   . simp only[Nat.ble_eq.mpr hge,cond_true,hge,↓reduceIte,tV]
   . simp only[tn (by omega:e < b),cond_false,hge,↓reduceIte,tV]
lemma q9 (a b:ℕ):y4 a b=if a=0\/b=0\/a≥b then 0 else (a*(zK a b).1)/b:=by
 unfold y4 zK
 by_cases ha:a=0
 . subst ha;simp only[Nat.beq_refl,cond_true,true_or,↓reduceIte]
 by_cases hba:b<=a
 . simp only[rR ha,Nat.ble_eq.mpr hba,cond_false,cond_true,ha,hba,or_true,↓reduceIte]
 . have d:b≠0:=by omega
   simp only[rR ha,tn (by omega:a < b),cond_false,ha,d,ge_iff_le,hba,or_self,↓reduceIte]
   cases Nat.ble b (a*2^xD (b/a)) <;> rfl
lemma q8 (a b:ℕ):vT a b=if a=0\/b=0\/a≥b then 0 else (a*(zK a b).2+b-1)/b:=by
 unfold vT zK
 by_cases ha:a=0
 . subst ha;simp only[Nat.beq_refl,cond_true,true_or,↓reduceIte]
 by_cases hba:b<=a
 . simp only[rR ha,Nat.ble_eq.mpr hba,cond_false,cond_true,ha,hba,or_true,↓reduceIte]
 . have d:b≠0:=by omega
   simp only[rR ha,tn (by omega:a < b),cond_false,ha,d,ge_iff_le,hba,or_self,↓reduceIte]
   cases Nat.ble b (a*2^xD (b/a)) <;> rfl
lemma wm {a b:ℕ} (ha:0 < a) (y:a<=b):((zK a b).1:E)/(S9:E)<=-log ((a:E)/(b:E))/\-log ((a:E)/(b:E))<=((zK a b).2:E)/(S9:E):=by
 rw[rx];unfold up
 by_cases heq:a=b
 . subst heq;simp[Nat.ne_of_gt ha]
 . have a2:a < b:=_Q y heq;have hb:0 < b:=B7 ha a2;simp only[Nat.ne_of_gt ha,Nat.ne_of_gt hb,ge_iff_le,not_le.mpr a2,or_self,↓reduceIte];have i:1<=b/a:=Nat.div_pos y ha;have a1:=wg i;set k0:=xs (b/a);set v:=a*2^k0;have a3:v<=b:=(_3 a a1.1).trans (Nat.mul_div_le b a)
   have b4:b < 2*v:=by
     have z:b < (b/a+1)*a:=by
       have:=Nat.div_add_mod b a;have:=_I b ha;nlinarith
     have h2:b/a+1<=2^(k0+1):=a1.2
     calc b < (b/a+1)*a:=z
       _<=2^(k0+1)*a:=Nat.mul_le_mul_right a h2
       _=2*v:=by dsimp [v];rw[E5];ring
   set e:=if v≥b then (v,k0) else (v*2,k0+1)
   have o:e.1=a*2^e.2:=by
     dsimp only[e];split_ifs
     . rfl
     . dsimp [v];rw[E5];ring
   have u:b<=e.1:=(by dsimp only[e];split_ifs with h <;> omega);have q:e.1<=2*b:=(by dsimp only[e];split_ifs with h <;> omega);have d:=uD hb u q
   dsimp only at d
   set r:=if (e.1-b)*128/b≥128 then (zn 128,zn 128+30)
     else let b5:=(e.1-b)*128-(e.1-b)*128/b*b
          let l:=zn ((e.1-b)*128/b)+b5*(zn ((e.1-b)*128/b+1)-zn ((e.1-b)*128/b))/b
          (l,l+7662)
   have n:-log ((a:E)/(b:E))=(e.2:E)*log 2-log ((e.1:E)/(b:E)):=by
     have b2:(0:E) < (a:E):=C3.mpr ha;have b3:(0:E) < (b:E):=C3.mpr hb;have b0:(0:E) < (2:E)^e.2:=by positivity
     have z:(e.1:E)/(b:E)=((a:E)/(b:E))*(2:E)^e.2:=by rw[o];push_cast;ring
     rw[z,_y (_s (_0 b2 b3)) (_s b0),log_pow];ring
   have m:=tE;have b1:(0:E) < (S9:E):=by norm_num [S9]
   have g:0<=-log ((a:E)/(b:E)):=by
     rw[neg_nonneg]
     exact log_nonpos (by positivity) (by rw[div_le_one (C3.mpr hb)];exact_mod_cast y)
   rw[n]at g ⊢;constructor
   . by_cases hsub:e.2*693147180<=r.2
     . rw[Nat.sub_eq_zero_of_le hsub,Nat.cast_zero,zero_div];exact g
     . push Not at hsub
       rw[Nat.cast_sub (_r hsub),_x,A1]
       have z:((e.2:E)*693147180)/(S9:E)<=(e.2:E)*log 2:=by rw[A2];exact _m m.1 (_G _)
       linarith[d.2]
   . have j:r.1<=e.2*693147181:=by
       have z:(r.1:E)/(S9:E)<=(e.2:E)*log 2:=by linarith[d.1]
       have h2:(e.2:E)*log 2<=((e.2:E)*693147181)/(S9:E):=by rw[A2];exact _m m.2 (_G _)
       have h3:(r.1:E)<=(e.2:E)*693147181:=(div_le_div_iff_of_pos_right b1).mp (z.trans h2);exact_mod_cast h3
     rw[Nat.cast_sub j,_x,A1]
     have h2:(e.2:E)*log 2<=((e.2:E)*693147181)/(S9:E):=by rw[A2];exact _m m.2 (_G _)
     linarith[d.1]
lemma qG {a b:ℕ} (g:0 < b) (d:a<=b):(y4 a b:E)/(S9:E)<=negMulLog ((a:E)/(b:E)):=by
 rw[q9]
 by_cases ha0:a=0
 . subst ha0;simp[negMulLog]
 by_cases heq:a=b
 . subst heq;simp[negMulLog,D8 (_s (C3 (α:=E).mpr g))]
 have n:0 < a:=Nat.pos_of_ne_zero ha0;have j:a < b:=_Q d heq;simp only[ha0,Nat.ne_of_gt g,ge_iff_le,not_le.mpr j,or_self,↓reduceIte];have m:=(wm n d).1;have h:(0:E) < (b:E):=C3.mpr g;have e:(0:E) < (S9:E):=by norm_num [S9]
 have i:((a*(zK a b).1/b:ℕ):E)<=(a:E)*((zK a b).1:E)/(b:E):=by rw[C0 h];exact_mod_cast Nat.div_mul_le_self (a*(zK a b).1) b
 calc ((a*(zK a b).1/b:ℕ):E)/(S9:E)
     <=((a:E)*((zK a b).1:E)/(b:E))/(S9:E):=_o i (_r e)
   _=((a:E)/(b:E))*(((zK a b).1:E)/(S9:E)):=by ring
   _<=((a:E)/(b:E))*(-log ((a:E)/(b:E))):=_m m (by positivity)
   _=negMulLog ((a:E)/(b:E)):=by simp[negMulLog]
lemma qF {a b:ℕ} (g:0 < b) (d:a<=b):negMulLog ((a:E)/(b:E))<=(vT a b:E)/(S9:E):=by
 rw[q8]
 by_cases ha0:a=0
 . subst ha0;simp[negMulLog]
 by_cases heq:a=b
 . subst heq;simp[negMulLog,D8 (_s (C3 (α:=E).mpr g))]
 have o:0 < a:=Nat.pos_of_ne_zero ha0;have m:a < b:=_Q d heq;simp only[ha0,Nat.ne_of_gt g,ge_iff_le,not_le.mpr m,or_self,↓reduceIte];have n:=(wm o d).2;have i:(0:E) < (b:E):=C3.mpr g;have h:(0:E) < (S9:E):=by norm_num [S9]
 have j:(a:E)*((zK a b).2:E)/(b:E)<=(((a*(zK a b).2+b-1)/b:ℕ):E):=by
   rw[B9 i]
   have e:a*(zK a b).2<=((a*(zK a b).2+b-1)/b)*b:=by set X:=a*(zK a b).2;have q:=Nat.div_add_mod (X+b-1) b;have r:=_I (X+b-1) g;have u:b*((X+b-1)/b)=((X+b-1)/b)*b:=A4 _ _;omega
   exact_mod_cast e
 calc negMulLog ((a:E)/(b:E))
     =((a:E)/(b:E))*(-log ((a:E)/(b:E))):=by simp[negMulLog]
   _<=((a:E)/(b:E))*(((zK a b).2:E)/(S9:E)):=_m n (by positivity)
   _=((a:E)*((zK a b).2:E)/(b:E))/(S9:E):=by ring
   _<=(((a*(zK a b).2+b-1)/b:ℕ):E)/(S9:E):=_o j (_r h)
lemma yZ {a b:ℕ} (ha:0 < a) (q:0 < b):(ye a b:E)/(S9:E)<=log ((a:E)/(b:E)):=by
 unfold ye;simp only[Nat.ne_of_gt ha,Nat.ne_of_gt q,or_self,↓reduceIte]
 by_cases hge:a≥b
 . rw[_X hge];have g:1<=a/b:=Nat.div_pos hge q;have u:=wg g;set k:=xs (a/b);set d:=b*2^k
   have e:0 < d:=_U q (by positivity)
   have j:d<=a:=(_3 b u.1).trans (Nat.mul_div_le a b)
   have n:a<=2*d:=by
     have z:a < (a/b+1)*b:=by
       have:=Nat.div_add_mod a b;have:=_I a q;nlinarith
     have h2:a/b+1<=2^(k+1):=u.2
     have h3:a < 2*d:=by
       calc a < (a/b+1)*b:=z
         _<=2^(k+1)*b:=Nat.mul_le_mul_right b h2
         _=2*d:=by dsimp [d];rw[E5];ring
     exact _r h3
   set m:ℕ:=if (a-d)*128/d≥128 then zn 128
       else zn ((a-d)*128/d)+(((a-d)*128-(a-d)*128/d*d) *(zn ((a-d)*128/d+1)-zn ((a-d)*128/d)))/d
   have v:(m:E)/(S9:E)<=log ((a:E)/(d:E)):=by
     have h:=(uD e j n).1
     have a1:(if (a-d)*128/d≥128 then (zn 128,zn 128+30)
         else (zn ((a-d)*128/d)+(((a-d)*128-(a-d)*128/d*d) *(zn ((a-d)*128/d+1)-zn ((a-d)*128/d)))/d,zn ((a-d)*128/d)+(((a-d)*128-(a-d)*128/d*d) *(zn ((a-d)*128/d+1)-zn ((a-d)*128/d)))/d+7662)).1=m:=by
       dsimp only[m];split_ifs <;> rfl
     exact a1 ▸ h
   have i:log ((a:E)/(b:E))=log ((a:E)/(d:E))+(k:E)*log 2:=by
     have a0:(0:E) < (a:E):=C3.mpr ha;have r:(0:E) < (d:E):=C3.mpr e;have o:(0:E) < (2:E)^k:=by positivity
     have z:(a:E)/(b:E)=((a:E)/(d:E))*(2:E)^k:=by dsimp [d];push_cast;field_simp [_s (C3.mpr q),_s o]
     rw[z,_y (_s (_0 a0 r)) (_s o),log_pow]
   have y:=tE;rw[i]
   have z:(k:E)*693147180/(S9:E)<=(k:E)*log 2:=by rw[A2];exact _m y.1 (_G _)
   change (((m:ℤ)+(k:ℤ)*693147180:ℤ):E)/(S9:E)<=log ((a:E)/(d:E))+(k:E)*log 2;push_cast;rw[A0];linarith
 . rw[_Y hge];have a2:a < b:=by omega
   have a3:=(wm ha (_r a2)).2;push_cast;rw[neg_div];linarith
end
end N9
end
section
namespace Na
open N4 N5 N8
def z9:ℕ:=1000000000000
def xM:ℕ:=546388044486
def zs:ℤ:=-1064712000
def zW:Fin 3->Fin 3->ℕ
 | 0,0=>385361043864 | 0,1=>358548005177 | 0,2=>256090950959
 | 1,0=>790302113033 | 1,1=>91025394735 | 1,2=>118672492232
 | 2,0=>113168779849 | 2,1=>520687239901 | 2,2=>366143980250
def zX:Fin 3->Fin 3->ℕ
 | 0,0=>390396602690 | 0,1=>207292393713 | 0,2=>402311003597
 | 1,0=>293627666338 | 1,1=>40944965497 | 1,2=>665427368165
 | 2,0=>396880111705 | 2,1=>507497881167 | 2,2=>95622007128
def aN:Fin 3->ℤ
 | 0=>0
 | 1=>-393210549796
 | 2=>-149290191142
def uw (x:Fin 3):ℤ:=(zQ (zW x 0) z9).1+(zQ (zW x 1) z9).1+(zQ (zW x 2) z9).1
def ux (x:Fin 3):ℤ:=(zQ (zX x 0) z9).1+(zQ (zX x 1) z9).1+(zQ (zX x 2) z9).1
inductive wj
 | leaf:wj
 | split:Fin 3->wj->wj->wj
def uV:Fin 3->Fin 3×Fin 3
 | 0=>(0,1)
 | 1=>(0,2)
 | 2=>(1,2)
def qq (V:Fin 3->Fin 3->ℕ) (D:ℕ) (e:Bool):Bool:=
 let c:Fin 3->ℕ:=fun x=>V 0 x+V 1 x+V 2 x;let Tpos:=if e then zX else zW;let Tneg:=if e then zW else zX;let o:ℤ:=if e then (xM:ℤ) else ((z9-xM:ℕ):ℤ);let Hrow:=if e then ux else uw;let g:=3*D*z9;let r:=-(zF (c 0*Tpos 0 0+c 1*Tpos 1 0+c 2*Tpos 2 0) g).1;let u:=-(zF (c 0*Tpos 0 1+c 1*Tpos 1 1+c 2*Tpos 2 1) g).1;let y:=-(zF (c 0*Tpos 0 2+c 1*Tpos 1 2+c 2*Tpos 2 2) g).1
 let d (j:Fin 3):Bool:=
   let v:=V j;let a2:ℤ:=(v 0*Tpos 0 0+v 1*Tpos 1 0+v 2*Tpos 2 0:ℕ);let a3:ℤ:=(v 0*Tpos 0 1+v 1*Tpos 1 1+v 2*Tpos 2 1:ℕ);let b0:ℤ:=(v 0*Tpos 0 2+v 1*Tpos 1 2+v 2*Tpos 2 2:ℕ);let i:=zv (o*(a2*r+a3*u+b0*y)) ((D*z9*z9:ℕ):ℤ);let z:=v 0*Tneg 0 0+v 1*Tneg 1 0+v 2*Tneg 2 0;let a0:=v 0*Tneg 0 1+v 1*Tneg 1 1+v 2*Tneg 2 1;let a1:=v 0*Tneg 0 2+v 1*Tneg 1 2+v 2*Tneg 2 2;let n:=(zQ z (D*z9)).1+(zQ a0 (D*z9)).1+(zQ a1 (D*z9)).1;let h:=zH (o*n) (z9:ℤ);let m:=zH ((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2) (D:ℤ);let q:=zv (((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9) ((D*z9:ℕ):ℤ);decide (i-h-m+q<=zs)
 d 0 && d 1 && d 2
def yF (d:Bool):wj->(Fin 3->Fin 3->ℕ)->ℕ->Bool
 | .leaf,V,D=>qq V D d
 | .split e t1 t2,V,D=>
   let (bi,bj):=uV e;let g:Fin 3->ℕ:=fun k=>V bi k+V bj k;let T1:Fin 3->Fin 3->ℕ:=fun idx k=>if idx=bj then g k else 2*V idx k;let T2:Fin 3->Fin 3->ℕ:=fun idx k=>if idx=bi then g k else 2*V idx k
   yF d t1 T1 (2*D) && yF d t2 T2 (2*D)
def vg:Fin 3->Fin 3->ℕ:=fun i j=>if i=j then 1 else 0
def o9:wj:=let L:=wj.leaf;let S:=wj.split;(S 0 (S 1 (S 0 (S 1 (S 0 (S 1 L (S 2 L (S 1 L (S 2 L L)))) (S 2 L (S 1 L (S 2 L (S 1 L (S 2 L L)))))) (S 2 (S 0 (S 0 (S 1 L L) L) L) (S 1 (S 0 (S 1 (S 0 (S 1 L (S 2 L L)) (S 2 L (S 1 L (S 2 L L)))) (S 2 (S 0 L L) (S 1 (S 0 L (S 2 L L)) (S 2 L L)))) (S 2 L (S 1 L (S 2 L (S 1 L L))))) (S 2 (S 0 (S 0 L L) L) L)))) (S 2 L (S 1 L (S 2 L (S 1 L (S 2 L L)))))) (S 2 (S 0 (S 0 (S 1 L L) L) L) (S 1 L L))) (S 2 (S 0 L (S 2 L L)) (S 1 L (S 2 L L))))
def oa:wj:=let L:=wj.leaf;let S:=wj.split;(S 0 (S 1 (S 0 (S 1 (S 0 L (S 2 (S 0 L (S 2 L L)) L)) (S 2 (S 0 L (S 2 (S 0 L (S 2 L L)) L)) L)) (S 2 (S 0 (S 1 (S 0 (S 1 (S 0 L (S 2 L L)) (S 2 (S 0 L (S 2 (S 0 L L) L)) L)) (S 2 (S 0 (S 1 (S 0 L L) (S 2 (S 0 L L) L)) (S 2 L (S 1 L L))) (S 1 (S 0 (S 1 L L) L) L))) (S 2 (S 0 L (S 2 (S 0 L (S 2 L L)) L)) L)) (S 2 L (S 1 (S 0 (S 1 L L) L) L))) (S 1 (S 0 (S 1 (S 0 (S 1 L L) L) L) L) L))) (S 2 (S 0 L (S 2 (S 0 L (S 2 L L)) L)) L)) (S 2 (S 0 L (S 2 L L)) (S 1 (S 0 (S 1 (S 0 (S 1 L L) L) L) L) (S 2 L L))))
lemma oy:yF true o9 vg 1=true:=by decide
lemma oz:yF false oa vg 1=true:=by decide
noncomputable section
lemma yt (x y:Fin 3):z3 x y=(zW x y:E)/(z9:E):=by fin_cases x <;> fin_cases y <;> norm_num [z3,zW,u3,z9]
lemma yu (x z:Fin 3):z4 x z=(zX x z:E)/(z9:E):=by fin_cases x <;> fin_cases z <;> norm_num [z4,zX,u3,z9]
lemma yO (x:Fin 3):zf x=(aN x:E)/(z9:E):=by fin_cases x <;> norm_num [zf,aN,u3,z9]
lemma tl:zh=(xM:E)/(z9:E):=by norm_num [zh,xM,u3,z9]
lemma wb:1-zh=((z9-xM:ℕ):E)/(z9:E):=by norm_num [zh,xM,u3,z9]
def oA (p:Fin 3->E):E:=zh*z7 (fun z=>∑x:Fin 3,p x*z4 x z) -
 zh*z7 (fun y=>∑x:Fin 3,p x*z3 x y) -
 (∑x:Fin 3,p x*z7 (z4 x))+∑x:Fin 3,p x*zf x
def oB (p:Fin 3->E):E:=(1-zh)*z7 (fun y=>∑x:Fin 3,p x*z3 x y) -
 (1-zh)*z7 (fun z=>∑x:Fin 3,p x*z4 x z) -
 (∑x:Fin 3,p x*z7 (z3 x))+∑x:Fin 3,p x*zf x
lemma rX {m:ℕ} (v:Fin 3->Fin m->E) (d:Fin 3->E) (e:∀j,0<=d j) (g:∑j:Fin 3,d j=1) (o:∀j i,0<=v j i):∑j:Fin 3,d j*z7 (v j)<=z7 (fun i=>∑j:Fin 3,d j*v j i):=by
 simp only[z7,_j];rw[_k];refine _e fun i _=>?_;have n:=Real.concaveOn_negMulLog.2
 have h:=Real.concaveOn_negMulLog.le_map_sum (t:=Finset.univ) (w:=d) (p:=fun j=>v j i)
   (fun j _=>e j) g (fun j _=>o j i)
 simpa [smul_eq_mul] using h
lemma qs {V:Fin 3->Fin 3->ℕ} {D:ℕ} {i:Bool} (hD:0 < D) (h5:∀j:Fin 3,∑x:Fin 3,V j x=D) (h9:qq V D i=true) (z:Fin 3->E) (d3:∀j,0<=z j) (d5:∑j:Fin 3,z j=1):
   let p:Fin 3->E:=fun x=>∑j:Fin 3,z j*((V j x:E)/(D:E))
   (if i then oA p else oB p)<=-10647120/10^7:=by
 intro p;have h7:(0:E) < (D:E):=C3.mpr hD;have j2:=yX;have d7:∀x,0<=p x:=fun x=>_d fun j _=>_p (d3 j) (_q (_G _) (_r h7))
 have hp_sum:∑x:Fin 3,p x=1:=by
   simp only[p];rw[_k]
   have:∀j:Fin 3,∑x:Fin 3,z j*((V j x:E)/(D:E))=z j:=fun j=>by
     rw[<-_j,<-_l];have hs:(∑x:Fin 3,(V j x:E))=(D:E):=by exact_mod_cast h5 j
     rw[hs,D8 (_s h7),_V]
   simp_rw[this,d5]
 let c:Fin 3->ℕ:=fun x=>V 0 x+V 1 x+V 2 x;let cR:Fin 3->E:=fun x=>(c x:E)/((3*D:ℕ):E)
 have hc_sum:∑x:Fin 3,c x=3*D:=by simp only[c,_A];have h0:=h5 0;have h1:=h5 1;have h2:=h5 2;simp only[_A]at h0 h1 h2;omega
 have d1:∑x:Fin 3,cR x=1:=by
   simp only[cR,<-_l]
   have:(∑x:Fin 3,(c x:E))=((3*D:ℕ):E):=by exact_mod_cast hc_sum
   rw[this,D8 (by positivity)]
 have hB9:(zs:E)/(S9:E)=-10647120/10^7:=by norm_num [zs,S9]
 have j0:∀x:Fin 3,(uw x:E)/(S9:E)<=z7 (z3 x):=fun x=>by
   simp only[uw,z7,_A,yt];push_cast;rw[A0,A0]
   have b0:=(xn (zW x 0) z9 (by norm_num [z9])).1
   have b1:=(xn (zW x 1) z9 (by norm_num [z9])).1
   have b2:=(xn (zW x 2) z9 (by norm_num [z9])).1
   linarith
 have j1:∀x:Fin 3,(ux x:E)/(S9:E)<=z7 (z4 x):=fun x=>by
   simp only[ux,z7,_A,yu];push_cast;rw[A0,A0]
   have b0:=(xn (zX x 0) z9 (by norm_num [z9])).1
   have b1:=(xn (zX x 1) z9 (by norm_num [z9])).1
   have b2:=(xn (zX x 2) z9 (by norm_num [z9])).1
   linarith
 unfold qq at h9;dsimp only at h9;rw[Bool.and_eq_true,Bool.and_eq_true]at h9
 have c1:∀j:Fin 3,
     let Tpos:=if i then zX else zW;let Tneg:=if i then zW else zX;let g:ℤ:=if i then (xM:ℤ) else ((z9-xM:ℕ):ℤ);let Hrow:=if i then ux else uw;let d:=3*D*z9;let b4:=-(zF (c 0*Tpos 0 0+c 1*Tpos 1 0+c 2*Tpos 2 0) d).1;let b5:=-(zF (c 0*Tpos 0 1+c 1*Tpos 1 1+c 2*Tpos 2 1) d).1;let b8:=-(zF (c 0*Tpos 0 2+c 1*Tpos 1 2+c 2*Tpos 2 2) d).1;let v:=V j;let o:ℤ:=(v 0*Tpos 0 0+v 1*Tpos 1 0+v 2*Tpos 2 0:ℕ);let q:ℤ:=(v 0*Tpos 0 1+v 1*Tpos 1 1+v 2*Tpos 2 1:ℕ);let r:ℤ:=(v 0*Tpos 0 2+v 1*Tpos 1 2+v 2*Tpos 2 2:ℕ);let a3:=zv (g*(o*b4+q*b5+r*b8)) ((D*z9*z9:ℕ):ℤ);let c2:=v 0*Tneg 0 0+v 1*Tneg 1 0+v 2*Tneg 2 0;let c3:=v 0*Tneg 0 1+v 1*Tneg 1 1+v 2*Tneg 2 1;let c4:=v 0*Tneg 0 2+v 1*Tneg 1 2+v 2*Tneg 2 2;let e:=(zQ c2 (D*z9)).1+(zQ c3 (D*z9)).1+(zQ c4 (D*z9)).1;let a2:=zH (g*e) (z9:ℤ);let b3:=zH ((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2) (D:ℤ);let e3:=zv (((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9) ((D*z9:ℕ):ℤ)
     a3-a2-b3+e3<=zs:=by
   intro j;fin_cases j
   . exact G7.mp h9.1.1
   . exact G7.mp h9.1.2
   . exact G7.mp h9.2
 have k1:∀(Tpos Tneg:Fin 3->Fin 3->E) (TposN TnegN:Fin 3->Fin 3->ℕ)
     (w:E) (g:ℤ) (Hrow:Fin 3->ℤ)
     (c0:∀x y,Tpos x y=(TposN x y:E)/(z9:E))
     (h3:∀x y,Tneg x y=(TnegN x y:E)/(z9:E))
     (m:∀x y,0 < Tpos x y) (a0:∀x,∑y,Tpos x y=1)
     (d0:∀x y,0 < Tneg x y)
     (d9:w=(g:E)/(z9:E)) (n:0<=w)
     (hHr:∀x,(Hrow x:E)/(S9:E)<=z7 (Tpos x))
     (k0:∀j:Fin 3,
       let d:=3*D*z9;let b4:=-(zF (c 0*TposN 0 0+c 1*TposN 1 0+c 2*TposN 2 0) d).1;let b5:=-(zF (c 0*TposN 0 1+c 1*TposN 1 1+c 2*TposN 2 1) d).1;let b8:=-(zF (c 0*TposN 0 2+c 1*TposN 1 2+c 2*TposN 2 2) d).1;let v:=V j;let o:ℤ:=(v 0*TposN 0 0+v 1*TposN 1 0+v 2*TposN 2 0:ℕ);let q:ℤ:=(v 0*TposN 0 1+v 1*TposN 1 1+v 2*TposN 2 1:ℕ);let r:ℤ:=(v 0*TposN 0 2+v 1*TposN 1 2+v 2*TposN 2 2:ℕ);let a3:=zv (g*(o*b4+q*b5+r*b8)) ((D*z9*z9:ℕ):ℤ);let c2:=v 0*TnegN 0 0+v 1*TnegN 1 0+v 2*TnegN 2 0;let c3:=v 0*TnegN 0 1+v 1*TnegN 1 1+v 2*TnegN 2 1;let c4:=v 0*TnegN 0 2+v 1*TnegN 1 2+v 2*TnegN 2 2;let e:=(zQ c2 (D*z9)).1+(zQ c3 (D*z9)).1+(zQ c4 (D*z9)).1;let a2:=zH (g*e) (z9:ℤ);let b3:=zH ((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2) (D:ℤ);let e3:=zv (((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9) ((D*z9:ℕ):ℤ)
       a3-a2-b3+e3<=zs),w*z7 (fun y=>∑x:Fin 3,p x*Tpos x y) -
     w*z7 (fun y=>∑x:Fin 3,p x*Tneg x y) -
     (∑x:Fin 3,p x*z7 (Tpos x))+(∑x:Fin 3,p x*zf x)<=-10647120/10^7:=by
   intro Tpos Tneg TposN TnegN w g Hrow c0 h3 m a0 d0 d9 n hHr k0;let qP:Fin 3->E:=fun y=>∑x:Fin 3,p x*Tpos x y;let rP:Fin 3->E:=fun y=>∑x:Fin 3,cR x*Tpos x y;have hqP_nn:∀y,0<=qP y:=fun y=>_d fun x _=>_p (d7 x) (_r (m x y))
   have d2:∀y,0 < rP y:=fun y=>by
     have h1:∃ x:Fin 3,0 < cR x:=by
       by_contra h;push Not at h
       have:∑x:Fin 3,cR x<=0:=Finset.sum_nonpos fun x _=>h x
       linarith[d1]
     rcases h1 with ⟨x0,hx0⟩
     exact _P (_U hx0 (m x0 y))
       (_D (fun x _=>_p (_q (_G _) (by positivity)) (_r (m x y))) (_S x0))
   have hqP_sum:∑y:Fin 3,qP y=1:=by simp only[qP];rw[_k];simp_rw[<-_j,a0,_V];exact hp_sum
   have hrP_sum:∑y:Fin 3,rP y=1:=by simp only[rP];rw[_k];simp_rw[<-_j,a0,_V];exact d1
   have hGibbs:=wD qP rP ⟨hqP_nn,hqP_sum⟩ d2 hrP_sum
   have hConc:∑j:Fin 3,z j*z7 (fun y=>∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y)<=z7 (fun y=>∑x:Fin 3,p x*Tneg x y):=by
     have heq:(fun y=>∑x:Fin 3,p x*Tneg x y)=(fun y=>∑j:Fin 3,z j*(∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y)):=by
       funext y;simp only[p,_i,_j]
       rw[_k]
       refine _a rfl fun j _=>_a rfl fun x _=>by ring
     rw[heq];exact rX _ z d3 d5 fun j y=>_d fun x _=>_p (_q (_G _) (_r h7)) (_r (d0 x y))
   have hVert:∀j:Fin 3,w*(∑y:Fin 3,(∑x:Fin 3,((V j x:E)/(D:E))*Tpos x y)*(-log (rP y))) -
       w*z7 (fun y=>∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y) -
       (∑x:Fin 3,((V j x:E)/(D:E))*z7 (Tpos x))+(∑x:Fin 3,((V j x:E)/(D:E))*zf x)<=(zs:E)/(S9:E):=by
     intro j;have hcj:=k0 j;dsimp only at hcj;set d:=3*D*z9;have u:0 < d:=by dsimp only[d,z9];omega
     have h4:∀y:Fin 3,rP y=((c 0*TposN 0 y+c 1*TposN 1 y+c 2*TposN 2 y:ℕ):E)/(d:E):=fun y=>by
       simp only[rP,cR,c0,_A,d];push_cast;ring
     have hnl:∀y:Fin 3,-log (rP y)<=((-(zF (c 0*TposN 0 y+c 1*TposN 1 y+c 2*TposN 2 y) d).1:ℤ):E)/(S9:E):=fun y=>by
       have i1:0 < c 0*TposN 0 y+c 1*TposN 1 y+c 2*TposN 2 y:=by have hr:=d2 y;rw[h4 y]at hr;have h1:(0:E) < ((c 0*TposN 0 y+c 1*TposN 1 y+c 2*TposN 2 y:ℕ):E):=(div_pos_iff_of_pos_right (C3.mpr u)).mp hr;exact_mod_cast h1
       have hlg:=(w4 i1 u).1;rw[h4 y,Int.cast_neg,neg_div];linarith
     set b4:=-(zF (c 0*TposN 0 0+c 1*TposN 1 0+c 2*TposN 2 0) d).1;set b5:=-(zF (c 0*TposN 0 1+c 1*TposN 1 1+c 2*TposN 2 1) d).1;set b8:=-(zF (c 0*TposN 0 2+c 1*TposN 1 2+c 2*TposN 2 2) d).1;set v:=V j;set o:ℤ:=((v 0*TposN 0 0+v 1*TposN 1 0+v 2*TposN 2 0:ℕ):ℤ);set q:ℤ:=((v 0*TposN 0 1+v 1*TposN 1 1+v 2*TposN 2 1:ℕ):ℤ);set r:ℤ:=((v 0*TposN 0 2+v 1*TposN 1 2+v 2*TposN 2 2:ℕ):ℤ)
     have hT1:w*(∑y:Fin 3,(∑x:Fin 3,((v x:E)/(D:E))*Tpos x y)*(-log (rP y)))<=(zv (g*(o*b4+q*b5+r*b8)) ((D*z9*z9:ℕ):ℤ):E)/(S9:E):=by
       have hsum_le:∑y:Fin 3,(∑x:Fin 3,((v x:E)/(D:E))*Tpos x y)*(-log (rP y))<=((o:E)/((D*z9:ℕ):E))*((b4:E)/(S9:E))+((q:E)/((D*z9:ℕ):E))*((b5:E)/(S9:E))+((r:E)/((D*z9:ℕ):E))*((b8:E)/(S9:E)):=by
         simp only[_A,c0]
         have hv0:((v 0:E)/(D:E))*((TposN 0 0:E)/(z9:E))+((v 1:E)/(D:E))*((TposN 1 0:E)/(z9:E))+((v 2:E)/(D:E))*((TposN 2 0:E)/(z9:E))=(o:E)/((D*z9:ℕ):E):=by dsimp only[o];push_cast;ring
         have hv1:((v 0:E)/(D:E))*((TposN 0 1:E)/(z9:E))+((v 1:E)/(D:E))*((TposN 1 1:E)/(z9:E))+((v 2:E)/(D:E))*((TposN 2 1:E)/(z9:E))=(q:E)/((D*z9:ℕ):E):=by dsimp only[q];push_cast;ring
         have hv2:((v 0:E)/(D:E))*((TposN 0 2:E)/(z9:E))+((v 1:E)/(D:E))*((TposN 1 2:E)/(z9:E))+((v 2:E)/(D:E))*((TposN 2 2:E)/(z9:E))=(r:E)/((D*z9:ℕ):E):=by dsimp only[r];push_cast;ring
         rw[hv0,hv1,hv2]
         have h0:=_m (hnl 0) (_q (by dsimp only[o];exact_mod_cast _H _) (_G _):0<=(o:E)/((D*z9:ℕ):E))
         have h1:=_m (hnl 1) (_q (by dsimp only[q];exact_mod_cast _H _) (_G _):0<=(q:E)/((D*z9:ℕ):E))
         have h2:=_m (hnl 2) (_q (by dsimp only[r];exact_mod_cast _H _) (_G _):0<=(r:E)/((D*z9:ℕ):E))
         linarith
       have k2:=_m hsum_le n
       have hcd:=_o (xq (C4.mpr (by dsimp only[z9];positivity):(0:ℤ) < ((D*z9*z9:ℕ):ℤ))
         (a:=g*(o*b4+q*b5+r*b8))) (_r j2)
       have heq_r:((g*(o*b4+q*b5+r*b8):ℤ):E)/(((D*z9*z9:ℕ):ℤ):E)/(S9:E)=w*(((o:E)/((D*z9:ℕ):E))*((b4:E)/(S9:E))+((q:E)/((D*z9:ℕ):E))*((b5:E)/(S9:E))+((r:E)/((D*z9:ℕ):E))*((b8:E)/(S9:E))):=by rw[d9];push_cast;ring
       rw[heq_r]at hcd;exact k2.trans hcd
     set c2:=v 0*TnegN 0 0+v 1*TnegN 1 0+v 2*TnegN 2 0;set c3:=v 0*TnegN 0 1+v 1*TnegN 1 1+v 2*TnegN 2 1;set c4:=v 0*TnegN 0 2+v 1*TnegN 1 2+v 2*TnegN 2 2;set e:=(zQ c2 (D*z9)).1+(zQ c3 (D*z9)).1+(zQ c4 (D*z9)).1
     have hT2:(zH (g*e) (z9:ℤ):E)/(S9:E)<=w*z7 (fun y=>∑x:Fin 3,((v x:E)/(D:E))*Tneg x y):=by
       have hH:(e:E)/(S9:E)<=z7 (fun y=>∑x:Fin 3,((v x:E)/(D:E))*Tneg x y):=by
         simp only[z7,_A,h3]
         have e0:((v 0:E)/(D:E))*((TnegN 0 0:E)/(z9:E))+((v 1:E)/(D:E))*((TnegN 1 0:E)/(z9:E))+((v 2:E)/(D:E))*((TnegN 2 0:E)/(z9:E))=(c2:E)/((D*z9:ℕ):E):=by dsimp only[c2];push_cast;ring
         have e1:((v 0:E)/(D:E))*((TnegN 0 1:E)/(z9:E))+((v 1:E)/(D:E))*((TnegN 1 1:E)/(z9:E))+((v 2:E)/(D:E))*((TnegN 2 1:E)/(z9:E))=(c3:E)/((D*z9:ℕ):E):=by dsimp only[c3];push_cast;ring
         have e2:((v 0:E)/(D:E))*((TnegN 0 2:E)/(z9:E))+((v 1:E)/(D:E))*((TnegN 1 2:E)/(z9:E))+((v 2:E)/(D:E))*((TnegN 2 2:E)/(z9:E))=(c4:E)/((D*z9:ℕ):E):=by dsimp only[c4];push_cast;ring
         rw[e0,e1,e2]
         have i2:0 < D*z9:=Nat.mul_pos hD (by norm_num [z9])
         have b0:=(xn c2 (D*z9) i2).1;have b1:=(xn c3 (D*z9) i2).1;have b2:=(xn c4 (D*z9) i2).1
         have hsp:(e:E)/(S9:E)=((zQ c2 (D*z9)).1:E)/(S9:E)+((zQ c3 (D*z9)).1:E)/(S9:E)+((zQ c4 (D*z9)).1:E)/(S9:E):=by dsimp only[e];push_cast;ring
         rw[hsp];linarith
       have k2:=_m hH n
       have hfd:=_o (xu (by norm_num [z9]:(0:ℤ) < (z9:ℤ))
         (a:=g*e)) (_r j2)
       have a1:((g*e:ℤ):E)/((z9:ℤ):E)/(S9:E)=w*((e:E)/(S9:E)):=by rw[d9];push_cast;ring
       rw[a1]at hfd;exact hfd.trans k2
     have hT3:(zH ((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2) (D:ℤ):E)/(S9:E)<=∑x:Fin 3,((v x:E)/(D:E))*z7 (Tpos x):=by
       have hfd:=_o (xu (C4.mpr hD)
         (a:=(v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2)) (_r j2)
       have a1:(((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2:ℤ):E)/((D:ℤ):E)/(S9:E)=((v 0:E)/(D:E))*((Hrow 0:E)/(S9:E))+((v 1:E)/(D:E))*((Hrow 1:E)/(S9:E))+((v 2:E)/(D:E))*((Hrow 2:E)/(S9:E)):=(by push_cast;ring);rw[a1]at hfd
       simp only[_A];have h0:=_m (hHr 0) (_q (_G (v 0)) (_r h7));have h1:=_m (hHr 1) (_q (_G (v 1)) (_r h7));have h2:=_m (hHr 2) (_q (_G (v 2)) (_r h7));linarith
     have hT4:∑x:Fin 3,((v x:E)/(D:E))*zf x<=(zv (((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9) ((D*z9:ℕ):ℤ):E)/(S9:E):=by
       have i2:(0:ℤ) < ((D*z9:ℕ):ℤ):=C4.mpr (Nat.mul_pos hD (by norm_num [z9]))
       have hcd:=_o (xq i2
         (a:=((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9)) (_r j2)
       have a1:((((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9:ℤ):E)/(((D*z9:ℕ):ℤ):E)/(S9:E)=∑x:Fin 3,((v x:E)/(D:E))*zf x:=by simp only[_A,yO];push_cast;field_simp
       rwa [a1]at hcd
     have hcjR:((zv (g*(o*b4+q*b5+r*b8)) ((D*z9*z9:ℕ):ℤ) -
         zH (g*e) (z9:ℤ) -
         zH ((v 0:ℤ)*Hrow 0+(v 1:ℤ)*Hrow 1+(v 2:ℤ)*Hrow 2) (D:ℤ)+zv (((v 0:ℤ)*aN 0+(v 1:ℤ)*aN 1+(v 2:ℤ)*aN 2)*S9) ((D*z9:ℕ):ℤ):ℤ):E)/(S9:E)<=(zs:E)/(S9:E):=_o (by exact_mod_cast hcj) (_r j2)
     rw[Int.cast_add,Int.cast_sub,Int.cast_sub]at hcjR
     have hsp:∀x1 x2 x3 x4:E,(x1-x2-x3+x4)/(S9:E)=x1/(S9:E)-x2/(S9:E)-x3/(S9:E)+x4/(S9:E):=fun _ _ _ _=>by ring
     rw[hsp]at hcjR;linarith
   have hcomb:∑j:Fin 3,z j *(w*(∑y:Fin 3,(∑x:Fin 3,((V j x:E)/(D:E))*Tpos x y)*(-log (rP y))) -
        w*z7 (fun y=>∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y) -
        (∑x:Fin 3,((V j x:E)/(D:E))*z7 (Tpos x))+(∑x:Fin 3,((V j x:E)/(D:E))*zf x))<=(zs:E)/(S9:E):=by
     calc _<=∑j:Fin 3,z j*((zs:E)/(S9:E)):=
           _e fun j _=>_m (hVert j) (d3 j)
       _=(zs:E)/(S9:E):=by rw[<-_i,d5,B1]
   have h8:∑j:Fin 3,z j *(w*(∑y:Fin 3,(∑x:Fin 3,((V j x:E)/(D:E))*Tpos x y)*(-log (rP y))) -
        w*z7 (fun y=>∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y) -
        (∑x:Fin 3,((V j x:E)/(D:E))*z7 (Tpos x))+(∑x:Fin 3,((V j x:E)/(D:E))*zf x))=w*(∑y:Fin 3,qP y*(-log (rP y))) -
       w*(∑j:Fin 3,z j*z7 (fun y=>∑x:Fin 3,((V j x:E)/(D:E))*Tneg x y)) -
       (∑x:Fin 3,p x*z7 (Tpos x))+(∑x:Fin 3,p x*zf x):=by
     simp only[A7,A9,_g,_h];congr 1;congr 1;congr 1
     . simp only[qP,p,_j,_i];rw[_k];refine _a rfl fun y _=>?_
       rw[_k];refine _a rfl fun j _=>_a rfl fun x _=>by ring
     . rw[_j];refine _a rfl fun j _=>by ring
     . simp only[p,_i,_j];rw[_k]
       refine _a rfl fun x _=>_a rfl fun j _=>by ring
     . simp only[p,_i,_j];rw[_k]
       refine _a rfl fun x _=>_a rfl fun j _=>by ring
   rw[h8]at hcomb;rw[<-hB9];have h1:=_m hGibbs n;have h2:=_m hConc n;linarith
 cases i
 . dsimp only[ite_false]at c1 ⊢
   exact k1 z3 z4 zW zX (1-zh) ((z9-xM:ℕ):ℤ) uw
     yt yu zB zC zD
     wb (E1.mpr (_r xc)) j0 c1
 . dsimp only[ite_true]at c1 ⊢
   exact k1 z4 z3 zX zW zh (xM:ℤ) ux
     yu yt zD zI zB
     tl (_r xF) j1 c1
lemma vE (r:Bool) (t:wj):∀(V:Fin 3->Fin 3->ℕ) (D:ℕ),0 < D->(∀j:Fin 3,∑x:Fin 3,V j x=D)-> yF r t V D=true-> ∀(g:Fin 3->E),(∀j,0<=g j)->(∑j:Fin 3,g j=1)-> (if r then oA (fun x=>∑j:Fin 3,g j*((V j x:E)/(D:E))) else oB (fun x=>∑j:Fin 3,g j*((V j x:E)/(D:E))))<=-10647120/10^7:=by
 induction t with
 | leaf=>
   intro V D hD hsum hok g hlam0 hlam1;exact qs hD hsum hok g hlam0 hlam1
 | split e t1 t2 ih1 ih2=>
   intro V D hD hsum hok g hlam0 hlam1;unfold yF at hok;dsimp only at hok;rw[Bool.and_eq_true]at hok;set m:=(uV e).1;set n:=(uV e).2;have z:m≠n:=by fin_cases e <;> decide
   let q:Fin 3->ℕ:=fun k=>V m k+V n k;let T1:Fin 3->Fin 3->ℕ:=fun idx k=>if idx=n then q k else 2*V idx k;let T2:Fin 3->Fin 3->ℕ:=fun idx k=>if idx=m then q k else 2*V idx k
   have u:∀j:Fin 3,∑x:Fin 3,T1 j x=2*D:=fun j=>by
     dsimp only[T1,q];split_ifs
     . rw[_g,hsum m,hsum n];ring
     . rw[<-_j,hsum j]
   have v:∀j:Fin 3,∑x:Fin 3,T2 j x=2*D:=fun j=>by
     dsimp only[T2,q];split_ifs
     . rw[_g,hsum m,hsum n];ring
     . rw[<-_j,hsum j]
   by_cases hcmp:g n<=g m
   . let d:Fin 3->E:=fun j=>
       if j=m then g m-g n else if j=n then 2*g n else g j
     have h:∀j,0<=d j:=fun j=>by
       dsimp only[d];split_ifs <;> linarith[hlam0 j,hlam0 m,hlam0 n]
     have i:∑j:Fin 3,d j=1:=by fin_cases e <;> simp[uV,m,n,d,_A] at*<;> linarith[hlam1]
     have o:(fun x=>∑j:Fin 3,d j*((T1 j x:E)/((2*D:ℕ):E)))=(fun x=>∑j:Fin 3,g j*((V j x:E)/(D:E))):=by
       funext x
       have y:(D:E)≠0:=_s (C3.mpr hD);fin_cases e <;> simp[uV,m,n,d,T1,q,_A] <;> field_simp <;> ring
     rw[<-o]
     exact ih1 T1 (2*D) (by omega) u hok.1 d h i
   . push Not at hcmp
     let d:Fin 3->E:=fun j=>
       if j=n then g n-g m else if j=m then 2*g m else g j
     have h:∀j,0<=d j:=fun j=>by
       dsimp only[d];split_ifs <;> linarith[hlam0 j,hlam0 m,hlam0 n]
     have i:∑j:Fin 3,d j=1:=by fin_cases e <;> simp[uV,m,n,d,_A] at*<;> linarith[hlam1]
     have o:(fun x=>∑j:Fin 3,d j*((T2 j x:E)/((2*D:ℕ):E)))=(fun x=>∑j:Fin 3,g j*((V j x:E)/(D:E))):=by
       funext x
       have y:(D:E)≠0:=_s (C3.mpr hD);fin_cases e <;> simp[uV,m,n,d,T2,q,_A] <;> field_simp <;> ring
     rw[<-o]
     exact ih2 T2 (2*D) (by omega) v hok.2 d h i
theorem oI (p:Fin 3->E) (e:zj p):oA p<=-10647120/10^7:=by
 have h:=vE true o9 vg 1 (by norm_num)
   (fun j=>by fin_cases j <;> simp[vg]) oy p e.1 e.2
 have d:(fun x:Fin 3=>∑j:Fin 3,p j*((vg j x:E)/((1:ℕ):E)))=p:=by
   funext x;fin_cases x <;> simp[vg]
 simp only[↓reduceIte]at h
 rwa [d]at h
theorem oJ (p:Fin 3->E) (e:zj p):oB p<=-10647120/10^7:=by
 have h:=vE false oa vg 1 (by norm_num)
   (fun j=>by fin_cases j <;> simp[vg]) oz p e.1 e.2
 have d:(fun x:Fin 3=>∑j:Fin 3,p j*((vg j x:E)/((1:ℕ):E)))=p:=by
   funext x;fin_cases x <;> simp[vg]
 simp only[Bool.false_eq_true,↓reduceIte]at h
 rwa [d]at h
end
end Na
end
section
namespace Nb
open N4 N5 Na
noncomputable section
def xm (f0 f1 f2 f3:Fin 3) (p:Fin 4->E):E:=(1-zh)*z7 (fun y=>p 0*z3 f0 y+p 1*z3 f1 y+p 2*z3 f2 y+p 3*z3 f3 y)+zh*z7 (fun z=>p 0*z4 f0 z+p 1*z4 f1 z+p 2*z4 f2 z+p 3*z4 f3 z)+z7 p -
 z7 (fun d:Fin 2×Fin 3=>
   if d.1=0 then p 0*z3 f0 d.2+p 1*z3 f1 d.2
   else p 2*z3 f2 d.2+p 3*z3 f3 d.2) -
 z7 (fun e:Fin 2×Fin 3=>
   if e.1=0 then p 0*z4 f0 e.2+p 2*z4 f2 e.2
   else p 1*z4 f1 e.2+p 3*z4 f3 e.2)+(p 0*zf f0+p 1*zf f1+p 2*zf f2+p 3*zf f3)
lemma uB {m α:Type*} [_T m] [_T α] (w:m->E) (n:∀i,0<=w i) (K:m->α->E) (e:∀i a,0<=K i a) (d:∀i,∑a,K i a=1):z7 (fun p:m×α=>w p.1*K p.1 p.2)=z7 w+∑i:m,w i*z7 (K i):=by
 unfold z7;rw[_b,<-_g];refine _a rfl fun i _=>?_
 by_cases hi:w i=0
 . simp[hi,negMulLog]
 . have j:0 < w i:=_Q (n i) (_2 hi)
   have h:∀a:α,negMulLog (w i*K i a)=K i a*negMulLog (w i)+w i*negMulLog (K i a):=fun a=>by
     by_cases ha:K i a=0
     . simp[ha,negMulLog]
     . have g:0 < K i a:=_Q (e i a) (_2 ha);simp only[negMulLog];rw[_y (_s j) (_s g)];ring
   simp_rw[h,_g,<-_i,d i,B1,<-_j]
theorem yJ {e:ℕ} (f:Fin 1×Fin e->Fin 3) (q:Fin 1×Fin e×Fin 3->E) (hq:zj q) (a1:∀u v x,q (u,v,x)=if x=f (u,v) then za q (u,v) else 0):xH z3 z4 zh zf q<=-10647120/10^7:=by
 have g:zj (zO q):=⟨fun x=>_d fun u _=>_d fun v _=>hq.1 (u,v,x),wY hq⟩;have h:∀v:Fin e,0<=xQ q v:=fun v=>_d fun u _=>_d fun x _=>hq.1 (u,v,x)
 have d:∀v:Fin e,za q (0,v)=xQ q v:=fun v=>by
   simp[za,xQ]
 have i:zx z3 q=fun y=>∑x:Fin 3,zO q x*z3 x y:=rfl;have j:zT z4 q=fun z=>∑x:Fin 3,zO q x*z4 x z:=rfl
 have r:z7 (zp z3 q)=z7 (zx z3 q):=by
   unfold z7;rw[_b];simp only[F9,G4,F8];refine _a rfl fun y _=>?_;congr 1;simp only[zp,zx,zO,F9,G4,F8];rw[_k]
   refine _a rfl fun x _=>by rw[_i]
 have o:z7 (za q)=z7 (xQ q):=by unfold z7;rw[_b];simp only[F9,G4,F8];refine _a rfl fun v _=>?_;rw[d]
 have n:zt z4 q=fun vz:Fin e×Fin 3=>xQ q vz.1*z4 (f (0,vz.1)) vz.2:=by
   ext ⟨v,z⟩;simp only[zt,F9,G4,F8]
   have:∀x:Fin 3,q (0,v,x)*z4 x z=
       if x=f (0,v) then xQ q v*z4 x z else 0:=fun x=>by
     rw[a1 0 v x,d];split_ifs <;> ring
   simp only[this,Finset.sum_ite_eq',_S,↓reduceIte]
 have a0:z7 (zt z4 q)=z7 (xQ q)+∑v:Fin e,xQ q v*z7 (z4 (f (0,v))):=by
   rw[n]
   exact uB (xQ q) h (fun v=>z4 (f (0,v)))
     (fun v z=>_r (zD _ z)) (fun v=>zI _)
 have m:∑v:Fin e,xQ q v*z7 (z4 (f (0,v)))=∑x:Fin 3,zO q x*z7 (z4 x):=by
   calc ∑v:Fin e,xQ q v*z7 (z4 (f (0,v)))
       =∑v:Fin e,∑x:Fin 3,(if x=f (0,v) then xQ q v*z7 (z4 x) else 0):=by
           refine _a rfl fun v _=>by simp
     _=∑x:Fin 3,∑v:Fin e,(if x=f (0,v) then xQ q v*z7 (z4 x) else 0):=_k
     _=∑x:Fin 3,zO q x*z7 (z4 x):=by refine _a rfl fun x _=>?_;simp only[zO,F9,G4,F8,_i];refine _a rfl fun v _=>?_;rw[a1 0 v x,d];split_ifs <;> ring
 have a2:xH z3 z4 zh zf q=oA (zO q):=by unfold xH oA;rw[r,o,a0,m,i,j];ring
 rw[a2];exact oI (zO q) g
theorem yK {e:ℕ} (f:Fin e×Fin 1->Fin 3) (q:Fin e×Fin 1×Fin 3->E) (hq:zj q) (a1:∀u v x,q (u,v,x)=if x=f (u,v) then za q (u,v) else 0):xH z3 z4 zh zf q<=-10647120/10^7:=by
 have g:zj (zO q):=⟨fun x=>_d fun u _=>_d fun v _=>hq.1 (u,v,x),wY hq⟩;have h:∀u:Fin e,0<=zw q u:=fun u=>_d fun v _=>_d fun x _=>hq.1 (u,v,x)
 have d:∀u:Fin e,za q (u,0)=zw q u:=fun u=>by
   simp[za,zw]
 have i:zx z3 q=fun y=>∑x:Fin 3,zO q x*z3 x y:=rfl;have j:zT z4 q=fun z=>∑x:Fin 3,zO q x*z4 x z:=rfl
 have a0:z7 (zt z4 q)=z7 (zT z4 q):=by
   unfold z7;rw[_b];simp only[F9,G4,F8];refine _a rfl fun z _=>?_;congr 1;simp only[zt,zT,zO,F9,G4,F8];rw[_k]
   refine _a rfl fun x _=>by rw[_i]
 have o:z7 (za q)=z7 (zw q):=by unfold z7;rw[_b];refine _a rfl fun u _=>?_;simp only[F9,G4,F8,d]
 have n:zp z3 q=fun uy:Fin e×Fin 3=>zw q uy.1*z3 (f (uy.1,0)) uy.2:=by
   ext ⟨u,y⟩;simp only[zp,F9,G4,F8]
   have:∀x:Fin 3,q (u,0,x)*z3 x y=
       if x=f (u,0) then zw q u*z3 x y else 0:=fun x=>by
     rw[a1 u 0 x,d];split_ifs <;> ring
   simp only[this,Finset.sum_ite_eq',_S,↓reduceIte]
 have r:z7 (zp z3 q)=z7 (zw q)+∑u:Fin e,zw q u*z7 (z3 (f (u,0))):=by
   rw[n]
   exact uB (zw q) h (fun u=>z3 (f (u,0)))
     (fun u y=>_r (zB _ y)) (fun u=>zC _)
 have m:∑u:Fin e,zw q u*z7 (z3 (f (u,0)))=∑x:Fin 3,zO q x*z7 (z3 x):=by
   calc ∑u:Fin e,zw q u*z7 (z3 (f (u,0)))
       =∑u:Fin e,∑x:Fin 3,(if x=f (u,0) then zw q u*z7 (z3 x) else 0):=by
           refine _a rfl fun u _=>by simp
     _=∑x:Fin 3,∑u:Fin e,(if x=f (u,0) then zw q u*z7 (z3 x) else 0):=_k
     _=∑x:Fin 3,zO q x*z7 (z3 x):=by refine _a rfl fun x _=>?_;simp only[zO,F9,G4,F8,_i];refine _a rfl fun u _=>?_;rw[a1 u 0 x,d];split_ifs <;> ring
 have a2:xH z3 z4 zh zf q=oB (zO q):=by unfold xH oB;rw[a0,o,r,m,i,j];ring
 rw[a2];exact oJ (zO q) g
lemma uW (f:Fin 2×Fin 2->Fin 3) (q:Fin 2×Fin 2×Fin 3->E) (g:∀u v x,q (u,v,x)=if x=f (u,v) then za q (u,v) else 0):
   let p:Fin 4->E:=![za q (0,0),za q (0,1),za q (1,0),za q (1,1)]
   xH z3 z4 zh zf q=xm (f (0,0)) (f (0,1)) (f (1,0)) (f (1,1)) p:=by
 intro p
 have i:zx z3 q=fun y=>p 0*z3 (f (0,0)) y+p 1*z3 (f (0,1)) y+p 2*z3 (f (1,0)) y+p 3*z3 (f (1,1)) y:=by
   ext y;simp only[zx,zO,p,Fin.sum_univ_two,_A,g,C8,C9,Matrix.cons_val]
   have d:∀(c:E) (e:Fin 3),(if (0:Fin 3)=e then c else 0)*z3 0 y+(if (1:Fin 3)=e then c else 0)*z3 1 y+(if (2:Fin 3)=e then c else 0)*z3 2 y=c*z3 e y:=fun c e=>by
     fin_cases e <;> simp
   have m:=d (za q (0,0)) (f (0,0));have n:=d (za q (0,1)) (f (0,1));have o:=d (za q (1,0)) (f (1,0));have r:=d (za q (1,1)) (f (1,1));linarith
 have j:zT z4 q=fun z=>p 0*z4 (f (0,0)) z+p 1*z4 (f (0,1)) z+p 2*z4 (f (1,0)) z+p 3*z4 (f (1,1)) z:=by
   ext z;simp only[zT,zO,p,Fin.sum_univ_two,_A,g,C8,C9,Matrix.cons_val]
   have d:∀(c:E) (e:Fin 3),(if (0:Fin 3)=e then c else 0)*z4 0 z+(if (1:Fin 3)=e then c else 0)*z4 1 z+(if (2:Fin 3)=e then c else 0)*z4 2 z=c*z4 e z:=fun c e=>by
     fin_cases e <;> simp
   have m:=d (za q (0,0)) (f (0,0));have n:=d (za q (0,1)) (f (0,1));have o:=d (za q (1,0)) (f (1,0));have r:=d (za q (1,1)) (f (1,1));linarith
 have h:z7 (za q)=z7 p:=by unfold z7;rw[_b];simp only[Fin.sum_univ_two,_B,p,C8,C9,Matrix.cons_val];ring
 have a0:zp z3 q=fun uy:Fin 2×Fin 3=>
     if uy.1=0 then p 0*z3 (f (0,0)) uy.2+p 1*z3 (f (0,1)) uy.2
     else p 2*z3 (f (1,0)) uy.2+p 3*z3 (f (1,1)) uy.2:=by
   ext ⟨u,y⟩
   have d:∀(c:E) (e:Fin 3),(if (0:Fin 3)=e then c else 0)*z3 0 y+(if (1:Fin 3)=e then c else 0)*z3 1 y+(if (2:Fin 3)=e then c else 0)*z3 2 y=c*z3 e y:=fun c e=>by
     fin_cases e <;> simp
   match u with
   | 0=>
     simp only[zp,Fin.sum_univ_two,_A,g,p,C8,C9,↓reduceIte];have h0:=d (za q (0,0)) (f (0,0));have h1:=d (za q (0,1)) (f (0,1));linarith
   | 1=>
     simp only[zp,Fin.sum_univ_two,_A,g,p,Matrix.cons_val,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one,↓reduceIte];have h2:=d (za q (1,0)) (f (1,0));have h3:=d (za q (1,1)) (f (1,1));linarith
 have a1:zt z4 q=fun vz:Fin 2×Fin 3=>
     if vz.1=0 then p 0*z4 (f (0,0)) vz.2+p 2*z4 (f (1,0)) vz.2
     else p 1*z4 (f (0,1)) vz.2+p 3*z4 (f (1,1)) vz.2:=by
   ext ⟨v,z⟩
   have d:∀(c:E) (e:Fin 3),(if (0:Fin 3)=e then c else 0)*z4 0 z+(if (1:Fin 3)=e then c else 0)*z4 1 z+(if (2:Fin 3)=e then c else 0)*z4 2 z=c*z4 e z:=fun c e=>by
     fin_cases e <;> simp
   match v with
   | 0=>
     simp only[zt,Fin.sum_univ_two,_A,g,p,C8,Matrix.cons_val,↓reduceIte];have h0:=d (za q (0,0)) (f (0,0));have h2:=d (za q (1,0)) (f (1,0));linarith
   | 1=>
     simp only[zt,Fin.sum_univ_two,_A,g,p,Matrix.cons_val,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one,↓reduceIte];have h1:=d (za q (0,1)) (f (0,1));have h3:=d (za q (1,1)) (f (1,1));linarith
 have ha:∑x:Fin 3,zO q x*zf x=p 0*zf (f (0,0))+p 1*zf (f (0,1))+p 2*zf (f (1,0))+p 3*zf (f (1,1)):=by
   simp only[zO,Fin.sum_univ_two,_A,g,p,C8,C9,Matrix.cons_val]
   have d:∀(c:E) (e:Fin 3),(if (0:Fin 3)=e then c else 0)*zf 0+(if (1:Fin 3)=e then c else 0)*zf 1+(if (2:Fin 3)=e then c else 0)*zf 2=c*zf e:=fun c e=>by
     fin_cases e <;> simp
   have h0:=d (za q (0,0)) (f (0,0));have h1:=d (za q (0,1)) (f (0,1));have h2:=d (za q (1,0)) (f (1,0));have h3:=d (za q (1,1)) (f (1,1));linarith
 unfold xH xm;rw[i,j,h,a0,a1,ha]
lemma xg (f0 f1 f2 f3:Fin 3) (p:Fin 4->E):xm f2 f3 f0 f1 p=xm f0 f1 f2 f3 ![p 2,p 3,p 0,p 1]:=by
 unfold xm
 have j:(fun y=>p 0*z3 f2 y+p 1*z3 f3 y+p 2*z3 f0 y+p 3*z3 f1 y)=(fun y=>p 2*z3 f0 y+p 3*z3 f1 y+p 0*z3 f2 y+p 1*z3 f3 y):=by
   funext y;ring
 have m:(fun z=>p 0*z4 f2 z+p 1*z4 f3 z+p 2*z4 f0 z+p 3*z4 f1 z)=(fun z=>p 2*z4 f0 z+p 3*z4 f1 z+p 0*z4 f2 z+p 1*z4 f3 z):=by
   funext z;ring
 have i:z7 p=z7 ![p 2,p 3,p 0,p 1]:=by unfold z7;simp[_B];ring
 have g:z7 (fun d:Fin 2×Fin 3=>
       if d.1=0 then p 0*z3 f2 d.2+p 1*z3 f3 d.2
       else p 2*z3 f0 d.2+p 3*z3 f1 d.2)=z7 (fun d:Fin 2×Fin 3=>
       if d.1=0 then p 2*z3 f0 d.2+p 3*z3 f1 d.2
       else p 0*z3 f2 d.2+p 1*z3 f3 d.2):=by
   unfold z7;rw[_b,_b];simp[Fin.sum_univ_two];ring
 have h:(fun e:Fin 2×Fin 3=>
       if e.1=0 then p 0*z4 f2 e.2+p 2*z4 f0 e.2
       else p 1*z4 f3 e.2+p 3*z4 f1 e.2)=(fun e:Fin 2×Fin 3=>
       if e.1=0 then p 2*z4 f0 e.2+p 0*z4 f2 e.2
       else p 3*z4 f1 e.2+p 1*z4 f3 e.2):=by
   funext ⟨v,z⟩;fin_cases v <;> simp <;> ring
 simp only[C8,C9,Matrix.cons_val];rw[j,m,i,g,h];ring
lemma xh (f0 f1 f2 f3:Fin 3) (p:Fin 4->E):xm f1 f0 f3 f2 p=xm f0 f1 f2 f3 ![p 1,p 0,p 3,p 2]:=by
 unfold xm
 have j:(fun y=>p 0*z3 f1 y+p 1*z3 f0 y+p 2*z3 f3 y+p 3*z3 f2 y)=(fun y=>p 1*z3 f0 y+p 0*z3 f1 y+p 3*z3 f2 y+p 2*z3 f3 y):=by
   funext y;ring
 have m:(fun z=>p 0*z4 f1 z+p 1*z4 f0 z+p 2*z4 f3 z+p 3*z4 f2 z)=(fun z=>p 1*z4 f0 z+p 0*z4 f1 z+p 3*z4 f2 z+p 2*z4 f3 z):=by
   funext z;ring
 have i:z7 p=z7 ![p 1,p 0,p 3,p 2]:=by unfold z7;simp[_B];ring
 have g:(fun d:Fin 2×Fin 3=>
       if d.1=0 then p 0*z3 f1 d.2+p 1*z3 f0 d.2
       else p 2*z3 f3 d.2+p 3*z3 f2 d.2)=(fun d:Fin 2×Fin 3=>
       if d.1=0 then p 1*z3 f0 d.2+p 0*z3 f1 d.2
       else p 3*z3 f2 d.2+p 2*z3 f3 d.2):=by
   funext ⟨u,y⟩;fin_cases u <;> simp <;> ring
 have h:z7 (fun e:Fin 2×Fin 3=>
       if e.1=0 then p 0*z4 f1 e.2+p 2*z4 f3 e.2
       else p 1*z4 f0 e.2+p 3*z4 f2 e.2)=z7 (fun e:Fin 2×Fin 3=>
       if e.1=0 then p 1*z4 f0 e.2+p 3*z4 f2 e.2
       else p 0*z4 f1 e.2+p 2*z4 f3 e.2):=by
   unfold z7;rw[_b,_b];simp[Fin.sum_univ_two];ring
 simp only[C8,C9,Matrix.cons_val];rw[j,m,i,g,h];ring
lemma we {kU kV:ℕ} (TY TZ:Fin 3->Fin 3->E) (g:∀x y,0 < TY x y) (i:∀x,∑y,TY x y=1) (j:∀x z,0 < TZ x z) (m:∀x,∑z,TZ x z=1) (α:E) (r:0<=α) (a0:α<=1) (a:Fin 3->E) (d:Fin 3) (q:Fin kU×Fin kV×Fin 3->E) (hq:zj q) (n:∀u v,q (u,v,d)=0) (o:∀q':Fin kU×Fin kV×Fin 3->E,zj q'->(∀u v,q' (u,v,d)=0)->xH TY TZ α a q'<=xH TY TZ α a q) (φ:Fin kU->E) (e:∑u:Fin kU,zw q u*φ u=0):tt TY TZ α a q φ=0:=w7 TY TZ g i j m α r a0 a q hq φ e
   (fun _ h=>o _ h fun u v=>by simp[n u v])
lemma z5 (f0 f1 f2 f3 e:Fin 3) (h0:f0≠e) (h1:f1≠e) (h2:f2≠e) (h3:f3≠e) (p:Fin 4->E) (hp:zj p):xm f0 f1 f2 f3 p<=-10647120/10^7:=by
 classical
 let f:Fin 2×Fin 2->Fin 3:=fun uv=>
   if uv.1=0 then (if uv.2=0 then f0 else f1) else (if uv.2=0 then f2 else f3)
 let h8:Fin 2×Fin 2->E:=fun uv=>
   if uv.1=0 then (if uv.2=0 then p 0 else p 1) else (if uv.2=0 then p 2 else p 3)
 let o:Fin 2×Fin 2×Fin 3->E:=fun z=>if z.2.2=f (z.1,z.2.1) then h8 (z.1,z.2.1) else 0
 have g:∀u v,za o (u,v)=h8 (u,v):=fun u v=>by
   simp[za,o]
 have d5:∀u v x,o (u,v,x)=if x=f (u,v) then za o (u,v) else 0:=fun u v x=>by
   simp[o,g]
 have b1:zj o:=by
   refine⟨fun z=>by
     dsimp [o,h8];split_ifs <;> linarith[hp.1 0,hp.1 1,hp.1 2,hp.1 3],?_⟩
   rw[_b];simp_rw[_b];have h4:=hp.2;simp only[_B]at h4;simp only[Fin.sum_univ_two,o,h8,Finset.sum_ite_eq',_S,↓reduceIte,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one];linarith
 have a3:∀u v,o (u,v,e)=0:=fun u v=>by
   dsimp [o,f];fin_cases u <;> fin_cases v <;> simp[h0.symm,h1.symm,h2.symm,h3.symm]
 have hG_in:xH z3 z4 zh zf o=xm f0 f1 f2 f3 p:=by
   have h:=uW f o d5;dsimp only[f]at h
   have k2:![p 0,p 1,p 2,p 3]=p:=by
     funext i;fin_cases i <;> rfl
   rw[g,g,g,g]at h;dsimp only[h8]at h;simp only[↓reduceIte,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one]at h
   rwa [k2]at h
 let S:Set (Fin 2×Fin 2×Fin 3->E):={q | zj q/\∀u v,q (u,v,e)=0}
 have d2:IsClosed {q:Fin 2×Fin 2×Fin 3->E | ∀u v,q (u,v,e)=0}:=by
   have:{q:Fin 2×Fin 2×Fin 3->E | ∀u v,q (u,v,e)=0}=⋂ u:Fin 2,⋂ v:Fin 2,{q | q (u,v,e)=0}:=by ext q;simp
   rw[this];exact isClosed_iInter fun u=>isClosed_iInter fun v=>isClosed_eq (continuous_apply _) D7
 have d0:IsCompact S:=t6.inter_right d2;have hS_ne:S.Nonempty:=⟨o,b1,a3⟩
 have j0:ContinuousOn (fun q:Fin 2×Fin 2×Fin 3->E=>xH z3 z4 zh zf q) S:=by
   have hcont:Continuous (fun q:Fin 2×Fin 2×Fin 3->E=>xH z3 z4 zh zf q):=by
     unfold xH z7 zx zT za zp zt zO
     fun_prop
   exact hcont.continuousOn
 rcases d0.exists_isMaxOn hS_ne j0 with
   ⟨q,⟨hq_pmf,hq_miss⟩,hq_max⟩
 suffices hq_le:xH z3 z4 zh zf q<=-10647120/10^7 by
   rw[<-hG_in];exact (hq_max ⟨b1,a3⟩).trans hq_le
 have k0:(∃ u:Fin 2,zw q u=0)->xH z3 z4 zh zf q<=-10647120/10^7:=by
   rintro ⟨u0,hu0⟩;rcases x9 z3 z4 zh zf q hq_pmf u0 hu0 with ⟨hq1_pmf,hq1_eq⟩;rw[<-hq1_eq]
   rcases zP z3 z4 zB zC zD zI
     zh (_r xF) (_r xc) zf (xI q u0) hq1_pmf with ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 1×Fin 2×Fin 3->E:=fun z=>if z.2.2=f1 (z.1,z.2.1) then za (xI q u0) (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za (xI q u0) (u,v):=(by simp[za,d]);simp[d,hm]
   exact hq1d_le.trans (yJ f1 d hq1d_pmf j)
 have k1:(∃ v:Fin 2,xQ q v=0)->xH z3 z4 zh zf q<=-10647120/10^7:=by
   rintro ⟨v0,hv0⟩;have hv0':zw (ze q) v0=0:=hv0;rcases x9 z4 z3 (1-zh) zf (ze q) (zr hq_pmf) v0 hv0' with ⟨hq1_pmf,hq1_eq⟩
   have b0:xH z3 z4 zh zf (ze (xI (ze q) v0))=xH z3 z4 zh zf q:=by have h1:=zZ z4 z3 (1-zh) zf (xI (ze q) v0);simp only[D9]at h1;rw[h1,hq1_eq,zZ]
   rw[<-b0]
   rcases zP z3 z4 zB zC zD zI
     zh (_r xF) (_r xc) zf (ze (xI (ze q) v0)) (zr hq1_pmf) with ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 2×Fin 1×Fin 3->E:=fun z=>
     if z.2.2=f1 (z.1,z.2.1) then za (ze (xI (ze q) v0)) (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za (ze (xI (ze q) v0)) (u,v):=(by simp[za,d]);simp[d,hm]
   exact hq1d_le.trans (yK f1 d hq1d_pmf j)
 by_cases hU0:∃ u:Fin 2,zw q u=0
 . exact k0 hU0
 by_cases hV0:∃ v:Fin 2,xQ q v=0
 . exact k1 hV0
 push Not at hU0 hV0
 have c2:∀u:Fin 2,0 < zw q u:=fun u=>_Q (_d fun v _=>_d fun x _=>hq_pmf.1 (u,v,x)) (_2 (hU0 u));have c3:∀v:Fin 2,0 < xQ q v:=fun v=>_Q (_d fun u _=>_d fun x _=>hq_pmf.1 (u,v,x)) (_2 (hV0 v));let xA:Fin 3:=if e=0 then 1 else 0;let xB:Fin 3:=if e=2 then 1 else 2
 have hx_cov:∀x:Fin 3,x=e\/x=xA\/x=xB:=fun x=>by
   fin_cases e <;> fin_cases x <;> decide
 let a2:(Fin 4->E)->(Fin 2->E):=fun vec u=>if u=0 then vec 0 else vec 1;let b2:(Fin 4->E)->(Fin 2->E):=fun vec v=>if v=0 then vec 2 else vec 3
 let L:(Fin 4->E) →ₗ[E] (Fin 3->E):=
   { toFun := fun vec i =>
       if i=0 then
         (∑u:Fin 2,∑v:Fin 2,q (u,v,xA)*a2 vec u) -
         (∑v:Fin 2,∑u:Fin 2,q (u,v,xA)*b2 vec v)
       else if i=1 then
         (∑u:Fin 2,∑v:Fin 2,q (u,v,xB)*a2 vec u) -
         (∑v:Fin 2,∑u:Fin 2,q (u,v,xB)*b2 vec v)
       else
         ∑u:Fin 2,zw q u*a2 vec u
     map_add':=fun v1 v2=>by
       ext i;dsimp [a2,b2];split_ifs <;> simp only[Fin.sum_univ_two,↓reduceIte,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one] <;> ring
     map_smul':=fun c vec=>by
       ext i;dsimp [a2,b2];split_ifs
       . simp only[_j,A9]
         congr 1 <;> (refine _a rfl fun _ _=>_a rfl fun _ _=>by split_ifs <;> ring)
       . simp only[_j,A9]
         congr 1 <;> (refine _a rfl fun _ _=>_a rfl fun _ _=>by split_ifs <;> ring)
       . simp only[_j]
         refine _a rfl fun _ _=>by split_ifs <;> ring }
 rcases wp (by norm_num:(3:ℕ) < 4) L with ⟨vec,hvec_ne,hvec_ker⟩
 let n:Fin 2->E:=a2 vec;let m:Fin 2->E:=b2 vec
 have a0:∀x:Fin 3,(∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u)=(∑v:Fin 2,∑u:Fin 2,q (u,v,x)*m v):=fun x=>by
   rcases hx_cov x with rfl | rfl | rfl
   . simp[hq_miss]
   . have h:=E7 hvec_ker 0;simp only[L,LinearMap.coe_mk,AddHom.coe_mk,↓reduceIte,Pi.zero_apply]at h;exact sub_eq_zero.mp h
   . have h:=E7 hvec_ker 1;simp only[L,LinearMap.coe_mk,AddHom.coe_mk,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one,↓reduceIte,Pi.zero_apply]at h;exact sub_eq_zero.mp h
 have b8:∑u:Fin 2,zw q u*n u=0:=by
   have h:=E7 hvec_ker 2;dsimp [L]at h
   simpa [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using h
 have c1:∑v:Fin 2,xQ q v*m v=0:=by
   have h1:∑x:Fin 3,∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u=∑x:Fin 3,∑v:Fin 2,∑u:Fin 2,q (u,v,x)*m v:=_a rfl fun x _=>a0 x
   have hL:∑x:Fin 3,∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u=∑u:Fin 2,zw q u*n u:=by rw[_k];refine _a rfl fun u _=>?_;rw[_k];simp only[zw,_i]
   have hR:∑x:Fin 3,∑v:Fin 2,∑u:Fin 2,q (u,v,x)*m v=∑v:Fin 2,xQ q v*m v:=by rw[_k];refine _a rfl fun v _=>?_;rw[_k];simp only[xQ,_i]
   linarith
 have j1:tt z3 z4 zh zf q n=0:=we z3 z4 zB zC zD zI
     zh (_r xF) (_r xc) zf e q hq_pmf hq_miss
     (fun q' h1 h2=>hq_max ⟨h1,h2⟩) n b8
 have j2:tt z4 z3 (1-zh) zf (ze q) m=0:=we z4 z3 zD zI zB zC
     (1-zh) (by linarith[xc]) (by linarith[xF]) zf e
     (ze q) (zr hq_pmf) (fun v u=>hq_miss u v)
     (fun q' h1 h2=>by
       have h:=hq_max (a:=ze q') ⟨zr h1,fun u v=>h2 v u⟩;have hs:=zZ z4 z3 (1-zh) zf q';simp only[D9]at hs;have hq_sw:=zZ z3 z4 zh zf q;rw[<-hs,hq_sw];exact h)
     m c1
 by_cases hφ0:n=0
 . have hψ_ne:m≠0:=by
     intro hψ0;apply hvec_ne;funext i;fin_cases i
     . exact E7 hφ0 0
     . exact E7 hφ0 1
     . exact E7 hψ0 0
     . exact E7 hψ0 1
   have hψ_X:∀x:Fin 3,∑v:Fin 2,∑u:Fin 2,(ze q) (v,u,x)*m v=0:=fun x=>by
     have:=(a0 x).symm;simp only[hφ0,Pi.zero_apply,B3,_E]at this;exact this
   have hex_v:∃ v:Fin 2,zw (ze q) v > 0/\m v≠0:=by rcases Function.ne_iff.mp hψ_ne with ⟨v,hv⟩;exact⟨v,c3 v,hv⟩
   rcases xT z4 z3 zD zI zB zC (1-zh) zf
       (ze q) (zr hq_pmf) m hex_v hψ_X with ⟨q',hq',hGe⟩
   have b0:xH z3 z4 zh zf q<=xH z3 z4 zh zf (ze q'):=by have h1:=zZ z4 z3 (1-zh) zf q';simp only[D9]at h1;rw[zZ]at hGe;linarith
   rcases zP z3 z4 zB zC zD zI
     zh (_r xF) (_r xc) zf (ze q') (zr hq') with
     ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 2×Fin 1×Fin 3->E:=fun z=>if z.2.2=f1 (z.1,z.2.1) then za (ze q') (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za (ze q') (u,v):=(by simp[za,d]);simp[d,hm]
   exact b0.trans (hq1d_le.trans (yK f1 d hq1d_pmf j))
 by_cases hψ0:m=0
 . have hφ_X:∀x:Fin 3,∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u=0:=fun x=>by
     have:=a0 x;simp only[hψ0,Pi.zero_apply,B3,_E]at this;exact this
   have hex_u:∃ u:Fin 2,zw q u > 0/\n u≠0:=by rcases Function.ne_iff.mp hφ0 with ⟨u,hu⟩;exact⟨u,c2 u,hu⟩
   rcases xT z3 z4 zB zC zD zI zh zf
       q hq_pmf n hex_u hφ_X with ⟨q',hq',hGe⟩
   rcases zP z3 z4 zB zC zD zI
     zh (_r xF) (_r xc) zf q' hq' with
     ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 1×Fin 2×Fin 3->E:=fun z=>if z.2.2=f1 (z.1,z.2.1) then za q' (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za q' (u,v):=(by simp[za,d]);simp[d,hm]
   exact hGe.trans (hq1d_le.trans (yJ f1 d hq1d_pmf j))
 have h5:∃ u:Fin 2,n u < 0:=by
   by_contra h;push Not at h;rcases Function.ne_iff.mp hφ0 with ⟨u1,hu1⟩;have e3:0 < n u1:=_Q (h u1) (_2 hu1)
   have h4:=_P (_U (c2 u1) e3)
     (_D (fun u _=>_p (_r (c2 u)) (h u)) (_S u1))
   linarith
 have h7:∃ v:Fin 2,m v < 0:=by
   by_contra h;push Not at h;rcases Function.ne_iff.mp hψ0 with ⟨v1,hv1⟩;have e3:0 < m v1:=_Q (h v1) (_2 hv1)
   have h4:=_P (_U (c3 v1) e3)
     (_D (fun v _=>_p (_r (c3 v)) (h v)) (_S v1))
   linarith
 let Sφ:Finset (Fin 2):=Finset.univ.filter (fun u=>n u < 0);let Sψ:Finset (Fin 2):=Finset.univ.filter (fun v=>m v < 0);have d9:Sφ.Nonempty:=(by rcases h5 with ⟨u,hu⟩;exact⟨u,G5.mpr ⟨_S u,hu⟩⟩);have e0:Sψ.Nonempty:=(by rcases h7 with ⟨v,hv⟩;exact⟨v,G5.mpr ⟨_S v,hv⟩⟩);rcases Finset.exists_min_image Sφ (fun u=>-(n u)⁻¹) d9 with ⟨u0,hu0_mem,hu0_min⟩
 rcases Finset.exists_min_image Sψ (fun v=>-(m v)⁻¹) e0 with ⟨v0,hv0_mem,hv0_min⟩;have b5:n u0 < 0:=(G5.mp hu0_mem).2;have c0:m v0 < 0:=(G5.mp hv0_mem).2;let ε1:E:=-(n u0)⁻¹;let ε2:E:=-(m v0)⁻¹;let r:E:=min ε1 ε2;have d1:0 < r:=lt_min (neg_pos.mpr (inv_lt_zero.mpr b5)) (neg_pos.mpr (inv_lt_zero.mpr c0))
 have h1φ:∀u:Fin 2,0<=1+r*n u:=fun u=>by
   by_cases hu:n u < 0
   . have hle:r<=-(n u)⁻¹:=(min_le_left _ _).trans (hu0_min u (G5.mpr ⟨_S u,hu⟩));have hmul:=G6 hle (_r hu);have hrhs:-(n u)⁻¹*n u=-1:=(by field_simp [ne_of_lt hu]);linarith
   . push Not at hu;linarith[_p (_r d1) hu]
 have h1ψ:∀v:Fin 2,0<=1+r*m v:=fun v=>by
   by_cases hv:m v < 0
   . have hle:r<=-(m v)⁻¹:=(min_le_right _ _).trans (hv0_min v (G5.mpr ⟨_S v,hv⟩));have hmul:=G6 hle (_r hv);have hrhs:-(m v)⁻¹*m v=-1:=(by field_simp [ne_of_lt hv]);linarith
   . push Not at hv;linarith[_p (_r d1) hv]
 rcases yA z3 z4 zB zC zD zI zh zf q hq_pmf n b8 r h1φ with
   ⟨hq1_pmf,hG1⟩
 rcases yA z4 z3 zD zI zB zC (1-zh) zf (ze q) (zr hq_pmf)
   m c1 r h1ψ with ⟨hq2_pmf,hG2⟩
 have h1VZ1:∀vz,0<=1+r*zJ z4 q n vz:=fun vz=>by
   by_cases h0:zt z4 q vz=0
   . simp[zJ,h0]
   . have d3:0 < zt z4 q vz:=_Q
       (_d fun u _=>_d fun x _=>_p (hq_pmf.1 _) (_r (zD _ _))) (_2 h0)
     have e2:0<=zt z4 (fun w=>q w*(1+r*n w.1)) vz:=_d fun u _=>_d fun x _=>_p (hq1_pmf.1 _) (_r (zD _ _))
     have c4:zt z4 (fun w=>q w*(1+r*n w.1)) vz=zt z4 q vz*(1+r*zJ z4 q n vz):=by
       simp only[zJ,h0,↓reduceIte];rw[A7,_V,<-_W,A4 (zt z4 q vz) r,_W,C1 _ h0,_j];simp only[zt,<-_g];refine _a rfl fun u _=>?_;rw[_i,_j,<-_g]
       refine _a rfl fun x _=>by ring
     rw[c4]at e2;exact _9 e2 d3
 have h1VZ2:∀uy,0<=1+r*zJ z3 (ze q) m uy:=fun uy=>by
   by_cases h0:zt z3 (ze q) uy=0
   . simp[zJ,h0]
   . have d3:0 < zt z3 (ze q) uy:=_Q
       (_d fun v _=>_d fun x _=>_p ((zr hq_pmf).1 _) (_r (zB _ _))) (_2 h0)
     have e2:0<=zt z3 (fun w=>ze q w*(1+r*m w.1)) uy:=_d fun v _=>_d fun x _=>_p (hq2_pmf.1 _) (_r (zB _ _))
     have c4:zt z3 (fun w=>ze q w*(1+r*m w.1)) uy=zt z3 (ze q) uy*(1+r*zJ z3 (ze q) m uy):=by
       simp only[zJ,h0,↓reduceIte];rw[A7,_V,<-_W,A4 (zt z3 (ze q) uy) r,_W,C1 _ h0,_j];simp only[zt,<-_g];refine _a rfl fun v _=>?_;rw[_i,_j,<-_g]
       refine _a rfl fun x _=>by ring
     rw[c4]at e2;exact _9 e2 d3
 have hj1:=wG z4 zD q hq_pmf n r h1VZ1;have hj2:=wG z3 zB (ze q) (zr hq_pmf) m r h1VZ2;have b3:zO (ze q)=zO q:=(by ext x;simp[zO,ze];ring);have a1:zT z3 (ze q)=zx z3 q:=(by ext y;simp[zx,zT,b3]);have b4:zx z4 (ze q)=zT z4 q:=by ext z;simp[zx,zT,b3]
 have d7:∀y,xr z3 (ze q) m y=x5 z3 q n y:=fun y=>by
   dsimp [xr,x5];rw[a1];congr 1;simp only[zp,ze,_i]
   calc ∑v:Fin 2,∑u:Fin 2,∑x:Fin 3,q (u,v,x)*z3 x y*m v
       =∑x:Fin 3,(∑v:Fin 2,∑u:Fin 2,q (u,v,x)*m v)*z3 x y:=by
           rw[_a rfl fun v _=>_k,_k];refine _a rfl fun x _=>?_;simp only[_i]
           refine _a rfl fun v _=>_a rfl fun u _=>by ring
     _=∑x:Fin 3,(∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u)*z3 x y:=_a rfl fun x _=>by rw[a0 x]
     _=∑u:Fin 2,∑v:Fin 2,∑x:Fin 3,q (u,v,x)*z3 x y*n u:=by
           symm;rw[_a rfl fun u _=>_k,_k];refine _a rfl fun x _=>?_;simp only[_i]
           refine _a rfl fun u _=>_a rfl fun v _=>by ring
 have i2:∀z,x5 z4 (ze q) m z=xr z4 q n z:=fun z=>by
   dsimp [x5,xr];rw[b4];congr 1;simp only[zp,ze,_i]
   calc ∑v:Fin 2,∑u:Fin 2,∑x:Fin 3,q (u,v,x)*z4 x z*m v
       =∑x:Fin 3,(∑v:Fin 2,∑u:Fin 2,q (u,v,x)*m v)*z4 x z:=by
           rw[_a rfl fun v _=>_k,_k];refine _a rfl fun x _=>?_;simp only[_i]
           refine _a rfl fun v _=>_a rfl fun u _=>by ring
     _=∑x:Fin 3,(∑u:Fin 2,∑v:Fin 2,q (u,v,x)*n u)*z4 x z:=_a rfl fun x _=>by rw[a0 x]
     _=∑u:Fin 2,∑v:Fin 2,∑x:Fin 3,q (u,v,x)*z4 x z*n u:=by
           symm;rw[_a rfl fun u _=>_k,_k];refine _a rfl fun x _=>?_;simp only[_i]
           refine _a rfl fun u _=>_a rfl fun v _=>by ring
 have hG1_le:xH z3 z4 zh zf (fun z=>q z*(1+r*n z.1))<=xH z3 z4 zh zf q:=hq_max ⟨hq1_pmf,fun u v=>by dsimp;rw[hq_miss u v,B2]⟩
 have hG2_le:xH z4 z3 (1-zh) zf (fun z=>ze q z*(1+r*m z.1))<=xH z3 z4 zh zf q:=by
   have h1:=zZ z4 z3 (1-zh) zf (fun z=>ze q z*(1+r*m z.1));simp only[D9]at h1;rw[<-h1]
   exact hq_max ⟨zr hq2_pmf,fun u v=>by dsimp [ze];rw[hq_miss u v,B2]⟩
 rw[j1,B3,B4]at hG1;rw[j2,B3,B4,zZ,a1,b4]at hG2;simp_rw[d7,i2]at hG2;rw[a1]at hj2;simp_rw[d7]at hj2;have hα0:=xF;have hα1:=xc;have h9:xH z3 z4 zh zf (fun z=>q z*(1+r*n z.1))=xH z3 z4 zh zf q:=by nlinarith
 have i1:xH z4 z3 (1-zh) zf (fun z=>ze q z*(1+r*m z.1))=xH z3 z4 zh zf q:=by nlinarith
 rcases min_cases ε1 ε2 with ⟨hε_eq,_⟩ | ⟨hε_eq,_⟩
 . have e1:1+r*n u0=0:=(by dsimp [r];rw[hε_eq];dsimp [ε1];field_simp [ne_of_lt b5];ring);have hmU0:zw (fun z=>q z*(1+r*n z.1)) u0=0:=(by simp only[zw,e1,B3,_E]);rcases x9 z3 z4 zh zf (fun z=>q z*(1+r*n z.1)) hq1_pmf u0 hmU0 with ⟨hq',heq'⟩
   rw[<-h9,<-heq']
   rcases zP z3 z4 zB zC zD zI
     zh (_r hα0) (_r hα1) zf (xI (fun z=>q z*(1+r*n z.1)) u0) hq' with ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 1×Fin 2×Fin 3->E:=fun z=>
     if z.2.2=f1 (z.1,z.2.1) then za (xI (fun z=>q z*(1+r*n z.1)) u0) (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za (xI (fun z=>q z*(1+r*n z.1)) u0) (u,v):=(by simp[za,d]);simp[d,hm]
   exact hq1d_le.trans (yJ f1 d hq1d_pmf j)
 . have e1:1+r*m v0=0:=(by dsimp [r];rw[hε_eq];dsimp [ε2];field_simp [ne_of_lt c0];ring);have hmV0:zw (fun z=>ze q z*(1+r*m z.1)) v0=0:=(by simp only[zw,e1,B3,_E]);rcases x9 z4 z3 (1-zh) zf (fun z=>ze q z*(1+r*m z.1)) hq2_pmf v0 hmV0 with ⟨hq',heq'⟩
   have b0:xH z3 z4 zh zf (ze (xI (fun z=>ze q z*(1+r*m z.1)) v0))=xH z3 z4 zh zf q:=by have h1:=zZ z4 z3 (1-zh) zf (xI (fun z=>ze q z*(1+r*m z.1)) v0);simp only[D9]at h1;rw[h1,heq',i1]
   rw[<-b0]
   rcases zP z3 z4 zB zC zD zI
     zh (_r hα0) (_r hα1) zf (ze (xI (fun z=>ze q z*(1+r*m z.1)) v0))
     (zr hq') with ⟨f1,hq1d_pmf,hq1d_le⟩
   let d:Fin 2×Fin 1×Fin 3->E:=fun z=>
     if z.2.2=f1 (z.1,z.2.1) then za (ze (xI (fun z=>ze q z*(1+r*m z.1)) v0)) (z.1,z.2.1) else 0
   have j:∀u v x,d (u,v,x)=if x=f1 (u,v) then za d (u,v) else 0:=fun u v x=>by
     have hm:za d (u,v)=za (ze (xI (fun z=>ze q z*(1+r*m z.1)) v0)) (u,v):=(by simp[za,d]);simp[d,hm]
   exact hq1d_le.trans (yK f1 d hq1d_pmf j)
lemma zy {p:Fin 4->E} (d:zj p):zj ![p 2,p 3,p 0,p 1]:=by
 refine⟨fun i=>by fin_cases i <;> simp[d.1],?_⟩
 have h:=d.2;simp only[_B,C8,C9,Matrix.cons_val]at h ⊢;linarith
lemma zz {p:Fin 4->E} (d:zj p):zj ![p 1,p 0,p 3,p 2]:=by
 refine⟨fun i=>by fin_cases i <;> simp[d.1],?_⟩
 have h:=d.2;simp only[_B,C8,C9,Matrix.cons_val]at h ⊢;linarith
lemma ty (j:∀p:Fin 4->E,zj p->xm 0 1 2 1 p<=-10647120/10^7) (m:∀p:Fin 4->E,zj p->xm 0 1 2 2 p<=-10647120/10^7) (h:∀p:Fin 4->E,zj p->xm 0 1 1 2 p<=-10647120/10^7) (q:∀p:Fin 4->E,zj p->xm 0 2 2 1 p<=-10647120/10^7) (e:∀p:Fin 4->E,zj p->xm 0 0 1 2 p<=-10647120/10^7) (g:∀p:Fin 4->E,zj p->xm 0 1 0 2 p<=-10647120/10^7) (o:∀p:Fin 4->E,zj p->xm 0 2 1 2 p<=-10647120/10^7) (n:∀p:Fin 4->E,zj p->xm 0 2 1 1 p<=-10647120/10^7) (i:∀p:Fin 4->E,zj p->xm 0 1 2 0 p<=-10647120/10^7) (f0 f1 f2 f3:Fin 3) (p:Fin 4->E) (d:zj p):xm f0 f1 f2 f3 p<=-10647120/10^7:=
 match f0,f1,f2,f3 with
 | 0,0,0,0=>z5 0 0 0 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,0,1=>z5 0 0 0 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,0,2=>z5 0 0 0 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,1,0=>z5 0 0 1 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,1,1=>z5 0 0 1 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,1,2=>e p d
 | 0,0,2,0=>z5 0 0 2 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,0,2,1=>by rw[xh];exact e _ (zz d)
 | 0,0,2,2=>z5 0 0 2 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,1,0,0=>z5 0 1 0 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,1,0,1=>z5 0 1 0 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,1,0,2=>g p d
 | 0,1,1,0=>z5 0 1 1 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,1,1,1=>z5 0 1 1 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 0,1,1,2=>h p d
 | 0,1,2,0=>i p d
 | 0,1,2,1=>j p d
 | 0,1,2,2=>m p d
 | 0,2,0,0=>z5 0 2 0 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,2,0,1=>by rw[xg];exact g _ (zy d)
 | 0,2,0,2=>z5 0 2 0 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,2,1,0=>by rw[xg,xh];exact i _ (zz (zy d))
 | 0,2,1,1=>n p d
 | 0,2,1,2=>o p d
 | 0,2,2,0=>z5 0 2 2 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 0,2,2,1=>q p d
 | 0,2,2,2=>z5 0 2 2 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 1,0,0,0=>z5 1 0 0 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,0,0,1=>z5 1 0 0 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,0,0,2=>by rw[xh];exact i _ (zz d)
 | 1,0,1,0=>z5 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,0,1,1=>z5 1 0 1 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,0,1,2=>by rw[xh];exact j _ (zz d)
 | 1,0,2,0=>by rw[xh];exact g _ (zz d)
 | 1,0,2,1=>by rw[xh];exact h _ (zz d)
 | 1,0,2,2=>by rw[xh];exact m _ (zz d)
 | 1,1,0,0=>z5 1 1 0 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,0,1=>z5 1 1 0 1 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,0,2=>by rw[xg];exact n _ (zy d)
 | 1,1,1,0=>z5 1 1 1 0 2 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,1,1=>z5 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,1,2=>z5 1 1 1 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,2,0=>by rw[xg,xh];exact n _ (zz (zy d))
 | 1,1,2,1=>z5 1 1 2 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,1,2,2=>z5 1 1 2 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,2,0,0=>by rw[xg];exact e _ (zy d)
 | 1,2,0,1=>by rw[xg];exact h _ (zy d)
 | 1,2,0,2=>by rw[xg];exact o _ (zy d)
 | 1,2,1,0=>by rw[xg,xh];exact j _ (zz (zy d))
 | 1,2,1,1=>z5 1 2 1 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,2,1,2=>z5 1 2 1 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,2,2,0=>by rw[xg,xh];exact q _ (zz (zy d))
 | 1,2,2,1=>z5 1 2 2 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 1,2,2,2=>z5 1 2 2 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,0,0,0=>z5 2 0 0 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,0,0,1=>by rw[xg];exact i _ (zy d)
 | 2,0,0,2=>z5 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,0,1,0=>by rw[xg,xh];exact g _ (zz (zy d))
 | 2,0,1,1=>by rw[xh];exact n _ (zz d)
 | 2,0,1,2=>by rw[xh];exact q _ (zz d)
 | 2,0,2,0=>z5 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,0,2,1=>by rw[xh];exact o _ (zz d)
 | 2,0,2,2=>z5 2 0 2 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,1,0,0=>by rw[xg,xh];exact e _ (zz (zy d))
 | 2,1,0,1=>by rw[xg];exact j _ (zy d)
 | 2,1,0,2=>by rw[xg];exact q _ (zy d)
 | 2,1,1,0=>by rw[xg,xh];exact h _ (zz (zy d))
 | 2,1,1,1=>z5 2 1 1 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,1,1,2=>z5 2 1 1 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,1,2,0=>by rw[xg,xh];exact o _ (zz (zy d))
 | 2,1,2,1=>z5 2 1 2 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,1,2,2=>z5 2 1 2 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,0,0=>z5 2 2 0 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,0,1=>by rw[xg];exact m _ (zy d)
 | 2,2,0,2=>z5 2 2 0 2 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,1,0=>by rw[xg,xh];exact m _ (zz (zy d))
 | 2,2,1,1=>z5 2 2 1 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,1,2=>z5 2 2 1 2 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,2,0=>z5 2 2 2 0 1 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,2,1=>z5 2 2 2 1 0 (by decide) (by decide) (by decide) (by decide) p d
 | 2,2,2,2=>z5 2 2 2 2 0 (by decide) (by decide) (by decide) (by decide) p d
theorem q4 (q:∀p:Fin 4->E,zj p->xm 0 1 2 1 p<=-10647120/10^7) (r:∀p:Fin 4->E,zj p->xm 0 1 2 2 p<=-10647120/10^7) (n:∀p:Fin 4->E,zj p->xm 0 1 1 2 p<=-10647120/10^7) (a0:∀p:Fin 4->E,zj p->xm 0 2 2 1 p<=-10647120/10^7) (j:∀p:Fin 4->E,zj p->xm 0 0 1 2 p<=-10647120/10^7) (m:∀p:Fin 4->E,zj p->xm 0 1 0 2 p<=-10647120/10^7) (z:∀p:Fin 4->E,zj p->xm 0 2 1 2 p<=-10647120/10^7) (y:∀p:Fin 4->E,zj p->xm 0 2 1 1 p<=-10647120/10^7) (o:∀p:Fin 4->E,zj p->xm 0 1 2 0 p<=-10647120/10^7):∀(d e:ℕ) (f:Fin d×Fin e->Fin 3) (g:Fin d×Fin e×Fin 3->E),1<=d->1<=e->d+e<=4->zj g-> (∀u v x,g (u,v,x)=if x=f (u,v) then za g (u,v) else 0)-> xH z3 z4 zh zf g<=-10647120/10^7:=by
 intro d e f g hkU hkV hsum hq' hdet;have h:d=1\/e=1\/(d=2/\e=2):=by omega
 rcases h with rfl | rfl | ⟨rfl,rfl⟩
 . exact yJ f g hq' hdet
 . exact yK f g hq' hdet
 . rw[uW f g hdet]
   have hp:zj ![za g (0,0),za g (0,1),za g (1,0),za g (1,1)]:=by
     refine⟨fun i=>match i with
       | 0=>by simp only[C8,za];exact _d fun x _=>hq'.1 (0,0,x)
       | 1=>by simp only[C9,C8,za];exact _d fun x _=>hq'.1 (0,1,x)
       | 2=>by simp only[Matrix.cons_val,za];exact _d fun x _=>hq'.1 (1,0,x)
       | 3=>by simp only[Matrix.cons_val,za];exact _d fun x _=>hq'.1 (1,1,x),?_⟩
     have h2:=hq'.2;rw[_b]at h2;simp_rw[_b]at h2;simp only[Fin.sum_univ_two,_B,za,C8,C9,Matrix.cons_val]at h2 ⊢;linarith
   exact ty q r n a0 j m z y o
     (f (0,0)) (f (0,1)) (f (1,0)) (f (1,1)) _ hp
end
end Nb
end
set_option maxHeartbeats 3000000 in
section
namespace Nc
open N4 N5 N8 N9
open Na Nb
def xz (m d:ℕ):ℤ×ℤ:=
 let r:=xs (d/m);let n:=m*2^r;let (e,a):=if n < d then (r+1,n*2) else (r,n);let j:=min 127 ((128*(a-d))/d);let i:=257+2*j;let v:ℤ:=(256*a:ℤ)-(i*d:ℤ);let y:ℤ:=(i*d:ℤ);let h:=zH (S9*v) y;let g:=zv (S9*v) y;let q:=h-zv (h*h) (2*S9)+zH (h*h*h) (3*S9*S9)-1;let o:=g-zH (g*g) (2*S9)+zv (g*g*g) (3*S9*S9)+1;let u:ℤ:=(e:ℤ)
 (ya j+q-u*uO,yl j+o-u*uP)
structure yi where
 ok:Bool
 q0Hi:ℤ
 gLo0:ℤ
 gLo1:ℤ
 gLo2:ℤ
 gHi0:ℤ
 gHi1:ℤ
 gHi2:ℤ
 h00:ℤ
 h01:ℤ
 h02:ℤ
 h11:ℤ
 h12:ℤ
 h22:ℤ
 t000:ℤ
 t001:ℤ
 t002:ℤ
 t011:ℤ
 t012:ℤ
 t022:ℤ
 t111:ℤ
 t112:ℤ
 t122:ℤ
 t222:ℤ
 rem4Hi:ℤ
def D17:ℤ:=100000000000000000
def oD:ℤ:=100000000000000000000000000000
def nC:ℤ:=10000000000000000000000000000000000000000000000
def nD:ℤ:=1000000000000000000000000000000000000000000000000000000000000000
def yj (x:ℤ):ℤ:=if x < 0 then -x else x
def uT (e d a0 wN z:ℕ) (u0 u1 u2:ℤ) (isPos:Bool) (acc:yi):yi:=
 let (lLo,lHi):=xz e d;let r:=zH (-(e:ℤ)*lHi) (d:ℤ);let q:=zv (-(e:ℤ)*lLo) (d:ℤ);let v:=-lHi-S9;let u:=-lLo-S9;let j:ℤ:=(wN:ℤ);let h:ℤ:=if isPos then 1 else -1;let y:=if isPos then zv (j*q) (z9:ℤ) else zv (-j*r) (z9:ℤ)
 let gB (uk:ℤ):ℤ×ℤ:=
   let p1:=h*j*v*uk;let p2:=h*j*u*uk
   (zH (min p1 p2) oD,zv (max p1 p2) oD)
 let (dgL0,dgH0):=gB u0;let (dgL1,dgH1):=gB u1;let (dgL2,dgH2):=gB u2;let n:ℤ:=(e:ℤ)*nC;let hC:=-h*j*(d:ℤ)*S9;let m (ui uj:ℤ):ℤ:=Int.tdiv (hC*ui*uj) n;let o:ℤ:=6*(e:ℤ)*(e:ℤ)*nD;let tC:=h*j*(d:ℤ)*(d:ℤ)*S9;let g (ui uj uk:ℤ):ℤ:=Int.tdiv (tC*ui*uj*uk) o
 let i:ℤ:=
   if isPos then 0
   else zv (j*(z:ℤ)^4*S9) (12*(z9:ℤ)*(d:ℤ)*(a0:ℤ)^3)
 { ok:=true
   q0Hi:=acc.q0Hi+y
   gLo0:=acc.gLo0+dgL0,gLo1:=acc.gLo1+dgL1,gLo2:=acc.gLo2+dgL2
   gHi0:=acc.gHi0+dgH0,gHi1:=acc.gHi1+dgH1,gHi2:=acc.gHi2+dgH2
   h00:=acc.h00+m u0 u0,h01:=acc.h01+m u0 u1,h02:=acc.h02+m u0 u2
   h11:=acc.h11+m u1 u1,h12:=acc.h12+m u1 u2,h22:=acc.h22+m u2 u2
   t000:=acc.t000+g u0 u0 u0,t001:=acc.t001+g u0 u0 u1,t002:=acc.t002+g u0 u0 u2
   t011:=acc.t011+g u0 u1 u1,t012:=acc.t012+g u0 u1 u2,t022:=acc.t022+g u0 u2 u2
   t111:=acc.t111+g u1 u1 u1,t112:=acc.t112+g u1 u1 u2,t122:=acc.t122+g u1 u2 u2
   t222:=acc.t222+g u2 u2 u2
   rem4Hi:=acc.rem4Hi+i }
def vV (m n o q r u v Dbox:ℕ) (wN g h i j:ℕ) (isPos:Bool) (acc:yi):yi:=
 if !acc.ok then acc
 else
   let e:ℕ:=m*g+n*h+o*i+q*j;let y:ℕ:=100000000*Dbox*z9;let u0:ℤ:=-98688*(g:ℤ)+9698*(h:ℤ)+12908*(i:ℤ)+76082*(j:ℤ);let u1:ℤ:=16054*(g:ℤ)+67442*(h:ℤ)+72068*(i:ℤ)-155564*(j:ℤ);let u2:ℤ:=1717*(g:ℤ)-73195*(h:ℤ)+68114*(i:ℤ)+3364*(j:ℤ);let d:ℕ:=1000*((yj u0).toNat*r+(yj u1).toNat*u+(yj u2).toNat*v)
   if e<=d then { acc with ok:=false }
   else uT e y (e-d) wN d u0 u1 u2 isPos acc
def xt (acc:yi) (a3 b0 b1 Dbox:ℕ) (r v:ℤ):Bool:=
 let g0:=zH (acc.gLo0+acc.gHi0) 2;let g1:=zH (acc.gLo1+acc.gHi1) 2;let g2:=zH (acc.gLo2+acc.gHi2) 2;let h:=v-acc.h00;let d:=-acc.h01;let g:=-acc.h02;let i:=v-acc.h11;let e:=-acc.h12;let m:=v-acc.h22
 if h<=0 then false
 else
   let d1:=h*i-d*d
   if d1<=0 then false
   else
     let j:=h*(i*m-e*e)-d*(d*m-e*g)+g*(d*e-i*g)
     if j<=0 then false
     else
       let y:=i*m-e*e;let n:=-(d*m-e*g);let o:=d*e-i*g;let z:=h*m-g*g;let q:=-(h*e-d*g);let a0:=h*i-d*d;let D:ℤ:=(Dbox:ℤ);let r0:ℤ:=(a3:ℤ);let r1:ℤ:=(b0:ℤ);let r2:ℤ:=(b1:ℤ);let s0:=max (-r0) (min r0 (zH ((y*g0+n*g1+o*g2)*D) j));let s1:=max (-r1) (min r1 (zH ((n*g0+z*g1+q*g2)*D) j));let s2:=max (-r2) (min r2 (zH ((o*g0+q*g1+a0*g2)*D) j));let Ms0:=h*s0+d*s1+g*s2;let Ms1:=d*s0+i*s1+e*s2;let Ms2:=g*s0+e*s1+m*s2;let D2:=D*D;let a2:=zv (s0*Ms0+s1*Ms1+s2*Ms2) (2*D2);let u:=zv (yj (g0*D-Ms0)*r0) D2+zv (yj (g1*D-Ms1)*r1) D2+zv (yj (g2*D-Ms2)*r2) D2;let a1:=zv (v*(r0*r0+r1*r1+r2*r2)) (2*D2);decide (acc.q0Hi+a2+u+a1+r<=zs)
def tT (h i j m n o q Dbox:ℕ) (e:yi):yi:=
 let d:=vV h i j m n o q Dbox;let g:=z9-xM
 e
   |> d g (zW 0 0) (zW 1 0) (zW 2 0) (zW 0 0) true
   |> d g (zW 0 1) (zW 1 1) (zW 2 1) (zW 0 1) true
   |> d g (zW 0 2) (zW 1 2) (zW 2 2) (zW 0 2) true
   |> d xM (zX 0 0) (zX 1 0) (zX 2 0) (zX 0 0) true
   |> d xM (zX 0 1) (zX 1 1) (zX 2 1) (zX 0 1) true
   |> d xM (zX 0 2) (zX 1 2) (zX 2 2) (zX 0 2) true
   |> d z9 z9 0 0 0 true
   |> d z9 0 z9 0 0 true
   |> d z9 0 0 z9 0 true
   |> d z9 0 0 0 z9 true
   |> d z9 (zW 0 0) (zW 1 0) 0 0 false
   |> d z9 (zW 0 1) (zW 1 1) 0 0 false
   |> d z9 (zW 0 2) (zW 1 2) 0 0 false
   |> d z9 0 0 (zW 2 0) (zW 0 0) false
   |> d z9 0 0 (zW 2 1) (zW 0 1) false
   |> d z9 0 0 (zW 2 2) (zW 0 2) false
   |> d z9 (zX 0 0) 0 (zX 2 0) 0 false
   |> d z9 (zX 0 1) 0 (zX 2 1) 0 false
   |> d z9 (zX 0 2) 0 (zX 2 2) 0 false
   |> d z9 0 (zX 1 0) 0 (zX 0 0) false
   |> d z9 0 (zX 1 1) 0 (zX 0 1) false
   |> d z9 0 (zX 1 2) 0 (zX 0 2) false
def tZ (acc:yi) (j m n Dbox:ℕ):ℤ:=
 let D:ℤ:=(Dbox:ℤ);let r0:ℤ:=(j:ℤ);let r1:ℤ:=(m:ℤ);let r2:ℤ:=(n:ℤ);let d (q o:ℤ):ℤ:=let i:=zH (q+o) 2;max (o-i) (i-q);let g:=zv (d acc.gLo0 acc.gHi0*r0) D+zv (d acc.gLo1 acc.gHi1*r1) D+zv (d acc.gLo2 acc.gHi2*r2) D;let r:=r0+r1+r2;let h:=zv (22*r*r) (2*D*D);let D3:=D*D*D;let e:=zv ((yj acc.t000+22)*r0*r0*r0) D3+3*zv ((yj acc.t001+22)*r0*r0*r1) D3+3*zv ((yj acc.t002+22)*r0*r0*r2) D3+3*zv ((yj acc.t011+22)*r0*r1*r1) D3+6*zv ((yj acc.t012+22)*r0*r1*r2) D3+3*zv ((yj acc.t022+22)*r0*r2*r2) D3+zv ((yj acc.t111+22)*r1*r1*r1) D3+3*zv ((yj acc.t112+22)*r1*r1*r2) D3+3*zv ((yj acc.t122+22)*r1*r2*r2) D3+zv ((yj acc.t222+22)*r2*r2*r2) D3
 g+h+e+acc.rem4Hi
def vn (o q r:ℤ) (e g h Dbox:ℕ):Bool:=
 let D:ℤ:=(Dbox:ℤ);let u:ℤ:=1350213*D+1000*(-98688*o+16054*q+1717*r);let j:ℤ:=17256309*D+1000*(9698*o+67442*q-73195*r);let m:ℤ:=12293208*D+1000*(12908*o+72068*q+68114*r);let v:ℤ:=69100270*D+1000*(76082*o-155564*q+3364*r)
 if u<=0\/j<=0\/m<=0\/v<=0 then false
 else
   let a1:=u.toNat;let a2:=j.toNat;let a3:=m.toNat;let b0:=v.toNat;let n:=zv ((j*aN 1+m*aN 2)*S9) (100000000*D*(z9:ℤ));let y:ℤ:=9698*aN 1+12908*aN 2;let z:ℤ:=67442*aN 1+72068*aN 2;let a0:ℤ:=-73195*aN 1+68114*aN 2
   let i:yi:=
     { ok:=true,q0Hi:=n
       gLo0:=zH (y*S9) 100000000000000000,gLo1:=zH (z*S9) 100000000000000000,gLo2:=zH (a0*S9) 100000000000000000
       gHi0:=zv (y*S9) 100000000000000000,gHi1:=zv (z*S9) 100000000000000000,gHi2:=zv (a0*S9) 100000000000000000
       h00:=0,h01:=0,h02:=0,h11:=0,h12:=0,h22:=0
       t000:=0,t001:=0,t002:=0,t011:=0,t012:=0,t022:=0,t111:=0,t112:=0,t122:=0,t222:=0
       rem4Hi:=0 }
   let acc:=tT a1 a2 a3 b0 e g h Dbox i
   if !acc.ok then false
   else
     let d:=tZ acc e g h Dbox
     xt acc e g h Dbox d 0 ||
     xt acc e g h Dbox d 250000000 ||
     xt acc e g h Dbox d 1000000000 ||
     xt acc e g h Dbox d 5000000000 ||
     xt acc e g h Dbox d 25000000000
def qY (d:List ℕ×ℕ×ℕ):Option (ℕ×(List ℕ×ℕ×ℕ)):=
 let (ws,w,idx):=d
 if idx < 128 then some ((w/4^idx) % 4,(ws,w,idx+1))
 else match ws with
   | []=>none
   | w' :: rest=>some (w' % 4,(rest,w',1))
def zu:ℕ->ℤ->ℤ->ℤ->ℕ->ℕ->ℕ->ℕ->(List ℕ×ℕ×ℕ)->Option (List ℕ×ℕ×ℕ)
 | 0,_,_,_,_,_,_,_,_=>none
 | fuel+1,yc0,yc1,yc2,d,e,g,Dbox,st=>
   match qY st with
   | none=>none
   | some (op,st1)=>
     if op==3 then
       if vn yc0 yc1 yc2 d e g Dbox then some st1 else none
     else
       let D2:=2*Dbox
       if op==0 then
         match zu fuel (2*yc0-(d:ℤ)) (2*yc1) (2*yc2) d (2*e) (2*g) D2 st1 with
         | none=>none
         | some st2=>zu fuel (2*yc0+(d:ℤ)) (2*yc1) (2*yc2) d (2*e) (2*g) D2 st2
       else if op==1 then
         match zu fuel (2*yc0) (2*yc1-(e:ℤ)) (2*yc2) (2*d) e (2*g) D2 st1 with
         | none=>none
         | some st2=>zu fuel (2*yc0) (2*yc1+(e:ℤ)) (2*yc2) (2*d) e (2*g) D2 st2
       else
         match zu fuel (2*yc0) (2*yc1) (2*yc2-(g:ℤ)) (2*d) (2*e) g D2 st1 with
         | none=>none
         | some st2=>zu fuel (2*yc0) (2*yc1) (2*yc2+(g:ℤ)) (2*d) (2*e) g D2 st2
noncomputable section
def wL (d e g:E):Fin 4->E
 | 0=>(1350213:E)/100000000+(-98688/100000)*d+(16054/100000)*e+(1717/100000)*g
 | 1=>(17256309:E)/100000000+(9698/100000)*d+(67442/100000)*e+(-73195/100000)*g
 | 2=>(12293208:E)/100000000+(12908/100000)*d+(72068/100000)*e+(68114/100000)*g
 | 3=>(69100270:E)/100000000+(76082/100000)*d+(-155564/100000)*e+(3364/100000)*g
lemma q5 (x:ℤ):((yj x:ℤ):E)=|(x:E)|:=by
 unfold yj;split_ifs with h
 . push_cast;exact (abs_of_neg (Int.cast_lt_zero.mpr h)).symm
 . exact (abs_of_nonneg (by exact_mod_cast (by omega:(0:ℤ)<=x))).symm
lemma vq (x:ℤ):(((yj x).toNat:ℕ):E)=|(x:E)|:=by
 rw[<-Int.cast_natCast,G1 (by unfold yj;split_ifs <;> omega),q5]
lemma qf {a b:ℤ} (e:(0:ℤ) < b):
   |(a:E)/(b:E)-((Int.tdiv a b:ℤ):E)|<=1:=by
 have d:(0:E) < b:=Int.cast_pos.mpr e;have i:(b:E)*(Int.tdiv a b:ℤ)+(Int.tmod a b:ℤ)=a:=by exact_mod_cast Int.mul_tdiv_add_tmod a b
 rw[show (a:E)/b-(Int.tdiv a b:ℤ)=(Int.tmod a b:ℤ)/b by field_simp [d.ne'];linarith,abs_div,E2 d,div_le_one d,abs_le]
 have g:=Int.tmod_lt_of_pos a e;have h:=Int.tmod_lt_of_pos (-a) e;rw[Int.neg_tmod]at h
 exact⟨by exact_mod_cast (by omega:-b<=Int.tmod a b),by exact_mod_cast g.le⟩
lemma wT {g d:ℕ} (i:0 < g) (y:g < d):xz g d=zF g d:=by
 have o:0 < d:=B7 i y;have a2:=wg (Nat.div_pos y.le i);set r:=xs (d/g);have b4:g*2^r<=d:=(_3 g a2.1).trans (Nat.mul_div_le d g)
 have b5:d < g*2^(r+1):=_P (by have:=Nat.lt_mul_div_succ d i;linarith) (_3 g a2.2)
 have a0:=tN i o;unfold xz zF;rcases hs:vK g d with ⟨sk,u,d'⟩;rw[hs]at a0;rcases a0 with ⟨_,hd'a',ha'2d',heq⟩;set e:ℕ:=if g*2^r < d then r+1 else r;set a:ℕ:=if g*2^r < d then g*2^r*2 else g*2^r;have n:a=g*2^e:=by dsimp only[a,e];split_ifs;(rw[E5];ring);rfl
 have b0:d<=a:=by dsimp only[a];split_ifs;(have:g*2^(r+1)=g*2^r*2:=by rw[E5];ring);omega;omega
 have v:a < 2*d:=by dsimp only[a];split_ifs <;> omega
 have b1:Nat.log2 g<=Nat.log2 d:=by
   by_contra h
   have:=Nat.log2_self_le (Nat.ne_of_gt i);have:d < 2^(Nat.log2 d+1):=Nat.lt_log2_self
   have:=Nat.pow_le_pow_right (by norm_num:1<=2) (by omega:Nat.log2 d+1<=Nat.log2 g);omega
 have j:d'=d:=(by unfold vK at hs;rw[_X b1]at hs;dsimp only at hs;split_ifs at hs <;> simp_all);rw[j]at heq hd'a' ha'2d'
 have q:(u:E)*(2:E)^sk=(a:E)*(2:E)^(-(e:ℤ)):=by
   have h1:(g:E)=(u:E)*(2:E)^sk:=by
     have:=_u (·*(d:E)) heq;field_simp [G0.mpr o.ne']at this ⊢;linarith
   have h2:(g:E)=(a:E)*(2:E)^(-(e:ℤ)):=by
     rw[n,zpow_neg,zpow_natCast];push_cast;field_simp [show (2:E)^e≠0 by positivity]
   linarith
 have a1:sk=-(e:ℤ):=by
   have m:(0:E) < u:=C3.mpr (_P o hd'a')
   have h1:(2:E)^(sk+(e:ℤ))=(a:E)/u:=by
     have z:=_u (·*(2:E)^(e:ℤ)) q
     rw[_W,_W,<-zpow_add₀ (by norm_num),<-zpow_add₀ (by norm_num),neg_add_cancel,zpow_zero,_V]at z
     field_simp [m.ne'];linarith
   have b3:(1/2:E) < (a:E)/u:=by
     rw[div_lt_div_iff₀ (by norm_num) m]
     have:(u:E) < 2*d:=by exact_mod_cast ha'2d'
     have:(d:E)<=a:=by exact_mod_cast b0
     linarith
   have b2:(a:E)/u < 2:=by
     rw[div_lt_iff₀ m]
     have:(a:E) < 2*d:=by exact_mod_cast v
     have:(d:E)<=u:=by exact_mod_cast hd'a'
     linarith
   by_contra hne
   rcases lt_or_gt_of_ne (show sk+(e:ℤ)≠0 by omega) with h | h
   . have hz:=zpow_le_zpow_right₀ (by norm_num:(1:E)<=2) (by omega:sk+(e:ℤ)<=-1);norm_num at hz;linarith
   . have hz:=zpow_le_zpow_right₀ (by norm_num:(1:E)<=2) (by omega:(1:ℤ)<=sk+(e:ℤ));norm_num at hz;linarith
 have a3:u=a:=by rw[a1]at q;exact_mod_cast mul_right_cancel₀ (by positivity:(2:E)^(-(e:ℤ))≠0) q
 have he:0 < e:=by by_contra h;rw[show e=0 by omega,pow_zero,_V]at n;omega
 rw[j,a3,a1];dsimp only;rw[_Y (by omega:¬ (0<=-(e:ℤ))),neg_neg];dsimp only[e,a];split_ifs <;> rfl
lemma uC {d e:ℕ} (g:0 < d) (h:d < e):((xz d e).1:E)/(S9:E)<=log ((d:E)/(e:E))/\log ((d:E)/(e:E))<=((xz d e).2:E)/(S9:E):=by rw[wT g h];exact w4 g (B7 g h)
lemma wn {c x:E} (g:0 < c) (e:0 < x):C5 (fun y=>-y*log y-(-c*log c+(-log c-1)*(y-c) - (1/(2*c))*(y-c)^2+(1/(6*c^2))*(y-c)^3)) ((-log x-1)-(-log c-1-(1/c)*(x-c)+(1/(2*c^2))*(x-c)^2)) x/\C5 (fun y=>(-log y-1)-(-log c-1-(1/c)*(y-c)+(1/(2*c^2))*(y-c)^2)) (-(1/x)-(-(1/c)+(1/c^2)*(x-c))) x:=by
 have d:C5 (fun y=>y-c) 1 x:=(hasDerivAt_id' x).sub_const c
 refine⟨(((hasDerivAt_id' x).neg.mul (Real.hasDerivAt_log e.ne')).congr_deriv (by simp only[Pi.neg_apply];field_simp [e.ne'];ring)).sub
   (((((D1 x _).add (d.const_mul _)).sub ((d.pow 2).const_mul _)).add ((d.pow 3).const_mul _)).congr_deriv
     (by field_simp [g.ne'];ring)),(((Real.hasDerivAt_log e.ne').neg.sub_const 1).congr_deriv (by rw[one_div])).sub
   ((((D1 x _).sub (d.const_mul _)).add ((d.pow 2).const_mul _)).congr_deriv
     (by field_simp [g.ne'];ring))⟩
lemma wx {f f' f'':E->E} {I:Set E} {c t:E} (j:Convex E I) (h:c ∈ I) (n:t ∈ I) (r:f c=0) (m:f' c=0) (i:∀x ∈ I,C5 f (f' x) x) (e:∀x ∈ I,C5 f' (f'' x) x) (o:∀x ∈ I,0<=f'' x):0<=f t:=by
 have g:MonotoneOn f' I:=monotoneOn_of_hasDerivWithinAt_nonneg j
   (fun x hx=>(e x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(e x (D3 hx)).hasDerivWithinAt)
   (fun x hx=>o x (D3 hx))
 rcases le_total t c with htc | hct
 . have d:Set.Icc t c ⊆ I:=j.ordConnected.out n h
   have q:=antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t c)
     (fun x hx=>(i x (d hx)).continuousAt.continuousWithinAt)
     (fun x hx=>(i x (d (D3 hx))).hasDerivWithinAt)
     (fun x hx=>by have:=g (d (D3 hx)) h (D3 hx).2;linarith)
   linarith[q ⟨E4 t,htc⟩ ⟨htc,E4 c⟩ htc]
 . have d:Set.Icc c t ⊆ I:=j.ordConnected.out h n
   have u:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c t)
     (fun x hx=>(i x (d hx)).continuousAt.continuousWithinAt)
     (fun x hx=>(i x (d (D3 hx))).hasDerivWithinAt)
     (fun x hx=>by have:=g h (d (D3 hx)) (D3 hx).1;linarith)
   linarith[u ⟨E4 c,hct⟩ ⟨hct,E4 t⟩ hct]
lemma uK {c t:E} (d:0 < c) (g:0 < t):-t*log t<=-c*log c+(-log c-1)*(t-c) - (1/(2*c))*(t-c)^2+(1/(6*c^2))*(t-c)^3:=by
 have h:=wx (I:=Set.Ioi 0) (c:=c) (t:=t)
   (f:=fun x=>-(-x*log x-(-c*log c+(-log c-1)*(x-c)
     - (1/(2*c))*(x-c)^2+(1/(6*c^2))*(x-c)^3)))
   (f':=fun x=>-((-log x-1)-(-log c-1-(1/c)*(x-c)+(1/(2*c^2))*(x-c)^2)))
   (f'':=fun x=>-(-(1/x)-(-(1/c)+(1/c^2)*(x-c))))
   (convex_Ioi 0) d g (by ring) (by ring)
   (fun x hx=>(wn d hx).1.neg)
   (fun x hx=>(wn d hx).2.neg)
   (fun x hx=>by
     have e:0 < x:=hx
     rw[show -(-(1/x)-(-(1/c)+1/c^2*(x-c)))=(x-c)^2/(x*c^2) by
       field_simp [e.ne',d.ne'];ring]
     positivity)
 linarith
lemma uJ {g c t:E} (e:0 < g) (m:g<=c) (n:g<=t):-c*log c+(-log c-1)*(t-c) - (1/(2*c))*(t-c)^2+(1/(6*c^2))*(t-c)^3 - (t-c)^4/(12*g^3)<=-t*log t:=by
 have d:0 < c:=_P e m
 have h:=wx (I:=Set.Ici g) (c:=c) (t:=t)
   (f:=fun x=>-x*log x-(-c*log c+(-log c-1)*(x-c)
     - (1/(2*c))*(x-c)^2+(1/(6*c^2))*(x-c)^3)+(x-c)^4/(12*g^3))
   (f':=fun x=>(-log x-1)-(-log c-1-(1/c)*(x-c)+(1/(2*c^2))*(x-c)^2)
     +(x-c)^3/(3*g^3))
   (f'':=fun x=>-(1/x)-(-(1/c)+(1/c^2)*(x-c))+(x-c)^2/g^3)
   (convex_Ici g) m n (by ring) (by ring)
   (fun x hx=>(wn d (_P e hx)).1.add
     ((((hasDerivAt_id' x).sub_const c).pow 4).div_const _ |>.congr_deriv (by field_simp [e.ne'];ring)))
   (fun x hx=>(wn d (_P e hx)).2.add
     ((((hasDerivAt_id' x).sub_const c).pow 3).div_const _ |>.congr_deriv (by norm_num;field_simp [e.ne'])))
   (fun x hx=>by
     have j:g<=x:=hx;have i:0 < x:=_P e j
     rw[show -(1/x)-(-(1/c)+1/c^2*(x-c))+(x-c)^2/g^3=(x-c)^2*(x*c^2-g^3)/(x*c^2*g^3) by
       field_simp [i.ne',d.ne',e.ne'];ring]
     have:g^2<=c^2:=by nlinarith
     exact _q (_p (E8 _) (by nlinarith)) (by positivity))
 linarith
lemma pj {e d h i g j u0 u1 u2:E} (q:0 < e) (r:0 < e*i-d*d) (u:0 < e*(i*j-g*g)-d*(d*j-g*h)+h*(d*g-i*h)):0<=e*u0^2+i*u1^2+j*u2^2+2*d*u0*u1+2*h*u0*u2+2*g*u1*u2:=by
 set m:=e*i-d*d;set o:=e*(i*j-g*g)-d*(d*j-g*h)+h*(d*g-i*h)
 have n:e*u0^2+i*u1^2+j*u2^2+2*d*u0*u1+2*h*u0*u2+2*g*u1*u2=(e*u0+d*u1+h*u2)^2/e+(m*u1+(e*g-d*h)*u2)^2/(e*m)+(o/m)*u2^2:=by field_simp [q.ne',r.ne'];dsimp only[m,o];ring
 rw[n];positivity
lemma rI {i d g j e m g0 g1 g2 s0 s1 s2 n o q r0 r1 r2:E} (h0:0 < i) (h1:0 < i*j-d*d) (h2:0 < i*(j*m-e*e)-d*(d*m-e*g)+g*(d*e-j*g)) (u:|n|<=r0) (v:|o|<=r1) (y:|q|<=r2):g0*n+g1*o+g2*q - (i*n^2+j*o^2+m*q^2+2*d*n*o+2*g*n*q+2*e*o*q)/2<=(s0*(i*s0+d*s1+g*s2)+s1*(d*s0+j*s1+e*s2)+s2*(g*s0+e*s1+m*s2))/2+
     |g0-(i*s0+d*s1+g*s2)| * r0+
     |g1-(d*s0+j*s1+e*s2)| * r1+
     |g2-(g*s0+e*s1+m*s2)| * r2:=by
 have a0:=pj (u0:=n-s0) (u1:=o-s1) (u2:=q-s2) h0 h1 h2
 have z:∀a b r:E,|b|<=r->a*b<=|a| * r:=fun a b r h=>(le_abs_self _).trans (by rw[abs_mul];exact _m h (D4 _))
 set M0:=i*s0+d*s1+g*s2;set M1:=d*s0+j*s1+e*s2;set M2:=g*s0+e*s1+m*s2
 linarith[z (g0-M0) n r0 u,z (g1-M1) o r1 v,z (g2-M2) q r2 y,
   show g0*n+g1*o+g2*q -
     (i*n^2+j*o^2+m*q^2+2*d*n*o+2*g*n*q+2*e*o*q)/2=(s0*M0+s1*M1+s2*M2)/2+(g0-M0)*n+(g1-M1)*o+(g2-M2)*q -
     (i*(n-s0)^2+j*(o-s1)^2+m*(q-s2)^2+2*d*(n-s0)*(o-s1)+2*g*(n-s0)*(q-s2)+2*e*(o-s1)*(q-s2))/2 by
     dsimp only[M0,M1,M2];ring]
structure wo (k:ℕ) (acc:yi) (r0 r1 r2:E) (F:E->E->E->E) where
 q0:E
 g0:E
 g1:E
 g2:E
 h00:E
 h01:E
 h02:E
 h11:E
 h12:E
 h22:E
 t000:E
 t001:E
 t002:E
 t011:E
 t012:E
 t022:E
 t111:E
 t112:E
 t122:E
 t222:E
 rem4:E
 hq0:q0<=(acc.q0Hi:E)/(S9:E)
 hg0L:(acc.gLo0:E)/(S9:E)<=g0
 hg0H:g0<=(acc.gHi0:E)/(S9:E)
 hg1L:(acc.gLo1:E)/(S9:E)<=g1
 hg1H:g1<=(acc.gHi1:E)/(S9:E)
 hg2L:(acc.gLo2:E)/(S9:E)<=g2
 hg2H:g2<=(acc.gHi2:E)/(S9:E)
 hh00:|h00-(acc.h00:E)/(S9:E)|<=(k:E)/(S9:E)
 hh01:|h01-(acc.h01:E)/(S9:E)|<=(k:E)/(S9:E)
 hh02:|h02-(acc.h02:E)/(S9:E)|<=(k:E)/(S9:E)
 hh11:|h11-(acc.h11:E)/(S9:E)|<=(k:E)/(S9:E)
 hh12:|h12-(acc.h12:E)/(S9:E)|<=(k:E)/(S9:E)
 hh22:|h22-(acc.h22:E)/(S9:E)|<=(k:E)/(S9:E)
 ht000:|t000-(acc.t000:E)/(S9:E)|<=(k:E)/(S9:E)
 ht001:|t001-(acc.t001:E)/(S9:E)|<=(k:E)/(S9:E)
 ht002:|t002-(acc.t002:E)/(S9:E)|<=(k:E)/(S9:E)
 ht011:|t011-(acc.t011:E)/(S9:E)|<=(k:E)/(S9:E)
 ht012:|t012-(acc.t012:E)/(S9:E)|<=(k:E)/(S9:E)
 ht022:|t022-(acc.t022:E)/(S9:E)|<=(k:E)/(S9:E)
 ht111:|t111-(acc.t111:E)/(S9:E)|<=(k:E)/(S9:E)
 ht112:|t112-(acc.t112:E)/(S9:E)|<=(k:E)/(S9:E)
 ht122:|t122-(acc.t122:E)/(S9:E)|<=(k:E)/(S9:E)
 ht222:|t222-(acc.t222:E)/(S9:E)|<=(k:E)/(S9:E)
 hrem4:rem4<=(acc.rem4Hi:E)/(S9:E)
 hF:∀d0 d1 d2:E,|d0|<=r0->|d1|<=r1->|d2|<=r2->F d0 d1 d2<=q0+(g0*d0+g1*d1+g2*d2)+(h00*d0^2+2*h01*d0*d1+2*h02*d0*d2+h11*d1^2+2*h12*d1*d2+h22*d2^2)/2+(t000*d0^3+3*t001*d0^2*d1+3*t002*d0^2*d2+3*t011*d0*d1^2+6*t012*d0*d1*d2+3*t022*d0*d2^2+t111*d1^3+3*t112*d1^2*d2+3*t122*d1*d2^2+t222*d2^3)+rem4
def rL (k:ℕ) (acc:yi) (r0 r1 r2:E) (F:E->E->E->E):Prop:=acc.ok=true->Nonempty (wo k acc r0 r1 r2 F)
lemma tw {a b:ℤ} (d:(0:ℤ) < b):((zH a b:ℤ):E)/(S9:E)<=(a:E)/((b:E)*(S9:E)):=by simpa [div_div] using _o (xu d (a:=a)) yX.le
lemma xe {a b:ℤ} (d:(0:ℤ) < b):(a:E)/((b:E)*(S9:E))<=((zv a b:ℤ):E)/(S9:E):=by simpa [div_div] using _o (xq d (a:=a)) yX.le
lemma qO {k:ℕ} {x e:E} {a d:ℤ} (h:|x-(a:E)/(S9:E)|<=(k:E)/(S9:E)) (g:|e-(d:E)/(S9:E)|<=1/(S9:E)):
   |(x+e)-((a+d:ℤ):E)/(S9:E)|<=((k+1:ℕ):E)/(S9:E):=by
 rw[show (x+e)-((a+d:ℤ):E)/S9=(x-(a:E)/S9)+(e-(d:E)/S9) by push_cast;ring,
   show ((k+1:ℕ):E)/S9=(k:E)/S9+1/S9 by push_cast;ring]
 linarith[abs_add_le (x-(a:E)/S9) (e-(d:E)/S9)]
lemma rl {d9 e0 e1 e2 b1 b2 b3 Dbox wN c0 c1 c2 c3:ℕ} {isPos:Bool} (b5:0 < Dbox) (r:1000*((yj (-98688*(c0:ℤ)+9698*(c1:ℤ)+12908*(c2:ℤ)+76082*(c3:ℤ))).toNat*b1+(yj (16054*(c0:ℤ)+67442*(c1:ℤ)+72068*(c2:ℤ)-155564*(c3:ℤ))).toNat*b2+(yj (1717*(c0:ℤ)-73195*(c1:ℤ)+68114*(c2:ℤ)+3364*(c3:ℤ))).toNat*b3) < d9*c0+e0*c1+e1*c2+e2*c3):
   let c4:ℕ:=d9*c0+e0*c1+e1*c2+e2*c3;let j:ℕ:=100000000*Dbox*z9;let u0:ℤ:=-98688*(c0:ℤ)+9698*(c1:ℤ)+12908*(c2:ℤ)+76082*(c3:ℤ);let u1:ℤ:=16054*(c0:ℤ)+67442*(c1:ℤ)+72068*(c2:ℤ)-155564*(c3:ℤ);let u2:ℤ:=1717*(c0:ℤ)-73195*(c1:ℤ)+68114*(c2:ℤ)+3364*(c3:ℤ);let o:ℕ:=1000*((yj u0).toNat*b1+(yj u1).toNat*b2+(yj u2).toNat*b3);let u:ℕ:=c4-o;let n:E:=(c4:E)/(j:E);let e:E:=(u0:E)/((100000*z9:ℕ):E);let g:E:=(u1:E)/((100000*z9:ℕ):E);let i:E:=(u2:E)/((100000*z9:ℕ):E);let d:E:=if isPos then 1 else -1;let q:E:=(wN:E)/(z9:E)
   ∀d0 d1 d2:E,
     |d0|<=(b1:E)/(Dbox:E)->|d1|<=(b2:E)/(Dbox:E)->|d2|<=(b3:E)/(Dbox:E)->d*q*negMulLog (n+e*d0+g*d1+i*d2)<=d*q*(-n*log n)+(d*q*(-log n-1)*e*d0+d*q*(-log n-1)*g*d1+d*q*(-log n-1)*i*d2)+((-d*q/n*e*e)*d0^2+2*(-d*q/n*e*g)*d0*d1+2*(-d*q/n*e*i)*d0*d2+(-d*q/n*g*g)*d1^2+2*(-d*q/n*g*i)*d1*d2+(-d*q/n*i*i)*d2^2)/2+((d*q/(6*n^2)*e*e*e)*d0^3+3*(d*q/(6*n^2)*e*e*g)*d0^2*d1+3*(d*q/(6*n^2)*e*e*i)*d0^2*d2+3*(d*q/(6*n^2)*e*g*g)*d0*d1^2+6*(d*q/(6*n^2)*e*g*i)*d0*d1*d2+3*(d*q/(6*n^2)*e*i*i)*d0*d2^2+(d*q/(6*n^2)*g*g*g)*d1^3+3*(d*q/(6*n^2)*g*g*i)*d1^2*d2+3*(d*q/(6*n^2)*g*i*i)*d1*d2^2+(d*q/(6*n^2)*i*i*i)*d2^3)+(if isPos then (0:E) else q*((o:E)/(j:E))^4/(12*((u:E)/(j:E))^3)):=by
 intro c4 j u0 u1 u2 o u n e g i d q d0 d1 d2 hd0 hd1 hd2;have a2:(0:E) < z9:=by unfold z9;norm_num
 have y:(0:E) < j:=(by dsimp only[j,z9];positivity);have a0:0 < n:=_0 (C3.mpr (Nat.lt_of_le_of_lt (_H _) r)) y
 have v:0 < (u:E)/j:=_0 (C3.mpr (Nat.sub_pos_of_lt r)) y;have a1:0<=q:=_q (_G _) a2.le;set m:=e*d0+g*d1+i*d2
 have z:|m|<=(o:E)/j:=by
   have h0:|m|<=|e| * |d0|+|g| * |d1|+|i| * |d2|:=by have h1:=abs_add_le (e*d0+g*d1) (i*d2);have h2:=abs_add_le (e*d0) (g*d1);rw[abs_mul]at h1;rw[abs_mul,abs_mul]at h2;linarith
   have d3:|e| * ((b1:E)/Dbox)+|g| * ((b2:E)/Dbox)+|i| * ((b3:E)/Dbox)=(o:E)/j:=by
     dsimp only[e,g,i,o,j];have b4:(0:E) < ((100000*z9:ℕ):E):=by unfold z9;positivity
     rw[abs_div,abs_div,abs_div,E2 b4,<-vq u0,<-vq u1,<-vq u2];push_cast;field_simp [_s (C3.mpr b5:(0:E) < Dbox),a2.ne'];ring
   linarith[_m hd0 (D4 e),_m hd1 (D4 g),_m hd2 (D4 i)]
 have a3:(u:E)/j<=n+m:=by
   have:(u:E)/j=n-(o:E)/j:=by dsimp only[u,n];rw[Nat.cast_sub r.le,A1]
   linarith[(abs_le.mp z).1]
 have b0:(u:E)/j<=n:=_o (Nat.cast_le.mpr (Nat.sub_le _ _)) y.le
 suffices h:d*q*(-(n+m)*log (n+m))<=d*q*(-n*log n+(-log n-1)*m-(1/(2*n))*m^2+(1/(6*n^2))*m^3)+(if isPos then (0:E) else q*((o:E)/j)^4/(12*((u:E)/j)^3)) by
   refine (le_of_eq (by unfold negMulLog;dsimp only[m];ring)).trans (h.trans (le_of_eq ?_))
   dsimp only[m];field_simp [a0.ne'];ring
 cases isPos
 . simp only[Bool.false_eq_true,↓reduceIte,d];have d5:=uJ v b0 a3;rw[add_sub_cancel_left]at d5
   have b8:m^4<=((o:E)/j)^4:=by
     have h1:=pow_le_pow_left₀ (D4 m) z 4
     rwa [show |m|^4=(|m|^2)^2 by ring,sq_abs,show (m^2)^2=m^4 by ring]at h1
   have e3:=_o b8 (by positivity:(0:E)<=12*((u:E)/j)^3)
   have hm:=_m (show -(-(n+m)*log (n+m))<=-(-n*log n+(-log n-1)*m-1/(2*n)*m^2+1/(6*n^2)*m^3)+((o:E)/j)^4/(12*((u:E)/j)^3) by linarith) a1
   linarith[A2 q (((o:E)/j)^4) (12*((u:E)/j)^3)]
 . simp only[↓reduceIte,d];have d7:=uK a0 (_P v a3);rw[add_sub_cancel_left]at d7;linarith[_m d7 a1]
lemma rM:(0:ℤ) < oD:=by decide
lemma ob:(0:ℤ) < nC:=by decide
lemma oc:(0:ℤ) < nD:=by decide
lemma pl:(oD:E)=(z9:E)*((100000*z9:ℕ):E):=by
 exact_mod_cast (by decide:oD=(z9:ℤ)*((100000*z9:ℕ):ℤ))
lemma ou:(nC:E)=(z9:E)*((100000*z9:ℕ):E)*((100000*z9:ℕ):E):=by
 exact_mod_cast (by decide:nC=(z9:ℤ)*((100000*z9:ℕ):ℤ)*((100000*z9:ℕ):ℤ))
lemma ov:(nD:E)=(z9:E)*((100000*z9:ℕ):E)^3:=by
 exact_mod_cast (by decide:nD=(z9:ℤ)*((100000*z9:ℕ):ℤ)^3)
abbrev p3 (q g0 g1 g2 a0 a1 a2 a3 b0 b1 h i j m n o u v y z r d e g:E):E:=q+(g0*d+g1*e+g2*g)+(a0*d^2+2*a1*d*e+2*a2*d*g+a3*e^2+2*b0*e*g+b1*g^2)/2+(h*d^3+3*i*d^2*e+3*j*d^2*g+3*m*d*e^2+6*n*d*e*g+3*o*d*g^2+u*e^3+3*v*e^2*g+3*y*e*g^2+z*g^3)+r
lemma qh {k:ℕ} {acc:yi} {r0 r1 r2:E} {F dF:E->E->E->E} (W:wo k acc r0 r1 r2 F) {h7 c2 c3 c4 b3 b4 b5 b8 c0 c1 g h i j m n o q r u e:E} {h8 d9 e0 e1 d3 d5 d7 e2 e3 h0 h3 h4 h5 v y z a0 a1 a2 a3 b0 b1 b2 h9:ℤ} (hq0:h7<=(h8:E)/S9) (hg0L:(d9:E)/S9<=c2) (hg0H:c2<=(d3:E)/S9) (hg1L:(e0:E)/S9<=c3) (hg1H:c3<=(d5:E)/S9) (hg2L:(e1:E)/S9<=c4) (hg2H:c4<=(d7:E)/S9) (hh00:|b3-(e2:E)/S9|<=1/S9) (hh01:|b4-(e3:E)/S9|<=1/S9) (hh02:|b5-(h0:E)/S9|<=1/S9) (hh11:|b8-(h3:E)/S9|<=1/S9) (hh12:|c0-(h4:E)/S9|<=1/S9) (hh22:|c1-(h5:E)/S9|<=1/S9) (ht000:|g-(v:E)/S9|<=1/S9) (ht001:|h-(y:E)/S9|<=1/S9) (ht002:|i-(z:E)/S9|<=1/S9) (ht011:|j-(a0:E)/S9|<=1/S9) (ht012:|m-(a1:E)/S9|<=1/S9) (ht022:|n-(a2:E)/S9|<=1/S9) (ht111:|o-(a3:E)/S9|<=1/S9) (ht112:|q-(b0:E)/S9|<=1/S9) (ht122:|r-(b1:E)/S9|<=1/S9) (ht222:|u-(b2:E)/S9|<=1/S9) (i2:e<=(h9:E)/S9) (i1:∀d0 d1 d2:E,|d0|<=r0->|d1|<=r1->|d2|<=r2-> dF d0 d1 d2<=p3 h7 c2 c3 c4 b3 b4 b5 b8 c0 c1 g h i j m n o q r u e d0 d1 d2):Nonempty (wo (k+1) { ok:=true,q0Hi:=acc.q0Hi+h8,gLo0:=acc.gLo0+d9,gLo1:=acc.gLo1+e0,gLo2:=acc.gLo2+e1,gHi0:=acc.gHi0+d3,gHi1:=acc.gHi1+d5,gHi2:=acc.gHi2+d7,h00:=acc.h00+e2,h01:=acc.h01+e3,h02:=acc.h02+h0,h11:=acc.h11+h3,h12:=acc.h12+h4,h22:=acc.h22+h5,t000:=acc.t000+v,t001:=acc.t001+y,t002:=acc.t002+z,t011:=acc.t011+a0,t012:=acc.t012+a1,t022:=acc.t022+a2,t111:=acc.t111+a3,t112:=acc.t112+b0,t122:=acc.t122+b1,t222:=acc.t222+b2,rem4Hi:=acc.rem4Hi+h9 }
     r0 r1 r2 (fun d0 d1 d2=>F d0 d1 d2+dF d0 d1 d2)):=by
 have ad:∀a b:ℤ,((a+b:ℤ):E)/S9=(a:E)/S9+(b:E)/S9:=fun a b=>by push_cast;ring
 have aL:∀{x dx:E} {a da:ℤ},(a:E)/S9<=x->(da:E)/S9<=dx->((a+da:ℤ):E)/S9<=x+dx:=fun h1 h2=>by rw[ad];linarith
 have aH:∀{x dx:E} {a da:ℤ},x<=(a:E)/S9->dx<=(da:E)/S9->x+dx<=((a+da:ℤ):E)/S9:=fun h1 h2=>by rw[ad];linarith
 have d:=@qO k
 exact⟨⟨W.q0+h7,W.g0+c2,W.g1+c3,W.g2+c4,W.h00+b3,W.h01+b4,W.h02+b5,W.h11+b8,W.h12+c0,W.h22+c1,W.t000+g,W.t001+h,W.t002+i,W.t011+j,W.t012+m,W.t022+n,W.t111+o,W.t112+q,W.t122+r,W.t222+u,W.rem4+e,aH W.hq0 hq0,aL W.hg0L hg0L,aH W.hg0H hg0H,aL W.hg1L hg1L,aH W.hg1H hg1H,aL W.hg2L hg2L,aH W.hg2H hg2H,d W.hh00 hh00,d W.hh01 hh01,d W.hh02 hh02,d W.hh11 hh11,d W.hh12 hh12,d W.hh22 hh22,d W.ht000 ht000,d W.ht001 ht001,d W.ht002 ht002,d W.ht011 ht011,d W.ht012 ht012,d W.ht022 ht022,d W.ht111 ht111,d W.ht112 ht112,d W.ht122 ht122,d W.ht222 ht222,aH W.hrem4 i2,fun d0 d1 d2 hd0 hd1 hd2=>by dsimp only[p3]at i1;linarith[add_le_add (W.hF d0 d1 d2 hd0 hd1 hd2) (i1 d0 d1 d2 hd0 hd1 hd2)]⟩⟩
lemma qj {a e x d:E} (g:e<=x) (h:x<=d):min (a*e) (a*d)<=a*x/\a*x<=max (a*e) (a*d):=by
 rcases le_total 0 a with ha | ha
 . exact⟨(min_le_left _ _).trans (_m g ha),(_m h ha).trans (le_max_right _ _)⟩
 . exact⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h ha),(mul_le_mul_of_nonpos_left g ha).trans (le_max_left _ _)⟩
lemma rj {k g d b4 wN a1:ℕ} {u0 u1 u2:ℤ} {isPos:Bool} {acc:yi} {r0 r1 r2:E} {F:E->E->E->E} (m:0 < g) (b2:g < d) (c2:0 < b4) (W:wo k acc r0 r1 r2 F) (hpoint :
     let n:E:=(g:E)/d;let h:E:=(u0:E)/((100000*z9:ℕ):E);let i:E:=(u1:E)/((100000*z9:ℕ):E);let j:E:=(u2:E)/((100000*z9:ℕ):E);let e:E:=if isPos then 1 else -1;let o:E:=(wN:E)/z9;let cG:=e*o*(-log n-1);let cH:=-e*o/n;let cT:=e*o/(6*n^2);let d5:=if isPos then (0:E) else o*((a1:E)/d)^4/(12*((b4:E)/d)^3)
     ∀d0 d1 d2:E,|d0|<=r0->|d1|<=r1->|d2|<=r2->e*o*negMulLog (n+h*d0+i*d1+j*d2)<=p3 (e*o*(-n*log n)) (cG*h) (cG*i) (cG*j)
           (cH*h*h) (cH*h*i) (cH*h*j) (cH*i*i) (cH*i*j) (cH*j*j)
           (cT*h*h*h) (cT*h*h*i) (cT*h*h*j) (cT*h*i*i)
           (cT*h*i*j) (cT*h*j*j) (cT*i*i*i) (cT*i*i*j)
           (cT*i*j*j) (cT*j*j*j) d5 d0 d1 d2):
   let n:E:=(g:E)/d;let h:E:=(u0:E)/((100000*z9:ℕ):E);let i:E:=(u1:E)/((100000*z9:ℕ):E);let j:E:=(u2:E)/((100000*z9:ℕ):E);let e:E:=if isPos then 1 else -1
   Nonempty (wo (k+1) (uT g d b4 wN a1 u0 u1 u2 isPos acc) r0 r1 r2
     (fun d0 d1 d2=>F d0 d1 d2+e*((wN:E)/z9)*negMulLog (n+h*d0+i*d1+j*d2))):=by
 intro n h i j e;have q:0 < d:=B7 m b2;have b5:=uC m b2;let v:=(xz g d).1;let u:=(xz g d).2;have a3:=yX;have a2:(0:E) < z9:=by unfold z9;norm_num
 have r:(0:E) < d:=C3.mpr q;have b1:(0:E) < g:=C3.mpr m;have b3:0 < n:=_0 b1 r;let o:E:=(wN:E)/z9;have b8:0<=o:=_q (_G _) a2.le;have b0:((if isPos then (1:ℤ) else -1:ℤ):E)=e:=by cases isPos <;> simp[e]
 have d7:((zH (-(g:ℤ)*u) d:ℤ):E)/S9<=-n*log n/\-n*log n<=((zv (-(g:ℤ)*v) d:ℤ):E)/S9:=by
   have h1:=tw (a:=-(g:ℤ)*u) (C4.mpr q);have h2:=xe (a:=-(g:ℤ)*v) (C4.mpr q)
   have:((-(g:ℤ)*u:ℤ):E)/(((d:ℤ):E)*S9)=-n*((u:E)/S9):=by dsimp only[n];push_cast;ring
   have:((-(g:ℤ)*v:ℤ):E)/(((d:ℤ):E)*S9)=-n*((v:E)/S9):=by dsimp only[n];push_cast;ring
   exact⟨by linarith[_m b5.2 b3.le],by linarith[_m b5.1 b3.le]⟩
 have d9:(((-u-S9:ℤ):E)/S9)<=-log n-1/\-log n-1<=(((-v-S9:ℤ):E)/S9):=by constructor <;> (push_cast;rw[A1,neg_div,D8 a3.ne'];linarith[b5.1,b5.2])
 have c4:e*o*(-n*log n)<=((if isPos then zv ((wN:ℤ)*zv (-(g:ℤ)*v) d) z9 else zv (-(wN:ℤ)*zH (-(g:ℤ)*u) d) z9:ℤ):E)/S9:=by
   cases isPos <;> simp only[Bool.false_eq_true,↓reduceIte,e]
   . have:=xe (a:=-(wN:ℤ)*zH (-(g:ℤ)*u) d) (b:=z9) (by unfold z9;norm_num)
     have:((-(wN:ℤ)*zH (-(g:ℤ)*u) d:ℤ):E)/(((z9:ℤ):E)*S9)=(-1:E)*o*(((zH (-(g:ℤ)*u) d:ℤ):E)/S9):=by dsimp only[o];push_cast;ring
     linarith[_m d7.1 b8]
   . have:=xe (a:=(wN:ℤ)*zv (-(g:ℤ)*v) d) (b:=z9) (by unfold z9;norm_num)
     have:(((wN:ℤ)*zv (-(g:ℤ)*v) d:ℤ):E)/(((z9:ℤ):E)*S9)=(1:E)*o*(((zv (-(g:ℤ)*v) d:ℤ):E)/S9):=by dsimp only[o];push_cast;ring
     linarith[_m d7.2 b8]
 let a0:ℤ:=if isPos then 1 else -1;let uR (z:ℤ):E:=(z:E)/((100000*z9:ℕ):E)
 have c0:∀uk:ℤ,let p1:=a0*(wN:ℤ)*(-u-S9)*uk;let p2:=a0*(wN:ℤ)*(-v-S9)*uk
     ((zH (min p1 p2) oD:ℤ):E)/S9<=e*o*(-log n-1)*uR uk/\e*o*(-log n-1)*uR uk<=((zv (max p1 p2) oD:ℤ):E)/S9:=by
   intro uk p1 p2;have hm:=qj (a:=e*o*uR uk) d9.1 d9.2
   have e0:(p1:E)/((oD:E)*S9)=e*o*uR uk*(((-u-S9:ℤ):E)/S9):=by rw[pl];dsimp only[p1,a0,o,uR];push_cast [b0];ring
   have e1:(p2:E)/((oD:E)*S9)=e*o*uR uk*(((-v-S9:ℤ):E)/S9):=by rw[pl];dsimp only[p2,a0,o,uR];push_cast [b0];ring
   have c3:(0:E) < (oD:E)*S9:=_U (Int.cast_pos.mpr rM) a3;have hf:=tw (a:=min p1 p2) rM;have hc:=xe (a:=max p1 p2) rM;rw[Int.cast_min,<-min_div_div_right c3.le,e0,e1]at hf;rw[Int.cast_max,<-max_div_div_right c3.le,e0,e1]at hc
   exact⟨by linarith[hm.1],by linarith[hm.2]⟩
 have c1:∀ui uj:ℤ,|-e*o/n*uR ui*uR uj-((Int.tdiv (-a0*(wN:ℤ)*(d:ℤ)*S9*ui*uj) ((g:ℤ)*nC):ℤ):E)/S9|<=1/(S9:E):=by
   intro ui uj
   rw[show -e*o/n*uR ui*uR uj=((-a0*(wN:ℤ)*(d:ℤ)*S9*ui*uj:ℤ):E)/(((g:ℤ)*nC:ℤ):E)/S9 by
       dsimp only[n,a0,o,uR];push_cast [b0];rw[ou];push_cast;field_simp [b1.ne',r.ne',a3.ne',a2.ne'],<-A1,abs_div,E2 a3]
   exact _o (qf (_U (C4.mpr m) ob)) a3.le
 have y:∀ui uj uk:ℤ,|e*o/(6*n^2)*uR ui*uR uj*uR uk -
     ((Int.tdiv (a0*(wN:ℤ)*(d:ℤ)*(d:ℤ)*S9*ui*uj*uk) (6*(g:ℤ)*(g:ℤ)*nD):ℤ):E)/S9|<=1/(S9:E):=by
   intro ui uj uk
   rw[show e*o/(6*n^2)*uR ui*uR uj*uR uk=((a0*(wN:ℤ)*(d:ℤ)*(d:ℤ)*S9*ui*uj*uk:ℤ):E)/((6*(g:ℤ)*(g:ℤ)*nD:ℤ):E)/S9 by
       dsimp only[n,a0,o,uR];push_cast [b0];rw[ov];push_cast;field_simp [b1.ne',r.ne',a3.ne',a2.ne'],<-A1,abs_div,E2 a3]
   exact _o (qf (by have:=oc;positivity)) a3.le
 have d3:(if isPos then (0:E) else o*((a1:E)/d)^4/(12*((b4:E)/d)^3))<=((if isPos then (0:ℤ) else zv ((wN:ℤ)*(a1:ℤ)^4*S9) (12*(z9:ℤ)*(d:ℤ)*(b4:ℤ)^3):ℤ):E)/S9:=by
   cases isPos
   . simp only[Bool.false_eq_true,↓reduceIte]
     rw[<-show (((wN:ℤ)*(a1:ℤ)^4*S9:ℤ):E)/(((12*(z9:ℤ)*(d:ℤ)*(b4:ℤ)^3:ℤ):E)*S9)=o*((a1:E)/d)^4/(12*((b4:E)/d)^3) by
       dsimp only[o];push_cast;field_simp [a2.ne',r.ne',a3.ne',(C3.mpr c2:(0:E) < b4).ne']]
     exact xe (by unfold z9;positivity)
   . simp
 exact qh W c4
   (c0 u0).1 (c0 u0).2 (c0 u1).1 (c0 u1).2 (c0 u2).1 (c0 u2).2
   (c1 u0 u0) (c1 u0 u1) (c1 u0 u2) (c1 u1 u1) (c1 u1 u2) (c1 u2 u2)
   (y u0 u0 u0) (y u0 u0 u1) (y u0 u0 u2) (y u0 u1 u1) (y u0 u1 u2)
   (y u0 u2 u2) (y u1 u1 u1) (y u1 u1 u2) (y u1 u2 u2) (y u2 u2 u2)
   d3 hpoint
lemma qI {k n o q r v y z Dbox wN g i j m:ℕ} {isPos:Bool} {acc:yi} {F:E->E->E->E} (a1:0 < Dbox) (a2:n*g+o*i+q*j+r*m < 100000000*Dbox*z9) (b0:rL k acc ((v:E)/(Dbox:E)) ((y:E)/(Dbox:E)) ((z:E)/(Dbox:E)) F):
   let vc:E:=((n*g+o*i+q*j+r*m:ℕ):E)/((100000000*Dbox*z9:ℕ):E);let b2:E:=((-98688*(g:ℤ)+9698*(i:ℤ)+12908*(j:ℤ)+76082*(m:ℤ):ℤ):E)/((100000*z9:ℕ):E);let b3:E:=((16054*(g:ℤ)+67442*(i:ℤ)+72068*(j:ℤ)-155564*(m:ℤ):ℤ):E)/((100000*z9:ℕ):E);let b4:E:=((1717*(g:ℤ)-73195*(i:ℤ)+68114*(j:ℤ)+3364*(m:ℤ):ℤ):E)/((100000*z9:ℕ):E);let a0:E:=if isPos then 1 else -1
   rL (k+1) (vV n o q r v y z Dbox wN g i j m isPos acc)
     ((v:E)/(Dbox:E)) ((y:E)/(Dbox:E)) ((z:E)/(Dbox:E))
     (fun d0 d1 d2=>F d0 d1 d2+a0*((wN:E)/(z9:E))*negMulLog (vc+b2*d0+b3*d1+b4*d2)):=by
 intro vc b2 b3 b4 a0 hok;let a3:ℕ:=n*g+o*i+q*j+r*m;let u0:ℤ:=-98688*(g:ℤ)+9698*(i:ℤ)+12908*(j:ℤ)+76082*(m:ℤ);let u1:ℤ:=16054*(g:ℤ)+67442*(i:ℤ)+72068*(j:ℤ)-155564*(m:ℤ);let u2:ℤ:=1717*(g:ℤ)-73195*(i:ℤ)+68114*(j:ℤ)+3364*(m:ℤ);let u:ℕ:=1000*((yj u0).toNat*v+(yj u1).toNat*y+(yj u2).toNat*z)
 have e:acc.ok=true:=by
   by_contra h;unfold vV at hok;rw[_X (by cases h':acc.ok <;> simp_all)]at hok;exact h hok
 have b1:¬ ((!acc.ok)=true):=by simp[e]
 have d:u < a3:=by by_contra h;unfold vV at hok;rw[_Y b1,_X (Nat.le_of_not_lt h)]at hok;simp at hok
 rcases b0 e with ⟨W⟩
 rw[show vV n o q r v y z Dbox wN g i j m isPos acc=uT a3 (100000000*Dbox*z9) (a3-u) wN u u0 u1 u2 isPos acc by
   unfold vV;rw[_Y b1,_Y (not_le.mpr d)]]
 exact rj (Nat.lt_of_le_of_lt (_H _) d) a2 (Nat.sub_pos_of_lt d) W
   (rl a1 d)
lemma r8 {acc:yi} {b3 b4 b5 Dbox:ℕ} {u o:ℤ} {F:E->E->E->E} (c3:0 < Dbox) (d7:0<=o) (h0:∀d0 d1 d2:E,|d0|<=(b3:E)/(Dbox:E)->|d1|<=(b4:E)/(Dbox:E)->|d2|<=(b5:E)/(Dbox:E)->
     let h5:E:=((zH (acc.gLo0+acc.gHi0) 2:ℤ):E)/(S9:E);let h7:E:=((zH (acc.gLo1+acc.gHi1) 2:ℤ):E)/(S9:E);let h8:E:=((zH (acc.gLo2+acc.gHi2) 2:ℤ):E)/(S9:E)
     F d0 d1 d2<=(acc.q0Hi:E)/(S9:E)+(h5*d0+h7*d1+h8*d2)+((acc.h00:E)/(S9:E)*d0^2+2*((acc.h01:E)/(S9:E))*d0*d1+2*((acc.h02:E)/(S9:E))*d0*d2+(acc.h11:E)/(S9:E)*d1^2+2*((acc.h12:E)/(S9:E))*d1*d2+(acc.h22:E)/(S9:E)*d2^2)/2+(u:E)/(S9:E))
   (j:xt acc b3 b4 b5 Dbox u o=true):
   ∀d0 d1 d2:E,|d0|<=(b3:E)/(Dbox:E)->|d1|<=(b4:E)/(Dbox:E)->|d2|<=(b5:E)/(Dbox:E)->F d0 d1 d2<=(zs:E)/(S9:E):=by
 intro d0 d1 d2 hd0 hd1 hd2;unfold xt at j;dsimp only at j;have a2:=yX;have b0:(0:ℤ) < Dbox:=C4.mpr c3;have h3:(0:E) < Dbox:=C3.mpr c3;set g0:=zH (acc.gLo0+acc.gHi0) 2;set g1:=zH (acc.gLo1+acc.gHi1) 2;set g2:=zH (acc.gLo2+acc.gHi2) 2;set m:=o-acc.h00;set e:=-acc.h01;set i:=-acc.h02;set n:=o-acc.h11;set g:=-acc.h12;set q:=o-acc.h22;have h4:¬ (m<=0):=by intro h;rw[_X h]at j;simp at j
 rw[_Y h4]at j;set e3:=m*n-e*e;have d9:¬ (e3<=0):=by intro h;rw[_X h]at j;simp at j
 rw[_Y d9]at j;set v:=m*(n*q-g*g)-e*(e*q-g*i)+i*(e*g-n*i);have d5:¬ (v<=0):=by intro h;rw[_X h]at j;simp at j
 rw[_Y d5]at j;let M (z:ℤ):E:=(z:E)/S9
 have b2:(0:E) < M m:=_0 (Int.cast_pos.mpr (by omega)) a2
 have c4:(0:E) < M m*M n-M e*M e:=(_0 (Int.cast_pos.mpr (by omega):(0:E) < e3) (sq_pos_of_pos a2)).trans_eq (by dsimp only[M,e3];push_cast;ring)
 have b1:(0:E) < M m*(M n*M q-M g*M g)-M e*(M e*M q-M g*M i)+M i*(M e*M g-M n*M i):=(_0 (Int.cast_pos.mpr (by omega):(0:E) < v) (pow_pos a2 3)).trans_eq (by dsimp only[M,v];push_cast;ring)
 set D:ℤ:=(Dbox:ℤ);set r0:ℤ:=(b3:ℤ);set r1:ℤ:=(b4:ℤ);set r2:ℤ:=(b5:ℤ);set e0:=n*q-g*g;set b8:=-(e*q-g*i);set c0:=e*g-n*i;set e1:=m*q-i*i;set c1:=-(m*g-e*i);set e2:=m*n-e*e;set s0:=max (-r0) (min r0 (zH ((e0*g0+b8*g1+c0*g2)*D) v));set s1:=max (-r1) (min r1 (zH ((b8*g0+e1*g1+c1*g2)*D) v));set s2:=max (-r2) (min r2 (zH ((c0*g0+c1*g1+e2*g2)*D) v));set Ms0:=m*s0+e*s1+i*s2;set Ms1:=e*s0+n*s1+g*s2;set Ms2:=i*s0+g*s1+q*s2;set D2:=D*D;have c2:(0:ℤ) < D2:=_U b0 b0;let y:E:=(s0:E)/Dbox;let a0:E:=(s1:E)/Dbox;let a1:E:=(s2:E)/Dbox;have j1:=rI (g0:=M g0) (g1:=M g1) (g2:=M g2) (s0:=y) (s1:=a0) (s2:=a1) b2 c4 b1 hd0 hd1 hd2
 have i2:(y*(M m*y+M e*a0+M i*a1)+a0*(M e*y+M n*a0+M g*a1)+a1*(M i*y+M g*a0+M q*a1))/2<=M (zv (s0*Ms0+s1*Ms1+s2*Ms2) (2*D2)):=(le_of_eq (by dsimp only[M,y,a0,a1,Ms0,Ms1,Ms2,D2,D];push_cast;ring)).trans (xe (by positivity))
 have a3:∀(gk ma mb mc:ℤ) (rk:ℕ),|M gk-(M ma*y+M mb*a0+M mc*a1)| * ((rk:E)/Dbox)<=M (zv (yj (gk*D-(ma*s0+mb*s1+mc*s2))*(rk:ℤ)) D2):=by
   intro gk ma mb mc rk
   rw[show M gk-(M ma*y+M mb*a0+M mc*a1)=((gk*D-(ma*s0+mb*s1+mc*s2):ℤ):E)/((S9:E)*Dbox) by
       dsimp only[M,y,a0,a1,D];push_cast;field_simp [a2.ne',h3.ne'],abs_div,E2 (_U a2 h3),<-q5]
   exact (le_of_eq (by dsimp only[D2,D];push_cast;ring)).trans (xe c2)
 have h1:∀d r:E,|d|<=r->d^2<=r^2:=fun d r h=>by rw[<-sq_abs d];exact sq_le_sq' (by linarith[D4 d]) h
 have i1:M o*(d0^2+d1^2+d2^2)/2<=M (zv (o*(r0*r0+r1*r1+r2*r2)) (2*D2)):=by
   have h9:(0:E)<=M o:=_q (by exact_mod_cast d7) a2.le
   calc M o*(d0^2+d1^2+d2^2)/2
       <=M o*(((b3:E)/Dbox)^2+((b4:E)/Dbox)^2+((b5:E)/Dbox)^2)/2:=by nlinarith[h1 _ _ hd0,h1 _ _ hd1,h1 _ _ hd2]
     _=((o*(r0*r0+r1*r1+r2*r2):ℤ):E)/(((2*D2:ℤ):E)*S9):=by dsimp only[M,r0,r1,r2,D2,D];push_cast;ring
     _<=_:=xe (by positivity)
 have d3:((acc.q0Hi+zv (s0*Ms0+s1*Ms1+s2*Ms2) (2*D2)+(zv (yj (g0*D-Ms0)*r0) D2+zv (yj (g1*D-Ms1)*r1) D2+zv (yj (g2*D-Ms2)*r2) D2)+zv (o*(r0*r0+r1*r1+r2*r2)) (2*D2)+u:ℤ):E)/S9<=(zs:E)/S9:=_o (Int.cast_le.mpr (of_decide_eq_true j)) a2.le;push_cast at d3;simp only[A0]at d3;have j0:=h0 d0 d1 d2 hd0 hd1 hd2
 have h2:(M acc.h00*d0^2+2*M acc.h01*d0*d1+2*M acc.h02*d0*d2+M acc.h11*d1^2+2*M acc.h12*d1*d2+M acc.h22*d2^2)/2=M o*(d0^2+d1^2+d2^2)/2 -
     (M m*d0^2+M n*d1^2+M q*d2^2+2*M e*d0*d1+2*M i*d0*d2+2*M g*d1*d2)/2:=by
   dsimp only[M,m,e,i,n,g,q];push_cast;ring
 dsimp only[M]at *
 linarith[a3 g0 m e i b3,a3 g1 e n g b4,a3 g2 i g q b5]
abbrev rQ (acc:yi) (d:ℤ) (e g h:E):E:=(acc.q0Hi:E)/S9+(((zH (acc.gLo0+acc.gHi0) 2:ℤ):E)/S9*e+((zH (acc.gLo1+acc.gHi1) 2:ℤ):E)/S9*g+((zH (acc.gLo2+acc.gHi2) 2:ℤ):E)/S9*h)+((acc.h00:E)/S9*e^2+2*((acc.h01:E)/S9)*e*g+2*((acc.h02:E)/S9)*e*h+(acc.h11:E)/S9*g^2+2*((acc.h12:E)/S9)*g*h+(acc.h22:E)/S9*h^2)/2+(d:E)/S9
lemma pq {acc:yi} {d e g Dbox:ℕ} {G:E->E->E->E} (r:0 < Dbox) (W:wo 22 acc ((d:E)/Dbox) ((e:E)/Dbox) ((g:E)/Dbox) G):∀x0 x1 x2:E,|x0|<=(d:E)/Dbox->|x1|<=(e:E)/Dbox->|x2|<=(g:E)/Dbox-> G x0 x1 x2<=rQ acc (tZ acc d e g Dbox) x0 x1 x2:=by
 intro x0 x1 x2 hx0 hx1 hx2;let D:ℤ:=(Dbox:ℤ);let n:ℤ->ℤ->ℤ:=fun i h=>let m:=zH (i+h) 2;max (h-m) (m-i);have a0:=yX;have b1:(0:E) < Dbox:=C3.mpr r
 have hl:∀(i h:ℤ) (x dx:E) (rk:ℕ),(i:E)/S9<=x->x<=(h:E)/S9->|dx|<=(rk:E)/Dbox->(x-((zH (i+h) 2:ℤ):E)/S9)*dx<=((zv (n i h*(rk:ℤ)) D:ℤ):E)/S9:=by
   intro i h x dx rk hlo hhi hdx
   have a1:|x-((zH (i+h) 2:ℤ):E)/S9|<=(n i h:E)/S9:=by
     have h1:((zH (i+h) 2-i:ℤ):E)/S9<=(n i h:E)/S9:=_o (by exact_mod_cast le_max_right _ _) a0.le
     have h2:((h-zH (i+h) 2:ℤ):E)/S9<=(n i h:E)/S9:=_o (by exact_mod_cast le_max_left _ _) a0.le
     push_cast at h1 h2;rw[A1]at h1 h2;rw[abs_le];constructor <;> linarith
   calc _<=|x-((zH (i+h) 2:ℤ):E)/S9| * |dx|:=(le_abs_self _).trans (abs_mul _ _).le
     _<=((n i h:E)/S9)*((rk:E)/Dbox):=mul_le_mul a1 hdx (D4 _) (B6 (D4 _) a1)
     _=((n i h*(rk:ℤ):ℤ):E)/((D:E)*S9):=by dsimp only[D];push_cast;ring
     _<=_:=xe (C4.mpr r)
 have u:∀(m:ℤ) (x o q z:E) (ra rb rc:ℕ),|x-(m:E)/S9|<=((22:ℕ):E)/S9->
     |o|<=(ra:E)/Dbox->|q|<=(rb:E)/Dbox->|z|<=(rc:E)/Dbox->x*o*q*z<=((zv ((yj m+22)*(ra:ℤ)*(rb:ℤ)*(rc:ℤ)) (D*D*D):ℤ):E)/S9:=by
   intro m x o q z ra rb rc hx hda hdb hdc
   have j:|x|<=((yj m+22:ℤ):E)/S9:=by have h1:=abs_add_le (x-(m:E)/S9) ((m:E)/S9);rw[sub_add_cancel,abs_div,E2 a0,<-q5]at h1;push_cast at hx ⊢;rw[A0];linarith
   have a2:|o*q|<=((ra:E)/Dbox)*((rb:E)/Dbox):=by rw[abs_mul];exact mul_le_mul hda hdb (D4 _) (by positivity)
   have a3:|o*q*z|<=((ra:E)/Dbox)*((rb:E)/Dbox)*((rc:E)/Dbox):=by rw[abs_mul];exact mul_le_mul a2 hdc (D4 _) (by positivity)
   calc x*o*q*z=x*(o*q*z):=by ring
     _<=|x| * |o*q*z|:=(le_abs_self _).trans (abs_mul _ _).le
     _<=(((yj m+22:ℤ):E)/S9)*(((ra:E)/Dbox)*((rb:E)/Dbox)*((rc:E)/Dbox)):=mul_le_mul j a3 (D4 _) (B6 (D4 _) j)
     _=(((yj m+22)*(ra:ℤ)*(rb:ℤ)*(rc:ℤ):ℤ):E)/(((D*D*D:ℤ):E)*S9):=by dsimp only[D];push_cast;ring
     _<=_:=xe (by dsimp only[D];positivity)
 have hp:∀(x m o q:E),|x-m|<=((22:ℕ):E)/S9->(x-m)*o*q<=(22:E)/S9*(|o| * |q|):=by
   intro x m o q hxm;rw[_W];push_cast at hxm
   exact (le_abs_self _).trans (by rw[abs_mul,abs_mul];exact _n hxm (by positivity))
 have v:(22:E)/S9*(|x0|+|x1|+|x2|)^2/2<=((zv (22*((d:ℤ)+e+g)*((d:ℤ)+e+g)) (2*D*D):ℤ):E)/S9:=by
   have b0:|x0|+|x1|+|x2|<=(((d:ℤ)+e+g:ℤ):E)/Dbox:=by push_cast;rw[A0,A0];linarith
   calc (22:E)/S9*(|x0|+|x1|+|x2|)^2/2<=(22:E)/S9*((((d:ℤ)+e+g:ℤ):E)/Dbox)^2/2:=by gcongr
     _=((22*((d:ℤ)+e+g)*((d:ℤ)+e+g):ℤ):E)/(((2*D*D:ℤ):E)*S9):=by dsimp only[D];push_cast;ring
     _<=_:=xe (by dsimp only[D];positivity)
 have hF:=W.hF x0 x1 x2 hx0 hx1 hx2;simp only[pow_three,sq,<-_W]at hF ⊢;dsimp only[rQ,tZ];push_cast;simp only[A0,A2]
 have y:(|x0|+|x1|+|x2|)^2=|x0| * |x0|+2*(|x0| * |x1|)+2*(|x0| * |x2|)+|x1| * |x1|+2*(|x1| * |x2|)+|x2| * |x2|:=by ring
 linarith only [hF,W.hq0,W.hrem4,v,y,hp W.h00 _ x0 x0 W.hh00,hp W.h01 _ x0 x1 W.hh01,hp W.h02 _ x0 x2 W.hh02,hp W.h11 _ x1 x1 W.hh11,hp W.h12 _ x1 x2 W.hh12,hp W.h22 _ x2 x2 W.hh22,hl acc.gLo0 acc.gHi0 W.g0 x0 d W.hg0L W.hg0H hx0,hl acc.gLo1 acc.gHi1 W.g1 x1 e W.hg1L W.hg1H hx1,hl acc.gLo2 acc.gHi2 W.g2 x2 g W.hg2L W.hg2H hx2,u acc.t000 W.t000 x0 x0 x0 d d d W.ht000 hx0 hx0 hx0,u acc.t001 W.t001 x0 x0 x1 d d e W.ht001 hx0 hx0 hx1,u acc.t002 W.t002 x0 x0 x2 d d g W.ht002 hx0 hx0 hx2,u acc.t011 W.t011 x0 x1 x1 d e e W.ht011 hx0 hx1 hx1,u acc.t012 W.t012 x0 x1 x2 d e g W.ht012 hx0 hx1 hx2,u acc.t022 W.t022 x0 x2 x2 d g g W.ht022 hx0 hx2 hx2,u acc.t111 W.t111 x1 x1 x1 e e e W.ht111 hx1 hx1 hx1,u acc.t112 W.t112 x1 x1 x2 e e g W.ht112 hx1 hx1 hx2,u acc.t122 W.t122 x1 x2 x2 e g g W.ht122 hx1 hx2 hx2,u acc.t222 W.t222 x2 x2 x2 g g g W.ht222 hx2 hx2 hx2]
lemma qi {acc:yi} {e g i Dbox:ℕ} {d:ℤ} {G:E->E->E->E} (m:0 < Dbox) (n:∀d0 d1 d2:E,|d0|<=(e:E)/Dbox->|d1|<=(g:E)/Dbox->|d2|<=(i:E)/Dbox-> G d0 d1 d2<=rQ acc d d0 d1 d2) (j:(xt acc e g i Dbox d 0 || xt acc e g i Dbox d 250000000 || xt acc e g i Dbox d 1000000000 || xt acc e g i Dbox d 5000000000 || xt acc e g i Dbox d 25000000000)=true):∀d0 d1 d2:E,|d0|<=(e:E)/Dbox->|d1|<=(g:E)/Dbox->|d2|<=(i:E)/Dbox-> G d0 d1 d2<=(zs:E)/S9:=by
 intro d0 d1 d2 hd0 hd1 hd2;simp only[Bool.or_eq_true]at j
 rcases j with (((h | h) | h) | h) | h <;>
   exact r8 m (by norm_num) n h d0 d1 d2 hd0 hd1 hd2
lemma tf {d3 d5 d7:ℤ} {b3 b4 b5 Dbox:ℕ} (b2:0 < Dbox) (i:vn d3 d5 d7 b3 b4 b5 Dbox=true):∀y0 y1 y2:E,
     |y0-(d3:E)/(Dbox:E)|<=(b3:E)/(Dbox:E)->
     |y1-(d5:E)/(Dbox:E)|<=(b4:E)/(Dbox:E)->
     |y2-(d7:E)/(Dbox:E)|<=(b5:E)/(Dbox:E)->xm 0 1 2 0 (wL y0 y1 y2)<=(zs:E)/(S9:E):=by
 intro y0 y1 y2 hy0 hy1 hy2;unfold vn at i;dsimp only at i;set D:ℤ:=(Dbox:ℤ);set a3:ℤ:=1350213*D+1000*(-98688*d3+16054*d5+1717*d7);set e:ℤ:=17256309*D+1000*(9698*d3+67442*d5-73195*d7);set g:ℤ:=12293208*D+1000*(12908*d3+72068*d5+68114*d7);set b0:ℤ:=69100270*D+1000*(76082*d3-155564*d5+3364*d7);have j0:¬ (a3<=0\/e<=0\/g<=0\/b0<=0):=by intro h;rw[_X h]at i;simp at i
 rw[_Y j0]at i;have v:0 < a3:=by omega
 have a0:0 < e:=(by omega);have a1:0 < g:=(by omega);have a2:0 < b0:=(by omega);set c4:=a3.toNat;set d0:=e.toNat;set d1:=g.toNat;set d2:=b0.toNat
 have h5:c4+d0+d1+d2=100000000*Dbox:=by
   have hZ:(c4:ℤ)+d0+d1+d2=100000000*D:=by rw[G1 v.le,G1 a0.le,G1 a1.le,G1 a2.le];dsimp only[a3,e,g,b0];ring
   dsimp only[D]at hZ;exact_mod_cast hZ
 have j2:=yX;have b1:(0:E) < z9:=(by unfold z9;norm_num);have j1:(0:E) < Dbox:=C3.mpr b2
 let d (m n o:E):=wL ((d3:E)/Dbox+m) ((d5:E)/Dbox+n) ((d7:E)/Dbox+o);let F0:E->E->E->E:=fun m n o=>d m n o 1*((aN 1:E)/z9)+d m n o 2*((aN 2:E)/z9);let h7:ℤ:=9698*aN 1+12908*aN 2;let h8:ℤ:=67442*aN 1+72068*aN 2;let h9:ℤ:=-73195*aN 1+68114*aN 2
 set b8:yi:=
     { ok:=true,q0Hi:=zv ((e*aN 1+g*aN 2)*S9) (100000000*D*(z9:ℤ))
       gLo0:=zH (h7*S9) 100000000000000000,gLo1:=zH (h8*S9) 100000000000000000,gLo2:=zH (h9*S9) 100000000000000000
       gHi0:=zv (h7*S9) 100000000000000000,gHi1:=zv (h8*S9) 100000000000000000,gHi2:=zv (h9*S9) 100000000000000000
       h00:=0,h01:=0,h02:=0,h11:=0,h12:=0,h22:=0
       t000:=0,t001:=0,t002:=0,t011:=0,t012:=0,t022:=0,t111:=0,t112:=0,t122:=0,t222:=0,rem4Hi:=0 }
 have e1:rL 0 b8 ((b3:E)/Dbox) ((b4:E)/Dbox) ((b5:E)/Dbox) F0:=by
   intro _;have hD17:(100000000000000000:E)=100000*z9:=by unfold z9;norm_num
   have k1:∀z:ℤ,((zH (z*S9) 100000000000000000:ℤ):E)/S9<=(z:E)/100000000000000000:=fun z=>(tw (a:=z*S9) (b:=100000000000000000) (by norm_num)).trans_eq (by push_cast;field_simp [j2.ne'])
   have k0:∀z:ℤ,(z:E)/100000000000000000<=((zv (z*S9) 100000000000000000:ℤ):E)/S9:=fun z=>(le_of_eq (by push_cast;field_simp [j2.ne'])).trans (xe (a:=z*S9) (b:=100000000000000000) (by norm_num))
   have q:|(0:E)-((0:ℤ):E)/S9|<=((0:ℕ):E)/S9:=by norm_num
   refine⟨⟨((e*aN 1+g*aN 2:ℤ):E)/(100000000*Dbox*z9),(h7:E)/100000000000000000,(h8:E)/100000000000000000,(h9:E)/100000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_,k1 _,k0 _,k1 _,k0 _,k1 _,k0 _,q,q,q,q,q,q,q,q,q,q,q,q,q,q,q,q,by norm_num,?_⟩⟩
   . exact (le_of_eq (by dsimp only[D];push_cast;field_simp [j2.ne',j1.ne',b1.ne'])).trans
       (xe (a:=(e*aN 1+g*aN 2)*S9) (b:=100000000*D*(z9:ℤ)) (by unfold z9;positivity))
   . intro m n o _ _ _;dsimp only[F0,d,wL,e,g,h7,h8,h9,D];rw[hD17];push_cast
     exact le_of_eq (by field_simp [j1.ne',b1.ne'];ring)
 have d9:∀{c0 c1 c2 c3:ℕ},c0<=z9/\c1<=z9/\c2<=z9/\c3<=z9/\(c0 < z9\/c1 < z9\/c2 < z9\/c3 < z9)->c4*c0+d0*c1+d1*c2+d2*c3 < 100000000*Dbox*z9:=by
   rintro c0 c1 c2 c3 ⟨q,h1,h2,h3,hor⟩;have hp0:0 < c4:=by omega
   have hp1:0 < d0:=(by omega);have hp2:0 < d1:=(by omega);have hp3:0 < d2:=(by omega);rw[<-h5,Nat.add_mul,Nat.add_mul,Nat.add_mul]
   rcases hor with h | h | h | h <;> nlinarith only [q,h1,h2,h3,h,hp0,hp1,hp2,hp3]
 have h4:∀(m n o:E) (c0 c1 c2 c3:ℕ),((c4*c0+d0*c1+d1*c2+d2*c3:ℕ):E)/((100000000*Dbox*z9:ℕ):E)+((-98688*(c0:ℤ)+9698*(c1:ℤ)+12908*(c2:ℤ)+76082*(c3:ℤ):ℤ):E)/((100000*z9:ℕ):E)*m+((16054*(c0:ℤ)+67442*(c1:ℤ)+72068*(c2:ℤ)-155564*(c3:ℤ):ℤ):E)/((100000*z9:ℕ):E)*n+((1717*(c0:ℤ)-73195*(c1:ℤ)+68114*(c2:ℤ)+3364*(c3:ℤ):ℤ):E)/((100000*z9:ℕ):E)*o=d m n o 0*((c0:E)/z9)+d m n o 1*((c1:E)/z9)+d m n o 2*((c2:E)/z9)+d m n o 3*((c3:E)/z9):=by
   intro m n o c0 c1 c2 c3;dsimp only[d,wL];push_cast
   rw[show (c4:E)=a3 by exact_mod_cast G1 v.le,
     show (d0:E)=e by exact_mod_cast G1 a0.le,
     show (d1:E)=g by exact_mod_cast G1 a1.le,
     show (d2:E)=b0 by exact_mod_cast G1 a2.le]
   dsimp only[a3,e,g,b0,D];push_cast;field_simp [j1.ne',b1.ne'];ring
 have hs:∀{k:ℕ} (wN c0 c1 c2 c3:ℕ) (isPos:Bool) {acc:yi} {F:E->E->E->E},(c0<=z9/\c1<=z9/\c2<=z9/\c3<=z9/\(c0 < z9\/c1 < z9\/c2 < z9\/c3 < z9))->rL k acc ((b3:E)/Dbox) ((b4:E)/Dbox) ((b5:E)/Dbox) F->rL (k+1) (vV c4 d0 d1 d2 b3 b4 b5 Dbox wN c0 c1 c2 c3 isPos acc)
       ((b3:E)/Dbox) ((b4:E)/Dbox) ((b5:E)/Dbox)
       (fun m n o=>F m n o+(if isPos then (1:E) else -1)*((wN:E)/z9) *negMulLog (d m n o 0*((c0:E)/z9)+d m n o 1*((c1:E)/z9)+d m n o 2*((c2:E)/z9)+d m n o 3*((c3:E)/z9))):=by
   intro k wN c0 c1 c2 c3 isPos acc F hlt hi
   convert qI (wN:=wN) (isPos:=isPos) b2 (d9 hlt) hi using 1
   ext m n o;rw[h4]
 have r:∀x y:Fin 3,zW x y < z9:=(by decide);have u:∀x z:Fin 3,zX x z < z9:=(by decide);have q:(0:ℕ) < z9:=(by decide);have z0:=_H z9
 have sY {k acc F} (w:ℕ) (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) w (zW 0 j) (zW 1 j) (zW 2 j) (zW 0 j) true ⟨(r 0 j).le,(r 1 j).le,(r 2 j).le,(r 0 j).le,Or.inl (r 0 j)⟩;have sZ {k acc F} (w:ℕ) (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) w (zX 0 j) (zX 1 j) (zX 2 j) (zX 0 j) true ⟨(u 0 j).le,(u 1 j).le,(u 2 j).le,(u 0 j).le,Or.inl (u 0 j)⟩;have k2 {k acc F} (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) z9 (zW 0 j) (zW 1 j) 0 0 false ⟨(r 0 j).le,(r 1 j).le,z0,z0,Or.inl (r 0 j)⟩;have sY1 {k acc F} (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) z9 0 0 (zW 2 j) (zW 0 j) false ⟨z0,z0,(r 2 j).le,(r 0 j).le,Or.inl q⟩;have sZ0 {k acc F} (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) z9 (zX 0 j) 0 (zX 2 j) 0 false ⟨(u 0 j).le,z0,(u 2 j).le,z0,Or.inl (u 0 j)⟩;have sZ1 {k acc F} (j:Fin 3):=hs (k:=k) (acc:=acc) (F:=F) z9 0 (zX 1 j) 0 (zX 0 j) false ⟨z0,(u 1 j).le,z0,(u 0 j).le,Or.inl q⟩
 have i2:=e1
   |> sY (z9-xM) 0 |> sY (z9-xM) 1 |> sY (z9-xM) 2 |> sZ xM 0 |> sZ xM 1 |> sZ xM 2
   |> hs z9 z9 0 0 0 true ⟨E4 _,z0,z0,z0,Or.inr (Or.inl q)⟩ |> hs z9 0 z9 0 0 true ⟨z0,E4 _,z0,z0,Or.inl q⟩
   |> hs z9 0 0 z9 0 true ⟨z0,z0,E4 _,z0,Or.inl q⟩ |> hs z9 0 0 0 z9 true ⟨z0,z0,z0,E4 _,Or.inl q⟩
   |> k2 0 |> k2 1 |> k2 2 |> sY1 0 |> sY1 1 |> sY1 2 |> sZ0 0 |> sZ0 1 |> sZ0 2 |> sZ1 0 |> sZ1 1 |> sZ1 2
 set acc:=tT c4 d0 d1 d2 b3 b4 b5 Dbox b8;have e3:rL 22 acc ((b3:E)/Dbox) ((b4:E)/Dbox) ((b5:E)/Dbox) _:=i2;have e0:¬ ((!acc.ok)=true):=(by intro h;rw[_X h]at i;simp at i);rw[_Y e0]at i
 have e2:acc.ok=true:=Bool.eq_true_of_not_eq_false (fun h=>e0 (by simp[h]))
 rcases e3 e2 with ⟨W⟩;let Gbox:E->E->E->E:=fun m n o=>xm 0 1 2 0 (d m n o)
 let WG:wo 22 acc ((b3:E)/Dbox) ((b4:E)/Dbox) ((b5:E)/Dbox) Gbox:=
   { W with hF:=fun m n o hx0 hx1 hx2=>(by
       refine B6 (le_of_eq ?_) (W.hF m n o hx0 hx1 hx2)
       have i1:F0 m n o=d m n o 0*zf 0+d m n o 1*zf 1+d m n o 2*zf 2+d m n o 3*zf 0:=by
         dsimp only[F0];rw[yO 1,yO 2,show zf 0=0 by unfold zf;norm_num];ring
       dsimp only[Gbox];unfold xm z7;rw[i1,wb.symm,<-tl,D8 b1.ne'];simp only[_b,Fin.sum_univ_two,_A,_B,↓reduceIte,Bool.false_eq_true,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one,yt,yu,Nat.cast_zero,zero_div,B3,B4,B5,B1,_V,neg_mul];ring) }
 have hle:=qi b2 (pq b2 WG) i (y0-(d3:E)/Dbox) (y1-(d5:E)/Dbox) (y2-(d7:E)/Dbox) hy0 hy1 hy2;simpa only [Gbox,d,add_sub_cancel] using hle
lemma wV :∀(d:ℕ) (n o q:ℤ) (i j m Dbox:ℕ) (st:List ℕ×ℕ×ℕ),0 < Dbox-> (zu d n o q i j m Dbox st).isSome=true-> ∀y0 y1 y2:E,
       |y0-(n:E)/(Dbox:E)|<=(i:E)/(Dbox:E)->
       |y1-(o:E)/(Dbox:E)|<=(j:E)/(Dbox:E)->
       |y2-(q:E)/(Dbox:E)|<=(m:E)/(Dbox:E)->xm 0 1 2 0 (wL y0 y1 y2)<=(zs:E)/(S9:E)
 | 0,_,_,_,_,_,_,_,_,_,h=>by simp[zu]at h
 | d+1,n,o,q,i,j,m,Dbox,st,hDbox,h=>by
   intro y0 y1 y2 hy0 hy1 hy2;unfold zu at h
   rcases hnb:qY st with _ | ⟨op,st1⟩
   . rw[hnb]at h;simp at h
   rw[hnb]at h;dsimp only at h;have z:0 < 2*Dbox:=by omega
   have v:(0:E) < Dbox:=C3.mpr hDbox
   have r:∀{y:E} {g:ℤ} {e:ℕ},|y-(g:E)/Dbox|<=(e:E)/Dbox->
       |y-((2*g:ℤ):E)/((2*Dbox:ℕ):E)|<=((2*e:ℕ):E)/((2*Dbox:ℕ):E):=fun hy=>by
     push_cast;rwa [mul_div_mul_left _ _ (by norm_num:(2:E)≠0),mul_div_mul_left _ _ (by norm_num:(2:E)≠0)]
   have hl:∀{y:E} {g:ℤ} {e:ℕ},|y-(g:E)/Dbox|<=(e:E)/Dbox->y<=(g:E)/Dbox->
       |y-((2*g-(e:ℤ):ℤ):E)/((2*Dbox:ℕ):E)|<=(e:E)/((2*Dbox:ℕ):E):=fun {y g e} hy hle=>by
     rw[abs_le]at hy ⊢;push_cast
     have:(2*(g:E)-e)/(2*Dbox)=(g:E)/Dbox-(e:E)/(2*Dbox):=by field_simp [v.ne']
     have:(e:E)/(2*Dbox)=((e:E)/Dbox)/2:=by ring
     constructor <;> linarith[hy.1]
   have hg:∀{y:E} {g:ℤ} {e:ℕ},|y-(g:E)/Dbox|<=(e:E)/Dbox->(g:E)/Dbox<=y->
       |y-((2*g+(e:ℤ):ℤ):E)/((2*Dbox:ℕ):E)|<=(e:E)/((2*Dbox:ℕ):E):=fun {y g e} hy hge=>by
     rw[abs_le]at hy ⊢;push_cast
     have:(2*(g:E)+e)/(2*Dbox)=(g:E)/Dbox+(e:E)/(2*Dbox):=by field_simp [v.ne']
     have:(e:E)/(2*Dbox)=((e:E)/Dbox)/2:=by ring
     constructor <;> linarith[hy.2]
   have u:=fun {a0 a1 a2:ℤ} {b0 b1 b2:ℕ} {s} hs h0 h1 h2=>wV d a0 a1 a2 b0 b1 b2 (2*Dbox) s z hs y0 y1 y2 h0 h1 h2;split_ifs at h with hop3 hchk hop0 hop1
   . exact tf hDbox hchk y0 y1 y2 hy0 hy1 hy2
   . simp at h
   . rcases h1:zu d (2*n-i) (2*o) (2*q) i (2*j) (2*m) (2*Dbox) st1 with _ | st2
     . rw[h1]at h;simp at h
     rw[h1]at h;rcases le_total y0 ((n:E)/Dbox) with hle | hge
     . exact u (by rw[h1];rfl) (hl hy0 hle) (r hy1) (r hy2)
     . exact u h (hg hy0 hge) (r hy1) (r hy2)
   . rcases h1:zu d (2*n) (2*o-j) (2*q) (2*i) j (2*m) (2*Dbox) st1 with _ | st2
     . rw[h1]at h;simp at h
     rw[h1]at h;rcases le_total y1 ((o:E)/Dbox) with hle | hge
     . exact u (by rw[h1];rfl) (r hy0) (hl hy1 hle) (r hy2)
     . exact u h (r hy0) (hg hy1 hge) (r hy2)
   . rcases h1:zu d (2*n) (2*o) (2*q-m) (2*i) (2*j) m (2*Dbox) st1 with _ | st2
     . rw[h1]at h;simp at h
     rw[h1]at h;rcases le_total y2 ((q:E)/Dbox) with hle | hge
     . exact u (by rw[h1];rfl) (r hy0) (r hy1) (hl hy2 hle)
     . exact u h (r hy0) (r hy1) (hg hy2 hge)
end
def od:List ℕ:=[0xf27cfb72f3c92f7ef93f2fc9fcbf249f3be7ef93ef9fbe4bef9fbe4fbe7ef924,0x3f2f9f73cbce4f3cbc]
def pJ:P0 ((zu 20 (0) (-12000) (-72000) 4000 12000 24000 800000 (od,0,128)).isSome=true):=⟨rfl⟩
def oe:List ℕ:=[0xed2f93fed3cbe4be4f7fbe4fb7ed2f3c92fd3fb49fb73dcbe73cf2f9f4bcf724,0x3ffb4f]
def pM:P0 ((zu 20 (0) (-12000) (-24000) 4000 12000 24000 800000 (oe,0,128)).isSome=true):=⟨rfl⟩
def og:List ℕ:=[0x7cf2fe73df493cf2f73c9f3f9cbdf4fbe7249fe73ef9fe4bef39fe4fbe7ef924,0x3f9f4fe7fc92fcbcfef92]
def pN:P0 ((zu 20 (0) (12000) (-72000) 4000 12000 24000 800000 (og,0,128)).isSome=true):=⟨rfl⟩
def oh:List ℕ:=[0xefeff93fe493fbfe4f2493df3cbdfbe4fbe7ef9249fcbefe73f9c9cfbdcf2724,0x3cfd2f]
def pO:P0 ((zu 20 (0) (12000) (-24000) 4000 12000 24000 800000 (oh,0,128)).isSome=true):=⟨rfl⟩
def oi:List ℕ:=[0xdfb7ed3fbe4be4ff3fb4be4ffb4fed2f92f92fed3f49fcbe73dcfb72f9cbcf24,0x3e]
def pP:P0 ((zu 20 (0) (-12000) (24000) 4000 12000 24000 800000 (oi,0,128)).isSome=true):=⟨rfl⟩
def oj:List ℕ:=[0x3ef9fbe4f3be7f72f92fbe7d3fbe49fb73edcbcf24]
def pQ:P0 ((zu 20 (0) (-12000) (72000) 4000 12000 24000 800000 (oj,0,128)).isSome=true):=⟨rfl⟩
def ol:List ℕ:=[0xf4f2fe7efbe7ef93dfbe493fbfbcff924feff93fe49249f3befc9cfdcfe72724,0x3]
def pS:P0 ((zu 20 (0) (12000) (24000) 4000 12000 24000 800000 (ol,0,128)).isSome=true):=⟨rfl⟩
def om:List ℕ:=[0x3f9fe4fe7f92fbfb727ef3c93cefef93c9f3cbfe7249f73cbef9cfe724]
def pT:P0 ((zu 20 (0) (12000) (72000) 4000 12000 24000 800000 (om,0,128)).isSome=true):=⟨rfl⟩
theorem rq (i h e:E) (n:|i|<=500/100000) (o:|h|<=3000/100000) (q:|e|<=12000/100000):xm 0 1 2 0 (wL i h e)<=-10647120/10^7:=by
 rw[<-show (zs:E)/S9=-10647120/10^7 by unfold zs S9;norm_num]
 rw[abs_le]at n o q
 have r:|i-((0:ℤ):E)/((800000:ℕ):E)|<=((4000:ℕ):E)/((800000:ℕ):E):=abs_le.mpr ⟨by linarith,by linarith⟩
 have g:∀{j m:ℤ} {w:List ℕ},(zu 20 0 j m 4000 12000 24000 800000 (w,0,128)).isSome=true->
     |h-(j:E)/((800000:ℕ):E)|<=((12000:ℕ):E)/((800000:ℕ):E)->
     |e-(m:E)/((800000:ℕ):E)|<=((24000:ℕ):E)/((800000:ℕ):E)->xm 0 1 2 0 (wL i h e)<=(zs:E)/S9:=fun hc h1 h2=>wV _ _ _ _ _ _ _ _ _ (by norm_num) hc i h e r h1 h2
 by_cases h1:h<=0
 . have d:|h-((-12000:ℤ):E)/((800000:ℕ):E)|<=((12000:ℕ):E)/((800000:ℕ):E):=abs_le.mpr ⟨by linarith,by linarith⟩
   by_cases h2:e<=0 <;> [by_cases h3:e<=-6000/100000;by_cases h3:e<=6000/100000]
   . exact g pJ.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pM.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pP.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pQ.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
 . have d:|h-((12000:ℤ):E)/((800000:ℕ):E)|<=((12000:ℕ):E)/((800000:ℕ):E):=abs_le.mpr ⟨by linarith,by linarith⟩
   by_cases h2:e<=0 <;> [by_cases h3:e<=-6000/100000;by_cases h3:e<=6000/100000]
   . exact g pN.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pO.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pS.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
   . exact g pT.1 d (abs_le.mpr ⟨by linarith,by linarith⟩)
end Nc
end
set_option maxHeartbeats 3000000 in
section
namespace Nd
open N4 N5 N8 N9
open Na Nb Nc
structure xw where
 x0:ℕ
 x1:ℕ
 x2:ℕ
 x3:ℕ
 kVal:ℤ
def vS (f0 f1 f2 f3:Fin 3) (D:ℕ) (d e g h:ℕ):xw:=
 let DD:=D*z9;let o:=zv (((d:ℤ)*aN f0+(e:ℤ)*aN f1+(g:ℤ)*aN f2+(h:ℤ)*aN f3)*S9) (DD:ℤ);let m:ℕ:=vT (d+e) D+vT (g+h) D;let n:ℕ:=vT (d+g) D+vT (e+h) D;let i:ℕ:=y4 (d*zW f0 0+e*zW f1 0) DD+y4 (d*zW f0 1+e*zW f1 1) DD+y4 (d*zW f0 2+e*zW f1 2) DD+y4 (g*zW f2 0+h*zW f3 0) DD+y4 (g*zW f2 1+h*zW f3 1) DD+y4 (g*zW f2 2+h*zW f3 2) DD;let j:ℕ:=y4 (d*zX f0 0+g*zX f2 0) DD+y4 (d*zX f0 1+g*zX f2 1) DD+y4 (d*zX f0 2+g*zX f2 2) DD+y4 (e*zX f1 0+h*zX f3 0) DD+y4 (e*zX f1 1+h*zX f3 1) DD+y4 (e*zX f1 2+h*zX f3 2) DD
 ⟨d,e,g,h,o+((m+n:ℕ):ℤ)-((i+j:ℕ):ℤ)⟩
def x6 (v:xw):xw:=⟨2*v.x0,2*v.x1,2*v.x2,2*v.x3,v.kVal⟩
structure zY where
 v0:xw
 v1:xw
 v2:xw
 v3:xw
def oC (s0 s1 s2 d e g:ℕ):ℕ:=
 let m:=max (max (max s0 s1) (max s2 d)) (max e g)
 if s0==m then 0 else if s1==m then 1 else if s2==m then 2
 else if d==m then 3 else if e==m then 4 else 5
def yP (T:zY) (D d:ℕ):ℕ:=
 let o:=T.v0.x0+T.v1.x0+T.v2.x0+T.v3.x0;let q:=T.v0.x1+T.v1.x1+T.v2.x1+T.v3.x1;let r:=T.v0.x2+T.v1.x2+T.v2.x2+T.v3.x2;let u:=T.v0.x3+T.v1.x3+T.v2.x3+T.v3.x3;let v:=d*o+D;let y:=d*q+D;let z:=d*r+D;let d3:=d*u+D
 let h (e g:xw):ℕ:=
   let i:=(e.x0-g.x0)+(g.x0-e.x0);let j:=(e.x1-g.x1)+(g.x1-e.x1);let m:=(e.x2-g.x2)+(g.x2-e.x2);let n:=(e.x3-g.x3)+(g.x3-e.x3)
   (i*i*1000000)/v+(j*j*1000000)/y+(m*m*1000000)/z+(n*n*1000000)/d3
 oC (h T.v0 T.v1) (h T.v0 T.v2) (h T.v0 T.v3) (h T.v1 T.v2) (h T.v1 T.v3) (h T.v2 T.v3)
def xZ (f0 f1 f2 f3:Fin 3) (D op:ℕ) (T:zY):zY×zY:=
 let D2:=2*D
 if op==0 then
   let m:=vS f0 f1 f2 f3 D2 (T.v0.x0+T.v1.x0) (T.v0.x1+T.v1.x1) (T.v0.x2+T.v1.x2) (T.v0.x3+T.v1.x3)
   (⟨x6 T.v0,m,x6 T.v2,x6 T.v3⟩,⟨m,x6 T.v1,x6 T.v2,x6 T.v3⟩)
 else if op==1 then
   let m:=vS f0 f1 f2 f3 D2 (T.v0.x0+T.v2.x0) (T.v0.x1+T.v2.x1) (T.v0.x2+T.v2.x2) (T.v0.x3+T.v2.x3)
   (⟨x6 T.v0,x6 T.v1,m,x6 T.v3⟩,⟨m,x6 T.v1,x6 T.v2,x6 T.v3⟩)
 else if op==2 then
   let m:=vS f0 f1 f2 f3 D2 (T.v0.x0+T.v3.x0) (T.v0.x1+T.v3.x1) (T.v0.x2+T.v3.x2) (T.v0.x3+T.v3.x3)
   (⟨x6 T.v0,x6 T.v1,x6 T.v2,m⟩,⟨m,x6 T.v1,x6 T.v2,x6 T.v3⟩)
 else if op==3 then
   let m:=vS f0 f1 f2 f3 D2 (T.v1.x0+T.v2.x0) (T.v1.x1+T.v2.x1) (T.v1.x2+T.v2.x2) (T.v1.x3+T.v2.x3)
   (⟨x6 T.v0,x6 T.v1,m,x6 T.v3⟩,⟨x6 T.v0,m,x6 T.v2,x6 T.v3⟩)
 else if op==4 then
   let m:=vS f0 f1 f2 f3 D2 (T.v1.x0+T.v3.x0) (T.v1.x1+T.v3.x1) (T.v1.x2+T.v3.x2) (T.v1.x3+T.v3.x3)
   (⟨x6 T.v0,x6 T.v1,x6 T.v2,m⟩,⟨x6 T.v0,m,x6 T.v2,x6 T.v3⟩)
 else
   let m:=vS f0 f1 f2 f3 D2 (T.v2.x0+T.v3.x0) (T.v2.x1+T.v3.x1) (T.v2.x2+T.v3.x2) (T.v2.x3+T.v3.x3)
   (⟨x6 T.v0,x6 T.v1,x6 T.v2,m⟩,⟨x6 T.v0,x6 T.v1,m,x6 T.v3⟩)
def nB:ℕ->ℕ×ℕ×ℕ×ℕ
 | 0=>(1,1,1,1)
 | 1=>(3,1,1,1) | 2=>(1,3,1,1) | 3=>(1,1,3,1) | 4=>(1,1,1,3)
 | 5=>(7,1,1,1) | 6=>(1,7,1,1) | 7=>(1,1,7,1) | 8=>(1,1,1,7)
 | 9=>(15,1,1,1) | 10=>(1,15,1,1) | 11=>(1,1,15,1) | 12=>(1,1,1,15)
 | 13=>(3,3,1,1) | 14=>(3,1,3,1) | 15=>(3,1,1,3)
 | 16=>(1,3,3,1) | 17=>(1,3,1,3) | 18=>(1,1,3,3)
 | 19=>(7,7,1,1) | 20=>(7,1,7,1) | 21=>(7,1,1,7)
 | 22=>(1,7,7,1) | 23=>(1,7,1,7) | 24=>(1,1,7,7)
 | 25=>(1,5,5,5) | 26=>(5,1,5,5) | 27=>(5,5,1,5) | 28=>(5,5,5,1)
 | _=>(1,1,1,1)
def mf (T:zY) (D q:ℕ):(ℕ×ℕ)×(ℕ×ℕ)×(ℕ×ℕ)×(ℕ×ℕ):=
 let y:=q-1;let (w0,w1,w2,w3):=nB (y/4);let d:=y % 4;let (num,den):=if d=0 then (1,1) else if d=1 then (3,4) else if d=2 then (1,2) else (1,4);let e:=w0*T.v0.x0+w1*T.v1.x0+w2*T.v2.x0+w3*T.v3.x0;let g:=w0*T.v0.x1+w1*T.v1.x1+w2*T.v2.x1+w3*T.v3.x1;let h:=w0*T.v0.x2+w1*T.v1.x2+w2*T.v2.x2+w3*T.v3.x2;let i:=w0*T.v0.x3+w1*T.v1.x3+w2*T.v2.x3+w3*T.v3.x3;let r:=(w0+w1+w2+w3)*D;let j:=e+g;let m:=h+i;let n:=e+h;let o:=g+i;let f (z u v:ℕ):ℕ×ℕ:=((den-num)*u*v+num*z*r,den*u*v)
 (f e j n,f g j o,f h m n,f i m o)
def yn (T:zY) (D:ℕ) (f0 f1 f2 f3:Fin 3) (a0:ℕ):Bool:=
 let c0:=T.v0.x0+T.v1.x0+T.v2.x0+T.v3.x0;let c1:=T.v0.x1+T.v1.x1+T.v2.x1+T.v3.x1;let c2:=T.v0.x2+T.v1.x2+T.v2.x2+T.v3.x2;let c3:=T.v0.x3+T.v1.x3+T.v2.x3+T.v3.x3;let cD:=4*D;let i:=cD*z9;let DDD:=D*z9*z9;let a1:ℕ:=z9-xM;let a2:ℕ:=xM;let a3:=(zK (c0*zW f0 0+c1*zW f1 0+c2*zW f2 0+c3*zW f3 0) i).2;let b0:=(zK (c0*zW f0 1+c1*zW f1 1+c2*zW f2 1+c3*zW f3 1) i).2;let b1:=(zK (c0*zW f0 2+c1*zW f1 2+c2*zW f2 2+c3*zW f3 2) i).2;let b2:=(zK (c0*zX f0 0+c1*zX f1 0+c2*zX f2 0+c3*zX f3 0) i).2;let b3:=(zK (c0*zX f0 1+c1*zX f1 1+c2*zX f2 1+c3*zX f3 1) i).2;let b4:=(zK (c0*zX f0 2+c1*zX f1 2+c2*zX f2 2+c3*zX f3 2) i).2
 let g (v:xw):ℤ:=
   let e2:=v.x0*zW f0 0+v.x1*zW f1 0+v.x2*zW f2 0+v.x3*zW f3 0;let e3:=v.x0*zW f0 1+v.x1*zW f1 1+v.x2*zW f2 1+v.x3*zW f3 1;let h0:=v.x0*zW f0 2+v.x1*zW f1 2+v.x2*zW f2 2+v.x3*zW f3 2;let t1:ℕ:=(a1*(e2*a3+e3*b0+h0*b1)+DDD-1)/DDD;let h1:=v.x0*zX f0 0+v.x1*zX f1 0+v.x2*zX f2 0+v.x3*zX f3 0;let h2:=v.x0*zX f0 1+v.x1*zX f1 1+v.x2*zX f2 1+v.x3*zX f3 1;let h3:=v.x0*zX f0 2+v.x1*zX f1 2+v.x2*zX f2 2+v.x3*zX f3 2;let t2:ℕ:=(a2*(h1*b2+h2*b3+h3*b4)+DDD-1)/DDD
   ((t1+t2:ℕ):ℤ)+v.kVal
 let l0:=g T.v0;let l1:=g T.v1;let l2:=g T.v2;let l3:=g T.v3
 if a0=0 then
   decide (l0<=zs/\l1<=zs/\l2<=zs/\l3<=zs)
 else
   let rs:=mf T D a0;let r:=rs.1.1;let j:=rs.1.2;let u:=rs.2.1.1;let m:=rs.2.1.2;let y:=rs.2.2.1.1;let n:=rs.2.2.1.2;let z:=rs.2.2.2.1;let o:=rs.2.2.2.2
   if r=0\/u=0\/y=0\/z=0\/j=0\/m=0\/n=0\/o=0 then false
   else
     let d7:=ye r j;let d9:=ye u m;let e0:=ye y n;let e1:=ye z o;let h (li:ℤ) (v:xw):ℤ:=li+zv (-((v.x0:ℤ)*d7+(v.x1:ℤ)*d9+(v.x2:ℤ)*e0+(v.x3:ℤ)*e1)) (D:ℤ)-S9;let L0:=h l0 T.v0;let L1:=h l1 T.v1;let L2:=h l2 T.v2;let L3:=h l3 T.v3;let D2:=D*D
     let e (Lj:ℤ) (v:xw):Bool:=
       let u0:=v.x0+v.x1;let u1:=v.x2+v.x3;let w0:=v.x0+v.x2;let w1:=v.x1+v.x3;let q:ℕ:=(u0*w0*r*1000000000+D2*j-1)/(D2*j)+(u0*w1*u*1000000000+D2*m-1)/(D2*m)+(u1*w0*y*1000000000+D2*n-1)/(D2*n)+(u1*w1*z*1000000000+D2*o-1)/(D2*o);decide (Lj+(q:ℤ)<=zs)
     let d (Lj Lk:ℤ) (va vb:xw):Bool:=
       let b5:=va.x0+va.x1;let c4:=va.x2+va.x3;let d1:=va.x0+va.x2;let d3:=va.x1+va.x3;let b8:=vb.x0+vb.x1;let d0:=vb.x2+vb.x3;let d2:=vb.x0+vb.x2;let d5:=vb.x1+vb.x3;let q:ℕ:=((b5*d2+b8*d1)*r*1000000000+2*D2*j-1)/(2*D2*j)+((b5*d5+b8*d3)*u*1000000000+2*D2*m-1)/(2*D2*m)+((c4*d2+d0*d1)*y*1000000000+2*D2*n-1)/(2*D2*n)+((c4*d5+d0*d3)*z*1000000000+2*D2*o-1)/(2*D2*o);decide (zv (Lj+Lk) 2+(q:ℤ)<=zs)
     e L0 T.v0 && e L1 T.v1 && e L2 T.v2 && e L3 T.v3 &&
     d L0 L1 T.v0 T.v1 && d L0 L2 T.v0 T.v2 && d L0 L3 T.v0 T.v3 &&
     d L1 L2 T.v1 T.v2 && d L1 L3 T.v1 T.v3 && d L2 L3 T.v2 T.v3
def wz:ℤ:=999995651266176
def yC (v:xw) (D:ℕ):Bool:=
 let DI:ℤ:=(D:ℤ);let d:ℤ:=(v.x0:ℤ)*100000000-1350213*DI;let e:ℤ:=(v.x1:ℤ)*100000000-17256309*DI;let g:ℤ:=(v.x2:ℤ)*100000000-12293208*DI;let h:=-9868761648*d+969761400*e+1290870444*g;let i:=1605370632*d+6744197468*e+7206816694*g;let j:=171625872*d-7319471816*e+6811407788*g;let yj (x:ℤ):ℤ:=if x < 0 then -x else x;decide (yj h*100<=500*DI*wz/\yj i*100<=3000*DI*wz/\yj j*100<=12000*DI*wz)
def vH (T:zY) (D:ℕ):Bool:=yC T.v0 D && yC T.v1 D && yC T.v2 D && yC T.v3 D
def vf (d:List ℕ×ℕ×ℕ):Option (ℕ×(List ℕ×ℕ×ℕ)):=
 let (ws,w,idx):=d
 if idx < 256 then some ((w/2^idx) % 2,(ws,w,idx+1))
 else match ws with
   | []=>none
   | w' :: rest=>some (w' % 2,(rest,w',1))
def rz:ℕ->List ℕ×ℕ×ℕ->Option (ℕ×(List ℕ×ℕ×ℕ))
 | 0,st=>some (0,st)
 | k+1,st=>
   match vf st with
   | none=>none
   | some (b,st1)=>
     match rz k st1 with
     | none=>none
     | some (rest,st2)=>some (b+2*rest,st2)
def uu (f0 f1 f2 f3:Fin 3) (d:Bool) (T:zY) (D:ℕ) (e:List ℕ×ℕ×ℕ):Option (List ℕ×ℕ×ℕ):=
 match vf e with
 | none=>none
 | some (b0,st2)=>
   if b0=0 then
     if yn T D f0 f1 f2 f3 0 then some st2 else none
   else
     match vf st2 with
     | none=>none
     | some (b1,st3)=>
       if b1=0 then
         if yn T D f0 f1 f2 f3 1 then some st3 else none
       else
         match rz 7 st3 with
         | none=>none
         | some (mode,st4)=>
           if mode=127 then
             if d && vH T D then some st4 else none
           else
             if yn T D f0 f1 f2 f3 mode then some st4 else none
def tW (f0 f1 f2 f3:Fin 3) (d:ℕ) (e:Bool) (rec:zY->ℕ->(List ℕ×ℕ×ℕ)->Option (List ℕ×ℕ×ℕ)) (T:zY) (D:ℕ) (g:List ℕ×ℕ×ℕ):Option (List ℕ×ℕ×ℕ):=
 match vf g with
 | none=>none
 | some (b,st1)=>
   if b=0 then
     let op:=yP T D d;let p:=xZ f0 f1 f2 f3 D op T
     match rec p.1 (2*D) st1 with
     | none=>none
     | some st2=>rec p.2 (2*D) st2
   else
     uu f0 f1 f2 f3 e T D st1
def yg (f0 f1 f2 f3:Fin 3) (d:ℕ) (e:Bool):ℕ->zY->ℕ->(List ℕ×ℕ×ℕ)->Option (List ℕ×ℕ×ℕ)
 | 0,_,_,_=>none
 | fuel+1,T,D,st=>tW f0 f1 f2 f3 d e (yg f0 f1 f2 f3 d e fuel) T D st
def uL (f0 f1 f2 f3:Fin 3):zY:=⟨vS f0 f1 f2 f3 1 1 0 0 0,vS f0 f1 f2 f3 1 0 1 0 0,vS f0 f1 f2 f3 1 0 0 1 0,vS f0 f1 f2 f3 1 0 0 0 1⟩
noncomputable section
def xw.pmf (v:xw) (D:ℕ):Fin 4->E
 | 0=>(v.x0:E)/(D:E)
 | 1=>(v.x1:E)/(D:E)
 | 2=>(v.x2:E)/(D:E)
 | 3=>(v.x3:E)/(D:E)
def pm (f0 f1 f2 f3:Fin 3) (p:Fin 4->E):E:=(p 0*zf f0+p 1*zf f1+p 2*zf f2+p 3*zf f3)+(negMulLog (p 0+p 1)+negMulLog (p 2+p 3))+(negMulLog (p 0+p 2)+negMulLog (p 1+p 3)) -
 (∑y:Fin 3,negMulLog (p 0*z3 f0 y+p 1*z3 f1 y)+∑y:Fin 3,negMulLog (p 2*z3 f2 y+p 3*z3 f3 y)) -
 (∑z:Fin 3,negMulLog (p 0*z4 f0 z+p 2*z4 f2 z)+∑z:Fin 3,negMulLog (p 1*z4 f1 z+p 3*z4 f3 z))
def vL (f0 f1 f2 f3:Fin 3) (D:ℕ) (v:xw):Prop:=v.x0+v.x1+v.x2+v.x3=D/\pm f0 f1 f2 f3 (v.pmf D)<=(v.kVal:E)/(S9:E)
def zV (f0 f1 f2 f3:Fin 3) (D:ℕ) (T:zY):Prop:=vL f0 f1 f2 f3 D T.v0/\vL f0 f1 f2 f3 D T.v1/\vL f0 f1 f2 f3 D T.v2/\vL f0 f1 f2 f3 D T.v3
def yo (T:zY) (D:ℕ) (p:Fin 4->E):Prop:=∃ l0 l1 l2 l3:E,0<=l0/\0<=l1/\0<=l2/\0<=l3/\l0+l1+l2+l3=1/\∀i:Fin 4,p i=l0*T.v0.pmf D i+l1*T.v1.pmf D i+l2*T.v2.pmf D i+l3*T.v3.pmf D i
lemma t8 {a b:ℕ} (d:0 < b):(a:E)/(b:E)<=(((a+b-1)/b:ℕ):E):=by
 rw[B9 (C3.mpr d)]
 exact_mod_cast (by have:=Nat.div_add_mod (a+b-1) b;have:=_I (a+b-1) d;rw[A4];omega:a<=(a+b-1)/b*b)
lemma po (x:Fin 3):zW x 0+zW x 1+zW x 2=z9:=by fin_cases x <;> decide
lemma pp (x:Fin 3):zX x 0+zX x 1+zX x 2=z9:=by fin_cases x <;> decide
lemma ow (x y:Fin 3):0 < zW x y:=by fin_cases x <;> fin_cases y <;> decide
lemma ox (x z:Fin 3):0 < zX x z:=by fin_cases x <;> fin_cases z <;> decide
lemma oG (x y:Fin 3):zW x y<=z9:=by fin_cases x <;> fin_cases y <;> decide
lemma oH (x z:Fin 3):zX x z<=z9:=by fin_cases x <;> fin_cases z <;> decide
lemma vm {f0 f1 f2 f3:Fin 3} {D d e g i:ℕ} (hD:0 < D) (u:d+e+g+i=D):vL f0 f1 f2 f3 D (vS f0 f1 f2 f3 D d e g i):=by
 refine⟨u,?_⟩;have hS:=yX;have hC:(0:E) < z9:=by unfold z9;norm_num
 have a0:(0:E) < D:=C3.mpr hD;have o:0 < D*z9:=by unfold z9;positivity
 have a1:(d:E)/D*zf f0+(e:E)/D*zf f1+(g:E)/D*zf f2+(i:E)/D*zf f3<=((zv (((d:ℤ)*aN f0+(e:ℤ)*aN f1+(g:ℤ)*aN f2+(i:ℤ)*aN f3)*S9) ((D*z9:ℕ):ℤ):ℤ):E)/S9:=by
   rw[yO,yO,yO,yO,
     show (d:E)/D*((aN f0:E)/z9)+(e:E)/D*((aN f1:E)/z9)+(g:E)/D*((aN f2:E)/z9)+(i:E)/D*((aN f3:E)/z9)=((((d:ℤ)*aN f0+(e:ℤ)*aN f1+(g:ℤ)*aN f2+(i:ℤ)*aN f3)*S9:ℤ):E)/((((D*z9:ℕ):ℤ):E)*S9) by push_cast;field_simp [a0.ne',hC.ne',hS.ne']]
   exact xe (C4.mpr o)
 have j (a b:ℕ) (q:a+b<=D):=by
   have h:=qF hD q
   rwa [show ((a+b:ℕ):E)/D=(a:E)/D+(b:E)/D by push_cast;ring]at h
 have r (TN:Fin 3->Fin 3->ℕ) (TB:Fin 3->Fin 3->E) (n:∀x y,TN x y<=z9)
     (m:∀x y,TB x y=(TN x y:E)/z9) (a b:ℕ) (v z:Fin 3) (q:a+b<=D) (y:Fin 3):=by
   have h:=qG o (by have:=n v y;have:=n z y;nlinarith:a*TN v y+b*TN z y<=D*z9)
   rwa [show ((a*TN v y+b*TN z y:ℕ):E)/((D*z9:ℕ):E)=(a:E)/D*TB v y+(b:E)/D*TB z y by
     rw[m,m];push_cast;ring]at h
 have hY:=r zW z3 oG yt;have hZ:=r zX z4 oH yu
 have y0:=hY d e f0 f1 (by omega);have y1:=hY g i f2 f3 (by omega)
 have z0:=hZ d g f0 f2 (by omega);have z1:=hZ e i f1 f3 (by omega)
 unfold pm xw.pmf vS;simp only[_A];push_cast at a1 ⊢;simp only[A0,A1]
 linarith[j d e (by omega),j g i (by omega),j d g (by omega),j e i (by omega),y0 0,y0 1,y0 2,y1 0,y1 1,y1 2,z0 0,z0 1,z0 2,z1 0,z1 1,z1 2]
lemma qw (v:xw) (D:ℕ):(x6 v).pmf (2*D)=v.pmf D:=by
 ext i;fin_cases i <;> unfold x6 xw.pmf <;> push_cast <;>
   exact mul_div_mul_left _ _ (by norm_num:(2:E)≠0)
lemma vF {f0 f1 f2 f3:Fin 3} {D:ℕ} {v:xw} (d:vL f0 f1 f2 f3 D v):vL f0 f1 f2 f3 (2*D) (x6 v):=⟨by have:=d.1;dsimp [x6];omega,by rw[qw];exact d.2⟩
lemma tL (f0 f1 f2 f3:Fin 3):zV f0 f1 f2 f3 1 (uL f0 f1 f2 f3):=⟨vm (by norm_num) (by norm_num),vm (by norm_num) (by norm_num),vm (by norm_num) (by norm_num),vm (by norm_num) (by norm_num)⟩
lemma tz {f0 f1 f2 f3:Fin 3} {p:Fin 4->E} (d:zj p):yo (uL f0 f1 f2 f3) 1 p:=⟨p 0,p 1,p 2,p 3,d.1 0,d.1 1,d.1 2,d.1 3,
  by have:=d.2;simp only[_B]at this;linarith,fun i=>by fin_cases i <;> simp[uL,vS,xw.pmf]⟩
lemma tc {f0 f1 f2 f3:Fin 3} {D op:ℕ} {T:zY} (o:0 < D) (n:zV f0 f1 f2 f3 D T):zV f0 f1 f2 f3 (2*D) (xZ f0 f1 f2 f3 D op T).1/\zV f0 f1 f2 f3 (2*D) (xZ f0 f1 f2 f3 D op T).2:=by
 rcases n with ⟨h0,h1,h2,h3⟩;have e:=vF h0;have g:=vF h1;have h:=vF h2;have i:=vF h3
 have d (j m:xw) (q:j.x0+j.x1+j.x2+j.x3=D) (r:m.x0+m.x1+m.x2+m.x3=D):=vm (f0:=f0) (f1:=f1) (f2:=f2) (f3:=f3) (by omega:0 < 2*D)
     (by omega:(j.x0+m.x0)+(j.x1+m.x1)+(j.x2+m.x2)+(j.x3+m.x3)=2*D)
 unfold xZ;split_ifs
 . exact⟨⟨e,d _ _ h0.1 h1.1,h,i⟩,⟨d _ _ h0.1 h1.1,g,h,i⟩⟩
 . exact⟨⟨e,g,d _ _ h0.1 h2.1,i⟩,⟨d _ _ h0.1 h2.1,g,h,i⟩⟩
 . exact⟨⟨e,g,h,d _ _ h0.1 h3.1⟩,⟨d _ _ h0.1 h3.1,g,h,i⟩⟩
 . exact⟨⟨e,g,d _ _ h1.1 h2.1,i⟩,⟨e,d _ _ h1.1 h2.1,h,i⟩⟩
 . exact⟨⟨e,g,h,d _ _ h1.1 h3.1⟩,⟨e,d _ _ h1.1 h3.1,h,i⟩⟩
 . exact⟨⟨e,g,h,d _ _ h2.1 h3.1⟩,⟨e,g,d _ _ h2.1 h3.1,i⟩⟩
lemma oK (f0 f1 f2 f3:Fin 3) (D:ℕ) (d e:xw) (i:Fin 4):(vS f0 f1 f2 f3 (2*D) (d.x0+e.x0) (d.x1+e.x1) (d.x2+e.x2) (d.x3+e.x3)).pmf (2*D) i=(d.pmf D i+e.pmf D i)/2:=by fin_cases i <;> unfold vS xw.pmf <;> push_cast <;> ring
lemma tb {f0 f1 f2 f3:Fin 3} {D op:ℕ} {T:zY} {p:Fin 4->E} (d:yo T D p):yo (xZ f0 f1 f2 f3 D op T).1 (2*D) p\/yo (xZ f0 f1 f2 f3 D op T).2 (2*D) p:=by
 rcases d with ⟨l0,l1,l2,l3,hl0,hl1,hl2,hl3,hsum,hpeq⟩;unfold xZ;split_ifs
 <;> [rcases le_total l1 l0 with h | h;rcases le_total l2 l0 with h | h;rcases le_total l3 l0 with h | h;
      rcases le_total l2 l1 with h | h;rcases le_total l3 l1 with h | h;rcases le_total l3 l2 with h | h]
 <;> [left;right;left;right;left;right;left;right;left;right;left;right]
 <;> [refine⟨l0-l1,2*l1,l2,l3,?_,?_,hl2,hl3,?_,fun i=>?_⟩;
      refine⟨2*l0,l1-l0,l2,l3,?_,?_,hl2,hl3,?_,fun i=>?_⟩;
      refine⟨l0-l2,l1,2*l2,l3,?_,hl1,?_,hl3,?_,fun i=>?_⟩;
      refine⟨2*l0,l1,l2-l0,l3,?_,hl1,?_,hl3,?_,fun i=>?_⟩;
      refine⟨l0-l3,l1,l2,2*l3,?_,hl1,hl2,?_,?_,fun i=>?_⟩;
      refine⟨2*l0,l1,l2,l3-l0,?_,hl1,hl2,?_,?_,fun i=>?_⟩;
      refine⟨l0,l1-l2,2*l2,l3,hl0,?_,?_,hl3,?_,fun i=>?_⟩;
      refine⟨l0,2*l1,l2-l1,l3,hl0,?_,?_,hl3,?_,fun i=>?_⟩;
      refine⟨l0,l1-l3,l2,2*l3,hl0,?_,hl2,?_,?_,fun i=>?_⟩;
      refine⟨l0,2*l1,l2,l3-l1,hl0,?_,hl2,?_,?_,fun i=>?_⟩;
      refine⟨l0,l1,l2-l3,2*l3,hl0,hl1,?_,?_,?_,fun i=>?_⟩;
      refine⟨l0,l1,2*l2,l3-l2,hl0,hl1,?_,?_,?_,fun i=>?_⟩]
 <;> first | linarith | (simp only[qw,oK,hpeq];ring)
lemma r9 {p q:Fin 3->E} (j:zj p) (d:∀x,0 < q x) (g:∑x,q x=1):z7 p<=∑x:Fin 3,p x*(-log (q x)):=by
 have h:=_e (s:=Finset.univ) fun x _=>show negMulLog (p x)-p x*(-log (q x))<=q x-p x by
   by_cases hpx:p x=0
   . simp[hpx,negMulLog,_r (d x)]
   . have e:0 < p x:=_Q (j.1 x) (_2 hpx);have i:=_m (_7 (_0 (d x) e)) e.le
     rw[_z (d x).ne' e.ne',show p x*(q x/p x-1)=q x-p x by field_simp [e.ne']]at i
     unfold negMulLog;linarith
 simp only[_h,g,j.2,sub_self]at h;unfold z7;linarith
lemma rv {l a:Fin 4->E} {b:Fin 4->Fin 3->E} (v:∀j,0<=l j) (z:∀j,0<=a j) (hb:∀j y,0<=b j y) (u:∀j,∑y:Fin 3,b j y=a j):negMulLog (∑j,l j*a j)-∑y:Fin 3,negMulLog (∑j,l j*b j y)<=∑j:Fin 4,l j*(negMulLog (a j)-∑y:Fin 3,negMulLog (b j y)):=by
 open Real Finset in
 set A:=∑j:Fin 4,l j*a j;set B:Fin 3->E:=fun y=>∑j:Fin 4,l j*b j y
 have a3:∑y,B y=A:=by dsimp [B,A];rw[_k];exact _a rfl fun j _=>by rw[<-_j,u j]
 have r (j) (g:a j=0) (y):b j y=0:=B8 (by linarith[_D (f:=b j) (fun y' _=>hb j y') (_S y),u j]) (hb j y)
 have a1:0<=A:=_d fun j _=>_p (v j) (z j)
 by_cases hA0:A=0
 . have m (j):l j*a j=0:=B8 (by linarith[_D (f:=fun i=>l i*a i) (fun i _=>_p (v i) (z i)) (_S j)]) (_p (v j) (z j))
   have a2 (y):B y=0:=_f fun j _=>by rcases mul_eq_zero.mp (m j) with h | h <;> simp[h,r j]
   have b0:∑j,l j*(negMulLog (a j)-∑y,negMulLog (b j y))=0:=_f fun j _=>by rcases mul_eq_zero.mp (m j) with h | h <;> simp[h,r j,negMulLog]
   change negMulLog A-∑y,negMulLog (B y)<=_;rw[b0];simp[hA0,a2,negMulLog]
 . have d:0 < A:=_Q a1 (_2 hA0)
   have b3:=_e (s:=univ) fun j _=>
     show l j*(-a j*log A+∑y,b j y*log (B y))<=l j*(negMulLog (a j)-∑y,negMulLog (b j y)) by
       by_cases hlj:l j=0;· simp[hlj]
       have b1:0 < l j:=_Q (v j) (_2 hlj);apply _m _ (v j)
       by_cases g:a j=0;· simp[g,r j g,negMulLog]
       have q:0 < a j:=_Q (z j) (_2 g)
       have n:=_e (s:=univ) fun y _=>
         show b j y*log (B y)-b j y*log (b j y)-b j y*log A+b j y*log (a j)<=(a j/A)*B y-b j y by
           by_cases hby:b j y=0
           . simp[hby];exact _p (_q (z j) d.le) (_d fun i _=>_p (v i) (hb i y))
           have e:0 < b j y:=_Q (hb j y) (_2 hby);have o:0 < B y:=_P (_U b1 e) (_D (f:=fun i=>l i*b i y) (fun i _=>_p (v i) (hb i y)) (_S j));have a0:=_m (log_le_sub_one_of_pos (_0 (_U q o) (_U e d))) e.le
           rw[log_div (_U q o).ne' (_U e d).ne',log_mul q.ne' o.ne',log_mul e.ne' d.ne',
               show b j y*(a j*B y/(b j y*A)-1)=a j/A*B y-b j y by field_simp [e.ne',d.ne']]at a0
           linarith
       simp only[_g,_h,<-_i,<-_j,u j,a3]at n
       rw[show a j/A*A-a j=0 by field_simp [d.ne'];ring]at n
       unfold negMulLog;simp only[neg_mul,sum_neg_distrib];linarith
   have b2:∑j,l j*(-a j*log A+∑y,b j y*log (B y))=negMulLog A-∑y,negMulLog (B y):=by
     simp only[A7,_g,_j,negMulLog,neg_mul,sum_neg_distrib,sub_neg_eq_add];rw[_k];congr 1
     . simp only[A,_i,<-sum_neg_distrib];exact _a rfl fun _ _=>by ring
     . exact _a rfl fun y _=>by simp only[B,_i];exact _a rfl fun _ _=>by ring
   linarith
lemma pn (f0 f1 f2 f3:Fin 3) (v:Fin 4->Fin 4->E) (l:Fin 4->E) (hl:∀j,0<=l j) (g:∀j,zj (v j)):pm f0 f1 f2 f3 (fun i=>∑j,l j*v j i)<=∑j:Fin 4,l j*pm f0 f1 f2 f3 (v j):=by
 open Finset in
 have z (TN:Fin 3->Fin 3->ℕ) (TB:Fin 3->Fin 3->E) (hS:∀x,TN x 0+TN x 1+TN x 2=z9)
     (r:∀x y,TB x y=(TN x y:E)/z9):(∀x y,0<=TB x y)/\(∀x,∑y,TB x y=1):=⟨fun x y=>by rw[r];positivity,fun x=>by
     simp only[_A,r,<-A0];have u:((TN x 0+TN x 1+TN x 2:ℕ):E)=z9:=by exact_mod_cast hS x
     push_cast at u;rw[u,D8 (by unfold z9;norm_num)]⟩
 have ⟨hYnn,hYs⟩:=z zW z3 po yt;have ⟨hZnn,hZs⟩:=z zX z4 pp yu
 have e (T:Fin 3->Fin 3->E) (d:∀x y,0<=T x y) (hs:∀x,∑y,T x y=1) (m n:Fin 4) (o q:Fin 3):=by
   have h:=rv (l:=l) (a:=fun j=>v j m+v j n) (b:=fun j y=>v j m*T o y+v j n*T q y) hl
     (fun j=>_1 ((g j).1 m) ((g j).1 n))
     (fun j y=>_1 (_p ((g j).1 m) (d o y)) (_p ((g j).1 n) (d q y)))
     (fun j=>by rw[_g,<-_j,<-_j,hs,hs];ring)
   simpa only [A7,_g,<-_W,<-_i] using h
 have c1:=e z3 hYnn hYs 0 1 f0 f1;have c2:=e z3 hYnn hYs 2 3 f2 f3;have c3:=e z4 hZnn hZs 0 2 f0 f2;have c4:=e z4 hZnn hZs 1 3 f1 f3;unfold pm;simp only[_B]at c1 c2 c3 c4 ⊢;linarith
lemma ry {p:Fin 4->E} (e:zj p) {r0 r1 r2 r3:E} (a0:0 < r0) (a1:0 < r1) (a2:0 < r2) (a3:0 < r3):
   let u0:=p 0+p 1;let u1:=p 2+p 3;let i:=p 0+p 2;let j:=p 1+p 3
   z7 p-(negMulLog u0+negMulLog u1)-(negMulLog i+negMulLog j)<=-(p 0*log r0+p 1*log r1+p 2*log r2+p 3*log r3)+(u0*i*r0+u0*j*r1+u1*i*r2+u1*j*r3)-1:=by
 open Real in
 intro u0 u1 i j
 have g (d u v r:E) (h:0<=d) (o:d<=u) (q:d<=v) (y:0 < r):
     -d*log d+d*log u+d*log v<=-d*log r+u*v*r-d:=by
   by_cases hx0:d=0;· simp[hx0];exact _p (_p (h.trans o) (h.trans q)) y.le
   have m:0 < d:=_Q h (_2 hx0);have z:=m.trans_le o;have hw:=m.trans_le q;have n:=_m (log_le_sub_one_of_pos (_0 (_U (_U z hw) y) m)) m.le
   rw[log_div (_U (_U z hw) y).ne' m.ne',log_mul (_U z hw).ne' y.ne',log_mul z.ne' hw.ne',show d*(u*v*r/d-1)=u*v*r-d by field_simp [m.ne']]at n
   linarith
 have h0:=g (p 0) u0 i r0 (e.1 0) (by linarith[e.1 1]) (by linarith[e.1 2]) a0
 have h1:=g (p 1) u0 j r1 (e.1 1) (by linarith[e.1 0]) (by linarith[e.1 3]) a1
 have h2:=g (p 2) u1 i r2 (e.1 2) (by linarith[e.1 3]) (by linarith[e.1 0]) a2
 have h3:=g (p 3) u1 j r3 (e.1 3) (by linarith[e.1 2]) (by linarith[e.1 1]) a3
 have b0:p 0+p 1+p 2+p 3=1:=(by have:=e.2;simp only[_B]at this;linarith);unfold z7 negMulLog;simp only[_B];dsimp only[u0,u1,i,j]at h0 h1 h2 h3 ⊢;linarith
lemma wC {T:zY} {D:ℕ} {f0 f1 f2 f3:Fin 3} {mode:ℕ} (hD:0 < D) (hT:zV f0 f1 f2 f3 D T) (b8:yn T D f0 f1 f2 f3 mode=true):∀p:Fin 4->E,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E):=by
 open Real Finset in
 intro p ⟨l0,l1,l2,l3,hl0,hl1,hl2,hl3,hlsum,hpeq⟩;have hS:=yX;have hSeq:(1000000000:E)=S9:=by unfold S9;norm_num
 have cp {n:ℕ} (h:0 < n):(0:E) < n:=C3.mpr h;have hDR:=cp hD;have hC:(0:E) < z9:=(by unfold z9;norm_num);have ml {a b c:E} (h:a<=b) (hc:0<=c):=_m h hc
 have dd {a b:E} (h:a<=b):=_o h hS.le;set p0:=T.v0.pmf D;set p1:=T.v1.pmf D;set p2:=T.v2.pmf D;set p3:=T.v3.pmf D
 have i1 (v:xw) (hv:v.x0+v.x1+v.x2+v.x3=D):zj (v.pmf D):=⟨fun i=>by fin_cases i <;> unfold xw.pmf <;> positivity,by
     simp only[_B,xw.pmf,<-A0];have hR:((v.x0+v.x1+v.x2+v.x3:ℕ):E)=D:=by exact_mod_cast hv
     push_cast at hR;rw[hR,D8 hDR.ne']⟩
 have c4:zj p:=by
   have hv0:=i1 T.v0 hT.1.1;have hv1:=i1 T.v1 hT.2.1.1;have hv2:=i1 T.v2 hT.2.2.1.1;have hv3:=i1 T.v3 hT.2.2.2.1
   refine⟨fun i=>by rw[hpeq i];positivity [hv0.1 i,hv1.1 i,hv2.1 i,hv3.1 i],?_⟩
   simp only[_B,hpeq];have s0:=hv0.2;have s1:=hv1.2;have s2:=hv2.2;have s3:=hv3.2;simp only[_B]at s0 s1 s2 s3;nlinarith
 set c0:=T.v0.x0+T.v1.x0+T.v2.x0+T.v3.x0;set c1:=T.v0.x1+T.v1.x1+T.v2.x1+T.v3.x1;set c2:=T.v0.x2+T.v1.x2+T.v2.x2+T.v3.x2;set c3:=T.v0.x3+T.v1.x3+T.v2.x3+T.v3.x3;have hc_sum:c0+c1+c2+c3=4*D:=(by have:=hT.1.1;have:=hT.2.1.1;have:=hT.2.2.1.1;have:=hT.2.2.2.1;omega);set h9:=4*D*z9;set DDD:=D*z9*z9
 have hcP:0 < h9:=(by dsimp [h9,z9];positivity);have hDP:0 < DDD:=(by dsimp [DDD,z9];positivity);let d5 (M:Fin 3->Fin 3->ℕ) (v:xw) (y:Fin 3):=v.x0*M f0 y+v.x1*M f1 y+v.x2*M f2 y+v.x3*M f3 y
 let m (M:Fin 3->Fin 3->E) (q:Fin 4->E) (y:Fin 3):=q 0*M f0 y+q 1*M f1 y+q 2*M f2 y+q 3*M f3 y
 let k2 (M:Fin 3->Fin 3->ℕ) (d9:ℕ) (v:xw):ℕ:=
   let nl (y:Fin 3):=(zK (c0*M f0 y+c1*M f1 y+c2*M f2 y+c3*M f3 y) h9).2
   (d9*(d5 M v 0*nl 0+d5 M v 1*nl 1+d5 M v 2*nl 2)+DDD-1)/DDD
 have hEnt (TN:Fin 3->Fin 3->ℕ) (TB:Fin 3->Fin 3->E) (d9:ℕ) (aR:E)
     (hpos:∀x y,0 < TN x y) (j0:∀x,TN x 0+TN x 1+TN x 2=z9)
     (heqB:∀x y,TB x y=(TN x y:E)/z9) (haR:aR=(d9:E)/z9):
     aR*z7 (m TB p)<=l0*((k2 TN d9 T.v0:E)/S9)+l1*((k2 TN d9 T.v1:E)/S9)+l2*((k2 TN d9 T.v2:E)/S9)+l3*((k2 TN d9 T.v3:E)/S9):=by
   let qN (y:Fin 3):=c0*TN f0 y+c1*TN f1 y+c2*TN f2 y+c3*TN f3 y;let nl (y:Fin 3):=(zK (qN y) h9).2;have hq_pos (y):0 < qN y:=(by have:=hpos f0 y;have:=hpos f1 y;have:=hpos f2 y;have:=hpos f3 y;dsimp [qN];nlinarith);have hq_sum:qN 0+qN 1+qN 2=h9:=by have:=j0 f0;have:=j0 f1;have:=j0 f2;have:=j0 f3;dsimp [qN,h9];nlinarith
   have hq_sR:∑y:Fin 3,(qN y:E)/h9=1:=by
     simp only[_A,<-A0];have hR:((qN 0+qN 1+qN 2:ℕ):E)=h9:=by exact_mod_cast hq_sum
     push_cast at hR;rw[hR,D8 (cp hcP).ne']
   have hTB_s (x):∑y:Fin 3,TB x y=1:=by
     simp only[_A,heqB,<-A0];have hR:((TN x 0+TN x 1+TN x 2:ℕ):E)=z9:=by exact_mod_cast j0 x
     push_cast at hR;rw[hR,D8 hC.ne']
   have hpB:zj (m TB p):=⟨fun y=>by dsimp [m];simp only[heqB];positivity [c4.1 0,c4.1 1,c4.1 2,c4.1 3],by
       dsimp [m];simp only[_g,<-_j,hTB_s,_V]
       have:=c4.2;simp only[_B]at this;linarith⟩
   have hCE:z7 (m TB p)<=∑y:Fin 3,m TB p y*((nl y:E)/S9):=(r9 hpB (fun y=>_0 (cp (hq_pos y)) (cp hcP)) hq_sR).trans
       (_e fun y _=>ml (by rw[<-hSeq];exact (wm (hq_pos y) (by
         rw[<-hq_sum];fin_cases y <;> [exact Nat.le_add_right_of_le (Nat.le_add_right _ _);
           exact Nat.le_add_right_of_le (Nat.le_add_left _ _);exact Nat.le_add_left _ _])).2) (hpB.1 y))
   let F (q:Fin 4->E):=aR*∑y:Fin 3,m TB q y*((nl y:E)/S9)
   have ht (v:xw):F (v.pmf D)<=(k2 TN d9 v:E)/S9:=by
     rw[show F (v.pmf D)=((d9*(d5 TN v 0*nl 0+d5 TN v 1*nl 1+d5 TN v 2*nl 2):ℕ):E)/DDD/S9 by
       dsimp [F];rw[haR];simp only[_A,m,d5,xw.pmf,heqB];dsimp [DDD];push_cast;field_simp [hDR.ne',hC.ne',hS.ne']]
     exact dd (t8 hDP)
   have hlin:F p=l0*F p0+l1*F p1+l2*F p2+l3*F p3:=by dsimp [F,p0,p1,p2,p3];simp only[_A,m,hpeq];ring
   linarith[ml hCE (by rw[haR];positivity:0<=aR),ml (ht T.v0) hl0,ml (ht T.v1) hl1,ml (ht T.v2) hl2,ml (ht T.v3) hl3]
 have hEY:=hEnt zW z3 (z9-xM) (1-zh) ow po yt wb;have hEZ:=hEnt zX z4 xM zh ox pp yu tl
 set vs:Fin 4->Fin 4->E:=fun | 0=>p0 | 1=>p1 | 2=>p2 | 3=>p3
 set ls:Fin 4->E:=fun | 0=>l0 | 1=>l1 | 2=>l2 | 3=>l3
 have hK:=pn f0 f1 f2 f3 vs ls (fun j=>by fin_cases j <;> assumption)
   (fun j=>by fin_cases j <;> [exact i1 T.v0 hT.1.1;exact i1 T.v1 hT.2.1.1;exact i1 T.v2 hT.2.2.1.1;exact i1 T.v3 hT.2.2.2.1])
 rw[show (fun i=>∑j:Fin 4,ls j*vs j i)=p by ext i;simp only[_B,ls,vs,p0,p1,p2,p3,hpeq i]]at hK
 simp only[_B,ls,vs]at hK;let e (v:xw):ℤ:=((k2 zW (z9-xM) v+k2 zX xM v:ℕ):ℤ)+v.kVal;set SL0:=l0*((e T.v0:E)/S9)+l1*((e T.v1:E)/S9)+l2*((e T.v2:E)/S9)+l3*((e T.v3:E)/S9)
 have hM:(1-zh)*z7 (m z3 p)+zh*z7 (m z4 p)+pm f0 f1 f2 f3 p<=SL0:=by dsimp [SL0,e];push_cast;simp only[A0];linarith[hEY,hEZ,hK,ml hT.1.2 hl0,ml hT.2.1.2 hl1,ml hT.2.2.1.2 hl2,ml hT.2.2.2.2 hl3]
 rw[show xm f0 f1 f2 f3 p=((1-zh)*z7 (m z3 p)+zh*z7 (m z4 p)+pm f0 f1 f2 f3 p)+(z7 p-(negMulLog (p 0+p 1)+negMulLog (p 2+p 3))-(negMulLog (p 0+p 2)+negMulLog (p 1+p 3))) by
   unfold xm pm z7;dsimp [m];simp only[_b,Fin.sum_univ_two,↓reduceIte,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one];ring]
 unfold yn at b8;dsimp at b8;set B:E:=(zs:E)/S9
 by_cases hmode0:mode=0
 . rw[_X hmode0]at b8;have hdec:=of_decide_eq_true b8
   have hmi:=ry c4 (r0:=1) (r1:=1) (r2:=1) (r3:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   simp only[log_one,B3,B4,neg_zero,_V,B5]at hmi;have hp1:p 0+p 1+p 2+p 3=1:=by have:=c4.2;simp only[_B]at this;linarith
   have hmi0:z7 p-(negMulLog (p 0+p 1)+negMulLog (p 2+p 3))-(negMulLog (p 0+p 2)+negMulLog (p 1+p 3))<=0:=by
     have:(p 0+p 1)*(p 0+p 2)+(p 0+p 1)*(p 1+p 3)+(p 2+p 3)*(p 0+p 2)+(p 2+p 3)*(p 1+p 3)=(p 0+p 1+p 2+p 3)^2:=by ring
     rw[this,hp1]at hmi;linarith
   have hB (v:xw) (hv:e v<=zs):(e v:E)/S9<=B:=dd (by exact_mod_cast hv)
   dsimp [SL0]at hM
   linarith[ml (hB T.v0 hdec.1) hl0,ml (hB T.v1 hdec.2.1) hl1,ml (hB T.v2 hdec.2.2.1) hl2,ml (hB T.v3 hdec.2.2.2) hl3,
     show (l0+l1+l2+l3)*B=B by rw[hlsum,B1]]
 . rw[_Y hmode0]at b8;set rs:=mf T D mode;set rn0:=rs.1.1;set j1:=rs.1.2;set rn1:=rs.2.1.1;set j2:=rs.2.1.2;set rn2:=rs.2.2.1.1;set k0:=rs.2.2.1.2;set rn3:=rs.2.2.2.1;set k1:=rs.2.2.2.2;have hpos_r:¬ (rn0=0\/rn1=0\/rn2=0\/rn3=0\/j1=0\/j2=0\/k0=0\/k1=0):=by intro h;rw[_X h]at b8;simp at b8
   rw[_Y hpos_r]at b8;have ⟨hrn0,hrn1,hrn2,hrn3,hrd0,hrd1,hrd2,hrd3⟩:0 < rn0/\0 < rn1/\0 < rn2/\0 < rn3/\0 < j1/\0 < j2/\0 < k0/\0 < k1:=by omega
   set h4:E:=(rn0:E)/j1;set h5:E:=(rn1:E)/j2;set h7:E:=(rn2:E)/k0;set h8:E:=(rn3:E)/k1;have hmi:=ry c4 (_0 (cp hrn0) (cp hrd0)) (_0 (cp hrn1) (cp hrd1)) (_0 (cp hrn2) (cp hrd2)) (_0 (cp hrn3) (cp hrd3));set lr0:=ye rn0 j1;set lr1:=ye rn1 j2;set lr2:=ye rn2 k0;set lr3:=ye rn3 k1;let d7 (li:ℤ) (v:xw):ℤ:=li+zv (-((v.x0:ℤ)*lr0+(v.x1:ℤ)*lr1+(v.x2:ℤ)*lr2+(v.x3:ℤ)*lr3)) (D:ℤ)-S9;set L0:=d7 (e T.v0) T.v0;set L1:=d7 (e T.v1) T.v1;set L2:=d7 (e T.v2) T.v2;set L3:=d7 (e T.v3) T.v3;set SL:=l0*((L0:E)/S9)+l1*((L1:E)/S9)+l2*((L2:E)/S9)+l3*((L3:E)/S9);let g (q:Fin 4->E):=q 0*((lr0:E)/S9)+q 1*((lr1:E)/S9)+q 2*((lr2:E)/S9)+q 3*((lr3:E)/S9)
   have hadj (li:ℤ) (v:xw):(li:E)/S9-g (v.pmf D)-1<=(d7 li v:E)/S9:=by
     have hc:=xe (a:=-((v.x0:ℤ)*lr0+(v.x1:ℤ)*lr1+(v.x2:ℤ)*lr2+(v.x3:ℤ)*lr3)) (b:=(D:ℤ)) (C4.mpr hD)
     have heq:-g (v.pmf D)=((-((v.x0:ℤ)*lr0+(v.x1:ℤ)*lr1+(v.x2:ℤ)*lr2+(v.x3:ℤ)*lr3):ℤ):E)/((D:E)*S9):=by dsimp [g];unfold xw.pmf;push_cast;ring
     push_cast at hc heq;dsimp [d7];rw[Int.cast_sub,Int.cast_add,A1,A0,D8 hS.ne'];linarith only [hc,heq]
   have hL_tot:SL0-(p 0*log h4+p 1*log h5+p 2*log h7+p 3*log h8)-1<=SL:=by
     have hlog:-(p 0*log h4+p 1*log h5+p 2*log h7+p 3*log h8)<=-g p:=by dsimp [g,h4,h5,h7,h8];linarith[ml (yZ hrn0 hrd0) (c4.1 0),ml (yZ hrn1 hrd1) (c4.1 1),ml (yZ hrn2 hrd2) (c4.1 2),ml (yZ hrn3 hrd3) (c4.1 3)]
     have hlin_p:g p=l0*g p0+l1*g p1+l2*g p2+l3*g p3:=(by dsimp [g,p0,p1,p2,p3];simp only[hpeq];ring);dsimp [SL0,SL]
     linarith[ml (hadj (e T.v0) T.v0) hl0,ml (hadj (e T.v1) T.v1) hl1,ml (hadj (e T.v2) T.v2) hl2,ml (hadj (e T.v3) T.v3) hl3]
   simp only[Bool.and_eq_true]at b8;rcases b8 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0,hd1⟩,hd2⟩,hd3⟩,ho01⟩,ho02⟩,ho03⟩,ho12⟩,ho13⟩,ho23⟩;let u0 (v:xw):=v.x0+v.x1;let u1 (v:xw):=v.x2+v.x3;let w0 (v:xw):=v.x0+v.x2;let w1 (v:xw):=v.x1+v.x3;let r (v:xw):=v.pmf D 0+v.pmf D 1;let u (v:xw):=v.pmf D 2+v.pmf D 3;let z (v:xw):=v.pmf D 0+v.pmf D 2;let b4 (v:xw):=v.pmf D 1+v.pmf D 3;let Qpair (va vb:xw):E:=((r va*z vb+r vb*z va)/2)*h4+((r va*b4 vb+r vb*b4 va)/2)*h5+((u va*z vb+u vb*z va)/2)*h7+((u va*b4 vb+u vb*b4 va)/2)*h8;let fD (L:ℤ) (v:xw):=(L:E)/S9+Qpair v v;let fO (La Lb:ℤ) (va vb:xw):=((La:E)/S9+(Lb:E)/S9)/2+Qpair va vb;let cd (a d:ℕ):=(a+d-1)/d;have hq (a d:ℕ) (hd:0 < d):(a:E)/d/S9<=((cd a d:ℕ):E)/S9:=dd (t8 hd)
   have hquad (L:ℤ) (a0 a1 a2 a3 d0 d1 d2 d3:ℕ) (h0:0 < d0) (h1:0 < d1) (h2:0 < d2) (h3:0 < d3)
       (hd:decide (L+((cd a0 d0+cd a1 d1+cd a2 d2+cd a3 d3:ℕ):ℤ)<=zs)=true):
       (L:E)/S9+(a0:E)/d0/S9+(a1:E)/d1/S9+(a2:E)/d2/S9+(a3:E)/d3/S9<=B:=by
     have hZ:((L+((cd a0 d0+cd a1 d1+cd a2 d2+cd a3 d3:ℕ):ℤ):ℤ):E)/S9<=B:=dd (by exact_mod_cast of_decide_eq_true hd)
     rw[Int.cast_add,Int.cast_natCast,Nat.cast_add,Nat.cast_add,Nat.cast_add,A0,A0,A0,A0]at hZ;linarith only [hZ,hq a0 d0 h0,hq a1 d1 h1,hq a2 d2 h2,hq a3 d3 h3]
   let D2:=D*D;have hD2:0 < D2:=_U hD hD;let d0:=D2*j1;let d1:=D2*j2;let d2:=D2*k0;let d3:=D2*k1;let e0:=2*D2*j1;let e1:=2*D2*j2;let e2:=2*D2*k0;let e3:=2*D2*k1
   have i2:(j1:E)≠0/\(j2:E)≠0/\(k0:E)≠0/\(k1:E)≠0:=⟨by positivity,by positivity,by positivity,by positivity⟩
   let M:=1000000000;let dA0 (v:xw):=u0 v*w0 v*rn0*M;let dA1 (v:xw):=u0 v*w1 v*rn1*M;let dA2 (v:xw):=u1 v*w0 v*rn2*M;let dA3 (v:xw):=u1 v*w1 v*rn3*M
   have b5 (la:E) (Lj:ℤ) (v:xw)
       (hd:decide (Lj+((cd (dA0 v) d0+cd (dA1 v) d1+cd (dA2 v) d2+cd (dA3 v) d3:ℕ):ℤ)<=zs)=true):
       la^2*(fD Lj v-B)<=0:=by
     have h:=hquad Lj _ _ _ _ _ _ _ _ (_U hD2 hrd0) (_U hD2 hrd1) (_U hD2 hrd2) (_U hD2 hrd3) hd
     have hQ:Qpair v v=(dA0 v:E)/d0/S9+(dA1 v:E)/d1/S9+(dA2 v:E)/d2/S9+(dA3 v:E)/d3/S9:=by dsimp [Qpair,r,u,z,b4,dA0,dA1,dA2,dA3,M,d0,d1,d2,d3,D2,u0,u1,w0,w1,h4,h5,h7,h8];unfold xw.pmf;rw[<-hSeq];push_cast;field_simp [hDR.ne',i2.1,i2.2.1,i2.2.2.1,i2.2.2.2];ring
     exact mul_nonpos_of_nonneg_of_nonpos (E8 la) (sub_nonpos.mpr (by dsimp [fD];linarith only [h,hQ]))
   let oA0 (a b:xw):=(u0 a*w0 b+u0 b*w0 a)*rn0*M;let oA1 (a b:xw):=(u0 a*w1 b+u0 b*w1 a)*rn1*M;let oA2 (a b:xw):=(u1 a*w0 b+u1 b*w0 a)*rn2*M;let oA3 (a b:xw):=(u1 a*w1 b+u1 b*w1 a)*rn3*M
   have o (la lb:E) (hla:0<=la) (hlb:0<=lb) (Lj Lk:ℤ) (va vb:xw)
       (ho:decide (zv (Lj+Lk) 2+((cd (oA0 va vb) e0+cd (oA1 va vb) e1+cd (oA2 va vb) e2+cd (oA3 va vb) e3:ℕ):ℤ)<=zs)=true):
       2*la*lb*(fO Lj Lk va vb-B)<=0:=by
     have h:=hquad (zv (Lj+Lk) 2) _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) ho
     have hmid:((Lj:E)/S9+(Lk:E)/S9)/2<=((zv (Lj+Lk) 2:ℤ):E)/S9:=by
       rw[show ((Lj:E)/S9+(Lk:E)/S9)/2=((Lj+Lk:ℤ):E)/(((2:ℤ):E)*S9) by push_cast;ring]
       exact xe (a:=Lj+Lk) (b:=2) (by norm_num)
     have hQ:Qpair va vb=(oA0 va vb:E)/e0/S9+(oA1 va vb:E)/e1/S9+(oA2 va vb:E)/e2/S9+(oA3 va vb:E)/e3/S9:=by dsimp [Qpair,r,u,z,b4,oA0,oA1,oA2,oA3,M,e0,e1,e2,e3,D2,u0,u1,w0,w1,h4,h5,h7,h8];unfold xw.pmf;rw[<-hSeq];push_cast;field_simp [hDR.ne',i2.1,i2.2.1,i2.2.2.1,i2.2.2.2]
     exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by dsimp [fO];linarith only [h,hmid,hQ]))
   have hbern:SL+((p 0+p 1)*(p 0+p 2)*h4+(p 0+p 1)*(p 1+p 3)*h5+(p 2+p 3)*(p 0+p 2)*h7+(p 2+p 3)*(p 1+p 3)*h8)-B=l0^2*(fD L0 T.v0-B)+l1^2*(fD L1 T.v1-B)+l2^2*(fD L2 T.v2-B)+l3^2*(fD L3 T.v3-B)+2*l0*l1*(fO L0 L1 T.v0 T.v1-B)+2*l0*l2*(fO L0 L2 T.v0 T.v2-B)+2*l0*l3*(fO L0 L3 T.v0 T.v3-B)+2*l1*l2*(fO L1 L2 T.v1 T.v2-B)+2*l1*l3*(fO L1 L3 T.v1 T.v3-B)+2*l2*l3*(fO L2 L3 T.v2 T.v3-B):=by
     have hqB (a0 a1 a2 a3 b0 b1 b2 b3:E):
         (l0*a0+l1*a1+l2*a2+l3*a3)*(l0*b0+l1*b1+l2*b2+l3*b3)=l0^2*((a0*b0+a0*b0)/2)+l1^2*((a1*b1+a1*b1)/2)+l2^2*((a2*b2+a2*b2)/2)+l3^2*((a3*b3+a3*b3)/2)+2*l0*l1*((a0*b1+a1*b0)/2)+2*l0*l2*((a0*b2+a2*b0)/2)+2*l0*l3*((a0*b3+a3*b0)/2)+2*l1*l2*((a1*b2+a2*b1)/2)+2*l1*l3*((a1*b3+a3*b1)/2)+2*l2*l3*((a2*b3+a3*b2)/2):=by ring
     have hu0:p 0+p 1=l0*r T.v0+l1*r T.v1+l2*r T.v2+l3*r T.v3:=(by dsimp [r];simp only[hpeq];ring);have hu1:p 2+p 3=l0*u T.v0+l1*u T.v1+l2*u T.v2+l3*u T.v3:=(by dsimp [u];simp only[hpeq];ring);have hw0:p 0+p 2=l0*z T.v0+l1*z T.v1+l2*z T.v2+l3*z T.v3:=(by dsimp [z];simp only[hpeq];ring);have hw1:p 1+p 3=l0*b4 T.v0+l1*b4 T.v1+l2*b4 T.v2+l3*b4 T.v3:=by dsimp [b4];simp only[hpeq];ring
     have hQ0:=_u (·*h4) (hqB (r T.v0) (r T.v1) (r T.v2) (r T.v3) (z T.v0) (z T.v1) (z T.v2) (z T.v3))
     have hQ1:=_u (·*h5) (hqB (r T.v0) (r T.v1) (r T.v2) (r T.v3) (b4 T.v0) (b4 T.v1) (b4 T.v2) (b4 T.v3))
     have hQ2:=_u (·*h7) (hqB (u T.v0) (u T.v1) (u T.v2) (u T.v3) (z T.v0) (z T.v1) (z T.v2) (z T.v3))
     have hQ3:=_u (·*h8) (hqB (u T.v0) (u T.v1) (u T.v2) (u T.v3) (b4 T.v0) (b4 T.v1) (b4 T.v2) (b4 T.v3))
     have hL:SL=l0^2*((L0:E)/S9)+l1^2*((L1:E)/S9)+l2^2*((L2:E)/S9)+l3^2*((L3:E)/S9)+2*l0*l1*(((L0:E)/S9+(L1:E)/S9)/2)+2*l0*l2*(((L0:E)/S9+(L2:E)/S9)/2)+2*l0*l3*(((L0:E)/S9+(L3:E)/S9)/2)+2*l1*l2*(((L1:E)/S9+(L2:E)/S9)/2)+2*l1*l3*(((L1:E)/S9+(L3:E)/S9)/2)+2*l2*l3*(((L2:E)/S9+(L3:E)/S9)/2):=by dsimp [SL];linear_combination -(l0*((L0:E)/S9)+l1*((L1:E)/S9)+l2*((L2:E)/S9)+l3*((L3:E)/S9))*hlsum
     have hB1:B=(l0^2+l1^2+l2^2+l3^2+2*l0*l1+2*l0*l2+2*l0*l3+2*l1*l2+2*l1*l3+2*l2*l3)*B:=by
       linear_combination -(l0+l1+l2+l3+1)*B*hlsum
     rw[hu0,hu1,hw0,hw1,hQ0,hQ1,hQ2,hQ3,hL];dsimp [fD,fO,Qpair];linarith only [hB1]
   dsimp [h4,h5,h7,h8]at hL_tot hbern;dsimp only at hmi;linarith only [hM,hmi,hL_tot,hbern,b5 l0 L0 T.v0 hd0,b5 l1 L1 T.v1 hd1,b5 l2 L2 T.v2 hd2,b5 l3 L3 T.v3 hd3,o l0 l1 hl0 hl1 L0 L1 T.v0 T.v1 ho01,o l0 l2 hl0 hl2 L0 L2 T.v0 T.v2 ho02,o l0 l3 hl0 hl3 L0 L3 T.v0 T.v3 ho03,o l1 l2 hl1 hl2 L1 L2 T.v1 T.v2 ho12,o l1 l3 hl1 hl3 L1 L3 T.v1 T.v3 ho13,o l2 l3 hl2 hl3 L2 L3 T.v2 T.v3 ho23]
lemma rd {T:zY} {D:ℕ} (hD:0 < D) (hT:zV 0 1 2 0 D T) (r:vH T D=true):∀p:Fin 4->E,yo T D p->xm 0 1 2 0 p<=(zs:E)/(S9:E):=by
 intro p ⟨l0,l1,l2,l3,hl0,hl1,hl2,hl3,hlsum,hpeq⟩;unfold vH at r;simp only[Bool.and_eq_true]at r;rcases r with ⟨⟨⟨hb0,hb1⟩,hb2⟩,hb3⟩;have z:(0:E) < D:=C3.mpr hD;have o:(0:E) < wz:=by unfold wz;norm_num
 let K:E:=100000/wz
 let d (q:Fin 4->E):E×E×E:=
   let d0:=q 0-1350213/100000000;let d1:=q 1-17256309/100000000;let d2:=q 2-12293208/100000000
   (K*(-9868761648*d0+969761400*d1+1290870444*d2),K*(1605370632*d0+6744197468*d1+7206816694*d2),K*(171625872*d0-7319471816*d1+6811407788*d2))
 have j (v:xw) (hv:yC v D=true):
     |(d (v.pmf D)).1|<=500/100000/\|(d (v.pmf D)).2.1|<=3000/100000/\|(d (v.pmf D)).2.2|<=12000/100000:=by
   unfold yC at hv;dsimp at hv;have u:=of_decide_eq_true hv
   have g (n R:ℤ) (b8:(if n < 0 then -n else n)*100<=R*D*wz):
       |K*((n:E)/(100000000*D))|<=(R:E)/100000:=by
     have b0:((if n < 0 then -n else n:ℤ):E)=|(n:E)|:=by
       split_ifs with h
       . push_cast;exact (abs_of_neg (Int.cast_lt_zero.mpr h)).symm
       . exact (abs_of_nonneg (by exact_mod_cast (by omega:(0:ℤ)<=n))).symm
     have hR:|(n:E)| * 100<=(R:E)*D*wz:=by rw[<-b0];exact_mod_cast b8
     dsimp [K]
     rw[abs_mul,abs_div,E2 (by norm_num:(0:E) < 100000),E2 o,abs_div,E2 (by positivity:(0:E) < 100000000*D),
         show 100000/(wz:E)*(|(n:E)|/(100000000*D))=(|(n:E)| * 100)/(wz*D*100000) by field_simp [o.ne',z.ne'];ring,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
   refine⟨?_,?_,?_⟩
   <;> [convert (by simpa using g _ 500 u.1:|K*(_/(100000000*D))|<=500/100000) using 2;
        convert (by simpa using g _ 3000 u.2.1:|K*(_/(100000000*D))|<=3000/100000) using 2;
        convert (by simpa using g _ 12000 u.2.2:|K*(_/(100000000*D))|<=12000/100000) using 2]
   <;> (dsimp [d,K,xw.pmf];field_simp [z.ne',o.ne'])
 have b1:=j T.v0 hb0;have b2:=j T.v1 hb1;have b3:=j T.v2 hb2;have b4:=j T.v3 hb3;have m (c0 c1 c2 c3 k:E):(l0*c0+l1*c1+l2*c2+l3*c3)-k=l0*(c0-k)+l1*(c1-k)+l2*(c2-k)+l3*(c3-k):=by linear_combination k*hlsum
 have e (a0 a1 a2 a3 R:E) (h0:|a0|<=R) (h1:|a1|<=R) (h2:|a2|<=R) (h3:|a3|<=R):
     |l0*a0+l1*a1+l2*a2+l3*a3|<=R:=by rw[abs_le]at h0 h1 h2 h3 ⊢;constructor <;> nlinarith only [hl0,hl1,hl2,hl3,hlsum,h0,h1,h2,h3]
 let y0:=d (T.v0.pmf D);let y1:=d (T.v1.pmf D);let y2:=d (T.v2.pmf D);let y3:=d (T.v3.pmf D)
 have b5:(d p).1=l0*y0.1+l1*y1.1+l2*y2.1+l3*y3.1/\(d p).2.1=l0*y0.2.1+l1*y1.2.1+l2*y2.2.1+l3*y3.2.1/\(d p).2.2=l0*y0.2.2+l1*y1.2.2+l2*y2.2.2+l3*y3.2.2:=by refine⟨?_,?_,?_⟩ <;> (dsimp [d,y0,y1,y2,y3];simp only[hpeq,m];ring)
 have y:p 0+p 1+p 2+p 3=1:=by
   have hV (v:xw) (hv:v.x0+v.x1+v.x2+v.x3=D):v.pmf D 0+v.pmf D 1+v.pmf D 2+v.pmf D 3=1:=by
     unfold xw.pmf;rw[<-A0,<-A0,<-A0];have hR:((v.x0+v.x1+v.x2+v.x3:ℕ):E)=D:=by exact_mod_cast hv
     push_cast at hR;rw[hR,D8 z.ne']
   simp only[hpeq]
   linear_combination l0*hV T.v0 hT.1.1+l1*hV T.v1 hT.2.1.1+l2*hV T.v2 hT.2.2.1.1+l3*hV T.v3 hT.2.2.2.1+hlsum
 rw[show p=wL (d p).1 (d p).2.1 (d p).2.2 by ext i;fin_cases i <;> (dsimp [wL,d,K];unfold wz;push_cast;linarith only [y]),
     show (zs:E)/S9=-10647120/10^7 by unfold zs S9;norm_num]
 exact rq (d p).1 (d p).2.1 (d p).2.2
   (b5.1 ▸ e _ _ _ _ _ b1.1 b2.1 b3.1 b4.1)
   (b5.2.1 ▸ e _ _ _ _ _ b1.2.1 b2.2.1 b3.2.1 b4.2.1)
   (b5.2.2 ▸ e _ _ _ _ _ b1.2.2 b2.2.2 b3.2.2 b4.2.2)
lemma tR {f0 f1 f2 f3:Fin 3} {d:Bool} (g:d=true->f0=0/\f1=1/\f2=2/\f3=0) {T:zY} {D:ℕ} {e:List ℕ×ℕ×ℕ} (i:0 < D) (j:zV f0 f1 f2 f3 D T) (h:(uu f0 f1 f2 f3 d T D e).isSome=true):∀p:Fin 4->E,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E):=by
 intro p hp
 change (match vf e with
   | none=>none
   | some (b0,st2)=>
     if b0=0 then if yn T D f0 f1 f2 f3 0 then some st2 else none
     else match vf st2 with
       | none=>none
       | some (b1,st3)=>
         if b1=0 then if yn T D f0 f1 f2 f3 1 then some st3 else none
         else match rz 7 st3 with
           | none=>none
           | some (mode,st4)=>
             if mode=127 then if d && vH T D then some st4 else none
             else if yn T D f0 f1 f2 f3 mode then some st4 else none).isSome=true at h
 rcases h1:vf e with _ | ⟨b0,st2⟩
 . rw[h1]at h;simp at h
 rw[h1]at h;dsimp only at h
 by_cases hb0:b0=0
 . rw[_X hb0]at h;split_ifs at h with hc
   . exact wC i j hc p hp
   . simp at h
 rw[_Y hb0]at h
 rcases h2:vf st2 with _ | ⟨b1,st3⟩
 . rw[h2]at h;simp at h
 rw[h2]at h;dsimp only at h
 by_cases hb1:b1=0
 . rw[_X hb1]at h;split_ifs at h with hc
   . exact wC i j hc p hp
   . simp at h
 rw[_Y hb1]at h
 rcases h3:rz 7 st3 with _ | ⟨mode,st4⟩
 . rw[h3]at h;simp at h
 rw[h3]at h;dsimp only at h
 by_cases hm:mode=127
 . rw[_X hm]at h;split_ifs at h with hbu
   . rw[Bool.and_eq_true]at hbu;rcases g hbu.1 with ⟨rfl,rfl,rfl,rfl⟩;exact rd i j hbu.2 p hp
   . simp at h
 rw[_Y hm]at h;split_ifs at h with hc
 . exact wC i j hc p hp
 . simp at h
lemma tS {f0 f1 f2 f3:Fin 3} {d:ℕ} {e:Bool} (g:e=true->f0=0/\f1=1/\f2=2/\f3=0) {rec:zY->ℕ->(List ℕ×ℕ×ℕ)->Option (List ℕ×ℕ×ℕ)} (q:∀(T:zY) (D:ℕ) (j:List ℕ×ℕ×ℕ),0 < D->zV f0 f1 f2 f3 D T->(rec T D j).isSome=true-> ∀p:Fin 4->E,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E)) {T:zY} {D:ℕ} {j:List ℕ×ℕ×ℕ} (m:0 < D) (n:zV f0 f1 f2 f3 D T) (h:(tW f0 f1 f2 f3 d e rec T D j).isSome=true):∀p:Fin 4->E,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E):=by
 intro p hp
 change (match vf j with
   | none=>none
   | some (b,st1)=>
     if b=0 then
       let op:=yP T D d;let r:=xZ f0 f1 f2 f3 D op T
       match rec r.1 (2*D) st1 with
       | none=>none
       | some st2=>rec r.2 (2*D) st2
     else uu f0 f1 f2 f3 e T D st1).isSome=true at h
 rcases h0:vf j with _ | ⟨b,st1⟩
 . rw[h0]at h;simp at h
 rw[h0]at h;dsimp only at h
 by_cases hb:b=0
 . rw[_X hb]at h;have o:=tc (op:=yP T D d) m n;have i:=tb (f0:=f0) (f1:=f1) (f2:=f2) (f3:=f3) (op:=yP T D d) hp
   rcases h1:rec (xZ f0 f1 f2 f3 D (yP T D d) T).1 (2*D) st1 with _ | st2
   . rw[h1]at h;simp at h
   rw[h1]at h;dsimp only at h
   rcases i with hp1 | hp2
   . exact q _ (2*D) st1 (by omega) o.1 (by simp[h1]) p hp1
   . exact q _ (2*D) st2 (by omega) o.2 h p hp2
 . rw[_Y hb]at h;exact tR g m n h p hp
lemma yh (f0 f1 f2 f3:Fin 3) (g:ℕ) (e:Bool) (i:e=true->f0=0/\f1=1/\f2=2/\f3=0):∀(d:ℕ) (T:zY) (D:ℕ) (j:List ℕ×ℕ×ℕ),0 < D->zV f0 f1 f2 f3 D T-> (yg f0 f1 f2 f3 g e d T D j).isSome=true-> ∀p:Fin 4->E,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E):=by
 intro d
 induction d with
 | zero=>intro T D j _ _ h;simp[yg]at h
 | succ d ih=>intro T D j hD hT h;exact tS i ih hD hT h
theorem xd (f0 f1 f2 f3:Fin 3) (e:ℕ) (d:Bool) (i:d=true->f0=0/\f1=1/\f2=2/\f3=0) (g:ℕ) (j:List ℕ) (h:(yg f0 f1 f2 f3 e d g (uL f0 f1 f2 f3) 1 (j,0,256)).isSome=true):∀p:Fin 4->E,zj p->xm f0 f1 f2 f3 p<=-10647120/10^7:=by
 intro p hp
 rw[<-show (zs:E)/S9=-10647120/10^7 by unfold zs S9;norm_num]
 exact yh f0 f1 f2 f3 e d i g (uL f0 f1 f2 f3) 1 (j,0,256)
   (by norm_num) (tL f0 f1 f2 f3) h p (tz hp)
end
end Nd
end
section
namespace Ne
open N4 N5 N6 N8 N9 Na Nb Nd
def qU (a b:xw):Bool:=a.x0==b.x0&&a.x1==b.x1&&a.x2==b.x2&&a.x3==b.x3&&a.kVal==b.kVal
def vP (a b:zY):Bool:=qU a.v0 b.v0&&qU a.v1 b.v1&&qU a.v2 b.v2&&qU a.v3 b.v3
lemma qm {a b:xw}(h:qU a b=true):a=b:=by cases a;cases b;simp only[qU,Bool.and_eq_true,beq_iff_eq]at h;rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩;subst h0;subst h1;subst h2;subst h3;subst h4;rfl
lemma qy {a b:zY}(h:vP a b=true):a=b:=by cases a;cases b;simp only[vP,Bool.and_eq_true]at h;rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩;rw[qm h0,qm h1,qm h2,qm h3]
lemma nj (f0 f1 f2 f3:Fin 3)(g D:ℕ)(T L R:zY)(e:(let p:=xZ f0 f1 f2 f3 D (yP T D g) T;vP p.1 L&&vP p.2 R)=true)(j:0<2*D->zV f0 f1 f2 f3 (2*D) L->∀p,yo L (2*D) p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E))(m:0<2*D->zV f0 f1 f2 f3 (2*D) R->∀p,yo R (2*D) p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E)):0<D->zV f0 f1 f2 f3 D T->∀p,yo T D p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E):=by
 intro hD hT p hp;simp only[Bool.and_eq_true]at e;have h:=qy e.1;have i:=qy e.2;have d:=tc (op:=yP T D g) hD hT;rw[h]at d;rw[i]at d
 rcases tb (f0:=f0) (f1:=f1) (f2:=f2) (f3:=f3) (op:=yP T D g) hp with hp1 | hp2
 . rw[h]at hp1;exact j (by omega) d.1 p hp1
 . rw[i]at hp2;exact m (by omega) d.2 p hp2
lemma ni (f0 f1 f2 f3:Fin 3)(T0:zY)(g:vP (uL f0 f1 f2 f3) T0=true)(h:0<1->zV f0 f1 f2 f3 1 T0->∀p,yo T0 1 p->xm f0 f1 f2 f3 p<=(zs:E)/(S9:E)):∀p:Fin 4->E,zj p->xm f0 f1 f2 f3 p<=-10647120/10^7:=by
 intro p hp;have e:(zs:E)/(S9:E)=-10647120/10^7:=by unfold zs S9;norm_num
 have d:=qy g;rw[<-e]
 exact h (by norm_num) (d ▸ tL f0 f1 f2 f3) p (d ▸ tz hp)
def K0:ℤ:=-2143058246
def K1:ℤ:=-2143792963
def K2:ℤ:=-2028160570
def K3:ℤ:=-2154180766
def K4:ℤ:=-2096688596
def K5:ℤ:=-2100076712
def K6:ℤ:=-2084731296
def K7:ℤ:=-2129847001
def K8:ℤ:=-2130880359
def K9:ℤ:=-1811992011
def oR:ℤ:=-2142293956
def nU:ℤ:=-2172467537
def nE:ℤ:=-2125485023
def nF:ℤ:=-2067969649
def nV:ℤ:=-2156104305
def oF:ℤ:=-2038981623
def e7:ℤ:=-2147662923
def nW:ℤ:=-2102086481
def e8:ℤ:=-2114078431
def e9:ℤ:=-2171087284
def nX:ℤ:=-2068943729
def ea:ℤ:=-2156655762
def nY:ℤ:=-2080626384
def dG:ℤ:=-2180563601
def dH:ℤ:=-2188986131
def dI:ℤ:=-2123184778
def dJ:ℤ:=-2172794005
def eb:ℤ:=-2184645933
def ec:ℤ:=-1811992008
def dK:ℤ:=-2142158325
def dL:ℤ:=-2143144587
def ed:ℤ:=-2166777984
def ee:ℤ:=-2144132377
def dM:ℤ:=-2131475678
def dN:ℤ:=-2172726776
def ef:ℤ:=-2092770554
def eg:ℤ:=-2057856167
def dO:ℤ:=-2065209970
def dP:ℤ:=-2100272883
def eh:ℤ:=-2107147458
abbrev V0:=xw.mk
def v0:=V0 128 64 64 0 K5
def v1:=V0 32 0 0 0 K1
def v2:=V0 4 4 0 0 K0
def v3:=V0 16 0 0 0 K1
def v4:=V0 64 0 0 0 K1
def v5:=V0 32 32 0 0 K0
def v6:=V0 32 16 16 0 K5
def v7:=V0 40 8 8 8 dG
def v8:=V0 64 32 32 0 K5
def v9:=V0 192 64 0 0 K3
def nc:=V0 192 32 32 0 K7
def nd:=V0 32 0 32 0 K2
def nf:=V0 192 0 64 0 K4
def ng:=V0 40 8 8 8 e7
def nh:=V0 8 8 8 40 nU
def nx:=V0 256 128 128 0 K5
def ny:=V0 0 128 128 256 K5
def nz:=V0 0 512 256 1280 nW
def nA:=V0 0 256 256 1536 K7
def nG:=V0 4 0 0 0 K1
def nH:=V0 8 8 8 8 dH
def nI:=V0 160 32 32 32 dG
def nJ:=V0 16 0 16 0 K2
def nK:=V0 384 0 128 0 K4
def nL:=V0 8 8 8 8 dI
def nM:=V0 160 32 32 32 e7
def nN:=V0 8 8 8 8 dJ
def nO:=V0 32 32 32 160 nU
def nP:=V0 0 64 64 128 K5
def nQ:=V0 64 64 64 320 nU
def nR:=V0 64 320 64 576 e8
def nS:=V0 0 256 128 640 nW
def nT:=V0 64 64 320 576 e9
def fU:=V0 8 0 0 0 K1
def fV:=V0 384 128 0 0 K3
def fW:=V0 0 0 0 32 K1
def fY:=V0 0 512 0 1536 K4
def fZ:=V0 0 256 256 512 K5
def e4:=V0 0 0 128 384 K3
def e5:=V0 0 256 512 1280 K8
def e6:=V0 0 0 512 1536 K3
def ei:=V0 1 1 0 0 K0
def ek:=V0 0 0 2 0 K9
def el:=V0 2 2 0 0 K0
def em:=V0 4 0 4 0 K2
def en:=V0 0 0 4 4 eb
def eo:=V0 8 8 0 0 K0
def ep:=V0 8 0 8 0 K2
def eq:=V0 4 4 4 4 dH
def er:=V0 16 16 0 0 K0
def et:=V0 16 8 8 0 K5
def eu:=V0 128 0 0 0 K1
def ev:=V0 96 32 0 0 K3
def ew:=V0 80 16 16 16 dG
def ex:=V0 256 0 0 0 K1
def ey:=V0 256 192 64 0 nE
def ez:=V0 512 512 0 0 K0
def eD:=V0 640 320 64 0 oR
def eE:=V0 16 16 16 16 dH
def eF:=V0 96 0 32 0 K4
def eG:=V0 256 64 192 0 nF
def eH:=V0 640 64 320 0 K6
def eK:=V0 512 0 512 0 K2
def eL:=V0 0 0 4 4 ec
def eM:=V0 4 4 4 4 dI
def eN:=V0 80 16 16 16 e7
def eO:=V0 384 64 64 0 K7
def eR:=V0 16 16 16 16 dI
def eS:=V0 2 2 0 0 nX
def eT:=V0 0 0 2 2 K0
def eW:=V0 4 4 0 0 nX
def eY:=V0 0 0 4 4 K0
def d4:=V0 4 4 4 4 dJ
def d6:=V0 0 0 0 16 K1
def d8:=V0 16 16 16 16 dJ
def de:=V0 0 0 32 32 K0
def df:=V0 0 0 0 64 K1
def dg:=V0 0 32 0 32 K2
def dh:=V0 0 16 16 32 K5
def di:=V0 16 16 16 80 nU
def dj:=V0 0 32 32 64 K5
def dk:=V0 0 64 0 192 K4
def dl:=V0 32 160 32 288 e8
def dm:=V0 0 128 0 384 K4
def dn:=V0 64 192 64 704 dK
def dp:=V0 0 256 0 768 K4
def dq:=V0 128 384 128 1408 dK
def dr:=V0 128 640 128 1152 e8
def ds:=V0 0 1280 256 2560 K6
def dt:=V0 0 1024 512 2560 nW
def du:=V0 0 32 32 192 K7
def dv:=V0 0 64 64 384 K7
def dw:=V0 0 128 128 768 K7
def dy:=V0 0 0 64 192 K3
def dz:=V0 32 32 160 288 e9
def dA:=V0 0 128 256 640 K8
def dB:=V0 0 0 256 768 K3
def dC:=V0 128 128 640 1152 e9
def dD:=V0 0 512 1024 2560 K8
def dE:=V0 0 256 1280 2560 oR
def oL:=V0 64 192 448 1344 nV
def oM:=V0 128 384 896 2688 nV
def oN:=V0 0 1024 2048 5120 K8
def oO:=V0 0 512 1536 6144 dL
def oP:=V0 0 2048 4096 10240 K8
def oQ:xw:=⟨256,1280,3328,11520,-2150819224⟩
def nk:=V0 1 0 0 0 K1
def nm:=V0 2 0 0 0 K1
def nn:=V0 0 16 0 16 K2
def no:=V0 0 384 128 512 nF
def np:=V0 0 1024 0 3072 K4
def nq:=V0 0 2048 0 6144 K4
def nr:=V0 0 2560 512 5120 K6
def ns:=V0 0 512 512 3072 K7
def nt:=V0 0 512 512 1024 K5
def nu:=V0 0 128 384 512 nE
def nv:=V0 0 0 1024 3072 K3
def nw:=V0 0 0 2048 6144 K3
def jX:=V0 0 1 0 0 oF
def jY:=V0 0 0 1 0 K9
def jZ:=V0 0 0 0 2 oF
def i0:=V0 0 0 4 0 K9
def i3:=V0 0 0 2 2 eb
def i4:=V0 64 64 0 0 K0
def i5:=V0 128 128 0 0 K0
def i6:=V0 144 80 16 16 ed
def i7:=V0 256 256 0 0 K0
def i8:=V0 288 160 32 32 ed
def i9:=V0 768 256 0 0 K3
def ia:=V0 576 320 64 64 ed
def ib:=V0 1536 512 0 0 K3
def ic:=V0 1280 640 128 0 oR
def ie:xw:=⟨1088,832,64,64,-2156047158⟩
def ig:=V0 2048 2048 0 0 K0
def ii:=V0 2560 1280 256 0 oR
def ij:=V0 2624 1344 64 64 ea
def ik:=V0 6144 2048 0 0 K3
def il:=V0 4608 3328 256 0 ee
def im:=V0 5248 2688 128 128 ea
def io:xw:=⟨10240,6144,0,0,-2151476866⟩
def ip:=V0 9216 6656 512 0 ee
def iq:=V0 10496 5376 256 256 ea
def ir:xw:=⟨20480,12288,0,0,-2151476866⟩
def it:xw:=⟨21504,10752,512,0,-2150495038⟩
def iu:=V0 20992 10752 512 512 ea
def iv:=V0 512 384 128 0 nE
def iw:=V0 64 0 64 0 K2
def ix:=V0 128 0 128 0 K2
def iy:=V0 144 16 80 16 dM
def iz:=V0 288 32 160 32 dM
def iA:=V0 256 0 256 0 K2
def iB:=V0 768 0 256 0 K4
def iC:=V0 576 64 320 64 dM
def iD:=V0 512 128 384 0 nF
def iE:=V0 0 0 8 8 eb
def iF:xw:=⟨16,0,8,8,-2196554963⟩
def iG:xw:=⟨32,0,16,16,-2196554963⟩
def iH:=V0 0 0 8 0 K9
def iI:xw:=⟨4,0,0,4,-2091387285⟩
def iJ:xw:=⟨8,0,0,8,-2091387285⟩
def iK:xw:=⟨16,8,0,8,-2124488594⟩
def iL:xw:=⟨32,16,0,16,-2124488594⟩
def iM:=V0 0 2 0 0 oF
def iN:=V0 0 0 0 2 K9
def iO:=V0 0 0 2 2 ec
def iP:xw:=⟨352,96,32,32,-2168079140⟩
def iQ:=V0 320 64 64 64 e7
def iR:=V0 144 80 16 16 dN
def iS:=V0 288 160 32 32 dN
def iT:=V0 576 320 64 64 dN
def iU:xw:=⟨288,96,96,32,-2141694033⟩
def iV:=V0 144 16 80 16 ef
def iW:=V0 288 32 160 32 ef
def iX:=V0 576 64 320 64 ef
def iY:=V0 1536 0 512 0 K4
def iZ:=V0 1280 128 640 0 K6
def h6:xw:=⟨1088,64,832,64,-2061553283⟩
def hh:=V0 2560 256 1280 0 K6
def hX:=V0 2048 0 2048 0 K2
def g3:=V0 2624 64 1344 64 nY
def g4:=V0 6144 0 2048 0 K4
def g5:=V0 4608 256 3328 0 eg
def g6:=V0 5248 128 2688 128 nY
def g7:=V0 9216 512 6656 0 eg
def g8:=V0 10240 0 6144 0 dO
def g9:=V0 10496 256 5376 256 nY
def gd:xw:=⟨21504,512,10752,0,-2078579448⟩
def ge:=V0 20480 0 12288 0 dO
def gf:=V0 20992 512 10752 512 nY
def gg:xw:=⟨43008,1024,21504,0,-2078579448⟩
def gh:=V0 40960 0 24576 0 dO
def gi:xw:=⟨45568,512,18944,512,-2089008873⟩
def gj:=V0 0 0 8 8 ec
def gl:xw:=⟨16,0,8,8,-2010227999⟩
def gm:xw:=⟨32,0,16,16,-2010227999⟩
def gn:xw:=⟨4,0,0,4,-1977892479⟩
def gp:xw:=⟨8,0,0,8,-1977892479⟩
def gq:xw:=⟨16,8,0,8,-2188266801⟩
def gr:xw:=⟨32,16,0,16,-2188266801⟩
def gs:=V0 1 1 0 0 nX
def gt:=V0 0 0 2 0 oF
def gu:=V0 0 0 0 2 K1
def gv:=V0 0 0 4 0 oF
def gw:=V0 0 0 0 4 K1
def gx:xw:=⟨4,0,0,4,-2143792956⟩
def gy:=V0 0 0 0 8 K1
def gz:xw:=⟨8,0,0,8,-2143792956⟩
def gA:=V0 8 8 0 0 nX
def gC:=V0 0 0 8 8 K0
def gD:xw:=⟨8,0,8,16,-2192350405⟩
def gE:=V0 0 0 16 16 K0
def gF:xw:=⟨16,0,16,32,-2192350405⟩
def gG:=V0 0 4 0 0 K9
def gH:=V0 0 4 0 4 K2
def gI:=V0 0 8 0 8 K2
def gJ:xw:=⟨8,8,0,16,-2138703861⟩
def gK:xw:=⟨16,16,0,32,-2138703861⟩
def gL:=V0 0 8 8 16 K5
def gM:=V0 0 32 0 96 K4
def gN:=V0 16 80 16 144 e8
def gO:=V0 0 128 64 320 nW
def gP:=V0 128 128 128 640 nU
def gQ:=V0 0 512 128 1408 dP
def gR:=V0 0 192 64 256 nF
def gS:=V0 0 512 0 512 K2
def gT:=V0 0 320 64 640 K6
def gU:xw:=⟨64,832,64,1088,-2073702678⟩
def gV:=V0 0 640 128 1280 K6
def gW:=V0 0 2048 0 2048 K2
def gX:xw:=⟨64,1344,64,2624,-2086918032⟩
def gY:xw:=⟨128,2688,128,5248,-2086918032⟩
def gZ:=V0 0 3328 256 4608 eg
def f4:=V0 0 768 256 1024 nF
def f5:=V0 64 576 64 1344 eh
def f6:=V0 128 1152 128 2688 eh
def f7:=V0 256 2304 256 5376 eh
def f8:=V0 0 2048 512 5632 dP
def f9:=V0 0 5120 1024 10240 K6
def fc:=V0 0 4096 1024 11264 dP
def fd:xw:=⟨256,4352,256,11520,-2102445171⟩
def fe:=V0 0 0 0 128 K1
def ff:=V0 32 96 32 352 dK
def fg:xw:=⟨64,448,64,1472,-2121523387⟩
def fh:xw:=⟨128,896,128,2944,-2121523387⟩
def fi:xw:=⟨0,768,256,3072,-2114377661⟩
def fj:xw:=⟨64,448,320,1216,-2129599634⟩
def fk:=V0 0 0 0 256 K1
def fl:=V0 0 0 32 96 K3
def fn:=V0 16 16 80 144 e9
def fo:=V0 0 64 128 320 K8
def fp:xw:=⟨64,64,192,704,-2170491294⟩
def fq:xw:=⟨128,128,384,1408,-2170491294⟩
def fr:xw:=⟨0,128,512,1408,-2143441091⟩
def fs:=V0 0 64 192 256 nE
def ft:=V0 0 256 768 1024 nE
def fu:xw:=⟨64,64,576,1344,-2164385006⟩
def fv:xw:=⟨128,128,1152,2688,-2164385006⟩
def fw:=V0 0 0 512 512 K0
def fx:=V0 0 64 320 640 oR
def fy:=V0 0 128 640 1280 oR
def fz:xw:=⟨64,64,832,1088,-2159655367⟩
def fA:=V0 0 0 2048 2048 K0
def fB:xw:=⟨64,64,1344,2624,-2158674270⟩
def fC:xw:=⟨128,128,2688,5248,-2158674270⟩
def fE:=V0 0 256 3328 4608 ee
def fF:xw:=⟨32,96,96,288,-2150599797⟩
def fG:=V0 32 96 224 672 nV
def fH:xw:=⟨128,384,384,1152,-2150599797⟩
def fI:xw:=⟨0,384,384,1280,-2117452793⟩
def fJ:xw:=⟨0,768,768,2560,-2117452793⟩
def fK:xw:=⟨128,640,640,2688,-2143359035⟩
def fL:=V0 0 256 768 3072 dL
def fM:=V0 256 768 1792 5376 nV
def fN:xw:=⟨128,384,1920,5760,-2156119332⟩
def fP:=V0 512 1536 3584 10752 nV
def fQ:xw:=⟨256,768,3840,11520,-2156119332⟩
def fR:=V0 0 1024 3072 12288 dL
def fS:xw:=⟨128,896,1408,5760,-2144649836⟩
def fT:xw:=⟨256,1792,2816,11520,-2144649836⟩
lemma ge0:∀p:Fin 4->E,zj p->xm 0 1 2 1 p<=-10647120/10^7:=xd 0 1 2 1 12 false (by intro h;cases h) 11 [0xf03e03e0f88e03e0bb09c2b4054904f2a2407db02e07c05db0545250b4504f40,0xe07c07db602e05c07c1701782ec1f02f07f05db30db02e029240bb02e07c09c1,0xa484f590a8a4305cc0b81f6cc292803ed998c0bb6602] (by decide)
lemma ge1:∀p:Fin 4->E,zj p->xm 0 1 2 2 p<=-10647120/10^7:=xd 0 1 2 2 12 false (by intro h;cases h) 11 [0x1f281f00f84e0b80f82ec27007c472905451b605c62f817013a4c176c04f4a40,0x1f05c0f81703e05c176cc03e03e0b81705c1f02e03f6d80b80a81383e02ec0b8,0xc1f05e607edb300f827aa42b44033b6602e3381723e17ec1702e05c07c1705c0,0x22f85f09ec278b343b8c6f0a4a25407f05] (by decide)
set_option maxRecDepth 4000 in
lemma ge2:∀p:Fin 4->E,zj p->xm 0 1 1 2 p<=-10647120/10^7:=xd 0 1 1 2 12 false (by intro h;cases h) 22 [0x42a9122a449544a48480a8a5542a2aa40954aa1504aa400aaa01545542205500,0x5c08e13a82a44a54850aaa8a022a9122a88929512a88a55115508aa454402a05,0x2494924524922a4a2854a42a40a8905c417105c82e2a05249366605c6ccc0b90,0x29] (by decide)
set_option maxRecDepth 4000 in
lemma ge3:∀p:Fin 4->E,zj p->xm 0 2 2 1 p<=-10647120/10^7:=xd 0 2 2 1 12 false (by intro h;cases h) 22 [0xaa8548100548949148a8aa1514aaa05542a8aaa01552a2a80aa4002a8aaa0400,0xb3302e5552100b811c27555045452a85455414aa22aa81548a88005550855422,0x49555400a928a15290a52951540054482e20ba105c82e2aaa54002924d998171,0x29249492452] (by decide)
set_option maxRecDepth 4000 in
lemma ge4:∀p:Fin 4->E,zj p->xm 0 0 1 2 p<=-10647120/10^7:=xd 0 0 1 2 12 false (by intro h;cases h) 22 [0xdb60c27b366605c27b13da1b0cdb32920009c2bdb19548915454844027b0bd00,0x548a88042aa0552245511255129212009ed89e6309e333c4f1b605c13c4f13c6,0x50184e60f827182e0b8c1705d82e01549122a911252a44a89511522a9115508a,0xe0bb02e03ec1f07c05f8a4904ec0b81f017605c0f983e80f837ca91292951415,0xa492922926c1740952260b81703e03] (by decide)
lemma ge5:∀p:Fin 4->E,zj p->xm 0 1 0 2 p<=-10647120/10^7:=xd 0 1 0 2 12 false (by intro h;cases h) 22 [0xc1795e629252249492480fb16e6185e6660bc17817a60bc413b3302e607c0b90,0x301f05c1f013a1b66333582f1b02f32926cc6366605c0bd80bc2f05e3605cc09,0x701f01f05c17615001707c13827602ec0b81f027605c0f940f807c1709c1701f,0x84a4914544914929224949248a4924852492409c0f83e0b80f8a492481f02ec1,0x1514a450a9114922924a15512245508aa42a40a894915124a49491429248a4] (by decide)
def Ka (f D:ℕ)(T:zY)(w:List ℕ):=(yg 0 2 1 2 2500 false f T D (w,0,256)).isSome
def Ea (D:ℕ)(T L R:zY):=let p:=xZ 0 2 1 2 D (yP T D 2500) T;vP p.1 L&&vP p.2 R
lemma La {f D T w}(h:Ka f D T w=true):0<D->zV 0 2 1 2 D T->∀p,yo T D p->xm 0 2 1 2 p<=(zs:E)/(S9:E):=fun hD hT=>yh 0 2 1 2 2500 false (by intro h;cases h) f T D (w,0,256) hD hT h
lemma Sa {D T L R}(h:Ea D T L R=true)(d:0<2*D->zV 0 2 1 2 (2*D) L->∀p,yo L (2*D) p->xm 0 2 1 2 p<=(zs:E)/(S9:E))(e:0<2*D->zV 0 2 1 2 (2*D) R->∀p,yo R (2*D) p->xm 0 2 1 2 p<=(zs:E)/(S9:E)):0<D->zV 0 2 1 2 D T->∀p,yo T D p->xm 0 2 1 2 p<=(zs:E)/(S9:E):=nj 0 2 1 2 2500 D T L R h d e
abbrev T0:=zY.mk
def ta0:zY:=⟨nk,jX,jY,⟨0,0,0,1,oF⟩⟩
def ta1:=T0 nm ei ek jZ
def ta2:=T0 nG el i0 i3
def ta3:=T0 fU v2 em en
def ta4:=T0 v3 eo ep eq
def ta5:=T0 v1 er et nH
def ta6:=T0 v4 v5 v6 v7
def ta7:=T0 eu ev v8 ew
def ta8:=T0 ex v9 nc nI
def ca8:P0 (Ka 17 256 ta8 [0x3c13c170ae0aaf86784f277a43bd1ee26786f0ae4ef1ae7797f17f1fc7f80ef0,0x7992dc367a36e23ca7e6bd0bc2279817237a2bec3780b84cf42e93c155cb9e63,0x5b0de458de05e1b86f0978a4889ecd710b70bc370af186e05c278ae05c295e2e,0x135d1b05ea5d85b3c451bc915f13cafa2fe9ee41a3d220a37922056cc378910a,0x99e178778176c05d89e044f6c27842b66448a9ae23cbc2b9e5e42a27908ad989,0x54770bc3789122a27b613c22b6c4216c278ef1]=true):=⟨rfl⟩
def ta9:=T0 nc v9 v0 nI
set_option maxRecDepth 4000 in
def ca9:P0 (Ka 18 256 ta9 [0x5ec6781702e0bc2f602ec0b8bb82e05cdb0173ee1ee0b81706d7992f02e05c0,0xd7f0b9e416cc17882c2f0de3bc416f33db0dc0171dcc6f60bc21e0b87705c0b8,0xaf1189e05c27b5e3bc28ee1786f122a6b88d8171ae2d1e491bc909ae1dc9eee3,0xf0bc1712e25f770582ec3bc77857b2dc2f04f0ef1ee0b82f05c6dbb06f085ed,0xde0b803bcef2bcef3bc2f6d8007785ecaf0cf0af697867b67bb005cef15c1701,0xaa579de3785e1786e006c4f0cf31dc6f182e613e1729e47d]=true):=⟨rfl⟩
lemma sa7:Ea 128 ta7 ta8 ta9=true:=by decide
def ms:=T0 ev i4 v8 ew
def mt:=T0 v9 i5 v0 i6
def mu:=T0 fV i7 ey i8
def mv:=T0 i9 ez eD ia
def mw:zY:=⟨ib,⟨1024,1024,0,0,K0⟩,ic,ie⟩
def mx:zY:=⟨⟨3072,1024,0,0,K3⟩,ig,ii,ij⟩
def my:zY:=⟨ik,⟨4096,4096,0,0,K0⟩,il,im⟩
def mz:zY:=⟨⟨12288,4096,0,0,K3⟩,io,ip,iq⟩
def mA:zY:=⟨⟨24576,8192,0,0,K3⟩,ir,it,iu⟩
set_option maxRecDepth 4000 in
def dQ:P0 (Ka 15 32768 mA [0x3c363d07a02e77a0f1dc690315cc0b8b705c370bf05cef86bb02e0df1bc7fb00,0x227a02ed86c0b81705ec0b95f3fc3f823787723ba1605ce782e1dc052fb5daf1,0x5e0dcb15c4f0db02f613c08deaf49e2d922d8953f0176c2bfa45cf22dcff1fe0,0x1705cfbbee028ee8c2f09e228ee8d86f113f0dcef17f3fc113db0de04f1bd88,0x6f6c06f15d8eb82e23c05cadb005db0d81702e53f02e1fd0782e05c1797980bb,0x5d8de16c9113d5f402ed85a415d95f0de7b82d88247b0de215b61cb82e0bc170,0x58eec48b6c40]=true):=⟨rfl⟩
def mB:zY:=⟨it,ir,⟨18432,13312,1024,0,ee⟩,iu⟩
def dR:P0 (Ka 13 32768 mB [0xb809e27b10bc6f0dc36c42fa3c6d81b8aec115c1b8383c2b812e0b82e305c0b8,0x6f0bc6f61]=true):=⟨rfl⟩
lemma a5:Ea 16384 mz mA mB=true:=by decide
def mC:zY:=⟨io,⟨8192,8192,0,0,K0⟩,ip,iq⟩
set_option maxRecDepth 4000 in
def dS:P0 (Ka 11 16384 mC [0xff01b302e6c0b8ef05c170f7605cd81709e0b85f007f05c378ef4f8c7705d80,0x6f05db60776c6cc0b9ee6d]=true):=⟨rfl⟩
lemma a4:Ea 8192 my mz mC=true:=by decide
def mD:zY:=⟨ik,il,⟨5120,2560,512,0,oR⟩,im⟩
set_option maxRecDepth 4000 in
def dT:P0 (Ka 13 8192 mD [0x2f02e10f217b6c1b76c305c0b81716c5711d783d0b06e05c5bb11e35c5702e00,0x9edb60d81736c05705c0b90f113db61185e05cdaee1ee06f61b8c3702ec0b8c,0x19ec3705d802e2b82e017]=true):=⟨rfl⟩
lemma bZ:Ea 4096 mx my mD=true:=by decide
def mE:zY:=⟨ij,ig,ii,⟨2176,1664,128,128,-2156047158⟩⟩
def dU:P0 (Ka 9 4096 mE [0x27b602ed8de27816cc5b0de05760b947b73c0ded98c1760de0]=true):=⟨rfl⟩
lemma bY:Ea 2048 mw mx mE=true:=by decide
def mF:zY:=⟨ib,ie,ic,⟨1152,640,128,128,ed⟩⟩
set_option maxRecDepth 4000 in
def dV:P0 (Ka 15 2048 mF [0x1bc4a17b6bc185e05c77b6bc168f244b752e1b8a5b84f7448de90b762bc77800,0x9e1bc13c1705cc27877942f0bd86e060b81739ed89e1b80b75d86f122c2f05e,0x2c1766]=true):=⟨rfl⟩
lemma bX:Ea 1024 mv mw mF=true:=by decide
def mG:=T0 eD ez iv ia
def dW:P0 (Ka 9 1024 mG [0xdedb600b82e25d86e00b82e05c0b9b602ed805c17302e0b86c0b9f70]=true):=⟨rfl⟩
lemma bW:Ea 512 mu mv mG=true:=by decide
def mH:=T0 fV ey nx i8
set_option maxRecDepth 4000 in
def dX:P0 (Ka 16 512 mH [0xbb04f1b602e21e585e1bc278c2f02e6c27813daf02e13c7723ba29ec3b821e00,0x15c17609e0de6bb01710f2c2f0de3bc60b81730bc27813d86e2bb033c4b8ef63,0x366dc0b82ec05c05c27b2bccbb847b0bcc4f3bd011bcc1b82e0bb005c0b977]=true):=⟨rfl⟩
lemma bV:Ea 256 mt mu mH=true:=by decide
def mI:=T0 v9 i6 v0 nI
set_option maxRecDepth 4000 in
def dY:P0 (Ka 17 256 mI [0x6d96e0d86f3605c285e17b2dc0583c9128de4896e1dca5b84f7257f53e778000,0xc4885e1785fc7830bc3784f13d0b852bcaf0bc2f6db802a5e3789128eec37891,0xbcaf13db15d8065786f09e178cf0a579de3785ec576005b661bc1bc895b05e3b,0x95e37b6dd702b0bd86e0182e05c17b60de9b6478056cc378912]=true):=⟨rfl⟩
lemma bU:Ea 128 ms mt mI=true:=by decide
lemma sa6:Ea 64 ta6 ta7 ms=true:=by decide
def mJ:=T0 v7 v5 v6 eE
def dZ:P0 (Ka 12 64 mJ [0x3d89027b5eafb00bb6d816cc6c0b9b0de38bb0176c1dd7f416c4037b6637a308,0x2d986f32]=true):=⟨rfl⟩
lemma sa5:Ea 32 ta5 ta6 mJ=true:=by decide
def mK:=T0 v1 et nJ nH
def mL:=T0 v4 v6 nd v7
def mM:=T0 eu v8 eF ew
def mN:=T0 ex nc nf nI
def c5:P0 (Ka 14 256 mN [0xbc3078de42dc370bc2bc61b8170de2b817055d4f35ccf0cf15c6b86b8778cf0,0x13c2f6108544fb5c889ec0bd84f024bcaf83c4dc5705e3dc170b7b5e7781782e,0xc6f0ae35c4ef44146f3bc493dd1216c278ef02f33c0bb1e05d0f05b09e1bc415,0x2abb789e108ab6c422ab957b5c557228de48]=true):=⟨rfl⟩
def mO:=T0 nc v0 nf nI
set_option maxRecDepth 4000 in
def c6:P0 (Ka 14 256 mO [0xc6c170bc035c1702e05c0b82e11789e05c170bc11e0b8173eed9b82e00bb05c0,0x1702e0ef1bd83b85e02e05c19ed89e02e1791e47818ae05c9b82e1bc35d8d713,0xe15e1b835d8172eec0b817033c2fb3c0bc4f0cf53c5791782e05cabe2f05c1dc,0xc2f05c5706b86e2b82e01715c17180d89e19e37b606799e05d77017b13c62791,0x50bc2f13c2f6db8019ae35d078ae360dc0b827dde2b89e4784dec6f02e17813,0xc179ee0dc14af2bd4f0154f33c778902f6178ef02f05ed82f0de05e1b83761b8,0xaa5799e2785ee7802a95e67a9e0295e15e5b942f051bc92cf2b]=true):=⟨rfl⟩
lemma a8:Ea 128 mM mN mO=true:=by decide
def mP:=T0 eF v8 iw ew
def mQ:=T0 nf v0 ix iy
def mR:=T0 nK nx eG iz
set_option maxRecDepth 4000 in
def c7:P0 (Ka 15 512 mR [0xaecc56e33c2f05c378ef0ef05c4f02b82e05c44f0bc778ef1d783c15c4f21e00,0x817160ba8f2de39e0b85e57805d2f0cfb3c178de1dc5bc2de17edec1701bc570,0x702e6578ef077b55c7dc0b94f35c1731de3a3cf798de0de4781701713c17075d,0x13e5706e6b81701715e0bb13bc1dc1]=true):=⟨rfl⟩
def mS:=T0 nK eG iA iz
def mT:=T0 iB eH eK iC
set_option maxRecDepth 4000 in
def c8:P0 (Ka 17 1024 mT [0xd770970ef63d0f0cf06785ec55d7705eeb81703b82e15e5b86e42e0b81706f00,0x25ec1b82789e623c1701700b92e23c1702e133c4f1de4b3c4f602ebb82f01705,0xc0b84f15c278014f13def55c17043d89e0b80bb04799e1f71de57d1e378e3c4f,0x82e1dc1711b8535c55cd70cf35c4f0d737d89e0f705c3715c0778ded3c61705e,0x85e53cc3700b89e1782f05c05c17016ec773de237817602e0bb370678ee278a7,0xf0dc182e05c4b82e4b8289fc78889e86b8de35c4f74de267bde2784296e29e67,0xd805c170bd829e02785e05c4f15cc4f05d80df0cf2bccf13c3702decf13c2bcc,0x6785e33c26e6796e0dc4cf26eab801aeabe27815c4f15ccf013c77672e4b94f6,0xcef67b82e19e14af33e6f64780a799e27b43c06f05c2b82e45c1599edb99e10a,0x133daae0bb077833]=true):=⟨rfl⟩
def mU:=T0 eH iD eK iC
def c9:P0 (Ka 8 1024 mU [0x27b0bc2f0dc1b0dc05c170c5f05e0b82e02f05c0b8]=true):=⟨rfl⟩
lemma ac:Ea 512 mS mT mU=true:=by decide
lemma aa:Ea 256 mQ mR mS=true:=by decide
def mV:=T0 nf v0 iy nI
set_option maxRecDepth 4000 in
def ca:P0 (Ka 15 256 mV [0x95e27b5e0a799f1b8678de85c156cf10acee678453726e5b8a678aae4dd57000,0xe09f0b86f23c17017660289ec4f6178a7842a6789e2b8a78452bccf13daf0257,0x5ceb8542f60b8678452bccf33c2f0bf2f05c014bd6f3bc2f0bf2f05c009e17f2,0xab0bc2f75c05789ec2f6db8013c2f61b833c4f6c8f030]=true):=⟨rfl⟩
lemma a9:Ea 128 mP mQ mV=true:=by decide
lemma a7:Ea 64 mL mM mP=true:=by decide
def mW:=T0 v7 v6 nd eE
def cb:P0 (Ka 10 64 mW [0x8b15d842af89e09e27b04f461781731dc27809f47c1ec0ee1789e02789e17b08,0x44f6c27]=true):=⟨rfl⟩
lemma a6:Ea 32 mK mL mW=true:=by decide
lemma sa4:Ea 16 ta4 ta5 mK=true:=by decide
def mX:=T0 v3 eq ep iE
def mY:=T0 v1 nH nJ iF
def mZ:=T0 v4 v7 nd iG
set_option maxRecDepth 4000 in
def cc:P0 (Ka 21 64 mZ [0x548aaa8504a91492a44a954112010aaa8055444a91212a911255224552521110,0xaa1522]=true):=⟨rfl⟩
def l4:=T0 v7 eE nd iG
def ce:P0 (Ka 10 64 l4 [0x1549112]=true):=⟨rfl⟩
lemma af:Ea 32 mY mZ l4=true:=by decide
def l5:zY:=⟨iF,nH,nJ,⟨0,0,16,16,eb⟩⟩
def cf:P0 (Ka 11 32 l5 [0x2aa448a92244]=true):=⟨rfl⟩
lemma ae:Ea 16 mX mY l5=true:=by decide
lemma sa3:Ea 8 ta3 ta4 mX=true:=by decide
def l6:=T0 em v2 iH en
set_option maxRecDepth 4000 in
def cg:P0 (Ka 14 8 l6 [0x5c0b807d80c2f636605c170df702e2b82e01705c0b83f605c1f05c0b82e9f800,0xac6cd83660bb182e05c01705c0b8173605cdb31b305e2b8d9802e0b81f05c170,0xe0dc1707c60b81f3605d5f37c007c1f02e9b8c1702e05c1f03e05def02e0f80d,0x27b613c46f0de8f701789e60b827b62a280de27a0deaa01b05]=true):=⟨rfl⟩
lemma sa2:Ea 4 ta2 ta3 l6=true:=by decide
def l7:zY:=⟨nG,el,i3,⟨0,0,0,4,oF⟩⟩
def l8:=T0 fU v2 en iI
def l9:=T0 v3 eo eq iJ
def lc:=T0 v1 er nH iK
def lf:=T0 v4 v5 v7 iL
set_option maxRecDepth 4000 in
def ch:P0 (Ka 21 64 lf [0xe0b82e0b860b84ec1705c6c1760305db3000073b19d8c1709d8db05c176005c0,0x707c009d82e0b83e01705c0f82e0b82e0b8307c1f09c05d58d05d540005db602,0xb84e07c1705c1705c1]=true):=⟨rfl⟩
def lg:=T0 v7 v5 eE iL
def cj:P0 (Ka 4 64 lg [0x5c2707c]=true):=⟨rfl⟩
lemma aj:Ea 32 lc lf lg=true:=by decide
def lh:zY:=⟨v1,iK,nH,⟨16,0,0,16,-2091387285⟩⟩
def ck:P0 (Ka 5 32 lh [0x9c176138]=true):=⟨rfl⟩
lemma ai:Ea 16 l9 lc lh=true:=by decide
def lj:=T0 v3 eq iE iJ
def cl:P0 (Ka 4 16 lj [0x7c2711c]=true):=⟨rfl⟩
lemma ah:Ea 8 l8 l9 lj=true:=by decide
def lk:zY:=⟨iI,v2,en,⟨0,0,0,8,oF⟩⟩
def cm:P0 (Ka 8 8 lk [0x524817605c1381384e19c]=true):=⟨rfl⟩
lemma ag:Ea 4 l7 l8 lk=true:=by decide
lemma sa1:Ea 2 ta1 ta2 l7=true:=by decide
def ll:=T0 ei iM ek jZ
set_option maxRecDepth 4000 in
def cn:P0 (Ka 16 2 ll [0xb05d805c1f03e1dc1f313c0b8ee04dc1702ec0f82e0f80b83e05c1705d82e000,0x76605cd82e360b88dda5732fc0003ec1f01705c5f01707c07e0f81705c1702e1,0x6605c0b83e05c0b80bb02e661bb0bc02ec37307c08f6605cd83e360f807d9981,0xf8e3a07c0faa54aa00019db04e66305c0bb401760f82702e02e07c1760b8017,0x3e11d8709c0d99405c0f81707c0b81705c0f859b43805c176807da00bb3302ec,0xa48575900f84e0b80bb0]=true):=⟨rfl⟩
lemma sa0:Ea 1 ta0 ta1 ll=true:=by decide
lemma ga:∀p:Fin 4->E,zj p->xm 0 2 1 2 p<=-10647120/10^7:=ni 0 2 1 2 ta0 (by decide) (Sa sa0 (Sa sa1 (Sa sa2 (Sa sa3 (Sa sa4 (Sa sa5 (Sa sa6 (Sa sa7 (La ca8.1) (La ca9.1)) (Sa bU (Sa bV (Sa bW (Sa bX (Sa bY (Sa bZ (Sa a4 (Sa a5 (La dQ.1) (La dR.1)) (La dS.1)) (La dT.1)) (La dU.1)) (La dV.1)) (La dW.1)) (La dX.1)) (La dY.1))) (La dZ.1)) (Sa a6 (Sa a7 (Sa a8 (La c5.1) (La c6.1)) (Sa a9 (Sa aa (La c7.1) (Sa ac (La c8.1) (La c9.1))) (La ca.1))) (La cb.1))) (Sa ae (Sa af (La cc.1) (La ce.1)) (La cf.1))) (La cg.1)) (Sa ag (Sa ah (Sa ai (Sa aj (La ch.1) (La cj.1)) (La ck.1)) (La cl.1)) (La cm.1))) (La cn.1))
def Kb (f D:ℕ)(T:zY)(w:List ℕ):=(yg 0 2 1 1 2500 false f T D (w,0,256)).isSome
def Eb (D:ℕ)(T L R:zY):=let p:=xZ 0 2 1 1 D (yP T D 2500) T;vP p.1 L&&vP p.2 R
lemma Lb {f D T w}(h:Kb f D T w=true):0<D->zV 0 2 1 1 D T->∀p,yo T D p->xm 0 2 1 1 p<=(zs:E)/(S9:E):=fun hD hT=>yh 0 2 1 1 2500 false (by intro h;cases h) f T D (w,0,256) hD hT h
lemma Sb {D T L R}(h:Eb D T L R=true)(d:0<2*D->zV 0 2 1 1 (2*D) L->∀p,yo L (2*D) p->xm 0 2 1 1 p<=(zs:E)/(S9:E))(e:0<2*D->zV 0 2 1 1 (2*D) R->∀p,yo R (2*D) p->xm 0 2 1 1 p<=(zs:E)/(S9:E)):0<D->zV 0 2 1 1 D T->∀p,yo T D p->xm 0 2 1 1 p<=(zs:E)/(S9:E):=nj 0 2 1 1 2500 D T L R h d e
def tb0:zY:=⟨nk,jX,jY,⟨0,0,0,1,K9⟩⟩
def tb1:=T0 nm ei ek iN
def tb2:=T0 nG el i0 iO
def tb3:=T0 fU v2 em eL
def tb4:=T0 v3 eo ep eM
def tb5:=T0 v1 er et nL
def tb6:=T0 v4 v5 v6 ng
def tb7:=T0 eu ev v8 eN
def tb8:=T0 ex v9 nc nM
def cb8:P0 (Kb 15 256 tb8 [0x98af0d705c9b8ee0bc29f67b19e05e0b82f033d7735d6f3dcef0ef1dc7b80ef0,0xc379163781786e1bc2244f13daf10b70bc370af04f05c1701709e2b817097ae7,0x3c215b05e448a89e23cbc2b9c1e13c2a27908aeeb5d7715dc815b09e3bc48856,0x1bc4891533db0de1142f6c4216c278ef06f5dc2f0ef02ec4f0170bc8f0227b61,0x55b05e]=true):=⟨rfl⟩
def tb9:=T0 nc v9 v0 nM
def lm:=T0 eO fV nx iP
def co:P0 (Kb 14 512 lm [0x70170bc0b8eb82ec3c2b82e05c189e2b857c5e3dc7703791e2bd3b80b8ee31e0,0x71e37984f0bc37812e3b8ee05c33c8f02e05c0cf64785b99e0b805c0b8af33c3,0x4bc4bc2f0bc4bc56f19e278cf0cf73d8d4f005c1715f8b87706f13d98c4f605e,0x8efe3c7785c3c9133c6b93bc7b9ee83479056f1dc779de378ef0b78825e5795e,0xd6b82e05c17d2e47b00bb0bc77041ec27b1bc3de0ba4f30f085ee0f10af13c0b,0x5ccc8f02e05c9709705c1b82e052f05c571ef5785bd6f16f0efe3ccf15c33c5b,0xa1e054f609e378ef02f3bcd8e78de8bc17015c17631e35c6f0aec3bc17001760,0xb7c1e17b26f0bc0b8ae14f154f1a9e4bc2f05795e0decd83b8ae2b]=true):=⟨rfl⟩
def lp:=T0 eO iP nx iQ
set_option maxRecDepth 4000 in
def cq:P0 (Kb 13 512 lp [0xf02e1783b82ec15c2bb11e23c1702e00ef3bcaf4bcb7ade3bd0f30bcf7aeec00,0xcef3bc2f0bdb00186e1b9ee01705db70278ae0b986f02f0bc0b9b2ee0bd81bdc,0x552b]=true):=⟨rfl⟩
lemma sb9:Eb 256 tb9 lm lp=true:=by decide
lemma sb7:Eb 128 tb7 tb8 tb9=true:=by decide
def lq:=T0 ev i4 v8 eN
def lr:=T0 v9 i5 v0 iR
def lt:=T0 fV i7 ey iS
def lu:=T0 i9 ez eD iT
set_option maxRecDepth 4000 in
def cr:P0 (Kb 17 1024 lu [0xc09ee89ee87b86789ebbc779ee37827e1e3dc7763780c2e05c2f609e3786f000,0x852dc05d82e0b83bd6f61b80ef15d81b82e15c170c78b77bd8ae113c0bb317cd,0x815e7786e16f678ae04b82e0b8c1702e13dd135d4791bd04f3dc7b848f1bc778,0x2e05705c2bc371bc85c1702e09e01bcaf1fe0b8de3b98de0bb007795e778de1b,0xe05c97099e778ae259ec4f02f05caf04b82e0baae06791ec787782dd575dce78,0x7062b82e02ec25cb79de1f719e5799e278b3d88f05c05dc78de2bc37023c1702,0x1bc57611ec17097366cc05c2f602e2de0f757f1bc0eebf8ee77816f1bd375dc1,0xdc1722e2de778ded0f016f79de3bc4889e578ef1de24de173bdcf09de4dd7700,0x22782ecbb8a78ef0cf35c1705e3bc3bca979df47b7bc17002782e1]=true):=⟨rfl⟩
def lv:=T0 eD ez iv iT
def cs:P0 (Kb 8 1024 lv [0x1dec2f1bc37005c170dec3700bc7702e0dc7f05efb82e0]=true):=⟨rfl⟩
lemma am:Eb 512 lt lu lv=true:=by decide
def lw:=T0 fV ey nx iS
set_option maxRecDepth 4000 in
def ct:P0 (Kb 15 512 lw [0xe18f05c3bc4f0bc170cf2771bc1703b82e05c44f3bc3799bc9e278b5c6f21e00,0xb889e0b85e1de778778e782e05d2f2cf1bc0b85e29e14f0bf4f93c0aecc478e,0xab8f705c627984f13cc4f3036278d78de09e378de0af623c0b8ab82e05c0eecc,0xc05d85e2bc2789eb3c15bc17b1dec26ec37b0f715c17005d983705c02e4ef2ae,0x13c4f02ec15c5705c05c05c6785e0b8f75dc53]=true):=⟨rfl⟩
lemma al:Eb 256 lr lt lw=true:=by decide
def lx:=T0 v9 iR v0 nM
set_option maxRecDepth 4000 in
def cw:P0 (Kb 15 256 lx [0xcef0ef05cb732570a579de37b9e02e1e48970f244dcb729b89de4aee4dd77000,0xb80113d8ee63782f19de5bc0de44a278ee3bcb78912bcaf13dcf033c170bc0b,0x5e05c7712f1bc3bcef02e1b84f1b349e637981718ee0b80a97ade7785f47b69e,0x1bb0044f6c0b8af60bc3bc48aa5e25e2bd4f19edef33bc9bdcf6de0b803bc6f0,0xd8085ed85e617985e02f61bd800dec0b81705d80b8178de1bd89e1bb01de37b6,0x95e7785e17b13]=true):=⟨rfl⟩
lemma ak:Eb 128 lq lr lx=true:=by decide
lemma sb6:Eb 64 tb6 tb7 lq=true:=by decide
def ly:=T0 ng v5 v6 eR
def cx:P0 (Kb 11 64 ly [0x84bc2f1bc2bf8de36c2bcd91e0de35fcc775fc35fc806f23db1bc21e378dec08,0x2c4f09e1bcd0f6240dec57630bc27]=true):=⟨rfl⟩
lemma sb5:Eb 32 tb5 tb6 ly=true:=by decide
def lz:=T0 v1 et nJ nL
def lA:=T0 v4 v6 nd ng
def lB:=T0 eu v8 eF eN
def lC:=T0 ex nc nf nM
def cy:P0 (Kb 17 256 lC [0x278ae05c155f157c6b8a6b90d785c89e42be2f8df13bc378770afe87784f0cf0,0x79178b66460f362370aee6d798ef06f05c2b844f73c3790b70dc2f0af186e05c,0xf0dc27815114af12dcdaf6eec14b710bcd98513c13c6f6017237981709de6cc3,0x1216c278ef1b05c1bc0bb602ed816c2786f1054cf6c278421497a27b62227b02,0xb9b30a379220abbbc422d1e4817c1e23cf8f09e16cf24415b09e3bc496c1786f,0xbdb04f084542f6c13c22ad84f08a89e25aeafa27b8572fe82a27908a379229e0,0x1550]=true):=⟨rfl⟩
def lD:=T0 nc v0 nf nM
def lE:=T0 eO nx nK iU
def cz:P0 (Kb 14 512 lE [0xc0b82e02e037b359e379b600b82e1785e047b02e05c5bb311ec0b817005d82e0,0x178ae0ab8ae05cab86e05c2791e61b02e66cc2791e61b1dc09b82e05c0b88f05,0x82e02ec0b8cbd81702e36605c0b81701785e2bc0b817067ade0bc4f1b636602e,0x17302e55d5702e05c1b13c0bdb017aae09ec578db301702e05ed8c1702e02e0b,0x43db705c6036c4f0678de6b8b3c2f93c05c2f15cf7005ef7b1b360dc6c0b84dc,0xc0bcaf33c15ec3799e02e1785eb7804f13cef1cf76b80b8ae196e4790b8ae0b8,0x3608f0bc2f0ae02e0b80bd81715c05c33d89e767989e61b73bda1e06c4f04f33,0x2f6c33c4f6]=true):=⟨rfl⟩
def lF:=T0 eO iU nK iQ
set_option maxRecDepth 4000 in
def cA:P0 (Kb 17 512 lF [0xc77890af6c1786f0af09ed82f0de05ec1705c06ec3700a57a5ea785ed7c5ec00,0x5c0af33c2f6d80589e3782786f02f83c5782f93c1b815e6795e7789ec02b613,0x2bccf0bd804af33c2f0bc2f0dc0550bc2a17813f0bc9ee0dc54fc146f241bc4f,0x1552f53ccf9bc2f6c004af33d]=true):=⟨rfl⟩
lemma aq:Eb 256 lD lE lF=true:=by decide
lemma ap:Eb 128 lB lC lD=true:=by decide
def lG:=T0 eF v8 iw eN
def lH:=T0 nf v0 ix iV
def lI:=T0 nK nx eG iW
set_option maxRecDepth 4000 in
def cB:P0 (Kb 16 512 lI [0x3c0ae0b817161786f1de30bc4b985e33c0def781715e2b915d16f05c6f821e00,0xbcef33d0133c37a0f6c1b83765e0b980ae0b8176609719f77b61e1bc66bb0171,0xb8ae0dc05c17600bb302e23b82e2bc779de8ef4820f605c2f09751e1782e0b83,0x9e53d0133c4f057613d88bf770dd99802f2b80b933c3bb09e2786790791e13c7,0xbd8170bc6dc17602e02e1bc2f02e1b8679ee37b203b85e05ce1709e67b1]=true):=⟨rfl⟩
def lJ:=T0 nK eG iA iW
def lK:=T0 iB eH eK iX
def lL:zY:=⟨iY,iZ,⟨1024,0,1024,0,K2⟩,h6⟩
def lM:zY:=⟨⟨3072,0,1024,0,K4⟩,hh,hX,g3⟩
def lN:zY:=⟨g4,⟨5120,512,2560,0,K6⟩,g5,g6⟩
set_option maxRecDepth 4000 in
def cC:P0 (Kb 13 8192 lN [0xbdb1b02e0d705c0b817163b86f23605cd84f027b09e05d47b11e3dc7702e00,0xde4617817305c2f29e19e67a044f362bb00dd8170ee3b83b89e05c4ae42f0bdb,0xec01785c1700b86f1bc2f61b826ec2b86e1ae1b81700b82e23c1702e113c4f60,0x1bc4f1de1b8e]=true):=⟨rfl⟩
def lO:zY:=⟨g4,g5,⟨4096,0,4096,0,K2⟩,g6⟩
def lP:zY:=⟨⟨12288,0,4096,0,K4⟩,g7,g8,g9⟩
def lQ:zY:=⟨⟨24576,0,8192,0,K4⟩,gd,ge,gf⟩
def lR:zY:=⟨⟨49152,0,16384,0,K4⟩,gg,gh,gi⟩
set_option maxRecDepth 4000 in
def cE:P0 (Kb 15 65536 lR [0x903b82e6d8d84f016e1b82e1de7f877605c51ec0b8178ee605c13cff05c15d80,0x33783722789e13c6cc17b0de03ae0bb5705c1bc2f11e0b6c45725ae6f81793c5,0x742c0ba7705d0b8477405db0d81702e6bd8172bf81713c17c05b1ae1bc13d86f,0xb76dc37144f113c27815b215b0a9f8d817155f42b5e217b2f1ae278055f0ae45,0x2e7bc1702e06c47b186e0dc0b817605c0bb02e00b856d98db04f0562b827b610,0xadb06c0b8a7e05c2f91bc0b9f71b02e05c05ed9980b8eec02e0b81702e75c170,0x285e17b6013d13c6c3705c037605cc2f02e0]=true):=⟨rfl⟩
def lS:zY:=⟨gi,gg,gh,⟨41984,1024,21504,1024,nY⟩⟩
def cF:P0 (Kb 12 65536 lS [0x6b5c2bfafe805db00bdb9e204f6179990b82e62789e802789e99e09e0dc17308,0x85e27b23cc22db115904f57d077]=true):=⟨rfl⟩
lemma aB:Eb 32768 lQ lR lS=true:=by decide
def lT:zY:=⟨gd,⟨18432,1024,13312,0,eg⟩,ge,gf⟩
set_option maxRecDepth 4000 in
def cI:P0 (Kb 13 32768 lT [0x3f0371dd8db057f06e30bd836ccc1dc8f60c2f33660b82ec0305c0b89705c170,0x19e85e0bc1789e61b86e0b802789e57b60a9f9]=true):=⟨rfl⟩
lemma aA:Eb 16384 lP lQ lT=true:=by decide
def lU:zY:=⟨g8,g7,⟨8192,0,8192,0,K2⟩,g9⟩
set_option maxRecDepth 4000 in
def cJ:P0 (Kb 11 16384 lU [0xe7bc00be0b84fbbe1718ae0bb036605cd81719e0b82e36605cd8170de7f87f00,0x9ed8de0ee15db04f05d8db0173588d]=true):=⟨rfl⟩
lemma az:Eb 8192 lO lP lU=true:=by decide
lemma ay:Eb 4096 lM lN lO=true:=by decide
def lV:zY:=⟨g3,hh,hX,⟨2176,128,1664,128,-2061553283⟩⟩
def cK:P0 (Kb 9 4096 lV [0x5b616c27837dc2e09e0b82e04f05d9817b05c33c04f6c05c2f13c4f1bc0]=true):=⟨rfl⟩
lemma ax:Eb 2048 lL lM lV=true:=by decide
def lW:zY:=⟨iY,iZ,h6,⟨1152,128,640,128,ef⟩⟩
set_option maxRecDepth 4000 in
def cL:P0 (Kb 15 2048 lW [0x55cdb0dc185e05c2a278aec214b712dc17c2edbc170557d0a27a0af2dd867800,0x27a278e7715c37035c1702e144f13c576610a979ee5786799e0a1789ed80cf,0x99ec5705c2f077833cef15c5705c13d5755d014af9bd89e1bb]=true):=⟨rfl⟩
lemma aw:Eb 1024 lK lL lW=true:=by decide
def lX:=T0 eH iD eK iX
def cM:P0 (Kb 9 1024 lX [0x27b6c6f06cc3701705c36c05d81701705c1b82e05c3625cfb83b82ec5c0b8]=true):=⟨rfl⟩
lemma av:Eb 512 lJ lK lX=true:=by decide
lemma au:Eb 256 lH lI lJ=true:=by decide
def lY:=T0 nf v0 iV nM
set_option maxRecDepth 4000 in
def cN:P0 (Kb 17 256 lY [0x4f6d7810bdb6bc04f6178d83705583c42b3788a5b896e15c535c55f4fe678000,0xc2f62bb001789e5dc170bc09e1b82e60de2b8176602ab6c13c2156d8278450bc,0x3014cf1bd573dd8c4f09e27810a85eab85e19e114af33c4f0bd8aec012bcaf1b,0xccf33d4f6bbb004af3bcef5bcf735d800bdb2f05c5707782e0b82f08f15d80bb,0xc004f6c3705d8113c2786e2b82ec060b81705c0b8289ecd705c13d989ec0452b,0x285ec2f61bb00af33c2f2dd86e]=true):=⟨rfl⟩
lemma ar:Eb 128 lG lH lY=true:=by decide
lemma ao:Eb 64 lA lB lG=true:=by decide
def lZ:=T0 ng v6 nd eR
def cO:P0 (Kb 12 64 lZ [0xb82e6c164788d81709ec67809e2bb305ecc02e17b13c6f005713d13c13c47b08,0x113db05c170278b60b84f085b09e2d982bc1e86]=true):=⟨rfl⟩
lemma an:Eb 32 lz lA lZ=true:=by decide
lemma sb4:Eb 16 tb4 tb5 lz=true:=by decide
def k3:=T0 v3 eM ep gj
def k4:=T0 v1 nL nJ gl
def k5:=T0 v4 ng nd gm
set_option maxRecDepth 4000 in
def cP:P0 (Kb 21 64 k5 [0xc17182e0bb031c60b82ecc18060b82e0f800b84e20e43b302e13b1b6d8602e30,0x707c1f03e0b82e0b82e00f83e0f80bb555015002e05db303e0b82e02e05c1705,0x1f05c1f05c1705c1f002]=true):=⟨rfl⟩
def k6:=T0 ng eR nd gm
def cQ:P0 (Kb 4 64 k6 [0x9c1f02e]=true):=⟨rfl⟩
lemma aD:Eb 32 k4 k5 k6=true:=by decide
def k7:zY:=⟨gl,nL,nJ,⟨0,0,16,16,ec⟩⟩
def cS:P0 (Kb 6 32 k7 [0x7da05c09c1740f8]=true):=⟨rfl⟩
lemma aC:Eb 16 k3 k4 k7=true:=by decide
lemma sb3:Eb 8 tb3 tb4 k3=true:=by decide
def k8:=T0 em v2 iH eL
set_option maxRecDepth 4000 in
def cU:P0 (Kb 14 8 k8 [0xae1f83e02e0bb60b80176605c0b83f66660b82e02e0b83e03f61fc0b82e0f800,0xc1715e0b85e182ec03f82e1fc0f82e0b83e07c03ec06c2f02e3605c0b82e0b80,0x2e0b82ec17005c1f00170fdb0dc182e0fc1705c01705c0b81730bc0b82fa5d8,0x1732cc0f8360b82e01f07c1f182e07cdb01705d4fb1b60aec032dc0b86e1fc1f,0x5b402ed0b35a0417207c0baa55428058]=true):=⟨rfl⟩
lemma sb2:Eb 4 tb2 tb3 k8=true:=by decide
def k9:zY:=⟨nG,el,iO,⟨0,0,0,4,K9⟩⟩
def kc:=T0 fU v2 eL gn
def kd:=T0 v3 eo eM gp
def ke:=T0 v1 er nL gq
def kf:=T0 v4 v5 ng gr
set_option maxRecDepth 4000 in
def cV:P0 (Kb 21 64 kf [0xa90aa85552a8055415445521552a808002aaa842aa102aa90455521155452040,0x155501542]=true):=⟨rfl⟩
def kg:=T0 ng v5 eR gr
def cW:P0 (Kb 10 64 kg [0x1555104]=true):=⟨rfl⟩
lemma aI:Eb 32 ke kf kg=true:=by decide
def kh:zY:=⟨v1,gq,nL,⟨16,0,0,16,-1977892479⟩⟩
def cX:P0 (Kb 3 32 kh [0x1388e]=true):=⟨rfl⟩
lemma aG:Eb 16 kd ke kh=true:=by decide
def ki:=T0 v3 eM gj gp
def cY:P0 (Kb 6 16 ki [0x19c2719c09c1705c270]=true):=⟨rfl⟩
lemma aF:Eb 8 kc kd ki=true:=by decide
def kj:zY:=⟨gn,v2,eL,⟨0,0,0,8,K9⟩⟩
def cZ:P0 (Kb 14 8 kj [0xf82e82e02757c05d81704e555508554840138]=true):=⟨rfl⟩
lemma aE:Eb 4 k9 kc kj=true:=by decide
lemma sb1:Eb 2 tb1 tb2 k9=true:=by decide
def kl:=T0 ei iM ek iN
set_option maxRecDepth 4000 in
def b6:P0 (Kb 16 2 kl [0x7cc4f02f07f2e002e0b82e03e0f80f82e0f80f82e6f80b83e05c1705d82e000,0x63602e01f15d82e007d81703e05c1705c1f60170c1702e0bb02f83e05c17182e,0xb80bb0bc07ecc1f82e17c3f05c0bb05c00127660b8c1f01f05c0b8c1f01f05db,0x7c0b81707c03ec0f817605c0b80b82e05cc0b8bec1700b86ec1f005d9817360,0x17502e0ee0574e1704f55005e778de06e0b837b62a28002e0b81702e0b837017,0x705cc1f01766017605c1701702e0bb05c60b8c02ef781766cc0ac8db113c23b8,0x8be615d914a405d0a4a255554a80003e0bb02]=true):=⟨rfl⟩
lemma sb0:Eb 1 tb0 tb1 kl=true:=by decide
lemma gb:∀p:Fin 4->E,zj p->xm 0 2 1 1 p<=-10647120/10^7:=ni 0 2 1 1 tb0 (by decide) (Sb sb0 (Sb sb1 (Sb sb2 (Sb sb3 (Sb sb4 (Sb sb5 (Sb sb6 (Sb sb7 (Lb cb8.1) (Sb sb9 (Lb co.1) (Lb cq.1))) (Sb ak (Sb al (Sb am (Lb cr.1) (Lb cs.1)) (Lb ct.1)) (Lb cw.1))) (Lb cx.1)) (Sb an (Sb ao (Sb ap (Lb cy.1) (Sb aq (Lb cz.1) (Lb cA.1))) (Sb ar (Sb au (Lb cB.1) (Sb av (Sb aw (Sb ax (Sb ay (Lb cC.1) (Sb az (Sb aA (Sb aB (Lb cE.1) (Lb cF.1)) (Lb cI.1)) (Lb cJ.1))) (Lb cK.1)) (Lb cL.1)) (Lb cM.1))) (Lb cN.1))) (Lb cO.1))) (Sb aC (Sb aD (Lb cP.1) (Lb cQ.1)) (Lb cS.1))) (Lb cU.1)) (Sb aE (Sb aF (Sb aG (Sb aI (Lb cV.1) (Lb cW.1)) (Lb cX.1)) (Lb cY.1)) (Lb cZ.1))) (Lb b6.1))
def Kc (f D:ℕ)(T:zY)(w:List ℕ):=(yg 0 1 2 0 2500 true f T D (w,0,256)).isSome
def Ec (D:ℕ)(T L R:zY):=let p:=xZ 0 1 2 0 D (yP T D 2500) T;vP p.1 L&&vP p.2 R
lemma Lc {f D T w}(h:Kc f D T w=true):0<D->zV 0 1 2 0 D T->∀p,yo T D p->xm 0 1 2 0 p<=(zs:E)/(S9:E):=fun hD hT=>yh 0 1 2 0 2500 true (fun _=>⟨rfl,rfl,rfl,rfl⟩) f T D (w,0,256) hD hT h
lemma Sc {D T L R}(h:Ec D T L R=true)(d:0<2*D->zV 0 1 2 0 (2*D) L->∀p,yo L (2*D) p->xm 0 1 2 0 p<=(zs:E)/(S9:E))(e:0<2*D->zV 0 1 2 0 (2*D) R->∀p,yo R (2*D) p->xm 0 1 2 0 p<=(zs:E)/(S9:E)):0<D->zV 0 1 2 0 D T->∀p,yo T D p->xm 0 1 2 0 p<=(zs:E)/(S9:E):=nj 0 1 2 0 2500 D T L R h d e
def tc0:zY:=⟨nk,⟨0,1,0,0,K9⟩,⟨0,0,1,0,oF⟩,⟨0,0,0,1,K1⟩⟩
def tc1:=T0 nm gs gt gu
def tc2:=T0 nG eS gv eT
def cc2:P0 (Kc 11 4 tc2 [0x8ae05c5711bd0b82bb09e73c6f01783e05d81f01705c0f8548925428]=true):=⟨rfl⟩
def tc3:=T0 nG eS eT gw
def tc4:=T0 fU eW eY gx
def cc4:P0 (Kc 10 8 tc4 [0x1544912]=true):=⟨rfl⟩
def tc5:=T0 gx eW eY gy
def tc6:=T0 gz gA d4 d6
def cc6:P0 (Kc 2 16 tc6 [0x1]=true):=⟨rfl⟩
def tc7:=T0 gz d4 gC d6
def tc8:zY:=⟨⟨16,0,0,16,-2143792956⟩,nN,gD,fW⟩
def cc8:P0 (Kc 2 32 tc8 [0x1]=true):=⟨rfl⟩
def tc9:=T0 gD nN gE fW
def km:=T0 gF d8 de nh
def b7:P0 (Kc 8 64 km [0x54922]=true):=⟨rfl⟩
def kn:=T0 gF nh de df
def b9:P0 (Kc 21 64 kn [0x2a8a248a9112a491151250a9251225245444a4924a44a445229148a48948]=true):=⟨rfl⟩
lemma sc9:Ec 32 tc9 km kn=true:=by decide
lemma sc7:Ec 16 tc7 tc8 tc9=true:=by decide
lemma sc5:Ec 8 tc5 tc6 tc7=true:=by decide
lemma sc3:Ec 4 tc3 tc4 tc5=true:=by decide
lemma sc1:Ec 2 tc1 tc2 tc3=true:=by decide
def ko:zY:=⟨gs,⟨0,2,0,0,K9⟩,gt,gu⟩
def kp:=T0 eS gG gv eT
def ba:P0 (Kc 14 4 kp [0xf81702ec3f9860bb05c01705c1705c02ec97007c1702e0b82e05c07ec1703e0,0xe05c2702e05c07d82f17c09f05c0b81702e05cc79ee05c57b1b600bb60b807ec,0xb86e02e0bb323e0df83c0b86f603e7780b82e0bec02e1382e02e07db05c00f83,0x2ec0b81702e07c1701f05c0f83]=true):=⟨rfl⟩
def kq:=T0 eS gG eT gw
def kr:zY:=⟨eW,⟨0,8,0,0,K9⟩,eY,gH⟩
def bb:P0 (Kc 15 8 kr [0xe01705c47d89f02e0ee0b8ff35e05c1707f6089e15c89e05c7702b89e1dd86f0,0xb86e0b84b82e601705c1705c01705c1bb017605ecc8f9803e0b85f603e0b82,0x730176c1b02e0dcdb19805c1705c1700b82ec0b80b8fe02e0b82e42e02e0b82e,0xb82e05c0b81702e05c2baae05c971ef05c60b81]=true):=⟨rfl⟩
def ks:=T0 eW gH eY gy
def kt:=T0 gA gI d4 d6
def ku:zY:=⟨⟨16,16,0,0,nX⟩,nn,nN,gJ⟩
def bc:P0 (Kc 8 32 ku [0x2aa142]=true):=⟨rfl⟩
def kv:=T0 gJ nn nN fW
def kw:=T0 gK dg d8 nh
def bd:P0 (Kc 8 64 kw [0x55488]=true):=⟨rfl⟩
def ky:=T0 gK dg nh df
def be:P0 (Kc 21 64 ky [0x15545111542155220aa228525255492842a42a8254949129052290a908]=true):=⟨rfl⟩
lemma aP:Ec 32 kv kw ky=true:=by decide
lemma aO:Ec 16 kt ku kv=true:=by decide
def kz:=T0 d4 gI gC d6
def kA:=T0 nN nn gL fW
def kB:=T0 d8 dg dh nh
def bf:P0 (Kc 11 64 kB [0xbc5745e13c0bd8170ded857f06eaf86f1dc1bc05ec179042f2bcc82785ec1bc4,0x2bc3705c3b86f0ef72e0b85702e0]=true):=⟨rfl⟩
def kC:=T0 nh dg dh df
def kD:zY:=⟨di,⟨0,64,0,64,K2⟩,dj,gM⟩
def kE:=T0 nO gN nP dk
def kF:=T0 nQ dl ny gO
def bg:P0 (Kc 12 512 kF [0x645c37977313c17986f2ee189e5dd7786f1de43cc6f323c23d88f611ec309e44,0x25d82e0bc17957185e]=true):=⟨rfl⟩
def kG:=T0 nQ dl gO dm
def kH:=T0 gP nR nS dn
def bh:P0 (Kc 10 1024 kH [0x13bd86f02ec8f0f0f31bd8312]=true):=⟨rfl⟩
def kI:=T0 dn nR nS dp
def kJ:=T0 dq dr nz gQ
def bk:P0 (Kc 16 2048 kJ [0xf7feffcffc2fffcffdff827ffeffdffbff017ffeffdffbff7feffc33cb798f24,0xfbff61e4bfff15e63fff03bcb798f212e5795fff817ffeffdff82bcafffc2bff,0x6c0de37a1e1dec63c02e57bffc33c4f057cde7ffbff7feffc43fff7feffc05ff,0xfffc02f65fff3ffc05fff82fffc797809e3786f1de37a1e11e15785e1dc0b9cf,0xbb5dc3706e0171dc2f13c1dc02e7ba9efff7feffdff825ebbffe15e2788]=true):=⟨rfl⟩
def kK:=T0 dq dr gQ fY
set_option maxRecDepth 4000 in
def bl:P0 (Kc 17 2048 kK [0xe87ffe7fe26f43fff04fffdff9ff95fff9ffbff3ff43fff7fe7feffc04f1de24,0x247ffffdcfffcffdff9ffbffffc4fffcffdff9ffbff0774bc2fffdffbff7fe7f,0xfe7fe31fffffe17ffe3ff7fe1fffffa1effdff9ffbff1fffffb7feffcffdff82,0xffec43c36bcc6f08f15e3bcc791b0de23d8378ef21e485ffe6fffffffc8fffc7,0xbff7fe7fe7ff07ffeffc27ffeffc7fe17ffeffcffe0fffcffcffccfffdff81ff,0xfff1ffffec30f3dcc7b1e178b5d0f43cabc2f00bbfffff8fffcffdff9fffff07,0x7791227785ec37891202eda6e1170bcaf15ec0bd99e333c6781aee7bc27bde83,0x5dc7743ccb89ee48d9e890173bc4785e3bcd3c6f11e423c6f11e484cf0bd8]=true):=⟨rfl⟩
lemma aX:Ec 1024 kI kJ kK=true:=by decide
lemma aW:Ec 512 kG kH kI=true:=by decide
lemma aV:Ec 256 kE kF kG=true:=by decide
def kL:zY:=⟨gN,⟨0,128,0,128,K2⟩,nP,dk⟩
def kM:zY:=⟨dl,⟨0,256,0,256,K2⟩,gR,dm⟩
def kN:=T0 nR gS no gT
def bm:P0 (Kc 8 1024 kN [0xb8ee0bb00b82e0b81bb602f0dc6f1bc00b82e7dd98278de23cc378]=true):=⟨rfl⟩
def kO:=T0 nR gS gT dp
def kP:=T0 dr gU gV fY
def bn:P0 (Kc 16 2048 kP [0x3d18f13c4798f41215bcb79dec1de05c2f53c647833c7786785e0b8f709e1de4,0x1de0172bccf0bc6f00bda0f15e278de0c6f1de43cf78de23ccd82f11e0b798f6,0x57a9e5bcef0cf43d917b00bccf13c6c4f027b321e65d80de3786f21ecc3bc3bd,0x3d8378af73c2f0ef013c48a7b15c0bb3dcd1702f4bc0c782e617a8f1bc017c5c,0xf21e485bf376bf0f6379849e4786f66091a3c6f31bc05caf0bdb0373caf1de37,0x77aee13e8f21e65c70f448e370ee13c171dcc3c0bc8f1de5bc8bc6]=true):=⟨rfl⟩
def kR:zY:=⟨gU,⟨0,1024,0,1024,K2⟩,gV,fY⟩
def kS:zY:=⟨⟨128,1664,128,2176,-2073702678⟩,gW,ds,gX⟩
def bo:P0 (Kc 10 4096 kS [0xf0ef665bc62b81702e6cc27b00dc1760bc361bc3bc77323c378c770af6c4d990,0xcf3bc6]=true):=⟨rfl⟩
def kT:=T0 gX gW ds np
def kW:zY:=⟨gY,⟨0,4096,0,4096,K2⟩,gZ,nq⟩
def bp:P0 (Kc 15 8192 kW [0x8de23c37851e378ef21e3bc0ff37c3f982e1dcc3b8ee1bc05c0bd7f2fe05c378,0x6f0de201705c1b9d705c0bb12bb59ebbcbb8ae13c6f0de31bc4782f13c479a7,0x5dcf0ef0de1dec0bb9e313c6f06f16bc6f0de0ae0b8d72febfa0b66208de57b,0x2ec6f22f480179bc0b8ee13c4f00b92ec1eec778de7783bc1bc6f21e482678de,0xe05e57185e3bc36e1b82e02e0b82ec04f15c0b84f63c37805c1715c5fd7f1fe0,0xf1ee3783dd7f45d187a464f2407b89e4790f1c3dcf1bc20df079cf6243aedba2,0xe405c8f13c6dc178dc1ae4b91e833d9de0cf3bd6f102bafe3fc7782e35c1bdb3,0x3b8ae378af8aebf813d8f0d]=true):=⟨rfl⟩
def kY:=T0 gY gZ nr nq
def bq:P0 (Kc 13 8192 kY [0xdedb982e05c2f02e15e02e5785ef78de0178ded0f01bd91f278de03bcef619e0,0xe43c2f0deeef012e17b23c65e47b9e37816f13d96f18f43c43d88f0cf04bc371,0x5788f08f15c3b81718dec73ecf641e054f1bd6f1de100b82e1781b92e02e0b95,0xf01767b841e4796f056f2dedbd8de49e478170cf33ca7a9e01b82ec0bb570d76,0x6f83d2b935c805c1705db005ef731bc23d0f200b82e578778de0b980b9ae1be6,0x9e1791e02e2b91e0]=true):=⟨rfl⟩
lemma sc41:Ec 4096 kT kW kY=true:=by decide
lemma sc39:Ec 2048 kR kS kT=true:=by decide
lemma sc37:Ec 1024 kO kP kR=true:=by decide
lemma aZ:Ec 512 kM kN kO=true:=by decide
def kZ:=T0 dl gR ny dm
def j3:=T0 nR no fZ nS
def br:P0 (Kc 8 1024 j3 [0x5c1705cc7712e613c4f0]=true):=⟨rfl⟩
def j4:=T0 nR no nS dp
def j5:=T0 dr f4 nz f5
def bs:P0 (Kc 10 2048 j5 [0xec86789e13c67827b609e02ec1b90f60172b7a45bd16f60ee0b90f0dec7b833c,0xad]=true):=⟨rfl⟩
def j6:=T0 f5 f4 nz fY
def j7:zY:=⟨f6,⟨0,1536,512,2048,nF⟩,dt,ds⟩
def bt:P0 (Kc 10 4096 j7 [0xbb60b80b82e4b860b85ec05e27b6017b3360bc4f013db31b09e60deb78de20]=true):=⟨rfl⟩
def j8:=T0 f6 ds dt np
def j9:zY:=⟨f7,nr,⟨0,2048,1024,5120,nW⟩,f8⟩
def bu:P0 (Kc 14 8192 j9 [0xffe0c4f647823c189e3bc47a2f613c47a2f1bc3788f30d986f1de43cc2de3790,0xde1efffdff88f0de017ffe13c3785e0bc17ffeffc1dfffbff7fe6fff2af0de37,0xa4f613c02e17d5e7780974bd8f43fff01785efff02bcaf43fff07ff82f09e178,0x176c7700b85e578d701715e47a4f15e17]=true):=⟨rfl⟩
def ja:=T0 f7 nr f8 nq
def jb:zY:=⟨⟨512,4608,512,10752,eh⟩,f9,fc,fd⟩
def bv:P0 (Kc 14 16384 jb [0x8c2f361ffee7bff0de305bd6f611f5790f621ec3781be0f1bc609ed86f186f04,0xc799e31e1798f01759fff95fff827aef02f62beaf04f0bfff0ef21ec1ffec779,0x798de0bc29e087b05e05c0b81721ec1785702e6e7a8fabc9beef02df0785e3dc,0x1e0279de378679de1bc278279de33c778f785e43c4f606f653c378b3dcf31bc3,0x12791ec4787b8570ae05d2791e2bc3b82fabc4f08f60bccf6063c4f13c678cf3,0x2b7953c67a9e29e86a78cf53c6a794f]=true):=⟨rfl⟩
def jc:zY:=⟨fd,f9,fc,⟨0,4096,0,12288,K4⟩⟩
set_option maxRecDepth 4000 in
def bw:P0 (Kc 13 16384 jc [0xf0bcc7a1e08f23c47b55ec11e05ec7790f3633c878c4f21e23c16f53d4f16f40,0x4f09ec6f000baaef7dde0af1bc8f02fe3da78a785e378c6f0de0178de23e0f02,0xbb6c5702e0b8182e0b95e87b9e3657b9e01b33c4f0caf0bdb04bc2f63786178,0xbc2f0bd8005d85e1bc05cd89e19ec6f0c4fcbc43c05c2fb3c02f13d8790f2de0,0xb99e02ef799e067bae779bbb6e27dde6780ef1dc4f1de201705d85e5791ec782,0x55ebfd1e83]=true):=⟨rfl⟩
lemma sc52:Ec 8192 ja jb jc=true:=by decide
lemma sc50:Ec 4096 j8 j9 ja=true:=by decide
lemma sc48:Ec 2048 j6 j7 j8=true:=by decide
lemma sc46:Ec 1024 j4 j5 j6=true:=by decide
lemma sc44:Ec 512 kZ j3 j4=true:=by decide
lemma aY:Ec 256 kL kM kZ=true:=by decide
lemma aU:Ec 128 kD kE kL=true:=by decide
def jd:=T0 di gM dj fe
def je:=T0 nO dk nP du
def jf:=T0 nQ ff ny dv
def bx:P0 (Kc 17 512 jf [0xe3bc3798f6666498f66664c7b333302de3bc0bd991e43ccbd8f30ef2de63c924,0x83bfff43c878fff331adec631e63d16fffd0f31e3ffccc43cfff6633063c6f0d,0x1705e0bc37805c4f6ffc47b1ffffe378fffff23c15e37ffe378cdff95e3bc297,0x5e61bd99ffb09e613c73d9b0f23c0278de1bcc0b85e35dcbb82780bb05c0b8c,0xffff89e03799fff9de02fffc27ffe3780df279818f66605c27b21ec5dcf79ffb,0x16bffe6790fffc63c02edb7ff8c067ffe67867ffe278fff631ffffec780bfff7,0xffdff836db53c60c176a789e0171b6fff04f057ffeffc1ff8ee9795fff8cfffc,0x1705d2fffd2f21fff818ee17ffe1dc15fff8af]=true):=⟨rfl⟩
def jg:=T0 ff dm ny dv
def jh:=T0 dn dp nS dw
def ji:=T0 dq fg nz nA
set_option maxRecDepth 4000 in
def bz:P0 (Kc 15 2048 ji [0xff1bc06f33c778ef605bc25daf6878ffcef21e7278de08791e643c8f07798f24,0xfeffc57ffe33c197ffcfff7fe7fedffffe3784f1fffffffb07ffff89e323cfff,0x1bc7ffff95effdff9ff84f04fffd2fffcfffffffd87fedffffec06780b9ee7bf,0x7ffe7feffcfffff33dffbff3fffffff601bc778de05bd6f4ffcafffcffdff98f,0xde63d86378de30fffff2bdffbff14f0deb791e2decb7b0b7a5bd8b7a1ffffe6,0x7ffffffedff8fffffffd83ff2bdffaae7ffffffec3ffdff89fff8de016fffcef,0xff7feb7adec07fec7ffe1ee27ffe3ff60bdffb37fe1788f005dfffffffaae7fe,0x1763ba5efff7feffdff80174bdffeffcfff7feffdff815e57ffe36978d2f7fe3,0xe97bff7fe005c2fffcfff3ff7ff9ffa5fff9ff83ffc6f3ff1bdff837ffeffcc0,0x2e0bffefff26f7fefff7fe7f]=true):=⟨rfl⟩
def jj:=T0 fg fY nz nA
def jk:=T0 fh np dt fi
set_option maxRecDepth 4000 in
def bA:P0 (Kc 16 4096 jk [0x27ffe1ffffe278778617ffe2efff82b95e57ffe027fffffa1e07784b9de63c90,0xe179ee067b0bdff87787785e47882f83c6f06f31bc379056e3bb0af3dc6b9cf6,0x7fe7796f31effd999ffb330b7805c173dc05c173dc75c1760dffe30bd7700b82,0xfecfffff1bfff1ffffec3ff0578ae47a5e3173fffffff6025dffe33cffd0f31e,0xf1bfff1ffffe17ffe1fffffff85effc3ffffdbff3ffffc6fffc7ffffb3ff1fff,0x6fff02f7ff84bfff7fe001b95e23c2f35d2f02b82e4ba5e1d73fffffff60ffff,0xff817bffc2bc4fffc3ff66ffdffe3ff13fff10f13fff0ffd2f7feffc05e97ffe,0x5d2f6dfff7]=true):=⟨rfl⟩
def jl:=T0 fh fi dt ns
set_option maxRecDepth 4000 in
def bB:P0 (Kc 13 4096 jl [0xec7ffb1bffc429fffade3ffccdffe2027ffecc6378179ffecc3bd8cef09e0b78,0xf6ffdff9ff805d8ee3ba5fff801705caf0bcaf0cfffc47ffeffc4bfff7fe01ff,0xffeffd2f7feb78ffd9bff15c09efff3ff1dcfff02b8b7ffeffdffe7feffcffff,0x2f0ae61781785e15c0b8e799e679c791e05e17ffe37ff8ffdffe3ff93c678067,0x2e0bb15cc170c]=true):=⟨rfl⟩
lemma sc61:Ec 2048 jj jk jl=true:=by decide
lemma sc59:Ec 1024 jh ji jj=true:=by decide
def jn:=T0 dn nS fZ dw
def jo:=T0 dq nz fj nA
set_option maxRecDepth 4000 in
def bC:P0 (Kc 15 2048 jo [0xecc0c4fffd8678ef0cf0efffd990f18cf21e7feccc3786f0deffd999999985bc,0x17d5e479fffffff8de3ffffd4f3ff43c8796f63c1fffffff91e7fedffb11e7f,0x1bd8ffc2f05e23c2b8570ae05cffdffe3b3c678a7c1eb786c4f60d89e637778c,0xffffecffd0f013d4f629ec53d887ffe278c78dd9e307fe3786f323c1bc378de3,0xfe17980572bfff0bc2bc2b82b8173ff33fff43c1dfff9de1dfff96f3ffffd8f1,0xfbff7fe7fe15c2fffdff92fffdff80fffff2bcffcd7ffcfffff67feccfffff67,0xffc25edffe1ffffefff0fffffffdffe3ff037ffb3198cdffe13cc7ffbff3ffdf,0xb82ed2f25edffe1ffffedff9ffffefff1ff80d7ffc8f31e02e7ffb]=true):=⟨rfl⟩
def jp:=T0 fj nz nt nA
def bD:P0 (Kc 13 2048 jp [0xdffb05e0bcc0b8170171aecc0b98f66605c0b81785e60bc5788f005c1705c570,0x5c1705c5715c8fffc3c5c00bb6de2e016eccc]=true):=⟨rfl⟩
lemma sc64:Ec 1024 jn jo jp=true:=by decide
lemma sc58:Ec 512 jg jh jn=true:=by decide
lemma sc56:Ec 256 je jf jg=true:=by decide
def jq:=T0 nO dk du fk
def bE:P0 (Kc 16 256 jq [0x3782a27a10a37a244cf1ae4cf42ee5b0de448267b61de448299e17b19de22448,0x13c06785e278cef32de2144f13db08553cef6278411513c80bf2f1decdc2f1bc,0xe3bc44850bc2f1de3bc48933caf633c20bc2f02e2bc4f02e0b83bc4f383d817b,0x957a2e6ba057e3d5701783c3b87745ccb8325d27b10f31e046f0bc8f19de4589,0xaee17700b8ae278eb85e0b86f06b91e2b917133f2f1bc207705c4f0cf6e7b0a7,0x1de679ae7b8ee7b877]=true):=⟨rfl⟩
lemma sc55:Ec 128 jd je jq=true:=by decide
lemma aT:Ec 64 kC kD jd=true:=by decide
lemma aS:Ec 32 kA kB kC=true:=by decide
def jr:=T0 nN gL gE fW
def js:=T0 d8 dh de nh
def bF:P0 (Kc 12 64 js [0x602f605c27b601785ec40bc4f302e1dc0b82f1dd2784f050bcaf302789e17b04,0x15e2786e0b857067915d8af8ae60bb8f1b9e]=true):=⟨rfl⟩
def jt:=T0 nh dh de df
def ju:zY:=⟨di,dj,⟨0,0,64,64,K0⟩,fl⟩
def jv:=T0 nO nP fn dy
def jw:=T0 nQ ny dz fo
def bG:P0 (Kc 12 512 jw [0x5e613cab84bb05c1782f2ae189ed3c47b11e23d861bc98de55d1784f19e43c4,0x61799af09e55cc57]=true):=⟨rfl⟩
def jx:=T0 nQ fo dz e4
def jy:=T0 gP dA nT fp
def bH:P0 (Kc 11 1024 jy [0x15dde627b0ccf309e05d91e0c2]=true):=⟨rfl⟩
def jz:=T0 fp dA nT dB
def jA:=T0 fq e5 dC fr
def bI:P0 (Kc 17 2048 jA [0xc191e13c67a8f1bc4f20f73db5e0ef033c4f3def7887a1e1dec43c33ca798f24,0x3d0f13c13c1af6c43c5702e31e2789e87867b002f2bc2f6c3613cdaf1b09e43c,0xe15c5702e335cef0bc6f01be4f15e87b9e017bdea3cc1799f479ef013c6f8bc3,0x3bcaf2bcc4f02795e1bc4799e33c02f613c4782f60bc87833ca798f266b86e02,0x5db15e3bc]=true):=⟨rfl⟩
def jB:=T0 fq fr dC e6
set_option maxRecDepth 4000 in
def bJ:P0 (Kc 17 2048 jB [0x9e278661e2789e362780bc4f1bd860ae5785e17b037b605ed833c4f6c3006f08,0x13c33d863c2f797b01791e6c278678ded8602114cf33cef33cef8bc13c05e178,0xcf33d0f1b33c603613c47b04f19e43c90adb6278c36c4f13c30c2f33c278c67b,0x3bc19e8799e3033d0f6bd0f0db13cc04f43e0f31e09ec4f186578af1ae05c43c,0x789e17b084373d3788f15e33cc7934dd80b8af2bc6b817185e7bcf7b0cf33c4f,0x15ccb8a6b88ad9e236f13c47902e6782f15c67823c4f11e48533ccf0bd8422a6,0x19eab90f]=true):=⟨rfl⟩
lemma sc76:Ec 1024 jz jA jB=true:=by decide
lemma sc74:Ec 512 jx jy jz=true:=by decide
lemma sc72:Ec 256 jv jw jx=true:=by decide
def jC:zY:=⟨fn,nP,⟨0,0,128,128,K0⟩,dy⟩
def jD:=T0 dz ny fs e4
def jE:=T0 nT fZ nu dA
def bK:P0 (Kc 8 1024 jE [0x5c1705cc5712e613c6f0]=true):=⟨rfl⟩
def jF:=T0 nT dA nu dB
def jG:=T0 dC e5 ft fu
def bL:P0 (Kc 10 2048 jG [0x16a78279de278d4f0a78de0ae0b82e3601705f6f09de3bc8170bd878]=true):=⟨rfl⟩
def jH:=T0 fu e5 ft e6
def jI:zY:=⟨fv,dD,⟨0,512,1536,2048,nE⟩,dE⟩
def bM:P0 (Kc 10 4096 jI [0xb82e4b9b05c305c2f602f1bdb0617b1b31bc04f53d8c4f1bc09e2799e20]=true):=⟨rfl⟩
def jJ:=T0 fv dD dE nv
set_option maxRecDepth 4000 in
def bN:P0 (Kc 14 4096 jJ [0x7bc2784f0bcc47987b11e11789e23ccc4f09e23cf7b0de23d17b11e6013d4f20,0x1791e8bc2785e6c378097abeaf73780be4f49e4784f09e01795ec0bd86f185e,0xde915bd85bd96f07705c87c9e41f6798f60805db15c02e0b89e67805c2f33ccf,0x7a1e04f627b0c03bb02e05c878ae35c0b88f7bc2f60cf33d88791ed7b087b00a,0xc53d6f13c31bc379ef615c6c478d70af2bc6b85702e59f6784f63bcef02799f1,0xcb784f613c1b0de4bc6f08fc3cbbd0f05e2790f18de43c3782dea7a02a796f53,0x19de379857b605e3789e185ee78360b9aed85e00172bc6fbbc05ecc5785ec05e,0x2e0bb35d85f37800b82fb789e0170bc6f20fcbd0f00bc8f5de43ca7802ed82e,0x2af57e6f415cef0177bccf033db713c0ddb71bc1deeb89e3bc4]=true):=⟨rfl⟩
lemma sc84:Ec 2048 jH jI jJ=true:=by decide
lemma sc82:Ec 1024 jF jG jH=true:=by decide
lemma sc80:Ec 512 jD jE jF=true:=by decide
def jK:zY:=⟨dz,fs,⟨0,0,256,256,K0⟩,e4⟩
def jL:=T0 nT nu fw fx
def bO:P0 (Kc 8 1024 jL [0xb82e0b81bb602f0dccf13c01715c1760fbb302e0b83789e23cc678]=true):=⟨rfl⟩
def jM:=T0 nT fx fw dB
def jN:=T0 dC fy fz e6
set_option maxRecDepth 4000 in
def bP:P0 (Kc 16 2048 jN [0xc05e37b1b3187b11e478478a798f2419e67c9e0baae0ef0679de6b85e0b82784,0xbce7d5e191ecbc1795e6d818f2678cf16f63b91705705c47c1f7780172bcef13,0x9bb13d89e6021585ed784f04f627857b5e33c4de27b0f02f37813c202e5788fa,0xb90f437dee43c2dde840bc8f19e53cb78ae3beef12789e43c90a9f1789e62799,0x19ea]=true):=⟨rfl⟩
def jO:zY:=⟨fz,fy,⟨0,0,1024,1024,K0⟩,e6⟩
def jP:zY:=⟨⟨128,128,1664,2176,-2159655367⟩,dE,fA,fB⟩
def bQ:P0 (Kc 10 4096 jP [0x84f057615ed882f6c41de2799e333c67b00bb13c0b8db189e01b82ec1786c678,0x33c8f13c687]=true):=⟨rfl⟩
def jQ:=T0 fB dE fA nv
def jR:zY:=⟨fC,⟨0,512,2560,5120,oR⟩,fE,nw⟩
def bR:P0 (Kc 13 8192 jR [0xf08f23d83bc1f733dd715e2b8ee0b802e5785ec4f00bc4f63c3dbc33ccf1de0,0xccf19e3bc402e4b81705c2f04b85eab847b55c4f005e6f23c4f647801799e1bd,0x91e53c14f93c1705e278779de3bc02ec0b9d706e15c5702eabc37b1ded7d9e02,0xee2786f100b82e0bb60c4f02f7b847a1e40175dc0b99ec05d9ae02e6784f6167,0x570bd1701713c8f027c1e8dc8]=true):=⟨rfl⟩
def jS:zY:=⟨fC,fE,⟨0,0,4096,4096,K0⟩,nw⟩
def bS:P0 (Kc 15 8192 jS [0xd67aef02f13c6790f19e0c170ae615c5709e02e17d5f1fe17c0bd5f2be05c278,0x5c13c21b705c0bb01705c1b8ab8ee83c4f0171bc47989e23c25c4f11e13c46e,0x24133f8f0bc13c42f0bc278afabe82782e3dc2db0867b02e6278de09e089e27b,0x5d27a41b775d1702f1b8c2f19e057b19ea786781705cdbb601705d809e2790f,0x13e0f35ec21d70dc1701705c1760378ee05c37b1e13c2beaf8df02e0b89e189e,0xb82e3780bc2e6dc3dc9723d0ccf1de19e678ef2035c8f1bc87899ed8d789e11,0xbf8af9ae27837b1e209ed9f8d713c1dd5f1be33c171ee0d79dd17422ba162f10,0x5713c5707757c]=true):=⟨rfl⟩
lemma sc93:Ec 4096 jQ jR jS=true:=by decide
lemma sc91:Ec 2048 jO jP jQ=true:=by decide
lemma sc89:Ec 1024 jM jN jO=true:=by decide
lemma sc87:Ec 512 jK jL jM=true:=by decide
lemma sc79:Ec 256 jC jD jK=true:=by decide
lemma sc71:Ec 128 ju jv jC=true:=by decide
def jT:=T0 di dj fl fe
def jU:=T0 nO nP dy du
def jV:=T0 nQ fF e4 dv
def bT:P0 (Kc 15 512 jV [0xe3bc87bff53ca798f0a79de2dec7ade10f240bd90f6478cbd8f30cf29e63c924,0x202f33cef10f63c43c6790f02f33ca798f233c900b85ec8f1ffe5effcef1ff99,0x9e39e8798f04fb3d83790771bc7ba445d0f45d111791e33c87957a1e13c6790f,0x8f321e47833cfffff1bc0bccf49e7791e08798f0cf53c2f33c5bc8903713c4b9,0xed99ff89e13fff13c0d8773ffdff837bffcffc12e178de3ffc4f3ff33c87843c,0xb82]=true):=⟨rfl⟩
def jW:=T0 fF ny e4 dv
def oT:zY:=⟨⟨64,192,192,576,-2150599797⟩,fZ,fG,dw⟩
def oU:=T0 fH nt oL fI
def nZ:P0 (Kc 9 2048 oU [0xb85e8bd84f0ae2782785e23c1ae278cf66786c27805d82e0bcc4f0]=true):=⟨rfl⟩
def oV:=T0 fH fI oL nA
def oW:zY:=⟨⟨256,768,768,2304,-2150599797⟩,fJ,oM,fK⟩
def m0:P0 (Kc 10 4096 oW [0x1b13d86c4f6017b5e13c6279af15e578c4f641e13c15c1705e17819e]=true):=⟨rfl⟩
def oX:=T0 fK fJ oM ns
set_option maxRecDepth 4000 in
def m3:P0 (Kc 14 4096 oX [0x43fff7ffffb01bd4f29e7ff8d4f3353c610f0bc379de05ecf79ffb45e63d9980,0xfff95e3bcef2d718fabcaf21fff86dffe2170c781709eb784fffc679ffffe878,0xf18f66027a9e7ffb0dffe31b53cc31ecc7b319af13cc7b7fec2781b13c13c7f,0x3c7fe17bffffc4f07ff9bff0bcd7827ffec1bcc013fffffd8fff61b53c631ece,0x3c4fffc6f06fffcb7829e87ffe63c6fff18dffe63067ffe778b7ffe5bcfffff6,0xd991bbffffd8ab87fe9781715c15d8570170cf33fff1bc19e77ffe3786fff183,0xfe57bff00bb2bfff002e17bffc0fffff4bcffe772bd2f1de9787fe778ef2de63,0xff02bcefffc7fe77ffe21fff9ffffe579ff80bdffe7ff857ffeffc060b82eabf,0x2efff0570bfff1ffb6578c2f0bf]=true):=⟨rfl⟩
lemma mh:Ec 2048 oV oW oX=true:=by decide
lemma mg:Ec 1024 oT oU oV=true:=by decide
def oY:=T0 fG fZ dB dw
def oZ:=T0 oL nt e5 nA
set_option maxRecDepth 4000 in
def m4:P0 (Kc 15 2048 oZ [0x1702efffff43fff6b3c1b41e278c4f35e16f1bd8f19de618ae707a0f1de77b00,0x21e1786db2bc0c7a1ecdff85e0bc087b3321ecc43d9887b3321e2788f10f0bc0,0x4bc7ff9ffe05eccf13c3ff03ff0bd95f5780bcaf19e13ccf7fe0c7b37fe578af,0xccfffc7fe9792f7fe06c170bd2fffc005c1713d85e578d2f1b4bc05e5792f25e,0x2e0b81702e0b95e57b2bc2b]=true):=⟨rfl⟩
def n0:=T0 oL e5 e6 nA
def n1:=T0 oM dD nv fL
def n2:=T0 fM oN fN oO
def n3:=T0 fP oP fQ oQ
def m5:P0 (Kc 14 16384 n3 [0xf1de2de37985785e2bcc4f09e83c3bd86f1de22f0bc579b1de5ded819f77a1e0,0x8f05e27b01ae178d72bc2f603bc8f330aeabc4f325e1788f005cd6f6609eb78c,0xc18d6f66313d827b5e7786c4f186ecf04f3bc6f017cde13c31ecc7a1ec43c7bc,0x863d982f05e17982f36613c0b789e1b53d8a7b14f6313c1792f0bc578a789e33,0x53da9e6a79a9e60cf3bccf1bc1bd4f1de0d982f11eccc33c8f1bc6c27]=true):=⟨rfl⟩
def n4:=T0 oQ oP fQ fR
set_option maxRecDepth 4000 in
def m6:P0 (Kc 14 16384 n4 [0xe3dd2f4bc30bc2f0af33ccf60e78dfa7813e0f23c6f8f04f13c1de77a1e21e00,0xf02f73783785e13c05ee6f1178de6bc37bde61785e0b78de13c002e0b9aea7a5,0x3d804bdb76bcaf6bc2bc2f604f6c43c2f6bc19e4785e17813c25f8b9a5e32be8,0x697826f623c27a8f93d0789e19f178de1bc06f23c2789e3de4799ef23cd84f05,0x13c4f23c4f02781bc2f51e13c2fa3c3c3c77b1bc0de3786f605e17805eda5e1b,0x19e6784f33ca7b02785e4786789e1789e04f13c2f04f067b613c33cef0bc13c,0x8791e17b0c7805da5e30bc2f4bc36d2f012e97a5e57861788f36767833d4f31e,0xfb8de6784bb3bc23d0f09ec6f0]=true):=⟨rfl⟩
lemma mo:Ec 8192 n2 n3 n4=true:=by decide
def n5:=T0 fN oN nw oO
set_option maxRecDepth 4000 in
def m7:P0 (Kc 14 8192 n5 [0xc6f6c15e87b1e0caf2bc4f600de7791e1de7786f3bc378677b0ef53c778b7b00,0x1e11e1795e01736e0b82e97831bd8d7b605e383d89e1ef13d89e02bcaf1bd80b,0x1e13e0f13c7679823caf02e13e8fd3c13ccf43c33d8a7b000bd6e0b82e05e479,0xb82e0bb6c13bcae2785e27802e0b85ed81cbb707967b0170bc2f013d91e3]=true):=⟨rfl⟩
lemma mn:Ec 4096 n1 n2 n5=true:=by decide
def n6:=T0 oM dD fL ns
def n7:=T0 fM oN oO fS
def n8:=T0 fP oP oQ fT
set_option maxRecDepth 4000 in
def m8:P0 (Kc 16 16384 n8 [0xaf0bc05723d95e17810f66623d82f05e601714f63ccf31e4798f0a79df6796f0,0xee7999b05e1bc1fffffff85effdff9ff9ffffe17bff7fe7ffffb7feffc06f2bc,0x87fe778ef13c0bc2f05ecd9843dcf06b85edcf28f1bc1ff8de13dcf39e36c605,0x2bc1785e2bc67796f3ffdff81ff99e63c4f23c87b0627b13c4f1861789e27827,0x127ffe93dff8ef683c37ffe6057ffeffdffbff1dfffbff7fe037ade3786b995e,0xfeffdff9cf63cc7ffbff7fe199e4789e3077ffec33fff1de7fe179ffffee7ffe,0x3ffffdef3ff005fffb3ff6ffc2bfff15e5bfff1ffffe77bff1fffff279ff897f,0xc7fe017ffffffffffffe179ff8ffc7fffffffffffe17bff1ff8fffffffc8f3ff,0x7ffffffffffffffb3ff1ff8ffffffffffffdbff1ff8ffffffffff6ff]=true):=⟨rfl⟩
def n9:=T0 oQ oP fR fT
set_option maxRecDepth 4000 in
def m9:P0 (Kc 16 16384 n9 [0xcaf06795ea785e0c4f05f178c2f0bc2bccf13c0cf53c8789e6879de087b1de00,0xbcffcfffff2bdff89bfff7fe61782f05e73fff033cef1bcef0b7801735db2bc6,0x9782bcf723caf02b8caf2bc0bc2f9bc2bd4f0bc1bffc4bcfff7fe6fff0fffff2,0xfffffffffffecffc7fe31ec7a1e2bf6f0ffffffffffffdbff1ff85bc11e17a1e,0xbc1b98177fffffffffffefff1ff8ffc2bd2f32bc4bdfffffffffefff1ff8ffc7,0xbdf3785ed78bbf0f0bc6786789e17b9e0cf03ffffffffffffffd80c785e663c2,0x2bc0bc2f617830bd95e185ecaf037bce790f60bcdaf02791ee7985e18f002e77,0xd85e3ffffd2f3ff1ffffec7a1e1785e023defffc23fff3617bffc07fea7805db,0x7ffff95e979a5e3ff28f9b]=true):=⟨rfl⟩
lemma mr:Ec 8192 n7 n8 n9=true:=by decide
def na:zY:=⟨fS,oN,oO,⟨0,1024,1024,6144,K7⟩⟩
set_option maxRecDepth 4000 in
def md:P0 (Kc 13 8192 na [0xe0bb6fff01785e178dd1e097ffe97897a5e279ffbff02ba5e979de7785e3ff00,0x579ef6578fffff4bcffc05e1782f0bc617bffc3ff2bd95e3ffffcaf3ff000b82,0xdc1705c1702e1ae0b8af0bcaf2ae05f]=true):=⟨by decide⟩
lemma mq:Ec 4096 n6 n7 na=true:=by decide
lemma mm:Ec 2048 n0 n1 n6=true:=by decide
lemma mj:Ec 1024 oY oZ n0=true:=by decide
lemma sc99:Ec 512 jW oT oY=true:=by decide
lemma sc97:Ec 256 jU jV jW=true:=by decide
def nb:=T0 nO du dy fk
def me:P0 (Kc 16 256 nb [0xb78dec0b989e13c0cf6278b7908ded86f12267b13c5bc8882ab33c7785ec2108,0x2fcbc6782f83c4f051bd120a6799ed842257b1de3bc41785e05c5785e05c170,0x4f0842a6785e178cf084a89e844cf455cd729ae213bd0b93bd0513db10851bc9,0x7b0c7805c771bc6dc170bc2783dc4f23c8b8e5e278ef10289e1791e19ec899ec,0xae33c15c171bc3bdb5ec2de0efc7aee0ae0bc1e22e2b997157a2e7ba087b25d1,0xcf35c5735c35d570f72]=true):=⟨rfl⟩
lemma sc96:Ec 128 jT jU nb=true:=by decide
lemma sc70:Ec 64 jt ju jT=true:=by decide
lemma sc68:Ec 32 jr js jt=true:=by decide
lemma aQ:Ec 16 kz kA jr=true:=by decide
lemma aM:Ec 8 ks kt kz=true:=by decide
lemma aK:Ec 4 kq kr ks=true:=by decide
lemma aJ:Ec 2 ko kp kq=true:=by decide
lemma sc0:Ec 1 tc0 tc1 ko=true:=by decide
lemma gc:∀p:Fin 4->E,zj p->xm 0 1 2 0 p<=-10647120/10^7:=ni 0 1 2 0 tc0 (by decide) (Sc sc0 (Sc sc1 (Lc cc2.1) (Sc sc3 (Lc cc4.1) (Sc sc5 (Lc cc6.1) (Sc sc7 (Lc cc8.1) (Sc sc9 (Lc b7.1) (Lc b9.1)))))) (Sc aJ (Lc ba.1) (Sc aK (Lc bb.1) (Sc aM (Sc aO (Lc bc.1) (Sc aP (Lc bd.1) (Lc be.1))) (Sc aQ (Sc aS (Lc bf.1) (Sc aT (Sc aU (Sc aV (Lc bg.1) (Sc aW (Lc bh.1) (Sc aX (Lc bk.1) (Lc bl.1)))) (Sc aY (Sc aZ (Lc bm.1) (Sc sc37 (Lc bn.1) (Sc sc39 (Lc bo.1) (Sc sc41 (Lc bp.1) (Lc bq.1))))) (Sc sc44 (Lc br.1) (Sc sc46 (Lc bs.1) (Sc sc48 (Lc bt.1) (Sc sc50 (Lc bu.1) (Sc sc52 (Lc bv.1) (Lc bw.1)))))))) (Sc sc55 (Sc sc56 (Lc bx.1) (Sc sc58 (Sc sc59 (Lc bz.1) (Sc sc61 (Lc bA.1) (Lc bB.1))) (Sc sc64 (Lc bC.1) (Lc bD.1)))) (Lc bE.1)))) (Sc sc68 (Lc bF.1) (Sc sc70 (Sc sc71 (Sc sc72 (Lc bG.1) (Sc sc74 (Lc bH.1) (Sc sc76 (Lc bI.1) (Lc bJ.1)))) (Sc sc79 (Sc sc80 (Lc bK.1) (Sc sc82 (Lc bL.1) (Sc sc84 (Lc bM.1) (Lc bN.1)))) (Sc sc87 (Lc bO.1) (Sc sc89 (Lc bP.1) (Sc sc91 (Lc bQ.1) (Sc sc93 (Lc bR.1) (Lc bS.1))))))) (Sc sc96 (Sc sc97 (Lc bT.1) (Sc sc99 (Sc mg (Lc nZ.1) (Sc mh (Lc m0.1) (Lc m3.1))) (Sc mj (Lc m4.1) (Sc mm (Sc mn (Sc mo (Lc m5.1) (Lc m6.1)) (Lc m7.1)) (Sc mq (Sc mr (Lc m8.1) (Lc m9.1)) (Lc md.1)))))) (Lc me.1)))))))))
theorem o5:∀(d e:ℕ)(f:Fin d×Fin e->Fin 3)(g:Fin d×Fin e×Fin 3->E),1<=d->1<=e->d+e<=4->zj g->(∀u v x,g (u,v,x)=if x=f (u,v) then za g (u,v) else 0)->xH z3 z4 zh zf g<=-10647120/10^7:=q4 ge0 ge1 ge2 ge3 ge4 ge5 ga gb gc
theorem main_disproved:¬(type_of% @OMA.S_itp_broadcast_channel.main):=N7.qx o5
end Ne
end
theorem OMA.disproof:¬(type_of% @OMA.S_itp_broadcast_channel.main):=Ne.main_disproved
