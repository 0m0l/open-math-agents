-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_389682
open Filter Matrix BigOperators
namespace OMA.Mo389682
open OMA.S_mo_389682
open Finset Real intervalIntegral ProbabilityTheory
lemma zh0 {m n:ℕ}(M:Matrix (Fin m) (Fin n) ℝ):(M*Mᴴ).IsHermitian:=Matrix.isHermitian_mul_conjTranspose_self M
def z3 {m n:ℕ} (p:ℝ) (a:Sample m n):ℝ:=
 ∏ i:Fin m,∏ j:Fin n,(if a i j then p else 1 - p)
def z4 {m n:ℕ} (p:ℝ) (f:Sample m n->ℝ):ℝ:=
 ∑ a:Sample m n,z3 p a*f a
def z5 {m n:ℕ} (p:ℝ) (a:Sample m n):Matrix (Fin m) (Fin n) ℝ:=
 fun i j=>(if a i j then (1:ℝ) else 0) - p
def z6 (p:ℝ) (k:ℕ):ℝ:=
 p*(1 - p)^k+(1 - p)*(-p)^k
lemma z7 {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) (a:Sample m n) :
  0<=z3 p a:=by
 refine prod_nonneg fun i _=>prod_nonneg fun j _=>?_;split_ifs <;> linarith
lemma z8 {m n:ℕ} (p:ℝ) (P:Sample m n->Prop) [DecidablePred P] :
  eventProb p P=∑ a:Sample m n,if P a then z3 p a else 0:=by
 classical
 unfold eventProb z3;refine sum_congr rfl fun a _=>?_
 by_cases h:P a <;> simp[h]
lemma z9 {m n:ℕ} (p:ℝ) (g:Fin m->Fin n->Bool->ℝ) :
  z4 p (fun a=>∏ i:Fin m,∏ j:Fin n,g i j (a i j))=∏ i:Fin m,∏ j:Fin n,(p*g i j true+(1 - p)*g i j false):=by
 let e:Sample m n ≃ (Fin m × Fin n->Bool):=(Equiv.curry (Fin m) (Fin n) Bool).symm
 have h1:z4 p (fun a=>∏ i:Fin m,∏ j:Fin n,g i j (a i j))=∑ f:Fin m × Fin n->Bool,∏ x:Fin m × Fin n,(if f x then p else 1 - p)*g x.1 x.2 (f x):=by
  unfold z4 z3;refine Fintype.sum_equiv e _ _ fun a=>?_;rw[<-prod_mul_distrib]
  have a4:(∏ i:Fin m,(∏ j:Fin n,if a i j then p else 1 - p)*∏ j:Fin n,g i j (a i j))=∏ i:Fin m,∏ j:Fin n,(if a i j then p else 1 - p)*g i j (a i j):=by
   refine prod_congr rfl fun i _=>?_;rw[<-prod_mul_distrib]
  rw[a4]
  rw[<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>
   (if a x.1 x.2 then p else 1 - p)*g x.1 x.2 (a x.1 x.2))]
  rfl
 rw[h1]
 have h2:(∏ x:Fin m × Fin n,∑ b:Bool,(if b then p else 1 - p)*g x.1 x.2 b)=∑ f:Fin m × Fin n->Bool,∏ x:Fin m × Fin n,(if f x then p else 1 - p)*g x.1 x.2 (f x):=
  Fintype.prod_sum (fun (x:Fin m × Fin n) (b:Bool)=>(if b then p else 1 - p)*g x.1 x.2 b)
 rw[<-h2,Fintype.prod_prod_type];refine prod_congr rfl fun i _=>prod_congr rfl fun j _=>?_;rw[Fintype.sum_bool];simp
lemma za {m n:ℕ} (p:ℝ):∑ a:Sample m n,z3 p a=1:=by
 have h:=z9 (m:=m) (n:=n) p (fun _ _ _=>(1:ℝ));simp only[z4,prod_const_one,mul_one,add_sub_cancel] at h;exact h
lemma zb {m n:ℕ} (p c:ℝ):z4 (m:=m) (n:=n) p (fun _=>c)=c:=by
 unfold z4;rw[<-sum_mul,za,one_mul]
lemma zc {m n:ℕ} (p:ℝ) (f g:Sample m n->ℝ) :
  z4 p (fun a=>f a+g a)=z4 p f+z4 p g:=by
 unfold z4;simp_rw[mul_add,sum_add_distrib]
lemma zd {m n:ℕ} (p:ℝ) (f g:Sample m n->ℝ) :
  z4 p (fun a=>f a - g a)=z4 p f - z4 p g:=by
 unfold z4;simp_rw[mul_sub,sum_sub_distrib]
lemma ze {m n:ℕ} (p c:ℝ) (f:Sample m n->ℝ) :
  z4 p (fun a=>c*f a)=c*z4 p f:=by
 unfold z4;rw[mul_sum]
 refine sum_congr rfl fun a _=>by ring
lemma zf {m n:ℕ} {ι:Type*} (s:Finset ι) (p:ℝ) (f:ι->Sample m n->ℝ) :
  z4 p (fun a=>∑ i∈s,f i a)=∑ i∈s,z4 p (f i):=by
 unfold z4;simp_rw[mul_sum];exact sum_comm
lemma zg {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  {f:Sample m n->ℝ} (hf:∀ a,0<=f a):0<=z4 p f:=
 sum_nonneg fun a _=>mul_nonneg (z7 hp0 hp1 a) (hf a)
lemma zh {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  {f g:Sample m n->ℝ} (hfg:∀ a,f a<=g a):z4 p f<=z4 p g:=
 sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hfg a) (z7 hp0 hp1 a)
lemma zi {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (P:Sample m n->Prop):0<=eventProb p P:=by
 classical
 rw[z8];refine sum_nonneg fun a _=>?_;split_ifs
 ·exact z7 hp0 hp1 a
 ·exact le_rfl
lemma zj {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  {P Q:Sample m n->Prop} (h:∀ a,P a->Q a) :
  eventProb p P<=eventProb p Q:=by
 classical
 rw[z8,z8];refine sum_le_sum fun a _=>?_
 by_cases hP:P a
 ·simp[hP,h a hP]
 ·by_cases hQ:Q a
  ·simp[hP,hQ,z7 hp0 hp1 a]
  ·simp[hP,hQ]
lemma zk {m n:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (P Q:Sample m n->Prop) :
  eventProb p (fun a=>P a\/Q a)<=eventProb p P+eventProb p Q:=by
 classical
 rw[z8,z8,z8,<-sum_add_distrib]
 refine sum_le_sum fun a _=>?_;have hw:=z7 hp0 hp1 a
 by_cases hP:P a <;> by_cases hQ:Q a <;> simp[hP,hQ]
 linarith
lemma zl {m n:ℕ} {ι:Type*} (s:Finset ι) {p:ℝ}
  (hp0:0<=p) (hp1:p<=1) (P:ι->Sample m n->Prop) :
  eventProb p (fun a=>∃ i∈s,P i a)<=∑ i∈s,eventProb p (P i):=by
 classical
 induction s using Finset.induction with
 | empty=>
  rw[sum_empty,z8];simp
 | insert x s hxs ih=>
  rw[sum_insert hxs]
  have h1:eventProb p (fun a=>∃ i∈insert x s,P i a)<=eventProb p (fun a=>P x a\/∃ i∈s,P i a):=by
   refine zj hp0 hp1 fun a ⟨i,hi,hPi⟩=>?_;rcases Finset.mem_insert.mp hi with rfl | his
   ·exact Or.inl hPi
   ·exact Or.inr ⟨i,his,hPi⟩
  have h2:=zk hp0 hp1 (P x) (fun a=>∃ i∈s,P i a);linarith
lemma zm {m n:ℕ} {p c:ℝ} (hp0:0<=p) (hp1:p<=1)
  {f:Sample m n->ℝ} (hf:∀ a,0<=f a) :
  c*eventProb p (fun a=>c<=f a)<=z4 p f:=by
 classical
 rw[z8,mul_sum,z4];refine sum_le_sum fun a _=>?_;have hw:=z7 hp0 hp1 a;split_ifs with h
 ·nlinarith
 ·rw[mul_zero]
  exact mul_nonneg hw (hf a)
lemma zn {m n:ℕ} {p c:ℝ} (hp0:0<=p) (hp1:p<=1) (hc:0< c)
  {f:Sample m n->ℝ} (hf:∀ a,0<=f a) :
  c*eventProb p (fun a=>c< f a)<=z4 p f:=by
 have a4:eventProb p (fun a=>c< f a)<=eventProb p (fun a=>c<=f a):=
  zj hp0 hp1 fun _ h=>le_of_lt h
 exact (mul_le_mul_of_nonneg_left a4 hc.le).trans (zm hp0 hp1 hf)
lemma zo {m n:ℕ} {p ε:ℝ} (hp0:0<=p) (hp1:p<=1) (hε:0< ε)
  (f:Sample m n->ℝ) (μ:ℝ) :
  ε^2*eventProb p (fun a=>ε< |f a - μ|)<=z4 p (fun a=>(f a - μ)^2):=by
 have h1:eventProb p (fun a=>ε< |f a - μ|)<=eventProb p (fun a=>ε^2< (f a - μ)^2):=by
  refine zj hp0 hp1 fun a ha=>?_
  have:ε^2< |f a - μ| ^2:=by nlinarith [abs_nonneg (f a - μ)]
  rwa[sq_abs] at this
 exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)).trans
  (zn hp0 hp1 (sq_pos_of_pos hε) fun a=>sq_nonneg _)
lemma zp (p:ℝ):z6 p 0=1:=by
 simp[z6]
lemma zq (p:ℝ):z6 p 1=0:=by
 simp[z6];ring
lemma zr (p:ℝ):z6 p 2=p*(1 - p):=by
 simp[z6];ring
lemma zs {p:ℝ} (hp0:0<=p) (hp1:p<=1) {k:ℕ} (hk:2<=k) :
  |z6 p k| <=p*(1 - p):=by
 unfold z6
 have h1:|(1 - p)^k| <=(1 - p)^2:=by
  rw[abs_pow,abs_of_nonneg (by linarith)];exact pow_le_pow_of_le_one (by linarith) (by linarith) hk
 have h2:|(-p)^k| <=p^2:=by
  rw[abs_pow,abs_neg,abs_of_nonneg hp0];exact pow_le_pow_of_le_one hp0 hp1 hk
 calc |p*(1 - p)^k+(1 - p)*(-p)^k|
     <=|p*(1 - p)^k| +|(1 - p)*(-p)^k|:=abs_add_le _ _
   _ =p*|(1 - p)^k| +(1 - p)*|(-p)^k|:=by
       rw[abs_mul,abs_mul,abs_of_nonneg hp0,abs_of_nonneg (show 0<=1 - p by linarith)]
   _ <=p*(1 - p)^2+(1 - p)*p^2:=by nlinarith
   _ =p*(1 - p):=by ring
lemma zt {m n:ℕ} (p:ℝ) (e:Fin m->Fin n->ℕ) :
  z4 p (fun a=>∏ i:Fin m,∏ j:Fin n,z5 p a i j^e i j)=∏ i:Fin m,∏ j:Fin n,z6 p (e i j):=by
 have h:=z9 p (fun i j b=>((if b then (1:ℝ) else 0) - p)^e i j)
 rw[show (fun a:Sample m n=>∏ i:Fin m,∏ j:Fin n,z5 p a i j^e i j)=(fun a:Sample m n=>∏ i:Fin m,∏ j:Fin n,((if a i j then (1:ℝ) else 0) - p)^e i j) from rfl,h]
 refine prod_congr rfl fun i _=>prod_congr rfl fun j _=>?_;simp[z6]
def zu {m n L:ℕ} (f:Fin L->Fin m × Fin n) (i:Fin m) (j:Fin n):ℕ:=
 (univ.filter fun t:Fin L=>f t=(i,j)).card
lemma zv {m n L:ℕ} (p:ℝ) (a:Sample m n)
  (f:Fin L->Fin m × Fin n) :
  (∏ t:Fin L,z5 p a (f t).1 (f t).2)=∏ i:Fin m,∏ j:Fin n,z5 p a i j^zu f i j:=by
 rw[<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>
  z5 p a x.1 x.2^zu f x.1 x.2)]
 have a4:(∏ t:Fin L,z5 p a (f t).1 (f t).2)=∏ x∈(univ:Finset (Fin m × Fin n)),∏ t∈univ.filter (fun t:Fin L=>f t=x),z5 p a (f t).1 (f t).2:=by
  rw[prod_fiberwise_of_maps_to (fun _ _=>mem_univ _)]
 rw[a4];refine prod_congr rfl fun x _=>?_
 have a5:(∏ t∈univ.filter (fun t:Fin L=>f t=x),z5 p a (f t).1 (f t).2)=∏ _t∈univ.filter (fun t:Fin L=>f t=x),z5 p a x.1 x.2:=by
  refine prod_congr rfl fun t ht=>?_;have a6:f t=x:=(mem_filter.mp ht).2;rw[a6]
 rw[a5,prod_const,zu]
lemma zw {m n L:ℕ} (p:ℝ) (f:Fin L->Fin m × Fin n) :
  z4 p (fun a=>∏ t:Fin L,z5 p a (f t).1 (f t).2)=∏ i:Fin m,∏ j:Fin n,z6 p (zu f i j):=by
 simp_rw[zv];exact zt p (zu f)
lemma zx {m n L:ℕ} (p:ℝ) (f:Fin L->Fin m × Fin n)
  (h1:∃ i j,zu f i j=1) :
  z4 p (fun a=>∏ t:Fin L,z5 p a (f t).1 (f t).2)=0:=by
 rw[zw];rcases h1 with ⟨i0,j0,hij⟩;refine prod_eq_zero (mem_univ i0) ?_;refine prod_eq_zero (mem_univ j0) ?_;rw[hij,zq]
lemma zy {m n L:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (f:Fin L->Fin m × Fin n) (hno1:∀ i j,zu f i j≠1) :
  |z4 p (fun a=>∏ t:Fin L,z5 p a (f t).1 (f t).2)| <=(p*(1 - p))^(univ.image f).card:=by
 rw[zw,<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>z6 p (zu f x.1 x.2)),Finset.abs_prod]
 let S:Finset (Fin m × Fin n):=univ.image f
 have a4:(∏ x:Fin m × Fin n,|z6 p (zu f x.1 x.2)|)=∏ x∈S,|z6 p (zu f x.1 x.2)|:=by
  symm
  refine prod_subset (Finset.subset_univ S) fun x _ hx=>?_
  have h0:zu f x.1 x.2=0:=by
   unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t _ hft;exact hx (mem_image.mpr ⟨t,mem_univ t,hft⟩)
  rw[h0,zp,abs_one]
 rw[a4]
 have a5:(∏ x∈S,|z6 p (zu f x.1 x.2)|)<=∏ _x∈S,(p*(1 - p)):=by
  refine prod_le_prod (fun _ _=>abs_nonneg _) fun x hx=>?_
  have a6:0< zu f x.1 x.2:=by
   rcases mem_image.mp hx with ⟨t,_,hft⟩;exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ t,hft⟩⟩
  have a7:2<=zu f x.1 x.2:=by
   have a8:=hno1 x.1 x.2;omega
  exact zs hp0 hp1 a7
 simpa[prod_const] using a5
lemma zz {m n:ℕ} (p:ℝ) (g:Fin m × Fin n->Bool->ℝ) :
  z4 p (fun a=>∏ x:Fin m × Fin n,g x (a x.1 x.2))=∏ x:Fin m × Fin n,(p*g x true+(1 - p)*g x false):=by
 have h:=z9 p (fun i j b=>g (i,j) b)
 have hl:(fun a:Sample m n=>∏ x:Fin m × Fin n,g x (a x.1 x.2))=(fun a:Sample m n=>∏ i:Fin m,∏ j:Fin n,g (i,j) (a i j)):=by
  funext a;exact Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>g x (a x.1 x.2))
 rw[hl,h,<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>
  p*g x true+(1 - p)*g x false)]
lemma zA {m n:ℕ} (p:ℝ) (S:Finset (Fin m × Fin n))
  (h:Bool->ℝ) (hmean:p*h true+(1 - p)*h false=0) :
  z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^2)=(S.card:ℝ)*(p*h true^2+(1 - p)*h false^2):=by
 have a4:∀ a:Sample m n,(∑ x∈S,h (a x.1 x.2))^2=∑ x∈S,∑ y∈S,h (a x.1 x.2)*h (a y.1 y.2):=fun a=>by
  rw[sq,sum_mul];refine sum_congr rfl fun x _=>mul_sum ..
 simp_rw[a4,zf]
 have a5:∀ x∈S,∀ y∈S,z4 p (fun a=>h (a x.1 x.2)*h (a y.1 y.2))=if x=y then p*h true^2+(1 - p)*h false^2 else 0:=by
  intro x _ y _
  by_cases hxy:x=y
  ·subst hxy
   rw[if_pos rfl]
   let g:Fin m × Fin n->Bool->ℝ:=
    fun z b=>if z=x then h b^2 else 1
   have hf:(fun a:Sample m n=>h (a x.1 x.2)*h (a x.1 x.2))=fun a=>∏ z:Fin m × Fin n,g z (a z.1 z.2):=by
    funext a;rw[prod_eq_single x]
    ·simp[g,sq]
    ·intro z _ hzx;simp[g,hzx]
    ·intro hx;exact (hx (mem_univ x)).elim
   rw[hf,zz,prod_eq_single x]
   ·simp[g]
   ·intro z _ hzx;simp[g,hzx]
   ·intro hx;exact (hx (mem_univ x)).elim
  ·rw[if_neg hxy]
   let g:Fin m × Fin n->Bool->ℝ:=
    fun z b=>if z=x then h b else if z=y then h b else 1
   have hf:(fun a:Sample m n=>h (a x.1 x.2)*h (a y.1 y.2))=fun a=>∏ z:Fin m × Fin n,g z (a z.1 z.2):=by
    funext a;have a6:({x,y}:Finset (Fin m × Fin n))⊆univ:=Finset.subset_univ _;rw[<-prod_subset a6]
    ·rw[prod_pair hxy]
     simp[g,Ne.symm hxy]
    ·intro z _ hz
     simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hz;simp[g,hz.1,hz.2]
   rw[hf,zz];refine prod_eq_zero (mem_univ x) ?_;simp[g,hmean]
 calc ∑ x∈S,∑ y∈S,z4 p (fun a=>h (a x.1 x.2)*h (a y.1 y.2))
     =∑ x∈S,∑ y∈S,if x=y then p*h true^2+(1 - p)*h false^2 else 0:=by
         refine sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>a5 x hx y hy
   _ =∑ _x∈S,(p*h true^2+(1 - p)*h false^2):=by
         refine sum_congr rfl fun x hx=>by simp[hx]
   _ =(S.card:ℝ)*(p*h true^2+(1 - p)*h false^2):=by
         rw[sum_const,nsmul_eq_mul]
lemma zB {α:Type*} (q:Fin 4->α)
  (hall:∀ i:Fin 4,∃ j:Fin 4,q j=q i/\j≠i) :
  (q 0=q 1/\q 2=q 3)\/(q 0=q 2/\q 1=q 3)\/(q 0=q 3/\q 1=q 2):=by
 by_cases h01:q 0=q 1
 ·by_cases h23:q 2=q 3
  ·exact Or.inl ⟨h01,h23⟩
  ·rcases hall 2 with ⟨j,hj,hj2⟩
   rcases hall 3 with ⟨k,hk,hk3⟩
   have a4:j=0\/j=1:=by fin_cases j <;> simp_all
   have a5:k=0\/k=1:=by fin_cases k <;> simp_all
   have a6:q 2=q 0:=by rcases a4 with rfl | rfl <;> [exact hj.symm;exact hj.symm.trans h01.symm]
   have a7:q 3=q 0:=by rcases a5 with rfl | rfl <;> [exact hk.symm;exact hk.symm.trans h01.symm]
   exact (h23 (a6.trans a7.symm)).elim
 ·by_cases h02:q 0=q 2
  ·by_cases h13:q 1=q 3
   ·exact Or.inr (Or.inl ⟨h02,h13⟩)
   ·rcases hall 1 with ⟨j,hj,hj1⟩
    rcases hall 3 with ⟨k,hk,hk3⟩
    have a8:j=0\/j=2:=by fin_cases j <;> simp_all
    have a9:k=0\/k=2:=by fin_cases k <;> simp_all
    have b4:q 1=q 0:=by rcases a8 with rfl | rfl <;> [exact hj.symm;exact hj.symm.trans h02.symm]
    exact (h01 b4.symm).elim
  ·rcases hall 0 with ⟨j,hj,hj0⟩
   have b5:q 0=q 3:=by
    have:j=3:=by fin_cases j <;> simp_all
    subst this;exact hj.symm
   by_cases h12:q 1=q 2
   ·exact Or.inr (Or.inr ⟨b5,h12⟩)
   ·rcases hall 1 with ⟨k,hk,hk1⟩
    have b6:k=0\/k=3:=by fin_cases k <;> simp_all
    have b4:q 1=q 0:=by rcases b6 with rfl | rfl <;> [exact hk.symm;exact hk.symm.trans b5.symm]
    exact (h01 b4.symm).elim
lemma zC {m n:ℕ} {p B:ℝ} (hp0:0<=p) (hp1:p<=1)
  (S:Finset (Fin m × Fin n)) (h:Bool->ℝ)
  (hmean:p*h true+(1 - p)*h false=0)
  (hbdd:∀ b,|h b| <=B) :
  z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^4)<=3*(S.card:ℝ)^2*B^4:=by
 have a4:∀ a:Sample m n,(∑ x∈S,h (a x.1 x.2))^4=∑ q:Fin 4->Fin m × Fin n,if ∀ r,q r∈S then ∏ r:Fin 4,h (a (q r).1 (q r).2) else 0:=by
  intro a
  have h4:(∑ x∈S,h (a x.1 x.2))^4=∑ q∈Fintype.piFinset (fun _:Fin 4=>S),∏ r:Fin 4,h (a (q r).1 (q r).2):=by
   have a5:=sum_pow' (s:=S) (n:=4) (f:=fun x:Fin m × Fin n=>h (a x.1 x.2));simpa using a5
  rw[h4]
  symm
  calc (∑ q:Fin 4->Fin m × Fin n,
          if ∀ r,q r∈S then ∏ r:Fin 4,h (a (q r).1 (q r).2) else 0)
      =∑ q:Fin 4->Fin m × Fin n,if q∈Fintype.piFinset (fun _:Fin 4=>S)
          then ∏ r:Fin 4,h (a (q r).1 (q r).2) else 0:=by
        refine sum_congr rfl fun q _=>?_;simp[Fintype.mem_piFinset]
    _ =∑ q∈Fintype.piFinset (fun _:Fin 4=>S),∏ r:Fin 4,h (a (q r).1 (q r).2):=by
        rw[sum_ite_mem,Finset.univ_inter]
 simp_rw[a4,zf]
 have hq:∀ q:Fin 4->Fin m × Fin n,z4 p (fun a=>if ∀ r,q r∈S then ∏ r:Fin 4,h (a (q r).1 (q r).2) else 0)<=if (∀ r,q r∈S)/\((q 0=q 1/\q 2=q 3)\/(q 0=q 2/\q 1=q 3)\/(q 0=q 3/\q 1=q 2))
    then B^4 else 0:=by
  intro q
  by_cases hmem:∀ r,q r∈S
  ·simp only[if_pos hmem]
   by_cases hpair:(q 0=q 1/\q 2=q 3)\/(q 0=q 2/\q 1=q 3)\/(q 0=q 3/\q 1=q 2)
   ·rw[if_pos ⟨hmem,hpair⟩]
    calc z4 p (fun a=>∏ r:Fin 4,h (a (q r).1 (q r).2))
        <=z4 p (fun a=>|∏ r:Fin 4,h (a (q r).1 (q r).2)|):=
          zh hp0 hp1 fun a=>le_abs_self _
      _ <=z4 p (fun _=>B^4):=by
          refine zh hp0 hp1 fun a=>?_;rw[Finset.abs_prod]
          calc (∏ r:Fin 4,|h (a (q r).1 (q r).2)|)
              <=∏ _r:Fin 4,B:=prod_le_prod (fun _ _=>abs_nonneg _)
                (fun r _=>hbdd _)
            _ =B^4:=by simp
      _ =B^4:=zb p (B^4)
   ·rw[if_neg (by tauto)]
    have a6:∃ r0:Fin 4,∀ r:Fin 4,q r=q r0->r=r0:=by
     by_contra hall
     push Not at hall;exact hpair (zB q hall)
    rcases a6 with ⟨r0,hr0⟩
    have a7:z4 p (fun a=>∏ r:Fin 4,h (a (q r).1 (q r).2))=0:=by
     let a8:Fin m × Fin n->ℕ:=fun z=>(univ.filter fun r:Fin 4=>q r=z).card
     have a9:∀ a:Sample m n,(∏ r:Fin 4,h (a (q r).1 (q r).2))=∏ z:Fin m × Fin n,h (a z.1 z.2)^a8 z:=by
      intro a
      have b4:(∏ r:Fin 4,h (a (q r).1 (q r).2))=∏ z∈(univ:Finset (Fin m × Fin n)),∏ r∈univ.filter (fun r:Fin 4=>q r=z),h (a (q r).1 (q r).2):=by
       rw[prod_fiberwise_of_maps_to (g:=q) (fun _ _=>mem_univ _)]
      rw[b4];refine prod_congr rfl fun z _=>?_
      have hc:(∏ r∈univ.filter (fun r:Fin 4=>q r=z),h (a (q r).1 (q r).2))=∏ _r∈univ.filter (fun r:Fin 4=>q r=z),h (a z.1 z.2):=by
       refine prod_congr rfl fun r hr=>by rw[(mem_filter.mp hr).2]
      rw[hc,prod_const]
     simp_rw[a9];rw[zz p (fun z b=>h b^a8 z)];refine prod_eq_zero (mem_univ (q r0)) ?_
     have b5:a8 (q r0)=1:=by
      have:(univ.filter fun r:Fin 4=>q r=q r0)={r0}:=by
       ext r;simp only[mem_filter,mem_univ,true_and,Finset.mem_singleton];exact ⟨hr0 r,fun h=>h ▸ rfl⟩
      simp[a8,this]
     simpa[b5] using hmean
    rw[a7]
  ·simp only[if_neg hmem]
   rw[zb,if_neg (fun hx=>hmem hx.1)]
 calc ∑ q:Fin 4->Fin m × Fin n,
       z4 p (fun a=>if ∀ r,q r∈S then ∏ r:Fin 4,h (a (q r).1 (q r).2) else 0)
     <=∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\((q 0=q 1/\q 2=q 3)\/(q 0=q 2/\q 1=q 3)\/(q 0=q 3/\q 1=q 2))
         then B^4 else 0:=sum_le_sum fun q _=>hq q
   _ <=(∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\(q 0=q 1/\q 2=q 3) then B^4 else 0)+
       (∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\(q 0=q 2/\q 1=q 3) then B^4 else 0)+
       (∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\(q 0=q 3/\q 1=q 2) then B^4 else 0):=by
         rw[<-sum_add_distrib,<-sum_add_distrib];refine sum_le_sum fun q _=>?_
         have b6:0<=B^4:=by positivity
         have b7:∀ (P:Prop) [Decidable P],0<=(if P then B^4 else 0):=fun P _=>by
           split_ifs <;> linarith
         by_cases h0:∀ r,q r∈S
         · by_cases h1:q 0=q 1/\q 2=q 3
           · rw[if_pos ⟨h0,Or.inl h1⟩,if_pos ⟨h0,h1⟩];linarith [b7 ((∀ r,q r∈S)/\(q 0=q 2/\q 1=q 3)),b7 ((∀ r,q r∈S)/\(q 0=q 3/\q 1=q 2))]
           · by_cases h2:q 0=q 2/\q 1=q 3
             · rw[if_pos ⟨h0,Or.inr (Or.inl h2)⟩,if_neg (fun hx=>h1 hx.2),if_pos ⟨h0,h2⟩];linarith [b7 ((∀ r,q r∈S)/\(q 0=q 3/\q 1=q 2))]
             · by_cases h3:q 0=q 3/\q 1=q 2
               · rw[if_pos ⟨h0,Or.inr (Or.inr h3)⟩,if_neg (fun hx=>h1 hx.2),if_neg (fun hx=>h2 hx.2),if_pos ⟨h0,h3⟩];linarith
               · rw[if_neg (by tauto)];linarith [b7 ((∀ r,q r∈S)/\(q 0=q 1/\q 2=q 3)),b7 ((∀ r,q r∈S)/\(q 0=q 2/\q 1=q 3)),b7 ((∀ r,q r∈S)/\(q 0=q 3/\q 1=q 2))]
         · simp[h0]
   _ =3*(S.card:ℝ)^2*B^4:=by
         have b8:∀ (a b c d:Fin 4),({a,b,c,d}:Finset (Fin 4))=univ->a≠b->a≠c->a≠d->b≠c->b≠d->c≠d->(∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\(q a=q b/\q c=q d) then B^4 else 0)=(S.card:ℝ)^2*B^4:=by
           intro a b c d huniv hab hac had hbc hbd hcd
           let F:=univ.filter fun q:Fin 4->Fin m × Fin n=>
             (∀ r,q r∈S)/\(q a=q b/\q c=q d)
           have b9:(∑ q:Fin 4->Fin m × Fin n,if (∀ r,q r∈S)/\(q a=q b/\q c=q d) then B^4 else 0)=(F.card:ℝ)*B^4:=by
             rw[<-sum_filter,sum_const,nsmul_eq_mul]
           rw[b9]
           have c4:F.card=S.card*S.card:=by
             rw[<-card_product];refine card_bij (fun q _=>(q a,q c)) ?_ ?_ ?_
             · intro q hq
               have c5:=(mem_filter.mp hq).2.1;exact mem_product.mpr ⟨c5 a,c5 c⟩
             · intro q1 hq1 q2 hq2 heq
               have h1:=(mem_filter.mp hq1).2.2;have h2:=(mem_filter.mp hq2).2.2;have c6:q1 a=q2 a:=congrArg Prod.fst heq;have c7:q1 c=q2 c:=congrArg Prod.snd heq;funext r
               have hr:r∈({a,b,c,d}:Finset (Fin 4)):=by
                 rw[huniv];exact mem_univ r
               simp only[Finset.mem_insert,Finset.mem_singleton] at hr;rcases hr with rfl | rfl | rfl | rfl
               · exact c6
               · rw[<-h1.1,<-h2.1,c6]
               · exact c7
               · rw[<-h1.2,<-h2.2,c7]
             · intro xy hxy
               rcases mem_product.mp hxy with ⟨hx,hy⟩;refine ⟨fun r=>if r=a\/r=b then xy.1 else xy.2,?_,?_⟩
               · refine mem_filter.mpr ⟨mem_univ _,⟨fun r=>?_,?_,?_⟩⟩
                 · dsimp only
                   split_ifs <;> assumption
                 · simp[hab]
                 · simp[Ne.symm hac,Ne.symm hbc,Ne.symm had,Ne.symm hbd]
               · simp[Ne.symm hac,Ne.symm hbc]
           rw[c4]
           push_cast
           ring
         rw[b8 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),b8 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),b8 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
         ring
lemma zD {m n:ℕ} {p δ:ℝ} (hp0:0<=p) (hp1:p<=1) (hδ:0< δ)
  (hn:0< n) :
  eventProb p (fun a:Sample m n=>
   ∃ i:Fin m,δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)<=
   3*(m:ℝ)/(δ^4*(n:ℝ)^2):=by
 have h1:=zl (univ:Finset (Fin m)) hp0 hp1
  (fun i a=>δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)
 have a4:∀ i:Fin m,eventProb p (fun a:Sample m n=>
    δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)<=
    3/(δ^4*(n:ℝ)^2):=by
  intro i
  let S:Finset (Fin m × Fin n):=univ.image (fun j:Fin n=>(i,j))
  let h:Bool->ℝ:=fun b=>((if b then (1:ℝ) else 0) - p)^2 - p*(1 - p)
  have a5:∀ a:Sample m n,(∑ j:Fin n,(z5 p a i j^2 - p*(1 - p)))=∑ x∈S,h (a x.1 x.2):=by
   intro a;rw[sum_image (fun j1 _ j2 _ heq=>congrArg Prod.snd heq)];rfl
  have a6:p*h true+(1 - p)*h false=0:=by simp[h];ring
  have a7:∀ b,|h b| <=1:=by
   intro b
   cases b <;> simp[h] <;> rw[abs_le] <;> constructor <;> nlinarith
  have a8:S.card=n:=by
   rw[card_image_of_injective _ (fun _ _ heq=>congrArg Prod.snd heq)];simp
  have h4:=zC hp0 hp1 S h a6 a7;rw[a8] at h4
  have a9:0< δ*(n:ℝ):=by positivity
  have b4:(δ*(n:ℝ))^4*eventProb p (fun a:Sample m n=>
    δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)<=
    z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^4):=by
   have b5:eventProb p (fun a:Sample m n=>
     δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)<=
     eventProb p (fun a:Sample m n=>
      (δ*(n:ℝ))^4< (∑ x∈S,h (a x.1 x.2))^4):=by
    refine zj hp0 hp1 fun a ha=>?_;rw[<-a5 a]
    have b6:(δ*(n:ℝ))^4< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))| ^4:=
     pow_lt_pow_left₀ ha a9.le (by norm_num)
    have b7:|∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))| ^4=(∑ j:Fin n,(z5 p a i j^2 - p*(1 - p)))^4:=by
     have:(4:ℕ)=2*2:=rfl
     rw[this,pow_mul,sq_abs,<-pow_mul]
    rwa[b7] at b6
   exact (mul_le_mul_of_nonneg_left b5 (by positivity)).trans
    (zn hp0 hp1 (by positivity) fun a=>by positivity)
  have b8:(δ*(n:ℝ))^4*eventProb p (fun a:Sample m n=>
    δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)<=
    3*(n:ℝ)^2:=by
   simpa using b4.trans h4
  have b9:0< δ^4*(n:ℝ)^2:=by positivity
  rw[le_div_iff₀ b9]
  have c4:(0:ℝ)< (n:ℝ)^2:=by positivity
  nlinarith
 calc eventProb p (fun a:Sample m n=>
       ∃ i:Fin m,δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|)
     =eventProb p (fun a:Sample m n=>
         ∃ i∈(univ:Finset (Fin m)),δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|):=by
         simp
   _ <=∑ i:Fin m,eventProb p (fun a:Sample m n=>
         δ*(n:ℝ)< |∑ j:Fin n,(z5 p a i j^2 - p*(1 - p))|):=h1
   _ <=∑ _i:Fin m,(3/(δ^4*(n:ℝ)^2)):=sum_le_sum fun i _=>a4 i
   _ =3*(m:ℝ)/(δ^4*(n:ℝ)^2):=by
         simp[sum_const,nsmul_eq_mul];ring
lemma zE {m n:ℕ} {p δ:ℝ} (hp0:0<=p) (hp1:p<=1) (hδ:0< δ)
  (hm:0< m) :
  eventProb p (fun a:Sample m n=>
   ∃ j:Fin n,δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)<=
   3*(n:ℝ)/(δ^4*(m:ℝ)^2):=by
 have h1:=zl (univ:Finset (Fin n)) hp0 hp1
  (fun j a=>δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)
 have a4:∀ j:Fin n,eventProb p (fun a:Sample m n=>
    δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)<=
    3/(δ^4*(m:ℝ)^2):=by
  intro j
  let S:Finset (Fin m × Fin n):=univ.image (fun i:Fin m=>(i,j))
  let h:Bool->ℝ:=fun b=>((if b then (1:ℝ) else 0) - p)^2 - p*(1 - p)
  have a5:∀ a:Sample m n,(∑ i:Fin m,(z5 p a i j^2 - p*(1 - p)))=∑ x∈S,h (a x.1 x.2):=by
   intro a;rw[sum_image (fun i1 _ i2 _ heq=>congrArg Prod.fst heq)];rfl
  have a6:p*h true+(1 - p)*h false=0:=by simp[h];ring
  have a7:∀ b,|h b| <=1:=by
   intro b
   cases b <;> simp[h] <;> rw[abs_le] <;> constructor <;> nlinarith
  have a8:S.card=m:=by
   rw[card_image_of_injective _ (fun _ _ heq=>congrArg Prod.fst heq)];simp
  have h4:=zC hp0 hp1 S h a6 a7;rw[a8] at h4
  have a9:0< δ*(m:ℝ):=by positivity
  have b4:(δ*(m:ℝ))^4*eventProb p (fun a:Sample m n=>
    δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)<=
    z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^4):=by
   have b5:eventProb p (fun a:Sample m n=>
     δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)<=
     eventProb p (fun a:Sample m n=>
      (δ*(m:ℝ))^4< (∑ x∈S,h (a x.1 x.2))^4):=by
    refine zj hp0 hp1 fun a ha=>?_;rw[<-a5 a]
    have b6:(δ*(m:ℝ))^4< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))| ^4:=
     pow_lt_pow_left₀ ha a9.le (by norm_num)
    have b7:|∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))| ^4=(∑ i:Fin m,(z5 p a i j^2 - p*(1 - p)))^4:=by
     have:(4:ℕ)=2*2:=rfl
     rw[this,pow_mul,sq_abs,<-pow_mul]
    rwa[b7] at b6
   exact (mul_le_mul_of_nonneg_left b5 (by positivity)).trans
    (zn hp0 hp1 (by positivity) fun a=>by positivity)
  have b8:(δ*(m:ℝ))^4*eventProb p (fun a:Sample m n=>
    δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)<=
    3*(m:ℝ)^2:=by
   simpa using b4.trans h4
  have b9:0< δ^4*(m:ℝ)^2:=by positivity
  rw[le_div_iff₀ b9]
  have c4:(0:ℝ)< (m:ℝ)^2:=by positivity
  nlinarith
 calc eventProb p (fun a:Sample m n=>
       ∃ j:Fin n,δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|)
     =eventProb p (fun a:Sample m n=>
         ∃ j∈(univ:Finset (Fin n)),δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|):=by
         simp
   _ <=∑ j:Fin n,eventProb p (fun a:Sample m n=>
         δ*(m:ℝ)< |∑ i:Fin m,(z5 p a i j^2 - p*(1 - p))|):=h1
   _ <=∑ _j:Fin n,(3/(δ^4*(m:ℝ)^2)):=sum_le_sum fun j _=>a4 j
   _ =3*(n:ℝ)/(δ^4*(m:ℝ)^2):=by
         simp[sum_const,nsmul_eq_mul];ring
noncomputable def eig {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (i:Fin m):ℝ:=
 hM.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
noncomputable def zF {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian) :
  OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)):=
 ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace).reindex
  (finCongr (Fintype.card_fin m))
noncomputable def zG {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (i:Fin m):Fin m->ℝ:=
 ⇑(zF hM i)
lemma zH {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian) :
  Antitone (eig hM):=by
 intro i j hij;exact hM.eigenvalues₀_antitone hij
lemma zI {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (i j:Fin m) :
  dotProduct (zG hM i) (zG hM j)=if i=j then 1 else 0:=by
 have h:=orthonormal_iff_ite.mp (zF hM).orthonormal i j;rw[EuclideanSpace.inner_eq_star_dotProduct] at h;simpa[zG,star_trivial,dotProduct_comm] using h
lemma zJ {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian) (i:Fin m) :
  M*ᵥ zG hM i=eig hM i • zG hM i:=by
 have h:=(Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis
  finrank_euclideanSpace (Fin.cast (Fintype.card_fin m).symm i)
 have a4:=congrArg WithLp.ofLp h;rw[Matrix.toLpLin_apply,WithLp.ofLp_smul] at a4
 simpa only[zG,zF,OrthonormalBasis.reindex_apply,eig,Matrix.IsHermitian.eigenvalues₀,finCongr_symm,finCongr_apply,RCLike.real_smul_eq_coe_smul,RCLike.ofReal_real_eq_id,id_eq] using a4
lemma zK {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (u:Fin m->ℝ) :
  u=∑ i:Fin m,dotProduct (zG hM i) u • zG hM i:=by
 have h:=(zF hM).sum_repr' (WithLp.toLp 2 u);funext k
 have hk:u k=(∑ i:Fin m,inner ℝ (zF hM i) (WithLp.toLp 2 u) • zF hM i).ofLp k:=
  congrArg (fun v:EuclideanSpace ℝ (Fin m)=>v.ofLp k) h.symm
 have a4:(∑ i:Fin m,inner ℝ (zF hM i) (WithLp.toLp 2 u) • zF hM i).ofLp k=∑ i:Fin m,inner ℝ (zF hM i) (WithLp.toLp 2 u)*(zF hM i).ofLp k:=by
  simp
 rw[a4] at hk;rw[Finset.sum_apply];simp only[Pi.smul_apply,smul_eq_mul];rw[hk];refine sum_congr rfl fun i _=>?_;rw[EuclideanSpace.inner_eq_star_dotProduct];simp[zG,star_trivial,dotProduct_comm]
lemma zL {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (u:Fin m->ℝ) :
  dotProduct u u=∑ i:Fin m,(dotProduct (zG hM i) u)^2:=by
 conv_lhs=>rw[zK hM u]
 rw[sum_dotProduct];refine sum_congr rfl fun i _=>?_;rw[smul_dotProduct,dotProduct_sum]
 have h1:(∑ j:Fin m,dotProduct (zG hM i) (dotProduct (zG hM j) u • zG hM j))=dotProduct (zG hM i) u:=by
  simp_rw[dotProduct_smul,smul_eq_mul,zI,mul_ite,mul_one,mul_zero];simp
 rw[h1,smul_eq_mul,sq]
lemma zM {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (q:ℕ) (i:Fin m) :
  (M^q)*ᵥ zG hM i=(eig hM i)^q • zG hM i:=by
 induction q with
 | zero=>simp
 | succ q ih=>
  rw[pow_succ',<-mulVec_mulVec,ih,mulVec_smul,zJ,smul_smul,pow_succ',mul_comm]
lemma zN {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (q:ℕ) (u:Fin m->ℝ) :
  dotProduct u ((M^q)*ᵥ u)=∑ i:Fin m,(eig hM i)^q*(dotProduct (zG hM i) u)^2:=by
 conv_lhs=>rw[zK hM u]
 rw[mulVec_sum];simp_rw[mulVec_smul,zM,smul_smul];rw[sum_dotProduct];refine sum_congr rfl fun i _=>?_;rw[smul_dotProduct,dotProduct_sum];simp_rw[dotProduct_smul,smul_eq_mul,zI,mul_ite,mul_one,mul_zero];simp[sq,mul_comm,mul_left_comm]
lemma zO {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (u:Fin m->ℝ) :
  dotProduct u (M*ᵥ u)=∑ i:Fin m,eig hM i*(dotProduct (zG hM i) u)^2:=by
 simpa using zN hM 1 u
lemma zP {m:ℕ} {M:Matrix (Fin m) (Fin m) ℝ} (hM:M.IsHermitian)
  (q:ℕ) :
  (M^q).trace=∑ i:Fin m,(eig hM i)^q:=by
 have h1:(M^q).trace=∑ k:Fin m,dotProduct (Pi.single k 1) ((M^q)*ᵥ Pi.single k 1):=by
  refine sum_congr rfl fun k _=>?_;simp[Matrix.diag]
 rw[h1];simp_rw[zN hM q];rw[sum_comm];refine sum_congr rfl fun i _=>?_;rw[<-mul_sum]
 have a4:(∑ k:Fin m,(dotProduct (zG hM i) (Pi.single k 1))^2)=1:=by
  have h2:=zI hM i i;rw[if_pos rfl] at h2
  have h3:∀ k:Fin m,dotProduct (zG hM i) (Pi.single k 1)=zG hM i k:=fun k=>by
   simp[dotProduct_single]
  simp_rw[h3,sq];exact h2
 rw[a4,mul_one]
lemma zQ {m:ℕ} (hm:0< m) {M:Matrix (Fin m) (Fin m) ℝ}
  (hM:M.IsHermitian) (u:Fin m->ℝ) :
  dotProduct u (M*ᵥ u)<=eig hM ⟨0,hm⟩*dotProduct u u:=by
 rw[zO hM u,zL hM u,mul_sum];refine sum_le_sum fun i _=>?_;have a4:(⟨0,hm⟩:Fin m)<=i:=Nat.zero_le i.val;exact mul_le_mul_of_nonneg_right (zH hM a4) (sq_nonneg _)
lemma zR {m:ℕ} (hm:0< m) {M:Matrix (Fin m) (Fin m) ℝ}
  (hM:M.IsHermitian) (u:Fin m->ℝ) :
  eig hM ⟨m - 1,Nat.sub_lt hm one_pos⟩*dotProduct u u<=dotProduct u (M*ᵥ u):=by
 rw[zO hM u,zL hM u,mul_sum];refine sum_le_sum fun i _=>?_;have a4:i<=⟨m - 1,Nat.sub_lt hm one_pos⟩:=Nat.le_sub_one_of_lt i.isLt;exact mul_le_mul_of_nonneg_right (zH hM a4) (sq_nonneg _)
lemma zS {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ) (u:Fin m->ℝ) :
  dotProduct u ((B*Bᴴ)*ᵥ u)=dotProduct (Bᵀ*ᵥ u) (Bᵀ*ᵥ u):=by
 rw[<-Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
 have h1:Bᴴ=Bᵀ:=by ext i j;simp[Matrix.conjTranspose]
 rw[h1,<-Matrix.mulVec_transpose]
lemma zT {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ) (i:Fin m) :
  0<=eig (zh0 B) i:=by
 have hM:=zh0 B
 have hq:dotProduct (zG hM i) ((B*Bᴴ)*ᵥ zG hM i)=eig hM i:=by
  rw[zJ,dotProduct_smul,zI,if_pos rfl,smul_eq_mul,mul_one]
 rw[<-hq,zS];exact sum_nonneg fun j _=>mul_self_nonneg _
lemma zU {m n:ℕ} (hm:0< m) (hmn:n< m)
  (B:Matrix (Fin m) (Fin n) ℝ) :
  eig (zh0 B) ⟨m - 1,Nat.sub_lt hm one_pos⟩=0:=by
 have hM:=zh0 B
 have a4:0<=eig hM ⟨m - 1,Nat.sub_lt hm one_pos⟩:=
  zT B _
 have a5:Module.finrank ℝ (Fin n->ℝ)< Module.finrank ℝ (Fin m->ℝ):=by
  simpa[Module.finrank_pi] using hmn
 have a6:LinearMap.ker (Matrix.mulVecLin Bᵀ)≠⊥:=by
  intro hbot
  have a7:Function.Injective (Matrix.mulVecLin Bᵀ):=
   LinearMap.ker_eq_bot.mp hbot
  have a8:=LinearMap.finrank_le_finrank_of_injective a7;omega
 obtain ⟨u,hu_mem,hu_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot a6;have a9:Bᵀ*ᵥ u=0:=hu_mem
 have b4:0< dotProduct u u:=by
  have ⟨k,hk⟩:∃ k,u k≠0:=Function.ne_iff.mp hu_ne
  exact sum_pos' (fun i _=>mul_self_nonneg (u i))
   ⟨k,mem_univ k,mul_self_pos.mpr hk⟩
 have hq:dotProduct u ((B*Bᴴ)*ᵥ u)=0:=by
  rw[zS,a9,dotProduct_zero]
 have a8:=zR hm hM u;rw[hq] at a8
 have b5:eig hM ⟨m - 1,Nat.sub_lt hm one_pos⟩<=0:=by nlinarith
 linarith
lemma zV {m:ℕ} (D:Matrix (Fin m) (Fin m) ℝ) (u:Fin m->ℝ) :
  |dotProduct u (D*ᵥ u)| <=sqrt (∑ i:Fin m,∑ j:Fin m,D i j^2)*dotProduct u u:=by
 have a4:(∑ i:Fin m,∑ j:Fin m,|u i| *|D i j| *|u j|)<=sqrt (∑ i:Fin m,∑ j:Fin m,D i j^2)*dotProduct u u:=by
  have a5:(∑ i:Fin m,∑ j:Fin m,|u i| *|D i j| *|u j|)=∑ x:Fin m × Fin m,|D x.1 x.2| *(|u x.1| *|u x.2|):=by
   rw[Fintype.sum_prod_type]
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  rw[a5]
  have a6:=sum_mul_le_sqrt_mul_sqrt (univ:Finset (Fin m × Fin m))
   (fun x=>|D x.1 x.2|) (fun x=>|u x.1| *|u x.2|)
  have h1:(∑ x:Fin m × Fin m,|D x.1 x.2| ^2)=∑ i:Fin m,∑ j:Fin m,D i j^2:=by
   rw[Fintype.sum_prod_type];simp_rw[sq_abs]
  have h2:(∑ x:Fin m × Fin m,(|u x.1| *|u x.2|)^2)=(dotProduct u u)^2:=by
   rw[Fintype.sum_prod_type];simp_rw[mul_pow,sq_abs,<-mul_sum,<-sum_mul,sq];simp[dotProduct]
  have a7:0<=dotProduct u u:=sum_nonneg fun i _=>mul_self_nonneg (u i);rw[h1,h2,sqrt_sq a7] at a6;exact a6
 calc |dotProduct u (D*ᵥ u)|
     =|∑ i:Fin m,∑ j:Fin m,u i*D i j*u j|:=by
         congr 1;simp only[dotProduct,mulVec,mul_sum,mul_assoc]
   _ <=∑ i:Fin m,|∑ j:Fin m,u i*D i j*u j|:=abs_sum_le_sum_abs _ _
   _ <=∑ i:Fin m,∑ j:Fin m,|u i*D i j*u j|:=
         sum_le_sum fun i _=>abs_sum_le_sum_abs _ _
   _ =∑ i:Fin m,∑ j:Fin m,|u i| *|D i j| *|u j|:=by
         refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by
           rw[abs_mul,abs_mul]
   _ <=sqrt (∑ i:Fin m,∑ j:Fin m,D i j^2)*dotProduct u u:=a4
lemma zW {m:ℕ} (hm:0< m) {M N:Matrix (Fin m) (Fin m) ℝ}
  (hM:M.IsHermitian) (hN:N.IsHermitian) :
  |eig hM ⟨0,hm⟩ - eig hN ⟨0,hm⟩| <=sqrt (∑ i:Fin m,∑ j:Fin m,(M i j - N i j)^2):=by
 have h1:∀ {A B:Matrix (Fin m) (Fin m) ℝ} (hA:A.IsHermitian) (hB:B.IsHermitian),eig hA ⟨0,hm⟩ - eig hB ⟨0,hm⟩<=sqrt (∑ i:Fin m,∑ j:Fin m,(A i j - B i j)^2):=by
  intro A B hA hB
  let u:=zG hA ⟨0,hm⟩
  have a4:dotProduct u u=1:=by simpa[u] using zI hA ⟨0,hm⟩ ⟨0,hm⟩
  have a5:dotProduct u (A*ᵥ u)=eig hA ⟨0,hm⟩:=by
   rw[zJ,dotProduct_smul,a4,smul_eq_mul,mul_one]
  have a6:dotProduct u (B*ᵥ u)<=eig hB ⟨0,hm⟩:=by
   have:=zQ hm hB u
   rwa[a4,mul_one] at this
  have a7:dotProduct u ((A - B)*ᵥ u)=dotProduct u (A*ᵥ u) - dotProduct u (B*ᵥ u):=by
   rw[sub_mulVec,dotProduct_sub]
  have a8:=zV (A - B) u;rw[a7,a4,mul_one] at a8
  have:=le_trans (le_abs_self _) a8
  simp only[Matrix.sub_apply] at this;linarith
 rw[abs_le];constructor
 ·have:=h1 hN hM
  have a9:(∑ i:Fin m,∑ j:Fin m,(N i j - M i j)^2)=∑ i:Fin m,∑ j:Fin m,(M i j - N i j)^2:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  rw[a9] at this;linarith
 ·exact h1 hM hN
lemma zX {m:ℕ} (hm:0< m) {M N:Matrix (Fin m) (Fin m) ℝ}
  (hM:M.IsHermitian) (hN:N.IsHermitian) :
  |eig hM ⟨m - 1,Nat.sub_lt hm one_pos⟩ - eig hN ⟨m - 1,Nat.sub_lt hm one_pos⟩| <=sqrt (∑ i:Fin m,∑ j:Fin m,(M i j - N i j)^2):=by
 have h1:∀ {A B:Matrix (Fin m) (Fin m) ℝ} (hA:A.IsHermitian) (hB:B.IsHermitian),eig hA ⟨m - 1,Nat.sub_lt hm one_pos⟩ - eig hB ⟨m - 1,Nat.sub_lt hm one_pos⟩<=sqrt (∑ i:Fin m,∑ j:Fin m,(A i j - B i j)^2):=by
  intro A B hA hB
  let u:=zG hB ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have a4:dotProduct u u=1:=by
   simpa[u] using zI hB ⟨m - 1,Nat.sub_lt hm one_pos⟩ ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have a5:dotProduct u (B*ᵥ u)=eig hB ⟨m - 1,Nat.sub_lt hm one_pos⟩:=by
   rw[zJ,dotProduct_smul,a4,smul_eq_mul,mul_one]
  have a6:eig hA ⟨m - 1,Nat.sub_lt hm one_pos⟩<=dotProduct u (A*ᵥ u):=by
   have:=zR hm hA u
   rwa[a4,mul_one] at this
  have a7:dotProduct u ((A - B)*ᵥ u)=dotProduct u (A*ᵥ u) - dotProduct u (B*ᵥ u):=by
   rw[sub_mulVec,dotProduct_sub]
  have a8:=zV (A - B) u;rw[a7,a4,mul_one] at a8
  have:=le_trans (le_abs_self _) a8
  simp only[Matrix.sub_apply] at this;linarith
 rw[abs_le];constructor
 ·have:=h1 hN hM
  have a9:(∑ i:Fin m,∑ j:Fin m,(N i j - M i j)^2)=∑ i:Fin m,∑ j:Fin m,(M i j - N i j)^2:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  rw[a9] at this;linarith
 ·exact h1 hM hN
lemma zY (a b:ℝ) :
  ∃ c d:ℝ,(c≠0\/d≠0)/\c*a+d*b=0:=by
 by_cases ha:a=0
 ·exact ⟨1,0,Or.inl one_ne_zero,by simp[ha]⟩
 ·exact ⟨-b,a,Or.inr ha,by ring⟩
lemma zZ (a1 a2 a3 b1 b2 b3:ℝ) :
  ∃ c1 c2 c3:ℝ,(c1≠0\/c2≠0\/c3≠0)/\c1*a1+c2*a2+c3*a3=0/\c1*b1+c2*b2+c3*b3=0:=by
 let x1:=a2*b3 - a3*b2
 let x2:=a3*b1 - a1*b3
 let x3:=a1*b2 - a2*b1
 by_cases h:x1≠0\/x2≠0\/x3≠0
 ·exact ⟨x1,x2,x3,h,by dsimp[x1,x2,x3];ring,by dsimp[x1,x2,x3];ring⟩
 ·push Not at h
  rcases h with ⟨h1,h2,h3⟩;have a4:a2*b3 - a3*b2=0:=h1;have a5:a3*b1 - a1*b3=0:=h2;have a6:a1*b2 - a2*b1=0:=h3
  by_cases ha1:a1≠0
  ·exact ⟨-a2,a1,0,Or.inr (Or.inl ha1),by ring,by linear_combination a6⟩
  ·push Not at ha1
   by_cases ha2:a2≠0
   ·exact ⟨0,-a3,a2,Or.inr (Or.inr ha2),by ring,by linear_combination a4⟩
   ·push Not at ha2
    by_cases ha3:a3≠0
    ·refine ⟨1,0,0,Or.inl one_ne_zero,by simp[ha1],?_⟩
     have a7:b1=0:=by
      have:a3*b1=0:=by rw[ha1,zero_mul,sub_zero] at a5;exact a5
      exact (mul_eq_zero.mp this).resolve_left ha3
     simp[a7]
    ·push Not at ha3
     rcases zY b1 b2 with ⟨c1,c2,hne,h0⟩;exact ⟨c1,c2,0,by tauto,by simp[ha1,ha2,ha3],by simpa using h0⟩
lemma q0 {m n:ℕ} (p:ℝ) (a:Sample m n) (u:Fin m->ℝ)
  (hu:∑ i:Fin m,u i=0) :
  dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u)=dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u):=by
 rw[zS,zS]
 have a4:(asReal a)ᵀ*ᵥ u=(z5 p a)ᵀ*ᵥ u:=by
  funext j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,asReal,z5]
  have a5:(∑ i:Fin m,(if a i j then (1:ℝ) else 0)*u i) - ∑ i:Fin m,((if a i j then (1:ℝ) else 0) - p)*u i=p*∑ i:Fin m,u i:=by
   rw[<-sum_sub_distrib,mul_sum]
   refine sum_congr rfl fun i _=>by ring
  rw[hu,mul_zero] at a5;exact sub_eq_zero.mp a5
 rw[a4]
lemma q3 {m n:ℕ} (hm:2<=m) (p:ℝ) (a:Sample m n) :
  eigenvalue a ⟨1,by omega⟩<=eig (zh0 (z5 p a)) ⟨0,by omega⟩:=by
 let hA:=zh0 (asReal a)
 let hX:=zh0 (z5 p a)
 let e0:=zG hA ⟨0,by omega⟩
 let e1:=zG hA ⟨1,by omega⟩
 rcases zY (∑ i,e0 i) (∑ i,e1 i) with ⟨c0,c1,hne,hsum⟩
 let u:Fin m->ℝ:=c0 • e0+c1 • e1
 have a4:∑ i:Fin m,u i=0:=by
  simp only[u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,<-mul_sum];exact hsum
 have a5:(⟨0,by omega⟩:Fin m)≠⟨1,by omega⟩:=by simp[Fin.ext_iff]
 have a6:dotProduct u u=c0^2+c1^2:=by
  simp only[u,e0,e1,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a5,if_neg a5.symm]
  ring
 have a7:0< dotProduct u u:=by
  rw[a6];rcases hne with h | h <;> positivity
 have a8:dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u)=eig hA ⟨0,by omega⟩*c0^2+eig hA ⟨1,by omega⟩*c1^2:=by
  simp only[u,e0,e1,mulVec_add,mulVec_smul,zJ,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a5,if_neg a5.symm]
  ring
 have a9:eig hA ⟨1,by omega⟩*dotProduct u u<=dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u):=by
  rw[a8,a6];have b4:=zH hA (show (⟨0,by omega⟩:Fin m)<=⟨1,by omega⟩ by simp);nlinarith [sq_nonneg c0]
 have b5:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)<=eig hX ⟨0,by omega⟩*dotProduct u u:=zQ (by omega) hX u
 rw[q0 p a u a4] at a9
 have b6:eig hA ⟨1,by omega⟩*dotProduct u u<=eig hX ⟨0,by omega⟩*dotProduct u u:=
  a9.trans b5
 exact le_of_mul_le_mul_right b6 a7
lemma q4 {m n:ℕ} (hm:3<=m) (p:ℝ) (a:Sample m n) :
  eig (zh0 (z5 p a)) ⟨2,by omega⟩<=eigenvalue a ⟨1,by omega⟩:=by
 let hA:=zh0 (asReal a)
 let hX:=zh0 (z5 p a)
 let f0:=zG hX ⟨0,by omega⟩
 let f1:=zG hX ⟨1,by omega⟩
 let f2:=zG hX ⟨2,by omega⟩
 let e0:=zG hA ⟨0,by omega⟩
 rcases zZ (∑ i,f0 i) (∑ i,f1 i) (∑ i,f2 i)
   (dotProduct e0 f0) (dotProduct e0 f1) (dotProduct e0 f2)
  with ⟨c0,c1,c2,hne,hsum,horth⟩
 let u:Fin m->ℝ:=c0 • f0+c1 • f1+c2 • f2
 have a4:∑ i:Fin m,u i=0:=by
  simp only[u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,<-mul_sum];exact hsum
 have a5:dotProduct e0 u=0:=by
  simp only[u,dotProduct_add,dotProduct_smul,smul_eq_mul];linarith
 have a6:(⟨0,by omega⟩:Fin m)≠⟨1,by omega⟩:=by simp[Fin.ext_iff]
 have a7:(⟨0,by omega⟩:Fin m)≠⟨2,by omega⟩:=by simp[Fin.ext_iff]
 have a8:(⟨1,by omega⟩:Fin m)≠⟨2,by omega⟩:=by simp[Fin.ext_iff]
 have a9:dotProduct u u=c0^2+c1^2+c2^2:=by
  simp only[u,f0,f1,f2,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a6,if_neg a6.symm,if_neg a7,if_neg a7.symm,if_neg a8,if_neg a8.symm]
  ring
 have b4:0< dotProduct u u:=by
  rw[a9];rcases hne with h | h | h <;> positivity
 have b5:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)=eig hX ⟨0,by omega⟩*c0^2+eig hX ⟨1,by omega⟩*c1^2+eig hX ⟨2,by omega⟩*c2^2:=by
  simp only[u,f0,f1,f2,mulVec_add,mulVec_smul,zJ,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a6,if_neg a6.symm,if_neg a7,if_neg a7.symm,if_neg a8,if_neg a8.symm]
  ring
 have b6:eig hX ⟨2,by omega⟩*dotProduct u u<=dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u):=by
  rw[b5,a9]
  have h0:eig hX ⟨2,by omega⟩<=eig hX ⟨0,by omega⟩:=
   zH hX (show (⟨0,by omega⟩:Fin m)<=⟨2,by omega⟩ by simp)
  have h1:eig hX ⟨2,by omega⟩<=eig hX ⟨1,by omega⟩:=
   zH hX (show (⟨1,by omega⟩:Fin m)<=⟨2,by omega⟩ by simp)
  nlinarith [sq_nonneg c0,sq_nonneg c1]
 have b7:dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u)<=eig hA ⟨1,by omega⟩*dotProduct u u:=by
  rw[zO hA u,zL hA u,mul_sum];refine sum_le_sum fun i _=>?_
  by_cases hi:i=⟨0,by omega⟩
  ·subst hi
   simp[e0,a5]
  ·have b8:(⟨1,by omega⟩:Fin m)<=i:=by
    have:i.val≠0:=fun hv=>hi (Fin.ext hv)
    exact Nat.one_le_iff_ne_zero.mpr this
   exact mul_le_mul_of_nonneg_right (zH hA b8) (sq_nonneg _)
 rw[<-q0 p a u a4] at b6;exact le_of_mul_le_mul_right (b6.trans b7) b4
lemma q5 {m n:ℕ} (hm:2<=m) (p:ℝ) (a:Sample m n) :
  smallest hm a<=eig (zh0 (z5 p a)) ⟨m - 2,by omega⟩:=by
 let hA:=zh0 (asReal a)
 let hX:=zh0 (z5 p a)
 let f1:=zG hX ⟨m - 2,by omega⟩
 let f2:=zG hX ⟨m - 1,by omega⟩
 rcases zY (∑ i,f1 i) (∑ i,f2 i) with ⟨c1,c2,hne,hsum⟩
 let u:Fin m->ℝ:=c1 • f1+c2 • f2
 have a4:∑ i:Fin m,u i=0:=by
  simp only[u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,<-mul_sum];exact hsum
 have a5:(⟨m - 2,by omega⟩:Fin m)≠⟨m - 1,by omega⟩:=by
  simp[Fin.ext_iff];omega
 have a6:dotProduct u u=c1^2+c2^2:=by
  simp only[u,f1,f2,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a5,if_neg a5.symm]
  ring
 have a7:0< dotProduct u u:=by
  rw[a6];rcases hne with h | h <;> positivity
 have a8:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)=eig hX ⟨m - 2,by omega⟩*c1^2+eig hX ⟨m - 1,by omega⟩*c2^2:=by
  simp only[u,f1,f2,mulVec_add,mulVec_smul,zJ,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,zI,↓reduceIte,if_neg a5,if_neg a5.symm]
  ring
 have a9:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)<=eig hX ⟨m - 2,by omega⟩*dotProduct u u:=by
  rw[a8,a6]
  have b4:=zH hX (show (⟨m - 2,by omega⟩:Fin m)<=⟨m - 1,by omega⟩ by
   simp[Fin.le_def];omega)
  nlinarith [sq_nonneg c2]
 have b5:=zR (by omega:0< m) hA u;rw[q0 p a u a4] at b5;exact le_of_mul_le_mul_right (b5.trans a9) a7
lemma q6 {m n:ℕ} (hn:0< n) (p:ℝ) (a:Sample m n) (u:Fin m->ℝ) :
  dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u) - (∑ j:Fin n,((z5 p a)ᵀ*ᵥ u) j)^2/(n:ℝ)<=dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u):=by
 rw[zS,zS]
 let w:Fin n->ℝ:=(z5 p a)ᵀ*ᵥ u
 let c:ℝ:=p*∑ i:Fin m,u i
 have a4:(asReal a)ᵀ*ᵥ u=fun j=>w j+c:=by
  funext j;simp only[w,c,Matrix.mulVec,dotProduct,Matrix.transpose_apply,asReal,z5];rw[mul_sum,<-sum_add_distrib]
  refine sum_congr rfl fun i _=>by ring
 rw[a4];have a5:(0:ℝ)< n:=Nat.cast_pos.mpr hn
 have a6:dotProduct (fun j:Fin n=>w j+c) (fun j:Fin n=>w j+c)=dotProduct w w - (∑ j:Fin n,w j)^2/(n:ℝ)+(n:ℝ)*(c+(∑ j:Fin n,w j)/(n:ℝ))^2:=by
  simp only[dotProduct]
  have a7:(∑ j:Fin n,(w j+c)*(w j+c))=(∑ j:Fin n,w j*w j)+2*c*(∑ j:Fin n,w j)+(n:ℝ)*c^2:=by
   have h1:∀ j:Fin n,(w j+c)*(w j+c)=w j*w j+2*c*w j+c^2:=
    fun j=>by ring
   simp_rw[h1,sum_add_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw[a7];field_simp[a5.ne'];ring
 rw[a6]
 have a8:0<=(n:ℝ)*(c+(∑ j:Fin n,w j)/(n:ℝ))^2:=by positivity
 linarith
def q7 {m n:ℕ} (p:ℝ) (a:Sample m n):ℝ:=
 ∑ i:Fin m,∑ j:Fin n,z5 p a i j
noncomputable def q8 {m n:ℕ} (p:ℝ) (a:Sample m n):ℝ:=
 (∑ i:Fin m,(∑ j:Fin n,z5 p a i j)^2)/(n:ℝ)
noncomputable def q9 {m n:ℕ} (p:ℝ) (a:Sample m n):ℝ:=
 (∑ j:Fin n,(∑ i:Fin m,z5 p a i j)^2)/(m:ℝ)
lemma qa {m n:ℕ} (p:ℝ) :
  z4 p (fun a:Sample m n=>q7 p a^2)=(m:ℝ)*(n:ℝ)*(p*(1 - p)):=by
 let S:Finset (Fin m × Fin n):=univ
 let h:Bool->ℝ:=fun b=>(if b then (1:ℝ) else 0) - p
 have a4:∀ a:Sample m n,q7 p a=∑ x∈S,h (a x.1 x.2):=fun a=>by
  unfold q7 z5;exact (Fintype.sum_prod_type (f:=fun x:Fin m × Fin n=>h (a x.1 x.2))).symm
 simp_rw[a4]
 have a5:p*h true+(1 - p)*h false=0:=by simp[h];ring
 rw[zA p S h a5]
 have a6:(S.card:ℝ)=(m:ℝ)*(n:ℝ):=by simp[S]
 have a7:p*h true^2+(1 - p)*h false^2=p*(1 - p):=by simp[h];ring
 rw[a6,a7]
lemma qb {m n:ℕ} (p:ℝ) (i:Fin m) :
  z4 p (fun a:Sample m n=>(∑ j:Fin n,z5 p a i j)^2)=(n:ℝ)*(p*(1 - p)):=by
 let S:Finset (Fin m × Fin n):=univ.image (fun j:Fin n=>(i,j))
 let h:Bool->ℝ:=fun b=>(if b then (1:ℝ) else 0) - p
 have a4:∀ a:Sample m n,(∑ j:Fin n,z5 p a i j)=∑ x∈S,h (a x.1 x.2):=fun a=>by
  rw[sum_image (fun _ _ _ _ heq=>congrArg Prod.snd heq)];rfl
 simp_rw[a4]
 have a5:p*h true+(1 - p)*h false=0:=by simp[h];ring
 rw[zA p S h a5]
 have a6:S.card=n:=by
  rw[card_image_of_injective _ (fun _ _ heq=>congrArg Prod.snd heq)];simp
 have a7:p*h true^2+(1 - p)*h false^2=p*(1 - p):=by simp[h];ring
 rw[a6,a7]
lemma qc {m n:ℕ} (p:ℝ) {i1 i2:Fin m} (hne:i1≠i2)
  (f1 f2:(Fin n->Bool)->ℝ) :
  z4 p (fun a:Sample m n=>f1 (a i1)*f2 (a i2))=z4 p (fun a:Sample m n=>f1 (a i1))*z4 p (fun a:Sample m n=>f2 (a i2)):=by
 let a4:(Fin n->Bool)->ℝ:=fun r=>∏ j:Fin n,if r j then p else 1 - p
 have a5:∑ r:Fin n->Bool,a4 r=1:=by
  have h:=Fintype.prod_sum (fun (_j:Fin n) (b:Bool)=>if b then p else 1 - p)
  have h1:(∏ _j:Fin n,∑ b:Bool,if b then p else 1 - p)=1:=by
   refine prod_eq_one fun _ _=>?_;rw[Fintype.sum_bool];simp
  exact h.symm.trans h1
 have a6:∀ (F:Fin m->(Fin n->Bool)->ℝ),z4 p (fun a:Sample m n=>∏ i:Fin m,F i (a i))=∏ i:Fin m,∑ r:Fin n->Bool,a4 r*F i r:=by
  intro F
  have h1:z4 p (fun a:Sample m n=>∏ i:Fin m,F i (a i))=∑ a:Fin m->(Fin n->Bool),∏ i:Fin m,a4 (a i)*F i (a i):=by
   unfold z4 z3;refine sum_congr rfl fun a _=>?_;rw[<-prod_mul_distrib]
  rw[h1];exact (Fintype.prod_sum (fun (i:Fin m) (r:Fin n->Bool)=>a4 r*F i r)).symm
 let a7:Fin m->(Fin n->Bool)->ℝ:=
  fun i r=>if i=i1 then f1 r else if i=i2 then f2 r else 1
 let F1:Fin m->(Fin n->Bool)->ℝ:=fun i r=>if i=i1 then f1 r else 1
 let F2:Fin m->(Fin n->Bool)->ℝ:=fun i r=>if i=i2 then f2 r else 1
 have a8:(fun a:Sample m n=>f1 (a i1)*f2 (a i2))=fun a=>∏ i:Fin m,a7 i (a i):=by
  funext a;have a9:({i1,i2}:Finset (Fin m))⊆univ:=Finset.subset_univ _;rw[<-prod_subset a9]
  ·rw[prod_pair hne];simp[a7,Ne.symm hne]
  ·intro i _ hi
   simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hi;simp[a7,hi.1,hi.2]
 have h1:(fun a:Sample m n=>f1 (a i1))=fun a=>∏ i:Fin m,F1 i (a i):=by
  funext a;rw[prod_eq_single i1]
  ·simp[F1]
  ·intro i _ hi;simp[F1,hi]
  ·intro hi;exact (hi (mem_univ _)).elim
 have h2:(fun a:Sample m n=>f2 (a i2))=fun a=>∏ i:Fin m,F2 i (a i):=by
  funext a;rw[prod_eq_single i2]
  ·simp[F2]
  ·intro i _ hi;simp[F2,hi]
  ·intro hi;exact (hi (mem_univ _)).elim
 have b4:z4 p (fun a:Sample m n=>f1 (a i1))=∑ r:Fin n->Bool,a4 r*f1 r:=by
  rw[h1,a6 F1,prod_eq_single i1]
  ·simp[F1]
  ·intro i _ hi;simp[F1,hi,a5]
  ·intro hi;exact (hi (mem_univ _)).elim
 have b5:z4 p (fun a:Sample m n=>f2 (a i2))=∑ r:Fin n->Bool,a4 r*f2 r:=by
  rw[h2,a6 F2,prod_eq_single i2]
  ·simp[F2]
  ·intro i _ hi;simp[F2,hi,a5]
  ·intro hi;exact (hi (mem_univ _)).elim
 rw[a8,a6 a7,b4,b5];have a9:({i1,i2}:Finset (Fin m))⊆univ:=Finset.subset_univ _;rw[<-prod_subset a9]
 ·rw[prod_pair hne];simp[a7,Ne.symm hne]
 ·intro i _ hi
  simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hi;simp[a7,hi.1,hi.2,a5]
lemma qd {m n:ℕ} (hn:0< n) {p:ℝ} (hp0:0<=p) (hp1:p<=1) :
  z4 p (fun a:Sample m n=>(q8 p a - (m:ℝ)*(p*(1 - p)))^2)<=3*(m:ℝ):=by
 let v:=p*(1 - p)
 let R:Fin m->Sample m n->ℝ:=
  fun i a=>(∑ j:Fin n,z5 p a i j)^2/(n:ℝ) - v
 have a4:∀ a:Sample m n,q8 p a - (m:ℝ)*v=∑ i:Fin m,R i a:=fun a=>by
  unfold q8
  simp only[R,sum_sub_distrib,<-sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have a5:∀ i:Fin m,z4 p (R i)=0:=by
  intro i;simp only[R,zd,zb,div_eq_inv_mul,ze,qb];have a6:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne';dsimp[v];field_simp[a6];ring
 have a7:∀ i1 i2:Fin m,i1≠i2->z4 p (fun a=>R i1 a*R i2 a)=z4 p (R i1)*z4 p (R i2):=by
  intro i1 i2 hne
  let g:(Fin n->Bool)->ℝ:=fun r=>
   (∑ j:Fin n,((if r j then (1:ℝ) else 0) - p))^2/(n:ℝ) - v
  exact qc p hne g g
 have a8:z4 p (fun a:Sample m n=>(q8 p a - (m:ℝ)*v)^2)=∑ i:Fin m,z4 p (fun a=>R i a^2):=by
  simp_rw[a4]
  have a9:∀ a:Sample m n,(∑ i:Fin m,R i a)^2=∑ i1:Fin m,∑ i2:Fin m,R i1 a*R i2 a:=fun a=>by
   rw[sq,sum_mul];refine sum_congr rfl fun i1 _=>mul_sum ..
  simp_rw[a9,zf];refine sum_congr rfl fun i1 _=>?_;rw[sum_eq_single i1]
  ·simp_rw[sq]
  ·intro i2 _ hne
   rw[a7 i1 i2 (Ne.symm hne),a5 i1,zero_mul]
  ·intro hi;exact (hi (mem_univ _)).elim
 rw[a8]
 have b4:∀ i:Fin m,z4 p (fun a=>R i a^2)<=3:=by
  intro i
  have b5:z4 p (fun a=>R i a^2)=z4 p (fun a=>((∑ j:Fin n,z5 p a i j)^2/(n:ℝ))^2) - v^2:=by
   have b6:∀ a:Sample m n,R i a^2=((∑ j:Fin n,z5 p a i j)^2/(n:ℝ))^2 - 2*v*(R i a+v)+v^2:=fun a=>by dsimp[R];ring
   simp_rw[b6,zc,zd,ze,zc,zb,a5 i];ring
  rw[b5]
  let S:Finset (Fin m × Fin n):=univ.image (fun j:Fin n=>(i,j))
  let h:Bool->ℝ:=fun b=>(if b then (1:ℝ) else 0) - p
  have b7:∀ a:Sample m n,(∑ j:Fin n,z5 p a i j)=∑ x∈S,h (a x.1 x.2):=fun a=>by
   rw[sum_image (fun _ _ _ _ heq=>congrArg Prod.snd heq)];rfl
  have b8:p*h true+(1 - p)*h false=0:=by simp[h];ring
  have b9:∀ b,|h b| <=1:=by
   intro b;cases b <;> simp[h] <;> rw[abs_le] <;> constructor <;> linarith
  have c4:S.card=n:=by
   rw[card_image_of_injective _ (fun _ _ heq=>congrArg Prod.snd heq)];simp
  have h4:=zC hp0 hp1 S h b8 b9;rw[c4,one_pow,mul_one] at h4
  have c5:z4 p (fun a=>((∑ j:Fin n,z5 p a i j)^2/(n:ℝ))^2)=((n:ℝ)^2)⁻¹*z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^4):=by
   rw[<-ze];unfold z4;refine sum_congr rfl fun a _=>?_;dsimp only;rw[b7 a,div_pow,<-pow_mul,div_eq_inv_mul]
  rw[c5]
  have c6:(0:ℝ)< (n:ℝ)^2:=by positivity
  have c7:((n:ℝ)^2)⁻¹*z4 p (fun a=>(∑ x∈S,h (a x.1 x.2))^4)<=3:=by
   have:=mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr c6.le)
   have h3:((n:ℝ)^2)⁻¹*(3*(n:ℝ)^2)=3:=by field_simp[c6.ne']
   linarith
  linarith [sq_nonneg v]
 calc ∑ i:Fin m,z4 p (fun a=>R i a^2)
     <=∑ _i:Fin m,(3:ℝ):=sum_le_sum fun i _=>b4 i
   _ =3*(m:ℝ):=by simp[sum_const,nsmul_eq_mul,mul_comm]
lemma qe {m n:ℕ} (hm:0< m) {p:ℝ} (hp0:0<=p) (hp1:p<=1) :
  z4 p (fun a:Sample m n=>(q9 p a - (n:ℝ)*(p*(1 - p)))^2)<=3*(n:ℝ):=by
 let e:Sample m n ≃ Sample n m:=Equiv.ofBijective Matrix.transpose
  ⟨fun a b h=>by ext i j;exact congrFun (congrFun h j) i,fun b=>⟨bᵀ,by ext i j;rfl⟩⟩
 have a4:∀ a:Sample m n,z3 p (e a)=z3 p a:=fun a=>by
  unfold z3;exact prod_comm
 have a5:∀ a:Sample m n,q9 p a=q8 p (e a):=fun a=>by
  unfold q9 q8 z5;rfl
 have a6:z4 p (fun a:Sample m n=>(q9 p a - (n:ℝ)*(p*(1 - p)))^2)=z4 p (fun b:Sample n m=>(q8 p b - (n:ℝ)*(p*(1 - p)))^2):=by
  unfold z4;refine Fintype.sum_equiv e _ _ fun a=>?_;dsimp only;rw[a4 a,a5 a]
 rw[a6];exact qd hm hp0 hp1
noncomputable def qf (k:ℕ):Fin k->ℝ:=
 fun _=>1/sqrt (k:ℝ)
lemma qg {k:ℕ} (hk:0< k):dotProduct (qf k) (qf k)=1:=by
 have a4:(0:ℝ)< k:=Nat.cast_pos.mpr hk
 simp only[dotProduct,qf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hs:sqrt (k:ℝ)*sqrt (k:ℝ)=(k:ℝ):=mul_self_sqrt a4.le
 have a5:(k:ℝ)*(1/sqrt (k:ℝ)*(1/sqrt (k:ℝ)))=(k:ℝ)/(sqrt (k:ℝ)*sqrt (k:ℝ)):=by ring
 rw[a5,hs,div_self a4.ne']
lemma qh {k:ℕ} (x y:Fin k->ℝ) :
  |dotProduct x y| <=sqrt (dotProduct x x)*sqrt (dotProduct y y):=by
 have a4:|dotProduct x y| <=∑ i:Fin k,|x i| *|y i|:=by
  calc |∑ i:Fin k,x i*y i|
      <=∑ i:Fin k,|x i*y i|:=abs_sum_le_sum_abs _ _
    _ =∑ i:Fin k,|x i| *|y i|:=sum_congr rfl fun i _=>abs_mul _ _
 have a5:=sum_mul_le_sqrt_mul_sqrt (univ:Finset (Fin k))
  (fun i=>|x i|) (fun i=>|y i|)
 have hx:(∑ i:Fin k,|x i| ^2)=dotProduct x x:=by
  refine sum_congr rfl fun i _=>?_;rw[sq_abs,sq]
 have hy:(∑ i:Fin k,|y i| ^2)=dotProduct y y:=by
  refine sum_congr rfl fun i _=>?_;rw[sq_abs,sq]
 rw[hx,hy] at a5;exact a4.trans a5
lemma qi {m n:ℕ} (hm:0< m) (hn:0< n) (p:ℝ) (a:Sample m n) :
  (asReal a)ᵀ*ᵥ qf m=(p*sqrt ((m:ℝ)*(n:ℝ))) • qf n+(z5 p a)ᵀ*ᵥ qf m:=by
 have a4:(0:ℝ)< m:=Nat.cast_pos.mpr hm;have a5:(0:ℝ)< n:=Nat.cast_pos.mpr hn;have a6:sqrt (n:ℝ)≠0:=(sqrt_pos.mpr a5).ne';funext j
 simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,asReal,z5,qf]
 have a7:(∑ i:Fin m,(if a i j then (1:ℝ) else 0)*(1/sqrt (m:ℝ))) - (∑ i:Fin m,((if a i j then (1:ℝ) else 0) - p)*(1/sqrt (m:ℝ)))=p*(m:ℝ)/sqrt (m:ℝ):=by
  rw[<-sum_sub_distrib]
  have ht:∀ i:Fin m,(if a i j then (1:ℝ) else 0)*(1/sqrt (m:ℝ)) - ((if a i j then (1:ℝ) else 0) - p)*(1/sqrt (m:ℝ))=p / sqrt (m:ℝ):=fun i=>by ring
  simp_rw[ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 have a8:p*sqrt ((m:ℝ)*(n:ℝ))*(1/sqrt (n:ℝ))=p*(m:ℝ)/sqrt (m:ℝ):=by
  rw[sqrt_mul a4.le]
  have h1:p*(sqrt (m:ℝ)*sqrt (n:ℝ))*(1/sqrt (n:ℝ))=p*sqrt (m:ℝ):=by field_simp[a6]
  have h2:p*(m:ℝ)/sqrt (m:ℝ)=p*sqrt (m:ℝ):=by
   rw[mul_div_assoc,div_sqrt]
  rw[h1,h2]
 linarith
lemma qj {m n:ℕ} (hm:0< m) (p:ℝ) (a:Sample m n)
  (y:Fin m->ℝ) (hy:dotProduct (qf m) y=0) :
  (asReal a)ᵀ*ᵥ y=(z5 p a)ᵀ*ᵥ y:=by
 have a4:(0:ℝ)< m:=Nat.cast_pos.mpr hm
 have a5:∑ i:Fin m,y i=0:=by
  have h1:dotProduct (qf m) y=(1/sqrt (m:ℝ))*∑ i:Fin m,y i:=by
   simp only[dotProduct,qf,mul_sum]
  rw[h1] at hy;exact (mul_eq_zero.mp hy).resolve_left (by positivity)
 funext j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,asReal,z5]
 have a6:(∑ i:Fin m,(if a i j then (1:ℝ) else 0)*y i) - ∑ i:Fin m,((if a i j then (1:ℝ) else 0) - p)*y i=p*∑ i:Fin m,y i:=by
  rw[<-sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _=>by ring
 rw[a5,mul_zero] at a6;exact sub_eq_zero.mp a6
lemma qk {m n:ℕ} (hm:0< m) (hn:0< n) (p:ℝ) (a:Sample m n) :
  dotProduct (z5 p a*ᵥ qf n) (z5 p a*ᵥ qf n)=q8 p a/\
  dotProduct ((z5 p a)ᵀ*ᵥ qf m) ((z5 p a)ᵀ*ᵥ qf m)=q9 p a/\
  dotProduct (qf m) (z5 p a*ᵥ qf n)=q7 p a / sqrt ((m:ℝ)*(n:ℝ))/\
  dotProduct (qf n) ((z5 p a)ᵀ*ᵥ qf m)=q7 p a / sqrt ((m:ℝ)*(n:ℝ)):=by
 have a4:(0:ℝ)< m:=Nat.cast_pos.mpr hm;have a5:(0:ℝ)< n:=Nat.cast_pos.mpr hn
 have hr:∀ i,(z5 p a*ᵥ qf n) i=(∑ j:Fin n,z5 p a i j)/sqrt (n:ℝ):=by
  intro i;simp only[Matrix.mulVec,dotProduct,qf,mul_one_div,<-sum_div]
 have hc:∀ j,((z5 p a)ᵀ*ᵥ qf m) j=(∑ i:Fin m,z5 p a i j)/sqrt (m:ℝ):=by
  intro j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,qf,mul_one_div,<-sum_div]
 refine ⟨?_,?_,?_,?_⟩
 ·simp only[dotProduct,hr,q8,<-sq,div_pow,sq_sqrt a5.le,<-sum_div]
 ·simp only[dotProduct,hc,q9,<-sq,div_pow,sq_sqrt a4.le,<-sum_div]
 ·simp only[dotProduct,qf,hr,q7]
  have h1:∀ i:Fin m,1/sqrt (m:ℝ)*((∑ j:Fin n,z5 p a i j)/sqrt (n:ℝ))=(∑ j:Fin n,z5 p a i j)/sqrt ((m:ℝ)*(n:ℝ)):=fun i=>by
   rw[sqrt_mul a4.le];ring
  simp_rw[h1,<-sum_div]
 ·simp only[dotProduct,qf,hc,q7]
  have h1:∀ j:Fin n,1/sqrt (n:ℝ)*((∑ i:Fin m,z5 p a i j)/sqrt (m:ℝ))=(∑ i:Fin m,z5 p a i j)/sqrt ((m:ℝ)*(n:ℝ)):=fun j=>by
   rw[sqrt_mul a4.le];ring
  simp_rw[h1,<-sum_div,sum_comm]
lemma ql {s0 Stot p cSq rperpSq E2 lam:ℝ}
  (hs0:0< s0) (hp:0< p) (hc:0<=cSq) (hr:0<=rperpSq) (hE2:0<=E2)
  (hcomb:s0^2+2*p*Stot+cSq+2*rperpSq - E2<=lam*(1+rperpSq / s0^2)) :
  s0^2+2*p*Stot+cSq+rperpSq - (rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq) - E2<=lam:=by
 have a4:0< 1+rperpSq / s0^2:=by positivity
 have hM:(s0^2+2*p*Stot+cSq+rperpSq - (rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq) - E2)*(1+rperpSq / s0^2)<=s0^2+2*p*Stot+cSq+2*rperpSq - E2:=by
  have h1:0<=(rperpSq / s0^2)*(2*p*(|Stot| - Stot))+((rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq))*(rperpSq / s0^2)+E2*(rperpSq / s0^2):=by
   have a5:0<=|Stot| - Stot:=sub_nonneg.mpr (le_abs_self Stot);positivity
  have a6:(s0^2+2*p*Stot+cSq+2*rperpSq - E2) - (s0^2+2*p*Stot+cSq+rperpSq - (rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq) - E2)*(1+rperpSq / s0^2)=(rperpSq / s0^2)*(2*p*(|Stot| - Stot))+((rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq))*(rperpSq / s0^2)+E2*(rperpSq / s0^2):=by
   field_simp[hs0.ne'];ring
  linarith
 exact le_of_mul_le_mul_right (hM.trans hcomb) a4
lemma qm {s0 Stot p cSq rperpSq lamX t lam:ℝ}
  (hs0:0< s0) (hp:0< p) (hc:0<=cSq) (hr:0<=rperpSq) (hl:0<=lamX)
  (hQ:(1/2:ℝ)*s0^2<=s0^2+2*p*Stot+cSq - lamX)
  (hquad:lam<=(s0^2+2*p*Stot+cSq) - (s0^2+2*p*Stot+cSq - lamX)*t^2+2*(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t) :
  lam<=s0^2+2*p*Stot+cSq+rperpSq+(2/s0^2)*((lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX):=by
 set Q:=s0^2+2*p*Stot+cSq - lamX
 set L:=s0*sqrt rperpSq+sqrt cSq*sqrt lamX
 have a4:0< Q:=by
  have:0< (1/2:ℝ)*s0^2:=by positivity
  linarith
 have a5:-Q*t^2+2*L*t<=L^2/Q:=by
  have a6:0<=Q*(t - L/Q)^2:=by positivity
  have a7:L^2/Q - (-Q*t^2+2*L*t)=Q*(t - L/Q)^2:=by
   field_simp[a4.ne'];ring
  linarith
 have a8:L^2=s0^2*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX:=by
  dsimp[L]
  have h1:(s0*sqrt rperpSq)^2=s0^2*rperpSq:=by rw[mul_pow,sq_sqrt hr]
  have h2:(sqrt cSq*sqrt lamX)^2=cSq*lamX:=by
   rw[mul_pow,sq_sqrt hc,sq_sqrt hl]
  have h3:(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)^2=(s0*sqrt rperpSq)^2+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+(sqrt cSq*sqrt lamX)^2:=by ring
  linarith
 have a9:L^2 - Q*rperpSq<=(lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX:=by
  rw[a8]
  have h2:lamX - 2*p*Stot - cSq<=lamX+2*p*|Stot|:=by
   have b4:2*p*(-Stot)<=2*p*|Stot|:=
    mul_le_mul_of_nonneg_left (neg_le_abs Stot) (by linarith)
   linarith
  have h3:=mul_le_mul_of_nonneg_right h2 hr;dsimp[Q];linarith
 have b5:0<=(lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX:=by positivity
 have b6:L^2/Q - rperpSq=(L^2 - Q*rperpSq)/Q:=by
  field_simp[a4.ne']
 have b7:L^2/Q - rperpSq<=(2/s0^2)*((lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX):=by
  rw[b6]
  calc (L^2 - Q*rperpSq)/Q
      <=((lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX)/Q:=
        div_le_div_of_nonneg_right a9 a4.le
    _ <=((lamX+2*p*|Stot|)*rperpSq+
          2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX) /
          ((1/2:ℝ)*s0^2):=
        div_le_div_of_nonneg_left b5 (by positivity) hQ
    _ =(2/s0^2)*((lamX+2*p*|Stot|)*rperpSq+
          2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX):=by
        field_simp[hs0.ne']
 linarith
lemma qn {k:ℕ} (x y:Fin k->ℝ) (c:ℝ) :
  dotProduct (x+c • y) (x+c • y)=dotProduct x x+2*c*dotProduct x y+c^2*dotProduct y y:=by
 rw[add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,dotProduct_comm y x]
 ring
lemma qo {m n:ℕ} (hm:2<=m) (hn:0< n) {p:ℝ} (hp:0< p)
  (a:Sample m n) :
  let s0:=p*sqrt ((m:ℝ)*(n:ℝ))
  let Stot:=q7 p a
  let rperpSq:=q8 p a - Stot^2/((m:ℝ)*(n:ℝ))
  let cSq:=q9 p a
  let lamX:=eig (zh0 (z5 p a)) ⟨0,by omega⟩
  p^2*(m:ℝ)*(n:ℝ)+2*p*Stot+cSq+rperpSq - (rperpSq / s0^2)*(2*p*|Stot| +cSq+rperpSq) - (2/s0)*sqrt cSq*sqrt lamX*sqrt rperpSq<=eigenvalue a ⟨0,by omega⟩:=by
 intro s0 Stot rperpSq cSq lamX
 have a4:0< m:=by omega
 have a5:(0:ℝ)< m:=Nat.cast_pos.mpr a4;have a6:(0:ℝ)< n:=Nat.cast_pos.mpr hn;have a7:(0:ℝ)< (m:ℝ)*(n:ℝ):=mul_pos a5 a6;have a8:0< s0:=mul_pos hp (sqrt_pos.mpr a7)
 have a9:s0^2=p^2*(m:ℝ)*(n:ℝ):=by
  dsimp[s0];rw[mul_pow,sq_sqrt a7.le];ring
 rcases qk a4 hn p a with ⟨hr_norm,hc_norm,hu0r,hv0c⟩;have b4:=qg a4;have b5:=qg hn
 set alpha0:=Stot / sqrt ((m:ℝ)*(n:ℝ))
 set r:=z5 p a*ᵥ qf n
 set c:=(z5 p a)ᵀ*ᵥ qf m
 set rperp:Fin m->ℝ:=fun i=>r i - alpha0*qf m i
 have b6:dotProduct (qf m) rperp=0:=by
  have h1:dotProduct (qf m) rperp=dotProduct (qf m) r - alpha0*dotProduct (qf m) (qf m):=by
   simp only[dotProduct,rperp,mul_sub,sum_sub_distrib,mul_sum]
   congr 1;refine sum_congr rfl fun i _=>by ring
  rw[h1,hu0r,b4,mul_one,sub_self]
 have b7:dotProduct rperp rperp=rperpSq:=by
  have h1:dotProduct rperp rperp=dotProduct r r - 2*alpha0*dotProduct (qf m) r+alpha0^2*dotProduct (qf m) (qf m):=by
   simp only[dotProduct,rperp]
   have h2:∀ i:Fin m,(r i - alpha0*qf m i)*(r i - alpha0*qf m i)=r i*r i - 2*alpha0*(qf m i*r i)+alpha0^2*(qf m i*qf m i):=fun i=>by ring
   simp_rw[h2,sum_add_distrib,sum_sub_distrib,<-mul_sum]
  rw[h1,hr_norm,hu0r,b4]
  have b8:alpha0^2=Stot^2/((m:ℝ)*(n:ℝ)):=by
   dsimp[alpha0];rw[div_pow,sq_sqrt a7.le]
  calc q8 p a - 2*alpha0*alpha0+alpha0^2*1
      =q8 p a - alpha0^2:=by ring
    _ =rperpSq:=by rw[b8]
 have b9:0<=rperpSq:=by
  rw[<-b7];exact sum_nonneg fun i _=>mul_self_nonneg _
 have c4:0<=cSq:=by
  dsimp[cSq];rw[<-hc_norm];exact sum_nonneg fun j _=>mul_self_nonneg _
 have c5:0<=lamX:=zT (z5 p a) _
 set utilde:Fin m->ℝ:=qf m+(1/s0) • rperp
 have c6:dotProduct utilde utilde=1+rperpSq / s0^2:=by
  simp only[utilde,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,b4,b6,b7]
  rw[dotProduct_comm rperp (qf m),b6];ring
 set w1:Fin n->ℝ:=s0 • qf n+c
 set w2:Fin n->ℝ:=(z5 p a)ᵀ*ᵥ rperp
 have c7:(asReal a)ᵀ*ᵥ utilde=w1+(1/s0) • w2:=by
  simp only[utilde,Matrix.mulVec_add,Matrix.mulVec_smul,qi a4 hn p a,qj a4 p a rperp b6]
  rfl
 have c8:dotProduct w1 w1=s0^2+2*p*Stot+cSq:=by
  simp only[w1,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,b5,hv0c,hc_norm,dotProduct_comm c (qf n)]
  have c9:2*s0*alpha0=2*p*Stot:=by
   dsimp[s0,alpha0];have d0:sqrt ((m:ℝ)*(n:ℝ))≠0:=(sqrt_pos.mpr a7).ne';field_simp[d0]
  calc s0*(s0*1+alpha0)+(s0*alpha0+q9 p a)
      =s0^2+2*s0*alpha0+cSq:=by dsimp[cSq];ring
    _ =s0^2+2*p*Stot+cSq:=by rw[c9]
 have d1:dotProduct (qf n) w2=rperpSq:=by
  have h1:dotProduct (qf n) w2=dotProduct r rperp:=by
   dsimp[w2,r];rw[Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,Matrix.transpose_transpose]
  have h2:r=rperp+alpha0 • qf m:=by funext i;simp[rperp]
  rw[h1,h2,add_dotProduct,smul_dotProduct,b6,smul_eq_mul,mul_zero,add_zero,b7]
 have d2:dotProduct w2 w2<=lamX*rperpSq:=by
  have hq:=zQ a4
   (zh0 (z5 p a)) rperp
  rwa[zS,b7] at hq
 have d3:|dotProduct c w2| <=sqrt cSq*sqrt lamX*sqrt rperpSq:=by
  have h1:=qh c w2;rw[hc_norm] at h1
  have h2:sqrt (dotProduct w2 w2)<=sqrt lamX*sqrt rperpSq:=by
   rw[<-sqrt_mul c5];exact sqrt_le_sqrt d2
  have h3:=mul_le_mul_of_nonneg_left h2 (sqrt_nonneg cSq);linarith
 have d4:dotProduct ((asReal a)ᵀ*ᵥ utilde) ((asReal a)ᵀ*ᵥ utilde)=dotProduct w1 w1+2*rperpSq+(2/s0)*dotProduct c w2+(1/s0)^2*dotProduct w2 w2:=by
  rw[c7,qn w1 w2 (1/s0)]
  have d5:dotProduct w1 w2=s0*rperpSq+dotProduct c w2:=by
   simp only[w1,add_dotProduct,smul_dotProduct,smul_eq_mul,d1]
  rw[d5];field_simp[a8.ne'];ring
 have d6:s0^2+2*p*Stot+cSq+2*rperpSq - (2/s0)*sqrt cSq*sqrt lamX*sqrt rperpSq<=dotProduct ((asReal a)ᵀ*ᵥ utilde) ((asReal a)ᵀ*ᵥ utilde):=by
  rw[d4,c8]
  have d7:0<=(1/s0)^2*dotProduct w2 w2:=
   mul_nonneg (sq_nonneg _) (sum_nonneg fun j _=>mul_self_nonneg _)
  have d8:-(sqrt cSq*sqrt lamX*sqrt rperpSq)<=dotProduct c w2:=
   (abs_le.mp d3).1
  have d9:-((2/s0)*(sqrt cSq*sqrt lamX*sqrt rperpSq))<=(2/s0)*dotProduct c w2:=by
   have:=mul_le_mul_of_nonneg_left d8 (show 0<=2/s0 by positivity)
   linarith
  linarith
 have e3:=zQ a4
  (zh0 (asReal a)) utilde
 rw[zS,c6] at e3
 have e4:s0^2+2*p*Stot+cSq+2*rperpSq - (2/s0)*sqrt cSq*sqrt lamX*sqrt rperpSq<=eigenvalue a ⟨0,by omega⟩*(1+rperpSq / s0^2):=d6.trans e3
 have e5:=ql a8 hp c4 b9 (by positivity) e4;rw[<-a9];exact e5
lemma qp {m n:ℕ} (hm:2<=m) (hn:0< n) {p:ℝ} (hp:0< p)
  (a:Sample m n)
  (hQ:(1/2:ℝ)*(p^2*(m:ℝ)*(n:ℝ))<=p^2*(m:ℝ)*(n:ℝ)+2*p*q7 p a+q9 p a - eig (zh0 (z5 p a)) ⟨0,by omega⟩) :
  let s0:=p*sqrt ((m:ℝ)*(n:ℝ))
  let Stot:=q7 p a
  let rperpSq:=q8 p a - Stot^2/((m:ℝ)*(n:ℝ))
  let cSq:=q9 p a
  let lamX:=eig (zh0 (z5 p a)) ⟨0,by omega⟩
  eigenvalue a ⟨0,by omega⟩<=p^2*(m:ℝ)*(n:ℝ)+2*p*Stot+cSq+rperpSq+(2/s0^2)*((lamX+2*p*|Stot|)*rperpSq+2*s0*sqrt rperpSq*sqrt cSq*sqrt lamX+cSq*lamX):=by
 intro s0 Stot rperpSq cSq lamX
 have a4:0< m:=by omega
 have a5:(0:ℝ)< m:=Nat.cast_pos.mpr a4;have a6:(0:ℝ)< n:=Nat.cast_pos.mpr hn;have a7:(0:ℝ)< (m:ℝ)*(n:ℝ):=mul_pos a5 a6;have a8:0< s0:=mul_pos hp (sqrt_pos.mpr a7)
 have a9:s0^2=p^2*(m:ℝ)*(n:ℝ):=by
  dsimp[s0];rw[mul_pow,sq_sqrt a7.le];ring
 rcases qk a4 hn p a with ⟨hr_norm,hc_norm,hu0r,hv0c⟩;have b4:=qg a4;have b5:=qg hn
 let hA:=zh0 (asReal a)
 set u:Fin m->ℝ:=zG hA ⟨0,by omega⟩
 have b6:dotProduct u u=1:=by
  simpa[u] using zI hA ⟨0,by omega⟩ ⟨0,by omega⟩
 have b7:dotProduct ((asReal a)ᵀ*ᵥ u) ((asReal a)ᵀ*ᵥ u)=eigenvalue a ⟨0,by omega⟩:=by
  rw[<-zS]
  show dotProduct (zG hA ⟨0,by omega⟩) ((asReal a*(asReal a)ᴴ)*ᵥ zG hA ⟨0,by omega⟩)=eig hA ⟨0,by omega⟩
  rw[zJ,dotProduct_smul,zI,if_pos rfl,smul_eq_mul,mul_one]
 set alpha0:=Stot / sqrt ((m:ℝ)*(n:ℝ))
 set r:=z5 p a*ᵥ qf n
 set c:=(z5 p a)ᵀ*ᵥ qf m
 set rperp:Fin m->ℝ:=fun i=>r i - alpha0*qf m i
 have b8:dotProduct rperp rperp=rperpSq:=by
  have h1:dotProduct rperp rperp=dotProduct r r - 2*alpha0*dotProduct (qf m) r+alpha0^2*dotProduct (qf m) (qf m):=by
   simp only[dotProduct,rperp]
   have h2:∀ i:Fin m,(r i - alpha0*qf m i)*(r i - alpha0*qf m i)=r i*r i - 2*alpha0*(qf m i*r i)+alpha0^2*(qf m i*qf m i):=fun i=>by ring
   simp_rw[h2,sum_add_distrib,sum_sub_distrib,<-mul_sum]
  rw[h1,hr_norm,hu0r,b4]
  have b9:alpha0^2=Stot^2/((m:ℝ)*(n:ℝ)):=by
   dsimp[alpha0];rw[div_pow,sq_sqrt a7.le]
  calc q8 p a - 2*alpha0*alpha0+alpha0^2*1
      =q8 p a - alpha0^2:=by ring
    _ =rperpSq:=by rw[b9]
 have c4:0<=rperpSq:=by
  rw[<-b8];exact sum_nonneg fun i _=>mul_self_nonneg _
 have c5:0<=cSq:=by
  dsimp[cSq];rw[<-hc_norm];exact sum_nonneg fun j _=>mul_self_nonneg _
 have c6:0<=lamX:=zT (z5 p a) _
 set α:ℝ:=dotProduct (qf m) u
 set y:Fin m->ℝ:=fun i=>u i - α*qf m i
 have c7:dotProduct (qf m) y=0:=by
  have h1:dotProduct (qf m) y=dotProduct (qf m) u - α*dotProduct (qf m) (qf m):=by
   simp only[dotProduct,y,mul_sub,sum_sub_distrib,mul_sum]
   congr 1;refine sum_congr rfl fun i _=>by ring
  rw[h1,b4,mul_one,sub_self]
 have c8:α^2+dotProduct y y=1:=by
  have h1:dotProduct y y=dotProduct u u - 2*α*dotProduct (qf m) u+α^2*dotProduct (qf m) (qf m):=by
   simp only[dotProduct,y]
   have h2:∀ i:Fin m,(u i - α*qf m i)*(u i - α*qf m i)=u i*u i - 2*α*(qf m i*u i)+α^2*(qf m i*qf m i):=fun i=>by ring
   simp_rw[h2,sum_add_distrib,sum_sub_distrib,<-mul_sum]
  rw[h1,b6,b4];ring
 have c9:0<=dotProduct y y:=sum_nonneg fun i _=>mul_self_nonneg _
 have hα_le1:|α| <=1:=by
  have h1:α^2<=1^2:=by linarith
  exact abs_le_of_sq_le_sq h1 zero_le_one
 set w1:Fin n->ℝ:=s0 • qf n+c
 set w2:Fin n->ℝ:=(z5 p a)ᵀ*ᵥ y
 have d0:dotProduct w1 w1=s0^2+2*p*Stot+cSq:=by
  simp only[w1,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,b5,hv0c,hc_norm,dotProduct_comm c (qf n)]
  have d1:2*s0*alpha0=2*p*Stot:=by
   dsimp[s0,alpha0];have d2:sqrt ((m:ℝ)*(n:ℝ))≠0:=(sqrt_pos.mpr a7).ne';field_simp[d2]
  calc s0*(s0*1+alpha0)+(s0*alpha0+q9 p a)
      =s0^2+2*s0*alpha0+cSq:=by dsimp[cSq];ring
    _ =s0^2+2*p*Stot+cSq:=by rw[d1]
 have d3:u=α • qf m+y:=by funext i;simp[y]
 have d4:eigenvalue a ⟨0,by omega⟩=α^2*dotProduct w1 w1+2*α*(s0*dotProduct rperp y+dotProduct c w2)+dotProduct w2 w2:=by
  rw[<-b7,d3,Matrix.mulVec_add,Matrix.mulVec_smul,qi a4 hn p a,qj a4 p a y c7]
  change dotProduct (α • w1+w2) (α • w1+w2)=_
  rw[add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,dotProduct_comm w2 w1]
  have d5:dotProduct w1 w2=s0*dotProduct rperp y+dotProduct c w2:=by
   have h1:dotProduct w1 w2=s0*dotProduct (qf n) w2+dotProduct c w2:=by
    simp only[w1,add_dotProduct,smul_dotProduct,smul_eq_mul]
   have h2:dotProduct (qf n) w2=dotProduct r y:=by
    dsimp[w2,r];rw[Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,Matrix.transpose_transpose]
   have h3:r=rperp+alpha0 • qf m:=by funext i;simp[rperp]
   rw[h1,h2,h3,add_dotProduct,smul_dotProduct,c7,smul_eq_mul,mul_zero,add_zero]
  rw[d5];ring
 have d6:dotProduct w2 w2<=lamX*dotProduct y y:=by
  have hq:=zQ a4
   (zh0 (z5 p a)) y
  rwa[zS] at hq
 set t:ℝ:=sqrt (dotProduct y y)
 have d7:t^2=dotProduct y y:=sq_sqrt c9
 have d8:|dotProduct rperp y| <=sqrt rperpSq*t:=by
  simpa[b8,t] using qh rperp y
 have d9:|dotProduct c w2| <=sqrt cSq*sqrt lamX*t:=by
  have h1:=qh c w2;rw[hc_norm] at h1
  have h2:sqrt (dotProduct w2 w2)<=sqrt lamX*t:=by
   rw[<-sqrt_mul c6];exact sqrt_le_sqrt d6
  have h3:=mul_le_mul_of_nonneg_left h2 (sqrt_nonneg cSq);linarith
 have e3:2*α*(s0*dotProduct rperp y+dotProduct c w2)<=2*(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t:=by
  have h1:|s0*dotProduct rperp y+dotProduct c w2| <=(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t:=by
   have ha:=abs_add_le (s0*dotProduct rperp y) (dotProduct c w2);rw[abs_mul,abs_of_pos a8] at ha;have h2:=mul_le_mul_of_nonneg_left d8 a8.le;linarith
  have h2:|α*(s0*dotProduct rperp y+dotProduct c w2)| <=(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t:=by
   rw[abs_mul]
   calc |α| *|s0*dotProduct rperp y+dotProduct c w2|
       <=1*((s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t):=
         mul_le_mul hα_le1 h1 (abs_nonneg _) zero_le_one
     _ =(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t:=one_mul _
  linarith [(abs_le.mp h2).2]
 have e4:eigenvalue a ⟨0,by omega⟩<=(s0^2+2*p*Stot+cSq) - (s0^2+2*p*Stot+cSq - lamX)*t^2+2*(s0*sqrt rperpSq+sqrt cSq*sqrt lamX)*t:=by
  have hα2:α^2=1 - t^2:=by linarith [c8,d7]
  rw[d4,d0,hα2];rw[<-d7] at d6;linarith [d6,e3]
 have e5:(1/2:ℝ)*s0^2<=s0^2+2*p*Stot+cSq - lamX:=by
  rwa[a9]
 have e6:=qm a8 hp c5 c4 c6 e5 e4;rw[<-a9];exact e6
noncomputable def qr (t:ℝ):ℝ:=
 ((gaussianReal 0 1) (Set.Iic t)).toReal
lemma qs (t:ℝ) :
  qr t=∫ x in Set.Iic t,gaussianPDFReal 0 1 x:=by
 unfold qr
 rw[gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic t),ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Iic
   fun x _=>gaussianPDFReal_nonneg 0 1 x)]
lemma qt (t:ℝ):0<=qr t:=ENNReal.toReal_nonneg
lemma qu {a b:ℝ} (hab:a<=b) :
  qr b - qr a=∫ x in a..b,gaussianPDFReal 0 1 x:=by
 rw[qs b,qs a,integral_of_le hab];have a4:Set.Iic b=Set.Iic a∪Set.Ioc a b:=(Set.Iic_union_Ioc_eq_Iic hab).symm;have a5:Disjoint (Set.Iic a) (Set.Ioc a b):=Set.Iic_disjoint_Ioc le_rfl;have a6:=integrable_gaussianPDFReal 0 1
 rw[a4,MeasureTheory.setIntegral_union a5 measurableSet_Ioc
  a6.integrableOn a6.integrableOn]
 ring
lemma qv (x:ℝ) :
  gaussianPDFReal 0 1 x=(sqrt (2*Real.pi))⁻¹*exp (-x^2/2):=by
 simp[gaussianPDFReal]
lemma qw (x:ℝ) :
  gaussianPDFReal 0 1 x<=1:=by
 rw[qv]
 have a4:(1:ℝ)<=sqrt (2*Real.pi):=by
  rw[<-sqrt_one];exact sqrt_le_sqrt (by linarith [pi_gt_three])
 have a5:(sqrt (2*Real.pi))⁻¹<=1:=inv_le_one_of_one_le₀ a4
 have a6:exp (-x^2/2)<=1:=by
  rw[<-exp_zero];exact exp_le_exp.mpr (by nlinarith [sq_nonneg x])
 have a7:0<=exp (-x^2/2):=(exp_pos _).le
 have a8:0<=(sqrt (2*Real.pi))⁻¹:=by positivity
 calc (sqrt (2*Real.pi))⁻¹*exp (-x^2/2)
     <=1*1:=mul_le_mul a5 a6 a7 zero_le_one
   _ =1:=mul_one 1
lemma qx (a b:ℝ):|qr b - qr a| <=|b - a|:=by
 have a4:∀ {x y:ℝ},x<=y->0<=qr y - qr x/\qr y - qr x<=y - x:=by
  intro x y hxy;rw[qu hxy]
  have a5:Continuous (gaussianPDFReal 0 1):=by
   rw[show gaussianPDFReal 0 1=fun x=>(sqrt (2*Real.pi))⁻¹*exp (-x^2/2) from
    funext qv]
   fun_prop
  refine ⟨integral_nonneg hxy fun t _=>
   gaussianPDFReal_nonneg 0 1 t,?_⟩
  calc ∫ t in x..y,gaussianPDFReal 0 1 t
      <=∫ _t in x..y,(1:ℝ):=integral_mono_on hxy
        (a5.intervalIntegrable x y) intervalIntegrable_const
        fun t _=>qw t
    _ =y - x:=by rw[integral_const,smul_eq_mul,mul_one]
 rcases le_total a b with hab | hba
 ·rcases a4 hab with ⟨h1,h2⟩
  rw[abs_of_nonneg h1,abs_of_nonneg (sub_nonneg.mpr hab)];exact h2
 ·rcases a4 hba with ⟨h1,h2⟩
  rw[<-abs_neg,neg_sub,abs_of_nonneg h1,<-abs_neg,neg_sub,abs_of_nonneg (sub_nonneg.mpr hba)];exact h2
lemma qy :
  Tendsto (fun k:ℕ=>qr (-(k:ℝ))) atTop (nhds 0):=by
 let μ:=gaussianReal 0 1
 let s:ℕ->Set ℝ:=fun k=>Set.Iic (-(k:ℝ))
 have a4:Antitone s:=fun i j hij x hx=>by
  have a5:(i:ℝ)<=(j:ℝ):=Nat.cast_le.mpr hij;exact le_trans hx (neg_le_neg a5)
 have a6:(⋂ k:ℕ,s k)=∅:=by
  ext x;simp only[Set.mem_iInter,Set.mem_empty_iff_false,iff_false,not_forall,s,Set.mem_Iic];obtain ⟨k,hk⟩:=exists_nat_gt (-x);exact ⟨k,by linarith⟩
 have a7:μ (⋂ k:ℕ,s k)=⨅ k:ℕ,μ (s k):=
  a4.measure_iInter (fun k=>measurableSet_Iic.nullMeasurableSet)
   ⟨0,MeasureTheory.measure_ne_top μ _⟩
 rw[a6,MeasureTheory.measure_empty] at a7
 have ht:Tendsto (fun k:ℕ=>μ (s k)) atTop (nhds (0:ENNReal)):=by
  rw[a7];exact tendsto_atTop_iInf fun i j hij=>MeasureTheory.measure_mono (a4 hij)
 have a8:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht;simpa[Function.comp_def,qr,μ,s] using a8
lemma qz (x y:ℝ) :
  |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 y| <=|x - y|:=by
 let f:ℝ->ℝ:=gaussianPDFReal 0 1
 let f':ℝ->ℝ:=fun t=>-t*f t
 have a4:∀ t:ℝ,HasDerivAt f (f' t) t:=by
  intro t
  have h1:f=fun z=>(sqrt (2*Real.pi))⁻¹*exp (-z^2/2):=
   funext qv
  rw[h1]
  have a5:HasDerivAt (fun z:ℝ=>-z^2/2) (-t) t:=by
   have h2:HasDerivAt (fun z:ℝ=>z^2) (2*t) t:=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
   exact ((h2.neg).div_const (2:ℝ)).congr_deriv (by ring)
  have a6:=(hasDerivAt_exp (-t^2/2)).comp t a5;have a7:=a6.const_mul (sqrt (2*Real.pi))⁻¹;refine a7.congr_deriv ?_;dsimp[f',f];rw[qv];ring
 have a8:∀ t∈(Set.univ:Set ℝ),‖f' t‖<=1:=by
  intro t _;rw[Real.norm_eq_abs];dsimp[f',f]
  rw[qv,abs_mul,abs_neg,abs_mul,abs_of_nonneg (by positivity:0<=(sqrt (2*Real.pi))⁻¹),abs_of_pos (exp_pos _)]
  have a9:(sqrt (2*Real.pi))⁻¹<=1:=by
   refine inv_le_one_of_one_le₀ ?_;rw[<-sqrt_one];exact sqrt_le_sqrt (by linarith [pi_gt_three])
  have b4:|t| <=exp (t^2/2):=by
   have h1:1+t^2/2<=exp (t^2/2):=by
    linarith [add_one_le_exp (t^2/2)]
   have h2:|t| <=1+t^2/2:=by
    have a5:0<=(|t| - 1)^2:=sq_nonneg _;have b5:|t| ^2=t^2:=sq_abs t;nlinarith
   exact h2.trans h1
  have b6:|t| *exp (-t^2/2)<=1:=by
   have b7:0< exp (t^2/2):=exp_pos _;rw[show -t^2/2=-(t^2/2) by ring,exp_neg,<-div_eq_mul_inv];exact (div_le_one b7).mpr b4
  calc |t| *((sqrt (2*Real.pi))⁻¹*exp (-t^2/2))
      =(sqrt (2*Real.pi))⁻¹*(|t| *exp (-t^2/2)):=by ring
    _ <=1*1:=mul_le_mul a9 b6 (by positivity) zero_le_one
    _ =1:=mul_one 1
 have b8:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun t _=>(a4 t).hasDerivWithinAt) a8 convex_univ (Set.mem_univ y) (Set.mem_univ x)
 simpa only[Real.norm_eq_abs,one_mul,f] using b8
lemma qA {u:ℝ} (hu:|u| <=1/2) :
  |(1+u)*log (1+u) - u - u^2/2| <=2*|u| ^3:=by
 let r:=|u|
 let s:Set ℝ:=Set.Icc (-r) r
 have a4:r<=1/2:=hu;have a5:(0:ℝ)∈s:=⟨by linarith [abs_nonneg u],abs_nonneg u⟩;have a6:u∈s:=abs_le.mp le_rfl
 have a7:∀ t∈s,1/2<=1+t:=fun t ht=>by linarith [ht.1,a4]
 let f:ℝ->ℝ:=fun t=>(1+t)*log (1+t) - t - t^2/2
 let f':ℝ->ℝ:=fun t=>log (1+t) - t
 let a8:ℝ->ℝ:=fun t=>-t / (1+t)
 have a9:∀ t∈s,HasDerivWithinAt f' (a8 t) s t:=by
  intro t ht
  have b4:0< 1+t:=by linarith [a7 t ht]
  have h1:HasDerivAt (fun z:ℝ=>1+z) 1 t:=(hasDerivAt_id t).const_add 1
  have b5:HasDerivAt (fun z:ℝ=>log (1+z)) ((1+t)⁻¹*1) t:=
   (hasDerivAt_log b4.ne').comp t h1
  have b6:=b5.sub (hasDerivAt_id t);refine b6.hasDerivWithinAt.congr_deriv ?_;dsimp[a8];field_simp[b4.ne'];ring
 have b7:∀ t∈s,‖a8 t‖<=2*r:=by
  intro t ht;rw[Real.norm_eq_abs];dsimp[a8];have b4:1/2<=1+t:=a7 t ht
  have b8:0< 1+t:=by linarith
  have b9:|t| <=r:=abs_le.mpr ht;rw[abs_div,abs_neg,abs_of_pos b8,div_le_iff₀ b8]
  have h1:r<=2*r*(1+t):=by
   have c4:0<=r:=abs_nonneg u
   have:=mul_le_mul_of_nonneg_left b4 (show 0<=2*r by linarith)
   linarith
  linarith
 have c5:∀ t∈s,‖f' t‖<=2*r^2:=by
  intro t ht
  have h1:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le a9 b7
   (convex_Icc (-r) r) a5 ht
  have c6:f' 0=0:=by simp[f']
  rw[c6,sub_zero,sub_zero,Real.norm_eq_abs] at h1;have b9:|t| <=r:=abs_le.mpr ht
  have h2:2*r*|t| <=2*r*r:=
   mul_le_mul_of_nonneg_left b9 (by linarith [abs_nonneg u])
  simpa only[Real.norm_eq_abs,sq,mul_assoc] using h1.trans h2
 have c7:∀ t∈s,HasDerivWithinAt f (f' t) s t:=by
  intro t ht
  have b4:0< 1+t:=by linarith [a7 t ht]
  have h1:HasDerivAt (fun z:ℝ=>1+z) 1 t:=(hasDerivAt_id t).const_add 1
  have b5:HasDerivAt (fun z:ℝ=>log (1+z)) ((1+t)⁻¹*1) t:=
   (hasDerivAt_log b4.ne').comp t h1
  have c8:=h1.mul b5
  have c9:HasDerivAt (fun z:ℝ=>z^2/2) t t:=by
   have h2:HasDerivAt (fun z:ℝ=>z^2) (2*t) t:=
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
   exact (h2.div_const (2:ℝ)).congr_deriv (by ring)
  have d0:=(c8.sub (hasDerivAt_id t)).sub c9;refine d0.hasDerivWithinAt.congr_deriv ?_;dsimp[f'];field_simp[b4.ne'];ring
 have d1:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le c7 c5
  (convex_Icc (-r) r) a5 a6
 have d2:f 0=0:=by simp[f]
 rw[d2,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at d1;simpa only[f,r,pow_succ,mul_assoc] using d1
def qB {m n:ℕ} (a:Sample m n):ℕ:=
 (univ.filter fun x:Fin m × Fin n=>a x.1 x.2=true).card
lemma qC {m n:ℕ} (a:Sample m n):qB a<=m*n:=by
 calc qB a
     <=(univ:Finset (Fin m × Fin n)).card:=card_filter_le _ _
   _ =m*n:=by simp
lemma qD {m n:ℕ} (p:ℝ) (a:Sample m n) :
  q7 p a=(qB a:ℝ) - ((m*n:ℕ):ℝ)*p:=by
 unfold q7 z5 qB;rw[<-Fintype.sum_prod_type (f:=fun x:Fin m × Fin n=>(if a x.1 x.2 then (1:ℝ) else 0) - p)]
 rw[sum_sub_distrib,sum_boole,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
lemma qE {m n:ℕ} (p:ℝ) (a:Sample m n) :
  z3 p a=p^qB a*(1 - p)^(m*n - qB a):=by
 unfold z3 qB;rw[<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>if a x.1 x.2 then p else 1 - p)];rw[<-prod_filter_mul_prod_filter_not univ (fun x:Fin m × Fin n=>a x.1 x.2=true)]
 have h1:(∏ x∈univ.filter (fun x:Fin m × Fin n=>a x.1 x.2=true),if a x.1 x.2=true then p else 1 - p)=p^(univ.filter fun x:Fin m × Fin n=>a x.1 x.2=true).card:=by
  rw[<-prod_const];refine prod_congr rfl fun x hx=>?_;simp[(mem_filter.mp hx).2]
 have h2:(∏ x∈univ.filter (fun x:Fin m × Fin n=>¬ a x.1 x.2=true),if a x.1 x.2=true then p else 1 - p)=(1 - p)^(m*n - (univ.filter fun x:Fin m × Fin n=>a x.1 x.2=true).card):=by
  have a4:(univ.filter (fun x:Fin m × Fin n=>¬ a x.1 x.2=true)).card=m*n - (univ.filter fun x:Fin m × Fin n=>a x.1 x.2=true).card:=by
   have a5:univ.filter (fun x:Fin m × Fin n=>¬ a x.1 x.2=true)=(univ:Finset (Fin m × Fin n)) \
      univ.filter (fun x:Fin m × Fin n=>a x.1 x.2=true):=by
    ext x;simp
   rw[a5,card_sdiff];simp
  rw[<-a4,<-prod_const];refine prod_congr rfl fun x hx=>?_;simp[(mem_filter.mp hx).2]
 rw[h1,h2]
lemma qF (m n j:ℕ) :
  (univ.filter fun a:Sample m n=>qB a=j).card=(m*n).choose j:=by
 have a4:((univ:Finset (Fin m × Fin n)).powersetCard j).card=(m*n).choose j:=by
  rw[card_powersetCard];simp
 rw[<-a4]
 refine card_bij (fun a _=>univ.filter fun x:Fin m × Fin n=>a x.1 x.2=true)
  ?_ ?_ ?_
 ·intro a ha
  rw[mem_powersetCard];exact ⟨Finset.subset_univ _,(mem_filter.mp ha).2⟩
 ·intro a1 _ a2 _ heq
  ext i j'
  have a5:(i,j')∈univ.filter (fun x:Fin m × Fin n=>a1 x.1 x.2=true)↔(i,j')∈univ.filter (fun x:Fin m × Fin n=>a2 x.1 x.2=true):=by
   rw[heq]
  simp only[mem_filter,mem_univ,true_and] at a5
  cases h1:a1 i j' <;> cases h2:a2 i j' <;> simp_all
 ·intro T hT
  rw[mem_powersetCard] at hT;refine ⟨fun i j'=>decide ((i,j')∈T),?_,?_⟩
  ·refine mem_filter.mpr ⟨mem_univ _,?_⟩
   unfold qB
   have a6:(univ.filter fun x:Fin m × Fin n=>decide (x∈T)=true)=T:=by
    ext x;simp
   rw[a6,hT.2]
  ·ext x;simp
lemma qG {m n:ℕ} (p:ℝ) (P:ℕ->Prop) [DecidablePred P] :
  eventProb p (fun a:Sample m n=>P (qB a))=∑ j∈range (m*n+1),if P j then ((m*n).choose j:ℝ)*p^j*(1 - p)^(m*n - j) else 0:=by
 rw[z8]
 have a4:∀ a∈(univ:Finset (Sample m n)),qB a∈range (m*n+1):=by
  intro a _;exact mem_range.mpr (Nat.lt_succ_of_le (qC a))
 rw[<-sum_fiberwise_of_maps_to a4];refine sum_congr rfl fun j _=>?_
 by_cases hPj:P j
 ·rw[if_pos hPj]
  have a5:(∑ a∈univ.filter (fun a:Sample m n=>qB a=j),if P (qB a) then z3 p a else 0)=∑ _a∈univ.filter (fun a:Sample m n=>qB a=j),p^j*(1 - p)^(m*n - j):=by
   refine sum_congr rfl fun a ha=>?_;have a6:qB a=j:=(mem_filter.mp ha).2;rw[if_pos (a6.symm ▸ hPj),qE,a6]
  rw[a5,sum_const,qF,nsmul_eq_mul,mul_assoc]
 ·rw[if_neg hPj]
  refine sum_eq_zero fun a ha=>?_;have a6:qB a=j:=(mem_filter.mp ha).2;rw[if_neg (a6.symm ▸ hPj)]
lemma qH {N j:ℕ} {p:ℝ} (hp0:0< p) (hp1:p< 1)
  (hj0:0< j) (hjN:j< N) :
  ((N.choose j:ℝ)*p^j*(1 - p)^(N - j))=(Stirling.stirlingSeq N/(Stirling.stirlingSeq j*Stirling.stirlingSeq (N - j)))*(1/sqrt 2)*sqrt ((N:ℝ)/((j:ℝ)*((N - j:ℕ):ℝ)))*exp (-(j*log ((j:ℝ)/((N:ℝ)*p))+((N - j:ℕ):ℝ)*log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p))))):=by
 have a4:0< N:=lt_trans hj0 hjN;have a5:0< N - j:=Nat.sub_pos_of_lt hjN;have a6:(0:ℝ)< N:=Nat.cast_pos.mpr a4;have a7:(0:ℝ)< j:=Nat.cast_pos.mpr hj0;have a8:(0:ℝ)< (N - j:ℕ):=Nat.cast_pos.mpr a5;have a9:0< 1 - p:=sub_pos.mpr hp1
 have b4:∀ k:ℕ,0< k->(Nat.factorial k:ℝ)=Stirling.stirlingSeq k*sqrt (2*(k:ℝ))*((k:ℝ)/exp 1)^k:=by
  intro k hk;have b5:(0:ℝ)< k:=Nat.cast_pos.mpr hk;unfold Stirling.stirlingSeq
  have b6:sqrt (2*(k:ℝ))*((k:ℝ)/exp 1)^k≠0:=by positivity
  field_simp[b6]
 have b7:(N.choose j:ℝ)=(Nat.factorial N:ℝ)/((Nat.factorial j:ℝ)*(Nat.factorial (N - j):ℝ)):=by
  have h:=Nat.choose_mul_factorial_mul_factorial hjN.le
  have b8:((N.choose j:ℝ)*(Nat.factorial j:ℝ)*(Nat.factorial (N - j):ℝ))=(Nat.factorial N:ℝ):=by exact_mod_cast h
  have b6:(Nat.factorial j:ℝ)*(Nat.factorial (N - j):ℝ)≠0:=by positivity
  rw[eq_div_iff b6];linarith
 have b9 :
   exp (-(j*log ((j:ℝ)/((N:ℝ)*p))+((N - j:ℕ):ℝ)*log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p)))))=
   (((N:ℝ)*p / (j:ℝ))^j)*(((N:ℝ)*(1 - p)/((N - j:ℕ):ℝ))^(N - j)):=by
  rw[neg_add,exp_add]
  have hA:exp (-(j*log ((j:ℝ)/((N:ℝ)*p))))=((N:ℝ)*p / (j:ℝ))^j:=by
   have c4:-log ((j:ℝ)/((N:ℝ)*p))=log ((N:ℝ)*p / (j:ℝ)):=by
    rw[<-log_inv,inv_div]
   rw[show -(j*log ((j:ℝ)/((N:ℝ)*p)))=(j:ℝ)*(-log ((j:ℝ)/((N:ℝ)*p))) by ring,c4,<-log_pow,exp_log (by positivity)]
  have hB:exp (-(((N - j:ℕ):ℝ)*log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p)))))=((N:ℝ)*(1 - p)/((N - j:ℕ):ℝ))^(N - j):=by
   have c4:-log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p)))=log ((N:ℝ)*(1 - p)/((N - j:ℕ):ℝ)):=by
    rw[<-log_inv,inv_div]
   rw[show -(((N - j:ℕ):ℝ)*log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p))))=((N - j:ℕ):ℝ)*(-log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p)))) by ring,c4,<-log_pow,exp_log (by positivity)]
  rw[hA,hB]
 rw[b9,b7,b4 N a4,b4 j hj0,b4 (N - j) a5]
 have c5:((N:ℝ)/exp 1)^N=((N:ℝ)/exp 1)^j*((N:ℝ)/exp 1)^(N - j):=by
  rw[<-pow_add,Nat.add_sub_cancel' hjN.le]
 rw[c5]
 have c6:sqrt (2*(N:ℝ))=sqrt 2*sqrt (N:ℝ):=
  sqrt_mul (by norm_num) _
 have c7:sqrt (2*(j:ℝ))=sqrt 2*sqrt (j:ℝ):=
  sqrt_mul (by norm_num) _
 have c8:sqrt (2*((N - j:ℕ):ℝ))=sqrt 2*sqrt ((N - j:ℕ):ℝ):=
  sqrt_mul (by norm_num) _
 have c9:sqrt ((N:ℝ)/((j:ℝ)*((N - j:ℕ):ℝ)))=sqrt (N:ℝ)/(sqrt (j:ℝ)*sqrt ((N - j:ℕ):ℝ)):=by
  rw[sqrt_div a6.le,sqrt_mul a7.le]
 rw[c6,c7,c8,c9]
 have d0:Stirling.stirlingSeq j≠0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj0.ne';exact (Stirling.stirlingSeq'_pos k).ne'
 have d1:Stirling.stirlingSeq (N - j)≠0:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero a5.ne';rw[hk];exact (Stirling.stirlingSeq'_pos k).ne'
 have d2:exp 1≠0:=(exp_pos 1).ne';have d3:sqrt 2≠0:=(sqrt_pos.mpr two_pos).ne';have d4:sqrt (j:ℝ)≠0:=(sqrt_pos.mpr a7).ne';have d5:sqrt ((N - j:ℕ):ℝ)≠0:=(sqrt_pos.mpr a8).ne';have d6:(exp 1)^j≠0:=pow_ne_zero j d2;have d7:(exp 1)^(N - j)≠0:=pow_ne_zero (N - j) d2;have d8:(j:ℝ)^j≠0:=pow_ne_zero j a7.ne';have d9:((N - j:ℕ):ℝ)^(N - j)≠0:=pow_ne_zero (N - j) a8.ne';simp only[div_pow,mul_pow];field_simp[d0,d1,d6,d7,d3,d4,d5,d8,d9]
lemma qI {sN sj sNj spi δ:ℝ}
  (hspi:0< spi) (hδ0:0< δ) (hδ:δ<=1/4)
  (hN:spi<=sN/\sN<=(1+δ/4)*spi)
  (hj:spi<=sj/\sj<=(1+δ/4)*spi)
  (hNj:spi<=sNj/\sNj<=(1+δ/4)*spi) :
  |(sN/(sj*sNj))*spi - 1| <=δ:=by
 have a4:0< sj*sNj:=mul_pos (lt_of_lt_of_le hspi hj.1) (lt_of_lt_of_le hspi hNj.1)
 have a5:1 - δ<=(sN/(sj*sNj))*spi:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ a4]
  have a6:sj*sNj<=(1+δ/4)^2*(spi*spi):=by
   have:=mul_le_mul hj.2 hNj.2 (by linarith) (by positivity)
   linarith
  have a7:(1 - δ)*(1+δ/4)^2<=1:=by
   have h1:(1 - δ)*(1+δ/4)^2=1 - δ/2 - 7/16*δ^2 - 1/16*δ^3:=by ring
   have h2:0<=δ/2+7/16*δ^2+1/16*δ^3:=by positivity
   linarith
  calc (1 - δ)*(sj*sNj)
      <=(1 - δ)*((1+δ/4)^2*(spi*spi)):=
        mul_le_mul_of_nonneg_left a6 (by linarith)
    _ =((1 - δ)*(1+δ/4)^2)*(spi*spi):=by ring
    _ <=1*(spi*spi):=mul_le_mul_of_nonneg_right a7 (by positivity)
    _ <=sN*spi:=by rw[one_mul];exact mul_le_mul_of_nonneg_right hN.1 hspi.le
 have a8:(sN/(sj*sNj))*spi<=1+δ:=by
  rw[div_mul_eq_mul_div,div_le_iff₀ a4];have a6:spi*spi<=sj*sNj:=mul_le_mul hj.1 hNj.1 hspi.le (by linarith)
  calc sN*spi
      <=((1+δ/4)*spi)*spi:=mul_le_mul_of_nonneg_right hN.2 hspi.le
    _ <=(1+δ)*(spi*spi):=by
        rw[mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ <=(1+δ)*(sj*sNj):=mul_le_mul_of_nonneg_left a6 (by linarith)
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma qJ {u1 u2 δ:ℝ}
  (hδ0:0< δ) (hδ:δ<=1/4) (h1:|u1| <=δ/4) (h2:|u2| <=δ/4) :
  |1/sqrt ((1+u1)*(1+u2)) - 1| <=δ:=by
 have a4:(1 - δ/4)^2<=(1+u1)*(1+u2):=by
  have ha:1 - δ/4<=1+u1:=by linarith [(abs_le.mp h1).1]
  have hb:1 - δ/4<=1+u2:=by linarith [(abs_le.mp h2).1]
  have:=mul_le_mul ha hb (by linarith [(abs_le.mp h2).1]) (by linarith)
  linarith [sq (1 - δ/4)]
 have a5:(1+u1)*(1+u2)<=(1+δ/4)^2:=by
  have ha:1+u1<=1+δ/4:=by linarith [(abs_le.mp h1).2]
  have hb:1+u2<=1+δ/4:=by linarith [(abs_le.mp h2).2]
  have:=mul_le_mul ha hb (by linarith [(abs_le.mp h2).1]) (by linarith)
  linarith [sq (1+δ/4)]
 have a6:1 - δ/4<=sqrt ((1+u1)*(1+u2)):=by
  rw[<-sqrt_sq (show 0<=1 - δ/4 by linarith)];exact sqrt_le_sqrt a4
 have a7:sqrt ((1+u1)*(1+u2))<=1+δ/4:=by
  rw[<-sqrt_sq (show 0<=1+δ/4 by linarith)];exact sqrt_le_sqrt a5
 have a8:0< sqrt ((1+u1)*(1+u2)):=by linarith
 have a9:1 - δ<=1/sqrt ((1+u1)*(1+u2)):=by
  rw[le_div_iff₀ a8];have hm:=mul_le_mul_of_nonneg_left a7 (show 0<=1 - δ by linarith)
  have hr:(1 - δ)*(1+δ/4)=1 - 3/4*δ - δ^2/4:=by ring
  have hp:0<=3/4*δ+δ^2/4:=by positivity
  linarith
 have b4:1/sqrt ((1+u1)*(1+u2))<=1+δ:=by
  rw[div_le_iff₀ a8];have hm:=mul_le_mul_of_nonneg_left a6 (show 0<=1+δ by linarith)
  have hr:(1+δ)*(1 - δ/4)=1+3/4*δ - δ^2/4:=by ring
  have b5:δ^2<=δ:=by simpa[sq] using mul_le_mul_of_nonneg_left (by linarith:δ<=1) hδ0.le
  linarith
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma qK {y δ:ℝ}
  (hδ0:0< δ) (hδ:δ<=1/4) (hy:|y| <=δ/2) :
  |exp (-y) - 1| <=δ:=by
 have a4:=abs_le.mp hy
 have a5:1 - δ<=exp (-y):=by linarith [add_one_le_exp (-y)]
 have a6:exp (-y)<=1+δ:=by
  have h1:exp (-y)<=exp (δ/2):=exp_le_exp.mpr (by linarith)
  have h2:exp (δ/2)<=(1 - δ/2)⁻¹:=by
   rw[le_inv_comm₀ (exp_pos _) (by linarith),<-exp_neg];linarith [add_one_le_exp (-(δ/2))]
  have h3:(1 - δ/2)⁻¹<=1+δ:=by
   rw[inv_le_iff_one_le_mul₀ (by linarith)]
   have hr:(1+δ)*(1 - δ/2)=1+δ/2 - δ^2/2:=by ring
   have a7:δ^2<=δ:=by simpa[sq] using mul_le_mul_of_nonneg_left (by linarith:δ<=1) hδ0.le
   linarith
  exact h1.trans (h2.trans h3)
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma qL {a1 a2 a3 δ ε:ℝ}
  (hδ:δ<=1/4) (hδε:δ<=ε/16)
  (h1:|a1 - 1| <=δ) (h2:|a2 - 1| <=δ) (h3:|a3 - 1| <=δ) :
  |a1*a2*a3 - 1| <=ε:=by
 have a4:|a1| <=2:=by have:=abs_le.mp h1;exact abs_le.mpr ⟨by linarith,by linarith⟩
 have a5:|a2| <=2:=by have:=abs_le.mp h2;exact abs_le.mpr ⟨by linarith,by linarith⟩
 have a6:a1*a2*a3 - 1=a1*a2*(a3 - 1)+a1*(a2 - 1)+(a1 - 1):=by ring
 rw[a6]
 have t1:|a1*a2*(a3 - 1)| <=4*δ:=by
  rw[abs_mul,abs_mul]
  have:=mul_le_mul (mul_le_mul a4 a5 (abs_nonneg _) zero_le_two) h3 (abs_nonneg _) (by norm_num)
  linarith
 have t2:|a1*(a2 - 1)| <=2*δ:=by
  rw[abs_mul];exact mul_le_mul a4 h2 (abs_nonneg _) zero_le_two
 have a7:=abs_add_le (a1*a2*(a3 - 1)+a1*(a2 - 1)) (a1 - 1);have a8:=abs_add_le (a1*a2*(a3 - 1)) (a1*(a2 - 1));have hδ0:0<=δ:=(abs_nonneg _).trans h1;linarith
lemma qM {p M ε:ℝ} (hp0:0< p) (hp1:p< 1) (hM:0< M) (hε:0< ε) :
  ∃ N₀:ℕ,0< N₀/\∀ N ≥ N₀,∀ j∈range (N+1),
   let v:=p*(1 - p)
   let x:=((j:ℝ) - (N:ℝ)*p)/sqrt (v*(N:ℝ))
   |x| <=M->
   |((N.choose j:ℝ)*p^j*(1 - p)^(N - j)) - (1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x| <=ε/sqrt (v*(N:ℝ)):=by
 let v:=p*(1 - p)
 have a4:0< 1 - p:=sub_pos.mpr hp1;have hv:0< v:=mul_pos hp0 a4
 let q:=min p (1 - p)
 have hq:0< q:=lt_min hp0 a4
 let δ:=min (ε/16) (1/4)
 have hδ:0< δ:=lt_min (by positivity) (by norm_num);have hδ_le:δ<=1/4:=min_le_right _ _;have hδ_ε:δ<=ε/16:=min_le_left _ _;have a5:=Stirling.tendsto_stirlingSeq_sqrt_pi;have a6:0< sqrt Real.pi:=sqrt_pos.mpr pi_pos;rcases (Metric.tendsto_atTop.mp a5) ((δ/4)*sqrt Real.pi) (by positivity) with ⟨Ks,hKs⟩
 have a7:∀ k ≥ Ks,|Stirling.stirlingSeq k - sqrt Real.pi| < (δ/4)*sqrt Real.pi:=
  fun k hk=>by simpa[Real.dist_eq] using hKs k hk
 let C1:ℝ:=max (4*M/(q*δ)) (8*M^3/(q^2*δ))
 let C2:ℝ:=max (C1^2) (2*((Ks:ℝ)+2)/q)
 obtain ⟨N₀,hN₀⟩:=exists_nat_gt (max C2 4)
 refine ⟨N₀,by
  have:(4:ℝ)< N₀:=lt_of_le_of_lt (le_max_right _ _) hN₀
  exact_mod_cast (by linarith:(0:ℝ)< N₀),fun N hN j hj=>?_⟩
 intro v' x hxM
 change |((N.choose j:ℝ)*p^j*(1 - p)^(N - j)) - (1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x| <=ε/sqrt (v*(N:ℝ))
 have a8:max C2 4< (N:ℝ):=lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
 have a9:(0:ℝ)< N:=by linarith [le_max_right C2 4]
 have b4:C2< (N:ℝ):=lt_of_le_of_lt (le_max_left _ _) a8;have b5:0< C1:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
 have b6:C1< sqrt (N:ℝ):=by
  have h1:C1^2< (N:ℝ):=lt_of_le_of_lt (le_max_left _ _) b4;rw[<-sqrt_sq b5.le];exact sqrt_lt_sqrt (sq_nonneg C1) h1
 have b7:2*((Ks:ℝ)+2)/q< (N:ℝ):=lt_of_le_of_lt (le_max_right _ _) b4;have b8:0< v*(N:ℝ):=mul_pos hv a9;have b9:0< sqrt (v*(N:ℝ)):=sqrt_pos.mpr b8
 let u1:ℝ:=((j:ℝ) - (N:ℝ)*p)/((N:ℝ)*p)
 let u2:ℝ:=-(((j:ℝ) - (N:ℝ)*p)/((N:ℝ)*(1 - p)))
 have c4:|(j:ℝ) - (N:ℝ)*p| <=M*sqrt (v*(N:ℝ)):=by
  have h1:|(j:ℝ) - (N:ℝ)*p| / sqrt (v*(N:ℝ))<=M:=by
   rw[<-abs_of_pos b9,<-abs_div];exact hxM
  exact (div_le_iff₀ b9).mp h1
 have c5:v<=1:=mul_le_one₀ hp1.le a4.le (by linarith)
 have c6:sqrt (v*(N:ℝ))<=sqrt (N:ℝ):=
  sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_right c5 a9.le)
 have c7:|u1| <=δ/4:=by
  have h1:|u1| =|(j:ℝ) - (N:ℝ)*p| / ((N:ℝ)*p):=by
   dsimp[u1];rw[abs_div,abs_of_pos (mul_pos a9 hp0)]
  rw[h1,div_le_iff₀ (mul_pos a9 hp0)];have c8:q<=p:=min_le_left _ _;have c9:4*M/(q*δ)<=C1:=le_max_left _ _
  have d0:M<=(δ/4)*q*sqrt (N:ℝ):=by
   have h2:4*M/(q*δ)<=sqrt (N:ℝ):=le_trans c9 b6.le;have h3:=(div_le_iff₀ (mul_pos hq hδ)).mp h2;linarith
  calc |(j:ℝ) - (N:ℝ)*p|
      <=M*sqrt (v*(N:ℝ)):=c4
    _ <=((δ/4)*q*sqrt (N:ℝ))*sqrt (N:ℝ):=
        mul_le_mul d0 c6 (sqrt_nonneg _) (by positivity)
    _ =(δ/4)*(q*(N:ℝ)):=by rw[mul_assoc,mul_assoc,mul_self_sqrt a9.le]
    _ <=(δ/4)*((N:ℝ)*p):=by
        have:q*(N:ℝ)<=(N:ℝ)*p:=by
          rw[mul_comm (N:ℝ) p];exact mul_le_mul_of_nonneg_right c8 a9.le
        exact mul_le_mul_of_nonneg_left this (by positivity)
 have d1:|u2| <=δ/4:=by
  have h1:|u2| =|(j:ℝ) - (N:ℝ)*p| / ((N:ℝ)*(1 - p)):=by
   dsimp[u2];rw[abs_neg,abs_div,abs_of_pos (mul_pos a9 a4)]
  rw[h1,div_le_iff₀ (mul_pos a9 a4)];have d2:q<=1 - p:=min_le_right _ _;have c9:4*M/(q*δ)<=C1:=le_max_left _ _
  have d0:M<=(δ/4)*q*sqrt (N:ℝ):=by
   have h2:4*M/(q*δ)<=sqrt (N:ℝ):=le_trans c9 b6.le;have h3:=(div_le_iff₀ (mul_pos hq hδ)).mp h2;linarith
  calc |(j:ℝ) - (N:ℝ)*p|
      <=M*sqrt (v*(N:ℝ)):=c4
    _ <=((δ/4)*q*sqrt (N:ℝ))*sqrt (N:ℝ):=
        mul_le_mul d0 c6 (sqrt_nonneg _) (by positivity)
    _ =(δ/4)*(q*(N:ℝ)):=by rw[mul_assoc,mul_assoc,mul_self_sqrt a9.le]
    _ <=(δ/4)*((N:ℝ)*(1 - p)):=by
        have:q*(N:ℝ)<=(N:ℝ)*(1 - p):=by
          rw[mul_comm (N:ℝ) (1 - p)];exact mul_le_mul_of_nonneg_right d2 a9.le
        exact mul_le_mul_of_nonneg_left this (by positivity)
 have d3:|u1| <=1/2:=by linarith
 have d4:|u2| <=1/2:=by linarith
 have d5:(j:ℝ)=(N:ℝ)*p*(1+u1):=by
  dsimp[u1];field_simp[a9.ne',hp0.ne'];ring
 have d6:j<=N:=Nat.lt_succ_iff.mp (mem_range.mp hj)
 have d7:((N - j:ℕ):ℝ)=(N:ℝ)*(1 - p)*(1+u2):=by
  rw[Nat.cast_sub d6];dsimp[u2];field_simp[a9.ne',a4.ne'];ring
 have d8:1/2<=1+u1:=by linarith [(abs_le.mp d3).1]
 have d9:1/2<=1+u2:=by linarith [(abs_le.mp d4).1]
 have e3:2*((Ks:ℝ)+2)< q*(N:ℝ):=by
  have:=(div_lt_iff₀ hq).mp b7;linarith
 have e4:Ks<=j:=by
  have h1:(Ks:ℝ)+2< (j:ℝ):=by
   rw[d5]
   have e5:q*(N:ℝ)<=(N:ℝ)*p:=by
    rw[mul_comm (N:ℝ) p];exact mul_le_mul_of_nonneg_right (min_le_left _ _) a9.le
   have e6:(N:ℝ)*p*(1/2)<=(N:ℝ)*p*(1+u1):=
    mul_le_mul_of_nonneg_left d8 (mul_pos a9 hp0).le
   linarith
  exact_mod_cast (by linarith:(Ks:ℝ)<=(j:ℝ))
 have e7:Ks<=N - j:=by
  have h1:(Ks:ℝ)+2< ((N - j:ℕ):ℝ):=by
   rw[d7]
   have e5:q*(N:ℝ)<=(N:ℝ)*(1 - p):=by
    rw[mul_comm (N:ℝ) (1 - p)];exact mul_le_mul_of_nonneg_right (min_le_right _ _) a9.le
   have e6:(N:ℝ)*(1 - p)*(1/2)<=(N:ℝ)*(1 - p)*(1+u2):=
    mul_le_mul_of_nonneg_left d9 (mul_pos a9 a4).le
   linarith
  exact_mod_cast (by linarith:(Ks:ℝ)<=((N - j:ℕ):ℝ))
 have e8:0< j:=by
  have h1:(0:ℝ)< (j:ℝ):=by rw[d5];positivity
  exact_mod_cast h1
 have e9:j< N:=by
  have h1:(0:ℝ)< ((N - j:ℕ):ℝ):=by rw[d7];positivity
  have h2:0< N - j:=by exact_mod_cast h1
  omega
 have f3:Ks<=N:=le_trans e4 e9.le
 let F1:=Stirling.stirlingSeq N/(Stirling.stirlingSeq j*Stirling.stirlingSeq (N - j))
 have f4:∀ k:ℕ,0< k->Ks<=k->sqrt Real.pi<=Stirling.stirlingSeq k/\Stirling.stirlingSeq k<=(1+δ/4)*sqrt Real.pi:=by
  intro k hk0 hkk;refine ⟨Stirling.sqrt_pi_le_stirlingSeq hk0.ne',?_⟩
  have:=(abs_lt.mp (a7 k hkk)).2
  linarith
 have f5:=f4 N (lt_trans e8 e9) f3;have f6:=f4 j e8 e4;have f7:=f4 (N - j) (Nat.sub_pos_of_lt e9) e7
 have f8:|F1*sqrt Real.pi - 1| <=δ:=
  qI a6 hδ hδ_le f5 f6 f7
 let F2:=1/sqrt ((1+u1)*(1+u2))
 have f9:sqrt ((N:ℝ)/((j:ℝ)*((N - j:ℕ):ℝ)))=(1/sqrt (v*(N:ℝ)))*F2:=by
  have g0:0< (1+u1)*(1+u2):=by positivity
  rw[d5,d7]
  have g1:(N:ℝ)/((N:ℝ)*p*(1+u1)*((N:ℝ)*(1 - p)*(1+u2)))=1/((v*(N:ℝ))*((1+u1)*(1+u2))):=by
   dsimp[v];field_simp[a9.ne',hp0.ne',a4.ne',g0.ne']
  rw[g1,sqrt_div zero_le_one,sqrt_one,sqrt_mul b8.le];dsimp[F2];ring
 have g2:|F2 - 1| <=δ:=
  qJ hδ hδ_le c7 d1
 let g3:=(j:ℝ)*log ((j:ℝ)/((N:ℝ)*p))+((N - j:ℕ):ℝ)*log (((N - j:ℕ):ℝ)/((N:ℝ)*(1 - p)))
 have g4:|g3 - x^2/2| <=δ/2:=by
  have g5:g3=(N:ℝ)*p*((1+u1)*log (1+u1))+(N:ℝ)*(1 - p)*((1+u2)*log (1+u2)):=by
   dsimp[g3];rw[d5,d7]
   have h1:(N:ℝ)*p*(1+u1)/((N:ℝ)*p)=1+u1:=by
    field_simp[a9.ne',hp0.ne']
   have h2:(N:ℝ)*(1 - p)*(1+u2)/((N:ℝ)*(1 - p))=1+u2:=by
    field_simp[a9.ne',a4.ne']
   rw[h1,h2];ring
  have g6:(N:ℝ)*p*(u1+u1^2/2)+(N:ℝ)*(1 - p)*(u2+u2^2/2)=x^2/2:=by
   have g7:x^2=((j:ℝ) - (N:ℝ)*p)^2/(p*(1 - p)*(N:ℝ)):=by
    dsimp[x,v'];rw[div_pow,sq_sqrt (show 0<=p*(1 - p)*(N:ℝ) by positivity)]
   rw[g7];dsimp[u1,u2];field_simp[a9.ne',hp0.ne',a4.ne'];ring
  have g8:g3 - x^2/2=(N:ℝ)*p*((1+u1)*log (1+u1) - u1 - u1^2/2)+(N:ℝ)*(1 - p)*((1+u2)*log (1+u2) - u2 - u2^2/2):=by
   rw[g5,<-g6];ring
  have g9:=qA d3;have h8:=qA d4
  have h9:(N:ℝ)*p*(2*|u1| ^3)+(N:ℝ)*(1 - p)*(2*|u2| ^3)<=δ/2:=by
   have j3:8*M^3/(q^2*δ)<=C1:=le_max_right _ _
   have j4:(N:ℝ)*p*|u1| ^3<=M^3/(q^2*sqrt (N:ℝ)):=by
    have h1:|u1| =|(j:ℝ) - (N:ℝ)*p| / ((N:ℝ)*p):=by
     dsimp[u1];rw[abs_div,abs_of_pos (mul_pos a9 hp0)]
    have j5:|u1| <=M/(p*sqrt (N:ℝ)):=by
     rw[h1,div_le_div_iff₀ (mul_pos a9 hp0) (mul_pos hp0 (sqrt_pos.mpr a9))]
     calc |(j:ℝ) - (N:ℝ)*p| *(p*sqrt (N:ℝ))
         <=(M*sqrt (N:ℝ))*(p*sqrt (N:ℝ)):=
           mul_le_mul_of_nonneg_right (c4.trans (mul_le_mul_of_nonneg_left c6 hM.le))
             (by positivity)
       _ =M*((N:ℝ)*p):=by
           rw[mul_assoc,mul_left_comm (sqrt (N:ℝ)),mul_self_sqrt a9.le];ring
    have h3:(N:ℝ)*p*|u1| ^3<=(N:ℝ)*p*(M/(p*sqrt (N:ℝ)))^3:=
     mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) j5 3) (by positivity)
    have j6:(N:ℝ)*p*(M/(p*sqrt (N:ℝ)))^3=M^3/(p^2*sqrt (N:ℝ)):=by
     rw[div_pow,mul_pow,pow_succ (sqrt (N:ℝ)) 2,sq_sqrt a9.le];have j7:sqrt (N:ℝ)≠0:=(sqrt_pos.mpr a9).ne';field_simp[a9.ne',hp0.ne',j7]
    have j8:q^2*sqrt (N:ℝ)<=p^2*sqrt (N:ℝ):=by
     have:q^2<=p^2:=pow_le_pow_left₀ hq.le (min_le_left _ _) 2
     exact mul_le_mul_of_nonneg_right this (sqrt_nonneg _)
    exact h3.trans (j6.le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) j8))
   have j9:(N:ℝ)*(1 - p)*|u2| ^3<=M^3/(q^2*sqrt (N:ℝ)):=by
    have h1:|u2| =|(j:ℝ) - (N:ℝ)*p| / ((N:ℝ)*(1 - p)):=by
     dsimp[u2];rw[abs_neg,abs_div,abs_of_pos (mul_pos a9 a4)]
    have j5:|u2| <=M/((1 - p)*sqrt (N:ℝ)):=by
     rw[h1,div_le_div_iff₀ (mul_pos a9 a4) (mul_pos a4 (sqrt_pos.mpr a9))]
     calc |(j:ℝ) - (N:ℝ)*p| *((1 - p)*sqrt (N:ℝ))
         <=(M*sqrt (N:ℝ))*((1 - p)*sqrt (N:ℝ)):=
           mul_le_mul_of_nonneg_right (c4.trans (mul_le_mul_of_nonneg_left c6 hM.le))
             (by positivity)
       _ =M*((N:ℝ)*(1 - p)):=by
           rw[mul_assoc,mul_left_comm (sqrt (N:ℝ)),mul_self_sqrt a9.le];ring
    have h3:(N:ℝ)*(1 - p)*|u2| ^3<=(N:ℝ)*(1 - p)*(M/((1 - p)*sqrt (N:ℝ)))^3:=
     mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) j5 3) (by positivity)
    have j6:(N:ℝ)*(1 - p)*(M/((1 - p)*sqrt (N:ℝ)))^3=M^3/((1 - p)^2*sqrt (N:ℝ)):=by
     rw[div_pow,mul_pow,pow_succ (sqrt (N:ℝ)) 2,sq_sqrt a9.le];have j7:sqrt (N:ℝ)≠0:=(sqrt_pos.mpr a9).ne';field_simp[a9.ne',a4.ne',j7]
    have j8:q^2*sqrt (N:ℝ)<=(1 - p)^2*sqrt (N:ℝ):=by
     have:q^2<=(1 - p)^2:=pow_le_pow_left₀ hq.le (min_le_right _ _) 2
     exact mul_le_mul_of_nonneg_right this (sqrt_nonneg _)
    exact h3.trans (j6.le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) j8))
   have k0:4*M^3/(q^2*sqrt (N:ℝ))<=δ/2:=by
    have h1:8*M^3/(q^2*δ)<=sqrt (N:ℝ):=le_trans j3 b6.le;have h2:=(div_le_iff₀ (show 0< q^2*δ by positivity)).mp h1;rw[div_le_iff₀ (show 0< q^2*sqrt (N:ℝ) by positivity)];linarith
   have k3:(N:ℝ)*p*(2*|u1| ^3)=2*((N:ℝ)*p*|u1| ^3):=by ring
   have k4:(N:ℝ)*(1 - p)*(2*|u2| ^3)=2*((N:ℝ)*(1 - p)*|u2| ^3):=by ring
   have k5:4*M^3/(q^2*sqrt (N:ℝ))=4*(M^3/(q^2*sqrt (N:ℝ))):=by ring
   linarith
  calc |g3 - x^2/2|
      <=|(N:ℝ)*p*((1+u1)*log (1+u1) - u1 - u1^2/2)| +
        |(N:ℝ)*(1 - p)*((1+u2)*log (1+u2) - u2 - u2^2/2)|:=by
          rw[g8];exact abs_add_le _ _
    _ =(N:ℝ)*p*|(1+u1)*log (1+u1) - u1 - u1^2/2| +
        (N:ℝ)*(1 - p)*|(1+u2)*log (1+u2) - u2 - u2^2/2|:=by
          rw[abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos a9,abs_of_pos hp0,abs_of_pos a4]
    _ <=(N:ℝ)*p*(2*|u1| ^3)+(N:ℝ)*(1 - p)*(2*|u2| ^3):=
          add_le_add
            (mul_le_mul_of_nonneg_left g9 (mul_pos a9 hp0).le)
            (mul_le_mul_of_nonneg_left h8 (mul_pos a9 a4).le)
    _ <=δ/2:=h9
 let F3:=exp (-(g3 - x^2/2))
 have k6:|F3 - 1| <=δ:=qK hδ hδ_le g4
 have k7:((N.choose j:ℝ)*p^j*(1 - p)^(N - j))=(1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x*((F1*sqrt Real.pi)*F2*F3):=by
  rw[qH hp0 hp1 e8 e9,f9,qv]
  have k8:exp (-g3)=exp (-x^2/2)*F3:=by
   dsimp[F3];rw[<-exp_add];congr 1;ring
  change F1*(1/sqrt 2)*(1/sqrt (v*(N:ℝ))*F2)*exp (-g3)=_;rw[k8,sqrt_mul zero_le_two];have k9:sqrt 2≠0:=(sqrt_pos.mpr two_pos).ne';field_simp[a6.ne',k9,b9.ne']
 rw[k7]
 have l0:|(F1*sqrt Real.pi)*F2*F3 - 1| <=ε:=
  qL hδ_le hδ_ε f8 g2 k6
 have l1:(1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x*((F1*sqrt Real.pi)*F2*F3) - (1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x=(1/sqrt (v*(N:ℝ)))*gaussianPDFReal 0 1 x*((F1*sqrt Real.pi)*F2*F3 - 1):=by ring
 rw[l1,abs_mul,abs_mul,abs_of_pos (by positivity:0< 1/sqrt (v*(N:ℝ))),abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
 calc 1/sqrt (v*(N:ℝ))*gaussianPDFReal 0 1 x*
       |F1*sqrt Real.pi*F2*F3 - 1|
     <=1/sqrt (v*(N:ℝ))*1*ε:=by
       have h1:1/sqrt (v*(N:ℝ))*gaussianPDFReal 0 1 x<=1/sqrt (v*(N:ℝ))*1:=
         mul_le_mul_of_nonneg_left (qw x) (by positivity)
       exact mul_le_mul h1 l0 (abs_nonneg _) (by positivity)
   _ =ε/sqrt (v*(N:ℝ)):=by ring
lemma qN {a b:ℝ} (hab:a<=b) {p:ℝ} (hp0:0< p) (hp1:p< 1)
  {N:ℕ} (hN:0< N)
  (ha_ge:(-(N:ℝ)*p)/sqrt (p*(1 - p)*(N:ℝ))<=a)
  (hb_le:((N:ℝ) - (N:ℝ)*p)/sqrt (p*(1 - p)*(N:ℝ)) ≥ b) :
  let h:=1/sqrt (p*(1 - p)*(N:ℝ))
  let x:ℕ->ℝ:=fun j=>((j:ℝ) - (N:ℝ)*p)*h
  |(∑ j∈(range (N+1)).filter (fun j=>a<=x j/\x j<=b),h*gaussianPDFReal 0 1 (x j)) - ∫ t in a..b,gaussianPDFReal 0 1 t| <=(b - a+3)*h:=by
 intro h x;have hv:0< p*(1 - p):=mul_pos hp0 (sub_pos.mpr hp1);have a4:(0:ℝ)< N:=Nat.cast_pos.mpr hN;have a5:0< sqrt (p*(1 - p)*(N:ℝ)):=sqrt_pos.mpr (mul_pos hv a4)
 have a6:0< h:=by positivity
 have a7:∀ j:ℕ,x (j+1)=x j+h:=fun j=>by
  dsimp[x];push_cast;ring
 have a8:StrictMono x:=strictMono_nat_of_lt_succ fun j=>by
  rw[a7 j];linarith
 have a9:x 0<=a:=by
  dsimp[x,h];simpa[div_eq_mul_inv] using ha_ge
 have b4:b<=x N:=by
  dsimp[x,h];simpa[div_eq_mul_inv] using hb_le
 let F:=(range (N+1)).filter (fun j=>a<=x j/\x j<=b)
 have b5:Continuous (gaussianPDFReal 0 1):=by
  rw[show gaussianPDFReal 0 1=fun x=>(sqrt (2*Real.pi))⁻¹*exp (-x^2/2) from
   funext qv]
  fun_prop
 by_cases hFe:F.Nonempty
 ·let j1:=F.min' hFe
  let j2:=F.max' hFe
  have b6:j1∈F:=min'_mem F hFe;have b7:j2∈F:=max'_mem F hFe;have b8:j1<=j2:=min'_le F j2 b7
  have b9:F=Finset.Icc j1 j2:=by
   ext j;simp only[mem_Icc];constructor
   ·intro hj
    exact ⟨min'_le F j hj,Finset.le_max' F j hj⟩
   ·intro ⟨h1,h2⟩
    have c4:j2< N+1:=mem_range.mp (mem_filter.mp b7).1;have c5:a<=x j1:=(mem_filter.mp b6).2.1;have c6:x j2<=b:=(mem_filter.mp b7).2.2
    refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt h2 c4),le_trans c5 (a8.monotone h1),le_trans (a8.monotone h2) c6⟩
  have c7:a<=x j1/\x j1<=a+h:=by
   refine ⟨(mem_filter.mp b6).2.1,?_⟩;rcases Nat.eq_zero_or_pos j1 with h0 | hpos
   ·rw[h0];linarith
   ·have c8:j1 - 1 ∉ F:=fun hm=>by
     have:=min'_le F (j1 - 1) hm;omega
    have c9:j1 - 1∈range (N+1):=by
     have:=mem_range.mp (mem_filter.mp b6).1
     exact mem_range.mpr (by omega)
    have d0:x (j1 - 1)<=b:=
     le_trans (a8.monotone (Nat.sub_le j1 1)) (mem_filter.mp b6).2.2
    have d1:x (j1 - 1)< a:=by
     by_contra hge
     push Not at hge;exact c8 (mem_filter.mpr ⟨c9,hge,d0⟩)
    have d2:=a7 (j1 - 1);rw[Nat.sub_add_cancel hpos] at d2;linarith
  have d3:b - h<=x j2/\x j2<=b:=by
   refine ⟨?_,(mem_filter.mp b7).2.2⟩;have d4:j2<=N:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp b7).1);rcases eq_or_lt_of_le d4 with hEq | hlt
   ·rw[hEq];linarith
   ·have d5:j2+1 ∉ F:=fun hm=>by
     have:=Finset.le_max' F (j2+1) hm;omega
    have d6:j2+1∈range (N+1):=mem_range.mpr (by omega)
    have d7:a<=x (j2+1):=
     le_trans (mem_filter.mp b7).2.1 (a8.monotone (Nat.le_succ j2))
    have d8:b< x (j2+1):=by
     by_contra g5
     push Not at g5;exact d5 (mem_filter.mpr ⟨d6,d7,g5⟩)
    rw[a7 j2] at d8;linarith
  have d9:(∫ t in a..b,gaussianPDFReal 0 1 t)=(∫ t in a..(x j1),gaussianPDFReal 0 1 t)+(∑ j∈Finset.Ico j1 j2,∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t)+(∫ t in (x j2)..b,gaussianPDFReal 0 1 t):=by
   have e3:(∫ t in (x j1)..(x j2),gaussianPDFReal 0 1 t)=∑ j∈Finset.Ico j1 j2,∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t:=by
    symm
    exact sum_integral_adjacent_intervals_Ico b8
     fun j _=>b5.intervalIntegrable _ _
   rw[<-e3,integral_add_adjacent_intervals (b5.intervalIntegrable _ _)
     (b5.intervalIntegrable _ _),
    integral_add_adjacent_intervals (b5.intervalIntegrable _ _)
     (b5.intervalIntegrable _ _)]
  have e4:(∑ j∈F,h*gaussianPDFReal 0 1 (x j))=(∑ j∈Finset.Ico j1 j2,h*gaussianPDFReal 0 1 (x j))+h*gaussianPDFReal 0 1 (x j2):=by
   rw[b9,<-Ico_insert_right b8,sum_insert (by simp),add_comm]
  have e5:∀ j∈Finset.Ico j1 j2,
    |h*gaussianPDFReal 0 1 (x j) - ∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t| <=h^2:=by
   intro j _
   have e6:x j<=x (j+1):=by rw[a7 j];linarith
   have e7:h*gaussianPDFReal 0 1 (x j)=∫ _t in (x j)..(x (j+1)),gaussianPDFReal 0 1 (x j):=by
    rw[integral_const,a7 j,add_sub_cancel_left,smul_eq_mul]
   rw[e7,<-integral_sub intervalIntegrable_const (b5.intervalIntegrable _ _)]
   calc |∫ t in (x j)..(x (j+1)),
         (gaussianPDFReal 0 1 (x j) - gaussianPDFReal 0 1 t)|
       <=∫ t in (x j)..(x (j+1)),
           |gaussianPDFReal 0 1 (x j) - gaussianPDFReal 0 1 t|:=
         abs_integral_le_integral_abs e6
     _ <=∫ _t in (x j)..(x (j+1)),h:=by
         refine integral_mono_on e6
           ((continuous_const.sub b5).abs.intervalIntegrable _ _)
           intervalIntegrable_const fun t ht=>?_
         calc |gaussianPDFReal 0 1 (x j) - gaussianPDFReal 0 1 t|
             <=|x j - t|:=qz _ _
           _ <=h:=by
               rw[abs_le];rw[a7 j] at ht;exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
     _ =h^2:=by rw[integral_const,a7 j,add_sub_cancel_left,
         smul_eq_mul,sq]
  have e8:((Finset.Ico j1 j2).card:ℝ)*h<=b - a:=by
   rw[Nat.card_Ico,Nat.cast_sub b8]
   have e9:x j2 - x j1=((j2:ℝ) - (j1:ℝ))*h:=by dsimp[x];ring
   linarith [c7.1,d3.2]
  have f3:|∫ t in a..(x j1),gaussianPDFReal 0 1 t| <=h:=by
   rw[abs_of_nonneg (integral_nonneg c7.1
    fun t _=>gaussianPDFReal_nonneg 0 1 t)]
   calc ∫ t in a..(x j1),gaussianPDFReal 0 1 t
       <=∫ _t in a..(x j1),(1:ℝ):=integral_mono_on c7.1
         (b5.intervalIntegrable _ _) intervalIntegrable_const
         fun t _=>qw t
     _ =x j1 - a:=by simp
     _ <=h:=by linarith [c7.2]
  have f4:|∫ t in (x j2)..b,gaussianPDFReal 0 1 t| <=h:=by
   rw[abs_of_nonneg (integral_nonneg d3.2
    fun t _=>gaussianPDFReal_nonneg 0 1 t)]
   calc ∫ t in (x j2)..b,gaussianPDFReal 0 1 t
       <=∫ _t in (x j2)..b,(1:ℝ):=integral_mono_on d3.2
         (b5.intervalIntegrable _ _) intervalIntegrable_const
         fun t _=>qw t
     _ =b - x j2:=by simp
     _ <=h:=by linarith [d3.1]
  have f5:|h*gaussianPDFReal 0 1 (x j2)| <=h:=by
   rw[abs_mul,abs_of_pos a6,abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
   have f6:=qw (x j2);simpa using mul_le_mul_of_nonneg_left f6 a6.le
  rw[e4,d9]
  have f7:((∑ j∈Finset.Ico j1 j2,h*gaussianPDFReal 0 1 (x j))+h*gaussianPDFReal 0 1 (x j2)) - ((∫ t in a..(x j1),gaussianPDFReal 0 1 t)+(∑ j∈Finset.Ico j1 j2,∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t)+(∫ t in (x j2)..b,gaussianPDFReal 0 1 t))=(∑ j∈Finset.Ico j1 j2,(h*gaussianPDFReal 0 1 (x j) - ∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t))+h*gaussianPDFReal 0 1 (x j2) - (∫ t in a..(x j1),gaussianPDFReal 0 1 t) - (∫ t in (x j2)..b,gaussianPDFReal 0 1 t):=by
   rw[sum_sub_distrib];ring
  rw[f7]
  have f8:|∑ j∈Finset.Ico j1 j2,(h*gaussianPDFReal 0 1 (x j) - ∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t)| <=(b - a)*h:=by
   calc |∑ j∈Finset.Ico j1 j2,(h*gaussianPDFReal 0 1 (x j) -
           ∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t)|
       <=∑ j∈Finset.Ico j1 j2,|h*gaussianPDFReal 0 1 (x j) - ∫ t in (x j)..(x (j+1)),gaussianPDFReal 0 1 t|:=
         abs_sum_le_sum_abs _ _
     _ <=∑ _j∈Finset.Ico j1 j2,h^2:=sum_le_sum e5
     _ =((Finset.Ico j1 j2).card:ℝ)*h^2:=by rw[sum_const,nsmul_eq_mul]
     _ =(((Finset.Ico j1 j2).card:ℝ)*h)*h:=by ring
     _ <=(b - a)*h:=mul_le_mul_of_nonneg_right e8 a6.le
  have f9:∀ u1 u2 u3 u4:ℝ,|u1+u2 - u3 - u4| <=|u1| +|u2| +|u3| +|u4|:=by
   intro u1 u2 u3 u4
   calc |u1+u2 - u3 - u4|
       <=|u1+u2 - u3| +|u4|:=abs_sub _ _
     _ <=|u1+u2| +|u3| +|u4|:=by linarith [abs_sub (u1+u2) u3]
     _ <=|u1| +|u2| +|u3| +|u4|:=by linarith [abs_add_le u1 u2]
  exact (f9 _ _ _ _).trans (by linarith [f8,f3,f4,f5])
 ·rw[Finset.not_nonempty_iff_eq_empty] at hFe
  change |(∑ j∈F,h*gaussianPDFReal 0 1 (x j)) - ∫ t in a..b,gaussianPDFReal 0 1 t| <=(b - a+3)*h
  rw[hFe,sum_empty,zero_sub,abs_neg]
  have g0:b - a<=h:=by
   by_contra hgt
   push Not at hgt
   let G:=(range (N+1)).filter (fun j=>x j< a)
   have g1:G.Nonempty:=by
    rcases eq_or_lt_of_le a9 with hEq | hlt
    ·exfalso
     have:0∈F:=mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos N),hEq.ge,hEq.le.trans hab⟩
     rw[hFe] at this;exact Finset.notMem_empty _ this
    ·exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos N),hlt⟩⟩
   let j0:=G.max' g1
   have g2:=max'_mem G g1;have g3:x j0< a:=(mem_filter.mp g2).2
   have g4:j0< N:=by
    have g5:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp g2).1);rcases eq_or_lt_of_le g5 with hEq | hlt
    ·exfalso;dsimp only[j0] at g3;rw[hEq] at g3;linarith
    ·exact hlt
   have g6:a<=x (j0+1):=by
    by_contra hlt
    push Not at hlt;have hm:j0+1∈G:=mem_filter.mpr ⟨mem_range.mpr (by omega),hlt⟩
    have:=Finset.le_max' G (j0+1) hm;omega
   have g7:x (j0+1)<=b:=by rw[a7 j0];linarith
   have g8:j0+1∈F:=
    mem_filter.mpr ⟨mem_range.mpr (by omega),g6,g7⟩
   rw[hFe] at g8;exact Finset.notMem_empty _ g8
  rw[abs_of_nonneg (integral_nonneg hab
   fun t _=>gaussianPDFReal_nonneg 0 1 t)]
  calc ∫ t in a..b,gaussianPDFReal 0 1 t
      <=∫ _t in a..b,(1:ℝ):=integral_mono_on hab
        (b5.intervalIntegrable _ _) intervalIntegrable_const
        fun t _=>qw t
    _ =b - a:=by rw[integral_const,smul_eq_mul,mul_one]
    _ <=(b - a+3)*h:=by
        have h1:0<=(b - a)*h:=mul_nonneg (sub_nonneg.mpr hab) a6.le;linarith
lemma qO {p:ℝ} (hp0:0< p) (hp1:p< 1)
  (m n:ℕ->ℕ) (hmn:Tendsto (fun k=>m k*n k) atTop atTop) (t:ℝ) :
  Tendsto (fun k=>eventProb p (fun a:Sample (m k) (n k)=>
   q7 p a / sqrt (p*(1 - p)*((m k*n k:ℕ):ℝ))<=t))
   atTop (nhds (qr t)):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1);rw[Metric.tendsto_atTop];intro ε hε;have a4:=(Metric.tendsto_atTop.mp qy) (ε/4) (by positivity);rcases a4 with ⟨K1,hK1⟩;obtain ⟨K2,hK2⟩:=exists_nat_gt (max (max (|t| +1) (2/sqrt ε)) 1)
 let M:ℝ:=((max K1 K2:ℕ):ℝ)
 have a5:K1<=max K1 K2:=le_max_left _ _
 have a6:max (max (|t| +1) (2/sqrt ε)) 1< M:=
  lt_of_lt_of_le hK2 (Nat.cast_le.mpr (le_max_right _ _))
 have a7:0< M:=by linarith [le_max_right (max (|t| +1) (2/sqrt ε)) 1]
 have a8:-M<=t:=by
  have:|t| +1< M:=lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) a6
  linarith [neg_abs_le t]
 have a9:t<=M:=by
  have:|t| +1< M:=lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) a6
  linarith [le_abs_self t]
 have b4:1/M^2<=ε/4:=by
  have h1:2/sqrt ε< M:=
   lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) a6
  have h2:(2/sqrt ε)^2<=M^2:=pow_le_pow_left₀ (by positivity) h1.le 2;rw[div_pow,sq_sqrt hε.le] at h2
  have h3:4/ε<=M^2:=by linarith
  rw[div_le_iff₀ (sq_pos_of_pos a7)]
  have h4:4<=ε*M^2:=by
   have:=(div_le_iff₀ hε).mp h3
   linarith
  linarith
 have b5:qr (-M)< ε/4:=by
  have h1:=hK1 (max K1 K2) a5;rw[Real.dist_eq,sub_zero,abs_of_nonneg (qt _)] at h1;exact h1
 let ε1:ℝ:=ε/(8*(2*M+2))
 have hε1:0< ε1:=by positivity
 obtain ⟨N₁,hN₁_pos,hN₁⟩:=qM hp0 hp1 a7 hε1
 let b6:ℝ:=max (M^2*(1 - p)/p+1) (M^2*p / (1 - p)+1)
 let b7:ℝ:=((t - (-M)+3)*4/ε)^2/v+1
 let b8:ℝ:=1/(4*v)+1
 obtain ⟨N₂,hN₂⟩:=exists_nat_gt (max (max b6 b7) (max b8 (N₁:ℝ)));have b9:=(tendsto_atTop.mp hmn) (max N₂ 1);rw[eventually_atTop] at b9;rcases b9 with ⟨K0,hK0⟩;refine ⟨K0,fun k hk=>?_⟩
 let N:=m k*n k
 have c4:max N₂ 1<=N:=hK0 k hk;have c5:0< N:=lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) c4)
 have c6:max (max b6 b7) (max b8 (N₁:ℝ))< (N:ℝ):=
  lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_left _ _) c4))
 have c7:N₁<=N:=by
  have:(N₁:ℝ)< (N:ℝ):=
   lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) c6
  exact_mod_cast this.le
 have c8:(0:ℝ)< N:=Nat.cast_pos.mpr c5;have c9:0< sqrt (v*(N:ℝ)):=sqrt_pos.mpr (mul_pos hv c8)
 let h:=1/sqrt (v*(N:ℝ))
 let x:ℕ->ℝ:=fun j=>((j:ℝ) - (N:ℝ)*p)*h
 have d0:0< h:=by positivity
 have d1 :
   eventProb p (fun a:Sample (m k) (n k)=>
    q7 p a / sqrt (v*(N:ℝ))<=t)=
   eventProb p (fun a:Sample (m k) (n k)=>
    q7 p a / sqrt (v*(N:ℝ))< -M)+
   eventProb p (fun a:Sample (m k) (n k)=>
    -M<=q7 p a / sqrt (v*(N:ℝ))/\
    q7 p a / sqrt (v*(N:ℝ))<=t):=by
  rw[z8,z8,z8,<-sum_add_distrib]
  refine sum_congr rfl fun a _=>?_
  set z:=q7 p a / sqrt (v*(N:ℝ))
  by_cases h1:z< -M
  ·have h2:z<=t:=le_trans h1.le a8
   simp[h1,h2,not_le.mpr h1]
  ·by_cases h2:z<=t
   ·simp[h1,h2,not_lt.mp h1]
   ·simp[h1,h2]
 have d2 :
   eventProb p (fun a:Sample (m k) (n k)=>
    q7 p a / sqrt (v*(N:ℝ))< -M)<=1/M^2:=by
  have d3:eventProb p (fun a:Sample (m k) (n k)=>
    q7 p a / sqrt (v*(N:ℝ))< -M)<=
    eventProb p (fun a:Sample (m k) (n k)=>
     M*sqrt (v*(N:ℝ))< |q7 p a - 0|):=by
   refine zj hp0.le hp1.le fun a ha=>?_;rw[sub_zero];rw[div_lt_iff₀ c9] at ha
   have d4:M*sqrt (v*(N:ℝ))< -q7 p a:=by linarith
   exact lt_of_lt_of_le d4 (neg_le_abs _)
  have d5:=zo (m:=m k) (n:=n k) hp0.le hp1.le
   (mul_pos a7 c9) (q7 p) 0
  simp only[sub_zero] at d3 d5;rw[qa] at d5
  have d6:(M*sqrt (v*(N:ℝ)))^2=M^2*(v*(N:ℝ)):=by
   rw[mul_pow,sq_sqrt (mul_pos hv c8).le]
  rw[d6] at d5
  have d7:(m k:ℝ)*(n k:ℝ)*v=v*(N:ℝ):=by
   dsimp[N];push_cast;ring
  rw[d7] at d5
  have d8:M^2*eventProb p (fun a:Sample (m k) (n k)=>
    M*sqrt (v*(N:ℝ))< |q7 p a|)<=1:=by
   have d9:0< v*(N:ℝ):=mul_pos hv c8;exact le_of_mul_le_mul_right (by linarith) d9
  have e3:eventProb p (fun a:Sample (m k) (n k)=>
    M*sqrt (v*(N:ℝ))< |q7 p a|)<=1/M^2:=by
   rw[le_div_iff₀ (sq_pos_of_pos a7)];linarith
  exact d3.trans e3
 let F:=(range (N+1)).filter (fun j=>-M<=x j/\x j<=t)
 have e4 :
   eventProb p (fun a:Sample (m k) (n k)=>
    -M<=q7 p a / sqrt (v*(N:ℝ))/\
    q7 p a / sqrt (v*(N:ℝ))<=t)=
   ∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j)):=by
  have e5:(fun a:Sample (m k) (n k)=>
    -M<=q7 p a / sqrt (v*(N:ℝ))/\
    q7 p a / sqrt (v*(N:ℝ))<=t)=
    (fun a:Sample (m k) (n k)=>-M<=x (qB a)/\x (qB a)<=t):=by
   funext a;rw[qD];dsimp[x,h,N];simp only[mul_one_div]
  rw[e5,qG p (fun j=>-M<=x j/\x j<=t),<-sum_filter]
 have e6:(F.card:ℝ)*h<=2*M+2:=by
  by_cases hFe:F.Nonempty
  ·let j1:=F.min' hFe
   let j2:=F.max' hFe
   have e7:F⊆Finset.Icc j1 j2:=fun j hj=>
    mem_Icc.mpr ⟨min'_le F j hj,Finset.le_max' F j hj⟩
   have e8:F.card<=j2 - j1+1:=by
    have e9:=card_le_card e7;simp only[Nat.card_Icc] at e9;omega
   have f3:j1<=j2:=min'_le F j2 (max'_mem F hFe)
   have f4:((j2:ℝ) - (j1:ℝ))*h=x j2 - x j1:=by dsimp[x];ring
   have f5:-M<=x j1:=(mem_filter.mp (min'_mem F hFe)).2.1;have f6:x j2<=t:=(mem_filter.mp (max'_mem F hFe)).2.2
   have h1:(F.card:ℝ)<=((j2:ℝ) - (j1:ℝ))+1:=by
    have f7:(F.card:ℝ)<=((j2 - j1+1:ℕ):ℝ):=Nat.cast_le.mpr e8;rw[Nat.cast_add,Nat.cast_sub f3,Nat.cast_one] at f7;exact f7
   have f8:h<=2:=by
    have f9:b8< (N:ℝ):=
     lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) c6
    have g0:(1/4:ℝ)<=v*(N:ℝ):=by
     have h1:1/(4*v)< (N:ℝ):=by dsimp[b8] at f9;linarith
     have h2:1< 4*v*(N:ℝ):=by
      have:=(div_lt_iff₀ (show 0< 4*v by positivity)).mp h1
      linarith
     linarith
    have g1:(1/2:ℝ)<=sqrt (v*(N:ℝ)):=by
     rw[show (1/2:ℝ)=sqrt (1/4) by norm_num];exact sqrt_le_sqrt g0
    dsimp[h];rw[div_le_iff₀ c9];linarith
   calc (F.card:ℝ)*h
       <=(((j2:ℝ) - (j1:ℝ))+1)*h:=mul_le_mul_of_nonneg_right h1 d0.le
     _ =(x j2 - x j1)+h:=by rw[add_mul,one_mul,f4]
     _ <=(t - (-M))+2:=by linarith
     _ <=2*M+2:=by linarith
  ·rw[Finset.not_nonempty_iff_eq_empty] at hFe
   rw[hFe,card_empty,Nat.cast_zero,zero_mul];linarith
 have g2 :
   |(∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - (∑ j∈F,h*gaussianPDFReal 0 1 (x j))| <=ε/4:=by
  rw[<-sum_sub_distrib]
  calc |∑ j∈F,(((N.choose j:ℝ)*p^j*(1 - p)^(N - j)) -
          h*gaussianPDFReal 0 1 (x j))|
      <=∑ j∈F,|((N.choose j:ℝ)*p^j*(1 - p)^(N - j)) - h*gaussianPDFReal 0 1 (x j)|:=abs_sum_le_sum_abs _ _
    _ <=∑ _j∈F,(ε1*h):=by
        refine sum_le_sum fun j hj=>?_;have g3:j∈range (N+1):=(mem_filter.mp hj).1;have g4:-M<=x j/\x j<=t:=(mem_filter.mp hj).2
        have g5:|((j:ℝ) - (N:ℝ)*p)/sqrt (v*(N:ℝ))| <=M:=by
          have g6:((j:ℝ) - (N:ℝ)*p)/sqrt (v*(N:ℝ))=x j:=by
            dsimp[x,h];ring
          rw[g6,abs_le];exact ⟨g4.1,le_trans g4.2 a9⟩
        have g7:=hN₁ N c7 j g3 g5
        have g6:((j:ℝ) - (N:ℝ)*p)/sqrt (v*(N:ℝ))=x j:=by
          dsimp[x,h];ring
        rw[g6] at g7;simpa[h,div_eq_mul_inv,mul_comm] using g7
    _ =ε1*((F.card:ℝ)*h):=by rw[sum_const,nsmul_eq_mul];ring
    _ <=ε1*(2*M+2):=mul_le_mul_of_nonneg_left e6 hε1.le
    _ =ε/8:=by dsimp[ε1];field_simp[show (2*M+2:ℝ)≠0 by linarith]
    _ <=ε/4:=by linarith
 have g8:(-(N:ℝ)*p)/sqrt (v*(N:ℝ))<=-M:=by
  have g9:b6< (N:ℝ):=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) c6
  have h8:M^2*(1 - p)/p< (N:ℝ):=by
   linarith [le_max_left (M^2*(1 - p)/p+1) (M^2*p / (1 - p)+1)]
  rw[div_le_iff₀ c9]
  have h9:M^2*(v*(N:ℝ))<=((N:ℝ)*p)^2:=by
   have:M^2*(1 - p)< (N:ℝ)*p:=(div_lt_iff₀ hp0).mp h8
   have h1:M^2*(p*(1 - p)*(N:ℝ))<=((N:ℝ)*p)*((N:ℝ)*p):=by
    have:=mul_le_mul_of_nonneg_left this.le (mul_nonneg hp0.le c8.le)
    linarith
   dsimp[v];linarith [sq ((N:ℝ)*p)]
  have j3:M*sqrt (v*(N:ℝ))<=(N:ℝ)*p:=by
   have h1:(M*sqrt (v*(N:ℝ)))^2<=((N:ℝ)*p)^2:=by
    rw[mul_pow,sq_sqrt (mul_pos hv c8).le];exact h9
   rw[<-sqrt_sq (mul_nonneg a7.le c9.le),<-sqrt_sq (mul_nonneg c8.le hp0.le)]
   exact sqrt_le_sqrt h1
  linarith
 have j4:((N:ℝ) - (N:ℝ)*p)/sqrt (v*(N:ℝ)) ≥ t:=by
  have g9:b6< (N:ℝ):=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) c6
  have j5:0< 1 - p:=sub_pos.mpr hp1
  have j6:M^2*p / (1 - p)< (N:ℝ):=by
   linarith [le_max_right (M^2*(1 - p)/p+1) (M^2*p / (1 - p)+1)]
  rw[ge_iff_le,le_div_iff₀ c9]
  have h9:M^2*(v*(N:ℝ))<=((N:ℝ)*(1 - p))^2:=by
   have:M^2*p< (N:ℝ)*(1 - p):=(div_lt_iff₀ j5).mp j6
   have h1:M^2*(p*(1 - p)*(N:ℝ))<=((N:ℝ)*(1 - p))*((N:ℝ)*(1 - p)):=by
    have:=mul_le_mul_of_nonneg_left this.le (mul_nonneg j5.le c8.le)
    linarith
   dsimp[v];linarith [sq ((N:ℝ)*(1 - p))]
  have j3:M*sqrt (v*(N:ℝ))<=(N:ℝ)*(1 - p):=by
   have h1:(M*sqrt (v*(N:ℝ)))^2<=((N:ℝ)*(1 - p))^2:=by
    rw[mul_pow,sq_sqrt (mul_pos hv c8).le];exact h9
   rw[<-sqrt_sq (mul_nonneg a7.le c9.le),<-sqrt_sq (mul_nonneg c8.le j5.le)]
   exact sqrt_le_sqrt h1
  have j7:t*sqrt (v*(N:ℝ))<=M*sqrt (v*(N:ℝ)):=
   mul_le_mul_of_nonneg_right a9 c9.le
  linarith
 have j8:=qN a8 hp0 hp1 c5 g8 j4
 have j9:(t - (-M)+3)*h< ε/4:=by
  have k0:b7< (N:ℝ):=
   lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) c6
  have h1:((t - (-M)+3)*4/ε)^2/v< (N:ℝ):=by linarith
  have h2:((t - (-M)+3)*4/ε)^2< v*(N:ℝ):=by
   linarith [(div_lt_iff₀ hv).mp h1]
  have h3:(t - (-M)+3)*4/ε< sqrt (v*(N:ℝ)):=by
   have k3:0<=(t - (-M)+3)*4/ε:=by
    have:0<=t - (-M)+3:=by linarith
    positivity
   rw[<-sqrt_sq k3];exact sqrt_lt_sqrt (sq_nonneg _) h2
  have h4:(t - (-M)+3)*4< ε*sqrt (v*(N:ℝ)):=by
   linarith [(div_lt_iff₀ hε).mp h3]
  dsimp[h];rw[mul_one_div,div_lt_iff₀ c9];linarith
 rw[Real.dist_eq,d1,e4]
 have k4:qr t=qr (-M)+∫ z in (-M)..t,gaussianPDFReal 0 1 z:=by
  linarith [qu a8]
 rw[k4]
 have k5:0<=eventProb p (fun a:Sample (m k) (n k)=>
   q7 p a / sqrt (v*(N:ℝ))< -M):=zi hp0.le hp1.le _
 have k6 :
   |eventProb p (fun a:Sample (m k) (n k)=>
     q7 p a / sqrt (v*(N:ℝ))< -M) - qr (-M)| < ε/2:=by
  rw[abs_lt];constructor <;> linarith [qt (-M)]
 have k7 :
   |(∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z| < ε/2:=by
  have h1:(∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z=((∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - (∑ j∈F,h*gaussianPDFReal 0 1 (x j)))+((∑ j∈F,h*gaussianPDFReal 0 1 (x j)) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z):=by ring
  rw[h1]
  have k8:=abs_add_le
   ((∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - (∑ j∈F,h*gaussianPDFReal 0 1 (x j)))
   ((∑ j∈F,h*gaussianPDFReal 0 1 (x j)) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z)
  linarith [g2,j8,j9]
 have k9 :
   (eventProb p (fun a:Sample (m k) (n k)=>
     q7 p a / sqrt (v*(N:ℝ))< -M)+
    ∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) -
   (qr (-M)+∫ z in (-M)..t,gaussianPDFReal 0 1 z)=
   (eventProb p (fun a:Sample (m k) (n k)=>
     q7 p a / sqrt (v*(N:ℝ))< -M) - qr (-M))+
   ((∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z):=by ring
 rw[k9]
 linarith [abs_add_le
  (eventProb p (fun a:Sample (m k) (n k)=>
   q7 p a / sqrt (v*(N:ℝ))< -M) - qr (-M))
  ((∑ j∈F,((N.choose j:ℝ)*p^j*(1 - p)^(N - j))) - ∫ z in (-M)..t,gaussianPDFReal 0 1 z)]
lemma qP {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  (m n:ℕ->ℕ) (Y Z:∀ k,Sample (m k) (n k)->ℝ)
  (hZ:∀ t:ℝ,Tendsto (fun k=>eventProb p (fun a=>Z k a<=t)) atTop (nhds (qr t)))
  (hdiff:∀ δ:ℝ,0< δ->Tendsto (fun k=>eventProb p (fun a=>δ< |Y k a - Z k a|)) atTop (nhds 0))
  (t:ℝ) :
  Tendsto (fun k=>eventProb p (fun a=>Y k a<=t)) atTop (nhds (qr t)):=by
 rw[Metric.tendsto_atTop];intro ε hε
 let δ:ℝ:=ε/3
 have hδ:0< δ:=by positivity
 have h1:=(Metric.tendsto_atTop.mp (hZ (t+δ))) (ε/3) (by positivity);have h2:=(Metric.tendsto_atTop.mp (hZ (t - δ))) (ε/3) (by positivity);have h3:=(Metric.tendsto_atTop.mp (hdiff δ hδ)) (ε/3) (by positivity);rcases h1 with ⟨K1,hK1⟩;rcases h2 with ⟨K2,hK2⟩;rcases h3 with ⟨K3,hK3⟩;refine ⟨max (max K1 K2) K3,fun k hk=>?_⟩;have a4:K1<=k:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk;have a5:K2<=k:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk;have a6:K3<=k:=le_trans (le_max_right _ _) hk
 have a7:eventProb p (fun a=>Y k a<=t)<=eventProb p (fun a=>Z k a<=t+δ)+eventProb p (fun a=>δ< |Y k a - Z k a|):=by
  calc eventProb p (fun a=>Y k a<=t)
      <=eventProb p (fun a=>Z k a<=t+δ\/δ< |Y k a - Z k a|):=by
        refine zj hp0 hp1 fun a ha=>?_
        by_cases hle:|Y k a - Z k a| <=δ
        ·exact Or.inl (by linarith [(abs_le.mp hle).1])
        ·exact Or.inr (not_le.mp hle)
    _ <=_:=zk hp0 hp1 _ _
 have a8:eventProb p (fun a=>Z k a<=t - δ)<=eventProb p (fun a=>Y k a<=t)+eventProb p (fun a=>δ< |Y k a - Z k a|):=by
  calc eventProb p (fun a=>Z k a<=t - δ)
      <=eventProb p (fun a=>Y k a<=t\/δ< |Y k a - Z k a|):=by
        refine zj hp0 hp1 fun a ha=>?_
        by_cases hle:|Y k a - Z k a| <=δ
        ·exact Or.inl (by linarith [(abs_le.mp hle).2])
        ·exact Or.inr (not_le.mp hle)
    _ <=_:=zk hp0 hp1 _ _
 have a9:=hK1 k a4;have b4:=hK2 k a5;have b5:=hK3 k a6;rw[Real.dist_eq] at a9 b4 b5 ⊢;rw[sub_zero,abs_of_nonneg (zi hp0 hp1 _)] at b5
 have b6:|qr (t+δ) - qr t| <=δ:=by
  simpa[abs_of_pos hδ] using qx t (t+δ)
 have b7:|qr (t - δ) - qr t| <=δ:=by
  simpa[abs_neg,abs_of_pos hδ] using qx t (t - δ)
 rw[abs_lt] at a9 b4 ⊢;rw[abs_le] at b6 b7;have hδ_eq:δ=ε/3:=rfl;exact ⟨by linarith,by linarith⟩
def qQ {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) :
  Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ:=
 fun e1 e2=>if e1.1≠e2.1/\e1.2≠e2.2 then X e1.1 e2.2*X e2.1 e2.2 else 0
noncomputable def qR {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) (i:Fin m):ℝ:=
 1+∑ j:Fin n,X i j^2/(z - X i j^2)
noncomputable def qS {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) (j:Fin n):ℝ:=
 1+∑ i:Fin m,X i j^2/(z - X i j^2)
noncomputable def qT {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) :
  Matrix (Fin m) (Fin n) ℝ:=
 fun i j=>z*X i j / (z - X i j^2)
noncomputable def qU {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) :
  Matrix (Fin m) (Fin m) ℝ:=
 z • Matrix.diagonal (qR X z) - qT X z*Matrix.diagonal (fun j=>(qS X z j)⁻¹)*(qT X z)ᴴ
lemma qV {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) :
  (qU X z).IsHermitian:=by
 rw[Matrix.IsHermitian];ext i k
 simp only[qU,Matrix.conjTranspose_apply,star_trivial,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.mul_apply]
 have h1:(if k=i then qR X z k else 0)=if i=k then qR X z i else 0:=by
  by_cases h:i=k <;> simp[h,eq_comm]
 have h2:(∑ x:Fin n,(∑ y:Fin n,qT X z k y*(if y=x then (qS X z y)⁻¹ else 0))*qT X z i x)=∑ x:Fin n,(∑ y:Fin n,qT X z i y*(if y=x then (qS X z y)⁻¹ else 0))*qT X z k x:=by
  refine sum_congr rfl fun x _=>?_;simp only[mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte];ring
 rw[h1,h2]
lemma qW {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) (z:ℝ) (u:Fin m->ℝ) :
  dotProduct u (qU X z*ᵥ u)=(∑ i:Fin m,z*qR X z i*u i^2) - (∑ j:Fin n,(qS X z j)⁻¹*(∑ i:Fin m,qT X z i j*u i)^2):=by
 have a4:dotProduct u ((z • Matrix.diagonal (qR X z))*ᵥ u)=∑ i:Fin m,z*qR X z i*u i^2:=by
  simp only[dotProduct,mulVec,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  refine sum_congr rfl fun i _=>by ring
 have a5:dotProduct u
   ((qT X z*Matrix.diagonal (fun j=>(qS X z j)⁻¹)*(qT X z)ᴴ)*ᵥ u)=
   ∑ j:Fin n,(qS X z j)⁻¹*(∑ i:Fin m,qT X z i j*u i)^2:=by
  simp only[dotProduct,mulVec,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,star_trivial,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  have a6:(∑ i:Fin m,u i*∑ k:Fin m,(∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*qT X z k j)*u k)=∑ j:Fin n,(qS X z j)⁻¹*(∑ i:Fin m,qT X z i j*u i)*(∑ k:Fin m,qT X z k j*u k):=by
   calc (∑ i:Fin m,u i*
         ∑ k:Fin m,(∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*qT X z k j)*u k)
       =∑ i:Fin m,∑ k:Fin m,∑ j:Fin n,u i*(qT X z i j*(qS X z j)⁻¹*qT X z k j*u k):=by
           simp_rw[sum_mul,mul_sum]
     _ =∑ i:Fin m,∑ j:Fin n,∑ k:Fin m,
           u i*(qT X z i j*(qS X z j)⁻¹*qT X z k j*u k):=
           sum_congr rfl fun _ _=>sum_comm
     _ =∑ j:Fin n,∑ i:Fin m,∑ k:Fin m,
           u i*(qT X z i j*(qS X z j)⁻¹*qT X z k j*u k):=
           sum_comm
     _ =∑ j:Fin n,(qS X z j)⁻¹*
           (∑ i:Fin m,qT X z i j*u i)*
           (∑ k:Fin m,qT X z k j*u k):=by
           refine sum_congr rfl fun j _=>?_;simp_rw[mul_sum,sum_mul]
           refine sum_congr rfl fun i _=>sum_congr rfl fun k _=>by ring
  rw[a6]
  refine sum_congr rfl fun j _=>by ring
 rw[qU,sub_mulVec,dotProduct_sub,a4,a5]
lemma qX {z x:ℝ} (hz:1< |z|) (hx:x^2<=1):z - x^2≠0:=by
 intro h;have a4:z=x^2:=sub_eq_zero.mp h;have a5:0<=x^2:=sq_nonneg x;rw[a4,abs_of_nonneg a5] at hz;linarith
lemma qY {m n:ℕ} (hn:0< n) (X:Matrix (Fin m) (Fin n) ℝ)
  {z:ℝ} (hz:1< |z|) (hX:∀ i j,X i j^2<=1)
  (hD2:∀ j,qS X z j≠0) {u:Fin m->ℝ} (hu:u≠0)
  (hHu:qU X z*ᵥ u=0) :
  ∃ f:Fin m × Fin n->ℝ,f≠0/\qQ X*ᵥ f=z • f:=by
 have a4:z≠0:=fun h=>by rw[h,abs_zero] at hz;linarith
 have a5:∀ i j,z - X i j^2≠0:=fun i j=>qX hz (hX i j)
 let w:Fin n->ℝ:=fun j=>(qS X z j)⁻¹*∑ i:Fin m,X i j / (z - X i j^2)*u i
 let f:Fin m × Fin n->ℝ:=fun e=>(u e.1 - X e.1 e.2*w e.2)/(z - X e.1 e.2^2)
 let g:Fin m × Fin n->ℝ:=fun e=>(z*w e.2 - X e.1 e.2*u e.1)/(z - X e.1 e.2^2)
 have a6:∀ j:Fin n,∑ i:Fin m,X i j*f (i,j)=w j:=by
  intro j
  have a7:∀ i:Fin m,X i j*f (i,j)=X i j / (z - X i j^2)*u i - (X i j^2/(z - X i j^2))*w j:=by
   intro i;dsimp[f];field_simp[a5 i j]
  simp_rw[a7,sum_sub_distrib,<-sum_mul]
  have a8:∑ i:Fin m,X i j^2/(z - X i j^2)=qS X z j - 1:=by
   unfold qS;ring
  have a9:∑ i:Fin m,X i j / (z - X i j^2)*u i=qS X z j*w j:=by
   dsimp[w];field_simp[hD2 j]
  rw[a8,a9];ring
 have b4:∀ i j,g (i,j)=w j - X i j*f (i,j):=by
  intro i j;dsimp[f,g];field_simp[a5 i j];ring
 have b5:∀ i j,g (i,j)=∑ i':Fin m,if i≠i' then X i' j*f (i',j) else 0:=by
  intro i j;rw[b4,<-a6 j]
  have a7:=add_sum_erase (univ:Finset (Fin m))
   (fun i'=>X i' j*f (i',j)) (mem_univ i)
  have b6:(∑ i':Fin m,if i≠i' then X i' j*f (i',j) else 0)=∑ i'∈univ.erase i,X i' j*f (i',j):=by
   rw[<-sum_filter];refine sum_congr ?_ fun _ _=>rfl;ext i';simp[ne_comm]
  rw[b6];linarith
 have b7:∀ i:Fin m,qR X z i*u i=∑ j:Fin n,qT X z i j*w j:=by
  intro i;have hi:=congrFun hHu i;simp only[qU,sub_mulVec,Pi.sub_apply,Pi.zero_apply,sub_eq_zero] at hi
  have b8:((z • Matrix.diagonal (qR X z))*ᵥ u) i=z*(qR X z i*u i):=by
   simp[mulVec,dotProduct,Matrix.diagonal_apply,mul_assoc]
  have b9:((qT X z*Matrix.diagonal (fun j=>(qS X z j)⁻¹)*(qT X z)ᴴ)*ᵥ u) i=z*∑ j:Fin n,qT X z i j*w j:=by
   simp only[mulVec,dotProduct,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,star_trivial,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
   have h1:(∑ k:Fin m,(∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*qT X z k j)*u k)=∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*(∑ k:Fin m,qT X z k j*u k):=by
    simp_rw[sum_mul,mul_sum];rw[sum_comm]
    refine sum_congr rfl fun j _=>sum_congr rfl fun k _=>by ring
   rw[h1,mul_sum];refine sum_congr rfl fun j _=>?_
   have c4:∑ k:Fin m,qT X z k j*u k=z*(qS X z j*w j):=by
    have c5:∀ k:Fin m,qT X z k j*u k=z*(X k j / (z - X k j^2)*u k):=fun k=>by
     unfold qT;ring
    simp_rw[c5,<-mul_sum];congr 1;dsimp[w];field_simp[hD2 j]
   rw[c4];field_simp[hD2 j]
  rw[b8,b9] at hi;exact mul_left_cancel₀ a4 hi
 have c6:∀ i:Fin m,∑ j:Fin n,X i j*g (i,j)=u i:=by
  intro i
  have a7:∀ j:Fin n,X i j*g (i,j)=qT X z i j*w j - (X i j^2/(z - X i j^2))*u i:=by
   intro j;dsimp[g,qT];field_simp[a5 i j]
  simp_rw[a7,sum_sub_distrib,<-sum_mul]
  have c7:∑ j:Fin n,X i j^2/(z - X i j^2)=qR X z i - 1:=by
   unfold qR;ring
  rw[c7,<-b7 i];ring
 have c8:∀ i j,z*f (i,j)=u i - X i j*g (i,j):=by
  intro i j;dsimp[f,g];field_simp[a5 i j];ring
 have c9:∀ i j,z*f (i,j)=∑ j':Fin n,if j≠j' then X i j'*g (i,j') else 0:=by
  intro i j;rw[c8,<-c6 i]
  have a7:=add_sum_erase (univ:Finset (Fin n))
   (fun j'=>X i j'*g (i,j')) (mem_univ j)
  have b6:(∑ j':Fin n,if j≠j' then X i j'*g (i,j') else 0)=∑ j'∈univ.erase j,X i j'*g (i,j'):=by
   rw[<-sum_filter];refine sum_congr ?_ fun _ _=>rfl;ext j';simp[ne_comm]
  rw[b6];linarith
 refine ⟨f,?_,?_⟩
 ·intro hf0
  apply hu;funext i
  let j0:Fin n:=⟨0,hn⟩
  have d0:w j0=0:=by
   rw[<-a6 j0]
   exact sum_eq_zero fun i' _=>by simp[hf0]
  have d1:f (i,j0)=0:=congrFun hf0 (i,j0);dsimp[f] at d1;rw[d0,mul_zero,sub_zero,div_eq_zero_iff] at d1;exact d1.resolve_right (a5 i j0)
 ·funext ⟨i,j⟩
  simp only[mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,qQ];rw[c9 i j,Fintype.sum_prod_type];rw[sum_comm];refine sum_congr rfl fun j' _=>?_
  by_cases hjj:j≠j'
  ·rw[if_pos hjj,b5 i j',mul_sum]
   refine sum_congr rfl fun i' _=>?_
   by_cases hii:i≠i'
   ·simp[hii,hjj,mul_assoc]
   ·simp[hii,hjj]
  ·rw[if_neg hjj]
   refine sum_eq_zero fun i' _=>?_;simp[hjj]
lemma qZ {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ)
  {z:ℝ} {f:Fin m × Fin n->ℝ} (hf:f≠0) (heig:qQ X*ᵥ f=z • f) (k:ℕ) :
  |z| ^(2*k)<=∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ X^k) e1 e2)^2:=by
 have a4:∀ r:ℕ,(qQ X^r)*ᵥ f=(z^r) • f:=by
  intro r
  induction r with
  | zero=>simp
  | succ r ih=>
   rw[pow_succ',<-Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,heig,smul_smul,pow_succ',mul_comm]
 have a5:0< ∑ e:Fin m × Fin n,f e^2:=by
  have a6:∃ e,f e≠0:=by
   by_contra h
   push Not at h;exact hf (funext h)
  rcases a6 with ⟨e0,he0⟩
  have a7:f e0^2<=∑ e:Fin m × Fin n,f e^2:=
   single_le_sum (fun e _=>sq_nonneg (f e)) (mem_univ e0)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero he0) a7
 have a8:(∑ e1:Fin m × Fin n,((qQ X^k*ᵥ f) e1)^2)<=(∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ X^k) e1 e2)^2)*(∑ e:Fin m × Fin n,f e^2):=by
  rw[sum_mul];refine sum_le_sum fun e1 _=>?_;exact sum_mul_sq_le_sq_mul_sq univ (fun e2=>(qQ X^k) e1 e2) f
 have a9:(∑ e1:Fin m × Fin n,((qQ X^k*ᵥ f) e1)^2)=
   |z| ^(2*k)*(∑ e:Fin m × Fin n,f e^2):=by
  rw[a4 k,mul_sum];refine sum_congr rfl fun e1 _=>?_;simp only[Pi.smul_apply,smul_eq_mul,mul_pow];rw[<-pow_mul,mul_comm k 2,pow_mul,<-sq_abs,<-pow_mul]
 rw[a9] at a8;exact le_of_mul_le_mul_right a8 a5
lemma y0 {n:ℕ} (a b:Fin n->ℝ) :
  |sqrt (∑ j:Fin n,a j^2) - sqrt (∑ j:Fin n,b j^2)| <=sqrt (∑ j:Fin n,(a j - b j)^2):=by
 have a4:∀ u v:Fin n->ℝ,sqrt (∑ j:Fin n,(u j+v j)^2)<=sqrt (∑ j:Fin n,u j^2)+sqrt (∑ j:Fin n,v j^2):=by
  intro u v;have a5:0<=∑ j:Fin n,u j^2:=sum_nonneg fun j _=>sq_nonneg _;have a6:0<=∑ j:Fin n,v j^2:=sum_nonneg fun j _=>sq_nonneg _;have a7:=sum_mul_le_sqrt_mul_sqrt (univ:Finset (Fin n)) u v
  have a8:∑ j:Fin n,(u j+v j)^2=(∑ j:Fin n,u j^2)+2*(∑ j:Fin n,u j*v j)+(∑ j:Fin n,v j^2):=by
   have h1:∀ j:Fin n,(u j+v j)^2=u j^2+2*(u j*v j)+v j^2:=fun j=>by ring
   simp_rw[h1,sum_add_distrib,<-mul_sum]
  have a9:∑ j:Fin n,(u j+v j)^2<=(sqrt (∑ j:Fin n,u j^2)+sqrt (∑ j:Fin n,v j^2))^2:=by
   rw[a8,add_sq,sq_sqrt a5,sq_sqrt a6];linarith
  rw[<-sqrt_sq (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))];exact sqrt_le_sqrt a9
 have h1:sqrt (∑ j:Fin n,a j^2)<=sqrt (∑ j:Fin n,b j^2)+sqrt (∑ j:Fin n,(a j - b j)^2):=by
  have b4:(fun j=>b j+(a j - b j))=a:=funext fun j=>by ring
  simpa[b4] using a4 b (fun j=>a j - b j)
 have h2:sqrt (∑ j:Fin n,b j^2)<=sqrt (∑ j:Fin n,a j^2)+sqrt (∑ j:Fin n,(a j - b j)^2):=by
  have b5:(∑ j:Fin n,(b j - a j)^2)=∑ j:Fin n,(a j - b j)^2:=
   sum_congr rfl fun j _=>by ring
  have h:=a4 a (fun j=>b j - a j)
  simp_rw[show ∀ j,a j+(b j - a j)=b j from fun j=>by ring] at h
  rwa[b5] at h
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma y1 {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ)
  {z:ℝ} (hz:2<=|z|) (hX:∀ i j,X i j^2<=1)
  {u:Fin m->ℝ} (hu:dotProduct u u=1) :
  |sqrt (∑ j:Fin n,(∑ i:Fin m,qT X z i j*u i)^2) - sqrt (dotProduct u ((X*Xᴴ)*ᵥ u))| <=2*sqrt ((m:ℝ)*(n:ℝ))/|z|:=by
 have a4:0< |z|:=by linarith
 have a5:dotProduct u ((X*Xᴴ)*ᵥ u)=∑ j:Fin n,(∑ i:Fin m,X i j*u i)^2:=by
  simp only[dotProduct,mulVec,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
  have a6:(∑ i:Fin m,u i*∑ k:Fin m,(∑ j:Fin n,X i j*X k j)*u k)=∑ j:Fin n,(∑ i:Fin m,X i j*u i)*(∑ k:Fin m,X k j*u k):=by
   simp_rw[sum_mul,mul_sum];rw[sum_comm]
   trans (∑ k:Fin m,∑ j:Fin n,∑ i:Fin m,u i*(X i j*X k j*u k))
   ·refine sum_congr rfl fun k _=>?_;rw[sum_comm]
   ·rw[sum_comm]
    refine sum_congr rfl fun j _=>?_;rw[sum_comm]
    refine sum_congr rfl fun i _=>sum_congr rfl fun k _=>by ring
  rw[a6]
  exact sum_congr rfl fun j _=>by ring
 rw[a5]
 have a7:=y0 (fun j=>∑ i:Fin m,qT X z i j*u i)
  (fun j=>∑ i:Fin m,X i j*u i)
 have a8:∑ j:Fin n,((∑ i:Fin m,qT X z i j*u i) - (∑ i:Fin m,X i j*u i))^2<=(2*sqrt ((m:ℝ)*(n:ℝ))/|z|)^2:=by
  have a9:∀ i j,(qT X z i j - X i j)^2<=4/|z| ^2:=by
   intro i j
   have b4:|z| / 2<=|z - X i j^2|:=by
    have h1:|z| - |X i j^2| <=|z - X i j^2|:=abs_sub_abs_le_abs_sub z (X i j^2);rw[abs_of_nonneg (sq_nonneg (X i j))] at h1;linarith [hX i j]
   have b5:0< |z - X i j^2|:=by linarith
   have b6:z - X i j^2≠0:=abs_ne_zero.mp b5.ne'
   have b7:qT X z i j - X i j=X i j^3/(z - X i j^2):=by
    unfold qT;field_simp[b6];ring
   have b8:|X i j^3| <=1:=by
    have b9:|X i j| <=1:=by
     have:|X i j| ^2<=1^2:=by simpa[sq_abs] using hX i j
     exact abs_le_one_iff_mul_self_le_one.mpr (by simpa[sq] using hX i j)
    rw[abs_pow];exact pow_le_one₀ (abs_nonneg _) b9
   have c4:|qT X z i j - X i j| <=2/|z|:=by
    rw[b7,abs_div,div_le_div_iff₀ b5 a4];have h1:|X i j^3| *|z| <=1*|z|:=mul_le_mul_of_nonneg_right b8 a4.le;linarith
   have c5:=pow_le_pow_left₀ (abs_nonneg _) c4 2;rw[sq_abs,div_pow] at c5;linarith
  calc ∑ j:Fin n,((∑ i:Fin m,qT X z i j*u i) - (∑ i:Fin m,X i j*u i))^2
      =∑ j:Fin n,(∑ i:Fin m,(qT X z i j - X i j)*u i)^2:=by
          refine sum_congr rfl fun j _=>?_;rw[<-sum_sub_distrib]
          congr 1;refine sum_congr rfl fun i _=>by ring
    _ <=∑ j:Fin n,(∑ i:Fin m,(qT X z i j - X i j)^2)*(∑ i:Fin m,u i^2):=
          sum_le_sum fun j _=>
            sum_mul_sq_le_sq_mul_sq univ (fun i=>qT X z i j - X i j) u
    _ =∑ j:Fin n,(∑ i:Fin m,(qT X z i j - X i j)^2):=by
          have c6:∑ i:Fin m,u i^2=1:=by
            simpa[dotProduct,sq] using hu
          simp_rw[c6,mul_one]
    _ <=∑ _j:Fin n,∑ _i:Fin m,(4/|z| ^2):=
          sum_le_sum fun j _=>sum_le_sum fun i _=>a9 i j
    _ =(2*sqrt ((m:ℝ)*(n:ℝ))/|z|)^2:=by
          simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];rw[div_pow,mul_pow,sq_sqrt (by positivity:(0:ℝ)<=(m:ℝ)*(n:ℝ))];ring
 have c7:sqrt (∑ j:Fin n,((∑ i:Fin m,qT X z i j*u i) - (∑ i:Fin m,X i j*u i))^2)<=2*sqrt ((m:ℝ)*(n:ℝ))/|z|:=by
  rw[<-sqrt_sq (by positivity:0<=2*sqrt ((m:ℝ)*(n:ℝ))/|z|)];exact sqrt_le_sqrt a8
 exact a7.trans c7
lemma y2 {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ)
  {a b:ℝ} (hX:∀ i j,X i j^2<=1)
  (hz:∀ z∈Set.Icc a b,1< |z|) (hD2:∀ z∈Set.Icc a b,∀ j,qS X z j≠0) :
  ∀ i k,ContinuousOn (fun z=>qU X z i k) (Set.Icc a b):=by
 have a4:∀ i j,∀ z∈Set.Icc a b,z - X i j^2≠0:=
  fun i j z hzb=>qX (hz z hzb) (hX i j)
 have a5:∀ i,ContinuousOn (fun z=>qR X z i) (Set.Icc a b):=fun i=>by
  unfold qR;refine continuousOn_const.add (continuousOn_finsetSum _ fun j _=>?_);exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) (a4 i j)
 have a6:∀ j,ContinuousOn (fun z=>qS X z j) (Set.Icc a b):=fun j=>by
  unfold qS;refine continuousOn_const.add (continuousOn_finsetSum _ fun i _=>?_);exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) (a4 i j)
 have a7:∀ i j,ContinuousOn (fun z=>qT X z i j) (Set.Icc a b):=fun i j=>by
  unfold qT
  exact (continuousOn_id.mul continuousOn_const).div
   (continuousOn_id.sub continuousOn_const) (a4 i j)
 intro i k
 have a8:(fun z=>qU X z i k)=fun z=>
   z*(if i=k then qR X z i else 0) -
   ∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*qT X z k j:=by
  funext z
  simp only[qU,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
 rw[a8]
 have a9:ContinuousOn (fun z=>z*(if i=k then qR X z i else 0)) (Set.Icc a b):=by
  by_cases hik:i=k
  ·simp only[hik,↓reduceIte];exact continuousOn_id.mul (a5 k)
  ·simp only[hik,↓reduceIte];exact continuousOn_id.mul continuousOn_const
 have b4:ContinuousOn (fun z=>
   ∑ j:Fin n,qT X z i j*(qS X z j)⁻¹*qT X z k j) (Set.Icc a b):=
  continuousOn_finsetSum _ fun j _=>
   ((a7 i j).mul ((a6 j).inv₀ fun z hzb=>hD2 z hzb j)).mul (a7 k j)
 exact a9.sub b4
lemma y3 {m:ℕ} {a b:ℝ}
  (M:ℝ->Matrix (Fin m) (Fin m) ℝ) (f:ℝ->ℝ)
  (hM:∀ i j,ContinuousOn (fun z=>M z i j) (Set.Icc a b))
  (hbound:∀ z1 z2,|f z1 - f z2| <=sqrt (∑ i:Fin m,∑ j:Fin m,(M z1 i j - M z2 i j)^2)) :
  ContinuousOn f (Set.Icc a b):=by
 intro z0 hz0;rw[Metric.continuousWithinAt_iff];intro ε hε
 let g:ℝ->ℝ:=fun z=>sqrt (∑ i:Fin m,∑ j:Fin m,(M z i j - M z0 i j)^2)
 have a4:ContinuousWithinAt g (Set.Icc a b) z0:=by
  have a5:ContinuousOn (fun z=>∑ i:Fin m,∑ j:Fin m,(M z i j - M z0 i j)^2)
    (Set.Icc a b):=
   continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>
    ((hM i j).sub continuousOn_const).pow 2
  exact (continuous_sqrt.comp_continuousOn a5) z0 hz0
 have a6:g z0=0:=by simp[g]
 rcases (Metric.continuousWithinAt_iff.mp a4) ε hε with ⟨δ,hδ,hδ_spec⟩;refine ⟨δ,hδ,fun z hzb hdist=>?_⟩;have a7:=hδ_spec hzb hdist;rw[Real.dist_eq,a6,sub_zero,abs_of_nonneg (sqrt_nonneg _)] at a7;rw[Real.dist_eq];exact lt_of_le_of_lt (hbound z z0) a7
lemma y4 {m n:ℕ} (hm:0< m) (hn:0< n)
  (X:Matrix (Fin m) (Fin n) ℝ) {v δd z0:ℝ} (hv:0< v) (hδd:0<=δd) (hz0:2<=z0)
  (hX:∀ i j,X i j^2<=1)
  (hrow:∀ i:Fin m,∑ j:Fin n,X i j^2<=(v+δd)*(n:ℝ))
  (hcol:∀ j:Fin n,∑ i:Fin m,X i j^2<=(v+δd)*(m:ℝ))
  (hlam_ge:2*sqrt ((m:ℝ)*(n:ℝ))/z0<=sqrt (eig (zh0 X) ⟨0,hm⟩))
  (hstrict:(z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0)*(1+(v+δd)*(m:ℝ)/z0+2*(m:ℝ)/z0^2) <
   (sqrt (eig (zh0 X) ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2) :
  ∀ k:ℕ,z0^(2*k)<=∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ X^k) e1 e2)^2:=by
 let Z:ℝ:=max z0 (4*(m:ℝ)*(n:ℝ)+1)
 have a4:z0<=Z:=le_max_left _ _;have a5:4*(m:ℝ)*(n:ℝ)+1<=Z:=le_max_right _ _
 have a6:∀ z ≥ z0,∀ j,1<=qS X z j:=fun z hz j=>by
  unfold qS
  have a7:0<=∑ i:Fin m,X i j^2/(z - X i j^2):=
   sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (by linarith [hX i j])
  linarith
 have a8:∀ z∈Set.Icc z0 Z,1< |z|:=fun z hz=>by
  rw[abs_of_pos (by linarith [hz.1])];linarith [hz.1]
 have a9:∀ z∈Set.Icc z0 Z,∀ j,qS X z j≠0:=fun z hz j=>
  (lt_of_lt_of_le one_pos (a6 z hz.1 j)).ne'
 let b4:ℝ->ℝ:=fun z=>
  eig (qV X z) ⟨m - 1,Nat.sub_lt hm one_pos⟩
 have b5:ContinuousOn b4 (Set.Icc z0 Z):=
  y3 (qU X) b4
   (y2 X hX a8 a9)
   (fun z1 z2=>zX hm (qV X z1) (qV X z2))
 have b6:b4 z0< 0:=by
  let b7:=zh0 X
  let u:=zG b7 ⟨0,hm⟩
  have b8:dotProduct u u=1:=by simpa[u] using zI b7 ⟨0,hm⟩ ⟨0,hm⟩
  have b9:dotProduct u ((X*Xᴴ)*ᵥ u)=eig b7 ⟨0,hm⟩:=by
   rw[zJ,dotProduct_smul,b8,smul_eq_mul,mul_one]
  have c4:∀ i,z0*qR X z0 i<=z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0:=by
   intro i
   have c5:∀ j:Fin n,z0*(X i j^2/(z0 - X i j^2))<=X i j^2+2/z0:=by
    intro j
    have c6:z0/2<=z0 - X i j^2:=by linarith [hX i j]
    have c7:0< z0 - X i j^2:=by linarith
    have c8:z0*(X i j^2/(z0 - X i j^2)) - X i j^2=X i j^4/(z0 - X i j^2):=by field_simp[c7.ne'];ring
    have c9:X i j^4<=1:=by
     have:X i j^4=(X i j^2)^2:=by ring
     rw[this];exact pow_le_one₀ (sq_nonneg _) (hX i j)
    have d0:X i j^4/(z0 - X i j^2)<=2/z0:=by
     rw[div_le_div_iff₀ c7 (by linarith)]
     have:X i j^4*z0<=1*z0:=mul_le_mul_of_nonneg_right c9 (by linarith)
     linarith
    linarith
   unfold qR;rw[mul_add,mul_one,mul_sum]
   have d1:(∑ j:Fin n,z0*(X i j^2/(z0 - X i j^2)))<=(∑ j:Fin n,X i j^2)+(n:ℝ)*(2/z0):=by
    calc ∑ j:Fin n,z0*(X i j^2/(z0 - X i j^2))
        <=∑ j:Fin n,(X i j^2+2/z0):=sum_le_sum fun j _=>c5 j
      _ =(∑ j:Fin n,X i j^2)+(n:ℝ)*(2/z0):=by
          rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have d2:=hrow i
   have d3:(n:ℝ)*(2/z0)=2*(n:ℝ)/z0:=by ring
   linarith
  have d4:∀ j,qS X z0 j<=1+(v+δd)*(m:ℝ)/z0+2*(m:ℝ)/z0^2:=by
   intro j
   have c5:∀ i:Fin m,X i j^2/(z0 - X i j^2)<=X i j^2/z0+2/z0^2:=by
    intro i
    have c6:z0/2<=z0 - X i j^2:=by linarith [hX i j]
    have c7:0< z0 - X i j^2:=by linarith
    have c8:X i j^2/(z0 - X i j^2) - X i j^2/z0=X i j^4/(z0*(z0 - X i j^2)):=by field_simp[c7.ne',(show z0≠0 by linarith)];ring
    have c9:X i j^4<=1:=by
     have:X i j^4=(X i j^2)^2:=by ring
     rw[this];exact pow_le_one₀ (sq_nonneg _) (hX i j)
    have d0:X i j^4/(z0*(z0 - X i j^2))<=2/z0^2:=by
     rw[div_le_div_iff₀ (mul_pos (by linarith) c7) (sq_pos_of_pos (by linarith))];have h1:X i j^4*z0^2<=1*z0^2:=mul_le_mul_of_nonneg_right c9 (sq_nonneg z0)
     have h2:z0^2<=2*(z0*(z0 - X i j^2)):=by
      have:=mul_le_mul_of_nonneg_left c6 (show 0<=2*z0 by linarith)
      linarith [sq z0]
     linarith
    linarith
   unfold qS
   have d1:(∑ i:Fin m,X i j^2/(z0 - X i j^2))<=(∑ i:Fin m,X i j^2)/z0+2*(m:ℝ)/z0^2:=by
    calc ∑ i:Fin m,X i j^2/(z0 - X i j^2)
        <=∑ i:Fin m,(X i j^2/z0+2/z0^2):=sum_le_sum fun i _=>c5 i
      _ =(∑ i:Fin m,X i j^2)/z0+(m:ℝ)*(2/z0^2):=by
          rw[sum_add_distrib,<-sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ =(∑ i:Fin m,X i j^2)/z0+2*(m:ℝ)/z0^2:=by ring
   have d5:(∑ i:Fin m,X i j^2)/z0<=(v+δd)*(m:ℝ)/z0:=
    div_le_div_of_nonneg_right (hcol j) (by linarith)
   linarith
  have d6:=y1 X (z:=z0)
   (by rw[abs_of_pos (show 0< z0 by linarith)];exact hz0) hX b8
  rw[abs_of_pos (show 0< z0 by linarith),b9] at d6
  have d7:sqrt (eig b7 ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0<=sqrt (∑ j:Fin n,(∑ i:Fin m,qT X z0 i j*u i)^2):=by
   linarith [(abs_le.mp d6).1]
  have d8:(sqrt (eig b7 ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2<=∑ j:Fin n,(∑ i:Fin m,qT X z0 i j*u i)^2:=by
   have h1:=pow_le_pow_left₀ (sub_nonneg.mpr hlam_ge) d7 2;rwa[sq_sqrt (sum_nonneg fun j _=>sq_nonneg _)] at h1
  let B2:=1+(v+δd)*(m:ℝ)/z0+2*(m:ℝ)/z0^2
  have d9:0< B2:=by dsimp[B2];positivity
  have e3:(∑ i:Fin m,z0*qR X z0 i*u i^2)<=z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0:=by
   calc ∑ i:Fin m,z0*qR X z0 i*u i^2
       <=∑ i:Fin m,(z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0)*u i^2:=
         sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (c4 i) (sq_nonneg _)
     _ =(z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0)*(∑ i:Fin m,u i^2):=by
         rw[<-mul_sum]
     _ =z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0:=by
         have e4:∑ i:Fin m,u i^2=1:=by simpa[dotProduct,sq] using b8
         rw[e4,mul_one]
  have e5:B2⁻¹*(sqrt (eig b7 ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2<=∑ j:Fin n,(qS X z0 j)⁻¹*(∑ i:Fin m,qT X z0 i j*u i)^2:=by
   calc B2⁻¹*(sqrt (eig b7 ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2
       <=B2⁻¹*(∑ j:Fin n,(∑ i:Fin m,qT X z0 i j*u i)^2):=
         mul_le_mul_of_nonneg_left d8 (inv_nonneg.mpr d9.le)
     _ =∑ j:Fin n,B2⁻¹*(∑ i:Fin m,qT X z0 i j*u i)^2:=mul_sum _ _ _
     _ <=∑ j:Fin n,(qS X z0 j)⁻¹*(∑ i:Fin m,qT X z0 i j*u i)^2:=by
         refine sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (sq_nonneg _);exact inv_anti₀ (lt_of_lt_of_le one_pos (a6 z0 le_rfl j)) (d4 j)
  have e6:dotProduct u (qU X z0*ᵥ u)< 0:=by
   rw[qW]
   have e7:z0+(v+δd)*(n:ℝ)+2*(n:ℝ)/z0 <
     B2⁻¹*(sqrt (eig b7 ⟨0,hm⟩) - 2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2:=by
    rw[inv_mul_eq_div,lt_div_iff₀ d9];exact hstrict
   linarith
  have e8:=zR hm (qV X z0) u;rw[b8,mul_one] at e8;exact lt_of_le_of_lt e8 e6
 have e9:0< b4 Z:=by
  let f3:=qV X Z
  let u:=zG f3 ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have b8:dotProduct u u=1:=by
   simpa[u] using zI f3 ⟨m - 1,Nat.sub_lt hm one_pos⟩ ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have e4:∑ i:Fin m,u i^2=1:=by simpa[dotProduct,sq] using b8
  have f4:b4 Z=dotProduct u (qU X Z*ᵥ u):=by
   dsimp[b4,u];rw[zJ,dotProduct_smul,b8,smul_eq_mul,mul_one]
  rw[f4,qW];have f5:2<=Z:=le_trans hz0 a4
  have h1:Z<=∑ i:Fin m,Z*qR X Z i*u i^2:=by
   have f6:∀ i,Z<=Z*qR X Z i:=fun i=>by
    have a7:0<=∑ j:Fin n,X i j^2/(Z - X i j^2):=
     sum_nonneg fun j _=>div_nonneg (sq_nonneg _) (by linarith [hX i j])
    unfold qR
    have:=mul_le_mul_of_nonneg_left
     (show (1:ℝ)<=1+∑ j:Fin n,X i j^2/(Z - X i j^2) by linarith)
     (show 0<=Z by linarith)
    linarith
   calc Z=∑ i:Fin m,Z*u i^2:=by rw[<-mul_sum,e4,mul_one]
     _ <=∑ i:Fin m,Z*qR X Z i*u i^2:=
         sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (f6 i) (sq_nonneg _)
  have h2:(∑ j:Fin n,(qS X Z j)⁻¹*(∑ i:Fin m,qT X Z i j*u i)^2)<=4*(m:ℝ)*(n:ℝ):=by
   have f7:∀ i j,qT X Z i j^2<=4:=fun i j=>by
    have c6:Z/2<=Z - X i j^2:=by linarith [hX i j]
    have c7:0< Z - X i j^2:=by linarith
    have f8:|qT X Z i j| <=2:=by
     unfold qT;rw[abs_div,abs_mul,abs_of_pos (by linarith),abs_of_pos c7,div_le_iff₀ c7];have f9:|X i j| <=1:=abs_le_one_iff_mul_self_le_one.mpr (by simpa[sq] using hX i j);have h1:=mul_le_mul_of_nonneg_left f9 (show 0<=Z by linarith);linarith
    have g0:=pow_le_pow_left₀ (abs_nonneg _) f8 2;rw[sq_abs] at g0;linarith
   calc ∑ j:Fin n,(qS X Z j)⁻¹*(∑ i:Fin m,qT X Z i j*u i)^2
       <=∑ j:Fin n,1*(∑ i:Fin m,qT X Z i j*u i)^2:=by
         refine sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (sq_nonneg _);exact inv_le_one_of_one_le₀ (a6 Z a4 j)
     _ <=∑ j:Fin n,(∑ i:Fin m,qT X Z i j^2)*(∑ i:Fin m,u i^2):=by
         simp_rw[one_mul]
         exact sum_le_sum fun j _=>
           sum_mul_sq_le_sq_mul_sq univ (fun i=>qT X Z i j) u
     _ <=∑ _j:Fin n,∑ _i:Fin m,(4:ℝ):=by
         simp_rw[e4,mul_one];exact sum_le_sum fun j _=>sum_le_sum fun i _=>f7 i j
     _ =4*(m:ℝ)*(n:ℝ):=by
         simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  linarith
 have g1:(0:ℝ)∈Set.Icc (b4 z0) (b4 Z):=⟨b6.le,e9.le⟩
 obtain ⟨zstar,hzstar_mem,hzstar_zero⟩:=
  intermediate_value_Icc a4 b5 g1
 let g2:=qV X zstar
 let g3:=zG g2 ⟨m - 1,Nat.sub_lt hm one_pos⟩
 have g4:g3≠0:=by
  intro h0;have h1:=zI g2 ⟨m - 1,Nat.sub_lt hm one_pos⟩ ⟨m - 1,Nat.sub_lt hm one_pos⟩;simp[g3,h0] at h1
 have g5:qU X zstar*ᵥ g3=0:=by
  have h1:=zJ g2 ⟨m - 1,Nat.sub_lt hm one_pos⟩;have h2:eig g2 ⟨m - 1,Nat.sub_lt hm one_pos⟩=0:=hzstar_zero;simpa[g3,h2] using h1
 obtain ⟨f,hf_ne,hfeig⟩:=
  qY hn X (a8 zstar hzstar_mem) hX (a9 zstar hzstar_mem) g4 g5
 intro k
 have e8:z0^(2*k)<=|zstar| ^(2*k):=by
  have h1:z0<=|zstar|:=by rw[abs_of_pos (by linarith [hzstar_mem.1])];exact hzstar_mem.1
  exact pow_le_pow_left₀ (by linarith) h1 (2*k)
 exact e8.trans (qZ X hf_ne hfeig k)
lemma y5 {m n:ℕ} (hm:0< m) (hn:0< n)
  (X:Matrix (Fin m) (Fin n) ℝ) {v δd z0:ℝ} (hz0:2<=z0)
  (hX:∀ i j,X i j^2<=1)
  (hrow:∀ i:Fin m,(v - δd)*(n:ℝ)<=∑ j:Fin n,X i j^2)
  (hcol:∀ j:Fin n,∑ i:Fin m,X i j^2<=(v+δd)*(m:ℝ))
  (hD2_pos:(v+δd)*(m:ℝ)/z0< 1)
  (hstrict:(sqrt (eig (zh0 X) ⟨m - 1,Nat.sub_lt hm one_pos⟩)+2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2 <
   ((v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0)*(1 - (v+δd)*(m:ℝ)/z0)) :
  ∀ k:ℕ,z0^(2*k)<=∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ X^k) e1 e2)^2:=by
 let Z:ℝ:=max z0 ((n:ℝ)+1)
 have a4:z0<=Z:=le_max_left _ _;have a5:(n:ℝ)+1<=Z:=le_max_right _ _
 have a6:∀ z ≤ -z0,∀ j,1 - (v+δd)*(m:ℝ)/z0<=qS X z j:=fun z hz j=>by
  have hw:z0<=-z:=by linarith
  have a7:∀ i:Fin m,-(X i j^2/z0)<=X i j^2/(z - X i j^2):=fun i=>by
   have a8:z0<=-z+X i j^2:=by linarith [sq_nonneg (X i j)]
   have h1:X i j^2/(-z+X i j^2)<=X i j^2/z0:=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) a8
   have a9:X i j^2/(z - X i j^2)=-(X i j^2/(-z+X i j^2)):=by
    rw[show z - X i j^2=-(-z+X i j^2) by ring,div_neg]
   linarith
  unfold qS
  have b4:-((∑ i:Fin m,X i j^2)/z0)<=∑ i:Fin m,X i j^2/(z - X i j^2):=by
   calc -((∑ i:Fin m,X i j^2)/z0)
       =∑ i:Fin m,-(X i j^2/z0):=by rw[sum_div,sum_neg_distrib]
     _ <=∑ i:Fin m,X i j^2/(z - X i j^2):=sum_le_sum fun i _=>a7 i
  have b5:(∑ i:Fin m,X i j^2)/z0<=(v+δd)*(m:ℝ)/z0:=
   div_le_div_of_nonneg_right (hcol j) (by linarith)
  linarith
 have b6:∀ z∈Set.Icc (-Z) (-z0),1< |z|:=fun z hz=>by
  rw[abs_of_neg (by linarith [hz.2])];linarith [hz.2]
 have b7:∀ z∈Set.Icc (-Z) (-z0),∀ j,qS X z j≠0:=fun z hz j=>by
  have h1:=a6 z hz.2 j;linarith
 let b8:ℝ->ℝ:=fun z=>eig (qV X z) ⟨0,hm⟩
 have b9:ContinuousOn b8 (Set.Icc (-Z) (-z0)):=
  y3 (qU X) b8
   (y2 X hX b6 b7)
   (fun z1 z2=>zW hm (qV X z1) (qV X z2))
 have c4:0< b8 (-z0):=by
  let c5:=zh0 X
  let u:=zG c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have c6:dotProduct u u=1:=by
   simpa[u] using zI c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩ ⟨m - 1,Nat.sub_lt hm one_pos⟩
  have c7:∑ i:Fin m,u i^2=1:=by simpa[dotProduct,sq] using c6
  have c8:dotProduct u ((X*Xᴴ)*ᵥ u)=eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩:=by
   rw[zJ,dotProduct_smul,c6,smul_eq_mul,mul_one]
  have c9:∀ i,(v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0<=(-z0)*qR X (-z0) i:=by
   intro i
   have a7:∀ j:Fin n,X i j^2 - 1/z0<=(-z0)*(X i j^2/(-z0 - X i j^2)):=by
    intro j
    have d0:0< z0+X i j^2:=by linarith [sq_nonneg (X i j)]
    have d1:(-z0)*(X i j^2/(-z0 - X i j^2))=X i j^2 - X i j^4/(z0+X i j^2):=by
     have d2:-z0 - X i j^2≠0:=by linarith [sq_nonneg (X i j)]
     field_simp[d2,d0.ne'];ring
    have d3:X i j^4<=1:=by
     have:X i j^4=(X i j^2)^2:=by ring
     rw[this];exact pow_le_one₀ (sq_nonneg _) (hX i j)
    have d4:X i j^4/(z0+X i j^2)<=1/z0:=by
     rw[div_le_div_iff₀ d0 (by linarith)];have h1:X i j^4*z0<=1*z0:=mul_le_mul_of_nonneg_right d3 (by linarith);linarith [sq_nonneg (X i j)]
    linarith
   unfold qR;rw[mul_add,mul_one,mul_sum]
   have b4:(∑ j:Fin n,X i j^2) - (n:ℝ)/z0<=∑ j:Fin n,(-z0)*(X i j^2/(-z0 - X i j^2)):=by
    calc (∑ j:Fin n,X i j^2) - (n:ℝ)/z0
        =∑ j:Fin n,(X i j^2 - 1/z0):=by
            rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      _ <=∑ j:Fin n,(-z0)*(X i j^2/(-z0 - X i j^2)):=
          sum_le_sum fun j _=>a7 j
   linarith [hrow i]
  have d5:=y1 X (z:=-z0)
   (by rw[abs_neg,abs_of_pos (show 0< z0 by linarith)];exact hz0) hX c6
  rw[abs_neg,abs_of_pos (show 0< z0 by linarith),c8] at d5
  have d6:sqrt (∑ j:Fin n,(∑ i:Fin m,qT X (-z0) i j*u i)^2)<=sqrt (eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩)+2*sqrt ((m:ℝ)*(n:ℝ))/z0:=by
   linarith [(abs_le.mp d5).2]
  have d7:∑ j:Fin n,(∑ i:Fin m,qT X (-z0) i j*u i)^2<=(sqrt (eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩)+2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2:=by
   have h1:=pow_le_pow_left₀ (sqrt_nonneg _) d6 2;rwa[sq_sqrt (sum_nonneg fun j _=>sq_nonneg _)] at h1
  let c2:=1 - (v+δd)*(m:ℝ)/z0
  have d8:0< c2:=by dsimp[c2];linarith
  have d9:(v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0<=∑ i:Fin m,(-z0)*qR X (-z0) i*u i^2:=by
   calc (v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0
       =∑ i:Fin m,((v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0)*u i^2:=by
           rw[<-mul_sum,c7,mul_one]
     _ <=∑ i:Fin m,(-z0)*qR X (-z0) i*u i^2:=
         sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (c9 i) (sq_nonneg _)
  have e3:(∑ j:Fin n,(qS X (-z0) j)⁻¹*(∑ i:Fin m,qT X (-z0) i j*u i)^2)<=c2⁻¹*(sqrt (eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩)+2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2:=by
   calc ∑ j:Fin n,(qS X (-z0) j)⁻¹*(∑ i:Fin m,qT X (-z0) i j*u i)^2
       <=∑ j:Fin n,c2⁻¹*(∑ i:Fin m,qT X (-z0) i j*u i)^2:=by
         refine sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (sq_nonneg _);exact inv_anti₀ d8 (a6 (-z0) le_rfl j)
     _ =c2⁻¹*(∑ j:Fin n,(∑ i:Fin m,qT X (-z0) i j*u i)^2):=by
         rw[<-mul_sum]
     _ <=c2⁻¹*(sqrt (eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩)+
           2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2:=
         mul_le_mul_of_nonneg_left d7 (inv_nonneg.mpr d8.le)
  have e4:0< dotProduct u (qU X (-z0)*ᵥ u):=by
   rw[qW]
   have e5:c2⁻¹*(sqrt (eig c5 ⟨m - 1,Nat.sub_lt hm one_pos⟩)+2*sqrt ((m:ℝ)*(n:ℝ))/z0)^2 <
     (v - δd)*(n:ℝ) - z0 - (n:ℝ)/z0:=by
    rw[inv_mul_eq_div,div_lt_iff₀ d8];exact hstrict
   linarith
  have e6:=zQ hm (qV X (-z0)) u;rw[c6,mul_one] at e6;exact lt_of_lt_of_le e4 e6
 have e7:b8 (-Z)< 0:=by
  let e8:=qV X (-Z)
  let u:=zG e8 ⟨0,hm⟩
  have c6:dotProduct u u=1:=by simpa[u] using zI e8 ⟨0,hm⟩ ⟨0,hm⟩
  have c7:∑ i:Fin m,u i^2=1:=by simpa[dotProduct,sq] using c6
  have e9:b8 (-Z)=dotProduct u (qU X (-Z)*ᵥ u):=by
   dsimp[b8,u];rw[zJ,dotProduct_smul,c6,smul_eq_mul,mul_one]
  rw[e9,qW]
  have h1:(∑ i:Fin m,(-Z)*qR X (-Z) i*u i^2)<=-1:=by
   have f3:∀ i,(-Z)*qR X (-Z) i<=-1:=fun i=>by
    have a7:∀ j:Fin n,(-Z)*(X i j^2/(-Z - X i j^2))<=1:=fun j=>by
     have d0:0< Z+X i j^2:=by linarith [sq_nonneg (X i j)]
     have f4:(-Z)*(X i j^2/(-Z - X i j^2))=Z*X i j^2/(Z+X i j^2):=by
      have d2:-Z - X i j^2≠0:=by linarith [sq_nonneg (X i j)]
      field_simp[d2,d0.ne'];ring
     rw[f4,div_le_one d0]
     have:Z*X i j^2<=Z*1:=mul_le_mul_of_nonneg_left (hX i j) (by linarith)
     linarith [sq_nonneg (X i j)]
    unfold qR;rw[mul_add,mul_one,mul_sum]
    have b4:(∑ j:Fin n,(-Z)*(X i j^2/(-Z - X i j^2)))<=(n:ℝ):=by
     calc ∑ j:Fin n,(-Z)*(X i j^2/(-Z - X i j^2))
         <=∑ _j:Fin n,(1:ℝ):=sum_le_sum fun j _=>a7 j
       _ =(n:ℝ):=by simp
    linarith
   calc ∑ i:Fin m,(-Z)*qR X (-Z) i*u i^2
       <=∑ i:Fin m,(-1:ℝ)*u i^2:=
         sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (f3 i) (sq_nonneg _)
     _ =-1:=by rw[<-mul_sum,c7,mul_one]
  have h2:0<=∑ j:Fin n,(qS X (-Z) j)⁻¹*(∑ i:Fin m,qT X (-Z) i j*u i)^2:=by
   refine sum_nonneg fun j _=>mul_nonneg (inv_nonneg.mpr ?_) (sq_nonneg _)
   have:=a6 (-Z) (by linarith) j;linarith
  linarith
 have f5:(0:ℝ)∈Set.Icc (b8 (-Z)) (b8 (-z0)):=⟨e7.le,c4.le⟩
 obtain ⟨zstar,hzstar_mem,hzstar_zero⟩:=
  intermediate_value_Icc (by linarith:-Z<=-z0) b9 f5
 let f6:=qV X zstar
 let f7:=zG f6 ⟨0,hm⟩
 have f8:f7≠0:=by
  intro h0;have h1:=zI f6 ⟨0,hm⟩ ⟨0,hm⟩;simp[f7,h0] at h1
 have f9:qU X zstar*ᵥ f7=0:=by
  have h1:=zJ f6 ⟨0,hm⟩;have h2:eig f6 ⟨0,hm⟩=0:=hzstar_zero;simpa[f7,h2] using h1
 obtain ⟨f,hf_ne,hfeig⟩:=
  qY hn X (b6 zstar hzstar_mem) hX (b7 zstar hzstar_mem) f8 f9
 intro k
 have e6:z0^(2*k)<=|zstar| ^(2*k):=by
  have h1:z0<=|zstar|:=by
   rw[abs_of_neg (by linarith [hzstar_mem.2])];linarith [hzstar_mem.2]
  exact pow_le_pow_left₀ (by linarith) h1 (2*k)
 exact e6.trans (qZ X hf_ne hfeig k)
def y6 (α:Type*) (r:ℕ):(Fin (r+1)->α) ≃ (Fin r->α) × α where
 toFun f:=(Fin.init f,f (Fin.last r))
 invFun p:=Fin.snoc (α:=fun _=>α) p.1 p.2
 left_inv f:=Fin.snoc_init_self f
 right_inv p:=Prod.ext (by funext i;simp[Fin.init,Fin.snoc_castSucc]) (by simp[Fin.snoc_last])
abbrev y7 {m n k:ℕ} (i0 ik:Fin m) (j0 jk:Fin n)
  (u:Fin (k+1)->Fin m) (w:Fin k->Fin n):Prop:=
 u 0=i0/\u (Fin.last k)=ik/\
 (∀ hk:0< k,w ⟨k - 1,Nat.sub_lt hk one_pos⟩=jk/\w ⟨0,hk⟩≠j0)/\
 (∀ r:Fin k,u r.castSucc≠u r.succ)/\
 (∀ r:Fin k,1<=r.val->w ⟨r.val - 1,by omega⟩≠w r)
lemma y8 {m n:ℕ} (X:Matrix (Fin m) (Fin n) ℝ) :
  ∀ k:ℕ,1<=k->∀ i0 ik:Fin m,∀ j0 jk:Fin n,(qQ X^k) (i0,j0) (ik,jk)=∑ u:Fin (k+1)->Fin m,∑ w:Fin k->Fin n,if y7 i0 ik j0 jk u w then
      ∏ r:Fin k,X (u r.castSucc) (w r)*X (u r.succ) (w r)
     else 0:=by
 classical
 intro k hk
 induction k with
 | zero=>omega
 | succ k ih=>
  cases k with
  | zero=>
   intro i0 i1 j0 j1;rw[pow_one]
   have a4:(∑ u:Fin 2->Fin m,∑ w:Fin 1->Fin n,if y7 i0 i1 j0 j1 u w then
       ∏ r:Fin 1,X (u r.castSucc) (w r)*X (u r.succ) (w r)
      else 0)=
     if i0≠i1/\j0≠j1 then X i0 j1*X i1 j1 else 0:=by
    let u0:Fin 2->Fin m:=![i0,i1]
    let w0:Fin 1->Fin n:=![j1]
    have a5:∀ u:Fin 2->Fin m,(∑ w:Fin 1->Fin n,if y7 i0 i1 j0 j1 u w then
       ∏ r:Fin 1,X (u r.castSucc) (w r)*X (u r.succ) (w r) else 0)=
      if u=u0/\i0≠i1/\j0≠j1 then X i0 j1*X i1 j1 else 0:=by
     intro u
     have a6:∀ w:Fin 1->Fin n,(if y7 i0 i1 j0 j1 u w then
        ∏ r:Fin 1,X (u r.castSucc) (w r)*X (u r.succ) (w r) else 0)=
       if w=w0/\u=u0/\i0≠i1/\j0≠j1 then X i0 j1*X i1 j1 else 0:=by
      intro w
      have a7:y7 i0 i1 j0 j1 u w↔w=w0/\u=u0/\i0≠i1/\j0≠j1:=by
       constructor
       ·rintro ⟨h0,h1,h2,h3,_⟩
        rcases h2 one_pos with ⟨hw1,hw0⟩;refine ⟨?_,?_,?_,hw1 ▸ hw0.symm⟩
        ·funext r;fin_cases r;simpa[w0] using hw1
        ·funext r;fin_cases r
         ·simpa[u0] using h0
         ·simpa[u0] using h1
        ·have a8:=h3 0
         have a9:(0:Fin 1).castSucc=0:=rfl;have b4:(0:Fin 1).succ=Fin.last 1:=rfl;rw[a9,b4,h0,h1] at a8;exact a8
       ·rintro ⟨rfl,rfl,hi,hj⟩
        refine ⟨rfl,rfl,fun _=>⟨rfl,hj.symm⟩,fun r=>?_,fun r h1=>by omega⟩
        fin_cases r;exact hi
      by_cases h:y7 i0 i1 j0 j1 u w
      ·rw[if_pos h,if_pos (a7.mp h)]
       rcases a7.mp h with ⟨rfl,rfl,_,_⟩;simp[u0,w0]
      ·rw[if_neg h,if_neg (mt a7.mpr h)]
     simp_rw[a6]
     by_cases hc:u=u0/\i0≠i1/\j0≠j1
     ·simp[hc]
     ·simp[hc]
    simp_rw[a5]
    by_cases hc:i0≠i1/\j0≠j1
    ·simp[hc]
    ·simp[hc]
   rw[a4];rfl
  | succ k'=>
   intro i0 ik2 j0 jk2;have b5:1<=k'+1:=Nat.succ_le_succ (Nat.zero_le k');rw[pow_succ,Matrix.mul_apply,Fintype.sum_prod_type];simp_rw[ih b5]
   have b6:(∑ u:Fin (k'+2+1)->Fin m,∑ w:Fin (k'+2)->Fin n,if y7 i0 ik2 j0 jk2 u w then
       ∏ r:Fin (k'+2),X (u r.castSucc) (w r)*X (u r.succ) (w r)
      else 0)=
     ∑ im:Fin m,∑ jm:Fin n,(∑ u:Fin (k'+1+1)->Fin m,∑ w:Fin (k'+1)->Fin n,if y7 i0 im j0 jm u w then
        ∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r)
       else 0)*qQ X (im,jm) (ik2,jk2):=by
    rw[Fintype.sum_equiv (y6 (Fin m) (k'+2)) _
     (fun p=>∑ w:Fin (k'+2)->Fin n,if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) p.1 p.2) w then
       ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) p.1 p.2 r.castSucc) (w r)*X (Fin.snoc (α:=fun _=>Fin m) p.1 p.2 r.succ) (w r)
      else 0) (fun u=>by
       simp only[y6,Equiv.coe_fn_mk,Fin.snoc_init_self])]
    rw[Fintype.sum_prod_type]
    have b7:∀ (u:Fin (k'+2)->Fin m) (a:Fin m),(∑ w:Fin (k'+2)->Fin n,if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a) w then
        ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc) (w r)*X (Fin.snoc (α:=fun _=>Fin m) u a r.succ) (w r)
       else 0)=
      ∑ w:Fin (k'+1)->Fin n,∑ b:Fin n,if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
         (Fin.snoc (α:=fun _=>Fin n) w b) then
        ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc)
          (Fin.snoc (α:=fun _=>Fin n) w b r)*
         X (Fin.snoc (α:=fun _=>Fin m) u a r.succ)
          (Fin.snoc (α:=fun _=>Fin n) w b r)
       else 0:=by
     intro u a
     rw[Fintype.sum_equiv (y6 (Fin n) (k'+1)) _
      (fun q=>if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
         (Fin.snoc (α:=fun _=>Fin n) q.1 q.2) then
        ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc)
          (Fin.snoc (α:=fun _=>Fin n) q.1 q.2 r)*
         X (Fin.snoc (α:=fun _=>Fin m) u a r.succ)
          (Fin.snoc (α:=fun _=>Fin n) q.1 q.2 r)
       else 0) (fun w=>by
        simp only[y6,Equiv.coe_fn_mk,Fin.snoc_init_self])]
     exact Fintype.sum_prod_type _
    simp_rw[b7]
    have b8:∀ u:Fin (k'+2)->Fin m,(∑ a:Fin m,∑ w:Fin (k'+1)->Fin n,∑ b:Fin n,if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
         (Fin.snoc (α:=fun _=>Fin n) w b) then
        ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc) (Fin.snoc (α:=fun _=>Fin n) w b r)*X (Fin.snoc (α:=fun _=>Fin m) u a r.succ) (Fin.snoc (α:=fun _=>Fin n) w b r)
       else 0)=
      ∑ w:Fin (k'+1)->Fin n,if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
        (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
       else 0:=by
     intro u
     have ha:∀ a:Fin m,∀ w:Fin (k'+1)->Fin n,∀ b:Fin n,y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
        (Fin.snoc (α:=fun _=>Fin n) w b)↔
       a=ik2/\b=jk2/\y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2:=by
      intro a w b
      have b9:Fin.snoc (α:=fun _=>Fin m) u a 0=u 0:=by
       simp
      have c4:Fin.snoc (α:=fun _=>Fin m) u a (Fin.last (k'+2))=a:=by
       simp[Fin.snoc_last]
      have c5:Fin.snoc (α:=fun _=>Fin n) w b ⟨k'+1,by omega⟩=b:=by
       have c6:(⟨k'+1,by omega⟩:Fin (k'+2))=Fin.last (k'+1):=rfl;rw[c6];simp[Fin.snoc_last]
      have c7:Fin.snoc (α:=fun _=>Fin n) w b ⟨0,by omega⟩=w ⟨0,by omega⟩:=by
       simp
      constructor
      ·rintro ⟨h0,hl,hjk,hstep,hwstep⟩
       have c8:a=ik2:=by rw[<-c4];exact hl
       rcases hjk (by omega) with ⟨hb_eq',hw0_ne⟩
       have c9:b=jk2:=by rw[<-c5];exact hb_eq'
       subst c8;subst c9
       refine ⟨rfl,rfl,⟨?_,rfl,fun _=>⟨rfl,?_⟩,fun r=>?_,fun r h1=>?_⟩,?_,?_⟩
       ·rw[<-b9];exact h0
       ·rw[<-c7];exact hw0_ne
       ·have hs:=hstep r.castSucc
        rw[<-Fin.castSucc_succ] at hs;simpa only[Fin.snoc_castSucc] using hs
       ·have hs:=hwstep r.castSucc h1
        have d0:=r.isLt
        have d1:Fin.snoc (α:=fun _=>Fin n) w b ⟨r.castSucc.val - 1,by simp;omega⟩=w ⟨r.val - 1,by omega⟩:=by
         have d2:(⟨r.castSucc.val - 1,by simp;omega⟩:Fin (k'+2))=(⟨r.val - 1,by omega⟩:Fin (k'+1)).castSucc:=Fin.ext (by simp)
         rw[d2];exact Fin.snoc_castSucc (α:=fun _=>Fin n) b w ⟨r.val - 1,by omega⟩
        have d3:Fin.snoc (α:=fun _=>Fin n) w b r.castSucc=w r:=
         Fin.snoc_castSucc (α:=fun _=>Fin n) b w r
        rwa[d1,d3] at hs
       ·have hs:=hstep (Fin.last (k'+1))
        simpa[Fin.snoc_castSucc,Fin.snoc_last] using hs
       ·have hs:=hwstep (Fin.last (k'+1)) (by simp[Fin.last])
        have d1:Fin.snoc (α:=fun _=>Fin n) w b ⟨(Fin.last (k'+1)).val - 1,by omega⟩=w (Fin.last k'):=by
         have d2:(⟨(Fin.last (k'+1)).val - 1,by omega⟩:Fin (k'+2))=(Fin.last k').castSucc:=Fin.ext (by simp[Fin.last])
         rw[d2];exact Fin.snoc_castSucc (α:=fun _=>Fin n) b w (Fin.last k')
        have d3:Fin.snoc (α:=fun _=>Fin n) w b (Fin.last (k'+1))=b:=by
         simp[Fin.snoc_last]
        rwa[d1,d3] at hs
      ·rintro ⟨rfl,rfl,⟨h0,_,hjk,hstep,hwstep⟩,hune,hwne⟩
       refine ⟨by rw[b9];exact h0,c4,fun _=>⟨c5,?_⟩,fun r=>?_,fun r h1=>?_⟩
       ·rw[c7];exact (hjk (by omega)).2
       ·refine Fin.lastCases ?_ (fun r'=>?_) r
        ·simpa[Fin.snoc_castSucc,Fin.snoc_last] using hune
        ·rw[<-Fin.castSucc_succ]
         simpa only[Fin.snoc_castSucc] using hstep r'
       ·by_cases hr:r.val< k'+1
        ·have d1:Fin.snoc (α:=fun _=>Fin n) w b ⟨r.val - 1,by omega⟩=w ⟨r.val - 1,by omega⟩:=by
          have d2:(⟨r.val - 1,by omega⟩:Fin (k'+2))=(⟨r.val - 1,by omega⟩:Fin (k'+1)).castSucc:=Fin.ext (by simp)
          rw[d2];exact Fin.snoc_castSucc (α:=fun _=>Fin n) b w ⟨r.val - 1,by omega⟩
         have d3:Fin.snoc (α:=fun _=>Fin n) w b r=w ⟨r.val,hr⟩:=by
          have d2:r=(⟨r.val,hr⟩:Fin (k'+1)).castSucc:=Fin.ext rfl
          exact (congrArg (Fin.snoc (α:=fun _=>Fin n) w b) d2).trans
           (Fin.snoc_castSucc (α:=fun _=>Fin n) b w ⟨r.val,hr⟩)
         rw[d1,d3];exact hwstep ⟨r.val,hr⟩ h1
        ·have d4:r=Fin.last (k'+1):=Fin.ext (by simp[Fin.last];omega)
         subst d4
         have d1:Fin.snoc (α:=fun _=>Fin n) w b ⟨(Fin.last (k'+1)).val - 1,by omega⟩=w (Fin.last k'):=by
          have d2:(⟨(Fin.last (k'+1)).val - 1,by omega⟩:Fin (k'+2))=(Fin.last k').castSucc:=Fin.ext (by simp[Fin.last])
          rw[d2];exact Fin.snoc_castSucc (α:=fun _=>Fin n) b w (Fin.last k')
         have d3:Fin.snoc (α:=fun _=>Fin n) w b (Fin.last (k'+1))=b:=by
          simp[Fin.snoc_last]
         rw[d1,d3];exact hwne
     have d5:∀ w:Fin (k'+1)->Fin n,(∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u ik2 r.castSucc) (Fin.snoc (α:=fun _=>Fin n) w jk2 r)*X (Fin.snoc (α:=fun _=>Fin m) u ik2 r.succ) (Fin.snoc (α:=fun _=>Fin n) w jk2 r))=(∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2):=by
      intro w;rw[Fin.prod_univ_castSucc];congr 1
      ·refine prod_congr rfl fun r _=>?_
       rw[<-Fin.castSucc_succ];simp only[Fin.snoc_castSucc]
      ·simp[Fin.snoc_castSucc,Fin.snoc_last]
     have d6:∀ a:Fin m,(∑ w:Fin (k'+1)->Fin n,∑ b:Fin n,if y7 i0 ik2 j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
          (Fin.snoc (α:=fun _=>Fin n) w b) then
         ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc) (Fin.snoc (α:=fun _=>Fin n) w b r)*X (Fin.snoc (α:=fun _=>Fin m) u a r.succ) (Fin.snoc (α:=fun _=>Fin n) w b r)
        else 0)=
       if a=ik2 then
        ∑ w:Fin (k'+1)->Fin n,if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
          (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
         else 0
       else 0:=by
      intro a
      by_cases hae:a=ik2
      ·subst hae;rw[if_pos rfl]
       refine sum_congr rfl fun w _=>?_
       have d7:∀ b:Fin n,(if y7 i0 a j0 jk2 (Fin.snoc (α:=fun _=>Fin m) u a)
           (Fin.snoc (α:=fun _=>Fin n) w b) then
          ∏ r:Fin (k'+2),X (Fin.snoc (α:=fun _=>Fin m) u a r.castSucc) (Fin.snoc (α:=fun _=>Fin n) w b r)*X (Fin.snoc (α:=fun _=>Fin m) u a r.succ) (Fin.snoc (α:=fun _=>Fin n) w b r)
         else 0)=
         if b=jk2 then
          if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠a/\w (Fin.last k')≠jk2 then
           (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X a jk2)
          else 0
         else 0:=by
        intro b
        by_cases hbe:b=jk2
        ·subst hbe
         simp only[ha a w b,true_and,d5 w,↓reduceIte]
        ·rw[if_neg hbe,if_neg (fun hc=>hbe (ha a w b |>.mp hc).2.1)]
       simp only[d7,sum_ite_eq',mem_univ,↓reduceIte]
      ·rw[if_neg hae]
       refine sum_eq_zero fun w _=>sum_eq_zero fun b _=>?_;rw[if_neg (fun hc=>hae (ha a w b |>.mp hc).1)]
     simp only[d6,sum_ite_eq',mem_univ,↓reduceIte]
    simp_rw[b8]
    have d8:∀ u:Fin (k'+2)->Fin m,∀ w:Fin (k'+1)->Fin n,(if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
       (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
      else 0)=
      ∑ im:Fin m,∑ jm:Fin n,(if y7 i0 im j0 jm u w then
        ∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r)
       else 0)*qQ X (im,jm) (ik2,jk2):=by
     intro u w
     have h1:∀ im:Fin m,∀ jm:Fin n,(if y7 i0 im j0 jm u w then
        ∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r)
       else 0)*qQ X (im,jm) (ik2,jk2)=
       if im=u (Fin.last (k'+1))/\jm=w (Fin.last k') then
        if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
         (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
        else 0
       else 0:=by
      intro im jm
      by_cases heq:im=u (Fin.last (k'+1))/\jm=w (Fin.last k')
      ·rcases heq with ⟨rfl,rfl⟩
       simp only[qQ,↓reduceIte,true_and]
       by_cases h1:y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w <;>
        by_cases h2:u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 <;>
        simp[h1,h2]
      ·rw[if_neg heq]
       have d9:¬ y7 i0 im j0 jm u w:=by
        rintro ⟨_,hu_l,hw_l,_,_⟩
        exact heq ⟨hu_l.symm,(hw_l (by omega)).1.symm⟩
       simp[d9]
     simp_rw[h1]
     have h2:∀ im:Fin m,(∑ jm:Fin n,if im=u (Fin.last (k'+1))/\jm=w (Fin.last k') then
        if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
         (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
        else 0 else 0)=
       if im=u (Fin.last (k'+1)) then
        if y7 i0 (u (Fin.last (k'+1))) j0 (w (Fin.last k')) u w/\u (Fin.last (k'+1))≠ik2/\w (Fin.last k')≠jk2 then
         (∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r))*(X (u (Fin.last (k'+1))) jk2*X ik2 jk2)
        else 0 else 0:=fun im=>by
      by_cases him:im=u (Fin.last (k'+1)) <;> simp[him]
     simp_rw[h2];simp
    simp_rw[d8]
    have e3:(∑ u:Fin (k'+2)->Fin m,∑ w:Fin (k'+1)->Fin n,∑ im:Fin m,∑ jm:Fin n,(if y7 i0 im j0 jm u w then
         ∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r)
        else 0)*qQ X (im,jm) (ik2,jk2))=
      ∑ im:Fin m,∑ jm:Fin n,∑ u:Fin (k'+2)->Fin m,∑ w:Fin (k'+1)->Fin n,(if y7 i0 im j0 jm u w then
        ∏ r:Fin (k'+1),X (u r.castSucc) (w r)*X (u r.succ) (w r)
       else 0)*qQ X (im,jm) (ik2,jk2):=by
     let F:((Fin (k'+2)->Fin m) × (Fin (k'+1)->Fin n))->(Fin m × Fin n)->ℝ:=
      fun p q=>(if y7 i0 q.1 j0 q.2 p.1 p.2 then
       ∏ r:Fin (k'+1),X (p.1 r.castSucc) (p.2 r)*X (p.1 r.succ) (p.2 r) else 0)*
       qQ X q (ik2,jk2)
     have h1:(∑ p,∑ q,F p q)=∑ q,∑ p,F p q:=sum_comm;simpa[F,Fintype.sum_prod_type] using h1
    rw[e3];refine sum_congr rfl fun im _=>sum_congr rfl fun jm _=>?_;simp_rw[<-sum_mul]
   exact b6.symm
def y9 {m n k:ℕ} (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n)
  (t:Fin (4*k)):Fin m × Fin n:=
 if t.val % 2=0 then (vi ⟨t.val / 2,by omega⟩,vj ⟨t.val / 2,by omega⟩)
 else (vi ⟨t.val / 2+1,by omega⟩,vj ⟨t.val / 2,by omega⟩)
abbrev ya {m n k:ℕ} (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n):Prop:=
 vi 0=vi (Fin.last (2*k))/\
 (∀ r:Fin (2*k),vi r.castSucc≠vi r.succ)/\
 (∀ r:Fin (2*k),1<=r.val->r.val≠k->vj ⟨r.val - 1,by omega⟩≠vj r)
lemma yb {m n k:ℕ} (X:Matrix (Fin m) (Fin n) ℝ)
  (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n) :
  (∏ t:Fin (4*k),X (y9 vi vj t).1 (y9 vi vj t).2)=∏ r:Fin (2*k),X (vi r.castSucc) (vj r)*X (vi r.succ) (vj r):=by
 let a4:Fin (4*k) ≃ Fin (2*k) × Fin 2:=
  {toFun:=fun t=>(⟨t.val / 2,by omega⟩,⟨t.val % 2,Nat.mod_lt _ two_pos⟩)
   invFun:=fun p=>⟨2*p.1.val+p.2.val,by omega⟩
   left_inv:=fun t=>Fin.ext (by dsimp;omega)
   right_inv:=fun ⟨r,b⟩=>by
    ext
    ·dsimp;omega
    ·dsimp;omega }
 rw[Fintype.prod_equiv a4 _
  (fun p=>if p.2.val=0 then X (vi p.1.castSucc) (vj p.1) else X (vi p.1.succ) (vj p.1))
  (fun t=>by
   dsimp[a4,y9]
   split_ifs <;> rfl)]
 rw[Fintype.prod_prod_type];refine prod_congr rfl fun r _=>?_;rw[Fin.prod_univ_two];rfl
lemma yc {m n k:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) (hk:1<=k) :
  z4 p (fun a:Sample m n=>
    ∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ (z5 p a)^k) e1 e2)^2)<=
   (n:ℝ)*∑ vi:Fin (2*k+1)->Fin m,∑ vj:Fin (2*k)->Fin n,if ya vi vj/\∀ i j,zu (y9 vi vj) i j≠1 then
     (p*(1 - p))^(univ.image (y9 vi vj)).card
    else 0:=by
 classical
 have a4:∀ j0:Fin n,z4 p (fun a:Sample m n=>
    ∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ (z5 p a)^k) (i0,j0) (ik,jk))^2)<=
   ∑ vi:Fin (2*k+1)->Fin m,∑ vj:Fin (2*k)->Fin n,if ya vi vj/\∀ i j,zu (y9 vi vj) i j≠1 then
     (p*(1 - p))^(univ.image (y9 vi vj)).card
    else 0:=by
  intro j0
  let a5:(Fin (k+1)->Fin m) × (Fin k->Fin n) × (Fin (k+1)->Fin m) × (Fin k->Fin n)->(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n):=
   fun q=>
    (fun r=>if h:r.val<=k then q.1 ⟨r.val,by omega⟩ else q.2.2.1 ⟨2*k - r.val,by omega⟩,fun r=>if h:r.val< k then q.2.1 ⟨r.val,h⟩ else q.2.2.2 ⟨2*k - 1 - r.val,by omega⟩)
  have a6:∀ a:Sample m n,(∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ (z5 p a)^k) (i0,j0) (ik,jk))^2)=∑ q:(Fin (k+1)->Fin m) × (Fin k->Fin n) × (Fin (k+1)->Fin m) × (Fin k->Fin n),if y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.1 q.2.1/\y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.2.2.1 q.2.2.2 then
      ∏ t:Fin (4*k),z5 p a (y9 (a5 q).1 (a5 q).2 t).1
       (y9 (a5 q).1 (a5 q).2 t).2
     else 0:=by
   intro a
   let X:=z5 p a
   have a7:∀ i0 ik:Fin m,∀ jk:Fin n,((qQ X^k) (i0,j0) (ik,jk))^2=∑ u1:Fin (k+1)->Fin m,∑ w1:Fin k->Fin n,∑ u2:Fin (k+1)->Fin m,∑ w2:Fin k->Fin n,if y7 i0 ik j0 jk u1 w1/\y7 i0 ik j0 jk u2 w2 then
       (∏ r:Fin k,X (u1 r.castSucc) (w1 r)*X (u1 r.succ) (w1 r))*
       (∏ r:Fin k,X (u2 r.castSucc) (w2 r)*X (u2 r.succ) (w2 r))
      else 0:=by
    intro i0 ik jk;rw[sq,y8 X k hk i0 ik j0 jk];simp_rw[sum_mul,mul_sum]
    refine sum_congr rfl fun u1 _=>sum_congr rfl fun w1 _=>
     sum_congr rfl fun u2 _=>sum_congr rfl fun w2 _=>?_
    split_ifs <;> simp_all
   change (∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ X^k) (i0,j0) (ik,jk))^2)=_;simp_rw[a7];simp_rw[Fintype.sum_prod_type]
   have a8:∀ (u1:Fin (k+1)->Fin m) (w1:Fin k->Fin n)
     (u2:Fin (k+1)->Fin m) (w2:Fin k->Fin n),
     u1 (Fin.last k)=u2 (Fin.last k)->
     (∏ r:Fin k,X (u1 r.castSucc) (w1 r)*X (u1 r.succ) (w1 r))*
     (∏ r:Fin k,X (u2 r.castSucc) (w2 r)*X (u2 r.succ) (w2 r))=
     ∏ t:Fin (4*k),X (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).1
      (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).2:=by
    intro u1 w1 u2 w2 hmid;rw[yb]
    have a9:(∏ r:Fin (2*k),X ((a5 (u1,w1,u2,w2)).1 r.castSucc) ((a5 (u1,w1,u2,w2)).2 r)*X ((a5 (u1,w1,u2,w2)).1 r.succ) ((a5 (u1,w1,u2,w2)).2 r))=(∏ r:Fin k,X ((a5 (u1,w1,u2,w2)).1 ⟨r.val,by omega⟩) ((a5 (u1,w1,u2,w2)).2 ⟨r.val,by omega⟩)*X ((a5 (u1,w1,u2,w2)).1 ⟨r.val+1,by omega⟩) ((a5 (u1,w1,u2,w2)).2 ⟨r.val,by omega⟩))*(∏ r:Fin k,X ((a5 (u1,w1,u2,w2)).1 ⟨2*k - 1 - r.val,by omega⟩)
        ((a5 (u1,w1,u2,w2)).2 ⟨2*k - 1 - r.val,by omega⟩)*
       X ((a5 (u1,w1,u2,w2)).1 ⟨2*k - r.val,by omega⟩)
        ((a5 (u1,w1,u2,w2)).2 ⟨2*k - 1 - r.val,by omega⟩)):=by
     let b4:Fin (2*k) ≃ Fin k ⊕ Fin k:=
      {toFun:=fun r=>if h:r.val< k then Sum.inl ⟨r.val,h⟩
        else Sum.inr ⟨2*k - 1 - r.val,by omega⟩
       invFun:=fun s=>match s with
        | Sum.inl r=>⟨r.val,by omega⟩
        | Sum.inr r=>⟨2*k - 1 - r.val,by omega⟩
       left_inv:=fun r=>by
        dsimp
        by_cases h:r.val< k
        ·rw[dif_pos h]
        ·rw[dif_neg h];exact Fin.ext (by dsimp;omega)
       right_inv:=fun s=>by
        cases s with
        | inl r=>dsimp;rw[dif_pos r.isLt]
        | inr r=>dsimp;rw[dif_neg (by omega)];congr 1;exact Fin.ext (by dsimp;omega) }
     let g:Fin k ⊕ Fin k->ℝ:=fun s=>match s with
      | Sum.inl r=>
        X ((a5 (u1,w1,u2,w2)).1 ⟨r.val,by omega⟩) ((a5 (u1,w1,u2,w2)).2 ⟨r.val,by omega⟩)*
        X ((a5 (u1,w1,u2,w2)).1 ⟨r.val+1,by omega⟩) ((a5 (u1,w1,u2,w2)).2 ⟨r.val,by omega⟩)
      | Sum.inr r=>
        X ((a5 (u1,w1,u2,w2)).1 ⟨2*k - 1 - r.val,by omega⟩)
         ((a5 (u1,w1,u2,w2)).2 ⟨2*k - 1 - r.val,by omega⟩)*
        X ((a5 (u1,w1,u2,w2)).1 ⟨2*k - r.val,by omega⟩)
         ((a5 (u1,w1,u2,w2)).2 ⟨2*k - 1 - r.val,by omega⟩)
     rw[Fintype.prod_equiv b4 _ g (fun r=>by
       dsimp[b4,g];split_ifs with h
       ·have ha:r.castSucc=⟨r.val,by omega⟩:=Fin.ext (by simp)
        have hb:r.succ=⟨r.val+1,by omega⟩:=Fin.ext (by simp);have hc:r=⟨r.val,by omega⟩:=Fin.ext rfl
        exact congrArg₂ (· * ·)
         (congrArg₂ X (congrArg (a5 (u1,w1,u2,w2)).1 ha) (congrArg (a5 (u1,w1,u2,w2)).2 hc))
         (congrArg₂ X (congrArg (a5 (u1,w1,u2,w2)).1 hb) (congrArg (a5 (u1,w1,u2,w2)).2 hc))
       ·have ha:r.castSucc=⟨2*k - 1 - (2*k - 1 - r.val),by omega⟩:=Fin.ext (by simp;omega)
        have hb:r.succ=⟨2*k - (2*k - 1 - r.val),by omega⟩:=Fin.ext (by simp;omega);have hc:r=⟨2*k - 1 - (2*k - 1 - r.val),by omega⟩:=Fin.ext (by dsimp;omega)
        exact congrArg₂ (· * ·)
         (congrArg₂ X (congrArg (a5 (u1,w1,u2,w2)).1 ha) (congrArg (a5 (u1,w1,u2,w2)).2 hc))
         (congrArg₂ X (congrArg (a5 (u1,w1,u2,w2)).1 hb) (congrArg (a5 (u1,w1,u2,w2)).2 hc)))]
     exact Fintype.prod_sum_type g
    rw[a9];congr 1
    ·refine prod_congr rfl fun r _=>?_
     dsimp[a5];rw[dif_pos (by omega:r.val<=k),dif_pos r.isLt,dif_pos (by omega:r.val+1<=k)];rfl
    ·refine prod_congr rfl fun r _=>?_
     dsimp[a5]
     rw[dif_neg (by omega:¬ 2*k - 1 - r.val< k),dif_neg (by omega:¬ 2*k - r.val<=k)]
     have b5:(⟨2*k - 1 - (2*k - 1 - r.val),by omega⟩:Fin k)=r:=Fin.ext (by dsimp;omega);have b6:(⟨2*k - (2*k - r.val),by omega⟩:Fin (k+1))=r.castSucc:=Fin.ext (by simp;omega);rw[b5,b6]
     by_cases hlast:2*k - 1 - r.val<=k
     ·rw[dif_pos hlast]
      have b7:r.val=k - 1:=by omega
      have h1:(⟨2*k - 1 - r.val,by omega⟩:Fin (k+1))=Fin.last k:=Fin.ext (by simp[Fin.last];omega);have h2:r.succ=Fin.last k:=Fin.ext (by simp[Fin.last];omega);rw[h1,hmid,<-h2];ring
     ·rw[dif_neg hlast]
      have b8:(⟨2*k - (2*k - 1 - r.val),by omega⟩:Fin (k+1))=r.succ:=Fin.ext (by simp;omega);rw[b8];ring
   have b9:∀ u1 w1 u2 w2,(∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,if y7 i0 ik j0 jk u1 w1/\y7 i0 ik j0 jk u2 w2 then
       (∏ r:Fin k,X (u1 r.castSucc) (w1 r)*X (u1 r.succ) (w1 r))*
       (∏ r:Fin k,X (u2 r.castSucc) (w2 r)*X (u2 r.succ) (w2 r))
      else 0)=
     if y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u1 w1/\y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u2 w2 then
      ∏ t:Fin (4*k),X (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).1
       (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).2
     else 0:=by
    intro u1 w1 u2 w2
    let P:=y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u1 w1/\y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u2 w2
    let val:ℝ:=if P then
      ∏ t:Fin (4*k),X (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).1
       (y9 (a5 (u1,w1,u2,w2)).1 (a5 (u1,w1,u2,w2)).2 t).2 else 0
    have c4:∀ i0 ik:Fin m,∀ jk:Fin n,(if y7 i0 ik j0 jk u1 w1/\y7 i0 ik j0 jk u2 w2 then
       (∏ r:Fin k,X (u1 r.castSucc) (w1 r)*X (u1 r.succ) (w1 r))*
       (∏ r:Fin k,X (u2 r.castSucc) (w2 r)*X (u2 r.succ) (w2 r))
      else 0)=
      if i0=u1 0 then if ik=u1 (Fin.last k) then if jk=w1 ⟨k - 1,by omega⟩ then val else 0 else 0 else 0:=by
     intro i0 ik jk
     by_cases h1:i0=u1 0
     ·subst h1;rw[if_pos rfl]
      by_cases h2:ik=u1 (Fin.last k)
      ·subst h2;rw[if_pos rfl]
       by_cases h3:jk=w1 ⟨k - 1,by omega⟩
       ·subst h3;rw[if_pos rfl]
        dsimp[val,P]
        by_cases hc:y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u1 w1/\y7 (u1 0) (u1 (Fin.last k)) j0 (w1 ⟨k - 1,by omega⟩) u2 w2
        ·rw[if_pos hc,if_pos hc,a8 u1 w1 u2 w2 hc.2.2.1.symm]
        ·rw[if_neg hc,if_neg hc]
       ·rw[if_neg h3,if_neg];rintro ⟨⟨_,_,h3',_,_⟩,_⟩;exact h3 (h3' (by omega)).1.symm
      ·rw[if_neg h2,if_neg];rintro ⟨⟨_,h2',_,_,_⟩,_⟩;exact h2 h2'.symm
     ·rw[if_neg h1,if_neg];rintro ⟨⟨h1',_,_,_,_⟩,_⟩;exact h1 h1'.symm
    simp_rw[c4];simp[val,P]
   have c5:∀ (F:Fin m->Fin m->Fin n->(Fin (k+1)->Fin m)->(Fin k->Fin n)->(Fin (k+1)->Fin m)->(Fin k->Fin n)->ℝ),(∑ i0,∑ ik,∑ jk,∑ u1,∑ w1,∑ u2,∑ w2,F i0 ik jk u1 w1 u2 w2)=∑ u1,∑ w1,∑ u2,∑ w2,∑ i0,∑ ik,∑ jk,F i0 ik jk u1 w1 u2 w2:=by
    intro F
    have h1:∀ (G:Fin m->(Fin (k+1)->Fin m)->(Fin k->Fin n)->(Fin (k+1)->Fin m)->(Fin k->Fin n)->ℝ),(∑ x,∑ u1,∑ w1,∑ u2,∑ w2,G x u1 w1 u2 w2)=∑ u1,∑ w1,∑ u2,∑ w2,∑ x,G x u1 w1 u2 w2:=by
     intro G;rw[sum_comm];refine sum_congr rfl fun u1 _=>?_;rw[sum_comm];refine sum_congr rfl fun w1 _=>?_;rw[sum_comm];refine sum_congr rfl fun u2 _=>sum_comm
    have h2:∀ (G:Fin n->(Fin (k+1)->Fin m)->(Fin k->Fin n)->(Fin (k+1)->Fin m)->(Fin k->Fin n)->ℝ),(∑ x,∑ u1,∑ w1,∑ u2,∑ w2,G x u1 w1 u2 w2)=∑ u1,∑ w1,∑ u2,∑ w2,∑ x,G x u1 w1 u2 w2:=by
     intro G;rw[sum_comm];refine sum_congr rfl fun u1 _=>?_;rw[sum_comm];refine sum_congr rfl fun w1 _=>?_;rw[sum_comm];refine sum_congr rfl fun u2 _=>sum_comm
    simp_rw[h2];simp_rw[h1]
   rw[c5];simp_rw[b9];rfl
  simp_rw[a6,zf]
  let c6:=univ.filter (fun q:(Fin (k+1)->Fin m) × (Fin k->Fin n) ×
    (Fin (k+1)->Fin m) × (Fin k->Fin n)=>
   y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.1 q.2.1/\
   y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.2.2.1 q.2.2.2/\
   ∀ i j,zu (y9 (a5 q).1 (a5 q).2) i j≠1)
  let c7:=univ.filter (fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
   ya w.1 w.2/\∀ i j,zu (y9 w.1 w.2) i j≠1)
  have c8:(∑ q:(Fin (k+1)->Fin m) × (Fin k->Fin n) × (Fin (k+1)->Fin m) × (Fin k->Fin n),z4 p (fun a=>if y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.1 q.2.1/\y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.2.2.1 q.2.2.2 then
      ∏ t:Fin (4*k),z5 p a (y9 (a5 q).1 (a5 q).2 t).1
       (y9 (a5 q).1 (a5 q).2 t).2 else 0))<=
    ∑ q∈c6,(p*(1 - p))^(univ.image (y9 (a5 q).1 (a5 q).2)).card:=by
   have c9:∀ q,z4 p (fun a=>if y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.1 q.2.1/\y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.2.2.1 q.2.2.2 then
      ∏ t:Fin (4*k),z5 p a (y9 (a5 q).1 (a5 q).2 t).1
       (y9 (a5 q).1 (a5 q).2 t).2 else 0)<=
     if q∈c6 then (p*(1 - p))^(univ.image (y9 (a5 q).1 (a5 q).2)).card else 0:=by
    intro q
    by_cases h1:y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.1 q.2.1/\y7 (q.1 0) (q.1 (Fin.last k)) j0 (q.2.1 ⟨k - 1,by omega⟩) q.2.2.1 q.2.2.2
    ·simp only[if_pos h1]
     by_cases h2:∀ i j,zu (y9 (a5 q).1 (a5 q).2) i j≠1
     ·rw[if_pos (mem_filter.mpr ⟨mem_univ q,h1.1,h1.2,h2⟩)]
      exact (le_abs_self _).trans (zy hp0 hp1 _ h2)
     ·push Not at h2
      rw[if_neg (fun hm=>by
       rcases h2 with ⟨i,j,hij⟩
       exact (mem_filter.mp hm).2.2.2 i j hij)]
      rw[zx p _ h2]
    ·simp only[if_neg h1,zb]
     rw[if_neg (fun hm=>h1 ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.1⟩)]
   have d0:=sum_le_sum fun q (_:q∈univ)=>c9 q;simpa[sum_ite_mem,Finset.univ_inter] using d0
  have d1:∀ q∈c6,a5 q∈c7:=by
   intro q hq;rcases (mem_filter.mp hq).2 with ⟨⟨h10,h1l,h1jk,h1u,h1w⟩,⟨h20,h2l,h2jk,h2u,h2w⟩,hno1⟩;refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_,?_⟩,hno1⟩
   ·dsimp[a5,Fin.last]
    rw[dif_neg (by omega:¬ 2*k<=k)];have h0:(⟨2*k - 2*k,by omega⟩:Fin (k+1))=0:=Fin.ext (by simp);rw[h0,h20]
   ·intro r
    dsimp[a5]
    by_cases hr:r.val< k
    ·rw[dif_pos (by omega:r.val<=k),dif_pos (by omega:r.val+1<=k)]
     exact h1u ⟨r.val,hr⟩
    ·rw[dif_neg (by omega:¬ r.val+1<=k)]
     by_cases b7:r.val=k
     ·rw[dif_pos (by omega:r.val<=k)]
      have ha:(⟨r.val,by omega⟩:Fin (k+1))=Fin.last k:=Fin.ext (by simp[Fin.last];omega)
      have hb:(⟨2*k - (r.val+1),by omega⟩:Fin (k+1))=(⟨k - 1,by omega⟩:Fin k).castSucc:=
       Fin.ext (by simp;omega)
      have hc:Fin.last k=(⟨k - 1,by omega⟩:Fin k).succ:=Fin.ext (by simp[Fin.last];omega);rw[ha,h2l.symm,hb,hc];exact (h2u ⟨k - 1,by omega⟩).symm
     ·rw[dif_neg (by omega:¬ r.val<=k)]
      have ha:(⟨2*k - r.val,by omega⟩:Fin (k+1))=(⟨2*k - 1 - r.val,by omega⟩:Fin k).succ:=
       Fin.ext (by simp;omega)
      have hb:(⟨2*k - (r.val+1),by omega⟩:Fin (k+1))=(⟨2*k - 1 - r.val,by omega⟩:Fin k).castSucc:=
       Fin.ext (by simp;omega)
      rw[ha,hb];exact (h2u ⟨2*k - 1 - r.val,by omega⟩).symm
   ·intro r hr1 b7
    dsimp[a5]
    by_cases hlt:r.val< k
    ·rw[dif_pos (by omega:r.val - 1< k),dif_pos hlt]
     exact h1w ⟨r.val,hlt⟩ hr1
    ·rw[dif_neg (by omega:¬ r.val - 1< k),dif_neg hlt]
     have d2:=h2w ⟨2*k - r.val,by omega⟩ (by dsimp;omega)
     exact fun b4=>d2 (by
      have ha:(⟨(⟨2*k - r.val,by omega⟩:Fin k).val - 1,by omega⟩:Fin k)=⟨2*k - 1 - r.val,by omega⟩:=Fin.ext (by simp;omega)
      have hb:(⟨2*k - r.val,by omega⟩:Fin k)=⟨2*k - 1 - (r.val - 1),by omega⟩:=Fin.ext (by simp;omega)
      rw[ha,hb];exact b4.symm)
  have d3:Set.InjOn a5 c6:=by
   intro q1 hq1 q2 hq2 b4;have d4:(a5 q1).1=(a5 q2).1:=congrArg Prod.fst b4;have d5:(a5 q1).2=(a5 q2).2:=congrArg Prod.snd b4;have d6:q1.2.2.1 (Fin.last k)=q1.1 (Fin.last k):=(mem_filter.mp hq1).2.2.1.2.1;have d7:q2.2.2.1 (Fin.last k)=q2.1 (Fin.last k):=(mem_filter.mp hq2).2.2.1.2.1
   have d8:q1.1=q2.1:=funext fun r=>by
    have:=congrFun d4 ⟨r.val,by omega⟩
    dsimp[a5] at this;rwa[dif_pos (by omega:r.val<=k),dif_pos (by omega:r.val<=k)] at this
   have d9:q1.2.1=q2.2.1:=funext fun r=>by
    have:=congrFun d5 ⟨r.val,by omega⟩
    dsimp[a5] at this;rwa[dif_pos r.isLt,dif_pos r.isLt] at this
   have e3:q1.2.2.1=q2.2.2.1:=funext fun r=>by
    by_cases hr:r.val=k
    ·have e4:r=Fin.last k:=Fin.ext (by simp[Fin.last];omega)
     rw[e4,d6,d7,d8]
    ·have:=congrFun d4 ⟨2*k - r.val,by omega⟩
     dsimp[a5] at this;rw[dif_neg (by omega:¬ 2*k - r.val<=k),dif_neg (by omega:¬ 2*k - r.val<=k)] at this;have e5:(⟨2*k - (2*k - r.val),by omega⟩:Fin (k+1))=r:=Fin.ext (by dsimp;omega);rwa[e5] at this
   have b5:q1.2.2.2=q2.2.2.2:=funext fun r=>by
    have:=congrFun d5 ⟨2*k - 1 - r.val,by omega⟩
    dsimp[a5] at this;rw[dif_neg (by omega:¬ 2*k - 1 - r.val< k),dif_neg (by omega:¬ 2*k - 1 - r.val< k)] at this;have e5:(⟨2*k - 1 - (2*k - 1 - r.val),by omega⟩:Fin k)=r:=Fin.ext (by dsimp;omega);rwa[e5] at this
   exact Prod.ext d8 (Prod.ext d9 (Prod.ext e3 b5))
  have e6:(∑ q∈c6,(p*(1 - p))^(univ.image (y9 (a5 q).1 (a5 q).2)).card)<=∑ w∈c7,(p*(1 - p))^(univ.image (y9 w.1 w.2)).card:=by
   rw[<-sum_image (f:=fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
    (p*(1 - p))^(univ.image (y9 w.1 w.2)).card) (fun a ha b hb h=>d3 ha hb h)]
   exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr d1)
    (fun _ _ _=>pow_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) _)
  have e7:(∑ w∈c7,(p*(1 - p))^(univ.image (y9 w.1 w.2)).card)=∑ vi:Fin (2*k+1)->Fin m,∑ vj:Fin (2*k)->Fin n,if ya vi vj/\∀ i j,zu (y9 vi vj) i j≠1 then
      (p*(1 - p))^(univ.image (y9 vi vj)).card
     else 0:=by
   rw[sum_filter,Fintype.sum_prod_type]
  exact c8.trans (e6.trans e7.le)
 have e8:z4 p (fun a:Sample m n=>
    ∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ (z5 p a)^k) e1 e2)^2)=
   ∑ j0:Fin n,z4 p (fun a:Sample m n=>
    ∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ (z5 p a)^k) (i0,j0) (ik,jk))^2):=by
  have e9:(fun a:Sample m n=>
     ∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ (z5 p a)^k) e1 e2)^2)=
    (fun a:Sample m n=>
     ∑ j0:Fin n,∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ (z5 p a)^k) (i0,j0) (ik,jk))^2):=by
   funext a;simp_rw[Fintype.sum_prod_type];rw[sum_comm]
  rw[e9,zf]
 rw[e8]
 calc (∑ j0:Fin n,z4 p (fun a:Sample m n=>
         ∑ i0:Fin m,∑ ik:Fin m,∑ jk:Fin n,((qQ (z5 p a)^k) (i0,j0) (ik,jk))^2))
     <=∑ _j0:Fin n,∑ vi:Fin (2*k+1)->Fin m,∑ vj:Fin (2*k)->Fin n,if ya vi vj/\∀ i j,zu (y9 vi vj) i j≠1 then
           (p*(1 - p))^(univ.image (y9 vi vj)).card
         else 0:=sum_le_sum fun j0 _=>a4 j0
   _ =(n:ℝ)*_:=by rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
def yd {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)):ℕ:=
 ((univ.filter fun s:Fin (L+1)=>f s=f t).min'
  ⟨t,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩).val
lemma ye {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)) :
  yd f t<=t.val:=
 min'_le (univ.filter fun s:Fin (L+1)=>f s=f t) t
  (mem_filter.mpr ⟨mem_univ t,rfl⟩)
lemma yf {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)) :
  yd f t< L+1:=
 lt_of_le_of_lt (ye f t) t.isLt
lemma yg {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)) :
  f ⟨yd f t,yf f t⟩=f t:=by
 have a4:=min'_mem (univ.filter fun s:Fin (L+1)=>f s=f t)
  ⟨t,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩
 exact (mem_filter.mp a4).2
lemma yh {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α)
  {s t:Fin (L+1)} (h:f s=f t):yd f t<=s.val:=
 min'_le _ s (mem_filter.mpr ⟨mem_univ s,h⟩)
lemma yi {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)) :
  yd f ⟨yd f t,yf f t⟩=yd f t:=by
 have h1:yd f ⟨yd f t,yf f t⟩<=yd f t:=ye f _
 have h2:yd f t<=yd f ⟨yd f t,yf f t⟩:=
  yh f ((yg f _).trans (yg f t))
 omega
lemma yj {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α)
  (s t:Fin (L+1)):yd f s=yd f t↔f s=f t:=by
 constructor
 ·intro h
  have h1:=yg f s;have h2:=yg f t
  have a4:(⟨yd f s,yf f s⟩:Fin (L+1))=⟨yd f t,yf f t⟩:=
   Fin.ext h
  rw[a4] at h1;exact h1.symm.trans h2
 ·intro h
  exact le_antisymm (yh f ((yg f t).trans h.symm))
   (yh f ((yg f s).trans h))
def yk {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) (t:Fin (L+1)) :
  Fin (L+1):=
 ⟨(univ.filter fun s:Fin (L+1)=>s.val< yd f t/\yd f s=s.val).card,by
  have hlt:(univ.filter fun s:Fin (L+1)=>
    s.val< yd f t/\yd f s=s.val).card< (univ:Finset (Fin (L+1))).card:=by
   refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun heq=>?_⟩)
   have a4:t∈univ.filter (fun s:Fin (L+1)=>s.val< yd f t/\yd f s=s.val):=by
    rw[heq];exact mem_univ t
   have a5:=(mem_filter.mp a4).2.1;have a6:=ye f t;omega
  simpa using hlt⟩
lemma yl {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α)
  {s t:Fin (L+1)} (h:yd f s< yd f t) :
  (yk f s).val< (yk f t).val:=by
 dsimp[yk];refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr=>?_,fun heq=>?_⟩)
 ·rcases (mem_filter.mp hr).2 with ⟨h1,h2⟩
  exact mem_filter.mpr ⟨mem_univ r,lt_trans h1 h,h2⟩
 ·let r0:Fin (L+1):=⟨yd f s,yf f s⟩
  have a4:r0∈univ.filter (fun r:Fin (L+1)=>r.val< yd f t/\yd f r=r.val):=
   mem_filter.mpr ⟨mem_univ r0,h,yi f s⟩
  rw[<-heq] at a4
  have:=(mem_filter.mp a4).2.1
  dsimp[r0] at this;omega
lemma ym {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α)
  (s t:Fin (L+1)):yk f s=yk f t↔f s=f t:=by
 constructor
 ·intro h
  rw[<-yj]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·exact ne_of_lt (yl f hlt) (congrArg Fin.val h)
  ·exact ne_of_gt (yl f hgt) (congrArg Fin.val h)
 ·intro h
  apply Fin.ext;dsimp[yk];rw[yj f s t |>.mpr h]
lemma yn {α:Type*} [DecidableEq α] {L:ℕ} (f:Fin (L+1)->α) :
  yk (yk f)=yk f:=by
 funext t;apply Fin.ext
 have a4:∀ r:Fin (L+1),yd (yk f) r=yd f r:=fun r=>by
  unfold yd;congr 1;congr 1;ext s;simp[ym]
 dsimp[yk];congr 1;ext s;simp[a4]
def yo {m n k:ℕ} (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n)
  (t:Fin (4*k+1)):Fin m ⊕ Fin n:=
 if h:t.val % 2=0 then Sum.inl (vi ⟨t.val / 2,by omega⟩) else Sum.inr (vj ⟨t.val / 2,by omega⟩)
def yp {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)) (t:Fin (4*k)) :
  Fin (4*k+1) × Fin (4*k+1):=
 if t.val % 2=0 then (c ⟨t.val,by omega⟩,c ⟨t.val+1,by omega⟩)
 else (c ⟨t.val+1,by omega⟩,c ⟨t.val,by omega⟩)
abbrev yq (k:ℕ) (c:Fin (4*k+1)->Fin (4*k+1)):Prop:=
 c 0=0/\c (Fin.last (4*k))=0/\
 yk c=c/\
 (∀ s t:Fin (4*k+1),s.val % 2=0->t.val % 2=1->c s≠c t)/\
 (∀ t:Fin (4*k),1<=t.val->t.val≠2*k->c ⟨t.val - 1,by omega⟩≠c ⟨t.val+1,by omega⟩)/\
 (∀ t:Fin (4*k),2<=(univ.filter fun s:Fin (4*k)=>yp c s=yp c t).card)
def yr {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):Finset (Fin (4*k+1)):=
 (univ.filter fun t:Fin (4*k+1)=>t.val % 2=0).image c
def ys {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):Finset (Fin (4*k+1)):=
 (univ.filter fun t:Fin (4*k+1)=>t.val % 2=1).image c
def yt {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)) :
  Finset (Fin (4*k+1) × Fin (4*k+1)):=
 univ.image (yp c)
def cVI {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=(yr c).card
def cVJ {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=(ys c).card
def cV {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=(univ.image c).card
def cE {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=(yt c).card
def cG {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=cE c+1 - cV c
def cD {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):ℕ:=2*k - cE c
lemma yu {m n k:ℕ}
  (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n) (s t:Fin (4*k)) :
  yp (yk (yo vi vj)) s=yp (yk (yo vi vj)) t↔y9 vi vj s=y9 vi vj t:=by
 let a4:Fin (4*k)->Fin (4*k+1):=fun r=>
  if h:r.val % 2=0 then ⟨r.val,by omega⟩ else ⟨r.val+1,by omega⟩
 let a5:Fin (4*k)->Fin (4*k+1):=fun r=>
  if h:r.val % 2=0 then ⟨r.val+1,by omega⟩ else ⟨r.val,by omega⟩
 have a6:∀ r:Fin (4*k),yp (yk (yo vi vj)) r=(yk (yo vi vj) (a4 r),yk (yo vi vj) (a5 r)):=by
  intro r;dsimp[yp,a4,a5];split_ifs <;> rfl
 have a7:∀ r:Fin (4*k),yo vi vj (a4 r)=Sum.inl (y9 vi vj r).1:=by
  intro r;dsimp[yo,y9,a4]
  by_cases hr:r.val % 2=0
  ·rw[dif_pos hr,if_pos hr];dsimp;rw[dif_pos hr]
  ·rw[dif_neg hr,if_neg hr];dsimp;rw[dif_pos (by omega)]
   congr 1;congr 1;exact Fin.ext (by dsimp;omega)
 have a8:∀ r:Fin (4*k),yo vi vj (a5 r)=Sum.inr (y9 vi vj r).2:=by
  intro r;dsimp[yo,y9,a5]
  by_cases hr:r.val % 2=0
  ·rw[dif_pos hr,if_pos hr];dsimp;rw[dif_neg (by omega)]
   congr 1;congr 1;exact Fin.ext (by dsimp;omega)
  ·rw[dif_neg hr,if_neg hr];dsimp;rw[dif_neg hr]
 rw[a6 s,a6 t,Prod.mk.injEq,ym,ym,a7 s,a7 t,a8 s,a8 t]
 simp[Prod.ext_iff]
lemma yv {m n k:ℕ}
  (vi:Fin (2*k+1)->Fin m) (vj:Fin (2*k)->Fin n)
  (hok:ya vi vj) (hno1:∀ i j,zu (y9 vi vj) i j≠1) :
  yq k (yk (yo vi vj)):=by
 rcases hok with ⟨hclosed,hodd,heven⟩;refine ⟨?_,?_,yn _,?_,?_,?_⟩
 ·apply Fin.ext;dsimp[yk]
  have h0:yd (yo vi vj) 0=0:=Nat.eq_zero_of_le_zero (ye _ 0);simp[h0]
 ·have a4:yo vi vj (Fin.last (4*k))=yo vi vj 0:=by
   dsimp[yo,Fin.last];rw[dif_pos (by omega:(4*k) % 2=0)];congr 1
   have hl:(⟨4*k / 2,by omega⟩:Fin (2*k+1))=Fin.last (2*k):=
    Fin.ext (by simp[Fin.last];omega)
   rw[hl];exact hclosed.symm
  rw[(ym _ _ _).mpr a4];apply Fin.ext;dsimp[yk];have h0:yd (yo vi vj) 0=0:=Nat.eq_zero_of_le_zero (ye _ 0);simp[h0]
 ·intro s t hs ht hce
  have a5:=(ym _ _ _).mp hce;dsimp[yo] at a5;rw[dif_pos hs,dif_neg (by omega:¬ t.val % 2=0)] at a5;exact Sum.inl_ne_inr a5
 ·intro t ht1 htk hce
  have a5:=(ym _ _ _).mp hce;dsimp[yo] at a5
  by_cases hp:t.val % 2=0
  ·rw[dif_neg (by omega:¬ (t.val - 1) % 2=0),dif_neg (by omega:¬ (t.val+1) % 2=0)] at a5
   have a6:=Sum.inr.inj a5;have a7:=heven ⟨t.val / 2,by omega⟩ (by dsimp;omega) (by dsimp;omega);apply a7;have ha:(⟨t.val / 2 - 1,by omega⟩:Fin (2*k))=⟨(t.val - 1)/2,by omega⟩:=Fin.ext (by dsimp;omega);have hb:(⟨t.val / 2,by omega⟩:Fin (2*k))=⟨(t.val+1)/2,by omega⟩:=Fin.ext (by dsimp;omega);rw[ha,hb];exact a6
  ·rw[dif_pos (by omega:(t.val - 1) % 2=0),dif_pos (by omega:(t.val+1) % 2=0)] at a5
   have a8:=Sum.inl.inj a5;have a7:=hodd ⟨t.val / 2,by omega⟩;apply a7
   have ha:(⟨t.val / 2,by omega⟩:Fin (2*k)).castSucc=⟨(t.val - 1)/2,by omega⟩:=
    Fin.ext (by simp;omega)
   have hb:(⟨t.val / 2,by omega⟩:Fin (2*k)).succ=⟨(t.val+1)/2,by omega⟩:=
    Fin.ext (by simp;omega)
   rw[ha,hb];exact a8
 ·intro t
  have a9:(univ.filter fun s:Fin (4*k)=>
     yp (yk (yo vi vj)) s=yp (yk (yo vi vj)) t)=
    univ.filter fun s:Fin (4*k)=>y9 vi vj s=y9 vi vj t:=by
   ext s;simp[yu]
  rw[a9]
  have b4:0< (univ.filter fun s:Fin (4*k)=>y9 vi vj s=y9 vi vj t).card:=
   card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩
  have a7:(univ.filter fun s:Fin (4*k)=>y9 vi vj s=y9 vi vj t).card≠1:=by
   simpa[zu] using hno1 (y9 vi vj t).1 (y9 vi vj t).2
  omega
lemma yw {m n k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)) :
  (univ.filter fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
    yk (yo w.1 w.2)=c).card<=m^cVI c*n^cVJ c:=by
 classical
 let F:=univ.filter fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
  yk (yo w.1 w.2)=c
 let a4:F->(yr c->Fin m) × (ys c->Fin n):=fun ⟨w,hw⟩=>
  (fun ⟨u,hu⟩=>
   let t:=Classical.choose (mem_image.mp hu)
   w.1 ⟨t.val / 2,by
    have ht:=(mem_filter.mp (Classical.choose_spec (mem_image.mp hu)).1).2
    omega⟩,
   fun ⟨u,hu⟩=>
   let t:=Classical.choose (mem_image.mp hu)
   w.2 ⟨t.val / 2,by
    have ht:=(mem_filter.mp (Classical.choose_spec (mem_image.mp hu)).1).2
    omega⟩)
 have a5:Function.Injective a4:=by
  rintro ⟨w1,hw1⟩ ⟨w2,hw2⟩ hpeq
  have a6:yk (yo w1.1 w1.2)=c:=(mem_filter.mp hw1).2;have a7:yk (yo w2.1 w2.2)=c:=(mem_filter.mp hw2).2;have h1:(a4 ⟨w1,hw1⟩).1=(a4 ⟨w2,hw2⟩).1:=congrArg Prod.fst hpeq;have h2:(a4 ⟨w1,hw1⟩).2=(a4 ⟨w2,hw2⟩).2:=congrArg Prod.snd hpeq;apply Subtype.ext;apply Prod.ext
  ·funext r
   let s:Fin (4*k+1):=⟨2*r.val,by omega⟩
   have a8:s.val % 2=0:=by dsimp[s];omega
   have hu:c s∈yr c:=
    mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,a8⟩,rfl⟩
   have a9:=congrFun h1 ⟨c s,hu⟩;dsimp[a4] at a9
   set t:=Classical.choose (mem_image.mp hu)
   have b4:=Classical.choose_spec (mem_image.mp hu);have b5:t.val % 2=0:=(mem_filter.mp b4.1).2;have b6:c t=c s:=b4.2
   have b7:yo w1.1 w1.2 t=yo w1.1 w1.2 s:=
    (ym _ _ _).mp (by rw[a6,b6])
   have b8:yo w2.1 w2.2 t=yo w2.1 w2.2 s:=
    (ym _ _ _).mp (by rw[a7,b6])
   dsimp[yo] at b7 b8;rw[dif_pos b5,dif_pos a8] at b7 b8;have b9:=Sum.inl.inj b7;have c4:=Sum.inl.inj b8;have c5:(⟨s.val / 2,by omega⟩:Fin (2*k+1))=r:=Fin.ext (by dsimp[s];omega);rw[c5] at b9 c4;rw[<-b9,<-c4];exact a9
  ·funext r
   let s:Fin (4*k+1):=⟨2*r.val+1,by omega⟩
   have c6:s.val % 2=1:=by dsimp[s];omega
   have hu:c s∈ys c:=
    mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,c6⟩,rfl⟩
   have a9:=congrFun h2 ⟨c s,hu⟩;dsimp[a4] at a9
   set t:=Classical.choose (mem_image.mp hu)
   have b4:=Classical.choose_spec (mem_image.mp hu);have c7:t.val % 2=1:=(mem_filter.mp b4.1).2;have b6:c t=c s:=b4.2
   have b7:yo w1.1 w1.2 t=yo w1.1 w1.2 s:=
    (ym _ _ _).mp (by rw[a6,b6])
   have b8:yo w2.1 w2.2 t=yo w2.1 w2.2 s:=
    (ym _ _ _).mp (by rw[a7,b6])
   dsimp[yo] at b7 b8;rw[dif_neg (by omega:¬ t.val % 2=0),dif_neg (by omega:¬ s.val % 2=0)] at b7 b8;have b9:=Sum.inr.inj b7;have c4:=Sum.inr.inj b8;have c5:(⟨s.val / 2,by omega⟩:Fin (2*k))=r:=Fin.ext (by dsimp[s];omega);rw[c5] at b9 c4;rw[<-b9,<-c4];exact a9
 have c8:=Fintype.card_le_of_injective a4 a5;rw[Fintype.card_coe] at c8;simpa[F,cVI,cVJ] using c8
lemma yx {k:ℕ} (hk:1<=k) {c:Fin (4*k+1)->Fin (4*k+1)}
  (hc:yq k c) :
  cVI c+cVJ c=cV c/\2*cVJ c<=cE c/\2*cVI c<=cE c+2/\cV c<=cE c+1/\cE c<=2*k:=by
 rcases hc with ⟨hc0,hclast,hidemp,hbipart,hnb,hmult⟩
 have a4:Disjoint (yr c) (ys c):=by
  rw[Finset.disjoint_left];intro u hu1 hu2;rcases mem_image.mp hu1 with ⟨s,hs,rfl⟩;rcases mem_image.mp hu2 with ⟨t,ht,hst⟩;exact hbipart s t (mem_filter.mp hs).2 (mem_filter.mp ht).2 hst.symm
 have a5:yr c∪ys c=univ.image c:=by
  ext u;simp only[mem_union,yr,ys,mem_image,mem_filter,mem_univ,true_and]
  constructor
  ·rintro (⟨s,_,rfl⟩ | ⟨s,_,rfl⟩) <;> exact ⟨s,rfl⟩
  ·rintro ⟨s,rfl⟩
   rcases Nat.mod_two_eq_zero_or_one s.val with h | h
   ·exact Or.inl ⟨s,h,rfl⟩
   ·exact Or.inr ⟨s,h,rfl⟩
 have a6:cVI c+cVJ c=cV c:=by
  unfold cVI cVJ cV;rw[<-a5,card_union_of_disjoint a4]
 have a7:2*cVJ c<=cE c:=by
  have a8:∀ u∈ys c,2<=((yt c).filter fun e=>e.2=u).card:=by
   intro u hu;rcases mem_image.mp hu with ⟨t,ht,rfl⟩;have a9:t.val % 2=1:=(mem_filter.mp ht).2
   have b4:1<=t.val:=by omega
   have b5:t.val< 4*k:=by omega
   have b6:t.val≠2*k:=by omega
   have b7:=hnb ⟨t.val,b5⟩ b4 b6
   let e1:=yp c ⟨t.val - 1,by omega⟩
   let e2:=yp c ⟨t.val,b5⟩
   have b8:e1=(c ⟨t.val - 1,by omega⟩,c t):=by
    dsimp[e1,yp];rw[if_pos (by omega)];congr 1;congr 1;exact Fin.ext (by dsimp;omega)
   have b9:e2=(c ⟨t.val+1,by omega⟩,c t):=by
    dsimp[e2,yp];rw[if_neg (by omega)]
   have c4:e1∈(yt c).filter fun e=>e.2=c t:=
    mem_filter.mpr ⟨mem_image.mpr ⟨⟨t.val - 1,by omega⟩,mem_univ _,rfl⟩,by rw[b8]⟩
   have c5:e2∈(yt c).filter fun e=>e.2=c t:=
    mem_filter.mpr ⟨mem_image.mpr ⟨⟨t.val,b5⟩,mem_univ _,rfl⟩,by rw[b9]⟩
   have c6:e1≠e2:=fun heq=>by
    rw[b8,b9] at heq;exact b7 (congrArg Prod.fst heq)
   have c7:({e1,e2}:Finset _)⊆(yt c).filter fun e=>e.2=c t:=by
    intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl | rfl <;> assumption
   have c8:=card_le_card c7;rwa[card_pair c6] at c8
  have c9:∑ u∈ys c,((yt c).filter fun e=>e.2=u).card=cE c:=by
   rw[<-card_biUnion]
   ·unfold cE;congr 1;ext e
    simp only[mem_biUnion,mem_filter];constructor
    ·rintro ⟨_,_,he,_⟩;exact he
    ·intro he
     rcases mem_image.mp he with ⟨r,_,rfl⟩;refine ⟨(yp c r).2,?_,he,rfl⟩;dsimp[yp];split_ifs with hp
     ·exact mem_image.mpr ⟨⟨r.val+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
     ·exact mem_image.mpr ⟨⟨r.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
   ·intro u1 _ u2 _ b7
    change Disjoint _ _;rw[Finset.disjoint_left];intro e he1 he2;exact b7 ((mem_filter.mp he1).2.symm.trans (mem_filter.mp he2).2)
  have d0:=sum_le_sum a8;simp only[sum_const,smul_eq_mul] at d0;rw[c9] at d0;unfold cVJ;omega
 have d1:2*cVI c<=cE c+2:=by
  let s0:Fin (4*k+1):=c 0
  let s1:Fin (4*k+1):=c ⟨2*k,by omega⟩
  have d2:∀ u∈yr c,1<=((yt c).filter fun e=>e.1=u).card:=by
   intro u hu;rcases mem_image.mp hu with ⟨t,ht,rfl⟩;have d3:t.val % 2=0:=(mem_filter.mp ht).2
   by_cases hlt:t.val< 4*k
   ·refine card_pos.mpr ⟨yp c ⟨t.val,hlt⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    ·exact mem_image.mpr ⟨⟨t.val,hlt⟩,mem_univ _,rfl⟩
    ·dsimp[yp];rw[if_pos d3]
   ·have d4:t.val=4*k:=by omega
    refine card_pos.mpr ⟨yp c ⟨4*k - 1,by omega⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    ·exact mem_image.mpr ⟨⟨4*k - 1,by omega⟩,mem_univ _,rfl⟩
    ·dsimp[yp];rw[if_neg (by omega)]
     dsimp;congr 1;exact Fin.ext (by dsimp;omega)
  have d5:∀ u∈yr c,u≠s0->u≠s1->2<=((yt c).filter fun e=>e.1=u).card:=by
   intro u hu hne0 hne1;rcases mem_image.mp hu with ⟨t,ht,rfl⟩;have d3:t.val % 2=0:=(mem_filter.mp ht).2;have d6:t.val≠0:=fun h0=>hne0 (by congr 1;exact Fin.ext h0)
   have d7:t.val≠4*k:=fun h4=>hne0 (by
    have d8:t=Fin.last (4*k):=Fin.ext (by simp[Fin.last];exact h4)
    rw[d8,hclast,<-hc0])
   have d9:t.val≠2*k:=fun h2=>hne1 (by congr 1;exact Fin.ext h2);have b7:=hnb ⟨t.val,by omega⟩ (by dsimp;omega) (by dsimp;omega)
   let e1:=yp c ⟨t.val - 1,by omega⟩
   let e2:=yp c ⟨t.val,by omega⟩
   have b8:e1=(c t,c ⟨t.val - 1,by omega⟩):=by
    dsimp[e1,yp];rw[if_neg (by omega)];congr 1;congr 1;exact Fin.ext (by dsimp;omega)
   have b9:e2=(c t,c ⟨t.val+1,by omega⟩):=by
    dsimp[e2,yp];rw[if_pos d3]
   have c4:e1∈(yt c).filter fun e=>e.1=c t:=
    mem_filter.mpr ⟨mem_image.mpr ⟨⟨t.val - 1,by omega⟩,mem_univ _,rfl⟩,by rw[b8]⟩
   have c5:e2∈(yt c).filter fun e=>e.1=c t:=
    mem_filter.mpr ⟨mem_image.mpr ⟨⟨t.val,by omega⟩,mem_univ _,rfl⟩,by rw[b9]⟩
   have c6:e1≠e2:=fun heq=>by
    rw[b8,b9] at heq;exact b7 (congrArg Prod.snd heq)
   have c7:({e1,e2}:Finset _)⊆(yt c).filter fun e=>e.1=c t:=by
    intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl | rfl <;> assumption
   have c8:=card_le_card c7;rwa[card_pair c6] at c8
  have c9:∑ u∈yr c,((yt c).filter fun e=>e.1=u).card=cE c:=by
   rw[<-card_biUnion]
   ·unfold cE;congr 1;ext e
    simp only[mem_biUnion,mem_filter];constructor
    ·rintro ⟨_,_,he,_⟩;exact he
    ·intro he
     rcases mem_image.mp he with ⟨r,_,rfl⟩;refine ⟨(yp c r).1,?_,he,rfl⟩;dsimp[yp];split_ifs with hp
     ·exact mem_image.mpr ⟨⟨r.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
     ·exact mem_image.mpr ⟨⟨r.val+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
   ·intro u1 _ u2 _ b7
    change Disjoint _ _;rw[Finset.disjoint_left];intro e he1 he2;exact b7 ((mem_filter.mp he1).2.symm.trans (mem_filter.mp he2).2)
  have e3:∑ u∈yr c,(if u=s0\/u=s1 then 1 else 2)<=cE c:=by
   rw[<-c9];refine sum_le_sum fun u hu=>?_;split_ifs with h
   ·exact d2 u hu
   ·push Not at h;exact d5 u hu h.1 h.2
  have e4:2*cVI c<=(∑ u∈yr c,(if u=s0\/u=s1 then 1 else 2))+2:=by
   have h1:(∑ u∈yr c,(if u=s0\/u=s1 then 1 else 2))+(∑ u∈yr c,(if u=s0\/u=s1 then 1 else 0))=2*cVI c:=by
    rw[<-sum_add_distrib]
    have h2:∀ u,(if u=s0\/u=s1 then 1 else 2)+(if u=s0\/u=s1 then 1 else 0)=2:=by
     intro u;split_ifs <;> omega
    simp_rw[h2,sum_const,smul_eq_mul,cVI];ring
   have h2:(∑ u∈yr c,(if u=s0\/u=s1 then 1 else 0))<=2:=by
    rw[sum_boole]
    have e5:(yr c).filter (fun u=>u=s0\/u=s1)⊆({s0,s1}:Finset _):=by
     intro u hu;simp[(mem_filter.mp hu).2]
    exact le_trans (card_le_card e5) (card_le_two)
   omega
  omega
 have e6:cV c<=cE c+1:=by
  let S:=(univ.image c).erase (c 0)
  have e7:cV c<=S.card+1:=by
   have e8:c 0∈univ.image c:=mem_image.mpr ⟨0,mem_univ _,rfl⟩;have c8:=card_erase_add_one e8;unfold cV;dsimp[S];omega
  have e9:∀ u∈S,∃ t:Fin (4*k+1),c t=u/\yd c t=t.val/\1<=t.val:=by
   intro u hu;have f3:=mem_of_mem_erase hu;have f4:=ne_of_mem_erase hu;rcases mem_image.mp f3 with ⟨t0,_,rfl⟩
   let t:Fin (4*k+1):=⟨yd c t0,yf c t0⟩
   refine ⟨t,yg c t0,yi c t0,?_⟩
   by_contra h0
   have f5:t=0:=Fin.ext (by dsimp[t] at h0 ⊢;omega)
   have f6:c 0=c t0:=by rw[<-f5];exact yg c t0
   exact f4 f6.symm
  let f7:S->yt c:=fun ⟨u,hu⟩=>
   let t:=Classical.choose (e9 u hu)
   have ht:=Classical.choose_spec (e9 u hu)
   ⟨yp c ⟨t.val - 1,by omega⟩,mem_image.mpr ⟨⟨t.val - 1,by omega⟩,mem_univ _,rfl⟩⟩
  have f8:Function.Injective f7:=by
   rintro ⟨u1,hu1⟩ ⟨u2,hu2⟩ heq
   have he:=congrArg Subtype.val heq;dsimp[f7] at he
   set t1:=Classical.choose (e9 u1 hu1)
   have f9:=Classical.choose_spec (e9 u1 hu1)
   set t2:=Classical.choose (e9 u2 hu2)
   have g0:=Classical.choose_spec (e9 u2 hu2)
   have g1:∀ (u:Fin (4*k+1)) (t:Fin (4*k+1)),c t=u->yd c t=t.val->1<=t.val->max (yp c ⟨t.val - 1,by omega⟩).1.val (yp c ⟨t.val - 1,by omega⟩).2.val=u.val:=by
    intro u t f6 hfa hpos
    have g2:(c ⟨t.val - 1,by omega⟩).val< (c t).val:=by
     have g3:yd c ⟨t.val - 1,by omega⟩< yd c t:=by
      have d0:=ye c ⟨t.val - 1,by omega⟩;dsimp at d0;omega
     have h:=yl c g3;simpa[hidemp] using h
    dsimp[yp];split_ifs with hp
    ·have g4:(⟨t.val - 1+1,by omega⟩:Fin (4*k+1))=t:=Fin.ext (by dsimp;omega)
     dsimp only;rw[g4,f6];exact max_eq_right (by rw[<-f6];exact g2.le)
    ·have g4:(⟨t.val - 1+1,by omega⟩:Fin (4*k+1))=t:=Fin.ext (by dsimp;omega)
     dsimp only;rw[g4,f6];exact max_eq_left (by rw[<-f6];exact g2.le)
   have g5:=g1 u1 t1 f9.1 f9.2.1 f9.2.2;have g6:=g1 u2 t2 g0.1 g0.2.1 g0.2.2;rw[he] at g5;exact Subtype.ext (Fin.ext (g5.symm.trans g6))
  have g7:S.card<=cE c:=by
   have:=Fintype.card_le_of_injective f7 f8
   simpa[cE] using this
  omega
 have g8:cE c<=2*k:=by
  have g9:∑ e∈yt c,(univ.filter fun s:Fin (4*k)=>yp c s=e).card=4*k:=by
   rw[<-card_biUnion]
   ·have h8:(yt c).biUnion (fun e=>univ.filter fun s:Fin (4*k)=>yp c s=e)=univ:=by
     ext s;simp only[mem_biUnion,mem_filter,mem_univ,true_and,iff_true];exact ⟨yp c s,mem_image.mpr ⟨s,mem_univ _,rfl⟩,rfl⟩
    rw[h8];simp
   ·intro e1 _ e2 _ b7
    change Disjoint _ _;rw[Finset.disjoint_left];intro s hs1 hs2;exact b7 ((mem_filter.mp hs1).2.symm.trans (mem_filter.mp hs2).2)
  have h9:∑ _e∈yt c,2<=∑ e∈yt c,(univ.filter fun s:Fin (4*k)=>yp c s=e).card:=by
   refine sum_le_sum fun e he=>?_;rcases mem_image.mp he with ⟨t,_,rfl⟩;exact hmult t
  rw[g9,sum_const,smul_eq_mul] at h9;unfold cE;omega
 exact ⟨a6,a7,d1,e6,g8⟩
def yy {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)) (u:Fin (4*k+1)) :
  Fin (4*k+1):=
 if h:∃ t:Fin (4*k+1),c t=u then
  let t0:=(univ.filter fun s:Fin (4*k+1)=>c s=u).min'
   (let ⟨t,ht⟩:=h;⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)
  if h0:t0.val=0 then 0 else c ⟨t0.val - 1,by omega⟩
 else 0
lemma yz {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1))
  (t:Fin (4*k+1)) (hfa:yd c t=t.val) (ht:1<=t.val) :
  yy c (c t)=c ⟨t.val - 1,by omega⟩:=by
 have a4:∃ s:Fin (4*k+1),c s=c t:=⟨t,rfl⟩;unfold yy;rw[dif_pos a4]
 have a5:(univ.filter fun s:Fin (4*k+1)=>c s=c t).min'
   ⟨t,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩=t:=by
  apply Fin.ext;simpa[yd] using hfa
 dsimp only;simp only[a5,dif_neg (show t.val≠0 by omega)]
lemma yA {k:ℕ} {c1 c2:Fin (4*k+1)->Fin (4*k+1)}
  {B:ℕ} (hpre:∀ s:Fin (4*k+1),s.val<=B->c1 s=c2 s)
  {r:Fin (4*k+1)} (hr:r.val<=B) :
  yd c1 r=yd c2 r:=by
 have a4:yd c1 r<=B:=le_trans (ye c1 r) hr;have a5:yd c2 r<=B:=le_trans (ye c2 r) hr
 have a6:yd c2 r<=yd c1 r:=by
  refine yh c2 (s:=⟨yd c1 r,yf c1 r⟩) ?_;rw[<-hpre ⟨yd c1 r,yf c1 r⟩ a4,<-hpre r hr];exact yg c1 r
 have a7:yd c1 r<=yd c2 r:=by
  refine yh c1 (s:=⟨yd c2 r,yf c2 r⟩) ?_;rw[hpre ⟨yd c2 r,yf c2 r⟩ a5,hpre r hr];exact yg c2 r
 omega
lemma yB {k:ℕ} {c1 c2:Fin (4*k+1)->Fin (4*k+1)}
  {B:ℕ} (hpre:∀ s:Fin (4*k+1),s.val<=B->c1 s=c2 s)
  {r:Fin (4*k+1)} (hr:r.val<=B) :
  yy c1 (c1 r)=yy c2 (c1 r):=by
 have a4:=yA hpre hr;have a5:yd c1 r<=B:=le_trans (ye c1 r) hr;have a6:∃ s:Fin (4*k+1),c1 s=c1 r:=⟨r,rfl⟩;have a7:∃ s:Fin (4*k+1),c2 s=c1 r:=⟨r,(hpre r hr).symm⟩;unfold yy;rw[dif_pos a6,dif_pos a7];dsimp only
 have a8:((univ.filter fun s:Fin (4*k+1)=>c1 s=c1 r).min'
   (let ⟨t,ht⟩:=a6;⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)).val=yd c1 r:=rfl
 have a9:((univ.filter fun s:Fin (4*k+1)=>c2 s=c1 r).min'
   (let ⟨t,ht⟩:=a7;⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)).val=yd c2 r:=by
  have b4:(univ.filter fun s:Fin (4*k+1)=>c2 s=c1 r)=univ.filter fun s:Fin (4*k+1)=>c2 s=c2 r:=by
   ext s;simp[hpre r hr]
  simp[yd,b4]
 split_ifs with h1 h2 h2
 ·rfl
 ·omega
 ·omega
 ·have b5:(⟨((univ.filter fun s:Fin (4*k+1)=>c1 s=c1 r).min'
    (let ⟨t,ht⟩:=a6;⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)).val - 1,by omega⟩ :
    Fin (4*k+1))=
   ⟨((univ.filter fun s:Fin (4*k+1)=>c2 s=c1 r).min'
    (let ⟨t,ht⟩:=a7;⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)).val - 1,by omega⟩:=
   Fin.ext (by dsimp;omega)
  rw[b5];exact hpre _ (by dsimp;omega)
def yC {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)) (t:Fin (4*k)):Fin 3:=
 if yd c ⟨t.val+1,by omega⟩=t.val+1 then 0
 else if c ⟨t.val+1,by omega⟩=yy c (c ⟨t.val,by omega⟩)\/c ⟨t.val,by omega⟩=yy c (c ⟨t.val+1,by omega⟩) then 1
 else 2
lemma yD {k:ℕ} (hk:1<=k) {c:Fin (4*k+1)->Fin (4*k+1)}
  (hc:yq k c) :
  (univ.filter fun t:Fin (4*k)=>yC c t=2).card<=2*cG c+2*cD c:=by
 have a4:=yx hk hc;rcases hc with ⟨hc0,_,hidemp,_,_,hmult⟩
 let a5:Finset (Fin (4*k+1) × Fin (4*k+1)):=
  (univ.filter fun t:Fin (4*k)=>yd c ⟨t.val+1,by omega⟩=t.val+1).image (yp c)
 have a6:a5⊆yt c:=
  image_subset_image (Finset.subset_univ _)
 have a7:cV c - 1<=a5.card:=by
  let S:=(univ.image c).erase (c 0)
  have a8:cV c - 1<=S.card:=by
   have a9:c 0∈univ.image c:=mem_image.mpr ⟨0,mem_univ _,rfl⟩;have h1:=card_erase_add_one a9;unfold cV;dsimp[S];omega
  have b4:∀ u∈S,∃ t:Fin (4*k),c ⟨t.val+1,by omega⟩=u/\yd c ⟨t.val+1,by omega⟩=t.val+1:=by
   intro u hu;have b5:=mem_of_mem_erase hu;have b6:=ne_of_mem_erase hu;rcases mem_image.mp b5 with ⟨t0,_,rfl⟩
   let r:Fin (4*k+1):=⟨yd c t0,yf c t0⟩
   have b7:1<=r.val:=by
    by_contra h0
    have b8:r=0:=Fin.ext (by dsimp[r] at h0 ⊢;omega)
    have b9:c 0=c t0:=by rw[<-b8];exact yg c t0
    exact b6 b9.symm
   refine ⟨⟨r.val - 1,by omega⟩,?_,?_⟩
   ·have c4:(⟨r.val - 1+1,by omega⟩:Fin (4*k+1))=r:=Fin.ext (by dsimp;omega)
    rw[c4];exact yg c t0
   ·have c4:(⟨r.val - 1+1,by omega⟩:Fin (4*k+1))=r:=Fin.ext (by dsimp;omega)
    rw[c4];exact (yi c t0).trans (by simp only[r] at b7 ⊢;omega)
  let f:S->a5:=fun ⟨u,hu⟩=>
   let t:=Classical.choose (b4 u hu)
   have ht:=Classical.choose_spec (b4 u hu)
   ⟨yp c t,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ t,ht.2⟩,rfl⟩⟩
  have c5:Function.Injective f:=by
   rintro ⟨u1,hu1⟩ ⟨u2,hu2⟩ c4
   have he:=congrArg Subtype.val c4;dsimp[f] at he
   set t1:=Classical.choose (b4 u1 hu1)
   have c6:=Classical.choose_spec (b4 u1 hu1)
   set t2:=Classical.choose (b4 u2 hu2)
   have c7:=Classical.choose_spec (b4 u2 hu2)
   have c8:∀ (u:Fin (4*k+1)) (t:Fin (4*k)),c ⟨t.val+1,by omega⟩=u->yd c ⟨t.val+1,by omega⟩=t.val+1->max (yp c t).1.val (yp c t).2.val=u.val:=by
    intro u t b9 hfa
    have c9:(c ⟨t.val,by omega⟩).val< (c ⟨t.val+1,by omega⟩).val:=by
     have d0:yd c ⟨t.val,by omega⟩< yd c ⟨t.val+1,by omega⟩:=by
      have d1:=ye c ⟨t.val,by omega⟩;dsimp at d1;omega
     have h:=yl c d0;simpa[hidemp] using h
    dsimp[yp];split_ifs
    ·rw[b9];exact max_eq_right (by rw[<-b9];exact c9.le)
    ·rw[b9];exact max_eq_left (by rw[<-b9];exact c9.le)
   have d2:=c8 u1 t1 c6.1 c6.2;have d3:=c8 u2 t2 c7.1 c7.2;rw[he] at d2;exact Subtype.ext (Fin.ext (d2.symm.trans d3))
  have d1:=Fintype.card_le_of_injective f c5;rw[Fintype.card_coe,Fintype.card_coe] at d1;omega
 let d4:=yt c \ a5
 have d5:d4.card<=cG c:=by
  have h1:d4.card=cE c - a5.card:=by
   dsimp[d4,cE];rw[card_sdiff,Finset.inter_eq_left.mpr a6]
  unfold cG;omega
 have d6:∀ t:Fin (4*k),yC c t=2->yp c t∈d4:=by
  intro t ht;refine Finset.mem_sdiff.mpr ⟨mem_image.mpr ⟨t,mem_univ t,rfl⟩,fun a9=>?_⟩;rcases mem_image.mp a9 with ⟨s,hs,hse⟩;have d7:yd c ⟨s.val+1,by omega⟩=s.val+1:=(mem_filter.mp hs).2
  have d8:yy c (c ⟨s.val+1,by omega⟩)=c ⟨s.val,by omega⟩:=by
   have h:=yz c ⟨s.val+1,by omega⟩ d7 (by dsimp;omega)
   have c4:(⟨(⟨s.val+1,by omega⟩:Fin (4*k+1)).val - 1,by omega⟩:Fin (4*k+1))=⟨s.val,by omega⟩:=Fin.ext (by simp)
   rwa[c4] at h
  have d9:c ⟨t.val+1,by omega⟩=yy c (c ⟨t.val,by omega⟩)\/c ⟨t.val,by omega⟩=yy c (c ⟨t.val+1,by omega⟩):=by
   dsimp[yp] at hse
   by_cases hp1:s.val % 2=0 <;> by_cases hp2:t.val % 2=0
   ·rw[if_pos hp1,if_pos hp2] at hse
    exact Or.inr (by rw[<-(Prod.mk.inj hse).1,<-(Prod.mk.inj hse).2,d8])
   ·rw[if_pos hp1,if_neg hp2] at hse
    exact Or.inl (by rw[<-(Prod.mk.inj hse).1,<-(Prod.mk.inj hse).2,d8])
   ·rw[if_neg hp1,if_pos hp2] at hse
    exact Or.inl (by rw[<-(Prod.mk.inj hse).2,<-(Prod.mk.inj hse).1,d8])
   ·rw[if_neg hp1,if_neg hp2] at hse
    exact Or.inr (by rw[<-(Prod.mk.inj hse).2,<-(Prod.mk.inj hse).1,d8])
  dsimp[yC] at ht
  by_cases h1:yd c ⟨t.val+1,by omega⟩=t.val+1
  ·rw[if_pos h1] at ht;exact absurd ht (by decide)
  ·rw[if_neg h1,if_pos d9] at ht;exact absurd ht (by decide)
 let e3:Fin (4*k+1) × Fin (4*k+1)->ℕ:=
  fun e=>(univ.filter fun t:Fin (4*k)=>yp c t=e).card
 have e4:∑ e∈yt c,e3 e=4*k:=by
  rw[<-card_biUnion]
  ·have e5:(yt c).biUnion (fun e=>univ.filter fun t:Fin (4*k)=>yp c t=e)=univ:=by
    ext t;simp only[mem_biUnion,mem_filter,mem_univ,true_and,iff_true];exact ⟨yp c t,mem_image.mpr ⟨t,mem_univ _,rfl⟩,rfl⟩
   rw[e5];simp
  ·intro e1 _ e2 _ hne;change Disjoint _ _;rw[Finset.disjoint_left]
   intro t c6 c7;exact hne ((mem_filter.mp c6).2.symm.trans (mem_filter.mp c7).2)
 have e6:∀ e∈yt c,2<=e3 e:=fun e he=>by
  rcases mem_image.mp he with ⟨t,_,rfl⟩;exact hmult t
 have e7:∑ e∈yt c,(e3 e - 2)=2*cD c:=by
  have e8:(∑ e∈yt c,(e3 e - 2))+2*cE c=4*k:=by
   have h1:2*cE c=∑ _e∈yt c,2:=by
    rw[sum_const,smul_eq_mul,cE];ring
   rw[h1,<-sum_add_distrib]
   trans ∑ e∈yt c,e3 e
   ·refine sum_congr rfl fun e he=>Nat.sub_add_cancel (e6 e he)
   ·exact e4
  unfold cD;omega
 have e9:(univ.filter fun t:Fin (4*k)=>yC c t=2).card<=∑ e∈d4,e3 e:=by
  calc (univ.filter fun t:Fin (4*k)=>yC c t=2).card
      <=(d4.biUnion fun e=>univ.filter fun t:Fin (4*k)=>yp c t=e).card:=by
        refine card_le_card fun t ht=>?_
        exact mem_biUnion.mpr ⟨yp c t,d6 t (mem_filter.mp ht).2,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩
    _ =∑ e∈d4,e3 e:=by
        refine card_biUnion fun e1 _ e2 _ hne=>?_;change Disjoint _ _;rw[Finset.disjoint_left];intro t c6 c7;exact hne ((mem_filter.mp c6).2.symm.trans (mem_filter.mp c7).2)
 have f3:∑ e∈d4,e3 e<=2*d4.card+∑ e∈yt c,(e3 e - 2):=by
  have h1:∑ e∈d4,e3 e=2*d4.card+∑ e∈d4,(e3 e - 2):=by
   have h2:2*d4.card=∑ _e∈d4,2:=by rw[sum_const,smul_eq_mul];ring
   rw[h2,<-sum_add_distrib];refine sum_congr rfl fun e he=>(Nat.add_sub_cancel' (e6 e (Finset.sdiff_subset he))).symm
  have h3:∑ e∈d4,(e3 e - 2)<=∑ e∈yt c,(e3 e - 2):=
   sum_le_sum_of_subset Finset.sdiff_subset
  omega
 omega
lemma yE {k:ℕ} {c:Fin (4*k+1)->Fin (4*k+1)}
  (hc:yq k c) {t:ℕ} (ht:t+1< 4*k) (hne2k:t+1≠2*k)
  (hF:yC c ⟨t,by omega⟩=0) :
  yC c ⟨t+1,ht⟩≠1:=by
 rcases hc with ⟨hc0,_,hidemp,hbipart,hnb,_⟩
 have a4:yd c ⟨t+1,by omega⟩=t+1:=by
  by_contra hne
  dsimp[yC] at hF;rw[if_neg hne] at hF
  by_cases h2:c ⟨t+1,by omega⟩=yy c (c ⟨t,by omega⟩)\/c ⟨t,by omega⟩=yy c (c ⟨t+1,by omega⟩)
  ·rw[if_pos h2] at hF;exact absurd hF (by decide)
  ·rw[if_neg h2] at hF;exact absurd hF (by decide)
 intro hO;dsimp[yC] at hO
 have a5:yd c ⟨t+2,by omega⟩≠t+2:=by
  intro b4
  have a6:yd c ⟨(⟨t+1,ht⟩:Fin (4*k)).val+1,by omega⟩=(⟨t+1,ht⟩:Fin (4*k)).val+1:=by
   simpa using b4
  rw[if_pos a6] at hO;exact absurd hO (by decide)
 have a7:c ⟨t+2,by omega⟩=yy c (c ⟨t+1,by omega⟩)\/c ⟨t+1,by omega⟩=yy c (c ⟨t+2,by omega⟩):=by
  by_contra hno
  have a8:yd c ⟨(⟨t+1,ht⟩:Fin (4*k)).val+1,by omega⟩≠
    (⟨t+1,ht⟩:Fin (4*k)).val+1:=by simpa using a5
  rw[if_neg a8,if_neg (by simpa using hno)] at hO;exact absurd hO (by decide)
 rcases a7 with hup | hdown
 ·have a9:=yz c ⟨t+1,by omega⟩ a4 (by dsimp;omega)
  have b4:(⟨(⟨t+1,by omega⟩:Fin (4*k+1)).val - 1,by omega⟩:Fin (4*k+1))=⟨t,by omega⟩:=Fin.ext (by simp)
  rw[b4] at a9
  have b5:c ⟨t+2,by omega⟩=c ⟨t,by omega⟩:=by rw[<-a9];exact hup
  have b6:=hnb ⟨t+1,ht⟩ (by dsimp;omega) (by dsimp;omega);have h1:(⟨(⟨t+1,ht⟩:Fin (4*k)).val - 1,by omega⟩:Fin (4*k+1))=⟨t,by omega⟩:=Fin.ext rfl;have h2:(⟨(⟨t+1,ht⟩:Fin (4*k)).val+1,by omega⟩:Fin (4*k+1))=⟨t+2,by omega⟩:=Fin.ext rfl;rw[h1,h2] at b6;exact b6 b5.symm
 ·have b7:yd c ⟨t+2,by omega⟩<=t+2:=ye c ⟨t+2,by omega⟩
  have b8:yd c ⟨t+2,by omega⟩< t+2:=by omega
  have b9:c ⟨t+1,by omega⟩≠c ⟨t+2,by omega⟩:=by
   by_cases hp:(t+1) % 2=0
   ·exact hbipart ⟨t+1,by omega⟩ ⟨t+2,by omega⟩ hp (by dsimp;omega)
   ·exact (hbipart ⟨t+2,by omega⟩ ⟨t+1,by omega⟩ (by dsimp;omega) (by dsimp;omega)).symm
  have c4:yd c ⟨t+2,by omega⟩≠t+1:=fun b4=>by
   have hv:=yg c ⟨t+2,by omega⟩
   have c5:(⟨yd c ⟨t+2,by omega⟩,yf c ⟨t+2,by omega⟩⟩:Fin (4*k+1))=⟨t+1,by omega⟩:=Fin.ext b4
   rw[c5] at hv;exact b9 hv
  have c6:yd c ⟨t+2,by omega⟩<=t:=by omega
  have c7:yd c ⟨t+1,by omega⟩< t+1:=by
   have c8:∃ s:Fin (4*k+1),s.val<=t/\c s=yy c (c ⟨t+2,by omega⟩):=by
    unfold yy;have c9:∃ s:Fin (4*k+1),c s=c ⟨t+2,by omega⟩:=⟨⟨t+2,by omega⟩,rfl⟩;rw[dif_pos c9];dsimp only
    have hm:((univ.filter fun s:Fin (4*k+1)=>c s=c ⟨t+2,by omega⟩).min' _).val=yd c ⟨t+2,by omega⟩:=rfl
    split_ifs with h0
    ·exact ⟨0,Nat.zero_le t,hc0⟩
    ·exact ⟨⟨((univ.filter fun s:Fin (4*k+1)=>c s=c ⟨t+2,by omega⟩).min' _).val - 1,by omega⟩,by dsimp;omega,rfl⟩
   rcases c8 with ⟨s,hs_le,hs_eq⟩;have d0:=yh c (hs_eq.trans hdown.symm);omega
  omega
lemma yF {k:ℕ} (hk:1<=k) {c:Fin (4*k+1)->Fin (4*k+1)}
  (hc:yq k c):yC c ⟨0,by omega⟩=0:=by
 have a4:c 0≠c ⟨1,by omega⟩:=hc.2.2.2.1 0 ⟨1,by omega⟩ rfl rfl
 have a5:yd c ⟨1,by omega⟩=1:=by
  have a6:yd c ⟨1,by omega⟩<=1:=ye c ⟨1,by omega⟩
  have a7:yd c ⟨1,by omega⟩≠0:=fun h0=>by
   have hv:=yg c ⟨1,by omega⟩;have a8:(⟨yd c ⟨1,by omega⟩,yf c ⟨1,by omega⟩⟩:Fin (4*k+1))=0:=Fin.ext h0;rw[a8] at hv;exact a4 hv
  omega
 dsimp[yC];rw[if_pos a5]
lemma yG {k:ℕ} (hk:1<=k) :
  (univ.filter fun c:Fin (4*k+1)->Fin (4*k+1)=>
   yq k c/\cG c=0/\cD c=0).card<=1:=by
 rw[card_le_one];intro c1 hc1 c2 hc2;rcases (mem_filter.mp hc1).2 with ⟨hv1,hg1,hd1⟩;rcases (mem_filter.mp hc2).2 with ⟨hv2,hg2,hd2⟩
 have a4:∀ c,yq k c->cG c=0->cD c=0->∀ t:Fin (4*k+1),(c t).val=if t.val<=2*k then t.val else 4*k - t.val:=by
  intro c hv hg hd
  have a5:∀ t:Fin (4*k),yC c t≠2:=by
   have a6:=yD hk hv;rw[hg,hd] at a6;have a7:=card_eq_zero.mp (Nat.eq_zero_of_le_zero a6);intro t ht
   have hm:t∈univ.filter (fun t:Fin (4*k)=>yC c t=2):=
    mem_filter.mpr ⟨mem_univ t,ht⟩
   rw[a7] at hm;exact Finset.notMem_empty t hm
  have a8:∀ r:ℕ,(hr:r< 2*k)->yC c ⟨r,by omega⟩=0:=by
   intro r
   induction r with
   | zero=>intro _;exact yF hk hv
   | succ r ih=>
    intro hr;have a9:=ih (by omega);have b4:=yE hv (t:=r) (by omega) (by omega) a9;have b5:=a5 ⟨r+1,by omega⟩
    generalize hst:yC c ⟨r+1,by omega⟩=st
    fin_cases st
    ·rfl
    ·exact absurd hst b4
    ·exact absurd hst b5
  have b6:∀ r:ℕ,(hr:r<=2*k)->(c ⟨r,by omega⟩).val=r:=by
   intro r hr
   have b7:∀ s:Fin (4*k+1),s.val<=2*k->yd c s=s.val:=by
    intro s hs;rcases Nat.eq_zero_or_pos s.val with h0 | g0
    ·have:=ye c s;omega
    ·have hF:=a8 (s.val - 1) (by omega)
     have b8:yd c ⟨(⟨s.val - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩=(⟨s.val - 1,by omega⟩:Fin (4*k)).val+1:=by
      by_contra hne;dsimp[yC] at hF;rw[if_neg hne] at hF
      split_ifs at hF <;> exact absurd hF (by decide)
     have b9:(⟨(⟨s.val - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩:Fin (4*k+1))=s:=
      Fin.ext (by dsimp;omega)
     rw[b9] at b8;dsimp at b8;omega
   have c4:(c ⟨r,by omega⟩).val=(yk c ⟨r,by omega⟩).val:=by rw[hv.2.2.1]
   rw[c4];dsimp[yk];have c5:yd c ⟨r,by omega⟩=r:=b7 ⟨r,by omega⟩ hr;rw[c5]
   have c6:(univ.filter fun s:Fin (4*k+1)=>s.val< r/\yd c s=s.val)=univ.filter fun s:Fin (4*k+1)=>s.val< r:=by
    ext s;simp only[mem_filter,mem_univ,true_and,and_iff_left_iff_imp];intro hslt;exact b7 s (by omega)
   rw[c6]
   let f:Fin r->Fin (4*k+1):=fun x=>⟨x.val,by omega⟩
   have c7:(univ.filter fun s:Fin (4*k+1)=>s.val< r)=univ.image f:=by
    ext s;simp only[mem_filter,mem_univ,true_and,mem_image,f]
    exact ⟨fun h=>⟨⟨s.val,h⟩,Fin.ext rfl⟩,fun ⟨x,hx⟩=>by rw[<-hx];exact x.isLt⟩
   have c8:Function.Injective f:=fun _ _ h=>Fin.ext (by simpa[f] using congrArg Fin.val h);rw[c7,card_image_of_injective univ c8];simp
  have c9:cV c=2*k+1:=by
   have d0:=yx hk hv
   have d1:2*k+1<=cV c:=by
    let f:Fin (2*k+1)->Fin (4*k+1):=fun x=>c ⟨x.val,by omega⟩
    have d2:Function.Injective f:=fun x y hxy=>Fin.ext (by
     have hx:=b6 x.val (by omega);have hy:=b6 y.val (by omega)
     have:=congrArg Fin.val hxy
     dsimp[f] at this;omega)
    have d3:univ.image f⊆univ.image c:=by
     intro u hu;rcases mem_image.mp hu with ⟨x,_,rfl⟩;exact mem_image.mpr ⟨⟨x.val,by omega⟩,mem_univ _,rfl⟩
    have a6:=card_le_card d3;rw[card_image_of_injective _ d2] at a6;simpa[cV] using a6
   omega
  have d4:∀ s:Fin (4*k+1),(c s).val< cV c:=fun s=>by
   have c4:(c s).val=(yk c s).val:=by rw[hv.2.2.1]
   rw[c4];dsimp[yk]
   have d5:c s ∉ (univ.filter fun x:Fin (4*k+1)=>
     x.val< yd c s/\yd c x=x.val).image c:=by
    intro hm;rcases mem_image.mp hm with ⟨x,hx,hcx⟩;have d6:=(mem_filter.mp hx).2.1;have d7:=yh c hcx;omega
   have d3:(univ.filter fun x:Fin (4*k+1)=>
     x.val< yd c s/\yd c x=x.val).image c ⊂ univ.image c:=by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image (Finset.subset_univ _),fun f4=>?_⟩;exact d5 (f4.symm ▸ mem_image.mpr ⟨s,mem_univ _,rfl⟩)
   have d8:((univ.filter fun x:Fin (4*k+1)=>
     x.val< yd c s/\yd c x=x.val).image c).card=
     (univ.filter fun x:Fin (4*k+1)=>
      x.val< yd c s/\yd c x=x.val).card:=by
    refine card_image_of_injOn fun s1 hs1 s2 hs2 hcs=>?_;have h1:=(mem_filter.mp hs1).2.2;have h2:=(mem_filter.mp hs2).2.2;have d9:=(yj c s1 s2).mpr hcs;exact Fin.ext (by omega)
   rw[<-d8];exact card_lt_card d3
  have e3:∀ r:ℕ,2*k<=r->(hr:r< 4*k)->yC c ⟨r,hr⟩=1:=by
   intro r hr1 hr2;have b5:=a5 ⟨r,hr2⟩
   have e4:yC c ⟨r,hr2⟩≠0:=by
    intro hF
    have b8:yd c ⟨r+1,by omega⟩=r+1:=by
     by_contra hne;dsimp[yC] at hF;rw[if_neg hne] at hF
     split_ifs at hF <;> exact absurd hF (by decide)
    have e5:2*k< (c ⟨r+1,by omega⟩).val:=by
     have e6:yd c ⟨2*k,by omega⟩< yd c ⟨r+1,by omega⟩:=by
      have e7:=ye c ⟨2*k,by omega⟩;dsimp at e7;omega
     have h:=yl c e6;rw[hv.2.2.1,b6 (2*k) le_rfl] at h;exact h
    have e8:=d4 ⟨r+1,by omega⟩;omega
   generalize hst:yC c ⟨r,hr2⟩=st
   fin_cases st
   ·exact absurd hst e4
   ·rfl
   ·exact absurd hst b5
  have e9:∀ u:Fin (4*k+1),1<=u.val->u.val<=2*k->(yy c u).val=u.val - 1:=by
   intro u hu1 hu2;have f3:c ⟨u.val,by omega⟩=u:=Fin.ext (b6 u.val hu2)
   have b8:yd c ⟨u.val,by omega⟩=u.val:=by
    have hF:=a8 (u.val - 1) (by omega)
    have h1:yd c ⟨(⟨u.val - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩=(⟨u.val - 1,by omega⟩:Fin (4*k)).val+1:=by
     by_contra hne;dsimp[yC] at hF;rw[if_neg hne] at hF
     split_ifs at hF <;> exact absurd hF (by decide)
    have b9:(⟨(⟨u.val - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩:Fin (4*k+1))=⟨u.val,by omega⟩:=Fin.ext (by dsimp;omega)
    rw[b9] at h1;dsimp at h1;rw[h1];omega
   conv_lhs=>rw[<-f3]
   rw[yz c ⟨u.val,by omega⟩ b8 (by dsimp;omega)]
   have f4:(⟨(⟨u.val,by omega⟩:Fin (4*k+1)).val - 1,by omega⟩:Fin (4*k+1))=⟨u.val - 1,by omega⟩:=Fin.ext rfl
   rw[f4];exact b6 (u.val - 1) (by omega)
  have f5:∀ r:ℕ,2*k<=r->(hr:r< 4*k)->((c ⟨r+1,by omega⟩).val+1=(c ⟨r,by omega⟩).val)\/((c ⟨r,by omega⟩).val+1=(c ⟨r+1,by omega⟩).val):=by
   intro r hr1 hr2;have hO:=e3 r hr1 hr2
   have f6:c ⟨r+1,by omega⟩=yy c (c ⟨r,by omega⟩)\/c ⟨r,by omega⟩=yy c (c ⟨r+1,by omega⟩):=by
    by_contra hno
    dsimp[yC] at hO
    by_cases b8:yd c ⟨r+1,by omega⟩=r+1
    ·rw[if_pos b8] at hO;exact absurd hO (by decide)
    ·rw[if_neg b8,if_neg hno] at hO;exact absurd hO (by decide)
   have f7:∀ s:Fin (4*k+1),(c s).val<=2*k:=fun s=>by
    have:=d4 s;omega
   have f8:c ⟨r,by omega⟩≠c ⟨r+1,by omega⟩:=by
    by_cases hp:r % 2=0
    ·exact hv.2.2.2.1 ⟨r,by omega⟩ ⟨r+1,by omega⟩ hp (by dsimp;omega)
    ·exact (hv.2.2.2.1 ⟨r+1,by omega⟩ ⟨r,by omega⟩ (by dsimp;omega) (by dsimp;omega)).symm
   have f9:yy c 0=0:=by
    unfold yy;rw[dif_pos ⟨0,hv.1⟩]
    have hm:((univ.filter fun s:Fin (4*k+1)=>c s=0).min'
      (let ⟨t,ht⟩:=(⟨0,hv.1⟩:∃ s,c s=0);⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩)).val=0:=
     Nat.eq_zero_of_le_zero (min'_le (univ.filter fun s:Fin (4*k+1)=>c s=0)
      0 (mem_filter.mpr ⟨mem_univ 0,hv.1⟩))
    dsimp only;rw[dif_pos hm]
   rcases f6 with hup | hdown
   ·left
    have g0:1<=(c ⟨r,by omega⟩).val:=by
     by_contra h0
     have g1:c ⟨r,by omega⟩=0:=Fin.ext (by change (c ⟨r,by omega⟩).val=0;omega);rw[g1,f9] at hup;exact f8 (g1.trans hup.symm)
    have:=e9 (c ⟨r,by omega⟩) g0 (f7 _)
    rw[<-hup] at this;omega
   ·right
    have g0:1<=(c ⟨r+1,by omega⟩).val:=by
     by_contra h0
     have g1:c ⟨r+1,by omega⟩=0:=Fin.ext (by change (c ⟨r+1,by omega⟩).val=0;omega);rw[g1,f9] at hdown;exact f8 (hdown.trans g1.symm)
    have:=e9 (c ⟨r+1,by omega⟩) g0 (f7 _)
    rw[<-hdown] at this;omega
  have g2:∀ r:ℕ,(hr:r<=2*k)->2*k - r<=(c ⟨2*k+r,by omega⟩).val:=by
   intro r
   induction r with
   | zero=>intro _;have:=b6 (2*k) le_rfl;simpa using this.ge
   | succ r ih=>
    intro hr;have a9:=ih (by omega);have g3:=f5 (2*k+r) (by omega) (by omega)
    have g4:(⟨2*k+r+1,by omega⟩:Fin (4*k+1))=⟨2*k+(r+1),by omega⟩:=
     Fin.ext (by dsimp;omega)
    rw[g4] at g3;omega
  have g5:∀ r:ℕ,(hr:r<=2*k)->(c ⟨2*k+r,by omega⟩).val=2*k - r:=by
   intro r hr
   have g6:∀ d:ℕ,(hd:d<=2*k)->(c ⟨4*k - d,by omega⟩).val=d:=by
    intro d
    induction d with
    | zero=>
     intro _
     have g7:(⟨4*k - 0,by omega⟩:Fin (4*k+1))=Fin.last (4*k):=
      Fin.ext (by simp[Fin.last])
     rw[g7,hv.2.1];rfl
    | succ d ih=>
     intro hd;have g8:=ih (by omega);have g3:=f5 (4*k - (d+1)) (by omega) (by omega);have d1:=g2 (2*k - (d+1)) (by omega)
     have g4:(⟨4*k - (d+1)+1,by omega⟩:Fin (4*k+1))=⟨4*k - d,by omega⟩:=
      Fin.ext (by dsimp;omega)
     have g9:(⟨2*k+(2*k - (d+1)),by omega⟩:Fin (4*k+1))=⟨4*k - (d+1),by omega⟩:=
      Fin.ext (by dsimp;omega)
     rw[g4,g8] at g3;rw[g9] at d1;omega
   have h:=g6 (2*k - r) (by omega)
   have f4:(⟨4*k - (2*k - r),by omega⟩:Fin (4*k+1))=⟨2*k+r,by omega⟩:=
    Fin.ext (by dsimp;omega)
   rw[f4] at h;exact h
  intro t;split_ifs with ht
  ·exact b6 t.val ht
  ·have h:=g5 (t.val - 2*k) (by omega)
   have f4:(⟨2*k+(t.val - 2*k),by omega⟩:Fin (4*k+1))=t:=Fin.ext (by dsimp;omega);rw[f4] at h;omega
 funext t;exact Fin.ext ((a4 c1 hv1 hg1 hd1 t).trans (a4 c2 hv2 hg2 hd2 t).symm)
def yH {k:ℕ} (c:Fin (4*k+1)->Fin (4*k+1)):Finset (Fin (4*k)):=
 univ.filter fun t:Fin (4*k)=>
  t.val=0\/t.val=2*k\/yC c t=2\/∃ h:0< t.val,yC c ⟨t.val - 1,by omega⟩≠yC c t
lemma yI {k:ℕ} (hk:1<=k) {c:Fin (4*k+1)->Fin (4*k+1)}
  (hc:yq k c) :
  (yH c).card<=6*cG c+6*cD c+3:=by
 let a4:=univ.filter fun t:Fin (4*k)=>yC c t=2
 have hN:a4.card<=2*cG c+2*cD c:=yD hk hc
 let S0:Finset (Fin (4*k)):={⟨0,by omega⟩,⟨2*k,by omega⟩}
 let S1:=a4
 let S2:=univ.filter fun t:Fin (4*k)=>
  ∃ h:0< t.val,yC c ⟨t.val - 1,by omega⟩=2
 let S3:=univ.filter fun t:Fin (4*k)=>
  ∃ h:0< t.val,yC c ⟨t.val - 1,by omega⟩=1/\yC c t=0
 have a5:yH c⊆S0∪S1∪S2∪S3:=by
  intro t ht;rcases (mem_filter.mp ht).2 with h0 | h2k | h2 | ⟨hpos,c5⟩
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (by simp[S0,Fin.ext_iff,h0])))
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (by simp[S0,Fin.ext_iff,h2k])))
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (mem_filter.mpr ⟨mem_univ t,h2⟩)))
  ·generalize hprev:yC c ⟨t.val - 1,by omega⟩=prev
   fin_cases prev
   ·generalize hcur:yC c t=cur
    fin_cases cur
    ·exact absurd (hprev.trans hcur.symm) c5
    ·by_cases ht2k:t.val=2*k
     ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
       (by simp[S0,Fin.ext_iff,ht2k])))
     ·exfalso
      have a6:=yE hc (t:=t.val - 1) (by omega) (by omega) hprev;have a7:(⟨t.val - 1+1,by omega⟩:Fin (4*k))=t:=Fin.ext (by dsimp;omega);rw[a7] at a6;exact a6 hcur
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_filter.mpr ⟨mem_univ t,hcur⟩)))
   ·generalize hcur:yC c t=cur
    fin_cases cur
    ·exact Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univ t,hpos,hprev,hcur⟩)
    ·exact absurd (hprev.trans hcur.symm) c5
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_filter.mpr ⟨mem_univ t,hcur⟩)))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _
     (mem_filter.mpr ⟨mem_univ t,hpos,hprev⟩))
 have a8:S0.card<=2:=card_le_two
 have a9:S2.card<=a4.card:=by
  let f:S2->a4:=fun ⟨t,ht⟩=>
   have h:=(mem_filter.mp ht).2
   ⟨⟨t.val - 1,by omega⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
  have b4:Function.Injective f:=by
   rintro ⟨t1,ht1⟩ ⟨t2,ht2⟩ heq
   have h1:=(mem_filter.mp ht1).2.1;have h2:=(mem_filter.mp ht2).2.1;have hv:=congrArg (fun x:a4=>x.val.val) heq;dsimp[f] at hv;exact Subtype.ext (Fin.ext (by dsimp at hv ⊢;omega))
  have b5:=Fintype.card_le_of_injective f b4;rw[Fintype.card_coe,Fintype.card_coe] at b5;exact b5
 have b6:S3.card<=1+a4.card:=by
  let b7:Finset (Fin (4*k)):={⟨2*k,by omega⟩}∪S2
  have b8:b7.card<=1+a4.card:=by
   calc b7.card
       <=({⟨2*k,by omega⟩}:Finset (Fin (4*k))).card+S2.card:=card_union_le _ _
     _ =1+S2.card:=by simp
     _ <=1+a4.card:=by omega
  have b9:∀ t∈S3,∃ s:Fin (4*k),s∈b7/\s.val< t.val/\(∀ r:Fin (4*k),s.val<=r.val->r.val< t.val->yC c r=1):=by
   intro t ht;rcases (mem_filter.mp ht).2 with ⟨hpos,hOprev,_⟩
   let c4:Finset (Fin (4*k)):=univ.filter fun s:Fin (4*k)=>
    s.val< t.val/\∀ r:Fin (4*k),s.val<=r.val->r.val< t.val->yC c r=1
   have c5:c4.Nonempty:=⟨⟨t.val - 1,by omega⟩,mem_filter.mpr
    ⟨mem_univ _,by dsimp;omega,fun r h1 h2=>by
     have hr:r=⟨t.val - 1,by omega⟩:=Fin.ext (by dsimp at h1 ⊢;omega)
     rw[hr];exact hOprev⟩⟩
   let s:=c4.min' c5
   have c6:=min'_mem c4 c5;rcases (mem_filter.mp c6).2 with ⟨hs_lt,hs_all⟩;refine ⟨s,?_,hs_lt,hs_all⟩
   by_cases hs2k:s.val=2*k
   ·exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hs2k))
   ·refine Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univ s,?_⟩)
    have c7:0< s.val:=by
     by_contra h0
     have c8:s=⟨0,by omega⟩:=Fin.ext (by dsimp;omega);have c9:=yF hk hc;have d0:=hs_all ⟨0,by omega⟩ (by change s.val<=0;rw[c8]) (by dsimp;omega);rw[c9] at d0;exact absurd d0 (by decide)
    refine ⟨c7,?_⟩
    generalize hsp:yC c ⟨s.val - 1,by omega⟩=sp
    fin_cases sp
    ·exfalso
     have a6:=yE hc (t:=s.val - 1) (by omega) (by omega) hsp;have a7:(⟨s.val - 1+1,by omega⟩:Fin (4*k))=s:=Fin.ext (by dsimp;omega);rw[a7] at a6;exact a6 (hs_all s le_rfl hs_lt)
    ·exfalso
     have d1:(⟨s.val - 1,by omega⟩:Fin (4*k))∈c4:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,fun r h1 h2=>?_⟩
      by_cases hr:r.val=s.val - 1
      ·have:r=⟨s.val - 1,by omega⟩:=Fin.ext hr;rw[this];exact hsp
      ·exact hs_all r (by dsimp at h1;omega) h2
     have b5:=min'_le c4 ⟨s.val - 1,by omega⟩ d1;change s.val<=s.val - 1 at b5;omega
    ·rfl
  let d2:S3->b7:=fun ⟨t,ht⟩=>
   ⟨Classical.choose (b9 t ht),(Classical.choose_spec (b9 t ht)).1⟩
  have b4:Function.Injective d2:=by
   rintro ⟨t1,ht1⟩ ⟨t2,ht2⟩ heq
   have d3:Classical.choose (b9 t1 ht1)=Classical.choose (b9 t2 ht2):=
    congrArg Subtype.val heq
   set s:=Classical.choose (b9 t1 ht1)
   have d4:=Classical.choose_spec (b9 t1 ht1);have d5:=Classical.choose_spec (b9 t2 ht2);rw[<-d3] at d5;have d6:yC c t1=0:=(mem_filter.mp ht1).2.2.2;have d7:yC c t2=0:=(mem_filter.mp ht2).2.2.2;apply Subtype.ext;apply Fin.ext
   by_contra c5
   rcases lt_or_gt_of_ne c5 with hlt | hgt
   ·have:=d5.2.2 t1 d4.2.1.le hlt;rw[d6] at this;exact absurd this (by decide)
   ·have:=d4.2.2 t2 d5.2.1.le hgt;rw[d7] at this;exact absurd this (by decide)
  have b5:=Fintype.card_le_of_injective d2 b4;rw[Fintype.card_coe,Fintype.card_coe] at b5;omega
 have h1:=card_le_card a5;have h2:=card_union_le (S0∪S1∪S2) S3;have h3:=card_union_le (S0∪S1) S2;have h4:=card_union_le S0 S1;dsimp[S1] at h1 h2 h3 h4;omega
lemma yJ {k g d:ℕ} (hk:1<=k) :
  (univ.filter fun c:Fin (4*k+1)->Fin (4*k+1)=>
   yq k c/\cG c=g/\cD c=d).card<=
   (16*k+5)^(18*g+18*d+9):=by
 classical
 let L:=6*g+6*d+3
 let a4:=univ.filter fun c:Fin (4*k+1)->Fin (4*k+1)=>
  yq k c/\cG c=g/\cD c=d
 let a5:=Fin L->Option (Fin 3 × Fin (4*k+1) × Fin (4*k+1) × Fin (4*k+1))
 let a6:(Fin (4*k+1)->Fin (4*k+1))->ℕ->ℕ:=fun c i=>
  if h:i< (yH c).card then ((yH c).orderEmbOfFin rfl ⟨i,h⟩).val else 4*k
 let a7:(Fin (4*k+1)->Fin (4*k+1))->ℕ->ℕ->Fin (4*k+1):=fun c t0 t1=>
  let S:=univ.filter fun s:Fin (4*k+1)=>
   t0<=s.val/\s.val<=t1/\
   ∀ r:Fin (4*k),s.val<=r.val->r.val< t1->c ⟨r.val,by omega⟩=yy c (c ⟨r.val+1,by omega⟩)
  if hne:S.Nonempty then S.min' hne else ⟨0,by omega⟩
 let a8:a4->a5:=fun ⟨c,_⟩ i=>
  if h:i.val< (yH c).card then
   let t0:=a6 c i.val
   let t1:=a6 c (i.val+1)
   let a9:=yC c ((yH c).orderEmbOfFin rfl ⟨i.val,h⟩)
   some (a9,⟨t1,by
    dsimp[t1,a6];split_ifs with h1
    ·exact lt_trans ((yH c).orderEmbOfFin rfl ⟨i.val+1,h1⟩).isLt (Nat.lt_succ_self _)
    ·omega⟩,
    if a9=1 then a7 c t0 t1 else ⟨0,by omega⟩,
    c ⟨t1,by
     dsimp[t1,a6];split_ifs with h1
     ·exact lt_trans ((yH c).orderEmbOfFin rfl ⟨i.val+1,h1⟩).isLt (Nat.lt_succ_self _)
     ·omega⟩)
  else none
 have b4:Function.Injective a8:=by
  rintro ⟨c1,hc1⟩ ⟨c2,hc2⟩ hcode
  rcases (mem_filter.mp hc1).2 with ⟨hv1,hg1,m0⟩;rcases (mem_filter.mp hc2).2 with ⟨hv2,hg2,m1⟩
  have b5:(yH c1).card<=L:=by
   have:=yI hk hv1;dsimp[L];omega
  have b6:(yH c2).card<=L:=by
   have:=yI hk hv2;dsimp[L];omega
  have b7:(yH c1).card=(yH c2).card:=by
   by_contra hne
   rcases lt_or_gt_of_ne hne with j7 | hgt
   ·have h:=congrFun hcode ⟨(yH c1).card,by omega⟩
    dsimp[a8] at h;simp only[dif_neg (lt_irrefl _),dif_pos j7] at h
    cases h
   ·have h:=congrFun hcode ⟨(yH c2).card,by omega⟩
    dsimp[a8] at h;simp only[dif_pos hgt,dif_neg (lt_irrefl _)] at h
    cases h
  let q:=(yH c1).card
  have b8:∀ c,yq k c->(⟨0,by omega⟩:Fin (4*k))∈yH c:=fun c _=>
   mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have b9:∀ c,yq k c->a6 c 0=0:=fun c hv=>by
   have c4:0< (yH c).card:=card_pos.mpr ⟨⟨0,by omega⟩,b8 c hv⟩;dsimp[a6];rw[dif_pos c4]
   have c5:((yH c).orderEmbOfFin rfl ⟨0,c4⟩)<=⟨0,by omega⟩:=by
    have c6:=(yH c).orderEmbOfFin_zero rfl c4;rw[c6];exact min'_le _ _ (b8 c hv)
   exact Nat.eq_zero_of_le_zero c5
  have c7:∀ c i,i< (yH c).card->a6 c i< a6 c (i+1):=by
   intro c i hi;dsimp[a6];rw[dif_pos hi];split_ifs with h1
   ·exact ((yH c).orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩:Fin _)< ⟨i+1,h1⟩ from Nat.lt_succ_self i)
   ·exact ((yH c).orderEmbOfFin rfl ⟨i,hi⟩).isLt
  have c8:∀ i,(hi:i< q)->a6 c1 (i+1)=a6 c2 (i+1):=fun i hi=>by
   have h:=congrFun hcode ⟨i,by omega⟩;dsimp[a8] at h
   simp only[dif_pos (show i< (yH c1).card from hi),dif_pos (show i< (yH c2).card by omega)] at h
   have c9:=Option.some.inj h;exact congrArg (fun x=>x.2.1.val) c9
  have d0:∀ i,i<=q->a6 c1 i=a6 c2 i:=fun i hi=>by
   cases i with
   | zero=>rw[b9 c1 hv1,b9 c2 hv2]
   | succ i=>exact c8 i (by omega)
  have d1:∀ c i,(hi:i< (yH c).card)->∀ r:Fin (4*k),a6 c i<=r.val->r.val< a6 c (i+1)->yC c r=yC c ((yH c).orderEmbOfFin rfl ⟨i,hi⟩)/\(a6 c i< r.val->r.val≠2*k/\yC c r≠2):=by
   intro c i hi
   have d2:∀ r:Fin (4*k),a6 c i< r.val->r.val< a6 c (i+1)->r ∉ yH c:=by
    intro r h1 h2 hm;obtain ⟨j,hj⟩:=(orderIsoOfFin (yH c) rfl).surjective ⟨r,hm⟩;have d3:(yH c).orderEmbOfFin rfl j=r:=congrArg Subtype.val hj
    have d4:i< j.val:=by
     have h':(⟨i,hi⟩:Fin (yH c).card)< j:=by
      rw[<-((yH c).orderEmbOfFin rfl).lt_iff_lt,d3];dsimp[a6] at h1;rw[dif_pos hi] at h1;exact h1
     exact h'
    have d5:j.val< i+1:=by
     dsimp[a6] at h2;split_ifs at h2 with hi1
     ·have d6:j< ⟨i+1,hi1⟩:=by
       rw[<-((yH c).orderEmbOfFin rfl).lt_iff_lt,d3];exact h2
      exact d6
     ·omega
    omega
   intro r h1 h2
   have d7:a6 c (i+1)<=4*k:=by
    dsimp[a6];split_ifs with h1'
    ·exact ((yH c).orderEmbOfFin rfl ⟨i+1,h1'⟩).isLt.le
    ·exact le_rfl
   have d8:∀ d:ℕ,(hd:a6 c i+d< a6 c (i+1))->yC c ⟨a6 c i+d,by omega⟩=yC c ((yH c).orderEmbOfFin rfl ⟨i,hi⟩):=by
    intro d
    induction d with
    | zero=>
     intro _;congr 1;apply Fin.ext;simp[a6,dif_pos hi]
    | succ d ih=>
     intro hd;have d9:=ih (by omega);have e3:=d2 ⟨a6 c i+(d+1),by omega⟩ (by dsimp;omega) (by dsimp;omega)
     by_contra hne
     apply e3;refine mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr (Or.inr ⟨by dsimp;omega,?_⟩))⟩
     have e4:(⟨(⟨a6 c i+(d+1),by omega⟩:Fin (4*k)).val - 1,by omega⟩:Fin (4*k))=⟨a6 c i+d,by omega⟩:=Fin.ext rfl
     rw[e4,d9];exact Ne.symm hne
   have e5:yC c r=yC c ((yH c).orderEmbOfFin rfl ⟨i,hi⟩):=by
    have h:=d8 (r.val - a6 c i) (by omega)
    have e4:(⟨a6 c i+(r.val - a6 c i),by omega⟩:Fin (4*k))=r:=
     Fin.ext (by dsimp;omega)
    rwa[e4] at h
   refine ⟨e5,fun j7=>?_⟩;have e3:=d2 r j7 h2
   refine ⟨fun h2k=>e3 (mem_filter.mpr ⟨mem_univ r,Or.inr (Or.inl h2k)⟩),fun hN=>e3 (mem_filter.mpr ⟨mem_univ r,Or.inr (Or.inr (Or.inl hN))⟩)⟩
  have e6:∀ i:ℕ,i<=q->∀ t:Fin (4*k+1),t.val<=a6 c1 i->c1 t=c2 t:=by
   intro i
   induction i with
   | zero=>
    intro _ t ht;rw[b9 c1 hv1] at ht;have e7:t=0:=Fin.ext (Nat.eq_zero_of_le_zero ht);rw[e7,hv1.1,hv2.1]
   | succ i ih=>
    intro hi;have e8:=ih (by omega);have e9:=congrFun hcode ⟨i,by omega⟩;dsimp[a8] at e9
    simp only[dif_pos (show i< (yH c1).card by omega),dif_pos (show i< (yH c2).card by omega)] at e9
    have c9:=Option.some.inj e9
    have f3:yC c1 ((yH c1).orderEmbOfFin rfl ⟨i,by omega⟩)=yC c2 ((yH c2).orderEmbOfFin rfl ⟨i,by omega⟩):=congrArg Prod.fst c9
    have f4:a6 c1 i=a6 c2 i:=d0 i (by omega);have f5:a6 c1 (i+1)=a6 c2 (i+1):=d0 (i+1) hi
    have f6:a6 c1 (i+1)<=4*k:=by
     dsimp[a6];split_ifs with h1'
     ·exact ((yH c1).orderEmbOfFin rfl ⟨i+1,h1'⟩).isLt.le
     ·exact le_rfl
    have f7:c1 ⟨a6 c1 (i+1),by omega⟩=c2 ⟨a6 c1 (i+1),by omega⟩:=by
     have he:=congrArg (fun x=>x.2.2.2) c9
     have e4:(⟨a6 c2 (i+1),by omega⟩:Fin (4*k+1))=⟨a6 c1 (i+1),by omega⟩:=Fin.ext f5.symm
     rwa[e4] at he
    set t0:=a6 c1 i
    set t1:=a6 c1 (i+1)
    have f8:t0< t1:=c7 c1 i (by omega)
    generalize htg:yC c1 ((yH c1).orderEmbOfFin rfl ⟨i,by omega⟩)=tg
    fin_cases tg
    ·have f9:∀ d:ℕ,t0+d<=t1->∀ t:Fin (4*k+1),t.val<=t0+d->c1 t=c2 t:=by
      intro d
      induction d with
      | zero=>intro _ t ht;exact e8 t (by omega)
      | succ d ihd=>
       intro hd t ht;have g0:=ihd (by omega)
       by_cases j7:t.val<=t0+d
       ·exact g0 t j7
       ·have g1:t=⟨t0+d+1,by omega⟩:=Fin.ext (by dsimp;omega)
        rw[g1]
        have g2:yC c1 ⟨t0+d,by omega⟩=0:=by
         rw[(d1 c1 i (by omega) ⟨t0+d,by omega⟩ (by dsimp;omega) (by dsimp;omega)).1,htg];rfl
        have g3:yC c2 ⟨t0+d,by omega⟩=0:=by
         rw[(d1 c2 i (by omega) ⟨t0+d,by omega⟩ (by dsimp;omega) (by dsimp;omega)).1,<-f3,htg];rfl
        have g4:yd c1 ⟨t0+d+1,by omega⟩=t0+d+1:=by
         by_contra hne;dsimp[yC] at g2;rw[if_neg hne] at g2
         split_ifs at g2 <;> exact absurd g2 (by decide)
        have g5:yd c2 ⟨t0+d+1,by omega⟩=t0+d+1:=by
         by_contra hne;dsimp[yC] at g3;rw[if_neg hne] at g3
         split_ifs at g3 <;> exact absurd g3 (by decide)
        apply Fin.ext
        have g6:(c1 ⟨t0+d+1,by omega⟩).val=(yk c1 ⟨t0+d+1,by omega⟩).val:=
         congrArg (fun f=>(f ⟨t0+d+1,by omega⟩).val) hv1.2.2.1.symm
        have g7:(c2 ⟨t0+d+1,by omega⟩).val=(yk c2 ⟨t0+d+1,by omega⟩).val:=
         congrArg (fun f=>(f ⟨t0+d+1,by omega⟩).val) hv2.2.2.1.symm
        rw[g6,g7];dsimp[yk];rw[g4,g5];congr 1;ext s;simp only[mem_filter,mem_univ,true_and];constructor <;> rintro ⟨hslt,hsfa⟩
        ·exact ⟨hslt,(yA g0 (by omega)).symm.trans hsfa⟩
        ·exact ⟨hslt,(yA g0 (by omega)).trans hsfa⟩
     intro t ht;exact f9 (t1 - t0) (by omega) t (by omega)
    ·have g8:yC c1 ((yH c1).orderEmbOfFin rfl ⟨i,by omega⟩)=1:=by
      simpa using htg
     have g9:a7 c1 t0 t1=a7 c2 t0 t1:=by
      have h8:=congrArg (fun x=>x.2.2.1) c9;dsimp at h8;rw[if_pos g8,if_pos (f3.symm.trans g8),<-f4,<-f5] at h8;exact h8
     have h9:∀ c,yq k c->(∀ r:Fin (4*k),t0<=r.val->r.val< t1->yC c r=1)->(∀ r:Fin (4*k),t0< r.val->r.val< t1->r.val≠2*k)->(∀ r:Fin (4*k+1),t0<=r.val->r.val<=t1->yd c r<=t0)/\t0<=(a7 c t0 t1).val/\(a7 c t0 t1).val<=t1/\(∀ r:Fin (4*k),t0<=r.val->r.val< (a7 c t0 t1).val->c ⟨r.val+1,by omega⟩=yy c (c ⟨r.val,by omega⟩))/\(∀ r:Fin (4*k),(a7 c t0 t1).val<=r.val->r.val< t1->c ⟨r.val,by omega⟩=yy c (c ⟨r.val+1,by omega⟩)):=by
      intro c hv hallO hno2k
      have j3:∀ r:Fin (4*k+1),t0<=r.val->r.val<=t1->yd c r<=t0:=by
       intro r hr1 hr2
       have j4:∀ m:ℕ,(hm1:m<=t1)->t0<=m->yd c ⟨m,by omega⟩<=t0:=by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm=>
         intro hm1 hm0
         by_cases m3:m=t0
         ·subst m3;exact ye c ⟨t0,by omega⟩
         ·have hO:=hallO ⟨m - 1,by omega⟩ (by dsimp;omega) (by dsimp;omega)
          have j5:yd c ⟨m,by omega⟩≠m:=by
           intro hEq;dsimp[yC] at hO
           have e4:(⟨(⟨m - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩:Fin (4*k+1))=⟨m,by omega⟩:=Fin.ext (by dsimp;omega)
           have j6:yd c ⟨(⟨m - 1,by omega⟩:Fin (4*k)).val+1,by omega⟩=(⟨m - 1,by omega⟩:Fin (4*k)).val+1:=by
            rw[e4,hEq];dsimp;omega
           rw[if_pos j6] at hO;exact absurd hO (by decide)
          have c5:=ye c ⟨m,by omega⟩;dsimp at c5
          have j7:yd c ⟨m,by omega⟩< m:=by omega
          by_cases hlt0:yd c ⟨m,by omega⟩<=t0
          ·exact hlt0
          ·have j8:=ihm (yd c ⟨m,by omega⟩) j7 (by omega) (by omega)
           have j9:=yi c ⟨m,by omega⟩;omega
       exact j4 r.val hr2 hr1
      let S:=univ.filter fun s:Fin (4*k+1)=>
       t0<=s.val/\s.val<=t1/\
       ∀ r:Fin (4*k),s.val<=r.val->r.val< t1->c ⟨r.val,by omega⟩=yy c (c ⟨r.val+1,by omega⟩)
      have k0:(⟨t1,by omega⟩:Fin (4*k+1))∈S:=
       mem_filter.mpr ⟨mem_univ _,f8.le,le_rfl,fun r h1 h2=>by dsimp at h1;omega⟩
      have k3:S.Nonempty:=⟨⟨t1,by omega⟩,k0⟩
      have k4:a7 c t0 t1=S.min' k3:=by dsimp[a7];rw[dif_pos k3]
      have k5:=min'_mem S k3;rcases (mem_filter.mp k5).2 with ⟨hs_ge,hs_le,hs_down⟩;rw[<-k4] at hs_ge hs_le hs_down;refine ⟨j3,hs_ge,hs_le,?_,hs_down⟩
      have k6:∀ r:Fin (4*k),t0<=r.val->r.val< t1->c ⟨r.val+1,by omega⟩=yy c (c ⟨r.val,by omega⟩)\/c ⟨r.val,by omega⟩=yy c (c ⟨r.val+1,by omega⟩):=by
       intro r hr1 hr2;have hO:=hallO r hr1 hr2
       by_contra hno
       dsimp[yC] at hO
       by_cases j5:yd c ⟨r.val+1,by omega⟩=r.val+1
       ·rw[if_pos j5] at hO;exact absurd hO (by decide)
       ·rw[if_neg j5,if_neg hno] at hO;exact absurd hO (by decide)
      have k7:∀ r:ℕ,t0<=r->(hr2:r+1< t1)->c ⟨r,by omega⟩=yy c (c ⟨r+1,by omega⟩)->c ⟨r+1,by omega⟩=yy c (c ⟨r+2,by omega⟩):=by
       intro r hr1 hr2 hD;rcases k6 ⟨r+1,by omega⟩ (by dsimp;omega) hr2 with hU | hD2
       ·exfalso
        have k8:c ⟨r,by omega⟩=c ⟨r+2,by omega⟩:=hD.trans hU.symm
        have k9:=hv.2.2.2.2.1 ⟨r+1,by omega⟩ (by dsimp;omega)
         (hno2k ⟨r+1,by omega⟩ (by dsimp;omega) hr2)
        have h1:(⟨(⟨r+1,by omega⟩:Fin (4*k)).val - 1,by omega⟩:Fin (4*k+1))=⟨r,by omega⟩:=Fin.ext rfl;have h2:(⟨(⟨r+1,by omega⟩:Fin (4*k)).val+1,by omega⟩:Fin (4*k+1))=⟨r+2,by omega⟩:=Fin.ext rfl;rw[h1,h2] at k9;exact k9 k8
       ·exact hD2
      intro r hr1 hr2;rcases k6 r hr1 (lt_of_lt_of_le hr2 hs_le) with hU | hD
      ·exact hU
      ·exfalso
       have l0:∀ d:ℕ,(hd:r.val+d< t1)->c ⟨r.val+d,by omega⟩=yy c (c ⟨r.val+d+1,by omega⟩):=by
        intro d
        induction d with
        | zero=>intro _;simpa using hD
        | succ d ihd=>
         intro hd;exact k7 (r.val+d) (by omega) (by omega) (ihd (by omega))
       have l1:(⟨r.val,by omega⟩:Fin (4*k+1))∈S:=by
        refine mem_filter.mpr ⟨mem_univ _,hr1,(lt_of_lt_of_le hr2 hs_le).le,fun x hx1 hx2=>?_⟩;dsimp at hx1;have h:=l0 (x.val - r.val) (by omega)
        have h1:(⟨r.val+(x.val - r.val),by omega⟩:Fin (4*k+1))=⟨x.val,by omega⟩:=
         Fin.ext (by dsimp;omega)
        have h2:(⟨r.val+(x.val - r.val)+1,by omega⟩:Fin (4*k+1))=⟨x.val+1,by omega⟩:=
         Fin.ext (by dsimp;omega)
        rwa[h1,h2] at h
       have c5:=min'_le S ⟨r.val,by omega⟩ l1;rw[<-k4] at c5;change (a7 c t0 t1).val<=r.val at c5;omega
     have l2:=h9 c1 hv1
      (fun r h1 h2=>by rw[(d1 c1 i (by omega) r h1 h2).1,g8])
      (fun r h1 h2=>(d1 c1 i (by omega) r h1.le h2).2 h1 |>.1)
     have l3:=h9 c2 hv2
      (fun r h1 h2=>by rw[(d1 c2 i (by omega) r (by omega) (by omega)).1,<-f3,g8])
      (fun r h1 h2=>(d1 c2 i (by omega) r (by omega) (by omega)).2 (by omega) |>.1)
     rw[<-g9] at l3
     set s:=(a7 c1 t0 t1).val
     have l4:∀ u:Fin (4*k+1),(∃ x:Fin (4*k+1),x.val<=t0/\c1 x=u)->yy c1 u=yy c2 u:=by
      rintro u ⟨x,hx,rfl⟩;exact yB e8 hx
     have l5:∀ d:ℕ,(hd:t0+d<=s)->c1 ⟨t0+d,by omega⟩=c2 ⟨t0+d,by omega⟩:=by
      intro d
      induction d with
      | zero=>intro _;exact e8 ⟨t0,by omega⟩ (by dsimp;omega)
      | succ d ihd=>
       intro hd;have d9:=ihd (by omega);have l6:=l2.2.2.2.1 ⟨t0+d,by omega⟩ (by dsimp;omega) (by dsimp;omega);have l7:=l3.2.2.2.1 ⟨t0+d,by omega⟩ (by dsimp;omega) (by dsimp;omega);dsimp only at l6 l7
       have e4:(⟨t0+(d+1),by omega⟩:Fin (4*k+1))=⟨t0+d+1,by omega⟩:=
        Fin.ext (by dsimp;omega)
       rw[e4,l6,l7,<-d9]
       exact l4 _ ⟨⟨yd c1 ⟨t0+d,by omega⟩,yf c1 _⟩,l2.1 ⟨t0+d,by omega⟩ (by dsimp;omega) (by dsimp;omega),yg c1 _⟩
     have l8:∀ d:ℕ,(hd:s+d<=t1)->c1 ⟨t1 - d,by omega⟩=c2 ⟨t1 - d,by omega⟩:=by
      intro d
      induction d with
      | zero=>intro _;simpa using f7
      | succ d ihd=>
       intro hd;have l9:=ihd (by omega);have m0:=l2.2.2.2.2 ⟨t1 - (d+1),by omega⟩ (by dsimp;omega) (by dsimp;omega);have m1:=l3.2.2.2.2 ⟨t1 - (d+1),by omega⟩ (by dsimp;omega) (by dsimp;omega)
       have m2:(⟨t1 - (d+1)+1,by omega⟩:Fin (4*k+1))=⟨t1 - d,by omega⟩:=
        Fin.ext (by dsimp;omega)
       rw[m2] at m0 m1;rw[m0,m1,<-l9]
       exact l4 _ ⟨⟨yd c1 ⟨t1 - d,by omega⟩,yf c1 _⟩,l2.1 ⟨t1 - d,by omega⟩ (by dsimp;omega) (by dsimp;omega),yg c1 _⟩
     intro t ht
     by_cases h1:t.val<=t0
     ·exact e8 t h1
     ·by_cases h2:t.val<=s
      ·have h:=l5 (t.val - t0) (by omega)
       have m3:(⟨t0+(t.val - t0),by omega⟩:Fin (4*k+1))=t:=Fin.ext (by dsimp;omega);rwa[m3] at h
      ·have h:=l8 (t1 - t.val) (by omega)
       have m3:(⟨t1 - (t1 - t.val),by omega⟩:Fin (4*k+1))=t:=Fin.ext (by dsimp;omega);rwa[m3] at h
    ·have m4:t1=t0+1:=by
      by_contra hne
      have j7:t0+1< t1:=by omega
      have h2:=(d1 c1 i (by omega) ⟨t0+1,by omega⟩ (by dsimp;omega) (by dsimp;omega));exact (h2.2 (by dsimp;omega)).2 (h2.1.trans (by simpa using htg))
     intro t ht
     by_cases h1:t.val<=t0
     ·exact e8 t h1
     ·have g1:t=⟨t1,by omega⟩:=Fin.ext (by dsimp;omega)
      rw[g1];exact f7
  apply Subtype.ext;funext t
  have m5:a6 c1 q=4*k:=by dsimp[a6,q];rw[dif_neg (lt_irrefl _)]
  exact e6 q le_rfl t (by rw[m5];omega)
 have m6:=Fintype.card_le_of_injective a8 b4;rw[Fintype.card_coe] at m6
 have m7:Fintype.card a5<=(16*k+5)^(18*g+18*d+9):=by
  have h1:Fintype.card a5=(1+3*(4*k+1)^3)^L:=by
   dsimp[a5];simp only[Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin];ring_nf
  rw[h1]
  have m8:1+3*(4*k+1)^3<=(16*k+5)^3:=by
   have:(16*k+5)^3=(1+3*(4*k+1)^3)+(3904*k^3+3696*k^2+1164*k+121):=by
    ring
   omega
  calc (1+3*(4*k+1)^3)^L
      <=((16*k+5)^3)^L:=Nat.pow_le_pow_left m8 L
    _ =(16*k+5)^(3*L):=(pow_mul _ _ _).symm
    _ =(16*k+5)^(18*g+18*d+9):=by congr 1;dsimp[L];ring
 exact m6.trans m7
lemma yK {m n k:ℕ} (hm:1<=m) (hn:1<=n) (hk:1<=k)
  {v:ℝ} (hv:0< v) {c:Fin (4*k+1)->Fin (4*k+1)} (hc:yq k c) :
  (n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c<=(m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c*(min (m:ℝ) (n:ℝ))⁻¹^cG c:=by
 rcases yx hk hc with ⟨hVsum,hVJ,hVI,hVle,hEle⟩
 have a4:(0:ℝ)< m:=by exact_mod_cast hm
 have a5:(0:ℝ)< n:=by exact_mod_cast hn
 have a6:0< (m:ℝ)*(n:ℝ):=mul_pos a4 a5;have a7:0< min (m:ℝ) (n:ℝ):=lt_min a4 a5;have a8:0< v*sqrt ((m:ℝ)*(n:ℝ)):=mul_pos hv (sqrt_pos.mpr a6)
 let a2:=cE c+2 - 2*cVI c
 let b2:=cE c - 2*cVJ c
 have a9:a2+b2=2*cG c:=by unfold cG a2 b2;omega
 have b4:cE c+cD c=2*k:=by unfold cD;omega
 have b5:((n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c)^2<=((m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c*(min (m:ℝ) (n:ℝ))⁻¹^cG c)^2:=by
  have b6:(v*sqrt ((m:ℝ)*(n:ℝ)))^2=v^2*((m:ℝ)*(n:ℝ)):=by
   rw[mul_pow,sq_sqrt a6.le]
  have b7:((m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c*(min (m:ℝ) (n:ℝ))⁻¹^cG c)^2=(m:ℝ)^2*(n:ℝ)^2*(v^2*((m:ℝ)*(n:ℝ)))^cE c*(min (m:ℝ) (n:ℝ))⁻¹^(2*cG c):=by
   have b8:(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c=(v*sqrt ((m:ℝ)*(n:ℝ)))^cE c:=by
    rw[<-b4,pow_add,mul_assoc,<-mul_pow,mul_inv_cancel₀ a8.ne',one_pow,mul_one]
   rw[mul_assoc ((m:ℝ)*(n:ℝ)),b8];simp only[mul_pow]
   have b9:(v^cE c)^2=(v^2)^cE c:=by rw[<-pow_mul,mul_comm,pow_mul]
   have c4:(sqrt ((m:ℝ)*(n:ℝ))^cE c)^2=(m:ℝ)^cE c*(n:ℝ)^cE c:=by
    rw[<-pow_mul,mul_comm (cE c) 2,pow_mul,sq_sqrt a6.le,mul_pow]
   have c5:((min (m:ℝ) (n:ℝ))⁻¹^cG c)^2=(min (m:ℝ) (n:ℝ))⁻¹^(2*cG c):=by
    rw[<-pow_mul,mul_comm (cG c) 2]
   rw[b9,c4,c5]
  rw[b7]
  have c6:((n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c)^2=(m:ℝ)^(2*cVI c)*(n:ℝ)^(2*cVJ c+2)*(v^2)^cE c:=by
   simp only[mul_pow,<-pow_mul,pow_add,mul_comm _ 2];ring
  rw[c6]
  have c7:(m:ℝ)^(2*cVI c)*(m:ℝ)^a2=(m:ℝ)^2*(m:ℝ)^cE c:=by
   rw[<-pow_add,<-pow_add];congr 1;dsimp[a2];omega
  have c8:(n:ℝ)^(2*cVJ c+2)*(n:ℝ)^b2=(n:ℝ)^2*(n:ℝ)^cE c:=by
   rw[<-pow_add,<-pow_add];congr 1;dsimp[b2];omega
  have c9:(min (m:ℝ) (n:ℝ))^(2*cG c)<=(m:ℝ)^a2*(n:ℝ)^b2:=by
   rw[<-a9,pow_add]
   exact mul_le_mul (pow_le_pow_left₀ a7.le (min_le_left _ _) a2)
    (pow_le_pow_left₀ a7.le (min_le_right _ _) b2) (by positivity) (by positivity)
  have d0:((m:ℝ)^a2*(n:ℝ)^b2)⁻¹<=(min (m:ℝ) (n:ℝ))⁻¹^(2*cG c):=by
   rw[inv_pow];exact inv_anti₀ (pow_pos a7 _) c9
  have d1:(m:ℝ)^(2*cVI c)*(n:ℝ)^(2*cVJ c+2)*(v^2)^cE c=((m:ℝ)^2*(n:ℝ)^2*(v^2*((m:ℝ)*(n:ℝ)))^cE c)*((m:ℝ)^a2*(n:ℝ)^b2)⁻¹:=by
   rw[mul_pow,mul_pow];have d2:(m:ℝ)^a2≠0:=pow_ne_zero _ a4.ne';have d3:(n:ℝ)^b2≠0:=pow_ne_zero _ a5.ne';rw[eq_mul_inv_iff_mul_eq₀ (mul_ne_zero d2 d3)]
   calc (m:ℝ)^(2*cVI c)*(n:ℝ)^(2*cVJ c+2)*(v^2)^cE c*((m:ℝ)^a2*(n:ℝ)^b2)
       =((m:ℝ)^(2*cVI c)*(m:ℝ)^a2)*((n:ℝ)^(2*cVJ c+2)*(n:ℝ)^b2)*(v^2)^cE c:=by ring
     _ =((m:ℝ)^2*(m:ℝ)^cE c)*((n:ℝ)^2*(n:ℝ)^cE c)*(v^2)^cE c:=by rw[c7,c8]
     _ =(m:ℝ)^2*(n:ℝ)^2*((v^2)^cE c*((m:ℝ)^cE c*(n:ℝ)^cE c)):=by ring
  rw[d1];exact mul_le_mul_of_nonneg_left d0 (by positivity)
 have d4:0<=(n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c:=by positivity
 have d5:0<=(m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c*(min (m:ℝ) (n:ℝ))⁻¹^cG c:=by positivity
 rw[<-sqrt_sq d4,<-sqrt_sq d5];exact sqrt_le_sqrt b5
lemma yL {m n k:ℕ} (hm:1<=m) (hn:1<=n) (hk:1<=k)
  {p:ℝ} (hp0:0< p) (hp1:p< 1)
  (hL:4*((16*(k:ℝ)+5)^27)<=min (p*(1 - p)*sqrt ((m:ℝ)*(n:ℝ))) (min (m:ℝ) (n:ℝ))) :
  z4 p (fun a:Sample m n=>
    ∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ (z5 p a)^k) e1 e2)^2)<=
   2*(m:ℝ)*(n:ℝ)*(p*(1 - p)*sqrt ((m:ℝ)*(n:ℝ)))^(2*k):=by
 classical
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 have a4:(0:ℝ)< m:=by exact_mod_cast hm
 have a5:(0:ℝ)< n:=by exact_mod_cast hn
 let L:=min (v*sqrt ((m:ℝ)*(n:ℝ))) (min (m:ℝ) (n:ℝ))
 let B:ℝ:=16*(k:ℝ)+5
 have a6:1<=B:=by dsimp[B];linarith [Nat.cast_nonneg (α:=ℝ) k]
 have a7:0< L:=lt_of_lt_of_le (by positivity) hL;have a8:L<=v*sqrt ((m:ℝ)*(n:ℝ)):=min_le_left _ _;have a9:L<=min (m:ℝ) (n:ℝ):=min_le_right _ _
 let W:=univ.filter fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
  ya w.1 w.2/\∀ i j,zu (y9 w.1 w.2) i j≠1
 let C:=univ.filter fun c:Fin (4*k+1)->Fin (4*k+1)=>yq k c
 have b4:=yc (m:=m) (n:=n) (k:=k) hp0.le hp1.le hk
 have b5:(n:ℝ)*(∑ vi:Fin (2*k+1)->Fin m,∑ vj:Fin (2*k)->Fin n,if ya vi vj/\∀ i j,zu (y9 vi vj) i j≠1 then
     v^(univ.image (y9 vi vj)).card else 0)<=
   ∑ c∈C,(n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c:=by
  rw[<-Fintype.sum_prod_type (f:=fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
    if ya w.1 w.2/\∀ i j,zu (y9 w.1 w.2) i j≠1 then
     v^(univ.image (y9 w.1 w.2)).card else 0),
   <-sum_filter,mul_sum]
  change ∑ w∈W,(n:ℝ)*v^(univ.image (y9 w.1 w.2)).card<=_
  have b6:∀ w∈W,yk (yo w.1 w.2)∈C:=fun w hw=>by
   rcases (mem_filter.mp hw).2 with ⟨hok,hno1⟩;exact mem_filter.mpr ⟨mem_univ _,yv w.1 w.2 hok hno1⟩
  rw[<-sum_fiberwise_of_maps_to b6];refine sum_le_sum fun c _=>?_
  have b7:∀ w∈W.filter (fun w=>yk (yo w.1 w.2)=c),(n:ℝ)*v^(univ.image (y9 w.1 w.2)).card=(n:ℝ)*v^cE c:=by
   intro w hw;have b8:yk (yo w.1 w.2)=c:=(mem_filter.mp hw).2;congr 2;rw[<-b8];unfold cE yt
   refine card_bij (fun e _=>yp (yk (yo w.1 w.2))
     (Classical.choose (mem_image.mp ‹_›))) ?_ ?_ ?_
   ·intro e he;exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
   ·intro e1 he1 e2 he2 hce
    have h1:=(Classical.choose_spec (mem_image.mp he1)).2;have h2:=(Classical.choose_spec (mem_image.mp he2)).2;rw[<-h1,<-h2];exact (yu w.1 w.2 _ _).mp hce
   ·intro e' he'
    rcases mem_image.mp he' with ⟨t,_,rfl⟩;refine ⟨y9 w.1 w.2 t,mem_image.mpr ⟨t,mem_univ t,rfl⟩,?_⟩
    exact (yu w.1 w.2 _ _).mpr
     (Classical.choose_spec (mem_image.mp (mem_image.mpr ⟨t,mem_univ t,rfl⟩))).2
  rw[sum_congr rfl b7,sum_const,nsmul_eq_mul]
  have b9:W.filter (fun w=>yk (yo w.1 w.2)=c)⊆
    univ.filter (fun w:(Fin (2*k+1)->Fin m) × (Fin (2*k)->Fin n)=>
     yk (yo w.1 w.2)=c):=
   filter_subset_filter _ (Finset.subset_univ _)
  have c4:((W.filter (fun w=>yk (yo w.1 w.2)=c)).card:ℝ)<=(m:ℝ)^cVI c*(n:ℝ)^cVJ c:=by
   exact_mod_cast (card_le_card b9).trans (yw c)
  calc ((W.filter (fun w=>yk (yo w.1 w.2)=c)).card:ℝ)*((n:ℝ)*v^cE c)
      <=((m:ℝ)^cVI c*(n:ℝ)^cVJ c)*((n:ℝ)*v^cE c):=
        mul_le_mul_of_nonneg_right c4 (by positivity)
    _ =(n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c:=by ring
 let M0:ℝ:=(m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k)
 have c5:0<=M0:=by dsimp[M0];positivity
 have c6:(∑ c∈C,(n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c)<=M0*∑ c∈C,L⁻¹^(cG c+cD c):=by
  rw[mul_sum];refine sum_le_sum fun c hc=>?_;have c7:=yK hm hn hk hv (mem_filter.mp hc).2
  have c8:(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c<=L⁻¹^cD c:=
   pow_le_pow_left₀ (by positivity) (inv_anti₀ a7 a8) _
  have c9:(min (m:ℝ) (n:ℝ))⁻¹^cG c<=L⁻¹^cG c:=
   pow_le_pow_left₀ (by positivity) (inv_anti₀ a7 a9) _
  calc (n:ℝ)*(m:ℝ)^cVI c*(n:ℝ)^cVJ c*v^cE c
      <=M0*(v*sqrt ((m:ℝ)*(n:ℝ)))⁻¹^cD c*(min (m:ℝ) (n:ℝ))⁻¹^cG c:=c7
    _ <=M0*L⁻¹^cD c*L⁻¹^cG c:=by
        rw[mul_assoc M0,mul_assoc M0];exact mul_le_mul_of_nonneg_left (mul_le_mul c8 c9 (by positivity) (by positivity)) c5
    _ =M0*L⁻¹^(cG c+cD c):=by rw[pow_add];ring
 have d0:∑ c∈C,L⁻¹^(cG c+cD c)<=2:=by
  have b6:∀ c∈C,(cG c,cD c)∈range (2*k+1) ×ˢ range (2*k+1):=by
   intro c hc;have d1:=yx hk (mem_filter.mp hc).2;have d2:1<=cV c:=card_pos.mpr ⟨c 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩;refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩
   ·unfold cG;omega
   ·unfold cD;omega
  rw[<-sum_fiberwise_of_maps_to b6]
  have d3:(0,0)∈range (2*k+1) ×ˢ range (2*k+1):=
   mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  rw[<-add_sum_erase _ _ d3]
  have d4:(∑ c∈C.filter (fun c=>(cG c,cD c)=(0,0)),L⁻¹^(cG c+cD c))<=1:=by
   have b7:∀ c∈C.filter (fun c=>(cG c,cD c)=(0,0)),L⁻¹^(cG c+cD c)=1:=by
    intro c hc;have h:=(mem_filter.mp hc).2;rw[(Prod.mk.inj h).1,(Prod.mk.inj h).2,add_zero,pow_zero]
   rw[sum_congr rfl b7,sum_const,nsmul_eq_mul,mul_one]
   have d5:C.filter (fun c=>(cG c,cD c)=(0,0))=univ.filter (fun c=>yq k c/\cG c=0/\cD c=0):=by
    ext c;simp[C,Prod.mk.injEq]
   rw[d5];exact_mod_cast yG hk
  have d6:(∑ gd∈(range (2*k+1) ×ˢ range (2*k+1)).erase (0,0),∑ c∈C.filter (fun c=>(cG c,cD c)=gd),L⁻¹^(cG c+cD c))<=1:=by
   let q:ℝ:=B^18/L
   have d7:q<=1/4:=by
    dsimp[q];rw[div_le_iff₀ a7];have d8:(1:ℝ)<=B^9:=one_le_pow₀ a6;have h1:B^18*1<=B^18*B^9:=mul_le_mul_of_nonneg_left d8 (by positivity)
    have h2:B^18*B^9=B^27:=by rw[<-pow_add]
    linarith
   have d9:0<=q:=by dsimp[q];positivity
   have e3:∀ gd∈(range (2*k+1) ×ˢ range (2*k+1)).erase (0,0),(∑ c∈C.filter (fun c=>(cG c,cD c)=gd),L⁻¹^(cG c+cD c))<=B^9*q^(gd.1+gd.2):=by
    intro gd hgd
    have b7:∀ c∈C.filter (fun c=>(cG c,cD c)=gd),L⁻¹^(cG c+cD c)=L⁻¹^(gd.1+gd.2):=by
     intro c hc;have h:=(mem_filter.mp hc).2;rw[(Prod.mk.inj h).1,(Prod.mk.inj h).2]
    rw[sum_congr rfl b7,sum_const,nsmul_eq_mul]
    have d5:C.filter (fun c=>(cG c,cD c)=gd)=univ.filter (fun c=>yq k c/\cG c=gd.1/\cD c=gd.2):=by
     ext c;simp[C,Prod.ext_iff]
    rw[d5]
    have e4:((univ.filter (fun c=>yq k c/\cG c=gd.1/\cD c=gd.2)).card:ℝ)<=B^(18*gd.1+18*gd.2+9):=by
     have e5:=yJ (k:=k) (g:=gd.1) (d:=gd.2) hk;dsimp[B];exact_mod_cast e5
    calc ((univ.filter (fun c=>yq k c/\cG c=gd.1/\cD c=gd.2)).card:ℝ)*
          L⁻¹^(gd.1+gd.2)
        <=B^(18*gd.1+18*gd.2+9)*L⁻¹^(gd.1+gd.2):=
          mul_le_mul_of_nonneg_right e4 (by positivity)
      _ =B^9*q^(gd.1+gd.2):=by
          dsimp[q];rw[div_eq_mul_inv,mul_pow,<-pow_mul,<-mul_assoc,<-pow_add];congr 1;congr 1;ring
   have e6:∀ gd∈(range (2*k+1) ×ˢ range (2*k+1)).erase (0,0),gd.1+gd.2∈Finset.Icc 1 (4*k):=by
    intro gd hgd;have e7:=ne_of_mem_erase hgd;have hm:=mem_product.mp (mem_of_mem_erase hgd);have h1:=mem_range.mp hm.1;have h2:=mem_range.mp hm.2;refine mem_Icc.mpr ⟨?_,by omega⟩
    by_contra h0;exact e7 (Prod.ext (by omega) (by omega))
   calc (∑ gd∈(range (2*k+1) ×ˢ range (2*k+1)).erase (0,0),
         ∑ c∈C.filter (fun c=>(cG c,cD c)=gd),L⁻¹^(cG c+cD c))
       <=∑ gd∈(range (2*k+1) ×ˢ range (2*k+1)).erase (0,0),B^9*q^(gd.1+gd.2):=sum_le_sum e3
     _ =∑ r∈Finset.Icc 1 (4*k),
           ∑ gd∈((range (2*k+1) ×ˢ range (2*k+1)).erase (0,0)).filter
             (fun gd=>gd.1+gd.2=r),B^9*q^(gd.1+gd.2):=
           (sum_fiberwise_of_maps_to e6 _).symm
     _ <=∑ r∈Finset.Icc 1 (4*k),((r+1:ℕ):ℝ)*(B^9*q^r):=by
         refine sum_le_sum fun r _=>?_
         have b7:∀ gd∈((range (2*k+1) ×ˢ range (2*k+1)).erase (0,0)).filter
             (fun gd=>gd.1+gd.2=r),B^9*q^(gd.1+gd.2)=B^9*q^r:=fun gd hgd=>by
           rw[(mem_filter.mp hgd).2]
         rw[sum_congr rfl b7,sum_const,nsmul_eq_mul];refine mul_le_mul_of_nonneg_right ?_ (by positivity)
         have c4:(((range (2*k+1) ×ˢ range (2*k+1)).erase (0,0)).filter
             (fun gd=>gd.1+gd.2=r)).card<=r+1:=by
           have e8:(((range (2*k+1) ×ˢ range (2*k+1)).erase (0,0)).filter
               (fun gd=>gd.1+gd.2=r))⊆(range (r+1)).image (fun g=>(g,r - g)):=by
             intro gd hgd;have e9:=(mem_filter.mp hgd).2;exact mem_image.mpr ⟨gd.1,mem_range.mpr (by omega),Prod.ext rfl (by omega)⟩
           exact (card_le_card e8).trans (card_image_le.trans (by simp))
         exact_mod_cast c4
     _ <=∑ r∈Finset.Icc 1 (4*k),B^9*(2*q)*(1/2:ℝ)^(r - 1):=by
         refine sum_le_sum fun r hr=>?_;have f3:1<=r:=(mem_Icc.mp hr).1
         have f4:((r+1:ℕ):ℝ)*(1/2:ℝ)^r<=1:=by
           clear*-
           induction r with
           | zero=>norm_num
           | succ r ih=>
             push_cast [pow_succ] at ih ⊢
             have h1:((r:ℝ)+1+1)*((1/2:ℝ)^r*(1/2))<=((r:ℝ)+1)*(1/2:ℝ)^r:=by
               have f5:0<=(1/2:ℝ)^r:=by positivity
               have h2:((r:ℝ)+1+1)*(1/2)<=(r:ℝ)+1:=by linarith
               have:=mul_le_mul_of_nonneg_left h2 f5
               linarith
             exact h1.trans ih
         have f6:q^r=(1/2:ℝ)^r*(2*q)^r:=by
           rw[<-mul_pow];congr 1;ring
         have f7:(2*q)^r<=(2*q)*(1/2:ℝ)^(r - 1):=by
           have f8:(2*q)^r=(2*q)*(2*q)^(r - 1):=by
             rw[<-pow_succ',Nat.sub_add_cancel f3]
           rw[f8];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
         calc ((r+1:ℕ):ℝ)*(B^9*q^r)
             =B^9*(((r+1:ℕ):ℝ)*(1/2:ℝ)^r)*(2*q)^r:=by rw[f6];ring
           _ <=B^9*1*((2*q)*(1/2:ℝ)^(r - 1)):=
               mul_le_mul (mul_le_mul_of_nonneg_left f4 (by positivity)) f7 (by positivity) (by positivity)
           _ =B^9*(2*q)*(1/2:ℝ)^(r - 1):=by ring
     _ =B^9*(2*q)*∑ r∈Finset.Icc 1 (4*k),(1/2:ℝ)^(r - 1):=by rw[<-mul_sum]
     _ <=B^9*(2*q)*2:=by
         have f9:∑ r∈Finset.Icc 1 (4*k),(1/2:ℝ)^(r - 1)<=2:=by
           have g0:∑ r∈Finset.Icc 1 (4*k),(1/2:ℝ)^(r - 1)=∑ j∈range (4*k),(1/2:ℝ)^j:=by
             refine sum_bij (fun r _=>r - 1)
               (fun r hr=>mem_range.mpr (by have:=mem_Icc.mp hr;omega))
               (fun r1 f3 r2 hr2 h=>by have:=mem_Icc.mp f3;have:=mem_Icc.mp hr2;omega)
               (fun j hj=>⟨j+1,mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hj;omega⟩,by omega⟩)
               (fun _ _=>rfl)
           rw[g0,geom_sum_eq (by norm_num:(1/2:ℝ)≠1)]
           have f5:0<=(1/2:ℝ)^(4*k):=by positivity
           have g1:((1/2:ℝ)^(4*k) - 1)/(1/2 - 1)=2*(1 - (1/2:ℝ)^(4*k)):=by ring
           linarith
         exact mul_le_mul_of_nonneg_left f9 (by positivity)
     _ <=1:=by
         have h1:B^9*(2*q)*2=4*B^27/L:=by
           dsimp[q];rw[show B^27=B^9*B^18 by rw[<-pow_add]];ring
         rw[h1,div_le_one a7];exact hL
  linarith
 calc z4 p (fun a:Sample m n=>
       ∑ e1:Fin m × Fin n,∑ e2:Fin m × Fin n,((qQ (z5 p a)^k) e1 e2)^2)
     <=M0*∑ c∈C,L⁻¹^(cG c+cD c):=b4.trans (b5.trans c6)
   _ <=M0*2:=mul_le_mul_of_nonneg_left d0 c5
   _ =2*(m:ℝ)*(n:ℝ)*(v*sqrt ((m:ℝ)*(n:ℝ)))^(2*k):=by dsimp[M0];ring
lemma yM {x:ℝ} (hx:1<=x) {d:ℕ} (hd:1<=d) :
  (log x)^d<=(2*(d:ℝ))^d*sqrt x:=by
 have a4:(0:ℝ)< d:=Nat.cast_pos.mpr (by omega)
 have a5:(0:ℝ)< 2*(d:ℝ):=by positivity
 let u:=log x / (2*(d:ℝ))
 have a6:0<=u:=div_nonneg (log_nonneg hx) a5.le
 have a7:u<=exp u:=by linarith [add_one_le_exp u]
 have a8:u^d<=(exp u)^d:=pow_le_pow_left₀ a6 a7 d
 have a9:(exp u)^d=sqrt x:=by
  rw[<-exp_nat_mul]
  have b4:(exp ((d:ℝ)*u))^2=x:=by
   rw[<-exp_nat_mul]
   push_cast
   have b5:(2:ℝ)*((d:ℝ)*u)=log x:=by dsimp[u];field_simp[a4.ne']
   rw[b5,exp_log (by linarith)]
  rw[<-b4,sqrt_sq (exp_nonneg _)]
 rw[a9] at a8
 have hl:log x=(2*(d:ℝ))*u:=by dsimp[u];field_simp[a5.ne']
 rw[hl,mul_pow];exact mul_le_mul_of_nonneg_left a8 (by positivity)
lemma yN {p γ δ:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ)
  (hδ:0< δ) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  ∃ k:ℕ->ℕ,Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    ((1+δ)*(p*(1 - p)*sqrt ((m t:ℝ)*(n t:ℝ))))^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1);have a4:0< log (1+δ):=log_pos (by linarith)
 let C0:ℝ:=2/log (1+δ)
 have a5:0< C0:=by positivity
 let k:ℕ->ℕ:=fun t=>max 1 (Nat.floor (C0*log (n t:ℝ)))
 refine ⟨k,?_⟩
 let c1:ℝ:=min (v*sqrt (γ/2)) (min (γ/2) 1)
 have a6:0< c1:=lt_min (by positivity) (lt_min (by positivity) one_pos)
 let C1:ℝ:=4*(16*C0+21)^27*(54:ℝ)^27
 have a7:0<=C1:=by positivity
 have a8:Tendsto (fun t=>(n t:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp hn_top
 have a9:∀ᶠ t in atTop,exp 1<=(n t:ℝ):=a8.eventually_ge_atTop (exp 1)
 have b4:∀ᶠ t in atTop,γ/2<=(m t:ℝ)/(n t:ℝ):=
  hmn.eventually (le_mem_nhds (by linarith))
 have b5:∀ᶠ t in atTop,(m t:ℝ)/(n t:ℝ)<=2*γ:=
  hmn.eventually (ge_mem_nhds (by linarith))
 have b6:∀ᶠ t in atTop,(C1/c1)^2<=(n t:ℝ):=a8.eventually_ge_atTop _
 have b7:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>
    ((1+δ)*(v*sqrt ((m t:ℝ)*(n t:ℝ))))^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)<=
   4*γ*(1+δ)^2/(n t:ℝ)^2:=by
  filter_upwards [a9,b4,b5,b6] with t hnt hlo hhi hbig
  have b8:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have b9:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);have c4:(1:ℝ)<=(n t:ℝ):=le_trans (one_le_exp zero_le_one) hnt
  have c5:1<=log (n t:ℝ):=by
   rw[<-log_exp 1];exact log_le_log (exp_pos 1) hnt
  have c6:γ/2*(n t:ℝ)<=(m t:ℝ):=(le_div_iff₀ b8).mp hlo;have c7:(m t:ℝ)<=2*γ*(n t:ℝ):=(div_le_iff₀ b8).mp hhi
  have c8:(k t:ℝ)<=C0*log (n t:ℝ)+1:=by
   dsimp[k];rw[Nat.cast_max];push_cast
   have c9:(Nat.floor (C0*log (n t:ℝ)):ℝ)<=C0*log (n t:ℝ):=
    Nat.floor_le (by positivity)
   exact max_le (by linarith [mul_nonneg a5.le (show 0<=log (n t:ℝ) by linarith)]) (by linarith)
  have d0:16*(k t:ℝ)+5<=(16*C0+21)*log (n t:ℝ):=by
   have:(21:ℝ)<=21*log (n t:ℝ):=by linarith
   linarith
  have d1:4*(16*(k t:ℝ)+5)^27<=C1*sqrt (n t:ℝ):=by
   have h1:(16*(k t:ℝ)+5)^27<=((16*C0+21)*log (n t:ℝ))^27:=
    pow_le_pow_left₀ (by positivity) d0 27
   have h2:=yM c4 (d:=27) (by omega)
   have h3:(2*((27:ℕ):ℝ))=54:=by norm_num
   rw[h3] at h2;rw[mul_pow] at h1
   calc 4*(16*(k t:ℝ)+5)^27
       <=4*((16*C0+21)^27*(log (n t:ℝ))^27):=
         mul_le_mul_of_nonneg_left h1 (by positivity)
     _ <=4*((16*C0+21)^27*((54:ℝ)^27*sqrt (n t:ℝ))):=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
     _ =C1*sqrt (n t:ℝ):=by dsimp[C1];ring
  have d2:C1*sqrt (n t:ℝ)<=c1*(n t:ℝ):=by
   have d3:C1/c1<=sqrt (n t:ℝ):=by
    rw[<-sqrt_sq (div_nonneg a7 a6.le)];exact sqrt_le_sqrt hbig
   have h1:=mul_le_mul_of_nonneg_right ((div_le_iff₀ a6).mp d3) (sqrt_nonneg (n t:ℝ))
   have h2:c1*sqrt (n t:ℝ)*sqrt (n t:ℝ)=c1*(n t:ℝ):=by
    rw[mul_assoc,mul_self_sqrt b8.le]
   linarith
  have d4:c1*(n t:ℝ)<=min (v*sqrt ((m t:ℝ)*(n t:ℝ))) (min (m t:ℝ) (n t:ℝ)):=by
   refine le_min ?_ (le_min ?_ ?_)
   ·calc c1*(n t:ℝ)<=(v*sqrt (γ/2))*(n t:ℝ):=
          mul_le_mul_of_nonneg_right (min_le_left _ _) b8.le
      _ =v*sqrt (γ/2*(n t:ℝ)^2):=by
          rw[sqrt_mul (by positivity),sqrt_sq b8.le];ring
      _ <=v*sqrt ((m t:ℝ)*(n t:ℝ)):=by
          refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hv.le;rw[sq,<-mul_assoc];exact mul_le_mul_of_nonneg_right c6 b8.le
   ·exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) b8.le).trans c6
   ·calc c1*(n t:ℝ)<=1*(n t:ℝ):=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) b8.le
      _ =(n t:ℝ):=one_mul _
  have hL:4*(16*(k t:ℝ)+5)^27<=min (v*sqrt ((m t:ℝ)*(n t:ℝ))) (min (m t:ℝ) (n t:ℝ)):=
   d1.trans (d2.trans d4)
  have d5:1<=m t:=by have:=hm t;omega
  have d6:1<=k t:=le_max_left _ _;have d7:=yL d5 (hn t) d6 hp0 hp1 hL
  let S0:=v*sqrt ((m t:ℝ)*(n t:ℝ))
  have d8:0< S0:=by dsimp[S0];positivity
  have d9:0< ((1+δ)*S0)^(2*k t):=by positivity
  have e3:=zm (c:=((1+δ)*S0)^(2*k t))
   (f:=fun a:Sample (m t) (n t)=>
    ∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)
   hp0.le hp1.le (fun a=>
    sum_nonneg fun e1 _=>sum_nonneg fun e2 _=>sq_nonneg _)
  have e4:eventProb p (fun a:Sample (m t) (n t)=>
     ((1+δ)*S0)^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)<=
    2*(m t:ℝ)*(n t:ℝ)/(1+δ)^(2*k t):=by
   rw[le_div_iff₀ (by positivity)];have e5:=e3.trans d7
   have e6:0< S0^(2*k t):=by positivity
   have e7:((1+δ)*S0)^(2*k t)*eventProb p (fun a:Sample (m t) (n t)=>
      ((1+δ)*S0)^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)=
     (eventProb p (fun a:Sample (m t) (n t)=>
      ((1+δ)*S0)^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2)*(1+δ)^(2*k t))*S0^(2*k t):=by
    rw[mul_pow];ring
   rw[e7] at e5;exact le_of_mul_le_mul_right e5 e6
  have e8:(n t:ℝ)^4<=(1+δ)^(2*k t)*(1+δ)^2:=by
   have e9:C0*log (n t:ℝ)<=(k t:ℝ)+1:=by
    have c9:C0*log (n t:ℝ)< (Nat.floor (C0*log (n t:ℝ)):ℝ)+1:=
     Nat.lt_floor_add_one _
    have f3:(Nat.floor (C0*log (n t:ℝ)):ℝ)<=(k t:ℝ):=by
     exact_mod_cast le_max_right 1 (Nat.floor (C0*log (n t:ℝ)))
    linarith
   have f4:4*log (n t:ℝ)<=((2*k t+2:ℕ):ℝ)*log (1+δ):=by
    have h1:2*C0*log (n t:ℝ)<=((2*k t+2:ℕ):ℝ):=by push_cast;linarith
    have h2:=mul_le_mul_of_nonneg_right h1 a4.le
    have h3:2*C0*log (n t:ℝ)*log (1+δ)=4*log (n t:ℝ):=by
     dsimp[C0];field_simp[a4.ne'];ring
    linarith
   calc (n t:ℝ)^4=exp ((4:ℕ)*log (n t:ℝ)):=by
         rw[exp_nat_mul,exp_log b8]
     _ =exp (4*log (n t:ℝ)):=by push_cast;rfl
     _ <=exp (((2*k t+2:ℕ):ℝ)*log (1+δ)):=exp_le_exp.mpr f4
     _ =(1+δ)^(2*k t+2):=by rw[exp_nat_mul,exp_log (by linarith)]
     _ =(1+δ)^(2*k t)*(1+δ)^2:=by rw[pow_add]
  have f5:2*(m t:ℝ)*(n t:ℝ)/(1+δ)^(2*k t)<=4*γ*(1+δ)^2/(n t:ℝ)^2:=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   have h1:2*(m t:ℝ)*(n t:ℝ)*(n t:ℝ)^2<=4*γ*(n t:ℝ)^4:=by
    have:=mul_le_mul_of_nonneg_right c7 (show 0<=2*(n t:ℝ)^3 by positivity)
    linarith [show 2*(m t:ℝ)*(n t:ℝ)*(n t:ℝ)^2=(m t:ℝ)*(2*(n t:ℝ)^3) by ring,show 2*γ*(n t:ℝ)*(2*(n t:ℝ)^3)=4*γ*(n t:ℝ)^4 by ring]
   have h2:=mul_le_mul_of_nonneg_left e8 (show 0<=4*γ by positivity);linarith
  exact e4.trans f5
 have f6:Tendsto (fun t=>4*γ*(1+δ)^2/(n t:ℝ)^2) atTop (nhds 0):=by
  have f7:Tendsto (fun t=>(n t:ℝ)^2) atTop atTop:=by
   simpa only[sq] using a8.atTop_mul_atTop₀ a8
  simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp f7).const_mul (4*γ*(1+δ)^2)
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) b7 f6
lemma yO {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ) (hε:0< ε)
  (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    p*(1 - p)*(1+sqrt γ)^2+ε <
     eig (zh0 (z5 p a))
      ⟨0,by have:=hm t;omega⟩/(n t:ℝ))) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let F:ℝ->ℝ:=fun d=>
  ((1+d)*v*sqrt γ+(v+d))*(1+(v+d)*sqrt γ/((1+d)*v))
 have a4:F 0=v*(1+sqrt γ)^2:=by
  dsimp[F];field_simp[hv.ne'];ring
 have a5:ContinuousAt F 0:=by
  dsimp[F]
  have h1:ContinuousAt (fun d:ℝ=>(1+d)*v*sqrt γ+(v+d)) 0:=by fun_prop
  have h2:ContinuousAt (fun d:ℝ=>1+(v+d)*sqrt γ/((1+d)*v)) 0:=
   continuousAt_const.add (((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const) (by simp[hv.ne']))
  exact h1.mul h2
 have a6:∀ᶠ d in nhds (0:ℝ),F d< v*(1+sqrt γ)^2+ε/2:=
  a5.eventually (gt_mem_nhds (by rw[a4];linarith))
 rcases Metric.eventually_nhds_iff.mp a6 with ⟨r,hr,hr_spec⟩
 let δ:ℝ:=r / 2
 have hδ:0< δ:=by positivity
 have hFδ:F δ< v*(1+sqrt γ)^2+ε/2:=
  hr_spec (by rw[Real.dist_eq,sub_zero,abs_of_pos hδ];dsimp[δ];linarith)
 rcases yN hp0 hp1 hγ hδ m n hm hn hn_top hmn with ⟨k,hk_tend⟩
 let z0:ℕ->ℝ:=fun t=>(1+δ)*(v*sqrt ((m t:ℝ)*(n t:ℝ)))
 have a7:Tendsto (fun t=>(n t:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp hn_top
 have a8:Tendsto (fun t=>sqrt ((m t:ℝ)/(n t:ℝ))) atTop (nhds (sqrt γ)):=
  (continuous_sqrt.tendsto γ).comp hmn
 have a9:Tendsto (fun t=>z0 t / (n t:ℝ)) atTop (nhds ((1+δ)*v*sqrt γ)):=by
  have b4:∀ t,z0 t / (n t:ℝ)=(1+δ)*v*sqrt ((m t:ℝ)/(n t:ℝ)):=fun t=>by
   have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);dsimp[z0];rw[sqrt_div (Nat.cast_nonneg _),sqrt_mul (Nat.cast_nonneg _)];have b6:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne';field_simp[b5.ne',b6];rw[sq_sqrt b5.le]
  simp_rw[b4];exact a8.const_mul ((1+δ)*v)
 have b7:Tendsto (fun t=>(m t:ℝ)/z0 t) atTop (nhds (sqrt γ/((1+δ)*v))):=by
  have b4:∀ t,(m t:ℝ)/z0 t=sqrt ((m t:ℝ)/(n t:ℝ))/((1+δ)*v):=fun t=>by
   have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have b8:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);dsimp[z0];rw[sqrt_div b8.le,sqrt_mul b8.le];have b9:sqrt (m t:ℝ)≠0:=(sqrt_pos.mpr b8).ne';have c4:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne'
   have c5:(1+δ)*v≠0:=by positivity
   field_simp[b9,c4,c5];rw[sq_sqrt b8.le]
  simp_rw[b4];exact a8.div_const ((1+δ)*v)
 have c6:Tendsto z0 atTop atTop:=by
  have c7:=a9.pos_mul_atTop (show 0< (1+δ)*v*sqrt γ by positivity) a7;refine c7.congr fun t=>?_;have c8:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne';exact div_mul_cancel₀ _ c8
 have c9:Tendsto (fun t=>1/z0 t) atTop (nhds 0):=
  (tendsto_inv_atTop_zero.comp c6).congr fun t=>(one_div (z0 t)).symm
 have d0:Tendsto (fun t=>(m t:ℝ)/z0 t^2) atTop (nhds 0):=by
  have b4:∀ t,(m t:ℝ)/z0 t^2=(1/((1+δ)^2*v^2))*(n t:ℝ)⁻¹:=fun t=>by
   have b8:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);dsimp[z0];rw[mul_pow,mul_pow,sq_sqrt (by positivity)]
   have b6:(1+δ)^2*v^2≠0:=by positivity
   field_simp[b8.ne',b5.ne',b6]
  simp_rw[b4]
  simpa only[mul_zero,Function.comp_def] using
   (tendsto_inv_atTop_zero.comp a7).const_mul (1/((1+δ)^2*v^2))
 have d1:Tendsto (fun t=>2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))
   atTop (nhds 0):=by
  have b4:∀ t,2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ))=(2/((1+δ)*v))*(sqrt (n t:ℝ))⁻¹:=fun t=>by
   have b8:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);dsimp[z0];have d2:sqrt ((m t:ℝ)*(n t:ℝ))≠0:=(sqrt_pos.mpr (by positivity)).ne';have d3:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne'
   have d4:(1+δ)*v≠0:=by positivity
   field_simp[d2,d3,d4]
  simp_rw[b4]
  have d5:Tendsto (fun t=>sqrt (n t:ℝ)) atTop atTop:=
   tendsto_sqrt_atTop.comp a7
  simpa using (tendsto_inv_atTop_zero.comp d5).const_mul (2/((1+δ)*v))
 let d6:ℕ->ℝ:=fun t=>
  (z0 t / (n t:ℝ)+(v+δ)+2*(1/z0 t))*(1+(v+δ)*((m t:ℝ)/z0 t)+2*((m t:ℝ)/z0 t^2))
 let d7:ℕ->ℝ:=fun t=>
  (sqrt (v*(1+sqrt γ)^2+ε) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))^2
 have d8:Tendsto d6 atTop (nhds (F δ)):=by
  have h1:=((a9.add (tendsto_const_nhds (x:=v+δ))).add (c9.const_mul 2));have h2:=(((tendsto_const_nhds (x:=(1:ℝ))).add (b7.const_mul (v+δ))).add (d0.const_mul 2));simpa[d6,F,mul_div_assoc] using h1.mul h2
 have d9:Tendsto d7 atTop (nhds (v*(1+sqrt γ)^2+ε)):=by
  have h1:=((tendsto_const_nhds (x:=sqrt (v*(1+sqrt γ)^2+ε))).sub d1).pow 2;simpa[d7,sq_sqrt (show 0<=v*(1+sqrt γ)^2+ε by positivity)] using h1
 have e3:∀ᶠ t in atTop,2<=z0 t:=c6.eventually_ge_atTop 2
 have e4:∀ᶠ t in atTop,2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ))<=sqrt (v*(1+sqrt γ)^2+ε):=
  d1.eventually (ge_mem_nhds (sqrt_pos.mpr (by positivity)))
 have e5:∀ᶠ t in atTop,d6 t< d7 t:=
  (d8.eventually (gt_mem_nhds hFδ)).and
   (d9.eventually (lt_mem_nhds (by linarith:v*(1+sqrt γ)^2+ε/2< v*(1+sqrt γ)^2+ε)))
  |>.mono fun _ ⟨h1,h2⟩=>h1.trans h2
 let e6:=fun t (a:Sample (m t) (n t))=>
  ∃ i:Fin (m t),δ*(n t:ℝ)< |∑ j:Fin (n t),(z5 p a i j^2 - v)|
 let e7:=fun t (a:Sample (m t) (n t))=>
  ∃ j:Fin (n t),δ*(m t:ℝ)< |∑ i:Fin (m t),(z5 p a i j^2 - v)|
 let e8:=fun t (a:Sample (m t) (n t))=>
  z0 t^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2
 have e9:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>
    v*(1+sqrt γ)^2+ε <
     eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ))<=
   3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)+3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)+eventProb p (e8 t):=by
  filter_upwards [e3,e4,e5] with t hz0 hrt hlt
  have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have b8:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega)
  have f3:eventProb p (fun a:Sample (m t) (n t)=>
     v*(1+sqrt γ)^2+ε <
      eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ))<=
    eventProb p (fun a=>e6 t a\/e7 t a\/e8 t a):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_cases hr_bad:e6 t a
   ·exact Or.inl hr_bad
   ·by_cases hc_bad:e7 t a
    ·exact Or.inr (Or.inl hc_bad)
    ·right;right
     have f4:∀ i:Fin (m t),∑ j:Fin (n t),z5 p a i j^2<=(v+δ)*(n t:ℝ):=fun i=>by
      have f5:|∑ j:Fin (n t),(z5 p a i j^2 - v)| <=δ*(n t:ℝ):=
       not_lt.mp fun h=>hr_bad ⟨i,h⟩
      have f6:∑ j:Fin (n t),(z5 p a i j^2 - v)=(∑ j:Fin (n t),z5 p a i j^2) - v*(n t:ℝ):=by
       rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      rw[f6] at f5;linarith [(abs_le.mp f5).2]
     have f7:∀ j:Fin (n t),∑ i:Fin (m t),z5 p a i j^2<=(v+δ)*(m t:ℝ):=fun j=>by
      have f5:|∑ i:Fin (m t),(z5 p a i j^2 - v)| <=δ*(m t:ℝ):=
       not_lt.mp fun h=>hc_bad ⟨j,h⟩
      have f6:∑ i:Fin (m t),(z5 p a i j^2 - v)=(∑ i:Fin (m t),z5 p a i j^2) - v*(m t:ℝ):=by
       rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      rw[f6] at f5;linarith [(abs_le.mp f5).2]
     have hX:∀ i j,z5 p a i j^2<=1:=fun i j=>by
      unfold z5;split_ifs <;> nlinarith
     have f8:(v*(1+sqrt γ)^2+ε)*(n t:ℝ) <
       eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩:=
      (lt_div_iff₀ b5).mp hbad
     have f9:sqrt (v*(1+sqrt γ)^2+ε)*sqrt (n t:ℝ)<=sqrt (eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩):=by
      rw[<-sqrt_mul (by positivity)];exact sqrt_le_sqrt f8.le
     have g0:2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t<=sqrt (eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩):=by
      have h1:=mul_le_mul_of_nonneg_right hrt (sqrt_nonneg (n t:ℝ))
      have h2:2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ))*sqrt (n t:ℝ)=2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t:=by
       have b6:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne';field_simp[b6]
      linarith
     have g1:(z0 t+(v+δ)*(n t:ℝ)+2*(n t:ℝ)/z0 t)*(1+(v+δ)*(m t:ℝ)/z0 t+2*(m t:ℝ)/z0 t^2) <
       (sqrt (eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2:=by
      have g2:(z0 t+(v+δ)*(n t:ℝ)+2*(n t:ℝ)/z0 t)*(1+(v+δ)*(m t:ℝ)/z0 t+2*(m t:ℝ)/z0 t^2)=d6 t*(n t:ℝ):=by
       dsimp[d6];field_simp[b5.ne',(show z0 t≠0 by linarith)]
      have g3:d7 t*(n t:ℝ)=(sqrt (v*(1+sqrt γ)^2+ε)*sqrt (n t:ℝ) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2:=by
       have b6:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne'
       calc d7 t*(n t:ℝ)
           =(sqrt (v*(1+sqrt γ)^2+ε) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))^2*(sqrt (n t:ℝ))^2:=by dsimp[d7];rw[sq_sqrt b5.le]
         _ =((sqrt (v*(1+sqrt γ)^2+ε) -
               2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))*
               sqrt (n t:ℝ))^2:=by rw[<-mul_pow]
         _ =_:=by congr 1;field_simp[b6]
      have h1:d6 t*(n t:ℝ)< d7 t*(n t:ℝ):=mul_lt_mul_of_pos_right hlt b5
      have h2:(sqrt (v*(1+sqrt γ)^2+ε)*sqrt (n t:ℝ) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2<=(sqrt (eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2:=by
       have g4:0<=sqrt (v*(1+sqrt γ)^2+ε)*sqrt (n t:ℝ) - 2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t:=by
        have c7:=mul_le_mul_of_nonneg_right hrt (sqrt_nonneg (n t:ℝ));have b6:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr b5).ne'
        have g5:2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ))*sqrt (n t:ℝ)=2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t:=by field_simp[b6]
        linarith
       exact pow_le_pow_left₀ g4 (by linarith) 2
      linarith
     exact y4 (by have:=hm t;omega) (hn t) (z5 p a) hv hδ.le hz0 hX f4 f7 g0 g1 (k t)
  have g6:=zk hp0.le hp1.le (e6 t) (fun a=>e7 t a\/e8 t a);have g7:=zk hp0.le hp1.le (e7 t) (e8 t);have g8:=zD (m:=m t) (n:=n t) hp0.le hp1.le hδ (hn t);have g9:=zE (m:=m t) (n:=n t) hp0.le hp1.le hδ (by have:=hm t;omega);linarith
 have h8:Tendsto (fun t=>3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)) atTop (nhds 0):=by
  have b4:∀ t,3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)=(3/δ^4)*((m t:ℝ)/(n t:ℝ))*(n t:ℝ)⁻¹:=fun t=>by
   have c8:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne'
   have h9:δ^4≠0:=by positivity
   field_simp[c8,h9]
  simp_rw[b4];simpa using ((hmn.const_mul (3/δ^4)).mul (tendsto_inv_atTop_zero.comp a7))
 have j3:Tendsto (fun t=>3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)) atTop (nhds 0):=by
  have b4:∀ t,3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)=(3/δ^4)*(((m t:ℝ)/(n t:ℝ))^2)⁻¹*(n t:ℝ)⁻¹:=fun t=>by
   have c8:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne';have j4:(m t:ℝ)≠0:=(Nat.cast_pos.mpr (by have:=hm t;omega)).ne'
   have h9:δ^4≠0:=by positivity
   field_simp[c8,j4,h9]
  simp_rw[b4]
  have j5:Tendsto (fun t=>(((m t:ℝ)/(n t:ℝ))^2)⁻¹) atTop (nhds (γ^2)⁻¹):=
   (hmn.pow 2).inv₀ (by positivity)
  simpa using ((j5.const_mul (3/δ^4)).mul (tendsto_inv_atTop_zero.comp a7))
 have j6:Tendsto (fun t=>3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)+3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)+eventProb p (e8 t)) atTop (nhds 0):=by
  have j7:Tendsto (fun t=>eventProb p (e8 t)) atTop (nhds 0):=hk_tend;simpa only[add_zero] using (h8.add j3).add j7
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) e9 j6
lemma yP {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ0:0< γ) (hγ1:γ< 1)
  (hε:0< ε) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ) <
    p*(1 - p)*(1 - sqrt γ)^2 - ε)) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 by_cases hneg:v*(1 - sqrt γ)^2 - ε<=0
 ·have a4:∀ t,eventProb p (fun a:Sample (m t) (n t)=>
    eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< v*(1 - sqrt γ)^2 - ε)=0:=fun t=>by
   have a5:(fun a:Sample (m t) (n t)=>
     eig (zh0 (z5 p a))
      ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< v*(1 - sqrt γ)^2 - ε)=fun _=>False:=by
    funext a;apply propext;constructor
    ·intro hlt
     have a6:0<=eig (zh0 (z5 p a))
       ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ):=
      div_nonneg (zT _ _) (Nat.cast_nonneg _)
     linarith
    ·exact False.elim
   rw[a5,z8 (P:=fun _=>False)];simp
  change Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< v*(1 - sqrt γ)^2 - ε)) atTop (nhds 0)
  simp_rw[a4];exact tendsto_const_nhds
 push Not at hneg
 have a7:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le hγ1
 let G:ℝ->ℝ:=fun d=>
  ((v - d) - (1+d)*v*sqrt γ)*(1 - (v+d)*sqrt γ/((1+d)*v))
 let H:ℝ->ℝ:=fun d=>(v+d)*sqrt γ/((1+d)*v)
 have a8:G 0=v*(1 - sqrt γ)^2:=by dsimp[G];field_simp[hv.ne'];ring
 have a9:H 0=sqrt γ:=by dsimp[H];field_simp[hv.ne'];ring
 have b4:ContinuousAt H 0:=
  ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
   ((continuousAt_const.add continuousAt_id).mul continuousAt_const) (by simp[hv.ne'])
 have b5:ContinuousAt G 0:=by
  have h1:ContinuousAt (fun d:ℝ=>(v - d) - (1+d)*v*sqrt γ) 0:=by fun_prop
  exact h1.mul (continuousAt_const.sub b4)
 have b6:∀ᶠ d in nhds (0:ℝ),v*(1 - sqrt γ)^2 - ε/2< G d/\H d< 1:=
  (b5.eventually (lt_mem_nhds (by rw[a8];linarith))).and
   (b4.eventually (gt_mem_nhds (by rw[a9];exact a7)))
 rcases Metric.eventually_nhds_iff.mp b6 with ⟨r,hr,hr_spec⟩
 let δ:ℝ:=r / 2
 have hδ:0< δ:=by positivity
 rcases hr_spec (by rw[Real.dist_eq,sub_zero,abs_of_pos hδ];dsimp[δ];linarith) with ⟨hGδ,hHδ⟩;rcases yN hp0 hp1 hγ0 hδ m n hm hn hn_top hmn with ⟨k,hk_tend⟩
 let z0:ℕ->ℝ:=fun t=>(1+δ)*(v*sqrt ((m t:ℝ)*(n t:ℝ)))
 have b7:Tendsto (fun t=>(n t:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp hn_top
 have b8:Tendsto (fun t=>sqrt ((m t:ℝ)/(n t:ℝ))) atTop (nhds (sqrt γ)):=
  (continuous_sqrt.tendsto γ).comp hmn
 have b9:Tendsto (fun t=>z0 t / (n t:ℝ)) atTop (nhds ((1+δ)*v*sqrt γ)):=by
  have a5:∀ t,z0 t / (n t:ℝ)=(1+δ)*v*sqrt ((m t:ℝ)/(n t:ℝ)):=fun t=>by
   have c4:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);dsimp[z0];rw[sqrt_div (Nat.cast_nonneg _),sqrt_mul (Nat.cast_nonneg _)];have c5:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr c4).ne';field_simp[c4.ne',c5];rw[sq_sqrt c4.le]
  simp_rw[a5];exact b8.const_mul ((1+δ)*v)
 have c6:Tendsto (fun t=>(m t:ℝ)/z0 t) atTop (nhds (sqrt γ/((1+δ)*v))):=by
  have a5:∀ t,(m t:ℝ)/z0 t=sqrt ((m t:ℝ)/(n t:ℝ))/((1+δ)*v):=fun t=>by
   have c4:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have c7:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);dsimp[z0];rw[sqrt_div c7.le,sqrt_mul c7.le];have c8:sqrt (m t:ℝ)≠0:=(sqrt_pos.mpr c7).ne';have c9:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr c4).ne'
   have d0:(1+δ)*v≠0:=by positivity
   field_simp[c8,c9,d0];rw[sq_sqrt c7.le]
  simp_rw[a5];exact b8.div_const ((1+δ)*v)
 have d1:Tendsto z0 atTop atTop:=by
  have d2:=b9.pos_mul_atTop (show 0< (1+δ)*v*sqrt γ by positivity) b7;refine d2.congr fun t=>div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn t)).ne'
 have d3:Tendsto (fun t=>1/z0 t) atTop (nhds 0):=
  (tendsto_inv_atTop_zero.comp d1).congr fun t=>(one_div (z0 t)).symm
 have d4:Tendsto (fun t=>2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))
   atTop (nhds 0):=by
  have a5:∀ t,2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ))=(2/((1+δ)*v))*(sqrt (n t:ℝ))⁻¹:=fun t=>by
   have c7:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega);have c4:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);dsimp[z0];have d5:sqrt ((m t:ℝ)*(n t:ℝ))≠0:=(sqrt_pos.mpr (by positivity)).ne';have d6:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr c4).ne'
   have d7:(1+δ)*v≠0:=by positivity
   field_simp[d5,d6,d7]
  simp_rw[a5];simpa using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp b7)).const_mul (2/((1+δ)*v))
 let d8:ℕ->ℝ:=fun t=>
  (sqrt (v*(1 - sqrt γ)^2 - ε)+2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))^2
 let d9:ℕ->ℝ:=fun t=>
  ((v - δ) - z0 t / (n t:ℝ) - 1/z0 t)*(1 - (v+δ)*((m t:ℝ)/z0 t))
 have e3:Tendsto d8 atTop (nhds (v*(1 - sqrt γ)^2 - ε)):=by
  have h1:=((tendsto_const_nhds (x:=sqrt (v*(1 - sqrt γ)^2 - ε))).add d4).pow 2;simpa[d8,sq_sqrt hneg.le] using h1
 have e4:Tendsto d9 atTop (nhds (G δ)):=by
  have h1:=(((tendsto_const_nhds (x:=v - δ)).sub b9).sub d3);have h2:=(tendsto_const_nhds (x:=(1:ℝ))).sub (c6.const_mul (v+δ));simpa[d9,G,mul_div_assoc] using h1.mul h2
 have e5:Tendsto (fun t=>(v+δ)*((m t:ℝ)/z0 t)) atTop (nhds (H δ)):=by
  simpa[H,mul_div_assoc] using c6.const_mul (v+δ)
 have e6:∀ᶠ t in atTop,2<=z0 t:=d1.eventually_ge_atTop 2
 have e7:∀ᶠ t in atTop,(v+δ)*((m t:ℝ)/z0 t)< 1:=
  e5.eventually (gt_mem_nhds hHδ)
 have e8:∀ᶠ t in atTop,d8 t< d9 t:=
  (e3.eventually (gt_mem_nhds (by linarith:v*(1 - sqrt γ)^2 - ε< v*(1 - sqrt γ)^2 - ε/2))).and
   (e4.eventually (lt_mem_nhds hGδ))
  |>.mono fun _ ⟨h1,h2⟩=>h1.trans h2
 let e9:=fun t (a:Sample (m t) (n t))=>
  ∃ i:Fin (m t),δ*(n t:ℝ)< |∑ j:Fin (n t),(z5 p a i j^2 - v)|
 let f3:=fun t (a:Sample (m t) (n t))=>
  ∃ j:Fin (n t),δ*(m t:ℝ)< |∑ i:Fin (m t),(z5 p a i j^2 - v)|
 let f4:=fun t (a:Sample (m t) (n t))=>
  z0 t^(2*k t)<=∑ e1:Fin (m t) × Fin (n t),∑ e2:Fin (m t) × Fin (n t),((qQ (z5 p a)^(k t)) e1 e2)^2
 have f5:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>
    eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< v*(1 - sqrt γ)^2 - ε)<=
   3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)+3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)+eventProb p (f4 t):=by
  filter_upwards [e6,e7,e8] with t hz0 hD2 hlt
  have c4:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
  have f6:eventProb p (fun a:Sample (m t) (n t)=>
     eig (zh0 (z5 p a))
      ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< v*(1 - sqrt γ)^2 - ε)<=
    eventProb p (fun a=>e9 t a\/f3 t a\/f4 t a):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_cases hr_bad:e9 t a
   ·exact Or.inl hr_bad
   ·by_cases hc_bad:f3 t a
    ·exact Or.inr (Or.inl hc_bad)
    ·right;right
     have f7:∀ i:Fin (m t),(v - δ)*(n t:ℝ)<=∑ j:Fin (n t),z5 p a i j^2:=fun i=>by
      have f8:|∑ j:Fin (n t),(z5 p a i j^2 - v)| <=δ*(n t:ℝ):=
       not_lt.mp fun h=>hr_bad ⟨i,h⟩
      have f9:∑ j:Fin (n t),(z5 p a i j^2 - v)=(∑ j:Fin (n t),z5 p a i j^2) - v*(n t:ℝ):=by
       rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      rw[f9] at f8;linarith [(abs_le.mp f8).1]
     have g0:∀ j:Fin (n t),∑ i:Fin (m t),z5 p a i j^2<=(v+δ)*(m t:ℝ):=fun j=>by
      have f8:|∑ i:Fin (m t),(z5 p a i j^2 - v)| <=δ*(m t:ℝ):=
       not_lt.mp fun h=>hc_bad ⟨j,h⟩
      have f9:∑ i:Fin (m t),(z5 p a i j^2 - v)=(∑ i:Fin (m t),z5 p a i j^2) - v*(m t:ℝ):=by
       rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      rw[f9] at f8;linarith [(abs_le.mp f8).2]
     have hX:∀ i j,z5 p a i j^2<=1:=fun i j=>by
      unfold z5;split_ifs <;> nlinarith
     have g1:eig (zh0 (z5 p a))
       ⟨m t - 1,by have:=hm t;omega⟩< (v*(1 - sqrt γ)^2 - ε)*(n t:ℝ):=
      (div_lt_iff₀ c4).mp hbad
     have g2:sqrt (eig (zh0 (z5 p a))
        ⟨m t - 1,by have:=hm t;omega⟩)<=
       sqrt (v*(1 - sqrt γ)^2 - ε)*sqrt (n t:ℝ):=by
      rw[<-sqrt_mul hneg.le];exact sqrt_le_sqrt g1.le
     have g3:(sqrt (eig (zh0 (z5 p a))
        ⟨m t - 1,by have:=hm t;omega⟩)+2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2 <
       ((v - δ)*(n t:ℝ) - z0 t - (n t:ℝ)/z0 t)*(1 - (v+δ)*(m t:ℝ)/z0 t):=by
      have g4:((v - δ)*(n t:ℝ) - z0 t - (n t:ℝ)/z0 t)*(1 - (v+δ)*(m t:ℝ)/z0 t)=d9 t*(n t:ℝ):=by
       dsimp[d9];field_simp[c4.ne',(show z0 t≠0 by linarith)]
      have g5:d8 t*(n t:ℝ)=(sqrt (v*(1 - sqrt γ)^2 - ε)*sqrt (n t:ℝ)+2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2:=by
       have c5:sqrt (n t:ℝ)≠0:=(sqrt_pos.mpr c4).ne'
       calc d8 t*(n t:ℝ)
           =(sqrt (v*(1 - sqrt γ)^2 - ε)+2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))^2*(sqrt (n t:ℝ))^2:=by dsimp[d8];rw[sq_sqrt c4.le]
         _ =((sqrt (v*(1 - sqrt γ)^2 - ε)+
               2*sqrt ((m t:ℝ)*(n t:ℝ))/(z0 t*sqrt (n t:ℝ)))*
               sqrt (n t:ℝ))^2:=by rw[<-mul_pow]
         _ =_:=by congr 1;field_simp[c5]
      have h1:d8 t*(n t:ℝ)< d9 t*(n t:ℝ):=mul_lt_mul_of_pos_right hlt c4
      have h2:(sqrt (eig (zh0 (z5 p a))
         ⟨m t - 1,by have:=hm t;omega⟩)+2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2<=
        (sqrt (v*(1 - sqrt γ)^2 - ε)*sqrt (n t:ℝ)+2*sqrt ((m t:ℝ)*(n t:ℝ))/z0 t)^2:=
       pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
     have g6:(v+δ)*(m t:ℝ)/z0 t< 1:=by rwa[mul_div_assoc]
     exact y5 (by have:=hm t;omega) (hn t) (z5 p a) hz0 hX f7 g0 g6 g3 (k t)
  have g7:=zk hp0.le hp1.le (e9 t) (fun a=>f3 t a\/f4 t a);have g8:=zk hp0.le hp1.le (f3 t) (f4 t);have g9:=zD (m:=m t) (n:=n t) hp0.le hp1.le hδ (hn t);have h8:=zE (m:=m t) (n:=n t) hp0.le hp1.le hδ (by have:=hm t;omega);linarith
 have h9:Tendsto (fun t=>3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)) atTop (nhds 0):=by
  have a5:∀ t,3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)=(3/δ^4)*((m t:ℝ)/(n t:ℝ))*(n t:ℝ)⁻¹:=fun t=>by
   have j3:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne'
   have j4:δ^4≠0:=by positivity
   field_simp[j3,j4]
  simp_rw[a5];simpa using ((hmn.const_mul (3/δ^4)).mul (tendsto_inv_atTop_zero.comp b7))
 have j5:Tendsto (fun t=>3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)) atTop (nhds 0):=by
  have a5:∀ t,3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)=(3/δ^4)*(((m t:ℝ)/(n t:ℝ))^2)⁻¹*(n t:ℝ)⁻¹:=fun t=>by
   have j3:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne';have j6:(m t:ℝ)≠0:=(Nat.cast_pos.mpr (by have:=hm t;omega)).ne'
   have j4:δ^4≠0:=by positivity
   field_simp[j3,j6,j4]
  simp_rw[a5]
  have j7:Tendsto (fun t=>(((m t:ℝ)/(n t:ℝ))^2)⁻¹) atTop (nhds (γ^2)⁻¹):=
   (hmn.pow 2).inv₀ (by positivity)
  simpa using ((j7.const_mul (3/δ^4)).mul (tendsto_inv_atTop_zero.comp b7))
 have j8:Tendsto (fun t=>3*(m t:ℝ)/(δ^4*(n t:ℝ)^2)+3*(n t:ℝ)/(δ^4*(m t:ℝ)^2)+eventProb p (f4 t)) atTop (nhds 0):=by
  have j9:Tendsto (fun t=>eventProb p (f4 t)) atTop (nhds 0):=hk_tend;simpa only[add_zero] using (h9.add j5).add j9
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) f5 j8
noncomputable def yQ (γ:ℝ):ℕ->ℝ
 | 0=>1
 | q+1=>yQ γ q+γ*∑ k:Fin q,yQ γ (k.val+1)*yQ γ (q - 1 - k.val)
termination_by q=>q
lemma yR (γ:ℝ):yQ γ 0=1:=by rw[yQ]
lemma yS (γ:ℝ) (q:ℕ) :
  yQ γ (q+1)=yQ γ q+γ*∑ k∈range q,yQ γ (k+1)*yQ γ (q - 1 - k):=by
 rw[yQ,Fin.sum_univ_eq_sum_range (fun k=>yQ γ (k+1)*yQ γ (q - 1 - k)) q]
lemma yT {γ:ℝ} (hγ:0<=γ) (q:ℕ):0<=yQ γ q:=by
 induction q using Nat.strong_induction_on with
 | _ q ih=>
  cases q with
  | zero=>rw[yR];exact zero_le_one
  | succ q=>
   rw[yS];refine add_nonneg (ih q (by omega)) (mul_nonneg hγ (sum_nonneg fun k hk=>?_));have a4:k< q:=mem_range.mp hk;exact mul_nonneg (ih (k+1) (by omega)) (ih (q - 1 - k) (by omega))
lemma yU (m:ℕ) :
  ∑ j∈range m,(1:ℝ)/((j+1:ℝ)^2)<=2:=by
 cases m with
 | zero=>simp
 | succ m=>
  have h:∀ n:ℕ,∑ j∈range (n+1),(1:ℝ)/((j+1:ℝ)^2)<=2 - 1/((n+1:ℝ)):=by
   intro n
   induction n with
   | zero=>norm_num
   | succ n ih=>
    rw[sum_range_succ]
    push_cast
    have h1:(0:ℝ)< (n:ℝ)+1:=by positivity
    have h2:(0:ℝ)< (n:ℝ)+1+1:=by positivity
    have a4:(1:ℝ)/(((n:ℝ)+1+1)^2)<=1/((n:ℝ)+1) - 1/((n:ℝ)+1+1):=by
     have a5:1/((n:ℝ)+1) - 1/((n:ℝ)+1+1)=1/(((n:ℝ)+1)*((n:ℝ)+1+1)):=by field_simp[h1.ne',h2.ne'];ring
     rw[a5,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
    linarith
  exact (h m).trans (by linarith [show (0:ℝ)<=1/((m+1:ℝ)) by positivity])
lemma yV {γ:ℝ} (hγ:0<=γ) (q:ℕ) :
  yQ γ q<=(16*(1+γ)+4)^q / ((q+1:ℝ)^2):=by
 let M:ℝ:=16*(1+γ)+4
 have hM:0< M:=by dsimp[M];positivity
 induction q using Nat.strong_induction_on with
 | _ q ih=>
  cases q with
  | zero=>rw[yR];simp
  | succ q=>
   rw[yS]
   have a4:(0:ℝ)< (q:ℝ)+1:=by positivity
   have a5:(0:ℝ)< (q:ℝ)+2:=by positivity
   have a6:yQ γ q<=4*M^q / ((q:ℝ)+2)^2:=by
    have h1:=ih q (by omega)
    have a7:((q:ℝ)+2)^2<=4*((q:ℝ)+1)^2:=by nlinarith
    have a8:(1:ℝ)/((q:ℝ)+1)^2<=4/((q:ℝ)+2)^2:=by
     rw[div_le_div_iff₀ (by positivity) (by positivity)];linarith
    calc yQ γ q<=M^q / ((q:ℝ)+1)^2:=h1
      _ =M^q*(1/((q:ℝ)+1)^2):=by ring
      _ <=M^q*(4/((q:ℝ)+2)^2):=mul_le_mul_of_nonneg_left a8 (by positivity)
      _ =4*M^q / ((q:ℝ)+2)^2:=by ring
   have a9:∑ k∈range q,(1:ℝ)/(((k+2:ℝ)^2)*((q - k:ℝ)^2))<=16/((q:ℝ)+2)^2:=by
    have b4:∀ k∈range q,(1:ℝ)/(((k+2:ℝ)^2)*((q - k:ℝ)^2))<=(4/((q:ℝ)+2)^2)*(1/((k+2:ℝ)^2)+1/((q - k:ℝ)^2)):=by
     intro k hk;have b5:k< q:=mem_range.mp hk
     have b6:(0:ℝ)< (k:ℝ)+2:=by positivity
     have b7:(0:ℝ)< (q:ℝ) - (k:ℝ):=by
      have:(k:ℝ)< (q:ℝ):=Nat.cast_lt.mpr b5;linarith
     have b8:((k:ℝ)+2)+((q:ℝ) - (k:ℝ))=(q:ℝ)+2:=by ring
     have b9:((q:ℝ)+2)^2<=4*(((k:ℝ)+2)^2+((q:ℝ) - (k:ℝ))^2):=by
      nlinarith [sq_nonneg (((k:ℝ)+2) - ((q:ℝ) - (k:ℝ)))]
     have c4:(4/((q:ℝ)+2)^2)*(1/((k:ℝ)+2)^2+1/((q:ℝ) - (k:ℝ))^2)=4*(((k:ℝ)+2)^2+((q:ℝ) - (k:ℝ))^2) /(((q:ℝ)+2)^2*(((k:ℝ)+2)^2*((q:ℝ) - (k:ℝ))^2)):=by
      field_simp[a5.ne',b6.ne',b7.ne'];ring
     rw[c4,div_le_div_iff₀ (by positivity) (by positivity)]
     have:=mul_le_mul_of_nonneg_right b9 (show 0<=((k:ℝ)+2)^2*((q:ℝ) - (k:ℝ))^2 by positivity)
     linarith
    have c5:∑ k∈range q,(1:ℝ)/((k+2:ℝ)^2)<=2:=by
     calc ∑ k∈range q,(1:ℝ)/((k+2:ℝ)^2)
         <=∑ k∈range q,(1:ℝ)/((k+1:ℝ)^2):=by
           refine sum_le_sum fun k _=>?_;rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith [Nat.cast_nonneg (α:=ℝ) k]
       _ <=2:=yU q
    have c6:∑ k∈range q,(1:ℝ)/(((q:ℝ) - (k:ℝ))^2)<=2:=by
     have c7:∑ k∈range q,(1:ℝ)/(((q:ℝ) - (k:ℝ))^2)=∑ j∈range q,(1:ℝ)/((j+1:ℝ)^2):=by
      refine sum_bij (fun k _=>q - 1 - k)
       (fun k hk=>mem_range.mpr (by have:=mem_range.mp hk;omega))
       (fun k1 hk1 k2 hk2 heq=>by have:=mem_range.mp hk1;have:=mem_range.mp hk2;omega)
       (fun j hj=>⟨q - 1 - j,mem_range.mpr (by have:=mem_range.mp hj;omega),by have:=mem_range.mp hj;omega⟩)
       (fun k hk=>by
        have b5:k< q:=mem_range.mp hk;congr 1;congr 1
        have c8:(q - 1 - k:ℕ)+1=q - k:=by omega
        have c9:((q - 1 - k:ℕ):ℝ)+1=((q - k:ℕ):ℝ):=by exact_mod_cast c8
        rw[c9,Nat.cast_sub b5.le])
     rw[c7];exact yU q
    calc ∑ k∈range q,(1:ℝ)/(((k+2:ℝ)^2)*((q - k:ℝ)^2))
        <=∑ k∈range q,(4/((q:ℝ)+2)^2)*(1/((k+2:ℝ)^2)+1/((q - k:ℝ)^2)):=sum_le_sum b4
      _ =(4/((q:ℝ)+2)^2)*
            ((∑ k∈range q,(1:ℝ)/((k+2:ℝ)^2))+(∑ k∈range q,(1:ℝ)/((q - k:ℝ)^2))):=by
            rw[<-mul_sum,sum_add_distrib]
      _ <=(4/((q:ℝ)+2)^2)*(2+2):=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ =16/((q:ℝ)+2)^2:=by ring
   have d0:γ*∑ k∈range q,yQ γ (k+1)*yQ γ (q - 1 - k)<=16*γ*M^q / ((q:ℝ)+2)^2:=by
    have d1:∑ k∈range q,yQ γ (k+1)*yQ γ (q - 1 - k)<=M^q*∑ k∈range q,(1:ℝ)/(((k+2:ℝ)^2)*((q - k:ℝ)^2)):=by
     rw[mul_sum];refine sum_le_sum fun k hk=>?_;have b5:k< q:=mem_range.mp hk;have h1:=ih (k+1) (by omega);have h2:=ih (q - 1 - k) (by omega);have d2:=mul_le_mul h1 h2 (yT hγ _) (by positivity)
     have d3:M^(k+1)*M^(q - 1 - k)=M^q:=by
      rw[<-pow_add];congr 1;omega
     have d4:((q - 1 - k:ℕ):ℝ)+1=(q:ℝ) - (k:ℝ):=by
      have c8:(q - 1 - k:ℕ)+1=q - k:=by omega
      have c9:((q - 1 - k:ℕ):ℝ)+1=((q - k:ℕ):ℝ):=by exact_mod_cast c8
      rw[c9,Nat.cast_sub b5.le]
     have d5:((k+1:ℕ):ℝ)+1=(k:ℝ)+2:=by push_cast;ring
     rw[d5,d4] at d2
     calc yQ γ (k+1)*yQ γ (q - 1 - k)
         <=(M^(k+1)/((k:ℝ)+2)^2)*(M^(q - 1 - k)/((q:ℝ) - (k:ℝ))^2):=d2
       _ =M^(k+1)*M^(q - 1 - k)*(1/(((k:ℝ)+2)^2*((q:ℝ) - (k:ℝ))^2)):=by
           rw[div_mul_div_comm,mul_one_div]
       _ =M^q*(1/(((k:ℝ)+2)^2*((q:ℝ) - (k:ℝ))^2)):=by rw[d3]
    calc γ*∑ k∈range q,yQ γ (k+1)*yQ γ (q - 1 - k)
        <=γ*(M^q*(16/((q:ℝ)+2)^2)):=
          mul_le_mul_of_nonneg_left (d1.trans (mul_le_mul_of_nonneg_left a9 (by positivity))) hγ
      _ =16*γ*M^q / ((q:ℝ)+2)^2:=by ring
   have d6:((q+1:ℕ):ℝ)+1=(q:ℝ)+2:=by push_cast;ring
   rw[d6,pow_succ]
   have d7:4+16*γ<=M:=by dsimp[M];linarith
   have d8:4*M^q / ((q:ℝ)+2)^2+16*γ*M^q / ((q:ℝ)+2)^2=(4+16*γ)*(M^q / ((q:ℝ)+2)^2):=by ring
   have d9:(4+16*γ)*(M^q / ((q:ℝ)+2)^2)<=M*(M^q / ((q:ℝ)+2)^2):=
    mul_le_mul_of_nonneg_right d7 (by positivity)
   linarith [show M*(M^q / ((q:ℝ)+2)^2)=M^q*M/((q:ℝ)+2)^2 by ring]
noncomputable def yW (γ:ℝ) (q:ℕ):ℝ:=
 if q=0 then 1 else
  (1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2)
lemma yX (k:ℕ) :
  ∫ θ in (0:ℝ)..Real.pi,cos ((k:ℝ)*θ)=if k=0 then Real.pi else 0:=by
 cases k with
 | zero=>simp
 | succ k=>
  rw[if_neg (Nat.succ_ne_zero k)]
  have a4:(0:ℝ)< ((k+1:ℕ):ℝ):=by positivity
  have a5:∀ θ∈Set.uIcc (0:ℝ) Real.pi,HasDerivAt (fun x=>sin (((k+1:ℕ):ℝ)*x)/((k+1:ℕ):ℝ))
     (cos (((k+1:ℕ):ℝ)*θ)) θ:=fun θ _=>by
   have h1:HasDerivAt (fun x=>((k+1:ℕ):ℝ)*x) ((k+1:ℕ):ℝ) θ:=by
    simpa using (hasDerivAt_id θ).const_mul ((k+1:ℕ):ℝ)
   have h2:=(hasDerivAt_sin (((k+1:ℕ):ℝ)*θ)).comp θ h1;have h3:=h2.div_const ((k+1:ℕ):ℝ);exact h3.congr_deriv (by field_simp[a4.ne'])
  have a6:IntervalIntegrable (fun θ=>cos (((k+1:ℕ):ℝ)*θ))
    MeasureTheory.volume 0 Real.pi:=
   (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw[integral_eq_sub_of_hasDerivAt a5 a6];simp only[sin_nat_mul_pi,zero_div,mul_zero,sin_zero,sub_self]
lemma yY (k:ℕ) :
  ∫ θ in (0:ℝ)..Real.pi,cos ((k:ℝ)*θ)*(2*sin θ^2)=if k=0 then Real.pi else if k=2 then -Real.pi / 2 else 0:=by
 have a4:∀ θ:ℝ,2*sin θ^2=1 - cos ((2:ℕ)*θ):=fun θ=>by
  have h:=cos_two_mul θ;have h1:=sin_sq_add_cos_sq θ
  push_cast;linarith
 have a5:∀ a b:ℝ,cos a*cos b=(cos (a+b)+cos (a - b))/2:=fun a b=>by
  linarith [cos_add a b,cos_sub a b]
 have a6:∀ n:ℕ,IntervalIntegrable (fun θ=>cos ((n:ℝ)*θ))
   MeasureTheory.volume 0 Real.pi:=fun n=>
  (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
 match k with
 | 0=>
  simp only[Nat.cast_zero,zero_mul,cos_zero,one_mul,↓reduceIte,a4];rw[integral_sub intervalIntegrable_const (a6 2)];have h2:=yX 2;simp only[OfNat.ofNat_ne_zero,↓reduceIte] at h2;rw[h2];simp
 | 1=>
  have a7:∀ θ:ℝ,cos ((1:ℕ)*θ)*(2*sin θ^2)=(1/2:ℝ)*cos ((1:ℕ)*θ) - (1/2:ℝ)*cos ((3:ℕ)*θ):=fun θ=>by
   rw[a4 θ];have hp:=a5 θ (2*θ)
   have h1:θ+2*θ=((3:ℕ):ℝ)*θ:=by push_cast;ring
   have h2:cos (θ - 2*θ)=cos θ:=by rw[show θ - 2*θ=-θ by ring,cos_neg]
   rw[h1,h2] at hp
   push_cast at hp ⊢
   simp only[one_mul];linarith
  simp_rw[a7]
  rw[integral_sub ((a6 1).const_mul _) ((a6 3).const_mul _),integral_const_mul,integral_const_mul,yX 1,yX 3]
  simp
 | k'+2=>
  have a7:∀ θ:ℝ,cos (((k'+2:ℕ):ℝ)*θ)*(2*sin θ^2)=cos (((k'+2:ℕ):ℝ)*θ) - (1/2:ℝ)*cos (((k'+4:ℕ):ℝ)*θ) - (1/2:ℝ)*cos ((k':ℝ)*θ):=fun θ=>by
   rw[a4 θ];have hp:=a5 (((k'+2:ℕ):ℝ)*θ) ((2:ℕ)*θ)
   have h1:((k'+2:ℕ):ℝ)*θ+(2:ℕ)*θ=((k'+4:ℕ):ℝ)*θ:=by push_cast;ring
   have h2:((k'+2:ℕ):ℝ)*θ - (2:ℕ)*θ=(k':ℝ)*θ:=by push_cast;ring
   rw[h1,h2] at hp;linarith
  simp_rw[a7]
  rw[integral_sub ((a6 (k'+2)).sub ((a6 (k'+4)).const_mul _)) ((a6 k').const_mul _),integral_sub (a6 (k'+2)) ((a6 (k'+4)).const_mul _),integral_const_mul,integral_const_mul,yX (k'+2),yX (k'+4),yX k']
  cases k' with
  | zero=>simp;ring
  | succ k''=>simp
lemma yZ {r:ℝ} (hr:|r| < 1) :
  (1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,2*sin θ^2/(1+r^2 - 2*r*cos θ)=1:=by
 let D:ℝ->ℝ:=fun θ=>1+r^2 - 2*r*cos θ
 have a4:∀ θ:ℝ,(1 - |r|)^2<=D θ:=fun θ=>by
  have hc:r*cos θ<=|r|:=by
   have h1:=le_abs_self (r*cos θ);rw[abs_mul] at h1;have h2:=mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (abs_nonneg r);linarith
  dsimp[D];rw[<-sq_abs r];nlinarith
 have a5:∀ θ:ℝ,0< D θ:=fun θ=>
  lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (a4 θ)
 let P:ℕ->ℝ->ℝ:=fun N θ=>1+2*∑ k∈Finset.Icc 1 N,r^k*cos ((k:ℝ)*θ)
 have a6:∀ N θ,D θ*P N θ=(1 - r^2)+2*r^(N+1)*(r*cos ((N:ℝ)*θ) - cos (((N+1:ℕ):ℝ)*θ)):=by
  intro N θ
  induction N with
  | zero=>simp[P,D];ring
  | succ N ih=>
   have a7:Finset.Icc 1 (N+1)=insert (N+1) (Finset.Icc 1 N):=by
    ext x;simp only[mem_Icc,Finset.mem_insert];omega
   have hP:P (N+1) θ=P N θ+2*r^(N+1)*cos (((N+1:ℕ):ℝ)*θ):=by
    dsimp[P];rw[a7,sum_insert (by simp)];ring
   have a8:2*cos θ*cos (((N+1:ℕ):ℝ)*θ)=cos (((N+2:ℕ):ℝ)*θ)+cos ((N:ℝ)*θ):=by
    have h1:(((N+1:ℕ):ℝ)*θ)+θ=((N+2:ℕ):ℝ)*θ:=by push_cast;ring
    have h2:(((N+1:ℕ):ℝ)*θ) - θ=(N:ℝ)*θ:=by push_cast;ring
    have ha:=cos_add (((N+1:ℕ):ℝ)*θ) θ;have hb:=cos_sub (((N+1:ℕ):ℝ)*θ) θ;rw[h1] at ha;rw[h2] at hb;linarith
   rw[hP,mul_add,ih]
   have a9:D θ*(2*r^(N+1)*cos (((N+1:ℕ):ℝ)*θ))=(1+r^2)*(2*r^(N+1)*cos (((N+1:ℕ):ℝ)*θ)) - r^(N+2)*(2*cos θ*cos (((N+1:ℕ):ℝ)*θ))*2:=by
    dsimp[D];ring
   rw[a9,a8];ring
 have b4:∀ N,2<=N->∫ θ in (0:ℝ)..Real.pi,P N θ*(2*sin θ^2)=Real.pi*(1 - r^2):=by
  intro N hN
  have b5:∀ θ,P N θ*(2*sin θ^2)=cos ((0:ℕ)*θ)*(2*sin θ^2)+∑ k∈Finset.Icc 1 N,(2*r^k)*(cos ((k:ℝ)*θ)*(2*sin θ^2)):=fun θ=>by
   dsimp[P];rw[add_mul,one_mul,mul_sum,sum_mul];simp only[Nat.cast_zero,zero_mul,cos_zero,one_mul]
   congr 1;refine sum_congr rfl fun k _=>by ring
  simp_rw[b5]
  have b6:∀ k:ℕ,IntervalIntegrable (fun θ=>cos ((k:ℝ)*θ)*(2*sin θ^2))
    MeasureTheory.volume 0 Real.pi:=fun k=>
   ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.mul (continuous_sin.pow 2))).intervalIntegrable 0 Real.pi
  have b7:IntervalIntegrable (fun θ=>∑ k∈Finset.Icc 1 N,(2*r^k)*(cos ((k:ℝ)*θ)*(2*sin θ^2))) MeasureTheory.volume 0 Real.pi:=
   (continuous_finsetSum _ fun k _=>continuous_const.mul
    ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
     (continuous_const.mul (continuous_sin.pow 2)))).intervalIntegrable 0 Real.pi
  rw[integral_add (b6 0) b7,integral_finsetSum fun k _=>(b6 k).const_mul _,yY 0]
  simp only[↓reduceIte]
  have b8:∑ k∈Finset.Icc 1 N,∫ θ in (0:ℝ)..Real.pi,(2*r^k)*(cos ((k:ℝ)*θ)*(2*sin θ^2))=-Real.pi*r^2:=by
   have b9:∀ k∈Finset.Icc 1 N,(∫ θ in (0:ℝ)..Real.pi,(2*r^k)*(cos ((k:ℝ)*θ)*(2*sin θ^2)))=if k=2 then -Real.pi*r^2 else 0:=fun k hk=>by
    rw[integral_const_mul,yY k]
    have c4:k≠0:=by have:=(mem_Icc.mp hk).1;omega
    rw[if_neg c4];split_ifs with h2
    ·subst h2;ring
    ·ring
   rw[sum_congr rfl b9,sum_ite_eq'];rw[if_pos (mem_Icc.mpr ⟨by omega,hN⟩)]
  rw[b8];ring
 have c5:IntervalIntegrable (fun θ=>(1 - r^2)*(2*sin θ^2/D θ))
   MeasureTheory.volume 0 Real.pi:=by
  have hc:Continuous (fun θ=>(1 - r^2)*(2*sin θ^2/D θ)):=
   continuous_const.mul ((continuous_const.mul (continuous_sin.pow 2)).div
    (continuous_const.sub (continuous_const.mul continuous_cos)) fun θ=>(a5 θ).ne')
  exact hc.intervalIntegrable 0 Real.pi
 have c6:∀ N,2<=N->
   |(1 - r^2)*(∫ θ in (0:ℝ)..Real.pi,2*sin θ^2/D θ) - Real.pi*(1 - r^2)| <=Real.pi*(8*|r| ^(N+1)/(1 - |r|)^2):=by
  intro N hN
  have c7:IntervalIntegrable (fun θ=>P N θ*(2*sin θ^2))
    MeasureTheory.volume 0 Real.pi:=by
   have hc:Continuous (fun θ=>P N θ*(2*sin θ^2)):=
    (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _=>
     continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))))).mul
     (continuous_const.mul (continuous_sin.pow 2))
   exact hc.intervalIntegrable 0 Real.pi
  rw[<-integral_const_mul,<-b4 N hN,<-integral_sub c5 c7]
  have c8:∀ θ∈Set.Icc (0:ℝ) Real.pi,
    |(1 - r^2)*(2*sin θ^2/D θ) - P N θ*(2*sin θ^2)| <=8*|r| ^(N+1)/(1 - |r|)^2:=fun θ _=>by
   have c9:(1 - r^2)*(2*sin θ^2/D θ) - P N θ*(2*sin θ^2)=-(2*r^(N+1)*(r*cos ((N:ℝ)*θ) - cos (((N+1:ℕ):ℝ)*θ))*(2*sin θ^2))/D θ:=by
    have d0:(1 - r^2)*(2*sin θ^2/D θ) - P N θ*(2*sin θ^2)=((1 - r^2) - D θ*P N θ)*(2*sin θ^2)/D θ:=by
     field_simp[(a5 θ).ne']
    rw[d0,a6 N θ];ring
   rw[c9,abs_div,abs_neg,abs_of_pos (a5 θ)]
   have d1:|2*r^(N+1)*(r*cos ((N:ℝ)*θ) - cos (((N+1:ℕ):ℝ)*θ))*(2*sin θ^2)| <=8*|r| ^(N+1):=by
    have h1:|r*cos ((N:ℝ)*θ) - cos (((N+1:ℕ):ℝ)*θ)| <=2:=by
     have ha:=abs_sub (r*cos ((N:ℝ)*θ)) (cos (((N+1:ℕ):ℝ)*θ));rw[abs_mul] at ha
     have d2:|r| *|cos ((N:ℝ)*θ)| <=1:=by
      have:=mul_le_mul hr.le (abs_cos_le_one ((N:ℝ)*θ)) (abs_nonneg _) zero_le_one;linarith
     linarith [abs_cos_le_one (((N+1:ℕ):ℝ)*θ)]
    have h2:|2*sin θ^2| <=2:=by
     rw[abs_of_nonneg (by positivity)]
     have:sin θ^2<=1:=by nlinarith [sin_sq_add_cos_sq θ]
     linarith
    rw[abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,abs_pow];have h3:=mul_le_mul h1 h2 (abs_nonneg _) (by positivity);have h4:=mul_le_mul_of_nonneg_left h3 (show 0<=2*|r| ^(N+1) by positivity);linarith
   calc |2*r^(N+1)*(r*cos ((N:ℝ)*θ) - cos (((N+1:ℕ):ℝ)*θ))*
           (2*sin θ^2)| / D θ
       <=(8*|r| ^(N+1))/D θ:=div_le_div_of_nonneg_right d1 (a5 θ).le
     _ <=(8*|r| ^(N+1))/(1 - |r|)^2:=
         div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith)) (a4 θ)
  have d3:=norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=Real.pi)
   (C:=8*|r| ^(N+1)/(1 - |r|)^2)
   (fun θ hθ=>by
    rw[Real.norm_eq_abs]
    exact c8 θ ⟨(Set.uIoc_of_le pi_pos.le ▸ hθ).1.le,(Set.uIoc_of_le pi_pos.le ▸ hθ).2⟩)
  rw[Real.norm_eq_abs,sub_zero,abs_of_pos pi_pos] at d3;linarith
 have d4:|(1 - r^2)*(∫ θ in (0:ℝ)..Real.pi,2*sin θ^2/D θ) - Real.pi*(1 - r^2)| =0:=by
  refine le_antisymm ?_ (abs_nonneg _)
  have d5:Tendsto (fun N:ℕ=>Real.pi*(8*|r| ^(N+1)/(1 - |r|)^2)) atTop (nhds 0):=by
   have d6:Tendsto (fun N:ℕ=>|r| ^(N+1)) atTop (nhds 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).comp (tendsto_add_atTop_nat 1)
   have h1:∀ N:ℕ,Real.pi*(8*|r| ^(N+1)/(1 - |r|)^2)=(Real.pi*8/(1 - |r|)^2)*|r| ^(N+1):=fun N=>by ring
   simp_rw[h1];simpa only[mul_zero] using d6.const_mul (Real.pi*8/(1 - |r|)^2)
  exact ge_of_tendsto d5 (Filter.eventually_atTop.mpr ⟨2,c6⟩)
 have d7:(1 - r^2)*(∫ θ in (0:ℝ)..Real.pi,2*sin θ^2/D θ)=Real.pi*(1 - r^2):=
  sub_eq_zero.mp (abs_eq_zero.mp d4)
 have d8:1 - r^2≠0:=by
  have:r^2< 1:=by rw[<-sq_abs r];nlinarith [abs_nonneg r]
  linarith
 have d9:(∫ θ in (0:ℝ)..Real.pi,2*sin θ^2/D θ)=Real.pi:=
  mul_left_cancel₀ d8 (d7.trans (mul_comm _ _))
 rw[d9,one_div_mul_cancel pi_pos.ne']
lemma v0 {γ t:ℝ} (hγ:0< γ)
  (ha_nn:∀ n,0<=yQ γ n)
  (ha_le:∀ n,yQ γ n<=(16*(1+γ)+4)^n)
  (hbase_nn:∀ θ,0<=1+γ+2*sqrt γ*cos θ)
  (hbase_le:∀ θ,1+γ+2*sqrt γ*cos θ<=16*(1+γ)+4)
  (hb_nn:∀ n,0<=yW γ n)
  (hb_le:∀ n,yW γ n<=(16*(1+γ)+4)^n)
  (ht0':0< t) (ht:t< 1/(4*(16*(1+γ)+4))) :
  (∑' n:ℕ,yQ γ n*t^n)=∑' n:ℕ,yW γ n*t^n:=by
 let M:ℝ:=16*(1+γ)+4
 have hM:1<=M:=by dsimp[M];linarith
 have a4:M*t< 1/4:=by
  have h1:=mul_lt_mul_of_pos_left ht (show 0< M by linarith)
  have h2:M*(1/(4*M))=1/4:=by field_simp[(show M≠0 by linarith)]
  linarith
 have a5:Summable (fun n:ℕ=>(M*t)^n):=
  summable_geometric_of_lt_one (by positivity) (by linarith)
 have a6:Summable (fun n:ℕ=>yQ γ n*t^n):=
  a5.of_nonneg_of_le (fun n=>mul_nonneg (ha_nn n) (by positivity))
   (fun n=>by rw[mul_pow];exact mul_le_mul_of_nonneg_right (ha_le n) (by positivity))
 have a7:Summable (fun n:ℕ=>yW γ n*t^n):=
  a5.of_nonneg_of_le (fun n=>mul_nonneg (hb_nn n) (by positivity))
   (fun n=>by rw[mul_pow];exact mul_le_mul_of_nonneg_right (hb_le n) (by positivity))
 let A:ℝ:=∑' n:ℕ,yQ γ n*t^n
 let B:ℝ:=∑' n:ℕ,yW γ n*t^n
 have a8:A<=2:=by
  have a9:A<=∑' n:ℕ,(M*t)^n:=
   a6.tsum_le_tsum (fun n=>by rw[mul_pow];exact mul_le_mul_of_nonneg_right (ha_le n) (by positivity))
    (summable_geometric_of_lt_one (by positivity) (by linarith))
  rw[tsum_geometric_of_lt_one (by positivity) (by linarith)] at a9
  have:(1 - M*t)⁻¹<=2:=by
   rw[inv_eq_one_div,div_le_iff₀ (by linarith)];linarith
  linarith
 have b4:γ*t*A^2+(t - γ*t - 1)*A+1=0:=by
  let S:ℕ->ℝ:=fun N=>∑ n∈range (N+1),yQ γ n*t^n
  have b5:Tendsto S atTop (nhds A):=
   a6.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  let D:ℕ->ℝ:=fun N=>∑ q∈range (N+1),∑ k∈range q,(yQ γ (k+1)*t^(k+1))*(yQ γ (q - 1 - k)*t^(q - 1 - k))
  have b6:∀ N,S (N+1) - 1=t*S N+γ*t*D N:=fun N=>by
   dsimp[S,D]
   rw[sum_range_succ',yR,pow_zero,mul_one,add_sub_cancel_right,mul_sum,mul_sum,<-sum_add_distrib]
   refine sum_congr rfl fun n _=>?_;rw[yS,add_mul,mul_assoc,mul_sum,sum_mul,mul_sum];congr 1
   ·rw[pow_succ];ring
   ·refine sum_congr rfl fun k hk=>?_
    have b7:k< n:=mem_range.mp hk
    have b8:t^(n+1)=t*(t^(k+1)*t^(n - 1 - k)):=by
     rw[<-pow_add,<-pow_succ'];congr 1;omega
    rw[b8];ring
  let f:ℕ × ℕ->ℝ:=fun p=>(yQ γ (p.1+1)*t^(p.1+1))*(yQ γ p.2*t^p.2)
  have b9:∀ N,D N=∑ p∈(range N ×ˢ range (N+1)).filter (fun p=>p.1+p.2< N),f p:=fun N=>by
   dsimp[D,f];rw[sum_sigma']
   refine sum_bij (fun x _=>(x.2,x.1 - 1 - x.2))
    (fun x hx=>by
     rcases mem_sigma.mp hx with ⟨h1,h2⟩;have hq:=mem_range.mp h1;have hk:=mem_range.mp h2
     exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩)
    (fun x1 hx1 x2 hx2 heq=>by
     rcases mem_sigma.mp hx1 with ⟨_,h2⟩;rcases mem_sigma.mp hx2 with ⟨_,h2'⟩;have c4:=mem_range.mp h2;have c5:=mem_range.mp h2';have c6:=(Prod.mk.inj heq).1;have c7:=(Prod.mk.inj heq).2
     exact Sigma.ext (by omega) (heq_of_eq c6))
    (fun p hp=>by
     rcases mem_filter.mp hp with ⟨_,g5⟩
     exact ⟨⟨p.1+p.2+1,p.1⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,Prod.ext rfl (by dsimp;omega)⟩)
    (fun _ _=>rfl)
  have c8:∀ N,(S N - 1)*S N=∑ p∈range N ×ˢ range (N+1),f p:=fun N=>by
   have c9:S N - 1=∑ k∈range N,yQ γ (k+1)*t^(k+1):=by
    dsimp[S];rw[sum_range_succ',yR,pow_zero,mul_one,add_sub_cancel_right]
   rw[c9,sum_mul];dsimp[S];simp_rw[mul_sum];rw[<-sum_product']
  have d0:∀ N,D N<=(S N - 1)*S N:=fun N=>by
   rw[b9 N,c8 N]
   exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun p _ _=>mul_nonneg (mul_nonneg (ha_nn _) (by positivity)) (mul_nonneg (ha_nn _) (by positivity))
  have d1:∀ N,(S (N/2) - 1)*S (N/2)<=D (N+1):=fun N=>by
   rw[b9 (N+1),c8 (N/2)]
   refine sum_le_sum_of_subset_of_nonneg (fun p hp=>?_)
    fun p _ _=>mul_nonneg (mul_nonneg (ha_nn _) (by positivity)) (mul_nonneg (ha_nn _) (by positivity))
   rcases mem_product.mp hp with ⟨h1,h2⟩;have c4:=mem_range.mp h1;have c5:=mem_range.mp h2
   exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩
  have d2:Tendsto (fun N=>D (N+1)) atTop (nhds ((A - 1)*A)):=by
   have d3:Tendsto (fun N:ℕ=>N/2) atTop atTop:=
    tendsto_atTop.mpr fun b=>Filter.eventually_atTop.mpr ⟨2*b,fun n hn=>by omega⟩
   have d4:Tendsto (fun N=>(S (N/2) - 1)*S (N/2)) atTop (nhds ((A - 1)*A)):=
    ((b5.comp d3).sub tendsto_const_nhds).mul (b5.comp d3)
   have d5:Tendsto (fun N=>(S (N+1) - 1)*S (N+1)) atTop (nhds ((A - 1)*A)):=
    ((b5.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).mul
     (b5.comp (tendsto_add_atTop_nat 1))
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le d4 d5 d1 (fun N=>d0 (N+1))
  have d6:Tendsto (fun N=>S (N+2) - 1) atTop (nhds (A - 1)):=
   (b5.comp (tendsto_add_atTop_nat 2)).sub tendsto_const_nhds
  have d7:Tendsto (fun N=>t*S (N+1)+γ*t*D (N+1)) atTop (nhds (t*A+γ*t*((A - 1)*A))):=
   ((b5.comp (tendsto_add_atTop_nat 1)).const_mul t).add (d2.const_mul (γ*t))
  have d8:=tendsto_nhds_unique (d6.congr fun N=>b6 (N+1)) d7;linarith
 have d9:B=1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,t*(2*sin θ^2)/(1 - t*(1+γ+2*sqrt γ*cos θ)):=by
  let u:ℝ->ℝ:=fun θ=>t*(1+γ+2*sqrt γ*cos θ)
  have e3:∀ θ,0<=u θ/\u θ<=1/4:=fun θ=>
   ⟨mul_nonneg ht0'.le (hbase_nn θ),(mul_le_mul_of_nonneg_left (hbase_le θ) ht0'.le).trans (by linarith)⟩
  have e4:Continuous (fun θ=>t*(2*sin θ^2)/(1 - u θ)):=
   (continuous_const.mul (continuous_const.mul (continuous_sin.pow 2))).div
    (continuous_const.sub (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))))
    fun θ=>by linarith [(e3 θ).2]
  have e5:∀ N,(∑ n∈range (N+1),yW γ n*t^n)=1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(∑ k∈range N,u θ^k)*(t*(2*sin θ^2)):=fun N=>by
   rw[sum_range_succ'];simp only[yW,pow_zero,mul_one,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[add_comm];congr 1
   have e6:∀ k:ℕ,IntervalIntegrable (fun θ=>u θ^k*(t*(2*sin θ^2)))
     MeasureTheory.volume 0 Real.pi:=fun k=>
    (((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))).pow k).mul
     (continuous_const.mul (continuous_const.mul (continuous_sin.pow 2)))).intervalIntegrable 0 Real.pi
   simp_rw[sum_mul];rw[integral_finsetSum fun k _=>e6 k,mul_sum];refine sum_congr rfl fun k _=>?_
   calc (1/Real.pi*∫ θ in (0:ℝ)..Real.pi,
         (1+γ+2*sqrt γ*cos θ)^k*(2*sin θ^2))*t^(k+1)
       =1/Real.pi*(t^(k+1)*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^k*(2*sin θ^2)):=by ring
     _ =1/Real.pi*∫ θ in (0:ℝ)..Real.pi,u θ^k*(t*(2*sin θ^2)):=by
         rw[<-integral_const_mul];congr 1;refine integral_congr fun θ _=>?_;dsimp[u];rw[mul_pow,pow_succ];ring
  have e7:∀ N,|(1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,t*(2*sin θ^2)/(1 - u θ)) - ∑ n∈range (N+1),yW γ n*t^n| <=4*t*(1/4:ℝ)^N:=fun N=>by
   rw[e5 N]
   have e8:(1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,t*(2*sin θ^2)/(1 - u θ)) - (1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(∑ k∈range N,u θ^k)*(t*(2*sin θ^2)))=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(t*(2*sin θ^2)/(1 - u θ) - (∑ k∈range N,u θ^k)*(t*(2*sin θ^2))):=by
    have e9:IntervalIntegrable (fun θ=>(∑ k∈range N,u θ^k)*(t*(2*sin θ^2)))
      MeasureTheory.volume 0 Real.pi:=
     ((continuous_finsetSum _ fun k _=>
      (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))).pow k).mul
      (continuous_const.mul (continuous_const.mul (continuous_sin.pow 2)))).intervalIntegrable 0 Real.pi
    rw[integral_sub (e4.intervalIntegrable 0 Real.pi) e9];ring
   rw[e8,abs_mul,abs_of_pos (show 0< 1/Real.pi by positivity)]
   have f3:∀ θ∈Set.Icc (0:ℝ) Real.pi,
     |t*(2*sin θ^2)/(1 - u θ) - (∑ k∈range N,u θ^k)*(t*(2*sin θ^2))| <=4*t*(1/4:ℝ)^N:=fun θ _=>by
    have f4:1 - u θ≠0:=by linarith [(e3 θ).2]
    have f5:u θ - 1≠0:=by linarith [(e3 θ).2]
    have a5:1/(1 - u θ) - ∑ k∈range N,u θ^k=u θ^N/(1 - u θ):=by
     rw[geom_sum_eq (show u θ≠1 by linarith [(e3 θ).2])];field_simp[f4,f5];ring
    have f6:t*(2*sin θ^2)/(1 - u θ) - (∑ k∈range N,u θ^k)*(t*(2*sin θ^2))=(u θ^N/(1 - u θ))*(t*(2*sin θ^2)):=by
     rw[<-a5];ring
    rw[f6,abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg (e3 θ).1 N) (by linarith [(e3 θ).2])) (by positivity))]
    have h1:u θ^N/(1 - u θ)<=(1/4:ℝ)^N/(3/4):=by
     exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (e3 θ).1 (e3 θ).2 N) (by norm_num) (by linarith [(e3 θ).2])
    have h2:t*(2*sin θ^2)<=2*t:=by
     have hs:sin θ^2<=1:=by linarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
     have:=mul_le_mul_of_nonneg_left (show 2*sin θ^2<=2 by linarith) ht0'.le
     linarith
    calc (u θ^N/(1 - u θ))*(t*(2*sin θ^2))
        <=((1/4:ℝ)^N/(3/4))*(2*t):=mul_le_mul h1 h2 (by positivity) (by positivity)
      _ =(8/3:ℝ)*(t*(1/4:ℝ)^N):=by ring
      _ <=4*(t*(1/4:ℝ)^N):=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ =4*t*(1/4:ℝ)^N:=by ring
   have f7:=norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=Real.pi)
    (C:=4*t*(1/4:ℝ)^N)
    (fun θ hθ=>by
     rw[Real.norm_eq_abs]
     exact f3 θ ⟨(Set.uIoc_of_le pi_pos.le ▸ hθ).1.le,(Set.uIoc_of_le pi_pos.le ▸ hθ).2⟩)
   rw[Real.norm_eq_abs,sub_zero,abs_of_pos pi_pos] at f7
   calc (1/Real.pi)*|∫ θ in (0:ℝ)..Real.pi,_|
       <=(1/Real.pi)*(4*t*(1/4:ℝ)^N*Real.pi):=
         mul_le_mul_of_nonneg_left f7 (by positivity)
     _ =4*t*(1/4:ℝ)^N:=by field_simp[pi_pos.ne']
  have f8:Tendsto (fun N=>∑ n∈range (N+1),yW γ n*t^n) atTop (nhds B):=
   a7.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have f9:Tendsto (fun N=>∑ n∈range (N+1),yW γ n*t^n) atTop
    (nhds (1+(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,t*(2*sin θ^2)/(1 - u θ))):=by
   rw[Metric.tendsto_atTop];intro ε hε
   have g0:Tendsto (fun N:ℕ=>4*t*(1/4:ℝ)^N) atTop (nhds 0):=by
    simpa only[mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (4*t)
   rcases (Metric.tendsto_atTop.mp g0) ε hε with ⟨K,hK⟩;refine ⟨K,fun N hN=>?_⟩;rw[Real.dist_eq,abs_sub_comm];have hk:=hK N hN;rw[Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hk;exact lt_of_le_of_lt (e7 N) hk
  exact tendsto_nhds_unique f8 f9
 have g1:2*sqrt γ<=1+γ:=by
  have g2:(1 - sqrt γ)^2=1+γ - 2*sqrt γ:=by
   have h:=sq_sqrt hγ.le;ring_nf;rw[h]
  linarith [sq_nonneg (1 - sqrt γ)]
 have g3:t*(1+γ)< 1/4:=by
  have h1:1+γ<=M:=by dsimp[M];linarith
  have h2:=mul_le_mul_of_nonneg_right h1 ht0'.le;linarith
 have g4:0< (1 - t - γ*t)^2 - 4*γ*t^2:=by
  have h2:2*sqrt γ*t< 1/4:=by
   have:=mul_le_mul_of_nonneg_right g1 ht0'.le;linarith
  have h3:3/4< 1 - t - γ*t:=by linarith
  have h4:(2*sqrt γ*t)^2=4*γ*t^2:=by
   rw[mul_pow,mul_pow,sq_sqrt hγ.le];ring
  have h5:(2*sqrt γ*t)^2< (1 - t - γ*t)^2:=by
   have g5:2*sqrt γ*t< 1 - t - γ*t:=by linarith
   exact pow_lt_pow_left₀ g5 (by positivity) (by norm_num)
  linarith
 let c:ℝ:=((1 - t - γ*t)+sqrt ((1 - t - γ*t)^2 - 4*γ*t^2))/2
 have g6:(1 - t - γ*t)/2< c:=by dsimp[c];linarith [sqrt_pos.mpr g4]
 have g7:0< c:=by linarith
 have g8:c^2 - (1 - t - γ*t)*c+γ*t^2=0:=by
  dsimp[c];have g2:=sq_sqrt g4.le
  calc (((1 - t - γ*t)+sqrt ((1 - t - γ*t)^2 - 4*γ*t^2))/2)^2 -
        (1 - t - γ*t)*(((1 - t - γ*t)+sqrt ((1 - t - γ*t)^2 - 4*γ*t^2))/2)+
        γ*t^2
      =((sqrt ((1 - t - γ*t)^2 - 4*γ*t^2))^2 - ((1 - t - γ*t)^2 - 4*γ*t^2))/4:=by ring
    _ =0:=by rw[g2];ring
 let r:ℝ:=t*sqrt γ/c
 have g9:|r| < 1:=by
  dsimp[r];rw[abs_of_pos (by positivity),div_lt_one g7]
  have h1:2*sqrt γ*t< 1/4:=by
   have:=mul_le_mul_of_nonneg_right g1 ht0'.le;linarith
  linarith
 have h8:∀ θ,1 - t*(1+γ+2*sqrt γ*cos θ)=c*(1+r^2 - 2*r*cos θ):=fun θ=>by
  dsimp[r]
  have h1:c*(1+(t*sqrt γ/c)^2 - 2*(t*sqrt γ/c)*cos θ)=c+t^2*(sqrt γ)^2/c - 2*t*sqrt γ*cos θ:=by
   field_simp[g7.ne']
  rw[h1,sq_sqrt hγ.le]
  have h2:c+t^2*γ/c=1 - t - γ*t:=by
   rw[<-sub_eq_zero];field_simp[g7.ne'];linarith [g8]
  linarith
 have h9:B=1+t / c:=by
  rw[d9];congr 1
  have j3:∀ θ,t*(2*sin θ^2)/(1 - t*(1+γ+2*sqrt γ*cos θ))=(t / c)*(2*sin θ^2/(1+r^2 - 2*r*cos θ)):=fun θ=>by
   rw[h8 θ];field_simp[g7.ne']
  simp_rw[j3]
  rw[integral_const_mul,<-mul_assoc,mul_comm (1/Real.pi),mul_assoc,yZ g9,mul_one]
 have j4:γ*t*B^2+(t - γ*t - 1)*B+1=0:=by
  rw[h9]
  have h1:γ*t*(1+t / c)^2+(t - γ*t - 1)*(1+t / c)+1=t*(c^2 - (1 - t - γ*t)*c+γ*t^2)/c^2:=by
   field_simp[g7.ne'];ring
  rw[h1,g8];simp
 have j5:B<=2:=by
  rw[h9]
  have j6:t< 1/4:=by
   have:=mul_le_mul_of_nonneg_right hM ht0'.le;linarith
  have:t / c<=1:=by rw[div_le_one g7];linarith
  linarith
 have j7:(A - B)*(γ*t*(A+B)+(t - γ*t - 1))=0:=by
  calc (A - B)*(γ*t*(A+B)+(t - γ*t - 1))
      =(γ*t*A^2+(t - γ*t - 1)*A+1) - (γ*t*B^2+(t - γ*t - 1)*B+1):=by ring
    _ =0 - 0:=by rw[b4,j4]
    _ =0:=sub_self 0
 have j8:γ*t*(A+B)+(t - γ*t - 1)< 0:=by
  have h1:γ*t*(A+B)<=γ*t*4:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2:4*γ*t+t< 1:=by
   have a9:4*γ+1<=M:=by dsimp[M];linarith
   have:=mul_le_mul_of_nonneg_right a9 ht0'.le
   linarith
  linarith
 rcases mul_eq_zero.mp j7 with hAB | hzero
 ·exact sub_eq_zero.mp hAB
 ·linarith
lemma v1 {a b:ℕ->ℝ} {M:ℝ} (hM:1<=M)
  (ha_nn:∀ n,0<=a n) (ha_le:∀ n,a n<=M^n)
  (hb_nn:∀ n,0<=b n) (hb_le:∀ n,b n<=M^n)
  (hgf_eq:∀ t,0< t->t< 1/(4*M)->(∑' n:ℕ,a n*t^n)=∑' n:ℕ,b n*t^n)
  (q:ℕ):a q=b q:=by
 let t0:ℝ:=1/(4*M)
 have a4:0< t0:=by dsimp[t0];positivity
 induction q using Nat.strong_induction_on with
 | _ q ih=>
  by_contra hne
  let d:ℝ:=|a q - b q|
  have hd:0< d:=abs_pos.mpr (sub_ne_zero.mpr hne)
  let t:ℝ:=min (t0/2) (d / (8*M^(q+1)))
  have a5:0< t:=lt_min (by positivity) (by positivity);have a6:t< t0:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have a7:M*t< 1/4:=by
   dsimp[t0] at a6;have h1:=mul_lt_mul_of_pos_left a6 (show 0< M by linarith)
   have h2:M*(1/(4*M))=1/4:=by field_simp[(show M≠0 by linarith)]
   linarith
  have a8:Summable (fun n:ℕ=>(M*t)^n):=
   summable_geometric_of_lt_one (by positivity) (by linarith)
  have a9:Summable (fun n:ℕ=>a n*t^n):=
   a8.of_nonneg_of_le (fun n=>mul_nonneg (ha_nn n) (by positivity))
    (fun n=>by rw[mul_pow];exact mul_le_mul_of_nonneg_right (ha_le n) (by positivity))
  have b4:Summable (fun n:ℕ=>b n*t^n):=
   a8.of_nonneg_of_le (fun n=>mul_nonneg (hb_nn n) (by positivity))
    (fun n=>by rw[mul_pow];exact mul_le_mul_of_nonneg_right (hb_le n) (by positivity))
  have b5:Summable (fun n:ℕ=>(a n - b n)*t^n):=by
   simpa only[sub_mul] using a9.sub b4
  have b6:(∑' n:ℕ,(a n - b n)*t^n)=0:=by
   simp_rw[sub_mul];rw[a9.tsum_sub b4,hgf_eq t a5 a6,sub_self]
  rw[<-b5.sum_add_tsum_nat_add (q+1)] at b6
  have b7:(∑ n∈range (q+1),(a n - b n)*t^n)=(a q - b q)*t^q:=by
   rw[sum_range_succ]
   have h0:∑ n∈range q,(a n - b n)*t^n=0:=
    sum_eq_zero fun n hn=>by rw[ih n (mem_range.mp hn),sub_self,zero_mul]
   rw[h0,zero_add]
  rw[b7] at b6
  have b8:|∑' j:ℕ,(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))| <=4*M^(q+1)*t^(q+1):=by
   have b9:Summable (fun j:ℕ=>2*M^(q+1)*t^(q+1)*(M*t)^j):=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
   have c4:∀ j:ℕ,|(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))| <=2*M^(q+1)*t^(q+1)*(M*t)^j:=fun j=>by
    rw[abs_mul,abs_of_pos (pow_pos a5 _)]
    have h1:|a (j+(q+1)) - b (j+(q+1))| <=2*M^(j+(q+1)):=by
     rw[abs_le];constructor <;> linarith [ha_nn (j+(q+1)),hb_nn (j+(q+1)),ha_le (j+(q+1)),hb_le (j+(q+1))]
    calc |a (j+(q+1)) - b (j+(q+1))| *t^(j+(q+1))
        <=2*M^(j+(q+1))*t^(j+(q+1)):=mul_le_mul_of_nonneg_right h1 (by positivity)
      _ =2*M^(q+1)*t^(q+1)*(M*t)^j:=by rw[pow_add,pow_add,mul_pow];ring
   have c5:Summable (fun j:ℕ=>|(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) c4 b9
   have c6:Summable (fun j:ℕ=>‖(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))‖):=by
    simpa only[Real.norm_eq_abs] using c5
   calc |∑' j:ℕ,(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))|
       <=∑' j:ℕ,|(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))|:=by
         simpa only[Real.norm_eq_abs] using norm_tsum_le_tsum_norm c6
     _ <=∑' j:ℕ,2*M^(q+1)*t^(q+1)*(M*t)^j:=c5.tsum_le_tsum c4 b9
     _ =2*M^(q+1)*t^(q+1)*(1 - M*t)⁻¹:=by
         rw[tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (by linarith)]
     _ <=4*M^(q+1)*t^(q+1):=by
         have c7:(1 - M*t)⁻¹<=2:=by rw[inv_eq_one_div,div_le_iff₀ (by linarith)];linarith
         have:=mul_le_mul_of_nonneg_left c7 (show 0<=2*M^(q+1)*t^(q+1) by positivity)
         linarith
  have c8:d*t^q=|∑' j:ℕ,(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))|:=by
   have h1:(a q - b q)*t^q=-(∑' j:ℕ,(a (j+(q+1)) - b (j+(q+1)))*t^(j+(q+1))):=by linarith
   calc d*t^q=|(a q - b q)*t^q|:=by
         dsimp[d];rw[abs_mul,abs_of_pos (pow_pos a5 q)]
     _ =_:=by rw[h1,abs_neg]
  have c9:d*t^q<=4*M^(q+1)*t^(q+1):=c8 ▸ b8
  have d0:d<=4*M^(q+1)*t:=by
   have h1:d*t^q<=(4*M^(q+1)*t)*t^q:=by rw[pow_succ t q] at c9;linarith
   exact le_of_mul_le_mul_right h1 (pow_pos a5 q)
  have d1:t<=d / (8*M^(q+1)):=min_le_right _ _
  have h2:4*M^(q+1)*t<=d / 2:=by
   have:=mul_le_mul_of_nonneg_left d1 (show 0<=4*M^(q+1) by positivity)
   have d2:4*M^(q+1)*(d / (8*M^(q+1)))=d / 2:=by
    field_simp[(show M^(q+1)≠0 by positivity)];ring
   linarith
  linarith
lemma v2 {γ:ℝ} (hγ:0< γ) (q:ℕ) :
  yQ γ q=yW γ q:=by
 let M:ℝ:=16*(1+γ)+4
 have hM:1<=M:=by dsimp[M];linarith
 have a4:∀ n,0<=yQ γ n:=fun n=>yT hγ.le n
 have a5:∀ n,yQ γ n<=M^n:=fun n=>by
  have h1:=yV hγ.le n
  have h2:(1:ℝ)<=((n:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact h1.trans (div_le_self (by positivity) h2)
 have a6:∀ θ,0<=1+γ+2*sqrt γ*cos θ:=fun θ=>by
  have h1:-1<=cos θ:=neg_one_le_cos θ;have h2:0<=(1 - sqrt γ)^2:=sq_nonneg _
  have h3:(1 - sqrt γ)^2=1+γ - 2*sqrt γ:=by
   have:=sq_sqrt hγ.le;nlinarith
  nlinarith [sqrt_nonneg γ]
 have a7:∀ θ,1+γ+2*sqrt γ*cos θ<=M:=fun θ=>by
  have h1:cos θ<=1:=cos_le_one θ
  have h2:2*sqrt γ<=1+γ:=by
   have:=sq_nonneg (1 - sqrt γ);have:=sq_sqrt hγ.le;nlinarith
  dsimp[M];nlinarith [sqrt_nonneg γ]
 have a8:∀ n,0<=yW γ n:=fun n=>by
  cases n with
  | zero=>simp[yW]
  | succ n=>
   simp only[yW,Nat.succ_ne_zero,↓reduceIte];refine mul_nonneg (by positivity) (integral_nonneg pi_pos.le fun θ _=>?_);exact mul_nonneg (pow_nonneg (a6 θ) _) (by positivity)
 have a9:∀ n,yW γ n<=M^n:=fun n=>by
  cases n with
  | zero=>simp[yW]
  | succ n=>
   simp only[yW,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
   have b4:∀ θ∈Set.Icc (0:ℝ) Real.pi,(1+γ+2*sqrt γ*cos θ)^n*(2*sin θ^2)<=M^n*(2*sin θ^2):=
    fun θ _=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (a6 θ) (a7 θ) n) (by positivity)
   have b5:Continuous (fun θ=>(1+γ+2*sqrt γ*cos θ)^n*(2*sin θ^2)):=
    ((continuous_const.add (continuous_const.mul continuous_cos)).pow n).mul
     (continuous_const.mul (continuous_sin.pow 2))
   have b6:Continuous (fun θ=>M^n*(2*sin θ^2)):=
    continuous_const.mul (continuous_const.mul (continuous_sin.pow 2))
   have b7:=integral_mono_on pi_pos.le
    (b5.intervalIntegrable (μ:=MeasureTheory.volume) 0 Real.pi)
    (b6.intervalIntegrable (μ:=MeasureTheory.volume) 0 Real.pi) b4
   rw[integral_const_mul] at b7
   have b8:∫ θ in (0:ℝ)..Real.pi,2*sin θ^2=Real.pi:=by
    have h:=yY 0;simpa using h
   rw[b8] at b7
   have h1:(1/Real.pi)*(∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^n*(2*sin θ^2))<=M^n:=by
    calc (1/Real.pi)*_ <=(1/Real.pi)*(M^n*Real.pi):=
          mul_le_mul_of_nonneg_left b7 (by positivity)
      _ =M^n:=by field_simp[pi_pos.ne']
   exact h1.trans (by rw[pow_succ];nlinarith [pow_nonneg (show 0<=M by linarith) n])
 exact v1 hM a4 a5 a8 a9
  (fun t ht0' ht=>v0 hγ a4 a5 a6 a7 a8 a9 ht0' ht) q
lemma v3 {γ:ℝ} (hγ:0< γ) {q:ℕ} (hq:1<=q) :
  γ^q*yQ (1/γ) q=γ*yQ γ q:=by
 rw[v2 (one_div_pos.mpr hγ),v2 hγ];unfold yW;rw[if_neg (by omega),if_neg (by omega)]
 have h1:γ^q=γ*γ^(q - 1):=by rw[<-pow_succ',Nat.sub_add_cancel hq]
 have a4:γ^(q - 1)*(∫ θ in (0:ℝ)..Real.pi,(1+1/γ+2*sqrt (1/γ)*cos θ)^(q - 1)*(2*sin θ^2))=∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2):=by
  rw[<-integral_const_mul];refine integral_congr fun θ _=>?_
  have a5:γ*(1+1/γ+2*sqrt (1/γ)*cos θ)=1+γ+2*sqrt γ*cos θ:=by
   rw[sqrt_div zero_le_one,sqrt_one];have a6:sqrt γ≠0:=(sqrt_pos.mpr hγ).ne';field_simp[hγ.ne',a6]
   have h2:sqrt γ*(2*sqrt γ)=2*γ:=by
    rw[mul_left_comm,mul_self_sqrt hγ.le]
   calc (γ+1)*sqrt γ+γ*2*cos θ
       =sqrt γ*(1+γ)+(2*γ)*cos θ:=by ring
     _ =sqrt γ*(1+γ)+sqrt γ*(2*sqrt γ)*cos θ:=by rw[h2]
     _ =sqrt γ*(1+γ+2*sqrt γ*cos θ):=by ring
  calc γ^(q - 1)*((1+1/γ+2*sqrt (1/γ)*cos θ)^(q - 1)*(2*sin θ^2))
      =(γ*(1+1/γ+2*sqrt (1/γ)*cos θ))^(q - 1)*(2*sin θ^2):=by
          rw[mul_pow];ring
    _ =(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2):=by rw[a5]
 calc γ^q*(1/Real.pi*∫ θ in (0:ℝ)..Real.pi,
         (1+1/γ+2*sqrt (1/γ)*cos θ)^(q - 1)*(2*sin θ^2))
     =γ*(1/Real.pi*(γ^(q - 1)*∫ θ in (0:ℝ)..Real.pi,(1+1/γ+2*sqrt (1/γ)*cos θ)^(q - 1)*(2*sin θ^2))):=by rw[h1];ring
   _ =γ*(1/Real.pi*∫ θ in (0:ℝ)..Real.pi,
         (1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2)):=by rw[a4]
def v4 {M N r:ℕ} (u:Fin (r+1)->Fin M) (w:Fin r->Fin N) :
  Fin (2*r)->Fin M × Fin N:=
 fun t=>if t.val % 2=0 then (u ⟨t.val / 2,by omega⟩,w ⟨t.val / 2,by omega⟩)
      else (u ⟨t.val / 2+1,by omega⟩,w ⟨t.val / 2,by omega⟩)
lemma v5 {M N r:ℕ} (X:Matrix (Fin M) (Fin N) ℝ)
  (u:Fin (r+1)->Fin M) (w:Fin r->Fin N) :
  (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)=∏ s:Fin r,X (u s.castSucc) (w s)*X (u s.succ) (w s):=by
 let e:Fin (2*r) ≃ Fin r × Fin 2:=
  {toFun:=fun t=>(⟨t.val / 2,by omega⟩,⟨t.val % 2,Nat.mod_lt _ two_pos⟩)
   invFun:=fun q=>⟨2*q.1.val+q.2.val,by omega⟩
   left_inv:=fun t=>Fin.ext (by dsimp;omega)
   right_inv:=fun q=>Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega)) }
 let g:Fin r × Fin 2->ℝ:=fun q=>
  if q.2.val=0 then X (u q.1.castSucc) (w q.1) else X (u q.1.succ) (w q.1)
 rw[Fintype.prod_equiv e _ g (fun t=>by
  dsimp[e,g,v4]
  split_ifs with h <;> rfl)]
 rw[Fintype.prod_prod_type];refine prod_congr rfl fun s _=>?_;rw[Fin.prod_univ_two];simp[g]
lemma v6 {M N:ℕ} (X:Matrix (Fin M) (Fin N) ℝ) (r:ℕ)
  (i0 ir:Fin M) :
  ((X*Xᴴ)^r) i0 ir=∑ u:Fin (r+1)->Fin M,∑ w:Fin r->Fin N,if u 0=i0/\u (Fin.last r)=ir then
     ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2
    else 0:=by
 induction r generalizing ir with
 | zero=>
  simp only[pow_zero,Matrix.one_apply,Nat.mul_zero,Finset.univ_eq_empty,prod_empty]
  have hu:(∑ u:Fin 1->Fin M,∑ _w:Fin 0->Fin N,if u 0=i0/\u (Fin.last 0)=ir then (1:ℝ) else 0)=∑ x:Fin M,if x=i0/\x=ir then (1:ℝ) else 0:=by
   let e1:(Fin 1->Fin M) ≃ Fin M:=
    { toFun:=fun f=>f 0,invFun:=fun x _=>x,left_inv:=fun f=>funext fun i=>by fin_cases i;rfl,right_inv:=fun _=>rfl }
   rw[Fintype.sum_equiv e1 _ (fun x=>if x=i0/\x=ir then (1:ℝ) else 0) (fun f=>by
    simp[e1,Fin.last])]
  rw[hu]
  by_cases h:i0=ir
  ·subst h;simp
  ·rw[if_neg h];symm
   refine sum_eq_zero fun x _=>?_;rw[if_neg];rintro ⟨rfl,rfl⟩;exact h rfl
 | succ r ih=>
  rw[pow_succ,Matrix.mul_apply];simp_rw[ih]
  have a4:∀ ik,(X*Xᴴ) ik ir=∑ j:Fin N,X ik j*X ir j:=fun ik=>by
   simp[Matrix.mul_apply]
  simp_rw[a4,sum_mul,mul_sum]
  have a5:(∑ u:Fin (r+2)->Fin M,∑ w:Fin (r+1)->Fin N,if u 0=i0/\u (Fin.last (r+1))=ir then
      ∏ t:Fin (2*(r+1)),X (v4 u w t).1 (v4 u w t).2 else 0)=
    ∑ u:Fin (r+1)->Fin M,∑ a:Fin M,∑ w:Fin r->Fin N,∑ b:Fin N,if Fin.snoc (α:=fun _=>Fin M) u a 0=i0/\Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=ir then
      ∏ t:Fin (2*(r+1)),X (v4 (Fin.snoc (α:=fun _=>Fin M) u a) (Fin.snoc (α:=fun _=>Fin N) w b) t).1
        (v4 (Fin.snoc (α:=fun _=>Fin M) u a) (Fin.snoc (α:=fun _=>Fin N) w b) t).2
     else 0:=by
   let eu:=y6 (Fin M) (r+1)
   let ew:=y6 (Fin N) r
   rw[Fintype.sum_equiv eu _ (fun p=>∑ w:Fin (r+1)->Fin N,if Fin.snoc (α:=fun _=>Fin M) p.1 p.2 0=i0/\Fin.snoc (α:=fun _=>Fin M) p.1 p.2 (Fin.last (r+1))=ir then
      ∏ t:Fin (2*(r+1)),X (v4 (Fin.snoc (α:=fun _=>Fin M) p.1 p.2) w t).1
       (v4 (Fin.snoc (α:=fun _=>Fin M) p.1 p.2) w t).2 else 0)
    (fun u=>by simp[eu,y6,Fin.snoc_init_self,Fin.init])]
   rw[Fintype.sum_prod_type];refine sum_congr rfl fun u _=>sum_congr rfl fun a _=>?_
   rw[Fintype.sum_equiv ew _ (fun q=>
     if Fin.snoc (α:=fun _=>Fin M) u a 0=i0/\Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=ir then
      ∏ t:Fin (2*(r+1)),X (v4 (Fin.snoc (α:=fun _=>Fin M) u a)
       (Fin.snoc (α:=fun _=>Fin N) q.1 q.2) t).1
       (v4 (Fin.snoc (α:=fun _=>Fin M) u a)
       (Fin.snoc (α:=fun _=>Fin N) q.1 q.2) t).2 else 0)
    (fun w=>by simp[ew,y6,Fin.snoc_init_self])]
   exact Fintype.sum_prod_type _
  rw[a5]
  have a6:∀ (u:Fin (r+1)->Fin M) (a:Fin M) (w:Fin r->Fin N) (b:Fin N),(∏ t:Fin (2*(r+1)),X (v4 (Fin.snoc (α:=fun _=>Fin M) u a) (Fin.snoc (α:=fun _=>Fin N) w b) t).1
      (v4 (Fin.snoc (α:=fun _=>Fin M) u a) (Fin.snoc (α:=fun _=>Fin N) w b) t).2)=
    (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) b*X a b):=by
   intro u a w b;rw[v5,v5,Fin.prod_univ_castSucc];congr 1
   ·refine prod_congr rfl fun s _=>?_
    rw[<-Fin.castSucc_succ];simp only[Fin.snoc_castSucc]
   ·simp[Fin.snoc_castSucc,Fin.snoc_last]
  simp_rw[a6]
  have a7:∀ ik,(∑ u:Fin (r+1)->Fin M,∑ w:Fin r->Fin N,∑ j:Fin N,(if u 0=i0/\u (Fin.last r)=ik then
      ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0)*(X ik j*X ir j))=
    ∑ u:Fin (r+1)->Fin M,∑ w:Fin r->Fin N,∑ j:Fin N,if u (Fin.last r)=ik then
      if u 0=i0 then (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) j*X ir j) else 0
     else 0:=fun ik=>
   sum_congr rfl fun u _=>sum_congr rfl fun w _=>sum_congr rfl fun j _=>by
    by_cases h1:u (Fin.last r)=ik <;> by_cases h0:u 0=i0 <;> simp[h1,h0]
  simp_rw[a7];rw[sum_comm];refine sum_congr rfl fun u _=>?_;rw[sum_comm]
  have a8:(∑ w:Fin r->Fin N,∑ ik:Fin M,∑ j:Fin N,if u (Fin.last r)=ik then
      if u 0=i0 then (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) j*X ir j) else 0
     else 0)=
    ∑ w:Fin r->Fin N,∑ j:Fin N,if u 0=i0 then (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) j*X ir j) else 0:=by
   refine sum_congr rfl fun w _=>?_;rw[sum_comm];simp
  rw[a8]
  have a9:(∑ a:Fin M,∑ w:Fin r->Fin N,∑ b:Fin N,if Fin.snoc (α:=fun _=>Fin M) u a 0=i0/\Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=ir then
      (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) b*X a b) else 0)=
    ∑ w:Fin r->Fin N,∑ b:Fin N,if u 0=i0 then (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) b*X ir b) else 0:=by
   have b4:∀ a:Fin M,(Fin.snoc (α:=fun _=>Fin M) u a 0=i0/\Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=ir)↔(a=ir/\u 0=i0):=fun a=>by
    have h0:Fin.snoc (α:=fun _=>Fin M) u a 0=u 0:=by simp
    have hl:Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=a:=by simp[Fin.snoc_last]
    rw[h0,hl,and_comm]
   have b5:∀ a:Fin M,(∑ w:Fin r->Fin N,∑ b:Fin N,if Fin.snoc (α:=fun _=>Fin M) u a 0=i0/\Fin.snoc (α:=fun _=>Fin M) u a (Fin.last (r+1))=ir then
       (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) b*X a b) else 0)=
     if a=ir then ∑ w:Fin r->Fin N,∑ b:Fin N,if u 0=i0 then (∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2)*(X (u (Fin.last r)) b*X ir b) else 0
     else 0:=fun a=>by
    by_cases ha:a=ir
    ·subst ha;rw[if_pos rfl]
     refine sum_congr rfl fun w _=>sum_congr rfl fun b _=>?_;simp
    ·rw[if_neg ha]
     refine sum_eq_zero fun w _=>sum_eq_zero fun b _=>?_;rw[if_neg (by rw[b4];exact fun h=>ha h.1)]
   simp_rw[b5];simp
  exact a9.symm
lemma v7 {M N:ℕ} (X:Matrix (Fin M) (Fin N) ℝ) (r:ℕ) :
  ((X*Xᴴ)^r).trace=∑ u:Fin (r+1)->Fin M,∑ w:Fin r->Fin N,if u 0=u (Fin.last r) then ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0:=by
 rw[Matrix.trace];simp_rw[Matrix.diag_apply,v6];rw[sum_comm];refine sum_congr rfl fun u _=>?_;rw[sum_comm];refine sum_congr rfl fun w _=>?_
 have h1:∀ i:Fin M,(if u 0=i/\u (Fin.last r)=i then
   ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0)=
   if i=u 0 then (if u 0=u (Fin.last r) then
    ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0) else 0:=fun i=>by
  by_cases hi:i=u 0
  ·subst hi;by_cases h2:u 0=u (Fin.last r)
   ·rw[if_pos ⟨rfl,h2.symm⟩,if_pos rfl,if_pos h2]
   ·rw[if_neg (fun h=>h2 h.2.symm),if_pos rfl,if_neg h2]
  ·rw[if_neg hi,if_neg (fun h=>hi h.1.symm)]
 simp_rw[h1];simp
lemma v8 {M N:ℕ} (X:Matrix (Fin M) (Fin N) ℝ) (r:ℕ) :
  (∑ i0:Fin M,∑ ir:Fin M,((X*Xᴴ)^r) i0 ir)=∑ u:Fin (r+1)->Fin M,∑ w:Fin r->Fin N,∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2:=by
 simp_rw[v6]
 have a4:∀ F:Fin M->Fin M->(Fin (r+1)->Fin M)->(Fin r->Fin N)->ℝ,(∑ i0,∑ ir,∑ u,∑ w,F i0 ir u w)=∑ u,∑ w,∑ i0,∑ ir,F i0 ir u w:=fun F=>by
  have h1:∀ G:Fin M->(Fin (r+1)->Fin M)->(Fin r->Fin N)->ℝ,(∑ x,∑ u,∑ w,G x u w)=∑ u,∑ w,∑ x,G x u w:=fun G=>by
   rw[sum_comm];exact sum_congr rfl fun u _=>sum_comm
  simp_rw[h1]
 rw[a4];refine sum_congr rfl fun u _=>sum_congr rfl fun w _=>?_
 have h1:∀ i0 ir:Fin M,(if u 0=i0/\u (Fin.last r)=ir then
   ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0)=
   if i0=u 0 then if ir=u (Fin.last r) then
    ∏ t:Fin (2*r),X (v4 u w t).1 (v4 u w t).2 else 0 else 0:=fun i0 ir=>by
  by_cases h1:i0=u 0 <;> by_cases h2:ir=u (Fin.last r) <;> simp[h1,h2,eq_comm]
 simp_rw[h1];simp
lemma v9 {m n:ℕ} (hn:0< n)
  (X:Matrix (Fin m) (Fin n) ℝ) (q:ℕ) :
  let y:Fin m->ℝ:=fun i=>(∑ j:Fin n,X i j)/(n:ℝ)
  dotProduct y (((X*Xᴴ)^q)*ᵥ y)=(∑ j0:Fin n,∑ j':Fin n,((Xᵀ*(Xᵀ)ᴴ)^(q+1)) j0 j')/(n:ℝ)^2:=by
 intro y
 have a4:∀ {a b:ℕ} (A:Matrix (Fin a) (Fin b) ℝ),Aᴴ=Aᵀ:=fun A=>by
  ext i j;simp[Matrix.conjTranspose_apply,Matrix.transpose_apply]
 have a5:Xᵀ*(X*Xᴴ)^q*X=(Xᵀ*(Xᵀ)ᴴ)^(q+1):=by
  induction q with
  | zero=>rw[pow_zero,Matrix.mul_one,pow_one,a4,Matrix.transpose_transpose]
  | succ q ih=>
   rw[pow_succ,pow_succ,<-ih,a4 X,a4 Xᵀ,Matrix.transpose_transpose];simp only[Matrix.mul_assoc]
 let a6:Fin n->ℝ:=fun _=>1
 have hy:y=((n:ℝ)⁻¹) • (X*ᵥ a6):=by
  funext i;simp[y,a6,Matrix.mulVec,dotProduct,div_eq_inv_mul]
 rw[hy,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
 have a7:dotProduct (X*ᵥ a6) (((X*Xᴴ)^q)*ᵥ (X*ᵥ a6))=∑ j0:Fin n,∑ j':Fin n,((Xᵀ*(Xᵀ)ᴴ)^(q+1)) j0 j':=by
  rw[Matrix.mulVec_mulVec,dotProduct_comm,Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,Matrix.mulVec_mulVec,<-Matrix.mul_assoc,a5]
  simp only[dotProduct,Matrix.mulVec,a6,mul_one]
 rw[a7];field_simp[(Nat.cast_pos.mpr hn).ne']
lemma va {m n L:ℕ} (p:ℝ)
  (f:Fin L->Fin m × Fin n) (h2:∀ i j,zu f i j=0\/zu f i j=2) :
  z4 p (fun a=>∏ t:Fin L,z5 p a (f t).1 (f t).2)=(p*(1 - p))^(univ.image f).card:=by
 rw[zw,<-Fintype.prod_prod_type (f:=fun x:Fin m × Fin n=>z6 p (zu f x.1 x.2))]
 let S:=univ.image f
 have a4:(∏ x:Fin m × Fin n,z6 p (zu f x.1 x.2))=∏ x∈S,z6 p (zu f x.1 x.2):=by
  symm
  refine prod_subset (Finset.subset_univ S) fun x _ hx=>?_
  have h0:zu f x.1 x.2=0:=by
   unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t _ hft;exact hx (mem_image.mpr ⟨t,mem_univ t,hft⟩)
  rw[h0,zp]
 rw[a4]
 have a5:∀ x∈S,z6 p (zu f x.1 x.2)=p*(1 - p):=fun x hx=>by
  rcases mem_image.mp hx with ⟨t,_,hft⟩
  have a6:0< zu f x.1 x.2:=
   card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ t,hft⟩⟩
  rcases h2 x.1 x.2 with h0 | h2'
  ·omega
  ·rw[h2',zr]
 rw[prod_congr rfl a5,prod_const]
lemma vb {m n L1 L2:ℕ} (p:ℝ)
  (f1:Fin L1->Fin m × Fin n) (f2:Fin L2->Fin m × Fin n)
  (hdisj:Disjoint (univ.image f1) (univ.image f2)) :
  z4 p (fun a=>(∏ t:Fin L1,z5 p a (f1 t).1 (f1 t).2)*(∏ t:Fin L2,z5 p a (f2 t).1 (f2 t).2))=z4 p (fun a=>∏ t:Fin L1,z5 p a (f1 t).1 (f1 t).2)*z4 p (fun a=>∏ t:Fin L2,z5 p a (f2 t).1 (f2 t).2):=by
 let f:Fin (L1+L2)->Fin m × Fin n:=Fin.append f1 f2
 have a4:∀ a:Sample m n,(∏ t:Fin L1,z5 p a (f1 t).1 (f1 t).2)*(∏ t:Fin L2,z5 p a (f2 t).1 (f2 t).2)=∏ t:Fin (L1+L2),z5 p a (f t).1 (f t).2:=fun a=>by
  rw[Fin.prod_univ_add];congr 1
  ·refine prod_congr rfl fun t _=>?_;simp[f,Fin.append_left]
  ·refine prod_congr rfl fun t _=>?_;simp[f,Fin.append_right]
 simp_rw[a4,zw];rw[<-prod_mul_distrib];refine prod_congr rfl fun i _=>?_;rw[<-prod_mul_distrib];refine prod_congr rfl fun j _=>?_
 have a5:zu f i j=zu f1 i j+zu f2 i j:=by
  unfold zu
  have a6:∀ (L:ℕ) (g:Fin L->Fin m × Fin n),(univ.filter fun t:Fin L=>g t=(i,j)).card=∑ t:Fin L,if g t=(i,j) then 1 else 0:=fun L g=>by simp[sum_boole]
  rw[a6,a6,a6,Fin.sum_univ_add];congr 1
  ·refine sum_congr rfl fun t _=>?_;simp[f,Fin.append_left]
  ·refine sum_congr rfl fun t _=>?_;simp[f,Fin.append_right]
 rw[a5]
 by_cases h1:(i,j)∈univ.image f1
 ·have h2:(i,j) ∉ univ.image f2:=Finset.disjoint_left.mp hdisj h1
  have h0:zu f2 i j=0:=by
   unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t _ hft;exact h2 (mem_image.mpr ⟨t,mem_univ t,hft⟩)
  rw[h0,add_zero,zp,mul_one]
 ·have h0:zu f1 i j=0:=by
   unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t _ hft;exact h1 (mem_image.mpr ⟨t,mem_univ t,hft⟩)
  rw[h0,zero_add,zp,one_mul]
lemma vc {m n:ℕ} (p:ℝ) (P:Sample n m->Prop) :
  eventProb p (fun a:Sample m n=>P aᵀ)=eventProb p P:=by
 classical
 rw[z8,z8]
 let e:Sample m n ≃ Sample n m:=
  { toFun:=Matrix.transpose,invFun:=Matrix.transpose,left_inv:=Matrix.transpose_transpose,right_inv:=Matrix.transpose_transpose }
 refine Fintype.sum_equiv e _ _ fun a=>?_
 have hw:z3 p a=z3 p aᵀ:=by
  unfold z3;rw[Finset.prod_comm];rfl
 simp[e,hw]
lemma vd {a b M N V:ℕ} (hM:1<=M) (_hN:1<=N) :
  (univ.filter fun p:(Fin a->Fin M) × (Fin b->Fin N)=>
   (univ.image p.1).card+(univ.image p.2).card<=V).card<=
  (V+1)^(a+b)*(max M N)^V:=by
 classical
 let S:=univ.filter fun p:(Fin a->Fin M) × (Fin b->Fin N)=>
  (univ.image p.1).card+(univ.image p.2).card<=V
 let a4:=(Fin a->Fin (V+1)) × (Fin b->Fin (V+1)) × (Fin V->Fin (max M N))
 have a5:0< max M N:=lt_of_lt_of_le (by omega) (le_max_left M N)
 let a6:S->a4:=fun ⟨⟨u,w⟩,hp⟩=>
  let hu:=univ.image u
  let hw:=univ.image w
  let a7:hu.card+hw.card<=V:=(mem_filter.mp hp).2
  let eu:=hu.orderEmbOfFin rfl
  let ew:=hw.orderEmbOfFin rfl
  let a8:Fin V->Fin (max M N):=fun t=>
   if h1:t.val< hu.card then ⟨(eu ⟨t.val,h1⟩).val,lt_of_lt_of_le (eu ⟨t.val,h1⟩).isLt (le_max_left _ _)⟩
   else if h2:t.val - hu.card< hw.card then
    ⟨(ew ⟨t.val - hu.card,h2⟩).val,lt_of_lt_of_le (ew ⟨t.val - hu.card,h2⟩).isLt (le_max_right _ _)⟩
   else ⟨0,a5⟩
  let i1:Fin a->Fin (V+1):=fun s=>
   let j:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin hu rfl) (u s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   ⟨j.val,by omega⟩
  let i2:Fin b->Fin (V+1):=fun s=>
   let j:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin hw rfl) (w s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   ⟨hu.card+j.val,by omega⟩
  (i1,i2,a8)
 have a9:Function.Injective a6:=by
  rintro ⟨⟨u1,w1⟩,hp1⟩ ⟨⟨u2,w2⟩,hp2⟩ heq
  have h1:=congrArg Prod.fst heq;have h2:=congrArg (fun x=>x.2.1) heq;have h3:=congrArg (fun x=>x.2.2) heq;have b4:(univ.image u1).card+(univ.image w1).card<=V:=(mem_filter.mp hp1).2;have b5:(univ.image u2).card+(univ.image w2).card<=V:=(mem_filter.mp hp2).2;apply Subtype.ext;apply Prod.ext
  ·funext s
   have b6:=Classical.choose_spec ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image u1) rfl) (u1 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   have b7:=Classical.choose_spec ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image u2) rfl) (u2 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   set j1:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image u1) rfl) (u1 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   set j2:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image u2) rfl) (u2 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   have b8:j1.val=j2.val:=congrArg Fin.val (congrFun h1 s);have b9:=congrArg Fin.val (congrFun h3 ⟨j1.val,by omega⟩);dsimp[a6] at b9;rw[dif_pos j1.isLt,dif_pos (by omega:j1.val< (univ.image u2).card)] at b9;have c4:(⟨j1.val,by omega⟩:Fin (univ.image u2).card)=j2:=Fin.ext b8;rw[c4] at b9;exact Fin.ext (by dsimp only;rw[<-b6,<-b7];exact b9)
  ·funext s
   have b6:=Classical.choose_spec ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image w1) rfl) (w1 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   have b7:=Classical.choose_spec ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image w2) rfl) (w2 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   set j1:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image w1) rfl) (w1 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   set j2:=Classical.choose ((Set.ext_iff.mp (range_orderEmbOfFin (univ.image w2) rfl) (w2 s)).mpr
    (Finset.mem_coe.mpr (mem_image.mpr ⟨s,mem_univ s,rfl⟩)))
   have b8:(univ.image u1).card+j1.val=(univ.image u2).card+j2.val:=
    congrArg Fin.val (congrFun h2 s)
   have b9:=congrArg Fin.val (congrFun h3 ⟨(univ.image u1).card+j1.val,by omega⟩);dsimp[a6] at b9
   rw[dif_neg (by omega),dif_pos (by omega),dif_neg (by omega:¬ (univ.image u1).card+j1.val< (univ.image u2).card),dif_pos (by omega)] at b9
   have c5:(⟨(univ.image u1).card+j1.val - (univ.image u1).card,by omega⟩ :
     Fin (univ.image w1).card)=j1:=Fin.ext (by dsimp;omega)
   have c6:(⟨(univ.image u1).card+j1.val - (univ.image u2).card,by omega⟩ :
     Fin (univ.image w2).card)=j2:=Fin.ext (by dsimp;omega)
   rw[c5,c6] at b9;exact Fin.ext (by dsimp only;rw[<-b6,<-b7];exact b9)
 have a7:=Fintype.card_le_of_injective a6 a9;rw[Fintype.card_coe] at a7
 have c7:Fintype.card a4=(V+1)^(a+b)*(max M N)^V:=by
  simp only[a4,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add];ring
 exact a7.trans c7.le
lemma ve {M N:ℕ} (U:Finset (Fin M)) (W:Finset (Fin N))
  (E:Finset (Fin M × Fin N)) (hclosed:∀ e∈E,e.1∈U/\e.2∈W)
  (i:Fin M) (j:Fin N) (hconn:i∈U\/j∈W) :
  (insert i U).card+(insert j W).card+E.card<=U.card+W.card+(insert (i,j) E).card:=by
 classical
 by_cases hE:(i,j)∈E
 ·have hi:=(hclosed _ hE).1;have hj:=(hclosed _ hE).2
  rw[insert_eq_of_mem hi,insert_eq_of_mem hj,insert_eq_of_mem hE]
 ·rw[card_insert_of_notMem hE]
  rcases hconn with hi | hj
  ·rw[insert_eq_of_mem hi]
   have:=card_insert_le j W;omega
  ·rw[insert_eq_of_mem hj]
   have:=card_insert_le i U;omega
lemma vf {M N r:ℕ} (u:Fin (r+1)->Fin M) (w:Fin r->Fin N) :
  ∀ t ≤ 2*r,
   let Ut:=(univ.filter fun s:Fin (r+1)=>2*s.val<=t).image u
   let Wt:=(univ.filter fun s:Fin r=>2*s.val+1<=t).image w
   let Et:=(univ.filter fun s:Fin (2*r)=>s.val< t).image (v4 u w)
   (Ut.card+Wt.card<=Et.card+1)/\
   (∀ e∈Et,e.1∈Ut/\e.2∈Wt)/\
   (∀ t',t<=t'->t'<=2*r->
    let a4:=(univ.filter fun s:Fin (r+1)=>2*s.val<=t').image u
    let a5:=(univ.filter fun s:Fin r=>2*s.val+1<=t').image w
    let a6:=(univ.filter fun s:Fin (2*r)=>s.val< t').image (v4 u w)
    a4.card+a5.card+Et.card<=Ut.card+Wt.card+a6.card):=by
 classical
 let Uf:ℕ->Finset (Fin M):=fun t=>(univ.filter fun s:Fin (r+1)=>2*s.val<=t).image u
 let Wf:ℕ->Finset (Fin N):=fun t=>(univ.filter fun s:Fin r=>2*s.val+1<=t).image w
 let Ef:ℕ->Finset (Fin M × Fin N):=fun t=>(univ.filter fun s:Fin (2*r)=>s.val< t).image (v4 u w)
 have a7:∀ t ≤ 2*r,∀ e∈Ef t,e.1∈Uf t/\e.2∈Wf t:=fun t _ e he=>by
  rcases mem_image.mp he with ⟨s,hs,rfl⟩;have a8:s.val< t:=(mem_filter.mp hs).2;dsimp[v4];split_ifs with hp
  ·exact ⟨mem_image.mpr ⟨⟨s.val / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩,mem_image.mpr ⟨⟨s.val / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩⟩
  ·exact ⟨mem_image.mpr ⟨⟨s.val / 2+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩,mem_image.mpr ⟨⟨s.val / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩⟩
 have a9:∀ t (ht:t< 2*r),Uf (t+1)=insert (v4 u w ⟨t,ht⟩).1 (Uf t)/\Wf (t+1)=insert (v4 u w ⟨t,ht⟩).2 (Wf t)/\Ef (t+1)=insert (v4 u w ⟨t,ht⟩) (Ef t)/\((v4 u w ⟨t,ht⟩).1∈Uf t\/(v4 u w ⟨t,ht⟩).2∈Wf t):=by
  intro t ht
  have hE:Ef (t+1)=insert (v4 u w ⟨t,ht⟩) (Ef t):=by
   ext e;simp only[Ef,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];constructor
   ·rintro ⟨s,hs,rfl⟩
    by_cases hst:s.val=t
    ·exact Or.inl (congrArg (v4 u w) (Fin.ext hst))
    ·exact Or.inr ⟨s,by omega,rfl⟩
   ·rintro (rfl | ⟨s,hs,rfl⟩)
    ·exact ⟨⟨t,ht⟩,by dsimp;omega,rfl⟩
    ·exact ⟨s,by omega,rfl⟩
  by_cases hp:t % 2=0
  ·have b4:v4 u w ⟨t,ht⟩=(u ⟨t / 2,by omega⟩,w ⟨t / 2,by omega⟩):=by
    dsimp[v4];rw[if_pos hp]
   have hU:Uf (t+1)=Uf t:=by
    ext x;simp only[Uf,mem_image,mem_filter,mem_univ,true_and];exact ⟨fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩,fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩⟩
   have hW:Wf (t+1)=insert (w ⟨t / 2,by omega⟩) (Wf t):=by
    ext x;simp only[Wf,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];constructor
    ·rintro ⟨s,hs,rfl⟩
     by_cases hst:2*s.val+1=t+1
     ·exact Or.inl (congrArg w (Fin.ext (by dsimp;omega)))
     ·exact Or.inr ⟨s,by omega,rfl⟩
    ·rintro (rfl | ⟨s,hs,rfl⟩)
     ·exact ⟨⟨t / 2,by omega⟩,by dsimp;omega,rfl⟩
     ·exact ⟨s,by omega,rfl⟩
   have b5:u ⟨t / 2,by omega⟩∈Uf t:=
    mem_image.mpr ⟨⟨t / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
   rw[b4] at hE ⊢;exact ⟨by rw[hU,insert_eq_of_mem b5],hW,hE,Or.inl b5⟩
  ·have b4:v4 u w ⟨t,ht⟩=(u ⟨t / 2+1,by omega⟩,w ⟨t / 2,by omega⟩):=by
    dsimp[v4];rw[if_neg hp]
   have hW:Wf (t+1)=Wf t:=by
    ext x;simp only[Wf,mem_image,mem_filter,mem_univ,true_and];exact ⟨fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩,fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩⟩
   have hU:Uf (t+1)=insert (u ⟨t / 2+1,by omega⟩) (Uf t):=by
    ext x;simp only[Uf,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];constructor
    ·rintro ⟨s,hs,rfl⟩
     by_cases hst:2*s.val=t+1
     ·exact Or.inl (congrArg u (Fin.ext (by dsimp;omega)))
     ·exact Or.inr ⟨s,by omega,rfl⟩
    ·rintro (rfl | ⟨s,hs,rfl⟩)
     ·exact ⟨⟨t / 2+1,by omega⟩,by dsimp;omega,rfl⟩
     ·exact ⟨s,by omega,rfl⟩
   have b5:w ⟨t / 2,by omega⟩∈Wf t:=
    mem_image.mpr ⟨⟨t / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
   rw[b4] at hE ⊢;exact ⟨hU,by rw[hW,insert_eq_of_mem b5],hE,Or.inr b5⟩
 have b6:∀ t t',t<=t'->t'<=2*r->(Uf t').card+(Wf t').card+(Ef t).card<=(Uf t).card+(Wf t).card+(Ef t').card:=by
  intro t t' hle h2r
  induction t' with
  | zero=>
   have b7:t=0:=by omega
   subst b7;exact le_rfl
  | succ t' ih=>
   by_cases hlt:t<=t'
   ·have b8:=ih hlt (by omega)
    rcases a9 t' (by omega) with ⟨hU,hW,hE,hconn⟩;have hb:=ve (Uf t') (Wf t') (Ef t') (a7 t' (by omega)) _ _ hconn;rw[<-hU,<-hW,<-hE] at hb;omega
   ·have b9:t=t'+1:=by omega
    subst b9;exact le_rfl
 intro t ht;refine ⟨?_,a7 t ht,fun t' h1 h2=>b6 t t' h1 h2⟩;have h0:=b6 0 t (Nat.zero_le t) ht
 have c4:(Uf 0).card=1:=by
  have:Uf 0={u 0}:=by
   ext x;simp only[Uf,mem_image,mem_filter,mem_univ,true_and,Finset.mem_singleton]
   exact ⟨fun ⟨s,hs,hx⟩=>by rw[<-hx,show s=0 from Fin.ext (by dsimp;omega)],fun hx=>⟨0,by simp,hx.symm⟩⟩
  rw[this,card_singleton]
 have c5:(Wf 0).card=0:=by
  rw[card_eq_zero,image_eq_empty,filter_eq_empty_iff];intro s _;omega
 have c6:(Ef 0).card=0:=by
  rw[card_eq_zero,image_eq_empty,filter_eq_empty_iff];intro s _;omega
 dsimp only[Uf,Wf,Ef] at h0 c4 c5 c6;omega
lemma vg {M N r:ℕ} (u:Fin (r+1)->Fin M) (w:Fin r->Fin N) :
  (univ.image u).card+(univ.image w).card<=(univ.image (v4 u w)).card+1:=by
 have h:=(vf u w (2*r) le_rfl).1
 have hU:(univ.filter fun s:Fin (r+1)=>2*s.val<=2*r)=univ:=by
  ext s;simp;omega
 have hW:(univ.filter fun s:Fin r=>2*s.val+1<=2*r)=univ:=by
  ext s;simp
 have hE:(univ.filter fun s:Fin (2*r)=>s.val< 2*r)=univ:=by
  ext s;simp
 rwa[hU,hW,hE] at h
lemma vh {M N r:ℕ}
  (u1:Fin (r+1)->Fin M) (w1:Fin r->Fin N)
  (u2:Fin (r+1)->Fin M) (w2:Fin r->Fin N)
  (hshare:¬ Disjoint (univ.image (v4 u1 w1)) (univ.image (v4 u2 w2))) :
  ((univ.image u1∪univ.image u2).card+(univ.image w1∪univ.image w2).card)<=
  (univ.image (v4 u1 w1)∪univ.image (v4 u2 w2)).card+1:=by
 classical
 rw[Finset.not_disjoint_iff] at hshare;rcases hshare with ⟨e0,he0_1,he0_2⟩;rcases mem_image.mp he0_2 with ⟨t0,_,hte0⟩
 let U1:=univ.image u1
 let W1:=univ.image w1
 let E1:=univ.image (v4 u1 w1)
 have a4:∀ e∈E1,e.1∈U1/\e.2∈W1:=fun e he=>by
  rcases mem_image.mp he with ⟨s,_,rfl⟩;dsimp[v4];split_ifs
  ·exact ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  ·exact ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
 have a5:∀ (a b:ℕ),a<=t0.val->t0.val< b->b<=2*r->
   let a6:=U1∪(univ.filter fun s:Fin (r+1)=>a<=2*s.val/\2*s.val<=b).image u2
   let a7:=W1∪(univ.filter fun s:Fin r=>a<=2*s.val+1/\2*s.val+1<=b).image w2
   let a8:=E1∪(univ.filter fun s:Fin (2*r)=>a<=s.val/\s.val< b).image (v4 u2 w2)
   a6.card+a7.card<=a8.card+1/\∀ e∈a8,e.1∈a6/\e.2∈a7:=by
  intro a b ha hb h2r
  have a9:∀ d,t0.val+1+d<=2*r->
    let Ub:=U1∪(univ.filter fun s:Fin (r+1)=>t0.val<=2*s.val/\2*s.val<=t0.val+1+d).image u2
    let Wb:=W1∪(univ.filter fun s:Fin r=>t0.val<=2*s.val+1/\2*s.val+1<=t0.val+1+d).image w2
    let Eb:=E1∪(univ.filter fun s:Fin (2*r)=>t0.val<=s.val/\s.val< t0.val+1+d).image (v4 u2 w2)
    Ub.card+Wb.card<=Eb.card+1/\∀ e∈Eb,e.1∈Ub/\e.2∈Wb:=by
   intro d
   induction d with
   | zero=>
    intro _
    have b4:U1∪(univ.filter fun s:Fin (r+1)=>t0.val<=2*s.val/\2*s.val<=t0.val+1).image u2=U1:=by
     refine Finset.union_eq_left.mpr fun x hx=>?_;rcases mem_image.mp hx with ⟨s,hs,rfl⟩;have b5:=(mem_filter.mp hs).2;have b6:e0.1∈U1:=(a4 e0 he0_1).1;rw[<-hte0] at b6;dsimp[v4] at b6;split_ifs at b6 with hp
     ·have b7:s=⟨t0.val / 2,by omega⟩:=Fin.ext (by dsimp;omega)
      rwa[b7]
     ·have b7:s=⟨t0.val / 2+1,by omega⟩:=Fin.ext (by dsimp;omega)
      rwa[b7]
    have b8:W1∪(univ.filter fun s:Fin r=>t0.val<=2*s.val+1/\2*s.val+1<=t0.val+1).image w2=W1:=by
     refine Finset.union_eq_left.mpr fun x hx=>?_;rcases mem_image.mp hx with ⟨s,hs,rfl⟩;have b5:=(mem_filter.mp hs).2;have b9:e0.2∈W1:=(a4 e0 he0_1).2;rw[<-hte0] at b9;dsimp[v4] at b9;split_ifs at b9 with hp
     ·have b7:s=⟨t0.val / 2,by omega⟩:=Fin.ext (by dsimp;omega)
      rwa[b7]
     ·have b7:s=⟨t0.val / 2,by omega⟩:=Fin.ext (by dsimp;omega)
      rwa[b7]
    have c4:E1∪(univ.filter fun s:Fin (2*r)=>t0.val<=s.val/\s.val< t0.val+1).image (v4 u2 w2)=E1:=by
     refine Finset.union_eq_left.mpr fun e he=>?_;rcases mem_image.mp he with ⟨s,hs,rfl⟩;have b5:=(mem_filter.mp hs).2;have b7:s=t0:=Fin.ext (by omega);rw[b7,hte0];exact he0_1
    rw[b4,b8,c4];exact ⟨vg u1 w1,a4⟩
   | succ d ih=>
    intro hd;rcases ih (by omega) with ⟨hcard,hcl⟩
    let t:=t0.val+1+d
    have ht:t< 2*r:=by omega
    let Ub:=U1∪(univ.filter fun s:Fin (r+1)=>t0.val<=2*s.val/\2*s.val<=t).image u2
    let Wb:=W1∪(univ.filter fun s:Fin r=>t0.val<=2*s.val+1/\2*s.val+1<=t).image w2
    let Eb:=E1∪(univ.filter fun s:Fin (2*r)=>t0.val<=s.val/\s.val< t).image (v4 u2 w2)
    have c5:(v4 u2 w2 ⟨t,ht⟩).1∈Ub\/(v4 u2 w2 ⟨t,ht⟩).2∈Wb:=by
     dsimp[v4];split_ifs with hp
     ·exact Or.inl (Finset.mem_union_right _ (mem_image.mpr ⟨⟨t / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,by dsimp;omega⟩,rfl⟩))
     ·exact Or.inr (Finset.mem_union_right _ (mem_image.mpr ⟨⟨t / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,by dsimp;omega⟩,rfl⟩))
    have c6:U1∪(univ.filter fun s:Fin (r+1)=>t0.val<=2*s.val/\2*s.val<=t+1).image u2=insert (v4 u2 w2 ⟨t,ht⟩).1 Ub:=by
     ext x;simp only[Ub,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];dsimp[v4];split_ifs with hp
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·exact Or.inr (Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·by_cases hst:2*s.val=t+1
        ·exact Or.inl (congrArg u2 (Fin.ext (by dsimp;omega)))
        ·exact Or.inr (Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2+1,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩
    have c7:W1∪(univ.filter fun s:Fin r=>t0.val<=2*s.val+1/\2*s.val+1<=t+1).image w2=insert (v4 u2 w2 ⟨t,ht⟩).2 Wb:=by
     ext x;simp only[Wb,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];dsimp[v4];split_ifs with hp
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·by_cases hst:2*s.val+1=t+1
        ·exact Or.inl (congrArg w2 (Fin.ext (by dsimp;omega)))
        ·exact Or.inr (Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·exact Or.inr (Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩
    have c8:E1∪(univ.filter fun s:Fin (2*r)=>t0.val<=s.val/\s.val< t+1).image (v4 u2 w2)=insert (v4 u2 w2 ⟨t,ht⟩) Eb:=by
     ext e;simp only[Eb,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];constructor
     ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
      ·exact Or.inr (Or.inl h)
      ·by_cases hst:s.val=t
       ·exact Or.inl (congrArg (v4 u2 w2) (Fin.ext hst))
       ·exact Or.inr (Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩)
     ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
      ·exact Or.inr ⟨⟨t,ht⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
      ·exact Or.inl h
      ·exact Or.inr ⟨s,⟨h1,by omega⟩,rfl⟩
    have c9:=ve Ub Wb Eb hcl _ _ c5;rw[Prod.mk.eta] at c9;have d0:Ub.card+Wb.card<=Eb.card+1:=hcard
    have d1:∀ e∈insert (v4 u2 w2 ⟨t,ht⟩) Eb,e.1∈insert (v4 u2 w2 ⟨t,ht⟩).1 Ub/\e.2∈insert (v4 u2 w2 ⟨t,ht⟩).2 Wb:=fun e he=>by
     rcases Finset.mem_insert.mp he with rfl | he'
     ·exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩
     ·exact ⟨Finset.mem_insert_of_mem (hcl e he').1,Finset.mem_insert_of_mem (hcl e he').2⟩
    have d2:t0.val+1+(d+1)=t+1:=by omega
    rw[d2,c6,c7,c8];exact ⟨by omega,d1⟩
  have d3:∀ k,k<=t0.val->
    let Ua:=U1∪(univ.filter fun s:Fin (r+1)=>t0.val - k<=2*s.val/\2*s.val<=b).image u2
    let Wa:=W1∪(univ.filter fun s:Fin r=>t0.val - k<=2*s.val+1/\2*s.val+1<=b).image w2
    let Ea:=E1∪(univ.filter fun s:Fin (2*r)=>t0.val - k<=s.val/\s.val< b).image (v4 u2 w2)
    Ua.card+Wa.card<=Ea.card+1/\∀ e∈Ea,e.1∈Ua/\e.2∈Wa:=by
   intro k
   induction k with
   | zero=>
    intro _;have h:=a9 (b - (t0.val+1)) (by omega)
    have d4:t0.val+1+(b - (t0.val+1))=b:=by omega
    simpa[d4] using h
   | succ k ih=>
    intro hk;rcases ih (by omega) with ⟨hcard,hcl⟩
    let t:=t0.val - (k+1)
    have ht:t< 2*r:=by omega
    let Ua:=U1∪(univ.filter fun s:Fin (r+1)=>t+1<=2*s.val/\2*s.val<=b).image u2
    let Wa:=W1∪(univ.filter fun s:Fin r=>t+1<=2*s.val+1/\2*s.val+1<=b).image w2
    let Ea:=E1∪(univ.filter fun s:Fin (2*r)=>t+1<=s.val/\s.val< b).image (v4 u2 w2)
    have d5:t0.val - k=t+1:=by omega
    rw[d5] at hcard hcl
    have c5:(v4 u2 w2 ⟨t,ht⟩).1∈Ua\/(v4 u2 w2 ⟨t,ht⟩).2∈Wa:=by
     dsimp[v4];split_ifs with hp
     ·exact Or.inr (Finset.mem_union_right _ (mem_image.mpr ⟨⟨t / 2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,by dsimp;omega⟩,rfl⟩))
     ·exact Or.inl (Finset.mem_union_right _ (mem_image.mpr ⟨⟨t / 2+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,by dsimp;omega⟩,rfl⟩))
    have c6:U1∪(univ.filter fun s:Fin (r+1)=>t<=2*s.val/\2*s.val<=b).image u2=insert (v4 u2 w2 ⟨t,ht⟩).1 Ua:=by
     ext x;simp only[Ua,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];dsimp[v4];split_ifs with hp
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·by_cases hst:2*s.val=t
        ·exact Or.inl (congrArg u2 (Fin.ext (by dsimp;omega)))
        ·exact Or.inr (Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·exact Or.inr (Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2+1,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩
    have c7:W1∪(univ.filter fun s:Fin r=>t<=2*s.val+1/\2*s.val+1<=b).image w2=insert (v4 u2 w2 ⟨t,ht⟩).2 Wa:=by
     ext x;simp only[Wa,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];dsimp[v4];split_ifs with hp
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·exact Or.inr (Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩
     ·constructor
      ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr (Or.inl h)
       ·by_cases hst:2*s.val+1=t
        ·exact Or.inl (congrArg w2 (Fin.ext (by dsimp;omega)))
        ·exact Or.inr (Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩)
      ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
       ·exact Or.inr ⟨⟨t / 2,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
       ·exact Or.inl h
       ·exact Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩
    have c8:E1∪(univ.filter fun s:Fin (2*r)=>t<=s.val/\s.val< b).image (v4 u2 w2)=insert (v4 u2 w2 ⟨t,ht⟩) Ea:=by
     ext e;simp only[Ea,mem_union,mem_image,mem_filter,mem_univ,true_and,Finset.mem_insert];constructor
     ·rintro (h | ⟨s,⟨h1,h2⟩,rfl⟩)
      ·exact Or.inr (Or.inl h)
      ·by_cases hst:s.val=t
       ·exact Or.inl (congrArg (v4 u2 w2) (Fin.ext hst))
       ·exact Or.inr (Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩)
     ·rintro (rfl | h | ⟨s,⟨h1,h2⟩,rfl⟩)
      ·exact Or.inr ⟨⟨t,ht⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩
      ·exact Or.inl h
      ·exact Or.inr ⟨s,⟨by omega,h2⟩,rfl⟩
    have c9:=ve Ua Wa Ea hcl _ _ c5;rw[Prod.mk.eta] at c9;have d0:Ua.card+Wa.card<=Ea.card+1:=hcard
    have d1:∀ e∈insert (v4 u2 w2 ⟨t,ht⟩) Ea,e.1∈insert (v4 u2 w2 ⟨t,ht⟩).1 Ua/\e.2∈insert (v4 u2 w2 ⟨t,ht⟩).2 Wa:=fun e he=>by
     rcases Finset.mem_insert.mp he with rfl | he'
     ·exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩
     ·exact ⟨Finset.mem_insert_of_mem (hcl e he').1,Finset.mem_insert_of_mem (hcl e he').2⟩
    change (U1∪(univ.filter fun s:Fin (r+1)=>t<=2*s.val/\2*s.val<=b).image u2).card+_ <=_ /\_;rw[c6,c7,c8];exact ⟨by omega,d1⟩
  have h:=d3 (t0.val - a) (by omega)
  have d4:t0.val - (t0.val - a)=a:=by omega
  simpa[d4] using h
 have h:=(a5 0 (2*r) (Nat.zero_le _) t0.isLt le_rfl).1
 have hU:(univ.filter fun s:Fin (r+1)=>0<=2*s.val/\2*s.val<=2*r)=univ:=by
  ext s;simp;omega
 have hW:(univ.filter fun s:Fin r=>0<=2*s.val+1/\2*s.val+1<=2*r)=univ:=by
  ext s;simp
 have hE:(univ.filter fun s:Fin (2*r)=>0<=s.val/\s.val< 2*r)=univ:=by
  ext s;simp
 rwa[hU,hW,hE] at h
lemma vk {A B L:ℕ} (f:Fin (2*L)->Fin A × Fin B)
  (hno1:∀ x y,zu f x y≠1):(univ.image f).card<=L:=by
 classical
 let E:=univ.image f
 have a4:∑ e∈E,zu f e.1 e.2=2*L:=by
  unfold zu;rw[<-card_biUnion]
  ·have:E.biUnion (fun e=>univ.filter fun t:Fin (2*L)=>f t=(e.1,e.2))=univ:=by
    ext t;simp only[mem_biUnion,mem_filter,mem_univ,true_and,iff_true];exact ⟨f t,mem_image.mpr ⟨t,mem_univ _,rfl⟩,rfl⟩
   rw[this];simp
  ·intro e1 _ e2 _ hne;change Disjoint _ _;rw[Finset.disjoint_left]
   intro t h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
 have a5:∀ e∈E,2<=zu f e.1 e.2:=fun e he=>by
  rcases mem_image.mp he with ⟨t,_,rfl⟩;have a6:0< zu f (f t).1 (f t).2:=card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have:=hno1 (f t).1 (f t).2;omega
 have h1:2*E.card<=2*L:=by
  calc 2*E.card=∑ _e∈E,2:=by rw[sum_const,smul_eq_mul];ring
    _ <=∑ e∈E,zu f e.1 e.2:=sum_le_sum a5
    _ =2*L:=a4
 dsimp only[E] at h1;omega
abbrev vl {M N r:ℕ} (u:Fin (r+1)->Fin M) (w:Fin r->Fin N):Prop:=
 (univ.image u).card+(univ.image w).card=r+1/\∀ i j,zu (v4 u w) i j≠1
lemma vm {M N r:ℕ} {u:Fin (r+1)->Fin M} {w:Fin r->Fin N}
  (ht:vl u w) :
  (univ.image (v4 u w)).card=r/\
  (∀ i j,zu (v4 u w) i j=0\/zu (v4 u w) i j=2)/\
  u 0=u (Fin.last r):=by
 classical
 rcases ht with ⟨hV,hno1⟩
 let E:=univ.image (v4 u w)
 have a4:∑ e∈E,zu (v4 u w) e.1 e.2=2*r:=by
  unfold zu;rw[<-card_biUnion]
  ·have a5:E.biUnion (fun e=>univ.filter fun t:Fin (2*r)=>v4 u w t=(e.1,e.2))=univ:=by
    ext t;simp only[mem_biUnion,mem_filter,mem_univ,true_and,iff_true];exact ⟨v4 u w t,mem_image.mpr ⟨t,mem_univ t,rfl⟩,rfl⟩
   rw[a5];simp
  ·intro e1 _ e2 _ b4;change Disjoint _ _;rw[Finset.disjoint_left]
   intro t h1 h2;have a6:=(mem_filter.mp h1).2;have a7:=(mem_filter.mp h2).2;exact b4 (Prod.ext (congrArg Prod.fst (a6.symm.trans a7)) (congrArg Prod.snd (a6.symm.trans a7)))
 have a8:∀ e∈E,2<=zu (v4 u w) e.1 e.2:=fun e he=>by
  rcases mem_image.mp he with ⟨t,_,rfl⟩
  have a9:0< zu (v4 u w) (v4 u w t).1 (v4 u w t).2:=
   card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ t,rfl⟩⟩
  have b4:=hno1 (v4 u w t).1 (v4 u w t).2;omega
 have b5:2*E.card<=2*r:=by
  calc 2*E.card=∑ _e∈E,2:=by rw[sum_const,smul_eq_mul];ring
    _ <=∑ e∈E,zu (v4 u w) e.1 e.2:=sum_le_sum a8
    _ =2*r:=a4
 have b6:r<=E.card:=by have:=vg u w;dsimp only[E];omega
 have b7:E.card=r:=by omega
 have b8:∀ e∈E,zu (v4 u w) e.1 e.2=2:=by
  intro e he
  by_contra hne2
  have b9:3<=zu (v4 u w) e.1 e.2:=by have:=a8 e he;omega
  have h1:2*E.card+1<=∑ e'∈E,zu (v4 u w) e'.1 e'.2:=by
   rw[<-add_sum_erase _ _ he]
   have c4:2*(E.erase e).card<=∑ e'∈E.erase e,zu (v4 u w) e'.1 e'.2:=by
    calc 2*(E.erase e).card=∑ _e'∈E.erase e,2:=by rw[sum_const,smul_eq_mul];ring
      _ <=_:=sum_le_sum fun e' he'=>a8 e' (mem_of_mem_erase he')
   have hc:=card_erase_add_one he;omega
  omega
 have c5:∀ i j,zu (v4 u w) i j=0\/zu (v4 u w) i j=2:=fun i j=>by
  by_cases hmem:(i,j)∈E
  ·exact Or.inr (b8 (i,j) hmem)
  ·left;unfold zu;rw[card_eq_zero,filter_eq_empty_iff]
   intro t _ hft;exact hmem (mem_image.mpr ⟨t,mem_univ t,hft⟩)
 refine ⟨b7,c5,?_⟩
 cases r with
 | zero=>rfl
 | succ r'=>
  have c6:Even (univ.filter fun t:Fin (2*(r'+1))=>(v4 u w t).1=u 0).card:=by
   have c7:(univ.filter fun t:Fin (2*(r'+1))=>(v4 u w t).1=u 0)=(univ:Finset (Fin N)).biUnion fun j=>
      univ.filter fun t:Fin (2*(r'+1))=>v4 u w t=(u 0,j):=by
    ext t;simp only[mem_filter,mem_univ,true_and,mem_biUnion];exact ⟨fun h=>⟨(v4 u w t).2,Prod.ext h rfl⟩,fun ⟨j,hj⟩=>congrArg Prod.fst hj⟩
   rw[c7,card_biUnion]
   ·refine even_sum _ fun j _=>?_
    rcases c5 (u 0) j with h0 | h2
    ·change Even (zu (v4 u w) (u 0) j);rw[h0];exact Even.zero
    ·change Even (zu (v4 u w) (u 0) j);rw[h2];exact ⟨1,rfl⟩
   ·intro j1 _ j2 _ b4;change Disjoint _ _;rw[Finset.disjoint_left]
    intro t h1 h2;exact b4 (congrArg Prod.snd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have c8:(univ.filter fun t:Fin (2*(r'+1))=>(v4 u w t).1=u 0).card=1+(if u (Fin.last (r'+1))=u 0 then 1 else 0)+2*(univ.filter fun s:Fin r'=>u ⟨s.val+1,by omega⟩=u 0).card:=by
   have c9:(univ.filter fun t:Fin (2*(r'+1))=>(v4 u w t).1=u 0).card=∑ t:Fin (2*(r'+1)),if (v4 u w t).1=u 0 then 1 else 0:=by simp[sum_boole]
   rw[c9]
   let e:Fin (2*(r'+1)) ≃ Fin (r'+1) × Fin 2:=
    {toFun:=fun t=>(⟨t.val / 2,by omega⟩,⟨t.val % 2,Nat.mod_lt _ two_pos⟩)
     invFun:=fun q=>⟨2*q.1.val+q.2.val,by omega⟩
     left_inv:=fun t=>Fin.ext (by dsimp;omega)
     right_inv:=fun q=>Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega)) }
   let g:Fin (r'+1) × Fin 2->ℕ:=fun q=>
    if q.2.val=0 then (if u q.1.castSucc=u 0 then 1 else 0)
    else (if u q.1.succ=u 0 then 1 else 0)
   rw[Fintype.sum_equiv e _ g (fun t=>by dsimp[e,g,v4];split_ifs <;> rfl)]
   rw[Fintype.sum_prod_type];simp_rw[Fin.sum_univ_two,g];simp only[Fin.val_zero,Fin.val_one,↓reduceIte,one_ne_zero];rw[sum_add_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc];simp only[Fin.castSucc_zero,↓reduceIte,Fin.succ_last]
   have d0:(∑ x:Fin r',if u x.succ.castSucc=u 0 then 1 else 0)=(univ.filter fun s:Fin r'=>u ⟨s.val+1,by omega⟩=u 0).card:=by
    simp only[sum_boole,Nat.cast_id];rfl
   have d1:(∑ x:Fin r',if u x.castSucc.succ=u 0 then 1 else 0)=(univ.filter fun s:Fin r'=>u ⟨s.val+1,by omega⟩=u 0).card:=by
    simp only[sum_boole,Nat.cast_id];rfl
   have d2:(if u (Fin.last r'.succ)=u 0 then (1:ℕ) else 0)=(if u (Fin.last (r'+1))=u 0 then 1 else 0):=rfl
   rw[d0,d1,d2];omega
  rw[c8] at c6
  by_contra b4
  rw[if_neg (Ne.symm b4)] at c6;rcases c6 with ⟨k,hk⟩;omega
def vn (r M N:ℕ):ℕ:=by
 classical
 exact (univ.filter fun p:(Fin (r+1)->Fin M) × (Fin r->Fin N)=>vl p.1 p.2).card
lemma vo {q M N k:ℕ} (hkq:k< q+1)
  {u:Fin (q+2)->Fin M} {w:Fin (q+1)->Fin N}
  (ht:vl u w) (huk1:u ⟨k+1,by omega⟩=u 0)
  (hmin_ne:∀ a (_:1<=a) (_:a<=k),u ⟨a,by omega⟩≠u 0) :
  vl (fun a:Fin (k+1)=>w ⟨a.val,by omega⟩) (fun a:Fin k=>u ⟨a.val+1,by omega⟩)/\
  vl (fun a:Fin (q - k+1)=>u ⟨k+1+a.val,by omega⟩) (fun a:Fin (q - k)=>w ⟨k+1+a.val,by omega⟩):=by
 classical
 rcases vm ht with ⟨hE_eq,h02,hcl⟩
 have a4:∀ t ≤ 2*(q+1),((univ.filter fun s:Fin (q+2)=>2*s.val<=t).image u).card+((univ.filter fun s:Fin (q+1)=>2*s.val+1<=t).image w).card=((univ.filter fun s:Fin (2*(q+1))=>s.val< t).image (v4 u w)).card+1:=by
  intro t j4
  have a5:((univ.filter fun s:Fin (q+2)=>2*s.val<=t).image u).card+((univ.filter fun s:Fin (q+1)=>2*s.val+1<=t).image w).card<=((univ.filter fun s:Fin (2*(q+1))=>s.val< t).image (v4 u w)).card+1:=by
   convert (vf u w t j4).1
  have a6:((univ.filter fun s:Fin (q+2)=>2*s.val<=2*(q+1)).image u).card+((univ.filter fun s:Fin (q+1)=>2*s.val+1<=2*(q+1)).image w).card+((univ.filter fun s:Fin (2*(q+1))=>s.val< t).image (v4 u w)).card<=((univ.filter fun s:Fin (q+2)=>2*s.val<=t).image u).card+((univ.filter fun s:Fin (q+1)=>2*s.val+1<=t).image w).card+((univ.filter fun s:Fin (2*(q+1))=>s.val< 2*(q+1)).image (v4 u w)).card:=by
   convert (vf u w t j4).2.2 (2*(q+1)) j4 le_rfl
  have a7:(univ.filter fun s:Fin (q+2)=>2*s.val<=2*(q+1))=univ:=by ext s;simp;omega
  have a8:(univ.filter fun s:Fin (q+1)=>2*s.val+1<=2*(q+1))=univ:=by ext s;simp;omega
  have a9:(univ.filter fun s:Fin (2*(q+1))=>s.val< 2*(q+1))=univ:=by ext s;simp
  rw[a7,a8,a9,ht.1,hE_eq] at a6;omega
 have b4:w ⟨k,by omega⟩=w 0:=by
  have h1:=a4 (2*k+1) (by omega);have h2:=a4 (2*k+2) (by omega)
  let t:=2*k+1
  have b5:(univ.filter fun s:Fin (q+2)=>2*s.val<=2*k+2).image u=(univ.filter fun s:Fin (q+2)=>2*s.val<=2*k+1).image u:=by
   ext x;simp only[mem_image,mem_filter,mem_univ,true_and];constructor
   ·rintro ⟨s,hs,rfl⟩
    by_cases hsk:s.val=k+1
    ·exact ⟨0,by simp,by rw[show s=⟨k+1,by omega⟩ from Fin.ext hsk,huk1]⟩
    ·exact ⟨s,by omega,rfl⟩
   ·rintro ⟨s,hs,rfl⟩;exact ⟨s,by omega,rfl⟩
  have b6:(univ.filter fun s:Fin (q+1)=>2*s.val+1<=2*k+2).image w=(univ.filter fun s:Fin (q+1)=>2*s.val+1<=2*k+1).image w:=by
   ext x;simp only[mem_image,mem_filter,mem_univ,true_and];exact ⟨fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩,fun ⟨s,hs,hx⟩=>⟨s,by omega,hx⟩⟩
  rw[b5,b6] at h2
  have b7:((univ.filter fun s:Fin (2*(q+1))=>s.val< 2*k+2).image (v4 u w)).card=((univ.filter fun s:Fin (2*(q+1))=>s.val< 2*k+1).image (v4 u w)).card:=by omega
  have b8:(univ.filter fun s:Fin (2*(q+1))=>s.val< 2*k+1).image (v4 u w)⊆
    (univ.filter fun s:Fin (2*(q+1))=>s.val< 2*k+2).image (v4 u w):=
   image_subset_image fun s hs=>mem_filter.mpr ⟨mem_univ _,by have:=(mem_filter.mp hs).2;omega⟩
  have b9:=Finset.eq_of_subset_of_card_le b8 b7.le
  have c4:v4 u w ⟨2*k+1,by omega⟩∈(univ.filter fun s:Fin (2*(q+1))=>s.val< 2*k+1).image (v4 u w):=by
   rw[b9];exact mem_image.mpr ⟨⟨2*k+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
  rcases mem_image.mp c4 with ⟨s,hs,hse⟩;have c5:s.val< 2*k+1:=(mem_filter.mp hs).2
  have c6:v4 u w ⟨2*k+1,by omega⟩=(u 0,w ⟨k,by omega⟩):=by
   dsimp[v4];rw[if_neg (by omega)]
   exact Prod.ext (by rw[<-huk1];exact congrArg u (Fin.ext (by dsimp;omega)))
    (congrArg w (Fin.ext (by dsimp;omega)))
  rw[c6] at hse
  have c7:s.val=0:=by
   dsimp[v4] at hse;split_ifs at hse with hp
   ·have c8:=(Prod.mk.inj hse).1
    by_contra hne0;exact hmin_ne (s.val / 2) (by omega) (by omega) c8
   ·have c8:=(Prod.mk.inj hse).1
    exact absurd c8 (hmin_ne (s.val / 2+1) (by omega) (by omega))
  have c9:v4 u w s=(u 0,w 0):=by
   rw[show s=⟨0,by omega⟩ from Fin.ext c7];simp[v4]
  rw[c9] at hse;exact (Prod.mk.inj hse).2.symm
 let w1:Fin (k+1)->Fin N:=fun a=>w ⟨a.val,by omega⟩
 let u1:Fin k->Fin M:=fun a=>u ⟨a.val+1,by omega⟩
 let u2:Fin (q - k+1)->Fin M:=fun a=>u ⟨k+1+a.val,by omega⟩
 let w2:Fin (q - k)->Fin N:=fun a=>w ⟨k+1+a.val,by omega⟩
 have d0:Disjoint (univ.image u1) (univ.image u2)/\Disjoint (univ.image w1) (univ.image w2):=by
  by_contra hnot
  let d1:Finset (Fin (2*(q+1)+1)):=univ.filter fun t=>
   2*k+2<=t.val/\
   if hp:t.val % 2=0 then u ⟨t.val / 2,by omega⟩∈univ.image u1
   else w ⟨t.val / 2,by omega⟩∈univ.image w1
  have d2:d1.Nonempty:=by
   by_cases h1:Disjoint (univ.image u1) (univ.image u2)
   ·have h2:¬ Disjoint (univ.image w1) (univ.image w2):=fun h2=>hnot ⟨h1,h2⟩
    rcases Finset.not_disjoint_iff.mp h2 with ⟨y,hy1,hy2⟩;rcases mem_image.mp hy2 with ⟨a,_,rfl⟩;refine ⟨⟨2*(k+1+a.val)+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩⟩;rw[dif_neg (by dsimp;omega)]
    have d3:(⟨(2*(k+1+a.val)+1)/2,by omega⟩:Fin (q+1))=⟨k+1+a.val,by omega⟩:=
     Fin.ext (by dsimp;omega)
    dsimp only;rwa[d3]
   ·rcases Finset.not_disjoint_iff.mp h1 with ⟨x,hx1,hx2⟩
    rcases mem_image.mp hx2 with ⟨a,_,rfl⟩;refine ⟨⟨2*(k+1+a.val),by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩⟩;rw[dif_pos (by dsimp;omega)]
    have d3:(⟨(2*(k+1+a.val))/2,by omega⟩:Fin (q+2))=⟨k+1+a.val,by omega⟩:=
     Fin.ext (by dsimp;omega)
    dsimp only;rwa[d3]
  let d4:=d1.min' d2
  rcases (mem_filter.mp (min'_mem d1 d2)).2 with ⟨k3,ht_in⟩
  have d5:2*k+2< d4.val:=by
   by_contra hle
   have d6:d4.val=2*k+2:=by omega
   rw[dif_pos (by omega)] at ht_in
   rcases mem_image.mp ht_in with ⟨a,_,ha⟩;have d3:(⟨d4.val / 2,by omega⟩:Fin (q+2))=⟨k+1,by omega⟩:=Fin.ext (by dsimp;omega);rw[d3,huk1] at ha;exact hmin_ne (a.val+1) (by omega) (by omega) ha
  let t0:=d4.val - 1
  have d7:t0< 2*(q+1):=by omega
  have d8:univ.image u1⊆(univ.filter fun s:Fin (q+2)=>2*s.val<=t0).image u:=by
   intro x hx;rcases mem_image.mp hx with ⟨a,_,rfl⟩;exact mem_image.mpr ⟨⟨a.val+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
  have d9:univ.image w1⊆(univ.filter fun s:Fin (q+1)=>2*s.val+1<=t0).image w:=by
   intro x hx;rcases mem_image.mp hx with ⟨a,_,rfl⟩;exact mem_image.mpr ⟨⟨a.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
  have b5:(univ.filter fun s:Fin (q+2)=>2*s.val<=t0+1).image u=(univ.filter fun s:Fin (q+2)=>2*s.val<=t0).image u:=by
   ext x;simp only[mem_image,mem_filter,mem_univ,true_and];constructor
   ·rintro ⟨s,hs,rfl⟩
    by_cases hst:2*s.val=t0+1
    ·have e3:d4.val % 2=0:=by omega
     rw[dif_pos e3] at ht_in
     have e4:s=⟨d4.val / 2,by omega⟩:=Fin.ext (by dsimp;omega);rw[e4];have c4:=d8 ht_in
     simpa only[mem_image,mem_filter,mem_univ,true_and] using c4
    ·exact ⟨s,by omega,rfl⟩
   ·rintro ⟨s,hs,rfl⟩;exact ⟨s,by omega,rfl⟩
  have b6:(univ.filter fun s:Fin (q+1)=>2*s.val+1<=t0+1).image w=(univ.filter fun s:Fin (q+1)=>2*s.val+1<=t0).image w:=by
   ext x;simp only[mem_image,mem_filter,mem_univ,true_and];constructor
   ·rintro ⟨s,hs,rfl⟩
    by_cases hst:2*s.val+1=t0+1
    ·have e5:¬ d4.val % 2=0:=by omega
     rw[dif_neg e5] at ht_in
     have e4:s=⟨d4.val / 2,by omega⟩:=Fin.ext (by dsimp;omega);rw[e4];have c4:=d9 ht_in
     simpa only[mem_image,mem_filter,mem_univ,true_and] using c4
    ·exact ⟨s,by omega,rfl⟩
   ·rintro ⟨s,hs,rfl⟩;exact ⟨s,by omega,rfl⟩
  have h1:=a4 t0 (by omega);have h2:=a4 (t0+1) (by omega);rw[b5,b6] at h2
  have e6:(univ.filter fun s:Fin (2*(q+1))=>s.val< t0).image (v4 u w)⊆
    (univ.filter fun s:Fin (2*(q+1))=>s.val< t0+1).image (v4 u w):=
   image_subset_image fun s hs=>mem_filter.mpr ⟨mem_univ _,by have:=(mem_filter.mp hs).2;omega⟩
  have b9:=Finset.eq_of_subset_of_card_le e6 (by omega)
  have c4:v4 u w ⟨t0,d7⟩∈(univ.filter fun s:Fin (2*(q+1))=>s.val< t0).image (v4 u w):=by
   rw[b9];exact mem_image.mpr ⟨⟨t0,d7⟩,mem_filter.mpr ⟨mem_univ _,by dsimp;omega⟩,rfl⟩
  rcases mem_image.mp c4 with ⟨s,hs,hse⟩;have c5:s.val< t0:=(mem_filter.mp hs).2
  by_cases hs2k:s.val<=2*k+1
  ·have e7:t0 % 2=0:=by
    by_contra hodd
    have e8:w ⟨t0/2,by omega⟩∈univ.image w1:=by
     have e9:(v4 u w s).2∈univ.image w1:=by
      dsimp[v4];split_ifs <;> exact mem_image.mpr ⟨⟨s.val / 2,by omega⟩,mem_univ _,rfl⟩
     have f3:(v4 u w ⟨t0,d7⟩).2=w ⟨t0/2,by omega⟩:=by
      dsimp[v4];rw[if_neg hodd]
     rw[<-f3,<-hse];exact e9
    have f4:(⟨t0,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
     refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_neg (by dsimp;omega)];exact e8
    have:=min'_le d1 _ f4;change d4.val<=t0 at this;omega
   have f5:u ⟨t0/2,by omega⟩=u 0:=by
    have f6:(v4 u w s).1=u 0\/(v4 u w s).1∈univ.image u1:=by
     dsimp[v4];split_ifs with hp
     ·by_cases h0:s.val / 2=0
      ·exact Or.inl (congrArg u (Fin.ext (by dsimp;omega)))
      ·exact Or.inr (mem_image.mpr ⟨⟨s.val / 2 - 1,by omega⟩,mem_univ _,congrArg u (Fin.ext (by dsimp;omega))⟩)
     ·by_cases hk1:s.val / 2+1=k+1
      ·exact Or.inl (by rw[<-huk1];exact congrArg u (Fin.ext (by dsimp;omega)))
      ·exact Or.inr (mem_image.mpr ⟨⟨s.val / 2,by omega⟩,mem_univ _,rfl⟩)
    have f7:(v4 u w ⟨t0,d7⟩).1=u ⟨t0/2,by omega⟩:=by
     dsimp[v4];rw[if_pos e7]
    rw[hse,f7] at f6;rcases f6 with h0 | hin
    ·exact h0
    ·exfalso
     have f4:(⟨t0,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_pos (by dsimp;omega)];exact hin
     have:=min'_le d1 _ f4;change d4.val<=t0 at this;omega
   have f8:v4 u w ⟨t0,d7⟩=(u 0,w 0):=by
    have f6:(v4 u w s).1=u 0:=by
     rw[hse];dsimp[v4];rw[if_pos e7];exact f5
    have f9:s.val=0\/s.val=2*k+1:=by
     dsimp[v4] at f6;split_ifs at f6 with hp
     ·left;by_contra hne0;exact hmin_ne (s.val / 2) (by omega) (by omega) f6
     ·right;by_contra hne1;exact hmin_ne (s.val / 2+1) (by omega) (by omega) f6
    rcases f9 with c7 | hsk1
    ·rw[<-hse,show s=⟨0,by omega⟩ from Fin.ext c7];simp[v4]
    ·rw[<-hse,show s=⟨2*k+1,by omega⟩ from Fin.ext hsk1]
     dsimp[v4];rw[if_neg (by omega)]
     exact Prod.ext (by rw[<-huk1];exact congrArg u (Fin.ext (by dsimp;omega)))
      (by rw[<-b4];exact congrArg w (Fin.ext (by dsimp;omega)))
   have h3:3<=zu (v4 u w) (u 0) (w 0):=by
    have g0:({⟨0,by omega⟩,⟨2*k+1,by omega⟩,⟨t0,d7⟩}:Finset (Fin (2*(q+1))))⊆
      univ.filter fun t=>v4 u w t=(u 0,w 0):=by
     intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton] at hx;refine mem_filter.mpr ⟨mem_univ _,?_⟩;rcases hx with rfl | rfl | rfl
     ·simp[v4]
     ·dsimp[v4];rw[if_neg (by omega)]
      exact Prod.ext (by rw[<-huk1];exact congrArg u (Fin.ext (by dsimp;omega)))
       (by rw[<-b4];exact congrArg w (Fin.ext (by dsimp;omega)))
     ·exact f8
    have g1:({⟨0,by omega⟩,⟨2*k+1,by omega⟩,⟨t0,d7⟩}:Finset (Fin (2*(q+1)))).card=3:=by
     rw[card_insert_of_notMem,card_pair]
     ·intro h;have:=congrArg Fin.val h;dsimp at this;omega
     ·simp only[Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff];omega
    exact g1 ▸ card_le_card g0
   rcases h02 (u 0) (w 0) with h0 | h2 <;> omega
  ·by_cases e3:d4.val % 2=0
   ·rw[dif_pos e3] at ht_in
    have f6:(v4 u w s).1=u ⟨d4.val / 2,by omega⟩:=by
     rw[hse];dsimp[v4];rw[if_neg (by omega)];exact congrArg u (Fin.ext (by dsimp;omega))
    dsimp[v4] at f6;split_ifs at f6 with hp
    ·dsimp only at f6
     have g2:(⟨s.val,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_pos (by dsimp;omega)];dsimp only;rwa[f6]
     have:=min'_le d1 _ g2;change d4.val<=s.val at this;omega
    ·dsimp only at f6
     have g2:(⟨s.val+1,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_pos (by dsimp;omega)];dsimp only;have d3:(⟨(s.val+1)/2,by omega⟩:Fin (q+2))=⟨s.val / 2+1,by omega⟩:=Fin.ext (by dsimp;omega);rw[d3,f6];exact ht_in
     have:=min'_le d1 _ g2;change d4.val<=s.val+1 at this;omega
   ·rw[dif_neg e3] at ht_in
    have e9:(v4 u w s).2=w ⟨d4.val / 2,by omega⟩:=by
     rw[hse];dsimp[v4];rw[if_pos (by omega)];exact congrArg w (Fin.ext (by dsimp;omega))
    dsimp[v4] at e9;split_ifs at e9 with hp
    ·dsimp only at e9
     have g2:(⟨s.val+1,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_neg (by dsimp;omega)];dsimp only;have d3:(⟨(s.val+1)/2,by omega⟩:Fin (q+1))=⟨s.val / 2,by omega⟩:=Fin.ext (by dsimp;omega);rw[d3,e9];exact ht_in
     have:=min'_le d1 _ g2;change d4.val<=s.val+1 at this;omega
    ·dsimp only at e9
     have g2:(⟨s.val,by omega⟩:Fin (2*(q+1)+1))∈d1:=by
      refine mem_filter.mpr ⟨mem_univ _,by dsimp;omega,?_⟩;rw[dif_neg (by dsimp;omega)];dsimp only;rwa[e9]
     have:=min'_le d1 _ g2;change d4.val<=s.val at this;omega
 have g3:(univ.image u1).card+(univ.image u2).card=(univ.image u).card/\(univ.image w1).card+(univ.image w2).card=(univ.image w).card:=by
  have b5:univ.image u1∪univ.image u2=univ.image u:=by
   ext x;simp only[mem_union,mem_image,mem_univ,true_and,u1,u2];constructor
   ·rintro (⟨a,rfl⟩ | ⟨a,rfl⟩) <;> exact ⟨_,rfl⟩
   ·rintro ⟨s,rfl⟩
    by_cases h0:s.val=0
    ·exact Or.inr ⟨0,by rw[show s=0 from Fin.ext h0,<-huk1];exact congrArg u (Fin.ext (by simp))⟩
    ·by_cases hle:s.val<=k
     ·exact Or.inl ⟨⟨s.val - 1,by omega⟩,congrArg u (Fin.ext (by dsimp;omega))⟩
     ·exact Or.inr ⟨⟨s.val - (k+1),by omega⟩,congrArg u (Fin.ext (by dsimp;omega))⟩
  have b6:univ.image w1∪univ.image w2=univ.image w:=by
   ext x;simp only[mem_union,mem_image,mem_univ,true_and,w1,w2];constructor
   ·rintro (⟨a,rfl⟩ | ⟨a,rfl⟩) <;> exact ⟨_,rfl⟩
   ·rintro ⟨s,rfl⟩
    by_cases hle:s.val<=k
    ·exact Or.inl ⟨⟨s.val,by omega⟩,rfl⟩
    ·exact Or.inr ⟨⟨s.val - (k+1),by omega⟩,congrArg w (Fin.ext (by dsimp;omega))⟩
  rw[<-b5,<-b6,card_union_of_disjoint d0.1,card_union_of_disjoint d0.2];exact ⟨rfl,rfl⟩
 have g4:∀ t':Fin (2*k),v4 u w ⟨t'.val+1,by omega⟩=(v4 w1 u1 t').swap:=fun t'=>by
  dsimp[v4,w1,u1]
  by_cases hp:t'.val % 2=0
  ·rw[if_pos hp,if_neg (by omega)]
   exact Prod.ext (congrArg u (Fin.ext (by dsimp;omega))) (congrArg w (Fin.ext (by dsimp;omega)))
  ·rw[if_neg hp,if_pos (by omega)]
   exact Prod.ext (congrArg u (Fin.ext (by dsimp;omega))) (congrArg w (Fin.ext (by dsimp;omega)))
 have g5:∀ t':Fin (2*(q - k)),v4 u w ⟨2*k+2+t'.val,by omega⟩=v4 u2 w2 t':=fun t'=>by
  dsimp[v4,u2,w2]
  by_cases hp:t'.val % 2=0
  ·rw[if_pos hp,if_pos (by omega)]
   exact Prod.ext (congrArg u (Fin.ext (by dsimp;omega))) (congrArg w (Fin.ext (by dsimp;omega)))
  ·rw[if_neg hp,if_neg (by omega)]
   exact Prod.ext (congrArg u (Fin.ext (by dsimp;omega))) (congrArg w (Fin.ext (by dsimp;omega)))
 have g6:∀ j i,zu (v4 w1 u1) j i≠1:=fun j i=>by
  by_cases c4:i∈univ.image u1
  ·have g7:i≠u 0:=by
    rcases mem_image.mp c4 with ⟨a,_,rfl⟩;exact hmin_ne (a.val+1) (by omega) (by omega)
   have g8:i ∉ univ.image u2:=Finset.disjoint_left.mp d0.1 c4
   have g9:zu (v4 w1 u1) j i=zu (v4 u w) i j:=by
    unfold zu;refine card_bij (fun t' _=>(⟨t'.val+1,by omega⟩:Fin (2*(q+1)))) ?_ ?_ ?_
    ·intro t' ht'
     refine mem_filter.mpr ⟨mem_univ _,?_⟩;rw[g4 t',(mem_filter.mp ht').2];rfl
    ·intro a _ b _ h;exact Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega)
    ·intro t ht
     have h8:v4 u w t=(i,j):=(mem_filter.mp ht).2
     have h9:0< t.val:=by
      by_contra h0;have j3:t=0:=Fin.ext (by dsimp;omega)
      rw[j3] at h8;dsimp[v4] at h8;simp at h8;exact g7 h8.1.symm
     have j4:t.val<=2*k:=by
      by_contra hgt
      by_cases heq1:t.val=2*k+1
      ·rw[show t=⟨2*k+1,by omega⟩ from Fin.ext heq1] at h8
       dsimp[v4] at h8;rw[if_neg (by omega)] at h8;have j5:=(Prod.mk.inj h8).1;have d3:(⟨(2*k+1)/2+1,by omega⟩:Fin (q+2))=⟨k+1,by omega⟩:=Fin.ext (by dsimp;omega);rw[d3,huk1] at j5;exact g7 j5.symm
      ·have j6:2*k+2<=t.val:=by omega
       have j7:=g5 ⟨t.val - (2*k+2),by omega⟩;have d3:(⟨2*k+2+(t.val - (2*k+2)),by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega);rw[d3,h8] at j7;apply g8
       have:(v4 u2 w2 ⟨t.val - (2*k+2),by omega⟩).1=i:=congrArg Prod.fst j7.symm
       rw[<-this];dsimp[v4];split_ifs <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
     refine ⟨⟨t.val - 1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext (by dsimp;omega)⟩;have h1:=g4 ⟨t.val - 1,by omega⟩;have d3:(⟨t.val - 1+1,by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega);rw[d3,h8] at h1;exact Prod.ext (congrArg Prod.snd h1.symm) (congrArg Prod.fst h1.symm)
   rw[g9];exact ht.2 i j
  ·have h0:zu (v4 w1 u1) j i=0:=by
    unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t' _ h8;apply c4
    have:(v4 w1 u1 t').2=i:=congrArg Prod.snd h8
    rw[<-this];dsimp[v4];split_ifs <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
   omega
 have j8:∀ i j,zu (v4 u2 w2) i j≠1:=fun i j=>by
  by_cases c4:j∈univ.image w2
  ·have j9:j ∉ univ.image w1:=Finset.disjoint_right.mp d0.2 c4
   have k0:j≠w 0:=fun h=>j9 (h ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩)
   have g9:zu (v4 u2 w2) i j=zu (v4 u w) i j:=by
    unfold zu;refine card_bij (fun t' _=>(⟨2*k+2+t'.val,by omega⟩:Fin (2*(q+1)))) ?_ ?_ ?_
    ·intro t' ht'
     refine mem_filter.mpr ⟨mem_univ _,?_⟩;rw[g5 t',(mem_filter.mp ht').2]
    ·intro a _ b _ h;exact Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega)
    ·intro t ht
     have h8:v4 u w t=(i,j):=(mem_filter.mp ht).2
     have k3:2*k+2<=t.val:=by
      by_contra hlt
      by_cases h0:t.val=0
      ·rw[show t=0 from Fin.ext h0] at h8;dsimp[v4] at h8;simp at h8
       exact k0 h8.2.symm
      ·by_cases h2k1:t.val=2*k+1
       ·rw[show t=⟨2*k+1,by omega⟩ from Fin.ext h2k1] at h8
        dsimp[v4] at h8;rw[if_neg (by omega)] at h8;have k4:=(Prod.mk.inj h8).2;have d3:(⟨(2*k+1)/2,by omega⟩:Fin (q+1))=⟨k,by omega⟩:=Fin.ext (by dsimp;omega);rw[d3,b4] at k4;exact k0 k4.symm
       ·have j7:=g4 ⟨t.val - 1,by omega⟩
        have d3:(⟨t.val - 1+1,by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega);rw[d3,h8] at j7;apply j9
        have:(v4 w1 u1 ⟨t.val - 1,by omega⟩).1=j:=congrArg Prod.snd j7.symm
        rw[<-this];dsimp[v4];split_ifs <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
     refine ⟨⟨t.val - (2*k+2),by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext (by dsimp;omega)⟩;have h2:=g5 ⟨t.val - (2*k+2),by omega⟩;have d3:(⟨2*k+2+(t.val - (2*k+2)),by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega);rw[d3,h8] at h2;exact h2.symm
   rw[g9];exact ht.2 i j
  ·have h0:zu (v4 u2 w2) i j=0:=by
    unfold zu;rw[card_eq_zero,filter_eq_empty_iff];intro t' _ h8;apply c4
    have:(v4 u2 w2 t').2=j:=congrArg Prod.snd h8
    rw[<-this];dsimp[v4];split_ifs <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
   omega
 have k5:(univ.image w1).card+(univ.image u1).card<=k+1:=
  (vg w1 u1).trans (Nat.add_le_add_right (vk (v4 w1 u1) g6) 1)
 have k6:(univ.image u2).card+(univ.image w2).card<=q - k+1:=
  (vg u2 w2).trans (Nat.add_le_add_right (vk (v4 u2 w2) j8) 1)
 have k7:(univ.image w1).card+(univ.image u1).card=k+1:=by
  have:=ht.1;omega
 have k8:(univ.image u2).card+(univ.image w2).card=q - k+1:=by
  have:=ht.1;omega
 exact ⟨⟨k7,g6⟩,⟨k8,j8⟩⟩
lemma vp (q M N:ℕ) :
  vn (q+1) M N<=∑ k∈range (q+1),vn k N M*vn (q - k) M N:=by
 classical
 let T:=univ.filter fun p:(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N)=>vl p.1 p.2
 let a4:(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N)->ℕ:=fun p=>
  let S:=univ.filter fun s:Fin (q+1)=>p.1 ⟨s.val+1,by omega⟩=p.1 0
  if h:S.Nonempty then (S.min' h).val else 0
 have a5:∀ p∈T,a4 p∈range (q+1):=fun p _=>by
  dsimp[a4];split_ifs with h
  ·exact mem_range.mpr (Finset.min' _ h).isLt
  ·exact mem_range.mpr (by omega)
 change T.card<=_
 have a6:(T.filter fun p=>a4 p∈range (q+1))=T:=
  filter_true_of_mem a5
 rw[<-a6,<-sum_card_fiberwise_eq_card_filter (g:=a4) (s:=T) (t:=range (q+1))];refine sum_le_sum fun k hk=>?_;have a7:k< q+1:=mem_range.mp hk
 let Tk:=T.filter fun p=>a4 p=k
 let T1:=univ.filter fun p:(Fin (k+1)->Fin N) × (Fin k->Fin M)=>vl p.1 p.2
 let T2:=univ.filter fun p:(Fin (q - k+1)->Fin M) × (Fin (q - k)->Fin N)=>vl p.1 p.2
 have a8:∀ p∈Tk,vl (fun a:Fin (k+1)=>p.2 ⟨a.val,by omega⟩) (fun a:Fin k=>p.1 ⟨a.val+1,by omega⟩)/\vl (fun a:Fin (q - k+1)=>p.1 ⟨k+1+a.val,by omega⟩) (fun a:Fin (q - k)=>p.2 ⟨k+1+a.val,by omega⟩):=by
  rintro ⟨u,w⟩ hp
  have a9:=(mem_filter.mp hp).1;have b4:a4 (u,w)=k:=(mem_filter.mp hp).2;have ht:vl u w:=(mem_filter.mp a9).2;have b5:=(vm ht).2.2
  let S:=univ.filter fun s:Fin (q+1)=>u ⟨s.val+1,by omega⟩=u 0
  have b6:S.Nonempty:=⟨⟨q,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simpa[Fin.last] using b5.symm⟩⟩
  have b7:(S.min' b6).val=k:=by dsimp[a4] at b4;rwa[dif_pos b6] at b4
  have b8:u ⟨k+1,by omega⟩=u 0:=by
   have hm:=(mem_filter.mp (min'_mem S b6)).2;have b9:(⟨(S.min' b6).val+1,by omega⟩:Fin (q+2))=⟨k+1,by omega⟩:=Fin.ext (by dsimp;omega);rwa[b9] at hm
  have c4:∀ a (_:1<=a) (_:a<=k),u ⟨a,by omega⟩≠u 0:=fun a h1 h2 heq=>by
   have c5:(⟨a - 1,by omega⟩:Fin (q+1))∈S:=
    mem_filter.mpr ⟨mem_univ _,by
     have:(⟨(⟨a - 1,by omega⟩:Fin (q+1)).val+1,by omega⟩:Fin (q+2))=⟨a,by omega⟩:=
      Fin.ext (by dsimp;omega)
     rwa[this]⟩
   have c6:=min'_le S _ c5
   have:(S.min' b6).val<=a - 1:=c6
   omega
  exact vo a7 ht b8 c4
 let c7:Tk->T1 × T2:=fun ⟨⟨u,w⟩,hp⟩=>
  (⟨(fun a=>w ⟨a.val,by omega⟩,fun a=>u ⟨a.val+1,by omega⟩),mem_filter.mpr ⟨mem_univ _,(a8 (u,w) hp).1⟩⟩,⟨(fun a=>u ⟨k+1+a.val,by omega⟩,fun a=>w ⟨k+1+a.val,by omega⟩),mem_filter.mpr ⟨mem_univ _,(a8 (u,w) hp).2⟩⟩)
 have c8:Function.Injective c7:=by
  rintro ⟨⟨uA,wA⟩,hA⟩ ⟨⟨uB,wB⟩,hB⟩ heq
  have h1:=congrArg (fun x=>x.1.val) heq;have h2:=congrArg (fun x=>x.2.val) heq;dsimp only[c7] at h1 h2
  have c9:∀ a:Fin (k+1),wA ⟨a.val,by omega⟩=wB ⟨a.val,by omega⟩:=fun a=>
   congrFun (congrArg Prod.fst h1) a
  have d0:∀ a:Fin k,uA ⟨a.val+1,by omega⟩=uB ⟨a.val+1,by omega⟩:=fun a=>
   congrFun (congrArg Prod.snd h1) a
  have d1:∀ a:Fin (q - k+1),uA ⟨k+1+a.val,by omega⟩=uB ⟨k+1+a.val,by omega⟩:=fun a=>
   congrFun (congrArg Prod.fst h2) a
  have d2:∀ a:Fin (q - k),wA ⟨k+1+a.val,by omega⟩=wB ⟨k+1+a.val,by omega⟩:=fun a=>
   congrFun (congrArg Prod.snd h2) a
  have d3:uA ⟨k+1,by omega⟩=uA 0:=by
   have b4:a4 (uA,wA)=k:=(mem_filter.mp hA).2;have b5:=(vm (mem_filter.mp (mem_filter.mp hA).1).2).2.2
   let S:=univ.filter fun s:Fin (q+1)=>uA ⟨s.val+1,by omega⟩=uA 0
   have b6:S.Nonempty:=⟨⟨q,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simpa[Fin.last] using b5.symm⟩⟩
   have b7:(S.min' b6).val=k:=by dsimp[a4] at b4;rwa[dif_pos b6] at b4
   have hm:=(mem_filter.mp (min'_mem S b6)).2;have b9:(⟨(S.min' b6).val+1,by omega⟩:Fin (q+2))=⟨k+1,by omega⟩:=Fin.ext (by dsimp;omega);rwa[b9] at hm
  have d4:uB ⟨k+1,by omega⟩=uB 0:=by
   have b4:a4 (uB,wB)=k:=(mem_filter.mp hB).2;have b5:=(vm (mem_filter.mp (mem_filter.mp hB).1).2).2.2
   let S:=univ.filter fun s:Fin (q+1)=>uB ⟨s.val+1,by omega⟩=uB 0
   have b6:S.Nonempty:=⟨⟨q,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simpa[Fin.last] using b5.symm⟩⟩
   have b7:(S.min' b6).val=k:=by dsimp[a4] at b4;rwa[dif_pos b6] at b4
   have hm:=(mem_filter.mp (min'_mem S b6)).2;have b9:(⟨(S.min' b6).val+1,by omega⟩:Fin (q+2))=⟨k+1,by omega⟩:=Fin.ext (by dsimp;omega);rwa[b9] at hm
  apply Subtype.ext;apply Prod.ext
  ·funext s
   dsimp only
   by_cases h0:s.val=0
   ·rw[show s=0 from Fin.ext h0,<-d3,<-d4]
    exact d1 0
   ·by_cases c6:s.val<=k
    ·have h:=d0 ⟨s.val - 1,by omega⟩
     have b9:(⟨s.val - 1+1,by omega⟩:Fin (q+2))=s:=Fin.ext (by dsimp;omega);rwa[b9] at h
    ·have h:=d1 ⟨s.val - (k+1),by omega⟩
     have b9:(⟨k+1+(s.val - (k+1)),by omega⟩:Fin (q+2))=s:=Fin.ext (by dsimp;omega);rwa[b9] at h
  ·funext s
   by_cases c6:s.val<=k
   ·exact c9 ⟨s.val,by omega⟩
   ·have h:=d2 ⟨s.val - (k+1),by omega⟩
    have b9:(⟨k+1+(s.val - (k+1)),by omega⟩:Fin (q+1))=s:=Fin.ext (by dsimp;omega);rwa[b9] at h
 have c6:=Fintype.card_le_of_injective c7 c8;rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at c6;exact c6
lemma vq {q M N:ℕ} (hM:1<=M) (hN:1<=N) :
  (∑ k∈range (q+1),vn k N M*vn (q - k) M N)<=vn (q+1) M N+(q+1)*((q+2)^(2*q+3)*(max M N)^(q+1)):=by
 classical
 let T:=univ.filter fun p:(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N)=>vl p.1 p.2
 let a4:(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N)->ℕ:=fun p=>
  let S:=univ.filter fun s:Fin (q+1)=>p.1 ⟨s.val+1,by omega⟩=p.1 0
  if h:S.Nonempty then (S.min' h).val else 0
 have a5:∀ k∈range (q+1),vn k N M*vn (q - k) M N<=(T.filter fun p=>a4 p=k).card+(q+2)^(2*q+3)*(max M N)^(q+1):=by
  intro k hk;have a6:k< q+1:=mem_range.mp hk
  let T1:=univ.filter fun p:(Fin (k+1)->Fin N) × (Fin k->Fin M)=>vl p.1 p.2
  let T2:=univ.filter fun p:(Fin (q - k+1)->Fin M) × (Fin (q - k)->Fin N)=>vl p.1 p.2
  let a7:((Fin (k+1)->Fin N) × (Fin k->Fin M)) × ((Fin (q - k+1)->Fin M) × (Fin (q - k)->Fin N))->(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N):=fun ⟨⟨w1,u1⟩,⟨u2,w2⟩⟩=>
   (fun s=>if h0:s.val=0 then u2 0 else if h:s.val<=k then u1 ⟨s.val - 1,by omega⟩ else u2 ⟨s.val - (k+1),by omega⟩,fun s=>if h:s.val<=k then w1 ⟨s.val,by omega⟩ else w2 ⟨s.val - (k+1),by omega⟩)
  have a8:Function.Injective a7:=by
   rintro ⟨⟨w1A,u1A⟩,⟨u2A,w2A⟩⟩ ⟨⟨w1B,u1B⟩,⟨u2B,w2B⟩⟩ heq
   have hU:=congrArg Prod.fst heq;have hW:=congrArg Prod.snd heq;refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
   ·funext a;have h:=congrFun hW ⟨a.val,by omega⟩;dsimp[a7] at h
    split_ifs at h <;> first | exact h | (dsimp only at *;omega)
   ·funext a;have h:=congrFun hU ⟨a.val+1,by omega⟩;dsimp[a7] at h
    split_ifs at h <;> try (dsimp only at *;omega)
   ·funext a;have h:=congrFun hU ⟨k+1+a.val,by omega⟩;dsimp[a7] at h
    split_ifs at h <;> try (dsimp only at *;omega)
    have hf:(⟨k+1+a.val - (k+1),by omega⟩:Fin (q - k+1))=a:=Fin.ext (by dsimp;omega);rwa[hf] at h
   ·funext a;have h:=congrFun hW ⟨k+1+a.val,by omega⟩;dsimp[a7] at h
    split_ifs at h <;> first | (have hf:(⟨k+1+a.val - (k+1),by omega⟩:Fin (q - k))=a:=Fin.ext (by dsimp;omega);rwa[hf] at h) | (dsimp only at *;omega)
  let a9:=(T1 ×ˢ T2).filter fun p=>
   Disjoint (univ.image p.1.2) (univ.image p.2.1)/\
   Disjoint (univ.image p.1.1) (univ.image p.2.2)
  let b4:=(T1 ×ˢ T2).filter fun p=>
   ¬ (Disjoint (univ.image p.1.2) (univ.image p.2.1)/\Disjoint (univ.image p.1.1) (univ.image p.2.2))
  have b5:vn k N M*vn (q - k) M N=a9.card+b4.card:=by
   change (T1.card*T2.card)=_;rw[<-card_product,<-card_union_of_disjoint (disjoint_filter.mpr fun _ _ h hn=>hn h)];congr 1;ext x;simp;tauto
  have b6:a9.card<=(T.filter fun p=>a4 p=k).card:=by
   have b7:∀ p∈a9,a7 p∈T.filter fun p=>a4 p=k:=by
    rintro ⟨⟨w1,u1⟩,⟨u2,w2⟩⟩ hp
    rcases mem_filter.mp hp with ⟨hprod,hdisjU,hdisjW⟩;dsimp only at hdisjU hdisjW;rcases mem_product.mp hprod with ⟨hp1,hp2⟩;have b8:vl w1 u1:=(mem_filter.mp hp1).2;have b9:vl u2 w2:=(mem_filter.mp hp2).2;have c4:=(vm b8).2.2
    let u:=(a7 ((w1,u1),(u2,w2))).1
    let w:=(a7 ((w1,u1),(u2,w2))).2
    have c5:univ.image u=univ.image u1∪univ.image u2:=by
     ext x;simp only[mem_union,mem_image,mem_univ,true_and];constructor
     ·rintro ⟨s,rfl⟩;dsimp[u,a7]
      split_ifs with h0 f4
      ·exact Or.inr ⟨0,rfl⟩
      ·exact Or.inl ⟨⟨s.val - 1,by omega⟩,rfl⟩
      ·exact Or.inr ⟨⟨s.val - (k+1),by omega⟩,rfl⟩
     ·rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
      ·refine ⟨⟨a.val+1,by omega⟩,?_⟩;dsimp only[u,a7]
       rw[dif_neg (show ¬ a.val+1=0 by omega),dif_pos (show a.val+1<=k by omega)];exact congrArg u1 (Fin.ext (Nat.add_sub_cancel a.val 1))
      ·refine ⟨⟨k+1+a.val,by omega⟩,?_⟩;dsimp[u,a7]
       split_ifs <;> first | exact congrArg u2 (Fin.ext (by dsimp;omega)) | (dsimp only at *;omega)
    have c6:univ.image w=univ.image w1∪univ.image w2:=by
     ext x;simp only[mem_union,mem_image,mem_univ,true_and];constructor
     ·rintro ⟨s,rfl⟩;dsimp[w,a7]
      split_ifs with f4
      ·exact Or.inl ⟨⟨s.val,by omega⟩,rfl⟩
      ·exact Or.inr ⟨⟨s.val - (k+1),by omega⟩,rfl⟩
     ·rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
      ·refine ⟨⟨a.val,by omega⟩,?_⟩;dsimp[w,a7]
       split_ifs <;> first | rfl | (dsimp only at *;omega)
      ·refine ⟨⟨k+1+a.val,by omega⟩,?_⟩;dsimp[w,a7]
       split_ifs <;> first | exact congrArg w2 (Fin.ext (by dsimp;omega)) | (dsimp only at *;omega)
    have hV:(univ.image u).card+(univ.image w).card=q+2:=by
     rw[c5,c6,card_union_of_disjoint hdisjU,card_union_of_disjoint hdisjW];have c7:=b8.1;have c8:=b9.1;omega
    have c9:v4 u w ⟨0,by omega⟩=(u2 0,w1 0):=by
     simp[v4,u,w,a7]
    have d0:v4 u w ⟨2*k+1,by omega⟩=(u2 0,w1 0):=by
     dsimp[v4,u,w,a7];split_ifs <;> try (dsimp only at *;omega)
     exact Prod.ext (congrArg u2 (Fin.ext (by dsimp;omega)))
      (by have:(⟨(2*k+1)/2,by omega⟩:Fin (k+1))=Fin.last k:=Fin.ext (by simp[Fin.last];omega);rw[this,<-c4])
    have d1:∀ t':Fin (2*k),v4 u w ⟨t'.val+1,by omega⟩=(v4 w1 u1 t').swap:=fun t'=>by
     dsimp[v4,u,w,a7];split_ifs <;>
      first | exact Prod.ext (congrArg u1 (Fin.ext (by dsimp;omega))) (congrArg w1 (Fin.ext (by dsimp;omega))) | (dsimp only at *;omega)
    have d2:∀ t':Fin (2*(q - k)),v4 u w ⟨2*k+2+t'.val,by omega⟩=v4 u2 w2 t':=fun t'=>by
     dsimp[v4,u,w,a7];split_ifs <;>
      first | exact Prod.ext (congrArg u2 (Fin.ext (by dsimp;omega))) (congrArg w2 (Fin.ext (by dsimp;omega))) | (dsimp only at *;omega)
    have d3:∀ i j,zu (v4 u w) i j≠1:=fun i j=>by
     have d4:zu (v4 u w) i j=(if (u2 0,w1 0)=(i,j) then 2 else 0)+zu (v4 w1 u1) j i+zu (v4 u2 w2) i j:=by
      unfold zu
      have d5:∀ {L:ℕ} (g:Fin L->Fin M × Fin N) (e:Fin M × Fin N),(univ.filter fun t:Fin L=>g t=e).card=∑ t:Fin L,if g t=e then 1 else 0:=
       fun g e=>by simp[sum_boole]
      have d6:(univ.filter fun t:Fin (2*k)=>v4 w1 u1 t=(j,i)).card=∑ t:Fin (2*k),if (v4 w1 u1 t).swap=(i,j) then 1 else 0:=by
       rw[card_filter];refine sum_congr rfl fun t _=>?_
       have:v4 w1 u1 t=(j,i)↔(v4 w1 u1 t).swap=(i,j):=by
        rcases v4 w1 u1 t with ⟨a,b⟩;simp[Prod.swap,and_comm]
       simp[this]
      rw[d5,d6,d5]
      let d7:Fin (2*(q+1)) ≃ Fin 2 ⊕ Fin (2*k) ⊕ Fin (2*(q - k)):=
       {toFun:=fun t=>
         if h0:t.val=0 then Sum.inl 0
         else if h1:t.val<=2*k then Sum.inr (Sum.inl ⟨t.val - 1,by omega⟩)
         else if h2:t.val=2*k+1 then Sum.inl 1
         else Sum.inr (Sum.inr ⟨t.val - (2*k+2),by omega⟩)
        invFun:=fun s=>match s with
         | Sum.inl b=>if b.val=0 then ⟨0,by omega⟩ else ⟨2*k+1,by omega⟩
         | Sum.inr (Sum.inl t')=>⟨t'.val+1,by omega⟩
         | Sum.inr (Sum.inr t')=>⟨2*k+2+t'.val,by omega⟩
        left_inv:=fun t=>by dsimp;split_ifs <;> exact Fin.ext (by dsimp;omega)
        right_inv:=fun s=>by
         rcases s with b | t' | t'
         ·fin_cases b
          ·simp
          ·simp only[one_ne_zero,↓reduceIte]
           rw[dif_neg (show ¬ 2*k+1=0 by omega),dif_neg (show ¬ 2*k+1<=2*k by omega),dif_pos True.intro]
           rfl
         ·dsimp only
          rw[dif_neg (show ¬ t'.val+1=0 by omega),dif_pos (show t'.val+1<=2*k by omega)]
          exact congrArg (fun x=>Sum.inr (Sum.inl x)) (Fin.ext (Nat.add_sub_cancel t'.val 1))
         ·dsimp only
          rw[dif_neg (show ¬ 2*k+2+t'.val=0 by omega),dif_neg (show ¬ 2*k+2+t'.val<=2*k by omega),dif_neg (show ¬ 2*k+2+t'.val=2*k+1 by omega)]
          exact congrArg (fun x=>Sum.inr (Sum.inr x)) (Fin.ext (by dsimp;omega)) }
      let g:Fin 2 ⊕ Fin (2*k) ⊕ Fin (2*(q - k))->ℕ:=fun s=>match s with
       | Sum.inl _=>if (u2 0,w1 0)=(i,j) then 1 else 0
       | Sum.inr (Sum.inl t')=>if (v4 w1 u1 t').swap=(i,j) then 1 else 0
       | Sum.inr (Sum.inr t')=>if v4 u2 w2 t'=(i,j) then 1 else 0
      rw[Fintype.sum_equiv d7 _ g (fun t=>by
       change _=g (d7.toFun t);dsimp only[d7]
       by_cases h0:t.val=0
       ·rw[dif_pos h0];dsimp[g];rw[show t=⟨0,by omega⟩ from Fin.ext h0,c9]
       ·rw[dif_neg h0]
        by_cases h1:t.val<=2*k
        ·rw[dif_pos h1];dsimp[g]
         have h:=d1 ⟨t.val - 1,by omega⟩;have hf:(⟨t.val - 1+1,by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega);rw[hf] at h;rw[h]
        ·rw[dif_neg h1]
         by_cases h2:t.val=2*k+1
         ·rw[dif_pos h2];dsimp[g];rw[show t=⟨2*k+1,by omega⟩ from Fin.ext h2,d0]
         ·rw[dif_neg h2];dsimp[g]
          have h:=d2 ⟨t.val - (2*k+2),by omega⟩;have hf:(⟨2*k+2+(t.val - (2*k+2)),by omega⟩:Fin (2*(q+1)))=t:=Fin.ext (by dsimp;omega)
          rw[hf] at h;rw[h])]
      rw[Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two];dsimp[g];split_ifs <;> omega
     rw[d4];have h1:=b8.2 j i;have h2:=b9.2 i j;split_ifs <;> omega
    have d8:a4 (u,w)=k:=by
     let S:=univ.filter fun s:Fin (q+1)=>u ⟨s.val+1,by omega⟩=u 0
     have d9:(⟨k,by omega⟩:Fin (q+1))∈S:=by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩;dsimp[u,a7];split_ifs <;> try (dsimp only at *;omega)
      exact congrArg u2 (Fin.ext (by dsimp;omega))
     have e3:S.Nonempty:=⟨⟨k,by omega⟩,d9⟩;dsimp[a4];rw[dif_pos e3];apply le_antisymm
     ·exact min'_le S ⟨k,by omega⟩ d9
     ·by_contra hlt
      push Not at hlt;change (S.min' e3).val< k at hlt;have hm:=(mem_filter.mp (min'_mem S e3)).2;dsimp[u,a7] at hm;split_ifs at hm <;> try (dsimp only at *;omega)
      exact Finset.disjoint_left.mp hdisjU (mem_image.mpr ⟨_,mem_univ _,hm⟩)
       (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hV,d3⟩,d8⟩
   have e4:a9.image a7⊆T.filter fun p=>a4 p=k:=by
    intro x hx;rcases mem_image.mp hx with ⟨p,hp,rfl⟩;exact b7 p hp
   rw[<-card_image_of_injective a9 a8];exact card_le_card e4
  have e5:b4.card<=(q+2)^(2*q+3)*(max M N)^(q+1):=by
   have e4:b4.image a7⊆univ.filter fun p:(Fin (q+2)->Fin M) × (Fin (q+1)->Fin N)=>
     (univ.image p.1).card+(univ.image p.2).card<=q+1:=by
    intro x hx;rcases mem_image.mp hx with ⟨⟨⟨w1,u1⟩,⟨u2,w2⟩⟩,hp,rfl⟩;rcases mem_filter.mp hp with ⟨hprod,hnot⟩;dsimp only at hnot;rcases mem_product.mp hprod with ⟨hp1,hp2⟩;have b8:vl w1 u1:=(mem_filter.mp hp1).2;have b9:vl u2 w2:=(mem_filter.mp hp2).2
    let u:=(a7 ((w1,u1),(u2,w2))).1
    let w:=(a7 ((w1,u1),(u2,w2))).2
    have e6:univ.image u⊆univ.image u1∪univ.image u2:=by
     intro y hy;rcases mem_image.mp hy with ⟨s,_,rfl⟩;dsimp[u,a7];split_ifs
     ·exact Finset.mem_union_right _ (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
     ·exact Finset.mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
     ·exact Finset.mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    have e7:univ.image w⊆univ.image w1∪univ.image w2:=by
     intro y hy;rcases mem_image.mp hy with ⟨s,_,rfl⟩;dsimp[w,a7];split_ifs
     ·exact Finset.mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
     ·exact Finset.mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    have e8:=card_union_add_card_inter (univ.image u1) (univ.image u2);have e9:=card_union_add_card_inter (univ.image w1) (univ.image w2)
    have f3:1<=(univ.image u1∩univ.image u2).card+(univ.image w1∩univ.image w2).card:=by
     by_contra h0
     apply hnot;constructor
     ·rw[Finset.disjoint_left];intro y hy1 hy2
      have hp:=card_pos.mpr ⟨y,Finset.mem_inter.mpr ⟨hy1,hy2⟩⟩;omega
     ·rw[Finset.disjoint_left];intro y hy1 hy2
      have hp:=card_pos.mpr ⟨y,Finset.mem_inter.mpr ⟨hy1,hy2⟩⟩;omega
    have h1:=card_le_card e6;have h2:=card_le_card e7;dsimp only[u,w] at h1 h2;exact mem_filter.mpr ⟨mem_univ _,by have c7:=b8.1;have c8:=b9.1;omega⟩
   rw[<-card_image_of_injective b4 a8];have f4:=(card_le_card e4).trans (vd (a:=q+2) (b:=q+1) (V:=q+1) hM hN);simpa only[show q+2+(q+1)=2*q+3 by omega,show q+1+1=q+2 by omega] using f4
  omega
 calc (∑ k∈range (q+1),vn k N M*vn (q - k) M N)
     <=∑ k∈range (q+1),((T.filter fun p=>a4 p=k).card+(q+2)^(2*q+3)*(max M N)^(q+1)):=sum_le_sum a5
   _ =(∑ k∈range (q+1),(T.filter fun p=>a4 p=k).card)+
         (q+1)*((q+2)^(2*q+3)*(max M N)^(q+1)):=by
       rw[sum_add_distrib,sum_const,card_range,smul_eq_mul]
   _ <=T.card+(q+1)*((q+2)^(2*q+3)*(max M N)^(q+1)):=by
       rw[sum_card_fiberwise_eq_card_filter];exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _
lemma vr (r:ℕ) :
  ∀ (γ:ℝ) (m n:ℕ->ℕ),0< γ->(∀ t,1<=m t)->(∀ t,1<=n t)->Tendsto n atTop atTop->Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)->Tendsto (fun t=>(vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r))
    atTop (nhds (yQ γ r)):=by
 induction r using Nat.strong_induction_on with
 | _ r ih=>
  intro γ m n hγ hm hn hn_top hmn
  cases r with
  | zero=>
   have h0:∀ t,(vn 0 (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^0)=1:=fun t=>by
    have a4:vn 0 (m t) (n t)=m t:=by
     unfold vn
     have a5:(univ.filter fun p:(Fin 1->Fin (m t)) × (Fin 0->Fin (n t))=>
       vl p.1 p.2)=univ:=by
      ext ⟨u,w⟩;simp only[mem_filter,mem_univ,true_and,iff_true]
      refine ⟨?_,fun i j=>by unfold zu;simp⟩
      have hu:(univ.image u).card=1:=by
       have:univ.image u={u 0}:=by
        ext x;simp only[mem_image,mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun ⟨s,hs⟩=>by rw[<-hs,show s=0 from Fin.ext (by omega)],fun hx=>⟨0,hx.symm⟩⟩
       rw[this,card_singleton]
      have hw:(univ.image w).card=0:=by simp
      omega
     rw[a5];simp
    rw[a4,pow_zero,mul_one,div_self (Nat.cast_pos.mpr (hm t)).ne']
   simp_rw[h0,yR];exact tendsto_const_nhds
  | succ q=>
   have a6:Tendsto (fun t=>(n t:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hn_top
   have a7:Tendsto m atTop atTop:=by
    have a8:Tendsto (fun t=>(m t:ℝ)) atTop atTop:=by
     have:=hmn.pos_mul_atTop hγ a6
     exact this.congr fun t=>div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn t)).ne'
    exact tendsto_natCast_atTop_iff.mp a8
   have a9:Tendsto (fun t=>(n t:ℝ)/(m t:ℝ)) atTop (nhds (1/γ)):=by
    rw[one_div];exact (hmn.inv₀ hγ.ne').congr fun t=>inv_div _ _
   let b4:ℕ->ℝ:=fun t=>
    (∑ k∈range (q+1),(vn k (n t) (m t):ℝ)*(vn (q - k) (m t) (n t):ℝ)) /((m t:ℝ)*(n t:ℝ)^(q+1))
   have b5:Tendsto b4 atTop (nhds (yQ γ (q+1))):=by
    have b6:∀ t,b4 t=(vn 0 (n t) (m t):ℝ)/(n t:ℝ)*((vn q (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^q))+∑ k∈range q,((m t:ℝ)/(n t:ℝ))^(k+1)*((vn (k+1) (n t) (m t):ℝ)/((n t:ℝ)*(m t:ℝ)^(k+1)))*((vn (q - 1 - k) (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^(q - 1 - k))):=fun t=>by
     dsimp[b4];rw[sum_range_succ',add_div,sum_div,add_comm];have b7:(m t:ℝ)≠0:=(Nat.cast_pos.mpr (hm t)).ne';have b8:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne';congr 1
     ·rw[Nat.sub_zero,pow_succ];field_simp[b7,b8]
     ·refine sum_congr rfl fun k hk=>?_
      have b9:k< q:=mem_range.mp hk
      have c4:q - (k+1)=q - 1 - k:=by omega
      rw[c4]
      have c5:(n t:ℝ)^(q+1)=(n t:ℝ)*(n t:ℝ)^(k+1)*(n t:ℝ)^(q - 1 - k):=by
       rw[<-pow_succ',<-pow_add];congr 1;omega
      rw[c5,div_pow];field_simp[b7,b8]
    refine Tendsto.congr (fun t=>(b6 t).symm) ?_
    have c6:Tendsto (fun t=>(vn 0 (n t) (m t):ℝ)/(n t:ℝ)) atTop (nhds 1):=by
     simpa[yR] using ih 0 (by omega) (1/γ) n m (one_div_pos.mpr hγ) hn hm a7 a9
    have c7:=ih q (by omega) γ m n hγ hm hn hn_top hmn
    have c8:Tendsto (fun t=>(vn 0 (n t) (m t):ℝ)/(n t:ℝ)*((vn q (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^q)))
      atTop (nhds (yQ γ q)):=by
     simpa using c6.mul c7
    have c9:Tendsto (fun t=>∑ k∈range q,((m t:ℝ)/(n t:ℝ))^(k+1)*((vn (k+1) (n t) (m t):ℝ)/((n t:ℝ)*(m t:ℝ)^(k+1)))*((vn (q - 1 - k) (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^(q - 1 - k))))
      atTop (nhds (γ*∑ k∈range q,yQ γ (k+1)*yQ γ (q - 1 - k))):=by
     rw[mul_sum];refine tendsto_finsetSum _ fun k hk=>?_;have b9:k< q:=mem_range.mp hk;have d0:=hmn.pow (k+1);have d1:=ih (k+1) (by omega) (1/γ) n m (one_div_pos.mpr hγ) hn hm a7 a9;have d2:=ih (q - 1 - k) (by omega) γ m n hγ hm hn hn_top hmn;have d3:=(d0.mul d1).mul d2
     have d4:γ^(k+1)*yQ (1/γ) (k+1)*yQ γ (q - 1 - k)=γ*(yQ γ (k+1)*yQ γ (q - 1 - k)):=by
      rw[v3 hγ (by omega),mul_assoc]
     rwa[d4] at d3
    rw[yS];exact c8.add c9
   let d5:ℕ->ℝ:=fun t=>
    ((q+1:ℕ):ℝ)*(((q+2:ℕ):ℝ)^(2*q+3)*(max (m t:ℝ) (n t:ℝ))^(q+1)) /((m t:ℝ)*(n t:ℝ)^(q+1))
   have d6:Tendsto d5 atTop (nhds 0):=by
    have d7:∀ t,d5 t=(((q+1:ℕ):ℝ)*((q+2:ℕ):ℝ)^(2*q+3))*((max ((m t:ℝ)/(n t:ℝ)) 1)^(q+1)*((m t:ℝ)/(n t:ℝ))⁻¹*(n t:ℝ)⁻¹):=fun t=>by
     have d8:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (hm t);have d9:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
     have e3:max (m t:ℝ) (n t:ℝ)=max ((m t:ℝ)/(n t:ℝ)) 1*(n t:ℝ):=by
      rw[max_mul_of_nonneg _ _ d9.le,div_mul_cancel₀ _ d9.ne',one_mul]
     dsimp[d5];rw[e3,mul_pow];field_simp[d8.ne',d9.ne']
    refine Tendsto.congr (fun t=>(d7 t).symm) ?_
    have h1:Tendsto (fun t=>(max ((m t:ℝ)/(n t:ℝ)) 1)^(q+1)*((m t:ℝ)/(n t:ℝ))⁻¹*(n t:ℝ)⁻¹) atTop (nhds 0):=by
     have e4:=(hmn.max (tendsto_const_nhds (x:=(1:ℝ)))).pow (q+1);have e5:=hmn.inv₀ hγ.ne';have e6:=tendsto_inv_atTop_zero.comp a6;simpa only[mul_zero,Function.comp_apply] using (e4.mul e5).mul e6
    simpa only[mul_zero] using h1.const_mul (((q+1:ℕ):ℝ)*((q+2:ℕ):ℝ)^(2*q+3))
   have e7:∀ t,(vn (q+1) (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^(q+1))<=b4 t:=fun t=>by
    have e8:=vp q (m t) (n t)
    have e9:(vn (q+1) (m t) (n t):ℝ)<=∑ k∈range (q+1),(vn k (n t) (m t):ℝ)*(vn (q - k) (m t) (n t):ℝ):=by
     exact_mod_cast e8
    exact div_le_div_of_nonneg_right e9 (by positivity)
   have f3:∀ t,b4 t - d5 t<=(vn (q+1) (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^(q+1)):=fun t=>by
    have e8:=vq (q:=q) (hm t) (hn t)
    have e9:(∑ k∈range (q+1),(vn k (n t) (m t):ℝ)*(vn (q - k) (m t) (n t):ℝ))<=(vn (q+1) (m t) (n t):ℝ)+((q+1:ℕ):ℝ)*(((q+2:ℕ):ℝ)^(2*q+3)*(max (m t:ℝ) (n t:ℝ))^(q+1)):=by
     have e3:((max (m t) (n t):ℕ):ℝ)=max (m t:ℝ) (n t:ℝ):=Nat.cast_max _ _;rw[<-e3];exact_mod_cast e8
    have f4:=div_le_div_of_nonneg_right e9 (show 0<=(m t:ℝ)*(n t:ℝ)^(q+1) by positivity);rw[add_div] at f4;dsimp[b4,d5];linarith
   have f5:Tendsto (fun t=>b4 t - d5 t) atTop (nhds (yQ γ (q+1))):=by
    simpa only[sub_zero] using b5.sub d6
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le f5 b5 f3 e7
lemma vs (r:ℕ) (closed:Bool) {p γ ε:ℝ}
  (hp0:0< p) (hp1:p< 1) (hγ:0< γ) (hε:0< ε)
  (m n:ℕ->ℕ) (hm:∀ t,1<=m t) (hn:∀ t,1<=n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    ε< |(∑ u:Fin (r+1)->Fin (m t),∑ w:Fin r->Fin (n t),if (closed=true->u 0=u (Fin.last r)) then
        ∏ s:Fin (2*r),z5 p a (v4 u w s).1 (v4 u w s).2 else 0) /
       ((m t:ℝ)*(n t:ℝ)^r) - (p*(1 - p))^r*yQ γ r|))
   atTop (nhds 0):=by
 classical
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 have a4:v<=1:=by dsimp[v];nlinarith
 let a5:=fun t (u:Fin (r+1)->Fin (m t))=>(closed=true->u 0=u (Fin.last r))
 let a6:=fun t (a:Sample (m t) (n t))=>
  (∑ u:Fin (r+1)->Fin (m t),∑ w:Fin r->Fin (n t),if a5 t u then ∏ s:Fin (2*r),z5 p a (v4 u w s).1 (v4 u w s).2 else 0) /((m t:ℝ)*(n t:ℝ)^r)
 let μ:=fun t=>z4 p (a6 t)
 have a7:Tendsto (fun t=>(n t:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp hn_top
 have hμ_tend:Tendsto μ atTop (nhds (v^r*yQ γ r)):=by
  let a8:ℕ->ℝ:=fun t=>
   (((r+1:ℕ):ℝ)^(2*r+1)*(max (m t:ℝ) (n t:ℝ))^r)/((m t:ℝ)*(n t:ℝ)^r)
  have a9:∀ t,|μ t - v^r*((vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r))| <=a8 t:=by
   intro t;have b4:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (hm t);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
   have b6:0< (m t:ℝ)*(n t:ℝ)^r:=by positivity
   let b7:=univ.filter fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>a5 t q.1
   let b8:=univ.filter fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>vl q.1 q.2
   have b9:b8⊆b7:=fun q hq=>mem_filter.mpr
    ⟨mem_univ _,fun _=>(vm (mem_filter.mp hq).2).2.2⟩
   have hμ_eq:μ t=(∑ q∈b7,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2)) /((m t:ℝ)*(n t:ℝ)^r):=by
    dsimp[μ,a6];simp_rw[div_eq_inv_mul];rw[ze,<-div_eq_inv_mul];simp_rw[zf]
    rw[<-Fintype.sum_prod_type (f:=fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>
     z4 p (fun a=>if a5 t q.1 then ∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2 else 0))]
    have h1:∀ q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t)),z4 p (fun a=>if a5 t q.1 then ∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2 else 0)=if a5 t q.1 then z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2) else 0:=fun q=>by
     by_cases h:a5 t q.1 <;> simp[h,zb]
    simp_rw[h1];rw[<-sum_filter,div_eq_inv_mul]
   have c4:(∑ q∈b8,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2))=v^r*(vn r (m t) (n t):ℝ):=by
    have c5:∀ q∈b8,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2)=v^r:=fun q hq=>by
     rcases vm (mem_filter.mp hq).2 with ⟨hE,h02,_⟩;rw[va p (v4 q.1 q.2) h02,hE]
    rw[sum_congr rfl c5,sum_const,nsmul_eq_mul,mul_comm];rfl
   rw[hμ_eq,mul_div_assoc',<-sub_div,<-c4,<-sum_sdiff b9,add_sub_cancel_right,abs_div,abs_of_pos b6]
   refine div_le_div_of_nonneg_right ?_ b6.le
   let c6:=(b7 \ b8).filter fun q=>∀ i j,zu (v4 q.1 q.2) i j≠1
   have c7:∑ q∈b7 \ b8,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2)=∑ q∈c6,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2):=by
    symm;refine sum_subset (filter_subset _ _) fun q hq hnot=>?_
    have h1:∃ i j,zu (v4 q.1 q.2) i j=1:=by
     by_contra hall;push Not at hall
     exact hnot (mem_filter.mpr ⟨hq,hall⟩)
    exact zx p (v4 q.1 q.2) h1
   rw[c7]
   have c8:c6⊆univ.filter fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>
     (univ.image q.1).card+(univ.image q.2).card<=r:=by
    intro q hq;rcases mem_filter.mp hq with ⟨hsdiff,hno1⟩;have c9:¬ vl q.1 q.2:=fun ht=>(Finset.mem_sdiff.mp hsdiff).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)
    have d0:(univ.image (v4 q.1 q.2)).card<=r:=
     vk (v4 q.1 q.2) hno1
    have d1:(univ.image q.1).card+(univ.image q.2).card<=r+1:=
     (vg q.1 q.2).trans (Nat.add_le_add_right d0 1)
    exact mem_filter.mpr ⟨mem_univ _,by by_contra hgt;exact c9 ⟨by omega,hno1⟩⟩
   calc |∑ q∈c6,z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2)|
       <=∑ q∈c6,|z4 p (fun a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2)|:=
         abs_sum_le_sum_abs _ _
     _ <=∑ _q∈c6,(1:ℝ):=sum_le_sum fun q hq=>
         (zy hp0.le hp1.le (v4 q.1 q.2) (mem_filter.mp hq).2).trans
           (pow_le_one₀ hv.le a4)
     _ =(c6.card:ℝ):=by simp
     _ <=(((r+1:ℕ):ℝ)^(2*r+1)*(max (m t:ℝ) (n t:ℝ))^r):=by
         have d2:=(card_le_card c8).trans (vd (a:=r+1) (b:=r) (V:=r) (hm t) (hn t));have d3:((max (m t) (n t):ℕ):ℝ)=max (m t:ℝ) (n t:ℝ):=Nat.cast_max _ _
         rw[<-d3];exact_mod_cast (show c6.card<=(r+1)^(2*r+1)*(max (m t) (n t))^r by
           simpa only[show r+1+r=2*r+1 by omega] using d2)
  have d4:Tendsto a8 atTop (nhds 0):=by
   have d5:∀ t,a8 t=(((r+1:ℕ):ℝ)^(2*r+1))*((max ((m t:ℝ)/(n t:ℝ)) 1)^r*((m t:ℝ)/(n t:ℝ))⁻¹*(n t:ℝ)⁻¹):=fun t=>by
    have b4:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (hm t);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
    have d3:max (m t:ℝ) (n t:ℝ)=max ((m t:ℝ)/(n t:ℝ)) 1*(n t:ℝ):=by
     rw[max_mul_of_nonneg _ _ b5.le,div_mul_cancel₀ _ b5.ne',one_mul]
    dsimp[a8];rw[d3,mul_pow];field_simp[b4.ne',b5.ne']
   refine Tendsto.congr (fun t=>(d5 t).symm) ?_
   have h1:Tendsto (fun t=>(max ((m t:ℝ)/(n t:ℝ)) 1)^r*((m t:ℝ)/(n t:ℝ))⁻¹*(n t:ℝ)⁻¹) atTop (nhds 0):=by
    simpa only[mul_zero,Function.comp_apply] using (((hmn.max tendsto_const_nhds).pow r).mul (hmn.inv₀ hγ.ne')).mul
     (tendsto_inv_atTop_zero.comp a7)
   simpa only[mul_zero] using h1.const_mul (((r+1:ℕ):ℝ)^(2*r+1))
  have d6:=(vr r γ m n hγ hm hn hn_top hmn).const_mul (v^r);rw[Metric.tendsto_atTop] at d6 d4 ⊢;intro δ hδ;rcases d6 (δ/2) (by positivity) with ⟨K1,hK1⟩;rcases d4 (δ/2) (by positivity) with ⟨K2,hK2⟩;refine ⟨max K1 K2,fun t ht=>?_⟩;have d7:=hK1 t (le_trans (le_max_left _ _) ht);have d8:=hK2 t (le_trans (le_max_right _ _) ht);rw[Real.dist_eq] at d7 d8 ⊢;rw[sub_zero,abs_of_nonneg (show 0<=a8 t by dsimp[a8];positivity)] at d8
  have d9:=abs_add_le (μ t - v^r*((vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r)))
   (v^r*((vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r)) - v^r*yQ γ r)
  have e3:μ t - v^r*yQ γ r=(μ t - v^r*((vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r)))+(v^r*((vn r (m t) (n t):ℝ)/((m t:ℝ)*(n t:ℝ)^r)) - v^r*yQ γ r):=by ring
  rw[e3];linarith [a9 t]
 have e4:Tendsto (fun t=>z4 p (fun a=>(a6 t a - μ t)^2)) atTop (nhds 0):=by
  let e5:ℕ->ℝ:=fun t=>
   2*(((2*r+2:ℕ):ℝ)^(4*r+2)*(max (m t:ℝ) (n t:ℝ))^(2*r+1)) /(((m t:ℝ)*(n t:ℝ)^r)^2)
  have e6:∀ t,z4 p (fun a=>(a6 t a - μ t)^2)<=e5 t:=by
   intro t
   let D:=(m t:ℝ)*(n t:ℝ)^r
   have b4:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (hm t);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
   have e7:0< D:=by dsimp[D];positivity
   let b7:=univ.filter fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>a5 t q.1
   let Xw:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))->Sample (m t) (n t)->ℝ:=
    fun q a=>∏ s:Fin (2*r),z5 p a (v4 q.1 q.2 s).1 (v4 q.1 q.2 s).2
   have e8:∀ a,a6 t a - μ t=(∑ q∈b7,(Xw q a - z4 p (Xw q)))/D:=fun a=>by
    dsimp[a6,μ,D]
    have h1:(∑ u:Fin (r+1)->Fin (m t),∑ w:Fin r->Fin (n t),if a5 t u then ∏ s:Fin (2*r),z5 p a (v4 u w s).1 (v4 u w s).2 else 0)=∑ q∈b7,Xw q a:=by
     rw[<-Fintype.sum_prod_type (f:=fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>
      if a5 t q.1 then Xw q a else 0)]
     simp[b7,sum_filter]
    have h2:z4 p (a6 t)=(∑ q∈b7,z4 p (Xw q))/D:=by
     dsimp[a6,D]
     have e9:∀ b,(∑ u:Fin (r+1)->Fin (m t),∑ w:Fin r->Fin (n t),if a5 t u then ∏ s:Fin (2*r),z5 p b (v4 u w s).1 (v4 u w s).2 else 0) /((m t:ℝ)*(n t:ℝ)^r)=((m t:ℝ)*(n t:ℝ)^r)⁻¹*∑ q∈b7,Xw q b:=fun b=>by
      rw[div_eq_inv_mul];congr 1
      rw[<-Fintype.sum_prod_type (f:=fun q:(Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))=>
       if a5 t q.1 then Xw q b else 0)]
      simp[b7,sum_filter]
     simp_rw[e9,ze,zf,<-div_eq_inv_mul]
    rw[h1,h2,<-sub_div,sum_sub_distrib]
   have f3:z4 p (fun a=>(a6 t a - μ t)^2)=(∑ q1∈b7,∑ q2∈b7,(z4 p (fun a=>Xw q1 a*Xw q2 a) - z4 p (Xw q1)*z4 p (Xw q2)))/D^2:=by
    have h1:∀ a,(a6 t a - μ t)^2=(D^2)⁻¹*∑ q1∈b7,∑ q2∈b7,(Xw q1 a - z4 p (Xw q1))*(Xw q2 a - z4 p (Xw q2)):=fun a=>by
     rw[e8 a,div_pow,div_eq_inv_mul];congr 1;rw[sq,sum_mul];refine sum_congr rfl fun q1 _=>mul_sum ..
    simp_rw[h1,ze,zf,<-div_eq_inv_mul];congr 1;refine sum_congr rfl fun q1 _=>sum_congr rfl fun q2 _=>?_
    have f4:∀ a,(Xw q1 a - z4 p (Xw q1))*(Xw q2 a - z4 p (Xw q2))=Xw q1 a*Xw q2 a - z4 p (Xw q1)*Xw q2 a - z4 p (Xw q2)*Xw q1 a+z4 p (Xw q1)*z4 p (Xw q2):=fun a=>by ring
    simp_rw[f4,zc,zd,ze,zb];ring
   rw[f3];refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
   let NZ:=(b7 ×ˢ b7).filter fun qq=>
    ¬ Disjoint (univ.image (v4 qq.1.1 qq.1.2)) (univ.image (v4 qq.2.1 qq.2.2))/\
    ((∀ i j,zu (Fin.append (v4 qq.1.1 qq.1.2) (v4 qq.2.1 qq.2.2)) i j≠1)\/((∀ i j,zu (v4 qq.1.1 qq.1.2) i j≠1)/\(∀ i j,zu (v4 qq.2.1 qq.2.2) i j≠1)))
   have f5:(∑ q1∈b7,∑ q2∈b7,(z4 p (fun a=>Xw q1 a*Xw q2 a) - z4 p (Xw q1)*z4 p (Xw q2)))=∑ qq∈NZ,(z4 p (fun a=>Xw qq.1 a*Xw qq.2 a) - z4 p (Xw qq.1)*z4 p (Xw qq.2)):=by
    rw[<-sum_product']
    symm;refine sum_subset (filter_subset _ _) fun ⟨q1,q2⟩ hmem hnot=>?_
    by_cases hdisj:Disjoint (univ.image (v4 q1.1 q1.2)) (univ.image (v4 q2.1 q2.2))
    ·rw[vb p (v4 q1.1 q1.2) (v4 q2.1 q2.2) hdisj,sub_self]
    ·have f6:¬ ((∀ i j,zu (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2)) i j≠1)\/((∀ i j,zu (v4 q1.1 q1.2) i j≠1)/\(∀ i j,zu (v4 q2.1 q2.2) i j≠1))):=
      fun h=>hnot (mem_filter.mpr ⟨hmem,hdisj,h⟩)
     push Not at f6;rcases f6 with ⟨⟨i0,j0,h1a⟩,h1b⟩
     have f7:z4 p (fun a=>Xw q1 a*Xw q2 a)=0:=by
      have f8:∀ a,Xw q1 a*Xw q2 a=∏ s:Fin (2*r+2*r),z5 p a
         (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2) s).1
         (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2) s).2:=fun a=>by
       dsimp[Xw];rw[Fin.prod_univ_add];congr 1
       ·refine prod_congr rfl fun s _=>?_;rw[Fin.append_left]
       ·refine prod_congr rfl fun s _=>?_;rw[Fin.append_right]
      simp_rw[f8];exact zx p _ ⟨i0,j0,h1a⟩
     have f9:z4 p (Xw q1)*z4 p (Xw q2)=0:=by
      by_cases hq1:∀ i j,zu (v4 q1.1 q1.2) i j≠1
      ·rcases h1b hq1 with ⟨i1,j1,hq2⟩
       rw[zx p (v4 q2.1 q2.2) ⟨i1,j1,hq2⟩,mul_zero]
      ·push Not at hq1;rcases hq1 with ⟨i1,j1,hq1'⟩
       rw[zx p (v4 q1.1 q1.2) ⟨i1,j1,hq1'⟩,zero_mul]
     rw[f7,f9,sub_zero]
   rw[f5]
   have g0:∀ qq∈NZ,
     |z4 p (fun a=>Xw qq.1 a*Xw qq.2 a) - z4 p (Xw qq.1)*z4 p (Xw qq.2)| <=2:=fun qq _=>by
    have h1:∀ {L:ℕ} (f:Fin L->Fin (m t) × Fin (n t)),
      |z4 p (fun a=>∏ s:Fin L,z5 p a (f s).1 (f s).2)| <=1:=fun f=>by
     by_cases h:∀ i j,zu f i j≠1
     ·exact (zy hp0.le hp1.le f h).trans (pow_le_one₀ hv.le a4)
     ·push Not at h;rcases h with ⟨i,j,hij⟩
      rw[zx p f ⟨i,j,hij⟩,abs_zero];exact zero_le_one
    have ha:|z4 p (fun a=>Xw qq.1 a*Xw qq.2 a)| <=1:=by
     have f8:∀ a,Xw qq.1 a*Xw qq.2 a=∏ s:Fin (2*r+2*r),z5 p a
        (Fin.append (v4 qq.1.1 qq.1.2) (v4 qq.2.1 qq.2.2) s).1
        (Fin.append (v4 qq.1.1 qq.1.2) (v4 qq.2.1 qq.2.2) s).2:=fun a=>by
      dsimp[Xw];rw[Fin.prod_univ_add];congr 1
      ·refine prod_congr rfl fun s _=>?_;rw[Fin.append_left]
      ·refine prod_congr rfl fun s _=>?_;rw[Fin.append_right]
     simp_rw[f8];exact h1 _
    have hb:|z4 p (Xw qq.1)*z4 p (Xw qq.2)| <=1:=by
     rw[abs_mul];exact mul_le_one₀ (h1 _) (abs_nonneg _) (h1 _)
    linarith [abs_sub (z4 p (fun a=>Xw qq.1 a*Xw qq.2 a)) (z4 p (Xw qq.1)*z4 p (Xw qq.2))]
   let g1:((Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t))) × ((Fin (r+1)->Fin (m t)) × (Fin r->Fin (n t)))->(Fin (r+1+(r+1))->Fin (m t)) × (Fin (r+r)->Fin (n t)):=fun qq=>
    (Fin.append qq.1.1 qq.2.1,Fin.append qq.1.2 qq.2.2)
   have g2:Function.Injective g1:=by
    rintro ⟨⟨u1A,w1A⟩,⟨u2A,w2A⟩⟩ ⟨⟨u1B,w1B⟩,⟨u2B,w2B⟩⟩ d5
    have hU:=congrArg Prod.fst d5;have hW:=congrArg Prod.snd d5;refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    ·funext i;have h:=congrFun hU (Fin.castAdd (r+1) i);dsimp only[g1] at h;rwa[Fin.append_left,Fin.append_left] at h
    ·funext i;have h:=congrFun hW (Fin.castAdd r i);dsimp only[g1] at h;rwa[Fin.append_left,Fin.append_left] at h
    ·funext i;have h:=congrFun hU (Fin.natAdd (r+1) i);dsimp only[g1] at h;rwa[Fin.append_right,Fin.append_right] at h
    ·funext i;have h:=congrFun hW (Fin.natAdd r i);dsimp only[g1] at h;rwa[Fin.append_right,Fin.append_right] at h
   have g3:NZ.image g1⊆univ.filter fun p:(Fin (r+1+(r+1))->Fin (m t)) × (Fin (r+r)->Fin (n t))=>
     (univ.image p.1).card+(univ.image p.2).card<=2*r+1:=by
    intro x hx;rcases mem_image.mp hx with ⟨⟨q1,q2⟩,hqq,rfl⟩;rcases (mem_filter.mp hqq).2 with ⟨hshare,hcase⟩
    have g4:univ.image (Fin.append q1.1 q2.1)=univ.image q1.1∪univ.image q2.1:=by
     ext y;simp only[mem_union,mem_image,mem_univ,true_and];constructor
     ·rintro ⟨s,rfl⟩;refine Fin.addCases (fun a=>Or.inl ⟨a,by rw[Fin.append_left]⟩)
       (fun b=>Or.inr ⟨b,by rw[Fin.append_right]⟩) s
     ·rintro (⟨a,rfl⟩ | ⟨b,rfl⟩)
      ·exact ⟨Fin.castAdd _ a,by rw[Fin.append_left]⟩
      ·exact ⟨Fin.natAdd _ b,by rw[Fin.append_right]⟩
    have g5:univ.image (Fin.append q1.2 q2.2)=univ.image q1.2∪univ.image q2.2:=by
     ext y;simp only[mem_union,mem_image,mem_univ,true_and];constructor
     ·rintro ⟨s,rfl⟩;refine Fin.addCases (fun a=>Or.inl ⟨a,by rw[Fin.append_left]⟩)
       (fun b=>Or.inr ⟨b,by rw[Fin.append_right]⟩) s
     ·rintro (⟨a,rfl⟩ | ⟨b,rfl⟩)
      ·exact ⟨Fin.castAdd _ a,by rw[Fin.append_left]⟩
      ·exact ⟨Fin.natAdd _ b,by rw[Fin.append_right]⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩;dsimp[g1];rw[g4,g5];have g6:=vh q1.1 q1.2 q2.1 q2.2 hshare;rcases hcase with h12 | ⟨h1,h2⟩
    ·have g7:univ.image (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2))=univ.image (v4 q1.1 q1.2)∪univ.image (v4 q2.1 q2.2):=by
      ext e;simp only[mem_union,mem_image,mem_univ,true_and];constructor
      ·rintro ⟨s,rfl⟩;refine Fin.addCases (fun a=>Or.inl ⟨a,by rw[Fin.append_left]⟩)
        (fun b=>Or.inr ⟨b,by rw[Fin.append_right]⟩) s
      ·rintro (⟨a,rfl⟩ | ⟨b,rfl⟩)
       ·exact ⟨Fin.castAdd _ a,by rw[Fin.append_left]⟩
       ·exact ⟨Fin.natAdd _ b,by rw[Fin.append_right]⟩
     have g8:(univ.image (v4 q1.1 q1.2)∪univ.image (v4 q2.1 q2.2)).card<=2*r:=by
      rw[<-g7]
      let f':Fin (2*(2*r))->Fin (m t) × Fin (n t):=fun s=>
       Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2) ⟨s.val,by omega⟩
      have g9:univ.image (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2))=univ.image f':=by
       ext e;simp only[mem_image,mem_univ,true_and,f'];exact ⟨fun ⟨s,hs⟩=>⟨⟨s.val,by omega⟩,hs⟩,fun ⟨s,hs⟩=>⟨⟨s.val,by omega⟩,hs⟩⟩
      have h8:∀ i j,zu f' i j≠1:=fun i j=>by
       have d5:zu f' i j=zu (Fin.append (v4 q1.1 q1.2) (v4 q2.1 q2.2)) i j:=by
        unfold zu;refine card_bij (fun s _=>(⟨s.val,by omega⟩:Fin (2*r+2*r)))
         (fun s hs=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩)
         (fun _ _ _ _ h=>Fin.ext (by simpa using congrArg Fin.val h))
         (fun s hs=>⟨⟨s.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,rfl⟩)
       rw[d5];exact h12 i j
      rw[g9];exact vk f' h8
     omega
    ·have e9:=vk (v4 q1.1 q1.2) h1
     have h9:=vk (v4 q2.1 q2.2) h2;have j3:=card_union_le (univ.image (v4 q1.1 q1.2)) (univ.image (v4 q2.1 q2.2));omega
   have j4:NZ.card<=(2*r+2)^(4*r+2)*(max (m t) (n t))^(2*r+1):=by
    rw[<-card_image_of_injective NZ g2]
    have d2:=(card_le_card g3).trans
     (vd (a:=r+1+(r+1)) (b:=r+r) (V:=2*r+1) (hm t) (hn t))
    simpa only[show r+1+(r+1)+(r+r)=4*r+2 by omega,show 2*r+1+1=2*r+2 by omega] using d2
   calc (∑ qq∈NZ,(z4 p (fun a=>Xw qq.1 a*Xw qq.2 a) - z4 p (Xw qq.1)*z4 p (Xw qq.2)))
       <=|∑ qq∈NZ,(z4 p (fun a=>Xw qq.1 a*Xw qq.2 a) - z4 p (Xw qq.1)*z4 p (Xw qq.2))|:=
         le_abs_self _
     _ <=∑ qq∈NZ,|z4 p (fun a=>Xw qq.1 a*Xw qq.2 a) - z4 p (Xw qq.1)*z4 p (Xw qq.2)|:=
         abs_sum_le_sum_abs _ _
     _ <=∑ _qq∈NZ,(2:ℝ):=sum_le_sum g0
     _ =2*(NZ.card:ℝ):=by simp[sum_const,nsmul_eq_mul,mul_comm]
     _ <=2*(((2*r+2:ℕ):ℝ)^(4*r+2)*(max (m t:ℝ) (n t:ℝ))^(2*r+1)):=by
         refine mul_le_mul_of_nonneg_left ?_ zero_le_two;have d3:((max (m t) (n t):ℕ):ℝ)=max (m t:ℝ) (n t:ℝ):=Nat.cast_max _ _;rw[<-d3];exact_mod_cast j4
  have j5:Tendsto e5 atTop (nhds 0):=by
   have d5:∀ t,e5 t=(2*((2*r+2:ℕ):ℝ)^(4*r+2))*((max ((m t:ℝ)/(n t:ℝ)) 1)^(2*r+1)*(((m t:ℝ)/(n t:ℝ))^2)⁻¹*(n t:ℝ)⁻¹):=fun t=>by
    have b4:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (hm t);have b5:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t)
    have d3:max (m t:ℝ) (n t:ℝ)=max ((m t:ℝ)/(n t:ℝ)) 1*(n t:ℝ):=by
     rw[max_mul_of_nonneg _ _ b5.le,div_mul_cancel₀ _ b5.ne',one_mul]
    dsimp[e5];rw[d3,mul_pow,mul_pow,<-pow_mul,mul_comm r 2,pow_succ (n t:ℝ) (2*r)];field_simp[b4.ne',b5.ne']
   refine Tendsto.congr (fun t=>(d5 t).symm) ?_
   have h1:Tendsto (fun t=>(max ((m t:ℝ)/(n t:ℝ)) 1)^(2*r+1)*(((m t:ℝ)/(n t:ℝ))^2)⁻¹*(n t:ℝ)⁻¹) atTop (nhds 0):=by
    simpa only[mul_zero,Function.comp_apply] using (((hmn.max tendsto_const_nhds).pow (2*r+1)).mul
     ((hmn.pow 2).inv₀ (by positivity))).mul (tendsto_inv_atTop_zero.comp a7)
   simpa only[mul_zero] using h1.const_mul (2*((2*r+2:ℕ):ℝ)^(4*r+2))
  exact squeeze_zero (fun t=>zg hp0.le hp1.le fun a=>sq_nonneg _) e6 j5
 have hev_μ:∀ᶠ t in atTop,|μ t - v^r*yQ γ r| <=ε/2:=
  Metric.tendsto_atTop.mp hμ_tend (ε/2) (by positivity) |>.elim fun K hK=>
   Filter.eventually_atTop.mpr ⟨K,fun t ht=>(Real.dist_eq _ _ ▸ hK t ht).le⟩
 have j6:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>ε< |a6 t a - v^r*yQ γ r|)<=z4 p (fun a=>(a6 t a - μ t)^2)/(ε/2)^2:=by
  filter_upwards [hev_μ] with t hμt
  have j7:eventProb p (fun a:Sample (m t) (n t)=>ε< |a6 t a - v^r*yQ γ r|)<=eventProb p (fun a:Sample (m t) (n t)=>ε/2< |a6 t a - μ t|):=by
   refine zj hp0.le hp1.le fun a ha=>?_;have d9:=abs_add_le (a6 t a - μ t) (μ t - v^r*yQ γ r)
   have:a6 t a - v^r*yQ γ r=(a6 t a - μ t)+(μ t - v^r*yQ γ r):=by ring
   rw[this] at ha;linarith
  have j8:=zo hp0.le hp1.le (by positivity:0< ε/2) (a6 t) (μ t);rw[le_div_iff₀ (by positivity)]
  have:=mul_le_mul_of_nonneg_left j7 (sq_nonneg (ε/2))
  linarith
 have j9:Tendsto (fun t=>z4 p (fun a=>(a6 t a - μ t)^2)/(ε/2)^2) atTop (nhds 0):=by
  simpa only[zero_div] using e4.div_const ((ε/2)^2)
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) j6 j9
lemma vt (q:ℕ) {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ)
  (hε:0< ε) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    ε< |((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q) - (p*(1 - p))^q*yQ γ q|)) atTop (nhds 0):=by
 have h:=vs q true hp0 hp1 hγ hε m n
  (fun t=>by have:=hm t;omega) hn hn_top hmn
 refine h.congr fun t=>?_;congr 1;funext a;simp only[v7,true_implies]
lemma vu (q:ℕ) {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1)
  (hγ:0< γ) (hε:0< ε) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    let y:Fin (m t)->ℝ:=fun i=>(∑ j:Fin (n t),z5 p a i j)/(n t:ℝ)
    ε< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^q)*ᵥ y)/(n t:ℝ)^q - (p*(1 - p))^(q+1)*γ*yQ γ (q+1)|)) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have a4:Tendsto m atTop atTop:=by
  have a5:Tendsto (fun t=>(m t:ℝ)) atTop atTop:=
   (hmn.pos_mul_atTop hγ (tendsto_natCast_atTop_atTop.comp hn_top)).congr fun t=>
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn t)).ne'
  exact tendsto_natCast_atTop_iff.mp a5
 have a6:Tendsto (fun t=>(n t:ℝ)/(m t:ℝ)) atTop (nhds (1/γ)):=by
  rw[one_div];exact (hmn.inv₀ hγ.ne').congr fun t=>inv_div _ _
 let L0:=v^(q+1)*yQ (1/γ) (q+1)
 have a7:L0*γ^(q+1)=v^(q+1)*γ*yQ γ (q+1):=by
  dsimp[L0];rw[mul_assoc,mul_comm (yQ _ _),v3 hγ (by omega)];ring
 let δ:ℝ:=ε/(2*(2*γ)^(q+1))
 have hδ:0< δ:=by positivity
 have a8:=vs (q+1) false hp0 hp1 (one_div_pos.mpr hγ) hδ n m
  hn (fun t=>by have:=hm t;omega) a4 a6
 have a9:∀ᶠ t in atTop,((m t:ℝ)/(n t:ℝ))^(q+1)<=(2*γ)^(q+1)/\
   |L0*(((m t:ℝ)/(n t:ℝ))^(q+1) - γ^(q+1))| <=ε/2:=by
  have b4:=hmn.pow (q+1)
  have h1:∀ᶠ t in atTop,((m t:ℝ)/(n t:ℝ))^(q+1)<=(2*γ)^(q+1):=
   (hmn.eventually (ge_mem_nhds (by linarith:γ< 2*γ))).mono fun t ht=>
    pow_le_pow_left₀ (by positivity) ht _
  have h2:∀ᶠ t in atTop,|L0*(((m t:ℝ)/(n t:ℝ))^(q+1) - γ^(q+1))| <=ε/2:=by
   have b5:Tendsto (fun t=>L0*(((m t:ℝ)/(n t:ℝ))^(q+1) - γ^(q+1))) atTop (nhds 0):=by
    simpa only[sub_self,mul_zero] using (b4.sub (tendsto_const_nhds (x:=γ^(q+1)))).const_mul L0
   rcases (Metric.tendsto_atTop.mp b5) (ε/2) (by positivity) with ⟨K,hK⟩
   exact Filter.eventually_atTop.mpr ⟨K,fun t ht=>by
    have hk:=hK t ht;rw[Real.dist_eq,sub_zero] at hk;exact hk.le⟩
  exact h1.and h2
 have b6:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>
    let y:Fin (m t)->ℝ:=fun i=>(∑ j:Fin (n t),z5 p a i j)/(n t:ℝ)
    ε< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^q)*ᵥ y)/(n t:ℝ)^q - v^(q+1)*γ*yQ γ (q+1)|)<=
   eventProb p (fun b:Sample (n t) (m t)=>
    δ< |(∑ u:Fin (q+2)->Fin (n t),∑ w:Fin (q+1)->Fin (m t),if (false=true->u 0=u (Fin.last (q+1))) then
        ∏ s:Fin (2*(q+1)),z5 p b (v4 u w s).1 (v4 u w s).2 else 0) /
       ((n t:ℝ)*(m t:ℝ)^(q+1)) - L0|):=by
  filter_upwards [a9] with t ⟨hr_le,herr_le⟩
  conv_rhs=>rw[<-vc p]
  refine zj hp0.le hp1.le fun a ha=>?_
  have b7:(z5 p a)ᵀ=z5 p aᵀ:=by
   ext j i;rfl
  have b8:=v9 (hn t) (z5 p a) q;dsimp only at ha b8;rw[b8,b7,v8] at ha
  let S:=(∑ u:Fin (q+2)->Fin (n t),∑ w:Fin (q+1)->Fin (m t),∏ s:Fin (2*(q+1)),z5 p aᵀ (v4 u w s).1 (v4 u w s).2) /((n t:ℝ)*(m t:ℝ)^(q+1))
  have b9:((∑ u:Fin (q+2)->Fin (n t),∑ w:Fin (q+1)->Fin (m t),∏ s:Fin (2*(q+1)),z5 p aᵀ (v4 u w s).1 (v4 u w s).2)/(n t:ℝ)^2) /(n t:ℝ)^q=S*((m t:ℝ)/(n t:ℝ))^(q+1):=by
   have c4:(n t:ℝ)≠0:=(Nat.cast_pos.mpr (hn t)).ne';have c5:(m t:ℝ)≠0:=(Nat.cast_pos.mpr (by have:=hm t;omega)).ne';dsimp[S];rw[div_pow,pow_succ];field_simp[c4,c5];ring
  rw[b9,<-a7] at ha
  have c6:S*((m t:ℝ)/(n t:ℝ))^(q+1) - L0*γ^(q+1)=(S - L0)*((m t:ℝ)/(n t:ℝ))^(q+1)+L0*(((m t:ℝ)/(n t:ℝ))^(q+1) - γ^(q+1)):=by ring
  rw[c6] at ha
  have c7:=abs_add_le ((S - L0)*((m t:ℝ)/(n t:ℝ))^(q+1))
   (L0*(((m t:ℝ)/(n t:ℝ))^(q+1) - γ^(q+1)))
  rw[abs_mul,abs_of_nonneg (by positivity:0<=((m t:ℝ)/(n t:ℝ))^(q+1))] at c7
  have c8:ε/2< |S - L0| *((m t:ℝ)/(n t:ℝ))^(q+1):=by linarith
  have c9:|S - L0| *((m t:ℝ)/(n t:ℝ))^(q+1)<=|S - L0| *(2*γ)^(q+1):=
   mul_le_mul_of_nonneg_left hr_le (abs_nonneg _)
  have hδ_lt:δ< |S - L0|:=by
   dsimp[δ];rw[div_lt_iff₀ (by positivity)];linarith
  simpa[S,Bool.false_eq_true] using hδ_lt
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) b6 a8
lemma vv {p:ℝ} (hp0:0<=p) (hp1:p<=1)
  {ι:Type*} (s:Finset ι) (m n:ℕ->ℕ) (P:ι->∀ t,Sample (m t) (n t)->Prop)
  (hP:∀ i∈s,Tendsto (fun t=>eventProb p (P i t)) atTop (nhds 0)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>∃ i∈s,P i t a)) atTop (nhds 0):=by
 have a4:Tendsto (fun t=>∑ i∈s,eventProb p (P i t)) atTop (nhds 0):=by
  simpa only[sum_const_zero] using tendsto_finsetSum s hP
 exact squeeze_zero (fun t=>zi hp0 hp1 _)
  (fun t=>zl s hp0 hp1 (fun i a=>P i t a)) a4
lemma vw {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ) (hε:0< ε)
  (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ) <
     p*(1 - p)*(1+sqrt γ)^2 - ε)) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let a4:=v*(1+sqrt γ)^2
 have a5:0< a4:=by dsimp[a4];positivity
 by_cases hneg:a4 - ε<=0
 ·have a6:∀ t,eventProb p (fun a:Sample (m t) (n t)=>
    eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ)< a4 - ε)=0:=fun t=>by
   have a7:(fun a:Sample (m t) (n t)=>
     eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ)< a4 - ε)=fun _=>False:=by
    funext a;apply propext;constructor
    ·intro d9
     have a8:0<=eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ):=
      div_nonneg (zT (asReal a) _) (Nat.cast_nonneg _)
     linarith
    ·exact False.elim
   rw[a7,z8 (P:=fun _=>False)];simp
  change Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ)< a4 - ε)) atTop (nhds 0)
  simp_rw[a6];exact tendsto_const_nhds
 push Not at hneg
 let φ:ℝ->ℝ:=fun θ=>v*(1+γ+2*sqrt γ*cos θ)
 have hφ0:φ 0=a4:=by
  dsimp[φ,a4];rw[cos_zero,mul_one];have a9:=sq_sqrt hγ.le;nlinarith
 have hφ_nn:∀ θ,0<=φ θ:=fun θ=>by
  dsimp[φ];refine mul_nonneg hv.le ?_;have h1:=neg_one_le_cos θ;have a9:=sq_sqrt hγ.le;have h2:0<=(1 - sqrt γ)^2:=sq_nonneg _;nlinarith [sqrt_nonneg γ]
 have hφ_cont:Continuous φ:=continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))
 have hev_η:∀ᶠ θ in nhds (0:ℝ),a4 - ε/2< φ θ:=
  (hφ_cont.continuousAt).eventually (lt_mem_nhds (by rw[hφ0];linarith))
 rcases Metric.eventually_nhds_iff.mp hev_η with ⟨r,hr,hr_spec⟩
 let η:ℝ:=min (r / 2) (Real.pi / 4)
 have hη_pos:0< η:=lt_min (by positivity) (by positivity);have hη_le_pi2:η<=Real.pi / 2:=(min_le_right _ _).trans (by linarith [pi_pos]);have hη_le_pi:η<=Real.pi:=hη_le_pi2.trans (by linarith [pi_pos])
 have hφ_on:∀ θ∈Set.Icc (0:ℝ) η,a4 - ε/2<=φ θ:=fun θ hθ=>
  (hr_spec (by
   rw[Real.dist_eq,sub_zero,abs_of_nonneg hθ.1]
   exact lt_of_le_of_lt (hθ.2.trans (min_le_left _ _)) (by linarith))).le
 have b4:0< sin (η/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
 let c0:ℝ:=(v / Real.pi)*(η/2)*(2*sin (η/2)^2)
 have b5:0< c0:=by dsimp[c0];positivity
 have b6:∀ q:ℕ,1<=q->c0*(a4 - ε/2)^(q - 1)<=v^q*yW γ q:=fun q hq=>by
  unfold yW;rw[if_neg (by omega)]
  have b7:v^q*((1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2))=(v / Real.pi)*∫ θ in (0:ℝ)..Real.pi,φ θ^(q - 1)*(2*sin θ^2):=by
   have b8:v^q=v*v^(q - 1):=by rw[<-pow_succ',Nat.sub_add_cancel hq]
   rw[b8,show v*v^(q - 1)*(1/Real.pi*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2))=(v / Real.pi)*(v^(q - 1)*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^(q - 1)*(2*sin θ^2)) by ring]
   rw[<-integral_const_mul];congr 1;refine integral_congr fun θ _=>?_;dsimp only[φ];rw[mul_pow v];ring
  rw[b7]
  let g:ℝ->ℝ:=fun θ=>φ θ^(q - 1)*(2*sin θ^2)
  have b9:Continuous g:=(hφ_cont.pow (q - 1)).mul (continuous_const.mul (continuous_sin.pow 2));have c4:∀ θ,0<=g θ:=fun θ=>mul_nonneg (pow_nonneg (hφ_nn θ) _) (by positivity)
  have c5:=(integral_add_adjacent_intervals
   (b9.intervalIntegrable (μ:=MeasureTheory.volume) 0 (η/2))
   (b9.intervalIntegrable (μ:=MeasureTheory.volume) (η/2) Real.pi)).symm
  have c6:=(integral_add_adjacent_intervals
   (b9.intervalIntegrable (μ:=MeasureTheory.volume) (η/2) η)
   (b9.intervalIntegrable (μ:=MeasureTheory.volume) η Real.pi)).symm
  have c7:0<=∫ θ in (0:ℝ)..(η/2),g θ:=integral_nonneg (by linarith) fun θ _=>c4 θ;have c8:0<=∫ θ in η..Real.pi,g θ:=integral_nonneg hη_le_pi fun θ _=>c4 θ
  have c9:(η/2)*((a4 - ε/2)^(q - 1)*(2*sin (η/2)^2))<=∫ θ in (η/2)..η,g θ:=by
   have d0:∀ θ∈Set.Icc (η/2) η,(a4 - ε/2)^(q - 1)*(2*sin (η/2)^2)<=g θ:=fun θ hθ=>by
    have h1:=pow_le_pow_left₀ (by linarith) (hφ_on θ ⟨by linarith [hθ.1],hθ.2⟩) (q - 1)
    have d1:sin (η/2)<=sin θ:=
     strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos],by linarith⟩ ⟨by linarith [pi_pos,hθ.1],hθ.2.trans hη_le_pi2⟩ hθ.1
    have h2:2*sin (η/2)^2<=2*sin θ^2:=
     mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b4.le d1 2) zero_le_two
    exact mul_le_mul h1 h2 (by positivity) (pow_nonneg (hφ_nn θ) _)
   have d2:=integral_mono_on (by linarith)
    intervalIntegrable_const (b9.intervalIntegrable (μ:=MeasureTheory.volume) (η/2) η) d0
   rw[integral_const,smul_eq_mul,show η - η/2=η/2 by ring] at d2;exact d2
  have d3:(η/2)*((a4 - ε/2)^(q - 1)*(2*sin (η/2)^2))<=∫ θ in (0:ℝ)..Real.pi,g θ:=by
   linarith
  calc c0*(a4 - ε/2)^(q - 1)
      =(v / Real.pi)*((η/2)*((a4 - ε/2)^(q - 1)*(2*sin (η/2)^2))):=by dsimp[c0];ring
    _ <=(v / Real.pi)*∫ θ in (0:ℝ)..Real.pi,g θ:=mul_le_mul_of_nonneg_left d3 (by positivity)
 have d4:(a4 - ε)/(a4 - ε/2)< 1:=(div_lt_one (by linarith)).mpr (by linarith);have d5:=tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hneg.le (by linarith)) d4;rcases (Metric.tendsto_atTop.mp d5) (c0/(4*a4)) (by positivity) with ⟨Q0,hQ0⟩
 let q:ℕ:=max 1 Q0
 have d6:1<=q:=le_max_left _ _
 have d7:(a4 - ε)^q< (c0/4)*(a4 - ε/2)^(q - 1):=by
  have h1:=hQ0 q (le_max_right _ _)
  have d8:0< a4 - ε/2:=by linarith
  rw[Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg (div_nonneg hneg.le d8.le) q),div_pow,div_lt_iff₀ (pow_pos d8 q)] at h1
  have h2:c0/(4*a4)*(a4 - ε/2)^q<=(c0/4)*(a4 - ε/2)^(q - 1):=by
   rw[show (a4 - ε/2)^q=(a4 - ε/2)*(a4 - ε/2)^(q - 1) by
    rw[<-pow_succ',Nat.sub_add_cancel d6]]
   have d9:(a4 - ε/2)/a4<=1:=(div_le_one a5).mpr (by linarith);have h3:=mul_le_mul_of_nonneg_left d9 (mul_nonneg (show 0<=c0/4 by positivity) (pow_nonneg d8.le (q - 1)))
   calc c0/(4*a4)*((a4 - ε/2)*(a4 - ε/2)^(q - 1))
       =(c0/4)*(a4 - ε/2)^(q - 1)*((a4 - ε/2)/a4):=by field_simp[a5.ne']
     _ <=(c0/4)*(a4 - ε/2)^(q - 1)*1:=h3
     _ =(c0/4)*(a4 - ε/2)^(q - 1):=mul_one _
  linarith
 let δ:ℝ:=(c0/4)*(a4 - ε/2)^(q - 1)
 have hδ:0< δ:=mul_pos (by positivity) (pow_pos (by linarith) _);have e3:=yO (ε:=1) hp0 hp1 hγ one_pos m n hm hn hn_top hmn;have e4:=vt q hp0 hp1 hγ hδ m n hm hn hn_top hmn
 have e5:Tendsto (fun t=>(m t:ℝ)) atTop atTop:=
  (hmn.pos_mul_atTop hγ (tendsto_natCast_atTop_atTop.comp hn_top)).congr fun t=>
   div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn t)).ne'
 have e6:∀ᶠ t in atTop,3<=m t/\2*(a4+1)^q / (m t:ℝ)< δ:=by
  have h1:∀ᶠ t in atTop,3<=m t:=(tendsto_natCast_atTop_iff.mp e5).eventually_ge_atTop 3
  have h2:Tendsto (fun t=>2*(a4+1)^q / (m t:ℝ)) atTop (nhds 0):=by
   simpa only[div_eq_mul_inv,mul_zero,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp e5).const_mul (2*(a4+1)^q)
  exact h1.and (h2.eventually (gt_mem_nhds hδ))
 have e7:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>
    eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ)< a4 - ε)<=
   eventProb p (fun a:Sample (m t) (n t)=>
    a4+1< eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ))+
   eventProb p (fun a:Sample (m t) (n t)=>
    δ< |((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q) - v^q*yQ γ q|):=by
  filter_upwards [e6] with t ⟨hm3,hm_big⟩
  have e8:eventProb p (fun a:Sample (m t) (n t)=>
     eigenvalue a ⟨1,by have:=hm t;omega⟩/(n t:ℝ)< a4 - ε)<=
    eventProb p (fun a:Sample (m t) (n t)=>
     a4+1< eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ)\/
     δ< |((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q) - v^q*yQ γ q|):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_contra hgood;push Not at hgood
   rcases hgood with ⟨hup,htr_le⟩;have e9:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have f3:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by omega)
   let hX:=zh0 (z5 p a)
   have f4:eig hX ⟨2,by omega⟩/(n t:ℝ)< a4 - ε:=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (q4 hm3 p a) e9.le) hbad
   have f5:((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q)=(∑ i:Fin (m t),(eig hX i / (n t:ℝ))^q)/(m t:ℝ):=by
    rw[zP hX q,div_mul_eq_div_div_swap,sum_div];congr 1;refine sum_congr rfl fun i _=>(div_pow _ _ _).symm
   have f6:∑ i:Fin (m t),(eig hX i / (n t:ℝ))^q<=2*(a4+1)^q+(m t:ℝ)*(a4 - ε)^q:=by
    have f7:∀ i:Fin (m t),(eig hX i / (n t:ℝ))^q<=(if i.val< 2 then (a4+1)^q else 0)+(a4 - ε)^q:=fun i=>by
     have a8:0<=eig hX i / (n t:ℝ):=div_nonneg (zT _ _) e9.le
     by_cases hi:i.val< 2
     ·rw[if_pos hi]
      have f8:eig hX i / (n t:ℝ)<=a4+1:=
       (div_le_div_of_nonneg_right (zH hX (show (⟨0,by omega⟩:Fin (m t))<=i from Nat.zero_le i.val)) e9.le).trans hup
      linarith [pow_le_pow_left₀ a8 f8 q,pow_nonneg hneg.le q]
     ·rw[if_neg hi,zero_add]
      have f8:eig hX i / (n t:ℝ)<=a4 - ε:=
       (div_le_div_of_nonneg_right (zH hX (show (⟨2,by omega⟩:Fin (m t))<=i by
        simp[Fin.le_def];omega)) e9.le).trans f4.le
      exact pow_le_pow_left₀ a8 f8 q
    have f9:(univ.filter fun i:Fin (m t)=>i.val< 2).card=2:=by
     have:(univ.filter fun i:Fin (m t)=>i.val< 2)={⟨0,by omega⟩,⟨1,by omega⟩}:=by
      ext i;simp only[mem_filter,mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff];omega
     rw[this,card_pair (by simp[Fin.ext_iff])]
    calc ∑ i:Fin (m t),(eig hX i / (n t:ℝ))^q
        <=∑ i:Fin (m t),((if i.val< 2 then (a4+1)^q else 0)+(a4 - ε)^q):=
          sum_le_sum fun i _=>f7 i
      _ =(∑ i:Fin (m t),if i.val< 2 then (a4+1)^q else 0)+
          (∑ _i:Fin (m t),(a4 - ε)^q):=sum_add_distrib
      _ =2*(a4+1)^q+(m t:ℝ)*(a4 - ε)^q:=by
          rw[sum_ite,sum_const_zero,add_zero,sum_const,f9,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul];norm_cast
   have g0:((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q)<=2*(a4+1)^q / (m t:ℝ)+(a4 - ε)^q:=by
    rw[f5]
    calc (∑ i:Fin (m t),(eig hX i / (n t:ℝ))^q)/(m t:ℝ)
        <=(2*(a4+1)^q+(m t:ℝ)*(a4 - ε)^q)/(m t:ℝ):=
          div_le_div_of_nonneg_right f6 f3.le
      _ =2*(a4+1)^q / (m t:ℝ)+(a4 - ε)^q:=by field_simp[f3.ne']
   have g1:3*δ<=((z5 p a*(z5 p a)ᴴ)^q).trace / ((m t:ℝ)*(n t:ℝ)^q):=by
    have g2:=b6 q d6;rw[<-v2 hγ q] at g2;have g3:=(abs_le.mp htr_le).1;dsimp[δ] at g3 ⊢;linarith
   have g4:(a4 - ε)^q< δ:=d7;linarith
  exact e8.trans (zk hp0.le hp1.le _ _)
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) e7
  (by simpa only[add_zero] using e3.add e4)
lemma vx {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ0:0< γ)
  (hγ1:γ<=1) (hε:0< ε) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    p*(1 - p)*(1 - sqrt γ)^2+ε< smallest (hm t) a / (n t:ℝ))) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let a4:=v*(1+sqrt γ)^2
 let a5:=v*(1 - sqrt γ)^2
 let b0:=a4+1
 let ε':=min ε (1/2)
 have hε':0< ε':=lt_min hε (by norm_num);have hε'_le:ε'<=ε:=min_le_left _ _
 have a6:a5+ε'< b0:=by
  have a7:a5<=a4:=mul_le_mul_of_nonneg_left
   (by nlinarith [sqrt_nonneg γ]) hv.le
  dsimp[b0,ε'];linarith [min_le_right ε (1/2:ℝ)]
 let φ:ℝ->ℝ:=fun θ=>v*(1+γ+2*sqrt γ*cos θ)
 have hφ_rng:∀ θ,a5<=φ θ/\φ θ<=a4:=fun θ=>by
  have h1:=neg_one_le_cos θ;have h2:=cos_le_one θ;have a8:=sq_sqrt hγ0.le;constructor
  ·exact mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le
  ·exact mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le
 let wγ:ℝ->ℝ:=fun θ=>
  if γ< 1 then 2*sin θ^2/(1+γ+2*sqrt γ*cos θ) else 1 - cos θ
 have hwγ_cont:Continuous wγ:=by
  dsimp[wγ];split_ifs with b9
  ·refine (continuous_const.mul (continuous_sin.pow 2)).div
    (continuous_const.add (continuous_const.mul continuous_cos)) fun θ=>?_
   have a9:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le b9
   have h1:=(hφ_rng θ).1;have b4:0< a5:=mul_pos hv (sq_pos_of_pos (by linarith));dsimp[φ] at h1;nlinarith
  ·exact continuous_const.sub continuous_cos
 have hwγ_nn:∀ θ,0<=wγ θ:=fun θ=>by
  dsimp[wγ];split_ifs with b9
  ·refine div_nonneg (by positivity) ?_
   have h1:=(hφ_rng θ).1;dsimp[φ,a5] at h1;exact nonneg_of_mul_nonneg_right (le_trans (by positivity) h1) hv
  ·linarith [cos_le_one θ]
 have hwγ_int:∀ j:ℕ,v^j*yW γ j=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,φ θ^j*wγ θ:=by
  intro j
  cases j with
  | zero=>
   simp only[pow_zero,yW,↓reduceIte,mul_one,one_mul];dsimp[wγ];split_ifs with b9
   ·have a9:|-(sqrt γ)| < 1:=by
     rw[abs_neg,abs_of_pos (sqrt_pos.mpr hγ0),<-sqrt_one];exact sqrt_lt_sqrt hγ0.le b9
    have b5:∀ θ,2*sin θ^2/(1+γ+2*sqrt γ*cos θ)=2*sin θ^2/(1+(-sqrt γ)^2 - 2*(-sqrt γ)*cos θ):=fun θ=>by
     congr 1;rw[neg_sq,sq_sqrt hγ0.le];ring
    simp_rw[b5];exact (yZ a9).symm
   ·have h1:∫ θ in (0:ℝ)..Real.pi,(1 - cos θ)=Real.pi:=by
     rw[integral_sub intervalIntegrable_const (continuous_cos.intervalIntegrable 0 Real.pi)];have hc:=yX 1;simp only[Nat.cast_one,one_mul,one_ne_zero,↓reduceIte] at hc;simp[hc]
    rw[h1,one_div_mul_cancel pi_pos.ne']
  | succ j=>
   unfold yW;rw[if_neg (Nat.succ_ne_zero j),Nat.add_sub_cancel]
   have b6:v^(j+1)*(1/Real.pi*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^j*(2*sin θ^2))=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,v^(j+1)*((1+γ+2*sqrt γ*cos θ)^j*(2*sin θ^2)):=by
    rw[integral_const_mul];ring
   rw[b6];congr 1;refine integral_congr fun θ _=>?_;dsimp only[φ,wγ];split_ifs with b9
   ·have b7:0< 1+γ+2*sqrt γ*cos θ:=by
     have a9:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le b9
     have h1:=(hφ_rng θ).1;dsimp[φ,a5] at h1;have b4:0< v*(1 - sqrt γ)^2:=mul_pos hv (sq_pos_of_pos (by linarith));exact pos_of_mul_pos_right (lt_of_lt_of_le b4 h1) hv.le
    rw[mul_pow v,pow_succ];field_simp[b7.ne'];rw[pow_succ];ring
   ·have hγeq:γ=1:=le_antisymm hγ1 (not_lt.mp b9)
    subst hγeq
    rw[sqrt_one,mul_one,mul_pow v,pow_succ]
    have b8:(1+1+2*cos θ)*(1 - cos θ)=2*sin θ^2:=by
     have:=sin_sq_add_cos_sq θ;nlinarith
    calc v^j*v*((1+1+2*cos θ)^j*(2*sin θ^2))
        =v^j*v*((1+1+2*cos θ)^j*((1+1+2*cos θ)*(1 - cos θ))):=by rw[b8]
      _ =v^j*v*(1+1+2*cos θ)^j*(1+1+2*cos θ)*(1 - cos θ):=by ring
      _ =_:=by ring
 have hφ_pi:φ Real.pi=a5:=by
  dsimp only[φ,a5];rw[cos_pi];congr 1;have:=sq_sqrt hγ0.le;nlinarith
 have hφ_cont:Continuous φ:=continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))
 have hev_η:∀ᶠ θ in nhds Real.pi,φ θ< a5+ε'/2:=
  hφ_cont.continuousAt.eventually (gt_mem_nhds (by rw[hφ_pi];linarith))
 rcases Metric.eventually_nhds_iff.mp hev_η with ⟨r,hr,hr_spec⟩
 let η:ℝ:=min (r / 2) (Real.pi / 4)
 have hη_pos:0< η:=lt_min (by positivity) (by positivity);have hη_le:η<=Real.pi / 4:=min_le_right _ _
 have hφ_on:∀ θ∈Set.Icc (Real.pi - η) Real.pi,b0 - a5 - ε'/2<=b0 - φ θ:=fun θ hθ=>by
  have b9:=@hr_spec θ (by
   rw[Real.dist_eq,abs_of_nonpos (by linarith [hθ.2])];have h1:η<=r / 2:=min_le_left _ _
   linarith [hθ.1])
  linarith
 have c4:0< sin (η/2):=sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
 let cw:ℝ:=min (2*sin (η/2)^2/(1+sqrt γ)^2) 1
 have c5:0< cw:=lt_min (by positivity) one_pos
 have c6:∀ θ∈Set.Icc (Real.pi - η) (Real.pi - η/2),cw<=wγ θ:=fun θ hθ=>by
  dsimp[wγ];split_ifs with b9
  ·refine (min_le_left _ _).trans ?_
   have c7:sin θ=sin (Real.pi - θ):=(sin_pi_sub θ).symm
   have c8:sin (η/2)<=sin θ:=by
    rw[c7]
    exact strictMonoOn_sin.monotoneOn
     ⟨by linarith [pi_pos],by linarith⟩
     ⟨by linarith [pi_pos,hθ.2],by linarith [hθ.1]⟩ (by linarith [hθ.2])
   have c9:1+γ+2*sqrt γ*cos θ<=(1+sqrt γ)^2:=by
    have h1:=(hφ_rng θ).2;dsimp[φ,a4] at h1;exact le_of_mul_le_mul_left h1 hv
   have b7:0< 1+γ+2*sqrt γ*cos θ:=by
    have a9:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le b9
    have h1:=(hφ_rng θ).1;dsimp[φ,a5] at h1;exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hv (sq_pos_of_pos (by linarith))) h1) hv.le
   exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c4.le c8 2) zero_le_two) b7 c9
  ·refine (min_le_right _ _).trans ?_
   have d0:cos θ<=0:=cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [hθ.1,pi_pos]) (by linarith [hθ.2])
   linarith
 let c0:ℝ:=(1/Real.pi)*(η/2)*cw
 have d1:0< c0:=by dsimp[c0];positivity
 have d2:∀ q:ℕ,c0*(b0 - a5 - ε'/2)^q<=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(b0 - φ θ)^q*wγ θ:=fun q=>by
  let g:ℝ->ℝ:=fun θ=>(b0 - φ θ)^q*wγ θ
  have d3:Continuous g:=((continuous_const.sub hφ_cont).pow q).mul hwγ_cont
  have d4:∀ θ,0<=g θ:=fun θ=>
   mul_nonneg (pow_nonneg (by linarith [(hφ_rng θ).2]) q) (hwγ_nn θ)
  have d5:=(integral_add_adjacent_intervals
   (d3.intervalIntegrable (μ:=MeasureTheory.volume) 0 (Real.pi - η))
   (d3.intervalIntegrable (μ:=MeasureTheory.volume) (Real.pi - η) Real.pi)).symm
  have d6:=(integral_add_adjacent_intervals
   (d3.intervalIntegrable (μ:=MeasureTheory.volume) (Real.pi - η) (Real.pi - η/2))
   (d3.intervalIntegrable (μ:=MeasureTheory.volume) (Real.pi - η/2) Real.pi)).symm
  have d7:0<=∫ θ in (0:ℝ)..(Real.pi - η),g θ:=
   integral_nonneg (by linarith [pi_pos]) fun θ _=>d4 θ
  have d8:0<=∫ θ in (Real.pi - η/2)..Real.pi,g θ:=
   integral_nonneg (by linarith) fun θ _=>d4 θ
  have d9:(η/2)*((b0 - a5 - ε'/2)^q*cw)<=∫ θ in (Real.pi - η)..(Real.pi - η/2),g θ:=by
   have e3:∀ θ∈Set.Icc (Real.pi - η) (Real.pi - η/2),(b0 - a5 - ε'/2)^q*cw<=g θ:=fun θ hθ=>
    mul_le_mul (pow_le_pow_left₀ (by linarith) (hφ_on θ ⟨hθ.1,by linarith [hθ.2]⟩) q)
     (c6 θ hθ) c5.le (pow_nonneg (by linarith [(hφ_rng θ).2]) q)
   have e4:=integral_mono_on (by linarith)
    intervalIntegrable_const (d3.intervalIntegrable (μ:=MeasureTheory.volume) (Real.pi - η) (Real.pi - η/2)) e3
   rw[integral_const,smul_eq_mul,show (Real.pi - η/2) - (Real.pi - η)=η/2 by ring] at e4;exact e4
  have e5:(η/2)*((b0 - a5 - ε'/2)^q*cw)<=∫ θ in (0:ℝ)..Real.pi,g θ:=by linarith
  calc c0*(b0 - a5 - ε'/2)^q
      =(1/Real.pi)*((η/2)*((b0 - a5 - ε'/2)^q*cw)):=by dsimp[c0];ring
    _ <=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,g θ:=mul_le_mul_of_nonneg_left e5 (by positivity)
 have e6:(b0 - a5 - ε')/(b0 - a5 - ε'/2)< 1:=(div_lt_one (by linarith)).mpr (by linarith);have e7:=tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) (by linarith)) e6;rcases (Metric.tendsto_atTop.mp e7) (c0/4) (by positivity) with ⟨q,hq⟩
 have e8:(b0 - a5 - ε')^q< (c0/4)*(b0 - a5 - ε'/2)^q:=by
  have h1:=hq q le_rfl
  have e9:0<=b0 - a5 - ε':=by linarith
  have b7:0< b0 - a5 - ε'/2:=by linarith
  rw[Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg (div_nonneg e9 b7.le) q),div_pow,div_lt_iff₀ (pow_pos b7 q)] at h1
  exact h1
 let δ:ℝ:=(c0/4)*(b0 - a5 - ε'/2)^q
 have hδ:0< δ:=mul_pos (by positivity) (pow_pos (by linarith) q)
 let f3:ℕ->ℝ:=fun j=>((q.choose j:ℕ):ℝ)*b0^(q - j)
 let f4:ℝ:=∑ j∈range (q+1),f3 j
 have f5:0< f4:=by
  have h0:(0:ℕ)∈range (q+1):=mem_range.mpr (by omega)
  have a7:=single_le_sum (f:=f3) (fun j _=>by dsimp[f3];positivity) h0
  have f6:0< f3 0:=by dsimp[f3];simp;positivity
  linarith
 let δj:ℝ:=δ/f4
 have hδj:0< δj:=by positivity
 have f7:=yO (ε:=1) hp0 hp1 hγ0 one_pos m n hm hn hn_top hmn
 have f8:Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
   ∃ j∈range (q+1),δj< |((z5 p a*(z5 p a)ᴴ)^j).trace / ((m t:ℝ)*(n t:ℝ)^j) - v^j*yQ γ j|))
   atTop (nhds 0):=
  vv hp0.le hp1.le (range (q+1)) m n _ fun j _=>
   vt j hp0 hp1 hγ0 hδj m n hm hn hn_top hmn
 have f9:Tendsto (fun t=>(m t:ℝ)) atTop atTop:=
  (hmn.pos_mul_atTop hγ0 (tendsto_natCast_atTop_atTop.comp hn_top)).congr fun t=>
   div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn t)).ne'
 have g0:∀ᶠ t in atTop,b0^q / (m t:ℝ)< δ:=by
  have h2:Tendsto (fun t=>b0^q / (m t:ℝ)) atTop (nhds 0):=by
   simpa only[div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp f9).const_mul (b0^q)
  exact h2.eventually (gt_mem_nhds hδ)
 have g1:∀ᶠ t in atTop,eventProb p (fun a:Sample (m t) (n t)=>a5+ε< smallest (hm t) a / (n t:ℝ))<=eventProb p (fun a:Sample (m t) (n t)=>
    a4+1< eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ))+
   eventProb p (fun a:Sample (m t) (n t)=>
    ∃ j∈range (q+1),δj< |((z5 p a*(z5 p a)ᴴ)^j).trace / ((m t:ℝ)*(n t:ℝ)^j) - v^j*yQ γ j|):=by
  filter_upwards [g0] with t hm_big
  have g2:eventProb p (fun a:Sample (m t) (n t)=>a5+ε< smallest (hm t) a / (n t:ℝ))<=eventProb p (fun a:Sample (m t) (n t)=>
     a4+1< eig (zh0 (z5 p a)) ⟨0,by have:=hm t;omega⟩/(n t:ℝ)\/
     ∃ j∈range (q+1),δj< |((z5 p a*(z5 p a)ᴴ)^j).trace / ((m t:ℝ)*(n t:ℝ)^j) - v^j*yQ γ j|):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_contra hgood;push Not at hgood
   rcases hgood with ⟨hup,htr_le⟩;have g3:(0:ℝ)< (n t:ℝ):=Nat.cast_pos.mpr (hn t);have g4:(0:ℝ)< (m t:ℝ):=Nat.cast_pos.mpr (by have:=hm t;omega)
   let hX:=zh0 (z5 p a)
   have g5:a5+ε'< eig hX ⟨m t - 2,by have:=hm t;omega⟩/(n t:ℝ):=by
    have h1:=div_le_div_of_nonneg_right (q5 (hm t) p a) g3.le;linarith
   let g6:ℝ:=(∑ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q)/(m t:ℝ)
   let g7:ℝ:=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(b0 - φ θ)^q*wγ θ
   have g8:g6=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(((z5 p a*(z5 p a)ᴴ)^j).trace / ((m t:ℝ)*(n t:ℝ)^j)):=by
    dsimp[g6]
    have g9:∀ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(eig hX i / (n t:ℝ))^j:=fun i=>by
     rw[sub_eq_add_neg,add_comm,add_pow];refine sum_congr rfl fun j _=>?_;rw[neg_eq_neg_one_mul,mul_pow];ring
    simp_rw[g9];rw[sum_comm,sum_div];refine sum_congr rfl fun j _=>?_;rw[<-mul_sum,mul_div_assoc,zP hX j,div_mul_eq_div_div_swap];congr 1;congr 1;rw[sum_div];exact sum_congr rfl fun i _=>div_pow _ _ _
   have h8:g7=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(v^j*yQ γ j):=by
    dsimp[g7]
    have g9:∀ θ:ℝ,(b0 - φ θ)^q*wγ θ=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(φ θ^j*wγ θ):=fun θ=>by
     rw[sub_eq_add_neg,add_comm b0,add_pow,sum_mul];refine sum_congr rfl fun j _=>?_;rw[neg_eq_neg_one_mul,mul_pow];ring
    simp_rw[g9]
    have h9:∀ j∈range (q+1),IntervalIntegrable
      (fun θ=>((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(φ θ^j*wγ θ))
      MeasureTheory.volume 0 Real.pi:=fun j _=>
     (continuous_const.mul ((hφ_cont.pow j).mul hwγ_cont)).intervalIntegrable 0 Real.pi
    rw[integral_finsetSum h9,mul_sum];refine sum_congr rfl fun j _=>?_;rw[integral_const_mul,v2 hγ0 j,hwγ_int j];ring
   have j3:|g6 - g7| <=δ:=by
    rw[g8,h8,<-sum_sub_distrib]
    calc |∑ j∈range (q+1),_|
        <=∑ j∈range (q+1),|((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(((z5 p a*(z5 p a)ᴴ)^j).trace / ((m t:ℝ)*(n t:ℝ)^j) - v^j*yQ γ j)|:=by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>?_);rw[mul_sub]
      _ <=∑ j∈range (q+1),f3 j*δj:=by
          refine sum_le_sum fun j hj=>?_
          rw[abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg (show 0<=f3 j by dsimp[f3];positivity)]
          exact mul_le_mul_of_nonneg_left (htr_le j hj) (show 0<=f3 j by dsimp[f3];positivity)
      _ =f4*δj:=by rw[<-sum_mul]
      _ =δ:=mul_div_cancel₀ δ f5.ne'
   have j4:g6<=b0^q / (m t:ℝ)+(b0 - a5 - ε')^q:=by
    dsimp[g6]
    have j5:∀ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q<=(if i.val=m t - 1 then b0^q else 0)+(b0 - a5 - ε')^q:=fun i=>by
     have j6:0<=b0 - eig hX i / (n t:ℝ):=by
      have:=(div_le_div_of_nonneg_right (zH hX (show (⟨0,by have:=hm t;omega⟩:Fin (m t))<=i from Nat.zero_le i.val)) g3.le).trans hup
      dsimp[b0];linarith
     by_cases hi:i.val=m t - 1
     ·rw[if_pos hi]
      have a7:b0 - eig hX i / (n t:ℝ)<=b0:=by
       linarith [div_nonneg (zT (z5 p a) i) g3.le]
      linarith [pow_le_pow_left₀ j6 a7 q,pow_nonneg (by linarith:0<=b0 - a5 - ε') q]
     ·rw[if_neg hi,zero_add]
      have a7:b0 - eig hX i / (n t:ℝ)<=b0 - a5 - ε':=by
       have j7:i<=⟨m t - 2,by have:=hm t;omega⟩:=by simp[Fin.le_def];omega
       have:=div_le_div_of_nonneg_right (zH hX j7) g3.le
       linarith
      exact pow_le_pow_left₀ j6 a7 q
    have j8:∑ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q<=b0^q+(m t:ℝ)*(b0 - a5 - ε')^q:=by
     have j9:(univ.filter fun i:Fin (m t)=>i.val=m t - 1).card=1:=by
      have:(univ.filter fun i:Fin (m t)=>i.val=m t - 1)={⟨m t - 1,by have:=hm t;omega⟩}:=by
       ext i;simp[Fin.ext_iff]
      rw[this,card_singleton]
     calc ∑ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q
         <=∑ i:Fin (m t),((if i.val=m t - 1 then b0^q else 0)+(b0 - a5 - ε')^q):=
           sum_le_sum fun i _=>j5 i
       _ =(∑ i:Fin (m t),if i.val=m t - 1 then b0^q else 0)+∑ _i:Fin (m t),(b0 - a5 - ε')^q:=
           sum_add_distrib
       _ =b0^q+(m t:ℝ)*(b0 - a5 - ε')^q:=by
           rw[sum_ite,sum_const_zero,add_zero,sum_const,j9,one_smul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc (∑ i:Fin (m t),(b0 - eig hX i / (n t:ℝ))^q)/(m t:ℝ)
        <=(b0^q+(m t:ℝ)*(b0 - a5 - ε')^q)/(m t:ℝ):=div_le_div_of_nonneg_right j8 g4.le
      _ =b0^q / (m t:ℝ)+(b0 - a5 - ε')^q:=by field_simp[g4.ne']
   have k0:4*δ<=g7:=by have:=d2 q;dsimp[δ,g7];linarith
   have k3:(b0 - a5 - ε')^q< δ:=e8;linarith [(abs_le.mp j3).1]
  exact g2.trans (zk hp0.le hp1.le _ _)
 exact squeeze_zero' (Eventually.of_forall fun t=>zi hp0.le hp1.le _) g1
  (by simpa only[add_zero] using f7.add f8)
lemma vy {m n D:ℕ} (hm:2<=m) (hn:0< n)
  {p γ a0 b0 lam0 ρ gap Ctot δj:ℝ} (hγ0:0< γ) (hγ1:γ< 1) (hD1:1<=D)
  (h_ord:0< lam0/\lam0< a0/\a0< b0) (hρ:ρ=(b0 - a0)/(b0 - lam0))
  (hρ_nn:0<=ρ) (hρ_lt1:ρ< 1) (hgap:gap=(1 - sqrt γ)/4)
  (hrem_lt:ρ^D/(a0 - lam0)*(γ*(p*(1 - p))+1)< gap)
  (hCtot_pos:0< Ctot)
  (hCtot:Ctot=∑ q∈range D,∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)/(b0 - lam0)^(q+1))
  (hδj:δj=min 1 (gap / Ctot))
  (hsec_ub:∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*((p*(1 - p))^(j+1)*γ*yQ γ (j+1)))/(b0 - lam0)^(q+1)<=sqrt γ)
  (a:Sample m n)
  (hlo:a0<=eig (zh0 (z5 p a)) ⟨m - 1,by omega⟩/(n:ℝ))
  (hhi:eig (zh0 (z5 p a)) ⟨0,by omega⟩/(n:ℝ)<=b0)
  (hq_le:∀ j∈range D,
   let y:Fin m->ℝ:=fun i=>(∑ l:Fin n,z5 p a i l)/(n:ℝ)
   |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n:ℝ)^j - (p*(1 - p))^(j+1)*γ*yQ γ (j+1)| <=δj)
  (hbad:smallest hm a / (n:ℝ)< lam0):False:=by
 let v:=p*(1 - p)
 let a4:ℕ->ℝ:=fun q=>
  ∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(v^(j+1)*γ*yQ γ (j+1))
 have a5:(0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr hn
 let hA:=zh0 (asReal a)
 let hX:=zh0 (z5 p a)
 let u:Fin m->ℝ:=zG hA ⟨m - 1,by omega⟩
 let y:Fin m->ℝ:=fun i=>(∑ l:Fin n,z5 p a i l)/(n:ℝ)
 have a6:dotProduct u u=1:=by simpa[u] using zI hA ⟨m - 1,by omega⟩ ⟨m - 1,by omega⟩
 have a7:dotProduct u ((asReal a*(asReal a)ᴴ)*ᵥ u)/(n:ℝ)=smallest hm a / (n:ℝ):=by
  show dotProduct (zG hA ⟨m - 1,_⟩) ((asReal a*(asReal a)ᴴ)*ᵥ zG hA ⟨m - 1,_⟩)/(n:ℝ)=_
  rw[zJ,dotProduct_smul,zI,if_pos rfl,smul_eq_mul,mul_one];rfl
 have a8:(∑ l:Fin n,((z5 p a)ᵀ*ᵥ u) l)^2/(n:ℝ)^2=(dotProduct u y)^2:=by
  rw[<-div_pow];congr 1;simp only[dotProduct,y,Matrix.mulVec,Matrix.transpose_apply];simp_rw[sum_div];rw[sum_comm];refine sum_congr rfl fun i _=>?_;rw[mul_sum]
  refine sum_congr rfl fun l _=>by ring
 have a9:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)/(n:ℝ) - (dotProduct u y)^2< lam0:=by
  have hp:=div_le_div_of_nonneg_right (q6 hn p a u) a5.le;rw[sub_div,div_div,<-sq,a8,a7] at hp;linarith
 let μ:Fin m->ℝ:=fun r=>eig hX r / (n:ℝ)
 let c:Fin m->ℝ:=fun r=>dotProduct (zG hX r) u
 let d:Fin m->ℝ:=fun r=>dotProduct (zG hX r) y
 have hμ_rng:∀ r:Fin m,a0<=μ r/\μ r<=b0:=fun r=>
  ⟨hlo.trans (div_le_div_of_nonneg_right (zH hX (show r<=⟨m - 1,by omega⟩ by
   simp[Fin.le_def];omega)) a5.le),
   (div_le_div_of_nonneg_right (zH hX (show (⟨0,by omega⟩:Fin m)<=r from Nat.zero_le r.val)) a5.le).trans hhi⟩
 have b4:∑ r:Fin m,c r^2=1:=by
  have:=zL hX u;rw[a6] at this;exact this.symm
 have b5:dotProduct u ((z5 p a*(z5 p a)ᴴ)*ᵥ u)/(n:ℝ) - lam0=∑ r:Fin m,(μ r - lam0)*c r^2:=by
  conv_lhs=>rw[zO hX u,sum_div,<-mul_one lam0,<-b4,mul_sum,<-sum_sub_distrib]
  refine sum_congr rfl fun r _=>by dsimp only[μ,c];ring
 have b6:dotProduct u y=∑ r:Fin m,c r*d r:=by
  conv_lhs=>rw[zK hX u]
  rw[sum_dotProduct]
  refine sum_congr rfl fun r _=>by rw[smul_dotProduct,smul_eq_mul]
 have b7:(∑ r:Fin m,c r*d r)^2<=(∑ r:Fin m,(μ r - lam0)*c r^2)*(∑ r:Fin m,d r^2/(μ r - lam0)):=by
  have b8:∀ r:Fin m,c r*d r=(sqrt (μ r - lam0)*c r)*(d r / sqrt (μ r - lam0)):=fun r=>by
   have b9:0< μ r - lam0:=by linarith [(hμ_rng r).1,h_ord.2.1]
   field_simp[(sqrt_pos.mpr b9).ne']
  simp_rw[b8]
  have h1:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin m))
   (fun r=>sqrt (μ r - lam0)*c r) (fun r=>d r / sqrt (μ r - lam0))
  refine h1.trans (le_of_eq ?_);congr 1 <;> refine sum_congr rfl fun r _=>?_
  ·rw[mul_pow,sq_sqrt (by linarith [(hμ_rng r).1,h_ord.2.1])]
  ·rw[div_pow,sq_sqrt (by linarith [(hμ_rng r).1,h_ord.2.1])]
 have c4:0< ∑ r:Fin m,(μ r - lam0)*c r^2:=by
  have c5:(a0 - lam0)*1<=∑ r:Fin m,(μ r - lam0)*c r^2:=by
   rw[<-b4,mul_sum];exact sum_le_sum fun r _=>mul_le_mul_of_nonneg_right (by linarith [(hμ_rng r).1]) (sq_nonneg _)
  linarith [h_ord.2.1]
 have c6:1< ∑ r:Fin m,d r^2/(μ r - lam0):=by
  have c7:∑ r:Fin m,(μ r - lam0)*c r^2< (∑ r:Fin m,c r*d r)^2:=by
   rw[<-b5,<-b6];linarith
  have c8:=lt_of_lt_of_le c7 b7
  have c9:(∑ r:Fin m,(μ r - lam0)*c r^2)*1 <
    (∑ r:Fin m,(μ r - lam0)*c r^2)*(∑ r:Fin m,d r^2/(μ r - lam0)):=by linarith
  exact lt_of_mul_lt_mul_left c9 c4.le
 have d0:∀ r:Fin m,1/(μ r - lam0)<=(∑ q∈range D,(b0 - μ r)^q / (b0 - lam0)^(q+1))+ρ^D/(a0 - lam0):=fun r=>by
  let x:=(b0 - μ r)/(b0 - lam0)
  have d1:0<=x:=div_nonneg (by linarith [(hμ_rng r).2]) (by linarith [h_ord.2.1,h_ord.2.2])
  have d2:x<=ρ:=by rw[hρ];exact div_le_div_of_nonneg_right (by linarith [(hμ_rng r).1]) (by linarith [h_ord.2.1,h_ord.2.2])
  have d3:(b0 - lam0)*(1 - x)=μ r - lam0:=by
   dsimp[x];field_simp[(show b0 - lam0≠0 by linarith [h_ord.2.1,h_ord.2.2])];ring
  have d4:1/(μ r - lam0)=(∑ q∈range D,(b0 - μ r)^q / (b0 - lam0)^(q+1))+x^D/(μ r - lam0):=by
   have d5:∑ q∈range D,(b0 - μ r)^q / (b0 - lam0)^(q+1)=(1 - x^D)/(μ r - lam0):=by
    have h1:∀ q,(b0 - μ r)^q / (b0 - lam0)^(q+1)=x^q / (b0 - lam0):=fun q=>by
     dsimp[x];rw[div_pow,pow_succ];field_simp[(show b0 - lam0≠0 by linarith [h_ord.2.1,h_ord.2.2])]
    simp_rw[h1];rw[<-sum_div,geom_sum_eq (lt_of_le_of_lt d2 hρ_lt1).ne,<-d3]
    field_simp[(show x - 1≠0 by linarith [lt_of_le_of_lt d2 hρ_lt1]),(show 1 - x≠0 by linarith [lt_of_le_of_lt d2 hρ_lt1]),(show b0 - lam0≠0 by linarith [h_ord.2.1,h_ord.2.2])]
    ring
   rw[d5,<-add_div,sub_add_cancel]
  rw[d4]
  have d6:x^D/(μ r - lam0)<=ρ^D/(a0 - lam0):=
   div_le_div₀ (pow_nonneg hρ_nn D) (pow_le_pow_left₀ d1 d2 D)
    (by linarith [h_ord.2.1]) (by linarith [(hμ_rng r).1])
  linarith
 have d7:∑ r:Fin m,d r^2/(μ r - lam0)<=(∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n:ℝ)^j))/(b0 - lam0)^(q+1))+ρ^D/(a0 - lam0)*dotProduct y y:=by
  have d8:∑ r:Fin m,d r^2/(μ r - lam0)<=(∑ q∈range D,(∑ r:Fin m,d r^2*(b0 - μ r)^q)/(b0 - lam0)^(q+1))+ρ^D/(a0 - lam0)*(∑ r:Fin m,d r^2):=by
   have h1:∀ r:Fin m,d r^2/(μ r - lam0)<=(∑ q∈range D,d r^2*((b0 - μ r)^q / (b0 - lam0)^(q+1)))+ρ^D/(a0 - lam0)*d r^2:=fun r=>by
    have:=mul_le_mul_of_nonneg_left (d0 r) (sq_nonneg (d r))
    rw[mul_one_div,mul_add,mul_sum] at this;linarith
   calc ∑ r:Fin m,d r^2/(μ r - lam0)
       <=∑ r:Fin m,((∑ q∈range D,d r^2*((b0 - μ r)^q / (b0 - lam0)^(q+1)))+ρ^D/(a0 - lam0)*d r^2):=sum_le_sum fun r _=>h1 r
     _ =(∑ q∈range D,∑ r:Fin m,d r^2*((b0 - μ r)^q / (b0 - lam0)^(q+1)))+
           ρ^D/(a0 - lam0)*∑ r:Fin m,d r^2:=by
         rw[sum_add_distrib,sum_comm,<-mul_sum]
     _ =_:=by
         congr 1;refine sum_congr rfl fun q _=>?_
         rw[sum_div];refine sum_congr rfl fun r _=>by ring
  refine d8.trans (le_of_eq ?_);congr 1
  ·refine sum_congr rfl fun q _=>?_
   congr 1
   have d9:∀ r:Fin m,d r^2*(b0 - μ r)^q=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(μ r^j*d r^2):=fun r=>by
    rw[sub_eq_add_neg,add_comm b0,add_pow,mul_sum];refine sum_congr rfl fun j _=>?_;rw[neg_eq_neg_one_mul,mul_pow];ring
   simp_rw[d9];rw[sum_comm];refine sum_congr rfl fun j _=>?_;rw[<-mul_sum,zN hX j y,sum_div]
   congr 1;refine sum_congr rfl fun r _=>by dsimp only[μ,d];rw[div_pow];ring
  ·rw[zL hX y]
 have e3:|(∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n:ℝ)^j))/(b0 - lam0)^(q+1)) - ∑ q∈range D,a4 q / (b0 - lam0)^(q+1)| <=gap:=by
  rw[<-sum_sub_distrib]
  calc |∑ q∈range D,_|
      <=∑ q∈range D,|(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n:ℝ)^j))/(b0 - lam0)^(q+1) - a4 q / (b0 - lam0)^(q+1)|:=abs_sum_le_sum_abs _ _
    _ <=∑ q∈range D,∑ j∈range (q+1),
          (((q.choose j:ℕ):ℝ)*b0^(q - j)/(b0 - lam0)^(q+1))*δj:=by
        refine sum_le_sum fun q hq=>?_;have e4:q< D:=mem_range.mp hq;dsimp[a4]
        have e5:∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)/(b0 - lam0)^(q+1)*δj=(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*δj)/(b0 - lam0)^(q+1):=by
          rw[sum_div];exact sum_congr rfl fun j _=>div_mul_eq_mul_div _ _ _
        rw[e5,<-sub_div,<-sum_sub_distrib,abs_div,abs_of_pos (pow_pos (a:=b0 - lam0) (by linarith [h_ord.2.1,h_ord.2.2]) (q+1))]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith [h_ord.2.1,h_ord.2.2]) (q+1));refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj=>?_);have e6:j∈range D:=mem_range.mpr (by have:=mem_range.mp hj;omega)
        have e7:0<=b0:=by linarith [h_ord.1,h_ord.2.1,h_ord.2.2]
        have e8:0<=((q.choose j:ℕ):ℝ)*b0^(q - j):=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg e7 _);rw[<-mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg e8];exact mul_le_mul_of_nonneg_left (hq_le j e6) e8
    _ =Ctot*δj:=by
        rw[hCtot,sum_mul];refine sum_congr rfl fun q _=>(sum_mul ..).symm
    _ <=Ctot*(gap / Ctot):=by rw[hδj];exact mul_le_mul_of_nonneg_left (min_le_right _ _) hCtot_pos.le
    _ =gap:=mul_div_cancel₀ gap hCtot_pos.ne'
 have e9:dotProduct y y<=γ*v+1:=by
  have h0:=hq_le 0 (mem_range.mpr (by omega));dsimp only at h0
  rw[pow_zero,Matrix.one_mulVec,pow_zero,div_one,yS,yR,range_zero,sum_empty,mul_zero,add_zero,zero_add,pow_one,mul_one] at h0
  change |dotProduct y y - v*γ| <=δj at h0;have h1:=(abs_le.mp h0).2
  have h2:δj<=1:=by rw[hδj];exact min_le_left _ _
  linarith
 have f3:ρ^D/(a0 - lam0)*dotProduct y y< gap:=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left e9 (div_nonneg (pow_nonneg hρ_nn D) (by linarith [h_ord.2.1]))) hrem_lt
 have f4:(∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n:ℝ)^j))/(b0 - lam0)^(q+1))<=sqrt γ+gap:=by linarith [(abs_le.mp e3).2,hsec_ub]
 have f5:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le hγ1
 linarith [hgap,f5]
lemma vz {v γ lam0 b0:ℝ} {D:ℕ}
  (hv:0< v) (hγ0:0< γ)
  (hlam0_lt:lam0< v*(1 - sqrt γ)^2)
  (hb0_ge:v*(1+sqrt γ)^2<=b0) :
  ∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(v^(j+1)*γ*yQ γ (j+1)))/(b0 - lam0)^(q+1)<=sqrt γ:=by
 let a4:=v*(1 - sqrt γ)^2
 let a5:=v*(1+sqrt γ)^2
 have a6:a4<=a5:=mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le
 have a7:lam0< b0:=by linarith
 let φ:ℝ->ℝ:=fun θ=>v*(1+γ+2*sqrt γ*cos θ)
 have hφ_cont:Continuous φ:=continuous_const.mul (continuous_const.add (continuous_const.mul continuous_cos))
 have hφ_rng:∀ θ,a4<=φ θ/\φ θ<=a5:=fun θ=>by
  have h1:=neg_one_le_cos θ;have h2:=cos_le_one θ;have a8:=sq_sqrt hγ0.le
  exact ⟨mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le,mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le⟩
 let a9:ℕ->ℝ:=fun q=>
  ∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(v^(j+1)*γ*yQ γ (j+1))
 have b4:∀ q,a9 q=(γ/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(b0 - φ θ)^q*(2*v*sin θ^2):=fun q=>by
  dsimp[a9]
  have b5:∀ θ,(b0 - φ θ)^q*(2*v*sin θ^2)=∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(φ θ^j*(2*v*sin θ^2)):=fun θ=>by
   rw[sub_eq_add_neg,add_comm b0,add_pow,sum_mul];refine sum_congr rfl fun j _=>?_;rw[neg_eq_neg_one_mul,mul_pow];ring
  simp_rw[b5]
  have b6:∀ j∈range (q+1),IntervalIntegrable
    (fun θ=>((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(φ θ^j*(2*v*sin θ^2)))
    MeasureTheory.volume 0 Real.pi:=fun j _=>
   (continuous_const.mul ((hφ_cont.pow j).mul (continuous_const.mul (continuous_sin.pow 2)))).intervalIntegrable 0 Real.pi
  rw[integral_finsetSum b6,mul_sum];refine sum_congr rfl fun j _=>?_;rw[integral_const_mul,v2 hγ0 (j+1)];unfold yW;rw[if_neg (Nat.succ_ne_zero j),Nat.add_sub_cancel]
  have b7:∫ θ in (0:ℝ)..Real.pi,φ θ^j*(2*v*sin θ^2)=v^(j+1)*∫ θ in (0:ℝ)..Real.pi,(1+γ+2*sqrt γ*cos θ)^j*(2*sin θ^2):=by
   rw[<-integral_const_mul];refine integral_congr fun θ _=>?_;dsimp only[φ];rw[mul_pow v,pow_succ];ring
  rw[b7];ring
 change ∑ q∈range D,a9 q / (b0 - lam0)^(q+1)<=sqrt γ;simp_rw[b4]
 have b8:(∑ q∈range D,((γ/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(b0 - φ θ)^q*(2*v*sin θ^2))/(b0 - lam0)^(q+1))=(γ/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(∑ q∈range D,((b0 - φ θ)/(b0 - lam0))^q / (b0 - lam0))*(2*v*sin θ^2):=by
  simp_rw[sum_mul]
  have b6:∀ q∈range D,IntervalIntegrable
    (fun θ=>((b0 - φ θ)/(b0 - lam0))^q / (b0 - lam0)*(2*v*sin θ^2))
    MeasureTheory.volume 0 Real.pi:=fun q _=>
   (((((continuous_const.sub hφ_cont).div_const _).pow q).div_const _).mul
    (continuous_const.mul (continuous_sin.pow 2))).intervalIntegrable 0 Real.pi
  rw[integral_finsetSum b6,mul_sum];refine sum_congr rfl fun q _=>?_;rw[mul_div_assoc,<-integral_div];congr 1;refine integral_congr fun θ _=>?_;rw[div_pow,pow_succ];field_simp[(show b0 - lam0≠0 by linarith)];ring
 rw[b8]
 have b9:∀ θ∈Set.Icc (0:ℝ) Real.pi,(∑ q∈range D,((b0 - φ θ)/(b0 - lam0))^q / (b0 - lam0))*(2*v*sin θ^2)<=(1 - cos θ)/sqrt γ:=fun θ _=>by
  let x:=(b0 - φ θ)/(b0 - lam0)
  have c4:0<=x:=div_nonneg (by linarith [(hφ_rng θ).2]) (by linarith);have c5:x< 1:=(div_lt_one (by linarith)).mpr (by linarith [(hφ_rng θ).1])
  have c6:(∑ q∈range D,x^q)<=1/(1 - x):=by
   rw[geom_sum_eq c5.ne]
   have h1:(x^D - 1)/(x - 1)=(1 - x^D)/(1 - x):=by
    field_simp[(show x - 1≠0 by linarith),(show 1 - x≠0 by linarith)];ring
   rw[h1];exact div_le_div_of_nonneg_right (by linarith [pow_nonneg c4 D]) (by linarith)
  have c7:(b0 - lam0)*(1 - x)=φ θ - lam0:=by
   dsimp[x];field_simp[(show b0 - lam0≠0 by linarith)];ring
  have c8:(∑ q∈range D,x^q / (b0 - lam0))<=1/(φ θ - lam0):=by
   rw[<-sum_div]
   calc (∑ q∈range D,x^q)/(b0 - lam0)
       <=(1/(1 - x))/(b0 - lam0):=div_le_div_of_nonneg_right c6 (by linarith)
     _ =1/((b0 - lam0)*(1 - x)):=by rw[div_div,mul_comm]
     _ =1/(φ θ - lam0):=by rw[c7]
  have c9:(2*v*sin θ^2)/(φ θ - lam0)<=(1 - cos θ)/sqrt γ:=by
   rw[div_le_div_iff₀ (by linarith [(hφ_rng θ).1]) (sqrt_pos.mpr hγ0)]
   have d0:2*v*sqrt γ*(1+cos θ)<=φ θ - lam0:=by
    have a8:=sq_sqrt hγ0.le
    have d1:φ θ - a4=2*v*sqrt γ*(1+cos θ):=by
     dsimp only[φ,a4];rw[show 2*v*sqrt γ*(1+cos θ)=v*(2*sqrt γ*(1+cos θ)) by ring,<-mul_sub];congr 1;nlinarith
    linarith
   have d2:2*v*sin θ^2*sqrt γ=(1 - cos θ)*(2*v*sqrt γ*(1+cos θ)):=by
    have:=sin_sq_add_cos_sq θ;nlinarith
   rw[d2];exact mul_le_mul_of_nonneg_left d0 (by linarith [cos_le_one θ])
  calc (∑ q∈range D,x^q / (b0 - lam0))*(2*v*sin θ^2)
      <=(1/(φ θ - lam0))*(2*v*sin θ^2):=mul_le_mul_of_nonneg_right c8 (by positivity)
    _ =(2*v*sin θ^2)/(φ θ - lam0):=by ring
    _ <=(1 - cos θ)/sqrt γ:=c9
 have d3:Continuous (fun θ=>(∑ q∈range D,((b0 - φ θ)/(b0 - lam0))^q / (b0 - lam0))*(2*v*sin θ^2)):=
  (continuous_finsetSum _ fun q _=>(((continuous_const.sub hφ_cont).div_const _).pow q).div_const _).mul
   (continuous_const.mul (continuous_sin.pow 2))
 have d4:Continuous (fun θ=>(1 - cos θ)/sqrt γ):=
  (continuous_const.sub continuous_cos).div_const _
 have d5:=integral_mono_on pi_pos.le
  (d3.intervalIntegrable (μ:=MeasureTheory.volume) 0 Real.pi)
  (d4.intervalIntegrable (μ:=MeasureTheory.volume) 0 Real.pi) b9
 have d6:(γ/Real.pi)*∫ θ in (0:ℝ)..Real.pi,(1 - cos θ)/sqrt γ=sqrt γ:=by
  rw[integral_div,integral_sub intervalIntegrable_const
   (continuous_cos.intervalIntegrable 0 Real.pi)]
  have hc:=yX 1;simp only[Nat.cast_one,one_mul,one_ne_zero,↓reduceIte] at hc;rw[hc,integral_const,sub_zero,smul_eq_mul,mul_one,sub_zero];have d7:sqrt γ≠0:=(sqrt_pos.mpr hγ0).ne';have a8:=sq_sqrt hγ0.le;field_simp[pi_pos.ne',d7];linarith
 exact (mul_le_mul_of_nonneg_left d5 (by positivity)).trans d6.le
lemma vA {p γ ε:ℝ} (hp0:0< p) (hp1:p< 1) (hγ0:0< γ)
  (hγ1:γ< 1) (hε:0< ε) (m n:ℕ->ℕ) (hm:∀ t,2<=m t) (hn:∀ t,0< n t)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun t=>(m t:ℝ)/(n t:ℝ)) atTop (nhds γ)) :
  Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    smallest (hm t) a / (n t:ℝ)< p*(1 - p)*(1 - sqrt γ)^2 - ε)) atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let a4:=v*(1+sqrt γ)^2
 let a5:=v*(1 - sqrt γ)^2
 by_cases hneg:a5 - ε<=0
 ·have a6:∀ t,eventProb p (fun a:Sample (m t) (n t)=>
    smallest (hm t) a / (n t:ℝ)< a5 - ε)=0:=fun t=>by
   have a7:(fun a:Sample (m t) (n t)=>smallest (hm t) a / (n t:ℝ)< a5 - ε)=fun _=>False:=by
    funext a;apply propext;constructor
    ·intro hlt
     have a8:0<=smallest (hm t) a / (n t:ℝ):=
      div_nonneg (zT (asReal a) _) (Nat.cast_nonneg _)
     linarith
    ·exact False.elim
   rw[a7,z8 (P:=fun _=>False)];simp
  change Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
    smallest (hm t) a / (n t:ℝ)< a5 - ε)) atTop (nhds 0)
  simp_rw[a6];exact tendsto_const_nhds
 push Not at hneg
 have a9:sqrt γ< 1:=by rw[<-sqrt_one];exact sqrt_lt_sqrt hγ0.le hγ1
 let b4:=a5 - ε
 let a0:=a5 - ε/2
 let b0:=a4+1
 have b5:a5<=a4:=mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg γ]) hv.le;have b6:0< b4/\b4< a0/\a0< b0:=⟨hneg,by dsimp[b4,a0];linarith,by dsimp[a0,b0];linarith⟩
 let ρ:=(b0 - a0)/(b0 - b4)
 have hρ_nn:0<=ρ:=div_nonneg (by linarith) (by linarith);have hρ_lt1:ρ< 1:=(div_lt_one (by linarith)).mpr (by linarith)
 let b7:=(1 - sqrt γ)/4
 have b8:0< b7:=by dsimp[b7];linarith
 have b9:=tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1;have c4:0< b7*(a0 - b4)/(γ*v+1):=div_pos (mul_pos b8 (by linarith)) (by positivity);rcases (Metric.tendsto_atTop.mp b9) (b7*(a0 - b4)/(γ*v+1)) c4 with ⟨D0,hD0⟩
 let D:ℕ:=max 1 D0
 have c5:1<=D:=le_max_left _ _
 have c6:ρ^D/(a0 - b4)*(γ*v+1)< b7:=by
  have h1:=hD0 D (le_max_right _ _);rw[Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg hρ_nn D)] at h1;rw[div_mul_eq_mul_div,div_lt_iff₀ (by linarith:0< a0 - b4)];have h2:=(lt_div_iff₀ (show 0< γ*v+1 by positivity)).mp h1;linarith
 have c7:∑ q∈range D,(∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)*(-1:ℝ)^j*(v^(j+1)*γ*yQ γ (j+1)))/(b0 - b4)^(q+1)<=sqrt γ:=
  vz hv hγ0 (by dsimp[b4,a5];linarith) (by dsimp[b0,a4];linarith)
 let c8:ℝ:=∑ q∈range D,∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)/(b0 - b4)^(q+1)
 have c9:0< c8:=by
  have h0:(0:ℕ)∈range D:=mem_range.mpr (by omega)
  have d0:=single_le_sum (f:=fun q=>∑ j∈range (q+1),((q.choose j:ℕ):ℝ)*b0^(q - j)/(b0 - b4)^(q+1))
   (fun q _=>sum_nonneg fun j _=>div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _)) h0
  have d1:0< ∑ j∈range 1,((Nat.choose 0 j:ℕ):ℝ)*b0^(0 - j)/(b0 - b4)^1:=by
   simp only[sum_range_one,Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one,pow_one];exact div_pos one_pos (by linarith)
  linarith
 let δj:ℝ:=min 1 (b7/c8)
 have hδj:0< δj:=lt_min one_pos (div_pos b8 c9);have d2:=yP (ε:=ε/2) hp0 hp1 hγ0 hγ1 (by positivity) m n hm hn hn_top hmn;have d3:=yO (ε:=1) hp0 hp1 hγ0 one_pos m n hm hn hn_top hmn
 have d4:Tendsto (fun t=>eventProb p (fun a:Sample (m t) (n t)=>
   ∃ j∈range D,
    let y:Fin (m t)->ℝ:=fun i=>(∑ l:Fin (n t),z5 p a i l)/(n t:ℝ)
    δj< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n t:ℝ)^j - v^(j+1)*γ*yQ γ (j+1)|)) atTop (nhds 0):=
  vv hp0.le hp1.le (range D) m n _ fun j _=>
   vu j hp0 hp1 hγ0 hδj m n hm hn hn_top hmn
 have d5:∀ t,eventProb p (fun a:Sample (m t) (n t)=>smallest (hm t) a / (n t:ℝ)< b4)<=eventProb p (fun a:Sample (m t) (n t)=>
    eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< a0)+
   eventProb p (fun a:Sample (m t) (n t)=>
    b0< eig (zh0 (z5 p a))
     ⟨0,by have:=hm t;omega⟩/(n t:ℝ))+
   eventProb p (fun a:Sample (m t) (n t)=>
    ∃ j∈range D,
     let y:Fin (m t)->ℝ:=fun i=>(∑ l:Fin (n t),z5 p a i l)/(n t:ℝ)
     δj< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n t:ℝ)^j - v^(j+1)*γ*yQ γ (j+1)|):=fun t=>by
  have d6:eventProb p (fun a:Sample (m t) (n t)=>smallest (hm t) a / (n t:ℝ)< b4)<=eventProb p (fun a:Sample (m t) (n t)=>
     (eig (zh0 (z5 p a))
      ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< a0\/
      b0< eig (zh0 (z5 p a))
      ⟨0,by have:=hm t;omega⟩/(n t:ℝ))\/
     ∃ j∈range D,
      let y:Fin (m t)->ℝ:=fun i=>(∑ l:Fin (n t),z5 p a i l)/(n t:ℝ)
      δj< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n t:ℝ)^j - v^(j+1)*γ*yQ γ (j+1)|):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_contra hgood;push Not at hgood
   rcases hgood with ⟨⟨hlo,hhi⟩,hq_le⟩
   have d7:∀ j∈range D,
     let y:Fin (m t)->ℝ:=fun i=>(∑ l:Fin (n t),z5 p a i l)/(n t:ℝ)
     |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n t:ℝ)^j - (p*(1 - p))^(j+1)*γ*yQ γ (j+1)| <=δj:=
    fun j hj=>not_lt.mp (hq_le j hj)
   exact vy (hm t) (hn t) hγ0 hγ1 c5 b6 rfl hρ_nn hρ_lt1 rfl c6 c9 rfl rfl c7 a hlo hhi d7 hbad
  have d8:=zk hp0.le hp1.le
   (fun a:Sample (m t) (n t)=>eig (zh0 (z5 p a))
     ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< a0\/
    b0< eig (zh0 (z5 p a))
     ⟨0,by have:=hm t;omega⟩/(n t:ℝ))
   (fun a:Sample (m t) (n t)=>∃ j∈range D,
    let y:Fin (m t)->ℝ:=fun i=>(∑ l:Fin (n t),z5 p a i l)/(n t:ℝ)
    δj< |dotProduct y (((z5 p a*(z5 p a)ᴴ)^j)*ᵥ y)/(n t:ℝ)^j - v^(j+1)*γ*yQ γ (j+1)|)
  have d9:=zk hp0.le hp1.le
   (fun a:Sample (m t) (n t)=>eig (zh0 (z5 p a))
    ⟨m t - 1,by have:=hm t;omega⟩/(n t:ℝ)< a0)
   (fun a:Sample (m t) (n t)=>b0< eig (zh0 (z5 p a))
    ⟨0,by have:=hm t;omega⟩/(n t:ℝ))
  linarith
 exact squeeze_zero (fun t=>zi hp0.le hp1.le _) d5
  (by simpa only[add_zero] using (d2.add d3).add d4)
lemma vB {m n:ℕ} (hm:2<=m) (hn:0< n)
  {p γ δ η η1 C_R C_C C_X:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ) (hδ:0< δ)
  (hη:η=δ*(2*p*sqrt (p*(1 - p)))/8)
  (hη1:η1=η*sqrt γ/2)
  (hCR:C_R=2*γ*(p*(1 - p))+2*η*sqrt γ)
  (hCC:C_C=p*(1 - p)+2*η*sqrt γ)
  (hCX:C_X=p*(1 - p)*(1+sqrt γ)^2+η1)
  (hm_le:(m:ℝ)<=2*γ*(n:ℝ))
  (hsc_le:sqrt ((m:ℝ)*(n:ℝ))<=2*sqrt γ*(n:ℝ))
  (hn_sc:(n:ℝ)/sqrt ((m:ℝ)*(n:ℝ))<=2/sqrt γ)
  (hcenter:|((m:ℝ)*(p*(1 - p))+(n:ℝ)*(p*(1 - p))+2*(p*(1 - p))*sqrt ((m:ℝ)*(n:ℝ)) - p*(1 - p)*(1+sqrt γ)^2*(n:ℝ))/sqrt ((m:ℝ)*(n:ℝ))| <=η)
  (hQ_det:2*p*sqrt ((m:ℝ)*(n:ℝ)*sqrt ((m:ℝ)*(n:ℝ)))+C_X*(n:ℝ)<=(1/2:ℝ)*(p^2*(m:ℝ)*(n:ℝ)))
  (hlo_det:((C_R*(n:ℝ))/(p^2*(m:ℝ)*(n:ℝ)))*(2*p*sqrt ((m:ℝ)*(n:ℝ)*sqrt ((m:ℝ)*(n:ℝ)))+C_C*(n:ℝ)+C_R*(n:ℝ)) /sqrt ((m:ℝ)*(n:ℝ))+(2/(p*sqrt ((m:ℝ)*(n:ℝ))))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ))*sqrt (C_R*(n:ℝ))/sqrt ((m:ℝ)*(n:ℝ))<=η)
  (hhi_det:(2/(p^2*(m:ℝ)*(n:ℝ)))*((C_X*(n:ℝ)+2*p*sqrt ((m:ℝ)*(n:ℝ)*sqrt ((m:ℝ)*(n:ℝ))))*(C_R*(n:ℝ))+2*(p*sqrt ((m:ℝ)*(n:ℝ)))*sqrt (C_R*(n:ℝ))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ))+(C_C*(n:ℝ))*(C_X*(n:ℝ)))/sqrt ((m:ℝ)*(n:ℝ))<=η)
  (a:Sample m n)
  (hR_ok:|q8 p a - (m:ℝ)*(p*(1 - p))| <=η*sqrt ((m:ℝ)*(n:ℝ)))
  (hC_ok:|q9 p a - (n:ℝ)*(p*(1 - p))| <=η*sqrt ((m:ℝ)*(n:ℝ)))
  (hT_ok:q7 p a^2<=min 1 η*((m:ℝ)*(n:ℝ)*sqrt ((m:ℝ)*(n:ℝ))))
  (hHi_ok:eig (zh0 (z5 p a)) ⟨0,by omega⟩/(n:ℝ)<=p*(1 - p)*(1+sqrt γ)^2+η1)
  (h1Lo_ok:p*(1 - p)*(1+sqrt γ)^2 - η1<=eigenvalue a ⟨1,by omega⟩/(n:ℝ))
  (hbad:δ< |standardized p hm a - q7 p a / sqrt (p*(1 - p)*((m*n:ℕ):ℝ))|) :
  False:=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let a4:=v*(1+sqrt γ)^2
 let a5:=2*p*sqrt v
 have a6:0< a5:=by dsimp[a5];positivity
 have hη_pos:0< η:=by rw[hη];positivity
 have hη1_pos:0< η1:=by rw[hη1];positivity
 have a7:0< C_R:=by rw[hCR];positivity
 have a8:0< C_C:=by rw[hCC];positivity
 have a9:0< C_X:=by rw[hCX];positivity
 have b4:(0:ℝ)< (m:ℝ):=Nat.cast_pos.mpr (by omega);have b5:(0:ℝ)< (n:ℝ):=Nat.cast_pos.mpr hn;have b6:0< (m:ℝ)*(n:ℝ):=mul_pos b4 b5
 let sc:=sqrt ((m:ℝ)*(n:ℝ))
 have b7:0< sc:=sqrt_pos.mpr b6
 let b8:=q7 p a
 let b9:=q8 p a
 let c4:=b9 - b8^2/((m:ℝ)*(n:ℝ))
 let c5:=q9 p a
 let c6:=eig (zh0 (z5 p a)) ⟨0,by omega⟩
 let c7:=eigenvalue a ⟨0,by omega⟩
 let c8:=eigenvalue a ⟨1,by omega⟩
 let s0:=p*sc
 have c9:s0^2=p^2*(m:ℝ)*(n:ℝ):=by
  dsimp[s0,sc];rw[mul_pow,sq_sqrt b6.le];ring
 have d0:0<=c5:=div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) b4.le
 have d1:0<=c4:=by
  dsimp[c4,b9,q8,b8,q7]
  have d2:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin m))
   (fun _=>(1:ℝ)) (fun i=>∑ j:Fin n,z5 p a i j)
  simp only[one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at d2
  have h1:(∑ i:Fin m,∑ j:Fin n,z5 p a i j)^2/((m:ℝ)*(n:ℝ))<=(∑ i:Fin m,(∑ j:Fin n,z5 p a i j)^2)/(n:ℝ):=by
   rw[div_le_div_iff₀ b6 b5]
   have:=mul_le_mul_of_nonneg_right d2 b5.le;linarith
  linarith
 have d3:0<=c6:=zT (z5 p a) _
 have d4:b9<=C_R*(n:ℝ):=by
  have h1:=(abs_le.mp hR_ok).2;have h2:=mul_le_mul_of_nonneg_right hm_le hv.le;have h3:=mul_le_mul_of_nonneg_left hsc_le hη_pos.le;rw[hCR];linarith
 have d5:c4<=C_R*(n:ℝ):=by
  dsimp[c4];linarith [div_nonneg (sq_nonneg b8) b6.le]
 have d6:c5<=C_C*(n:ℝ):=by
  have h1:=(abs_le.mp hC_ok).2;have h2:=mul_le_mul_of_nonneg_left hsc_le hη_pos.le;rw[hCC];linarith
 have d7:c6<=C_X*(n:ℝ):=by rw[hCX];exact (div_le_iff₀ b5).mp hHi_ok
 have d8:|b8| <=sqrt ((m:ℝ)*(n:ℝ)*sc):=by
  rw[<-sqrt_sq_eq_abs];refine sqrt_le_sqrt (hT_ok.trans ?_);exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
 have d9:b8^2/((m:ℝ)*(n:ℝ))<=η*sc:=by
  rw[div_le_iff₀ b6]
  have h1:min 1 η*((m:ℝ)*(n:ℝ)*sc)<=η*((m:ℝ)*(n:ℝ)*sc):=
   mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  linarith
 have e3:|c8 - a4*(n:ℝ)| <=η*sc:=by
  have e4:c8<=(a4+η1)*(n:ℝ):=by rw[<-hCX];exact (q3 hm p a).trans d7
  have e5:(a4 - η1)*(n:ℝ)<=c8:=(le_div_iff₀ b5).mp h1Lo_ok;have e6:|c8 - a4*(n:ℝ)| <=η1*(n:ℝ):=abs_le.mpr ⟨by linarith,by linarith⟩
  have hη1_n:η1*(n:ℝ)<=η*sc:=by
   have e7:=mul_le_mul_of_nonneg_left hn_sc hη1_pos.le
   have e8:η1*(2/sqrt γ)=η:=by
    rw[hη1];field_simp[(sqrt_pos.mpr hγ).ne']
   have h1:η1*(n:ℝ)/sc<=η:=by
    calc η1*(n:ℝ)/sc=η1*((n:ℝ)/sc):=mul_div_assoc _ _ _
      _ <=η1*(2/sqrt γ):=e7
      _ =η:=e8
   exact (div_le_iff₀ b7).mp h1
  exact e6.trans hη1_n
 have hQ:(1/2:ℝ)*(p^2*(m:ℝ)*(n:ℝ))<=p^2*(m:ℝ)*(n:ℝ)+2*p*b8+c5 - c6:=by
  have h1:=mul_le_mul_of_nonneg_left (neg_abs_le b8) (by positivity:0<=2*p);have h2:=mul_le_mul_of_nonneg_left d8 (by positivity:0<=2*p);linarith
 have e9:=qo hm hn hp0 a;have f3:=qp hm hn hp0 a hQ;dsimp only at e9 f3
 have f4:(c4/s0^2)*(2*p*|b8| +c5+c4)+(2/s0)*sqrt c5*sqrt c6*sqrt c4<=η*sc:=by
  have h1:(c4/s0^2)*(2*p*|b8| +c5+c4)<=((C_R*(n:ℝ))/(p^2*(m:ℝ)*(n:ℝ)))*(2*p*sqrt ((m:ℝ)*(n:ℝ)*sc)+C_C*(n:ℝ)+C_R*(n:ℝ)):=by
   rw[c9]
   exact mul_le_mul (div_le_div_of_nonneg_right d5 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_left d8 (by positivity:0<=2*p)])
    (by positivity) (by positivity)
  have h2:(2/s0)*sqrt c5*sqrt c6*sqrt c4<=(2/(p*sc))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ))*sqrt (C_R*(n:ℝ)):=by
   have ha:=mul_le_mul_of_nonneg_left (sqrt_le_sqrt d6) (show 0<=2/(p*sc) by positivity);have hb:=mul_le_mul ha (sqrt_le_sqrt d7) (sqrt_nonneg _) (by positivity);exact mul_le_mul hb (sqrt_le_sqrt d5) (sqrt_nonneg _) (by positivity)
  have f5:(((C_R*(n:ℝ))/(p^2*(m:ℝ)*(n:ℝ)))*(2*p*sqrt ((m:ℝ)*(n:ℝ)*sc)+C_C*(n:ℝ)+C_R*(n:ℝ))+(2/(p*sc))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ))*sqrt (C_R*(n:ℝ)))/sc<=η:=by
   rw[add_div];exact hlo_det
  have e7:=(div_le_iff₀ b7).mp f5;linarith
 have f6:(2/s0^2)*((c6+2*p*|b8|)*c4+2*s0*sqrt c4*sqrt c5*sqrt c6+c5*c6)<=η*sc:=by
  rw[c9]
  have f7:(c6+2*p*|b8|)*c4<=(C_X*(n:ℝ)+2*p*sqrt ((m:ℝ)*(n:ℝ)*sc))*(C_R*(n:ℝ)):=
   mul_le_mul (by linarith [mul_le_mul_of_nonneg_left d8 (by positivity:0<=2*p)]) d5 d1 (by positivity)
  have f8:2*s0*sqrt c4*sqrt c5*sqrt c6<=2*(p*sc)*sqrt (C_R*(n:ℝ))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ)):=by
   have ha:=mul_le_mul_of_nonneg_left (sqrt_le_sqrt d5) (show 0<=2*(p*sc) by positivity);have hb:=mul_le_mul ha (sqrt_le_sqrt d6) (sqrt_nonneg _) (by positivity);exact mul_le_mul hb (sqrt_le_sqrt d7) (sqrt_nonneg _) (by positivity)
  have f9:c5*c6<=(C_C*(n:ℝ))*(C_X*(n:ℝ)):=
   mul_le_mul d6 d7 d3 (by positivity)
  have g0:(c6+2*p*|b8|)*c4+2*s0*sqrt c4*sqrt c5*sqrt c6+c5*c6<=(C_X*(n:ℝ)+2*p*sqrt ((m:ℝ)*(n:ℝ)*sc))*(C_R*(n:ℝ))+2*(p*sc)*sqrt (C_R*(n:ℝ))*sqrt (C_C*(n:ℝ))*sqrt (C_X*(n:ℝ))+(C_C*(n:ℝ))*(C_X*(n:ℝ)):=by linarith
  have g1:=mul_le_mul_of_nonneg_left g0 (show 0<=2/(p^2*(m:ℝ)*(n:ℝ)) by positivity);have e7:=(div_le_iff₀ b7).mp hhi_det;linarith
 have g2:|c7 - (p^2*(m:ℝ)*(n:ℝ)+2*p*b8+c5+c4)| <=η*sc:=
  abs_le.mpr ⟨by linarith,by linarith⟩
 have g3:|(m:ℝ)*v+(n:ℝ)*v+2*v*sc - a4*(n:ℝ)| <=η*sc:=by
  rw[abs_div,abs_of_pos b7,div_le_iff₀ b7] at hcenter;exact hcenter
 have g4:(topGap hm a - p^2*(m:ℝ)*(n:ℝ)+2*v*sc) - 2*p*b8=(c7 - (p^2*(m:ℝ)*(n:ℝ)+2*p*b8+c5+c4))+(c5 - (n:ℝ)*v)+(b9 - (m:ℝ)*v) - b8^2/((m:ℝ)*(n:ℝ))+((m:ℝ)*v+(n:ℝ)*v+2*v*sc - a4*(n:ℝ)) - (c8 - a4*(n:ℝ)):=by
  dsimp[topGap,c7,c8,c4];ring
 have g5:|(topGap hm a - p^2*(m:ℝ)*(n:ℝ)+2*v*sc) - 2*p*b8| <=6*η*sc:=by
  rw[g4];have g6:=abs_le.mp g2;have g7:=abs_le.mp hC_ok;have g8:=abs_le.mp hR_ok;have g9:=d9;have h8:0<=b8^2/((m:ℝ)*(n:ℝ)):=div_nonneg (sq_nonneg _) b6.le;have h9:=abs_le.mp g3;have j3:=abs_le.mp e3;exact abs_le.mpr ⟨by linarith,by linarith⟩
 have j4:standardized p hm a - b8/sqrt (v*((m*n:ℕ):ℝ))=((topGap hm a - p^2*(m:ℝ)*(n:ℝ)+2*v*sc) - 2*p*b8)/(a5*sc):=by
  dsimp only[standardized,a5,sc];rw[Nat.cast_mul,sqrt_mul hv.le];have j5:sqrt v≠0:=(sqrt_pos.mpr hv).ne';have j6:sqrt ((m:ℝ)*(n:ℝ))≠0:=b7.ne'
  change (topGap hm a - p^2*(m:ℝ)*(n:ℝ)+2*v*sqrt ((m:ℝ)*(n:ℝ))) /(2*p*sqrt v*sqrt ((m:ℝ)*(n:ℝ))) - b8/(sqrt v*sqrt ((m:ℝ)*(n:ℝ)))=_
  field_simp[hp0.ne',j5,j6]
 have j7:|standardized p hm a - b8/sqrt (v*((m*n:ℕ):ℝ))| <=(3/4:ℝ)*δ:=by
  rw[j4,abs_div,abs_of_pos (mul_pos a6 b7)]
  calc |(topGap hm a - p^2*(m:ℝ)*(n:ℝ)+2*v*sc) - 2*p*b8| / (a5*sc)
      <=(6*η*sc)/(a5*sc):=div_le_div_of_nonneg_right g5 (mul_pos a6 b7).le
    _ =(3/4:ℝ)*δ:=by rw[hη];dsimp only[a5];field_simp[a6.ne',b7.ne'];ring
 linarith
lemma vC {p γ δ:ℝ} (hp0:0< p) (hp1:p< 1) (hγ:0< γ)
  (hδ:0< δ) (m n:ℕ->ℕ) (hm:∀ k,2<=m k) (hn:∀ k,0< n k)
  (hn_top:Tendsto n atTop atTop)
  (hmn:Tendsto (fun k=>(m k:ℝ)/(n k:ℝ)) atTop (nhds γ)) :
  Tendsto (fun k=>eventProb p (fun a:Sample (m k) (n k)=>
    δ< |standardized p (hm k) a - q7 p a / sqrt (p*(1 - p)*((m k*n k:ℕ):ℝ))|))
   atTop (nhds 0):=by
 let v:=p*(1 - p)
 have hv:0< v:=mul_pos hp0 (sub_pos.mpr hp1)
 let a4:=v*(1+sqrt γ)^2
 let a5:=2*p*sqrt v
 have a6:0< a5:=by dsimp[a5];positivity
 let η:ℝ:=δ*a5/8
 have hη:0< η:=by positivity
 let η1:ℝ:=η*sqrt γ/2
 have hη1:0< η1:=by positivity
 have a7:Tendsto (fun k=>(n k:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp hn_top
 have a8:Tendsto (fun k=>(m k:ℝ)) atTop atTop:=
  (hmn.pos_mul_atTop hγ a7).congr fun k=>div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn k)).ne'
 let sc:ℕ->ℝ:=fun k=>sqrt ((m k:ℝ)*(n k:ℝ))
 have a9:Tendsto (fun k=>sc k / (n k:ℝ)) atTop (nhds (sqrt γ)):=by
  have b4:∀ k,sc k / (n k:ℝ)=sqrt ((m k:ℝ)/(n k:ℝ)):=fun k=>by
   have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);dsimp[sc];rw[sqrt_div (Nat.cast_nonneg _),sqrt_mul (Nat.cast_nonneg _)];have b6:sqrt (n k:ℝ)≠0:=(sqrt_pos.mpr b5).ne';field_simp[b5.ne',b6];rw[sq_sqrt b5.le]
  simp_rw[b4];exact (continuous_sqrt.tendsto γ).comp hmn
 have b7:Tendsto sc atTop atTop:=
  (a9.pos_mul_atTop (sqrt_pos.mpr hγ) a7).congr fun k=>
   div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn k)).ne'
 let b8:=fun k (a:Sample (m k) (n k))=>η*sc k< |q8 p a - (m k:ℝ)*v|
 let b9:=fun k (a:Sample (m k) (n k))=>η*sc k< |q9 p a - (n k:ℝ)*v|
 let c4:=fun k (a:Sample (m k) (n k))=>
  min 1 η*((m k:ℝ)*(n k:ℝ)*sc k)< q7 p a^2
 let c5:=fun k (a:Sample (m k) (n k))=>
  a4+η1< eig (zh0 (z5 p a))
   ⟨0,by have:=hm k;omega⟩/(n k:ℝ)
 let c6:=fun k (a:Sample (m k) (n k))=>
  eigenvalue a ⟨1,by have:=hm k;omega⟩/(n k:ℝ)< a4 - η1
 have c7:Tendsto (fun k=>eventProb p (b8 k)) atTop (nhds 0):=by
  have c8:∀ k,eventProb p (b8 k)<=3/(η^2*(n k:ℝ)):=fun k=>by
   have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega)
   have d0:=zo (m:=m k) (n:=n k) hp0.le hp1.le (show 0< η*sc k by dsimp[sc];positivity)
    (q8 p) ((m k:ℝ)*v)
   have d1:=qd (m:=m k) (hn k) hp0.le hp1.le;have d2:=d0.trans d1;rw[mul_pow,sq_sqrt (by positivity)] at d2;rw[le_div_iff₀ (by positivity)]
   have h1:(eventProb p (b8 k)*(η^2*(n k:ℝ)))*(m k:ℝ)<=3*(m k:ℝ):=by linarith
   exact le_of_mul_le_mul_right h1 c9
  exact squeeze_zero (fun k=>zi hp0.le hp1.le _) c8 (by
   have b4:∀ k,3/(η^2*(n k:ℝ))=(3/η^2)*(n k:ℝ)⁻¹:=fun k=>by ring
   simp_rw[b4];simpa only[mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp a7).const_mul (3/η^2))
 have d3:Tendsto (fun k=>eventProb p (b9 k)) atTop (nhds 0):=by
  have c8:∀ k,eventProb p (b9 k)<=3/(η^2*(m k:ℝ)):=fun k=>by
   have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega)
   have d0:=zo (m:=m k) (n:=n k) hp0.le hp1.le (show 0< η*sc k by dsimp[sc];positivity)
    (q9 p) ((n k:ℝ)*v)
   have d1:=qe (m:=m k) (n:=n k) (by have:=hm k;omega) hp0.le hp1.le;have d2:=d0.trans d1;rw[mul_pow,sq_sqrt (by positivity)] at d2;rw[le_div_iff₀ (by positivity)]
   have h1:(eventProb p (b9 k)*(η^2*(m k:ℝ)))*(n k:ℝ)<=3*(n k:ℝ):=by linarith
   exact le_of_mul_le_mul_right h1 b5
  exact squeeze_zero (fun k=>zi hp0.le hp1.le _) c8 (by
   have b4:∀ k,3/(η^2*(m k:ℝ))=(3/η^2)*(m k:ℝ)⁻¹:=fun k=>by ring
   simp_rw[b4];simpa only[mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp a8).const_mul (3/η^2))
 have d4:Tendsto (fun k=>eventProb p (c4 k)) atTop (nhds 0):=by
  have c8:∀ k,eventProb p (c4 k)<=v / (min 1 η*sc k):=fun k=>by
   have d5:0< (m k:ℝ)*(n k:ℝ):=mul_pos (Nat.cast_pos.mpr (by have:=hm k;omega)) (Nat.cast_pos.mpr (hn k));have d6:0< sc k:=sqrt_pos.mpr d5;have d7:0< min 1 η:=lt_min one_pos hη
   have d8:=zn (c:=min 1 η*((m k:ℝ)*(n k:ℝ)*sc k))
    (f:=fun a:Sample (m k) (n k)=>q7 p a^2)
    hp0.le hp1.le (by positivity) (fun a=>sq_nonneg _)
   rw[qa] at d8;rw[le_div_iff₀ (by positivity)]
   have h1:(eventProb p (c4 k)*(min 1 η*sc k))*((m k:ℝ)*(n k:ℝ))<=v*((m k:ℝ)*(n k:ℝ)):=by linarith
   exact le_of_mul_le_mul_right h1 d5
  exact squeeze_zero (fun k=>zi hp0.le hp1.le _) c8 (by
   have b4:∀ k,v / (min 1 η*sc k)=(v / min 1 η)*(sc k)⁻¹:=fun k=>by ring
   simp_rw[b4];simpa only[mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp b7).const_mul (v / min 1 η))
 have d9:=yO (ε:=η1) hp0 hp1 hγ hη1 m n hm hn hn_top hmn;have e3:=vw (ε:=η1) hp0 hp1 hγ hη1 m n hm hn hn_top hmn
 let e4:ℝ:=2*γ*v+2*η*sqrt γ
 let e5:ℝ:=v+2*η*sqrt γ
 let e6:ℝ:=a4+η1
 have e7:0< e4/\0< e5/\0< e6:=⟨by positivity,by positivity,by positivity⟩
 have e8:Tendsto (fun k=>(n k:ℝ)/sc k) atTop (nhds (1/sqrt γ)):=by
  rw[one_div];exact (a9.inv₀ (sqrt_pos.mpr hγ).ne').congr fun k=>inv_div _ _
 have e9:Tendsto (fun k=>sqrt (sc k)/(m k:ℝ)) atTop (nhds 0):=by
  have b4:∀ k,sqrt (sc k)/(m k:ℝ)=sqrt (sc k / (n k:ℝ))*((m k:ℝ)/(n k:ℝ))⁻¹*(sqrt (n k:ℝ))⁻¹:=fun k=>by
   have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega);have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d6:0< sc k:=sqrt_pos.mpr (mul_pos c9 b5);rw[sqrt_div d6.le];have b6:sqrt (n k:ℝ)≠0:=(sqrt_pos.mpr b5).ne';field_simp[c9.ne',b5.ne',b6];rw[sq_sqrt b5.le]
  refine Tendsto.congr (fun k=>(b4 k).symm) ?_;have h1:=(continuous_sqrt.tendsto (sqrt γ)).comp a9;have h2:=hmn.inv₀ hγ.ne';have h3:=tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp a7);simpa only[mul_zero,Function.comp_apply] using (h1.mul h2).mul h3
 have f3:Tendsto (fun k=>((n k:ℝ)/sc k)*(m k:ℝ)⁻¹) atTop (nhds 0):=by
  simpa only[mul_zero,Function.comp_apply] using e8.mul (tendsto_inv_atTop_zero.comp a8)
 have f4:Tendsto (fun k=>((m k:ℝ)/(n k:ℝ))⁻¹*(sqrt (n k:ℝ))⁻¹) atTop (nhds 0):=by
  simpa only[mul_zero,Function.comp_apply] using (hmn.inv₀ hγ.ne').mul (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp a7))
 have f5:∀ᶠ k in atTop,(m k:ℝ)<=2*γ*(n k:ℝ)/\sc k<=2*sqrt γ*(n k:ℝ)/\(n k:ℝ)/sc k<=2/sqrt γ/\
   |((m k:ℝ)*v+(n k:ℝ)*v+2*v*sc k - a4*(n k:ℝ))/sc k| <=η/\
   2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e6*(n k:ℝ)<=(1/2:ℝ)*(p^2*(m k:ℝ)*(n k:ℝ))/\
   ((e4*(n k:ℝ))/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e5*(n k:ℝ)+e4*(n k:ℝ))/sc k+(2/(p*sc k))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))*sqrt (e4*(n k:ℝ))/sc k<=η/\
   (2/(p^2*(m k:ℝ)*(n k:ℝ)))*((e6*(n k:ℝ)+2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k))*(e4*(n k:ℝ))+2*(p*sc k)*sqrt (e4*(n k:ℝ))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k<=η:=by
  have h1:∀ᶠ k in atTop,(m k:ℝ)<=2*γ*(n k:ℝ):=
   (hmn.eventually (ge_mem_nhds (by linarith:γ< 2*γ))).mono fun k hk=>
    (div_le_iff₀ (Nat.cast_pos.mpr (hn k))).mp hk
  have h2:∀ᶠ k in atTop,sc k<=2*sqrt γ*(n k:ℝ):=
   (a9.eventually (ge_mem_nhds (by linarith [sqrt_pos.mpr hγ]:sqrt γ< 2*sqrt γ))).mono fun k hk=>
    (div_le_iff₀ (Nat.cast_pos.mpr (hn k))).mp hk
  have h3:∀ᶠ k in atTop,(n k:ℝ)/sc k<=2/sqrt γ:=
   e8.eventually (ge_mem_nhds (by
    rw[div_lt_div_iff₀ (sqrt_pos.mpr hγ) (sqrt_pos.mpr hγ)];linarith [sqrt_pos.mpr hγ]))
  have h4:∀ᶠ k in atTop,|((m k:ℝ)*v+(n k:ℝ)*v+2*v*sc k - a4*(n k:ℝ))/sc k| <=η:=by
   have ht:Tendsto (fun k=>((m k:ℝ)*v+(n k:ℝ)*v+2*v*sc k - a4*(n k:ℝ))/sc k) atTop (nhds 0):=by
    have b4:∀ k,((m k:ℝ)*v+(n k:ℝ)*v+2*v*sc k - a4*(n k:ℝ))/sc k=v*(((m k:ℝ)/(n k:ℝ)+1+2*(sc k / (n k:ℝ))) - (1+sqrt γ)^2)*((n k:ℝ)/sc k):=fun k=>by
     have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d6:0< sc k:=sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by have:=hm k;omega)) b5);dsimp[a4];field_simp[b5.ne',d6.ne']
    refine Tendsto.congr (fun k=>(b4 k).symm) ?_
    have f6:Tendsto (fun k=>((m k:ℝ)/(n k:ℝ)+1+2*(sc k / (n k:ℝ))) - (1+sqrt γ)^2) atTop (nhds 0):=by
     have f7:(γ+1+2*sqrt γ) - (1+sqrt γ)^2=0:=by
      have:=sq_sqrt hγ.le;ring_nf;linarith
     rw[<-f7];exact ((hmn.add (tendsto_const_nhds (x:=(1:ℝ)))).add (a9.const_mul 2)).sub (tendsto_const_nhds (x:=(1+sqrt γ)^2))
    simpa only[mul_zero,zero_mul] using (f6.const_mul v).mul e8
   rcases (Metric.tendsto_atTop.mp ht) η hη with ⟨K,hK⟩
   exact Filter.eventually_atTop.mpr ⟨K,fun k hk=>by have h:=hK k hk;rw[Real.dist_eq,sub_zero] at h;exact h.le⟩
  have h5:∀ᶠ k in atTop,2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e6*(n k:ℝ)<=(1/2:ℝ)*(p^2*(m k:ℝ)*(n k:ℝ)):=by
   have ht:Tendsto (fun k=>(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e6*(n k:ℝ)) /(p^2*(m k:ℝ)*(n k:ℝ))) atTop (nhds 0):=by
    have b4:∀ k,(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e6*(n k:ℝ)) /(p^2*(m k:ℝ)*(n k:ℝ))=(2/p)*(sqrt (sc k))⁻¹+(e6/p^2)*(m k:ℝ)⁻¹:=fun k=>by
     have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega);have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d5:0< (m k:ℝ)*(n k:ℝ):=mul_pos c9 b5;have d6:0< sc k:=sqrt_pos.mpr d5
     have f8:sqrt ((m k:ℝ)*(n k:ℝ)*sc k)=sc k*sqrt (sc k):=by
      rw[sqrt_mul d5.le]
     have f9:sc k^2=(m k:ℝ)*(n k:ℝ):=sq_sqrt d5.le;rw[f8,add_div];congr 1
     ·rw[show p^2*(m k:ℝ)*(n k:ℝ)=p^2*sc k^2 by rw[f9];ring]
      have b6:sqrt (sc k)≠0:=(sqrt_pos.mpr d6).ne';field_simp[hp0.ne',d6.ne',b6];rw[sq_sqrt d6.le]
     ·field_simp[hp0.ne',c9.ne',b5.ne']
    refine Tendsto.congr (fun k=>(b4 k).symm) ?_
    have g0:Tendsto (fun k=>(2/p)*(sqrt (sc k))⁻¹) atTop (nhds 0):=by
     simpa only[mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp b7)).const_mul (2/p)
    have g1:Tendsto (fun k=>(e6/p^2)*(m k:ℝ)⁻¹) atTop (nhds 0):=by
     simpa only[mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp a8).const_mul (e6/p^2)
    simpa only[add_zero] using g0.add g1
   exact (ht.eventually (ge_mem_nhds (by norm_num:(0:ℝ)< 1/2))).mono fun k hk=>by
    have g2:0< p^2*(m k:ℝ)*(n k:ℝ):=by
     have:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega)
     have:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k)
     positivity
    exact (div_le_iff₀ g2).mp hk
  have h6:∀ᶠ k in atTop,((e4*(n k:ℝ))/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e5*(n k:ℝ)+e4*(n k:ℝ))/sc k+(2/(p*sc k))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))*sqrt (e4*(n k:ℝ))/sc k<=η:=by
   have ht:Tendsto (fun k=>
     ((e4*(n k:ℝ))/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e5*(n k:ℝ)+e4*(n k:ℝ))/sc k+(2/(p*sc k))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))*sqrt (e4*(n k:ℝ))/sc k)
     atTop (nhds 0):=by
    have b4:∀ k,((e4*(n k:ℝ))/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k)+e5*(n k:ℝ)+e4*(n k:ℝ))/sc k+(2/(p*sc k))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))*sqrt (e4*(n k:ℝ))/sc k=(2*e4/p)*(sqrt (sc k)/(m k:ℝ))+(e4*(e5+e4)/p^2)*(((n k:ℝ)/sc k)*(m k:ℝ)⁻¹)+(2*sqrt e5*sqrt e6*sqrt e4/p)*(((m k:ℝ)/(n k:ℝ))⁻¹*(sqrt (n k:ℝ))⁻¹):=fun k=>by
     have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega);have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d5:0< (m k:ℝ)*(n k:ℝ):=mul_pos c9 b5;have d6:0< sc k:=sqrt_pos.mpr d5;have f8:sqrt ((m k:ℝ)*(n k:ℝ)*sc k)=sc k*sqrt (sc k):=sqrt_mul d5.le _;have f9:sc k^2=(m k:ℝ)*(n k:ℝ):=sq_sqrt d5.le;have g3:sqrt (n k:ℝ)≠0:=(sqrt_pos.mpr b5).ne';rw[f8,sqrt_mul e7.2.1.le,sqrt_mul e7.2.2.le,sqrt_mul e7.1.le]
     have g4:((e4*(n k:ℝ))/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*(sc k*sqrt (sc k))+e5*(n k:ℝ)+e4*(n k:ℝ))/sc k=(2*e4/p)*(sqrt (sc k)/(m k:ℝ))+(e4*(e5+e4)/p^2)*(((n k:ℝ)/sc k)*(m k:ℝ)⁻¹):=by
      field_simp[hp0.ne',c9.ne',b5.ne',d6.ne'];ring
     have g5:(2/(p*sc k))*(sqrt e5*sqrt (n k:ℝ))*(sqrt e6*sqrt (n k:ℝ))*(sqrt e4*sqrt (n k:ℝ))/sc k=(2*sqrt e5*sqrt e6*sqrt e4/p)*(((m k:ℝ)/(n k:ℝ))⁻¹*(sqrt (n k:ℝ))⁻¹):=by
      have h1:(2/(p*sc k))*(sqrt e5*sqrt (n k:ℝ))*(sqrt e6*sqrt (n k:ℝ))*(sqrt e4*sqrt (n k:ℝ))/sc k=(2*sqrt e5*sqrt e6*sqrt e4*(sqrt (n k:ℝ)^2*sqrt (n k:ℝ))) /(p*sc k^2):=by field_simp[hp0.ne',d6.ne']
      rw[h1,sq_sqrt b5.le,f9];field_simp[hp0.ne',c9.ne',b5.ne',g3];rw[sq_sqrt b5.le]
     rw[g4,g5]
    refine Tendsto.congr (fun k=>(b4 k).symm) ?_
    have hl:=((e9.const_mul (2*e4/p)).add (f3.const_mul (e4*(e5+e4)/p^2))).add
     (f4.const_mul (2*sqrt e5*sqrt e6*sqrt e4/p))
    simpa only[mul_zero,add_zero] using hl
   exact ht.eventually (ge_mem_nhds hη)
  have h7:∀ᶠ k in atTop,(2/(p^2*(m k:ℝ)*(n k:ℝ)))*((e6*(n k:ℝ)+2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k))*(e4*(n k:ℝ))+2*(p*sc k)*sqrt (e4*(n k:ℝ))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k<=η:=by
   have ht:Tendsto (fun k=>
     (2/(p^2*(m k:ℝ)*(n k:ℝ)))*((e6*(n k:ℝ)+2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k))*(e4*(n k:ℝ))+2*(p*sc k)*sqrt (e4*(n k:ℝ))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k) atTop (nhds 0):=by
    have b4:∀ k,(2/(p^2*(m k:ℝ)*(n k:ℝ)))*((e6*(n k:ℝ)+2*p*sqrt ((m k:ℝ)*(n k:ℝ)*sc k))*(e4*(n k:ℝ))+2*(p*sc k)*sqrt (e4*(n k:ℝ))*sqrt (e5*(n k:ℝ))*sqrt (e6*(n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k=(4*e4/p)*(sqrt (sc k)/(m k:ℝ))+(2*e6*(e4+e5)/p^2)*(((n k:ℝ)/sc k)*(m k:ℝ)⁻¹)+(4*sqrt e4*sqrt e5*sqrt e6/p)*(((m k:ℝ)/(n k:ℝ))⁻¹*(sqrt (n k:ℝ))⁻¹):=fun k=>by
     have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega);have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d5:0< (m k:ℝ)*(n k:ℝ):=mul_pos c9 b5;have d6:0< sc k:=sqrt_pos.mpr d5;have f8:sqrt ((m k:ℝ)*(n k:ℝ)*sc k)=sc k*sqrt (sc k):=sqrt_mul d5.le _;have g3:sqrt (n k:ℝ)≠0:=(sqrt_pos.mpr b5).ne';rw[f8,sqrt_mul e7.1.le,sqrt_mul e7.2.1.le,sqrt_mul e7.2.2.le]
     have g6:(2/(p^2*(m k:ℝ)*(n k:ℝ)))*((e6*(n k:ℝ)+2*p*(sc k*sqrt (sc k)))*(e4*(n k:ℝ))+2*(p*sc k)*(sqrt e4*sqrt (n k:ℝ))*(sqrt e5*sqrt (n k:ℝ))*(sqrt e6*sqrt (n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k=(2/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*p*(sc k*sqrt (sc k))*(e4*(n k:ℝ)))/sc k+(2/(p^2*(m k:ℝ)*(n k:ℝ)))*(e6*(n k:ℝ)*(e4*(n k:ℝ))+(e5*(n k:ℝ))*(e6*(n k:ℝ)))/sc k+(2/(p^2*(m k:ℝ)*(n k:ℝ)))*(2*(p*sc k)*(sqrt e4*sqrt e5*sqrt e6)*(sqrt (n k:ℝ)^2*sqrt (n k:ℝ)))/sc k:=by ring
     rw[g6,sq_sqrt b5.le];congr 1
     ·congr 1
      ·field_simp[hp0.ne',c9.ne',b5.ne',d6.ne'];ring
      ·field_simp[hp0.ne',c9.ne',b5.ne',d6.ne']
     ·field_simp[hp0.ne',c9.ne',b5.ne',d6.ne',g3]
      rw[sq_sqrt b5.le];ring
    refine Tendsto.congr (fun k=>(b4 k).symm) ?_
    have hl:=((e9.const_mul (4*e4/p)).add (f3.const_mul (2*e6*(e4+e5)/p^2))).add
     (f4.const_mul (4*sqrt e4*sqrt e5*sqrt e6/p))
    simpa only[mul_zero,add_zero] using hl
   exact ht.eventually (ge_mem_nhds hη)
  filter_upwards [h1,h2,h3,h4,h5,h6,h7] with k h1k h2k h3k h4k h5k h6k h7k
  exact ⟨h1k,h2k,h3k,h4k,h5k,h6k,h7k⟩
 have g7:∀ᶠ k in atTop,eventProb p (fun a:Sample (m k) (n k)=>
    δ< |standardized p (hm k) a - q7 p a / sqrt (p*(1 - p)*((m k*n k:ℕ):ℝ))|)<=
   eventProb p (b8 k)+eventProb p (b9 k)+eventProb p (c4 k)+
   eventProb p (c5 k)+eventProb p (c6 k):=by
  filter_upwards [f5] with k ⟨hm_le,hsc_le,hn_sc,hcenter,hQ_det,hlo_det,hhi_det⟩
  have c9:(0:ℝ)< (m k:ℝ):=Nat.cast_pos.mpr (by have:=hm k;omega);have b5:(0:ℝ)< (n k:ℝ):=Nat.cast_pos.mpr (hn k);have d5:0< (m k:ℝ)*(n k:ℝ):=mul_pos c9 b5;have d6:0< sc k:=sqrt_pos.mpr d5
  have g8:eventProb p (fun a:Sample (m k) (n k)=>
     δ< |standardized p (hm k) a - q7 p a / sqrt (p*(1 - p)*((m k*n k:ℕ):ℝ))|)<=
    eventProb p (fun a=>b8 k a\/b9 k a\/c4 k a\/c5 k a\/c6 k a):=by
   refine zj hp0.le hp1.le fun a hbad=>?_
   by_contra hgood;push Not at hgood
   rcases hgood with ⟨hR_ok,hC_ok,hT_ok,hHi_ok,h1Lo_ok⟩;dsimp only[b8,b9,c4,c5,c6] at hR_ok hC_ok hT_ok hHi_ok h1Lo_ok;push Not at hR_ok hC_ok hT_ok hHi_ok h1Lo_ok
   exact vB (hm k) (hn k) hp0 hp1 hγ hδ rfl rfl rfl rfl rfl
    hm_le hsc_le hn_sc hcenter hQ_det hlo_det hhi_det a hR_ok hC_ok hT_ok hHi_ok h1Lo_ok hbad
  have g9:=zk hp0.le hp1.le (b8 k) (fun a=>b9 k a\/c4 k a\/c5 k a\/c6 k a);have h8:=zk hp0.le hp1.le (b9 k) (fun a=>c4 k a\/c5 k a\/c6 k a);have h9:=zk hp0.le hp1.le (c4 k) (fun a=>c5 k a\/c6 k a);have j3:=zk hp0.le hp1.le (c5 k) (c6 k);linarith
 have j4:Tendsto (fun k=>eventProb p (b8 k)+eventProb p (b9 k)+eventProb p (c4 k)+eventProb p (c5 k)+eventProb p (c6 k)) atTop (nhds 0):=by
  have h4:Tendsto (fun k=>eventProb p (c5 k)) atTop (nhds 0):=d9;have h5:Tendsto (fun k=>eventProb p (c6 k)) atTop (nhds 0):=e3;simpa only[add_zero] using (((c7.add d3).add d4).add h4).add h5
 exact squeeze_zero' (Eventually.of_forall fun k=>zi hp0.le hp1.le _) g7 j4
theorem main_proof:∀ (p γ:ℝ) (m n:ℕ->ℕ),0< p->p< 1->0< γ->∀ (hm:∀ k,2<=m k),(∀ k,0< n k)->Tendsto n atTop atTop->Tendsto (fun k=>(m k:ℝ)/n k) atTop (nhds γ)->(∀ t:ℝ,Tendsto
   (fun k=>eventProb p (fun a:Sample (m k) (n k)=>standardized p (hm k) a<=t))
   atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)))/\
  (∀ ε:ℝ,0< ε->Tendsto
   (fun k=>eventProb p (fun a:Sample (m k) (n k)=>
    ε< |smallest (hm k) a / (n k:ℝ) - lowerEdge p γ|))
   atTop (nhds 0)):=by
 intro p γ m n hp0 hp1 hγ hm hn hn_top hmn;constructor
 ·intro t
  have a4:Tendsto (fun k=>m k*n k) atTop atTop:=by
   refine tendsto_atTop_mono (fun k=>?_) hn_top;exact Nat.le_mul_of_pos_left (n k) (by have:=hm k;omega)
  exact qP hp0.le hp1.le m n
   (fun k a=>standardized p (hm k) a)
   (fun k a=>q7 p a / sqrt (p*(1 - p)*((m k*n k:ℕ):ℝ)))
   (qO hp0 hp1 m n a4)
   (fun δ hδ=>vC hp0 hp1 hγ hδ m n hm hn hn_top hmn) t
 ·intro ε hε
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  ·have a5:lowerEdge p γ=p*(1 - p)*(1 - sqrt γ)^2:=by
    unfold lowerEdge;exact if_pos hlt.le
   simp_rw[a5];have a6:=vx hp0 hp1 hγ hlt.le hε m n hm hn hn_top hmn;have a7:=vA hp0 hp1 hγ hlt hε m n hm hn hn_top hmn
   have a8:∀ k,eventProb p (fun a:Sample (m k) (n k)=>
      ε< |smallest (hm k) a / (n k:ℝ) - p*(1 - p)*(1 - sqrt γ)^2|)<=
     eventProb p (fun a:Sample (m k) (n k)=>
      p*(1 - p)*(1 - sqrt γ)^2+ε< smallest (hm k) a / (n k:ℝ))+
     eventProb p (fun a:Sample (m k) (n k)=>
      smallest (hm k) a / (n k:ℝ)< p*(1 - p)*(1 - sqrt γ)^2 - ε):=fun k=>by
    refine (zj hp0.le hp1.le fun a ha=>?_).trans (zk hp0.le hp1.le _ _);rcases lt_abs.mp ha with h1 | h2
    ·exact Or.inl (by linarith)
    ·exact Or.inr (by linarith)
   exact squeeze_zero (fun k=>zi hp0.le hp1.le _) a8
    (by simpa only[add_zero] using a6.add a7)
  ·have a5:lowerEdge p 1=0:=by unfold lowerEdge;simp
   simp_rw[a5];have a6:=vx hp0 hp1 one_pos le_rfl hε m n hm hn hn_top hmn;refine a6.congr fun k=>?_;congr 1;funext a
   have a9:0<=smallest (hm k) a / (n k:ℝ):=
    div_nonneg (zT (asReal a) _) (Nat.cast_nonneg _)
   simp[sub_zero,abs_of_nonneg a9]
  ·have a5:lowerEdge p γ=0:=by unfold lowerEdge;exact if_neg (not_le.mpr hgt)
   simp_rw[a5]
   have b4:∀ᶠ k in atTop,n k< m k:=by
    refine (hmn.eventually (lt_mem_nhds hgt)).mono fun k hk=>?_
    have h1:(n k:ℝ)< (m k:ℝ):=by
     have:=(lt_div_iff₀ (Nat.cast_pos.mpr (hn k))).mp hk;linarith
    exact_mod_cast h1
   have b5:∀ᶠ k in atTop,eventProb p (fun a:Sample (m k) (n k)=>
     ε< |smallest (hm k) a / (n k:ℝ) - 0|)=0:=by
    filter_upwards [b4] with k hnk
    have b6:(fun a:Sample (m k) (n k)=>ε< |smallest (hm k) a / (n k:ℝ) - 0|)=fun _=>False:=by
     funext a;apply propext;constructor
     ·intro hlt
      have h0:smallest (hm k) a=0:=
       zU (by have:=hm k;omega) hnk (asReal a)
      rw[h0,zero_div,sub_zero,abs_zero] at hlt;linarith
     ·exact False.elim
    rw[b6,z8 (P:=fun _=>False)];simp
   exact tendsto_const_nhds.congr' (b5.mono fun _ h=>h.symm)
end OMA.Mo389682
theorem OMA.solution : type_of% @OMA.S_mo_389682.main := OMA.Mo389682.main_proof
