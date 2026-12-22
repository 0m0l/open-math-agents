import OMAStatements.S_mo_326340
namespace OMA.S_mo_326340.Proof
open OMA.S_mo_326340 renaming binom->Dm,intSum->Dn,HomologyIsoZMod->Do,altSign->Dp,getNat->Dr,resBarHomotopy->Dt,binomGcd->Du,barDiff->Dv,EvenBarIsBoundary->Dw,binomGcdAux->Dx,BarIsBoundary->Dy,splitAt->D0,fact->D1,resBarDiff->D2,EvenBarIsCycle->D4,evenBarDiff->D6,gammaBasis->D8,BarIsCycle->Ea,BarInDeg->Ec,EvenBarChain->Ed,IsPrime->Ee,rationalEMDim->Eh,EvenBarInDeg->En,evenBarAdd->Eo,polyMulShift->Eu,BarChain->Ev,barAdd->E2,oddResHomotopy->E3,oddResDiff->Fb,IsComp->Ff
open Int renaming mul_zero->Dq,neg_one_mul->Dz,mul_add->D5,zero_add->D7,natCast_mul->D9,mul_assoc->Eb,add_zero->Eg,one_mul->Ej,mul_neg->Es,neg_mul->Et,mul_left_comm->Ew,zero_mul->Ez,mul_comm->E0,natCast_zero->Fe,dvd_mul_right->Fj,mul_one->Fk,mul_sub->Fl,neg_add->Fm,natCast_add->Fo,natCast_one->Fq,dvd_trans->Fu
open Nat renaming le_refl->Ds,sub_add_cancel->D3,mul_assoc->Ef,dvd_trans->Ei,lt_succ_of_lt->Em,mul_pos->Ep,pow_pos->Er,lt_succ_self->Ex,not_lt_zero->Ey,mul_comm->E1,add_sub_cancel->E4,dvd_of_mul_dvd_mul_left->E5,eq_of_mul_eq_mul_right->E6,dvd_mul_right->E7,eq_of_mul_eq_mul_left->E8,pow_succ->Fc,add_zero->Fd,mul_one->Fg,eq_one_of_dvd_one->Fh,gcd_dvd_right->Fi,gcd_dvd_left->Fn,strongRecOn->Fp,le_of_dvd->Fr
open List renaming length->Ek,eq_nil_of_length_eq_zero->El
open Classical renaming byContradiction->E9
open OMA.S_mo_326340
abbrev E:=List Nat
def Aa (n) (f) (h: ∀i,i<n->f i=0):Dn n f=0:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
  show Dn n f+f n=0
  rw[ih (λ i hi=>h i (Em hi)),h n (Ex n)];rfl
def Ab (n j) (f) (hj:j<n)
  (h: ∀i,i<n->i≠j->f i=0):Dn n f=f j:=by
 induction n with
 |zero=>exact absurd hj (Ey _)
 |succ n ih=>
  show Dn n f+f n=f j
  by_cases c3:j=n
  ·subst c3
   rw[Aa j f (λ i hi=>h i (Em hi) (Nat.ne_of_lt hi)),D7]
  ·have d8 :j<n:=by omega
   rw[ih d8 (λ i hi b7=>h i (Em hi) b7),h n (Ex n) (λ e=>c3 e.symm),
    Eg]
def Ac (n) (f g) (h: ∀i,i<n->f i=g i):
  Dn n f=Dn n g:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
  show Dn n f+f n=Dn n g+g n
  rw[ih (λ i hi=>h i (Em hi)),h n (Ex n)]
def Ad (n) (f g):
  Dn n (λ i=>f i+g i)=Dn n f+Dn n g:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
  show Dn n (λ i=>f i+g i)+(f n+g n)=(Dn n f+f n)+(Dn n g+g n)
  rw[ih];omega
def Ae (n) (c) (f):
  Dn n (λ i=>c*f i)=c*Dn n f:=by
 induction n with
 |zero=>show (0)=c*0;rw[Dq]
 |succ n ih=>
  show Dn n (λ i=>c*f i)+c*f n=c*(Dn n f+f n)
  rw[ih,D5]
def Af (n):Dm n 0=1:=by cases n<;>rfl
def Ag (n):Dm n 1=n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
  show Dm n 0+Dm n 1=n+1
  rw[Af,ih];omega
def Ah (k m:Nat):
  divPowPow (D8 1) k m=(D1 k)*D8 k m:=by
 induction k generalizing m with
 |zero=>
  show D8 0 m=((1:Nat):Int)*D8 0 m
  rw[Int.ofNat_one,Ej]
 |succ k ih=>
  show Dn (m+1) (λ i=>(Dm m i)*D8 1 i*divPowPow (D8 1) k (m-i))=
   (((k+1)*D1 k:Nat):Int)*D8 (k+1) m
  cases m with
  |zero=>
   show Dn 0 _+(Dm 0 0)*D8 1 0*_=_
   have h1:D8 1 0=0:=rfl
   have h2:D8 (k+1) 0=0:=by
    show (if 0=k+1 then (1) else 0)=0
    rw[if_neg (by omega)]
   rw[h1,h2,Dq,Ez,Dq];rfl
  |succ m=>
   rw[Ab (m+2) 1 _ (by omega) (λ i _ hi=>by
    have:D8 1 i=0:=by
     show (if i=1 then (1) else 0)=0
     rw[if_neg hi]
    rw[this,Dq,Ez])]
   rw[ih,Ag]
   have a3:D8 1 1=1:=rfl
   rw[a3,Fk]
   show ((m+1:Nat):Int)*((D1 k)*(if m+1-1=k then (1) else 0))=
    (((k+1)*D1 k:Nat):Int)*(if m+1=k+1 then (1) else 0)
   by_cases d9:m=k
   ·subst d9
    rw[if_pos (by omega),if_pos rfl,Fk,Fk,D9]
   ·rw[if_neg (by omega),if_neg (by omega),Dq,Dq,Dq]
def Ai:
  (∀d:Nat,1≤d->
   (∀f g:Nat->Int,(∀k,Eu d f k=Eu d g k) -> ∀k,f k=g k)∧
   (∀h:Nat->Int,(∀k,k<d->h k=0)↔ ∃f:Nat->Int,∀k,Eu d f k=h k))∧
  (∀n:Nat,1≤n->
   Eh n 0 0=1∧
   Eh n 1 (2*n)=1∧
   (∀r p q:Nat,2≤r->
    Eh n p q=0∨(r≤p∧Eh n (p-r) (q+r-1)=0)∨p<r)):=by
 refine ⟨λ d _=>⟨λ f g h k=> ?_,λ h=>⟨λ hh=>⟨λ k=>h (k+d),λ k=> ?_⟩, ?_⟩⟩,
  λ n _=>⟨?_, ?_,λ r p q hr=> ?_⟩⟩
 ·have:=h (k+d)
  unfold Eu at this
  rw[if_pos (by omega),if_pos (by omega),E4] at this
  exact this
 ·unfold Eu
  by_cases hk:d≤k
  ·rw[if_pos hk];show h (k-d+d)=h k;rw[D3 hk]
  ·rw[if_neg hk,hh k (by omega)]
 ·intro ⟨f,hf⟩ k hk
  rw[<-hf k]
  unfold Eu
  rw[if_neg (by omega)]
 ·unfold Eh;rw[if_pos (Or.inl ⟨rfl,rfl⟩)]
 ·unfold Eh;rw[if_pos (Or.inr ⟨rfl,rfl⟩)]
 ·unfold Eh
  by_cases h:(p=0∧q=0)∨(p=1∧q=2*n)
  ·right;right;omega
  ·left;rw[if_neg h]
def bez (a b): ∃x y:Int,x*a+y*b=(Nat.gcd a b:Int):=by
 induction a,b using Nat.gcd.induction with
 |H0 n=>exact ⟨0,1,by rw[Nat.gcd_zero_left];omega⟩
 |H1 m n _ ih=>
  have ⟨x,y,h⟩:=ih
  rw[<-Nat.gcd_rec] at h
  refine ⟨y-x*((n/m:Nat):Int),x, ?_⟩
  have hn:(n)=((n%m:Nat):Int)+(m)*((n/m:Nat):Int):=by
   have:=Nat.mod_add_div n m
   rw[<-D9,<-Fo,this]
  rw[hn,Int.sub_mul,D5,Eb,E0 ((n/m:Nat):Int) (m)]
  omega
def Aj (k j): ∀i,1≤i->i≤j->Dx k j∣Dm k i:=by
 induction j with
 |zero=>intro i h1 h2;omega
 |succ j ih=>
  intro i h1 h2
  show Nat.gcd (Dx k j) (Dm k (j+1))∣Dm k i
  by_cases b7:i=j+1
  ·subst b7;exact Fi _ _
  ·exact Ei (Fn _ _) (ih i h1 (by omega))
def Ak (k j d) (h: ∀i,1≤i->i≤j->d∣Dm k i):d∣Dx k j:=by
 induction j with
 |zero=>exact Nat.dvd_zero d
 |succ j ih=> exact Nat.dvd_gcd (ih (λ i h1 h2=>h i h1 (by omega))) (h (j+1) (by omega) (Ds _))
def Al (k j): ∃a:Nat->Int,
  Dn j (λ i=>a i*(Dm k (i+1):Int))=(Dx k j):=by
 induction j with
 |zero=>exact ⟨λ _=>0,rfl⟩
 |succ j ih=>
  have ⟨a,ha⟩:=ih
  have ⟨x,y,e5⟩:=bez (Dx k j) (Dm k (j+1))
  refine ⟨λ i=>if i<j then x*a i else y, ?_⟩
  show Dn j (λ i=>(if i<j then x*a i else y)*(Dm k (i+1):Int))+
    (if j<j then x*a j else y)*(Dm k (j+1):Int)=
   (Nat.gcd (Dx k j) (Dm k (j+1)):Int)
  rw[if_neg (Nat.lt_irrefl j),<-e5,<-ha,<-Ae]
  congr 1
  apply Ac
  intro i hi
  show (if i<j then x*a i else y)*_=x*(a i*_)
  rw[if_pos hi,Eb]
def Am (n k):Dm (n+1) (k+1)=Dm n k+Dm n (k+1):=rfl
def An (n k) (h:n<k):Dm n k=0:=by
 induction n generalizing k with
 |zero=>cases k with
  |zero=>omega
  |succ k=>rfl
 |succ n ih=>cases k with
  |zero=>omega
  |succ k=>rw[Am,ih k (by omega),ih (k+1) (by omega)]
def Ao (n A B D k) (h1:(n+1)*A=(A+B)*(k+1)) (h2:(n+1)*B=D*(k+2)):
  (n+2)*(A+B)=(A+B+D)*(k+2):=by
 have e1:(A+B+D)*(k+2)=(A+B)*(k+1)+(A+B)+D*(k+2):=by rw[Nat.add_mul (A+B) D,show k+2=(k+1)+1 from rfl,Nat.mul_add (A+B) (k+1) 1,Fg]
 have e2:(n+2)*(A+B)=(n+1)*A+A+((n+1)*B+B):=by rw[show n+2=(n+1)+1 from rfl,Nat.add_mul,Nat.one_mul,Nat.mul_add];omega
 rw[e1,e2,h1,h2];omega
def Ap (n k):(n+1)*Dm n k=Dm (n+1) (k+1)*(k+1):=by
 induction n generalizing k with
 |zero=>
  cases k with
  |zero=>rfl
  |succ k=>rw[An 0 (k+1) (by omega),An 1 (k+2) (by omega)];omega
 |succ n ih=>
  cases k with
  |zero=>
   have:=Ag (n+2)
   rw[Af]
   show (n+2)*1=Dm (n+2) 1*1
   omega
  |succ k=> exact Ao n (Dm n k) (Dm n (k+1)) (Dm (n+1) (k+2)) k (ih k) (ih (k+1))
def Aq {p} (hp:Ee p):2≤p:=hp.1
def Ar {p t} (hp:Ee p) (ht: ¬p∣t):Nat.Coprime p t:=by
 rcases hp.2 _ (Fn p t) with h|h
 ·exact h
 ·exact absurd (h▸Fi p t) ht
def As {p a b} (hp:Ee p) (h:p∣a*b):p∣a∨p∣b:=by
 by_cases ha:p∣a
 ·exact Or.inl ha
 ·exact Or.inr ((Ar hp ha).dvd_of_dvd_mul_left h)
def At (l) (hl:2≤l): ∀i,0<i-> ∃b t,i=l^b*t∧ ¬l∣t:=by
 intro i
 induction i using Fp with
 |ind i ih=>
  intro hi
  by_cases hd:l∣i
  ·have ⟨j,hj⟩:=hd
   have c4:0<j:=by
    cases j with
    |zero=>rw[Nat.mul_zero] at hj;omega
    |succ j=>omega
   have e6:j<i:=by
    rw[hj]
    have:1*j<l*j:=Nat.mul_lt_mul_of_pos_right (by omega) c4
    omega
   have ⟨b,t,a9,ht⟩:=ih j e6 c4
   refine ⟨b+1,t, ?_,ht⟩
   rw[hj,a9,Fc,E1 (l^b) l,Ef]
  ·exact ⟨0,i,by rw[Nat.pow_zero,Nat.one_mul],hd⟩
def Au {l a m i} (hl:Ee l) (hm:0<m) (b8:0<i) (hi:i<l^a):
    l∣Dm (l^a*m) i:=by
  have b0:=Aq hl
  have hk:0<l^a*m:=Ep (Er (by omega)) hm
  have ⟨b,t,a9,ht⟩:=At l b0 i b8
  have e7:b<a:=by
    apply Nat.lt_of_not_le
    intro c5
    have h1:l^a∣i:=a9▸Ei (Nat.pow_dvd_pow l c5) (E7 _ _)
    have:=Fr b8 h1
    omega
  have key:=Ap (l^a*m-1) (i-1)
  rw[D3 hk,D3 b8,a9] at key
  have d3:l^a=l^b*l^(a-b):=by rw[<-Nat.pow_add,Nat.add_sub_cancel' (Nat.le_of_lt e7)]
  have e8:0<l^b:=Er (by omega)
  have e2:l^b*(l^(a-b)*m*Dm (l^a*m-1) (l^b*t-1))=
      l^b*(t*Dm (l^a*m) (l^b*t)):=by
    calc l^b*(l^(a-b)*m*Dm (l^a*m-1) (l^b*t-1))
        =l^a*m*Dm (l^a*m-1) (l^b*t-1):=by rw[Ef (l^(a-b)),<-Ef (l^b),<-d3,Ef]
      _=Dm (l^a*m) (l^b*t)*(l^b*t):=key
      _=l^b*(t*Dm (l^a*m) (l^b*t)):=by rw[E1 (Dm _ _),Ef]
  have e3:=E8 e8 e2
  have d4:l∣t*Dm (l^a*m) (l^b*t):=by
    rw[<-e3]
    have c5:0<a-b:=by omega
    exact Ei (Ei (Nat.dvd_refl l) (by
      rw[show a-b=(a-b-1)+1 by omega,Fc];exact Nat.dvd_mul_left l _))
      (Ei (E7 _ m) (E7 _ _))
  rcases As hl d4 with h|h
  ·exact absurd h ht
  ·rw[a9];exact h
def Av (j):Dp (j+1)= -Dp j:=by
 unfold Dp
 by_cases h:j%2=0
 ·rw[if_neg (by omega),if_pos h]
 ·rw[if_pos (by omega),if_neg h];rfl
def Aw {l a m} (hl:Ee l) (hm:0<m):
  ∀j,j<l^a-> ∃s:Int,(Dm (l^a*m-1) j:Int)=Dp j+(l)*s:=by
 have b0:=Aq hl
 have hK:0<l^a*m:=Ep (Er (by omega)) hm
 intro j
 induction j with
 |zero=>intro _;exact ⟨0,by rw[Af];rfl⟩
 |succ j ih=>
  intro hj
  have ⟨s,hs⟩:=ih (by omega)
  have ⟨c,hc⟩:=Au (a:=a) (m:=m) (i:=j+1) hl hm (by omega) hj
  have hp:Dm (l^a*m-1+1) (j+1)=
    Dm (l^a*m-1) j+Dm (l^a*m-1) (j+1):=rfl
  rw[D3 hK,hc] at hp
  refine ⟨c-s, ?_⟩
  have e9 :((l*c:Nat):Int)=(Dm (l^a*m-1) j:Int)+(Dm (l^a*m-1) (j+1):Int):=by rw[hp,Fo]
  rw[hs,D9] at e9
  rw[Av,Fl]
  omega
def nd {l a m j} (hl:Ee l) (hm:0<m) (hj:j<l^a):
  ¬l∣Dm (l^a*m-1) j:=by
 intro ⟨c,hc⟩
 have ⟨s,hs⟩:=Aw hl hm j hj
 rw[hc,D9] at hs
 have h1:(l)*(c-s)=Dp j:=by rw[Fl];omega
 have h2:Int.natAbs (Dp j)=1:=by
  unfold Dp;by_cases h:j%2=0
  ·rw[if_pos h];rfl
  ·rw[if_neg h];rfl
 have h3:=congrArg Int.natAbs h1
 rw[Int.natAbs_mul,h2,Int.natAbs_natCast] at h3
 have:=Nat.eq_one_of_mul_eq_one_right h3
 have:=Aq hl
 omega
def Ax (l a m) (hl:2≤l) (hm:0<m):
  Dm (l^a*m) (l^a)=m*Dm (l^a*m-1) (l^a-1):=by
 have hK:0<l^a*m:=Ep (Er (by omega)) hm
 have hA:0<l^a:=Er (by omega)
 have key:=Ap (l^a*m-1) (l^a-1)
 rw[D3 hK,D3 hA] at key
 apply E8 hA
 rw[<-Ef,key,E1]
def Ay {p l} (hp:Ee p) (hl:Ee l): ∀a,p∣l^a->p=l:=by
 intro a
 induction a with
 |zero=>
  intro h
  have:=Fh h
  have:=Aq hp
  omega
 |succ a ih=>
  intro h
  rw[Fc] at h
  rcases As hp h with h1|h1
  ·exact ih h1
  ·rcases hl.2 p h1 with h2|h2
   ·have:=Aq hp;omega
   ·exact h2
def Az: ∀n,2≤n-> ∃l,Ee l∧l∣n:=by
 intro n
 induction n using Fp with
 |ind n ih=>
  intro hn
  by_cases h: ∀d:Nat,d∣n->d=1∨d=n
  ·exact ⟨n,⟨hn,h⟩,Nat.dvd_refl n⟩
  ·have: ∃d,d∣n∧d≠1∧d≠n:=by
    apply E9
    intro f0
    apply h
    intro d hd
    by_cases h1:d=1
    ·exact Or.inl h1
    ·by_cases h2:d=n
     ·exact Or.inr h2
     ·exact absurd ⟨d,hd,h1,h2⟩ f0
   have ⟨d,hd,h1,h2⟩:=this
   have i7:d≠0:=by intro e;subst e;rw[Nat.zero_dvd] at hd;omega
   have i8:d≤n:=Fr (by omega) hd
   have ⟨l,hl,f8⟩:=ih d (by omega) (by omega)
   exact ⟨l,hl,Ei f8 hd⟩
def A0 (p r) (hp:Ee p) (hr:1≤r):Du (p^r)=p:=by
 have f9:=Aq hp
 have b4:p^r=p^(r-1)*p:=by rw[<-Fc,Nat.succ_eq_add_one,D3 hr]
 have g0:p^(r-1)<p^r:=Nat.pow_lt_pow_right (by omega) (by omega)
 have d5:0<p^(r-1):=Er (by omega)
 unfold Du
 have g1:p∣Dx (p^r) (p^r-1):=by
  apply Ak
  intro i h1 h2
  have:=Au (a:=r) (m:=1) (i:=i) hp (by omega) (by omega) (by omega)
  rw[Fg] at this
  exact this
 have a3:Dx (p^r) (p^r-1)∣Dm (p^r) 1:=
  Aj _ _ 1 (Ds 1) (by omega)
 rw[Ag] at a3
 have a5:Dx (p^r) (p^r-1)∣Dm (p^r) (p^(r-1)):=
  Aj _ _ _ d5 (by omega)
 rw[b4,Ax p (r-1) p f9 (by omega)] at a5
 rw[<-b4] at a5
 have ⟨g',c6⟩:=g1
 rw[c6] at a3 a5
 have hc: ¬p∣Dm (p^(r-1)*p-1) (p^(r-1) -1):=nd hp (by omega) (by omega)
 rw[<-b4] at hc
 have d1:g' ∣Dm (p^r-1) (p^(r-1) -1):=E5 (by omega) a5
 have d2:g' ∣p^(r-1):=by
  rw[b4,E1 (p^(r-1)) p] at a3
  exact E5 (by omega:0<p) a3
 have g2:Nat.Coprime (Dm (p^r-1) (p^(r-1) -1)) (p^(r-1)):=
  Nat.Coprime.pow_right _ (Ar hp hc).symm
 have:=Nat.dvd_gcd d1 d2
 rw[g2.gcd_eq_one] at this
 rw[c6,Fh this,Fg]
def A5 (k p q) (hk:2≤k) (hp:Ee p) (hq:Ee q) (g3:p≠q)
  (c7:p∣k) (c8:q∣k):Du k=1:=by
 unfold Du
 apply E9
 intro hg
 have g4:Dx k (k-1)∣k:=by
  have:=Aj k (k-1) 1 (Ds 1) (by omega)
  rw[Ag] at this;exact this
 have i9:Dx k (k-1)≠0:=by intro e;rw[e,Nat.zero_dvd] at g4;omega
 have ⟨l,hl,g5⟩:=Az (Dx k (k-1)) (by omega)
 have b0:=Aq hl
 have ⟨a,m,a6,g6⟩:=At l b0 k (by omega)
 have c9:0<m:=by
  cases m with
  |zero=>rw[Nat.mul_zero] at a6;omega
  |succ m=>omega
 have j0:m≠1:=by
  intro e
  rw[e,Fg] at a6
  rw[a6] at c7 c8
  exact g3 ((Ay hp hl a c7).trans (Ay hq hl a c8).symm)
 have hA:0<l^a:=Er (by omega)
 have g0:l^a<k:=by
  rw[a6]
  have:l^a*1<l^a*m:=Nat.mul_lt_mul_of_pos_left (by omega) hA
  omega
 have b9:Dx k (k-1)∣Dm k (l^a):=Aj _ _ _ hA (by omega)
 have hb:Dm k (l^a)=m*Dm (l^a*m-1) (l^a-1):=by rw[a6];exact Ax l a m b0 c9
 rw[hb] at b9
 rcases As hl (Ei g5 b9) with h|h
 ·exact g6 h
 ·exact nd hl c9 (by omega) h
def A6 (w) (h:AllPos w):w.length≤listSum w:=by
 induction w with
 |nil=>exact Ds 0
 |cons a w ih=>
  have ⟨h1,h2⟩:=h
  have:=ih h2
  show w.length+1≤a+listSum w
  omega
def A7 (u v): ∀(w) (r),r<w.length->
  (D0 r u v w).length=w.length+1:=by
 intro w
 induction w with
 |nil=>intro r h;exact absurd h (Ey _)
 |cons a w ih=>
  intro r h
  cases r with
  |zero=>rfl
  |succ r=>
   show (a::D0 r u v w).length=(a::w).length+1
   have:=ih r (by simp at h;omega)
   simp only[List.length_cons,this]
def A8 (f:Ev) (w)
  (h: ∀w' :E,w'.length=w.length+1->f w' =0):Dv f w=0:=by
 unfold Dv
 apply Aa
 intro r hr
 show Dp (r+1)*Dn (Dr r w-1) (λ j=>(Dm (Dr r w) (j+1):Int)*
  f (D0 r (j+1) (Dr r w- (j+1)) w))=0
 rw[Aa _ _ (λ j _=>by rw[h _ (A7 _ _ w r hr),Dq]),Dq]
def A9 (w):Dv (λ _=>(0)) w=0:=
 A8 _ w (λ _ _=>rfl)
def Ba {p k} {f:Ev} (hf:Ec p k f) (w) (hw:w.length≠p):
  f w=0:=
 hf w (λ h=>hw h.1)
def Bb {p k} {f:Ev} (hp:p≤1) (hf:Ec p k f) (w):
  Dv f w=0:=by
 cases w with
 |nil=>rfl
 |cons a w=>exact A8 f _ (λ w' a1 =>Ba hf w' (by simp at a1;omega))
def Bc {p k} {f:Ev} (d0:k<p) (hf:Ec p k f) (w):
  f w=0:=by
 apply hf w
 intro ⟨h1,h2,h3⟩
 have:=A6 w h3
 omega
def Bd {k b} {f:Ev} (hf:Ec 1 k f) (hb:b≠k):f [b]=0:=
 hf [b] (λ h=>hb (by have:=h.2.1;show b=k;exact (Fd b).symm.trans this))
def Be {p k} (h: ∀f,Ea p k f-> ∀w,f w=0):
  Do E2 (Ea p k) (Dy p k) 1:=by
 unfold Do
 rw[if_pos rfl]
 intro f hf
 exact ⟨λ _=>0,λ _ _=>rfl,λ w=>by rw[A9,h f hf w]⟩
def Bf (n) (d) (f) (h: ∀i,i<n->d∣f i):
  d∣Dn n f:=by
 induction n with
 |zero=>exact Int.dvd_zero d
 |succ n ih=> exact Int.dvd_add (ih (λ i hi=>h i (Em hi))) (h n (Ex n))
def Bg (g:Ev) (a):
  Dv g [a]= -Dn (a-1) (λ j=>(Dm a (j+1):Int)*g [j+1,a- (j+1)]):=by
 show 0+Dp 1*Dn (a-1) (λ j=>(Dm a (j+1):Int)*g [j+1,a- (j+1)])=_
 show 0+(-1)*_=_
 rw[D7,Dz]
def gq (k:Nat) (c:Nat->Int):Ev:=λ w=>
 match w with
 |[u,v]=>if u+v=k∧1≤u∧1≤v then c (u-1) else 0
 |_=>0
def Bh (k) (c:Nat->Int) (w) (hw:w.length≠2):gq k c w=0:=by
 match w with
 |[]=>rfl
 |[_]=>rfl
 |[_,_]=>exact absurd rfl hw
 |_::_::_::_=>rfl
def Bi (k) (c:Nat->Int):Ec 2 k (gq k c):=by
 intro w hw
 match w with
 |[]=>rfl
 |[_]=>rfl
 |[u,v]=>
  show (if u+v=k∧1≤u∧1≤v then c (u-1) else 0)=0
  rw[if_neg]
  intro ⟨h1,h2,h3⟩
  apply hw
  refine ⟨rfl, ?_,⟨h2,h3,trivial⟩⟩
  show u+(v+0)=k
  omega
 |_::_::_::_=>rfl
def Bj (k:Nat) (hk:1≤k):
  Do E2 (Ea 1 k) (Dy 1 k) (Du k):=by
 have b2: ∀f,Dy 1 k f->((Du k:Nat):Int)∣f [k]:=by
  intro f ⟨g,_,hg⟩
  rw[<-hg [k],Bg]
  apply Int.dvd_neg.mpr
  apply Bf
  intro j hj
  exact Fu (Int.natCast_dvd_natCast.mpr (Aj k (k-1) (j+1) (by omega) (by omega)))
   (Fj _ _)
 have a7: ∀f,Ec 1 k f-> ∀q:Int,f [k]=(Du k:Int)*q->Dy 1 k f:=by
  intro f hf q hq
  have ⟨a,ha⟩:=Al k (k-1)
  refine ⟨gq k (λ j=> -(q*a j)),Bi k _,λ w=> ?_⟩
  match w with
  |[]=>rw[Ba hf [] (by simp)];rfl
  |[b]=>
   rw[Bg]
   by_cases hb:b=k
   ·rw[hb]
    have hs:Dn (k-1) (λ j=>(Dm k (j+1):Int)*gq k (λ j=> -(q*a j)) [j+1,k- (j+1)])=
      Dn (k-1) (λ j=> -q*(a j*(Dm k (j+1):Int))):=by
     apply Ac
     intro j hj
     show (Dm k (j+1):Int)*(if j+1+(k- (j+1))=k∧1≤j+1∧1≤k- (j+1)
      then-(q*a (j+1-1)) else 0)=_
     rw[if_pos ⟨by omega,by omega,by omega⟩,E4,Es,Et,
      E0 (Dm k (j+1):Int),Eb]
    rw[hs,Ae,ha,hq]
    show-(-q*(Dx k (k-1):Int))=(Dx k (k-1):Int)*q
    rw[Et,Int.neg_neg,E0]
   ·rw[Aa,Bd hf hb]
    ·rfl
    intro j hj
    show (Dm b (j+1):Int)*(if j+1+(b- (j+1))=k∧1≤j+1∧1≤b- (j+1)
      then-(q*a (j+1-1)) else 0)=0
    rw[if_neg (λ h=>hb (by omega)),Dq]
  |x::y::z=>
   rw[A8 _ _ (λ w' a1 =>Bh k _ w' (by simp at a1;omega)),
    Ba hf _ (by simp)]
 unfold Do
 by_cases hm:Du k=1
 ·rw[if_pos hm]
  intro f hf
  exact a7 f hf.1 (f [k]) (by rw[hm];show f [k]=((1:Nat):Int)*f [k];rw[Fq,Ej])
 ·rw[if_neg hm]
  have hz: ∀z:Int,Ec 1 k (λ w=>if w=[k] then z else 0):=by
   intro z w hw
   show (if w=[k] then z else 0)=0
   rw[if_neg]
   intro e
   apply hw
   rw[e]
   exact ⟨rfl,by show k+0=k;rfl,⟨hk,trivial⟩⟩
  refine ⟨λ f=>f [k],λ _ _=>rfl,λ f hf=>⟨λ hb=>b2 f hb,λ ⟨q,hq⟩=>a7 f hf.1 q hq⟩,
   λ z=>⟨λ w=>if w=[k] then z else 0,⟨hz z,λ w=>Bb (k:=k) (Ds 1) (hz z) w⟩, ?_⟩⟩
  show (if [k]=[k] then z else 0)=z
  rw[if_pos rfl]
def Bk:Do E2 (Ea 0 0) (Dy 0 0) 0:=by
 unfold Do
 rw[if_neg (by decide)]
 have hz: ∀z:Int,Ec 0 0 (λ w=>if w=[] then z else 0):=by
  intro z w hw
  show (if w=[] then z else 0)=0
  rw[if_neg]
  intro e;apply hw;rw[e];exact ⟨rfl,rfl,trivial⟩
 refine ⟨λ f=>f [],λ _ _=>rfl,λ f hf=>⟨λ ⟨g,_,hg⟩=>⟨0, ?_⟩,λ ⟨q,hq⟩=> ?_⟩,
  λ z=>⟨λ w=>if w=[] then z else 0,⟨hz z,λ w=>Bb (k:=0) (by decide) (hz z) w⟩, ?_⟩⟩
 ·show f []=((0:Nat):Int)*0
  rw[<-hg []];rfl
 ·refine ⟨λ _=>0,λ _ _=>rfl,λ w=> ?_⟩
  rw[A9]
  cases w with
  |nil=>
   have:f []=((0:Nat):Int)*q:=hq
   rw[this,Fe,Ez]
  |cons a w=>exact (Ba hf.1 _ (by simp)).symm
 ·show (if ([]:E)=[] then z else 0)=z
  rw[if_pos rfl]
def Bl:
  (Do E2 (Ea 0 0) (Dy 0 0) 0)∧
  (∀k:Nat,1≤k->Do E2 (Ea 0 k) (Dy 0 k) 1)∧
  (∀p k:Nat,k<p->Do E2 (Ea p k) (Dy p k) 1)∧
  (Do E2 (Ea 1 1) (Dy 1 1) 0)∧
  (∀k:Nat,2≤k->Do E2 (Ea 1 k) (Dy 1 k) (Du k))∧
  (∀p r:Nat,Ee p->1≤r->Du (p^r)=p)∧
  (∀k p q:Nat,2≤k->Ee p->Ee q->p≠q->p∣k->q∣k->Du k=1):=by
 refine ⟨Bk,λ k hk=>Be (λ f hf w=> ?_),λ p k d0=>Be (λ f hf w=>Bc d0 hf.1 w),
  Bj 1 (Ds 1),λ k hk=>Bj k (by omega),A0,A5⟩
 apply hf.1 w
 intro ⟨h1,h2,_⟩
 cases w with
 |nil=>have:0=k:=h2;omega
 |cons a w=>simp at h1
def Bm (n):Dm n n=1:=by
 induction n with
 |zero=>rfl
 |succ n ih=>rw[Am,ih,An n (n+1) (by omega)]
def Bn (n):0<D1 n:=by
 induction n with
 |zero=>exact Nat.zero_lt_one
 |succ n ih=>exact Ep (Nat.succ_pos n) ih
def Bo: ∀n a b,a+b=n->Dm (a+b) a*D1 a*D1 b=D1 (a+b):=by
 intro n
 induction n with
 |zero=>
  intro a b h
  have ha:a=0:=by omega
  have hb:b=0:=by omega
  subst ha;subst hb;rfl
 |succ n ih=>
  intro a b h
  cases a with
  |zero=>rw[Nat.zero_add,Af];show 1*1*D1 b=D1 b;grind
  |succ a=>
   cases b with
   |zero=>rw[Fd,Bm];show 1*D1 (a+1)*1=D1 (a+1);grind
   |succ b=>
    have e1:=ih a (b+1) (by omega)
    have e2:=ih (a+1) b (by omega)
    have hs:a+1+(b+1)=(a+(b+1))+1:=by omega
    have b1:a+(b+1)=a+1+b:=by omega
    rw[hs,Am]
    show (Dm (a+(b+1)) a+Dm (a+(b+1)) (a+1))*((a+1)*D1 a)*((b+1)*D1 b)=
     (a+(b+1)+1)*D1 (a+(b+1))
    have e2' :Dm (a+(b+1)) (a+1)*((a+1)*D1 a)*D1 b=D1 (a+(b+1)):=by rw[b1];exact e2
    have e1' :Dm (a+(b+1)) a*D1 a*((b+1)*D1 b)=D1 (a+(b+1)):=e1
    generalize Dm (a+(b+1)) a=X at e1' ⊢
    generalize Dm (a+(b+1)) (a+1)=Y at e2' ⊢
    generalize D1 (a+(b+1))=F at e1' e2' ⊢
    generalize D1 a=FA at e1' e2' ⊢
    generalize D1 b=FB at e1' e2' ⊢
    grind
def Bp (a b):Dm (a+b) a=Dm (a+b) b:=by
 have h1:=Bo (a+b) a b rfl
 have h2:=Bo (b+a) b a rfl
 rw[Nat.add_comm b a] at h2
 have hp:0<D1 a*D1 b:=Ep (Bn a) (Bn b)
 apply E6 hp
 rw[<-Ef,h1,E1 (D1 a),<-Ef,h2]
def Bq (n) (f):
  Dn (n+1) f=f 0+Dn n (λ j=>f (j+1)):=by
 induction n with
 |zero=>show (0)+f 0=f 0+0;omega
 |succ n ih=>
  show Dn (n+1) f+f (n+1)=f 0+(Dn n (λ j=>f (j+1))+f (n+1))
  rw[ih];omega
def Br (n) (f):Dn n f=Dn n (λ j=>f (n-1-j)):=by
 induction n generalizing f with
 |zero=>rfl
 |succ n ih=>
  rw[Bq n (λ j=>f (n+1-1-j))]
  show Dn n f+f n=f (n+1-1-0)+Dn n (λ j=>f (n+1-1- (j+1)))
  rw[ih f]
  rw[Ac n (λ j=>f (n+1-1- (j+1))) (λ j=>f (n-1-j)) (λ j hj=>by
   congr 1;omega)]
  rw[show n+1-1-0=n by omega,Int.add_comm]
def Bs (f:Ev) (w):Dv f w=
  Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=> (Dm (Dr r w) (j+1):Int)*f (D0 r (j+1) (Dr r w- (j+1)) w))):=rfl
def Bt (p) (g:Nat->E->Int)
  (hg: ∀m w,¬(w.length=p∧AllPos w) ->g m w=0) (m) (w)
  (b5:m≠0∨w≠[]):
  D2 (Dt g) m w+Dt (D2 g) m w=g m w:=by
 cases m with
 |succ m=>
  have h1:Dt (D2 g) (m+1) w=0:=rfl
  have h2:Dv (Dt g (m+1)) w=0:=A8 _ _ (λ _ _=>rfl)
  show Dn (m+1) (λ j=>(Dm (m+1) (j+1):Int)*Dt g (m+1- (j+1)) ((j+1)::w))
   +Dv (Dt g (m+1)) w+Dt (D2 g) (m+1) w=g (m+1) w
  rw[h1,h2,Ab (m+1) m _ (by omega) (λ j hj j1=>by
   rw[show m+1- (j+1)=(m-j-1)+1 by omega]
   show (Dm (m+1) (j+1):Int)*0=0
   rw[Dq])]
  rw[show m+1- (m+1)=0 by omega,Bm]
  show ((1):Int)*(if 1≤m+1 then g (m+1) w else 0)+0+0=g (m+1) w
  rw[if_pos (by omega)];omega
 |zero=>
  cases w with
  |nil=>exact absurd rfl (b5.resolve_left (λ h=>h rfl))
  |cons a w=>
   have hD:Dt (D2 g) 0 (a::w)=if 1≤a then D2 g a w else 0:=rfl
   have hL:D2 (Dt g) 0 (a::w)=Dv (Dt g 0) (a::w):=by show Dn 0 _+_=_;exact D7 _
   rw[hD,hL]
   refine (congrArg (λ t=>t+(if 1≤a then D2 g a w else 0))
    (Bs (Dt g 0) (a::w))).trans ?_
   show Dn (w.length+1) _+_=_
   rw[Bq]
   have g7:Dp (0+1)*Dn (Dr 0 (a::w) -1) (λ j=>
     (Dm (Dr 0 (a::w)) (j+1):Int)*
      Dt g 0 (D0 0 (j+1) (Dr 0 (a::w) - (j+1)) (a::w)))=
     -Dn (a-1) (λ j=>(Dm a (j+1):Int)*g (j+1) ((a- (j+1))::w)):=by
    show (-1)*Dn (a-1) (λ j=>(Dm a (j+1):Int)*
      (if 1≤j+1 then g (j+1) ((a- (j+1))::w) else 0))=_
    rw[Dz]
    congr 1
   rw[g7]
   by_cases ha:1≤a
   ·have g8:Dn w.length (λ r=>Dp (r+1+1)*Dn (Dr (r+1) (a::w) -1) (λ j=>
      (Dm (Dr (r+1) (a::w)) (j+1):Int)*
       Dt g 0 (D0 (r+1) (j+1) (Dr (r+1) (a::w) - (j+1)) (a::w))))=
      (-1)*Dv (g a) w:=by
     refine Eq.trans ?_ (congrArg (λ t=> -1*t) (Bs (g a) w)).symm
     rw[<-Ae]
     apply Ac
     intro r _
     rw[Av]
     show-Dp (r+1)*Dn (Dr r w-1) (λ j=>(Dm (Dr r w) (j+1):Int)*
      (if 1≤a then g a (D0 r (j+1) (Dr r w- (j+1)) w) else 0))=_
     rw[Et,Dz]
     congr 2
     apply Ac
     intro j _
     rw[if_pos ha]
    rw[g8,if_pos ha]
    show _=g 0 (a::w)
    show _+(Dn a (λ j=>(Dm a (j+1):Int)*g (a- (j+1)) ((j+1)::w))+Dv (g a) w)=_
    obtain ⟨a',rfl⟩: ∃a',a=a' +1:=⟨a-1,by omega⟩
    show _+((Dn a' (λ j=>(Dm (a' +1) (j+1):Int)*g (a' +1- (j+1)) ((j+1)::w))+
     (Dm (a' +1) (a' +1):Int)*g (a' +1- (a' +1)) ((a' +1)::w))+Dv (g (a' +1)) w)=_
    rw[Bm,show a' +1- (a' +1)=0 by omega,show a' +1-1=a' by omega]
    have d6:Dn a' (λ j=>(Dm (a' +1) (j+1):Int)*g (j+1) ((a' +1- (j+1))::w))=
      Dn a' (λ j=>(Dm (a' +1) (j+1):Int)*g (a' +1- (j+1)) ((j+1)::w)):=by
     rw[Br]
     apply Ac
     intro j hj
     have e1:a' -1-j+1=a' +1- (j+1):=by omega
     have e2:a' +1- (a' +1- (j+1))=j+1:=by omega
     rw[e1,e2]
     have:=Bp (j+1) (a' +1- (j+1))
     rw[show j+1+(a' +1- (j+1))=a' +1 by omega] at this
     rw[this]
    rw[d6]
    generalize Dn a' (λ j=>(Dm (a' +1) (j+1):Int)*g (a' +1- (j+1)) ((j+1)::w))=S
    generalize Dv (g (a' +1)) w=B
    show-S+ -1*B+(S+((1):Int)*g 0 ((a' +1)::w)+B)=g 0 ((a' +1)::w)
    omega
   ·have g9:a=0:=by omega
    subst g9
    rw[if_neg ha,hg 0 (0::w) (λ ⟨_,h,_⟩=>by omega)]
    rw[Aa w.length _ (λ r _=>by
     show Dp (r+1+1)*Dn (Dr r w-1) (λ j=>(Dm (Dr r w) (j+1):Int)*
      (if 1≤0 then g 0 (D0 r (j+1) (Dr r w- (j+1)) w) else 0))=0
     rw[Aa _ _ (λ j _=>by rw[if_neg (by omega),Dq]),Dq])]
    rfl
def Bu:
  (∀p:Nat,∀c:OddResChain,OddResInDeg p c->
   ∀m w,(m≠0∨w≠[]) ->
    ((Fb (E3 c)).1 m w+(E3 (Fb c)).1 m w=c.1 m w)∧
    ((Fb (E3 c)).2 m w+(E3 (Fb c)).2 m w=c.2 m w))∧
  (∀c:OddResChain,∀w:E,
   oddResTensorZ (Fb c) w=Dv (oddResTensorZ c) w):=
 ⟨λ p c hc m w b5=>⟨Bt p c.1 hc.1 m w b5,Bt p c.2 hc.2 m w b5⟩,
 λ c w=>by show Dn 0 _+_=_;exact D7 _⟩
def bd (f:E->Int):E->Int:=Dv f
def Bv (f) (w):bd f w=
  Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=> (Dm (Dr r w) (j+1):Int)*f (D0 r (j+1) (Dr r w- (j+1)) w))):=rfl
def Bw (w):bd (λ _=>(0)) w=0:=A9 w
def TT (a:Nat) (f:E->Int) (w:E):Int:=
 Dn (a-1) (λ j=>(Dm a (j+1):Int)*f ((j+1)::(a- (j+1))::w))
def sh (a:Nat) (f:E->Int):E->Int:=λ v=>f (a::v)
def Bx (f:E->Int) (a) (w:E):
  bd f (a::w)= -(TT a f w+bd (sh a f) w):=by
 rw[Bv,Bv (sh a f) w]
 show Dn (w.length+1) _=_
 rw[Bq]
 have h0:Dp (0+1)*Dn (Dr 0 (a::w) -1) (λ j=>
   (Dm (Dr 0 (a::w)) (j+1):Int)*f (D0 0 (j+1) (Dr 0 (a::w) - (j+1)) (a::w)))=
   -TT a f w:=by
  show (-1)*TT a f w=_
  rw[Dz]
 rw[h0,Fm]
 congr 1
 rw[<-Dz,<-Ae]
 apply Ac
 intro r _
 rw[Av,Et,Dz]
 rfl
def By (f g) (w):
  bd (λ v=>f v+g v) w=bd f w+bd g w:=by
 show Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=>
   (Dm (Dr r w) (j+1):Int)*(f (D0 r (j+1) (Dr r w- (j+1)) w)+
    g (D0 r (j+1) (Dr r w- (j+1)) w))))=
  Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=> (Dm (Dr r w) (j+1):Int)*f (D0 r (j+1) (Dr r w- (j+1)) w)))+
  Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=> (Dm (Dr r w) (j+1):Int)*g (D0 r (j+1) (Dr r w- (j+1)) w)))
 rw[<-Ad]
 apply Ac
 intro r _
 rw[<-D5,<-Ad]
 congr 1
 apply Ac
 intro j _
 rw[D5]
def Bz (c) (f) (w):
  bd (λ v=>c*f v) w=c*bd f w:=by
 show Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=>
   (Dm (Dr r w) (j+1):Int)*(c*f (D0 r (j+1) (Dr r w- (j+1)) w))))=
  c*Dn w.length (λ r=>Dp (r+1)*Dn (Dr r w-1) (λ j=> (Dm (Dr r w) (j+1):Int)*f (D0 r (j+1) (Dr r w- (j+1)) w)))
 rw[<-Ae]
 apply Ac
 intro r _
 rw[Ew c]
 congr 1
 rw[<-Ae]
 apply Ac
 intro j _
 rw[Ew]
def B0 (n) (F:Nat->E->Int) (w):
  bd (λ v=>Dn n (λ j=>F j v)) w=Dn n (λ j=>bd (F j) w):=by
 induction n with
 |zero=>exact Bw w
 |succ n ih=> exact (By (λ v=>Dn n (λ j=>F j v)) (F n) w).trans (by rw[ih];rfl)
def B1 (N) (G:Nat->Nat->Int):
  Dn N (λ j=>Dn j (λ i=>G i (j-i-1)))=
   Dn N (λ x=>Dn (N-1-x) (λ y=>G x y)):=by
 induction N with
 |zero=>rfl
 |succ N ih=>
  show Dn N (λ j=>Dn j (λ i=>G i (j-i-1)))+Dn N (λ i=>G i (N-i-1))=
   Dn N (λ x=>Dn (N+1-1-x) (λ y=>G x y))+Dn (N+1-1-N) (λ y=>G N y)
  rw[ih,show N+1-1-N=0 by omega]
  show _=_+0
  rw[Eg,<-Ad]
  apply Ac
  intro x hx
  rw[show N+1-1-x=(N-1-x)+1 by omega]
  show _=Dn (N-1-x) (λ y=>G x y)+G x (N-1-x)
  rw[show N-x-1=N-1-x by omega]
def B2 (a s t) (j2:t≤s) (j3:s≤a):
  Dm a s*Dm s t=Dm a t*Dm (a-t) (s-t):=by
 have e1:=Bo a s (a-s) (by omega)
 have e2:=Bo s t (s-t) (by omega)
 have e3:=Bo a t (a-t) (by omega)
 have e4:=Bo (a-t) (s-t) (a-s) (by omega)
 rw[show s+(a-s)=a by omega] at e1
 rw[show t+(s-t)=s by omega] at e2
 rw[show t+(a-t)=a by omega] at e3
 rw[show s-t+(a-s)=a-t by omega] at e4
 have hp:0<D1 t*D1 (s-t)*D1 (a-s):=
  Ep (Ep (Bn t) (Bn (s-t))) (Bn (a-s))
 apply E6 hp
 generalize Dm a s=A1 at e1⊢
 generalize Dm s t=A2 at e2⊢
 generalize Dm a t=A3 at e3⊢
 generalize Dm (a-t) (s-t)=A4 at e4⊢
 generalize D1 a=Fa at e1 e3
 generalize D1 s=Fs at e1 e2
 generalize D1 (a-t)=Fat at e3 e4
 generalize D1 t=Ft at e2 e3⊢
 generalize D1 (s-t)=Fst at e2 e4⊢
 generalize D1 (a-s)=Fas at e1 e4⊢
 grind
def B3 (a) (f:E->Int) (w:E):
  Dn (a-1) (λ j=>(Dm a (j+1):Int)*TT (j+1) f ((a- (j+1))::w))=
   Dn (a-1) (λ j=>(Dm a (j+1):Int)*TT (a- (j+1)) (sh (j+1) f) w):=by
 let G:Nat->Nat->Int:=λ x y=> ((Dm a (x+y+2)*Dm (x+y+2) (x+1):Nat):Int)*f ((x+1)::(y+1)::(a- (x+y+2))::w)
 have hL:Dn (a-1) (λ j=>(Dm a (j+1):Int)*TT (j+1) f ((a- (j+1))::w))=
   Dn (a-1) (λ j=>Dn j (λ i=>G i (j-i-1))):=by
  apply Ac
  intro j hj
  unfold TT
  rw[<-Ae,show j+1-1=j by omega]
  apply Ac
  intro i hi
  show _=((Dm a (i+(j-i-1)+2)*Dm (i+(j-i-1)+2) (i+1):Nat):Int)*
   f ((i+1)::(j-i-1+1)::(a- (i+(j-i-1)+2))::w)
  rw[show i+(j-i-1)+2=j+1 by omega,show j-i-1+1=j+1- (i+1) by omega,
   D9,Eb]
 have hR:Dn (a-1) (λ j=>(Dm a (j+1):Int)*TT (a- (j+1)) (sh (j+1) f) w)=
   Dn (a-1) (λ x=>Dn (a-1-1-x) (λ y=>G x y)):=by
  apply Ac
  intro x hx
  unfold TT
  rw[<-Ae,show a- (x+1) -1=a-1-1-x by omega]
  apply Ac
  intro y hy
  show (Dm a (x+1):Int)*((Dm (a- (x+1)) (y+1):Int)*
    f ((x+1)::(y+1)::(a- (x+1) - (y+1))::w))=
   ((Dm a (x+y+2)*Dm (x+y+2) (x+1):Nat):Int)*f ((x+1)::(y+1)::(a- (x+y+2))::w)
  rw[B2 a (x+y+2) (x+1) (by omega) (by omega),show x+y+2- (x+1)=y+1 by omega,
   show a- (x+1) - (y+1)=a- (x+y+2) by omega,D9,Eb]
 rw[hL,hR,B1]
def dd (w:E): ∀f:E->Int,bd (bd f) w=0:=by
 induction w with
 |nil=>intro f;rfl
 |cons a w ih=>
  intro f
  rw[Bx]
  have i0:sh a (bd f)=λ v=>(-1)*(TT a f v+bd (sh a f) v):=by funext v;show bd f (a::v)=_;rw[Bx,Dz]
  rw[i0,Bz,By,ih (sh a f),Eg]
  have hT:bd (λ v=>TT a f v) w=
    Dn (a-1) (λ j=>(Dm a (j+1):Int)*bd (sh (a- (j+1)) (sh (j+1) f)) w):=by
   unfold TT
   rw[B0]
   apply Ac
   intro j _
   rw[<-Bz]
   rfl
  have i1:TT a (bd f) w=Dn (a-1) (λ j=>(Dm a (j+1):Int)*
    (-(TT (j+1) f ((a- (j+1))::w))+
     (TT (a- (j+1)) (sh (j+1) f) w+bd (sh (a- (j+1)) (sh (j+1) f)) w))):=by
   unfold TT
   apply Ac
   intro j _
   rw[Bx,Fm,Bx,Int.neg_neg]
   rfl
  rw[hT,i1]
  rw[Ac (a-1) _ (λ j=>(Dm a (j+1):Int)*(-(TT (j+1) f ((a- (j+1))::w)))+
    ((Dm a (j+1):Int)*TT (a- (j+1)) (sh (j+1) f) w+
     (Dm a (j+1):Int)*bd (sh (a- (j+1)) (sh (j+1) f)) w)) (λ j _=>by
    rw[D5,D5])]
  rw[Ad,Ad]
  rw[Ac (a-1) (λ j=>(Dm a (j+1):Int)*(-(TT (j+1) f ((a- (j+1))::w))))
   (λ j=>(-1)*((Dm a (j+1):Int)*TT (j+1) f ((a- (j+1))::w))) (λ j _=>by
    rw[Es,Dz]),Ae,B3]
  generalize Dn (a-1) (λ j=>(Dm a (j+1):Int)*TT (a- (j+1)) (sh (j+1) f) w)=X
  generalize Dn (a-1) (λ j=>(Dm a (j+1):Int)*bd (sh (a- (j+1)) (sh (j+1) f)) w)=Y
  omega
def B4 (l): ∀(w) (r),r<w.length->Dr r (w++l)=Dr r w:=by
 intro w
 induction w with
 |nil=>intro r h;exact absurd h (Ey _)
 |cons a w ih=>
  intro r h
  cases r with
  |zero=>rfl
  |succ r=>exact ih r (by simp at h;omega)
def B5 (w) (b):Dr w.length (w++[b])=b:=by
 induction w with
 |nil=>rfl
 |cons a w ih=>exact ih
def B6 (u v) (l): ∀(w) (r),r<w.length->
  D0 r u v (w++l)=D0 r u v w++l:=by
 intro w
 induction w with
 |nil=>intro r h;exact absurd h (Ey _)
 |cons a w ih=>
  intro r h
  cases r with
  |zero=>rfl
  |succ r=>
   show a::D0 r u v (w++l)=a::D0 r u v w++l
   rw[ih r (by simp at h;omega)];rfl
def B7 (c:E->Int) (w:E):
  bd (λ v=>Dp (v.length+1)*c (v++[1])) w= - (Dp (w.length+1)*bd c (w++[1])):=by
 rw[Bv,Bv c (w++[1])]
 have hl:(w++[1]).length=w.length+1:=by simp
 rw[hl]
 show _= -(Dp (w.length+1)*(Dn w.length _+_))
 have c2:Dp (w.length+1)*Dn (Dr w.length (w++[1]) -1) (λ j=>
   (Dm (Dr w.length (w++[1])) (j+1):Int)*
    c (D0 w.length (j+1) (Dr w.length (w++[1]) - (j+1)) (w++[1])))=0:=by
  rw[B5];exact Dq _
 dsimp only
 rw[c2,Eg,<-Et,<-Ae]
 apply Ac
 intro r hr
 rw[B4 _ w r hr,Ew (-Dp (w.length+1))]
 congr 1
 rw[<-Ae]
 apply Ac
 intro j _
 rw[A7 _ _ w r hr,B6 _ _ _ w r hr,Av (w.length+1),Ew]
def B8 (c:Ed) (w:E):
  (D6 (D6 c)).1 w=0∧(D6 (D6 c)).2 w=0:=by
 constructor
 ·exact dd w c.1
 ·show bd (λ v=>bd c.2 v+Dp (v.length+1)*c.1 (v++[1])) w+
   Dp (w.length+1)*bd c.1 (w++[1])=0
  rw[By,dd w c.2]
  have:=B7 c.1 w
  omega
def RR (g:Nat->E->Int) (m:Nat) (w:E):Int:=
 Dn m (λ j=>(Dm m (j+1):Int)*g (m- (j+1)) ((j+1)::w))
def B9 (g:Nat->E->Int) (m) (w):
  D2 g m w=RR g m w+bd (g m) w:=rfl
def Ca (N) (G:Nat->Nat->Int):
  Dn N (λ x=>Dn (N-1-x) (λ y=>G x y))=
   Dn N (λ y=>Dn (N-1-y) (λ x=>G x y)):=by
 rw[<-B1 N G,<-B1 N (λ y x=>G x y)]
 apply Ac
 intro j _
 rw[Br j]
 apply Ac
 intro i hi
 show G (j-1-i) (j- (j-1-i) -1)=G (j-i-1) i
 rw[show j- (j-1-i) -1=i by omega,show j-i-1=j-1-i by omega]
def Cb (m) (g:Nat->E->Int) (w:E):
  Dn m (λ j=>(Dm m (j+1):Int)*RR g (m- (j+1)) ((j+1)::w))=
   Dn m (λ j=>(Dm m (j+1):Int)*TT (j+1) (g (m- (j+1))) w):=by
 let G:Nat->Nat->Int:=λ x y=>
  ((Dm m (x+y+2)*Dm (x+y+2) (x+1):Nat):Int)*
   g (m- (x+y+2)) ((x+1)::(y+1)::w)
 have hL:Dn m (λ j=>(Dm m (j+1):Int)*RR g (m- (j+1)) ((j+1)::w))=
   Dn m (λ y=>Dn (m-1-y) (λ x=>G x y)):=by
  apply Ac
  intro y hy
  unfold RR
  rw[<-Ae,show m- (y+1)=m-1-y by omega]
  apply Ac
  intro x hx
  show _=((Dm m (x+y+2)*Dm (x+y+2) (x+1):Nat):Int)*
   g (m- (x+y+2)) ((x+1)::(y+1)::w)
  have hs:=Bp (x+1) (y+1)
  rw[show x+1+(y+1)=x+y+2 by omega] at hs
  rw[hs,B2 m (x+y+2) (y+1) (by omega) (by omega),show x+y+2- (y+1)=x+1 by omega,
   show m-1-y- (x+1)=m- (x+y+2) by omega,show m- (y+1)=m-1-y by omega,
   D9,Eb]
 have hR:Dn m (λ j=>(Dm m (j+1):Int)*TT (j+1) (g (m- (j+1))) w)=
   Dn m (λ j=>Dn j (λ i=>G i (j-i-1))):=by
  apply Ac
  intro j hj
  unfold TT
  rw[<-Ae,show j+1-1=j by omega]
  apply Ac
  intro i hi
  show _=((Dm m (i+(j-i-1)+2)*Dm (i+(j-i-1)+2) (i+1):Nat):Int)*
   g (m- (i+(j-i-1)+2)) ((i+1)::(j-i-1+1)::w)
  rw[show i+(j-i-1)+2=j+1 by omega,show j-i-1+1=j+1- (i+1) by omega,
   D9,Eb]
 rw[hL,hR,B1,Ca]
def Cc (g:Nat->E->Int) (m) (w:E):
  D2 (D2 g) m w=0:=by
 rw[B9]
 have h1:bd (D2 g m) w=Dn m (λ j=>(Dm m (j+1):Int)*bd (sh (j+1) (g (m- (j+1)))) w):=by
  have e:bd (D2 g m) w=bd (λ v=>RR g m v+bd (g m) v) w:=rfl
  rw[e,By,dd w (g m),Eg]
  unfold RR
  rw[B0]
  apply Ac
  intro j _
  rw[<-Bz]
  rfl
 have h2:RR (D2 g) m w=Dn m (λ j=>(Dm m (j+1):Int)*
   (RR g (m- (j+1)) ((j+1)::w)+(-(TT (j+1) (g (m- (j+1))) w)+
    -(bd (sh (j+1) (g (m- (j+1)))) w)))):=by
  unfold RR
  apply Ac
  intro j _
  rw[B9,<-Fm,<-Bx]
  rfl
 rw[h1,h2]
 rw[Ac m _ (λ j=>(Dm m (j+1):Int)*RR g (m- (j+1)) ((j+1)::w)+
   ((-1)*((Dm m (j+1):Int)*TT (j+1) (g (m- (j+1))) w)+
    (-1)*((Dm m (j+1):Int)*bd (sh (j+1) (g (m- (j+1)))) w))) (λ j _=>by
   rw[D5,D5,Es,Es,Dz,Dz])]
 rw[Ad,Ad,Ae,Ae,Cb]
 omega
def Cd (f):bd f []=0:=rfl
def Ce (f:E->Int) (a):bd f [a]= -(TT a f []):=by rw[Bx,Cd,Eg]
def Cf (f:E->Int) (a b):bd f [a,b]= -(TT a f [b])+TT b (sh a f) []:=by rw[Bx,Bx (sh a f),Cd];omega
def Cg (a) (f:E->Int) (w:E)
  (h: ∀j,j<a-1->f ((j+1)::(a- (j+1))::w)=0):TT a f w=0:=
 Aa _ _ (λ j hj=>by rw[h j hj,Dq])
def Ch (f:E->Int) (w:E):TT 1 f w=0:=rfl
def Ci (f:E->Int) (w:E):TT 2 f w=2*f (1::1::w):=by
 show 0+((Dm 2 1):Int)*f (1::(2-1)::w)=_
 rw[D7];rfl
def Cj (f:E->Int) (w:E):
  TT 3 f w=3*f (1::2::w)+3*f (2::1::w):=by
 show 0+((Dm 3 1):Int)*f (1::(3-1)::w)+((Dm 3 2):Int)*f (2::(3-2)::w)=_
 rw[D7];rfl
def Ck (f) (w)
  (h: ∀w' :E,w'.length=w.length+1->f w' =0):bd f w=0:=A8 f w h
def Cl (L:E) (q:Int):E->Int:=λ v=>if v=L then q else 0
def Cm {L v} {q} (h:v≠L):Cl L q v=0:=by unfold Cl;rw[if_neg h]
def Cn (L) (q):Cl L q L=q:=by unfold Cl;rw[if_pos rfl]
def Co (w) (h:Ff 2 2 w):w=[1,1]:=by
 have ⟨h1,h2,h3⟩:=h
 match w,h1,h2,h3 with
 |[a,b],_,h2,⟨ha,hb,_⟩=>
  have:a+(b+0)=2:=h2
  have e1:a=1:=by omega
  have e2:b=1:=by omega
  rw[e1,e2]
def Cp (w) (h:Ff 2 3 w):w=[1,2]∨w=[2,1]:=by
 have ⟨h1,h2,h3⟩:=h
 match w,h1,h2,h3 with
 |[a,b],_,h2,⟨ha,hb,_⟩=>
  have:a+(b+0)=3:=h2
  by_cases e:a=1
  ·left;rw[e,show b=2 by omega]
  ·right;rw[show a=2 by omega,show b=1 by omega]
def Cq (w) (h:Ff 3 3 w):w=[1,1,1]:=by
 have ⟨h1,h2,h3⟩:=h
 match w,h1,h2,h3 with
 |[a,b,c],_,h2,⟨ha,hb,hc,_⟩=>
  have:a+(b+(c+0))=3:=h2
  rw[show a=1 by omega,show b=1 by omega,show c=1 by omega]
def Cr:Do E2 (Ea 2 2) (Dy 2 2) 1:=by
 apply Be
 intro f ⟨hf,hc⟩ w
 have h0:f [1,1]=0:=by
  have h1:=hc [2]
  have e:Dv f [2]=bd f [2]:=rfl
  have e1:=Ce f 2
  have e2:=Ci f []
  omega
 by_cases hw:Ff 2 2 w
 ·rw[Co w hw];exact h0
 ·exact hf w hw
def Cs {w w' :E} (h:w.length≠w'.length):w≠w' :=λ e=>h (e▸rfl)
def Ct:Do E2 (Ea 2 3) (Dy 2 3) 2:=by
 unfold Do
 rw[if_neg (by decide)]
 have d7: ∀f,Ea 2 3 f->f [2,1]= -f [1,2]:=by
  intro f ⟨_,hc⟩
  have h1:=hc [3]
  have e:Dv f [3]=bd f [3]:=rfl
  have e1:=Ce f 3
  have e2:=Cj f []
  omega
 have a0: ∀f,Ec 2 3 f-> ∀w,w≠[1,2] ->w≠[2,1] ->f w=0:=by
  intro f hf w h1 h2
  apply hf w
  intro hc
  rcases Cp w hc with e|e
  ·exact h1 e
  ·exact h2 e
 refine ⟨λ f=>f [1,2],λ _ _=>rfl,λ f hf=>⟨λ ⟨g,_,hg⟩=>⟨g [1,1,1], ?_⟩,
  λ ⟨q,hq⟩=>⟨Cl [1,1,1] q, ?_,λ w=> ?_⟩⟩,λ z=> ?_⟩
 ·have h1:=hg [1,2]
  have e:Dv g [1,2]=bd g [1,2]:=rfl
  have e1:=Cf g 1 2
  have e2:=Ch g [2]
  have e3:=Ci (sh 1 g) []
  have e4:sh 1 g [1,1]=g [1,1,1]:=rfl
  show f [1,2]=2*g [1,1,1]
  omega
 ·intro w hw
  apply Cm
  intro e;apply hw;rw[e];exact ⟨rfl,rfl,⟨Ds 1,Ds 1,Ds 1,trivial⟩⟩
 ·show bd (Cl [1,1,1] q) w=f w
  have i2 :f [1,2]=2*q:=hq
  match w with
  |[]=>
   have:=a0 f hf.1 [] (by decide) (by decide)
   rw[Cd];omega
  |[a]=>
   have:=a0 f hf.1 [a] (by simp) (by simp)
   rw[Ce,Cg a _ [] (λ j _=>Cm (Cs (by simp)))]
   omega
  |[a,b]=>
   rw[Cf]
   by_cases a2:a=1∧b=2
   ·obtain ⟨rfl,rfl⟩:=a2
    rw[Ch,Ci]
    have e:sh 1 (Cl [1,1,1] q) [1,1]=q:=Cn _ _
    rw[e];omega
   ·by_cases a4:a=2∧b=1
    ·obtain ⟨rfl,rfl⟩:=a4
     rw[Ch,Ci,Cn]
     have:=d7 f hf
     omega
    ·rw[Cg a (Cl [1,1,1] q) [b] (λ j hj=>Cm (λ e=>a4 (by
       injection e with e1 e2;injection e2 with e2 e3;injection e3 with e3 _
       exact ⟨by omega,by omega⟩))),
      Cg b (sh a (Cl [1,1,1] q)) [] (λ j hj=>
       Cm (L:=[1,1,1]) (v:=a::(j+1)::(b- (j+1))::[]) (λ e=>a2 (by
       injection e with e1 e2;injection e2 with e2 e3;injection e3 with e3 _
       exact ⟨by omega,by omega⟩)))]
     have:=a0 f hf.1 [a,b] (λ e=>a2 (by injection e with e1 e2;injection e2 with e2 _;exact ⟨by omega,by omega⟩))
      (λ e=>a4 (by injection e with e1 e2;injection e2 with e2 _;exact ⟨by omega,by omega⟩))
     omega
  |x::y::z::t=>
   have:=a0 f hf.1 (x::y::z::t) (Cs (by simp)) (Cs (by simp))
   rw[Ck _ _ (λ w' a1 =>Cm (Cs (by simp at a1 ⊢;omega)))]
   omega
 ·let c:E->Int:=λ w=>if w=[1,2] then z else if w=[2,1] then-z else 0
  have b6:c [1,2]=z:=rfl
  have b3:Ec 2 3 c:=by
   intro w hw
   show (if w=[1,2] then z else if w=[2,1] then-z else 0)=0
   rw[if_neg (λ e=>hw (by rw[e];exact ⟨rfl,rfl,⟨Ds 1,by decide,trivial⟩⟩)),
    if_neg (λ e=>hw (by rw[e];exact ⟨rfl,rfl,⟨by decide,Ds 1,trivial⟩⟩))]
  refine ⟨c,⟨b3,λ w=> ?_⟩,b6⟩
  show bd c w=0
  match w with
  |[]=>rfl
  |[a]=>
   rw[Ce]
   by_cases h3:a=3
   ·subst h3;rw[Cj]
    show-(3*(if [1,2]=[1,2] then z else _)+3*(if [2,1]=[1,2] then z else if [2,1]=[2,1] then-z else 0))=0
    rw[if_pos rfl,if_neg (by decide),if_pos rfl];omega
   ·rw[Cg a _ [] (λ j hj=>b3 _ (λ ⟨_,h2,_⟩=>h3 (by
     have:j+1+(a- (j+1)+0)=3:=h2
     omega)))]
    rfl
  |x::y::t=> exact Ck _ _ (λ w' a1 =>b3 w' (λ ⟨h1,_,_⟩=>by simp at a1;omega))
def Cu (c:Ed) (w):(D6 c).1 w=bd c.1 w:=rfl
def Cv (c:Ed) (w):
  (D6 c).2 w=bd c.2 w+Dp (w.length+1)*c.1 (w++[1]):=rfl
def Cw (L) (q) (w) (h:L.length≠w.length+1):
  bd (Cl L q) w=0:=
 Ck _ _ (λ w' a1 =>Cm (λ e=>h (by rw[<-a1,e])))
def Cx (a) (q) (w):bd (Cl [a] q) w=0:=by
 cases w with
 |nil=>rfl
 |cons x w=>exact Cw _ _ _ (by simp)
def Cy (w) (a) (ha:a≠1):w++[1]≠[a]:=by
 intro e
 cases w with
 |nil=>injection e with e1;exact ha e1.symm
 |cons x w=>have:=congrArg Ek e;simp at this
def Cz (w) (a) (e:w++[1]=[a,1]):w=[a]:=by
 match w,e with
 |[b],e=>injection e with e1;rw[e1]
 |[],e=>have:=congrArg Ek e;simp at this
 |_::_::_,e=>have:=congrArg Ek e;simp at this
def C0:Ed:=(λ _=>0,λ _=>0)
def C1 (p k):En p k C0:=by
 refine ⟨λ _ _=>rfl, ?_⟩
 by_cases hk:k=0
 ·rw[if_pos hk];exact λ _=>rfl
 ·rw[if_neg hk];exact λ _ _=>rfl
def C2 {p k}
  (h: ∀c,D4 p k c->(∀w,c.1 w=0)∧(∀w,c.2 w=0)):
  Do Eo (D4 p k) (Dw p k) 1:=by
 unfold Do
 rw[if_pos rfl]
 intro c hc
 have ⟨h1,h2⟩:=h c hc
 refine ⟨C0,C1 _ _,λ w=> ?_,λ w=> ?_⟩
 ·rw[Cu,h1 w];exact A9 w
 ·rw[Cv,h2 w]
  show Dv (λ _=>0) w+Dp (w.length+1)*0=0
  rw[A9,Dq];rfl
def C3 {p k} {c:Ed} (hk:k≠0) (h:En p k c):
  Ec p k c.1∧Ec p (k-1) c.2:=by
 have ⟨h1,h2⟩:=h
 rw[if_neg hk] at h2
 exact ⟨h1,h2⟩
def C4 {p k} {w} (h:w.length≠p): ¬Ff p k w:=λ hc=>h hc.1
def C5 {k a} (h:Ff 1 k [a]):a=k:=by have:=h.2.1;exact (Fd a).symm.trans this
def C6 (k) (hk:1≤k):Ff 1 k [k]:=⟨rfl,Fd k,⟨hk,trivial⟩⟩
def C7 {k} {f:Ev} (hf:Ec 1 k f) (w) (hw:w≠[k]):f w=0:=by
 apply hf w
 intro hc
 match w,hc with
 |[a],hc=>exact hw (by rw[C5 hc])
def C8:Do Eo (D4 0 0) (Dw 0 0) 0:=by
 unfold Do
 rw[if_neg (by decide)]
 have a0: ∀c:Ed,En 0 0 c->(∀w,w≠[] ->c.1 w=0)∧ ∀w,c.2 w=0:=by
  intro c ⟨h1,h2⟩
  rw[if_pos rfl] at h2
  exact ⟨λ w hw=>h1 w (λ hc=>hw (El hc.1)),h2⟩
 refine ⟨λ c=>c.1 [],λ _ _=>rfl,λ c hc=>⟨λ ⟨g,_,a3,_⟩=>⟨0, ?_⟩,λ ⟨q,hq⟩=> ?_⟩,
  λ z=>⟨(Cl [] z,λ _=>0),⟨⟨λ w hw=>Cm (λ e=>hw (by rw[e];exact ⟨rfl,rfl,trivial⟩)),
   by rw[if_pos rfl];exact λ _=>rfl⟩,λ w=> ?_,λ w=> ?_⟩,Cn [] z⟩⟩
 ·show c.1 []=((0:Nat):Int)*0
  rw[<-a3 []];rfl
 ·refine ⟨C0,C1 _ _,λ w=> ?_,λ w=> ?_⟩
  ·rw[Cu]
   show Dv (λ _=>0) w=c.1 w
   rw[A9]
   by_cases hw:w=[]
   ·rw[hw]
    have:c.1 []=((0:Nat):Int)*q:=hq
    rw[this,Fe,Ez]
   ·exact ((a0 c hc.1).1 w hw).symm
  ·rw[Cv,(a0 c hc.1).2 w]
   show Dv (λ _=>0) w+Dp (w.length+1)*0=0
   rw[A9,Dq];rfl
 ·show bd (Cl [] z) w=0
  exact Cw _ _ _ (by simp)
 ·show Dv (λ _=>0) w+Dp (w.length+1)*Cl [] z (w++[1])=0
  rw[A9,Cm (λ e=>by have:=congrArg Ek e;simp at this),Dq];rfl
def C9 (k) (hk:1≤k):
  Do Eo (D4 0 k) (Dw 0 k) 1:=by
 have b6: ∀c:Ed,En 0 k c-> ∀w,c.1 w=0:=by
  intro c ⟨h1,_⟩ w
  apply h1 w
  intro ⟨e1,e2,_⟩
  have hw:w=[]:=El e1
  subst hw
  have:0=k:=e2
  omega
 by_cases i3:k=1
 ·subst i3
  unfold Do
  rw[if_pos rfl]
  intro c hc
  have h2:=(C3 (by decide) hc.1).2
  refine ⟨(Cl [1] (-(c.2 [])),λ _=>0),⟨⟨λ w hw=>Cm (λ e=>hw (by rw[e];exact C6 1 (Ds 1))),
   by rw[if_neg (by decide)];exact λ _ _=>rfl⟩,λ w=> ?_,λ w=> ?_⟩⟩
  ·show bd (Cl [1] (-(c.2 []))) w=c.1 w
   exact (Cx 1 _ w).trans (b6 c hc.1 w).symm
  ·show Dv (λ _=>0) w+Dp (w.length+1)*Cl [1] (-(c.2 [])) (w++[1])=c.2 w
   rw[A9,D7]
   cases w with
   |nil=>rw[show ([]:E)++[1]=[1] from rfl,Cn];show (-1)* -(c.2 [])=c.2 [];omega
   |cons x w=>
    rw[Cm (λ e=>by have:=congrArg Ek e;simp at this),Dq]
    exact (h2 _ (λ hc=>by have:=hc.1;simp at this)).symm
 ·apply C2
  intro c hc
  refine ⟨b6 c hc.1,λ w=>(C3 (by omega) hc.1).2 w (λ ⟨e1,e2,_⟩=> ?_)⟩
  have hw:w=[]:=El e1
  subst hw
  have:0=k-1:=e2
  omega
def Da:Do Eo (D4 1 1) (Dw 1 1) 1:=by
 apply C2
 intro c ⟨hd,_,h2⟩
 have ⟨d1,d2⟩:=C3 (by decide) hd
 have e:=h2 []
 rw[Cv] at e
 have e' :bd c.2 []+Dp 1*c.1 [1]=0:=e
 have i4:c.1 [1]=0:=by
  have:Dp 1= -1:=rfl
  have e0:bd c.2 []=0:=rfl
  rw[this] at e';omega
 refine ⟨λ w=> ?_,λ w=>Bc (by decide) d2 w⟩
 by_cases hw:w=[1]
 ·rw[hw];exact i4
 ·exact C7 d1 w hw
def Db (k:Nat) (s q:Int) (b:Nat->Int):E->Int:=λ w=>
 match w with
 |[u,v]=>if u+v=k∧1≤u∧1≤v then (if u=k-1 then s else-(q*b (u-1))) else 0
 |_=>0
def Dc (k) (s q:Int) (b:Nat->Int) (w) (hw:w.length≠2):Db k s q b w=0:=by
 match w with
 |[]=>rfl
 |[_]=>rfl
 |[_,_]=>exact absurd rfl hw
 |_::_::_::_=>rfl
def Dd (k) (s q:Int) (b:Nat->Int):Ec 2 k (Db k s q b):=by
 intro w hw
 match w with
 |[]=>rfl
 |[_]=>rfl
 |[u,v]=>
  show (if u+v=k∧1≤u∧1≤v then (if u=k-1 then s else-(q*b (u-1))) else 0)=0
  rw[if_neg]
  intro ⟨h1,h2,h3⟩
  apply hw
  refine ⟨rfl, ?_,⟨h2,h3,trivial⟩⟩
  show u+(v+0)=k
  omega
 |_::_::_::_=>rfl
def De (k) (hk:1≤k):Dm k (k-1)=k:=by
 have h:=Bp 1 (k-1)
 rw[show 1+(k-1)=k by omega,Ag] at h
 exact h.symm
def Df (n) (f):Dn (n+1) f=Dn n f+f n:=rfl
def Dg (k:Nat) (hk:3≤k):
  Do Eo (D4 1 k) (Dw 1 k) (Du k):=by
 have c0:k≠0:=by omega
 have a0: ∀c:Ed,En 1 k c->
   (∀w,w≠[k] ->c.1 w=0)∧(∀w,w≠[k-1] ->c.2 w=0):=by
  intro c hc
  have ⟨d1,d2⟩:=C3 c0 hc
  exact ⟨C7 d1,C7 d2⟩
 have c1:Dm k (k-1)=k:=De k (by omega)
 have b2: ∀c,Dw 1 k c->
   ((Du k:Nat):Int)∣c.1 [k]+(k:Int)*c.2 [k-1]:=by
  intro c ⟨g,b9,a3,a5⟩
  have e1:c.1 [k]= -(TT k g.1 []):=by rw[<-a3 [k],Cu];exact Ce g.1 k
  have e2:c.2 [k-1]= -(TT (k-1) g.2 [])+g.1 [k-1,1]:=by
   rw[<-a5 [k-1],Cv]
   show bd g.2 [k-1]+Dp 2*g.1 [k-1,1]=_
   have e:=Ce g.2 (k-1)
   have h3:Dp 2*g.1 [k-1,1]=g.1 [k-1,1]:=Ej _
   omega
  have e3:TT k g.1 []=Dn (k-2) (λ j=>(Dm k (j+1):Int)*g.1 [j+1,k- (j+1)])+
    (k:Int)*g.1 [k-1,1]:=by
   unfold TT
   rw[show k-1=(k-2)+1 by omega,Df,show k-2+1=k-1 by omega,c1,
    show k- (k-1)=1 by omega]
  rw[e1,e2,e3]
  have i5:((Du k:Nat):Int)∣Dn (k-2) (λ j=>(Dm k (j+1):Int)*g.1 [j+1,k- (j+1)]):=
   Bf _ _ _ (λ j hj=>Fu (Int.natCast_dvd_natCast.mpr
    (Aj k (k-1) (j+1) (by omega) (by omega))) (Fj _ _))
  have i6:((Du k:Nat):Int)∣(k:Int):=by
   have:=Aj k (k-1) 1 (Ds 1) (by omega)
   rw[Ag] at this
   exact Int.natCast_dvd_natCast.mpr this
  have ⟨x,hx⟩:=i5
  have ⟨y,hy⟩:=i6
  refine ⟨-x-y*TT (k-1) g.2 [], ?_⟩
  rw[hx,Fl,Es,<-Eb,<-hy]
  generalize ((Du k:Nat):Int)*x=X
  generalize TT (k-1) g.2 []=T
  generalize g.1 [k-1,1]=G
  rw[D5,Es]
  omega
 have a7: ∀c,En 1 k c-> ∀q:Int,
   c.1 [k]+(k:Int)*c.2 [k-1]=(Du k:Int)*q->Dw 1 k c:=by
  intro c hc q hq
  have ⟨a,ha⟩:=Al k (k-1)
  let b:Nat->Int:=λ j=>if j=0 then a 0+a (k-2) else a j
  have hb:Dn (k-2) (λ j=>b j*(Dm k (j+1):Int))=(Du k:Int):=by
   unfold Du
   rw[<-ha,show k-1=(k-2)+1 by omega,Df,show k-2+1=k-1 by omega,c1]
   rw[Ac (k-2) _ (λ j=>a j*(Dm k (j+1):Int)+
     (if j=0 then a (k-2)*(k:Int) else 0)) (λ j hj=>by
    show (if j=0 then a 0+a (k-2) else a j)*_=_
    by_cases h0:j=0
    ·subst h0;rw[if_pos rfl,if_pos rfl,Int.add_mul,Ag]
    ·rw[if_neg h0,if_neg h0,Eg])]
   rw[Ad,Ab (k-2) 0 (λ j=>if j=0 then a (k-2)*(k:Int) else 0) (by omega)
    (λ i _ hi=>by rw[if_neg hi]),if_pos rfl]
  have ⟨a8,b1⟩:=a0 c hc
  refine ⟨(Db k (c.2 [k-1]) q b,λ _=>0),⟨Dd k (c.2 [k-1]) q b,by rw[if_neg c0];exact λ _ _=>rfl⟩,
   λ w=> ?_,λ w=> ?_⟩
  ·show bd (Db k (c.2 [k-1]) q b) w=c.1 w
   match w with
   |[]=>rw[a8 [] (by simp)];rfl
   |[x]=>
    rw[Ce]
    by_cases hx:x=k
    ·rw[hx]
     unfold TT
     rw[show k-1=(k-2)+1 by omega,Df,show k-2+1=k-1 by omega,c1,
      show k- (k-1)=1 by omega]
     rw[Ac (k-2) _ (λ j=> -q*(b j*(Dm k (j+1):Int))) (λ j hj=>by
      show (Dm k (j+1):Int)*(if j+1+(k- (j+1))=k∧1≤j+1∧1≤k- (j+1) then
       (if j+1=k-1 then (c.2 [k-1]) else-(q*b (j+1-1))) else 0)=_
      rw[if_pos ⟨by omega,by omega,by omega⟩,if_neg (by omega),E4]
      rw[Es,Et,E0 (Dm k (j+1):Int),Eb])]
     rw[Ae,hb]
     show-(-q*(Du k:Int)+(k:Int)*(if k-1+1=k∧1≤k-1∧1≤1 then
      (if k-1=k-1 then (c.2 [k-1]) else _) else 0))=c.1 [k]
     rw[if_pos ⟨by omega,by omega,Ds 1⟩,if_pos rfl]
     rw[Et,E0 (Du k:Int) q] at*
     omega
    ·rw[Cg x _ [] (λ j hj=>by
      show (if j+1+(x- (j+1))=k∧1≤j+1∧1≤x- (j+1) then _ else 0)=0
      rw[if_neg (λ h=>hx (by omega))]),a8 [x] (λ e=>hx (by injection e))]
     rfl
   |x::y::t=>
    rw[Ck _ _ (λ w' a1 =>Dc k (c.2 [k-1]) q b w' (by simp at a1;omega)),
     a8 _ (Cs (by simp))]
  ·show bd (λ _=>0) w+Dp (w.length+1)*Db k (c.2 [k-1]) q b (w++[1])=c.2 w
   rw[Bw,D7]
   by_cases hw:w=[k-1]
   ·rw[hw]
    show Dp 2*(if k-1+1=k∧1≤k-1∧1≤1 then (if k-1=k-1 then (c.2 [k-1]) else _) else 0)=c.2 [k-1]
    rw[if_pos ⟨by omega,by omega,Ds 1⟩,if_pos rfl]
    show (1:Int)*c.2 [k-1]=c.2 [k-1]
    rw[Ej]
   ·rw[b1 w hw]
    match w with
    |[]=>rfl
    |[x]=>
     show Dp 2*(if x+1=k∧1≤x∧1≤1 then _ else 0)=0
     rw[if_neg (λ h=>hw (by rw[show x=k-1 by omega]))];rfl
    |x::y::t=>rw[Dc k (c.2 [k-1]) q b _ (by simp),Dq]
 unfold Do
 by_cases hm:Du k=1
 ·rw[if_pos hm]
  intro c hc
  exact a7 c hc.1 (c.1 [k]+(k:Int)*c.2 [k-1]) (by rw[hm];show _=((1:Nat):Int)*_;rw[Fq,Ej])
 ·rw[if_neg hm]
  refine ⟨λ c=>c.1 [k]+(k:Int)*c.2 [k-1],λ c d=> ?_,λ c hc=>⟨λ h=>b2 c h,
   λ ⟨q,hq⟩=>a7 c hc.1 q hq⟩,λ z=>⟨(Cl [k] z,λ _=>0),⟨⟨λ w hw=>Cm (λ e=>hw (by
    rw[e];exact C6 k (by omega))),by rw[if_neg c0];exact λ _ _=>rfl⟩,λ w=> ?_,λ w=> ?_⟩, ?_⟩⟩
  ·show c.1 [k]+d.1 [k]+(k:Int)*(c.2 [k-1]+d.2 [k-1])=
    (c.1 [k]+(k:Int)*c.2 [k-1])+(d.1 [k]+(k:Int)*d.2 [k-1])
   rw[D5];omega
  ·show bd (Cl [k] z) w=0
   exact Cx k z w
  ·show Dv (λ _=>0) w+Dp (w.length+1)*Cl [k] z (w++[1])=0
   rw[A9,Cm (Cy w k (by omega)),Dq];rfl
  ·show Cl [k] z [k]+(k:Int)*0=z
   rw[Cn,Dq,Eg]
def Dh (u) (w:E):
  bd (Cl [1,1,1] u) w=if w=[1,2] then 2*u else if w=[2,1] then-(2*u) else 0:=by
 match w with
 |[]=>rfl
 |[a]=>
  rw[Ce,Cg a _ [] (λ j _=>Cm (Cs (by simp))),if_neg (Cs (by simp)),
   if_neg (Cs (by simp))]
  rfl
 |[a,b]=>
  rw[Cf]
  by_cases a2:a=1∧b=2
  ·obtain ⟨rfl,rfl⟩:=a2
   rw[Ch,Ci,if_pos rfl]
   have e:sh 1 (Cl [1,1,1] u) [1,1]=u:=Cn _ _
   rw[e];omega
  ·by_cases a4:a=2∧b=1
   ·obtain ⟨rfl,rfl⟩:=a4
    rw[Ch,Ci,Cn,if_neg (by decide),if_pos rfl]
    omega
   ·rw[Cg a (Cl [1,1,1] u) [b] (λ j hj=>Cm (λ e=>a4 (by
      injection e with e1 e2;injection e2 with e2 e3;injection e3 with e3 _
      exact ⟨by omega,by omega⟩))),
     Cg b (sh a (Cl [1,1,1] u)) [] (λ j hj=>
      Cm (L:=[1,1,1]) (v:=a::(j+1)::(b- (j+1))::[]) (λ e=>a2 (by
      injection e with e1 e2;injection e2 with e2 e3;injection e3 with e3 _
      exact ⟨by omega,by omega⟩)))]
    rw[if_neg (λ e=>a2 (by injection e with e1 e2;injection e2 with e2 _;exact ⟨by omega,by omega⟩)),
     if_neg (λ e=>a4 (by injection e with e1 e2;injection e2 with e2 _;exact ⟨by omega,by omega⟩))]
    rfl
 |x::y::z::t=>
  rw[Ck _ _ (λ w' a1 =>Cm (Cs (by simp at a1 ⊢;omega))),
   if_neg (Cs (by simp)),if_neg (Cs (by simp))]
def Di (w) (e:w++[1]=[1,1,1]):w=[1,1]:=by
 match w,e with
 |[a,b],e=>injection e with e1 e2;injection e2 with e2 _;rw[e1,e2]
 |[],e=>have:=congrArg Ek e;simp at this
 |[_],e=>have:=congrArg Ek e;simp at this
 |_::_::_::_,e=>have:=congrArg Ek e;simp at this
def Dj:Do Eo (D4 1 2) (Dw 1 2) 0:=by
 unfold Do
 rw[if_neg (by decide)]
 have a0: ∀c:Ed,En 1 2 c->
   (∀w,w≠[2] ->c.1 w=0)∧(∀w,w≠[1] ->c.2 w=0):=by
  intro c hc
  have ⟨d1,d2⟩:=C3 (by decide) hc
  exact ⟨C7 d1,C7 d2⟩
 refine ⟨λ c=>c.1 [2]+2*c.2 [1],λ c d=> ?_,λ c hc=>⟨λ ⟨g,_,a3,a5⟩=>⟨0, ?_⟩,
  λ ⟨q,hq⟩=> ?_⟩,λ z=>⟨(Cl [2] z,λ _=>0),⟨⟨λ w hw=>Cm (λ e=>hw (by
   rw[e];exact C6 2 (by decide))),by rw[if_neg (by decide)];exact λ _ _=>rfl⟩,
   λ w=> ?_,λ w=> ?_⟩, ?_⟩⟩
 ·show c.1 [2]+d.1 [2]+2*(c.2 [1]+d.2 [1])=(c.1 [2]+2*c.2 [1])+(d.1 [2]+2*d.2 [1])
  rw[D5];omega
 ·have e1:=a3 [2]
  have e2:=a5 [1]
  have f1:(D6 g).1 [2]=bd g.1 [2]:=rfl
  have f2:(D6 g).2 [1]=bd g.2 [1]+Dp 2*g.1 [1,1]:=rfl
  have f3:=Ce g.1 2
  have f4:=Ci g.1 []
  have f5:=Ce g.2 1
  have f6:=Ch g.2 []
  have f7:Dp 2*g.1 [1,1]=g.1 [1,1]:=Ej _
  show c.1 [2]+2*c.2 [1]=((0:Nat):Int)*0
  show _=0
  omega
 ·have i2 :c.1 [2]+2*c.2 [1]=0:=by
   have:c.1 [2]+2*c.2 [1]=((0:Nat):Int)*q:=hq
   rw[this,Fe,Ez]
  have ⟨a8,b1⟩:=a0 c hc.1
  refine ⟨(Cl [1,1] (c.2 [1]),λ _=>0),⟨λ w hw=>Cm (λ e=>hw (by
   rw[e];exact ⟨rfl,rfl,⟨Ds 1,Ds 1,trivial⟩⟩)),by rw[if_neg (by decide)];exact λ _ _=>rfl⟩,
   λ w=> ?_,λ w=> ?_⟩
  ·show bd (Cl [1,1] (c.2 [1])) w=c.1 w
   match w with
   |[]=>rw[a8 [] (by simp)];rfl
   |[x]=>
    rw[Ce]
    by_cases hx:x=2
    ·rw[hx,Ci,Cn];omega
    ·rw[Cg x _ [] (λ j hj=>Cm (λ e=>hx (by
      injection e with e1 e2;injection e2 with e2 _;omega))),a8 [x] (λ e=>hx (by injection e))]
     rfl
   |x::y::t=> rw[Ck _ _ (λ w' a1 =>Cm (Cs (by simp at a1 ⊢;omega))),a8 _ (Cs (by simp))]
  ·show bd (λ _=>0) w+Dp (w.length+1)*Cl [1,1] (c.2 [1]) (w++[1])=c.2 w
   rw[Bw,D7]
   by_cases hw:w=[1]
   ·rw[hw]
    show Dp 2*Cl [1,1] (c.2 [1]) [1,1]=c.2 [1]
    rw[Cn];exact Ej _
   ·rw[b1 w hw,Cm (λ e=>hw (Cz w 1 e)),Dq]
 ·show bd (Cl [2] z) w=0
  exact Cx 2 z w
 ·show Dv (λ _=>0) w+Dp (w.length+1)*Cl [2] z (w++[1])=0
  rw[A9,Cm (Cy w 2 (by decide)),Dq];rfl
 ·show Cl [2] z [2]+2*0=z
  rw[Cn];omega
def Dk:Do Eo (D4 2 2) (Dw 2 2) 1:=by
 apply C2
 intro c ⟨hd,h1,_⟩
 have ⟨d1,d2⟩:=C3 (by decide) hd
 have e1:=h1 [2]
 have f1:(D6 c).1 [2]=bd c.1 [2]:=rfl
 have f3:=Ce c.1 2
 have f4:=Ci c.1 []
 have h0:c.1 [1,1]=0:=by omega
 refine ⟨λ w=> ?_,λ w=>Bc (by decide) d2 w⟩
 by_cases hw:Ff 2 2 w
 ·rw[Co w hw];exact h0
 ·exact d1 w hw
def Dl:Do Eo (D4 2 3) (Dw 2 3) 1:=by
 unfold Do
 rw[if_pos rfl]
 intro c ⟨hd,h1,h2⟩
 have ⟨d1,d2⟩:=C3 (by decide) hd
 have e1:=h1 [3]
 have f1:(D6 c).1 [3]=bd c.1 [3]:=rfl
 have f3:=Ce c.1 3
 have f4:=Cj c.1 []
 have e2:=h2 [2]
 have f2:(D6 c).2 [2]=bd c.2 [2]+Dp 2*c.1 [2,1]:=rfl
 have f5:=Ce c.2 2
 have f6:=Ci c.2 []
 have f7:Dp 2*c.1 [2,1]=c.1 [2,1]:=Ej _
 have c21:c.1 [2,1]=2*c.2 [1,1]:=by omega
 have c12:c.1 [1,2]= -(2* -c.2 [1,1])*1-4*c.2 [1,1]+0:=by omega
 refine ⟨(Cl [1,1,1] (-c.2 [1,1]),λ _=>0),⟨λ w hw=>Cm (λ e=>hw (by
   rw[e];exact ⟨rfl,rfl,⟨Ds 1,Ds 1,Ds 1,trivial⟩⟩)),
   by rw[if_neg (by decide)];exact λ _ _=>rfl⟩,λ w=> ?_,λ w=> ?_⟩
 ·show bd (Cl [1,1,1] (-c.2 [1,1])) w=c.1 w
  rw[Dh]
  by_cases a2:w=[1,2]
  ·rw[if_pos a2,a2];omega
  ·by_cases a4:w=[2,1]
   ·rw[if_neg a2,if_pos a4,a4];omega
   ·rw[if_neg a2,if_neg a4]
    refine (d1 w (λ hc=> ?_)).symm
    rcases Cp w hc with e|e
    ·exact a2 e
    ·exact a4 e
 ·show bd (λ _=>0) w+Dp (w.length+1)*Cl [1,1,1] (-c.2 [1,1]) (w++[1])=c.2 w
  rw[Bw,D7]
  by_cases hw:w=[1,1]
  ·rw[hw]
   show Dp 3*Cl [1,1,1] (-c.2 [1,1]) [1,1,1]=c.2 [1,1]
   rw[Cn]
   show (-1)* -c.2 [1,1]=c.2 [1,1]
   omega
  ·rw[Cm (λ e=>hw (Di w e)),Dq]
   refine (d2 w (λ hc=>hw (Co w hc))).symm
end OMA.S_mo_326340.Proof
open OMA.S_mo_326340 OMA.S_mo_326340.Proof in
theorem OMA.solution:type_of% @OMA.S_mo_326340.main:=
 ⟨⟨Ah,λ f w=>dd w f,λ c m w=>⟨Cc c.1 m w,Cc c.2 m w⟩,Bu.1,Bu.2⟩,
 Bl,
 ⟨B8,C8,C9,Da,Dj,Dg⟩,
 ⟨Cr,Ct,Dk,Dl⟩,
 Ai⟩
