import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
section
namespace OMA.aj
def H1:Prop:=
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(47,1,false)] 49 2 (10^21)
def H2:Prop:=
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(53,1,false)] 55 2 (10^21)
def H3:Prop:=
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(59,1,false)] 61 2 (10^21)
theorem main:H1->H2->H3->OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2:=by
 intro h1 h2 h3
 exact ⟨h1,h2,h3⟩
end OMA.aj
end
section
open Finset
private def wt (s:Finset ℕ):= ∑x∈s,x
private def ai (s:Finset ℕ) (i:ℕ):= ∃t⊆s,wt t=i
private def an (s:Finset ℕ) (a:ℕ):= ∀i,a≤ i->i+a≤wt s->ai s i
private lemma QY {s:Finset ℕ} {d i:ℕ} (hd:d∉s) (h:ai s i):ai (insert d s) (d+i):=by
 obtain ⟨t,ht,rfl⟩:=h
 exact ⟨insert d t,insert_subset_insert d ht,sum_insert (fun h=>hd (ht h))⟩
private lemma R1 {s:Finset ℕ} {d i:ℕ} (h:ai s i):ai (insert d s) i:=by
 obtain ⟨t,ht,rfl⟩:=h
 exact ⟨t,ht.trans (subset_insert _ _),rfl⟩
private lemma Qm {s:Finset ℕ} {d a:ℕ} (hd:d∉s) (h:an s a)
  (hb:d+2*a≤wt s+1):an (insert d s) a:=by
 intro i hi hu
 rw [show wt (insert d s)=d+wt s from sum_insert hd] at hu
 by_cases lo:i+a≤wt s
 ·exact R1 (h _ hi lo)
 ·rw [show i=d+(i-d) by omega]
  exact QY hd (h _ (by omega) (by omega))
private def sig (n:ℕ):= ∑d∈n.divisors,d
private lemma a7 {a b:ℕ} (h:a.Coprime b):sig (a*b)=sig a*sig b:=h.sum_divisors_mul
private lemma Sv {p:ℕ} (h:p.Prime):sig p=1+p:=by
 simpa [sig,Finset.sum_range_succ] using
  (Nat.sum_divisors_prime_pow (k:=1) (f:=fun i=>i) h)
private def geomSum (x:ℕ):ℕ->ℕ
 | 0=>1
 | e+1=>geomSum x e+x^(e+1)
private lemma aG (x e:ℕ):x*geomSum x e+1=geomSum x e+x*x^e:=by
 induction e with
 | zero=>simp [geomSum,add_comm]
 | succ e ih=>
  rw [geomSum,pow_succ]
  nlinarith only [ih]
private lemma aD (x e:ℕ):x^e≤geomSum x e:=by
 cases e with
 | zero=>simp [geomSum]
 | succ e=>rw [geomSum];omega
private lemma a8 {x:ℕ} (X:x.Prime) (e:ℕ):sig (x^e)=geomSum x e:=by
 unfold sig
 rw [Nat.sum_divisors_prime_pow (f:=fun i=>i) X]
 induction e with
 | zero=>simp [geomSum]
 | succ e ih=>rw [Finset.sum_range_succ,ih,geomSum]
private lemma af {x u:ℕ} (h:u+1≤x) (e:ℕ):u*geomSum x e≤(u+1)*x^e:=by
 have aux:=Nat.mul_le_mul_left (x-(u+1)) (aD x e)
 have t:=Nat.sub_add_cancel h
 nlinarith only [aG x e,aux,congrArg (fun i=>i*geomSum x e) t,congrArg (fun i=>i*x^e) t]
private lemma au {x a:ℕ} (b:0<a) (h:1<x):x^a<geomSum x a/\geomSum x a-x^a∣x^a-1:=by
 have low:1≤x^a:=Nat.one_le_pow _ _ (by omega)
 have eq:(geomSum x a-x^a)*(x-1)=x^a-1:=by
  have lt:=aD x a
  have ht:1≤x:=by omega
  have e:=Nat.sub_add_cancel ht
  have l:=Nat.sub_add_cancel lt
  have f:=Nat.sub_add_cancel low
  nlinarith only [aG x a,f,congrArg (fun i=>i*x) l,l,congrArg (fun i=>(geomSum x a-x^a)*i) e]
 have pos:0<geomSum x a-x^a:=Nat.pos_of_mul_pos_right
  (show 0<(geomSum x a-x^a)*(x-1) by rw [eq];have:=Nat.le_self_pow b.ne' x;omega)
 exact ⟨by omega,x-1,eq.symm⟩
private def period (M:ℕ):=if 5∣M then M/5 else M
private lemma ao {A M x m v:ℕ}
  (eq:A*m+5=M*v) (inv:A*x%M=5):period M∣m+x:=by
 have a1:A*x=5+M*(A*x/M):=by rw [<-inv,Nat.mod_add_div]
 have d:M∣5*(m+x):=by
  have witness:x*(A*m+5)=M*((A*x/M)*m)+5*(m+x):=by
   calc
    _=(A*x)*m+5*x:=by ring
    _= _:=by nth_rw 1 [a1];ring
  rw [eq] at witness
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
   (witness▸dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 unfold period
 split
 next h=>
  have e:=Nat.mul_div_cancel' h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide:0<5) (by rw [e];exact d)
 next h=>
  exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d
private def progress (A M:ℕ):ℕ->ℕ->Bool
 | n,0=>decide (10^21≤3*A*n)
 | n,k+1=>
  let v:=(A*n+5)/M
  decide (¬(n<v/\v-n∣n-1))&&progress A M (n+period M) k
private lemma lx {A M m v:ℕ} (pos:0<M) (top:3*A*m<10^21)
  (eq:A*m+5=M*v) (ad:m<v/\v-m∣m-1)
  (n k:ℕ) (h:progress A M n k=true)
  (j:ℕ) (hj:m=n+period M*j):False:=by
 induction k generalizing n j with
 | zero=>
  have a1:10^21≤3*A*n:=of_decide_eq_true h
  exact top.not_ge (a1.trans (Nat.mul_le_mul_left _ (by omega)))
 | succ k ih=>
  obtain ⟨cmp,a2⟩:=Bool.and_eq_true_iff.mp h
  cases j with
  | zero=>
   simp only [mul_zero,add_zero] at hj
   subst n
   have c:=of_decide_eq_true cmp
   rw [eq,Nat.mul_div_cancel_left _ pos] at c
   exact c ad
  | succ j=>
   apply ih (n+period M) a2 j
   rw [mul_add,mul_one] at hj
   omega
private def av (N D a p x k:ℕ):Bool:=
 let A:=N*p^a
 let M:=D*geomSum p a
 decide (1<x/\x<p/\x∣p) ||
 decide (A≤M) ||
 decide (¬x∣5/\x∣A/\x∣M) ||
 (decide (0<x/\x<period M/\A*x%M=5/\0<M)&&progress A M (period M-x) k)
private def aE (N D a p:ℕ):Prop:=p.Prime/\D*geomSum p a<N*p^a/\ ∃m v:ℕ,3*(N*p^a)*m<10^21/\N*p^a*m+5=D*geomSum p a*v/\(m<v/\v-m∣m-1)
private lemma wR {N D a p x k:ℕ}
  (h:av N D a p x k=true): ¬aE N D a p:=by
 rintro ⟨P,a2,m,v,top,eq,ad⟩
 let A:=N*p^a
 let M:=D*geomSum p a
 change A*m+5=M*v at eq
 unfold av at h
 rcases Bool.or_eq_true_iff.mp h with small|aa
 ·rcases Bool.or_eq_true_iff.mp small with comp|gcd
  ·rcases Bool.or_eq_true_iff.mp comp with d|l
   ·obtain ⟨lo,hi,d⟩:=of_decide_eq_true d
    rcases (Nat.dvd_prime P).mp d with e|e<;>omega
   ·exact a2.not_ge (of_decide_eq_true l)
  ·obtain ⟨lo,da,dm⟩:=of_decide_eq_true gcd
   have d:x∣A*m+5:=eq▸dvd_mul_of_dvd_left dm _
   exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
 obtain ⟨a1,run⟩:=Bool.and_eq_true_iff.mp aa
 obtain ⟨lo,hi,inv,mp⟩:=of_decide_eq_true a1
 change A*x%M=5 at inv
 change x<period M at hi
 obtain ⟨j,hj⟩:=ao eq inv
 cases j with
 | zero=>rw [mul_zero] at hj;omega
 | succ j=>
  apply lx (A:=A) (M:=M) mp top eq ad (period M-x) k run j
  rw [mul_add,mul_one] at hj
  omega
private def aI (N D a:ℕ):ℕ->List (ℕ×ℕ)->Bool
 | _,[]=>true
 | p,(x,rs)::xs=>av N D a p x rs&&aI N D a (p+2) xs
private def safe (N D a p n:ℕ):= ∀i:ℕ,i<n-> ¬aE N D a (p+2*i)
private lemma Z (N D a p:ℕ) (xs:List (ℕ×ℕ))
  (h:aI N D a p xs=true):safe N D a p xs.length:=by
 induction xs generalizing p with
 | nil=>intro i hi;simp at hi
 | cons z xs ih=>
  obtain ⟨x,rs⟩:=z
  obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp h
  intro i hi
  cases i with
  | zero=>simpa using (wR (N:=N) (D:=D) (a:=a) (p:=p) (x:=x) (k:=rs) ha)
  | succ i=>
   rw [show p+2*(i+1)=p+2+2*i by omega]
   exact ih (p+2) hb i (Nat.lt_of_succ_lt_succ hi)
private lemma join {N D a p b c:ℕ} (hb:safe N D a p b) (hc:safe N D a (p+2*b) c):safe N D a p (b+c):=by
 intro i hi
 by_cases h:i<b
 ·exact hb i h
 ·rw [show p+2*i=p+2*b+2*(i-b) by omega]
  exact hc (i-b) (by omega)
private def limit (N D:ℕ):=max 49 (D/(N-D)+1)
private def am (N D:ℕ):Prop:=10^21≤3*N*49*(3000000*49)\/N≤D\/
 let u:=limit N D
 D*(u+1)*(3000000*49+1)≤N*u*(3000000*49)/\(N*u^2≤D*(1+u+u^2)\/D*(1+u+u^2)*(3000000*49+1)≤N*u^2*(3000000*49))
private instance (N D:ℕ):Decidable (am N D):=by unfold am;infer_instance
set_option maxRecDepth 4500 in
private lemma S7 {N D p q a b:ℕ} (ok:am N D) (lo:49≤p) (pl:p<q)
  (aa:0<a) (bb:0<b) (dt:D<N) (a1:D*geomSum p a<N*p^a)
  (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
  (B:ℕ) (low:B≤3*N) (sz:10^21≤B*49^3*(3000000*49)):
  q≤3000000*p:=by
 by_contra! h
 have tq:3000000*49≤q:=by omega
 have pp:49≤p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*49≤q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|bz|a2
 ·rw [mul_assoc] at size
  exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 ·exact dt.not_ge bz
 have sm:a+b≤3:=by
  by_contra! bad
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
  have le:49^3≤p^a*q^k:=by
   refine (Nat.pow_le_pow_right (by decide:0<49) (show 3≤a+k by omega)).trans ?_
   rw [pow_add]
   exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ,<-mul_assoc (p^a)]
   at top
  rw [<-mul_assoc] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
  by_contra! hb
  have le:49^3≤p^a*q^(b-1):=by
   have l:49^2≤q^(b-1):=
    le_trans (by rw [sq];omega) (Nat.le_self_pow (by omega) q)
   rw [show 49^3=49*49^2 by decide];exact Nat.mul_le_mul pp l
  conv_rhs at sz=>rw [mul_assoc]
  have eq:q^b=q^(b-1)*q:=by rw [<-pow_succ,Nat.sub_add_cancel bb]
  rw [eq,<-mul_assoc (p^a)] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=limit N D
 have ul:49≤u:=le_max_left _ _
 have pu:u≤p:=by
  apply max_le lo
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
  have e:=Nat.sub_add_cancel dt.le
  rcases show a=1\/a=2 by omega with rfl|rfl
  ·norm_num [geomSum] at a1
   nlinarith only [a1,congrArg (fun x=>p*x) e]
  ·norm_num [geomSum] at a1
   by_contra! nh
   nlinarith only [a1,Nat.mul_le_mul_left p nh,congrArg (fun x=>p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*49+1)≤N*p^a*(3000000*49):=by
  have t:D*(u+1)*(3000000*49+1)≤N*u*(3000000*49):=a2.1
  rcases pu.eq_or_lt with eu|lu
  ·rw [<-eu] at a1⊢
   rcases show a=1\/a=2 by omega with rfl|rfl
   ·simpa [geomSum,add_comm] using t
   ·norm_num [geomSum] at a1⊢
    exact a2.2.resolve_left a1.not_ge
  have ah:=af lu a
  have z:=Nat.mul_le_mul_left (D*(3000000*49+1)) ah
  have w:=Nat.mul_le_mul_right (p^a) t
  apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
  nlinarith only [z,w]
 have z:=Nat.mul_le_mul a1.le (show q-3000000*49≤q-3000000*49 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x=>D*geomSum p a*x) e,congrArg (fun x=>N*p^a*x) e]
private def a4 (N D a:ℕ):= ∀p m v:ℕ,49≤p->p.Prime->p≤ m->D*geomSum p a<N*p^a->(∀u:ℕ,u+1≤p->u^2*(geomSum p a*v)≤(u+1)^2*(p^a*m))->3*(N*p^a)*m<10^21->N*p^a*m+5=D*geomSum p a*v->m<v/\v-m∣m-1->False
private lemma block {N D a n:ℕ} (s:safe N D a 49 n)
  (a2:10^21≤3*(N*(49+2*n)^a)*(49+2*n)\/D*(49+2*n)^2≤N*(48+2*n)^2):a4 N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p<49+2*n:=by
  by_contra! h
  rcases a2 with size|ratio
  ·exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
    (Nat.pow_le_pow_left h _))) (h.trans pm)))
  ·have b:=rt (48+2*n) (by omega)
   rw [show 48+2*n+1=49+2*n by omega] at b
   have z:=Nat.mul_le_mul_left D b
   have w:=Nat.mul_le_mul_right (p^a*m) ratio
   have e:=congrArg (fun x=>(48+2*n)^2*x) eq
   have pos:0<(48+2*n)^2:=by positivity
   nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have a1:=s (k-24) (by omega)
 rw [show 49+2*(k-24)=p by omega] at a1
 exact a1 ⟨P,df,m,v,top,eq,ad⟩
private def aH (N D:ℕ):=D<N->am N D/\ ∀a:ℕ,0<a->a≤6->a4 N D a
private lemma quick {N D:ℕ} (x:ℕ) (h:am N D/\(N≤D\/D*49^2≤N*48^2\/(¬x∣5/\x∣N/\x∣D)\/(0<x/\x<period D/\N*x%D=5/\10^21≤3*N*(period D-x)))):aH N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with a2|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,a1⟩
 ·exact False.elim (dt.not_ge a2)
 ·exact block (n:=0) (by intro i hi;omega) (Or.inr low)
 ·intro p m v _ _ _ _ _ _ eq _
  have dn:x∣N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz:x∣N*p^a*m+5:=eq▸dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)
 ·intro p m v _ _ _ _ _ top eq _
  rw [mul_assoc N,mul_assoc D] at eq
  obtain ⟨k,hk⟩:=ao eq inv
  have le:1≤k:=by
   by_contra! h
   rw [show k=0 by omega,mul_zero] at hk
   omega
  have l:=Nat.mul_le_mul_left (period D) le
  rw [mul_one,<-hk] at l
  rw [mul_assoc 3,mul_assoc N,<-mul_assoc 3] at top
  exact top.not_ge (a1.trans (Nat.mul_le_mul_left _ (by omega)))
private def O (N D:ℕ):List ℕ->Prop
 | []=>3*N*49^2<10^21->aH N D
 | x::xs=> ∀e:ℕ,1≤e->0<x->O (N*x^e) (D*geomSum x e) xs
private def above (N D x k:ℕ) (xs:List ℕ):= ∀e:ℕ,k≤e->0<x->O (N*x^e) (D*geomSum x e) xs
private lemma Si {N D:ℕ} (xs:List ℕ) (size:10^21≤3*N*49^2):O N D xs:=by
 induction xs generalizing N D with
 | nil=>exact fun h=>False.elim (size.not_gt h)
 | cons x xs ih=>
  intro e h hx
  apply ih
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma F {N D x k:ℕ} {xs:List ℕ} (size:10^21≤3*(N*x^k)*49^2):above N D x k xs:=by
 intro e h hx
 apply Si
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
  (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma o {N D x k:ℕ} {xs:List ℕ}
  (a1:O (N*x^k) (D*geomSum x k) xs) (a2:above N D x (k+1) xs):
  above N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 ·exact a1
 ·exact a2 _ lt hx
private lemma branch {N D x:ℕ} {xs:List ℕ}
  (h:above N D x 1 xs):O N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i0:safe 57406505 56770560 1 49 48:=Z 57406505 56770560 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(859827613,54),(3,0),(469862969,50),(65,0),(3,0),(85701815,44),(1217248849,43),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1044904195,32),(3,0),(503710463,29),(7,0),(3,0),(115,0),(377025559,26),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ba:safe 57406505 56770560 1 145 18:=Z 57406505 56770560 1 145 [(5,0),(3,0),(366962249,23),(95,0),(3,0),(5,0),(553939297,20),(3,0),(7,0),(1570325599,19),(3,0),(568905275,18),(13,0),(3,0),(1790382353,17),(5,0),(3,0),(126585359,15)] (by decide)
private lemma uW:a4 57406505 56770560 1:=block (n:=66) (join i0 ba) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i3:safe 57406505 56770560 2 49 48:=Z 57406505 56770560 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(74719389373,0),(3,0),(4874666821,0),(38763407821,0),(3,0),(65,0),(123700571893,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(179096814973,0),(3,0),(154336735957,0),(7,0),(3,0),(195909534061,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bc:safe 57406505 56770560 2 145 18:=Z 57406505 56770560 2 145 [(5,0),(3,0),(115606068709,0),(203628665005,0),(3,0),(5,0),(175577730709,0),(3,0),(7,0),(95,0),(3,0),(163106653261,0),(13,0),(3,0),(186393873013,0),(5,0),(3,0),(337756931893,0)] (by decide)
private lemma uX:a4 57406505 56770560 2:=block (n:=66) (join i3 bc) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i6:safe 57406505 56770560 3 49 48:=Z 57406505 56770560 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(5014425203677,0),(3,0),(11273959201121,0),(65,0),(3,0),(12241129018607,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18165526641667,0),(3,0),(9520582651847,0),(7,0),(3,0),(115,0),(25676925159439,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bd:safe 57406505 56770560 3 145 18:=Z 57406505 56770560 3 145 [(5,0),(3,0),(5211876344849,0),(1235,0),(3,0),(5,0),(5083133524057,0),(3,0),(7,0),(39115211648743,0),(3,0),(21148089425387,0),(13,0),(3,0),(57851623031273,0),(5,0),(3,0),(3931282406519,0)] (by decide)
private lemma uY:a4 57406505 56770560 3:=block (n:=66) (join i6 bd) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i9:safe 57406505 56770560 4 49 48:=Z 57406505 56770560 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(558419418338557,0),(3,0),(185771805450061,0),(728016372709405,0),(3,0),(883822415498893,0),(1389271447241389,0),(3,0),(58243800313789,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(186307014623869,0),(3,0),(2152372701161581,0),(7,0),(3,0),(113495614582621,0),(151529223611149,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma be:safe 57406505 56770560 4 145 18:=Z 57406505 56770560 4 145 [(5,0),(3,0),(4313688221887117,0),(481086228850141,0),(3,0),(5,0),(2298156886873069,0),(3,0),(7,0),(4085567556978925,0),(3,0),(7275401313615133,0),(13,0),(3,0),(6792794476601773,0),(5,0),(3,0),(5792071021702957,0)] (by decide)
private lemma uZ:a4 57406505 56770560 4:=block (n:=66) (join i9 be) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ic:safe 57406505 56770560 5 49 43:=Z 57406505 56770560 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(79835174543247901,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(139958604344386369,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(101588717517586511,0),(7,0)] (by decide)
private lemma v0:a4 57406505 56770560 5:=block (n:=43) ic (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ig:safe 57406505 56770560 6 49 9:=Z 57406505 56770560 6 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma v1:a4 57406505 56770560 6:=block (n:=9) ig (by decide)
private lemma uD:O 57406505 56770560 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact uW
 ·exact uX
 ·exact uY
 ·exact uZ
 ·exact v0
 ·exact v1
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ik:safe 2698105735 2669399040 1 49 48:=Z 2698105735 2669399040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(51650967539,1),(3,0),(20141562391,0),(65,0),(3,0),(43979741689,0),(21131864447,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28797578093,0),(3,0),(42328942129,0),(7,0),(3,0),(115,0),(13191071897,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bf:safe 2698105735 2669399040 1 145 22:=Z 2698105735 2669399040 1 145 [(5,0),(3,0),(29325423367,0),(95,0),(3,0),(5,0),(73588374383,0),(3,0),(7,0),(52609774289,0),(3,0),(49469891509,0),(13,0),(3,0),(49031781055,0),(5,0),(3,0),(79975803937,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma v2:a4 2698105735 2669399040 1:=block (n:=70) (join ik bf) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma io:safe 2698105735 2669399040 2 49 48:=Z 2698105735 2669399040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(1367391382739,0),(3,0),(3142319958731,0),(4577294064323,0),(3,0),(65,0),(2548269948443,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8522974709267,0),(3,0),(4946328302651,0),(7,0),(3,0),(9293593708835,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bh:safe 2698105735 2669399040 2 145 22:=Z 2698105735 2669399040 2 145 [(5,0),(3,0),(8602150692395,0),(11915846313443,0),(3,0),(5,0),(7161507396731,0),(3,0),(7,0),(95,0),(3,0),(5824010623043,0),(13,0),(3,0),(8729076325019,0),(5,0),(3,0),(13338971496923,0),(17045863300715,0),(3,0),(5,0),(11,0)] (by decide)
private lemma v3:a4 2698105735 2669399040 2:=block (n:=70) (join io bh) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ir:safe 2698105735 2669399040 3 49 48:=Z 2698105735 2669399040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(150885178674611,0),(3,0),(233326914906991,0),(65,0),(3,0),(458841932777281,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(914069383370861,0),(3,0),(333087497579497,0),(7,0),(3,0),(115,0),(622650145570337,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bj:safe 2698105735 2669399040 3 145 22:=Z 2698105735 2669399040 3 145 [(5,0),(3,0),(1410155453202367,0),(1235,0),(3,0),(5,0),(448726424368631,0),(3,0),(7,0),(813907300218569,0),(3,0),(1673582691136261,0),(13,0),(3,0),(513797213143399,0),(5,0),(3,0),(2239131180183097,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma v4:a4 2698105735 2669399040 3:=block (n:=70) (join ir bj) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iu:safe 2698105735 2669399040 4 49 48:=Z 2698105735 2669399040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(20331022141701779,0),(3,0),(23340508613023043,0),(46951382168930675,0),(3,0),(52598460743943683,0),(34999377440327651,0),(3,0),(11383480752723923,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(50285659160856851,0),(3,0),(32145721550212643,0),(7,0),(3,0),(29383667494966835,0),(101612826415766915,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bl:safe 2698105735 2669399040 4 145 11:=Z 2698105735 2669399040 4 145 [(5,0),(3,0),(56789678092542467,0),(104765068434134963,0),(3,0),(5,0),(207039706064744099,0),(3,0),(7,0),(240098044877184419,0),(3,0)] (by decide)
private lemma v5:a4 2698105735 2669399040 4:=block (n:=59) (join iu bl) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ix:safe 2698105735 2669399040 5 49 11:=Z 2698105735 2669399040 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma v6:a4 2698105735 2669399040 5:=block (n:=11) ix (by decide)
private lemma v7:a4 2698105735 2669399040 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uE:O 2698105735 2669399040 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact v2
 ·exact v3
 ·exact v4
 ·exact v5
 ·exact v6
 ·exact v7
private lemma Fd:O 1221415 1182720 [47]:=branch (o uD (o uE (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 275626499891 (by decide)) (o (fun _=>quick 21369809541181 (by decide)) (o (fun _=>quick 215 (by decide)) (F (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iA:safe 2468479715 2442424320 1 49 48:=Z 2468479715 2442424320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(43390123351,0),(3,0),(10340960555,0),(65,0),(3,0),(23128230821,0),(7959683443,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(43640989321,0),(3,0),(634342013,0),(7,0),(3,0),(115,0),(6417480133,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bn:safe 2468479715 2442424320 1 145 22:=Z 2468479715 2442424320 1 145 [(5,0),(3,0),(50835588443,0),(95,0),(3,0),(5,0),(55171146403,0),(3,0),(7,0),(32947601053,0),(3,0),(72173244977,0),(13,0),(3,0),(60352207283,0),(5,0),(3,0),(17754965933,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma v8:a4 2468479715 2442424320 1:=block (n:=70) (join iA bn) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iD:safe 2468479715 2442424320 2 49 48:=Z 2468479715 2442424320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2076341807287,0),(3,0),(1723796193871,0),(108394285543,0),(3,0),(65,0),(1176102575455,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1701028685047,0),(3,0),(7555463624959,0),(7,0),(3,0),(3320628756679,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bp:safe 2468479715 2442424320 2 145 22:=Z 2468479715 2442424320 2 145 [(5,0),(3,0),(9931061428783,0),(10334267504263,0),(3,0),(5,0),(10731782044735,0),(3,0),(7,0),(95,0),(3,0),(129231300967,0),(13,0),(3,0),(2810215444447,0),(5,0),(3,0),(2719756408351,0),(7550205757807,0),(3,0),(5,0),(11,0)] (by decide)
private lemma v9:a4 2468479715 2442424320 2:=block (n:=70) (join iD bp) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iG:safe 2468479715 2442424320 3 49 48:=Z 2468479715 2442424320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(168563836768279,0),(3,0),(485307172567715,0),(65,0),(3,0),(480763473795149,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(785239000608649,0),(3,0),(1013675409695957,0),(7,0),(3,0),(115,0),(907303025803693,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma br:safe 2468479715 2442424320 3 145 22:=Z 2468479715 2442424320 3 145 [(5,0),(3,0),(661262112305843,0),(1235,0),(3,0),(5,0),(51070366114699,0),(3,0),(7,0),(1581635541037621,0),(3,0),(1982048201750849,0),(13,0),(3,0),(1128068930414651,0),(5,0),(3,0),(647124380844773,0),(65,0),(3,0),(5,0),(11,0)] (by decide)
private lemma va:a4 2468479715 2442424320 3:=block (n:=70) (join iG br) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iJ:safe 2468479715 2442424320 4 49 48:=Z 2468479715 2442424320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(15339409373279095,0),(3,0),(9800084655266407,0),(40305107216682199,0),(3,0),(30353863532750887,0),(19149848202302599,0),(3,0),(39288064298120119,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(44010186848693239,0),(3,0),(123284591130371527,0),(7,0),(3,0),(51781487168955031,0),(36720583351063975,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bt:safe 2468479715 2442424320 4 145 12:=Z 2468479715 2442424320 4 145 [(5,0),(3,0),(75755375233616935,0),(51364663159084567,0),(3,0),(5,0),(97738938128672839,0),(3,0),(7,0),(319912033116321607,0),(3,0),(265550326893837271,0)] (by decide)
private lemma vb:a4 2468479715 2442424320 4:=block (n:=60) (join iJ bt) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iM:safe 2468479715 2442424320 5 49 12:=Z 2468479715 2442424320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma vc:a4 2468479715 2442424320 5:=block (n:=12) iM (by decide)
private lemma vd:a4 2468479715 2442424320 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uF:O 2468479715 2442424320 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact v8
 ·exact v9
 ·exact va
 ·exact vb
 ·exact vc
 ·exact vd
private lemma Fe:O 52520845 50883840 [47]:=branch (o uF (o (fun _=>quick 15020809913 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 43840025903129 (by decide)) (o (fun _=>quick 408337663204663 (by decide)) (F (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iP:safe 106144627745 105025536000 1 49 48:=Z 106144627745 105025536000 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(818095920517,0),(3,0),(831865723649,0),(65,0),(3,0),(1659188554607,0),(538020812761,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1735965468187,0),(3,0),(539383129079,0),(7,0),(3,0),(115,0),(1313484899791,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bv:safe 106144627745 105025536000 1 145 23:=Z 106144627745 105025536000 1 145 [(5,0),(3,0),(2138842253201,0),(95,0),(3,0),(5,0),(1254674551657,0),(3,0),(7,0),(1386582593623,0),(3,0),(2582987369747,0),(13,0),(3,0),(2334590812313,0),(5,0),(3,0),(3737724490631,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma ve:a4 106144627745 105025536000 1:=block (n:=71) (join iP bv) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iQ:safe 106144627745 105025536000 2 49 48:=Z 106144627745 105025536000 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(3320311396261,0),(3,0),(175981745418349,0),(122501893899061,0),(3,0),(65,0),(207985945020829,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(273169044884581,0),(3,0),(241644946525309,0),(7,0),(3,0),(184401896536021,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bw:safe 106144627745 105025536000 2 145 23:=Z 106144627745 105025536000 2 145 [(5,0),(3,0),(392428243009549,0),(216422197020949,0),(3,0),(5,0),(349252684285501,0),(3,0),(7,0),(95,0),(3,0),(41534136725941,0),(13,0),(3,0),(259001245597981,0),(5,0),(3,0),(83072962765789,0),(556739751400909,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma vf:a4 106144627745 105025536000 2:=block (n:=71) (join iQ bw) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iR:safe 106144627745 105025536000 3 49 48:=Z 106144627745 105025536000 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2303242935209413,0),(3,0),(19501112209996649,0),(65,0),(3,0),(15640700292240743,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31238625879736603,0),(3,0),(10668803748867839,0),(7,0),(3,0),(115,0),(47980604619080071,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bx:safe 106144627745 105025536000 3 145 23:=Z 106144627745 105025536000 3 145 [(5,0),(3,0),(49241966263471001,0),(1235,0),(3,0),(5,0),(66319669536463393,0),(3,0),(7,0),(12565359998420767,0),(3,0),(70993303481453123,0),(13,0),(3,0),(14264729467445297,0),(5,0),(3,0),(37167976611442991,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma vg:a4 106144627745 105025536000 3:=block (n:=71) (join iR bx) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iS:safe 106144627745 105025536000 4 49 16:=Z 106144627745 105025536000 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma vh:a4 106144627745 105025536000 4:=block (n:=16) iS (by decide)
private lemma vi:a4 106144627745 105025536000 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma vj:a4 106144627745 105025536000 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uG:O 106144627745 105025536000 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact ve
 ·exact vf
 ·exact vg
 ·exact vh
 ·exact vi
 ·exact vj
private lemma Ff:O 2258396335 2188032000 [47]:=branch (o uG (o (fun _=>quick 431791364267 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 794591806613963 (by decide)) (F (by decide))))))
private lemma Fg:O 97111042405 94085402880 [47]:=branch (o (fun _=>quick 858083974831 (by decide)) (o (fun _=>quick 20191368573569 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Fh:O 4175774823415 4045672350720 [47]:=branch (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide))))
private lemma Fi:O 179558317406845 173963911107840 [47]:=branch (o (fun _=>quick 1332813774486823 (by decide)) (F (by decide)))
private lemma Mh:O 28405 26880 [43,47]:=branch (o Fd (o Fe (o Ff (o Fg (o Fh (o Fi (o (branch (F (by decide))) (F (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iT:safe 1320349615 1308088320 1 49 48:=Z 1320349615 1308088320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11790775393,0),(9159867863,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4479129077,0),(3,0),(32972520793,1),(7,0),(3,0),(115,0),(8142810113,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bA:safe 1320349615 1308088320 1 145 35:=Z 1320349615 1308088320 1 145 [(5,0),(3,0),(25365244063,0),(95,0),(3,0),(5,0),(14157937991,0),(3,0),(7,0),(23006872313,0),(3,0),(3794793853,0),(13,0),(3,0),(26419382551,0),(5,0),(3,0),(2523154633,0),(65,0),(3,0),(5,0),(11,0),(3,0),(48387425077,0),(38728027211,0),(3,0),(43312137487,0),(40026653213,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53997828713,0),(3,0)] (by decide)
private lemma vk:a4 1320349615 1308088320 1:=block (n:=83) (join iT bA) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iW:safe 1320349615 1308088320 2 49 48:=Z 1320349615 1308088320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(1636677735635,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3121300858763,0),(3,0),(1246682127347,0),(7,0),(3,0),(3794448646427,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bC:safe 1320349615 1308088320 2 145 35:=Z 1320349615 1308088320 2 145 [(5,0),(3,0),(4341281682275,0),(569261349851,0),(3,0),(5,0),(401551648307,0),(3,0),(7,0),(95,0),(3,0),(1100129700155,0),(13,0),(3,0),(3227891643731,0),(5,0),(3,0),(6724418221715,0),(6338163610019,0),(3,0),(5,0),(11,0),(3,0),(65,0),(8025375372299,0),(3,0),(95,0),(848054030843,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0)] (by decide)
private lemma vm:a4 1320349615 1308088320 2:=block (n:=83) (join iW bC) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iZ:safe 1320349615 1308088320 3 49 48:=Z 1320349615 1308088320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(529639699106549,0),(3,0),(27486668712913,0),(7,0),(3,0),(115,0),(104330272635593,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bE:safe 1320349615 1308088320 3 145 35:=Z 1320349615 1308088320 3 145 [(5,0),(3,0),(392189814525463,0),(1235,0),(3,0),(5,0),(237828018086159,0),(3,0),(7,0),(582856365488561,0),(3,0),(2076002124109,0),(13,0),(3,0),(513584216387071,0),(5,0),(3,0),(224269025772193,0),(65,0),(3,0),(5,0),(11,0),(3,0),(713273488949941,0),(792541571820491,0),(3,0),(1346951677455079,0),(1564032906944813,0),(3,0),(7,0),(5,0),(3,0),(11,0),(877613595515009,0),(3,0)] (by decide)
private lemma vn:a4 1320349615 1308088320 3:=block (n:=83) (join iZ bE) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j2:safe 1320349615 1308088320 4 49 48:=Z 1320349615 1308088320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(15210428942399963,0),(3,0),(33744512111271755,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(63402054571575947,0),(3,0),(64553705974008347,0),(7,0),(3,0),(13296862263191723,0),(86094702286340219,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bG:safe 1320349615 1308088320 4 145 23:=Z 1320349615 1308088320 4 145 [(5,0),(3,0),(98079644596430075,0),(12120596796050987,0),(3,0),(5,0),(131746621972800155,0),(3,0),(7,0),(81874286737489307,0),(3,0),(6207056297347307,0),(13,0),(3,0),(149809405671211739,0),(5,0),(3,0),(267371189410154843,0),(23458338101583227,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma vo:a4 1320349615 1308088320 4:=block (n:=71) (join j2 bG) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j5:safe 1320349615 1308088320 5 49 16:=Z 1320349615 1308088320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma vq:a4 1320349615 1308088320 5:=block (n:=16) j5 (by decide)
private lemma vr:a4 1320349615 1308088320 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uH:O 1320349615 1308088320 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vk
 ·exact vm
 ·exact vn
 ·exact vo
 ·exact vq
 ·exact vr
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j8:safe 62056431905 61507402880 1 49 48:=Z 62056431905 61507402880 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1432854642459,0),(3,0),(130783968503,0),(7,0),(3,0),(115,0),(1617842473679,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bI:safe 62056431905 61507402880 1 145 41:=Z 62056431905 61507402880 1 145 [(5,0),(3,0),(1037843286929,0),(95,0),(3,0),(5,0),(1824124246633,0),(3,0),(7,0),(451965058903,0),(3,0),(769080815123,0),(13,0),(3,0),(513727945625,0),(5,0),(3,0),(1406130343559,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1340200244699,0),(520915741861,0),(3,0),(2073438578465,0),(1837231364979,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2501849162983,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2404731749691,0),(3,0)] (by decide)
private lemma vs:a4 62056431905 61507402880 1:=block (n:=89) (join j8 bI) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ja:safe 62056431905 61507402880 2 49 48:=Z 62056431905 61507402880 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(33955619745637,0),(3,0),(193426098368381,0),(7,0),(3,0),(17794388709973,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bJ:safe 62056431905 61507402880 2 145 41:=Z 62056431905 61507402880 2 145 [(5,0),(3,0),(136822381152013,0),(233013808679317,0),(3,0),(5,0),(110029870980541,0),(3,0),(7,0),(95,0),(3,0),(142662886652085,0),(13,0),(3,0),(247535281560221,0),(5,0),(3,0),(271731823752285,0),(93394653682381,0),(3,0),(5,0),(11,0),(3,0),(65,0),(277908060005605,0),(3,0),(95,0),(178223810430709,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(287479890698149,0),(3,0)] (by decide)
private lemma vt:a4 62056431905 61507402880 2:=block (n:=89) (join ja bJ) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jc:safe 62056431905 61507402880 3 49 48:=Z 62056431905 61507402880 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23812422706567707,0),(3,0),(11640031637523455,0),(7,0),(3,0),(115,0),(19374476157827719,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bK:safe 62056431905 61507402880 3 145 41:=Z 62056431905 61507402880 3 145 [(5,0),(3,0),(37988328519627929,0),(1235,0),(3,0),(5,0),(43910856350174497,0),(3,0),(7,0),(29401601479724063,0),(3,0),(43300756488405827,0),(13,0),(3,0),(7189799094479153,0),(5,0),(3,0),(26292728971986479,0),(65,0),(3,0),(5,0),(11,0),(3,0),(12054035452538459,0),(14457676151606053,0),(3,0),(17737911190639817,0),(13945666179508579,0),(3,0),(7,0),(5,0),(3,0),(11,0),(89686994240990799,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55709431793889403,0),(3,0)] (by decide)
private lemma vu:a4 62056431905 61507402880 3:=block (n:=89) (join jc bK) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma je:safe 62056431905 61507402880 4 49 20:=Z 62056431905 61507402880 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma vv:a4 62056431905 61507402880 4:=block (n:=20) je (by decide)
private lemma vw:a4 62056431905 61507402880 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma vx:a4 62056431905 61507402880 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uI:O 62056431905 61507402880 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vs
 ·exact vt
 ·exact vu
 ·exact vv
 ·exact vw
 ·exact vx
private lemma Fj:O 28092545 27251840 [47]:=branch (o uH (o uI (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 23002935314629 (by decide)) (o (fun _=>quick 982192595667659 (by decide)) (F (by decide)))))))
private lemma Fk:O 1207979435 1172448480 [47]:=branch (o (fun _=>quick 1536045857 (by decide)) (o (fun _=>quick 390418112527 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 211020349995823 (by decide)) (F (by decide))))))
private lemma Fl:O 51943115705 50415904000 [47]:=branch (o (fun _=>quick 210383099363 (by decide)) (o (fun _=>quick 1067286399629 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Fm:O 2233553975315 2167884491360 [47]:=branch (o (fun _=>quick 15987647255849 (by decide)) (o (fun _=>quick 744644096394375 (by decide)) (F (by decide))))
private lemma Fn:O 96042820938545 93219033747840 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma Mi:O 653315 619360 [43,47]:=branch (o Fj (o Fk (o Fl (o Fm (o Fn (o (branch (F (by decide))) (F (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jk:safe 30368041145 30088396800 1 49 48:=Z 30368041145 30088396800 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(355084875841,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26617902547,0),(3,0),(306568930319,0),(7,0),(3,0),(115,0),(386246568871,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bL:safe 30368041145 30088396800 1 145 36:=Z 30368041145 30088396800 1 145 [(5,0),(3,0),(636167940281,0),(95,0),(3,0),(5,0),(771250203217,0),(3,0),(7,0),(36244778863,0),(3,0),(608029097867,0),(13,0),(3,0),(697137962753,0),(5,0),(3,0),(34349754911,0),(65,0),(3,0),(5,0),(11,0),(3,0),(406863084179,0),(798940692973,0),(3,0),(16365553097,0),(967720164331,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1013073668479,0),(3,0),(5,0)] (by decide)
private lemma vE:a4 30368041145 30088396800 1:=block (n:=84) (join jk bL) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jm:safe 30368041145 30088396800 2 49 48:=Z 30368041145 30088396800 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(16323480124069,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(81946124116141,0),(3,0),(33529174696069,0),(7,0),(3,0),(88363747601821,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bM:safe 30368041145 30088396800 2 145 36:=Z 30368041145 30088396800 2 145 [(5,0),(3,0),(30652875983509,0),(97838359974109,0),(3,0),(5,0),(114006666575941,0),(3,0),(7,0),(95,0),(3,0),(9811305161341,0),(13,0),(3,0),(153704395759141,0),(5,0),(3,0),(124150699445989,0),(124800582035029,0),(3,0),(5,0),(11,0),(3,0),(65,0),(218618791714861,0),(3,0),(95,0),(125025447735229,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0)] (by decide)
private lemma vF:a4 30368041145 30088396800 2:=block (n:=84) (join jm bM) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jo:safe 30368041145 30088396800 3 49 48:=Z 30368041145 30088396800 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2102117529618643,0),(3,0),(5534889111452759,0),(7,0),(3,0),(115,0),(24956312094751,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bN:safe 30368041145 30088396800 3 145 36:=Z 30368041145 30088396800 3 145 [(5,0),(3,0),(18659348144366081,0),(1235,0),(3,0),(5,0),(1432297350629833,0),(3,0),(7,0),(23859895785367927,0),(3,0),(22097717426709563,0),(13,0),(3,0),(9690862637050457,0),(5,0),(3,0),(5746021579492871,0),(65,0),(3,0),(5,0),(11,0),(3,0),(28043570144208659,0),(27937422099844717,0),(3,0),(28639192998968753,0),(31430778084560731,0),(3,0),(7,0),(5,0),(3,0),(11,0),(32186315981566759,0),(3,0),(5,0)] (by decide)
private lemma vG:a4 30368041145 30088396800 3:=block (n:=84) (join jo bN) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jq:safe 30368041145 30088396800 4 49 27:=Z 30368041145 30088396800 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma vH:a4 30368041145 30088396800 4:=block (n:=27) jq (by decide)
private lemma vI:a4 30368041145 30088396800 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma vJ:a4 30368041145 30088396800 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uK:O 30368041145 30088396800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vE
 ·exact vF
 ·exact vG
 ·exact vH
 ·exact vI
 ·exact vJ
private lemma Fo:O 646128535 626841600 [47]:=branch (o uK (o (fun _=>quick 114712911587 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 378104291175683 (by decide)) (F (by decide))))))
private lemma Fp:O 27783527005 26968435200 [47]:=branch (o (fun _=>quick 129689606023 (by decide)) (o (fun _=>quick 3150033120809 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 2291967191061641 (by decide)) (F (by decide))))))
private lemma Fq:O 1194691661215 1159656960000 [47]:=branch (o (fun _=>quick 10847287720981 (by decide)) (o (fun _=>quick 135762616361723 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Fr:O 51371741432245 49865263526400 [47]:=branch (o (fun _=>quick 230415021247 (by decide)) (o (fun _=>quick 8653431761469041 (by decide)) (F (by decide))))
private lemma Fs:O 2208984881586535 2144206345881600 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma Mj:O 15026245 14246400 [43,47]:=branch (o Fo (o Fp (o Fq (o Fr (o Fs (o (branch (F (by decide))) (F (by decide))))))))
private lemma Ft:O 14860956305 14417406080 [47]:=branch (o (fun _=>quick 46488080603 (by decide)) (o (fun _=>quick 1031496214165 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 5872807902572661 (by decide)) (F (by decide))))))
private lemma Fu:O 639021121115 620276129760 [47]:=branch (o (fun _=>quick 5037577898513 (by decide)) (o (fun _=>quick 79750637569663 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Fv:O 27477908207945 26672201248000 [47]:=branch (o (fun _=>quick 194623311111347 (by decide)) (o (fun _=>quick 9548930011520701 (by decide)) (F (by decide))))
private lemma Fw:O 1181550052941635 1146904981332320 [47]:=branch (o (fun _=>quick 7729943998574489 (by decide)) (F (by decide)))
private lemma Mk:O 345603635 327668320 [43,47]:=branch (o Ft (o Fu (o Fv (o Fw (o (branch (F (by decide))) (F (by decide)))))))
private lemma Fx:O 341801995015 331600389120 [47]:=branch (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Fy:O 14697485785645 14266353104640 [47]:=branch (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide))))
private lemma Fz:O 631991888782735 613460719872000 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma Ml:O 7948883605 7536372480 [43,47]:=branch (o Fx (o Fy (o Fz (o (branch (F (by decide))) (F (by decide))))))
private lemma FA:O 7861445885345 7626808999040 [47]:=branch (o (fun _=>quick 18081120987179 (by decide)) (o (fun _=>quick 686148424487877 (by decide)) (F (by decide))))
private lemma FB:O 338042173069835 328126123526880 [47]:=branch (o (fun _=>quick 285356785443329 (by decide)) (F (by decide)))
private lemma Mm:O 182824322915 173336568160 [43,47]:=branch (o FA (o FB (o (branch (F (by decide))) (F (by decide)))))
private lemma FC:O 180813255362935 175416607027200 [47]:=branch (o (fun _=>quick 941709690491149 (by decide)) (F (by decide)))
private lemma Mn:O 4204959427045 3986741068800 [43,47]:=branch (o FC (o (branch (F (by decide))) (F (by decide))))
private lemma Mo:O 96714066822035 91695044583520 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Mp:O 2224423536906805 2108986025422080 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma JX:O 51161741348856515 48506678584708960 [43,47]:=branch (F (by decide))
private lemma R2:O 1235 1120 [23,43,47]:=branch (o Mh (o Mi (o Mj (o Mk (o Ml (o Mm (o Mn (o Mo (o Mp (o JX (F (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma js:safe 1090723595 1081479168 1 49 48:=Z 1090723595 1081479168 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(40492566245,0),(7,0),(3,0),(23,0),(13669278829,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bO:safe 1090723595 1081479168 1 145 46:=Z 1090723595 1081479168 1 145 [(5,0),(3,0),(23755383731,0),(19,0),(3,0),(5,0),(60858212155,0),(3,0),(7,0),(119034899461,0),(3,0),(88803561017,0),(13,0),(3,0),(162952533707,0),(5,0),(3,0),(10203850133,0),(13,0),(3,0),(5,0),(11,0),(3,0),(58755917201,0),(34679509999,0),(3,0),(91782340451,0),(38220672601,0),(3,0),(7,0),(5,0),(3,0),(11,0),(208407086773,0),(3,0),(5,0),(7,0),(3,0),(13,0),(35271160753,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0)] (by decide)
private lemma vK:a4 1090723595 1081479168 1:=block (n:=94) (join js bO) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jv:safe 1090723595 1081479168 2 49 48:=Z 1090723595 1081479168 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1529809591927,0),(7,0),(3,0),(2281316886655,0),(13,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bR:safe 1090723595 1081479168 2 145 46:=Z 1090723595 1081479168 2 145 [(5,0),(3,0),(2677408291111,0),(24196097674303,0),(3,0),(5,0),(22653339597751,0),(3,0),(7,0),(19,0),(3,0),(26273209554463,0),(13,0),(3,0),(10825754475607,0),(5,0),(3,0),(12783696614551,0),(31238580595303,0),(3,0),(5,0),(11,0),(3,0),(13,0),(10608078237871,0),(3,0),(19,0),(1166325508063,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(14026875080047,0),(3,0),(45893125129399,0),(56728116854599,0),(3,0),(28385085581119,0),(5,0)] (by decide)
private lemma vL:a4 1090723595 1081479168 2:=block (n:=94) (join jv bR) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jy:safe 1090723595 1081479168 3 49 48:=Z 1090723595 1081479168 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(602585460789245,0),(7,0),(3,0),(115,0),(499157151215509,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bU:safe 1090723595 1081479168 3 145 46:=Z 1090723595 1081479168 3 145 [(5,0),(3,0),(594031623460811,0),(247,0),(3,0),(5,0),(348215879183203,0),(3,0),(7,0),(640160073005149,0),(3,0),(394092457956809,0),(13,0),(3,0),(834601761197459,0),(5,0),(3,0),(170986258302605,0),(13,0),(3,0),(5,0),(11,0),(3,0),(259982151724817,0),(1028811462344047,0),(3,0),(4430548335707,0),(452544009267241,0),(3,0),(7,0),(5,0),(3,0),(11,0),(2377763227244269,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2299346390103409,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0)] (by decide)
private lemma vM:a4 1090723595 1081479168 3:=block (n:=94) (join jy bU) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jB:safe 1090723595 1081479168 4 49 48:=Z 1090723595 1081479168 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(6940967019079039,0),(7,0),(3,0),(90238488951341263,0),(95054196445967455,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bX:safe 1090723595 1081479168 4 145 27:=Z 1090723595 1081479168 4 145 [(5,0),(3,0),(364143949676195551,0),(60135279597477967,0),(3,0),(5,0),(145186323407019007,0),(3,0),(7,0),(722304012336571135,0),(3,0),(281877686875952143,0),(13,0),(3,0),(952375841433091903,0),(5,0),(3,0),(926644087541406655,0),(194179002674591071,0),(3,0),(5,0),(11,0),(3,0),(143665648817964079,0),(1257917510614383151,0),(3,0),(1459522691881798303,0)] (by decide)
private lemma vN:a4 1090723595 1081479168 4:=block (n:=75) (join jB bX) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jE:safe 1090723595 1081479168 5 49 17:=Z 1090723595 1081479168 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma vO:a4 1090723595 1081479168 5:=block (n:=17) jE (by decide)
private lemma vP:a4 1090723595 1081479168 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uL:O 1090723595 1081479168 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vK
 ·exact vL
 ·exact vM
 ·exact vN
 ·exact vO
 ·exact vP
private lemma FD:O 23206885 22530816 [47]:=branch (o uL (o (fun _=>quick 18830617601 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 92593626881633 (by decide)) (o (fun _=>quick 4466119814336623 (by decide)) (F (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jH:safe 46901114585 46528183296 1 49 48:=Z 46901114585 46528183296 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(4011368250671,0),(7,0),(3,0),(23,0),(442519402951,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c0:safe 46901114585 46528183296 1 145 48:=Z 46901114585 46528183296 1 145 [(5,0),(3,0),(373474133657,0),(19,0),(3,0),(5,0),(831579751729,0),(3,0),(7,0),(523513048207,0),(3,0),(3995851158827,0),(13,0),(3,0),(6334287350753,0),(5,0),(3,0),(512069607743,0),(13,0),(3,0),(5,0),(11,0),(3,0),(3218970433331,0),(6253098222925,0),(3,0),(4163917818281,0),(590603666827,0),(3,0),(7,0),(5,0),(3,0),(11,0),(8375513728159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(994409238931,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(479298435011,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c2:safe 46901114585 46528183296 1 241 6:=Z 46901114585 46528183296 1 241 [(3395205685213,0),(3,0),(5,0),(13,0),(3,0),(9447630791063,0)] (by decide)
private lemma vQ:a4 46901114585 46528183296 1:=block (n:=102) (join jH (join c0 c2)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jJ:safe 46901114585 46528183296 2 49 48:=Z 46901114585 46528183296 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(63752921628901,0),(7,0),(3,0),(343478557951741,0),(13,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c3:safe 46901114585 46528183296 2 145 48:=Z 46901114585 46528183296 2 145 [(5,0),(3,0),(707902272463093,0),(633737760314941,0),(3,0),(5,0),(296176446625957,0),(3,0),(7,0),(19,0),(3,0),(1078046271900637,0),(13,0),(3,0),(1240967199346309,0),(5,0),(3,0),(1259093711009605,0),(618251507678389,0),(3,0),(5,0),(11,0),(3,0),(13,0),(691317047736205,0),(3,0),(19,0),(129955248563485,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1967430537654733,0),(3,0),(798580114964389,0),(258975621569365,0),(3,0),(2486529184512829,0),(5,0),(3,0),(19,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c5:safe 46901114585 46528183296 2 241 6:=Z 46901114585 46528183296 2 241 [(1387897282573741,0),(3,0),(5,0),(13,0),(3,0),(43,0)] (by decide)
private lemma vR:a4 46901114585 46528183296 2:=block (n:=102) (join jJ (join c3 c5)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jL:safe 46901114585 46528183296 3 49 48:=Z 46901114585 46528183296 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(95192328514925687,0),(7,0),(3,0),(115,0),(8994958333447999,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c6:safe 46901114585 46528183296 3 145 48:=Z 46901114585 46528183296 3 145 [(5,0),(3,0),(15142648616863457,0),(247,0),(3,0),(5,0),(11718094965534121,0),(3,0),(7,0),(17649490415246743,0),(3,0),(10952052235736027,0),(13,0),(3,0),(1123810622299193,0),(5,0),(3,0),(45771768091320359,0),(13,0),(3,0),(5,0),(11,0),(3,0),(276791619928830899,0),(51468653085114829,0),(3,0),(13795000778914961,0),(51509138959694587,0),(3,0),(7,0),(5,0),(3,0),(11,0),(342494039030137159,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8719531922437843,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c8:safe 46901114585 46528183296 3 241 6:=Z 46901114585 46528183296 3 241 [(518871438233102461,0),(3,0),(5,0),(13,0),(3,0),(514857527040633647,0)] (by decide)
private lemma vS:a4 46901114585 46528183296 3:=block (n:=102) (join jL (join c6 c8)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jN:safe 46901114585 46528183296 4 49 23:=Z 46901114585 46528183296 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma vT:a4 46901114585 46528183296 4:=block (n:=23) jN (by decide)
private lemma vU:a4 46901114585 46528183296 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma vV:a4 46901114585 46528183296 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uM:O 46901114585 46528183296 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vQ
 ·exact vR
 ·exact vS
 ·exact vT
 ·exact vU
 ·exact vV
private lemma FE:O 997896055 969337152 [47]:=branch (o uM (o (fun _=>quick 998127223427 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 3053319525206051 (by decide)) (F (by decide))))))
private lemma FF:O 42909530365 41682009600 [47]:=branch (o (fun _=>quick 319228131751 (by decide)) (o (fun _=>quick 17590392180233 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma FG:O 1845109805695 1792326924864 [47]:=branch (o (fun _=>quick 44564394211957 (by decide)) (o (fun _=>quick 2495066431087067 (by decide)) (F (by decide))))
private lemma FH:O 79339721644885 77070058281216 [47]:=branch (o (fun _=>quick 13 (by decide)) (F (by decide)))
private lemma Mq:O 539695 512064 [43,47]:=branch (o FD (o FE (o FF (o FG (o FH (o (branch (F (by decide))) (F (by decide))))))))
private lemma FI:O 533758355 519147552 [47]:=branch (o (fun _=>quick 5109860009 (by decide)) (o (fun _=>quick 444300202471 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 451730846393671 (by decide)) (o (fun _=>quick 120258698819702633 (by decide)) (F (by decide)))))))
private lemma FJ:O 22951609265 22335143544 [47]:=branch (o (fun _=>quick 1061800821755 (by decide)) (o (fun _=>quick 42499282369333 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 75480206406035653 (by decide)) (F (by decide))))))
private lemma FK:O 986919198395 960422971200 [47]:=branch (o (fun _=>quick 2622085928177 (by decide)) (o (fun _=>quick 211822923852511 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma FL:O 42437525530985 41298199560408 [47]:=branch (o (fun _=>quick 1056760941268307 (by decide)) (o (fun _=>quick 62861648989443541 (by decide)) (F (by decide))))
private lemma FM:O 1824813597832355 1775822592896352 [47]:=branch (o (fun _=>quick 13 (by decide)) (F (by decide)))
private lemma Mr:O 12412985 11798808 [43,47]:=branch (o FI (o FJ (o FK (o FL (o FM (o (branch (F (by decide))) (F (by decide))))))))
private lemma FN:O 12276442165 11941332480 [47]:=branch (o (fun _=>quick 49537226047 (by decide)) (o (fun _=>quick 995639943665 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 7138964561554769 (by decide)) (F (by decide))))))
private lemma FO:O 527887013095 513748690560 [47]:=branch (o (fun _=>quick 4739190001981 (by decide)) (o (fun _=>quick 210576020776019 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma FP:O 22699141563085 22091465088000 [47]:=branch (o (fun _=>quick 31654599174199 (by decide)) (o (fun _=>quick 3957959946129017 (by decide)) (F (by decide))))
private lemma FQ:O 976063087212655 949933270177920 [47]:=branch (o (fun _=>quick 8492014015901221 (by decide)) (F (by decide)))
private lemma Ms:O 285498655 271393920 [43,47]:=branch (o FN (o FO (o FP (o FQ (o (branch (F (by decide))) (F (by decide)))))))
private lemma FR:O 282358169795 274651585824 [47]:=branch (o (fun _=>quick 7310705764121 (by decide)) (o (fun _=>quick 431124790644343 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma FS:O 12141401301185 11816260271928 [47]:=branch (o (fun _=>quick 127271570164043 (by decide)) (o (fun _=>quick 10879701190954405 (by decide)) (F (by decide))))
private lemma FT:O 522080255950955 508105433774400 [47]:=branch (o (fun _=>quick 3834868535119073 (by decide)) (F (by decide)))
private lemma Mt:O 6566469065 6242081496 [43,47]:=branch (o FR (o FS (o FT (o (branch (F (by decide))) (F (by decide))))))
private lemma FU:O 6494237905285 6316987412736 [47]:=branch (o (fun _=>quick 13 (by decide)) (o (fun _=>quick 13 (by decide)) (F (by decide))))
private lemma FV:O 279252229927255 271774026643392 [47]:=branch (o (fun _=>quick 13 (by decide)) (F (by decide)))
private lemma Mu:O 151028788495 143567895744 [43,47]:=branch (o FU (o FV (o (branch (F (by decide))) (F (by decide)))))
private lemma FW:O 149367471821555 145290711431712 [47]:=branch (o (fun _=>quick 1127150339404937 (by decide)) (F (by decide)))
private lemma Mv:O 3473662135385 3302061623448 [43,47]:=branch (o FW (o (branch (F (by decide))) (F (by decide))))
private lemma Mw:O 79894229113855 75947417360640 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Mx:O 1837567269618665 1746790599316056 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma My:O 42264047201229295 40176183784290624 [43,47]:=branch (F (by decide))
private lemma R3:O 23465 21336 [23,43,47]:=branch (o Mq (o Mr (o Ms (o Mt (o Mu (o Mv (o Mw (o Mx (o My (F (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jT:safe 20723748305 20550942720 1 49 48:=Z 20723748305 20550942720 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(412989123979,0),(3,0),(527637736487,0),(7,0),(3,0),(115,0),(53606291839,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cc:safe 20723748305 20550942720 1 145 48:=Z 20723748305 20550942720 1 145 [(5,0),(3,0),(537714147809,0),(95,0),(3,0),(5,0),(141549631801,0),(3,0),(7,0),(530463430279,0),(3,0),(301665171971,0),(13,0),(3,0),(535675860329,0),(5,0),(3,0),(119697852599,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(113468727371,0),(308985638965,0),(3,0),(308178161009,0),(648395234659,0),(3,0),(7,0),(5,0),(3,0),(11,0),(164736337687,0),(3,0),(5,0),(7,0),(3,0),(13,0),(891650645419,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(173227748699,0)] (by decide)
private lemma w2:a4 20723748305 20550942720 1:=block (n:=96) (join jT cc) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jW:safe 20723748305 20550942720 2 49 48:=Z 20723748305 20550942720 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(27515753630965,0),(3,0),(49727802379405,0),(7,0),(3,0),(19259790326629,0),(65,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cf:safe 20723748305 20550942720 2 145 48:=Z 20723748305 20550942720 2 145 [(5,0),(3,0),(14218792447261,0),(76031096516773,0),(3,0),(5,0),(67864512614989,0),(3,0),(7,0),(95,0),(3,0),(4241478167365,0),(13,0),(3,0),(62474754888493,0),(5,0),(3,0),(13072905228781,0),(905,0),(3,0),(5,0),(11,0),(3,0),(65,0),(20483586218101,0),(3,0),(95,0),(123960658303621,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(115247289532597,0),(3,0),(48530862859597,0),(5086672724605,0),(3,0),(66658188564901,0),(5,0),(3,0),(95,0)] (by decide)
private lemma w3:a4 20723748305 20550942720 2:=block (n:=96) (join jW cf) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jZ:safe 20723748305 20550942720 3 49 48:=Z 20723748305 20550942720 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8217012252162187,0),(3,0),(877476046934447,0),(7,0),(3,0),(115,0),(3074937524901559,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ci:safe 20723748305 20550942720 3 145 48:=Z 20723748305 20550942720 3 145 [(5,0),(3,0),(8852247666274409,0),(1235,0),(3,0),(5,0),(9699204372410737,0),(3,0),(7,0),(16022161779971023,0),(3,0),(12862502121760307,0),(13,0),(3,0),(11248160284028033,0),(5,0),(3,0),(11009016034587359,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(11336297482445003,0),(13634367816978613,0),(3,0),(4845325198125977,0),(22353925758834259,0),(3,0),(7,0),(5,0),(3,0),(11,0),(23288868548242687,0),(3,0),(5,0),(7,0),(3,0),(13,0),(16614592156781803,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0)] (by decide)
private lemma w4:a4 20723748305 20550942720 3:=block (n:=96) (join jZ ci) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k2:safe 20723748305 20550942720 4 49 31:=Z 20723748305 20550942720 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma w5:a4 20723748305 20550942720 4:=block (n:=31) k2 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k5:safe 20723748305 20550942720 5 49 1:=Z 20723748305 20550942720 5 49 [(7,0)] (by decide)
private lemma w6:a4 20723748305 20550942720 5:=block (n:=1) k5 (by decide)
private lemma w7:a4 20723748305 20550942720 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uO:O 20723748305 20550942720 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact w2
 ·exact w3
 ·exact w4
 ·exact w5
 ·exact w6
 ·exact w7
private lemma FX:O 440930815 428144640 [47]:=branch (o uO (o (fun _=>quick 173258644763 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 279134725054523 (by decide)) (o (fun _=>quick 18405736430318005 (by decide)) (F (by decide)))))))
private lemma FY:O 18960025045 18419950080 [47]:=branch (o (fun _=>quick 45695817823 (by decide)) (o (fun _=>quick 2128202146001 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 10344538974863921 (by decide)) (F (by decide))))))
private lemma FZ:O 815281076935 792067584000 [47]:=branch (o (fun _=>quick 5979875031709 (by decide)) (o (fun _=>quick 316408243925747 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma G0:O 35057086308205 34058915842560 [47]:=branch (o (fun _=>quick 160195050775639 (by decide)) (o (fun _=>quick 11870404274224217 (by decide)) (F (by decide))))
private lemma G1:O 1507454711252815 1464533390960640 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma Mz:O 10254205 9730560 [43,47]:=branch (o FX (o FY (o FZ (o G0 (o G1 (o (branch (F (by decide))) (F (by decide))))))))
private lemma G2:O 10141408745 9865166080 [47]:=branch (o (fun _=>quick 63879898067 (by decide)) (o (fun _=>quick 904882421405 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 2898523030978429 (by decide)) (F (by decide))))))
private lemma G3:O 436080576035 424426349760 [47]:=branch (o (fun _=>quick 2215904600825 (by decide)) (o (fun _=>quick 130703638058263 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma G4:O 18751464769505 18250557248000 [47]:=branch (o (fun _=>quick 20605800159083 (by decide)) (o (fun _=>quick 2891559675200389 (by decide)) (F (by decide))))
private lemma G5:O 806312985088715 784774185872320 [47]:=branch (o (fun _=>quick 3950691292290497 (by decide)) (F (by decide)))
private lemma MA:O 235846715 224208320 [43,47]:=branch (o G2 (o G3 (o G4 (o G5 (o (branch (F (by decide))) (F (by decide)))))))
private lemma G6:O 233252401135 226916659200 [47]:=branch (o (fun _=>quick 1849607213989 (by decide)) (o (fun _=>quick 93107048509547 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma G7:O 10029853248805 9762573542400 [47]:=branch (o (fun _=>quick 57197227885423 (by decide)) (o (fun _=>quick 3338563113481409 (by decide)) (F (by decide))))
private lemma G8:O 431283689698615 419795819520000 [47]:=branch (o (fun _=>quick 2229994487145421 (by decide)) (F (by decide)))
private lemma MB:O 5424474445 5157196800 [43,47]:=branch (o G6 (o G7 (o G8 (o (branch (F (by decide))) (F (by decide))))))
private lemma G9:O 5364805226105 5219101000960 [47]:=branch (o (fun _=>quick 20623169831843 (by decide)) (o (fun _=>quick 601390509932493 (by decide)) (F (by decide))))
private lemma Ga:O 230686624722515 224539958973120 [47]:=branch (o (fun _=>quick 1824512375679593 (by decide)) (F (by decide)))
private lemma MC:O 124762912235 118615931840 [43,47]:=branch (o G9 (o Ga (o (branch (F (by decide))) (F (by decide)))))
private lemma Gb:O 123390520200415 120039340861440 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma MD:O 2869546981405 2728166837760 [43,47]:=branch (o Gb (o (branch (F (by decide))) (F (by decide))))
private lemma Gc:O 2837981964609545 2760904857652480 [47]:=branch (o (fun _=>quick 14175824619497075 (by decide)) (F (by decide)))
private lemma ME:O 65999580572315 62747837673920 [43,47]:=branch (o Gc (o (branch (F (by decide))) (F (by decide))))
private lemma MF:O 1517990353163245 1443200266905600 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma MG:O 34913778122754635 33193606139234240 [43,47]:=branch (F (by decide))
private lemma R4:O 445835 405440 [23,43,47]:=branch (o Mz (o MA (o MB (o MC (o MD (o ME (o MF (o MG (F (by decide))))))))))
private lemma Gd:O 8377685485 8134807296 [47]:=branch (o (fun _=>quick 229666617559 (by decide)) (o (fun _=>quick 6647043221465 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 26457978821572409 (by decide)) (F (by decide))))))
private lemma Ge:O 360240475855 349981595712 [47]:=branch (o (fun _=>quick 7981098278917 (by decide)) (o (fun _=>quick 402983734432331 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Gf:O 15490340461765 15049393497600 [47]:=branch (o (fun _=>quick 140630836318351 (by decide)) (o (fun _=>quick 4325498157825953 (by decide)) (F (by decide))))
private lemma Gg:O 666084639855895 647124105278784 [47]:=branch (o (fun _=>quick 23785005034922797 (by decide)) (F (by decide)))
private lemma MH:O 194829895 184881984 [43,47]:=branch (o Gd (o Ge (o Gf (o Gg (o (branch (F (by decide))) (F (by decide)))))))
private lemma Gh:O 192686766155 187439518112 [47]:=branch (o (fun _=>quick 3646598053697 (by decide)) (o (fun _=>quick 324786641760271 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Gi:O 8285530944665 8064159267864 [47]:=branch (o (fun _=>quick 20889402282179 (by decide)) (o (fun _=>quick 13870969973950549 (by decide)) (F (by decide))))
private lemma Gj:O 356277830620595 346763108507200 [47]:=branch (o (fun _=>quick 237220722594377 (by decide)) (F (by decide)))
private lemma MI:O 4481087585 4259989048 [43,47]:=branch (o Gh (o Gi (o Gj (o (branch (F (by decide))) (F (by decide))))))
private lemma Gk:O 4431795621565 4311447866880 [47]:=branch (o (fun _=>quick 14982996132967 (by decide)) (o (fun _=>quick 533397209364809 (by decide)) (F (by decide))))
private lemma Gl:O 190567211727295 185490245727360 [47]:=branch (o (fun _=>quick 1295992304927413 (by decide)) (F (by decide)))
private lemma MJ:O 103065014455 97987451520 [43,47]:=branch (o Gk (o Gl (o (branch (F (by decide))) (F (by decide)))))
private lemma Gm:O 101931299295995 99163639888544 [47]:=branch (o (fun _=>quick 3061432099196465 (by decide)) (F (by decide)))
private lemma MK:O 2370495332465 2253719088376 [43,47]:=branch (o Gm (o (branch (F (by decide))) (F (by decide))))
private lemma Gn:O 2344419883807885 2280764056386816 [47]:=branch (o (fun _=>quick 13 (by decide)) (F (by decide)))
private lemma ML:O 54521392646695 51835546736064 [43,47]:=branch (o Gn (o (branch (F (by decide))) (F (by decide))))
private lemma MM:O 1253992030873985 1192217582632888 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma MN:O 28841816710101655 27421004408259840 [43,47]:=branch (F (by decide))
private lemma R5:O 8470865 7703416 [23,43,47]:=branch (o MH (o MI (o MJ (o MK (o ML (o MM (o MN (F (by decide)))))))))
private lemma Go:O 159176024215 154561397760 [47]:=branch (o (fun _=>quick 1234729272493 (by decide)) (o (fun _=>quick 46836669990371 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Gp:O 6844569041245 6649652862720 [47]:=branch (o (fun _=>quick 15515178506887 (by decide)) (o (fun _=>quick 2460447001830953 (by decide)) (F (by decide))))
private lemma Gq:O 294316468773535 285938585856000 [47]:=branch (o (fun _=>quick 2296466124936469 (by decide)) (F (by decide)))
private lemma MO:O 3701768005 3512759040 [43,47]:=branch (o Go (o Gp (o Gq (o (branch (F (by decide))) (F (by decide))))))
private lemma Gr:O 3661048556945 3561352206720 [47]:=branch (o (fun _=>quick 12475044212699 (by decide)) (o (fun _=>quick 1458843743442709 (by decide)) (F (by decide))))
private lemma Gs:O 157425087948635 153219084711840 [47]:=branch (o (fun _=>quick 722306466254609 (by decide)) (F (by decide)))
private lemma MP:O 85140664115 80939822880 [43,47]:=branch (o Gr (o Gs (o (branch (F (by decide))) (F (by decide)))))
private lemma Gt:O 84204116809735 81917540812800 [47]:=branch (o (fun _=>quick 417715701890269 (by decide)) (F (by decide)))
private lemma MQ:O 1958235274645 1861762291200 [43,47]:=branch (o Gt (o (branch (F (by decide))) (F (by decide))))
private lemma Gu:O 1936694686623905 1884109878752640 [47]:=branch (o (fun _=>quick 15998030608547627 (by decide)) (F (by decide)))
private lemma MR:O 45039411316835 42820679062560 [43,47]:=branch (o Gu (o (branch (F (by decide))) (F (by decide))))
private lemma MS:O 1035906460287205 984875764803840 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma MT:O 23825848586605715 22652142736853280 [43,47]:=branch (F (by decide))
private lemma R6:O 160946435 146364960 [23,43,47]:=branch (o MO (o MP (o MQ (o MR (o MS (o MT (F (by decide))))))))
private lemma Gv:O 3024344460085 2936666616576 [47]:=branch (o (fun _=>quick 118318396579903 (by decide)) (o (fun _=>quick 2951055660272369 (by decide)) (F (by decide))))
private lemma Gw:O 130046811783655 126343406935872 [47]:=branch (o (fun _=>quick 539323420789309 (by decide)) (F (by decide)))
private lemma MU:O 70333592095 66742423104 [43,47]:=branch (o Gv (o Gw (o (branch (F (by decide))) (F (by decide)))))
private lemma Gx:O 69559922581955 67665693290272 [47]:=branch (o (fun _=>quick 2680830609284633 (by decide)) (F (by decide)))
private lemma MV:O 1617672618185 1537856665688 [43,47]:=branch (o Gx (o (branch (F (by decide))) (o (branch (F (by decide))) (F (by decide)))))
private lemma Gy:O 1599878219384965 1556433306785280 [47]:=branch (o (fun _=>quick 6788153680809295 (by decide)) (F (by decide)))
private lemma MW:O 37206470218255 35373484245120 [43,47]:=branch (o Gy (o (branch (F (by decide))) (F (by decide))))
private lemma MX:O 855748815019865 813592918572056 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma MY:O 19682222745456895 18712639908091584 [43,47]:=branch (F (by decide))
private lemma R7:O 3057982265 2780934296 [23,43,47]:=branch (o MU (o MV (o MW (o MX (o MY (F (by decide)))))))
private lemma Gz:O 57462544741615 55796665774080 [47]:=branch (o (fun _=>quick 330333706452133 (by decide)) (o (fun _=>quick 3575878092691307 (by decide)) (F (by decide))))
private lemma GA:O 2470889423889445 2400524734325760 [47]:=branch (o (fun _=>quick 361289124937327 (by decide)) (F (by decide)))
private lemma MZ:O 1336338249805 1268106040320 [43,47]:=branch (o Gz (o GA (o (branch (F (by decide))) (F (by decide)))))
private lemma GB:O 1321638529057145 1285648173877760 [47]:=branch (o (fun _=>quick 8411032751465123 (by decide)) (F (by decide)))
private lemma N0:O 30735779745515 29219276679040 [43,47]:=branch (o GB (o (branch (F (by decide))) (F (by decide))))
private lemma N1:O 706922934146845 672096201369600 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma N2:O 16259227485377435 15458265469252480 [43,47]:=branch (F (by decide))
private lemma R8:O 58101663035 52837751680 [23,43,47]:=branch (o MZ (o N0 (o N1 (o N2 (F (by decide))))))
private lemma GC:O 1091788350090685 1060136649766656 [47]:=branch (o (fun _=>quick 50076958368028519 (by decide)) (F (by decide)))
private lemma N3:O 25390426746295 24094014767424 [43,47]:=branch (o GC (o (branch (F (by decide))) (F (by decide))))
private lemma N4:O 583979815164785 555166256932728 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma N5:O 13431535748790055 12769827826734720 [43,47]:=branch (F (by decide))
private lemma R9:O 1103931597665 1003917281976 [23,43,47]:=branch (o N3 (o N4 (o N5 (F (by decide)))))
private lemma N6:O 482418108179605 457786280582400 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma N7:O 11095616488130915 10548158881752800 [43,47]:=branch (F (by decide))
private lemma Ra:O 20974700355635 19074428357600 [23,43,47]:=branch (o N6 (o N7 (F (by decide))))
private lemma JU:O 9165944055412495 8697939331066944 [43,47]:=branch (F (by decide))
private lemma QD:O 398519306757065 362414138794456 [23,43,47]:=branch (o JU (F (by decide)))
private lemma QE:O 7571866828384235 6885868637094720 [23,43,47]:=branch (F (by decide))
private lemma Sl:O 65 56 [19,23,43,47]:=branch (o R2 (o R3 (o R4 (o R5 (o R6 (o R7 (o R8 (o R9 (o Ra (o QD (o QE (F (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k6:safe 746284565 742072320 1 49 48:=Z 746284565 742072320 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cl:safe 746284565 742072320 1 145 48:=Z 746284565 742072320 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(12036362123,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17779305743,0),(16483109233,0),(3,0),(9539839613,0),(1683153223,0),(3,0),(7,0),(5,0),(3,0),(11,0),(31121203819,1),(3,0),(5,0),(7,0),(3,0),(13,0),(14972449519,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(19335385823,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cr:safe 746284565 742072320 1 241 48:=Z 746284565 742072320 1 241 [(30830080321,0),(3,0),(5,0),(13,0),(3,0),(31381581251,0),(11,0),(3,0),(215,0),(7,0),(3,0),(25954382087,0),(5,0),(3,0),(24792850613,0),(32728313023,0),(3,0),(5,0),(3994245037,0),(3,0),(235,0),(12505013923,0),(3,0),(7,0),(17,0),(3,0),(26478983453,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(42293209867,0),(3,0),(65,0),(15233506489,0),(3,0),(1459255301,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(39054454003,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ct:safe 746284565 742072320 1 337 9:=Z 746284565 742072320 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(44066195555,0),(30940307173,0),(3,0),(27999813329,0)] (by decide)
private lemma w8:a4 746284565 742072320 1:=block (n:=153) (join (join k6 cl) (join cr ct)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k9:safe 746284565 742072320 2 49 48:=Z 746284565 742072320 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cu:safe 746284565 742072320 2 145 48:=Z 746284565 742072320 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(3409004040649,0),(3123892424185,0),(3,0),(5,0),(11,0),(3,0),(845,0),(4971585455281,0),(3,0),(95,0),(1469986601857,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6832596533233,0),(3,0),(2639190103465,0),(2703331902745,0),(3,0),(3985129252897,0),(5,0),(3,0),(95,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cx:safe 746284565 742072320 2 241 48:=Z 746284565 742072320 2 241 [(8650767947089,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(9293016210481,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(4403616799057,0),(3,0),(5,0),(95,0),(3,0),(9987570443713,0),(4371438565657,0),(3,0),(7,0),(17,0),(3,0),(1062724764313,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(4005503743873,0),(3,0),(7068810890857,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(12600249508345,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cz:safe 746284565 742072320 2 337 9:=Z 746284565 742072320 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0)] (by decide)
private lemma w9:a4 746284565 742072320 2:=block (n:=153) (join (join k9 cu) (join cx cz)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kc:safe 746284565 742072320 3 49 48:=Z 746284565 742072320 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cA:safe 746284565 742072320 3 145 48:=Z 746284565 742072320 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(720643150612883,0),(65,0),(3,0),(5,0),(11,0),(3,0),(400948958565263,0),(680527822360561,0),(3,0),(257005581730949,0),(271108261071223,0),(3,0),(7,0),(5,0),(3,0),(11,0),(921717099377971,0),(3,0),(5,0),(7,0),(3,0),(13,0),(755386393397551,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cD:safe 746284565 742072320 3 241 48:=Z 746284565 742072320 3 241 [(105698399795809,0),(3,0),(5,0),(13,0),(3,0),(124131828475451,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2636097829342391,0),(5,0),(3,0),(1400818160453933,0),(784051128835999,0),(3,0),(5,0),(2174441200405909,0),(3,0),(3055,0),(1617895974307291,0),(3,0),(7,0),(17,0),(3,0),(1370427451810661,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(4336636487880841,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(4151935615689547,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cF:safe 746284565 742072320 3 337 9:=Z 746284565 742072320 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(4382229746185499,0),(3213864976269373,0),(3,0),(1483072810282001,0)] (by decide)
private lemma wa:a4 746284565 742072320 3:=block (n:=153) (join (join kc cA) (join cD cF)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kf:safe 746284565 742072320 4 49 48:=Z 746284565 742072320 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cG:safe 746284565 742072320 4 145 35:=Z 746284565 742072320 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(139176263043498913,0),(2856368366992897,0),(3,0),(5,0),(11,0),(3,0),(125215993788281137,0),(155381391581449009,0),(3,0),(199627349861314753,0),(110658050227339729,0),(3,0),(7,0),(5,0),(3,0),(11,0),(164908371873324577,0),(3,0)] (by decide)
private lemma wb:a4 746284565 742072320 4:=block (n:=83) (join kf cG) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ki:safe 746284565 742072320 5 49 20:=Z 746284565 742072320 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma wc:a4 746284565 742072320 5:=block (n:=20) ki (by decide)
private lemma wd:a4 746284565 742072320 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uP:O 746284565 742072320 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact w8
 ·exact w9
 ·exact wa
 ·exact wb
 ·exact wc
 ·exact wd
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kl:safe 35075374555 34892858880 1 49 48:=Z 35075374555 34892858880 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cJ:safe 35075374555 34892858880 1 145 48:=Z 35075374555 34892858880 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(2839409759,0),(3,0),(476332759315,0),(411438600809,0),(3,0),(7,0),(5,0),(3,0),(11,0),(651835876997,0),(3,0),(5,0),(7,0),(3,0),(13,0),(385183582529,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1363377200209,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cM:safe 35075374555 34892858880 1 241 48:=Z 35075374555 34892858880 1 241 [(1471075024271,0),(3,0),(5,0),(13,0),(3,0),(233226842797,0),(11,0),(3,0),(215,0),(7,0),(3,0),(782356987561,0),(5,0),(3,0),(625283325019,0),(1663437269105,0),(3,0),(5,0),(1020043651811,0),(3,0),(235,0),(1576134526925,0),(3,0),(7,0),(17,0),(3,0),(603932912755,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(755243472869,0),(3,0),(65,0),(1038771043223,0),(3,0),(879575817739,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(1273273668221,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cO:safe 35075374555 34892858880 1 337 24:=Z 35075374555 34892858880 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(633994738189,0),(1552332841259,0),(3,0),(2250748085503,0),(5,0),(3,0),(921648252169,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1271531829827,0),(3,0),(13,0),(95,0),(3,0),(1920410517985,0)] (by decide)
private lemma we:a4 35075374555 34892858880 1:=block (n:=168) (join (join kl cJ) (join cM cO)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ko:safe 35075374555 34892858880 2 49 48:=Z 35075374555 34892858880 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cP:safe 35075374555 34892858880 2 145 48:=Z 35075374555 34892858880 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(219144994571039,0),(3,0),(95,0),(181345585496399,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(9760900027871,0),(3,0),(9307306040231,0),(174491274705719,0),(3,0),(195738346416815,0),(5,0),(3,0),(95,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cS:safe 35075374555 34892858880 2 241 48:=Z 35075374555 34892858880 2 241 [(171937669155455,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(84757206374303,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(509694625696895,0),(3,0),(5,0),(95,0),(3,0),(210593326966031,0),(275834185989431,0),(3,0),(7,0),(17,0),(3,0),(514335829350839,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(309986215248719,0),(3,0),(289546491490535,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(535893159336023,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cU:safe 35075374555 34892858880 2 337 24:=Z 35075374555 34892858880 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(754620337464335,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(100110001922423,0),(3,0),(194034326677151,0)] (by decide)
private lemma wf:a4 35075374555 34892858880 2:=block (n:=168) (join (join ko cP) (join cS cU)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kr:safe 35075374555 34892858880 3 49 48:=Z 35075374555 34892858880 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cV:safe 35075374555 34892858880 3 145 48:=Z 35075374555 34892858880 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7284871327248863,0),(3,0),(30580360008891787,0),(4302915574583609,0),(3,0),(7,0),(5,0),(3,0),(11,0),(48014949657175613,0),(3,0),(5,0),(7,0),(3,0),(13,0),(63647755220338433,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cY:safe 35075374555 34892858880 3 241 36:=Z 35075374555 34892858880 3 241 [(14063017055447663,0),(3,0),(5,0),(13,0),(3,0),(65853785123654581,0),(11,0),(3,0),(215,0),(7,0),(3,0),(88773595289653753,0),(5,0),(3,0),(86513884632582499,0),(107708718756776849,0),(3,0),(5,0),(91177256885014907,0),(3,0),(3055,0),(119805429527117333,0),(3,0),(7,0),(17,0),(3,0),(119373715998549163,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0)] (by decide)
private lemma wg:a4 35075374555 34892858880 3:=block (n:=132) (join kr (join cV cY)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ku:safe 35075374555 34892858880 4 49 25:=Z 35075374555 34892858880 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma wh:a4 35075374555 34892858880 4:=block (n:=25) ku (by decide)
private lemma wj:a4 35075374555 34892858880 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma wk:a4 35075374555 34892858880 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uQ:O 35075374555 34892858880 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact we
 ·exact wf
 ·exact wg
 ·exact wh
 ·exact wj
 ·exact wk
private lemma GG:O 15878395 15459840 [47]:=branch (o uP (o uQ (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 5626363303487 (by decide)) (o (fun _=>quick 405792160324849 (by decide)) (F (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kx:safe 32090236295 31925975040 1 49 48:=Z 32090236295 31925975040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d0:safe 32090236295 31925975040 1 145 48:=Z 32090236295 31925975040 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(842120161271,0),(297621125461,0),(3,0),(7,0),(5,0),(3,0),(11,0),(880963659457,0),(3,0),(5,0),(7,0),(3,0),(13,0),(957367333453,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(519247637021,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d4:safe 32090236295 31925975040 1 241 48:=Z 32090236295 31925975040 1 241 [(268114973251,0),(3,0),(5,0),(13,0),(3,0),(349115344073,0),(11,0),(3,0),(215,0),(7,0),(3,0),(52334659733,0),(5,0),(3,0),(934175724191,0),(1439227996093,0),(3,0),(5,0),(1620585866119,0),(3,0),(235,0),(36091332457,0),(3,0),(7,0),(17,0),(3,0),(1415717896151,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(14634242209,0),(3,0),(65,0),(757688332459,0),(3,0),(443330211983,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(685504002649,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d6:safe 32090236295 31925975040 1 337 27:=Z 32090236295 31925975040 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(229565498537,0),(230079505711,0),(3,0),(1296097161971,0),(5,0),(3,0),(1461935999861,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(2165481779047,0),(3,0),(13,0),(95,0),(3,0),(355230470765,0),(5,0),(3,0),(65,0)] (by decide)
private lemma wl:a4 32090236295 31925975040 1:=block (n:=171) (join (join kx d0) (join d4 d6)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kA:safe 32090236295 31925975040 2 49 48:=Z 32090236295 31925975040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d7:safe 32090236295 31925975040 2 145 48:=Z 32090236295 31925975040 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(95,0),(48124143446275,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(240941122704979,0),(3,0),(137171054861179,0),(185959538655691,0),(3,0),(83613085222627,0),(5,0),(3,0),(95,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma db:safe 32090236295 31925975040 2 241 48:=Z 32090236295 31925975040 2 241 [(3490634829427,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(371528719461139,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(29395444523635,0),(3,0),(5,0),(95,0),(3,0),(360180108197827,0),(215905659465163,0),(3,0),(7,0),(17,0),(3,0),(207109830472267,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(197475082343683,0),(3,0),(587210277936571,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(311125771206763,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dd:safe 32090236295 31925975040 2 337 27:=Z 32090236295 31925975040 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(36567210675907,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(471542016621835,0),(3,0),(869636662805011,0),(5,0),(3,0),(231358982537995,0)] (by decide)
private lemma wm:a4 32090236295 31925975040 2:=block (n:=171) (join (join kA d7) (join db dd)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kD:safe 32090236295 31925975040 3 49 48:=Z 32090236295 31925975040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma de:safe 32090236295 31925975040 3 145 48:=Z 32090236295 31925975040 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(83736406189583,0),(44970495911193061,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35184448284365593,0),(3,0),(5,0),(7,0),(3,0),(13,0),(37580432249197837,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma di:safe 32090236295 31925975040 3 241 40:=Z 32090236295 31925975040 3 241 [(18286622819990947,0),(3,0),(5,0),(13,0),(3,0),(27074215880333873,0),(11,0),(3,0),(215,0),(7,0),(3,0),(98485770694284197,0),(5,0),(3,0),(5598988064118791,0),(112599218792181853,0),(3,0),(5,0),(70941845922146623,0),(3,0),(3055,0),(19905067356965137,0),(3,0),(7,0),(17,0),(3,0),(113996755268465327,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(100493636698915867,0),(3,0),(65,0),(11,0)] (by decide)
private lemma wn:a4 32090236295 31925975040 3:=block (n:=136) (join kD (join de di)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kG:safe 32090236295 31925975040 4 49 26:=Z 32090236295 31925975040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma wo:a4 32090236295 31925975040 4:=block (n:=26) kG (by decide)
private lemma wq:a4 32090236295 31925975040 5:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma wr:a4 32090236295 31925975040 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uR:O 32090236295 31925975040 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact wl
 ·exact wm
 ·exact wn
 ·exact wo
 ·exact wq
 ·exact wr
private lemma GH:O 682770985 665124480 [47]:=branch (o uR (o (fun _=>quick 187809841373 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 141928626724541 (by decide)) (F (by decide))))))
private lemma GI:O 29359152355 28600704000 [47]:=branch (o (fun _=>quick 8733644473 (by decide)) (o (fun _=>quick 4575446526359 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma GJ:O 1262443551265 1229830623360 [47]:=branch (o (fun _=>quick 2855070006955 (by decide)) (o (fun _=>quick 219504395952197 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma GK:O 54285072704395 52882717155840 [47]:=branch (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide))))
private lemma GM:O 2334258126288985 2273956838052480 [47]:=branch (o (fun _=>quick 5075980302852355 (by decide)) (F (by decide)))
private lemma N8:O 369265 351360 [43,47]:=branch (o GG (o GH (o GI (o GJ (o GK (o GM (o (branch (F (by decide))) (F (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kJ:safe 17164544995 17098583040 1 49 48:=Z 17164544995 17098583040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dk:safe 17164544995 17098583040 1 145 48:=Z 17164544995 17098583040 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dr:safe 17164544995 17098583040 1 241 48:=Z 17164544995 17098583040 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(692623703185,0),(5,0),(3,0),(223941626131,0),(333587446169,0),(3,0),(5,0),(859516531931,0),(3,0),(235,0),(204114567509,0),(3,0),(7,0),(17,0),(3,0),(40121349355,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(966338191661,0),(3,0),(65,0),(614932585391,0),(3,0),(816584977987,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(941109954437,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dv:safe 17164544995 17098583040 1 337 48:=Z 17164544995 17098583040 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(118966537621,0),(823432305251,0),(3,0),(1132513087831,0),(5,0),(3,0),(1229150757361,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(1028514899771,0),(3,0),(13,0),(95,0),(3,0),(824906912905,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(568599654803,0),(3,0),(40930696711,0),(13,0),(3,0),(11,0),(551549133071,0),(3,0),(7,0),(5,0),(3,0),(682438170781,0),(1204354184555,0),(3,0),(5,0),(7,0),(3,0),(892994975545,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dw:safe 17164544995 17098583040 1 433 44:=Z 17164544995 17098583040 1 433 [(437135990567,0),(3,0),(19,0),(1179962557121,0),(3,0),(1277504087029,0),(5,0),(3,0),(1359779719351,0),(11,0),(3,0),(5,0),(467906890943,0),(3,0),(947399340499,0),(156845942873,0),(3,0),(65,0),(7,0),(3,0),(11,0),(5,0),(3,0),(339512761321,0),(13,0),(3,0),(5,0),(854462762609,0),(3,0),(189300340261,0),(17,0),(3,0),(7,0),(1318102571501,0),(3,0),(1568443719937,0),(5,0),(3,0),(91946583811,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma ws:a4 17164544995 17098583040 1:=block (n:=236) (join (join kJ dk) (join dr (join dv dw))) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kM:safe 17164544995 17098583040 2 49 48:=Z 17164544995 17098583040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dA:safe 17164544995 17098583040 2 145 48:=Z 17164544995 17098583040 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dD:safe 17164544995 17098583040 2 241 48:=Z 17164544995 17098583040 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(174320994808535,0),(3,0),(5,0),(95,0),(3,0),(35397077148647,0),(165914314392143,0),(3,0),(7,0),(17,0),(3,0),(220909418025167,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(138720605573159,0),(3,0),(215293521184127,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(211835411502191,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dF:safe 17164544995 17098583040 2 337 48:=Z 17164544995 17098583040 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(162947347670759,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(217583360157839,0),(3,0),(89512503859703,0),(5,0),(3,0),(804000877199,0),(17,0),(3,0),(5,0),(65966749169567,0),(3,0),(252391783174679,0),(13,0),(3,0),(11,0),(71072131509479,0),(3,0),(7,0),(5,0),(3,0),(65,0),(207890454996431,0),(3,0),(5,0),(7,0),(3,0),(419336783445911,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dG:safe 17164544995 17098583040 2 433 44:=Z 17164544995 17098583040 2 433 [(79041077467223,0),(3,0),(19,0),(236345643507527,0),(3,0),(154846655957519,0),(5,0),(3,0),(426598021558391,0),(11,0),(3,0),(5,0),(179227735239239,0),(3,0),(445690946269727,0),(95,0),(3,0),(95,0),(7,0),(3,0),(11,0),(5,0),(3,0),(215,0),(13,0),(3,0),(5,0),(379205562358247,0),(3,0),(659813204717615,0),(17,0),(3,0),(7,0),(462670109201567,0),(3,0),(65,0),(5,0),(3,0),(215,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma wu:a4 17164544995 17098583040 2:=block (n:=236) (join (join kM dA) (join dD (join dF dG))) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kP:safe 17164544995 17098583040 3 49 48:=Z 17164544995 17098583040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dH:safe 17164544995 17098583040 3 145 48:=Z 17164544995 17098583040 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dK:safe 17164544995 17098583040 3 241 48:=Z 17164544995 17098583040 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(53660281593338977,0),(5,0),(3,0),(33055307748284251,0),(49043944743913913,0),(3,0),(5,0),(72879725630189363,0),(3,0),(3055,0),(39062934119702237,0),(3,0),(7,0),(17,0),(3,0),(65288256631835107,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(31668112083474527,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(26723214678762221,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dM:safe 17164544995 17098583040 3 337 19:=Z 17164544995 17098583040 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(53513639752110493,0),(16312585839579851,0),(3,0),(136528349736748567,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(72459056986639187,0)] (by decide)
private lemma wv:a4 17164544995 17098583040 3:=block (n:=163) (join (join kP dH) (join dK dM)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kS:safe 17164544995 17098583040 4 49 33:=Z 17164544995 17098583040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma ww:a4 17164544995 17098583040 4:=block (n:=33) kS (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kV:safe 17164544995 17098583040 5 49 2:=Z 17164544995 17098583040 5 49 [(7,0),(3,0)] (by decide)
private lemma wx:a4 17164544995 17098583040 5:=block (n:=2) kV (by decide)
private lemma wy:a4 17164544995 17098583040 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uS:O 17164544995 17098583040 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact ws
 ·exact wu
 ·exact wv
 ·exact ww
 ·exact wx
 ·exact wy
private lemma GN:O 365203085 356220480 [47]:=branch (o uS (o (fun _=>quick 61121254969 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 258431572876249 (by decide)) (o (fun _=>quick 11500078335146039 (by decide)) (F (by decide)))))))
private lemma GO:O 15703732655 15325576560 [47]:=branch (o (fun _=>quick 62703714917 (by decide)) (o (fun _=>quick 951845944411 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 7390615846917355 (by decide)) (F (by decide))))))
private lemma GP:O 675260504165 659007888000 [47]:=branch (o (fun _=>quick 3872168939951 (by decide)) (o (fun _=>quick 271924542517633 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma GQ:O 29036201679095 28337347279920 [47]:=branch (o (fun _=>quick 208660630483085 (by decide)) (o (fun _=>quick 2890869723369619 (by decide)) (F (by decide))))
private lemma GR:O 1248556672201085 1218505941132480 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma N9:O 8493095 8095920 [43,47]:=branch (o GN (o GO (o GP (o GQ (o GR (o (branch (F (by decide))) (F (by decide))))))))
private lemma GS:O 8399670955 8193715200 [47]:=branch (o (fun _=>quick 19163937313 (by decide)) (o (fun _=>quick 643143683759 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 4919636748881231 (by decide)) (F (by decide))))))
private lemma GT:O 361185851065 352515974400 [47]:=branch (o (fun _=>quick 2845040282851 (by decide)) (o (fun _=>quick 140973918317453 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma GU:O 15530991595795 15158373120000 [47]:=branch (o (fun _=>quick 120969770410537 (by decide)) (o (fun _=>quick 1693022694501671 (by decide)) (F (by decide))))
private lemma GV:O 667832638619185 651810230380800 [47]:=branch (o (fun _=>quick 1609734187256059 (by decide)) (F (by decide)))
private lemma Na:O 195341185 186220800 [43,47]:=branch (o GS (o GT (o GU (o GV (o (branch (F (by decide))) (F (by decide)))))))
private lemma GW:O 193192431965 188456093760 [47]:=branch (o (fun _=>quick 1056078336647 (by decide)) (o (fun _=>quick 35372823237097 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma GX:O 8307274574495 8107895124720 [47]:=branch (o (fun _=>quick 73282902059285 (by decide)) (o (fun _=>quick 818421019077307 (by decide)) (F (by decide))))
private lemma GY:O 357212806703285 348643773456000 [47]:=branch (o (fun _=>quick 280872353296319 (by decide)) (F (by decide)))
private lemma Nb:O 4492847255 4283093040 [43,47]:=branch (o GW (o GX (o GY (o (branch (F (by decide))) (F (by decide))))))
private lemma GZ:O 4443425935195 4334490800640 [47]:=branch (o (fun _=>quick 845 (by decide)) (o (fun _=>quick 845 (by decide)) (F (by decide))))
private lemma H0:O 191067315213385 186481615582080 [47]:=branch (o (fun _=>quick 845 (by decide)) (F (by decide)))
private lemma Nc:O 103335486865 98511154560 [43,47]:=branch (o GZ (o H0 (o (branch (F (by decide))) (F (by decide)))))
private lemma H4:O 102198796509485 99693289058880 [47]:=branch (o (fun _=>quick 593164184915735 (by decide)) (F (by decide)))
private lemma Nd:O 2376716197895 2265756569520 [43,47]:=branch (o H4 (o (branch (F (by decide))) (F (by decide))))
private lemma H5:O 2350572319718155 2292945648998400 [47]:=branch (o (fun _=>quick 11915951663830273 (by decide)) (F (by decide)))
private lemma Ne9:O 54664472551585 52112401113600 [43,47]:=branch (o H5 (o (branch (F (by decide))) (F (by decide))))
private lemma Nf:O 1257282868686455 1198585225627440 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Ng:O 28917505979788465 27567460189445760 [43,47]:=branch (F (by decide))
private lemma Rb:O 16055 14640 [23,43,47]:=branch (o N8 (o N9 (o Na (o Nb (o Nc (o Nd (o Ne9 (o Nf (o Ng (F (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kW:safe 14179406735 14136477696 1 49 48:=Z 14179406735 14136477696 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dN:safe 14179406735 14136477696 1 145 48:=Z 14179406735 14136477696 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dQ:safe 14179406735 14136477696 1 241 48:=Z 14179406735 14136477696 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(2858627742625,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dT:safe 14179406735 14136477696 1 337 48:=Z 14179406735 14136477696 1 337 [(169,0),(3,0),(11,0),(7,0),(3,0),(3438285963377,0),(578081932327,0),(3,0),(4926287399435,0),(5,0),(3,0),(168756902813,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0),(1157888609311,0),(3,0),(13,0),(95,0),(3,0),(4559018894933,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(88936287127,0),(3,0),(2394445443323,0),(13,0),(3,0),(11,0),(81557144419,0),(3,0),(7,0),(5,0),(3,0),(189126202073,0),(5006986983055,0),(3,0),(5,0),(7,0),(3,0),(5269843749701,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dV:safe 14179406735 14136477696 1 433 48:=Z 14179406735 14136477696 1 433 [(2665350632347,0),(3,0),(19,0),(474445665325,0),(3,0),(3273332717393,0),(5,0),(3,0),(308912926187,0),(11,0),(3,0),(5,0),(4755598671187,0),(3,0),(3913309159127,0),(1457664153061,0),(3,0),(13,0),(7,0),(3,0),(11,0),(5,0),(3,0),(916941851189,0),(13,0),(3,0),(5,0),(4517798563357,0),(3,0),(4338765174209,0),(17,0),(3,0),(7,0),(764379210217,0),(3,0),(308631377261,0),(5,0),(3,0),(62867917895,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2398578527891,0),(4966353582433,0),(3,0),(17,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dW:safe 14179406735 14136477696 1 529 48:=Z 14179406735 14136477696 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(589071234535,0),(3,0),(5,0),(2068671441241,0),(3,0),(19,0),(7,0),(3,0),(2027928004535,0),(13,0),(3,0),(47,0),(5,0),(3,0),(95,0),(13,0),(3,0),(5,0),(1278300944491,0),(3,0),(7,0),(11,0),(3,0),(3199747922081,0),(19,0),(3,0),(2469512280251,0),(5,0),(3,0),(1094612509517,0),(43,0),(3,0),(5,0),(19,0),(3,0),(13,0),(4877560581199,0),(3,0),(3814686831731,0),(333831689281,0),(3,0),(7,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dX:safe 14179406735 14136477696 1 625 18:=Z 14179406735 14136477696 1 625 [(5,0),(3,0),(17,0),(1862825523181,0),(3,0),(5,0),(7,0),(3,0),(2137312611755,0),(23,0),(3,0),(8801008994621,0),(11,0),(3,0),(737816565911,0),(5,0),(3,0),(1124946810377,0)] (by decide)
private lemma wz:a4 14179406735 14136477696 1:=block (n:=306) (join (join kW (join dN dQ)) (join (join dT dV) (join dW dX))) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kZ:safe 14179406735 14136477696 2 49 48:=Z 14179406735 14136477696 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dY:safe 14179406735 14136477696 2 145 48:=Z 14179406735 14136477696 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma e8:safe 14179406735 14136477696 2 241 48:=Z 14179406735 14136477696 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(828380988663619,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eb:safe 14179406735 14136477696 2 337 48:=Z 14179406735 14136477696 2 337 [(43,0),(3,0),(11,0),(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(1329239291974747,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0),(13,0),(3,0),(13,0),(1534300338127075,0),(3,0),(990418956575275,0),(5,0),(3,0),(495241309277923,0),(17,0),(3,0),(5,0),(2048978547515059,0),(3,0),(702070904189899,0),(13,0),(3,0),(11,0),(1190866101594715,0),(3,0),(7,0),(5,0),(3,0),(13,0),(1840314341361955,0),(3,0),(5,0),(7,0),(3,0),(1200764380119883,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ed:safe 14179406735 14136477696 2 433 48:=Z 14179406735 14136477696 2 433 [(610003983020299,0),(3,0),(19,0),(529779654474043,0),(3,0),(2102664464831587,0),(5,0),(3,0),(646747628061355,0),(11,0),(3,0),(5,0),(1795034174465083,0),(3,0),(1958632376618803,0),(19,0),(3,0),(19,0),(7,0),(3,0),(11,0),(5,0),(3,0),(43,0),(13,0),(3,0),(5,0),(2962093982777179,0),(3,0),(2517696137771011,0),(17,0),(3,0),(7,0),(1283449990483891,0),(3,0),(13,0),(5,0),(3,0),(43,0),(7,0),(3,0),(5,0),(11,0),(3,0),(2582490917196475,0),(13,0),(3,0),(17,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ee:safe 14179406735 14136477696 2 529 48:=Z 14179406735 14136477696 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(3931793427228883,0),(3,0),(5,0),(2553681566922835,0),(3,0),(19,0),(7,0),(3,0),(4116244105432051,0),(13,0),(3,0),(1026340149100339,0),(5,0),(3,0),(262106667808411,0),(2694071313959779,0),(3,0),(5,0),(19,0),(3,0),(7,0),(11,0),(3,0),(567936347270467,0),(19,0),(3,0),(573416149492555,0),(5,0),(3,0),(3775615832686843,0),(13,0),(3,0),(5,0),(13,0),(3,0),(13,0),(4691672332592803,0),(3,0),(3813732854828155,0),(19,0),(3,0),(7,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ef:safe 14179406735 14136477696 2 625 18:=Z 14179406735 14136477696 2 625 [(5,0),(3,0),(17,0),(3297234014127547,0),(3,0),(5,0),(7,0),(3,0),(1375387672607275,0),(1916799882309523,0),(3,0),(1435600858041115,0),(11,0),(3,0),(61009,0),(5,0),(3,0),(13,0)] (by decide)
private lemma wA:a4 14179406735 14136477696 2:=block (n:=306) (join (join kZ (join dY e8)) (join (join eb ed) (join ee ef))) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l2:safe 14179406735 14136477696 3 49 48:=Z 14179406735 14136477696 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eg:safe 14179406735 14136477696 3 145 48:=Z 14179406735 14136477696 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ej:safe 14179406735 14136477696 3 241 48:=Z 14179406735 14136477696 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(438492651498022633,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eo:safe 14179406735 14136477696 3 337 28:=Z 14179406735 14136477696 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(76134733326067673,0),(112190571934836847,0),(3,0),(5711793114935243,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(59400451576396375,0),(3,0),(13,0),(95,0),(3,0),(67375995392124245,0),(5,0),(3,0),(65,0),(17,0)] (by decide)
private lemma wB:a4 14179406735 14136477696 3:=block (n:=172) (join (join l2 eg) (join ej eo)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l5:safe 14179406735 14136477696 4 49 35:=Z 14179406735 14136477696 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma wC:a4 14179406735 14136477696 4:=block (n:=35) l5 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l8:safe 14179406735 14136477696 5 49 3:=Z 14179406735 14136477696 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma wD:a4 14179406735 14136477696 5:=block (n:=3) l8 (by decide)
private lemma wE:a4 14179406735 14136477696 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uT:O 14179406735 14136477696 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact wz
 ·exact wA
 ·exact wB
 ·exact wC
 ·exact wD
 ·exact wE
private lemma H6:O 301689505 294509952 [47]:=branch (o uT (o (fun _=>quick 68785566533 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 1077374670610853 (by decide)) (o (fun _=>quick 53256218406106987 (by decide)) (F (by decide)))))))
private lemma H7:O 12972648715 12670621344 [47]:=branch (o (fun _=>quick 575461990657 (by decide)) (o (fun _=>quick 25609055688527 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 41075390625203375 (by decide)) (F (by decide))))))
private lemma H8:O 557823894745 544843411200 [47]:=branch (o (fun _=>quick 4467949842307 (by decide)) (o (fun _=>quick 23683304743661 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma H9:O 23986427474035 23428273375008 [47]:=branch (o (fun _=>quick 388207138061833 (by decide)) (o (fun _=>quick 8126904161634407 (by decide)) (F (by decide))))
private lemma Ha:O 1031416381383505 1007415761818752 [47]:=branch (o (fun _=>quick 13 (by decide)) (F (by decide)))
private lemma Nh:O 7016035 6693408 [43,47]:=branch (o H6 (o H7 (o H8 (o H9 (o Ha (o (branch (F (by decide))) (F (by decide))))))))
private lemma Hb:O 6938858615 6786000144 [47]:=branch (o (fun _=>quick 43796083469 (by decide)) (o (fun _=>quick 13753555229779 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 3177739634225683 (by decide)) (F (by decide))))))
private lemma Hc:O 298370920445 291952233468 [47]:=branch (o (fun _=>quick 4411258657895 (by decide)) (o (fun _=>quick 110737541301913 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Hd:O 12829949579135 12554100266400 [47]:=branch (o (fun _=>quick 33434444540789 (by decide)) (o (fun _=>quick 1431237741090907 (by decide)) (F (by decide))))
private lemma He:O 551687831902805 539826465682476 [47]:=branch (o (fun _=>quick 17954787011824031 (by decide)) (F (by decide)))
private lemma Ni:O 161368805 154227276 [43,47]:=branch (o Hb (o Hc (o Hd (o He (o (branch (F (by decide))) (F (by decide)))))))
private lemma Hf:O 159593748145 156090274560 [47]:=branch (o (fun _=>quick 245681589115 (by decide)) (o (fun _=>quick 61976387337845 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Hg:O 6862531170235 6715429312320 [47]:=branch (o (fun _=>quick 11664766033393 (by decide)) (o (fun _=>quick 581947246432991 (by decide)) (F (by decide))))
private lemma Hh:O 295088840320105 288767007936000 [47]:=branch (o (fun _=>quick 2510083296343123 (by decide)) (F (by decide)))
private lemma Nj:O 3711482515 3547506240 [43,47]:=branch (o Hf (o Hg (o Hh (o (branch (F (by decide))) (F (by decide))))))
private lemma Hi:O 3670656207335 3590088586128 [47]:=branch (o (fun _=>quick 160572564993341 (by decide)) (o (fun _=>quick 1307000518635187 (by decide)) (F (by decide))))
private lemma Hj:O 157838216915405 154455402125916 [47]:=branch (o (fun _=>quick 6130353243612599 (by decide)) (F (by decide)))
private lemma Nk:O 85364097845 81592922412 [43,47]:=branch (o Hi (o Hj (o (branch (F (by decide))) (F (by decide)))))
private lemma Hk:O 84425092768705 82572049752192 [47]:=branch (o (fun _=>quick 169 (by decide)) (F (by decide)))
private lemma Nl:O 1963374250435 1876637494368 [43,47]:=branch (o Hk (o (branch (F (by decide))) (F (by decide))))
private lemma Hl:O 1941777133680215 1899157156571664 [47]:=branch (o (fun _=>quick 78371255113137773 (by decide)) (F (by decide)))
private lemma Nm:O 45157607760005 43162662649356 [43,47]:=branch (o Hl (o (branch (F (by decide))) (F (by decide))))
private lemma Nn:O 1038624978480115 992741241214080 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma No:O 23888374505042645 22833048548202732 [43,47]:=branch (F (by decide))
private lemma Rc:O 305045 278892 [23,43,47]:=branch (o Nh (o Ni (o Nj (o Nk (o Nl (o Nm (o Nn (o No (F (by decide))))))))))
private lemma Hm:O 5732100595 5596462080 [47]:=branch (o (fun _=>quick 37247030665 (by decide)) (o (fun _=>quick 1375736056775 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 173945248246631 (by decide)) (F (by decide))))))
private lemma Hn:O 246480325585 240775061760 [47]:=branch (o (fun _=>quick 2061367595803 (by decide)) (o (fun _=>quick 16975980887765 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Ho:O 10598654000155 10353454848000 [47]:=branch (o (fun _=>quick 67390571638993 (by decide)) (o (fun _=>quick 3299163411429119 (by decide)) (F (by decide))))
private lemma Hp:O 455742122006665 445198685656320 [47]:=branch (o (fun _=>quick 1966930191775987 (by decide)) (F (by decide)))
private lemma Np:O 133304665 127192320 [43,47]:=branch (o Hm (o Hn (o Ho (o Hp (o (branch (F (by decide))) (F (by decide)))))))
private lemma Hq:O 131838313685 128951813760 [47]:=branch (o (fun _=>quick 476880728927 (by decide)) (o (fun _=>quick 28599037874641 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Hr:O 5669047488455 5547858714720 [47]:=branch (o (fun _=>quick 33438017579933 (by decide)) (o (fun _=>quick 1708011848841427 (by decide)) (F (by decide))))
private lemma Hs:O 243769042003565 238560855456000 [47]:=branch (o (fun _=>quick 1095174496296791 (by decide)) (F (by decide)))
private lemma Nq:O 3066007295 2930723040 [43,47]:=branch (o Hq (o Hr (o Hs (o (branch (F (by decide))) (F (by decide))))))
private lemma Ht:O 3032281214755 2966124902400 [47]:=branch (o (fun _=>quick 13021169361913 (by decide)) (o (fun _=>quick 1164285432323159 (by decide)) (F (by decide))))
private lemma Hu:O 130388092234465 127610782732800 [47]:=branch (o (fun _=>quick 1090427088787051 (by decide)) (F (by decide)))
private lemma Nr:O 70518167785 67411929600 [43,47]:=branch (o Ht (o Hu (o (branch (F (by decide))) (F (by decide)))))
private lemma Hv:O 69742467939365 68221105941120 [47]:=branch (o (fun _=>quick 214388071898735 (by decide)) (F (by decide)))
private lemma Ns:O 1621917859055 1550479680480 [43,47]:=branch (o Hv (o (branch (F (by decide))) (o (branch (F (by decide))) (F (by decide)))))
private lemma Hw:O 1604076762605395 1569085669831680 [47]:=branch (o (fun _=>quick 845 (by decide)) (F (by decide)))
private lemma Nt:O 37304110758265 35661037950720 [43,47]:=branch (o Hw (o (branch (F (by decide))) (F (by decide))))
private lemma Nu:O 857994547440095 820203878166240 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Nv:O 19733874591122185 18864689203123200 [43,47]:=branch (F (by decide))
private lemma Rd:O 5795855 5299680 [23,43,47]:=branch (o Np (o Nq (o Nr (o Ns (o Nt (o Nu (o Nv (F (by decide)))))))))
private lemma Hx:O 108909911305 106333552512 [47]:=branch (o (fun _=>quick 82029973363 (by decide)) (o (fun _=>quick 24420001324157 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Hy:O 4683126186115 4574759429664 [47]:=branch (o (fun _=>quick 14367053562841 (by decide)) (o (fun _=>quick 5165403748695383 (by decide)) (F (by decide))))
private lemma Hz:O 201374426002945 196717072147200 [47]:=branch (o (fun _=>quick 1686559453700107 (by decide)) (F (by decide)))
private lemma Nw:O 2532788635 2416671648 [43,47]:=branch (o Hx (o Hy (o Hz (o (branch (F (by decide))) (F (by decide))))))
private lemma HA:O 2504927960015 2450102272464 [47]:=branch (o (fun _=>quick 75075054594053 (by decide)) (o (fun _=>quick 2340141765900619 (by decide)) (F (by decide))))
private lemma HB:O 107711902280645 105410081858508 [47]:=branch (o (fun _=>quick 4984725601829711 (by decide)) (F (by decide)))
private lemma Nx:O 58254138605 55684142556 [43,47]:=branch (o HA (o HB (o (branch (F (by decide))) (F (by decide)))))
private lemma HC:O 57613343080345 56356782831360 [47]:=branch (o (fun _=>quick 448709253875011 (by decide)) (o (fun _=>quick 15557064400039469 (by decide)) (F (by decide))))
private lemma HD:O 2477373752454835 2424622497721920 [47]:=branch (o (fun _=>quick 3768729543337801 (by decide)) (F (by decide)))
private lemma Ny:O 1339845187915 1280835973440 [43,47]:=branch (o HC (o HD (o (branch (F (by decide))) (F (by decide)))))
private lemma HE:O 1325106890847935 1296210435685968 [47]:=branch (o (fun _=>quick 1438534979465141 (by decide)) (F (by decide)))
private lemma Nz:O 30816439322045 29459328083772 [43,47]:=branch (o HE (o (branch (F (by decide))) (F (by decide))))
private lemma NA:O 708778104407035 677564646621408 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NB:O 16301896401361805 15583986972987036 [43,47]:=branch (F (by decide))
private lemma Re:O 110121245 100694652 [23,43,47]:=branch (o Nw (o Nx (o Ny (o Nz (o NA (o NB (F (by decide))))))))
private lemma HF:O 2069288314795 2020338270720 [47]:=branch (o (fun _=>quick 9446113586977 (by decide)) (o (fun _=>quick 395766020178863 (by decide)) (F (by decide))))
private lemma HG:O 88979397536185 86920462419840 [47]:=branch (o (fun _=>quick 95545472812003 (by decide)) (F (by decide)))
private lemma NC:O 48122984065 45916778880 [43,47]:=branch (o HF (o HG (o (branch (F (by decide))) (F (by decide)))))
private lemma HH:O 47593631240285 46551960987840 [47]:=branch (o (fun _=>quick 97703164445063 (by decide)) (o (fun _=>quick 20781289428096553 (by decide)) (F (by decide))))
private lemma HI:O 2046526143332255 2002792321590480 [47]:=branch (o (fun _=>quick 13075480038719765 (by decide)) (F (by decide)))
private lemma ND:O 1106828633495 1057999113360 [43,47]:=branch (o HH (o HI (o (branch (F (by decide))) (F (by decide)))))
private lemma HJ:O 1094653518526555 1070779283481600 [47]:=branch (o (fun _=>quick 1401865274878993 (by decide)) (F (by decide)))
private lemma NE:O 25457058570385 24335892806400 [43,47]:=branch (o HJ (o (branch (F (by decide))) (F (by decide))))
private lemma NF:O 585512347118855 559727447746320 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NG:O 13466783983733665 12873733211364480 [43,47]:=branch (F (by decide))
private lemma Rf:O 2092303655 1913199120 [23,43,47]:=branch (o NC (o ND (o NE (o NF (o NG (F (by decide)))))))
private lemma HK:O 39316477981105 38386427916672 [47]:=branch (o (fun _=>quick 995821398291067 (by decide)) (o (fun _=>quick 65560704595735157 (by decide)) (F (by decide))))
private lemma HL:O 1690608553187515 1651488819233184 [47]:=branch (o (fun _=>quick 50290064261193457 (by decide)) (F (by decide)))
private lemma NH:O 914336697235 872418816288 [43,47]:=branch (o HK (o HL (o (branch (F (by decide))) (F (by decide)))))
private lemma HM:O 904278993565415 884487276579984 [47]:=branch (o (fun _=>quick 16445984128841021 (by decide)) (F (by decide)))
private lemma NI:O 21029744036405 20101983558636 [43,47]:=branch (o HM (o (branch (F (by decide))) (F (by decide))))
private lemma NJ:O 483684112837315 462381972632640 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NK:O 11124734595258245 10634821721334732 [43,47]:=branch (F (by decide))
private lemma Rg:O 39753769445 36350784012 [23,43,47]:=branch (o NH (o NI (o NJ (o NK (F (by decide))))))
private lemma HN:O 747013081640995 729342131189760 [47]:=branch (o (fun _=>quick 5829244565893369 (by decide)) (F (by decide)))
private lemma NL:O 17372397247465 16575957527040 [43,47]:=branch (o HN (o (branch (F (by decide))) (F (by decide))))
private lemma NM:O 399565136691695 381937688018880 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NN:O 9189998143908985 8785257489331200 [43,47]:=branch (F (by decide))
private lemma Rh:O 755321619455 690664896960 [23,43,47]:=branch (o NL (o NM (o NN (F (by decide)))))
private lemma NO:O 330075547701835 314943193031328 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NP:O 7591737597142205 7256816072763516 [43,47]:=branch (F (by decide))
private lemma Ri:O 14351110769645 13122633042972 [23,43,47]:=branch (o NO (o NP (F (by decide))))
private lemma NQ:O 6271435406334865 5983920667612800 [43,47]:=branch (F (by decide))
private lemma Rj:O 272671104623255 249330027817200 [23,43,47]:=branch (o NQ (F (by decide)))
private lemma Ke:O 119157272720362435 113694492684660768 [43,47]:=branch (F (by decide))
private lemma QH:O 5180750987841845 4737270528527532 [23,43,47]:=branch (o Ke (F (by decide)))
private lemma QI:O 98434268768995055 90008140042023840 [23,43,47]:=branch (F (by decide))
private lemma Sm:O 845 732 [19,23,43,47]:=branch (o Rb (o Rc (o Rd (o Re (o Rf (o Rg (o Rh (o Ri (o Rj (o QH (o QI (F (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l9:safe 9701699345 9650995200 1 49 48:=Z 9701699345 9650995200 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma er:safe 9701699345 9650995200 1 145 48:=Z 9701699345 9650995200 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(252054453899,0),(112528372213,0),(3,0),(116808168497,0),(188458007971,0),(3,0),(7,0),(5,0),(3,0),(11,0),(350268708439,0),(3,0),(5,0),(7,0),(3,0),(13,0),(55791207403,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(73894131611,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ev:safe 9701699345 9650995200 1 241 48:=Z 9701699345 9650995200 1 241 [(172834321669,0),(3,0),(5,0),(13,0),(3,0),(288789127439,0),(11,0),(3,0),(215,0),(7,0),(3,0),(202778614883,0),(5,0),(3,0),(327198708041,0),(96507650299,0),(3,0),(5,0),(39173123617,0),(3,0),(235,0),(131592355183,0),(3,0),(7,0),(17,0),(3,0),(395695262033,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(183121672567,0),(3,0),(65,0),(39860009053,0),(3,0),(300268806617,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(318218543359,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ex:safe 9701699345 9650995200 1 337 23:=Z 9701699345 9650995200 1 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(206357061167,0),(74827992121,0),(3,0),(405635302613,0),(5,0),(3,0),(585348595331,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(219140603713,0),(3,0),(13,0),(95,0),(3,0)] (by decide)
private lemma wF:a4 9701699345 9650995200 1:=block (n:=167) (join (join l9 er) (join ev ex)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ld:safe 9701699345 9650995200 2 49 48:=Z 9701699345 9650995200 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ey:safe 9701699345 9650995200 2 145 48:=Z 9701699345 9650995200 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(17336320690741,0),(3,0),(95,0),(69376209418309,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(53347368231541,0),(3,0),(28933521139981,0),(91716768557629,0),(3,0),(6187620765541,0),(5,0),(3,0),(95,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eB:safe 9701699345 9650995200 2 241 48:=Z 9701699345 9650995200 2 241 [(33619282163029,0),(3,0),(5,0),(13,0),(3,0),(215,0),(11,0),(3,0),(120249527320501,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(63776461457749,0),(3,0),(5,0),(95,0),(3,0),(74655213263749,0),(30340568010301,0),(3,0),(7,0),(17,0),(3,0),(105843070442941,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(1595711276101,0),(3,0),(110542344139981,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(160624795402909,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eD:safe 9701699345 9650995200 2 337 23:=Z 9701699345 9650995200 2 337 [(215,0),(3,0),(11,0),(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(150474216201349,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(98278817350909,0),(3,0)] (by decide)
private lemma wG:a4 9701699345 9650995200 2:=block (n:=167) (join (join ld ey) (join eB eD)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lh:safe 9701699345 9650995200 3 49 48:=Z 9701699345 9650995200 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eE:safe 9701699345 9650995200 3 145 48:=Z 9701699345 9650995200 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(10632353282798197,0),(3,0),(2411934840029273,0),(14952051219188371,0),(3,0),(7,0),(5,0),(3,0),(11,0),(11216336726719039,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2207560785126187,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eH:safe 9701699345 9650995200 3 241 48:=Z 9701699345 9650995200 3 241 [(20201732727929509,0),(3,0),(5,0),(13,0),(3,0),(2255910443935079,0),(11,0),(3,0),(215,0),(7,0),(3,0),(2355882168388307,0),(5,0),(3,0),(23907340932875681,0),(38050123079993179,0),(3,0),(5,0),(13897794777356713,0),(3,0),(3055,0),(15493501837196167,0),(3,0),(7,0),(17,0),(3,0),(24880126475469497,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(8643423146850157,0),(3,0),(65,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(30318690383151799,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eJ:safe 9701699345 9650995200 3 337 23:=Z 9701699345 9650995200 3 337 [(845,0),(3,0),(11,0),(7,0),(3,0),(9682531988756423,0),(14988973318702321,0),(3,0),(34760926001190677,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(79957977554633737,0),(3,0),(13,0),(95,0),(3,0)] (by decide)
private lemma wH:a4 9701699345 9650995200 3:=block (n:=167) (join (join lh eE) (join eH eJ)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lk:safe 9701699345 9650995200 4 49 40:=Z 9701699345 9650995200 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0)] (by decide)
private lemma wI:a4 9701699345 9650995200 4:=block (n:=40) lk (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lp9:safe 9701699345 9650995200 5 49 5:=Z 9701699345 9650995200 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0)] (by decide)
private lemma wJ:a4 9701699345 9650995200 5:=block (n:=5) lp9 (by decide)
private lemma wK:a4 9701699345 9650995200 6:=block (n:=0) (by intro i hi;omega) (by decide)
private lemma uU:O 9701699345 9650995200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact wF
 ·exact wG
 ·exact wH
 ·exact wI
 ·exact wJ
 ·exact wK
private lemma HQ:O 206419135 201062400 [47]:=branch (o uU (o (fun _=>quick 329817947 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 109276605002363 (by decide)) (o (fun _=>quick 6622152222430069 (by decide)) (F (by decide)))))))
private lemma HR:O 8876022805 8650252800 [47]:=branch (o (fun _=>quick 48143551903 (by decide)) (o (fun _=>quick 1990913761169 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 2046329398958321 (by decide)) (F (by decide))))))
private lemma HS:O 381668980615 371965440000 [47]:=branch (o (fun _=>quick 66110806621 (by decide)) (o (fun _=>quick 31409535233843 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma HT:O 16411766166445 15994518489600 [47]:=branch (o (fun _=>quick 72765049480087 (by decide)) (o (fun _=>quick 4504719796063001 (by decide)) (F (by decide))))
private lemma HU:O 705705945157135 687764299622400 [47]:=branch (o (fun _=>quick 65 (by decide)) (F (by decide)))
private lemma NR:O 4800445 4569600 [43,47]:=branch (o HQ (o HR (o HS (o HT (o HU (o (branch (F (by decide))) (F (by decide))))))))
private lemma HV:O 4747640105 4632812800 [47]:=branch (o (fun _=>quick 26666973203 (by decide)) (o (fun _=>quick 1789227405149 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 3165371384556861 (by decide)) (F (by decide))))))
private lemma HW:O 204148524515 199316241600 [47]:=branch (o (fun _=>quick 1079538598841 (by decide)) (o (fun _=>quick 9381502565143 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma HX:O 8778386554145 8570703680000 [47]:=branch (o (fun _=>quick 26156896538027 (by decide)) (o (fun _=>quick 3832463438422341 (by decide)) (F (by decide))))
private lemma HY:O 377470621828235 368540363531200 [47]:=branch (o (fun _=>quick 2826543918141569 (by decide)) (F (by decide)))
private lemma NS:O 110410235 105291200 [43,47]:=branch (o HV (o HW (o HX (o HY (o (branch (F (by decide))) (F (by decide)))))))
private lemma HZ:O 109195722415 106563072000 [47]:=branch (o (fun _=>quick 901646240101 (by decide)) (o (fun _=>quick 31395433498283 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma I0:O 4695416063845 4584633984000 [47]:=branch (o (fun _=>quick 27051671749807 (by decide)) (o (fun _=>quick 141275058090881 (by decide)) (F (by decide))))
private lemma I1:O 201902890745335 197141683200000 [47]:=branch (o (fun _=>quick 1294949498046349 (by decide)) (F (by decide)))
private lemma NT:O 2539435405 2421888000 [43,47]:=branch (o HZ (o I0 (o I1 (o (branch (F (by decide))) (F (by decide))))))
private lemma I2:O 2511501615545 2450959033600 [47]:=branch (o (fun _=>quick 6797783458787 (by decide)) (o (fun _=>quick 28002129770381 (by decide)) (F (by decide))))
private lemma I3:O 107994569468435 105446942059200 [47]:=branch (o (fun _=>quick 133498550185769 (by decide)) (F (by decide)))
private lemma NU:O 58407014315 55703614400 [43,47]:=branch (o I2 (o I3 (o (branch (F (by decide))) (F (by decide)))))
private lemma I4:O 57764537157535 56372066150400 [47]:=branch (o (fun _=>quick 845 (by decide)) (o (fun _=>quick 845 (by decide)) (F (by decide))))
private lemma I5:O 2483875097774005 2425280027788800 [47]:=branch (o (fun _=>quick 845 (by decide)) (F (by decide)))
private lemma NV:O 1343361329245 1281183321600 [43,47]:=branch (o I4 (o I5 (o (branch (F (by decide))) (F (by decide)))))
private lemma I6:O 1328584354623305 1296557529836800 [47]:=branch (o (fun _=>quick 1690604998685363 (by decide)) (F (by decide)))
private lemma NW:O 30897310572635 29467216587200 [43,47]:=branch (o I6 (o (branch (F (by decide))) (F (by decide))))
private lemma NX:O 710638143170605 677745981696000 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma NY:O 16344677292923915 15588157579198400 [43,47]:=branch (F (by decide))
private lemma Rk:O 208715 190400 [23,43,47]:=branch (o NR (o NS (o NT (o NU (o NV (o NW (o NX (o NY (F (by decide))))))))))
private lemma I7:O 3921963565 3830238720 [47]:=branch (o (fun _=>quick 14276040727 (by decide)) (o (fun _=>quick 745440016025 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 1343229504870137 (by decide)) (F (by decide))))))
private lemma I8:O 168644433295 164787315840 [47]:=branch (o (fun _=>quick 730684835269 (by decide)) (o (fun _=>quick 41638718799179 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma I9:O 7251710631685 7085941632000 [47]:=branch (o (fun _=>quick 53481929681359 (by decide)) (o (fun _=>quick 807156235801697 (by decide)) (F (by decide))))
private lemma Ia:O 311823557162455 304695577226880 [47]:=branch (o (fun _=>quick 1751441338625773 (by decide)) (F (by decide)))
private lemma NZ:O 91208455 87050880 [43,47]:=branch (o I7 (o I8 (o I9 (o Ia (o (branch (F (by decide))) (F (by decide)))))))
private lemma Ib:O 90205161995 88255083840 [47]:=branch (o (fun _=>quick 464645791745 (by decide)) (o (fun _=>quick 8558235946063 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Ic:O 3878821965785 3796974402480 [47]:=branch (o (fun _=>quick 28254820843139 (by decide)) (o (fun _=>quick 0 (by decide)) (F (by decide))))
private lemma Id9:O 166789344528755 163271905104000 [47]:=branch (o (fun _=>quick 1034408104212233 (by decide)) (F (by decide)))
private lemma O0:O 2097794465 2005797360 [43,47]:=branch (o Ib (o Ic (o Id9 (o (branch (F (by decide))) (F (by decide))))))
private lemma Ie:O 2074718725885 2030026521600 [47]:=branch (o (fun _=>quick 3197235130279 (by decide)) (o (fun _=>quick 669138852566537 (by decide)) (F (by decide))))
private lemma If:O 89212905213055 87337277395200 [47]:=branch (o (fun _=>quick 787278296360053 (by decide)) (F (by decide)))
private lemma O1:O 48249272695 46136966400 [43,47]:=branch (o Ie (o If (o (branch (F (by decide))) (F (by decide)))))
private lemma Ig:O 47718530695355 46690769590080 [47]:=branch (o (fun _=>quick 121657030628081 (by decide)) (o (fun _=>quick 9003774087923935 (by decide)) (F (by decide))))
private lemma Ih:O 2051896819900265 2008764246227760 [47]:=branch (o (fun _=>quick 5326879964760659 (by decide)) (F (by decide)))
private lemma O2:O 1109733271985 1061153854320 [43,47]:=branch (o Ig (o Ih (o (branch (F (by decide))) (F (by decide)))))
private lemma Ii:O 1097526205993165 1073887860165120 [47]:=branch (o (fun _=>quick 845 (by decide)) (F (by decide)))
private lemma O3:O 25523865255655 24406542276480 [43,47]:=branch (o Ii (o (branch (F (by decide))) (F (by decide))))
private lemma O4:O 587048900880065 561350475986160 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma O5:O 13502124720241495 12911060951308800 [43,47]:=branch (F (by decide))
private lemma Rl:O 3965585 3627120 [23,43,47]:=branch (o NZ (o O0 (o O1 (o O2 (o O3 (o O4 (o O5 (F (by decide)))))))))
private lemma Ij:O 74517307735 72784588800 [47]:=branch (o (fun _=>quick 237439488109 (by decide)) (o (fun _=>quick 7548632520227 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Ik:O 3204244232605 3131391513600 [47]:=branch (o (fun _=>quick 12554262023623 (by decide)) (o (fun _=>quick 944894668513769 (by decide)) (F (by decide))))
private lemma Il:O 137782502002015 134651489280000 [47]:=branch (o (fun _=>quick 34680138792661 (by decide)) (F (by decide)))
private lemma O6:O 1732960645 1654195200 [43,47]:=branch (o Ij (o Ik (o Il (o (branch (F (by decide))) (F (by decide))))))
private lemma Im:O 1713898077905 1677078233600 [47]:=branch (o (fun _=>quick 11807755936283 (by decide)) (o (fun _=>quick 588741549271509 (by decide)) (F (by decide))))
private lemma In:O 73697617349915 72152479459200 [47]:=branch (o (fun _=>quick 286891169279441 (by decide)) (F (by decide)))
private lemma O7:O 39858094835 38115414400 [43,47]:=branch (o Im (o In (o (branch (F (by decide))) (o (branch (F (by decide))) (F (by decide))))))
private lemma Io:O 39419655791815 38575832064000 [47]:=branch (o (fun _=>quick 324218725469341 (by decide)) (o (fun _=>quick 12490365831618803 (by decide)) (F (by decide))))
private lemma Ip:O 1695045199048045 1659637502208000 [47]:=branch (o (fun _=>quick 11198021851609687 (by decide)) (F (by decide)))
private lemma O8:O 916736181205 876723456000 [43,47]:=branch (o Io (o Ip (o (branch (F (by decide))) (F (by decide)))))
private lemma Iq:O 906652083211745 887247170163200 [47]:=branch (o (fun _=>quick 880636869285227 (by decide)) (F (by decide)))
private lemma O9:O 21084932167715 20164708412800 [43,47]:=branch (o Iq (o (branch (F (by decide))) (F (by decide))))
private lemma Oa:O 484953439857445 463788362419200 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Ob:O 11153929116721235 10667132404566400 [43,47]:=branch (F (by decide))
private lemma Rm:O 75346115 68924800 [23,43,47]:=branch (o O6 (o O7 (o O8 (o O9 (o Oa (o Ob (F (by decide))))))))
private lemma Ir:O 1415828846965 1382917240320 [47]:=branch (o (fun _=>quick 9321826467199 (by decide)) (o (fun _=>quick 227750012685233 (by decide)) (F (by decide))))
private lemma Is:O 60880640419495 59496871271040 [47]:=branch (o (fun _=>quick 178972727620093 (by decide)) (o (fun _=>quick 10149670140228755 (by decide)) (F (by decide))))
private lemma It:O 2617867538038285 2558396894592000 [47]:=branch (o (fun _=>quick 22309696857305719 (by decide)) (F (by decide)))
private lemma Oc:O 32926252255 31429937280 [43,47]:=branch (o Ir (o Is (o It (o (branch (F (by decide))) (F (by decide))))))
private lemma Iu:O 32564063480195 31864718079040 [47]:=branch (o (fun _=>quick 263279826136793 (by decide)) (o (fun _=>quick 7962289600037239 (by decide)) (F (by decide))))
private lemma Iv:O 1400254729648385 1370907075536880 [47]:=branch (o (fun _=>quick 304748415197195 (by decide)) (F (by decide)))
private lemma Od:O 757303801865 724198138160 [43,47]:=branch (o Iu (o Iv (o (branch (F (by decide))) (F (by decide)))))
private lemma Iw:O 748973460044485 732946137369600 [47]:=branch (o (fun _=>quick 5926436518524559 (by decide)) (F (by decide)))
private lemma Oe:O 17417987442895 16657866758400 [43,47]:=branch (o Iw (o (branch (F (by decide))) (F (by decide))))
private lemma Of:O 400613711186585 383132245023920 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Og:O 9214115357291455 8812042945130880 [43,47]:=branch (F (by decide))
private lemma Rn:O 1431576185 1309580720 [23,43,47]:=branch (o Oc (o Od (o Oe (o Of (o Og (F (by decide)))))))
private lemma Ix:O 26900748092335 26275437619200 [47]:=branch (o (fun _=>quick 60526598763109 (by decide)) (o (fun _=>quick 2274169059220907 (by decide)) (F (by decide))))
private lemma Iy:O 1156732167970405 1130440986662400 [47]:=branch (o (fun _=>quick 2566779116683183 (by decide)) (F (by decide)))
private lemma Oh:O 625598792845 597169036800 [43,47]:=branch (o Ix (o Iy (o (branch (F (by decide))) (F (by decide)))))
private lemma Iz:O 618717206123705 605429875142400 [47]:=branch (o (fun _=>quick 914275035603683 (by decide)) (F (by decide)))
private lemma Oi:O 14388772235435 13759769889600 [43,47]:=branch (o Iz (o (branch (F (by decide))) (F (by decide))))
private lemma Oj:O 330941761415005 316499589504000 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Ok:O 7611660512545115 7279515440635200 [43,47]:=branch (F (by decide))
private lemma Ro:O 27199947515 24882043200 [23,43,47]:=branch (o Oh (o Oi (o Oj (o Ok (F (by decide))))))
private lemma IA:O 511114213754365 499233324817920 [47]:=branch (o (fun _=>quick 65758569284263 (by decide)) (F (by decide)))
private lemma Ol:O 11886377064055 11346211927680 [43,47]:=branch (o IA (o (branch (F (by decide))) (F (by decide))))
private lemma Om:O 273386672473265 261435633166960 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma On:O 6287893466885095 6013492321670400 [43,47]:=branch (F (by decide))
private lemma Rp:O 516799002785 472758830320 [23,43,47]:=branch (o Ol (o Om (o On (F (by decide)))))
private lemma Oo:O 225841164217045 215578026854400 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Op:O 5194346776992035 4967277035436800 [43,47]:=branch (F (by decide))
private lemma Oq:O 119469975870816805 114256354232832000 [43,47]:=branch (F (by decide))
private lemma Rq:O 9819181052915 8982417785600 [23,43,47]:=branch (o Oo (o Op (o Oq (F (by decide)))))
private lemma Os:O 4290982120123855 4095982510462080 [43,47]:=branch (F (by decide))
private lemma Ot:O 98692588762848665 94378263678563760 [43,47]:=branch (F (by decide))
private lemma Rr:O 186564440005385 170665937935920 [23,43,47]:=branch (o Os (o Ot (F (by decide))))
private lemma Ou:O 81528660282353245 77823667699008000 [43,47]:=branch (F (by decide))
private lemma Rs:O 3544724360102315 3242652820792000 [23,43,47]:=branch (o Ou (F (by decide)))
private lemma QL:O 67349762841943985 61610403595057520 [23,43,47]:=branch (F (by decide))
private lemma Sn:O 10985 9520 [19,23,43,47]:=branch (o Rk (o Rl (o Rm (o Rn (o Ro (o Rp (o Rq (o Rr (o Rs (o QL (F (by decide))))))))))))
private lemma IB:O 2683448755 2613895680 [47]:=branch (o (fun _=>quick 4872715849 (by decide)) (o (fun _=>quick 1025851954439 (by decide)) (o (fun _=>quick 65 (by decide)) (o (fun _=>quick 2247794177200295 (by decide)) (F (by decide))))))
private lemma IC:O 115388296465 112456920960 [47]:=branch (o (fun _=>quick 936062600539 (by decide)) (o (fun _=>quick 4112391068309 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma ID:O 4961696747995 4835707008000 [47]:=branch (o (fun _=>quick 27838583676817 (by decide)) (o (fun _=>quick 1440192575310911 (by decide)) (F (by decide))))
private lemma IE:O 213352960163785 207935460750720 [47]:=branch (o (fun _=>quick 875368267564339 (by decide)) (F (by decide)))
private lemma Ov:O 62405785 59406720 [43,47]:=branch (o IB (o IC (o ID (o IE (o (branch (F (by decide))) (F (by decide)))))))
private lemma IF:O 61719321365 60228512960 [47]:=branch (o (fun _=>quick 427572436127 (by decide)) (o (fun _=>quick 19594384534289 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma IG:O 2653930818695 2591194887120 [47]:=branch (o (fun _=>quick 6142708693853 (by decide)) (o (fun _=>quick 1048914069901171 (by decide)) (F (by decide))))
private lemma IH:O 114119025203885 111422748976000 [47]:=branch (o (fun _=>quick 380582100387479 (by decide)) (F (by decide)))
private lemma Ow:O 1435333055 1368829840 [43,47]:=branch (o IF (o IG (o IH (o (branch (F (by decide))) (F (by decide))))))
private lemma II:O 1419544391395 1385364710400 [47]:=branch (o (fun _=>quick 3597899743417 (by decide)) (o (fun _=>quick 23633646304151 (by decide)) (F (by decide))))
private lemma IJ:O 61040408829985 59602168108800 [47]:=branch (o (fun _=>quick 76260572044459 (by decide)) (o (fun _=>quick 12293111386880837 (by decide)) (F (by decide))))
private lemma IK:O 2624737579689355 2562924714240000 [47]:=branch (o (fun _=>quick 5780962099135873 (by decide)) (F (by decide)))
private lemma Ox:O 33012660265 31485561600 [43,47]:=branch (o II (o IJ (o IK (o (branch (F (by decide))) (F (by decide))))))
private lemma IL:O 32649521002085 31863497251520 [47]:=branch (o (fun _=>quick 5054598173615 (by decide)) (o (fun _=>quick 7264171381888513 (by decide)) (F (by decide))))
private lemma IM:O 1403929403089655 1370854552207440 [47]:=branch (o (fun _=>quick 10578367502298509 (by decide)) (F (by decide)))
private lemma Oy:O 759291186095 724170392080 [43,47]:=branch (o IL (o IM (o (branch (F (by decide))) (F (by decide)))))
private lemma IN:O 750938983047955 732860545697280 [47]:=branch (o (fun _=>quick 845 (by decide)) (F (by decide)))
private lemma Oz:O 17463697280185 16655921493120 [43,47]:=branch (o IN (o (branch (F (by decide))) (F (by decide))))
private lemma OA:O 401665037444255 383086196817040 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OB:O 9238295861217865 8810982529267200 [43,47]:=branch (F (by decide))
private lemma Rt:O 2713295 2475280 [23,43,47]:=branch (o Ov (o Ow (o Ox (o Oy (o Oz (o OA (o OB (F (by decide)))))))))
private lemma IO9:O 50985526345 49794712704 [47]:=branch (o (fun _=>quick 1212663819187 (by decide)) (o (fun _=>quick 41071477093565 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma IP:O 2192377632835 2142304344288 [47]:=branch (o (fun _=>quick 96217690229401 (by decide)) (o (fun _=>quick 3596378065178807 (by decide)) (F (by decide))))
private lemma IQ:O 94272238211905 92120218502400 [47]:=branch (o (fun _=>quick 538992199188043 (by decide)) (F (by decide)))
private lemma OC:O 1185709915 1131698016 [43,47]:=branch (o IO9 (o IP (o IQ (o (branch (F (by decide))) (F (by decide))))))
private lemma IR:O 1172667105935 1147353171888 [47]:=branch (o (fun _=>quick 43950011243717 (by decide)) (o (fun _=>quick 1261656536600587 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma IS:O 50424685555205 49362262599636 [47]:=branch (o (fun _=>quick 372473437719311 (by decide)) (o (fun _=>quick 0 (by decide)) (F (by decide))))
private lemma IT:O 2168261478873815 2122603367992800 [47]:=branch (o (fun _=>quick 6795472071436781 (by decide)) (F (by decide)))
private lemma OD:O 27271328045 26076208452 [43,47]:=branch (o IR (o IS (o IT (o (branch (F (by decide))) (F (by decide))))))
private lemma IU:O 26971343436505 26391197733120 [47]:=branch (o (fun _=>quick 97975695797635 (by decide)) (o (fun _=>quick 8009061678531821 (by decide)) (F (by decide))))
private lemma IV:O 1159767767769715 1135421302472640 [47]:=branch (o (fun _=>quick 8767414600041481 (by decide)) (F (by decide)))
private lemma OE:O 627240545035 599799948480 [43,47]:=branch (o IU (o IV (o (branch (F (by decide))) (F (by decide)))))
private lemma IW:O 620340899039615 606999622641456 [47]:=branch (o (fun _=>quick 19311557797309301 (by decide)) (F (by decide)))
private lemma OF:O 14426532535805 13795445969124 [43,47]:=branch (o IW (o (branch (F (by decide))) (F (by decide))))
private lemma OG:O 331810248323515 317295304443936 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OH:O 7631635711440845 7297792049364612 [43,47]:=branch (F (by decide))
private lemma Ru:O 51552605 47154084 [23,43,47]:=branch (o OC (o OD (o OE (o OF (o OG (o OH (F (by decide))))))))
private lemma IX:O 968725000555 946230236160 [47]:=branch (o (fun _=>quick 930207013345 (by decide)) (o (fun _=>quick 250533240034031 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma IY:O 41655175023865 40709405387520 [47]:=branch (o (fun _=>quick 4808397433891 (by decide)) (o (fun _=>quick 15343390581128525 (by decide)) (F (by decide))))
private lemma IZ:O 1791172526026195 1750525936896000 [47]:=branch (o (fun _=>quick 11357971410616297 (by decide)) (F (by decide)))
private lemma OI:O 22528488385 21505232640 [43,47]:=branch (o IX (o IY (o IZ (o (branch (F (by decide))) (F (by decide))))))
private lemma J0:O 22280675012765 21802721691520 [47]:=branch (o (fun _=>quick 23325935681735 (by decide)) (o (fun _=>quick 6916134061975785 (by decide)) (F (by decide))))
private lemma J1:O 958069025548895 938012549137440 [47]:=branch (o (fun _=>quick 4108673051432405 (by decide)) (F (by decide)))
private lemma OJ:O 518155232855 495516402080 [43,47]:=branch (o J0 (o J1 (o (branch (F (by decide))) (F (by decide)))))
private lemma J2:O 512455525293595 501502025164800 [47]:=branch (o (fun _=>quick 2953236051757777 (by decide)) (F (by decide)))
private lemma OK:O 11917570355665 11397773299200 [43,47]:=branch (o J2 (o (branch (F (by decide))) (F (by decide))))
private lemma OL:O 274104118180295 262149681932960 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OM:O 6304394718146785 6029443580509440 [43,47]:=branch (F (by decide))
private lemma Rv:O 979499495 896051360 [23,43,47]:=branch (o OI (o OJ (o OK (o OL (o OM (F (by decide)))))))
private lemma J3:O 18405775010545 17978505181824 [47]:=branch (o (fun _=>quick 794567698627771 (by decide)) (o (fun _=>quick 7967612721337013 (by decide)) (F (by decide))))
private lemma J4:O 791448325453435 773484325208928 [47]:=branch (o (fun _=>quick 962178797757361 (by decide)) (F (by decide)))
private lemma ON:O 428041279315 408602390496 [43,47]:=branch (o J3 (o J4 (o (branch (F (by decide))) (F (by decide)))))
private lemma J5:O 423332825242535 414254723564528 [47]:=branch (o (fun _=>quick 19094888610966269 (by decide)) (F (by decide)))
private lemma OO:O 9844949424245 9414880081012 [43,47]:=branch (o J5 (o (branch (F (by decide))) (F (by decide))))
private lemma OP:O 226433836757635 216559266962880 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OQ:O 5207978245425605 4980880165245844 [43,47]:=branch (F (by decide))
private lemma OR:O 119783499644788915 114560260825754016 [43,47]:=branch (F (by decide))
private lemma Rw:O 18610490405 17025099604 [23,43,47]:=branch (o ON (o OO (o OP (o OQ (o OR (F (by decide)))))))
private lemma J6:O 349709725200355 341591729149440 [47]:=branch (o (fun _=>quick 3209086653304249 (by decide)) (F (by decide)))
private lemma OS:O 8132784306985 7763448389760 [43,47]:=branch (o J6 (o (branch (F (by decide))) (F (by decide))))
private lemma OT:O 187054039060655 178882789980720 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OU:O 4302242898395065 4114627646572800 [43,47]:=branch (F (by decide))
private lemma OV:O 98951586663086495 94636759348190640 [43,47]:=branch (F (by decide))
private lemma Rx:O 353599317695 323477016240 [23,43,47]:=branch (o OS (o OT (o OU (o OV (F (by decide))))))
private lemma OW:O 154522901832715 147505522375776 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma OX:O 3554026742152445 3398773078075172 [43,47]:=branch (F (by decide))
private lemma OY:O 81742615069506235 78177926859161280 [43,47]:=branch (F (by decide))
private lemma Ry:O 6718387036205 6146063432324 [23,43,47]:=branch (o OW (o OX (o OY (F (by decide)))))
private lemma OZ:O 2935935134821585 2802604928110080 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma P0:O 67526508100896455 64576688551869760 [43,47]:=branch (F (by decide))
private lemma Rz:O 127649353687895 116775205337920 [23,43,47]:=branch (o OZ (o P0 (F (by decide))))
private lemma P1:O 55782767561610115 53249493637061856 [43,47]:=branch (F (by decide))
private lemma RA:O 2425337720070005 2218728901544244 [23,43,47]:=branch (o P1 (F (by decide)))
private lemma RB:O 46081416681330095 42155849129464400 [23,43,47]:=branch (F (by decide))
private lemma So:O 142805 123764 [19,23,43,47]:=branch (o Rt (o Ru (o Rv (o Rw (o Rx (o Ry (o Rz (o RA (o RB (F (by decide)))))))))))
private lemma J7:O 34884833815 33980728320 [47]:=branch (o (fun _=>quick 249498889261 (by decide)) (o (fun _=>quick 2503831911011 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma J8:O 1500047854045 1461943607040 [47]:=branch (o (fun _=>quick 583402840327 (by decide)) (o (fun _=>quick 438489737315753 (by decide)) (F (by decide))))
private lemma J9:O 64502057723935 62864347392000 [47]:=branch (o (fun _=>quick 423949949941909 (by decide)) (F (by decide)))
private lemma Ja:O 2773588482129205 2703167710145280 [47]:=branch (o (fun _=>quick 23461604036053567 (by decide)) (F (by decide)))
private lemma P2:O 811275205 772289280 [43,47]:=branch (o J7 (o J8 (o J9 (o Ja (o (branch (F (by decide))) (F (by decide)))))))
private lemma Jb:O 802351177745 782972615040 [47]:=branch (o (fun _=>quick 5111502840923 (by decide)) (o (fun _=>quick 137575423992085 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Jc:O 34501100643035 33685617278880 [47]:=branch (o (fun _=>quick 306397895164049 (by decide)) (o (fun _=>quick 3120216885138943 (by decide)) (F (by decide))))
private lemma Jd:O 1483547327650505 1448499337824000 [47]:=branch (o (fun _=>quick 4085482559532083 (by decide)) (F (by decide)))
private lemma P3:O 18659329715 17794832160 [43,47]:=branch (o Jb (o Jc (o Jd (o (branch (F (by decide))) (F (by decide))))))
private lemma Je:O 18454077088135 18009786009600 [47]:=branch (o (fun _=>quick 156913582713949 (by decide)) (o (fun _=>quick 5454709218503987 (by decide)) (F (by decide))))
private lemma Jf:O 793525314789805 774830111731200 [47]:=branch (o (fun _=>quick 3157136030407063 (by decide)) (F (by decide)))
private lemma P4:O 429164583445 409313318400 [43,47]:=branch (o Je (o Jf (o (branch (F (by decide))) (F (by decide)))))
private lemma Jg:O 424443773027105 414226494084480 [47]:=branch (o (fun _=>quick 1680902707835819 (by decide)) (F (by decide)))
private lemma P5:O 9870785419235 9414238501920 [43,47]:=branch (o Jg (o (branch (F (by decide))) (F (by decide))))
private lemma P6:O 227028064642405 216527517722880 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma P7:O 5221645486775315 4980132939804960 [43,47]:=branch (F (by decide))
private lemma P8:O 120097846195832245 114543057647692800 [43,47]:=branch (F (by decide))
private lemma RC:O 35272835 32178720 [23,43,47]:=branch (o P2 (o P3 (o P4 (o P5 (o P6 (o P7 (o P8 (F (by decide)))))))))
private lemma Jh:O 662811842485 647332874496 [47]:=branch (o (fun _=>quick 25835623508671 (by decide)) (o (fun _=>quick 1193942280850289 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Ji:O 28500909226855 27850025714112 [47]:=branch (o (fun _=>quick 202979255829949 (by decide)) (o (fun _=>quick 39444695548662227 (by decide)) (F (by decide))))
private lemma Jj:O 1225539096754765 1197565817817600 [47]:=branch (o (fun _=>quick 1970975578417591 (by decide)) (F (by decide)))
private lemma P9:O 15414228895 14712110784 [43,47]:=branch (o Jh (o Ji (o Jj (o (branch (F (by decide))) (F (by decide))))))
private lemma Jk:O 15244672377155 14915628316512 [47]:=branch (o (fun _=>quick 605844772388249 (by decide)) (o (fun _=>quick 27951766273896919 (by decide)) (F (by decide))))
private lemma Jl:O 655520912217665 641711009162664 [47]:=branch (o (fun _=>quick 12904597961353163 (by decide)) (F (by decide)))
private lemma Pa:O 354527264585 338991552648 [43,47]:=branch (o Jk (o Jl (o (branch (F (by decide))) (F (by decide)))))
private lemma Jm:O 350627464674565 343086423482880 [47]:=branch (o (fun _=>quick 273059336966095 (by decide)) (F (by decide)))
private lemma Pb:O 8154127085455 7797418715520 [43,47]:=branch (o Jm (o (branch (F (by decide))) (F (by decide))))
private lemma Pc:O 187544922965465 179341243461576 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pd:O 4313533228205695 4124849212620864 [43,47]:=branch (F (by decide))
private lemma Pe:O 99211264248730985 94871532503284488 [43,47]:=branch (F (by decide))
private lemma RD:O 670183865 613004616 [23,43,47]:=branch (o P9 (o Pa (o Pb (o Pc (o Pd (o Pe (F (by decide))))))))
private lemma Jn:O 12593425007215 12301023651840 [47]:=branch (o (fun _=>quick 24452357240869 (by decide)) (o (fun _=>quick 3050493646416875 (by decide)) (F (by decide))))
private lemma Jo:O 541517275310245 529223585748480 [47]:=branch (o (fun _=>quick 3044939380699375 (by decide)) (F (by decide)))
private lemma Pf:O 292870349005 279568719360 [43,47]:=branch (o Jn (o Jo (o (branch (F (by decide))) (F (by decide)))))
private lemma Jp:O 289648775165945 283436086644480 [47]:=branch (o (fun _=>quick 169854583554851 (by decide)) (F (by decide)))
private lemma Pg:O 6736018027115 6441729241920 [43,47]:=branch (o Jp (o (branch (F (by decide))) (F (by decide))))
private lemma Ph:O 154928414623645 148171421260800 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pi:O 3563353536343835 3407954337695040 [43,47]:=branch (F (by decide))
private lemma Pj:O 81957131335908205 78382961415682560 [43,47]:=branch (F (by decide))
private lemma RE:O 12733493435 11648696640 [23,43,47]:=branch (o Pf (o Pg (o Ph (o Pi (o Pj (F (by decide)))))))
private lemma Jq:O 239275075137085 233721148421376 [47]:=branch (o (fun _=>quick 1691209393143271 (by decide)) (F (by decide)))
private lemma Pk:O 5564536631095 5311844282304 [43,47]:=branch (o Jq (o (branch (F (by decide))) (F (by decide))))
private lemma Pl:O 127984342515185 122393745338088 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pm:O 2943639877849255 2815277469621120 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pn:O 67703717190532865 64751603128130856 [43,47]:=branch (F (by decide))
private lemma RF:O 241936375265 221326845096 [23,43,47]:=branch (o Pk (o Pl (o Pm (o Pn (F (by decide))))))
private lemma Po:O 105726195990805 100925079978240 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pp:O 2431702507788515 2325482051165280 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pq:O 55929157679135845 53490292388467200 [43,47]:=branch (F (by decide))
private lemma RG:O 4596791130035 4205211665760 [23,43,47]:=branch (o Po (o Pp (o Pq (F (by decide)))))
private lemma Pr:O 2008797723825295 1917576558201024 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Ps:O 46202347647981785 44184159861881928 [43,47]:=branch (F (by decide))
private lemma RH:O 87339031470665 79899023258376 [23,43,47]:=branch (o Pr (o Ps (F (by decide))))
private lemma Pt:O 38167156752680605 36433954644433920 [43,47]:=branch (F (by decide))
private lemma RI:O 1659441597942635 1518081443518080 [23,43,47]:=branch (o Pt (F (by decide)))
private lemma RJ:O 31529390360910065 28843547428452456 [23,43,47]:=branch (F (by decide))
private lemma Sp:O 1856465 1608936 [19,23,43,47]:=branch (o RC (o RD (o RE (o RF (o RG (o RH (o RI (o RJ (F (by decide))))))))))
private lemma Jr:O 453502839595 441749552640 [47]:=branch (o (fun _=>quick 4100687615137 (by decide)) (o (fun _=>quick 91207962777647 (by decide)) (o (fun _=>quick 65 (by decide)) (F (by decide)))))
private lemma Js:O 19500622102585 19005270526080 [47]:=branch (o (fun _=>quick 135608063958115 (by decide)) (o (fun _=>quick 6404183885106701 (by decide)) (F (by decide))))
private lemma Jt:O 838526750411155 817236672384000 [47]:=branch (o (fun _=>quick 1975917147009193 (by decide)) (F (by decide)))
private lemma Pu:O 10546577665 10039762560 [43,47]:=branch (o Jr (o Js (o Jt (o (branch (F (by decide))) (F (by decide))))))
private lemma Ju:O 10430565310685 10178645942080 [47]:=branch (o (fun _=>quick 21743351535623 (by decide)) (o (fun _=>quick 2763856714308009 (by decide)) (F (by decide))))
private lemma Jv:O 448514308359455 437913108371760 [47]:=branch (o (fun _=>quick 4161604982335637 (by decide)) (F (by decide)))
private lemma Pv:O 242571286295 231332862320 [43,47]:=branch (o Ju (o Jv (o (branch (F (by decide))) (F (by decide)))))
private lemma Jw:O 239903002145755 234127262899200 [47]:=branch (o (fun _=>quick 386850089695633 (by decide)) (F (by decide)))
private lemma Pw:O 5579139584785 5321074156800 [43,47]:=branch (o Jw (o (branch (F (by decide))) (F (by decide))))
private lemma Px:O 128320210450055 122385123929840 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Py:O 2951364840351265 2814858268709760 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Pz:O 67881391328079095 64741740598647920 [43,47]:=branch (F (by decide))
private lemma RK:O 458546855 418323440 [23,43,47]:=branch (o Pu (o Pv (o Pw (o Px (o Py (o Pz (F (by decide))))))))
private lemma Jx:O 8616553952305 8415328977792 [47]:=branch (o (fun _=>quick 113266511177467 (by decide)) (o (fun _=>quick 484948470347381 (by decide)) (F (by decide))))
private lemma Jy:O 370511819949115 362050403521824 [47]:=branch (o (fun _=>quick 12288943246914673 (by decide)) (F (by decide)))
private lemma PA:O 200384975635 191257476768 [43,47]:=branch (o Jx (o Jy (o (branch (F (by decide))) (F (by decide)))))
private lemma Jz:O 198180740903015 193903205196624 [47]:=branch (o (fun _=>quick 7000624198546109 (by decide)) (F (by decide)))
private lemma PB:O 4608854439605 4406891027196 [43,47]:=branch (o Jz (o (branch (F (by decide))) (F (by decide))))
private lemma PC:O 106003652110915 101366462687040 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PD:O 2438083998551045 2331436610863452 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PE:O 56075931966674035 53623050018920928 [43,47]:=branch (F (by decide))
private lemma RL:O 8712390245 7969061532 [23,43,47]:=branch (o PA (o PB (o PC (o PD (o PE (F (by decide)))))))
private lemma JA:O 163714525093795 159913338055680 [47]:=branch (o (fun _=>quick 1262018123315833 (by decide)) (F (by decide)))
private lemma PF:O 3807314537065 3634394046720 [43,47]:=branch (o JA (o (branch (F (by decide))) (F (by decide))))
private lemma PG:O 87568234352495 83742496159840 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PH:O 2014069390107385 1926228844761600 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PI:O 46323595972469855 44303414862602080 [43,47]:=branch (F (by decide))
private lemma RM:O 165535414655 151433085280 [23,43,47]:=branch (o PF (o PG (o PH (o PI (F (by decide))))))
private lemma PJ:O 72338976204235 69053988875808 [43,47]:=branch (o (branch (F (by decide))) (o (branch (F (by decide))) (F (by decide))))
private lemma PK:O 1663796452697405 1591118993680076 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PL:O 38267318412040315 36598614104178240 [43,47]:=branch (F (by decide))
private lemma RN:O 3145172878445 2877249536492 [23,43,47]:=branch (o PJ (o PK (o PL (F (by decide)))))
private lemma PM:O 1374440547880465 1312026290628480 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PN:O 31612132601250695 30231272446564560 [43,47]:=branch (F (by decide))
private lemma RO:O 59758284690455 54667762109520 [23,43,47]:=branch (o PM (o PN (F (by decide))))
private lemma PO:O 26114370409728835 24928500023929248 [43,47]:=branch (F (by decide))
private lemma RP:O 1135407409118645 1038687500997052 [23,43,47]:=branch (o PO (F (by decide)))
private lemma RQ:O 21572740773254255 19735062539860160 [23,43,47]:=branch (F (by decide))
private lemma Sq:O 24134045 20916172 [19,23,43,47]:=branch (o RK (o RL (o RM (o RN (o RO (o RP (o RQ (F (by decide)))))))))
private lemma JB:O 5895536914735 5742744268800 [47]:=branch (o (fun _=>quick 53378519666149 (by decide)) (o (fun _=>quick 2232497326733867 (by decide)) (F (by decide))))
private lemma JC:O 253508087333605 247068520473600 [47]:=branch (o (fun _=>quick 1020220305936943 (by decide)) (F (by decide)))
private lemma PP:O 137105509645 130516915200 [43,47]:=branch (o JB (o JC (o (branch (F (by decide))) (F (by decide)))))
private lemma JD:O 135597349038905 132322399193600 [47]:=branch (o (fun _=>quick 614946776417123 (by decide)) (F (by decide)))
private lemma PQ:O 3153426721835 3007327254400 [43,47]:=branch (o JD (o (branch (F (by decide))) (F (by decide))))
private lemma PR:O 72528814602205 69173965056000 [43,47]:=branch (o (branch (F (by decide))) (o (branch (F (by decide))) (F (by decide))))
private lemma PS:O 1668162735850715 1591006634492800 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PT:O 38367742924566445 36593158031539200 [43,47]:=branch (F (by decide))
private lemma RR:O 5961109115 5438204800 [23,43,47]:=branch (o PP (o PQ (o PR (o PS (o PT (F (by decide)))))))
private lemma JE:O 112015201379965 109399278320640 [47]:=branch (o (fun _=>quick 931465548982567 (by decide)) (F (by decide)))
private lemma PU:O 2605004683255 2486347234560 [43,47]:=branch (o JE (o (branch (F (by decide))) (F (by decide))))
private lemma JF:O 2576349631739195 2520741704638080 [47]:=branch (o (fun _=>quick 9342291053601137 (by decide)) (F (by decide)))
private lemma PV:O 59915107714865 57289584196320 [43,47]:=branch (o JF (o (branch (F (by decide))) (F (by decide))))
private lemma PW:O 1378047477441895 1317764034316800 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma PX:O 31695091981163585 30308676387087840 [43,47]:=branch (F (by decide))
private lemma RS:O 113261073185 103597801440 [23,43,47]:=branch (o PU (o PV (o PW (o PX (F (by decide))))))
private lemma JG:O 2128288826219335 2078873425305600 [47]:=branch (o (fun _=>quick 5184996456930589 (by decide)) (F (by decide)))
private lemma PY:O 49495088981845 47247123302400 [43,47]:=branch (o JG (o (branch (F (by decide))) (F (by decide))))
private lemma PZ:O 1138387046582435 1088652466092800 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Q0:O 26182902071396005 25040975350272000 [43,47]:=branch (F (by decide))
private lemma RT:O 2151960390515 1968630137600 [23,43,47]:=branch (o PY (o PZ (o Q0 (F (by decide)))))
private lemma Q1:O 940406690655055 897701868591360 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Q2:O 21629353885066265 20684547222125920 [43,47]:=branch (F (by decide))
private lemma RU:O 40887247419785 37404244524640 [23,43,47]:=branch (o Q1 (o Q2 (F (by decide))))
private lemma Q3:O 17867727122446045 17056342029081600 [43,47]:=branch (F (by decide))
private lemma RV:O 776857700975915 710680917878400 [23,43,47]:=branch (o Q3 (F (by decide)))
private lemma RW:O 14760296318542385 13502937711599840 [23,43,47]:=branch (F (by decide))
private lemma Sr:O 313742585 271910240 [19,23,43,47]:=branch (o RR (o RS (o RT (o RU (o RV (o RW (F (by decide))))))))
private lemma JH:O 76641979891555 74655675578880 [47]:=branch (o (fun _=>quick 701499606972217 (by decide)) (F (by decide)))
private lemma Q4:O 1782371625385 1696719899520 [43,47]:=branch (o JH (o (branch (F (by decide))) (F (by decide))))
private lemma JI:O 1762765537505765 1720191191463360 [47]:=branch (o (fun _=>quick 3410129957378351 (by decide)) (F (by decide)))
private lemma Q5:O 40994547383855 39095254351440 [43,47]:=branch (o JI (o (branch (F (by decide))) (F (by decide))))
private lemma Q6:O 942874589828665 899261546745600 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Q7:O 21686115566059295 20683086271811280 [43,47]:=branch (F (by decide))
private lemma RX:O 77494418495 70696662480 [23,43,47]:=branch (o Q4 (o Q5 (o Q6 (o Q7 (F (by decide))))))
private lemma JJ:O 1456197617939545 1422190619777664 [47]:=branch (o (fun _=>quick 7260447031115011 (by decide)) (F (by decide)))
private lemma Q8:O 33865060882315 32322514085856 [43,47]:=branch (o JJ (o (branch (F (by decide))) (F (by decide))))
private lemma Q9:O 778896400293245 744764595394932 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Qa:O 17914617206744635 17130932465503680 [43,47]:=branch (F (by decide))
private lemma RY:O 1472393951405 1346771420244 [23,43,47]:=branch (o Q8 (o Q9 (o Qa (F (by decide)))))
private lemma Qb:O 643436156763985 614212603626240 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Qc:O 14799031605571655 14152482075221280 [43,47]:=branch (F (by decide))
private lemma RZ:O 27975485076695 25592191817760 [23,43,47]:=branch (o Qb (o Qc (F (by decide))))
private lemma Qd:O 12225286978515715 11670124304893536 [43,47]:=branch (F (by decide))
private lemma S0:O 531534216457205 486255179370564 [23,43,47]:=branch (o Qd (F (by decide)))
private lemma S1:O 10099150112686895 9238851942873840 [23,43,47]:=branch (F (by decide))
private lemma Ss:O 4078653605 3534833124 [19,23,43,47]:=branch (o RX (o RY (o RZ (o S0 (o S1 (F (by decide)))))))
private lemma JK:O 996345738590215 970523782609920 [47]:=branch (o (fun _=>quick 4571223956348125 (by decide)) (F (by decide)))
private lemma Qe:O 23170831130005 22057358695680 [43,47]:=branch (o JK (o (branch (F (by decide))) (F (by decide))))
private lemma Qf:O 532929115990115 508238306612960 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Qg:O 12257369667772645 11690400108710400 [43,47]:=branch (F (by decide))
private lemma S2:O 1007427440435 919056612320 [23,43,47]:=branch (o Qe (o Qf (o Qg (F (by decide)))))
private lemma Qh:O 440245791470095 420192683152704 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma Qi:O 10125653203812185 9681939740976888 [43,47]:=branch (F (by decide))
private lemma S3:O 19141121368265 17508028464696 [23,43,47]:=branch (o Qh (o Qi (F (by decide))))
private lemma Qj:O 8364670037931805 7984763847836160 [43,47]:=branch (F (by decide))
private lemma S4:O 363681305997035 332698493659840 [23,43,47]:=branch (o Qj (F (by decide)))
private lemma S5:O 6909944813943665 6321317332367576 [23,43,47]:=branch (F (by decide))
private lemma S6:O 131288951464929635 120105075267814560 [23,43,47]:=branch (F (by decide))
private lemma St:O 53022496865 45952830616 [19,23,43,47]:=branch (o S2 (o S3 (o S4 (o S5 (o S6 (F (by decide)))))))
private lemma JL:O 301220804690065 286745663045760 [43,47]:=branch (o (branch (F (by decide))) (F (by decide)))
private lemma JM:O 6928078507871495 6607097986012720 [43,47]:=branch (F (by decide))
private lemma Qr:O 13096556725655 11947735960240 [23,43,47]:=branch (o JL (o JM (F (by decide))))
private lemma JN:O 5723195289111235 5462504881021728 [43,47]:=branch (F (by decide))
private lemma JO:O 131633491649558405 125865216633542316 [43,47]:=branch (F (by decide))
private lemma Qs:O 248834577787445 227604370042572 [23,43,47]:=branch (o JN (o JO (F (by decide))))
private lemma JP:O 108740710493113465 103801930022565120 [43,47]:=branch (F (by decide))
private lemma Qt:O 4727856977961455 4325080417606880 [23,43,47]:=branch (o JP (F (by decide)))
private lemma Qu:O 89829282581267645 82177125321328732 [23,43,47]:=branch (F (by decide))
private lemma Sa:O 689292459245 597386798012 [19,23,43,47]:=branch (o Qr (o Qs (o Qt (o Qu (F (by decide))))))
private lemma JQ:O 3915870460970845 3727693619596800 [43,47]:=branch (F (by decide))
private lemma JR:O 90065020602329435 85892273818209600 [43,47]:=branch (F (by decide))
private lemma Qv:O 170255237433515 155320567483200 [23,43,47]:=branch (o JQ (o JR (F (by decide))))
private lemma JS:O 74401538758446055 71012563453319040 [43,47]:=branch (F (by decide))
private lemma Qw:O 3234849511236785 2958856810554960 [23,43,47]:=branch (o JS (F (by decide)))
private lemma Qx:O 61462140713498915 56226045428918400 [23,43,47]:=branch (F (by decide))
private lemma Sb:O 8960801970185 7766028374160 [19,23,43,47]:=branch (o Qv (o Qw (o Qx (F (by decide)))))
private lemma JT:O 50906315992620985 48460017054760320 [43,47]:=branch (F (by decide))
private lemma Qy:O 2213318086635695 2019167377281680 [23,43,47]:=branch (o JT (F (by decide)))
private lemma Qz:O 42053043646078205 38465138537216004 [23,43,47]:=branch (F (by decide))
private lemma Sc:O 116490425612405 100958368864084 [19,23,43,47]:=branch (o Qy (o Qz (F (by decide))))
private lemma QA:O 28773135126264035 26249175904661920 [23,43,47]:=branch (F (by decide))
private lemma Sd:O 1514375532961265 1312458795233096 [19,23,43,47]:=branch (o QA (F (by decide)))
private lemma Se:O 19686881928496445 17061964338030252 [19,23,43,47]:=branch (F (by decide))
private lemma row:O 5 4 [13,19,23,43,47]:=branch (o Sl (o Sm (o Sn (o So (o Sp (o Sq (o Sr (o Ss (o St (o Sa (o Sb (o Sc (o Sd (o Se (F (by decide))))))))))))))))
private lemma ag {n d z:ℕ} (hn:0<n) (hz:1<z)
  (hd:d*z∣n) (h: ∀k∈n.properDivisors,k.Deficient):sig d<2*d:=by
 have hp:0<d:=Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
 have a1:d<n:=lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
  (Nat.le_of_dvd hn hd)
 have hh:=h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd,a1⟩)
 unfold Nat.Deficient at hh
 unfold sig
 rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
 omega
private def ae (B K L S:ℕ):ℕ->ℕ->List ℕ->Bool
 | _,u,[]=>decide (S≤u)
 | p,u,d::ds=>decide (p<d/\d∣B/\(d≤K\/d+2*L≤u))&&ae B K L S d (u+d) ds
private lemma chain {B K L S M v:ℕ} {z:Finset ℕ}
  (aa: ∀x,x∣B*M->x+2*L≤wt z->x∈z)
  (dvd:v∣M) (pos:0<v) (init:K*v+2*L≤wt z)
  (ds:List ℕ) (cert:ae B K L S 0 0 ds):S*v≤wt z:=by
 suffices ∀ds p u,ae B K L S p u ds->
   ∀t⊆z,wt t=u*v->(∀a∈t,a≤p*v)->S*v≤wt z by
  exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
 intro xs
 induction xs with
 | nil=>
  intro p u h t sub e _
  have le:S≤u:=by simpa [ae] using h
  exact (Nat.mul_le_mul_right _ le).trans (e▸(show wt t≤wt z from sum_le_sum_of_subset sub))
 | cons d ds ih=>
  intro p u h t sub e small
  simp only [ae,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lt,div,ab⟩,ah⟩:=h
  have w:wt t≤wt z:=sum_le_sum_of_subset sub
  have bound:d*v+2*L≤wt z:=by
   rcases ab with a|a
   ·have:=Nat.mul_le_mul_right v a;omega
   ·have a1:=Nat.mul_le_mul_right v a
    rw [add_mul] at a1
    have a2:=Nat.mul_le_mul_left (2*L) (show 1≤v from pos)
    rw [mul_one] at a2
    omega
  have mem:=aa _ (Nat.mul_dvd_mul div dvd) bound
  have no:d*v∉t:=fun h=>(Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
  refine ih _ _ ah (insert (d*v) t) (insert_subset mem sub) ?_ ?_
  ·rw [show wt (insert (d*v) t)=d*v+wt t from sum_insert no,e,add_mul,add_comm]
  ·intro a ha
   rcases mem_insert.mp ha with rfl | hh
   ·exact le_rfl
   ·exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)
private def bounded (W v:ℕ):= ∀p:ℕ,p.Prime->p∣v->p≤W
private lemma ac {W x y:ℕ} (hx:bounded W x) (hy:bounded W y):bounded W (x*y):=by
 intro p hp hd
 exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma a9 {W x:ℕ} (hx:x.Prime) (hl:x≤W) (e:ℕ):bounded W (x^e):=by
 intro p hp hd
 rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
 exact hl
private lemma EP {B K L S M W p:ℕ} {z:Finset ℕ}
  (a1: ∀x,x∣B*M->x+2*L≤wt z->x∈z)
  (init:K+2*L≤wt z) (step:K*W+2*L≤S)
  (ds:List ℕ) (cert:ae B K L S 0 0 ds)
  (mx:bounded (W*p) M) (small:M<W*W)
  (dp:p∣M) (pp:0<p) (pw:p≤W) (hp:0<M):S*M≤wt z:=by
 have first:S*1≤wt z:=chain a1 (one_dvd _) (by decide) (by simpa using init) ds cert
 have second:S*p≤wt z:=by
  apply chain a1 dp pp _ ds cert
  have h:=Nat.mul_le_mul_left K pw
  omega
 suffices ∀v,v∣M->S*v≤wt z from this M (dvd_refl _)
 intro v
 induction v using Nat.strong_induction_on with
 | h v ih=>
  intro hv
  have vp:=Nat.pos_of_dvd_of_pos hv hp
  refine chain a1 hv vp ?_ ds cert
  by_cases a2:v≤W*p
  ·have b:=Nat.mul_le_mul_right p step
   rw [add_mul,mul_assoc] at b
   have l:=Nat.mul_le_mul_left K a2
   have a:=Nat.mul_le_mul_left (2*L) (show 1≤p from pp)
   rw [mul_one] at a
   omega
  have pick: ∃x,x.Prime/\x∣v/\x≤W:=by
   have wp:1≤W*p:=Nat.mul_pos (by omega) pp
   obtain ⟨x,X,d⟩:=Nat.exists_prime_and_dvd (show v≠1 by omega)
   by_cases ok:x≤W
   ·exact ⟨x,X,d,ok⟩
   have ux:=mx x X (dvd_trans d hv)
   obtain ⟨u,rfl⟩:=d
   have un:u≠1:=by intro e;rw [e,mul_one] at a2;exact a2 ux
   have us:u<W:=by
    by_contra! high
    exact small.not_ge (le_trans (Nat.mul_le_mul (by omega:W≤x) high) (Nat.le_of_dvd hp hv))
   obtain ⟨y,Y,dy⟩:=Nat.exists_prime_and_dvd un
   exact ⟨y,Y,dvd_mul_of_dvd_right dy _,(Nat.le_of_dvd (Nat.pos_of_mul_pos_left vp) dy).trans us.le⟩
  obtain ⟨x,X,dx,lim⟩:=pick
  obtain ⟨u,rfl⟩:=dx
  have up:=Nat.pos_of_mul_pos_left vp
  have ul:u<x*u:=by simpa using Nat.mul_lt_mul_of_pos_right X.one_lt up
  have sm:=ih u ul (dvd_trans (dvd_mul_left _ _) hv)
  have t:=Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
  rw [add_mul,mul_assoc] at t
  have extra:=Nat.mul_le_mul_left (2*L) (show 1≤u from up)
  rw [mul_one] at extra
  omega
private lemma ar {B K L S M W A p:ℕ}
  (rel:B*M=A*5) (dn:A.Coprime 5) (d3:3∣A)
  (mx:bounded (W*p) M) (cm:M<W*W) (dp:p∣M) (pp:0<p) (pw:p≤W) (step:K*W+2*L≤S)
  (ds:List ℕ) (cert:ae B K L S 0 0 ds)
  (b:Finset ℕ) (sb: ∀d∈b,d∣B) (hb:an b L) (wi:K+2*L≤wt b)
  (dm:2*B+5*L≤5*S)
  (small: ∀E:ℕ,0<E->6∣E->E<L->2*A*5+E=sig (A*5)->ai b E)
  (hw:(B*M).Weird) (cp: ∀d∈(B*M).properDivisors,d.Deficient):False:=by
 have np:=hw.1.pos
 have mp:=Nat.pos_of_mul_pos_left np
 have sub:b⊆(B*M).divisors:=by
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M,np.ne'⟩
 classical
 let family:=(B*M).divisors.powerset.filter (fun u=>an u L)
 have ab:b∈family:=mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
 obtain ⟨z,hz,aa⟩:=exists_max_image family wt ⟨b,ab⟩
 obtain ⟨dx,bz⟩:=mem_filter.mp hz
 have a2:=mem_powerset.mp dx
 have closed (x) (hx:x∣B*M) (bound:x+2*L≤wt z):x∈z:=by
  by_contra ah
  have dt:x∈(B*M).divisors:=Nat.mem_divisors.mpr ⟨hx,np.ne'⟩
  have hh:=aa (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
   (insert_subset dt a2),Qm ah bz (by omega)⟩)
  have pos:=Nat.pos_of_dvd_of_pos hx np
  rw [show wt (insert x z)=x+wt z from sum_insert ah] at hh
  omega
 have full:=EP closed (wi.trans (aa b ab)) step ds cert mx cm dp pp pw mp
 have bb:B*M<wt (B*M).properDivisors:=hw.1
 obtain ⟨E,hE⟩:=Nat.exists_eq_add_of_le bb.le
 have he:2*A*5+E=sig (A*5):=by
  unfold sig;rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,<-rel]
  unfold wt at hE
  omega
 have val:=he
 rw [a7 dn,show sig 5=6 by decide] at val
 have dy:=ag np (by decide:1<5) (show A*5∣B*M by rw [rel]) cp
 have h6:6∣E:=by omega
 have da:=Nat.mul_le_mul_right M dm
 rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at da
 have lm:=Nat.mul_le_mul_left L (show 1≤M from mp)
 rw [mul_one] at lm
 have rep: ∃w⊆(B*M).divisors,wt w=E:=by
  by_cases df:L≤E
  ·obtain ⟨w,a1,e⟩:=bz E df (by omega)
   exact ⟨w,a1.trans a2,e⟩
  ·obtain ⟨w,a1,e⟩:=small E (by omega) h6 (by omega) he
   exact ⟨w,a1.trans sub,e⟩
 obtain ⟨w,a1,e⟩:=rep
 have sp:w⊆(B*M).properDivisors:=by
  intro x hx
  apply Nat.mem_properDivisors.mpr
  have le:x≤wt w:=single_le_sum (f:=fun i=>i) (fun i _=>Nat.zero_le _) hx
  exact ⟨(Nat.mem_divisors.mp (a1 hx)).1,by omega⟩
 apply hw.2
 refine ⟨np,(B*M).properDivisors\w,sdiff_subset,?_⟩
 have eq:=sum_sdiff (f:=fun i=>i) sp
 unfold wt at e hE
 omega
private def start:Finset ℕ:={1,3,5,13,15,19,23,39,43}
private lemma initial:an start 31:=by
 intro i lo hi
 change i+31≤161 at hi
 have u:i≤130:=by omega
 interval_cases i
 ·exact ⟨{3,5,23},by decide,by decide⟩
 ·exact ⟨{13,19},by decide,by decide⟩
 ·exact ⟨{1,13,19},by decide,by decide⟩
 ·exact ⟨{15,19},by decide,by decide⟩
 ·exact ⟨{1,15,19},by decide,by decide⟩
 ·exact ⟨{13,23},by decide,by decide⟩
 ·exact ⟨{1,13,23},by decide,by decide⟩
 ·exact ⟨{15,23},by decide,by decide⟩
 ·exact ⟨{39},by decide,by decide⟩
 ·exact ⟨{1,39},by decide,by decide⟩
 ·exact ⟨{3,15,23},by decide,by decide⟩
 ·exact ⟨{3,39},by decide,by decide⟩
 ·exact ⟨{43},by decide,by decide⟩
 ·exact ⟨{1,43},by decide,by decide⟩
 ·exact ⟨{1,5,39},by decide,by decide⟩
 ·exact ⟨{3,43},by decide,by decide⟩
 ·exact ⟨{1,3,43},by decide,by decide⟩
 ·exact ⟨{5,43},by decide,by decide⟩
 ·exact ⟨{1,5,43},by decide,by decide⟩
 ·exact ⟨{3,5,19,23},by decide,by decide⟩
 ·exact ⟨{3,5,43},by decide,by decide⟩
 ·exact ⟨{13,39},by decide,by decide⟩
 ·exact ⟨{1,13,39},by decide,by decide⟩
 ·exact ⟨{15,39},by decide,by decide⟩
 ·exact ⟨{1,15,39},by decide,by decide⟩
 ·exact ⟨{13,43},by decide,by decide⟩
 ·exact ⟨{1,13,43},by decide,by decide⟩
 ·exact ⟨{15,43},by decide,by decide⟩
 ·exact ⟨{1,15,43},by decide,by decide⟩
 ·exact ⟨{1,3,13,43},by decide,by decide⟩
 ·exact ⟨{3,15,43},by decide,by decide⟩
 ·exact ⟨{19,43},by decide,by decide⟩
 ·exact ⟨{1,19,43},by decide,by decide⟩
 ·exact ⟨{1,5,15,43},by decide,by decide⟩
 ·exact ⟨{3,19,43},by decide,by decide⟩
 ·exact ⟨{23,43},by decide,by decide⟩
 ·exact ⟨{1,23,43},by decide,by decide⟩
 ·exact ⟨{1,5,19,43},by decide,by decide⟩
 ·exact ⟨{3,23,43},by decide,by decide⟩
 ·exact ⟨{1,3,23,43},by decide,by decide⟩
 ·exact ⟨{5,23,43},by decide,by decide⟩
 ·exact ⟨{1,5,23,43},by decide,by decide⟩
 ·exact ⟨{15,19,39},by decide,by decide⟩
 ·exact ⟨{1,15,19,39},by decide,by decide⟩
 ·exact ⟨{13,19,43},by decide,by decide⟩
 ·exact ⟨{1,13,19,43},by decide,by decide⟩
 ·exact ⟨{15,19,43},by decide,by decide⟩
 ·exact ⟨{1,15,19,43},by decide,by decide⟩
 ·exact ⟨{13,23,43},by decide,by decide⟩
 ·exact ⟨{1,13,23,43},by decide,by decide⟩
 ·exact ⟨{15,23,43},by decide,by decide⟩
 ·exact ⟨{39,43},by decide,by decide⟩
 ·exact ⟨{1,39,43},by decide,by decide⟩
 ·exact ⟨{3,15,23,43},by decide,by decide⟩
 ·exact ⟨{3,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,39,43},by decide,by decide⟩
 ·exact ⟨{5,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,19,23,43},by decide,by decide⟩
 ·exact ⟨{3,5,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,5,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,13,15,19,39},by decide,by decide⟩
 ·exact ⟨{3,5,19,23,43},by decide,by decide⟩
 ·exact ⟨{13,15,23,43},by decide,by decide⟩
 ·exact ⟨{13,39,43},by decide,by decide⟩
 ·exact ⟨{1,13,39,43},by decide,by decide⟩
 ·exact ⟨{15,39,43},by decide,by decide⟩
 ·exact ⟨{1,15,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,13,39,43},by decide,by decide⟩
 ·exact ⟨{3,15,39,43},by decide,by decide⟩
 ·exact ⟨{19,39,43},by decide,by decide⟩
 ·exact ⟨{1,19,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,15,39,43},by decide,by decide⟩
 ·exact ⟨{3,19,39,43},by decide,by decide⟩
 ·exact ⟨{23,39,43},by decide,by decide⟩
 ·exact ⟨{1,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,19,39,43},by decide,by decide⟩
 ·exact ⟨{3,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,23,39,43},by decide,by decide⟩
 ·exact ⟨{5,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,23,39,43},by decide,by decide⟩
 ·exact ⟨{3,13,15,19,23,39},by decide,by decide⟩
 ·exact ⟨{3,5,23,39,43},by decide,by decide⟩
 ·exact ⟨{13,19,39,43},by decide,by decide⟩
 ·exact ⟨{1,13,19,39,43},by decide,by decide⟩
 ·exact ⟨{15,19,39,43},by decide,by decide⟩
 ·exact ⟨{1,15,19,39,43},by decide,by decide⟩
 ·exact ⟨{13,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,13,23,39,43},by decide,by decide⟩
 ·exact ⟨{15,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,15,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,13,23,39,43},by decide,by decide⟩
 ·exact ⟨{3,15,23,39,43},by decide,by decide⟩
 ·exact ⟨{19,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,19,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,15,23,39,43},by decide,by decide⟩
 ·exact ⟨{3,19,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,3,19,23,39,43},by decide,by decide⟩
 ·exact ⟨{5,19,23,39,43},by decide,by decide⟩
 ·exact ⟨{1,5,19,23,39,43},by decide,by decide⟩
private def aF:List ℕ:=[1,3,5,13,15,19,23,39,43,47,57,65,69,95,115,129,141,195,215,235,247,285,299,345,437,559,611,645,705,741,817,893,897,989,1081,1235,1311,1495,1677,1833,2021,2185,2451,2679,2795,2967,3055,3243,3705,4085,4465,4485,4945,5405,5681,6063,6555,8385,9165,10105,10621,11609,12255,12857,13395,14053,14835,16215,17043,18791,20539,26273,28405,30315,31863,34827,38399,38571,42159,46483,53105,56373,58045,61617,64285,70265,78819,85215,93955,102695,115197,131365,139449,159315,174135,191995,192855,210795,232415,244283,267007,281865,308085,394095,499187,575985,604279,697245,732849,801021,883177,1221415,1335035,1497561,1812837,2495935,2649531,3021395,3664245,4005105,4415885,7487805,9064185,11481301,13247655,34443903,57406505]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma Sk:ae 172219515 39 31 168403845 0 0 aF:=by decide
private lemma aw {A E:ℕ} (hE:0<E) (h6:6∣E) (lo:E<50)
  (he:2*A*5+E=sig (A*5)) (ho:Odd A) (mult:12∣sig (A*5))
  (ne:sig (A*5)≠2*(A*5)+30):E=6\/E=18\/E=42:=by
 obtain ⟨v,hv⟩:=ho
 omega
set_option maxHeartbeats 1300000 in
private lemma Su (p q:ℕ) (P:p.Prime) (Q:q.Prime)
  (hp:49≤p) (hq:p+2≤q)
  (d e f g h a b:ℕ) (hd:0<d) (he:0<e) (hf:0<f) (hg:0<g) (hh:0<h)
  (ha:0<a) (hb:0<b):
  let n:=15*13^d*19^e*23^f*43^g*47^h*p^a*q^b
  n<10^21->n.Weird->(∀z∈n.properDivisors,z.Deficient)->False:=by
 intro n top hw a1
 let N:=5*13^d*19^e*23^f*43^g*47^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 47 h
 let m:=p^a*q^b
 have em:n=3*N*m:=by unfold n N m;ring
 rw [em] at top hw a1
 have vl:172219515≤3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
   (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 47))
 have pm:p≤q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:49^2≤ m:=by rw [sq];exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a≤6:=by
  by_contra! high
  have low:49^8≤ m:=by
   rw [show 49^8=49^7*49 by decide]
   exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
  exact (by decide:(10:ℕ)^21≤172219515*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have aa {x:ℕ} (X:x.Prime) (lo:49≤x):(3*N).Coprime x:=by
  have sm {i:ℕ} (l:0< i) (u:i<49):i.Coprime x:=
   (X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd l h;omega)).symm
  exact (sm (i:=3) (by decide) (by decide)).mul_left
   ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N)=6*D:=by
  have base:sig 15=24:=by decide
  rw [show 3*N=15*13^d*19^e*23^f*43^g*47^h by unfold N;ring]
  unfold D
  rw [a7 (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (47^h) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right;exact (by decide)),base,
   a8 (by norm_num:Nat.Prime 13),
   a8 (by norm_num:Nat.Prime 19),
   a8 (by norm_num:Nat.Prime 23),
   a8 (by norm_num:Nat.Prime 43),
   a8 (by norm_num:Nat.Prime 47)]
  ring
 have sys:sig (3*N*m)=6*D*(geomSum p a*geomSum q b):=by
  have cm:(3*N).Coprime m:=((aa P hp).pow_right _).mul_right ((aa Q (by omega)).pow_right _)
  rw [a7 cm,sv]
  unfold m
  rw [a7 ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),a8 P,a8 Q]
 have dt:D<N:=by
  have lo:1<p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
  have s:=ag hw.1.pos lo (show 3*N*p^a∣3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) a1
  rw [sv] at s
  clear* -s;omega
 have df:D*geomSum p a<N*p^a:=by
  have lo:1<q^b:=by omega
  have ss:=ag hw.1.pos lo (show 3*N*p^a*q^b∣3*N*m by rw [mul_assoc]) a1
  rw [a7 ((aa P hp).pow_right _),sv,a8 P] at ss
  nlinarith only [ss]
 have cert:O N D []:=row d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*49^2<10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨bz,da⟩:=cert lim dt
 have ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b):=by
  have a2:2*(3*N*m)<sig (3*N*m):=by
   have up:3*N*m<wt (3*N*m).properDivisors:=hw.1
   unfold sig;rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
   unfold wt at up;clear* -up;omega
  rw [sys] at a2
  unfold m at a2
  nlinarith only [a2]
 have le:=S7 bz hp (by omega:p<q) ha hb dt df top ab 172219515 vl (by decide)
 have mult:12∣sig (3*N*m):=by
  rw [sys]
  have x:2∣D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m)≠2*(3*N*m)+30:=by
  intro eq
  rw [sys] at eq
  unfold m at eq top
  refine da a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (au hb Q.one_lt)
  ·intro u lu
   have t:=Nat.mul_le_mul (af lu a) (af (show u+1≤q by omega) b)
   convert t using 1<;>ring
  ·convert top using 1<;>ring
  ·nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*47^(h-1)*m
 have en:3*N*m=172219515*M:=by
  unfold N M
  conv_lhs=>rw [<-Nat.sub_add_cancel hd,<-Nat.sub_add_cancel he,<-Nat.sub_add_cancel hf,<-Nat.sub_add_cancel hg,<-Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
  ring
 rw [en] at hw a1 top mult ne
 have small:M<3000000*3000000:=by clear* -top;omega
 have dm:m≤M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p≤3000000:=by
  have lc:p*p≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
  by_contra! high
  exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=ac
  (ac (ac (ac (ac (a9 (by norm_num:Nat.Prime 13) (by omega) _)
   (a9 (by norm_num:Nat.Prime 19) (by omega) _)) (a9 (by norm_num:Nat.Prime 23) (by omega) _))
   (a9 (by norm_num:Nat.Prime 43) (by omega) _)) (a9 (by norm_num:Nat.Prime 47) (by omega) _))
  (ac (a9 P (by omega) _) (a9 Q le _))
 have dp:p∣M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5<x):x.Coprime 5:=
  X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd (by decide:0<5) h;omega)
 have co:(34443903*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
  (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
   (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:172219515*M=34443903*M*5:=by ring
 rw [rel] at ne mult
 refine ar rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
  aF Sk start (by decide) initial (by decide) (by decide) ?_ hw a1
 intro E pos h6 lo hE
 have d3:Odd (34443903*M):=(show Odd 34443903 by decide).mul
  (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
   (show Odd 43 by decide).pow).mul (show Odd 47 by decide).pow).mul
   ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have bb:E<50:=by omega
 rcases aw pos h6 bb hE d3 mult ne with rfl|rfl|rfl
 ·exact ⟨{1,5},by decide,by decide⟩
 ·exact ⟨{5,13},by decide,by decide⟩
 ·exact ⟨{3,39},by decide,by decide⟩
private lemma Sj:
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(47,1,false)] 49 2 (10^21):=by
 intro a1 xs ys h _
 rcases h with ⟨df,ht,cp⟩
 obtain ⟨⟨p0,e0⟩, _,⟨_,rfl,h6,g0⟩,dm,rfl⟩:=List.forall₂_cons_left_iff.mp df
 obtain ⟨⟨p1,e1⟩, _,⟨_,rfl,hh,g1⟩,dn,rfl⟩:=List.forall₂_cons_left_iff.mp dm
 obtain ⟨⟨p2,e2⟩, _,⟨_,rfl,ab,g2⟩,ds,rfl⟩:=List.forall₂_cons_left_iff.mp dn
 obtain ⟨⟨p3,e3⟩, _,⟨_,rfl,ah,g3⟩,dt,rfl⟩:=List.forall₂_cons_left_iff.mp ds
 obtain ⟨⟨p4,e4⟩, _,⟨_,rfl,bb,g4⟩,dx,rfl⟩:=List.forall₂_cons_left_iff.mp dt
 obtain ⟨⟨p5,e5⟩, _,⟨_,rfl,bz,g5⟩,dy,rfl⟩:=List.forall₂_cons_left_iff.mp dx
 obtain ⟨⟨p6,e6⟩, _,⟨_,rfl,cm,g6⟩,dz,rfl⟩:=List.forall₂_cons_left_iff.mp dy
 obtain rfl:=List.forall₂_nil_left_iff.mp dz
 obtain ⟨⟨p,a⟩, _,rfl,d3⟩:=List.length_eq_succ_iff.mp cp
 obtain ⟨⟨q,b⟩, _,rfl,da⟩:=List.length_eq_succ_iff.mp d3
 obtain rfl:=List.length_eq_zero_iff.mp da
 simp only [List.foldr_cons,List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eu:1=e0:=g0 rfl
 have h3:1=e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n=15*13^e2*19^e3*23^e4*43^e5*47^e6*p^a*q^b:=by simp [n];ring
 rw [en] at top hw hd
 exact Su p q P Q hp hq e2 e3 e4 e5 e6 a b ab ah bb bz cm ha hb top hw hd
theorem Sf:OMA.aj.H1:=Sj
end
section
open Finset
private def aB (N D:ℕ):=max 55 (D/(N-D)+1)
private def ak (N D:ℕ):Prop:=10^21≤3*N*55*(3000000*55)\/N≤D\/
 let u:=aB N D
 D*(u+1)*(3000000*55+1)≤N*u*(3000000*55)/\(N*u^2≤D*(1+u+u^2)\/D*(1+u+u^2)*(3000000*55+1)≤N*u^2*(3000000*55))
private instance (N D:ℕ):Decidable (ak N D):=by unfold ak;infer_instance
set_option maxRecDepth 4500 in
private lemma M5 {N D p q a b:ℕ} (ok:ak N D) (lo:55≤p) (pl:p<q)
  (aa:0<a) (bb:0<b) (dt:D<N) (a1:D*geomSum p a<N*p^a)
  (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
  (B:ℕ) (low:B≤3*N) (sz:10^21≤B*55^3*(3000000*55)):
  q≤3000000*p:=by
 by_contra! h
 have tq:3000000*55≤q:=by omega
 have pp:55≤p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*55≤q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|bz|a2
 ·rw [mul_assoc] at size
  exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 ·exact dt.not_ge bz
 have sm:a+b≤3:=by
  by_contra! bad
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
  have le:55^3≤p^a*q^k:=by
   refine (Nat.pow_le_pow_right (by decide:0<55) (show 3≤a+k by omega)).trans ?_
   rw [pow_add]
   exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ,<-mul_assoc (p^a)]
   at top
  rw [<-mul_assoc] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
  by_contra! hb
  have le:55^3≤p^a*q^(b-1):=by
   have l:55^2≤q^(b-1):=
    le_trans (by rw [sq];omega) (Nat.le_self_pow (by omega) q)
   rw [show 55^3=55*55^2 by decide];exact Nat.mul_le_mul pp l
  conv_rhs at sz=>rw [mul_assoc]
  have eq:q^b=q^(b-1)*q:=by rw [<-pow_succ,Nat.sub_add_cancel bb]
  rw [eq,<-mul_assoc (p^a)] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=aB N D
 have ul:55≤u:=le_max_left _ _
 have pu:u≤p:=by
  apply max_le lo
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
  have e:=Nat.sub_add_cancel dt.le
  rcases show a=1\/a=2 by omega with rfl|rfl
  ·norm_num [geomSum] at a1
   nlinarith only [a1,congrArg (fun x=>p*x) e]
  ·norm_num [geomSum] at a1
   by_contra! nh
   nlinarith only [a1,Nat.mul_le_mul_left p nh,congrArg (fun x=>p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*55+1)≤N*p^a*(3000000*55):=by
  have t:D*(u+1)*(3000000*55+1)≤N*u*(3000000*55):=a2.1
  rcases pu.eq_or_lt with eu|lu
  ·rw [<-eu] at a1⊢
   rcases show a=1\/a=2 by omega with rfl|rfl
   ·simpa [geomSum,add_comm] using t
   ·norm_num [geomSum] at a1⊢
    exact a2.2.resolve_left a1.not_ge
  have ah:=af lu a
  have z:=Nat.mul_le_mul_left (D*(3000000*55+1)) ah
  have w:=Nat.mul_le_mul_right (p^a) t
  apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
  nlinarith only [z,w]
 have z:=Nat.mul_le_mul a1.le (show q-3000000*55≤q-3000000*55 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x=>D*geomSum p a*x) e,congrArg (fun x=>N*p^a*x) e]
private def a5 (N D a:ℕ):= ∀p m v:ℕ,55≤p->p.Prime->p≤ m->D*geomSum p a<N*p^a->(∀u:ℕ,u+1≤p->u^2*(geomSum p a*v)≤(u+1)^2*(p^a*m))->3*(N*p^a)*m<10^21->N*p^a*m+5=D*geomSum p a*v->m<v/\v-m∣m-1->False
private lemma a6 {N D a n:ℕ} (s:safe N D a 55 n)
  (a2:10^21≤3*(N*(55+2*n)^a)*(55+2*n)\/D*(55+2*n)^2≤N*(54+2*n)^2):a5 N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p<55+2*n:=by
  by_contra! h
  rcases a2 with size|ratio
  ·exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
    (Nat.pow_le_pow_left h _))) (h.trans pm)))
  ·have b:=rt (54+2*n) (by omega)
   rw [show 54+2*n+1=55+2*n by omega] at b
   have z:=Nat.mul_le_mul_left D b
   have w:=Nat.mul_le_mul_right (p^a*m) ratio
   have e:=congrArg (fun x=>(54+2*n)^2*x) eq
   have pos:0<(54+2*n)^2:=by positivity
   nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have a1:=s (k-27) (by omega)
 rw [show 55+2*(k-27)=p by omega] at a1
 exact a1 ⟨P,df,m,v,top,eq,ad⟩
private def az (N D:ℕ):=D<N->ak N D/\ ∀a:ℕ,0<a->a≤6->a5 N D a
private lemma U {N D:ℕ} (x:ℕ) (h:ak N D/\(N≤D\/D*55^2≤N*54^2\/(¬x∣5/\x∣N/\x∣D)\/(0<x/\x<period D/\N*x%D=5/\10^21≤3*N*(period D-x)))):az N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with a2|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,a1⟩
 ·exact False.elim (dt.not_ge a2)
 ·exact a6 (n:=0) (by intro i hi;omega) (Or.inr low)
 ·intro p m v _ _ _ _ _ _ eq _
  have dn:x∣N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz:x∣N*p^a*m+5:=eq▸dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)
 ·intro p m v _ _ _ _ _ top eq _
  rw [mul_assoc N,mul_assoc D] at eq
  obtain ⟨k,hk⟩:=ao eq inv
  have le:1≤k:=by
   by_contra! h
   rw [show k=0 by omega,mul_zero] at hk
   omega
  have l:=Nat.mul_le_mul_left (period D) le
  rw [mul_one,<-hk] at l
  rw [mul_assoc 3,mul_assoc N,<-mul_assoc 3] at top
  exact top.not_ge (a1.trans (Nat.mul_le_mul_left _ (by omega)))
private def R (N D:ℕ):List ℕ->Prop
 | []=>3*N*55^2<10^21->az N D
 | x::xs=> ∀e:ℕ,1≤e->0<x->R (N*x^e) (D*geomSum x e) xs
private def ap (N D x k:ℕ) (xs:List ℕ):= ∀e:ℕ,k≤e->0<x->R (N*x^e) (D*geomSum x e) xs
private lemma Qk {N D:ℕ} (xs:List ℕ) (size:10^21≤3*N*55^2):R N D xs:=by
 induction xs generalizing N D with
 | nil=>exact fun h=>False.elim (size.not_gt h)
 | cons x xs ih=>
  intro e h hx
  apply ih
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma H {N D x k:ℕ} {xs:List ℕ} (size:10^21≤3*(N*x^k)*55^2):ap N D x k xs:=by
 intro e h hx
 apply Qk
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
  (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma r {N D x k:ℕ} {xs:List ℕ}
  (a1:R (N*x^k) (D*geomSum x k) xs) (a2:ap N D x (k+1) xs):
  ap N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 ·exact a1
 ·exact a2 _ lt hx
private lemma G {N D x:ℕ} {xs:List ℕ}
  (h:ap N D x 1 xs):R N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i1:safe 64734995 63866880 1 55 47:=Z 64734995 63866880 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(849362761,64),(3,0),(982639997,58),(5,0),(3,0),(531471071,50),(7,0),(3,0),(5,0),(1174503655,43),(3,0),(1241557883,40),(65,0),(3,0),(388344917,35),(36689731,33),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(676394233,25),(3,0),(1008715181,23),(7,0),(3,0),(115,0),(1721473141,21),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma eP:a5 64734995 63866880 1:=a6 (n:=47) i1 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i4:safe 64734995 63866880 2 55 47:=Z 64734995 63866880 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(82030994935,0),(7,0),(3,0),(5,0),(87645632071,0),(3,0),(111371849311,0),(130479488119,0),(3,0),(65,0),(60889262191,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(176235269767,0),(3,0),(191508298255,0),(7,0),(3,0),(14245856599,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma eR:a5 64734995 63866880 2:=a6 (n:=47) i4 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i7:safe 64734995 63866880 3 55 47:=Z 64734995 63866880 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(3638842650601,0),(3,0),(3445,0),(5,0),(3,0),(594481678031,0),(7,0),(3,0),(5,0),(2001983281063,0),(3,0),(7768391298419,0),(65,0),(3,0),(4298694624893,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(351943831033,0),(3,0),(7350833611397,0),(7,0),(3,0),(115,0),(2342541359581,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma eT:a5 64734995 63866880 3:=a6 (n:=47) i7 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ia:safe 64734995 63866880 4 55 47:=Z 64734995 63866880 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(331748704294471,0),(3,0),(514311029984791,0),(5,0),(3,0),(737177087435623,0),(7,0),(3,0),(5,0),(911998568563975,0),(3,0),(1304594987246839,0),(1388213361506407,0),(3,0),(1148720574719671,0),(1602051720322327,0),(3,0),(232261649754439,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1218453936522631,0),(3,0),(2822607038597719,0),(7,0),(3,0),(3075021096446503,0),(2701945681038391,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma eV:a5 64734995 63866880 4:=a6 (n:=47) ia (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma id9:safe 64734995 63866880 5 55 39:=Z 64734995 63866880 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(51034081678168511,0),(7,0),(3,0),(5,0),(53138475214106215,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(8511702305448211,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(464866237817370269,0)] (by decide)
private lemma eX:a5 64734995 63866880 5:=a6 (n:=39) id9 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ii:safe 64734995 63866880 6 55 6:=Z 64734995 63866880 6 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma eZ:a5 64734995 63866880 6:=a6 (n:=6) ii (by decide)
private lemma aJ:R 64734995 63866880 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact eP
 ·exact eR
 ·exact eT
 ·exact eV
 ·exact eX
 ·exact eZ
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma il:safe 3430954735 3386127360 1 55 48:=Z 3430954735 3386127360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5935516997,0),(3,0),(49873107241,0),(5,0),(3,0),(49935049027,0),(7,0),(3,0),(5,0),(59975594027,0),(3,0),(28794772207,0),(65,0),(3,0),(6103842721,0),(50775709847,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8896676405,0),(3,0),(24278752921,0),(7,0),(3,0),(115,0),(40011808577,0),(3,0),(11,0),(5,0),(3,0),(88868310367,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bg:safe 3430954735 3386127360 1 151 1:=Z 3430954735 3386127360 1 151 [(95,0)] (by decide)
private lemma f1:a5 3430954735 3386127360 1:=a6 (n:=49) (join il bg) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ip:safe 3430954735 3386127360 2 55 48:=Z 3430954735 3386127360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3761780028155,0),(7,0),(3,0),(5,0),(3105836728331,0),(3,0),(4155861286595,0),(3719884895099,0),(3,0),(65,0),(5306017932947,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4413020537675,0),(3,0),(5215907097011,0),(7,0),(3,0),(687996145883,0),(65,0),(3,0),(11,0),(5,0),(3,0),(11996518474019,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bi:safe 3430954735 3386127360 2 151 1:=Z 3430954735 3386127360 2 151 [(2669489105819,0)] (by decide)
private lemma f3:a5 3430954735 3386127360 2:=a6 (n:=49) (join ip bi) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma is:safe 3430954735 3386127360 3 55 48:=Z 3430954735 3386127360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(7372077125477,0),(3,0),(3445,0),(5,0),(3,0),(472673541157747,0),(7,0),(3,0),(5,0),(232097590541291,0),(3,0),(677501167131655,0),(65,0),(3,0),(784130158691881,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(792718183266101,0),(3,0),(980211887735569,0),(7,0),(3,0),(115,0),(1441672308144137,0),(3,0),(11,0),(5,0),(3,0),(563963607959767,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bk:safe 3430954735 3386127360 3 151 1:=Z 3430954735 3386127360 3 151 [(1235,0)] (by decide)
private lemma f5:a5 3430954735 3386127360 3:=a6 (n:=49) (join is bk) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iv:safe 3430954735 3386127360 4 55 48:=Z 3430954735 3386127360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(15336552320538635,0),(3,0),(29986705247805083,0),(5,0),(3,0),(23314168702229675,0),(7,0),(3,0),(5,0),(16323370271580107,0),(3,0),(42501765058912763,0),(37405949266232747,0),(3,0),(19068350521253051,0),(52884692731253147,0),(3,0),(87111981030169355,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(94530060744800843,0),(3,0),(28278171729768923,0),(7,0),(3,0),(78443386724398187,0),(131250487043521595,0),(3,0),(11,0),(5,0),(3,0),(244814610163726523,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bm:safe 3430954735 3386127360 4 151 1:=Z 3430954735 3386127360 4 151 [(261709823732493803,0)] (by decide)
private lemma f7:a5 3430954735 3386127360 4:=a6 (n:=49) (join iv bm) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iy:safe 3430954735 3386127360 5 55 7:=Z 3430954735 3386127360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma f9:a5 3430954735 3386127360 5:=a6 (n:=7) iy (by decide)
private lemma fb:a5 3430954735 3386127360 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aL:R 3430954735 3386127360 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact f1
 ·exact f3
 ·exact f5
 ·exact f7
 ·exact f9
 ·exact fb
private lemma ly:R 1221415 1182720 [53]:=G (r aJ (r aL (r (fun _=>U 11743471231 (by decide)) (r (fun _=>U 863804126819 (by decide)) (r (fun _=>U 37938542906167 (by decide)) (r (fun _=>U 2810847733712699 (by decide)) (H (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iB:safe 2783604785 2747727360 1 55 48:=Z 2783604785 2747727360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(2463707227,0),(3,0),(43792620791,0),(5,0),(3,0),(7867580957,0),(7,0),(3,0),(5,0),(40961933365,0),(3,0),(47479480817,0),(65,0),(3,0),(56095602047,0),(15549467977,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2571053419,0),(3,0),(7862152583,0),(7,0),(3,0),(115,0),(28917045727,0),(3,0),(11,0),(5,0),(3,0),(494851457,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bo:safe 2783604785 2747727360 1 151 2:=Z 2783604785 2747727360 1 151 [(95,0),(3,0)] (by decide)
private lemma fd:a5 2783604785 2747727360 1:=a6 (n:=50) (join iB bo) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iE:safe 2783604785 2747727360 2 55 48:=Z 2783604785 2747727360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3757522206565,0),(7,0),(3,0),(5,0),(3823757437525,0),(3,0),(2988653523613,0),(1885757810917,0),(3,0),(65,0),(2369167643341,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(365961276181,0),(3,0),(7536895779757,0),(7,0),(3,0),(8804203128709,0),(65,0),(3,0),(11,0),(5,0),(3,0),(10300307449405,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bq:safe 2783604785 2747727360 2 151 2:=Z 2783604785 2747727360 2 151 [(252772435141,0),(3,0)] (by decide)
private lemma ff:a5 2783604785 2747727360 2:=a6 (n:=50) (join iE bq) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iH:safe 2783604785 2747727360 3 55 48:=Z 2783604785 2747727360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(257025423815227,0),(3,0),(3445,0),(5,0),(3,0),(356102881813997,0),(7,0),(3,0),(5,0),(385340939582581,0),(3,0),(543060168412121,0),(65,0),(3,0),(195540764456951,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1022218355201131,0),(3,0),(1047685104644111,0),(7,0),(3,0),(115,0),(3652227060247,0),(3,0),(11,0),(5,0),(3,0),(237253892104457,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bs:safe 2783604785 2747727360 3 151 2:=Z 2783604785 2747727360 3 151 [(1235,0),(3,0)] (by decide)
private lemma fh:a5 2783604785 2747727360 3:=a6 (n:=50) (join iH bs) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iK:safe 2783604785 2747727360 4 55 48:=Z 2783604785 2747727360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(10242636238600789,0),(3,0),(24898909262330821,0),(5,0),(3,0),(25975332076126645,0),(7,0),(3,0),(5,0),(25763463976822933,0),(3,0),(20072677695629413,0),(7197419166208693,0),(3,0),(28137095235656101,0),(34379962000025797,0),(3,0),(83168448733791061,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65309547894802453,0),(3,0),(96335666505216133,0),(7,0),(3,0),(144448919733797365,0),(41227371032068645,0),(3,0),(11,0),(5,0),(3,0),(228965436333062053,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bu:safe 2783604785 2747727360 4 151 2:=Z 2783604785 2747727360 4 151 [(225227833475385973,0),(3,0)] (by decide)
private lemma fj:a5 2783604785 2747727360 4:=a6 (n:=50) (join iK bu) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iN:safe 2783604785 2747727360 5 55 8:=Z 2783604785 2747727360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma fl:a5 2783604785 2747727360 5:=a6 (n:=8) iN (by decide)
private lemma fn:a5 2783604785 2747727360 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aN:R 2783604785 2747727360 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fd
 ·exact ff
 ·exact fh
 ·exact fj
 ·exact fl
 ·exact fn
private lemma lA:R 52520845 50883840 [53]:=G (r aN (r (fun _=>U 24911041121 (by decide)) (r (fun _=>U 96778727677 (by decide)) (r (fun _=>U 5977466539433 (by decide)) (r (fun _=>U 2155435191025957 (by decide)) (H (by decide)))))))
private lemma lC:R 2258396335 2188032000 [53]:=G (r (fun _=>U 11511465151 (by decide)) (r (fun _=>U 87977922467 (by decide)) (r (fun _=>U 60062915429239 (by decide)) (r (fun _=>U 807910209559163 (by decide)) (H (by decide))))))
private lemma lE:R 97111042405 94085402880 [53]:=G (r (fun _=>U 1001659008445 (by decide)) (r (fun _=>U 52656309265001 (by decide)) (r (fun _=>U 2181832087275493 (by decide)) (H (by decide)))))
private lemma lG:R 4175774823415 4045672350720 [53]:=G (r (fun _=>U 65 (by decide)) (r (fun _=>U 65 (by decide)) (H (by decide))))
private lemma lI:R 179558317406845 173963911107840 [53]:=G (r (fun _=>U 713211337635493 (by decide)) (H (by decide)))
private lemma wS:R 28405 26880 [43,53]:=G (r ly (r lA (r lC (r lE (r lG (r lI (r (G (H (by decide))) (H (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iU:safe 1488904885 1471599360 1 55 48:=Z 1488904885 1471599360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(14422312057,0),(7,0),(3,0),(5,0),(18603422129,0),(3,0),(10156055101,0),(65,0),(3,0),(23383832179,0),(4593531317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(32957320559,0),(3,0),(28832547547,0),(7,0),(3,0),(115,0),(14909086547,0),(3,0),(11,0),(5,0),(3,0),(7962820237,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bB:safe 1488904885 1471599360 1 151 11:=Z 1488904885 1471599360 1 151 [(95,0),(3,0),(5,0),(9240506117,0),(3,0),(7,0),(34872739259,0),(3,0),(32493606535,0),(13,0),(3,0)] (by decide)
private lemma fp:a5 1488904885 1471599360 1:=a6 (n:=59) (join iU bB) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iX:safe 1488904885 1471599360 2 55 48:=Z 1488904885 1471599360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(628468835873,0),(7,0),(3,0),(5,0),(1786419091025,0),(3,0),(647604273401,0),(156644537249,0),(3,0),(65,0),(3330668420969,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1855130546705,0),(3,0),(785443047113,0),(7,0),(3,0),(915017935553,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3311963850521,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bD:safe 1488904885 1471599360 2 151 11:=Z 1488904885 1471599360 2 151 [(4441998383873,0),(3,0),(5,0),(3310244462729,0),(3,0),(7,0),(95,0),(3,0),(837092247329,0),(13,0),(3,0)] (by decide)
private lemma fr:a5 1488904885 1471599360 2:=a6 (n:=59) (join iX bD) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j0:safe 1488904885 1471599360 3 55 48:=Z 1488904885 1471599360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(171461565142537,0),(7,0),(3,0),(5,0),(214804141688561,0),(3,0),(279687023302405,0),(65,0),(3,0),(254604101156491,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(190689831418991,0),(3,0),(169745500780483,0),(7,0),(3,0),(115,0),(154275850945067,0),(3,0),(11,0),(5,0),(3,0),(269705869381237,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bF:safe 1488904885 1471599360 3 151 11:=Z 1488904885 1471599360 3 151 [(1235,0),(3,0),(5,0),(57104496645341,0),(3,0),(7,0),(487297316745059,0),(3,0),(825796683846391,0),(13,0),(3,0)] (by decide)
private lemma ft:a5 1488904885 1471599360 3:=a6 (n:=59) (join j0 bF) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j3:safe 1488904885 1471599360 4 55 48:=Z 1488904885 1471599360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1230236895013169,0),(7,0),(3,0),(5,0),(2962382490090641,0),(3,0),(309655296734753,0),(3863309272826417,0),(3,0),(8969025749242721,0),(17268376934170625,0),(3,0),(4041320870806865,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30014628839314961,0),(3,0),(78120388380110273,0),(7,0),(3,0),(82077773730512753,0),(71708045281012961,0),(3,0),(11,0),(5,0),(3,0),(34620230144495969,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bH:safe 1488904885 1471599360 4 151 11:=Z 1488904885 1471599360 4 151 [(128614183335600113,0),(3,0),(5,0),(117963778946661953,0),(3,0),(7,0),(158064700102318913,0),(3,0),(11298080245709105,0),(13,0),(3,0)] (by decide)
private lemma fv:a5 1488904885 1471599360 4:=a6 (n:=59) (join j3 bH) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j6:safe 1488904885 1471599360 5 55 12:=Z 1488904885 1471599360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma fx:a5 1488904885 1471599360 5:=a6 (n:=12) j6 (by decide)
private lemma fz:a5 1488904885 1471599360 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aP:R 1488904885 1471599360 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fp
 ·exact fr
 ·exact ft
 ·exact fv
 ·exact fx
 ·exact fz
private lemma lK:R 28092545 27251840 [53]:=G (r aP (r (fun _=>U 1415082477 (by decide)) (r (fun _=>U 618107480537 (by decide)) (r (fun _=>U 43253738979733 (by decide)) (r (fun _=>U 891895966359521 (by decide)) (H (by decide)))))))
private lemma lM:R 1207979435 1172448480 [53]:=G (r (fun _=>U 7388096627 (by decide)) (r (fun _=>U 190098173479 (by decide)) (r (fun _=>U 26574910541579 (by decide)) (r (fun _=>U 434981035478719 (by decide)) (H (by decide))))))
private lemma lO:R 51943115705 50415904000 [53]:=G (r (fun _=>U 31323210137 (by decide)) (r (fun _=>U 24325789062229 (by decide)) (r (fun _=>U 249094234789793 (by decide)) (H (by decide)))))
private lemma lQ:R 2233553975315 2167884491360 [53]:=G (r (fun _=>U 12754283787275 (by decide)) (r (fun _=>U 974741538863103 (by decide)) (H (by decide))))
private lemma lS:R 96042820938545 93219033747840 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma wU:R 653315 619360 [43,53]:=G (r lK (r lM (r lO (r lQ (r lS (r (G (H (by decide))) (H (by decide))))))))
private lemma lU:R 646128535 626841600 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))))
private lemma lW:R 27783527005 26968435200 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma lY:R 1194691661215 1159656960000 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma m0:R 51371741432245 49865263526400 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma wW:R 15026245 14246400 [43,53]:=G (r lU (r lW (r lY (r m0 (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide))))))))
private lemma m2:R 14860956305 14417406080 [53]:=G (r (fun _=>U 30126596609 (by decide)) (r (fun _=>U 3815577291037 (by decide)) (r (fun _=>U 408110807445833 (by decide)) (H (by decide)))))
private lemma m4:R 639021121115 620276129760 [53]:=G (r (fun _=>U 2922447398147 (by decide)) (r (fun _=>U 75251332760983 (by decide)) (r (fun _=>U 3366195477274331 (by decide)) (H (by decide)))))
private lemma m6:R 27477908207945 26672201248000 [53]:=G (r (fun _=>U 134544852978953 (by decide)) (r (fun _=>U 4927636029936901 (by decide)) (H (by decide))))
private lemma m8:R 1181550052941635 1146904981332320 [53]:=G (r (fun _=>U 3686801484263195 (by decide)) (H (by decide)))
private lemma wY:R 345603635 327668320 [43,53]:=G (r m2 (r m4 (r m6 (r m8 (r (G (H (by decide))) (H (by decide)))))))
private lemma ma:R 341801995015 331600389120 [53]:=G (r (fun _=>U 65 (by decide)) (r (fun _=>U 65 (by decide)) (r (fun _=>U 65 (by decide)) (H (by decide)))))
private lemma mc:R 14697485785645 14266353104640 [53]:=G (r (fun _=>U 65 (by decide)) (r (fun _=>U 65 (by decide)) (H (by decide))))
private lemma me:R 631991888782735 613460719872000 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma x0:R 7948883605 7536372480 [43,53]:=G (r ma (r mc (r me (r (G (H (by decide))) (H (by decide))))))
private lemma mg:R 7861445885345 7626808999040 [53]:=G (r (fun _=>U 54197027036657 (by decide)) (r (fun _=>U 3711796138178893 (by decide)) (H (by decide))))
private lemma mi:R 338042173069835 328126123526880 [53]:=G (r (fun _=>U 1003408586552723 (by decide)) (H (by decide)))
private lemma x2:R 182824322915 173336568160 [43,53]:=G (r mg (r mi (r (G (H (by decide))) (H (by decide)))))
private lemma mk:R 180813255362935 175416607027200 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma x4:R 4204959427045 3986741068800 [43,53]:=G (r mk (r (G (H (by decide))) (H (by decide))))
private lemma x6:R 96714066822035 91695044583520 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma x8:R 2224423536906805 2108986025422080 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma uB:R 51161741348856515 48506678584708960 [43,53]:=G (H (by decide))
private lemma JV:R 1235 1120 [23,43,53]:=G (r wS (r wU (r wW (r wY (r x0 (r x2 (r x4 (r x6 (r x8 (r uB (H (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jt:safe 1229964905 1216664064 1 55 48:=Z 1229964905 1216664064 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(104207520349,0),(3,0),(10625565689,0),(13,0),(3,0),(70339890935,0),(9109011985,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(89105034047,0),(7,0),(3,0),(23,0),(21620465239,0),(3,0),(11,0),(5,0),(3,0),(17393146889,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bP:safe 1229964905 1216664064 1 151 17:=Z 1229964905 1216664064 1 151 [(19,0),(3,0),(5,0),(43087494433,0),(3,0),(7,0),(25662426271,0),(3,0),(58181818235,0),(13,0),(3,0),(105449395409,0),(5,0),(3,0),(2161919567,0),(13,0),(3,0)] (by decide)
private lemma fN:a5 1229964905 1216664064 1:=a6 (n:=65) (join jt bP) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jw:safe 1229964905 1216664064 2 55 48:=Z 1229964905 1216664064 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(8001844646269,0),(3,0),(12028588218373,0),(11868836744845,0),(3,0),(13,0),(2189844480949,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(8546314963861,0),(7,0),(3,0),(817422131245,0),(13,0),(3,0),(11,0),(5,0),(3,0),(18793118141605,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bS:safe 1229964905 1216664064 2 151 17:=Z 1229964905 1216664064 2 151 [(27487078853485,0),(3,0),(5,0),(11356973290837,0),(3,0),(7,0),(19,0),(3,0),(27378021864205,0),(13,0),(3,0),(1077343165237,0),(5,0),(3,0),(8542203674101,0),(5939315405413,0),(3,0)] (by decide)
private lemma fP:a5 1229964905 1216664064 2:=a6 (n:=65) (join jw bS) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jz:safe 1229964905 1216664064 3 55 48:=Z 1229964905 1216664064 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(162722420069533,0),(3,0),(762251835713825,0),(65,0),(3,0),(28201009455407,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(453473148130823,0),(7,0),(3,0),(115,0),(264635629784143,0),(3,0),(11,0),(5,0),(3,0),(273647920377809,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bV:safe 1229964905 1216664064 3 151 17:=Z 1229964905 1216664064 3 151 [(247,0),(3,0),(5,0),(233296438712857,0),(3,0),(7,0),(774417761713447,0),(3,0),(452258202180395,0),(13,0),(3,0),(1104082878408617,0),(5,0),(3,0),(1240248906593975,0),(13,0),(3,0)] (by decide)
private lemma fR:a5 1229964905 1216664064 3:=a6 (n:=65) (join jz bV) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jC:safe 1229964905 1216664064 4 55 48:=Z 1229964905 1216664064 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(40023865830281149,0),(3,0),(18905982629913613,0),(134703716534282461,0),(3,0),(100244817676589389,0),(117674421949559149,0),(3,0),(34240651478795389,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(62774826971332909,0),(7,0),(3,0),(64635414255517213,0),(260760968522758093,0),(3,0),(11,0),(5,0),(3,0),(169773527777926477,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bY:safe 1229964905 1216664064 4 151 17:=Z 1229964905 1216664064 4 151 [(93107261520236701,0),(3,0),(5,0),(464073971509337773,0),(3,0),(7,0),(828945785309124013,0),(3,0),(627181501007400925,0),(13,0),(3,0),(697486236663836269,0),(5,0),(3,0),(205552876456134637,0),(23545954768080589,0),(3,0)] (by decide)
private lemma fT:a5 1229964905 1216664064 4:=a6 (n:=65) (join jC bY) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jF:safe 1229964905 1216664064 5 55 13:=Z 1229964905 1216664064 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma fV:a5 1229964905 1216664064 5:=a6 (n:=13) jF (by decide)
private lemma fX:a5 1229964905 1216664064 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aT:R 1229964905 1216664064 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fN
 ·exact fP
 ·exact fR
 ·exact fT
 ·exact fV
 ·exact fX
private lemma mn:R 23206885 22530816 [53]:=G (r aT (r (fun _=>U 22398074345 (by decide)) (r (fun _=>U 255270790501 (by decide)) (r (fun _=>U 140918681679473 (by decide)) (r (fun _=>U 8932878235929805 (by decide)) (H (by decide)))))))
private lemma mq:R 997896055 969337152 [53]:=G (r (fun _=>U 10041371191 (by decide)) (r (fun _=>U 1322785990907 (by decide)) (r (fun _=>U 29361581343919 (by decide)) (r (fun _=>U 13237311500243 (by decide)) (H (by decide))))))
private lemma ms:R 42909530365 41682009600 [53]:=G (r (fun _=>U 312345149989 (by decide)) (r (fun _=>U 5968937327153 (by decide)) (r (fun _=>U 944153042410381 (by decide)) (H (by decide)))))
private lemma mu:R 1845109805695 1792326924864 [53]:=G (r (fun _=>U 35055459884527 (by decide)) (r (fun _=>U 779681103793427 (by decide)) (H (by decide))))
private lemma mw:R 79339721644885 77070058281216 [53]:=G (r (fun _=>U 13 (by decide)) (H (by decide)))
private lemma xa:R 539695 512064 [43,53]:=G (r mn (r mq (r ms (r mu (r mw (r (G (H (by decide))) (H (by decide))))))))
private lemma mz:R 533758355 519147552 [53]:=G (r (fun _=>U 1416499979 (by decide)) (r (fun _=>U 716029152991 (by decide)) (r (fun _=>U 9251838624227 (by decide)) (r (fun _=>U 370820300576599 (by decide)) (H (by decide))))))
private lemma mB:R 22951609265 22335143544 [53]:=G (r (fun _=>U 1040208720977 (by decide)) (r (fun _=>U 5301255901093 (by decide)) (r (fun _=>U 591863752045289 (by decide)) (H (by decide)))))
private lemma mD:R 986919198395 960422971200 [53]:=G (r (fun _=>U 5086915083683 (by decide)) (r (fun _=>U 474186127777591 (by decide)) (H (by decide))))
private lemma mF:R 42437525530985 41298199560408 [53]:=G (r (fun _=>U 1049334056156777 (by decide)) (H (by decide)))
private lemma mH:R 1824813597832355 1775822592896352 [53]:=G (r (fun _=>U 13 (by decide)) (H (by decide)))
private lemma xc:R 12412985 11798808 [43,53]:=G (r mz (r mB (r mD (r mF (r mH (r (G (H (by decide))) (H (by decide))))))))
private lemma mI:R 12276442165 11941332480 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))))
private lemma mK:R 527887013095 513748690560 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma mM:R 22699141563085 22091465088000 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma mO:R 976063087212655 949933270177920 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma xe:R 285498655 271393920 [43,53]:=G (r mI (r mK (r mM (r mO (r (G (H (by decide))) (H (by decide)))))))
private lemma mQ:R 282358169795 274651585824 [53]:=G (r (fun _=>U 5146095505115 (by decide)) (r (fun _=>U 545057663470351 (by decide)) (r (fun _=>U 668577319129523 (by decide)) (H (by decide)))))
private lemma mS:R 12141401301185 11816260271928 [53]:=G (r (fun _=>U 487416623670737 (by decide)) (r (fun _=>U 30029854924897957 (by decide)) (H (by decide))))
private lemma mU:R 522080255950955 508105433774400 [53]:=G (r (fun _=>U 996339214339187 (by decide)) (H (by decide)))
private lemma xg:R 6566469065 6242081496 [43,53]:=G (r mQ (r mS (r mU (r (G (H (by decide))) (H (by decide))))))
private lemma mW:R 6494237905285 6316987412736 [53]:=G (r (fun _=>U 13 (by decide)) (r (fun _=>U 13 (by decide)) (H (by decide))))
private lemma mY:R 279252229927255 271774026643392 [53]:=G (r (fun _=>U 13 (by decide)) (H (by decide)))
private lemma xi:R 151028788495 143567895744 [43,53]:=G (r mW (r mY (r (G (H (by decide))) (H (by decide)))))
private lemma n0:R 149367471821555 145290711431712 [53]:=G (r (fun _=>U 2529212885489195 (by decide)) (H (by decide)))
private lemma xk:R 3473662135385 3302061623448 [43,53]:=G (r n0 (r (G (H (by decide))) (H (by decide))))
private lemma xm:R 79894229113855 75947417360640 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma xo:R 1837567269618665 1746790599316056 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma xq:R 42264047201229295 40176183784290624 [43,53]:=G (H (by decide))
private lemma JY:R 23465 21336 [23,43,53]:=G (r xa (r xc (r xe (r xg (r xi (r xk (r xm (r xo (r xq (H (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jU:safe 23369333195 23119810560 1 55 48:=Z 23369333195 23119810560 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(124783568335,0),(3,0),(363583964483,0),(65,0),(3,0),(358494046733,0),(21196829131,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(440684336401,0),(3,0),(140330890661,0),(7,0),(3,0),(115,0),(270108242221,0),(3,0),(11,0),(5,0),(3,0),(303805787891,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cd:safe 23369333195 23119810560 1 151 18:=Z 23369333195 23119810560 1 151 [(95,0),(3,0),(5,0),(725922875515,0),(3,0),(7,0),(58655380165,0),(3,0),(347314096121,0),(13,0),(3,0),(662260153355,0),(5,0),(3,0),(497002817621,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma gc:a5 23369333195 23119810560 1:=a6 (n:=66) (join jU cd) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jX:safe 23369333195 23119810560 2 55 48:=Z 23369333195 23119810560 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(42107419108399,0),(3,0),(14186573529223,0),(26408434248415,0),(3,0),(65,0),(6856554579991,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36377813295727,0),(3,0),(58011993880759,0),(7,0),(3,0),(77379033755839,0),(65,0),(3,0),(11,0),(5,0),(3,0),(96675928606567,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cg:safe 23369333195 23119810560 2 151 18:=Z 23369333195 23119810560 2 151 [(97461671163007,0),(3,0),(5,0),(52005583816183,0),(3,0),(7,0),(95,0),(3,0),(36670902236767,0),(13,0),(3,0),(118725712461463,0),(5,0),(3,0),(129347112122071,0),(905,0),(3,0),(5,0)] (by decide)
private lemma ge:a5 23369333195 23119810560 2:=a6 (n:=66) (join jX cg) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k0:safe 23369333195 23119810560 3 55 48:=Z 23369333195 23119810560 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(259836512468623,0),(3,0),(3954270431363195,0),(65,0),(3,0),(1297260292417013,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7546970241967633,0),(3,0),(6970935864277181,0),(7,0),(3,0),(115,0),(2018820780765781,0),(3,0),(11,0),(5,0),(3,0),(15307571444071691,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cj:safe 23369333195 23119810560 3 151 18:=Z 23369333195 23119810560 3 151 [(1235,0),(3,0),(5,0),(10979721172953763,0),(3,0),(7,0),(14884183630416157,0),(3,0),(5592522069732233,0),(13,0),(3,0),(10833007883370707,0),(5,0),(3,0),(7749959206619981,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma gg:a5 23369333195 23119810560 3:=a6 (n:=66) (join k0 cj) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k3:safe 23369333195 23119810560 4 55 27:=Z 23369333195 23119810560 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(100715659711149295,0),(3,0),(340123333053357919,0),(410523180139311439,0),(3,0),(597909333816724255,0)] (by decide)
private lemma gi:a5 23369333195 23119810560 4:=a6 (n:=27) k3 (by decide)
private lemma gk:a5 23369333195 23119810560 5:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma gm:a5 23369333195 23119810560 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aW:R 23369333195 23119810560 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gc
 ·exact ge
 ·exact gg
 ·exact gi
 ·exact gk
 ·exact gm
private lemma n2:R 440930815 428144640 [53]:=G (r aW (r (fun _=>U 129566538131 (by decide)) (r (fun _=>U 3570261181351 (by decide)) (r (fun _=>U 614162830235627 (by decide)) (H (by decide))))))
private lemma n4:R 18960025045 18419950080 [53]:=G (r (fun _=>U 158132349901 (by decide)) (r (fun _=>U 7695224291897 (by decide)) (r (fun _=>U 502702529720437 (by decide)) (H (by decide)))))
private lemma n6:R 815281076935 792067584000 [53]:=G (r (fun _=>U 4495895791591 (by decide)) (r (fun _=>U 332023913538347 (by decide)) (H (by decide))))
private lemma n8:R 35057086308205 34058915842560 [53]:=G (r (fun _=>U 1711323895093 (by decide)) (r (fun _=>U 8292157316791553 (by decide)) (H (by decide))))
private lemma na:R 1507454711252815 1464533390960640 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma xt:R 10254205 9730560 [43,53]:=G (r n2 (r n4 (r n6 (r n8 (r na (r (G (H (by decide))) (H (by decide))))))))
private lemma nc:R 10141408745 9865166080 [53]:=G (r (fun _=>U 36992333417 (by decide)) (r (fun _=>U 3936117466597 (by decide)) (r (fun _=>U 75172898991857 (by decide)) (r (fun _=>U 3993906909723469 (by decide)) (H (by decide))))))
private lemma nf:R 436080576035 424426349760 [53]:=G (r (fun _=>U 1090569034811 (by decide)) (r (fun _=>U 56663075965231 (by decide)) (r (fun _=>U 4363287902079059 (by decide)) (H (by decide)))))
private lemma ni:R 18751464769505 18250557248000 [53]:=G (r (fun _=>U 55876102999217 (by decide)) (r (fun _=>U 159042108837389 (by decide)) (H (by decide))))
private lemma nk:R 806312985088715 784774185872320 [53]:=G (r (fun _=>U 4000960441187987 (by decide)) (H (by decide)))
private lemma xv:R 235846715 224208320 [43,53]:=G (r nc (r nf (r ni (r nk (r (G (H (by decide))) (H (by decide)))))))
private lemma nm:R 233252401135 226916659200 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma nq:R 10029853248805 9762573542400 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma ns:R 431283689698615 419795819520000 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma xx:R 5424474445 5157196800 [43,53]:=G (r nm (r nq (r ns (r (G (H (by decide))) (H (by decide))))))
private lemma nu:R 5364805226105 5219101000960 [53]:=G (r (fun _=>U 41449462972121 (by decide)) (r (fun _=>U 1718004157700245 (by decide)) (H (by decide))))
private lemma nw:R 230686624722515 224539958973120 [53]:=G (r (fun _=>U 1567124568854027 (by decide)) (H (by decide)))
private lemma xz:R 124762912235 118615931840 [43,53]:=G (r nu (r nw (r (G (H (by decide))) (H (by decide)))))
private lemma ny:R 123390520200415 120039340861440 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma xB:R 2869546981405 2728166837760 [43,53]:=G (r ny (r (G (H (by decide))) (H (by decide))))
private lemma xD:R 65999580572315 62747837673920 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma xF:R 1517990353163245 1443200266905600 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma xH:R 34913778122754635 33193606139234240 [43,53]:=G (H (by decide))
private lemma K0:R 445835 405440 [23,43,53]:=G (r xt (r xv (r xx (r xz (r xB (r xD (r xF (r xH (H (by decide))))))))))
private lemma nA:R 8377685485 8134807296 [53]:=G (r (fun _=>U 250633623733 (by decide)) (r (fun _=>U 11445184246145 (by decide)) (r (fun _=>U 235108814518429 (by decide)) (r (fun _=>U 35561310951499721 (by decide)) (H (by decide))))))
private lemma nC:R 360240475855 349981595712 [53]:=G (r (fun _=>U 5096549818783 (by decide)) (r (fun _=>U 49985047272131 (by decide)) (r (fun _=>U 4411510234657111 (by decide)) (H (by decide)))))
private lemma nE:R 15490340461765 15049393497600 [53]:=G (r (fun _=>U 59628836175709 (by decide)) (r (fun _=>U 5851704572441993 (by decide)) (H (by decide))))
private lemma nG:R 666084639855895 647124105278784 [53]:=G (r (fun _=>U 22191252945593623 (by decide)) (H (by decide)))
private lemma xJ:R 194829895 184881984 [43,53]:=G (r nA (r nC (r nE (r nG (r (G (H (by decide))) (H (by decide)))))))
private lemma nI:R 192686766155 187439518112 [53]:=G (r (fun _=>U 5376952009427 (by decide)) (r (fun _=>U 343982235766599 (by decide)) (r (fun _=>U 330891451200491 (by decide)) (H (by decide)))))
private lemma nK:R 8285530944665 8064159267864 [53]:=G (r (fun _=>U 275969045065817 (by decide)) (r (fun _=>U 14728992400698061 (by decide)) (H (by decide))))
private lemma nM:R 356277830620595 346763108507200 [53]:=G (r (fun _=>U 1372349094958763 (by decide)) (H (by decide)))
private lemma xL:R 4481087585 4259989048 [43,53]:=G (r nI (r nK (r nM (r (G (H (by decide))) (H (by decide))))))
private lemma nO:R 4431795621565 4311447866880 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma nQ:R 190567211727295 185490245727360 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma xN:R 103065014455 97987451520 [43,53]:=G (r nO (r nQ (r (G (H (by decide))) (H (by decide)))))
private lemma nS:R 101931299295995 99163639888544 [53]:=G (r (fun _=>U 851326855344227 (by decide)) (H (by decide)))
private lemma xP:R 2370495332465 2253719088376 [43,53]:=G (r nS (r (G (H (by decide))) (H (by decide))))
private lemma xR:R 54521392646695 51835546736064 [43,53]:=G (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide))))
private lemma xT:R 1253992030873985 1192217582632888 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma xV:R 28841816710101655 27421004408259840 [43,53]:=G (H (by decide))
private lemma K2:R 8470865 7703416 [23,43,53]:=G (r xJ (r xL (r xN (r xP (r xR (r xT (r xV (H (by decide)))))))))
private lemma nU:R 159176024215 154561397760 [53]:=G (r (fun _=>U 241069783831 (by decide)) (r (fun _=>U 34455409171355 (by decide)) (r (fun _=>U 3328368077593231 (by decide)) (H (by decide)))))
private lemma nW:R 6844569041245 6649652862720 [53]:=G (r (fun _=>U 29266235540677 (by decide)) (r (fun _=>U 1583169574450769 (by decide)) (H (by decide))))
private lemma nY:R 294316468773535 285938585856000 [53]:=G (r (fun _=>U 1537984576206031 (by decide)) (H (by decide)))
private lemma xX:R 3701768005 3512759040 [43,53]:=G (r nU (r nW (r nY (r (G (H (by decide))) (H (by decide))))))
private lemma o0:R 3661048556945 3561352206720 [53]:=G (r (fun _=>U 30011856609281 (by decide)) (r (fun _=>U 1848813983278621 (by decide)) (H (by decide))))
private lemma o2:R 157425087948635 153219084711840 [53]:=G (r (fun _=>U 1566788653880003 (by decide)) (H (by decide)))
private lemma xZ:R 85140664115 80939822880 [43,53]:=G (r o0 (r o2 (r (G (H (by decide))) (H (by decide)))))
private lemma o4:R 84204116809735 81917540812800 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma y1:R 1958235274645 1861762291200 [43,53]:=G (r o4 (r (G (H (by decide))) (H (by decide))))
private lemma o6:R 1936694686623905 1884109878752640 [53]:=G (r (fun _=>U 7489455423485681 (by decide)) (H (by decide)))
private lemma y3:R 45039411316835 42820679062560 [43,53]:=G (r o6 (r (G (H (by decide))) (H (by decide))))
private lemma y5:R 1035906460287205 984875764803840 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma y7:R 23825848586605715 22652142736853280 [43,53]:=G (H (by decide))
private lemma K4:R 160946435 146364960 [23,43,53]:=G (r xX (r xZ (r y1 (r y3 (r y5 (r y7 (H (by decide))))))))
private lemma o7:R 3024344460085 2936666616576 [53]:=G (r (fun _=>U 156121596093805 (by decide)) (r (fun _=>U 7932444234484313 (by decide)) (H (by decide))))
private lemma o9:R 130046811783655 126343406935872 [53]:=G (r (fun _=>U 4654751881674439 (by decide)) (H (by decide)))
private lemma y9:R 70333592095 66742423104 [43,53]:=G (r o7 (r o9 (r (G (H (by decide))) (H (by decide)))))
private lemma ob:R 69559922581955 67665693290272 [53]:=G (r (fun _=>U 2277756878485595 (by decide)) (H (by decide)))
private lemma yb:R 1617672618185 1537856665688 [43,53]:=G (r ob (r (G (H (by decide))) (H (by decide))))
private lemma od:R 1599878219384965 1556433306785280 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma yd:R 37206470218255 35373484245120 [43,53]:=G (r od (r (G (H (by decide))) (H (by decide))))
private lemma yf:R 855748815019865 813592918572056 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma yh:R 19682222745456895 18712639908091584 [43,53]:=G (H (by decide))
private lemma K6:R 3057982265 2780934296 [23,43,53]:=G (r y9 (r yb (r yd (r yf (r yh (H (by decide)))))))
private lemma oe:R 57462544741615 55796665774080 [53]:=G (r (fun _=>U 71856309258367 (by decide)) (H (by decide)))
private lemma yj:R 1336338249805 1268106040320 [43,53]:=G (r oe (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide)))))
private lemma og:R 1321638529057145 1285648173877760 [53]:=G (r (fun _=>U 11417666439541721 (by decide)) (H (by decide)))
private lemma yl:R 30735779745515 29219276679040 [43,53]:=G (r og (r (G (H (by decide))) (H (by decide))))
private lemma yn:R 706922934146845 672096201369600 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma yp:R 16259227485377435 15458265469252480 [43,53]:=G (H (by decide))
private lemma K8:R 58101663035 52837751680 [23,43,53]:=G (r yj (r yl (r yn (r yp (H (by decide))))))
private lemma oi:R 1091788350090685 1060136649766656 [53]:=G (r (fun _=>U 4202686363516261 (by decide)) (H (by decide)))
private lemma yr:R 25390426746295 24094014767424 [43,53]:=G (r oi (r (G (H (by decide))) (H (by decide))))
private lemma yu:R 583979815164785 555166256932728 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma yw:R 13431535748790055 12769827826734720 [43,53]:=G (H (by decide))
private lemma Ka:R 1103931597665 1003917281976 [23,43,53]:=G (r yr (r yu (r yw (H (by decide)))))
private lemma yy:R 482418108179605 457786280582400 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma yA:R 11095616488130915 10548158881752800 [43,53]:=G (H (by decide))
private lemma Kc:R 20974700355635 19074428357600 [23,43,53]:=G (r yy (r yA (H (by decide))))
private lemma uz:R 9165944055412495 8697939331066944 [43,53]:=G (H (by decide))
private lemma F9:R 398519306757065 362414138794456 [23,43,53]:=G (r uz (H (by decide)))
private lemma Fb:R 7571866828384235 6885868637094720 [23,43,53]:=G (H (by decide))
private lemma QB:R 65 56 [19,23,43,53]:=G (r JV (r JY (r K0 (r K2 (r K4 (r K6 (r K8 (r Ka (r Kc (r F9 (r Fb (H (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k7:safe 841554935 834831360 1 55 48:=Z 841554935 834831360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15054430621,0),(3,0),(7803941921,0),(7,0),(3,0),(115,0),(11746367497,0),(3,0),(11,0),(5,0),(3,0),(21289759127,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cn:safe 841554935 834831360 1 151 48:=Z 841554935 834831360 1 151 [(95,0),(3,0),(5,0),(5871354751,0),(3,0),(7,0),(9381754561,0),(3,0),(18287197541,0),(13,0),(3,0),(6036739535,0),(5,0),(3,0),(15147191057,0),(65,0),(3,0),(5,0),(11,0),(3,0),(107428061,0),(25414249123,0),(3,0),(23984570759,0),(25924988677,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(35623633021,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(28823612237,0),(18614932243,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cs:safe 841554935 834831360 1 247 2:=Z 841554935 834831360 1 247 [(13,0),(3,0)] (by decide)
private lemma go:a5 841554935 834831360 1:=a6 (n:=98) (join k7 (join cn cs)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ka:safe 841554935 834831360 2 55 48:=Z 841554935 834831360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1043853628387,0),(3,0),(2152024124299,0),(7,0),(3,0),(2140150926835,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2713270846075,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cv:safe 841554935 834831360 2 151 48:=Z 841554935 834831360 2 151 [(1653927841459,0),(3,0),(5,0),(2041824334795,0),(3,0),(7,0),(95,0),(3,0),(1122626750227,0),(13,0),(3,0),(531946006507,0),(5,0),(3,0),(2098246223659,0),(2954743005883,0),(3,0),(5,0),(11,0),(3,0),(845,0),(358909324387,0),(3,0),(95,0),(4089914572243,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6758505201187,0),(3,0),(1579511810251,0),(3024140319259,0),(3,0),(9011351701939,0),(5,0),(3,0),(95,0),(7508115409987,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cy:safe 841554935 834831360 2 247 2:=Z 841554935 834831360 2 247 [(13,0),(3,0)] (by decide)
private lemma gq:a5 841554935 834831360 2:=a6 (n:=98) (join ka (join cv cy)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kd:safe 841554935 834831360 3 55 48:=Z 841554935 834831360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(294760635416221,0),(3,0),(94688900150873,0),(7,0),(3,0),(115,0),(273376748698897,0),(3,0),(11,0),(5,0),(3,0),(188396375544527,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cB:safe 841554935 834831360 3 151 48:=Z 841554935 834831360 3 151 [(1235,0),(3,0),(5,0),(296198097362311,0),(3,0),(7,0),(259237448987449,0),(3,0),(659710258988981,0),(13,0),(3,0),(819897955455479,0),(5,0),(3,0),(200972030403497,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1142595730961501,0),(813437222895139,0),(3,0),(1180098089367071,0),(975105460233877,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(833637856835389,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(880936525602931,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cE:safe 841554935 834831360 3 247 2:=Z 841554935 834831360 3 247 [(13,0),(3,0)] (by decide)
private lemma gs:a5 841554935 834831360 3:=a6 (n:=98) (join kd (join cB cE)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kg:safe 841554935 834831360 4 55 48:=Z 841554935 834831360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22692285582570211,0),(3,0),(12318187865858803,0),(7,0),(3,0),(54007882403284483,0),(62064553870739539,0),(3,0),(11,0),(5,0),(3,0),(7987669957533907,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cH:safe 841554935 834831360 4 151 29:=Z 841554935 834831360 4 151 [(57568229086322563,0),(3,0),(5,0),(34474282891813747,0),(3,0),(7,0),(91875527897473651,0),(3,0),(55904775700899907,0),(13,0),(3,0),(99568204106746291,0),(5,0),(3,0),(69575904643443763,0),(53910113277267283,0),(3,0),(5,0),(11,0),(3,0),(9887926630528483,0),(33804945161674723,0),(3,0),(183386702947946899,0),(2684958106248643,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma gu:a5 841554935 834831360 4:=a6 (n:=77) (join kg cH) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kj:safe 841554935 834831360 5 55 16:=Z 841554935 834831360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma gw:a5 841554935 834831360 5:=a6 (n:=16) kj (by decide)
private lemma gy:a5 841554935 834831360 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma aY:R 841554935 834831360 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact go
 ·exact gq
 ·exact gs
 ·exact gu
 ·exact gw
 ·exact gy
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma km:safe 44602411555 44261521920 1 55 48:=Z 44602411555 44261521920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(1107992611261,0),(7,0),(3,0),(115,0),(246879001349,0),(3,0),(11,0),(5,0),(3,0),(189910162459,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cK:safe 44602411555 44261521920 1 151 48:=Z 44602411555 44261521920 1 151 [(95,0),(3,0),(5,0),(1025205399395,0),(3,0),(7,0),(1261291818461,0),(3,0),(175801740913,0),(13,0),(3,0),(188739583603,0),(5,0),(3,0),(890993101549,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1039127296777,0),(136156936823,0),(3,0),(283027727947,0),(791659589009,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1029746300969,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1971823956409,0),(2131992118055,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cN:safe 44602411555 44261521920 1 247 8:=Z 44602411555 44261521920 1 247 [(13,0),(3,0),(1044237759349,0),(11,0),(3,0),(215,0),(7,0),(3,0)] (by decide)
private lemma gA:a5 44602411555 44261521920 1:=a6 (n:=104) (join km (join cK cN)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kp:safe 44602411555 44261521920 2 55 48:=Z 44602411555 44261521920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(22150706642111,0),(7,0),(3,0),(103120518542471,0),(65,0),(3,0),(11,0),(5,0),(3,0),(181731122435567,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cQ:safe 44602411555 44261521920 2 151 48:=Z 44602411555 44261521920 2 151 [(47777908151879,0),(3,0),(5,0),(33609595491839,0),(3,0),(7,0),(95,0),(3,0),(146554026235175,0),(13,0),(3,0),(69995545373087,0),(5,0),(3,0),(169231364908511,0),(105871566164783,0),(3,0),(5,0),(11,0),(3,0),(845,0),(176601425925431,0),(3,0),(95,0),(340918720004327,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(85808178054647,0),(3,0),(289501703375615,0),(349293240819983,0),(3,0),(361988110056263,0),(5,0),(3,0),(95,0),(6551984984471,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cT:safe 44602411555 44261521920 2 247 8:=Z 44602411555 44261521920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(550059180966839,0),(7,0),(3,0)] (by decide)
private lemma gC:a5 44602411555 44261521920 2:=a6 (n:=104) (join kp (join cQ cT)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ks:safe 44602411555 44261521920 3 55 48:=Z 44602411555 44261521920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(14194875524373013,0),(7,0),(3,0),(115,0),(6875017549110509,0),(3,0),(11,0),(5,0),(3,0),(8767427137638259,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cW:safe 44602411555 44261521920 3 151 48:=Z 44602411555 44261521920 3 151 [(1235,0),(3,0),(5,0),(19975791598925387,0),(3,0),(7,0),(6627090634370933,0),(3,0),(23267856233306497,0),(13,0),(3,0),(23863143114379003,0),(5,0),(3,0),(36400498442959909,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2765155449829513,0),(29703498767900663,0),(3,0),(53042162881124227,0),(52873474356599009,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(61862430360964073,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(112625331120302855,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cZ:safe 44602411555 44261521920 3 247 8:=Z 44602411555 44261521920 3 247 [(13,0),(3,0),(45777076188554173,0),(11,0),(3,0),(215,0),(7,0),(3,0)] (by decide)
private lemma gE:a5 44602411555 44261521920 3:=a6 (n:=104) (join ks (join cW cZ)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kv:safe 44602411555 44261521920 4 55 20:=Z 44602411555 44261521920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma gG:a5 44602411555 44261521920 4:=a6 (n:=20) kv (by decide)
private lemma gI:a5 44602411555 44261521920 5:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma gK:a5 44602411555 44261521920 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma b0:R 44602411555 44261521920 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gA
 ·exact gC
 ·exact gE
 ·exact gG
 ·exact gI
 ·exact gK
private lemma ol:R 15878395 15459840 [53]:=G (r aY (r b0 (r (fun _=>U 394742319547 (by decide)) (r (fun _=>U 15086563622447 (by decide)) (r (fun _=>U 652734400505683 (by decide)) (H (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ky:safe 36186862205 35916721920 1 55 48:=Z 36186862205 35916721920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(90574390939,0),(3,0),(11,0),(5,0),(3,0),(919016990789,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d1:safe 36186862205 35916721920 1 151 48:=Z 36186862205 35916721920 1 151 [(95,0),(3,0),(5,0),(1117062361597,0),(3,0),(7,0),(715013498563,0),(3,0),(389734856879,0),(13,0),(3,0),(442985773805,0),(5,0),(3,0),(706000085939,0),(65,0),(3,0),(5,0),(11,0),(3,0),(296534597399,0),(178230434665,0),(3,0),(162359747093,0),(772936637839,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(66378073591,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1212231241319,0),(288783657145,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d5:safe 36186862205 35916721920 1 247 11:=Z 36186862205 35916721920 1 247 [(13,0),(3,0),(1182436962347,0),(11,0),(3,0),(215,0),(7,0),(3,0),(1008526346063,0),(5,0),(3,0)] (by decide)
private lemma gM:a5 36186862205 35916721920 1:=a6 (n:=107) (join ky (join d1 d5)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kB:safe 36186862205 35916721920 2 55 48:=Z 36186862205 35916721920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(79289240027737,0),(65,0),(3,0),(11,0),(5,0),(3,0),(86637590432497,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d8:safe 36186862205 35916721920 2 151 48:=Z 36186862205 35916721920 2 151 [(140918823735961,0),(3,0),(5,0),(76679799558625,0),(3,0),(7,0),(95,0),(3,0),(2559045159865,0),(13,0),(3,0),(207470044610113,0),(5,0),(3,0),(220209125443585,0),(149636912912305,0),(3,0),(5,0),(11,0),(3,0),(845,0),(96285466673065,0),(3,0),(95,0),(184129821964537,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(199371766175977,0),(3,0),(157496059851745,0),(306889389283537,0),(3,0),(117664951360921,0),(5,0),(3,0),(95,0),(181392536725321,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dc:safe 36186862205 35916721920 2 247 11:=Z 36186862205 35916721920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(9934430167081,0),(7,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma gO:a5 36186862205 35916721920 2:=a6 (n:=107) (join kB (join d8 dc)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kE:safe 36186862205 35916721920 3 55 48:=Z 36186862205 35916721920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(12252185875140019,0),(3,0),(11,0),(5,0),(3,0),(18802440415492589,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dg:safe 36186862205 35916721920 3 151 48:=Z 36186862205 35916721920 3 151 [(1235,0),(3,0),(5,0),(8843801692320277,0),(3,0),(7,0),(23513809187497003,0),(3,0),(29284672430352287,0),(13,0),(3,0),(18822430138252133,0),(5,0),(3,0),(7508549012424059,0),(65,0),(3,0),(5,0),(11,0),(3,0),(24099430109591,0),(32297530260804073,0),(3,0),(41155681363812317,0),(38090346661528639,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(60502310707481143,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(11982981324235993,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dj:safe 36186862205 35916721920 3 247 11:=Z 36186862205 35916721920 3 247 [(13,0),(3,0),(60111947778029795,0),(11,0),(3,0),(215,0),(7,0),(3,0),(27386808445271423,0),(5,0),(3,0)] (by decide)
private lemma gQ:a5 36186862205 35916721920 3:=a6 (n:=107) (join kE (join dg dj)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kH:safe 36186862205 35916721920 4 55 22:=Z 36186862205 35916721920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma gS:a5 36186862205 35916721920 4:=a6 (n:=22) kH (by decide)
private lemma gU:a5 36186862205 35916721920 5:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma gW:a5 36186862205 35916721920 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma b2:R 36186862205 35916721920 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gM
 ·exact gO
 ·exact gQ
 ·exact gS
 ·exact gU
 ·exact gW
private lemma on:R 682770985 665124480 [53]:=G (r b2 (r (fun _=>U 304483288997 (by decide)) (r (fun _=>U 10316404260529 (by decide)) (r (fun _=>U 498268078608269 (by decide)) (H (by decide))))))
private lemma op:R 29359152355 28600704000 [53]:=G (r (fun _=>U 256409164027 (by decide)) (r (fun _=>U 11406481576559 (by decide)) (r (fun _=>U 779558066400403 (by decide)) (H (by decide)))))
private lemma or:R 1262443551265 1229830623360 [53]:=G (r (fun _=>U 6263114237041 (by decide)) (r (fun _=>U 635137733685965 (by decide)) (H (by decide))))
private lemma ot:R 54285072704395 52882717155840 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma yC:R 369265 351360 [43,53]:=G (r ol (r on (r op (r or (r ot (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kK:safe 19355763505 19235905920 1 55 48:=Z 19355763505 19235905920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dl:safe 19355763505 19235905920 1 151 48:=Z 19355763505 19235905920 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(575538954983,0),(3,0),(595848370147,0),(13,0),(3,0),(593462778889,0),(5,0),(3,0),(479561398039,0),(65,0),(3,0),(5,0),(11,0),(3,0),(245430571819,0),(371259513173,0),(3,0),(164722384657,0),(139055832899,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(181504617611,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(583239549499,0),(845818388069,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma du:safe 19355763505 19235905920 1 247 38:=Z 19355763505 19235905920 1 247 [(13,0),(3,0),(362965872943,0),(11,0),(3,0),(215,0),(7,0),(3,0),(226688605699,0),(5,0),(3,0),(801798718249,0),(513007095707,0),(3,0),(5,0),(710642801921,0),(3,0),(843954185821,0),(893372941199,0),(3,0),(7,0),(17,0),(3,0),(1026748681009,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(404829070487,0),(3,0),(65,0),(1193644226237,0),(3,0),(265,0),(11,0),(3,0)] (by decide)
private lemma gY:a5 19355763505 19235905920 1:=a6 (n:=134) (join kK (join dl du)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kN:safe 19355763505 19235905920 2 55 48:=Z 19355763505 19235905920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dB:safe 19355763505 19235905920 2 151 48:=Z 19355763505 19235905920 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(35454674491493,0),(13,0),(3,0),(58215796057037,0),(5,0),(3,0),(75925252310669,0),(64448915809661,0),(3,0),(5,0),(11,0),(3,0),(845,0),(37457960030357,0),(3,0),(95,0),(42674831085221,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(107465816624213,0),(3,0),(4686959997677,0),(137064167341853,0),(3,0),(115719315696197,0),(5,0),(3,0),(95,0),(2090565503669,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dE:safe 19355763505 19235905920 2 247 38:=Z 19355763505 19235905920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(183252851690261,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(125454936561461,0),(3,0),(5,0),(95,0),(3,0),(85076282249957,0),(225568351524893,0),(3,0),(7,0),(17,0),(3,0),(259820115027485,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(198321812257061,0),(3,0),(347025442002221,0),(11,0),(3,0)] (by decide)
private lemma h0:a5 19355763505 19235905920 2:=a6 (n:=134) (join kN (join dB dE)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kQ:safe 19355763505 19235905920 3 55 48:=Z 19355763505 19235905920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dI:safe 19355763505 19235905920 3 151 48:=Z 19355763505 19235905920 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(16681706176563503,0),(3,0),(2632177317523987,0),(13,0),(3,0),(17927178608876833,0),(5,0),(3,0),(7189278809268799,0),(65,0),(3,0),(5,0),(11,0),(3,0),(869615114593195,0),(4686826971803093,0),(3,0),(24589300991130937,0),(4608645877595699,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11849458868233163,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(29242152153573893,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dL:safe 19355763505 19235905920 3 247 38:=Z 19355763505 19235905920 3 247 [(13,0),(3,0),(49280799875733127,0),(11,0),(3,0),(215,0),(7,0),(3,0),(55685973544324723,0),(5,0),(3,0),(18282661170046849,0),(60247825050509819,0),(3,0),(5,0),(42607826190620297,0),(3,0),(65,0),(11158943301544103,0),(3,0),(7,0),(17,0),(3,0),(56065011194909593,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(102268402256920013,0),(3,0),(3445,0),(11,0),(3,0)] (by decide)
private lemma h5:a5 19355763505 19235905920 3:=a6 (n:=134) (join kQ (join dI dL)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kT:safe 19355763505 19235905920 4 55 29:=Z 19355763505 19235905920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma h8:a5 19355763505 19235905920 4:=a6 (n:=29) kT (by decide)
private lemma hm:a5 19355763505 19235905920 5:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma hs:a5 19355763505 19235905920 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma b4:R 19355763505 19235905920 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gY
 ·exact h0
 ·exact h5
 ·exact h8
 ·exact hm
 ·exact hs
private lemma ov:R 365203085 356220480 [53]:=G (r b4 (r (fun _=>U 66899129377 (by decide)) (r (fun _=>U 4668967062269 (by decide)) (r (fun _=>U 145664248144105 (by decide)) (H (by decide))))))
private lemma ox:R 15703732655 15325576560 [53]:=G (r (fun _=>U 139924768415 (by decide)) (r (fun _=>U 5296846054531 (by decide)) (r (fun _=>U 232541745697463 (by decide)) (H (by decide)))))
private lemma oz:R 675260504165 659007888000 [53]:=G (r (fun _=>U 2210293660349 (by decide)) (r (fun _=>U 314027877008233 (by decide)) (r (fun _=>U 8644449132409061 (by decide)) (H (by decide)))))
private lemma oB:R 29036201679095 28337347279920 [53]:=G (r (fun _=>U 121520241053783 (by decide)) (r (fun _=>U 15884894784895195 (by decide)) (H (by decide))))
private lemma oD:R 1248556672201085 1218505941132480 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma yE:R 8493095 8095920 [43,53]:=G (r ov (r ox (r oz (r oB (r oD (r (G (H (by decide))) (H (by decide))))))))
private lemma oF:R 8399670955 8193715200 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))))
private lemma oH:R 361185851065 352515974400 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma oJ:R 15530991595795 15158373120000 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma oL:R 667832638619185 651810230380800 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma yG:R 195341185 186220800 [43,53]:=G (r oF (r oH (r oJ (r oL (r (G (H (by decide))) (H (by decide)))))))
private lemma oN:R 193192431965 188456093760 [53]:=G (r (fun _=>U 241012639301 (by decide)) (r (fun _=>U 15806413081297 (by decide)) (r (fun _=>U 2478729126016301 (by decide)) (H (by decide)))))
private lemma oP:R 8307274574495 8107895124720 [53]:=G (r (fun _=>U 28088152692527 (by decide)) (r (fun _=>U 1073250383891587 (by decide)) (H (by decide))))
private lemma oR:R 357212806703285 348643773456000 [53]:=G (r (fun _=>U 770067687974381 (by decide)) (H (by decide)))
private lemma yI:R 4492847255 4283093040 [43,53]:=G (r oN (r oP (r oR (r (G (H (by decide))) (H (by decide))))))
private lemma oT:R 4443425935195 4334490800640 [53]:=G (r (fun _=>U 845 (by decide)) (r (fun _=>U 845 (by decide)) (H (by decide))))
private lemma oV:R 191067315213385 186481615582080 [53]:=G (r (fun _=>U 845 (by decide)) (H (by decide)))
private lemma yK:R 103335486865 98511154560 [43,53]:=G (r oT (r oV (r (G (H (by decide))) (H (by decide)))))
private lemma oX:R 102198796509485 99693289058880 [53]:=G (r (fun _=>U 354465825073013 (by decide)) (H (by decide)))
private lemma yM:R 2376716197895 2265756569520 [43,53]:=G (r oX (r (G (H (by decide))) (H (by decide))))
private lemma yO:R 54664472551585 52112401113600 [43,53]:=G (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide))))
private lemma yQ:R 1257282868686455 1198585225627440 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma yS:R 28917505979788465 27567460189445760 [43,53]:=G (H (by decide))
private lemma Kf:R 16055 14640 [23,43,53]:=G (r yC (r yE (r yG (r yI (r yK (r yM (r yO (r yQ (r yS (H (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kX:safe 15989543765 15903537408 1 55 48:=Z 15989543765 15903537408 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dO:safe 15989543765 15903537408 1 151 48:=Z 15989543765 15903537408 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(1868200059215,0),(40122099505,0),(3,0),(2105314185533,0),(235029376903,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1006765829935,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(512433824543,0),(1559794424065,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dR:safe 15989543765 15903537408 1 247 48:=Z 15989543765 15903537408 1 247 [(13,0),(3,0),(1550874213635,0),(11,0),(3,0),(43,0),(7,0),(3,0),(3632350308167,0),(5,0),(3,0),(769217352053,0),(1333603063039,0),(3,0),(5,0),(2303136987757,0),(3,0),(2722555905689,0),(4383582961123,0),(3,0),(7,0),(17,0),(3,0),(1023086413277,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(187366896715,0),(3,0),(13,0),(3902357591161,0),(3,0),(53,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(730741519411,0),(3,0),(5,0),(169,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dU:safe 15989543765 15903537408 1 343 15:=Z 15989543765 15903537408 1 343 [(7,0),(3,0),(2062826679203,0),(1033087791013,0),(3,0),(3341766089873,0),(5,0),(3,0),(1100263791335,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0)] (by decide)
private lemma hB:a5 15989543765 15903537408 1:=a6 (n:=159) (join (join kX dO) (join dR dU)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l0:safe 15989543765 15903537408 2 55 48:=Z 15989543765 15903537408 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dZ:safe 15989543765 15903537408 2 151 48:=Z 15989543765 15903537408 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(169,0),(81126706658929,0),(3,0),(19,0),(267693598484545,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(136107772262065,0),(3,0),(181103447425897,0),(765261569868505,0),(3,0),(119418722904289,0),(5,0),(3,0),(19,0),(507282330766609,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma e9:safe 15989543765 15903537408 2 247 48:=Z 15989543765 15903537408 2 247 [(13,0),(3,0),(43,0),(11,0),(3,0),(550078804498417,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(1075394198147089,0),(3,0),(5,0),(19,0),(3,0),(243420403367809,0),(815931415816153,0),(3,0),(7,0),(17,0),(3,0),(106533689898841,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(43,0),(3,0),(19,0),(941491008804673,0),(3,0),(621321639632425,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(936117331667641,0),(3,0),(5,0),(43,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ec:safe 15989543765 15903537408 2 343 15:=Z 15989543765 15903537408 2 343 [(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(75657476938369,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0)] (by decide)
private lemma hD:a5 15989543765 15903537408 2:=a6 (n:=159) (join (join l0 dZ) (join e9 ec)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l3:safe 15989543765 15903537408 3 55 48:=Z 15989543765 15903537408 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eh:safe 15989543765 15903537408 3 151 48:=Z 15989543765 15903537408 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7738975785461711,0),(3383138844277681,0),(3,0),(8513241478182725,0),(10087942344221623,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8305854427051375,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(166456690618029601,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ek:safe 15989543765 15903537408 3 247 48:=Z 15989543765 15903537408 3 247 [(13,0),(3,0),(168537823610898299,0),(11,0),(3,0),(215,0),(7,0),(3,0),(31443749255816951,0),(5,0),(3,0),(5815201354510829,0),(91875812634136543,0),(3,0),(5,0),(49603422898298965,0),(3,0),(13,0),(42780785146228507,0),(3,0),(7,0),(17,0),(3,0),(25162308086854181,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(67959207223417417,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(459191815324194955,0),(3,0),(5,0),(845,0),(3,0),(11,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ep:safe 15989543765 15903537408 3 343 15:=Z 15989543765 15903537408 3 343 [(7,0),(3,0),(88192294784661083,0),(99774020366607613,0),(3,0),(99779873522587601,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0)] (by decide)
private lemma hG:a5 15989543765 15903537408 3:=a6 (n:=159) (join (join l3 eh) (join ek ep)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l6:safe 15989543765 15903537408 4 55 31:=Z 15989543765 15903537408 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma hI:a5 15989543765 15903537408 4:=a6 (n:=31) l6 (by decide)
private lemma hK:a5 15989543765 15903537408 5:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma hM:a5 15989543765 15903537408 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma b6:R 15989543765 15903537408 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact hB
 ·exact hD
 ·exact hG
 ·exact hI
 ·exact hK
 ·exact hM
private lemma oZ:R 301689505 294509952 [53]:=G (r b6 (r (fun _=>U 177873181133 (by decide)) (r (fun _=>U 4832291304121 (by decide)) (r (fun _=>U 598239365258741 (by decide)) (H (by decide))))))
private lemma p8:R 12972648715 12670621344 [53]:=G (r (fun _=>U 244949506963 (by decide)) (r (fun _=>U 30293622477479 (by decide)) (r (fun _=>U 280107957053995 (by decide)) (r (fun _=>U 45746765533233119 (by decide)) (H (by decide))))))
private lemma pa:R 557823894745 544843411200 [53]:=G (r (fun _=>U 199640643193 (by decide)) (r (fun _=>U 138940892673461 (by decide)) (r (fun _=>U 14689235477425537 (by decide)) (H (by decide)))))
private lemma pc:R 23986427474035 23428273375008 [53]:=G (r (fun _=>U 405261079521835 (by decide)) (r (fun _=>U 54729462396073343 (by decide)) (H (by decide))))
private lemma pe:R 1031416381383505 1007415761818752 [53]:=G (r (fun _=>U 13 (by decide)) (H (by decide)))
private lemma yU:R 7016035 6693408 [43,53]:=G (r oZ (r p8 (r pa (r pc (r pe (r (G (H (by decide))) (H (by decide))))))))
private lemma pg:R 6938858615 6786000144 [53]:=G (r (fun _=>U 126415849463 (by decide)) (r (fun _=>U 1729230184747 (by decide)) (r (fun _=>U 104937659286191 (by decide)) (r (fun _=>U 24230336774531203 (by decide)) (H (by decide))))))
private lemma pi:R 298370920445 291952233468 [53]:=G (r (fun _=>U 9761932620077 (by decide)) (r (fun _=>U 499323353049481 (by decide)) (r (fun _=>U 6369429836927021 (by decide)) (H (by decide)))))
private lemma pk:R 12829949579135 12554100266400 [53]:=G (r (fun _=>U 60631985061551 (by decide)) (r (fun _=>U 4399721741358547 (by decide)) (H (by decide))))
private lemma po:R 551687831902805 539826465682476 [53]:=G (r (fun _=>U 521837234789165 (by decide)) (H (by decide)))
private lemma yW:R 161368805 154227276 [43,53]:=G (r pg (r pi (r pk (r po (r (G (H (by decide))) (H (by decide)))))))
private lemma pr:R 159593748145 156090274560 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma pt:R 6862531170235 6715429312320 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma px:R 295088840320105 288767007936000 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma yY:R 3711482515 3547506240 [43,53]:=G (r pr (r pt (r px (r (G (H (by decide))) (H (by decide))))))
private lemma pz:R 3670656207335 3590088586128 [53]:=G (r (fun _=>U 94842799381607 (by decide)) (r (fun _=>U 3373018144195963 (by decide)) (H (by decide))))
private lemma pB:R 157838216915405 154455402125916 [53]:=G (r (fun _=>U 5331437886287909 (by decide)) (H (by decide)))
private lemma z0:R 85364097845 81592922412 [43,53]:=G (r pz (r pB (r (G (H (by decide))) (H (by decide)))))
private lemma pD:R 84425092768705 82572049752192 [53]:=G (r (fun _=>U 169 (by decide)) (H (by decide)))
private lemma z2:R 1963374250435 1876637494368 [43,53]:=G (r pD (r (G (H (by decide))) (H (by decide))))
private lemma pF:R 1941777133680215 1899157156571664 [53]:=G (r (fun _=>U 98308893286813079 (by decide)) (H (by decide)))
private lemma z4:R 45157607760005 43162662649356 [43,53]:=G (r pF (r (G (H (by decide))) (H (by decide))))
private lemma z6:R 1038624978480115 992741241214080 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma z8:R 23888374505042645 22833048548202732 [43,53]:=G (H (by decide))
private lemma Kh:R 305045 278892 [23,43,53]:=G (r yU (r yW (r yY (r z0 (r z2 (r z4 (r z6 (r z8 (H (by decide))))))))))
private lemma pG:R 5732100595 5596462080 [53]:=G (r (fun _=>U 19979013739 (by decide)) (r (fun _=>U 47682906143 (by decide)) (r (fun _=>U 149769363067267 (by decide)) (r (fun _=>U 1386699086342615 (by decide)) (H (by decide))))))
private lemma pI:R 246480325585 240775061760 [53]:=G (r (fun _=>U 1506366087361 (by decide)) (r (fun _=>U 105716862507485 (by decide)) (r (fun _=>U 5465967643847689 (by decide)) (H (by decide)))))
private lemma pK:R 10598654000155 10353454848000 [53]:=G (r (fun _=>U 24598773479107 (by decide)) (r (fun _=>U 2764211457962519 (by decide)) (H (by decide))))
private lemma pM:R 455742122006665 445198685656320 [53]:=G (r (fun _=>U 917701289526217 (by decide)) (H (by decide)))
private lemma za:R 133304665 127192320 [43,53]:=G (r pG (r pI (r pK (r pM (r (G (H (by decide))) (H (by decide)))))))
private lemma pO:R 131838313685 128951813760 [53]:=G (r (fun _=>U 1243319733197 (by decide)) (r (fun _=>U 69857435257273 (by decide)) (r (fun _=>U 3503029871221109 (by decide)) (H (by decide)))))
private lemma pQ:R 5669047488455 5547858714720 [53]:=G (r (fun _=>U 29903805418343 (by decide)) (r (fun _=>U 2629579323412075 (by decide)) (H (by decide))))
private lemma pS:R 243769042003565 238560855456000 [53]:=G (r (fun _=>U 1311479282989109 (by decide)) (H (by decide)))
private lemma zc:R 3066007295 2930723040 [43,53]:=G (r pO (r pQ (r pS (r (G (H (by decide))) (H (by decide))))))
private lemma pU:R 3032281214755 2966124902400 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma pW:R 130388092234465 127610782732800 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma ze:R 70518167785 67411929600 [43,53]:=G (r pU (r pW (r (G (H (by decide))) (H (by decide)))))
private lemma pY:R 69742467939365 68221105941120 [53]:=G (r (fun _=>U 628792307244797 (by decide)) (H (by decide)))
private lemma zg:R 1621917859055 1550479680480 [43,53]:=G (r pY (r (G (H (by decide))) (H (by decide))))
private lemma q0:R 1604076762605395 1569085669831680 [53]:=G (r (fun _=>U 845 (by decide)) (H (by decide)))
private lemma zi:R 37304110758265 35661037950720 [43,53]:=G (r q0 (r (G (H (by decide))) (H (by decide))))
private lemma zk:R 857994547440095 820203878166240 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma zm:R 19733874591122185 18864689203123200 [43,53]:=G (H (by decide))
private lemma Kj:R 5795855 5299680 [23,43,53]:=G (r za (r zc (r ze (r zg (r zi (r zk (r zm (H (by decide)))))))))
private lemma q1:R 108909911305 106333552512 [53]:=G (r (fun _=>U 2131200634441 (by decide)) (r (fun _=>U 12525375432389 (by decide)) (r (fun _=>U 1880500436212945 (by decide)) (H (by decide)))))
private lemma q3:R 4683126186115 4574759429664 [53]:=G (r (fun _=>U 50547097125403 (by decide)) (r (fun _=>U 5184501417485615 (by decide)) (H (by decide))))
private lemma q5:R 201374426002945 196717072147200 [53]:=G (r (fun _=>U 2070190511175313 (by decide)) (H (by decide)))
private lemma zo:R 2532788635 2416671648 [43,53]:=G (r q1 (r q3 (r q5 (r (G (H (by decide))) (H (by decide))))))
private lemma q7:R 2504927960015 2450102272464 [53]:=G (r (fun _=>U 59364370026719 (by decide)) (r (fun _=>U 4478797556243203 (by decide)) (H (by decide))))
private lemma q9:R 107711902280645 105410081858508 [53]:=G (r (fun _=>U 5005144667026373 (by decide)) (H (by decide)))
private lemma zq:R 58254138605 55684142556 [43,53]:=G (r q7 (r q9 (r (G (H (by decide))) (H (by decide)))))
private lemma qb:R 57613343080345 56356782831360 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma zs:R 1339845187915 1280835973440 [43,53]:=G (r qb (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide)))))
private lemma qd:R 1325106890847935 1296210435685968 [53]:=G (r (fun _=>U 14482354326514799 (by decide)) (H (by decide)))
private lemma zu:R 30816439322045 29459328083772 [43,53]:=G (r qd (r (G (H (by decide))) (H (by decide))))
private lemma zw:R 708778104407035 677564646621408 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma zy:R 16301896401361805 15583986972987036 [43,53]:=G (H (by decide))
private lemma Kl:R 110121245 100694652 [23,43,53]:=G (r zo (r zq (r zs (r zu (r zw (r zy (H (by decide))))))))
private lemma qf:R 2069288314795 2020338270720 [53]:=G (r (fun _=>U 13088323563187 (by decide)) (r (fun _=>U 341097075566663 (by decide)) (H (by decide))))
private lemma qh:R 88979397536185 86920462419840 [53]:=G (r (fun _=>U 557051516963737 (by decide)) (H (by decide)))
private lemma zA:R 48122984065 45916778880 [43,53]:=G (r qf (r qh (r (G (H (by decide))) (H (by decide)))))
private lemma qj:R 47593631240285 46551960987840 [53]:=G (r (fun _=>U 342766048169285 (by decide)) (H (by decide)))
private lemma ql:R 2046526143332255 2002792321590480 [53]:=G (r (fun _=>U 4566569622716975 (by decide)) (H (by decide)))
private lemma zC:R 1106828633495 1057999113360 [43,53]:=G (r qj (r ql (r (G (H (by decide))) (H (by decide)))))
private lemma qm:R 1094653518526555 1070779283481600 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma zE:R 25457058570385 24335892806400 [43,53]:=G (r qm (r (G (H (by decide))) (H (by decide))))
private lemma zG:R 585512347118855 559727447746320 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma zI:R 13466783983733665 12873733211364480 [43,53]:=G (H (by decide))
private lemma Kn:R 2092303655 1913199120 [23,43,53]:=G (r zA (r zC (r zE (r zG (r zI (H (by decide)))))))
private lemma qo:R 39316477981105 38386427916672 [53]:=G (r (fun _=>U 96527264191969 (by decide)) (H (by decide)))
private lemma qr:R 1690608553187515 1651488819233184 [53]:=G (r (fun _=>U 46466459423209123 (by decide)) (H (by decide)))
private lemma zK:R 914336697235 872418816288 [43,53]:=G (r qo (r qr (r (G (H (by decide))) (H (by decide)))))
private lemma qs:R 904278993565415 884487276579984 [53]:=G (r (fun _=>U 44022581319672071 (by decide)) (H (by decide)))
private lemma zM:R 21029744036405 20101983558636 [43,53]:=G (r qs (r (G (H (by decide))) (H (by decide))))
private lemma zO:R 483684112837315 462381972632640 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma zQ:R 11124734595258245 10634821721334732 [43,53]:=G (H (by decide))
private lemma Kp:R 39753769445 36350784012 [23,43,53]:=G (r zK (r zM (r zO (r zQ (H (by decide))))))
private lemma qu:R 747013081640995 729342131189760 [53]:=G (r (fun _=>U 7250019336469435 (by decide)) (H (by decide)))
private lemma zS:R 17372397247465 16575957527040 [43,53]:=G (r qu (r (G (H (by decide))) (H (by decide))))
private lemma zU:R 399565136691695 381937688018880 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma zW:R 9189998143908985 8785257489331200 [43,53]:=G (H (by decide))
private lemma Kr:R 755321619455 690664896960 [23,43,53]:=G (r zS (r zU (r zW (H (by decide)))))
private lemma zY:R 330075547701835 314943193031328 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma A0:R 7591737597142205 7256816072763516 [43,53]:=G (H (by decide))
private lemma Kt:R 14351110769645 13122633042972 [23,43,53]:=G (r zY (r A0 (H (by decide))))
private lemma A2:R 6271435406334865 5983920667612800 [43,53]:=G (H (by decide))
private lemma Kv:R 272671104623255 249330027817200 [23,43,53]:=G (r A2 (H (by decide)))
private lemma GD:R 5180750987841845 4737270528527532 [23,43,53]:=G (H (by decide))
private lemma GF:R 98434268768995055 90008140042023840 [23,43,53]:=G (H (by decide))
private lemma QF:R 845 732 [19,23,43,53]:=G (r Kf (r Kh (r Kj (r Kl (r Kn (r Kp (r Kr (r Kt (r Kv (r GD (r GF (H (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma la:safe 10940214155 10857369600 1 55 48:=Z 10940214155 10857369600 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(94502935789,0),(3,0),(11,0),(5,0),(3,0),(224715561779,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma es:safe 10940214155 10857369600 1 151 48:=Z 10940214155 10857369600 1 151 [(95,0),(3,0),(5,0),(47790475963,0),(3,0),(7,0),(149489393797,0),(3,0),(69192066233,0),(13,0),(3,0),(255522294347,0),(5,0),(3,0),(66591523349,0),(65,0),(3,0),(5,0),(11,0),(3,0),(49583560721,0),(342657515887,0),(3,0),(310898904803,0),(54224704729,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(219769763377,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(399853799489,0),(313010352031,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ew:safe 10940214155 10857369600 1 247 9:=Z 10940214155 10857369600 1 247 [(13,0),(3,0),(269862343901,0),(11,0),(3,0),(215,0),(7,0),(3,0),(480278056217,0)] (by decide)
private lemma hO:a5 10940214155 10857369600 1:=a6 (n:=105) (join la (join es ew)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lf:safe 10940214155 10857369600 2 55 48:=Z 10940214155 10857369600 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13877403246079,0),(65,0),(3,0),(11,0),(5,0),(3,0),(43491423486631,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ez:safe 10940214155 10857369600 2 151 48:=Z 10940214155 10857369600 2 151 [(1870239822271,0),(3,0),(5,0),(24172958440759,0),(3,0),(7,0),(95,0),(3,0),(31513754049439,0),(13,0),(3,0),(47735808314839,0),(5,0),(3,0),(62860393154071,0),(58907148379111,0),(3,0),(5,0),(11,0),(3,0),(845,0),(77589382426159,0),(3,0),(95,0),(43947030891871,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(98473909906159,0),(3,0),(13641596818999,0),(16593906358471,0),(3,0),(67042748791999,0),(5,0),(3,0),(95,0),(96721107884431,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eC:safe 10940214155 10857369600 2 247 9:=Z 10940214155 10857369600 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(23023068931759,0),(7,0),(3,0),(65,0)] (by decide)
private lemma hQ:a5 10940214155 10857369600 2:=a6 (n:=105) (join lf (join ez eC)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma li:safe 10940214155 10857369600 3 55 48:=Z 10940214155 10857369600 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(4368822076607509,0),(3,0),(11,0),(5,0),(3,0),(1941843839707979,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eF:safe 10940214155 10857369600 3 151 48:=Z 10940214155 10857369600 3 151 [(1235,0),(3,0),(5,0),(8124131062315747,0),(3,0),(7,0),(2649404872067293,0),(3,0),(3644372231148617,0),(13,0),(3,0),(1769234435724563,0),(5,0),(3,0),(9074185014136589,0),(65,0),(3,0),(5,0),(11,0),(3,0),(6978685702103441,0),(10645901931006703,0),(3,0),(13333136857380827,0),(6372578064668329,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(15345368936470513,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(17658795281416831,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eI:safe 10940214155 10857369600 3 247 9:=Z 10940214155 10857369600 3 247 [(13,0),(3,0),(2217350861456741,0),(11,0),(3,0),(215,0),(7,0),(3,0),(18050144434105193,0)] (by decide)
private lemma hS:a5 10940214155 10857369600 3:=a6 (n:=105) (join li (join eF eI)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ll:safe 10940214155 10857369600 4 55 35:=Z 10940214155 10857369600 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma hU:a5 10940214155 10857369600 4:=a6 (n:=35) ll (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lq:safe 10940214155 10857369600 5 55 1:=Z 10940214155 10857369600 5 55 [(5,0)] (by decide)
private lemma hW:a5 10940214155 10857369600 5:=a6 (n:=1) lq (by decide)
private lemma hY:a5 10940214155 10857369600 6:=a6 (n:=0) (by intro i hi;omega) (by decide)
private lemma b8:R 10940214155 10857369600 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact hO
 ·exact hQ
 ·exact hS
 ·exact hU
 ·exact hW
 ·exact hY
private lemma qw:R 206419135 201062400 [53]:=G (r b8 (r (fun _=>U 1131617747 (by decide)) (r (fun _=>U 4916374118119 (by decide)) (r (fun _=>U 281044761648683 (by decide)) (r (fun _=>U 14179416120312031 (by decide)) (H (by decide)))))))
private lemma qy:R 8876022805 8650252800 [53]:=G (r (fun _=>U 72267410317 (by decide)) (r (fun _=>U 4315391498489 (by decide)) (r (fun _=>U 55053485242933 (by decide)) (r (fun _=>U 4187629975429121 (by decide)) (H (by decide))))))
private lemma qA:R 381668980615 371965440000 [53]:=G (r (fun _=>U 1271374263079 (by decide)) (r (fun _=>U 208399027681643 (by decide)) (r (fun _=>U 191311402080031 (by decide)) (H (by decide)))))
private lemma qC:R 16411766166445 15994518489600 [53]:=G (r (fun _=>U 20346411673333 (by decide)) (r (fun _=>U 1790562831924161 (by decide)) (H (by decide))))
private lemma qE:R 705705945157135 687764299622400 [53]:=G (r (fun _=>U 65 (by decide)) (H (by decide)))
private lemma A4:R 4800445 4569600 [43,53]:=G (r qw (r qy (r qA (r qC (r qE (r (G (H (by decide))) (H (by decide))))))))
private lemma qG:R 4747640105 4632812800 [53]:=G (r (fun _=>U 47458980137 (by decide)) (r (fun _=>U 550871519909 (by decide)) (r (fun _=>U 54157573458353 (by decide)) (r (fun _=>U 5032499178823181 (by decide)) (H (by decide))))))
private lemma qI:R 204148524515 199316241600 [53]:=G (r (fun _=>U 68301030779 (by decide)) (r (fun _=>U 21337152191023 (by decide)) (r (fun _=>U 3404187720794771 (by decide)) (H (by decide)))))
private lemma qK:R 8778386554145 8570703680000 [53]:=G (r (fun _=>U 25330328789873 (by decide)) (r (fun _=>U 2197197797332941 (by decide)) (H (by decide))))
private lemma qM:R 377470621828235 368540363531200 [53]:=G (r (fun _=>U 1088025094194131 (by decide)) (H (by decide)))
private lemma A6:R 110410235 105291200 [43,53]:=G (r qG (r qI (r qK (r qM (r (G (H (by decide))) (H (by decide)))))))
private lemma qO:R 109195722415 106563072000 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide)))))
private lemma qQ:R 4695416063845 4584633984000 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma qS:R 201902890745335 197141683200000 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma A8:R 2539435405 2421888000 [43,53]:=G (r qO (r qQ (r qS (r (G (H (by decide))) (H (by decide))))))
private lemma qU:R 2511501615545 2450959033600 [53]:=G (r (fun _=>U 10689669682073 (by decide)) (r (fun _=>U 139924854600021 (by decide)) (H (by decide))))
private lemma qW:R 107994569468435 105446942059200 [53]:=G (r (fun _=>U 199559756504651 (by decide)) (H (by decide)))
private lemma Aa:R 58407014315 55703614400 [43,53]:=G (r qU (r qW (r (G (H (by decide))) (H (by decide)))))
private lemma qY:R 57764537157535 56372066150400 [53]:=G (r (fun _=>U 845 (by decide)) (H (by decide)))
private lemma Ac:R 1343361329245 1281183321600 [43,53]:=G (r qY (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide)))))
private lemma r0:R 1328584354623305 1296557529836800 [53]:=G (r (fun _=>U 5021938098768137 (by decide)) (H (by decide)))
private lemma Ae:R 30897310572635 29467216587200 [43,53]:=G (r r0 (r (G (H (by decide))) (H (by decide))))
private lemma Ag:R 710638143170605 677745981696000 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ai:R 16344677292923915 15588157579198400 [43,53]:=G (H (by decide))
private lemma Kx:R 208715 190400 [23,43,53]:=G (r A4 (r A6 (r A8 (r Aa (r Ac (r Ae (r Ag (r Ai (H (by decide))))))))))
private lemma r2:R 3921963565 3830238720 [53]:=G (r (fun _=>U 8063598709 (by decide)) (r (fun _=>U 184870825793 (by decide)) (r (fun _=>U 40161589854301 (by decide)) (r (fun _=>U 3588335874415241 (by decide)) (H (by decide))))))
private lemma r4:R 168644433295 164787315840 [53]:=G (r (fun _=>U 983758818271 (by decide)) (r (fun _=>U 31027803294659 (by decide)) (r (fun _=>U 3048795703263127 (by decide)) (H (by decide)))))
private lemma r6:R 7251710631685 7085941632000 [53]:=G (r (fun _=>U 25608019258141 (by decide)) (r (fun _=>U 3896307140045897 (by decide)) (H (by decide))))
private lemma r8:R 311823557162455 304695577226880 [53]:=G (r (fun _=>U 1304809320362455 (by decide)) (H (by decide)))
private lemma Ak:R 91208455 87050880 [43,53]:=G (r r2 (r r4 (r r6 (r r8 (r (G (H (by decide))) (H (by decide)))))))
private lemma ra:R 90205161995 88255083840 [53]:=G (r (fun _=>U 112310134355 (by decide)) (r (fun _=>U 33362873788711 (by decide)) (r (fun _=>U 2444051413427627 (by decide)) (H (by decide)))))
private lemma rc:R 3878821965785 3796974402480 [53]:=G (r (fun _=>U 8206192455929 (by decide)) (r (fun _=>U 1053808066405477 (by decide)) (H (by decide))))
private lemma re:R 166789344528755 163271905104000 [53]:=G (r (fun _=>U 658534733381867 (by decide)) (H (by decide)))
private lemma Am:R 2097794465 2005797360 [43,53]:=G (r ra (r rc (r re (r (G (H (by decide))) (H (by decide))))))
private lemma rg:R 2074718725885 2030026521600 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma ri:R 89212905213055 87337277395200 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Ao:R 48249272695 46136966400 [43,53]:=G (r rg (r ri (r (G (H (by decide))) (H (by decide)))))
private lemma rk:R 47718530695355 46690769590080 [53]:=G (r (fun _=>U 199856543108003 (by decide)) (H (by decide)))
private lemma rm:R 2051896819900265 2008764246227760 [53]:=G (r (fun _=>U 403098759882761 (by decide)) (H (by decide)))
private lemma Aq:R 1109733271985 1061153854320 [43,53]:=G (r rk (r rm (r (G (H (by decide))) (H (by decide)))))
private lemma rn:R 1097526205993165 1073887860165120 [53]:=G (r (fun _=>U 845 (by decide)) (H (by decide)))
private lemma As:R 25523865255655 24406542276480 [43,53]:=G (r rn (r (G (H (by decide))) (H (by decide))))
private lemma Au:R 587048900880065 561350475986160 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Aw:R 13502124720241495 12911060951308800 [43,53]:=G (H (by decide))
private lemma Kz:R 3965585 3627120 [23,43,53]:=G (r Ak (r Am (r Ao (r Aq (r As (r Au (r Aw (H (by decide)))))))))
private lemma rp:R 74517307735 72784588800 [53]:=G (r (fun _=>U 381946653271 (by decide)) (r (fun _=>U 27479955577307 (by decide)) (r (fun _=>U 877647766627279 (by decide)) (H (by decide)))))
private lemma rr:R 3204244232605 3131391513600 [53]:=G (r (fun _=>U 23753123441797 (by decide)) (r (fun _=>U 821546293293329 (by decide)) (H (by decide))))
private lemma rv:R 137782502002015 134651489280000 [53]:=G (r (fun _=>U 1061219067457039 (by decide)) (H (by decide)))
private lemma Ay:R 1732960645 1654195200 [43,53]:=G (r rp (r rr (r rv (r (G (H (by decide))) (H (by decide))))))
private lemma ry:R 1713898077905 1677078233600 [53]:=G (r (fun _=>U 4737319869377 (by decide)) (r (fun _=>U 422111881535709 (by decide)) (H (by decide))))
private lemma rA:R 73697617349915 72152479459200 [53]:=G (r (fun _=>U 291986667720899 (by decide)) (H (by decide)))
private lemma AA:R 39858094835 38115414400 [43,53]:=G (r ry (r rA (r (G (H (by decide))) (H (by decide)))))
private lemma rC:R 39419655791815 38575832064000 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma rE:R 1695045199048045 1659637502208000 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma AC:R 916736181205 876723456000 [43,53]:=G (r rC (r rE (r (G (H (by decide))) (H (by decide)))))
private lemma rF:R 906652083211745 887247170163200 [53]:=G (r (fun _=>U 4376804245423793 (by decide)) (H (by decide)))
private lemma AE:R 21084932167715 20164708412800 [43,53]:=G (r rF (r (G (H (by decide))) (H (by decide))))
private lemma AG:R 484953439857445 463788362419200 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma AI:R 11153929116721235 10667132404566400 [43,53]:=G (H (by decide))
private lemma KB:R 75346115 68924800 [23,43,53]:=G (r Ay (r AA (r AC (r AE (r AG (r AI (H (by decide))))))))
private lemma rH:R 1415828846965 1382917240320 [53]:=G (r (fun _=>U 3695070631213 (by decide)) (r (fun _=>U 163097396002841 (by decide)) (H (by decide))))
private lemma rJ:R 60880640419495 59496871271040 [53]:=G (r (fun _=>U 305545452082951 (by decide)) (H (by decide)))
private lemma AK:R 32926252255 31429937280 [43,53]:=G (r rH (r rJ (r (G (H (by decide))) (H (by decide)))))
private lemma rL:R 32564063480195 31864718079040 [53]:=G (r (fun _=>U 128140626810971 (by decide)) (r (fun _=>U 2939262556590671 (by decide)) (H (by decide))))
private lemma rN:R 1400254729648385 1370907075536880 [53]:=G (r (fun _=>U 1449746002995281 (by decide)) (H (by decide)))
private lemma AM:R 757303801865 724198138160 [43,53]:=G (r rL (r rN (r (G (H (by decide))) (H (by decide)))))
private lemma rP:R 748973460044485 732946137369600 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma AO:R 17417987442895 16657866758400 [43,53]:=G (r rP (r (G (H (by decide))) (H (by decide))))
private lemma AQ:R 400613711186585 383132245023920 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma AS:R 9214115357291455 8812042945130880 [43,53]:=G (H (by decide))
private lemma KD:R 1431576185 1309580720 [23,43,53]:=G (r AK (r AM (r AO (r AQ (r AS (H (by decide)))))))
private lemma rR:R 26900748092335 26275437619200 [53]:=G (r (fun _=>U 7271116617151 (by decide)) (r (fun _=>U 1379052326616227 (by decide)) (H (by decide))))
private lemma rT:R 1156732167970405 1130440986662400 [53]:=G (r (fun _=>U 3939868215920317 (by decide)) (H (by decide)))
private lemma AU:R 625598792845 597169036800 [43,53]:=G (r rR (r rT (r (G (H (by decide))) (H (by decide)))))
private lemma rV:R 618717206123705 605429875142400 [53]:=G (r (fun _=>U 4100655296497817 (by decide)) (H (by decide)))
private lemma AW:R 14388772235435 13759769889600 [43,53]:=G (r rV (r (G (H (by decide))) (H (by decide))))
private lemma AY:R 330941761415005 316499589504000 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma B0:R 7611660512545115 7279515440635200 [43,53]:=G (H (by decide))
private lemma KF:R 27199947515 24882043200 [23,43,53]:=G (r AU (r AW (r AY (r B0 (H (by decide))))))
private lemma rX:R 511114213754365 499233324817920 [53]:=G (r (fun _=>U 2714612270849317 (by decide)) (H (by decide)))
private lemma B2:R 11886377064055 11346211927680 [43,53]:=G (r rX (r (G (H (by decide))) (H (by decide))))
private lemma B4:R 273386672473265 261435633166960 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma B6:R 6287893466885095 6013492321670400 [43,53]:=G (H (by decide))
private lemma KH:R 516799002785 472758830320 [23,43,53]:=G (r B2 (r B4 (r B6 (H (by decide)))))
private lemma B8:R 225841164217045 215578026854400 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ba:R 5194346776992035 4967277035436800 [43,53]:=G (H (by decide))
private lemma KJ:R 9819181052915 8982417785600 [23,43,53]:=G (r B8 (r Ba (H (by decide))))
private lemma Bc:R 4290982120123855 4095982510462080 [43,53]:=G (H (by decide))
private lemma Be:R 98692588762848665 94378263678563760 [43,53]:=G (H (by decide))
private lemma KL:R 186564440005385 170665937935920 [23,43,53]:=G (r Bc (r Be (H (by decide))))
private lemma Bf:R 81528660282353245 77823667699008000 [43,53]:=G (H (by decide))
private lemma KN:R 3544724360102315 3242652820792000 [23,43,53]:=G (r Bf (H (by decide)))
private lemma HO:R 67349762841943985 61610403595057520 [23,43,53]:=G (H (by decide))
private lemma QJ:R 10985 9520 [19,23,43,53]:=G (r Kx (r Kz (r KB (r KD (r KF (r KH (r KJ (r KL (r KN (r HO (H (by decide))))))))))))
private lemma rZ:R 2683448755 2613895680 [53]:=G (r (fun _=>U 16216778923 (by decide)) (r (fun _=>U 548010827615 (by decide)) (r (fun _=>U 45027334552003 (by decide)) (r (fun _=>U 3205444662527255 (by decide)) (H (by decide))))))
private lemma s1:R 115388296465 112456920960 [53]:=G (r (fun _=>U 1033788804481 (by decide)) (r (fun _=>U 7856267559965 (by decide)) (r (fun _=>U 2439414808553161 (by decide)) (H (by decide)))))
private lemma s3:R 4961696747995 4835707008000 [53]:=G (r (fun _=>U 1475652263683 (by decide)) (r (fun _=>U 2051079283975511 (by decide)) (H (by decide))))
private lemma s5:R 213352960163785 207935460750720 [53]:=G (r (fun _=>U 644446737628297 (by decide)) (H (by decide)))
private lemma Bh:R 62405785 59406720 [43,53]:=G (r rZ (r s1 (r s3 (r s5 (r (G (H (by decide))) (H (by decide)))))))
private lemma s7:R 61719321365 60228512960 [53]:=G (r (fun _=>U 152799711629 (by decide)) (r (fun _=>U 9107161398905 (by decide)) (r (fun _=>U 1037800927488821 (by decide)) (H (by decide)))))
private lemma s9:R 2653930818695 2591194887120 [53]:=G (r (fun _=>U 15127620684167 (by decide)) (r (fun _=>U 867778362637483 (by decide)) (H (by decide))))
private lemma sc:R 114119025203885 111422748976000 [53]:=G (r (fun _=>U 145766113426421 (by decide)) (H (by decide)))
private lemma Bj:R 1435333055 1368829840 [43,53]:=G (r s7 (r s9 (r sc (r (G (H (by decide))) (H (by decide))))))
private lemma se:R 1419544391395 1385364710400 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma sg:R 61040408829985 59602168108800 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Bl:R 33012660265 31485561600 [43,53]:=G (r se (r sg (r (G (H (by decide))) (H (by decide)))))
private lemma si:R 32649521002085 31863497251520 [53]:=G (r (fun _=>U 83119085936957 (by decide)) (r (fun _=>U 6122485986851177 (by decide)) (H (by decide))))
private lemma sk:R 1403929403089655 1370854552207440 [53]:=G (r (fun _=>U 11584529819926487 (by decide)) (H (by decide)))
private lemma Bn:R 759291186095 724170392080 [43,53]:=G (r si (r sk (r (G (H (by decide))) (H (by decide)))))
private lemma sn:R 750938983047955 732860545697280 [53]:=G (r (fun _=>U 845 (by decide)) (H (by decide)))
private lemma Bp:R 17463697280185 16655921493120 [43,53]:=G (r sn (r (G (H (by decide))) (H (by decide))))
private lemma Br:R 401665037444255 383086196817040 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Bt:R 9238295861217865 8810982529267200 [43,53]:=G (H (by decide))
private lemma KP:R 2713295 2475280 [23,43,53]:=G (r Bh (r Bj (r Bl (r Bn (r Bp (r Br (r Bt (H (by decide)))))))))
private lemma sr:R 50985526345 49794712704 [53]:=G (r (fun _=>U 793524258313 (by decide)) (r (fun _=>U 23838453854597 (by decide)) (r (fun _=>U 444302000256913 (by decide)) (H (by decide)))))
private lemma su:R 2192377632835 2142304344288 [53]:=G (r (fun _=>U 63497869714459 (by decide)) (r (fun _=>U 5883884960754959 (by decide)) (H (by decide))))
private lemma sx:R 94272238211905 92120218502400 [53]:=G (r (fun _=>U 131741242191697 (by decide)) (H (by decide)))
private lemma Bv:R 1185709915 1131698016 [43,53]:=G (r sr (r su (r sx (r (G (H (by decide))) (H (by decide))))))
private lemma sA:R 1172667105935 1147353171888 [53]:=G (r (fun _=>U 11827729262399 (by decide)) (r (fun _=>U 2696806193062627 (by decide)) (H (by decide))))
private lemma sC:R 50424685555205 49362262599636 [53]:=G (r (fun _=>U 112367587254581 (by decide)) (H (by decide)))
private lemma Bx:R 27271328045 26076208452 [43,53]:=G (r sA (r sC (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide))))))
private lemma sE:R 26971343436505 26391197733120 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma sG:R 1159767767769715 1135421302472640 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Bz:R 627240545035 599799948480 [43,53]:=G (r sE (r sG (r (G (H (by decide))) (H (by decide)))))
private lemma sI:R 620340899039615 606999622641456 [53]:=G (r (fun _=>U 2626069702065167 (by decide)) (H (by decide)))
private lemma BB:R 14426532535805 13795445969124 [43,53]:=G (r sI (r (G (H (by decide))) (H (by decide))))
private lemma BD:R 331810248323515 317295304443936 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma BF:R 7631635711440845 7297792049364612 [43,53]:=G (H (by decide))
private lemma KR:R 51552605 47154084 [23,43,53]:=G (r Bv (r Bx (r Bz (r BB (r BD (r BF (H (by decide))))))))
private lemma sK:R 968725000555 946230236160 [53]:=G (r (fun _=>U 1510471145203 (by decide)) (r (fun _=>U 358753308684167 (by decide)) (H (by decide))))
private lemma sM:R 41655175023865 40709405387520 [53]:=G (r (fun _=>U 294606602186329 (by decide)) (H (by decide)))
private lemma sO:R 1791172526026195 1750525936896000 [53]:=G (r (fun _=>U 2898309864248203 (by decide)) (H (by decide)))
private lemma BH:R 22528488385 21505232640 [43,53]:=G (r sK (r sM (r sO (r (G (H (by decide))) (H (by decide))))))
private lemma sP:R 22280675012765 21802721691520 [53]:=G (r (fun _=>U 46848529747589 (by decide)) (r (fun _=>U 7891494600738321 (by decide)) (H (by decide))))
private lemma sR:R 958069025548895 938012549137440 [53]:=G (r (fun _=>U 4556775112317263 (by decide)) (H (by decide)))
private lemma BJ:R 518155232855 495516402080 [43,53]:=G (r sP (r sR (r (G (H (by decide))) (H (by decide)))))
private lemma sT:R 512455525293595 501502025164800 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma BL:R 11917570355665 11397773299200 [43,53]:=G (r sT (r (G (H (by decide))) (H (by decide))))
private lemma BN:R 274104118180295 262149681932960 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma BP:R 6304394718146785 6029443580509440 [43,53]:=G (H (by decide))
private lemma KT:R 979499495 896051360 [23,43,53]:=G (r BH (r BJ (r BL (r BN (r BP (H (by decide)))))))
private lemma sV:R 18405775010545 17978505181824 [53]:=G (r (fun _=>U 694440126038689 (by decide)) (r (fun _=>U 42958324050002621 (by decide)) (H (by decide))))
private lemma sX:R 791448325453435 773484325208928 [53]:=G (r (fun _=>U 33514723081361827 (by decide)) (H (by decide)))
private lemma BR:R 428041279315 408602390496 [43,53]:=G (r sV (r sX (r (G (H (by decide))) (H (by decide)))))
private lemma sZ:R 423332825242535 414254723564528 [53]:=G (r (fun _=>U 10602140351474471 (by decide)) (H (by decide)))
private lemma BT:R 9844949424245 9414880081012 [43,53]:=G (r sZ (r (G (H (by decide))) (H (by decide))))
private lemma BV:R 226433836757635 216559266962880 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma BX:R 5207978245425605 4980880165245844 [43,53]:=G (H (by decide))
private lemma KV:R 18610490405 17025099604 [23,43,53]:=G (r BR (r BT (r BV (r BX (H (by decide))))))
private lemma t1:R 349709725200355 341591729149440 [53]:=G (r (fun _=>U 718901926150651 (by decide)) (H (by decide)))
private lemma BZ:R 8132784306985 7763448389760 [43,53]:=G (r t1 (r (G (H (by decide))) (H (by decide))))
private lemma C1:R 187054039060655 178882789980720 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma C3:R 4302242898395065 4114627646572800 [43,53]:=G (H (by decide))
private lemma C5:R 98951586663086495 94636759348190640 [43,53]:=G (H (by decide))
private lemma KX:R 353599317695 323477016240 [23,43,53]:=G (r BZ (r C1 (r C3 (r C5 (H (by decide))))))
private lemma C6:R 154522901832715 147505522375776 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma C8:R 3554026742152445 3398773078075172 [43,53]:=G (H (by decide))
private lemma Ca:R 81742615069506235 78177926859161280 [43,53]:=G (H (by decide))
private lemma KZ:R 6718387036205 6146063432324 [23,43,53]:=G (r C6 (r C8 (r Ca (H (by decide)))))
private lemma Cc:R 2935935134821585 2802604928110080 [43,53]:=G (H (by decide))
private lemma Ce:R 67526508100896455 64576688551869760 [43,53]:=G (H (by decide))
private lemma L1:R 127649353687895 116775205337920 [23,43,53]:=G (r Cc (r Ce (H (by decide))))
private lemma Cg:R 55782767561610115 53249493637061856 [43,53]:=G (H (by decide))
private lemma L3:R 2425337720070005 2218728901544244 [23,43,53]:=G (r Cg (H (by decide)))
private lemma L5:R 46081416681330095 42155849129464400 [23,43,53]:=G (H (by decide))
private lemma QM:R 142805 123764 [19,23,43,53]:=G (r KP (r KR (r KT (r KV (r KX (r KZ (r L1 (r L3 (r L5 (H (by decide)))))))))))
private lemma t3:R 34884833815 33980728320 [53]:=G (r (fun _=>U 222023106967 (by decide)) (r (fun _=>U 17446689305627 (by decide)) (r (fun _=>U 385989163207951 (by decide)) (H (by decide)))))
private lemma t5:R 1500047854045 1461943607040 [53]:=G (r (fun _=>U 6210662150725 (by decide)) (r (fun _=>U 27678956873681 (by decide)) (H (by decide))))
private lemma t7:R 64502057723935 62864347392000 [53]:=G (r (fun _=>U 358875491411791 (by decide)) (H (by decide)))
private lemma Ci:R 811275205 772289280 [43,53]:=G (r t3 (r t5 (r t7 (r (G (H (by decide))) (H (by decide))))))
private lemma t9:R 802351177745 782972615040 [53]:=G (r (fun _=>U 8096106193793 (by decide)) (r (fun _=>U 144503360797597 (by decide)) (H (by decide))))
private lemma tb:R 34501100643035 33685617278880 [53]:=G (r (fun _=>U 348743356356803 (by decide)) (r (fun _=>U 18523754554833175 (by decide)) (H (by decide))))
private lemma td:R 1483547327650505 1448499337824000 [53]:=G (r (fun _=>U 2540700123022217 (by decide)) (H (by decide)))
private lemma Ck:R 18659329715 17794832160 [43,53]:=G (r t9 (r tb (r td (r (G (H (by decide))) (H (by decide))))))
private lemma tf:R 18454077088135 18009786009600 [53]:=G (r (fun _=>U 265 (by decide)) (r (fun _=>U 265 (by decide)) (H (by decide))))
private lemma th:R 793525314789805 774830111731200 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Cm:R 429164583445 409313318400 [43,53]:=G (r tf (r th (r (G (H (by decide))) (H (by decide)))))
private lemma tj:R 424443773027105 414226494084480 [53]:=G (r (fun _=>U 421438544858993 (by decide)) (H (by decide)))
private lemma Co:R 9870785419235 9414238501920 [43,53]:=G (r tj (r (G (H (by decide))) (H (by decide))))
private lemma Cq:R 227028064642405 216527517722880 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Cs:R 5221645486775315 4980132939804960 [43,53]:=G (H (by decide))
private lemma L7:R 35272835 32178720 [23,43,53]:=G (r Ci (r Ck (r Cm (r Co (r Cq (r Cs (H (by decide))))))))
private lemma tl:R 662811842485 647332874496 [53]:=G (r (fun _=>U 31997923840237 (by decide)) (r (fun _=>U 1018589641782233 (by decide)) (r (fun _=>U 18832434155062933 (by decide)) (H (by decide)))))
private lemma tn:R 28500909226855 27850025714112 [53]:=G (r (fun _=>U 451144118726215 (by decide)) (r (fun _=>U 54270346215756107 (by decide)) (H (by decide))))
private lemma tr:R 1225539096754765 1197565817817600 [53]:=G (r (fun _=>U 5489674558796629 (by decide)) (H (by decide)))
private lemma Cu:R 15414228895 14712110784 [43,53]:=G (r tl (r tn (r tr (r (G (H (by decide))) (H (by decide))))))
private lemma tt:R 15244672377155 14915628316512 [53]:=G (r (fun _=>U 567652682272283 (by decide)) (r (fun _=>U 155082452993263 (by decide)) (H (by decide))))
private lemma tv:R 655520912217665 641711009162664 [53]:=G (r (fun _=>U 16892189779373537 (by decide)) (H (by decide)))
private lemma Cw:R 354527264585 338991552648 [43,53]:=G (r tt (r tv (r (G (H (by decide))) (H (by decide)))))
private lemma tx:R 350627464674565 343086423482880 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Cy:R 8154127085455 7797418715520 [43,53]:=G (r tx (r (G (H (by decide))) (H (by decide))))
private lemma CA:R 187544922965465 179341243461576 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma CC:R 4313533228205695 4124849212620864 [43,53]:=G (H (by decide))
private lemma CE:R 99211264248730985 94871532503284488 [43,53]:=G (H (by decide))
private lemma L9:R 670183865 613004616 [23,43,53]:=G (r Cu (r Cw (r Cy (r CA (r CC (r CE (H (by decide))))))))
private lemma tz:R 12593425007215 12301023651840 [53]:=G (r (fun _=>U 9429561160447 (by decide)) (r (fun _=>U 2491669023753443 (by decide)) (H (by decide))))
private lemma tB:R 541517275310245 529223585748480 [53]:=G (r (fun _=>U 4749223220536957 (by decide)) (H (by decide)))
private lemma CF:R 292870349005 279568719360 [43,53]:=G (r tz (r tB (r (G (H (by decide))) (H (by decide)))))
private lemma tD:R 289648775165945 283436086644480 [53]:=G (r (fun _=>U 612680062512473 (by decide)) (H (by decide)))
private lemma CH:R 6736018027115 6441729241920 [43,53]:=G (r tD (r (G (H (by decide))) (H (by decide))))
private lemma CJ:R 154928414623645 148171421260800 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma CL:R 3563353536343835 3407954337695040 [43,53]:=G (H (by decide))
private lemma CN:R 81957131335908205 78382961415682560 [43,53]:=G (H (by decide))
private lemma Lb:R 12733493435 11648696640 [23,43,53]:=G (r CF (r CH (r CJ (r CL (r CN (H (by decide)))))))
private lemma tF:R 239275075137085 233721148421376 [53]:=G (r (fun _=>U 2690406633047269 (by decide)) (H (by decide)))
private lemma CP:R 5564536631095 5311844282304 [43,53]:=G (r tF (r (G (H (by decide))) (H (by decide))))
private lemma CR:R 127984342515185 122393745338088 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma CT:R 2943639877849255 2815277469621120 [43,53]:=G (H (by decide))
private lemma CV:R 67703717190532865 64751603128130856 [43,53]:=G (H (by decide))
private lemma Ld:R 241936375265 221326845096 [23,43,53]:=G (r CP (r CR (r CT (r CV (H (by decide))))))
private lemma CX:R 105726195990805 100925079978240 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma CZ:R 2431702507788515 2325482051165280 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma D1:R 55929157679135845 53490292388467200 [43,53]:=G (H (by decide))
private lemma Lf:R 4596791130035 4205211665760 [23,43,53]:=G (r CX (r CZ (r D1 (H (by decide)))))
private lemma D3:R 2008797723825295 1917576558201024 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma D5:R 46202347647981785 44184159861881928 [43,53]:=G (H (by decide))
private lemma Lh:R 87339031470665 79899023258376 [23,43,53]:=G (r D3 (r D5 (H (by decide))))
private lemma D7:R 38167156752680605 36433954644433920 [43,53]:=G (H (by decide))
private lemma Lj:R 1659441597942635 1518081443518080 [23,43,53]:=G (r D7 (H (by decide)))
private lemma Ll:R 31529390360910065 28843547428452456 [23,43,53]:=G (H (by decide))
private lemma QO:R 1856465 1608936 [19,23,43,53]:=G (r L7 (r L9 (r Lb (r Ld (r Lf (r Lh (r Lj (r Ll (H (by decide))))))))))
private lemma tH:R 453502839595 441749552640 [53]:=G (r (fun _=>U 3166370625331 (by decide)) (r (fun _=>U 190373785016519 (by decide)) (r (fun _=>U 7707435772558987 (by decide)) (H (by decide)))))
private lemma tJ:R 19500622102585 19005270526080 [53]:=G (r (fun _=>U 43231073528857 (by decide)) (r (fun _=>U 4944624429480917 (by decide)) (H (by decide))))
private lemma tL:R 838526750411155 817236672384000 [53]:=G (r (fun _=>U 3028967969487307 (by decide)) (H (by decide)))
private lemma D9:R 10546577665 10039762560 [43,53]:=G (r tH (r tJ (r tL (r (G (H (by decide))) (H (by decide))))))
private lemma tN:R 10430565310685 10178645942080 [53]:=G (r (fun _=>U 57077264973125 (by decide)) (r (fun _=>U 4056326292821841 (by decide)) (H (by decide))))
private lemma tP:R 448514308359455 437913108371760 [53]:=G (r (fun _=>U 2738638567648079 (by decide)) (H (by decide)))
private lemma Db:R 242571286295 231332862320 [43,53]:=G (r tN (r tP (r (G (H (by decide))) (H (by decide)))))
private lemma tR:R 239903002145755 234127262899200 [53]:=G (r (fun _=>U 265 (by decide)) (H (by decide)))
private lemma Dd:R 5579139584785 5321074156800 [43,53]:=G (r tR (r (G (H (by decide))) (H (by decide))))
private lemma Df:R 128320210450055 122385123929840 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Dh:R 2951364840351265 2814858268709760 [43,53]:=G (H (by decide))
private lemma Dj:R 67881391328079095 64741740598647920 [43,53]:=G (H (by decide))
private lemma Ln:R 458546855 418323440 [23,43,53]:=G (r D9 (r Db (r Dd (r Df (r Dh (r Dj (H (by decide))))))))
private lemma tT:R 8616553952305 8415328977792 [53]:=G (r (fun _=>U 92822457252961 (by decide)) (r (fun _=>U 11718747340461053 (by decide)) (H (by decide))))
private lemma tV:R 370511819949115 362050403521824 [53]:=G (r (fun _=>U 17824517769360739 (by decide)) (H (by decide)))
private lemma Dl:R 200384975635 191257476768 [43,53]:=G (r tT (r tV (r (G (H (by decide))) (H (by decide)))))
private lemma tX:R 198180740903015 193903205196624 [53]:=G (r (fun _=>U 983689817186567 (by decide)) (H (by decide)))
private lemma Dn:R 4608854439605 4406891027196 [43,53]:=G (r tX (r (G (H (by decide))) (H (by decide))))
private lemma Dp:R 106003652110915 101366462687040 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Dr:R 2438083998551045 2331436610863452 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Dt:R 56075931966674035 53623050018920928 [43,53]:=G (H (by decide))
private lemma Lp:R 8712390245 7969061532 [23,43,53]:=G (r Dl (r Dn (r Dp (r Dr (r Dt (H (by decide)))))))
private lemma tZ:R 163714525093795 159913338055680 [53]:=G (r (fun _=>U 156047439405115 (by decide)) (H (by decide)))
private lemma Dv:R 3807314537065 3634394046720 [43,53]:=G (r tZ (r (G (H (by decide))) (H (by decide))))
private lemma Dx:R 87568234352495 83742496159840 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Dz:R 2014069390107385 1926228844761600 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DB:R 46323595972469855 44303414862602080 [43,53]:=G (H (by decide))
private lemma Lr:R 165535414655 151433085280 [23,43,53]:=G (r Dv (r Dx (r Dz (r DB (H (by decide))))))
private lemma DD:R 72338976204235 69053988875808 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DF:R 1663796452697405 1591118993680076 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DH:R 38267318412040315 36598614104178240 [43,53]:=G (H (by decide))
private lemma Lt:R 3145172878445 2877249536492 [23,43,53]:=G (r DD (r DF (r DH (H (by decide)))))
private lemma DJ:R 1374440547880465 1312026290628480 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DL:R 31612132601250695 30231272446564560 [43,53]:=G (H (by decide))
private lemma Lv:R 59758284690455 54667762109520 [23,43,53]:=G (r DJ (r DL (H (by decide))))
private lemma DN:R 26114370409728835 24928500023929248 [43,53]:=G (H (by decide))
private lemma Lx:R 1135407409118645 1038687500997052 [23,43,53]:=G (r DN (H (by decide)))
private lemma Lz:R 21572740773254255 19735062539860160 [23,43,53]:=G (H (by decide))
private lemma QQ:R 24134045 20916172 [19,23,43,53]:=G (r Ln (r Lp (r Lr (r Lt (r Lv (r Lx (r Lz (H (by decide)))))))))
private lemma u1:R 5895536914735 5742744268800 [53]:=G (r (fun _=>U 47075619586111 (by decide)) (r (fun _=>U 1320202449745187 (by decide)) (H (by decide))))
private lemma u3:R 253508087333605 247068520473600 [53]:=G (r (fun _=>U 994227735323197 (by decide)) (H (by decide)))
private lemma DP:R 137105509645 130516915200 [43,53]:=G (r u1 (r u3 (r (G (H (by decide))) (H (by decide)))))
private lemma u5:R 135597349038905 132322399193600 [53]:=G (r (fun _=>U 3057988429337 (by decide)) (H (by decide)))
private lemma DR:R 3153426721835 3007327254400 [43,53]:=G (r u5 (r (G (H (by decide))) (H (by decide))))
private lemma DT:R 72528814602205 69173965056000 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DV:R 1668162735850715 1591006634492800 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma DX:R 38367742924566445 36593158031539200 [43,53]:=G (H (by decide))
private lemma LB:R 5961109115 5438204800 [23,43,53]:=G (r DP (r DR (r DT (r DV (r DX (H (by decide)))))))
private lemma u7:R 112015201379965 109399278320640 [53]:=G (r (fun _=>U 1026650767074469 (by decide)) (H (by decide)))
private lemma DZ:R 2605004683255 2486347234560 [43,53]:=G (r u7 (r (G (H (by decide))) (H (by decide))))
private lemma E1:R 59915107714865 57289584196320 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma E3:R 1378047477441895 1317764034316800 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma E5:R 31695091981163585 30308676387087840 [43,53]:=G (H (by decide))
private lemma LD:R 113261073185 103597801440 [23,43,53]:=G (r DZ (r E1 (r E3 (r E5 (H (by decide))))))
private lemma E7:R 49495088981845 47247123302400 [43,53]:=G (r (G (H (by decide))) (r (G (H (by decide))) (H (by decide))))
private lemma E9:R 1138387046582435 1088652466092800 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Eb:R 26182902071396005 25040975350272000 [43,53]:=G (H (by decide))
private lemma LF:R 2151960390515 1968630137600 [23,43,53]:=G (r E7 (r E9 (r Eb (H (by decide)))))
private lemma Ed:R 940406690655055 897701868591360 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ef:R 21629353885066265 20684547222125920 [43,53]:=G (H (by decide))
private lemma LH:R 40887247419785 37404244524640 [23,43,53]:=G (r Ed (r Ef (H (by decide))))
private lemma Eh:R 17867727122446045 17056342029081600 [43,53]:=G (H (by decide))
private lemma LJ:R 776857700975915 710680917878400 [23,43,53]:=G (r Eh (H (by decide)))
private lemma LL:R 14760296318542385 13502937711599840 [23,43,53]:=G (H (by decide))
private lemma QS:R 313742585 271910240 [19,23,43,53]:=G (r LB (r LD (r LF (r LH (r LJ (r LL (H (by decide))))))))
private lemma u9:R 76641979891555 74655675578880 [53]:=G (r (fun _=>U 324588732932731 (by decide)) (H (by decide)))
private lemma Ej:R 1782371625385 1696719899520 [43,53]:=G (r u9 (r (G (H (by decide))) (H (by decide))))
private lemma ub:R 1762765537505765 1720191191463360 [53]:=G (r (fun _=>U 3569345660629565 (by decide)) (H (by decide)))
private lemma El:R 40994547383855 39095254351440 [43,53]:=G (r ub (r (G (H (by decide))) (H (by decide))))
private lemma En:R 942874589828665 899261546745600 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ep:R 21686115566059295 20683086271811280 [43,53]:=G (H (by decide))
private lemma LN:R 77494418495 70696662480 [23,43,53]:=G (r Ej (r El (r En (r Ep (H (by decide))))))
private lemma uc:R 1456197617939545 1422190619777664 [53]:=G (r (fun _=>U 52807290593173753 (by decide)) (H (by decide)))
private lemma Er:R 33865060882315 32322514085856 [43,53]:=G (r uc (r (G (H (by decide))) (H (by decide))))
private lemma Et:R 778896400293245 744764595394932 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ev:R 17914617206744635 17130932465503680 [43,53]:=G (H (by decide))
private lemma LP:R 1472393951405 1346771420244 [23,43,53]:=G (r Er (r Et (r Ev (H (by decide)))))
private lemma Ex:R 643436156763985 614212603626240 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma Ez:R 14799031605571655 14152482075221280 [43,53]:=G (H (by decide))
private lemma LR:R 27975485076695 25592191817760 [23,43,53]:=G (r Ex (r Ez (H (by decide))))
private lemma EB:R 12225286978515715 11670124304893536 [43,53]:=G (H (by decide))
private lemma LT9:R 531534216457205 486255179370564 [23,43,53]:=G (r EB (H (by decide)))
private lemma LV:R 10099150112686895 9238851942873840 [23,43,53]:=G (H (by decide))
private lemma QU:R 4078653605 3534833124 [19,23,43,53]:=G (r LN (r LP (r LR (r LT9 (r LV (H (by decide)))))))
private lemma ue:R 996345738590215 970523782609920 [53]:=G (r (fun _=>U 2251848787538599 (by decide)) (H (by decide)))
private lemma ED:R 23170831130005 22057358695680 [43,53]:=G (r ue (r (G (H (by decide))) (H (by decide))))
private lemma EF:R 532929115990115 508238306612960 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma EH:R 12257369667772645 11690400108710400 [43,53]:=G (H (by decide))
private lemma LX:R 1007427440435 919056612320 [23,43,53]:=G (r ED (r EF (r EH (H (by decide)))))
private lemma EJ:R 440245791470095 420192683152704 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma EL:R 10125653203812185 9681939740976888 [43,53]:=G (H (by decide))
private lemma LZ:R 19141121368265 17508028464696 [23,43,53]:=G (r EJ (r EL (H (by decide))))
private lemma EN:R 8364670037931805 7984763847836160 [43,53]:=G (H (by decide))
private lemma M1:R 363681305997035 332698493659840 [23,43,53]:=G (r EN (H (by decide)))
private lemma M3:R 6909944813943665 6321317332367576 [23,43,53]:=G (H (by decide))
private lemma QW:R 53022496865 45952830616 [19,23,43,53]:=G (r LX (r LZ (r M1 (r M3 (H (by decide))))))
private lemma ug:R 301220804690065 286745663045760 [43,53]:=G (r (G (H (by decide))) (H (by decide)))
private lemma ui:R 6928078507871495 6607097986012720 [43,53]:=G (H (by decide))
private lemma EQ:R 13096556725655 11947735960240 [23,43,53]:=G (r ug (r ui (H (by decide))))
private lemma uk:R 5723195289111235 5462504881021728 [43,53]:=G (H (by decide))
private lemma ES:R 248834577787445 227604370042572 [23,43,53]:=G (r uk (H (by decide)))
private lemma uo:R 108740710493113465 103801930022565120 [43,53]:=G (H (by decide))
private lemma EU:R 4727856977961455 4325080417606880 [23,43,53]:=G (r uo (H (by decide)))
private lemma EW:R 89829282581267645 82177125321328732 [23,43,53]:=G (H (by decide))
private lemma M7:R 689292459245 597386798012 [19,23,43,53]:=G (r EQ (r ES (r EU (r EW (H (by decide))))))
private lemma uq:R 3915870460970845 3727693619596800 [43,53]:=G (H (by decide))
private lemma ut:R 90065020602329435 85892273818209600 [43,53]:=G (H (by decide))
private lemma EX:R 170255237433515 155320567483200 [23,43,53]:=G (r uq (r ut (H (by decide))))
private lemma uu:R 74401538758446055 71012563453319040 [43,53]:=G (H (by decide))
private lemma EZ:R 3234849511236785 2958856810554960 [23,43,53]:=G (r uu (H (by decide)))
private lemma F1:R 61462140713498915 56226045428918400 [23,43,53]:=G (H (by decide))
private lemma M9:R 8960801970185 7766028374160 [19,23,43,53]:=G (r EX (r EZ (r F1 (H (by decide)))))
private lemma uw:R 50906315992620985 48460017054760320 [43,53]:=G (H (by decide))
private lemma F3:R 2213318086635695 2019167377281680 [23,43,53]:=G (r uw (H (by decide)))
private lemma F5:R 42053043646078205 38465138537216004 [23,43,53]:=G (H (by decide))
private lemma Mb:R 116490425612405 100958368864084 [19,23,43,53]:=G (r F3 (r F5 (H (by decide))))
private lemma F7:R 28773135126264035 26249175904661920 [23,43,53]:=G (H (by decide))
private lemma Md:R 1514375532961265 1312458795233096 [19,23,43,53]:=G (r F7 (H (by decide)))
private lemma Mf:R 19686881928496445 17061964338030252 [19,23,43,53]:=G (H (by decide))
private lemma S8:R 5 4 [13,19,23,43,53]:=G (r QB (r QF (r QJ (r QM (r QO (r QQ (r QS (r QU (r QW (r M7 (r M9 (r Mb (r Md (r Mf (H (by decide))))))))))))))))
private def ax:List ℕ:=[1,3,5,13,15,19,23,39,43,53,57,65,69,95,115,129,159,195,215,247,265,285,299,345,437,559,645,689,741,795,817,897,989,1007,1219,1235,1311,1495,1677,2067,2185,2279,2451,2795,2967,3021,3445,3657,3705,4085,4485,4945,5035,5681,6095,6555,6837,8385,10335,10621,11395,12255,12857,13091,14835,15105,15847,17043,18285,18791,23161,28405,29627,31863,34185,38571,39273,43301,47541,52417,53105,56373,64285,65455,69483,79235,85215,88881,93955,115805,129903,148135,157251,159315,192855,196365,216505,237705,244283,262085,281865,301093,347415,444405,562913,649515,681421,732849,786255,903279,995923,1221415,1505465,1688739,2044263,2814565,2987769,3407105,3664245,4516395,4979615,8443695,10221315,12946999,14938845,38840997,64734995]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma Qp:ae 194204985 39 31 188996295 0 0 ax:=by decide
set_option maxHeartbeats 1300000 in
private lemma QZ (p q:ℕ) (P:p.Prime) (Q:q.Prime)
  (hp:55≤p) (hq:p+2≤q)
  (d e f g h a b:ℕ) (hd:0<d) (he:0<e) (hf:0<f) (hg:0<g) (hh:0<h)
  (ha:0<a) (hb:0<b):
  let n:=15*13^d*19^e*23^f*43^g*53^h*p^a*q^b
  n<10^21->n.Weird->(∀z∈n.properDivisors,z.Deficient)->False:=by
 intro n top hw a1
 let N:=5*13^d*19^e*23^f*43^g*53^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 53 h
 let m:=p^a*q^b
 have em:n=3*N*m:=by unfold n N m;ring
 rw [em] at top hw a1
 have vl:194204985≤3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
   (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 53))
 have pm:p≤q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:55^2≤ m:=by rw [sq];exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a≤6:=by
  by_contra! high
  have low:55^8≤ m:=by
   rw [show 55^8=55^7*55 by decide]
   exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
  exact (by decide:(10:ℕ)^21≤194204985*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have aa {x:ℕ} (X:x.Prime) (lo:55≤x):(3*N).Coprime x:=by
  have sm {i:ℕ} (l:0< i) (u:i<55):i.Coprime x:=
   (X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd l h;omega)).symm
  exact (sm (i:=3) (by decide) (by decide)).mul_left
   ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N)=6*D:=by
  have base:sig 15=24:=by decide
  rw [show 3*N=15*13^d*19^e*23^f*43^g*53^h by unfold N;ring]
  unfold D
  rw [a7 (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (53^h) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right;exact (by decide)),base,
   a8 (by norm_num:Nat.Prime 13),
   a8 (by norm_num:Nat.Prime 19),
   a8 (by norm_num:Nat.Prime 23),
   a8 (by norm_num:Nat.Prime 43),
   a8 (by norm_num:Nat.Prime 53)]
  ring
 have sys:sig (3*N*m)=6*D*(geomSum p a*geomSum q b):=by
  have cm:(3*N).Coprime m:=((aa P hp).pow_right _).mul_right ((aa Q (by omega)).pow_right _)
  rw [a7 cm,sv]
  unfold m
  rw [a7 ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),a8 P,a8 Q]
 have dt:D<N:=by
  have lo:1<p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
  have s:=ag hw.1.pos lo (show 3*N*p^a∣3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) a1
  rw [sv] at s
  clear* -s;omega
 have df:D*geomSum p a<N*p^a:=by
  have lo:1<q^b:=by omega
  have ss:=ag hw.1.pos lo (show 3*N*p^a*q^b∣3*N*m by rw [mul_assoc]) a1
  rw [a7 ((aa P hp).pow_right _),sv,a8 P] at ss
  nlinarith only [ss]
 have cert:R N D []:=S8 d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*55^2<10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨bz,da⟩:=cert lim dt
 have ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b):=by
  have a2:2*(3*N*m)<sig (3*N*m):=by
   have up:3*N*m<wt (3*N*m).properDivisors:=hw.1
   unfold sig;rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
   unfold wt at up;clear* -up;omega
  rw [sys] at a2
  unfold m at a2
  nlinarith only [a2]
 have le:=M5 bz hp (by omega:p<q) ha hb dt df top ab 194204985 vl (by decide)
 have mult:12∣sig (3*N*m):=by
  rw [sys]
  have x:2∣D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m)≠2*(3*N*m)+30:=by
  intro eq
  rw [sys] at eq
  unfold m at eq top
  refine da a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (au hb Q.one_lt)
  ·intro u lu
   have t:=Nat.mul_le_mul (af lu a) (af (show u+1≤q by omega) b)
   convert t using 1<;>ring
  ·convert top using 1<;>ring
  ·nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*53^(h-1)*m
 have en:3*N*m=194204985*M:=by
  unfold N M
  conv_lhs=>rw [<-Nat.sub_add_cancel hd,<-Nat.sub_add_cancel he,<-Nat.sub_add_cancel hf,<-Nat.sub_add_cancel hg,<-Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
  ring
 rw [en] at hw a1 top mult ne
 have small:M<3000000*3000000:=by clear* -top;omega
 have dm:m≤M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p≤3000000:=by
  have lc:p*p≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
  by_contra! high
  exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=ac
  (ac (ac (ac (ac (a9 (by norm_num:Nat.Prime 13) (by omega) _)
   (a9 (by norm_num:Nat.Prime 19) (by omega) _)) (a9 (by norm_num:Nat.Prime 23) (by omega) _))
   (a9 (by norm_num:Nat.Prime 43) (by omega) _)) (a9 (by norm_num:Nat.Prime 53) (by omega) _))
  (ac (a9 P (by omega) _) (a9 Q le _))
 have dp:p∣M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5<x):x.Coprime 5:=
  X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd (by decide:0<5) h;omega)
 have co:(38840997*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
  (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
   (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:194204985*M=38840997*M*5:=by ring
 rw [rel] at ne mult
 refine ar rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
  ax Qp start (by decide) initial (by decide) (by decide) ?_ hw a1
 intro E pos h6 lo hE
 have d3:Odd (38840997*M):=(show Odd 38840997 by decide).mul
  (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
   (show Odd 43 by decide).pow).mul (show Odd 53 by decide).pow).mul
   ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have bb:E<50:=by omega
 rcases aw pos h6 bb hE d3 mult ne with rfl|rfl|rfl
 ·exact ⟨{1,5},by decide,by decide⟩
 ·exact ⟨{5,13},by decide,by decide⟩
 ·exact ⟨{3,39},by decide,by decide⟩
private lemma Qn:
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(53,1,false)] 55 2 (10^21):=by
 intro a1 xs ys h _
 rcases h with ⟨df,ht,cp⟩
 obtain ⟨⟨p0,e0⟩, _,⟨_,rfl,h6,g0⟩,dm,rfl⟩:=List.forall₂_cons_left_iff.mp df
 obtain ⟨⟨p1,e1⟩, _,⟨_,rfl,hh,g1⟩,dn,rfl⟩:=List.forall₂_cons_left_iff.mp dm
 obtain ⟨⟨p2,e2⟩, _,⟨_,rfl,ab,g2⟩,ds,rfl⟩:=List.forall₂_cons_left_iff.mp dn
 obtain ⟨⟨p3,e3⟩, _,⟨_,rfl,ah,g3⟩,dt,rfl⟩:=List.forall₂_cons_left_iff.mp ds
 obtain ⟨⟨p4,e4⟩, _,⟨_,rfl,bb,g4⟩,dx,rfl⟩:=List.forall₂_cons_left_iff.mp dt
 obtain ⟨⟨p5,e5⟩, _,⟨_,rfl,bz,g5⟩,dy,rfl⟩:=List.forall₂_cons_left_iff.mp dx
 obtain ⟨⟨p6,e6⟩, _,⟨_,rfl,cm,g6⟩,dz,rfl⟩:=List.forall₂_cons_left_iff.mp dy
 obtain rfl:=List.forall₂_nil_left_iff.mp dz
 obtain ⟨⟨p,a⟩, _,rfl,d3⟩:=List.length_eq_succ_iff.mp cp
 obtain ⟨⟨q,b⟩, _,rfl,da⟩:=List.length_eq_succ_iff.mp d3
 obtain rfl:=List.length_eq_zero_iff.mp da
 simp only [List.foldr_cons,List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eu:1=e0:=g0 rfl
 have h3:1=e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n=15*13^e2*19^e3*23^e4*43^e5*53^e6*p^a*q^b:=by simp [n];ring
 rw [en] at top hw hd
 exact QZ p q P Q hp hq e2 e3 e4 e5 e6 a b ab ah bb bz cm ha hb top hw hd
theorem Sg:OMA.aj.H2:=Qn
end
section
open Finset
private def aC (N D:ℕ):=max 61 (D/(N-D)+1)
private def al (N D:ℕ):Prop:=10^21≤3*N*61*(3000000*61)\/N≤D\/
 let u:=aC N D
 D*(u+1)*(3000000*61+1)≤N*u*(3000000*61)/\(N*u^2≤D*(1+u+u^2)\/D*(1+u+u^2)*(3000000*61+1)≤N*u^2*(3000000*61))
private instance (N D:ℕ):Decidable (al N D):=by unfold al;infer_instance
set_option maxRecDepth 4500 in
private lemma M6 {N D p q a b:ℕ} (ok:al N D) (lo:61≤p) (pl:p<q)
  (aa:0<a) (bb:0<b) (dt:D<N) (a1:D*geomSum p a<N*p^a)
  (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
  (B:ℕ) (low:B≤3*N) (sz:10^21≤B*61^3*(3000000*61)):
  q≤3000000*p:=by
 by_contra! h
 have tq:3000000*61≤q:=by omega
 have pp:61≤p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*61≤q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|bz|a2
 ·rw [mul_assoc] at size
  exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 ·exact dt.not_ge bz
 have sm:a+b≤3:=by
  by_contra! bad
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
  have le:61^3≤p^a*q^k:=by
   refine (Nat.pow_le_pow_right (by decide:0<61) (show 3≤a+k by omega)).trans ?_
   rw [pow_add]
   exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ,<-mul_assoc (p^a)]
   at top
  rw [<-mul_assoc] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
  by_contra! hb
  have le:61^3≤p^a*q^(b-1):=by
   have l:61^2≤q^(b-1):=
    le_trans (by rw [sq];omega) (Nat.le_self_pow (by omega) q)
   rw [show 61^3=61*61^2 by decide];exact Nat.mul_le_mul pp l
  conv_rhs at sz=>rw [mul_assoc]
  have eq:q^b=q^(b-1)*q:=by rw [<-pow_succ,Nat.sub_add_cancel bb]
  rw [eq,<-mul_assoc (p^a)] at top
  exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=aC N D
 have ul:61≤u:=le_max_left _ _
 have pu:u≤p:=by
  apply max_le lo
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
  have e:=Nat.sub_add_cancel dt.le
  rcases show a=1\/a=2 by omega with rfl|rfl
  ·norm_num [geomSum] at a1
   nlinarith only [a1,congrArg (fun x=>p*x) e]
  ·norm_num [geomSum] at a1
   by_contra! nh
   nlinarith only [a1,Nat.mul_le_mul_left p nh,congrArg (fun x=>p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*61+1)≤N*p^a*(3000000*61):=by
  have t:D*(u+1)*(3000000*61+1)≤N*u*(3000000*61):=a2.1
  rcases pu.eq_or_lt with eu|lu
  ·rw [<-eu] at a1⊢
   rcases show a=1\/a=2 by omega with rfl|rfl
   ·simpa [geomSum,add_comm] using t
   ·norm_num [geomSum] at a1⊢
    exact a2.2.resolve_left a1.not_ge
  have ah:=af lu a
  have z:=Nat.mul_le_mul_left (D*(3000000*61+1)) ah
  have w:=Nat.mul_le_mul_right (p^a) t
  apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
  nlinarith only [z,w]
 have z:=Nat.mul_le_mul a1.le (show q-3000000*61≤q-3000000*61 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x=>D*geomSum p a*x) e,congrArg (fun x=>N*p^a*x) e]
private def a0 (N D a:ℕ):= ∀p m v:ℕ,61≤p->p.Prime->p≤ m->D*geomSum p a<N*p^a->(∀u:ℕ,u+1≤p->u^2*(geomSum p a*v)≤(u+1)^2*(p^a*m))->3*(N*p^a)*m<10^21->N*p^a*m+5=D*geomSum p a*v->m<v/\v-m∣m-1->False
private lemma a3 {N D a n:ℕ} (s:safe N D a 61 n)
  (a2:10^21≤3*(N*(61+2*n)^a)*(61+2*n)\/D*(61+2*n)^2≤N*(60+2*n)^2):a0 N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p<61+2*n:=by
  by_contra! h
  rcases a2 with size|ratio
  ·exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
    (Nat.pow_le_pow_left h _))) (h.trans pm)))
  ·have b:=rt (60+2*n) (by omega)
   rw [show 60+2*n+1=61+2*n by omega] at b
   have z:=Nat.mul_le_mul_left D b
   have w:=Nat.mul_le_mul_right (p^a*m) ratio
   have e:=congrArg (fun x=>(60+2*n)^2*x) eq
   have pos:0<(60+2*n)^2:=by positivity
   nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have a1:=s (k-30) (by omega)
 rw [show 61+2*(k-30)=p by omega] at a1
 exact a1 ⟨P,df,m,v,top,eq,ad⟩
private def aA (N D:ℕ):=D<N->al N D/\ ∀a:ℕ,0<a->a≤6->a0 N D a
private lemma V {N D:ℕ} (x:ℕ) (h:al N D/\(N≤D\/D*61^2≤N*60^2\/(¬x∣5/\x∣N/\x∣D)\/(0<x/\x<period D/\N*x%D=5/\10^21≤3*N*(period D-x)))):aA N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with a2|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,a1⟩
 ·exact False.elim (dt.not_ge a2)
 ·exact a3 (n:=0) (by intro i hi;omega) (Or.inr low)
 ·intro p m v _ _ _ _ _ _ eq _
  have dn:x∣N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz:x∣N*p^a*m+5:=eq▸dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)
 ·intro p m v _ _ _ _ _ top eq _
  rw [mul_assoc N,mul_assoc D] at eq
  obtain ⟨k,hk⟩:=ao eq inv
  have le:1≤k:=by
   by_contra! h
   rw [show k=0 by omega,mul_zero] at hk
   omega
  have l:=Nat.mul_le_mul_left (period D) le
  rw [mul_one,<-hk] at l
  rw [mul_assoc 3,mul_assoc N,<-mul_assoc 3] at top
  exact top.not_ge (a1.trans (Nat.mul_le_mul_left _ (by omega)))
private def T (N D:ℕ):List ℕ->Prop
 | []=>3*N*61^2<10^21->aA N D
 | x::xs=> ∀e:ℕ,1≤e->0<x->T (N*x^e) (D*geomSum x e) xs
private def aq (N D x k:ℕ) (xs:List ℕ):= ∀e:ℕ,k≤e->0<x->T (N*x^e) (D*geomSum x e) xs
private lemma Ql {N D:ℕ} (xs:List ℕ) (size:10^21≤3*N*61^2):T N D xs:=by
 induction xs generalizing N D with
 | nil=>exact fun h=>False.elim (size.not_gt h)
 | cons x xs ih=>
  intro e h hx
  apply ih
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma J {N D x k:ℕ} {xs:List ℕ} (size:10^21≤3*(N*x^k)*61^2):aq N D x k xs:=by
 intro e h hx
 apply Ql
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
  (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma C {N D x k:ℕ} {xs:List ℕ}
  (a1:T (N*x^k) (D*geomSum x k) xs) (a2:aq N D x (k+1) xs):
  aq N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 ·exact a1
 ·exact a2 _ lt hx
private lemma I {N D x:ℕ} {xs:List ℕ}
  (h:aq N D x 1 xs):T N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i2:safe 72063485 70963200 1 61 35:=Z 72063485 70963200 1 61 [(0,0),(3,0),(5,0),(542071459,72),(3,0),(445966223,64),(610669921,60),(3,0),(7,0),(990069127,52),(3,0),(1050424211,47),(5,0),(3,0),(154841297,40),(7,0),(3,0),(5,0),(425631049,34),(3,0),(541145333,32),(65,0),(3,0),(166993979,28),(1001425837,27),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(456733399,20),(3,0)] (by decide)
private lemma eQ:a0 72063485 70963200 1:=a3 (n:=35) i2 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i5:safe 72063485 70963200 2 61 35:=Z 72063485 70963200 2 61 [(0,0),(3,0),(5,0),(61915538977,0),(3,0),(68667075193,0),(48607075417,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(41506759993,0),(7,0),(3,0),(5,0),(99314972137,0),(3,0),(60886865233,0),(17478682297,0),(3,0),(65,0),(102579396673,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(124681245097,0),(3,0)] (by decide)
private lemma eS:a0 72063485 70963200 2:=a3 (n:=35) i5 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma i8:safe 72063485 70963200 3 61 35:=Z 72063485 70963200 3 61 [(0,0),(3,0),(5,0),(1883354962891,0),(3,0),(4127315705663,0),(65,0),(3,0),(7,0),(5286851478247,0),(3,0),(65,0),(5,0),(3,0),(8783639359457,0),(7,0),(3,0),(5,0),(1909308445321,0),(3,0),(3974537684093,0),(65,0),(3,0),(6955207606931,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18742083144151,0),(3,0)] (by decide)
private lemma eU:a0 72063485 70963200 3:=a3 (n:=35) i8 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ib:safe 72063485 70963200 4 61 35:=Z 72063485 70963200 4 61 [(0,0),(3,0),(5,0),(133148765512153,0),(3,0),(300086268222793,0),(198298123849993,0),(3,0),(7,0),(85442490287593,0),(3,0),(630718141517593,0),(5,0),(3,0),(352343463496393,0),(7,0),(3,0),(5,0),(1008609917088553,0),(3,0),(284512589579833,0),(383097873018313,0),(3,0),(1162400795062393,0),(1675597367113753,0),(3,0),(1178149948889833,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1952367269190313,0),(3,0)] (by decide)
private lemma eW:a0 72063485 70963200 4:=a3 (n:=35) ib (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ie:safe 72063485 70963200 5 61 35:=Z 72063485 70963200 5 61 [(0,0),(3,0),(5,0),(5094962442195379,0),(3,0),(9500360428940783,0),(18358640189434561,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(59293600690552817,0),(7,0),(3,0),(5,0),(95323410811910089,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(144364670916932317,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma eY:a0 72063485 70963200 5:=a3 (n:=35) ie (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ij:safe 72063485 70963200 6 61 2:=Z 72063485 70963200 6 61 [(0,0),(3,0)] (by decide)
private lemma f0:a0 72063485 70963200 6:=a3 (n:=2) ij (by decide)
private lemma aK:T 72063485 70963200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact eQ
 ·exact eS
 ·exact eU
 ·exact eW
 ·exact eY
 ·exact f0
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma im:safe 4251745615 4188011520 1 61 36:=Z 4251745615 4188011520 1 61 [(0,0),(3,0),(5,0),(14241951929,0),(3,0),(4096193725,0),(39415694099,0),(3,0),(7,0),(17761590053,0),(3,0),(26755005577,0),(5,0),(3,0),(38164708963,0),(7,0),(3,0),(5,0),(74151265355,0),(3,0),(47512924303,0),(65,0),(3,0),(28362756097,0),(39845410103,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28249074197,0),(3,0),(78026279929,0)] (by decide)
private lemma f2:a0 4251745615 4188011520 1:=a3 (n:=36) im (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iq:safe 4251745615 4188011520 2 61 36:=Z 4251745615 4188011520 2 61 [(0,0),(3,0),(5,0),(757355043155,0),(3,0),(3540873967835,0),(1600635717755,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(964367899931,0),(7,0),(3,0),(5,0),(5733210993707,0),(3,0),(2624811132899,0),(7663359215003,0),(3,0),(65,0),(1445513852339,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2553827832683,0),(3,0),(13663756220627,0)] (by decide)
private lemma f4:a0 4251745615 4188011520 2:=a3 (n:=36) iq (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma it:safe 4251745615 4188011520 3 61 36:=Z 4251745615 4188011520 3 61 [(0,0),(3,0),(5,0),(1674656967089,0),(3,0),(145841324077261,0),(65,0),(3,0),(7,0),(304264197450053,0),(3,0),(65,0),(5,0),(3,0),(98406745156243,0),(7,0),(3,0),(5,0),(416687188758539,0),(3,0),(112110884985511,0),(65,0),(3,0),(182039466736009,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(179271025065749,0),(3,0),(248194164690289,0)] (by decide)
private lemma f6:a0 4251745615 4188011520 3:=a3 (n:=36) it (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iw:safe 4251745615 4188011520 4 61 36:=Z 4251745615 4188011520 4 61 [(0,0),(3,0),(5,0),(4145295144487163,0),(3,0),(10822141373422667,0),(9828937389479819,0),(3,0),(7,0),(8702070521344043,0),(3,0),(27280069299408059,0),(5,0),(3,0),(16324333585232075,0),(7,0),(3,0),(5,0),(9094035994370027,0),(3,0),(87887657369062427,0),(3233514239514059,0),(3,0),(18701785058823899,0),(26895867912442811,0),(3,0),(20836693161340715,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(96132495654035051,0),(3,0),(142327793022042107,0)] (by decide)
private lemma f8:a0 4251745615 4188011520 4:=a3 (n:=36) iw (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iz:safe 4251745615 4188011520 5 61 3:=Z 4251745615 4188011520 5 61 [(0,0),(3,0),(5,0)] (by decide)
private lemma fa:a0 4251745615 4188011520 5:=a3 (n:=3) iz (by decide)
private lemma fc:a0 4251745615 4188011520 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aM:T 4251745615 4188011520 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact f2
 ·exact f4
 ·exact f6
 ·exact f8
 ·exact fa
 ·exact fc
private lemma lz:T 1221415 1182720 [59]:=I (C aK (C aM (C (fun _=>V 13931974033 (by decide)) (C (fun _=>V 500172332195 (by decide)) (C (fun _=>V 25735869782713 (by decide)) (C (fun _=>V 215 (by decide)) (J (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iC:safe 3098729855 3053030400 1 61 38:=Z 3098729855 3053030400 1 61 [(0,0),(3,0),(5,0),(34734254953,0),(3,0),(17606844461,0),(36647130787,0),(3,0),(7,0),(43030624789,0),(3,0),(33688440377,0),(5,0),(3,0),(7253774579,0),(7,0),(3,0),(5,0),(20365834843,0),(3,0),(55107423071,0),(65,0),(3,0),(62015248433,0),(25921556359,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10920171013,0),(3,0),(72635495081,0),(7,0),(3,0)] (by decide)
private lemma fe:a0 3098729855 3053030400 1:=a3 (n:=38) iC (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iF:safe 3098729855 3053030400 2 61 38:=Z 3098729855 3053030400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(2744260106731,0),(2662535412619,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3358819726891,0),(7,0),(3,0),(5,0),(197857479739,0),(3,0),(5617003117171,0),(529834290859,0),(3,0),(65,0),(6620580182851,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1725202015099,0),(3,0),(2868892844131,0),(7,0),(3,0)] (by decide)
private lemma fg:a0 3098729855 3053030400 2:=a3 (n:=38) iF (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iI:safe 3098729855 3053030400 3 61 38:=Z 3098729855 3053030400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(91379920265021,0),(65,0),(3,0),(7,0),(6595859672629,0),(3,0),(65,0),(5,0),(3,0),(43183569944099,0),(7,0),(3,0),(5,0),(128553340664347,0),(3,0),(367215570813431,0),(65,0),(3,0),(270359645039417,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1027238130244357,0),(3,0),(596498797632161,0),(7,0),(3,0)] (by decide)
private lemma fi:a0 3098729855 3053030400 3:=a3 (n:=38) iI (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iL:safe 3098729855 3053030400 4 61 38:=Z 3098729855 3053030400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(13120688306204251,0),(16516459040389531,0),(3,0),(7,0),(20183538373348411,0),(3,0),(2580325231970251,0),(5,0),(3,0),(21560644269640411,0),(7,0),(3,0),(5,0),(42584327385639931,0),(3,0),(25210321719852331,0),(46457557222350811,0),(3,0),(2270209441180651,0),(77475005531176651,0),(3,0),(65687469611870011,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(35601696578487931,0),(3,0),(117251818990457611,0),(7,0),(3,0)] (by decide)
private lemma fk:a0 3098729855 3053030400 4:=a3 (n:=38) iL (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iO:safe 3098729855 3053030400 5 61 4:=Z 3098729855 3053030400 5 61 [(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma fm:a0 3098729855 3053030400 5:=a3 (n:=4) iO (by decide)
private lemma fo:a0 3098729855 3053030400 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aO:T 3098729855 3053030400 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fe
 ·exact fg
 ·exact fi
 ·exact fk
 ·exact fm
 ·exact fo
private lemma lB:T 52520845 50883840 [59]:=I (C aO (C (fun _=>V 32827877825 (by decide)) (C (fun _=>V 1444046944051 (by decide)) (C (fun _=>V 98025338366057 (by decide)) (C (fun _=>V 4037862925811371 (by decide)) (J (by decide)))))))
private lemma lD:T 2258396335 2188032000 [59]:=I (C (fun _=>V 22534450417 (by decide)) (C (fun _=>V 476230688963 (by decide)) (C (fun _=>V 70506136396057 (by decide)) (C (fun _=>V 1889317433729723 (by decide)) (J (by decide))))))
private lemma lF:T 97111042405 94085402880 [59]:=I (C (fun _=>V 212812472659 (by decide)) (C (fun _=>V 60477876759497 (by decide)) (C (fun _=>V 2062915901947339 (by decide)) (J (by decide)))))
private lemma lH:T 4175774823415 4045672350720 [59]:=I (C (fun _=>V 65 (by decide)) (C (fun _=>V 65 (by decide)) (J (by decide))))
private lemma lJ:T 179558317406845 173963911107840 [59]:=I (C (fun _=>V 1401404914584811 (by decide)) (J (by decide)))
private lemma wT:T 28405 26880 [43,59]:=I (C lz (C lB (C lD (C lF (C lH (C lJ (C (I (J (by decide))) (J (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iV:safe 1657460155 1635110400 1 61 44:=Z 1657460155 1635110400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(4520671717,0),(5,0),(3,0),(19141342039,0),(7,0),(3,0),(5,0),(25674170783,0),(3,0),(26988618451,0),(65,0),(3,0),(28189215613,0),(25709849819,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5838428993,0),(3,0),(10023779221,0),(7,0),(3,0),(115,0),(23713503389,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fq:a0 1657460155 1635110400 1:=a3 (n:=44) iV (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma iY:safe 1657460155 1635110400 2 61 44:=Z 1657460155 1635110400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(2362876111151,0),(7,0),(3,0),(5,0),(1978883120639,0),(3,0),(376161286871,0),(799826477999,0),(3,0),(65,0),(559407624551,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3477652845119,0),(3,0),(4635447245831,0),(7,0),(3,0),(4825199959439,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fs:a0 1657460155 1635110400 2:=a3 (n:=44) iY (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j1:safe 1657460155 1635110400 3 61 44:=Z 1657460155 1635110400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(182873431042759,0),(7,0),(3,0),(5,0),(770616479327,0),(3,0),(36105155285131,0),(65,0),(3,0),(366480796512997,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(369274994383937,0),(3,0),(667297722647341,0),(7,0),(3,0),(115,0),(14140114039109,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fu:a0 1657460155 1635110400 3:=a3 (n:=44) j1 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j4:safe 1657460155 1635110400 4 61 44:=Z 1657460155 1635110400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(9470966617080911,0),(5,0),(3,0),(7224990692707871,0),(7,0),(3,0),(5,0),(21600944072571071,0),(3,0),(12045640438708271,0),(26526862428663071,0),(3,0),(24704993425589231,0),(44966158792030031,0),(3,0),(53141041662995711,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(78120556436519231,0),(3,0),(31685398186833551,0),(7,0),(3,0),(55045042702847711,0),(31486813561621871,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fw:a0 1657460155 1635110400 4:=a3 (n:=44) j4 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j7:safe 1657460155 1635110400 5 61 8:=Z 1657460155 1635110400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma fy:a0 1657460155 1635110400 5:=a3 (n:=8) j7 (by decide)
private lemma fA:a0 1657460155 1635110400 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aQ:T 1657460155 1635110400 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fq
 ·exact fs
 ·exact fu
 ·exact fw
 ·exact fy
 ·exact fA
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma j9:safe 97790149145 96498765440 1 61 45:=Z 97790149145 96498765440 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(1134930814559,0),(5,0),(3,0),(387047438741,0),(7,0),(3,0),(5,0),(876418300397,0),(3,0),(1555226269001,0),(65,0),(3,0),(1010234390951,0),(1865321665761,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2084502959795,0),(3,0),(1963691386991,0),(7,0),(3,0),(115,0),(2477706882311,0),(3,0),(11,0),(5,0),(3,0),(1680613819481,0)] (by decide)
private lemma fB:a0 97790149145 96498765440 1:=a3 (n:=45) j9 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jb:safe 97790149145 96498765440 2 61 45:=Z 97790149145 96498765440 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(47765816461469,0),(7,0),(3,0),(5,0),(116348742720781,0),(3,0),(170896940814357,0),(33820256513821,0),(3,0),(65,0),(221606254281925,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(212776435551565,0),(3,0),(36175950284965,0),(7,0),(3,0),(270700099129917,0),(65,0),(3,0),(11,0),(5,0),(3,0),(131906957647669,0)] (by decide)
private lemma fC:a0 97790149145 96498765440 2:=a3 (n:=45) jb (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jd:safe 97790149145 96498765440 3 61 45:=Z 97790149145 96498765440 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(13398943562524901,0),(7,0),(3,0),(5,0),(13548062262450733,0),(3,0),(3701331656076785,0),(65,0),(3,0),(22393500953042783,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22201083727669683,0),(3,0),(32391885037771703,0),(7,0),(3,0),(115,0),(45489744747203711,0),(3,0),(11,0),(5,0),(3,0),(53515198547224481,0)] (by decide)
private lemma fD:a0 97790149145 96498765440 3:=a3 (n:=45) jd (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jf:safe 97790149145 96498765440 4 61 10:=Z 97790149145 96498765440 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0)] (by decide)
private lemma fE:a0 97790149145 96498765440 4:=a3 (n:=10) jf (by decide)
private lemma fF:a0 97790149145 96498765440 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma fG:a0 97790149145 96498765440 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aR:T 97790149145 96498765440 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fB
 ·exact fC
 ·exact fD
 ·exact fE
 ·exact fF
 ·exact fG
private lemma lL:T 28092545 27251840 [59]:=I (C aQ (C aR (C (fun _=>V 226571284631 (by decide)) (C (fun _=>V 3264943357013 (by decide)) (C (fun _=>V 3008782487631791 (by decide)) (J (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jg:safe 71270786665 70346908800 1 61 47:=Z 71270786665 70346908800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(202354115119,0),(5,0),(3,0),(418248695173,0),(7,0),(3,0),(5,0),(969156274781,0),(3,0),(58472178937,0),(65,0),(3,0),(541967676151,0),(1090151817233,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1609643044931,0),(3,0),(146252272447,0),(7,0),(3,0),(115,0),(670649448023,0),(3,0),(11,0),(5,0),(3,0),(283819538953,0),(95,0),(3,0)] (by decide)
private lemma vy:a0 71270786665 70346908800 1:=a3 (n:=47) jg (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jh:safe 71270786665 70346908800 2 61 47:=Z 71270786665 70346908800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(68707703718797,0),(7,0),(3,0),(5,0),(1501925949053,0),(3,0),(68568477094277,0),(34543262740493,0),(3,0),(65,0),(143593076252597,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(221068252569533,0),(3,0),(99805981239317,0),(7,0),(3,0),(212667767122733,0),(65,0),(3,0),(11,0),(5,0),(3,0),(309793261168037,0),(113738082160877,0),(3,0)] (by decide)
private lemma vz:a0 71270786665 70346908800 2:=a3 (n:=47) jh (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ji:safe 71270786665 70346908800 3 61 47:=Z 71270786665 70346908800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(7429641267616213,0),(7,0),(3,0),(5,0),(7757239899192989,0),(3,0),(6203049807134497,0),(65,0),(3,0),(11528023705087279,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5505332877390659,0),(3,0),(14758125558397447,0),(7,0),(3,0),(115,0),(20420015969296463,0),(3,0),(11,0),(5,0),(3,0),(12284876613350353,0),(1235,0),(3,0)] (by decide)
private lemma vA:a0 71270786665 70346908800 3:=a3 (n:=47) ji (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jj:safe 71270786665 70346908800 4 61 13:=Z 71270786665 70346908800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(100063258950199277,0),(5,0)] (by decide)
private lemma vB:a0 71270786665 70346908800 4:=a3 (n:=13) jj (by decide)
private lemma vC:a0 71270786665 70346908800 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma vD:a0 71270786665 70346908800 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma uJ:T 71270786665 70346908800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vy
 ·exact vz
 ·exact vA
 ·exact vB
 ·exact vC
 ·exact vD
private lemma lN:T 1207979435 1172448480 [59]:=I (C uJ (C (fun _=>V 636887074471 (by decide)) (C (fun _=>V 3178798181957 (by decide)) (C (fun _=>V 768274656483007 (by decide)) (J (by decide))))))
private lemma lP:T 51943115705 50415904000 [59]:=I (C (fun _=>V 544943540279 (by decide)) (C (fun _=>V 3672848988981 (by decide)) (C (fun _=>V 812803709754959 (by decide)) (J (by decide)))))
private lemma lR:T 2233553975315 2167884491360 [59]:=I (C (fun _=>V 1800966040613 (by decide)) (C (fun _=>V 1121238337496575 (by decide)) (J (by decide))))
private lemma lT:T 96042820938545 93219033747840 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma wV:T 653315 619360 [43,59]:=I (C lL (C lN (C lP (C lR (C lT (C (I (J (by decide))) (J (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jl:safe 38121583565 37610496000 1 61 44:=Z 38121583565 37610496000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(166396490263,0),(3,0),(408147326819,0),(5,0),(3,0),(321807270593,0),(7,0),(3,0),(5,0),(151648653241,0),(3,0),(277763597477,0),(65,0),(3,0),(591613833611,0),(364204889053,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(380224962151,0),(3,0),(890453494067,0),(7,0),(3,0),(115,0),(536155771243,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fH:a0 38121583565 37610496000 1:=a3 (n:=44) jl (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jn:safe 38121583565 37610496000 2 61 44:=Z 38121583565 37610496000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(32583686842537,0),(7,0),(3,0),(5,0),(42826890366553,0),(3,0),(73471465402177,0),(64012157030953,0),(3,0),(65,0),(15755238144817,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18851597618713,0),(3,0),(99907050362257,0),(7,0),(3,0),(13503328124233,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fI:a0 38121583565 37610496000 2:=a3 (n:=44) jn (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jp:safe 38121583565 37610496000 3 61 44:=Z 38121583565 37610496000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(1542575868525943,0),(3,0),(65,0),(5,0),(3,0),(4859732710785233,0),(7,0),(3,0),(5,0),(1765916737638649,0),(3,0),(6598112344821677,0),(65,0),(3,0),(6208917727024739,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10571660217820519,0),(3,0),(76832891981147,0),(7,0),(3,0),(115,0),(19880452007683,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma fJ:a0 38121583565 37610496000 3:=a3 (n:=44) jp (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jr:safe 38121583565 37610496000 4 61 19:=Z 38121583565 37610496000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(180472629695241817,0),(3,0),(266172329920947337,0),(5,0),(3,0),(216932207197123897,0),(7,0),(3,0),(5,0),(658155621547857817,0)] (by decide)
private lemma fK:a0 38121583565 37610496000 4:=a3 (n:=19) jr (by decide)
private lemma fL:a0 38121583565 37610496000 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma fM:a0 38121583565 37610496000 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aS:T 38121583565 37610496000 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fH
 ·exact fI
 ·exact fJ
 ·exact fK
 ·exact fL
 ·exact fM
private lemma lV:T 646128535 626841600 [59]:=I (C aS (C (fun _=>V 238479494843 (by decide)) (C (fun _=>V 25301877330817 (by decide)) (C (fun _=>V 1507256532706163 (by decide)) (J (by decide))))))
private lemma lX:T 27783527005 26968435200 [59]:=I (C (fun _=>V 272253307339 (by decide)) (C (fun _=>V 9081458403761 (by decide)) (C (fun _=>V 15456361666819 (by decide)) (J (by decide)))))
private lemma lZ:T 1194691661215 1159656960000 [59]:=I (C (fun _=>V 7744782466273 (by decide)) (C (fun _=>V 21665507590547 (by decide)) (J (by decide))))
private lemma m1:T 51371741432245 49865263526400 [59]:=I (C (fun _=>V 474833245803811 (by decide)) (J (by decide)))
private lemma wX:T 15026245 14246400 [43,59]:=I (C lV (C lX (C lZ (C m1 (C (I (J (by decide))) (J (by decide)))))))
private lemma m3:T 14860956305 14417406080 [59]:=I (C (fun _=>V 122071137359 (by decide)) (C (fun _=>V 8107876808445 (by decide)) (C (fun _=>V 407544775884839 (by decide)) (J (by decide)))))
private lemma m5:T 639021121115 620276129760 [59]:=I (C (fun _=>V 959965646573 (by decide)) (C (fun _=>V 419743460511607 (by decide)) (J (by decide))))
private lemma m7:T 27477908207945 26672201248000 [59]:=I (C (fun _=>V 79090945975751 (by decide)) (J (by decide)))
private lemma m9:T 1181550052941635 1146904981332320 [59]:=I (C (fun _=>V 2658719852426837 (by decide)) (J (by decide)))
private lemma wZ:T 345603635 327668320 [43,59]:=I (C m3 (C m5 (C m7 (C m9 (C (I (J (by decide))) (J (by decide)))))))
private lemma mb:T 341801995015 331600389120 [59]:=I (C (fun _=>V 65 (by decide)) (C (fun _=>V 65 (by decide)) (C (fun _=>V 65 (by decide)) (J (by decide)))))
private lemma md:T 14697485785645 14266353104640 [59]:=I (C (fun _=>V 65 (by decide)) (C (fun _=>V 65 (by decide)) (J (by decide))))
private lemma mf:T 631991888782735 613460719872000 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma x1:T 7948883605 7536372480 [43,59]:=I (C mb (C md (C mf (C (I (J (by decide))) (J (by decide))))))
private lemma mh:T 7861445885345 7626808999040 [59]:=I (C (fun _=>V 17816278711391 (by decide)) (C (fun _=>V 4937613727316013 (by decide)) (J (by decide))))
private lemma mj:T 338042173069835 328126123526880 [59]:=I (C (fun _=>V 360793150516637 (by decide)) (J (by decide)))
private lemma x3:T 182824322915 173336568160 [43,59]:=I (C mh (C mj (C (I (J (by decide))) (J (by decide)))))
private lemma mm:T 180813255362935 175416607027200 [59]:=I (C (fun _=>V 172192661813497 (by decide)) (J (by decide)))
private lemma x5:T 4204959427045 3986741068800 [43,59]:=I (C mm (C (I (J (by decide))) (J (by decide))))
private lemma x7:T 96714066822035 91695044583520 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma x9:T 2224423536906805 2108986025422080 [43,59]:=I (J (by decide))
private lemma uC:T 51161741348856515 48506678584708960 [43,59]:=I (J (by decide))
private lemma JW:T 1235 1120 [23,43,59]:=I (C wT (C wV (C wX (C wZ (C x1 (C x3 (C x5 (C x7 (C x9 (C uC (J (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ju:safe 1369206215 1351848960 1 61 48:=Z 1369206215 1351848960 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(20540305213,1),(3,0),(13856358017,0),(5,0),(3,0),(12065544203,0),(7,0),(3,0),(5,0),(25124102323,1),(3,0),(3468553175,0),(65,0),(3,0),(7261377593,0),(11761634623,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(8060984945,0),(7,0),(3,0),(115,0),(12685441753,0),(3,0),(11,0),(5,0),(3,0),(39270252743,1),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bQ:safe 1369206215 1351848960 1 157 1:=Z 1369206215 1351848960 1 157 [(25310954287,0)] (by decide)
private lemma fO:a0 1369206215 1351848960 1:=a3 (n:=49) (join ju bQ) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jx:safe 1369206215 1351848960 2 61 48:=Z 1369206215 1351848960 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(2063695032067,0),(7,0),(3,0),(5,0),(979914685843,0),(3,0),(1527811051915,0),(2659719994243,0),(3,0),(65,0),(1939673820379,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(2407349542651,0),(7,0),(3,0),(1903962293731,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2337699324139,0),(3076673287843,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bT:safe 1369206215 1351848960 2 157 1:=Z 1369206215 1351848960 2 157 [(2244493971259,0)] (by decide)
private lemma fQ:a0 1369206215 1351848960 2:=a3 (n:=49) (join jx bT) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jA:safe 1369206215 1351848960 3 61 48:=Z 1369206215 1351848960 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(113077222773853,0),(3,0),(65,0),(5,0),(3,0),(68819267217083,0),(7,0),(3,0),(5,0),(3338089557619,0),(3,0),(69584235006767,0),(65,0),(3,0),(190236045566849,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(563075387527721,0),(7,0),(3,0),(115,0),(167065566982753,0),(3,0),(11,0),(5,0),(3,0),(781488460546943,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bW:safe 1369206215 1351848960 3 157 1:=Z 1369206215 1351848960 3 157 [(206001854338999,0)] (by decide)
private lemma fS:a0 1369206215 1351848960 3:=a3 (n:=49) (join jA bW) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jD:safe 1369206215 1351848960 4 61 48:=Z 1369206215 1351848960 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(4670752392207763,0),(3,0),(12468376334222755,0),(5,0),(3,0),(9756843118713139,0),(7,0),(3,0),(5,0),(6644734344428371,0),(3,0),(4171997269272067,0),(3819331735015987,0),(3,0),(614670081791683,0),(3536158159193251,0),(3,0),(8897132337731731,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(69446356234288867,0),(7,0),(3,0),(88146752916783859,0),(17137009225314883,0),(3,0),(11,0),(5,0),(3,0),(96797306229841603,0),(36872293700892787,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma bZ:safe 1369206215 1351848960 4 157 1:=Z 1369206215 1351848960 4 157 [(96042373824975715,0)] (by decide)
private lemma fU:a0 1369206215 1351848960 4:=a3 (n:=49) (join jD bZ) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jG:safe 1369206215 1351848960 5 61 10:=Z 1369206215 1351848960 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0)] (by decide)
private lemma fW:a0 1369206215 1351848960 5:=a3 (n:=10) jG (by decide)
private lemma fY:a0 1369206215 1351848960 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aU:T 1369206215 1351848960 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fO
 ·exact fQ
 ·exact fS
 ·exact fU
 ·exact fW
 ·exact fY
private lemma mo:T 23206885 22530816 [59]:=I (C aU (C (fun _=>V 69100735049 (by decide)) (C (fun _=>V 285281351755 (by decide)) (C (fun _=>V 187936020483377 (by decide)) (C (fun _=>V 1940729900940163 (by decide)) (J (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jI:safe 58875867245 58160229120 1 61 48:=Z 58875867245 58160229120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(656002139651,0),(5,0),(3,0),(497286578081,0),(7,0),(3,0),(5,0),(282631990681,0),(3,0),(665546177285,0),(65,0),(3,0),(210124445483,0),(392168252221,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1113557692883,0),(7,0),(3,0),(115,0),(937666507531,0),(3,0),(11,0),(5,0),(3,0),(1297080620501,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c1:safe 58875867245 58160229120 1 157 4:=Z 58875867245 58160229120 1 157 [(1067397804301,0),(3,0),(7,0),(1160698137523,0)] (by decide)
private lemma fZ:a0 58875867245 58160229120 1:=a3 (n:=52) (join jI c1) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jK:safe 58875867245 58160229120 2 61 48:=Z 58875867245 58160229120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(55850516702089,0),(7,0),(3,0),(5,0),(20572447960633,0),(3,0),(110074880760097,0),(103675010993929,0),(3,0),(65,0),(138171279207697,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(142839279055729,0),(7,0),(3,0),(72329310888745,0),(65,0),(3,0),(11,0),(5,0),(3,0),(57166158328129,0),(65891711836777,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c4:safe 58875867245 58160229120 2 157 4:=Z 58875867245 58160229120 2 157 [(152793868789297,0),(3,0),(7,0),(95,0)] (by decide)
private lemma g7:a0 58875867245 58160229120 2:=a3 (n:=52) (join jK c4) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jM:safe 58875867245 58160229120 3 61 48:=Z 58875867245 58160229120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(3569850872017841,0),(7,0),(3,0),(5,0),(5674698424029913,0),(3,0),(5222911583451917,0),(65,0),(3,0),(10322996777642243,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(19109424187932923,0),(7,0),(3,0),(115,0),(27324801193844131,0),(3,0),(11,0),(5,0),(3,0),(13638579157474301,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c7:safe 58875867245 58160229120 3 157 4:=Z 58875867245 58160229120 3 157 [(43120287011734693,0),(3,0),(7,0),(16293401827342747,0)] (by decide)
private lemma g8:a0 58875867245 58160229120 3:=a3 (n:=52) (join jM c7) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jO:safe 58875867245 58160229120 4 61 15:=Z 58875867245 58160229120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(201058182600915817,0),(5,0),(3,0),(128691154518612505,0)] (by decide)
private lemma g9:a0 58875867245 58160229120 4:=a3 (n:=15) jO (by decide)
private lemma ga:a0 58875867245 58160229120 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma gb:a0 58875867245 58160229120 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aV:T 58875867245 58160229120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact fZ
 ·exact g7
 ·exact g8
 ·exact g9
 ·exact ga
 ·exact gb
private lemma mr:T 997896055 969337152 [59]:=I (C aV (C (fun _=>V 1652268459803 (by decide)) (C (fun _=>V 12720883095649 (by decide)) (C (fun _=>V 1845521041155923 (by decide)) (J (by decide))))))
private lemma mt9:T 42909530365 41682009600 [59]:=I (C (fun _=>V 222085128043 (by decide)) (C (fun _=>V 6639257493137 (by decide)) (C (fun _=>V 1530503825053603 (by decide)) (J (by decide)))))
private lemma mv:T 1845109805695 1792326924864 [59]:=I (C (fun _=>V 17273396153281 (by decide)) (C (fun _=>V 5817639155930675 (by decide)) (J (by decide))))
private lemma my:T 79339721644885 77070058281216 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma xb:T 539695 512064 [43,59]:=I (C mo (C mr (C mt9 (C mv (C my (C (I (J (by decide))) (J (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jP:safe 31491742945 31148853120 1 61 48:=Z 31491742945 31148853120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(507880935365,0),(3,0),(484559432257,0),(65,0),(3,0),(388219954735,0),(181972608281,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(758220514999,0),(7,0),(3,0),(115,0),(105946779791,0),(3,0),(11,0),(5,0),(3,0),(386910885841,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma c9:safe 31491742945 31148853120 1 157 14:=Z 31491742945 31148853120 1 157 [(131654799785,0),(3,0),(7,0),(809790212375,0),(3,0),(763982796499,0),(13,0),(3,0),(661648728793,0),(5,0),(3,0),(684366671431,0),(65,0),(3,0)] (by decide)
private lemma vW:a0 31491742945 31148853120 1:=a3 (n:=62) (join jP c9) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jQ:safe 31491742945 31148853120 2 61 48:=Z 31491742945 31148853120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(44489202036581,0),(3,0),(43324278663341,0),(45761303567093,0),(3,0),(65,0),(2010741922781,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(24769649283773,0),(7,0),(3,0),(21178553461013,0),(65,0),(3,0),(11,0),(5,0),(3,0),(77380236247757,0),(136605108853973,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ca:safe 31491742945 31148853120 2 157 14:=Z 31491742945 31148853120 2 157 [(132525638008061,0),(3,0),(7,0),(95,0),(3,0),(86355350758517,0),(13,0),(3,0),(14936980857437,0),(5,0),(3,0),(22841501124509,0),(153078297986573,0),(3,0)] (by decide)
private lemma vX:a0 31491742945 31148853120 2:=a3 (n:=62) (join jQ ca) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jR:safe 31491742945 31148853120 3 61 48:=Z 31491742945 31148853120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4441103055671813,0),(3,0),(1305788443659433,0),(65,0),(3,0),(5341346137037863,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(288562975924159,0),(7,0),(3,0),(115,0),(8441889849400391,0),(3,0),(11,0),(5,0),(3,0),(4206541566772441,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cb:safe 31491742945 31148853120 3 157 14:=Z 31491742945 31148853120 3 157 [(17177585334466913,0),(3,0),(7,0),(24165406431426527,0),(3,0),(6506965675110403,0),(13,0),(3,0),(20025110224696177,0),(5,0),(3,0),(10532721274864111,0),(65,0),(3,0)] (by decide)
private lemma vY:a0 31491742945 31148853120 3:=a3 (n:=62) (join jR cb) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jS:safe 31491742945 31148853120 4 61 21:=Z 31491742945 31148853120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(32929852243192997,0),(3,0),(180716521567811189,0)] (by decide)
private lemma vZ:a0 31491742945 31148853120 4:=a3 (n:=21) jS (by decide)
private lemma w0:a0 31491742945 31148853120 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma w1:a0 31491742945 31148853120 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma uN:T 31491742945 31148853120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact vW
 ·exact vX
 ·exact vY
 ·exact vZ
 ·exact w0
 ·exact w1
private lemma mA:T 533758355 519147552 [59]:=I (C uN (C (fun _=>V 1387909230559 (by decide)) (C (fun _=>V 773049762797 (by decide)) (C (fun _=>V 1532115735368791 (by decide)) (J (by decide))))))
private lemma mC:T 22951609265 22335143544 [59]:=I (C (fun _=>V 164430173615 (by decide)) (C (fun _=>V 27947837143189 (by decide)) (C (fun _=>V 528997007948231 (by decide)) (J (by decide)))))
private lemma mE:T 986919198395 960422971200 [59]:=I (C (fun _=>V 4628203764941 (by decide)) (C (fun _=>V 540083584948759 (by decide)) (J (by decide))))
private lemma mG:T 42437525530985 41298199560408 [59]:=I (C (fun _=>V 52260934499495 (by decide)) (J (by decide)))
private lemma xd:T 12412985 11798808 [43,59]:=I (C mA (C mC (C mE (C mG (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))))))
private lemma mJ:T 12276442165 11941332480 [59]:=I (C (fun _=>V 29261126563 (by decide)) (C (fun _=>V 5208859909049 (by decide)) (C (fun _=>V 204388211898523 (by decide)) (J (by decide)))))
private lemma mL:T 527887013095 513748690560 [59]:=I (C (fun _=>V 3420016669801 (by decide)) (C (fun _=>V 321593244314411 (by decide)) (J (by decide))))
private lemma mN:T 22699141563085 22091465088000 [59]:=I (C (fun _=>V 176187201435067 (by decide)) (C (fun _=>V 14894206305834113 (by decide)) (J (by decide))))
private lemma mP:T 976063087212655 949933270177920 [59]:=I (C (fun _=>V 11131297654569649 (by decide)) (J (by decide)))
private lemma xf:T 285498655 271393920 [43,59]:=I (C mJ (C mL (C mN (C mP (C (I (J (by decide))) (J (by decide)))))))
private lemma mR:T 282358169795 274651585824 [59]:=I (C (fun _=>V 3142438262357 (by decide)) (C (fun _=>V 235131743572687 (by decide)) (C (fun _=>V 1662243111873821 (by decide)) (J (by decide)))))
private lemma mT:T 12141401301185 11816260271928 [59]:=I (C (fun _=>V 65336219470559 (by decide)) (C (fun _=>V 29326662081301693 (by decide)) (J (by decide))))
private lemma mV:T 522080255950955 508105433774400 [59]:=I (C (fun _=>V 3323588316684029 (by decide)) (J (by decide)))
private lemma xh:T 6566469065 6242081496 [43,59]:=I (C mR (C mT (C mV (C (I (J (by decide))) (J (by decide))))))
private lemma mX:T 6494237905285 6316987412736 [59]:=I (C (fun _=>V 65 (by decide)) (C (fun _=>V 13 (by decide)) (J (by decide))))
private lemma mZ:T 279252229927255 271774026643392 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma xj:T 151028788495 143567895744 [43,59]:=I (C mX (C mZ (C (I (J (by decide))) (J (by decide)))))
private lemma n1:T 149367471821555 145290711431712 [59]:=I (C (fun _=>V 336437012637317 (by decide)) (J (by decide)))
private lemma xl:T 3473662135385 3302061623448 [43,59]:=I (C n1 (C (I (J (by decide))) (J (by decide))))
private lemma xn:T 79894229113855 75947417360640 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xp:T 1837567269618665 1746790599316056 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xr:T 42264047201229295 40176183784290624 [43,59]:=I (J (by decide))
private lemma JZ:T 23465 21336 [23,43,59]:=I (C xb (C xd (C xf (C xh (C xj (C xl (C xn (C xp (C xr (J (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jV:safe 26014918085 25688678400 1 61 48:=Z 26014918085 25688678400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(112402161007,0),(3,0),(35675894171,0),(5,0),(3,0),(260832059177,0),(7,0),(3,0),(5,0),(264849916129,0),(3,0),(435860225453,0),(65,0),(3,0),(273132747779,0),(270006545317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(498414701119,0),(3,0),(521474023403,0),(7,0),(3,0),(115,0),(113412493027,0),(3,0),(11,0),(5,0),(3,0),(122696825597,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ce:safe 26014918085 25688678400 1 157 1:=Z 26014918085 25688678400 1 157 [(506258181109,0)] (by decide)
private lemma gd:a0 26014918085 25688678400 1:=a3 (n:=49) (join jV ce) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma jY:safe 26014918085 25688678400 2 61 48:=Z 26014918085 25688678400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(1392197516113,0),(7,0),(3,0),(5,0),(27145758773377,0),(3,0),(25932534415273,0),(44899453903057,0),(3,0),(65,0),(40408364352793,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(62690448922177,0),(3,0),(159642343033,0),(7,0),(3,0),(56503209455857,0),(65,0),(3,0),(11,0),(5,0),(3,0),(40521799962313,0),(47375372638513,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ch:safe 26014918085 25688678400 2 157 1:=Z 26014918085 25688678400 2 157 [(38940159827257,0)] (by decide)
private lemma gf:a0 26014918085 25688678400 2:=a3 (n:=49) (join jY ch) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k1:safe 26014918085 25688678400 3 61 48:=Z 26014918085 25688678400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(2612930387473337,0),(7,0),(3,0),(5,0),(1614635747427361,0),(3,0),(27176000164853,0),(65,0),(3,0),(5354221980297371,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6617671282870591,0),(3,0),(5709670458147923,0),(7,0),(3,0),(115,0),(6312695501961787,0),(3,0),(11,0),(5,0),(3,0),(5485772104836197,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ck:safe 26014918085 25688678400 3 157 1:=Z 26014918085 25688678400 3 157 [(19325466517497421,0)] (by decide)
private lemma gh:a0 26014918085 25688678400 3:=a3 (n:=49) (join k1 ck) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k4:safe 26014918085 25688678400 4 61 23:=Z 26014918085 25688678400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(193223013416200753,0),(5,0),(3,0),(53954476435677793,0),(7,0),(3,0),(5,0),(245483583467232193,0),(3,0),(102355158991823953,0),(512282263052672353,0),(3,0)] (by decide)
private lemma gj:a0 26014918085 25688678400 4:=a3 (n:=23) k4 (by decide)
private lemma gl:a0 26014918085 25688678400 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma gn:a0 26014918085 25688678400 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aX:T 26014918085 25688678400 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gd
 ·exact gf
 ·exact gh
 ·exact gj
 ·exact gl
 ·exact gn
private lemma n3:T 440930815 428144640 [59]:=I (C aX (C (fun _=>V 11186322611 (by decide)) (C (fun _=>V 1901771521513 (by decide)) (C (fun _=>V 342205331012651 (by decide)) (J (by decide))))))
private lemma n5:T 18960025045 18419950080 [59]:=I (C (fun _=>V 110581077571 (by decide)) (C (fun _=>V 2003030120345 (by decide)) (C (fun _=>V 264757292506171 (by decide)) (J (by decide)))))
private lemma n7:T 815281076935 792067584000 [59]:=I (C (fun _=>V 6213515687497 (by decide)) (C (fun _=>V 187854865956683 (by decide)) (J (by decide))))
private lemma n9:T 35057086308205 34058915842560 [59]:=I (C (fun _=>V 185801798362459 (by decide)) (J (by decide)))
private lemma nb:T 1507454711252815 1464533390960640 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma xu:T 10254205 9730560 [43,59]:=I (C n3 (C n5 (C n7 (C n9 (C nb (C (I (J (by decide))) (J (by decide))))))))
private lemma nd:T 10141408745 9865166080 [59]:=I (C (fun _=>V 60919748711 (by decide)) (C (fun _=>V 1488532376773 (by decide)) (C (fun _=>V 209961347584511 (by decide)) (J (by decide)))))
private lemma ng:T 436080576035 424426349760 [59]:=I (C (fun _=>V 3526221807797 (by decide)) (C (fun _=>V 1197804582031 (by decide)) (C (fun _=>V 9722881272145277 (by decide)) (J (by decide)))))
private lemma nj:T 18751464769505 18250557248000 [59]:=I (C (fun _=>V 6021252270239 (by decide)) (C (fun _=>V 9270828340445421 (by decide)) (J (by decide))))
private lemma nl:T 806312985088715 784774185872320 [59]:=I (C (fun _=>V 1582932991170653 (by decide)) (J (by decide)))
private lemma xw:T 235846715 224208320 [43,59]:=I (C nd (C ng (C nj (C nl (C (I (J (by decide))) (J (by decide)))))))
private lemma nn:T 233252401135 226916659200 [59]:=I (C (fun _=>V 1021121015857 (by decide)) (C (fun _=>V 36171669223043 (by decide)) (C (fun _=>V 688025945220697 (by decide)) (J (by decide)))))
private lemma nr:T 10029853248805 9762573542400 [59]:=I (C (fun _=>V 36032974145299 (by decide)) (C (fun _=>V 1353306299716361 (by decide)) (J (by decide))))
private lemma nt:T 431283689698615 419795819520000 [59]:=I (C (fun _=>V 3467003857860793 (by decide)) (J (by decide)))
private lemma xy:T 5424474445 5157196800 [43,59]:=I (C nn (C nr (C nt (C (I (J (by decide))) (J (by decide))))))
private lemma nv:T 5364805226105 5219101000960 [59]:=I (C (fun _=>V 505945795319 (by decide)) (C (fun _=>V 2459514345021813 (by decide)) (J (by decide))))
private lemma nx:T 230686624722515 224539958973120 [59]:=I (C (fun _=>V 421302453956453 (by decide)) (J (by decide)))
private lemma xA:T 124762912235 118615931840 [43,59]:=I (C nv (C nx (C (I (J (by decide))) (J (by decide)))))
private lemma nz:T 123390520200415 120039340861440 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma xC:T 2869546981405 2728166837760 [43,59]:=I (C nz (C (I (J (by decide))) (J (by decide))))
private lemma xE:T 65999580572315 62747837673920 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xG:T 1517990353163245 1443200266905600 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xI:T 34913778122754635 33193606139234240 [43,59]:=I (J (by decide))
private lemma K1:T 445835 405440 [23,43,59]:=I (C xu (C xw (C xy (C xA (C xC (C xE (C xG (C xI (J (by decide))))))))))
private lemma nB:T 8377685485 8134807296 [59]:=I (C (fun _=>V 72100778971 (by decide)) (C (fun _=>V 13698031484129 (by decide)) (C (fun _=>V 108308737954195 (by decide)) (J (by decide)))))
private lemma nD:T 360240475855 349981595712 [59]:=I (C (fun _=>V 1588583324689 (by decide)) (C (fun _=>V 558490777851299 (by decide)) (C (fun _=>V 3447198726562873 (by decide)) (J (by decide)))))
private lemma nF:T 15490340461765 15049393497600 [59]:=I (C (fun _=>V 40403044285363 (by decide)) (C (fun _=>V 4767363374429417 (by decide)) (J (by decide))))
private lemma nH:T 666084639855895 647124105278784 [59]:=I (C (fun _=>V 1573739896267417 (by decide)) (J (by decide)))
private lemma xK:T 194829895 184881984 [43,59]:=I (C nB (C nD (C nF (C nH (C (I (J (by decide))) (J (by decide)))))))
private lemma nJ:T 192686766155 187439518112 [59]:=I (C (fun _=>V 1532478588125 (by decide)) (C (fun _=>V 82315099605511 (by decide)) (C (fun _=>V 3590950897372133 (by decide)) (J (by decide)))))
private lemma nL:T 8285530944665 8064159267864 [59]:=I (C (fun _=>V 78967093786583 (by decide)) (C (fun _=>V 3995830876222237 (by decide)) (J (by decide))))
private lemma nN:T 356277830620595 346763108507200 [59]:=I (C (fun _=>V 1627745473296581 (by decide)) (J (by decide)))
private lemma xM:T 4481087585 4259989048 [43,59]:=I (C nJ (C nL (C nN (C (I (J (by decide))) (J (by decide))))))
private lemma nP:T 4431795621565 4311447866880 [59]:=I (C (fun _=>V 9129512206123 (by decide)) (C (fun _=>V 353313470563793 (by decide)) (J (by decide))))
private lemma nR:T 190567211727295 185490245727360 [59]:=I (C (fun _=>V 1500213337217281 (by decide)) (J (by decide)))
private lemma xO:T 103065014455 97987451520 [43,59]:=I (C nP (C nR (C (I (J (by decide))) (J (by decide)))))
private lemma nT:T 101931299295995 99163639888544 [59]:=I (C (fun _=>V 845426746574477 (by decide)) (J (by decide)))
private lemma xQ:T 2370495332465 2253719088376 [43,59]:=I (C nT (C (I (J (by decide))) (J (by decide))))
private lemma xS:T 54521392646695 51835546736064 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xU:T 1253992030873985 1192217582632888 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma xW:T 28841816710101655 27421004408259840 [43,59]:=I (J (by decide))
private lemma K3:T 8470865 7703416 [23,43,59]:=I (C xK (C xM (C xO (C xQ (C xS (C xU (C xW (J (by decide)))))))))
private lemma nV:T 159176024215 154561397760 [59]:=I (C (fun _=>V 1197364167193 (by decide)) (C (fun _=>V 103302411786683 (by decide)) (C (fun _=>V 1884794402596993 (by decide)) (J (by decide)))))
private lemma nX:T 6844569041245 6649652862720 [59]:=I (C (fun _=>V 59696060884171 (by decide)) (C (fun _=>V 178568799674801 (by decide)) (J (by decide))))
private lemma nZ:T 294316468773535 285938585856000 [59]:=I (C (fun _=>V 2783163077431777 (by decide)) (J (by decide)))
private lemma xY:T 3701768005 3512759040 [43,59]:=I (C nV (C nX (C nZ (C (I (J (by decide))) (J (by decide))))))
private lemma o1:T 3661048556945 3561352206720 [59]:=I (C (fun _=>V 39925539903311 (by decide)) (C (fun _=>V 764170255285117 (by decide)) (J (by decide))))
private lemma o3:T 157425087948635 153219084711840 [59]:=I (C (fun _=>V 1416803175603437 (by decide)) (J (by decide)))
private lemma y0:T 85140664115 80939822880 [43,59]:=I (C o1 (C o3 (C (I (J (by decide))) (J (by decide)))))
private lemma o5:T 84204116809735 81917540812800 [59]:=I (C (fun _=>V 556016585619337 (by decide)) (J (by decide)))
private lemma y2:T 1958235274645 1861762291200 [43,59]:=I (C o5 (C (I (J (by decide))) (J (by decide))))
private lemma y4:T 45039411316835 42820679062560 [43,59]:=I (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))
private lemma y6:T 1035906460287205 984875764803840 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma y8:T 23825848586605715 22652142736853280 [43,59]:=I (J (by decide))
private lemma K5:T 160946435 146364960 [23,43,59]:=I (C xY (C y0 (C y2 (C y4 (C y6 (C y8 (J (by decide))))))))
private lemma o8:T 3024344460085 2936666616576 [59]:=I (C (fun _=>V 11230588522147 (by decide)) (C (fun _=>V 944950841317817 (by decide)) (J (by decide))))
private lemma oa:T 130046811783655 126343406935872 [59]:=I (C (fun _=>V 892175875851625 (by decide)) (J (by decide)))
private lemma ya:T 70333592095 66742423104 [43,59]:=I (C o8 (C oa (C (I (J (by decide))) (J (by decide)))))
private lemma oc:T 69559922581955 67665693290272 [59]:=I (C (fun _=>V 318925092620117 (by decide)) (J (by decide)))
private lemma yc:T 1617672618185 1537856665688 [43,59]:=I (C oc (C (I (J (by decide))) (J (by decide))))
private lemma ye:T 37206470218255 35373484245120 [43,59]:=I (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))
private lemma yg:T 855748815019865 813592918572056 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yi:T 19682222745456895 18712639908091584 [43,59]:=I (J (by decide))
private lemma K7:T 3057982265 2780934296 [23,43,59]:=I (C ya (C yc (C ye (C yg (C yi (J (by decide)))))))
private lemma of:T 57462544741615 55796665774080 [59]:=I (C (fun _=>V 156471530575153 (by decide)) (J (by decide)))
private lemma yk:T 1336338249805 1268106040320 [43,59]:=I (C of (C (I (J (by decide))) (J (by decide))))
private lemma oh:T 1321638529057145 1285648173877760 [59]:=I (C (fun _=>V 10204250265735671 (by decide)) (J (by decide)))
private lemma ym:T 30735779745515 29219276679040 [43,59]:=I (C oh (C (I (J (by decide))) (J (by decide))))
private lemma yo:T 706922934146845 672096201369600 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yq:T 16259227485377435 15458265469252480 [43,59]:=I (J (by decide))
private lemma K9:T 58101663035 52837751680 [23,43,59]:=I (C yk (C ym (C yo (C yq (J (by decide))))))
private lemma oj:T 1091788350090685 1060136649766656 [59]:=I (C (fun _=>V 1926793480747 (by decide)) (J (by decide)))
private lemma yt:T 25390426746295 24094014767424 [43,59]:=I (C oj (C (I (J (by decide))) (J (by decide))))
private lemma yv:T 583979815164785 555166256932728 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yx:T 13431535748790055 12769827826734720 [43,59]:=I (J (by decide))
private lemma Kb:T 1103931597665 1003917281976 [23,43,59]:=I (C yt (C yv (C yx (J (by decide)))))
private lemma yz:T 482418108179605 457786280582400 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yB:T 11095616488130915 10548158881752800 [43,59]:=I (J (by decide))
private lemma Kd:T 20974700355635 19074428357600 [23,43,59]:=I (C yz (C yB (J (by decide))))
private lemma uA:T 9165944055412495 8697939331066944 [43,59]:=I (J (by decide))
private lemma Fa:T 398519306757065 362414138794456 [23,43,59]:=I (C uA (J (by decide)))
private lemma Fc:T 7571866828384235 6885868637094720 [23,43,59]:=I (J (by decide))
private lemma QC:T 65 56 [19,23,43,59]:=I (C JW (C JZ (C K1 (C K3 (C K5 (C K7 (C K9 (C Kb (C Kd (C Fa (C Fc (J (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma k8:safe 936825305 927590400 1 61 48:=Z 936825305 927590400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(8011651721,0),(65,0),(3,0),(7146284903,0),(3396706849,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8130240883,0),(3,0),(5599125551,0),(7,0),(3,0),(115,0),(16450667719,0),(3,0),(11,0),(5,0),(3,0),(4975014809,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cq:safe 936825305 927590400 1 157 23:=Z 936825305 927590400 1 157 [(12279304753,0),(3,0),(7,0),(17452031887,0),(3,0),(4858700843,0),(13,0),(3,0),(23696679137,0),(5,0),(3,0),(4607599679,0),(65,0),(3,0),(5,0),(11,0),(3,0),(32757747251,0),(12276600397,0),(3,0),(30884253353,0),(12534789259,0),(3,0)] (by decide)
private lemma gp:a0 936825305 927590400 1:=a3 (n:=71) (join k8 cq) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kb:safe 936825305 927590400 2 61 48:=Z 936825305 927590400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(1948699726429,0),(3,0),(65,0),(1636794208261,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(605431424269,0),(3,0),(1568857266661,0),(7,0),(3,0),(1244770665469,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3758607278581,0),(2914753662781,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cw:safe 936825305 927590400 2 157 23:=Z 936825305 927590400 2 157 [(1568972710309,0),(3,0),(7,0),(95,0),(3,0),(38022530269,0),(13,0),(3,0),(1661038523269,0),(5,0),(3,0),(2026706086981,0),(686143376821,0),(3,0),(5,0),(11,0),(3,0),(845,0),(6738956919949,0),(3,0),(95,0),(6677572792861,0),(3,0)] (by decide)
private lemma gr:a0 936825305 927590400 2:=a3 (n:=71) (join kb cw) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ke:safe 936825305 927590400 3 61 48:=Z 936825305 927590400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(183755759846687,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(131049760576627,0),(3,0),(142045241171831,0),(7,0),(3,0),(115,0),(83115251647039,0),(3,0),(11,0),(5,0),(3,0),(47765591639009,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cC:safe 936825305 927590400 3 157 23:=Z 936825305 927590400 3 157 [(427728662266537,0),(3,0),(7,0),(578153324439703,0),(3,0),(580834657407707,0),(13,0),(3,0),(2903492546873,0),(5,0),(3,0),(418107505498919,0),(65,0),(3,0),(5,0),(11,0),(3,0),(63911088548531,0),(305798051486413,0),(3,0),(398033792035217,0),(156196313700859,0),(3,0)] (by decide)
private lemma gt:a0 936825305 927590400 3:=a3 (n:=71) (join ke cC) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kh:safe 936825305 927590400 4 61 48:=Z 936825305 927590400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(19767233784512941,0),(3,0),(4433386451985181,0),(595497572809021,0),(3,0),(27581476699437901,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(18900524129008141,0),(3,0),(40646066186900221,0),(7,0),(3,0),(18946051995372781,0),(31397442749900701,0),(3,0),(11,0),(5,0),(3,0),(73643493694813981,0),(23244728191986541,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cI:safe 936825305 927590400 4 157 23:=Z 936825305 927590400 4 157 [(70575712260241021,0),(3,0),(7,0),(75162191274304381,0),(3,0),(102134316429598381,0),(13,0),(3,0),(74428079312855101,0),(5,0),(3,0),(77108427110870461,0),(57250965909041821,0),(3,0),(5,0),(11,0),(3,0),(148546719565901581,0),(256220627912087821,0),(3,0),(104760885123179101,0),(198175319427103021,0),(3,0)] (by decide)
private lemma gv:a0 936825305 927590400 4:=a3 (n:=71) (join kh cI) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kk:safe 936825305 927590400 5 61 12:=Z 936825305 927590400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma gx:a0 936825305 927590400 5:=a3 (n:=12) kk (by decide)
private lemma gz:a0 936825305 927590400 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma aZ:T 936825305 927590400 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gp
 ·exact gr
 ·exact gt
 ·exact gv
 ·exact gx
 ·exact gz
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kn:safe 55272692995 54743293440 1 61 48:=Z 55272692995 54743293440 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(674178113221,0),(664218586451,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(113509681193,0),(3,0),(629896080541,0),(7,0),(3,0),(115,0),(1111617022181,0),(3,0),(11,0),(5,0),(3,0),(1402946888251,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cL:safe 55272692995 54743293440 1 157 26:=Z 55272692995 54743293440 1 157 [(224319624323,0),(3,0),(7,0),(1341289026749,0),(3,0),(820603034833,0),(13,0),(3,0),(1655251526035,0),(5,0),(3,0),(466857306061,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1245777724009,0),(1654022732567,0),(3,0),(459213770347,0),(16102025201,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma gB:a0 55272692995 54743293440 1:=a3 (n:=74) (join kn cL) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kq:safe 55272692995 54743293440 2 61 48:=Z 55272692995 54743293440 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(99499568638655,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(139358180275031,0),(3,0),(181392991979615,0),(7,0),(3,0),(168457765723943,0),(65,0),(3,0),(11,0),(5,0),(3,0),(117317533347215,0),(230177256653543,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cR:safe 55272692995 54743293440 2 157 26:=Z 55272692995 54743293440 2 157 [(16508519254943,0),(3,0),(7,0),(95,0),(3,0),(288226845853127,0),(13,0),(3,0),(168337537523519,0),(5,0),(3,0),(34344635841407,0),(80854636842191,0),(3,0),(5,0),(11,0),(3,0),(845,0),(323784857583575,0),(3,0),(95,0),(94748947924871,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma gD:a0 55272692995 54743293440 2:=a3 (n:=74) (join kq cR) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kt:safe 55272692995 54743293440 3 61 48:=Z 55272692995 54743293440 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(11396189949379693,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9667728411078953,0),(3,0),(14312827936323061,0),(7,0),(3,0),(115,0),(19558899329587661,0),(3,0),(11,0),(5,0),(3,0),(1865821052245651,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma cX:safe 55272692995 54743293440 3 157 26:=Z 55272692995 54743293440 3 157 [(29170404911156843,0),(3,0),(7,0),(5802128563109717,0),(3,0),(25193010058816993,0),(13,0),(3,0),(17920942957738267,0),(5,0),(3,0),(19599630388461061,0),(65,0),(3,0),(5,0),(11,0),(3,0),(30591477539917801,0),(27136988033530007,0),(3,0),(836327785344163,0),(68762868500296001,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma gF:a0 55272692995 54743293440 3:=a3 (n:=74) (join kt cX) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kw:safe 55272692995 54743293440 4 61 15:=Z 55272692995 54743293440 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma gH:a0 55272692995 54743293440 4:=a3 (n:=15) kw (by decide)
private lemma gJ:a0 55272692995 54743293440 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma gL:a0 55272692995 54743293440 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma b1:T 55272692995 54743293440 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gB
 ·exact gD
 ·exact gF
 ·exact gH
 ·exact gJ
 ·exact gL
private lemma om:T 15878395 15459840 [59]:=I (C aZ (C b1 (C (fun _=>V 68954619541 (by decide)) (C (fun _=>V 20528531347823 (by decide)) (C (fun _=>V 1209947818597981 (by decide)) (J (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kz:safe 40283488115 39907468800 1 61 48:=Z 40283488115 39907468800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(811696403381,0),(107172540643,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(180344780761,0),(3,0),(854544515597,0),(7,0),(3,0),(115,0),(568099275733,0),(3,0),(11,0),(5,0),(3,0),(689601682763,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d2:safe 40283488115 39907468800 1 157 29:=Z 40283488115 39907468800 1 157 [(663613500691,0),(3,0),(7,0),(249610768429,0),(3,0),(1120544926721,0),(13,0),(3,0),(430890472739,0),(5,0),(3,0),(1162605409853,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1417012321817,0),(354312635239,0),(3,0),(92277882491,0),(1362613914913,0),(3,0),(7,0),(5,0),(3,0),(11,0),(621482666077,0),(3,0)] (by decide)
private lemma gN:a0 40283488115 39907468800 1:=a3 (n:=77) (join kz d2) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kC:safe 40283488115 39907468800 2 61 48:=Z 40283488115 39907468800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(83945355321487,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(115870587497383,0),(3,0),(3817777902127,0),(7,0),(3,0),(33627288380023,0),(65,0),(3,0),(11,0),(5,0),(3,0),(141928014812767,0),(165401491295287,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma d9:safe 40283488115 39907468800 2 157 29:=Z 40283488115 39907468800 2 157 [(42370402415983,0),(3,0),(7,0),(95,0),(3,0),(154499896398103,0),(13,0),(3,0),(219357191665423,0),(5,0),(3,0),(59639668263247,0),(141550022756767,0),(3,0),(5,0),(11,0),(3,0),(845,0),(141705193322023,0),(3,0),(95,0),(134176038167767,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0)] (by decide)
private lemma gP:a0 40283488115 39907468800 2:=a3 (n:=77) (join kC d9) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kF:safe 40283488115 39907468800 3 61 48:=Z 40283488115 39907468800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12277153146704089,0),(3,0),(7387788356086757,0),(7,0),(3,0),(115,0),(6248954619635773,0),(3,0),(11,0),(5,0),(3,0),(10943443993072163,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dh:safe 40283488115 39907468800 3 157 29:=Z 40283488115 39907468800 3 157 [(28439802770408059,0),(3,0),(7,0),(12634091782289221,0),(3,0),(30363242544402449,0),(13,0),(3,0),(27475958302125611,0),(5,0),(3,0),(29917886422476533,0),(65,0),(3,0),(5,0),(11,0),(3,0),(969220237685657,0),(34194303500047591,0),(3,0),(35826864375604019,0),(62824952743712113,0),(3,0),(7,0),(5,0),(3,0),(11,0),(54586941288049237,0),(3,0)] (by decide)
private lemma gR:a0 40283488115 39907468800 3:=a3 (n:=77) (join kF dh) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kI:safe 40283488115 39907468800 4 61 18:=Z 40283488115 39907468800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma gT:a0 40283488115 39907468800 4:=a3 (n:=18) kI (by decide)
private lemma gV:a0 40283488115 39907468800 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma gX:a0 40283488115 39907468800 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma b3:T 40283488115 39907468800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gN
 ·exact gP
 ·exact gR
 ·exact gT
 ·exact gV
 ·exact gX
private lemma oo:T 682770985 665124480 [59]:=I (C b3 (C (fun _=>V 318334656005 (by decide)) (C (fun _=>V 23533560715327 (by decide)) (C (fun _=>V 1073105637860813 (by decide)) (J (by decide))))))
private lemma oq:T 29359152355 28600704000 [59]:=I (C (fun _=>V 183796917109 (by decide)) (C (fun _=>V 7741883995151 (by decide)) (C (fun _=>V 1112064637859389 (by decide)) (J (by decide)))))
private lemma os:T 1262443551265 1229830623360 [59]:=I (C (fun _=>V 13930670761183 (by decide)) (C (fun _=>V 532210813720877 (by decide)) (J (by decide))))
private lemma ou:T 54285072704395 52882717155840 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma yD:T 369265 351360 [43,59]:=I (C om (C oo (C oq (C os (C ou (C (I (J (by decide))) (J (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kL:safe 21546982015 21373228800 1 61 48:=Z 21546982015 21373228800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(514254702341,0),(3,0),(251471217577,0),(7,0),(3,0),(115,0),(151751161553,0),(3,0),(11,0),(5,0),(3,0),(71852498383,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dq:safe 21546982015 21373228800 1 157 46:=Z 21546982015 21373228800 1 157 [(14499495671,0),(3,0),(7,0),(324520097609,0),(3,0),(384322399501,0),(13,0),(3,0),(156173817799,0),(5,0),(3,0),(480349352473,0),(65,0),(3,0),(5,0),(11,0),(3,0),(36850137157,0),(555583023419,0),(3,0),(522386453311,0),(319084911533,0),(3,0),(7,0),(5,0),(3,0),(11,0),(412038174137,0),(3,0),(5,0),(7,0),(3,0),(13,0),(604479769829,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(936031884853,0),(458230322987,0),(3,0),(5,0),(13,0)] (by decide)
private lemma gZ:a0 21546982015 21373228800 1:=a3 (n:=94) (join kL dq) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kO:safe 21546982015 21373228800 2 61 48:=Z 21546982015 21373228800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(60471336946043,0),(3,0),(45784550429027,0),(7,0),(3,0),(48442345877003,0),(65,0),(3,0),(11,0),(5,0),(3,0),(58913219762387,0),(13109599240907,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dC:safe 21546982015 21373228800 2 157 46:=Z 21546982015 21373228800 2 157 [(57094820466083,0),(3,0),(7,0),(95,0),(3,0),(55022751516203,0),(13,0),(3,0),(88718432795843,0),(5,0),(3,0),(61434095346947,0),(20899794596627,0),(3,0),(5,0),(11,0),(3,0),(845,0),(7063175964923,0),(3,0),(95,0),(32567723656427,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(129471590438843,0),(3,0),(84082735333283,0),(50237939199347,0),(3,0),(130418124645323,0),(5,0),(3,0),(95,0),(121039773137627,0),(3,0),(5,0),(13,0)] (by decide)
private lemma h4:a0 21546982015 21373228800 2:=a3 (n:=94) (join kO dC) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kR:safe 21546982015 21373228800 3 61 48:=Z 21546982015 21373228800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8267862626847749,0),(3,0),(788090683994017,0),(7,0),(3,0),(115,0),(3772877861613593,0),(3,0),(11,0),(5,0),(3,0),(12262437743875783,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dJ:safe 21546982015 21373228800 3 157 46:=Z 21546982015 21373228800 3 157 [(2599835102886719,0),(3,0),(7,0),(9870816206373761,0),(3,0),(8848442669074909,0),(13,0),(3,0),(12255462581621551,0),(5,0),(3,0),(10553282723843953,0),(65,0),(3,0),(5,0),(11,0),(3,0),(17376121695276997,0),(5990344123615931,0),(3,0),(22367067012246679,0),(18371346738892733,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4594990501542737,0),(3,0),(5,0),(7,0),(3,0),(13,0),(29691429927393701,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(28406948261878667,0),(3,0),(5,0),(13,0)] (by decide)
private lemma h7:a0 21546982015 21373228800 3:=a3 (n:=94) (join kR dJ) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kU:safe 21546982015 21373228800 4 61 25:=Z 21546982015 21373228800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma h9:a0 21546982015 21373228800 4:=a3 (n:=25) kU (by decide)
private lemma hr:a0 21546982015 21373228800 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma hA:a0 21546982015 21373228800 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma b5:T 21546982015 21373228800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact gZ
 ·exact h4
 ·exact h7
 ·exact h9
 ·exact hr
 ·exact hA
private lemma ow:T 365203085 356220480 [59]:=I (C b5 (C (fun _=>V 16006270465 (by decide)) (C (fun _=>V 9621222542387 (by decide)) (C (fun _=>V 508920675008233 (by decide)) (J (by decide))))))
private lemma oy:T 15703732655 15325576560 [59]:=I (C (fun _=>V 82991321009 (by decide)) (C (fun _=>V 7567565853571 (by decide)) (C (fun _=>V 498753949629209 (by decide)) (J (by decide)))))
private lemma oA:T 675260504165 659007888000 [59]:=I (C (fun _=>V 6274654118483 (by decide)) (C (fun _=>V 47561619780937 (by decide)) (J (by decide))))
private lemma oC:T 29036201679095 28337347279920 [59]:=I (C (fun _=>V 60172260225401 (by decide)) (J (by decide)))
private lemma oE:T 1248556672201085 1218505941132480 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma yF:T 8493095 8095920 [43,59]:=I (C ow (C oy (C oA (C oC (C oE (C (I (J (by decide))) (J (by decide))))))))
private lemma oG:T 8399670955 8193715200 [59]:=I (C (fun _=>V 43596999229 (by decide)) (C (fun _=>V 5189388251111 (by decide)) (C (fun _=>V 192341622845509 (by decide)) (J (by decide)))))
private lemma oI:T 361185851065 352515974400 [59]:=I (C (fun _=>V 2309406920503 (by decide)) (C (fun _=>V 62298243446837 (by decide)) (C (fun _=>V 10830084937699663 (by decide)) (J (by decide)))))
private lemma oK:T 15530991595795 15158373120000 [59]:=I (C (fun _=>V 24222170122021 (by decide)) (C (fun _=>V 1896902867673119 (by decide)) (J (by decide))))
private lemma oM:T 667832638619185 651810230380800 [59]:=I (C (fun _=>V 4198905213924847 (by decide)) (J (by decide)))
private lemma yH:T 195341185 186220800 [43,59]:=I (C oG (C oI (C oK (C oM (C (I (J (by decide))) (J (by decide)))))))
private lemma oO:T 193192431965 188456093760 [59]:=I (C (fun _=>V 588304393163 (by decide)) (C (fun _=>V 38435849361457 (by decide)) (C (fun _=>V 6456026490728963 (by decide)) (J (by decide)))))
private lemma oQ:T 8307274574495 8107895124720 [59]:=I (C (fun _=>V 80805167476961 (by decide)) (C (fun _=>V 5057452978885171 (by decide)) (J (by decide))))
private lemma oS:T 357212806703285 348643773456000 [59]:=I (C (fun _=>V 3797639911713827 (by decide)) (J (by decide)))
private lemma yJ:T 4492847255 4283093040 [43,59]:=I (C oO (C oQ (C oS (C (I (J (by decide))) (J (by decide))))))
private lemma oU:T 4443425935195 4334490800640 [59]:=I (C (fun _=>V 845 (by decide)) (C (fun _=>V 845 (by decide)) (J (by decide))))
private lemma oW:T 191067315213385 186481615582080 [59]:=I (C (fun _=>V 845 (by decide)) (J (by decide)))
private lemma yL:T 103335486865 98511154560 [43,59]:=I (C oU (C oW (C (I (J (by decide))) (J (by decide)))))
private lemma oY:T 102198796509485 99693289058880 [59]:=I (C (fun _=>V 225146087674907 (by decide)) (J (by decide)))
private lemma yN:T 2376716197895 2265756569520 [43,59]:=I (C oY (C (I (J (by decide))) (J (by decide))))
private lemma yP:T 54664472551585 52112401113600 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yR:T 1257282868686455 1198585225627440 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma yT:T 28917505979788465 27567460189445760 [43,59]:=I (J (by decide))
private lemma Kg:T 16055 14640 [23,43,59]:=I (C yD (C yF (C yH (C yJ (C yL (C yN (C yP (C yR (C yT (J (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma kY:safe 17799680795 17670597120 1 61 48:=Z 17799680795 17670597120 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(390932233981,0),(3,0),(11,0),(5,0),(3,0),(493251730211,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dP:safe 17799680795 17670597120 1 157 48:=Z 17799680795 17670597120 1 157 [(303792586027,0),(3,0),(7,0),(546806454805,0),(3,0),(182582890121,0),(13,0),(3,0),(221601663419,0),(5,0),(3,0),(46905184421,0),(65,0),(3,0),(5,0),(11,0),(3,0),(50841468257,0),(425334125599,0),(3,0),(545074339283,0),(70961313961,0),(3,0),(7,0),(5,0),(3,0),(11,0),(555069563845,0),(3,0),(5,0),(7,0),(3,0),(13,0),(568941020545,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(726279371921,0),(560410241359,0),(3,0),(5,0),(13,0),(3,0),(261041969645,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma dS:safe 17799680795 17670597120 1 253 12:=Z 17799680795 17670597120 1 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(906719401193,0),(5,0),(3,0),(941674736411,0),(106358812849,0),(3,0),(5,0)] (by decide)
private lemma hC:a0 17799680795 17670597120 1:=a3 (n:=108) (join kY (join dP dS)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l1:safe 17799680795 17670597120 2 61 48:=Z 17799680795 17670597120 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(65,0),(3,0),(11,0),(5,0),(3,0),(64959832454359,0),(51587939377519,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma e7:safe 17799680795 17670597120 2 157 48:=Z 17799680795 17670597120 2 157 [(69417555499111,0),(3,0),(7,0),(95,0),(3,0),(82707995113807,0),(13,0),(3,0),(54861089898247,0),(5,0),(3,0),(79498343601991,0),(64946910792727,0),(3,0),(5,0),(11,0),(3,0),(845,0),(75119381127391,0),(3,0),(95,0),(115305637999375,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(153684415924639,0),(3,0),(119282488935271,0),(103761464905975,0),(3,0),(4397158021231,0),(5,0),(3,0),(95,0),(120311874622015,0),(3,0),(5,0),(13,0),(3,0),(215,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ea:safe 17799680795 17670597120 2 253 12:=Z 17799680795 17670597120 2 253 [(11,0),(3,0),(184337318981983,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(5675405801023,0),(3,0),(5,0)] (by decide)
private lemma hF:a0 17799680795 17670597120 2:=a3 (n:=108) (join l1 (join e7 ea)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l4:safe 17799680795 17670597120 3 61 48:=Z 17799680795 17670597120 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(8596424904004261,0),(3,0),(11,0),(5,0),(3,0),(356953788711611,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ei:safe 17799680795 17670597120 3 157 48:=Z 17799680795 17670597120 3 157 [(11014585550023123,0),(3,0),(7,0),(12539221176659437,0),(3,0),(12916038091909913,0),(13,0),(3,0),(5341916384547587,0),(5,0),(3,0),(18836876303745821,0),(65,0),(3,0),(5,0),(11,0),(3,0),(7581323036262113,0),(14466851674740127,0),(3,0),(4931736445580363,0),(27470111123639161,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5329652547752317,0),(3,0),(5,0),(7,0),(3,0),(13,0),(37888289005237057,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(32918860466971183,0),(3,0),(5,0),(13,0),(3,0),(52969074917213429,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma el:safe 17799680795 17670597120 3 253 12:=Z 17799680795 17670597120 3 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(53951148850519097,0),(5,0),(3,0),(62218265680959011,0),(54412823391181777,0),(3,0),(5,0)] (by decide)
private lemma hH:a0 17799680795 17670597120 3:=a3 (n:=108) (join l4 (join ei el)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma l7:safe 17799680795 17670597120 4 61 27:=Z 17799680795 17670597120 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma hJ:a0 17799680795 17670597120 4:=a3 (n:=27) l7 (by decide)
private lemma hL:a0 17799680795 17670597120 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma hN:a0 17799680795 17670597120 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma b7:T 17799680795 17670597120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact hC
 ·exact hF
 ·exact hH
 ·exact hJ
 ·exact hL
 ·exact hN
private lemma p7:T 301689505 294509952 [59]:=I (C b7 (C (fun _=>V 268770129581 (by decide)) (C (fun _=>V 11510465238967 (by decide)) (C (fun _=>V 1058199912102581 (by decide)) (J (by decide))))))
private lemma p9:T 12972648715 12670621344 [59]:=I (C (fun _=>V 79588771357 (by decide)) (C (fun _=>V 26605788171335 (by decide)) (C (fun _=>V 517722833998501 (by decide)) (J (by decide)))))
private lemma pb:T 557823894745 544843411200 [59]:=I (C (fun _=>V 1542370196311 (by decide)) (C (fun _=>V 310948883907989 (by decide)) (J (by decide))))
private lemma pd:T 23986427474035 23428273375008 [59]:=I (C (fun _=>V 152002359871237 (by decide)) (C (fun _=>V 73154778843681695 (by decide)) (J (by decide))))
private lemma pf:T 1031416381383505 1007415761818752 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma yV:T 7016035 6693408 [43,59]:=I (C p7 (C p9 (C pb (C pd (C pf (C (I (J (by decide))) (J (by decide))))))))
private lemma ph:T 6938858615 6786000144 [59]:=I (C (fun _=>V 19706167865 (by decide)) (C (fun _=>V 2955119489275 (by decide)) (C (fun _=>V 159651059310305 (by decide)) (C (fun _=>V 64179761544954259 (by decide)) (J (by decide))))))
private lemma pj:T 298370920445 291952233468 [59]:=I (C (fun _=>V 1554509702843 (by decide)) (C (fun _=>V 506231933712073 (by decide)) (C (fun _=>V 8583533993169635 (by decide)) (J (by decide)))))
private lemma pn:T 12829949579135 12554100266400 [59]:=I (C (fun _=>V 66466889208257 (by decide)) (C (fun _=>V 2500626642348403 (by decide)) (J (by decide))))
private lemma pq:T 551687831902805 539826465682476 [59]:=I (C (fun _=>V 578564254779923 (by decide)) (J (by decide)))
private lemma yX:T 161368805 154227276 [43,59]:=I (C ph (C pj (C pn (C pq (C (I (J (by decide))) (J (by decide)))))))
private lemma ps:T 159593748145 156090274560 [59]:=I (C (fun _=>V 519533632111 (by decide)) (C (fun _=>V 84551002193501 (by decide)) (C (fun _=>V 4350065258389831 (by decide)) (J (by decide)))))
private lemma pv:T 6862531170235 6715429312320 [59]:=I (C (fun _=>V 28141001655757 (by decide)) (C (fun _=>V 4096911610812119 (by decide)) (J (by decide))))
private lemma py:T 295088840320105 288767007936000 [59]:=I (C (fun _=>V 636969151165159 (by decide)) (J (by decide)))
private lemma yZ:T 3711482515 3547506240 [43,59]:=I (C ps (C pv (C py (C (I (J (by decide))) (J (by decide))))))
private lemma pA:T 3670656207335 3590088586128 [59]:=I (C (fun _=>V 14004486804329 (by decide)) (C (fun _=>V 7103744847989611 (by decide)) (J (by decide))))
private lemma pC:T 157838216915405 154455402125916 [59]:=I (C (fun _=>V 422620291986971 (by decide)) (J (by decide)))
private lemma z1:T 85364097845 81592922412 [43,59]:=I (C pA (C pC (C (I (J (by decide))) (J (by decide)))))
private lemma pE:T 84425092768705 82572049752192 [59]:=I (C (fun _=>V 845 (by decide)) (J (by decide)))
private lemma z3:T 1963374250435 1876637494368 [43,59]:=I (C pE (C (I (J (by decide))) (J (by decide))))
private lemma z5:T 45157607760005 43162662649356 [43,59]:=I (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))
private lemma z7:T 1038624978480115 992741241214080 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma z9:T 23888374505042645 22833048548202732 [43,59]:=I (J (by decide))
private lemma Ki:T 305045 278892 [23,43,59]:=I (C yV (C yX (C yZ (C z1 (C z3 (C z5 (C z7 (C z9 (J (by decide))))))))))
private lemma pH:T 5732100595 5596462080 [59]:=I (C (fun _=>V 3946608901 (by decide)) (C (fun _=>V 2498194766783 (by decide)) (C (fun _=>V 130189889176141 (by decide)) (C (fun _=>V 3987296530404119 (by decide)) (J (by decide))))))
private lemma pJ:T 246480325585 240775061760 [59]:=I (C (fun _=>V 2846797885327 (by decide)) (C (fun _=>V 77994075889853 (by decide)) (C (fun _=>V 7408248430013287 (by decide)) (J (by decide)))))
private lemma pL:T 10598654000155 10353454848000 [59]:=I (C (fun _=>V 28835723060269 (by decide)) (C (fun _=>V 7174169478276791 (by decide)) (J (by decide))))
private lemma pN:T 455742122006665 445198685656320 [59]:=I (C (fun _=>V 5116392894003463 (by decide)) (J (by decide)))
private lemma zb:T 133304665 127192320 [43,59]:=I (C pH (C pJ (C pL (C pN (C (I (J (by decide))) (J (by decide)))))))
private lemma pP:T 131838313685 128951813760 [59]:=I (C (fun _=>V 149086147907 (by decide)) (C (fun _=>V 33050909688985 (by decide)) (C (fun _=>V 1737451068549947 (by decide)) (J (by decide)))))
private lemma pR:T 5669047488455 5547858714720 [59]:=I (C (fun _=>V 43562735506889 (by decide)) (C (fun _=>V 804388000453099 (by decide)) (J (by decide))))
private lemma pT:T 243769042003565 238560855456000 [59]:=I (C (fun _=>V 1833140009869403 (by decide)) (J (by decide)))
private lemma zd:T 3066007295 2930723040 [43,59]:=I (C pP (C pR (C pT (C (I (J (by decide))) (J (by decide))))))
private lemma pV:T 3032281214755 2966124902400 [59]:=I (C (fun _=>V 27143969956789 (by decide)) (C (fun _=>V 1564774231491791 (by decide)) (J (by decide))))
private lemma pX:T 130388092234465 127610782732800 [59]:=I (C (fun _=>V 209395027051423 (by decide)) (J (by decide)))
private lemma zf:T 70518167785 67411929600 [43,59]:=I (C pV (C pX (C (I (J (by decide))) (J (by decide)))))
private lemma pZ:T 69742467939365 68221105941120 [59]:=I (C (fun _=>V 723027789435923 (by decide)) (J (by decide)))
private lemma zh:T 1621917859055 1550479680480 [43,59]:=I (C pZ (C (I (J (by decide))) (J (by decide))))
private lemma zj:T 37304110758265 35661037950720 [43,59]:=I (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))
private lemma zl:T 857994547440095 820203878166240 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma zn:T 19733874591122185 18864689203123200 [43,59]:=I (J (by decide))
private lemma Kk:T 5795855 5299680 [23,43,59]:=I (C zb (C zd (C zf (C zh (C zj (C zl (C zn (J (by decide)))))))))
private lemma q2:T 108909911305 106333552512 [59]:=I (C (fun _=>V 368126196103 (by decide)) (C (fun _=>V 82088532911909 (by decide)) (C (fun _=>V 452822318069791 (by decide)) (J (by decide)))))
private lemma q4:T 4683126186115 4574759429664 [59]:=I (C (fun _=>V 12375400518805 (by decide)) (C (fun _=>V 6191720179976591 (by decide)) (J (by decide))))
private lemma q6:T 201374426002945 196717072147200 [59]:=I (C (fun _=>V 1111470950889151 (by decide)) (J (by decide)))
private lemma zp:T 2532788635 2416671648 [43,59]:=I (C q2 (C q4 (C q6 (C (I (J (by decide))) (J (by decide))))))
private lemma q8:T 2504927960015 2450102272464 [59]:=I (C (fun _=>V 13959570459665 (by decide)) (C (fun _=>V 4470053691006691 (by decide)) (J (by decide))))
private lemma qa:T 107711902280645 105410081858508 [59]:=I (C (fun _=>V 454831562516147 (by decide)) (J (by decide)))
private lemma zr:T 58254138605 55684142556 [43,59]:=I (C q8 (C qa (C (I (J (by decide))) (J (by decide)))))
private lemma qc:T 57613343080345 56356782831360 [59]:=I (C (fun _=>V 501872550783511 (by decide)) (J (by decide)))
private lemma zt:T 1339845187915 1280835973440 [43,59]:=I (C qc (C (I (J (by decide))) (J (by decide))))
private lemma qe:T 1325106890847935 1296210435685968 [59]:=I (C (fun _=>V 882315572993729 (by decide)) (J (by decide)))
private lemma zv:T 30816439322045 29459328083772 [43,59]:=I (C qe (C (I (J (by decide))) (J (by decide))))
private lemma zx:T 708778104407035 677564646621408 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma zz:T 16301896401361805 15583986972987036 [43,59]:=I (J (by decide))
private lemma Km:T 110121245 100694652 [23,43,59]:=I (C zp (C zr (C zt (C zv (C zx (C zz (J (by decide))))))))
private lemma qg:T 2069288314795 2020338270720 [59]:=I (C (fun _=>V 8346702662461 (by decide)) (C (fun _=>V 1130215969112807 (by decide)) (J (by decide))))
private lemma qi:T 88979397536185 86920462419840 [59]:=I (C (fun _=>V 1002478372741687 (by decide)) (J (by decide)))
private lemma zB:T 48122984065 45916778880 [43,59]:=I (C qg (C qi (C (I (J (by decide))) (J (by decide)))))
private lemma qk:T 47593631240285 46551960987840 [59]:=I (C (fun _=>V 507687408052427 (by decide)) (J (by decide)))
private lemma zD:T 1106828633495 1057999113360 [43,59]:=I (C qk (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide)))))
private lemma qn:T 1094653518526555 1070779283481600 [59]:=I (C (fun _=>V 1900768355351149 (by decide)) (J (by decide)))
private lemma zF:T 25457058570385 24335892806400 [43,59]:=I (C qn (C (I (J (by decide))) (J (by decide))))
private lemma zH:T 585512347118855 559727447746320 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma zJ:T 13466783983733665 12873733211364480 [43,59]:=I (J (by decide))
private lemma Ko:T 2092303655 1913199120 [23,43,59]:=I (C zB (C zD (C zF (C zH (C zJ (J (by decide)))))))
private lemma qp:T 39316477981105 38386427916672 [59]:=I (C (fun _=>V 223340590926703 (by decide)) (J (by decide)))
private lemma zL:T 914336697235 872418816288 [43,59]:=I (C qp (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide)))))
private lemma qt:T 904278993565415 884487276579984 [59]:=I (C (fun _=>V 7524270968945321 (by decide)) (J (by decide)))
private lemma zN:T 21029744036405 20101983558636 [43,59]:=I (C qt (C (I (J (by decide))) (J (by decide))))
private lemma zP:T 483684112837315 462381972632640 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma zR:T 11124734595258245 10634821721334732 [43,59]:=I (J (by decide))
private lemma Kq:T 39753769445 36350784012 [23,43,59]:=I (C zL (C zN (C zP (C zR (J (by decide))))))
private lemma qv:T 747013081640995 729342131189760 [59]:=I (C (fun _=>V 3278900395146421 (by decide)) (J (by decide)))
private lemma zT:T 17372397247465 16575957527040 [43,59]:=I (C qv (C (I (J (by decide))) (J (by decide))))
private lemma zV:T 399565136691695 381937688018880 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma zX:T 9189998143908985 8785257489331200 [43,59]:=I (J (by decide))
private lemma Ks:T 755321619455 690664896960 [23,43,59]:=I (C zT (C zV (C zX (J (by decide)))))
private lemma zZ:T 330075547701835 314943193031328 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma A1:T 7591737597142205 7256816072763516 [43,59]:=I (J (by decide))
private lemma Ku:T 14351110769645 13122633042972 [23,43,59]:=I (C zZ (C A1 (J (by decide))))
private lemma A3:T 6271435406334865 5983920667612800 [43,59]:=I (J (by decide))
private lemma Kw:T 272671104623255 249330027817200 [23,43,59]:=I (C A3 (J (by decide)))
private lemma GE:T 5180750987841845 4737270528527532 [23,43,59]:=I (J (by decide))
private lemma QG:T 845 732 [19,23,43,59]:=I (C Kg (C Ki (C Kk (C Km (C Ko (C Kq (C Ks (C Ku (C Kw (C GE (J (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lb:safe 12178728965 12063744000 1 61 48:=Z 12178728965 12063744000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(4145910851,0),(42850902373,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(64058705791,0),(3,0),(315238741547,0),(7,0),(3,0),(115,0),(316189200163,0),(3,0),(11,0),(5,0),(3,0),(213517935293,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma et:safe 12178728965 12063744000 1 157 28:=Z 12178728965 12063744000 1 157 [(77175102901,0),(3,0),(7,0),(357617654539,0),(3,0),(176200904471,0),(13,0),(3,0),(351924681509,0),(5,0),(3,0),(139317532283,0),(65,0),(3,0),(5,0),(11,0),(3,0),(164671518527,0),(449819658049,0),(3,0),(196692448781,0),(274445469943,0),(3,0),(7,0),(5,0),(3,0),(11,0),(192332234587,0)] (by decide)
private lemma hP:a0 12178728965 12063744000 1:=a3 (n:=76) (join lb et) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lg:safe 12178728965 12063744000 2 61 48:=Z 12178728965 12063744000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(24232182708697,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12658107570433,0),(3,0),(41660945601337,0),(7,0),(3,0),(24373171730353,0),(65,0),(3,0),(11,0),(5,0),(3,0),(1502227531657,0),(35471124508657,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eA:safe 12178728965 12063744000 2 157 28:=Z 12178728965 12063744000 2 157 [(9135404403193,0),(3,0),(7,0),(95,0),(3,0),(32898422660113,0),(13,0),(3,0),(38818908748633,0),(5,0),(3,0),(44081928029977,0),(49548659403337,0),(3,0),(5,0),(11,0),(3,0),(845,0),(14422767691393,0),(3,0),(95,0),(7739173643857,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0)] (by decide)
private lemma hR:a0 12178728965 12063744000 2:=a3 (n:=76) (join lg eA) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lj:safe 12178728965 12063744000 3 61 48:=Z 12178728965 12063744000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(1716159337095899,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(721234551178879,0),(3,0),(5133658997012627,0),(7,0),(3,0),(115,0),(1988655862574203,0),(3,0),(11,0),(5,0),(3,0),(6946805041670693,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eG:safe 12178728965 12063744000 3 157 28:=Z 12178728965 12063744000 3 157 [(7600561331022349,0),(3,0),(7,0),(8117852672212531,0),(3,0),(7470014417583239,0),(13,0),(3,0),(2994906622041821,0),(5,0),(3,0),(13010079308629763,0),(65,0),(3,0),(5,0),(11,0),(3,0),(10823450911647167,0),(2559424071652801,0),(3,0),(10531695792745109,0),(13012206581807143,0),(3,0),(7,0),(5,0),(3,0),(11,0),(14416037365392547,0)] (by decide)
private lemma hT:a0 12178728965 12063744000 3:=a3 (n:=76) (join lj eG) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ln:safe 12178728965 12063744000 4 61 31:=Z 12178728965 12063744000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(73301169833771857,0),(331957830158090737,0),(3,0),(236146650906755137,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma hV:a0 12178728965 12063744000 4:=a3 (n:=31) ln (by decide)
private lemma hX:a0 12178728965 12063744000 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma hZ:a0 12178728965 12063744000 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma b9:T 12178728965 12063744000 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact hP
 ·exact hR
 ·exact hT
 ·exact hV
 ·exact hX
 ·exact hZ
private lemma qx:T 206419135 201062400 [59]:=I (C b9 (C (fun _=>V 122593341683 (by decide)) (C (fun _=>V 1799042723497 (by decide)) (C (fun _=>V 380476950114923 (by decide)) (J (by decide))))))
private lemma qz:T 8876022805 8650252800 [59]:=I (C (fun _=>V 54186004099 (by decide)) (C (fun _=>V 5817758910041 (by decide)) (C (fun _=>V 90652150099579 (by decide)) (J (by decide)))))
private lemma qB:T 381668980615 371965440000 [59]:=I (C (fun _=>V 2609769328393 (by decide)) (C (fun _=>V 109260851961227 (by decide)) (C (fun _=>V 4954663758131953 (by decide)) (J (by decide)))))
private lemma qD:T 16411766166445 15994518489600 [59]:=I (C (fun _=>V 164017168791451 (by decide)) (C (fun _=>V 5084048710685729 (by decide)) (J (by decide))))
private lemma qF:T 705705945157135 687764299622400 [59]:=I (C (fun _=>V 65 (by decide)) (J (by decide)))
private lemma A5:T 4800445 4569600 [43,59]:=I (C qx (C qz (C qB (C qD (C qF (C (I (J (by decide))) (J (by decide))))))))
private lemma qH:T 4747640105 4632812800 [59]:=I (C (fun _=>V 31985025959 (by decide)) (C (fun _=>V 2012753319301 (by decide)) (C (fun _=>V 14460693522239 (by decide)) (C (fun _=>V 5860423809135821 (by decide)) (J (by decide))))))
private lemma qJ:T 204148524515 199316241600 [59]:=I (C (fun _=>V 2084246103413 (by decide)) (C (fun _=>V 80147618011087 (by decide)) (C (fun _=>V 3321744730976573 (by decide)) (J (by decide)))))
private lemma qL:T 8778386554145 8570703680000 [59]:=I (C (fun _=>V 18396378228191 (by decide)) (C (fun _=>V 1484612414232749 (by decide)) (J (by decide))))
private lemma qN:T 377470621828235 368540363531200 [59]:=I (C (fun _=>V 272779270948637 (by decide)) (J (by decide)))
private lemma A7:T 110410235 105291200 [43,59]:=I (C qH (C qJ (C qL (C qN (C (I (J (by decide))) (J (by decide)))))))
private lemma qP:T 109195722415 106563072000 [59]:=I (C (fun _=>V 1099720238833 (by decide)) (C (fun _=>V 65193336622787 (by decide)) (C (fun _=>V 2729691804519193 (by decide)) (J (by decide)))))
private lemma qR:T 4695416063845 4584633984000 [59]:=I (C (fun _=>V 45607309384531 (by decide)) (C (fun _=>V 2643293869092809 (by decide)) (J (by decide))))
private lemma qT:T 201902890745335 197141683200000 [59]:=I (C (fun _=>V 430120736138617 (by decide)) (J (by decide)))
private lemma A9:T 2539435405 2421888000 [43,59]:=I (C qP (C qR (C qT (C (I (J (by decide))) (J (by decide))))))
private lemma qV:T 2511501615545 2450959033600 [59]:=I (C (fun _=>V 5415183433271 (by decide)) (C (fun _=>V 1473367412034869 (by decide)) (J (by decide))))
private lemma qX:T 107994569468435 105446942059200 [59]:=I (C (fun _=>V 46295162805797 (by decide)) (J (by decide)))
private lemma Ab9:T 58407014315 55703614400 [43,59]:=I (C qV (C qX (C (I (J (by decide))) (J (by decide)))))
private lemma qZ:T 57764537157535 56372066150400 [59]:=I (C (fun _=>V 845 (by decide)) (J (by decide)))
private lemma Ad:T 1343361329245 1281183321600 [43,59]:=I (C qZ (C (I (J (by decide))) (J (by decide))))
private lemma r1:T 1328584354623305 1296557529836800 [59]:=I (C (fun _=>V 7886677217248199 (by decide)) (J (by decide)))
private lemma Af:T 30897310572635 29467216587200 [43,59]:=I (C r1 (C (I (J (by decide))) (J (by decide))))
private lemma Ah:T 710638143170605 677745981696000 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Aj:T 16344677292923915 15588157579198400 [43,59]:=I (J (by decide))
private lemma Ky:T 208715 190400 [23,43,59]:=I (C A5 (C A7 (C A9 (C Ab9 (C Ad (C Af (C Ah (C Aj (J (by decide))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lr:safe 231395850335 229814323200 1 61 48:=Z 231395850335 229814323200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(5376111729647,0),(95,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eK:safe 231395850335 229814323200 1 157 48:=Z 231395850335 229814323200 1 157 [(5964046631959,0),(3,0),(7,0),(3139572869161,0),(3,0),(3061070798189,0),(13,0),(3,0),(5114895449831,0),(5,0),(3,0),(6408609041657,0),(65,0),(3,0),(5,0),(11,0),(3,0),(3190447655333,0),(2537720872411,0),(3,0),(1190834029919,0),(41111721997,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1628086697113,0),(3,0),(5,0),(7,0),(3,0),(13,0),(7013149215301,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(4303585053077,0),(1506284430283,0),(3,0),(5,0),(13,0),(3,0),(9343096105313,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eL:safe 231395850335 229814323200 1 253 20:=Z 231395850335 229814323200 1 253 [(11,0),(3,0),(215,0),(7,0),(3,0),(11099943830861,0),(5,0),(3,0),(1665597945287,0),(3277100787253,0),(3,0),(5,0),(3380344119919,0),(3,0),(6882325036883,0),(6400044122881,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma wL:a0 231395850335 229814323200 1:=a3 (n:=116) (join lr (join eK eL)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma ls:safe 231395850335 229814323200 2 61 48:=Z 231395850335 229814323200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(972048562998643,0),(750368932837483,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eM:safe 231395850335 229814323200 2 157 48:=Z 231395850335 229814323200 2 157 [(4418512039747,0),(3,0),(7,0),(95,0),(3,0),(207843413022667,0),(13,0),(3,0),(499756427926627,0),(5,0),(3,0),(599699688126883,0),(650395771484083,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1104340273310107,0),(3,0),(95,0),(844206146632843,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1712511531515227,0),(3,0),(1806037006371907,0),(850135975570963,0),(3,0),(2031731726462827,0),(5,0),(3,0),(95,0),(2300579411015803,0),(3,0),(5,0),(13,0),(3,0),(215,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eN:safe 231395850335 229814323200 2 253 20:=Z 231395850335 229814323200 2 253 [(11,0),(3,0),(2612472187479067,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1493417137945723,0),(3,0),(5,0),(95,0),(3,0),(2645334891451723,0),(2979005802674707,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma wM:a0 231395850335 229814323200 2:=a3 (n:=116) (join ls (join eM eN)) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lv:safe 231395850335 229814323200 3 61 48:=Z 231395850335 229814323200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(83508561465910247,0),(1235,0),(3,0),(5,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma eO:safe 231395850335 229814323200 3 157 19:=Z 231395850335 229814323200 3 157 [(20999095285535071,0),(3,0),(7,0),(105313297756753249,0),(3,0),(114722234276177981,0),(13,0),(3,0),(170481696816628559,0),(5,0),(3,0),(110142498907364177,0),(65,0),(3,0),(5,0),(11,0),(3,0),(166947727398973733,0),(302002239234962779,0)] (by decide)
private lemma wN:a0 231395850335 229814323200 3:=a3 (n:=67) (join lv eO) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma lw:safe 231395850335 229814323200 4 61 4:=Z 231395850335 229814323200 4 61 [(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma wO:a0 231395850335 229814323200 4:=a3 (n:=4) lw (by decide)
private lemma wP:a0 231395850335 229814323200 5:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma wQ:a0 231395850335 229814323200 6:=a3 (n:=0) (by intro i hi;omega) (by decide)
private lemma uV:T 231395850335 229814323200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 ·exact wL
 ·exact wM
 ·exact wN
 ·exact wO
 ·exact wP
 ·exact wQ
private lemma r3:T 3921963565 3830238720 [59]:=I (C uV (C (fun _=>V 1842939416993 (by decide)) (C (fun _=>V 154964015953363 (by decide)) (C (fun _=>V 8858609691569993 (by decide)) (J (by decide))))))
private lemma r5:T 168644433295 164787315840 [59]:=I (C (fun _=>V 1460191853521 (by decide)) (C (fun _=>V 47799664182371 (by decide)) (C (fun _=>V 5902936567724281 (by decide)) (J (by decide)))))
private lemma r7:T 7251710631685 7085941632000 [59]:=I (C (fun _=>V 62204684226547 (by decide)) (C (fun _=>V 2641396269470633 (by decide)) (J (by decide))))
private lemma r9:T 311823557162455 304695577226880 [59]:=I (C (fun _=>V 1643103908852569 (by decide)) (J (by decide)))
private lemma Al:T 91208455 87050880 [43,59]:=I (C r3 (C r5 (C r7 (C r9 (C (I (J (by decide))) (J (by decide)))))))
private lemma rb:T 90205161995 88255083840 [59]:=I (C (fun _=>V 1012758241181 (by decide)) (C (fun _=>V 5338199025031 (by decide)) (C (fun _=>V 2316049274422181 (by decide)) (J (by decide)))))
private lemma rd:T 3878821965785 3796974402480 [59]:=I (C (fun _=>V 34092067323287 (by decide)) (C (fun _=>V 2435069107523029 (by decide)) (J (by decide))))
private lemma rf:T 166789344528755 163271905104000 [59]:=I (C (fun _=>V 146579975059589 (by decide)) (J (by decide)))
private lemma An:T 2097794465 2005797360 [43,59]:=I (C rb (C rd (C rf (C (I (J (by decide))) (J (by decide))))))
private lemma rh:T 2074718725885 2030026521600 [59]:=I (C (fun _=>V 7501591020907 (by decide)) (C (fun _=>V 1339015654678673 (by decide)) (J (by decide))))
private lemma rj:T 89212905213055 87337277395200 [59]:=I (C (fun _=>V 467282270682049 (by decide)) (J (by decide)))
private lemma Ap:T 48249272695 46136966400 [43,59]:=I (C rh (C rj (C (I (J (by decide))) (J (by decide)))))
private lemma rl:T 47718530695355 46690769590080 [59]:=I (C (fun _=>V 148193937439949 (by decide)) (J (by decide)))
private lemma Ar:T 1109733271985 1061153854320 [43,59]:=I (C rl (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide)))))
private lemma ro:T 1097526205993165 1073887860165120 [59]:=I (C (fun _=>V 845 (by decide)) (J (by decide)))
private lemma At:T 25523865255655 24406542276480 [43,59]:=I (C ro (C (I (J (by decide))) (J (by decide))))
private lemma Av:T 587048900880065 561350475986160 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ax:T 13502124720241495 12911060951308800 [43,59]:=I (J (by decide))
private lemma KA:T 3965585 3627120 [23,43,59]:=I (C Al (C An (C Ap (C Ar (C At (C Av (C Ax (J (by decide)))))))))
private lemma rq:T 74517307735 72784588800 [59]:=I (C (fun _=>V 79599736537 (by decide)) (C (fun _=>V 38048691079163 (by decide)) (C (fun _=>V 2003328397728577 (by decide)) (J (by decide)))))
private lemma ru:T 3204244232605 3131391513600 [59]:=I (C (fun _=>V 8090173230859 (by decide)) (C (fun _=>V 656816459198321 (by decide)) (J (by decide))))
private lemma rx:T 137782502002015 134651489280000 [59]:=I (C (fun _=>V 975207879191713 (by decide)) (J (by decide)))
private lemma Az:T 1732960645 1654195200 [43,59]:=I (C rq (C ru (C rx (C (I (J (by decide))) (J (by decide))))))
private lemma rz:T 1713898077905 1677078233600 [59]:=I (C (fun _=>V 7905335563919 (by decide)) (C (fun _=>V 1019501934197181 (by decide)) (J (by decide))))
private lemma rB:T 73697617349915 72152479459200 [59]:=I (C (fun _=>V 328330970847533 (by decide)) (J (by decide)))
private lemma AB:T 39858094835 38115414400 [43,59]:=I (C rz (C rB (C (I (J (by decide))) (J (by decide)))))
private lemma rD:T 39419655791815 38575832064000 [59]:=I (C (fun _=>V 233168951623753 (by decide)) (J (by decide)))
private lemma AD:T 916736181205 876723456000 [43,59]:=I (C rD (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide)))))
private lemma rG:T 906652083211745 887247170163200 [59]:=I (C (fun _=>V 9219097119268511 (by decide)) (J (by decide)))
private lemma AF:T 21084932167715 20164708412800 [43,59]:=I (C rG (C (I (J (by decide))) (J (by decide))))
private lemma AH:T 484953439857445 463788362419200 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma AJ:T 11153929116721235 10667132404566400 [43,59]:=I (J (by decide))
private lemma KC:T 75346115 68924800 [23,43,59]:=I (C Az (C AB (C AD (C AF (C AH (C AJ (J (by decide))))))))
private lemma rI:T 1415828846965 1382917240320 [59]:=I (C (fun _=>V 9844794968803 (by decide)) (C (fun _=>V 517213833884537 (by decide)) (J (by decide))))
private lemma rK:T 60880640419495 59496871271040 [59]:=I (C (fun _=>V 125630012894761 (by decide)) (J (by decide)))
private lemma AL:T 32926252255 31429937280 [43,59]:=I (C rI (C rK (C (I (J (by decide))) (J (by decide)))))
private lemma rM:T 32564063480195 31864718079040 [59]:=I (C (fun _=>V 51595972455701 (by decide)) (J (by decide)))
private lemma rO:T 1400254729648385 1370907075536880 [59]:=I (C (fun _=>V 4369428341179967 (by decide)) (J (by decide)))
private lemma AN:T 757303801865 724198138160 [43,59]:=I (C rM (C rO (C (I (J (by decide))) (J (by decide)))))
private lemma rQ:T 748973460044485 732946137369600 [59]:=I (C (fun _=>V 6927351701143987 (by decide)) (J (by decide)))
private lemma AP:T 17417987442895 16657866758400 [43,59]:=I (C rQ (C (I (J (by decide))) (J (by decide))))
private lemma AR:T 400613711186585 383132245023920 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma AT:T 9214115357291455 8812042945130880 [43,59]:=I (J (by decide))
private lemma KE:T 1431576185 1309580720 [23,43,59]:=I (C AL (C AN (C AP (C AR (C AT (J (by decide)))))))
private lemma rS:T 26900748092335 26275437619200 [59]:=I (C (fun _=>V 59973249068017 (by decide)) (J (by decide)))
private lemma rU:T 1156732167970405 1130440986662400 [59]:=I (C (fun _=>V 4665812634907219 (by decide)) (J (by decide)))
private lemma AV:T 625598792845 597169036800 [43,59]:=I (C rS (C rU (C (I (J (by decide))) (J (by decide)))))
private lemma rW:T 618717206123705 605429875142400 [59]:=I (C (fun _=>V 7033000711201079 (by decide)) (J (by decide)))
private lemma AX:T 14388772235435 13759769889600 [43,59]:=I (C rW (C (I (J (by decide))) (J (by decide))))
private lemma AZ:T 330941761415005 316499589504000 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma B1:T 7611660512545115 7279515440635200 [43,59]:=I (J (by decide))
private lemma KG:T 27199947515 24882043200 [23,43,59]:=I (C AV (C AX (C AZ (C B1 (J (by decide))))))
private lemma rY:T 511114213754365 499233324817920 [59]:=I (C (fun _=>V 3443785921074283 (by decide)) (J (by decide)))
private lemma B3:T 11886377064055 11346211927680 [43,59]:=I (C rY (C (I (J (by decide))) (J (by decide))))
private lemma B5:T 273386672473265 261435633166960 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma B7:T 6287893466885095 6013492321670400 [43,59]:=I (J (by decide))
private lemma KI:T 516799002785 472758830320 [23,43,59]:=I (C B3 (C B5 (C B7 (J (by decide)))))
private lemma B9:T 225841164217045 215578026854400 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Bb:T 5194346776992035 4967277035436800 [43,59]:=I (J (by decide))
private lemma KK:T 9819181052915 8982417785600 [23,43,59]:=I (C B9 (C Bb (J (by decide))))
private lemma Bd:T 4290982120123855 4095982510462080 [43,59]:=I (J (by decide))
private lemma KM:T 186564440005385 170665937935920 [23,43,59]:=I (C Bd (J (by decide)))
private lemma Bg:T 81528660282353245 77823667699008000 [43,59]:=I (J (by decide))
private lemma KO:T 3544724360102315 3242652820792000 [23,43,59]:=I (C Bg (J (by decide)))
private lemma HP:T 67349762841943985 61610403595057520 [23,43,59]:=I (J (by decide))
private lemma QK:T 10985 9520 [19,23,43,59]:=I (C Ky (C KA (C KC (C KE (C KG (C KI (C KK (C KM (C KO (C HP (J (by decide))))))))))))
private lemma s0:T 2683448755 2613895680 [59]:=I (C (fun _=>V 11218284229 (by decide)) (C (fun _=>V 1300598810879 (by decide)) (C (fun _=>V 75129474418189 (by decide)) (C (fun _=>V 4730541918864983 (by decide)) (J (by decide))))))
private lemma s2:T 115388296465 112456920960 [59]:=I (C (fun _=>V 841741882063 (by decide)) (C (fun _=>V 23219657149181 (by decide)) (C (fun _=>V 1174639369012903 (by decide)) (J (by decide)))))
private lemma s4:T 4961696747995 4835707008000 [59]:=I (C (fun _=>V 6439960801261 (by decide)) (C (fun _=>V 72677541452279 (by decide)) (J (by decide))))
private lemma s6:T 213352960163785 207935460750720 [59]:=I (C (fun _=>V 358991599041607 (by decide)) (J (by decide)))
private lemma Bi:T 62405785 59406720 [43,59]:=I (C s0 (C s2 (C s4 (C s6 (C (I (J (by decide))) (J (by decide)))))))
private lemma s8:T 61719321365 60228512960 [59]:=I (C (fun _=>V 223009827203 (by decide)) (C (fun _=>V 5677101583961 (by decide)) (C (fun _=>V 612676956581243 (by decide)) (J (by decide)))))
private lemma sa:T 2653930818695 2591194887120 [59]:=I (C (fun _=>V 17120270596361 (by decide)) (C (fun _=>V 1641605717848603 (by decide)) (J (by decide))))
private lemma sd:T 114119025203885 111422748976000 [59]:=I (C (fun _=>V 566057718231707 (by decide)) (J (by decide)))
private lemma Bk:T 1435333055 1368829840 [43,59]:=I (C s8 (C sa (C sd (C (I (J (by decide))) (J (by decide))))))
private lemma sf:T 1419544391395 1385364710400 [59]:=I (C (fun _=>V 14531364001141 (by decide)) (C (fun _=>V 788345056914959 (by decide)) (J (by decide))))
private lemma sh:T 61040408829985 59602168108800 [59]:=I (C (fun _=>V 177125705969887 (by decide)) (J (by decide)))
private lemma Bm:T 33012660265 31485561600 [43,59]:=I (C sf (C sh (C (I (J (by decide))) (J (by decide)))))
private lemma sj:T 32649521002085 31863497251520 [59]:=I (C (fun _=>V 309916117922387 (by decide)) (J (by decide)))
private lemma sl:T 1403929403089655 1370854552207440 [59]:=I (C (fun _=>V 9151761604015289 (by decide)) (J (by decide)))
private lemma Bo:T 759291186095 724170392080 [43,59]:=I (C sj (C sl (C (I (J (by decide))) (J (by decide)))))
private lemma so:T 750938983047955 732860545697280 [59]:=I (C (fun _=>V 845 (by decide)) (J (by decide)))
private lemma Bq:T 17463697280185 16655921493120 [43,59]:=I (C so (C (I (J (by decide))) (J (by decide))))
private lemma Bs:T 401665037444255 383086196817040 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Bu:T 9238295861217865 8810982529267200 [43,59]:=I (J (by decide))
private lemma KQ:T 2713295 2475280 [23,43,59]:=I (C Bi (C Bk (C Bm (C Bo (C Bq (C Bs (C Bu (J (by decide)))))))))
private lemma st:T 50985526345 49794712704 [59]:=I (C (fun _=>V 34268418247 (by decide)) (C (fun _=>V 77500565286245 (by decide)) (C (fun _=>V 859024119316831 (by decide)) (J (by decide)))))
private lemma sw:T 2192377632835 2142304344288 [59]:=I (C (fun _=>V 23489794588885 (by decide)) (C (fun _=>V 3679424585873519 (by decide)) (J (by decide))))
private lemma sy:T 94272238211905 92120218502400 [59]:=I (C (fun _=>V 766620348446719 (by decide)) (J (by decide)))
private lemma Bw:T 1185709915 1131698016 [43,59]:=I (C st (C sw (C sy (C (I (J (by decide))) (J (by decide))))))
private lemma sB:T 1172667105935 1147353171888 [59]:=I (C (fun _=>V 1173830667281 (by decide)) (C (fun _=>V 2611162354684963 (by decide)) (J (by decide))))
private lemma sD:T 50424685555205 49362262599636 [59]:=I (C (fun _=>V 136079612774195 (by decide)) (J (by decide)))
private lemma By:T 27271328045 26076208452 [43,59]:=I (C sB (C sD (C (I (J (by decide))) (J (by decide)))))
private lemma sF:T 26971343436505 26391197733120 [59]:=I (C (fun _=>V 214388046975319 (by decide)) (J (by decide)))
private lemma sH:T 1159767767769715 1135421302472640 [59]:=I (C (fun _=>V 749016681369733 (by decide)) (J (by decide)))
private lemma BA:T 627240545035 599799948480 [43,59]:=I (C sF (C sH (C (I (J (by decide))) (J (by decide)))))
private lemma sJ:T 620340899039615 606999622641456 [59]:=I (C (fun _=>V 4272603796962113 (by decide)) (J (by decide)))
private lemma BC:T 14426532535805 13795445969124 [43,59]:=I (C sJ (C (I (J (by decide))) (J (by decide))))
private lemma BE:T 331810248323515 317295304443936 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma BG:T 7631635711440845 7297792049364612 [43,59]:=I (J (by decide))
private lemma KS:T 51552605 47154084 [23,43,59]:=I (C Bw (C By (C BA (C BC (C BE (C BG (J (by decide))))))))
private lemma sL:T 968725000555 946230236160 [59]:=I (C (fun _=>V 4359140184829 (by decide)) (C (fun _=>V 132661588958759 (by decide)) (J (by decide))))
private lemma sN:T 41655175023865 40709405387520 [59]:=I (C (fun _=>V 12110297356663 (by decide)) (J (by decide)))
private lemma BI:T 22528488385 21505232640 [43,59]:=I (C sL (C sN (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))))
private lemma sQ:T 22280675012765 21802721691520 [59]:=I (C (fun _=>V 17694787203083 (by decide)) (C (fun _=>V 3062584557635441 (by decide)) (J (by decide))))
private lemma sS:T 958069025548895 938012549137440 [59]:=I (C (fun _=>V 5333458640432801 (by decide)) (J (by decide)))
private lemma BK:T 518155232855 495516402080 [43,59]:=I (C sQ (C sS (C (I (J (by decide))) (J (by decide)))))
private lemma sU:T 512455525293595 501502025164800 [59]:=I (C (fun _=>V 3535782649755181 (by decide)) (J (by decide)))
private lemma BM:T 11917570355665 11397773299200 [43,59]:=I (C sU (C (I (J (by decide))) (J (by decide))))
private lemma BO:T 274104118180295 262149681932960 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma BQ:T 6304394718146785 6029443580509440 [43,59]:=I (J (by decide))
private lemma KU:T 979499495 896051360 [23,43,59]:=I (C BI (C BK (C BM (C BO (C BQ (J (by decide)))))))
private lemma sW:T 18405775010545 17978505181824 [59]:=I (C (fun _=>V 69837360330415 (by decide)) (C (fun _=>V 42996321745765277 (by decide)) (J (by decide))))
private lemma sY:T 791448325453435 773484325208928 [59]:=I (C (fun _=>V 7216554093176077 (by decide)) (J (by decide)))
private lemma BS:T 428041279315 408602390496 [43,59]:=I (C sW (C sY (C (I (J (by decide))) (J (by decide)))))
private lemma t0:T 423332825242535 414254723564528 [59]:=I (C (fun _=>V 45246810441257 (by decide)) (J (by decide)))
private lemma BU:T 9844949424245 9414880081012 [43,59]:=I (C t0 (C (I (J (by decide))) (J (by decide))))
private lemma BW:T 226433836757635 216559266962880 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma BY:T 5207978245425605 4980880165245844 [43,59]:=I (J (by decide))
private lemma KW:T 18610490405 17025099604 [23,43,59]:=I (C BS (C BU (C BW (C BY (J (by decide))))))
private lemma t2:T 349709725200355 341591729149440 [59]:=I (C (fun _=>V 1486456290821749 (by decide)) (J (by decide)))
private lemma C0:T 8132784306985 7763448389760 [43,59]:=I (C t2 (C (I (J (by decide))) (J (by decide))))
private lemma C2:T 187054039060655 178882789980720 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma C4:T 4302242898395065 4114627646572800 [43,59]:=I (J (by decide))
private lemma KY:T 353599317695 323477016240 [23,43,59]:=I (C C0 (C C2 (C C4 (J (by decide)))))
private lemma C7:T 154522901832715 147505522375776 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma C9:T 3554026742152445 3398773078075172 [43,59]:=I (J (by decide))
private lemma Cb:T 81742615069506235 78177926859161280 [43,59]:=I (J (by decide))
private lemma L0:T 6718387036205 6146063432324 [23,43,59]:=I (C C7 (C C9 (C Cb (J (by decide)))))
private lemma Cd:T 2935935134821585 2802604928110080 [43,59]:=I (J (by decide))
private lemma Cf:T 67526508100896455 64576688551869760 [43,59]:=I (J (by decide))
private lemma L2:T 127649353687895 116775205337920 [23,43,59]:=I (C Cd (C Cf (J (by decide))))
private lemma Ch:T 55782767561610115 53249493637061856 [43,59]:=I (J (by decide))
private lemma L4:T 2425337720070005 2218728901544244 [23,43,59]:=I (C Ch (J (by decide)))
private lemma L6:T 46081416681330095 42155849129464400 [23,43,59]:=I (J (by decide))
private lemma QN:T 142805 123764 [19,23,43,59]:=I (C KQ (C KS (C KU (C KW (C KY (C L0 (C L2 (C L4 (C L6 (J (by decide)))))))))))
private lemma t4:T 34884833815 33980728320 [59]:=I (C (fun _=>V 122728672153 (by decide)) (C (fun _=>V 9687278851643 (by decide)) (C (fun _=>V 852258138373633 (by decide)) (J (by decide)))))
private lemma t6:T 1500047854045 1461943607040 [59]:=I (C (fun _=>V 6411633884491 (by decide)) (C (fun _=>V 838867842918449 (by decide)) (J (by decide))))
private lemma t8:T 64502057723935 62864347392000 [59]:=I (C (fun _=>V 631800127584097 (by decide)) (J (by decide)))
private lemma Cj:T 811275205 772289280 [43,59]:=I (C t4 (C t6 (C t8 (C (I (J (by decide))) (J (by decide))))))
private lemma ta:T 802351177745 782972615040 [59]:=I (C (fun _=>V 504704993231 (by decide)) (C (fun _=>V 45020190181117 (by decide)) (J (by decide))))
private lemma tc:T 34501100643035 33685617278880 [59]:=I (C (fun _=>V 182417871298157 (by decide)) (J (by decide)))
private lemma te:T 1483547327650505 1448499337824000 [59]:=I (C (fun _=>V 7673687476378439 (by decide)) (J (by decide)))
private lemma Cl:T 18659329715 17794832160 [43,59]:=I (C ta (C tc (C te (C (I (J (by decide))) (J (by decide))))))
private lemma tg:T 18454077088135 18009786009600 [59]:=I (C (fun _=>V 131592368904457 (by decide)) (C (fun _=>V 408579991608203 (by decide)) (J (by decide))))
private lemma ti:T 793525314789805 774830111731200 [59]:=I (C (fun _=>V 5540783918169499 (by decide)) (J (by decide)))
private lemma Cn:T 429164583445 409313318400 [43,59]:=I (C tg (C ti (C (I (J (by decide))) (J (by decide)))))
private lemma tk:T 424443773027105 414226494084480 [59]:=I (C (fun _=>V 311180822615519 (by decide)) (J (by decide)))
private lemma Cp:T 9870785419235 9414238501920 [43,59]:=I (C tk (C (I (J (by decide))) (J (by decide))))
private lemma Cr:T 227028064642405 216527517722880 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ct:T 5221645486775315 4980132939804960 [43,59]:=I (J (by decide))
private lemma L8:T 35272835 32178720 [23,43,59]:=I (C Cj (C Cl (C Cn (C Cp (C Cr (C Ct (J (by decide))))))))
private lemma tm:T 662811842485 647332874496 [59]:=I (C (fun _=>V 6493201594147 (by decide)) (C (fun _=>V 472630137415481 (by decide)) (J (by decide))))
private lemma tp:T 28500909226855 27850025714112 [59]:=I (C (fun _=>V 71064747235561 (by decide)) (J (by decide)))
private lemma ts:T 1225539096754765 1197565817817600 [59]:=I (C (fun _=>V 1375241022619963 (by decide)) (J (by decide)))
private lemma Cv:T 15414228895 14712110784 [43,59]:=I (C tm (C tp (C ts (C (I (J (by decide))) (J (by decide))))))
private lemma tu:T 15244672377155 14915628316512 [59]:=I (C (fun _=>V 106444904530133 (by decide)) (C (fun _=>V 23291420134489519 (by decide)) (J (by decide))))
private lemma tw:T 655520912217665 641711009162664 [59]:=I (C (fun _=>V 2057331885705503 (by decide)) (J (by decide)))
private lemma Cx:T 354527264585 338991552648 [43,59]:=I (C tu (C tw (C (I (J (by decide))) (J (by decide)))))
private lemma ty:T 350627464674565 343086423482880 [59]:=I (C (fun _=>V 650159639737843 (by decide)) (J (by decide)))
private lemma Cz:T 8154127085455 7797418715520 [43,59]:=I (C ty (C (I (J (by decide))) (J (by decide))))
private lemma CB:T 187544922965465 179341243461576 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma CD:T 4313533228205695 4124849212620864 [43,59]:=I (J (by decide))
private lemma La:T 670183865 613004616 [23,43,59]:=I (C Cv (C Cx (C Cz (C CB (C CD (J (by decide)))))))
private lemma tA:T 12593425007215 12301023651840 [59]:=I (C (fun _=>V 96537612407473 (by decide)) (C (fun _=>V 3298685854879235 (by decide)) (J (by decide))))
private lemma tC:T 541517275310245 529223585748480 [59]:=I (C (fun _=>V 5267291234881171 (by decide)) (J (by decide)))
private lemma CG:T 292870349005 279568719360 [43,59]:=I (C tA (C tC (C (I (J (by decide))) (J (by decide)))))
private lemma tE:T 289648775165945 283436086644480 [59]:=I (C (fun _=>V 2106870091287671 (by decide)) (J (by decide)))
private lemma CI:T 6736018027115 6441729241920 [43,59]:=I (C tE (C (I (J (by decide))) (J (by decide))))
private lemma CK:T 154928414623645 148171421260800 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma CM:T 3563353536343835 3407954337695040 [43,59]:=I (J (by decide))
private lemma CO:T 81957131335908205 78382961415682560 [43,59]:=I (J (by decide))
private lemma Lc:T 12733493435 11648696640 [23,43,59]:=I (C CG (C CI (C CK (C CM (C CO (J (by decide)))))))
private lemma tG:T 239275075137085 233721148421376 [59]:=I (C (fun _=>V 1965209163245227 (by decide)) (J (by decide)))
private lemma CQ:T 5564536631095 5311844282304 [43,59]:=I (C tG (C (I (J (by decide))) (J (by decide))))
private lemma CS:T 127984342515185 122393745338088 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma CU:T 2943639877849255 2815277469621120 [43,59]:=I (J (by decide))
private lemma CW:T 67703717190532865 64751603128130856 [43,59]:=I (J (by decide))
private lemma Le:T 241936375265 221326845096 [23,43,59]:=I (C CQ (C CS (C CU (C CW (J (by decide))))))
private lemma CY:T 105726195990805 100925079978240 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma D0:T 2431702507788515 2325482051165280 [43,59]:=I (J (by decide))
private lemma D2:T 55929157679135845 53490292388467200 [43,59]:=I (J (by decide))
private lemma Lg:T 4596791130035 4205211665760 [23,43,59]:=I (C CY (C D0 (C D2 (J (by decide)))))
private lemma D4:T 2008797723825295 1917576558201024 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma D6:T 46202347647981785 44184159861881928 [43,59]:=I (J (by decide))
private lemma Li:T 87339031470665 79899023258376 [23,43,59]:=I (C D4 (C D6 (J (by decide))))
private lemma D8:T 38167156752680605 36433954644433920 [43,59]:=I (J (by decide))
private lemma Lk:T 1659441597942635 1518081443518080 [23,43,59]:=I (C D8 (J (by decide)))
private lemma Lm:T 31529390360910065 28843547428452456 [23,43,59]:=I (J (by decide))
private lemma QP:T 1856465 1608936 [19,23,43,59]:=I (C L8 (C La (C Lc (C Le (C Lg (C Li (C Lk (C Lm (J (by decide))))))))))
private lemma tI:T 453502839595 441749552640 [59]:=I (C (fun _=>V 2278328423101 (by decide)) (C (fun _=>V 170494044810599 (by decide)) (J (by decide))))
private lemma tK:T 19500622102585 19005270526080 [59]:=I (C (fun _=>V 68598879553207 (by decide)) (C (fun _=>V 10640764105894325 (by decide)) (J (by decide))))
private lemma tM:T 838526750411155 817236672384000 [59]:=I (C (fun _=>V 2272149732162469 (by decide)) (J (by decide)))
private lemma Da:T 10546577665 10039762560 [43,59]:=I (C tI (C tK (C tM (C (I (J (by decide))) (J (by decide))))))
private lemma tO:T 10430565310685 10178645942080 [59]:=I (C (fun _=>V 5313623128907 (by decide)) (C (fun _=>V 4057988411613041 (by decide)) (J (by decide))))
private lemma tQ:T 448514308359455 437913108371760 [59]:=I (C (fun _=>V 3813952458514529 (by decide)) (J (by decide)))
private lemma Dc:T 242571286295 231332862320 [43,59]:=I (C tO (C tQ (C (I (J (by decide))) (J (by decide)))))
private lemma tS:T 239903002145755 234127262899200 [59]:=I (C (fun _=>V 974836175978989 (by decide)) (J (by decide)))
private lemma De:T 5579139584785 5321074156800 [43,59]:=I (C tS (C (I (J (by decide))) (J (by decide))))
private lemma Dg:T 128320210450055 122385123929840 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Di:T 2951364840351265 2814858268709760 [43,59]:=I (J (by decide))
private lemma Dk:T 67881391328079095 64741740598647920 [43,59]:=I (J (by decide))
private lemma Lo:T 458546855 418323440 [23,43,59]:=I (C Da (C Dc (C De (C Dg (C Di (C Dk (J (by decide))))))))
private lemma tU:T 8616553952305 8415328977792 [59]:=I (C (fun _=>V 42304669301743 (by decide)) (C (fun _=>V 1124520028564829 (by decide)) (J (by decide))))
private lemma tW:T 370511819949115 362050403521824 [59]:=I (C (fun _=>V 3824870175962317 (by decide)) (J (by decide)))
private lemma Dm:T 200384975635 191257476768 [43,59]:=I (C tU (C tW (C (I (J (by decide))) (J (by decide)))))
private lemma tY:T 198180740903015 193903205196624 [59]:=I (C (fun _=>V 528712104231401 (by decide)) (J (by decide)))
private lemma Do:T 4608854439605 4406891027196 [43,59]:=I (C tY (C (I (J (by decide))) (J (by decide))))
private lemma Dq:T 106003652110915 101366462687040 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ds:T 2438083998551045 2331436610863452 [43,59]:=I (J (by decide))
private lemma Du:T 56075931966674035 53623050018920928 [43,59]:=I (J (by decide))
private lemma Lq:T 8712390245 7969061532 [23,43,59]:=I (C Dm (C Do (C Dq (C Ds (C Du (J (by decide)))))))
private lemma u0:T 163714525093795 159913338055680 [59]:=I (C (fun _=>V 1909524430020661 (by decide)) (J (by decide)))
private lemma Dw:T 3807314537065 3634394046720 [43,59]:=I (C u0 (C (I (J (by decide))) (J (by decide))))
private lemma Dy:T 87568234352495 83742496159840 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DA:T 2014069390107385 1926228844761600 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DC:T 46323595972469855 44303414862602080 [43,59]:=I (J (by decide))
private lemma Ls:T 165535414655 151433085280 [23,43,59]:=I (C Dw (C Dy (C DA (C DC (J (by decide))))))
private lemma DE:T 72338976204235 69053988875808 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DG:T 1663796452697405 1591118993680076 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DI:T 38267318412040315 36598614104178240 [43,59]:=I (J (by decide))
private lemma Lu:T 3145172878445 2877249536492 [23,43,59]:=I (C DE (C DG (C DI (J (by decide)))))
private lemma DK:T 1374440547880465 1312026290628480 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DM:T 31612132601250695 30231272446564560 [43,59]:=I (J (by decide))
private lemma Lw:T 59758284690455 54667762109520 [23,43,59]:=I (C DK (C DM (J (by decide))))
private lemma DO:T 26114370409728835 24928500023929248 [43,59]:=I (J (by decide))
private lemma Ly:T 1135407409118645 1038687500997052 [23,43,59]:=I (C DO (J (by decide)))
private lemma LA:T 21572740773254255 19735062539860160 [23,43,59]:=I (J (by decide))
private lemma QR:T 24134045 20916172 [19,23,43,59]:=I (C Lo (C Lq (C Ls (C Lu (C Lw (C Ly (C LA (J (by decide)))))))))
private lemma u2:T 5895536914735 5742744268800 [59]:=I (C (fun _=>V 36448189524337 (by decide)) (C (fun _=>V 616493021625923 (by decide)) (J (by decide))))
private lemma u4:T 253508087333605 247068520473600 [59]:=I (C (fun _=>V 1355431095464659 (by decide)) (J (by decide)))
private lemma DQ:T 137105509645 130516915200 [43,59]:=I (C u2 (C u4 (C (I (J (by decide))) (J (by decide)))))
private lemma u6:T 135597349038905 132322399193600 [59]:=I (C (fun _=>V 898950917025719 (by decide)) (J (by decide)))
private lemma DS:T 3153426721835 3007327254400 [43,59]:=I (C u6 (C (I (J (by decide))) (J (by decide))))
private lemma DU:T 72528814602205 69173965056000 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DW:T 1668162735850715 1591006634492800 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma DY:T 38367742924566445 36593158031539200 [43,59]:=I (J (by decide))
private lemma LC:T 5961109115 5438204800 [23,43,59]:=I (C DQ (C DS (C DU (C DW (C DY (J (by decide)))))))
private lemma u8:T 112015201379965 109399278320640 [59]:=I (C (fun _=>V 1022373757360363 (by decide)) (J (by decide)))
private lemma E0:T 2605004683255 2486347234560 [43,59]:=I (C u8 (C (I (J (by decide))) (J (by decide))))
private lemma E2:T 59915107714865 57289584196320 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma E4:T 1378047477441895 1317764034316800 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma E6:T 31695091981163585 30308676387087840 [43,59]:=I (J (by decide))
private lemma LE9:T 113261073185 103597801440 [23,43,59]:=I (C E0 (C E2 (C E4 (C E6 (J (by decide))))))
private lemma E8:T 49495088981845 47247123302400 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ea:T 1138387046582435 1088652466092800 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ec:T 26182902071396005 25040975350272000 [43,59]:=I (J (by decide))
private lemma LG:T 2151960390515 1968630137600 [23,43,59]:=I (C E8 (C Ea (C Ec (J (by decide)))))
private lemma Ee:T 940406690655055 897701868591360 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Eg:T 21629353885066265 20684547222125920 [43,59]:=I (J (by decide))
private lemma LI:T 40887247419785 37404244524640 [23,43,59]:=I (C Ee (C Eg (J (by decide))))
private lemma Ei:T 17867727122446045 17056342029081600 [43,59]:=I (J (by decide))
private lemma LK:T 776857700975915 710680917878400 [23,43,59]:=I (C Ei (J (by decide)))
private lemma LM:T 14760296318542385 13502937711599840 [23,43,59]:=I (J (by decide))
private lemma QT:T 313742585 271910240 [19,23,43,59]:=I (C LC (C LE9 (C LG (C LI (C LK (C LM (J (by decide))))))))
private lemma ua:T 76641979891555 74655675578880 [59]:=I (C (fun _=>V 546674356646389 (by decide)) (J (by decide)))
private lemma Ek:T 1782371625385 1696719899520 [43,59]:=I (C ua (C (I (J (by decide))) (J (by decide))))
private lemma Em:T 40994547383855 39095254351440 [43,59]:=I (C (I (J (by decide))) (C (I (J (by decide))) (J (by decide))))
private lemma Eo:T 942874589828665 899261546745600 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Eq9:T 21686115566059295 20683086271811280 [43,59]:=I (J (by decide))
private lemma LO:T 77494418495 70696662480 [23,43,59]:=I (C Ek (C Em (C Eo (C Eq9 (J (by decide))))))
private lemma ud:T 1456197617939545 1422190619777664 [59]:=I (C (fun _=>V 4915968612718807 (by decide)) (J (by decide)))
private lemma Es:T 33865060882315 32322514085856 [43,59]:=I (C ud (C (I (J (by decide))) (J (by decide))))
private lemma Eu:T 778896400293245 744764595394932 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma Ew:T 17914617206744635 17130932465503680 [43,59]:=I (J (by decide))
private lemma LQ:T 1472393951405 1346771420244 [23,43,59]:=I (C Es (C Eu (C Ew (J (by decide)))))
private lemma Ey:T 643436156763985 614212603626240 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma EA:T 14799031605571655 14152482075221280 [43,59]:=I (J (by decide))
private lemma LS:T 27975485076695 25592191817760 [23,43,59]:=I (C Ey (C EA (J (by decide))))
private lemma EC:T 12225286978515715 11670124304893536 [43,59]:=I (J (by decide))
private lemma LU:T 531534216457205 486255179370564 [23,43,59]:=I (C EC (J (by decide)))
private lemma LW:T 10099150112686895 9238851942873840 [23,43,59]:=I (J (by decide))
private lemma QV:T 4078653605 3534833124 [19,23,43,59]:=I (C LO (C LQ (C LS (C LU (C LW (J (by decide)))))))
private lemma uf:T 996345738590215 970523782609920 [59]:=I (C (fun _=>V 4983767230666633 (by decide)) (J (by decide)))
private lemma EE:T 23170831130005 22057358695680 [43,59]:=I (C uf (C (I (J (by decide))) (J (by decide))))
private lemma EG:T 532929115990115 508238306612960 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma EI:T 12257369667772645 11690400108710400 [43,59]:=I (J (by decide))
private lemma LY:T 1007427440435 919056612320 [23,43,59]:=I (C EE (C EG (C EI (J (by decide)))))
private lemma EK:T 440245791470095 420192683152704 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma EM:T 10125653203812185 9681939740976888 [43,59]:=I (J (by decide))
private lemma M0:T 19141121368265 17508028464696 [23,43,59]:=I (C EK (C EM (J (by decide))))
private lemma EO:T 8364670037931805 7984763847836160 [43,59]:=I (J (by decide))
private lemma M2:T 363681305997035 332698493659840 [23,43,59]:=I (C EO (J (by decide)))
private lemma M4:T 6909944813943665 6321317332367576 [23,43,59]:=I (J (by decide))
private lemma QX:T 53022496865 45952830616 [19,23,43,59]:=I (C LY (C M0 (C M2 (C M4 (J (by decide))))))
private lemma uh:T 301220804690065 286745663045760 [43,59]:=I (C (I (J (by decide))) (J (by decide)))
private lemma uj:T 6928078507871495 6607097986012720 [43,59]:=I (J (by decide))
private lemma ER:T 13096556725655 11947735960240 [23,43,59]:=I (C uh (C uj (J (by decide))))
private lemma um:T 5723195289111235 5462504881021728 [43,59]:=I (J (by decide))
private lemma ET:T 248834577787445 227604370042572 [23,43,59]:=I (C um (J (by decide)))
private lemma EV:T 4727856977961455 4325080417606880 [23,43,59]:=I (J (by decide))
private lemma M8:T 689292459245 597386798012 [19,23,43,59]:=I (C ER (C ET (C EV (J (by decide)))))
private lemma ur:T 3915870460970845 3727693619596800 [43,59]:=I (J (by decide))
private lemma EY:T 170255237433515 155320567483200 [23,43,59]:=I (C ur (J (by decide)))
private lemma uv:T 74401538758446055 71012563453319040 [43,59]:=I (J (by decide))
private lemma F0:T 3234849511236785 2958856810554960 [23,43,59]:=I (C uv (J (by decide)))
private lemma F2:T 61462140713498915 56226045428918400 [23,43,59]:=I (J (by decide))
private lemma Ma:T 8960801970185 7766028374160 [19,23,43,59]:=I (C EY (C F0 (C F2 (J (by decide)))))
private lemma uy:T 50906315992620985 48460017054760320 [43,59]:=I (J (by decide))
private lemma F4:T 2213318086635695 2019167377281680 [23,43,59]:=I (C uy (J (by decide)))
private lemma F6:T 42053043646078205 38465138537216004 [23,43,59]:=I (J (by decide))
private lemma Mc:T 116490425612405 100958368864084 [19,23,43,59]:=I (C F4 (C F6 (J (by decide))))
private lemma F8:T 28773135126264035 26249175904661920 [23,43,59]:=I (J (by decide))
private lemma Me:T 1514375532961265 1312458795233096 [19,23,43,59]:=I (C F8 (J (by decide)))
private lemma Mg:T 19686881928496445 17061964338030252 [19,23,43,59]:=I (J (by decide))
private lemma S9:T 5 4 [13,19,23,43,59]:=I (C QC (C QG (C QK (C QN (C QP (C QR (C QT (C QV (C QX (C M8 (C Ma (C Mc (C Me (C Mg (J (by decide))))))))))))))))
private def ay:List ℕ:=[1,3,5,13,15,19,23,39,43,57,59,65,69,95,115,129,177,195,215,247,285,295,299,345,437,559,645,741,767,817,885,897,989,1121,1235,1311,1357,1495,1677,2185,2301,2451,2537,2795,2967,3363,3705,3835,4071,4085,4485,4945,5605,5681,6555,6785,7611,8385,10621,11505,12255,12685,12857,14573,14835,16815,17043,17641,18791,20355,25783,28405,31863,32981,38055,38571,43719,48203,52923,53105,56373,58351,64285,72865,77349,85215,88205,93955,98943,128915,144609,159315,164905,175053,192855,218595,241015,244283,264615,281865,291755,335179,386745,494715,626639,723045,732849,758563,875265,1005537,1108669,1221415,1675895,1879917,2275689,3133195,3326007,3664245,3792815,5027685,5543345,9399585,11378445,14412697,16630035,43238091,72063485]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma Qq:ae 216190455 39 31 209588745 0 0 ay:=by decide
set_option maxHeartbeats 1300000 in
private lemma R0 (p q:ℕ) (P:p.Prime) (Q:q.Prime)
  (hp:61≤p) (hq:p+2≤q)
  (d e f g h a b:ℕ) (hd:0<d) (he:0<e) (hf:0<f) (hg:0<g) (hh:0<h)
  (ha:0<a) (hb:0<b):
  let n:=15*13^d*19^e*23^f*43^g*59^h*p^a*q^b
  n<10^21->n.Weird->(∀z∈n.properDivisors,z.Deficient)->False:=by
 intro n top hw a1
 let N:=5*13^d*19^e*23^f*43^g*59^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 59 h
 let m:=p^a*q^b
 have em:n=3*N*m:=by unfold n N m;ring
 rw [em] at top hw a1
 have vl:216190455≤3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
   (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 59))
 have pm:p≤q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:61^2≤ m:=by rw [sq];exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a≤6:=by
  by_contra! high
  have low:61^8≤ m:=by
   rw [show 61^8=61^7*61 by decide]
   exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
  exact (by decide:(10:ℕ)^21≤216190455*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have aa {x:ℕ} (X:x.Prime) (lo:61≤x):(3*N).Coprime x:=by
  have sm {i:ℕ} (l:0< i) (u:i<61):i.Coprime x:=
   (X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd l h;omega)).symm
  exact (sm (i:=3) (by decide) (by decide)).mul_left
   ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
    ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N)=6*D:=by
  have base:sig 15=24:=by decide
  rw [show 3*N=15*13^d*19^e*23^f*43^g*59^h by unfold N;ring]
  unfold D
  rw [a7 (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (59^h) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right;exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
   a7 (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right;exact (by decide)),base,
   a8 (by norm_num:Nat.Prime 13),
   a8 (by norm_num:Nat.Prime 19),
   a8 (by norm_num:Nat.Prime 23),
   a8 (by norm_num:Nat.Prime 43),
   a8 (by norm_num:Nat.Prime 59)]
  ring
 have sys:sig (3*N*m)=6*D*(geomSum p a*geomSum q b):=by
  have cm:(3*N).Coprime m:=((aa P hp).pow_right _).mul_right ((aa Q (by omega)).pow_right _)
  rw [a7 cm,sv]
  unfold m
  rw [a7 ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),a8 P,a8 Q]
 have dt:D<N:=by
  have lo:1<p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
  have s:=ag hw.1.pos lo (show 3*N*p^a∣3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) a1
  rw [sv] at s
  clear* -s;omega
 have df:D*geomSum p a<N*p^a:=by
  have lo:1<q^b:=by omega
  have ss:=ag hw.1.pos lo (show 3*N*p^a*q^b∣3*N*m by rw [mul_assoc]) a1
  rw [a7 ((aa P hp).pow_right _),sv,a8 P] at ss
  nlinarith only [ss]
 have cert:T N D []:=S9 d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*61^2<10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨bz,da⟩:=cert lim dt
 have ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b):=by
  have a2:2*(3*N*m)<sig (3*N*m):=by
   have up:3*N*m<wt (3*N*m).properDivisors:=hw.1
   unfold sig;rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
   unfold wt at up;clear* -up;omega
  rw [sys] at a2
  unfold m at a2
  nlinarith only [a2]
 have le:=M6 bz hp (by omega:p<q) ha hb dt df top ab 216190455 vl (by decide)
 have mult:12∣sig (3*N*m):=by
  rw [sys]
  have x:2∣D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m)≠2*(3*N*m)+30:=by
  intro eq
  rw [sys] at eq
  unfold m at eq top
  refine da a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (au hb Q.one_lt)
  ·intro u lu
   have t:=Nat.mul_le_mul (af lu a) (af (show u+1≤q by omega) b)
   convert t using 1<;>ring
  ·convert top using 1<;>ring
  ·nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*59^(h-1)*m
 have en:3*N*m=216190455*M:=by
  unfold N M
  conv_lhs=>rw [<-Nat.sub_add_cancel hd,<-Nat.sub_add_cancel he,<-Nat.sub_add_cancel hf,<-Nat.sub_add_cancel hg,<-Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
  ring
 rw [en] at hw a1 top mult ne
 have small:M<3000000*3000000:=by clear* -top;omega
 have dm:m≤M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p≤3000000:=by
  have lc:p*p≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
  by_contra! high
  exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=ac
  (ac (ac (ac (ac (a9 (by norm_num:Nat.Prime 13) (by omega) _)
   (a9 (by norm_num:Nat.Prime 19) (by omega) _)) (a9 (by norm_num:Nat.Prime 23) (by omega) _))
   (a9 (by norm_num:Nat.Prime 43) (by omega) _)) (a9 (by norm_num:Nat.Prime 59) (by omega) _))
  (ac (a9 P (by omega) _) (a9 Q le _))
 have dp:p∣M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5<x):x.Coprime 5:=
  X.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd (by decide:0<5) h;omega)
 have co:(43238091*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
  (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
   (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
   (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:216190455*M=43238091*M*5:=by ring
 rw [rel] at ne mult
 refine ar rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
  ay Qq start (by decide) initial (by decide) (by decide) ?_ hw a1
 intro E pos h6 lo hE
 have d3:Odd (43238091*M):=(show Odd 43238091 by decide).mul
  (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
   (show Odd 43 by decide).pow).mul (show Odd 59 by decide).pow).mul
   ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have bb:E<50:=by omega
 rcases aw pos h6 bb hE d3 mult ne with rfl|rfl|rfl
 ·exact ⟨{1,5},by decide,by decide⟩
 ·exact ⟨{5,13},by decide,by decide⟩
 ·exact ⟨{3,39},by decide,by decide⟩
private lemma Qo:
 let a1:=fun (slots:List (ℕ×ℕ×Bool)) (next remaining bound:ℕ)=>
  ∀xs ys:List (ℕ×ℕ),List.Forall₂ (fun s x=>
    x.1.Prime/\s.1=x.1/\s.2.1≤x.2/\(s.2.2=true->s.2.1=x.2)) slots xs/\
   (ys.foldr (fun x aa a2=>
    a2≤x.1/\2<x.1/\x.1.Prime/\Odd x.1/\0<x.2/\aa (x.1+2))
    (fun _:ℕ=>True) next)/\ys.length=remaining->
   ((∀x∈xs++ys,x.1.Prime)/\(xs++ys).Pairwise (fun x y=>x.1<y.1))->
   let n:=((xs++ys).map fun (p,e)=>p^e).prod
   n<bound->n.Weird->(∀d∈n.properDivisors,d.Deficient)->False
 a1 [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(59,1,false)] 61 2 (10^21):=by
 intro a1 xs ys h _
 rcases h with ⟨df,ht,cp⟩
 obtain ⟨⟨p0,e0⟩, _,⟨_,rfl,h6,g0⟩,dm,rfl⟩:=List.forall₂_cons_left_iff.mp df
 obtain ⟨⟨p1,e1⟩, _,⟨_,rfl,hh,g1⟩,dn,rfl⟩:=List.forall₂_cons_left_iff.mp dm
 obtain ⟨⟨p2,e2⟩, _,⟨_,rfl,ab,g2⟩,ds,rfl⟩:=List.forall₂_cons_left_iff.mp dn
 obtain ⟨⟨p3,e3⟩, _,⟨_,rfl,ah,g3⟩,dt,rfl⟩:=List.forall₂_cons_left_iff.mp ds
 obtain ⟨⟨p4,e4⟩, _,⟨_,rfl,bb,g4⟩,dx,rfl⟩:=List.forall₂_cons_left_iff.mp dt
 obtain ⟨⟨p5,e5⟩, _,⟨_,rfl,bz,g5⟩,dy,rfl⟩:=List.forall₂_cons_left_iff.mp dx
 obtain ⟨⟨p6,e6⟩, _,⟨_,rfl,cm,g6⟩,dz,rfl⟩:=List.forall₂_cons_left_iff.mp dy
 obtain rfl:=List.forall₂_nil_left_iff.mp dz
 obtain ⟨⟨p,a⟩, _,rfl,d3⟩:=List.length_eq_succ_iff.mp cp
 obtain ⟨⟨q,b⟩, _,rfl,da⟩:=List.length_eq_succ_iff.mp d3
 obtain rfl:=List.length_eq_zero_iff.mp da
 simp only [List.foldr_cons,List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eu:1=e0:=g0 rfl
 have h3:1=e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n=15*13^e2*19^e3*23^e4*43^e5*59^e6*p^a*q^b:=by simp [n];ring
 rw [en] at top hw hd
 exact R0 p q P Q hp hq e2 e3 e4 e5 e6 a b ab ah bb bz cm ha hb top hw hd
theorem Sh:OMA.aj.H3:=Qo
end
theorem OMA.solution:OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2:=OMA.aj.main Sf Sg Sh
