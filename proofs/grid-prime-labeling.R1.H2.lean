import OMAReductions.R_grid_prime_labeling_R1
abbrev ud:=(false,false)
abbrev ue:=(false,true)
abbrev uf:=(true,false)
abbrev ug:=(true,true)
abbrev uh:=Finset
abbrev ui:=Fintype
abbrev uj:=Bool
abbrev uk:=List
abbrev ul:=Nat.Coprime
abbrev um:=Nat.Prime
abbrev un:=OMA.S_grid_prime_labeling.gridAdj
abbrev uo:=@Bool.and_eq_true
abbrev up:=@Bool.false_eq_true
abbrev uq {a b:Prop} (h:a):a\/b:=Or.inl h
abbrev ur {a b:Prop} (h:b):a\/b:=Or.inr h
abbrev us {α β} (f:α->β) {a b:α} (h:a=b):f a=f b:=congrArg f h
abbrev uu {α β} (f:α->β):Prop:=Function.Injective f
abbrev uv {α} {p:α->Prop} (x:Subtype p):α:=Subtype.val x
abbrev uw {α} {p:α->Prop} (h:∃x,p x):p (Classical.choose h):=Classical.choose_spec h
abbrev uR:=uh ℕ
abbrev uS:=uk ℕ
abbrev uT (m n:ℕ):=Fin m×Fin n
namespace GridPrimeT4
noncomputable section
open OMA.S_grid_prime_labeling
lemma O {P:Prop} (h:P:=by omega):P:=h
abbrev Ev (n:ℕ):=Fin n ≃ Fin n
abbrev Z:=ZMod
abbrev Fx:=@Fin.ext
abbrev fW:=@Nat.testBit_and
abbrev gm:=@Nat.testBit_shiftRight
abbrev fS:=@Nat.testBit_shiftLeft
abbrev iy:=@Nat.testBit_or
abbrev ia:=@Nat.testBit_xor
lemma nm (a:ℕ) {b:ℕ} (h:0<b:=by omega):a%b<b:=Nat.mod_lt a h
lemma nk (a k:ℕ) (h:0<k:=by omega):a%k<k:=Nat.mod_lt a h
lemma mm (m a b:ℕ) (h:a<=b:=by omega):a*m<=b*m:=Nat.mul_le_mul_right m h
lemma fw {n:ℕ} {a b:Fin n} (h:a.1=b.1:=by omega):a=b:=Fin.ext h
abbrev ad:=@Bool.and_eq_true
abbrev dq:=@decide_eq_true_eq
abbrev bq:=@beq_iff_eq
lemma fv {n:ℕ} {a b:Fin n} (h:a=b):a.1=b.1:=us Fin.val h
lemma mo {a b:ℕ} (h:a<b:=by omega):a%b=a:=Nat.mod_eq_of_lt h
abbrev e_:=@Nat.mod_eq_of_lt
abbrev Nz:=@Nat.zero_add
abbrev fZ:=@Nat.shiftLeft_eq
abbrev gh:=@Nat.mul_comm
abbrev gj:=@Nat.add_mod_left
abbrev gc:=@Nat.mod_mod
abbrev fQ:=@Nat.cast_sub
abbrev ix:=@Nat.cast_add
abbrev gF:=@Nat.cast_one
abbrev i6:=@Nat.cast_mul
abbrev fR:=@Nat.add_mod
abbrev gi:=@Nat.coprime_comm
abbrev gG:=@Bool.eq_false_iff
abbrev gA:=@List.all_eq_true
abbrev iv:=@Nat.testBit_two_pow_sub_one
abbrev fN:=@ZMod.val_lt
abbrev gJ:=@ZMod.natCast_self
abbrev gK:=@ZMod.isUnit_iff_coprime
abbrev iw:=@Nat.not_dvd_of_pos_of_lt
abbrev h_:=@Nat.lt_of_not_ge
abbrev hY:=@Nat.testBit_lt_two_pow
abbrev hZ:=@Nat.pow_le_pow_right
def J (m n:ℕ):Prop:=∃ f:uT m n ≃ Fin (m*n),∀ p q:uT m n,un m n p q->ul ((f p:ℕ)+1) ((f q:ℕ)+1)
def K3 {A:Type*} [ui A] (f:A->A) (h:uu f):A ≃ A:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩)
def Mm {m n:ℕ} (f:uT m n->Fin (m*n)) (h:uu f):uT m n ≃ Fin (m*n):=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,by simp⟩)
lemma C (m:ℕ) {a b:ℕ} (h:a<=b):a*m<=b*m:=Nat.mul_le_mul_right m h
lemma D {a b:uj} (h:(a&&b)=true):a=true/\b=true:=Bool.and_eq_true_iff.mp h
lemma Qt {a b:uj} (h:(a||b)=true):a=true\/b=true:=Bool.or_eq_true_iff.mp h
lemma Qg {m n:ℕ} (h:J m n):J n m:=by rcases h with ⟨f,v⟩;let e:uT n m ≃ Fin (n*m):=⟨λ p=>Fin.cast (gh m n) (f (p.2,p.1)),λ y=>let p:=f.symm (Fin.cast (gh n m) y);(p.2,p.1),λ _=>by simp,λ _=>by simp⟩;refine ⟨e,λ p q w=>?_⟩;rcases w with ⟨a,b⟩|⟨a,b⟩ <;> [simpa[e] using v (p.2,p.1) (q.2,q.1) (ur ⟨a,b⟩);simpa[e] using v (p.2,p.1) (q.2,q.1) (uq ⟨a,b⟩)]
def F (m u v:ℕ):Prop:=um ((u+v+1)*m+1)
lemma Qh {m u v:ℕ} (h:F m u v):F m v u:=by simpa[F,add_comm] using h
lemma Qu {a b p:ℕ} (e:um p) (y:0<a) (r:a<p) (w:a+b=p):ul a b:=by have v:=gi.mp (e.coprime_iff_not_dvd.mpr λ z=>by have:=Nat.le_of_dvd y z;omega);dsimp[ul];rw[Nat.coprime_iff_gcd_eq_one] at v ⊢;exact Nat.eq_one_of_dvd_one (v ▸ Nat.dvd_gcd (Nat.gcd_dvd_left a b) (w ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))
lemma Kr {a b m:ℕ} (v:0< m) (w:b< m):(a*m+b)/m=a:=by rw[gh a m,Nat.mul_add_div v,Nat.div_eq_of_lt w,add_zero]
lemma Qi {a b m:ℕ} (v:b< m):(a*m+b)%m=b:=by rw[gh a m,Nat.mul_add_mod,e_ v]
lemma Q7 (x y N:ℕ) (_:x<N) (v:y<N):(x+1+(y+(N-1-x)))%N=y:=by rw[show x+1+(y+(N-1-x))=N+y by omega,gj,e_ v]
lemma K4 {m n:ℕ} (hm:1<=m) (_:1<=n) (v:Ev n) (L:∀ j:ℕ,(A:j+1<n)->F m (v ⟨j,O⟩).1 (v ⟨j+1,A⟩).1):J m n:=by
 let z:Fin m->Fin n->ℕ:=λ i j=>if j.1%2=0 then i.1 else m-1-i.1;have k:∀ i j,z i j< m:=λ i j=>by dsimp[z];split_ifs <;> omega
 let y:uT m n->Fin (m*n):=λ p=>⟨(v p.2:ℕ)*m+z p.1 p.2,by have g:=C m (v p.2).isLt;have:=k p.1 p.2;rw[Nat.succ_eq_add_one,Nat.add_mul,one_mul,gh n m] at g;omega⟩;refine ⟨Mm y λ p q c=>?_,λ p q c=>?_⟩
 . have P:(v p.2:ℕ)*m+z p.1 p.2=(v q.2:ℕ)*m+z q.1 q.2:=fv c;have X:(v p.2:ℕ)=(v q.2:ℕ):=(by rw[<- Kr (a:=(v p.2:ℕ)) O (k p.1 p.2),P,Kr (a:=(v q.2:ℕ)) O (k q.1 q.2)]);have l:=v.injective (Fx X);have t:z p.1 p.2=z q.1 q.2:=by rw[X] at P;omega
   rw[l] at t;dsimp[z] at t;exact Prod.ext (Fx (by split_ifs at t <;> omega)) l
 . dsimp[Mm];rcases c with ⟨e,r⟩|⟨r,e⟩
   . have f:∀ w s:Fin n,w.1+1=s.1->ul ((y (p.1,w):ℕ)+1) ((y (p.1,s):ℕ)+1):=λ w s A=>by
      have hp:=L w.1 O;dsimp[F] at hp;have g:(⟨w.1,O⟩:Fin n)=w:=Fx rfl;have h2:(⟨w.1+1,O⟩:Fin n)=s:=Fx A;have x:((y (p.1,w):ℕ)+1)+((y (p.1,s):ℕ)+1)=((v ⟨w.1,O⟩:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1)*m+1:=by rw[g,h2];dsimp[y,z];have:p.1.1<=m-1:=O;by_cases u:w.1%2=0 <;> [rw[if_pos u,if_neg (O:s.1%2≠0)];rw[if_neg u,if_pos (O:s.1%2=0)]] <;> rw[Nat.add_mul,Nat.add_mul,one_mul] <;> omega
      have G:(y (p.1,w):ℕ)+1<((v ⟨w.1,O⟩:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1)*m+1:=by rw[g];dsimp[y];have:=k p.1 w;have u0:=mm m ((v w:ℕ)+1) ((v w:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1);rw[Nat.add_mul,one_mul] at u0;omega
      exact Qu hp (Nat.succ_pos _) G x
     rcases r with h|h <;> rw[show q=(p.1,q.2) from Prod.ext e.symm rfl] <;> [exact f p.2 q.2 h;exact (f q.2 p.2 h).symm]
   . have f:∀ d b:Fin m,d.1+1=b.1->ul ((y (d,p.2):ℕ)+1) ((y (b,p.2):ℕ)+1):=λ d b _=>by
      dsimp[y,z];split_ifs
      . rw[(O:(v p.2:ℕ)*m+b.1+1=((v p.2:ℕ)*m+d.1+1)+1)];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      . rw[show (v p.2:ℕ)*m+(m-1-d.1)+1=((v p.2:ℕ)*m+(m-1-b.1)+1)+1 by omega];exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
     rcases e with h|h <;> rw[show q=(q.1,p.2) from Prod.ext rfl r.symm] <;> [exact f p.1 q.1 h;exact (f q.1 p.1 h).symm]
def K:ℕ->ℕ->ℕ->(ℕ->uj)->uj
|0,w,v,f=>if (v&&&1)==0 then true else f w
|d+1,w,v,f=>if v==0 then true else let h:=1<<<d;K d w (v&&&((1<<<h)-1)) f&&K d (w+h) (v>>>h) f
lemma Mn {r:ℕ} (h:(r&&&1)=0):r.testBit 0=false:=by have:=us (·.testBit 0) h;simpa using this
lemma Qv {r:ℕ} (h:(r&&&1)≠0):r.testBit 0=true:=by
 by_contra hb;have y:=gG.mpr hb;have w:(r&&&1)=1:=by have:=Nat.and_le_right (n:=r) (m:=1);omega
 have v:(r&&&1).testBit 0=true:=(by rw[w];rfl);rw[fW,y] at v;simp at v
lemma Y {n i:ℕ} (v:i<n):((1<<<n)-1:ℕ).testBit i=true:=by rw[fZ,one_mul,iv];simp[v]
lemma Qj {r n i:ℕ} (w:i<n) (v:r.testBit i=true):(r&&&((1<<<n)-1)).testBit i=true:=by rw[fW,v,Y w];rfl
lemma Qk {r h i:ℕ} (v:h<=i) (hb:r.testBit i=true):(r>>>h).testBit (i-h)=true:=by rwa[gm,Nat.add_sub_cancel' v]
lemma Qw {y v:ℕ} {f:ℕ->uj} (h:(if (v&&&1)==0 then true else f y)=true) (w:v.testBit 0=true):f y=true:=by split_ifs at h with z;rw[Mn (by simpa using z)] at w;simp at w;exact h
lemma Q:∀ d w v f,K d w v f=true->∀ i<2^d,v.testBit i=true->f (w+i)=true
|0,w,v,f,h,i,_,y=>by obtain rfl:i=0:=O;exact Qw (by simpa[K] using h) y
|d+1,w,v,f,h,i,hi,y=>by
 dsimp[K] at h;split_ifs at h with a
 . obtain rfl:v=0:=by simpa using a
   simp at y
 . have r:(1<<<d:ℕ)=2^d:=(by simp[fZ]);rw[r] at h;rcases D h with ⟨e,s⟩
   by_cases z:i<2^d
   . exact Q d w _ f e i z (Qj z y)
   . have b:2^(d+1)=2*2^d:=(by ring);have t:=Q d (w+2^d) (v>>>2^d) f s (i-2^d) O (Qk O y);rwa[(O:w+2^d+(i-2^d)=w+i)] at t
lemma K5 (N:ℕ) (hN:N<=128) (f:ℕ->ℕ) (h:K 7 0 ((1<<<N)-1) (λ i=>K 7 0 ((1<<<i)-1) (λ j=>f i !=f j))=true): ∀ i j,j< i->i<N->f i≠f j:=λ i j w y=>by have v:=Q 7 0 ((1<<<N)-1) _ h i O (Y y);rw[Nz] at v;simpa using Q 7 0 ((1<<<i)-1) _ v j O (Y w)
def Ko:ℕ->ℕ->ℕ->(ℕ->ℕ->Option ℕ)->ℕ->Option ℕ
|0,y,v,f,w=>if (v&&&1)==0 then some w else f y w
|d+1,y,v,f,w=>if v==0 then some w else match Ko d y (v&&&((1<<<(1<<<d))-1)) f w with|none=>none|some z=>Ko d (y+(1<<<d)) (v>>>(1<<<d)) f z
lemma Mb:∀ d y w f v g,Ko d y w f v=some g->∀ i<2^d,w.testBit i=true->∃ e s2,f (y+i) e=some s2
|0,y,w,f,v,g,h,i,t,z=>by
 obtain rfl:i=0:=O;dsimp[Ko] at h;split_ifs at h with s
 . rw[Mn (by simpa using s)] at z;simp at z
 . exact ⟨v,g,by simpa using h⟩
|d+1,y,w,f,v,g,h,i,t,z=>by
 dsimp[Ko] at h;split_ifs at h with s
 . obtain rfl:w=0:=by simpa using s
   simp at z
 . have b:(1<<<d:ℕ)=2^d:=(by simp[fZ]);rw[b] at h;cases r:Ko d y (w&&&((1<<<(2^d))-1)) f v with
  |none=>rw[r] at h;cases h
  |some e=>
    rw[r] at h;by_cases a:i<2^d
    . exact Mb d y _ f v e r i a (Qj a z)
    . have c:=Mb d (y+2^d) (w>>>2^d) f e g h (i-2^d) O (Qk O z)
      rwa[(O:y+2^d+(i-2^d)=y+i)] at c
def Kp:ℕ->ℕ->ℕ->uS->uS
|0,y,v,w=>if (v&&&1)==0 then w else y :: w
|d+1,y,v,w=>if v==0 then w else Kp d y (v&&&((1<<<(1<<<d))-1)) (Kp d (y+(1<<<d)) (v>>>(1<<<d)) w)
lemma Mc:∀ d w y z x,x∈Kp d w y z->x∈z\/(w<=x/\x<w+2^d/\y.testBit (x-w)=true)
|0,w,y,z,x,v=>by
 dsimp[Kp] at v;split_ifs at v with t
 . exact uq v
 . rcases List.mem_cons.mp v with rfl|h;exact ur ⟨le_rfl,by omega,by simpa using Qv (by simpa using t)⟩;exact uq h
|d+1,w,y,z,x,v=>by
 dsimp[Kp] at v;split_ifs at v with t
 . exact uq v
 . have g:(1<<<d:ℕ)=2^d:=(by simp[fZ]);rw[g] at v;rcases Mc d w (y&&&((1<<<(2^d))-1)) _ x v with c|b
   . rcases Mc d (w+2^d) (y>>>2^d) z x c with s|f
     . exact uq s
     . rcases f with ⟨a,r,e⟩;rw[gm,show 2^d+(x-(w+2^d))=x-w by omega] at e;exact ur ⟨by omega,by omega,e⟩
   . rcases b with ⟨a,r,e⟩;rw[fW] at e;exact ur ⟨a,by omega,(D e).1⟩
def Kl:ℕ->ℕ->ℕ->uj
|0,_,_=>false
|f+1,x,y=>if y==0 then x==1 else Kl f y (x%y)
lemma Ke:∀ f x y,Kl f x y=true->ul x y
|0,_,_,h=>by simp[Kl] at h
|f+1,x,y,h=>by
 dsimp[Kl] at h;split_ifs at h with w
 . have:y=0:=by simpa using w
   have:x=1:=by simpa using h
   subst_vars;exact Nat.coprime_one_left 0
 . have v:=Ke f y (x%y) h;dsimp[ul] at v ⊢;rw[Nat.coprime_iff_gcd_eq_one] at v ⊢;rwa[Nat.gcd_comm x y,Nat.gcd_rec y x,Nat.gcd_comm]
def W (p b:ℕ):ℕ->ℕ
|0=>b
|d+1=>let s:=W p b d;s|||(s<<<(p*(1<<<d)))
lemma Mo (p b:ℕ) (s:1<=p) (w:b<2^p) (y:∀ r<p,b.testBit r=true->r≠0):∀ d k,(W p b d).testBit k=true->¬ p∣k
|0,k,v=>by
 dsimp[W] at v;have e:k<p:=h_ λ z=>by have f:=hY (lt_of_lt_of_le w (hZ (by norm_num) z));rw[f] at v;cases v
 exact iw (Nat.pos_of_ne_zero (y k e v)) e
|d+1,k,v=>by
 dsimp[W] at v;rw[iy] at v;rcases Qt v with t|a
 . exact Mo p b s w y d k t
 . rw[fS] at a;rcases D a with ⟨z,e⟩;have:=of_decide_eq_true z
   exact λ c=>Mo p b s w y d (k-p*(1<<<d)) e (Nat.dvd_sub c (dvd_mul_right p _))
def S (p:ℕ):ℕ:=((1<<<(p-1))-1)<<<1
lemma Qx (p:ℕ) (hp:1<=p):S p<2^p:=by
 dsimp[S];rw[fZ,fZ,one_mul];have:2^(p-1)-1<2^(p-1):=Nat.sub_lt (by positivity) (by norm_num);have v:p=(p-1)+1:=O;conv_rhs=>rw[v,Nat.pow_succ]
 omega
lemma Qy (p:ℕ):∀ r<p,(S p).testBit r=true->r≠0:=λ r _ v w=>by subst w;dsimp[S] at v;rw[fS] at v;simp at v
def Mp (p:ℕ):ℕ->ℕ->ℕ
|0,x=>x
|f+1,x=>if x%p==0 then Mp p f (x/p) else x
lemma Ql (p:ℕ) (z:um p):∀ f x q,um q->q∣x->q∣Mp p f x\/q=p
|0,_,_,_,h=>uq h
|f+1,x,q,w,v=>by
 dsimp[Mp];split_ifs with s
 . have e:=Nat.dvd_of_mod_eq_zero (by simpa using s);by_cases y:q=p;exact ur y;rw[<- Nat.mul_div_cancel' e] at v;rcases w.dvd_mul.mp v with r|a
   . exact ur ((Nat.Prime.dvd_iff_eq z w.ne_one).mp r).symm
   . exact Ql p z f (x/p) q w a
 . exact uq v
structure K6 where
 fa:ℕ
 fb:ℕ
 fc:ℕ
 fd:ℕ
 fe:ℕ
 ff:ℕ
 fg:ℕ
 fh:ℕ
 fi:ℕ
 fj:ℕ
 fk:ℕ
 fl:ℕ
def Qm:ℕ:=(1<<<4201)-2
def B:K6:=⟨Qm,W 2 (S 2) 12,W 3 (S 3) 11,W 5 (S 5) 10,W 7 (S 7) 10,W 11 (S 11) 9,W 13 (S 13) 9,W 17 (S 17) 8,W 19 (S 19) 8,W 23 (S 23) 8,W 29 (S 29) 8,W 31 (S 31) 8⟩
def Mq:uS->ℕ->ℕ|[],x=>x|p :: ps,x=>Mq ps (Mp p 8 x) lemma Mr:∀ v x q,(∀ p∈v,um p)->um q->q∣x->q∣Mq v x\/q∈v
|[],_,_,_,_,h=>uq h
|p :: v,x,q,w,y,z=>by
 rcases Ql p (w p (by simp)) 8 x q y z with s|rfl
 . rcases Mr v (Mp p 8 x) q (λ r t=>w r (by simp[t])) y s with e|a;exact uq e;exact ur (by simp[a])
 . exact ur (by simp)
def T:ℕ:=0xb5ad45d3330799596d51cf271f4b95b573bd535dbdb37977d7df75dffffffffe
lemma Mj:T<2^256:=by norm_num[T]
lemma Ms:∀ d<256,T.testBit d=true->Mq [2,3,5,7,11,13,17,19,23,29,31] d=1:=by decide +kernel
lemma Qz:∀ p∈([2,3,5,7,11,13,17,19,23,29,31]:uS),um p:=by decide +kernel
def Ka (p d x c:ℕ):ℕ:=if d%p==0 then c&&&x else c
def K7 (v:K6) (d:ℕ):Option ℕ:=
 if !T.testBit d then none else
  let c:=Ka 7 d v.fe (Ka 5 d v.fd (Ka 3 d v.fc (Ka 2 d v.fb v.fa)))
  if d<11 then some c else
  some (Ka 31 d v.fl (Ka 29 d v.fk (Ka 23 d v.fj (Ka 19 d v.fi (Ka 17 d v.fh (Ka 13 d v.fg (Ka 11 d v.ff c)))))))
lemma Q0 {p d:ℕ} (v:1<=p):∀ k,(W p (S p) d).testBit k=true->¬ p∣k:=Mo p (S p) v (Qx p v) (Qy p) d
lemma Kb (p f d q k c:ℕ) (y:q∣d) (w:q∣k) (v:(Ka p d (W p (S p) f) c).testBit k=true) (e:1<=p:=by omega):c.testBit k=true/\q≠p:=by
 dsimp[Ka] at v;split_ifs at v with z
 . rw[fW] at v;exact ⟨(D v).1,λ h=>by subst h;exact Q0 e k (D v).2 w⟩
 . exact ⟨v,λ h=>by subst h;exact absurd (by simp[Nat.mod_eq_zero_of_dvd y]) z⟩
lemma Q1 {d n k:ℕ} (e:K7 B d=some n) (w:n.testBit k=true):ul d k:=by
 dsimp[K7,B] at e;by_cases z:T.testBit d=true
 . simp only[z,Bool.not_true,up,↓reduceIte] at e;have s:d<256:=h_ λ g=>by have G:=hY (lt_of_lt_of_le Mj (hZ (by norm_num) g));rw[G] at z;cases z
   have u:=Ms d s z;have j:0<d:=Nat.pos_of_ne_zero λ x=>by subst x;cases z
   refine Nat.coprime_of_dvd λ q l v y=>?_;set A:=Ka 7 d (W 7 (S 7) 10) (Ka 5 d (W 5 (S 5) 10) (Ka 3 d (W 3 (S 3) 11) (Ka 2 d (W 2 (S 2) 12) Qm)));have m:A.testBit k=true/\q ∉ ([11,13,17,19,23,29,31]:uS):=by
    by_cases r:d<11
    . rw[if_pos r] at e;injection e with c;subst c
      have a:∀ p,11<=p->q≠p:=λ p hp h=>by subst h;exact iw j O v
      exact ⟨w,by simp[a 11 O,a 13 O,a 17 O,a 19 O,a 23 O,a 29 O,a 31 O]⟩
    . rw[if_neg r] at e;injection e with c;rw[<- c] at w
      obtain ⟨w,q31⟩:=Kb 31 _ d q k _ v y w;obtain ⟨w,q29⟩:=Kb 29 _ d q k _ v y w;obtain ⟨w,q23⟩:=Kb 23 _ d q k _ v y w;obtain ⟨w,q19⟩:=Kb 19 _ d q k _ v y w;obtain ⟨w,q17⟩:=Kb 17 _ d q k _ v y w;obtain ⟨w,q13⟩:=Kb 13 _ d q k _ v y w;obtain ⟨w,q11⟩:=Kb 11 _ d q k _ v y w;exact ⟨w,by simp[q11,q13,q17,q19,q23,q29,q31]⟩
   rcases m with ⟨f,i⟩;obtain ⟨hk5,q7⟩:=Kb 7 _ d q k _ v y f;obtain ⟨hk3,q5⟩:=Kb 5 _ d q k _ v y hk5;obtain ⟨hk2,q3⟩:=Kb 3 _ d q k _ v y hk3;obtain ⟨_,q2⟩:=Kb 2 _ d q k _ v y hk2;rcases Mr _ d q Qz l v with b|t
   . rw[u] at b;exact absurd (Nat.eq_one_of_dvd_one b) l.ne_one
   . simp[q2,q3,q5,q7] at t;exact i (by simp[t])
 . rw[show (!T.testBit d)=true by simp[z]] at e;cases e
def K8:ℕ:=0x43812214a0650990a418201a04d089414a308883485a226da80811e2040c0a1910f011438100098c40130628142182925100234220840440c0805d006c425001820a80d0c13240c2600d08020a86c92921c26058010e5804282448d1c025884211c0542500099680830c8316181c058090612008da162087281110b8946102800414664072458b41800071180c830481ac02da4220390882301882444820348500990450102a00328ca1481110a099460070398207094249140952b400824641a098812b490421082011d2c8280690103001010822252066c0062c0c08d842d0826149008c9142d80441006241a059012408e415200d82260500248b4000282912f0008d420094348241098231240a9000542422107264320c4200298206d800a1200140c4d089214884c091238222098c02d27004842b88b480300201642800011bd2010e248806c9184511b02c3649020604200013f050034081261439470060208a029084e800009a04890108511048210900c620a424525281800d192034284a4972a416008116202024c2f4b01d45091484a60208e2359104802299040f086275084b48468032029812400a24d0b6b0802c1a8444240189a029200411509d262e1164300302c8541022254050c43a2d1084c88027000064114a084644ac4403c00403480002a023410312981c45404068302c8212010d2a59a048922149404c804c402289026c0024c09109c860b120009b924907050ad2400e0c021450270882a451044841929ca1618906901b08002001b8400214083b0c522068832a430050042148043c0d40009249284188600401058052908865d1922d34085042209706138030240a1924408502403241a50500c6d1894242221d8a241314a8252048c4c91c030b94100029026054a12891120c02428190950103ca5288244609446817008a860001400010b8300bd18401190c5220908d4098940502008b222c962580c00106240a10a81e044020e492094a86082c680150598c620920811a424a7095a0438044651c000030588100503488304a81862839641240400b2f19b284320949300434420bc62918004044c982600a849831290ac621a1604100d8072c8100742801422684b60380d44406299036d10e2e0034302469086060952e818289250000849098020a06091e0440d2840a0940e438132000003c810358802cb94c03705c8600994450a00a8134082265991281250042d2291540021070912381820c046040a0d420651044a512070b560888218140440b001ac43084201a20a004681304453802c02090252899c084a84a4104891a45429681010c02f200822151204c8503430458144a41728d8d4589b030a1084b069400600992e00024906088046651140c830852e0612400c0d2d8ac6f0036102842806009982058122c19005012008745180428800841c435844282a05c0a09986251220a0816b9ae205280282304023240914a4a8424832300e624142a92205c84011130e1104d8a42141a041a04c521090a90d1162e103080006b484608292c11e0012d240146940b424210382026c240e41104d022510c210114a8804882040c29241300c1a8458812200200c940a1904313d4a9142c52342011654b101ca22152e040196803c2d10f268110108842080620aa4389040417214844208a4f19b490260a10a029a002c0d2098b268904e1a001c164090621520229182800c4f8882003047434618ac46c2542105208224c9830c4294642209118039992e0170dd080108b4e00a0f0052040a41c952c10a205804f9060c4920e4a120018218bc464220818845004691180e00640cb02752c02412218820b11c2b51048c16438a6224a060526051210d88926502000150a8a6405156a53f08da0010922149145c060a182005b0428320508807880240800b421288a2449010202c01187091034d42304c2221d18238354491029d812219e0101b46096689044640868119214062600c261b0440916ac144613d0492b058010481c684810a4a10153a415840ad062c804688080c5100d8236188c015282402b01c2b4011625082014306a03c001884ac3f0100a418810d51b040052ac2a27c000cd1e24506249084302a4c4224b190654996c129054222690a4b1204300422c9402c9848d210ccab4b084230ba018076b084241194cd182050e0910068109030b40040e428306600c0192e0f082604920e81663d90214a142421090892a9034610806c31404922600d4cc0a2d0042b01e0d4a20ecb001116249050c125208ab05915215894aca1431324700c28113299884a007280bb0181700c0a651ac2a40c05d2a2e0044619302023034806048568c0d088a421813444a34c021039904702c66408094a126014685a940092410b460c0d44c2b20480611890f038048110b92621cac088232c9a04d89a06018014126850c468b148d182d181261146d10800ca2428ae079a5428170c8270218a2c523434144049621d80689340140e2698c0c12b454b32851c261240e5220050c6c0192901143c340b99044d080a93a25081610046348a0f4222a0300710d0cd302c10c6b19b2a49b0682141010619190802d25c290481a280910c4a34ad9802c846a13c0998603096651a10448369c120093060501255a52a9896a4134e024499226542d20c0a0108c0a19b6c52a4c0170293427d840093500d8e0e817474aa00c242a1a203c1124c280558b048866d4394b89422900431bc04836088a56e105485180f4260ad062282526401299a666901070b8458a1605ae2040c6ec1309c260b09a05493438854b426465b94481f210286198c6d5804781328d1c021902c5130c9806b0892a4834b0876243265cbd4e423218816c9040348b0a8b742da0635384e12c041276189e290994f4a06182a27d084891d055262701d025bb0ccb4488be45cbc2412a0058f6e0916b12a498152bc16659b14ac2b24c0f0f09e624334d4924b1ae475a96a5062cc8f2d9932d4b943c276a9bc479ad66c3f2ddaf6fe
def Kw:ℕ:=0x53c2765bf9442de9160c22b567d1183589c4a7446b95fad825a22d1c323dc6074947d1dea3
def Mt:uS:=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227]
def R (x:ℕ):uj:=if x==3 then true else x%2==1&&x%3 !=0&&K8.testBit (let k:=x/2;k-(k+2)/3)
def Me (n:ℕ):uj:=Mt.all (λ q=>n%q !=0||n==q)
lemma Q2 {n:ℕ} (h3:3<=n) (ho:n%2=1) (s:n<=227) (h:Me n=true):um n:=by
 by_contra hnp;obtain ⟨p,hp,oj,jC⟩:∃ p,um p/\p∣n/\p^2<=n:=⟨n.minFac,Nat.minFac_prime O,Nat.minFac_dvd n,Nat.minFac_sq_le_self O hnp⟩;have e:p<=15:=(by nlinarith);have v:p≠2:=λ z=>by rw[z] at oj;obtain ⟨t,ht⟩:=oj;omega
 have r:3<=p:=(by have:=hp.two_le;omega);have My:p%2=1:=hp.eq_two_or_odd.resolve_left v;have w:p∈Mt:=(by rcases (O:p=3\/p=5\/p=7\/p=9\/p=11\/p=13\/p=15) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first |exact absurd hp (by decide)|decide);have y:=gA.mp h p w;simp only[Bool.or_eq_true,bne_iff_ne,ne_eq,bq] at y;rcases y with a|rfl;exact absurd (Nat.mod_eq_zero_of_dvd oj) a;exact hnp hp
def fG (v:ℕ):uj:=let k:=3*(v/2)+2*(v%2);if 26000<k then false else if 113<k then Kl 28 Kw (2*k+1) else 1<=k&&Me (2*k+1)
lemma ja:K 12 0 (K8&&&((1<<<4096)-1)) fG=true:=by decide +kernel
lemma i_:K 12 4096 ((K8>>>4096)&&&((1<<<4096)-1)) fG=true:=by decide +kernel
lemma i9:K 12 8192 ((K8>>>8192)&&&((1<<<4096)-1)) fG=true:=by decide +kernel
lemma i8:K 12 12288 ((K8>>>12288)&&&((1<<<4096)-1)) fG=true:=by decide +kernel
lemma i7:K 12 16384 (K8>>>16384) fG=true:=by decide +kernel
lemma gz (v:ℕ) (hv:v<17334) (hj:K8.testBit v=true):fG v=true:=by
 by_cases h0:v<4096
 . simpa using Q 12 0 _ fG ja v h0 (Qj h0 hj)
 . by_cases h1:v<8192
   . have hr:=Q 12 4096 _ fG i_ (v-4096) O (Qj O (Qk O hj));rwa[show 4096+(v-4096)=v by omega] at hr
   . by_cases h2:v<12288
     . have hr:=Q 12 8192 _ fG i9 (v-8192) O (Qj O (Qk O hj));rwa[show 8192+(v-8192)=v by omega] at hr
     . by_cases h3:v<16384
       . have hr:=Q 12 12288 _ fG i8 (v-12288) O (Qj O (Qk O hj));rwa[show 12288+(v-12288)=v by omega] at hr
       . have hr:=Q 12 16384 _ fG i7 (v-16384) O (Qk O hj);rwa[show 16384+(v-16384)=v by omega] at hr
lemma M8:K8<2^17334:=by rw[<- one_mul (2^17334),<- fZ];decide +kernel
lemma Kx:∀ p<228,um p->3<=p->p∣Kw:=by
 have v:K 8 0 ((1<<<228)-1) (λ p=>if (3<=p)&&(p%2==1)&&Me p then Kw%p==0 else true)=true:=(by decide +kernel);have r:Mt.all (λ q=>decide (2<=q))=true:=(by decide +kernel);intro p w e a;have t:p%2=1:=e.eq_two_or_odd.resolve_left O;have y:Me p=true:=gA.mpr λ q s=>by
  have:=of_decide_eq_true (gA.mp r q s);rw[Bool.or_eq_true,bne_iff_ne,ne_eq,beq_iff_eq];by_cases z:p%q=0
  . refine ur ?_;rcases (Nat.dvd_prime e).mp (Nat.dvd_of_mod_eq_zero z) with h1|rfl <;> [omega;rfl]
  . exact uq z
 exact Nat.dvd_of_mod_eq_zero (by simpa[a,t,y] using Q 8 0 ((1<<<228)-1) _ v p O (Y w))
lemma M {x:ℕ} (hx:x<=52001) (h:R x=true):um x:=by
 dsimp[R] at h;split_ifs at h with l
 . obtain rfl:x=3:=by simpa using l
   decide
 . rcases D h with ⟨e,j⟩;rcases D e with ⟨i,g⟩
   have A:x%2=1:=(by simpa using i);have q:x%3≠0:=(by simpa using g);let k:=x/2;have s:x=2*k+1:=O;have u:k%3≠1:=O;let v:=k-(k+2)/3;have b:3*(v/2)+2*(v%2)=k:=(by dsimp[v];omega);have y:=gz v (by dsimp[v];omega) j;dsimp only[fG] at y;simp only[b] at y;rw[if_neg (by omega:¬ (26000<k))] at y;by_cases a:113<k
   . rw[if_pos a] at y;have z:=Ke 28 Kw (2*k+1) y;rw[<- s] at z;by_contra hnp;set p:=x.minFac;have c:p.Prime:=Nat.minFac_prime O;have w:p∣x:=Nat.minFac_dvd x;have n:p^2<=x:=Nat.minFac_sq_le_self O hnp;have m:p<=228:=(by nlinarith);have:p≠228:=λ e=>by rw[e] at w;obtain ⟨t,ht⟩:=w;omega
     have:p≠2:=λ e=>by rw[e] at w;obtain ⟨t,ht⟩:=w;omega
     have r:=Nat.dvd_gcd (Kx p O c (by have:=c.two_le;omega)) w;rw[Nat.coprime_iff_gcd_eq_one.mp z] at r;exact c.ne_one (Nat.eq_one_of_dvd_one r)
   . rw[if_neg a] at y;rcases D y with ⟨f,d⟩;have:=of_decide_eq_true f;rw[s];exact Q2 O O O d
lemma U {k:ℕ} [NeZero k] {x y:ℕ}:(x:Z k)=y<->x%k=y%k:=ZMod.natCast_eq_natCast_iff' x y k
lemma Q8 (y k:ℕ) (hk:1<=k):(2*y+1)%(2*k)=2*(y%k)+1:=by have:=Nat.mod_lt y (O:0<k);rw[show 2*y+1=(2*k)*(y/k)+(2*(y%k)+1) by have:=(Nat.div_add_mod y k).symm;linear_combination 2*this,Nat.mul_add_mod_self_left,mo]
lemma Q9 {a k x y:ℕ} (hk:0<k) (r:x<k) (s:y<k) (t:(a+k-1-x)%k=(a+k-1-y)%k):x=y:=by have:NeZero k:=⟨by omega⟩;have v:=(U (k:=k)).mpr t;have w:x<=a+k-1:=O;have z:y<=a+k-1:=O;rw[fQ w,fQ z] at v;have e:=(U (k:=k)).mp (show (x:Z k)=y by linear_combination -v);rwa[e_ r,e_ s] at e
lemma Mu {c k:ℕ} [NeZero k] (hk:1<=k):((c+k-1:ℕ):Z k)=c-1:=by rw[fQ O,ix,gJ,add_zero,gF]
lemma Wa (k a b:ℕ) (h:1<=k) (u0:a<b) (tS:b<k) (l:ul (b-a) k) (E:ℕ->ℕ->Prop) (u5:∀ u<2*k,E u ((2*a+2*k-1-u)%(2*k))) (X:∀ u<2*k,E u ((2*b+2*k-1-u)%(2*k))): ∃ v:Ev (2*k), (∀ j:Fin (2*k),E (v j).1 (v ⟨(j.1+1)%(2*k),nm _⟩).1)/\ (∀ j:Fin (2*k),let s:Fin (2*k):=⟨(j.1+1)%(2*k),nm _⟩
    (j.1%2=0/\(v s).1=(2*a+2*k-1-(v j).1)%(2*k))\/(j.1%2=1/\(v s).1=(2*b+2*k-1-(v j).1)%(2*k))):=by
 let d:=b-a;let val:ℕ->ℕ:=λ j=>if j%2=0 then 2*(((j/2)*d)%k) else 2*((a+k-1-((j/2)*d)%k)%k)+1;have u2:∀ j,val j<2*k:=λ j=>by dsimp[val];split_ifs <;> [have:=Nat.mod_lt ((j/2)*d) (O:0<k);have:=Nat.mod_lt (a+k-1-((j/2)*d)%k) (O:0<k)] <;> omega
 let r:Fin (2*k)->Fin (2*k):=λ j=>⟨val j.1,u2 j.1⟩;have:NeZero k:=⟨by omega⟩;have c:=(gK d k).mpr l;have G:∀ x y,x<k->y<k->(((x*d:ℕ):Z k)=((y*d:ℕ):Z k))->x=y:=λ x y hx hy P=>by push_cast at P;have:=U.mp (c.mul_right_cancel P);rwa[e_ hx,e_ hy] at this
 have i:uu r:=λ f g hj=>by
  have e:=fv hj;dsimp[r,val] at e;by_cases t:f.1%2=0 <;> by_cases z:g.1%2=0
  . rw[if_pos t,if_pos z] at e;exact Fx (by have:=G (f.1/2) (g.1/2) O O (U.mpr O);omega)
  . rw[if_pos t,if_neg z] at e;omega
  . rw[if_neg t,if_pos z] at e;omega
  . rw[if_neg t,if_neg z] at e;have hm:=Q9 (a:=a) O (nk _ k) (nk _ k) (by omega:(a+k-1-((f.1/2)*d)%k)%k=(a+k-1-((g.1/2)*d)%k)%k);exact Fx (by have:=G (f.1/2) (g.1/2) O O (U.mpr hm);omega)
 let v:=K3 r i;have w:∀ j:Fin (2*k),let s:Fin (2*k):=⟨(j.1+1)%(2*k),nm _⟩
   (j.1%2=0/\(v s).1=(2*a+2*k-1-(v j).1)%(2*k))\/(j.1%2=1/\(v s).1=(2*b+2*k-1-(v j).1)%(2*k)):=λ j=>by
  change (j.1%2=0/\val ((j.1+1)%(2*k))=(2*a+2*k-1-val j.1)%(2*k))\/(j.1%2=1/\val ((j.1+1)%(2*k))=(2*b+2*k-1-val j.1)%(2*k));by_cases n:j.1%2=0
  . refine uq ⟨n,?_⟩;rw[e_ (O:j.1+1<2*k)];dsimp[val];rw[if_neg (by omega:(j.1+1)%2≠0),if_pos n,show (j.1+1)/2=j.1/2 by omega];have:=nk ((j.1/2)*d) k;rw[show 2*a+2*k-1-2*(((j.1/2)*d)%k)=2*(a+k-1-((j.1/2)*d)%k)+1 by omega,Q8 _ k h]
  . refine ur ⟨by omega,?_⟩;have u4:((j.1+1)%(2*k))%2=0:=(by rw[Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)];omega);have u1:((j.1+1)%(2*k))/2=(j.1/2+1)%k:=by
     by_cases ht:j.1+1=2*k
     . rw[ht,Nat.mod_self,Nat.zero_div,show j.1/2+1=k by omega,Nat.mod_self]
     . rw[e_ (O:j.1+1<2*k),show (j.1+1)/2=j.1/2+1 by omega,mo]
    dsimp[val];rw[if_pos u4,if_neg n,u1];set x:=((j.1/2)*d)%k;set y:=(a+k-1-x)%k;have tL:=nk (a+k-1-x) k;rw[show 2*b+2*k-1-(2*y+1)=2*(b+k-1-y) by omega,Nat.mul_mod_mul_left];congr 1;apply U.mp;have q:x<=a+k-1:=by have:=nk ((j.1/2)*d) k;omega
    have u3:(y:Z k)=((a+k-1-x:ℕ):Z k):=U.mpr (gc _ k);rw[fQ (O:y<=b+k-1),u3,fQ q];have p:((d:ℕ):Z k)=b-a:=(by simp[d,fQ u0.le]);have A:(x:Z k)=((j.1/2:ℕ):Z k)*(d:Z k):=(by simp[x]);have z:((j.1/2+1:ℕ):Z k)=(((j.1/2+1)%k:ℕ):Z k):=(U (k:=k)).mpr (gc _ k).symm;have L:(((j.1/2+1)%k*d:ℕ):Z k)=(((j.1/2+1:ℕ):Z k)*(d:Z k)):=(by rw[i6,<- z]);rw[L];push_cast;rw[Mu h,Mu h,A,p];ring
 exact ⟨v,λ j=>by rcases w j with ⟨_,m⟩|⟨_,m⟩ <;> [(rw[m];exact u5 _ (v j).isLt);(rw[m];exact X _ (v j).isLt)],w⟩
lemma Wb {m s k:ℕ} (hk:1<=k) (E:ℕ->ℕ->Prop) (r:∀ u v,u<2*k->v<2*k->E u v->F m (s+u) (s+v)): (∃ z:Ev (2*k),∀ j:Fin (2*k),E (z j).1 (z ⟨(j.1+1)%(2*k),nm _⟩).1)-> (∀ u<2*k,∃ p_:Ev (2*k),(p_ ⟨2*k-1,O⟩).1=u/\∀ j:ℕ,(e:j+1<2*k)->F m (s+(p_ ⟨j,O⟩).1) (s+(p_ ⟨j+1,e⟩).1)):=by
 rintro ⟨z,t⟩ u c;let w:=z.symm ⟨u,c⟩;let y:Ev (2*k):=⟨λ i=>⟨(w.1+1+i.1)%(2*k),nm _⟩,λ i=>⟨(i.1+(2*k-1-w.1))%(2*k),nm _⟩,
  λ i=>Fx (by dsimp;rw[fR _ (2*k-1-w.1),gc,<- fR,show w.1+1+i.1+(2*k-1-w.1)=w.1+1+(i.1+(2*k-1-w.1)) by ring];exact Q7 w.1 i.1 (2*k) w.isLt i.isLt),
  λ i=>Fx (by dsimp;rw[fR (w.1+1),gc,<- fR,show w.1+1+(i.1+(2*k-1-w.1))=2*k+i.1 by omega,gj,e_ i.isLt])⟩
 refine ⟨y.trans z,?_,λ j e=>?_⟩
 . have:y ⟨2*k-1,O⟩=w:=Fx (by dsimp[y];rw[show w.1+1+(2*k-1)=2*k+w.1 by omega,gj,e_ w.isLt]);dsimp;rw[this];simp[w]
 . have a:((w.1+1+j)%(2*k)+1)%(2*k)=(w.1+1+(j+1))%(2*k):=(by rw[fR _ 1,gc,<- fR,Nat.add_assoc]);have b:=t (y ⟨j,O⟩);rw[show (⟨((y ⟨j,O⟩).1+1)%(2*k),nm _⟩:Fin (2*k))=y ⟨j+1,e⟩ from Fx a] at b;exact r _ _ (z _).isLt (z _).isLt b
lemma Mv {m s L:ℕ} (v:Ev L) (e:∀ j:ℕ,(y:j+1<L)->F m (s+(v ⟨j,O⟩).1) (s+(v ⟨j+1,y⟩).1)): ∃ p_':Ev L,(∀ (z:0<L),p_' ⟨0,z⟩=v ⟨L-1,O⟩/\p_' ⟨L-1,O⟩=v ⟨0,z⟩)/\ ∀ j:ℕ,(y:j+1<L)->F m (s+(p_' ⟨j,O⟩).1) (s+(p_' ⟨j+1,y⟩).1):=by let w:Ev L:=⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩;refine ⟨w.trans v,λ z=>⟨us v (Fx (by simp[w])),us v (Fx (by change (Fin.rev ⟨L-1,O⟩).1=0;rw[Fin.val_rev];dsimp;omega))⟩,λ j y=>?_⟩;have a:=Qh (e (L-1-(j+1)) O);have t:(⟨L-1-(j+1),O⟩:Fin L)=w ⟨j+1,y⟩:=Fx (by change L-1-(j+1)=(Fin.rev ⟨j+1,y⟩).1;rw[Fin.val_rev];dsimp;omega);have r:(⟨L-1-(j+1)+1,O⟩:Fin L)=w ⟨j,O⟩:=Fx (by change L-1-(j+1)+1=(Fin.rev ⟨j,O⟩).1;rw[Fin.val_rev];dsimp;omega);rw[t,r] at a;exact a
def Kg (m s k a:ℕ):Prop:=if a=0 then um ((2*s+2*k)*m+1) else um ((2*s+2*a)*m+1)/\um ((2*s+2*k+2*a)*m+1)
lemma Mw {m s k a b:ℕ} (_:1<=m) (l:1<=k) (g:a<b) (z:b<k) (e:ul (b-a) k) (p:Kg m s k a) (i:Kg m s k b): ∃ y:Ev (2*k),(∀ j:Fin (2*k),F m (s+(y j).1) (s+(y ⟨(j.1+1)%(2*k),nm _⟩).1))/\ (∀ j:Fin (2*k),let d:Fin (2*k):=⟨(j.1+1)%(2*k),nm _⟩
    (j.1%2=0/\(y d).1=(2*a+2*k-1-(y j).1)%(2*k))\/(j.1%2=1/\(y d).1=(2*b+2*k-1-(y j).1)%(2*k))):=by
 let E:ℕ->ℕ->Prop:=λ u v=>u<2*k/\v<2*k/\F m (s+u) (s+v);have h:∀ c<k,Kg m s k c->∀ u<2*k,E u ((2*c+2*k-1-u)%(2*k)):=λ c hc w u n=>by
  refine ⟨n,nm _,?_⟩;by_cases q:u<2*c
  . rw[show (2*c+2*k-1-u)%(2*k)=2*c-1-u by rw[show 2*c+2*k-1-u=2*k+(2*c-1-u) by omega,gj,mo]];dsimp[F];rw[(O:s+u+(s+(2*c-1-u))+1=2*s+2*c)];dsimp[Kg] at w;rw[if_neg O] at w;exact w.1
  . rw[e_ (O:2*c+2*k-1-u<2*k)];dsimp[F];rw[(O:s+u+(s+(2*c+2*k-1-u))+1=2*s+2*k+2*c)];dsimp[Kg] at w;split_ifs at w with f
    . subst f;simpa using w
    . exact w.2
 rcases Wa k a b l g z e E (h a O p) (h b z i) with ⟨y,t,r⟩;exact ⟨y,λ j=>(t j).2.2,r⟩
lemma M9 (z v w N:ℕ) (e:v<N) (a:w<N) (s:(z+v)%N=(z+w)%N):v=w:=by have:NeZero N:=⟨by omega⟩;have y:=U.mpr s;push_cast at y;have r:=U.mp (add_left_cancel y);rwa[e_ e,e_ a] at r
lemma Q3 (v i N:ℕ) (w:v<N) (hi:i<N-1):(v+1+i)%N≠v:=λ e=>by have:NeZero N:=⟨by omega⟩;have y:=(U (k:=N)).mpr (e.trans (e_ w).symm);have z:=(ZMod.natCast_eq_zero_iff (1+i) N).mp (by push_cast at y ⊢;linear_combination y);have:=Nat.le_of_dvd O z;omega
lemma Qn {m s k a b:ℕ} (hm:1<=m) (hk:2<=k) (u1:a<b) (n:b<k) (P:ul (b-a) k) (ha:Kg m s k a) (hb:Kg m s k b): ∃ e:Ev (2*k-1), ((e ⟨0,O⟩).1=2*a/\(e ⟨2*k-2,O⟩).1=2*b\/(e ⟨0,O⟩).1=2*b/\(e ⟨2*k-2,O⟩).1=2*a)/\ ∀ j:ℕ,(hj:j+1<2*k-1)->F m (s+(e ⟨j,O⟩).1) (s+(e ⟨j+1,hj⟩).1):=by
 rcases Mw hm (O:1<=k) u1 n P ha hb with ⟨y,X,d⟩;let t:Fin (2*k):=⟨2*k-1,O⟩;let w:=y.symm t;have g:(y w).1=2*k-1:=by simp[w,t]
 let x:Fin (2*k-1)->Fin (2*k-1):=λ i=>
  ⟨(y ⟨(w.1+1+i.1)%(2*k),nm _⟩).1,by
   have u0:y ⟨(w.1+1+i.1)%(2*k),nm _⟩≠t:=λ h=>
    Q3 w.1 i.1 (2*k) w.isLt i.isLt (fv ((y.symm_apply_apply _).symm.trans (us y.symm h)))
   have:=(y ⟨(w.1+1+i.1)%(2*k),nm _⟩).isLt;have tN:(y ⟨(w.1+1+i.1)%(2*k),nm _⟩).1≠2*k-1:=λ h=>u0 (Fx h);omega⟩
 let e:=K3 x λ i1 i2 h=>Fx (M9 (w.1+1) i1.1 i2.1 (2*k) O O (us Fin.val (y.injective (Fx (us (Fin.val:Fin (2*k-1)->ℕ) h)))));refine ⟨e,?_,λ j hj=>?_⟩
 . let z:Fin (2*k):=⟨(w.1+(2*k-1))%(2*k),nm _⟩;let q:Fin (2*k):=⟨(w.1+1)%(2*k),nm _⟩;have p:(⟨(z.1+1)%(2*k),nm _⟩:Fin (2*k))=w:=Fx (by dsimp[z];rw[fR _ 1,gc,<- fR,show w.1+(2*k-1)+1=2*k+w.1 by omega,gj,e_ w.isLt]);have L:(e ⟨2*k-2,O⟩).1=(y z).1:=by dsimp[e,K3,x];congr 2;exact Fx (by simp[z,show w.1+1+(2*k-2)=w.1+(2*k-1) by omega])
   have hM:∀ c,c<k->(2*c+2*k-1-(2*k-1))%(2*k)=2*c:=λ c hc=>by rw[show 2*c+2*k-1-(2*k-1)=2*c by omega,mo]
   have G:∀ c v,c<k->v<2*k->(2*k-1:ℕ)=(2*c+2*k-1-v)%(2*k)->v=2*c:=λ c v hc hv u=>by
    by_cases mH:v<2*c
    . rw[show 2*c+2*k-1-v=2*k+(2*c-1-v) by omega,gj,mo] at u;omega
    . rw[mo] at u;omega
   have A:z.1%2=if w.1%2=0 then 1 else 0:=by dsimp[z];rw[Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)];split_ifs <;> omega
   rcases d w with ⟨l,f⟩|⟨l,f⟩
   . refine uq ⟨by change (y q).1=2*a;simpa[q,g,hM a O] using f,?_⟩;rw[if_pos l] at A;rcases d z with ⟨_,_⟩|⟨_,r⟩
     . omega
     . rw[p] at r;rw[L];exact G b _ n (y z).isLt (by simpa[g] using r)
   . refine ur ⟨by change (y q).1=2*b;simpa[q,g,hM b n] using f,?_⟩;rw[if_neg (O:w.1%2≠0)] at A;rcases d z with ⟨_,r⟩|⟨_,_⟩
     . rw[p] at r;rw[L];exact G a _ O (y z).isLt (by simpa[g] using r)
     . omega
 . have he:=X ⟨(w.1+1+j)%(2*k),nm _⟩;rw[show (⟨((w.1+1+j)%(2*k)+1)%(2*k),nm _⟩:Fin (2*k))=⟨(w.1+1+(j+1))%(2*k),nm _⟩ from Fx (by dsimp;rw[fR _ 1,gc,<- fR,Nat.add_assoc])] at he;exact he
def H {a b:ℕ} (h:a=b) (v:Ev a):Ev b:=(Fin.castOrderIso h.symm).toEquiv.trans (v.trans (Fin.castOrderIso h).toEquiv)
lemma Qo {m n:ℕ} (w:1<=m) (hn:2<=n):let k:=(n+1)/2;∀ a b,a<b->b<k->ul (b-a) k->Kg m 0 k a->Kg m 0 k b->J m n:=by
 intro k a b z y v f t;by_cases i:n%2=0
 . rcases Mw w (O:1<=k) z y v f t with ⟨h,r,_⟩;have d:2*k=n:=by dsimp[k];omega
   exact K4 w O (H d h) λ j g=>by simpa[H,e_ (O:j+1<2*k)] using r ⟨j,O⟩
 . have e:2*k-1=n:=(by dsimp[k];omega);rcases Qn w (by dsimp[k];omega) z y v f t with ⟨c,_,s⟩;exact K4 w O (H e c) λ j g=>by simpa[H] using s j O
def V (n c:ℕ):ℕ:=if c%2=1 then (c-1)/2 else (n+c-1)/2
lemma Md {n c:ℕ} (_:1<=n) (hc:c<n):V n c<n:=by dsimp[V];split_ifs <;> omega
lemma Mx (n c:ℕ) (y:n%2=1) (_:1<=n) (w:c<n):(2:Z n)*(V n c:Z n)=c-1:=by
 dsimp[V];split_ifs with hc
 . have v:=us (Nat.cast:ℕ->Z n) (show 2*((c-1)/2)=c-1 by omega);push_cast at v;rwa[fQ (O:1<=c),gF] at v
 . have v:=us (Nat.cast:ℕ->Z n) (show 2*((n+c-1)/2)=n+c-1 by omega);push_cast at v;rwa[fQ (O:1<=n+c),ix,gJ,zero_add,gF] at v
def Ml (m n c:ℕ):Prop:=if c=0 then um (n*m+1) else um (c*m+1)/\um ((n+c)*m+1)
lemma My (n u v:ℕ) [NeZero n] (hu:u<n) (hv:v<n) (w:v%2=1):-((u/2:ℕ):Z n)≠(((v+1)/2:ℕ):Z n):=λ h=>by have:=Nat.le_of_dvd O ((ZMod.natCast_eq_zero_iff (u/2+(v+1)/2) n).mp (by push_cast;linear_combination -h));omega
lemma Qp {m n a b:ℕ} (_:1<=m) (sT:3<=n) (u2:n%2=1) (u8:a<b) (A:b<n) (u5:ul (b-a) n) (ha:Ml m n a) (hb:Ml m n b): ∃ l:Ev n,(l ⟨0,O⟩).1=V n a/\(l ⟨n-1,O⟩).1=V n b/\∀ j:ℕ,(g:j+1<n)->F m (l ⟨j,O⟩).1 (l ⟨j+1,g⟩).1:=by
 have:NeZero n:=⟨by omega⟩;let d:=b-a;let p:ℕ->Z n:=λ j=>if j%2=0 then -((j/2:ℕ):Z n) else (((j+1)/2:ℕ):Z n);let z:ℕ->Z n:=λ j=>(V n a:Z n)+p j*(d:Z n);let e:Fin n->Fin n:=λ j=>⟨(z j.1).val,fN _⟩;have L:=(gK d n).mpr u5;let l:=K3 e λ f i g=>by
  have w:=L.mul_right_cancel (add_left_cancel (ZMod.val_injective n (fv g):z f.1=z i.1));dsimp[p] at w;by_cases G:f.1%2=0 <;> by_cases q:i.1%2=0
  . rw[if_pos G,if_pos q] at w;have k:=U.mp (neg_inj.mp w);rw[mo,mo] at k;exact Fx O
  . rw[if_pos G,if_neg q] at w;exact absurd w (My n f.1 i.1 f.isLt i.isLt O)
  . rw[if_neg G,if_pos q] at w;exact absurd w.symm (My n i.1 f.1 i.isLt f.isLt O)
  . rw[if_neg G,if_neg q] at w;have k:=U.mp w;have:=f.isLt;have:=i.isLt;rw[mo,mo] at k;exact Fx O
 have x:=Mx n a u2 O O;have hd:(d:Z n)=b-a:=by simp[d,fQ u8.le]
 refine ⟨l,?_,?_,λ j g=>?_⟩
 . change (z 0).val=V n a;simp[z,p,ZMod.val_natCast,e_ (Md O (O:a<n))]
 . change (z (n-1)).val=V n b;have v0:=Mx n b u2 O A;have u6:(2:Z n)*(((n-1)/2:ℕ):Z n)=-1:=by
    have rr:=us (Nat.cast:ℕ->Z n) (show 2*((n-1)/2)=n-1 by omega);push_cast at rr;rwa[fQ (O:1<=n),gJ,zero_sub,gF] at rr
   have q:(2:Z n)*z (n-1)=(2:Z n)*(V n b:Z n):=by dsimp[z,p];rw[if_pos (by omega:(n-1)%2=0)];linear_combination x-(d:Z n)*u6+hd-v0
   have v1:=(gK 2 n).mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr λ h=>by obtain ⟨t,ht⟩:=h;omega);rw[v1.mul_left_cancel q,ZMod.val_natCast_of_lt (Md O A)]
 . have X:∀ c<n,Ml m n c->∀ u v,u<n->v<n->((u+v+1:ℕ):Z n)=c->F m u v:=λ c u7 r u v hu hv P=>by
    have k:=U.mp P;rw[e_ u7] at k;have y:=(Nat.div_add_mod (u+v+1) n).symm;rw[k] at y;have hq:(u+v+1)/n<2:=Nat.div_lt_of_lt_mul O;dsimp[F];dsimp[Ml] at r;by_cases u0:(u+v+1)/n=0
    . rw[u0,mul_zero,zero_add] at y;by_cases s:c=0;subst s;omega;rw[if_neg s] at r;rw[y];exact r.1
    . have u9:(u+v+1)/n=1:=Nat.le_antisymm (Nat.le_of_lt_succ hq) (Nat.pos_of_ne_zero u0);rw[u9,mul_one] at y;by_cases s:c=0;subst s;rw[if_pos rfl] at r;rwa[y,add_zero];rw[if_neg s] at r;rw[y];exact r.2
   have u3:((e ⟨j,O⟩:ℕ):Z n)=z j:=ZMod.natCast_zmod_val _;have u1:((e ⟨j+1,g⟩:ℕ):Z n)=z (j+1):=ZMod.natCast_zmod_val _;by_cases u4:j%2=0
   . refine X b A hb _ _ (fN _) (fN _) ?_;change (((e ⟨j,O⟩:ℕ)+(e ⟨j+1,g⟩:ℕ)+1:ℕ):Z n)=b;push_cast;rw[u3,u1];dsimp[z,p];rw[if_pos u4,if_neg (by omega:(j+1)%2≠0),show (j+1+1)/2=j/2+1 by omega];push_cast;linear_combination x+hd
   . refine X a O ha _ _ (fN _) (fN _) ?_;change (((e ⟨j,O⟩:ℕ)+(e ⟨j+1,g⟩:ℕ)+1:ℕ):Z n)=a;push_cast;rw[u3,u1];dsimp[z,p];rw[if_neg u4,if_pos (by omega:(j+1)%2=0)];linear_combination x
lemma K9 {m t n:ℕ} (u:1<=m) (v:Ev t) (c:∀ j:ℕ,(s:j+1<t)->F m (v ⟨j,O⟩).1 (v ⟨j+1,s⟩).1) (w:Ev (n-t)) (b:∀ j:ℕ,(s:j+1<n-t)->F m (t+(w ⟨j,O⟩).1) (t+(w ⟨j+1,s⟩).1)) (ht:1<=t) (p:t<n) (l:F m (v ⟨t-1,O⟩).1 (t+(w ⟨0,O⟩).1)):J m n:=by
 let val:Fin n->ℕ:=λ i=>if k:i.1<t then (v ⟨i.1,k⟩).1 else t+(w ⟨i.1-t,O⟩).1;have q:∀ i,val i<n:=λ i=>by dsimp[val];split_ifs with k;exact lt_trans (v _).isLt p;have:=(w ⟨i.1-t,O⟩).isLt;omega
 let a:Fin n->Fin n:=λ i=>⟨val i,q i⟩;refine K4 u O (K3 a λ f d h=>by
  have z:=fv h;dsimp[a,val] at z;by_cases e:f.1<t <;> by_cases r:d.1<t
  . rw[dif_pos e,dif_pos r] at z;exact Fx (us (Fin.val:Fin t->ℕ) (v.injective (Fx z)))
  . rw[dif_pos e,dif_neg r] at z;have:=(v ⟨f.1,e⟩).isLt;omega
  . rw[dif_neg e,dif_pos r] at z;have:=(v ⟨d.1,r⟩).isLt;omega
  . rw[dif_neg e,dif_neg r] at z;have g:=fv (w.injective (Fx (by omega:(w ⟨f.1-t,O⟩).1=(w ⟨d.1-t,O⟩).1)));dsimp at g;exact Fx O)
  λ j s=>?_;dsimp[K3,a,val]
 by_cases y:j+1<t
 . rw[dif_pos (O:j<t),dif_pos y];exact c j y
 . by_cases x:j+1=t
   . rw[dif_pos (O:j<t),dif_neg y,show (⟨j,O⟩:Fin t)=⟨t-1,O⟩ from Fx (by dsimp;omega),show (⟨j+1-t,O⟩:Fin (n-t))=⟨0,O⟩ from Fx (by dsimp;omega)];exact l
   . rw[dif_neg (O:¬ j<t),dif_neg y,show (⟨j+1-t,O⟩:Fin (n-t))=⟨(j-t)+1,O⟩ from Fx (by dsimp;omega)];exact b (j-t) O
def Kk (m s k a:ℕ):uj:=if a==0 then R ((2*s+2*k)*m+1) else R ((2*s+2*a)*m+1)&&R ((2*s+2*k+2*a)*m+1)
lemma Kh {m s k a:ℕ} (_:1<=m) (z:(2*s+2*k+2*a)*m+1<=52001) (h:Kk m s k a=true):Kg m s k a:=by
 dsimp[Kk] at h;dsimp[Kg];split_ifs at h with v
 . obtain rfl:a=0:=by simpa using v
   rw[if_pos rfl];exact M O h
 . rw[if_neg (by simpa using v:a≠0)];rcases D h with ⟨w,y⟩
   have:=mm m (2*s+2*a) (2*s+2*k+2*a);exact ⟨M O w,M z y⟩
def Ks (m n c:ℕ):uj:=if c==0 then R (n*m+1) else R (c*m+1)&&R ((n+c)*m+1)
lemma Ky {m n c:ℕ} (z:c<n) (hb:2*n*m+1<=52001) (h:Ks m n c=true):Ml m n c:=by
 dsimp[Ks] at h;dsimp[Ml];split_ifs at h with v
 . obtain rfl:c=0:=by simpa using v
   rw[if_pos rfl];have:=mm m (n) (2*n);exact M O h
 . rw[if_neg (by simpa using v:c≠0)];rcases D h with ⟨w,y⟩
   have:=mm m (c) (2*n);have:=mm m (n+c) (2*n);exact ⟨M O w,M O y⟩
def Kd (n c:ℕ):ℕ:=if c%2==1 then (c-1)/2 else (n+c-1)/2
lemma Mz (n c:ℕ):Kd n c=V n c:=by dsimp[Kd,V];simp
def Kt (m s k a b:ℕ):uj:=if k==0 then false else if k==1 then R ((2*s+2)*m+1) else a<b&&b<k&&Kk m s k a&&Kk m s k b&&Kl 24 (b-a) k
lemma Kz {m s k a b:ℕ} (y:1<=m) (d:1<=k) (p:(2*s+4*k-2)*m+1<=52001) (h:Kt m s k a b=true): ∀ u<2*k,∃ p_:Ev (2*k),(p_ ⟨2*k-1,O⟩).1=u/\∀ j:ℕ,(z:j+1<2*k)->F m (s+(p_ ⟨j,O⟩).1) (s+(p_ ⟨j+1,z⟩).1):=by
 intro u q;dsimp[Kt] at h;rw[if_neg (by simp;omega)] at h;by_cases w:k=1
 . subst w;simp only[beq_self_eq_true,↓reduceIte] at h;have c:F m s (s+1):=by dsimp[F];rw[show s+(s+1)+1=2*s+2 by ring];exact M (by simpa[(O:2*s+4*1-2=2*s+2)] using p) h
   rcases (O:u=0\/u=1) with rfl|rfl <;> [exact ⟨⟨λ i=>⟨1-i.1,O⟩,λ i=>⟨1-i.1,O⟩,λ i=>Fx (by have:=i.isLt;dsimp;omega),λ i=>Fx (by have:=i.isLt;dsimp;omega)⟩,rfl,λ j z=>by have:j=0:=O;subst this;change F m (s+1) (s+0);exact Qh c⟩;exact ⟨Equiv.refl (Fin 2),rfl,λ j z=>by have:j=0:=O;subst this;change F m (s+0) (s+1);exact c⟩]
 . rw[if_neg (by simp[w])] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨f,t⟩,g⟩,l⟩,e⟩
   have:=mm m (2*s+2*k+2*a) (2*s+4*k-2);have:=mm m (2*s+2*k+2*b) (2*s+4*k-2);rcases Mw y d f t (Ke 24 _ k e) (Kh y O g) (Kh y O l) with ⟨x,r,_⟩;exact Wb d (λ u v=>F m (s+u) (s+v)) (λ _ _ _ _ n=>n) ⟨x,r⟩ u q
def M0 (m n a b:ℕ):uj:=let k:=(n+1)/2;a<b&&b<k&&Kk m 0 k a&&Kk m 0 k b&&Kl 24 (b-a) k
lemma Q4 {m n a b:ℕ} (w:1<=m) (hn:3<=n) (hb:2*n*m+1<=52001) (h:M0 m n a b=true):J m n:=by
 dsimp[M0] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨y,e⟩,z⟩,r⟩,v⟩;let k:=(n+1)/2
 have:=mm m (2*0+2*((n+1)/2)+2*a) (2*n);have:=mm m (2*0+2*((n+1)/2)+2*b) (2*n);exact Qo w O a b y e (Ke 24 _ k v) (Kh w O z) (Kh w O r)
def M1 (m n a b:ℕ):uj:=m%2==0&&n%2==1&&a<b&&b<n&&Ks m n a&&Ks m n b&&Kl 24 (b-a) n
lemma Q5 {m n a b:ℕ} (y:1<=m) (f:3<=n) (z:2*n*m+1<=52001) (h:M1 m n a b=true):J m n:=by dsimp[M1] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨⟨⟨_,c⟩,e⟩,v⟩,r⟩,t⟩,w⟩;rcases Qp y f (by simpa using c) e v (Ke 24 _ n w) (Ky O z r) (Ky v z t) with ⟨d,_,_,s⟩;exact K4 y O d s
def K0 (m n a b:ℕ):uj:=4<=n&&n%2==0&&m%2==0&&let v:=n-1;a<b&&b<v&&Ks m v a&&Ks m v b&&(R ((Kd v a+n)*m+1)||R ((Kd v b+n)*m+1))&&Kl 24 (b-a) v
lemma Qa {m n a b:ℕ} (l:1<=m) (hn:4<=n) (hb:2*n*m+1<=52001) (h:K0 m n a b=true):J m n:=by
 dsimp[K0] at h;simp only[ad,dq,bq] at h;rcases h with ⟨⟨⟨_,hne⟩,_⟩,⟨⟨⟨⟨⟨x,r⟩,A⟩,X⟩,u⟩,g⟩⟩;have d:2*(n-1)*m+1<=52001:=(by have:=mm m (2*(n-1)) (2*n);omega);rcases Qp l (O:3<=n-1) O x r (Ke 24 _ (n-1) g) (Ky O d A) (Ky r d X) with ⟨z,h0,t,w⟩;let v:Ev (n-(n-1)):=Equiv.refl _;have f:∀ j:ℕ,(y:j+1<n-(n-1))->F m ((n-1)+(v ⟨j,O⟩).1) ((n-1)+(v ⟨j+1,y⟩).1):=λ _ y=>by omega
 have P:∀ (e:Ev (n-1)) c,c<n-1->(e ⟨(n-1)-1,O⟩).1=V (n-1) c->
   (∀ j:ℕ,(y:j+1<n-1)->F m (e ⟨j,O⟩).1 (e ⟨j+1,y⟩).1)->
   R ((Kd (n-1) c+n)*m+1)=true->J m n:=λ e c p k i hi=>by
  have:=Md (O:1<=n-1) p;have:=C m (show Kd (n-1) c+n<=2*n by rw[Mz];omega);have L:F m (e ⟨(n-1)-1,O⟩).1 ((n-1)+(v ⟨0,O⟩).1):=by rw[k,show (n-1)+(v ⟨0,O⟩).1=n-1 by simp[v]];dsimp[F];rw[show V (n-1) c+(n-1)+1=Kd (n-1) c+n by rw[Mz];omega];exact M O hi
  exact K9 l e i v f O O L
 rcases Qt u with G|q
 . rcases Mv (s:=0) z (λ j y=>by simpa using w j y) with ⟨u0,hr,u1⟩
   exact P u0 a O (by have:=(hr O).2;simpa[h0] using fv this) (λ j y=>by simpa using u1 j y) G
 . exact P z b r t w q
def K1 (m n a b u:ℕ):uj:=3<=n&&n%2==1&&u<n-1&&Kt m 0 ((n-1)/2) a b&&R ((u+(n-1)+1)*m+1)
lemma M2 {m n a b u:ℕ} (z:1<=m) (hn:3<=n) (hb:2*n*m+1<=52001) (h:K1 m n a b u=true):J m n:=by
 dsimp[K1] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨_,y⟩,d⟩,t⟩,c⟩;have qB:n%2=1:=(by simpa using y);set k:=(n-1)/2;have e:2*k=n-1:=O;have:=mm m (2*0+4*k-2) (2*n);have:=mm m (u+(n-1)+1) (2*n);rcases Kz z (O:1<=k) O t u O with ⟨f,r,g⟩
 let v:=H e f;let w:Ev (n-(n-1)):=Equiv.refl _;have s:F m (v ⟨(n-1)-1,O⟩).1 ((n-1)+(w ⟨0,O⟩).1):=by
  have:(v ⟨(n-1)-1,O⟩).1=u:=by dsimp[v,H];simpa[show (⟨(n-1)-1,O⟩:Fin (2*k))=⟨2*k-1,O⟩ from Fx (by dsimp;omega)] using r
  rw[this];simpa[F,w] using M O c
 exact K9 z v (λ j hj=>by simpa[v,H] using g j O) w (λ _ _=>by omega) O O s
def Ki (m n w fa z e y u a:ℕ):uj:=let v:=2*w+a;4<=n&&n%2==0&&1<=w&&w<n/2&&u<2*w&&v<n&&Kt m 0 w fa z&&Kt m (2*w) (n/2-w) e y&&R ((u+v+1)*m+1)
lemma Mf {m n w fa A X G u e:ℕ} (s:1<=m) (hn:4<=n) (hb:2*n*m+1<=52001) (h:Ki m n w fa A X G u e=true):J m n:=by
 dsimp[Ki] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_,a⟩,d⟩,L⟩,k⟩,jS⟩,q⟩,l⟩,P⟩;have sS:n%2=0:=(by simpa using a);set i:=n/2-w;have b:2*i=n-2*w:=O;have:=mm m (2*0+4*w-2) (2*n);have:=mm m (2*(2*w)+4*i-2) (2*n);have:=mm m (u+(2*w+e)+1) (2*n);rcases Kz s d O q u k with ⟨r,c,t⟩;rcases Kz s (O:1<=i) O l e O with ⟨u0,f,u1⟩;rcases Mv u0 u1 with ⟨z,g,y⟩;let v:=H b z;have x:F m (r ⟨2*w-1,O⟩).1 (2*w+(v ⟨0,O⟩).1):=by rw[c,show (v ⟨0,O⟩).1=e by dsimp[v,H];exact (fv (g O).1).trans f];exact M O P
 exact K9 s r (λ j p=>by simpa using t j p) v (λ j p=>by simpa[v,H] using y j O) O O x
def K2 (m n w fa a e y r u:ℕ):uj:=let z:=(n-2*w+1)/2;let v:=2*w+(if r==0 then 2*e else 2*y);5<=n&&n%2==1&&1<=w&&w<n/2&&2<=z&&e<y&&y<z&&u<2*w&&Kt m 0 w fa a&&Kk m (2*w) z e&&Kk m (2*w) z y&&Kl 24 (y-e) z&&R ((u+v+1)*m+1)
lemma Qb {m n y fa b1 l j ep u:ℕ} (e:1<=m) (_:5<=n) (hb:2*n*m+1<=52001) (h:K2 m n y fa b1 l j ep u=true):J m n:=by
 dsimp[K2] at h;simp only[ad,dq] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,q⟩,P⟩,u7⟩,L⟩,u0⟩,G⟩,u2⟩,u5⟩,u4⟩,u6⟩,X⟩,k⟩;have qB:n%2=1:=(by simpa using q);set z:=(n-2*y+1)/2;have g:2*z-1=n-2*y:=by dsimp[z];omega
 have:=mm m (2*0+4*y-2) (2*n);have:=mm m (2*(2*y)+2*z+2*l) (2*n);have:=mm m (2*(2*y)+2*z+2*j) (2*n);rcases Qn e L u0 G (Ke 24 _ z X) (Kh e O u4) (Kh e O u6) with ⟨u8,d,u9⟩
 have hc:∀ w<2*z-1,((u8 ⟨0,O⟩).1=w\/(u8 ⟨2*z-2,O⟩).1=w)->F m u (2*y+w)->J m n:=λ w _ he p=>by
  rcases Kz e P O u5 u u2 with ⟨x,c,r⟩;rcases he with u3|f
  . let v:=H g u8;exact K9 e x (λ t a=>by simpa using r t a) v (λ t a=>by simpa[v,H] using u9 t O) O O (by rw[c];simpa[v,H,u3] using p)
  . rcases Mv u8 u9 with ⟨b,hr,i⟩;let v:=H g b
    have u1:(v ⟨0,O⟩).1=w:=by change (b ⟨0,O⟩).1=w;exact (fv (hr O).1).trans f
    exact K9 e x (λ t a=>by simpa using r t a) v (λ t a=>by simpa[v,H] using i t O) O O (by rw[c,u1];exact p)
 by_cases s:ep=0
 . subst s;simp only[beq_self_eq_true,↓reduceIte] at k;have:=mm m (u+(2*y+2*l)+1) (2*n);exact hc (2*l) O (by rcases d with ⟨A,_⟩|⟨_,h2⟩ <;> [exact uq A;exact ur h2]) (M O k)
 . rw[if_neg (by simp[s])] at k;have:=mm m (u+(2*y+2*j)+1) (2*n);exact hc (2*j) O (by rcases d with ⟨_,h2⟩|⟨A,_⟩ <;> [exact ur h2;exact uq A]) (M O k)
def Kq (X j:ℕ):ℕ:=(X>>>(7*j))&&&127
def Qq (m n X:ℕ):uj:=K 7 0 ((1<<<n)-1) (λ j=>Kq X j<n&&(j==0||R ((Kq X (j-1)+Kq X j+1)*m+1)))&&K 7 0 ((1<<<n)-1) (λ i=>K 7 0 ((1<<<i)-1) (λ j=>Kq X i !=Kq X j))
lemma Qr (m n:ℕ) (d:1<=m) (k:1<=n) (b:n<=128) (hb:2*n*m+1<=52001) (X:ℕ) (h:Qq m n X=true):J m n:=by
 rcases D h with ⟨s,i⟩;have y:∀ j<n,Kq X j<n:=λ j z=>by have v:=Q 7 0 ((1<<<n)-1) _ s j O (Y z);rw[Nz] at v;exact of_decide_eq_true (D v).1
 have e:=K5 n b (Kq X) i;refine K4 d k (K3 (λ j=>⟨Kq X j.1,y j.1 j.isLt⟩) λ r t g=>?_) λ j z=>?_
 . have a:=fv g;exact Fx (by rcases lt_trichotomy r.1 t.1 with c|w|f;exact absurd a.symm (e _ _ c t.isLt);exact w;exact absurd a (e _ _ f r.isLt))
 . have v:=Q 7 0 ((1<<<n)-1) _ s (j+1) O (Y z);rw[Nz] at v;have w:=(D v).2;rw[show (j+1==0)=false by simp] at w;simp only[Bool.false_or] at w;dsimp[K3];have:=y j O;have:=y (j+1) z;have:=mm m (Kq X j+Kq X (j+1)+1) (2*n);exact M O w
def Km (G v:ℕ):ℕ:=(G>>>(8*v))&&&255
def Ku (m n G w:ℕ):uj:=let r:=w/n;let c:=w%n;let v:=Km G w;v< m*n&&(if c+1<n then Kl 16 (v+1) (Km G (w+1)+1) else true)&&(if r+1< m then Kl 16 (v+1) (Km G (w+n)+1) else true)
def Qs (m n G:ℕ):uj:=K 7 0 ((1<<<(m*n))-1) (Ku m n G)&&K 7 0 ((1<<<(m*n))-1) (λ i=>K 7 0 ((1<<<i)-1) (λ j=>Km G i !=Km G j))
lemma Wc (m n:ℕ) (_:1<=m) (k:1<=n) (u1:m*n<=128) (G:ℕ) (h:Qs m n G=true):J m n:=by
 rcases D h with ⟨hg,hd⟩;have z:∀ y< m*n,Ku m n G y=true:=λ y A=>by simpa using Q 7 0 ((1<<<(m*n))-1) (Ku m n G) hg y O (Y A)
 have u0:∀ y< m*n,Km G y< m*n:=λ y A=>by have v:=z y A;dsimp[Ku] at v;exact of_decide_eq_true (D (D v).1).1
 have u:=K5 (m*n) u1 (Km G) hd;let w:uT m n->Fin (m*n):=λ p=>⟨Km G (p.1.1*n+p.2.1),u0 _ (by nlinarith [p.1.isLt,p.2.isLt])⟩;have L:uu w:=λ p q he=>by
  have P:=fv he;have i:p.1.1*n+p.2.1=q.1.1*n+q.2.1:=by rcases lt_trichotomy (p.1.1*n+p.2.1) (q.1.1*n+q.2.1) with t|l|h3;exact absurd P.symm (u _ _ t (by nlinarith [q.1.isLt,q.2.isLt]));exact l;exact absurd P (u _ _ h3 (by nlinarith [p.1.isLt,p.2.isLt]))
  have t:p.1.1=q.1.1:=(by rw[<- Kr (a:=p.1.1) k p.2.isLt,i,Kr (a:=q.1.1) k q.2.isLt]);exact Prod.ext (Fx t) (Fx (by rw[t] at i;omega))
 refine ⟨Mm w L,λ p q X=>?_⟩;change ul ((w p:ℕ)+1) ((w q:ℕ)+1);rcases X with ⟨j,v⟩|⟨v,j⟩
 . have g:∀ r b f,r< m->b<n->f<n->b+1=f->ul (Km G (r*n+b)+1) (Km G (r*n+f)+1):=λ r b f u2 s nD x=>by
    have me:=z (r*n+b) (by nlinarith);dsimp[Ku] at me;rw[Kr (a:=r) k s,Qi (a:=r) s] at me;have t:=(D (D me).1).2;rw[if_pos O] at t;rw[(O:r*n+f=r*n+b+1)];exact Ke 16 _ _ t
   rcases v with h|h <;> [simpa[w,j.symm] using g p.1.1 p.2.1 q.2.1 p.1.isLt p.2.isLt q.2.isLt h;exact gi.mp (by simpa[w,j.symm] using g p.1.1 q.2.1 p.2.1 p.1.isLt q.2.isLt p.2.isLt h)]
 . have g:∀ c e d,c<n->e< m->d< m->e+1=d->ul (Km G (e*n+c)+1) (Km G (d*n+c)+1):=λ c e d s u2 hr2 x=>by
    have me:=z (e*n+c) (by nlinarith);dsimp[Ku] at me;rw[Kr (a:=e) k s,Qi (a:=e) s] at me;have l:=(D me).2;rw[if_pos O] at l;rw[show d*n+c=e*n+c+n by subst x;ring];exact Ke 16 _ _ l
   rcases j with h|h <;> [simpa[w,v.symm] using g p.2.1 p.1.1 q.1.1 p.2.isLt p.1.isLt q.1.isLt h;exact gi.mp (by simpa[w,v.symm] using g p.2.1 q.1.1 p.1.1 p.2.isLt q.1.isLt p.1.isLt h)]
def M3:uk (ℕ × ℕ × uj × ℕ):=[
(7,14,false,0x18c0a2838802086841618480),
(7,26,false,0xb901a1008e320879806185921220a8c0a583942628880),
(8,14,false,0x4870818283100858c0228680),
(11,13,true,0x2808806182840e08480),
(11,17,true,0x20484021838a0608280),
(11,22,false,0xa88125088e1e406921618084060828c2628380),
(13,13,false,0xc16004820e10286062008a),
(13,14,false,0x68a02201860a10382120058c),
(13,16,true,0xc0424583101c20a0214300),
(13,17,true,0xc161808412202820628380),
(13,22,false,0x39022182842638482065068a02207922a30580),
(16,19,false,0x4849106086080c3838d161080a0214780),
(19,19,false,0x4858c22102901a28088061878e0e08480),
(19,28,false,0x265048e1e602862210c881a4039a0648a8236305960228b80),
(19,31,false,0x607920a181941278d8c1670e8a0220a822638c84225839a1a40b80),
(19,37,false,0x222e402862210e9c465808a2650688064858c2a90d9e120839a3e80c8e1e61080),
(19,38,false,0xb9022182a23a1039a1a289944a08d8c12781a42a4859c46580883e80c8e1e61080),
(22,24,false,0x2e54486104c592281c516201070d02446021e14180),
(28,28,false,0x28487860620d97320468a16582052044a8218247072668c00),
(28,31,false,0x6c9080c0ca192e0468a165820538448070454e931c3048f3c68c00),
(31,31,false,0x68c90265869c2e30e9e1e50a8e3648898162808806182840e08480),
(31,62,false,0x15ac02b94a80e986a26e801884a10f9c26e1e941e68c8a46402866a58eb462093a45a390b03648bba22a9d9e1661cbc2ad978c12c9980),
(32,32,false,0x34305891074b8e0a0879422480863e6cb1520101871a78e0a3260980),
(32,52,false,0x64bd0821e144232e50e8e0681811248998b18b831f080483148b0d09269d4950e7869656956a63664c285428e00),
(35,35,false,0x7858e360879a0628fa20e589862e4809c1a10c9012810882a502982230e80),
(37,37,false,0x203630a921e60e844688c9c265069a0e20f82023908612781a416588902e28280),
(38,38,false,0x12a12c40c1f2470f190634d811e11222181ca9312283203a68b88288c28b2208700),
(38,53,false,0x2c466828e405c8a95a741244cc059e108579b1a70f921419583323c0a720584a530d188c08a91075ca0a9464cc980),
(43,43,false,0xa8da4064908c1278a8e1e212820e80f9402586a63268984227148a16613862e402a83a89180),
(47,47,false,0x4138a42104a81e501963670a822e8089a16382a652211ac5a88992327868c3e60e860eb95a402a9280),
(58,58,false,0x1a2e4c4052c5020c9f2edda81045820e269578716342b152adc226470a30666dca12a0c90f34a8e861845b2d3c604a04e91180),
(58,64,false,0x6ead18d0a714103205db12674faf0e45e8e14c821474a52be5c20abf4090617680831b60e0b267285535242c783669c4ad348963c3079b00),
(64,104,false,0xc931d101006dd544ae4b2ce4ece180585523f96c3d6f7945c688128b1a76785875976232ec3828d36d4408458a3c63aa3f6a6253caf1d6afcd05815be6cd06070a8a6c050e3855422ce96b243e72a6ea7a6ccb923c9108f6c30480),
(76,76,false,0x8ad582a5ed9e4b5308aa466e168e0c4a3832e9e22e58ac80818998be92450ca903ddb96460d017a894136e15a0a80e8e9f390d1960852325046609b7e8038d1624f00),
(7,16,true,0x180050210103),
(11,16,true,0x1c20a02144820620300),
(14,14,false,0x686020038c042c18a0824288)
]
def Qc:ℕ:=0x110007020d06030a1308090c051001120b040f0e
def M4:ℕ:=0x2069085d4a33043f02030e315c5740375417062d561b3a677623165f18393e1374053c4f2e551c53361f262500712a350a47663d14071a0b247510194e093263500d28295e736e21620f38492c4b72016c456a611e510c2b4c4d341d4859781142412277703b126b5a653027525b646f602f466d5843441568
def M5:uk (ℕ × ℕ × ℕ):=[(4,5,Qc),(11,11,M4)]
def Mg (p:ℕ × ℕ × uj × ℕ):uj:=let (m,n,sw,X):=p;let a:=if sw then n else m;let b:=if sw then m else n;1<=a&&1<=b&&b<=128&&2*b*a+1<=52001&&Qq a b X
lemma Qd:M3.all Mg=true:=by decide +kernel
lemma Qe:M5.all (λ g=>1<=g.1&&1<=g.2.1&&g.1*g.2.1<=128&&Qs g.1 g.2.1 g.2.2)=true:=by decide +kernel
def Mh (m n:ℕ):uj:=M5.any (λ g=>g.1==m&&g.2.1==n)||M3.any (λ p=>p.1==m&&p.2.1==n)
lemma Qf {m n:ℕ} (h:Mh m n=true):J m n:=by
 rcases Qt h with d|c
 . rcases List.any_eq_true.mp d with ⟨⟨r,b,s⟩,a,w⟩;simp only[uo,beq_iff_eq] at w;rcases w with ⟨rfl,rfl⟩
   have v:=gA.mp Qe ⟨r,b,s⟩ a;simp only[ad,dq] at v;exact Wc r b v.1.1.1 v.1.1.2 v.1.2 s v.2
 . rcases List.any_eq_true.mp c with ⟨⟨z,e,t,X⟩,a,w⟩;simp only[uo,beq_iff_eq] at w;rcases w with ⟨rfl,rfl⟩
   have v:=gA.mp Qd ⟨z,e,t,X⟩ a;simp only[Mg,uo,decide_eq_true_eq] at v;by_cases y:t;subst y;simp only[ite_true] at v;exact Qg (Qr e z v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2 X v.2);simp only[y,up,↓reduceIte] at v;exact Qr z e v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2 X v.2
def Kv (m n v b:ℕ):Option ℕ:=
 if v==1&&M0 m n (b&&&31) ((b>>>5)&&&31) then some 14
 else if v==2&&M1 m n (b&&&63) ((b>>>6)&&&63) then some 16
 else if v==3&&K0 m n (b&&&63) ((b>>>6)&&&63) then some 16
 else if v==4&&K1 m n (b&&&63) ((b>>>6)&&&63) ((b>>>12)&&&31) then some 21
 else if v==5&&Ki m n (b&&&63) ((b>>>6)&&&31) ((b>>>11)&&&63) ((b>>>17)&&&63) ((b>>>23)&&&63) ((b>>>29)&&&7) ((b>>>32)&&&15) then some 40
 else if v==6&&K2 m n (b&&&63) ((b>>>6)&&&31) ((b>>>11)&&&63) ((b>>>17)&&&63) ((b>>>23)&&&63) ((b>>>29)&&&1) ((b>>>30)&&&15) then some 38
 else if v==7&&Ki m n 1 0 0 (b&&&63) ((b>>>6)&&&63) ((b>>>12)&&&1) ((b>>>13)&&&15) then some 21
 else none
lemma M6 {m n r b w:ℕ} (hm:3<=m) (s:3<=n) (z:2*n*m+1<=52001) (h:Kv m n r b=some w):J m n:=by
 dsimp[Kv] at h;split_ifs at h with c j f g d k i
 . exact Q4 O s z (D c).2
 . exact Q5 O s z (D j).2
 . have e:=(D f).2;have y:4<=n:=by simp only[K0,uo,decide_eq_true_eq] at e;exact e.1.1.1
   exact Qa O y z e
 . exact M2 O s z (D g).2
 . have v:=(D d).2;have y:4<=n:=by simp only[Ki,uo,decide_eq_true_eq] at v;exact v.1.1.1.1.1.1.1.1
   exact Mf O y z v
 . have a:=(D k).2;have t:5<=n:=by simp only[K2,uo,decide_eq_true_eq] at a;exact a.1.1.1.1.1.1.1.1.1.1.1.1
   exact Qb O t z a
 . have v:=(D i).2;have y:4<=n:=by simp only[Ki,uo,decide_eq_true_eq] at v;exact v.1.1.1.1.1.1.1.1
   exact Mf O y z v
def Ma (m n v:ℕ):Option ℕ:=
 if !(3<=m&&m<=n&&m*n<25000) then some v
 else if (v&&&15)==0 then if Mh m n then some (v>>>4) else none
 else if ((v>>>3)&&&1)==0 then match Kv m n (v&&&7) (v>>>4) with|none=>none|some w=>some (v>>>w)
 else match Kv n m (v&&&7) (v>>>4) with|none=>none|some w=>some (v>>>w)
lemma M7 {m n v d:ℕ} (e:3<=m) (s:m<=n) (b:m*n<25000) (h:Ma m n v=some d):J m n:=by
 dsimp[Ma] at h;have t:(3<=m&&m<=n&&m*n<25000)=true:=by simp[e,s,b]
 rw[t] at h;simp only[Bool.not_true,up,↓reduceIte] at h;have a:2*n*m+1<=52001:=(by have:2*n*m=2*(m*n):=(by ring);omega);have r:2*m*n+1<=52001:=(by have:2*m*n=2*(m*n):=(by ring);omega);by_cases z:(v&&&15==0)=true
 . rw[if_pos z] at h;split_ifs at h with c;exact Qf c
 . rw[if_neg z] at h;by_cases y:((v>>>3)&&&1==0)=true
   . rw[if_pos y] at h;cases w:Kv m n (v&&&7) (v>>>4) with|none=>rw[w] at h;cases h|some _=>exact M6 e O a w
   . rw[if_neg y] at h;cases w:Kv n m (v&&&7) (v>>>4) with|none=>rw[w] at h;cases h|some _=>exact Qg (M6 O e r w)
def Kc (e:K6) (z y a:ℕ):uS->ℕ->ℕ
|[],v=>v
|b :: r,v=>if v==0 then 0 else if a<b then if !T.testBit (b-a) then Kc e z y a r v else let w:=(((y&&&(z>>>b))>>>(b+1))<<<(b+1))&&&v;let s:=if w==0 then v else match K7 e (b-a) with|none=>v|some t=>v^^^(w&&&t);Kc e z y a r s else Kc e z y a r v
lemma Kn (r a k:ℕ):∀ c v,v.testBit k=true->(Kc B r (r>>>a) a c v).testBit k=false->∃ b∈c,a<b/\b<k/\ul (b-a) k/\r.testBit (a+k)=true/\r.testBit (b+k)=true
|[],v,s,w=>by simp[Kc] at w;rw[s] at w;cases w
|b :: c,v,s,w=>by
 dsimp[Kc] at w;by_cases n:(v==0)=true
 . rw[if_pos n] at w;obtain rfl:v=0:=by simpa using n
   simp at s
 . rw[if_neg n] at w;by_cases g:a<b
   . rw[if_pos g] at w;by_cases f:(!T.testBit (b-a))=true
     . rw[if_pos f] at w;rcases Kn r a k c v s w with ⟨L,P,h⟩;exact ⟨L,List.mem_cons_of_mem _ P,h⟩
     . rw[if_neg f] at w;set y:=(((r>>>a&&&(r>>>b))>>>(b+1))<<<(b+1))&&&v;set t:=if y==0 then v else match K7 B (b-a) with|none=>v|some i=>v^^^(y&&&i)
       by_cases p:t.testBit k=true
       . rcases Kn r a k c t p w with ⟨L,P,h⟩;exact ⟨L,List.mem_cons_of_mem _ P,h⟩
       . have z:=gG.mpr p;dsimp[t] at z;by_cases l:(y==0)=true
         . rw[if_pos l,s] at z;cases z
         . rw[if_neg l] at z;cases d:K7 B (b-a) with
          |none=>rw[d,s] at z;cases z
          |some i=>
            rw[d,ia,s] at z
            have j:(y&&&i).testBit k=true:=by cases hc:(y&&&i).testBit k <;> simp_all
            rw[fW] at j;rcases D j with ⟨e,u⟩;dsimp[y] at e;rw[fW,fS] at e;rcases D e with ⟨x,_⟩;rcases D x with ⟨q,m⟩;have G:b+1<=k:=of_decide_eq_true q;rw[gm,show b+1+(k-(b+1))=k by omega,fW,gm,gm] at m;rcases D m with ⟨A,P⟩;exact ⟨b,by simp,g,by omega,Q1 d u,A,P⟩
   . rw[if_neg g] at w;rcases Kn r a k c v s w with ⟨L,P,h⟩;exact ⟨L,List.mem_cons_of_mem _ P,h⟩
def Kj (w:K6) (v:ℕ):uS->ℕ->ℕ|[],rem=>rem|a :: as,rem=>if rem==0 then 0 else Kj w v as (Kc w v (v>>>a) a as rem) lemma Mi (w k:ℕ):∀ As v,(∀ x∈As,(x=0\/w.testBit x=true)/\x<256)->v.testBit k=true->(Kj B w As v).testBit k=false-> ∃ a b,a<b/\b<k/\a<256/\b<256/\ul (b-a) k/\(a=0\/w.testBit a=true)/\w.testBit b=true/\w.testBit (a+k)=true/\w.testBit (b+k)=true
|[],v,_,s,y=>by simp[Kj] at y;rw[s] at y;cases y
|a :: t,v,z,s,y=>by
 have r:∀ x∈t,(x=0\/w.testBit x=true)/\x<256:=λ x l=>z x (List.mem_cons_of_mem _ l);dsimp[Kj] at y;by_cases f:(v==0)=true
 . rw[if_pos f] at y;obtain rfl:v=0:=by simpa using f
   simp at s
 . rw[if_neg f] at y;by_cases g:(Kc B w (w>>>a) a t v).testBit k=true
   . exact Mi w k t _ r g y
   . rcases Kn w a k t v s (gG.mpr g) with ⟨b,c,i,e,d,h,n⟩
     have j:w.testBit b=true:=by rcases (r b c).1 with rfl|m;omega;exact m
     exact ⟨a,b,i,e,(z a (by simp)).2,(r b c).2,d,(z a (by simp)).1,j,h,n⟩
def Wd:ℕ->ℕ
|3=>0x4140000008221100a2294b0348458020088494242c10002605257858b1816e5180722160634c85102008024489c62802d5908100402304484a40668487005002b0004b9a42a8e1300291286a01505521cf01068030c2099c900c2d2290a101046a8010b0a5420a243c824100561d226908208c8d1304b001c028de370c044196e204034810c03008018400a440214c51b84a01d047a507105845a1a12a8215188822528589a97244c121a21084749c83220a002d0c19087020461858c01920604227102413d483080e02d8b224240a8254b96913809094242098248c4a19084410e42256b40c8508444608a04a08523022421a741862110411a40a589083a80c2118e02905624c93004d71c621952c20545080c0511c20b48223c082a54011822388c02116a1a0454b0aa0184868c60491a23a8420944c42145218801242c4210648ca858d0d125ad00820234e0720c102c666898708586224891b9436248b00ca8511666152b0050c190a603800434cb424a55094819125500ce1210052863408a1614846b44a1990148c4f304625a0a50b8c2010815ac287058f205c3221ee008810194a03c482b96460425621803a4e343883200ca114a91312c18c822a9462110e590e62ad68710252bc2c50d8142d4909042190e24b9ea110692184078c274a489391845b82403c2173c8c70d4a681ae624033a165091c66b562128cc6896e494af18c8a3354e598e16b4ea73cee
|4=>0x4000000102900410020000512520480822800800400180006080022d041a08148860204a24240820900300025244a0010c120000004321001004240800a6084802424530c208901000241100a0192c204021040200825020a2514800892410d205008901168000a40004301801000200800908849104a44a0826180830800134482100c22d020208040061028800008168064105060048900129101260304801844024025148348941020844000148121120841104220120124801844001945025205200941908100a6080822006c109a04a4c82184010526014080890032520030012982802820404082000120102014090116500580000802012820984100490810812882400c22100400d261100b0000d22424100c068101124201900a61929209000a0c04094002c22414006986400d804200328001029820208a0104032400584810880522080580c160041128804344a4902c10086084c048120201a01140861144308a0424492912d008224a00b0006d301200940248908304060904261161220a44b0482180112d82034c148961025a24
|5=>0x4000000000140800144021808200344028a28104a0120492c160809140805200821a2102196114c20d22426d10c028020a28909b40844301301840068144b41000221120901a04049104a6902510814026494c040a4512900800026c00516124c22c305061b2090100482890d208800164348a04268101265040804a41a0500920d14c86192090136480822c260049804b05124001a20341849b0080036422102900104814c109304a2580532104926400d025040828209860320800024860a2902400834824ca40064a2c104909a4ca4914582132c04c161104144800a0cb0d020841004304941220b00209001b0890d06406932410c860b6024016584c30c349848148205260a0c90922490134800db00a25029241068864a40b24a4c105320061868848b0126c924169020a4cb05005229a0516096826ca4906186592524d029b2ca4da
|6=>0x4000002209214006462c0009889008cf3146b4306268d000286803d04204a22288c30102520250142073c6c481205908c1044a0110e00982439c24008d4906039c8a5a08612100480a06b52072ccd32c4401d0030c472a4410b984000c9430293214220d0978408310880396541188108a1429283988c2a802031021392149483104085204e2942f685c83b02358180600e1404205842e4012228941081aa1b1012284a20ccd3300068c242a84c320855988420d6a710c9421026988f1854f0a44309806629a1518ad28c0c4810720ccc39068011606816a238412990408585524801a14b4a0e34318b318e4485225852448c8e2154b4218762ce2128851b16a7842a1a98d205eb499a36a
|7=>0x2000000000000002000400802800c041108961808100000b4000914110c000b4822990422420400022006c02124514082880900122004c00092422182590c02802932004484400882810924514096110c00ca0034482184822ca2580484800030024010836096910580094c800161209040340a00960305200908328840121061300801108224245a08b0986c204045a0c168040120a04348148124029a4080436910430c841a0410090430d841244821924128245048361848209a24104a08025300260344b4090422d200808a2904d005a04148921909325064b4432184400c860a44300849328865b08b4912c32c
|8=>0x400000012082002000580482800510900034c20000020402000c90182020880104032804900024410880082022d20110094014820480030036004930c045800809104000040948a00901005a0420c000824000060a4c821045121204a08361864028061140948041204a05b0c301941020000a4422812132180104c04110000880010406116c30000100490904100820420c94100c22422114814094410022180826092830804010400012120c840300309825009a24240828840105825a4022914c008040b44060841221225900a48105301a6190c2
|9=>0x40a9087050270d0c1910d198e500c2a3004860468080a258989114014304021483108ed1b82a300225a4081148140063635c801885299246190f188c310561089016a4e802c8130c2e60420724440048c1290223181234e07a9405012b0a0c10a00a508064198b614202146631c01480ce114e35806549843020ec131046118c184cb1254e1202629468620096bc44088a8609820b40f4b903230c3408a97a14e395811a54e28183499a660d69628ed6
|10=>0x10012082014036006810006800120424980580c004105968308b48000045829144821a64005044225224341829a20b44000a0d92824c94110804c001a6022112c80890c10da25045a00220909348101925001a0410486914830d124a0c32000484000880420182882824912896c148a6526800930090926404010504ca2524886086ca4992180c809109160340304920a21229340920844a49900a4c304361828924b4cb0522c
|11=>0x22000004080090c10084184800004c029844904921061008224140068009104260b08309148008041900a2812c30806030810104002882424482892010124484882914102884420c80100830d260800a4080512484120012012900ca4080404082d300060104a4896500500504482994830c00500c320161020064b4826000c02402584832094d304a41a0836894822020514086982d02d821a
|12=>0x1000000041048390081182a201040b5a6488c0081c82000910c0c60daa10d0928148109620392160c091080270cad2a1c12b0a4520264146031c814016e5040610508001415198520c28638e141c42098832284019041510202b5022202903d0838d261090d3b0a4428474308a130a94816218124520cf20466099454a8c3328887984e2840d58c81130e6518
|13=>0x200000201100005840340000944000a0104c040960108a21a48021045101824a4884102c10c244148a2000412404500c30806802c84014004992910182084490894022d005308120160100824a44a0800402826094426002c30926104006890c20526580414114020ca04800a0190c20c00100c80992102c20414416980420da41a04b2106c
|14=>0x800000124410880022506404006016520180520820002812d80010402804810d200140a2800112d86520806812020c220040841865301a0190486006130104084494014022c044a08b0982100986120480994922424124c92814902c86480424800d021a6120c00012c30984514ca69128220a40940b419492
|15=>0x10001094a014a9607da1242a8b944cd48ab32512097009b24168d10f425800c584d4bb06b421d2490c2624056bb1e0c8275c292321c8801516e580c4c2829a0ea8c1060ed726169c5956274a0570b00334c9d6b81e552104a70f1072c80ae3e558aa30fd8a744a5b8e0afc4be6
|16=>0x80000080000800082080804180500d22434406800020024400012102402900000c141860201060948b0014802180110c208008020a04b44201928025860908349164000a01144128940001225a4010912400826420816186900402104084804422104430422002130c805a0086882410d021344948
|17=>0x100102080410000000410902004834016022582024c00890820886084412804912082420424000922d264900b40040101801a00248101304a4080402990d32080084880186100922420806196010d020a44329141001844a00a4104c124224148860848225a2580c3298
|18=>0x101004840810cc33254d4b081088a000c45619206142d4040320586099e04314a534253904628085228832a0891014468c631102400c0a519806a5860a5a70b9240a54a524a53a408688066a0021018e5112601c69714e81194a3982e
|19=>0x80100080100000802000482500400112810124020012100c32c244040928941200841b0010194810420034082880822504094ca4016522800520882006010c200248200120020a6034c90180d229045900208040000265b08040008328805944868120129860
|20=>0x80002000014020904404182102010890c20936106002c16812832830990406800d029940a0480520124c32c00116114c10922584d209008800204000941a60b2014112884ca0c820a25108145861240105840a25029264049a4c2
|21=>0x522525200c3520eb0880861d4231860091223844223d45228c16a90608c2c710605b4c84982a4158128dab685a6408e603c0f0a5800b5c102d6d6b80a18ccc0b82b71861394c9424c87a5af2a
|22=>0x400000000004020820000010110c004801240920028129244900260805221045800940049021044800228041128805900a0810132002034890104422022034084886c30ca0584830906402982020832106d22406180036090c304
|23=>0x400002000000800400084000010080124c949060021001240029120208864a0402000d108044248b01005028265000040104305021904260808004244840800828128801948901960201a2034c00980c10d264a44a
|24=>0x400280768501400487282018005228c13106118146214032306442c0a685861ac893006753082499a04102149d0070004704c91350a0b9014186112c2c2a16e094034a08f2152b4
|25=>0x40000228000844209104020829100304a4022d105008161844304360209804224141b04a09224820901364148a0034486180980404c028904a4c364869a21324061308a0d125a0d12c
|26=>0x8000008101000000001100108149321801a00128861004804b44220909229800248b0902022182514402906030d041840228008021a2024492084832c265808200148204205108269908324244a
|27=>0x40008200b14c21520280420314548123289c1108e11bc0a518066214c08460090e6418a22242d08d466090750d85201c8088874282b330ac395626902c7ac
|28=>0x20000020000001000000200101221a4100ca2086c10c00004c04802130180014cb00840200824b44148825120a61808a0110412420590892906422822030490804912da25000861964
|29=>0x2000810000000004180402090000800110002810d208041a4c94090022482014410916c105a00a0412000910184084894180c22c245140960045300221908209120228204144a490252
|30=>0x200000010000000c60618f12016ae05341c1498d38c0b2e5261c9222395883e1118076b0a80420922f266de383c4169e46f12334c809bc04f0e8d20e9a
|31=>0x200000000000000261061000845100809100204040b0c90090522882114c06894c108245204300128000820140321040108021900900148121065a08148808324045a40860
|32=>0x4004000000000010400104000000004002890c309a20000a01108100264804861060105200000268140321065a0016906010c845200a01924204820a04a4800520c02024c1698
|33=>0x10001042003522004a77880d0814b1100329d09100ac6b906290a46014a225e01986242d0963c446b1445988f084ce1b5621b0852acea
|34=>0x14000000032822490024080d10086180c028040020a4094020880432906084410084522020534002012410802584c029164128024a4826082030c244
|35=>0x4000000020124020130480c821021240b48901340a4094d828a4c005909129100329a6886426530502112924494802d308949b60020a6da
|36=>0x800080000000000c10981294ee410002b942638843216258d8d4a00c010051a8a542083508c83314838c8d2080a0044b521a76856142
|37=>0x800094400120400c90000902900094c04102802406110010880432524420006804812420120082102130c82184424180420922434884912010c
|38=>0x2000000000080080002000030004082410404020c308141120044248a21064025045848060000321a21b0030002120080100086910c12d000800b4080100da210448
|39=>0x800800014c040964429e1510e522c680052a62447310424b1a0400ca02c4c2bd4629d054a8092a123128470bd896
|40=>0x80000000400000400c06132890404120592026104114880c16020c12920596910cb04000201921065028200341b2484c80c128928
|41=>0x400100000810104500804400030080c001220a04021041104204b0002992030984020024902400c80524c848100204a64a002281690288602
|42=>0x1438cc09c24009e148141281ec0984822d2368902710c632828630c0790ee404a841d25698a3330
|43=>0x20102010082092820002000880914110080400ca41849109004140060808125041a0012104102c80484024812c301060904949824
|44=>0x204000000060000201205900001148204840044a4080c12c060904a0002500d001140061128001820a48321128100044b089018492
|45=>0xa000589391cb4439043db3106488bf4849a141a05d243aa078774e50177240c8a2a697162acc
|46=>0x1000000001009000308000040308200000200805004a64804120140028200340a2110c02c02124c148800228800040161160101a0424ca28
|47=>0x800001000200801000028800100040040a0812110180000090102c109261000308908220a0110430904122004580424890d121001a4c3488
|48=>0x60000201000008000021138c608c0103025494686112a208c92142f40942419c302ca570146494881a186031c6
|49=>0x2000430090000d00194002080120104020ca41029204a6404c14910810002034490084d12da4180802912c02c224
|50=>0x400000000000000ca04a00a0520014122034c064a49804209948108045a60068904228048a6890522500d30d2
|51=>0x120508118e84302a581ac400cf30122011624b5a22280c0b94a59026205cd2a0ee5a
|52=>0x80000000002000580004802002002800420834106510404090826804410084400436812132480000402902122c001808340941228
|53=>0x20000800008000020000001020100000b00a0802020504094884114120880010414186000c86404810002112024480c9208412250410482
|54=>0x2081100a020168700205b8441942560d0a1a0a04a900230ea13ccc1800e015097890b2
|55=>0x10100000080080010000010000016804c84d301205905265908204b0c92404c20c065040320a05a40a6ca21348
|56=>0x4020000086410800130c908029200a20144069020009a6034090014920d044a0004902530c025a
|57=>0x200000000001000008022010121c812ac4258581608c22946c5a1a0428e800ce13b50a40da42a146034
|58=>0x80022000400000812800c040040908040005001300929840201a45a4c009005120864208b6182d00500500026890c
|59=>0x2000020000000800010404020030006922084004402082902502000010000502182534884900c00c20584c90906c0
|60=>0x200020146a8934188d9993484b26405c1950e4020432b91a66ad168162c8c24
|61=>0x80000000000020020020080000800014004014910404180432182000084120424090512002020cb4910502ca2010c148
|62=>0x800080000800000002880100100000810092402500500884904c005a21a40b0904000184484014106112c060048b208
|63=>0x100000005000c20318c181aa2b103080c05b4454000d1b86c424e353c8a62903701ea
|64=>0x200000004020000940160800201244808020049100005040a08921300021844b0192122c00520800880c200a64
|65=>0x100020800000000004100022804402422c10c264041a44b0d84120c82c224869068040b658692
|66=>0x200000000000000000100901201c023c0c195047140a5210a180e1488c66a96b430a97850c28
|67=>0x200800000000000200021028861008109124001200300948844004244248121041008a64908b4180d004
|68=>0x20020014000010c80410486000100902034090802002180024482902c00d801240328169008820048a
|69=>0x400280400120708800982e485043048c0154b4a046229a3338294254e6
|70=>0x4000220000000020828029040121148204121845821b00a0d145044828b4c144a6034196002c
|71=>0x22080000900000090804100026030c12112102c041b0404810d220840344a0010400da250
|72=>0x2000000000000240000a524446a9005890918cce0210d03807085612300029c4e398
|73=>0x2104084834012400c201104941068104220008b21129000a6010ca0184c
|74=>0x28000000021a04a09004101a24008941009328020848100105204a242042609412
|75=>0x4000001c0604b00308cb12548cb0858b801c68c530620ec7985ab1b2
|76=>0xc004104000004001220248a09065028804a0cb2080110504010010094930006010c128
|77=>0x1020044004300829120220808268100301221800a61165304844b48a018
|78=>0x100000008000000d011221a8674b0a0308ad48942080a87a1ce010450b1c6
|79=>0x4240001009100260b04920008221020948128140300260b0c04982122c204
|80=>0x20000000024022c20894122434092580980910d949200144b000652282410
|81=>0x10000004044a881080861b1232248240c283340c1902c38d4f2a
|82=>0x10000004020400112d02804020400812520900504480090820ca21008a00064020
|83=>0x16000000804594032080d000200200021968328040b4486080022980110ca
|84=>0x80000000102809d286206619068480c610d29009234a882739054
|85=>0x20800000a6024c105321800a64b4c125001a0816512116ca4cb40
|86=>0x80000000203000400081010018000001650082249442608013240449082208491212642
|87=>0x120024b00109402730e951d6258122324c53850b0188560c
|88=>0x180000806082030d04580882880922120030c160940100845040a41124
|89=>0x2020100090800000800420c100121001a6080022000920d0250483609042
|90=>0x830c559a52754a0789190f240cfac7c8802760a
|91=>0x100020890080d021a05048121044004a4194492894930522420c868
|92=>0x8000020104001104001021000000308a090600018052081298000008658442280
|93=>0x2800000000080000840d03084a01a16662d882004942100615a6285c4
|94=>0x20000005220040820045100044244901040005244900b0884d104a60
|95=>0x402000822800080c90034100180c10d008064905820248924301941a
|96=>0x108400b5282110e689400918e1896423c6a604485a
|97=>0x208000028100040100240805024a0490c208828020a40300841920324
|98=>0x8000008109060305800104808904228a6504006902d3240052082
|99=>0x40107028c81a4091b12708c08428c54952a619a26
|100=>0x2000004020104400c204301901a2890816102c82120082130c34c
|101=>0x200000200861800000844a041290240282002449618492240058
|102=>0x2000001100600200c3052240c4a0b440589c002163420ec0ac
|103=>0x100012014c008800000040808220061848948948204025808241868
|104=>0x200000120100a00000a0192d221020a40a098452002041081018640
|105=>0x1100016688331236a47191aacd49870d338ae
|106=>0x800000080810012120100100c860964001264808a2100502824090c920
|107=>0x4000821028040140208048201a40304021140328204a040498
|108=>0x800002102c0018c034a58e30402101216a40871c44
|109=>0x201804160801020a05804801025220040008a40125009820
|110=>0xa00004000801801008828b4434cb4024922822c840320a058
|111=>0x2001020130652050209c86609811a14d0b8e702
|112=>0x8a6102902524010006890012184190ca0090d20c
|113=>0x100010000430c84084c025220100040809225241b082
|114=>0x200000000429445118428cc6081ab10820295c2320686
|115=>0x48068220105a04a0810512004806c20d22486c
|116=>0x20010022004032084080c14112012ca04340a0190c30c0212
|117=>0x202358143ca55a84c580a4624cb12088530
|118=>0x24c841004020a0010c00100c10d824208329128
|119=>0x20004804000101044020241a00b09941325061a4086896d2
|120=>0x80000000000001025a0590d5624a39728091528d86222
|121=>0x1000000004000801a04340008320000204a6010d22902004ca48
|122=>0x900000020006006522424400090884d0002653080498
|123=>0x40000000001a50c1240a481470b92000c646106e098a8
|124=>0x400006004c10004120c300928304844804a21925220840
|125=>0x800420400806186032c90d201029224141049320a
|126=>0x20220000286052440510236b80d4a8a76084718
|127=>0x20882804102002490834006d005220908040905204
|128=>0x200000301840004a0002500c80114012914420c000200a
|129=>0x2000080024a8235002d73044215815204e294070
|130=>0x400010180480c941028209228929324208224821b24
|131=>0x420024400030890520104400c100128220a41a
|132=>0x4000000020800804711060625cb60c410982a19907320
|133=>0x84080880822980110c86012c108a40b04060940
|134=>0x200000b08044224045204041828228844900a4190c2
|135=>0x800800002839035102c78042955186a94e
|136=>0x20048248804101840004028108304841900020
|137=>0x400000000082d220801348840025008a251448618
|138=>0x40102110a00a80810c00428c9221e60a045418ea
|139=>0x8008005200808200104020a0014426100d200244
|140=>0x200048001100921160244b0500db28069a219602
|141=>0x2001000284a1002192030d08130a1500864358252
|142=>0x80010030084090084914422522130086804830c
|143=>0x802080004000000430502134800810002da203488
|144=>0x52608daa10c452a04c430e4401a94
|145=>0x820809148900948245041008905320860
|146=>0x104000004044801848205264848001144021204a
|147=>0x20000200540194ad38c67200c073d23228
|148=>0x4204244201905000841308208864
|149=>0x2180800100000410002112186434c20002d0
|150=>0x66241094e2431068b482b4c54
|151=>0x2400010024004000022004c001024208204a44b28
|152=>0x348000100000b002090053210419408490
|153=>0x28000100020841609247980f0a48f094ae
|154=>0x20000000a0100000002104410096d229804
|155=>0x300200301025869a440093010048242
|156=>0x208c1042e4040e180031a12c5a
|157=>0x20024001804041045020
|158=>0x10010000000040610610212241082
| _=>0
def We:ℕ->ℕ
|4=>0xd9a6d8e401540510eada4401200510eab064d826d82448e6908408060804488648840806080528666865cac7c9a402400510ea794400f28510eadb0463e2c2012b8244d826d8240120c510eaab0b428332832c58360723c433c42e8f33c723060c100959e2204030402e493489200e3228875aca201286288759c326c0348022433243234331c320018028875283200794288754802c5b36c4204030402001802887528020c130c126c03240204030402208906011560920403040210331032347334720c030c026013601230716100952432040304026c334832040304020c030c020c130c122433243234031c021c431c42040304020c030c02080b00403
|5=>0x6102738c2218d09ce2008620172941a19a41c4d20000163160b94d0d0c582e10c14302038c3010c102e510043080b943010c080e30c04
|6=>0x38d71c225403140204030402040304020c030c020403
|7=>0x187480801a8d8090c1200400d4e7108612242006a314245038a180550902a182c80801a8c201006184828549140401064061848285430804
|8=>0x28062805c846604489268924898689856166e96471667165954751c44a2673852e1d38dd225113bc291811981111911cb00aa14ce00aa08ea088850ae4307480030802302330229ce338022453245214231422102060806524022423242220a23841010c08cc08940600e6254e1484081820194c248e24cb2488288e58a448464844010404080308021423
|10=>0x3c333c323c333c3254030c020c030c02140b1802100310021c431c421813
|11=>0x18705ca4868671176bc9a18d09ce7888634071aa7a18e1dd68128698776d00218d01c67928640775a44a18701c64808608172881a01430302092824402800209243a0205a0
|12=>0x4030402183318324c034002040304020c030c02040304020c030c022453
|13=>0x123e2c5018a3080430ea81003519812183c00801a8c5090c2258400d4610083048c6090c3948a0200c32604a4503040a80020900
|14=>0x3457382244e344e2142314228cf33c522023202250833882502314228023202224032402202320221423142210242202840a640a4014070c020
|16=>0x2818d9188f18cc189c00d000887dd8602d4f00a500e5009b00cc008f18cf18905e0060215b3cbd00c7009c64dc64bd40d94090101060215500881c10602d4f189b18d5188f30cf30bf54ff549b00cf00a858d9589004d0048802cf30a404e4049500d5008f1ccf1c900a0060215b188100c100840ec4180830000600fa0101640c04
|17=>0x285930c02294c0d144a5060116a6008a13103008a3489450a02180455ce3a285010c0229c4011408086011469128a0b103008ab2474505022009579202280401004aa81004012c28000c1a0a330340c0a08e02080d0412a05103008a51004
|18=>0xa823182218031802
|19=>0x90a0a280652ce2a486c014032b5d51042898c02d47016923fa8500ca3bdd41088e300b54a82a084d11805ad542d243cd8a0197703a921e6c500ca3a51411122300b51deea48a83140329f251244c88a01947b0a920300500ca3c9d4902862806530a18a019a40600a0194258a921d20500ca3a85490e902806519602281c53008a8d115241028a0194660a8a0500c022aa1403008b0a150c1320300500cad511410380300b510e00c02d8f02841900302a2980224120104a4d207048c1251404382a0
|20=>0x2380e3809e08c2008508c50880588f1844a1c6a1c470467045e066486470467045180610050046a04460061804034575022140314020c030c02080308023823
|21=>0xc180e31404
|22=>0xac937092e813e81211484480e578324003400284438442100310021003100279037902cc03480210988480e52262120399e10de109402e7488304c304890cc90cab70eb70ab00e8008e193c920c030c022433243210102480e57c023c0324023c333c32018000180ad4c03
|23=>0xd8c4f1ce443389ba5e550c408eb28643266ba553d0c810e104045020030c7579e0219311d2a8c864c071aa92284041863aa55010c202e50c045008030c7550200c31d8c402e11814
|24=>0x1033103220032002204320424c33283248030c02
|25=>0x60f182006a138543078c1003509012184480801a8c501140a106015461008609182006a12024
|26=>0x7c29a2293401b40101321c208081846184428062804d0c688c5f287f2846046604440700618ead064a22688a4600660048806100488468844d2a6d0c4286628659a2798a4100610048986898428062804b866b86402c4750520803080214231422506350625113
|27=>0xc1240400d5a380860b202006a30804
|28=>0x86120a0194c109b04db048700c4008c04cc049858d8108a00ca009419918240a340a2346b1c02305b60c2200801804d0287328720
|29=>0x29c09cef088a44470a63228e1dc20808a44475a63228709ce4888a44e74a682088091022abde0115432e5a9b4508139c61114a00e3656454423ae41914888eb4c04532139d30114c80e36400000b2941dcab008a102708c0a2c125180450e239490125040126296c100498a6
|30=>0x1c231c222c53
|31=>0x122a30b29aa7b1a490d16280651a42a4874e14032a5515241230a0196c48c280669099e594d528a0248e0b14032a4501241c58a0194a916961444b318a314049048c280651ae5a4874e14032a5e15244260a019474b4922118500ca9985490912280650ccba583822cc628de15243458a0195290a921200b29ab24802ca6b03cb01241230a0196c48c2806690200594d52a45a4824614032d8918500cc40b43080c90580280650a4023c1231404786a1962a244d18325103c0
|32=>0x42e2c3008b94c422528418ca586590c640c471065904e866e86443e043008a590420a1c418caa065a9c7a9c4e9c6e9c4423003008a180458c658c4710671049106910470067005d8c640c44006400561065904300630040248042c032c022c332c320
|33=>0xc182e50c04
|34=>0x3730c7008468592051650c884201223147009e1cc400890cc90c9b00cc00ad0cd20ca700c3008840e9c03d5b30a16ce16c8400c4008c0ccc0c881e61c03d5300b110f1109b00c3008c10cc109a192402304b95c2100310029cc36cc20c030c021c431c421c03
|35=>0xc402e5283431a5bdcd010c680e33400000b287250c0c301a0
|36=>0x3c532c523cc33cc22c132c12142314223013
|37=>0x2840b0c08a9d121140a0860454f1a88a0b143022a520345040a181151b612287480c08a8c309140a12836156a008a10143022a35114509901811519012282010c08a988043022ca050941b0a36c245040218115310086045940a12836152da88280011138a34424183a1a8120a000444b28d109080948246028e09445a0
|38=>0x814350b29c539c52f943e142d9139d12faf3caf2140314023c533052f8c3446250534452500344022139e50d25bdd274c374c2e0b350b2aa73aa72ee03ee022c03140240800501553cc250c344c240aa450155505210f00518f550b221627d2895201d2014e01ce010c29d2010828028c7a8c016c29ec2904120280003032a30c0444f3a8522c032c020
|39=>0x10a038c70904600e30804
|40=>0x3900f600b604f6049e40de1c963ccf34a128e11c8d00cd00a500cd008f18cf188604c604880a00604548280181162873287240d340d21813
|41=>0x3cd1afd7004f44fb961013cd1ae57004f263bad5253c990e57004f3e038e1013d13ee5840411836080952a60278d21ca5009ebc773e24a4820124052b88049014dea4877d65278d21e67949e44071b89a79a4dcee009e89170c89a7a275cf23e8504c012d64985008199c504a8d310494f013c40ee7289490080480a5902012029bc690ed2804
|43=>0x1158c288a5184022848c2c07aa541514429160315eb968a3cb4b01ea92c54513b0580c594ec16031842c18a2294690482243c5114a9685410e06288a58b40228cd82c0628c509045a00a22953c0a8203005114a15cb410306288a50a81208306144529d415041e60a22942a048a2960b018a53cc430300288d54a82a083c0144529cb15041818a2294c606288a650584580c519e12083c01445285a2d0c1e00a2354c780288d630e5278a84054348b481da0
|44=>0x803080251a13baa128d21ce08802449413954208f20c8008e00ce00b620f6209408d408a050e0508908c9089470ae6407453a4391f293650d4009408d4088808c80894280ef1e4a1c6a1c4ba86ba84a3487
|45=>0x60a003108a11c24
|46=>0x81600602d550c884c40a0256a3c883440a0255960084227c3016a484046463346221308180b57c02d0032802586328623403340254f354f2213222809510a1a1e5d9e316631a4311e019e011409940930289396b286012c19ac196631c8313e799e516601a4010c198c19359245434
|47=>0x51dc41807577710601d8c403860295a3808a2810300ea5303451888180754b692281440c03a9530d141a28601d4a5068a2238300ea51c0410182380c51943a282c40c03ab4c1d08b27936524247a0
|48=>0x7c93389210231022102310223073
|49=>0x246108a0257303a9209005012a9385490a922809539c2a185460807a8ce09041201c26546284830142048c1230804
|50=>0x1c34470464044704628442846284402c47
|52=>0xc130c1201dc628cf548320178428cf5180220eb42812548029c63486221f5228125606220e901814504f02008e01467af89130a9b0a95a0186011081d0c0a28c014e018c012419a419082c0486eaa4015691a46908140486ea8c01004421467aaa315609d6090a1d8601267dda5150199419181c050ae2a40108100486eaeec91c05a431060986095a72c06400308519ea14834b6b3
|53=>0xb62e3a73792d8a8e1cc14b6f8ba79cd2dbd8e1e414b3e43961292ce28e55804b742b947010c1802d08d4a50096c5a72e6e25a371cb2bc9671470bc0a080c07030288301c0c0d638874a0520605245368c071cab259c15ce38096705728e020c32804d8501c628000016
|54=>0x160467044081971422
|55=>0x30ea2418f51ae022844e30672ad719140409833946d228a08148012a32004
|56=>0x22e0bea294811c8111631963111705c8148b00c2008c00cc008608c608a620e6208800c8009214c614a408cc088b18cb189700d100841a00200d42202844417
|57=>0x2102c501aa750d4
|58=>0x90439042246324624c934c9200614408d518027813781220a0a180856c6264136412a893a892040629b65e009eb9b0500480ad0
|59=>0x85491c04aad3010c40a947454502a51d163182a51d158e2f208e8d1c04a9ba347012d63bb89014ad1c043181e51d153607947458c7e0147454a812862a54a3a2ab4c04b0588480a52944a084091c04a890247012c215247012a124741048c380950a04a082461c04a85e1d042c68e0254a48c960a1c9014af609410c1a380950e312087c61c04a89f187012d6221c9014a9180410682380955b0321854828e8a8c9013a094066c283920294a98c820c187012a11c64
|61=>0x241629c03d46a0c861a148198a3848491dcc700f55a83218385206629720d2c4671e65d530908633008198b39a343101640cc54f91a18bce20662bc8010c304903314793a923b98e01eab3804317b440cc51a8021880520662948010c4e0103314d38040cc6b0b807997529c1a183c9206628dd390c1e01033153328860e2c8198a33834
|62=>0x4c59cc592e91ae91184082406af731184072406a8ed0d2648e6488c2c89203542992998a6a8a461a44901aac2a5fae7fae440a143026a1340420d1c1813561523088e480d5a4b23098e480d5b45248b348b22038a181355c52a583a5821403140214031402
|64=>0x28f97140329819120192014219c219009d50804a983906018601421998190834668b129801008d4140aa9952d0c0ccc0c943648a01947009224d22480c580850065004a2724500cba00428770a44c8865084015242012ab004208149034a8205240d32621942118219821727268c04a00bc4029d4b30023073
|65=>0x51a4394a011468eeb3c94
|66=>0x3c030c02
|67=>0x62f20c12aa5ecc4904067b9258cef2485cb3dc928e709146361ec515364092240cf724a98e045100e7b1451ae12183cc304aa8d7090c16298255470848e2c9d7390c040182554e600860808c12aa30804
|68=>0x8d4233243baa110f0f280aa93c3ca02ac69997ec223742b8bc1d0cc90ee84410061005f1c7d9c401f68300eb07da0c03b6c49da490c118c110068d0c03af74918815cf188dd10e704466487236527211d4111c019c017ca1f6a15479d4791c319c31007d10c03a91f44300ec480648044846484550c648c4a126a12548474844a0c6a0c466457
|70=>0x9c030c020c130c1218131812dc03
|71=>0x70918200952fa0238a011004a9643d1c3e08802554f822009671a02200951a44a186441806a946010c0800c0354b2248e12304012ade924706022009551808802594448126295d120498a671224200950a422186441806a8c9191c3e088025464808e24844012a7184450f80498a559e32783393404
|72=>0x20132012
|73=>0x182400c44ace9813d2419603147484862f383112a30804f5622580c518c12180c00c44a983003112c632143112a354243071018895184027a4482c062c5a310c304862256ab9686080c3112b9540430db018895f36c062258c3a4062254ab80960f30c59ea76974
|74=>0x6c236c220506bce414601840100809f99c815b8ec045f90640059046a044da26c224c046c0440d177b232200320026c236c224483448205643c6a10611861100d21c85008c066c06404c2744224483448260036002cac3cac2d5b36c82
|76=>0x1900ca009428206015590c950cd50c94282060157370802aa1033144f0681806180598c6a8c5f8c6f0c4a3a4c300aa4db040163640cc570a26c336c32080b4da2a62b3d00470d62ede40c030c02011aa40cc51060236198c192e4d80501100cd00c9518d518926928020
|77=>0x71fb0200f53bc22384801007a9c4011c50b0803d4754e8e1c4c401ea33c3471d44200f57e0f2384891007a85961143480604d426868e1224401ea54c04
|79=>0x63e68201ea3080430d96488c569202186d224462a78390c3428403d6b180861b111126a3080431080488c53420122318c4059223152a9c861a2c9118af4404
|80=>0xa0a658a489068905e0a7c8a5786658648866886401138d222ad8055166580401138d222a434a44091820155
|81=>0xc80ce10404
|82=>0x60d228812536a02309cc44092fa49306c344092b801140994093084c4409294010084f49caac44900d4b49caaaa01306c044092b1b011024d0a67094401445272ab0804c1a5d1024b09240170922bca792400f01272aa3ee34880370022893289201322939559212b49324027003280260d06881257132241324123c033c0288a388a260d98881254cf28065524bf36d528b96984f27dc37dc2
|83=>0x67c475c23218a11d660c821010100cb1cc0433e038e1010c500e3ccc436223a7319144200e3255508038c96334739dc410cf9cf18504
|86=>0x870eff0444696750521423142221c5b84d0508588e58a4474472c222403b9222508580e6004458b7
|87=>0x61228310ea10804
|88=>0x2e00c7008f04cf04802a610535581c8f04cf04802a0105355b1ca704e704803c6105354978a929472944622005120a25cc400a80414d57c023070a101559d823c033c02307882890590026073
|89=>0x49435e2b1e92a167ad4c249435cab00925c472b2320864d040aad9934102ad2aca7bda0249335dea9e925d673b2024a011d710c82092160aeaa248582bb4850a3cc82c9428f320d29a079d11249611ca30092c9673e8c248a11d63009274071ba000005a4508e53064307006193531c01864da4688eb3c64
|91=>0x12240c500ca97454
|92=>0xb0ccb0c8e2cce2c9538d514850cc50c980e2120356300a300e300850cc50c9c6d7c5c8d4b00a400e400b53cf53c8914c500952ccb00984c09203551302480d6d8b384b22c932c92b003b00260204480d5e232d803840260388480d585a2
|93=>0x60c047010a31c24
|94=>0x2e60a0197464805288a0257cb4805eb8a0194778c8e286ce5a0a0140400daa2809565226cd36c720089028095b52220284480b56c020079828065283200b84280653002007982806558c264d364d2fd23fd2270c330a2017c6280653032347334726cd36c72d193d19200e9028095dad2
|95=>0x19f29d2600823c444096a6f111025b18d21da7948658a7898021a535d739e823a941006b1840432c6ba583d0c402e52834
|97=>0x3c4831002552b8a9e29448012a32424f0d0a4009518402789c02004a8e3090c3029223d4ef129e0c148012ad2404f0884400951da12188ce2447a8de15042602f48952280861f011138a9140430780488f519012786822004ad9a088012c63938911ea5b584f17844009518402781822004ad86088012de03009448be0c02512318040444e2ad8213c3411002546c049e0c188012a63062004b680404512aa79b13d0a01208d461009e06008012a92054
|98=>0x13571da088508c5088880ae148148113811290239022245324523c533c52
|100=>0x8841886578c21003
|101=>0x1c3e808055473808e1f4c402aabb4645118430d653b222389c3100aa97d011c663080555ae008e3330402aa588345050030d6551400c3599c184880554ea888a111061acb3a124
|102=>0x70635c62
|103=>0x38c60498ba9b181262eca2f08c5b0a2bc2316c348e1714032db85c500cd2265c500ca3983470e88931751962a184424973a8f219142e118b614b3008a1708c5b0a32c64
|104=>0x1d28f020b274a3c0833c29bc2900aca3c082ae194ea1cea10a018a01007443c08291f010914c9149730cc14904201ea55510807a9562048882615309248c348c2c203c202
|106=>0x438d4801ebcc244090c801ebe3844358c801ebe004b0e6b0e5c8e7c8e401b2542b8af145ce67ce6441400801ead85e4
|107=>0x289560c02294301143a00601154e801804651426180455a402284ca0c022afc79146f81433d45be050cf651ed01804518602282800c02294301142c9860114a9068a2734a19ea69cd2867b28a160c022ade6d1426506011638008a16283008a3483450f9a180754bc92289530c0229a54c3008ca102c300ea52834d0e123812553848e04994265060115ef368a25583008a36d2451400180454da02284420c022891083008ca344c3008a5c034
|108=>0x11b24300b56132
|109=>0x7a0802c07aaea610c503345a1466169a2020f622a36054f5b1e580f536c79603db47d79ec455f6969a0b20f622a5cda4f4600580f54ba2a7a3c22c07ab6a013d7689603d475409a0b20f622a51404d05807b1152d45a76a50ed2d346501ec454d9407b116f5780580f58e7527abc22c07aeaf08b01ec60405a2d0a160c4f4884580f5d2211603da4143ba5954ec1e9a0b20f622abbd84f4798580f531e61603db44059ec4562eb09ea43cb01eb574b4
|110=>0x44034402
|112=>0xb803700210ca248cb5a032183318321101648cb5240211016480e51832
|113=>0x2dc1ae5e8f4b625b861052ce0aeb7874b142b9c7012c50ae53074b1c53950312ca1aeb58f4b38a3c5e5904268020314c9a0080c6b2e53dd9312cd1ae13c14
|114=>0x3843
|115=>0x48d4e14032acb010c2828400d46c0486202c2006afccb4
|116=>0x40770802c823c8220703b90110261dd10880884e74c449913
|118=>0x9de2512ae1805560726c036c0250b841805579b2898361325058a1805574c624ed9ced92844b0c02a9510d001e4903257178884070a0314501c280c600b8640c95dc72
|121=>0xa0b24e01ea50c04111a830c851ba3208ca3186429b28c6190d61701232eb65c048cbb08a1718642ca85c6190c2325c6190b2c971864308d5d186429b5746190c237006190a1180410e8430c851961a088e218642aa3886190c202006190a9b4e4
|122=>0x50c84180458dd2ca93ca9250c8418045
|124=>0x509421805a9e69501c21805a85d690d0ccd0ca81c20c02d5300a83800c02d68e00300b6a0b88300b558024c93
|125=>0x344038e4010c882e54c04
|127=>0x2c620120394e612962e74901ca2b9d240735881924072a6f391464ba8c6d62b92962f4c901ca35d44b1932480e5964c92039ac3a59203957612961d00901cb13894
|128=>0x122913275f32489bb8f178042511b962904018401161196117c01fc0112e2dc581a84b1c70bc0a13275c9188508c5088914c61489d6aed165996799644a0b7
|130=>0xac93244200f802887548f2
|131=>0x14380860294ce02180a63445bacd01043238200d54c8e0803631a0b94f0d0c982e55434
|133=>0x1638346016a18da4
|134=>0x60233022
|136=>0x7008c4cf3c5854d33cf16167c337c32b803ac02e5b3b5b27d537d52b8a3b8a290181616e5a002f393f39290919616e5f072aca3aca200181317a5
|137=>0x142a90831942b248a0300418ca71004
|139=>0x34445b757545116dd5d610b804829512e0120a58c1002a2614c400a8986714acc2605352b309818c2e12a26146a84861d015130a6740544c338bd661302b72691c382b09815ce0ac260631610a898575842a2619c383b0981563008217009052a30804
|141=>0x14908e55064
|142=>0x60ba84a1551802cd23792290f390f2
|143=>0xa102c300ea52834
|146=>0x1631963100e05c2182804c17f172
|148=>0x20e9c30895daa2012005899530a2540354025803
|149=>0x2625555221b3223e4abe624
|151=>0x144c00602d5f0908a26043016a3d724
|152=>0x9078c51d15
|154=>0x306588d560d201138588d558d2
|157=>0x1ac29e646d93b43bd84
| _=>0
def Kf (d:K6) (m:ℕ):uj:=
 let y:=Wd m;let r:=(m+1)/2;let v:=(24999/m+1)/2;let a:=if m<17 then 13 else 10;let e:=(y&&&1)==0&&K a 0 y (λ j=>let w:=j*m;w==1||(w%3 !=1&&K8.testBit (w-(w+2)/3)));let c:=0 :: (Kp 8 0 (y&&&((1<<<(if v<255 then v else 255))-1)) []).take 46;let s:=Kj d y c (((1<<<(v+1))-1)^^^((1<<<r)-1))
 let z:=(Ko a 0 s (λ k b=>match Ma m (2*k-1) b with|none=>none|some t=>Ma m (2*k) t) (We m)).isSome
 e&&z
lemma Q6 {m:ℕ} (G:3<=m) (_:m*m<25000) (f:Kf B m=true):∀ n,m<=n->m*n<25000->J m n:=by
 intro n u1 hN;dsimp[Kf] at f;rcases D f with ⟨q,d⟩;rcases D q with ⟨_,v0⟩
 set e:=Wd m;set z:=(m+1)/2;set v:=(24999/m+1)/2;set p:=if m<17 then 13 else 10;set As:=0 :: (Kp 8 0 (e&&&((1<<<(if v<255 then v else 255))-1)) []).take 46;set u4:=Kj B e As (((1<<<(v+1))-1)^^^((1<<<z)-1));have nE:255+v<2^p:=by
  dsimp[v,p];by_cases u2:m<17
  . have:24999/m<=8333:=Nat.div_le_div_left G (by norm_num);simp[u2];omega
  . have:24999/m<=1470:=Nat.div_le_div_left (O:17<=m) (by norm_num);simp[u2];omega
 have y:∀ j,j<=255+v->e.testBit j=true->um (2*j*m+1):=λ j hj hb=>by
  have h:=Q p 0 e _ v0 j O hb;simp only[Nz] at h;by_cases h1:j*m=1
  . rw[show 2*j*m+1=2*(j*m)+1 by ring,h1];decide
  . have u7:(j*m==1)=false:=(by simp[h1]);rw[u7,Bool.false_or] at h;rcases D h with ⟨v7,r⟩
    have sT:(j*m)%3≠1:=(by simpa using v7);have tP:j*m<26001:=h_ λ ok=>by
     have u8:17334<=j*m-(j*m+2)/3:=O;have hf:=hY (lt_of_lt_of_le M8 (hZ (O:0<2) u8));rw[hf] at r;cases r
    rw[show 2*j*m=2*(j*m) by ring];refine M O ?_;dsimp[R];rw[if_neg (by simp;omega)];have A:(2*(j*m)+1)%2=1:=O;have L:(2*(j*m)+1)%3≠0:=O;have g:(2*(j*m)+1)/2=j*m:=O;simp[A,L,g,r]
 let k:=(n+1)/2;have w1:n<=24999/m:=(Nat.le_div_iff_mul_le (O:0< m)).mpr (by rw[gh n m];omega);have w2:z<=k:=(by dsimp[z,k];omega);have X:k<=v:=(by dsimp[v,k];omega);have g:24999/m<=8333:=Nat.div_le_div_left G (by norm_num);have w0:k<=4167:=(by dsimp[v] at X;omega);have v8:(((1<<<(v+1))-1)^^^((1<<<z)-1):ℕ).testBit k=true:=by rw[ia,Y O,fZ,one_mul,iv];simp[(O:¬ (k<z))]
 by_cases s:u4.testBit k=true
 . obtain ⟨st',hstr⟩:=Option.isSome_iff_exists.mp d;obtain ⟨s1,s2,w⟩:=Mb p 0 u4 _ (We m) st' hstr k O s;simp only[Nz] at w;cases i:Ma m (2*k-1) s1 with
  |none=>rw[i] at w;cases w
  |some _=>rw[i] at w;rcases (by dsimp[k];omega:n=2*k-1\/n=2*k) with v1|l <;> [exact M7 G u1 hN (v1 ▸ i);exact M7 G u1 hN (l ▸ w)]
 . have v5:∀ x∈As,(x=0\/e.testBit x=true)/\x<256:=λ x hx=>by
    rcases List.mem_cons.mp hx with rfl|w4;exact ⟨uq rfl,by norm_num⟩
    rcases Mc 8 0 _ [] x (List.mem_of_mem_take w4) with u9|⟨_,jD,hb⟩;cases u9;rw[Nat.sub_zero,fW] at hb;exact ⟨ur (D hb).1,O⟩
   rcases Mi e k As _ v5 v8 (gG.mpr s) with ⟨a,b,v4,t,u,P,u6,v2,v3,v6,w5⟩;have hg:∀ c,c<k->c<256->(c=0\/e.testBit c=true)->e.testBit (c+k)=true->Kg m 0 k c:=λ c hc w3 u5 u3=>by dsimp[Kg];split_ifs with u0;subst u0;simpa using y (0+k) O u3;rcases u5 with w6|v9;exact absurd w6 u0;exact ⟨by simpa using y c O v9,by convert y (c+k) O u3 using 2;ring⟩
   exact Qo O O a b v4 t u6 (hg a O u v2 v6) (hg b t P (ur v3) w5)
set_option maxHeartbeats 800000 in
lemma iU:Kf B 3=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iT:Kf B 4=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iS:Kf B 5=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iR:Kf B 6=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iQ:Kf B 7=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iP:Kf B 8=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iO:Kf B 9=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gZ:Kf B 10=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gY:Kf B 11=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gX:Kf B 12=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gW:Kf B 13=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gU:Kf B 14=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma gT:Kf B 15=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma i5:K 3 16 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma i4:K 3 24 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma i3:K 3 32 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iZ:K 3 40 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iY:K 3 48 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iX:K 3 56 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iW:K 3 64 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma iV:K 3 72 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma hW:K 3 80 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma hC:K 3 88 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g_:K 3 96 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g9:K 3 104 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g8:K 3 112 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g7:K 3 120 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g6:K 3 128 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g5:K 3 136 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g3:K 3 144 ((1<<<8)-1) (Kf B)=true:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma g2:K 3 152 ((1<<<7)-1) (Kf B)=true:=by decide +kernel
lemma e9 (b k m:ℕ) (t6:k<=8) (h:K 3 b ((1<<<k)-1) (Kf B)=true) (h1:b<=m) (h2:m<b+k):Kf B m=true:=by have hr:=Q 3 b _ (Kf B) h (m-b) O (Y O);rwa[show b+(m-b)=m by omega] at hr
theorem tier4_main : ∀ m n:ℕ,3<=m->m<=n->m*n<25000 -> ∃ f:uT m n ≃ Fin (m*n), ∀ p q:uT m n,un m n p q -> ul ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 intro m n hm jq hN;have kF:m*m<25000:=lt_of_le_of_lt (Nat.mul_le_mul_left m jq) hN;have oV:m<=158:=by nlinarith
 have qp:Kf B m=true:=by
  by_cases mL:m<=15
  . rcases (by omega:m=3\/m=4\/m=5\/m=6\/m=7\/m=8\/m=9\/m=10\/m=11\/m=12\/m=13\/m=14\/m=15) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    . exact iU
    . exact iT
    . exact iS
    . exact iR
    . exact iQ
    . exact iP
    . exact iO
    . exact gZ
    . exact gY
    . exact gX
    . exact gW
    . exact gU
    . exact gT
  . have hq:m/8=2\/m/8=3\/m/8=4\/m/8=5\/m/8=6\/m/8=7\/m/8=8\/m/8=9\/m/8=10\/m/8=11\/m/8=12\/m/8=13\/m/8=14\/m/8=15\/m/8=16\/m/8=17\/m/8=18\/m/8=19:=by omega
    rcases hq with hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq|hq
    . exact e9 16 8 m O i5 O O
    . exact e9 24 8 m O i4 O O
    . exact e9 32 8 m O i3 O O
    . exact e9 40 8 m O iZ O O
    . exact e9 48 8 m O iY O O
    . exact e9 56 8 m O iX O O
    . exact e9 64 8 m O iW O O
    . exact e9 72 8 m O iV O O
    . exact e9 80 8 m O hW O O
    . exact e9 88 8 m O hC O O
    . exact e9 96 8 m O g_ O O
    . exact e9 104 8 m O g9 O O
    . exact e9 112 8 m O g8 O O
    . exact e9 120 8 m O g7 O O
    . exact e9 128 8 m O g6 O O
    . exact e9 136 8 m O g5 O O
    . exact e9 144 8 m O g3 O O
    . exact e9 152 7 m O g2 O O
 exact Q6 hm kF qp n jq hN
end
end GridPrimeT4
namespace Sh
open OMA.S_grid_prime_labeling
open scoped Classical BigOperators
open Finset
open Real
open Nat (Coprime mod_two_eq_zero_or_one)
noncomputable section
abbrev R:=ℝ
lemma l {α} {p:α->Prop} [DecidablePred p] {s:uh α} {a}:a∈s.filter p<->a∈s/\p a:=mem_filter
lemma z {a b c:R} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma C {α} {s t:uh α} (h:s⊆t):s.card<=t.card:=card_le_card h
lemma O {α} [ui α] (x:α):x∈(univ:uh α):=mem_univ x
lemma V {a b c:R} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma X {α} {s t:uh α}:Disjoint s t<->∀⦃a⦄,a∈s->a∉t:=disjoint_left
lemma a0 {ι M} [AddCommMonoid M] {s t:uh ι} {f g:ι->M} (a:s=t) (h:∀x∈t,f x=g x):∑x∈s,f x=∑x∈t,g x:=sum_congr a h
lemma a7 {α} [DecidableEq α] {s t:uh α} {a}:a∈s\t<->a∈s/\a∉t:=mem_sdiff
lemma ab {α β} [DecidableEq β] {s:uh α} {t:α->uh β} {y}:y∈s.biUnion t<->∃x∈s,y∈t x:=mem_biUnion
lemma ae {n m:ℕ}:m∈range n<->m<n:=mem_range
lemma af {a b:R} (ha:0<=a) (hb:0<=b):0<=a/b:=div_nonneg ha hb
lemma ag {a b x:ℕ}:x∈Icc a b<->a<=x/\x<=b:=mem_Icc
lemma am {ι M} [AddCommMonoid M] {s:uh ι} (b:M):∑_∈s,b=s.card•b:=sum_const b
lemma aq {α} {s t:uh α}:s∈t.powerset<->s⊆t:=mem_powerset
lemma aB {ι} {s:uh ι} {f:ι->R} (h:∀i∈s,0<=f i):0<=∏i∈s,f i:=prod_nonneg h
lemma aH {α β} [DecidableEq β] {s:uh α} {f:α->β} {b}:b∈s.image f<->∃a∈s,f a=b:=mem_image
lemma b5 {a b:R} (ha:0<a) (h:a<=b):1/b<=1/a:=one_div_le_one_div_of_le ha h
def cL {m n:ℕ} (p:uT m n):uj:=(p.1.val+p.2.val)%2==0
def c_ (m n:ℕ):uh (uT m n):=univ.filter λ p=>cL p=true
def cu (m n:ℕ):uh (uT m n):=univ.filter λ p=>cL p=false
lemma e8 (m n:ℕ):Disjoint (c_ m n) (cu m n):=X.mpr λ p w y=>by have a:=(l.mp w).2;have b:=(l.mp y).2;rw[a]at b;contradiction
lemma fD (m n:ℕ):c_ m n∪cu m n=univ:=by
 ext p;simp only[c_,cu,mem_union,l,O,true_and];cases cL p<;>simp
lemma er (a n:ℕ):((range n).filter λ j=>(a+j)%2=0).card=if a%2=0 then (n+1)/2 else n/2:=by
 induction n with
|zero=>simp
|succ n h=>
 rw[Finset.range_add_one,Finset.filter_insert];by_cases k:(a+n)%2=0
 . rw[if_pos k,card_insert_of_notMem (by simp),h];by_cases y:a%2=0<;>simp[y]<;>omega
 . rw[if_neg k,h];by_cases y:a%2=0<;>simp[y]<;>omega
lemma ez (a n:ℕ):(univ.filter λ j:Fin n=>(a+j.val)%2=0).card=if a%2=0 then (n+1)/2 else n/2:=by
 have y:(univ.filter λ j:Fin n=>(a+j.val)%2=0).card=((range n).filter λ j=>(a+j)%2=0).card:=
  card_bij (λ j _=>j.val) (λ j hj=>by simp only[l,O,true_and,ae] at hj ⊢;exact ⟨j.isLt,hj⟩) (λ _ _ _ _ h=>Fin.ext h) (λ j hj=>by simp only[l,ae] at hj;exact ⟨⟨j,hj.1⟩,by simpa using hj.2,rfl⟩)
 rw[y,er]
lemma e2 (m n:ℕ):∑i:Fin m,(if i.val%2=0 then (n+1)/2 else n/2)=(m*n+1)/2:=by
 have h:∀k:ℕ,∑i∈range k,(if i%2=0 then (n+1)/2 else n/2)=(k*n+1)/2:=λ k=>by
  induction k with
 |zero=>simp
 |succ k ih=>
   rw[sum_range_succ,ih];rcases mod_two_eq_zero_or_one k with v|v<;>rcases mod_two_eq_zero_or_one n with t|t
   . rw[v,if_pos rfl];have w:k=2*(k/2):=by omega
     have y:n=2*(n/2):=by omega
     rw[w,y];ring_nf;omega
   . rw[v,if_pos rfl];have w:k=2*(k/2):=by omega
     have y:n=2*(n/2)+1:=by omega
     rw[w,y];ring_nf;omega
   . rw[v,if_neg (by omega)];have w:k=2*(k/2)+1:=by omega
     have y:n=2*(n/2):=by omega
     rw[w,y];ring_nf;omega
   . rw[v,if_neg (by omega)];have w:k=2*(k/2)+1:=by omega
     have y:n=2*(n/2)+1:=by omega
     rw[w,y];ring_nf;omega
 rw[Fin.sum_univ_eq_sum_range (λ i=>if i%2=0 then (n+1)/2 else n/2)];exact h m
lemma ee (m n:ℕ):(c_ m n).card=(m*n+1)/2:=by
 let y (i:Fin m):uh (uT m n):=(univ.filter λ j:Fin n=>(i.val+j.val)%2=0).map ⟨λ j=>(i,j),λ _ _ h=>(Prod.mk.inj h).2⟩
 have h:c_ m n=univ.biUnion y:=by
  ext ⟨i,j⟩;simp only[c_,cL,l,O,true_and,beq_iff_eq,ab,y,mem_map]
  exact ⟨λ p=>⟨i,⟨j,p,rfl⟩⟩,λ ⟨_,_,r,p⟩=>by obtain ⟨k,o⟩:=Prod.mk.inj p;cases k;cases o;exact r⟩
 rw[h,card_biUnion];simp only[y,Finset.card_map,ez,e2];intro v _ w _ s;change Disjoint (y v) (y w);rw[X];intro ⟨a,b⟩ t u;simp only[y,mem_map,l] at t u;rcases t with ⟨_,_,t⟩;rcases u with ⟨_,_,u⟩;exact s ((Prod.mk.inj t).1.trans (Prod.mk.inj u).1.symm)
lemma dJ (m n:ℕ):(cu m n).card=m*n/2:=by
 have y:(c_ m n).card+(cu m n).card=m*n:=by rw[← card_union_of_disjoint (e8 m n),fD,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
 rw[ee] at y;omega
def dd (N:ℕ):uR:=(range ((N+1)/2)).image (2*·+1)
def cD (N:ℕ):uR:=(range (N/2)).image (2*·+2)
lemma dz (N:ℕ):(dd N).card=(N+1)/2:=by rw[dd,card_image_of_injective _ (λ a b h=>by omega),card_range]
lemma dh (N:ℕ):(cD N).card=N/2:=by rw[cD,card_image_of_injective _ (λ a b h=>by omega),card_range]
lemma dx {N x:ℕ}:x∈dd N<->1<=x/\x<=N/\x%2=1:=by simp only[dd,aH,ae];exact ⟨λ ⟨k,_,h⟩=>by omega,λ ⟨_,_,_⟩=>⟨x/2,by omega,by omega⟩⟩
lemma du {N x:ℕ}:x∈cD N<->1<=x/\x<=N/\x%2=0:=by simp only[cD,aH,ae];exact ⟨λ ⟨k,_,h⟩=>by omega,λ ⟨_,_,_⟩=>⟨x/2-1,by omega,by omega⟩⟩
lemma ds (N:ℕ):Disjoint (cD N) (dd N):=X.mpr λ x e o=>by rw[du] at e;rw[dx] at o;omega
lemma cQ {m n:ℕ} {p:uT m n} (h:cL p=true):p∈c_ m n:=l.mpr ⟨O p,h⟩
lemma cH {m n:ℕ} {p:uT m n} (h:cL p=false):p∈cu m n:=l.mpr ⟨O p,h⟩
lemma dP {m n:ℕ} {p q:uT m n}:un m n p q->un m n q p:=λ h=>by
 rcases h with ⟨w,y|y⟩|⟨w,y|y⟩
 . exact .inl ⟨w.symm,.inr y⟩
 . exact .inl ⟨w.symm,.inl y⟩
 . exact .inr ⟨w.symm,.inr y⟩
 . exact .inr ⟨w.symm,.inl y⟩
lemma dv {m n:ℕ} {p q:uT m n} (h:un m n p q):cL p≠cL q:=by simp only[cL,ne_eq,beq_eq_beq];rcases h with ⟨w,y|y⟩|⟨w,y|y⟩<;>simp only[w]<;>omega
lemma dO (m n:ℕ) (σ:cu m n ≃ cD (m*n)) (τ:c_ m n ≃ dd (m*n)) (jH:∀u:c_ m n,∀v:cu m n,un m n u.1 v.1->Coprime (τ u).1 (σ v).1):∃f:uT m n ≃ Fin (m*n),∀p q:uT m n,un m n p q->Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 let s:uT m n->ℕ:=λ p=>if h:cL p=true then (τ ⟨p,cQ h⟩).1 else (σ ⟨p,cH (Bool.eq_false_iff.mpr h)⟩).1
 have j:∀p:uT m n,1<=s p/\s p<=m*n:=λ p=>by
  dsimp[s];split_ifs with h
  . have t:=dx.mp (τ ⟨p,cQ h⟩).2;exact ⟨t.1,t.2.1⟩
  . have t:=du.mp (σ ⟨p,cH (Bool.eq_false_iff.mpr h)⟩).2;exact ⟨t.1,t.2.1⟩
 let g:uT m n->Fin (m*n):=λ p=>⟨s p-1,by have:=j p;omega⟩;have w:∀p,(g p:ℕ)+1=s p:=λ p=>by have:=(j p).1;dsimp[g];omega
 have o:uu g:=λ p q b=>by
  have y:(g p:ℕ)+1=(g q:ℕ)+1:=by simp[b]
  rw[w p,w q] at y;dsimp[s] at y;by_cases t:cL p=true<;>by_cases r:cL q=true
  . rw[dif_pos t,dif_pos r] at y;exact us uv (τ.injective (Subtype.ext y))
  . rw[dif_pos t,dif_neg r] at y;exact False.elim (X.mp (ds (m*n)) (σ ⟨q,cH (Bool.eq_false_iff.mpr r)⟩).2 (y ▸ (τ ⟨p,cQ t⟩).2))
  . rw[dif_neg t,dif_pos r] at y;exact False.elim (X.mp (ds (m*n)) (σ ⟨p,cH (Bool.eq_false_iff.mpr t)⟩).2 (y.symm ▸ (τ ⟨q,cQ r⟩).2))
  . rw[dif_neg t,dif_neg r] at y;exact us uv (σ.injective (Subtype.ext y))
 refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨o,by simp⟩),λ p q a=>by
  simp only[Equiv.ofBijective_apply];rw[w p,w q];dsimp[s];have B:=dv a;by_cases t:cL p=true
  . have r:cL q=false:=by cases e:cL q<;>simp_all
    rw[dif_pos t,dif_neg (show ¬cL q=true by simp[r])];exact jH ⟨p,cQ t⟩ ⟨q,cH r⟩ a
  . have A:cL p=false:=Bool.eq_false_iff.mpr t;have r:cL q=true:=by cases e:cL q<;>simp_all
    rw[dif_neg t,dif_pos r];exact (jH ⟨q,cQ r⟩ ⟨p,cH A⟩ (dP a)).symm⟩
lemma df (m n:ℕ) (σ:cu m n ≃ cD (m*n)) (o4:∀T:uh (dd (m*n)),T.card<=((c_ m n).filter λ u=>∃y∈T,∀v:cu m n,un m n u v.1->Coprime y.1 (σ v).1).card):∃f:uT m n ≃ Fin (m*n),∀p q:uT m n,un m n p q->Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 let t:dd (m*n)->uh (c_ m n):=λ y=>univ.filter λ u:c_ m n=>∀v:cu m n,un m n u.1 v.1->Coprime y.1 (σ v).1
 have g:∀T:uh (dd (m*n)),T.card<=(T.biUnion t).card:=λ T=>(o4 T).trans_eq (card_bij (λ u _=>u.1) (λ u j=>by simp only[ab,l,O,true_and,t] at j;rcases j with ⟨y,i,w⟩;exact l.mpr ⟨u.2,y,i,w⟩) (λ _ _ _ _ h=>Subtype.ext h) (λ u j=>by simp only[l] at j;rcases j with ⟨B,y,i,w⟩;exact ⟨⟨u,B⟩,ab.mpr ⟨y,i,l.mpr ⟨O _,w⟩⟩,rfl⟩)).symm
 obtain ⟨b,o,r⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp g;let s:=Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨o,by simp only[Fintype.card_coe,dz,ee]⟩);exact dO m n σ s.symm λ u v a=>by have j:=(l.mp (r (s.symm u))).2;have c:b (s.symm u)=u:=s.apply_symm_apply u;rw[c] at j;exact j v a
def cT (m n:ℕ) (u:uT m n):uh (uT m n):=(cu m n).filter (un m n u)
lemma cI {m n:ℕ} {u v:uT m n} (hu:u∈c_ m n):v∈cT m n u<->un m n u v:=by
 simp only[cT,l,and_iff_right_iff_imp];intro t;have w:=dv t;have y:cL u=true:=(l.mp hu).2;refine l.mpr ⟨O v,?_⟩;cases h:cL v
 . rfl
 . exact False.elim (w (y.trans h.symm))
lemma ik {m n:ℕ} (u:uT m n):(univ.filter λ p:uT m n=>un m n u p).card<=4:=by
 let f:Fin 4->uT m n
 |0=>(⟨min (u.1.val+1) (m-1),by omega⟩,u.2)
 |1=>(⟨u.1.val-1,by omega⟩,u.2)
 |2=>(u.1,⟨min (u.2.val+1) (n-1),by omega⟩)
 |3=>(u.1,⟨u.2.val-1,by omega⟩)
 have t:univ.filter (λ p:uT m n=>un m n u p)⊆univ.image f:=by
  intro v o;have s:=(l.mp o).2;simp only[aH,O,true_and];rcases s with ⟨r,j|j⟩|⟨r,j|j⟩
  . refine ⟨2,Prod.ext r ?_⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  . refine ⟨3,Prod.ext r ?_⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  . refine ⟨0,Prod.ext ?_ r⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  . refine ⟨1,Prod.ext ?_ r⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
 exact (C t).trans (card_image_le.trans (by simp))
lemma dA {m n:ℕ} (u:uT m n):(cT m n u).card<=4:=(C (λ v o=>l.mpr ⟨O v,(l.mp o).2⟩)).trans (ik u)
lemma cR {m n:ℕ} (v:uT m n):((c_ m n).filter λ u=>un m n u v).card<=4:=(C (λ u r=>l.mpr ⟨O u,dP (l.mp r).2⟩)).trans (ik v)
lemma ew {m n:ℕ} (kR:2<=m) (hn:2<=n) {u:uT m n} (hu:u∈c_ m n):(cT m n u).Nonempty:=by
 by_cases hj:u.2.val+1<n
 . exact ⟨(u.1,⟨u.2.val+1,hj⟩),(cI hu).mpr (.inl ⟨rfl,.inl rfl⟩)⟩
 . exact ⟨(u.1,⟨u.2.val-1,by omega⟩),(cI hu).mpr (.inl ⟨rfl,.inr (by dsimp;omega)⟩)⟩
lemma es {m n:ℕ} {lO:uT m n} (rk:lO∈c_ m n):((c_ m n).filter λ lx=>¬Disjoint (cT m n lO) (cT m n lx)).card<=16:=by
 have u:(c_ m n).filter (λ lx=>¬Disjoint (cT m n lO) (cT m n lx))⊆(cT m n lO).biUnion λ v=>(c_ m n).filter λ lx=>un m n lx v:=by intro lx w;simp only[l,Finset.not_disjoint_iff,ab] at w ⊢;rcases w with ⟨y,v,s,t⟩;exact ⟨v,s,y,(cI y).mp t⟩
 refine (C u).trans (card_biUnion_le.trans ?_);exact (sum_le_sum λ v _=>cR v).trans (by simp;exact Nat.mul_le_mul_right 4 (dA lO))
end
end Sh
namespace Tier3
noncomputable section
open OMA.S_grid_prime_labeling Sh
section
open Finset hiding mem_cons prod_cons
open Nat (Coprime card_Icc cast_add cast_mul cast_nonneg cast_one cast_pos cast_sub cast_sum cast_zero chineseRemainder div_add_mod div_eq_of_lt div_le_div_right le_of_dvd le_sqrt mem_primesLE mod_eq_of_lt mod_lt mod_two_eq_zero_or_one mul_add_div mul_add_mod mul_le_mul_left mul_le_mul_right ne_of_lt prime_dvd_prime_iff_eq prime_two primesLE primesLE_card_eq_primeCounting sqrt_le sqrt_pos succ_mul)
open Real
open List (mem_cons mem_cons_self mem_cons_of_mem mem_toFinset pairwise_cons mem_append mem_append_left prod_cons take_succ_cons toFinset_card_le nodup_cons)
lemma ux {α} {p:α->Prop} [DecidablePred p] {s:uh α} {a}:a∈s.filter p<->a∈s/\p a:=mem_filter
lemma uy {α} [DecidableEq α] {s t:uh α} {a}:a∈s\t<->a∈s/\a∉t:=mem_sdiff
lemma uz {α} {s t:uh α} (h:s⊆t):s.card<=t.card:=card_le_card h
lemma uA {α} [DecidableEq α] {s t:uh α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=card_union_of_disjoint h
lemma uB {α} [DecidableEq α] {s t:uh α} (h:s⊆t):(t\s).card=t.card-s.card:=card_sdiff_of_subset h
lemma uC {c:Prop} [Decidable c] (hc:c) {α} {a b:α}:(if c then a else b)=a:=if_pos hc
lemma uD {c:Prop} [Decidable c] (hc:¬c) {α} {a b:α}:(if c then a else b)=b:=if_neg hc
lemma uE {α} [DecidableEq α] {s t:uh α}:s\t⊆s:=sdiff_subset
lemma uF {α} (p:α->Prop) [DecidablePred p] (s:uh α):s.filter p⊆s:=filter_subset p s
lemma uG {α} (p:α->Prop) [DecidablePred p] {s t:uh α} (h:s⊆t):s.filter p⊆t.filter p:=filter_subset_filter p h
lemma uH {α} {s t:uh α}:Disjoint s t<->∀⦃a⦄,a∈s->a∉t:=disjoint_left
lemma uI {α} [BEq α] [LawfulBEq α] {a b:α}:(a==b)=true<->a=b:=beq_iff_eq
lemma uJ {p:Prop} [Decidable p]:(decide p=true)<->p:=decide_eq_true_eq.to_iff
lemma uK {a b:ℕ} (c:ℕ) (h:a<=b):c*a<=c*b:=Nat.mul_le_mul_left c h
lemma uL {a b:ℕ} (h:a<=b) {c:ℕ}:a/c<=b/c:=Nat.div_le_div_right h
lemma uM (m n:ℕ):m/n*n<=m:=Nat.div_mul_le_self m n
lemma uN {p q:ℕ} (hp:p.Prime) (hq:q.Prime):p∣q<->p=q:=Nat.prime_dvd_prime_iff_eq hp hq
lemma uO {ι M} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {s:uh ι} {f g:ι->M} (h:∀i∈s,f i<=g i):∑i∈s,f i<=∑i∈s,g i:=sum_le_sum h
lemma uP {a b c:R} (hc:0<c):a<=b/c<->a*c<=b:=le_div_iff₀ hc
lemma uQ (n:ℕ) (a:R):n•a=(n:R)*a:=nsmul_eq_mul n a
lemma dr {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma dl {a b c:R} (ha:0<=a) (hb:0<b) (h:b<=c):a/c<=a/b:=div_le_div_of_nonneg_left ha hb h
lemma cl {a b:ℕ} (h:a<=b):(a:R)<=b:=Nat.cast_le.mpr h
lemma cp {a:ℕ} (h:0<a):(0:R)<a:=Nat.cast_pos.mpr h
lemma e0 {α:Type*} {a:α} {l:uk α}:a∈a::l:=List.mem_cons_self
lemma fu {α:Type*} {a:α} (b:α) {l:uk α} (h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma eW {α:Type*} {r:α->α->Prop} {a:α} {l:uk α}:(a::l).Pairwise r<->(∀ b∈l,r a b)/\l.Pairwise r:=List.pairwise_cons
lemma fI {α:Type*} [DecidableEq α] {s t:uh α}:s∩t⊆t:=inter_subset_right
lemma fF {α:Type*} [DecidableEq α] {s t:uh α} (h:s⊆t):(t \ s).card=t.card-s.card:=card_sdiff_of_subset h
lemma e6 {α:Type*} [DecidableEq α] {a:α} {l:uk α}:a∈l.toFinset<->a∈l:=List.mem_toFinset
lemma fM {a b:ℕ} (h:b%a=0):a∣b:=Nat.dvd_of_mod_eq_zero h
lemma fE (a b:ℕ):a/b*b<=a:=Nat.div_mul_le_self a b
lemma cn (a:ℕ):(0:R)<=a:=Nat.cast_nonneg a
lemma nz {a:ℕ} (h:0<a):(a:R)≠0:=(Nat.cast_pos.mpr h).ne'
abbrev sr:=Real.sqrt
abbrev GP (m n:ℕ):=uT m n
abbrev eL:=cD
abbrev oL:=dd
abbrev pL:=primesLE
abbrev em:=@Sh.dx
abbrev cV:=@Sh.du
abbrev fz:=@Sh.dv
def cs {m n:ℕ} (p:uT m n):ℕ:=p.2.val*m+p.1.val
lemma eb {m n:ℕ} (p:uT m n):cs p< m*n:=by have h1:=p.1.isLt;have h2:=p.2.isLt;dsimp[cs];nlinarith
lemma Jz {m n:ℕ}:uu (@cs m n):=by intro p q h;dsimp[cs] at h;have h1:=p.1.isLt;have h2:=q.1.isLt;have hm:0< m:=Nat.lt_of_le_of_lt (Nat.zero_le _) h1;have hq:=us (·/m) h;have hr:=us (·%m) h;rw[mul_comm p.2.val,mul_comm q.2.val,mul_add_div hm,mul_add_div hm,div_eq_of_lt h1,div_eq_of_lt h2] at hq;rw[mul_comm p.2.val,mul_comm q.2.val,mul_add_mod,mul_add_mod,mod_eq_of_lt h1,mod_eq_of_lt h2] at hr;ext <;> omega
def Qr (m n k:ℕ) (hk:k< m*n):GP m n:=
 have hm:0< m:=Nat.pos_of_ne_zero λ h=>by simp[h] at hk
 (⟨k%m,mod_lt k hm⟩,⟨k/m,(Nat.div_lt_iff_lt_mul hm).mpr (by rw[mul_comm];exact hk)⟩)
lemma G3 {m n k:ℕ} (hk:k< m*n):cs (Qr m n k hk)=k:=by dsimp[cs,Qr];rw[mul_comm,div_add_mod]
lemma Gb (t:ℕ):(-1:ℤ)^t=if t%2=0 then 1 else -1:=by
 rcases mod_two_eq_zero_or_one t with h|h
 . obtain ⟨r,rfl⟩:=fM h;simp[pow_mul]
 . have:t=2*(t/2)+1:=by omega
   rw[uD (by omega),this,pow_add,pow_mul];norm_num
lemma _z (t:ℕ):∑ i∈range t,(-1:ℤ)^i=if t%2=0 then 0 else 1:=by
 induction t with
|zero=>simp
|succ t ih=>rw[sum_range_succ,ih,Gb];rcases mod_two_eq_zero_or_one t with h|h <;> simp[h,show (t+1)%2=1-t%2 by omega]
def K0 (m n k:ℕ):uh (GP m n):=(c_ m n).filter (λ p=>cs p<k)
def dE (m n k:ℕ):uh (uT m n):=(cu m n).filter (λ p=>cs p<k)
lemma Kp (m n k:ℕ):K0 m n k∪dE m n k=univ.filter (λ p:GP m n=>cs p<k):=by
 ext p;simp only[K0,dE,c_,cu,mem_union,l,O,true_and];cases cL p <;> simp
lemma Kw (m n k:ℕ):Disjoint (K0 m n k) (dE m n k):=
 X.mpr λ p h1 h2=>by have a1:=(l.mp (l.mp h1).1).2;have a2:=(l.mp (l.mp h2).1).2;rw[a1] at a2;contradiction
lemma Gm {m n k:ℕ} (hk:k<=m*n):(K0 m n k).card+(dE m n k).card=k:=by
 rw[← uA (Kw m n k),Kp]
 refine (card_bij (λ p _=>cs p) (λ p hp=>ae.mpr (l.mp hp).2) (λ _ _ _ _ h=>Jz h)
  λ x hx=>⟨Qr m n x ((ae.mp hx).trans_le hk),l.mpr ⟨O _,by rw[G3];exact ae.mp hx⟩,G3 _⟩).trans (card_range k)
lemma Gn {m n k:ℕ} (hm:0< m) (hk:k<=m*n):((K0 m n k).card:ℤ)-(dE m n k).card=(if m%2=0 then 0 else if (k/m)%2=0 then 0 else 1)+(-1:ℤ)^(k/m)*(if (k%m)%2=0 then 0 else 1):=by
 have sM:∑ p∈K0 m n k,(if cL p then (1:ℤ) else -1)=(K0 m n k).card:=(by rw[a0 rfl (g:=λ _=>(1:ℤ)) λ p hp=>by simp[(l.mp (l.mp hp).1).2]];simp);have sK:∑ p∈dE m n k,(if cL p then (1:ℤ) else -1)= -((dE m n k).card:ℤ):=by rw[a0 rfl (g:=λ _=>(-1:ℤ)) λ p hp=>by simp[(l.mp (l.mp hp).1).2]];simp
 have a6:((K0 m n k).card:ℤ)-(dE m n k).card=∑ x∈range k,(-1:ℤ)^(x%m+x/m):=by
  calc ((K0 m n k).card:ℤ)-(dE m n k).card =
   ∑ p∈univ.filter (λ p:GP m n=>cs p<k),if cL p then (1:ℤ) else -1:=by rw[← Kp,sum_union (Kw m n k),sM,sK];ring
   _=∑ x∈range k,(-1:ℤ)^(x%m+x/m):=
    sum_bij (λ p _=>cs p) (λ p hp=>ae.mpr (l.mp hp).2) (λ _ _ _ _ h=>Jz h)
     (λ x hx=>⟨Qr m n x ((ae.mp hx).trans_le hk),l.mpr ⟨O _,by rw[G3];exact ae.mp hx⟩,G3 _⟩)
     λ p _=>by have hi:cs p%m+cs p/m=p.1.val+p.2.val:=(by dsimp[cs];rw[mul_comm p.2.val,mul_add_mod,mod_eq_of_lt p.1.isLt,mul_add_div hm,div_eq_of_lt p.1.isLt];omega);rw[hi,Gb];dsimp[cL];rcases mod_two_eq_zero_or_one (p.1.val+p.2.val) with h2|h2 <;> simp[h2]
 have a4:∀ q i,i< m->(q*m+i)%m=i/\(q*m+i)/m=q:=λ q i hi=>by rw[mul_comm q m,mul_add_mod,mod_eq_of_lt hi,mul_add_div hm,div_eq_of_lt hi,add_zero];exact ⟨rfl,rfl⟩
 let q:=k/m;let r:=k%m
 have a5:∑ x∈range (q*m),(-1:ℤ)^(x%m+x/m)=∑ j∈range q,(-1:ℤ)^j*∑ i∈range m,(-1:ℤ)^i:=by
  induction q with
 |zero=>simp
 |succ q' ih =>
   rw[succ_mul,sum_range_add,ih,sum_range_succ,mul_sum];congr 1;refine a0 rfl λ i hi=>by rcases a4 q' i (ae.mp hi) with ⟨h1,h2⟩;rw[h1,h2,pow_add,mul_comm]
 have a3:∑ i∈range r,(-1:ℤ)^((q*m+i)%m+(q*m+i)/m)=(-1:ℤ)^q*∑ i∈range r,(-1:ℤ)^i:=by rw[mul_sum];refine a0 rfl λ i hi=>by rcases a4 q i ((ae.mp hi).trans (mod_lt k hm)) with ⟨h1,h2⟩;rw[h1,h2,pow_add,mul_comm]
 rw[a6,show k=q*m+r from (by rw[mul_comm];exact (div_add_mod k m).symm),sum_range_add,a5,a3,
  _z m,_z r]
 have a8:=a4 q r (mod_lt k hm);rw[a8.2,a8.1];by_cases kF:m%2=0 <;> simp[kF,_z q]
lemma Gp {m n k:ℕ} (hm:0< m) (hk:k<=m*n):|((K0 m n k).card:ℤ)-(dE m n k).card|<=1:=by rw[Gn hm hk,Gb];split_ifs <;> norm_num
def cq (m n a b:ℕ):uh (uT m n):=(c_ m n).filter (λ p=>a<=cs p/\cs p<b)
def cg (m n a b:ℕ):uh (uT m n):=(cu m n).filter (λ p=>a<=cs p/\cs p<b)
lemma J0 {m n a b:ℕ}:cq m n a b=K0 m n b \ K0 m n a:=by
 ext p;simp only[cq,K0,ux,uy];constructor;· rintro ⟨h1,_,_⟩;exact ⟨⟨h1,by omega⟩,λ h=>by omega⟩
 . rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by by_contra;exact h3 ⟨h1,by omega⟩,by omega⟩
lemma dX {m n a b:ℕ}:cg m n a b=dE m n b \ dE m n a:=by
 ext p;simp only[cg,dE,ux,uy];constructor;· rintro ⟨h1,_,_⟩;exact ⟨⟨h1,by omega⟩,λ h=>by omega⟩
 . rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by by_contra;exact h3 ⟨h1,by omega⟩,by omega⟩
lemma Jr {m n a b:ℕ} (ju:a<=b):K0 m n a⊆K0 m n b:=λ _ h =>
 l.mpr ⟨(l.mp h).1,(l.mp h).2.trans_le ju⟩
lemma dC {m n a b:ℕ} (ju:a<=b):dE m n a⊆dE m n b:=λ _ h =>
 l.mpr ⟨(l.mp h).1,(l.mp h).2.trans_le ju⟩
lemma _7 {m n a b:ℕ} (ju:a<=b) (hb:b<=m*n):(cq m n a b).card+(cg m n a b).card=b-a:=by rw[J0,dX,fF (Jr ju),fF (dC ju)];have:=Gm (m:=m) (n:=n) (ju.trans hb);have:=Gm (m:=m) (n:=n) hb;have:=C (Jr (m:=m) (n:=n) ju);have:=C (dC (m:=m) (n:=n) ju);omega
lemma cw {m n a b:ℕ} (hm:0< m) (ju:a<=b) (hb:b<=m*n):|((cq m n a b).card:ℤ)-(cg m n a b).card|<=2:=by
 rw[J0,dX,fF (Jr ju),fF (dC ju),
  cast_sub (C (Jr ju)),cast_sub (C (dC ju))]
 have:=abs_le.mp (Gp (m:=m) (n:=n) hm (ju.trans hb));have:=abs_le.mp (Gp (m:=m) (n:=n) hm hb);rw[abs_le];constructor <;> omega
lemma dn {m n a b:ℕ} (hm:0< m) (ju:a<=b) (hb:b<=m*n):(cq m n a b).card<=(b-a)/2+1:=by have:=_7 ju hb;have:=abs_le.mp (cw hm ju hb);omega
lemma cB {m n a b:ℕ} (hm:0< m) (ju:a<=b) (hb:b<=m*n):(cg m n a b).card<=(b-a)/2+1:=by have:=_7 ju hb;have:=abs_le.mp (cw hm ju hb);omega
lemma db {m n:ℕ} {p q:uT m n} (h:un m n p q):cs p<=cs q+m/\cs q<=cs p+m:=by
 dsimp[cs];rcases h with ⟨hi,hj|hj⟩|⟨hj,_⟩
 . rw[us Fin.val hi,← hj,succ_mul];omega
 . rw[us Fin.val hi,← hj,succ_mul];omega
 . rw[us Fin.val hj];omega
open Classical in
def ed (m n:ℕ) (u:uT m n):uh (uT m n):=univ.filter (un m n u)
abbrev gN:=ed
lemma cU {m n:ℕ} {u v:uT m n}:v∈ed m n u<->un m n u v:=by simp[ed]
def Qs {m n:ℕ} (u v:GP m n):Fin 4:=
 if u.1.val=v.1.val then (if u.2.val<v.2.val then 0 else 1) else (if u.1.val<v.1.val then 2 else 3)
lemma Kx {m n:ℕ} (u:GP m n):Set.InjOn (Qs u) (gN m n u):=by
 intro v1 h1 v2 h2 jL;have a1:=cU.mp h1;have a2:=cU.mp h2;dsimp[Qs] at jL;rcases a1 with ⟨i1,j1|j1⟩|⟨j1,i1|i1⟩ <;> rcases a2 with ⟨i2,j2|j2⟩|⟨j2,i2|i2⟩
 all_goals
  try have:=us Fin.val i1
  try have:=us Fin.val j1
  try have:=us Fin.val i2
  try have:=us Fin.val j2
  split_ifs at jL <;> first |(ext <;> omega)
lemma cY (m n:ℕ) (u:uT m n):(ed m n u).card<=4:=
 (card_le_card_of_injOn (Qs u) (λ _ _=>O _) (Kx u)).trans_eq (by simp)
lemma eg {m n:ℕ} (u:uT m n) (c:ℕ):(cs u<c->((ed m n u).filter (λ v=>c<=cs v)).card<=2)/\(c<=cs u->((ed m n u).filter (λ v=>cs v<c)).card<=2):=by
 have hd:∀ v∈gN m n u,
  (cs u<cs v->Qs u v∈({0,2}:uh (Fin 4)))/\
  (cs v<cs u->Qs u v∈({1,3}:uh (Fin 4))):=by
  intro v hv;have a:=cU.mp hv;dsimp[Qs,cs] at *
  rcases a with ⟨hi,hj|hj⟩|⟨hj,hi|hi⟩ <;> [have:=us Fin.val hi;have:=us Fin.val hi;have:=us Fin.val hj;have:=us Fin.val hj]
  . rw[uC (by omega),uC (by omega)];simp;nlinarith
  . rw[uC (by omega),uD (by omega)];simp;nlinarith
  . rw[uD (by omega),uC (by omega)];simp;rw[this];omega
  . rw[uD (by omega),uD (by omega)];simp;rw[this];omega
 constructor <;> intro hc
 . refine (card_le_card_of_injOn (Qs u) (t:=({0,2}:uh (Fin 4)))
    (λ v hv=>mem_coe.mpr ((hd v (l.mp hv).1).1 (hc.trans_le (l.mp hv).2))) ((Kx u).mono (uF _ _))).trans (by decide)
 . refine (card_le_card_of_injOn (Qs u) (t:=({1,3}:uh (Fin 4)))
    (λ v hv=>mem_coe.mpr ((hd v (l.mp hv).1).2 ((l.mp hv).2.trans_le hc))) ((Kx u).mono (uF _ _))).trans (by decide)
open Classical in
def cF {m n:ℕ} (σ:cu m n ≃ cD (m*n)) (T:uR):uh (uT m n):=
 (c_ m n).filter λ u=>∃ y∈T,∀ v,(hv:v∈cu m n)->un m n u v->Coprime y (σ ⟨v,hv⟩).val
open Classical in
lemma df {m n:ℕ} (σ:cu m n ≃ cD (m*n)) (mr:∀ T⊆dd (m*n),T.card<=(cF σ T).card):∃ f:uT m n ≃ Fin (m*n),∀ p q:uT m n,un m n p q->Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 refine Sh.df m n σ λ T=>?_;have hc:=(mr _ (image_subset_iff.mpr λ y _=>y.2)).trans_eq' (card_image_of_injective T Subtype.val_injective);refine hc.trans_eq (us card ?_);ext u;simp only[cF,l,aH,Subtype.exists]
 exact ⟨λ ⟨h,_,⟨a,ha,ht,rfl⟩,hc⟩=>⟨h,a,ha,ht,λ v=>hc v.1 v.2⟩,
  λ ⟨h,a,ha,ht,hc⟩=>⟨h,a,⟨a,ha,ht,rfl⟩,λ v hv=>hc ⟨v,hv⟩⟩⟩
lemma eG {E:uR} (w:ℕ->R) (k:ℕ) (hk:k<=E.card):∃ R⊆E,R.card=k/\∀ r∈R,∀ e∈E \ R,w r<=w e:=by
 induction k with
|zero=>exact ⟨∅,empty_subset _,rfl,λ _ h=>by simp at h⟩
|succ k ih =>
 obtain ⟨R,os,hRc,hRo⟩:=ih (Nat.le_of_succ_le hk);obtain ⟨x,hx,hxmin⟩:=exists_min_image (E \ R) w (by rw[← card_pos,fF os];omega)
 refine ⟨insert x R,insert_subset_iff.mpr ⟨(a7.mp hx).1,os⟩,
  by rw[card_insert_of_notMem (a7.mp hx).2,hRc],λ r hr e he=>?_⟩
 have a3:e∈E \ R:=a7.mpr ⟨(a7.mp he).1,λ h=>(a7.mp he).2 (mem_insert_of_mem h)⟩;rcases mem_insert.mp hr with rfl|hrR;exact hxmin e a3;exact hRo r hrR e a3
lemma eQ {E T:uR} (os:T⊆E) (w:ℕ->R) (qA:∀ r∈T,∀ e∈E \ T,w r<=w e) (g:R->R) (hg:Monotone g):(E.card:R)*∑ r∈T,g (w r)<=(T.card:R)*∑ e∈E,g (w e):=by
 have hp:∑ e∈E,g (w e)=(∑ r∈T,g (w r))+∑ e∈E \ T,g (w e):=(by rw[← sum_sdiff os,add_comm]);have hc:(E.card:R)=(T.card:R)+((E \ T).card:R):=by have:=fF os;have:=C os;exact_mod_cast (by omega:E.card=T.card+(E \ T).card)
 have tQ:((E \ T).card:R)*∑ r∈T,g (w r)<=(T.card:R)*∑ e∈E \ T,g (w e):=by rw[mul_sum,show (T.card:R)*∑ e∈E \ T,g (w e)=∑ _r∈T,∑ e∈E \ T,g (w e) by simp];exact uO λ r hr=>by simpa using uO λ e he=>hg (qA r hr e he)
 rw[hp,hc];linarith
abbrev di:=Bool × Bool
abbrev M4:=di
def cW (x:ℕ):di:=(x%3 == 0,x%5 == 0)
def c4 (M:di):ℕ:=(if M.1 then 1 else 2)*(if M.2 then 1 else 4)
def g4 (M:M4):ℕ:=(if M.1 then 3 else 1)*(if M.2 then 5 else 1)
lemma dQ (M:di):0<c4 M:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
lemma e3 (M:di):c4 M<=8:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
lemma W3 (M:M4):g4 M∣15:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
def cK (A D:di):uj:=!(A.1 && D.1) && !(A.2 && D.2)
abbrev cm:=cK
lemma J6 (D:M4):cm ud D=true:=by rcases D with ⟨a,b⟩;cases a <;> cases b <;> rfl
lemma Jw {x y:ℕ} (h:x%30=y%30):cW x=cW y:=by simp[cW,show x%3=y%3 by omega,show x%5=y%5 by omega]
def J1 (jc:uj) (M:M4):uR:=(range 30).filter λ r=>(r%2 ==(if jc then 1 else 0)) && (cW r == M)
lemma Je (jc:uj) (M:M4):(J1 jc M).card=c4 M:=by cases jc <;> rcases M with ⟨a,b⟩ <;> cases a <;> cases b <;> decide
def ce (N:ℕ) (jc:uj) (M:di):uR:=(Icc 1 N).filter λ x=>(x%2 ==(if jc then 1 else 0)) && (cW x == M)
abbrev eV:=ce
lemma Q8 (N q r:ℕ) (hq:0<q) (hr:r<q):
 |(((Icc 1 N).filter (λ x=>x%q=r)).card:R)-(N:R)/(q:R)|<=1:=by
 let S:=(Icc 1 N).filter λ x=>x%q=r
 have j0:S.card<=N/q+1:=by
  refine (card_le_card_of_injOn (·/q) (λ x hx=>ae.mpr (Nat.lt_succ_of_le (uL (ag.mp (l.mp hx).1).2)))
   λ x hx y hy h=>by dsimp only at h;rw[← div_add_mod x q,← div_add_mod y q,h,(l.mp hx).2,(l.mp hy).2]).trans_eq (card_range _)
 have jG:N/q<=S.card:=by
  let f:ℕ->ℕ:=λ k=>if r=0 then (k+1)*q else k*q+r;refine (card_range (N/q)).symm.trans_le (card_le_card_of_injOn f (λ k hk=>?_) λ k1 _ k2 _ h=>?_)
  . have oY:=ae.mp hk;have hm:(k+1)*q<=N:=(mul_le_mul_right q oY).trans (fE N q);dsimp[f];split_ifs with qq
    . exact l.mpr ⟨ag.mpr ⟨by nlinarith,hm⟩,by rw[Nat.mul_mod_left,qq]⟩
    . exact l.mpr ⟨ag.mpr ⟨by omega,by nlinarith⟩,by rw[Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,mod_eq_of_lt hr]⟩
  . dsimp[f] at h;split_ifs at h <;> nlinarith
 have: (N:R)/q-1<((N/q:ℕ):R):=by rw[sub_lt_iff_lt_add,div_lt_iff₀ (by exact_mod_cast hq)];exact_mod_cast (show N<(N/q+1)*q by have:=div_add_mod N q;have:=mod_lt N hq;nlinarith)
 have: ((N/q:ℕ):R)<=(N:R)/q:=(uP (by exact_mod_cast hq)).mpr (by exact_mod_cast fE N q);rw[abs_le];constructor <;> linarith [show ((N/q:ℕ):R)<=S.card by exact_mod_cast jG,show (S.card:R)<=((N/q:ℕ):R)+1 by exact_mod_cast j0]
lemma cA (N d:ℕ) (hd:0<d) (qR:Coprime d 30) (jc:uj) (M:di):|(((ce N jc M).filter (λ x=>d∣x)).card:R)-(c4 M:R)/30*(N:R)/(d:R)|<=(c4 M:R):=by
 have a3:Coprime 30 d:=qR.symm;let b:ℕ->ℕ:=λ r=>(chineseRemainder a3 r 0).1;have a5:∀ r,b r<30*d:=λ r=>Nat.chineseRemainder_lt_mul a3 r 0 (by norm_num) hd.ne';have a4:∀ r,b r ≡ r [MOD 30]:=λ r=>(chineseRemainder a3 r 0).2.1;have nE:∀ r,b r ≡ 0 [MOD d]:=λ r=>(chineseRemainder a3 r 0).2.2
 have lY:(eV N jc M).filter (λ x=>d∣x)=
  (J1 jc M).biUnion λ r=>(Icc 1 N).filter λ x=>x%(30*d)=b r:=by
  ext x;simp only[ab,l,eV,ce,ag,J1,ae,uo,uI];constructor
  . rintro ⟨⟨hI,hp⟩,hxd⟩;have h1:=(Nat.mod_modEq x 30).symm.trans (a4 (x%30)).symm;have h2:=(Nat.modEq_zero_iff_dvd.mpr hxd).trans (nE (x%30)).symm;have h3:=(Nat.modEq_and_modEq_iff_modEq_mul a3).mp ⟨h1,h2⟩;change x%(30*d)=b (x%30)%(30*d) at h3;rw[mod_eq_of_lt (a5 _)] at h3;exact ⟨x%30,⟨mod_lt x (by decide),by omega,(Jw (Nat.mod_mod x 30)).trans hp.2⟩,hI,h3⟩
  . rintro ⟨r,⟨hr,hp⟩,hI,hxm⟩;have a6:x ≡ b r [MOD 30*d]:=(by change x%(30*d)=b r%(30*d);rw[hxm,mod_eq_of_lt (a5 r)]);have qd:x%30=r:=by have:=(a6.of_dvd (dvd_mul_right 30 d)).trans (a4 r);change x%30=r%30 at this;rwa[mod_eq_of_lt hr] at this
    exact ⟨⟨hI,by omega,(Jw (by rw[qd,mod_eq_of_lt hr])).trans hp.2⟩,
     Nat.modEq_zero_iff_dvd.mp ((a6.of_dvd (dvd_mul_left d 30)).trans (nE r))⟩
 rw[lY,card_biUnion]
 . push_cast
   have kB:(∑ r∈J1 jc M,(((Icc 1 N).filter (λ x=>x%(30*d)=b r)).card:R))-(c4 M:R)/30*N/d =
    ∑ r∈J1 jc M,((((Icc 1 N).filter (λ x=>x%(30*d)=b r)).card:R)-N/((30*d:ℕ):R)):=by
    rw[sum_sub_distrib,am,Je,uQ];push_cast;ring
   rw[kB];refine (abs_sum_le_sum_abs _ _).trans <|
    (uO λ r _=>Q8 N (30*d) (b r) (by omega) (a5 r)).trans_eq (by rw[am,Je,uQ,mul_one])
 . intro r1 h1 r2 h2 a9;refine X.mpr λ x kP a8=>a9 ?_;have hm:r1 ≡ r2 [MOD 30]:=(a4 r1).symm.trans (by rw[← (l.mp kP).2,(l.mp a8).2];exact a4 r2);change r1%30=r2%30 at hm;rwa[mod_eq_of_lt (ae.mp (l.mp h1).1),mod_eq_of_lt (ae.mp (l.mp h2).1)] at hm
lemma Ks (N k:ℕ) (hk:0<k):((Icc 1 N).filter (λ x=>k∣x)).card<=N/k:=by
 rw[← show (Icc 1 (N/k)).card=N/k by simp[card_Icc]];refine card_le_card_of_injOn (·/k) (λ x hx=>?_) (λ x hx y hy h=>?_)
 . obtain ⟨q,rfl⟩:=(l.mp hx).2;have hI:=ag.mp (l.mp hx).1;dsimp only;rw[mem_coe,mem_Icc,Nat.mul_div_cancel_left q hk];exact ⟨Nat.pos_of_ne_zero λ h0=>by simp[h0] at hI,(Nat.le_div_iff_mul_le hk).mpr (by rw[mul_comm];exact hI.2)⟩
 . obtain ⟨qx,rfl⟩:=(l.mp hx).2;obtain ⟨qy,rfl⟩:=(l.mp hy).2;dsimp only at h;rw[Nat.mul_div_cancel_left qx hk,Nat.mul_div_cancel_left qy hk] at h;rw[h]
lemma Gc (N d:ℕ) (hd:0<d) (a4:Coprime d 30) (jc:uj) (M:M4):((eV N jc M).filter (λ x=>d∣x)).card<=N/((if jc then 1 else 2)*g4 M*d):=by
 let g:=(if jc then 1 else 2)*g4 M;have a3:g∣30:=by cases jc <;> rcases M with ⟨a,b⟩ <;> cases a <;> cases b <;> decide
 have a8:0<g:=Nat.pos_of_ne_zero λ h0=>by rw[h0] at a3;exact absurd a3 (by decide)
 refine (C λ x hx=>?_).trans (Ks N (g*d) (Nat.mul_pos a8 hd));rcases l.mp hx with ⟨a5,a9⟩;rcases l.mp a5 with ⟨a6,hp⟩;simp only[uo,uI] at hp;have oW:(if jc then 1 else 2)∣x:=by cases jc;exact fM hp.1;exact one_dvd x
 have kF:g4 M∣x:=by
  have h1:M.1=(x%3 == 0):=(by rw[← hp.2];rfl);have h2:M.2=(x%5 == 0):=(by rw[← hp.2];rfl);dsimp[g4];rw[h1,h2];by_cases h3:x%3=0 <;> by_cases h5:x%5=0 <;> simp[h3,h5]
  . exact (by decide:Coprime 3 5).mul_dvd_of_dvd_of_dvd (fM h3) (fM h5)
  . exact fM h3
  . exact fM h5
 have kQ:Coprime (if jc then 1 else 2) (g4 M):=(by cases jc;exact Coprime.coprime_dvd_right (W3 M) (by decide);exact Nat.coprime_one_left _);exact l.mpr ⟨a6,(Coprime.coprime_dvd_left a3 a4.symm).mul_dvd_of_dvd_of_dvd (kQ.mul_dvd_of_dvd_of_dvd oW kF) a9⟩
def Mp (p:R) (a d:uj):R:=if a then (if d then 0 else 1/p) else (if d then 1/p else 1-2/p)
def dg (A D:di):R:=Mp 3 A.1 D.1*Mp 5 A.2 D.2
def cP (N W:ℕ) (A D:di):R:=(N:R)/2*dg A D-(if A=ud/\D=ud then (W:R) else 0)
abbrev Mt:=cP
lemma Qd {p:R} (hp:2<=p) (a d:uj):0<=Mp p a d:=by
 cases a <;> cases d <;> simp only[Mp,ite_true,ite_false,up]
 . rw[sub_nonneg,div_le_one (by linarith)];exact hp
 . positivity
 . positivity
 . exact le_rfl
lemma Ky (A D:M4):0<=dg A D:=mul_nonneg (Qd (by norm_num) _ _) (Qd (by norm_num) _ _)
lemma Gf {A D:M4} (h:cm A D=false):dg A D=0:=by
 rcases A with ⟨a1,a2⟩;rcases D with ⟨d1,d2⟩;dsimp[cm,cK,dg,Mp] at h ⊢;cases a1 <;> cases d1 <;> cases a2 <;> cases d2 <;> simp_all
lemma Kt {N W:ℕ} (mi:10*W<=N) (A D:M4):0<=Mt N W A D:=by
 dsimp[Mt,cP];split_ifs with h0
 . rw[h0.1,h0.2];norm_num[dg,Mp];linarith [show 10*(W:R)<=N by exact_mod_cast mi]
 . rw[sub_zero];exact mul_nonneg (af (cn N) (by norm_num)) (Ky A D)
lemma Gg {N W:ℕ} {A D:M4} (h:0<Mt N W A D):cm A D=true:=by by_contra hc;have hz:=Gf (Bool.eq_false_iff.mpr hc);dsimp[Mt,cP] at h;rw[hz] at h;split_ifs at h <;> linarith [cn W]
lemma dU (f:di->R):(∑ M:di,f M)=∑ b1:uj,∑ b2:uj,f (b1,b2):=Fintype.sum_prod_type _
lemma Q9 (A:M4):∑ D:M4,dg A D=(c4 A:R)/15:=by
 rw[dU];rcases A with ⟨a1,a2⟩;simp only[dg,Fintype.sum_bool,Mp,c4];cases a1 <;> cases a2 <;> norm_num
lemma Qa (D:M4):∑ A:M4,dg A D=(c4 D:R)/15:=by
 rw[dU];rcases D with ⟨d1,d2⟩;simp only[dg,Fintype.sum_bool,Mp,c4];cases d1 <;> cases d2 <;> norm_num
lemma Jf (N W:ℕ) (A:M4):∑ D:M4,Mt N W A D=(c4 A:R)/30*(N:R)-(if A=ud then (W:R) else 0):=by simp only[Mt,cP,sum_sub_distrib,← mul_sum,Q9];rw[dU];rcases A with ⟨_|_,_|_⟩ <;> simp <;> ring
lemma Kz (N W:ℕ) (D:M4):∑ A:M4,Mt N W A D=(c4 D:R)/30*(N:R)-(if D=ud then (W:R) else 0):=by simp only[Mt,cP,sum_sub_distrib,← mul_sum,Qa];rw[dU];rcases D with ⟨_|_,_|_⟩ <;> simp <;> ring
def ej (N:ℕ):uR:=(Icc 1 N).filter λ q=>um q/\N<32*q
abbrev Ow:=ej
def dy (N:ℕ):uR:=((Icc 1 (N/2)).filter λ p=>um p/\Nat.sqrt N<p).image (2*·)
abbrev Ew:=dy
def de (N:ℕ):uR:=((Icc 1 (N/2)).filter λ p=>um p/\N<32*p).image (2*·)
abbrev gB:=de
lemma dT {N:ℕ} (hN:1024<=N):de N⊆dy N:=by
 intro e he;rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨a3,jo,hp32⟩;refine aH.mpr ⟨p,l.mpr ⟨a3,jo,?_⟩,rfl⟩;have jC:32<=N.sqrt:=le_sqrt.mpr (by omega);have: 32*N.sqrt<=N:=by nlinarith [sqrt_le N]
 omega
lemma Gx {p:ℕ} (hp:p.Prime) (rF:5<p):p%3≠0/\p%5≠0:=
 ⟨λ h=>by rcases hp.eq_one_or_self_of_dvd 3 (fM h) with h1|h1 <;> omega,
  λ h=>by rcases hp.eq_one_or_self_of_dvd 5 (fM h) with h1|h1 <;> omega⟩
lemma dS {N:ℕ} (hN:25000<=N):ej N⊆ce N true ud:=by intro q hq;rcases l.mp hq with ⟨a3,jo,a4⟩;have h2:q%2=1:=(by have:=jo.eq_two_or_odd;omega);obtain ⟨h3,h5⟩:=Gx jo (by omega);exact l.mpr ⟨a3,by simp[cW,h2,h3,h5]⟩
lemma cX {N:ℕ} (hN:25000<=N):dy N⊆ce N false ud:=by intro e he;rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨a3,jo,a4⟩;have:=ag.mp a3;have:158<=N.sqrt:=le_sqrt.mpr (by omega);obtain ⟨h3p,h5p⟩:=Gx jo (by omega);have h3:(2*p)%3≠0:=λ h=>h3p (Nat.mod_eq_zero_of_dvd ((by decide:Coprime 3 2).dvd_of_dvd_mul_left (fM h)));have h5:(2*p)%5≠0:=λ h=>h5p (Nat.mod_eq_zero_of_dvd ((by decide:Coprime 5 2).dvd_of_dvd_mul_left (fM h)));exact l.mpr ⟨ag.mpr ⟨by omega,by omega⟩,by simp[cW,Nat.mul_mod_right,h3,h5]⟩
def cx (N:ℕ) (je:uR) (A:di):uR:=
 if A=ud then ce N true A \ je else ce N true A
abbrev fY:=cx
def cf (N:ℕ) (cv:uR) (D:di):uR:=
 if D=ud then ce N false D \ cv else ce N false D
abbrev gl:=cf
lemma Jd {N:ℕ} {jc:uj} {A B:M4} (a3:A≠B):Disjoint (eV N jc A) (eV N jc B):=
 X.mpr λ _ hA hB=>by have h1:=(l.mp hA).2;have h2:=(l.mp hB).2;simp only[uo,uI] at h1 h2;exact a3 (h1.2.symm.trans h2.2)
lemma J9 {N:ℕ} {jc:uj} {S:uR} {A B:M4} (a3:A≠B):Disjoint (if A=ud then eV N jc A \ S else eV N jc A) (if B=ud then eV N jc B \ S else eV N jc B):=
 (Jd a3).mono (by split_ifs <;> [exact uE;exact Finset.Subset.rfl]) (by split_ifs <;> [exact uE;exact Finset.Subset.rfl])
lemma K1 {N:ℕ} {je:uR} {A B:M4} (a3:A≠B):Disjoint (fY N je A) (fY N je B):=J9 a3
lemma K2 {N:ℕ} {cv:uR} {A B:M4} (a3:A≠B):Disjoint (gl N cv A) (gl N cv B):=J9 a3
lemma Jg {N:ℕ} {jc:uj} {S:uR} (hS:S⊆eV N jc ud):univ.biUnion (λ M=>if M=ud then eV N jc M \ S else eV N jc M)=((Icc 1 N).filter λ x=>x%2=if jc then 1 else 0) \ S:=by
 ext x;simp only[ab,O,true_and,a7,l];constructor
 . rintro ⟨M,hx⟩;split_ifs at hx with hM
   . rcases a7.mp hx with ⟨a4,a3⟩;rcases l.mp a4 with ⟨hI,hp⟩;simp only[uo,uI] at hp;exact ⟨⟨hI,hp.1⟩,a3⟩
   . rcases l.mp hx with ⟨hI,hp⟩;simp only[uo,uI] at hp;refine ⟨⟨hI,hp.1⟩,λ a3=>hM ?_⟩;have h0:=(l.mp (hS a3)).2;simp only[uo,uI] at h0;exact hp.2.symm.trans h0.2
 . rintro ⟨⟨hI,hp⟩,a3⟩;refine ⟨cW x,?_⟩;split_ifs <;> [exact a7.mpr ⟨l.mpr ⟨hI,by simp[hp]⟩,a3⟩;exact l.mpr ⟨hI,by simp[hp]⟩]
lemma K6 {N:ℕ} {je:uR} (hN:25000<=N) (hO:je⊆Ow N):univ.biUnion (fY N je)=oL N \ je:=by
 rw[show univ.biUnion (cx N je)=((Icc 1 N).filter λ x=>x%2=1) \ je from
  Jg (hO.trans (dS hN))]
 ext y;simp[em,and_assoc]
lemma K7 {N:ℕ} {cv:uR} (hN:25000<=N) (hE:cv⊆Ew N):univ.biUnion (gl N cv)=eL N \ cv:=by
 rw[show univ.biUnion (cf N cv)=((Icc 1 N).filter λ x=>x%2=0) \ cv from
  Jg (hE.trans (cX hN))]
 ext e;simp[cV,and_assoc]
lemma eP {N W:ℕ} {cv:uR} (hN:25000<=N) (dI:cv⊆dy N) (ei:cv.card=W):W+∑ D:di,(cf N cv D).card=N/2:=by
 have jm:cv⊆eL N:=λ e he=>by have hp:=l.mp (cX hN (dI he));have ha:=ag.mp hp.1;have h2:=hp.2;simp only[uo,uI] at h2;exact cV.mpr ⟨ha.1,ha.2,h2.1⟩
 rw[← card_biUnion (λ _ _ _ _ a3=>K2 a3),K7 hN dI,
  fF jm,dh,ei]
 have:=C jm;rw[dh,ei] at this;omega
lemma ec {N e q₁ q₂:ℕ} (hN:1025<=N) (nW:0<e) (he:e<=N) (oO:um q₁/\N<32*q₁) (pP:um q₂/\N<32*q₂) (nZ:q₁∣e) (nC:q₂∣e):q₁=q₂:=by
 by_contra hne;have jH:=oO.1.coprime_iff_not_dvd.mpr λ hd=>hne ((uN oO.1 pP.1).mp hd);have kC:=le_of_dvd nW (jH.mul_dvd_of_dvd_of_dvd nZ nC);have:1024*N<(32*q₁)*(32*q₂):=by nlinarith [oO.2,pP.2]
 have:1024*(q₁*q₂)<=1024*N:=uK 1024 (kC.trans he);linarith
lemma K8 {N e p₁ p₂:ℕ} (a3:0<e) (he:e<=N) (mY:p₁.Prime/\N.sqrt<p₁) (mJ:p₂.Prime/\N.sqrt<p₂) (nZ:p₁∣e) (nC:p₂∣e):p₁=p₂:=by by_contra hne;have jH:=mY.1.coprime_iff_not_dvd.mpr λ hd=>hne ((uN mY.1 mJ.1).mp hd);have kC:=le_of_dvd a3 (jH.mul_dvd_of_dvd_of_dvd nZ nC);have jC:N<(N.sqrt+1)*(N.sqrt+1):=Nat.lt_succ_sqrt N;have:(N.sqrt+1)*(N.sqrt+1)<=p₁*p₂:=Nat.mul_le_mul (by omega) (by omega);omega
lemma cZ (m n target:ℕ) (ht:target<=(cu m n).card):∃ c ≤ m*n,(dE m n c).card=target:=by
 have hN:dE m n (m*n)=cu m n:=(by ext p;simp[dE,eb]);have nV:∃ c ≤ m*n,target<=(dE m n c).card:=⟨m*n,le_rfl,hN ▸ ht⟩
 classical
 let k:=Nat.find nV;have a3:=Nat.find_spec nV;refine ⟨k,a3.1,le_antisymm ?_ a3.2⟩;by_cases sX:k=0
 . simp[sX,dE]
 . have: (dE m n (k-1)).card<target:=by
    by_contra ok;exact Nat.find_min nV (show k-1<k by omega) ⟨by omega,by omega⟩
   have jm:dE m n k⊆insert (Qr m n (k-1) (by omega)) (dE m n (k-1)):=λ p hp=>by
    rcases l.mp hp with ⟨a4,a5⟩;by_cases oX:cs p=k-1
    . exact mem_insert.mpr (.inl (Jz (by rw[oX,G3])))
    . exact mem_insert_of_mem (l.mpr ⟨a4,by omega⟩)
   have:=(C jm).trans (card_insert_le _ _);omega
lemma Ge {m n:ℕ} (σ:cu m n ≃ eL (m*n)) {T:uR} {S:uh (GP m n)} {B:uh (GP m n)} (hB:∀ u∈S,u ∉ cF σ T->∃ v∈B,un m n u v):(S \ (cF σ T∩S)).card<=4*B.card:=by
 have jm:S \ (cF σ T∩S)⊆B.biUnion (gN m n):=λ u hu=>by rcases a7.mp hu with ⟨huS,huN⟩;obtain ⟨v,hvB,hadj⟩:=hB u huS λ h=>huN (mem_inter.mpr ⟨h,huS⟩);exact ab.mpr ⟨v,hvB,cU.mpr (dP hadj)⟩
 exact (C jm).trans <| card_biUnion_le.trans <|
  (uO λ v _=>cY m n v).trans (by simp[mul_comm])
open Classical in
lemma J2 {m n:ℕ} (kR:3<=m) (hN:25000<=m*n) {je:uR} (jn:je⊆Ow (m*n)) (jI:65<=je.card) (σ:cu m n ≃ eL (m*n)) {T:uR} (jr:T⊆oL (m*n)) (jU:(T∩je).Nonempty):T.card<=(cF σ T).card:=by
 let N:=m*n;by_cases pj:T.card<=(c_ m n).card-60
 . obtain ⟨q,hq⟩:=jU;rcases mem_inter.mp hq with ⟨c7,c5⟩;have b6:=l.mp (jn c5);let a8:=(eL N).filter λ e=>q∣e
   have: a8.card<=15:=by
    have jm:a8⊆(Icc 1 (N/(2*q))).image (2*q*·):=λ e he=>by
     rcases l.mp he with ⟨c6,c8⟩;rcases cV.mp c6 with ⟨he1,c9,he2⟩;have jH:Coprime 2 q:=(b6.2.1.coprime_iff_not_dvd.mpr λ hd=>by rcases prime_two.eq_one_or_self_of_dvd q hd with h1|h1 <;> omega).symm
     obtain ⟨k,rfl⟩:=jH.mul_dvd_of_dvd_of_dvd (fM he2) c8;exact aH.mpr ⟨k,ag.mpr ⟨Nat.pos_of_ne_zero λ hk=>by simp[hk] at he1,(Nat.le_div_iff_mul_le (by omega)).mpr (by rw[mul_comm];exact c9)⟩,rfl⟩
    have:N/(2*q)<=15:=(Nat.div_le_iff_le_mul (by omega)).mpr (by omega);exact (C jm).trans (card_image_le.trans (by simp[card_Icc];omega))
   let b0:=a8.biUnion λ e=>if he:e∈eL N then {(σ.symm ⟨e,he⟩).val} else ∅;have: b0.card<=15:=(card_biUnion_le.trans <| (uO λ _ _=>(by split_ifs <;> simp:_<=1)).trans (by simp;omega))
   have b1:=Ge σ (T:=T) (S:=c_ m n) (B:=b0) λ u kS huN=>by
    obtain ⟨v,jY,hadj,j5⟩:=by_contra λ jz:¬ ∃ v,∃ hv:v∈cu m n,un m n u v/\¬ Coprime q (σ ⟨v,hv⟩).val=>by push Not at jz;exact huN (l.mpr ⟨kS,q,c7,jz⟩)
    have a3:=(σ ⟨v,jY⟩).2;refine ⟨v,ab.mpr ⟨(σ ⟨v,jY⟩).val,l.mpr ⟨a3,b6.2.1.dvd_iff_not_coprime.mpr j5⟩,?_⟩,hadj⟩;rw[dif_pos a3,show (σ.symm ⟨(σ ⟨v,jY⟩).val,a3⟩).val=v by simp];exact mem_singleton_self _
   have ld:cF σ T⊆c_ m n:=uF _ _;rw[inter_eq_left.mpr ld,fF ld] at b1;omega
 . have b9:(oL N).card=(c_ m n).card:=by rw[dz,ee]
   have: 6<=(T∩je).card:=by
    have c3:je⊆oL N:=λ y hy=>by have hp:=l.mp (dS (by omega) (jn hy));have ha:=ag.mp hp.1;have h2:=hp.2;simp only[uo,uI] at h2;exact em.mpr ⟨ha.1,ha.2,h2.1⟩
    have:=C (sdiff_subset_sdiff c3 (Finset.Subset.refl T));have:=card_sdiff_add_card_inter je T;rw[fF jr,b9] at *;rw[inter_comm];omega
   have a9:cF σ T=c_ m n:=by
    ext u;simp only[cF,l];refine ⟨λ h=>h.1,λ kS=>⟨kS,?_⟩⟩;let a6:=(T∩je).filter λ q=>∃ v,∃ hv:v∈cu m n,un m n u v/\¬ Coprime q (σ ⟨v,hv⟩).val;let fV:(GP m n)->uR:=λ v=>if hv:v∈cu m n then je.filter λ q=>q∣(σ ⟨v,hv⟩).val else ∅;have a4:a6⊆(gN m n u).biUnion fV:=λ q hq=>by rcases l.mp hq with ⟨a5,v,jY,hadj,j5⟩;have b8:=(mem_inter.mp a5).2;refine ab.mpr ⟨v,cU.mpr hadj,?_⟩;dsimp[fV];rw[dif_pos jY];exact l.mpr ⟨b8,(l.mp (jn b8)).2.1.dvd_iff_not_coprime.mpr j5⟩
    have: a6.card<=4:=(C a4).trans <| card_biUnion_le.trans <|
     (uO λ v _=>by
      dsimp[fV];split_ifs with hv
      . rw[card_le_one];intro q1 b2 q2 b7;have b3:=cV.mp (σ ⟨v,hv⟩).2;exact ec (by omega) b3.1 b3.2.1 (l.mp (jn (l.mp b2).1)).2 (l.mp (jn (l.mp b7).1)).2 (l.mp b2).2 (l.mp b7).2
      . simp).trans (by simpa using cY m n u)
    have jm:a6⊆T∩je:=uF _ _;obtain ⟨q,hq⟩:=card_pos.mp (by rw[fF jm];have:=C jm;omega:0<((T∩je) \ a6).card);rcases a7.mp hq with ⟨a5,b4⟩;exact ⟨q,(mem_inter.mp a5).1,λ v hv hadj=>by_contra λ j5=>b4 (l.mpr ⟨a5,v,hv,hadj,j5⟩)⟩
   rw[a9,← b9];exact C jr
open Classical in
lemma Qb {m n ci ch:ℕ} (kR:0< m) {cv:uR} (dI:cv⊆Ew (m*n)) (σ:cu m n ≃ eL (m*n)) (eh:∀ v,(hv:v∈cu m n)->ci<=cs v->cs v<ch->(σ ⟨v,hv⟩).val∈cv) {T:uR} (jr:T⊆oL (m*n)) (jU:T.Nonempty):(cq m n (ci+m) (ch - m)).card-4<=(cF σ T∩cq m n (ci+m) (ch - m)).card:=by
 obtain ⟨y,lR⟩:=jU;have rs:=em.mp (jr lR);let a3:=(cu m n).filter λ v=>∃ (hv:v∈cu m n),ci<=cs v/\cs v<ch/\¬ Coprime y (σ ⟨v,hv⟩).val
 have b0:a3.card<=1:=by
  rw[card_le_one];intro v1 jM v2 mH;rcases l.mp jM with ⟨_,hv1V,a8,a6,hnc1⟩;rcases l.mp mH with ⟨_,hv2V,a9,b1,lB⟩;obtain ⟨p1,hp1f,he1⟩:=aH.mp (dI (eh v1 hv1V a8 a6));obtain ⟨p2,hp2f,he2⟩:=aH.mp (dI (eh v2 hv2V a9 b1));have mX:=l.mp hp1f;have mW:=l.mp hp2f;have hd:∀ p (jL:ℕ),¬ Coprime y jL->p.Prime->2*p=jL->p∣y:=λ p jL j5 jo a5=>by have nD:Coprime y 2:=((by decide:um 2).coprime_iff_not_dvd.mpr (by omega)).symm;have:¬ Coprime y (2*p):=a5 ▸ j5;rw[Nat.coprime_mul_iff_right] at this;exact jo.dvd_iff_not_coprime.mpr λ h=>this ⟨nD,h.symm⟩
  have nN:=K8 rs.1 rs.2.1 mX.2 mW.2 (hd p1 _ hnc1 mX.2.1 he1) (hd p2 _ lB mW.2.1 he2);exact us uv (σ.injective (Subtype.ext (he1.symm.trans (by rw[nN,he2]))))
 have a4:=Ge σ (T:=T) (S:=cq m n (ci+m) (ch - m)) (B:=a3) λ u huS huN=>by
  rcases l.mp huS with ⟨kS,_⟩;obtain ⟨v,jY,hadj,j5⟩:=by_contra λ jz:¬ ∃ v,∃ hv:v∈cu m n,un m n u v/\¬ Coprime y (σ ⟨v,hv⟩).val=>by push Not at jz;exact huN (l.mpr ⟨kS,y,lR,jz⟩)
  have:=db hadj;exact ⟨v,l.mpr ⟨jY,jY,by omega,by omega,j5⟩,hadj⟩
 rw[fF fI] at a4;omega
def co (m n ci ch cj ck:ℕ) (D:di):uh (uT m n):=
 match D with
|(false,true)=>cq m n 0 ci
|(false,false)=>cq m n ch (cj - m)
|(true,false)=>cq m n cj (ck - m)
|(true,true)=>cq m n ck (m*n)
lemma G7 {m n a1 b1 a2 b2:ℕ} (h:b1<=a2\/b2<=a1):Disjoint (cq m n a1 b1) (cq m n a2 b2):=
 X.mpr λ _ h1 h2=>by have:=(l.mp h1).2;have:=(l.mp h2).2;omega
lemma G1 {m n a b c:ℕ} (ju:a<=b) (pT:b<=c):(cg m n a c).card=(cg m n a b).card+(cg m n b c).card:=by
 have hu:cg m n a c=cg m n a b∪cg m n b c:=by
  ext p;simp only[cg,mem_union,l];constructor
  . rintro ⟨hp,ha,hc⟩;by_cases qW:cs p<b;exact .inl ⟨hp,ha,qW⟩;exact .inr ⟨hp,by omega,hc⟩
  . rintro (⟨hp,ha,qW⟩|⟨hp,qW,hc⟩)<;> exact ⟨hp,by omega,by omega⟩
 rw[hu,uA (X.mpr λ _ h1 h2=>by have:=(l.mp h1).2;have:=(l.mp h2).2;omega)]
lemma Jh {m n a b:ℕ} (hm:0< m) (ju:a+m<=b) (hb:b<=m*n):(cg m n a b).card<=(cq m n a (b-m)).card+m/2+3:=by have jZ:=abs_le.mp (cw (m:=m) (n:=n) hm (by omega:a<=b-m) (by omega));have a3:=cB (m:=m) (n:=n) (a:=b-m) (b:=b) hm (by omega) hb;rw[show b-(b-m)=m by omega] at a3;have hp:=G1 (m:=m) (n:=n) (by omega:a<=b-m) (by omega:b-m<=b);omega
lemma Ga {N W:ℕ} {jc:uj} {S:uR} (hS:S⊆eV N jc ud) (tb:S.card=W) (M:M4):
 |((if M=ud then eV N jc M \ S else eV N jc M).card:R) -
  (if jc then ∑ D:M4,Mt N W M D else ∑ A:M4,Mt N W A M)|<=c4 M:=by
 have hc:=cA N 1 (by norm_num) (by norm_num) jc M;have hf:(eV N jc M).filter (λ x=>1∣x)=eV N jc M:=(by ext;simp);have hd:(c4 M:R)/30*N/((1:ℕ):R)=(c4 M:R)/30*N:=(by norm_num);rw[hf,hd] at hc
 have jL:((if M=ud then eV N jc M \ S else eV N jc M).card:R) -
  (if jc then ∑ D:M4,Mt N W M D else ∑ A:M4,Mt N W A M)=
  ((eV N jc M).card:R)-(c4 M:R)/30*N:=by
  cases jc <;> simp only[ite_true,ite_false,up,Kz,Jf] <;>
  . split_ifs with hM
    . have hs:S⊆eV N _ M:=hM ▸ hS;rw[fF hs,cast_sub (C hs),tb];ring
    . ring
 rwa[jL]
lemma Kq {m n a b e:ℕ} (hm:0< m) (ju:a<=b) (hb:b<=m*n) (he:e=(cg m n a b).card):(e:R)-(cq m n a b).card<=2:=by have:=abs_le.mp (cw hm ju hb);exact_mod_cast (by omega:(e:ℤ)-(cq m n a b).card<=2)
lemma Kr {m n a b e:ℕ} (hm:0< m) (ju:a+m<=b) (hb:b<=m*n) (he:e=(cg m n a b).card):(e:R)-(cq m n a (b-m)).card<=(m:R)/2+3:=by have:=Jh hm ju hb;have kF:((m/2:ℕ):R)<=(m:R)/2:=(uP (by norm_num)).mpr (by exact_mod_cast fE m 2);have h1:(e:R)<=(cq m n a (b-m)).card+((m/2:ℕ):R)+3:=(by exact_mod_cast (by omega:e<=(cq m n a (b-m)).card+m/2+3));linarith
lemma Qg {m n ci ch cj ck:ℕ} (hm:3<=m) (o8:ci+2*m<=ch) (lg:ch+m<=cj) (l9:cj+m<=ck) (rm:ck<=m*n) (S0:uh (GP m n)):((S0∩cq m n (ci+m) (ch - m)).card:R)+∑ D:M4,((S0∩co m n ci ch cj ck D).card:R)<=(S0.card:R):=by
 let Sall:Option M4->uh (GP m n)
 |none=>S0∩cq m n (ci+m) (ch - m)
 |some D=>S0∩co m n ci ch cj ck D
 have l7:Pairwise (Function.onFun Disjoint Sall):=λ o1 o2 a3=>by
  rcases o1 with _|⟨a1,a2⟩ <;> rcases o2 with _|⟨b1,b2⟩
  . exact absurd rfl a3
  . cases b1 <;> cases b2 <;> dsimp only[Sall,co] <;> exact (G7 (by omega)).mono fI fI
  . cases a1 <;> cases a2 <;> dsimp only[Sall,co] <;> exact (G7 (by omega)).mono fI fI
  . cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> dsimp only[Sall,co] <;>
    first |exact absurd rfl a3|exact (G7 (by omega)).mono fI fI
 have jm:univ.biUnion Sall⊆S0:=λ u hu=>by rcases ab.mp hu with ⟨o,_,a4⟩;rcases o with _|D <;> exact (mem_inter.mp a4).1
 have hc:(∑ o:Option M4,((Sall o).card:R))<=S0.card:=(by exact_mod_cast (by rw[← card_biUnion λ _ _ _ _ a3=>l7 a3];exact C jm:∑ o,(Sall o).card<=S0.card));rwa[Fintype.sum_option] at hc
lemma Gq {u a b c:R} (a4:0<=u) (a3:u<=1) (hc:0<=c) (h:a-b<=c):u*a-u*b<=c:=by
 rw[← mul_sub];by_cases hp:0<=a-b
 . exact (mul_le_mul a3 h hp (by norm_num)).trans (one_mul _).le
 . exact (mul_nonpos_of_nonneg_of_nonpos a4 (le_of_not_ge hp)).trans hc
lemma Qh {N W:ℕ} (hN:25000<=N) (mi:10*W<=N) {je:uR} (a3:∀ A:M4,|((fY N je A).card:R) - ∑ D:M4,Mt N W A D|<=c4 A) (A:M4):0<(fY N je A).card:=by
 have h1:=(abs_le.mp (a3 A)).1;rw[Jf] at h1;have a5:(25000:R)<=N:=(by exact_mod_cast hN);have a4:10*(W:R)<=N:=by exact_mod_cast mi
 exact_mod_cast (show (0:R)<(fY N je A).card by
  split_ifs at h1 with hA
  . subst hA;norm_num[c4] at h1;linarith only [h1,a5,a4]
  . have:(1:R)<=c4 A:=by exact_mod_cast dQ A
    have:(c4 A:R)<=8:=by exact_mod_cast e3 A
    nlinarith only [h1,‹(1:R)<=c4 A›,‹(c4 A:R)<=8›,a5])
lemma Ke {m n W ci ch:ℕ} (hm:3<=m) (o8:ci+2*m<=ch) (lg:ch<=m*n) (a3:(cg m n ci ch).card=W) {cv:uR} (dI:cv⊆Ew (m*n)) (σ:cu m n ≃ eL (m*n)) (eh:∀ v,(hv:v∈cu m n)->ci<=cs v->cs v<ch->(σ ⟨v,hv⟩).val∈cv) {T:uR} (jr:T⊆oL (m*n)) (jU:T.Nonempty):(W:R)-m - 8<=((cF σ T∩cq m n (ci+m) (ch - m)).card:R):=by
 let jN:=cq m n (ci+m) (ch - m);have h1:=Qb (by omega:0< m) dI σ eh jr jU;have:=cB (m:=m) (n:=n) (by omega) (by omega:ci<=ci+m) (by omega);have:=cB (m:=m) (n:=n) (by omega) (by omega:ch - m<=ch) (by omega);have:=abs_le.mp (cw (m:=m) (n:=n) (by omega) (by omega:ci+m<=ch - m) (by omega));have:=G1 (m:=m) (n:=n) (by omega:ci<=ci+m) (by omega:ci+m<=ch);have:=G1 (m:=m) (n:=n) (by omega:ci+m<=ch - m) (by omega:ch - m<=ch)
 have pY:(W:R)-m - 8<=((jN.card-4:ℕ):R):=by
  by_cases ok:4<=jN.card
  . rw[cast_sub ok];exact_mod_cast (by dsimp[jN] at *;omega:(W:ℤ)-m - 8<=jN.card-4)
  . linarith [cn (jN.card-4),show (W:R)<=m+8 by exact_mod_cast (by dsimp[jN] at *;omega:W<=m+8)]
 exact pY.trans (by exact_mod_cast h1)
lemma ea {m n W:ℕ} (hm:3<=m) (lK:m<=n) (hN:25000<=m*n) (mi:10*W<=m*n) {je cv:uR} (jn:je⊆ej (m*n)) (jI:je.card=W) (mj:65<=W) (dI:cv⊆dy (m*n)) (ei:cv.card=W) {ci ch cj ck:ℕ} (rn:ci<=ch) (lg:ch+m<=cj) (l9:cj+m<=ck) (l8:ck<=m*n) (lh:ci+2*m<=ch) (ra:(cg m n 0 ci).card=(cf (m*n) cv ue).card) (n3:(cg m n ci ch).card=W) (rb:(cg m n ch cj).card=(cf (m*n) cv ud).card) (q_:(cg m n cj ck).card=(cf (m*n) cv uf).card) (q0:(cg m n ck (m*n)).card=(cf (m*n) cv ug).card) (σ:cu m n ≃ cD (m*n)) (eh:∀ v,(hv:v∈cu m n)->ci<=cs v->cs v<ch->(σ ⟨v,hv⟩).val∈cv) (ε:di->di->R) (hε_bounds:∀ A D,cK A D=true->0<=ε A D/\ε A D<=1) (nj:∀ D A:di,cK A D=true->∀ T_A⊆cx (m*n) je A,(((T_A.card:R)/((cx (m*n) je A).card:R)) - ε A D)*((co m n ci ch cj ck D).card:R)<=((cF σ T_A∩co m n ci ch cj ck D).card:R)) (nl:(∑ A:di,∑ D:di,if cK A D=true then ε A D*cP (m*n) W A D else 0)+2*(m:R)+48<=(W:R)):∀ T⊆dd (m*n),T.card<=(cF σ T).card:=by
 let N:=m*n;intro T jr;classical
 by_cases rX:T=∅;· subst rX;simp
 by_cases pZ:(T∩je).Nonempty;· exact J2 hm hN jn (jI ▸ mj) σ jr pZ
 have jU:T.Nonempty:=nonempty_iff_ne_empty.mpr rX;have b4:T⊆oL N \ je:=subset_sdiff.mpr ⟨jr,disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp pZ)⟩;let Us:=co m n ci ch cj ck;let Os:=fY N je;let Ms:=Mt N W;let Tp:M4->uR:=λ A=>T∩Os A
 have b6:T.card=∑ A:M4,(Tp A).card:=by
  have c8:T=univ.biUnion Tp:=by
   ext y;simp only[Tp,ab,O,true_and,mem_inter]
   exact ⟨λ hy=>by have ov:=b4 hy;rw[← K6 hN jn,ab] at ov;obtain ⟨A,_,hyA⟩:=ov;exact ⟨A,hy,hyA⟩,
    λ ⟨_,hy,_⟩=>hy⟩
  conv_lhs=>rw[c8]
  exact card_biUnion λ _ _ _ _ c3=>(K1 c3).mono fI fI
 have b3:∀ D:M4,|((gl N cv D).card:R) - ∑ A:M4,Ms A D|<=c4 D:=λ D=>by dsimp[gl,cf,Ms];exact Ga (Finset.Subset.trans dI (cX hN)) ei D
 have a5:∀ A:M4,|((Os A).card:R) - ∑ D:M4,Ms A D|<=c4 A:=λ A=>by dsimp[Os,fY,cx,Ms];exact Ga (Finset.Subset.trans jn (dS hN)) jI A
 have b1:∀ A:M4,0<(Os A).card:=Qh hN mi a5;let α:M4->R:=λ A=>((Tp A).card:R)/((Os A).card:R);have hα:∀ A,0<=α A/\α A<=1:=λ A=>⟨by positivity,(div_le_one (by exact_mod_cast b1 A)).mpr (cl (C fI))⟩;let SA:M4->uh M4:=λ D=>univ.filter λ A=>cm A D=true;have c5:∀ D,(SA D).Nonempty:=λ D=>⟨ud,l.mpr ⟨O _,J6 D⟩⟩;let f:M4->R:=λ D=>max 0 ((SA D).sup' (c5 D) λ A=>α A - ε A D)
 have b8:∀ D,0<=f D/\f D<=1:=λ D =>
  ⟨le_max_left _ _,max_le (by norm_num) (sup'_le _ _ λ A hA=>by linarith [(hα A).2,(hε_bounds A D (l.mp hA).2).1])⟩
 have b0:∀ D:M4,f D*((Us D).card:R)<=((cF σ T∩Us D).card:R):=λ D=>by
  by_cases rN:f D=0
  . rw[rN,zero_mul];positivity
  . obtain ⟨Am,hAm,hAeq⟩:=exists_mem_eq_sup' (c5 D) λ A=>α A - ε A D;have o6:f D=α Am - ε Am D:=by have c7:f D=max 0 ((SA D).sup' (c5 D) λ A=>α A - ε A D):=rfl;rw[c7,hAeq];rcases max_choice 0 (α Am - ε Am D) with hm|hm;exact absurd (c7.symm ▸ hAeq ▸ hm) rN;exact hm
    have jm:cF σ (Tp Am)∩Us D⊆cF σ T∩Us D:=λ u hu=>by rcases mem_inter.mp hu with ⟨huN,d3⟩;rcases l.mp huN with ⟨kS,y,lR,jH⟩;exact mem_inter.mpr ⟨l.mpr ⟨kS,y,(mem_inter.mp lR).1,jH⟩,d3⟩
    rw[o6];exact (nj D Am (l.mp hAm).2 (Tp Am) fI).trans (cl (C jm))
 have a6:(W:R)-m - 8<=((cF σ T∩cq m n (ci+m) (ch - m)).card:R):=Ke hm lh (by omega) n3 dI σ eh jr jU;have b7:=Qg hm lh lg l9 l8 (cF σ T);let a4:M4->R:=λ D=>(c4 D:R)+match D with|(false,true)=>2|(false,false)=>(m:R)/2+3|(true,false)=>(m:R)/2+3|(true,true)=>2
 have a8:∀ D:M4,((gl N cv D).card:R)-((Us D).card:R)<=a4 D-c4 D:=λ D=>by
  rcases D with ⟨_|_,_|_⟩ <;> dsimp[Us,co,a4]
  . exact (Kr (by omega) lg (by omega) rb.symm).trans_eq (by ring)
  . exact (Kq (by omega) (by omega) (by omega) ra.symm).trans_eq (by ring)
  . exact (Kr (by omega) l9 l8 q_.symm).trans_eq (by ring)
  . exact (Kq (by omega) l8 le_rfl q0.symm).trans_eq (by ring)
 have a3:=uO (s:=(univ:uh M4)) λ D _ =>
  Gq (b8 D).1 (b8 D).2 (by rcases D with ⟨_|_,_|_⟩ <;> dsimp only[a4,c4] <;> positivity)
   (by linarith only [(abs_le.mp (b3 D)).1,a8 D]:(∑ A:M4,Ms A D)-((Us D).card:R)<=a4 D)
 have c6:∑ D:M4,a4 D=(m:R)+25:=(by dsimp[a4];rw[dU];simp only[Fintype.sum_bool,c4,ite_true,ite_false,up];norm_num;ring);rw[sum_sub_distrib,c6] at a3
 have nx:(∑ A:M4,α A*∑ D:M4,Ms A D) -
  ∑ A:M4,∑ D:M4,(if cm A D=true then ε A D*Ms A D else 0)<=
  ∑ D:M4,f D*(∑ A:M4,Ms A D):=by
  simp_rw[mul_sum];conv_rhs=>rw[sum_comm]
  rw[← sum_sub_distrib];refine uO λ A _=>?_;rw[← sum_sub_distrib];refine uO λ D _=>?_;have hM:=Kt mi A D;by_cases hc:cm A D=true
  . have jZ:=V ((le_sup' (λ A'=>α A' - ε A' D) (l.mpr ⟨O _,hc⟩)).trans (le_max_right _ _):α A - ε A D<=f D) hM;simp only[hc,↓reduceIte];linarith only [jZ]
  . have d0:Ms A D=0:=(by by_contra c3;exact hc (Gg (lt_of_le_of_ne hM (Ne.symm c3))));simp[hc,d0]
 have a9:=uO (s:=(univ:uh M4)) λ A _=>by have hm:α A*(Os A).card=(Tp A).card:=(by dsimp[α];field_simp[(cast_pos.mpr (b1 A)).ne']);have h1:=Gq (hα A).1 (hα A).2 (by positivity) (abs_le.mp (a5 A)).2;rw[hm] at h1;exact h1
 have b9:∑ A:M4,(c4 A:R)=15:=(by rw[dU];simp[c4];norm_num);rw[sum_sub_distrib,b9] at a9;have c9:(T.card:R)=∑ A:M4,((Tp A).card:R):=(by exact_mod_cast b6);have b2:=uO (s:=(univ:uh M4)) λ D _=>b0 D;dsimp only[Ms] at a3 nx a9;exact_mod_cast (by linarith only [a3,nx,a9,c9,b2,b7,a6,nl]:(T.card:R)<=(cF σ T).card)
def S3:ℕ:=1000000000
def Jx:ℕ:=10000000000
def _l:ℕ:=6931471803
def _e:ℕ:=6931471808
def a_ (a b:ℕ):ℕ:=(a+b-1)/b
lemma cJ {a b:ℕ} (hb:0<b):(a:R)/b<=(a_ a b:R):=by
 rw[div_le_iff₀ (by exact_mod_cast hb)];have:a+b-1<((a+b-1)/b)*b+b:=by rw[← succ_mul];exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
 exact_mod_cast (show a<=a_ a b*b by dsimp[a_];omega)
lemma _m {a d:ℕ} (hd:0<d):(a:R)/d<=(a_ (a*S3) d:R)/S3:=by have jx:(0:R)<S3:=(by norm_num[S3]);have a3:(0:R)<d:=(by exact_mod_cast hd);have h1:=(div_le_iff₀ a3).mp (cJ (a:=a*S3) hd);rw[div_le_div_iff₀ a3 jx];push_cast at h1;linarith
lemma Qe {b_ b c:ℕ} {X:R} (hX:0<=X) (jZ:b_*100000+b<=c):(b_:R)/10000*X<=((c:R)/S3-(b:R)/S3)*X:=by have jx:(0:R)<S3:=(by norm_num[S3]);have hr:((b_*100000+b:ℕ):R)/S3<=(c:R)/S3:=dr (cl jZ) jx.le;have hw:(b_:R)/10000=((b_:R)*100000)/S3:=(by norm_num[S3];ring);push_cast at hr;rw[add_div] at hr;exact V (by linarith) hX
lemma G4 (M K:ℕ) (P:ℕ->Prop) [DecidablePred P] (hP:∀ p,¬ P p->p<=K):(pL M).card<=((Icc 1 M).filter λ p=>p.Prime/\P p).card+(pL K).card:=by
 have hu:pL M⊆(Icc 1 M).filter (λ p=>p.Prime/\P p)∪pL K:=λ p hp=>by rcases mem_primesLE.mp hp with ⟨a3,jo⟩;by_cases h:P p;exact mem_union_left _ (l.mpr ⟨ag.mpr ⟨jo.pos,a3⟩,jo,h⟩);exact mem_union_right _ (mem_primesLE.mpr ⟨hP p h,jo⟩)
 exact (C hu).trans (card_union_le _ _)
lemma Gw (s:ℕ):(pL s).card<=s/2+1:=by
 have jm:pL s⊆insert 2 ((Icc 1 (s/2)).image (2*·+1)):=λ p hp=>by rcases mem_primesLE.mp hp with ⟨hps,jo⟩;by_cases mJ:p=2;exact mJ ▸ mem_insert_self _ _;have:=jo.two_le;have:=jo.eq_two_or_odd.resolve_left mJ;exact mem_insert_of_mem (aH.mpr ⟨(p-1)/2,ag.mpr ⟨by omega,by omega⟩,by omega⟩)
 refine (C jm).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1));simp[card_Icc]
lemma Jk {x k:ℕ} (hx:0<x) (h:x^8<=2^k):log (x:R)<=((k:R)/8)*((_e:R)/Jx):=by have h8:8*log (x:R)<=(k:R)*log 2:=(by rw[show (8:R)=((8:ℕ):R) by norm_num,← log_pow];exact (log_le_log (pow_pos (by exact_mod_cast hx) 8) (by exact_mod_cast h)).trans_eq (log_pow _ _));have a3:log 2<(_e:R)/Jx:=(by have:=log_two_lt_d9;norm_num[_e,Jx] at *;linarith);linarith [z a3.le (cn k)]
lemma Q0 {x k:ℕ} (h:2^k<=x^8):((k:R)/8)*((_l:R)/Jx)<=log (x:R):=by
 have: 0<x:=by
  by_contra h0;obtain rfl:x=0:=by omega
  have:=Nat.one_le_two_pow (n:=k);rw[zero_pow (by norm_num)] at h;omega
 have h8:(k:R)*log 2<=8*log (x:R):=(by rw[show (8:R)=((8:ℕ):R) by norm_num,← log_pow,← log_pow];exact log_le_log (by positivity) (by exact_mod_cast h));have a3:(_l:R)/Jx<log 2:=(by have:=log_two_gt_d9;norm_num[_l,Jx] at *;linarith);linarith [z a3.le (cn k)]
lemma Jt {a x:ℕ} (ha:2<=a) (a5:a<=x):((x:R)+1)^a<=((a:R)+1)^x:=by
 induction x,a5 using Nat.le_induction with
|base=>exact le_rfl
|succ x jZ ih =>
 have kP:(0:R)<x+1:=(by positivity);have a3:(((x:R)+2)/(x+1))^a<=(exp (1/(x+1)))^a:=pow_le_pow_left₀ (by positivity) (by rw[show ((x:R)+2)/(x+1)=1/(x+1)+1 by field_simp;ring];exact Real.add_one_le_exp _) a;rw[← exp_nat_mul] at a3;have qX:(a:R)*(1/(x+1))<=1:=(by rw[mul_one_div,div_le_one kP];exact_mod_cast (by omega:a<=x+1));have a4:=exp_le_exp.mpr qX;have a6:exp 1<=(a:R)+1:=(by linarith [exp_one_lt_d9,show (2:R)<=a by exact_mod_cast ha]);have kC:(((x:R)+1)+1)^a=(((x:R)+2)/(x+1))^a*((x:R)+1)^a:=(by rw[div_pow,show ((x:R)+1)+1=x+2 by ring,div_mul_cancel₀ _ (pow_ne_zero a kP.ne')]);push_cast;rw[kC,pow_succ'];exact (V (a3.trans (a4.trans a6)) (pow_nonneg kP.le a)).trans (z ih (by positivity))
lemma Ku {a x:ℕ} (ha:2<=a) (a3:a<=x):log ((x:R)+1)/(x:R)<=log ((a:R)+1)/(a:R):=by
 have: (a:R)*log ((x:R)+1)<=(x:R)*log ((a:R)+1):=by
  calc (a:R)*log ((x:R)+1)=log (((x:R)+1)^a):=(log_pow _ _).symm
   _<=log (((a:R)+1)^x):=log_le_log (by positivity) (Jt ha a3)
   _=(x:R)*log ((a:R)+1):=log_pow _ _
 rw[div_le_div_iff₀ (cp (by omega)) (cp (by omega))];linarith
lemma eH {x s:ℕ} (h1:s*s<=x) (h2:x<(s+1)*(s+1)):s=Nat.sqrt x:=
 Nat.eq_sqrt.mpr ⟨h1,h2⟩
def Qz (q:ℕ):ℕ:=((2^(q/4))^4)*(2^(q%4))
lemma Wb (q:ℕ):Qz q=2^q:=by dsimp[Qz];rw[← pow_mul,← pow_add,mul_comm (q/4) 4,div_add_mod]
def dB (ct da et cz b_ ef dZ d9 ek dN:ℕ):uj:=
 let jQ:=ct/2
 let ly:=_l-a_ (dZ*_e) (8*jQ)
 let j_:=a_ (ef*_e) 8
 let jt:=(ly*S3)/j_
 let kH:=a_ S3 da+a_ (2*S3) (ct-1)+a_ S3 (2*da*jQ)
 let lP:=2*_l-a_ (2*dN*_e) (8*ct)
 let kN:=a_ (ek*_e) 8
 let j3:=(lP*S3)/kN
 let lu:=(d9*_l)/8
 let jX:=a_ (2*_e*S3) (8*lu)+a_ S3 et
 let mG:=a_ (2*S3) da+a_ (8*S3) (ct-1)
 decide (
  25000<=ct/\ct<=cz /\
  da*da<=ct/\ct<(da+1)*(da+1)/\
  et*et<=8*ct/\8*ct<(et+1)*(et+1)/\
  (cz/2)^8<=Qz ef/\(ct/2+1)^8<=Qz dZ /\
  Qz d9<=(ct/32)^8/\0<d9 /\
  cz^8<=Qz ek/\(ct+1)^8<=Qz dN /\
  a_ (dZ*_e) (8*jQ)<=_l/\0<j_ /\
  kH<=jt/\b_*100000<=jt-kH /\
  a_ (2*dN*_e) (8*ct)<=2*_l/\0<kN/\0<lu /\
  jX<=j3/\b_*100000<=j3-jX /\
  jX<=jt/\mG<=jt-jX/\jX<=S3 /\
  65<=(b_*jQ)/10000/\b_<=1999/\50000<=b_*da)
lemma G2 {a3 M b7 ef dZ k2:ℕ} (c6:0<k2) (c7:2<=a3) (jG:a3<=M) (j0:M<=b7) (c3:b7^8<=2^ef) (b8:(a3+1)^8<=2^dZ) (hc:a_ (k2*dZ*_e) (8*a3)<=k2*_l) (hd:0<a_ (ef*_e) 8):(((k2*_l-a_ (k2*dZ*_e) (8*a3))*S3/a_ (ef*_e) 8:ℕ):R)/S3*((M:R)/k2)<=((pL M).card:R):=by
 have b3:(0:R)<Jx:=(by norm_num[Jx]);have jx:(0:R)<S3:=(by norm_num[S3]);have a8:(0:R)<k2:=(by exact_mod_cast c6);have c5:=Chebyshev.pi_ge M;rw[← primesLE_card_eq_primeCounting] at c5;have b0:0<log (M:R):=log_pos (by exact_mod_cast (by omega:1<M));have b2:=Jk (by omega:0<M) ((Nat.pow_le_pow_left j0 8).trans c3);have a6:=Jk (by omega:0<a3+1) b8
 have b9:(k2:R)*log ((M:R)+1)/M<=((k2*dZ:R)*_e/Jx)/(8*a3):=by
  have h1:=Ku c7 jG;push_cast at h1 a6;exact (by ring:(k2:R)*log ((M:R)+1)/M=k2*(log ((M:R)+1)/M)) ▸
   ((z h1 a8.le).trans (z (dr a6 (by positivity)) a8.le)).trans_eq (by ring)
 let a5:=k2*_l-a_ (k2*dZ*_e) (8*a3);let a9:=a_ (ef*_e) 8;have b1:log (M:R)<=(a9:R)/Jx:=b2.trans
  ((show ((ef:R)/8)*(_e/Jx)=((ef*_e:ℕ):R)/8/Jx by push_cast;ring) ▸
   dr (cJ (by norm_num)) b3.le)
 have a4:(a5:R)/Jx<=k2*log 2-k2*log ((M:R)+1)/M:=by
  have c8:(_l:R)/Jx<log 2:=by have:=log_two_gt_d9;norm_num[_l,Jx] at *;linarith
  have me:(k2:R)*log ((M:R)+1)/M<=(a_ (k2*dZ*_e) (8*a3):R)/Jx:=
   b9.trans ((show ((k2*dZ:R)*_e/Jx)/(8*a3)=((k2*dZ*_e:ℕ):R)/((8*a3:ℕ):R)/Jx by push_cast;ring) ▸
    dr (cJ (by omega)) b3.le)
  have kC:=z c8.le a8.le;dsimp[a5];rw[cast_sub hc,sub_div];push_cast;have:((k2:R)*_l)/Jx=k2*((_l:R)/Jx):=by ring
  linarith only [kC,this,me]
 have m6:((a5*S3/a9:ℕ):R)/S3<=(a5:R)/a9:=(by rw[div_le_div_iff₀ jx (by exact_mod_cast hd)];exact_mod_cast fE (a5*S3) a9);have b4:(a5:R)/a9<=(k2*log 2-k2*log ((M:R)+1)/M)/log (M:R):=by rw[show (a5:R)/a9=((a5:R)/Jx)/((a9:R)/Jx) by field_simp[b3.ne']];exact div_le_div₀ (le_trans (by positivity) a4) a4 b0 b1
 have b6:((M:R)*log 2-log ((M:R)+1))/log (M:R)=
  (k2*log 2-k2*log ((M:R)+1)/M)/log (M:R)*((M:R)/k2):=by
  field_simp[show (M:R)≠0 by exact_mod_cast (by omega:0<M).ne',a8.ne']
 linarith only [c5,b6,V (m6.trans b4) (af (cn M) a8.le)]
lemma K9 {ct N d9:ℕ} (kE:32<ct) (jG:ct<=N) (b4:2^d9<=(ct/32)^8) (a9:0<d9*_l/8):((pL (N/32)).card:R)<=((a_ (2*_e*S3) (8*(d9*_l/8))+a_ S3 ((8*ct).sqrt):ℕ):R)/S3*((N:R)/2):=by
 have a5:(0:R)<Jx:=(by norm_num[Jx]);have j8:(0:R)<N:=(by exact_mod_cast (by omega:0<N));have c3:⌊(N:R)/32⌋₊=N/32:=Nat.floor_eq_iff (by positivity) |>.mpr
  ⟨(uP (by norm_num)).mpr (by exact_mod_cast fE N 32),
   (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega:N<(N/32+1)*32))⟩
 have a8:=Chebyshev.pi_le_log4_mul_div (x:=(N:R)/32) ((lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega:32<N)));rw[c3,← primesLE_card_eq_primeCounting] at a8;let a3:=d9*_l/8
 have a4:(a3:R)/Jx<=log ((N:R)/32):=
  ((dr (show (a3:R)<=((d9*_l:ℕ):R)/8 from by
   rw[uP (by norm_num)];exact_mod_cast fE (d9*_l) 8) a5.le).trans_eq (by push_cast;ring)).trans
   ((Q0 b4).trans (log_le_log (by exact_mod_cast (by omega:0<ct/32))
    ((uP (by norm_num)).mpr (by exact_mod_cast (fE ct 32).trans jG))))
 have qo:0<sr ((N:R)/32):=sqrt_pos.mpr (by linarith only [j8]);have a6:0<(a3:R)/Jx:=(by exact_mod_cast div_pos (by exact_mod_cast a9) a5);have b1:log ((N:R)/32)=2*log (sr ((N:R)/32)):=(by rw[Real.log_sqrt (by positivity)];ring);have b0:0<log (sr ((N:R)/32)):=(by linarith only [a4,a6,b1]);have b7:log 2<=(_e:R)/Jx:=by have:=log_two_lt_d9;norm_num[_e,Jx] at *;linarith
 have b3:log 4*((N:R)/32)/log (sr ((N:R)/32))<=
  ((a_ (2*_e*S3) (8*a3):ℕ):R)/S3*((N:R)/2):=by
  have jL:log 4*((N:R)/32)/log (sr ((N:R)/32))=((2*log 2)/(8*log ((N:R)/32)))*((N:R)/2):=(by rw[show (4:R)=(2:R)^(2:ℕ) by norm_num,log_pow,b1];norm_num;field_simp[b0.ne'];ring);have b9:=div_le_div₀ (by positivity) (by linarith only [b7]:2*log 2<=2*((_e:R)/Jx))
   (by linarith only [a6]) (by linarith only [a4]:8*((a3:R)/Jx)<=8*log ((N:R)/32))
  rw[jL];refine V (b9.trans ((by push_cast;field_simp[a5.ne']:
   (2*((_e:R)/Jx))/(8*((a3:R)/Jx))=((2*_e:ℕ):R)/((8*a3:ℕ):R)) ▸ ?_)) (by linarith only [j8])
  simpa [Nat.mul_assoc] using _m (a:=2*_e) (d:=8*a3) (by omega)
 have b8:sr ((N:R)/32)<=((a_ S3 ((8*ct).sqrt):ℕ):R)/S3*((N:R)/2):=by
  have b2:0<(8*ct).sqrt:=sqrt_pos.mpr (by omega);have kJ:(0:R)<(8*ct).sqrt:=by exact_mod_cast b2
  have b6:((8*ct).sqrt:R)*sr ((N:R)/32)<=(N:R)/2:=by
   rw[← Real.sqrt_sq kJ.le,← Real.sqrt_mul (by positivity)];refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq (by positivity));have:((8*ct).sqrt:R)*(8*ct).sqrt<=8*N:=by exact_mod_cast (sqrt_le (8*ct)).trans (by omega)
   nlinarith only [this,j8]
  exact ((uP kJ).mpr (by linarith only [b6]) |>.trans_eq (one_div_mul_eq_div _ _).symm).trans
   (V (by simpa using _m (a:=1) b2) (by linarith only [j8]))
 push_cast;rw[add_div,add_mul];linarith only [a8,b3,b8]
lemma Ja {a b d1 d2:ℕ} (nZ:0<d1) (nC:0<d2) {X:R} (hX:0<=X):((a:R)/d1+(b:R)/d2)*X<=((a_ (a*S3) d1+a_ (b*S3) d2:ℕ):R)/S3*X:=by have h1:=_m (a:=a) nZ;have h2:=_m (a:=b) nC;exact V (by push_cast;rw[add_div];linarith only [h1,h2]) hX
lemma Q1 {S:uR} {N:ℕ} {P:ℕ->Prop} [DecidablePred P] (h:S=((Icc 1 (N/2)).filter λ p=>p.Prime/\P p).image (2*·)):S.card=((Icc 1 (N/2)).filter λ p=>p.Prime/\P p).card:=
 h ▸ card_image_of_injective _ λ _ _ h=>by omega
lemma Qf (b_ N:ℕ):(((b_*(N/2))/10000:ℕ):R)<=(b_:R)/10000*((N/2:ℕ):R):=by
 calc (((b_*(N/2))/10000:ℕ):R)<=((b_*(N/2):ℕ):R)/10000:=
  (uP (by norm_num)).mpr (by exact_mod_cast fE _ _)
  _=_:=by push_cast;ring
lemma Q2 {ct cz b_ ef dZ N:ℕ} (c5:25000<=ct) (jG:ct<=N) (j0:N<=cz) (b2:(cz/2)^8<=2^ef) (a9:(ct/2+1)^8<=2^dZ) (b0:a_ (dZ*_e) (8*(ct/2))<=_l) (b1:0<a_ (ef*_e) 8) (b7:b_*100000+(a_ S3 (ct.sqrt)+a_ (2*S3) (ct-1)+a_ S3 (2*ct.sqrt*(ct/2)))<=(_l-a_ (dZ*_e) (8*(ct/2)))*S3/a_ (ef*_e) 8):(b_*(N/2))/10000<=(Ew N).card:=by
 set W:=(b_*(N/2))/10000;have a5:0<ct.sqrt:=sqrt_pos.mpr (by omega);have b9:=Qf b_ N;have c6:=Q1 (S:=Ew N) rfl
 have a6:((pL (N/2)).card:R)<=(Ew N).card+((N.sqrt/2+1:ℕ):R):=by
  have:=G4 (N/2) (N.sqrt) (N.sqrt<·) λ _ h=>by omega
  have:=Gw (N.sqrt);exact_mod_cast (by omega:(pL (N/2)).card<=(Ew N).card+(N.sqrt/2+1))
 have b3:=G2 (k2:=1) (by norm_num) (by omega:2<=ct/2) (uL jG) (uL j0)
  b2 a9 (by simpa using b0) b1
 simp only[Nat.one_mul,cast_one,div_one] at b3;let a3:=2*ct.sqrt*(ct/2);let b6:=a_ S3 (ct.sqrt)+a_ (2*S3) (ct-1)+a_ S3 a3;let M:R:=(N/2:ℕ)
 have a4:((N.sqrt/2+1:ℕ):R)<=(b6:R)/S3*M:=by
  have c3:ct.sqrt*N.sqrt<=N:=(mul_le_mul_right _ (Nat.sqrt_le_sqrt jG)).trans (sqrt_le N);have b8:((N.sqrt/2:ℕ):R)<=(N.sqrt:R)/2:=(uP (by norm_num)).mpr (by exact_mod_cast fE _ 2);have kJ:(0:R)<ct.sqrt:=(by exact_mod_cast a5);have b4:(0:R)<((ct-1:ℕ):R):=by exact_mod_cast (by omega:0<ct-1)
  have nI:(N.sqrt:R)/2<=M/ct.sqrt+1/(2*ct.sqrt):=by
   have:(ct.sqrt:R)*N.sqrt<=2*M+1:=by dsimp only[M];exact_mod_cast (by omega:ct.sqrt*N.sqrt<=2*(N/2)+1)
   rw[show M/ct.sqrt+1/(2*ct.sqrt)=(2*M+1)/(2*ct.sqrt) by field_simp[kJ.ne'],
    div_le_div_iff₀ (by norm_num) (by positivity)];linarith only [this]
  have oz:(1:R)<=2*M/((ct-1:ℕ):R):=(by rw[uP b4,one_mul];dsimp only[M];exact_mod_cast (by omega:ct-1<=2*(N/2)));have sH:1/(2*(ct.sqrt:R))<=M/a3:=by have h1:(1:R)<=M/((ct/2:ℕ):R):=(one_le_div (by exact_mod_cast (by omega:0<ct/2))).mpr (by dsimp only[M];exact_mod_cast uL jG);exact (dr h1 (by positivity)).trans_eq (by dsimp[a3,M];push_cast;ring)
  have m9:=Ja (a:=1) (b:=2) a5 (by omega:0<ct-1) (cn _:0<=M);have a8:=V (_m (a:=1) (d:=a3) (Nat.mul_pos (Nat.mul_pos (by decide) a5) (Nat.div_pos (by omega:2<=ct) (by decide)))) (cn _:0<=M);simp only[Nat.one_mul,cast_one] at a8
  have mb:((N.sqrt/2+1:ℕ):R)<=((1:R)/ct.sqrt+2/((ct-1:ℕ):R))*M+(1:R)/a3*M:=by
   have:((1:R)/ct.sqrt+2/((ct-1:ℕ):R))*M+(1:R)/a3*M =
    M/ct.sqrt+2*M/((ct-1:ℕ):R)+M/a3:=by ring
   push_cast;linarith only [b8,nI,oz,sH,this]
  dsimp[b6];simp only[Nat.one_mul,cast_one,Nat.cast_ofNat] at m9
  rw[show ((a_ S3 (ct.sqrt)+a_ (2*S3) (ct-1)+a_ S3 a3:ℕ):R)/S3*M =
   ((a_ S3 (ct.sqrt)+a_ (2*S3) (ct-1):ℕ):R)/S3*M+(a_ S3 a3:R)/S3*M by push_cast;ring]
  exact mb.trans (add_le_add m9 a8)
 exact_mod_cast (by linarith only [b9,Qe (cn _:0<=M) b7,b3,a4,a6]:(W:R)<=(Ew N).card)
lemma Q3 {ct cz b_ d9 ek dN N:ℕ} (b6:25000<=ct) (jG:ct<=N) (j0:N<=cz) (a9:2^d9<=(ct/32)^8) (qe:0<d9) (a4:cz^8<=2^ek) (a3:(ct+1)^8<=2^dN) (b1:a_ (2*dN*_e) (8*ct)<=2*_l) (b2:0<a_ (ek*_e) 8) (a6:0<d9*_l/8) (b3:b_*100000+(a_ (2*_e*S3) (8*(d9*_l/8))+a_ S3 ((8*ct).sqrt))<=(2*_l-a_ (2*dN*_e) (8*ct))*S3/a_ (ek*_e) 8):(b_*(N/2))/10000<=(Ow N).card:=by
 set W:=(b_*(N/2))/10000;have b4:(W:R)<=(b_:R)/10000*((N:R)/2):=(Qf b_ N).trans (z ((uP (by norm_num)).mpr (by exact_mod_cast fE N 2)) (by positivity));have a5:((pL N).card:R)<=(Ow N).card+((pL (N/32)).card:R):=by exact_mod_cast G4 N (N/32) (N<32*·) λ _ h=>by omega
 have a8:=G2 (k2:=2) (by norm_num) (by omega) jG j0 a4 a3 b1 b2;simp only[Nat.cast_ofNat] at a8;have b0:=K9 (by omega:32<ct) jG a9 a6;exact_mod_cast (by linarith only [b4,Qe (by positivity:(0:R)<=(N:R)/2) b3,a8,b0,a5]:(W:R)<=(Ow N).card)
lemma Jb {ct m n:ℕ} (jq:m<=n) (jG:ct<=m*n):ct.sqrt*m<=m*n:=by
 by_contra! h;have:n<ct.sqrt:=by nlinarith
 nlinarith [(sqrt_le ct).trans jG,Nat.mul_le_mul_left m jq]
lemma Ka {ct cz ef dZ d9 m n:ℕ} (kR:3<=m) (jq:m<=n) (c7:25000<=ct) (jG:ct<=m*n) (j0:m*n<=cz) (b8:(cz/2)^8<=2^ef) (b1:(ct/2+1)^8<=2^dZ) (b4:2^d9<=(ct/32)^8) (b2:a_ (dZ*_e) (8*(ct/2))<=_l) (b3:0<a_ (ef*_e) 8) (a5:0<d9*_l/8) (a6:a_ (2*_e*S3) (8*(d9*_l/8))+a_ S3 ((8*ct).sqrt)<=S3) (c5:a_ (2*S3) (ct.sqrt)+a_ (8*S3) (ct-1)+(a_ (2*_e*S3) (8*(d9*_l/8))+a_ S3 ((8*ct).sqrt))<=(_l-a_ (dZ*_e) (8*(ct/2)))*S3/a_ (ef*_e) 8):m+3<=(gB (m*n)).card:=by
 set N:=m*n;have jx:(0:R)<S3:=(by norm_num[S3]);have b0:0<ct.sqrt:=sqrt_pos.mpr (by omega);have c8:=Q1 (S:=gB N) rfl
 have a9:((pL (N/2)).card:R)<=(gB N).card+((pL (N/32)).card:R):=by
  have:=G4 (N/2) (N/32) (N<32*·) λ _ h=>by omega
  exact_mod_cast (by omega:(pL (N/2)).card<=(gB N).card+(pL (N/32)).card)
 have b9:=G2 (k2:=1) (by norm_num) (by omega:2<=ct/2) (uL jG) (uL j0)
  b8 b1 (by simpa using b2) b3
 simp only[Nat.one_mul,cast_one,div_one] at b9;let a8:=a_ (2*_e*S3) (8*(d9*_l/8))+a_ S3 ((8*ct).sqrt);let M:R:=(N/2:ℕ);have a3:((pL (N/32)).card:R)<=(a8:R)/S3*M+1/2:=by have c6:(N:R)/2<=M+1/2:=(by linarith only [show (N:R)<=2*M+1 by dsimp only[M];exact_mod_cast (by omega:N<=2*(N/2)+1)]);have b6:(a8:R)/S3<=1:=(div_le_one jx).mpr (by exact_mod_cast a6);linarith only [K9 (by omega:32<ct) jG b4 a5,z c6 (af (cn a8) jx.le),b6]
 have b7:ct.sqrt*m<=N:=Jb jq jG
 have a4:(m:R)+3+1/2<=((a_ (2*S3) (ct.sqrt)+a_ (8*S3) (ct-1):ℕ):R)/S3*M:=by
  have kJ:(0:R)<ct.sqrt:=by exact_mod_cast b0
  have nI:(m:R)<=2*M/ct.sqrt+1/ct.sqrt:=by
   have:(ct.sqrt:R)*m<=2*M+1:=by dsimp only[M];exact_mod_cast b7.trans (by omega)
   rw[← add_div,uP kJ];linarith only [this]
  have oz:(4:R)<=8*M/((ct-1:ℕ):R):=(uP (by exact_mod_cast (by omega:0<ct-1))).mpr (by dsimp only[M];exact_mod_cast (by omega:4*(ct-1)<=8*(N/2)));have c3:(1:R)/ct.sqrt<=1/2:=b5 (by norm_num) (by exact_mod_cast le_sqrt.mpr (by omega:4<=ct));have hc:=Ja (a:=2) (b:=8) b0 (by omega:0<ct-1) (cn _:0<=M);simp only[Nat.cast_ofNat] at hc
  linarith only [nI,oz,c3,hc,show ((2:R)/ct.sqrt+8/((ct-1:ℕ):R))*M =
   2*M/ct.sqrt+8*M/((ct-1:ℕ):R) by ring]
 have hr:=dr (by exact_mod_cast c5:
  ((a_ (2*S3) (ct.sqrt)+a_ (8*S3) (ct-1)+a8:ℕ):R)<=
   (((_l-a_ (dZ*_e) (8*(ct/2)))*S3/a_ (ef*_e) 8:ℕ):R)) jx.le
 rw[cast_add,add_div] at hr
 exact_mod_cast (by linarith only [a9,b9,a3,a4,V hr (cn _:0<=M)]:
  (m:R)+3<=(gB N).card)
lemma eN {ct da et cz b_ ef dZ d9 ek dN m n:ℕ} (hm:3<=m) (jq:m<=n) (jG:ct<=m*n) (j0:m*n<=cz) (kK:dB ct da et cz b_ ef dZ d9 ek dN=true): let N:=m*n
 let W:=(b_*(N/2))/10000
 25000<=N/\65<=W/\m+2<=W/\10*W<=N/\W<=(dy N).card/\W<=(ej N).card/\m+3<=(de N).card:=by
 dsimp only[dB] at kK;simp only[uJ] at kK
 rcases kK with ⟨c6,_,d3,d0,b8,b6,a6,a4,a5,b3,a9,a3,
  b1,b2,b7,d6,c7,c8,a8,b9,d5,b4,c3,c5,mj,hw1999,c9⟩
 rw[Wb] at a6 a4 a5 a9 a3;have h1:=eH d3 d0;have h2:=eH b8 b6;subst h1 h2;set N:=m*n;set W:=(b_*(N/2))/10000;have b0:ct.sqrt*m<=N:=Jb jq jG;have kF:m+2<=W:=by have h1:50000*m<=b_*N:=(mul_le_mul_right m c9).trans (by rw[mul_assoc];exact Nat.mul_le_mul_left b_ b0);exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw[mul_comm];nlinarith only [h1,show N<=2*(N/2)+1 by omega,hw1999,hm])
 have d4:10*W<=N:=by have m7:W*10000<=b_*(N/2):=fE _ _;have: b_*(N/2)<=1999*(N/2):=Nat.mul_le_mul_right _ hw1999;omega
 exact ⟨by omega,mj.trans (uL (uK _ (uL jG))),kF,d4,
  Q2 c6 jG j0 a6 a4 b1 b2 (Nat.add_le_of_le_sub b7 d6),
  Q3 c6 jG j0 a5 b3 a9 a3 c7 c8 a8 (Nat.add_le_of_le_sub b9 d5),
  Ka hm jq c6 jG j0 a6 a4 a5 b1 b2 a8 c5 (Nat.add_le_of_le_sub b4 c3)⟩
def Gr (n d a3:ℕ):uj:=
 match a3 with|0=>false|a3+1=>if d*d>n then true else if n%d=0 then false else Gr n (d+1) a3
def Q4 (n:ℕ):uj:=2<=n && Gr n 2 n
lemma Kf {n d a3:ℕ} (h:Gr n d a3=true) (a4:∀ k,2<=k->k<d->¬ k∣n) (hn:2<=n):n.Prime:=by
 induction a3 generalizing d with
|zero=>simp[Gr] at h
|succ f ih =>
 dsimp[Gr] at h;split_ifs at h with jC hmod
 . by_contra hnpr;have h2:=(Nat.minFac_prime (n:=n) (by omega)).two_le;have jD:¬ n.minFac<d:=λ h'=>a4 _ h2 h' (Nat.minFac_dvd n);have a5:n.minFac*n.minFac<=n:=(by simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnpr);nlinarith only [jC,jD,a5]
 . exact ih h (λ k a6 a8 hd=>by by_cases he:k=d;subst he;exact hmod (Nat.mod_eq_zero_of_dvd hd);exact a4 k a6 (by omega) hd)
lemma Q5 {n:ℕ} (h:Q4 n=true):n.Prime:=by simp only[Q4,uo,uJ] at h;exact Kf h.2 (λ _ _ _=>by omega) h.1
def Js:uS->uj
|[]=>true|[_]=>true|a :: b :: t=>decide (a<b) && Js (b :: t)
lemma Gs:∀ l:uS,Js l=true->l.Pairwise (·<·)
|[],_=>.nil|[_],_=>List.pairwise_singleton _ _
|a :: b :: t,h=>by simp only[Js,uo,uJ] at h;have ih:=Gs (b :: t) h.2;refine .cons (λ c hc=>?_) ih;rcases mem_cons.mp hc with rfl|hct;exact h.1;exact h.1.trans ((eW.mp ih).1 c hct)
def cy:uS:=
 [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
  97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,
  197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,
  313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,
  439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,
  571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,
  691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,
  829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,
  977,983,991,997]
abbrev fO:=cy.toFinset
lemma Qk:cy.all (λ q=>Q4 q && decide (11<=q/\q<=997))=true:=by decide +kernel
lemma Qc:Js cy=true:=by decide +kernel
lemma cE:∀ q∈cy,um q/\11<=q/\q<=997:=λ q hq=>by have ha:=List.all_eq_true.mp Qk q hq;simp only[uo,uJ] at ha;exact ⟨Q5 ha.1,ha.2⟩
lemma _9:cy.Pairwise (·<·):=Gs cy Qc
lemma Qm:cy.Nodup:=_9.imp λ h=>ne_of_lt h
def _d:ℕ:=1000000000000000000
def cC:ℕ:=1000000000000
structure V9 where
 v0:ℕ
 v1:ℕ
 v2:ℕ
 v3:ℕ
 v4:ℕ
 v5:ℕ
 v6:ℕ
 v7:ℕ
 v8:ℕ
def V9.get (a:V9):ℕ->ℕ
|0=>a.v0|1=>a.v1|2=>a.v2|3=>a.v3|4=>a.v4
|5=>a.v5|6=>a.v6|7=>a.v7|8=>a.v8|_=>0
def V9.add (a b:V9):V9:=
 ⟨a.v0+b.v0,a.v1+b.v1,a.v2+b.v2,a.v3+b.v3,a.v4+b.v4,a.v5+b.v5,a.v6+b.v6,a.v7+b.v7,a.v8+b.v8⟩
lemma V9.add_get (a b:V9) (m:ℕ):(a.add b).get m=a.get m+b.get m:=by rcases m with _|_|_|_|_|_|_|_|_|_ <;> rfl
def J7 (a:V9) (d1 d2 d3 d4 d5 d6 d7 d8:ℕ):V9:=
 ⟨0,a_ a.v0 d1,a_ (2*a.v1) d1+a_ a.v0 d2,
  a_ (3*a.v2) d1+a_ (3*a.v1) d2+a_ a.v0 d3,
  a_ (4*a.v3) d1+a_ (6*a.v2) d2+a_ (4*a.v1) d3+a_ a.v0 d4,
  a_ (5*a.v4) d1+a_ (10*a.v3) d2+a_ (10*a.v2) d3+a_ (5*a.v1) d4+a_ a.v0 d5,
  a_ (6*a.v5) d1+a_ (15*a.v4) d2+a_ (20*a.v3) d3+a_ (15*a.v2) d4+a_ (6*a.v1) d5+a_ a.v0 d6,
  a_ (7*a.v6) d1+a_ (21*a.v5) d2+a_ (35*a.v4) d3+a_ (35*a.v3) d4+a_ (21*a.v2) d5+a_ (7*a.v1) d6+a_ a.v0 d7,
  a_ (8*a.v7) d1+a_ (28*a.v6) d2+a_ (56*a.v5) d3+a_ (70*a.v4) d4+a_ (56*a.v3) d5+a_ (28*a.v2) d6+a_ (8*a.v1) d7+a_ a.v0 d8⟩
lemma W0 (a:V9) (d:ℕ->ℕ) {m:ℕ} (hm:m<=8):(J7 a (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8)).get m=∑ j∈Icc 1 m,a_ (m.choose j*a.get (m-j)) (d j):=by
 have hi:∀ k,Icc 1 (k+1)=insert (k+1) (Icc 1 k):=λ k=>by ext x;simp[mem_Icc];omega
 interval_cases m <;> simp[J7,V9.get,hi,Nat.choose,mul_comm] <;> ring
structure eU where
 l0:V9
 l1:V9
 l2:V9
 l3:V9
 c0:V9
 c1:V9
 c2:V9
 h:V9
def W9:eU:=let r0:V9:=⟨_d,0,0,0,0,0,0,0,0⟩;let rz:V9:=⟨0,0,0,0,0,0,0,0,0⟩;⟨r0,rz,rz,rz,r0,rz,rz,r0⟩
def _0 (q:ℕ):ℕ:=
 let a:=if 16*16<=q then 16 else 0
 let a:=if (a+8)*(a+8)<=q then a+8 else a
 let a:=if (a+4)*(a+4)<=q then a+4 else a
 let a:=if (a+2)*(a+2)<=q then a+2 else a
 if (a+1)*(a+1)<=q then a+1 else a
lemma W4 (q:ℕ):_0 q<=q.sqrt:=by
 refine le_sqrt.mpr ?_
 have s:∀ a s:ℕ,a*a<=q->(if (a+s)*(a+s)<=q then a+s else a)*(if (a+s)*(a+s)<=q then a+s else a)<=q:=
  λ a s ha=>by split_ifs with h <;> assumption
 dsimp only[_0];exact s _ 1 (s _ 2 (s _ 4 (s _ 8 (by split_ifs with h;exact h;omega))))
lemma W1 {q:ℕ} (hq:4<=q):0<_0 q:=by dsimp only[_0];split_ifs <;> omega
def Wc (a:V9) (q:ℕ):V9:=
 let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q;let q9:=q8*q
 J7 a q2 q3 q4 q5 q6 q7 q8 q9
def Wd (a:V9) (q:ℕ):V9:=
 let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q
 J7 a q q2 q3 q4 q5 q6 q7 q8
def Wf (a:V9) (q:ℕ):V9:=
 let r:=_0 q;let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q
 J7 a (r*q) (r*q2) (r*q3) (r*q4) (r*q5) (r*q6) (r*q7) (r*q8)
def K3 (q:ℕ) (st:eU):eU:=
 ⟨st.l0,st.l1.add (Wc st.l0 q),st.l2.add (Wc st.l1 q),(st.l3.add (Wc st.l2 q)).add (Wc st.l3 q),
  st.c0,st.c1.add (Wd st.c0 q),st.c2.add (Wd st.c1 q),st.h.add (Wf st.h q)⟩
def Gd:uS->eU|[]=>W9|q :: t=>K3 q (Gd t) def G0:eU:=Gd cy
def Kv (m:ℕ):ℕ:=a_ (G0.l0.get m+G0.l1.get m+G0.l2.get m+G0.l3.get m) 1000000
def Qn (m:ℕ):ℕ:=a_ (G0.l1.get m+G0.l2.get m) 1000000
def Qt (m:ℕ):ℕ:=a_ (G0.l3.get m) 1000000
def Q6 (m:ℕ):ℕ:=a_ (G0.c1.get m+G0.c2.get m) 1000000
def Qu (m:ℕ):ℕ:=a_ (G0.h.get m) 1000000
def dt (x:ℕ):R:=∑ q∈cy.toFinset,if q∣x then (1:R)/q else 0
def _a {ι:Type*} [ui ι] (S:uR) (σ:ι->↑S):uR:=univ.image λ i=>(σ i).val
def Gt {ι:Type*} [ui ι] (S:uR) (σ:ι->↑S):R:=∏ i:ι,(1:R)/(σ i).val
def _h {ι:Type*} [ui ι] (S:uR) (σ:ι->↑S):ℕ:=∏ p∈_a S σ,p
def J3 {ι:Type*} [ui ι] (S:uR) (σ:ι->↑S):ℕ:=∏ p∈_a S σ,p.sqrt
def _b (ι:Type*) [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):R:=
 ∑ σ:ι->↑P.toFinset,if min 3 (_a P.toFinset σ).card=s then Gt P.toFinset σ/(_h P.toFinset σ:R) else 0
def _j (ι:Type*) [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):R:=
 ∑ σ:ι->↑P.toFinset,if (_a P.toFinset σ).card=s then Gt P.toFinset σ else 0
def _t (ι:Type*) [ui ι] [DecidableEq ι] (P:uS):R:=
 ∑ σ:ι->↑P.toFinset,Gt P.toFinset σ/(J3 P.toFinset σ:R)
lemma _o {a:V9} {d:ℕ->ℕ} {m:ℕ} (hm:m<=8) (hd:∀ j,0<d j) {f:ℕ->R} (hf:∀ k ≤ m,f k<=(a.get k:R)/_d):∑ j∈Icc 1 m,(m.choose j:R)/(d j:R)*f (m-j)<=((J7 a (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8)).get m:R)/_d:=by
 rw[W0 a d hm,cast_sum,sum_div];refine uO λ j hj=>?_;have h1:=ag.mp hj;have kD:(0:R)<_d:=(by norm_num[_d]);have: (0:R)<d j:=by exact_mod_cast hd j
 exact (z (hf (m-j) (by omega)) (by positivity)).trans <|
  (by push_cast;ring:(m.choose j:R)/d j*((a.get (m-j):R)/_d)=
   (((m.choose j*a.get (m-j):ℕ):R)/d j)/_d) ▸ dr (cJ (hd j)) kD.le
lemma _5 {m q:ℕ} {P':uS} (a4:q ∉ P'.toFinset) (f:uR->ℕ->R):(∑ σ:Fin m->↑(q :: P').toFinset,Gt (q :: P').toFinset σ*f (_a (q :: P').toFinset σ) (_a (q :: P').toFinset σ).card)=(∑ σ':Fin m->↑P'.toFinset,Gt P'.toFinset σ'*f (_a P'.toFinset σ') (_a P'.toFinset σ').card)+∑ j∈Icc 1 m,(m.choose j:R)/((q:R)^j)*(∑ σ':Fin (m-j)->↑P'.toFinset,Gt P'.toFinset σ'*f (insert q (_a P'.toFinset σ')) ((_a P'.toFinset σ').card+1)):=by
 let F:=P'.toFinset;let F1:=insert q F;let fJ:uh (Fin m)->uR->R:=λ J S=>if J=∅ then f S S.card else f (insert q S) (S.card+1);have a6:(q :: P').toFinset=F1:=(by ext;simp[F,F1]);let a9:(Fin m->↑(q :: P').toFinset) ≃ (Fin m->↑F1):=⟨λ σ i=>⟨(σ i).val,a6 ▸ (σ i).2⟩,λ σ i=>⟨(σ i).val,a6.symm ▸ (σ i).2⟩,λ _=>rfl,λ _=>rfl⟩
 rw[Fintype.sum_equiv a9 _ (λ σ=>Gt F1 σ*f (_a F1 σ) (_a F1 σ).card) λ σ=>by
  have b6:_a F1 (a9 σ)=_a (q :: P').toFinset σ:=by ext;simp[_a,a9]
  rw[b6];rfl]
 let φ:(Fin m->↑F1)->uh (Fin m):=λ σ=>univ.filter λ i=>(σ i).val=q;rw[← sum_fiberwise univ φ]
 have a8:∀ J:uh (Fin m),
  (∑ σ∈univ.filter (λ σ=>φ σ=J),Gt F1 σ*f (_a F1 σ) (_a F1 σ).card)=
  (1/(q:R)^J.card)*∑ σ':Fin (m-J.card)->↑F,Gt F σ'*fJ J (_a F σ'):=λ J=>by
  let a3:({i:Fin m // i ∉ J}->↑F)->(Fin m->↑F1):=λ σ' i=>if hi:i∈J then ⟨q,mem_insert_self _ _⟩ else ⟨(σ' ⟨i,hi⟩).val,mem_insert_of_mem (σ' ⟨i,hi⟩).2⟩
  have b2:(∑ σ∈univ.filter (λ σ=>φ σ=J),Gt F1 σ*f (_a F1 σ) (_a F1 σ).card)=
   ∑ σ':{i:Fin m // i ∉ J}->↑F,(1/(q:R)^J.card)*(Gt F σ'*fJ J (_a F σ')):=
   (sum_bij (λ σ' _=>a3 σ') (λ σ' _=>l.mpr ⟨O _,by
    ext i;simp only[φ,l,O,true_and,a3];split_ifs with hi;simp[hi];exact ⟨λ nA=>absurd (nA ▸ (σ' ⟨i,hi⟩).2) a4,λ h=>absurd h hi⟩⟩)
    (λ _ _ _ _ jL=>by ext ⟨i,hi⟩;have:=congrFun jL i;simp only[a3,dif_neg hi,Subtype.mk.injEq] at this;exact this)
    (λ σ hσ=>by rcases l.mp hσ with ⟨_,rfl⟩;refine ⟨λ i=>⟨(σ i.1).val,(mem_insert.mp (σ i.1).2).resolve_left λ nA=>i.2 (l.mpr ⟨O _,nA⟩)⟩,O _,?_⟩;ext i;dsimp only[a3];split_ifs with hi;exact (l.mp hi).2.symm;rfl)
    λ σ' _=>by
     have hw:Gt F1 (a3 σ')=(1/(q:R)^J.card)*Gt F σ':=by
      have jo:=prod_filter_mul_prod_filter_not univ (·∈J) λ i=>(1:R)/(a3 σ' i).val;rw[show univ.filter (·∈J)=J by ext;simp] at jo;have mY:∏ i∈J,(1:R)/(a3 σ' i).val=1/(q:R)^J.card:=by rw[prod_congr rfl λ i hi=>by change (1:R)/(a3 σ' i).val=1/(q:R);simp[a3,hi],prod_const,one_div_pow]
      have mJ:∏ i∈univ.filter (· ∉ J),(1:R)/(a3 σ' i).val=Gt F σ':=
       (prod_bij (λ i _=>i.1) (λ i _=>l.mpr ⟨O _,i.2⟩) (λ _ _ _ _ h=>Subtype.ext h)
        (λ i hi=>⟨⟨i,(l.mp hi).2⟩,O _,rfl⟩) λ i _=>by simp[a3,i.2]).symm
      simp only[Gt,← jo,mY,mJ]
     have b7:q ∉ _a F σ':=λ h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a4 (hi ▸ (σ' i).2)
     by_cases qc:J=∅
     . have hs:_a F1 (a3 σ')=_a F σ':=by
        ext x;simp only[_a,aH,O,true_and,a3]
        exact ⟨λ ⟨i,hi⟩=>by have a5:i ∉ J:=(by simp[qc]);rw[dif_neg a5] at hi;exact ⟨⟨i,a5⟩,hi⟩,
         λ ⟨i,hi⟩=>⟨i.1,by simpa [dif_neg i.2] using hi⟩⟩
       rw[hs,hw];dsimp[fJ];rw[uC qc,mul_assoc]
     . have hs:_a F1 (a3 σ')=insert q (_a F σ'):=by
        ext x;simp only[_a,mem_insert,aH,O,true_and,a3];constructor
        . rintro ⟨i,hi⟩;by_cases a5:i∈J;exact .inl (by rw[dif_pos a5] at hi;exact hi.symm);exact .inr ⟨⟨i,a5⟩,by rw[dif_neg a5] at hi;exact hi⟩
        . rintro (rfl|⟨i,hi⟩);obtain ⟨i0,hi0⟩:=nonempty_iff_ne_empty.mpr qc;exact ⟨i0,by simp[hi0]⟩
          exact ⟨i.1,by simpa [dif_neg i.2] using hi⟩
       rw[hs,card_insert_of_notMem b7,hw];dsimp[fJ];rw[uD qc,mul_assoc]).symm
  refine (b2.trans (mul_sum _ _ _).symm).trans (us _ ?_);let eJ:=Fintype.equivFinOfCardEq (by rw[Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]:Fintype.card {i:Fin m // i ∉ J}=m-J.card);let b0:({i:Fin m // i ∉ J}->↑F) ≃ (Fin (m-J.card)->↑F):=⟨(· ∘ eJ.symm),(· ∘ eJ),λ _=>by ext;simp,λ _=>by ext;simp⟩;refine Fintype.sum_equiv b0 _ _ λ σ'=>?_;have hs:_a F (b0 σ')=_a F σ':=(by ext x;simp only[_a,aH,O,true_and,b0];exact ⟨λ ⟨k,hk⟩=>⟨eJ.symm k,hk⟩,λ ⟨i,hi⟩=>⟨eJ i,by simpa using hi⟩⟩);rw[hs];congr 1;exact (Fintype.prod_equiv eJ.symm _ _ λ _=>rfl).symm
 simp_rw[a8]
 rw[← sum_fiberwise_of_maps_to (s:=(univ:uh (uh (Fin m)))) (t:=range (m+1)) (g:=card)
  λ J _=>ae.mpr (Nat.lt_succ_of_le (J.card_le_univ.trans_eq (Fintype.card_fin m)))]
 rw[show range (m+1)=insert 0 (Icc 1 m) by ext;simp;omega,sum_insert (by simp)];let G:ℕ->R:=λ j=>∑ σ':Fin (m-j)->↑F,Gt F σ'*f (insert q (_a F σ')) ((_a F σ').card+1);congr 1
 . rw[show (univ.filter λ J:uh (Fin m)=>J.card=0)={∅} by ext;simp[card_eq_zero],sum_singleton];simp[fJ,F];rfl
 . refine a0 rfl λ j hj=>?_;have b3:j≠0:=(by have:=ag.mp hj;omega);let Pj:uh (uh (Fin m)):=univ.filter λ J=>J.card=j
   calc (∑ J∈Pj,(1/(q:R)^J.card)*∑ σ':Fin (m-J.card)->↑F,Gt F σ'*fJ J (_a F σ'))
   =∑ _J∈Pj,(1/(q:R)^j)*G j:=a0 rfl λ J hJ=>by have b1:=(l.mp hJ).2;have b4:J≠∅:=λ h=>b3 (by rw[← b1,h,card_empty]);rw[b1];simp_rw[fJ,uD b4];rfl
    _=_:=by
     rw[am,show Pj.card=m.choose j by
      rw[show Pj=powersetCard j univ by ext;simp[Pj,mem_powersetCard],card_powersetCard,card_univ,Fintype.card_fin],
      uQ];ring
lemma Kg (q:ℕ) (a:V9):Wc a q=J7 a (q^(1+1)) (q^(2+1)) (q^(3+1)) (q^(4+1)) (q^(5+1)) (q^(6+1)) (q^(7+1)) (q^(8+1)):=by dsimp[Wc];simp only[pow_succ,pow_zero,one_mul]
lemma W5 (q:ℕ) (a:V9):Wd a q=J7 a (q^1) (q^2) (q^3) (q^4) (q^5) (q^6) (q^7) (q^8):=by dsimp[Wd];simp only[pow_succ,pow_zero,one_mul]
lemma W6 (q:ℕ) (a:V9):Wf a q=J7 a (_0 q*q^1) (_0 q*q^2) (_0 q*q^3) (_0 q*q^4) (_0 q*q^5) (_0 q*q^6) (_0 q*q^7) (_0 q*q^8):=by dsimp[Wf];simp only[pow_succ,pow_zero,one_mul]
lemma G8 {ι:Type*} [ui ι] {S:uR} {q:ℕ} {σ:ι->↑S} (hq:q ∉ _a S σ):((∏ p∈insert q (_a S σ),p:ℕ):R)=(q:R)*(_h S σ:R):=by rw[prod_insert hq,cast_mul];rfl
lemma _w {ι:Type*} [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):_b ι P s=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*(if min 3 (_a P.toFinset σ).card=s then (1:R)/((∏ p∈_a P.toFinset σ,p:ℕ):R) else 0):=
 a0 rfl λ _ _=>by dsimp[_h];split_ifs <;> ring
lemma G5 {ι:Type*} [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):_j ι P s=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*(if (_a P.toFinset σ).card=s then (1:R) else 0):=
 a0 rfl λ _ _=>by split_ifs <;> ring
lemma Jm {ι:Type*} [ui ι] [DecidableEq ι] (P:uS):_t ι P=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*((1:R)/((∏ p∈_a P.toFinset σ,p.sqrt:ℕ):R)):=
 a0 rfl λ _ _=>by dsimp[J3];ring
lemma Qv {q m a3:ℕ} (nI:1<=a3) (oz:a3<=2) {P':uS} (hq:0<q) (a4:q ∉ P'.toFinset) {ap ac:V9} (hm:m<=8) (hp:∀ k ≤ m,_b (Fin k) P' (a3-1)<=(ap.get k:R)/_d) (hc:_b (Fin m) P' a3<=(ac.get m:R)/_d):_b (Fin m) (q :: P') a3<=((ac.add (Wc ap q)).get m:R)/_d:=by
 let F:=P'.toFinset
 rw[_w,_5 a4 λ S c=>if min 3 c=a3 then (1:R)/((∏ p∈S,p:ℕ):R) else 0,
  ← _w,Kg,V9.add_get,cast_add,add_div]
 refine add_le_add hc ((a0 rfl λ (j:ℕ) _=>by
  have a5:∀ σ':Fin (m-j)->↑F,
   Gt F σ'*(if min 3 ((_a F σ').card+1)=a3 then (1:R)/((∏ p∈insert q (_a F σ'),p:ℕ):R) else 0)=
   (1/(q:R))*(if min 3 (_a F σ').card=a3-1 then Gt F σ'/(_h F σ':R) else 0):=λ σ'=>by
   have a6:q ∉ _a F σ':=λ h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a4 (hi ▸ (σ' i).2)
   by_cases h0:(_a F σ').card=a3-1
   . rw[uC (by omega),uC (by omega),G8 a6];ring
   . rw[uD (by omega),uD (by omega)];ring
  dsimp only[F] at a5;simp_rw[a5,← mul_sum];dsimp only[_b];push_cast;rw[pow_succ];ring).trans_le
  (_o hm (λ j=>pow_pos hq (j+1)) λ k hk=>hp k (by omega)))
lemma Qw {q m a3:ℕ} (nI:1<=a3) (oz:a3<=2) {P':uS} (hq:0<q) (a4:q ∉ P'.toFinset) {ap ac:V9} (hm:m<=8) (hp:∀ k ≤ m,_j (Fin k) P' (a3-1)<=(ap.get k:R)/_d) (hc:_j (Fin m) P' a3<=(ac.get m:R)/_d):_j (Fin m) (q :: P') a3<=((ac.add (Wd ap q)).get m:R)/_d:=by
 let F:=P'.toFinset
 rw[G5,_5 a4 λ _ c=>if c=a3 then (1:R) else 0,
  ← G5,W5,V9.add_get,cast_add,add_div]
 refine add_le_add hc ((a0 rfl λ (j:ℕ) _=>by
  rw[show (∑ σ':Fin (m-j)->↑F,Gt F σ'*(if (_a F σ').card+1=a3 then (1:R) else 0))=
   _j (Fin (m-j)) P' (a3-1) from a0 rfl λ σ' _=>by dsimp only[F];by_cases h:(_a P'.toFinset σ').card+1=a3 <;> [rw[uC h,uC (by omega),mul_one];rw[uD h,uD (by omega),mul_zero]]]
  push_cast;rfl).trans_le (_o hm (λ j=>pow_pos hq j) λ k hk=>hp k (by omega)))
lemma Qp (P:uS) (b2:P.Nodup) (hp:∀ q∈P,11<=q):∀ m ≤ 8,_b (Fin m) P 0<=((Gd P).l0.get m:R)/_d/\_b (Fin m) P 1<=((Gd P).l1.get m:R)/_d/\_b (Fin m) P 2<=((Gd P).l2.get m:R)/_d/\_b (Fin m) P 3<=((Gd P).l3.get m:R)/_d/\_j (Fin m) P 0<=((Gd P).c0.get m:R)/_d/\_j (Fin m) P 1<=((Gd P).c1.get m:R)/_d/\_j (Fin m) P 2<=((Gd P).c2.get m:R)/_d/\_t (Fin m) P<=((Gd P).h.get m:R)/_d:=by
 induction P with
|nil =>
 intro m _;rcases m with _|m'
 . have b0:(univ:uh (Fin 0->↑([]:uS).toFinset))={Fin.elim0}:=by
    ext σ;exact iff_of_true (O _) (mem_singleton.mpr (Subsingleton.elim _ _))
   simp only[_b,_j,_t,b0,sum_singleton,_a,Gt,_h,J3,
    Gd,W9,V9.get,univ_eq_empty,image_empty,card_empty,prod_empty,ite_true]
   norm_num[_d]
 . simp only[_b,_j,_t,List.toFinset_nil];have hz:∀ f:(Fin (m'+1)->↑(∅:uR))->R,∑ σ,f σ=0:=λ f=>sum_eq_zero λ σ _=>absurd (σ 0).2 (notMem_empty _)
   repeat' constructor
   all_goals exact (hz _).trans_le (div_nonneg (cn _) (cn _))
|cons q P' ih =>
 let F:=P'.toFinset;have qC:=(nodup_cons.mp b2).2;have a3:q ∉ F:=(by simpa [F] using (nodup_cons.mp b2).1);have sQ:∀ p∈P',11<=p:=λ p h=>hp p (fu q h);have:=hp q e0;have ih':=ih qC sQ;intro m hm;set st':=Gd P';have a5:∀ k:ℕ,0<q^k:=λ k=>pow_pos (by omega) k;have a4:0<_0 q:=W1 (by omega);have a9:∀ {j:ℕ} (σ':Fin (m-j)->↑F),q ∉ _a F σ':=λ σ' h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a3 (hi ▸ (σ' i).2)
 have b7:_b (Fin m) (q :: P') 0<=((K3 q st').l0.get m:R)/_d:=by
  have hs:=_5 (m:=m) a3 λ S c=>if min 3 c=0 then (1:R)/((∏ p∈S,p:ℕ):R) else 0;have a8:∀ c,min 3 (c+1)≠0:=λ _=>by omega
  simp only[a8,↓reduceIte,mul_zero,sum_const_zero,add_zero] at hs;rw[_w,hs,← _w];exact (ih' m hm).1
 have b3:_b (Fin m) (q :: P') 3<=((K3 q st').l3.get m:R)/_d:=by
  have b1:=add_le_add (add_le_add (ih' m hm).2.2.2.1
   (_o hm (λ j=>a5 (j+1)) λ k hk=>(ih' k (by omega)).2.2.1))
   (_o hm (λ j=>a5 (j+1)) λ k hk=>(ih' k (by omega)).2.2.2.1)
  rw[_w,_5 (m:=m) a3 λ S c=>if min 3 c=3 then (1:R)/((∏ p∈S,p:ℕ):R) else 0,
   ← _w];dsimp only[K3]
  rw[Kg q st'.l2,Kg q st'.l3,V9.add_get,V9.add_get,cast_add,cast_add,add_div,add_div]
  refine ((us (_b (Fin m) P' 3+·) ((a0 rfl λ (j:ℕ) _=>by
   have hc:∀ σ':Fin (m-j)->↑F,
    Gt F σ'*(if min 3 ((_a F σ').card+1)=3 then (1:R)/((∏ p∈insert q (_a F σ'),p:ℕ):R) else 0)=
    (1/(q:R))*((if min 3 (_a F σ').card=2 then Gt F σ'/(_h F σ':R) else 0)+
     (if min 3 (_a F σ').card=3 then Gt F σ'/(_h F σ':R) else 0)):=λ σ'=>by
    by_cases nD:(_a F σ').card=2
    . rw[nD,uC (by decide),uC (by decide),uD (by decide),G8 (a9 σ')];ring
    . by_cases tR:3<=(_a F σ').card
      . rw[uC (by omega),uD (by omega),uC (by omega),G8 (a9 σ')];ring
      . simp[show min 3 ((_a F σ').card+1)≠3 by omega,show min 3 (_a F σ').card≠2 by omega,show min 3 (_a F σ').card≠3 by omega]
   dsimp only[F] at hc;simp_rw[hc,← mul_sum,sum_add_distrib,mul_add];dsimp only[_b];push_cast;rw[pow_succ];ring).trans
   sum_add_distrib)).trans (add_assoc _ _ _).symm).trans_le b1
 have b4:_j (Fin m) (q :: P') 0<=((K3 q st').c0.get m:R)/_d:=by have hs:=_5 (m:=m) a3 λ _ c=>if c=0 then (1:R) else 0;simp only[Nat.add_one_ne_zero,↓reduceIte,mul_zero,sum_const_zero,add_zero] at hs;rw[G5,hs,← G5];exact (ih' m hm).2.2.2.2.1
 have hH:_t (Fin m) (q :: P')<=((K3 q st').h.get m:R)/_d:=by
  have hs:=_5 (m:=m) a3 λ S _=>(1:R)/((∏ p∈S,p.sqrt:ℕ):R);rw[Jm,hs,← Jm]
  have a6:=add_le_add (le_refl (_t (Fin m) P'))<| uO (s:=Icc 1 m) λ j hj=>by
   have mR:∑ σ':Fin (m-j)->↑F,Gt F σ'*((1:R)/((∏ p∈insert q (_a F σ'),p.sqrt:ℕ):R))<=
    (1/(_0 q:R))*_t (Fin (m-j)) P':=by
    dsimp only[_t];rw[mul_sum];refine uO λ σ' _=>?_
    have hl:Gt F σ'*((1:R)/((∏ p∈insert q (_a F σ'),p.sqrt:ℕ):R))=
     (1/(q.sqrt:R))*(Gt F σ'/(J3 F σ':R)):=by
     rw[prod_insert (a9 σ'),cast_mul];dsimp[J3];ring
    exact hl ▸ V (b5 (by exact_mod_cast a4) (by exact_mod_cast W4 q)) (af (aB λ _ _=>by positivity) (cn _))
   exact (z mR (by positivity:(0:R)<=(m.choose j:R)/(q:R)^j)).trans_eq
    (show (m.choose j:R)/(q:R)^j*((1/(_0 q:R))*_t (Fin (m-j)) P')=
     (m.choose j:R)/((_0 q*q^j:ℕ):R)*_t (Fin (m-j)) P' by push_cast;ring)
  have b6:=_o (a:=st'.h) (d:=λ j=>_0 q*q^j) hm (λ j=>mul_pos a4 (a5 j))
   λ k hk=>(ih' k (by omega)).2.2.2.2.2.2.2
  dsimp only[K3];rw[W6,V9.add_get,cast_add,add_div];exact a6.trans (add_le_add (ih' m hm).2.2.2.2.2.2.2 b6)
 exact ⟨b7,
  Qv (by norm_num) (by norm_num) (by omega) a3 hm (λ k hk=>(ih' k (by omega)).1) (ih' m hm).2.1,
  Qv (by norm_num) (by norm_num) (by omega) a3 hm (λ k hk=>(ih' k (by omega)).2.1) (ih' m hm).2.2.1,
  b3,b4,
  Qw (by norm_num) (by norm_num) (by omega) a3 hm (λ k hk=>(ih' k (by omega)).2.2.2.2.1) (ih' m hm).2.2.2.2.2.1,
  Qw (by norm_num) (by norm_num) (by omega) a3 hm (λ k hk=>(ih' k (by omega)).2.2.2.2.2.1) (ih' m hm).2.2.2.2.2.2.1,
  hH⟩
structure eM where
 ga:uS
 gH:uS
 m3:uS
 gI:uS
 mh:uS
 deriving DecidableEq
def We:ℕ->ℕ|2=>0|3=>1|4=>2|5=>3|6=>4|_=>5 def eM.getK (l:uS) (k:ℕ):ℕ:=l.getD (We k) 0
abbrev gk:=eM.getK
def dp:uS:=[2,3,4,5,6,8]
def W7:eM:=
 let st:=G0
 ⟨dp.map λ m=>a_ (st.l0.get m+st.l1.get m+st.l2.get m+st.l3.get m) 1000000,
  dp.map λ m=>a_ (st.l1.get m+st.l2.get m) 1000000,
  dp.map λ m=>a_ (st.l3.get m) 1000000,
  dp.map λ m=>a_ (st.c1.get m+st.c2.get m) 1000000,
  dp.map λ m=>a_ (st.h.get m) 1000000⟩
def dD:eM:=
 ⟨[2615546220,284585437,36423857,5310655,862352,29255],
  [2615546220,266263095,30238219,3721962,487914,9635],
  [0,18322343,6185639,1588694,374439,19620],
  [1044258458790,90192847371,9422307328,1078988607,130638560,2179920],
  [33756654912,7710471085,1934185401,522688451,150182395,14378376]⟩
abbrev dL:=dD
lemma Wa:W7=dL:=by decide +kernel
lemma W2 {k:ℕ} (hk:k∈dp):Kv k<=gk dL.ga k/\Qn k<=gk dL.gH k/\Qt k<=gk dL.m3 k/\Q6 k<=gk dL.gI k/\Qu k<=gk dL.mh k:=by rw[← Wa];simp only[dp,mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
lemma Jn {m:ℕ} (hm:m<=8):_b (Fin m) cy 0+_b (Fin m) cy 1+_b (Fin m) cy 2+_b (Fin m) cy 3<=(Kv m:R)/cC/\_b (Fin m) cy 1+_b (Fin m) cy 2<=(Qn m:R)/cC/\_b (Fin m) cy 3<=(Qt m:R)/cC/\_j (Fin m) cy 1+_j (Fin m) cy 2<=(Q6 m:R)/cC/\_t (Fin m) cy<=(Qu m:R)/cC:=by
 have kD:=Qp cy Qm (λ q hq=>(cE q hq).2.1) m hm;have a6:(_d:R)=1000000*cC:=(by norm_num[_d,cC]);have a5:(0:R)<cC:=(by norm_num[cC]);have a4:∀ a:ℕ,(a:R)/_d<=(a_ a 1000000:R)/cC:=λ a=>by rw[a6,div_mul_eq_div_div];exact dr (cJ (by norm_num)) a5.le
 have a3:∀ {a b:ℕ} {x y:R},x<=(a:R)/_d->y<=(b:R)/_d->x+y<=((a+b:ℕ):R)/_d:=
  λ hx hy=>by push_cast;rw[add_div];linarith
 dsimp only[Kv,Qn,Qt,Q6,Qu,G0]
 exact ⟨(a3 (a3 (a3 kD.1 kD.2.1) kD.2.2.1) kD.2.2.2.1).trans (a4 _),
  (a3 kD.2.1 kD.2.2.1).trans (a4 _),kD.2.2.2.1.trans (a4 _),
  (a3 kD.2.2.2.2.2.1 kD.2.2.2.2.2.2.1).trans (a4 _),kD.2.2.2.2.2.2.2.trans (a4 _)⟩
lemma _n {T:uR} (hT:∀ p∈T,p.Prime) (x:ℕ):(∏ p∈T,p)∣x<->∀ p∈T,p∣x:=by
 classical
 induction T using Finset.induction with
|empty=>simp
|@insert a s ha ih =>
 have a4:=hT a (mem_insert_self _ _);have a3:∀ p∈s,p.Prime:=λ p hp=>hT p (mem_insert_of_mem hp);have jH:Coprime a (∏ p∈s,p):=Coprime.prod_right λ b hb=>a4.coprime_iff_not_dvd.mpr λ hd=>ha ((uN a4 (a3 b hb)).mp hd ▸ hb);rw[prod_insert ha];constructor
 . intro h p hp;rcases mem_insert.mp hp with rfl|hp;exact dvd_trans (dvd_mul_right _ _) h;exact (ih a3).mp (dvd_trans (dvd_mul_left _ _) h) p hp
 . intro h;exact jH.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self _ _)) ((ih a3).mpr λ p hp=>h p (mem_insert_of_mem hp))
lemma _k {q:ℕ} (jo:q.Prime) (jW:11<=q):0<q/\Coprime q 30:=by
 refine ⟨by omega,jo.coprime_iff_not_dvd.mpr λ hd=>?_⟩;rw[show 30=2*3*5 by norm_num] at hd;rcases jo.dvd_mul.mp hd with h23|h5
 . rcases jo.dvd_mul.mp h23 with h2|h3
   . exact absurd ((uN jo (by decide)).mp h2) (by omega)
   . exact absurd ((uN jo (by decide)).mp h3) (by omega)
 . exact absurd ((uN jo (by decide)).mp h5) (by omega)
lemma Gy (T:uR) (hT:T⊆cy.toFinset):0<(∏ p∈T,p)/\Coprime (∏ p∈T,p) 30:=
 ⟨prod_pos λ p h=>(_k (cE p (e6.mp (hT h))).1 (cE p (e6.mp (hT h))).2.1).1,
  Coprime.prod_left λ p h=>(_k (cE p (e6.mp (hT h))).1 (cE p (e6.mp (hT h))).2.1).2⟩
lemma J4 (S:uR) (k:ℕ):∑ x∈S,(dt x)^k=∑ σ:Fin k->↑cy.toFinset,Gt cy.toFinset σ*((S.filter (λ x=>_h cy.toFinset σ∣x)).card:R):=by
 have hx:∀ x,(dt x)^k=∑ σ:Fin k->↑fO,Gt fO σ*(if _h fO σ∣x then (1:R) else 0):=λ x=>by rw[show (dt x)^k=∏ _i:Fin k,dt x by simp,dt,← sum_coe_sort fO,Fintype.prod_sum];refine a0 rfl λ σ _=>?_;have jo:(∏ i:Fin k,if (σ i).val∣x then (1:R)/(σ i).val else 0)=Gt fO σ*(if ∀ i:Fin k,(σ i).val∣x then 1 else 0):=(by by_cases jz:∀ i:Fin k,(σ i).val∣x;rw[uC jz,mul_one];exact prod_congr rfl λ i _=>uC (jz i);rw[uD jz,mul_zero];push Not at jz;obtain ⟨i0,hi0⟩:=jz;exact prod_eq_zero (O i0) (uD hi0));have a3:(∀ i:Fin k,(σ i).val∣x)<->_h fO σ∣x:=(by rw[_h,_n λ p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (cE _ (e6.mp (σ i).2)).1];simp only[_a,aH,O,true_and];exact ⟨λ h p ⟨i,hi⟩=>hi ▸ h i,λ h i=>h _ ⟨i,rfl⟩⟩);simp only[jo,a3]
 simp_rw[hx];rw[sum_comm];exact a0 rfl λ σ _=>by rw[← mul_sum,sum_boole]
lemma _1 {N rM:ℕ} {M:M4} {jf:R} (a3:0<N) (kU:((c4 M:R)/30*(N:R))<=(rM:R)/S3*jf):0<jf:=by by_contra h0;push Not at h0;have:(rM:R)/S3*jf<=0:=mul_nonpos_of_nonneg_of_nonpos (af (cn _) (by norm_num[S3])) h0;have:(0:R)<(c4 M:R)/30*N:=mul_pos (div_pos (cp (dQ M)) (by norm_num)) (by exact_mod_cast a3);linarith
lemma Jp {d rM:ℕ} {x jf:R} (hd:0<d) (hU:0<=jf) (h:x*d<=(30:R)*((rM:R)/S3*jf)):x<=((a_ (30*rM) d:ℕ):R)/S3*jf:=by have jx:(0:R)<S3:=(by norm_num[S3]);have a3:(0:R)<d:=(by exact_mod_cast hd);have h1:x<=((30*rM:ℕ):R)/d/S3*jf:=(by rw[show ((30*rM:ℕ):R)/d/S3*jf=(30*((rM:R)/S3*jf))/d by push_cast;ring];exact (uP a3).mpr h);exact h1.trans (V (dr (cJ hd) jx.le) hU)
lemma _2 {a b:ℕ} {x y jf:R} (hU:0<=jf) (t4:0<=x) (hy:0<=y) (h1:x<=(a:R)/S3*jf) (h2:y<=(b:R)/cC):x*y<=(a_ (b*a) S3:R)/cC*jf:=by
 have jx:0<S3:=(by norm_num[S3]);have rI:(0:R)<cC:=by norm_num[cC]
 calc x*y<=((a:R)/S3*jf)*((b:R)/cC):=mul_le_mul h1 h2 hy (mul_nonneg (af (cn _) (by positivity)) hU)
  _=(((b*a:ℕ):R)/S3)/cC*jf:=by rw[cast_mul];ring
  _<=_:=V (dr (cJ jx) rI.le) hU
lemma Jq {ι:Type*} [ui ι] {S:uR} (σ:ι->↑S):0<=Gt S σ:=aB λ _ _=>by positivity
lemma Gu {ι:Type*} [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):0<=_b ι P s:=by dsimp only[_b];exact sum_nonneg λ σ _=>by split_ifs <;> [exact af (Jq σ) (cn _);exact le_rfl]
lemma Qx {ι:Type*} [ui ι] [DecidableEq ι] (P:uS) (s:ℕ):0<=_j ι P s:=by dsimp only[_j];exact sum_nonneg λ σ _=>by split_ifs <;> [exact Jq σ;exact le_rfl]
lemma Ju {N:ℕ} (hN:25000<=N) {jc:uj} {M:M4} {S:uR} (hS:S⊆eV N jc M) {jf:R} {rM k:ℕ} (a9:1<=k) (b3:k<=8) (kU:((c4 M:R)/30*(N:R))<=(rM:R)/S3*jf):∑ x∈S,(dt x)^k<=((a_ (Qn k*rM) S3+a_ (a_ (30*rM) N*Q6 k) S3+a_ (a_ (30*rM) ((if jc then 1 else 2)*g4 M*c4 M)*Qt k) S3:ℕ):R)/cC*jf:=by
 have jx:(0:R)<S3:=(by norm_num[S3]);let S0:=fO;have a3:=_1 (by omega:0<N) kU;let gf:=(if jc then 1 else 2)*g4 M;have a4:0<gf:=by dsimp[gf];cases jc <;> exact mul_pos (by decide) (by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide)
 rw[J4]
 have a6:∀ σ:Fin k->↑S0,
  Gt S0 σ*((S.filter (λ x=>_h S0 σ∣x)).card:R)<=
  if min 3 (_a S0 σ).card=1\/min 3 (_a S0 σ).card=2 then
   ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*Gt S0 σ
  else (N:R)/gf*(Gt S0 σ/_h S0 σ):=λ σ=>by
  rcases Gy _ (λ p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (σ i).2) with ⟨hd_pos,hd_cop⟩;change 0<_h S0 σ at hd_pos;change Coprime (_h S0 σ) 30 at hd_cop;split_ifs with kQ
  . have hc:=(abs_le.mp (cA N (_h S0 σ) hd_pos hd_cop jc M)).2;have b2:((S.filter (λ x=>_h S0 σ∣x)).card:R)<=(c4 M:R)/30*N/_h S0 σ+c4 M:=(cl (C (uG _ hS)):((S.filter (λ x=>_h S0 σ∣x)).card:R)<=_).trans (by linarith);exact (z b2 (Jq σ)).trans_eq (by ring)
  . have m7:((N/(gf*_h S0 σ):ℕ):R)<=(N:R)/((gf*_h S0 σ:ℕ):R):=
     (uP (by exact_mod_cast mul_pos a4 hd_pos)).mpr (by exact_mod_cast fE N _)
    have b4:((S.filter (λ x=>_h S0 σ∣x)).card:R)<=(N:R)/gf/_h S0 σ:=
     (show ((S.filter (λ x=>_h S0 σ∣x)).card:R)<=((N/(gf*_h S0 σ):ℕ):R) by
      exact_mod_cast (C (uG _ hS)).trans (Gc N (_h S0 σ) hd_pos hd_cop jc M)).trans
      (m7.trans_eq (by push_cast;ring))
    exact (z b4 (Jq σ)).trans_eq (by ring)
 have mb:(∑ σ:Fin k->↑S0,if min 3 (_a S0 σ).card=1\/min 3 (_a S0 σ).card=2 then
  ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*Gt S0 σ
  else (N:R)/gf*(Gt S0 σ/_h S0 σ))=
  ((c4 M:R)/30*N)*(_b (Fin k) cy 1+_b (Fin k) cy 2)+
   c4 M*(_j (Fin k) cy 1+_j (Fin k) cy 2)+(N:R)/gf*_b (Fin k) cy 3:=by
  simp only[_b,_j,mul_add,← sum_add_distrib,mul_sum];refine a0 rfl λ σ _=>?_;have:1<=(_a S0 σ).card:=card_pos.mpr ⟨(σ ⟨0,a9⟩).val,aH.mpr ⟨⟨0,a9⟩,O _,rfl⟩⟩;have:min 3 (_a S0 σ).card<=3:=min_le_left _ _
  by_cases h1:(_a S0 σ).card=1 <;> [simp[S0,h1];by_cases h2:(_a S0 σ).card=2 <;>
   [simp[S0,h2];simp[S0,show min 3 (_a S0 σ).card=3 by omega,h1,h2]]]
 have kD:=Jn b3;have qV:(c4 M:R)<=((a_ (30*rM) N:ℕ):R)/S3*jf:=Jp (by omega) a3.le (by linarith);have a5:(N:R)/gf<=((a_ (30*rM) (gf*c4 M):ℕ):R)/S3*jf:=Jp (mul_pos a4 (dQ M)) a3.le (by push_cast;rw[show (N:R)/gf*(gf*c4 M)=30*((c4 M:R)/30*N) by field_simp[nz a4]];linarith);have b1:=_2 a3.le (by positivity) (add_nonneg (Gu _ _) (Gu _ _)) kU kD.2.1;have b0:=_2 a3.le (by positivity) (add_nonneg (Qx _ _) (Qx _ _)) qV kD.2.2.2.1;have a8:=_2 a3.le (by positivity) (Gu _ _) a5 kD.2.2.1;have jP:=(uO λ σ _=>a6 σ).trans_eq mb
 exact jP.trans (by
  dsimp only[gf] at *;rw[Nat.mul_comm (Q6 k)] at b0;rw[Nat.mul_comm (Qt k)] at a8;push_cast at a8 ⊢;simp only[add_div,add_mul];linarith only [b1,b0,a8])
lemma Kb {ct N:ℕ} (jE:0<ct) (kE:ct<=N) (hN:25000<=N) {jc:uj} {M:M4} {S:uR} (hS:S⊆eV N jc M) {jf:R} {rM k:ℕ} (b8:k<=8) (kU:((c4 M:R)/30*(N:R))<=(rM:R)/S3*jf):∑ x∈S,(dt x)^k<=((a_ (Kv k*rM) S3+a_ (a_ (30*rM) (ct.sqrt)*Qu k) S3:ℕ):R)/cC*jf:=by
 let S0:=fO;have jx:(0:R)<S3:=(by norm_num[S3]);have a3:=_1 (by omega:0<N) kU;have b1:0<ct.sqrt:=sqrt_pos.mpr jE;rw[J4]
 have a9:∀ σ:Fin k->↑S0,
  Gt S0 σ*((S.filter (λ x=>_h S0 σ∣x)).card:R)<=
  ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*sr N*(Gt S0 σ/J3 S0 σ):=λ σ=>by
  have jm:_a S0 σ⊆S0:=λ p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (σ i).2
  rcases Gy _ jm with ⟨a4,a6⟩;change 0<_h S0 σ at a4;have b3:0<J3 S0 σ:=prod_pos λ p hp=>sqrt_pos.mpr (by have:=(cE p (e6.mp (jm hp))).2.1;omega);by_cases s0:_h S0 σ<=N
  . have a5:(J3 S0 σ:R)<=sr N:=le_sqrt_of_sq_le <| by
     exact_mod_cast (show J3 S0 σ^2<=_h S0 σ by
      dsimp[J3,_h];rw[sq,← prod_mul_distrib];exact prod_le_prod' λ p _=>sqrt_le p).trans s0
    have h1:(1:R)<=sr N/J3 S0 σ:=(one_le_div (by exact_mod_cast b3)).mpr a5;have hc:=(abs_le.mp (cA N (_h S0 σ) a4 a6 jc M)).2;have h2:=z h1 (by exact_mod_cast (dQ M).le:(0:R)<=c4 M);rw[mul_one,← mul_div_assoc] at h2
    have b4:((S.filter (λ x=>_h S0 σ∣x)).card:R)<=
     (c4 M:R)/30*N/_h S0 σ+c4 M*sr N/J3 S0 σ:=
     (cl (C (uG _ hS)):((S.filter (λ x=>_h S0 σ∣x)).card:R)<=
      ((eV N jc M).filter (λ x=>_h S0 σ∣x)).card).trans (by linarith)
    exact (z b4 (Jq σ)).trans_eq (by ring)
  . have hf:S.filter (λ x=>_h S0 σ∣x)=∅:=filter_eq_empty_iff.mpr λ x hx b9=>by
     have b7:=ag.mp (l.mp (hS hx)).1;have:=le_of_dvd b7.1 b9;omega
    rw[hf,card_empty,cast_zero,mul_zero];exact add_nonneg (mul_nonneg (by positivity) (af (Jq σ) (cn _))) (mul_nonneg (by positivity) (af (Jq σ) (cn _)))
 have b0:(∑ σ:Fin k->↑S0,(((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*sr N*(Gt S0 σ/J3 S0 σ)))=
  ((c4 M:R)/30*N)*(_b (Fin k) cy 0+_b (Fin k) cy 1+_b (Fin k) cy 2+_b (Fin k) cy 3)+
   c4 M*sr N*_t (Fin k) cy:=by
  have c3:(∑ σ:Fin k->↑S0,Gt S0 σ/(_h S0 σ:R))=
   _b (Fin k) cy 0+_b (Fin k) cy 1+_b (Fin k) cy 2+_b (Fin k) cy 3:=by
   simp only[_b,← sum_add_distrib];refine a0 rfl λ σ _=>?_;have:min 3 (_a S0 σ).card<=3:=min_le_left _ _
   rcases (show min 3 (_a S0 σ).card=0\/min 3 (_a S0 σ).card=1 \/
    min 3 (_a S0 σ).card=2\/min 3 (_a S0 σ).card=3 by omega) with h|h|h|h <;> simp[S0,h]
  rw[sum_add_distrib,← mul_sum,← mul_sum,c3];rfl
 have kD:=Jn b8;have a8:(c4 M:R)*sr N<=((a_ (30*rM) (ct.sqrt):ℕ):R)/S3*jf:=by have kJ:(ct.sqrt:R)<=sr N:=le_sqrt_of_sq_le (by rw[sq];exact_mod_cast (sqrt_le ct).trans kE);have h1:(c4 M:R)*sr N*sr N<=c4 M*N:=(by rw[mul_assoc,mul_self_sqrt (by exact_mod_cast (by omega:0<=N))]);exact Jp b1 a3.le <| (z kJ (by positivity)).trans (h1.trans (by linarith))
 have:=_2 a3.le (by positivity)
  (add_nonneg (add_nonneg (add_nonneg (Gu _ _) (Gu _ _)) (Gu _ _)) (Gu _ _)) kU kD.1
 have b2:0<=_t (Fin k) cy:=sum_nonneg λ σ _=>af (Jq σ) (cn _);have b6:=_2 a3.le (by positivity) b2 a8 kD.2.2.2.2;have jP:=(uO λ σ _=>a9 σ).trans_eq b0;exact jP.trans (by rw[Nat.mul_comm (Qu k)] at b6;push_cast;simp only[add_div,add_mul];linarith)
def dw (fS:eM) (ct da:ℕ) (isEven:uj) (M:di) (rM k:ℕ):ℕ:=
 let jd:=a_ (30*rM) ct;let od:=a_ (30*rM) da;let fac3:=a_ (30*rM) ((if isEven then 2 else 1)*g4 M*c4 M)
 min (a_ (eM.getK fS.gH k*rM) S3+a_ (jd*eM.getK fS.gI k) S3+a_ (fac3*eM.getK fS.m3 k) S3)
  (a_ (eM.getK fS.ga k*rM) S3+a_ (od*eM.getK fS.mh k) S3)
lemma Kc {a b₁ b₂:ℕ} (pV:0<b₁) (hb:b₁<=b₂):a_ a b₂<=a_ a b₁:=by
 by_cases ha:a=0;subst ha;simp[a_,div_eq_of_lt (by omega:b₂ - 1<b₂),div_eq_of_lt (by omega:b₁ - 1<b₁)]
 dsimp[a_];rw[show a+b₂ - 1=(a-1)+1*b₂ by omega,show a+b₁ - 1=(a-1)+1*b₁ by omega,
  Nat.add_mul_div_right _ _ (by omega:0<b₂),Nat.add_mul_div_right _ _ pV]
 exact Nat.add_le_add_right (Nat.div_le_div_left hb pV) 1
lemma _3 {a₁ a₂ b:ℕ} (h:a₁<=a₂):a_ a₁ b<=a_ a₂ b:=
 uL (Nat.sub_le_sub_right (Nat.add_le_add_right h b) 1)
lemma d_ {ct da N:ℕ} (jC:da=Nat.sqrt ct) (jE:0<ct) (kE:ct<=N) (hN:25000<=N) {jc:uj} {M:di} {S:uR} (hS:S⊆ce N jc M) {jf:R} {rM k:ℕ} (hk:k∈dp) (kU:((c4 M:R)/30*(N:R))<=(rM:R)/S3*jf): ∑ x∈S,(dt x)^k<=(dw dD ct da (!jc) M rM k:R)/cC*jf:=by
 subst jC;have hU:=(_1 (by omega:0<N) kU).le;have oY:=hk;simp only[dp,mem_cons,List.not_mem_nil,or_false] at oY;have a8:1<=k:=by rcases oY with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
 have a6:k<=8:=by rcases oY with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
 have hb:=Ju hN hS a8 a6 kU;have hs:=Kb jE kE hN hS a6 kU;dsimp only[dw];have hl:=W2 hk;rw[show (if jc then 1 else 2)=if !jc then 2 else 1 by cases jc <;> rfl] at hb
 have a4:=Nat.add_le_add (Nat.add_le_add (_3 (b:=S3) (mul_le_mul_right rM hl.2.1))
  (_3 (b:=S3) (Nat.mul_le_mul (Kc (a:=30*rM) jE kE) hl.2.2.2.1)))
  (_3 (b:=S3) (uK (a_ (30*rM) ((if !jc then 2 else 1)*g4 M*c4 M)) hl.2.2.1))
 have a5:=Nat.add_le_add (_3 (b:=S3) (mul_le_mul_right rM hl.1)) (_3 (b:=S3) (uK (a_ (30*rM) (ct.sqrt)) hl.2.2.2.2));have a3:(0:R)<=cC:=by norm_num[cC]
 rcases le_total (a_ (gk dL.gH k*rM) S3+a_ (a_ (30*rM) ct*gk dL.gI k) S3 +
  a_ (a_ (30*rM) ((if !jc then 2 else 1)*g4 M*c4 M)*gk dL.m3 k) S3)
  (a_ (gk dL.ga k*rM) S3+a_ (a_ (30*rM) (ct.sqrt)*gk dL.mh k) S3) with h|h
 . rw[min_eq_left h];exact hb.trans (V (dr (by exact_mod_cast a4) a3) hU)
 . rw[min_eq_right h];exact hs.trans (V (dr (by exact_mod_cast a5) a3) hU)
lemma eS {α:Type*} {F:uh α} (hF:F.card<=4) {f:α->R} (hf:∀ v∈F,0<=f v) {k:ℕ} (hk:1<=k):(∑ v∈F,f v)^k<=(4:R)^(k-1)*∑ v∈F,(f v)^k:=by
 by_cases se:F=∅;· subst se;simp[zero_pow (by omega:k≠0)]
 have a4:(0:R)<F.card:=(by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr se));have a3:=(convexOn_pow (𝕜:=R) k).map_sum_le (t:=F) (w:=λ _=>(1:R)/F.card)
  (λ _ _=>by positivity) (by simp[a4.ne']) hf
 simp only[smul_eq_mul,← mul_sum] at a3;have a5:=z a3 (pow_nonneg a4.le k);have h1:(F.card:R)^k*((1/(F.card:R)*∑ v∈F,f v)^k)=(∑ v∈F,f v)^k:=by rw[mul_pow,← mul_assoc,← mul_pow,mul_one_div_cancel a4.ne',one_pow,one_mul]
 have h2:(F.card:R)^k*(1/(F.card:R)*∑ v∈F,(f v)^k)=(F.card:R)^(k-1)*∑ v∈F,(f v)^k:=by
  rcases k with _|k';· omega
  rw[Nat.add_sub_cancel,pow_succ];field_simp[a4.ne']
 rw[h1,h2] at a5;exact a5.trans (V (pow_le_pow_left₀ a4.le (by exact_mod_cast hF) _) (sum_nonneg λ v hv=>pow_nonneg (hf v hv) k))
lemma e5 {cz dM x:ℕ} (kP:1<=x) (oi:x<=cz) (hr:cz<1009^dM):(x.primeFactors.filter (1009<=·)).card<=dM-1:=by
 set T:=x.primeFactors.filter (1009<=·)
 have jZ:1009^T.card<=x:=
  (show 1009^T.card=∏ _p∈T,1009 by simp).trans_le
   ((prod_le_prod' λ p hp=>(l.mp hp).2).trans
    (le_of_dvd kP ((prod_dvd_prod_of_subset _ _ id (uF _ _)).trans (Nat.prod_primeFactors_dvd x))))
 have hc:=(Nat.pow_lt_pow_iff_right (by norm_num:1<1009)).mp (jZ.trans_lt (oi.trans_lt hr));omega
lemma G6 {L:uS} (b0:L.Pairwise (·<·)) (a8:∀ x∈L,0<x) {r:ℕ} (hr:r<=L.length) {S:uR} (a6:S⊆L.toFinset) (b2:r<=S.card):(L.take r).prod<=∏ x∈S,x:=by
 induction L generalizing r S with
|nil=>simp at hr;subst hr;simp[subset_empty.mp (by simpa using a6)]
|cons a t ih =>
 have a3:=eW.mp b0;have a4:∀ x∈t,0<x:=λ x hx=>a8 x (fu _ hx);rcases r with _|r'
 . simp;exact one_le_prod' λ x hx=>a8 x (e6.mp (a6 hx))
 . by_cases kG:a∈S
   . have p9:S.erase a⊆t.toFinset:=λ x hx =>
      e6.mpr ((mem_cons.mp (e6.mp (a6 (mem_of_mem_erase hx)))).resolve_left
       λ h=>ne_of_mem_erase hx h)
     have a5:=ih a3.2 a4 (by simp at hr;omega) p9 (by rw[card_erase_of_mem kG];omega);rw[take_succ_cons,prod_cons,← mul_prod_erase S (λ x=>x) kG];exact uK a a5
   . have p9:S⊆t.toFinset:=λ x hx =>
      e6.mpr ((mem_cons.mp (e6.mp (a6 hx))).resolve_left λ h=>kG (h ▸ hx))
     have b1:r'<t.length:=(b2.trans (C p9)).trans (toFinset_card_le t);have a5:=ih a3.2 a4 b1 p9 b2;have a9:(t.take (r'+1)).prod=(t.take r').prod*t[r']:=(by rw[List.take_succ_eq_append_getElem b1,List.prod_append,List.prod_singleton]);refine Nat.le_trans ?_ a5;rw[take_succ_cons,prod_cons,a9,mul_comm a];exact uK _ (a3.1 _ (List.getElem_mem _)).le
lemma eK {cz rq x:ℕ} (kP:1<=x) (oi:x<=cz) (lW:cz<(cy.take (rq+1)).prod):(cy.toFinset.filter (·∣x)).card<=rq:=by
 by_contra hgt;push Not at hgt;set S:=fO.filter (·∣x);have: S.card<=cy.length:=(C (uF _ _)).trans (toFinset_card_le cy);have jo:=G6 _9 (λ q hq=>by have:=(cE q hq).2.1;omega)
  (by omega) (uF _ _) hgt
 have a3:(∏ p∈S,p)∣x:=(_n
  (λ p hp=>(cE p (e6.mp (l.mp hp).1)).1) x).mpr λ p hp=>(l.mp hp).2
 exact absurd ((jo.trans (le_of_dvd kP a3)).trans oi) (not_le_of_gt lW)
def _4 (cz prod:ℕ):uS->ℕ
|[]=>0|q :: t=>if prod*q<=cz then 1+_4 cz (prod*q) t else 0
lemma Q7 {cz p:ℕ} (ty:0<p) {L:uS} (a6:L.Pairwise (·<·)) (b0:∀ x∈L,0<x) {S:uR} (a8:S⊆L.toFinset) (a4:p*(∏ x∈S,x)<=cz):S.card<=_4 cz p L:=by
 by_contra hgt;push Not at hgt;have: S.card<=L.length:=(C a8).trans (toFinset_card_le L);have a5:=G6 a6 b0 (by omega) a8 hgt
 have a9:∀ k p0 L0,k=_4 cz p0 L0+1->k<=L0.length->cz<p0*(L0.take k).prod:=by
  intro k p0 L0 hk a3;induction L0 generalizing k p0 with
 |nil=>simp[_4] at hk;subst hk;simp at a3
 |cons q t ih =>
   dsimp[_4] at hk;split_ifs at hk with hq
   . rw[show k=(k-1)+1 by omega,take_succ_cons,prod_cons,← mul_assoc];exact ih (k-1) (p0*q) (by omega) (by simp at a3;omega)
   . subst hk;simp;omega
 have h1:=(uK p a5).trans a4;have h2:=a9 (_4 cz p L+1) p L rfl (by omega);simp only[Nat.succ_eq_add_one] at h1 h2;omega
def J8 (cz tc jd q1 q2 jg:ℕ):uS->ℕ
|[]=>0
|q3 :: t=>if q1*q2*q3>cz then 0
 else if S3*(q2*q3+q1*q3+(jg-2)*q1*q2)<tc*q1*q2*q3 then 0
 else (a_ S3 (q1*q2*q3)+jd)+J8 cz tc jd q1 q2 jg t
def Gh (cz tc jd q1:ℕ):uS->ℕ
|[]=>0
|q2 :: t2=>if q1*q2>cz then 0
 else let jg:=2+_4 cz (q1*q2) t2
  if S3*(q2+(jg-1)*q1)<tc*q1*q2 then 0
  else let pd:=a_ S3 (q1*q2)+jd
   (if S3*(q1+q2)>=tc*q1*q2\/jg<=2 then pd else min pd (J8 cz tc jd q1 q2 jg t2))+
    Gh cz tc jd q1 t2
def Gk (cz tc jd:ℕ):uS->ℕ
|[]=>0|q1 :: t1=>if q1*q1>cz then 0 else Gh cz tc jd q1 t1+Gk cz tc jd t1
def dc (cz tc jd:ℕ):ℕ:=Gk cz tc jd cy
def _g (jd:ℕ) (L:uS):ℕ:=(L.map λ d=>a_ S3 d+jd).sum
lemma G9 (jd d:ℕ) (L:uS):_g jd (d :: L)=(a_ S3 d+jd)+_g jd L:=by simp[_g]
lemma _x (jd:ℕ) (A B:uS):_g jd (A ++ B)=_g jd A+_g jd B:=by simp[_g]
def _y (cz tc q1 q2 jg:ℕ):uS->uS
|[]=>[]
|q3 :: t=>if q1*q2*q3>cz then []
 else if S3*(q2*q3+q1*q3+(jg-2)*q1*q2)<tc*q1*q2*q3 then []
 else (q1*q2*q3) :: _y cz tc q1 q2 jg t
def _q (cz tc jd q1:ℕ):uS->uS
|[]=>[]
|q2 :: t2=>if q1*q2>cz then []
 else let jg:=2+_4 cz (q1*q2) t2
  if S3*(q2+(jg-1)*q1)<tc*q1*q2 then []
  else let a3:=_y cz tc q1 q2 jg t2
   (if S3*(q1+q2)>=tc*q1*q2\/jg<=2 then [q1*q2]
    else if a_ S3 (q1*q2)+jd<=_g jd a3 then [q1*q2] else a3)++
     _q cz tc jd q1 t2
def _s (cz tc jd:ℕ):uS->uS
|[]=>[]|q1 :: t1=>if q1*q1>cz then [] else _q cz tc jd q1 t1 ++ _s cz tc jd t1
lemma Gv (cz tc jd q1 q2 jg:ℕ) (L:uS):_g jd (_y cz tc q1 q2 jg L)=J8 cz tc jd q1 q2 jg L:=by
 induction L with
|nil=>rfl
|cons _ _ ih=>dsimp[_y,J8];split_ifs <;> [rfl;rfl;rw[G9,ih]]
lemma Kh (cz tc jd q1:ℕ) (L:uS):_g jd (_q cz tc jd q1 L)=Gh cz tc jd q1 L:=by
 induction L with
|nil=>rfl
|cons q2 t2 ih =>
 dsimp[_q,Gh];split_ifs with _ _ _ h4
 . rfl
 . rfl
 . rw[_x,G9,show _g jd []=0 from rfl,Nat.add_zero,ih]
 . rw[_x,G9,show _g jd []=0 from rfl,Nat.add_zero,ih];congr 1;rw[Gv] at h4;exact (min_eq_left h4).symm
 . rw[_x,Gv,ih];congr 1;rw[Gv] at h4;exact (min_eq_right (Nat.le_of_not_le h4)).symm
lemma Kk (cz tc jd:ℕ) (L:uS):_g jd (_s cz tc jd L)=Gk cz tc jd L:=by
 induction L with
|nil=>rfl
|cons _ _ ih=>dsimp[_s,Gk];split_ifs <;> [rfl;rw[_x,Kh,ih]]
lemma Kd {cz tc jd:ℕ} {L:uS} (hL:∀ q∈L,q.Prime/\11<=q):∀ d∈_s cz tc jd L,0<d/\Coprime d 30:=by
 have a8:∀ q1 q2 jg L0,q1.Prime->11<=q1->q2.Prime->11<=q2->(∀ q∈L0,q.Prime/\11<=q)->
  ∀ d∈_y cz tc q1 q2 jg L0,0<d/\Coprime d 30:=λ q1 q2 jg L0 mY jW mJ b2 a3=>by
  rcases _k mY jW with ⟨hp10,oo⟩;rcases _k mJ b2 with ⟨a5,nD⟩
  induction L0 with
 |nil=>intro _ h;simp[_y] at h
 |cons q3 t ih =>
   intro d hd;dsimp[_y] at hd;split_ifs at hd <;> [simp at hd;simp at hd;skip]
   rcases mem_cons.mp hd with rfl|hd
   . rcases _k (a3 q3 e0).1 (a3 q3 e0).2 with ⟨hp30,b1⟩;exact ⟨mul_pos (mul_pos hp10 a5) hp30,(oo.mul_left nD).mul_left b1⟩
   . exact ih (λ q hq=>a3 q (fu _ hq)) d hd
 have a9:∀ q1 L0,q1.Prime->11<=q1->(∀ q∈L0,q.Prime/\11<=q)->
  ∀ d∈_q cz tc jd q1 L0,0<d/\Coprime d 30:=λ q1 L0 mY jW a3=>by
  rcases _k mY jW with ⟨hp10,oo⟩
  induction L0 with
 |nil=>intro _ h;simp[_q] at h
 |cons q2 t2 ih =>
   have a6:=_k (a3 q2 e0).1 (a3 q2 e0).2;have kQ:∀ d∈[q1*q2],0<d/\Coprime d 30:=λ _ hm=>(List.mem_singleton.mp hm).symm ▸ ⟨mul_pos hp10 a6.1,oo.mul_left a6.2⟩;have b0:=a8 q1 q2 (2+_4 cz (q1*q2) t2) t2 mY jW (a3 q2 e0).1 (a3 q2 e0).2
    (λ q hq=>a3 q (fu _ hq))
   have a4:=ih λ q hq=>a3 q (fu _ hq);intro d hd;dsimp[_q] at hd;split_ifs at hd
   . simp at hd
   . simp at hd
   . exact (mem_append.mp hd).elim (kQ d) (a4 d)
   . exact (mem_append.mp hd).elim (kQ d) (a4 d)
   . exact (mem_append.mp hd).elim (b0 d) (a4 d)
 induction L with
|nil=>intro _ h;simp[_s] at h
|cons q1 t1 ih =>
 intro d hd;dsimp[_s] at hd;split_ifs at hd;· simp at hd
 exact (mem_append.mp hd).elim (a9 q1 t1 (hL q1 e0).1 (hL q1 e0).2
  (λ q hq=>hL q (fu _ hq)) d) (ih (λ q hq=>hL q (fu _ hq)) d)
lemma J5 {tc d n:ℕ} (hd:0<d) (h:(tc:R)/S3<=(n:R)/d):tc*d<=S3*n:=by
 have jx:(0:R)<S3:=(by norm_num[S3]);have:=mul_le_mul_of_nonneg_right h (by positivity:(0:R)<=S3*d);have a3:(d:R)≠0:=by exact_mod_cast hd.ne'
 exact_mod_cast (show (tc:R)*d<=S3*n from calc (tc:R)*d=((tc:R)/S3)*(S3*d):=by field_simp[jx.ne']
  _<=((n:R)/d)*(S3*d):=this
  _=S3*n:=by field_simp[a3])
lemma _6 {h:ℕ} {t:uS} (a3:(h :: t).Pairwise (·<·)) {q:ℕ} {Pr:uS} (a4:(q :: Pr).Pairwise (·<·)) (a8:∀ p∈q :: Pr,p∈h :: t) (a5:q∈t):∀ p∈q :: Pr,p∈t:=λ p hp=>(mem_cons.mp (a8 p hp)).resolve_left λ a6=>by
 subst a6;rcases mem_cons.mp hp with qt|hpt
 . exact absurd qt ((eW.mp a3).1 q a5).ne
 . have:=(eW.mp a4).1 p hpt;have:=(eW.mp a3).1 q a5;omega
lemma Km {L:uS} {a3:ℕ} (hq:∀ p∈L,a3<=p) (ny:0<a3):(∑ p∈L.toFinset,(1:R)/p)<=(L.length:R)/a3:=by
 have h1:(∑ p∈L.toFinset,(1:R)/p)<=∑ _p∈L.toFinset,(1:R)/a3:=uO λ p hp=>dl (by norm_num) (cp ny) (by exact_mod_cast hq p (e6.mp hp));exact h1.trans <| (by simp[div_eq_mul_inv]:∑ _p∈L.toFinset,(1:R)/a3=(L.toFinset.card:R)/a3) ▸
  dr (by exact_mod_cast toFinset_card_le L) (by positivity)
lemma Jy {tc a b k:ℕ} (ha:0<a) (hb:0<b) (h:(tc:R)/S3<=1/a+(k:R)/b):tc*a*b<=S3*(b+k*a):=by have h1:=J5 (n:=b+k*a) (mul_pos ha hb)<| h.trans_eq <| (by push_cast;field_simp[nz ha,nz hb]);rwa[mul_assoc tc a b]
lemma Qq {tc q1 q2 h k:ℕ} (a3:0<q1) (a4:0<q2) (hh:0<h) (hs:(tc:R)/S3<=1/q1+1/q2+(k:R)/h):tc*q1*q2*h<=S3*(q2*h+q1*h+k*q1*q2):=by have h1:=J5 (n:=q2*h+q1*h+k*q1*q2) (mul_pos (mul_pos a3 a4) hh)<| hs.trans_eq <| (by push_cast;field_simp[nz a3,nz a4,nz hh]);rwa[mul_assoc tc q1 q2,mul_assoc tc]
lemma Jc {h q:ℕ} {t Pr:uS} (a4:(h :: t).Pairwise (·<·)) (a5:∀ p∈q :: Pr,p∈h :: t) (a6:∀ p∈Pr,1<=p) {M cz:ℕ} (a3:M*(q :: Pr).prod<=cz):h<=q/\M*h<=cz:=by
 have hq:h<=q:=by rcases mem_cons.mp (a5 q e0) with rfl|hqt;exact le_rfl;exact ((eW.mp a4).1 q hqt).le
 exact ⟨hq,(uK M (hq.trans (Nat.le_mul_of_pos_right q (List.one_le_prod_of_one_le a6)))).trans (by simpa [prod_cons] using a3)⟩
lemma Gz {h q:ℕ} {Pr:uS} (hh:0<h) (hq:h<=q) (a3:(q :: Pr).Pairwise (·<·)):(∑ p∈(q :: Pr).toFinset,(1:R)/p)<=((q :: Pr).length:R)/h:=
 Km (L:=q :: Pr) (λ p hp=>by rcases mem_cons.mp hp with rfl|hpt;exact hq;exact hq.trans ((eW.mp a3).1 p hpt).le) hh
lemma Kn {cz tc q1 q2 jg:ℕ} (b3:1<=q1) (b6:q1<q2) {L:uS} (a4:L.Pairwise (·<·)) (b0:∀ q∈L,q2<q) {q3:ℕ} {Pr:uS} (a3:(q3 :: Pr).Pairwise (·<·)) (a8:∀ p∈q3 :: Pr,p∈L) (a9:q1*q2*(q3 :: Pr).prod<=cz) (b4:1+Pr.length<=jg-2) (kB:(tc:R)/S3<=1/q1+1/q2+∑ p∈(q3 :: Pr).toFinset,(1:R)/p):∃ d∈_y cz tc q1 q2 jg L,d∣q1*q2*(q3 :: Pr).prod:=by
 induction L with
|nil=>exact absurd (a8 q3 e0) (by simp)
|cons h t ih =>
 have:=b0 h e0;have a6:0<h:=(by omega);obtain ⟨hq3_ge,hNle⟩:=Jc a4 a8 (λ p hp=>by have:=(eW.mp a3).1 p hp;omega) a9
 have a5:¬ S3*(q2*h+q1*h+(jg-2)*q1*q2)<tc*q1*q2*h:=by have b2:=Gz a6 hq3_ge a3;have b1:((q3 :: Pr).length:R)<=(jg-2:ℕ):=(by exact_mod_cast (by simp;omega:(q3 :: Pr).length<=jg-2));exact Nat.not_lt_of_ge <| Qq b3 (by omega) a6 <| by linarith [b2.trans (dr b1 (by positivity))]
 dsimp[_y];rw[uD (by omega),uD a5];rcases mem_cons.mp (a8 q3 e0) with jL|hqt
 . subst jL;exact ⟨q1*q2*q3,e0,Pr.prod,by ring⟩
 . obtain ⟨d,hd,hdv⟩:=ih (eW.mp a4).2 (λ q hq=>b0 q (fu _ hq)) (_6 a4 a3 a8 hqt);exact ⟨d,fu _ hd,hdv⟩
lemma K4 {cz tc jd q1:ℕ} (b9:11<=q1) {L:uS} (a4:L.Pairwise (·<·)) (b2:∀ q∈L,q1<q) {q2:ℕ} {Pr:uS} (a3:(q2 :: Pr).Pairwise (·<·)) (b1:∀ p∈q2 :: Pr,p∈L) (a8:q1*(q2 :: Pr).prod<=cz) (kB:(tc:R)/S3<=1/q1+∑ p∈(q2 :: Pr).toFinset,(1:R)/p):∃ d∈_q cz tc jd q1 L,d∣q1*(q2 :: Pr).prod:=by
 induction L with
|nil=>exact absurd (b1 q2 e0) (by simp)
|cons h t ih =>
  have qJ:=b2 h e0;have a6:0<h:=(by omega);obtain ⟨hq2_ge,hNle⟩:=Jc a4 b1 (λ p hp=>by have:=(eW.mp a3).1 p hp;omega) a8;have a5:∀ p∈Pr,p∈t:=λ p hp=>(mem_cons.mp (b1 p (fu _ hp))).resolve_left λ b7=>by subst b7;have:=(eW.mp a3).1 p hp;omega
  have a9:Pr.length<=_4 cz (q1*h) t:=by
   have b6:=(eW.mp a3).2.imp λ h=>ne_of_lt h;have jo:(q1*h)*(∏ p∈Pr.toFinset,p)<=cz:=by rw[show ∏ p∈Pr.toFinset,p=Pr.prod by simpa using List.prod_toFinset id b6];exact (mul_le_mul_right _ (uK q1 hq2_ge)).trans (by simpa [prod_cons,mul_assoc] using a8)
   exact (List.toFinset_card_of_nodup b6).symm.trans_le <| Q7 (mul_pos (by omega) a6)
    (eW.mp a4).2 (λ q hq=>by have:=b2 q (fu _ hq);omega)
    (λ p hp=>e6.mpr (a5 p (e6.mp hp))) jo
  set jg:=2+_4 cz (q1*h) t;have b0:¬ S3*(h+(jg-1)*q1)<tc*q1*h:=by have b4:=Gz a6 hq2_ge a3;have b3:((q2 :: Pr).length:R)<=(jg-1:ℕ):=(by exact_mod_cast (by simp[jg];omega:(q2 :: Pr).length<=jg-1));exact Nat.not_lt_of_ge <| Jy (by omega) a6 <| by linarith [b4.trans (dr b3 (by positivity))]
  dsimp[_q];rw[uD (by omega),uD b0];rcases mem_cons.mp (b1 q2 e0) with jL|hqt
  . subst jL;by_cases hc:S3*(q1+q2)>=tc*q1*q2\/jg<=2
    . rw[uC hc];exact ⟨q1*q2,mem_append_left _ e0,Pr.prod,by ring⟩
    . rw[uD hc];push Not at hc;by_cases oj:a_ S3 (q1*q2)+jd<=_g jd (_y cz tc q1 q2 jg t)
      . rw[uC oj];exact ⟨q1*q2,mem_append_left _ e0,Pr.prod,by ring⟩
      . rw[uD oj];rcases Pr with _|⟨q3,Pr'⟩
        . exact absurd ((Jy (k:=1) (by omega) (by omega) (by simpa using kB)).trans_eq (by ring)) (Nat.not_le_of_gt hc.1)
        . have b8:q2 ∉ (q3 :: Pr').toFinset:=λ hm=>by have:=(eW.mp a3).1 q2 (e6.mp hm);omega
          have oE:(tc:R)/S3<=1/q1+1/q2+∑ p∈(q3 :: Pr').toFinset,(1:R)/p:=by rw[show (q2 :: q3 :: Pr').toFinset=insert q2 (q3 :: Pr').toFinset by ext;simp,sum_insert b8] at kB;linarith
          obtain ⟨d,hd,hdv⟩:=Kn (jg:=jg) (by omega) qJ (eW.mp a4).2
           (λ q hq=>(eW.mp a4).1 q hq) (eW.mp a3).2 a5
           (by simpa [prod_cons,mul_assoc] using a8) (by dsimp[jg];simp only[List.length_cons] at a9;omega) oE
          exact ⟨d,mem_append_left _ hd,by simpa [prod_cons,mul_assoc] using hdv⟩
  obtain ⟨d,hd,hdv⟩:=ih (eW.mp a4).2 (λ q hq=>b2 q (fu _ hq)) (_6 a4 a3 b1 hqt);exact ⟨d,List.mem_append_right _ hd,hdv⟩
lemma K5 {cz tc jd:ℕ} {L:uS} (a4:L.Pairwise (·<·)) (a8:∀ q∈L,11<=q) {q1 q2:ℕ} {Pr:uS} (a3:(q1 :: q2 :: Pr).Pairwise (·<·)) (a6:∀ p∈q1 :: q2 :: Pr,p∈L) (a9:(q1 :: q2 :: Pr).prod<=cz) (kB:(tc:R)/S3<=∑ p∈(q1 :: q2 :: Pr).toFinset,(1:R)/p):∃ d∈_s cz tc jd L,d∣(q1 :: q2 :: Pr).prod:=by
 induction L with
|nil=>exact absurd (a6 q1 e0) (by simp)
|cons h t ih =>
  have a5:h<=q1:=by rcases mem_cons.mp (a6 q1 e0) with rfl|hqt;exact le_rfl;exact ((eW.mp a4).1 q1 hqt).le
  have b0:=(eW.mp a3).1 q2 e0;have h1:1<=Pr.prod:=List.one_le_prod_of_one_le λ p hp=>by have:=(eW.mp a3).1 p (fu _ hp);have:=a8 q1 (a6 q1 e0);omega
  have: h*h<=cz:=(Nat.mul_le_mul a5 ((a5.trans b0.le).trans (Nat.le_mul_of_pos_right q2 h1))).trans
   (by simpa [prod_cons] using a9)
  dsimp[_s];rw[uD (by omega)];rcases mem_cons.mp (a6 q1 e0) with jL|hqt
  . subst jL;have jm:∀ p∈q2 :: Pr,p∈t:=λ p hp=>(mem_cons.mp (a6 p (fu _ hp))).resolve_left λ _=>by have:=(eW.mp a3).1 p hp;omega
    have b1:q1 ∉ (q2 :: Pr).toFinset:=λ hm=>by have:=(eW.mp a3).1 q1 (e6.mp hm);omega
    rw[show (q1 :: q2 :: Pr).toFinset=insert q1 (q2 :: Pr).toFinset by ext;simp,sum_insert b1] at kB;obtain ⟨d,hd,hdv⟩:=K4 (a8 q1 e0) (eW.mp a4).2
     (λ q hq=>(eW.mp a4).1 q hq) (eW.mp a3).2 jm (by simpa [prod_cons] using a9) kB
    exact ⟨d,mem_append_left _ hd,by simpa [prod_cons] using hdv⟩
  . obtain ⟨d,hd,hdv⟩:=ih (eW.mp a4).2 (λ q hq=>a8 q (fu _ hq))
     (_6 a4 a3 a6 hqt)
    exact ⟨d,List.mem_append_right _ hd,hdv⟩
lemma Jv {L:uS} (f:ℕ->ℕ):∑ d∈L.toFinset,f d<=(L.map f).sum:=by
 induction L with
|nil=>simp
|cons a t ih =>
 simp only[List.toFinset_cons,List.map_cons,List.sum_cons];by_cases ha:a∈t.toFinset;· rw[insert_eq_of_mem ha];exact ih.trans (Nat.le_add_left _ _)
 . rw[sum_insert ha];exact Nat.add_le_add_left ih (f a)
lemma eO {ct cz N tc rM:ℕ} (jE:0<ct) (kE:ct<=N) (kM:N<=cz) (hN:25000<=N) (nH:130000000<=tc) {jc:uj} {M:di} {S:uR} (hS:S⊆ce N jc M) (kU:((c4 M:R)/30*(N:R))<=(rM:R)/S3*(S.card:R)):((S.filter (λ y=>(tc:R)/S3<=dt y)).card:R)<=(a_ (rM*dc cz tc (a_ (30*S3) ct)) S3:R)/S3*(S.card:R):=by
 set jd:=a_ (30*S3) ct;set b2:=_s cz tc jd cy;have b3:=_1 (by omega:0<N) kU;have jx:(0:R)<S3:=(by norm_num[S3]);have j8:(0:R)<N:=by exact_mod_cast (by omega:0<N)
 have a9:S.filter (λ y=>(tc:R)/S3<=dt y)⊆b2.toFinset.biUnion λ d=>(eV N jc M).filter (d∣·):=by
  intro y hy;rcases l.mp hy with ⟨ov,b7⟩;have b4:=ag.mp (l.mp (hS ov)).1;set P:=cy.filter λ p=>decide (p∣y) with hP_def;have a3:P⊆cy:=List.filter_sublist.subset;have a5:P.Pairwise (·<·):=_9.sublist List.filter_sublist;have b0:=a5.imp λ h=>ne_of_lt h;have a4:dt y=∑ p∈P.toFinset,(1:R)/p:=(by rw[show P.toFinset=fO.filter (·∣y) by ext;simp[hP_def],dt,sum_filter]);have j9:(130000000:R)/S3<=(tc:R)/S3:=dr (by exact_mod_cast nH) jx.le;rcases nF:P with _|⟨q1,_|⟨q2,Pr⟩⟩
  . rw[nF] at a4;simp at a4;linarith [show (0:R)<130000000/S3 by positivity]
  . rw[nF] at a4 a3;have:(1:R)/q1<=1/11:=dl (by norm_num) (by norm_num) (by exact_mod_cast (cE q1 (a3 e0)).2.1);linarith [show (1/11:R)<130000000/S3 by norm_num[S3],show dt y=1/(q1:R) by simpa using a4]
  . rw[nF] at a4 a3 a5 b0
    have a8:(q1 :: q2 :: Pr).prod∣y:=by rw[← (by simpa using List.prod_toFinset id b0:∏ p∈(q1 :: q2 :: Pr).toFinset,p=(q1 :: q2 :: Pr).prod)];exact (_n (λ p hp=>(cE p (a3 (e6.mp hp))).1) y).mpr λ p hp=>by have:=e6.mp hp;rw[← nF,hP_def] at this;exact uJ.mp (List.mem_filter.mp this).2
    obtain ⟨d,hd,hdv⟩:=K5 (jd:=jd) _9 (λ q hq=>(cE q hq).2.1)
     a5 a3 ((le_of_dvd b4.1 a8).trans (b4.2.trans kM)) (a4 ▸ b7)
    exact ab.mpr ⟨d,e6.mpr hd,l.mpr ⟨hS ov,hdv.trans a8⟩⟩
 have pf:((S.filter (λ y=>(tc:R)/S3<=dt y)).card:R)<=
  ∑ d∈b2.toFinset,(((eV N jc M).filter (d∣·)).card:R):=by
  exact_mod_cast (C a9).trans card_biUnion_le
 have a6:(0:R)<=(rM:R)/S3*S.card:=by have:=dQ M;linarith [show (0:R)<(c4 M:R)/30*N by positivity]
 have b1:∀ d∈b2.toFinset,(((eV N jc M).filter (d∣·)).card:R)<=
  ((rM:R)/S3*S.card)*(((a_ S3 d+jd:ℕ):R)/S3):=λ d hd=>by
  rcases Kd (cz:=cz) (tc:=tc) (jd:=jd)
   (λ q hq=>⟨(cE q hq).1,(cE q hq).2.1⟩) d (e6.mp hd) with ⟨hd_pos,hd_cop⟩
  have l_:=(abs_le.mp (cA N d hd_pos hd_cop jc M)).2;have b8:=((dr kU (by positivity:(0:R)<=d)).trans_eq (div_eq_mul_one_div _ _)).trans
   (z (by simpa using _m (a:=1) hd_pos) a6)
  have h2:(c4 M:R)<=((rM:R)/S3*S.card)*(30/(N:R)):=by rw[mul_div_assoc',uP j8];linarith
  have b6:=h2.trans (z ((dl (by norm_num) (cp jE) (cl kE)).trans
   (_m (a:=30) jE)) a6)
  exact (by linarith:(((eV N jc M).filter (d∣·)).card:R)<=((rM:R)/S3*S.card)*((a_ S3 d:R)/S3+jd/S3)).trans_eq
   (by push_cast;ring)
 have h1:=uO λ d hd=>b1 d hd;rw[← mul_sum,← sum_div] at h1
 have h2:(∑ d∈b2.toFinset,((a_ S3 d+jd:ℕ):R))<=dc cz tc jd:=
  by exact_mod_cast (Jv (λ d=>a_ S3 d+jd)).trans_eq (Kk cz tc jd cy)
 refine pf.trans ((h1.trans (z (dr h2 jx.le) a6)).trans ?_);rw[show ((rM:R)/S3*S.card)*((dc cz tc jd:R)/S3)=(((rM*dc cz tc jd:ℕ):R)/S3)/S3*S.card by push_cast;ring];exact V (dr (cJ (by norm_num[S3])) jx.le) b3.le
def _8 (k x lo hi a4:ℕ):ℕ:=
 match a4 with
|0=>hi
|fuel'+1=>if lo>=hi then hi else let a3:=(lo+hi)/2
 if x<=a3^k then _8 k x lo a3 fuel' else _8 k x (a3+1) hi fuel'
def Qy (k x:ℕ):ℕ:=_8 k x 0 S3 32
lemma W8 {k x:ℕ} (hx:x<=S3^k):x<=(Qy k x)^k:=by
 have a4:∀ a3 lo hi,lo<=hi->x<=hi^k->x<=(_8 k x lo hi a3)^k:=λ a3=>by
  induction a3 with
 |zero=>intro _ _ _ h;exact h
 |succ _ ih=>intro lo hi _ j0;dsimp[_8];split_ifs with _ hm;exact j0;exact ih lo _ (by omega) hm;exact ih _ hi (by omega) j0
 exact a4 32 0 S3 (Nat.zero_le _) hx
lemma fp {α β ι:Type*} [DecidableEq α] [DecidableEq β] [ui ι] [DecidableEq ι] {S:uh α} {T:uh β} (P:ι->uh α) (Q:ι->uh β) (pm:S=univ.biUnion P) (pl:T=univ.biUnion Q) (qb:∀ i j,i≠j->Disjoint (P i) (P j)) (qa:∀ i j,i≠j->Disjoint (Q i) (Q j)) (pg:∀ i,(P i).card=(Q i).card): Nonempty { σ:↥S ≃ ↥T // ∀ i (a:α),a∈P i->(kG:a∈S)->(σ ⟨a,kG⟩).val∈Q i }:=by
 have a9:Nonempty (∀ i:ι,↥(P i) ≃ ↥(Q i)):=⟨λ i=>Fintype.equivOfCardEq (by simp[pg i])⟩;rcases a9 with ⟨e⟩;have a4:∀ a∈S,∃ i,a∈P i:=λ a ha=>by rw[pm] at ha;rcases ab.mp ha with ⟨i,_,hi⟩;exact ⟨i,hi⟩
 let a3:∀ a:↥S,{ i:ι // a.1∈P i }:=λ a=>⟨Classical.choose (a4 a.1 a.2),uw (a4 a.1 a.2)⟩;let a5:↥S->↥T:=λ a=>⟨(e (a3 a).1 ⟨a.1,(a3 a).2⟩).1,pl ▸ ab.mpr ⟨(a3 a).1,O _,(e (a3 a).1 ⟨a.1,(a3 a).2⟩).2⟩⟩
 have mZ:∀ (i:ι) (a:α) (ha:a∈P i) (kG:a∈S),
  (a5 ⟨a,kG⟩).1∈Q i/\∃ h:a∈P i,(a5 ⟨a,kG⟩).1=(e i ⟨a,h⟩).1:=λ i a ha kG=>by
  have jL:(a3 ⟨a,kG⟩).1=i:=by_contra λ h=>X.mp (qb _ _ h) (a3 ⟨a,kG⟩).2 ha;set j:=(a3 ⟨a,kG⟩).1;set hj:=(a3 ⟨a,kG⟩).2;change (e j ⟨a,hj⟩).1∈Q i/\∃ h:a∈P i,(e j ⟨a,hj⟩).1=(e i ⟨a,h⟩).1;subst jL;exact ⟨(e j ⟨a,hj⟩).2,hj,rfl⟩
 have qI:uu a5:=λ ⟨x1,kP⟩ ⟨x2,hx2⟩ h=>by obtain ⟨i1,hi1⟩:=a4 x1 kP;obtain ⟨i2,hi2⟩:=a4 x2 hx2;obtain ⟨oO,_,he1⟩:=mZ i1 x1 hi1 kP;obtain ⟨pP,_,he2⟩:=mZ i2 x2 hi2 hx2;have hv:(a5 ⟨x1,kP⟩).1=(a5 ⟨x2,hx2⟩).1:=us uv h;have a8:i1=i2:=by_contra λ h=>X.mp (qa _ _ h) oO (hv ▸ pP);subst a8;exact Subtype.ext (us (λ x:↥(P i1)=>x.1) ((e i1).injective (Subtype.ext (he1.symm.trans (hv.trans he2)))))
 have a6:Function.Surjective a5:=λ b=>by obtain ⟨i,_,hi⟩:=ab.mp (by rw[← pl];exact b.2);set a0:=(e i).symm ⟨b.1,hi⟩;have kG:a0.1∈S:=pm ▸ ab.mpr ⟨i,O _,a0.2⟩;exact ⟨⟨a0.1,kG⟩,Subtype.ext ((mZ i a0.1 a0.2 kG).2.choose_spec.trans (us uv ((e i).apply_symm_apply ⟨b.1,hi⟩)))⟩
 exact ⟨⟨Equiv.ofBijective a5 ⟨qI,a6⟩,λ i a ha kG=>(mZ i a ha kG).1⟩⟩
lemma dj {N e:ℕ} (hN:25000<=N) (he:e∈dy N):¬ 7∣e:=by
 rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨_,jo,jC⟩;have:=le_sqrt.mpr (by omega:158*158<=N);intro h7;rcases (by decide:um 7).dvd_mul.mp h7 with h72|h7p
 . omega
 . have:=(uN (by decide) jo).mp h7p;omega
def cr (_c₁ ch cj ck:ℕ):di->ℕ
|(false,true)=>0|(false,false)=>ch|(true,false)=>cj|(true,true)=>ck
def cG (N ci _c₂ cj ck:ℕ):di->ℕ
|(false,true)=>ci|(false,false)=>cj|(true,false)=>ck|(true,true)=>N
def dW (N ci _c₂ cj ck m:ℕ):di->ℕ
|(false,true)=>ci|(false,false)=>cj - m|(true,false)=>ck - m|(true,true)=>N
def cO (eC eD eB eA:ℕ):di->ℕ
|(false,true)=>eC|(false,false)=>eD|(true,false)=>eB|(true,true)=>eA
structure ft (m n W:ℕ) where
 cv:uR
 dI:cv⊆dy (m*n)
 ei:cv.card=W
 ci:ℕ
 ch:ℕ
 cj:ℕ
 ck:ℕ
 eC:ℕ
 eD:ℕ
 eB:ℕ
 eA:ℕ
 dk:ci+2*m<=ch
 fx:m<=eC
 fy:eC+m<=ci
 eF:ch+m<=eD
 eo:eD+2*m<=cj
 ev:cj+m<=eB
 en:eB+2*m<=ck
 eu:ck+m<=eA
 eE:eA+m<=m*n
 σ:cu m n ≃ cD (m*n)
 fo:(cg m n ci ch).card=W
 eh:∀ v,(hv:v∈cu m n)->ci<=cs v->cs v<ch->(σ ⟨v,hv⟩).val∈cv
 eZ:∀ v,(hv:v∈cu m n)->
  ((ci<=cs v/\cs v<ci+m)\/(ch - m<=cs v/\cs v<ch))->
  (σ ⟨v,hv⟩).val∈de (m*n)
 dm:∀ D,(cg m n (cr ci ch cj ck D) (cG (m*n) ci ch cj ck D)).card =
  (cf (m*n) cv D).card
 fT:∀ D v,(hv:v∈cu m n)->
  cr ci ch cj ck D<=cs v->cs v<cO eC eD eB eA D ->
  (σ ⟨v,hv⟩).val∈(cf (m*n) cv D).filter (λ e=>7∣e)
 eR:∀ D v,(hv:v∈cu m n)->
  cO eC eD eB eA D<=cs v->cs v<cG (m*n) ci ch cj ck D ->
  (σ ⟨v,hv⟩).val∈(cf (m*n) cv D).filter (λ e=>¬ 7∣e)
 gy:∃ R⊆(cf (m*n) cv ud).filter (λ e=>¬ 7∣e),
  R.card=(cg m n (cj - m) cj).card /\
  (∀ r∈R,∀ e∈((cf (m*n) cv ud).filter (λ e=>¬ 7∣e)) \ R,dt r<=dt e)/\
  (∀ v,(hv:v∈cu m n)->cj - m<=cs v->cs v<cj->(σ ⟨v,hv⟩).val∈R)
 gx:∃ R⊆(cf (m*n) cv uf).filter (λ e=>¬ 7∣e),
  R.card=(cg m n (ck - m) ck).card /\
  (∀ r∈R,∀ e∈((cf (m*n) cv uf).filter (λ e=>¬ 7∣e)) \ R,dt r<=dt e)/\
  (∀ v,(hv:v∈cu m n)->ck - m<=cs v->cs v<ck->(σ ⟨v,hv⟩).val∈R)
def dH (m ci ch cj ck eC eD eB eA k:ℕ):Fin 12:=
 if k<ci then (if k<eC then 0 else 1)
 else if k<ch then (if k<ci+m\/ch - m<=k then 2 else 3)
 else if k<cj then (if k<eD then 4 else if k<cj - m then 5 else 6)
 else if k<ck then (if k<eB then 7 else if k<ck - m then 8 else 9)
 else (if k<eA then 10 else 11)
lemma fm {m N ci ch cj ck eC eD eB eA k:ℕ} (hm:3<=m) (sx:0<=eC) (tr:eC<=ci) (s8:ci+2*m<=ch) (s7:ch<=eD) (ts:eD+2*m<=cj) (s6:cj<=eB) (tp:eB+2*m<=ck) (s5:ck<=eA) (sn:eA<=N) (hk:k<N): (dH m ci ch cj ck eC eD eB eA k=0<->0<=k/\k<eC)/\ (dH m ci ch cj ck eC eD eB eA k=1<->eC<=k/\k<ci)/\ (dH m ci ch cj ck eC eD eB eA k=3<->ci+m<=k/\k<ch - m)/\ (dH m ci ch cj ck eC eD eB eA k=4<->ch<=k/\k<eD)/\ (dH m ci ch cj ck eC eD eB eA k=5<->eD<=k/\k<cj - m)/\ (dH m ci ch cj ck eC eD eB eA k=6<->cj - m<=k/\k<cj)/\ (dH m ci ch cj ck eC eD eB eA k=7<->cj<=k/\k<eB)/\ (dH m ci ch cj ck eC eD eB eA k=8<->eB<=k/\k<ck - m)/\ (dH m ci ch cj ck eC eD eB eA k=9<->ck - m<=k/\k<ck)/\ (dH m ci ch cj ck eC eD eB eA k=10<->ck<=k/\k<eA)/\ (dH m ci ch cj ck eC eD eB eA k=11<->eA<=k/\k<N):=by
 dsimp[dH];split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;>
  first |(intro _;rfl)|(intro _;exact ⟨by omega,by omega⟩)|(intro hh;exfalso;first |exact absurd hh (by decide)|omega)
end
section
open Finset
open Nat (cast_add cast_mul cast_sub cast_nonneg cast_zero cast_pow cast_sum div_mul_le_self zero_le pow_pos le_of_not_lt le_zero succ_pos coprime_mul_iff_right sqrt_pos mod_lt cast_ne_zero sub_eq_of_eq_add)
open List (getElem?_map all_eq_true mem_of_getElem? zipWith)
lemma y0 {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma y1 {a b c:R} (ha:0<=a) (hb:0<b) (h:b<=c):a/c<=a/b:=div_le_div_of_nonneg_left ha hb h
lemma y2 {a b c:R} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma y3 {a b c:R} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
abbrev y4:=di
abbrev y5:=ft
abbrev y6:=ed
lemma k0 {c N r:ℕ} {jj:R} (M:y4) (d:0<c) (e:c<=N) (hU:0<=jj) (hr:(c4 M:R)/30*(N:R)<=(r:R)/S3*jj) : (c4 M:R)<=((a_ (30*r) c:ℕ):R)/S3*jj:=by
 have jx:(0:R)<S3:=(by norm_num[S3]);have h:(0:R)<N:=by exact_mod_cast lt_of_lt_of_le d e
 have jE:(0:R)<c:=(by exact_mod_cast d);have om:=cJ (a:=30*r) d
 calc (c4 M:R)=(30:R)/N*((c4 M:R)/30*N):=by field_simp[h.ne']
  _<=(30:R)/c*((r:R)/S3*jj):=by gcongr
  _=(((30*r:ℕ):R)/c)/S3*jj:=by rw[cast_mul];ring
  _<=_:=by gcongr
lemma k3 {c N r:ℕ} {jj:R} (D:y4) (d:0<c) (h:c<=N) (hU:0<=jj) (hr:(c4 D:R)/30*(N:R)<=(r:R)/S3*jj) : (1:R)<=((a_ (30*r) (c4 D*c):ℕ):R)/S3*jj:=by
 have jx:(0:R)<S3:=(by norm_num[S3]);have i:(0:R)<c4 D:=by exact_mod_cast dQ D
 have e:(0:R)<c:=(by exact_mod_cast d);have j:(1:R)<=30/((c4 D:R)*c)*((c4 D:R)/30*N):=by rw[show 30/((c4 D:R)*c)*((c4 D:R)/30*N)=(N:R)/c by field_simp[i.ne',e.ne']];exact (one_le_div e).mpr (by exact_mod_cast h)
 have om:=cJ (a:=30*r) (Nat.mul_pos (dQ D) d)
 calc (1:R)<=30/((c4 D:R)*c)*((r:R)/S3*jj):=j.trans (by gcongr)
  _=(((30*r:ℕ):R)/((c4 D*c:ℕ):R))/S3*jj:=by rw[cast_mul,cast_mul];ring
  _<=_:=by gcongr
lemma k4 (m n a b c:ℕ) (ju:a<=b) (pT:b<=c) : cq m n a c=cq m n a b∪cq m n b c/\Disjoint (cq m n a b) (cq m n b c):=by
 refine ⟨?_,uH.mpr λ u i e=>by have:=(ux.mp i).2;have:=(ux.mp e).2;omega⟩
 ext u;simp only[cq,mem_union,ux];exact ⟨λ ⟨d,i,e⟩=>by by_cases h:cs u<b;exact .inl ⟨d,i,h⟩;exact .inr ⟨d,by omega,e⟩,
  λ h=>by rcases h with ⟨d,i,e⟩|⟨d,i,e⟩ <;> exact ⟨d,by omega,by omega⟩⟩
lemma k5 (m n a b c:ℕ) (ju:a<=b) (pT:b<=c) : cg m n a c=cg m n a b∪cg m n b c/\Disjoint (cg m n a b) (cg m n b c):=by
 refine ⟨?_,uH.mpr λ v e d=>by have:=(ux.mp e).2;have:=(ux.mp d).2;omega⟩
 ext v;simp only[cg,mem_union,ux];exact ⟨λ ⟨i,e,d⟩=>by by_cases h:cs v<b;exact .inl ⟨i,e,h⟩;exact .inr ⟨i,by omega,d⟩,
  λ h=>by rcases h with ⟨i,e,d⟩|⟨i,e,d⟩ <;> exact ⟨i,by omega,by omega⟩⟩
lemma k6 {m n a b:ℕ} (d:0< m) (e:a<=b-m) (c:m<=b) (j:b<=m*n) : cq m n a b=cq m n a (b-m)∪cq m n (b-m) b /\ Disjoint (cq m n a (b-m)) (cq m n (b-m) b)/\ (cq m n (b-m) b).card<=m/2+1:=by obtain ⟨k,i⟩:=k4 m n a (b-m) b e (Nat.sub_le b m);have h:=dn d (Nat.sub_le b m) j;rw[Nat.sub_sub_self c] at h;exact ⟨k,i,h⟩
lemma k7 {N:ℕ} {D:y4} {e:ℕ} : e∈ce N false D<->e∈cD N/\cW e=D:=by simp only[ce,ux,mem_Icc,uo,uI,cV];tauto
lemma k8 {N c d:ℕ} {val:R} (i:0<d) (hN:0<N) (h1:2*val*(d:R)<=(c:R)*(N:R)) : val<=((a_ (c*S3) d:ℕ):R)/S3*((N:R)/2):=by
 have h:(0:R)<S3:=(by norm_num[S3]);have e:(0:R)<d:=by exact_mod_cast i
 have om:=cJ (a:=c*S3) i
 calc val<=((c:R)/d)*((N:R)/2):=by rw[show ((c:R)/d)*((N:R)/2)=(c*N)/(2*d) by ring,uP (by positivity)];linarith
  _=(((c*S3:ℕ):R)/d)/S3*((N:R)/2):=by rw[cast_mul];field_simp[h.ne',e.ne']
  _<=_:=by gcongr
set_option maxHeartbeats 400000 in
lemma k9:∀ {m n W:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (tB:10*W<=m*n) (sm:m+2<=W) (tE:W<=(dy (m*n)).card) (sv:m+3<=(de (m*n)).card), Nonempty (y5 m n W):=λ {m n W} hm jq hN mi hm2W hEw hEhi=>by
 set N:=m*n;have mK:0< m:=by omega
 have oT:m*m<=N:=Nat.mul_le_mul_left m jq;obtain ⟨E_hi0,hEhi0_sub,kY⟩:=
   exists_subset_card_eq (by omega:m+2<=(de N).card)
 have ll:E_hi0⊆dy N:=hEhi0_sub.trans (dT (by omega));have lA:W-(m+2)<=(dy N \ E_hi0).card:=by rw[uB ll,kY];omega
 obtain ⟨E_rest,hErest_sub,hErest_card⟩:=exists_subset_card_eq lA;set u:=E_hi0∪E_rest;have B:u⊆dy N:=union_subset ll (hErest_sub.trans uE);have l6:Disjoint E_hi0 E_rest:=
   uH.mpr λ _ H F=>(uy.mp (hErest_sub F)).2 H
 have I:u.card=W:=by rw[uA l6,kY,hErest_card];omega
 let E7:y4->uR:=λ D=>(cf N u D).filter (λ e=>7∣e)
 let K:y4->uR:=λ D=>(cf N u D).filter (λ e=>¬ 7∣e)
 have mu:∀ D,E7 D=(ce N false D).filter (λ e=>7∣e):=by
   intro D;ext e;simp only[E7,cf,ux];split_ifs with hD
   . rw[uy];constructor
     . rintro ⟨⟨heP,_⟩,he7⟩;exact ⟨heP,he7⟩
     . rintro ⟨heP,he7⟩;exact ⟨⟨heP,λ ti=>dj hN (B ti) he7⟩,he7⟩
   . exact Iff.rfl
 have w:∀ D,(cf N u D).card=(E7 D).card+(K D).card:=λ D=>by rw[← card_filter_add_card_filter_not (p:=λ e=>7∣e)]
 have G:∀ D:y4,m/2+2<=(E7 D).card:=λ D=>by
   rw[mu D];have l_:=(abs_le.mp (cA N 7 (by norm_num) (by decide) false D)).1
   have:(1:R)<=c4 D:=by exact_mod_cast dQ D
   have:(c4 D:R)<=8:=by exact_mod_cast e3 D
   have:(m:R)*m<=N:=by exact_mod_cast oT
   have:(25000:R)<=N:=by exact_mod_cast hN
   have:((m/2:ℕ):R)<=(m:R)/2:=by rw[uP (by norm_num)];exact_mod_cast uM m 2
   have H:(N:R)/210-1<=(c4 D:R)/30*N/7-c4 D:=(by nlinarith);have F:(m:R)/2+2<=(N:R)/210-1:=by nlinarith
   exact_mod_cast (show ((m/2+2:ℕ):R)<=(((ce N false D).filter (λ e=>7∣e)).card:R) by push_cast;linarith)
 have J:∀ D:y4,m+2<=(K D).card:=λ D=>by
   have o_:=(abs_le.mp (cA N 1 (by norm_num) (by norm_num) false D)).1;have nU:(ce N false D).filter (λ x=>1∣x)=ce N false D:=by ext x;simp
   rw[nU,show (c4 D:R)/30*N/((1:ℕ):R)=c4 D/30*N by norm_num] at o_;have rR:=(abs_le.mp (cA N 7 (by norm_num) (by decide) false D)).2;have ob:((E7 D).card:R)<=c4 D/30*N/7+c4 D:=by rw[mu D];linarith
   have jV:(c4 D:R)/30*N-c4 D-(if D=ud then (W:R) else 0)<=((cf N u D).card:R):=by
     dsimp[cf];split_ifs with hD
     . have jm:u⊆ce N false D:=hD ▸ B.trans (cX hN);rw[uB jm,cast_sub (uz jm),I];linarith
     . linarith
   have oa:((K D).card:R)=((cf N u D).card:R)-(E7 D).card:=by have:=w D;exact_mod_cast (by omega:((K D).card:ℤ)=(cf N u D).card-(E7 D).card)
   have:(10:R)*W<=N:=by exact_mod_cast mi
   have:(m:R)*m<=N:=by exact_mod_cast oT
   have:(25000:R)<=N:=by exact_mod_cast hN
   have qF:(m:R)+2<=(K D).card:=by
     by_cases si:D=ud
     . rw[si] at oa jV ob ⊢;have s9:c4 ud=8:=rfl;rw[s9] at jV ob;norm_num at jV ob;nlinarith
     . have:(1:R)<=c4 D:=by exact_mod_cast dQ D
       have:(c4 D:R)<=8:=by exact_mod_cast e3 D
       rw[uD si] at jV;have sk:(N:R)/35-16<=6*((c4 D:R)/210*N)-2*c4 D:=by nlinarith
       have h6:(c4 D:R)/30*N-c4 D-(c4 D/30*N/7+c4 D)=6*((c4 D:R)/210*N)-2*c4 D:=by ring
       have:(m:R)+2<=N/35-16:=by nlinarith
       linarith
   exact_mod_cast (show ((m+2:ℕ):R)<=(K D).card by push_cast;exact qF)
 have A:=eP hN B I;rw[Fintype.sum_prod_type] at A;simp only[Fintype.sum_bool] at A;have L:(cu m n).card=N/2:=dJ m n;let S:=(cf N u (false,true)).card;let s00:=(cf N u (false,false)).card;let s10:=(cf N u (true,false)).card;let s11:=(cf N u (true,true)).card;have k_:S=(E7 ue).card+(K ue).card:=w ue;have la:s00=(E7 ud).card+(K ud).card:=w ud;have kZ:s10=(E7 uf).card+(K uf).card:=w uf;have pO:s11=(E7 ug).card+(K ug).card:=w ug;have oJ:0<S:=by have:=G ue;omega
 have oK:0<s00:=(by have:=G ud;omega);have oI:0<s10:=by have:=G uf;omega
 obtain ⟨ci,hc₁_le,hc₁_card⟩:=cZ m n S (by omega:S<=(cu m n).card);obtain ⟨ch,hc₂_le,hc₂_card⟩:=cZ m n (S+W) (by omega:S+W<=(cu m n).card);obtain ⟨cj,hc₃_le,hc₃_card⟩:=cZ m n (S+W+s00) (by omega:S+W+s00<=(cu m n).card);obtain ⟨ck,hc₄_le,hc₄_card⟩:=cZ m n (S+W+s00+s10) (by omega:S+W+s00+s10<=(cu m n).card);have nc:ci<=ch/\ch<=cj/\cj<=ck:=by
   refine ⟨?_,?_,?_⟩ <;> by_contra jD <;> push Not at jD
   . have:=uz (dC (m:=m) (n:=n) jD.le);omega
   . have:=uz (dC (m:=m) (n:=n) jD.le);omega
   . have:=uz (dC (m:=m) (n:=n) jD.le);omega
 rcases nc with ⟨hc₁₂,hc₂₃,hc₃₄⟩;have li:(dE m n N).card=N/2:=by
   have:dE m n N=cu m n:=by ext p;simp only[dE,ux,and_iff_left_iff_imp];exact λ _=>eb p
   rw[this,L]
 have kL:(dE m n 0).card=0:=(by simp[dE]);have q:∀ a b,a<=b->b<=N->(cg m n a b).card=(dE m n b).card-(dE m n a).card:=λ a b ju _=>by rw[dX,uB (dC ju)]
 have n6:(cg m n 0 ci).card=S:=(by rw[q 0 ci (zero_le _) hc₁_le,kL,hc₁_card,Nat.sub_zero]);have ml:(cg m n ci ch).card=W:=by rw[q ci ch hc₁₂ hc₂_le,hc₁_card,hc₂_card];exact Nat.add_sub_cancel_left _ _
 have n7:(cg m n ch cj).card=s00:=(by rw[q ch cj hc₂₃ hc₃_le,hc₂_card,hc₃_card];exact Nat.add_sub_cancel_left _ _);have n5:(cg m n cj ck).card=s10:=by rw[q cj ck hc₃₄ hc₄_le,hc₃_card,hc₄_card];exact Nat.add_sub_cancel_left _ _
 have n4:(cg m n ck N).card=s11:=by rw[q ck N hc₄_le le_rfl,hc₄_card,li,← A];exact sub_eq_of_eq_add (by dsimp only[S,s00,s10,s11];ring)
 have mz:(E7 ue).card<=(cu m n).card:=(by linarith only [w ue,A,L]);have mB:S+W+(E7 ud).card<=(cu m n).card:=by linarith only [w ud,A,L]
 have mx:S+W+s00+(E7 uf).card<=(cu m n).card:=(by linarith only [w uf,A,L]);have mv:S+W+s00+s10+(E7 ug).card<=(cu m n).card:=by linarith only [w ug,A,L]
 obtain ⟨h8,hd01_le,Z⟩:=cZ m n (E7 ue).card mz;obtain ⟨h9,hd00_le,T⟩:=cZ m n (S+W+(E7 ud).card) mB;obtain ⟨h5,hd10_le,U⟩:=cZ m n (S+W+s00+(E7 uf).card) mx;obtain ⟨v1,hd11_le,hd11_c⟩:=cZ m n (S+W+s00+s10+(E7 ug).card) mv;have nY:(0<=h8/\h8<=ci)/\(ch<=h9/\h9<=cj)/\(cj<=h5/\h5<=ck)/\(ck<=v1/\v1<=N):=by
   have mono:∀ a b,(dE m n a).card<(dE m n b).card->a<=b:=λ a b jD=>by
     by_contra hba;push Not at hba
     have:=uz (dC (m:=m) (n:=n) hba.le);linarith only [jD,this]
   have pz:=Nat.lt_of_lt_of_le (succ_pos _) (J ue);have pB:=Nat.lt_of_lt_of_le (succ_pos _) (G ud);have pA:=Nat.lt_of_lt_of_le (succ_pos _) (J ud);have py:=Nat.lt_of_lt_of_le (succ_pos _) (G uf);have px:=Nat.lt_of_lt_of_le (succ_pos _) (J uf);have pw:=Nat.lt_of_lt_of_le (succ_pos _) (G ug);exact ⟨⟨zero_le _,mono h8 ci (by linarith only [Z,hc₁_card,k_,pz])⟩,
     ⟨mono ch h9 (by linarith only [hc₂_card,T,pB]),mono h9 cj (by linarith only [T,hc₃_card,la,pA])⟩,
     ⟨mono cj h5 (by linarith only [hc₃_card,U,py]),mono h5 ck (by linarith only [U,hc₄_card,kZ,px])⟩,
     ⟨mono ck v1 (by linarith only [hc₄_card,hd11_c,pw]),hd11_le⟩⟩
 rcases nY with ⟨⟨_,Z₁⟩,⟨hc₂_d00,T₃⟩,⟨hc₃_d10,U₄⟩,⟨hc₄_d11,hd11_N⟩⟩;have j6:∀ a b,a<=b->b<=N->m/2+2<=(cg m n a b).card->a+m<=b:=λ a b ju hb jZ=>by have E:=cB mK ju hb;omega
 have l4:∀ a b,a<=b->b<=N->m+2<=(cg m n a b).card->a+2*m<=b:=λ a b ju hb jZ=>by have E:=cB mK ju hb;omega
 have dk:ci+2*m<=ch:=l4 ci ch hc₁₂ hc₂_le (ml ▸ hm2W);have mA:(cg m n 0 h8).card=(E7 ue).card:=by rw[q 0 h8 (zero_le _) hd01_le,kL,Z,Nat.sub_zero]
 have lr:(cg m n h8 ci).card=(K ue).card:=by rw[q h8 ci Z₁ hc₁_le,Z,hc₁_card,k_,Nat.add_sub_cancel_left]
 have mC:(cg m n ch h9).card=(E7 ud).card:=by rw[q ch h9 hc₂_d00 hd00_le,T,hc₂_card,Nat.add_sub_cancel_left]
 have ls:(cg m n h9 cj).card=(K ud).card:=by rw[q h9 cj T₃ hc₃_le,T,hc₃_card,la,← add_assoc,Nat.add_sub_cancel_left]
 have my:(cg m n cj h5).card=(E7 uf).card:=by rw[q cj h5 hc₃_d10 hd10_le,U,hc₃_card,Nat.add_sub_cancel_left]
 have lq:(cg m n h5 ck).card=(K uf).card:=by rw[q h5 ck U₄ hc₄_le,U,hc₄_card,kZ,← add_assoc,Nat.add_sub_cancel_left]
 have mw:(cg m n ck v1).card=(E7 ug).card:=by rw[q ck v1 hc₄_d11 hd11_le,hd11_c,hc₄_card,Nat.add_sub_cancel_left]
 have lp:(cg m n v1 N).card=(K ug).card:=by rw[q v1 N hd11_N le_rfl,hd11_c,li,← A];exact sub_eq_of_eq_add (by dsimp only[S,s00,s10];rw[w ug];ring)
 have jT:m/2+2<=m+2:=(by omega);have fx:m<=h8:=by have h:=j6 0 h8 (zero_le _) hd01_le (mA ▸ G ue);omega
 have fy:h8+m<=ci:=j6 h8 ci Z₁ hc₁_le (lr ▸ jT.trans (J ue));have eF:ch+m<=h9:=j6 ch h9 hc₂_d00 hd00_le (mC ▸ G ud);have eo:h9+2*m<=cj:=l4 h9 cj T₃ hc₃_le (ls ▸ J ud);have ev:cj+m<=h5:=j6 cj h5 hc₃_d10 hd10_le (my ▸ G uf);have en:h5+2*m<=ck:=l4 h5 ck U₄ hc₄_le (lq ▸ J uf);have eu:ck+m<=v1:=j6 ck v1 hc₄_d11 hd11_le (mw ▸ G ug);have eE:v1+m<=N:=j6 v1 N hd11_N le_rfl (lp ▸ jT.trans (J ug));let v3:=cg m n ci (ci+m)∪cg m n (ch - m) ch;let lL:=cg m n (ci+m) (ch - m);have pi:v3⊆cg m n ci ch:=union_subset
   (λ v E=>by rcases ux.mp E with ⟨hV,H,F⟩;exact ux.mpr ⟨hV,H,by omega⟩)
   (λ v E=>by rcases ux.mp E with ⟨hV,H,F⟩;exact ux.mpr ⟨hV,by omega,F⟩)
 have lI:v3.card<=m+2:=by have H:=cB mK (by omega:ci<=ci+m) (by omega:ci+m<=N);have F:=cB mK (by omega:ch - m<=ch) (by omega:ch<=N);rw[Nat.add_sub_cancel_left] at H;rw[Nat.sub_sub_self (by linarith only [dk])] at F;have h3:=(card_union_le (cg m n ci (ci+m)) (cg m n (ch - m) ch)).trans (add_le_add H F);change v3.card<=m/2+1+(m/2+1) at h3;omega
 obtain ⟨E_bd,hEbd_sub,hEbd_card⟩:=exists_subset_card_eq (lI.trans kY.symm.le);have y:E_bd⊆u:=hEbd_sub.trans (subset_union_left);have ni:E_bd⊆de N:=hEbd_sub.trans hEhi0_sub;let nu:=u \ E_bd;have v2:cg m n ci ch=v3∪lL:=by
   ext v;simp only[v3,lL,cg,mem_union,ux];constructor
   . rintro ⟨hV,H,F⟩;by_cases ha:cs v<ci+m
     . exact uq (uq ⟨hV,H,ha⟩)
     . by_cases hb:cs v<ch - m
       . exact ur ⟨hV,le_of_not_lt ha,hb⟩
       . exact uq (ur ⟨hV,le_of_not_lt hb,F⟩)
   . rintro ((⟨hV,H,F⟩|⟨hV,H,F⟩)|⟨hV,H,F⟩)<;> exact ⟨hV,by omega,by omega⟩
 have lH:Disjoint v3 lL:=uH.mpr λ v H F=>by
   rcases mem_union.mp H with E|E <;> have:=(ux.mp E).2 <;>
     have:=(ux.mp F).2 <;> omega
 have lG:lL.card=nu.card:=by have hw:=ml;rw[v2,uA lH] at hw;dsimp only[nu];rw[uB y,I,hEbd_card];exact (sub_eq_of_eq_add (hw.symm.trans (add_comm _ _))).symm
 let nt:=cg m n h9 (cj - m);let pK:=cg m n (cj - m) cj;let ns:=cg m n h5 (ck - m);let pJ:=cg m n (ck - m) ck;have lf:∀ (D:y4) {d c:ℕ},d+2*m<=c->c<=N->(cg m n d c).card=(K D).card ->
     ∃ R⊆K D,R.card=(cg m n (c-m) c).card /\
       (∀ r∈R,∀ e∈K D \ R,dt r<=dt e)/\
       (cg m n d (c-m)).card=(K D \ R).card:=λ D {d c} hm_d s4 hc_eq=>by
   have jm:cg m n (c-m) c⊆cg m n d c:=λ v E=>by rcases ux.mp E with ⟨hV,H,F⟩;exact ux.mpr ⟨hV,by omega,F⟩
   obtain ⟨R,hR_sub,hR_card,hR_ord⟩:=eG dt (cg m n (c-m) c).card ((uz jm).trans hc_eq.le);obtain ⟨lY,l7⟩:=k5 m n d (c-m) c (by omega) (Nat.sub_le c m);have ru:=hc_eq;rw[lY,uA l7] at ru;exact ⟨R,hR_sub,hR_card,hR_ord,by rw[uB hR_sub,hR_card];exact (sub_eq_of_eq_add ru.symm).symm⟩
 obtain ⟨R00,hR00_sub,hR00_card,hR00_ord,hVmid00_c⟩:=lf ud eo hc₃_le ls;let lw:=K ud \ R00;obtain ⟨R10,hR10_sub,hR10_card,hR10_ord,hVmid10_c⟩:=lf uf en hc₄_le lq;let lv:=K uf \ R10;let idxV:uT m n->Fin 12:=λ v=>dH m ci ch cj ck h8 h9 h5 v1 (cs v)
 let idxE:ℕ->Fin 12:=λ e =>
   if e∈E_bd then 2 else if e∈u then 3 else
   match cW e with
  |(false,true)=>if 7∣e then 0 else 1
  |(false,false)=>if 7∣e then 4 else if e∈R00 then 6 else 5
  |(true,false)=>if 7∣e then 7 else if e∈R10 then 9 else 8
  |(true,true)=>if 7∣e then 10 else 11
 let P:Fin 12->uh (uT m n):=λ i=>(cu m n).filter (λ v=>idxV v=i)
 let Q:Fin 12->uR:=λ i=>(cD N).filter (λ e=>idxE e=i)
 have pm:cu m n=univ.biUnion P:=(by ext v;simp[P]);have pl:cD N=univ.biUnion Q:=by ext e;simp[Q]
 have qb:∀ i j,i≠j->Disjoint (P i) (P j):=λ i j hij =>
   uH.mpr λ _ H F=>hij ((ux.mp H).2.symm.trans (ux.mp F).2)
 have qa:∀ i j,i≠j->Disjoint (Q i) (Q j):=λ i j hij =>
   uH.mpr λ _ H F=>hij ((ux.mp H).2.symm.trans (ux.mp F).2)
 have k:∀ i a b (hi:∀ v∈cu m n,idxV v=i<->a<=cs v/\cs v<b),
     P i=cg m n a b:=λ i a b hi=>by
   ext v;simp only[P,cg,ux];exact ⟨λ ⟨E,Y⟩=>⟨E,(hi v E).mp Y⟩,λ ⟨E,hr⟩=>⟨E,(hi v E).mpr hr⟩⟩
 have kI:=λ v=>fm hm (zero_le h8) Z₁ dk hc₂_d00 eo hc₃_d10 en hc₄_d11 hd11_N (eb v);have sd:P 0=cg m n 0 h8:=k 0 0 h8 λ v _=>(kI v).1;have sc:P 1=cg m n h8 ci:=k 1 h8 ci λ v _=>(kI v).2.1
 have nF:P 2=v3:=by
   ext v;simp only[P,v3,cg,ux,mem_union];constructor
   . rintro ⟨E,Y⟩;dsimp[idxV,dH] at Y;by_cases H:cs v<ci;· rw[uC H] at Y;split_ifs at Y <;> cases Y
     rw[uD H] at Y;by_cases F:cs v<ch
     . rw[uC F] at Y;by_cases h3:cs v<ci+m\/ch - m<=cs v
       . rcases h3 with ha|hb;exact uq ⟨E,le_of_not_lt H,ha⟩;exact ur ⟨E,hb,F⟩
       . rw[uD h3] at Y;cases Y
     rw[uD F] at Y;by_cases h3:cs v<cj;· rw[uC h3] at Y;split_ifs at Y <;> cases Y
     rw[uD h3] at Y;by_cases h4:cs v<ck <;> [rw[uC h4] at Y;rw[uD h4] at Y] <;> split_ifs at Y <;> cases Y
   . rintro (⟨E,H,F⟩|⟨E,H,F⟩)<;> refine ⟨E,?_⟩ <;> dsimp[idxV,dH]
     . rw[uD (by omega),uC (by omega),uC (uq F)]
     . rw[uD (by omega),uC F,uC (ur H)]
 have sb:P 3=lL:=k 3 (ci+m) (ch - m) λ v _=>(kI v).2.2.1;have sa:P 4=cg m n ch h9:=k 4 ch h9 λ v _=>(kI v).2.2.2.1;have r_:P 5=nt:=k 5 h9 (cj - m) λ v _=>(kI v).2.2.2.2.1;have rg:P 6=pK:=k 6 (cj - m) cj λ v _=>(kI v).2.2.2.2.2.1;have rZ:P 7=cg m n cj h5:=k 7 cj h5 λ v _=>(kI v).2.2.2.2.2.2.1;have rY:P 8=ns:=k 8 h5 (ck - m) λ v _=>(kI v).2.2.2.2.2.2.2.1;have rf:P 9=pJ:=k 9 (ck - m) ck λ v _=>(kI v).2.2.2.2.2.2.2.2.1;have po:P 10=cg m n ck v1:=k 10 ck v1 λ v _=>(kI v).2.2.2.2.2.2.2.2.2.1;have pn:P 11=cg m n v1 N:=k 11 v1 N λ v _=>(kI v).2.2.2.2.2.2.2.2.2.2;have mt:∀ {e},e∈u->e∈cD N:=λ {e} h=>by have jm:=ux.mp (cX hN (B h));have h3:=jm.2;simp only[uo,uI] at h3;exact cV.mpr ⟨(mem_Icc.mp jm.1).1,(mem_Icc.mp jm.1).2,h3.1⟩
 have ms:∀ {D e},D≠ud->e∈u->cW e=D->False:=λ hD he hm=>by have h3:=(ux.mp (cX hN (B he))).2;simp only[uo,uI] at h3;exact hD (hm.symm.trans h3.2)
 have jp:∀ {D e},e∈cf N u D<->e∈cD N/\e ∉ u/\cW e=D:=by
   intro D e;dsimp[cf];split_ifs with hD
   . rw[uy,k7];exact ⟨λ ⟨⟨he,hm⟩,hn⟩=>⟨he,hn,hm⟩,λ ⟨he,hn,hm⟩=>⟨⟨he,hm⟩,hn⟩⟩
   . rw[k7];exact ⟨λ ⟨he,hm⟩=>⟨he,λ hS=>ms hD hS hm,hm⟩,λ ⟨he,_,hm⟩=>⟨he,hm⟩⟩
 let Qtgt:Fin 12->uR:=λ i=>match i with
  |0=>E7 ue|1=>K ue|2=>E_bd|3=>nu
  |4=>E7 ud|5=>lw|6=>R00
  |7=>E7 uf|8=>lv|9=>R10
  |10=>E7 ug|11=>K ug
 have j7:∀ i,Qtgt i⊆Q i:=λ i e he=>ux.mpr (by
   fin_cases i <;> dsimp only[Qtgt,Q,E7,K,nu,lw,lv,idxE] at he ⊢ <;> first
  |exact ⟨mt (y he),by rw[uC he];rfl⟩
  |(rcases uy.mp he with ⟨hs,nb⟩;exact ⟨mt hs,by rw[uD nb,uC hs];rfl⟩)
  |(rcases uy.mp he with ⟨H,nr⟩;rcases ux.mp H with ⟨F,h7⟩;
      obtain ⟨m5,ld,hm⟩:=jp.mp F;exact ⟨m5,by rw[uD (λ h=>ld (y h)),uD ld,hm];simp[h7,nr]⟩)
  |(rcases ux.mp (hR00_sub he) with ⟨F,h7⟩;obtain ⟨m5,ld,hm⟩:=jp.mp F;
      exact ⟨m5,by rw[uD (λ h=>ld (y h)),uD ld,hm];simp[h7,he]⟩)
  |(rcases ux.mp (hR10_sub he) with ⟨F,h7⟩;obtain ⟨m5,ld,hm⟩:=jp.mp F;
      exact ⟨m5,by rw[uD (λ h=>ld (y h)),uD ld,hm];simp[h7,he]⟩)
  |(rcases ux.mp he with ⟨H,h7⟩;obtain ⟨m5,ld,hm⟩:=jp.mp H;
      exact ⟨m5,by rw[uD (λ h=>ld (y h)),uD ld,hm];simp[h7]⟩))
 have mq:∀ i,(P i).card=(Qtgt i).card:=λ i=>by
   fin_cases i <;> [exact sd ▸ mA;exact sc ▸ lr;exact nF ▸ hEbd_card.symm;exact sb ▸ lG;
     exact sa ▸ mC;exact r_ ▸ hVmid00_c;exact rg ▸ hR00_card.symm;exact rZ ▸ my;exact rY ▸ hVmid10_c;exact rf ▸ hR10_card.symm;exact po ▸ mw;exact pn ▸ lp]
 have pk:∀ i,Qtgt i=Q i:=λ i=>eq_of_subset_of_card_le (j7 i) (by
   by_contra! jD;have pN:=sum_lt_sum (λ j _=>uz (j7 j)) ⟨i,mem_univ i,jD⟩;have rv:∑ j:Fin 12,(Q j).card=(cD N).card:=by rw[← card_biUnion (λ a _ b _ ju=>qa a b ju),← pl]
   have rx:∑ j:Fin 12,(P j).card=(cD N).card:=by rw[← card_biUnion (λ a _ b _ ju=>qb a b ju),← pm,L,dh]
   have tX:∑ j:Fin 12,(P j).card=∑ j:Fin 12,(Qtgt j).card:=sum_congr rfl λ j _=>mq j;omega)
 obtain ⟨⟨σ,hσ⟩⟩:=fp P Q pm pl qb qa λ i=>(mq i).trans (pk i ▸ rfl)
 have hσ':∀ i v,v∈P i->∀ E:v∈cu m n,(σ ⟨v,E⟩).val∈Qtgt i:=λ i v hp E =>
   pk i ▸ hσ i v hp E
 have hf:∀ i {a b v} (hp:P i=cg m n a b) (E:v∈cu m n) (H:a<=cs v) (F:cs v<b),
     (σ ⟨v,E⟩).val∈Qtgt i:=λ i _ _ _ hp E H F=>hσ' i _ (hp ▸ ux.mpr ⟨E,H,F⟩) E
 refine ⟨⟨u,B,I,ci,ch,cj,ck,h8,h9,h5,v1,
   dk,fx,fy,eF,eo,ev,en,eu,eE,σ,ml,?_,?_,?_,?_,?_,?_,?_⟩⟩
 . intro v E H F;by_cases nE:v∈v3
   . exact y (hσ' 2 v (nF ▸ nE) E)
   . have qj:v∈lL:=(v2 ▸ (ux.mpr ⟨E,H,F⟩:v∈cg m n ci ch) |> mem_union.mp).resolve_left nE;exact (uy.mp (hσ' 3 v (sb ▸ qj) E)).1
 . intro v E nE;exact ni (hσ' 2 v (nF ▸ mem_union.mpr (nE.imp (λ h=>ux.mpr ⟨E,h⟩) (λ h=>ux.mpr ⟨E,h⟩))) E)
 . intro D;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> [exact n7;exact n6;exact n5;exact n4]
 . intro D v E H F;rcases D with ⟨⟨⟩,⟨⟩⟩ <;>
     [exact hf 4 sa E H F;exact hf 0 sd E H F;exact hf 7 rZ E H F;exact hf 10 po E H F]
 . intro D v E H F;rcases D with ⟨⟨⟩,⟨⟩⟩
   . by_cases h3:cs v<cj - m
     . exact (uy.mp (hf 5 r_ E H h3)).1
     . exact hR00_sub (hf 6 rg E (by omega) F)
   . exact hf 1 sc E H F
   . by_cases h4:cs v<ck - m
     . exact (uy.mp (hf 8 rY E H h4)).1
     . exact hR10_sub (hf 9 rf E (by omega) F)
   . exact hf 11 pn E H F
 . exact ⟨R00,hR00_sub,hR00_card,hR00_ord,λ v E H F=>hf 6 rg E H F⟩
 . exact ⟨R10,hR10_sub,hR10_card,hR10_ord,λ v E H F=>hf 9 rf E H F⟩
inductive ka where
|n:ka
|x:ℕ->ka
|y:ℕ->ℕ->ka
|c:ℕ->ka
 deriving DecidableEq
inductive kb where
|s:ka->ka->kb
|a:ka->kb
 deriving DecidableEq
def kd (c b_:ℕ) (A:y4):ℕ:=
 let e:=(b_*S3)/10000
 let d:=(if A=ud then a_ (15*e) 8 else 0)+a_ (30*S3) c
 a_ (S3*S3) (S3-d)
def ke (c b_:ℕ) (D:y4):ℕ:=
 let e:=(b_*S3)/10000
 let d:=(if D=ud then a_ (15*e) 8 else 0)+a_ (30*S3) c
 a_ (S3*S3) (S3-d)
def kf (c e b_:ℕ) (D:y4):ℕ:=
 let i:=(b_*S3)/10000
 let d:=
  if D=ue\/D=ug then a_ (60*S3) (c4 D*c)
  else a_ (a_ (15*S3) e+a_ (90*S3) c) (c4 D)
 let h:=(if D=ud then a_ (15*i) 8 else 0)+a_ (30*S3) c+d
 a_ (S3*S3) (S3-h)
def kg (c d:ℕ):ℕ:=
 a_ d 7+a_ (30*d) c
def kh (e d:ℕ) (c:uj) (M:y4) (h:ℕ):uS:=
 dp.map (dw dD e d c M h)
structure kj where
 rO:ℕ
 rU:ℕ
 fC:ℕ
 eX:ℕ
 eY:ℕ
 fL:ℕ
 u0:ℕ
 u1:ℕ
 dY:uS
 dG:uS
 fU:uS
 cM:uk (ℕ × ℕ)
def kk (c d b_ i U:ℕ) (y:uk (ℕ × ℕ)) (A D:y4):kj:=
 let J:=kd c b_ A
 let G:=kf c d b_ D
 let q:=a_ (30*J) c
 let w:=a_ (30*G) c
 let F:=4*(a_ ((i-1)*J) 1009+(U+i-1)*q)
 let Y:=F+(if D=ue\/D=ud then 2*(a_ (32*J) c+q) else 0)
 let E:=4*(a_ ((i-1)*G) 1009+(U+i-1)*w)
 let T:=E+(if D=ue\/D=ud then 4*a_ (30*G) (c4 D*c) else 0)
 let e:=kh c d true D G
 let L:=kh c d false A J
 let k:=D=uf\/D=ug
 let u:y4:=if D=uf then ud else uf
 let j:=ke c b_ u
 let B:=kg c j
 let v:=kh c d true u j
 let h:=a_ (a_ (a_ (15*S3) d+a_ (60*S3) c) (c4 D)*G) S3
 let Q:=if k then T+h else T
 let K:=a_ (h*S3) (S3-B)
 let x:=if k then zipWith (λ Z W=>Z+a_ (K*W) S3) e v else e
 let P:=kg c J
 let S:=kg c G
 let H:=a_ (a_ (a_ (15*S3) d+a_ (90*S3) c) (c4 D)*G) S3
 let I:=a_ (a_ (a_ (15*S3) d+a_ (150*S3) c) (c4 D)*G) S3
 let u0:=S3-S - H
 let u1:=(S3/7)-I - a_ (30*G) c
 ⟨J,G,P,Y,T,Q,u0,u1,e,x,L,y⟩
def kl (d v u q w:ℕ) (j i:uS) (e:uk (ℕ × ℕ)) (h:ℕ):ka->ℕ
|.n=>0
|.x ki =>
  match dp[ki]?,j[ki]? with
 |some k,some jK =>
    if d>q then
      let tauX:=((d-q)*S3)/v
      if tauX>0 then h-a_ ((4^k)*jK*(S3^k)) (1000*(tauX^k)) else 0
    else 0
 |_,_=>0
|.y ki rt =>
  match dp[ki]?,i[ki]? with
 |some k,some jA =>
    if 0<d/\jA*(S3^k)<=1000*d*(rt^k) then
      h-(w+a_ (4*u*rt) S3)
    else 0
 |_,_=>0
|.c lM =>
  match e[lM]? with
 |none=>0
 |some (tc,d_cov)=>
    if a_ (v*d_cov) S3<d then h-(w+a_ (4*u*tc) S3) else 0
def km (p:kj) (d c:ℕ):kb->ℕ
|.s c0 c1 =>
 let h0:=kl c p.rO p.rU p.eX p.eY p.dY p.fU p.cM p.u0 c0
 let h:=if p.fC<c then
  kl (c-p.fC) p.rO p.rU p.eX p.fL p.dG p.fU p.cM p.u1 c1
  else 0
 min S3 (h0+h+d)
|.a ca =>
 let e:=if p.fC<c then
  kl (c-p.fC) p.rO p.rU p.eX p.fL p.dG p.fU p.cM S3 ca
  else 0
 min S3 (e+d)
def kn (p:kj) (c:ℕ) (d:uk kb):uj:=
 decide (0<c) && decide (S3<=d.foldl (km p c) c)
lemma ko:(0:R)<S3:=by norm_num[S3]
lemma kp:cC=1000*S3:=by norm_num[cC,S3]
lemma kq?_mem {d k:ℕ} (h:dp[d]?=some k):k∈dp/\2<=k:=by
 have c:=List.mem_of_getElem? h;have e:2<=k:=by simp only[dp,List.mem_cons,List.not_mem_nil,or_false] at c;rcases c with h1|h1|h1|h1|h1|h1 <;> rw[h1] <;> norm_num
 exact ⟨c,e⟩
lemma kr {k:R} (tD:0<k) {S:R} (B:0<=S) (c:ℕ) (u:(c:R)<S3) (w:k*(1-(c:R)/S3)<=S) : k<=((a_ (S3*S3) (S3-c):ℕ):R)/S3*S:=by
 have h:(0:R)<S3:=ko;have d:c<S3:=by exact_mod_cast u
 have q:0<S3-c:=Nat.sub_pos_of_lt d;have i:c<=S3:=d.le;have y:(S3:R)/(S3-c:ℕ)=((S3*S3:ℕ):R)/(S3-c:ℕ)/S3:=by rw[cast_mul];field_simp[h.ne']
 have x:((S3*S3:ℕ):R)/(S3-c:ℕ)<=(a_ (S3*S3) (S3-c):R):=cJ q;have j:(S3:R)/((S3-c:ℕ):R)<=(a_ (S3*S3) (S3-c):R)/S3:=by rw[y];exact y0 x h.le
 have v:((S3-c:ℕ):R)/S3=1-(c:R)/S3:=by rw[cast_sub i,sub_div,div_self h.ne']
 have e:0<1-(c:R)/S3:=sub_pos.mpr ((div_lt_one h).mpr u);have A:k<=S/(1-(c:R)/S3):=(uP e).mpr w;have D:S/(1-(c:R)/S3)=((S3:R)/((S3-c:ℕ):R))*S:=by rw[← v];field_simp[h.ne']
 rw[D] at A;exact A.trans (y2 j B)
lemma kt {N:ℕ} (jc:uj) (M:y4) : ((c4 M:R)/30*(N:R)-(c4 M:R)<=((ce N jc M).card:R))/\ (((ce N jc M).card:R)<=(c4 M:R)/30*(N:R)+(c4 M:R)):=by
 have e:=abs_le.mp (cA N 1 (by norm_num) (by norm_num) jc M);have c:(ce N jc M).filter (λ x=>1∣x)=ce N jc M:=by ext x;simp
 have d:((c4 M:R)/30*(N:R))/((1:ℕ):R)=(c4 M:R)/30*(N:R):=(by norm_num);rw[c,d] at e;exact ⟨by linarith,by linarith⟩
lemma ku {b_ N:ℕ} : (((b_*(N/2))/10000:ℕ):R)<=(((b_*S3)/10000:ℕ):R)/S3*((N:R)/2):=by
 have d:(b_*S3)/10000=b_*100000:=(by norm_num[S3];omega);have c:((b_*100000:ℕ):R)/S3=(b_:R)/10000:=by rw[cast_mul];push_cast[S3];ring
 rw[d,c];have h1:(((b_*(N/2))/10000:ℕ):R)<=(b_:R)*((N/2:ℕ):R)/10000:=by rw[uP (by norm_num)];exact_mod_cast uM (b_*(N/2)) 10000
 have e:((N/2:ℕ):R)<=(N:R)/2:=by rw[uP (by norm_num)];exact_mod_cast uM N 2
 have h3:(b_:R)*((N/2:ℕ):R)/10000<=(b_:R)*((N:R)/2)/10000:=
  y0 (y3 e (cast_nonneg _)) (by norm_num)
 linarith
lemma kv {d b_ m n:ℕ} (y:25000<=m*n) (v:d<=m*n) (k:0<d) (jc:uj) {c:uR} (e:c⊆if jc then ej (m*n) else dy (m*n)) (i:c.card=(b_*((m*n)/2))/10000) (M:y4) (h:((if M=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d)<S3) : ((c4 M:R)/30*((m*n:ℕ):R))<=(kd d b_ M:R)/S3 * (((if M=ud then ce (m*n) jc M \ c else ce (m*n) jc M).card:R)):=by
 set N:=m*n;have q:(0:R)<S3:=ko;have qU:(0:R)<c4 M:=by exact_mod_cast dQ M
 have l_:=(kt jc M (N:=N)).1;have qd:=k0 M k v (by positivity) (r:=S3) (jj:=(c4 M:R)/30*(N:R)) (by rw[div_self q.ne',one_mul]);apply kr (by positivity) (cast_nonneg _) _ (by exact_mod_cast h);by_cases hM:M=ud
 . subst hM;have j:c⊆ce N jc ud:=by
     cases jc <;> simp only[↓reduceIte,up] at e ⊢
     . exact e.trans (cX y)
     . exact e.trans (dS y)
   have w:((ce N jc ud \ c).card:R)=((ce N jc ud).card:R)-(c.card:R):=by rw[uB j,cast_sub (uz j)]
   have x:=ku (b_:=b_) (N:=N);rw[← i] at x;have u:(15:R)/8*(((b_*S3)/10000:ℕ):R)<=(a_ (15*((b_*S3)/10000)) 8:R):=by have:=cJ (a:=15*((b_*S3)/10000)) (by norm_num:0<8);rw[cast_mul] at this;push_cast at this;linarith
   have tT:(c.card:R)<=((a_ (15*((b_*S3)/10000)) 8:ℕ):R)/S3*((c4 ud:R)/30*(N:R)):=by rw[show (c4 ud:R)=8 by norm_num[c4]];rw[show (((b_*S3)/10000:ℕ):R)/S3*((N:R)/2)=(15/8*(((b_*S3)/10000:ℕ):R))/S3*(8/30*(N:R)) by ring] at x;exact x.trans (y2 (y0 u q.le) (by positivity))
   simp only[↓reduceIte,w,cast_add];rw[show ((c4 ud:R)/30*(N:R))*(1-((a_ (15*((b_*S3)/10000)) 8:R)+(a_ (30*S3) d:R))/S3)=
       (c4 ud:R)/30*(N:R)-((a_ (15*((b_*S3)/10000)) 8:R)/S3*((c4 ud:R)/30*(N:R)))-((a_ (30*S3) d:R)/S3*((c4 ud:R)/30*(N:R))) by ring]
   linarith
 . simp only[uD hM,zero_add];rw[show ((c4 M:R)/30*(N:R))*(1-((a_ (30*S3) d:ℕ):R)/S3)=
       (c4 M:R)/30*(N:R)-((a_ (30*S3) d:ℕ):R)/S3*((c4 M:R)/30*(N:R)) by ring];linarith
lemma kw {d b_ m n:ℕ} (q:25000<=m*n) (k:d<=m*n) (j:0<d) {c:uR} (i:c⊆ej (m*n)) (h:c.card=(b_*((m*n)/2))/10000) (A:y4) (e:((if A=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d)<S3) : ((c4 A:R)/30*((m*n:ℕ):R))<=(kd d b_ A:R)/S3*((cx (m*n) c A).card:R):=
 kv q k j true i h A e
lemma kx {d b_ m n:ℕ} (q:25000<=m*n) (k:d<=m*n) (j:0<d) {c:uR} (i:c⊆dy (m*n)) (e:c.card=(b_*((m*n)/2))/10000) (D:y4) (h:((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d)<S3) : ((c4 D:R)/30*((m*n:ℕ):R))<=(ke d b_ D:R)/S3*((cf (m*n) c D).card:R):=
 kv q k j false i e D h
lemma ky {m n d c:ℕ} (k:m<=n) (e:d<=m*n) (i:c=Nat.sqrt d):(m:R)*(c:R)<=((m*n:ℕ):R):=by
 have j:m*m<=m*n:=Nat.mul_le_mul_left m k;have h:c*c<=m*n:=(i ▸ Nat.sqrt_le d).trans e;have kC:(m*c)*(m*c)<=(m*n)*(m*n):=by
  calc (m*c)*(m*c)=(m*m)*(c*c):=by ring
   _<=(m*n)*(m*n):=Nat.mul_le_mul j h
 have q:m*c<=m*n:=(by nlinarith);exact_mod_cast q
lemma kz:∀ {d e b_ m n W:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (_F:d<=m*n) (_i:0<d) (np:e=Nat.sqrt d) (h:y5 m n W) (_G:W=(b_*((m*n)/2))/10000) (D:y4) (_I:((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d + (if D=ue\/D=ug then a_ (60*S3) (c4 D*d) else a_ (a_ (15*S3) e+a_ (90*S3) d) (c4 D)))<S3), ((c4 D:R)/30*((m*n:ℕ):R))<= (kf d e b_ D:R)/S3*((co m n h.ci h.ch h.cj h.ck D).card:R):=λ {d e b_ m n W} hm jq hN F i jC h G D I=>by
 set N:=m*n;have B:(0:R)<S3:=ko;have y:0< m:=by omega
 have L:0<e:=by
   have:1<=d:=i
   have:=sqrt_pos.mpr this;omega
 have k:0<c4 D:=dQ D;have l_:=(kt false D (N:=N)).1;have qd:(c4 D:R)<=((a_ (30*S3) d:ℕ):R)/S3*((c4 D:R)/30*(N:R)):=by
   have T:(30:R)/(N:R)<=(30:R)/(d:R):=
     y1 (by norm_num) (by exact_mod_cast i) (by exact_mod_cast F)
   have Z:(30:R)/(d:R)<=((a_ (30*S3) d:ℕ):R)/S3:=by
     rw[uP B]
     calc
       (30:R)/(d:R)*S3=((30*S3:ℕ):R)/(d:R):=by rw[cast_mul];push_cast;ring
       _<=_:=cJ i
   have jL:(c4 D:R)=((30:R)/(N:R))*((c4 D:R)/30*(N:R)):=by
     have Q:(N:R)≠0:=by exact_mod_cast (by omega:N≠0)
     field_simp[Q]
   have kC:(30:R)/(N:R)*((c4 D:R)/30*(N:R))<=
       ((a_ (30*S3) d:ℕ):R)/S3*((c4 D:R)/30*(N:R)):=
     y2 (T.trans Z) (by positivity)
   linarith
 have x:h.ci<=h.ch/\h.ch+2*m<=h.cj/\h.cj+2*m<=h.ck/\h.ck<=N:=by
   have:=h.dk;have:=h.eF;have:=h.eo;have:=h.ev;have:=h.en
   have:=h.eu;have:=h.eE;omega
 have q:(cf N h.cv D).card <=
     (co m n h.ci h.ch h.cj h.ck D).card +
       (if D=ue\/D=ug then 2 else m/2+3):=by
   have J:=h.dm D;rcases D with ⟨⟨⟩,⟨⟩⟩
   . simp only[co,cr,cG] at J ⊢;obtain ⟨w,u,h2⟩:=k6 y (by omega:h.ch<=h.cj - m) (by omega:m<=h.cj) (by omega:h.cj<=N);have K:=abs_le.mp (cw y (by omega:h.ch<=h.cj) (by omega:h.cj<=N));rw[w,uA u] at K;rw[uD (by decide)];dsimp only[N];omega
   . simp only[co,cr,cG] at J ⊢;have K:=abs_le.mp (cw y (zero_le h.ci) (by omega:h.ci<=N));simp only[true_or,↓reduceIte];dsimp only[N];omega
   . simp only[co,cr,cG] at J ⊢;obtain ⟨w,u,h2⟩:=k6 y (by omega:h.cj<=h.ck - m) (by omega:m<=h.ck) (by omega:h.ck<=N);have K:=abs_le.mp (cw y (by omega:h.cj<=h.ck) (by omega:h.ck<=N));rw[w,uA u] at K;rw[uD (by decide)];dsimp only[N];omega
   . simp only[co,cr,cG] at J ⊢;have K:=abs_le.mp (cw y x.2.2.2 le_rfl);simp only[or_true,↓reduceIte];dsimp only[N] at K ⊢;omega
 let U:=((co m n h.ci h.ch h.cj h.ck D).card:R);let A:=if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0;let j:=if D=ue\/D=ug then a_ (60*S3) (c4 D*d)
   else a_ (a_ (15*S3) e+a_ (90*S3) d) (c4 D)
 have s_:((cf N h.cv D).card:R) -
     (if D=ue\/D=ug then (2:R) else (m/2+3:ℕ))<=U:=by
   have:((cf N h.cv D).card:R)<=U +
       (if D=ue\/D=ug then (2:R) else (m/2+3:ℕ)):=by
     dsimp only[U];split_ifs at q ⊢ <;> exact_mod_cast q
   linarith
 have pW:(if D=ue\/D=ug then (2:R) else ((m/2+3:ℕ):R))<=
     (j:R)/S3*((c4 D:R)/30*(N:R)):=by
   have H:(d:R)<=(N:R):=(by exact_mod_cast F);by_cases hD:D=ue\/D=ug
   . dsimp only[j];rw[uC hD,uC hD];have E:(c4 D:R)≠0:=by exact_mod_cast k.ne'
     have v:(d:R)≠0:=(by exact_mod_cast i.ne');have K:(2:R)<=(60*S3:R)/((c4 D*d:ℕ):R)/S3*((c4 D:R)/30*(N:R)):=by
       rw[cast_mul,show (60*(S3:R))/((c4 D:R)*(d:R))/S3*((c4 D:R)/30*(N:R))=
           2*((N:R)/(d:R)) by field_simp[E,v,B.ne'];norm_num]
       linarith [(one_le_div (by exact_mod_cast i)).mpr H]
     have om:=cJ (a:=60*S3) (Nat.mul_pos k i);exact K.trans (y2 (y0 (by exact_mod_cast om) B.le) (by positivity))
   . dsimp only[j];rw[uD hD,uD hD];have sV:=ky jq F jC;have kF:((m/2:ℕ):R)<=(N:R)/(2*(e:R)):=by
       have:((m/2:ℕ):R)<=(m:R)/2:=by rw[uP (by norm_num)];exact_mod_cast uM m 2
       have:(m:R)/2<=(N:R)/(2*(e:R)):=by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith
       linarith
     have S:((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R)<=
         (a_ (a_ (15*S3) e+a_ (90*S3) d) (c4 D):R):=by
       refine (y0 ?_ (by positivity)).trans (cJ k);rw[cast_add];exact add_le_add (by simpa [cast_mul] using cJ (a:=15*S3) L)
         (by simpa [cast_mul] using cJ (a:=90*S3) i)
     have h3:(3:R)<=3*((N:R)/(d:R)):=(by linarith [(one_le_div (by exact_mod_cast i)).mpr H]);have h4:((m/2+3:ℕ):R)<=(((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)):=by
       have E:(c4 D:R)≠0:=(by exact_mod_cast k.ne');have v:(d:R)≠0:=by exact_mod_cast i.ne'
       have h5:(e:R)≠0:=(by exact_mod_cast L.ne');rw[show (((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R))=
           (N:R)/(2*(e:R))+3*((N:R)/(d:R)) by field_simp[E,v,h5,B.ne'];ring,cast_add]
       push_cast;linarith
     exact h4.trans (y2 (y0 S B.le) (by positivity))
 have ph:(if D=ud then (h.cv.card:R) else 0)<=
     (A:R)/S3*((c4 D:R)/30*(N:R)):=by
   by_cases hD:D=ud
   . dsimp only[A];rw[uC hD,uC hD,hD];have hw:=ku (b_:=b_) (N:=N);rw[← G,← h.ei] at hw;have Y:(15:R)/8*(((b_*S3)/10000:ℕ):R)<=(a_ (15*((b_*S3)/10000)) 8:R):=by
       have:=cJ (a:=15*((b_*S3)/10000)) (by norm_num:0<8);rw[cast_mul] at this;push_cast at this;linarith
     rw[show (c4 ud:R)=8 from rfl];rw[show (((b_*S3)/10000:ℕ):R)/S3*((N:R)/2)=(15/8*(((b_*S3)/10000:ℕ):R))/S3*(8/30*(N:R)) by ring] at hw;exact hw.trans (y2 (y0 Y B.le) (by positivity))
   . dsimp only[A];rw[uD hD,uD hD];simp
 have jV:((c4 D:R)/30*(N:R))-(c4 D:R) -
     (if D=ud then (h.cv.card:R) else 0)<=((cf N h.cv D).card:R):=by
   by_cases hD:D=ud
   . rw[hD,uC rfl];have P:h.cv⊆ce N false ud:=h.dI.trans (cX hN);have tY:((cf N h.cv ud).card:R)=((ce N false ud).card:R)-(h.cv.card:R):=by
       dsimp[cf];rw[uB P,cast_sub (uz P)]
     have:=(kt false ud (N:=N)).1;linarith
   . rw[uD hD,show cf N h.cv D=ce N false D by dsimp[cf];rw[uD hD]];linarith
 change ((c4 D:R)/30*(N:R))<=(kf d e b_ D:R)/S3*U;apply kr (by positivity) (cast_nonneg _) _ (by exact_mod_cast I);change (c4 D:R)/30*(N:R)*(1-((A+a_ (30*S3) d+j:ℕ):R)/S3)<=U;rw[cast_add,cast_add,show (c4 D:R)/30*(N:R)*(1-((A:R)+(a_ (30*S3) d:R)+(j:R))/S3)=
     (c4 D:R)/30*(N:R)-(A:R)/S3*((c4 D:R)/30*(N:R)) -
     (a_ (30*S3) d:R)/S3*((c4 D:R)/30*(N:R))-(j:R)/S3*((c4 D:R)/30*(N:R)) by ring]
 linarith
lemma gS {d N e:ℕ} {jc:uj} {M:y4} {S:uR} (i:d<=N) (h:0<d) (v:S⊆ce N jc M) {c:R} (j:0<=c) (u:(c4 M:R)/30*(N:R)<=(e:R)/S3*c) : ((S.filter (λ x=>7∣x)).card:R)<=(kg d e:R)/S3*c:=by
 have q:(0:R)<S3:=ko;have h7:=(abs_le.mp (cA N 7 (by norm_num) (by decide) jc M)).2;have jZ:((S.filter (λ x=>7∣x)).card:R)<=
     (((ce N jc M).filter (λ x=>7∣x)).card:R):=
   by exact_mod_cast uz (uG _ v)
 have h1:(c4 M:R)/30*(N:R)/((7:ℕ):R)<=((a_ e 7:ℕ):R)/S3*c:=by
   have k:=cJ (a:=e) (by norm_num:0<7)
   calc (c4 M:R)/30*(N:R)/((7:ℕ):R)<=((e:R)/S3*c)/7:=by norm_num at *;linarith
     _=((e:R)/7)/S3*c:=by ring
     _<=_:=y2 (y0 k q.le) j
 have h2:(c4 M:R)<=((a_ (30*e) d:ℕ):R)/S3*c:=
   k0 M h i j u
 dsimp[kg];rw[cast_add,add_div,add_mul];linarith
lemma gg {m n W:ℕ} (e:y5 m n W) (D:y4) : let a:=cr e.ci e.ch e.cj e.ck D
  let d:=cO e.eC e.eD e.eB e.eA D
  let bV:=cG (m*n) e.ci e.ch e.cj e.ck D
  let bU:=dW (m*n) e.ci e.ch e.cj e.ck m D
  a+m<=d/\d+m<=bU/\bU<=bV/\bV<=m*n:=by
 have h1:=e.dk;have h2:=e.fx;have h3:=e.fy;have h4:=e.eF;have h5:=e.eo;have h6:=e.ev;have h7:=e.en;have h8:=e.eu;have h9:=e.eE;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp[cr,cO,cG,dW] <;> omega
lemma gE {α:Type*} [DecidableEq α] (s:uh α) (p:α->Prop) [DecidablePred p] : (s.filter p).card+(s.filter (λ x=>¬ p x)).card=s.card:=by rw[← uA (disjoint_filter.mpr λ _ _ h c=>c h)];congr 1;ext x;by_cases h:p x <;> simp[h]
lemma iN {m n W:ℕ} (h:y5 m n W) (D:y4) : (cg m n (cr h.ci h.ch h.cj h.ck D) (cO h.eC h.eD h.eB h.eA D)).card = ((cf (m*n) h.cv D).filter (λ e=>7∣e)).card:=by
 set a:=cr h.ci h.ch h.cj h.ck D;set d:=cO h.eC h.eD h.eB h.eA D;set E:=cG (m*n) h.ci h.ch h.cj h.ck D;have hb:=gg h D;obtain ⟨y,x⟩:=k5 m n a d E (by omega) (by omega)
 classical
 let j:uT m n->ℕ:=λ v=>if i:v∈cu m n then (h.σ ⟨v,i⟩).val else 0
 have u:Set.InjOn j (cu m n):=λ v₁ B v₂ A w=>by
  have qm:v₁∈cu m n:=B;have ql:v₂∈cu m n:=A;change (if i:v₁∈cu m n then (h.σ ⟨v₁,i⟩).val else 0)=
   (if i:v₂∈cu m n then (h.σ ⟨v₂,i⟩).val else 0) at w
  rw[dif_pos qm,dif_pos ql] at w;have K:h.σ ⟨v₁,B⟩=h.σ ⟨v₂,A⟩:=Subtype.ext w;exact us uv (h.σ.injective K)
 have qZ:(cg m n a d).card<=((cf (m*n) h.cv D).filter (λ e=>7∣e)).card:=by have H:cg m n a d⊆cu m n:=λ _ i=>(ux.mp i).1;rw[← card_image_of_injOn (u.mono H)];refine uz λ e J=>?_;rcases mem_image.mp J with ⟨v,i,rfl⟩;rcases ux.mp i with ⟨k,F,G⟩;dsimp[j];rw[dif_pos k];exact h.fT D v k F G
 have pX:(cg m n d E).card<=((cf (m*n) h.cv D).filter (λ e=>¬ 7∣e)).card:=by have I:cg m n d E⊆cu m n:=λ _ i=>(ux.mp i).1;rw[← card_image_of_injOn (u.mono I)];refine uz λ e J=>?_;rcases mem_image.mp J with ⟨v,i,rfl⟩;rcases ux.mp i with ⟨k,F,G⟩;dsimp[j];rw[dif_pos k];exact h.eR D v k F G
 have sg:((cf (m*n) h.cv D).filter (λ e=>7∣e)).card +
   ((cf (m*n) h.cv D).filter (λ e=>¬ 7∣e)).card=(cf (m*n) h.cv D).card:=
  gE (cf (m*n) h.cv D) (λ e=>7∣e)
 have q:=h.dm D;rw[y,uA x] at q;omega
lemma gR {e d m n W y:ℕ} (J:m<=n) (u:e<=m*n) (i:0<e) (K:d=Nat.sqrt e) (k:y5 m n W) (D:y4) (h:ℕ) (lb:(c4 D:R)/30*((m*n:ℕ):R)<=(y:R)/S3*((co m n k.ci k.ch k.cj k.ck D).card:R)) {val:R} (sE:val<=(m:R)/2+((h:R)/30)) : val <= ((a_ (a_ (a_ (15*S3) d+a_ (h*S3) e) (c4 D)*y) S3:ℕ):R)/S3 * ((co m n k.ci k.ch k.cj k.ck D).card:R):=by
 set N:=m*n;set jj:=((co m n k.ci k.ch k.cj k.ck D).card:R);have E:(0:R)<S3:=ko;have I:0<=jj:=cast_nonneg _;have v:0<d:=by have:=sqrt_pos.mpr i;omega
 have j:0<c4 D:=dQ D;have w:(e:R)<=(N:R):=by exact_mod_cast u
 have sV:=ky J u K;have kF:(m:R)/2<=(N:R)/(2*(d:R)):=by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith
 have s4:(h:R)/30<=(h:R)/30*((N:R)/(e:R)):=
   le_mul_of_one_le_right (by positivity) ((one_le_div (by exact_mod_cast i)).mpr w)
 let A:=a_ (a_ (15*S3) d+a_ (h*S3) e) (c4 D);have qr:((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R)<=(A:R):=by
   refine (y0 ?_ (by positivity)).trans (cJ j);rw[cast_add];refine add_le_add ?_ ?_
   . simpa [cast_mul] using cJ (a:=15*S3) v
   . simpa [cast_mul] using cJ (a:=h*S3) i
 have G:val<=(((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)):=by
   have B:(c4 D:R)≠0:=(by exact_mod_cast j.ne');have x:(e:R)≠0:=by exact_mod_cast i.ne'
   have H:(d:R)≠0:=(by exact_mod_cast v.ne');rw[show (((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R))=
     (N:R)/(2*(d:R))+(h:R)/30*((N:R)/(e:R)) by field_simp[B,x,H,E.ne'];ring]
   linarith
 have q:val<=((A*y:ℕ):R)/S3/S3*jj:=calc val
   _<=_:=G
   _<=(A:R)/S3*((c4 D:R)/30*(N:R)):=by gcongr
   _<=(A:R)/S3*((y:R)/S3*jj):=by gcongr
   _=((A*y:ℕ):R)/S3/S3*jj:=by rw[cast_mul];ring
 have F:=cJ (a:=A*y) (by exact_mod_cast ko);exact q.trans (y2 (y0 F E.le) I)
lemma iu {d e m n W w:ℕ} (v:m<=n) (k:d<=m*n) (j:0<d) (q:e=Nat.sqrt d) (i:y5 m n W) (D:y4) (u:(c4 D:R)/30*((m*n:ℕ):R)<=(w:R)/S3*((co m n i.ci i.ch i.cj i.ck D).card:R)) (h:ℕ) (x:(h:R)<=(m:R)/2+2) : (h:R)<= ((a_ (a_ (a_ (15*S3) e+a_ (60*S3) d) (c4 D)*w) S3:ℕ):R)/S3 * ((co m n i.ci i.ch i.cj i.ck D).card:R):=
 gR v k j q i D 60 u (by norm_num;exact x)
lemma iM:∀ {j k m n W E:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (_B:j<=m*n) (_v:0<j) (np:k=Nat.sqrt j) (i:y5 m n W) (D:y4) (_K:(c4 D:R)/30*((m*n:ℕ):R)<=(E:R)/S3*((co m n i.ci i.ch i.cj i.ck D).card:R)), let a:=cr i.ci i.ch i.cj i.ck D
   let d:=cO i.eC i.eD i.eB i.eA D
   let bU:=dW (m*n) i.ci i.ch i.cj i.ck m D
   let U7:=cq m n a d
   let Un7:=cq m n (d+m) bU
   let f7D:=kg j E
   let jB:=a_ (a_ (a_ (15*S3) k+a_ (90*S3) j) (c4 D)*E) S3
   let jF:=a_ (a_ (a_ (15*S3) k+a_ (150*S3) j) (c4 D)*E) S3
   let u0:=S3-f7D-jB
   let u1:=(S3/7)-jF-a_ (30*E) j
   U7⊆co m n i.ci i.ch i.cj i.ck D /\
     Un7⊆co m n i.ci i.ch i.cj i.ck D /\
     Disjoint U7 Un7 /\
     ((u0:R)/S3*((co m n i.ci i.ch i.cj i.ck D).card:R)<=(Un7.card:R))/\
     ((u1:R)/S3*((co m n i.ci i.ch i.cj i.ck D).card:R)<=(U7.card:R)):=λ {j k m n W E} hm jq hN B v jC i D K=>by
 set a:=cr i.ci i.ch i.cj i.ck D;set d:=cO i.eC i.eD i.eB i.eA D;set bV:=cG (m*n) i.ci i.ch i.cj i.ck D;set bU:=dW (m*n) i.ci i.ch i.cj i.ck m D;have jx:(0:R)<S3:=ko;have J:0< m:=by omega
 have hb:=gg i D;dsimp only at hb;have w:co m n i.ci i.ch i.cj i.ck D=cq m n a bU:=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> rfl
 have oF:cq m n a d⊆co m n i.ci i.ch i.cj i.ck D:=by rw[w];intro u hu;rcases ux.mp hu with ⟨G,F,S⟩;exact ux.mpr ⟨G,F,by omega⟩
 have I:cq m n (d+m) bU⊆co m n i.ci i.ch i.cj i.ck D:=by rw[w];intro u hu;rcases ux.mp hu with ⟨G,F,S⟩;exact ux.mpr ⟨G,by omega,S⟩
 have Z:Disjoint (cq m n a d) (cq m n (d+m) bU):=
   uH.mpr λ u F S=>by have:=(ux.mp F).2;have:=(ux.mp S).2;omega
 have rV:=iN i D;set x:=((co m n i.ci i.ch i.cj i.ck D).card:R);set f7D:=kg j E;set jB:=a_ (a_ (a_ (15*S3) k+a_ (90*S3) j) (c4 D)*E) S3;set jF:=a_ (a_ (a_ (15*S3) k+a_ (150*S3) j) (c4 D)*E) S3;have y:((S3-f7D-jB:ℕ):R)/S3*x<=((cq m n (d+m) bU).card:R):=by
   by_cases jZ:S3<=f7D+jB
   . rw[show S3-f7D-jB=0 by omega,cast_zero,zero_div,zero_mul];exact cast_nonneg _
   . rw[cast_sub (by omega),cast_sub (by omega)];obtain ⟨H,m9⟩:=k4 m n a d (d+m) (by omega) (by omega);obtain ⟨hU_sp',T⟩:=k4 m n a (d+m) bU (by omega) (by omega);rw[H] at T;have rc:(co m n i.ci i.ch i.cj i.ck D).card =
         (cq m n a d).card+(cq m n d (d+m)).card+(cq m n (d+m) bU).card:=by
       rw[w,hU_sp',H,uA T,uA m9]
     have P:(cq m n a d).card<=(cg m n a d).card+2:=by have:=abs_le.mp (cw J (by omega:a<=d) (by omega:d<=m*n));omega
     have Q:(cq m n d (d+m)).card<=m/2+1:=by have h:=dn J (by omega:d<=d+m) (by omega:d+m<=m*n);rwa[Nat.add_sub_cancel_left] at h
     have q:cf (m*n) i.cv D⊆ce (m*n) false D:=by dsimp[cf];split_ifs <;> [exact uE;exact λ _ h=>h]
     have qL:=gS B v q (cast_nonneg _) K;have o9:=gR jq B v jC i D 90 K (val:=(m/2+3:ℕ)) (by
       have kF:((m/2:ℕ):R)<=(m:R)/2:=(by rw[uP (by norm_num)];exact_mod_cast uM m 2);rw[cast_add];push_cast;linarith)
     have pS:((cq m n (d+m) bU).card:R)=x-((cq m n a d).card:R)-((cq m n d (d+m)).card:R):=by
       rw[show (cq m n (d+m) bU).card=(co m n i.ci i.ch i.cj i.ck D).card -
         ((cq m n a d).card+(cq m n d (d+m)).card) by omega,cast_sub (by omega),cast_add];ring
     have F:((cq m n a d).card:R)<=((cg m n a d).card:R)+2:=(by exact_mod_cast P);have S:((cq m n d (d+m)).card:R)<=((m/2:ℕ):R)+1:=by exact_mod_cast Q
     have qY:((cg m n a d).card:R)=(((cf (m*n) i.cv D).filter (λ e=>7∣e)).card:R):=by exact_mod_cast rV
     have qS:((m/2:ℕ):R)+3<=(jB:R)/S3*x:=(by simpa [cast_add] using o9);have kC:((S3:R)-f7D-jB)/S3*x=x-((f7D:R)/S3*x+(jB:R)/S3*x):=by field_simp[jx.ne'];ring
     linarith
 have A:(((S3/7)-jF-a_ (30*E) j:ℕ):R)/S3*x<=((cq m n a d).card:R):=by
   by_cases jZ:S3/7<=jF+a_ (30*E) j
   . rw[show (S3/7)-jF-a_ (30*E) j=0 by omega,cast_zero,zero_div,zero_mul];exact cast_nonneg _
   . rw[cast_sub (by omega),cast_sub (by omega)];have L:(cg m n a d).card<=(cq m n a d).card+2:=by
       have:=abs_le.mp (cw J (by omega:a<=d) (by omega:d<=m*n));omega
     have h6:(cf (m*n) i.cv D).filter (λ e=>7∣e)=(ce (m*n) false D).filter (λ e=>7∣e):=by
       ext e;simp only[ux];constructor
       . rintro ⟨he,hd⟩;dsimp[cf] at he;split_ifs at he <;> [exact ⟨(uy.mp he).1,hd⟩;exact ⟨he,hd⟩]
       . rintro ⟨he,hd⟩;dsimp[cf];split_ifs
         . exact ⟨uy.mpr ⟨he,λ hs=>dj hN (i.dI hs) hd⟩,hd⟩
         . exact ⟨he,hd⟩
     have pt:=(abs_le.mp (cA (m*n) 7 (by norm_num) (by decide) false D)).1;have sf:x<=(c4 D:R)/30*((m*n:ℕ):R)+(c4 D:R)+2:=by
       have U:cq m n a bU⊆cq m n a bV:=λ u hu=>by rcases ux.mp hu with ⟨G,F,S⟩;exact ux.mpr ⟨G,F,by omega⟩
       have F:(co m n i.ci i.ch i.cj i.ck D).card<=(cq m n a bV).card:=w ▸ uz U;have S:=abs_le.mp (cw J (by omega:a<=bV) (by omega:bV<=m*n));have h3:=i.dm D;have q:cf (m*n) i.cv D⊆ce (m*n) false D:=by dsimp[cf];split_ifs <;> [exact uE;exact λ _ h=>h]
       have h4:(cf (m*n) i.cv D).card<=(ce (m*n) false D).card:=uz q;have h5:=(kt false D (N:=m*n)).2;have Y:(co m n i.ci i.ch i.cj i.ck D).card<=(ce (m*n) false D).card+2:=by dsimp only[a,bV] at F S;omega
       have:x<=((ce (m*n) false D).card:R)+2:=by dsimp only[x];exact_mod_cast Y
       linarith
     have rS:(c4 D:R)<=8:=(by exact_mod_cast e3 D);have rQ:=gR jq B v jC i D 150 K (val:=5) (by
       have:(0:R)<=(m:R)/2:=by positivity
       push_cast;linarith)
     have qd:(c4 D:R)<=((a_ (30*E) j:ℕ):R)/S3*x:=k0 D v B (cast_nonneg _) K;have h7:((S3/7:ℕ):R)/S3<=1/7:=by have F:((S3/7:ℕ):R)<=(S3:R)/7:=(by rw[uP (by norm_num)];exact_mod_cast uM S3 7);exact (y0 F jx.le).trans_eq (by field_simp[jx.ne'])
     have rW:((cg m n a d).card:R)-2<=((cq m n a d).card:R):=by
       have:((cg m n a d).card:R)<=((cq m n a d).card:R)+2:=by exact_mod_cast L
       linarith
     have qY:((cg m n a d).card:R)=(((ce (m*n) false D).filter (λ e=>7∣e)).card:R):=by rw[← h6];exact_mod_cast rV
     have tl:((7:ℕ):R)=7:=(by norm_num);rw[tl] at pt;have t3:=y2 h7 (cast_nonneg (co m n i.ci i.ch i.cj i.ck D).card);have sZ:((((S3/7:ℕ):R)-jF-a_ (30*E) j)/S3)*x =
         ((S3/7:ℕ):R)/S3*x-((jF:R)/S3*x+(a_ (30*E) j:R)/S3*x):=by ring
     linarith
 exact ⟨oF,I,Z,y,A⟩
def eI (m n ci ch cj ck:ℕ) (D:y4):uh (uT m n):=
 cg m n (cr ci ch cj ck D) (cG (m*n) ci ch cj ck D)
def e1 (m n cj ck:ℕ) (D:y4):uh (uT m n):=
 if D=uf then cg m n (cj - m) cj
 else if D=ug then cg m n (ck - m) ck
 else ∅
def e4 (m n ci ch:ℕ) (D:y4):uh (uT m n):=
 if D=ue then cg m n ci (ci+m)
 else if D=ud then cg m n (ch - m) ch
 else ∅
lemma gd (x:ℕ):0<=dt x:=by dsimp[dt];exact sum_nonneg λ q _=>by split_ifs <;> positivity
open Classical in
lemma it {q u N m n W Y ki k A:ℕ} (jC:u=Nat.sqrt q) (L:0<q) (P:q<=N) (hN:25000<=N) (J:N=m*n) (d:y5 m n W) (D:y4) (lb:(c4 D:R)/30*(N:R)<=(Y:R)/S3*((co m n d.ci d.ch d.cj d.ck D).card:R)) (Q:dp[ki]?=some k) (G:(kh q u true D Y)[ki]?=some A) : ∑ v∈eI m n d.ci d.ch d.cj d.ck D, (if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k <= (A:R)/cC*((co m n d.ci d.ch d.cj d.ck D).card:R):=by
 subst J;have E:=(kq?_mem Q).1;have F:A=dw dD q u true D Y k:=by
   dsimp[kh] at G;rw[getElem?_map,Q] at G;cases G;rfl
 rw[F];let i:uT m n->ℕ:=λ v=>if hv:v∈cu m n then (d.σ ⟨v,hv⟩).val else 0;have T:Set.InjOn i (eI m n d.ci d.ch d.cj d.ck D):=λ v₁ jM v₂ mH I=>by have h1:=(ux.mp jM).1;have h2:=(ux.mp mH).1;dsimp[i] at I;rw[dif_pos h1,dif_pos h2] at I;exact us uv (d.σ.injective (Subtype.ext I))
 have x:(eI m n d.ci d.ch d.cj d.ck D).image i⊆ce (m*n) false D:=by
   intro e he;rcases mem_image.mp he with ⟨v,hv,rfl⟩;have j:=(ux.mp hv).1;dsimp[i];rw[dif_pos j];have m5:=(d.σ ⟨v,j⟩).2;have sN:(d.σ ⟨v,j⟩).val∈cD (m*n):=m5;have K:=cV.mp sN;have H:cW (d.σ ⟨v,j⟩).val=D:=by
     have hb:=gg d D;have U:=(ux.mp hv).2;dsimp[eI,cg] at hv;have S:(cO d.eC d.eD d.eB d.eA D<=cs v/\cs v<cG (m*n) d.ci d.ch d.cj d.ck D) \/
         (cr d.ci d.ch d.cj d.ck D<=cs v/\cs v<cO d.eC d.eD d.eB d.eA D):=by
       by_cases jD:cs v<cO d.eC d.eD d.eB d.eA D
       . exact ur ⟨U.1,jD⟩
       . exact uq ⟨le_of_not_lt jD,U.2⟩
     have w:(d.σ ⟨v,j⟩).val∈cf (m*n) d.cv D:=by
       rcases S with ⟨Z,hR⟩|⟨Z,hR⟩
       . exact (ux.mp (d.eR D v j Z hR)).1
       . exact (ux.mp (d.fT D v j Z hR)).1
     dsimp[cf] at w;split_ifs at w
     . exact ((ux.mp (uy.mp w).1).2 |> λ h =>
         by simp only[uo,uI] at h;exact h.2)
     . exact ((ux.mp w).2 |> λ h =>
         by simp only[uo,uI] at h;exact h.2)
   refine ux.mpr ⟨mem_Icc.mpr ⟨K.1,K.2.1⟩,?_⟩;simp[K.2.2,H]
 have B:∑ v∈eI m n d.ci d.ch d.cj d.ck D,
     (if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k =
     ∑ v∈eI m n d.ci d.ch d.cj d.ck D,(dt (i v))^k:=
   sum_congr rfl λ v hv=>by have j:v∈cu m n:=(ux.mp hv).1;dsimp[i];rw[dif_pos j,dif_pos j]
 have y:∑ v∈eI m n d.ci d.ch d.cj d.ck D,(dt (i v))^k =
     ∑ e∈(eI m n d.ci d.ch d.cj d.ck D).image i,(dt e)^k:=
   (sum_image (f:=λ e=>(dt e)^k) (g:=i) T).symm
 have h1:∑ e∈(eI m n d.ci d.ch d.cj d.ck D).image i,(dt e)^k <=
     (dw dD q u true D Y k:R)/cC *
       ((co m n d.ci d.ch d.cj d.ck D).card:R):=
   d_ jC L P hN (jc:=false) (M:=D) x E lb
 rw[B,y];exact h1
open Classical in
lemma gD {M:y4} {N r:ℕ} {jj:R} (hN:0<N) (c:0<=jj) (d:(c4 M:R)/30*(N:R)<=(r:R)/S3*jj):0<jj:=by
 have:(0:R)<(c4 M:R)/30*N:=by have:=dQ M;positivity
 by_contra jZ;push Not at jZ;rw[le_antisymm jZ c,mul_zero] at d;linarith
lemma iL {M:y4} {N r:ℕ} {jj:R} (hN:0<N) (c:(c4 M:R)/30*(N:R)<=(r:R)/S3*jj):(0:R)<r:=by
 have:(0:R)<(c4 M:R)/30*N:=by have:=dQ M;positivity
 by_contra jZ;push Not at jZ;rw[le_antisymm jZ (cast_nonneg _),zero_div,zero_mul] at c;linarith
lemma iK:∀ {i j b_ m n W rU ki k lJ:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (_S:i<=m*n) (_L:0< i) (np:j=Nat.sqrt i) (d:y5 m n W) (tH:W=(b_*((m*n)/2))/10000) (D:y4) (_v1:D=uf\/D=ug) (tw:(c4 D:R)/30*((m*n:ℕ):R)<=(rU:R)/S3*((co m n d.ci d.ch d.cj d.ck D).card:R)) (_F:kg i (ke i b_ (if D=uf then ud else uf))<S3) (tF:(let jh:=if D=uf then ud else uf;
     (if jh=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) i)<S3)
   (tG:dp[ki]?=some k)
   (tA:(let jh:=if D=uf then ud else uf;
     let js:=ke i b_ jh;let jk:=kg i js;let mD:=kh i j true jh js;let ji:=a_ (a_ (a_ (15*S3) j+a_ (60*S3) i) (c4 D)*rU) S3;let lfac:=a_ (ji*S3) (S3-jk);
     zipWith (λ ex el=>ex+a_ (lfac*el) S3) (kh i j true D rU) mD)[ki]?=some lJ),
  ∑ v∈eI m n d.ci d.ch d.cj d.ck D∪e1 m n d.cj d.ck D,
     (if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k <=
     (lJ:R)/cC*((co m n d.ci d.ch d.cj d.ck D).card:R):=λ {i j b_ m n W rU ki k lJ} hm jq hN S L jC d ot D v1 lb F h7 h3 hew=>by
 set N:=m*n;set jh:y4:=if D=uf then ud else uf;set js:=ke i b_ jh;set jk:=kg i js;set ji:=a_ (a_ (a_ (15*S3) j+a_ (60*S3) i) (c4 D)*rU) S3;set lfac:=a_ (ji*S3) (S3-jk);have v2:=(kq?_mem h3).1;have U:(0:R)<S3:=ko;have v9:(0:R)<cC:=by norm_num[cC]
 have mK:0< m:=(by omega);have qG:ki<dp.length:=by
   by_contra ok;rw[List.getElem?_eq_none (le_of_not_lt ok)] at h3;cases h3
 have J:(kh i j true D rU)[ki]?=some (dw dD i j true D rU k):=by dsimp[kh];rw[getElem?_map,h3];rfl
 have Y:(kh i j true jh js)[ki]?=some (dw dD i j true jh js k):=by dsimp[kh];rw[getElem?_map,h3];rfl
 set ex0:=dw dD i j true D rU k;set B:=dw dD i j true jh js k;have jW:lJ=ex0+a_ (lfac*B) S3:=by
   dsimp only at hew;rw[List.getElem?_zipWith,J,Y] at hew;cases hew;rfl
 have h9:Disjoint (eI m n d.ci d.ch d.cj d.ck D) (e1 m n d.cj d.ck D):=by
   refine uH.mpr λ v h1 h2=>?_;have oo:=(ux.mp h1).2;rcases v1 with rfl|rfl
   . dsimp[e1] at h2;have nD:=(ux.mp h2).2;dsimp[eI,cr] at oo;omega
   . dsimp[e1] at h2;have nD:=(ux.mp h2).2;dsimp[eI,cr] at oo;omega
 rw[sum_union h9,jW,cast_add,add_div,add_mul];have v5:=it jC L S hN rfl d D lb h3 J;refine add_le_add v5 ?_;let K:uT m n->ℕ:=λ v=>if hv:v∈cu m n then (d.σ ⟨v,hv⟩).val else 0;set jj:=((co m n d.ci d.ch d.cj d.ck D).card:R);set I:=((cf N d.cv jh).card:R);let w:=(cf N d.cv jh).filter (λ e=>¬ 7∣e);have u:cf N d.cv jh⊆ce N false jh:=by dsimp[cf];split_ifs <;> [exact uE;exact λ _ h=>h]
 have v6:=kx hN S L d.dI (d.ei.trans ot) jh h7;have qL:=gS S L u (cast_nonneg _) v6;have T:(w.card:R)>=((S3-jk:ℕ):R)/S3*I:=by
   have qo:=gE (cf N d.cv jh) (λ e=>7∣e);have h1:w.card=(cf N d.cv jh).card-((cf N d.cv jh).filter (λ e=>7∣e)).card:=by dsimp only[w];omega
   rw[h1,cast_sub (card_filter_le _ _),cast_sub F.le];rw[show ((S3:R)-jk)/S3*I=I-jk/S3*I by rw[sub_div,div_self U.ne',sub_mul,one_mul]];linarith
 have H:(0:R)<I:=gD (by omega:0<N) (cast_nonneg _) v6;have h6:(0:R)<w.card:=lt_of_lt_of_le (mul_pos (div_pos (by exact_mod_cast Nat.sub_pos_of_lt F) U) H) T;have h5:∑ e∈w,(dt e)^k<=(B:R)/cC*I:=
   d_ jC L S hN ((uF _ _).trans u) v2 v6
 have E:∀ {Rs:uR},Rs⊆w->Rs.card=(e1 m n d.cj d.ck D).card ->
     (∀ r∈Rs,∀ e∈w \ Rs,dt r<=dt e)->
     (∀ v,(hv:v∈cu m n)->v∈e1 m n d.cj d.ck D->(d.σ ⟨v,hv⟩).val∈Rs)->
     ∑ v∈e1 m n d.cj d.ck D,(if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k <=
       ((a_ (lfac*B) S3:ℕ):R)/cC*jj:=λ {Rs} A q y ln=>by
   have G:∀ {v},v∈e1 m n d.cj d.ck D->v∈cu m n:=λ {v} hv=>by rcases v1 with rfl|rfl <;> dsimp[e1] at hv <;> exact (ux.mp hv).1
   have oZ:Set.InjOn K (e1 m n d.cj d.ck D):=λ v₁ jM v₂ mH v8=>by dsimp[K] at v8;rw[dif_pos (G jM),dif_pos (G mH)] at v8;exact us uv (d.σ.injective (Subtype.ext v8))
   have o3:(e1 m n d.cj d.ck D).image K⊆Rs:=λ e he=>by rcases mem_image.mp he with ⟨v,hv,rfl⟩;dsimp[K];rw[dif_pos (G hv)];exact ln v (G hv) hv
   have v4:∑ v∈e1 m n d.cj d.ck D,(if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k<=∑ r∈Rs,(dt r)^k:=by
     have tq:∑ v∈e1 m n d.cj d.ck D,(if hv:v∈cu m n then dt (d.σ ⟨v,hv⟩).val else 0)^k =
         ∑ v∈e1 m n d.cj d.ck D,(dt (K v))^k:=
       sum_congr rfl λ v hv=>by simp only[K,dif_pos (G hv)]
     rw[tq,(sum_image (f:=λ e=>(dt e)^k) (g:=K) oZ).symm];exact sum_le_sum_of_subset_of_nonneg o3 (λ r _ _=>pow_nonneg (gd r) k)
   let g:R->R:=λ x=>(max 0 x)^k
   have Z:=eQ A dt y g (λ _ _ h=>pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 h) k)
   simp only[g,max_eq_right (gd _)] at Z;have Q:(Rs.card:R)<=(ji:R)/S3*jj:=by
     have v7:(e1 m n d.cj d.ck D).card<=m/2+1:=by
       have:=d.eF;have:=d.eo;have:=d.ev;have:=d.en;have:=d.eu;have:=d.eE;rcases v1 with rfl|rfl <;> dsimp[e1]
       . have h:=cB (n:=n) mK (by omega:d.cj - m<=d.cj) (by omega);rwa[Nat.sub_sub_self (by omega)] at h
       . have h:=cB (n:=n) mK (by omega:d.ck - m<=d.ck) (by omega);rwa[Nat.sub_sub_self (by omega)] at h
     have kF:((m/2:ℕ):R)<=(m:R)/2:=(by rw[uP (by norm_num)];exact_mod_cast uM m 2);have h1:(Rs.card:R)<=((m/2:ℕ):R)+1:=by exact_mod_cast q.trans_le v7
     exact iu jq S L jC d D lb Rs.card (by linarith)
   have h8:∑ r∈Rs,(dt r)^k<=(Rs.card:R)/(w.card:R)*∑ e∈w,(dt e)^k:=by rw[div_mul_eq_mul_div,uP h6,mul_comm];exact Z
   have v3:(ji:R)/S3/(((S3-jk:ℕ):R)/S3)<=(lfac:R)/S3:=by
     have oH:((S3-jk:ℕ):R)≠0:=(by exact_mod_cast (by omega:S3-jk≠0));rw[show (ji:R)/S3/(((S3-jk:ℕ):R)/S3)=(((ji*S3:ℕ):R)/((S3-jk:ℕ):R))/S3 by
       rw[cast_mul];field_simp[U.ne',oH]]
     exact y0 (cJ (Nat.sub_pos_of_lt F)) U.le
   have mL:(Rs.card:R)*∑ e∈w,(dt e)^k<=((ji:R)/S3*jj)*((B:R)/cC*I):=
     mul_le_mul Q h5 (sum_nonneg λ _ _=>pow_nonneg (gd _) _)
       (mul_nonneg (div_nonneg (cast_nonneg _) U.le) (cast_nonneg _))
   have h4:0<((S3-jk:ℕ):R)/S3*I:=mul_pos (div_pos (by exact_mod_cast Nat.sub_pos_of_lt F) U) H;have j9:0<=((ji:R)/S3*jj)*((B:R)/cC*I):=
     mul_nonneg (mul_nonneg (div_nonneg (cast_nonneg _) U.le) (cast_nonneg _))
       (mul_nonneg (div_nonneg (cast_nonneg _) v9.le) (cast_nonneg _))
   have kY:(Rs.card:R)/(w.card:R)*∑ e∈w,(dt e)^k<=((lfac:R)/S3)*((B:R)/cC*jj):=calc
     _=(Rs.card:R)*(∑ e∈w,(dt e)^k)/(w.card:R):=by ring
     _<=((ji:R)/S3*jj)*((B:R)/cC*I)/(((S3-jk:ℕ):R)/S3*I):=
         div_le_div₀ j9 mL h4 T
     _=((ji:R)/S3/(((S3-jk:ℕ):R)/S3))*((B:R)/cC*jj):=by field_simp[H.ne']
     _<=((lfac:R)/S3)*((B:R)/cC*jj):=
         y2 v3 (mul_nonneg (div_nonneg (cast_nonneg _) v9.le) (cast_nonneg _))
   have kQ:((lfac:R)/S3)*((B:R)/cC*jj)<=((a_ (lfac*B) S3:ℕ):R)/cC*jj:=by rw[show ((lfac:R)/S3)*((B:R)/cC*jj)=(((lfac*B:ℕ):R)/S3)/cC*jj by rw[cast_mul];ring];exact y2 (y0 (cJ (by exact_mod_cast ko)) v9.le) (cast_nonneg _)
   exact v4.trans (h8.trans (kY.trans kQ))
 rcases v1 with rfl|rfl
 . obtain ⟨R,A,q,y,P⟩:=d.gy;exact E A (by rw[q];dsimp[e1]) y (λ v hv hm=>P v hv (ux.mp hm).2.1 (ux.mp hm).2.2)
 . obtain ⟨R,A,q,y,P⟩:=d.gx;exact E A (by rw[q];dsimp[e1]) y (λ v hv hm=>P v hv (ux.mp hm).2.1 (ux.mp hm).2.2)
def fA:ℕ->ℕ->uS->uj
|0,_,_=>true
|f+1,p,[]=>([2,3,5,7,11,13,17,19,23,29,31].any (λ d=>decide (d<p) && (p%d == 0))) && fA f (p+1) []
|f+1,p,q :: qs=>if p == q then fA f (p+1) qs else ([2,3,5,7,11,13,17,19,23,29,31].any (λ d=>decide (d<p) && (p%d == 0))) && fA f (p+1) (q :: qs)
lemma e7 {p:ℕ} (jo:um p) (hc:([2,3,5,7,11,13,17,19,23,29,31].any (λ d=>decide (d<p) && (p%d == 0)))=true):False:=by
 rcases List.any_eq_true.mp hc with ⟨d,hd,hcond⟩;simp only[uo,uJ,uI] at hcond;have nC:2<=d:=by simp only[List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
 rcases jo.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hcond.2) with h|h <;> omega
lemma ey:∀ f p qs,fA f p qs=true->∀ x,p<=x->x<p+f->um x->x∈qs
|0,_,_,_,_,h1,h2,_=>by omega
|f+1,p,[],h,x,h1,h2,jo=>by
 dsimp only[fA] at h;rcases Bool.and_eq_true_iff.mp h with ⟨hc,hr⟩
 by_cases ow:x=p
 . exact False.elim (e7 (ow ▸ jo) hc)
 . exact ey f (p+1) [] hr x (by omega) (by omega) jo
|f+1,p,q :: qs,h,x,h1,h2,jo=>by
 dsimp only[fA] at h;split_ifs at h with qt
 . have nN:p=q:=uI.mp qt
   by_cases ow:x=p
   . exact ow ▸ nN ▸ List.mem_cons_self
   . exact List.mem_cons_of_mem q (ey f (p+1) qs h x (by omega) (by omega) jo)
 . rcases Bool.and_eq_true_iff.mp h with ⟨hc,hr⟩
   by_cases ow:x=p
   . exact False.elim (e7 (ow ▸ jo) hc)
   . exact ey f (p+1) (q :: qs) hr x (by omega) (by omega) jo
lemma iJ:fA 998 11 cy=true:=by decide +kernel
lemma iI {p:ℕ} (i:um p) (jW:11<=p) : p∈cy.toFinset\/1009<=p:=by
 by_cases sl:p<=1008
 . exact uq (List.mem_toFinset.mpr (ey 998 11 cy iJ p jW (by omega) i))
 . exact ur (by omega)
lemma ir {p:ℕ} (d:um p) (jW:11<=p):ul p 30:=by
 refine d.coprime_iff_not_dvd.mpr λ e=>?_;have c:p∣2*(3*5):=e;rcases d.dvd_mul.mp c with h2|sk
 . exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
 . rcases d.dvd_mul.mp sk with h3|h5
   . exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
   . exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
def fs (d c h e:ℕ):R:=
 ((a_ ((c-1)*e) 1009:ℕ):R)/S3 +
  ((h+c-1:ℕ):R)*((a_ (30*e) d:ℕ):R)/S3
lemma gQ (d c h e:ℕ) : ((4*(a_ ((c-1)*e) 1009+(h+c-1)*a_ (30*e) d):ℕ):R)/S3 = 4*fs d c h e:=by dsimp[fs];rw[cast_mul,Nat.cast_ofNat,cast_add,cast_mul];ring
lemma iq (e c h i:ℕ):0<=fs e c h i:=by
 have d:(0:R)<=S3:=ko.le;dsimp[fs];exact add_nonneg (div_nonneg (cast_nonneg _) d)
  (div_nonneg (mul_nonneg (cast_nonneg _) (cast_nonneg _)) d)
lemma ip:∀ {j N Q i rq k:ℕ} (ro:0<j) (su:j<=N) (tK:N<=Q) (_D:Q<1009^i) (pD:Q<(cy.take (rq+1)).prod) {jc:uj} {M jw:y4} {S:uR} (t9:S⊆ce N jc M) (_F:!(M.1 && jw.1) && !(M.2 && jw.2)=true) {x:ℕ} (tu:1<=x) (tt:x<=N) (_Z:x%2=(if jc then 0 else 1)) (_G:cW x=jw) (tF:¬ 7∣x\/∀ y∈S,¬ 7∣y) {d:R} (tC:0<=d) (tx:(c4 M:R)/30*(N:R)<=(k:R)/S3*d), ((S.filter (λ y=>¬ ul y x)).card:R)<= ((k:R)/S3*dt x+fs j i rq k)*d:=λ {j N Q i rq k} jE kE kY D lW {jc} {M jw} {S} hS F {x} kP oi Z G h7 {d} pY kU=>by
 have jx:(0:R)<S3:=ko;obtain ⟨h9,u⟩:∃ s:uR,s=cy.toFinset:=⟨cy.toFinset,rfl⟩;let e:=h9.filter (λ q=>q∣x);let c:=x.primeFactors.filter (λ p=>1009<=p)
 have L:S.filter (λ y=>¬ ul y x) ⊆
     (e.biUnion (λ q=>S.filter (λ y=>q∣y))) ∪
     (c.biUnion (λ p=>S.filter (λ y=>p∣y))):=by
   intro y hy;have h4:=(ux.mp hy).1;have j5:=(ux.mp hy).2;have sB:=ux.mp (hS h4);have A:y%2=(if jc then 1 else 0)/\cW y=M:=by have h:=sB.2;simp only[uo,uI] at h;exact ⟨h.1,h.2⟩
   have Y:Nat.gcd y x≠1:=λ h=>j5 h
   let p:=(Nat.gcd y x).minFac;have B:um p:=Nat.minFac_prime Y;have rC:p∣Nat.gcd y x:=Nat.minFac_dvd _;have v:p∣y:=rC.trans (Nat.gcd_dvd_left y x);have w:p∣x:=rC.trans (Nat.gcd_dvd_right y x);have mJ:p≠2:=λ h2=>by
     rw[h2] at v w
     have:=Nat.mod_eq_zero_of_dvd v;have:=Nat.mod_eq_zero_of_dvd w;have sA:=A.1;cases jc <;> simp only[↓reduceIte,up] at sA Z <;> omega
   have sP:p≠3:=λ h3=>by
     rw[h3] at v w;have qP:y%3=0:=Nat.mod_eq_zero_of_dvd v;have qQ:x%3=0:=Nat.mod_eq_zero_of_dvd w;have oW:M.1=true:=by rw[← A.2];simp[cW,qP]
     have kF:jw.1=true:=(by rw[← G];simp[cW,qQ]);simp[oW,kF] at F
   have rF:p≠5:=λ h5=>by
     rw[h5] at v w;have qN:y%5=0:=Nat.mod_eq_zero_of_dvd v;have qO:x%5=0:=Nat.mod_eq_zero_of_dvd w;have oW:M.2=true:=by rw[← A.2];simp[cW,qN]
     have kF:jw.2=true:=(by rw[← G];simp[cW,qO]);simp[oW,kF] at F
   have sO:p≠7:=λ tk=>by
     rw[tk] at v w;rcases h7 with hnx|hny
     . exact hnx w
     . exact hny y h4 v
   have qv:11<=p:=by
     by_contra jD;have:=B.two_le;rcases (show p=2\/p=3\/p=5\/p=7\/p=4\/p=6\/p=8\/p=9\/p=10 by omega) with
       h|h|h|h|h|h|h|h|h <;>
       first |exact mJ h|exact sP h|exact rF h|exact sO h|exact absurd (h ▸ B) (by decide)
   have h8:x≠0:=by omega
   match iI B qv with
  |Or.inl hqs =>
     refine mem_union_left _ (mem_biUnion.mpr ⟨p,?_,ux.mpr ⟨h4,v⟩⟩);exact ux.mpr ⟨u.symm ▸ hqs,w⟩
  |Or.inr htail =>
     refine mem_union_right _ (mem_biUnion.mpr ⟨p,?_,ux.mpr ⟨h4,v⟩⟩);exact ux.mpr ⟨Nat.mem_primeFactors.mpr ⟨B,w,h8⟩,htail⟩
 have H:((S.filter (λ y=>¬ ul y x)).card:R)<=
     (∑ q∈e,((S.filter (λ y=>q∣y)).card:R))+
     (∑ p∈c,((S.filter (λ y=>p∣y)).card:R)):=by
   have h1:=(uz L).trans (card_union_le _ _);have h2:=card_biUnion_le (s:=e) (t:=λ q=>S.filter (λ y=>q∣y));have h3:=card_biUnion_le (s:=c) (t:=λ p=>S.filter (λ y=>p∣y));exact_mod_cast h1.trans (add_le_add h2 h3)
 have pv:=k0 M jE kE pY kU;have I:∀ {p:ℕ},11<=p->um p ->
     ((S.filter (λ y=>p∣y)).card:R)<=(c4 M:R)/30*(N:R)/(p:R)+((a_ (30*k) j:ℕ):R)/S3*d:=λ {p} jW jo=>by
   have l_:=(abs_le.mp (cA N p (by omega) (ir jo jW) jc M)).2;have hf:((S.filter (λ y=>p∣y)).card:R)<=(((ce N jc M).filter (λ y=>p∣y)).card:R):=by exact_mod_cast uz (uG _ hS)
   linarith
 have P:∑ q∈e,((S.filter (λ y=>q∣y)).card:R)<=
     (k:R)/S3*dt x*d+(e.card:R)*((a_ (30*k) j:ℕ):R)/S3*d:=by
   have W:∀ q∈e,((S.filter (λ y=>q∣y)).card:R)<=
       ((k:R)/S3*d)/(q:R)+((a_ (30*k) j:ℕ):R)/S3*d:=λ q hq=>by
     have rA:=cE q (List.mem_toFinset.mp (u ▸ (ux.mp hq).1));have ny:(0:R)<q:=by exact_mod_cast (by omega:0<q)
     linarith [I rA.2.1 rA.1,show (c4 M:R)/30*(N:R)/(q:R)<=((k:R)/S3*d)/(q:R) by gcongr]
   have T:=uO W;rw[sum_add_distrib,sum_const,uQ] at T;have h6:∑ q∈e,(1:R)/(q:R)=dt x:=by dsimp[dt,e];rw[sum_filter,← u]
   have oD:∑ q∈e,((k:R)/S3*d)/(q:R)=((k:R)/S3*d)*dt x:=by rw[← h6,mul_sum];exact sum_congr rfl λ _ _=>by ring
   rw[oD] at T;linarith [show ((k:R)/S3*d)*dt x=(k:R)/S3*dt x*d by ring,
     show (e.card:R)*(((a_ (30*k) j:ℕ):R)/S3*d)=
       (e.card:R)*((a_ (30*k) j:ℕ):R)/S3*d by ring]
 have E:∑ p∈c,((S.filter (λ y=>p∣y)).card:R)<=
     ((c.card:R)*((k:R)/1009/S3)+
       (c.card:R)*((a_ (30*k) j:ℕ):R)/S3)*d:=by
   have W:∀ p∈c,((S.filter (λ y=>p∣y)).card:R)<=
       ((k:R)/1009/S3+((a_ (30*k) j:ℕ):R)/S3)*d:=λ p hp=>by
     have pQ:=ux.mp hp;have qw:(1009:R)<=p:=by exact_mod_cast pQ.2
     have ol:(c4 M:R)/30*(N:R)/(p:R)<=((k:R)/1009/S3)*d:=calc
       _<=(c4 M:R)/30*(N:R)/1009:=by gcongr
       _<=((k:R)/S3*d)/1009:=by gcongr
       _=_:=by ring
     linarith [I (by omega:11<=p) (Nat.mem_primeFactors.mp pQ.1).1,
       show ((k:R)/1009/S3+((a_ (30*k) j:ℕ):R)/S3)*d =
         (k:R)/1009/S3*d+((a_ (30*k) j:ℕ):R)/S3*d by ring]
   have kB:=(uO W).trans (le_of_eq (by rw[sum_const,uQ]));linarith [show (c.card:R)*(((k:R)/1009/S3+((a_ (30*k) j:ℕ):R)/S3)*d)=
     ((c.card:R)*((k:R)/1009/S3)+(c.card:R)*((a_ (30*k) j:ℕ):R)/S3)*d by ring]
 have ry:e.card<=rq:=(by dsimp only[e];rw[u];exact eK kP (oi.trans kY) lW);have U:c.card<=i-1:=e5 kP (oi.trans kY) D;have J:(c.card:R)*((k:R)/1009/S3)<=((a_ ((i-1)*k) 1009:ℕ):R)/S3:=by
   have nH:(c.card:R)<=(i-1:ℕ):=(by exact_mod_cast U);have h1:(c.card:R)*((k:R)/1009/S3)<=(((i-1:ℕ):R)*(k:R)/1009)/S3:=
     (y2 nH (by positivity)).trans_eq (by ring)
   have h2:(((i-1:ℕ):R)*(k:R)/1009)<=(a_ ((i-1)*k) 1009:R):=by convert cJ (a:=(i-1)*k) (by norm_num:0<1009) using 2;rw[cast_mul];push_cast;rfl
   exact h1.trans (y0 h2 jx.le)
 have oN:1<=i:=Nat.pos_of_ne_zero λ qq=>by rw[qq,pow_zero] at D;omega
 have oC:((e.card:R)+(c.card:R))<=((rq+i-1:ℕ):R):=by exact_mod_cast (by omega:e.card+c.card<=rq+i-1)
 have qT:(0:R)<=((a_ (30*k) j:ℕ):R)/S3:=(by positivity);have K:((e.card:R)+(c.card:R))*(((a_ (30*k) j:ℕ):R)/S3)<=
     ((rq+i-1:ℕ):R)*((a_ (30*k) j:ℕ):R)/S3:=by
   calc _<=((rq+i-1:ℕ):R)*(((a_ (30*k) j:ℕ):R)/S3):=by gcongr
     _=_:=by ring
 calc ((S.filter (λ y=>¬ ul y x)).card:R)
    <=(∑ q∈e,((S.filter (λ y=>q∣y)).card:R))+
         (∑ p∈c,((S.filter (λ y=>p∣y)).card:R)):=H
   _<=((k:R)/S3*dt x+(c.card:R)*((k:R)/1009/S3)+
         ((e.card:R)+(c.card:R))*(((a_ (30*k) j:ℕ):R)/S3))*d:=by
       have pb:(k:R)/S3*dt x*d+(e.card:R)*((a_ (30*k) j:ℕ):R)/S3*d +
           ((c.card:R)*((k:R)/1009/S3)+(c.card:R)*((a_ (30*k) j:ℕ):R)/S3)*d =
           ((k:R)/S3*dt x+(c.card:R)*((k:R)/1009/S3)+
             ((e.card:R)+(c.card:R))*(((a_ (30*k) j:ℕ):R)/S3))*d:=by ring
       linarith [P,E]
   _<=((k:R)/S3*dt x+fs j i rq k)*d:=by dsimp[fs];exact y2 (by linarith [J,K]) pY
lemma iH {e m n W H:ℕ} (hN:25000<=m*n) (k:e<=m*n) (i:0<e) (L:y5 m n W) (A:y4) (D:y4) (u:D=ue\/D=ud) {d:uR} (Z:(c4 A:R)/30*((m*n:ℕ):R)<=(H:R)/S3*((cx (m*n) d A).card:R)) {v:uT m n} (Y:v∈e4 m n L.ci L.ch D) : ∃ jY:v∈cu m n, ∀ T_sub⊆cx (m*n) d A, ((T_sub.filter (λ y=>¬ ul y (L.σ ⟨v,jY⟩).val)).card:R)<= ((a_ (32*H) e+a_ (30*H) e:ℕ):R)/S3 * ((cx (m*n) d A).card:R):=by
 set N:=m*n;have v2:(0:R)<S3:=ko;have jY:v∈cu m n:=by rcases u with rfl|rfl <;> dsimp[e4] at Y <;> exact (ux.mp Y).1
 refine ⟨jY,λ T_sub F=>?_⟩
 have P:(L.σ ⟨v,jY⟩).val∈de N:=by
   apply L.eZ v jY;rcases u with rfl|rfl <;> dsimp[e4] at Y
   . exact uq (ux.mp Y).2
   . exact ur (ux.mp Y).2
 rcases mem_image.mp P with ⟨p,h4,J⟩;rcases ux.mp h4 with ⟨_,q,G⟩;have h6:11<=p:=by dsimp[N] at G;omega
 have h7:ul p 30:=ir q h6;have j:T_sub.filter (λ y=>¬ ul y (L.σ ⟨v,jY⟩).val) ⊆
     (cx N d A).filter (λ y=>p∣y):=by
   intro y hy;rcases ux.mp hy with ⟨h8,v3⟩;have B:=F h8;have h9:y∈ce N true A:=by
     dsimp[cx] at B;split_ifs at B
     . exact (uy.mp B).1
     . exact B
   have qi:y%2=1:=by have:=(ux.mp h9).2;simp only[uo,uI] at this;exact this.1
   have K:ul y 2:=Nat.Coprime.symm ((by decide:um 2).coprime_iff_not_dvd.mpr (by omega));have w:¬ Nat.Coprime y (2*p):=by rw[J];exact v3
   rw[coprime_mul_iff_right] at w;have Q:¬ ul y p:=λ h=>w ⟨K,h⟩;exact ux.mpr ⟨B,q.dvd_iff_not_coprime.mpr (λ h=>Q h.symm)⟩
 have E:cx N d A⊆ce N true A:=by dsimp[cx];split_ifs <;> [exact uE;exact (λ _ h=>h)]
 have sW:((T_sub.filter (λ y=>¬ ul y (L.σ ⟨v,jY⟩).val)).card:R)<=
     (((ce N true A).filter (λ y=>p∣y)).card:R):=
   by exact_mod_cast (uz j).trans (uz (uG _ E))
 have l_:=(abs_le.mp (cA N p (by omega) h7 true A)).2;have T:(0:R)<=(cx N d A).card:=cast_nonneg _;have I:(e:R)<=N:=by exact_mod_cast k
 have x:(0:R)<(N:R):=(by exact_mod_cast (lt_of_lt_of_le i k));have h1:(c4 A:R)/30*(N:R)/(p:R)<=((a_ (32*H) e:ℕ):R)/S3*((cx N d A).card:R):=by
   have S:(N:R)/32<=(p:R):=(by rw[div_le_iff₀ (by norm_num)];exact_mod_cast (by linarith [G]:N<=p*32));have v1:=cJ (a:=32*H) i;have h3:(N:R)≠0:=x.ne';have h5:(c4 A:R)/30*(N:R)/(p:R)<=(32:R)/(N:R)*((c4 A:R)/30*(N:R)):=
     (y1 (by positivity) (div_pos x (by norm_num)) S).trans_eq (by field_simp[h3])
   have U:(32:R)/(N:R)<=(32:R)/(e:R):=
     y1 (by norm_num) (by exact_mod_cast i) I
   calc _<=(32:R)/(N:R)*((c4 A:R)/30*(N:R)):=h5
     _<=(32:R)/(e:R)*((H:R)/S3*((cx N d A).card:R)):=mul_le_mul U Z (by positivity) (by positivity)
     _=(((32*H:ℕ):R)/(e:R))/S3*((cx N d A).card:R):=by rw[cast_mul];ring
     _<=_:=y2 (y0 v1 v2.le) T
 have h2:(c4 A:R)<=((a_ (30*H) e:ℕ):R)/S3*((cx N d A).card:R):=
   k0 A i k T Z
 rw[cast_add,add_div,add_mul];linarith
lemma iG {A D:y4} (h:cK A D=true) (c:D.1=true) : cK A (if D=uf then ud else uf)=true:=by
 rcases A with ⟨d,j⟩;rcases D with ⟨i,e⟩;revert h c;cases d <;> cases j <;> cases i <;> cases e <;> decide
lemma jb {N:ℕ} {e:ℕ} (j:e∈de N) (i:25000<=N) : e∈cD N/\cW e=ud:=by have c:=ux.mp (cX i (dT (by omega) j));have h:=mem_Icc.mp c.1;have d:=c.2;simp only[uo,uI] at d;exact ⟨cV.mpr ⟨h.1,h.2,d.1⟩,d.2⟩
lemma gP {m n ci ch cj ck:ℕ} (D:y4) : co m n ci ch cj ck D⊆c_ m n:=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> intro _ h <;> exact (ux.mp h).1
lemma gO {m n W:ℕ} (d:y5 m n W) (D:y4) : (∀ u∈co m n d.ci d.ch d.cj d.ck D, ∀ v,v∈cu m n->un m n u v -> v∈eI m n d.ci d.ch d.cj d.ck D\/v∈e4 m n d.ci d.ch D \/ (D.1=true/\v∈e1 m n d.cj d.ck D))/\ (∀ u∈co m n d.ci d.ch d.cj d.ck D \ (if D.1=true then cq m n (cr d.ci d.ch d.cj d.ck D) (cr d.ci d.ch d.cj d.ck D+m) else ∅), ∀ v,v∈cu m n->un m n u v -> v∈eI m n d.ci d.ch d.cj d.ck D\/v∈e4 m n d.ci d.ch D)/\ (∀ u∈co m n d.ci d.ch d.cj d.ck D, ((y6 m n u).filter (λ v=>v∈e4 m n d.ci d.ch D)).card<=2):=by
 have G:=gg d D;dsimp only at G;have md:=d.dk;have eF:=d.eF;have eo:=d.eo;have ev:=d.ev;have en:=d.en;have eu:=d.eu;have eE:=d.eE;refine ⟨?_,?_,?_⟩
 . intro u y v h x;have B:=db x;have k:=eb v;rcases D with ⟨⟨⟩,⟨⟩⟩
   . have e:=(ux.mp y).2;by_cases jM:cs v<d.ch
     . exact ur (uq (by dsimp[e4];exact ux.mpr ⟨h,by omega,jM⟩))
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,le_of_not_lt jM,by omega⟩)
   . have e:=(ux.mp y).2;by_cases jM:cs v<d.ci
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,zero_le _,jM⟩)
     . exact ur (uq (by dsimp[e4];exact ux.mpr ⟨h,le_of_not_lt jM,by omega⟩))
   . have e:=(ux.mp y).2;by_cases jM:cs v<d.cj
     . exact ur (ur ⟨rfl,by dsimp[e1];exact ux.mpr ⟨h,by omega,jM⟩⟩)
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,le_of_not_lt jM,by omega⟩)
   . have e:=(ux.mp y).2;by_cases jM:cs v<d.ck
     . exact ur (ur ⟨rfl,by dsimp[e1];exact ux.mpr ⟨h,by omega,jM⟩⟩)
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,le_of_not_lt jM,k⟩)
 . intro u y v h x;have B:=db x;have k:=eb v;rcases uy.mp y with ⟨i,w⟩;have j:u∈c_ m n:=gP D i;rcases D with ⟨⟨⟩,⟨⟩⟩
   . dsimp[co] at i;have e:=(ux.mp i).2;by_cases jM:cs v<d.ch
     . exact ur (by dsimp[e4];exact ux.mpr ⟨h,by omega,jM⟩)
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,le_of_not_lt jM,by omega⟩)
   . dsimp[co] at i;have e:=(ux.mp i).2;by_cases jM:cs v<d.ci
     . exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,zero_le _,jM⟩)
     . exact ur (by dsimp[e4];exact ux.mpr ⟨h,le_of_not_lt jM,by omega⟩)
   . dsimp[co] at i;have e:=(ux.mp i).2;have E:d.cj+m<=cs u:=by
       by_contra jD;apply w;dsimp only[↓reduceIte,cr,cq];exact ux.mpr ⟨j,e.1,by omega⟩
     exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,by omega,by omega⟩)
   . dsimp[co] at i;have e:=(ux.mp i).2;have E:d.ck+m<=cs u:=by
       by_contra jD;apply w;dsimp only[↓reduceIte,cr,cq];exact ux.mpr ⟨j,e.1,by omega⟩
     exact uq (by dsimp[eI,cr,cG];exact ux.mpr ⟨h,by omega,k⟩)
 . intro u y;rcases D with ⟨⟨⟩,⟨⟩⟩
   . have e:=(ux.mp y).2;refine (uz λ v F=>?_).trans ((eg u d.ch).2 e.1)
     rcases ux.mp F with ⟨A,q⟩;dsimp[e4] at q;exact ux.mpr ⟨A,(ux.mp q).2.2⟩
   . have e:=(ux.mp y).2;refine (uz λ v F=>?_).trans ((eg u d.ci).1 e.2)
     rcases ux.mp F with ⟨A,q⟩;dsimp[e4] at q;exact ux.mpr ⟨A,(ux.mp q).2.1⟩
   . simp[e4]
   . simp[e4]
lemma iF {m n W:ℕ} (K:25000<=m*n) (h:y5 m n W) (D:y4) : let d:=cO h.eC h.eD h.eB h.eA D
   let bU:=dW (m*n) h.ci h.ch h.cj h.ck m D
   ∀ u∈cq m n (d+m) bU,
     ∀ v,(hv:v∈cu m n)->un m n u v ->
       (v∈eI m n h.ci h.ch h.cj h.ck D\/v∈e4 m n h.ci h.ch D)/\
         ¬ 7∣(h.σ ⟨v,hv⟩).val:=by
 intro d bU u I v x y;have rP:=db y;have sC:=eb v;have H:=gg h D;dsimp only at H;have md:=h.dk;have sF:=(ux.mp I).2;have j:cq m n (d+m) bU⊆co m n h.ci h.ch h.cj h.ck D:=by
   intro w J;rcases ux.mp J with ⟨F,B,G⟩;rcases D with ⟨⟨⟩,⟨⟩⟩ <;>
     . dsimp only[d,bU,co,cO,dW] at B G ⊢
       have:=H.1;dsimp only[cr,cO] at this;exact ux.mpr ⟨F,by omega,by omega⟩
 have e:v∈eI m n h.ci h.ch h.cj h.ck D\/v∈e4 m n h.ci h.ch D:=by
   have E:=(gO h D).1 u (j I) v x y;rcases E with B|G|⟨lN,h3⟩
   . exact uq B
   . exact ur G
   . exfalso;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at lN <;> dsimp[e1] at h3
     . have i:=(ux.mp h3).2
       have:h.cj+m<=d:=h.ev;omega
     . have i:=(ux.mp h3).2
       have:h.ck+m<=d:=h.eu;omega
 refine ⟨e,?_⟩;rcases e with kI|hvb
 . have i:=(ux.mp kI).2;dsimp[eI,cr,cG] at i;have k:d<=cs v:=by omega
   have q:=h.eR D v x k i.2;exact (ux.mp q).2
 . have A:(h.σ ⟨v,x⟩).val∈de (m*n):=by
     apply h.eZ v x;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp[e4] at hvb
     . exact ur (ux.mp hvb).2
     . exact uq (ux.mp hvb).2
     . simp at hvb
     . simp at hvb
   exact dj K (dT (by omega) A)
lemma io {α:Type*} [DecidableEq α] (U A:uh α) : (U.card:R)-((U \ (A∩U)).card:R)<=((A∩U).card:R):=by have d:A∩U⊆U:=inter_subset_right;have h2:=uB d;have c:(U \ (A∩U)).card<=U.card:=uz uE;rw[← cast_sub c];exact_mod_cast (by omega:U.card-(U \ (A∩U)).card<=(A∩U).card)
lemma gM {d val:ℕ} {jj:R} (t8:0<=jj) (sR:¬ val<=d) {c:R} (e:0<=c) : ((d-val:ℕ):R)/S3*jj<=c:=by rw[Nat.sub_eq_zero_of_le (by omega),cast_zero,zero_div,zero_mul];exact e
lemma im {m n ci ch:ℕ} {D:y4} (h:¬ (D=ue\/D=ud)) : e4 m n ci ch D=∅:=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> first |exact absurd (.inl rfl) h|exact absurd (.inr rfl) h|rfl
set_option maxHeartbeats 800000 in
open Classical in
open Classical in
lemma il:∀ {j K cz b_ B rq m n W:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (t_:j<=m*n) (pG:m*n<=cz) (_Y:0<j) (np:K=Nat.sqrt j) (pE:cz<1009^B) (pD:cz<(cy.take (rq+1)).prod) (i:y5 m n W) (h6:uR) (nq:h6⊆ej (m*n)) (kO:h6.card=W) (_v5:W=(b_*((m*n)/2))/10000) (A D:y4) (oe:cK A D=true) (cM:uk (ℕ × ℕ)) (ou:∀ (lM:ℕ) tc d_cov,cM[lM]?=some (tc,d_cov)-> 130000000<=tc/\d_cov=dc cz tc (a_ (30*S3) j)) (tJ:((if A=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) j)<S3 /\ ((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) j + (if D=ue\/D=ug then a_ (60*S3) (c4 D*j) else a_ (a_ (15*S3) K+a_ (90*S3) j) (c4 D)))<S3 /\ (D.1=true -> let jh:=if D=uf then ud else uf
       kg j (ke j b_ jh)<S3 /\
       ((if jh=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) j)<S3))
   {d:uR} (tI:d⊆cx (m*n) h6 A)
   {F:uh (uT m n)} (_v6:F⊆co m n i.ci i.ch i.cj i.ck D)
   (q:uj)
   (_v4:q=true->D.1=true)
   (qg:∀ u∈F,∀ v,v∈cu m n->un m n u v ->
     v∈eI m n i.ci i.ch i.cj i.ck D\/v∈e4 m n i.ci i.ch D \/
       (q=true/\v∈e1 m n i.cj i.ck D))
   (qf:∀ u∈F \ (if q=true then
       cq m n (cr i.ci i.ch i.cj i.ck D) (cr i.ci i.ch i.cj i.ck D+m)
     else ∅),∀ v,v∈cu m n->un m n u v ->
       v∈eI m n i.ci i.ch i.cj i.ck D\/v∈e4 m n i.ci i.ch D)
   (pI:(∀ y∈d,¬ 7∣y) \/
     (∀ u∈F,∀ v,(hv:v∈cu m n)->un m n u v->¬ 7∣(i.σ ⟨v,hv⟩).val))
   {w nn:ℕ}
   (_v9:(w:R)/S3*((cx (m*n) h6 A).card:R)<=(d.card:R))
   (ss:(nn:R)/S3*((co m n i.ci i.ch i.cj i.ck D).card:R)<=(F.card:R))
   (p:kj) (ty:p=kk j K b_ B rq cM A D)
   (hc:ka),
  let jv:=if q=true then p.fL else p.eY
   let jJ:=if q=true then p.dG else p.dY
   ((kl w p.rO p.rU p.eX jv jJ p.fU p.cM nn hc:R)/S3)*
       ((co m n i.ci i.ch i.cj i.ck D).card:R)<=
     ((cF i.σ d∩F).card:R):=λ {j K cz b_ B rq m n W} hm jq hN h9 kM Y jC hr_tail lW i h6 jn jI v5 A D hcomp cM hbaseCov kQ {d} lJ {F} v6 q v4 hnbr_X hnbr_Y h7_safe {w nn} v9 hcap p hp hc=>by
 have lc:p.rO=kd j b_ A:=hp ▸ rfl;have v2:p.rU=kf j K b_ D:=hp ▸ rfl;have oS:p.eX=(kk j K b_ B rq cM A D).eX:=hp ▸ rfl;have oR:p.eY=(kk j K b_ B rq cM A D).eY:=hp ▸ rfl;have nS:p.fL=(kk j K b_ B rq cM A D).fL:=hp ▸ rfl;have v7:p.dY=kh j K true D (kf j K b_ D):=hp ▸ rfl;have kV:p.dG=(kk j K b_ B rq cM A D).dG:=hp ▸ rfl;have nQ:p.fU=kh j K false A (kd j b_ A):=hp ▸ rfl;have kW:p.cM=cM:=hp ▸ rfl;clear hp;set N:=m*n;set jv:=if q=true then p.fL else p.eY;set jJ:=if q=true then p.dG else p.dY;set h5:=((cx N h6 A).card:R);set jj:=((co m n i.ci i.ch i.cj i.ck D).card:R);let wV:uT m n->R:=λ v=>if hv:v∈cu m n then dt (i.σ ⟨v,hv⟩).val else 0;have lS:∀ v,0<=wV v:=λ v=>by by_cases hv:v∈cu m n <;> simp[wV,hv,gd]
 have v1:(0:R)<S3:=ko;have rI:(0:R)<cC:=by norm_num[cC]
 have ln:0<=h5:=cast_nonneg _;have Z:0<=jj:=cast_nonneg _;have jW:cx N h6 A⊆ce N true A:=by dsimp[cx];split_ifs <;> [exact uE;exact λ _ h=>h]
 have lm:cf N i.cv D⊆ce N false D:=by dsimp[cf];split_ifs <;> [exact uE;exact λ _ h=>h]
 have jp:∀ {x M},x∈cf N i.cv M->cW x=M:=λ {x M} hx=>by
   dsimp[cf] at hx;split_ifs at hx
   . have hp:=(ux.mp (uy.mp hx).1).2;simp only[uo,uI] at hp;exact hp.2
   . have hp:=(ux.mp hx).2;simp only[uo,uI] at hp;exact hp.2
 have mV:(c4 A:R)/30*(N:R)<=(p.rO:R)/S3*h5:=
   lc ▸ kw hN h9 Y jn (jI.trans v5) A kQ.1
 have lb:(c4 D:R)/30*(N:R)<=(p.rU:R)/S3*jj:=
   v2 ▸ kz hm jq hN h9 Y jC i v5 D kQ.2.1
 have mL:0<h5:=gD (by omega:0<N) ln mV;have kY:∀ {jl:ℕ},jl∈d->∀ {nv:ℕ},dt jl<=(nv:R)/S3 ->
     ((cF i.σ d∩F).card:R)>=
       ((nn:R)-((jv:R)+((a_ (4*p.rU*nv) S3:ℕ):R)))/S3*jj:=λ {jl} hy₀ {nv} hy₀_WQ=>by
   set Q:=if q=true then
     cq m n (cr i.ci i.ch i.cj i.ck D) (cr i.ci i.ch i.cj i.ck D+m) else ∅
   set S:=F \ Q;have lQ:=ux.mp (jW (lJ hy₀));have kA:=mem_Icc.mp lQ.1;have j4:jl%2=1/\cW jl=A:=by have h:=lQ.2;simp only[uo,uI] at h;exact h
   let E:=(eI m n i.ci i.ch i.cj i.ck D).filter
     (λ v=>∃ hv:v∈cu m n,(∃ u∈S,un m n u v)/\¬ ul (i.σ ⟨v,hv⟩).val jl)
   let H:=(e4 m n i.ci i.ch D).filter
     (λ v=>∃ hv:v∈cu m n,¬ ul (i.σ ⟨v,hv⟩).val jl)
   let U:=S \ (cF i.σ d∩S);have lE:U⊆(E∪H).biUnion (y6 m n):=λ u hu=>by
     rcases uy.mp hu with ⟨huK,huN⟩;have nV:∃ v,∃ hv:v∈cu m n,un m n u v/\¬ ul jl (i.σ ⟨v,hv⟩).val:=by by_contra jz;push Not at jz;exact huN (mem_inter.mpr ⟨ux.mpr ⟨gP D (v6 (uy.mp huK).1),jl,hy₀,jz⟩,huK⟩)
     obtain ⟨v,G,j9,j5⟩:=nV;refine mem_biUnion.mpr ⟨v,?_,cU.mpr (dP j9)⟩;rcases hnbr_Y u huK v G j9 with kI|hvb
     . exact mem_union_left _ (ux.mpr ⟨kI,G,⟨u,huK,j9⟩,λ h=>j5 h.symm⟩)
     . exact mem_union_right _ (ux.mpr ⟨hvb,G,λ h=>j5 h.symm⟩)
   let vToE:uT m n->ℕ:=λ v=>if hv:v∈cu m n then (i.σ ⟨v,hv⟩).val else 0
   have m1:Set.InjOn vToE E:=λ v₁ jM v₂ mH jL=>by have h1:=(ux.mp (ux.mp jM).1).1;have h2:=(ux.mp (ux.mp mH).1).1;dsimp[vToE] at jL;rw[dif_pos h1,dif_pos h2] at jL;exact us uv (i.σ.injective (Subtype.ext jL))
   let og:uR:=if (∀ y∈d,¬ 7∣y) then cf N i.cv D
     else (cf N i.cv D).filter (λ e=>¬ 7∣e)
   have ng:og⊆ce N false D:=by dsimp[og];split_ifs <;> [exact lm;exact (uF _ _).trans lm]
   have pu:¬ 7∣jl\/∀ e∈og,¬ 7∣e:=by dsimp[og];split_ifs with ri <;> [exact .inl (ri jl hy₀);exact .inr λ _ he=>(ux.mp he).2]
   have m2:E.image vToE⊆og.filter (λ e=>¬ ul e jl):=λ e he=>by
     rcases mem_image.mp he with ⟨v,hv,rfl⟩;rcases ux.mp hv with ⟨kI,G,⟨u,huK,j9⟩,j5⟩;dsimp[vToE];rw[dif_pos G];have v3:=(ux.mp kI).2;dsimp[eI,cr,cG] at v3;have nB:(i.σ ⟨v,G⟩).val∈cf N i.cv D:=
       if jD:cs v<cO i.eC i.eD i.eB i.eA D then
         (ux.mp (i.fT D v G v3.1 jD)).1
       else (ux.mp (i.eR D v G (le_of_not_lt jD) v3.2)).1
     refine ux.mpr ⟨?_,j5⟩;dsimp[og];split_ifs with ri
     . exact nB
     . exact ux.mpr ⟨nB,(h7_safe.resolve_left ri) u (uy.mp huK).1 v G j9⟩
   have op:(E.card:R)<=((p.rU:R)/S3*dt jl+fs j B rq p.rU)*jj:=by
     have oG:(E.card:R)<=((og.filter (λ e=>¬ ul e jl)).card:R):=by exact_mod_cast (card_image_of_injOn m1 ▸ uz m2)
     exact oG.trans (ip Y h9 kM hr_tail lW ng (jc:=false) (jw:=A)
       (by rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> revert hcomp <;> decide)
       kA.1 kA.2 (by simp[j4.1]) j4.2 pu Z lb)
   have h7:H.card<=if D=ue\/D=ud then 1 else 0:=by
     by_cases jO:D=ue\/D=ud
     . rw[uC jO,card_le_one];intro v₁ jM v₂ mH;rcases ux.mp jM with ⟨pV,hv1V,hnc1⟩;rcases ux.mp mH with ⟨hb2,hv2V,lB⟩;have n0:ul jl 2:=Nat.Coprime.symm ((by decide:um 2).coprime_iff_not_dvd.mpr (by omega));have lj:∀ v (G:v∈cu m n),v∈e4 m n i.ci i.ch D->¬ ul (i.σ ⟨v,G⟩).val jl ->
           ∃ p,(p.Prime/\N<32*p)/\(i.σ ⟨v,G⟩).val=2*p/\p∣jl:=λ v G hb j5=>by
         have o7:(i.σ ⟨v,G⟩).val∈de N:=i.eZ v G (by
           rcases jO with rfl|rfl <;> dsimp[e4] at hb <;> [exact .inl (ux.mp hb).2;exact .inr (ux.mp hb).2])
         rcases mem_image.mp o7 with ⟨p,pQ,he⟩;have rB:=ux.mp pQ;have lB:¬ Nat.Coprime jl (2*p):=by rw[he];exact λ h=>j5 h.symm
         rw[coprime_mul_iff_right] at lB;exact ⟨p,rB.2,he.symm,rB.2.1.dvd_iff_not_coprime.mpr λ h=>lB ⟨n0,h.symm⟩⟩
       obtain ⟨p₁,mX,he1,nZ⟩:=lj v₁ hv1V pV hnc1;obtain ⟨p₂,mW,he2,nC⟩:=lj v₂ hv2V hb2 lB;exact us uv (i.σ.injective (Subtype.ext (he1.trans ((us (2*·) (ec (by omega) kA.1 kA.2 mX mW nZ nC)).trans he2.symm))))
     . rw[uD jO];have h0:H=∅:=by dsimp[H];rw[im jO];simp
       simp[h0]
   have n1:(U.card:R)<=4*(E.card:R)+4*(H.card:R):=by
     have h3:∑ v∈E∪H,(y6 m n v).card<=4*(E.card+H.card):=
       (uO λ v _=>cY m n v).trans
         (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left 4 (card_union_le _ _))
     exact_mod_cast (uz lE).trans (card_biUnion_le.trans (h3.trans_eq (by ring)))
   have rj:4*(H.card:R)<=
       ((if D=ue\/D=ud then 4*a_ (30*p.rU) (c4 D*j) else 0:ℕ):R)/S3*jj:=by
     by_cases jO:D=ue\/D=ud
     . rw[uC jO] at h7 ⊢
       calc 4*(H.card:R)<=4*1:=by linarith [(by exact_mod_cast h7:(H.card:R)<=1)]
         _<=4*(((a_ (30*p.rU) (c4 D*j):ℕ):R)/S3*jj):=y3 (k3 D Y h9 Z lb) (by norm_num)
         _=_:=by rw[cast_mul];push_cast;ring
     . rw[uD jO] at h7 ⊢;rw[le_zero.mp h7];simp
   have pR:(Q.card:R)<=
       ((if q=true then a_ (a_ (a_ (15*S3) K+a_ (60*S3) j) (c4 D)*p.rU) S3 else 0:ℕ):R)/S3*jj:=by
     by_cases jS:q=true
     . rw[uC jS];dsimp[Q];rw[uC jS];have mK:0< m:=by omega
       have hb:=gg i D;have h:=dn mK (Nat.le_add_right _ _) (by omega:cr i.ci i.ch i.cj i.ck D+m<=N);rw[Nat.add_sub_cancel_left] at h;have kF:((m/2:ℕ):R)<=(m:R)/2:=by rw[uP (by norm_num)];exact_mod_cast uM m 2
       exact iu jq h9 Y jC i D lb _ (by
         have h1:((cq m n (cr i.ci i.ch i.cj i.ck D)
             (cr i.ci i.ch i.cj i.ck D+m)).card:R)<=((m/2:ℕ):R)+1:=by exact_mod_cast h
         linarith)
     . rw[uD jS];dsimp[Q];rw[uD jS];simp
   have tm:4*((p.rU:R)/S3*dt jl*jj)<=((a_ (4*p.rU*nv) S3:ℕ):R)/S3*jj:=by
     have h1:4*((p.rU:R)/S3*dt jl*jj)<=(((4*p.rU*nv:ℕ):R)/S3)/S3*jj:=by
       have qK:(0:R)<=4*((p.rU:R)/S3):=mul_nonneg (by norm_num) (div_nonneg (cast_nonneg _) v1.le)
       calc _=(4*((p.rU:R)/S3)*dt jl)*jj:=by ring
         _<=(4*((p.rU:R)/S3)*((nv:R)/S3))*jj:=y2 (y3 hy₀_WQ qK) Z
         _=_:=by rw[cast_mul,cast_mul];ring
     exact h1.trans (y2 (y0 (cJ (by exact_mod_cast ko)) v1.le) Z)
   have oq:(F.card:R)-(Q.card:R)<=(S.card:R):=by
     have h1:F.card-Q.card<=S.card:=by
       have hc:=(uz (show F⊆S∪Q from
         λ x hx=>by by_cases hd:x∈Q <;> simp[S,hx,hd])).trans (card_union_le _ _);omega
     by_cases h:Q.card<=F.card
     . rw[← cast_sub h];exact_mod_cast h1
     . linarith [show (F.card:R)<Q.card by exact_mod_cast Nat.lt_of_not_ge h,(cast_nonneg S.card:(0:R)<=_)]
   have nT:(S.card:R)-(U.card:R)<=((cF i.σ d∩F).card:R):=
     (io S (cF i.σ d)).trans (by exact_mod_cast uz (inter_subset_inter_left uE))
   have nX:((jv:R)/S3*jj)=4*fs j B rq p.rU*jj +
       ((if D=ue\/D=ud then 4*a_ (30*p.rU) (c4 D*j) else 0:ℕ):R)/S3*jj +
       ((if q=true then a_ (a_ (a_ (15*S3) K+a_ (60*S3) j) (c4 D)*p.rU) S3 else 0:ℕ):R)/S3*jj:=by
     dsimp only[jv];by_cases jS:q=true
     . rw[uC jS,uC jS,nS];dsimp only[kk];rw[← v2];have pp:D=uf\/D=ug:=by have:=v4 jS;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at this ⊢
       have qD:¬ (D=ue\/D=ud):=by rcases pp with rfl|rfl <;> decide
       rw[uC pp,uD qD,Nat.add_zero,cast_add,add_div,gQ,add_mul];simp only[cast_zero,zero_div,zero_mul,add_zero]
     . rw[uD jS,uD jS,oR];dsimp only[kk];rw[← v2];rw[cast_add,add_div,gQ,add_mul];simp only[cast_zero,zero_div,zero_mul,add_zero]
   rw[ge_iff_le,show ((nn:R)-((jv:R)+((a_ (4*p.rU*nv) S3:ℕ):R)))/S3*jj =
       (nn:R)/S3*jj-(jv:R)/S3*jj-((a_ (4*p.rU*nv) S3:ℕ):R)/S3*jj by ring,nX]
   linarith [show 4*((p.rU:R)/S3*dt jl+fs j B rq p.rU)*jj =
     4*((p.rU:R)/S3*dt jl*jj)+4*fs j B rq p.rU*jj by ring]
 cases hc with
|n=>simp[kl]
|x ki =>
  dsimp only[kl];cases hki:dp[ki]? with
 |none=>simp
 |some k =>
  cases hew:jJ[ki]? with
 |none=>simp
 |some jK =>
  dsimp only;by_cases ha:w>p.eX;swap
  . rw[uD ha];simp
  rw[uC ha];set T:=((w-p.eX)*S3)/p.rO;by_cases lU:T>0;swap
  . rw[uD lU];simp
  rw[uC lU];set val:=a_ ((4^k)*jK*(S3^k)) (1000*(T^k));by_cases jy:val<=nn;swap
  . exact gM Z jy (cast_nonneg _)
  rw[cast_sub jy];let L:=eI m n i.ci i.ch i.cj i.ck D ∪
    (if q=true then e1 m n i.cj i.ck D else ∅)
  let U:=F \ (cF i.σ d∩F);have qH:2<=k:=(kq?_mem hki).2;have lZ:1<=k:=by omega
  let gV:uT m n->R:=λ v =>
    if hv:v∈cu m n then ((d.filter (λ y=>¬ ul y (i.σ ⟨v,hv⟩).val)).card:R) else 0
  have l5:∀ v,0<=gV v:=λ v=>by by_cases hv:v∈cu m n <;> simp[gV,hv]
  have nM:∀ u∈U,((T:R)/S3)^k <=
      (4:R)^(k-1)*∑ v∈(y6 m n u).filter (λ v=>v∈L),(wV v)^k:=by
    intro u hu;have kS:=(uy.mp hu).1;have ox:u∈c_ m n:=gP D (v6 kS);have oy:=(uy.mp hu).2;have ma:d⊆((y6 m n u).filter (λ v=>v∈cu m n)).biUnion
        (λ v=>if hv:v∈cu m n then d.filter (λ y=>¬ ul y (i.σ ⟨v,hv⟩).val) else ∅):=by
      intro y lR;have nV:∃ v,∃ hv:v∈cu m n,un m n u v/\¬ ul y (i.σ ⟨v,hv⟩).val:=by by_contra jz;push Not at jz;exact oy (mem_inter.mpr ⟨ux.mpr ⟨ox,y,lR,jz⟩,kS⟩)
      obtain ⟨v,G,j9,j5⟩:=nV;refine mem_biUnion.mpr ⟨v,ux.mpr ⟨cU.mpr j9,G⟩,?_⟩;rw[dif_pos G];exact ux.mpr ⟨lR,j5⟩
    have rd:(d.card:R)<=∑ v∈(y6 m n u).filter (λ v=>v∈cu m n),gV v:=by
      have oc:d.card <=
          ∑ v∈(y6 m n u).filter (λ v=>v∈cu m n),
            (if hv:v∈cu m n then (d.filter (λ y=>¬ ul y (i.σ ⟨v,hv⟩).val)).card else 0):=by
        refine (uz ma).trans (card_biUnion_le.trans (uO λ v _=>?_));split_ifs <;> simp
      calc (d.card:R)<=
          ((∑ v∈(y6 m n u).filter (λ v=>v∈cu m n),
            (if hv:v∈cu m n then (d.filter (λ y=>¬ ul y (i.σ ⟨v,hv⟩).val)).card else 0):ℕ):R):=by
            exact_mod_cast oc
        _=_:=by rw[cast_sum];refine sum_congr rfl λ v _=>?_;dsimp[gV];split_ifs <;> simp
    let J:=(y6 m n u).filter (λ v=>v∈L)
    let h8:=(y6 m n u).filter (λ v=>v∈e4 m n i.ci i.ch D)
    have mS:(y6 m n u).filter (λ v=>v∈cu m n)⊆J∪h8:=by
      intro v hv;rcases ux.mp hv with ⟨hgn,G⟩;rcases hnbr_X u kS v G (cU.mp hgn) with h1|h2|⟨jS,h3⟩
      . exact mem_union_left _ (ux.mpr ⟨hgn,mem_union_left _ h1⟩)
      . exact mem_union_right _ (ux.mpr ⟨hgn,h2⟩)
      . exact mem_union_left _ (ux.mpr ⟨hgn,mem_union_right _ (by rw[uC jS];exact h3)⟩)
    have oB:∑ v∈J,gV v <=
        ∑ v∈J,((p.rO:R)/S3*wV v+fs j B rq p.rO)*h5:=by
      refine uO λ v hv=>?_;rcases ux.mp hv with ⟨hgn,hvR⟩;have j9:=cU.mp hgn;by_cases G:v∈cu m n
      . dsimp[gV,wV];rw[dif_pos G,dif_pos G];have qk:=cV.mp (i.σ ⟨v,G⟩).2;have rh:¬ 7∣(i.σ ⟨v,G⟩).val\/∀ y∈d,¬ 7∣y:=
          h7_safe.imp_left (λ h=>ur h) |>.elim id (λ h=>.inl (h u kS v G j9))
        have m0:∃ M_v:y4,cW (i.σ ⟨v,G⟩).val=M_v/\cK A M_v=true:=by
          rcases mem_union.mp hvR with hvS|hvL
          . refine ⟨D,?_,hcomp⟩;have v3:=(ux.mp hvS).2;dsimp[eI,cr,cG] at v3;have qE:(i.σ ⟨v,G⟩).val∈cf N i.cv D:=
              if jD:cs v<cO i.eC i.eD i.eB i.eA D then
                (ux.mp (i.fT D v G v3.1 jD)).1
              else (ux.mp (i.eR D v G (le_of_not_lt jD) v3.2)).1
            exact jp qE
          . by_cases jS:q=true
            . rw[uC jS] at hvL;have lN:=v4 jS;refine ⟨if D=uf then ud else uf,?_,iG hcomp lN⟩;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at lN <;> dsimp[e1] at hvL
              . obtain ⟨_,hR00_sub,_,_,hR00_map⟩:=i.gy;have hr:=(ux.mp hvL).2;exact jp (ux.mp (hR00_sub (hR00_map v G hr.1 hr.2))).1
              . obtain ⟨_,hR10_sub,_,_,hR10_map⟩:=i.gx;have hr:=(ux.mp hvL).2;exact jp (ux.mp (hR10_sub (hR10_map v G hr.1 hr.2))).1
            . rw[uD jS] at hvL;simp at hvL
        obtain ⟨M_v,hMv_eq,hMv_c⟩:=m0;have lC:!(A.1 && M_v.1) && !(A.2 && M_v.2)=true:=by rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases M_v with ⟨⟨⟩,⟨⟩⟩ <;> revert hMv_c <;> decide
        exact ip Y h9 kM hr_tail lW (lJ.trans jW) lC
          qk.1 qk.2.1 (by simp[qk.2.2]) hMv_eq rh ln mV
      . dsimp[gV,wV];rw[dif_neg G,dif_neg G,mul_zero,zero_add];exact mul_nonneg (iq j B rq p.rO) ln
    have jP:∑ v∈h8,gV v <=
        ((if D=ue\/D=ud then 2*(a_ (32*p.rO) j+a_ (30*p.rO) j) else 0:ℕ):R)/S3*h5:=by
      by_cases jO:D=ue\/D=ud
      . rw[uC jO];let mF:=((a_ (32*p.rO) j+a_ (30*p.rO) j:ℕ):R)/S3*h5;have qu:∀ v∈h8,gV v<=mF:=λ v hv=>by
          obtain ⟨G,hbd_le⟩:=iH hN h9 Y i A D jO mV (ux.mp hv).2;dsimp[gV];rw[dif_pos G];exact hbd_le d lJ
        have n_:(h8.card:R)<=2:=by exact_mod_cast (gO i D).2.2 u (v6 kS)
        calc ∑ v∈h8,gV v<=∑ _v∈h8,mF:=uO qu
          _=(h8.card:R)*mF:=by rw[sum_const,uQ]
          _<=2*mF:=y2 n_ (mul_nonneg (div_nonneg (cast_nonneg _) v1.le) ln)
          _=_:=by dsimp[mF];rw[cast_mul];push_cast;ring
      . rw[uD jO,show h8=∅ by dsimp[h8];rw[im jO];simp];simp
    have lk:J.card<=4:=
      (uz (uF _ _)).trans (cY m n u)
    have pa:∑ _v∈J,fs j B rq p.rO*h5<=4*fs j B rq p.rO*h5:=by
      rw[sum_const,uQ];have th:(J.card:R)<=4:=by exact_mod_cast lk
      exact (y2 th (mul_nonneg (iq _ _ _ _) ln)).trans_eq (by ring)
    have kT:(d.card:R)<=
        ((p.rO:R)/S3*∑ v∈J,wV v)*h5+(p.eX:R)/S3*h5:=by
      have nK:∑ v∈(y6 m n u).filter (λ v=>v∈cu m n),gV v<=∑ v∈J,gV v+∑ v∈h8,gV v:=by have qn:=sum_le_sum_of_subset_of_nonneg mS (λ v _ _=>l5 v);have tM:=sum_union_inter (s₁:=J) (s₂:=h8) (f:=gV);have rK:0<=∑ v∈J∩h8,gV v:=sum_nonneg λ v _=>l5 v;linarith
      have oM:∑ v∈J,((p.rO:R)/S3*wV v+fs j B rq p.rO)*h5 =
          ((p.rO:R)/S3*∑ v∈J,wV v)*h5+∑ _v∈J,fs j B rq p.rO*h5:=by
        rw[mul_sum,sum_mul,← sum_add_distrib];exact sum_congr rfl λ _ _=>by ring
      have qM:(p.eX:R)/S3*h5=4*fs j B rq p.rO*h5 +
          ((if D=ue\/D=ud then 2*(a_ (32*p.rO) j+a_ (30*p.rO) j) else 0:ℕ):R)/S3*h5:=by
        rw[oS];dsimp only[kk];rw[← lc,cast_add,add_div,gQ,add_mul]
      linarith
    have mT:(0:R)<p.rO:=iL (by omega:0<N) mV;have mQ:((T:R)/S3)<=∑ v∈J,wV v:=by
      have h1:(w:R)/S3<=(p.rO:R)/S3*∑ v∈J,wV v+(p.eX:R)/S3:=
        le_of_mul_le_mul_right (by linarith [v9.trans kT]) mL
      have h2:(T:R)*(p.rO:R)<=((w:R)-(p.eX:R))*S3:=by rw[← cast_sub ha.le];exact_mod_cast uM ((w-p.eX)*S3) p.rO
      have h3:(T:R)/S3*((p.rO:R)/S3)<=(w:R)/S3-(p.eX:R)/S3:=by
        calc _=((T:R)*(p.rO:R))/(S3*S3):=by ring
          _<=(((w:R)-(p.eX:R))*S3)/(S3*S3):=y0 h2 (by positivity)
          _=(w:R)/S3-(p.eX:R)/S3:=by field_simp[v1.ne']
      exact le_of_mul_le_mul_left (by linarith:((p.rO:R)/S3)*((T:R)/S3)<=_) (div_pos mT v1)
    exact (pow_le_pow_left₀ (by positivity) mQ k).trans (eS lk (λ v _=>lS v) lZ)
  have mf:(U.card:R)*((T:R)/S3)^k<=(4:R)^k*∑ v∈L,(wV v)^k:=by
    have nJ:(U.card:R)*((T:R)/S3)^k <=
        (4:R)^(k-1)*∑ u∈U,∑ v∈(y6 m n u).filter (λ v=>v∈L),(wV v)^k:=by
      rw[mul_sum,← uQ,← sum_const];exact uO nM
    have oA:∑ u∈U,∑ v∈(y6 m n u).filter (λ v=>v∈L),(wV v)^k <=
        ∑ v∈L,4*(wV v)^k:=by
      have h1:∀ u∈U,∑ v∈(y6 m n u).filter (λ v=>v∈L),(wV v)^k =
          ∑ v∈L,(if v∈y6 m n u then (wV v)^k else 0):=λ u _=>by
        rw[← sum_filter];exact sum_congr (by ext v;simp only[ux];tauto) (λ _ _=>rfl)
      rw[sum_congr rfl h1,sum_comm];refine uO λ v _=>?_;rw[← sum_filter,sum_const,uQ];have s3:((U.filter (λ u=>v∈y6 m n u)).card:R)<=4:=by exact_mod_cast (uz λ u hu=>cU.mpr (dP (cU.mp (ux.mp hu).2))).trans (cY m n v)
      exact y2 s3 (pow_nonneg (lS v) k)
    calc _<=(4:R)^(k-1)*_:=nJ.trans (y3 oA (pow_nonneg (by norm_num) _))
      _=_:=by rw[← mul_sum,← mul_assoc,← pow_succ 4 (k-1),Nat.sub_add_cancel lZ]
  have lF:∑ v∈L,(wV v)^k<=(jK:R)/cC*jj:=by
    change ∑ v∈L,(if hv:v∈cu m n then dt (i.σ ⟨v,hv⟩).val else 0)^k<=_;by_cases jS:q=true
    . have kX:p.dG[ki]?=some jK:=by dsimp only[jJ] at hew;rwa[uC jS] at hew
      have lN:=v4 jS;have sh:D=uf\/D=ug:=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at lN ⊢
      rw[kV] at kX;dsimp only[kk] at kX;rw[uC sh,← v2] at kX;rw[show L=eI m n i.ci i.ch i.cj i.ck D∪e1 m n i.cj i.ck D by dsimp only[L];rw[uC jS]];exact iK hm jq hN h9 Y jC i v5 D sh lb (kQ.2.2 lN).1 (kQ.2.2 lN).2 hki kX
    . have kX:p.dY[ki]?=some jK:=by dsimp only[jJ] at hew;rwa[uD jS] at hew
      rw[v7,← v2] at kX;rw[show L=eI m n i.ci i.ch i.cj i.ck D by dsimp only[L];rw[uD jS,union_empty]];exact it jC Y h9 hN rfl i D lb hki kX
  have pU:(U.card:R)<=(val:R)/S3*jj:=by
    have lT:(0:R)<((T:R)/S3)^k:=pow_pos (div_pos (by exact_mod_cast lU) v1) k;have mN:(T:R)≠0:=cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp lU);have v8:(cC:R)=1000*S3:=by exact_mod_cast kp
    have om:=cJ (a:=(4^k)*jK*(S3^k)) (b:=1000*T^k) (Nat.mul_pos (by decide) (pow_pos lU));have h1:(U.card:R)<=((((4^k*jK*S3^k:ℕ):R)/((1000*T^k:ℕ):R))/S3)*jj:=by
      calc (U.card:R)<=((4:R)^k*((jK:R)/(1000*S3)*jj))/(((T:R)/S3)^k):=
          (uP lT).mpr (by rw[← v8];exact mf.trans (y3 lF (by positivity)))
        _=_:=by rw[cast_mul,cast_mul,cast_mul,cast_pow,cast_pow,cast_pow,div_pow];push_cast;field_simp[v1.ne',mN]
    exact h1.trans (y2 (y0 om v1.le) Z)
  have nT:(F.card:R)-(U.card:R)<=((cF i.σ d∩F).card:R):=
    io F (cF i.σ d)
  rw[sub_div,sub_mul];linarith
|y ki rt =>
   dsimp only[kl];cases hki:dp[ki]? with
  |none=>simp
  |some k =>
   cases hew:p.fU[ki]? with
  |none=>simp
  |some jA =>
   dsimp only;by_cases jR:0<w/\jA*(S3^k)<=1000*w*(rt^k);swap
   . rw[uD jR];simp
   rw[uC jR];set val:=jv+a_ (4*p.rU*rt) S3;by_cases jy:val<=nn;swap
   . exact gM Z jy (cast_nonneg _)
   rw[cast_sub jy];have n8:(0:R)<d.card:=
     lt_of_lt_of_le (mul_pos (div_pos (by exact_mod_cast jR.1) v1) mL) v9
   obtain ⟨jl,hy₀,hy₀_min⟩:=d.exists_min_image (λ y=>(dt y)^k)
     (card_pos.mp (by exact_mod_cast n8))
   have m4:jA=dw dD j K false A p.rO k:=by
     rw[nQ,← lc] at hew;dsimp only[kh] at hew;rw[getElem?_map,hki] at hew;cases hew;rfl
   have oU:=m4 ▸ d_ jC Y h9 hN (lJ.trans jW) (kq?_mem hki).1 mV;have oh:((w:R)/S3*h5)*(dt jl)^k<=(jA:R)/cC*h5:=calc
     _<=(d.card:R)*(dt jl)^k:=y2 v9 (pow_nonneg (gd jl) k)
     _<=∑ y∈d,(dt y)^k:=by rw[← uQ,← sum_const];exact uO hy₀_min
     _<=_:=oU
   have n2:(0:R)<w:=(by exact_mod_cast jR.1);have v8:(cC:R)=1000*S3:=by exact_mod_cast kp
   have lz:(dt jl)^k<=((rt:R)/S3)^k:=by
     have h2:(w:R)/S3*(dt jl)^k<=(jA:R)/cC:=
       le_of_mul_le_mul_right (by linarith:((w:R)/S3*(dt jl)^k)*h5<=((jA:R)/cC)*h5) mL
     have h3:(jA:R)*(S3:R)^k<=1000*(w:R)*(rt:R)^k:=(by exact_mod_cast jR.2);have h4:(jA:R)/cC/((w:R)/S3)<=((rt:R)/S3)^k:=by
       rw[v8,div_pow,show (jA:R)/(1000*S3)/((w:R)/S3)=
           ((jA:R)*(S3:R)^k)/(1000*(w:R)*(S3:R)^k) by field_simp[v1.ne',n2.ne']]
       exact (y0 h3 (by positivity)).trans_eq (by field_simp[n2.ne',v1.ne'])
     exact ((uP (div_pos n2 v1)).mpr (by linarith)).trans h4
   have nL:=kY hy₀ ((pow_le_pow_iff_left₀ (gd jl) (by positivity)
     (by have:=(kq?_mem hki).2;omega)).mp lz)
   dsimp only[val];rw[cast_add];exact nL
|c lM =>
  dsimp only[kl];cases pT:p.cM[lM]? with
 |none=>simp
 |some td =>
  rcases td with ⟨tc,d_cov⟩;dsimp only;by_cases ma:a_ (p.rO*d_cov) S3<w;swap
  . rw[uD ma];simp
  rw[uC ma];set val:=jv+a_ (4*p.rU*tc) S3;by_cases jy:val<=nn;swap
  . exact gM Z jy (cast_nonneg _)
  rw[cast_sub jy];obtain ⟨htc130,hd_eq⟩:=hbaseCov lM tc d_cov (kW ▸ pT);have re:((d.filter (λ y=>(tc:R)/S3<=dt y)).card:R)<=
      ((a_ (p.rO*d_cov) S3:ℕ):R)/S3*h5:=
    (show ((d.filter (λ y=>(tc:R)/S3<=dt y)).card:R)<=
      (((cx N h6 A).filter (λ y=>(tc:R)/S3<=dt y)).card:R) by
      exact_mod_cast uz (uG _ lJ)).trans
      (hd_eq ▸ eO Y h9 kM hN htc130 jW mV)
  have rJ:(d.filter (λ y=>(tc:R)/S3<=dt y)).card<d.card:=by
    have pc:((a_ (p.rO*d_cov) S3:ℕ):R)<(w:R):=(by exact_mod_cast ma);exact_mod_cast (show ((d.filter (λ y=>(tc:R)/S3<=dt y)).card:R)<(d.card:R) by
      linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right pc v1) mL])
  have lX:0<(d.filter (λ y=>¬ (tc:R)/S3<=dt y)).card:=by have qo:=gE d (λ y=>(tc:R)/S3<=dt y);omega
  obtain ⟨jl,hy₀_f⟩:=card_pos.mp lX;rcases ux.mp hy₀_f with ⟨hy₀,hy₀_lt⟩;have nL:=kY hy₀ (le_of_lt (not_le.mp hy₀_lt));dsimp only[val];rw[cast_add];exact nL
open Classical in
open Classical in
lemma iE:∀ {d j j9 b_ Q rq m n W:ℕ} (kR:3<=m) (lK:m<=n) (pH:25000<=m*n) (_Y:d<=m*n) (pG:m*n<=j9) (_J:0<d) (np:j=Nat.sqrt d) (ua:j9<1009^Q) (pD:j9<(cy.take (rq+1)).prod) (i:y5 m n W) (x:uR) (ub:x⊆ej (m*n)) (_S:x.card=W) (_I:W=(b_*((m*n)/2))/10000) (A D:y4) (oe:cK A D=true) (cM:uk (ℕ × ℕ)) (tG:∀ (lM:ℕ) tc d_cov,cM[lM]?=some (tc,d_cov)-> 130000000<=tc/\d_cov=dc j9 tc (a_ (30*S3) d)) (_H:((if A=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d)<S3 /\ ((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d + (if D=ue\/D=ug then a_ (60*S3) (c4 D*d) else a_ (a_ (15*S3) j+a_ (90*S3) d) (c4 D)))<S3 /\ (D.1=true -> let jh:=if D=uf then ud else uf
       kg d (ke d b_ jh)<S3 /\
       ((if jh=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) d)<S3))
   {F:ℕ} {knots:uk kb}
   (sp:kn (kk d j b_ Q rq cM A D) F knots=true)
   (e:uR) (_P:e⊆cx (m*n) x A),
  ((e.card:R)/((cx (m*n) x A).card:R)-(F:R)/S3)*
       ((co m n i.ci i.ch i.cj i.ck D).card:R)<=
     ((cF i.σ e∩co m n i.ci i.ch i.cj i.ck D).card:R):=λ {d j j9 b_ Q rq m n W} hm jq hN Y kM J jC h5 lW i x h4 S I A D hcomp cM h3 H {F} {knots} kK e P=>by
 generalize hp:kk d j b_ Q rq cM A D=p at kK;have w:p=kk d j b_ Q rq cM A D:=hp.symm;have lc:p.rO=kd d b_ A:=us kj.rO w;have rE:p.rU=kf d j b_ D:=us kj.rU w;have nO:p.fC=kg d (kd d b_ A):=us kj.fC w;have oQ:p.u0=S3-kg d (kf d j b_ D) -
     a_ (a_ (a_ (15*S3) j+a_ (90*S3) d) (c4 D)*kf d j b_ D) S3:=
   us kj.u0 w
 have oP:p.u1=(S3/7) -
     a_ (a_ (a_ (15*S3) j+a_ (150*S3) d) (c4 D)*kf d j b_ D) S3 -
     a_ (30*kf d j b_ D) d:=
   us kj.u1 w
 have E:D.1=false->p.fL=p.eY/\p.dG=p.dY:=λ tj=>by
   rw[w];dsimp only[kk];have rH:¬ (D=uf\/D=ug):=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at tj ⊢
   rw[uD rH,uD rH];exact ⟨rfl,rfl⟩
 have mg:(if D.1=true then p.fL else p.eY)=p.fL:=by
   cases lN:D.1
   . rw[uD (by decide),(E lN).1]
   . rw[uC rfl]
 have kY:(if D.1=true then p.dG else p.dY)=p.dG:=by
   cases lN:D.1
   . rw[uD (by decide),(E lN).2]
   . rw[uC rfl]
 clear hp;set jj:=((co m n i.ci i.ch i.cj i.ck D).card:R);set B:=((cx (m*n) x A).card:R);have jx:(0:R)<S3:=ko;have L:0<=jj:=cast_nonneg _;have mL:0<=B:=cast_nonneg _;have nh:cx (m*n) x A⊆ce (m*n) true A:=by dsimp[cx];split_ifs <;> [exact uE;exact (λ _ h=>h)]
 have mV:(c4 A:R)/30*((m*n:ℕ):R)<=(kd d b_ A:R)/S3*B:=
   kw hN Y J h4 (S.trans I) A H.1
 have lb:(c4 D:R)/30*((m*n:ℕ):R)<=(kf d j b_ D:R)/S3*jj:=
   kz hm jq hN Y J jC i I D H.2.1
 have T:0<B:=gD (by omega:0< m*n) mL mV;have nd:0<jj:=gD (by omega:0< m*n) L lb;have nf:(e.card:R)/B<=1:=(div_le_one T).mpr (by dsimp only[B];exact_mod_cast uz P);dsimp only[kn] at kK;simp only[uo,uJ] at kK;rcases kK with ⟨heps_pos,hknots⟩;let ln:=((e.card:R)/B-(F:R)/S3)*jj <=
   ((cF i.σ e∩co m n i.ci i.ch i.cj i.ck D).card:R)
 have mn:∀ {q:ℕ},(q:R)/S3<=(e.card:R)/B->p.fC<q ->
     (((q-p.fC:ℕ):R)/S3)*B<=((e.filter (λ y=>¬ 7∣y)).card:R):=by
   intro q m_ jD;have qL:=nO ▸ gS Y J nh mL mV;have qo:=gE e (λ y=>7∣y)
   have sj:((e.filter (λ y=>7∣y)).card:R)<=(p.fC:R)/S3*B:=
     (by exact_mod_cast uz (uG _ P) :
       ((e.filter (λ y=>7∣y)).card:R)<=_).trans qL
   have ta:(q:R)/S3*B<=(e.card:R):=(uP T).mp m_
   have:((e.filter (λ y=>¬ 7∣y)).card:R)=(e.card:R)-((e.filter (λ y=>7∣y)).card:R):=by
     have:(e.filter (λ y=>¬ 7∣y)).card=e.card-(e.filter (λ y=>7∣y)).card:=by omega
     rw[this,cast_sub (card_filter_le _ _)]
   rw[cast_sub jD.le,sub_div,sub_mul];linarith
 have kQ:∀ (q:ℕ) (kc:kb),(q:R)/S3<=(e.card:R)/B ->
     ∃ k:ℕ,km p F q kc=min S3 (k+F)/\
       (k:R)/S3*jj<=((cF i.σ e∩co m n i.ci i.ch i.cj i.ck D).card:R):=by
   intro q kc m_;have hu:=iM hm jq hN Y J jC i D lb;rcases hu with ⟨h6,U,hU_disj,h18,h19⟩;rw[← oQ] at h18;rw[← oP] at h19;have G:=iF hN i D;dsimp only at G;have K:=gO i D;set U7:=cq m n (cr i.ci i.ch i.cj i.ck D) (cO i.eC i.eD i.eB i.eA D);set Un7:=cq m n (cO i.eC i.eD i.eB i.eA D+m) (dW (m*n) i.ci i.ch i.cj i.ck m D);have Z:∀ {qh:uh (uT m n)} {jW:ℕ} (nG:ka)
       (ot:qh⊆co m n i.ci i.ch i.cj i.ck D)
       (mc:(jW:R)/S3*jj<=(qh.card:R)),
       ((if p.fC<q then kl (q-p.fC) p.rO p.rU p.eX p.fL p.dG p.fU p.cM jW nG else 0:ℕ):R)/S3*jj <=
         ((cF i.σ e∩qh).card:R):=by
     intro qh jW nG ot mc;by_cases jD:p.fC<q
     . rw[uC jD];set rp:=e.filter (λ y=>¬ 7∣y)
       have hh:=il hm jq hN Y kM J jC h5 lW i x h4 S I
         A D hcomp cM h3 H ((uF _ _).trans P) ot D.1 id
         (λ u hu=>K.1 u (ot hu))
         (λ u hu=>K.2.1 u (uy.mpr ⟨ot (uy.mp hu).1,(uy.mp hu).2⟩))
         (uq λ y hy=>(ux.mp hy).2)
         (mn m_ jD) mc p w nG
       dsimp only at hh;rw[mg,kY] at hh;have lV:cF i.σ rp⊆cF i.σ e:=λ u hu=>by rcases ux.mp hu with ⟨kS,y,hy,jH⟩;exact ux.mpr ⟨kS,y,(ux.mp hy).1,jH⟩
       exact hh.trans (by exact_mod_cast uz (inter_subset_inter_right lV))
     . rw[uD jD];simp
   cases kc with
  |s c0 c1 =>
     set h0:=kl q p.rO p.rU p.eX p.eY p.dY p.fU p.cM p.u0 c0;set h1:=if p.fC<q then kl (q-p.fC) p.rO p.rU p.eX p.fL p.dG p.fU p.cM p.u1 c1 else 0;refine ⟨h0+h1,rfl,?_⟩;have sY:(h0:R)/S3*jj<=((cF i.σ e∩Un7).card:R):=by
       have h:=il hm jq hN Y kM J jC h5 lW i x h4 S I
         A D hcomp cM h3 H P U false (λ h=>absurd h (by decide))
         (λ u hu v jY h8=>by rcases G u hu v jY h8 with ⟨h1|h2,_⟩;exact .inl h1;exact .inr (.inl h2))
         (λ u hu v jY h8=>(G u (uy.mp hu).1 v jY h8).1)
         (ur λ u hu v jY h8=>(G u hu v jY h8).2)
         ((uP T).mp m_) h18 p w c0
       dsimp only at h;exact h
     have qJ:=Z c1 h6 h19;have m8:Disjoint (cF i.σ e∩U7) (cF i.σ e∩Un7):=
       uH.mpr λ u h1 h2=>uH.mp hU_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
     have na:(cF i.σ e∩U7).card+(cF i.σ e∩Un7).card<=(cF i.σ e∩co m n i.ci i.ch i.cj i.ck D).card:=by rw[← uA m8];exact uz (union_subset (inter_subset_inter_left h6) (inter_subset_inter_left U))
     calc (((h0+h1:ℕ):R)/S3*jj)
        =(h0:R)/S3*jj+(h1:R)/S3*jj:=by rw[cast_add,add_div,add_mul]
       _<=((cF i.σ e∩Un7).card:R)+((cF i.σ e∩U7).card:R):=add_le_add sY qJ
       _<=_:=by rw[add_comm];exact_mod_cast na
  |a ca=>exact ⟨_,rfl,Z ca (λ _ h=>h) (by rw[div_self jx.ne',one_mul])⟩
 by_cases hG:ln
 . exact hG
 . have o0:ln\/(F<S3/\(F:R)/S3<=(e.card:R)/B):=by
     have h9:0<(e.card:R)/B-(F:R)/S3:=by by_contra jZ;push Not at jZ;exact hG ((mul_nonpos_of_nonpos_of_nonneg jZ L).trans (cast_nonneg _))
     exact .inr ⟨by exact_mod_cast (div_lt_one jx).mp (by linarith:(F:R)/S3<1),le_of_lt (sub_pos.mp h9)⟩
   have o5:∀ (ks:uk kb) (q:ℕ),
       (ln\/(q<S3/\(q:R)/S3<=(e.card:R)/B))->
       (ln\/(ks.foldl (km p F) q<S3/\((ks.foldl (km p F) q:ℕ):R)/S3<=(e.card:R)/B)):=by
     intro ks;induction ks with
    |nil=>exact λ _ hc=>hc
    |cons kc ks' ih =>
       intro q hc;apply ih;rcases hc with hg|⟨_,hcur_le⟩
       . exact .inl hg
       . obtain ⟨k,hstep_eq,h7⟩:=kQ q kc hcur_le;rw[hstep_eq];by_cases n9:S3<=k+F
         . have m7:1-(F:R)/S3<=(k:R)/S3:=by
             rw[sub_le_iff_le_add,← add_div,one_le_div jx];exact_mod_cast n9
           exact .inl ((y2 (sub_le_sub_right nf _) L).trans
             ((y2 m7 L).trans h7))
         . have lJ:k+F<S3:=by omega
           rw[min_eq_right lJ.le];refine .inr ⟨lJ,?_⟩;by_contra hgt;push Not at hgt;have h2:(e.card:R)/B-(F:R)/S3<(k:R)/S3:=by
             have:(e.card:R)/B<((k:R)+(F:R))/S3:=by exact_mod_cast hgt
             rw[add_div] at this;linarith
           exact hG (le_of_lt ((mul_lt_mul_of_pos_right h2 nd).trans_le h7))
   rcases o5 knots F o0 with hg|⟨jD,_⟩
   . exact hg
   . exfalso;omega
structure fr where
 ct:ℕ
 da:ℕ
 et:ℕ
 cz:ℕ
 b_:ℕ
 ef:ℕ
 dZ:ℕ
 d9:ℕ
 ek:ℕ
 dN:ℕ
 dM:ℕ
 rq:ℕ
 eT:uS
 fH:uk (ℕ × uk kb)
def gC (c e b_:ℕ) (A D:y4):uj:=
 decide (((if A=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c)<S3) &&
 decide (((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c +
  (if D=ue\/D=ug then a_ (60*S3) (c4 D*c)
   else a_ (a_ (15*S3) e+a_ (90*S3) c) (c4 D)))<S3) &&
 (!D.1 ||
  let d:=if D=uf then ud else uf
  decide (kg c (ke c b_ d)<S3) &&
  decide (((if d=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c)<S3))
lemma iD {c d b_:ℕ} {A D:y4} (h:gC c d b_ A D=true) : ((if A=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c)<S3 /\ ((if D=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c + (if D=ue\/D=ug then a_ (60*S3) (c4 D*c) else a_ (a_ (15*S3) d+a_ (90*S3) c) (c4 D)))<S3 /\ (D.1=true -> let jh:=if D=uf then ud else uf
     kg c (ke c b_ jh)<S3 /\
     ((if jh=ud then a_ (15*((b_*S3)/10000)) 8 else 0)+a_ (30*S3) c)<S3):=by
 dsimp only[gC] at h;simp only[uo,Bool.or_eq_true,Bool.not_eq_true',uJ] at h;refine ⟨h.1.1,h.1.2,λ e=>?_⟩;rcases h.2 with hF|⟨h3,h4⟩
 . simp[e] at hF
 . exact ⟨h3,h4⟩
def fP (h d b_ e j:ℕ) (c:uk (ℕ × ℕ)) (A D:y4) (i:ℕ × uk kb):uj:=
 gC h d b_ A D && decide (i.1<=S3) &&
 kn (kk h d b_ e j c A D) i.1 i.2
def fq (r:fr):uj:=
 match r.fH with
|[p0,p1,p2,p3,p4,p5,p6,p7,p8] =>
 dB r.ct r.da r.et r.cz r.b_ r.ef r.dZ r.d9 r.ek r.dN &&
 decide (r.cz<1009^r.dM) &&
 decide (r.cz<(cy.take (r.rq+1)).prod) &&
 r.eT.all (λ h=>decide (130000000<=h)) &&
 let c:=r.eT.map (λ h=>(h,dc r.cz h (a_ (30*S3) r.ct)))
 let e:=(r.b_*S3)/10000
 decide (15*e<=3*S3) &&
 fP r.ct r.da r.b_ r.dM r.rq c ud ud p0 &&
 fP r.ct r.da r.b_ r.dM r.rq c ud uf p1 &&
 fP r.ct r.da r.b_ r.dM r.rq c ud ue p2 &&
 fP r.ct r.da r.b_ r.dM r.rq c ud ug p3 &&
 fP r.ct r.da r.b_ r.dM r.rq c uf ud p4 &&
 fP r.ct r.da r.b_ r.dM r.rq c uf ue p5 &&
 fP r.ct r.da r.b_ r.dM r.rq c ue ud p6 &&
 fP r.ct r.da r.b_ r.dM r.rq c ue uf p7 &&
 fP r.ct r.da r.b_ r.dM r.rq c ug ud p8 &&
 let d:=
  a_ ((3*S3-15*e)*p0.1) (15*S3)+
  a_ (3*p1.1) 15+a_ p2.1 15+a_ p3.1 15 +
  a_ (3*p4.1) 15+a_ p5.1 15 +
  a_ p6.1 15+a_ p7.1 15+a_ p8.1 15
 decide (d+a_ (4*S3) r.da+a_ (104*S3) r.ct<=e)
|_=>false
lemma iC (g:y4->y4->R) : (∑ A:y4,∑ D:y4,if cK A D=true then g A D else 0)= g ud ud+g ud uf+ g ud ue+g ud ug+ g uf ud+g uf ue+ g ue ud+g ue uf+ g ug ud:=by simp only[dU,cK];norm_num;ring
lemma iB {N d c:ℕ} {e:R} (j:e=(N:R)/2*((c:R)/15)) : ((d:R)/S3)*e<=((a_ (c*d) 15:ℕ):R)/S3*((N:R)/2):=by
 have i:(0:R)<S3:=ko;have h:=cJ (a:=c*d) (b:=15) (by decide);rw[j]
 calc ((d:R)/S3)*((N:R)/2*((c:R)/15))
   =(((c*d:ℕ):R)/15)/S3*((N:R)/2):=by rw[cast_mul];ring
  _<=_:=y2 (y0 h i.le) (div_nonneg (cast_nonneg N) (by norm_num))
lemma iA {N W d c:ℕ} (rT:((d:R)/S3)*((N:R)/2)-2<=(W:R)) (h:15*d<=3*S3) (j:c<=S3) : ((c:R)/S3)*((N:R)/2*((3:R)/15)-(W:R))<= ((a_ ((3*S3-15*d)*c) (15*S3):ℕ):R)/S3*((N:R)/2)+2:=by
 have e:(0:R)<S3:=ko;have i:=cJ (a:=(3*S3-15*d)*c) (b:=15*S3)
  (Nat.mul_pos (by decide) (by norm_num[S3]:0<S3))
 have rG:(c:R)/S3<=1:=(div_le_one e).mpr (by exact_mod_cast j);have qz:0<=(c:R)/S3:=div_nonneg (cast_nonneg _) e.le;have oV:(N:R)/2*((3:R)/15)-(W:R)<=
   (((3*S3-15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2)+2:=by
  rw[cast_sub h];have rL:((3*(S3:R)-15*(d:R))/(15*(S3:R)))*((N:R)/2)=
    (N:R)/2*((3:R)/15)-((d:R)/S3)*((N:R)/2):=by
   field_simp[e.ne']
  push_cast;linarith
 have h1:((c:R)/S3)*((N:R)/2*((3:R)/15)-(W:R))<=
   ((c:R)/S3)*((((3*S3-15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2))+((c:R)/S3)*2:=by
  calc _<=((c:R)/S3)*((((3*S3-15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2)+2):=by gcongr
   _=_:=by ring
 have h2:((c:R)/S3)*((((3*S3-15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2))<=((a_ ((3*S3-15*d)*c) (15*S3):ℕ):R)/S3*((N:R)/2):=by
  rw[show ((c:R)/S3)*((((3*S3-15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2))=((((3*S3-15*d)*c:ℕ):R)/((15*S3:ℕ):R))/S3*((N:R)/2) by rw[cast_mul,cast_mul];push_cast;ring]
  exact y2 (y0 i e.le) (div_nonneg (cast_nonneg N) (by norm_num))
 linarith
def fX (i h q k u c d e j:ℕ) (A D:y4):R:=
 match A,D with
|(false,false),(false,false)=>(i:R)/S3
|(false,false),(true,false)=>(h:R)/S3
|(false,false),(false,true)=>(q:R)/S3
|(false,false),(true,true)=>(k:R)/S3
|(true,false),(false,false)=>(u:R)/S3
|(true,false),(false,true)=>(c:R)/S3
|(false,true),(false,false)=>(d:R)/S3
|(false,true),(true,false)=>(e:R)/S3
|(true,true),(false,false)=>(j:R)/S3
|_,_=>0
lemma iz:∀ {d c b_ m n I H S K L P F E J:ℕ} (_v8:m<=n) (_v9:d<=m*n) (_Q:0<d) (_q:0<c) (_B:c*c<=d) (_x:b_<=1999) (_G:15*((b_*S3)/10000)<=3*S3) (_v7:I<=S3) (_k:a_ ((3*S3-15*((b_*S3)/10000))*I) (15*S3)+ a_ (3*H) 15+a_ S 15+a_ K 15 + a_ (3*L) 15+a_ P 15 + a_ F 15+a_ E 15+a_ J 15 + a_ (4*S3) c+a_ (104*S3) d<=(b_*S3)/10000), (∑ A:y4,∑ D:y4, if cK A D=true then fX I H S K L P F E J A D*cP (m*n) ((b_*((m*n)/2))/10000) A D else 0)+2*(m:R)+48<=(((b_*((m*n)/2))/10000:ℕ):R):=λ {d c b_ m n I H S K L P F E J} v8 v9 Q q B x G v7 k=>by
 set N:=m*n;set W:=(b_*(N/2))/10000;set j:=(b_*S3)/10000;have h9:(0:R)<S3:=ko;have v:((j:R)/S3)*((N:R)/2)-2<=(W:R):=by
   have h1:(j:R)/S3<=(b_:R)/10000:=by rw[div_le_div_iff₀ h9 (by norm_num)];exact_mod_cast uM (b_*S3) 10000
   have h2:(b_:R)*((N/2:ℕ):R)<10000*((W:R)+1):=by
    have v1:b_*(N/2)<10000*(W+1):=by
     have:=Nat.div_add_mod (b_*(N/2)) 10000
     have:=mod_lt (b_*(N/2)) (by decide:0<10000);omega
    exact_mod_cast v1
   have h3:(N:R)/2<=((N/2:ℕ):R)+1/2:=by
    have:N<=2*(N/2)+1:=by omega
    have:(N:R)<=2*((N/2:ℕ):R)+1:=by exact_mod_cast this
    linarith
   have h4:(b_:R)/10000*((N:R)/2)<=(b_:R)/10000*(((N/2:ℕ):R)+1/2):=
    y3 h3 (by positivity)
   have h5:(b_:R)/10000*(((N/2:ℕ):R)+1/2)<(W:R)+1+(b_:R)/20000:=by have t0:(b_:R)/10000*((N/2:ℕ):R)<(W:R)+1:=(by linarith);linarith
   have h6:(b_:R)/20000<=1:=by
    have:(b_:R)<=1999:=by exact_mod_cast x
    linarith
   have h7:((j:R)/S3)*((N:R)/2)<=(b_:R)/10000*((N:R)/2):=
    y2 h1 (div_nonneg (cast_nonneg N) (by norm_num:(0:R)<=2))
   linarith
 have h:=iC (λ A D=>fX I H S K L P F E J A D*cP N W A D);dsimp only[fX] at h;have v4:=iA v G v7;have v3:cP N W ud ud=(N:R)/2*((3:R)/15)-(W:R):=by dsimp[cP,dg,Mp];simp;norm_num
 rw[← v3] at v4;have e:∀ (A D:y4) (nw pe:ℕ),cP N W A D=(N:R)/2*((nw:R)/15)->
    ((pe:R)/S3)*cP N W A D<=((a_ (nw*pe) 15:ℕ):R)/S3*((N:R)/2):=
   λ _ _ _ _ hM=>iB hM
 have nI:=e ud uf 3 H (by dsimp[cP,dg,Mp];simp;norm_num);have Z:=e ud ue 1 S (by dsimp[cP,dg,Mp];simp;norm_num);have T:=e ud ug 1 K (by dsimp[cP,dg,Mp];simp;norm_num);have v6:=e uf ud 3 L (by dsimp[cP,dg,Mp];simp;norm_num);have U:=e uf ue 1 P (by dsimp[cP,dg,Mp];simp;norm_num);have h8:=e ue ud 1 F (by dsimp[cP,dg,Mp];simp;norm_num);have Y:=e ue uf 1 E (by dsimp[cP,dg,Mp];simp;norm_num);have v5:=e ug ud 1 J (by dsimp[cP,dg,Mp];simp;norm_num);have y:2*(m:R)<=((a_ (4*S3) c:ℕ):R)/S3*((N:R)/2):=by
   have w:m*c<=N:=by
    have h1:(m*c)*(m*c)<=N*N:=by
     calc (m*c)*(m*c)=(m*m)*(c*c):=by ring
      _<=(m*n)*N:=Nat.mul_le_mul (Nat.mul_le_mul_left m v8) (B.trans v9)
    by_contra v1;have:N+1<=m*c:=by omega
    nlinarith
   exact k8 q (by omega) (by rw[show (2:R)*(2*m)*c=4*((m*c:ℕ):R) by rw[cast_mul];ring];exact y3 (by exact_mod_cast w) (by norm_num))
 have v2:(52:R)<=((a_ (104*S3) d:ℕ):R)/S3*((N:R)/2):=
   k8 Q (by omega) (by exact_mod_cast (by omega:2*52*d<=104*N))
 have i:((a_ ((3*S3-15*j)*I) (15*S3)+
    a_ (3*H) 15+a_ S 15+a_ K 15 +
    a_ (3*L) 15+a_ P 15 +
    a_ F 15+a_ E 15+a_ J 15 +
    a_ (4*S3) c+a_ (104*S3) d:ℕ):R)/S3*((N:R)/2)<=(j:R)/S3*((N:R)/2):=
   y2 (y0 (by exact_mod_cast k) h9.le)
    (div_nonneg (cast_nonneg N) (by norm_num))
 simp only[cast_add,add_div,add_mul,one_mul] at i Z T U h8 Y v5;have u:(∑ A:y4,∑ D:y4,
    if cK A D=true then fX I H S K L P F E J A D*cP N W A D else 0)<=
    ((a_ ((3*S3-15*j)*I) (15*S3):ℕ):R)/S3*((N:R)/2)+
    ((a_ (3*H) 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ S 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ K 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ (3*L) 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ P 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ F 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ E 15:ℕ):R)/S3*((N:R)/2)+
    ((a_ J 15:ℕ):R)/S3*((N:R)/2)+2:=by
   dsimp only[fX];rw[h];linarith only [v4,nI,Z,T,v6,U,h8,Y,v5]
 linarith only [u,y,v2,i,v]
set_option maxHeartbeats 800000 in
open Classical in
open Classical in
lemma fB:∀ (r:fr) (_u:fq r=true) {m n:ℕ} (kR:3<=m) (uc:m<=n) (rl:r.ct<=m*n) (tz:m*n<=r.cz), ∃ f:uT m n ≃ Fin (m*n), ∀ p q:uT m n,un m n p q->ul ((f p:ℕ)+1) ((f q:ℕ)+1):=λ r u {m n} hm h1 jG j0=>by
 dsimp only[fq] at u;have ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,hps⟩ :
     ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8,r.fH=[p0,p1,p2,p3,p4,p5,p6,p7,p8]:=by
   match h:r.fH with
  |[p0,p1,p2,p3,p4,p5,p6,p7,p8]=>exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,rfl⟩
  |[]|[_]|[_,_]|[_,_,_]|[_,_,_,_]|[_,_,_,_,_]|[_,_,_,_,_,_]|[_,_,_,_,_,_,_]|[_,_,_,_,_,_,_,_]|_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
     rw[h] at u;simp at u
 rw[hps] at u;dsimp only at u;simp only[uo,uJ,and_assoc] at u;rcases u with ⟨h7,hrtail,lW,P,hw_le,
   J,h4,h2,T,Z,h3,h5,S,h6,L⟩
 have B:25000<=r.ct/\r.da=Nat.sqrt r.ct/\r.da*r.da<=r.ct/\r.b_<=1999:=by
   have E:=h7;dsimp only[dB] at E;simp only[uJ] at E;exact ⟨E.1,eH E.2.2.1 E.2.2.2.1,E.2.2.1,
     E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
 obtain ⟨hNlo25,jC,hsq_le,h8⟩:=B;have rD:=eN hm h1 jG j0 h7;dsimp only at rD;rcases rD with ⟨hN,mj,hm2W,mi,hWEw,hWOw,hEhi⟩;set N:=m*n;set W:=(r.b_*(N/2))/10000;obtain ⟨k,I,y⟩:=exists_subset_card_eq hWOw;obtain ⟨i⟩:=k9 hm h1 hN mi hm2W hWEw hEhi;set j:=r.eT.map (λ tc=>(tc,dc r.cz tc (a_ (30*S3) r.ct)))
 have H:0<r.ct:=(by omega);have K:∀ (lM:ℕ) tc G,j[lM]?=some (tc,G)->
     130000000<=tc/\G=dc r.cz tc (a_ (30*S3) r.ct):=by
   intro lM tc G v;dsimp only[j] at v;rw[getElem?_map] at v;cases nH:r.eT[lM]? with
  |none=>rw[nH] at v;cases v
  |some tc' =>
     rw[nH] at v;cases v;exact ⟨uJ.mp (all_eq_true.mp P _ (List.mem_of_getElem? nH)),rfl⟩
 dsimp only[fP] at J h4 h2 T Z h3 h5 S h6;simp only[uo,uJ] at J h4 h2 T Z h3 h5 S h6;let ε:y4->y4->R:=fX p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1;have jx:(0:R)<S3:=ko;have hε_bounds:∀ A D,cK A D=true->0<=ε A D/\ε A D<=1:=λ A D _=>by
   have hb:∀ {x:ℕ},x<=S3->0<=(x:R)/S3/\(x:R)/S3<=1:=λ hx =>
     ⟨div_nonneg (cast_nonneg _) jx.le,(div_le_one jx).mpr (by exact_mod_cast hx)⟩
   rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp only[ε,fX] <;>
     first |exact ⟨le_rfl,zero_le_one⟩|exact hb J.1.2|exact hb h4.1.2|exact hb h2.1.2 |
       exact hb T.1.2|exact hb Z.1.2|exact hb h3.1.2|exact hb h5.1.2|exact hb S.1.2|exact hb h6.1.2
 have U:∀ D A:y4,cK A D=true->∀ F⊆cx N k A,
     ((F.card:R)/((cx N k A).card:R) - ε A D)*((co m n i.ci i.ch i.cj i.ck D).card:R)<=
       ((cF i.σ F∩co m n i.ci i.ch i.cj i.ck D).card:R):=λ D A d F e=>by
   have w:∀ {A' D':y4} {pr:ℕ × uk kb},gC r.ct r.da r.b_ A' D'=true ->
       kn (kk r.ct r.da r.b_ r.dM r.rq j A' D') pr.1 pr.2=true ->
       cK A' D'=true->F⊆cx N k A' ->
       ((F.card:R)/((cx N k A').card:R)-(pr.1:R)/S3)*((co m n i.ci i.ch i.cj i.ck D').card:R)<=
         ((cF i.σ F∩co m n i.ci i.ch i.cj i.ck D').card:R):=
     λ {A' D' _} hso hcp me pZ=>iE hm h1 hN jG j0 H jC hrtail lW i k I y rfl A' D' me j K (iD hso) hcp F pZ
   rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp only[ε,fX] <;> [
     exact w J.1.1 J.2 d e;exact w h2.1.1 h2.2 d e;exact w h4.1.1 h4.2 d e;exact w T.1.1 T.2 d e;exact w h5.1.1 h5.2 d e;exact absurd d (by decide);exact w S.1.1 S.2 d e;exact absurd d (by decide);exact w Z.1.1 Z.2 d e;exact w h3.1.1 h3.2 d e;exact absurd d (by decide);exact absurd d (by decide);exact w h6.1.1 h6.2 d e;exact absurd d (by decide);exact absurd d (by decide);exact absurd d (by decide)]
 have Y:0<r.da:=(by rw[jC];exact sqrt_pos.mpr H);have Q:=iz h1 jG H Y hsq_le h8 hw_le J.1.2 L;have mr:=ea hm h1 hN mi I y mj i.dI i.ei
   (ci:=i.ci) (ch:=i.ch) (cj:=i.cj) (ck:=i.ck)
   (by have:=i.dk;omega)
   (by have:=i.eF;have:=i.eo;omega)
   (by have:=i.ev;have:=i.en;omega)
   (by have:=i.eu;have:=i.eE;omega)
   i.dk
   (i.dm ue) i.fo
   (i.dm ud) (i.dm uf) (i.dm ug)
   i.σ i.eh ε hε_bounds U Q
 exact df i.σ mr
def gb:ℕ->ℕ->uk kb->uk kb
|0,_,a=>a
|f+1,n,a =>
  if n=0 then a else
  let v:=(n/16)%16
  match n%16 with
 |1=>gb f (n/256) (.s (.x v) .n :: a)
 |2=>gb f (n/256) (.a (.x v) :: a)
 |3=>gb f (n/256) (.s (.c v) .n :: a)
 |4=>gb f (n/256) (.a (.c v) :: a)
 |5=>gb f (n/68719476736) (.s (.y v ((n/256)%268435456)) .n :: a)
 |6=>gb f (n/68719476736) (.a (.y v ((n/256)%268435456)) :: a)
 |_=>a
def dK (n:ℕ):uk kb:=gb 50 n []
end
def r1:fr:=⟨25000,158,447,28500,655,111,109,76,119,117,2,3,[130000000,132000000,134000000,140000000,154000000,156000000,158000000,162000000,168000000,170000000,172000000,176000000,188000000,190000000],[(68670821,dK 0x33440474e948616706954c166de1258166c33403066aefccf066a03c5f06695b5780668e50c0066892e3906685a454066833760066818f4c066806e660667fa9ed0667f24770667ec9e10667e8c6d0667e62c10667e46800667e33590611111111111111111111111121211222323242),(38401866,dK 0x730304729f69f166dc804416111111213122223242424242424242),(40766031,dK 0x63b4046e07a481665bc2b0061121211212223242424242424242),(84953062,dK 0x1304747acab16705fb9b166e5af3e166d6a0f7166cda2ce066c79701066c38f65066c0e3cd066bf2090066bdf774066bd3427066bcb3eb066bc5fc7066bc2899066bc046c066bbecb5066bbdd2a06111111111111111111111111212112123242),(25810773,dK 0x9383530324740fef3166bea5321611112112224252),(12579069,dK 0xc353a4046852a67162112324252525252),(25810773,dK 0x938353032474e6425166d34ad91668512a00611112122325252),(11313096,dK 0xd37303046d7043b161121224252525252),(25810773,dK 0x9383530324733678f166a9f7ee1611112112324252)]⟩
def r2:fr:=⟨28500,168,477,32000,653,112,111,78,120,119,2,3,[130000000,132000000,138000000,140000000,148000000,150000000,154000000,160000000,162000000,170000000,172000000,188000000,190000000],[(53006313,dK 0x43031476cd3211671e0e36166ee561e166cab79d066aea8b7066997d100668a06700667efeb506677424706671e5ad0666e36230666bb13206669fa0e06668cfd40666805a9066677cc706667202c06666e18f06666b73d066669aa4061111111111111111111111212112122232324242),(36640181,dK 0x83030470ffe5b166a28a2e0611112112223242424242424242),(38882326,dK 0x7303046bf8bba061111211212223242424242424242),(65467756,dK 0x331475faec6167152fe1166ee66f4166d64726066c54aca066b99ffc066b1bf00066ac7c7f066a90077066a6b482066a53245066a4351a066a38f66066a3230b066a2dc3c066a2adfa066a28fc5066a27c0b0611111111111111111111111111212112122242),(24148231,dK 0xa3937303046f9a5011667be5e606112112324252),(12090983,dK 0xb343246a94549162112325252525252),(24148231,dK 0xa393730304706f15316686a55e06112112224252),(10886021,dK 0xc36354785cbc516111112325252525252),(24148231,dK 0xa3937303046ec25341666c2edc16112112324252)]⟩
def r3:fr:=⟨32000,178,505,46000,632,116,112,79,124,120,2,3,[130000000,132000000,134000000,138000000,144000000,148000000,150000000,152000000,160000000,162000000,164000000,166000000,172000000,174000000,188000000,190000000],[(46699327,dK 0x730304743c831166f28970066ae35030667a74d2066563e9e0611111121211222223242424242424242),(34230256,dK 0x9303046f967281611112112223242424242424242),(36335127,dK 0x83d40469e0f5406112112122232424242424242),(47423829,dK 0x63b404751d7f816710959d166ea4a8c066cd9f3c066b90c0f066aab901066a0f55e0669a65e206696085506693257a066913f120668fffc10668f2e840668ea5930668e4c050668e117c0668deb3d0668dd2410611111111111111111111111121213112223242),(21013804,dK 0xc3a32334741a37616695081e16112112324252),(11724918,dK 0xe3430464328990621224252525252),(21013804,dK 0xc3a3233474fd50f166a2149f06112112324252),(10558088,dK 0xf353146b2b0030611123252525252),(21013804,dK 0xc3a3233473339781667fd2aa16112112325252)]⟩
def r4:fr:=⟨46000,214,606,75000,608,122,116,83,130,124,2,4,[130000000,134000000,138000000,154000000,160000000,162000000,164000000,174000000,176000000,188000000,190000000],[(42039631,dK 0x33030470aa54a0666b9213061111211222223242424242424242),(30867040,dK 0x53030469a7ee30611211222424242424242),(32834635,dK 0x43547bc0b9a1664e50d40611121232424242424242),(29013838,dK 0x6303047273e44166ab800f0665531da0611112112122242424252525252),(15362685,dK 0x83735303046b925ad1611211232525252),(11137690,dK 0x9313045f9053b0612224252525252),(15362685,dK 0x83735303046bb5c740611211232525252),(10024244,dK 0xa323041121224252525252),(15362685,dK 0x83735303046aadb9a1611212232525252)]⟩
def r5:fr:=⟨75000,273,774,140000,583,129,122,89,137,130,2,4,[130000000,152000000,154000000,162000000,170000000,178000000,180000000,182000000,184000000,202000000,204000000],[(37029124,dK 0x1303046a6acd906111112123232424242424242),(27183516,dK 0x430304639915406111222424242424242),(29036717,dK 0x332471e61ac0611021232424242424242),(24964249,dK 0x5303046a071ee061121122242425252525252),(21311232,dK 0x635323030464164a40611123252),(12907002,dK 0x9383037a59e01161112325252),(21311232,dK 0x635323030464164a40611123252),(12594322,dK 0xa39373037a31d12161112325252),(21311232,dK 0x635323030464164a40611123252)]⟩
def r6:fr:=⟨140000,374,1058,300000,552,138,129,96,146,137,2,4,[],[(52922422,dK 0xaf25cea35af1ce0135af0122b35aeaba2d35adaa1fb35aad4bc335a28ec6c25911a1d61578d321415609e2890568ad8430611122232),(27229274,dK 0xc56949a45c54e54a45c4c615745c23a7be45b87ee3b359e07c0d2578db45d157949fb016112122324242),(27351295,dK 0xc543a4145c53115545c4d452245c315cb145bbf45b545a692a3d2581f663e1583ac1ce1660f31bf062112324242),(31713563,dK 0xc07561545c066ccd45c0294e145bf2bb4645bb6dcb345af2d1d53594b00321573a229b0578c8c03160121123242),(37845143,dK 0xaf2641345af1d78545aefdb3c45ae82a0435ac88fbc35a59c4293593c79a62577ec13b157af1bcb1601123252),(17658213,dK 0xc542de855c528d2855c492ef255c17aff655b2a93b5458e7d607258b6f16b265fe8afd06123252),(41742203,dK 0xaf254de35af17ffb35aee3b9c35ae19d6635ab3e11235a2946a9258edb2a3257318d811575acbac1611124252),(20457081,dK 0xc56ab7655c55717f55c4f3ff755c2ecfdf45b8b0ba0459a25e2525708bf9305685db3a06213252),(32971909,dK 0xaf24c9f45af149cc45aed1bb245adc46ae45a9ef0a8459dc42803585e90a1256aa5268056d9a67c1611124252)]⟩
def r7:fr:=⟨300000,547,1549,1000000,507,152,138,105,160,146,2,4,[],[(47019633,dK 0xb28d41135b285b3535b26b14235b20dfd435b0d12e335acf560c35a17e21e2589a5905156b506dd056f566370611022232),(25071018,dK 0xc79217b55c77e8c745c71220c45c4d46a645bb48d94459f63016257672cdc057227d94061112324242),(25132029,dK 0xc77d6c845c75d01645c6ac0cd45c32bc8345b57af18359474dcc156ae1f340567652cb061112324242),(27755491,dK 0xc43742545c422fe745c3bfc9b45c1ed14a45baad31045a48637b257f0cdf0155cb8737050121224252),(33376105,dK 0xb28b8f545b27bad945b23a47045b133ada45ad0502d359fc03b3358412aed15638a7aa0561e7f9306022252),(16071933,dK 0xc77cbe355c7525da55c64702055c07dcdd45a8575a3357bc95b01571714ea1611225252),(37372310,dK 0xb28c8dc35b27ff1235b2482a135b15646935ad8ee6035a1640312586ae33815653421105629f9a106022252),(18687770,dK 0xc7917d055c77a69e55c6fa4ac55c46372555b754f244593538a52565a71560501124252),(29029091,dK 0xb28b40645b27787445b21a66c45b073dc245aa164b5359776c1a257860d821577f28e41611123252)]⟩
def r8:fr:=⟨1000000,1000,2828,2100000,486,161,152,119,169,160,3,5,[],[(45097794,dK 0xb39c57235b38ee8135b35daa835b2abd8235b04a40335a896e0f2595a9aac1578178c9055aebeb1050111123242),(24064341,dK 0xc87069555c85e9b755c81154855c672fdf45bed1c4a45a5d7473257bcf86d157636bd8061112324242),(24087220,dK 0xc86a51155c855fad55c7fe41155c6248cb45bdaec6245a30b7b42578ffd6f0573108b206111232424242),(25559104,dK 0xc69fe9a45c68813445c60820a45c37da1f45b91e387359c2007c2571f99dd056cddad60611123242),(31995737,dK 0xb39cf8745b38feab45b357c9e45b26bc8c45ae994ea35a1a370e3585564381562e9c71055fca5e406022252),(15446574,dK 0xc869b6155c845ef755c75915055c20b58155aa8b3c0357cb1ee715707da870611225252),(35961436,dK 0xb39bd5735b388a7f35b330caf35b1aab3135abb827c3599d178d2579d9bc915789577c1611124252),(18009024,dK 0xc86fa0f55c85349755c7b073555c44e99445b419b08358b68500155d8e9d30511224252),(27801249,dK 0xb39cd2045b38d0da45b33f31245b1cbb9445abd577c45998bc6a25795539d1577b83c21601123252)]⟩
def r9:fr:=⟨2100000,1449,4098,4000000,469,168,161,128,176,169,3,5,[],[(43442878,dK 0xb4c4ad435b4ba1be35b491c4935b3f9afb35b1d612335aade8002598d1a93257ae9fbe155bff4ea050102123242),(23339839,dK 0xc91ba9455c9059db55c8a301655c6ad30545bd95bc245a13da0325752addf056d40630061112324252),(23347465,dK 0xc9198f055c905e3b55c8ae0c055c6f779c45bed03f745a45dd932579912af05726b377061112324242),(24514296,dK 0xc7db99f45c7b9aaa45c6fba6a45c3270a545b4061fd358faeeee156465db9055fe98330621224252),(30745018,dK 0xb4c458745b4b669c45b477f7745b3671f445aef8b2235a040bb925817521c155ea45f80501023252),(15027126,dK 0xc916bd055c8e48f955c791d9c55bfd895745a25aac435733c821156577a8906023252),(34756474,dK 0xb4c3bb435b4b201935b45dc0935b2d971d35acb7c45359a0af2525790175a1576b9b2516111242),(17528565,dK 0xc91a13a55c8f33e755c80f40455c314cda45ad44f08357f9758315720f6c806112252),(26710683,dK 0xb4c39e645b4afd1d45b44a12145b256a8645aa6add83593a226f2571bb3b6156f0f5651611124252)]⟩
def ij:fr:=⟨4000000,2000,5656,16777216,429,184,168,135,192,176,3,5,[],[(40743153,dK 0xb6c676d35b6b962635b68413135b5ae80235b28d9e835a83d221258f7c524156c8d78a056b8bfc10611123242),(22783116,dK 0xc98119d55c970c7655c925a9055c7cde6745c0fb0f745a93f312257df77a3157675750061112324252),(22790743,dK 0xc97ef1555c96b08255c90fc9d55c75798545bf0136b45a3cbec12577bc08d056f0a6ae061112324242),(23614387,dK 0xc89a8a255c88a8c455c843f5e55c6cbdcf45bfa6de245a772a25257cd5b3f157612afd0611123252),(28754542,dK 0xb6c690345b6b79a245b66fc8545b52168a45afaa679359daa402257ba835c157848aac1611124252),(14783083,dK 0xc97e8f455c95d2b955c874bce55c2ff3fe55aa8b6c9357b4f8ca156d3e8920621225252),(32537208,dK 0xb6c569045b6b345045b66660f45b529fb445afc490a359e2a619257c6be7915795f0851611124252),(17254017,dK 0xc97e5ba55c95814055c87374955c37abba45ad80501357f69b4815715271206112252),(24979502,dK 0xb6c5af445b6af96745b63612045b3bede745a991395358e9d7c5256affc030566431af06022242)]⟩
def ii:fr:=⟨16777216,4096,11585,4294967296,320,248,185,152,256,193,4,7,[],[(33566764,dK 0xbaf852935bae9c9535baa1f3935b9482fc35b380d9435a094f02257edf752155b9683c050102224242),(22691600,dK 0xc90c8eb55c8f5d8055c88d9cd55c65f09d45ba79dbb3597bfe412568fde78056020dfe0602224252),(22691600,dK 0xc90c8eb55c8f763a55c89640555c691ed945bb6bf613599a060a256ae29c405619ef480602224252),(23088170,dK 0xc89d36755c88a93e55c83695555c664c8245bc37d44359c02d1f256dc100d0564315260621224252),(25086270,dK 0xbaf6d4145bade5d245ba5882445b7a77e245ac55446358efbe0f2567ab49b0560c7fa106022252),(15050004,dK 0xc909e1a55c8d763b55c7833bf55bfbb2af45a21ed403572ed7001564f91950602325252),(28380851,dK 0xbaf7afb45bae640145ba9188245b90445045b2505bc359ca2e542577614651570bc14906112242),(17559071,dK 0xc90c42455c8ed23955c83622855c459cc145b21c8de3586bfd0f157a1b24a1611225252),(21791691,dK 0xbaf5b5c45bad272f45b9f61eb45b523ac245a29e531357e467a4157894a301601123252)]⟩
def ig:fr:=⟨4294967296,65536,185363,17592186044416,232,344,249,216,352,257,5,9,[],[(14988994,dK 0xbe2adb655bdfd35455bccb42955b492ccd4597980e4357058686156c114951611124242525252),(13662010,dK 0xc0623bc559d0b0fc356e0681c1564f46550621224252525252),(14325502,dK 0xbf3f26e5599b5112356b6a8661562a3dfe0621224252525252),(11702040,dK 0xc424db055aa40b9e457b81b4625701e0c71611224252525252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252),(9383632,dK 0xc883d1a55c81e08055c4200f255ab12a32457b63d3e156d8898f16212242525252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252),(9383632,dK 0xc883d1a55c81e02b55c41fcc555ab113cb457b61735156d85c5b162122425252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252)]⟩
def ie:fr:=⟨17592186044416,4194304,11863283,1152921504606846976,169,472,345,312,480,353,7,12,[],[(11663907,dK 0xbf199ae55becffe455bc6f5de55af0203d458ba6d54356651b3f05635ca090621224252525252),(11290217,dK 0xbfe123455a017ed94571c3c0815690c2b71611224252525252),(11290217,dK 0xbfe123455a017eef4571c3c3e15690c3111611224252525252),(11252085,dK 0xbff5ea455a0598024572027f3156937d911611224252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252),(8285438,dK 0xc6a532e55c61f92955c0817ce55a35532f45746498d15697148216212252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252),(8285438,dK 0xc6a532e55c61f91755c08171055a35509d4574646bd15697125316212252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252)]⟩
def ic:fr:=⟨1152921504606846976,1073741824,3037000499,18889465931478580854784,136,584,473,440,592,481,8,14,[],[(11297843,dK 0xbfa063355bf4c04255bc8684b55ad0957b458797a392582aca5a265e6c3e20621224252525252),(11008042,dK 0xc03ffe155a42324645769178a156cd541d1611224252525252),(11008042,dK 0xc03ffe155a42324b457691792156cd54241611224252525252),(11008042,dK 0xc03ffe155a42324e457691796156cd54281611224252525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252),(8575239,dK 0xc5b51b655c5496c855c0cbc6855a78d158457a2dd32256e8f1af16112242525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252),(8575239,dK 0xc5b51b655c5496b655c0cbbac55a78ce63457a2da63256e8ef4e16112242525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252)]⟩
def ib:fr:=⟨18889465931478580854784,137438953472,388736063996,19342813113834066795298816,120,664,585,552,672,593,9,16,[],[(11366481,dK 0xbf6875455bf2f0de55bd44dec55b1a4283558f7448535692515f1565a93e00611224252525252),(11114811,dK 0xbff1caa55a6380134579e91a2157023c861611124252525252),(11114811,dK 0xbff1caa55a6380174579e91a8157023c8c1611124252525252),(11114811,dK 0xbff1caa55a6380144579e91a4157023c881611124252525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252),(8910798,dK 0xc4c2d7555c4583c655c0110ef55a819839457b8e75625708653716112242525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252),(8910798,dK 0xc4c2d7555c4583bb55c01107f55a81966b457b8e5862570863911611224252525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252)]⟩
lemma gw:fq r1=true:=by decide +kernel
lemma gv:fq r2=true:=by decide +kernel
lemma gu:fq r3=true:=by decide +kernel
lemma gs:fq r4=true:=by decide +kernel
lemma gr:fq r5=true:=by decide +kernel
lemma gq:fq r6=true:=by decide +kernel
lemma gp:fq r7=true:=by decide +kernel
lemma go:fq r8=true:=by decide +kernel
lemma gn:fq r9=true:=by decide +kernel
lemma f_:fq ij=true:=by decide +kernel
lemma f9:fq ii=true:=by decide +kernel
lemma f8:fq ig=true:=by decide +kernel
lemma f7:fq ie=true:=by decide +kernel
lemma f6:fq ic=true:=by decide +kernel
lemma f5:fq ib=true:=by decide +kernel
theorem tier3_main {m n:ℕ} (hm:3<=m) (jq:m<=n) (jG:25000<=m*n) (j0:m*n<=19342813113834066795298816) : ∃ f:uT m n ≃ Fin (m*n), ∀ p q:uT m n,un m n p q->ul ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 by_cases h1:m*n<=28500;· exact fB r1 gw hm jq jG h1
 by_cases h2:m*n<=32000;· exact fB r2 gv hm jq (by change 28500<=m*n;omega) h2
 by_cases h3:m*n<=46000;· exact fB r3 gu hm jq (by change 32000<=m*n;omega) h3
 by_cases h4:m*n<=75000;· exact fB r4 gs hm jq (by change 46000<=m*n;omega) h4
 by_cases h5:m*n<=140000;· exact fB r5 gr hm jq (by change 75000<=m*n;omega) h5
 by_cases h6:m*n<=300000;· exact fB r6 gq hm jq (by change 140000<=m*n;omega) h6
 by_cases h7:m*n<=1000000;· exact fB r7 gp hm jq (by change 300000<=m*n;omega) h7
 by_cases h8:m*n<=2100000;· exact fB r8 go hm jq (by change 1000000<=m*n;omega) h8
 by_cases h9:m*n<=4000000;· exact fB r9 gn hm jq (by change 2100000<=m*n;omega) h9
 by_cases kY:m*n<=16777216;· exact fB ij f_ hm jq (by change 4000000<=m*n;omega) kY
 by_cases jW:m*n<=4294967296;· exact fB ii f9 hm jq (by change 16777216<=m*n;omega) jW
 by_cases kQ:m*n<=17592186044416;· exact fB ig f8 hm jq (by change 4294967296<=m*n;omega) kQ
 by_cases j9:m*n<=1152921504606846976;· exact fB ie f7 hm jq (by change 17592186044416<=m*n;omega) j9
 by_cases ln:m*n<=18889465931478580854784;· exact fB ic f6 hm jq (by change 1152921504606846976<=m*n;omega) ln
 exact fB ib f5 hm jq (by change 18889465931478580854784<=m*n;omega) j0
end
end Tier3
namespace GridPrimeT2
open Sh OMA.S_grid_prime_labeling
open scoped Classical BigOperators
open Finset Real
open Finset (induction_on)
open Nat (Coprime ModEq cast_ite cast_nonneg cast_one cast_prod cast_sub cast_sum cast_zero chineseRemainder descFactorial_pos descFactorial_succ div_add_mod div_mul_le_self dvd_mod_iff dvd_of_mem_primeFactors dvd_of_mod_eq_zero factorial_mul_descFactorial factorial_pos factorial_succ floor le_of_dvd lt_floor_add_one mem_primeFactors mem_primesLE mod_eq_of_lt mod_lt mod_two_eq_zero_or_one primeCounting prime_dvd_prime_iff_eq prime_of_mem_primeFactors prime_two primesLE primesLE_card_eq_primeCounting sub_add_cancel zero_le)
noncomputable section
abbrev N:=ℕ
abbrev FN:=Finset ℕ
abbrev Vs:=cu
abbrev Us:=c_
abbrev gN:=cT
abbrev UF {α} [Fintype α] (p:α->Prop) [DecidablePred p]:=univ.filter p
abbrev eL:=cD
abbrev oL:=dd
abbrev Co:=Coprime
abbrev Pm (m n:ℕ):=uT m n
lemma cN (x:ℕ):(0:R)<=(x:R):=cast_nonneg x
abbrev pF (x:ℕ):Finset ℕ:=x.primeFactors.filter (11<=·)
lemma nR {a b:ℕ} (h:a<=b):(a:R)<=(b:R):=by exact_mod_cast h
lemma nP {a:ℕ} (h:0<a):(0:R)<(a:R):=by exact_mod_cast h
lemma yG {a:ℕ} (h:10^25<=a):(10^25:R)<=(a:R):=by exact_mod_cast h
lemma xT {m n:ℕ} (H:m<=n) (D:10^25<=m*n):(m:R)<=((m*n:ℕ):R)/10^12:=by
 have G:=yG D;have F:(m:R)^2<=((m*n:ℕ):R):=by rw[sq];exact_mod_cast (by nlinarith only[H]:m*m<=m*n)
 have E:(10^12*(m:R))^2<=((m*n:ℕ):R)^2:=by rw[show (10^12*(m:R))^2=10^24*(m:R)^2 by ring];nlinarith only[F,G]
 linarith only[le_of_sq_le_sq E (by positivity)]
lemma pq {p q:ℕ} (hp:p.Prime) (hq:q.Prime):p∣q<->p=q:=prime_dvd_prime_iff_eq hp hq
lemma c4 {m n:ℕ} (u:Pm m n):(gN m n u).card<=4:=dA u
lemma dR {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma dL {a b c:R} (hc:0<=c) (hb:0<b) (h:b<=a):c/a<=c/b:=div_le_div_of_nonneg_left hc hb h
lemma pL {a b:R} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma gL {a b:R} (ha:0<a) (h:a<=b):log a<=log b:=log_le_log ha h
lemma mM {a b c d:R} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):a*c<=b*d:=mul_le_mul h1 h2 hc hb
lemma lD {a b c:R} (hc:0<c):a<=b/c<->a*c<=b:=le_div_iff₀ hc
lemma dV {a b c:R} (hc:0<c):a/c<=b<->a<=b*c:=div_le_iff₀ hc
lemma pM {p x:ℕ} (h:p∈x.primeFactors):p.Prime:=prime_of_mem_primeFactors h
lemma mE {N x:ℕ}:x∈eL N<->1<=x/\x<=N/\x%2=0:=du
lemma mO {N x:ℕ}:x∈oL N<->1<=x/\x<=N/\x%2=1:=dx
abbrev dF:=Nat.descFactorial
lemma wA (n:ℕ):dF n 0=1:=Nat.descFactorial_zero n
lemma wB (n:ℕ):dF n 1=n:=Nat.descFactorial_one n
lemma wC (n k:ℕ):dF (n+1) (k+1)=(n+1)*dF n k:=Nat.succ_descFactorial_succ n k
abbrev fc:=Nat.factorial
lemma yM (n:ℕ):0<fc n:=factorial_pos n
lemma xH (n:ℕ):fc (n+1)=(n+1)*fc n:=factorial_succ n
lemma zX (n k:ℕ):dF n (k+1)=(n-k)*dF n k:=descFactorial_succ n k
lemma xI {k n:ℕ} (h:k<=n):0<dF n k:=descFactorial_pos.mpr h
lemma xU {k n:ℕ} (h:k<=n):fc (n-k)*dF n k=fc n:=factorial_mul_descFactorial h
abbrev pC {α:Type*} [DecidableEq α] (s:Finset α) (n:ℕ):=s.powersetCard n
abbrev mP:=@Finset.mem_powersetCard
lemma xV {α:Type*} [DecidableEq α] (s:uh α) (k:ℕ):(pC s k).card=s.card.choose k:=card_powersetCard k s
abbrev cS:=@Finset.card_sdiff_of_subset
abbrev yU:=@Finset.card_union_of_disjoint
abbrev z_:=@Finset.nonempty_iff_ne_empty
abbrev yN:=@Finset.notMem_empty
abbrev zD:=@lt_of_lt_of_le
abbrev sL:=@Finset.sum_le_sum
abbrev zY:=@Finset.sum_le_sum_of_subset_of_nonneg
lemma wc {a b:ℕ} (h:a=b):(a:R)=(b:R):=by exact_mod_cast h
abbrev zO:=@Subtype.ext
abbrev yH:=@Finset.card_erase_of_mem
abbrev mU:=@Finset.mem_union
abbrev mI:=@Finset.mem_insert
abbrev yA:=@sub_nonneg
abbrev yB:=@abs_le
abbrev fK:=@Fintype.card_coe
abbrev sD:=@Finset.sdiff_subset
abbrev sU:=@Finset.subset_univ
abbrev zW:=@Finset.inter_subset_right
abbrev zR:=@mul_nonneg
abbrev xJ:=@div_nonneg
abbrev zS:=@mul_pos
abbrev yV:=@div_pos
abbrev zK:=@exp_pos
abbrev yC:=@pow_pos
abbrev zZ:=@sqrt_pos
abbrev yD:=@add_one_le_exp
abbrev zU:=@Finset.sum_sub_distrib
abbrev xK:=@Finset.sum_add_distrib
abbrev yE:=@Finset.sum_comm
abbrev zF:=@Finset.mul_sum
abbrev yW:=@Finset.sum_mul
abbrev yZ:=@Finset.prod_div_distrib
abbrev yi:=@Finset.prod_one_add
abbrev yo:=@Finset.prod_le_prod
abbrev yI:=@Finset.card_filter
abbrev yF:=@Finset.card_biUnion
abbrev yJ:=@Finset.card_union_le
abbrev yX:=@Finset.card_univ
abbrev xW:=@Finset.card_insert_of_notMem
abbrev yK:=@div_le_div_iff₀
abbrev y_:=@div_lt_iff₀
abbrev wD:=@lt_div_iff₀
abbrev yO:=@inv_anti₀
abbrev zi:=@pow_nonneg
abbrev x8:=@sq_nonneg
abbrev yP:=@Finset.card_pos
abbrev xL:=@Nat.cast_prod
abbrev sI:=@Finset.sum_ite_eq'
abbrev yQ:=@Finset.mem_sigma
abbrev zo:=@Finset.mem_erase
abbrev xX:=@Finset.erase_subset
abbrev yR:=@Finset.insert_erase
abbrev xA:=@Finset.notMem_erase
abbrev zP:=@DecidableEq
lemma wE {ι:Type*} {s:uh ι} {f:ι->R} (h:∀ x∈s,0<=f x):0<=∑ x∈s,f x:=sum_nonneg h
lemma xY {a:R} (ha:0<=a) {k:ℕ} (hk:0<k):a^k/(fc k:R)<=(exp 1*a/(k:R))^k:=by{have c:=z (pow_div_factorial_le_exp (k:R) (cN k) k) (pow_nonneg (div_nonneg ha (nP hk).le) k);have E:exp (k:R)=(exp 1)^k:=by{rw[← mul_one (k:R),exp_nat_mul]};rw[E,← mul_pow] at c;have D:(0:R)<k:=nP hk;exact (c.trans_eq' (by rw[div_pow];field_simp)).trans_eq (us (·^k) (by ring))}
lemma wF {s:R} {j k:ℕ} (F:0<s) (hj:j<=k) (hk:(k:R)<=s):s^j/(fc j:R)<=s^k/(fc k:R):=by
 induction d:k-j generalizing j with
|zero=>rw[show j=k by omega]
|succ d ih=>{have D:j+1<=k:=by{omega};have G:s^j/(fc j:R)<=s^(j+1)/(fc (j+1):R):=by{have H:((j+1:ℕ):R)<=s:=le_trans (nR D) hk;rw[xH,pow_succ];have E:=nP (yM j);push_cast;rw[div_le_div_iff₀ E (by positivity)];linarith only[z (V (by{exact_mod_cast H}:((j:R)+1)<=s) E.le) (pow_nonneg F.le j)]};exact G.trans (ih D (by omega))}
lemma xZ {S:uR} (hp:∀ q∈S,q.Prime) (E:∀ q∈S,11<=q):Coprime (∏ q∈S,q) 210:=by refine Coprime.prod_left (λ q hq=>?_);have D:=hp q hq;have hk:=E q hq;refine D.coprime_iff_not_dvd.mpr λ H=>?_;have:q∣2*3*5*7:=H;rcases D.dvd_mul.mp this with c|G;{rcases D.dvd_mul.mp c with h2|F;{rcases D.dvd_mul.mp h2 with I|h3;{have:=(prime_dvd_prime_iff_eq D prime_two).mp I;omega};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp h3;omega}};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp F;omega}};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp G;omega}
def zQ (m:ℕ) {n:ℕ} (p:Pm m n):ℕ:=(p.1.val+p.2.val)*m+p.1.val
lemma xi {m n:ℕ}:uu (zQ m (n:=n)):=by intro p q y;dsimp[zQ] at y;have D:=p.1.isLt;have E:=q.1.isLt;have H:p.1.val+p.2.val=q.1.val+q.2.val:=(by nlinarith);have F:p.1.val=q.1.val:=(by nlinarith);have G:p.2.val=q.2.val:=(by omega);exact Prod.ext (Fin.ext F) (Fin.ext G)
lemma xk {m n:ℕ} {p q:Pm m n} (h:zQ m p<=zQ m q):p.1.val+p.2.val<=q.1.val+q.2.val:=by dsimp[zQ] at h;have D:=p.1.isLt;have E:=q.1.isLt;nlinarith
lemma xn {m n:ℕ} {p q:Pm m n} (h:p.1.val+p.2.val<q.1.val+q.2.val):zQ m p<zQ m q:=by dsimp[zQ];have D:=p.1.isLt;nlinarith
def yS (m n:ℕ):FN:=(Vs m n).image (zQ m)
lemma xB (m n:ℕ):(yS m n).card=(Vs m n).card:=card_image_of_injective (Vs m n) xi
def xo (m n:ℕ):Vs m n ≃ yS m n:=
 { toFun:=λ v=>⟨zQ m v.1,mem_image_of_mem _ v.2⟩
   invFun:=λ k =>
    let y:=aH.mp k.2
    ⟨y.choose,y.choose_spec.1⟩
   left_inv:=λ v=>by dsimp;apply zO;apply xi;exact (aH.mp (mem_image_of_mem (zQ m) v.2)).choose_spec.2
   right_inv:=λ k=>by dsimp;apply zO;exact (aH.mp k.2).choose_spec.2 }
def zI (m n:ℕ):Fin (Vs m n).card ≃ Vs m n:=((yS m n).orderIsoOfFin (xB m n)).toEquiv.trans (xo m n).symm
lemma xp (m n:ℕ) (i:Fin (Vs m n).card):zQ m (zI m n i).1=(((yS m n).orderIsoOfFin (xB m n)) i).1:=by
 have h:=(xo m n).apply_symm_apply
  (((yS m n).orderIsoOfFin (xB m n)) i)
 exact us uv h
lemma xC {m n:ℕ}:StrictMono (λ i:Fin (Vs m n).card=>zQ m (zI m n i).1):=by intro i j y;dsimp;rw[xp,xp];exact ((yS m n).orderIsoOfFin (xB m n)).strictMono y
def zG (m n E D:ℕ):uh (Pm m n):=(UF (λ i:Fin (Vs m n).card=>E<=i.val/\i.val<D)).image (λ i=>(zI m n i).1)
lemma yL (m n E D:ℕ):zG m n E D⊆Vs m n:=by intro v y;simp only[zG,aH] at y;rcases y with ⟨i,_,rfl⟩;exact (zI m n i).2
lemma yY {m n E D:ℕ} (rl:E<=D) (F:D<=(Vs m n).card):(zG m n E D).card=D-E:=by
 rw[zG,card_image_of_injective _ (λ a b h=>(zI m n).injective (zO h))];have y:(UF (λ i:Fin (Vs m n).card=>E<=i.val/\i.val<D)).card=(Ico E D).card:=by
  refine card_bij (λ i _=>i.val) (λ i D'=>?_)
   (λ _ _ _ _ h=>Fin.ext h) (λ k hk=>?_)
  {simp only[l,O,true_and,mem_Ico] at D' ⊢;exact D'};{simp only[mem_Ico] at hk;exact ⟨⟨k,zD hk.2 F⟩,by simp[hk],rfl⟩}
 rw[y,Nat.card_Ico]
lemma xM {m n lo₁ hi₁ lo₂ hi₂:ℕ} (h:hi₁<=lo₂):Disjoint (zG m n lo₁ hi₁) (zG m n lo₂ hi₂):=by rw[X];intro v w y;simp only[zG,aH,l,O,true_and] at w y;rcases w with ⟨t,⟨_,h1⟩,rfl⟩;rcases y with ⟨u,⟨h2,_⟩,h3⟩;have:=(zI m n).injective (zO h3);subst this;omega
def zC {m n:ℕ} (S:uh (Pm m n)):uh (Pm m n):=(Us m n).filter (λ u=>gN m n u⊆S)
lemma xN {m n:ℕ} (E:2<=m) (hn:2<=n) {S₁ S₂:uh (Pm m n)} (D:Disjoint S₁ S₂) :Disjoint (zC S₁) (zC S₂):=by rw[X];intro u w y;have s:=l.mp w;have h2:=l.mp y;obtain ⟨v,t⟩:=ew E hn s.1;exact X.mp D (s.2 t) (h2.2 t)
lemma xO (m n d:ℕ) (hn:1<=n):(UF (λ p:Pm m n=>p.1.val+p.2.val=d)).card<=m:=by
 have y:UF (λ p:Pm m n=>p.1.val+p.2.val=d) ⊆
  univ.image (λ i:Fin m=>(i,⟨min (d-i.val) (n-1),by omega⟩)):=by
  intro p hp;simp only[l,O,true_and,aH] at hp ⊢;exact ⟨p.1,Prod.ext rfl (Fin.ext (by dsimp;omega))⟩
 exact (C y).trans (card_image_le.trans (by simp))
lemma xq (m n j:ℕ):(UF (λ p:Pm m n=>p.2.val=j)).card<=m:=by
 by_cases hj:j<n
 . have y:UF (λ p:Pm m n=>p.2.val=j) ⊆
    univ.image (λ i:Fin m=>(i,⟨j,hj⟩)):=by
    intro p v;simp only[l,O,true_and,aH] at v ⊢;exact ⟨p.1,Prod.ext rfl (Fin.ext v.symm)⟩
   exact (C y).trans (card_image_le.trans (by simp))
 . have w:UF (λ p:Pm m n=>p.2.val=j)=∅:=by
    ext p;simp only[l,O,true_and,yN,iff_false];have:=p.2.isLt;omega
   rw[w];simp
lemma wG {m n E D:ℕ} (t5:1<=n) (G:E<=D) (F:D<=(Vs m n).card):(zC (zG m n E D)).card<=(D-E)+m:=by let e:=(zC (zG m n E D)).filter (λ u=>u.2.val=0);let f:=(zC (zG m n E D)).filter (λ u=>u.2.val≠0);have i:(zC (zG m n E D)).card=e.card+f.card:=by{rw[← yU (by rw[X];intro u I g;exact (l.mp g).2 (l.mp I).2)];congr 1;ext u;simp only[e,f,mU,l];tauto};have H:e.card<=m:=(C λ u j=>l.mpr ⟨O u,(l.mp j).2⟩).trans (xq m n 0);have h:f.card<=(zG m n E D).card:=card_le_card_of_injOn (λ u=>(u.1,⟨u.2.val-1,by omega⟩)) (λ u j=>let ⟨t,_⟩:=l.mp j;let ⟨k,v⟩:=l.mp t;v ((cI k).mpr (uq ⟨rfl,ur (by dsimp;omega)⟩))) (λ w r y s p=>Prod.ext (Prod.mk.inj p).1 (Fin.ext (by have h2:=us Fin.val (Prod.mk.inj p).2;have:=(l.mp r).2;have:=(l.mp s).2;dsimp at h2;omega)));rw[yY G F] at h;omega
lemma wH {m n G F:ℕ} (E:G<F) (D:F<=(Vs m n).card) {v:Pm m n} (J:v∈Vs m n) (I:(zI m n ⟨G,zD E D⟩).1.1.val+(zI m n ⟨G,zD E D⟩).1.2.val<v.1.val+v.2.val) (H:v.1.val+v.2.val<(zI m n ⟨F-1,by omega⟩).1.1.val+(zI m n ⟨F-1,by omega⟩).1.2.val) :v∈zG m n G F:=by
 let y:=(zI m n).symm ⟨v,J⟩;have w:v=(zI m n y).1:=(by have:=(zI m n).apply_symm_apply ⟨v,J⟩;exact us uv this.symm);have h1:zQ m (zI m n ⟨G,zD E D⟩).1<zQ m (zI m n y).1:=(by rw[← w];exact xn I);have h2:zQ m (zI m n y).1<zQ m (zI m n ⟨F-1,by omega⟩).1:=(by rw[← w];exact xn H);have s:G<y.val:=by
  by_contra u
  have:=xC.monotone (show y<=⟨G,zD E D⟩ by
   exact Fin.mk_le_mk.mpr (Nat.not_lt.mp u))
  omega
 have t:y.val<F-1:=by
  by_contra u
  have:=xC.monotone (show ⟨F-1,by omega⟩<=y by
   exact Fin.mk_le_mk.mpr (Nat.not_lt.mp u))
  omega
 simp only[zG,aH,l,O,true_and];exact ⟨y,⟨by omega,by omega⟩,w.symm⟩
lemma xs {m n G E:ℕ} (kR:2<=m) (hn:2<=n) (I:G<=E) (H:E<=(Vs m n).card):E-G<=(zC (zG m n G E)).card+4*m:=by by_cases zd:E-G<=4*m;{omega};have U:G<E:=by{omega};let D:Pm m n->ℕ:=λ v=>v.1.val+v.2.val;let r:=D (zI m n ⟨G,zD U H⟩).1;let p:=(zI m n ⟨E-1,by omega⟩).1;let y:=D p;let t:=(zG m n G E).filter (λ v=>r<D v/\D v+2<y/\v.2.val+1<n);have B:zG m n G E \ t⊆(UF (λ v:Pm m n=>D v=r))∪(UF (λ v:Pm m n=>D v=y))∪(UF (λ v:Pm m n=>D v+2=y))∪(UF (λ v:Pm m n=>v.2.val=n-1)):=λ v c=>by{rcases a7.mp c with ⟨e,F⟩;simp only[t,l] at F;simp only[zG,aH,l,O,true_and] at e;rcases e with ⟨s,⟨h1,h2⟩,rfl⟩;let d:=(zI m n s).1;have Y:r<=D d:=xk (xC.monotone (Fin.mk_le_mk.mpr h1));have z1:D d<=y:=xk (xC.monotone (show s<=⟨E-1,by omega⟩ from Fin.le_def.mpr (Nat.le_sub_one_of_lt h2)));simp only[mU,l,O,true_and];by_cases c1:D d=r <;>[exact uq (uq (uq c1));skip];by_cases c2:D d=y <;>[exact uq (uq (ur c2));skip];by_cases c3:D d+2=y <;>[exact uq (ur c3);skip];by_cases c4:D d+1=y <;>[{exfalso;have P:=(l.mp (zI m n s).2).2;have W:=(l.mp (zI m n ⟨E-1,by omega⟩).2).2;simp[cL,Bool.eq_false_iff] at P W;dsimp[D,d,y,p] at P W c4;omega};{right;have S:¬ d.2.val+1<n:=λ hh=>F ⟨aH.mpr ⟨s,l.mpr ⟨O _,h1,h2⟩,rfl⟩,by{dsimp[D,d] at *;omega},by{dsimp[D,d] at *;omega},hh⟩;have:=d.2.isLt;dsimp[d] at *;omega}]};have h4:(zG m n G E \ t).card<=4*m:=by{have h3:(UF (λ v:Pm m n=>D v+2=y)).card<=m:=by{by_cases h2:2<=y <;>[exact (C (λ v c=>l.mpr ⟨O v,Nat.eq_sub_of_add_eq (l.mp c).2⟩)).trans (xO m n (y-2) (by omega));{have j:UF (λ v:Pm m n=>D v+2=y)=∅:=by{ext v;simp only[l,O,true_and,yN,iff_false];omega};rw[j,card_empty];exact zero_le m}]};exact (C B).trans ((yJ _ _).trans ((Nat.add_le_add_right (yJ _ _) _).trans ((Nat.add_le_add_right (Nat.add_le_add_right (yJ _ _) _) _).trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (xO m n r (by omega)) (xO m n y (by omega))) h3) (xq m n (n-1))).trans_eq (by ring)))))};have Z:(zG m n G E).card<=t.card+4*m:=by{have J:t⊆zG m n G E:=filter_subset _ _;have hs:=cS J;have:=C J;omega};have z6:t.card<=(zC (zG m n G E)).card:=card_le_card_of_injOn (λ v=>if h:v.2.val+1<n then (v.1,⟨v.2.val+1,h⟩) else v) (λ v c=>by{simp only[mem_coe,t,l] at c;rcases c with ⟨e,ze,zf,S⟩;dsimp;rw[dif_pos S];have P:=(l.mp (yL m n G E e)).2;simp only[cL,Bool.eq_false_iff,ne_eq,beq_iff_eq] at P;let u:Pm m n:=(v.1,⟨v.2.val+1,S⟩);have Q:u∈Us m n:=by{simp only[Sh.c_,cL,l,O,true_and,beq_iff_eq,u];omega};refine l.mpr ⟨Q,λ w L=>?_⟩;have o:w.1.val+w.2.val=u.1.val+u.2.val+1\/u.1.val+u.2.val=w.1.val+w.2.val+1:=by{rcases (cI Q).mp L with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩ <;> simp only[h1] <;> omega};dsimp[u] at o;exact wH U H (l.mp L).1 (by dsimp[r,D] at *;omega) (by dsimp[y,p,D] at *;omega)}) (λ g M i K j=>by{have zc:g.2.val+1<n:=(l.mp M).2.2.2;have zb:i.2.val+1<n:=(l.mp K).2.2.2;dsimp at j;rw[dif_pos zc,dif_pos zb] at j;exact Prod.ext (Prod.mk.inj j).1 (Fin.ext (Nat.succ.inj (us Fin.val (Prod.mk.inj j).2)))});rw[yY I H] at Z;omega
abbrev zA:Type:=Bool × Bool × Bool
abbrev f3:zA:=(false,false,false)
def zH (x:ℕ):zA:=(decide (3∣x),decide (5∣x),decide (7∣x))
def zB (N:ℕ):ℕ:=N/(30*Nat.log 2 N)
def zE (N:ℕ):FN:=(eL N).filter (λ e=>um (e/2)/\Nat.sqrt N<e/2)
def zJ (N:ℕ):FN:=(oL N).filter (λ y=>y=1\/(um y/\N/8<y))
lemma wI {x:R} (D:0<=x):log x<=4*sqrt (sqrt x):=by
 by_cases t:x=0;{rw[t,log_zero];positivity};have w:0<x:=lt_of_le_of_ne D (Ne.symm t);have v:0<sqrt x:=zZ.mpr w;have u:0<sqrt (sqrt x):=zZ.mpr v;have r:sqrt (sqrt x)*sqrt (sqrt x)=sqrt x:=mul_self_sqrt v.le;have s:sqrt x*sqrt x=x:=mul_self_sqrt D;have y:log x=4*log (sqrt (sqrt x)):=by
  calc log x=log (sqrt x*sqrt x):=by rw[s]
   _=log (sqrt x)+log (sqrt x):=log_mul v.ne' v.ne'
   _=2*log (sqrt (sqrt x)*sqrt (sqrt x)):=by rw[r];ring
   _=2*(log (sqrt (sqrt x))+log (sqrt (sqrt x))):=by rw[log_mul u.ne' u.ne']
   _=4*log (sqrt (sqrt x)):=by ring
 rw[y];have E:=log_le_sub_one_of_pos u;linarith
lemma zN {N:ℕ} (D:10^25<=N):(57:R)<=log N:=by have v:exp 57<(10^25:R):=(by have h1:exp 1<(2.7182818286:R):=exp_one_lt_d9;rw[show (57:R)=((57:ℕ):R)*1 by norm_num,exp_nat_mul];have hp:exp 1^57<(2.7182818286:R)^57:=pow_lt_pow_left₀ h1 (zK 1).le (by norm_num);exact lt_trans hp (by norm_num));have w:(10^25:R)<=(N:R):=(by exact_mod_cast D);have y:(0:R)<(N:R):=zD (by norm_num) w;have u:exp 57<(N:R):=zD v w;exact le_of_lt ((lt_log_iff_exp_lt y).mpr u)
lemma xu {x:R} (D:0<=x):log x<=2*sqrt x:=by
 by_cases v:x=0;{rw[v,log_zero];positivity};have w:0<x:=lt_of_le_of_ne D (Ne.symm v);have t:0<sqrt x:=zZ.mpr w;have u:sqrt x*sqrt x=x:=mul_self_sqrt D;have y:log x=2*log (sqrt x):=by
  calc log x=log (sqrt x*sqrt x):=by rw[u]
   _=log (sqrt x)+log (sqrt x):=log_mul t.ne' t.ne'
   _=2*log (sqrt x):=by ring
 rw[y];have E:=log_le_sub_one_of_pos t;linarith
lemma xP {N:ℕ} (D:10^25<=N):sqrt (N:R)*log N<=(N:R)/10^5:=by
 have y:(0:R)<N:=(by exact_mod_cast (zD (by positivity) D));have E:(10^12:R)<=sqrt (N:R):=by{rw[le_sqrt (by norm_num) y.le];have:(10^24:R)<=(N:R):=(by exact_mod_cast (le_trans (by norm_num) D));linarith};have u:(10^6:R)<=sqrt (sqrt (N:R)):=(by rw[le_sqrt (by norm_num) (sqrt_nonneg _)];linarith);have F:log N<=4*sqrt (sqrt (N:R)):=wI y.le;have v:sqrt (sqrt (N:R))*sqrt (sqrt (N:R))=sqrt (N:R):=mul_self_sqrt (sqrt_nonneg _);have w:sqrt (N:R)*sqrt (N:R)=(N:R):=mul_self_sqrt y.le
 calc sqrt (N:R)*log N
  <=sqrt (N:R)*(4*sqrt (sqrt (N:R))):=z F (sqrt_nonneg _)
  _<=sqrt (N:R)*(4*(sqrt (N:R)/10^6)):=by
   have:sqrt (sqrt (N:R))*10^6<=sqrt (N:R):=by
    calc sqrt (sqrt (N:R))*10^6
     <=sqrt (sqrt (N:R))*sqrt (sqrt (N:R)):=z u (sqrt_nonneg _)
     _=sqrt (N:R):=v
   gcongr;linarith
  _=(4/10^6)*(sqrt (N:R)*sqrt (N:R)):=by ring
  _=(4/10^6)*(N:R):=by rw[w]
  _<=(N:R)/10^5:=by linarith
lemma yT {N:ℕ} (D:10^25<=N):log N<=(N:R)/10^11:=by
 have y:(0:R)<N:=(by exact_mod_cast (zD (by positivity) D));have u:(10^12:R)<=sqrt (N:R):=by{rw[le_sqrt (by norm_num) y.le];have:(10^24:R)<=(N:R):=(by exact_mod_cast (le_trans (by norm_num) D));linarith};have E:=xu y.le;have w:sqrt (N:R)*sqrt (N:R)=(N:R):=mul_self_sqrt y.le;have v:sqrt (N:R)<=(N:R)/10^12:=by
  rw[lD (by norm_num)]
  calc sqrt (N:R)*10^12<=sqrt (N:R)*sqrt (N:R):=z u (sqrt_nonneg _)
   _=(N:R):=w
 calc log N<=2*sqrt (N:R):=E
  _<=2*((N:R)/10^12):=by linarith
  _<=(N:R)/10^11:=by linarith
lemma zV {N:ℕ} (E:10^25<=N):(N:R)/(45*log N)<=(zB N:R)/\(zB N:R)<=(N:R)/(40*log N):=by have s:=nP (zD (by positivity) E);have A:=zN E;have h:=log_two_gt_d9;have g:=log_two_lt_d9;have v:((2^Nat.log 2 N:ℕ):R)<=(N:R):=by{exact_mod_cast Nat.pow_log_le_self 2 (by omega:N≠0)};have u:((N:R)<((2^(Nat.log 2 N+1):ℕ):R)):=by{exact_mod_cast Nat.lt_pow_succ_log_self (by omega:1<2) N};have o:(Nat.log 2 N:R)<=log N/log 2:=(lD (by linarith)).mpr (by{rw[← log_pow];exact gL (by positivity) (by push_cast at v;exact v)});have F:log N/log 2-1<(Nat.log 2 N:R):=by{have D:=Real.log_lt_log s (by push_cast at u;exact u);rw[log_pow] at D;push_cast at D;rw[sub_lt_iff_lt_add,y_ (by linarith)];exact D};have e:1<=Nat.log 2 N:=Nat.le_log_of_pow_le (by omega) (by have:2<=N:=le_trans (by norm_num) E;simpa using this);have y:(0:R)<(30*Nat.log 2 N:ℕ):=nP (by omega);have G:(N:R)/((30*Nat.log 2 N:ℕ):R)-1<(zB N:R):=by{rw[sub_lt_iff_lt_add,y_ y];have:=div_add_mod N (30*Nat.log 2 N);have:=mod_lt N (by omega:0<30*Nat.log 2 N);exact_mod_cast (by{dsimp[zB];nlinarith}:N<(zB N+1)*(30*Nat.log 2 N))};have k:(zB N:R)<=(N:R)/((30*Nat.log 2 N:ℕ):R):=(lD y).mpr (by dsimp[zB];exact_mod_cast div_mul_le_self N (30*Nat.log 2 N));have b:((30*Nat.log 2 N:ℕ):R)<=43.3*log N:=by{push_cast;have:=z o (by norm_num:(0:R)<=30);have:=mul_le_mul_of_nonneg_left (dL (by linarith:(0:R)<=log N) (by norm_num) h.le) (by norm_num:(0:R)<=30);have:(30:R)*(log N/0.6931471803)<=43.3*log N:=by{rw[mul_div_assoc',dV (by norm_num)];nlinarith};linarith};have c:40*log N<=((30*Nat.log 2 N:ℕ):R):=by{push_cast;have B:log N/0.6931471808-1<=(Nat.log 2 N:R):=by{have:=dL (by linarith:(0:R)<=log N) (by linarith) g.le;linarith};have S:(40:R)*log N<=30*(log N/0.6931471808-1):=by{have K:0<=(30/0.6931471808-40:R)*log N-30:=by{nlinarith};linarith [show 30*(log N/0.6931471808-1)-40*log N=(30/0.6931471808-40:R)*log N-30 by ring]};linarith};have h1:(N:R)/(43.3*log N)<=(N:R)/((30*Nat.log 2 N:ℕ):R):=by{gcongr};have P:1<=(N:R)/(43.3*log N)-(N:R)/(45*log N):=by{have r:=yT E;rw[show (N:R)/(43.3*log N)-(N:R)/(45*log N)=(1.7*(N:R))/(1948.5*log N) by{field_simp;ring},lD (by positivity)];linarith};exact ⟨by linarith,k.trans (by gcongr)⟩
lemma wJ {N:ℕ} (D:10^25<=N):(3/10:R)*(N:R)/log N<=((zE N).card:R):=by have g:=nP (zD (by positivity) D);have T:=zN D;have t:0<log N:=by{linarith};let y:=(primesLE (N/2)).filter (λ p=>Nat.sqrt N<p);let m:R:=((N/2:ℕ):R);have M:y.card<=(zE N).card:=card_le_card_of_injOn (λ p=>2*p) (λ p S=>by{simp only[mem_coe,y,l,mem_primesLE] at S;rcases S with ⟨⟨_,r⟩,e⟩;have:=r.pos;dsimp;refine l.mpr ⟨mE.mpr ⟨by omega,by omega,by omega⟩,?_⟩;simpa[Nat.mul_div_right p (by omega:0<2)] using ⟨r,e⟩}) (λ _ _ _ _ h=>by{dsimp at h;omega});have u:(primesLE (N/2)).card<=y.card+(Nat.sqrt N+1):=(C (λ p S=>by{by_cases h:Nat.sqrt N<p <;>[exact mem_union_left _ (l.mpr ⟨S,h⟩);exact mem_union_right _ (ae.mpr (by omega))]}:primesLE (N/2)⊆y∪range (Nat.sqrt N+1))).trans ((yJ _ _).trans_eq (by rw[card_range]));rw[primesLE_card_eq_primeCounting] at u;have w:0< m:=nP (by omega);have o:0<log m:=Real.log_pos (by dsimp[m];exact_mod_cast (by omega:1<N/2));have j:=gL w (nR (Nat.div_le_self N 2));have G:(N:R)/2-1<=m:=by{have:=nR (by omega:N<=2*(N/2)+1);push_cast at this;linarith};have i:(0.34:R)*(N:R)/log N<=(primeCounting (N/2):R):=((dL (by positivity) o j).trans (dR (by{have:=log_two_gt_d9;have:=yT D;have:=gL (by linarith:(0:R)< m+1) (by{dsimp[m];exact_mod_cast (by omega:N/2+1<=N)}:m+1<=(N:R));nlinarith}) o.le)).trans (Chebyshev.pi_ge (N/2));have f:((Nat.sqrt N+1:ℕ):R)<=(0.04:R)*((N:R)/log N):=by{have P:(Nat.sqrt N:R)<=sqrt (N:R):=by{rw[le_sqrt (cN _) g.le,sq];exact_mod_cast Nat.sqrt_le N};have:=xP D;have:=yT D;rw[show (0.04:R)*((N:R)/log N)=((0.04:R)*(N:R))/log N by ring,lD t];push_cast;nlinarith};have Z:(y.card:R)<=((zE N).card:R):=nR M;have A:(primeCounting (N/2):R)<=(y.card:R)+((Nat.sqrt N+1:ℕ):R):=by{exact_mod_cast u};rw[show (3/10:R)*(N:R)/log N=(0.30:R)*((N:R)/log N) by ring];linarith [i,f,Z,A,show (0.34:R)*((N:R)/log N)=(0.34:R)*(N:R)/log N by ring]
lemma wK {N:ℕ} (F:10^25<=N):(3/10:R)*(N:R)/log N<=((zJ N).card:R):=by have t:=nP (zD (by norm_num) F);have zf:=zN F;have u:0<log N:=by{linarith};let w:=(primesLE N).filter (λ p=>N/8<p);let m:R:=((N/8:ℕ):R);have B:insert 1 w⊆zJ N:=λ y J=>by{rcases mI.mp J with rfl|E <;>[exact l.mpr ⟨mO.mpr ⟨le_rfl,by omega,by norm_num⟩,uq rfl⟩;{simp only[w,l,mem_primesLE] at E;exact l.mpr ⟨mO.mpr ⟨E.1.2.one_le,E.1.1,E.1.2.eq_two_or_odd.resolve_left (by omega)⟩,ur ⟨E.1.2,E.2⟩⟩}]};have k:w.card+1<=(zJ N).card:=by{rw[← xW (by simp only[w,l,mem_primesLE];intro h;exact Nat.not_prime_one h.1.2)];exact C B};have j:(primesLE N).card<=w.card+(primesLE (N/8)).card:=(C λ p hp=>by{by_cases h:N/8<p <;>[exact mem_union_left _ (l.mpr ⟨hp,h⟩);exact mem_union_right _ (mem_primesLE.mpr ⟨by omega,(mem_primesLE.mp hp).2⟩)]}).trans (yJ _ _);rw[primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting] at j;have L:=Chebyshev.pi_ge N;have G:=Chebyshev.pi_le_log4_mul_div (x:=m) (by dsimp[m];exact_mod_cast (by omega:1<N/8));rw[Nat.floor_natCast] at G;have f:(0.69:R)*(N:R)/log N<=(primeCounting N:R):=(dR (by have:=yT F;have H:=gL (by linarith:(0:R)<(N:R)+1) (by linarith:(N:R)+1<=2*(N:R));rw[log_mul (by norm_num) t.ne'] at H;have:=log_two_gt_d9;nlinarith) u.le).trans L;have e:(primeCounting (N/8):R)<=(0.38:R)*(N:R)/log N:=by{have r:0< m:=nP (by omega);have S:m<=(N:R)/8:=by{have:(8*m)<=(N:R):=by{dsimp[m];exact_mod_cast (by omega:8*(N/8)<=N)};linarith};have K:(0.95:R)*log N<=log m:=by{have b:(N:R)/9<=m:=by{have:(10^24:R)<=(N:R):=by{exact_mod_cast (le_trans (by norm_num) F)};have:(N:R)<=8*m+7:=by{dsimp[m];exact_mod_cast (by omega:N<=8*(N/8)+7)};linarith};have U:log 9<=(2.78:R):=by{have I:=gL (by norm_num:(0:R)<9) (by norm_num:(9:R)<=16);rw[show (16:R)=2^4 by norm_num,log_pow] at I;push_cast at I;linarith [log_two_lt_d9]};linarith [gL (by positivity) b,log_div t.ne' (by norm_num:9≠(0:R)),U]};have v:log (sqrt m)=(1/2:R)*log m:=by{have s:=zZ.mpr r;have:log m=2*log (sqrt m):=by{rw[show log m=log (sqrt m*sqrt m) by rw[mul_self_sqrt r.le],log_mul s.ne' s.ne'];ring};linarith};have W:log 4<=(1.387:R):=by{rw[show (4:R)=2^2 by norm_num,log_pow];push_cast;linarith [log_two_lt_d9]};have Q:log 4*m/log (sqrt m)<=(0.37:R)*((N:R)/log N):=by{rw[v];exact (div_le_div₀ (by positivity) (mM W S (by positivity) (by norm_num)) (by positivity) (by linarith:(1/2:R)*((0.95:R)*log N)<=(1/2:R)*log m)).trans ((by ring:(1.387:R)*((N:R)/8)/((1/2:R)*((0.95:R)*log N))=(1.387/3.8:R)*((N:R)/log N)) ▸ V (by norm_num) (af t.le u.le))};have P:sqrt m<=(0.01:R)*((N:R)/log N):=by{have Y:=sqrt_le_sqrt (show m<=(N:R) by linarith);have:=xP F;rw[show (0.01:R)*((N:R)/log N)=((0.01:R)*(N:R))/log N by ring,lD u];nlinarith};linarith [G,Q,P,show (0.38:R)*((N:R)/log N)=(0.38:R)*(N:R)/log N by ring]};have D:(w.card:R)+1<=((zJ N).card:R):=by{exact_mod_cast k};have Z:(primeCounting N:R)<=(w.card:R)+(primeCounting (N/8):R):=by{exact_mod_cast j};rw[show (3/10:R)*(N:R)/log N=(0.30:R)*((N:R)/log N) by ring];linarith [f,e,D,Z,show (0.69:R)*(N:R)/log N=(0.69:R)*((N:R)/log N) by ring,show (0.38:R)*(N:R)/log N=(0.38:R)*((N:R)/log N) by ring]
lemma wL {N:ℕ} (D:10^25<=N):zB N<=(zE N).card:=by have h1:=(zV D).2;have h2:=wJ D;have w:(0:R)<=(N:R):=cN N;have y:0<log N:=(by linarith [zN D]);have u:(zB N:R)<=((zE N).card:R):=by{have t:(N:R)/(40*log N)<=(3/10:R)*(N:R)/log N:=by{have:(N:R)/(40*log N)=(1/40:R)*((N:R)/log N):=(by ring);have v:(3/10:R)*(N:R)/log N=(3/10:R)*((N:R)/log N):=(by ring);rw[this,v];exact V (by norm_num) (af w y.le)};linarith};exact_mod_cast u
lemma wM {N:ℕ} (D:10^25<=N):zB N<=(zJ N).card:=by have h1:=(zV D).2;have h2:=wK D;have w:(0:R)<=(N:R):=cN N;have y:0<log N:=(by linarith [zN D]);have u:(zB N:R)<=((zJ N).card:R):=by{have t:(N:R)/(40*log N)<=(3/10:R)*(N:R)/log N:=by{have:(N:R)/(40*log N)=(1/40:R)*((N:R)/log N):=(by ring);have v:(3/10:R)*(N:R)/log N=(3/10:R)*((N:R)/log N):=(by ring);rw[this,v];exact V (by norm_num) (af w y.le)};linarith};exact_mod_cast u
lemma xv {m n:ℕ} (kR:3<=m) (E:m<=n) (D:10^25<=m*n):80*m+4000<=zB (m*n):=by
 have F:=(zV D).1;have y:0<log (m*n:ℕ):=(by linarith [zN D]);have r:(m:R)^2<=((m*n:ℕ):R):=(by rw[sq];exact_mod_cast (Nat.mul_le_mul_left m E));have w:(m:R)<=sqrt ((m*n:ℕ):R):=(by rw[le_sqrt (cN _) (cN _)];linarith);have s:=xP D;have v:(10^25:R)<=((m*n:ℕ):R):=(by exact_mod_cast D);have t:(m:R)*log (m*n:ℕ)<=((m*n:ℕ):R)/10^5:=by
  calc (m:R)*log (m*n:ℕ)
   <=sqrt ((m*n:ℕ):R)*log (m*n:ℕ):=V w y.le
   _<=((m*n:ℕ):R)/10^5:=s
 have u:log (m*n:ℕ)<=((m*n:ℕ):R)/10^11:=yT D;have G:((80*m+4000:ℕ):R)<=(zB (m*n):R):=by{have:((80*m+4000:ℕ):R)<=((m*n:ℕ):R)/(45*log (m*n:ℕ)):=(by rw[lD (by positivity)];push_cast at u t v ⊢;nlinarith);linarith};exact_mod_cast G
lemma xw {x:ℕ} (D:∀ p:ℕ,p.Prime->p∣x->p=2\/7<p):zH x=f3:=by
 have h3:¬ 3∣x:=λ h=>by rcases D 3 (by norm_num) h with w|y <;> omega
 have E:¬ 5∣x:=λ h=>by rcases D 5 (by norm_num) h with w|y <;> omega
 have y:¬ 7∣x:=λ h=>by rcases D 7 (by norm_num) h with w|y <;> omega
 simp[zH,h3,E,y]
lemma xD {N:ℕ} (G:10^25<=N) {e:ℕ} (he:e∈zE N):zH e=f3:=by simp only[zE,l,mE] at he;rcases he with ⟨⟨_,_,D⟩,hp,F⟩;have w:e=2*(e/2):=(by omega);apply xw;intro q s y;rw[w] at y;rcases s.dvd_mul.mp y with t|u;{left;exact (pq s prime_two).mp t};{right;have E:q=e/2:=(pq s hp).mp u;have v:10<=Nat.sqrt N:=(by rw[Nat.le_sqrt];exact le_trans (by norm_num) G);omega}
lemma xE {N:ℕ} (H:10^25<=N) {y:ℕ} (D:y∈zJ N):zH y=f3:=by simp only[zJ,l] at D;apply xw;intro q v w;rcases D.2 with rfl|⟨hp,F⟩;{exfalso;exact v.not_dvd_one w};{right;have E:q=y:=(pq v hp).mp w;have G:10<=N/8:=(by omega);omega}
lemma wN {N:ℕ} (y:ℕ) (J:y∈oL N):((zE N).filter (λ e=>¬ Co y e)).card<=1:=by rw[card_le_one];intro v g w i;simp only[l,zE,mE] at g i;rcases g with ⟨⟨⟨_,_,P⟩,t,c⟩,r⟩;rcases i with ⟨⟨⟨_,_,M⟩,o,f⟩,s⟩;rcases mO.mp J with ⟨H,I,B⟩;have u:Co y 2:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr B);have j:v/2∣y:=by{have A:v=2*(v/2):=(by omega);rw[A] at r;by_contra D;exact r (u.mul_right (t.coprime_iff_not_dvd.mpr D).symm)};have k:w/2∣y:=by{have b:w=2*(w/2):=(by omega);rw[b] at s;by_contra D;exact s (u.mul_right (o.coprime_iff_not_dvd.mpr D).symm)};by_contra Q;have F:v/2≠w/2:=λ h=>Q (by omega);have K:Co (v/2) (w/2):=t.coprime_iff_not_dvd.mpr (λ h=>F ((pq t o).mp h));have p:(v/2)*(w/2)∣y:=K.mul_dvd_of_dvd_of_dvd j k;have G:(v/2)*(w/2)<=y:=le_of_dvd (by omega) p;have E:N<(v/2)*(w/2):=(by have S:N<(Nat.sqrt N+1)*(Nat.sqrt N+1):=Nat.lt_succ_sqrt N;have:(Nat.sqrt N+1)*(Nat.sqrt N+1)<=(v/2)*(w/2):=Nat.mul_le_mul c f;omega);omega
lemma wO {N:ℕ} (H:10^25<=N) {q:ℕ} (hq:q∈zJ N):((eL N).filter (λ e=>¬ Co q e)).card<=3:=by
 rcases (l.mp hq).2 with rfl|⟨h,G⟩
 . have u:(eL N).filter (λ e=>¬ Co 1 e)=∅:=by
    ext e;simp
   rw[u];simp
 have v:(eL N).filter (λ e=>¬ Co q e) ⊆
  ({2*q,4*q,6*q}:FN):=by
  intro e g;simp only[l,mE] at g;rcases g with ⟨⟨E,F,j⟩,p⟩;have w:q∣e:=(by by_contra r;exact p (h.coprime_iff_not_dvd.mpr r));have t:q%2=1:=by
   rcases h.eq_two_or_odd with rfl|ho;{omega}
   . exact ho
  have y:Co 2 q:=prime_two.coprime_iff_not_dvd.mpr (by omega);have i:2*q∣e:=y.mul_dvd_of_dvd_of_dvd (dvd_of_mod_eq_zero j) w;rcases i with ⟨k,hk⟩;have s:1<=k:=by{rcases k with _|k;{simp at hk;omega};{omega}};have o:k<4:=by{by_contra ok;have D:8*q<=2*q*k:=(by nlinarith);omega};simp only[mI,mem_singleton];interval_cases k;{left;omega};{right;left;omega};{right;right;omega}
 refine (C v).trans ?_;refine (card_insert_le (2*q) ({4*q,6*q}:FN)).trans ?_;refine (Nat.add_le_add_right (card_insert_le (4*q) ({6*q}:FN)) 1).trans ?_;simp
lemma wP {N:ℕ} (H:10^25<=N) {e:ℕ} (he:e∈eL N):((zJ N).filter (λ q=>¬ Co q e)).card<=1:=by rw[card_le_one];intro w r y s;simp only[l,zJ,mO] at r s;rcases r with ⟨⟨⟨_,K,_⟩,h1|⟨v,k⟩⟩,t⟩;{subst h1;simp at t};rcases s with ⟨⟨⟨_,G,_⟩,h2|⟨p,o⟩⟩,u⟩;{subst h2;simp at u};have g:w∣e:=(by by_contra h;exact t (v.coprime_iff_not_dvd.mpr h));have i:y∣e:=(by by_contra h;exact u (p.coprime_iff_not_dvd.mpr h));by_contra F;have A:Co w y:=v.coprime_iff_not_dvd.mpr (λ h=>F ((pq v p).mp h));have c:w*y∣e:=A.mul_dvd_of_dvd_of_dvd g i;have j:e<=N:=(mE.mp he).2.1;have f:w*y<=N:=(le_of_dvd (mE.mp he).1 c).trans j;have b:N<w*y:=(by have D:N/8+1<=w:=k;have B:N/8+1<=y:=o;have E:100<=N:=le_trans (by norm_num) H;nlinarith [div_add_mod N 8,mod_lt N (by omega:0<8)]);omega
def zL {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (v:Pm m n):ℕ:=if hv:v∈Vs m n then (σ ⟨v,hv⟩).1 else 1
def zM {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (T:FN):uh (Pm m n):=(Us m n).filter (λ u=>∃ y∈T,∀ v∈gN m n u,Co y (zL σ v))
lemma wQ {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (T:uh (oL (m*n))):(zM σ (T.image uv)).card=((Us m n).filter (λ u=>∃ y∈T,∀ v:Vs m n,un m n u v.1->Co y.1 (σ v).1)).card:=by congr 1;ext u;dsimp[zM];simp only[l,Subtype.exists];constructor;{rintro ⟨t,y,D,s⟩;rcases aH.mp D with ⟨o,w,p,rfl⟩;refine ⟨t,o.1,o.2,w,λ v r=>?_⟩;have j:=(cI t).mpr r;have hc:=s v j;simpa[zL,v.2] using hc};{rintro ⟨t,o,w,p,s⟩;refine ⟨t,o,aH.mpr ⟨⟨o,w⟩,p,rfl⟩,λ v j=>?_⟩;have k:v∈Vs m n:=(l.mp j).1;have r:=(cI t).mp j;simpa[zL,k] using s ⟨v,k⟩ r}
lemma wR {m n:ℕ} (Y:3<=m) (L:m<=n) (Q:10^25<=m*n) (σ:Vs m n ≃ eL (m*n)) {E:FN} (F:E⊆zJ (m*n)) (kO:E.card=zB (m*n)) {T:FN} (H:T⊆oL (m*n)) (I:(T∩E).Nonempty):T.card<=(zM σ T).card:=by obtain ⟨q,hq⟩:=I;rcases mem_inter.mp hq with ⟨z8,z9⟩;let o:=(eL (m*n)).filter (λ e=>¬ Co q e);let p:=Us m n \ zM σ T;have z0:p.card<=12:=(C (λ u K=>by{rcases a7.mp K with ⟨i,k⟩;simp only[zM,l,not_and,not_exists] at k;have t:=k i q z8;push Not at t;rcases t with ⟨v,D,S⟩;have s:=(l.mp D).1;exact ab.mpr ⟨zL σ v,l.mpr ⟨by{simp only[zL,dif_pos s];exact (σ ⟨v,s⟩).2},S⟩,l.mpr ⟨i,v,D,rfl⟩⟩}:p⊆o.biUnion (λ e=>(Us m n).filter (λ u=>∃ v∈gN m n u,zL σ v=e)))).trans (card_biUnion_le.trans ((sL (λ e he=>by{by_cases B:e∈eL (m*n)<;>[{let U:=(σ.symm ⟨e,B⟩).1;exact (C (λ u K=>by{rcases l.mp K with ⟨i,v,D,z5⟩;have s:=(l.mp D).1;have z2:v=U:=us uv (by{have:=σ.symm_apply_apply ⟨v,s⟩;rw[← this];congr 1;exact zO (by simpa[zL,s] using z5)}:⟨v,s⟩=σ.symm ⟨e,B⟩);rw[z2] at D;exact l.mpr ⟨i,(cI i).mp D⟩})).trans (cR U)};{simp only[o,l] at he;exact absurd he.1 B}]})).trans ((by simp:∑ _e∈o,4=o.card*4).trans_le ((Nat.mul_le_mul_right 4 (wO Q (F z9))).trans_eq (by norm_num)))));by_cases A:p.Nonempty;{obtain ⟨u,K⟩:=A;have i:=(a7.mp K).1;let w:=E.filter (λ y=>∀ v∈gN m n u,Co y (zL σ v));have j:w⊆oL (m*n) \ T:=λ y J=>a7.mpr ⟨(l.mp (F (l.mp J).1)).1,λ P=>X.mp (by{rw[X];intro y P f;exact (a7.mp K).2 (l.mpr ⟨i,y,P,(l.mp f).2⟩)}:Disjoint T w) P J⟩;have zb:(E \ w).card<=4:=(C λ y J=>by{rcases a7.mp J with ⟨f,G⟩;simp only[w,l,not_and] at G;have t:=G f;push Not at t;rcases t with ⟨v,D,S⟩;exact ab.mpr ⟨v,D,l.mpr ⟨F f,S⟩⟩}).trans (card_biUnion_le.trans ((sL λ v D=>wP Q (by simp only[zL,dif_pos (l.mp D).1];exact (σ ⟨v,(l.mp D).1⟩).2)).trans ((show (∑ _v∈gN m n u,1)=(gN m n u).card by simp).trans_le (c4 u))));have zc:=xv Y L Q;have zf:E.card<=w.card+(E \ w).card:=(C λ x Z=>by{by_cases W:x∈w <;>[exact mem_union_left _ W;exact mem_union_right _ (a7.mpr ⟨Z,W⟩)]}).trans (yJ _ _);have za:=le_trans (by omega:12<=w.card) (C j);have z4:(oL (m*n)).card=(Us m n).card:=by{rw[dz,ee]};have ze:T.card+(oL (m*n) \ T).card=(oL (m*n)).card:=by{rw[cS H];have:=C H;omega};have zd:(zM σ T).card+p.card=(Us m n).card:=by{have r:zM σ T⊆Us m n:=filter_subset _ _;rw[cS r];have:=C r;omega};omega};{rw[not_nonempty_iff_eq_empty] at A;have c:(zM σ T).card=(Us m n).card:=le_antisymm (C (filter_subset _ _)) (C (λ u K=>by{by_contra z6;have M:u∈p:=a7.mpr ⟨K,z6⟩;rw[A] at M;exact (yN u) M}));rw[c,ee,← dz];exact C H}
lemma wS {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) {D:uh (Pm m n)} (F:D⊆Vs m n) (E:∀ v∈D,zL σ v∈zE (m*n)) (I:zB (m*n)<=(zC D).card+4*m) {y:ℕ} (J:y∈oL (m*n)):zB (m*n)-4*m-4<=((zC D).filter (λ u=>∀ v∈gN m n u,Co y (zL σ v))).card:=by let w:=(zC D).filter (λ u=>∀ v∈gN m n u,Co y (zL σ v));let t:=D.filter (λ v=>¬ Co y (zL σ v));have r:t.card<=1:=(card_le_card_of_injOn (zL σ) (λ v h=>by{simp only[mem_coe,t,l] at h;exact l.mpr ⟨E v h.1,h.2⟩}) (λ f i g j G=>by{have A:=F (l.mp i).1;have b:=F (l.mp j).1;simp only[zL,dif_pos A,dif_pos b] at G;exact us uv (σ.injective (zO G))})).trans (wN y J);have K:(zC D \ w).card<=4:=(C (λ u hu=>by{rcases a7.mp hu with ⟨s,k⟩;simp only[w,l,not_and] at k;have p:=k s;push Not at p;rcases p with ⟨v,h,M⟩;exact ab.mpr ⟨v,l.mpr ⟨(l.mp s).2 h,M⟩,l.mpr ⟨(l.mp s).1,(cI (l.mp s).1).mp h⟩⟩}:zC D \ w⊆t.biUnion (λ v=>(Us m n).filter (λ u=>un m n u v)))).trans (card_biUnion_le.trans ((sL (λ v _=>cR v)).trans ((by simp:∑ _v∈t,4=t.card*4).trans_le ((Nat.mul_le_mul_right 4 r).trans_eq (by norm_num)))));have H:w⊆zC D:=filter_subset _ _;have:=cS H;have:=C H;change zB (m*n)-4*m-4<=w.card;omega
def Y (M:zA):ℕ:=(if M.1 then 1 else 2)*(if M.2.1 then 1 else 4)*(if M.2.2 then 1 else 6)
lemma aL (M:zA):1<=Y M:=by
 rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
lemma ax (M:zA):Y M<=48:=by
 rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
def a8 (A D:zA):uj:=!(A.1 && D.1) && !(A.2.1 && D.2.1) && !(A.2.2 && D.2.2)
lemma aM (D:zA):a8 f3 D=true:=by
 rcases D with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
lemma xx {x y:ℕ} (F:0<x) (E:x%2=1\/y%2=1) (hk:a8 (zH x) (zH y)=true):Co x y<->∀ q∈pF (x),¬ q∣y:=⟨λ j q D f=>(pM (l.mp D).1).not_dvd_one (j ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors (l.mp D).1) f),λ i=>by{by_contra b;obtain ⟨p,w,s,r⟩:=Nat.Prime.not_coprime_iff_dvd.mp b;have A:11<=p:=by{by_contra jD;have c:p<=10:=by{omega};simp only[a8,zH,uo,Bool.not_eq_true'] at hk;interval_cases p <;> first |exact absurd w (by decide)|(rcases E with h|h <;> omega)|simp[s,r] at hk};exact i p (l.mpr ⟨mem_primeFactors.mpr ⟨w,s,F.ne'⟩,A⟩) r}⟩
lemma b6 {N y e:ℕ} (B:y∈oL N) (t7:e∈eL N) (k:a8 (zH y) (zH e)=true):Co y e<->∀ q∈pF (y),¬ q∣e:=
 xx (mO.mp B).1 (uq (mO.mp B).2.2) k
lemma wT {A D:zA}:a8 A D=true->a8 D A=true:=by rcases A with ⟨a,b,c⟩;rcases D with ⟨d,e,f⟩;revert a b c d e f;decide
lemma aW {N y e:ℕ} (D:y∈oL N) (he:e∈eL N) (k:a8 (zH y) (zH e)=true):Co y e<->∀ q∈pF (e),¬ q∣y:=
 Nat.coprime_comm.trans (xx (mE.mp he).1 (ur (mO.mp D).2.2) (wT k))
lemma c5 (N q b:ℕ) (F:0<q) (hb:b<q):|(((Icc 1 N).filter (λ x=>x%q=b)).card:R)-(N:R)/(q:R)|<=1:=by
 let S:=(Icc 1 N).filter (λ x=>x%q=b);have s:N/q<=S.card/\S.card<=N/q+1:=by
  by_cases z0:b=0;{subst z0;rw[show S.card=(Icc 1 (N/q)).card from card_bij (λ x _=>x/q) (λ x K=>by{rcases l.mp K with ⟨y,B⟩;have D:=(ag.mp y).1;have:=div_add_mod x q;have G:x=q*(x/q):=by{linarith};have i:1<=x/q:=by{rcases nA:x/q with _|_ <;>[{rw[nA,mul_zero] at G;omega};omega]};exact ag.mpr ⟨i,Nat.div_le_div_right (ag.mp y).2⟩}) (λ o t p u r=>by{rw[← div_add_mod o q,← div_add_mod p q,r,(l.mp t).2,(l.mp u).2]}) (λ k e=>by{simp only[ag] at e;exact ⟨k*q,l.mpr ⟨ag.mpr ⟨by nlinarith,(Nat.mul_le_mul_right q e.2).trans (div_mul_le_self N q)⟩,Nat.mul_mod_left k q⟩,Nat.mul_div_left k F⟩}),Nat.card_Icc,Nat.add_sub_cancel];omega}
  . exact ⟨(card_range (N/q)) ▸ card_le_card_of_injOn (λ k=>k*q+b) (λ k e=>by{simp only[mem_coe,ae] at e;have E:(k+1)*q<=N:=(Nat.mul_le_mul_right q e).trans (div_mul_le_self N q);refine l.mpr ⟨ag.mpr ⟨by dsimp;omega,by dsimp;nlinarith⟩,?_⟩;rw[Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod];exact mod_eq_of_lt hb}) (λ _ _ _ _ r=>by{dsimp at r;nlinarith}),(card_range (N/q+1)) ▸ card_le_card_of_injOn (λ x=>x/q) (λ x K=>ae.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ag.mp (l.mp K).1).2))) (λ o t p u r=>by{dsimp at r;rw[← div_add_mod o q,← div_add_mod p q,r,(l.mp t).2,(l.mp u).2]})⟩
 have v:=nP F;have c:(N:R)/(q:R)-1<((N/q:ℕ):R):=by{rw[sub_lt_iff_lt_add,y_ v];have:=div_add_mod N q;have:=mod_lt N F;exact_mod_cast (by nlinarith:N<(N/q+1)*q)};have A:((N/q:ℕ):R)<=(N:R)/(q:R):=(lD v).mpr (by exact_mod_cast div_mul_le_self N q);exact yB.mpr ⟨by linarith [nR s.1],by linarith [(by exact_mod_cast s.2:(S.card:R)<=((N/q:ℕ):R)+1)]⟩
def aE (D:uj) (M:zA):FN:=(range 210).filter (λ r=>(r%2 == 1)=D/\zH r=M)
lemma bx (D:uj) (M:zA):(aE D M).card=Y M:=by
 cases D <;> rcases M with ⟨a,b,c⟩ <;> cases a <;> cases b <;> cases c <;> decide +kernel
lemma bW (x:ℕ):zH (x%210)=zH x:=by have h3:(3∣x%210)<->3∣x:=dvd_mod_iff (by norm_num:3∣210);have D:(5∣x%210)<->5∣x:=dvd_mod_iff (by norm_num:5∣210);have E:(7∣x%210)<->7∣x:=dvd_mod_iff (by norm_num:7∣210);simp only[zH,h3,D,E]
lemma c8 (x:ℕ):(x%210)%2=x%2:=by omega
def J (N:ℕ) (D:uj) (M:zA):FN:=(if D then oL N else eL N).filter (λ x=>zH x=M)
lemma aC {N:ℕ} {D:uj} {M:zA} {x:ℕ}:x∈J N D M<->x∈Icc 1 N/\((x%210)%2 == 1)=D/\zH (x%210)=M:=by
 simp only[J,l,ag,bW,c8];cases D <;> simp[mO,mE,and_assoc]
lemma ai (N d:ℕ) (G:0<d) (I:Co d 210) (D:uj) (M:zA):|(((J N D M).filter (λ x=>d∣x)).card:R)-(Y M:R)/210*(N:R)/(d:R)|<=(Y M:R):=by have w:Co 210 d:=I.symm;let b:ℕ->ℕ:=λ r=>(chineseRemainder w r 0).1;have t:∀ r,b r<210*d:=λ r=>Nat.chineseRemainder_lt_mul w r 0 (by norm_num) G.ne';have y:∀ r,b r ≡ r [MOD 210]:=λ r=>(chineseRemainder w r 0).2.1;have p:∀ r,b r ≡ 0 [MOD d]:=λ r=>(chineseRemainder w r 0).2.2;have S:(J N D M).filter (λ x=>d∣x)=(aE D M).biUnion (λ r=>(Icc 1 N).filter (λ x=>x%(210*d)=b r)):=by{ext x;simp only[l,aC,ab,ag];constructor;{rintro ⟨⟨E,L,K⟩,B⟩;refine ⟨x%210,l.mpr ⟨ae.mpr (mod_lt x (by norm_num)),L,K⟩,E,?_⟩;have f:x ≡ b (x%210) [MOD (210*d)]:=(Nat.modEq_and_modEq_iff_modEq_mul w).mp ⟨(ModEq.trans (by simp[ModEq]) (y (x%210)).symm),(ModEq.trans (Nat.modEq_zero_iff_dvd.mpr B) (p (x%210)).symm)⟩;rwa[ModEq,mod_eq_of_lt (t _)] at f};{rintro ⟨r,H,E,i⟩;have Q:=l.mp H;have s:x%210=r:=by{have Z:=(ModEq.of_mul_right d (by rw[ModEq,i,mod_eq_of_lt (t r)])).trans (y r);simpa[ModEq,mod_eq_of_lt (ae.mp Q.1)] using Z};exact ⟨⟨E,s ▸ Q.2.1,s ▸ Q.2.2⟩,Nat.modEq_zero_iff_dvd.mp ((ModEq.of_mul_left 210 (by rw[ModEq,i,mod_eq_of_lt (t r)])).trans (p r))⟩}};rw[S,yF (λ u hu v F P=>by{change Disjoint _ _;rw[X];intro x A c;exact P (by{have sG:(b u)%210=u:=by{have:=y u;rw[ModEq] at this;rw[this,mod_eq_of_lt (ae.mp (l.mp hu).1)]};have F':(b v)%210=v:=by{have:=y v;rw[ModEq] at this;rw[this,mod_eq_of_lt (ae.mp (l.mp F).1)]};rw[← sG,← F',((l.mp A).2.symm.trans (l.mp c).2)]})})];have j:(∑ r∈aE D M,(((Icc 1 N).filter (λ x=>x%(210*d)=b r)).card:R))-(Y M:R)/210*(N:R)/(d:R)=∑ r∈aE D M,((((Icc 1 N).filter (λ x=>x%(210*d)=b r)).card:R)-(N:R)/((210*d:ℕ):R)):=by{rw[zU,am,bx,nsmul_eq_mul];push_cast;ring};push_cast;rw[j];exact (Finset.abs_sum_le_sum_abs _ _).trans ((sL (λ r _=>c5 N (210*d) (b r) (by omega) (t r))).trans_eq (by rw[am,bx,nsmul_eq_mul,mul_one]))
lemma xF (N:ℕ) (D:uj) (M:zA):|((J N D M).card:R)-(Y M:R)/210*(N:R)|<=48:=by have h:=ai N 1 (by norm_num) (by norm_num) D M;have o:(J N D M).filter (λ y=>1∣y)=J N D M:=by{ext y;simp};rw[o] at h;simp at h;exact h.trans (nR (ax M))
def I (N:ℕ) (y:FN) (A:zA):FN:=if A=f3 then J N true A \ y else J N true A
def E (N:ℕ) (F:FN) (D:zA):FN:=if D=f3 then J N false D \ F else J N false D
lemma aN {N:ℕ} {D:uj} {A B:zA} (v:A≠B):Disjoint (J N D A) (J N D B):=by rw[X];intro x w y;have h1:=(l.mp w).2;have h2:=(l.mp y).2;exact v (h1.symm.trans h2)
lemma bb {N:ℕ} {y:FN} {A B:zA} (v:A≠B):Disjoint (I N y A) (I N y B):=by have w:=@aN N true _ _ v;refine w.mono ?_ ?_;{dsimp[I];split_ifs <;> [exact sD;exact Finset.Subset.rfl]};{dsimp[I];split_ifs <;> [exact sD;exact Finset.Subset.rfl]}
lemma bc {N:ℕ} {D:FN} {A B:zA} (w:A≠B):Disjoint (E N D A) (E N D B):=by have y:=@aN N false _ _ w;refine y.mono ?_ ?_;{dsimp[E];split_ifs <;> [exact sD;exact Finset.Subset.rfl]};{dsimp[E];split_ifs <;> [exact sD;exact Finset.Subset.rfl]}
lemma aR {N:ℕ} {w:FN} (D:10^25<=N) (t:w⊆zJ N):univ.biUnion (I N w)=oL N \ w:=by
 ext y;simp only[ab,O,true_and,a7];constructor;{rintro ⟨A,s⟩;dsimp[I] at s;split_ifs at s with o;{rcases a7.mp s with ⟨r,v⟩;exact ⟨(l.mp r).1,v⟩};{refine ⟨(l.mp s).1,λ v=>o ?_⟩;have p:zH y=A:=(l.mp s).2;rw[← p];exact xE D (t v)}}
 . rintro ⟨u,v⟩;refine ⟨zH y,?_⟩;dsimp[I];split_ifs with o
   . exact a7.mpr ⟨l.mpr ⟨u,rfl⟩,v⟩
   . exact l.mpr ⟨u,rfl⟩
lemma aS {N:ℕ} {F:FN} (G:10^25<=N) (v:F⊆zE N):univ.biUnion (E N F)=eL N \ F:=by
 ext e;simp only[ab,O,true_and,a7];constructor;{rintro ⟨D,u⟩;dsimp[E] at u;split_ifs at u with r;{rcases a7.mp u with ⟨t,w⟩;exact ⟨(l.mp t).1,w⟩};{refine ⟨(l.mp u).1,λ w=>r ?_⟩;have s:zH e=D:=(l.mp u).2;rw[← s];exact xD G (v w)}}
 . rintro ⟨y,w⟩;refine ⟨zH e,?_⟩;dsimp[E];split_ifs with r
   . exact a7.mpr ⟨l.mpr ⟨y,rfl⟩,w⟩
   . exact l.mpr ⟨y,rfl⟩
lemma az {N:ℕ} {F:FN} (G:10^25<=N) (w:F⊆zE N) (y:F.card=zB N):zB N+∑ D:zA,(E N F D).card=N/2:=by have v:F⊆eL N:=λ e he=>(l.mp (w he)).1;have u:∑ D:zA,(E N F D).card=(eL N \ F).card:=(by rw[← yF (λ D₁ _ D₂ _ hne=>bc hne),aS G w]);rw[u,cS v,dh,y];have:=C v;rw[dh,y] at this;omega
def aj:zA ≃ Fin 8 where
 toFun M:=⟨(if M.1 then 4 else 0)+(if M.2.1 then 2 else 0)+(if M.2.2 then 1 else 0),by
  rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide⟩
 invFun k:=(k.val/4 == 1,(k.val/2)%2 == 1,k.val%2 == 1)
 left_inv M:=by rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
 right_inv k:=by fin_cases k <;> decide
def an (m n:ℕ) (F:FN) (D:zA):ℕ:=zB (m*n)+∑ M'∈UF (λ M':zA=>aj M'<aj D),(E (m*n) F M').card
def al (m n:ℕ) (F:FN) (D:zA):ℕ:=an m n F D+(E (m*n) F D).card
lemma ak {m n:ℕ} {F:FN} (D:zA):al m n F D-an m n F D=(E (m*n) F D).card:=by dsimp[al];omega
lemma aF {m n:ℕ} {D:FN} {y v:zA} (o:aj y<aj v):al m n D y<=an m n D v:=by
 dsimp[al,an];let t:=UF (λ w:zA=>aj w<aj y);let j:=UF (λ w:zA=>aj w<aj v);have r:insert y t⊆j:=by
  intro w u;rcases mI.mp u with rfl|u
  . exact l.mpr ⟨O _,o⟩
  . exact l.mpr ⟨O _,lt_trans (l.mp u).2 o⟩
 have p:y∉t:=(by simp only[t,l,O,true_and];exact lt_irrefl _);have s:∑ w∈t,(E (m*n) D w).card+(E (m*n) D y).card=∑ w∈insert y t,(E (m*n) D w).card:=(by rw[sum_insert p,add_comm]);have k:∑ w∈insert y t,(E (m*n) D w).card <=
  ∑ w∈j,(E (m*n) D w).card:=sum_le_sum_of_subset r
 rw[← s] at k;dsimp[t,j] at k;omega
lemma aA {m n:ℕ} {F:FN} (G:10^25<=m*n) (w:F⊆zE (m*n)) (y:F.card=zB (m*n)) (D:zA):al m n F D<=(Vs m n).card:=by
 dsimp[al,an];let S:=UF (λ M':zA=>aj M'<aj D);have u:D∉S:=(by simp only[S,l,O,true_and];exact lt_irrefl _);have v:∑ M'∈S,(E (m*n) F M').card+(E (m*n) F D).card=∑ M'∈insert D S,(E (m*n) F M').card:=(by rw[sum_insert u,add_comm]);have t:∑ M'∈insert D S,(E (m*n) F M').card <=
  ∑ M':zA,(E (m*n) F M').card:=sum_le_sum_of_subset (sU _)
 have s:=az G w y;rw[dJ];rw[← v] at t;dsimp[S] at t;omega
def a4 (m n:ℕ):uh (Pm m n):=zG m n 0 (zB (m*n))
def L (m n:ℕ) (E:FN) (D:zA):uh (Pm m n):=zG m n (an m n E D) (al m n E D)
lemma ap (m n:ℕ) (E:FN) (D:zA):Disjoint (a4 m n) (L m n E D):=xM (by dsimp[an];omega)
lemma aO {m n:ℕ} {D:FN} {w y:zA} (v:w≠y):Disjoint (L m n D w) (L m n D y):=by
 rcases lt_trichotomy (aj w) (aj y) with u|s|t
 . exact xM (aF u)
 . exact False.elim (v (aj.injective s))
 . exact (xM (aF t)).symm
def Mp (p:R) (a d:uj):R:=if a then (if d then 0 else 1/p) else (if d then 1/p else 1-2/p)
def aG (A D:zA):R:=Mp 3 A.1 D.1*Mp 5 A.2.1 D.2.1*Mp 7 A.2.2 D.2.2
def a5 (N:ℕ) (A D:zA):R:=(N:R)/2*aG A D-(if A=f3/\D=f3 then (zB N:R) else 0)
lemma bF {p:R} (hp:2<=p) (a d:uj):0<=Mp p a d:=by
 cases a <;> cases d <;> simp only[Mp,ite_true,ite_false,up];{rw[yA,div_le_one (by linarith)];exact hp};{positivity};{positivity}
 . exact le_rfl
lemma c6 (A D:zA):0<=aG A D:=by
 dsimp[aG];exact zR (zR (bF (by norm_num) _ _) (bF (by norm_num) _ _))
  (bF (by norm_num) _ _)
lemma b7 {A D:zA} (h:a8 A D=false):aG A D=0:=by
 rcases A with ⟨E,u,w⟩;rcases D with ⟨F,v,y⟩;dsimp[a8] at h;dsimp[aG,Mp];cases E <;> cases F <;> simp at h ⊢;{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}};{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}};{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}}
lemma bG:aG f3 f3=1/7:=by simp[aG,Mp];norm_num
lemma bX {N:ℕ} (t:10^25<=N) (A D:zA):0<=a5 N A D:=by
 dsimp[a5];by_cases u:A=f3/\D=f3
 . rw[if_pos u,u.1,u.2,bG];have E:=(zV t).2;have w:=zN t;have v:(0:R)<N:=(by exact_mod_cast (zD (by positivity) t))
   have y:(zB N:R)<=(N:R)/28:=by
    calc (zB N:R)<=(N:R)/(40*log N):=E
     _<=(N:R)/28:=by gcongr;linarith
   linarith
 {rw[if_neg u,sub_zero];exact zR (af (cN N) (by norm_num)) (c6 A D)}
lemma b8 {N:ℕ} {A D:zA} (h:0<a5 N A D):a8 A D=true:=by by_contra hc;have y:a8 A D=false:=Bool.eq_false_iff.mpr hc;have E:=b7 y;dsimp[a5] at h;rw[E] at h;split_ifs at h <;> linarith [cast_nonneg (α:=R) (zB N)]
lemma bz (f:uj->R):(∑ b:uj,f b)=f false+f true:=by rw[Fintype.sum_bool,add_comm]
lemma c9 (f:zA->R):(∑ M:zA,f M)=∑ D:uj,∑ b2:uj,∑ b3:uj,f (D,b2,b3):=by rw[Fintype.sum_prod_type];refine a0 rfl (λ D _=>?_);rw[Fintype.sum_prod_type]
lemma ca (A:zA):∑ D:zA,aG A D=(Y A:R)/105:=by
 rw[c9];rcases A with ⟨E,F,G⟩;simp only[aG,bz,Mp];cases E <;> cases F <;> cases G <;> norm_num[Y]
lemma cb (D:zA):∑ A:zA,aG A D=(Y D:R)/105:=by
 rw[c9];rcases D with ⟨E,F,G⟩;simp only[aG,bz,Mp];cases E <;> cases F <;> cases G <;> norm_num[Y]
lemma bA (N:ℕ) (A:zA):∑ D:zA,a5 N A D=(Y A:R)/210*(N:R)-(if A=f3 then (zB N:R) else 0):=by simp only[a5,zU,← zF,ca];by_cases w:A=f3 <;> simp[w] <;> ring
lemma bB (N:ℕ) (D:zA):∑ A:zA,a5 N A D=(Y D:R)/210*(N:R)-(if D=f3 then (zB N:R) else 0):=by simp only[a5,zU,← zF,cb];by_cases w:D=f3 <;> simp[w] <;> ring
lemma xy {N:ℕ} (D:uj) {w:FN} (v:w⊆if D then zJ N else zE N) (u:w.card=zB N) (F:10^25<=N) (M:zA):|((if D then I N w M else E N w M).card:R)-((Y M:R)/210*(N:R)-(if M=f3 then (zB N:R) else 0))|<=48:=by
 have o:=xF N D M;have p:((if D then I N w M else E N w M).card:R)-((Y M:R)/210*(N:R)-(if M=f3 then (zB N:R) else 0))=((J N D M).card:R)-(Y M:R)/210*(N:R):=by{cases D;{simp only[I,E,up,ite_false] at v ⊢;by_cases hM:M=f3 <;>[{subst hM;simp only[ite_true];have s:w⊆J N false f3:=λ e k=>l.mpr ⟨(l.mp (v k)).1,xD F (v k)⟩;rw[cS s,cast_sub (C s),u];ring};{simp only[hM,ite_false];ring}]};{simp only[I,E,ite_true] at v ⊢;by_cases hM:M=f3 <;>[{subst hM;simp only[ite_true];have s:w⊆J N true f3:=λ y k=>l.mpr ⟨(l.mp (v k)).1,xE F (v k)⟩;rw[cS s,cast_sub (C s),u];ring};{simp only[hM,ite_false];ring}]}};rwa[p]
lemma aX {N:ℕ} {w:FN} (v:w⊆zJ N) (u:w.card=zB N) (E:10^25<=N) (A:zA):|((I N w A).card:R)-∑ D:zA,a5 N A D|<=48:=by rw[bA];exact xy true v u E A
lemma aY {N:ℕ} {F:FN} (y:F⊆zE N) (w:F.card=zB N) (G:10^25<=N) (D:zA):|((E N F D).card:R)-∑ A:zA,a5 N A D|<=48:=by rw[bB];exact xy false y w G D
lemma au {N:ℕ} {y:FN} (u:y⊆zJ N) (v:y.card=zB N) (p:10^25<=N) (A:zA):0<(I N y A).card:=by
 have w:=(yB.mp (aX u v p A)).1;rw[bA] at w;have D:(1:R)<=Y A:=(by exact_mod_cast aL A);have s:(10^25:R)<=N:=(by exact_mod_cast p);have E:=(zV p).2;have r:=zN p;have t:(zB N:R)<=(N:R)/2000:=by
  calc (zB N:R)<=(N:R)/(40*log N):=E
   _<=(N:R)/2000:=by gcongr;linarith
 have F:(0:R)<((I N y A).card:R):=(by split_ifs at w <;> nlinarith);exact_mod_cast F
lemma bY (k m:ℕ) (hk:1<=k):∑ j∈range (m+1),(-1:R)^j*(k.choose j:R)=(-1:R)^m*((k-1).choose m:R):=by
 induction m with
|zero=>simp
|succ m ih =>
  rw[sum_range_succ,ih];have y:k=(k-1)+1:=(by omega);have w:k.choose (m+1)=(k-1).choose m+(k-1).choose (m+1):=(by conv_lhs=>rw[y,Nat.choose_succ_succ]);rw[w];push_cast;rw[pow_succ];ring
lemma ar {S:FN} (g:∀ q∈S,q.Prime) {y:ℕ}:(∏ q∈S,q)∣y<->∀ q∈S,q∣y:=by
 induction S using Finset.induction with
|empty=>simp
|@insert a S ha ih =>
  rw[prod_insert ha];have w:a.Prime:=g a (mem_insert_self a S);have v:∀ q∈S,q.Prime:=λ q s=>g q (mem_insert_of_mem s);have o:=ih v;constructor
  . intro r q s;rcases mI.mp s with rfl|j
    . exact dvd_trans (dvd_mul_right q _) r
    . exact o.mp (dvd_trans (dvd_mul_left _ _) r) q j
  . intro p;have u:a∣y:=p a (mem_insert_self a S);have t:(∏ q∈S,q)∣y:=o.mpr (λ q s=>p q (mem_insert_of_mem s))
    have k:Co a (∏ q∈S,q):=by
     refine Coprime.prod_right (λ q s=>?_);have i:a≠q:=λ h=>ha (h ▸ s)
     exact w.coprime_iff_not_dvd.mpr (λ D =>
      i ((pq w (v q s)).mp D))
    exact k.mul_dvd_of_dvd_of_dvd u t
lemma bt (Q:FN) (E:∀ q∈Q,q.Prime) (y r:ℕ) (I:1<=r):∑ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q)∣y then 1 else 0)<=(if ∀ q∈Q,¬ q∣y then (1:R) else 0):=by let D:=Q.filter (λ q=>q∣y);have A:∀ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q)∣y then 1 else 0)=if S∈D.powerset.filter (λ S=>S.card<=2*r-1) then (-1:R)^S.card else 0:=λ S K=>by{have G:=aq.mp (l.mp K).1;have e:∀ q∈S,q.Prime:=λ q f=>E q (G f);by_cases hd:(∏ q∈S,q)∣y <;>[rw[if_pos hd,mul_one,if_pos (l.mpr ⟨aq.mpr (λ q f=>l.mpr ⟨G f,(ar e).mp hd q f⟩),(l.mp K).2⟩)];rw[if_neg hd,mul_zero,if_neg (λ F=>hd ((ar e).mpr (λ q f=>(l.mp (aq.mp (l.mp F).1 f)).2)))]]};have p:∑ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q)∣y then 1 else 0)=∑ S∈D.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card:=by{rw[a0 rfl A,← sum_filter];congr 1;ext S;simp only[l,aq];exact ⟨λ ⟨⟨_,w⟩,v,_⟩=>⟨v,w⟩,λ ⟨v,w⟩=>⟨⟨v.trans (filter_subset _ Q),w⟩,v,w⟩⟩};rw[p];by_cases Z:D=∅ <;>[{rw[if_pos (λ q f c=>by{have:q∈D:=l.mpr ⟨f,c⟩;rw[Z] at this;exact (yN q) this}),Z,Finset.powerset_empty];simp[Finset.filter_singleton]};{have k:=z_.mpr Z;rw[if_neg (λ o=>let ⟨q,P⟩:=k;o q (l.mp P).1 (l.mp P).2),show D.powerset.filter (λ S=>S.card<=2*r-1)=(range (2*r)).biUnion (λ j=>(pC D) j) by{ext S;simp only[l,aq,ab,ae,mP];exact ⟨λ ⟨v,_⟩=>⟨S.card,by omega,v,rfl⟩,λ ⟨_,_,v,h⟩=>⟨v,by{rw[h];omega}⟩⟩},sum_biUnion (λ i _ j _ T=>by{change Disjoint (pC D i) (pC D j);rw[X];intro S H hj;exact T ((mP.mp H).2.symm.trans (mP.mp hj).2)}),a0 rfl (λ j _=>((a0 rfl (λ S K=>by rw[(mP.mp K).2])).trans (by rw[am,xV,nsmul_eq_mul,mul_comm]):(∑ S∈(pC D) j,(-1:R)^S.card)=(-1:R)^j*(D.card.choose j:R))),show 2*r=(2*r-1)+1 by omega,bY D.card (2*r-1) (yP.mpr k),show (-1:R)^(2*r-1)=-1 by{rw[show 2*r-1=2*(r-1)+1 by omega,pow_succ,pow_mul];norm_num}];linarith [cN ((D.card-1).choose (2*r-1))]}]
lemma bH:(23/10:R)<log 11:=by have h1:exp 1<(2.7182818286:R):=exp_one_lt_d9;have v:exp 23<(11:R)^10:=(by rw[show (23:R)=((23:ℕ):R)*1 by norm_num,exp_nat_mul];have hp:exp 1^23<(2.7182818286:R)^23:=pow_lt_pow_left₀ h1 (zK 1).le (by norm_num);exact lt_trans hp (by norm_num));have y:(exp (23/10:R))^10<(11:R)^10:=(by rw[← exp_nat_mul];norm_num;exact lt_of_lt_of_eq v (by norm_num));have w:exp (23/10:R)<(11:R):=lt_of_pow_lt_pow_left₀ 10 (by norm_num) y;exact (lt_log_iff_exp_lt (by norm_num)).mpr w
lemma c0 {N:ℕ} (E:10^25<=N) {Q:FN} (u:∀ q∈Q,11<=q) (w:∏ q∈Q,q<=N^4):(Q.card:R)<=(18/10:R)*log N:=by
 have t:(0:R)<N:=(by exact_mod_cast (zD (by positivity) E));have v:11^Q.card<=N^4:=by
  calc 11^Q.card=∏ _q∈Q,11:=by simp
   _<=∏ q∈Q,q:=prod_le_prod' (λ q hq=>u q hq)
   _<=N^4:=w
 have y:(11:R)^Q.card<=(N:R)^4:=(by exact_mod_cast v);have r:(Q.card:R)*log 11<=4*log N:=by
  calc (Q.card:R)*log 11=log ((11:R)^Q.card):=by rw[log_pow]
   _<=log ((N:R)^4):=gL (by positivity) y
   _=4*log N:=by rw[log_pow];norm_num
 have D:=bH;have s:(0:R)<=Q.card:=cN _;nlinarith
def U (x:R):R:=(1/3:R)*log ((11/10:R)*x+2)
def ao (j:ℕ):ℕ:=6*(j/2+1)+(if j%2=0 then 5 else 7)
lemma bp:StrictMono ao:=by
 intro i j D;dsimp[ao];rcases mod_two_eq_zero_or_one i with w|w <;>
  rcases mod_two_eq_zero_or_one j with y|y <;>
  simp[w,y] <;> omega
lemma bI {q:ℕ} (r:11<=q) (h2:¬ 2∣q) (h3:¬ 3∣q):∃ j:ℕ,ao j=q:=by have D:q%2=1:=(by omega);have u:q%3=1\/q%3=2:=(by omega);rcases u with u|u;{have t:q%6=1:=by{omega};have s:13<=q:=(by omega);have v:2<=q/6:=(by omega);refine ⟨2*(q/6-2)+1,?_⟩;dsimp[ao];have y:(2*(q/6-2)+1)%2=1:=(by omega);have w:(2*(q/6-2)+1)/2=q/6-2:=(by omega);rw[y,w];simp;omega};{have t:q%6=5:=by{omega};have v:1<=q/6:=(by omega);refine ⟨2*(q/6-1),?_⟩;dsimp[ao];have y:(2*(q/6-1))%2=0:=(by omega);have w:(2*(q/6-1))/2=q/6-1:=(by omega);rw[y,w];simp;omega}
lemma bd {N:ℕ} (E:10^25<=N) {Q:FN} (I:∀ q∈Q,q.Prime) (c:∀ q∈Q,11<=q) (D:∏ q∈Q,q<=N^4):∑ q∈Q,1/(q:R)<=U (log N):=by
 let y:=Q.orderIsoOfFin rfl;have s:∀ i:Fin Q.card,∃ j:ℕ,ao j=(y i).1:=λ i=>by{have F:=I _ (y i).2;have:=c _ (y i).2;exact bI this (λ h=>by{have:=(pq prime_two F).mp h;omega}) (λ h=>by{have:=(pq (by norm_num:um 3) F).mp h;omega})};have r:∀ i:Fin Q.card,ao i.val<=(y i).1:=λ i=>by{rcases i with ⟨A,B⟩;induction A with|zero=>{dsimp[ao];exact c _ (y ⟨0,B⟩).2}|succ A ih=>{have G:=Nat.lt_of_succ_lt B;obtain ⟨j,hj⟩:=s ⟨A+1,B⟩;have p:(y ⟨A,G⟩).1<(y ⟨A+1,B⟩).1:=y.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self A):(⟨A,G⟩:Fin Q.card)<⟨A+1,B⟩);rw[← hj] at p ⊢;exact bp.monotone (bp.lt_iff_lt.mp ((ih G).trans_lt p))}};have v:∑ q∈Q,1/(q:R)<=∑ j∈range Q.card,1/(ao j:R):=by{rw[(sum_bij (λ i _=>(y i).1) (λ i _=>(y i).2) (λ _ _ _ _ h=>y.injective (zO h)) (λ q hq=>⟨y.symm ⟨q,hq⟩,O _,us uv (y.apply_symm_apply ⟨q,hq⟩)⟩) (λ _ _=>rfl)).symm,← Fin.sum_univ_eq_sum_range (λ j=>1/(ao j:R))];exact sL (λ i _=>b5 (nP (by{dsimp[ao];split_ifs <;> omega}:0<ao i.val)) (nR (r i)))};let t:=(Q.card+1)/2;have M:∑ j∈range Q.card,1/(ao j:R)<=∑ m∈range t,(2:R)/((6*(m+1)+5:ℕ):R):=
  (zY (Finset.range_mono (by omega:Q.card<=2*t)) (λ _ _ _=>by positivity:(∀ x∈range (2*t),x∉range Q.card->(0:R)<=1/(ao x:R)))).trans ((by{clear v r s;induction t with|zero=>simp|succ k ih=>{rw[Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih];ring}}:∑ j∈range (2*t),1/(ao j:R)=∑ m∈range t,(1/(ao (2*m):R)+1/(ao (2*m+1):R))) ▸ sL λ m _=>by{have K:ao (2*m)=6*(m+1)+5:=by{dsimp[ao];simp[Nat.mul_mod_right,Nat.mul_div_right _ (by omega:0<2)]};have J:ao (2*m+1)=6*(m+1)+7:=by{dsimp[ao];rw[show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega];simp};rw[K,J];have Y:=b5 (by positivity:(0:R)<((6*(m+1)+5:ℕ):R)) (nR (by omega:6*(m+1)+5<=6*(m+1)+7));have P:(2:R)/((6*(m+1)+5:ℕ):R)=(1:R)/((6*(m+1)+5:ℕ):R)+(1:R)/((6*(m+1)+5:ℕ):R):=by{ring};linarith})
 have T:∑ m∈range t,(2:R)/((6*(m+1)+5:ℕ):R)<=(1/3:R)*(log ((6*t+5:ℕ):R)-log 5):=
  (sL (λ m _=>(by{have ha:(0:R)<((6*(m+1)+5:ℕ):R):=by{positivity};have hb:(0:R)<((6*m+5:ℕ):R):=by{positivity};have f:1-(6:R)/((6*(m+1)+5:ℕ):R)<=exp (-((6:R)/((6*(m+1)+5:ℕ):R))):=by{have:=yD (-((6:R)/((6*(m+1)+5:ℕ):R)));linarith};rw[show 1-(6:R)/((6*(m+1)+5:ℕ):R)=((6*m+5:ℕ):R)/((6*(m+1)+5:ℕ):R) by{push_cast;field_simp;ring}] at f;have w:=log_le_iff_le_exp (yV hb ha) |>.mpr f;rw[log_div hb.ne' ha.ne'] at w;linarith [show (2:R)/((6*(m+1)+5:ℕ):R)=(1/3:R)*((6:R)/((6*(m+1)+5:ℕ):R)) by ring]}:(2:R)/((6*(m+1)+5:ℕ):R)<=(1/3:R)*(log ((6*(m+1)+5:ℕ):R)-log ((6*m+5:ℕ):R))))).trans_eq (by{rw[← zF];congr 1;induction t with|zero=>simp|succ k ih=>{rw[sum_range_succ,ih];push_cast;ring}})
 have H:(1/3:R)*(log ((6*t+5:ℕ):R)-log 5)<=U (log N):=by{dsimp[U];rw[(log_div (by positivity) (by norm_num)).symm];have L:=c0 E c D;have W:((6*t+5:ℕ):R)<=3*(Q.card:R)+8:=by{exact_mod_cast (by dsimp[t];omega:6*t+5<=3*Q.card+8)};have S:=zN E;exact z (gL (by positivity) (by{nlinarith}:(((6*t+5:ℕ):R)/5)<=(11/10:R)*log N+2)) (by norm_num)};exact v.trans (M.trans (T.trans H))
lemma aD (Q:FN) (f:ℕ->R) (F:∀ q∈Q,0<=f q) (j:ℕ):∑ S∈(pC Q) j,∏ q∈S,f q<=(∑ q∈Q,f q)^j/(fc j:R):=by
 rw[lD (nP (yM j)),mul_comm];induction j with
|zero=>simp
|succ j ih =>{let g:=(pC Q);have A:((fc (j+1)):R)*∑ S∈g (j+1),∏ q∈S,f q=(fc j:R)*∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q:=by{rw[xH,zF,zF];push_cast;exact a0 rfl (λ _ _=>by ring)};have t:∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q=∑ S∈g (j+1),∑ q∈S,f q*∏ r∈S.erase q,f r:=a0 rfl (λ S E=>by{rw[a0 rfl (λ q hq=>Finset.mul_prod_erase S f hq),am,(mP.mp E).2,nsmul_eq_mul]});have u:∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q=∑ q∈Q,f q*∑ T∈(pC (Q.erase q)) j,∏ r∈T,f r:=by{rw[t];simp_rw[zF];rw[Finset.sum_sigma',Finset.sum_sigma'];refine sum_bij (λ x _=>⟨x.2,x.1.erase x.2⟩) (λ x I=>?_) (λ x₁ I₁ x₂ I₂ jL=>?_) (λ y J=>?_) (λ _ _=>rfl);{rcases yQ.mp I with ⟨E,b⟩;rcases mP.mp E with ⟨G,o⟩;exact yQ.mpr ⟨G b,mP.mpr ⟨λ r Z=>let ⟨M,P⟩:=zo.mp Z;zo.mpr ⟨M,G P⟩,by{rw[yH b,o];omega}⟩⟩};{rcases yQ.mp I₁ with ⟨_,L⟩;rcases yQ.mp I₂ with ⟨_,K⟩;have i:x₁.2=x₂.2:=us Sigma.fst jL;have B:x₁.1.erase x₁.2=x₂.1.erase x₂.2:=us Sigma.snd jL;exact Sigma.ext (by rw[← yR L,← yR K,B,i]) (by simp[i])};{rcases yQ.mp J with ⟨H,D⟩;rcases mP.mp D with ⟨p,s⟩;have k:y.1∉y.2:=λ h=>(zo.mp (p h)).1 rfl;exact ⟨⟨insert y.1 y.2,y.1⟩,yQ.mpr ⟨mP.mpr ⟨Finset.insert_subset H (p.trans (xX _ _)),by rw[xW k,s]⟩,mem_insert_self _ _⟩,Sigma.ext rfl (by simp[Finset.erase_insert k])⟩}};have v:∑ q∈Q,f q*∑ T∈(pC (Q.erase q)) j,∏ r∈T,f r<=(∑ q∈Q,f q)*∑ T∈g j,∏ r∈T,f r:=by{rw[yW];exact sL (λ q hq=>z (zY (λ T D=>let ⟨p,z2⟩:=mP.mp D;mP.mpr ⟨p.trans (xX _ _),z2⟩) (λ T D _=>aB λ r Z=>F r ((mP.mp D).1 Z))) (F q hq))};rw[A,u];exact (z v (cN _)).trans (((by ring:(fc j:R)*((∑ q∈Q,f q)*∑ T∈g j,∏ r∈T,f r)=(∑ q∈Q,f q)*((fc j:R)*∑ T∈g j,∏ r∈T,f r)).trans_le (z ih (sum_nonneg F))).trans_eq (pow_succ' _ _).symm)}
lemma aZ {k:ℕ} {x:R} (t:(k:R)<=x) (j:ℕ):(k.choose j:R)<=x^j/(fc j:R):=by
 have y:(0:R)<(fc j:R):=(by exact_mod_cast yM j);rw[lD y];have u:fc j*k.choose j=dF k j:=(Nat.descFactorial_eq_factorial_mul_choose k j).symm;have w:dF k j<=k^j:=Nat.descFactorial_le_pow k j;have v:(0:R)<=(k:R):=cN k
 calc (k.choose j:R)*(fc j:R)
 =((fc j*k.choose j:ℕ):R):=by push_cast;ring
  _=((dF k j:ℕ):R):=by rw[u]
  _<=(k:R)^j:=by exact_mod_cast w
  _<=x^j:=pL v t j
lemma bj {m d:ℕ}:m^d*fc m<=(fc (m+d)):=by
 induction d with
|zero=>simp
|succ d ih =>
  rw[show m+(d+1)=(m+d)+1 by omega,xH,pow_succ]
  calc m^d*m*fc m
  =m*(m^d*fc m):=by ring
   _<=(m+d+1)*(fc (m+d)):=Nat.mul_le_mul (by omega) ih
lemma b0 {q:ℕ} (hq:11<=q):exp (-(11/10:R)/(q:R))<=1-1/(q:R):=by have y:(0:R)<q:=(by exact_mod_cast (by omega:0<q));have r:(11:R)<=q:=(by exact_mod_cast hq);have s:1+(11/10:R)/(q:R)<=exp ((11/10:R)/(q:R)):=(by simpa[add_comm] using yD ((11/10:R)/(q:R)));have u:exp (-(11/10:R)/(q:R))=(exp ((11/10:R)/(q:R)))⁻¹:=(by rw[neg_div,exp_neg]);rw[u];have t:(exp ((11/10:R)/(q:R)))⁻¹<=(1+(11/10:R)/(q:R))⁻¹:=yO (by positivity) s;refine t.trans ?_;have v:(1+(11/10:R)/(q:R))⁻¹=(10*(q:R))/(10*(q:R)+11):=(by field_simp);have w:1-1/(q:R)=((q:R)-1)/(q:R):=(by field_simp);rw[v,w,yK (by positivity) y];nlinarith
lemma br (x:R) (E:57<=x):let r:=floor (3*U x)+2;let m:=2*r;2*(1/2:R)^m<=(741/100000:R)*exp (-(11/10:R)*U x):=by intro r m;have g:(1386/1000:R)<=U x:=by{dsimp[U];have D:=gL (by norm_num:(0:R)<64) (by linarith:(64:R)<=(11/10:R)*x+2);rw[show (64:R)=2^6 by norm_num,log_pow] at D;push_cast at D;linarith [log_two_gt_d9]};have k:6*U x+2<=(m:R):=by{have G:=lt_floor_add_one (3*U x);dsimp[m,r];push_cast;linarith};have i:=log_two_gt_d9;have b:2*exp (-(m:R)*log 2+(11/10:R)*U x)<=(741/100000:R):=by{have h1:=exp_le_exp.mpr (by nlinarith:-(m:R)*log 2+(11/10:R)*U x<=-(5624/1000:R));have F:exp (-(5624/1000:R))<=(1/270:R):=by{rw[exp_neg];have o:(2.7182818283:R)^5<=exp 5:=by{rw[show (5:R)=((5:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (by norm_num) exp_one_gt_d9.le 5};have e:(1078/1000:R)^8<=exp (624/1000:R):=by{have hp:=pL (by norm_num) (by linarith [yD (78/1000:R)]:(1078/1000:R)<=exp (78/1000:R)) 8;rw[← exp_nat_mul] at hp;exact hp.trans_eq (us exp (by norm_num))};rw[show exp (5624/1000:R)=exp 5*exp (624/1000:R) by{rw[← exp_add];norm_num}];have A:(270:R)<=exp 5*exp (624/1000:R):=by{nlinarith [(by norm_num:(1484/10:R)<=(2.7182818283:R)^5),(by norm_num:(1820/1000:R)<=(1078/1000:R)^8),zK 5,zK (624/1000:R)]};rw[one_div,inv_le_comm₀ (zS (zK _) (zK _)) (by norm_num)];linarith};linarith};rw[(by{rw[show (1/2:R)=exp (-log 2) by{rw[exp_neg,exp_log (by norm_num)];norm_num},← exp_nat_mul];congr 1;ring}:(1/2:R)^m=exp (-(m:R)*log 2)),show exp (-(m:R)*log 2)=exp (-(m:R)*log 2+(11/10:R)*U x)*exp (-(11/10:R)*U x) by{rw[← exp_add];congr 1;ring}];nlinarith [zK (-(11/10:R)*U x)]
lemma bS (k n:ℕ) {d:R} (D:0<=d):(2.7182818283:R)^k*(1+d)^n<=exp ((k:R)+(n:R)*d):=by have w:=exp_one_gt_d9;have y:(2.7182818283:R)^k<=exp (k:R):=(by rw[← mul_one (k:R),exp_nat_mul];exact pL (by norm_num) w.le k);have v:(1+d)^n<=exp ((n:R)*d):=by{have h1:1+d<=exp d:=(by linarith [yD d]);rw[exp_nat_mul];exact pL (by linarith) h1 n};rw[exp_add];exact mM y v (by positivity) (zK _).le
lemma a6 (y u:R) (E:0<y) (k n:ℕ) {d:R} (D:0<=d) (w:y<=(2.7182818283:R)^k*(1+d)^n) (hu:(k:R)+(n:R)*d<=u):log y<=u:=((log_le_iff_le_exp E).mpr (w.trans (bS k n D))).trans hu
lemma q6 (x b:R) (k m:ℕ) (d:R) (D:0<x:=by norm_num) (h1:x<=(2718/1000:R)^k*(1+d)^m:=by norm_num) (h2:(k:R)+(m:R)*d<=b:=by norm_num) (h3:0<=d:=by norm_num):log x<=b:=a6 x b D k m h3 (h1.trans (V (pL (by norm_num) (by norm_num) k) (zi (by linarith) m))) h2
lemma xz {x:R} (E:0<=x):((2*(floor (3*U x)+2):ℕ):R)<=6*U x+4:=by have D:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));have F:=Nat.floor_le (by positivity:0<=3*U x);push_cast;linarith
lemma xQ {x:R} (D:57<=x):6*U x+3<=(18/10:R)*x:=by have E:=xu (by linarith:(0:R)<=(11/10:R)*x+2);have F:sqrt ((11/10:R)*x+2)<=((11/10:R)*x+2)/8:=by{rw[sqrt_le_iff];exact ⟨by linarith,by nlinarith⟩};dsimp[U];linarith
lemma xG {x:R} {m:ℕ} (K F E I H J:R) (D:ℕ) (hx:K<=x) (hX:x<=F) (Q:57<=x) (hk:(m:R)<=6*U x+4) (kF:m%2=0) (L:12<=m) (hU:log ((11/10:R)*F+2)<=3*E) (Z:log (48*(D:R))<=I) (S:log J<=H) (P:0<K:=by norm_num) (hM:6*E+4<(if D%2=0 then (D+2:ℕ) else (D+1:ℕ)):=by norm_num) (tW:(18/10:R)*F<=11*J:=by norm_num) (W:I+((D-1:ℕ):R)*(1+H)<=K-11.7-(11/10:R)*E:=by norm_num):log (48*(m:R))+((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R)))<=x-log 105000-(11/10:R)*U x:=by have w:=nP (Nat.sub_pos_of_lt (zD (by norm_num:1<12) L));have v:(11:R)<=((m-1:ℕ):R):=nR (by omega:11<=m-1);have tU:U x<=E:=by{dsimp[U];have:=gL (by linarith:(0:R)<(11/10:R)*x+2) (by linarith:(11/10:R)*x+2<=(11/10:R)*F+2);linarith};have G:m<=D:=by{by_contra jD;by_cases hp:D%2=0 <;>[{have S':((D+2:ℕ):R)<=(m:R):=nR (by omega);rw[if_pos hp] at hM;linarith};{have S':((D+1:ℕ):R)<=(m:R):=nR (by omega);rw[if_neg hp] at hM;linarith}]};have tO:=nR G;have Y:=nR (by omega:m-1<=D-1);have mK:(0:R)<(m:R):=nP (by omega);have Z':log (48*(m:R))<=I:=(gL (by linarith) (by linarith)).trans Z;have tV:log ((18/10:R)*x/((m-1:ℕ):R))<=H:=((gL (yV (zS (by norm_num) (zD P hx)) w) ((dV w).mpr (by{have:0<=J:=by{linarith};nlinarith}))).trans S);have y:0<=1+log ((18/10:R)*x/((m-1:ℕ):R)):=by{have:=xQ Q;have p:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by omega:1<=m)];norm_num};have:=log_nonneg ((lD w).mpr (by linarith:1*((m-1:ℕ):R)<=(18/10:R)*x));linarith};have o:log 105000<=11.7:=q6 105000 11.7 11 5 0.14;have:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));nlinarith
lemma bu:∀ {N:ℕ} (_P:10^25<=N), let x:=log N;let r:=floor (3*U x)+2;let m:=2*r;48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1)<=(2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)):=λ {N} P=>by
 intro x r m;have H:57<=x:=zN P;have k:=xz (by linarith:0<=x);have J:12<=m:=by{have h6:6*U x+2<=(m:R):=by{have y1:=lt_floor_add_one (3*U x);dsimp[m,r];push_cast;linarith};have y2:(1386/1000:R)<=U x:=by{dsimp[U];have I:=gL (by norm_num:(0:R)<64) (by linarith:(64:R)<=(11/10:R)*x+2);rw[show (64:R)=2^6 by norm_num,log_pow] at I;push_cast at I;linarith [log_two_gt_d9]};have:(10.3:R)<=(m:R):=by{linarith};have zs:11<=m:=by{by_contra M;have:(m:R)<=10:=by{exact_mod_cast Nat.lt_succ_iff.mp (lt_of_not_ge M)};linarith};dsimp[m] at zs ⊢;omega};have w0:0< m-1:=by{dsimp[m,r];omega};have w:=nP w0;have v:(11:R)<=((m-1:ℕ):R):=by{exact_mod_cast (by dsimp[m,r] at J ⊢;omega:11<=m-1)};have G:=nP (zD (by positivity) P);rw[← exp_log (by positivity:0<48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1)),← exp_log (by positivity:0<(2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)))];apply exp_le_exp.mpr;have s:log (48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1))=log (48*(m:R))+((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R))):=by{rw[log_mul (by positivity) (by positivity),log_pow,show exp 1*((18/10:R)*x)/((m-1:ℕ):R)=exp 1*((18/10:R)*x/((m-1:ℕ):R)) by ring,log_mul (zK 1).ne' (by positivity),log_exp]};have t:log ((2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)))=x-log 105000-(11/10:R)*U x:=by{rw[show (2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x))=(N:R)*(exp (-(11/10:R)*U x)/105000) by ring,log_mul G.ne' (by positivity),log_div (zK _).ne' (by norm_num),log_exp];dsimp[x];ring};rw[s,t];have D:m%2=0:=by{dsimp[m];omega};rcases le_or_gt x 62 with Z|Z <;> [exact xG 57 62 1.44 6.4 2.35 10.2 12 H Z H k D J (q6 ((11/10:R)*62+2) (3*1.44) 4 4 0.08) (q6 (48*12) 6.4 6 4 0.1) (q6 10.2 2.35 2 4 0.0875);skip];rcases le_or_gt x 78 with T|T <;> [exact xG 62 78 1.50 6.4 2.60 12.8 12 Z.le T H k D J (q6 ((11/10:R)*78+2) (3*1.50) 4 5 0.1) (q6 (48*12) 6.4 6 4 0.1) (q6 12.8 2.60 2 4 0.15);skip];rcases le_or_gt x 140 with A|A <;> [exact xG 78 140 1.70 6.55 3.20 23 14 T.le A H k D J (q6 ((11/10:R)*140+2) (3*1.70) 5 1 0.1) (q6 (48*14) 6.55 6 4 0.1375) (q6 23 3.20 3 2 0.1);skip];rcases le_or_gt x 300 with b|b <;> [exact xG 140 300 1.97 7 4 50 15 A.le b H k D J (q6 ((11/10:R)*300+2) (3*1.97) 5 4 0.225) ((gL (by norm_num) (by norm_num:(48*(15:ℕ):R)<=1000)).trans (q6 1000 7 7 0 0)) (q6 50 4 4 0 0);skip];have o:=q6 105000 11.7 11 5 0.14;have p:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by omega:1<=m)];norm_num};have y:0<=1+log ((18/10:R)*x/((m-1:ℕ):R)):=by{have:=xQ H;have z2:1<=(18/10:R)*x/((m-1:ℕ):R):=(lD w).mpr (by linarith);linarith [log_nonneg z2]};let u:=log (2*x);have z6:exp (63/10:R)<=600:=by{have y0:exp 6<=(2.7182818286:R)^6:=by{rw[show (6:R)=((6:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (zK 1).le exp_one_lt_d9.le 6};have W:exp (3/10:R)<=1/(7/10:R):=by{have y4:(7/10:R)<=exp (-(3/10:R)):=by{linarith [yD (-(3/10:R))]};rw[show exp (3/10:R)=(exp (-(3/10:R)))⁻¹ by{rw[exp_neg,inv_inv]},one_div];exact yO (by norm_num) y4};rw[show exp (63/10:R)=exp 6*exp (3/10:R) by{rw[← exp_add];norm_num}];have Y:(2.7182818286:R)^6<=404:=by{norm_num};nlinarith [zK 6,zK (3/10:R)]};have g:(63/10:R)<=u:=(Real.le_log_iff_exp_le (by positivity)).mpr (z6.trans (by linarith));have L:U x<=u/3:=by{dsimp[U,u];linarith [gL (by positivity) (by linarith:(11/10:R)*x+2<=2*x)]};have zp:((m-1:ℕ):R)<=2*u+3:=by{linarith only[k,p,L]};have zg:log ((18/10:R)*x/((m-1:ℕ):R))<=u:=gL (by positivity) ((dV w).mpr (by nlinarith only[v,b]));have i:log (48*(m:R))<=(1/10:R)*u+6.2:=by{have Q:=log_le_sub_one_of_pos (by positivity:(0:R)<48*(m:R)/1000);rw[log_div (by positivity) (by norm_num)] at Q;have F:=q6 1000 7 7 0 0;linarith only[Q,F,k,L]};have h:0<=u:=by{linarith only[g]};have K:=Real.sum_le_exp_of_nonneg h 7;rw[exp_log (by positivity),show ∑ j∈range 7,u^j/(fc j:R)=1+u+u^2/2+u^3/6+u^4/24+u^5/120+u^6/720 by{simp[sum_range_succ,Nat.factorial]}] at K;have E:∀ k:ℕ,(63/10:R)^k*u^2<=u^(k+2):=λ k=>by{induction k with|zero=>simp|succ k ih=>exact (by{rw[pow_succ'];ring}:(63/10:R)^(k+1)*u^2=(63/10:R)*((63/10:R)^k*u^2)).trans_le ((mM (by linarith only[g]) ih (by positivity) h).trans_eq (by rw[show k+1+2=(k+2)+1 by ring,pow_succ'];ring))};have S:25+(55/10:R)*u+2*u^2<=x:=by{have:=E 1;have:=E 2;have:=E 3;have:=E 4;nlinarith only[K,g,‹(63/10:R)^1*u^2<=u^(1+2)›,‹(63/10:R)^2*u^2<=u^(2+2)›,‹(63/10:R)^3*u^2<=u^(3+2)›,‹(63/10:R)^4*u^2<=u^(4+2)›,show (63/10:R)*u<=u^2 by nlinarith only[g,h]]};have B:((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R)))<=(2*u+3)*(1+u):=mM zp (by linarith only[zg]) y (by positivity);nlinarith only[o,L,i,B,S,g]
lemma bN {N:ℕ} (B:10^25<=N):let x:=log N;(zB N:R)<=(1545/100000:R)*((48/210:R)*(N:R)*exp (-(11/10:R)*U x)):=by intro x;have p:=zN B;have i:=(zV B).2;have u:exp ((11/10:R)*U x)<=sqrt ((11/10:R)*x+2):=by{have w:exp ((1/2:R)*log ((11/10:R)*x+2))=sqrt ((11/10:R)*x+2):=by{have y:=zZ.mpr (by linarith:(0:R)<(11/10:R)*x+2);rw[show (1/2:R)*log ((11/10:R)*x+2)=log (sqrt ((11/10:R)*x+2)) by{rw[show log ((11/10:R)*x+2)=log (sqrt ((11/10:R)*x+2)*sqrt ((11/10:R)*x+2)) by rw[mul_self_sqrt (by linarith)],log_mul y.ne' y.ne'];ring},exp_log y]};exact w ▸ exp_le_exp.mpr (by dsimp[U];linarith [log_nonneg (by linarith:(1:R)<=(11/10:R)*x+2)])};have v:210*sqrt ((11/10:R)*x+2)<=(29664/1000:R)*x:=le_of_sq_le_sq (by{have h:57*x<=x*x:=by{nlinarith only[p]};rw[mul_pow,sq_sqrt (by linarith)];linarith only[p,h]}) (by positivity);have j:210*sqrt ((11/10:R)*x+2)/(40*48*x)<=1545/100000:=by{rw[dV (by positivity)];linarith only[v]};have s:=(z u (by positivity:0<=(N:R)/(40*x))).trans ((by{field_simp}:(N:R)/(40*x)*sqrt ((11/10:R)*x+2)=(210*sqrt ((11/10:R)*x+2)/(40*48*x))*((48/210:R)*(N:R))).trans_le (V j (by positivity)));have k:(exp (-(11/10:R)*U x))⁻¹=exp ((11/10:R)*U x):=by{rw[← exp_neg];ring_nf};rw[← mul_le_mul_iff_right₀ (zK ((11/10:R)*U x))];have e:(1545/100000:R)*((48/210:R)*(N:R)*exp (-(11/10:R)*U x))*exp ((11/10:R)*U x)=(1545/100000:R)*((48/210:R)*(N:R)):=by{rw[mul_assoc,mul_assoc,← k,mul_inv_cancel₀ (zK _).ne',mul_one]};linarith only[V i (zK ((11/10:R)*U x)).le,s,e]
lemma x_ {N:ℕ} (E:10^25<=N) {Q:FN} (hp:∀ q∈Q,q.Prime) (D:∀ q∈Q,11<=q) (F:∏ q∈Q,q<=N^4):exp (-(11/10:R)*U (log N))<=∏ q∈Q,(1-1/(q:R)):=by
 have G:=bd E hp D F;have c:exp (-(11/10:R)*∑ q∈Q,1/(q:R))=∏ q∈Q,exp (-(11/10:R)/(q:R)):=by rw[zF,exp_sum];refine prod_congr rfl (λ q _=>by ring_nf)
 calc exp (-(11/10:R)*U (log N))<=exp (-(11/10:R)*∑ q∈Q,1/(q:R)):=exp_le_exp.mpr (by nlinarith)
  _=∏ q∈Q,exp (-(11/10:R)/(q:R)):=c
  _<=∏ q∈Q,(1-1/(q:R)):=yo (λ _ _=>(zK _).le) (λ q hq=>b0 (D q hq))
lemma w1 {N:ℕ} (D:10^25<=N) {Q:FN} (hp:∀ q∈Q,q.Prime) (E:∀ q∈Q,11<=q) (F:∏ q∈Q,q<=N^4):1/((N:R)/10^10)<=∏ q∈Q,(1-1/(q:R)):=by
 have H:=zN D;have J:0<=log ((11/10:R)*log N+2):=log_nonneg (by linarith);have h2:=exp_le_exp.mpr (show -log ((11/10:R)*log N+2)<=-(11/10:R)*U (log N) by dsimp[U];linarith);rw[exp_neg,exp_log (by linarith)] at h2;have I:=yT D;have K:=yG D;have G:1/((N:R)/10^10)<=((11/10:R)*log N+2)⁻¹:=by rw[one_div,inv_le_inv₀ (by positivity) (by positivity)];linarith
 exact G.trans (h2.trans (x_ D hp E F))
lemma aI:∀ {N:ℕ} (_L:10^25<=N) {Q:FN} (_zy:∀ q∈Q,q.Prime) (_T:∀ q∈Q,11<=q) (_ze:∏ q∈Q,q<=N^4) (E:uj) (M:zA) {u:FN} (_zd:u⊆J N E M) (_zx:u.card<=zB N) (_zm:M≠f3->u=∅), (975/1000:R)*(∏ q∈Q,(1-1/(q:R)))*(((J N E M \ u).card:R))<=(((J N E M \ u).filter (λ y=>∀ q∈Q,¬ q∣y)).card:R):=λ {N} L {Q} zy T ze E M {u} zd zx zm=>by
 let p:=J N E M;let e:=p \ u;let x:=log N;let r:=floor (3*U x)+2;let m:=2*r;let F:=Q.powerset.filter (λ S=>S.card<=2*r-1);let w:R:=(Y M:R)/210*(N:R);let P:FN->ℕ:=λ S=>∏ q∈S,q;let v:R:=∏ q∈Q,(1-1/(q:R));let I:FN->R:=λ S=>((p.filter (λ y=>P S∣y)).card:R);let g0:=p.filter (λ y=>∀ q∈Q,¬ q∣y);let g1:=e.filter (λ y=>∀ q∈Q,¬ q∣y);have x7:=zN L;have H:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));have o:=x_ L zy T ze;have zj:(g0.card:R)<=(g1.card:R)+(u.card:R):=by{exact_mod_cast (C (λ y hy=>by{rcases l.mp hy with ⟨xr,xf⟩;by_cases x6:y∈u <;>[exact mem_union_right _ x6;exact mem_union_left _ (l.mpr ⟨a7.mpr ⟨xr,x6⟩,xf⟩)]})).trans (yJ _ _)};have z6:∑ S∈F,(-1:R)^S.card*I S<=(g0.card:R):=by{rw[show (g0.card:R)=∑ y∈p,(if ∀ q∈Q,¬ q∣y then (1:R) else 0) by{rw[Finset.sum_boole,yI]},show ∑ S∈F,(-1:R)^S.card*I S=∑ y∈p,∑ S∈F,(-1:R)^S.card*(if P S∣y then 1 else 0) by{rw[yE];exact a0 rfl (λ S _=>by{dsimp[I];rw[yI,cast_sum,zF];exact a0 rfl (λ y _=>by split_ifs <;> simp)})}];exact sL (λ y _=>bt Q zy y r (by dsimp[r];omega))};have ye:∀ S∈F,|I S-w/(P S:R)|<=48:=λ S W=>by{have hQ:=aq.mp (l.mp W).1;exact (ai N (P S) (prod_pos λ q hq=>zD (by norm_num) (T q (hQ hq))) (xZ (λ q hq=>zy q (hQ hq)) (λ q hq=>T q (hQ hq))) E M).trans (nR (ax M))};have z4:v-∑ S∈F,(-1:R)^S.card/(P S:R)<=2*(1/2:R)^m:=by{have z0:v=∑ S∈Q.powerset,(-1:R)^S.card/(P S:R):=by{rw[show v=∏ q∈Q,(1+(-1/(q:R))) by{refine prod_congr rfl (λ _ _=>by ring)},yi];exact a0 rfl (λ S _=>by{dsimp[P];rw[yZ,prod_const,xL]})};let B:=Q.powerset.filter (λ S=>m<=S.card);have y3:Q.powerset=F∪B:=by{ext S;simp only[aq,mU,l,F,B];exact ⟨λ h=>by{by_cases xt:S.card<=2*r-1 <;>[exact uq ⟨h,xt⟩;exact ur ⟨h,by omega⟩]},λ h=>h.elim (·.1) (·.1)⟩};have yw:Disjoint F B:=by{rw[X];intro S c h2;have:=(l.mp c).2;have:=(l.mp h2).2;omega};rw[z0,y3,Finset.sum_union yw,add_sub_cancel_left];have tg:∑ S∈B,(-1:R)^S.card/(P S:R)<=∑ S∈B,∏ q∈S,1/(q:R):=(sL λ S _=>le_abs_self _).trans_eq (a0 rfl λ S _=>by{dsimp[P];rw[abs_div,abs_pow,abs_neg,abs_one,one_pow,xL,abs_of_nonneg (aB λ _ _=>cN _),yZ,Finset.prod_const_one]});have tf:∑ S∈B,∏ q∈S,1/(q:R)<=∑ j∈Ico m (Q.card+1),∑ S∈(pC Q) j,∏ q∈S,1/(q:R):=(zY (λ S W=>by{let ⟨hP,w0⟩:=l.mp W;rw[aq] at hP;exact ab.mpr ⟨S.card,mem_Ico.mpr ⟨w0,Nat.lt_succ_of_le (C hP)⟩,mP.mpr ⟨hP,rfl⟩⟩}) λ _ _ _=>by positivity).trans_eq (sum_biUnion λ i _ j _ yp=>by{change Disjoint (pC Q i) (pC Q j);rw[X];intro S c h2;exact yp ((mP.mp c).2.symm.trans (mP.mp h2).2)});have jx:∑ j∈Ico m (Q.card+1),∑ S∈(pC Q) j,∏ q∈S,1/(q:R)<=∑ j∈Ico m (Q.card+1),(U x)^j/(fc j:R):=sL λ j _=>(aD Q (λ q=>1/(q:R)) (λ _ _=>by positivity) j).trans (dR (pL (wE λ _ _=>by positivity) (bd L zy T ze) j) (cN _));have te:∑ j∈Ico m (Q.card+1),(U x)^j/(fc j:R)<=∑ j∈Ico m (Q.card+1),(1/2:R)^m*(1/6:R)^(j-m):=sL λ j hj=>by{let d:=j-m;rw[(Nat.add_sub_cancel' (mem_Ico.mp hj).1).symm,Nat.add_sub_cancel_left];have tZ:U x<=(m:R)/6:=by{have:=lt_floor_add_one (3*U x);have:(r:R)=((floor (3*U x):ℕ):R)+2:=by{dsimp[r];push_cast;ring};have:(m:R)=2*(r:R):=by{dsimp[m];push_cast;ring};linarith};have zb:=nP (by{dsimp[m,r];omega}:0< m);have y6:(U x)^m/(fc m:R)<=(1/2:R)^m:=(xY H (by dsimp[m,r];omega)).trans (pL (by positivity) (by have:=Real.exp_one_lt_three;rw[dV zb];nlinarith) m);have y7:(U x)^d/((m:R)^d)<=(1/6:R)^d:=by{rw[← div_pow];exact pL (xJ H zb.le) ((dV zb).mpr (by linarith)) d};exact (dL (zi H _) (by positivity) (by exact_mod_cast bj (m:=m) (d:=d):(m^d*fc m:R)<=((fc (m+d)):R))).trans ((by{rw[pow_add];field_simp}:((U x)^m/(fc m:R))*((U x)^d/(m:R)^d)=(U x)^(m+d)/((m:R)^d*(fc m:R))) ▸ mM y6 y7 (xJ (zi H d) (zi zb.le d)) (zi (by norm_num) m))};have yu:∀ K:ℕ,∑ d∈range K,(1/6:R)^d<=2-2*(1/6:R)^K:=λ K=>by{induction K with|zero=>simp|succ k ihk=>{rw[sum_range_succ,pow_succ];linarith only[ihk,zi (by norm_num:(0:R)<=1/6) k]}};have yk:∑ j∈Ico m (Q.card+1),(1/6:R)^(j-m)<=2:=by{rw[show ∑ j∈Ico m (Q.card+1),(1/6:R)^(j-m)=∑ d∈range (Q.card+1-m),(1/6:R)^d from sum_bij (λ j _=>j-m) (λ j hj=>by{simp only[mem_Ico] at hj;exact ae.mpr (by omega)}) (λ j₁ hj₁ j₂ hj₂ _=>by{simp only[mem_Ico] at hj₁ hj₂;omega}) (λ d hd=>by{simp only[ae] at hd;exact ⟨m+d,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩}) (λ _ _=>rfl)];linarith only[yu (Q.card+1-m),zi (by norm_num:(0:R)<=1/6) (Q.card+1-m)]};exact tg.trans (tf.trans (jx.trans (te.trans (by rw[← zF];nlinarith [zi (by norm_num:(0:R)<=1/2) m]))))};have D:∑ _S∈F,(48:R)<=48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1):=by{let s:=(18/10:R)*x;have zq:F=(range m).biUnion (λ j=>(pC Q) j):=by{dsimp[F];ext S;simp only[l,aq,ab,ae,mP];exact ⟨λ ⟨hP,w4⟩=>⟨S.card,by omega,hP,rfl⟩,λ ⟨j,hj,hP,hj2⟩=>⟨hP,by{rw[hj2];omega}⟩⟩};rw[am,nsmul_eq_mul,zq,yF (λ i _ j _ yp=>by{change Disjoint (pC Q i) (pC Q j);rw[X];intro S c h2;exact yp ((mP.mp c).2.symm.trans (mP.mp h2).2)})];simp only[xV];have zr:((m-1:ℕ):R)<=s:=by{have yr:=xz (by linarith:0<=x);have:=xQ x7;have:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by dsimp[m,r];omega)];norm_num};dsimp[r,m,s] at yr ⊢;linarith};have zg:∀ j∈range m,(Q.card.choose j:R)<=(exp 1*s/((m-1:ℕ):R))^(m-1):=λ j hj=>by{have:=ae.mp hj;have ya:0<s:=by{dsimp[s];linarith};exact (aZ (c0 L T ze) j).trans ((wF ya (by dsimp[m,r] at *;omega) zr).trans (xY ya.le (by dsimp[m,r];omega)))};rw[show ((∑ x∈range m,Q.card.choose x:ℕ):R)*48=48*∑ j∈range m,(Q.card.choose j:R) by{push_cast;ring}];exact (z (sL zg) (by norm_num)).trans_eq (by rw[am,card_range,nsmul_eq_mul];ring)};have z5:w*∑ S∈F,(-1:R)^S.card/(P S:R)-∑ _S∈F,(48:R)<=(g0.card:R):=by{have yx:=sL λ S W=>((by ring:w*((-1:R)^S.card/(P S:R))-(-1:R)^S.card*I S=(-1:R)^S.card*(w/(P S:R)-I S)).trans_le (le_abs_self _)).trans ((by{rw[abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_sub_comm]}:|(-1:R)^S.card*(w/(P S:R)-I S)|=|I S-w/(P S:R)|).trans_le (ye S W));rw[zU,← zF] at yx;linarith [z6]};have g:(1/210:R)*(N:R)<=w:=by{have:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};dsimp[w];gcongr};have G:(p.card:R)<=w+48:=by{have:=(yB.mp (xF N E M)).2;dsimp[w,p] at *;linarith only[this]};have f:(e.card:R)+(u.card:R)=(p.card:R):=by{exact_mod_cast (by{rw[cS zd];exact sub_add_cancel (C zd)}:(p \ u).card+u.card=p.card)};let t:R:=exp (-(11/10:R)*U x);have z2:=zK (-(11/10:R)*U x);have z9:=zD z2 o;have za:v<=1:=Finset.prod_le_one (λ q hq=>by{have:=T q hq;have z1:=nP (by omega:0<q);rw[yA,div_le_one z1];exact_mod_cast (by omega:1<=q)}) (λ q _=>by linarith [af (by norm_num:(0:R)<=1) (cN q)]);have Z:(48:R)<=(1/100000:R)*(w*v):=by{have zh:=(by{field_simp}:(1/210:R)*10^10=(1/210:R)*(N:R)*(1/((N:R)/10^10))).trans_le (mM g (w1 L zy T ze) (by positivity) (by positivity));linarith only[zh,show (48:R)<=(1/100000:R)*((1/210:R)*10^10) by norm_num]};have b:w*(v-(741/100000:R)*t)-(2/1000:R)*((1/210:R)*(N:R)*t)-(u.card:R)<=(g1.card:R):=by{have A:=br x x7;dsimp[r,m,x] at A;have c:=z (by linarith [z4,A]:v-(741/100000:R)*t<=∑ S∈F,(-1:R)^S.card/(P S:R)) (by positivity:0<=w);have Fb:=bu L;have h3:∑ _S∈F,(48:R)<=(2/1000:R)*((1/210:R)*(N:R)*t):=by{dsimp[x,r,m] at Fb;exact D.trans Fb};linarith only[c,h3,z5,zj]};have yz:(u.card:R)<=(1545/100000:R)*(w*t):=by{by_cases xl:M=f3 <;>[{subst xl;have yy:(Y f3:R)=48:=by{norm_num[Y]};have hw:=bN L;have xh:w=(48/210:R)*(N:R):=by{dsimp[w];rw[yy]};dsimp[x,t] at hw ⊢;rw[← xh] at hw;exact (nR zx).trans hw};{rw[zm xl,card_empty,cast_zero];positivity}]};have h0:(e.card:R)<=w+48-(u.card:R):=by{linarith only[G,f]};have xa:(u.card:R)-(975/1000:R)*v*(u.card:R)<=(u.card:R):=by{have:0<=(975/1000:R)*v*(u.card:R):=by{positivity};linarith only[this]};have x3:=z o (by positivity:0<=w);have x1:=mM g o z2.le (by positivity);have y0:=z h0 (by positivity:0<=(975/1000:R)*v);exact (by{nlinarith only[y0,xa,z9,za,Z,yz,x3,x1]}:(975/1000:R)*v*(e.card:R)<=w*(v-(741/100000:R)*t)-(2/1000:R)*((1/210:R)*(N:R)*t)-(u.card:R)).trans b
def W (q:ℕ):R:=(1-1/(q:R))⁻¹^16-1
def ah (x:ℕ):R:=∏ q∈pF (x),(1-1/(q:R))⁻¹^16
lemma a9 {q:ℕ} (hq:2<=q):0<=W q:=by dsimp[W];have y:(0:R)<q:=(by exact_mod_cast (by omega:0<q));have h1:1-1/(q:R)<=1:=(by linarith [af (by norm_num:(0:R)<=1) y.le]);have D:0<1-1/(q:R):=by{have:(2:R)<=q:=(by exact_mod_cast hq);rw[sub_pos,div_lt_one y];linarith};have w:1<=(1-1/(q:R))⁻¹:=(one_le_inv₀ D).mpr h1;linarith [one_le_pow₀ w (n:=16)]
lemma bv {q:ℕ} (hq:11<=q):W q<=4:=by dsimp[W];have y:(11:R)<=q:=(by exact_mod_cast hq);have v:(0:R)<q:=(by linarith);have D:(10/11:R)<=1-1/(q:R):=(by have:1/(q:R)<=1/11:=b5 (by norm_num) y;linarith);have w:(1-1/(q:R))⁻¹<=11/10:=(by rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith);have u:=pL (inv_nonneg.mpr (by linarith)) w 16;linarith [show (11/10:R)^16<=5 by norm_num]
lemma bC {q:ℕ} (hq:23<=q):W q<=3/2:=by dsimp[W];have y:(23:R)<=q:=(by exact_mod_cast hq);have D:(22/23:R)<=1-1/(q:R):=(by have:1/(q:R)<=1/23:=b5 (by norm_num) y;linarith);have w:(1-1/(q:R))⁻¹<=23/22:=(by rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith);have v:=pL (inv_nonneg.mpr (by linarith)) w 16;linarith [show (23/22:R)^16<=5/2 by norm_num]
lemma aJ {q:ℕ} (hq:101<=q):W q<=20/(q:R):=by
 dsimp[W];have r:(101:R)<=q:=(by exact_mod_cast hq);have y:(0:R)<q:=(by linarith);have t:=one_add_mul_le_pow (a:=-(1/(q:R)))
  (by have:1/(q:R)<=1:=by rw[div_le_one y];linarith
      linarith) 16
 have w:1-16*(1/(q:R))<=(1-1/(q:R))^16:=by{push_cast at t;have D:(1:R)+(16:R)*-(1/(q:R))=1-16*(1/(q:R)):=(by ring);have E:(1:R)+-(1/(q:R))=1-1/(q:R):=(by ring);rwa[D,E] at t};have j:(85/101:R)<=1-16*(1/(q:R)):=(by have:1/(q:R)<=1/101:=b5 (by norm_num) r;linarith);have v:(85/101:R)<=(1-1/(q:R))^16:=j.trans w;have u:(1-1/(q:R))⁻¹^16-1=(1-(1-1/(q:R))^16)/(1-1/(q:R))^16:=by{have s:0<(1-1/(q:R))^16:=(by linarith);rw[sub_div,div_self s.ne',inv_pow,inv_eq_one_div]};rw[u,dV (by linarith)];have p:1-(1-1/(q:R))^16<=16/(q:R):=by{have k:16*(1/(q:R))=16/(q:R):=(by ring);linarith only[w,k]};have o:16/(q:R)<=20/(q:R)*(85/101:R):=(by rw[show 20/(q:R)*(85/101:R)=(20*(85/101:R))/(q:R) by ring];exact dR (by norm_num) y.le);exact p.trans (o.trans (z v (by positivity)))
abbrev P1:FN:={11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
def zT:uk (ℕ × ℕ):=[(97,1002),(89,1003),(83,1003),(79,1003),(73,1004),(71,1004),(67,1005),(61,1005),(59,1006),(53,1007),(47,1009),(43,1011),(41,1012),(37,1015),(31,1023),(29,1026),(23,1046),(19,1073),(17,1097),(13,1200),(11,1327)]
def f4:PLift (zT.all (λ p=>decide (2<=p.1/\1000<=p.2/\p.1^16*1000<=(1000+p.1*(p.2-1000))*(p.1-1)^16))=true):=⟨by decide +kernel⟩
lemma wU:zT.all (λ p=>decide (2<=p.1/\1000<=p.2/\p.1^16*1000<=(1000+p.1*(p.2-1000))*(p.1-1)^16))=true:=f4.down
def f2:PLift ((zT.map Prod.fst).Nodup):=⟨by decide +kernel⟩
lemma wV:(zT.map Prod.fst).Nodup:=f2.down
def f1:PLift (P1=(zT.map Prod.fst).toFinset):=⟨by decide +kernel⟩
lemma wW:P1=(zT.map Prod.fst).toFinset:=f1.down
def f0:PLift ((zT.map Prod.snd).prod*100<=225*1000^zT.length):=⟨by decide +kernel⟩
lemma wX:(zT.map Prod.snd).prod*100<=225*1000^zT.length:=f0.down
lemma wY {q u:ℕ} (hq:2<=q) (hu:1000<=u) (h:q^16*1000<=(1000+q*(u-1000))*(q-1)^16):1+W q/(q:R)<=(u:R)/1000:=by
 have E:(0:R)<q:=nP (by omega);have F:(0:R)<(q:R)-1:=by have:(2:R)<=q:=nR hq;linarith
 have r:1-1/(q:R)=((q:R)-1)/(q:R):=by{field_simp};dsimp[W];rw[r,inv_div,div_pow,show 1+((q:R)^16/((q:R)-1)^16-1)/(q:R)=1+((q:R)^16-((q:R)-1)^16)/((q:R)*((q:R)-1)^16) by field_simp,← yA];have G:((q:R)^16*1000)<=(1000+(q:R)*((u:R)-1000))*((q:R)-1)^16:=by{have D:((q^16*1000:ℕ):R)<=(((1000+q*(u-1000))*(q-1)^16:ℕ):R):=nR h;push_cast[Nat.cast_sub (by omega:1<=q),Nat.cast_sub hu] at D;exact D};have o:(u:R)/1000-(1+((q:R)^16-((q:R)-1)^16)/((q:R)*((q:R)-1)^16))=((1000+(q:R)*((u:R)-1000))*((q:R)-1)^16-(q:R)^16*1000)/(1000*((q:R)*((q:R)-1)^16)):=by field_simp;ring
 rw[o];exact af (by linarith) (by positivity)
lemma wZ (L:uk (ℕ × ℕ)) (ha:∀ p∈L,0<=1+W p.1/(p.1:R)/\1+W p.1/(p.1:R)<=(p.2:R)/1000):(L.map (λ p=>1+W p.1/(p.1:R))).prod<=(L.map (λ p=>(p.2:R)/1000)).prod:=by
 induction L with
|nil=>simp
|cons p L ih=>{have hp:=ha p (List.mem_cons_self);simp only[List.map_cons,List.prod_cons];exact mM hp.2 (ih (λ q hq=>ha q (List.mem_cons_of_mem _ hq))) (List.prod_nonneg (λ x D=>by rcases List.mem_map.mp D with ⟨q,hq,rfl⟩;exact (ha q (List.mem_cons_of_mem _ hq)).1)) (by positivity)}
lemma wa (L:uk (ℕ × ℕ)):(L.map (λ p=>(p.2:R)/1000)).prod=((L.map Prod.snd).prod:R)/1000^L.length:=by
 induction L with
|nil=>simp
|cons p L ih=>simp only[List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,pow_succ'];rw[ih];ring
lemma bO:∏ q∈P1,(1+W q/(q:R))<=(225/100:R):=by rw[wW,List.prod_toFinset _ wV,List.map_map];have ha:∀ p∈zT,0<=1+W p.1/(p.1:R)/\1+W p.1/(p.1:R)<=(p.2:R)/1000:=λ p hp=>by{have D:=List.all_eq_true.mp wU p hp;simp only[decide_eq_true_eq] at D;exact ⟨by linarith [a9 D.1,af (a9 D.1) (cN p.1)],wY D.1 D.2.1 D.2.2⟩};have F:((zT.map Prod.snd).prod:R)*100<=225*1000^zT.length:=by{exact_mod_cast wX};have E:(0:R)<1000^zT.length:=by{positivity};exact (wZ zT ha).trans ((wa zT) ▸ (dV E).mpr (by linarith [show (225/100:R)*1000^zT.length*100=225*1000^zT.length by ring]))
lemma bm (K:ℕ):∑ k∈Icc 50 K,(1:R)/((2*k+1:ℕ):R)^2<=1/198:=by
 by_cases hK:K<50;{have y:Icc 50 K=∅:=Icc_eq_empty (by omega);rw[y,sum_empty];norm_num};have u:∀ n:ℕ,∑ k∈Icc 50 (49+n),(1:R)/((2*k+1:ℕ):R)^2 <=
  1/198-1/((4*(49+n)+2:ℕ):R):=by
  intro n;induction n with
 |zero =>{have y:Icc 50 (49+0)=∅:=Icc_eq_empty (by omega);rw[y,sum_empty];norm_num}
 |succ m ihm =>
   have w:Icc 50 (49+(m+1))=insert (49+(m+1)) (Icc 50 (49+m)):=(by ext k;simp only[ag,mI];omega);have s:(49+(m+1))∉Icc 50 (49+m):=(by simp only[ag];omega);rw[w,sum_insert s];have v:(1:R)/((2*(49+(m+1))+1:ℕ):R)^2 <=
    1/((4*(49+m)+2:ℕ):R)-1/((4*(49+(m+1))+2:ℕ):R):=by
    have p:(0:R)<((4*(49+m)+2:ℕ):R):=(by positivity);have r:(0:R)<((4*(49+(m+1))+2:ℕ):R):=(by positivity);have hc:(0:R)<((2*(49+(m+1))+1:ℕ):R)^2:=(by positivity);rw[div_sub_div _ _ p.ne' r.ne',yK hc (zS p r)];push_cast;nlinarith only
   linarith only[ihm,v]
 rcases Nat.exists_eq_add_of_le (by omega:49<=K) with ⟨n,rfl⟩;have h1:=u n;have t:(0:R)<=1/((4*(49+n)+2:ℕ):R):=(by positivity);linarith only[h1,t]
lemma aK (K:ℕ):∑ k∈Icc 50 K,(1:R)/(((2*k+1:ℕ):R)*sqrt ((2*k+1:ℕ):R))<=1/9:=by
 by_cases hK:K<50 <;>[{rw[Icc_eq_empty (by omega),sum_empty];norm_num};skip];have t:∀ n:ℕ,∑ k∈Icc 50 (49+n),(1:R)/(((2*k+1:ℕ):R)*sqrt ((2*k+1:ℕ):R))<=1/sqrt 99-1/sqrt ((2*(49+n)+1:ℕ):R):=λ n=>by
  induction n with
 |zero=>{rw[Icc_eq_empty (by omega),sum_empty];norm_num}
 |succ m ihm=>{rw[show Icc 50 (49+(m+1))=insert (49+(m+1)) (Icc 50 (49+m)) by{ext k;simp only[ag,mI];omega},sum_insert (by simp only[ag];omega)];let a:=sqrt ((2*(49+m)+1:ℕ):R);let b:=sqrt ((2*(49+(m+1))+1:ℕ):R);have g:=zZ.mpr (by positivity:(0:R)<(2*(49+m)+1:ℕ));have h:=zZ.mpr (by positivity:(0:R)<(2*(49+(m+1))+1:ℕ));have i:b^2=((2*(49+(m+1))+1:ℕ):R):=sq_sqrt (by positivity);have f:a<=b:=sqrt_le_sqrt (by push_cast;linarith);have w:a<=b^2*(b-a):=le_of_mul_le_mul_right ((by nlinarith only[g,h,f]:a*(b+a)<=2*b^2).trans_eq ((by ring:(b^2*(b-a))*(b+a)=b^2*(b^2-a^2)).trans (by rw[i,sq_sqrt (by positivity)];push_cast;ring)).symm) (by linarith only[g,h]);have u:(1:R)/(((2*(49+(m+1))+1:ℕ):R)*b)<=1/a-1/b:=by{rw[← i,div_sub_div _ _ g.ne' h.ne',yK (by positivity) (zS g h)];nlinarith only[w,g,h]};linarith only[ihm,u]}
 rcases Nat.exists_eq_add_of_le (by omega:49<=K) with ⟨n,rfl⟩;linarith only[t n,b5 (by norm_num:(0:R)<9) (le_sqrt_of_sq_le (by norm_num:(9:R)^2<=99)),(by positivity:(0:R)<=1/sqrt ((2*(49+n)+1:ℕ):R))]
lemma bk {q:ℕ} (hq:q.Prime) (D:11<=q):q<=97\/101<=q:=by by_contra h;push Not at h;have F:q<=100:=(by omega);have E:97<q:=h.1;interval_cases q <;> norm_num at hq
lemma aP {q:ℕ} (w:q.Prime) (u:11<=q) (v:q<=97):q∈P1:=by
 have h2:q%2≠0:=λ h=>by{have:=(pq prime_two w).mp (dvd_of_mod_eq_zero h);omega};have h3:q%3≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have D:q%5≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have E:q%7≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have y:∀ x∈Icc 11 97,x%2≠0->x%3≠0->x%5≠0->x%7≠0 ->
  x∈P1:=by
  decide +kernel
 exact y q (ag.mpr ⟨u,v⟩) h2 h3 D E
lemma av {q:ℕ} (hq:q.Prime) (w:101<=q):2*((q-1)/2)+1=q/\50<=(q-1)/2:=by have y:q≠2:=(by omega);rcases hq.odd_of_ne_two y with ⟨k,hk⟩;omega
lemma b4 (u:FN) (N:ℕ) (y:∀ q∈u,q.Prime/\101<=q/\q<=N) (f:ℕ->R) (j:∀ k,0<=f k):∑ q∈u,f q<=∑ k∈Icc 50 N,f (2*k+1):=by let p:=u.image (λ q=>(q-1)/2);have r:p⊆Icc 50 N:=by{intro k hk;rcases aH.mp hk with ⟨q,e,rfl⟩;rcases y q e with ⟨hp,g,D⟩;have o:=(av hp g).2;exact ag.mpr ⟨o,by omega⟩};have h:Set.InjOn (λ q=>(q-1)/2) u:=(by intro s v t w i;have h1:=(av (y s v).1 (y s v).2.1).1;have h2:=(av (y t w).1 (y t w).2.1).1;dsimp at i;omega);have i:∑ q∈u,f q=∑ k∈p,f (2*k+1):=(by rw[Finset.sum_image (λ s v t w he=>h v w he)];refine a0 rfl (λ q e=>?_);rw[(av (y q e).1 (y q e).2.1).1]);rw[i];exact zY r (λ k _ _=>j _)
lemma w2 (N:ℕ) (g:ℕ->R) (D:∀ q,0<=g q) (E:∀ q,101<=q->0<g q):∏ q∈((Icc 11 N).filter um).filter (101<=·),(1+W q/g q)<=exp (20*∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*g (2*k+1))):=by let y:=((Icc 11 N).filter um).filter (101<=·);have h1:∏ q∈y,(1+W q/g q)<=exp (20*∑ q∈y,1/((q:R)*g q)):=(yo (λ q hq=>by have:=(l.mp hq).2;linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (D q)]) (λ q hq=>(by{have w:=(l.mp hq).2;have:W q/g q<=20/((q:R)*g q):=by{rw[← div_div];exact dR (aJ w) (E q w).le};linarith [yD (20/((q:R)*g q))]}:1+W q/g q<=exp (20/((q:R)*g q))))).trans_eq (by rw[← exp_sum];congr 1;rw[zF];exact a0 rfl λ q _=>by ring);have t:∑ q∈y,1/((q:R)*g q)<=∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*g (2*k+1)):=b4 y N (λ q hq=>let ⟨hP,w⟩:=l.mp hq;let ⟨c,j⟩:=l.mp hP;⟨j,w,(ag.mp c).2⟩) (λ k=>1/((k:R)*g k)) (λ k=>xJ zero_le_one (zR (cN k) (D k)));exact h1.trans (exp_le_exp.mpr (by linarith))
lemma w6 {s t:FN} {f:ℕ->R} {B:R} (sJ:s⊆t) (E:∀ q∈s,0<=f q) (F:∀ q∈s,f q<=B) {K:ℕ} (G:t.card<=K) (D:1<=B):∏ q∈s,f q<=B^K:=
 ((yo E F).trans_eq (prod_const _)).trans ((pow_le_pow_right₀ D (C sJ)).trans (pow_le_pow_right₀ D G))
lemma bP (N:ℕ):∏ q∈(Icc 11 N).filter um,(1+W q/(q:R))<=(250/100:R):=by
 let P:=(Icc 11 N).filter um;let v:=P.filter (·<=97);let y:=P.filter (101<=·);let f:=λ q:ℕ=>1+W q/(q:R);have e:P=v∪y:=by ext q;simp only[mU,l,P,v,y,ag];exact ⟨λ ⟨A,c⟩=>(bk c A.1).imp (λ B=>⟨⟨A,c⟩,B⟩) (λ w=>⟨⟨A,c⟩,w⟩),by rintro (⟨h,_⟩|⟨h,_⟩)<;> exact h⟩
 have b:Disjoint v y:=by rw[X];intro q h1 h2;have:=(l.mp h1).2;have:=(l.mp h2).2;omega
 change ∏ q∈P,f q<=(250/100:R);rw[e,prod_union b];have j:∏ q∈v,f q<=(225/100:R):=by{have D:v⊆P1:=λ q u=>let ⟨hP,B⟩:=l.mp u;let ⟨A,c⟩:=l.mp hP;aP c (ag.mp A).1 B;exact (prod_le_prod_of_subset_of_one_le D (λ q u=>by have o:2<=q:=by{have:=D u;simp only[mI,mem_singleton] at this;omega};linarith [a9 o,af (a9 o) (cN q)]) (λ q u _=>by have o:2<=q:=by{simp only[mI,mem_singleton] at u;omega};linarith [af (a9 o) (cN q)])).trans bO};have g:∏ q∈y,f q<=(111/100:R):=by{have hb:exp (20*(1/198:R))<=111/100:=by{have E:exp (5/99:R)<=99/94:=(by rw[exp_neg,inv_inv]:exp (5/99:R)=(exp (-(5/99:R)))⁻¹) ▸ (yO (by norm_num) (by linarith [yD (-(5/99:R))]:(94/99:R)<=exp (-(5/99:R)))).trans (by norm_num);rw[show (20:R)*(1/198:R)=5/99+5/99 by norm_num,exp_add];nlinarith [zK (5/99:R)]};exact (w2 N (λ q=>(q:R)) cN (λ q hq=>by positivity)).trans ((exp_le_exp.mpr (by linarith [show ∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*(2*k+1:ℕ):R)<=1/198 by simpa only[← sq] using bm N])).trans hb)};exact (mM j g (aB (λ q u=>by have w:=(l.mp u).2;linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (cN q)])) (by norm_num)).trans (by norm_num)
lemma bQ (N:ℕ):∏ q∈(Icc 11 N).filter um,(1+W q/sqrt (q:R))<=(10^5:R):=by let P:=(Icc 11 N).filter um;let u:=P.filter (·<=19);let v:=P.filter (λ q=>23<=q/\q<=97);let y:=P.filter (101<=·);let D:FN:={11,13,17,19};let E:FN:={23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};let f:=λ q:ℕ=>1+W q/sqrt (q:R);have A:P=u∪(v∪y):=by{ext q;simp only[mU,l,P,u,v,y,ag];refine ⟨λ ⟨c,j⟩=>?_,by rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩)<;> exact h⟩;rcases le_or_gt q 19 with B|_ <;>[exact uq ⟨⟨c,j⟩,B⟩;{rcases bk j c.1 with T|s <;>[{have o:23<=q:=by{by_contra I;have:q<=22:=by{omega};interval_cases q <;> norm_num at j};exact ur (uq ⟨⟨c,j⟩,o,T⟩)};exact ur (ur ⟨⟨c,j⟩,s⟩)]}]};have z8:Disjoint u (v∪y):=by{rw[X];intro q h1 h2;have:=(l.mp h1).2;rcases mU.mp h2 with zg|zf <;>[{have:=(l.mp zg).2.1;omega};{have:=(l.mp zf).2;omega}]};have Y:Disjoint v y:=by{rw[X];intro q h1 h2;have:=(l.mp h1).2.2;have:=(l.mp h2).2;omega};change ∏ q∈P,f q<=(10^5:R);rw[A,prod_union z8,prod_union Y];have w:∀ q,11<=q->0<=f q:=λ q t=>by{linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (sqrt_nonneg q)]};have S:∏ q∈u,f q<=30:=(w6 (λ q t=>by{rcases l.mp t with ⟨F,B⟩;rcases l.mp F with ⟨c,j⟩;have J:=(ag.mp c).1;exact (by decide:∀ x∈Icc 11 19,x%2≠0->x%3≠0->x∈D) q (ag.mpr ⟨J,B⟩) (λ h=>by{have:=(pq prime_two j).mp (dvd_of_mod_eq_zero h);omega}) (λ h=>by{have:=(pq (by norm_num:um 3) j).mp (dvd_of_mod_eq_zero h);omega})}:u⊆D) (λ q t=>w q (ag.mp (l.mp (l.mp t).1).1).1) (λ q t=>(by{have U:11<=q:=(ag.mp (l.mp (l.mp t).1).1).1;have G:(3:R)<=sqrt (q:R):=le_sqrt_of_sq_le (by exact_mod_cast (by omega:3^2<=q));linarith only[dR (bv U) (sqrt_nonneg q),dL (by norm_num:(0:R)<=4) (by norm_num) G]}:f q<=(7/3:R))) (by decide:D.card<=4) (by norm_num)).trans (by norm_num);have Q:∏ q∈v,f q<=250:=(w6 (λ q t=>by{rcases l.mp t with ⟨F,o,T⟩;have H:=aP (l.mp F).2 (by omega) T;simp only[E,mI,mem_singleton] at H ⊢;rcases H with rfl|rfl|rfl|rfl|K <;> [omega;omega;omega;omega;exact K]}:v⊆E) (λ q t=>w q (by have:=(l.mp t).2.1;omega)) (λ q t=>(by{have o:23<=q:=(l.mp t).2.1;have G:(4:R)<=sqrt (q:R):=le_sqrt_of_sq_le (by exact_mod_cast (by omega:4^2<=q));linarith only[dR (bC o) (sqrt_nonneg q),dL (by norm_num:(0:R)<=3/2) (by norm_num) G]}:f q<=(11/8:R))) (by decide:E.card<=17) (by norm_num)).trans (by norm_num);have Z:∏ q∈y,f q<=10:=by{have L:exp (20*(1/9:R))<=10:=by{have zd:exp 2<=(2.72:R)^2:=by{have I:=exp_one_lt_d9;rw[show (2:R)=((2:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (zK 1).le (by linarith only[I]) 2};have zc:exp (1/4:R)<=4/3:=(by rw[exp_neg,inv_inv]:exp (1/4:R)=(exp (-(1/4:R)))⁻¹) ▸ (yO (by norm_num) (by linarith [yD (-(1/4:R))]:(3/4:R)<=exp (-(1/4:R)))).trans (by norm_num);linarith only[exp_le_exp.mpr (by norm_num:(20:R)*(1/9)<=2+1/4),show exp (2+1/4:R)=exp 2*exp (1/4:R) from exp_add _ _,mM zd zc (zK _).le (by positivity)]};exact (w2 N (λ q=>sqrt (q:R)) (λ q=>sqrt_nonneg q) (λ q hq=>zZ.mpr (by positivity))).trans ((exp_le_exp.mpr (by linarith [aK N])).trans L)};have e:0<=∏ q∈y,f q:=aB (λ q t=>w q (by have:=(l.mp t).2;omega));exact (mM S (mM Q Z e (by norm_num)) (zR (aB (λ q t=>w q (by have:=(l.mp t).2.1;omega))) e) (by norm_num)).trans (by norm_num)
lemma bM (x:ℕ):0<=ah x:=by dsimp[ah];refine aB (λ q hq=>?_);have y:q.Prime:=pM (l.mp hq).1;have w:2<=q:=y.two_le;linarith [a9 w,show (1-1/(q:R))⁻¹^16=1+W q by dsimp[W];ring]
lemma bw (S:FN):sqrt ((∏ q∈S,q:ℕ):R)=∏ q∈S,sqrt (q:R):=by
 induction S using induction_on with
|empty=>simp
|insert a S ha ih =>{rw[prod_insert ha,prod_insert ha,Nat.cast_mul,Real.sqrt_mul (cN a),ih]}
lemma bn {N:ℕ} (P:10^25<=N) (D:uj) (M:zA):∑ x∈J N D M,ah x<=(251/100:R)*((Y M:R)/210*(N:R)):=by
 let v:=(Icc 11 N).filter um;let r:=J N D M;let y:R:=(Y M:R)/210*(N:R);have j:∀ x∈r,ah x=∑ S∈v.powerset,if (∏ q∈S,q)∣x then ∏ q∈S,W q else 0:=λ x I=>by{have w:=ag.mp (aC.mp I).1;let c:=pF x;have G:c⊆v:=λ q o=>let ⟨A,ze⟩:=l.mp o;l.mpr ⟨ag.mpr ⟨ze,(le_of_dvd (by omega) (dvd_of_mem_primeFactors A)).trans w.2⟩,pM A⟩;have h1:ah x=∑ S∈c.powerset,∏ q∈S,W q:=by{dsimp[ah];rw[show ∏ q∈c,(1-1/(q:R))⁻¹^16=∏ q∈c,(1+W q) from prod_congr rfl (λ q _=>by{dsimp[W];ring}),yi]};have u:∀ S∈v.powerset,(S∈c.powerset<->(∏ q∈S,q)∣x):=λ S E=>by{have h:∀ q∈S,q.Prime:=λ q o=>(l.mp (aq.mp E o)).2;rw[aq,ar h];exact ⟨λ Z q o=>dvd_of_mem_primeFactors (l.mp (Z o)).1,λ H q o=>l.mpr ⟨mem_primeFactors.mpr ⟨h q o,H q o,by omega⟩,(ag.mp (l.mp (aq.mp E o)).1).1⟩⟩};have i:∑ S∈c.powerset,∏ q∈S,W q=∑ S∈v.powerset.filter (λ S=>(∏ q∈S,q)∣x),∏ q∈S,W q:=a0 (by ext S;simp only[l];exact ⟨λ Z=>let s:=aq.mpr ((aq.mp Z).trans G);⟨s,(u S s).mp Z⟩,λ ⟨s,H⟩=>(u S s).mpr H⟩) (λ _ _=>rfl);rw[h1,i,sum_filter]};have z4:∑ x∈r,ah x=∑ S∈v.powerset,(∏ q∈S,W q)*((r.filter (λ x=>(∏ q∈S,q)∣x)).card:R):=by{rw[a0 rfl j,yE];exact a0 rfl (λ S _=>by{rw[yI,cast_sum,zF];exact a0 rfl (λ x _=>by split_ifs <;> ring)})};have g:∀ S∈v.powerset,(∏ q∈S,W q)*((r.filter (λ x=>(∏ q∈S,q)∣x)).card:R)<=y*(∏ q∈S,(W q/(q:R)))+48*sqrt (N:R)*(∏ q∈S,(W q/sqrt (q:R))):=λ S E=>by
  have s:=aq.mp E;have h:∀ q∈S,q.Prime:=λ q o=>(l.mp (s o)).2;have F:∀ q∈S,11<=q:=λ q o=>(ag.mp (l.mp (s o)).1).1;have z5:0<=∏ q∈S,W q:=aB (λ q o=>a9 (by have:=F q o;omega));let d:=∏ q∈S,q;have Q:0<d:=prod_pos λ q o=>by have:=F q o;omega
  have e:((r.filter (λ x=>d∣x)).card:R)<=y/(d:R)+48*sqrt (N:R)/sqrt (d:R):=by{by_cases zj:d<=N <;>[{have L:=(yB.mp (ai N d Q (xZ h F) D M)).2;have zl:(Y M:R)<=48:=by{exact_mod_cast ax M};have b:=zZ.mpr (by positivity:(0:R)<d);have U:(48:R)<=48*sqrt (N:R)/sqrt (d:R):=by{rw[lD b];linarith [z (sqrt_le_sqrt (nR zj)) (by norm_num:(0:R)<=48)]};dsimp[y,r] at L ⊢;linarith only[L,zl,U]};{have zc:r.filter (λ x=>d∣x)=∅:=by{ext x;simp only[l,yN,iff_false,not_and];intro I B;have w:=ag.mp (aC.mp I).1;have:=le_of_dvd w.1 B;omega};rw[zc,card_empty,cast_zero];positivity}]};linarith only[z e z5,(by{rw[yZ,← show (d:R)=∏ q∈S,(q:R) by{dsimp[d];rw[xL]}];ring}:(∏ q∈S,W q)*(y/(d:R))=y*∏ q∈S,(W q/(q:R))),(by{rw[yZ,← bw S];ring}:(∏ q∈S,W q)*(48*sqrt (N:R)/sqrt (d:R))=48*sqrt (N:R)*∏ q∈S,(W q/sqrt (q:R)))]
 have p:∑ x∈r,ah x<=y*(250/100:R)+48*sqrt (N:R)*(10^5:R):=by{rw[z4];exact (sL g).trans ((by{rw[xK,← zF,← zF,yi,yi]}:∑ S∈v.powerset,(y*(∏ q∈S,(W q/(q:R)))+48*sqrt (N:R)*(∏ q∈S,(W q/sqrt (q:R))))=y*(∏ q∈v,(1+W q/(q:R)))+48*sqrt (N:R)*(∏ q∈v,(1+W q/sqrt (q:R)))).trans_le (by linarith only[z (bP N) (by positivity:0<=y),z (bQ N) (by positivity:0<=48*sqrt (N:R))]))};have K:48*sqrt (N:R)*(10^5:R)<=(1/100:R)*y:=by{have zd:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};have z8:=yG P;have k:(48*(10^5:R)*21000*sqrt (N:R))^2<=(N:R)^2:=by{rw[mul_pow,sq_sqrt (cN N)];nlinarith only[z8]};linarith only[le_of_sq_le_sq k (cN N),(by{dsimp[y];nlinarith only[zd,cN N]}:(1/210:R)*(N:R)<=y)]};dsimp[y] at p K;linarith only[p,K]
lemma be {N:ℕ} (Q:10^25<=N) (D:uj) (M:zA) {w:FN} (k:w⊆J N D M) (h:w.card<=zB N) (j:M≠f3->w=∅):∑ x∈J N D M \ w,ah x<=(252/100:R)*(((J N D M \ w).card:R)):=by let t:=J N D M;let s:=t \ w;have u:(Y M:R)/210*(N:R)-48<=(t.card:R):=by{have:=(yB.mp (xF N D M)).1;dsimp[t];linarith only[this]};have v:(s.card:R)+(w.card:R)=(t.card:R):=by{exact_mod_cast (by{rw[cS k];exact sub_add_cancel (C k)}:(t \ w).card+w.card=t.card)};have r:(Y M:R)/210*(N:R)<=(1003/1000:R)*(s.card:R):=by{have g:=yG Q;by_cases P:M=f3 <;>[{subst P;have b:(Y f3:R)=48:=by{norm_num[Y]};have f:=(zV Q).2.trans (dL (cN N) (by norm_num) (by nlinarith only[zN Q]):(N:R)/(40*log N)<=(N:R)/(40*57));have B:=(nR h).trans f;rw[b] at u ⊢;linarith only[u,v,B,g]};{have K:(w.card:R)=0:=by{simp[j P]};have G:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};linarith only[u,v,K,(by nlinarith only[G,cN N]:(1/210:R)*(N:R)<=(Y M:R)/210*(N:R)),g]}]};have e:∑ x∈s,ah x<=∑ x∈t,ah x:=zY sD (λ x _ _=>bM x);linarith only[e,bn Q D M,z r (by norm_num:(0:R)<=251/100),cN s.card]
def H {m n:ℕ} {F:FN} {D:zA} (y:L m n F D ≃ E (m*n) F D) (v:Pm m n):ℕ:=if hv:v∈L m n F D then (y ⟨v,hv⟩).1 else 1
def ac {m n:ℕ} {F:FN} {D:zA} (w:L m n F D ≃ E (m*n) F D) (t:FN):uh (Pm m n):=(zC (L m n F D)).filter (λ u =>
 ∃ y∈t,∀ v∈gN m n u,Co y (H w v))
def aQ (x:ℕ):R:=∏ q∈pF (x),(1-1/(q:R))⁻¹^4
lemma cc (x:ℕ):0<=aQ x:=by dsimp[aQ];refine aB (λ q hq=>?_);have w:q.Prime:=pM (l.mp hq).1;have v:(2:R)<=q:=(by exact_mod_cast w.two_le);have y:(0:R)<q:=(by linarith);have D:0<=1-1/(q:R):=(by rw[yA,div_le_one y];linarith);exact zi (inv_nonneg.mpr D) 4
lemma c7 (x:ℕ):aQ x^4=ah x:=by dsimp[aQ,ah];rw[← prod_pow];refine prod_congr rfl (λ q _=>?_);rw[← pow_mul]
lemma cd (x:ℕ):1<=ah x:=by
 dsimp[ah];have v:∏ _q∈pF (x),(1:R)<=
  ∏ q∈pF (x),(1-1/(q:R))⁻¹^16:=by
  refine yo (λ _ _=>zero_le_one) (λ q hq=>?_);have w:q.Prime:=pM (l.mp hq).1;have u:(2:R)<=q:=(by exact_mod_cast w.two_le);have y:(0:R)<q:=(by linarith);have v:1-1/(q:R)<=1:=(by linarith [af (by norm_num:(0:R)<=1) y.le]);have D:0<1-1/(q:R):=(by rw[sub_pos,div_lt_one y];linarith);exact one_le_pow₀ ((one_le_inv₀ D).mpr v)
 simpa using v
lemma bf (a b c d:R):a*b*c*d<=(a^4+b^4+c^4+d^4)/4:=by have h1:0<=(a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2:=(by positivity);have h2:a^4+b^4+c^4+d^4-4*(a*b*c*d)=(a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2:=(by ring);linarith only[h1,h2]
lemma bJ {α:Type*} [zP α] (s:uh α) (f:α->R) (H:s.card<=4):∏ x∈s,f x<=(∑ x∈s,(f x^4-1))/4+1:=by by_cases h0:s=∅ <;>[{subst h0;simp};skip];obtain ⟨r,B⟩:=z_.mpr h0;let v:=s.erase r;have c:s=insert r v:=(yR B).symm;have u:r∉v:=xA r s;by_cases Z:v=∅ <;>[{rw[c,prod_insert u,sum_insert u,Z,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) 1 1 1]};skip];obtain ⟨t,e⟩:=z_.mpr Z;let w:=v.erase t;have A:v=insert t w:=(yR e).symm;have o:t∉w:=xA t v;by_cases T:w=∅ <;>[{rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,T,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) 1 1]};skip];obtain ⟨p,g⟩:=z_.mpr T;let y:=w.erase p;have D:w=insert p y:=(yR g).symm;have b:p∉y:=xA p w;by_cases S:y=∅ <;>[{rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,D,prod_insert b,sum_insert b,S,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) (f p) 1]};skip];obtain ⟨k,i⟩:=z_.mpr S;let j:=y.erase k;have G:y=insert k j:=(yR i).symm;have F:k∉j:=xA k y;have E:j=∅:=card_eq_zero.mp (by have:=yH B;have:=yH e;have:=yH g;have:=yH i;have:=yP.mpr ⟨t,e⟩;have:=yP.mpr ⟨p,g⟩;have:=yP.mpr ⟨k,i⟩;dsimp[j,y,w,v] at *;omega);rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,D,prod_insert b,sum_insert b,G,prod_insert F,sum_insert F,E,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) (f p) (f k)]
lemma ad {m n:ℕ} (G:10^25<=m*n) {F:FN} (w:F⊆zE (m*n)) (y:F.card=zB (m*n)) (D:zA):(L m n F D).card=(E (m*n) F D).card:=by dsimp[L];have v:an m n F D<=al m n F D:=(by dsimp[al];exact Nat.le_add_right _ _);rw[yY v (aA G w y D)];have:=@ak m n F D;omega
lemma aa {m n:ℕ} (hm:3<=m) (W:m<=n) (H:10^25<=m*n) {G:FN} (j:G⊆zE (m*n)) (r:G.card=zB (m*n)) (D:zA):(zC (L m n G D)).card<=(E (m*n) G D).card+m/\(E (m*n) G D).card<=(zC (L m n G D)).card+4*m/\(1/220:R)*((m*n:ℕ):R)<=((zC (L m n G D)).card:R)/\((E (m*n) G D).card:R)<=(1001/1000:R)*((zC (L m n G D)).card:R):=by have I:=Nat.le_add_right (an m n G D) (E (m*n) G D).card;have K:=aA H j r D;have zb:=@ak m n G D;have Q:(zC (L m n G D)).card<=(E (m*n) G D).card+m:=by{have h1:=wG (m:=m) (n:=n) (by omega) I K;change (zC (L m n G D)).card<=al m n G D-an m n G D+m at h1;omega};have g:(E (m*n) G D).card<=(zC (L m n G D)).card+4*m:=by{have h1:=xs (m:=m) (n:=n) (by omega) (by omega) I K;change al m n G D-an m n G D<=(zC (L m n G D)).card+4*m at h1;omega};let N:=m*n;have w:=yG H;have S:(1/215:R)*(N:R)<=((E N G D).card:R):=by{let u:=J N false D;have F:=(yB.mp (xF N false D)).1;have P:(1:R)<=(Y D:R):=by{exact_mod_cast aL D};have v:(Y D:R)/210*(N:R)-48<=(u.card:R):=by{linarith only[F]};by_cases B:D=f3;{have k:G⊆u:=λ e he=>l.mpr ⟨(l.mp (j he)).1,B ▸ xD H (j he)⟩;have A:((u \ G).card:R)+(G.card:R)=(u.card:R):=by{exact_mod_cast (by{rw[cS k];exact sub_add_cancel (C k)}:(u \ G).card+G.card=u.card)};have b:(zB N:R)<=(N:R)/2280:=(zV H).2.trans (dL (cN N) (by norm_num) (by nlinarith only[zN H]));have Z:(G.card:R)=(zB N:R):=by{exact_mod_cast r};have U:(Y D:R)=48:=by{rw[B];norm_num[Y]};have t:E N G D=u \ G:=by{dsimp[E];rw[if_pos B]};rw[t];rw[U] at v;linarith only[v,A,Z,b,w]};{have t:E N G D=u:=by{dsimp[E];rw[if_neg B]};rw[t];have p:(1/210:R)*(N:R)<=(Y D:R)/210*(N:R):=by{nlinarith only[P,w]};linarith only[v,p,w]}};have s:((E N G D).card:R)<=((zC (L m n G D)).card:R)+4*(m:R):=by{exact_mod_cast g};have i:4*(m:R)<=(N:R)/10^11:=by{linarith only[xT W H]};have h:(1/220:R)*(N:R)<=((zC (L m n G D)).card:R):=by{linarith only[S,s,i,w]};exact ⟨Q,g,h,(by linarith only[s,i,h,w])⟩
lemma bg {α u:Type*} [zP α] [zP u] (s:uh α) (t:α->uh u) (f:u->ℕ) (r:∀ a∈s,∀ b∈t a,1<=f b):∏ b∈s.biUnion t,f b<=∏ a∈s,∏ b∈t a,f b:=by
 induction s using induction_on with
|empty=>simp
|insert a s ha ih =>
  have v:∀ b∈t a,1<=f b:=λ b hb=>r a (mem_insert_self _ _) b hb;have w:∀ a'∈s,∀ b∈t a',1<=f b:=λ a' ha'=>r a' (mem_insert_of_mem ha');rw[biUnion_insert,prod_insert ha];have y:t a∪s.biUnion t=(t a \ s.biUnion t)∪s.biUnion t:=(sdiff_union_self_eq_union).symm;rw[y,prod_union sdiff_disjoint];have h1:∏ b∈t a \ s.biUnion t,f b<=∏ b∈t a,f b:=prod_le_prod_of_subset_of_one_le sD (λ _ _=>zero_le _)
   (λ b hb _=>v b hb)
  exact Nat.mul_le_mul h1 (ih w)
lemma aU {α k:Type*} [zP α] [zP k] (s:uh α) (t:α->uh k) (g:k->R) (p:∀ a∈s,∀ b∈t a,0<=g b) (r:∀ a∈s,∀ b∈t a,g b<=1):∏ a∈s,∏ b∈t a,g b<=∏ b∈s.biUnion t,g b:=by
 induction s using induction_on with
|empty=>simp
|insert a s ha ih =>
  have o:∀ b∈t a,0<=g b:=λ b hb=>p a (mem_insert_self _ _) b hb;have i:∀ b∈t a,g b<=1:=λ b hb=>r a (mem_insert_self _ _) b hb;have w:∀ a'∈s,∀ b∈t a',0<=g b:=λ a' ha'=>p a' (mem_insert_of_mem ha');have j:∀ a'∈s,∀ b∈t a',g b<=1:=λ a' ha'=>r a' (mem_insert_of_mem ha');rw[biUnion_insert,prod_insert ha];have y:t a∪s.biUnion t=(t a \ s.biUnion t)∪s.biUnion t:=(sdiff_union_self_eq_union).symm;rw[y,prod_union sdiff_disjoint];have h1:∏ b∈t a,g b<=∏ b∈t a \ s.biUnion t,g b:=Finset.prod_le_prod_of_subset_of_le_one sD (λ b hb=>o b hb)
   (λ b hb _=>i b hb)
  have u:0<=∏ b∈s,∏ b'∈t b,g b':=aB (λ a' ha'=>aB (λ b hb=>w a' ha' b hb));have v:0<=∏ b∈t a \ s.biUnion t,g b:=aB (λ b hb=>o b (a7.mp hb).1);exact mM h1 (ih w j) u v
lemma w7 {N:ℕ} {w:FN} {A:zA} {y:ℕ} (D:y∈I N w A):y∈oL N/\zH y=A:=by dsimp[I] at D;split_ifs at D <;> [exact (l.mp (a7.mp D).1);exact (l.mp D)]
lemma xR {N:ℕ} {F:FN} {D:zA} {e:ℕ} (he:e∈E N F D):e∈eL N/\zH e=D:=by dsimp[E] at he;split_ifs at he <;> [exact (l.mp (a7.mp he).1);exact (l.mp he)]
lemma xS {N:ℕ} (G:10^25<=N) (D:uj) {s:FN} (F:s⊆if D then zJ N else zE N) (hc:s.card=zB N) (M:zA):∃ u:FN,(if D then I N s M else E N s M)=J N D M \ u/\u⊆J N D M/\u.card<=zB N/\(M≠f3->u=∅):=by
 by_cases hm:M=f3
 . refine ⟨s,?_,?_,hc.le,λ h=>absurd hm h⟩
   {cases D <;> simp[I,E,hm,f3]};{intro e he;cases D <;> simp at F <;> [exact l.mpr ⟨(l.mp (F he)).1,hm ▸ xD G (F he)⟩;exact l.mpr ⟨(l.mp (F he)).1,hm ▸ xE G (F he)⟩]}
 {refine ⟨∅,?_,empty_subset _,by simp,λ _=>rfl⟩;cases D <;> simp[I,E,hm,f3]}
lemma bL:∀ {m n:ℕ} (kR:3<=m) (_xg:m<=n) (_W:10^25<=m*n) {j J:FN} (_z7:j⊆zJ (m*n)) (_za:j.card=zB (m*n)) (_K:J⊆zE (m*n)) (_T:J.card=zB (m*n)) {D A:zA} (_yw:a8 A D=true) (w:L m n J D ≃ E (m*n) J D) {p:FN} (_zk:p⊆I (m*n) j A) (_y4:(1/2:R)*((I (m*n) j A).card:R)<=(p.card:R)), (p.card:R)/((I (m*n) j A).card:R)<=((ac w p).card:R)/((zC (L m n J D)).card:R):=λ {m n} hm xg W {j J} z7 za K T {D A} yw w {p} zk y4=>by
 let N:=m*n;let i:=L m n J D;let r:=zC i;let g:=E N J D;let t:=I N j A;have y2:=aa hm xg W K T D;have B:(0:R)<(r.card:R):=by{have:=y2.2.2.1;have:=nP (zD (by positivity) W);linarith};have zm:=nP (au z7 za W A);have z9:i.card=g.card:=ad W K T D;obtain ⟨yb,y7,y5,zw,zf⟩:=xS W true z7 za A;let o:=r \ ac w p;let a:R:=(975/1000:R)*(t.card:R)/((t.card:R)-(p.card:R));have zj:∀ u∈o,0<(t.card:R)-(p.card:R)/\a^4<=∏ v∈gN m n u,aQ (H w v):=λ u hu=>by{rcases a7.mp hu with ⟨zp,ye⟩;have G:gN m n u⊆i:=(l.mp zp).2;let Y:=λ v=>pF ((H w v));let z3:=(gN m n u).biUnion Y;let Pu:=∏ v∈gN m n u,∏ q∈Y v,(1-1/(q:R));have yl:∀ q∈z3,q.Prime:=λ q hq=>by{rcases ab.mp hq with ⟨_,_,yu⟩;exact pM (l.mp yu).1};have zl:∀ q∈z3,11<=q:=λ q hq=>by{rcases ab.mp hq with ⟨_,_,yu⟩;exact (l.mp yu).2};have zy:∏ q∈z3,q<=N^4:=((bg (gN m n u) Y id (λ _ _ _ hq=>by{have:=(l.mp hq).2;dsimp;omega})).trans (prod_le_prod' λ v U=>by{have f:=G U;have P:=mE.mp (xR (w ⟨v,f⟩).2).1;have c:H w v=(w ⟨v,f⟩).1:=by{dsimp[H];rw[dif_pos f]};rw[show Y v=pF ((w ⟨v,f⟩).1) by dsimp[Y];rw[c]];exact (le_of_dvd P.1 ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))).trans P.2.1})).trans (by rw[prod_const];exact Nat.pow_le_pow_right (zD (by norm_num:0<10^25) W) (c4 u));have zd:=aI W yl zl zy true A y5 zw zf;rw[if_pos rfl] at y7;rw[← y7] at zd;let yx:=t.filter (λ y=>∀ q∈z3,¬ q∣y);have y8:Disjoint yx p:=by{rw[X];intro y yz xb;apply ye;refine l.mpr ⟨zp,y,xb,λ v U=>?_⟩;have f:=G U;have c:H w v=(w ⟨v,f⟩).1:=by{dsimp[H];rw[dif_pos f]};obtain ⟨z5,y0⟩:=w7 (l.mp yz).1;obtain ⟨M,y1⟩:=xR (w ⟨v,f⟩).2;rw[c];exact (aW z5 M (by rw[y0,y1];exact yw)).mpr (λ q hq=>(l.mp yz).2 q (ab.mpr ⟨v,U,by dsimp[Y];rwa[c]⟩))};have F:(yx.card:R)+(p.card:R)<=(t.card:R):=by{exact_mod_cast (by{rw[← yU y8];exact C (union_subset (filter_subset _ _) zk)}:yx.card+p.card<=t.card)};have zh:0<∏ q∈z3,(1-1/(q:R)):=prod_pos λ q hq=>by{have:=zl q hq;have b:=nP (by omega:0<q);rw[sub_pos,div_lt_one b];exact_mod_cast (by omega:1<q)};have S:0<(t.card:R)-(p.card:R):=by{have:=zS (zS (by norm_num:(0:R)<975/1000) zh) zm;linarith only[this,zd,F]};refine ⟨S,?_⟩;have zb:Pu<=∏ q∈z3,(1-1/(q:R)):=aU (gN m n u) Y (λ q=>1-1/(q:R)) (λ _ _ q hq=>by{have:=(l.mp hq).2;have b:=nP (by omega:0<q);rw[yA,div_le_one b];exact_mod_cast (by omega:1<=q)}) (λ _ _ q _=>by linarith [af (by norm_num:(0:R)<=1) (cN q)]);have yk:∏ v∈gN m n u,aQ (H w v)=Pu⁻¹^4:=by{dsimp[aQ,Pu,Y];simp_rw[prod_pow,prod_inv_distrib]};have z6:0<Pu:=prod_pos λ _ _=>prod_pos λ q hq=>by{have:=(l.mp hq).2;have b:=nP (by omega:0<q);rw[sub_pos,div_lt_one b];exact_mod_cast (by omega:1<q)};have zu:a<=Pu⁻¹:=((by{dsimp[a];rw[← one_div,yK S zh,one_mul];linarith only[zd,F]}:a<=(∏ q∈z3,(1-1/(q:R)))⁻¹)).trans (yO z6 zb);rw[yk];exact pL (by positivity) zu 4};by_cases x7:o=∅
 . exact ((div_le_one zm).mpr (nR (C zk))).trans ((one_le_div B).mpr (nR (C λ u hu=>by{by_contra xe;have:u∈o:=a7.mpr ⟨hu,xe⟩;rw[x7] at this;exact (yN u) this})))
 {obtain ⟨yy,yr⟩:=z_.mpr x7;have S:=(zj yy yr).1;have zr:(o.card:R)*a^4<=∑ u∈r,∏ v∈gN m n u,aQ (H w v):=(by{rw[am,nsmul_eq_mul]}:(o.card:R)*a^4=∑ _u∈o,a^4).trans_le ((sL λ u hu=>(zj u hu).2).trans (zY sD λ _ _ _=>aB λ _ _=>cc _));have zq:∑ u∈r,∏ v∈gN m n u,aQ (H w v)<=(253/100:R)*(r.card:R):=by{have h1:∑ u∈r,∏ v∈gN m n u,aQ (H w v)<=∑ u∈r,((∑ v∈gN m n u,(ah (H w v)-1))/4+1):=sL λ u _=>(bJ (gN m n u) (λ v=>aQ (H w v)) (c4 u)).trans_eq (by congr 2;exact a0 rfl λ v _=>by rw[c7]);have h2:∑ u∈r,((∑ v∈gN m n u,(ah (H w v)-1))/4+1)=(∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1))/4+(r.card:R):=by{rw[xK,am,nsmul_eq_mul,mul_one,← Finset.sum_div]};have ys:∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1)<=4*∑ v∈i,(ah (H w v)-1):=by{have yt:∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1)=∑ u∈r,∑ v∈i,(if v∈gN m n u then ah (H w v)-1 else 0):=a0 rfl λ u hu=>by{rw[← sum_filter,Finset.filter_mem_eq_inter,inter_eq_right.mpr (l.mp hu).2]};rw[yt,yE,zF];refine sL λ v _=>?_;rw[← sum_filter,am,nsmul_eq_mul];exact V (nR ((C (λ u hu=>by{rcases l.mp hu with ⟨x1,xc⟩;have zp:=(l.mp x1).1;exact l.mpr ⟨zp,(cI zp).mp xc⟩}:r.filter (λ u=>v∈gN m n u)⊆(Us m n).filter (λ u=>un m n u v))).trans (cR v))) (by linarith only[cd (H w v)])};have yg:∑ v∈i,(ah (H w v)-1)<=(152/100:R)*(i.card:R):=by{have xa:∑ v∈i,ah (H w v)=∑ e∈g,ah e:=sum_bij (λ v U=>(w ⟨v,U⟩).1) (λ v U=>(w ⟨v,U⟩).2) (λ _ _ _ _ he=>us uv (w.injective (zO he))) (λ e he=>⟨(w.symm ⟨e,he⟩).1,(w.symm ⟨e,he⟩).2,us uv (w.apply_symm_apply ⟨e,he⟩)⟩) (λ v U=>by{dsimp[H];rw[dif_pos U]});obtain ⟨yc,y9,y6,zx,zg⟩:=xS W false K T D;have z8:=be W false D y6 zx zg;rw[if_neg Bool.false_ne_true] at y9;rw[← y9] at z8;rw[zU,am,nsmul_eq_mul,mul_one,xa,z9];linarith only[z8]};have y3:(i.card:R)<=(1001/1000:R)*(r.card:R):=z9 ▸ y2.2.2.2;linarith only[h1,h2,ys,yg,y3]};let δ:R:=(p.card:R)/(t.card:R);have zn:((t.card:R)-(p.card:R))/(t.card:R)=1-δ:=by{dsimp[δ,t,N] at *;have:=zm.ne';field_simp};have Z:0<1-δ:=by{rw[← zn];positivity};have yd:1/2<=δ:=by{dsimp[δ];rw[lD zm];linarith only[y4]};have ya:1-δ<=1/2:=by{linarith only[yd]};have zc:=zr.trans zq;have Q:(o.card:R)/(r.card:R)<=(253/100:R)*((1-δ)/(975/1000:R))^4:=by{have ze:a=(975/1000:R)/(1-δ):=by{dsimp[a];rw[← zn];field_simp};rw[ze,div_pow] at zc;have zt:0<(975/1000:R)^4:=by{positivity};have zz:=yC Z 4;have yh:(o.card:R)*(975/1000:R)^4<=(253/100:R)*(r.card:R)*(1-δ)^4:=by{have yf:(o.card:R)*((975/1000:R)^4/(1-δ)^4)=((o.card:R)*(975/1000:R)^4)/(1-δ)^4:=by{ring};rw[yf,dV zz] at zc;exact zc};rw[dV B];exact le_of_mul_le_mul_right (by linarith only[yh,show (253/100:R)*((1-δ)/(975/1000:R))^4*(r.card:R)*(975/1000:R)^4=(253/100:R)*(r.card:R)*(1-δ)^4 by field_simp]) zt};have yj:(253/100:R)*((1-δ)^3)/(975/1000:R)^4<=1:=by{have h1:(253/100:R)*((1-δ)^3)/(975/1000:R)^4<=(253/100:R)*((1/2:R)^3)/(975/1000:R)^4:=by{gcongr};linarith only[h1,show (253/100:R)*((1/2:R)^3)/(975/1000:R)^4<=1 by norm_num]};rw[show (253/100:R)*((1-δ)/(975/1000:R))^4=((253/100:R)*((1-δ)^3)/(975/1000:R)^4)*(1-δ) by ring] at Q;have z4:(o.card:R)/(r.card:R)<=1-δ:=by{nlinarith only[Q,yj,Z]};have zv:((ac w p).card:R)+(o.card:R)=(r.card:R):=by{exact_mod_cast (by{have yv:(r \ ac w p).card+(ac w p).card=r.card:=by{have h1:=Finset.card_sdiff_add_card_inter r (ac w p);dsimp[ac] at h1 ⊢;rwa[inter_eq_right.mpr (filter_subset _ _)] at h1};dsimp[o];omega})};rw[dV B] at z4;rw[lD B];linarith only[z4,zv,B]}
def aw {α u:Type} [zP α] [zP u] (a:α) (b:u) (w:{x:α // x≠a} ≃ {y:u // y≠b}):α ≃ u where
 toFun x:=if h:x=a then b else (w ⟨x,h⟩).1
 invFun y:=if h:y=b then a else (w.symm ⟨y,h⟩).1
 left_inv x:=by
  by_cases h:x=a
  . subst h;simp
  . have v:(w ⟨x,h⟩).1≠b:=(w ⟨x,h⟩).2;dsimp;rw[dif_neg h,dif_neg v];exact us uv (w.symm_apply_apply ⟨x,h⟩)
 right_inv y:=by
  by_cases h:y=b
  . subst h;simp
  . have v:(w.symm ⟨y,h⟩).1≠a:=(w.symm ⟨y,h⟩).2;dsimp;rw[dif_neg h,dif_neg v];exact us uv (w.apply_symm_apply ⟨y,h⟩)
lemma aT {α:Type} [ui α] [zP α] (a:α):Fintype.card {x:α // x≠a}=Fintype.card α - 1:=by
 let e:{x:α // x≠a} ⊕ Unit ≃ α:=
  { toFun:=Sum.elim uv (λ _=>a)
    invFun:=λ x=>if h:x=a then Sum.inr () else Sum.inl ⟨x,h⟩
    left_inv:=λ x=>by rcases x with x|_ <;> [simp[x.2];simp]
    right_inv:=λ x=>by by_cases h:x=a <;> simp[h] }
 have hc:Fintype.card {x:α // x≠a}+1=Fintype.card α:=(by simpa[Fintype.card_sum] using Fintype.card_congr e);omega
lemma ba:∀ (n:ℕ) {t o:Type} [ui t] [ui o] [zP t] [zP o],Fintype.card t=Fintype.card o->∀ (s:uh t) (G:uh o),s.card=n->(UF (λ v:t ≃ o=>∀ a∈s,v a∈G)).card=dF G.card s.card*(fc (Fintype.card t-s.card)):=by
 intro n;induction n with
|zero=>intro t o _ _ _ _ L s G D;rw[card_eq_zero.mp D,show UF (λ v:t ≃ o=>∀ a∈(∅:uh t),v a∈G)=univ by{ext v;simp},yX,Fintype.card_equiv (Fintype.equivOfCardEq L),card_empty,wA,Nat.sub_zero,one_mul]
|succ n ih=>
  intro t o _ _ _ _ L s G D;obtain ⟨a,ha⟩:=yP.mp (by omega:0<s.card);let J:=s.erase a;have k:J.card=n:=by{rw[yH ha,D];omega};let w:=UF (λ v:t ≃ o=>∀ x∈s,v x∈G);have P:w=G.biUnion (λ b=>w.filter (λ v=>v a=b)):=by{ext v;simp only[w,l,O,true_and,ab];exact ⟨λ h=>⟨v a,h a ha,h,rfl⟩,λ ⟨_,_,h,_⟩=>h⟩};have S:(G:Set o).PairwiseDisjoint (λ b=>w.filter (λ v=>v a=b)):=λ z9 _ Y _ c=>by{change Disjoint (w.filter (λ v=>v a=z9)) (w.filter (λ v=>v a=Y));rw[X];intro v F h2;exact c ((l.mp F).2.symm.trans (l.mp h2).2)};change w.card=_;rw[P,yF S]
  have M:∀ b∈G,(w.filter (λ v=>v a=b)).card=(dF (G.card-1)) n*(Fintype.card t-(n+1)).factorial:=λ b Q=>by
   let g:={x:t // x≠a};let i:={y:o // y≠b};have A:Fintype.card g=Fintype.card t-1:=aT a;have z5:Fintype.card i=Fintype.card o-1:=aT b;have W:Fintype.card g=Fintype.card i:=by{omega};let s':uh g:=UF (λ x=>x.1∈J);let G':uh i:=UF (λ y=>y.1∈G.erase b);have u:s'.card=n:=(card_bij (λ x _=>x.1) (λ x E=>(l.mp E).2) (λ _ _ _ _ he=>zO he) (λ x E=>⟨⟨x,(zo.mp E).1⟩,l.mpr ⟨O _,E⟩,rfl⟩)).trans k;have j:G'.card=G.card-1:=(card_bij (λ y _=>y.1) (λ y H=>(l.mp H).2) (λ _ _ _ _ he=>zO he) (λ y H=>⟨⟨y,(zo.mp H).1⟩,l.mpr ⟨O _,H⟩,rfl⟩)).trans (yH Q);have p:(UF (λ K:g ≃ i=>∀ x∈s',K x∈G')).card=(w.filter (λ v=>v a=b)).card:=card_bij (λ K _=>aw a b K) (λ K hτ=>by{simp only[w,l,O,true_and];exact ⟨λ x E=>by by_cases r:x=a <;>[{subst r;dsimp[aw];rw[dif_pos rfl];exact Q};{have U:=(l.mp hτ).2 ⟨x,r⟩ (l.mpr ⟨O _,zo.mpr ⟨r,E⟩⟩);dsimp[aw];rw[dif_neg r];exact (zo.mp (l.mp U).2).2}],by{dsimp[aw];rw[dif_pos rfl]}⟩}) (λ τ₁ _ τ₂ _ he=>by{ext x;have F:=congrFun (us DFunLike.coe he) x.1;dsimp[aw] at F;rw[dif_neg x.2,dif_neg x.2] at F;exact F}) (λ v hσ=>by{rcases l.mp hσ with ⟨e,f⟩;let K:g ≃ i:={ toFun:=λ x=>⟨v x.1,λ h=>x.2 (v.injective (h.trans f.symm))⟩,invFun:=λ y=>⟨v.symm y.1,λ h=>y.2 (by have F:=us v h;rwa[v.apply_symm_apply,f] at F)⟩,left_inv:=λ x=>zO (v.symm_apply_apply x.1),right_inv:=λ y=>zO (v.apply_symm_apply y.1)};refine ⟨K,l.mpr ⟨O _,λ x E=>l.mpr ⟨O _,zo.mpr ⟨(K x).2,(l.mp e).2 x.1 (zo.mp (l.mp E).2).2⟩⟩⟩,?_⟩;ext x;dsimp[aw,K];split_ifs with r <;>[{subst r;exact f.symm};rfl]})
   rw[← p,ih W s' G' u,j,u,A];congr 2;omega
  rw[a0 rfl M,am,nsmul_eq_mul,D];by_cases z7:G=∅ <;>[{subst z7;simp};{have Z:=yP.mpr (z_.mpr z7);have T:G.card*(dF (G.card-1)) n=dF G.card (n+1):=by{have I:G.card=(G.card-1)+1:=(sub_add_cancel Z).symm;conv_rhs=>rw[I,wC,← I]};rw[Nat.cast_id,← mul_assoc,T]}]
lemma ay {α y:Type} [ui α] [ui y] [zP α] [zP y] (w:Fintype.card α=Fintype.card y) (s:uh α) (G:uh y):(UF (λ σ:α ≃ y=>∀ a∈s,σ a∈G)).card=dF G.card s.card*(fc (Fintype.card α - s.card)):=ba s.card w s G rfl
lemma bl {m n w y:ℕ} (i:m<=n) (hk:w+y<=n):((dF m (w+y):R)/(dF n (w+y):R))<=((dF m w:R)/(dF n w:R))*((dF m y:R)/(dF n y:R)):=by
 induction y with
|zero=>simp
|succ y ih=>{have o:w+y<=n:=by{omega};rw[← add_assoc,zX,zX,zX m y,zX n y];push_cast;by_cases v:m<w+y;{rw[show ((m-(w+y):ℕ):R)=0 by exact_mod_cast Nat.sub_eq_zero_of_le v.le,zero_mul,zero_div];positivity};{have t:((m-(w+y):ℕ):R)/((n-(w+y):ℕ):R)<=((m-y:ℕ):R)/((n-y:ℕ):R):=by{rw[yK (nP (by omega)) (nP (by omega)),cast_sub (by omega:w+y<=m),cast_sub o,cast_sub (by omega:y<=m),cast_sub (by omega:y<=n)];push_cast;have:=cN w;have:=nR i;nlinarith only[this,‹(m:R)<=(n:R)›]};rw[show ((m-(w+y):ℕ):R)*(dF m (w+y):R)/(((n-(w+y):ℕ):R)*(dF n (w+y):R))=(((m-(w+y):ℕ):R)/((n-(w+y):ℕ):R))*((dF m (w+y):R)/(dF n (w+y):R)) by ring,show (dF m w:R)/(dF n w:R)*(((m-y:ℕ):R)*(dF m y:R)/(((n-y:ℕ):R)*(dF n y:R)))=(((m-y:ℕ):R)/((n-y:ℕ):R))*(((dF m w:R)/(dF n w:R))*((dF m y:R)/(dF n y:R))) by ring];exact mM t (ih o) (by positivity) (by positivity)}}
lemma aV {m n k j:ℕ} (p:m<=n) (s:k<=j) (D:j<=n):((dF m j:R)/(dF n j:R))<=((dF m k:R)/(dF n k:R)):=by
 induction s with
|refl=>exact le_rfl
|@step j s ih =>
  have o:j<=n:=(by omega);have r:=ih o;have w:((dF m (j+1):R)/(dF n (j+1):R))<=
   ((dF m j:R)/(dF n j:R)):=by
   rw[zX,zX];push_cast;have v:((m-j:ℕ):R)<=((n-j:ℕ):R):=(by exact_mod_cast (Nat.sub_le_sub_right p j));have y:(0:R)<((n-j:ℕ):R):=(by exact_mod_cast (by omega:0<n-j));have u:((m-j:ℕ):R)/((n-j:ℕ):R)<=1:=(by rw[div_le_one y];exact v);have t:((m-j:ℕ):R)*(dF m j:R)/
    (((n-j:ℕ):R)*(dF n j:R))=
    (((m-j:ℕ):R)/((n-j:ℕ):R))*((dF m j:R)/(dF n j:R)):=by ring
   rw[t];exact mul_le_of_le_one_left (by positivity) u
  exact w.trans r
lemma w8 {m n:ℕ} (P:3<=m) (H:m<=n) (F:10^25<=m*n) {E:FN} (p:E⊆zE (m*n)) (r:E.card=zB (m*n)) (D:zA):8<=(L m n E D).card/\(1/225:R)*((m*n:ℕ):R)<=((L m n E D).card:R):=by have I:=aa P H F p r D;have Q:=I.2.2.1;have h1:((zC (L m n E D)).card:R)<=((L m n E D).card:R)+(m:R):=by{exact_mod_cast (by rw[ad F p r D];exact I.1:(zC (L m n E D)).card<=(L m n E D).card+m)};have S:=xT H F;have G:=yG F;have J:(1/225:R)*((m*n:ℕ):R)<=((L m n E D).card:R):=by{linarith only[Q,h1,S,G]};refine ⟨?_,J⟩;by_contra yw;have K:((L m n E D).card:R)<=7:=by{exact_mod_cast (by omega:(L m n E D).card<=7)};linarith only[J,G,K]
lemma wb {w t:ℕ} (K:4<=w) (G:4<=t) (tv:w<=t) {r:R} (E:0<=r) (J:r<=(w:R)-3):r^4/(t:R)^4<=(dF w 4:R)/(dF t 4:R):=by have D:∀ x:ℕ,4<=x->(dF x 4:R)=(x:R)*((x:R)-1)*((x:R)-2)*((x:R)-3):=λ x U=>by{have S:dF x 4=x*(x-1)*(x-2)*(x-3):=by{rw[show (4:ℕ)=3+1 by rfl,zX,show (3:ℕ)=2+1 by rfl,zX,show (2:ℕ)=1+1 by rfl,zX,wB];ring};rw[S];push_cast;rw[cast_sub (by omega),cast_sub (by omega),cast_sub (by omega)];push_cast;ring};have P:((w:R)-3)^4<=(dF w 4:R):=by{rw[D w K];have I:(0:R)<=(w:R)-3:=yA.mpr (nR (by omega:3<=w));exact ((by ring:((w:R)-3)^4=((w:R)-3)^2*((w:R)-3)^2).trans_le (mM (by nlinarith only[I]:((w:R)-3)^2<=(w:R)*((w:R)-3)) (by nlinarith only[I]:((w:R)-3)^2<=((w:R)-1)*((w:R)-2)) (x8 _) (by positivity))).trans_eq (by ring)};have L:(dF t 4:R)<=(t:R)^4:=by{rw[D t G];have F:(0:R)<=(t:R)-3:=yA.mpr (nR (by omega:3<=t));exact ((by ring:(t:R)*((t:R)-1)*((t:R)-2)*((t:R)-3)=((t:R)*((t:R)-1))*(((t:R)-2)*((t:R)-3))).trans_le (mM (by nlinarith only[F]:(t:R)*((t:R)-1)<=(t:R)^2) (by nlinarith only[F]:((t:R)-2)*((t:R)-3)<=(t:R)^2) (by nlinarith only[F]) (x8 _))).trans_eq (by ring)};have Q:=nP (xI G);have H:=yC (nP (by omega:0<t)) 4;exact (dR (pL E J 4) H.le).trans ((yK H Q).mpr (mM P L (cN _) (cN _)))
lemma w9 {m n:ℕ} (hN:10^25<=m*n) {F:FN} (p:F⊆zE (m*n)) (r:F.card=zB (m*n)) (D:zA) (y:ℕ) (K:4<=(L m n F D).card):let t:=L m n F D;let g:=zC t;let o:=E (m*n) F D;let w:uh o:=UF (λ e=>Co y e.1);let i:(Pm m n)->uh t:=λ u=>UF (λ v=>v.1∈gN m n u);let Z:(t ≃ o)->ℕ:=λ s=>(g.filter (λ u=>∀ v∈gN m n u,Co y (H s v))).card;let J:(Pm m n)->R:=λ u=>((dF w.card (i u).card:R)/((dF (t.card)) (i u).card:R));(∀ u∈g,(i u).card=(gN m n u).card)/\ (∀ s:t ≃ o,(Z s:R)=∑ u∈g,if ∀ v∈i u,s v∈w then (1:R) else 0)/\ (∀ u∈g,(∑ s:t ≃ o,if ∀ v∈i u,s v∈w then (1:R) else 0)=J u*((fc (t.card)):R))/\ ((∑ s:t ≃ o,(Z s:R))/((fc (t.card)):R)=∑ u∈g,J u):=by
 intro t g o w i Z J;have G:Fintype.card t=Fintype.card o:=by simp only[fK];exact ad hN p r D
 have z9:(0:R)<((fc (t.card)):R):=nP (yM _);have M:∀ u∈g,(i u).card=(gN m n u).card:=λ u hu=>card_bij (λ v _=>v.1) (λ v I=>(l.mp I).2) (λ _ _ _ _ he=>zO he) (λ v I=>⟨⟨v,(l.mp hu).2 I⟩,l.mpr ⟨O _,I⟩,rfl⟩);have W:∀ s:t ≃ o,(Z s:R)=∑ u∈g,if ∀ v∈i u,s v∈w then (1:R) else 0:=λ s=>by{dsimp[Z];rw[yI,cast_sum];refine a0 rfl (λ u hu=>?_);have P:gN m n u⊆t:=(l.mp hu).2;have U:(∀ v∈gN m n u,Co y (H s v))<->(∀ v∈i u,s v∈w):=⟨λ h v I=>l.mpr ⟨O _,by{have h1:=h v.1 (l.mp I).2;dsimp[H] at h1;split_ifs at h1;exact h1;exact absurd (v.2:v.1∈L m n F D) ‹_›}⟩,λ h v I=>by{have S:v∈t:=P I;have h2:=h ⟨v,S⟩ (l.mpr ⟨O _,I⟩);dsimp[H];split_ifs;exact (l.mp h2).2;exact absurd S ‹_›}⟩;have x9:(if ∀ v∈gN m n u,Co y (H s v) then (1:R) else 0)=(if ∀ v∈i u,s v∈w then (1:R) else 0):=by{by_cases h1:∀ v∈gN m n u,Co y (H s v);rw[if_pos h1,if_pos (U.mp h1)];rw[if_neg h1,if_neg (λ h2=>h1 (U.mpr h2))]};simpa only [cast_ite,cast_one,cast_zero] using x9};have Q:∀ u∈g,(∑ s:t ≃ o,if ∀ v∈i u,s v∈w then (1:R) else 0)=J u*((fc (t.card)):R):=λ u hu=>by
  rw[← sum_filter,am,nsmul_eq_mul,mul_one];have hc:=ay G (i u) w;rw[fK] at hc;have xd:((UF (λ s:t ≃ o=>∀ v∈i u,s v∈w)).card:R)=(dF w.card (i u).card:R)*((t.card-(i u).card).factorial:R):=by{exact_mod_cast hc};have z0:4<=t.card:=K;have Y:(i u).card<=t.card:=by have:=M u hu;have:=c4 u;dsimp[gN] at *;omega
  have zu:((t.card-(i u).card).factorial:R)*((dF (t.card)) (i u).card:R)=((fc (t.card)):R):=by{exact_mod_cast xU Y};have ze:(0:R)<((dF (t.card)) (i u).card:R):=nP (xI Y);rw[xd];dsimp[J];field_simp;nlinarith only[zu]
 refine ⟨M,W,Q,by rw[a0 rfl (λ s _=>W s),yE,a0 rfl Q,← yW,mul_div_cancel_right₀ _ z9.ne']⟩
lemma bT:∀ {m n:ℕ} (kR:3<=m) (_zt:m<=n) (_Y:10^25<=m*n) {I:FN} (_K:I⊆zE (m*n)) (_b:I.card=zB (m*n)) (D:zA) (y:ℕ), let r:=L m n I D;let j:=zC r;let k:=E (m*n) I D;let Z:(r ≃ k)->ℕ:=λ w =>(j.filter (λ u=>∀ v∈gN m n u,Co y (H w v))).card;let μ:R:=(∑ w:r ≃ k,(Z w:R))/((fc (r.card)):R);∑ w:r ≃ k,((Z w:R) - μ)^2<=16*μ*((fc (r.card)):R):=λ {m n} hm zt Y {I} K b D y=>by intro r j k Z μ;have g:Fintype.card r=Fintype.card k:=by{simp only[fK];exact ad Y K b D};let J:R:=((fc (r.card)):R);have z0:Fintype.card (r ≃ k)=(fc (r.card)):=by{rw[Fintype.card_equiv (Fintype.equivOfCardEq g),fK]};have f:0<J:=nP (yM r.card);have y9:=(w8 hm zt Y K b D).1;obtain ⟨G,ze',c',W'⟩:=w9 Y K b D y (by omega);let p:uh k:=UF (λ e=>Co y e.1);let o:(Pm m n)->uh r:=λ u=>UF (λ v=>v.1∈gN m n u);let P:(Pm m n)->(r ≃ k)->Prop:=λ u w=>∀ v∈o u,w v∈p;let i:(Pm m n)->R:=λ u=>((dF p.card (o u).card:R)/((dF (r.card)) (o u).card:R));have ze:∀ w:r ≃ k,(Z w:R)=∑ u∈j,if P u w then (1:R) else 0:=ze';have c:∀ u∈j,(∑ w:r ≃ k,if P u w then (1:R) else 0)=i u*J:=c';have W:μ=∑ u∈j,i u:=W';have z9:∑ w:r ≃ k,((Z w:R)-μ)^2=(∑ w:r ≃ k,(Z w:R)^2)-J*μ^2:=by{rw[show ∑ w:r ≃ k,((Z w:R)-μ)^2=∑ w:r ≃ k,((Z w:R)^2-2*μ*(Z w:R)+μ^2) from a0 rfl (λ _ _=>by ring),xK,zU,← zF,am,yX,z0,nsmul_eq_mul,show ∑ w:r ≃ k,(Z w:R)=μ*J by{dsimp[μ,J];rw[div_mul_cancel₀ _ f.ne']}];ring};have z6:∑ w:r ≃ k,(Z w:R)^2=∑ t∈j,∑ s∈j,((UF (λ w:r ≃ k=>P t w/\P s w)).card:R):=by{have y1:∀ w:r ≃ k,(Z w:R)^2=∑ t∈j,∑ s∈j,(if P t w/\P s w then (1:R) else 0):=λ w=>by{rw[ze w,sq,yW];refine a0 rfl (λ t _=>by{rw[zF];exact a0 rfl (λ s _=>by{by_cases h1:P t w <;> by_cases h2:P s w <;> simp[h1,h2]})})};rw[a0 rfl (λ w _=>y1 w),yE];refine a0 rfl (λ t _=>by{rw[yE];refine a0 rfl (λ s _=>by{dsimp[UF];rw[yI,cast_sum];exact a0 rfl (λ w _=>by split_ifs <;> norm_num)})})};have z7:∀ t∈j,∀ s∈j,((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)-i t*i s*J<=if ¬ Disjoint (gN m n t) (gN m n s) then i t*J else 0:=λ t B s A=>by{by_cases z2:Disjoint (gN m n t) (gN m n s);{rw[if_neg (not_not.mpr z2)];have zj:Disjoint (o t) (o s):=by{rw[X];intro v zn zm;exact X.mp z2 (l.mp zn).2 (l.mp zm).2};have z8:UF (λ w:r ≃ k=>P t w/\P s w)=UF (λ w:r ≃ k=>∀ v∈o t∪o s,w v∈p):=by{ext w;simp only[P,l,O,true_and,mU];exact ⟨λ ⟨S,h2⟩ v h=>h.elim (S v) (h2 v),λ h=>⟨λ v T=>h v (uq T),λ v T=>h v (ur T)⟩⟩};let Q:=(o t).card+(o s).card;have hc:=ay g (o t∪o s) p;rw[fK,yU zj] at hc;have F:Q<=r.card:=by{have h1:=(G t B).trans_le (c4 t);have h2:=(G s A).trans_le (c4 s);dsimp[r,Q,o] at *;omega};have M:((fc (r.card-Q)):R)*((dF (r.card)) Q:R)=J:=by{dsimp[J];exact_mod_cast xU F};have zk:=nP (xI F);have zy:p.card<=r.card:=(card_le_univ _).trans_eq (by rw[← g,fK]);have za:((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)=((dF p.card Q:R)/((dF (r.card)) Q:R))*J:=by{rw[z8,show ((UF (λ w:r ≃ k=>∀ v∈o t∪o s,w v∈p)).card:R)=(dF p.card Q:R)*((fc (r.card-Q)):R) by exact_mod_cast hc];field_simp;nlinarith only[M]};rw[za];linarith only[V (bl zy F) f.le]};{rw[if_pos z2];have y0:UF (λ w:r ≃ k=>P t w/\P s w)⊆UF (λ w:r ≃ k=>P t w):=λ w zz=>l.mpr ⟨O _,(l.mp zz).2.1⟩;have y4:((UF (λ w:r ≃ k=>P t w)).card:R)=i t*J:=by{have S:=c t B;rw[← sum_filter,am,nsmul_eq_mul,mul_one] at S;exact S};linarith only[(nR (C y0):((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)<=((UF (λ w:r ≃ k=>P t w)).card:R)),y4,(zR (zR (af (cN _) (cN _)) (af (cN _) (cN _))) (cN _):0<=i t*i s*J)]}};rw[z9,z6,show J*μ^2=∑ t∈j,∑ s∈j,i t*i s*J by{rw[W,sq,yW,zF];refine a0 rfl (λ t _=>by{rw[zF,zF];exact a0 rfl (λ s _=>by ring)})},← zU,a0 rfl (λ t _=>by rw[← zU])];have U:∀ t∈j,∑ s∈j,(if ¬ Disjoint (gN m n t) (gN m n s) then i t*J else 0)<=16*(i t*J):=λ t B=>by{rw[← sum_filter,am,nsmul_eq_mul];exact V (nR ((C λ s A=>l.mpr ⟨(l.mp (l.mp A).1).1,(l.mp A).2⟩).trans (es (l.mp B).1))) (zR (af (cN _) (cN _)) (cN _))};exact (sL (λ t B=>sL (λ s A=>z7 t B s A))).trans ((sL U).trans_eq (by rw[W,zF,yW];exact a0 rfl (λ t _=>by ring)))
lemma bZ {m n:ℕ} (hm:3<=m) (zj:m<=n) (b:10^25<=m*n) {W P:FN} (nq:W⊆zJ (m*n)) (kO:W.card=zB (m*n)) (p:P⊆zE (m*n)) (r:P.card=zB (m*n)) {D A:zA} (ym:a8 A D=true) {y:ℕ} (hy:y∈I (m*n) W A) :let t:=L m n P D;let g:=zC t;let o:=E (m*n) P D;let Z:(t ≃ o)->ℕ:=λ s=>(g.filter (λ u=>∀ v∈gN m n u,Co y (H s v))).card;let μ:R:=(∑ s:t ≃ o,(Z s:R))/((fc (t.card)):R);(974/1000:R)^4*(∏ q∈pF y,(1-1/(q:R)))^4*(g.card:R)<=μ:=by
 intro t g o Z μ;let N:=m*n;have G:Fintype.card t=Fintype.card o:=by simp only[fK];exact ad b p r D
 have Q:=w8 hm zj b p r D;have U:4<=t.card:=by have:=Q.1;dsimp[t];omega
 obtain ⟨M,_,_,ya⟩:=w9 b p r D y U;let w:uh o:=UF (λ e=>Co y e.1);let j:=pF y;obtain ⟨zd,zp⟩:=w7 hy;have z1:=mO.mp zd;have zg:∀ q∈j,q.Prime:=λ q hq=>pM (l.mp hq).1;have f:∀ q∈j,11<=q:=λ q hq=>(l.mp hq).2;have K:∏ q∈j,q<=N^4:=((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)|>le_of_dvd z1.1).trans (z1.2.1.trans (Nat.le_self_pow (by decide) N));obtain ⟨y4,y2,zz,zl,zb⟩:=xS b false p r D;have Y:=aI b zg f K false D zz zl zb;rw[← (by simpa using y2:o=J N false D \ y4)] at Y;have ys:(o.filter (λ e=>∀ q∈j,¬ q∣e)).card<=w.card:=by{rw[show (o.filter (λ e=>∀ q∈j,¬ q∣e)).card=(UF (λ e:o=>∀ q∈j,¬ q∣e.1)).card from card_bij (λ e he=>⟨e,(l.mp he).1⟩) (λ e he=>l.mpr ⟨O _,(l.mp he).2⟩) (λ _ _ _ _ h=>us uv h) (λ e he=>⟨e.1,l.mpr ⟨e.2,(l.mp he).2⟩,rfl⟩)];exact C λ e he=>l.mpr ⟨O _,let ⟨zw,zv⟩:=xR e.2;(b6 zd zw (by rw[zp,zv];exact ym)).mpr (l.mp he).2⟩};have z4:(975/1000:R)*(∏ q∈j,(1-1/(q:R)))*(t.card:R)<=(w.card:R):=by rw[← ad b p r D] at Y;exact Y.trans (nR ys)
 let k:R:=∏ q∈j,(1-1/(q:R));have T:=nP (zD (by positivity) b);have z3:0<=k:=aB λ q hq=>by{have:=f q hq;have x7:=nP (by omega:0<q);rw[yA,div_le_one x7];exact_mod_cast (by omega:1<=q)};have F:(4*10^7:R)<=(975/1000:R)*k*(t.card:R):=by{have xc:(1/((N:R)/10^10))*((1/225:R)*(N:R))=(1/225:R)*10^10:=by{dsimp[N];field_simp[T.ne']};linarith only[(xc ▸ mM (w1 b zg f K) Q.2 (zR (by norm_num) T.le) z3:(1/225:R)*10^10<=k*(t.card:R))]};have x3:(974/1000:R)*k*(t.card:R)<=(w.card:R)-3:=by{linarith only[z4,F]};have S:4<=w.card:=by by_contra yw;have:(w.card:R)<=3:=by{exact_mod_cast (by omega:w.card<=3)};linarith only[z4,F,this]
 have y1:w.card<=t.card:=(card_le_univ _).trans_eq (by rw[← G,fK]);have zm:(974/1000:R)^4*k^4<=((dF w.card 4:R)/((dF (t.card)) 4:R)):=by{have h1:=wb S U y1 (zR (zR (by norm_num) z3) (nP (by omega:0<t.card)).le) x3;rw[mul_pow,show ((974/1000:R)*k)^4*(t.card:R)^4=((974/1000:R)*k*(t.card:R))^4 by ring] at h1;have h2:(0:R)<(t.card:R)^4:=yC (nP (by omega:0<t.card)) 4;exact (by field_simp:(974/1000:R)^4*k^4=(((974/1000:R)*k*(t.card:R))^4)/(t.card:R)^4).trans_le h1};exact ((by{rw[am,nsmul_eq_mul];ring}:(974/1000:R)^4*k^4*(g.card:R)=∑ _u∈g,(974/1000:R)^4*k^4).trans_le (sL λ u hu=>zm.trans (aV y1 (by rw[M u hu];exact c4 u) U))).trans_eq ya.symm
lemma bq {α w:Type*} [zP w] (s:uh α) (f:α->w) (g:w->R) (D:∀ b,0<=g b):∑ b∈s.image f,g b<=∑ a∈s,g (f a):=by
 induction s using induction_on with
|empty=>simp
|insert a s ha ih =>{rw[Finset.image_insert,sum_insert ha];by_cases y:f a∈s.image f;{rw[insert_eq_of_mem y];linarith only[ih,D (f a)]};{rw[sum_insert y];linarith only[ih]}}
lemma bK (k:ℕ):∑ j∈range (k+1),(100/81:R)^j<=(100/19:R)*(100/81:R)^k:=by
 induction k with
|zero=>simp;norm_num
|succ k ih =>{rw[sum_range_succ,pow_succ];have y:0<=(100/81:R)^k:=(by positivity);linarith only[ih,y]}
lemma bs {p:Type} [ui p] [zP p] (v:FN) (Q:(0:R)<(v.card:R)) (Z:ℕ->p->ℕ) (u:ℕ->R) (w t:R) (B:0<w) (c:0<t) (G:∀ y∈v,∑ r:p,((Z y r:R)-u y)^2<=16*u y*(Fintype.card p:R)):((UF (λ r:p=>(1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)).card:R))).card:R)<=(144000/(t^2*w))*(Fintype.card p:R):=by let k:=UF (λ r:p=>(1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)).card:R));let s:=v.filter (λ y=>(10/9:R)*t*w<=u y);have D:∀ y∈s,((UF (λ r:p=>(Z y r:R)<(9/10:R)*u y)).card:R)<=(1440/(t*w))*(Fintype.card p:R):=λ y E=>by{have S:=(l.mp E).1;have g:=(l.mp E).2;have i:=zD (by positivity) g;let o:=UF (λ r:p=>(Z y r:R)<(9/10:R)*u y);have b:(o.card:R)*((1/100:R)*(u y)^2)<=16*u y*(Fintype.card p:R):=by{rw[show (o.card:R)*((1/100:R)*(u y)^2)=∑ _∈o,(1/100:R)*(u y)^2 by{rw[am,nsmul_eq_mul]}];exact (sL λ r F=>by{have T:=pL (by positivity) (by linarith only[(l.mp F).2]:(1/10:R)*u y<=u y-(Z y r:R)) 2;linarith only[T,show ((1/10:R)*u y)^2=(1/100:R)*(u y)^2 by ring,show (u y-(Z y r:R))^2=((Z y r:R)-u y)^2 by ring]}).trans ((zY (sU _) (λ _ _ _=>x8 _)).trans (G y S))};have h1:(o.card:R)*(t*w)<=1440*(Fintype.card p:R):=by{have h2:=z (by nlinarith only[g,i]:(1/100:R)*((10/9:R)*t*w)*u y<=(1/100:R)*(u y)^2) (cN o.card);linarith only[le_of_mul_le_mul_right (by linarith only[h2,b]:(o.card:R)*((1/90:R)*(t*w))*u y<=16*(Fintype.card p:R)*u y) i]};have j:=zS c B;exact ((by rw[mul_div_cancel_right₀ _ j.ne']:(o.card:R)=((o.card:R)*(t*w))/(t*w)).trans_le (dR h1 j.le)).trans_eq (by ring)};have P:(k.card:R)*((1/100:R)*t*(v.card:R))<=∑ r∈k,∑ y∈s,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0):=(by{rw[am,nsmul_eq_mul]}:(k.card:R)*((1/100:R)*t*(v.card:R))=∑ _∈k,(1/100:R)*t*(v.card:R)).trans_le ((sL (λ r F=>(l.mp F).2.le)).trans_eq (a0 rfl (λ r _=>by{have K:v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)=s.filter (λ y=>(Z y r:R)<(9/10:R)*u y):=by{ext y;simp only[s,l,and_assoc]};rw[K,yI,cast_sum];simp only[cast_ite,cast_one,cast_zero]})));have M:∑ r∈k,∑ y∈s,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0)<=(v.card:R)*(1440/(t*w))*(Fintype.card p:R):=yE.trans_le ((sL (λ y _=>zY (sU _) (λ _ _ _=>by split_ifs <;> norm_num))).trans ((a0 rfl (λ y _=>by{rw[yI,cast_sum];simp only[cast_ite,cast_one,cast_zero]}):∑ y∈s,∑ r:p,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0)=∑ y∈s,((UF (λ r:p=>(Z y r:R)<(9/10:R)*u y)).card:R)).trans_le ((sL D).trans (by rw[am,nsmul_eq_mul,mul_assoc];exact V (nR (C (filter_subset _ _))) (by positivity)))));have h:=P.trans M;have f:0<(1/100:R)*t*(v.card:R):=by{positivity};rw[← lD f] at h;exact h.trans_eq (by field_simp;ring)
lemma bU {N:ℕ} (D:10^25<=N) {u:R} (g:(1/220:R)*(N:R)<=u):33000000<((zB N:R)/(N:R))^2*u:=by have w:=nP (zD (by norm_num:0<10^25) D);let x:=log (N:R);have y:0<x:=by{linarith only[zN D]};have e:=pow_div_factorial_le_exp x y.le 6;rw[exp_log w,show ((fc (6:ℕ)):R)=720 by norm_num] at e;have o:x^6<=720*(N:R):=by{linarith only[e]};let v:R:=33000000*220*45^2;have j:v^3*720<(N:R)^2:=by{have f:=yG D;have b:v^3*720<(10^25:R)^2:=by{dsimp[v];norm_num};nlinarith only[b,f]};have h:(v*x^2)^3<(N:R)^3:=((by ring:(v*x^2)^3=v^3*x^6).trans_le (z o (by positivity))).trans_lt (((by ring:v^3*(720*(N:R))=(v^3*720)*(N:R)).trans_lt (mul_lt_mul_of_pos_right j w)).trans_eq (by ring));have t:v*x^2<(N:R):=by{by_contra F;linarith only[pL w.le (by linarith only[F]:(N:R)<=v*x^2) 3,h]};have p:1/(45*x)<=(zB N:R)/(N:R):=by{rw[yK (zS (by norm_num) y) w];have B:=(zV D).1;rw[dV (zS (by norm_num) y)] at B;linarith only[B]};have s:1/(45^2*x^2)<=((zB N:R)/(N:R))^2:=by{linarith only[pL (af (by norm_num) (zS (by norm_num) y).le) p 2,show (1/(45*x))^2=1/(45^2*x^2) by ring]};have G:(33000000:R)<(1/(45^2*x^2))*((1/220:R)*(N:R)):=by{rw[show (1/(45^2*x^2))*((1/220:R)*(N:R))=(N:R)/(220*45^2*x^2) by ring,wD (zS (by norm_num) (yC y 2))];dsimp[v] at t;linarith only[t]};linarith only[G,mM s g (zR (by norm_num) w.le) (x8 _)]
lemma bD (y:ℕ) (f s:R) (w:(9/10:R)^(y+1)<=f) (o:s<1/2):let v:uh R:=insert (f/2) ((range (y+1)).image (λ j=>(1/2:R)*(9/10:R)^j));∃ t∈v,s<=t/\(t=f/2\/(9/10:R)*t<=s):=by intro v;by_cases u:s<=f/2;{exact ⟨f/2,mem_insert_self _ _,u,uq rfl⟩};let i:=(range (y+1)).filter (λ j=>s<(1/2:R)*(9/10:R)^j);have k:0∈i:=l.mpr ⟨ae.mpr (Nat.zero_lt_succ y),by{rw[pow_zero,mul_one];exact o}⟩;let j:=i.max' ⟨0,k⟩;have r:=max'_mem i ⟨0,k⟩;have b:j<=y:=by{have:=ae.mp (l.mp r).1;omega};have p:(1/2:R)*(9/10:R)^(j+1)<=s:=by{by_cases D:j<y <;>[{by_contra A;have:=Finset.le_max' i (j+1) (l.mpr ⟨ae.mpr (by omega),by linarith only[A]⟩);omega};{rw[show j=y by omega];linarith only[w,u]}]};refine ⟨(1/2:R)*(9/10:R)^j,mem_insert_of_mem (aH.mpr ⟨j,ae.mpr (by omega),rfl⟩),(l.mp r).2.le,ur ?_⟩;rw[show (9/10:R)*((1/2:R)*(9/10:R)^j)=(1/2:R)*(9/10:R)^(j+1) by ring];exact p
lemma bE {N:ℕ} (f:10^25<=N) {w:FN} (t:w⊆zJ N) (o:w.card=zB N) (A:zA):∑ y∈I N w A,ah y<=(252/100:R)*((I N w A).card:R):=by
 have v:∃ j:FN,I N w A=J N true A \ j /\
  j⊆J N true A/\j.card<=zB N/\(A≠f3->j=∅):=by
  by_cases i:A=f3
  . refine ⟨w,?_,?_,?_,λ h=>absurd i h⟩
    {dsimp[I];rw[if_pos i]};{intro y g;exact l.mpr ⟨(l.mp (t g)).1,i ▸ xE f (t g)⟩}
    . exact o.le
  {refine ⟨∅,?_,empty_subset _,by simp,λ _=>rfl⟩;dsimp[I];rw[if_neg i,sdiff_empty]}
 rcases v with ⟨j,k,p,r,u⟩;have s:=be f true A p r u;rwa[← k] at s
lemma bh (v k:FN) (G:k⊆v) (j:(0:R)<(v.card:R)) (K:ℕ->R) (o:ℕ->ℕ) (w p ε t:R) (c:0<w) (b:0<ε) (u:0<t) (J:t<=1/2) (i:ε<(k.card:R)/(v.card:R)) (L:(k.card:R)/(v.card:R)-ε<=t) (I:t=ε/2\/(9/10:R)*t<=(k.card:R)/(v.card:R)-ε) (U:p/w<(k.card:R)/(v.card:R)-ε) (zm:∀ y∈k,(o y:R)<=p) (M:¬ ((1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=K y/\(o y:R)<(9/10:R)*K y)).card:R))) (zf:∀ y∈k,(974/1000:R)^4*(∏ q∈pF (y),(1-1/(q:R)))^4*w<=K y) (P:∑ y∈v,ah y<=(252/100:R)*(v.card:R)):False:=by let δ:R:=(k.card:R)/(v.card:R);let r:=k.filter (λ y=>K y<(10/9:R)*t*w);let e:=k.filter (λ y=>(10/9:R)*t*w<=K y);have z7:(k.card:R)=(r.card:R)+(e.card:R):=by{exact_mod_cast (by{rw[← yU (by rw[X];intro y h1 h2;linarith only[(l.mp h1).2,(l.mp h2).2])];congr 1;ext y;simp only[r,e,mU,l];exact ⟨λ D=>by{by_cases h:K y<(10/9:R)*t*w <;>[exact uq ⟨D,h⟩;exact ur ⟨D,le_of_not_gt h⟩]},λ h=>h.elim (·.1) (·.1)⟩}:k.card=r.card+e.card)};have Y:(e.card:R)<=(1/100:R)*t*(v.card:R):=(nR (C (λ y D=>by{rcases l.mp D with ⟨H,F⟩;have B:p<(δ-ε)*w:=by{rwa[y_ c] at U};have zx:=V L c.le;exact l.mpr ⟨G H,F,by linarith only[zm y H,B,zx,F]⟩}:e⊆v.filter (λ y=>(10/9:R)*t*w<=K y/\(o y:R)<(9/10:R)*K y)))).trans (le_of_not_gt M);have W:(r.card:R)<=(75/100:R)*t*(v.card:R):=by{have Q:∀ y∈r,(((974/1000:R)^4)/((10/9:R)*t))^4<=ah y:=λ y D=>by{rcases l.mp D with ⟨H,ze⟩;let Z:=∏ q∈pF (y),(1-1/(q:R));have A:0<Z:=prod_pos λ q hq=>by{have nA:=hq;dsimp[Z,pF] at nA;have:=(l.mp nA).2;have zb:=nP (by omega:0<q);rw[sub_pos,div_lt_one zb];exact_mod_cast (by omega:1<q)};have g:=zS (by norm_num:(0:R)<10/9) u;have E:=yC A 4;have S:((974/1000:R)^4)/((10/9:R)*t)<=Z⁻¹^4:=by{rw[dV g,inv_pow];have h1:=V (le_of_mul_le_mul_right ((zf y H).trans ze.le) c) (inv_nonneg.mpr E.le);rwa[mul_assoc,mul_inv_cancel₀ E.ne',mul_one,mul_comm ((10/9:R)*t)] at h1};exact (by{dsimp[Z,ah];rw[← prod_inv_distrib,← pow_mul,prod_pow]}:(Z⁻¹^4)^4=ah y) ▸ pL (af (by norm_num) g.le) S 4};have f:(r.card:R)*(((974/1000:R)^4)/((10/9:R)*t))^4<=(252/100:R)*(v.card:R):=(by{rw[am,nsmul_eq_mul]}:(r.card:R)*(((974/1000:R)^4)/((10/9:R)*t))^4=∑ _y∈r,(((974/1000:R)^4)/((10/9:R)*t))^4).trans_le ((sL Q).trans ((zY ((filter_subset _ _).trans G) (λ y _ _=>bM y)).trans P));have zd:(r.card:R)<=(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)*(v.card:R):=by{rw[← lD (yC (yV (by norm_num) (zS (by norm_num) u)) 4)] at f;exact f.trans_eq (by field_simp)};have zu:t^4<=(1/8:R)*t:=((by ring:t^4=t^3*t).trans_le (V (pL u.le J 3) u.le)).trans_eq (by norm_num);have zt:(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)<=(75/100:R)*t:=((by ring:(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)=(252/100:R)*(10/9:R)^4/(974/1000:R)^16*t^4).trans_le (z zu (by positivity))).trans ((by ring:(252/100:R)*(10/9:R)^4/(974/1000:R)^16*((1/8:R)*t)=(252/100:R)*((10/9:R)^4*(1/8:R)/(974/1000:R)^16)*t).trans_le (V (by norm_num) u.le));exact zd.trans (V zt j.le)};have z9:(80/100:R)*t<δ:=I.elim (λ h=>by{subst h;linarith only[i,b]}) (λ zy=>by linarith only[zy,b,u]);have zl:δ*(v.card:R)=(k.card:R):=by{dsimp[δ];rw[div_mul_cancel₀ _ j.ne']};nlinarith only[(by linarith only[z7,W,Y]:(k.card:R)<=(76/100:R)*t*(v.card:R)),mul_lt_mul_of_pos_right z9 j,zl,u,j]
lemma bi {y α u:Type*} [ui y] [zP y] [zP α] [zP u] (r:uh α) (s:uh u) (F:α->u->uh y) (t:(r.biUnion (λ a=>s.biUnion (λ b=>F a b))).card<(univ:uh y).card):∃ v:y,∀ a∈r,∀ b∈s,v∉F a b:=by obtain ⟨v,_,w⟩:=Finset.exists_mem_notMem_of_card_lt_card t;refine ⟨v,λ a ha b hb D=>w ?_⟩;exact ab.mpr ⟨a,ha,ab.mpr ⟨b,hb,D⟩⟩
lemma bR {m n:ℕ} {F:FN} {D:zA} (w:L m n F D ≃ E (m*n) F D) {s:FN} {y:ℕ} (r:y∈s):(((zC (L m n F D)).filter (λ u =>∀ v∈gN m n u,Co y (H w v))).card:R)<=((ac w s).card:R):=by exact_mod_cast (C (λ u hu=>by rcases l.mp hu with ⟨p,t⟩;exact l.mpr ⟨p,y,r,t⟩))
set_option maxHeartbeats 400000 in
lemma bo:∀ {m n:ℕ} (kR:3<=m) (_y8:m<=n) (_Y:10^25<=m*n) {p J:FN} (_G:p⊆zJ (m*n)) (_b:p.card=zB (m*n)) (_P:J⊆zE (m*n)) (_B:J.card=zB (m*n)) (D:zA), ∃ o:L m n J D ≃ E (m*n) J D,∀ A:zA,a8 A D=true->∀ z5⊆I (m*n) p A,((ac o z5).card:R)/((zC (L m n J D)).card:R)>=(z5.card:R)/((I (m*n) p A).card:R)-(zB (m*n):R)/((m*n:ℕ):R):=λ {m n} hm y8 Y {p J} G b P B D=>by let N:=m*n;let f:=L m n J D;let i:=zC f;let z7:=E N J D;have c:Fintype.card (f ≃ z7)=(fc (f.card)):=by{rw[Fintype.card_equiv (Fintype.equivOfCardEq (by{simp only[fK];exact ad Y P B D}:Fintype.card f=Fintype.card z7)),fK]};have zk:=nP (yM f.card);have y5:=aa hm y8 Y P B D;have M:=nP (zD (by positivity) Y);have ze:(0:R)<(i.card:R):=by{linarith only[y5.2.2.1,M]};let e:R:=(zB N:R)/(N:R);have zj:=zV Y;have yf:=zN Y;have k:=yV (zD (yV M (by linarith only[yf])) zj.1) M;have z1:e<1:=by{have y9:(zB N:R)<=(N:R)/2280:=zj.2.trans (dL M.le (by norm_num) (by nlinarith only[yf]));dsimp[e];rw[div_lt_one M];linarith only[y9,M]};obtain ⟨K,hK⟩:=exists_pow_lt_of_lt_one k (by norm_num:(9/10:R)<1);let z6:=(range K).filter (λ j=>e<(9/10:R)^j);have y6:0∈z6:=l.mpr ⟨ae.mpr (by{by_contra hK0;have:K=0:=by{omega};subst this;rw[pow_zero] at hK;linarith only[hK,z1]}),by{rw[pow_zero];exact z1}⟩;let w:=z6.max' ⟨0,y6⟩;have z9:=(l.mp (max'_mem z6 ⟨0,y6⟩)).2;have z3:(9/10:R)^(w+1)<=e:=by{have yh:=ae.mp (l.mp (max'_mem z6 ⟨0,y6⟩)).1;by_cases yg:w+1<K <;>[{by_contra yn;have:=Finset.le_max' z6 (w+1) (l.mpr ⟨ae.mpr yg,by linarith only[yn]⟩);omega};{rw[show w+1=K by omega];exact hK.le}]};let φ:ℕ->R:=λ j=>(1/2:R)*(9/10:R)^j;let r:uh R:=insert (e/2) ((range (w+1)).image φ);have z2:∀ t∈r,e/2<=t/\t<=1/2:=λ t ht=>by{rcases mI.mp ht with rfl|z8 <;>[exact ⟨le_rfl,by linarith only[z1]⟩;{rcases aH.mp z8 with ⟨j,hj,rfl⟩;have yd:j<=w:=by{have:=ae.mp hj;omega};have zy:=(pow_le_one₀ (by norm_num) (by norm_num):(9/10:R)^j<=1);have zx:=pow_le_pow_of_le_one (by norm_num) (by norm_num:(9/10:R)<=1) yd;constructor <;> dsimp[φ] <;> linarith only[z9,zy,zx]}]};let Z:ℕ->(f ≃ z7)->ℕ:=λ y o=>(i.filter (λ u=>∀ v∈gN m n u,Co y (H o v))).card;let μ:ℕ->R:=λ y=>(∑ o:f ≃ z7,(Z y o:R))/((fc (f.card)):R);let Q:zA->R->uh (f ≃ z7):=λ A t=>UF (λ o:f ≃ z7=>(1/100:R)*t*((I N p A).card:R)<(((I N p A).filter (λ y=>(10/9:R)*t*(i.card:R)<=μ y/\(Z y o:R)<(9/10:R)*μ y)).card:R));have zn:∀ A:zA,∀ t∈r,((Q A t).card:R)<=(144000/(t^2*(i.card:R)))*((fc (f.card)):R):=λ A t ht=>by{have h:=bs (I N p A) (nP (au G b Y A)) Z μ (i.card:R) t ze (by linarith only[(z2 t ht).1,k]) (λ y _=>by{rw[c];exact bT hm y8 Y P B D y});rwa[c] at h};have zd:∑ t∈r,(1:R)/t^2<=26/e^2:=by{have h1:∑ t∈r,(1:R)/t^2<=(1:R)/(e/2)^2+∑ t∈(range (w+1)).image φ,(1:R)/t^2:=by{dsimp[r];by_cases z8:e/2∈(range (w+1)).image φ <;>[{rw[insert_eq_of_mem z8];linarith only[show (0:R)<=1/(e/2)^2 by positivity]};rw[sum_insert z8]]};have h3:∑ j∈range (w+1),(1:R)/(φ j)^2=4*∑ j∈range (w+1),(100/81:R)^j:=by{rw[zF];exact a0 rfl (λ j _=>by{have yc:((9/10:R)^j)^2=(81/100:R)^j:=by{rw[← pow_mul,mul_comm,pow_mul];norm_num};dsimp[φ];rw[mul_pow,yc,show (100/81:R)=(81/100:R)⁻¹ by norm_num,inv_pow];field_simp;ring})};have h5:(100/81:R)^w<=1/e^2:=by{rw[show (100/81:R)^w=(((9/10:R)^w)^2)⁻¹ by rw[show (100/81:R)=((9/10:R)^2)⁻¹ by norm_num,inv_pow,← pow_mul,← pow_mul,mul_comm 2 w],one_div];exact yO (yC k 2) (pL k.le z9.le 2)};linarith only[h1,bq (range (w+1)) φ (λ t=>(1:R)/t^2) (λ _=>by positivity),h3,bK w,h5,(by positivity:0<=1/e^2),show (1:R)/(e/2)^2=4/e^2 by ring,show 4*((100/19:R)*(1/e^2))+4/e^2=(476/19:R)*(1/e^2) by ring,show (26:R)/e^2=(26:R)*(1/e^2) by ring,show (0:R)<=4*(100/19:R) by norm_num]};let g:=UF (λ A:zA=>a8 A D=true);let S:=g.biUnion (λ A=>r.biUnion (λ t=>Q A t));have zh:S.card<(univ:uh (f ≃ z7)).card:=by{have h1:=((nR (show S.card<=∑ A∈g,∑ t∈r,(Q A t).card from card_biUnion_le.trans (sL (λ _ _=>card_biUnion_le)))).trans_eq (by push_cast;rfl)).trans (sL (λ A _=>sL (λ t ht=>zn A t ht)));have h3:∑ t∈r,(144000/(t^2*(i.card:R)))*((fc (f.card)):R)=(144000/(i.card:R)*((fc (f.card)):R))*∑ t∈r,(1:R)/t^2:=by{rw[zF];exact a0 rfl (λ _ _=>by ring)};have tn:∑ _A∈g,∑ t∈r,(144000/(t^2*(i.card:R)))*((fc (f.card)):R)<=8*((144000/(i.card:R)*((fc (f.card)):R))*(26/e^2)):=by{rw[am,nsmul_eq_mul,h3];exact mM (by exact_mod_cast (card_le_univ _).trans_eq (by decide:Fintype.card zA=8):(g.card:R)<=8) (z zd (by positivity)) (by positivity) (by positivity)};have zs:29952000/(e^2*(i.card:R))<1:=by{rw[div_lt_one (zS (yC k 2) ze)];linarith only[bU Y y5.2.2.1]};rw[yX,c];exact_mod_cast (by linarith only[(by{exact (h1.trans tn).trans_eq (by ring)}:(S.card:R)<=(29952000/(e^2*(i.card:R)))*((fc (f.card)):R)),mul_lt_mul_of_pos_right zs zk]:(S.card:R)<((fc (f.card)):R))};obtain ⟨o,za⟩:=bi g r Q zh;refine ⟨o,λ A W z5 U=>?_⟩;have T:=nP (au G b Y A);let δ:R:=(z5.card:R)/((I N p A).card:R);by_cases F:1/2<=δ;{have hx:=bL hm y8 Y G b P B W o U (by dsimp[δ] at F;rwa[lD T] at F);change δ<=((ac o z5).card:R)/(i.card:R) at hx;change ((ac o z5).card:R)/(i.card:R)>=δ-e;linarith only[hx,k]};by_cases zf:δ<=e;{change ((ac o z5).card:R)/(i.card:R)>=δ-e;have yk:=af (cN (ac o z5).card) (cN i.card);linarith only[zf,yk]};by_contra y3;have zz:((ac o z5).card:R)/(i.card:R)<δ-e:=lt_of_not_ge y3;let s:R:=δ-e;rcases bD w e s z3 (by linarith only[F,k]) with ⟨t,zp,zg,zu⟩;exact bh (I N p A) z5 U T μ (λ y=>Z y o) (i.card:R) ((ac o z5).card:R) e t ze k (by linarith only[zf,zg]) (z2 t zp).2 (by linarith only[zf]) zg zu zz (λ y lR=>bR o lR) (λ ym=>za A (l.mpr ⟨O _,W⟩) t zp (l.mpr ⟨O _,ym⟩)) (λ y lR=>bZ hm y8 Y G b P B W (U lR)) (bE Y G b A)
lemma bV {m n:ℕ} (g:10^25<=m*n) {E:FN} (t:E⊆zE (m*n)) (w:E.card=zB (m*n)):a4 m n∪univ.biUnion (L m n E)=Vs m n:=by have o:=az g t w;have y:(a4 m n).card=zB (m*n):=by{dsimp[a4];rw[yY (zero_le _) (by rw[dJ];omega),Nat.sub_zero]};have k:a4 m n∪univ.biUnion (L m n E)⊆Vs m n:=union_subset (yL _ _ _ _) (Finset.biUnion_subset.mpr (λ D _=>yL _ _ _ _));have s:Disjoint (a4 m n) (univ.biUnion (L m n E)):=by{rw[X];intro v j i;rcases ab.mp i with ⟨D,_,h⟩;exact X.mp (ap m n E D) j h};have r:(a4 m n∪univ.biUnion (L m n E)).card=(Vs m n).card:=by{rw[yU s,yF (λ _ _ _ _ F=>aO F),y,a0 rfl (λ D _=>ad g t w D),o,dJ]};exact Finset.eq_of_subset_of_card_le k (le_of_eq r.symm)
lemma b9:∀ {m n:ℕ} (kR:3<=m) (_zj:m<=n) (_F:10^25<=m*n) (G:Vs m n ≃ eL (m*n)) {w H:FN} (_s:w⊆zJ (m*n)) (_j:w.card=zB (m*n)) (_c:H⊆zE (m*n)) (_i:H.card=zB (m*n)) (_z4:∀ v∈a4 m n,zL G v∈zE (m*n)) (_zs:∀ D A:zA,a8 A D=true->∀ x5⊆I (m*n) w A,((zM G x5∩zC (L m n H D)).card:R)/((zC (L m n H D)).card:R)>=(x5.card:R)/((I (m*n) w A).card:R)-(zB (m*n):R)/((m*n:ℕ):R)), ∀ T⊆oL (m*n),T.card<=(zM G T).card:=λ {m n} hm zj F G {w H} s j c i z4 zs=>by
 intro T Q;by_cases y7:T=∅;{subst y7;simp};by_cases z5:(T∩w).Nonempty;{exact wR hm zj F G s j Q z5};let N:=m*n;let LD:=L m n H;let K:=λ D=>zC (LD D);let J:=I N w;let e:R:=(zB N:R)/(N:R);have z8:=xv hm zj F;have W:=nP (zD (by positivity) F);have p:=af (cN (zB N)) W.le;have K0:=aa hm zj F c i;have P:T⊆oL N \ w:=λ y Y=>a7.mpr ⟨Q Y,X.mp (Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp z5)) Y⟩;have y1:e<=1:=by{dsimp[e];rw[div_le_one W];exact (zV F).2.trans (div_le_self W.le (by linarith [zN F]))};let t:zA->FN:=λ A=>T∩J A;let b:zA->R:=λ A=>((t A).card:R)/((J A).card:R);have z0:T.card=∑ A:zA,(t A).card:=by{rw[← show univ.biUnion t=T by{ext y;simp only[t,ab,O,true_and,mem_inter];exact ⟨λ ⟨_,U,_⟩=>U,λ U=>let ⟨A,_,xa⟩:=ab.mp (aR F s ▸ P U);⟨A,U,xa⟩⟩},yF];exact λ _ _ _ _ S=>(bb S).mono zW zW};have k:∀ A,0<=b A/\b A<=1:=λ A=>⟨by positivity,(div_le_one (nP (au s j F A))).mpr (nR (C zW))⟩;let f:zA->R:=λ D=>max 0 (Finset.sup' ((univ:uh zA).filter (λ A=>a8 A D=true)) ⟨f3,l.mpr ⟨O _,aM D⟩⟩ (λ A=>b A-e));have z2:∀ D,0<=f D/\f D<=1:=λ D=>⟨le_max_left _ _,max_le (by norm_num) (Finset.sup'_le _ _ λ A _=>by linarith [(k A).2,p])⟩;have Z:zB N<=(zC (a4 m n)).card+4*m:=by{have yr:zB N<=(Vs m n).card:=by{have:=az F c i;rw[dJ];dsimp[N];omega};simpa[a4] using xs (m:=m) (n:=n) (by omega) (by omega) (zero_le _) yr};obtain ⟨y0,y5⟩:=z_.mpr y7;have yg:((zB N-4*m-4:ℕ):R)<=((zM G T∩zC (a4 m n)).card:R):=by{exact_mod_cast (wS G (yL m n 0 (zB N)) z4 Z (Q y5)).trans (C λ u hu=>by{rcases l.mp hu with ⟨zf,zn⟩;exact mem_inter.mpr ⟨l.mpr ⟨(l.mp zf).1,y0,y5,zn⟩,zf⟩})};have z1:∀ D,f D*((K D).card:R)<=((zM G T∩K D).card:R):=λ D=>by{by_cases h0:f D=0;{rw[h0,zero_mul];exact cN _};let x6:=(univ:uh zA).filter (λ A=>a8 A D=true);have zq:x6.Nonempty:=⟨f3,l.mpr ⟨O _,aM D⟩⟩;obtain ⟨g,y2,zt⟩:=Finset.exists_mem_eq_sup' zq (λ A=>b A-e);have yl:f D=b g-e:=by{have z6:f D=max 0 (x6.sup' zq (λ A=>b A-e)):=rfl;rw[z6,zt] at h0 ⊢;rcases max_choice 0 (b g-e) with zk|zk <;>[exact absurd zk h0;exact zk]};have xe:(b g-e)*((K D).card:R)<=((zM G (t g)∩K D).card:R):=by{have:=zs D g (l.mp y2).2 (t g) zW;have M:(0:R)<(K D).card:=by{have:=(K0 D).2.2.1;linarith only[this,W]};rwa[← lD M]};rw[yl];exact xe.trans (nR (C λ u hu=>by{rcases mem_inter.mp hu with ⟨xc,xd⟩;rcases l.mp xc with ⟨yb,y,U,zn⟩;exact mem_inter.mpr ⟨l.mpr ⟨yb,y,(mem_inter.mp U).1,zn⟩,xd⟩}))};have yt:((zB N-4*m-4:ℕ):R)+∑ D:zA,f D*((K D).card:R)<=((zM G T).card:R):=by{let r:Option zA->uh (Pm m n):=λ x1=>match x1 with|none=>zM G T∩zC (a4 m n)|some D=>zM G T∩K D;have ym:Pairwise (Function.onFun Disjoint r):=λ y4 y3 S=>by{rcases y4 with _|y9 <;> rcases y3 with _|y8 <;>[exact absurd rfl S;exact (xN (by omega) (by omega) (ap m n H y8)).mono zW zW;exact (xN (by omega) (by omega) (ap m n H y9).symm).mono zW zW;exact (xN (by omega) (by omega) (aO (λ h=>S (us some h)))).mono zW zW]};have zd:∑ o:Option zA,(r o).card<=(zM G T).card:=by{rw[← yF (λ _ _ _ _ S=>ym S)];exact C (λ u hu=>by{rcases ab.mp hu with ⟨o,_,xb⟩;rcases o with _|D <;> exact (mem_inter.mp xb).1})};have xf:((r none).card:R)+∑ D:zA,((r (some D)).card:R)<=((zM G T).card:R):=by{have xg:(∑ o:Option zA,((r o).card:R))=((r none).card:R)+∑ D:zA,((r (some D)).card:R):=by{rw[Fintype.sum_option]};rw[← xg];exact_mod_cast zd};have yd:=sL (λ (D:zA) (_:D∈(univ:uh zA))=>z1 D);linarith};have zl:∑ D:zA,f D*(∑ A:zA,a5 N A D)-8*(48+4*(m:R))<=∑ D:zA,f D*((K D).card:R):=
  (by{rw[zU,am,yX,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul];norm_num}:∑ D:zA,f D*(∑ A:zA,a5 N A D)-8*(48+4*(m:R))=∑ D:zA,(f D*(∑ A:zA,a5 N A D)-(48+4*(m:R)))).trans_le (sL λ D _=>by{have xg:((E N H D).card:R)<=((K D).card:R)+4*(m:R):=by{exact_mod_cast (K0 D).2.1};have B:=(yB.mp (aY c i F D)).1;have:=z2 D;nlinarith})
 have y6:(T.card:R)-e*((N:R)/2)-8*48<=∑ D:zA,f D*(∑ A:zA,a5 N A D):=by{have yc:∑ D:zA,f D*(∑ A:zA,a5 N A D)=∑ A:zA,∑ D:zA,f D*a5 N A D:=by{simp_rw[zF];exact yE};have yf:∑ A:zA,(b A-e)*(∑ D:zA,a5 N A D)<=∑ A:zA,∑ D:zA,f D*a5 N A D:=sL λ A _=>by{rw[zF];exact sL λ D _=>by{have zr:=bX F A D;by_cases x4:a5 N A D=0 <;>[simp[x4];exact V ((Finset.le_sup' (λ A=>b A-e) (l.mpr ⟨O A,b8 (lt_of_le_of_ne zr (Ne.symm x4))⟩)).trans (le_max_right 0 _)) zr]}};have yh:∀ A,((t A).card:R)-e*((J A).card:R)-48<=(b A-e)*(∑ D:zA,a5 N A D):=λ A=>by{have z7:(0:R)<(J A).card:=nP (au s j F A);have x0:(b A-e)*((J A).card:R)=((t A).card:R)-e*((J A).card:R):=by{dsimp[b];field_simp};have ze:|b A-e|<=1:=yB.mpr ⟨by linarith [(k A).1,y1],by linarith [(k A).2,p]⟩;have yx:=((by ring:(b A-e)*((J A).card:R)-(b A-e)*(∑ D:zA,a5 N A D)=(b A-e)*(((J A).card:R)-∑ D:zA,a5 N A D)).trans_le (le_abs_self _)).trans_eq (abs_mul _ _) |>.trans ((mM ze (aX s j F A) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 48));linarith};have ye:∑ A:zA,((J A).card:R)<=(N:R)/2:=by{rw[← Nat.cast_sum];exact (nR (by{rw[← yF (λ _ _ _ _ S=>bb S),aR F s,cS (λ y Y=>(l.mp (s Y)).1),dz,j];omega}:∑ A:zA,(J A).card<=N/2)).trans ((lD (by norm_num:(0:R)<2)).mpr (by have:=nR (div_mul_le_self N 2);push_cast at this;exact this))};have z3:(T.card:R)-e*((N:R)/2)-8*48<=(T.card:R)-e*(∑ A:zA,((J A).card:R))-8*48:=by{have:=z ye p;linarith};exact ((z3.trans_eq (by rw[z0];push_cast;rw[zU,zU,← zF,am,yX,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul];ring)).trans (sL λ A _=>yh A)).trans (yc.symm ▸ yf)};have x2:((zB N-4*m-4:ℕ):R)=(zB N:R)-4*(m:R)-4:=by{have:4*m+4<=zB N:=by{dsimp[N];omega};rw[cast_sub (by omega),cast_sub (by omega)];push_cast;ring};have ys:e*((N:R)/2)=(zB N:R)/2:=by{dsimp[e,N] at *;have:=W.ne';field_simp};have xj:(80*(m:R)+4000:R)<=(zB N:R):=by{exact_mod_cast z8};exact_mod_cast (by linarith:(T.card:R)<=((zM G T).card:R))
theorem tier2_main:∀ m n:N,3<=m->m<=n->10^25<=m*n->∃ f:uT m n ≃ Fin (m*n),∀ p q,OMA.S_grid_prime_labeling.gridAdj m n p q->ul ((f p:N)+1) ((f q:N)+1):=by change ∀ m n:ℕ,3<=m->m<=n->10^25<=m*n->∃ f:Pm m n ≃ Fin (m*n),∀ p q,un m n p q->Co ((f p:ℕ)+1) ((f q:ℕ)+1);intro m n hm zs W;obtain ⟨K,z9,z3⟩:=exists_subset_card_eq (wM W);obtain ⟨w,r,k⟩:=exists_subset_card_eq (wL W);let I:=L m n w;let ED:=E (m*n) w;have z1:(a4 m n).card=zB (m*n):=by{dsimp[a4];rw[yY (zero_le _) (by rw[dJ];have:=az W r k;omega),Nat.sub_zero]};let t:a4 m n ≃ w:=Fintype.equivOfCardEq (by simp only[fK];rw[z1,k]);have zf:=λ D=>bo hm zs W z9 z3 r k D;let s:=λ D=>Classical.choose (zf D);have zn:=λ D=>uw (zf D);have U:∀ D {e:ℕ},e∈ED D->e∈eL (m*n)/\e∉w:=λ D e he=>a7.mp (by rw[← aS W r];exact ab.mpr ⟨D,O _,he⟩);have M:∀ v:Pm m n,v∈Vs m n->v∉a4 m n->∃ D:zA,v∈I D:=λ v P zu=>by{rw[← bV W r k] at P;rcases mU.mp P with hs|zw <;>[exact absurd hs zu;{rcases ab.mp zw with ⟨D,_,z2⟩;exact ⟨D,z2⟩}]};let f:Vs m n->eL (m*n):=λ v=>if F:v.1∈a4 m n then ⟨(t ⟨v.1,F⟩).1,(l.mp (r (t ⟨v.1,F⟩).2)).1⟩ else let D:=Classical.choose (M v.1 v.2 F);⟨(s D ⟨v.1,uw (M v.1 v.2 F)⟩).1,(U D (s D ⟨v.1,uw (M v.1 v.2 F)⟩).2).1⟩;have B:∀ (v:Vs m n) (P:v.1∈a4 m n),(f v).1=(t ⟨v.1,P⟩).1:=λ v P=>by{dsimp[f];rw[dif_pos P]};have o:∀ (D:zA) (v:Vs m n) (P:v.1∈I D),(f v).1=(s D ⟨v.1,P⟩).1:=λ D v P=>by{have F:v.1∉a4 m n:=λ hs=>X.mp (ap m n w D) hs P;dsimp[f];rw[dif_neg F];have zt:Classical.choose (M v.1 v.2 F)=D:=by{by_contra zv;exact X.mp (aO zv) (uw (M v.1 v.2 F)) P};exact (by{rintro _ _ _ rfl _ _;rfl}:∀ {i Q:zA} {x:Pm m n} (h:i=Q) (h1:x∈I i) (h2:x∈I Q),(s i ⟨x,h1⟩).1=(s Q ⟨x,h2⟩).1) zt (uw (M v.1 v.2 F)) P};have z8:∀ v:Vs m n,(v.1∈a4 m n/\(f v).1∈w)\/(∃ D:zA,v.1∈I D/\(f v).1∈ED D):=λ v=>by{by_cases F:v.1∈a4 m n <;>[exact uq ⟨F,(B v F).symm ▸ (t ⟨v.1,F⟩).2⟩;{obtain ⟨D,c⟩:=M v.1 v.2 F;exact ur ⟨D,c,(o D v c).symm ▸ (s D ⟨v.1,c⟩).2⟩}]};have zq:uu f:=λ z7 Z zx=>by{have g:(f z7).1=(f Z).1:=us uv zx;rcases z8 z7 with ⟨y0,zk⟩|⟨i,y1,zk⟩ <;> rcases z8 Z with ⟨zy,zc⟩|⟨Q,zz,zc⟩ <;>[{rw[B z7 y0,B Z zy] at g;exact zO (us (uv:a4 m n->Pm m n) (t.injective (zO g)))};exact absurd (g ▸ zk) (U Q zc).2;exact absurd (g.symm ▸ zc) (U i zk).2;{by_cases hD:i=Q <;>[{subst hD;rw[o i z7 y1,o i Z zz] at g;exact zO (us (uv:I i->Pm m n) ((s i).injective (zO g)))};exact absurd (g.symm ▸ zc) (λ h=>X.mp (bc hD) zk h)]}]};let σ:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨zq,by simp only[fK,dJ,dh]⟩);have z5:∀ v∈a4 m n,zL σ v∈zE (m*n):=λ v P=>by{have Y:=yL _ _ _ _ P;rw[(by{dsimp[zL,σ];rw[dif_pos Y];exact B ⟨v,Y⟩ P}:zL σ v=(t ⟨v,P⟩).1)];exact r (t ⟨v,P⟩).2};have hH:∀ (D:zA) {v:Pm m n} (c:v∈I D) (Y:v∈Vs m n),H (s D) v=zL σ v:=λ D {v} c Y=>by{dsimp[H,zL,σ];rw[dif_pos c,dif_pos Y];exact (o D ⟨v,Y⟩ c).symm};have ze:∀ D:zA,∀ G:FN,zM σ G∩zC (I D)=ac (s D) G:=λ D G=>by{ext u;simp only[mem_inter,zM,ac,zC,l];refine ⟨λ ⟨⟨zl,y,zp,zg⟩,⟨_,b⟩⟩=>⟨⟨zl,b⟩,y,zp,λ v P=>?_⟩,λ ⟨⟨zl,b⟩,y,zp,zg⟩=>⟨⟨zl,y,zp,λ v P=>?_⟩,⟨zl,b⟩⟩⟩ <;>[{have c:=b P;rw[hH D c (yL _ _ _ _ c)];exact zg v P};{have c:=b P;rw[← hH D c (yL _ _ _ _ c)];exact zg v P}]};refine df m n σ λ T=>?_;have hc:=b9 hm zs W σ z9 z3 r k z5 (λ D A J G S=>by{rw[ze D G];exact zn D A J G S}) (T.image uv) (Finset.image_subset_iff.mpr λ y _=>y.2);rwa[card_image_of_injective T Subtype.val_injective,wQ σ T] at hc
end
end GridPrimeT2
theorem OMA.solution:OMA.R_grid_prime_labeling_R1.H2:=λ m n h3 hn =>
  if h1:m*n<25000 then GridPrimeT4.tier4_main m n h3 hn h1
  else if h2:m*n<=19342813113834066795298816 then Tier3.tier3_main h3 hn (by omega) h2
  else GridPrimeT2.tier2_main m n h3 hn (Nat.le_trans (by norm_num) (by omega:19342813113834066795298816<=m*n))
