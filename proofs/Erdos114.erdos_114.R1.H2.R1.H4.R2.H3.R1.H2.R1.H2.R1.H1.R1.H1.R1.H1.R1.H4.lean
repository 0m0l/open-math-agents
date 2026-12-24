import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Kernel checked interval tree for a closed shape subdomain. -/
-- Golf: one kernel-checked 16-way subdivision of the (u,v)-box with first-order Taylor models in exact integers; cells die by collinearity or satisfy one of the two power inequalities.

namespace A
abbrev G:=ℕ×ℕ×ℕ×ℕ
abbrev Q:=G×G×G×ℕ
abbrev M:=Q×ℕ×ℕ
def ng:G→G
|(a,b,c,d)=>(b,a,d,c)
def co:G→G
|(a,b,c,d)=>(a,b,d,c)
def al (k:ℕ):G→ℕ→G→G
|(a,b,c,d),l,(p,q,r,s)=>(k*a+l*p,k*b+l*q,k*c+l*r,k*d+l*s)
def ml:G→G→G
|(a,b,c,d),(p,q,r,s)=>(a*p+b*q+(c*s+d*r),a*q+b*p+(c*r+d*s),a*r+b*s+(c*p+d*q),a*s+b*r+(c*q+d*p))
def re:G→ℕ
|(a,b,_,_)=>a-b+(b-a)
def im:G→ℕ
|(_,_,a,b)=>a-b+(b-a)
def n2 (x:G):ℕ:=re x^2+im x^2
def l1 (x:G):ℕ:=re x+im x
def sq (n:ℕ):ℕ:=(fun s=>(fun s=>(fun s=>if n≤ s^2 then s else if n≤(s+1)^2 then s+1 else n) ((s+n/s)/2)) ((s+n/s)/2)) (3*2^(n.log2/2)/2)
def nu (x:G):ℕ:=sq (n2 x)
def cs (k:ℕ):Q:=((k,0,0,0),(0,0,0,0),(0,0,0,0),0)
def ad (k:ℕ):Q→ℕ→Q→Q
|(c,u,v,e),l,(p,q,r,s)=>(al k c l p,al k u l q,al k v l r,k*e+l*s)
def sb (a:Q):Q→Q
|(c,u,v,e)=>ad 1 a 1 (ng c,ng u,ng v,e)
def ti (r:ℕ):Q→M
|(c,u,v,e)=>((c,u,v,e),nu c,(nu u+nu v)*r+e)
def mm:M→M→Q
|((c,u,v,e),n,R),((p,q,r,s),m,T)=>(ml c p,al 1 (ml c q) 1 (ml u p),al 1 (ml c r) 1 (ml v p),n*s+m*e+R*T)
def cl (h:ℕ):M→M→Bool
|((c,u,v,e),n,R),((p,q,r,s),m,T)=>h*(l1 (al 1 (ml (co p) u) 1 (ng (ml (co c) q)))+l1 (al 1 (ml (co p) v) 1 (ng (ml (co c) r))))+(n*s+m*e+R*T) < im (ml c (co p))
def lo (a:M):ℕ:=n2 a.1.1/a.2.1-a.2.2
def ou (h:ℕ) (x:G):Bool:=3072^2 < (re x-h)^2+(im x-h)^2
def bd (r:ℕ) (a b c:M):ℕ:=[a.1,b.1,c.1,sb a.1 b.1,sb a.1 c.1,sb b.1 c.1].foldr (fun a m=>max ((ti r a).2.1+(ti r a).2.2) m) 0
def ce (n:ℕ) (x y:G):Bool:=
  let r:=17*2^n
  let u:M:=((x,(1,0,0,0),(0,0,0,0),0),nu x,r)
  let v:M:=((y,(0,0,0,0),(1,0,0,0),0),nu y,r)
  let q:=ti r (mm u v)
  let p:=ti r (mm u u)
  let s:=ti r (mm v v)
  let a:=ti r (sb (ad (5*3072^4) u.1 (5*3072^4) v.1) (ad (10*3072^3) q.1 1 (cs (3*3072^5))))
  let w u v p:=ti r (mm (ti r (mm p u)) (ti r (sb (ad (5*3072) u.1 5 q.1) (ad 3 p.1 (10*3072) v.1))))
  let b:=w u v p
  let c:=w v u s
  let S:=ad 1 p.1 1 s.1
  ou (12*2^n) (al 1 x 1 (0,3072,0,0))||ou (24*2^n) (al 1 x 1 (ng y))||y.1+x.2.1+24*2^n<x.1+y.2.1||3072+x.2.1+y.2.1+24*2^n<x.1+y.1||cl (12*2^n) a b||cl (12*2^n) a c||17^10*bd r a b c^2<7^10*576*lo (ti r (sb (ad 1 (cs (3*3072^2)) 3 S) (ad 2 q.1 (2*3072) (ad 1 u.1 1 v.1))))^5||17^15*bd r a b c^3<5^15*24^3*2^20*lo (ti r (mm (ti r (sb (ad 1 u.1 1 v.1) (cs 3072))) (ti r (sb (ad 1 (cs (3072^2)) 2 q.1) S))))^5
abbrev L (n:ℕ):List G:=[(12*2^(n-1),0,12*2^(n-1),0),(12*2^(n-1),0,0,12*2^(n-1)),(0,12*2^(n-1),12*2^(n-1),0),(0,12*2^(n-1),0,12*2^(n-1))]
def go:ℕ→ℕ→G→G→Bool
  | 0,n,x,y=>ce n x y
  | k+1,n,x,y=>ce n x y||(L n).all fun a=>(L n).all fun b=>go k (n-1) (al 1 x 1 a) (al 1 y 1 b)
def K:G→ℂ
|(a,b,c,d)=>⟨a-b,c-d⟩
lemma Kn (x):K (ng x)=-K x:=by apply Complex.ext<;>simp [K,ng]
lemma Kc (x):K (co x)=(starRingEnd ℂ) (K x):=by apply Complex.ext<;>simp [K,co]
lemma Ka (k x l y):K (al k x l y)=k*K x+l*K y:=by
  apply Complex.ext<;>simp [K,al]<;>ring
lemma Km (x y):K (ml x y)=K x*K y:=by
  apply Complex.ext<;>simp [K,ml]<;>ring
lemma ab (a b:ℕ):((a-b+(b-a):ℕ):ℝ)=|(a:ℝ)-b|:=by
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_of_nonneg (by simpa)];simp [h]
  · rw [abs_of_nonneg (by simpa)];simp [h]
lemma re_ (x):(re x:ℝ)=|(K x).re|:=ab _ _
lemma im_ (x):(im x:ℝ)=|(K x).im|:=ab _ _
lemma K2 (x):(n2 x:ℝ)=‖K x‖^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,n2,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,re_,im_,sq_abs,sq_abs]
  ring
lemma sq_ (n):n≤ sq n^2:=by
  simp only [sq]
  split_ifs
  exacts [by assumption,by assumption,Nat.le_self_pow two_ne_zero n]
lemma nu_ (x):‖K x‖≤nu x:=by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [←K2]
  exact_mod_cast sq_ _
section
variable {X Y:ℂ}
variable (X Y) in
def T (a:Q) (w:ℂ):Prop:=‖w-(K a.1+K a.2.1*X+K a.2.2.1*Y)‖≤a.2.2.2
variable (X Y) in
def U (a:M) (w:ℂ):Prop:=T X Y a.1 w∧‖K a.1.1‖≤a.2.1∧‖w-K a.1.1‖≤a.2.2
lemma Tc (k):T X Y (cs k) k:=by simp [T,cs,K,Complex.ext_iff]
lemma Ta {a b w z} (h:T X Y a w) (g:T X Y b z) (k l:ℕ):T X Y (ad k a l b) (k*w+l*z):=by
  rcases a with ⟨_,_,_,_⟩
  rcases b with ⟨_,_,_,_⟩
  simp only [T,ad,Ka] at *
  have:=norm_add_le_of_le (norm_mul_le_of_le (Complex.norm_natCast k).le h) (norm_mul_le_of_le (Complex.norm_natCast l).le g)
  push_cast
  exact (congrArg _ (by ring)).trans_le this
lemma Ts {a b w z} (h:T X Y a w) (g:T X Y b z):T X Y (sb a b) (w-z):=by
  rcases b with ⟨p,q,r,s⟩
  have:T X Y (ng p,ng q,ng r,s) (-z):=by
    simp only [T,Kn] at *
    rw [←norm_neg]
    exact (congrArg _ (by ring)).trans_le g
  have:=Ta h this 1 1
  rwa [Nat.cast_one,one_mul,one_mul,←sub_eq_add_neg] at this
lemma Ti {r:ℕ} (hX:‖X‖≤r) (hY:‖Y‖≤r) {a w} (h:T X Y a w):U X Y (ti r a) w:=by
  rcases a with ⟨_,u,v,_⟩
  refine ⟨h,nu_ _,?_⟩
  have:=norm_add_le_of_le h (norm_add_le_of_le (norm_mul_le_of_le (nu_ u) hX) (norm_mul_le_of_le (nu_ v) hY))
  refine (le_of_eq (congrArg _ ?_)).trans (this.trans_eq ?_)
  · simp only [ti]
    ring
  · simp only [ti]
    push_cast
    ring
lemma Tm {a b w z} (h:U X Y a w) (g:U X Y b z):T X Y (mm a b) (w*z):=by
  rcases a with ⟨⟨_,_,_,_⟩,_,_⟩
  rcases b with ⟨⟨_,_,_,_⟩,_,_⟩
  obtain ⟨h,i,j⟩:=h
  obtain ⟨g,k,l⟩:=g
  have:=norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le i g) (norm_mul_le_of_le k h)) (norm_mul_le_of_le j l)
  simp only [T,mm,Ka,Km]
  push_cast
  exact (congrArg _ (by ring)).trans_le this
lemma Tu {a w} (h:U X Y a w):‖w‖≤a.2.1+a.2.2:=by
  simpa using norm_add_le_of_le h.2.1 h.2.2
lemma Tl {a w} (h:U X Y a w):(lo a:ℝ)≤‖w‖:=by
  obtain ⟨-,i,j⟩:=h
  have k:((n2 a.1.1/a.2.1:ℕ):ℝ)≤‖K a.1.1‖:=by
    refine Nat.cast_div_le.trans (div_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg _) ?_)
    rw [K2,pow_two]
    gcongr
  have l:=norm_sub_norm_le (K a.1.1) w
  rw [norm_sub_rev] at l
  rw [lo]
  rcases le_total (n2 a.1.1/a.2.1) a.2.2 with h|h
  · simp [h]
  · rw [Nat.cast_sub h]
    linarith
lemma Tb {a b w z} {h:ℕ} (i:U X Y a w) (j:U X Y b z) (x:|X.re|≤h) (x':|X.im|≤h) (y:|Y.re|≤h) (y':|Y.im|≤h) (k:(w*(starRingEnd ℂ) z).im=0):¬cl h a b:=by
  rcases a with ⟨⟨c,u,v,e⟩,n,R⟩
  rcases b with ⟨⟨p,q,r,s⟩,m,S⟩
  obtain ⟨i,i1,i2⟩:=i
  obtain ⟨j,j1,j2⟩:=j
  simp only [T] at *
  have L (x:G) {Z:ℂ} (a:|Z.re|≤h) (b:|Z.im|≤h):|(K x*Z).im|≤h*l1 x:=by
    rw [l1,Nat.cast_add,re_,im_,Complex.mul_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    nlinarith [abs_nonneg (K x).re,abs_nonneg (K x).im]
  have A:=norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le i1 ((RCLike.norm_conj _).trans_le j)) (norm_mul_le_of_le ((RCLike.norm_conj _).trans_le j1) i)) (norm_mul_le_of_le i2 ((RCLike.norm_conj _).trans_le j2))
  have A:=(Complex.abs_im_le_norm _).trans A
  have B:=L (al 1 (ml (co p) u) 1 (ng (ml (co c) q))) x x'
  have C:=L (al 1 (ml (co p) v) 1 (ng (ml (co c) r))) y y'
  intro g
  rw [cl,decide_eq_true_eq,←Nat.cast_lt (α:=ℝ),im_] at g
  push_cast at g
  simp only [Ka,Km,Kn,Kc] at *
  generalize (l1 _:ℝ)=l at *
  generalize (l1 _:ℝ)=l' at *
  have E:(K c*(starRingEnd ℂ) (K p)).im=(w*(starRingEnd ℂ) z).im-((((1:ℕ):ℂ)*((starRingEnd ℂ) (K p)*K u)+((1:ℕ):ℂ)*-((starRingEnd ℂ) (K c)*K q))*X).im-((((1:ℕ):ℂ)*((starRingEnd ℂ) (K p)*K v)+((1:ℕ):ℂ)*-((starRingEnd ℂ) (K c)*K r))*Y).im-(K c*(starRingEnd ℂ) (z-(K p+K q*X+K r*Y))+(starRingEnd ℂ) (K p)*(w-(K c+K u*X+K v*Y))+(w-K c)*(starRingEnd ℂ) (z-K p)).im:=by
    simp
    ring
  rw [E,k,zero_sub] at g
  have:=(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_neg _).trans_le B) C)) A)
  linarith
end
def F (u v:ℂ):ℂ:=((5*3072^4:ℕ):ℂ)*u+((5*3072^4:ℕ):ℂ)*v-(((10*3072^3:ℕ):ℂ)*(u*v)+((1:ℕ):ℂ)*((3*3072^5:ℕ):ℂ))
def H (u v:ℂ):ℂ:=u*u*u*(((5*3072:ℕ):ℂ)*u+((5:ℕ):ℂ)*(u*v)-(((3:ℕ):ℂ)*(u*u)+((10*3072:ℕ):ℂ)*v))
def I (u v:ℂ):ℂ:=((1:ℕ):ℂ)*((3*3072^2:ℕ):ℂ)+((3:ℕ):ℂ)*(((1:ℕ):ℂ)*(u*u)+((1:ℕ):ℂ)*(v*v))-(((2:ℕ):ℂ)*(u*v)+((2*3072:ℕ):ℂ)*(((1:ℕ):ℂ)*u+((1:ℕ):ℂ)*v))
def J (u v:ℂ):ℂ:=(((1:ℕ):ℂ)*u+((1:ℕ):ℂ)*v-(3072:ℕ))*(((1:ℕ):ℂ)*((3072^2:ℕ):ℂ)+((2:ℕ):ℂ)*(u*v)-(((1:ℕ):ℂ)*(u*u)+((1:ℕ):ℂ)*(v*v)))
def B (h:ℕ) (z:ℂ):Prop:=|z.re|≤h∧|z.im|≤h
def P (n:ℕ) (x y:G):Prop:=∀u v:ℂ,B (12*2^n) (u-K x)→B (12*2^n) (v-K y)→‖u-3072‖≤3072→‖u-v‖≤3072→u.re≤v.re→u.re+v.re≤3072→(F u v*(starRingEnd ℂ) (H u v)).im=0→(F u v*(starRingEnd ℂ) (H v u)).im=0→∀D:ℝ,0≤D→(∀d,‖F u v‖≤d→‖H u v‖≤d→‖H v u‖≤d→‖F u v-H u v‖≤d→‖F u v-H v u‖≤d→‖H u v-H v u‖≤d→D≤d)→17^10*D^2<7^10*576*‖I u v‖^5∨17^15*D^3<5^15*24^3*2^20*‖J u v‖^5
lemma ou_ {h:ℕ} {x} {z:ℂ} (b:B h (z-K x)) (g:‖z‖≤3072):¬ou h x:=by
  obtain ⟨b,c⟩:=b
  intro k
  rw [ou,decide_eq_true_eq,←Nat.cast_lt (α:=ℝ)] at k
  have e (m:ℕ) {t s:ℝ} (i:(m:ℝ)=|s|) (j:|t-s|≤h):((m-h:ℕ):ℝ)^2≤t^2:=by
    rw [←sq_abs t]
    gcongr
    rcases le_total m h with o|o
    · simp [o]
    · rw [Nat.cast_sub o,i]
      linarith [abs_sub_abs_le_abs_sub s t,abs_sub_comm s t]
  have:=e _ (re_ x) b
  have:=e _ (im_ x) c
  have:=pow_le_pow_left₀ (norm_nonneg _) g 2
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at this
  push_cast at k
  linarith
lemma fl {α} (f:α→ℕ) (l:List α):∀a∈l,f a≤l.foldr (fun a m=>max (f a) m) 0:=by
  induction l with
  | nil=>simp
  | cons b l i=>
    intro a h
    rcases List.mem_cons.1 h with rfl|h
    exacts [le_max_left _ _,(i a h).trans (le_max_right _ _)]
lemma ck {n x y} (h:ce n x y):P n x y:=by
  intro u v a b c d e f g i D D0 j
  have bx {z} (h:B (12*2^n) z):‖z‖≤(17*2^n:ℕ):=by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    obtain ⟨h,k⟩:=h
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have:=sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
    have:=sq_le_sq' (neg_le_of_abs_le k) (le_of_abs_le k)
    push_cast at *
    nlinarith [sq_nonneg ((2:ℝ)^n)]
  have X:=bx a
  have Y:=bx b
  have hu:U (u-K x) (v-K y) ((x,(1,0,0,0),(0,0,0,0),0),nu x,17*2^n) u:=⟨by simp [T,K,Complex.ext_iff],nu_ _,X⟩
  have hv:U (u-K x) (v-K y) ((y,(0,0,0,0),(1,0,0,0),0),nu y,17*2^n) v:=⟨by simp [T,K,Complex.ext_iff],nu_ _,Y⟩
  have hq:=Ti X Y (Tm hu hv)
  have hp:=Ti X Y (Tm hu hu)
  have hs:=Ti X Y (Tm hv hv)
  have ha:=Ti X Y (Ts (Ta hu.1 hv.1 (5*3072^4) (5*3072^4)) (Ta hq.1 (Tc (3*3072^5)) (10*3072^3) 1))
  have hb:=Ti X Y (Tm (Ti X Y (Tm hp hu)) (Ti X Y (Ts (Ta hu.1 hq.1 (5*3072) 5) (Ta hp.1 hv.1 3 (10*3072)))))
  have hc:=Ti X Y (Tm (Ti X Y (Tm hs hv)) (Ti X Y (Ts (Ta hv.1 (mul_comm u v▸hq.1) (5*3072) 5) (Ta hs.1 hu.1 3 (10*3072)))))
  have hS:=Ta hp.1 hs.1 1 1
  simp only [ce,Bool.or_eq_true] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h
  · refine (ou_ ?_ c h).elim
    convert a using 1
    rw [Ka]
    simp [K,Complex.ext_iff]
    ring
  · refine (ou_ ?_ d h).elim
    rw [Ka,Kn]
    obtain ⟨a,a'⟩:=a
    obtain ⟨b,b'⟩:=b
    constructor
    · refine (congrArg _ ?_).trans_le (((abs_sub _ _).trans (add_le_add a b)).trans_eq ?_)
      · simp;ring
      · push_cast;ring
    · refine (congrArg _ ?_).trans_le (((abs_sub _ _).trans (add_le_add a' b')).trans_eq ?_)
      · simp;ring
      · push_cast;ring
  · rw [decide_eq_true_eq,←Nat.cast_lt (α:=ℝ)] at h
    have a:=(abs_le.1 a.1).1
    have b:=(abs_le.1 b.1).2
    simp only [K,Complex.sub_re] at a b
    push_cast at *
    linarith
  · rw [decide_eq_true_eq,←Nat.cast_lt (α:=ℝ)] at h
    have a:=(abs_le.1 a.1).1
    have b:=(abs_le.1 b.1).1
    simp only [K,Complex.sub_re] at a b
    push_cast at *
    linarith
  · exact (Tb ha hb a.1 a.2 b.1 b.2 g h).elim
  · exact (Tb ha hc a.1 a.2 b.1 b.2 i h).elim
  all_goals
    rw [decide_eq_true_eq] at h
    generalize hd:bd _ _ _ _=d at h
    have o {a w} (h:T (u-K x) (v-K y) a w) (m:a∈_):‖w‖≤d:=(Tu (Ti X Y h)).trans (by exact_mod_cast (fl (fun a=>(ti (17*2^n) a).2.1+(ti (17*2^n) a).2.2) _ a m).trans_eq hd)
    have j:D≤d:=j _ (o ha.1 (by simp)) (o hb.1 (by simp)) (o hc.1 (by simp)) (o (Ts ha.1 hb.1) (by simp)) (o (Ts ha.1 hc.1) (by simp)) (o (Ts hb.1 hc.1) (by simp))
    rify at h
  · refine .inl (lt_of_le_of_lt ?_ (h.trans_le ?_))
    · gcongr
    · have:=Tl (Ti X Y (Ts (Ta (Tc (3*3072^2)) hS 1 3) (Ta hq.1 (Ta hu.1 hv.1 1 1) 2 (2*3072))))
      gcongr
      exact this
  · refine .inr (lt_of_le_of_lt ?_ (h.trans_le ?_))
    · gcongr
    · have:=Tl (Ti X Y (Tm (Ti X Y (Ts (Ta hu.1 hv.1 1 1) (Tc 3072))) (Ti X Y (Ts (Ta (Tc (3072^2)) hq.1 1 2) hS))))
      gcongr
      exact this
lemma sp {n x y} (h:∀a∈L n,∀b∈L n,P (n-1) (al 1 x 1 a) (al 1 y 1 b)):P n x y:=by
  have q {z x} (b:B (12*2^n) (z-K x)):∃a∈L n,B (12*2^(n-1)) (z-K (al 1 x 1 a)):=by
    have e:((12*2^n:ℕ):ℝ)≤2*(12*2^(n-1):ℕ):=by
      norm_cast
      rcases n with _|n
      · simp
      · rw [pow_succ,Nat.add_sub_cancel]
        omega
    simp only [L]
    generalize 12*2^(n-1)=h at *
    obtain ⟨b,c⟩:=b
    replace b:=abs_le.1 (b.trans e)
    replace c:=abs_le.1 (c.trans e)
    simp only [List.exists_mem_cons_iff,B,Ka,abs_le]
    simp [K] at *
    rcases le_total 0 (z.re-(x.1-x.2.1)) with l|l<;>rcases le_total 0 (z.im-(x.2.2.1-x.2.2.2)) with m|m
    · left;constructor<;>constructor<;>linarith
    · right;left;constructor<;>constructor<;>linarith
    · right;right;left;constructor<;>constructor<;>linarith
    · right;right;right;constructor<;>constructor<;>linarith
  intro u v a b
  obtain ⟨s,e,a⟩:=q a
  obtain ⟨t,f,b⟩:=q b
  exact h s e t f u v a b
lemma go_ (k):∀{n x y},go k n x y→P n x y:=by
  induction k with
  | zero=>exact ck
  | succ k i=>
    intro n x y h
    rw [go,Bool.or_eq_true] at h
    exact h.elim ck fun h=>sp fun a e b f=>i (List.all_eq_true.1 (List.all_eq_true.1 h a e) b f)
lemma fin {n x y} (h:P n x y) (u v:ℂ) (a:B (12*2^n) (3072*u-K x)) (b:B (12*2^n) (3072*v-K y)) (c:‖u-1‖≤1) (d:‖u-v‖≤1) (e:u.re≤v.re) (f:u.re+v.re≤1) (g:∃b a:ℂ,({0,(-3+5*(u+v)-10*u*v)/12,u^3*(-3*u^2+5*(u+u*v)-10*v)/12,v^3*(-3*v^2+5*(v+v*u)-10*u)/12}:Set ℂ)⊆Set.range (fun t:ℝ=>b+a*(t:ℂ))):17/16*(Metric.diam ({0,(-3+5*(u+v)-10*u*v)/12,u^3*(-3*u^2+5*(u+u*v)-10*v)/12,v^3*(-3*v^2+5*(v+v*u)-10*u)/12}:Set ℂ)/2)^(1/5:ℝ) < max (7/4*√‖(-(2+2*(v-u)^2+(u+v-1)^2)/16:ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32:ℂ)‖^(1/3:ℝ)):=by
  obtain ⟨m,hm⟩:∃m:ℝ,m=12*3072^5:=⟨_,rfl⟩
  have m0:0 < m:=by rw [hm];norm_num
  have E:F (3072*u) (3072*v)=m*((-3+5*(u+v)-10*u*v)/12):=by rw [F,hm];push_cast;ring
  have L (u v:ℂ):H (3072*u) (3072*v)=m*(u^3*(-3*u^2+5*(u+u*v)-10*v)/12):=by rw [H,hm];push_cast;ring
  have M:‖I (3072*u) (3072*v)‖=16*3072^2*‖(-(2+2*(v-u)^2+(u+v-1)^2)/16:ℂ)‖:=by
    rw [show I (3072*u) (3072*v)=(-(16*3072^2):ℝ)*(-(2+2*(v-u)^2+(u+v-1)^2)/16) by rw [I];push_cast;ring,norm_mul,Complex.norm_real]
    norm_num
  have N:‖J (3072*u) (3072*v)‖=32*3072^3*‖((u+v-1)*(1-(v-u)^2)/32:ℂ)‖:=by
    rw [show J (3072*u) (3072*v)=(32*3072^3:ℝ)*((u+v-1)*(1-(v-u)^2)/32) by rw [J];push_cast;ring,norm_mul,Complex.norm_real]
    norm_num
  have s (z:ℂ):‖3072*z‖=3072*‖z‖:=by simp
  have h:=h (3072*u) (3072*v) a b (by rw [show (3072*u-3072:ℂ)=3072*(u-1) by ring,s];linarith) (by rw [←mul_sub,s];linarith) (by simpa) (by simp;linarith)
  rw [E,L,L,M,N] at h
  generalize (-3+5*(u+v)-10*u*v)/12=p at *
  generalize u^3*(-3*u^2+5*(u+u*v)-10*v)/12=q at *
  generalize v^3*(-3*v^2+5*(v+v*u)-10*u)/12=r at *
  have X0:=norm_nonneg (-(2+2*(v-u)^2+(u+v-1)^2)/16:ℂ)
  have Y0:=norm_nonneg ((u+v-1)*(1-(v-u)^2)/32:ℂ)
  generalize ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16:ℂ)‖=X at *
  generalize ‖((u+v-1)*(1-(v-u)^2)/32:ℂ)‖=Y at *
  obtain ⟨b,a,g⟩:=g
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_range] at g
  obtain ⟨⟨t,g⟩,⟨t1,h1⟩,⟨t2,h2⟩,⟨t3,h3⟩⟩:=g
  have w (s t:ℝ) {p q:ℂ} (h:b+a*s=p) (k:b+a*t=q):((m:ℂ)*p*(starRingEnd ℂ) ((m:ℂ)*q)).im=0:=by
    rw [←h,←k,eq_neg_of_add_eq_zero_left g]
    simp
    ring
  have h:=h (w _ _ h1 h2) (w _ _ h1 h3) (m*Metric.diam {0,p,q,r}) (mul_nonneg m0.le Metric.diam_nonneg) (fun d a b c e f g=>by
    simp only [←mul_sub,norm_mul,Complex.norm_real] at *
    rw [Real.norm_of_nonneg m0.le,←le_div_iff₀' m0] at *
    refine Metric.diam_le_of_forall_dist_le ((norm_nonneg _).trans a) fun x i y j=>?_
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
    rcases i with rfl|rfl|rfl|rfl<;>rcases j with rfl|rfl|rfl|rfl<;>first|rw [dist_self];exact (norm_nonneg _).trans a|simpa [dist_eq_norm]|rw [dist_comm,dist_eq_norm];assumption)
  have D0:=Metric.diam_nonneg (s:={0,p,q,r})
  generalize Metric.diam {0,p,q,r}=D at *
  rw [lt_max_iff]
  rw [hm] at h
  refine h.imp (fun h=>lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_) fun h=>lt_of_pow_lt_pow_left₀ 15 (by positivity) ?_
  · rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (by positivity),show √X^10=(√X^2)^5 by ring,Real.sq_sqrt X0]
    norm_num
    linarith
  · rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity)]
    norm_num
    linarith
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b:P 6 (2304,0,768,0) (768,0,0,2304)∧P 6 (2304,0,768,0) (768,0,0,768)∧P 6 (2304,0,768,0) (2304,0,0,2304)∧P 6 (2304,0,768,0) (2304,0,0,768)∧P 6 (2304,0,2304,0) (768,0,0,2304)∧P 6 (2304,0,2304,0) (768,0,0,768)∧P 6 (2304,0,2304,0) (2304,0,0,2304)∧P 6 (2304,0,2304,0) (2304,0,0,768):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>repeat' first|exact go_ 2 (by decide +kernel)|(apply sp;intro a i b j;fin_cases i<;>fin_cases j)
end A
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4:=by
  rintro u v ⟨_,a,_,_,b,c,_⟩ d e _ ⟨_,_,_,_,_,_,_,_⟩
  have k {x y} (h:A.P 6 x y) i j:=A.fin h u v i j a b d e c
  (rcases le_total (3072*u.im) (1536) with _|_<;>rcases le_total (3072*v.re) (1536) with _|_<;>rcases le_total (3072*v.im) (-1536) with _|_)<;>[apply k A.b.1;apply k A.b.2.1;apply k A.b.2.2.1;apply k A.b.2.2.2.1;apply k A.b.2.2.2.2.1;apply k A.b.2.2.2.2.2.1;apply k A.b.2.2.2.2.2.2.1;apply k A.b.2.2.2.2.2.2.2]<;>constructor<;>rw [abs_le]<;>simp [A.K]<;>constructor<;>linarith
