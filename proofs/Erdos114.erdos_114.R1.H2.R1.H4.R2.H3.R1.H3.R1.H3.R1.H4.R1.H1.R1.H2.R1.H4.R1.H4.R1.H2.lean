import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- This version stores no tables: the kernel recomputes interval bounds and finds the certified heights.

open MeasureTheory Real Finset
namespace A
abbrev Q:=ℤ×ℕ
def Z:ℕ:=1152921504606846976
def In (x:ℝ) (a:Q):=|x*Z-a.1|≤a.2
def ad (a b:Q):Q:=(a.1.add b.1,a.2.add b.2)
def ne (a:Q):Q:=(-a.1,a.2)
def k (n:ℤ):Q:=(n*Z,0)
def ml (a b:Q):Q:=((a.1.mul b.1).ediv Z,(((a.1.natAbs.mul b.2).add (a.2.mul (b.1.natAbs.add b.2))).div Z).add 2)
variable {x y u v:ℝ} {a b:Q}
lemma ad_ (h:In x a) (g:In y b):In (x+y) (ad a b):=by
  rw [In,abs_le] at *
  simp only [ad,Int.add_def,Nat.add_eq]
  push_cast
  constructor<;>linarith [h.1,h.2,g.1,g.2]
lemma ne_ (h:In x a):In (-x) (ne a):=by
  rw [In,abs_le] at *
  simp only [ne]
  push_cast
  constructor<;>linarith [h.1,h.2]
lemma sb_ (h:In x a) (g:In y b):In (x-y) (ad a (ne b)):=ad_ h (ne_ g)
lemma k_ (n:ℤ):In n (k n):=by simp [In,k]
lemma ml_ (h:In x a) (g:In y b):In (x*y) (ml a b):=by
  have z:(0:ℝ)<Z:=by norm_num [Z]
  have e:|x*Z*(y*Z)-a.1*b.1|≤|(a.1:ℝ)| *b.2+a.2*(|(b.1:ℝ)|+b.2):=by
    rw [show x*Z*(y*Z)-a.1*b.1=a.1*(y*Z-b.1)+(x*Z-a.1)*(b.1+(y*Z-b.1)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    gcongr
    · exact g
    · exact h
    · exact (abs_add_le _ _).trans (add_le_add_right g _)
  have p:=Int.emod_add_mul_ediv (a.1*b.1) Z
  have q:=Int.emod_nonneg (a.1*b.1) (b:=Z) (by decide)
  have t:=Int.emod_lt_of_pos (a.1*b.1) (b:=Z) (by decide)
  have r:=(Nat.lt_div_mul_add (a:=a.1.natAbs*b.2+a.2*(b.1.natAbs+b.2)) (b:=Z) (by decide)).le
  rw [abs_le] at e
  rw [In,abs_le]
  rw [show ml a b=(a.1*b.1/Z,(a.1.natAbs*b.2+a.2*(b.1.natAbs+b.2))/Z+2) from rfl]
  dsimp only
  generalize _/Z=R at *
  generalize _/(Z:ℤ)=L at *
  rify at p q t r
  push_cast
  constructor<;>refine le_of_mul_le_mul_right ?_ z<;>linarith [e.1,e.2]
def nf {α:Type} (n:ℕ) (f:ℕ→α):α:=n.rec (f 0) fun m _=>f m.succ
lemma nf_ {α} (n) (f:ℕ→α):nf n f=f n:=by cases n<;>rfl
def fo {α:Type} (z:ℤ) (f:ℤ→α):α:=match z with|.ofNat n=>nf n fun n=>f (.ofNat n)|.negSucc n=>nf n fun n=>f (.negSucc n)
lemma fo_ {α} (z) (f:ℤ→α):fo z f=f z:=match z with|.ofNat n=>nf_ n fun n=>f (.ofNat n)|.negSucc n=>nf_ n fun n=>f (.negSucc n)
def fq {α:Type} (a:Q) (f:Q→α):α:=fo a.1 fun x=>nf a.2 fun r=>f (x,r)
lemma fq_ {α} (a) (f:Q→α):fq a f=f a:=by rw [fq,fo_,nf_]
open Polynomial in
lemma rl (M:Multiset ℝ):∃S Q:ℝ,∀p,p=(M.map fun a=>X-C a).prod*X^2→(∀j>M.card+2,p.coeff j=0)∧p.coeff (M.card+2)=1∧p.coeff (M.card+1)=-S∧S^2-2*p.coeff M.card=Q∧(∀t,0≤Q-2*t*S+M.card*t^2)∧∀a>0,p.coeff 2^2≤a^M.card*Real.exp (Q/a-M.card):=by
  induction M using Multiset.induction with
  | empty=>exact ⟨0,0,by simp +contextual [coeff_X_pow];omega⟩
  | cons x M h=>
    obtain ⟨S,Q,h⟩:=h
    refine ⟨S+x,Q+x^2,?_⟩
    rintro _ rfl
    obtain ⟨a,b,c,d,e,f⟩:=h _ rfl
    have o:((M.map fun a=>X-C a).prod*X^2).coeff 1=0:=by simp [coeff_mul_X_pow']
    rw [Multiset.map_cons,Multiset.prod_cons,mul_assoc,mul_comm,Multiset.card_cons]
    refine ⟨fun j i=>?_,?_,?_,?_,fun t=>?_,fun r i=>?_⟩
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_lt i
      rw [coeff_mul_X_sub_C,a _ (by omega),a _ (by omega)]
      ring
    · rw [show M.card+1+2=M.card+2+1 by ring,coeff_mul_X_sub_C,a (M.card+2+1) (by omega),b]
      ring
    · rw [coeff_mul_X_sub_C,b,c]
      ring
    · rw [coeff_mul_X_sub_C,c]
      linarith
    · push_cast
      linarith [e t,sq_nonneg (x-t)]
    · rw [coeff_mul_X_sub_C,o,show (0-_*x)^2=x^2*(((M.map fun a=>X-C a).prod*X^2).coeff 2)^2 by ring]
      have:x^2≤r*Real.exp (x^2/r-1):=by
        have:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x^2/r-1)) i.le
        rwa [sub_add_cancel,mul_div_cancel₀ _ i.ne'] at this
      refine (mul_le_mul this (f r i) (sq_nonneg _) (by positivity)).trans_eq ?_
      rw [show (Q+x^2)/r-(M.card+1:ℕ)=(x^2/r-1)+(Q/r-M.card) by push_cast;ring,Real.exp_add]
      ring
open Polynomial in
lemma ns {S:ℝ[X]} {v c h b A x T D:ℝ} (z:∀j>5,S.coeff j=0) (e5:S.coeff 5=v) (e4:S.coeff 4=5*h*c) (e3:S.coeff 3=b-10*h^2*v) (cs:c^2+v^2=1) (x0:0<x) (xs:x≤|v|) (a:-(2*v*b)≤A) (t:20*h^2+A<0∨5*h^2*(5-x^2)+A<T∧0<D∧D≤|S.coeff 0|∧T^5<5^5*x^8*D^2):¬S.Splits:=by
  intro p
  have v0:v≠0:=abs_pos.1 (x0.trans_le xs)
  have n:S.natDegree=5:=natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 z) (e5.trans_ne v0)
  have k:=p.natDegree_eq_card_roots
  have q:=p.eq_prod_roots
  rw [leadingCoeff,n,e5] at q
  obtain ⟨E,Q,r⟩:=rl S.roots
  obtain ⟨-,-,r4,r3,g,f⟩:=r _ rfl
  rw [←k,n] at *
  have C (j):S.coeff j=v*((S.roots.map fun a=>X-C a).prod*X^2).coeff (j+2):=by
    conv_lhs=>rw [q]
    rw [coeff_C_mul,coeff_mul_X_pow]
  rw [C] at e4 e3
  have e0:=C 0
  norm_num at *
  rw [r4] at e4
  have x2:x^2≤v^2:=sq_le_sq' (by linarith [abs_nonneg v]) xs|>.trans_eq (sq_abs v)
  have hQ:v^2*Q=25*h^2*c^2-2*v*(b-10*h^2*v):=by rw [←e3,←r3];linear_combination (-v*E+5*h*c)*e4
  rcases t with t|⟨t,d,l,u⟩
  · have:=mul_nonneg (sq_nonneg v) (g (-(h*c/v)))
    have:v^2*(Q-2*-(h*c/v)*E+5*(-(h*c/v))^2)=v^2*Q-5*h^2*c^2:=by
      field_simp
      linear_combination (-2*h*c)*e4
    nlinarith
  · have w:v^2*Q<T:=by nlinarith [sq_nonneg h]
    have:0≤Q:=by simpa using g 0
    have T0:0<T:=(by positivity:0≤v^2*Q).trans_lt w
    have:=f (T/(5*v^2)) (by positivity)
    have i:Real.exp (Q/(T/(5*v^2))-5)≤1:=Real.exp_le_one_iff.2 (by rw [sub_nonpos,div_le_iff₀ (by positivity),show 5*(T/(5*v^2))=T/v^2 by field_simp,le_div_iff₀ (by positivity)];linarith)
    have:=this.trans (mul_le_of_le_one_right (by positivity) i)
    have j:S.coeff 0^2*(5^5*v^8)≤T^5:=by
      rw [e0,mul_pow]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (sq_nonneg v)) (by positivity)).trans_eq ?_
      field_simp
    have:x^8≤v^8:=by nlinarith [pow_le_pow_left₀ (sq_nonneg x) x2 4]
    have:D^2≤S.coeff 0^2:=(pow_le_pow_left₀ d.le l 2).trans_eq (sq_abs _)
    have:5^5*x^8*D^2≤S.coeff 0^2*(5^5*v^8):=by
      rw [mul_comm]
      gcongr
    linarith
open Polynomial in
noncomputable def SS (F:ℂ[X]) (θ h:ℝ):ℝ[X]:=.ofFinsupp ⟨(taylor ((h:ℂ)*Complex.I) (C ((6:ℂ)⁻¹)*hasseDeriv 1 (F.comp (C (Complex.exp ((θ:ℂ)*Complex.I))*X)))).toFinsupp.coeff.mapRange Complex.im (by simp)⟩
open Polynomial in
lemma cf {F:ℂ[X]} (M:F.Monic) (d:F.natDegree=6) (f5:F.coeff 5=0) (θ h:ℝ) {e:ℂ} (o:Complex.exp ((θ:ℂ)*Complex.I)=e):(∀j>5,(SS F θ h).coeff j=0)∧(SS F θ h).coeff 5=(e^6).im∧(SS F θ h).coeff 4=5*h*(e^6).re∧(SS F θ h).coeff 3=4/6*(F.coeff 4*e^4).im-10*h^2*(e^6).im∧(SS F θ h).coeff 0=1/6*(F.coeff 1*e^1).im+(-(h^2)^1*(3/6*(F.coeff 3*e^3).im))+h*((h^2)^2*(6/6*(e^6).re)+-(h^2)^1*(4/6*(F.coeff 4*e^4).re)+(h^2)^0*(2/6*(F.coeff 2*e^2).re)):=by
  have E (z):eval z (derivative F)=6*z^5+4*F.coeff 4*z^3+3*F.coeff 3*z^2+2*F.coeff 2*z^1+1*F.coeff 1*z^0:=by
    have E:=F.as_sum_range_C_mul_X_pow
    have l:F.coeff 6=1:=by rw [←d];exact M
    rw [d] at E
    simp only [sum_range_succ,range_zero,sum_empty,l,f5] at E
    conv_lhs=>rw [E]
    simp
    ring
  have P:taylor ((h:ℂ)*Complex.I) (C ((6:ℂ)⁻¹)*hasseDeriv 1 (F.comp (C e*X)))=C (1*(h*Complex.I)^0*(e^6))*X^5+C (5*(h*Complex.I)^1*(e^6))*X^4+C (10*(h*Complex.I)^2*(e^6)+1*(h*Complex.I)^0*(4/6*(F.coeff 4*e^4)))*X^3+C (10*(h*Complex.I)^3*(e^6)+3*(h*Complex.I)^1*(4/6*(F.coeff 4*e^4))+1*(h*Complex.I)^0*(3/6*(F.coeff 3*e^3)))*X^2+C (5*(h*Complex.I)^4*(e^6)+3*(h*Complex.I)^2*(4/6*(F.coeff 4*e^4))+2*(h*Complex.I)^1*(3/6*(F.coeff 3*e^3))+1*(h*Complex.I)^0*(2/6*(F.coeff 2*e^2)))*X^1+C (1*(h*Complex.I)^5*(e^6)+1*(h*Complex.I)^3*(4/6*(F.coeff 4*e^4))+1*(h*Complex.I)^2*(3/6*(F.coeff 3*e^3))+1*(h*Complex.I)^1*(2/6*(F.coeff 2*e^2))+1*(h*Complex.I)^0*(1/6*(F.coeff 1*e^1)))*X^0:=Polynomial.funext fun z=>by
    simp [taylor_eval,hasseDeriv_one,derivative_comp,E]
    ring
  have c (j):(SS F θ h).coeff j=((C (1*(h*Complex.I)^0*(e^6))*X^5+C (5*(h*Complex.I)^1*(e^6))*X^4+C (10*(h*Complex.I)^2*(e^6)+1*(h*Complex.I)^0*(4/6*(F.coeff 4*e^4)))*X^3+C (10*(h*Complex.I)^3*(e^6)+3*(h*Complex.I)^1*(4/6*(F.coeff 4*e^4))+1*(h*Complex.I)^0*(3/6*(F.coeff 3*e^3)))*X^2+C (5*(h*Complex.I)^4*(e^6)+3*(h*Complex.I)^2*(4/6*(F.coeff 4*e^4))+2*(h*Complex.I)^1*(3/6*(F.coeff 3*e^3))+1*(h*Complex.I)^0*(2/6*(F.coeff 2*e^2)))*X^1+C (1*(h*Complex.I)^5*(e^6)+1*(h*Complex.I)^3*(4/6*(F.coeff 4*e^4))+1*(h*Complex.I)^2*(3/6*(F.coeff 3*e^3))+1*(h*Complex.I)^1*(2/6*(F.coeff 2*e^2))+1*(h*Complex.I)^0*(1/6*(F.coeff 1*e^1)))*X^0:ℂ[X]).coeff j).im:=by rw [←P,←o];rfl
  simp only [c]
  refine ⟨fun j i=>?_,?_,?_,?_,?_⟩
  · simp only [coeff_add,coeff_C_mul,coeff_X_pow,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,if_false,mul_zero,add_zero,Complex.zero_im]
  all_goals
    generalize e^6=w,F.coeff 4*e^4=w4,F.coeff 3*e^3=w3,F.coeff 2*e^2=w2,F.coeff 1*e^1=w1
    simp only [coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num [pow_succ]
    try ring
abbrev CC:=Q×Q
abbrev Di (x:ℝ) (a:CC):=In (cos x) a.1∧In (sin x) a.2
def dm (a b:CC):CC:=fq (ad (ml a.1 b.1) (ne (ml a.2 b.2))) fun x=>fq (ad (ml a.2 b.1) (ml a.1 b.2)) fun y=>(x,y)
variable {c d:CC}
lemma dm_ (h:Di x c) (g:Di y d):Di (x+y) (dm c d):=by
  rw [dm,fq_,fq_,Di,cos_add,sin_add]
  exact ⟨sb_ (ml_ h.1 g.1) (ml_ h.2 g.2),ad_ (ml_ h.2 g.1) (ml_ h.1 g.2)⟩
def R (a b:CC) (n:ℕ):CC:=n.rec a fun _ r=>dm r b
lemma R_ (h:Di x c) (g:Di y d) (n:ℕ):Di (x+n*y) (R c d n):=by
  induction n with
  | zero=>simpa [R]
  | succ n j=>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact dm_ j g
def o:CC:=(k 1,k 0)
lemma o_:Di 0 o:=by simp [Di,In,o,k]
def b1:CC:=((1152919093108002410,1060830),(2358077606590414,1060830))
def W (n:ℕ):CC:=nf (n/64) fun x=>R (R o (R o b1 64) x) b1 (n%64)
noncomputable abbrev U:=π/1536
lemma W_ (n:ℕ):Di (n*U) (W n):=by
  have u:Di U b1:=by
    have l:=pi_gt_d20
    have r:=pi_lt_d20
    have p:0<U:=by positivity
    have m:U<0.00204530771718085497396:=by rw [U];linarith
    have n:0.00204530771718085497196<U:=by rw [U];linarith
    have a:=abs_le.1 (cos_bound (x:=U) (by rw [abs_of_pos p];linarith))
    have b:=abs_le.1 (sin_bound (x:=U) (by rw [abs_of_pos p];linarith))
    rw [abs_of_pos p] at a b
    generalize U=q at *
    have c:q^2<0.00204530771718085497396^2:=by gcongr
    have d:0.00204530771718085497196^2<q^2:=by gcongr
    have e:q^3<0.00204530771718085497396^3:=by gcongr
    have f:0.00204530771718085497196^3<q^3:=by gcongr
    have g:q^4<0.00204530771718085497396^4:=by gcongr
    have h:q^5<0.00204530771718085497396^5:=by gcongr
    constructor<;>rw [In,abs_le]<;>constructor<;>simp only [Z,b1]<;>push_cast<;>linarith
  convert R_ (R_ o_ (R_ o_ u 64) (n/64)) u (n%64) using 1
  swap
  · exact nf_ _ _
  have:(n:ℝ)=64*(n/64:ℕ)+(n%64:ℕ):=by exact_mod_cast (Nat.div_add_mod n 64).symm
  rw [this]
  push_cast
  ring
def lo (a:Q):ℤ:=a.1-a.2
lemma lo_ (h:In x a):(lo a:ℝ)≤x*Z:=by
  rw [lo]
  push_cast
  linarith [abs_le.1 h]
def aa (a:Q):Q:=(a.1.natAbs,a.2)
lemma aa_ (h:In x a):In |x| (aa a):=by
  have z:|(Z:ℝ)|=Z:=abs_of_nonneg (Nat.cast_nonneg _)
  refine le_trans ?_ h
  rw [aa]
  push_cast
  rw [←z,←abs_mul,z]
  exact abs_abs_sub_abs_le _ _
def sl (a b:CC):ℕ:=(lo (ad (ml (aa a.2) b.1) (ne (ml (aa a.1) b.2)))).toNat
lemma tr {w t:ℝ} (h:|t|≤w) (p:w≤π/2):cos w≤cos t∧|sin t|≤ sin w:=by
  have:=abs_nonneg t
  constructor
  · rw [←cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi this (by linarith) h
  · rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) p h
lemma sl_ {w:ℝ} (h:Di x c) (g:Di w d) (l:|y-x|≤w) (p:w≤π/2):(sl c d:ℝ)≤|sin y| *Z:=by
  have:=lo_ (sb_ (ml_ (aa_ h.2) g.1) (ml_ (aa_ h.1) g.2))
  obtain ⟨u,v⟩:=tr l p
  have i:|sin x| *cos w-|cos x| *sin w≤|sin y|:=by
    have e:=sin_add x (y-x)
    rw [add_sub_cancel] at e
    have:=abs_sub_abs_le_abs_sub (sin x*cos (y-x)) (-(cos x*sin (y-x)))
    rw [sub_neg_eq_add,←e,abs_neg,abs_mul,abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left (u.trans (le_abs_self _)) (abs_nonneg (sin x)),mul_le_mul_of_nonneg_left v (abs_nonneg (cos x))]
  have z:(0:ℝ)≤Z:=Nat.cast_nonneg _
  rw [sl,←Int.cast_natCast,Int.toNat_eq_max]
  push_cast
  exact max_le (this.trans (by gcongr)) (by positivity)
def cl (a b:CC):ℤ:=
  let s:=ne (ml (aa a.2) b.2)
  min (lo (ad (ml a.1 b.1) s)) (lo (ad a.1 s))
lemma cl_ {w:ℝ} (h:Di x c) (g:Di w d) (l:|y-x|≤w) (p:w≤π/2):(cl c d:ℝ)≤cos y*Z:=by
  have s:=ml_ (aa_ h.2) g.2
  have q:=lo_ (sb_ (ml_ h.1 g.1) s)
  have r:=lo_ (sb_ h.1 s)
  obtain ⟨u,v⟩:=tr l p
  have z:(0:ℝ)≤Z:=Nat.cast_nonneg _
  have e:=cos_add x (y-x)
  rw [add_sub_cancel] at e
  have t:=(le_abs_self (sin x*sin (y-x))).trans_eq (abs_mul _ _)
  have t:=t.trans (mul_le_mul_of_nonneg_left v (abs_nonneg _))
  rw [cl]
  push_cast
  rcases le_total 0 (cos x) with j|j
  · exact (min_le_left _ _).trans (q.trans (by gcongr;linarith [mul_le_mul_of_nonneg_left u j]))
  · exact (min_le_right _ _).trans (r.trans (by gcongr;linarith [mul_le_mul_of_nonpos_left (cos_le_one (y-x)) j]))
def L:ℕ:=1024
def Tk (X:ℕ) (A:ℤ) (k:ℕ):ℤ:=30000*k^2*(5*Z^2-X^2)+A*Z*L^2+1
def Dk (Y e k:ℕ):ℤ:=(Y*L^5:ℕ)-(Z*(1800*k^2*L^3+e*(1572*k^1*L^4+3000*k^3*L^2+6000*k^5*L^0)):ℕ)
def tt (X Y a b e k:ℕ):Bool:=(Nat.blt 0 X).and (nf (k.mul k) fun j=>(((j.mul 138350580552821637120000).add (a.mul 1048576)).blt (b.mul 1048576)).or (nf (Nat.mul 1152921504606846976 ((j.mul 1932735283200).add (e.mul (k.mul (Nat.add 1728432278863872 (j.mul (Nat.add 3145728000 (j.mul 6000)))))))) fun s=>nf (Y.mul 1125899906842624) fun P=>(s.blt P).and (((((((j.mul 30000).mul (Nat.sub 6646139978924579364519035301401722880 (X.mul X))).add (a.mul 1208925819614629174706176)).add 1).sub (b.mul 1208925819614629174706176)).pow 5).blt ((Nat.mul 675000000000000 (X.pow 8)).mul ((P.sub s).pow 2)))))
lemma tn {X Y a b e k:ℕ} (h:tt X Y a b e k):0<X∧((120000*k^2*Z+(a-b)*L^2:ℤ)<0∨0<Dk Y e k∧∃T:ℕ,Tk X (a-b) k≤T∧(T^5:ℤ)<675000000000000*X^8*Dk Y e k^2):=by
  simp only [tt,nf_,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq] at h
  refine ⟨h.1,h.2.imp (fun h=>?_) fun h=>?_⟩
  · zify at h
    simp only [Z,L]
    push_cast
    linarith
  · have E:Dk Y e k=((Y*1125899906842624-(1152921504606846976*(k*k*1932735283200+e*(k*(1728432278863872+k*k*(3145728000+k*k*6000))))):ℕ):ℤ):=by
      rw [Nat.cast_sub h.1.le,Dk]
      simp only [Z,L]
      push_cast
      ring
    refine ⟨by rw [E];exact_mod_cast Nat.sub_pos_of_lt h.1,_,?_,by rw [E];exact_mod_cast h.2⟩
    have v (N M:ℕ):(N:ℤ)-M≤(N-M:ℕ):=by omega
    have:(5*Z^2-X^2:ℤ)≤(6646139978924579364519035301401722880-X*X:ℕ):=le_trans (by simp only [Z];push_cast;linarith) (v _ _)
    have:=mul_le_mul_of_nonneg_left this (show (0:ℤ)≤k*k*30000 by positivity)
    generalize (6646139978924579364519035301401722880-X*X:ℕ)=w at *
    rw [Tk]
    simp only [Z,L] at *
    refine le_trans ?_ (v _ _)
    push_cast at *
    linarith
lemma bb {w c t T r:ℝ} (h:|w|≤c) (a:0≤t) (b:t≤T) (e:0≤r) (i):|t^i*(r*w)|≤T^i*(r*c):=by
  rw [abs_mul,abs_mul,abs_of_nonneg e,abs_of_nonneg (pow_nonneg a i)]
  have:=a.trans b
  gcongr
lemma al {X D T q z L:ℝ} (a:0<q) (b:0<z) (c:0<L) (h:T^5<3125*q^3*X^8*D^2):(T/(q*z^2*L^2))^5<5^5*(X/z)^8*(D/(q*z*L^5))^2:=by
  have:5^5*(X/z)^8*(D/(q*z*L^5))^2=3125*q^3*X^8*D^2/(q*z^2*L^2)^5:=by
    field_simp
    ring
  rw [this,div_pow]
  gcongr
lemma tt_ {F:Polynomial ℂ} (M:F.Monic) (d:F.natDegree=6) (f5:F.coeff 5=0) (c2:‖F.coeff 2‖≤786/1000) (c3:‖F.coeff 3‖≤600/1000) (c4:‖F.coeff 4‖≤750/1000) {θ:ℝ} {X Y:ℕ} {A:ℤ} {p k:ℕ} {h:ℝ} {e:ℂ} (o:Complex.exp ((θ:ℂ)*Complex.I)=e) (hX:X≤|(e^6).im| *Z) (hY:Y≤1000*|(F.coeff 1*e^1).im| *Z) (hA:-(2*(e^6).im*(F.coeff 4*e^4).im)*(4000*Z)≤A) (t:0<X∧((120000*k^2*Z+A*L^2:ℤ)<0∨0<Dk Y p k∧∃T:ℕ,Tk X A k≤T∧(T^5:ℤ)<675000000000000*X^8*Dk Y p k^2)) (l:|h|≤k/1024):(p=1→¬(SS F θ h).Splits)∧(¬(SS F θ h).Splits∨¬(SS F θ (-h)).Splits):=by
  obtain ⟨x0,t⟩:=t
  have z:(0:ℝ)<Z:=by norm_num [Z]
  have L0:(L:ℝ)=1024:=by norm_num [L]
  have e1:‖e‖=1:=by rw [←o,Complex.norm_exp_ofReal_mul_I]
  have H:h^2≤(k/1024)^2:=sq_le_sq' (abs_le.1 l).1 (abs_le.1 l).2
  have cs:(e^6).re^2+(e^6).im^2=1:=by
    have:=Complex.sq_norm (e^6)
    rw [norm_pow,e1,Complex.normSq_apply] at this
    linarith
  have I {j} {c:ℝ} (h:‖F.coeff j‖≤c):|(F.coeff j*e^j).im|≤c:=(Complex.abs_im_le_norm _).trans (by simpa [e1])
  have R {j} {c:ℝ} (h:‖F.coeff j‖≤c):|(F.coeff j*e^j).re|≤c:=(Complex.abs_re_le_norm _).trans (by simpa [e1])
  have i1:|(e^6).im|≤1:=(Complex.abs_im_le_norm _).trans (by simp [e1])
  have r1:|(e^6).re|≤1:=(Complex.abs_re_le_norm _).trans (by simp [e1])
  have q:=sq_nonneg h
  have xs:(X/Z:ℝ)≤|(e^6).im|:=(div_le_iff₀ z).2 hX
  have x0:0<(X/Z:ℝ):=by positivity
  have hA:-(2*(e^6).im*(4/6*(F.coeff 4*e^4).im))≤A/(6000*Z):=by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have K {g:ℝ} (G:g^2=h^2) (w:0<Dk Y p k→(Dk Y p k:ℝ)/(6000*Z*L^5)≤|(SS F θ g).coeff 0|):¬(SS F θ g).Splits:=by
    obtain ⟨a,b,c,f,-⟩:=cf M d f5 θ g o
    rcases t with t|⟨t1,T,t2,t3⟩
    · refine ns a b c f cs x0 xs hA (T:=0) (D:=0) (.inl ?_)
      rify at t
      rw [G]
      have:20*(k/1024:ℝ)^2+A/(6000*Z)=(120000*k^2*Z+A*L^2)/(6000*Z*L^2):=by
        rw [L0]
        field_simp
        ring
      have:=div_neg_of_neg_of_pos t (show 0<6000*(Z:ℝ)*L^2 by rw [L0];positivity)
      linarith
    · refine ns a b c f cs x0 xs hA (T:=(T:ℝ)/(6000*Z^2*L^2)) (D:=(Dk Y p k:ℝ)/(6000*Z*L^5)) (.inr ⟨?_,?_,w t1,al (by norm_num) z (by norm_num [L]) (by exact_mod_cast t3)⟩)
      rotate_left
      · rw [L0]
        positivity
      have t2:(Tk X A k:ℝ)≤T:=by exact_mod_cast t2
      have t2:=div_le_div_of_nonneg_right t2 (show 0≤6000*(Z:ℝ)^2*L^2 by positivity)
      have:(Tk X A k:ℝ)/(6000*Z^2*L^2)=5*(k/1024)^2*(5-(X/Z)^2)+A/(6000*Z)+1/(6000*Z^2*L^2):=by
        rw [Tk,L0]
        push_cast
        rw [L0]
        field_simp
        ring
      have:(0:ℝ)<1/(6000*Z^2*L^2):=by rw [L0];positivity
      have:(X/Z:ℝ)^2≤1:=pow_le_one₀ x0.le (xs.trans i1)
      have:5*g^2*(5-(X/Z:ℝ)^2)≤5*(k/1024)^2*(5-(X/Z)^2):=by
        rw [G]
        gcongr
        linarith
      linarith
  obtain ⟨-,-,-,-,a⟩:=cf M d f5 θ h o
  obtain ⟨-,-,-,-,b⟩:=cf M d f5 θ (-h) o
  rw [neg_sq,neg_mul h] at b
  have EE:|-(h^2)^1*(3/6*(F.coeff 3*e^3).im)|≤((k/1024:ℝ)^2)^1*(3/6*(600/1000)):=by
    refine abs_le.2 ?_
    have b2:=abs_le.1 (bb (r:=3/6) (I c3) q H (by norm_num) 1)
    constructor<;>linarith
  have OO:|h*((h^2)^2*(6/6*(e^6).re)+-(h^2)^1*(4/6*(F.coeff 4*e^4).re)+(h^2)^0*(2/6*(F.coeff 2*e^2).re))|≤k/1024*(((k/1024:ℝ)^2)^2*(6/6*(1))+((k/1024:ℝ)^2)^1*(4/6*(750/1000))+((k/1024:ℝ)^2)^0*(2/6*(786/1000))):=by
    rw [abs_mul]
    gcongr
    refine abs_le.2 ?_
    have b5:=abs_le.1 (bb (r:=6/6) (r1) q H (by norm_num) 2)
    have b3:=abs_le.1 (bb (r:=4/6) (R c4) q H (by norm_num) 1)
    have b1:=abs_le.1 (bb (r:=2/6) (R c2) q H (by norm_num) 0)
    constructor<;>linarith
  have DD:(Dk Y p k:ℝ)/(6000*Z*L^5)=Y/(6000*Z)-(((k/1024:ℝ)^2)^1*(3/6*(600/1000)))-p*(k/1024*(((k/1024:ℝ)^2)^2*(6/6*(1))+((k/1024:ℝ)^2)^1*(4/6*(750/1000))+((k/1024:ℝ)^2)^0*(2/6*(786/1000)))):=by
    have l:(L:ℝ)≠0:=by rw [L0];norm_num
    rw [Dk,←L0]
    push_cast
    generalize (L:ℝ)=L at *
    generalize (Z:ℝ)=y at *
    generalize (p:ℝ)=c
    field_simp
    ring
  have hY:Y/(6000*Z)≤|1/6*(F.coeff 1*e^1).im|:=by
    rw [abs_mul,abs_of_pos (by norm_num),div_le_iff₀ (by positivity)]
    linarith
  generalize -(h^2)^1*(3/6*(F.coeff 3*e^3).im)=E at *
  generalize h*((h^2)^2*(6/6*(e^6).re)+-(h^2)^1*(4/6*(F.coeff 4*e^4).re)+(h^2)^0*(2/6*(F.coeff 2*e^2).re))=O at *
  generalize 1/6*(F.coeff 1*e^1).im=G at *
  have k1:=K (g:=h) rfl
  have k2:=K (g:=-h) (neg_sq h)
  rw [a,DD] at k1
  rw [b,DD] at k2
  have w:=mul_nonneg p.cast_nonneg ((abs_nonneg _).trans OO)
  have:=abs_le.1 EE
  have:=abs_le.1 OO
  constructor
  · rintro rfl
    rw [Nat.cast_one,one_mul] at k1
    exact k1 fun _=>le_abs.2 ((le_abs.1 hY).imp (fun _=>by linarith) fun _=>by linarith)
  · rcases le_abs.1 hY with y|y<;>rcases le_total 0 O with o|o
    · exact .inl (k1 fun _=>le_abs.2 (.inl (by linarith)))
    · exact .inr (k2 fun _=>le_abs.2 (.inl (by linarith)))
    · exact .inr (k2 fun _=>le_abs.2 (.inr (by linarith)))
    · exact .inl (k1 fun _=>le_abs.2 (.inr (by linarith)))
def gr (t:ℕ→Bool) (j:ℕ):ℕ→ℕ:=j.rec (fun k=>k) fun j f k=>cond (t (k+4*2^j)) (nf (k+4*2^j) f) (f k)
lemma gr_ (t j):∀k,(gr t j k=k∨t (gr t j k))∧k≤gr t j k:=by
  induction j with
  | zero=>simp [gr]
  | succ j h=>
    intro k
    change (cond (t (k+4*2^j)) (nf (k+4*2^j) (gr t j)) (gr t j k)=k∨t (cond (t (k+4*2^j)) (nf (k+4*2^j) (gr t j)) (gr t j k)))∧k≤cond (t (k+4*2^j)) (nf (k+4*2^j) (gr t j)) (gr t j k)
    rw [nf_]
    cases e:t (k+4*2^j)
    · exact h k
    · obtain ⟨a|a,b⟩:=h (k+4*2^j)
      · simp [a,e]
      · exact ⟨.inr a,by simp only [cond];omega⟩
lemma gg {S:ℝ→Prop} (t:ℕ→ℕ→Bool) (T:∀{p k:ℕ} {h:ℝ},t p k→|h|≤k/1024→(p=1→¬S h)∧(¬S h∨¬S (-h))):gr (t 1) 7 0≤gr (t 0) 7 (gr (t 1) 7 0)∧∀h:ℝ,(0<h→h≤(gr (t 1) 7 0:ℕ)/1024→¬S h∧¬S (-h))∧(0<h→(gr (t 1) 7 0:ℕ)/1024<h→h≤(gr (t 0) 7 (gr (t 1) 7 0):ℕ)/1024→¬S h∨¬S (-h)):=by
  obtain ⟨a,-⟩:=gr_ (t 1) 7 0
  generalize gr _ 7 0=k at *
  obtain ⟨b,c⟩:=gr_ (t 0) 7 k
  generalize gr _ 7 k=m at *
  refine ⟨c,fun h=>⟨fun i j=>?_,fun i j s=>?_⟩⟩
  · rcases a with rfl|a
    · simp at j
      linarith
    · exact ⟨(T a (by rwa [abs_of_pos i])).1 rfl,(T a (by rwa [abs_neg,abs_of_pos i])).1 rfl⟩
  · rcases b with rfl|b
    · linarith
    · exact (T b (by rwa [abs_of_pos i])).2
def tm (z:ℤ):ℕ:=match z with|.ofNat _=>0|.negSucc n=>n.succ
lemma tm_ (z:ℤ):(z.toNat:ℤ)-tm z=z:=by cases z<;>simp [tm,Int.negSucc_eq]
def rw (P w B v i:ℕ):ℕ×ℕ:=
  let z:=W (2*i+1)
  let l:=cl (dm (R o z 2) ((W P).1,ne (W P).2)) (W (2+w))+cl (ne (dm (R o z 10) (W P)).1,ne (dm (R o z 10) (W P)).2) (W (10+w))
  nf (sl (R o z 6) (W 6)) fun X=>nf (575*sl (dm z (W B)) (W (1+v))) fun Y=>fo (max (-(2400*l)) (-(3000*l))) fun A=>nf A.toNat fun a=>nf (tm A) fun b=>nf (gr (tt X Y a b 1) 7 0) fun k=>(k,gr (tt X Y a b 0) 7 k)
lemma rw_ {F:Polynomial ℂ} (M:F.Monic) (d:F.natDegree=6) (f5:F.coeff 5=0) (c2:‖F.coeff 2‖≤786/1000) (c3:‖F.coeff 3‖≤600/1000) (c4:‖F.coeff 4‖≤750/1000) (l4:600/1000≤‖F.coeff 4‖) (l1:575/1000≤‖F.coeff 1‖) {φ γ θ:ℝ} (e4:F.coeff 4=‖F.coeff 4‖*Complex.exp (φ*Complex.I)) (e1:∀t:ℝ,|(F.coeff 1*Complex.exp (t*Complex.I)).im|=‖F.coeff 1‖*|sin (t+γ)|) {P w B v i:ℕ} (hw:w≤300) (hv:v≤300) (p0:|φ-P*U|≤w*U) (b0:|γ-B*U|≤v*U) (t0:|θ-(2*i+1:ℕ)*U|≤(1:ℕ)*U):(rw P w B v i).1≤(rw P w B v i).2∧∀h:ℝ,(0<h→h≤(rw P w B v i).1/1024→¬(SS F θ h).Splits∧¬(SS F θ (-h)).Splits)∧(0<h→(rw P w B v i).1/1024<h→h≤(rw P w B v i).2/1024→¬(SS F θ h).Splits∨¬(SS F θ (-h)).Splits):=by
  have u:0<U:=by positivity
  have z:(0:ℝ)<Z:=by norm_num [Z]
  have V {n:ℕ} (h:n≤768):(n:ℝ)*U≤π/2:=by
    have:(n:ℝ)≤768:=by exact_mod_cast h
    rw [show π/2=768*U by rw [U];ring]
    gcongr
  have hz:=W_ (2*i+1)
  have zz (n:ℕ):Di (n*((2*i+1:ℕ)*U)) (R o (W (2*i+1)) n):=by simpa using R_ o_ hz n
  rw [abs_le] at p0 b0 t0
  have X:=sl_ (y:=6*θ) (zz 6) (W_ 6) (by rw [abs_le];push_cast at *;constructor<;>linarith) (V (by omega))
  have Y:=sl_ (y:=θ+γ) (dm_ hz (W_ B)) (W_ (1+v)) (by rw [abs_le];push_cast at *;constructor<;>linarith) (V (by omega))
  have wP:=W_ P
  have l1':=cl_ (y:=2*θ-φ) (dm_ (zz 2) (y:=-(P*U)) (d:=((W P).1,ne (W P).2)) ⟨by rw [cos_neg];exact wP.1,by rw [sin_neg];exact ne_ wP.2⟩) (W_ (2+w)) (by rw [abs_le];push_cast at *;constructor<;>linarith) (V (by omega))
  have q:=dm_ (zz 10) wP
  have l2:=cl_ (y:=10*θ+φ+π) (x:=(10:ℕ)*((2*i+1:ℕ)*U)+P*U+π) (c:=(ne (dm (R o (W (2*i+1)) 10) (W P)).1,ne (dm (R o (W (2*i+1)) 10) (W P)).2)) ⟨by rw [cos_add_pi];exact ne_ q.1,by rw [sin_add_pi];exact ne_ q.2⟩ (W_ (10+w)) (by rw [abs_le];push_cast at *;constructor<;>linarith) (V (by omega))
  rw [cos_add_pi] at l2
  have E (n:ℕ):(Complex.exp ((θ:ℂ)*Complex.I))^n=Complex.exp ((n*θ:ℝ)*Complex.I):=by
    rw [←Complex.exp_nat_mul]
    push_cast
    ring_nf
  have i6:((Complex.exp ((θ:ℂ)*Complex.I))^6).im=sin (6*θ):=by rw [E,Complex.exp_ofReal_mul_I_im];norm_num
  have i4:(F.coeff 4*(Complex.exp ((θ:ℂ)*Complex.I))^4).im=‖F.coeff 4‖*sin (4*θ+φ):=by
    conv_lhs=>rw [e4]
    rw [E,mul_assoc,←Complex.exp_add,Complex.im_ofReal_mul,←add_mul,←Complex.ofReal_add,Complex.exp_ofReal_mul_I_im,add_comm]
    norm_num
  have pr:2*sin (6*θ)*sin (4*θ+φ)=cos (2*θ-φ)-cos (10*θ+φ):=by
    rw [show 2*θ-φ=6*θ-(4*θ+φ) by ring,show 10*θ+φ=6*θ+(4*θ+φ) by ring,cos_sub,cos_add (6*θ)]
    ring
  rw [rw]
  simp only [nf_,fo_]
  generalize hl:cl _ _+cl _ _=l
  rw [←@Int.cast_inj ℝ] at hl
  push_cast at hl
  have T {p k:ℕ} {h:ℝ} (t:tt _ _ _ _ p k) (s:|h|≤k/1024):=tt_ M d f5 c2 c3 c4 (θ:=θ) (h:=h) rfl (by rw [i6];exact X) (Y:=575*sl (dm (W (2*i+1)) (W B)) (W (1+v))) (by
    rw [pow_one,e1]
    push_cast
    have:=mul_le_mul_of_nonneg_right l1 (abs_nonneg (sin (θ+γ)))
    nlinarith) (A:=max (-(2400*l)) (-(3000*l))) (by
    rw [i6,i4]
    have:(l:ℝ)≤2*sin (6*θ)*sin (4*θ+φ)*Z:=by
      rw [pr]
      linarith
    push_cast
    rcases le_total 0 (l:ℝ) with j|j
    · refine le_max_of_le_left ?_
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (F.coeff 4)),mul_le_mul_of_nonneg_right l4 j]
    · refine le_max_of_le_right ?_
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (F.coeff 4)),mul_le_mul_of_nonpos_right c4 j]) (by have:=tn t;rwa [tm_] at this) s
  exact gg (S:=fun h=>(SS F θ h).Splits) (tt _ _ _ _) T
def cn (g:ℕ→ℕ) (n:ℕ):ℕ:=n.rec 0 fun i r=>r.add (g i)
lemma cn_ (g n):cn g n=∑ i∈range n,g i:=by
  induction n with
  | zero=>rfl
  | succ n h=>rw [sum_range_succ,←h];rfl
lemma su (g:ℕ→ℕ) (m a):∑ a∈range a,∑ i∈range m,g (m*a+i)=∑ i∈range (m*a),g i:=by
  induction a with
  | zero=>rfl
  | succ a h=>rw [sum_range_succ,h,Nat.mul_succ,sum_range_add]
def bk (P w B v:ℕ):Bool:=Nat.ble 182741 (cn (fun a=>cn (fun i=>nf (64*a+i) fun i=>(rw P w B v i).1.add (rw P w B v i).2) 64) 12)
lemma fn {F:Polynomial ℂ} (M:F.Monic) (d:F.natDegree=6) (f5:F.coeff 5=0) (c2:‖F.coeff 2‖≤786/1000) (c3:‖F.coeff 3‖≤600/1000) (c4:‖F.coeff 4‖≤750/1000) (l4:600/1000≤‖F.coeff 4‖) (l1:575/1000≤‖F.coeff 1‖) {φ γ:ℝ} (e4:F.coeff 4=‖F.coeff 4‖*Complex.exp (φ*Complex.I)) (e1:∀t:ℝ,|(F.coeff 1*Complex.exp (t*Complex.I)).im|=‖F.coeff 1‖*|sin (t+γ)|) (P w B v:ℕ) (b:bk P w B v) (hw:w≤300) (hv:v≤300) (p0:|φ-P*U|≤w*U) (b0:|γ-B*U|≤v*U):∃A C:ℕ→ℝ,(∀(i:ℕ),i<768→0≤A i∧A i≤C i)∧(∀(i:ℕ),i<768→∀θ∈Set.Icc ((i:ℝ)*(π/768)) ((i+1:ℕ)*(π/768)),(∀h∈Set.Ioc 0 (A i),¬(SS F θ h).Splits∧¬(SS F θ (-h)).Splits)∧(∀h∈Set.Ioc (A i) (C i),¬(SS F θ h).Splits∨¬(SS F θ (-h)).Splits))∧π/768*(182741/1024)≤π/768*∑ i∈range 768,(A i+C i):=by
  have K {i:ℕ} {θ:ℝ} (h:θ∈Set.Icc ((i:ℝ)*(π/768)) ((i+1:ℕ)*(π/768))):=rw_ M d f5 c2 c3 c4 l4 l1 e4 e1 hw hv p0 b0 (i:=i) (θ:=θ) (by
    obtain ⟨a,b⟩:=h
    have e:π/768=2*U:=by rw [U];ring
    rw [e] at a b
    push_cast at *
    rw [abs_le]
    constructor<;>linarith)
  simp only [bk,Nat.ble_eq,cn_,nf_,Nat.add_eq] at b
  generalize rw P w B v=r at K b
  refine ⟨fun i=>(r i).1/1024,fun i=>(r i).2/1024,fun i _=>⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),?_⟩,fun i _ θ h=>⟨fun h' j=>((K h).2 h').1 j.1 j.2,fun h' j=>((K h).2 h').2 ((div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans_lt j.1) j.1 j.2⟩,?_⟩
  · have:=(K (i:=i) (Set.left_mem_Icc.2 (by push_cast;gcongr;linarith))).1
    dsimp only
    gcongr
  · rw [su (fun i=>(r i).1+(r i).2) 64 12] at b
    simp only [←add_div,←sum_div]
    gcongr
    exact_mod_cast b
end A
set_option maxHeartbeats 0 in
open A in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2:=by
  intro F M d f c3 c4 l4 c2 l1 φ p e γ g b
  have K:=fn M d f (c2.trans (by norm_num)) (c3.trans (by norm_num)) (c4.trans (by norm_num)) (le_trans (by norm_num) l4) (le_trans (by norm_num) l1) e b
  rcases le_total φ (192*(π/768)) with h|h
  · rcases le_total γ (600*(π/768)) with h|h
    · refine K 320 64 1152 48 (by decide +kernel) (by decide) (by decide) ?_ ?_<;>rw [abs_le]<;>constructor<;>push_cast [U]<;>linarith [p.1,p.2,g.1,g.2]
    · refine K 320 64 1248 48 (by decide +kernel) (by decide) (by decide) ?_ ?_<;>rw [abs_le]<;>constructor<;>push_cast [U]<;>linarith [p.1,p.2,g.1,g.2]
  · rcases le_total γ (600*(π/768)) with h|h
    · refine K 448 64 1152 48 (by decide +kernel) (by decide) (by decide) ?_ ?_<;>rw [abs_le]<;>constructor<;>push_cast [U]<;>linarith [p.1,p.2,g.1,g.2]
    · refine K 448 64 1248 48 (by decide +kernel) (by decide) (by decide) ?_ ?_<;>rw [abs_le]<;>constructor<;>push_cast [U]<;>linarith [p.1,p.2,g.1,g.2]
