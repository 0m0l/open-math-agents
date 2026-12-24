import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- This version stores no tables: the kernel recomputes interval bounds and bisects the parameter box itself.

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
def cn (g:ℕ→ℕ) (n:ℕ):ℕ:=n.rec 0 fun i r=>r.add (g i)
lemma cn_ (g n):cn g n=∑ i∈range n,g i:=by
  induction n with
  | zero=>rfl
  | succ n h=>rw [sum_range_succ,←h];rfl
lemma tb {s:ℕ} (o:0<s) {d:ℕ→ℕ} {n:ℕ} (h:∀j<n,d j<2^s) (i:ℕ):(∑ j∈range n,d j*(2^s)^j).testBit i=(decide (i/s<n)&&(d (i/s)).testBit (i%s)):=by
  induction n generalizing d i with
  | zero=>simp
  | succ n k=>
    have k:=k (d:=fun j=>d (j+1)) (fun j l=>h _ (by omega))
    rw [sum_range_succ',pow_zero,mul_one]
    simp only [pow_succ (2^s),←mul_assoc,←sum_mul]
    rw [mul_comm,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    split
    · next l=>simp [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]
    · next l=>
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (not_lt.1 l)
      rw [Nat.add_sub_cancel_left,k,Nat.add_div_left _ o,Nat.add_mod_left]
      simp
def M (s J:ℕ):ℕ:=cn (fun j=>(2^s)^j) J
lemma t1 (i:ℕ):Nat.testBit 1 i=decide (i=0):=by
  cases i<;>simp [Nat.testBit_succ]
lemma mq (n:ℕ):2^n≡1 [MOD 2^n-1]:=Nat.modEq_sub Nat.one_le_two_pow
def cl (w:ℕ):ℕ:=(w.land (M 128 128)).mod (2^128-1)
lemma cl_ (v:ℕ):cl v≤∑ j∈range 128,if v.testBit (128*j) then 1 else 0:=by
  have e:v&&&M 128 128=∑ j∈range 128,(if v.testBit (128*j) then 1 else 0)*(2^128)^j:=by
    refine Nat.eq_of_testBit_eq fun i=>?_
    have m:=tb (s:=128) (by decide) (d:=fun _=>1) (n:=128) (fun _ _=>Nat.one_lt_two_pow (by decide)) i
    simp only [one_mul] at m
    rw [tb (by decide) (fun j _=>by split;exacts [Nat.one_lt_two_pow (by decide),by positivity]),Nat.testBit_and,M,cn_,m,t1]
    by_cases k:i%128=0
    · rw [show 128*(i/128)=i by omega,k]
      cases v.testBit i<;>simp
    · split<;>simp [t1,k]
  have:v&&&M 128 128≡∑ j∈range 128,(if v.testBit (128*j) then 1 else 0)*1^j [MOD 2^128-1]:=by
    conv_lhs=>rw [e]
    exact Nat.ModEq.sum fun m _=>(Nat.ModEq.pow m (mq 128)).mul_left _
  refine (this.symm ▸ Nat.mod_le _ _:cl v≤_).trans ?_
  simp
def e (q j:ℕ):ℕ:=j^q*128^(6-q)
def K (J q d:ℕ):ℕ:=cn (fun j=>e q (j+d)*(2^128)^j) J
def tn (z:ℤ):ℕ:=match z with|.ofNat _=>0|.negSucc n=>n.succ
lemma tn_ (z:ℤ):tn z=(-z).toNat:=by cases z<;>simp [tn]
def pk (J:ℕ) (b:ℕ→ℤ):ℕ:=((cn (fun q=>(b q).toNat.mul (K J q 0)) 7).add ((2^127-1)*M 128 J)).sub (cn (fun q=>(tn (b q)).mul (K J q 1)) 7)
def sg (J:ℕ) (b:ℕ→ℤ):ℕ:=cond ((cn (fun q=>(b q).natAbs) 7).blt (2^80)) ((pk J b).div (2^127)) 0
def X (b:ℕ→ℤ) (j:ℕ):ℤ:=∑ q∈range 7,((b q).toNat*e q j-(-b q).toNat*e q (j+1):ℤ)
lemma sg_ {J:ℕ} (o:J≤128) {b:ℕ→ℤ} {i:ℕ} (h:(sg J b).testBit (128*i)):0<X b i:=by
  rw [sg] at h
  cases c:(cn (fun q=>(b q).natAbs) 7).blt (2^80)<;>rw [c] at h
  · simp at h
  rw [Nat.blt_eq,cn_] at c
  have t (j) (l:j<J):|X b j|≤2^80*128^6:=by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun q=>((b q).natAbs*128^6:ℤ)) fun q i=>?_).trans ?_)
    · have E (j) (l:j≤128):e q j≤128^6:=by
        rw [e,show 128^6=128^q*128^(6-q) by rw [←pow_add];congr 1;have:=mem_range.1 i;omega]
        gcongr
      have u:=E j (by omega)
      have v:=E (j+1) (by omega)
      zify at u v
      rw [abs_le]
      rcases le_total 0 (b q) with s|s
      · rw [Int.toNat_eq_zero.2 (show -b q≤0 by omega),Int.toNat_of_nonneg s,Int.natAbs_of_nonneg s]
        constructor<;>push_cast<;>nlinarith [mul_le_mul_of_nonneg_left u s,mul_nonneg s (Int.natCast_nonneg (e q j))]
      · rw [Int.toNat_eq_zero.2 s,Int.toNat_of_nonneg (show 0≤-b q by omega),Int.ofNat_natAbs_of_nonpos s]
        have s:0≤-b q:=by omega
        constructor<;>push_cast<;>nlinarith [mul_le_mul_of_nonneg_left v s,mul_nonneg s (Int.natCast_nonneg (e q (j+1)))]
    · rw [←sum_mul]
      exact_mod_cast Nat.mul_le_mul_right _ c.le
  have p:pk J b=∑ j∈range J,(X b j+(2^127-1)).toNat*(2^128)^j:=by
    have:(∑ j∈range J,(X b j+(2^127-1)).toNat*(2^128)^j)+cn (fun q=>(-b q).toNat*K J q 1) 7=cn (fun q=>(b q).toNat*K J q 0) 7+(2^127-1)*M 128 J:=by
      zify
      rw [sum_congr rfl fun j i=>by rw [Int.toNat_of_nonneg (by linarith [abs_le.1 (t j (mem_range.1 i))])]]
      simp only [K,M,cn_,X]
      push_cast
      simp only [add_mul,sub_mul,sum_mul,mul_sum,sum_add_distrib,sum_sub_distrib,add_zero]
      rw [sum_comm,sum_comm (s:=range J)]
      simp only [mul_assoc]
      ring
    simp only [pk,tn_]
    exact (congrArg (·-_) this.symm).trans (Nat.add_sub_cancel _ _)
  change (pk J b/2^127).testBit (128*i) at h
  rw [Nat.testBit_div_two_pow,p,tb (by decide) (fun j l=>by have:=abs_le.1 (t j l);omega),show (128*i+127)/128=i by omega,show (128*i+127)%128=127 by omega,Bool.and_eq_true] at h
  by_contra l
  rw [Nat.testBit_eq_false_of_lt (by omega)] at h
  simp at h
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
def b1:CC:=((1152916078734446702,5329834),(3537113327224873,5329834))
def W (n:ℕ):CC:=nf (n/64) fun x=>R (R o (R o b1 64) x) b1 (n%64)
noncomputable abbrev U:=π/1024
lemma W_ (n:ℕ):Di (n*U) (W n):=by
  have u:Di U b1:=by
    have l:=pi_gt_d20
    have r:=pi_lt_d20
    have p:0<U:=by positivity
    have m:U<0.00306796157577128246044:=by rw [U];linarith
    have n:0.00306796157577128245844<U:=by rw [U];linarith
    have a:=abs_le.1 (cos_bound (x:=U) (by rw [abs_of_pos p];linarith))
    have b:=abs_le.1 (sin_bound (x:=U) (by rw [abs_of_pos p];linarith))
    rw [abs_of_pos p] at a b
    generalize U=q at *
    have c:q^2<0.00306796157577128246044^2:=by gcongr
    have d:0.00306796157577128245844^2<q^2:=by gcongr
    have e:q^3<0.00306796157577128246044^3:=by gcongr
    have f:0.00306796157577128245844^3<q^3:=by gcongr
    have g:q^4<0.00306796157577128246044^4:=by gcongr
    have h:q^5<0.00306796157577128246044^5:=by gcongr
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
def rd (c:Q) (w:ℕ):ℕ:=((((c.1.natAbs.add c.2).mul (w.mul 2)).add (w.mul w)).div (2^61)).succ
def tg (n w:ℕ):CC:=nf (w.mul 3537118876014221) fun w=>fq (W n).1 fun c=>fq (W n).2 fun s=>nf (rd s w) fun x=>nf (rd c w) fun y=>((c.1,c.2.add x),(s.1,s.2.add y))
lemma In' {x y m t:ℝ} {a:ℤ} {c:Q} {b w:ℕ} (h:In x (a,b)) (i:In m c) (g:|t|≤w*U) (j:|y-x|≤|m| *|t|+t^2/2):In y (a,b+rd c (w*3537118876014221)):=by
  have:U≤3537118876014221/Z:=by
    have:=pi_lt_d20
    simp only [U,Z]
    norm_num
    linarith
  have z:(0:ℝ)<Z:=by norm_num [Z]
  have g:=g.trans (mul_le_mul_of_nonneg_left this w.cast_nonneg)
  rw [mul_div_assoc',le_div_iff₀ z] at g
  have g:|t| *Z≤(w*3537118876014221:ℕ):=by exact_mod_cast g
  change In y (a,b+(((c.1.natAbs+c.2)*(w*3537118876014221*2)+w*3537118876014221*(w*3537118876014221))/2^61+1))
  generalize w*3537118876014221=v at *
  have k:=Nat.lt_div_mul_add (a:=(c.1.natAbs+c.2)*(v*2)+v*v) (b:=2^61) (by norm_num)
  generalize _/2^61=R at *
  rw [In] at *
  have e:|m| *Z≤(c.1.natAbs+c.2:ℕ):=by
    have:=abs_sub_abs_le_abs_sub (m*Z) c.1
    rw [abs_mul,abs_of_pos z] at this
    push_cast [Nat.cast_natAbs]
    linarith
  have f:|y*Z-x*Z| *(2*Z)≤2*(|m| *Z)*(|t| *Z)+(|t| *Z)^2:=by
    rw [←sub_mul,abs_mul,abs_of_pos z,mul_pow,sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right j (sq_nonneg (Z:ℝ))]
  have M:=mul_nonneg (abs_nonneg m) z.le
  have T:=mul_nonneg (abs_nonneg t) z.le
  generalize c.1.natAbs+c.2=N at *
  have:=mul_le_mul e g T N.cast_nonneg
  have:=pow_le_pow_left₀ T g 2
  have:|y*Z-x*Z|≤R+1:=by
    refine le_of_mul_le_mul_right ?_ (show 0<2*(Z:ℝ) by positivity)
    rify at k
    norm_num [Z] at *
    linarith
  push_cast at *
  linarith [abs_sub_le (y*Z) (x*Z) a]
lemma tg_ {y:ℝ} {n w:ℕ} (h:|y-n*U|≤w*U):Di y (tg n w):=by
  rw [tg,nf_,fq_,fq_,nf_,nf_]
  generalize hx:(n:ℝ)*U=x at *
  have E:y=x+(y-x):=by ring
  have p:=one_sub_sq_div_two_le_cos (x:=y-x)
  have q:=cos_le_one (y-x)
  have r:=abs_sin_le_abs (x:=y-x)
  have K {a b c:ℝ} (e:a=b*cos (y-x)+c*sin (y-x)) (h:|b|≤1):|a-b|≤|c| *|y-x|+(y-x)^2/2:=by
    rw [show a-b=c*sin (y-x)+b*(cos (y-x)-1) by rw [e];ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have:|cos (y-x)-1|≤(y-x)^2/2:=by rw [abs_le];constructor<;>linarith
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans this
  have W:=hx ▸ W_ n
  have A:=K (cos_add x (y-x)|>.trans (by ring:_=cos x*cos (y-x)+-sin x*sin (y-x))) (abs_cos_le_one _)
  have B:=K (sin_add x (y-x)) (abs_sin_le_one _)
  rw [abs_neg] at A
  rw [←E] at A B
  exact ⟨In' W.1 W.2 h A,In' W.2 W.1 h B⟩
lemma X_ {b:ℕ→ℤ} {j:ℕ} {h c d e f g i k:ℝ} (x:0<X b j) (l:j≤h*128) (r:h*128≤j+1) (B0:b 0≤c*Z) (B1:b 1≤d*Z) (B2:b 2≤e*Z) (B3:b 3≤f*Z) (B4:b 4≤g*Z) (B5:b 5≤ i*Z) (B6:b 6≤k*Z):0<c+d*h+e*h^2+f*h^3+g*h^4+i*h^5+k*h^6:=by
  have p (q:ℕ) {c:ℝ} (B:b q≤c*Z):(b q).toNat*(A.e q j:ℝ)-(-b q).toNat*(A.e q (j+1):ℝ)≤c*Z*(h*128)^q*128^(6-q):=by
    have:((b q).toNat:ℝ)-(-b q).toNat=b q:=by exact_mod_cast Int.toNat_sub_toNat_neg _
    have j0:(0:ℝ)≤j:=j.cast_nonneg
    have x0:=j0.trans l
    simp only [A.e]
    push_cast
    rw [←mul_assoc,←mul_assoc,←sub_mul]
    gcongr
    have u:(j:ℝ)^q≤(h*128)^q:=by gcongr
    have v:(h*128)^q≤(j+1:ℝ)^q:=by gcongr
    have w:=mul_le_mul_of_nonneg_right B (pow_nonneg x0 q)
    rw [←this,sub_mul] at w
    linarith [mul_le_mul_of_nonneg_left u (b q).toNat.cast_nonneg,mul_le_mul_of_nonneg_left v (-b q).toNat.cast_nonneg]
  have z:(0:ℝ)<Z:=by norm_num [Z]
  simp only [X,sum_range_succ,sum_range_zero,zero_add] at x
  rify at x
  refine pos_of_mul_pos_left (b:=Z*(128:ℝ)^6) ?_ (by positivity)
  have:=p 0 B0
  have:=p 1 B1
  have:=p 2 B2
  have:=p 3 B3
  have:=p 4 B4
  have:=p 5 B5
  have:=p 6 B6
  norm_num [mul_pow] at *
  linarith
def fE (a b c d e:ℤ) (n:ℕ):ℤ:=
  match n with
  | 0=>a
  | 1=>b
  | 2=>c
  | 3=>d
  | 4=>e
  | 5=>0
  | _=>-108*Z
def ch (s c a p q g:Q):ℕ:=fq (ml s g) fun u=>fq (ml s a) fun v=>fq (ml a a) fun w=>fo ((lo (ml u u)*27).add (lo (ml v w)*4)) fun A=>fo ((lo (ml p p)*27).add (lo (ne w)*36)) fun C=>fo (lo q*108) fun E=>fq (ml u p) fun x=>fq (ml c g) fun y=>(cl (sg 128 (fE A (lo x*54) C (lo y*108) E))).add (cl (sg 128 (fE A (lo (ne x)*54) C (lo (ne y)*108) E)))
lemma li {F:ℝ→ENNReal} {c:ℕ→ℕ} (n:ℕ) (h:∀j<n,∀x∈Set.Ioo ((j:ℝ)/128) ((j+1:ℕ)/128),(c j:ENNReal)≤F x):((∑ j∈range n,c j:ℕ):ENNReal)/128≤∫⁻x in Set.Ioc 0 ((n:ℝ)/128),F x:=by
  induction n with
  | zero=>simp
  | succ n i=>
    have a:(n:ℝ)/128≤(n+1:ℕ)/128:=by push_cast;gcongr;linarith
    rw [←Set.Ioc_union_Ioc_eq_Ioc (by positivity) a,lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),sum_range_succ,Nat.cast_add,ENNReal.add_div]
    refine add_le_add (i fun j k=>h j (by omega)) ?_
    rw [←setLIntegral_congr Ioo_ae_eq_Ioc]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo (h n (by omega)))
    rw [setLIntegral_const,Real.volume_Ioo,show ((n+1:ℕ):ℝ)/128-n/128=1/128 by push_cast;ring,ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [div_eq_mul_inv]
noncomputable def w (f r S C s t k:ℝ):ENNReal:=∫⁻h in Set.Ioi (0:ℝ),
  let E:=4/27*f^3*S*s^3+h^2*f^2*(t^2-4/3*s^2)+4*h^4*f*k-4*h^6
  let y:=S
  let b:=|2*h*f*t*S+4*h^3*C|
  (if 0<E+r^2*y^2+r*b then (1:ENNReal) else 0)+(if 0<E+r^2*y^2-r*b then (1:ENNReal) else 0)
lemma wl {f r S C s t k:ℝ} {a b c p q g:Q} (hS:In S a) (hC:In C c) (hs:In (f*s) b) (ht:In (f*t) p) (hk:In (f*k) q) (hr:In r g):((ch a c b p q g:ℕ):ENNReal)/128≤w f r S C s t k:=by
  rw [ch,fq_,fq_,fq_,fo_,fo_,fo_,fq_,fq_]
  have u:=ml_ hS hr
  have w:=ml_ hs hs
  have A:=lo_ (ml_ u u)
  have B:=lo_ (ml_ (ml_ hS hs) w)
  have D:=lo_ (ml_ ht ht)
  have F:=lo_ (ne_ w)
  have G:=lo_ hk
  have K {z x y} (hx:(lo x:ℝ)≤S*z*(f*t)*Z) (hy:(lo y:ℝ)≤C*z*Z) (o:z^2=r^2) {i} (d:(sg 128 (fE ((lo (ml (ml a g) (ml a g))*27).add (lo (ml (ml a b) (ml b b))*4)) (lo x*54) ((lo (ml p p)*27).add (lo (ne (ml b b))*36)) (lo y*108) (lo q*108))).testBit (128*i)) {h:ℝ} (l:i≤h*128) (m:h*128≤ i+1):0<4/27*f^3*S*s^3+h^2*f^2*(t^2-4/3*s^2)+4*h^4*f*k-4*h^6+z^2*S^2+z*(2*h*f*t*S+4*h^3*C):=by
    have:=X_ (sg_ le_rfl d) l m (c:=27*(S*r*(S*r))+4*(S*(f*s)*(f*s*(f*s)))) (d:=54*(S*z*(f*t))) (e:=27*(f*t*(f*t))-36*(f*s*(f*s))) (f:=108*(C*z)) (g:=108*(f*k)) (i:=0) (k:=-108) ?_ ?_ ?_ ?_ ?_ (by simp [fE]) (by simp [fE])
    · rw [o]
      linarith
    all_goals
      simp only [fE,Int.add_def]
      push_cast
      nlinarith
  refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.2 ((add_le_add (cl_ _) (cl_ _)).trans_eq sum_add_distrib.symm)) _) ((li 128 fun j _ h i=>?_).trans (lintegral_mono_set Set.Ioc_subset_Ioi_self))
  have l:=(div_le_iff₀ (by norm_num)).1 i.1.le
  have m:=(le_div_iff₀ (by norm_num)).1 i.2.le
  push_cast at m
  have u:=K (lo_ (ml_ u ht)) (lo_ (ml_ hC hr)) rfl (i:=j) (h:=h)
  have v:=K (z:=-r) ((lo_ (ne_ (ml_ (ml_ hS hr) ht))).trans_eq (by ring)) ((lo_ (ne_ (ml_ hC hr))).trans_eq (by ring)) (neg_sq r) (i:=j) (h:=h)
  dsimp only
  push_cast
  rcases abs_cases (2*h*f*t*S+4*h^3*C) with ⟨e,-⟩|⟨e,-⟩<;>rw [e]
  · refine add_le_add ?_ ?_
    · split
      · next d=>rw [if_pos (by linarith [u d l m])]
      · simp
    · split
      · next d=>rw [if_pos (by linarith [v d l m])]
      · simp
  · rw [add_comm]
    refine add_le_add ?_ ?_
    · split
      · next d=>rw [if_pos (by linarith [v d l m])]
      · simp
    · split
      · next d=>rw [if_pos (by linarith [u d l m])]
      · simp
def ok (i T a p b q u v:ℕ):Bool:=
  let A:=tg (a+p) p
  let B:=tg (b+q) q
  let D:=tg (a+p+2048-(b+q)) (p+q)
  let F:Q:=(((u+v)*2^54:ℕ),v*2^54)
  fq A.2 fun s=>fq A.1 fun c=>fq (ml F D.2) fun x=>fq (ml F D.1) fun y=>fq (ml F B.2) fun t=>fq (ml F B.1) fun k=>fq (tg (8*i+4) 4).2 fun g=>(Nat.ble (b+q) 2048).and (T.ble (Nat.mul 4 ((ch s c x t k g).add (ch c (ne s) (ne y) (ne t) (ne k) g))))
noncomputable def V (f r x y:ℝ):ENNReal:=w f r (sin x) (cos x) (sin (x-y)) (sin y) (cos y)+w f r (cos x) (-sin x) (-cos (x-y)) (-sin y) (-cos y)
lemma ok_ {i T a p b q u v:ℕ} (h:ok i T a p b q u v) {f r x y:ℝ} (a0:a*U≤x) (a1:x≤(a+2*p)*U) (b0:b*U≤y) (b1:y≤(b+2*q)*U) (u0:u≤64*f) (u1:64*f≤u+2*v) (r0:sin (i*(π/128))≤r) (r1:r≤ sin ((i+1:ℕ)*(π/128))):ENNReal.ofReal ((T:ℝ)/512)≤V f r x y:=by
  rw [ok,fq_,fq_,fq_,fq_,fq_,fq_,fq_,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  obtain ⟨hb,h⟩:=h
  have A:=tg_ (y:=x) (n:=a+p) (w:=p) (by rw [abs_le];push_cast;constructor<;>linarith)
  have B:=tg_ (y:=y) (n:=b+q) (w:=q) (by rw [abs_le];push_cast;constructor<;>linarith)
  have D:=tg_ (y:=x-y+2*π) (n:=a+p+2048-(b+q)) (w:=p+q) (by
    have e:π=1024*U:=by rw [U];ring
    rw [abs_le,Nat.cast_sub (by omega),e]
    push_cast
    constructor<;>linarith)
  rw [Di,cos_add_two_pi,sin_add_two_pi] at D
  have F:In f (((u+v)*2^54:ℕ),v*2^54):=by
    rw [In,abs_le]
    simp only [Z]
    push_cast
    constructor<;>linarith
  have g:In r (tg (8*i+4) 4).2:=by
    have e:π/128=8*U:=by rw [U];ring
    have u:0<U:=by positivity
    have a:=(tg_ (y:=i*(π/128)) (n:=8*i+4) (w:=4) (by rw [abs_le,e];push_cast;constructor<;>linarith)).2
    have b:=(tg_ (y:=(i+1:ℕ)*(π/128)) (n:=8*i+4) (w:=4) (by rw [abs_le,e];push_cast;constructor<;>linarith)).2
    have z:(0:ℝ)≤Z:=Nat.cast_nonneg _
    rw [In,abs_le] at *
    have:=mul_le_mul_of_nonneg_right r0 z
    have:=mul_le_mul_of_nonneg_right r1 z
    constructor<;>linarith
  have n {a b x} (h:In (a*b) x):In (a*-b) (ne x):=by rw [mul_neg];exact ne_ h
  have X:=add_le_add (wl A.2 A.1 (ml_ F D.2) (ml_ F B.2) (ml_ F B.1) g) (wl A.1 (ne_ A.2) (n (ml_ F D.1)) (n (ml_ F B.2)) (n (ml_ F B.1)) g)
  refine le_trans ?_ X
  rw [←ENNReal.add_div,←Nat.cast_add,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),show (ENNReal.ofReal 512)=128*4 by norm_num,←mul_assoc,ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  exact_mod_cast h.trans_eq (mul_comm _ _)
def go (o:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,_,_,_=>false
  | L+1,a,p,b,q,u,v=>(o a p b q u v).or (match L%5 with
    | 0=>nf ((v+1)/2) fun h=>nf (u+v) fun m=>(go o L a p b q u h).and (go o L a p b q m h)
    | 1|3=>nf ((p+1)/2) fun h=>nf (a+p) fun m=>(go o L a h b q u v).and (go o L m h b q u v)
    | _=>nf ((q+1)/2) fun h=>nf (b+q) fun m=>(go o L a p b h u v).and (go o L a p m h u v))
lemma hs {x:ℝ} {a p:ℕ} (h:a≤x∧x≤a+2*p):(a≤x∧x≤a+2*((p+1)/2:ℕ))∨((a+p:ℕ)≤x∧x≤(a+p:ℕ)+2*((p+1)/2:ℕ)):=by
  have:p≤2*((p+1)/2):=by omega
  generalize (p+1)/2=d at *
  rify at this
  push_cast
  rcases le_total x (a+p) with t|t
  · exact .inl ⟨h.1,by linarith⟩
  · exact .inr ⟨t,by linarith⟩
lemma go_ {o:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool} {x y z:ℝ} {G:Prop} (g:∀a p b q u v:ℕ,o a p b q u v→(a≤x∧x≤a+2*p)→(b≤y∧y≤b+2*q)→(u≤z∧z≤u+2*v)→G) (L:ℕ):∀a p b q u v:ℕ,go o L a p b q u v→(a≤x∧x≤a+2*p)→(b≤y∧y≤b+2*q)→(u≤z∧z≤u+2*v)→G:=by
  induction L with
  | zero=>simp [go]
  | succ L i=>
    intro a p b q u v h A B C
    rw [go,Bool.or_eq_true] at h
    rcases h with h|h
    · exact g _ _ _ _ _ _ h A B C
    split at h<;>rw [nf_,nf_,Bool.and_eq_true] at h
    · exact (hs C).elim (i _ _ _ _ _ _ h.1 A B) (i _ _ _ _ _ _ h.2 A B)
    · exact (hs A).elim (i _ _ _ _ _ _ h.1 · B C) (i _ _ _ _ _ _ h.2 · B C)
    · exact (hs A).elim (i _ _ _ _ _ _ h.1 · B C) (i _ _ _ _ _ _ h.2 · B C)
    · exact (hs B).elim (i _ _ _ _ _ _ h.1 A · C) (i _ _ _ _ _ _ h.2 A · C)
lemma wn (f r S C s t k):w f r (-S) (-C) (-s) t k=w f r S C s t k:=lintegral_congr fun h=>by
  dsimp only
  rw [show 2*h*f*t*(-S)+4*h^3*(-C)=-(2*h*f*t*S+4*h^3*C) by ring,abs_neg,show 4/27*f^3*(-S)*(-s)^3=4/27*f^3*S*s^3 by ring,neg_sq,neg_sq]
lemma pe (f r x y:ℝ):∃a b,(0≤a∧a<π/2)∧(0≤b∧b<2*π)∧V f r x y=V f r a b:=by
  have p:Function.Periodic (fun z=>V f r z (2*z+(y-2*x))) (π/2):=fun z=>by
    simp only [V]
    rw [show 2*(z+π/2)+(y-2*x)=2*z+(y-2*x)+π by ring,show z+π/2-(2*z+(y-2*x)+π)=z-(2*z+(y-2*x))-π/2 by ring,sin_add_pi_div_two,cos_add_pi_div_two,sin_sub_pi_div_two,cos_sub_pi_div_two,sin_add_pi,cos_add_pi,neg_neg,neg_neg,wn,add_comm]
  have q (z):Function.Periodic (V f r z) (2*π):=fun y=>by
    simp only [V]
    rw [←sub_sub,sin_sub_two_pi,cos_sub_two_pi,sin_add_two_pi,cos_add_two_pi]
  obtain ⟨a,h,e⟩:=p.exists_mem_Ico₀ (by positivity) x
  obtain ⟨b,k,g⟩:=(q a).exists_mem_Ico₀ (by positivity) (2*a+(y-2*x))
  refine ⟨a,b,h,k,.trans ?_ (e.trans g)⟩
  ring_nf
lemma fn {i T:ℕ} (h:go (ok i T) 20 0 256 0 1024 0 16) (α θ f r:ℝ) (hf:f∈Set.Icc (0:ℝ) (1/2)) (hr:r∈Set.Icc (sin (i*(π/128))) (sin ((i+1:ℕ)*(π/128)))):ENNReal.ofReal ((T:ℝ)/512)≤w f r (sin (5*θ+α)) (cos (5*θ+α)) (sin (3*θ+α)) (sin (2*θ)) (cos (2*θ))+w f r (sin (5*(θ+π/2)+α)) (cos (5*(θ+π/2)+α)) (sin (3*(θ+π/2)+α)) (sin (2*(θ+π/2))) (cos (2*(θ+π/2))):=by
  obtain ⟨a,b,A,B,e⟩:=pe f r (5*θ+α) (2*θ)
  have E:w f r (sin (5*θ+α)) (cos (5*θ+α)) (sin (3*θ+α)) (sin (2*θ)) (cos (2*θ))+w f r (sin (5*(θ+π/2)+α)) (cos (5*(θ+π/2)+α)) (sin (3*(θ+π/2)+α)) (sin (2*(θ+π/2))) (cos (2*(θ+π/2)))=V f r (5*θ+α) (2*θ):=by
    rw [V,show 5*(θ+π/2)+α=5*θ+α+π/2+2*π by ring,show 3*(θ+π/2)+α=3*θ+α-π/2+2*π by ring,show 2*(θ+π/2)=2*θ+π by ring,show 5*θ+α-2*θ=3*θ+α by ring]
    simp only [sin_add_two_pi,cos_add_two_pi,sin_add_pi_div_two,cos_add_pi_div_two,sin_sub_pi_div_two,sin_add_pi,cos_add_pi]
  rw [E,e]
  have u:0<U:=by positivity
  have p:π=1024*U:=by rw [U];ring
  refine go_ (x:=a/U) (y:=b/U) (z:=64*f) (fun a p b q c d h A B C=>ok_ h ?_ ?_ ?_ ?_ C.1 C.2 hr.1 hr.2) 20 0 256 0 1024 0 16 h ?_ ?_ ?_
  · exact (le_div_iff₀ u).1 A.1
  · exact (div_le_iff₀ u).1 A.2
  · exact (le_div_iff₀ u).1 B.1
  · exact (div_le_iff₀ u).1 B.2
  · rw [le_div_iff₀ u,div_le_iff₀ u]
    push_cast
    constructor<;>linarith
  · rw [le_div_iff₀ u,div_le_iff₀ u]
    push_cast
    constructor<;>linarith
  · push_cast
    constructor<;>linarith [hf.1,hf.2]
end A
set_option maxHeartbeats 0 in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4:=by
  intro i a b α θ f r h _ k
  interval_cases i
  · exact A.fn (i:=44) (T:=1094) (by decide +kernel) α θ f r h k
  · exact A.fn (i:=45) (T:=1094) (by decide +kernel) α θ f r h k
  · exact A.fn (i:=46) (T:=1099) (by decide +kernel) α θ f r h k
  · exact A.fn (i:=47) (T:=1114) (by decide +kernel) α θ f r h k
