import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.lean (LTS 807173e). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/807173eab13862b94ac21a65b6f4527fabbbc49a/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)
/-!
Quintic integral bound, all 128 phase cells.

The analytic transfer lemmas, certified sine grid, Bernstein test and strip
integration below are adapted from @bigdegenenergy, PR #280360.
Source: https://github.com/lefttosolve2/open-math-agents/pull/280360
Git blob 93087c67ef0e1bde2b890d5fcb049ca41612a702.
-/
-- This version stores no tables: the kernel evaluates slot masks on a lattice and joins cell corners. Notes above describe the earlier proof.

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
def co (n:ℕ):ℤ:=(W (n%2048)).1.1.ediv (2^40)
noncomputable def C (n:ℕ):ℝ:=cos (n*U)
lemma cw:∀n<2048,(W n).1.2≤2^42:=by
  have:∀n<2048,((W n).1.2).ble (2^42):=by decide +kernel
  exact fun n h=>Nat.le_of_ble_eq_true (this n h)
lemma co_ (n):|C n*2^20-co n|≤5:=by
  have e:C n=cos ((n%2048:ℕ)*U):=by
    rw [C,←cos_add_nat_mul_two_pi ((n%2048:ℕ)*U) (n/2048)]
    congr 1
    have:(n:ℝ)=2048*(n/2048:ℕ)+(n%2048:ℕ):=by exact_mod_cast (Nat.div_add_mod n 2048).symm
    rw [U]
    linear_combination π/1024*this
  have h:=(W_ (n%2048)).1
  have g:=cw _ (Nat.mod_lt n (by decide):n%2048<2048)
  rw [←e,In] at h
  change |C n*2^20-((W (n%2048)).1.1/2^40:ℤ)|≤5
  generalize (W (n%2048)).1.1=a at *
  generalize (W (n%2048)).1.2=b at *
  have p:=Int.emod_add_mul_ediv a (2^40)
  have q:=Int.emod_nonneg a (b:=2^40) (by decide)
  have t:=Int.emod_lt_of_pos a (b:=2^40) (by decide)
  generalize a/2^40=l at *
  generalize a%2^40=r at *
  have p:(r:ℝ)+2^40*l=a:=by exact_mod_cast p
  have q:(0:ℝ)≤r:=by exact_mod_cast q
  have t:(r:ℝ)<2^40:=by exact_mod_cast t
  have g:(b:ℝ)≤2^42:=by exact_mod_cast g
  rw [abs_le,show (Z:ℝ)=2^60 by norm_num [Z]] at h
  rw [abs_le]
  constructor<;>linarith
lemma cv {s:ℝ} (h:0≤ s) (g:s≤1) (p A:ℝ):cos (p+s*A)≤(1-s)*cos p+s*cos (p+A)+A^2/8:=by
  have:ConvexOn ℝ Set.univ fun x=>x^2/2+cos x:=by
    refine Monotone.convexOn_univ_of_deriv (by fun_prop) ?_
    have:deriv (fun x:ℝ=>x^2/2+cos x)=fun x=>x-sin x:=by
      ext x
      have:HasDerivAt (fun x=>x^2/2+cos x) _ x:=((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_cos x)
      rw [this.deriv]
      norm_num
      ring
    rw [this]
    intro x y l
    have:=(abs_le.1 (abs_sin_sub_sin_le y x)).2
    rw [abs_of_nonneg (by linarith)] at this
    dsimp only
    linarith
  have:=this.2 (Set.mem_univ p) (Set.mem_univ (p+A)) (by linarith:0≤1-s) h (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1-s)*p+s*(p+A)=p+s*A by ring] at this
  nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (s-1/2))]
lemma cV {s:ℝ} (h:0≤ s) (g:s≤1) (p A:ℝ):|cos (p+s*A)-((1-s)*cos p+s*cos (p+A))|≤A^2/8:=by
  have a:=cv h g p A
  have b:=cv h g (p+π) A
  rw [show p+π+s*A=p+s*A+π by ring,show p+π+A=p+A+π by ring,cos_add_pi,cos_add_pi,cos_add_pi] at b
  rw [abs_le]
  constructor<;>linarith
def bl (s t a b c d:ℝ):ℝ:=(1-t)*((1-s)*a+s*b)+t*((1-s)*c+s*d)
lemma c2 {s t:ℝ} (h:0≤ s) (g:s≤1) (h':0≤t) (g':t≤1) (n m i j:ℕ):|cos (n*((j+s+(1-t)*4)*U)+m*(16*(i+t)*U))-bl s t (C (n*(j+4)+16*m*i)) (C (n*(j+5)+16*m*i)) (C (n*j+16*m*(i+1))) (C (n*(j+1)+16*m*(i+1)))|≤(n^2+(16*m-4*n)^2)*(U^2/8):=by
  have a:=cV h g ((n*(j+4)+16*m*i)*U+t*((16*m-4*n)*U)) (n*U)
  have b:=cV h' g' ((n*(j+4)+16*m*i)*U) ((16*m-4*n)*U)
  have c:=cV h' g' ((n*(j+4)+16*m*i)*U+n*U) ((16*m-4*n)*U)
  rw [show (n*(j+4)+16*m*i)*U+n*U+t*((16*m-4*n)*U)=(n*(j+4)+16*m*i)*U+t*((16*m-4*n)*U)+n*U by ring] at c
  simp only [C,bl]
  push_cast
  rw [show n*((j+s+(1-t)*4)*U)+m*(16*(i+t)*U)=(n*(j+4)+16*m*i)*U+t*((16*m-4*n)*U)+s*(n*U) by ring,show (n*(j+5)+16*m*i)*U=(n*(j+4)+16*m*i)*U+n*U by ring,show (n*j+16*m*(i+1))*U=(n*(j+4)+16*m*i)*U+(16*m-4*n)*U by ring,show (n*(j+1)+16*m*(i+1))*U=(n*(j+4)+16*m*i)*U+n*U+(16*m-4*n)*U by ring]
  rw [abs_le] at *
  have:=mul_le_mul_of_nonneg_left b.1 (sub_nonneg.2 g)
  have:=mul_le_mul_of_nonneg_left b.2 (sub_nonneg.2 g)
  have:=mul_le_mul_of_nonneg_left c.1 h
  have:=mul_le_mul_of_nonneg_left c.2 h
  constructor<;>linarith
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
def M (J:ℕ):ℕ:=cn (fun j=>(2^92)^j) J
lemma t1 (i:ℕ):Nat.testBit 1 i=decide (i=0):=by
  cases i<;>simp [Nat.testBit_succ]
def bt (v j:ℕ):ℕ:=if v.testBit (92*j) then 1 else 0
lemma an (v J:ℕ):v&&&M J=∑ j∈range J,bt v j*(2^92)^j:=by
  simp only [bt]
  refine Nat.eq_of_testBit_eq fun i=>?_
  have m:=tb (s:=92) (by decide) (d:=fun _=>1) (n:=J) (fun _ _=>Nat.one_lt_two_pow (by decide)) i
  simp only [one_mul] at m
  rw [tb (by decide) (fun j _=>by split;exacts [Nat.one_lt_two_pow (by decide),by positivity]),Nat.testBit_and,M,cn_,m,t1]
  by_cases k:i%92=0
  · rw [show 92*(i/92)=i by omega,k]
    cases v.testBit i<;>simp
  · split<;>simp [t1,k]
def ct (v w:ℕ):ℕ:=((v.land (M 1024)).add (w.land (M 1024))).mod (2^92-1)
lemma ct_ (v w:ℕ):ct v w≤∑ j∈range 1024,(bt v j+bt w j):=by
  have:(v&&&M 1024)+(w&&&M 1024)≡∑ j∈range 1024,(bt v j+bt w j)*1^j [MOD 2^92-1]:=by
    rw [an,an,←sum_add_distrib]
    simp only [←add_mul]
    exact Nat.ModEq.sum fun m _=>(Nat.ModEq.pow m (Nat.modEq_sub Nat.one_le_two_pow)).mul_left _
  refine (this.symm ▸ Nat.mod_le _ _:ct v w≤_).trans ?_
  simp
def e (q j:ℕ):ℕ:=j^(2*q)*1024^(6-2*q)
def K (J q d:ℕ):ℕ:=cn (fun j=>e q (j+d)*(2^92)^j) J
def tn (z:ℤ):ℕ:=match z with|.ofNat _=>0|.negSucc n=>n.succ
lemma tn_ (z:ℤ):tn z=(-z).toNat:=by cases z<;>simp [tn]
def pk (J:ℕ) (b:ℕ→ℤ):ℕ:=((cn (fun q=>(b q).toNat.mul (K J q 0)) 4).add ((2^91-1)*M J)).sub (cn (fun q=>(tn (b q)).mul (K J q 1)) 4)
def sg (J:ℕ) (b:ℕ→ℤ):ℕ:=cond ((cn (fun q=>(b q).natAbs) 4).blt (2^30)) ((pk J b).div (2^91)) 0
def X (b:ℕ→ℤ) (j:ℕ):ℤ:=∑ q∈range 4,((b q).toNat*e q j-(-b q).toNat*e q (j+1):ℤ)
lemma sg_ {J:ℕ} (o:J≤1024) {b:ℕ→ℤ} {i:ℕ} (h:(sg J b).testBit (92*i)):0<X b i:=by
  rw [sg] at h
  cases c:(cn (fun q=>(b q).natAbs) 4).blt (2^30)<;>rw [c] at h
  · simp at h
  rw [Nat.blt_eq,cn_] at c
  have t (j) (l:j<J):|X b j|≤2^30*1024^6:=by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun q=>((b q).natAbs*1024^6:ℤ)) fun q i=>?_).trans ?_)
    · have E (j) (l:j≤1024):e q j≤1024^6:=by
        rw [e,show 1024^6=1024^(2*q)*1024^(6-2*q) by rw [←pow_add];congr 1;have:=mem_range.1 i;omega]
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
  have p:pk J b=∑ j∈range J,(X b j+(2^91-1)).toNat*(2^92)^j:=by
    have:(∑ j∈range J,(X b j+(2^91-1)).toNat*(2^92)^j)+cn (fun q=>(-b q).toNat*K J q 1) 4=cn (fun q=>(b q).toNat*K J q 0) 4+(2^91-1)*M J:=by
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
  change (pk J b/2^91).testBit (92*i) at h
  rw [Nat.testBit_div_two_pow,p,tb (by decide) (fun j l=>by have:=abs_le.1 (t j l);omega),show (92*i+91)/92=i by omega,show (92*i+91)%92=91 by omega,Bool.and_eq_true] at h
  by_contra l
  rw [Nat.testBit_eq_false_of_lt (by omega)] at h
  simp at h
def fL (a b c d:ℤ) (n:ℕ):ℤ:=
  match n with
  | 0=>a
  | 1=>b
  | 2=>c
  | _=>d
lemma X_ {a b c d:ℤ} {j:ℕ} {h:ℝ} (x:0<X (fL a b c d) j) (l:j≤h*1024) (r:h*1024≤j+1):0<a+b*h^2+c*h^4+d*h^6:=by
  have p (q:ℕ) (b:ℤ):b.toNat*(A.e q j:ℝ)-(-b).toNat*(A.e q (j+1):ℝ)≤b*(h*1024)^(2*q)*1024^(6-2*q):=by
    have:(b.toNat:ℝ)-(-b).toNat=b:=by exact_mod_cast Int.toNat_sub_toNat_neg _
    have j0:(0:ℝ)≤j:=j.cast_nonneg
    have x0:=j0.trans l
    simp only [A.e]
    push_cast
    rw [←mul_assoc,←mul_assoc,←sub_mul]
    gcongr
    have u:(j:ℝ)^(2*q)≤(h*1024)^(2*q):=by gcongr
    have v:(h*1024)^(2*q)≤(j+1:ℝ)^(2*q):=by gcongr
    rw [←this,sub_mul]
    linarith [mul_le_mul_of_nonneg_left u b.toNat.cast_nonneg,mul_le_mul_of_nonneg_left v (-b).toNat.cast_nonneg]
  simp only [X,sum_range_succ,sum_range_zero,zero_add,fL] at x
  rify at x
  refine pos_of_mul_pos_left (b:=(1024:ℝ)^6) ?_ (by positivity)
  have:=p 0 a
  have:=p 1 b
  have:=p 2 c
  have:=p 3 d
  norm_num [mul_pow] at *
  linarith
def pm (i j:ℕ):ℕ:=nf (32*i) fun y=>fo (3*co (2*j)-3*co (8*j+y)-co (4*j+y)+co (14*j+2*y)-1300) fun a=>fo (36*co (6*j+y)-27*co (4*j)-9*2^20-14000) fun b=>fo (216*co (2*j)-20000) fun c=>sg 1024 (fL a b c (-226492416))
def pg (i j:ℕ):ℤ:=co (2*j)-co (8*j+32*i)-200
noncomputable def E (f:ℕ→ℕ→ℝ) (h:ℝ):ℝ:=3*f 2 0-3*f 8 2-f 4 2+f 14 4-928*(U^2/8)+(36*f 6 2-27*f 4 0-9-10944*(U^2/8))*h^2+(216*f 2 0-14688*(U^2/8))*h^4-216*h^6
lemma u2:U^2/8*2^20≤1.234:=by
  have:=pi_lt_d4
  have p:0<π:=pi_pos
  rw [U]
  nlinarith
lemma pm_ {i j u:ℕ} {h:ℝ} (o:(pm i j).testBit (92*u)) (l:u≤h*1024) (r:h*1024≤u+1):0<E (fun n m=>C (n*j+16*m*i)) h:=by
  rw [pm,nf_,fo_,fo_,fo_] at o
  have x:=X_ (sg_ le_rfl o) l r
  refine pos_of_mul_pos_left (b:=(2:ℝ)^20) (x.trans_le ?_) (by positivity)
  have k:=u2
  have a:=abs_le.1 (co_ (2*j))
  have b:=abs_le.1 (co_ (8*j+32*i))
  have c:=abs_le.1 (co_ (4*j+32*i))
  have d:=abs_le.1 (co_ (14*j+2*(32*i)))
  have e:=abs_le.1 (co_ (4*j))
  have f:=abs_le.1 (co_ (6*j+32*i))
  rw [E]
  simp only [show 14*j+16*4*i=14*j+2*(32*i) by ring,show ∀n,n*j+16*2*i=n*j+32*i from fun n=>by ring,show ∀n,n*j+16*0*i=n*j from fun n=>by ring]
  push_cast
  have p:=mul_nonneg (sq_nonneg h) (show 0≤(36*C (6*j+32*i)-27*C (4*j)-9-10944*(U^2/8))*2^20-(36*(co (6*j+32*i):ℝ)-27*co (4*j)-9*2^20-14000) by linarith)
  have q:=mul_nonneg (pow_nonneg (sq_nonneg h) 2) (show 0≤(216*C (2*j)-14688*(U^2/8))*2^20-(216*(co (2*j):ℝ)-20000) by linarith)
  linarith
lemma bp {s t a b c d:ℝ} (h:0≤ s) (g:s≤1) (h':0≤t) (g':t≤1) (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d):0<bl s t a b c d:=by
  have:=lt_min (lt_min ha hb) (lt_min hc hd)
  refine this.trans_le ?_
  generalize hm:min (min a b) (min c d)=m
  have:m≤a∧m≤b∧m≤c∧m≤d:=by simp [←hm]
  rw [bl]
  have:=sub_nonneg.2 g
  have:=sub_nonneg.2 g'
  calc
    m=(1-t)*((1-s)*m+s*m)+t*((1-s)*m+s*m):=by ring
    _≤_:=by gcongr<;>tauto
lemma ce {i j:ℕ} {s t h:ℝ} (hs:0≤ s) (gs:s≤1) (ht:0≤t) (gt:t≤1) (a:0<E (fun n m=>C (n*(j+4)+16*m*i)) h) (b:0<E (fun n m=>C (n*(j+5)+16*m*i)) h) (c:0<E (fun n m=>C (n*j+16*m*(i+1))) h) (d:0<E (fun n m=>C (n*(j+1)+16*m*(i+1))) h) {x y:ℝ} (hx:x=(j+s+(1-t)*4)*U) (hy:y=16*(i+t)*U):0<3*cos (2*x)-3*cos (8*x+2*y)-cos (4*x+2*y)+cos (14*x+4*y)+(36*cos (6*x+2*y)-27*cos (4*x)-9)*h^2+216*cos (2*x)*h^4-216*h^6:=by
  have p:=bp hs gs ht gt a b c d
  have q n m:=abs_le.1 (hx ▸ hy ▸ c2 hs gs ht gt n m i j)
  have q1:=q 2 0
  have q2:=q 8 2
  have q3:=q 4 2
  have q4:=q 14 4
  have q5:=q 4 0
  have q6:=q 6 2
  have h2:=sq_nonneg h
  have r1:=mul_le_mul_of_nonneg_left q5.2 h2
  have r2:=mul_le_mul_of_nonneg_left q6.1 h2
  have r3:=mul_le_mul_of_nonneg_left q1.1 (pow_nonneg h2 2)
  simp only [E,bl] at *
  norm_num at *
  linarith
lemma li {F:ℝ→ENNReal} {c:ℕ→ENNReal} {a w:ℝ} (hw:0≤w) (n:ℕ) (h:∀j<n,∀x∈Set.Ioo (a+j*w) (a+(j+1:ℕ)*w),c j≤F x):(∑ j∈range n,c j)*ENNReal.ofReal w≤∫⁻x in Set.Ioc a (a+n*w),F x:=by
  induction n with
  | zero=>simp
  | succ n i=>
    have l:a+n*w≤a+(n+1:ℕ)*w:=by gcongr;simp
    rw [←Set.Ioc_union_Ioc_eq_Ioc (by linarith [mul_nonneg n.cast_nonneg hw]) l,lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),sum_range_succ,add_mul]
    refine add_le_add (i fun j k=>h j (by omega)) ?_
    rw [←setLIntegral_congr Ioo_ae_eq_Ioc]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo (h n (by omega)))
    rw [setLIntegral_const,Real.volume_Ioo,show a+(n+1:ℕ)*w-(a+n*w)=w by push_cast;ring]
def ed {α:Type} (i j:ℕ) (f:ℕ→ℤ→α):α:=nf ((pm i (j+4)).land (pm (i+1) j)) fun m=>fo (min (pg i (j+4)) (pg (i+1) j)) fun g=>f m g
def em (i j:ℕ):ℕ:=pm i (j+4)&&&pm (i+1) j
def eg (i j:ℕ):ℤ:=min (pg i (j+4)) (pg (i+1) j)
def gs (g:ℤ):ℕ:=sg 1024 (fL g (-6291456) 0 0)
def go (i:ℕ):ℕ→ℕ→ℤ→ℕ→ℕ
  | 0,_,_,r=>r
  | n+1,m,g,r=>ed i n fun m' g'=>nf (r.add (ct (m.land m') (gs (min g g')))) fun r=>go i n m' g' r
def cc (i j:ℕ):ℕ:=ct (em i (j+1)&&&em i j) (gs (min (eg i (j+1)) (eg i j)))
lemma go_ (i n r):go i n (em i n) (eg i n) r=r+∑ j∈range n,cc i j:=by
  induction n generalizing r with
  | zero=>rfl
  | succ n k=>
    rw [go,ed,nf_,fo_,nf_]
    refine (k _).trans ?_
    rw [sum_range_succ,add_comm _ (cc i n),←add_assoc]
    rfl
def rw (i:ℕ):ℕ:=ed i 1024 fun m g=>go i 1024 m g 0
lemma rw_ (i):rw i=∑ j∈range 1024,cc i j:=by
  rw [rw,ed,nf_,fo_]
  exact (go_ i 1024 0).trans (zero_add _)
noncomputable def Y (x y h:ℝ):ENNReal:=(if 0<4/27*sin (5*x+y)*sin (3*x+y)^3+h^2*(sin (2*x)^2-4/3*sin (3*x+y)^2)+4*h^4*cos (2*x)-4*h^6 then (1:ENNReal) else 0)+(if 3*h^2<sin (5*x+y)*sin (3*x+y) then (1:ENNReal) else 0)
lemma id1 (x y h:ℝ):3*cos (2*x)-3*cos (8*x+2*y)-cos (4*x+2*y)+cos (14*x+4*y)+(36*cos (6*x+2*y)-27*cos (4*x)-9)*h^2+216*cos (2*x)*h^4-216*h^6=54*(4/27*sin (5*x+y)*sin (3*x+y)^3+h^2*(sin (2*x)^2-4/3*sin (3*x+y)^2)+4*h^4*cos (2*x)-4*h^6)∧cos (2*x)-cos (8*x+2*y)=2*(sin (5*x+y)*sin (3*x+y)):=by
  have a:cos (2*x)=cos (5*x+y-(3*x+y)):=by ring_nf
  have b:cos (8*x+2*y)=cos (5*x+y+(3*x+y)):=by ring_nf
  have c:cos (4*x+2*y)=cos (3*(3*x+y)-(5*x+y)):=by ring_nf
  have d:cos (14*x+4*y)=cos (3*(3*x+y)+(5*x+y)):=by ring_nf
  have e:cos (4*x)=1-2*sin (2*x)^2:=by rw [show 4*x=2*(2*x) by ring,cos_two_mul,cos_sq'];ring
  have f:cos (6*x+2*y)=1-2*sin (3*x+y)^2:=by rw [show 6*x+2*y=2*(3*x+y) by ring,cos_two_mul,cos_sq'];ring
  rw [e,f,c,d,a,b]
  generalize 5*x+y=p
  generalize 3*x+y=q
  rw [cos_sub,cos_add,cos_sub,cos_add,sin_three_mul]
  constructor<;>ring
lemma sl {i j:ℕ} {s t x y:ℝ} (hs:0≤ s) (gs':s≤1) (ht:0≤t) (gt:t≤1) (hx:x=(j+s+(1-t)*4)*U) (hy:y=16*(i+t)*U):(cc i j:ENNReal)*ENNReal.ofReal (1/1024)≤∫⁻h in Set.Ioi 0,Y x y h:=by
  refine le_trans ?_ ((li (F:=Y x y) (a:=0) (w:=1/1024) (by norm_num) 1024 (c:=fun u=>((bt (em i (j+1)&&&em i j) u+bt (gs (min (eg i (j+1)) (eg i j))) u:ℕ):ENNReal)) fun u _ h l=>?_).trans (lintegral_mono_set Set.Ioc_subset_Ioi_self))
  · rw [←Nat.cast_sum]
    gcongr
    exact ct_ _ _
  have l1:u≤h*1024:=by have:=l.1;linarith
  have l2:h*1024≤u+1:=by have:=l.2;push_cast at this;linarith
  have I:=id1 x y h
  rw [Y,Nat.cast_add]
  refine add_le_add ?_ ?_
  · rw [bt]
    split
    · next o=>
      rw [Nat.testBit_and,em,em,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o
      have:=ce hs gs' ht gt (by exact_mod_cast pm_ o.2.1 l1 l2) (by exact_mod_cast pm_ o.1.1 l1 l2) (by exact_mod_cast pm_ o.2.2 l1 l2) (by exact_mod_cast pm_ o.1.2 l1 l2) hx hy
      rw [if_pos (by linarith)]
      simp
    · simp
  · rw [bt]
    split
    · next o=>
      have o:=X_ (sg_ le_rfl o) l1 l2
      have q n m:=abs_le.1 (hx ▸ hy ▸ c2 hs gs' ht gt n m i j)
      have q1:=(q 2 0).1
      have q2:=(q 8 2).2
      have k:=u2
      have G (i j):(pg i j:ℝ)≤(C (2*j)-C (8*j+32*i))*2^20-190:=by
        have a:=abs_le.1 (co_ (2*j))
        have b:=abs_le.1 (co_ (8*j+32*i))
        rw [pg]
        push_cast
        linarith
      generalize hm:min (eg i (j+1)) (eg i j)=m at o
      have M:m≤pg i (j+4)∧m≤pg (i+1) j∧m≤pg i (j+1+4)∧m≤pg (i+1) (j+1):=by
        simp only [eg,←hm]
        omega
      have w (a b) (g:m≤pg a b):0<C (2*b)-C (8*b+32*a)-132*(U^2/8)-6*h^2:=by
        have g:(m:ℝ)≤pg a b:=by exact_mod_cast g
        have:=G a b
        push_cast at o
        linarith
      have p:=bp hs gs' ht gt (w _ _ M.1) (w _ _ M.2.2.1) (w _ _ M.2.1) (w _ _ M.2.2.2)
      simp only [show ∀a b,2*b+16*0*a=2*b from fun a b=>by ring,show ∀a b,8*b+16*2*a=8*b+32*a from fun a b=>by ring] at q1 q2
      simp only [bl,add_assoc] at *
      norm_num at p q1 q2 I ⊢
      rw [if_pos (by linarith)]
    · simp
lemma pr {f:ℝ→ENNReal} (h:Function.Periodic f π) (a:ℝ):∫⁻x in Set.Ioc a (a+π),f x=∫⁻x in Set.Icc 0 π,f x:=by
  have:=(isAddFundamentalDomain_Ioc pi_pos a).setLIntegral_eq (isAddFundamentalDomain_Ioc pi_pos 0) f fun ⟨g,n,e⟩ x=>by
    subst e
    change f (n•π+x)=_
    rw [add_comm]
    exact h.zsmul n x
  rw [this,zero_add]
  exact setLIntegral_congr Ioc_ae_eq_Icc
lemma yp (y h):Function.Periodic (Y · y h) π:=fun x=>by
  simp only [Y]
  rw [show 5*(x+π)+y=5*x+y+π+(2:ℕ)*(2*π) by push_cast;ring,show 3*(x+π)+y=3*x+y+π+(1:ℕ)*(2*π) by push_cast;ring,show 2*(x+π)=2*x+(1:ℕ)*(2*π) by push_cast;ring]
  simp only [sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,sin_add_pi]
  ring_nf
lemma fn (H:∀i<32,588232≤rw i) (y:ℝ) (h:y∈Set.Icc 0 (π/2)):ENNReal.ofReal (147058/512*(π/512))≤∫⁻x in Set.Icc 0 π,∫⁻h in Set.Ioi 0,Y x y h:=by
  have u:0<U:=by positivity
  have p:π=1024*U:=by rw [U];ring
  obtain ⟨i,l,t,t0,t1,e⟩:∃i:ℕ,i<32∧∃t:ℝ,0≤t∧t≤1∧y=16*(i+t)*U:=by
    have a:0≤y/(16*U):=div_nonneg h.1 (by positivity)
    have b:y=16*(y/(16*U))*U:=by field_simp
    rcases h.2.lt_or_eq with k|k
    · have k:y/(16*U)<32:=by rw [div_lt_iff₀ (by positivity)];linarith
      refine ⟨⌊y/(16*U)⌋₊,(Nat.floor_lt a).2 (by exact_mod_cast k),y/(16*U)-⌊y/(16*U)⌋₊,sub_nonneg.2 (Nat.floor_le a),?_,by rwa [add_sub_cancel]⟩
      linarith [Nat.lt_floor_add_one (y/(16*U))]
    · exact ⟨31,by decide,1,by norm_num,le_rfl,by push_cast;linarith⟩
  have f:=li (F:=fun x=>∫⁻h in Set.Ioi 0,Y x y h) (a:=(1-t)*4*U) (w:=U) u.le 1024 (c:=fun j=>(cc i j:ENNReal)*ENNReal.ofReal (1/1024)) fun j _ x k=>by
    have a:=k.1
    have b:=k.2
    push_cast at b
    exact sl (s:=x/U-j-(1-t)*4) (by rw [sub_sub,sub_nonneg,le_div_iff₀ u];linarith) (by rw [sub_sub,sub_le_iff_le_add,div_le_iff₀ u];linarith) t0 t1 (by field_simp;ring) e
  rw [show (1-t)*4*U+(1024:ℕ)*U=(1-t)*4*U+π by rw [p];norm_num,pr fun x=>lintegral_congr fun h=>yp y h x,←sum_mul,←Nat.cast_sum,←rw_] at f
  refine le_trans ?_ f
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have:(588232:ℝ)≤rw i:=by exact_mod_cast H i l
  rw [show 147058/512*(π/512)=588232*(1/1024)*U by rw [U];ring]
  gcongr
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma hh:∀i<32,588232≤rw i:=by
  intro i h
  refine Nat.le_of_ble_eq_true ?_
  interval_cases i<;>decide +kernel
end A
set_option maxRecDepth 100000 in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1:=fun a h=>A.fn A.hh a h
