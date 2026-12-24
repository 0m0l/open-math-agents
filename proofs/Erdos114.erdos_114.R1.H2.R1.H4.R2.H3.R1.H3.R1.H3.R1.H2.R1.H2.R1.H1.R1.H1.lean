import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
## A centered interval certificate for the sextic, upper left half-height box

Adapted from the integer interval and quadtree lemmas of @bigdegenenergy
in lefttosolve2/open-math-agents PR #279877, under the Apache 2.0 license.
The centered divided-difference enclosure, the witness search and this
box certificate are new. All interval endpoints are integers, with
scale 2^18 for the inputs. The finite checks use kernel reduction.
-/
-- Golf: one kernel-checked adaptive quadtree over the t-box; each cell finds a, b, R by reweighted least squares and Newton and certifies both sums with first-order Taylor bounds.

namespace A
def nf {α:Type} (n:ℕ) (f:ℕ→α):α:=n.rec (f 0) fun m _=>f m.succ
lemma nf_ {α} (n) (f:ℕ→α):nf n f=f n:=by cases n<;>rfl
def fr (x:ℚ) {α:Type} (f:ℚ→α):α:=(match x.num with|.ofNat n=>nf n fun n=>nf x.den fun d=>f (mkRat (.ofNat n) d)|.negSucc n=>nf n fun n=>nf x.den fun d=>f (mkRat (.negSucc n) d))
lemma fr_ (x) {α} (f:ℚ→α):fr x f=f x:=by
  have:=Rat.mkRat_self x
  rw [fr]
  split<;>rw [nf_,nf_]<;>simp_all
abbrev G:=ℚ×ℚ
def fg (x:G) {α:Type} (f:G→α):α:=fr x.1 fun a=>fr x.2 fun b=>f (a,b)
lemma fg_ (x) {α} (f:G→α):fg x f=f x:=by rw [fg,fr_,fr_]
def ad (x y:G):G:=(x.1+y.1,x.2+y.2)
def ml (x y:G):G:=(x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def sc (q:ℚ) (x:G):G:=(q*x.1,q*x.2)
def pw (z:G) (n:ℕ):G:=n.rec (1,0) fun _ r=>fg (ml r z) id
def su (n:ℕ) (f:ℕ→ℚ):ℚ:=n.rec 0 fun i r=>fr (r+f i) id
def sq (n:ℕ):ℕ:=nf (2^(n.log2/2+1)) fun s=>nf ((s+n/s)/2+1) fun s=>nf ((s+n/s)/2+1) fun s=>(s+n/s)/2+1
def nu (x:G):ℚ:=fr (sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat/2^12) id
def rh (s r:ℚ) (j:ℕ):ℚ:=fr ((s+r)^j-s^j-j*s^(j-1)*r) id
section
variable (N:ℕ) (c:ℕ→ℚ) (z:G) (r:ℚ)
def vv (j:ℕ):G:=ad (pw z j) (sc (-1) (pw z (N-1)))
def dd (j:ℕ):G:=ad (sc j (pw z (j-1))) (sc (-(N-1:ℕ)) (pw z (N-1-1)))
def rr (j:ℕ):ℚ:=rh (nu z) r j+rh (nu z) r (N-1)
def Qb (b:G) (j:ℕ):ℚ:=fr (nu (ad (1,0) (ml b (vv N z j)))+nu b*(r*nu (dd N z j)+rr N z r j)) id
def uu (j:ℕ):G:=ad (sc N (ad (1,0) (sc (-1) (pw z (j+1))))) (sc (-(j+1:ℕ)) (ad (1,0) (sc (-1) (pw z N))))
def Pb (a:G) (j:ℕ):ℚ:=fr (nu (ad (uu N z j) (sc (-(j+1:ℕ)) (ml a (vv N z j))))+r*nu (ad (sc (-(N*(j+1:ℕ))) (pw z j)) (sc (j+1:ℕ) (ad (sc N (pw z (N-1))) (sc (-1) (ml a (dd N z j))))))+(N*rh (nu z) r (j+1)+(j+1:ℕ)*(rh (nu z) r N+nu a*rr N z r j))) id
def c1 (b:G) (R:ℚ):Bool:=su (N-1) (fun j=>(j+1:ℕ)*c (j+1)*Qb N z r b j*R^j)<N*R^(N-1)
def c2 (a:G) (R:ℚ):Bool:=su (N-1) (fun j=>c (j+1)*Pb N z r a j*R^(j+1))≤N*(1999/1000)
def rn (x:ℚ):ℚ:=⌊x*256⌋/256
def st (u v:ℕ→G) (q:ℕ→ℚ) (b:G):G:=
  let g j:=fr (q j/max (nu (ad (u j) (ml b (v j)))) (1/32)) id
  fr (-1/(su (N-1) (fun j=>g j*((v j).1*(v j).1+(v j).2*(v j).2))+1/100)) fun e=>fg (rn (e*su (N-1) fun j=>g j*((v j).1*(u j).1+(v j).2*(u j).2)),rn (e*su (N-1) fun j=>g j*((v j).1*(u j).2-(v j).2*(u j).1))) id
def nR (b:G) (R:ℚ):ℚ:=fr (max (3/4) (min 2 (⌈(R-(N*R^(N-1)-su (N-1) fun j=>(j+1:ℕ)*c (j+1)*Qb N z r b j*R^j)/(N*(N-1:ℕ)*R^(N-2)-su (N-1) fun j=>j*(j+1:ℕ)*c (j+1)*Qb N z r b j*R^(j-1)))*4096⌉/4096))) id
def sb (b:G):G:=st N (fun _=>(1,0)) (vv N z) (fun j=>(j+1:ℕ)*c (j+1)) b
def sa (a:G):G:=st N (uu N z) (fun j=>sc (-(j+1:ℕ)) (vv N z j)) (fun j=>c (j+1)) a
end
def ou (z:G) (w:ℚ):Bool:=1 < max (|z.1|-w) 0^2+max (|z.2|-w) 0^2
def go (N:ℕ) (c:ℕ→ℚ):ℕ→ℚ→G→G→G→ℚ→Bool
  | 0,_,_,_,_,_=>false
  | n+1,w,z,b,a,R=>ou z w||fr (17/12*w) fun r=>fg (sb N c z b) fun b=>fg (sb N c z b) fun b=>fg (sa N c z a) fun a=>fg (sa N c z a) fun a=>fr (nR N c z r b R) fun R=>fr (nR N c z r b R+1/4096) fun R=>c1 N c z r b R&&c2 N c z r a R||fr (w/2) fun w=>go N c n w (z.1+w,z.2+w) b a R&&go N c n w (z.1-w,z.2+w) b a R&&go N c n w (z.1+w,z.2-w) b a R&&go N c n w (z.1-w,z.2-w) b a R
def K (x:G):ℂ:=⟨x.1,x.2⟩
lemma Ka (x y):K (ad x y)=K x+K y:=by apply Complex.ext<;>simp [K,ad]
lemma Km (x y):K (ml x y)=K x*K y:=by apply Complex.ext<;>simp [K,ml]
lemma Ks (q x):K (sc q x)=q*K x:=by apply Complex.ext<;>simp [K,sc]
lemma Kp (z n):K (pw z n)=K z^n:=by
  induction n with
  | zero=>apply Complex.ext<;>simp [K,pw]
  | succ n h=>rw [pow_succ,←h,←Km];exact congrArg K (fg_ _ _)
lemma K1:K (1,0)=1:=by apply Complex.ext<;>simp [K]
lemma su_ (n f):su n f=∑ i∈Finset.range n,f i:=by
  induction n with
  | zero=>rfl
  | succ n h=>rw [Finset.sum_range_succ,←h];exact fr_ _ _
lemma s1 {s:ℕ} (n:ℕ) (h:0<s):n≤((s+n/s)/2+1)^2:=by
  have a:=Nat.lt_mul_div_succ n h
  have b:s+n/s≤2*((s+n/s)/2)+1:=by omega
  generalize (s+n/s)/2=m at *
  generalize n/s=q at *
  nlinarith [sq_nonneg ((s:ℤ)-q-1)]
lemma sq_ (n):n≤ sq n^2:=by
  rw [sq,nf_,nf_,nf_]
  exact s1 n (Nat.succ_pos _)
lemma nu_ (x):‖K x‖≤nu x:=by
  have h:(x.1*x.1+x.2*x.2)*2^24≤(sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat:ℚ)^2:=by
    refine (Int.le_ceil _).trans ?_
    refine le_trans ?_ (Nat.cast_le.2 (sq_ _)|>.trans_eq (Nat.cast_pow _ _))
    exact_mod_cast Int.self_le_toNat _
  have e:nu x=sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat/2^12:=fr_ _ _
  rw [Complex.norm_def,e]
  generalize sq _=s at *
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  rify at h
  simp only [K,Complex.normSq_mk]
  push_cast
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith
lemma ex {z d:ℂ} {s r:ℝ} (h:‖z‖≤ s) (k:‖d‖≤r) (j:ℕ):‖(z+d)^j-z^j-j*z^(j-1)*d‖≤(s+r)^j-s^j-j*s^(j-1)*r:=by
  have s0:=(norm_nonneg z).trans h
  have r0:=(norm_nonneg d).trans k
  rcases j with _|j
  · simp
  induction j with
  | zero=>simp
  | succ j i=>
    simp only [Nat.add_sub_cancel] at *
    rw [show (z+d)^(j+1+1)-z^(j+1+1)-(j+1+1:ℕ)*z^(j+1)*d=(z+d)*((z+d)^(j+1)-z^(j+1)-(j+1:ℕ)*z^j*d)+(j+1:ℕ)*z^j*d*d by push_cast;ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤(s+r)*((s+r)^(j+1)-s^(j+1)-(j+1:ℕ)*s^j*r)+(j+1:ℕ)*s^j*r*r:=by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h k)
      _=_:=by push_cast;ring
section
variable {N:ℕ} {c:ℕ→ℚ} {z:G} {r:ℚ} {t:ℂ} (h:‖t-K z‖≤r)
include h
lemma rj (j:ℕ):‖t^j-K z^j-j*K z^(j-1)*(t-K z)‖≤rh (nu z) r j:=by
  have:=ex (nu_ z) h j
  rw [add_sub_cancel] at this
  rw [rh,fr_]
  exact_mod_cast this
lemma vr (j:ℕ):‖t^j-t^(N-1)-K (vv N z j)-K (dd N z j)*(t-K z)‖≤rr N z r j:=by
  have a:=norm_sub_le_of_le (rj h j) (rj h (N-1))
  rw [rr,Rat.cast_add]
  refine le_of_eq_of_le (congrArg _ ?_) a
  simp only [vv,dd,Ka,Ks,Kp]
  push_cast
  ring
lemma Q_ (b:G) (j:ℕ):‖1+K b*(t^j-t^(N-1))‖≤Qb N z r b j:=by
  rw [Qb,fr_,id]
  push_cast
  have a:=nu_ (ad (1,0) (ml b (vv N z j)))
  rw [Ka,Km,K1] at a
  have e:1+K b*(t^j-t^(N-1))=1+K b*K (vv N z j)+K b*(K (dd N z j)*(t-K z)+(t^j-t^(N-1)-K (vv N z j)-K (dd N z j)*(t-K z))):=by ring
  rw [e]
  have k:=(norm_add_le_of_le a ((norm_mul_le _ _).trans (mul_le_mul (nu_ b) (norm_add_le_of_le ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul h (nu_ (dd N z j)) (norm_nonneg _) ((norm_nonneg _).trans h)))) (vr (N:=N) h j)) (norm_nonneg _) ((norm_nonneg _).trans (nu_ b)))))
  exact k.trans_eq (by ring)
lemma P_ (a:G) (j:ℕ):‖(N:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^N+K a*(t^j-t^(N-1)))‖≤Pb N z r a j:=by
  rw [Pb,fr_,id]
  push_cast
  have A:=nu_ (ad (uu N z j) (sc (-(j+1:ℕ)) (ml a (vv N z j))))
  have B:=mul_le_mul h (nu_ (ad (sc (-(N*(j+1:ℕ))) (pw z j)) (sc (j+1:ℕ) (ad (sc N (pw z (N-1))) (sc (-1) (ml a (dd N z j))))))) (norm_nonneg _) ((norm_nonneg _).trans h)
  have C:=mul_le_mul_of_nonneg_left (rj h (j+1)) N.cast_nonneg
  have D:=mul_le_mul_of_nonneg_left (norm_sub_le_of_le (rj h N) ((norm_mul_le _ _).trans (mul_le_mul (nu_ a) (vr (N:=N) h j) (norm_nonneg _) ((norm_nonneg _).trans (nu_ a))))) (j+1).cast_nonneg
  rw [←norm_mul] at B
  rw [←Complex.norm_natCast,←norm_mul] at C D
  simp only [Complex.norm_natCast] at C D
  have k:=norm_add_le_of_le (norm_add_le_of_le A B) (norm_sub_le_of_le D C)
  refine le_of_eq_of_le ?_ (k.trans_eq (by push_cast;ring))
  congr 1
  simp only [uu,Ka,Ks,Km,Kp,K1,Nat.add_sub_cancel]
  push_cast
  ring
end
def P (N:ℕ) (c:ℕ→ℝ) (w:ℚ) (z:G):Prop:=∀t:ℂ,‖t‖≤1→|t.re-z.1|≤w→|t.im-z.2|≤w→∃(R:ℝ) (b a:ℂ),0<R∧(∑ j∈Finset.range (N-1),((j+1:ℕ):ℝ)*c (j+1)*‖1+b*(t^j-t^(N-1))‖*R^j)<N*R^(N-1)∧(∑ j∈Finset.range (N-1),c (j+1)*‖(N:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^N+a*(t^j-t^(N-1)))‖*R^(j+1))≤N*(1999/1000:ℝ)
lemma sp {N c w x y} (a:P N c (w/2) (x+w/2,y+w/2)) (b:P N c (w/2) (x-w/2,y+w/2)) (d:P N c (w/2) (x+w/2,y-w/2)) (e:P N c (w/2) (x-w/2,y-w/2)):P N c w (x,y):=by
  intro t h i j
  rw [abs_le] at i j
  dsimp only at i j
  rcases le_total (x:ℝ) t.re with k|k<;>rcases le_total (y:ℝ) t.im with l|l
  · apply a t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply d t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply b t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply e t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
lemma ck {N:ℕ} {c:ℕ→ℚ} (hc:∀j,0≤c j) {w:ℚ} {z b a:G} {R:ℚ} (p:0<R) (h:c1 N c z (17/12*w) b R) (k:c2 N c z (17/12*w) a R):P N (c ·) w z:=by
  intro t _ i j
  have H:‖t-K z‖≤(17/12*w:ℚ):=by
    have w0:=(abs_nonneg _).trans i
    refine (sq_le_sq₀ (norm_nonneg _) (by push_cast;positivity)).1 ?_
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have a:=sq_le_sq' (by linarith [(abs_le.1 i).1]) (abs_le.1 i).2
    have b:=sq_le_sq' (by linarith [(abs_le.1 j).1]) (abs_le.1 j).2
    simp only [K,Complex.sub_re,Complex.sub_im]
    push_cast
    nlinarith
  have C j:(0:ℝ)≤c j:=by exact_mod_cast hc j
  have R0:(0:ℝ)<R:=by exact_mod_cast p
  rw [c1,su_,decide_eq_true_eq] at h
  rw [c2,su_,decide_eq_true_eq] at k
  rify at h k
  refine ⟨R,K b,K a,R0,h.trans_le' (Finset.sum_le_sum fun j _=>?_),k.trans' (Finset.sum_le_sum fun j _=>?_)⟩
  · have:=Q_ (N:=N) H b j
    have:=C (j+1)
    push_cast at *
    gcongr
  · have:=P_ (N:=N) H a j
    have:=C (j+1)
    gcongr
lemma go_ {N:ℕ} {c:ℕ→ℚ} (hc:∀j,0≤c j) (n:ℕ):∀{w z b a R},go N c n w z b a R→P N (c ·) w z:=by
  induction n with
  | zero=>simp [go]
  | succ n i=>
    intro w z b a R h
    simp only [go,fr_,fg_,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|h|h
    · intro t u j k
      rw [ou,decide_eq_true_eq] at h
      rify at h
      have a:max (|(z.1:ℝ)|-w) 0≤|t.re|:=max_le (by have:=abs_sub_abs_le_abs_sub (z.1:ℝ) t.re;rw [abs_sub_comm] at this;linarith) (abs_nonneg _)
      have b:max (|(z.2:ℝ)|-w) 0≤|t.im|:=max_le (by have:=abs_sub_abs_le_abs_sub (z.2:ℝ) t.im;rw [abs_sub_comm] at this;linarith) (abs_nonneg _)
      have a:=pow_le_pow_left₀ (le_max_right _ _) a 2
      have b:=pow_le_pow_left₀ (le_max_right _ _) b 2
      rw [sq_abs] at a b
      have:=pow_le_one₀ (n:=2) (norm_nonneg t) u
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at this
      linarith
    · refine ck hc ?_ h.1 h.2
      rw [nR,fr_,id]
      exact add_pos (lt_max_of_lt_left (by norm_num)) (by norm_num)
    · exact sp (i h.1.1.1) (i h.1.1.2) (i h.1.2) (i h.2)
def c:ℕ→ℚ:=fun k=>([0,23/40,393/500,3/5,3/4]:List ℚ).getD k 0
lemma hc (j):0≤c j:=by
  rcases j with _|_|_|_|_|_|_|j<;>norm_num [c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b:P 6 (c ·) (1/4) ((-3/4),(1/4))∧P 6 (c ·) (1/4) ((-1/4),(1/4)):=by
  constructor<;>repeat' first|exact go_ hc 4 (b:=(0,0)) (a:=(0,0)) (R:=2) (by decide +kernel)|apply sp
end A
set_option maxHeartbeats 0 in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1:=by
  intro t h x0 x1 y0 y1
  have H:=(le_total t.re (-1/2)).elim (fun k=>A.b.1 t h (by rw [abs_le];push_cast;constructor<;>linarith) (by rw [abs_le];push_cast;constructor<;>linarith)) fun k=>A.b.2 t h (by rw [abs_le];push_cast;constructor<;>linarith) (by rw [abs_le];push_cast;constructor<;>linarith)
  obtain ⟨R,b,a,r,p,q⟩:=H
  refine ⟨R,b,a,r,?_,?_⟩
  · convert p using 1<;>norm_num [Finset.sum_range_succ,A.c]
  · convert q using 1<;>norm_num [Finset.sum_range_succ,A.c]
