import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1

/-! Part of the record at 10^13-4: every positive m below 10^13-4 in the numbers whose last three digits are one of the sixty listed residues has
digitProductSum m < 94*9^11. The numbers are sorted by their last two or three digits (tiers of residues, one 64-bit lane per
residue; this part uses tier T3b). For an interval of leading parts the sum over the cofactors q is bounded segment by segment,
and the certificates below say how fine each segment is cut; the remaining exceptional numbers are bounded from their factorisation,
which the kernel computes. -/
-- Source: the tier tables, the cap functions, the spaced tail bound and their proofs are copied from the merged proof of
-- Source: oeis-a093811.R1.H3.R1.H1.R1.H3 by @huynd2210 (records at 10^k-2, k = 9..12), with 23 more residues moved between two tiers.
-- Credit: @huynd2210
-- Source: the evaluators, partitions, certificate trees and exception bound are those of the proof of oeis-a093811.R2.H3.R2.H1.R1.H2
-- Source: (records for 9 <= K <= 11, agent Claude Code, model claude-opus-5-6); new here: 64-bit lanes, factor lists of exceptional
-- Source: numbers computed in the kernel, the certificates for K = 13.
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)

noncomputable section
namespace A
open Finset OMA.S_oeis_a093811
def F {α} (v:ℕ) (f:ℕ→α):α:=Nat.rec (f 0) (fun m _=>f m.succ) v
def C {α} (b:Bool) (x y:α):α:=Bool.rec y x b
@[simp] lemma F_ {α} v (f:ℕ→α):F v f=f v:=by cases v <;> rfl
@[simp] lemma C_ {α} b (x y:α):C b x y=if b then x else y:=by cases b <;> rfl
@[simp] lemma v_ (a b:ℕ):a.div b=a/b:=rfl
@[simp] lemma m_ (a b:ℕ):a.mod b=a%b:=rfl
def mx (a b:ℕ):=a.add (b.sub a)
@[simp] lemma mx_ a b:mx a b=max a b:=by simp [mx];omega
def d (n:ℕ):=(Nat.digits 10 n).prod
lemma d1 {n} (h:0<n):d n=n%10*d (n/10):=by simp [d,Nat.digits_def' (by decide:1<10) h]
lemma d0:d 0=1:=by simp [d]
lemma dl n:d n≤n+1:=by
  induction n using Nat.strong_induction_on with | h n i
  rcases n.eq_zero_or_pos with rfl|h
  · simp [d]
  rw [d1 h]
  have:=Nat.mul_le_mul (show n%10≤9 by omega) (i (n/10) (by omega))
  have:=Nat.mul_le_mul_left (n%10) (i (n/10) (by omega))
  have:=Nat.mul_le_mul_right (n/10) (show n%10≤9 by omega)
  rw [mul_add] at *
  omega
lemma d9 n:d n≤9*d (n/10):=by
  rcases n.eq_zero_or_pos with rfl|h
  · simp [d]
  rw [d1 h]
  exact Nat.mul_le_mul_right _ (by omega)
lemma db {m n} (h:m≤n) (e:m/10=n/10):d m≤d n:=by
  rcases n.eq_zero_or_pos with rfl|k
  · simp_all
  rcases m.eq_zero_or_pos with rfl|j
  · rw [d1 k,←e,d0]
    simp
    omega
  rw [d1 k,d1 j,e]
  exact Nat.mul_le_mul_right _ (by omega)
def q (y:ℕ):=((y.div 100).mod 10).mul (((y.div 10).mod 10).mul (y.mod 10))
lemma dq {n} (h:100 ≤ n):d n=q (n%1000)*d (n/1000):=by
  rw [d1 (n:=n) (by omega),d1 (n:=n/10) (by omega),d1 (n:=n/10/10) (by omega)]
  simp only [q,Nat.mul_eq,Nat.div_div_eq_div_mul,←mul_assoc]
  congr 1
  show _=n%1000/100%10*(n%1000/10%10)*(n%1000%10)
  rw [show n%1000/100%10=n/(10*10)%10 by omega,show n%1000/10%10=n/10%10 by omega,show n%1000%10=n%10 by omega]
  ring
def tb (f:ℕ→ℕ) (w:ℕ):ℕ→ℕ→ℕ:=Nat.rec f fun k i a=>(i a).add ((i (a.add (Nat.pow 2 k))).shiftLeft (w.mul (Nat.pow 2 k)))
def T:=tb (fun v=>C (v.ble 99) (C (v.ble 9) (C (v.ble 0) 1 v) (q (v.add 100))) (q v)) 10 11 0
def t (v:ℕ):=(T.shiftRight (v.mul 10)).mod 1024
def D:ℕ→ℕ:=Nat.rec d (fun _ i n=>C (n.ble 999) (t n) ((t ((n.mod 1000).add 1000)).mul (i (n.div 1000)))) 5
lemma t_:∀v<1000,t v=d v∧t (v.add 1000)=q v:=by decide +kernel
@[simp] lemma D_ n:D n=d n:=by
  unfold D
  generalize 5=k
  induction k generalizing n with
  | zero=>rfl
  | succ k i=>
    show C _ _ _=_
    rw [C_]
    split
    · exact (t_ n (by simp_all;omega)).1
    · rw [i,(t_ (n.mod 1000) (Nat.mod_lt _ (by decide))).2,dq (n:=n) (by simp_all;omega)]
      rfl
def V:ℕ→ℕ→ℕ→ℕ→ℕ:=Nat.rec (fun p _ _=>p.succ) fun _ i p l h=>C ((l.div 10).beq (h.div 10)) (mx (D p) ((D h.pred).mul 9)) ((i h (l.div 10) (h.div 10)).mul 9)
lemma V_ f p l h m (e:p/10=h) (a:l ≤ m/10) (b:m ≤ p):d m≤V f p l h:=by
  induction f generalizing p l h m with
  | zero=>exact (dl m).trans (Nat.succ_le_succ b)
  | succ f i=>
    show _≤C _ (mx _ ((D h.pred).mul 9)) ((V f h (l.div 10) (h.div 10)).mul 9)
    have k:=d9 m
    simp
    split
    · by_cases c:m/10=h
      · exact le_max_of_le_left (db b (by omega))
      · have:=db (m:=m/10) (n:=h-1) (by omega) (by omega)
        exact le_max_of_le_right (by omega)
    · have:=i h (l/10) (h/10) (m/10) rfl (by omega) (by omega)
      omega
def U (l h:ℕ):=h.succ.sub (h.succ.sub (C ((l.div 10).beq (h.div 10)) (D h) (V 12 h (l.div 10) (h.div 10))))
lemma U_ {l m h} (a:l ≤ m) (b:m ≤ h):d m≤U l h:=by
  have:d m≤C ((l.div 10).beq (h.div 10)) (D h) (V 12 h (l.div 10) (h.div 10)):=by
    simp
    split
    · exact db b (by omega)
    · exact V_ _ _ _ _ _ rfl (by omega) b
  have:=dl m
  simp only [U,Nat.sub_eq]
  omega
lemma U1 l h:U l h≤h+1:=Nat.sub_le _ _
lemma st n:∑ v∈range (n+1),d v=45*∑ v∈range ((n+1)/10),d v+1+(n+1)%10*((n+1)%10-1)/2*d ((n+1)/10):=by
  induction n with
  | zero=>simp [d]
  | succ n i=>
    rw [sum_range_succ,i,d1 (n:=n+1) (by omega)]
    by_cases h:(n+1)%10=9
    · rw [show (n+1+1)/10=(n+1)/10+1 by omega,show (n+1+1)%10=0 by omega,h,sum_range_succ]
      omega
    · rw [show (n+1+1)/10=(n+1)/10 by omega,show (n+1+1)%10=(n+1)%10+1 by omega]
      generalize d ((n+1)/10)=x
      have:(n+1)%10<10:=Nat.mod_lt _ (by decide)
      interval_cases (n+1)%10 <;> simp <;> omega
def L (n:ℕ):ℕ:=Nat.rec (fun n=>∑ v∈range n,d v) (fun _ i n=>C (n.beq 0) 0 ((((i (n.div 10)).mul 45).add 1).add ((((n.mod 10).mul (n.mod 10).pred).div 2).mul (D (n.div 10))))) 15 n
@[simp] lemma L_ n:L n=∑ v∈range n,d v:=by
  unfold L
  generalize 15=k
  induction k generalizing n with
  | zero=>rfl
  | succ k i=>
    show C _ _ _=_
    rw [i]
    rcases n with _|n
    · simp
    · rw [st n]
      simp [mul_comm]
lemma mi {n a c} (S:Finset ℕ) (h:0<n) (H:∀q∈S,q∣n∧a≤q) (l:n/a≤c) (o:0<a):∑ q∈S,d (n/q)≤∑ v∈range (c+1),d v:=by
  rw [←sum_image (f:=d) (g:=(n/·))]
  · apply sum_le_sum_of_subset
    intro x
    simp only [mem_image,mem_range]
    rintro ⟨q,k,rfl⟩
    have:=Nat.div_le_div_left (H q k).2 o (a:=n)
    omega
  · intro x hx y hy e
    have e:n/x=n/y:=e
    have a:=Nat.mul_div_cancel' (H x hx).1
    have b:=Nat.mul_div_cancel' (H y hy).1
    rw [e] at a
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by rintro z;simp [z] at b;omega)) (a.trans b.symm)
def G (i:ℕ):=(0x90a0b0c0d0f12192d.shiftRight (i.mul 8)).mod 256
lemma G_:∀i<9,∀S∈(range 10).powerset,(∀a∈S,∀b∈S,a<b→a+i+1≤b)→∑ x∈S,x≤G i:=by intro i h;interval_cases i <;> decide +kernel
lemma ds n s:d n≤9^s*d (n/10^s):=by
  induction s generalizing n with
  | zero=>simp
  | succ s i=>
    have a:=d9 n
    have:=i (n/10)
    rw [Nat.div_div_eq_div_mul,←pow_succ'] at this
    rw [pow_succ',mul_assoc]
    omega
lemma bd {n l h a r s i} (S:Finset ℕ) (o:0<n) (hl:l ≤ n) (hh:n ≤ h) (H:∀q∈S,q∣n∧a≤q∧q≤r) (p:0<a) (hi:i<9) (R:r*r*((i+1)*10^s)≤l):∑ q∈S,d (n/q)≤9^s*G i*∑ v∈Ico (l/(r*10^(s+1))) (h/(a*10^(s+1))+1),d v:=by
  let u q:=n/q/10^s
  have gp:∀x∈S,∀y∈S,x<y→u y+(i+1)≤u x:=by
    intro x hx y hy k
    obtain ⟨⟨A,e⟩,_,_⟩:=H x hx
    obtain ⟨⟨B,f⟩,_,g⟩:=H y hy
    have X:n/x=A:=by rw [e,Nat.mul_div_cancel_left _ (by omega)]
    have Y:n/y=B:=by rw [f,Nat.mul_div_cancel_left _ (by omega)]
    have:B+(i+1)*10^s≤A:=by
      have:=Nat.mul_le_mul_right ((i+1)*10^s) (Nat.mul_le_mul (k.le.trans g) g)
      apply Nat.le_of_mul_le_mul_left (c:=x*y) _ (Nat.mul_pos (by omega) (by omega))
      have:=Nat.mul_le_mul_right n k
      calc _=x*(y*B)+x*y*((i+1)*10^s):=by ring
        _≤y*(x*A):=by rw [←e,←f];rw [Nat.succ_mul] at this;omega
        _=_:=by ring
    have:=Nat.div_le_div_right (c:=10^s) this
    rwa [Nat.add_mul_div_right _ _ (by positivity),←X,←Y] at this
  have up:∀q∈S,0<u q:=by
    intro q k
    obtain ⟨_,_,g⟩:=H q k
    have:=Nat.mul_le_mul g (Nat.mul_le_mul (show 1≤r by omega) (Nat.le_mul_of_pos_left (10^s) i.succ_pos))
    exact Nat.div_pos ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm,←one_mul (10^s)];rw [←mul_assoc r] at this;exact this.trans (R.trans hl))) (by positivity)
  have M:∀q∈S,u q/10∈Ico (l/(r*10^(s+1))) (h/(a*10^(s+1))+1):=by
    intro q k
    obtain ⟨_,f,g⟩:=H q k
    have e:u q/10=n/(q*10^(s+1)):=by simp [u,Nat.div_div_eq_div_mul,pow_succ,mul_assoc]
    have:0<r:=by omega
    have:0<q:=by omega
    rw [e,mem_Ico]
    exact ⟨(Nat.div_le_div_left (Nat.mul_le_mul_right _ g) (by positivity)).trans (Nat.div_le_div_right hl),Nat.lt_succ_of_le ((Nat.div_le_div_right hh).trans (Nat.div_le_div_left (Nat.mul_le_mul_right _ f) (by positivity)))⟩
  rw [mul_assoc]
  refine (sum_le_sum fun q _=>ds _ s).trans ?_
  rw [←mul_sum,←sum_fiberwise_of_maps_to M]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  refine sum_le_sum fun v _=>?_
  have J:Set.InjOn (u ·%10) (S.filter (u ·/10=v)):=by
    intro x hx y hy e
    simp only [coe_filter,Set.mem_ofPred] at hx hy e
    rcases lt_trichotomy x y with k|k|k
    · have:=gp x hx.1 y hy.1 k;omega
    · exact k
    · have:=gp y hy.1 x hx.1 k;omega
  calc _=∑ q∈S with u q/10=v,u q%10*d v:=sum_congr rfl fun q k=>by
        rw [mem_filter] at k
        change d (u q)=_
        rw [d1 (up q k.1),k.2]
    _≤_:=by
      rw [←sum_mul]
      apply Nat.mul_le_mul_right
      refine (sum_image (f:=id) J).symm.trans_le (G_ i hi _ ?_ ?_)
      · simp only [mem_powerset,subset_iff,mem_image,mem_range]
        rintro x ⟨q,_,rfl⟩
        omega
      · simp only [mem_image,mem_filter]
        rintro _ ⟨x,⟨a,b⟩,rfl⟩ _ ⟨y,⟨e,f⟩,rfl⟩ k
        rcases lt_trichotomy x y with j|rfl|j
        · have:=gp x a y e j;omega
        · omega
        · have:=gp y e x a j;omega
def sq (m:ℕ):=(Nat.rec (Nat.pow 2 (m.log2.div 2).succ) (fun _ x=>(x.add (m.div x)).div 2) 5:ℕ).pred
def E (l h:ℕ):ℕ→ℕ→ℕ:=Nat.rec (fun a=>L (h.div a).succ) fun k i a=>F (Nat.pow 10 (k.div 9)) fun w=>F (sq (l.div ((k.mod 9).succ.mul w))) fun r=>C ((a.ble r).and (((r.mul r).mul ((k.mod 9).succ.mul w)).ble l)) ((i r.succ).add (((Nat.pow 9 (k.div 9)).mul (G (k.mod 9))).mul ((L (h.div (a.mul (w.mul 10))).succ).sub (L (l.div (r.mul (w.mul 10))))))) (i a)
lemma E_ {n l h} (o:0<n) (hl:l ≤ n) (hh:n ≤ h) k a (p:0<a):∑ q∈n.divisors with a≤q,d (n/q)≤E l h k a:=by
  induction k generalizing a with
  | zero=>
    change _≤L (h.div a).succ
    rw [L_]
    exact mi _ o (by simp +contextual) (Nat.div_le_div_right hh) p
  | succ k i=>
    simp only [E,F_,C_] at *
    generalize sq _=r
    split
    · rename_i c
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,v_,m_] at c
      rw [←sum_filter_add_sum_filter_not _ (r<·)]
      apply Nat.add_le_add
      · refine le_trans (sum_le_sum_of_subset ?_) (i (r+1) (by omega))
        intro q;simp;omega
      · refine (bd (a:=a) (r:=r) (s:=k/9) (i:=k%9) _ o hl hh ?_ p (Nat.mod_lt _ (by decide)) c.2).trans ?_
        · intro q;simp;omega
        · simp only [L_,Nat.mul_eq,Nat.sub_eq,Nat.pow_eq,v_,m_,pow_succ]
          apply Nat.mul_le_mul_left
          rcases le_total (l/(r*(10^(k/9)*10))) (h/(a*(10^(k/9)*10))+1) with j|j
          · rw [←sum_range_add_sum_Ico _ j];simp
          · simp [j]
    · exact i a p
def c (u x:ℕ):ℕ:=F (u.gcd 1000) fun g=>F (Nat.div 1000 g) fun m=>C ((x.mod g).beq 0) (F ((((u.div g).pow 99).mul (x.div g)).mod m) fun y=>Nat.rec 0 (fun i r=>mx r (q ((i.mul m).add y))) g) 0
lemma cl u x:c u x≤729:=by
  simp only [c,F_,C_]
  split
  · generalize u.gcd 1000=g
    generalize Nat.mod (Nat.mul _ _) _=y
    generalize Nat.div 1000 _=m
    induction g with
    | zero=>simp
    | succ g i=>
      refine (mx_ _ _).trans_le (max_le i ?_)
      generalize Nat.add _ _=z
      have:=Nat.mul_le_mul (show z/10%10≤9 by omega) (show z%10≤9 by omega)
      exact Nat.mul_le_mul (show z/100%10≤9 by omega) this
  · simp
lemma iv:∀u<1000,u/u.gcd 1000*(u/u.gcd 1000)^99%(1000/u.gcd 1000)=1%(1000/u.gcd 1000):=by decide +kernel
lemma ca {u y} (h:u<1000) (k:y<1000):q y≤c u (u*y%1000):=by
  have a:=iv u h
  have p:0<u.gcd 1000:=Nat.gcd_pos_of_pos_right _ (by omega)
  simp only [c,F_,C_,v_,m_,Nat.mul_eq,Nat.pow_eq,Nat.add_eq,Nat.beq_eq]
  obtain ⟨m,e⟩:=u.gcd_dvd_right 1000
  obtain ⟨w,f⟩:=u.gcd_dvd_left 1000
  generalize u.gcd 1000=g at *
  have A:1000/g=m:=by rw [e,Nat.mul_div_cancel_left _ p]
  have W:u/g=w:=by rw [f,Nat.mul_div_cancel_left _ p]
  have R:u*y%1000=g*(w*y%m):=by rw [e,f,mul_assoc,Nat.mul_mod_mul_left]
  rw [A,W] at a ⊢
  rw [R,if_pos (Nat.mul_mod_right ..),Nat.mul_div_cancel_left _ p,Nat.mul_mod_mod,show w^99*(w*y)=w*w^99*y by ring,Nat.mul_mod,a,←Nat.mul_mod,one_mul]
  have:y/m<g:=Nat.div_lt_of_lt_mul (by rw [mul_comm,←e];exact k)
  have E:y/m*m+y%m=y:=Nat.div_add_mod' ..
  generalize y/m=j at *
  generalize y%m=z at *
  clear * - this E
  induction g with
  | zero=>omega
  | succ g i=>
    refine le_of_le_of_eq ?_ (mx_ _ _).symm
    by_cases h:j=g
    · subst h;rw [E];exact le_max_right _ _
    · exact le_max_of_le_left (i (by omega))
def B:=18446744073709551616
def K (f:ℕ→ℕ):List ℕ→ℕ:=List.rec 0 fun x _ r=>(f x).add (r.mul B)
lemma Ka f g l:K f l+K g l=K (fun x=>f x+g x) l:=by
  induction l with
  | nil=>rfl
  | cons x l i=>
    change f x+K f l*B+(g x+K g l*B)=f x+g x+K (fun x=>f x+g x) l*B
    rw [←i];ring
lemma Km a f l:a*K f l=K (fun x=>a*f x) l:=by
  induction l with
  | nil=>rfl
  | cons x l i=>
    change a*(f x+K f l*B)=a*f x+K (fun x=>a*f x) l*B
    rw [←i];ring
lemma K0 l:K (fun _=>0) l=0:=by simpa using (Km 0 (fun _=>0) l).symm
variable (X:List ℕ)
def l:=X.length.mul 64
def Y:=((tb (fun u=>K (c u) X) (l X) 10 0).mul (((Nat.pow 2 ((l X).mul 1024)).sub 1).div ((Nat.pow 2 (l X)).sub 1))).shiftLeft (l X)
def cu (p:ℕ):=((Y X).shiftRight (p.mul (l X))).mod (Nat.pow 2 (l X))
def cv:=cu X 0=0∧∀u<1000,cu X u.succ=(cu X u).add (K (c u) X)
def S (p:ℕ):=((p.div 1000).mul (cu X 1000)).add (cu X (p.mod 1000))
variable {X}
lemma S1 (H:cv X) p:S X (p+1)=S X p+K (c (p%1000)) X:=by
  have:=H.2 (p%1000) (by omega)
  simp only [S,Nat.mul_eq,Nat.add_eq,v_,m_,Nat.succ_eq_add_one] at *
  by_cases h:p%1000=999
  · rw [h] at this ⊢
    rw [show (p+1)/1000=p/1000+1 by omega,show (p+1)%1000=0 by omega,H.1,this]
    ring
  · rw [show (p+1)/1000=p/1000 by omega,show (p+1)%1000=p%1000+1 by omega,this]
    ring
lemma S_ (H:cv X) {a b} (h:a ≤ b):S X b=S X a+K (fun x=>∑ q∈Ico a b,c (q%1000) x) X:=by
  induction b,h using Nat.le_induction with
  | base=>simp [K0]
  | succ b h i=>
    rw [S1 H,i,add_assoc,Ka]
    simp only [sum_Ico_succ_top h]
def nx (a:ℕ):=(a.add (a.shiftRight (Nat.mod (Nat.shiftRight 0x7776776787754321 (a.log2.mul 4)) 16))).succ
inductive Q
| n
| c (a b m:ℕ) (t:Q)
def mk (S:ℕ→ℕ):ℕ→ℕ→Q:=Nat.rec (fun _=>.n) fun _ i a=>F (nx a) fun b=>F ((S b).sub (S a)) fun m=>.c a b.pred m (i b)
def en:ℕ→ℕ→ℕ:=Nat.rec (fun a=>a) fun _ i a=>i (nx a)
def su (l h:ℕ):Q→ℕ→ℕ:=Q.rec (fun s=>s) fun a b m _ i s=>F (((U (l.div b) (h.div a)).mul m).add s) i
lemma su_ {S:ℕ→ℕ} (H:∀{a b},a ≤ b→S b=S a+K (fun x=>∑ q∈Ico a b,c (q%1000) x) X) l h n a s (p:0<a):∃f,su l h (mk S n a) s=s+K f X∧a≤en n a∧∀x,f x+(h+1)*729*a≤(h+1)*729*en n a∧∀N,l ≤ N→N ≤ h→∑ q∈Ico a (en n a),d (N/q)*c (q%1000) x≤f x:=by
  induction n generalizing a s with
  | zero=>exact ⟨fun _=>0,by rw [K0];rfl,le_rfl,fun x=>⟨by simp [en],by simp [en]⟩⟩
  | succ n i=>
    have j:a<nx a:=Nat.lt_succ_of_le (Nat.le_add_right ..)
    have g:su l h (mk S (n+1) a) s=su l h (mk S n (nx a)) (U (l/(nx a-1)) (h/a)*(S (nx a)-S a)+s):=by
      show su l h (F (nx a) fun b=>F ((S b).sub (S a)) fun m=>.c a b.pred m (mk S n b)) s=_
      rw [F_,F_]
      exact F_ ..
    change ∃f,_∧_≤en n (nx a)∧∀x,_≤_*en n (nx a)∧∀N,_→_→∑ q∈Ico a (en n (nx a)),_≤_
    rw [g]
    generalize nx a=b at *
    obtain ⟨f,A,Z,T⟩:=i b (U (l/(b-1)) (h/a)*(S b-S a)+s) (by omega)
    rw [H j.le,Nat.add_sub_cancel_left,Km] at *
    refine ⟨fun x=>U (l/(b-1)) (h/a)*∑ q∈Ico a b,c (q%1000) x+f x,?_,by omega,fun x=>⟨?_,?_⟩⟩
    · rw [A,←Ka];ring
    · have h1:=(T x).1
      have h2:=sum_le_card_nsmul (Ico a b) (fun q=>c (q%1000) x) 729 fun _ _=>cl ..
      have h3:=Nat.mul_le_mul ((U1 (l/(b-1)) (h/a)).trans (Nat.succ_le_succ (Nat.div_le_self h a))) h2
      simp only [Nat.card_Ico,smul_eq_mul] at h3
      obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le j.le
      rw [Nat.add_sub_cancel_left] at h3
      nlinarith
    · intro N lN Nh
      rw [←sum_Ico_consecutive _ j.le Z]
      refine Nat.add_le_add ?_ ((T x).2 N lN Nh)
      rw [mul_sum]
      refine sum_le_sum fun q k=>Nat.mul_le_mul_right _ (U_ ?_ ?_)
      · rw [mem_Ico] at k
        exact (Nat.div_le_div_left (by omega) (by omega)).trans (Nat.div_le_div_right lN)
      · rw [mem_Ico] at k
        exact (Nat.div_le_div_right Nh).trans (Nat.div_le_div_left k.1 p)
def fc (n:ℕ):ℕ:=Nat.rec (fun r=>r) (fun k i r=>F (r.mul k.succ) i) n 1
lemma fc_ n:fc n=n.factorial:=by
  suffices ∀r,Nat.rec (motive:=fun _=>ℕ→ℕ) (fun r=>r) (fun k i r=>F (r.mul k.succ) i) n r=r*n.factorial from (this 1).trans (one_mul _)
  induction n with
  | zero=>simp
  | succ n i=>intro r;simp only [F_] at *;rw [i,Nat.mul_eq,n.factorial_succ,mul_assoc]
def pr (i:ℕ):=((fc (C (i.ble 45) i.succ 46)).gcd (i.add 2)).beq 1
lemma pr_ {i} (h:i<2046) (H:pr i=true):(i+2).Prime:=by
  by_contra n
  have a:=Nat.minFac_sq_le_self (by omega) n
  have b:=(Nat.minFac_prime (n:=i+2) (by omega))
  have e:=Nat.le_of_dvd (by omega) (i+2).minFac_dvd
  have f:(i+2).minFac≠i+2:=fun h=>n (h▸b)
  have g:(i+2).minFac≤46:=by nlinarith
  simp only [pr,Nat.beq_eq,fc_,C_,Nat.add_eq] at H
  have:=Nat.dvd_gcd ((Nat.dvd_factorial b.pos (by split <;> omega)):(i+2).minFac∣(if i.ble 45=true then i.succ else 46).factorial) (i+2).minFac_dvd
  rw [H] at this
  exact b.one_lt.ne' (Nat.dvd_one.1 this)
lemma cd k:∀m,0 < m→ m<2048^(k+1)→(∀p,p.Prime→p∣m→2048≤p)→#m.divisors≤2^k:=by
  induction k with
  | zero=>
    intro m o h H
    rcases eq_or_ne m 1 with rfl|n
    · simp
    · have:=H _ (Nat.minFac_prime n) m.minFac_dvd
      have:=Nat.minFac_le o
      omega
  | succ k i=>
    intro m o h H
    rcases eq_or_ne m 1 with rfl|n
    · simpa using Nat.one_le_two_pow
    have p:=Nat.minFac_prime n
    have a:=H _ p m.minFac_dvd
    obtain ⟨w,e⟩:=m.minFac_dvd
    generalize m.minFac=q at *
    subst e
    have:=i w (Nat.pos_of_mul_pos_left o) (by rw [pow_succ] at h;nlinarith) fun r s t=>H r s (t.mul_left _)
    rw [Nat.divisors_mul,pow_succ']
    exact card_mul_le.trans (Nat.mul_le_mul (by rw [p.divisors];exact card_le_two) this)
def Z (u m:ℕ):=∑ e∈m.divisors,d (u*e)
def W:List ℕ→ℕ→ℕ→ℕ:=List.rec (fun u m=>C ((((fc 2047).gcd m).beq 1).and (m.blt 17592186044416)) ((D (u.mul m)).add (((u.mul (m.div 2048)).succ).mul 8)) (Z u m)) fun p _ i=>C ((pr p).and (p.blt 2046)) (Nat.rec Z (fun _ j u m=>(i u (m.div (m.gcd (p.succ.succ.pow 43)))).add (C ((m.mod p.succ.succ).beq 0) (j (u.mul p.succ.succ) (m.div p.succ.succ)) 0)) 44) i
lemma W_ l u m (o:0 < m):Z u m≤W l u m:=by
  induction l generalizing u m with
  | nil=>
    simp only [W,C_]
    split
    · rename_i h
      simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,fc_] at h
      have H:∀p,p.Prime→p∣m→2048≤p:=by
        intro p a b
        by_contra
        have:=Nat.dvd_gcd (Nat.dvd_factorial a.pos (show p≤2047 by omega)) b
        rw [h.1] at this
        exact a.one_lt.ne' (Nat.dvd_one.1 this)
      have:=cd 3 m o (by omega) H
      rw [Z,←Nat.insert_self_properDivisors o.ne',sum_insert Nat.self_notMem_properDivisors]
      simp only [D_,Nat.mul_eq,Nat.add_eq,v_]
      apply Nat.add_le_add_left
      refine (sum_le_card_nsmul _ _ (u*(m/2048)).succ fun e k=>?_).trans ?_
      · obtain ⟨⟨w,rfl⟩,b⟩:=Nat.mem_properDivisors.1 k
        have:w≠1:=by rintro rfl;omega
        have:=Nat.mul_le_mul_left e ((H _ (Nat.minFac_prime this) (w.minFac_dvd.mul_left _)).trans (Nat.minFac_le (Nat.pos_of_mul_pos_left o)))
        exact (dl _).trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega)))
      · rw [smul_eq_mul,mul_comm]
        apply Nat.mul_le_mul_left
        exact (card_le_card Nat.properDivisors_subset_divisors).trans this
    · rfl
  | cons p l i=>
    change _≤C _ (Nat.rec Z (fun _ j u m=>(W l u (m.div (m.gcd (p.succ.succ.pow 43)))).add (C ((m.mod p.succ.succ).beq 0) (j (u.mul p.succ.succ) (m.div p.succ.succ)) 0)) 44) (W l) u m
    rw [C_]
    split
    · rename_i h
      simp only [Bool.and_eq_true,Nat.blt_eq] at h
      have P:p.succ.succ.Prime:=pr_ h.2 h.1
      generalize 44=k
      induction k generalizing u m with
      | zero=>rfl
      | succ k j=>
        change _≤W l u _+C _ _ _
        rw [C_]
        simp only [Nat.beq_eq,m_,v_,Nat.mul_eq,Nat.pow_eq]
        change _≤W l _ _+_
        generalize p.succ.succ=p at *
        rw [Z,←sum_filter_add_sum_filter_not _ (¬p∣·)]
        refine Nat.add_le_add (le_trans (sum_le_sum_of_subset ?_) (i u _ (Nat.div_pos (Nat.gcd_le_left _ o) (Nat.gcd_pos_of_pos_left _ o)))) ?_
        · intro e k
          simp only [mem_filter,Nat.mem_divisors] at *
          have:=(P.coprime_iff_not_dvd.2 k.2).symm
          obtain ⟨g,f⟩:=m.gcd_dvd_left (p^43)
          have a:=Nat.gcd_pos_of_pos_left (p^43) o
          have:e.Coprime (m.gcd (p^43)):=Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right ..) (this.pow_right _)
          have t:m/m.gcd (p^43)=g:=by nth_rw 1 [f];exact Nat.mul_div_cancel_left _ a
          rw [t]
          rw [f] at k
          exact ⟨this.dvd_of_dvd_mul_left k.1.1,by rintro rfl;simp at k⟩
        · simp only [not_not]
          split
          · rename_i h
            obtain ⟨w,rfl⟩:=Nat.dvd_of_mod_eq_zero h
            rw [Nat.mul_div_cancel_left _ P.pos]
            have a:=Nat.pos_of_mul_pos_left o
            refine le_trans ?_ (j (u*p) w a)
            rw [Z]
            simp only [mul_assoc]
            rw [←sum_image (f:=fun e=>d (u*e)) (g:=(p*·)) fun x _ y _ e=>Nat.eq_of_mul_eq_mul_left P.pos e]
            apply sum_le_sum_of_subset
            intro e k
            simp only [mem_filter,Nat.mem_divisors,mem_image] at *
            obtain ⟨g,rfl⟩:=k.2
            exact ⟨g,⟨Nat.dvd_of_mul_dvd_mul_left P.pos k.1.1,a.ne'⟩,rfl⟩
          · rename_i h
            rw [sum_eq_zero]
            intro e k
            simp only [mem_filter,Nat.mem_divisors] at k
            exact absurd (Nat.mod_eq_zero_of_dvd (k.2.trans k.1.1)) h
    · exact i u m o
def pl (n:ℕ):List ℕ:=Nat.rec [] (fun i l=>C ((n.mod i.succ.succ).beq 0) (i::l) l) 2046
variable (X:List ℕ) (z b y n l w:ℕ)
def ex:=(y.ble n).or ((W (pl n) 1 n).blt b)
def ts:Bool:=F (l.add w).pred fun h=>F (E (l.mul 1000) (h.succ.mul 1000).pred 72 (en z 1)) fun t=>(((h.succ.mul ((en z 1).mul 729)).blt B).and (((en z 1).mul 100).ble (l.mul 1000))).and (List.rec (fun _=>true) (fun x _ i s=>C (((s.mod B).add t).blt b|>.or ((w.beq 1).and (ex b y ((l.mul 1000).add x)))) (i (s.div B)) false) X (su l h (mk (S X) z 1) 0))
def sv:ℕ→ℕ→ℕ→ℕ→Bool:=Nat.rec (fun _ _ _=>false) fun _ i l w p=>(ts X z b y l w).or (F (C (w.beq p) (p.div 10) p) fun p=>C (p.beq 0) false ((i l (w.sub p) p).and (i (l.add (w.sub p)) p p)))
variable {X z b y n l w}
lemma ex_ (o:0<n) (h:n<y) (H:ex b y n=true):digitProductSum n<b:=by
  simp only [ex,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at H
  refine lt_of_le_of_lt ?_ (H.resolve_left (by omega))
  refine le_trans (le_of_eq ?_) (W_ _ 1 n o)
  simp only [Z,one_mul]
  rfl
def ok (X:List ℕ) (b y l h:ℕ):=∀n,l*1000 ≤ n→n<h*1000→n%1000∈X→n<y→digitProductSum n<b
lemma tK {f:ℕ→ℕ} {k:ℕ→Bool} {t} (H:∀x,f x<B) (h:List.rec (motive:=fun _=>ℕ→Bool) (fun _=>true) (fun x _ i s=>C (((s.mod B).add t).blt b|>.or (k x)) (i (s.div B)) false) X (K f X)=true):∀x∈X,f x+t<b∨k x=true:=by
  induction X with
  | nil=>simp
  | cons x X i=>
    change C (((((f x+K f X*B)%B)+t).blt b).or (k x)) (List.rec (motive:=fun _=>ℕ→Bool) _ _ X ((f x+K f X*B)/B)) false=true at h
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (H x),Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (H x),zero_add,C_] at h
    split at h
    · rename_i g
      simp only [Bool.or_eq_true,Nat.blt_eq] at g
      simpa [g] using i h
    · simp at h
lemma ts_ (J:cv X) (h:ts X z b y l w=true):ok X b y l (l+w):=by
  intro n a e k g
  obtain ⟨f,A,R,T⟩:=su_ (X:=X) (fun {_ _} h=>S_ J h) l (l+w-1) z 1 0 one_pos
  simp only [ts,F_,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  change (((l+w-1+1)*(en z 1*729)<B∧en z 1*100≤l*1000)∧List.rec (motive:=fun _=>ℕ→Bool) _ _ X (su l (l+w-1) _ _)=true) at h
  obtain ⟨⟨h1,h2⟩,h⟩:=h
  rw [A,zero_add] at h
  have N:=Nat.div_add_mod n 1000
  have q0:0<en z 1:=R
  have n0:0<n:=by
    omega
  rcases tK (fun x=>by have:=(T x).1;nlinarith) h _ k with j|j
  · refine lt_of_le_of_lt ?_ j
    have:digitProductSum n=∑ q∈n.divisors,d (n/q):=(Nat.sum_div_divisors n d).symm
    rw [this,←sum_filter_add_sum_filter_not _ (en z 1≤·),add_comm]
    refine Nat.add_le_add (le_trans ?_ ((T _).2 (n/1000) ?_ ?_)) (E_ n0 a ?_ _ _ q0)
    · refine (sum_le_sum (g:=fun x=>d (n/1000/x)*c (x%1000) (n%1000)) fun x h=>?_).trans (sum_le_sum_of_subset ?_)
      · simp only [mem_filter,Nat.mem_divisors] at h
        obtain ⟨⟨⟨g,e⟩,_⟩,h⟩:=h
        have:0<x:=Nat.pos_of_ne_zero (by rintro rfl;simp at e;omega)
        have Y:n/x=g:=by rw [e,Nat.mul_div_cancel_left _ this]
        rw [Nat.div_right_comm,Y,dq (n:=g) (by rw [←Y,Nat.le_div_iff_mul_le this,mul_comm];exact ((Nat.mul_le_mul_right _ (by omega)).trans h2).trans a),mul_comm]
        apply Nat.mul_le_mul_left
        have:=ca (x.mod_lt (y:=1000) (by decide)) (g.mod_lt (by decide))
        rwa [←Nat.mul_mod,←e] at this
      · intro x h
        simp only [mem_filter,Nat.mem_divisors,mem_Ico] at *
        exact ⟨Nat.pos_of_dvd_of_pos h.1.1 n0,by omega⟩
    · omega
    · omega
    · change n≤(l+w-1+1)*1000-1
      rcases Nat.eq_zero_or_pos (l+w) with h|h
      · simp [h] at e
      · rw [Nat.sub_add_cancel h];omega
  · rw [Bool.and_eq_true,Nat.beq_eq] at j
    obtain ⟨rfl,j⟩:=j
    have:n/1000=l:=by omega
    change ex b y (l*1000+n%1000)=true at j
    rw [←this,mul_comm,N] at j
    exact ex_ n0 g j
lemma sv_ (T:∀{l w},ts X z b y l w=true→ ok X b y l (l+w)) k:∀l w p,sv X z b y k l w p=true→ ok X b y l (l+w):=by
  induction k with
  | zero=>intro l w p h;cases h
  | succ k i=>
    intro l w p h
    change (_||F _ fun p=>C (p.beq 0) false (sv X z b y k l (w-p) p&&sv X z b y k (l+(w-p)) p p))=true at h
    rw [F_] at h
    generalize C (w.beq p) _ _=p at h
    rw [Bool.or_eq_true,C_] at h
    rcases h with h|h
    · exact T h
    split at h
    · cases h
    rw [Bool.and_eq_true] at h
    intro n a e
    by_cases g:n<(l+(w-p))*1000
    · exact i _ _ _ h.1 n a g
    · exact i _ _ _ h.2 n (not_lt.1 g) (e.trans_le (Nat.mul_le_mul_right _ (by omega)))
lemma sm {m n} (h:m<n):digitProductSum m≤L n:=by
  rw [L_]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono h))
  rcases m.eq_zero_or_pos with rfl|o
  · simp [digitProductSum]
  · refine (Nat.sum_div_divisors m d).symm.trans_le (mi _ o (a:=1) (fun q h=>?_) (by simp) one_pos)
    exact ⟨Nat.dvd_of_mem_divisors h,Nat.pos_of_mem_divisors h⟩
def e (H i:ℕ):=(H.shiftRight (i.mul 8)).mod 256
def wd (H i:ℕ):=((e H i).div 16).mul (Nat.pow 10 ((e H i).mod 16))
def sr (H:ℕ):ℕ→ℕ:=Nat.rec 4000 fun i r=>r.add (wd H i)
lemma fi {H N y b} (J:cv X) (h:∀i<N,sv X z b y 99 (sr H i) (wd H i) (Nat.pow 10 ((e H i).mod 16))=true) (g:L 4000000<b) n (a:n<sr H N*1000) (k:n%1000∈X) (o:n<y):digitProductSum n<b:=by
  rcases lt_or_ge n 4000000 with j|j
  · exact (sm j).trans_lt g
  induction N with
  | zero=>exact absurd a (by change ¬n<4000*1000;omega)
  | succ N i=>
    by_cases l:n<sr H N*1000
    · exact i (fun i h'=>h i (by omega)) l
    · exact sv_ (ts_ J) _ _ _ _ (h N (by omega)) n (by omega) a k o
def xs:=[176,192,288,296,336,352,368,376,384,388,392,396,456,488,496,528,536,552,556,568,578,584,588,592,598,648,656,664,668,676,698,728,736,744,748,752,756,758,778,784,792,794,848,856,864,868,872,876,878,912,928,936,944,948,952,956,958,974,986,994]
lemma J:cv xs:=by unfold cv;decide +kernel
set_option maxHeartbeats 0 in
lemma go:∀i<13,sv xs 755 2949819603246 9999999999996 99 (sr 0x16969718881979989796959463 i) (wd 0x16969718881979989796959463 i) (Nat.pow 10 ((e 0x16969718881979989796959463 i).mod 16))=true:=by intro i h;interval_cases i <;> decide +kernel
end A
theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1.H3:=fun m _ h k=>A.fi A.J A.go (by decide +kernel) m (h.trans (by decide +kernel)) k h
