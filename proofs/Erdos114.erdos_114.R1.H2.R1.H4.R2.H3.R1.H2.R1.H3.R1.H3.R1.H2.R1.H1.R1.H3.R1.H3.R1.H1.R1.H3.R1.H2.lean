import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/
-- This version stores no tables: the kernel recomputes interval bounds for each subbox and counts samples. Notes above describe the earlier proof.

open Real Finset
namespace A
abbrev Q:=ℤ×ℕ
def Z:ℕ:=1073741824
def In (x:ℝ) (a:Q):=|x*Z-a.1|≤a.2
def ad (a b:Q):Q:=(a.1+b.1,a.2+b.2)
def ne (a:Q):Q:=(-a.1,a.2)
def k (n:ℤ):Q:=(n*Z,0)
def ml (a b:Q):Q:=(a.1*b.1/Z,(a.1.natAbs*b.2+a.2*(b.1.natAbs+b.2))/Z+2)
variable {x y u v:ℝ} {a b:Q}
lemma ad_ (h:In x a) (g:In y b):In (x+y) (ad a b):=by
  rw [In,abs_le] at *
  simp only [ad]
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
  simp only [ml]
  generalize _/Z=R at *
  generalize _/(Z:ℤ)=L at *
  rify at p q t r
  push_cast
  constructor<;>refine le_of_mul_le_mul_right ?_ z<;>linarith [e.1,e.2]
lemma cd (s:Bool) (h:In x a):In (cond s x (-x)) (cond s a (ne a)):=by
  cases s
  · exact ne_ h
  · exact h
abbrev C:=Q×Q
def An (x:ℝ) (a:C):=In (cos x) a.1∧In (sin x) a.2
def cm (a b:C):C:=(ad (ml a.1 b.1) (ne (ml a.2 b.2)),ad (ml a.1 b.2) (ml a.2 b.1))
lemma cm_ {a b:C} (h:An x a) (g:An y b):An (x+y) (cm a b):=by
  rw [An,cos_add,sin_add,add_comm (sin x*_)]
  exact ⟨sb_ (ml_ h.1 g.1) (ml_ h.2 g.2),ad_ (ml_ h.1 g.2) (ml_ h.2 g.1)⟩
def W (n:ℕ):C:=n.rec (k 1,k 0) fun _ r=>cm r ((1073721611,1),(6588355,1))
lemma W_ (n:ℕ):An (n*(π/512)) (W n):=by
  induction n with
  | zero=>simp [W,An,In,k]
  | succ n h=>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine cm_ h ?_
    have l:=pi_gt_d20
    have r:=pi_lt_d20
    have p:0<π/512:=by positivity
    have a:=abs_le.1 (cos_bound (x:=π/512) (by rw [abs_of_pos p];linarith))
    have b:=abs_le.1 (sin_bound (x:=π/512) (by rw [abs_of_pos p];linarith))
    rw [abs_of_pos p] at a b
    have m:π/512<0.0061359231516:=by linarith
    have n:0.0061359231515<π/512:=by linarith
    generalize π/512=q at *
    have c:q^2<0.0061359231516^2:=by gcongr
    have d:0.0061359231515^2<q^2:=by gcongr
    have e:q^3<0.0061359231516^3:=by gcongr
    have f:0.0061359231515^3<q^3:=by gcongr
    have g:q^4<0.0061359231516^4:=by gcongr
    have h:q^5<0.0061359231516^5:=by gcongr
    constructor<;>rw [In,abs_le]<;>constructor<;>simp only [Z]<;>push_cast<;>linarith
def V (n w:ℕ):C:=cm (W n) ((Z-w*w*10107,w*w*10107),(0,w*6588399))
lemma V_ {n w:ℕ} (h:|y-n*(π/512)|≤w*(π/512)):An y (V n w):=by
  have:=cm_ (y:=y-n*(π/512)) (W_ n) (b:=((Z-w*w*10107,w*w*10107),(0,w*6588399))) (by
    have l:=pi_lt_d6
    generalize y-n*(π/512)=y at *
    have a:=one_sub_sq_div_two_le_cos (x:=y)
    have b:=cos_le_one y
    have c:=abs_le.1 (abs_sin_le_abs.trans h)
    have d:=sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have p:=pi_pos
    have e:(w:ℝ)*(π/512)≤w*(3.141593/512):=by gcongr
    have f:((w:ℝ)*(π/512))^2≤(w*(3.141593/512))^2:=by gcongr
    constructor<;>rw [In,abs_le]<;>constructor<;>simp only [Z]<;>push_cast<;>nlinarith [sq_nonneg (w:ℝ)])
  rwa [add_sub_cancel] at this
def cn (g:ℕ→ℕ) (n:ℕ):ℕ:=n.rec 0 fun i r=>r+g i
lemma cn_ (g n):cn g n=∑ i∈range n,g i:=by
  induction n with
  | zero=>rfl
  | succ n h=>rw [sum_range_succ,←h];rfl
lemma pc {n:ℕ} {f:ℕ→ℕ} (h:∀m<n,f m<2^101):(∑ m∈range n,f m*(2^101)^m)/2^100&&&∑ m∈range n,(2^101)^m=∑ m∈range n,(if 2^100≤f m then 1 else 0)*(2^101)^m:=by
  induction n generalizing f with
  | zero=>simp
  | succ n j=>
    have j:=j (f:=fun m=>f (m+1)) fun m l=>h _ (by omega)
    have o:=h 0 (by omega)
    simp only [sum_range_succ',pow_succ (2^101),←mul_assoc,←sum_mul,pow_zero,mul_one] at j ⊢
    rw [←j]
    generalize ∑ m∈range n,(2^101)^m=M
    generalize ∑ m∈range n,f (m+1)*(2^101)^m=N
    rw [←Nat.div_add_mod (_&&&_) (2^101),Nat.and_div_two_pow,Nat.and_mod_two_pow,show (M*2^101+1)/2^101=M by omega,show (M*2^101+1)%2^101=1 by omega,Nat.and_one_is_mod,show (N*2^101+f 0)/2^100/2^101=N/2^100 by omega]
    split<;>omega
def e (q m:ℕ):ℕ:=(2*m+1)^(q+q/5)*256^(6-q-q/5)
def K (q:ℕ):ℕ:=cn (fun m=>e q m*(2^101)^m) 224
def M:ℕ:=cn (fun m=>(2^101)^m) 224
def pk (b:ℕ→ℤ):ℕ:=(b 0*K 0+b 1*K 1+b 2*K 2+b 3*K 3+b 4*K 4+b 5*K 5+(2^100-1)*M).toNat
def co (b:ℕ→ℤ):ℕ:=cond ((cn (fun q=>(b q).natAbs) 6).blt (2^43)) ((((pk b).div (2^100)).land M).mod (2^101-1)) 0
def X (b:ℕ→ℤ) (m:ℕ):ℤ:=b 0*e 0 m+b 1*e 1 m+b 2*e 2 m+b 3*e 3 m+b 4*e 4 m+b 5*e 5 m
lemma co_ (b:ℕ→ℤ):co b≤∑ m∈range 224,if 0<X b m then 1 else 0:=by
  rw [co]
  cases h:(cn (fun q=>(b q).natAbs) 6).blt (2^43)
  · simp
  rw [Nat.blt_eq,cn_] at h
  have t (m) (l:m<224):0≤X b m+(2^100-1)∧X b m+(2^100-1)<2^101:=by
    have (q) (i:q∈range 6):|b q*e q m|≤2^43*448^6:=by
      rw [abs_mul,Nat.abs_cast,Int.abs_eq_natAbs]
      have:=(single_le_sum (f:=fun q=>(b q).natAbs) (fun _ _=>Nat.zero_le _) i).trans h.le
      have j:e q m≤448^6:=by
        rw [e,show 448^6=448^(q+q/5)*448^(6-q-q/5) by rw [←pow_add];congr 1;have:=mem_range.1 i;omega]
        gcongr<;>omega
      exact_mod_cast Nat.mul_le_mul this j
    have a:=abs_le.1 (this 0 (by simp))
    have b:=abs_le.1 (this 1 (by simp))
    have c:=abs_le.1 (this 2 (by simp))
    have d:=abs_le.1 (this 3 (by simp))
    have e:=abs_le.1 (this 4 (by simp))
    have f:=abs_le.1 (this 5 (by simp))
    simp only [X]
    constructor<;>linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2,f.1,f.2]
  have p:pk b=∑ m∈range 224,(X b m+(2^100-1)).toNat*(2^101)^m:=by
    have:b 0*K 0+b 1*K 1+b 2*K 2+b 3*K 3+b 4*K 4+b 5*K 5+(2^100-1)*M=∑ m∈range 224,(X b m+(2^100-1))*(2^101)^m:=by
      simp only [X,K,M,cn_,Nat.cast_sum,mul_sum,add_mul,sum_add_distrib]
      push_cast
      simp only [mul_assoc]
    zify
    rw [pk,this]
    rw [Int.toNat_of_nonneg (sum_nonneg fun m i=>mul_nonneg (t m (mem_range.1 i)).1 (by positivity))]
    exact sum_congr rfl fun m i=>by rw [Int.toNat_of_nonneg (t m (mem_range.1 i)).1]
  have q:=pc fun m i=>(Int.toNat_lt (t m i).1).2 (by exact_mod_cast (t m i).2)
  rw [←p,←cn_ (fun m=>(2^101)^m)] at q
  change (pk b/2^100&&&M)%(2^101-1)≤_
  rw [M,q]
  have:(∑ m∈range 224,(if 2^100≤(X b m+(2^100-1)).toNat then 1 else 0)*(2^101)^m)≡∑ m∈range 224,(if 2^100≤(X b m+(2^100-1)).toNat then 1 else 0)*1^m [MOD 2^101-1]:=
    Nat.ModEq.sum fun m _=>(Nat.ModEq.pow m (show 2^101≡1 [MOD 2^101-1] by decide)).mul_left _
  rw [this]
  refine (Nat.mod_le _ _).trans_eq (sum_congr rfl fun m _=>?_)
  rw [one_pow,mul_one]
  exact if_congr (by omega) rfl rfl
def lo (a:Q):ℤ:=a.1-a.2
lemma lo_ (h:In x a):(lo a:ℝ)≤x*Z:=by
  rw [lo]
  push_cast
  linarith [abs_le.1 h]
def S (A B:C) (f:Q) (s:Bool) (i j:ℕ):ℤ:=
  let v:=W (2*i+1)
  let w:=cm v v
  let t:=cm v w
  let F:=cm (cm t w) A
  let G:=(cm t A).2
  let c:=(cm w (cm A B)).2
  let P:=ml F.2 c
  let H:=ml G G
  let g:=ml f f
  let a:=ml (ml (k 54) f) (ml w.2 P)
  let b:=ml (k 108) (ml F.1 c)
  match j with
  | 0=>lo (ad (ml (k 27) (ml P P)) (ml (ml (k 4) (ml f g)) (ml (ml F.2 G) H)))
  | 1=>lo (cond s a (ne a))
  | 2=>lo (ml g (ad (ml (k 27) (ml w.2 w.2)) (ne (ml (k 36) H))))
  | 3=>lo (cond s b (ne b))
  | 4=>lo (ml (k 108) (ml f w.1))
  | _=>-108*Z
def G (A B:C) (f:Q) (i j:ℕ):Prop:=if j<224 then 0<X (S A B f false i) (223-j) else 0<X (S A B f true i) (j-224)
lemma S_ {α β f:ℝ} {A B:C} {F:Q} {i j:ℕ} (a:An α A) (b:An β B) (o:In f F) (l:j<448) (g:G A B F i j):
    let θ:=(2*(i:ℝ)+1)*(π/512)
    let h:=(2*(j:ℝ)+1-448)*(1/256)
    0<sin (5*θ+α)^2*sin (2*θ+α+β)^2+4/27*f^3*sin (5*θ+α)*sin (3*θ+α)^3+2*h*f*sin (2*θ)*sin (5*θ+α)*sin (2*θ+α+β)+h^2*f^2*(sin (2*θ)^2-4/3*sin (3*θ+α)^2)+4*h^3*cos (5*θ+α)*sin (2*θ+α+β)+4*h^4*f*cos (2*θ)-4*h^6:=by
  intro θ h
  obtain ⟨s,m,g,d⟩:∃(s:Bool) (m:ℕ),0<X (S A B F s i) m∧h=cond s ((2*m+1)/256:ℝ) (-((2*m+1)/256)):=by
    rw [G] at g
    split at g
    · exact ⟨_,_,g,by simp only [h,cond];rw [Nat.cast_sub (by omega)];push_cast;ring⟩
    · exact ⟨_,_,g,by simp only [h,cond];rw [Nat.cast_sub (by omega)];push_cast;ring⟩
  rw [X] at g
  have v:=W_ (2*i+1)
  rw [show ((2*i+1:ℕ):ℝ)*(π/512)=θ by simp [θ]] at v
  clear_value θ h
  have w:=cm_ v v
  have t:=cm_ v w
  have F':=cm_ (cm_ t w) a
  have G:=(cm_ t a).2
  have c:=(cm_ w (cm_ a b)).2
  rw [show θ+(θ+θ)+(θ+θ)+α=5*θ+α by ring] at F'
  rw [show θ+(θ+θ)+α=3*θ+α by ring] at G
  rw [show θ+θ+(α+β)=2*θ+α+β by ring] at c
  rw [show θ+θ=2*θ by ring] at w
  have P:=ml_ F'.2 c
  have H:=ml_ G G
  have u:=ml_ o o
  have x:=lo_ (cd s (ml_ (ml_ (k_ 54) o) (ml_ w.2 P)))
  have y:=lo_ (cd s (ml_ (k_ 108) (ml_ F'.1 c)))
  have b0:=lo_ (ad_ (ml_ (k_ 27) (ml_ P P)) (ml_ (ml_ (k_ 4) (ml_ o u)) (ml_ (ml_ F'.2 G) H)))
  have b2:=lo_ (ml_ u (sb_ (ml_ (k_ 27) (ml_ w.2 w.2)) (ml_ (k_ 36) H)))
  have b4:=lo_ (ml_ (k_ 108) (ml_ o w.1))
  have r (q:ℕ) {z:ℝ} {n:ℤ} (h:(n:ℝ)≤z*Z):n*(e q m:ℝ)≤z*Z*e q m:=mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  rify at g
  have R:=(g.trans_le (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (r 0 b0) (r 1 x)) (r 2 b2)) (r 3 y)) (r 4 b4)) (r 5 (z:=-108) (by simp [S]))))
  clear r b0 b2 b4 x y u H P w c G F' t v a b o g
  refine pos_of_mul_pos_right (a:=(27*256^6*Z:ℝ)) (R.trans_eq ?_) (by norm_num [Z])
  rw [d]
  cases s<;>simp only [cond,e]<;>push_cast<;>ring
lemma cv {x l w:ℝ} (n:ℕ) (h:l≤x) (g:x≤l+(n+1)*w):∃i≤n,l+i*w≤x∧x≤l+(i+1)*w:=by
  induction n with
  | zero=>exact ⟨0,le_rfl,by simpa,by simpa using g⟩
  | succ n j=>
    rcases le_total x (l+(n+1)*w) with u|u
    · obtain ⟨i,a,b⟩:=j u
      exact ⟨i,by omega,b⟩
    · exact ⟨n+1,le_rfl,by simpa using u,by simpa using g⟩
def ok (a b c:ℕ):Bool:=Nat.ble 25992 (cn (fun i=>(fun S=>co (S false i)+co (S true i)) (S (V (160+2*(2*a+1)) 2) (V (96+8*(2*b+1)) 8) ((2*73728+12288*(2*c+1))*8192,12288*8192))) 256)
end A
open A in
set_option maxHeartbeats 0 in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2:=by
  intro α a β b f c
  obtain ⟨p,P,h⟩:=cv (w:=2*2*(π/512)) 3 a.1 (by linarith [a.2])
  obtain ⟨q,Q,i⟩:=cv (w:=2*8*(π/512)) 3 b.1 (by linarith [b.2])
  obtain ⟨r,R,j⟩:=cv (w:=12288/65536) 1 c.1 (by linarith [c.2])
  have o:ok p q r:=by
    clear a b c h i j
    interval_cases p<;>interval_cases q<;>interval_cases r<;>decide +kernel
  have a:An α _:=V_ (n:=160+2*(2*p+1)) (w:=2) (by rw [abs_le];push_cast;constructor<;>linarith)
  have b:An β _:=V_ (n:=96+8*(2*q+1)) (w:=8) (by rw [abs_le];push_cast;constructor<;>linarith)
  have c:In f ((2*73728+12288*(2*r+1))*8192,12288*8192):=by rw [In,abs_le];constructor<;>simp only [Z]<;>push_cast<;>linarith
  classical
  refine ⟨fun j=>{i∈range 256|G _ _ _ i j},fun _ _=>filter_subset _ _,fun j l i h=>S_ a b c l (mem_filter.1 h).2,(Nat.le_of_ble_eq_true o).trans ?_⟩
  simp only [card_filter,cn_]
  rw [sum_comm]
  refine sum_le_sum fun i _=>(add_le_add (co_ _) (co_ _)).trans_eq ?_
  rw [sum_range_add _ 224 224,←sum_range_reflect]
  refine congr_arg₂ _ (sum_congr rfl fun j h=>if_congr ?_ rfl rfl) (sum_congr rfl fun j h=>if_congr ?_ rfl rfl)
  · rw [G,if_pos (mem_range.1 h)]
  · rw [G,if_neg (by omega),Nat.add_sub_cancel_left]
