import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Use an adaptive family of pairwise separated rectangles in the height-angle
grid. For this interval I selected rectangles by evaluating the corner
margins, rejecting overlaps and adding high-area tiles first. The dyadic
enclosures, rectangle data and their area certificate below are specific
to the interval. Every inequality is checked again in Lean.

The general EHP interval arithmetic, error bounds, trig table and soundness
lemmas through EHP.rectangleList_sum are from @bigdegenenergy. The
application to rectangle lists follows their proof (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/00755bb3479d5b02fa86412266a0d0368668cf27/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.lean
-/
-- This version stores no tables: the kernel recomputes interval bounds and counts certified grid cells. Notes above describe the earlier proof.

open MeasureTheory Real
namespace A
abbrev Q:=ℤ×ℤ
def Z:ℤ:=1073741824
def In (x:ℝ) (a:Q):=a.1≤x*Z∧x*Z≤a.2
lemma zp:(0:ℝ)<Z:=by norm_num [Z]
def ad (a b:Q):Q:=(a.1+b.1,a.2+b.2)
def ne (a:Q):Q:=(-a.2,-a.1)
def k (n:ℤ):Q:=(n*Z,n*Z)
def ml (a b:Q):Q:=(min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2))/Z,max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2))/Z+1)
variable {x y u v:ℝ} {a b:Q}
lemma ad_ (h:In x a) (g:In y b):In (x+y) (ad a b):=by
  constructor<;>simp only [ad,Int.cast_add]<;>linarith [h.1,h.2,g.1,g.2]
lemma ne_ (h:In x a):In (-x) (ne a):=by
  constructor<;>simp only [ne,Int.cast_neg]<;>linarith [h.1,h.2]
lemma sb_ (h:In x a) (g:In y b):In (x-y) (ad a (ne b)):=ad_ h (ne_ g)
lemma k_ (n:ℤ):In n (k n):=by simp [In,k]
lemma dv (n:ℤ) {d:ℤ} (h:0<d):(↑(n/d):ℝ)≤n/d∧(n/d:ℝ)≤↑(n/d+1):=by
  have e:(0:ℝ)<d:=by exact_mod_cast h
  rw [le_div_iff₀ e,div_le_iff₀ e]
  exact_mod_cast And.intro (Int.ediv_mul_le n h.ne') (Int.lt_ediv_add_one_mul_self n h).le
lemma mm {X Y a b c d:ℝ} (h:a≤X) (i:X≤b) (g:c≤Y) (j:Y≤d):min (min (a*c) (a*d)) (min (b*c) (b*d))≤X*Y∧X*Y≤ max (max (a*c) (a*d)) (max (b*c) (b*d)):=by
  simp only [min_le_iff,le_max_iff]
  constructor<;>rcases le_total 0 Y with y|y<;>rcases le_total 0 a with z|z<;>rcases le_total 0 b with w|w<;>first|exact .inl (.inl (by nlinarith))|exact .inl (.inr (by nlinarith))|exact .inr (.inl (by nlinarith))|exact .inr (.inr (by nlinarith))
lemma ml_ (h:In x a) (g:In y b):In (x*y) (ml a b):=by
  have e:=mm h.1 h.2 g.1 g.2
  have z:=zp
  rw [show x*Z*(y*Z)=x*y*Z*Z by ring,←div_le_iff₀ z,←le_div_iff₀ z] at e
  have o:(0:ℤ)<Z:=by decide
  constructor
  · refine (dv _ o).1.trans ?_
    exact_mod_cast e.1
  · refine le_trans ?_ (dv _ o).2
    exact_mod_cast e.2
def nw (n:ℤ):ℤ:=Nat.rec 4294967296 (fun _ x=>(x+n/x)/2) 40
def rt (a:Q):Q:=
  let l:=nw (a.1*Z)-1
  let r:=nw (a.2*Z)+1
  if 0≤r∧l^2≤a.1*Z∧a.2*Z≤r^2 then (l,r) else (0,a.2+Z)
lemma rt_ (g:0≤x) (h:In x a):In √x (rt a):=by
  have z:=zp
  have s:=sq_sqrt g
  have t:=mul_nonneg (sqrt_nonneg x) z.le
  have w:(√x*Z)^2=x*Z*Z:=by rw [mul_pow,s];ring
  obtain ⟨h,i⟩:=h
  unfold rt
  extract_lets l r
  split
  · next j=>
    rify at j
    exact ⟨(abs_le_of_sq_le_sq' (by nlinarith) t).2,(abs_le_of_sq_le_sq' (by nlinarith) j.1).2⟩
  · constructor
    · simpa using t
    · push_cast
      nlinarith [sq_nonneg (√x-1)]
def nv (a:Q):Q:=(Z*Z/a.2,Z*Z/a.1+1)
lemma nv_ (h:In x a) (g:0<a.1):In x⁻¹ (nv a):=by
  have z:=zp
  have f:(0:ℝ)<a.1:=by exact_mod_cast g
  have j:=f.trans_le h.1
  have n:x⁻¹*Z=↑(Z*Z)/(x*Z):=by push_cast;field_simp
  have p:(0:ℝ)≤↑(Z*Z):=by exact_mod_cast mul_self_nonneg Z
  rw [In,n]
  exact ⟨(dv _ (by exact_mod_cast j.trans_le h.2)).1.trans (div_le_div_of_nonneg_left p j h.2),(div_le_div_of_nonneg_left p f h.1).trans (dv _ g).2⟩
abbrev C:=Q×Q
def Cn (x y:ℝ) (a:C):=In x a.1∧In y a.2
def cm (a b:C):C:=(ad (ml a.1 b.1) (ne (ml a.2 b.2)),ad (ml a.1 b.2) (ml a.2 b.1))
lemma cm_ {a b:C} (h:Cn x y a) (g:Cn u v b):Cn (x*u-y*v) (x*v+y*u) (cm a b):=⟨sb_ (ml_ h.1 g.1) (ml_ h.2 g.2),ad_ (ml_ h.1 g.2) (ml_ h.2 g.1)⟩
def w1:C:=((1073632253,1073632264),15338641,15338653)
def W (n:ℕ):C:=n.rec (k 1,k 0) fun _ r=>cm r w1
lemma W_ (n:ℕ):Cn (cos (n/70)) (sin (n/70)) (W n):=by
  induction n with
  | zero=>simp [W,Cn,In,k]
  | succ n h=>
    have:=cm_ (b:=w1) (u:=cos (1/70)) (v:=sin (1/70)) h (by
      have a:=abs_le.1 (cos_bound (x:=1/70) (by norm_num [abs_of_pos]))
      have b:=abs_le.1 (sin_bound (x:=1/70) (by norm_num [abs_of_pos]))
      norm_num [abs_of_pos] at a b
      refine ⟨⟨?_,?_⟩,?_,?_⟩<;>norm_num [w1,Z]<;>linarith)
    rw [←cos_add,add_comm (_*_),←sin_add,←add_div] at this
    exact_mod_cast this
def V (i:ℕ):C:=cm (W (2*i+1)) ((Z-109566,Z),(-15339169,15339169))
lemma V_ {i:ℕ} (h:|y-(2*i+1)/70|≤1/70):Cn (cos y) (sin y) (V i):=by
  have:=cm_ (u:=cos (y-(2*i+1)/70)) (v:=sin (y-(2*i+1)/70)) (W_ (2*i+1)) (b:=((Z-109566,Z),(-15339169,15339169))) (by
    generalize y-(2*i+1)/70=y at *
    have a:=one_sub_sq_div_two_le_cos (x:=y)
    have b:=cos_le_one y
    have c:=abs_le.1 (abs_sin_le_abs.trans h)
    have d:=sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    refine ⟨⟨?_,?_⟩,?_,?_⟩<;>simp only [Z]<;>push_cast<;>linarith)
  rw [←cos_add,add_comm (cos _*_),←sin_add] at this
  convert this using 2<;>first|rfl|(push_cast;ring)
def cn (g:ℕ→ℕ) (n:ℕ):ℕ:=n.rec 0 fun i r=>r+g i
lemma il (f:ℝ→ENNReal) (b s:ℝ) {w:ℝ} (hw:0≤w) (g:ℕ→ℕ) (n:ℕ) (h:∀i<n,∀x∈Set.Ico (b+i*w) (b+(i+1)*w),ENNReal.ofReal (g i*s)≤f x):ENNReal.ofReal (cn g n*s*w)≤∫⁻ x in Set.Ico b (b+n*w),f x:=by
  induction n with
  | zero=>simp [cn]
  | succ n z=>
    have e:Set.Ico b (b+(n+1:ℕ)*w)=Set.Ico b (b+n*w)∪Set.Ico (b+n*w) (b+(n+1)*w):=by
      push_cast
      rw [Set.Ico_union_Ico_eq_Ico]<;>nlinarith [mul_nonneg n.cast_nonneg hw]
    rw [e,lintegral_union measurableSet_Ico Set.Ico_disjoint_Ico_same,show (cn g (n+1):ℝ)=cn g n+g n from Nat.cast_add _ _,add_mul,add_mul]
    refine ENNReal.ofReal_add_le.trans (add_le_add (z fun i j=>h i (by omega)) (le_trans ?_ (setLIntegral_mono' measurableSet_Ico (h n (by simp)))))
    rw [setLIntegral_const,volume_Ico,ENNReal.ofReal_mul' hw]
    ring_nf
    rfl
def ev (c:ℕ→ℕ) (x:ℕ):ℕ:=(c 0).add (x.mul ((c 1).add (x.mul ((c 2).add (x.mul ((c 3).add (x.mul ((c 4).add (x.mul (x.mul (c 5)))))))))))
def te (b:ℕ→Q) (j:ℕ):Bool:=(ev (fun q=>(-(b q).1).toNat.mul (16^(6-q-q/5))) (j+1)).blt (ev (fun q=>(b q).1.toNat.mul (16^(6-q-q/5))) j)
lemma te_ {b:ℕ→Q} {j:ℕ} {c d e f g:ℝ} (h:te b j) (l:j≤ x*16) (r:x*16≤j+1) (B:In c (b 0)) (C:In d (b 1)) (D:In e (b 2)) (E:In f (b 3)) (F:In g (b 4)) (G:In (-4:ℤ) (b 5)):0<c+d*x+e*x^2+f*x^3+g*x^4-4*x^6:=by
  have h:=Nat.cast_lt (α:=ℝ)|>.2 (Nat.blt_eq.mp h)
  have j0:(0:ℝ)≤j:=j.cast_nonneg
  have x0:0≤x*16:=j0.trans l
  have t:0≤ x:=by linarith
  have g (c:ℕ→ℕ) (u v:ℝ) (i:0≤u) (j:u≤v):(c 0:ℝ)+u*(c 1+u*(c 2+u*(c 3+u*(c 4+u*(u*c 5)))))≤c 0+v*(c 1+v*(c 2+v*(c 3+v*(c 4+v*(v*c 5))))):=by
    have:=i.trans j
    gcongr
  simp only [ev,Nat.add_eq,Nat.mul_eq] at h
  push_cast at h
  have h:=(g (fun q=>(b q).1.toNat*16^(6-q-q/5)) _ _ j0 l).trans_lt' ((g (fun q=>(-(b q).1).toNat*16^(6-q-q/5)) _ _ x0 r).trans_lt (by push_cast;exact h))
  have m (q) {z:ℝ} (n:ℕ) (h:In z (b q)):((b q).1.toNat-(-(b q).1).toNat:ℝ)*x^n≤z*Z*x^n:=by
    have:((b q).1:ℝ)=(b q).1.toNat-(-(b q).1).toNat:=by exact_mod_cast (Int.toNat_sub_toNat_neg _).symm
    rw [←this]
    exact mul_le_mul_of_nonneg_right h.1 (pow_nonneg t n)
  push_cast at h
  refine pos_of_mul_pos_left (b:=(Z:ℝ)) ?_ zp.le
  have:=m 5 6 G
  push_cast at this
  norm_num at h
  linarith [m 0 0 B,m 1 1 C,m 2 2 D,m 3 3 E,m 4 4 F]
lemma cd (s:Bool) (h:In x a):In (cond s x (-x)) (cond s a (ne a)):=by
  cases s
  · exact ne_ h
  · exact h
def S (p q:Q) (s:Bool) (i j:ℕ):Q:=
  let n:=ad (ml p p) (ml q q)
  let z:=cm (p,q) (p,q)
  let m:=ml (k 3) (nv n)
  let v:=V i
  let w:=cm v v
  let E:=cm (p,ne q) (cm w w)
  let c:=(cm (ad (k 9) (ne z.1),ne z.2) v).2
  let c:=cond s c (ne c)
  let G:=(cm (ad (ml m p) p,ad q (ne (ml m q))) w).2
  let P:=cm (ad (k 3) z.1,ne z.2) w
  let H:=ml n (ml G G)
  let a:=ml (k 2) (ml E.2 c)
  let b:=ml (k 3) P.2
  match j with
  | 0=>ad (ml a a) (ne (ml (k 4) (ml (ml E.2 G) H)))
  | 1=>ml (k (-2)) (ml a b)
  | 2=>ad (ml b b) (ne (ml (k 12) H))
  | 3=>ml (k 8) (ml E.1 c)
  | 4=>ml (k (-12)) P.1
  | _=>k (-4)
def gg (p q:Q) (i j:ℕ):Bool:=cond (j.blt 64) (te (S p q false i) (63-j)) (te (S p q true i) (j-64))
lemma S_ {p q y h:ℝ} {P R:Q} {i j:ℕ} (hp:In p P) (hr:In q R) (o:0<(ad (ml P P) (ml R R)).1) (hy:|y-(2*i+1)/70|≤1/70) (l:-4/3+j*(1/48)≤ h) (r:h≤-4/3+(j+1)*(1/48)) (g:gg P R i j) {ζ:ℂ} (z:ζ=⟨p,q⟩) (z0:ζ≠0):
    let u:ℂ:=ζ/(‖ζ‖:ℂ)
    let v:ℂ:=Complex.exp ((y:ℂ)*Complex.I)
    let E:ℂ:=u⁻¹*v^4
    let J:ℂ:=u⁻¹*(-1-ζ^2/3)*v^2
    let c:ℝ:=(u⁻¹*(2*ζ/3-2*ζ^3/27)*v^1).im
    0<(h*(E*star J).im+E.im*c)^2+(4/27:ℝ)*E.im*J.im^3+h^2*(4*h*E.re*c-(4/3:ℝ)*J.im^2+4*h^2*((E*star J).re-h^2)):=by
  obtain ⟨s,x,J,g,l,r,e⟩:∃(s:Bool) (x:ℝ) (J:ℕ),te (S P R s i) J∧J≤ x*16∧x*16≤J+1∧x=cond s (3*h) (-(3*h)):=by
    rcases lt_or_ge j 64 with u|u
    · rw [gg,Nat.blt_eq.mpr u,cond_true] at g
      have:=Nat.cast_sub (R:=ℝ) (show j≤63 from Nat.le_of_lt_succ u)
      push_cast at this
      exact ⟨_,_,_,g,by rw [this,cond];linarith,by rw [this,cond];linarith,rfl⟩
    · rw [gg,Bool.eq_false_iff.2 fun h=>u.not_gt (Nat.blt_eq.mp h),cond_false] at g
      have:=Nat.cast_sub (R:=ℝ) u
      push_cast at this
      exact ⟨_,_,_,g,by rw [this,cond];linarith,by rw [this,cond];linarith,rfl⟩
  have n:=ad_ (ml_ hp hp) (ml_ hr hr)
  have d:=cm_ (a:=(P,R)) (b:=(P,R)) ⟨hp,hr⟩ ⟨hp,hr⟩
  have m:=ml_ (k_ 3) (nv_ n o)
  have v:=V_ hy
  have w:=cm_ v v
  have E:=cm_ (a:=(P,ne R)) ⟨hp,ne_ hr⟩ (cm_ w w)
  have c:=(cm_ (a:=(_,_)) ⟨sb_ (k_ 9) d.1,ne_ d.2⟩ v).2
  have c:=cd s c
  have G:=(cm_ (a:=(_,_)) ⟨ad_ (ml_ m hp) hp,sb_ hr (ml_ m hr)⟩ w).2
  have D:=cm_ (a:=(_,_)) ⟨ad_ (k_ 3) d.1,ne_ d.2⟩ w
  have H:=ml_ n (ml_ G G)
  have a:=ml_ (k_ 2) (ml_ E.2 c)
  have b:=ml_ (k_ 3) D.2
  have t:=te_ g l r (sb_ (ml_ a a) (ml_ (k_ 4) (ml_ (ml_ E.2 G) H))) (ml_ (k_ (-2)) (ml_ a b)) (sb_ (ml_ b b) (ml_ (k_ 12) H)) (ml_ (k_ 8) (ml_ E.1 c)) (ml_ (k_ (-12)) D.1) (k_ (-4))
  clear n d m v w E c G D H a b hp hr g l r hy o
  have r0:0<‖ζ‖:=norm_pos_iff.2 z0
  have r1:p*p+q*q=‖ζ‖^2:=by rw [Complex.sq_norm,z,Complex.normSq_mk]
  have u:(ζ/(‖ζ‖:ℂ))⁻¹=⟨p/‖ζ‖,-q/‖ζ‖⟩:=by
    apply inv_eq_of_mul_eq_one_right
    generalize ‖ζ‖=r at *
    rw [z]
    apply Complex.ext<;>simp<;>field_simp<;>linarith
  have v:Complex.exp ((y:ℂ)*Complex.I)=⟨cos y,sin y⟩:=Complex.ext (Complex.exp_ofReal_mul_I_re y) (Complex.exp_ofReal_mul_I_im y)
  have o:=sin_sq_add_cos_sq y
  simp only [v,u]
  refine pos_of_mul_pos_right (a:=729) (t.trans_eq ?_) (by norm_num)
  clear t u v z0
  rw [r1]
  generalize ‖ζ‖=r at *
  generalize cos y=C at *
  generalize sin y=T at *
  have v:(⟨C,T⟩:ℂ)^2=⟨C*C-T*T,C*T+T*C⟩:=by
    apply Complex.ext<;>simp [pow_two]
  rw [show (⟨C,T⟩:ℂ)^4=(⟨C,T⟩^2)^2 by ring,v]
  have o:(C*C-T*T)^2+(C*T+T*C)^2=1:=by linear_combination (T^2+C^2+1)*o
  generalize C*C-T*T=U at *
  generalize C*T+T*C=V at *
  have M:(3:ℤ)*(r^2)⁻¹*r^2=3:=by push_cast;field_simp
  generalize (3:ℤ)*(r^2)⁻¹=m at *
  have e1:(⟨p/r,-q/r⟩:ℂ)*⟨U,V⟩^2=⟨(p*(U*U-V*V)- -q*(U*V+V*U))/r,(p*(U*V+V*U)+ -q*(U*U-V*V))/r⟩:=by
    apply Complex.ext<;>simp [pow_two]<;>ring
  have j:(⟨p/r,-q/r⟩:ℂ)*(-1-ζ^2/3)*⟨U,V⟩=⟨-(r/3)*((m*p+p)*U-(q-m*q)*V),-(r/3)*((m*p+p)*V+(q-m*q)*U)⟩:=by
    rw [z]
    apply Complex.ext<;>simp [pow_two]<;>field_simp<;>grind
  have d:((⟨p/r,-q/r⟩:ℂ)*(2*ζ/3-2*ζ^3/27)*(⟨C,T⟩:ℂ)^1).im=2*r/27*(((9:ℤ)-(p*p-q*q))*T+ -(p*q+q*p)*C):=by
    rw [z]
    simp [pow_succ]
    field_simp
    grind
  have a:((3:ℤ)+(p*p-q*q))*V+ -(p*q+q*p)*U=(p*(U*V+V*U)+ -q*(U*U-V*V))*((m*p+p)*U-(q-m*q)*V)-(p*(U*U-V*V)- -q*(U*V+V*U))*((m*p+p)*V+(q-m*q)*U):=by
    push_cast
    grind
  have b:((3:ℤ)+(p*p-q*q))*U- -(p*q+q*p)*V=(p*(U*U-V*V)- -q*(U*V+V*U))*((m*p+p)*U-(q-m*q)*V)+(p*(U*V+V*U)+ -q*(U*U-V*V))*((m*p+p)*V+(q-m*q)*U):=by
    push_cast
    grind
  rw [d,j,e1,a,b,e]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  cases s<;>simp only [cond]<;>push_cast<;>field_simp<;>ring
lemma ar {f:ℝ→ℝ→ENNReal} {g:ℕ→ℕ→Bool} {D:ℝ} (o:0≤ D) (e:∫⁻ y in Set.Icc 0 π,∫⁻ x,f y x≤ENNReal.ofReal D) (h:∀(i j:ℕ) (y x:ℝ),|y-(2*i+1)/70|≤1/70→-4/3+j*(1/48)≤ x→x≤-4/3+(j+1)*(1/48)→ g i j→1≤ f y x):(cn (fun i=>cn (fun j=>(g i j).toNat) 112) 109:ℝ)*(1/48)*(2/70)≤ D:=by
  rw [←ENNReal.ofReal_le_ofReal_iff o]
  refine ((il (fun y=>∫⁻ x,f y x) 0 (1/48) (w:=2/70) (by norm_num) _ 109 fun i _ y a=>le_trans (by rw [mul_one]) ((il (f y) (-4/3) 1 (w:=1/48) (by norm_num) _ 112 fun j _ x b=>?_).trans (setLIntegral_le_lintegral _ _))).trans (lintegral_mono_set (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by push_cast;linarith [pi_gt_d2]))))).trans e
  cases c:g i j
  · simp
  · simpa using h i j y x (by rw [abs_le];constructor<;>linarith [a.1,a.2]) b.1 b.2.le c
def T (a:ℕ):Q:=(a*8388608,(a+1)*8388608)
def B (a:ℕ):Q:=ad (k 1) (ne (ml (T a) (T a)))
def U (a:ℕ):Q:=rt (ad (ad (ml (k 2) (rt (ad (ad (k 1) (B a)) (ml (B a) (B a))))) (k 3)) (ne (ml (T a) (T a))))
def X (a:ℕ):Q:=ne (T a)
def Y (a:ℕ):Q:=ml (ml (rt (k 3)) (B a)) (nv (U a))
def N (a:ℕ):Q:=ad (ml (X a) (X a)) (ml (Y a) (Y a))
def ok (a:ℕ):Bool:=0<(U a).1∧0<(N a).1∧64*29^8*(N a).2*3360^8<9*20^8*(cn (fun i=>cn (fun j=>(gg (X a) (Y a) i j).toNat) 112) 109*2)^8*Z
end A
open A in
set_option maxHeartbeats 0 in
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1:=by
  intro D h g t ht w z
  generalize q:√3*_/_=s at *
  obtain ⟨a,⟨b,c⟩,l,r⟩:∃a:ℕ,(48≤a∧a≤50)∧(a:ℝ)/128≤t∧t≤(a+1)/128:=⟨⌊t*128⌋₊,⟨Nat.le_floor (by push_cast;linarith [ht.1]),Nat.floor_le_of_le (by push_cast;linarith [ht.2])⟩,by linarith [Nat.floor_le (show 0≤t*128 by linarith [ht.1])],by linarith [Nat.lt_floor_add_one (t*128)]⟩
  have T:In t (T a):=by constructor<;>simp only [A.T,Z]<;>push_cast<;>linarith
  have b:=sb_ (k_ 1) (ml_ T T)
  have R:=rt_ (by push_cast;nlinarith [sq_nonneg (1-t^2+1/2)]) (ad_ (ad_ (k_ 1) b) (ml_ b b))
  have R:=rt_ (by
    have:=abs_le.1 (abs_le_sqrt (x:=(1-t^2)/2) (y:=1+(1-t^2)+(1-t^2)^2) (by nlinarith [sq_nonneg (1-t^2+1)]))
    push_cast
    ring_nf at this ⊢
    linarith) (sb_ (ad_ (ml_ (k_ 2) R) (k_ 3)) (ml_ T T))
  have o:ok a:=by
    clear l r T b R
    interval_cases a<;>decide +kernel
  obtain ⟨u,n,o⟩:=of_decide_eq_true o
  have x1:In _ (X a):=ne_ T
  have y1:In _ (Y a):=ml_ (ml_ (rt_ (by norm_num) (k_ 3)) b) (nv_ R u)
  rw [show _*_=s by rw [←q];push_cast;ring_nf] at y1
  have e:-(t:ℂ)+Complex.I*(s:ℂ)=⟨-t,s⟩:=by apply Complex.ext<;>simp
  have K:=ar (g _ w z) (h _ w z) fun i j y x a b c d=>(if_pos (S_ x1 y1 n a b c d e z)).ge
  have m:=(ad_ (ml_ x1 x1) (ml_ y1 y1)).2
  have r1:=Complex.sq_norm (-(t:ℂ)+Complex.I*(s:ℂ))
  have r0:=norm_pos_iff.2 z
  rw [e,Complex.normSq_mk,←e] at r1
  rw [←r1] at m
  change _≤((N a).2:ℝ) at m
  generalize (N a).2=N at *
  generalize cn _ 109=c at *
  generalize ‖-(t:ℂ)+Complex.I*(s:ℂ)‖=r at *
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left K (by positivity))
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
  rw [mul_pow,show √√(3/(8*r))^4=(√√(3/(8*r))^2)^2 by ring,sq_sqrt (by positivity),sq_sqrt (by positivity),div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rify at o
  simp only [Z] at o m
  push_cast at o m
  linarith
