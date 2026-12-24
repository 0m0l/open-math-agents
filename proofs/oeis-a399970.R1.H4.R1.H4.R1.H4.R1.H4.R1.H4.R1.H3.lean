import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadRatioLarge

theorem triple {a b c r s t : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) :
    c=a+b+2*r ∨
    ∃ (e u v : ℤ), 0<e ∧ 0<u ∧ 0<v ∧ u^2=a*e+1 ∧ v^2=b*e+1 ∧
      e=a+b-c+2*r*(r*c-s*t) ∧ c*e+1=(r*c-s*t)^2 ∧ 4*a*b*e<c := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  let e := a+b+c+2*a*b*c-2*r*s*t
  have good : c*e+1=(r*c-s*t)^2 := by
    unfold e
    rw [sub_sq,mul_pow,mul_pow,er,es,et]
    ring
  have nn : 0 ≤ e := by
    by_contra! h
    nlinarith only [good,sq_nonneg (r*c-s*t),mul_le_mul_of_nonneg_left
      (show e ≤  -1 by omega) hc.le,show 1 < c by omega]
  have ident : e*(a+b+c+2*a*b*c+2*r*s*t)=(c-a-b)^2-4*r^2 := by
    unfold e
    rw [mul_comm,←sq_sub_sq,mul_pow (2*r*s),mul_pow (2*r),mul_pow 2,er,es,et]
    ring
  rcases nn.eq_or_lt with q|q
  · rw [←q,zero_mul] at ident
    left
    nlinarith only [ident,cg,hr]
  have g : a*b*c  <  r*s*t := by
    have h : (a*b*c)^2  <  (r*s*t)^2 := by
      calc
        (a*b*c)^2 = (a*b)*(a*c)*(b*c) := by ring
        _  <  r^2*s^2*t^2 := by
          rw [er,es,et]
          gcongr  <;> nlinarith
        _ = (r*s*t)^2 := by ring
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (pow_le_pow_left₀ (by positivity) w 2))
  have small : (c-a-b)^2 < c*(c-a-b) :=
    by rw [sq];exact mul_lt_mul_of_pos_right (by omega) (by omega)
  right
  refine ⟨e,|r*s-a*t|,|r*t-b*s|,q,?_,?_,?_,?_,?_,good,?_⟩
  · have eq : (r*s-a*t)^2=a*e+1 := by
      unfold e
      rw [sub_sq,mul_pow,mul_pow,er,es,et]
      ring
    exact abs_pos.mpr fun h => by rw [h] at eq; nlinarith only [eq,mul_pos ha q]
  · have eq : (r*t-b*s)^2=b*e+1 := by
      unfold e
      rw [sub_sq,mul_pow,mul_pow,er,et,es]
      ring
    exact abs_pos.mpr fun h => by rw [h] at eq; nlinarith only [eq,mul_pos hb q]
  · unfold e
    rw [sq_abs,sub_sq,mul_pow,mul_pow,er,es,et]
    ring
  · unfold e
    rw [sq_abs,sub_sq,mul_pow,mul_pow,er,et,es]
    ring
  · unfold e
    linear_combination -2*c*er
  apply lt_of_mul_lt_mul_left _ hc.le
  nlinarith only [ident,small,mul_lt_mul_of_pos_right g q,
    mul_pos (show 0 < a+b+c by omega) q,mul_pos ha hc,mul_pos hb hc,sq_nonneg r]

theorem nextGap {a b e r u v : ℤ} (ha : 0<a) (ab : a<b) (e4 : 4*b<e)
    (hr : 0<r) (hu : 0<u) (hv : 0<v)
    (er : r^2=a*b+1) (eu : u^2=a*e+1) (ev : v^2=b*e+1) : 4*a*b<e := by
  rcases triple ha ab (show a+b<e by omega) hr hu hv er eu ev with h|⟨f,_,_,hp,_,_,_,_,_,_,d⟩
  · have rb : r<b := by
      nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
        (show 0≤b by omega),show 2≤b by omega,hr]
    omega
  have hb := ha.trans ab
  nlinarith only [d,mul_le_mul_of_nonneg_left (show 1≤f by omega) (show 0≤4*a*b by positivity)]

end QuadRatioLarge

namespace QuadRatioLarge

theorem separation {a b n m : ℤ} (ha : 0 < a)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3) :
    (n+m)*(b-a)<2*(b*m^2-a*n^2) := by
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have mm := hm
  have pos : 0 < 2*m^2*n^2-(n+m)*(n^2+n*m+m^2) := by
    by_cases q : m=3
    · subst m
      interval_cases n <;> norm_num
    have j := mul_le_mul_of_nonneg_right (show 4≤ m by omega) (show 0≤ m*n^2 by positivity)
    have j1 := mul_le_mul_of_nonneg_right nm.le (sq_nonneg n)
    have j2 := mul_le_mul_of_nonneg_right mn.le (show 0≤ m*n by positivity)
    have j3 := mul_le_mul_of_nonneg_right mn.le (sq_nonneg m)
    nlinarith only [j,j1,j2,j3,show 0< m*n^2 by positivity]
  have p := mul_pos pos (sub_pos.mpr mn)
  have l : 0<2*m^2-n-m := by nlinarith only [mm,nm]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
  linarith only [mul_lt_mul_of_pos_left ratio l,mul_pos ha p]

theorem exactLarge {a b c e n m ε : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e) (gap : 4*a*b*e<c)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (bl : m ≤ b) (low : 8*m^2*b<c) (eps : ε=1 ∨ ε= -1)
    (dvd : c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e) :
    ε=1 ∧ (n-m)*e=2*(b*m^2-a*n^2)+(n+m)*(b-a) ∧ 4*b<e := by
  let D := b*m^2-a*n^2
  let S := (n+m)*(b-a)
  let H := (n-m)*e
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have hb := ha.trans ab
  have sp : 0<S := mul_pos (by omega) (by omega)
  have dp : S<2*D := separation ha hm mn nm ratio
  have hp : 0<H := mul_pos (by omega) he
  have dl : 8*D<c := by
    unfold D
    nlinarith only [low,mul_pos ha (show 0<n^2 by positivity)]
  have hl : 4*H<c := by
    unfold H
    nlinarith only [gap,mul_le_mul_of_nonneg_right (show n-m≤b by omega) he.le,
      mul_le_mul_of_nonneg_right (show 1≤a by omega) (mul_pos hb he).le]
  have z : -2*ε*D-S+H=0 := by
    have d : c ∣ -2*ε*D-S+H := by
      convert dvd using 1
      unfold D H S
      ring
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
    rcases eps with h|h <;> rw [h] <;> ring_nf <;> omega
  have sign : ε=1 := by
    rcases eps with h|h
    · exact h
    rw [h] at z
    linarith only [z,dp,hp]
  have l : H=2*D+S := by rw [sign] at z; linarith only [z]
  refine ⟨sign,l,?_⟩
  have d1 : (n-m)*b*m^2<n*D := by unfold D;linarith only [ratio]
  have d2 : (n-m)*b*m<2*D := by
    apply lt_of_mul_lt_mul_left _ np.le
    linarith only [d1,mul_lt_mul_of_pos_right nm (show 0<(n-m)*b*m by
      exact mul_pos (mul_pos (by omega) hb) mp)]
  have d3 : (n-m)*b<S := by
    have h : n*a< m*b := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
      nlinarith only [ratio,mul_le_mul_of_nonneg_left (show m^2≤n^2 by nlinarith only [mn,mp])
        (mul_pos ha np).le]
    unfold S
    nlinarith only [h,mul_pos mp (sub_pos.mpr ab)]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr mn.le)
  unfold H at l
  linarith only [l,d2,d3,mul_le_mul_of_nonneg_left hm (mul_pos (sub_pos.mpr mn) hb).le]

end QuadRatioLarge

namespace QuadRatioLarge
theorem transfer {a b c q e r ε m n : ℤ}
    (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*q)+n*(r+a*q)-m*(r+b*q)) :
    c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e := by
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-(n-m)-2*e*(ε*(n^2*a-m^2*b)+n*a-m*b),?_⟩
  linear_combination 2*q*hk+2*(ε*(n^2*a-m^2*b)+n*a-m*b)*eq+(n-m)*ep

end QuadRatioLarge
namespace QuadSharp

private lemma walk {a c q r : ℤ} (ha : 0<a) (hc : 0<c) (hr : 0<r) (rq : r<q)
    {P : ℕ → ℤ} (p : P 0=q) (j : P 1=(2*a*c+1)*q+2*c*(r+a*q))
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (m : ℕ) :
    (4*a*c)^m*q≤P m ∧ P m≤(7*a*c)^m*q := by
  have pq:=hr.trans rq
  have ac : 1≤a*c := mul_pos ha hc
  have z : ∀ i, 0<P i ∧ P i<P (i+1) := by
    intro i
    induction i with
    | zero =>
      rw [p,j]
      exact ⟨pq,by linarith only [mul_pos (mul_pos ha hc) pq,mul_pos hc hr]⟩
    | succ i ih =>
      refine ⟨ih.1.trans ih.2,?_⟩
      rw [f]
      linarith only [ih.2,mul_pos (mul_pos ha hc) (ih.1.trans ih.2)]
  induction m with
  | zero => simp [p]
  | succ i h =>
    have step : 4*a*c*P i≤P (i+1) ∧ P (i+1)≤7*a*c*P i := by
      cases i with
      | zero =>
        rw [j,p]
        constructor <;> linarith only [pq,mul_pos hc hr,mul_lt_mul_of_pos_left rq hc,
          mul_le_mul_of_nonneg_right ac pq.le,
          mul_le_mul_of_nonneg_right (show 1≤a by omega) (mul_pos hc pq).le]
      | succ i =>
        rw [f]
        constructor <;> linarith only [(z i).1,(z i).2,(z (i+1)).1,
          mul_le_mul_of_nonneg_right ac (z (i+1)).1.le]
    rw [pow_succ,pow_succ]
    constructor
    · linarith only [step.1,mul_le_mul_of_nonneg_left h.1 (show 0≤4*a*c by positivity)]
    linarith only [step.2,mul_le_mul_of_nonneg_left h.2 (show 0≤7*a*c by positivity)]

set_option maxHeartbeats 600000 in
private lemma short {a b c q r : ℤ} {m n : ℕ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (hr : 0<r) (rq : r<q) (hm : 4≤ m) (mn : m<n) (small : 7*(n-m)≤ m)
    (au : a≤(m:ℤ)^2) (cl : c<4*b^2*(m:ℤ)^4)
    {P Q : ℕ → ℤ} (p : P 0=q) (j : P 1=(2*a*c+1)*q+2*c*(r+a*q))
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=q) (j' : Q 1=(2*b*c+1)*q+2*c*(r+b*q))
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) (hit : P n=Q m) :
    b<6*(m:ℤ)^4 := by
  have hb:=ha.trans ab
  have hc:=hb.trans bc
  have pq:=hr.trans rq
  have pm : 0<(m:ℤ) := by omega
  have h : (4*b*c)^m ≤ (7*a*c)^n := by
    apply le_of_mul_le_mul_right _ pq
    exact (walk hb hc hr rq p' j' g m).1.trans (hit ▸ (walk ha hc hr rq p j f n).2)
  have x : b^m<(2*a)^m*(7*a*c)^(n-m) := by
    rw [show n=m+(n-m) by omega,pow_add] at h
    apply lt_of_mul_lt_mul_left _ (show 0≤(4*c)^m by positivity)
    have y : (7*a*c)^m<(4*c)^m*(2*a)^m := by
      rw [←mul_pow]
      exact pow_lt_pow_left₀ (by linarith only [mul_pos ha hc]) (by positivity) (by omega)
    rw [show 4*b*c=4*c*b by ring,mul_pow] at h
    rw [←mul_assoc]
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right y (by positivity))
  by_contra! h'
  have k : (2*a)^7*(7*a*c)≤b^7 := by
    have z := mul_le_mul (pow_le_pow_left₀ ha.le au 8) cl.le hc.le (by positivity)
    linarith only [z,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 5)
      (sq_nonneg b),show 0<(m:ℤ)^20*b^2 by positivity]
  have base : 2*a≤b := by nlinarith only [h',au,show 1≤(m:ℤ)^2 by nlinarith]
  obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le small
  generalize eh : n-m = d at x hl
  rw [hl,pow_add,pow_add,pow_mul,pow_mul] at x
  have w:=mul_le_mul (pow_le_pow_left₀ (by positivity) k d)
    (pow_le_pow_left₀ (by positivity) base l) (by positivity) (by positivity)
  rw [mul_pow] at w
  linarith only [w,x]

end QuadSharp
namespace QuadSharp

private lemma multiple {m h a f K : ℤ} (hp : 0<h)
    (ek : K=2*m*(m+1)+h) (eq : K=(4*a*f+2)*h) : 4≤h := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, m*(m+1)=2*z := by
    rcases Int.even_or_odd m with ⟨d,rfl⟩|⟨d,rfl⟩
    · exact ⟨d*(d+d+1),by ring⟩
    exact ⟨(2*d+1)*(d+1),by ring⟩
  have v : h=4*(z-a*f*h) := by linarith only [ek,eq,hz]
  omega

set_option maxHeartbeats 600000 in
private lemma mainBound {a b e f h A K L m : ℤ}
    (ha : 0<a) (ab : a<b) (hf : 0<f) (far : 4*a*b*f<e)
    (big : 4*b<e) (ea : A=4*a*f+2)
    (norm : e^2-A*b*e+b^2=2*(a+f)*(b+e)-(a-f)^2+4)
    (hm : 4≤ m) (hp : 0<h) (hl : h< m) (mh : m≤7*h)
    (ek : K=2*m*(m+1)+h) (ku : K≤3*m^2) (lp : 0<L) (lu : L≤8*m^2)
    (ed : h*e=K*b-L*a) : b<300*m^4 := by
  have hb:=ha.trans ab
  have he : 0<e := by omega
  have pm : 0< m := by omega
  have kp : 0<K := by nlinarith only [ek,hm,hp]
  have lt : h*e<K*b := by linarith only [ed,mul_pos lp ha]
  have af : 4*a*f*h<K := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith only [lt,mul_lt_mul_of_pos_left far hp]
  have ah : 4*a*h≤3*m^2 := by
    linarith only [af,ku,mul_le_mul_of_nonneg_left (show 1≤f by omega) (mul_pos ha hp).le]
  have fh : 4*f*h≤3*m^2 := by
    linarith only [af,ku,mul_le_mul_of_nonneg_left (show 1≤a by omega) (mul_pos hf hp).le]
  have fe : f<e := by
    nlinarith only [far,mul_le_mul_of_nonneg_right (show 1≤4*a*b by nlinarith only [mul_pos ha hb]) hf.le]
  have pos : 0<e^2-A*b*e+b^2 := by
    nlinarith only [norm,mul_pos (show 0<a+f by omega) (show 0<b+e by omega),
      mul_lt_mul_of_pos_left (show a+f<2*(b+e) by omega) (show 0<a+f by omega),mul_pos ha hf]
  have hi : e^2-A*b*e+b^2≤5*(a+f)*e := by
    nlinarith only [norm,mul_lt_mul_of_pos_left (show b<e by omega) (show 0<a+f by omega),
      sq_nonneg (a-f),mul_le_mul_of_nonneg_right (show 1≤a+f by omega) he.le,
      show 4≤e by omega]
  have cmp : A*h≤K := by
    by_contra! h'
    have low : h<4*a*f := by
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [ea] at h'
      nlinarith only [ek,h',hl,hp,hm]
    have gt : h*b<e := by linarith only [far,mul_lt_mul_of_pos_right low hb]
    have u : b<h*(A*b-e) := by
      linarith only [lt,mul_le_mul_of_nonneg_right (show K+1≤A*h by omega) hb.le]
    have w : h*b^2<h*(A*b-e)*e := by
      linarith only [mul_lt_mul_of_pos_right u he,mul_lt_mul_of_pos_left gt hb]
    linarith only [w,mul_pos hp pos]
  have bd : h*(L*a+5*h*(a+f))≤8*m^4 := by
    have l:=mul_le_mul lu ah (by positivity) (show 0≤8*m^2 by positivity)
    have k:=mul_le_mul (show 4*h≤ m^2 by nlinarith only [hl,hm]) (add_le_add ah fh)
      (by positivity) (sq_nonneg m)
    linarith only [l,k,show 0< m^4 by positivity]
  rcases cmp.eq_or_lt with same|larger
  · have h4:=multiple hp ek (show K=(4*a*f+2)*h by rw [←ea,same])
    have e1 : h*b^2≤(L*a+5*h*(a+f))*e := by
      rw [←same] at ed
      linarith only [mul_le_mul_of_nonneg_left hi hp.le,congrArg (fun w => w*e) ed]
    have e2 : h^3*b≤24*m^6 := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [mul_le_mul_of_nonneg_left e1 (sq_nonneg h),
        mul_le_mul bd (lt.le.trans (mul_le_mul_of_nonneg_right ku hb.le))
          (mul_pos hp he).le (show 0≤8*m^4 by positivity)]
    apply lt_of_mul_lt_mul_left _ (show 0≤ m^2 by positivity)
    nlinarith only [e2,mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ pm.le mh 2) h4 (by norm_num) (by positivity)) hb.le,
      show 0< m^6 by positivity]
  have x : e-A*b≤5*(a+f) := by
    apply le_of_mul_le_mul_right _ he
    linarith only [hi,sq_nonneg b]
  have l : b≤L*a+5*h*(a+f) := by
    linarith only [ed,mul_le_mul_of_nonneg_right (show A*h+1≤K by omega) hb.le,
      mul_le_mul_of_nonneg_left x hp.le]
  linarith only [l,bd,mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_right
    (show 1≤h by omega) hb.le,show 0< m^4 by positivity]

end QuadSharp
namespace QuadSharp
open QuadRatioLarge
set_option maxHeartbeats 900000 in
theorem large {a b c r s t v U V : ℤ} {P Q : ℕ → ℤ} {n m : ℕ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (hm : 4 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*(n:ℤ)^3<b*(m:ℤ)^3)
    (dv : c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V)
    (seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t ∧ c≤4*(m:ℤ)^2*b) ∨
       (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t) ∧
        (let F := (ε*(b*(m:ℤ)^2-a*(n:ℤ)^2)+m*b-n*a)^2-((n:ℤ)-m)^2*r^2
         c ∣ F ∧ c≤F ∧ F<4*b^2*(m:ℤ)^4))))
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*U)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=v) (q' : Q 1=(2*b*c+1)*v+2*c*V)
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i)
    (hit : P n=Q m) (low : 8*(m:ℤ)^2*b<c) :
    b<300*(m:ℤ)^4 ∧ c≤(3*(m:ℤ))^12 := by
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  have mi : 4≤(m:ℤ) := by omega
  have h4 : 4*b<c := by
    nlinarith only [low,hb,mul_le_mul_of_nonneg_right (show 1≤(m:ℤ)^2 by nlinarith only [mi]) hb.le]
  have rb : r<b := by
    nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
      hb.le,show 2≤b by omega,hr]
  obtain ⟨ε,eps,⟨_,_,_,sm⟩|⟨vv,uu,ww,_,fl,fu⟩⟩:=seed
  · linarith only [low,sm,hc]
  have cl:=fl.trans_lt fu
  suffices bound : b<300*(m:ℤ)^4 by
    refine ⟨bound,?_⟩
    nlinarith only [cl,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le bound.le 2)
      (show 0≤(m:ℤ)^4 by positivity),show 0≤(m:ℤ)^12 by positivity]
  by_cases sm : b<(m:ℤ)
  · linarith only [sm,pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
      (show (1:ℕ)≤4 by decide),mi,show (m:ℤ)^1=(m:ℤ) by ring]
  rcases triple ha ab cg hr hs ht er es et with z|⟨e,x,y,he,hx,hy,ex,ey,ep,eq,gap⟩
  · omega
  rw [vv,uu,ww] at dv
  have dd:=transfer ep eq dv
  obtain ⟨sg,ed,big⟩:=exactLarge ha ab cg he gap (by omega : 3≤(m:ℤ))
    (by omega : (m:ℤ)<n) (by omega) ratio (by omega) low eps dd
  let h:=(n:ℤ)-m
  let K:=2*(m:ℤ)*(m+1)+h
  let L:=2*(n:ℤ)*(n+1)-h
  have hp : 0<h := by unfold h;omega
  have hl : h<(m:ℤ) := by unfold h;omega
  have ku : K≤3*(m:ℤ)^2 := by unfold K;nlinarith only [hl,mi]
  have lp : 0<L := by unfold L h;nlinarith only [mi,show 0≤(n:ℤ) by omega,sq_nonneg (n:ℤ)]
  have lu : L≤8*(m:ℤ)^2 := by
    unfold L
    linarith only [hp,mul_le_mul (show (n:ℤ)≤2*m by omega) (show (n:ℤ)+1≤2*m by omega)
      (by omega) (by omega)]
  have exactE : h*e=K*b-L*a := by unfold K L h;linarith only [ed]
  rcases triple ha ab (show a+b<e by omega) hr hx hy er ex ey with z|⟨d,w,_,hd,_,_,_,_,de,_,jump⟩
  · omega
  by_cases hsmall : 7*(n-m)≤ m
  · have qp : 0<r*c-s*t := by
      by_contra! h'
      linarith only [ep,he,cg,mul_nonpos_of_nonneg_of_nonpos hr.le h']
    have rq : r<r*c-s*t := by
      by_contra! k
      nlinarith only [eq,er,pow_le_pow_left₀ qp.le k 2,
        mul_lt_mul_of_pos_right (show a<c by omega) hb,
        mul_lt_mul_of_pos_left (show b<e by omega) hc]
    have au : a≤(m:ℤ)^2 := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [exactE,mul_pos lp ha,mul_le_mul_of_nonneg_right ku hb.le,
        mul_le_mul_of_nonneg_right (show 1≤h by omega) he.le,
        mul_le_mul_of_nonneg_left (show 1≤d by omega) (show 0≤4*a*b by positivity),
        jump,mul_nonneg (sq_nonneg (m:ℤ)) hb.le]
    rw [sg,one_mul] at vv
    rw [vv] at p p'
    rw [vv,uu] at q
    rw [vv,ww] at q'
    have bound:=short ha ab (by omega) hr rq hm mn hsmall au cl p q f p' q' g hit
    linarith only [bound,show 0≤(m:ℤ)^4 by positivity]
  have norm : e^2-(4*a*d+2)*b*e+b^2=2*(a+d)*(b+e)-(a-d)^2+4 := by
    have d1 : 2*(r*x-a*y)*y=e+b-a-d := by
      linear_combination de+2*e*er-2*a*ey
    have d2 : (r*x-a*y)^2=a*d+1 := by
      linear_combination x^2*er + (a*b+1)*ex + a^2*ey - 2*a*e*er - a*de
    linear_combination -(2*(r*x-a*y)*y+e+b-a-d)*d1 + 4*y^2*d2 + 4*(a*d+1)*ey
  exact mainBound ha ab hd jump big rfl norm mi hp hl (by unfold h;omega) rfl ku lp lu exactE

end QuadSharp

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c r s t v U V P Q n m ha ab cg hr hs ht er es et hm mn nm ratio dv seed p q f l i g hit low
  exact QuadSharp.large ha ab cg hr hs ht er es et hm mn nm ratio dv seed p q f l i g hit low
