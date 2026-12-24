import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadSize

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

end QuadSize

namespace QuadSize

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

end QuadSize

namespace QuadSmall

theorem upper {a b c e q r : ℤ}
    (ha : 0<a) (hb : 0<b) (he : 0<e) (er : r^2=a*b+1)
    (eq : q^2=c*e+1) (el : e=a+b-c+2*r*q) :
    c<4*a*b*e+3*(a+b+e) := by
  have w : (q-r*e)^2=(a*e+1)*(b*e+1) := by
    linear_combination eq + e*el + e^2*er
  have u : (r*(q-r*e))^2 < (a*b*e+a+b+e)^2 := by
    rw [mul_pow,w,er]
    linarith only [show 1≤a^2 by nlinarith,sq_nonneg b,sq_nonneg e,
      show 0<a*b*e*(a+b+e) by positivity,mul_pos ha hb,mul_pos ha he,mul_pos hb he]
  have x : r*(q-r*e)<a*b*e+a+b+e := by
    by_contra! h
    exact (not_le_of_gt u) (pow_le_pow_left₀ (by positivity) h 2)
  linarith only [x,el,congrArg (fun w=>e*w) er]

end QuadSmall
namespace QuadFour
open QuadSize
set_option maxHeartbeats 600000 in
theorem large {a b c e r u v ε : ℤ} {n : ℕ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e) (hr : 0<r)
    (hu : 0<u) (hv : 0<v) (eu : u^2=a*e+1) (ev : v^2=b*e+1)
    (er : r^2=a*b+1) (gap : 4*a*b*e<c)
    (mn : 4<n) (nm : n<8) (ratio : a*(n:ℤ)^3<b*4^3)
    (est : (4*a*c+1)^(n-4)*a^4<b^4)
    (low : 128*b<c) (eps : ε=1 ∨ ε= -1)
    (dvd : c ∣ 2*ε*((n:ℤ)^2*a-4^2*b)+(n+4)*(a-b)+((n:ℤ)-4)*e) : False := by
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  have base : 4*a^5*c<b^4 := by
    have j : 4*a*c+1≤(4*a*c+1)^(n-4) :=
      le_self_pow₀ (show 1≤4*a*c+1 by nlinarith [mul_pos ha hc]) (by omega)
    linarith only [est,mul_le_mul_of_nonneg_right j (show 0≤a^4 by positivity),pow_pos ha 4]
  have ba : 8*a<b := by
    by_contra! h
    linarith only [base,mul_lt_mul_of_pos_left low (show 0<4*a^5 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h 3) hb.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1≤a by omega) (by decide : (3:ℕ)≤5)) hb.le]
  obtain ⟨_,ed,big⟩:=exactLarge ha ab cg he gap (by decide : (3:ℤ)≤4)
    (by omega : 4<(n:ℤ)) (by omega) ratio (by omega) (by linarith only [low]) eps dvd
  have far : 16*b^2<c := by
    nlinarith only [big,gap,mul_lt_mul_of_pos_left big hb,
      mul_nonneg (show 0≤a-1 by omega) (mul_pos hb he).le]
  have five : n=5 := by
    by_contra h
    have w : (4*a*c+1)^2≤(4*a*c+1)^(n-4) :=
      pow_le_pow_right₀ (show 1≤4*a*c+1 by nlinarith [mul_pos ha hc]) (by omega)
    have j : b^2<4*a*c+1 := by nlinarith only [far,sq_nonneg b,
      mul_le_mul_of_nonneg_right (show 1≤a by omega) hc.le,hc]
    linarith only [est,w,pow_le_pow_left₀ (sq_nonneg b) j.le 2,
      le_mul_of_one_le_right (show 0≤(4*a*c+1)^(n-4) by positivity)
        (show 1≤a^4 by exact one_le_pow₀ (by omega))]
  subst n
  norm_num at ed
  have eb : 33*b<e := by omega
  have strong : 22*a<b := by
    have bound : 528*a^6<b^2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg b)
      linarith only [base,mul_lt_mul_of_pos_left gap (show 0<4*a^5 by positivity),
        mul_lt_mul_of_pos_left eb (show 0<16*a^6*b by positivity)]
    by_contra! h
    linarith only [bound,pow_le_pow_left₀ hb.le h 2,
      pow_le_pow_right₀ (show 1≤a by omega) (by decide : (2:ℕ)≤6),show 0<a^2 by positivity]
  rcases triple ha ab (show a+b<e by omega) hr hu hv er eu ev with h|⟨f,x,y,hf,_,_,ex,_,ef,eq,d⟩
  · have rb : r<b := by
      nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
        (show 0≤b by omega),show 2≤b by omega,hr]
    omega
  have bound : a*f≤10 := by
    by_contra! h
    nlinarith only [d,ed,ha,hb,mul_le_mul_of_nonneg_right h hb.le]
  have small : a*f≤8 := by
    have p : -3≤x ∧ x≤3 := by constructor <;> by_contra! w <;> nlinarith only [ex,bound,w]
    nlinarith only [ex,sq_le_sq' p.1 p.2]
  have fl : f≤8 := by nlinarith only [small,mul_le_mul_of_nonneg_right (show 1≤a by omega) hf.le]
  have up:=QuadSmall.upper ha hb hf er eq.symm ef
  nlinarith only [up,mul_le_mul_of_nonneg_right small hb.le,fl,ed,strong,ha]

end QuadFour

namespace QuadMiddle

private theorem between {c d : ℤ} (hc : 0<c) (h : c∣d) (k : ℤ)
    (lo : k*c<d) (hi : d<(k+1)*c) : False := by
  obtain ⟨j,rfl⟩:=h
  have h1 : k<j := lt_of_mul_lt_mul_right (by rw [mul_comm c] at lo;exact lo) hc.le
  have h2 : j<k+1 := lt_of_mul_lt_mul_right (by rw [mul_comm c] at hi;exact hi) hc.le
  omega

set_option maxHeartbeats 1600000 in
private theorem linear {a b c s t u e ε n : ℤ}
    (ha : 0<a) (he : 0<e) (hb : 2048≤b) (hs : 0<s) (hc : 0<c)
    (hn : 5≤n) (hn' : n≤7) (eps : ε=1 ∨ ε= -1) (ut : 2*u*t=c+b-a-e)
    (cases :
       (u=2 ∧ a≤3 ∧ e≤3 ∧ 139*b<10*c ∧ 16*c<223*b ∧ 6*s≤b) ∨
       (u=3 ∧ a≤8 ∧ e≤8 ∧ 32*b<c ∧ c<36*b ∧ 5*s≤2*b) ∨
       (u=4 ∧ a≤15 ∧ e≤15 ∧ 60*b<c ∧ c<64*b ∧ s≤b) ∨
       (u=5 ∧ a≤24 ∧ e≤24 ∧ 96*b<c ∧ c<100*b ∧ s≤2*b))
    (dv : c ∣ (n^2*a-16*b)*ε+n*s-4*t ∨
      c ∣ 2*ε*(n^2*a-16*b)+(n+4)*(a-b)+(n-4)*e) : False := by
  have x : 0<n^2*a := by positivity
  have xx := mul_le_mul_of_nonneg_right (show n^2≤49 by nlinarith only [hn,hn']) ha.le
  have y := mul_pos (show 0<n by omega) hs
  have yy := mul_le_mul_of_nonneg_right hn' hs.le
  have j := mul_le_mul_of_nonneg_right (show n+4≤11 by omega) ha.le
  have jj := mul_pos (show 0<n+4 by omega) ha
  have k := mul_le_mul_of_nonneg_right (show n+4≤11 by omega) (show 0≤b by omega)
  have kk := mul_le_mul_of_nonneg_right (show 9≤n+4 by omega) (show 0≤b by omega)
  have i := mul_le_mul_of_nonneg_right (show n-4≤3 by omega) he.le
  have ii := mul_pos (show 0<n-4 by omega) he
  rcases dv with d|d
  · rcases cases with ⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩
    · rcases eps with rfl|rfl
      · apply between hc d (-3) <;> linarith only [x,xx,y,yy,ut,A,E,l,h,w,ha,he,hb]
      apply between hc d 0 <;> linarith only [x,xx,y,yy,ut,A,E,l,h,w,ha,he,hb]
    · rcases eps with rfl|rfl
      · apply between hc d (-2) <;> linarith only [x,xx,y,yy,ut,A,E,l,h,w,ha,he,hb]
      apply between hc d (-1) <;> linarith only [x,xx,y,yy,ut,A,E,l,h,w,ha,he,hb]
    all_goals rcases eps with rfl|rfl <;> apply between hc d (-1) <;>
      linarith only [x,xx,y,yy,ut,A,E,l,h,w,ha,he,hb]
  rcases cases with ⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩|⟨rfl,A,E,l,h,w⟩
  · rcases eps with rfl|rfl
    · by_cases eq : n=5
      · subst n
        apply between hc d (-3) <;> linarith only [A,E,l,h,ha,he,hb]
      have k' := mul_le_mul_of_nonneg_right (show 10≤n+4 by omega) (show 0≤b by omega)
      apply between hc d (-4) <;> linarith only [x,xx,k,k',j,jj,i,ii,A,E,l,h,ha,he,hb]
    apply between hc d 1 <;> linarith only [x,xx,k,kk,j,jj,i,ii,A,E,l,h,ha,he,hb]
  · rcases eps with rfl|rfl
    · apply between hc d (-2) <;> linarith only [x,xx,k,kk,j,jj,i,ii,A,E,l,h,ha,he,hb]
    apply between hc d 0 <;> linarith only [x,xx,k,kk,j,jj,i,ii,A,E,l,h,ha,he,hb]
  all_goals
    rcases eps with rfl|rfl
    · apply between hc d (-1) <;> linarith only [x,xx,k,kk,j,jj,i,ii,A,E,l,h,ha,he,hb]
    apply between hc d 0 <;> linarith only [x,xx,k,kk,j,jj,i,ii,A,E,l,h,ha,he,hb]

end QuadMiddle
namespace QuadMiddle

set_option maxHeartbeats 1500000 in
theorem clip {a b c s t u e ε n : ℤ}
    (ha : 0<a) (he : 0<e) (hb : 0<b) (hs : 0<s) (hu : 0<u)
    (es : s^2=a*c+1) (et : t^2=b*c+1) (eu : u^2=a*e+1)
    (gap : 4*a*b*e<c) (cap : c<4*a*b*e+3*(a+b+e)) (low : c≤128*b)
    (hn : 5≤n) (hn' : n≤7) (eps : ε=1 ∨ ε= -1) (ut : 2*u*t=c+b-a-e)
    (dv : c ∣ (n^2*a-16*b)*ε+n*s-4*t ∨
      c ∣ 2*ε*(n^2*a-16*b)+(n+4)*(a-b)+(n-4)*e) :
    b<2048 ∧ 2≤u ∧ u≤5 := by
  have hc : 0<c := by nlinarith only [gap,show 0<4*a*b*e by positivity]
  have ae : a*e<32 := by apply lt_of_mul_lt_mul_right _ hb.le;linarith only [gap,low]
  have lo : 2≤u := by nlinarith only [eu,hu,mul_pos ha he]
  have hi : u≤5 := by nlinarith only [eu,hu,ae]
  refine ⟨?_,lo,hi⟩
  by_contra! h
  have aa : a≤a*e := by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤e by omega) ha.le]
  have ee : e≤a*e := by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤a by omega) he.le]
  apply linear ha he h hs hc hn hn' eps ut _ dv
  have eq : c*(4*a*e*b+2*b-c)=b^2-2*(a+e)*(b+c)+(a-e)^2-4 := by
    linear_combination (2*u*t+c+b-a-e)*ut-4*t^2*eu-4*(a*e+1)*et
  have be : 4*a*b*e=4*(u^2-1)*b := by linear_combination -4*b*eu
  rw [be] at cap gap
  interval_cases u
  · have ay : a*e=3 := by norm_num at eu; omega
    have a4 : a+e≤4 := by
      nlinarith only [ay,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega)]
    have l : 12*b<c := by linarith only [gap]
    have x : c*(14*b-c)=b^2-2*(a+e)*(b+c)+(a-e)^2-4 := by
      linear_combination eq - 4*b*c*ay
    have w : (a-e)^2≤4 := by nlinarith only [a4,ha,he,ay]
    have m : 139*b<10*c := by
      apply lt_of_mul_lt_mul_right _ hc.le
      nlinarith only [x,w,mul_lt_mul_of_pos_right l hb,mul_pos (show 0<a+e by omega)
        (show 0<b+c by omega),sq_pos_of_pos hb]
    have z : c<15*b := by
      have z' : c<16*b := by linarith only [cap,h,a4]
      apply lt_of_mul_lt_mul_right _ hc.le
      nlinarith only [x,mul_le_mul a4 (show b+c≤17*b by omega) (by omega) (by decide : (0:ℤ)≤4),
        mul_pos hb hc,mul_le_mul_of_nonneg_right h hb.le,sq_nonneg (a-e),h]
    have p : 16*c<223*b := by
      apply lt_of_mul_lt_mul_right _ hc.le
      nlinarith only [x,mul_le_mul a4 (show b+c≤16*b by omega) (by omega) (by decide : (0:ℤ)≤4),
        mul_lt_mul_of_pos_right z hb,mul_le_mul_of_nonneg_right (show 2048≤b by omega) hb.le,sq_nonneg (a-e),h]
    have sc : 6*s≤b := by
      by_contra! g
      nlinarith only [es,mul_le_mul (show a≤3 by omega) z.le hc.le (by decide : (0:ℤ)≤3),
        mul_le_mul_of_nonneg_right h hb.le,pow_le_pow_left₀ hb.le g.le 2,h]
    exact .inl ⟨rfl,by omega,by omega,m,p,sc⟩
  · have ay : a*e=8 := by norm_num at eu; omega
    have z : c<36*b := by linarith only [cap,h,aa,ee,ay]
    have sc : 5*s≤2*b := by
      by_contra! g
      nlinarith only [es,mul_le_mul (show a≤8 by omega) z.le hc.le (by decide : (0:ℤ)≤8),
        mul_le_mul_of_nonneg_right h hb.le,pow_le_pow_left₀ (by omega : 0≤2*b) g.le 2,h]
    exact .inr (.inl ⟨rfl,by omega,by omega,by linarith only [gap],z,sc⟩)
  · have ay : a*e=15 := by norm_num at eu; omega
    have z : c<64*b := by linarith only [cap,h,aa,ee,ay]
    have sc : s≤b := by
      by_contra! g
      nlinarith only [es,mul_le_mul (show a≤15 by omega) z.le hc.le (by decide : (0:ℤ)≤15),
        mul_le_mul_of_nonneg_right h hb.le,pow_le_pow_left₀ hb.le g.le 2,h]
    exact .inr (.inr (.inl ⟨rfl,by omega,by omega,by linarith only [gap],z,sc⟩))
  have ay : a*e=24 := by norm_num at eu; omega
  have z : c<100*b := by linarith only [cap,h,aa,ee,ay]
  have sc : s≤2*b := by
    by_contra! g
    nlinarith only [es,mul_le_mul (show a≤24 by omega) z.le hc.le (by decide : (0:ℤ)≤24),
      mul_le_mul_of_nonneg_right h hb.le,pow_le_pow_left₀ (by omega : 0≤2*b) g.le 2,h]
  exact .inr (.inr (.inr ⟨rfl,by omega,by omega,by linarith only [gap],z,sc⟩))

end QuadMiddle

namespace QuadScan

def finalCheck (a b c s t e : ℕ) (n : ℕ) (ε : ℤ) : Bool :=
  if b^4 ≤ (4*a*c+1)^(n-4)*a^4 then true
  else decide (¬ ((c:ℤ) ∣ ((n:ℤ)^2*a-16*b)*ε+n*s-4*t ∨
    (c:ℤ) ∣ 2*ε*((n:ℤ)^2*a-16*b)+((n:ℤ)+4)*((a:ℤ)-b)+((n:ℤ)-4)*e))

def forRoot (a e u r : ℕ) : Bool :=
  let b := (r*r-1)/a
  if b≤a ∨ r*r≠a*b+1 then true else
  let w := Nat.sqrt (b*e+1)
  if w*w≠b*e+1 then true else
  let c := a+b+e+2*a*b*e+2*r*u*w
  let s := a*w+r*u
  let t := b*u+r*w
  [5,6,7].all fun n => [1,-1].all (finalCheck a b c s t e n)

def forEntry (u a : ℕ) : Bool :=
  let e := (u*u-1)/a
  if a=0 ∨ e=0 ∨ u*u≠a*e+1 then true else
  (List.range (Nat.sqrt (a*2048+1)+1)).all (forRoot a e u)

def scan (u : ℕ) := (List.range 25).all (forEntry u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem check2 : scan 2 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem check3 : scan 3 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem check4 : scan 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem check5 : scan 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem checked {a b e r u w n : ℕ} {ε : ℤ}
    (ha : 0<a) (ab : a<b) (hb : b<2048) (he : 0<e)
    (er : r^2=a*b+1) (eu : u^2=a*e+1) (ew : w^2=b*e+1)
    (lo : 2≤u) (hi : u≤5)
    (mn : 4<n) (nm : n<8) (eps : ε=1 ∨ ε= -1) :
    finalCheck a b (a+b+e+2*a*b*e+2*r*u*w) (a*w+r*u) (b*u+r*w) e n ε = true := by
  have ok : scan u=true := by
    interval_cases u
    · exact check2
    · exact check3
    · exact check4
    exact check5
  have al : a<25 := by
    nlinarith only [eu,hi,Nat.mul_le_mul_left a (show 1≤e by omega)]
  have l := List.all_eq_true.mp ok a (List.mem_range.mpr al)
  have f : (u*u-1)/a=e := by rw [←sq,eu,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ha]
  simp only [forEntry,f] at l
  simp only [←sq,eu,ne_eq,not_true_eq_false,or_false,ha.ne',he.ne',if_false] at l
  have rl : r < Nat.sqrt (a*2048+1)+1 := by
    apply Nat.lt_add_one_iff.mpr
    rw [Nat.le_sqrt,←sq,er]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a hb.le) 1
  have q := List.all_eq_true.mp l r (List.mem_range.mpr rl)
  have g : (r*r-1)/a=b := by rw [←sq,er,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ha]
  have z : Nat.sqrt (b*e+1)=w := by rw [←ew,sq,Nat.sqrt_eq]
  simp only [forRoot,g,z] at q
  simp only [←sq,er,ew,not_le.mpr ab,ne_eq,not_true_eq_false,or_self,if_false] at q
  exact List.all_eq_true.mp (List.all_eq_true.mp q n (by simp;omega)) ε (by simpa using eps)

end QuadScan
namespace QuadScan
theorem impossible {a b c s t e r u w ε : ℤ} {n : ℕ}
    (ha : 0<a) (ab : a<b) (hb : b<2048) (he : 0<e) (hr : 0<r) (hw : 0<w)
    (er : r^2=a*b+1) (eu : u^2=a*e+1) (ew : w^2=b*e+1)
    (ec : c=a+b+e+2*a*b*e+2*r*u*w) (es : s=a*w+r*u) (et : t=b*u+r*w)
    (lo : 2≤u) (hi : u≤5)
    (mn : 4<n) (nm : n<8) (eps : ε=1 ∨ ε= -1)
    (est : (4*a*c+1)^(n-4)*a^4<b^4)
    (dv : c ∣ ((n:ℤ)^2*a-16*b)*ε+n*s-4*t ∨
       c ∣ 2*ε*((n:ℤ)^2*a-16*b)+(n+4)*(a-b)+((n:ℤ)-4)*e) : False := by
  lift a to ℕ using ha.le
  lift b to ℕ using (ha.trans ab).le
  lift r to ℕ using hr.le
  lift e to ℕ using he.le
  lift u to ℕ using (by omega)
  lift w to ℕ using hw.le
  have v := checked (r:=r) (w:=w) (u:=u) (a:=a) (b:=b) (e:=e)
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast er)
    (by exact_mod_cast eu) (by exact_mod_cast ew) (by omega) (by omega) mn nm eps
  unfold finalCheck at v
  split at v
  · rename_i h
    zify at h
    rw [ec] at est
    exact est.not_ge h
  have p := of_decide_eq_true v
  push_cast at p
  rw [ec,es,et] at dv
  exact p dv

end QuadScan

namespace QuadMiddle

theorem finiteCase {a b c s t e r ε : ℤ} {n : ℕ}
    (ha : 0<a) (ab : a<b) (_cg : a+b<c) (he : 0<e) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (ep : e=a+b-c+2*r*(r*c-s*t)) (eq : c*e+1=(r*c-s*t)^2) (gap : 4*a*b*e<c)
    (low : c≤128*b) (mn : 4<n) (nm : n<8) (eps : ε=1 ∨ ε= -1)
    (est : (4*a*c+1)^(n-4)*a^4<b^4)
    (dv : c ∣ ((n:ℤ)^2*a-16*b)*ε+n*s-4*t ∨
       c ∣ 2*ε*((n:ℤ)^2*a-16*b)+(n+4)*(a-b)+((n:ℤ)-4)*e) : False := by
  let u := r*s-a*t
  let w := r*t-b*s
  have hb := ha.trans ab
  have l : b+e<c := by
    have ub := mul_le_mul_of_nonneg_right (show 1≤a by omega) (mul_pos hb he).le
    nlinarith only [ub,gap,mul_le_mul_of_nonneg_left (show 1≤e by omega) hb.le,
      mul_le_mul_of_nonneg_right (show 1≤b by omega) he.le,mul_pos hb he]
  have ut : 2*u*t=c+b-a-e := by
    unfold u
    linear_combination ep+2*c*er-2*a*et
  have ws : 2*w*s=c+a-b-e := by
    unfold w
    linear_combination ep+2*c*er-2*b*es
  have up : 0<u := by
    by_contra! h
    nlinarith only [ut,l,ab,hb,mul_nonpos_of_nonpos_of_nonneg h ht.le]
  have wp : 0<w := by
    by_contra! h
    nlinarith only [ws,l,ha,mul_nonpos_of_nonpos_of_nonneg h hs.le]
  have eu : u^2=a*e+1 := by
    unfold u
    linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er - a*ep
  have ew : w^2=b*e+1 := by
    unfold w
    linear_combination t^2*er + (a*b+1)*et + b^2*es - 2*b*c*er - b*ep
  have st : s=a*w+r*u := by unfold u w;linear_combination -s*er
  have tt : t=b*u+r*w := by unfold u w;linear_combination -t*er
  have cc : c=a+b+e+2*a*b*e+2*r*u*w := by
    apply mul_left_cancel₀ ha.ne'
    rw [st] at es
    linear_combination -es+a^2*ew+u^2*er+(a*b+1)*eu
  have cap := QuadSmall.upper ha hb he er eq.symm ep
  obtain ⟨bf,lo,hi⟩:=clip ha he hb hs up es et eu gap cap low
    (by omega : 5≤(n:ℤ)) (by omega) eps ut dv
  exact QuadScan.impossible ha ab bf he hr wp er eu ew cc st tt lo hi mn nm eps est dv

end QuadMiddle

namespace QuadSize

theorem transfer {a b c q e r ε m n : ℤ}
    (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*q)+n*(r+a*q)-m*(r+b*q)) :
    c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e := by
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-(n-m)-2*e*(ε*(n^2*a-m^2*b)+n*a-m*b),?_⟩
  linear_combination 2*q*hk+2*(ε*(n^2*a-m^2*b)+n*a-m*b)*eq+(n-m)*ep

end QuadSize

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a b c r s t v U V n ha ab cg hr hs ht er es et irr mn nm grow ratio dv seed
  obtain ⟨e,u,w,he,hu,hw,eu,ew,ep,eq,gap⟩ :=
    (QuadSize.triple ha ab cg hr hs ht er es et).resolve_left irr
  obtain ⟨ε,eps,h⟩ := seed
  rcases h with ⟨z,x,y,l⟩|⟨z,x,y⟩
  · rw [z,x,y] at dv
    exact QuadMiddle.finiteCase ha ab cg he hr hs ht er es et ep eq gap (by omega)
      mn nm eps grow (.inl dv)
  rw [z,x,y] at dv
  have d := QuadSize.transfer (m:=4) (n:=(n:ℤ)) ep eq (by norm_num;exact dv)
  rcases le_or_gt c (128*b) with l|l
  · exact QuadMiddle.finiteCase ha ab cg he hr hs ht er es et ep eq gap l
      mn nm eps grow (.inr (by norm_num at d ⊢;exact d))
  exact QuadFour.large ha ab cg he hr hu hw eu ew er gap mn nm ratio grow l eps d
