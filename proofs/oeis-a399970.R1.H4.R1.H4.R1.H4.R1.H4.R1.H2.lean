import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1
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

set_option maxHeartbeats 600000 in
private lemma arithmetic {a b c e h M H K L r : ℤ}
    (ha : 0<a) (ab : a<b) (_he : 0<e) (hh : 0<h)
    (p : 0<M) (t : 0<H) (kp : 0<K) (lp : 0<L)
    (kl : M*L≤K*H) (d : H*a<M*b)
    (er : r^2=a*b+1) (low : 4*a*b*e<c) (up : c<4*a*b*e+3*(a+b+e))
    (big : 4*a*b<e)
    (exactE : h*e=K*b-L*a)
    (dv : c∣(M*b-H*a)^2-h^2*r^2) :
    16*b<3*M^2*(2*h+K)+8*K*(M*H+h^2) := by
  have hb:=ha.trans ab
  let G:=h*M^2*c-4*a*K*((M*b-H*a)^2-h^2*r^2)
  have dvd : c∣G := dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right dv _)
  have gd : G=h*M^2*(c-4*a*b*e)+4*a*(M*a*b*(K*H-M*L)+K*H*a*(M*b-H*a)+K*h^2*r^2) := by
    unfold G
    linear_combination 4*a*b*M^2*exactE
  have pos : 0<G := by
    rw [gd]
    have l:=sub_pos.mpr low
    have x:=sub_pos.mpr d
    have j:=sub_nonneg.mpr kl
    positivity
  have lb : 16*a^2*b^2<G := by
    linarith only [Int.le_of_dvd pos dvd,low,mul_lt_mul_of_pos_left big (show 0<4*a*b by positivity)]
  have gt : G=h*M^2*(c-4*a*b*e)+8*a^2*K*M*H*b+4*a*K*h^2*r^2-
      4*a^2*(M^2*L*b+K*H^2*a) := by
    rw [gd]
    ring
  have f : h*(c-4*a*b*e)<3*(2*h+K)*b := by
    linarith only [mul_lt_mul_of_pos_left up hh,mul_lt_mul_of_pos_left ab hh,exactE,mul_pos lp ha]
  have small : r^2≤2*a*b := by linarith only [er,show 1≤a*b by exact mul_pos ha hb]
  apply lt_of_mul_lt_mul_left _ (show 0≤a^2*b by positivity)
  have first : h*M^2*(c-4*a*b*e)<a^2*b*(3*M^2*(2*h+K)) := by
    linarith only [mul_lt_mul_of_pos_left f (show 0<M^2 by positivity),
      mul_le_mul_of_nonneg_right (show 1≤a^2 by nlinarith) (show 0≤3*M^2*(2*h+K)*b by positivity)]
  linarith only [gt,lb,first,mul_le_mul_of_nonneg_left small (show 0≤4*a*K*h^2 by positivity),
    show 0<4*a^2*(M^2*L*b+K*H^2*a) by positivity]
private lemma lower {a b c q e r : ℤ} (ha : 0<a) (ab : a<b) (_cg : a+b<c)
    (er : r^2=a*b+1) (hr : 0<r) (hq : 0<q) (qc : q<c)
    (he : 0<e) (eq : q^2=c*e+1) (el : e=a+b-c+2*r*q) :
    4*(a*e)*b+a+b+e<c := by
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have l : e<c := by
    by_contra! h
    nlinarith only [eq,sq_lt_sq' (show -c<q by omega) qc,mul_le_mul_of_nonneg_left h hc.le]
  have u : r*e<q := by
    apply lt_of_mul_lt_mul_right _ hq.le
    nlinarith only [mul_lt_mul_of_pos_right (show r*q<c by linarith only [el,l,ha,hb]) he,eq]
  have w : (q-r*e)^2=(a*e+1)*(b*e+1) := by
    linear_combination eq + e*el + e^2*er
  have v : a*b*e<r*(q-r*e) := by
    have j : a*b*e^2<(q-r*e)^2 := by nlinarith only [w,mul_pos ha he,mul_pos hb he]
    by_contra! h
    have y : (r*(q-r*e))^2≤(a*b*e)^2 :=
      pow_le_pow_left₀ (mul_pos hr (sub_pos.mpr u)).le h 2
    rw [mul_pow,er] at y
    nlinarith only [j,y,mul_lt_mul_of_pos_left j (mul_pos ha hb),sq_nonneg (q-r*e)]
  nlinarith only [el,v,congrArg (fun w => e*w) er]

private lemma bounds {m n : ℤ} (hm : 3≤ m) (mn : m<n) (nm : n<2*m) :
    let M:=m^2+m
    let H:=n^2+n
    let h:=n-m
    let K:=2*M+h
    3*M^2*(2*h+K)+8*K*(M*H+h^2) ≤ 16*(28*m^6) := by
  intro M H h K
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have ph : 0<h := by unfold h;omega
  have u : 0<M := by unfold M;positivity
  have v : 0<H := by unfold H;positivity
  have w : 0<K := by unfold K;positivity
  have x : M≤2*m^2 := by unfold M;nlinarith only [hm]
  have y : H≤4*m^2 := by
    unfold H
    nlinarith only [mul_le_mul (show n+1≤2*m by omega) nm.le pn.le (by omega : 0≤2*m)]
  have l : h≤ m^2 := by unfold h;nlinarith only [hm,nm]
  have k : K≤5*m^2 := by unfold K;linarith only [l,x]
  have t : 2*h+K≤7*m^2 := by omega
  have a : M*H+h^2≤9*m^4 := by
    nlinarith only [mul_le_mul x y v.le (by positivity),pow_le_pow_left₀ ph.le l 2]
  nlinarith only [mul_le_mul (pow_le_pow_left₀ u.le x 2) t (by positivity) (by positivity),
    mul_le_mul k a (by positivity) (by positivity),show 0< m^6 by positivity]

set_option maxHeartbeats 600000 in
theorem polynomial {a b c e q r m n : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hr : 0<r) (hq : 0<q) (qc : q<c)
    (er : r^2=a*b+1) (ep : a+b-c+2*r*q=e) (eq : c*e+1=q^2) (big : 4*a*b<e)
    (hm : 3≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (ed : (n-m)*e=2*(b*m^2-a*n^2)+(n+m)*(b-a))
    (dv : c∣ (b*m^2-a*n^2+m*b-n*a)^2-(n-m)^2*r^2) : b<28*m^6 := by
  have hb:=ha.trans ab
  have he : 0<e := lt_trans (by positivity) big
  have low : 4*a*b*e<c := by
    linarith only [lower ha ab cg er hr hq qc he eq.symm ep.symm,ha,hb,he]
  have up:=upper ha hb he er eq.symm ep.symm
  let M:=m^2+m
  let H:=n^2+n
  let h:=n-m
  let K:=2*M+h
  let L:=2*H-h
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have ph : 0<h := by unfold h;omega
  have u : 0<M := by unfold M;positivity
  have v : 0<H := by unfold H;positivity
  have w : 0<K := by unfold K;positivity
  have l : 0<L := by unfold L H h;nlinarith only [pm,pn,sq_nonneg n]
  have z : M*L≤K*H := by unfold L K;linarith only [mul_pos ph v,mul_pos ph u]
  have diff : H*a<M*b := by
    apply lt_of_mul_lt_mul_left _ pm.le
    unfold H M
    have d : n^2*a< m^2*b := by
      apply lt_of_mul_lt_mul_left _ pm.le
      linarith only [ratio,mul_lt_mul_of_pos_left mn (show 0<a*n^2 by positivity)]
    linarith only [d,mul_lt_mul_of_pos_left d pm,mul_lt_mul_of_pos_left mn (show 0<a*n by positivity)]
  have e1 : h*e=K*b-L*a := by unfold K L M H h;linarith only [ed]
  have e2 : c∣(M*b-H*a)^2-h^2*r^2 := by
    rw [show M*b-H*a=b*m^2-a*n^2+m*b-n*a by unfold M H;ring]
    exact dv
  have d:=arithmetic ha ab he ph u v w l z diff er low up big e1 e2
  have f : 3*M^2*(2*h+K)+8*K*(M*H+h^2) ≤ 16*(28*m^6) := bounds hm mn nm
  linarith only [d,f]

end QuadSmall

namespace QuadSize

theorem transfer {a b c q e r ε m n : ℤ}
    (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*q)+n*(r+a*q)-m*(r+b*q)) :
    c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e := by
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-(n-m)-2*e*(ε*(n^2*a-m^2*b)+n*a-m*b),?_⟩
  linear_combination 2*q*hk+2*(ε*(n^2*a-m^2*b)+n*a-m*b)*eq+(n-m)*ep

theorem long {a b c e q r u v ε m n : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e) (hr : 0<r) (hq : 0<q) (qc : q<c)
    (hu : 0<u) (hv : 0<v) (eu : u^2=a*e+1) (ev : v^2=b*e+1)
    (er : r^2=a*b+1) (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2) (gap : 4*a*b*e<c)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (low : 8*m^2*b<c) (eps : ε=1 ∨ ε= -1)
    (dvd : c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e)
    (bounds : let F := (ε*(b*m^2-a*n^2)+m*b-n*a)^2-(n-m)^2*r^2
              c ∣ F ∧ c≤F ∧ F<4*b^2*m^4) :
    c ≤ (3*m)^16 ∧ b<28*m^6 := by
  obtain ⟨fd,fl,fu⟩ := bounds
  have hb := ha.trans ab
  have mp : 0 < m := by omega
  have bp : b<28*m^6 := by
    by_cases h : b< m
    · nlinarith only [h,hm,pow_le_pow_right₀ (show 1≤ m by omega) (show (1:ℕ)≤6 by decide)]
    obtain ⟨sg,ed,big⟩:=exactLarge ha ab cg he gap hm mn nm ratio (by omega) low eps dvd
    rw [sg,one_mul] at fd
    have gg := nextGap ha ab big hr hu hv er eu ev
    exact QuadSmall.polynomial ha ab cg hr hq qc er ep.symm eq gg hm mn nm ratio ed fd
  refine ⟨?_,bp⟩
  nlinarith only [fl,fu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le bp.le 2)
    (show 0≤ m^4 by positivity),show 0≤ m^16 by positivity]

end QuadSize

namespace QuadTwelve

private theorem nonsplit {D : ℤ} (hd : 1<D) (j k : ℤ) (hj : j≠0) :
    k^2-2*D*k*j+j^2 ≠ 0 := by
  intro eq
  have hk : k≠0 := by
    intro z
    rw [z] at eq
    nlinarith only [eq,sq_pos_of_ne_zero hj]
  rcases lt_trichotomy |k| |j| with l|e|g
  · exact nonsplit hd k j hk (by linear_combination eq)
  · have s : k^2=j^2 := by rw [←sq_abs k,←sq_abs j,e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h
    · rw [h] at eq
      nlinarith only [eq,mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hj)]
    rw [h] at eq
    nlinarith only [eq,mul_pos (show 0<D+1 by omega) (sq_pos_of_ne_zero hj)]
  let i := 2*D*j-k
  have p : k*i=j^2 := by unfold i; linear_combination -eq
  have h : |k| * |i|=|j|^2 := by rw [←abs_mul,p,abs_of_nonneg (sq_nonneg _),sq_abs]
  have lt : |i| < |j| := by
    by_contra! h'
    nlinarith only [h,mul_lt_mul_of_pos_right g (abs_pos.mpr hj),
      mul_le_mul_of_nonneg_left h' (abs_nonneg k)]
  have it : i≠0 := by
    intro z
    rw [z] at p
    nlinarith only [p,sq_pos_of_ne_zero hj]
  exact nonsplit hd i j it (by unfold i;linear_combination eq)
termination_by j.natAbs
decreasing_by
  all_goals
    apply Int.ofNat_lt.mp
    simp only [Int.natCast_natAbs]
    assumption


private lemma scale {m c s E : ℤ} (hm : 3≤ m) (hc : (3*m)^12<c)
    (sl : s^2≤2*m^2*c) (ee : |E|≤32*m^4+2*m*s) :
    144*m^4*|E|≤c ∧ 1440*m^8<c := by
  have pm : 0< m := by omega
  have pc : 0<c := lt_trans (by positivity) hc
  have low : 18432*m^8<c := by
    nlinarith only [hc,show 0< m^8 by positivity,
      pow_le_pow_right₀ (show 1≤ m by omega) (by decide : 8≤12)]
  have l : 1152*m^5*s<3*c := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left sl (show 0≤1152^2*m^10 by positivity),
      pow_le_pow_left₀ (by omega) h 2,mul_lt_mul_of_pos_right hc pc,show 0< m^12*c by positivity]
  constructor
  · linarith only [low,l,mul_le_mul_of_nonneg_left ee (show 0≤144*m^4 by positivity)]
  linarith only [low,show 0< m^8 by positivity]

set_option maxHeartbeats 600000 in
private lemma core {t c s u j E m : ℤ}
    (hm : 3≤ m) (ht : 0<t) (tc : t≤c) (sl : s^2≤2*m^2*c)
    (hd : 1<u) (up : u≤2*m) (jn : j≠0) (jj : |j|≤12*m^3)
    (ee : |E|≤32*m^4+2*m*s)
    (norm : |t^2-2*u*t*c+c^2|≤5*m^2*c)
    (dv : c ∣ j*t+E) : c ≤ (3*m)^12 := by
  by_contra! high
  have hc := ht.trans_le tc
  have pm : 0< m := by omega
  have pu : 0<u := by omega
  obtain ⟨le,small⟩:=scale hm high sl ee
  obtain ⟨k,ek⟩:=dv
  have p : 1≤|k^2-2*u*k*j+j^2| := by
    have := abs_pos.mpr (nonsplit hd j k jn)
    omega
  have b1 : |2*j*t| ≤ 24*m^3*c := by
    rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by decide : (0:ℤ)<2)]
    linarith only [mul_le_mul jj tc ht.le (by positivity)]
  have b2 : |2*u*j*c| ≤ 48*m^4*c := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos pu,
      abs_of_pos (by decide : (0:ℤ)<2)]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul up jj (abs_nonneg _) (by positivity)) hc.le]
  have bd : |2*j*t-2*u*j*c+E|≤72*m^4*c := by
    have a1 : 1≤ m^4 := one_le_pow₀ (by omega)
    have a2 : 3*m^3≤ m^4 := by linarith only [mul_le_mul_of_nonneg_right hm (show 0≤ m^3 by positivity)]
    linarith only [abs_add_le (2*j*t-2*u*j*c) E,abs_sub (2*j*t) (2*u*j*c),b1,b2,le,
      mul_le_mul_of_nonneg_right a1 (abs_nonneg E),abs_nonneg E,
      mul_le_mul_of_nonneg_right a1 hc.le,mul_le_mul_of_nonneg_right a2 hc.le,hc]
  have eq : (k^2-2*u*k*j+j^2)*c^2 =
      j^2*(t^2-2*u*t*c+c^2)+E*(2*j*t-2*u*j*c+E) := by
    linear_combination -(k*c+j*t+E-2*u*j*c)*ek
  have v : c^2≤(12*m^3)^2*(5*m^2*c)+|E| *(72*m^4*c) := by
    calc
      c^2 ≤ |k^2-2*u*k*j+j^2| * c^2 := le_mul_of_one_le_left (sq_nonneg _) p
      _ = |(k^2-2*u*k*j+j^2)*c^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
      _ ≤ |j^2*(t^2-2*u*t*c+c^2)| + |E*(2*j*t-2*u*j*c+E)| := by
        rw [eq]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul E,abs_pow]
        gcongr
  linarith only [v,mul_le_mul_of_nonneg_right le hc.le,mul_lt_mul_of_pos_right small hc]

end QuadTwelve
namespace QuadTwelve
set_option maxHeartbeats 800000 in
theorem small {a b c s t r e n m L : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e)
    (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (ep : e=a+b-c+2*r*(r*c-s*t)) (gap : 4*a*b*e<c)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (le : L=2*m^2)
    (low : c≤8*m^2*b)
    (seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
       (c ∣ (n^2*a-m^2*b)*ε+n*s-m*t ∨
        c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e)) :
    c≤(3*m)^12 := by
  have hb := ha.trans ab
  have hc : 0<c := by omega
  have al : a*e<L := by
    apply lt_of_mul_lt_mul_right _ hb.le
    nlinarith only [gap,low,congrArg (fun w => w*b) le]
  have aa : a<L := by nlinarith only [al,mul_le_mul_of_nonneg_left (show 1≤e by omega) ha.le]
  have el : e≤L := by nlinarith only [al,mul_le_mul_of_nonneg_right (show 1≤a by omega) he.le]
  have lp : 0<L := by omega
  have ec : e<c := by
    nlinarith only [gap,mul_le_mul_of_nonneg_right (show 1≤4*a*b by nlinarith only [mul_pos ha hb]) he.le]
  let u := r*s-a*t
  have ut : 2*u*t=c+b-a-e := by
    unfold u
    linear_combination ep+2*c*er-2*a*et
  have up : 0<u := by
    by_contra! h
    nlinarith only [ut,ec,ab,mul_nonpos_of_nonpos_of_nonneg h ht.le]
  have eu : u^2=a*e+1 := by
    unfold u
    linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er - a*ep
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have du : 1<u := by nlinarith only [eu,up,mul_pos ha he]
  have ul : u≤2*m := by nlinarith only [eu,al,le,up,pm]
  have tc : t≤c := by nlinarith only [et,hc,mul_lt_mul_of_pos_right (show b<c by omega) hc]
  have sl : s^2≤2*m^2*c := by
    nlinarith only [es,mul_le_mul_of_nonneg_right (show a+1≤2*m^2 by omega) hc.le,show 1≤c by omega]
  have norm : |t^2-2*u*t*c+c^2|≤5*m^2*c := by
    rw [show t^2-2*u*t*c+c^2=(a+e)*c+1 by linear_combination et-c*ut,abs_of_pos (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show a+e+1≤5*m^2 by omega) hc.le,show 1≤c by omega]
  have n2 : n^2≤4*m^2 := by nlinarith only [pn,nm]
  have x : n^2*a≤8*m^4 := by
    linarith only [mul_le_mul n2 (show a≤2*m^2 by omega) ha.le (show 0≤4*m^2 by positivity)]
  have y : m^2*(a+e)≤4*m^4 := by
    linarith only [mul_le_mul_of_nonneg_left (show a+e≤4*m^2 by omega) (sq_nonneg m)]
  have z : m*e≤2*m^4 := by
    linarith only [mul_le_mul (show m≤ m^2 by nlinarith only [hm]) (show e≤2*m^2 by omega) he.le (sq_nonneg m)]
  have xs : n*s≤2*m*s := mul_le_mul_of_nonneg_right nm.le hs.le
  have m3 : m≤ m^3 := by linarith only [mul_le_mul_of_nonneg_right (show 1≤ m^2 by nlinarith) pm.le]
  have zm : 0<n^2*a := by positivity
  have zz : 0< m^2*(a+e) := by positivity
  obtain ⟨ε,eps,dv|dv⟩:=seed
  · let j:= -(2*u*m^2*ε+m)
    let E:=ε*(n^2*a-m^2*(a+e))+n*s
    have d : m<2*u*m^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1≤u by omega) (sq_nonneg m),hm]
    have w : 2*u*m^2≤4*m^3 := by linarith only [mul_le_mul_of_nonneg_right ul (sq_nonneg m)]
    apply core hm ht tc sl du ul (j:=j) (E:=E) _ _ _ norm
    · obtain ⟨k,hk⟩:=dv
      refine ⟨k-ε*m^2,?_⟩
      unfold j E
      linear_combination hk-m^2*ε*ut
    · unfold j
      rcases eps with rfl|rfl <;> simp only [mul_one,mul_neg] <;> omega
    · unfold j
      rw [abs_le]
      rcases eps with rfl|rfl <;> simp only [mul_one,mul_neg] <;> omega
    unfold E
    rw [abs_le]
    rcases eps with rfl|rfl <;> constructor <;>
      linarith only [x,y,xs,zm,zz,show 0< m^4 by positivity,mul_pos pn hs]
  let J:=2*ε*m^2+n+m
  let j:= -2*u*J
  let E:=2*ε*(n^2*a-m^2*(a+e))-2*m*e
  have jd : J≠0 ∧ |J|≤3*m^2 := by
    unfold J
    rw [abs_le]
    have f : n+m≤ m^2 := by nlinarith only [hm,nm]
    rcases eps with rfl|rfl <;> norm_num <;> omega
  apply core hm ht tc sl du ul (j:=j) (E:=E) _ _ _ norm
  · obtain ⟨k,hk⟩:=dv
    refine ⟨k-J,?_⟩
    unfold j E J
    linear_combination hk-(2*ε*m^2+n+m)*ut
  · exact mul_ne_zero (by positivity) jd.1
  · unfold j
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos up]
    linarith only [mul_le_mul ul jd.2 (abs_nonneg _) (show 0≤2*m by omega)]
  unfold E
  rw [abs_le]
  rcases eps with rfl|rfl <;> constructor <;>
    linarith only [x,y,z,zm,zz,mul_pos pm he,mul_pos pm hs,show 0< m^4 by positivity]

end QuadTwelve


open QuadSize in
theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a b c r s t v U V n m ha ab cg hr hs ht er es et irr hm mn nm ratio dv seed
  obtain ⟨e,u,w,he,hu,hw,eu,ew,ep,eq,gap⟩ :=
    (triple ha ab cg hr hs ht er es et).resolve_left irr
  have hb := ha.trans ab
  have hc : 0<c := by omega
  have mi : 3 ≤ (m:ℤ) := by omega
  have mni : (m:ℤ)<n := by omega
  have nmi : (n:ℤ)<2*m := by omega
  constructor
  · intro low
    apply QuadTwelve.small ha ab cg he hs ht er es et ep gap mi mni nmi rfl low
    obtain ⟨ε,eps,h⟩ := seed
    refine ⟨ε,eps,?_⟩
    rcases h with ⟨z,x,y,_⟩ | ⟨z,x,y,_⟩
    · rw [z,x,y] at dv
      exact .inl dv
    rw [z,x,y] at dv
    exact .inr (transfer ep eq dv)
  intro low
  obtain ⟨ε,eps,h⟩ := seed
  rcases h with ⟨_,_,_,up⟩ | ⟨z,x,y,bounds⟩
  · nlinarith only [up,low,hc]
  have lt : 0<r*c-s*t := by
    have j : (r*c)^2-(s*t)^2=c^2-(a+b)*c-1 := by
      rw [mul_pow,mul_pow,er,es,et]
      ring
    by_contra! h
    nlinarith only [j,pow_le_pow_left₀ (mul_pos hr hc).le (show r*c ≤ s*t by omega) 2,
      mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) hc.le,show 1<c by omega]
  have top : r*c-s*t<c := by
    by_contra! h
    have ec : e<c := by
      nlinarith only [gap,mul_le_mul_of_nonneg_right (show 1≤4*a*b by nlinarith only [mul_pos ha hb]) he.le]
    nlinarith only [eq,pow_le_pow_left₀ hc.le h 2,
      mul_le_mul_of_nonneg_left (show e+1≤c by omega) hc.le,show 1<c by omega]
  rw [z,x,y] at dv
  exact QuadSize.long ha ab cg he hr lt top hu hw eu ew er ep eq gap mi mni nmi
    ratio low eps (transfer ep eq dv) bounds
