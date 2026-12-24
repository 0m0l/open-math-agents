import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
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

theorem transfer {a b c q e r ε m n : ℤ}
    (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*q)+n*(r+a*q)-m*(r+b*q)) :
    c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e := by
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-(n-m)-2*e*(ε*(n^2*a-m^2*b)+n*a-m*b),?_⟩
  linear_combination 2*q*hk+2*(ε*(n^2*a-m^2*b)+n*a-m*b)*eq+(n-m)*ep

end QuadSize
namespace QuadEight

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

theorem smallFactor {b c D m j E : ℤ}
    (hm : 3≤ m) (hb : 0<b) (bc : b<c) (hd : 1<D) (dc : D*b≤c)
    (jn : j≠0) (jj : |j|≤3*m^2) (ee : |E|≤24*m^4)
    (norm : |b^2-2*D*b*c+c^2|≤16*m^2*c)
    (dv : c ∣ j*b+E) : b≤640*m^6 := by
  have hc := hb.trans bc
  have hp : 0 < m := by omega
  by_cases alt : b≤24*m^4
  · nlinarith only [alt,pow_le_pow_right₀ (show 1≤ m by omega)
      (show (4:ℕ)≤6 by decide),show 0≤ m^4 by positivity]
  obtain ⟨k,ek⟩:=dv
  have p : 1≤|k^2-2*D*k*j+j^2| := by
    have := abs_pos.mpr (nonsplit hd j k jn)
    omega
  have jb : |j*b| ≤ 3*m^2*b := by rw [abs_mul,abs_of_pos hb];gcongr
  have kc : |k| * c≤4*m^2*b := by
    rw [←abs_of_pos hc,←abs_mul,mul_comm k c,←ek]
    nlinarith only [abs_add_le (j*b) E,jb,show |E|≤b by omega,
      mul_le_mul_of_nonneg_right (show 1≤ m^2 by nlinarith only [hm]) hb.le]
  have dk : D* |k|≤4*m^2 := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [kc,mul_le_mul_of_nonneg_left dc (abs_nonneg k)]
  have sk : |k|≤4*m^2 := by
    linarith only [dk,mul_le_mul_of_nonneg_right hd.le (abs_nonneg k)]
  have ub : |2*D*k*b|≤8*m^2*b := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_pos (by omega : 0<D),
      abs_of_pos (by decide : (0:ℤ)<2)]
    linarith only [mul_le_mul_of_nonneg_right dk hb.le]
  have val : |k*c+j*b-2*D*k*b|≤15*m^2*b := by
    have q := abs_add_le (k*c) (j*b)
    rw [abs_mul k,abs_of_pos hc] at q
    linarith only [q,kc,jb,ub,abs_sub (k*c+j*b) (2*D*k*b)]
  have ln : |k^2*(b^2-2*D*b*c+c^2)|≤256*m^6*b := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |k|^2*(16*m^2*c) := by gcongr
      _ = 16*m^2* |k| * (|k| * c) := by ring
      _ ≤ 16*m^2*(4*m^2)*(4*m^2*b) := by gcongr
      _ = _ := by ring
  have eq : (k^2-2*D*k*j+j^2)*b^2 =
      k^2*(b^2-2*D*b*c+c^2)-E*(k*c+j*b-2*D*k*b) := by
    linear_combination (k*c+j*b-2*D*k*b)*ek
  have v : b^2≤640*m^6*b := by
    calc
      b^2 ≤ |k^2-2*D*k*j+j^2| * b^2 := le_mul_of_one_le_left (sq_nonneg _) p
      _ = |(k^2-2*D*k*j+j^2)*b^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
      _ ≤ |k^2*(b^2-2*D*b*c+c^2)| + |E*(k*c+j*b-2*D*k*b)| := by
        rw [eq]
        exact abs_sub _ _
      _ ≤ 256*m^6*b+(24*m^4)*(15*m^2*b) := by rw [abs_mul E];gcongr
      _ ≤ _ := by nlinarith only [show 0≤ m^6*b by positivity]
  apply le_of_mul_le_mul_right _ hb
  linarith only [v]

end QuadEight
namespace QuadEight

set_option maxHeartbeats 620000 in
theorem otherSmall {a b c s t r e n m ε : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (ep : e=a+b-c+2*r*(r*c-s*t)) (gap : 4*a*b*e<c)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (low : c≤8*m^2*b)
    (eps : ε=1 ∨ ε= -1)
    (dv : c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e) :
    b≤640*m^6 ∧ c≤(4*m)^8 := by
  have hb := ha.trans ab
  have hc : 0<c := by omega
  have mp : 0 < m := by omega
  have np : 0<n := by omega
  have al : a*e<2*m^2 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    nlinarith only [gap,low]
  have add : a+e≤2*m^2 := by
    nlinarith only [al,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega)]
  have l : n+m< m^2 := by nlinarith only [hm,nm]
  have n2 : n^2≤4*m^2 := by nlinarith only [nm,np,mp]
  have e1 : 4*a*e+2≤6*a*e := by nlinarith only [mul_pos ha he]
  have d : 1<2*a*e+1 := by nlinarith only [mul_pos ha he]
  have dc : (2*a*e+1)*b≤c := by
    nlinarith only [gap,mul_le_mul_of_nonneg_right e1 hb.le,mul_pos (mul_pos ha he) hb]
  let u := r*s-a*t
  have ut : 2*u*t=c+b-a-e := by
    unfold u
    linear_combination ep+2*c*er-2*a*et
  have eu : u^2=a*e+1 := by
    unfold u
    linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er - a*ep
  have norm : |b^2-2*(2*a*e+1)*b*c+c^2|≤16*m^2*c := by
    have q : b^2-2*(2*a*e+1)*b*c+c^2=2*(a+e)*(c+b)-(a-e)^2+4 := by
      linear_combination -(2*u*t+c+b-a-e)*ut + 4*t^2*eu + 4*(a*e+1)*et
    have w := mul_le_mul add (show c+b≤2*c by omega) (by omega) (by positivity)
    have y : a+e≤c := by
      nlinarith only [add,gap,mul_le_mul_of_nonneg_right (show 1≤b by omega)
        (mul_pos ha he).le,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega),mul_pos ha he]
    rw [q,abs_le]
    constructor
    · nlinarith only [mul_le_mul add y (by omega) (by positivity),mul_pos ha he,
        show 0<(a+e)*(c+b) by positivity,show 0≤ m^2*c by positivity]
    nlinarith only [w,sq_nonneg (a-e),show 1≤ m^2*c by
      exact one_le_mul_of_one_le_of_one_le (by nlinarith) (by omega)]
  let j := -(2*m^2*ε+n+m)
  let E := 2*n^2*a*ε+(n+m)*a+(n-m)*e
  have jn : j≠0 := by
    unfold j
    rcases eps with h|h <;> rw [h] <;> simp only [mul_one,mul_neg] <;> omega
  have jj : |j|≤3*m^2 := by
    unfold j
    rw [abs_le]
    rcases eps with h|h <;> rw [h] <;> simp only [mul_one,mul_neg] <;> omega
  have ee : |E|≤24*m^4 := by
    unfold E
    rw [abs_le]
    have x := mul_le_mul n2 (show a≤2*m^2 by omega) ha.le (by positivity)
    have y := mul_le_mul l.le (show a≤2*m^2 by omega) ha.le (sq_nonneg m)
    have z := mul_le_mul (show n-m≤ m^2 by omega) (show e≤2*m^2 by omega) he.le (sq_nonneg m)
    have p := mul_pos (sub_pos.mpr mn) he
    have w := show 0<2*n^2*a by positivity
    have w' := show 0<(n+m)*a by positivity
    rcases eps with h|h <;> rw [h] <;> simp only [mul_one,mul_neg] <;> constructor <;>
      linarith only [x,y,z,p,w,w']
  have dv' : c ∣ j*b+E := by
    convert dv using 1
    unfold j E
    ring
  have sb := smallFactor hm hb (show b<c by omega) d dc jn jj ee norm dv'
  exact ⟨sb,by nlinarith only [low,mul_le_mul_of_nonneg_left sb (sq_nonneg m),
    show 0≤ m^8 by positivity]⟩

end QuadEight

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a b c r s t v U V n m ha ab cg hr hs ht er es et irr hm mn nm low dv seed
  obtain ⟨e,_,_,he,_,_,_,_,ep,eq,gap⟩ :=
    (QuadSize.triple ha ab cg hr hs ht er es et).resolve_left irr
  obtain ⟨ε,eps,ev,eu,ew⟩ := seed
  rw [ev,eu,ew] at dv
  have d := QuadSize.transfer (m:=(m:ℤ)) (n:=(n:ℤ)) ep eq dv
  exact QuadEight.otherSmall ha ab cg he er es et ep gap (by omega : 3≤(m:ℤ))
    (by omega : (m:ℤ)<n) (by omega) low eps d
