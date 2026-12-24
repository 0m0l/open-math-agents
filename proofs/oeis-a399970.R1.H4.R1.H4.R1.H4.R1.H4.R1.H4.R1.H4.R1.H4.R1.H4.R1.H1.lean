import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadSeven

private lemma walk {a c q r v : ℤ} (ha : 0<a) (hc : 0<c) (hr : 0<r) (rq : r<q)
    (qc : q<c) (sg : v=q ∨ v= -q)
    {P : ℕ → ℤ} (p : P 0=v) (j : P 1=(2*a*c+1)*v+2*c*(r+a*q))
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (m : ℕ) :
    (4*a*c)^m*q≤P (m+1) ∧ P (m+1)≤(7*a*c)^(m+1)*q := by
  have pq:=hr.trans rq
  have ac : 1≤a*c := mul_pos ha hc
  have z : ∀ i, q≤P (i+1) ∧ P i≤P (i+1) := by
    intro i
    induction i with
    | zero =>
      rw [p,j]
      rcases sg with h|h <;> rw [h] <;> constructor <;>
        linarith only [mul_pos (mul_pos ha hc) pq,mul_le_mul_of_nonneg_left (show 1≤r by omega) hc.le,qc,pq]
    | succ i ih =>
      rw [f]
      have h:=mul_le_mul ac ih.1 pq.le (by positivity)
      constructor <;> linarith only [ih.1,ih.2,h,pq]
  induction m with
  | zero =>
    simp only [pow_zero,one_mul,zero_add,pow_one]
    refine ⟨(z 0).1,?_⟩
    rw [j]
    rcases sg with h|h <;> rw [h] <;> linarith only [pq,mul_lt_mul_of_pos_left rq hc,
          mul_le_mul_of_nonneg_right ac pq.le,
          mul_le_mul_of_nonneg_right (show 1≤a by omega) (mul_pos hc pq).le]
  | succ i ih =>
    have u:=mul_le_mul ac (z i).1 pq.le (by positivity)
    rw [f,pow_succ _ (i+1),pow_succ _ i]
    constructor
    · linarith only [(z i).1,(z i).2,pq,mul_le_mul_of_nonneg_left ih.1 (show 0≤4*a*c by positivity)]
    linarith only [u,pq,(z i).1,mul_le_mul_of_nonneg_right ac (pq.le.trans (z i).1),mul_le_mul_of_nonneg_left ih.2 (show 0≤7*a*c by positivity),
      show -q≤P i by cases i with
      | zero => rw [p]; rcases sg with h|h <;> omega
      | succ i => linarith only [(z i).1,pq]]

private lemma width {a b c q r v : ℤ} {m n : ℕ}
    (ha : 0<a) (ab : a<b) (bc : b<c) (hr : 0<r) (rq : r<q) (qc : q<c)
    (sg : v=q ∨ v= -q) (hm : 21≤ m) (mn : m<n)
    (au : a≤2*(m:ℤ)^2) (bu : 1000000*(m:ℤ)^5<b) (cu : c≤8*(m:ℤ)^2*b)
    {P Q : ℕ → ℤ} (p : P 0=v) (j : P 1=(2*a*c+1)*v+2*c*(r+a*q))
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=v) (j' : Q 1=(2*b*c+1)*v+2*c*(r+b*q))
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i) (hit : P n=Q m) :
    (m:ℤ)≤10*((n:ℤ)-m) := by
  have hb:=ha.trans ab
  have hc:=hb.trans bc
  have pq:=hr.trans rq
  have mp : 0<(m:ℤ) := by omega
  have h : (4*b*c)^(m-1) ≤ (7*a*c)^n := by
    apply le_of_mul_le_mul_right _ pq
    have u:=(walk hb hc hr rq qc sg p' j' g (m-1)).1
    have w:=(walk ha hc hr rq qc sg p j f (n-1)).2
    rw [Nat.sub_add_cancel (by omega : 1≤ m)] at u
    rw [Nat.sub_add_cancel (by omega : 1≤n)] at w
    exact u.trans (hit ▸ w)
  have x : b^(m-1)<(2*a)^(m-1)*(7*a*c)^(n-(m-1)) := by
    rw [show n=m-1+(n-(m-1)) by omega,pow_add] at h
    apply lt_of_mul_lt_mul_left _ (show 0≤(4*c)^(m-1) by positivity)
    have y : (7*a*c)^(m-1)<(4*c)^(m-1)*(2*a)^(m-1) := by
      rw [←mul_pow]
      exact pow_lt_pow_left₀ (by linarith only [mul_pos ha hc]) (by positivity) (by omega)
    rw [show 4*b*c=4*c*b by ring,mul_pow] at h
    rw [←mul_assoc]
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right y (by positivity))
  have block : (2*a)^5*(7*a*c)≤b^5 := by
    have y:=mul_le_mul (pow_le_pow_left₀ ha.le au 6) cu hc.le (by positivity)
    linarith only [y,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bu.le 4) hb.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
        (show (14:ℕ)≤20 by decide)) hb.le,show 0<(m:ℤ)^14*b by positivity]
  by_contra! hh
  have ba : 2*a≤b := by
    linarith only [bu,au,pow_le_pow_right₀ (show 1≤(m:ℤ) by omega)
      (show (2:ℕ)≤5 by decide),sq_nonneg (m:ℤ)]
  let d:=n-(m-1)
  have dn : 5*d≤ m-1 := by unfold d;omega
  obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le dn
  have z:=mul_le_mul (pow_le_pow_left₀ (by positivity) block d)
    (pow_le_pow_left₀ (by positivity) ba l) (by positivity) (by positivity)
  rw [mul_pow] at z
  change b^(m-1)<(2*a)^(m-1)*(7*a*c)^d at x
  rw [hl,pow_add,pow_add,pow_mul,pow_mul] at x
  linarith only [z,x]

private lemma swap {A B T b c g : ℤ}
    (norm : b^2-A*b*c+c^2=2*B*(b+c)-B^2+T)
    (eg : g=A*b+2*B-c) :
    g*c=(b-B)^2-T ∧ b^2-A*b*g+g^2=2*B*(b+g)-B^2+T := by
  constructor
  · linear_combination -norm+c*eg
  linear_combination norm + (g-c)*eg

set_option maxHeartbeats 600000 in
private lemma align {b c A B T m j E k g : ℤ}
    (hm : 21≤ m) (hb : 1000000*m^5<b) (bc : b<c)
    (B0 : 0<B) (Bu : B≤3*m^2) (T0 : 0≤T) (Tu : T≤16*m^2)
    (Al : 100*m+2≤A) (cl : (A-2)*b≤c)
    (jp : 0<j) (ju : j≤3*m^2) (el : -24*m^4≤E) (eu : E≤24*m^4)
    (ek : k*c=j*b-E) (eg : g=A*b+2*B-c) (pg : g*c=(b-B)^2-T) :
    j=k*A ∧ 0<k ∧ 0<g ∧ (A-2)*g≤b ∧ k*g=E+2*k*B := by
  have pm : 0< m := by omega
  have pb : 0<b := by linarith only [hb,show 0< m^5 by positivity]
  have pc:=pb.trans bc
  have m2:=pow_le_pow_right₀ (show 1≤ m by omega) (show (2:ℕ)≤5 by decide)
  have m3:=pow_le_pow_right₀ (show 1≤ m by omega) (show (3:ℕ)≤5 by decide)
  have m4:=pow_le_pow_right₀ (show 1≤ m by omega) (show (4:ℕ)≤5 by decide)
  have b1 : B+T+1<b := by linarith only [Bu,Tu,m2,hb,show 1≤ m^2 by nlinarith only [hm]]
  have gp : 0<g := by
    apply pos_of_mul_pos_left (show 0<g*c by nlinarith only [pg,b1,T0]) pc.le
  have gb : (A-2)*g≤b := by
    apply le_of_mul_le_mul_right _ pb
    nlinarith only [pg,T0,mul_le_mul_of_nonneg_left cl gp.le,
      mul_lt_mul_of_pos_left (show B<2*b by omega) B0]
  have kp : 0<k := by
    apply pos_of_mul_pos_left _ pc.le
    linarith only [ek,eu,hb,m4,show 0< m^5 by positivity,
      mul_le_mul_of_nonneg_right (show 1≤j by omega) pb.le]
  have ku : k≤ m := by
    apply le_of_mul_le_mul_right _ (show 0<100*m*b by positivity)
    linarith only [mul_le_mul_of_nonneg_left cl kp.le,ek,el,hb,m4,
      mul_le_mul_of_nonneg_right ju pb.le,mul_le_mul_of_nonneg_right Al (mul_pos kp pb).le,
      mul_le_mul_of_nonneg_right (show 1≤ m^2 by nlinarith only [hm]) pb.le,pb]
  have u : 100*k*g≤b := by linarith only [gb,mul_le_mul_of_nonneg_right Al gp.le,
      mul_le_mul_of_nonneg_right ku gp.le]
  have w:=mul_le_mul ku Bu B0.le pm.le
  have z : (j-k*A)*b=E+2*k*B-k*g := by linear_combination -ek+k*eg
  have eq : j=k*A := by
    rcases lt_trichotomy j (k*A) with h|h|h
    · linarith only [z,mul_le_mul_of_nonneg_right (show j+1≤k*A by omega) pb.le,
        el,m4,u,hb,mul_pos kp B0,pb]
    · exact h
    linarith only [z,mul_le_mul_of_nonneg_right (show k*A+1≤j by omega) pb.le,
        eu,m4,w,m3,hb,mul_pos kp gp,pb]
  refine ⟨eq,kp,gp,gb,?_⟩
  rw [eq,sub_self,zero_mul] at z
  linarith only [z]

set_option maxHeartbeats 600000 in
private lemma squeeze {a b g A B T m : ℤ}
    (hm : 21≤ m) (ha : 1000*m<a)
    (bl : a≤B) (bu : 100*B≤101*a) (T0 : 0≤T) (Tu : T≤16*m^2)
    (ea : 4*a+2≤A) (gp : 0<g) (gb : (A-2)*g≤b)
    (gl : 11*A*a≤10*g) (gu : 2*g≤9*A*a)
    (norm : g^2-A*g*b+b^2=2*B*(g+b)-B^2+T) : False := by
  let x:=A*g+2*B-b
  let y:=A*x+2*B-g
  obtain ⟨px,n1⟩:=swap norm (show x=A*g+2*B-b by rfl)
  have n2 : x^2-A*x*g+g^2=2*B*(x+g)-B^2+T := by linear_combination n1
  have py:=(swap n2 (show y=A*x+2*B-g by rfl)).1
  have ap : 0<a := by omega
  have ag:=mul_le_mul_of_nonneg_right ea ap.le
  have gt : T<g := by
    nlinarith only [Tu,gl,ag,ap,pow_le_pow_left₀ (by omega : 0≤1000*m) ha.le 2]
  have yh : 0≤y := by
    by_contra! h
    linarith only [py,sq_nonneg (x-B),gt,mul_le_mul_of_nonneg_right (show y≤ -1 by omega) gp.le]
  have xh : 20*B+100*m<20*x := by
    have q : 21*a<20*x := by
      apply lt_of_mul_lt_mul_left _ (show 0≤A by omega)
      unfold y at yh
      linarith only [yh,gl,bu,mul_le_mul_of_nonneg_right (show 100≤A by omega) ap.le,ap]
    omega
  have xp : 0<x := by omega
  have low : (A-2)*x≤g := by
    apply le_of_mul_le_mul_right _ gp
    have l : B<g := by linarith only [bu,gl,mul_le_mul_of_nonneg_right (show 100≤A by omega) ap.le,ap]
    linarith only [px,mul_le_mul_of_nonneg_right gb xp.le,T0,
      mul_lt_mul_of_pos_right l (show 0<B by omega),mul_pos (show 0<B by omega) gp]
  have hi : x≤5*a := by
    apply le_of_mul_le_mul_left _ (show 0<A-2 by omega)
    linarith only [low,gu,mul_le_mul_of_nonneg_right (show 20≤A by omega) ap.le]
  have yp : 1≤y := by
    have h : 0<y*g := by
      nlinarith only [py,Tu,pow_le_pow_left₀ (show 0≤5*m by omega)
        (show 5*m≤x-B by omega) 2,show 0< m^2 by nlinarith only [hm]]
    exact pos_of_mul_pos_left h gp.le
  have xl : (x-B)^2<4*a*x := by
    nlinarith only [mul_le_mul_of_nonneg_right (show x-B≤4*a by omega) (show 0≤x-B by omega),
      mul_pos ap (show 0<B by omega)]
  linarith only [py,mul_le_mul_of_nonneg_right yp gp.le,xl,T0,low,
    mul_le_mul_of_nonneg_right ea xp.le]

set_option maxHeartbeats 850000 in
private lemma high {a b c e m n A B T j E k g ε : ℤ}
    (hm : 21≤ m) (mn : m<n) (nm : n<2*m) (wh : m≤10*(n-m))
    (ha : 0<a) (he : 0<e) (ae : a*e≤2*m^2) (hb : 1000000*m^5<b) (bc : b<c)
    (eb : B=a+e) (ea : A=4*a*e+2) (T0 : 0≤T) (Tu : T≤16*m^2)
    (Al : 100*m+2≤A) (cl : (A-2)*b≤c)
    (eps : ε=1 ∨ ε= -1) (ej : j=2*m^2+ε*(n+m))
    (ee : E=j*a+(n-m)*(2*(n+m)*a+ε*e))
    (ek : k*c=j*b-E) (eg : g=A*b+2*B-c)
    (norm : b^2-A*b*c+c^2=2*B*(b+c)-B^2+T) : False := by
  have pm : 0< m := by omega
  have pb : 0<b := by linarith only [hb,show 0< m^5 by positivity]
  have bp : 0<B := by omega
  have Bu : B≤3*m^2 := by
    nlinarith only [ae,eb,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega),hm]
  have ju : j≤3*m^2 := by rcases eps with h|h <;> rw [h] at ej <;> nlinarith only [ej,hm,nm,mn]
  have jl : 24*m^2≤13*j := by
    rcases eps with h|h <;> rw [h] at ej <;> nlinarith only [ej,hm,nm,mn]
  have jp : 0<j := by nlinarith only [jl,hm]
  have em : -m*e≤(n-m)*(ε*e) ∧ (n-m)*(ε*e)≤ m*e := by
    rcases eps with h|h <;> rw [h] <;> constructor <;> linarith only
      [mul_lt_mul_of_pos_right nm he,mul_lt_mul_of_pos_right mn he,mul_pos pm he]
  have eu : E≤9*m^2*a+m*e := by
    linarith only [ee,em.2,mul_le_mul_of_nonneg_right ju ha.le,
      mul_le_mul_of_nonneg_right (show (n-m)*(n+m)≤3*m^2 by nlinarith only [nm,hm,mn]) ha.le]
  have el : -24*m^4≤E := by
    linarith only [ee,em.1,mul_pos jp ha,mul_pos (sub_pos.mpr mn) (show 0<(n+m)*a by exact mul_pos (by omega) ha),
      mul_le_mul_of_nonneg_left (show e≤3*m^2 by omega) pm.le,
      pow_le_pow_right₀ (show 1≤ m by omega) (show (3:ℕ)≤4 by decide),show 0< m^4 by positivity]
  have eu' : E≤24*m^4 := by
    linarith only [eu,mul_le_mul_of_nonneg_left (show e≤3*m^2 by omega) pm.le,
      mul_le_mul_of_nonneg_left (show a≤2*m^2 by nlinarith only [ae,mul_le_mul_of_nonneg_left (show 1≤e by omega) ha.le]) (sq_nonneg m),
      pow_le_pow_right₀ (show 1≤ m by omega) (show (3:ℕ)≤4 by decide),show 0< m^4 by positivity]
  obtain ⟨pg,n1⟩:=swap norm eg
  obtain ⟨ja,kp,gp,gb,ke⟩:=align hm hb bc bp Bu T0 Tu Al cl jp ju el eu' ek eg pg
  have big : 1000*m<a := by
    by_contra! h
    have gg : g≤10000*m^3 := by
      have u : g-2*B≤10000*m^3-6*m^2 := by
        by_cases w : g≤2*B
        · nlinarith only [w,mul_le_mul_of_nonneg_right (show 1≤ m by omega) (sq_nonneg m),sq_nonneg m]
        linarith only [ke,mul_le_mul_of_nonneg_right (show 1≤k by omega) (show 0≤g-2*B by omega),eu,
          mul_le_mul_of_nonneg_left h (sq_nonneg m),mul_le_mul_of_nonneg_left (show e≤3*m^2 by omega) pm.le,
          mul_le_mul_of_nonneg_right (show 1≤ m by omega) (sq_nonneg m),sq_nonneg m]
      omega
    have w : b≤A*g+2*B := by
      by_contra! z
      have d : b≤T := by
        linarith only [n1,sq_nonneg (g-B),mul_le_mul_of_nonneg_right (show A*g+2*B+1≤b by omega) pb.le]
      linarith only [d,Tu,hb,pow_le_pow_right₀ (show 1≤ m by omega) (show (2:ℕ)≤5 by decide),sq_nonneg m]
    have au : A≤9*m^2 := by nlinarith only [ae,ea,hm]
    linarith only [w,hb,mul_le_mul au gg gp.le (by positivity),Bu,
      pow_le_pow_right₀ (show 1≤ m by omega) (show (2:ℕ)≤5 by decide),sq_nonneg m]
  have es : e≤ m := by
    by_contra! h
    linarith only [ae,mul_lt_mul_of_pos_right big he,mul_lt_mul_of_pos_left h pm,sq_nonneg m]
  have l : 11*A*a≤10*g := by
    apply le_of_mul_le_mul_left _ kp
    have w : 3*m*a≤2*(n+m)*a+ε*e := by
      rcases eps with h|h <;> rw [h] <;> linarith only [mul_lt_mul_of_pos_right mn ha,
        mul_le_mul_of_nonneg_right (show 1≤ m by omega) ha.le,show e<a by omega,he,ha]
    linarith only [ke,ee,congrArg (fun z=>z*a) ja,mul_pos kp bp,
      mul_le_mul_of_nonneg_left w (show 0≤n-m by omega),
      mul_le_mul_of_nonneg_right wh (mul_pos pm ha).le,mul_le_mul_of_nonneg_right ju ha.le]
  have u : 2*g≤9*A*a := by
    apply le_of_mul_le_mul_left _ kp
    have w : E≤j*a+6*m^2*a := by
      have h : (n-m)*(2*(n+m)*a+ε*e)≤ m*(6*m*a) := by
        refine le_trans (b:=(n-m)*(6*m*a)) ?_ (mul_le_mul_of_nonneg_right (by omega) (by positivity))
        apply mul_le_mul_of_nonneg_left _ (show 0≤n-m by omega)
        rcases eps with h|h <;> rw [h] <;> linarith only
          [mul_le_mul_of_nonneg_right (show n+1≤2*m by omega) ha.le,show e<a by omega,he,ha]
      linarith only [ee,h]
    have z : 16*k*B≤j*a := by
      rw [ja]
      linarith only [mul_le_mul_of_nonneg_right (show 100≤A by omega) (mul_pos kp ha).le,
        mul_le_mul_of_nonneg_left (show B≤2*a by omega) kp.le,mul_pos kp ha]
    linarith only [ke,w,z,mul_le_mul_of_nonneg_right jl ha.le,congrArg (fun z=>z*a) ja,mul_pos jp ha]
  exact squeeze (B:=B) hm big (by omega) (by omega) T0 Tu
    (by linarith only [ea,mul_le_mul_of_nonneg_left (show 1≤e by omega) ha.le])
    gp gb l u (by linear_combination n1)
end QuadSeven
/- Nonsplitting and the quadratic bound adapted from Codex 4e1cd5b1, QuadEight. -/
namespace QuadSeven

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
    (jn : j≠0) (jj : |j|≤3*m^2) (ee : |E|≤300*m^3)
    (norm : |b^2-2*D*b*c+c^2|≤256*m*c)
    (dv : c ∣ j*b+E) : b≤1000000*m^5 := by
  have hc := hb.trans bc
  have hp : 0 < m := by omega
  by_cases alt : b≤300*m^3
  · nlinarith only [alt,pow_le_pow_right₀ (show 1≤ m by omega)
      (show (3:ℕ)≤5 by decide),show 0≤ m^3 by positivity]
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
  have ln : |k^2*(b^2-2*D*b*c+c^2)|≤4096*m^5*b := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |k|^2*(256*m*c) := by gcongr
      _ = 256*m* |k| * (|k| * c) := by ring
      _ ≤ 256*m*(4*m^2)*(4*m^2*b) := by gcongr
      _ = _ := by ring
  have eq : (k^2-2*D*k*j+j^2)*b^2 =
      k^2*(b^2-2*D*b*c+c^2)-E*(k*c+j*b-2*D*k*b) := by
    linear_combination (k*c+j*b-2*D*k*b)*ek
  have v : b^2≤1000000*m^5*b := by
    calc
      b^2 ≤ |k^2-2*D*k*j+j^2| * b^2 := le_mul_of_one_le_left (sq_nonneg _) p
      _ = |(k^2-2*D*k*j+j^2)*b^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
      _ ≤ |k^2*(b^2-2*D*b*c+c^2)| + |E*(k*c+j*b-2*D*k*b)| := by
        rw [eq]
        exact abs_sub _ _
      _ ≤ 4096*m^5*b+(300*m^3)*(15*m^2*b) := by rw [abs_mul E];gcongr
      _ ≤ _ := by nlinarith only [show 0≤ m^5*b by positivity]
  apply le_of_mul_le_mul_right _ hb
  linarith only [v]

set_option maxHeartbeats 600000 in
private theorem small {a b c e n m ε : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (he : 0<e)
    (gap : 4*a*b*e<c)
    (hm : 21 ≤ m) (mn : m<n) (nm : n<2*m) (low : c≤8*m^2*b)
    (eps : ε=1 ∨ ε= -1) (wh : m≤10*(n-m))
    (dv : c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e)
    (norm : b^2-(4*a*e+2)*b*c+c^2=2*(a+e)*(b+c)-(a+e)^2+4*(a*e+1))
    (hb : 1000000*m^5<b) : False := by
  let j:=2*m^2+ε*(n+m)
  let E:=j*a+(n-m)*(2*(n+m)*a+ε*e)
  have dv' : c ∣ j*b+(-E) := by
    obtain ⟨k,ek⟩:=dv
    refine ⟨-ε*k,?_⟩
    unfold E j
    rcases eps with h|h <;> rw [h] at ek ⊢
    · linear_combination -ek
    linear_combination ek
  have pm : 0< m := by omega
  have pb:=ha.trans ab
  have pc : 0<c := by omega
  have ae : a*e≤2*m^2 := by
    apply le_of_mul_le_mul_right _ pb
    linarith only [gap,low]
  by_cases al : 100*m+2≤4*a*e+2
  · obtain ⟨k,ek⟩:=dv'
    exact high hm mn nm wh ha he ae hb (by omega) rfl rfl
      (show 0≤4*(a*e+1) by positivity) (by nlinarith only [ae,hm]) al
      (by linarith only [gap]) eps (show j=_ by rfl) (show E=_ by rfl)
      (k:=k) (by linarith only [ek]) rfl norm
  have B : a+e≤26*m := by
    nlinarith only [al,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega),hm]
  have dc : (2*a*e+1)*b≤c := by
    linarith only [gap,mul_le_mul_of_nonneg_right (show 1≤a*e by exact mul_pos ha he) pb.le,pb]
  have val : |b^2-2*(2*a*e+1)*b*c+c^2|≤256*m*c := by
    rw [show 2*(2*a*e+1)=4*a*e+2 by ring,norm,abs_le]
    have w:=mul_le_mul B (show b+c≤2*c by omega) (by omega) (by positivity)
    have y : a+e≤c := by
      nlinarith only [gap,mul_le_mul_of_nonneg_right (show 1≤b by omega)
        (mul_pos ha he).le,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega),mul_pos ha he]
    constructor
    · nlinarith only [mul_le_mul B y (by omega) (by positivity),mul_pos ha he,
        show 0<(a+e)*(c+b) by positivity,show 0< m*c by positivity]
    linarith only [w,sq_nonneg (a+e),al,hm,mul_le_mul_of_nonneg_left (show 1≤c by omega) pm.le]
  have ju : |j|≤3*m^2 := by
    unfold j
    rw [abs_le]
    rcases eps with h|h <;> rw [h] <;> constructor <;> nlinarith only [hm,mn,nm]
  have jp : j≠0 := by
    unfold j
    rcases eps with h|h <;> rw [h] <;> nlinarith only [hm,mn,nm]
  have eu : |-E|≤300*m^3 := by
    rw [abs_neg,abs_le]
    have u:=mul_le_mul (show n^2≤4*m^2 by nlinarith only [hm,mn,nm])
      (show a≤26*m by omega) ha.le (by positivity)
    have z:=mul_le_mul (show n+m≤3*m by omega) (show a≤26*m by omega) ha.le (by positivity)
    have l:=mul_le_mul (show n-m≤ m by omega) (show e≤26*m by omega) he.le pm.le
    unfold E j
    rcases eps with h|h <;> rw [h] <;> constructor <;> linarith only
      [u,z,l,mul_pos (sub_pos.mpr mn) he,mul_pos (show 0<n+m by omega) ha,
       mul_nonneg (sq_nonneg n) ha.le,mul_le_mul_of_nonneg_right (show 2≤ m by omega) (sq_nonneg m),
       sq_nonneg m]
  exact (not_le_of_gt hb) (smallFactor (by omega) pb (by omega)
    (by linarith only [mul_pos ha he]) dc jp ju eu val dv')
end QuadSeven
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

theorem transfer {a b c q e r ε m n : ℤ}
    (ep : e=a+b-c+2*r*q) (eq : c*e+1=q^2)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*q)+n*(r+a*q)-m*(r+b*q)) :
    c ∣ 2*ε*(n^2*a-m^2*b)+(n+m)*(a-b)+(n-m)*e := by
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-(n-m)-2*e*(ε*(n^2*a-m^2*b)+n*a-m*b),?_⟩
  linear_combination 2*q*hk+2*(ε*(n^2*a-m^2*b)+n*a-m*b)*eq+(n-m)*ep

end QuadSize
namespace QuadSeven

set_option maxHeartbeats 650000 in
theorem nonunit {a b c r s t v U V ε : ℤ} {P Q : ℕ → ℤ} {n m : ℕ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (hm : 21 ≤ m) (mn : m<n) (nm : n<2*m)
    (dv : c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V)
    (eps : ε=1 ∨ ε= -1) (vv : v=ε*(r*c-s*t)) (uu : U=r+a*(r*c-s*t)) (ww : V=r+b*(r*c-s*t))
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*U)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=v) (q' : Q 1=(2*b*c+1)*v+2*c*V)
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i)
    (hit : P n=Q m) (low : c≤8*(m:ℤ)^2*b) (irr : c≠a+b+2*r) :
    b≤1000000*(m:ℤ)^5 ∧ c≤8000000*(m:ℤ)^7 := by
  suffices bound : b≤1000000*(m:ℤ)^5 from
    ⟨bound,by linarith only [low,mul_le_mul_of_nonneg_left bound (sq_nonneg (m:ℤ))]⟩
  by_contra! h
  rcases QuadSize.triple ha ab cg hr hs ht er es et with z|⟨e,_,_,he,_,_,_,_,ep,eq,gap⟩
  · exact irr z
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  have qp : 0<r*c-s*t := by
    by_contra! h'
    linarith only [ep,he,cg,mul_nonpos_of_nonneg_of_nonpos hr.le h']
  have rq : r<r*c-s*t := by
    by_contra! k
    nlinarith only [eq,er,pow_le_pow_left₀ qp.le k 2,gap,
      mul_le_mul_of_nonneg_left (show 1≤e by omega) (mul_pos ha hb).le,
      mul_le_mul_of_nonneg_left (show 1≤e by omega) hc.le,mul_pos ha hb]
  have qc : r*c-s*t<c := by
    have le : e<c := by
      linarith only [gap,mul_le_mul_of_nonneg_right (show 1≤a*b by exact mul_pos ha hb) he.le,he]
    by_contra! k
    nlinarith only [eq,pow_le_pow_left₀ hc.le k 2,
      mul_le_mul_of_nonneg_left (show e+1≤c by omega) hc.le,show 1<c by omega]
  have sg : v=r*c-s*t ∨ v= -(r*c-s*t) := by
    rcases eps with h'|h' <;> rw [h'] at vv <;> simp only [one_mul,neg_one_mul] at vv <;> tauto
  have au : a≤2*(m:ℤ)^2 := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [gap,low,mul_le_mul_of_nonneg_left (show 1≤e by omega) (mul_pos ha hb).le]
  rw [uu] at q
  rw [ww] at q'
  have wh:=width ha ab (by omega) hr rq qc sg hm mn au h low p q f p' q' g hit
  rw [vv,uu,ww] at dv
  have dd:=QuadSize.transfer ep eq dv
  have norm : b^2-(4*a*e+2)*b*c+c^2=2*(a+e)*(b+c)-(a+e)^2+4*(a*e+1) := by
    have d1 : 2*(r*s-a*t)*t=c+b-a-e := by
      linear_combination ep+2*c*er-2*a*et
    have d2 : (r*s-a*t)^2=a*e+1 := by
      linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er - a*ep
    linear_combination -(2*(r*s-a*t)*t+c+b-a-e)*d1 + 4*t^2*d2 + 4*(a*e+1)*et
  exact small ha ab cg he gap (by omega) (by omega) (by omega) low eps wh dd norm h
end QuadSeven

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a b c r s t v U V ε P Q n m ha ab cg hr hs ht er es et hm mn nm dv ep z x y p q f l i g hit low ec
  exact QuadSeven.nonunit ha ab cg hr hs ht er es et hm mn nm dv ep z x y p q f l i g hit low ec
