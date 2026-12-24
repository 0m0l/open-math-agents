import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1
import Mathlib
namespace QuadPell
theorem mixed {a b c z P Q : ℤ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (hz : 0 < z) (hq : 0 < Q)
    (ep : P^2-2*(2*a*c+1)*z*P+z^2=4*c*(c-a)*(a*c+1))
    (eq : Q^2-2*(2*b*c+1)*z*Q+z^2=4*c*(c-b)*(b*c+1)) :
    2*(2*a*c+1)*P-z ≠ Q := by
  have hc : 0 < c := by omega
  let A := 2*a*c+1
  let B := 2*b*c+1
  have a1 : c < A := by
    unfold A
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤a by omega) hc.le,hc]
  have se : b*c+1<A^2 := by
    nlinarith only [mul_lt_mul_of_pos_right bc hc,pow_le_pow_left₀
      (show 0≤c+1 by omega) (show c+1≤A by omega) 2,hc]
  have gt : B < 2*A^2-1 := by unfold B;linarith only [se]
  have e : b*c+1 < 4*A^2*(a*c+1) := by
    nlinarith only [se,mul_nonneg (sq_nonneg A) (mul_pos ha hc).le,sq_nonneg A]
  have f : (c-b)*(b*c+1) < (c-a)*(4*A^2*(a*c+1)) :=
    lt_trans (mul_lt_mul_of_pos_left e (by omega))
      (mul_lt_mul_of_pos_right (by omega) (by nlinarith [mul_pos (ha.trans ab) hc]))
  intro h
  change 2*A*P-z=Q at h
  have p : Q^2-2*(2*A^2-1)*z*Q+z^2=4*A^2*(4*c*(c-a)*(a*c+1)) := by
    rw [←h]
    change P^2-2*A*z*P+z^2=_ at ep
    linear_combination 4*A^2*ep
  change Q^2-2*B*z*Q+z^2=_ at eq
  nlinarith only [p,eq,mul_lt_mul_of_pos_left f hc,
    mul_lt_mul_of_pos_right gt (mul_pos hz hq)]

end QuadPell
namespace QuadPell

private theorem separate {a b c z P Q : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b<c)
    (hp : 0 < P) (hq : 0 < Q)
    (ep : P^2-2*(2*a*c+1)*z*P+z^2=4*c*(c-a)*(a*c+1))
    (eq : Q^2-2*(2*b*c+1)*z*Q+z^2=4*c*(c-b)*(b*c+1)) :
    2*(2*a*c+1)*P-z ≠ 2*(2*b*c+1)*Q-z := by
  intro h
  have hc : 1<c := by omega
  have l : 2*a*c+1<2*b*c+1 := by nlinarith only [mul_lt_mul_of_pos_right ab (by omega : 0<c)]
  have lt : Q<P := by
    by_contra! h'
    nlinarith only [h,mul_le_mul_of_nonneg_left h' (by positivity : 0≤2*a*c+1),
      mul_lt_mul_of_pos_right l hq]
  have r : (c-a)*(a*c+1)<(c-b)*(b*c+1) := by
    have d : 0<c*(c-a-b)-1 := by nlinarith [show 1≤c-a-b by omega]
    nlinarith only [mul_pos (sub_pos.mpr ab) d]
  nlinarith only [ep,eq,congrArg (fun w => z*w) h,
    mul_lt_mul_of_pos_left r (by omega : 0<4*c),sq_lt_sq' (by omega : -P<Q) lt]

private lemma shrink {a c d s x z : ℤ} (ha : 0<a) (ac : a<c)
    (hx : 0<x) (hs : 0<s) (hz : 2*c^2<z)
    (ex : x^2=a*d+1) (es : s^2=a*c+1) (ez : z^2=c*d+1) :
    ∃ P, (∃ i : ℤ, P=z+2*c*i) ∧ 0<P ∧ 4*a*c*P<z ∧
    P^2-2*(2*a*c+1)*z*P+z^2=4*c*(c-a)*(a*c+1) := by
  have hc : 0<c := by omega
  have hzp : 0<z := by nlinarith only [hz,sq_nonneg c]
  let P := (2*a*c+1)*z-2*c*(s*x)
  have e : P^2-2*(2*a*c+1)*z*P+z^2=4*c*(c-a)*(a*c+1) := by
    unfold P
    linear_combination 4*c^2*s^2*ex + 4*c^2*(a*d+1)*es - (4*a*c*(a*c+1))*ez
  have n : 4*c*(c-a)*(a*c+1)<4*a*c^3 := by
    nlinarith only [mul_pos hc ha,mul_nonneg (sq_nonneg c) (by nlinarith : 0≤a^2-1)]
  have p : 0<P := by
    by_contra! h
    have k : 4*a*c^3<z^2 := by
      nlinarith only [mul_lt_mul_of_pos_right ac (by positivity : 0<c^3),
        sq_lt_sq' (by nlinarith : -z<2*c^2) hz]
    nlinarith only [n,k,e,sq_nonneg P,mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0≤2*(2*a*c+1)*z) h]
  have pu : P < (2*a*c+1)*z := by unfold P;exact sub_lt_self _ (by positivity)
  have l : P<z := by
    by_contra! h
    have f : (2*(2*a*c+1)*z-P-z)*(P-z)≥0 :=
      mul_nonneg (by linarith only [pu,h]) (by omega)
    nlinarith only [f,e,mul_pos (mul_pos (by positivity : 0<4*c) (sub_pos.mpr ac))
      (by positivity : 0<a*c+1),show 0<4*a*c*z^2 by positivity]
  refine ⟨P,⟨a*z-s*x,by unfold P;ring⟩,p,?_,e⟩
  apply lt_of_mul_lt_mul_right _ hzp.le
  nlinarith only [e,mul_pos (mul_pos (by positivity : 0<4*c) (sub_pos.mpr ac))
    (by positivity : 0<a*c+1),mul_lt_mul_of_pos_right l p]

private lemma short {a c z P : ℤ} (ha : 0<a) (ac : a<c)
    (hp : 0<P) (h : 4*a*c*P<z) (hz : 4*a*c^2<z) (top : z≤16*a^2*c^3)
    (ep : P^2-2*(2*a*c+1)*z*P+z^2=4*c*(c-a)*(a*c+1)) :
    -c<2*(2*a*c+1)*P-z ∧ 2*(2*a*c+1)*P-z<c := by
  have hc : 0<c := by omega
  have hzp : 0<z := by nlinarith [show 0<4*a*c^2 by positivity]
  have n : 4*c*(c-a)*(a*c+1)<4*a*c^3 := by
    nlinarith only [mul_pos hc ha,mul_nonneg (sq_nonneg c) (by nlinarith : 0≤a^2-1)]
  constructor
  · apply lt_of_mul_lt_mul_right _ hzp.le
    nlinarith only [n,ep,mul_lt_mul_of_pos_right hz hc,sq_nonneg P]
  · have p : P<4*a*c^2 := by
      by_contra! bad
      nlinarith only [h,top,mul_le_mul_of_nonneg_left bad (by positivity : 0≤4*a*c)]
    apply lt_of_mul_lt_mul_right _ hzp.le
    nlinarith only [ep,mul_lt_mul_of_pos_right p hp,mul_lt_mul_of_pos_right h hc,
      mul_pos (mul_pos (by positivity : 0<4*c) (sub_pos.mpr ac)) (by positivity : 0<a*c+1)]
private lemma common {c z p q : ℤ} (hc : 0<c)
    (a : ∃ i : ℤ, p=z+2*c*i) (b : ∃ j : ℤ, q=z+2*c*j)
    (lp : -c<p ∧ p<c) (lq : -c<q ∧ q<c) : p=q := by
  obtain ⟨i,hi⟩:=a
  obtain ⟨j,hj⟩:=b
  have e : i=j := by
    rcases lt_trichotomy i j with u|u|u
    · nlinarith only [hi,hj,lp.1,lq.2,mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hc.le]
    · exact u
    · nlinarith only [hi,hj,lq.1,lp.2,mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) hc.le]
  rw [hi,hj,e]

private lemma shift {a c z P : ℤ} (h : ∃ i : ℤ, P=z+2*c*i) :
    ∃ i : ℤ, 2*(2*a*c+1)*P-z=z+2*c*i := by
  obtain ⟨i,hi⟩:=h
  exact ⟨2*a*P+2*i,by linear_combination 2*hi⟩

theorem jump {a b c d s t x y z : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hx : 0<x) (hy : 0<y) (hs : 0<s) (ht : 0<t)
    (ex : x^2=a*d+1) (ey : y^2=b*d+1)
    (es : s^2=a*c+1) (et : t^2=b*c+1) (ez : z^2=c*d+1)
    (hz : 8*a*c^2<z) : 16*a^2*c^3<z := by
  have hb := ha.trans ab
  have ac : a<c := by omega
  have bc : b<c := by omega
  have hc : 0<c := by omega
  have hz' : 2*c^2<z := by nlinarith only [hz,mul_le_mul_of_nonneg_right (show 1≤a by omega) (sq_nonneg c),sq_nonneg c]
  have hz0 : 0<z := by nlinarith only [hz',sq_nonneg c]
  obtain ⟨P,cp,hp,lp,ep⟩ := shrink ha ac hx hs hz' ex es ez
  obtain ⟨Q,cq,hq,lq,eq⟩ := shrink hb bc hy ht hz' ey et ez
  by_contra! h
  have small := short ha ac hp lp (by linarith only [hz,hz0]) h ep
  by_cases k : 4*b*c^2<z
  · have u : z≤16*b^2*c^3 := le_trans h (by gcongr)
    have small' := short hb bc hq lq k u eq
    exact separate ha ab cg hp hq ep eq (common hc (shift cp) (shift cq) small small')
  · have l : Q<c := by
      by_contra! bad
      nlinarith only [lq,k,mul_le_mul_of_nonneg_left bad (by positivity : 0≤4*b*c)]
    exact mixed ha ab bc hz0 hq ep eq (common hc (shift cp) cq small ⟨by omega,l⟩)

theorem jumpNat {a b c d s t x y z : ℕ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (ex : x^2=a*d+1) (ey : y^2=b*d+1)
    (es : s^2=a*c+1) (et : t^2=b*c+1) (ez : z^2=c*d+1)
    (gap : 64*a^2*c^3<d) : 256*a^4*c^5<d := by
  have hc : 0<c := by omega
  have hx : 0<x := by nlinarith only [ex,Nat.zero_le (a*d)]
  have hy : 0<y := by nlinarith only [ey,Nat.zero_le (b*d)]
  have hs : 0<s := by nlinarith only [es,Nat.zero_le (a*c)]
  have ht : 0<t := by nlinarith only [et,Nat.zero_le (b*c)]
  have hz : 8*a*c^2<z := by
    by_contra! bad
    nlinarith only [ez,Nat.mul_lt_mul_of_pos_left gap hc,Nat.pow_le_pow_left bad 2]
  have big : 16*a^2*c^3<z := by
    zify at ha ab cg hx hy hs ht ex ey es et ez hz ⊢
    exact jump ha ab cg hx hy hs ht ex ey es et ez hz
  by_contra! bad
  nlinarith only [ez,Nat.mul_le_mul_left c bad,Nat.pow_le_pow_left (show 16*a^2*c^3+1≤z by omega) 2,
    Nat.mul_pos (pow_pos ha 2) (pow_pos hc 3)]

end QuadPell

namespace QuadThird
private def D (A : ℤ) := 4*A^3-3*A
private def E (A : ℤ) := (4*A^2-1)^2
private def S (A : ℤ) := 2*A^2-1
private def F (A : ℤ) := 4*A^2
private def C (a c : ℤ) := 4*c*(c-a)*(a*c+1)

private lemma per {A : ℤ} (ha : 3≤A) :
    1<D A ∧ 4*A*D A<E A ∧ E A<(4*A+1)*D A ∧ 1<S A ∧ F A<3*S A := by
  unfold D E S F
  have q : 3*A^2≤A^3 := by nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg A)]
  have l : 3*A≤A^2 := by nlinarith [show 0≤A by omega]
  constructor
  · linarith
  constructor
  · nlinarith only [sq_nonneg A]
  constructor
  · nlinarith only [q,l,ha]
  constructor <;> linarith

private lemma ef {a b c : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c) :
    0<C a c ∧ C a c<C b c ∧ C b c<c*C a c := by
  have hc : 1<c := by omega
  have hc0 : 0<c := by omega
  have sa : 0<c-a := by omega
  have sb : 0<c-b := by omega
  have hb := ha.trans ab
  unfold C
  have d : 0<c*(c-a-b)-1 := by nlinarith [show 1≤c-a-b by omega]
  refine ⟨by positivity,?_,?_⟩
  · nlinarith only [mul_pos (show 0<c by omega) (mul_pos (sub_pos.mpr ab) d)]
  · have g : b*c+1<c*(a*c+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1≤a by omega) (sq_nonneg c),
        mul_lt_mul_of_pos_right (show b<c by omega) (show 0<c by omega),hc]
    have e : (c-b)*(b*c+1)<(c-a)*(c*(a*c+1)) :=
      lt_trans (mul_lt_mul_of_pos_left g sb) (mul_lt_mul_of_pos_right (by omega) (by positivity))
    nlinarith only [mul_lt_mul_of_pos_left e (show 0<c by omega)]

private lemma eqTwo {A z p L : ℤ} (ep : p^2-2*A*z*p+z^2=L) :
    (2*A*p-z)^2-2*S A*z*(2*A*p-z)+z^2=L*F A := by
  unfold S F
  linear_combination 4*A^2*ep

private lemma eqThree {A z p L : ℤ} (ep : p^2-2*A*z*p+z^2=L) :
    (2*A*(2*A*p-z)-p)^2-2*D A*z*(2*A*(2*A*p-z)-p)+z^2=L*E A := by
  unfold D E
  linear_combination (4*A^2-1)^2*ep

private theorem cmp {u v X Y z q : ℤ} (hu : 1<u) (hv : 1<v)
    (hz : 0<z) (e : q^2-2*u*z*q+z^2=X) (f : q^2-2*v*z*q+z^2=Y)
    {a b c : ℤ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (h : a*X=(c-a)*(u^2-1)) (k : b*Y=(c-b)*(v^2-1)) :
    u<v ∧ u*Y<v*X := by
  have w : v*X-u*Y=(v-u)*(q^2+z^2) := by linear_combination u*f-v*e
  have pos : 0<q^2+z^2 := by nlinarith only [sq_nonneg q,mul_pos hz hz]
  have lt : u<v := by
    by_contra! h'
    have r : 0<v*(u^2-1) := mul_pos (by omega) (by nlinarith)
    have l : u*(v^2-1)≤v*(u^2-1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0≤u*v+1 by nlinarith)]
    have t : a*(c-b)*(u*(v^2-1)) < b*(c-a)*(v*(u^2-1)) := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left l
        (mul_nonneg ha.le (sub_nonneg.mpr bc.le))) (mul_lt_mul_of_pos_right ?_ r)
      nlinarith only [mul_lt_mul_of_pos_right ab (show 0<c by omega)]
    have j : u*Y<v*X := by
      apply lt_of_mul_lt_mul_left _ (mul_pos ha (ha.trans ab)).le
      nlinarith only [t,congrArg (fun i => b*v*i) h,congrArg (fun i => a*u*i) k]
    nlinarith only [w,j,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') pos.le]
  exact ⟨lt,by nlinarith only [w,mul_pos (sub_pos.mpr lt) pos]⟩

private lemma dnorm {a c A : ℤ} (e : A=2*a*c+1) :
    a*(C a c * E A)=(c-a)*((D A)^2-1) := by
  unfold C E D
  rw [e]
  ring

private lemma snorm {a c A : ℤ} (e : A=2*a*c+1) :
    a*(C a c * F A)=(c-a)*((S A)^2-1) := by
  unfold C F S
  rw [e]
  ring
private lemma pressure {a b c z p q : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hz : 0<z) (hp : 0<p) (hq : 0<q)
    (lp : 4*a*c*p<z) (lq : 4*b*c*q<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=C a c)
    (eq : q^2-2*(2*b*c+1)*z*q+z^2=C b c) :
    q<p := by
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have h : p<z := by nlinarith only [lp,mul_le_mul_of_nonneg_right (show 1≤4*a*c by nlinarith [show 0<a*c by positivity]) hp.le]
  have g : q<z := by nlinarith only [lq,mul_le_mul_of_nonneg_right (show 1≤4*b*c by nlinarith [show 0<b*c by positivity]) hq.le]
  have s : 0<2*(2*b*c+1)*z-q-p := by nlinarith only [h,g,show 0<b*c*z by positivity]
  by_contra! h'
  nlinarith only [ep,eq,(ef ha ab cg).2.1,mul_nonneg s.le (sub_nonneg.mpr h'),
    mul_lt_mul_of_pos_right ab (show 0<c*z*p by positivity)]

private lemma cmp33 {a b c A B z p q : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hz : 0<z) (ea : A=2*a*c+1) (eb : B=2*b*c+1)
    (ep : p^2-2*A*z*p+z^2=C a c) (eq : q^2-2*B*z*q+z^2=C b c) :
    2*A*(2*A*p-z)-p ≠ 2*B*(2*B*q-z)-q := by
  have hc : 0<c := by omega
  have l : c<A := by nlinarith [mul_le_mul_of_nonneg_right (show 1≤a by omega) hc.le]
  have r : A<B := by nlinarith [mul_lt_mul_of_pos_right ab hc]
  obtain ⟨da,la,ua,_,_⟩:=per (show 3≤A by omega)
  obtain ⟨db,lb,ub,sb,vb⟩:=per (show 3≤B by omega)
  obtain ⟨ca,cb,cc⟩:=ef ha ab cg
  have sa : 0<S B := by omega
  have pa : 0<D A := by omega
  have pb : 0<D B := by omega
  have zz := eqThree ep
  intro h
  rw [h] at zz
  obtain ⟨_,bad⟩:=cmp da db hz zz (eqThree eq) ha ab (by omega : b<c) (dnorm ea) (dnorm eb)
  have w : (4*A+1)*C a c < 4*B*C b c :=
    lt_trans (mul_lt_mul_of_pos_right (by omega) ca) (mul_lt_mul_of_pos_left cb (by omega))
  nlinarith only [bad,mul_lt_mul_of_pos_right w (mul_pos pa pb),
    mul_lt_mul_of_pos_left ua (mul_pos pb ca),mul_lt_mul_of_pos_left lb (mul_pos pa (ca.trans cb))]

private lemma push {a c z p : ℤ} (ha : 0<a) (ac : a<c)
    (hp : 0<p) (lp : 4*a*c*p<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=C a c) :
    4*a*c*(2*(2*a*c+1)*p-z)<p ∧
    (2*(2*a*c+1)*p-z)^2-2*(2*a*c+1)*p*(2*(2*a*c+1)*p-z)+p^2=C a c := by
  have hc : 0<c := by omega
  have e : (2*(2*a*c+1)*p-z)^2-2*(2*a*c+1)*p*(2*(2*a*c+1)*p-z)+p^2=C a c := by
    linear_combination ep
  have n : 0<C a c := by
    unfold C
    have := sub_pos.mpr ac
    positivity
  refine ⟨?_,e⟩
  have hz : 0<z := lt_trans (by positivity) lp
  apply lt_of_mul_lt_mul_right _ hz.le
  nlinarith only [congrArg (fun w => 4*a*c*w) ep,mul_lt_mul_of_pos_right lp hp,mul_pos (show 0<4*a*c by positivity) n]

private lemma upper {a c z p : ℤ} (ha : 0<a) (ac : a<c) (hp : 0<p)
    (lp : 4*a*c*p<z) (hz : 4*a*c^2<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=C a c) :
    -c<2*(2*a*c+1)*p-z ∧ (p≤4*a*c^2 → 2*(2*a*c+1)*p-z<c) := by
  have hc : 0<c := by omega
  have hzp : 0<z := lt_trans (by positivity) lp
  have n : C a c<4*a*c^3 := by
    unfold C
    nlinarith only [mul_pos hc ha,mul_nonneg (sq_nonneg c) (by nlinarith : 0≤a^2-1)]
  constructor
  · apply lt_of_mul_lt_mul_right _ hzp.le
    nlinarith only [n,ep,mul_lt_mul_of_pos_right hz hc,sq_nonneg p]
  · intro l
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤4*a*c)
    nlinarith only [(push ha ac hp lp ep).1,l]

private lemma advance {a c z p : ℤ} (ha : 0<a) (ac : a<c)
    (hp : 0<p) (lp : 4*a*c*p<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=C a c)
    (l : 4*a*c^2<p) (top : z≤64*a^3*c^4) :
    -c<2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p ∧
       2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p<c := by
  have hc : 0<c := by omega
  have hz : 0<z := lt_trans (by positivity) lp
  have r : 0<2*(2*a*c+1)*p-z := by
    have n : C a c<4*a*c^3 := by
      unfold C
      nlinarith only [mul_pos hc ha,mul_nonneg (sq_nonneg c) (by nlinarith : 0≤a^2-1)]
    have t : c<p := by nlinarith only [l,show a≥1 by omega,
      mul_le_mul_of_nonneg_right (show 1≤a by omega) (sq_nonneg c),hc]
    apply lt_of_mul_lt_mul_right _ hz.le
    nlinarith only [ep,n,mul_lt_mul_of_pos_right l hc,mul_lt_mul_of_pos_left t hp]
  obtain ⟨d,e⟩:=push ha ac hp lp ep
  have v := upper ha ac r d l e
  refine ⟨v.1,v.2 ?_⟩
  by_contra! h
  have u := mul_lt_mul_of_pos_left d (show 0<4*a*c by positivity)
  have f := mul_lt_mul_of_pos_left h (show 0<16*a^2*c^2 by positivity)
  nlinarith only [lp,top,u,f]

private lemma shift3 {a c z p : ℤ} (h : ∃ i : ℤ, p=z+2*c*i) :
    ∃ i : ℤ, 2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p=z+2*c*i := by
  obtain ⟨i,hi⟩:=h
  exact ⟨2*a*(2*(2*a*c+1)*p-z)+4*a*p+3*i,by linear_combination 3*hi⟩

set_option maxHeartbeats 600000 in
theorem exception {a b c z p q : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hp : 0<p) (hq : 0<q)
    (lp : 4*a*c*p<z) (lq : 4*b*c*q<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=4*c*(c-a)*(a*c+1))
    (eq : q^2-2*(2*b*c+1)*z*q+z^2=4*c*(c-b)*(b*c+1))
    (cp : ∃ i : ℤ, p=z+2*c*i) (cq : ∃ i : ℤ, q=z+2*c*i)
    (hz : 16*a^2*c^3<z) (top : z≤64*a^3*c^4) :
    2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p = 2*(2*b*c+1)*q-z ∧
    -c<2*(2*b*c+1)*q-z ∧ 2*(2*b*c+1)*q-z<c := by
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have ac : a<c := by omega
  have bc : b<c := by omega
  have hz0 : 0<z := lt_trans (by positivity) lp
  have hl : 4*a*c^2<z := by
    nlinarith only [hz,mul_le_mul_of_nonneg_left (show 1≤a*c by nlinarith) (show 0≤a*c^2 by positivity),
      show 0<a*c^2 by positivity]
  have hr : 4*b*c^2<z := by
    nlinarith only [hz,mul_lt_mul_of_pos_right bc (show 0<c^2 by positivity),
      mul_le_mul_of_nonneg_right (show 1≤a^2 by nlinarith) (show 0≤c^3 by positivity),
      show 0<c^3 by positivity]
  have u := upper ha ac hp lp hl ep
  have v := upper hb bc hq lq hr eq
  have j : 4*a*c^2<p := by
    by_contra! bad
    have g : q≤4*b*c^2 := le_trans (pressure ha ab cg hz0 hp hq lp lq ep eq).le
      (le_trans bad (by gcongr))
    exact QuadPell.separate ha ab cg hp hq ep eq (QuadPell.common hc (QuadPell.shift cp)
      (QuadPell.shift cq) ⟨u.1,u.2 bad⟩ ⟨v.1,v.2 g⟩)
  have f := advance ha ac hp lp ep j top
  by_cases k : 4*b*c^2<q
  · have g := advance hb bc hq lq eq k (le_trans top (by gcongr))
    exact False.elim (cmp33 ha ab cg hz0 (A:=2*a*c+1) (B:=2*b*c+1) rfl rfl ep eq
      (QuadPell.common hc (shift3 cp) (shift3 cq) f g))
  refine ⟨?_,v.1,v.2 (by omega)⟩
  exact QuadPell.common hc (shift3 cp) (QuadPell.shift cq) f ⟨v.1,v.2 (by omega)⟩

end QuadThird
namespace QuadThird
set_option maxHeartbeats 600000 in
private lemma large {a b c z p q : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (wide : 4*a*c^2<z) (hp : 0<p) (hq : 0<q) (lp : 4*a*c*p<z)
    (ep : p^2-2*(2*a*c+1)*z*p+z^2=C a c)
    (eq : q^2-2*(2*b*c+1)*z*q+z^2=C b c)
    (h : 2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p=2*(2*b*c+1)*q-z) :
    4*a^3*c<b^2 ∧ 0<2*(2*a*c+1)*p-z ∧ 256*a^5*c^7<z^2 := by
  have hc : 0<c := by omega
  have ac : a<c := by omega
  have hb := ha.trans ab
  let A:=2*a*c+1
  let B:=2*b*c+1
  let R:=2*A*p-z
  let T:=2*B*q-z
  have hz : 0<z := lt_trans (by positivity) lp
  have xa : 3≤A := by unfold A; nlinarith [show 0<a*c by positivity]
  have xb : 3≤B := by unfold B; nlinarith [show 0<b*c by positivity]
  have u := eqThree (A:=A) ep
  change 2*A*(2*A*p-z)-p=T at h
  rw [h] at u
  have cmp0 := (cmp (per xa).1 (per xb).2.2.2.1 hz u (eqTwo (A:=B) eq)
    ha ab (by omega : b<c) (dnorm rfl) (snorm rfl)).1
  constructor
  · unfold D S A B at cmp0
    by_contra! h'
    nlinarith only [cmp0,mul_le_mul_of_nonneg_right h' (sq_nonneg c),
      mul_lt_mul_of_pos_right (show b<c by omega) hc,
      mul_le_mul_of_nonneg_right (show 1≤a^2 by nlinarith) (sq_nonneg c),
      sq_nonneg c,mul_pos ha hc]
  obtain ⟨ca,cb,cc⟩:=ef ha ab cg
  have cr : 2*a*c^3<C a c := by
    unfold C
    nlinarith only [mul_lt_mul_of_pos_right (show 2*a<c by omega) (show 0<a*c^2 by positivity),
      mul_pos hc (sub_pos.mpr ac)]
  have qp : z*T=q^2-C b c := by unfold T B;linear_combination -eq
  have pr : R^2=C a c+p*T := by
    rw [show T=2*A*R-p from h.symm]
    unfold R A
    linear_combination ep
  have big : a*c^3<R^2 := by
    have e : C a c*z+2*p*T*z>0 := by
      nlinarith only [congrArg (fun w => p*w) qp, mul_lt_mul_of_pos_left cc hp,
        mul_lt_mul_of_pos_right lp ca, mul_le_mul_of_nonneg_right (show 1≤a by omega)
        (show 0≤c*p*C a c by positivity),show 0<c*p*C a c by positivity,
        show 0≤p*q^2 by positivity]
    apply lt_of_mul_lt_mul_right _ hz.le
    nlinarith only [e,congrArg (fun w=>z*w) pr,mul_lt_mul_of_pos_right cr hz]
  have rp : -c<R := (upper ha ac hp lp wide ep).1
  have rh : 0<R := by
    by_contra! bad
    nlinarith only [big,mul_nonneg (by omega : 0≤c+R) (by omega : 0≤c-R),
      mul_le_mul_of_nonneg_right (show 1≤a*c by nlinarith [mul_pos ha hc]) (sq_nonneg c)]
  refine ⟨rh,?_⟩
  have lt : 16*a^2*c^2*R<z := by
    have j : 4*a*c*R<p := (push ha ac hp lp ep).1
    nlinarith only [lp,mul_lt_mul_of_pos_left j (show 0<4*a*c by positivity)]
  nlinarith only [sq_lt_sq' (show -z<16*a^2*c^2*R by nlinarith [show 0<16*a^2*c^2*R by positivity]) lt,
    mul_lt_mul_of_pos_left big (show 0<a^4*c^4 by positivity)]

end QuadThird
namespace QuadThird
theorem alternatives {a b c r s t : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) :
    c=a+b+2*r ∨ 13*b < c := by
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
  have ae : 3 ≤ a*e := by
    have sa : a*e+1=(r*s-a*t)^2 := by
      unfold e
      rw [sub_sq,mul_pow,mul_pow,er,es,et]
      ring
    let j := r*s-a*t
    have ss : a*e+1=j^2 := sa
    have n : j ≤  -2 ∨ 2 ≤ j := by
      by_contra! h
      have z : j= -1 ∨ j=0 ∨ j=1 := by omega
      rcases z with z|z|z  <;> rw [z] at ss  <;> nlinarith only [ss,mul_pos ha q]
    rcases n with n|n  <;> nlinarith only [ss,n]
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
  apply lt_of_mul_lt_mul_left _ hc.le
  nlinarith only [ident,small,mul_lt_mul_of_pos_right g q,
    mul_le_mul_of_nonneg_right ae (mul_pos hb hc).le,
    mul_pos (show 0 < a+b+c by omega) q,mul_pos ha hc,sq_nonneg r]

end QuadThird
namespace QuadThird
set_option maxHeartbeats 1500000 in
private lemma positive {a b c r s : ℤ} (ha : 0  <  a) (hr : 0 < r) (hs : 0 < s)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (reg : c=a+b+2*r)
    (big : 4*a^3 < b) {j : ℤ} (jj : j=13 ∨ j=3) (dv : c∣5*a+j*s) :
    a=1 ∧ b=35 ∧ c=48 ∧ j=13 := by
  have b2 : 2*a^2 < r := by
    by_contra! h
    nlinarith only [er,mul_lt_mul_of_pos_left big ha,
      pow_le_pow_left₀ hr.le h 2]
  have low : 4*a^3+4*a^2+a+3 ≤ c := by omega
  have hc : 0 < c := by nlinarith [show 0 < a^3 by positivity]
  obtain ⟨k,hk⟩ : c∣25*a^2-j^2 := by
    obtain ⟨l,hl⟩ := dv
    refine ⟨l*(5*a-j*s)+j^2*a,?_⟩
    linear_combination (5*a-j*s)*hl+j^2*es
  have a6 : a ≤ 6 := by
    by_contra! h
    have e : 0 < 25*a^2-j^2 := by rcases jj with rfl|rfl  <;> nlinarith
    have kp : 0 < k := pos_of_mul_pos_right (by rw [←hk];exact e) hc.le
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le,
      mul_le_mul_of_nonneg_right (show 7 ≤ a by omega) (sq_nonneg a),hk,low,ha,sq_nonneg a,sq_nonneg j]
  have no (x n : ℤ) (p : s^2=x) (q : n^2 < x) (u : x < (n+1)^2) (z : 0 ≤ n) : False := by
    have h : n < s := by nlinarith
    nlinarith only [p,u,pow_le_pow_left₀ (by omega : 0 ≤ n+1) (by omega : n+1 ≤ s) 2]
  rcases jj with rfl|rfl
  · interval_cases a  <;> norm_num at low hk es dv ⊢
    · have kk : -12  ≤  k ∧ k  ≤  -1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤  -13 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 0 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k  <;> first | (exfalso; clear dv; omega) | skip
      · exact (no 13 3 (by omega) (by decide) (by decide) (by decide)).elim
      · exact (no 17 4 (by omega) (by decide) (by decide) (by decide)).elim
      · exact (no 19 4 (by omega) (by decide) (by decide) (by decide)).elim
      · have val : c=24 := by omega
        have vs : s=5 := by nlinarith
        rw [val,vs] at dv
        norm_num at dv
      · exact (no 37 6 (by omega) (by decide) (by decide) (by decide)).elim
      · have val : c=48 := by omega
        have vs : s=7 := by nlinarith
        rw [val,vs] at dv
        have vr : r=6 := by nlinarith
        omega
      · exact (no 73 8 (by omega) (by decide) (by decide) (by decide)).elim
      · exact (no 145 12 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : -1  ≤  k ∧ k  ≤  -1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤  -2 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 0 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 139 11 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  0 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le]
      omega
    · have kk : 1  ≤  k ∧ k  ≤  0 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le]
      omega
    · have kk : 1  ≤  k ∧ k  ≤  0 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le]
      omega
    · have kk : 1  ≤  k ∧ k  ≤  0 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le]
      omega
  · interval_cases a  <;> norm_num at low hk es dv ⊢
    · have kk : 1  ≤  k ∧ k  ≤  1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 17 4 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 183 13 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 649 25 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 1565 39 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  1 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hc.le]
      obtain ⟨kl,ku⟩ := kk
      interval_cases k
      · exact (no 3081 55 (by omega) (by decide) (by decide) (by decide)).elim
    · have kk : 1  ≤  k ∧ k  ≤  0 := by
        constructor
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hc.le]
        · by_contra! h
          nlinarith only [hk,low,mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le]
      omega

end QuadThird
namespace QuadThird
theorem noOne {a b c r s t v : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b < c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (big : 4*a^3*c < b^2) (one : v=1 ∨ v= -1)
    (dv : c ∣ (9*a-4*b)*v+3*s-2*t) : a=1 ∧ b=35 ∧ c=48 ∧ v=1 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have h : 4*a^3 < b := by
    apply lt_of_mul_lt_mul_right _ hb.le
    nlinarith only [big,mul_lt_mul_of_pos_left (show b < c by omega) (by positivity : 0 < 4*a^3)]
  rcases alternatives ha ab cg hr hs ht er es et with reg|far
  · have u : a+r=s := by nlinarith only [er,es,congrArg (fun w => a*w) reg,ha,hr,hs]
    have w : b+r=t := by nlinarith only [er,et,congrArg (fun w => b*w) reg,hb,hr,ht]
    obtain ⟨k,hk⟩ := dv
    rcases one with rfl|rfl
    · have dd : c∣5*a+13*s := ⟨k+6,by linarith only [hk,reg,u,w]⟩
      obtain ⟨m,n,p,_⟩ := positive ha hr hs er es reg h (Or.inl rfl) dd
      exact ⟨m,n,p,rfl⟩
    have dd : c∣5*a+3*s := ⟨2-k,by linarith only [hk,reg,u,w]⟩
    have e := (positive ha hr hs er es reg h (Or.inr rfl) dd).2.2.2
    contradiction
  have j : 5  <  4*b-9*a := by
    nlinarith only [ha,h,mul_le_mul_of_nonneg_left (show 1 ≤ a^2 by nlinarith) ha.le]
  have sub : 3*s  <  2*t := by
    nlinarith only [es,et,mul_lt_mul_of_pos_right j hc,show 1 < c by omega,hs,ht]
  have lim : 4*b+2*t < c := by
    by_contra! h'
    have g : (c-4*b)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith only [g,et,mul_lt_mul_of_pos_right (show 12*b < c by omega) hc,
      show 1 ≤ b^2 by nlinarith]
  have eq : (9*a-4*b)*v+3*s-2*t=0 := by
    obtain ⟨k,hk⟩ := dv
    have w : -c < (9*a-4*b)*v+3*s-2*t ∧ (9*a-4*b)*v+3*s-2*t < c := by
      rcases one with rfl|rfl  <;> constructor  <;> linarith
    rcases lt_trichotomy k 0 with l|l|l
    · have := mul_le_mul_of_nonneg_left (show k ≤  -1 by omega) hc.le
      linarith
    · rw [hk,l,mul_zero]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hc.le
    linarith
  rcases one with rfl|rfl
  · linarith
  have f : (4*b-9*a)*(c-2*t-3*s)=5 := by
    linear_combination -(2*t+3*s)*eq - 4*et + 9*es
  have bal : 0 < c-2*t-3*s := pos_of_mul_pos_right (by rw [f];decide) (by omega : 0 ≤ 4*b-9*a)
  nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ c-2*t-3*s by omega) (by omega : 0 ≤ 4*b-9*a),f,j]

end QuadThird

namespace QuadThird
private lemma seedAmp {a c v R u : ℤ} (ha : 0<a) (ac : a<c)
    (hu : 0<u) (hr : 0<R) (vl : v^2<c^2)
    (s : (2*c*u)^2=4*c*(a*c+1)*(a*v^2+c-a))
    (h : R^2-2*(2*a*c+1)*v*R+v^2=C a c) :
    R=(2*a*c+1)*v+2*c*u := by
  have hc : 0<c := by omega
  have pos : c^2<C a c := by
    unfold C
    have e : c≤a*c+1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left e hc.le,
      mul_le_mul_of_nonneg_right (show 1≤c-a by omega) (show 0≤c*(a*c+1) by positivity),
      mul_pos hc hc]
  have e : (R-(2*a*c+1)*v)^2=(2*c*u)^2 := by
    unfold C at h
    linear_combination h-s
  have l : 0<R-(2*a*c+1)*v := by
    by_contra! h'
    have g : (2*a*c+1)*v < R := by
      by_contra! h''
      nlinarith only [h,pos,mul_le_mul_of_nonneg_left h'' (by omega : 0≤R),
        sq_nonneg R, vl]
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with f|f
  · omega
  · exfalso; nlinarith only [l,f,mul_pos hc hu]

private lemma cong {a b c z p q R v u w : ℤ} (hc : 0<c)
    (er : R=2*(2*a*c+1)*p-z) (ep : v=2*(2*a*c+1)*R-p)
    (eq : v=2*(2*b*c+1)*q-z)
    (eu : R=(2*a*c+1)*v+2*c*u) (ew : q=(2*b*c+1)*v+2*c*w) :
    c ∣ (9*a-4*b)*v+3*u-2*w := by
  let A:=2*a*c+1
  let B:=2*b*c+1
  have j : z=(4*A^3-3*A)*v+2*c*(4*A^2-1)*u := by
    unfold A
    linear_combination er+2*(2*a*c+1)*ep+(4*(2*a*c+1)^2-1)*eu
  have l : z=(2*B^2-1)*v+4*c*B*w := by
    unfold B
    linear_combination eq+2*(2*b*c+1)*ew
  refine ⟨(4*b^2-24*a^2-16*a^3*c)*v+4*b*w-(16*a+16*a^2*c)*u,?_⟩
  apply mul_left_cancel₀ (show 2*c≠0 by omega)
  unfold A at j
  unfold B at l
  linear_combination l-j

private lemma seedData {a b c r s t : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) :
    0<r*c-s*t ∧ r*c-s*t<c ∧
    (r*c-s*t)^2=c*(a+b-c+2*r*(r*c-s*t))+1 := by
  have hc : 1<c := by omega
  have hc0 : 0<c := by omega
  have j : (r*c)^2+(a+b)*c+1=(s*t)^2+c^2 := by rw [mul_pow,mul_pow,er,es,et];ring
  have l : 0<r*c-s*t := by
    by_contra! h
    nlinarith only [j,pow_le_pow_left₀ (show 0≤r*c by nlinarith) (show r*c ≤ s*t by omega) 2,
      mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) (show 0≤c by omega),hc]
  refine ⟨l,?_,by linarith only [j]⟩
  by_contra! h
  nlinarith only [j,mul_le_mul_of_nonneg_right h (show 0≤r*c+s*t by nlinarith [mul_pos hs ht]),
    mul_le_mul_of_nonneg_left (show 1≤r by omega) (sq_nonneg c),
    mul_pos (show 0<a+b by omega) (show 0<c by omega),show 0<c*s*t by positivity]
private lemma far {a b c q e r : ℤ} (ha : 0<a) (ab : a<b) (_cg : a+b<c)
    (er : r^2=a*b+1) (hr : 0<r) (hq : 0<q) (qc : q<c)
    (he : 0<e) (eq : q^2=c*e+1) (el : e=a+b-c+2*r*q)
    (ae : 3≤a*e) : 13*b+e<c ∧ 4*b*e<c := by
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
  constructor
  · nlinarith only [el,v,congrArg (fun w => e*w) er,mul_le_mul_of_nonneg_right ae hb.le,ha]
  nlinarith only [el,v,congrArg (fun w => e*w) er,ha,hb,he,
    mul_le_mul_of_nonneg_right (show 1≤a by omega) (mul_pos hb he).le]

set_option maxHeartbeats 600000 in
private lemma nonzero {a b c q r s t v : ℤ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hr : 0<r)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (big : 4*a^3*c<b^2) (hq : 0<q) (qc : q<c) (sq : q=r*c-s*t)
    (qe : q^2=c*(a+b-c+2*r*q)+1) (h1 : q≠1) (sign : v^2=q^2)
    (dv : c ∣ (9*a-4*b)*v+3*(r+a*q)-2*(r+b*q)) : False := by
  let e:=a+b-c+2*r*q
  have hb := ha.trans ab
  have hc : 0<c := by omega
  have he : 0<e := by
    by_contra! h'
    change q^2=c*e+1 at qe
    nlinarith only [qe,mul_nonpos_of_nonneg_of_nonpos hc.le h',show 2≤q by omega]
  have ae : 3≤a*e := by
    have ed : (r*s-a*t)^2=a*e+1 := by
      unfold e
      rw [sq]
      linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er
    have g := mul_pos ha he
    rcases le_or_gt 0 (r*s-a*t) with z|z
    · have h : 2 ≤ r*s-a*t := by
        by_contra! hh
        nlinarith only [g,ed,pow_le_pow_left₀ z (show r*s-a*t≤1 by omega) 2]
      nlinarith only [ed,h]
    · have h : 2≤-(r*s-a*t) := by
        by_contra! hh
        nlinarith only [g,ed,pow_le_pow_left₀ (by omega : 0≤-(r*s-a*t))
          (show -(r*s-a*t)≤1 by omega) 2]
      nlinarith only [ed,h]
  obtain ⟨more,fbe⟩ := far ha ab cg er hr hq qc he qe (show e=a+b-c+2*r*q by rfl) ae
  have eb : e<b := by
    apply lt_of_mul_lt_mul_left _ hb.le
    nlinarith only [big,mul_le_mul_of_nonneg_right (show 1≤a^3 by exact one_le_pow₀ (by omega)) hc.le,fbe,mul_pos hb he,hc]
  have ba : 5*a<b := by
    have f : 5*a^3*b<4*a^3*c := by
      nlinarith only [mul_lt_mul_of_pos_left (show 5*b<4*c by omega) (by positivity : 0<a^3)]
    apply lt_of_mul_lt_mul_right _ hb.le
    nlinarith only [big,f,mul_le_mul_of_nonneg_right (show a≤a^3 by
      nlinarith only [mul_le_mul_of_nonneg_left (show 1≤a^2 by nlinarith) ha.le]) hb.le]
  have mod2 : c∣2*q*((9*a-4*b)*v+3*(r+a*q)-2*(r+b*q)) := dvd_mul_of_dvd_right dv _
  have bad (n : ℤ) (lo : 0<n) (hi : n<c) (h : c∣n) : False :=
    (not_le_of_gt hi) (Int.le_of_dvd lo h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sign with pos|neg
  · apply bad (13*b-23*a-e) (by omega) (by omega)
    rw [pos] at mod2
    have f : 13*b-23*a-e=c*(1+(24*a-12*b)*e)-2*q*((9*a-4*b)*q+3*(r+a*q)-2*(r+b*q)) := by
      unfold e
      linear_combination (24*a-12*b)*qe
    rw [f]
    exact dvd_sub (dvd_mul_right _ _) mod2
  · apply bad (3*b-13*a+e) (by omega) (by omega)
    rw [neg] at mod2
    have f : 3*b-13*a+e=2*q*((9*a-4*b)*(-q)+3*(r+a*q)-2*(r+b*q))-c*(1+(4*b-12*a)*e) := by
      unfold e
      linear_combination -(4*b-12*a)*qe
    rw [f]
    exact dvd_sub mod2 (dvd_mul_right _ _)

private lemma kill {a b c r s t z p q R v : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (big : 4*a^3*c<b^2) (vl : v^2<c^2) (hp : 0<R) (hq : 0<q)
    (ep : R^2-2*(2*a*c+1)*v*R+v^2=C a c)
    (eq : q^2-2*(2*b*c+1)*v*q+v^2=C b c)
    (lr : R=2*(2*a*c+1)*p-z) (lp : v=2*(2*a*c+1)*R-p)
    (lq : v=2*(2*b*c+1)*q-z)
    (seed : v^2=1 ∨ v^2=(r*c-s*t)^2) : False := by
  have hc : 0<c := by omega
  have ac : a<c := by omega
  have bc : b<c := by omega
  have hb := ha.trans ab
  by_cases one : v^2=1
  · have u := seedAmp ha ac hs hp vl (by rw [one,mul_pow,es];ring) ep
    have w := seedAmp hb bc ht hq vl (by rw [one,mul_pow,et];ring) eq
    have dv := cong hc lr lp lq u w
    have o : v=1 ∨ v= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using one : v^2=(1:ℤ)^2)
    obtain ⟨rfl,rfl,rfl,rfl⟩:=noOne ha ab cg hr hs ht er es et big o dv
    have f : s=7 := by nlinarith only [es,hs]
    have g : t=41 := by nlinarith only [et,ht]
    rw [f] at u
    rw [g] at w
    linarith only [u,w,lr,lp,lq]
  obtain ⟨pos,lt,data⟩:=seedData ha ab cg hr hs ht er es et
  have sign := seed.resolve_left one
  let k := r*c-s*t
  have u := seedAmp ha ac (show 0<r+a*k by have hk : 0<k := pos; positivity) hp vl (by
    rw [sign]
    change (2*c*(r+a*k))^2=4*c*(a*c+1)*(a*k^2+c-a)
    change k^2=c*(a+b-c+2*r*k)+1 at data
    linear_combination 4*c^2*er - 4*a*c*data) ep
  have w := seedAmp hb bc (show 0<r+b*k by have hk : 0<k := pos; positivity) hq vl (by
    rw [sign]
    change (2*c*(r+b*k))^2=4*c*(b*c+1)*(b*k^2+c-b)
    change k^2=c*(a+b-c+2*r*k)+1 at data
    linear_combination 4*c^2*er - 4*b*c*data) eq
  have dv := cong hc lr lp lq u w
  exact nonzero ha ab cg hr er es et big pos lt rfl data (by intro e;rw [e] at sign;exact one sign) sign dv

end QuadThird
namespace QuadThird
set_option maxHeartbeats 600000 in
theorem third {a b c d r s t x y z : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hr : 0<r) (hs : 0<s) (ht : 0<t) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (ex : x^2=a*d+1) (ey : y^2=b*d+1) (ez : z^2=c*d+1)
    (gap : 256*a^4*c^5<d)
    (seed : ∃ v k : ℤ, v=z+2*c*k ∧ (v^2=1 ∨ v^2=(r*c-s*t)^2)) :
    4096*a^6*c^7<d := by
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have hl : 16*a^2*c^3<z := by
    by_contra! h
    nlinarith only [ez,mul_lt_mul_of_pos_left gap hc,pow_le_pow_left₀ hz.le h 2]
  have h4 : 4*a*c^2<z := by
    nlinarith only [hl,mul_le_mul_of_nonneg_left (show 1≤a*c by nlinarith)
      (show 0≤a*c^2 by positivity),show 0<a*c^2 by positivity]
  have h2 : 2*c^2<z := by nlinarith only [h4,mul_le_mul_of_nonneg_right (show 1≤a by omega) (sq_nonneg c),sq_nonneg c]
  by_contra! fail
  have top : z≤64*a^3*c^4 := by
    by_contra! h
    nlinarith only [ez,mul_le_mul_of_nonneg_left fail hc.le,
      pow_le_pow_left₀ (by positivity : 0≤64*a^3*c^4+1) (show 64*a^3*c^4+1≤z by omega) 2,
      show 0<a^3*c^4 by positivity]
  obtain ⟨p,cp,hp,lp,ep⟩:=QuadPell.shrink ha (by omega : a<c) hx hs h2 ex es ez
  obtain ⟨q,cq,hq,lq,eq⟩:=QuadPell.shrink hb (by omega : b<c) hy ht h2 ey et ez
  obtain ⟨h,lo,hi⟩ := exception ha ab cg hp hq lp lq ep eq cp cq hl top
  obtain ⟨big,rp,_⟩ := large ha ab cg h4 hp hq lp ep eq h
  obtain ⟨v,k,vk,vs⟩ := seed
  have vl : -c<v ∧ v<c := by
    rcases vs with one|two
    · have h1 : v=1 ∨ v= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using one : v^2=(1:ℤ)^2)
      omega
    obtain ⟨t1,t2,_⟩ := seedData ha ab cg hr hs ht er es et
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp two with hh|hh <;> omega
  have ve : v=2*(2*b*c+1)*q-z := QuadPell.common hc ⟨k,vk⟩ (QuadPell.shift cq) vl ⟨lo,hi⟩
  have pe : v=2*(2*a*c+1)*(2*(2*a*c+1)*p-z)-p := ve.trans h.symm
  have eu := (push ha (by omega : a<c) hp lp ep).2
  have f : (2*(2*a*c+1)*p-z)^2-2*(2*a*c+1)*v*(2*(2*a*c+1)*p-z)+v^2=C a c := by
    rw [pe]
    linear_combination eu
  have g : q^2-2*(2*b*c+1)*v*q+v^2=C b c := by
    rw [ve]
    unfold C
    linear_combination eq
  exact kill ha ab cg hr hs ht er es et big (sq_lt_sq' vl.1 vl.2) rp hq f g rfl pe ve vs

end QuadThird

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1.H1 := by
  intro a b c d r s t x y z ha ab bc big cd er es et ex ey ez gap seed
  have g := QuadPell.jumpNat ha ab big ex ey es et ez gap
  have hr : 0<r := by nlinarith only [er,Nat.zero_le (a*b)]
  have hs : 0<s := by nlinarith only [es,Nat.zero_le (a*c)]
  have ht : 0<t := by nlinarith only [et,Nat.zero_le (b*c)]
  have hx : 0<x := by nlinarith only [ex,Nat.zero_le (a*d)]
  have hy : 0<y := by nlinarith only [ey,Nat.zero_le (b*d)]
  have hz : 0<z := by nlinarith only [ez,Nat.zero_le (c*d)]
  zify at ha ab big hr hs ht hx hy hz er es et ex ey ez g ⊢
  exact QuadThird.third ha ab big hr hs ht hx hy hz er es et ex ey ez g seed
