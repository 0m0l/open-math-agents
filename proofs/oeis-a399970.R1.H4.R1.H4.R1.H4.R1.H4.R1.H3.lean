import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadIndex
def T (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | n+2 => 2*A*T A (n+1)-T A n

def S (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 2*A*S A (n+1)-S A n

private lemma firstSteps (A : ℤ) (i : ℕ) :
    T A (i+1)=A*T A i + (A^2-1)*S A i ∧
    S A (i+1)=T A i+A*S A i := by
  induction i with
  | zero => simp [T,S]
  | succ i ih =>
    rw [show i.succ+1=i+2 by rfl,T,S]
    rw [ih.1,ih.2]
    constructor <;> ring

private lemma invariant (A : ℤ) (n : ℕ) :
    T A n^2-(A^2-1)*S A n^2=1 := by
  induction n with
  | zero => simp [T,S]
  | succ n ih =>
    rw [(firstSteps A n).1,(firstSteps A n).2]
    linear_combination ih

theorem congruences (a c : ℤ) (n : ℕ) :
    ∃ i j : ℤ, T (2*a*c+1) n=1+2*n^2*a*c+2*c^2*i ∧
               S (2*a*c+1) n=n+c*j := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,0,by simp [T],by simp [S]⟩
  | one => exact ⟨0,0,by simp [T,add_comm],by simp [S]⟩
  | more n h k =>
    obtain ⟨i,j,e,f⟩:=h
    obtain ⟨u,v,g,l⟩:=k
    refine ⟨4*a^2*((n:ℤ)+1)^2+2*(2*a*c+1)*u-i,4*a*(n+1)+2*(2*a*c+1)*v-j,?_,?_⟩
    · rw [T,g,e]
      push_cast
      ring
    · rw [S,l,f]
      push_cast
      ring

private lemma sequence {A : ℤ} (ha : 1<A) (i : ℕ) :
    1≤T A i ∧ T A i<T A (i+1) := by
  induction i with
  | zero => simp [T,ha]
  | succ i ih =>
    change 1≤T A (i+1) ∧ T A (i+1)<T A (i+2)
    rw [T]
    constructor
    · omega
    · nlinarith only [ih.2,mul_le_mul_of_nonneg_right ha.le
        (show 0≤T A (i+1) by omega)]

theorem plus (A : ℤ) (n : ℕ) :
    T A (n+1)=A*T A n+(A^2-1)*S A n ∧ S A (n+1)=T A n+A*S A n := by
  induction n with
  | zero => simp [T,S]
  | succ n ih =>
    rw [T,S]
    rw [ih.1,ih.2]
    constructor <;> ring

private theorem moveDown {a c z W : ℤ} (ha : 0 < a) (ac : a < c)
    (hz : c ≤ z) (hw : 0 < W) (eq : W^2*c=(a*c+1)*(a*z^2+c-a)) :
    ∃ p V : ℤ, -c < p ∧ p < z ∧ 0 < V ∧ V^2*c=(a*c+1)*(a*p^2+c-a) ∧
      p=(2*a*c+1)*z-2*c*W ∧ z=(2*a*c+1)*p+2*c*V ∧
      W=2*a*(a*c+1)*p+(2*a*c+1)*V := by
  have hc : 0<c := by omega
  have hz0 : 0<z := by omega
  let A := 2*a*c+1
  let p := A*z-2*c*W
  let V := A*W-2*a*(a*c+1)*z
  have a1 : a*z < W := by
    have g : (a*z)^2*c<W^2*c := by
      nlinarith only [eq,mul_pos (show 0<a*c+1 by positivity) (show 0<c-a by omega),
        mul_pos ha (sq_pos_of_pos hz0)]
    by_contra! h
    exact (not_le_of_gt g) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 2) hc.le)
  have diff : (A*z+c)^2-(2*c*W)^2 =
      (z^2-c^2)+2*A*c*(z-c)+4*a*c*(a*c+1) := by
    unfold A
    linear_combination -4*c*eq
  have pp : -c<p := by
    have l : (2*c*W)^2<(A*z+c)^2 := by
      have ap : 0 < A := by unfold A;positivity
      nlinarith only [diff,pow_le_pow_left₀ hc.le hz 2,
        mul_nonneg (by positivity : 0≤2*A*c) (show 0≤z-c by omega),
        show 0<4*a*c*(a*c+1) by positivity]
    by_contra! h
    unfold p at h
    have ap : 0 < A := by unfold A;positivity
    exact (not_le_of_gt l) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have vp : 0<V := by
    have g : A^2*W^2*c-(2*a*(a*c+1)*z)^2*c =
        (a*c+1)*(a*z^2+A^2*(c-a)) := by
      unfold A
      linear_combination (2*a*c+1)^2*eq
    have small : (2*a*(a*c+1)*z)^2*c<(A*W)^2*c := by
      rw [mul_pow A]
      have h : 0<c-a := by omega
      nlinarith only [g,show 0 < (a*c+1)*(a*z^2+A^2*(c-a)) by positivity]
    by_contra! h
    unfold V at h
    have ap : 0<A := by unfold A;positivity
    exact (not_le_of_gt small) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2) hc.le)
  refine ⟨p,V,pp,?_,vp,?_,rfl,?_,?_⟩
  · unfold p A
    nlinarith only [mul_lt_mul_of_pos_left a1 hc]
  · unfold V p A
    linear_combination eq
  · unfold V p A
    ring
  unfold V p A
  ring

private theorem general {a c : ℤ} (ha : 0 < a) (ac : a < c)
    (z W : ℤ) (hz : -c < z) (hw : 0 < W)
    (eq : W^2*c=(a*c+1)*(a*z^2+c-a)) :
    ∃ (n : ℕ) (v U k : ℤ), -c<v ∧ v<c ∧ v=z+2*c*k ∧ 0<U ∧
      U^2*c=(a*c+1)*(a*v^2+c-a) ∧
      z=T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U ∧
      W=2*a*(a*c+1)*S (2*a*c+1) n * v + T (2*a*c+1) n * U := by
  by_cases small : z<c
  · exact ⟨0,z,W,0,hz,small,by ring,hw,eq,by simp [T,S],by simp [T,S]⟩
  obtain ⟨p,V,lp,hp,hV,eV,ep,ez,eW⟩ := moveDown ha ac (le_of_not_gt small) hw eq
  obtain ⟨n,v,U,k,h1,h2,h3,h4,h5,h6,h7⟩ := general ha ac p V lp hV eV
  refine ⟨n+1,v,U,k+a*z-W,h1,h2,?_,h4,h5,?_,?_⟩
  · rw [h3,ep]
    ring
  · rw [ez,h6,h7,(plus _ _).1,(plus _ _).2]
    ring
  rw [eW,h6,h7,(plus _ _).1,(plus _ _).2]
  ring
termination_by z.toNat
decreasing_by omega

private theorem value {a c v U : ℤ} {P : ℕ → ℤ}
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*U)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (j : ℕ) :
    P j=T (2*a*c+1) j*v+2*c*S (2*a*c+1) j*U := by
  induction j using Nat.twoStepInduction with
  | zero => simp [p,T,S]
  | one => simp [q,T,S]
  | more i ih ik =>
    rw [f,ih,ik,T.eq_3,S.eq_3]
    ring
private theorem pairRoot {a c s ε : ℤ} (ha : 0<a) (ac : a<c)
    (es : s^2=a*c+1) (eps : ε=1 ∨ ε= -1) (n : ℕ) :
    let Tn := T (2*a*c+1) n
    let Sn := S (2*a*c+1) n
    let x := Tn+2*a*Sn*(ε*s)
    let z := Tn*ε+2*c*Sn*s
    0<x ∧ x^2*c=a*z^2+c-a := by
  let Tn := T (2*a*c+1) n
  let Sn := S (2*a*c+1) n
  have f : Tn^2-((2*a*c+1)^2-1)*Sn^2=1 := invariant _ _
  have g : ε^2=1 := by rcases eps with e|e <;> rw [e] <;> norm_num
  have tp : 0<Tn := by
    have := (sequence (show 1<2*a*c+1 by nlinarith only [mul_pos ha (ha.trans ac)]) n).1
    unfold Tn
    omega
  have w : Tn^2-(2*a*Sn*(ε*s))^2 = 1+4*a*(c-a)*s^2*Sn^2 := by
    linear_combination f-(2*a*Sn*s)^2*g-4*a*c*Sn^2*es
  dsimp only
  constructor
  · have j : 0≤4*a*(c-a)*s^2*Sn^2 := by
      have := sub_pos.mpr ac
      positivity
    change 0<Tn+2*a*Sn*(ε*s)
    by_contra! h
    nlinarith only [j,w,pow_le_pow_left₀ tp.le (show Tn≤ -(2*a*Sn*(ε*s)) by omega) 2]
  change (Tn+2*a*Sn*(ε*s))^2*c=a*(Tn*ε+2*c*Sn*s)^2+c-a
  linear_combination (c-a)*f+(4*c*a^2*Sn^2*s^2-a*Tn^2)*g-4*a*c*(c-a)*Sn^2*es

theorem projection {a b c r s t ε : ℤ} {P Q : ℕ → ℤ} {n m : ℕ}
    (ha : 0<a) (ab : a<b) (bc : b<c) (hr : 0<r)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (eps : ε=1 ∨ ε= -1)
    (p : P 0=ε) (q : P 1=(2*a*c+1)*ε+2*c*s)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i)
    (p' : Q 0=ε) (q' : Q 1=(2*b*c+1)*ε+2*c*t)
    (g : ∀ i, Q (i+2)=2*(2*b*c+1)*Q (i+1)-Q i)
    (hit : P n=Q m) :
    ∃ l : ℕ, T (2*c*b+1) m+2*b*S (2*c*b+1) m*(ε*t) =
      T (2*a*b+1) l+2*b*S (2*a*b+1) l*r := by
  let x := T (2*a*c+1) n+2*a*S (2*a*c+1) n*(ε*s)
  let y := T (2*b*c+1) m+2*b*S (2*b*c+1) m*(ε*t)
  have hc := (ha.trans ab).trans bc
  obtain ⟨hx,ex⟩ := pairRoot ha (ab.trans bc) es eps n
  obtain ⟨hy,ey⟩ := pairRoot (ha.trans ab) bc et eps m
  rw [← value p q f n,hit] at ex
  rw [← value p' q' g m] at ey
  have ee : x^2*b=a*y^2+b-a := by
    apply mul_right_cancel₀ hc.ne'
    unfold x y
    linear_combination b*ex-a*ey
  have eq : (r*x)^2*b=(a*b+1)*(a*y^2+b-a) := by
    rw [mul_pow,er,mul_assoc,ee]
  obtain ⟨l,w,U,k,wl,wu,we,hu,eu,ev,_⟩ :=
    general ha ab y (r*x) (show -b<y by change 0<y at hy; omega) (mul_pos hr hx) eq
  have cb : 2*c*b+1=2*b*c+1 := by ring
  obtain ⟨i,j,h,_⟩ := congruences c b m
  rw [cb] at h
  have one : w=1 := by
    let d := (m:ℤ)^2*c+b*i+S (2*b*c+1) m*(ε*t)+k
    have ww : w=1+2*b*d := by
      rw [we]
      unfold y d
      rw [h]
      ring
    rcases lt_trichotomy d 0 with lt|ze|gt
    · nlinarith only [ww,wl,mul_le_mul_of_nonneg_left (show d≤ -1 by omega)
        (show 0≤b by omega),show 2≤b by omega]
    · rw [ze] at ww
      simpa using ww
    nlinarith only [ww,wu,mul_le_mul_of_nonneg_left (show 1≤d by omega)
        (show 0≤b by omega),show 2≤b by omega]
  rw [one] at eu ev
  have ur : U=r := by
    have f : U^2=r^2 := by
      apply mul_right_cancel₀ (show b≠0 by omega)
      rw [eu,er]
      ring
    nlinarith only [f,hr,hu]
  exact ⟨l,by rw [cb,←ur]; simpa only [mul_one] using ev⟩

end QuadIndex

namespace QuadAxis
open QuadIndex
def F (a c w : ℤ) (i : ℕ) := T (2*a*c+1) i + 2*c*S (2*a*c+1) i*w
private lemma step (a c w : ℤ) (i : ℕ) :
    F a c w (i+2)=(4*a*c+2)*F a c w (i+1)-F a c w i := by
  unfold F
  rw [T,S]
  ring

private lemma strict {a c w : ℤ} (ha : 0<a) (hc : 0<c) (hw : 0<a+w) :
    StrictMono (F a c w) := by
  apply strictMono_nat_of_lt_succ
  suffices ∀ i, 0<F a c w i ∧ F a c w i<F a c w (i+1) from fun i => (this i).2
  intro i
  induction i with
  | zero =>
    simp only [F,T,S]
    constructor <;> linarith only [mul_pos hc hw]
  | succ i ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [step]
    linarith only [ih.2,mul_pos (mul_pos ha hc) (ih.1.trans ih.2)]

private lemma compare {a b c r t ε : ℤ} (ha : 0<a) (ab : a<b) (hr : 0<r)
    (er : r^2=a*b+1) (ec : c=a+b+2*r) (et : t=b+r) (sign : ε=1 ∨ ε= -1)
    {m l : ℕ} (same : F c b (ε*t) m=F a b r l) :
    m≤l ∧ l≤2*m := by
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  have rb : r≤b := by
    by_contra! h
    nlinarith only [er,h,mul_lt_mul_of_pos_right ab hb,hb]
  have r2 : 2≤r := by
    by_contra! h
    nlinarith only [er,hr,h,mul_pos ha hb]
  have cb : c<4*b := by omega
  have etp : a+r≤c+ε*t := by rcases sign with rfl|rfl <;> simp <;> omega
  have etu : c+ε*t≤8*b := by rcases sign with rfl|rfl <;> simp <;> omega
  have inc:=strict ha hb (show 0<a+r by omega)
  have inc' :=strict hc hb (show 0<c+ε*t by omega)
  have f : ∀ i, 0<F a b r i := fun i =>
    lt_of_lt_of_le (by simp [F,T,S]) (inc.monotone (Nat.zero_le i))
  have g : ∀ i, 0<F c b (ε*t) i := fun i =>
    lt_of_lt_of_le (by simp [F,T,S]) (inc'.monotone (Nat.zero_le i))
  have left : ∀ i, F a b r i≤F c b (ε*t) i ∧
      F a b r (i+1)-F a b r i≤F c b (ε*t) (i+1)-F c b (ε*t) i := by
    intro i
    induction i with
    | zero =>
      simp only [F,T,S]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left etp hb.le]
    | succ i ih =>
      have j : F a b r (i+1)≤F c b (ε*t) (i+1) := by omega
      refine ⟨j,?_⟩
      rw [step,step c]
      linarith only [ih.2,mul_le_mul (mul_le_mul_of_nonneg_right (show a≤c by omega) hb.le)
        j (f (i+1)).le (mul_pos hc hb).le]
  have hl : ∀ i, (4*a*b+1)*F a b r (i+1)≤F a b r (i+2) := by
    intro i
    rw [step]
    linarith only [inc (show i < i+1 by omega)]
  have right : ∀ i, F c b (ε*t) i≤F a b r (2*i) := by
    intro i
    induction i with
    | zero => simp [F,T,S]
    | succ i ih =>
      rw [Nat.mul_succ]
      apply le_trans _ (hl (2*i))
      cases i with
      | zero =>
        have j : 2*b*(c+ε*t)≤16*b^2 := by linarith only [mul_le_mul_of_nonneg_left etu hb.le]
        have k : 6*b≤2*b*(a+r) := by
          linarith only [mul_le_mul_of_nonneg_left (show 3≤a+r by omega) hb.le]
        simp only [F,T,S]
        linarith only [j,mul_le_mul (show 4*b≤4*a*b+1 by nlinarith) k (by omega) (by positivity),
          sq_nonneg b,mul_pos ha hb]
      | succ i =>
        rw [step c]
        have j : 4*c*b+2≤(4*a*b+1)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right (show c+1≤4*b by omega) hb.le,
            pow_le_pow_left₀ (show 0≤4*b+1 by omega) (show 4*b+1≤4*a*b+1 by nlinarith) 2,hb]
        obtain ⟨u,eu⟩ : ∃ u, 2*(i+1)=u+1 := ⟨2*i+1,by omega⟩
        rw [eu] at ih ⊢
        have k:=mul_le_mul j ih (g (i+1)).le (sq_nonneg _)
        linarith only [k,mul_le_mul_of_nonneg_left (hl u)
          (show 0≤4*a*b+1 by positivity),g i]
  exact ⟨inc.le_iff_le.mp ((left m).1.trans_eq same),inc.le_iff_le.mp (same ▸ right m : F a b r l≤F a b r (2*m))⟩
end QuadAxis
namespace QuadAxis

private lemma strictRatio {a b m n M : ℤ} (ha : 0<a)
    (hm : 4≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (low : 2*m^2-(n+m)≤M) :
    2*(n^2-m^2)*a<M*(b-a) := by
  have pm : 0< m := by omega
  have pn : 0<n := by omega
  have mp : 0<M := by nlinarith only [hm,nm,low]
  have strong : 2*m^3*(n+m)<M*(n^2+n*m+m^2) := by
    rcases eq_or_lt_of_le hm with h|h
    · subst m
      interval_cases n <;> norm_num at low ⊢ <;> omega
    have big : 4*m^2≤3*M := by nlinarith only [h,low,nm]
    have gt : 3*m*(n+m)<2*(n^2+n*m+m^2) := by
      nlinarith only [mul_pos (sub_pos.mpr mn) (show 0<2*n+m by omega)]
    linarith only [mul_lt_mul_of_pos_left gt (show 0< m^2 by positivity),
      mul_le_mul_of_nonneg_right big (show 0≤n^2+n*m+m^2 by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0≤ m^3 by positivity)
  linarith only [mul_lt_mul_of_pos_left strong (mul_pos ha (sub_pos.mpr mn)),mul_lt_mul_of_pos_left ratio mp]

private lemma determinant {a b r k A B Y J m : ℤ}
    (er : r^2=a*b+1) (hb : 0<b)
    (base : A*a+B*r=k*b) (dv : b∣ -J*a+Y*r)
    (ap : 0<A) (bp : 0<B) (yp : 0<Y) (jp : 0≤J)
    (au : A≤6*m^2) (bu : B≤3*m^2) (yu : Y≤2*m^2) (ju : J≤3*m^2) :
    b<30*m^4 := by
  let D:=A*Y+B*J
  obtain ⟨i,hi⟩:=dv
  have d : D*r=b*(A*i+k*J) := by
    unfold D
    linear_combination A*hi+J*base
  have div : b∣D := by
    refine ⟨(A*i+k*J)*r-D*a,?_⟩
    linear_combination r*d-D*er
  have dp : 0<D := by unfold D;positivity
  have ub : D≤21*m^4 := by
    unfold D
    nlinarith only [mul_le_mul au yu yp.le (by positivity),mul_le_mul bu ju jp (by positivity)]
  linarith only [ub,Int.le_of_dvd dp div,hb]

set_option maxHeartbeats 600000 in
private lemma arithmetic {a b c r s t ε m n l : ℤ}
    (ha : 0<a) (ab : a<b) (hr : 0<r) (er : r^2=a*b+1)
    (ec : c=a+b+2*r) (es : s=a+r) (et : t=b+r)
    (sign : ε=1 ∨ ε= -1) (hm : 4≤ m) (mn : m<n) (nm : n<2*m)
    (ml : m≤l) (lm : l≤2*m) (ratio : a*n^3<b*m^3)
    (dv : c∣(n^2*a-m^2*b)*ε+n*s-m*t)
    (other : b∣m^2*c+m*(ε*t)-l^2*a-l*r) : b<30*m^4 := by
  let L:=n^2-m^2
  let M:=2*m^2+ε*(n+m)
  let Y:=2*m^2+ε*m-l
  let J:=l^2-m^2
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  have hs : 0<s := by omega
  have lp : 0<L := by unfold L;nlinarith only [mn,hm]
  have lu : L≤3*m^2 := by unfold L;nlinarith only [hm,mn,nm]
  have jp : 0≤J := by unfold J;nlinarith only [hm,ml]
  have ju : J≤3*m^2 := by unfold J;nlinarith only [hm,ml,lm]
  have yb : 0<Y ∧ Y≤2*m^2 := by
    unfold Y
    rcases sign with rfl|rfl <;> constructor <;> nlinarith only [hm,ml,lm]
  have mb : 2*m^2-(n+m)≤M ∧ M≤3*m^2 := by
    unfold M
    rcases sign with rfl|rfl <;> constructor <;> nlinarith only [hm,mn,nm]
  have mp : 0<M := by nlinarith only [hm,nm,mb.1]
  have x:=strictRatio ha hm mn nm ratio mb.1
  obtain ⟨i,hi⟩:=dv
  let k:=ε*i+m^2+ε*m
  have eq : k*c=L*a+M*s := by
    unfold k L M
    rw [ec,es,et] at hi
    rw [ec,es]
    rcases sign with rfl|rfl <;> linarith only [hi]
  have kp : 0<k := by
    apply pos_of_mul_pos_left _ hc.le
    rw [eq]
    positivity
  have small : 2*k<M := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [eq,x,congrArg (fun w => M*w) ec,congrArg (fun w => M*w) es]
  have base : (L+M-k)*a+(M-2*k)*r=k*b := by
    rw [ec,es] at eq
    linarith only [eq]
  have y : b∣ -J*a+Y*r := by
    obtain ⟨j,hj⟩:=other
    refine ⟨j-m^2-m*ε,?_⟩
    rw [ec,et] at hj
    unfold J Y
    linarith only [hj]
  exact determinant er hb base y (by omega) (by omega) yb.1 jp (by omega) (by omega) yb.2 ju

end QuadAxis
namespace QuadAxis
open QuadIndex
theorem regular {a b c r s t ε : ℤ} {m n l : ℕ}
    (ha : 0<a) (ab : a<b) (hr : 0<r) (er : r^2=a*b+1)
    (ec : c=a+b+2*r) (es : s=a+r) (et : t=b+r)
    (sign : ε=1 ∨ ε= -1) (hm : 4 ≤ m) (mn : m<n) (nm : n<2*m)
    (ratio : a*(n:ℤ)^3<b*(m:ℤ)^3)
    (dv : c∣((n:ℤ)^2*a-(m:ℤ)^2*b)*ε+n*s-m*t)
    (same : T (2*c*b+1) m + 2*b*S (2*c*b+1) m*(ε*t) =
      T (2*a*b+1) l + 2*b*S (2*a*b+1) l*r) : b<30*(m:ℤ)^4 := by
  obtain ⟨ml,lm⟩:=compare ha ab hr er ec et sign (show F c b (ε*t) m=F a b r l from same)
  apply arithmetic ha ab hr er ec es et sign (by omega) (by omega) (by omega)
    (l:=(l:ℤ)) (by omega) (by omega) ratio dv
  obtain ⟨i,j,e,f⟩:=congruences c b m
  obtain ⟨k,u,g,w⟩:=congruences a b l
  rw [e,f,g,w] at same
  refine ⟨k-i+u*r-j*(ε*t),?_⟩
  apply mul_left_cancel₀ (show 2*b≠0 by omega)
  linear_combination same

end QuadAxis

namespace QuadFixed
theorem normalize {a b c r s t v U V : ℤ}
    (ha : 0<a) (ab : a<b) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) (ec : c=a+b+2*r)
    (seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) :
    s=a+r ∧ t=b+r ∧ (v=1 ∨ v= -1) ∧ U=s ∧ V=t := by
  have ss : s^2=(a+r)^2 := by rw [es,ec,add_sq,er]; ring
  have tt : t^2=(b+r)^2 := by rw [et,ec,add_sq,er]; ring
  have us : s=a+r := by nlinarith only [ss,hs,show 0<a+r by omega]
  have vt : t=b+r := by nlinarith only [tt,ht,show 0<b+r by omega]
  have one : r*c-s*t=1 := by rw [ec,us,vt];linear_combination er
  obtain ⟨ε,eps,h⟩:=seed
  rw [one,mul_one,mul_one,mul_one] at h
  refine ⟨us,vt,?_⟩
  rcases h with h | h <;> omega
end QuadFixed

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c r s t v U V P Q n m ha ab cg hr hs ht er es et ec hm mn nm ratio dv seed p q f l i g hit
  obtain ⟨ss,tt,eps,us,vt⟩ := QuadFixed.normalize ha ab hr hs ht er es et ec seed
  rw [us,vt] at dv
  rw [us] at q
  rw [vt] at i
  obtain ⟨j,same⟩ := QuadIndex.projection ha ab (show b<c by omega)
    hr er es et eps p q f l i g hit
  exact QuadAxis.regular ha ab hr er ec ss tt eps hm mn nm ratio dv same
