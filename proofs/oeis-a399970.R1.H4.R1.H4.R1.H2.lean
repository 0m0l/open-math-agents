import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1
import Mathlib
namespace QuadOrbit

private lemma downStep {a c s x z d : ℤ} (ha : 0 < a) (ac : a < c)
    (hs : 0 < s) (hx : 0 < x) (lc : c ≤ z) (hd : 0 ≤ d)
    (es : s^2=a*c+1) (ex : x^2=a*d+1) (ez : z^2=c*d+1) :
    ∃ k u v t : ℤ, 0 ≤ k ∧ k < d ∧ u^2=a*k+1 ∧ v^2=c*k+1 ∧ v=z+2*c*t := by
  have hc : 0 < c := by omega
  have l : a*z < s*x := by
    have e : (a*z)^2 < (s*x)^2 := by
      rw [mul_pow,mul_pow,es,ex,ez]
      nlinarith only [mul_lt_mul_of_pos_left ac ha,mul_nonneg ha.le hd]
    exact lt_of_not_ge (fun w => (not_le_of_gt e) (pow_le_pow_left₀ (mul_pos hs hx).le w 2))
  have g : c*x < s*z := by
    have e : (c*x)^2 < (s*z)^2 := by
      rw [mul_pow,mul_pow,es,ex,ez]
      nlinarith only [pow_le_pow_left₀ hc.le lc 2,ez,mul_pos ha hc]
    exact lt_of_not_ge (fun w => (not_le_of_gt e) (pow_le_pow_left₀ (mul_pos hs (hc.trans_le lc)).le w 2))
  let t := s*x-a*z
  have ht : 0 < t := by unfold t;omega
  have pos : 0 < z-c*t := by
    unfold t
    nlinarith only [mul_lt_mul_of_pos_left g hs,congrArg (fun w => w*z) es]
  let k := d-4*t*(z-c*t)
  let u := 2*s*t-x
  let v := z-2*c*t
  have kv : v^2=c*k+1 := by unfold v k;linear_combination ez
  have ku : u^2=a*k+1 := by
    unfold u k
    have eq : t=s*x-a*z := rfl
    linear_combination ex + 4*t^2*es + 4*t*eq
  have kp : 0 ≤ k := by
    by_contra! h
    nlinarith only [kv,mul_le_mul_of_nonneg_left (show k≤ -1 by omega) hc.le,
      show 2≤c by omega,sq_nonneg v]
  refine ⟨k,u,v,-t,kp,?_,ku,kv,by unfold v;ring⟩
  unfold k
  exact sub_lt_self _ (mul_pos (by omega) pos)

private theorem shrink {a c s : ℤ} (ha : 0 < a) (ac : a < c)
    (hs : 0 < s) (es : s^2=a*c+1) (d : ℕ) (x z : ℤ)
    (ex : x^2=a*d+1) (ez : z^2=c*d+1) :
    ∃ e : ℕ, ∃ u v t : ℤ, u^2=a*e+1 ∧ v^2=c*e+1 ∧
      -c < v ∧ v < c ∧ v=z+2*c*t := by
  induction d using Nat.strong_induction_on generalizing x z with
  | h d ih =>
    by_cases small : |z| < c
    · exact ⟨d,x,z,0,ex,ez,(abs_lt.mp small).1,(abs_lt.mp small).2,by ring⟩
    have hx : 0 < |x| := abs_pos.mpr (by
      intro e
      rw [e] at ex
      nlinarith only [ex,mul_nonneg ha.le (Int.natCast_nonneg d)])
    obtain ⟨k,u,v,t,kp,kd,ku,kv,vt⟩ := downStep ha ac hs hx (le_of_not_gt small)
      (Int.natCast_nonneg d) es (by rw [sq_abs,ex]) (by rw [sq_abs,ez])
    obtain ⟨e,i,j,r,ee,ej,ll,lu,er⟩ := ih k.toNat (by omega) u v
      (by rw [Int.toNat_of_nonneg kp];exact ku) (by rw [Int.toNat_of_nonneg kp];exact kv)
    rcases le_total 0 z with p|p
    · rw [abs_of_nonneg p] at vt
      exact ⟨e,i,j,t+r,ee,ej,ll,lu,by rw [er,vt];ring⟩
    rw [abs_of_nonpos p] at vt
    exact ⟨e,i,-j,-(t+r),ee,by rw [neg_sq,ej],by omega,by omega,by rw [er,vt];ring⟩

private lemma same {v w c a b : ℤ} (hc : 0 < c)
    (vl : -c < v) (vr : v < c) (wl : -c < w) (wr : w < c)
    (e : v+2*c*a=w+2*c*b) : v=w := by
  rcases lt_trichotomy a b with lt|eq|gt
  · have := mul_le_mul_of_nonneg_left (show a+1≤b by omega) hc.le
    linarith
  · rw [eq] at e
    omega
  have := mul_le_mul_of_nonneg_left (show b+1≤a by omega) hc.le
  linarith

theorem descend {a b c d s t x y z : ℕ} (ha : 0<a) (ab : a<b) (bc : b<c)
    (es : s^2=a*c+1) (et : t^2=b*c+1) (ex : x^2=a*d+1)
    (ey : y^2=b*d+1) (ez : z^2=c*d+1) :
    ∃ e : ℕ, e<c ∧ IsSquare (a*e+1) ∧ IsSquare (b*e+1) ∧ IsSquare (c*e+1) ∧
      ∃ v k : ℤ, v^2=(c:ℤ)*e+1 ∧ -(c:ℤ)<v ∧ v<c ∧ v=z+2*c*k := by
  have hs : 0<s := by nlinarith
  have ht : 0<t := by nlinarith
  have hc : 0<(c:ℤ) := by omega
  zify at es et ex ey ez
  obtain ⟨e,i,v,k,ei,ev,vl,vr,ek⟩ :=
    shrink (by omega : 0 < (a:ℤ)) (by omega : (a:ℤ)<c) (by omega : 0<(s:ℤ)) es d x z ex ez
  obtain ⟨f,j,w,l,fj,fw,wl,wr,fl⟩ :=
    shrink (by omega : 0 < (b:ℤ)) (by omega : (b:ℤ)<c) (by omega : 0<(t:ℤ)) et d y z ey ez
  have vw := same (a:=l) (b:=k) hc vl vr wl wr (by rw [ek,fl];ring)
  rw [←vw] at fw
  have ef : (e:ℤ)=f := by
    apply mul_left_cancel₀ hc.ne'
    linarith only [ev,fw]
  rw [←ef] at fj
  have toSquare {n : ℕ} {u : ℤ} (p : u^2=(n:ℤ)*e+1) : IsSquare (n*e+1) := by
    refine ⟨u.natAbs,?_⟩
    rw [←sq]
    zify
    rw [sq_abs,p]
  refine ⟨e,?_,toSquare ei,toSquare fj,toSquare ev,v,k,ev,vl,vr,ek⟩
  have h : (e:ℤ)<c := by
    apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith only [ev,mul_pos (sub_pos.mpr vr) (show 0<(c:ℤ)+v by omega)]
  omega

end QuadOrbit
theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1.H2 := by
  intro a b c d s t x y z ha ab bc es et ex ey ez
  exact QuadOrbit.descend ha ab bc es et ex ey ez
