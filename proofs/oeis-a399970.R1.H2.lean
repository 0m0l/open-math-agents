import OMAReductions.R_oeis_a399970_R1
import Mathlib
namespace QuadGap
theorem sign
    {a b c d r s t x y z : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (er : r^2 = a*b+1) (es : s^2 = a*c+1) (et : t^2 = b*c+1)
    (ex : x^2 = a*d+1) (ey : y^2 = b*d+1) (ez : z^2 = c*d+1)
    (gap : b+c+2*t < d)
    (same : (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) :
    d=a+b+c+2*a*b*c+2*r*s*t := by
  let _ : NeZero d := ⟨by omega⟩
  have hd : 0 < d := by omega
  have ht : 3 ≤ t := by
    have e := Nat.mul_le_mul (show 2 ≤ b by omega) (show 3 ≤ c by omega)
    nlinarith only [et,e]
  have u : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
  have l : y*z < t*d := by
    have h : (y*z)^2 < (t*d)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d (show b+c+1 ≤ d by omega),show 1 < d by omega]
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (Nat.pow_le_pow_left w _))
  let v := t*d-y*z
  have hv : v+y*z=t*d := by unfold v;omega
  have pv : 0 < v := by unfold v;omega
  have vs : 4*v < d := by
    have w : (4*t-1)^2 < 16*(b*c) := by
      have e : 4*t-1+1=4*t := by omega
      nlinarith only [congrArg (fun z : ℕ => z^2) e,e,et,ht]
    have small : (4*t-1)*d < 4*(y*z) := by
      have e : ((4*t-1)*d)^2 < (4*(y*z))^2 := by
        rw [mul_pow,mul_pow 4,u]
        nlinarith only [Nat.mul_lt_mul_of_pos_right w (pow_pos hd 2),
          Nat.zero_le (b*d),Nat.zero_le (c*d)]
      exact lt_of_not_ge (fun w => (not_le_of_gt e) (Nat.pow_le_pow_left w _))
    nlinarith only [small,hv,congrArg (fun z => z*d) (show 4*t-1+1=4*t by omega)]
  have xs : 4*x < 3*d := by
    have h : 2*(a*d+1) < d^2 := by
      nlinarith only [Nat.mul_le_mul_right d (show 2*a+2 ≤ d by omega),show 1 < d by omega]
    have u' : (4*x)^2 < (3*d)^2 := by nlinarith only [h,ex,sq_nonneg d]
    exact lt_of_not_ge (fun w => (not_le_of_gt u') (Nat.pow_le_pow_left w _))
  have vz : (v:ZMod d)+(y:ZMod d)*z=0 := by
    have z := congrArg (fun n : ℕ => (n:ZMod d)) hv
    simpa using z
  have xx : (x:ZMod d)^2=1 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod d)) ex
  have eq : x=v := by
    rcases same with h|h
    · have a0 : ((x+v:ℕ):ZMod d)=0 := by
        rw [Nat.cast_add]
        linear_combination -(x:ZMod d)*h + (y:ZMod d)*z*xx + vz
      have := Nat.le_of_dvd (show 0 < x+v by omega) ((ZMod.natCast_eq_zero_iff _ _).mp a0)
      omega
    · have e : (x:ZMod d)=(v:ZMod d) := by
        linear_combination (x:ZMod d)*h - (y:ZMod d)*z*xx - vz
      have f := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by omega : x < d),
          ZMod.val_natCast_of_lt (by omega : v < d)] at f
      exact f
  rw [←eq] at hv
  have e : d+a=b+c+2*t*x := by
    apply Nat.eq_of_mul_eq_mul_left hd
    have h : (t*d)^2+x^2=(y*z)^2+2*(t*d)*x := by rw [←hv];ring
    rw [mul_pow,et,ex,u] at h
    linarith only [h]
  have f : x^2+(a*t)^2=(r*s)^2+2*x*(a*t) := by
    rw [mul_pow,mul_pow,et,er,es,ex]
    nlinarith only [congrArg (fun z => a*z) e]
  have g : a*t < r*s := by
    have lt : (a*t)^2 < (r*s)^2 := by
      rw [mul_pow,mul_pow,et,er,es]
      nlinarith only [Nat.mul_lt_mul_of_pos_left hab ha,Nat.zero_le (a*c)]
    exact lt_of_not_ge (fun w => (not_le_of_gt lt) (Nat.pow_le_pow_left w _))
  have plus : x=a*t+r*s := by
    have h : ((x:ℤ)-a*t)^2=((r:ℤ)*s)^2 := by
      zify at f
      linarith only [f]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · zify; linarith only [h]
    · zify at g; exfalso; linarith only [h,g,Int.natCast_nonneg x]
  rw [plus] at e
  nlinarith only [e,congrArg (fun z => 2*a*z) et]

end QuadGap

theorem OMA.solution : OMA.R_oeis_a399970_R1.H2 := by
  intro a b c d r s t x y z ha hab hbc hcd er es et ex ey ez
  exact QuadGap.sign ha hab hbc hcd er es et ex ey ez
