import OMAReductions.R_oeis_a399970_R1
import Mathlib
namespace QuadGap
theorem gap
    {a b c d r s t x y z : ℕ}
    (ha : 0  <  a) (hab : a  <  b) (hbc : b  <  c) (hcd : c  <  d)
    (er : r^2 = a*b+1) (es : s^2 = a*c+1) (et : t^2 = b*c+1)
    (ex : x^2 = a*d+1) (ey : y^2 = b*d+1) (ez : z^2 = c*d+1) :
    b+c+2*t  <  d ∧ y+z  <  d := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have ht : b < t := by nlinarith only [et,Nat.mul_lt_mul_of_pos_left hbc hb]
  have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
  have hs : 1 ≤ s := by nlinarith only [es]
  have u : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
  have low : b+c < d := by
    by_contra! h
    have e : (t*d)^2  <  (y*z)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d h]
    have gt : t*d < y*z := by exact lt_of_not_ge (fun w => (not_le_of_gt e) (Nat.pow_le_pow_left w _))
    have g := Nat.pow_le_pow_left gt 2
    have l : b+c < d+2*t := by omega
    nlinarith only [u,g,Nat.mul_lt_mul_of_pos_right l hd,congrArg (fun w => w*d^2) et]
  have gt : y*z < t*d := by
    have h : (y*z)^2  <  (t*d)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d (show b+c+1 ≤ d by omega),show 1 < d by omega]
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (Nat.pow_le_pow_left w _))
  have lower : b+c+2*t ≤ d := by
    have e := Nat.pow_le_pow_left (show y*z ≤ t*d-1 by omega) 2
    have extra : t*d-1+1=t*d := by omega
    have e' : (y*z)^2+2*(t*d)  ≤  (t*d)^2+1 := by
      nlinarith only [e,congrArg (fun w : ℕ => w^2) extra,extra]
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [e',u,congrArg (fun w => w*d^2) et]
  have strict : b+c+2*t < d := by
    refine lt_of_le_of_ne lower ?_
    intro eq
    have rt : (a*t)^2  <  (r*s)^2 := by
      rw [mul_pow,mul_pow,et,er,es]
      nlinarith only [Nat.mul_lt_mul_of_pos_left hab ha,Nat.mul_pos ha hc]
    have l : a*t < r*s := by exact lt_of_not_ge (fun w => (not_le_of_gt rt) (Nat.pow_le_pow_left w _))
    have lt : r*s  <  a*t+s := by
      have u : (r*s)^2 + s^2  <  (a*t)^2 + 2*r*s^2 := by
        rw [mul_pow,mul_pow,et,er,es]
        nlinarith only [Nat.mul_lt_mul_of_pos_left hbc ha,
          Nat.mul_le_mul_right (a*c+1) hr,Nat.mul_pos ha hc,sq_nonneg a]
      by_contra! h
      have h' : (a*t)^2  ≤  (r*s-s)^2 := Nat.pow_le_pow_left (by omega) _
      have v : r*s-s+s=r*s := by omega
      nlinarith only [u,h',congrArg (fun w : ℕ => w^2) v,congrArg (fun w => w*s) v]
    have sum : x^2=a*(b+c+2*t)+1 := by rw [eq,ex]
    have small : x < r+s := by nlinarith only [sum,l,er,es]
    have pred : (x+1)^2 ≤ (r+s)^2 := Nat.pow_le_pow_left (show x+1 ≤ r+s by omega) _
    nlinarith only [sum,lt,er,es,pred,small,hr,
      Nat.pow_le_pow_left (show x ≤ r+s-1 by omega) 2,
      congrArg (fun w : ℕ => w^2) (show r+s-1+1=r+s by omega),show r+s-1+1=r+s by omega]
  exact ⟨strict,by nlinarith only [gt,ey,ez,Nat.mul_lt_mul_of_pos_left strict hd]⟩

end QuadGap

theorem OMA.solution : OMA.R_oeis_a399970_R1.H1 := by
  intro a b c d r s t x y z ha hab hbc hcd er es et ex ey ez
  exact QuadGap.gap ha hab hbc hcd er es et ex ey ez
