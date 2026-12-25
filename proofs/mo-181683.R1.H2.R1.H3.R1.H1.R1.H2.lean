import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Integral constraints for the simultaneous Pell branch of MO 181683. -/
-- Credit: @pankajarm

/- Clearing the tangent at p/q leaves a positive integer times the original
denominator. Bounding its quadratic remainder excludes a whole interval. -/
set_option maxHeartbeats 1000000 in
private theorem slopeGap (r d k p q : ℤ) (hd : 2 ≤ d) (hr : 3*d ≤ r)
    (he : d^4-1 = 4*k*r^2*(r-d)) (hp : 1 ≤ p) (hq : 3*p ≤ q) (hqd : q ≤ d) :
    r < q^3*(q*d-p*r)^2 := by
  have rp : 0 < r := by omega
  have dp : 0 < d := by omega
  have pp : 0 < p := hp
  have qp : 0 < q := by omega
  have ap : 0 < q-p := by omega
  let v := q*d-p*r
  let A := (q-p)^2*(q*d+p*r)^2 + (2*q^2-p^2)*p^2*r^2
  let L := 4*k*q^3*(q-p)^2 - (q-p)*p^4*r - (4*q-3*p)*p^3*v
  have iden : L*(q*(r-d)*r^2) + q^4*(q-p)^2 = v^2*A := by
    dsimp only [L, v, A]
    linear_combination -q^4*(q-p)^2 * he
  have vn : v ≠ 0 := by
    intro h
    have hh : q*d = p*r := sub_eq_zero.mp h
    have hdiv : r ∣ q := by
      refine ⟨p*d^3 - 4*k*q*r*(r-d), ?_⟩
      linear_combination d^3 * hh - q * he
    have := Int.le_of_dvd qp hdiv
    omega
  have vs : 1 ≤ v^2 := by nlinarith [sq_pos_of_ne_zero vn]
  have low : q^4*(q-p)^2 < A := by
    have hsq : q^2 ≤ q*d+p*r := by nlinarith
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg q) hsq 2) (sq_nonneg (q-p))
    have e : 0 < 2*q^2-p^2 := by nlinarith
    dsimp only [A]
    linarith only [h, show 0 < (2*q^2-p^2)*p^2*r^2 by positivity]
  have Lpos : 1 ≤ L := by
    have pos : 0 < L*(q*(r-d)*r^2) := by
      have ha : 0 < A := lt_trans (by positivity) low
      linarith only [iden,low,le_mul_of_one_le_left ha.le vs]
    have rd : 0 < r-d := by omega
    have : 0 < L := pos_of_mul_pos_left pos (by positivity)
    omega
  have high : 9*A ≤ 6*q^4*r^2 := by
    have hb : 3*(q*d+p*r) ≤ 2*q*r := by
      linarith only [mul_le_mul_of_nonneg_left hr qp.le, mul_le_mul_of_nonneg_right hq rp.le]
    have hc : (q-p)^2 ≤ q^2 := pow_le_pow_left₀ ap.le (by omega) 2
    have h1 := mul_le_mul hc (pow_le_pow_left₀ (by positivity) hb 2)
      (sq_nonneg _) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
      (show 0 ≤ q^2*r^2 by positivity)
    dsimp only [A]
    linarith only [h1,h2,show 0 ≤ p^4*r^2 by positivity]
  have e : 0 < r-d := by omega
  have h1 := le_mul_of_one_le_left (show 0 ≤ q*(r-d)*r^2 by positivity) Lpos
  have h2 := mul_le_mul_of_nonneg_right high (sq_nonneg v)
  have h3 := mul_le_mul_of_nonneg_right hr (show 0 ≤ q*r^2 by positivity)
  change r < q^3*v^2
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6*q*r^2 by positivity)
  linarith only [h1,h2,h3,iden,show 0 < q^4*(q-p)^2 by positivity]

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1.H2 :=
  slopeGap
