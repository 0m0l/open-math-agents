import OMAReductions.R_oeis_a030063_R3_H2_R1

-- Step oeis-a030063.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a030063.R3.H2.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Gap lemma for Diophantine triples, via the two regular extensions
--   d = a + b + z + 2abz - 2rst  and  e = a + b + z + 2abz + 2rst.
-- They satisfy a d + 1 = (a t - r s)^2, b d + 1 = (b s - r t)^2, and the same with the
-- other sign for e. Since b >= 2, both d and e are nonnegative. Their product is
-- (z - a - b)^2 - 4 r^2, so (z - a - b - 2r)(z - a - b + 2r) >= 0. The second factor
-- is positive because r > a and z > b, which forces z >= a + b + 2r.

namespace OMA030063Gap

/-- The product of the two regular extensions. -/
theorem ext_product (a b z r s t : ℤ) (hr : r*r = a*b+1) (hs : s*s = a*z+1)
    (ht : t*t = b*z+1) :
    (a+b+z+2*a*b*z - 2*(r*s*t)) * (a+b+z+2*a*b*z + 2*(r*s*t))
      = (z-a-b)^2 - 4*(r*r) := by
  have h : (r*s*t)*(r*s*t) = (a*b+1)*(a*z+1)*(b*z+1) := by
    calc (r*s*t)*(r*s*t) = (r*r)*(s*s)*(t*t) := by ring
      _ = (a*b+1)*(a*z+1)*(b*z+1) := by rw [hr, hs, ht]
  rw [hr]
  linear_combination (-4 : ℤ) * h

/-- An integer `d` with `a d + 1 ≥ 0` and `b d + 1 ≥ 0`, where `2 ≤ b`, is nonnegative. -/
theorem nonneg_of_shifts {a b d : ℤ} (hb : 2 ≤ b)
    (_h1 : 0 ≤ a*d+1) (h2 : 0 ≤ b*d+1) : 0 ≤ d := by
  by_contra h
  push Not at h
  have : b*d ≤ -b := by nlinarith
  omega

end OMA030063Gap

open OMA030063Gap in
theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1.H1 := by
  intro a b z r s t ha hab hbz hr0 hr hs ht
  have hb2 : 2 ≤ b := by omega
  -- the minus extension
  have dA : a*(a+b+z+2*a*b*z - 2*(r*s*t)) + 1 = (a*t - r*s)^2 := by
    linear_combination (-(a*a)) * ht - (s*s) * hr - (a*b+1) * hs
  have dB : b*(a+b+z+2*a*b*z - 2*(r*s*t)) + 1 = (b*s - r*t)^2 := by
    linear_combination (-(b*b)) * hs - (t*t) * hr - (a*b+1) * ht
  -- the plus extension
  have eA : a*(a+b+z+2*a*b*z + 2*(r*s*t)) + 1 = (a*t + r*s)^2 := by
    linear_combination (-(a*a)) * ht - (s*s) * hr - (a*b+1) * hs
  have eB : b*(a+b+z+2*a*b*z + 2*(r*s*t)) + 1 = (b*s + r*t)^2 := by
    linear_combination (-(b*b)) * hs - (t*t) * hr - (a*b+1) * ht
  have hD : 0 ≤ a+b+z+2*a*b*z - 2*(r*s*t) :=
    nonneg_of_shifts hb2 (by rw [dA]; positivity) (by rw [dB]; positivity)
  have hE : 0 ≤ a+b+z+2*a*b*z + 2*(r*s*t) :=
    nonneg_of_shifts hb2 (by rw [eA]; positivity) (by rw [eB]; positivity)
  have hprod : 0 ≤ (z-a-b)^2 - 4*(r*r) := by
    rw [← ext_product a b z r s t hr hs ht]
    exact mul_nonneg hD hE
  -- r exceeds a, since r^2 = ab + 1 > a^2
  have hra : a < r := by
    by_contra h
    push Not at h
    have h1 : r*r ≤ a*a := mul_le_mul h h hr0.le ha.le
    have h2 : a*a < a*b := mul_lt_mul_of_pos_left hab ha
    omega
  have hpos : 0 < z - a - b + 2*r := by omega
  by_contra h
  push Not at h
  have hneg : (z - a - b - 2*r) * (z - a - b + 2*r) < 0 :=
    mul_neg_of_neg_of_pos (by omega) hpos
  nlinarith
