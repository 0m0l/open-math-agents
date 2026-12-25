import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1
import Mathlib

/-! # A rational approximation sieve for the simultaneous Pell branch

Source https://mathoverflow.net/questions/181683 (CC BY-SA 4.0).
Builds on @pmaster (#170214) and @TheBeems (#275555).

Subtracting the two norm equations recovers d² and r. To test the ratio d/r
against a rational p/q in (0,1/3], put v = qd − pr. Subtract the tangent
to u⁴/(1−u) at p/q and clear denominators. The remaining integral linear
form in k, r and v is positive, and its quadratic remainder gives
r < q³ v² whenever q ≤ d. This works simultaneously for every such p/q.

At the endpoint 1/3 the remainder gives a sharper bound and a cubic test.
The remaining H4 asks about g = r − 3d. For each g ≥ 4 it suffices to
inspect positive divisors r of g⁴ − 81 less than 33g²/2. The cubic
determines L, and the slope test can be run with integer arithmetic.
No claim is made here that all g are excluded.
-/
-- Credit: @pankajarm

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1

/-- Recover the square coordinate from only two norms and the sum relation. -/
def H1 : Prop := ∀ s k w y x z : ℤ, 4 ≤ s → y = w+s-k → 2*s+4 ≤ y → y ≤ 3*s →
    2*(x+z) = y^2 → x^2 = 1+s*k*y^2 → z^2 = 1+s*w*y^2 →
    ∃ r d : ℤ, 2*r = y ∧ r = s+d ∧ x = d^2 ∧ d^4-1 = 4*k*r^2*(r-d)

/-- Uniform exclusion around every rational slope with denominator at most d. -/
def H2 : Prop := ∀ r d k p q : ℤ, 2 ≤ d → 3*d ≤ r → d^4-1 = 4*k*r^2*(r-d) →
    1 ≤ p → 3*p ≤ q → q ≤ d → r < q^3*(q*d-p*r)^2

/-- The exact endpoint remainder and its sharper upper bound. -/
def H3 : Prop := ∀ r d k g : ℤ, 2 ≤ d → 3*d ≤ r → 0 < k → g = r-3*d →
    d^4-1 = 4*k*r^2*(r-d) →
    r ∣ g^4-81 ∧ ∃ L : ℤ, L = 432*k+7*r-27*d ∧
      L*(2*r+g)*r^2+324 = g^2*(33*r^2-16*r*g+4*g^2) ∧ 2*r*L < 33*g^2

/-- Exclude a divisor of g⁴−81 satisfying the cubic and the rational gap tests. -/
def H4 : Prop := ∀ g r L : ℤ, 4 ≤ g → g+219 ≤ r → 3 ∣ r-g → r ∣ g^4-81 →
    1 ≤ L → 2*r*L < 33*g^2 → 432 ≤ L+2*r-9*g → 432 ∣ L+2*r-9*g →
    (∀ p q : ℤ, 1 ≤ p → 3*p ≤ q → 3*q ≤ r-g → 9*r < q^3*(q*(r-g)-3*p*r)^2) →
    L*(2*r+g)*r^2+324 ≠ g^2*(33*r^2-16*r*g+4*g^2)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_181683_R1_H2_R1_H3_R1.H1 := by
  intro extract gap edge rest s k w y x z t hs hk hy hlo hhi _ _ _ hsum hx hz _ _ _ _
  obtain ⟨r,d,hr,hrs,_,he⟩ := extract s k w y x z hs hy hlo hhi hsum hx hz
  have hd : 2 ≤ d := by omega
  have hrd : 3*d ≤ r := by omega
  have dp : 0 < d := by omega
  have rp : 0 < r := by omega
  have big : 73 ≤ d := by
    have h1 := mul_le_mul (pow_le_pow_left₀ (by omega : 0 ≤ 3*d) hrd 2)
      (show 2*d ≤ r-d by omega) (by omega) (sq_nonneg r)
    have h2 := le_mul_of_one_le_left (show 0 ≤ r^2*(r-d) from
      mul_nonneg (sq_nonneg _) (by omega)) hk
    by_contra! h
    linarith only [he,h1,h2,mul_le_mul_of_nonneg_right (show d ≤ 72 by omega)
      (show 0 ≤ d^3 by positivity)]
  let g := r-3*d
  have gdef : g = r-3*d := rfl
  have gp : 1 ≤ g := by
    have hn := gap r d k 1 3 hd hrd he (by decide) (by decide) (by omega)
    by_contra! bad
    have eq : 1*d*3-r = 0 := by omega
    rw [show 3*d-1*r = 0 by omega] at hn
    norm_num at hn
    omega
  obtain ⟨dvd,L,hl,ident,bound⟩ := edge r d k g hd hrd hk gdef he
  have lp : 1 ≤ L := by
    have high : 324 < 33*r^2-16*r*g+4*g^2 := by
      nlinarith only [show 217 ≤ r by omega,
        mul_nonneg rp.le (show 0 ≤ r-g by omega),sq_nonneg g]
    have more := le_mul_of_one_le_left (show 0 ≤ 33*r^2-16*r*g+4*g^2 by omega)
      (show 1 ≤ g^2 by nlinarith only [gp])
    by_contra! bad
    have neg := mul_nonpos_of_nonpos_of_nonneg (show L ≤ 0 by omega)
      (show 0 ≤ (2*r+g)*r^2 by positivity)
    linarith only [ident,high,more,neg]
  have far : 4 ≤ g := by
    by_contra! near
    have sq := pow_le_pow_left₀ (show 0 ≤ g by omega) (show g ≤ 3 by omega) 2
    linarith only [sq,bound,show 219 ≤ r by omega,le_mul_of_one_le_right rp.le lp]
  apply rest g r L far (by omega) ⟨d,by omega⟩ dvd lp bound (by omega) ⟨k,by omega⟩ _ ident
  intro p q hp hq hqd
  have h := gap r d k p q hd hrd he hp hq (by omega)
  rw [show r-g = 3*d by omega]
  linarith only [h]

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1
