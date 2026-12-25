import OMAReductions.R_oeis_a336744_R2
import Mathlib

/-!
# Digit-square cycles from a conic and a quartic family of moduli

Credit: @pankajarm. Builds on @MBimrose's R2 (PR #292789), in particular
the two-digit evaluation lemma. The cycle verification adapts our earlier
R2.H1.R1 work on bases congruent to two modulo four (OEIS A336744).

Write b = 2h. Seek two successive digit pairs with differences 2t and
-4t. Taking the first pair to be (h+1-2r+t, h-r-2t) makes both digit-square
equations equivalent to (2r+1)h+3r = 5r²+1+5t². Completing the square
gives (10r-2h-3)²+(10t)²+75 = (2h+8)². Conversely, one sign of the square
root always gives an admissible r. This includes the earlier examples
r = 2 and r = 7, and imposes no upper bound on r.

The independent progression construction has two free parameters. At
j = 0 it recovers the earlier 17t+8, then gives 205t+115, 1049t+586, etc.
Only the remaining bases with b divisible by four and b²+1 prime are open.
-/

namespace OMA.R_oeis_a336744_R2_H2_R1
open OMA.S_oeis_a336744

theorem cycle_of_digits (b x y u v : ℕ) (hb : 2 ≤ b)
    (hx : x < b) (hy : y < b) (hu : u < b) (hv : v < b)
    (hpos : 1 ≤ x) (h : x ^ 2 + y ^ 2 = u * b + v)
    (k : u ^ 2 + v ^ 2 = x * b + y) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hlarge : 2 ≤ x * b + y := by
    have := Nat.mul_le_mul_right b hpos
    omega
  refine ⟨x * b + y, by omega, by omega, 2, by decide, ?_⟩
  change Ssq b (Ssq b (x * b + y)) = x * b + y
  rw [OMA.R_oeis_a336744_R2.ssq_mul_add b x y hb hx hy, h,
    OMA.R_oeis_a336744_R2.ssq_mul_add b u v hb hu hv, k]

/-- A conic parametrizes pairs of digit vectors with the required two transitions. -/
def H1 : Prop :=
  ∀ r t h : ℕ, 1 ≤ t →
    (2*r+1)*h + 3*r = 5*r^2 + 1 + 5*t^2 →
    ∃ x y u v : ℕ, x < 2*h ∧ y < 2*h ∧ u < 2*h ∧ v < 2*h ∧ 1 ≤ x ∧
      x^2+y^2 = u*(2*h)+v ∧ u^2+v^2 = x*(2*h)+y

/-- Four fixed progressions and a family indexed by a quartic modulus. -/
def H2 : Prop :=
  ∀ b : ℕ,
    (b % 65 = 50 ∨ b % 101 = 31 ∨ b % 101 = 88 ∨ b % 205 = 124 ∨
      ∃ j t : ℕ, b = (16*j^4+48*j^3+72*j^2+52*j+17)*t +
        (8*j^4+28*j^3+42*j^2+29*j+8)) →
    ∃ x y u v : ℕ, x < b ∧ y < b ∧ u < b ∧ v < b ∧ 1 ≤ x ∧
      x^2+y^2 = u*b+v ∧ u^2+v^2 = x*b+y

/-- Extract a nonnegative integral root by choosing the sign modulo ten. -/
def H3 : Prop :=
  ∀ h d t : ℕ, d^2 + (10*t)^2 + 75 = (2*h+8)^2 →
    ∃ r : ℕ, (2*r+1)*h + 3*r = 5*r^2 + 1 + 5*t^2

/-- Residual bases with no such representation or progression. The period
in this case is unrestricted. -/
def H4 : Prop :=
  ∀ b : ℕ, b % 4 = 0 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) →
    (∀ d t : ℕ, 1 ≤ t → d^2 + (10*t)^2 + 75 ≠ (b+8)^2) →
    b % 65 ≠ 50 → b % 101 ≠ 31 → b % 101 ≠ 88 → b % 205 ≠ 124 →
    (∀ j t : ℕ, b ≠ (16*j^4+48*j^3+72*j^2+52*j+17)*t +
      (8*j^4+28*j^3+42*j^2+29*j+8)) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336744_R2.H2 := by
  intro family progressions extract residual b he hf hb hp
  by_cases h : ∃ d t : ℕ, 1 ≤ t ∧ d^2 + (10*t)^2 + 75 = (b+8)^2
  · obtain ⟨d,t,ht,hs⟩ := h
    obtain ⟨a,ha⟩ : ∃ a : ℕ, b = 2*a := ⟨b/2, by omega⟩
    subst b
    obtain ⟨r,hr⟩ := extract a d t hs
    obtain ⟨x,y,u,v,hx,hy,hu,hv,hpos,f,g⟩ := family r t a ht hr
    exact cycle_of_digits _ x y u v (by omega) hx hy hu hv hpos f g
  by_cases hl : b % 65 = 50 ∨ b % 101 = 31 ∨ b % 101 = 88 ∨ b % 205 = 124 ∨
      ∃ j t : ℕ, b = (16*j^4+48*j^3+72*j^2+52*j+17)*t +
        (8*j^4+28*j^3+42*j^2+29*j+8)
  · obtain ⟨x,y,u,v,hx,hy,hu,hv,hpos,f,g⟩ := progressions b hl
    exact cycle_of_digits _ x y u v (by omega) hx hy hu hv hpos f g
  push Not at hl
  exact residual b hf hb hp (fun d t ht hd => h ⟨d,t,ht,hd⟩) hl.1 hl.2.1 hl.2.2.1
    hl.2.2.2.1 hl.2.2.2.2

end OMA.R_oeis_a336744_R2_H2_R1
