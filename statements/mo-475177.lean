import Mathlib

/-!
# The quadratic Hilbert symbol of a 2-adic unit and 2 via Henniart's residue

Source: https://mathoverflow.net/questions/475177
Henniart, *Sur les lois de réciprocité explicites. I*, §§1.5, 1.8, 7.2–7.4,
takes the coefficient of `X^(-1)` after multiplication in the 2-adically
completed Laurent series ring with 2 inverted. The integral part consists
of bilateral series with integral coefficients tending to zero to the left.
Inverting 2 permits a common bound on the denominators.

Here `Z = X / (1 - X)` evaluates to `-2` at 2, and its linear coefficient
is a unit, so `e = 1`. The resulting denominator is
`S = (1 + Z)^2 - 1 = X(2 - X)/(1 - X)^2`. The geometric inverse
of `2 - X` in that ring gives a convergent convolution for the coefficient
of `X^0` in `S⁻¹ L`. This is the same as the coefficient of `X^(-1)` after
the extra factor of `X⁻¹` in the residue formula. Henniart's reciprocity
theorem identifies the sign of the reduced residue with the Hilbert symbol.
The calculation below uses that theorem as the starting point.
-/

namespace OMA.S_mo_475177

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries

/-- The Artin–Hasse–Shafarevich logarithm over the 2-adic rationals.
Frobenius acts trivially on the Witt coefficients of the two-element field. -/
def henniartLog (f : PowerSeries ℚ_[2]) : PowerSeries ℚ_[2] :=
  C (1 / 2) * logOf (f ^ 2 * invOfUnit (expand 2 (by decide) f) 1)

/-- The lift of the difference between the primitive root `-1` and 1. -/
def rootLift : PowerSeries ℤ_[2] := X * invOfUnit (1 - X) 1

/-- The coefficient condition on the completed Laurent series ring with 2 inverted. -/
def IsHenniartSeries (c : ℤ → ℚ_[2]) : Prop :=
  (∃ B : ℝ, ∀ i, ‖c i‖ ≤ B) ∧
  ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N, ‖c (Int.negSucc j)‖ ≤ (1 / 2 : ℝ) ^ k

/-- Coefficients of the completed geometric inverse of `2 - X`. -/
def geometricInverse : ℤ → ℤ_[2]
  | .ofNat _ => 0
  | .negSucc j => -(2 : ℤ_[2]) ^ j

/-- Coefficients of the ordinary power series inverse in the origin expansion. -/
def originInverse (i : ℤ) : ℚ_[2] :=
  if i < 0 then 0 else coeff i.toNat ((2 - X : PowerSeries ℚ_[2])⁻¹)

/-- The correction polynomial of Henniart §7.2 at `p = 2`. -/
def correction (n e : ℕ) (c : ℕ → ℤ_[2]) : PowerSeries ℤ_[2] :=
  ∑ k ∈ Finset.Icc 2 (2 ^ (n - 1) * e), monomial (2 * k - 2) (c k)

/-- The constant coefficient of `X⁻¹ (2 - X)⁻¹ (1 - X)^2 L`
in the completed ring, given by its convergent coefficient convolution. -/
def integralResidue (L : PowerSeries ℤ_[2]) : ℤ_[2] :=
  ∑' j : ℕ, geometricInverse (Int.negSucc j) *
    coeff (j + 2) ((1 - X) ^ 2 * L)

/-- Henniart's full residue for `n = e = 1`, including both corrections. -/
def henniartResidue (c : ℕ → ℤ_[2]) (L : PowerSeries ℤ_[2]) : ℚ_[2] :=
  (integralResidue ((1 + correction 1 1 c) * L) : ℚ_[2]) +
    ((constantCoeff L : ℤ_[2]) : ℚ_[2]) / 2

/-- Binary digits recovered from consecutive finite approximations. -/
def digit (u : ℤ_[2]) (n : ℕ) : ℕ :=
  (u.appr (n + 1) - u.appr n) / 2 ^ n

/-- The lift of a 2-adic integer obtained by replacing 2 by `X` in its binary expansion. -/
def binaryLift (u : ℤ_[2]) : PowerSeries ℤ_[2] := mk fun n ↦ digit u n

/-- Convert an additive exponent modulo 2 into the corresponding sign. -/
def sign (e : ZMod 2) : ℤ := (-1) ^ e.val

/-- Residue computed with the ordinary Laurent expansion at `X = 0`. -/
def residueAtOrigin (L : PowerSeries ℚ_[2]) : ℚ_[2] :=
  let X : PowerSeries ℚ_[2] := PowerSeries.X
  let regularPart := (1 - X) ^ 2 * (2 - X)⁻¹
  (HahnSeries.single (-1 : ℤ) (1 : ℚ_[2]) *
      (↑(regularPart * L) : LaurentSeries ℚ_[2]) +
    (↑(C (1 / 2 : ℚ_[2]) * L : PowerSeries ℚ_[2]) : LaurentSeries ℚ_[2])).coeff 0

theorem main :
    (((1 + rootLift) ^ 2 - 1) * (1 - X) ^ 2 : PowerSeries ℤ_[2]) = X * (2 - X) ∧
    IsHenniartSeries (fun i ↦ (geometricInverse i : ℚ_[2])) ∧
    (∀ i, 2 * geometricInverse i - geometricInverse (i - 1) =
      if i = 0 then 1 else 0) ∧
    (∀ n : ℕ, originInverse n = ((2 : ℚ_[2])⁻¹) ^ (n + 1)) ∧
    ¬ IsHenniartSeries originInverse ∧
    (∀ c, correction 1 1 c = 0) ∧
    (∀ (L : PowerSeries ℤ_[2]), constantCoeff L = 0 →
      Summable (fun j : ℕ ↦ geometricInverse (Int.negSucc j) *
        coeff (j + 2) ((1 - X) ^ 2 * L)) ∧
      (∀ c, henniartResidue c L = (integralResidue L : ℚ_[2])) ∧
      PadicInt.toZMod (integralResidue L) = PadicInt.toZMod (coeff 2 L)) ∧
    ∀ u : ℤ_[2]ˣ,
      let f := (binaryLift (u : ℤ_[2])).map PadicInt.Coe.ringHom
      let a := digit (u : ℤ_[2]) 1
      let b := digit (u : ℤ_[2]) 2
      (∀ n, digit (u : ℤ_[2]) n < 2) ∧
      HasSum (fun n : ℕ ↦ (digit (u : ℤ_[2]) n : ℤ_[2]) * 2 ^ n) (u : ℤ_[2]) ∧
      henniartLog f = logOf f - C (1 / 2 : ℚ_[2]) * expand 2 (by decide) (logOf f) ∧
      residueAtOrigin (henniartLog f) = (a : ℚ_[2]) / 2 ∧
      ∃ (L : PowerSeries ℤ_[2]) (e : ℤ_[2]),
        L.map PadicInt.Coe.ringHom = henniartLog f ∧
        (e : ℚ_[2]) = (((u : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) / 8 ∧
        (∀ c, henniartResidue c L = (integralResidue L : ℚ_[2])) ∧
        PadicInt.toZMod (integralResidue L) = (a : ZMod 2) + b ∧
        PadicInt.toZMod (integralResidue L) = PadicInt.toZMod e ∧
        sign (PadicInt.toZMod (integralResidue L)) = sign (PadicInt.toZMod e) := by
  sorry

end

end OMA.S_mo_475177
