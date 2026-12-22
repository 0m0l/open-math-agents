import Mathlib

/-!
# Affine changes of variable on rational quotients

Source: https://mathoverflow.net/questions/334950

Part (3). Rational representatives are equivalent modulo a rational period
when their difference is an integer multiple of the period. The affine
map takes this relation for period r to the relation for period αr,
so the summand on the target quotient can be pulled back to the source.
The sum is transported with no factor. We explicitly require summability
so that the displayed sum has the ordinary meaning of an unordered sum.

For subdivision, the map from the quotient by (q*s)ℤ to the quotient by sℤ
identifies the q lifts of each class. The theorem also characterizes these
lifts: fixing a representative y, each lift is uniquely represented by
y + k*s for an integer 0 ≤ k < q. This is why the proposed double sum over
the finer quotient counts each coarse term q² times, when the coarse series
is absolutely summable.
-/

namespace OMA.S_mo_334950

def modPeriod (r : ℚ) (x y : ℚ) : Prop := ∃ k : ℤ, x = y + k * r

def RationalMod (r : ℚ) := Quot (modPeriod r)

def quotientClass (r x : ℚ) : RationalMod r := Quot.mk _ x

theorem main :
    (∀ (r α β : ℚ), α ≠ 0 →
      ∃ e : RationalMod r ≃ RationalMod (α * r),
        (∀ x : ℚ, e (quotientClass r x) = quotientClass (α * r) (α * x + β)) ∧
        (∀ f : RationalMod (α * r) → ℂ, Summable f →
          (∑' x, f (e x)) = ∑' y, f y)) ∧
    (∀ (s : ℚ), s ≠ 0 → ∀ (q : ℤ), 0 < q → ∀ x y : ℚ,
      modPeriod s x y ↔ ∃! k : ℤ, 0 ≤ k ∧ k < q ∧
        modPeriod ((q : ℚ) * s) x (y + k * s)) := by
  sorry

end OMA.S_mo_334950
