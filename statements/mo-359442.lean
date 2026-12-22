import Mathlib

/-!
# Detecting independence of two Mordell-Weil points

Source: https://mathoverflow.net/questions/359442
Credit: @marcusbuffett
-/

namespace OMA.S_mo_359442

open scoped BigOperators

/-- Two reductions to cyclic groups of the same prime order detect independence
when multiplication by that prime is injective on the Mordell-Weil group.
The reduction maps may be supplied independently. -/
theorem main : ∀ (F : Type*) [Field F] [Finite F]
    (W : WeierstrassCurve (Polynomial F)),
    let V := W.map (algebraMap (Polynomial F) (RatFunc F))
    ∀ [DecidableEq (RatFunc F)] [V.IsElliptic] (P Q : V.toAffine.Point) (p : ℕ) [Fact p.Prime],
    ∀ (f g : V.toAffine.Point →+ ZMod p),
    (∀ n : ℤ, n • P = 0 → n = 0) →
    (∀ n : ℤ, n • Q = 0 → n = 0) →
    Function.Injective (fun S : V.toAffine.Point => (p : ℤ) • S) →
    f P * g Q - f Q * g P ≠ 0 →
    ∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0 := by
  sorry

end OMA.S_mo_359442
