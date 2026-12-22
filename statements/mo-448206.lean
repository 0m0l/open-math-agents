import Mathlib

/-!
The lift question with the rank requirement expressed as arbitrarily large, uniformly over ordinary j-invariants as the prime increases. Specialization is evaluation of the nonconstant rational j-invariant at a point where it is defined.

Source: https://mathoverflow.net/questions/448206
-/

namespace OMA.S_mo_448206

open scoped BigOperators Classical

/-- In characteristic p an ordinary elliptic curve over the prime field has trace nonzero modulo p. -/
def IsOrdinaryJ (p : ℕ) [Fact p.Prime] (j : ZMod p) : Prop :=
  ∃ (W : WeierstrassCurve (ZMod p)) (elliptic : W.IsElliptic),
    letI := elliptic
    W.j = j ∧ Nat.card W.toAffine.Point % p ≠ 1

def HasLift (p : ℕ) [Fact p.Prime] (r : ℕ) (j : ZMod p) : Prop :=
  ∃ (W : WeierstrassCurve (RatFunc (ZMod p))) (elliptic : W.IsElliptic),
    letI := elliptic
    (∀ a : ZMod p, W.j ≠ algebraMap (ZMod p) (RatFunc (ZMod p)) a) ∧
    (∃ t : ZMod p, W.j.denom.eval t ≠ 0 ∧ W.j.num.eval t / W.j.denom.eval t = j) ∧
    ∃ points : Fin r → W.toAffine.Point,
      Function.Injective (fun coefficients : Fin r → ℤ => ∑ i, coefficients i • points i)

theorem main :
    ∀ r : ℕ, ∃ P : ℕ, ∀ (p : ℕ) (prime : p.Prime), P ≤ p →
      letI : Fact p.Prime := ⟨prime⟩
      ∀ j : ZMod p, IsOrdinaryJ p j → HasLift p r j := by
  sorry

end OMA.S_mo_448206
