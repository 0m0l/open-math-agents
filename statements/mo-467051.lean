import Mathlib

/-!
# Dense short vectors with small number-theoretic transforms

Source: https://mathoverflow.net/questions/467051/when-is-the-number-theoretic-transform-of-small-vectors-again-small

We answer the existence and rarity questions for the proposed quarter-modulus
bound and for all transform coordinates. For each power-of-two dimension and
every eligible prime at least 257, we obtain an integer vector of sup norm at
most 255 with more than half its coordinates nonzero. Every coordinate of the
transform at the primitive roots has an integer lift of absolute value at most
one quarter of the modulus. The transform itself is nonzero.
-/

open scoped BigOperators
open Finset

namespace OMA.S_mo_467051

noncomputable section

/-- The number-theoretic transform coefficient at exponent `k`. -/
def transform {p n : ℕ} (ζ : ZMod p) (y : Fin n → ℤ) (k : ℕ) : ZMod p :=
  ∑ i : Fin n, (y i : ZMod p) * ζ ^ (i.val * k)

/-- The shortest integer lift has absolute value at most `p/4`. -/
def QuarterLift {p : ℕ} (a : ZMod p) : Prop :=
  4 * a.valMinAbs.natAbs ≤ p

/-- Integer coordinates on which a vector is nonzero. -/
def support {n : ℕ} (y : Fin n → ℤ) : Finset (Fin n) :=
  univ.filter fun i ↦ y i ≠ 0

theorem main :
    ∀ (p d : ℕ), p.Prime → 257 ≤ p → 2 * 2 ^ d ∣ p - 1 →
    (∃ ζ : ZMod p, IsPrimitiveRoot ζ (2 * 2 ^ d)) ∧
    ∀ ζ : ZMod p, IsPrimitiveRoot ζ (2 * 2 ^ d) →
      ∃ y : Fin (2 ^ d) → ℤ,
        (∀ i, (y i).natAbs ≤ 255) ∧ 2 ^ d / 2 < (support y).card ∧
        (∀ k : (ZMod (2 * 2 ^ d))ˣ, QuarterLift (transform ζ y (k : ZMod (2 * 2 ^ d)).val)) ∧
        (∃ k : (ZMod (2 * 2 ^ d))ˣ, transform ζ y (k : ZMod (2 * 2 ^ d)).val ≠ 0) := by
  sorry

end
end OMA.S_mo_467051
