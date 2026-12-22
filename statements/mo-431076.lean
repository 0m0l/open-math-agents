import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace OMA.S_mo_431076

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The parity of the number of shared one bits. -/
def parity {n : ℕ} (d x : Word n) : ZMod 2 :=
  ∑ i, d i * x i

/-- The (unnormalized) real entry of the binary Hadamard matrix. -/
def character {n : ℕ} (d x : Word n) : ℝ :=
  if parity d x = 0 then 1 else -1

/-- The Hadamard outcome weight after conditioning on a uniform fiber. -/
noncomputable def outcome {n : ℕ} (S : Finset (Word n)) (d : Word n) : ℝ :=
  (∑ x ∈ S, character d x)^2 / ((Fintype.card (Word n) : ℝ) * S.card)

/-- The unit inputs below cutoff with square congruent to the measured label. -/
def squareFiber (modulus cutoff label : ℕ) : Finset ℕ :=
  (Finset.range cutoff).filter fun x => Nat.Coprime x modulus ∧ x*x % modulus = label

/-- Binary encoding at a fixed register width. -/
def bits (n x : ℕ) : Word n := fun i => if x.testBit i.val then 1 else 0

/--
The character moments of a conditioned Hadamard sample are the normalized
translation overlaps of its fiber. On two-point fibers the only nonzero weight is
uniform on a parity hyperplane, and the mask depends on the measured square label
even with the restriction to unit inputs below half the modulus. The modulus 21
also exhibits positive mass outside the suggested parity hyperplane for an
unrestricted four-point fiber. These identify exactly what the conditioned
measurement gives for MathOverflow 431076.
-/
theorem main :
    (∀ (n : ℕ) (S : Finset (Word n)), S.Nonempty →
      (∀ d, 0 ≤ outcome S d) ∧ (∑ d, outcome S d) = 1 ∧
      ∀ v : Word n, (∑ d, outcome S d * character d v) =
        ((S.filter fun x => x+v ∈ S).card : ℝ) / S.card) ∧
    (∀ (n : ℕ) (x y d : Word n), x ≠ y →
      outcome {x,y} d =
        if parity d (x+y) = 0 then 2 / (Fintype.card (Word n) : ℝ) else 0) ∧
    (∀ (n : ℕ) (x y v : Word n), x ≠ y →
      ((∀ d, outcome {x,y} d ≠ 0 → parity d v = 0) ↔ v = 0 ∨ v = x+y)) ∧
    (squareFiber 21 21 1 = {1,8,13,20} ∧
      parity (bits 5 16) (bits 5 1 + bits 5 20) = 1 ∧
      outcome ((squareFiber 21 21 1).image (bits 5)) (bits 5 16) = 1/32) ∧
    (squareFiber 21 11 1 = {1,8} ∧ squareFiber 21 11 4 = {2,5} ∧
      bits 5 1 + bits 5 8 ≠ bits 5 2 + bits 5 5 ∧
      ∀ v : Word 5, (∀ d, outcome ((squareFiber 21 11 1).image (bits 5)) d ≠ 0 →
          parity d v = 0) →
        (∀ d, outcome ((squareFiber 21 11 4).image (bits 5)) d ≠ 0 →
          parity d v = 0) → v = 0) := by
  sorry

end OMA.S_mo_431076
