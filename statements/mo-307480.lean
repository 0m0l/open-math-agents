import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# A congruence between the class numbers of ℚ(√p) and ℚ(√−p)

Source: https://mathoverflow.net/questions/307480

The question asks for a congruence relation between the ordinary ideal class numbers of
the two fields for odd primes p congruent to 1 modulo 4. The relation here is
h(p) − h(−p) ≡ 1 modulo 2, expressed as an equality of natural remainders without
subtraction. It is asserted for every prime in the requested residue class.
-/

namespace OMA.S_mo_307480

/-- The quadratic ℚ-algebra with generator whose square is d. -/
abbrev Quadratic (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

instance rationalNonsquare (d : ℤ) [h : Fact (¬ IsSquare d)] :
    Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) :=
  ⟨fun r hr => h.out (Rat.isSquare_intCast_iff.mp ⟨r, by simpa [sq, eq_comm] using hr⟩)⟩

instance quadraticNumberField (d : ℤ) [Fact (¬ IsSquare d)] :
    NumberField (Quadratic d) where

/-- The ordinary class number of ℚ(√d). -/
noncomputable def classNumber (d : ℤ) (hd : ¬ IsSquare d) : ℕ :=
  letI : Fact (¬ IsSquare d) := ⟨hd⟩
  Nat.card (ClassGroup (NumberField.RingOfIntegers (Quadratic d)))

theorem main : ∀ (p : ℕ) (hp : p.Prime), p % 4 = 1 →
    classNumber (p : ℤ) (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isSquare % 2 =
      (classNumber (-(p : ℤ))
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isSquare + 1) % 2 := by sorry

end OMA.S_mo_307480
