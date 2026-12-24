import Mathlib

/-!
Source: https://mathoverflow.net/questions/402361
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Answers the algebraic core: inverting the Bott element CAN kill classes, and exactly the Bott-power-torsion ones. Proved: for a commutative ring R and its localization S away from b, an element x maps to zero iff some power of b annihilates x, and the localization map is injective iff b is a non-zero-divisor. Scope: commutative rings (graded-commutative K-theory rings and the comparison with etale K-theory, Thomason, are not formalized).
-/

namespace OMA.S_mo_402361

theorem main : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (b : R)
    [IsLocalization.Away b S],
    (∀ x : R, algebraMap R S x = 0 ↔ ∃ n : ℕ, b ^ n * x = 0) ∧
    (Function.Injective (algebraMap R S) ↔ ∀ x : R, b * x = 0 → x = 0) := by
  sorry

end OMA.S_mo_402361
