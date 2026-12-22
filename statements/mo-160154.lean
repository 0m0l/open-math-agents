import Mathlib

/-!
# A matrix algebra `M_n(ℂ)`, `n ≥ 2`, has no unital homomorphism to `ℂ`

Source: https://mathoverflow.net/questions/160154, question body: for a commutative unital
C*-algebra the spectrum is the space of unital homomorphisms `A → ℂ`, but "if we drop the
assumption of being commutative it may happen that there are no such homomorphisms".
Credit: @yhay81

The question states this as a side remark and gives no example. This statement proves it for the
standard noncommutative example, the matrix algebra `M_n(ℂ)` (`Matrix (Fin n) (Fin n) ℂ`, a unital
C*-algebra) with `n ≥ 2`: there is no unital ring homomorphism `M_n(ℂ) → R` into any nontrivial
commutative ring `R`, in particular none into `ℂ`. Ring homomorphisms in Mathlib (`→+*`) preserve
`1`, so they are the question's unital homomorphisms (no continuity or `*`-compatibility is
assumed, which makes the statement stronger).

Not stated: the question's main topic (the definitions of the spectrum of a noncommutative
C*-algebra through pure states or irreducible representations).
-/

namespace OMA.S_mo_160154

/-- For `n ≥ 2` there is no unital ring homomorphism from `M_n(ℂ)` to a nontrivial commutative
ring; in particular none to `ℂ`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (R : Type) [CommRing R] [Nontrivial R],
    IsEmpty (Matrix (Fin n) (Fin n) ℂ →+* R) := by
  sorry

end OMA.S_mo_160154
