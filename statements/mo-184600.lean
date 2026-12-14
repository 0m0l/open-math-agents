import Mathlib

namespace OMA.S_mo_184600

open IsDedekindDomain
open scoped NumberField

/-- The field obtained by adjoining the nth roots of unity to ℚₚ in its algebraic closure. -/
noncomputable def localCyclotomic (p n : ℕ) [Fact p.Prime] :
    IntermediateField (Padic p) (PadicAlgCl p) :=
  IntermediateField.adjoin (Padic p) {z : PadicAlgCl p | z ^ n = 1}

/-- A number field is unramified at every finite rational prime distinct from ℓ. -/
def unramifiedOutside (ℓ : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ ℓ →
    Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span ({(q : ℤ)} : Set ℤ))

/--
MathOverflow question by shenghao at https://mathoverflow.net/questions/184600.

The third paragraph takes F = ℚ(μₙ) when n is a power of ℓ. This field is finite Galois over ℚ,
is unramified at the other finite primes, and has a completion above p equal to ℚₚ(μₙ).

The opening sentence requires distinct primes p and ℓ. The third paragraph allows any n
prime to p in the completion condition, so powers of ℓ include ℓ⁰ = 1. The opening paragraph
and the asker's first comment allow ramification at infinity. For a finite Galois number
field, the finite-prime unramified condition expresses membership in Kℓ after embedding in
the algebraic closure of ℚ. The third paragraph asks for some prime above p, represented
by a height-one prime of the ring of integers lying over (p). Its equality of completions
is expressed by a continuous ℚ-algebra isomorphism. This fixes ℚₚ by continuity and the
density of ℚ in ℚₚ.

PARI/GP computed the field discriminant and the primes above p for (p, ℓ, k)
equal to (3, 2, 0), (3, 2, 1), (3, 2, 3), (2, 3, 2), (7, 3, 1), and (2, 7, 1).
The only possible discriminant prime was ℓ. The ramification indices at p were all one,
and the residue degrees agreed with the degrees of the factors of Φₙ modulo p and the
multiplicative order of p modulo n, with degree one for n = 1.

Not stated here: the full decomposition group question and the realization for general n
prime to p remain open in the thread. The proposed polynomial method, the variant for
arbitrary N, and the function-field analogue are outside the stated cyclotomic case.
-/
theorem main : ∀ (p ℓ k : ℕ) [Fact p.Prime], ℓ.Prime → p ≠ ℓ →
    let F := CyclotomicField (ℓ ^ k) ℚ
    IsGalois ℚ F ∧ unramifiedOutside ℓ F ∧
      ∃ v : HeightOneSpectrum (𝓞 F),
        v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) ∧
        Nonempty (v.adicCompletion F ≃A[ℚ] localCyclotomic p (ℓ ^ k)) := by
  sorry

end OMA.S_mo_184600
