import OMAStatements.S_mo_439646

-- Reduction mo-439646.R1 of Infinite tamely ramified $p$-extensions of $\mathbb{Q}$ contain infinite unramified subextensions?
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the prime parameter into p = 2 and odd primes.

namespace OMA.R_mo_439646_R1

open OMA.S_mo_439646

/-- H1: the full question for the prime p = 2. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L],
    IsPExtension 2 L → IsTamelyRamified L → IsUnramifiedOutsideFiniteSet L →
    ¬ FiniteDimensional ℚ L →
      ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (K : IntermediateField ℚ L)
        (h : F ≤ K), IsInfinitePExtension 2 h ∧ IsEverywhereUnramified F K

/-- H2: the full question for odd primes p. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ (L : Type) [Field L] [Algebra ℚ L],
    IsPExtension p L → IsTamelyRamified L → IsUnramifiedOutsideFiniteSet L →
    ¬ FiniteDimensional ℚ L →
      ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (K : IntermediateField ℚ L)
        (h : F ≤ K), IsInfinitePExtension p h ∧ IsEverywhereUnramified F K

theorem main : H1 → H2 → type_of% @OMA.S_mo_439646.main := by
  intro h1 h2 p hp L _ _ hpe htr hfun hinf
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact h1 L hpe htr hfun hinf
  · exact h2 p hp hodd L hpe htr hfun hinf

end OMA.R_mo_439646_R1
