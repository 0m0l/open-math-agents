import Mathlib

/-!
# Cyclotomic fields are monogenic

Source: https://en.wikipedia.org/wiki/Algebraic_number_field#Bases_for_number_fields (listed on
Wikipedia's *List of unsolved problems in mathematics*: characterize all algebraic number fields
that have a power basis, i.e. whose ring of integers is `ℤ[α]` for a single element `α`).

Conventions: `CyclotomicField n ℚ` is Mathlib's `n`-th cyclotomic field (the splitting field of the
`n`-th cyclotomic polynomial over `ℚ`), `NumberField.RingOfIntegers K` is its ring of integers, and a
`PowerBasis ℤ R` is a `ℤ`-basis of `R` of the form `1, α, …, α^(d-1)`.

Claim stated here: for every `n ≥ 1` the ring of integers of the `n`-th cyclotomic field has a
power basis over `ℤ` whose generator is a primitive `n`-th root of unity and whose length is
Euler's totient `φ(n)`; in other words `𝓞(ℚ(ζₙ)) = ℤ[ζₙ]`.

Credit: @yhay81

Not stated: the general characterization of monogenic number fields asked for by the source,
which remains open. This is the classical infinite family of monogenic fields (cyclotomic fields).
-/

namespace OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis

theorem main : ∀ n : ℕ, 0 < n →
    ∃ pb : PowerBasis ℤ (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      IsPrimitiveRoot (pb.gen : CyclotomicField n ℚ) n ∧ pb.dim = n.totient := by
  sorry

end OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis
