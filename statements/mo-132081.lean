import Mathlib

/-!
# Flattening techniques of Raynaud and Gruson

MathOverflow question by stwjdlxs at https://mathoverflow.net/questions/132081.
Lean statement credit @evnsnclr.

A flat algebra of topologically finite type over an adic valuation ring with a finitely
generated ideal of definition is of topologically finite presentation.

The opening assumption on the adic valuation ring uses the complete, separated convention
for the topology defined by powers of the ideal of definition `I`. This is the convention
for valuation rings in Bosch, Lectures on Formal and Rigid Geometry, §7.3, class (V).
The opening assumption that `R` is an adic valuation ring with a finitely generated
ideal of definition follows Bosch (2008), §2.3, class (V), which requires `R` to be
free of `I`-torsion. For a valuation domain this is equivalent to `I ≠ ⊥`.
https://www.uni-muenster.de/IVV5WS/WebHop/user/weckerm/heft378.pdf#page=131
The restricted power series algebra in the question is the `I`-adic completion of the
polynomial algebra in `n` variables, as in the same section. The variable count ranges over
finite sets, including the empty set.
The quotient in the question carries the topology defined by powers of the extended ideal `I`. An `R`-algebra
isomorphism preserves these powers in both directions, so `AlgEquiv` suffices to express
the presentation. The question allows an arbitrary ideal for finite type and asks for a
presentation by a finitely generated ideal. Flatness means flatness as an `R`-module.

Not stated here: The requests for a proof idea and an explanation of the flatness condition
are expository. The theorem states the displayed claim.

As a small check, evaluation at 1 over the discrete field with three elements and
evaluation at 2, 2, and 3 over the DVR reductions modulo 4, 8, and 9, respectively,
were enumerated through degree 3. In each case the kernel agreed with the multiples of
the linear evaluation relation by polynomials of degree at most 2.

The reference suggested in the thread leads to the result stated in Bosch, §7.3,
Theorem 4, applied to the quotient as a module over the restricted power series algebra.
https://math.bu.edu/people/yangzhe/Bosch_FormalRigidGeometry.pdf#page=165
-/

namespace OMA.S_mo_132081

/-- Restricted power series over `R` in `n` variables for the `I`-adic topology. -/
abbrev RestrictedPowerSeries {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :=
  AdicCompletion (I.map (algebraMap R (MvPolynomial (Fin n) R))) (MvPolynomial (Fin n) R)

theorem main :
    ∀ {R : Type*} {A : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
      (I : Ideal R) (_ : I.FG) (_ : I ≠ ⊥) [IsAdicComplete I R] [CommRing A] [Algebra R A],
      (∃ (n : ℕ) (J : Ideal (RestrictedPowerSeries I n)),
        Nonempty ((RestrictedPowerSeries I n ⧸ J) ≃ₐ[R] A)) →
      Module.Flat R A →
      ∃ (n : ℕ) (J : Ideal (RestrictedPowerSeries I n)),
        J.FG ∧ Nonempty ((RestrictedPowerSeries I n ⧸ J) ≃ₐ[R] A) := by
  sorry

end OMA.S_mo_132081
