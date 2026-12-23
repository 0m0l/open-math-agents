import Mathlib

/-!
# Could a non-algebraically closed PAC field be a finite extension of an ordered field?

Source: https://mathoverflow.net/questions/137841
Asked by Lilach Leibovich.
Credit: @evnsnclr

The title and the opening question ask for a field `K` that is PAC and fails to be
algebraically closed, with a formally real field `F` such that `K/F` is finite.
The second sentence identifies the ordered base in the title as formally real,
expressed by `IsFormallyReal F`. The phrase finite extension in that sentence means
finite dimension over `F`, expressed by `Module.Finite F K` for the extension algebra.
The title's non-algebraically closed condition is `¬ IsAlgClosed K`.

For pseudo algebraically closed in the second sentence, the standard convention
is that every geometrically integral variety over `K` has a `K`-rational point.
It suffices to use affine varieties, since such a variety has a nonempty affine open.
Their coordinate rings are finite type `K`-algebras `A` for which the base change
to an algebraic closure of `K` is a domain. A rational point is a `K`-algebra map
`A →ₐ[K] K`. A finite type coordinate ring can be presented in the same universe
as `K` as a quotient of a polynomial ring in finitely many variables.

Not stated here: The second sentence's universal algebraic-closedness assertion
is the logical negation of the existence question in the title.

Controls used exact rational arithmetic. Evaluating `X^2 + 1` at 39 rational
inputs gave no zero, and evaluating at `i` in the Gaussian rationals gave zero.
Evaluating `X^3 - 2` at the 1521 Gaussian rationals with real and imaginary
parts drawn from the same sample gave no zero. These were polynomial sanity
checks. The PAC condition was checked against the coordinate-ring definition.
-/

namespace OMA.S_mo_137841

open scoped TensorProduct

universe u v

def IsPseudoAlgebraicallyClosed (K : Type v) [Field K] : Prop :=
  ∀ (A : Type v) [CommRing A] [Algebra K A] [Algebra.FiniteType K A],
    IsDomain (AlgebraicClosure K ⊗[K] A) → Nonempty (A →ₐ[K] K)

theorem main :
    ∃ (F : Type u) (K : Type v) (_ : Field F) (_ : Field K) (_ : Algebra F K),
      IsFormallyReal F ∧ Module.Finite F K ∧ IsPseudoAlgebraicallyClosed K ∧
        ¬ IsAlgClosed K := by
  sorry

end OMA.S_mo_137841

