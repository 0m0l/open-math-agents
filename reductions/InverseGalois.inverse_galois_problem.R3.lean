import FormalConjectures.Wikipedia.InverseGalois
import Mathlib

/-!
# Regular-realization and Hilbert-specialization reduction of the Inverse Galois problem

This file splits the Inverse Galois problem over `ℚ` along the standard geometric route.

* `H1` asks that every finite group has a **regular** Galois realization over the rational
  function field `ℚ(t)`: a finite Galois extension `L / ℚ(t)` with group `G` whose algebraic
  constants are exactly `ℚ` (every element of `L` algebraic over `ℚ` is already in the image
  of `ℚ`).
* `H2` is Hilbert's irreducibility (specialization) step: a regular Galois realization over
  `ℚ(t)` specializes at a rational value of `t` to a Galois realization over `ℚ` with the
  same group.

`main` combines them: `H1` supplies a regular realization over `ℚ(t)`, and `H2` descends it
to `ℚ`.  The reduction is independent of the chief-series reduction: it separates the
function-field (geometric) realization problem from the specialization theorem.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R3

open InverseGalois

/-- Every finite group has a regular Galois realization over the rational function field
`ℚ(t)`: a finite Galois extension with group `G` whose algebraic constants are exactly `ℚ`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L) (_ : Algebra ℚ L)
      (_ : IsScalarTower ℚ (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L)) ∧
      ∀ x : L, IsAlgebraic ℚ x → ∃ q : ℚ, algebraMap ℚ L q = x

/-- Hilbert irreducibility specialization: a regular Galois realization over `ℚ(t)` yields a
Galois realization of the same finite group over `ℚ`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L) (_ : Algebra ℚ L)
      (_ : IsScalarTower ℚ (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L)) ∧
      ∀ x : L, IsAlgebraic ℚ x → ∃ q : ℚ, algebraMap ℚ L q = x) →
    IsRealizable ℚ G

theorem main : H1 → H2 → type_of% @InverseGalois.inverse_galois_problem := by
  intro h1 h2 G _ _
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  obtain ⟨r⟩ := (h2 G' (h1 G')).exists_realization
  exact ⟨⟨{ L := r.L
            to_field := r.to_field
            to_algebra := r.to_algebra
            to_isGalois := r.to_isGalois
            iso := e.trans r.iso }⟩⟩

end OMA.R_InverseGalois_inverse_galois_problem_R3
