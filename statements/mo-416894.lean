import Mathlib

/-!
# A question about t-structures in derived category

Source: https://mathoverflow.net/questions/416894 (Sun YongLiang, 24 February 2022)
Credit: @sobrien032

Question. Let R be a ring and $_{R}P$ be a projective module, my question is whether $P^{\perp_{>0}}:=\{X\in D(R)|Hom(P,X[i])=0, i>0\}$ is an aisle i.e.  if $(P^{\perp_{>0}}, (P^{\perp_{>0}})^{\perp}[1])$ is a t-structure in D(R)

`main` states the affirmative answer.

Conventions:
* `R` is an associative unital ring and need not be commutative.
  `ModuleCat R` consists of left modules and `Module.Projective R P` imposes
  projectivity with no finiteness or generator condition.
* `DerivedCategory (ModuleCat R)` is the unbounded derived category of
  cochain complexes. The single functor in degree zero places `P` in that
  degree. Mathlib's shift by `i : ℤ` uses the cohomological convention
  `H^j(X[i]) = H^(j+i)(X)`. Hom vanishing says every such morphism is zero.
* Mathlib's `t.le 0` and `t.ge 0` are the aisle and coaisle.
  `rightOrthogonal` is the unshifted ordinary right orthogonal.
  `ObjectProperty.shift (-1)` tests membership after shifting an object
  by `-1`, so it describes the class of objects obtained by shifting members
  of the right orthogonal by `[1]`.
* The module and complex carriers range over a universe containing the ring.
  Mathlib's standard construction selects a model of the derived category.
  The full assertion is formalized.
-/

namespace OMA.S_mo_416894

open CategoryTheory
universe u v

/-- The right orthogonal to the degree-zero stalk of `P` in strictly positive shifts. -/
noncomputable def positiveOrthogonal {R : Type u} [Ring R]
    [HasDerivedCategory (ModuleCat.{max u v} R)] (P : ModuleCat.{max u v} R) :
    ObjectProperty (DerivedCategory (ModuleCat.{max u v} R)) :=
  fun X => ∀ i : ℤ, 0 < i →
    ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj P ⟶ X⟦i⟧, f = 0

/-- The class in the question is the aisle of the stated t-structure. -/
theorem main : ∀ (R : Type u) [Ring R] (P : ModuleCat.{max u v} R) [Module.Projective R P],
    letI := HasDerivedCategory.standard (ModuleCat.{max u v} R)
    ∃ t : Triangulated.TStructure (DerivedCategory (ModuleCat.{max u v} R)),
      t.le 0 = positiveOrthogonal P ∧
      t.ge 0 = (positiveOrthogonal P).rightOrthogonal.shift (-1 : ℤ) := by
  sorry

end OMA.S_mo_416894
