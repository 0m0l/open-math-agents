import Mathlib

/-!
# Does a degree-d sphere self-map exist with infinite fibers over a dense subset?

Source: https://mathoverflow.net/questions/110925 (question asked by Hugo Chapdelaine)
Credit: @EHRobinson

For every positive dimension `n` and every integer degree `d ≥ 2`, there is a
continuous self-map of the `n`-sphere with degree `d` and infinite fibers over
every point of some dense subset of the sphere.

Reading used here: the affirmative existence claim in Q1. The dimension is
positive, as implicit in the construction of maps of arbitrary degree in the
question. Degrees at least two are represented by natural numbers. Degree `d`
means that the induced endomorphism of integral singular homology in dimension
`n` is `d` times the identity. The sphere is Mathlib's Euclidean `TopCat.sphere n`.

Not stated here: a construction of the map, or Q2's unspecified notion of a
natural average of local degrees over an infinite fiber.
-/

namespace OMA.S_mo_110925

open CategoryTheory

theorem main :
    ∀ n : ℕ, 0 < n → ∀ d : ℕ, 2 ≤ d →
      ∃ f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n,
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map f =
            d • 𝟙 (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} n)) ∧
        ∃ X : Set (TopCat.sphere.{0} n), Dense X ∧
          ∀ x ∈ X, Set.Infinite {y : TopCat.sphere.{0} n | f y = x} := by
  sorry

end OMA.S_mo_110925
