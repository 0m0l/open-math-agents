import Mathlib

/-!
# Role of nontrivial component groups in Springer Correspondence?

Source: https://mathoverflow.net/questions/18190
Credit: @TeranUpchurch

Question (MathOverflow 18190): In the Springer correspondence, irreducible
representations of the Weyl group are parametrized by pairs `(u, φ)` where `u`
is a unipotent element and `φ` is an irreducible representation of the component
group `A(u)` occurring in the top cohomology of the Springer fiber. The
question asks about the role of nontrivial component groups: which pairs occur,
and how does `A(u)` act? The page has no answers; expert comments converge on
the corrected top-degree statement: `A(u)` permutes the top-dimensional
irreducible components of the Springer fiber, hence acts by permutations on the
top cohomology `H^{2d}(B_u)` with basis indexed by those components; lower
cohomology need not be permuted, not all pairs `(u, φ)` occur, and the trivial
pair `(u, 1)` does occur (an invariant vector).

Mathematical formulation and reading choices (all built directly from Mathlib):
* Mathlib has no Springer fibers, Weyl group representations, or component
  groups of centralizers. The statement below is the finite-level permutation
  mechanism asserted in the comments: a finite group `A` acting on a finite
  nonempty set `Ω` (the top-dimensional components) acts on the finitely
  supported functions `Ω →₀ ℚ` by permuting basis vectors, and this permutation
  representation has a nonzero invariant vector (the constant vector `∑ i, e_i`,
  corresponding to the trivial pair).
* Precisely, for a group `A` and a finite nonempty type `Ω` with an `A`-action,
  `main` asserts: (1) for every `a : A` and `i : Ω`, the basis vector at `i` is
  sent by `a` (via `Finsupp.mapDomain (a • ·)`) to the basis vector at `a • i`;
  and (2) there is a nonzero vector in `Ω →₀ ℚ` fixed by every `a`.
* The geometric identification of `Ω →₀ ℚ` with top Springer-fiber cohomology,
  the Weyl group action, the Springer correspondence itself, and lower-degree
  cohomology are not formalized; nothing about them is claimed.
-/

namespace OMA.S_mo_18190

/-- MathOverflow 18190 (finite-level top-degree permutation mechanism from the
expert comments on the page): a finite group acting on a finite nonempty set
permutes the corresponding basis vectors in finitely supported functions over
`Q`, and the resulting permutation representation has a nonzero invariant
vector. -/
theorem main :
    ∀ (A Ω : Type) [Group A] [Finite Ω] [Nonempty Ω] [MulAction A Ω],
      (∀ (a : A) (i : Ω), Finsupp.mapDomain (fun j => a • j) (Finsupp.single i (1 : ℚ)) =
        Finsupp.single (a • i) 1) ∧
      (∃ v : Ω →₀ ℚ, v ≠ 0 ∧ ∀ a : A, Finsupp.mapDomain (fun j => a • j) v = v) := by
  sorry

end OMA.S_mo_18190
