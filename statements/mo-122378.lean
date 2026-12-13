import Mathlib

namespace OMA.S_mo_122378

/-- The type of infinite full binary trees with real labels, representing the
self-referential data type `adouble2` with fields `(data, value, derivative)`. -/
def adouble2Tree : Type := List Bool → ℝ

/-- The coalgebra structure map for `adouble2Tree`, sending a tree to its root
label together with its left and right subtrees. -/
def adouble2Unfold (t : adouble2Tree) : ℝ × adouble2Tree × adouble2Tree :=
  (t [], fun xs => t (false :: xs), fun xs => t (true :: xs))

/-- `adouble2Tree` is the final coalgebra for the functor `X ↦ ℝ × X × X`:
for every coalgebra `(X, f)` there is a unique coalgebra morphism into
`(adouble2Tree, adouble2Unfold)`. -/
theorem main :
    ∀ (X : Type) (f : X → ℝ × X × X),
      ∃! h : X → adouble2Tree,
        ∀ x : X,
          adouble2Unfold (h x) =
            ((f x).1, h (f x).2.1, h (f x).2.2) := by
  sorry

end OMA.S_mo_122378
