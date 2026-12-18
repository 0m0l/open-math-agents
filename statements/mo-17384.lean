import Mathlib

/-!
# Geometric interpretation of singular values

Source: https://mathoverflow.net/questions/17384
Credit: @harryxo

The question asks for a description of the image of the unit ℓ¹ ball under
a matrix, in terms of the singular values or other properties of the matrix.

Formalization notes.

* The matrix represents a real linear map from its column coordinate space
  to its row coordinate space.
* The closed unit ℓ¹ ball consists of the vectors whose sum of absolute
  coordinate values is at most one.
* The image is the convex hull of the columns and their negatives, with the
  origin included so the description also covers a matrix with no columns.
-/

namespace OMA.S_mo_17384

open scoped BigOperators

def unitL1Ball (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i, |x i| ≤ 1}

def signedColumns {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  insert 0 (Set.range (fun j i => A i j) ∪ Set.range (fun j i => -A i j))

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.mulVec A '' unitL1Ball n = convexHull ℝ (signedColumns A) := by
  sorry

end OMA.S_mo_17384
