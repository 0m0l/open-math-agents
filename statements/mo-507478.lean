import Mathlib

/-!
# Weak contractibility of the space of approximately unitary sequences

Source <https://mathoverflow.net/questions/507478>

Index the matrices from size one by using size n + 1 at index n. Store each
matrix divided by the square root of its size in Mathlib's ℓ∞ of Frobenius
normed matrix spaces. Its sup norm is the uniform metric from the question
in normalized Hilbert-Schmidt distance. Operator norm at most one implies
normalized Hilbert-Schmidt norm at most one, so every sequence of contractions
fits in this ambient space.

The two defects are measured in normalized Hilbert-Schmidt norm and tend to
zero along the ordinary limit. Weak contractibility means the space is
nonempty and each of its homotopy groups is a singleton at every base point.
The zeroth homotopy type records path components.
-/

namespace OMA.S_mo_507478

open Filter
open scoped ENNReal Matrix.Norms.Frobenius Topology

abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

noncomputable abbrev MatrixSequences := lp Mat ∞

noncomputable def matrixAt (x : MatrixSequences) (n : ℕ) : Mat n :=
  Real.sqrt ((n : ℝ) + 1) • x n

def IsApproximatelyUnitary (x : MatrixSequences) : Prop :=
  (∀ (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))),
      ‖(matrixAt x n).toEuclideanLin v‖ ≤ ‖v‖) ∧
    Tendsto (fun n =>
      ‖(matrixAt x n).conjTranspose * matrixAt x n - 1‖ / Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 0) ∧
    Tendsto (fun n =>
      ‖matrixAt x n * (matrixAt x n).conjTranspose - 1‖ / Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 0)

abbrev ApproximatelyUnitarySequences := {x : MatrixSequences // IsApproximatelyUnitary x}

theorem main :
    Nonempty ApproximatelyUnitarySequences ∧
      ∀ (x : ApproximatelyUnitarySequences) (k : ℕ),
        Subsingleton (HomotopyGroup.Pi k ApproximatelyUnitarySequences x) := by sorry

end OMA.S_mo_507478
