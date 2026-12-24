import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Testing all principal minors under a positive spectrum promise

Source: https://mathoverflow.net/questions/306699 (Gabriel Mitchell)
Credit: @QYshen-0521
The closed statement proposal by @ihor-sokoliuk gives the same reduction
over the rationals for positive sizes.
https://github.com/lefttosolve2/open-math-agents/pull/155918

Suvrit's answer cites G. E. Coxson, "The P-matrix problem is co-NP-complete",
Mathematical Programming 64 (1994), 173–178, doi:10.1007/BF01582570.
The question imposes an extra promise on the spectrum. This theorem gives
an explicit reduction from unrestricted P-matrix recognition to that
promise. It works over any ordered field, including ℚ and ℝ. The output
has size 2n and every eigenvalue is 1. No diagonalizability is assumed.
When det(A + I) is positive, an explicit index set transfers each sign.

Forming the reduction takes a determinant, at most one matrix inversion
and a constant number of matrix operations. On rational inputs this costs
polynomial bit time by exact linear algebra. Thus by Coxson's theorem,
a polynomial bit time algorithm under the promise would imply P = NP.
In a unit-cost arithmetic model a fast test on the promised inputs would
also give a test on unrestricted inputs with this linear algebra overhead.
The formal result is the algebraic reduction. The external complexity
theorem and an unconditional lower bound on arithmetic operations are
outside its scope.
-/

namespace OMA.S_mo_306699
open Matrix
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsOrderedRing K]

def principalMinor (A : Matrix ι ι K) (s : Finset ι) :=
  (A.submatrix (↑) (↑) : Matrix s s K).det

def liftSet (s : Finset ι) : Finset (ι ⊕ ι) :=
  s.image Sum.inl ∪ sᶜ.image Sum.inr

def IsP (A : Matrix ι ι K) : Prop :=
  ∀ s, 0 < principalMinor A s

def doubled (H : Matrix ι ι K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  1 + fromRows H (-H) * fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K)

noncomputable def reduction (A : Matrix ι ι K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  doubled (if 0 < (A + 1).det then (A - 1) * (A + 1)⁻¹ else 1)

end

theorem main : ∀ (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    (reduction A - 1) ^ 2 = 0 ∧
    (reduction A).charpoly = (Polynomial.X - 1) ^ (2 * n) ∧
    (IsP (reduction A) ↔ IsP A) ∧
    (0 < (A + 1).det → ∀ s : Finset (Fin n),
      principalMinor (reduction A) (liftSet s) * (A + 1).det =
        2 ^ n * principalMinor A s) := by
  sorry

end OMA.S_mo_306699
