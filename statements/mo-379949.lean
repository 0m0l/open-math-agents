import Mathlib

namespace OMA.S_mo_379949

def IsMoorePenrose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (X : Matrix n m ℂ) : Prop :=
  A * X * A = A ∧
  X * A * X = X ∧
  Matrix.conjTranspose (A * X) = A * X ∧
  Matrix.conjTranspose (X * A) = X * A

theorem main : ∀ {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (B : Matrix m r ℂ) (C : Matrix r n ℂ),
    IsUnit (Matrix.det (Matrix.conjTranspose B * B)) →
    IsUnit (Matrix.det (C * Matrix.conjTranspose C)) →
    IsMoorePenrose (B * C)
      (Matrix.conjTranspose C * (C * Matrix.conjTranspose C)⁻¹ *
        (Matrix.conjTranspose B * B)⁻¹ * Matrix.conjTranspose B) := by sorry

end OMA.S_mo_379949
