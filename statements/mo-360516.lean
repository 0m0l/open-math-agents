import Mathlib

/-!
# Combinatorial proof of invertibility of a symmetric matrix associated to the ring of matrices over a finite field

Source: https://mathoverflow.net/questions/360516
Credit: @bry789123-star

For a finite field `F` with `q` elements and `A, B` in `M_n(F)` the post defines
`L_{A,B} = q ^ (n * dim Fix(AB))`, where `Fix(X)` is the eigenspace of `X` for the
eigenvalue `1`, and notes that `L_{A,B}` is also the number of matrices `C` with
`ABC = C`. That equality of the two descriptions is what is stated here.
The post's actual question (a combinatorial proof that the matrix `L` is invertible
over the rationals) is not what is stated here.
-/

namespace OMA.S_mo_360516

theorem main : ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
    Nat.card {C : Matrix (Fin n) (Fin n) F // A * B * C = C} =
      Nat.card F ^ (n * Module.finrank F (Module.End.eigenspace (Matrix.toLin' (A * B)) 1)) := by
  sorry

end OMA.S_mo_360516
