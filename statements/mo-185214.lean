import Mathlib
/-! # Annihilator of the highest weight vector in a finite-dimensional representation
https://mathoverflow.net/questions/185214

For adjacent simple lowering operators x,y in type A₂ the Serre relation
says that z = y*x-x*y commutes with y. The following mixed words therefore
belong to the highest vector's left ideal (even using only the y generator).
-/
namespace OMA.S_mo_185214
 theorem main : ∀ (A : Type*) [Ring A] [Algebra ℂ A] (x y : A)
    (hs : y * (y*x-x*y) = (y*x-x*y)*y) (I : Ideal A) (b : ℕ),
    y^(b+1) ∈ I → ∀ k : ℕ, y^(b+k+1)*x^k ∈ I := by sorry
end OMA.S_mo_185214
