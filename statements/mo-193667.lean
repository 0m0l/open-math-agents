import Mathlib

namespace OMA.S_mo_193667

/-- The parity of the coefficient in an even supermatrix. -/
def entryParity {ι : Type*} (p : ι → Bool) (i j : ι) : Bool := xor (p i) (p j)

/-- Supertranspose, with the minus on the lower-left block of the result. -/
def superTranspose {ι R : Type*} [Ring R] (p : ι → Bool) (A : Matrix ι ι R) :
    Matrix ι ι R := fun i j => if p i && !(p j) then -A j i else A j i

/-- Title: Orthosymplectic group, matrix representations.
Source: https://mathoverflow.net/questions/193667

Over a supercommutative coefficient algebra (in particular a real Grassmann
algebra), the form-preserving even supermatrices give a group. The matrix `J`
is the form, which for `OSp(n,m|2k)` is the block diagonal form with signature
matrix `diag(1_n,-1_m)` and standard symplectic matrix. The assertion works for
arbitrary forms. An odd Lie algebra generator is used with an odd coefficient,
so its off-diagonal entries have odd parity and the resulting supermatrix is
even. For such nilpotent Lie algebra matrices (and, more generally, any nilpotent
even matrix satisfying the infinitesimal form equation), the finite matrix
exponential gives a point of the group and exponentiating its negative gives
the inverse. -/
theorem main : ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R]
    (p : ι → Bool) (grade : Bool → Submodule ℚ R),
    (1 : R) ∈ grade false →
    (∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b → x * y ∈ grade (xor a b)) →
    (∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b →
      x * y = if a && b then -(y * x) else y * x) →
    ∀ (J : Matrix ι ι R), ∃ G : Subgroup (Matrix ι ι R)ˣ,
      (∀ u : (Matrix ι ι R)ˣ, u ∈ G ↔
        (∀ i j, (↑u : Matrix ι ι R) i j ∈ grade (entryParity p i j)) ∧
        (∀ i j, (↑u⁻¹ : Matrix ι ι R) i j ∈ grade (entryParity p i j)) ∧
        superTranspose p (↑u : Matrix ι ι R) * J * (↑u : Matrix ι ι R) = J) ∧
      ∀ X : Matrix ι ι R,
        (∀ i j, X i j ∈ grade (entryParity p i j)) →
        superTranspose p X * J + J * X = 0 →
        IsNilpotent X →
        ∃ u ∈ G, (↑u : Matrix ι ι R) = IsNilpotent.exp X ∧
          (↑u⁻¹ : Matrix ι ι R) = IsNilpotent.exp (-X) := by
  sorry

end OMA.S_mo_193667
