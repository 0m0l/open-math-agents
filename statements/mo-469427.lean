import Mathlib

/-!
# Zero-dimensional intersections of translates of a regular semisimple class

Source: https://mathoverflow.net/questions/469427 (H. A. Helfgott)
Credit: @treybeathard-jpg

Here is an elimination criterion using the characteristic coefficients
of a generic matrix and its left translates. All the input polynomials
and the elimination test are over K, in arbitrary characteristic. For
each entry one can eliminate the other entries by a lexicographic Gröbner
basis and test whether a nonzero univariate polynomial remains.

Dimension at most zero for an affine algebraic set is expressed as
finiteness of its geometric points over the algebraic closure, independent
of the size of K. We separately test nonemptiness so that the criterion
also works with the convention that the empty variety has dimension −1.
Regular semisimplicity in SLₙ is separability of the characteristic
polynomial. The conjugacy relation uses a determinant-one intertwiner.
-/

namespace OMA.S_mo_469427

open Matrix MvPolynomial

abbrev Entry (n : ℕ) := Fin n × Fin n
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev GroupSL (K : Type*) [Field K] (n : ℕ) := SpecialLinearGroup (Fin n) K

variable {K : Type*} [Field K] {n : ℕ}

/-- The identity for the original class and the inverse left translations otherwise. -/
noncomputable def shift (h : Fin n → GroupSL K n) : Option (Fin n) → Mat K n
  | none => 1
  | some i => ((h i)⁻¹ : GroupSL K n)

def points (g : GroupSL K n) (h : Fin n → GroupSL K n) :
    Set (Entry n → AlgebraicClosure K) :=
  {x | ∀ j : Option (Fin n), ∃ P : Mat (AlgebraicClosure K) n,
    P.det = 1 ∧
    ((shift h j).map (algebraMap K (AlgebraicClosure K)) *
      Matrix.of (fun a b => x (a, b))) * P =
        P * (g : Mat K n).map (algebraMap K (AlgebraicClosure K))}

noncomputable def equations (g : GroupSL K n) (h : Fin n → GroupSL K n)
    (u : Option (Fin n) × Fin (n + 1)) : MvPolynomial (Entry n) K :=
  let Y : Mat (MvPolynomial (Entry n) K) n := Matrix.of fun i j => X (i,j)
  ((shift h u.1).map C * Y).charpoly.coeff u.2.val -
    C ((g : Mat K n).charpoly.coeff u.2.val)

noncomputable def relations (g : GroupSL K n) (h : Fin n → GroupSL K n) :
    Ideal (MvPolynomial (Entry n) K) :=
  Ideal.span (Set.range (equations g h))

theorem main : ∀ {F : Type*} [Field F] {d : ℕ} [NeZero d]
    (g : GroupSL F d) (h : Fin d → GroupSL F d),
    (g : Mat F d).charpoly.Separable →
      ((points g h).Nonempty ↔ relations g h ≠ ⊤) ∧
      ((points g h).Finite ↔ ∀ i : Entry d, ∃ p : Polynomial F, p ≠ 0 ∧
        Polynomial.aeval (X i : MvPolynomial (Entry d) F) p ∈ relations g h) := by
  sorry

end OMA.S_mo_469427
