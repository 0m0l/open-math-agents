import Mathlib

namespace OMA.S_mo_217779

open scoped BigOperators

/-- Matrix entries together with a coordinate for the inverse determinant. -/
abbrev Coordinates (m : ℕ) := (Fin m × Fin m) ⊕ Unit

abbrev Equations (K : Type) [Field K] (m : ℕ) :=
  Set (MvPolynomial (Coordinates m) K)

def vanishes {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {m : ℕ} (equations : Equations K m)
    (matrix inverse : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ polynomial ∈ equations,
    MvPolynomial.aeval
      (Sum.elim (fun ij => matrix ij.1 ij.2) (fun _ => inverse.det))
      polynomial = 0

def IsAlgebraicGroup {K : Type} [Field K] {m : ℕ}
    (equations : Equations K m) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R],
    ∃ points : Subgroup (Matrix.GeneralLinearGroup (Fin m) R),
      ∀ g : Matrix.GeneralLinearGroup (Fin m) R,
        g ∈ points ↔ vanishes equations g.val (g⁻¹).val

def extendEquations {K L : Type} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (equations : Equations K m) : Equations L m :=
  MvPolynomial.map (algebraMap K L) '' equations

def GeometricallyIntegral {K : Type} [Field K] {m : ℕ}
    (equations : Equations K m) : Prop :=
  let matrix : Matrix (Fin m) (Fin m)
      (MvPolynomial (Coordinates m) (AlgebraicClosure K)) :=
    fun i j => MvPolynomial.X (Sum.inl (i, j))
  let invertDet := matrix.det * MvPolynomial.X (Sum.inr ()) - 1
  (Ideal.span (insert invertDet (extendEquations (L := AlgebraicClosure K) equations))).IsPrime

def HasSplitTorus {K : Type} [Field K] {m : ℕ}
    (equations : Equations K m) (rank : ℕ) : Prop :=
  ∃ (basis : Matrix.GeneralLinearGroup (Fin m) K)
    (weight : Fin m → Fin rank → ℤ),
    Submodule.span ℤ (Set.range weight) = ⊤ ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin rank → Rˣ),
        let basisR := Matrix.GeneralLinearGroup.map (algebraMap K R) basis
        let diagonal (i : Fin m) : Rˣ := ∏ j : Fin rank, t j ^ (weight i j)
        vanishes equations
          (basisR.val * Matrix.diagonal (fun i => (diagonal i).val) * (basisR⁻¹).val)
          (basisR.val * Matrix.diagonal (fun i => ((diagonal i)⁻¹).val) * (basisR⁻¹).val)

def HasRelativeRank {K : Type} [Field K] {m : ℕ}
    (equations : Equations K m) (rank : ℕ) : Prop :=
  HasSplitTorus equations rank ∧
    ∀ s, HasSplitTorus equations s → s ≤ rank

def IsTangentVector {K : Type} [Field K] {m : ℕ} (equations : Equations K m)
    (x : Matrix (Fin m) (Fin m) K) : Prop :=
  let infinitesimal : Matrix (Fin m) (Fin m) (DualNumber K) :=
    fun i j => TrivSqZeroExt.inr (x i j)
  vanishes equations (1 + infinitesimal) (1 - infinitesimal)

def HasAbsoluteType {K : Type} [Field K] {m n : ℕ} (equations : Equations K m)
    (cartan : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
    let equationsL := extendEquations (L := L) equations
    letI : LieRing (Matrix (Fin m) (Fin m) L) := LieRing.ofAssociativeRing
    HasSplitTorus equationsL n ∧
      ∃ tangent : LieSubalgebra L (Matrix (Fin m) (Fin m) L),
        (∀ x, x ∈ tangent ↔ IsTangentVector equationsL x) ∧
        Nonempty (tangent ≃ₗ⁅L⁆ cartan.transpose.ToLieAlgebra L)

def ListedType (n : ℕ) (cartan : Matrix (Fin n) (Fin n) ℤ) (r : ℕ) : Prop :=
  (3 ≤ n ∧ cartan = CartanMatrix.B n ∧ r = n - 1) ∨
  (3 ≤ n ∧ ∃ j : ℕ, n = 2 * j - 1 ∧ cartan = CartanMatrix.C n ∧ r = j - 1) ∨
  (2 ≤ n ∧ ∃ j : ℕ, n = 2 * j ∧ cartan = CartanMatrix.C n ∧ r = j) ∨
  (5 ≤ n ∧ ∃ j : ℕ, n = 2 * j + 1 ∧ cartan = CartanMatrix.D n ∧ r = j - 1) ∨
  (∃ h : n = 6, h ▸ cartan = CartanMatrix.E₆ ∧ r = 2) ∨
  (∃ h : n = 7, h ▸ cartan = CartanMatrix.E₇ ∧ r = 4)

/--
MathOverflow 217779, asked by thierry stulemeijer.
https://mathoverflow.net/questions/217779

For each non-split type in the edited question, does one group over the rationals
have that type after base change to every non-archimedean local field of characteristic zero?

The final sentence lists the six non-split families and identifies them by
absolute Dynkin type and relative rank. Tits’s tables 4.2 and 4.3 in Reductive groups
over local fields count the B₂ case under C₂ and the D₃ case under A₃.
https://gkorpal.github.io/files/Tits1979.pdf

The question asks for one group defined over the rationals and quantifies over all
non-archimedean local fields of characteristic zero. These fields are precisely
the finite extensions of the p-adic fields as the prime varies, and each has
its canonical rational algebra structure.

A linear algebraic group is presented by equations in a general linear group.
Its points form a subgroup over every commutative base algebra. In characteristic
zero a connected algebraic group is geometrically integral. Its geometric Lie
algebra, described by tangent vectors over dual numbers, identifies its absolute
Dynkin type via the Serre presentation. The presentation uses coroots as rows,
so the listed Mathlib Cartan matrices are transposed before applying it.
The finite splitting extension provides a split torus of the absolute rank and
realizes the split Lie algebra. Relative rank is the largest dimension of a
split torus. A split torus in a general linear group is diagonal in a suitable
basis, with weights that generate its character lattice. These definitions
allow all representatives of the central isogeny class named in the question.

Controls. The first three rank pairs of each classical family and the two
exceptional rank pairs were checked numerically against Tits’s tables 4.3.
The coroot pairings computed from the standard B₃ and C₃ simple roots were
compared with the transposes of Mathlib’s two rank-three matrices.
-/
theorem main :
    ∀ (n : ℕ) (cartan : Matrix (Fin n) (Fin n) ℤ) (r : ℕ),
      ListedType n cartan r →
      ∃ (m : ℕ) (equations : Equations ℚ m),
        IsAlgebraicGroup equations ∧
        ∀ (p : ℕ) (_ : Fact p.Prime) (K : Type) (_ : Field K)
          (_ : Algebra (Padic p) K) (_ : FiniteDimensional (Padic p) K),
          letI : CharZero K := charZero_of_injective_algebraMap
            (algebraMap (Padic p) K).injective
          let equationsK := extendEquations (L := K) equations
          GeometricallyIntegral equationsK ∧
            HasAbsoluteType equationsK cartan ∧ HasRelativeRank equationsK r := by
  sorry

end OMA.S_mo_217779
