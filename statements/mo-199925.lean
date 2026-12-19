import Mathlib

namespace OMA.S_mo_199925

noncomputable section

abbrev Rows (r n : ℕ) := Fin r → Fin n
abbrev Generators (r n : ℕ) := Rows r n × Fin r
abbrev Variables (r n : ℕ) := Option (Fin n × Fin r)

def genericMatrix (K : Type*) [Field K] (r n : ℕ) :
    Matrix (Fin n) (Fin r) (MvPolynomial (Variables r n) K) :=
  Matrix.of fun a j => MvPolynomial.X (some (a, j))

/-- The extra variable keeps the Plücker generators homogeneous even at rank zero. -/
def genericMinor (K : Type*) [Field K] {r n : ℕ} (I : Rows r n) :
    MvPolynomial (Variables r n) K :=
  MvPolynomial.X none * ((genericMatrix K r n).submatrix I id).det

/-- The homogeneous coordinate ring of the Plücker image, as the algebra generated
by the maximal minors of the generic matrix with a common homogeneous factor. -/
def PluckerRing (K : Type*) [Field K] (r n : ℕ) :=
  Algebra.adjoin K (Set.range (genericMinor K (r := r) (n := n)))

def p (K : Type*) [Field K] {r n : ℕ} (I : Rows r n) : PluckerRing K r n :=
  ⟨genericMinor K I, Algebra.subset_adjoin ⟨I, rfl⟩⟩

/-- The columns are the Cramer vectors obtained by replacing one row in a minor. -/
def generators (K : Type*) [Field K] (r n : ℕ) :
    Matrix (Fin n) (Generators r n) (PluckerRing K r n) :=
  Matrix.of fun a g => p K (Function.update g.1 g.2 a)

/-- The relations are indexed by a minor and a generator. Their coefficients all
have Plücker degree one. -/
def relations (K : Type*) [Field K] (r n : ℕ) :
    Matrix (Generators r n) (Rows r n × Generators r n) (PluckerRing K r n) :=
  Matrix.of fun h (I, g) =>
    p K I * (if h = g then 1 else 0) -
      ∑ j : Fin r, generators K r n (I j) g * (if h = (I, j) then 1 else 0)

/-- The relation matrix maps free generators of degree two to free generators of
degree one. Its cokernel presents the tautological subbundle. The generator matrix
maps those degree-one generators to the trivial module in degree zero. Its cokernel
presents the tautological quotient of the trivial bundle.
The chart conditions are over all base algebras. Setting a Plücker coordinate to
one describes the standard degree-zero projective chart for that coordinate. -/
theorem main :
    ∀ (K : Type*) [Field K] (r n : ℕ), r ≤ n →
      generators K r n * relations K r n = 0 ∧
      ∀ (B : Type*) [CommRing B] [Algebra K B] (I : Rows r n),
        (∀ A : Matrix (Fin n) (Fin r) B, A.submatrix I id = 1 →
          ∃! f : PluckerRing K r n →ₐ[K] B,
            (∀ J : Rows r n, f (p K J) = (A.submatrix J id).det) ∧
            ((generators K r n).map f).submatrix id (fun j => (I, j)) = A) ∧
        ∀ (f : PluckerRing K r n →ₐ[K] B), f (p K I) = 1 →
          let G := (generators K r n).map f
          let D := (relations K r n).map f
          let A : Matrix (Fin n) (Fin r) B := G.submatrix id (fun j => (I, j))
          A.submatrix I id = 1 ∧
          (∀ J : Rows r n, (A.submatrix J id).det = f (p K J)) ∧
          LinearMap.ker G.mulVecLin = LinearMap.range D.mulVecLin ∧
          LinearMap.range G.mulVecLin = LinearMap.range A.mulVecLin := by sorry

end

end OMA.S_mo_199925
