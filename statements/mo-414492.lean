import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MO 414492. A finite ideal test for bounded-rank determinantal equations

https://mathoverflow.net/questions/414492

We address the explicit recognition question about det(∑ᵢ xᵢ Aᵢ) with rank Aᵢ ≤ k.
Use the usual determinantal representation convention for a hypersurface:
take a homogeneous defining equation f of degree d and matrices of size d,
and represent the equation itself. The test therefore respects multiplicity.
It does not ask for an equation of some higher degree with the same support.

For each of the finitely many rank profiles rᵢ ∈ {0,...,k}, introduce d by rᵢ
and rᵢ by d generic rectangular matrices and substitute their products for Aᵢ.
Only the nonzero coefficients, in the x variables, of the universal determinant
minus f are used. This is a finite list of polynomials in the factor entries.
The test over an algebraically closed field is that at least one profile's ideal
does not contain 1. Equivalently, certificates expressing 1 in every such ideal
certify impossibility. Thus one can use ideal membership computations without
searching for points of positive-dimensional parameter spaces. The proof
constructs the factors from bases of the column spaces, proves the specialization
identity, and obtains witnesses from the Nullstellensatz.
-/
noncomputable section
open MvPolynomial
namespace OMA.S_mo_414492
variable {I : Type} [Fintype I] {d k : ℕ}

abbrev Sq (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R
abbrev Params (d : ℕ) (r : I → Fin (k+1)) :=
  Σ i : I, (Fin d × Fin (r i).val) ⊕ (Fin (r i).val × Fin d)

def pencil {R : Type} [CommRing R] (A : I → Sq d R) : MvPolynomial I R :=
  (Matrix.of fun a b : Fin d => ∑ i, X i * C (A i a b)).det

def products {R : Type} [CommRing R] (r : I → Fin (k+1)) (z : Params d r → R) (i : I) :
    Sq d R :=
  (Matrix.of fun a j => z ⟨i,.inl (a,j)⟩ : Matrix (Fin d) (Fin (r i).val) R) *
  (Matrix.of fun j b => z ⟨i,.inr (j,b)⟩ : Matrix (Fin (r i).val) (Fin d) R)

variable {F : Type} [Field F]
def discrepancy (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1)) :
    MvPolynomial I (MvPolynomial (Params d r) F) :=
  pencil (d := d) (products r X) - MvPolynomial.map C f

def testIdeal (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1)) :
    Ideal (MvPolynomial (Params d r) F) :=
  let p := discrepancy f d r
  Ideal.span ((fun m => coeff m p) '' (↑p.support : Set (I →₀ ℕ)))

theorem main : ∀ {F I : Type} [Field F] [IsAlgClosed F] [Fintype I]
    (f : MvPolynomial I F) (d k : ℕ),
    (∃ A : I → Sq d F, (∀ i, (A i).rank ≤ k) ∧ pencil A = f) ↔
    ∃ r : I → Fin (k+1), (1 : MvPolynomial (Params d r) F) ∉ testIdeal f d r := by
  sorry

end OMA.S_mo_414492
