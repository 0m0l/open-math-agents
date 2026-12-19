import Mathlib

/-!
# Equations for the affine conormal variety of a lattice ideal

Source: https://mathoverflow.net/questions/181048

On the dense smooth torus of the toric variety, write the ambient coordinates
as `x` and the cotangent coordinates as `y`. Find the nullspace of the integer
lattice using the ordinary bilinear dot product. Each nullspace vector `u`
gives the equation `∑ i, u i * x i * y i = 0`. Adjoin these equations to the
lattice binomials, introduce one extra variable for the inverse of the product
of the coordinates of `x`, then eliminate this variable from the radical.
The result is the full vanishing ideal of the conormal closure. A basis of
the nullspace can be computed by rational row reduction.

The conormal variety is the closure of the conormal bundle over a dense
smooth open set. The open set used here is the intersection with the
coordinate torus, which is the dense smooth torus for the saturated
lattices defining affine toric varieties. The calculation of the vanishing
ideal over this open set also applies to arbitrary lattice ideals.
-/

namespace OMA.S_mo_181048

open MvPolynomial
open scoped BigOperators

abbrev Cot (n : ℕ) := Fin n ⊕ Fin n

noncomputable def latticeBinomial {n : ℕ} (a b : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℂ :=
  monomial a 1 - monomial b 1

def exponentDifference {n : ℕ} (a b : Fin n →₀ ℕ) : Fin n → ℤ :=
  fun i => (a i : ℤ) - (b i : ℤ)

def latticeEquations {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) :
    Set (MvPolynomial (Fin n) ℂ) :=
  {p | ∃ a b, exponentDifference a b ∈ L ∧ p = latticeBinomial a b}

def latticeTorus {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) :
    Set (Fin n → ℂ) :=
  {x | (∀ i, x i ≠ 0) ∧ x ∈ zeroLocus ℂ (Ideal.span (latticeEquations L))}

def latticeNullspace {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) : Set (Fin n → ℂ) :=
  {u | ∀ l ∈ L, ∑ i, (l i : ℂ) * u i = 0}

/-- The algebraic tangent equations from the lattice binomial generators. -/
def IsTangent {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (x v : Fin n → ℂ) : Prop :=
  ∀ p ∈ latticeEquations L, ∑ i, aeval x (pderiv i p) * v i = 0

/-- The conormal bundle over the torus, in the usual ambient cotangent coordinates. -/
def torusConormal {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) : Set (Cot n → ℂ) :=
  {z | (fun i => z (Sum.inl i)) ∈ latticeTorus L ∧
    ∀ v, IsTangent L (fun i => z (Sum.inl i)) v →
      ∑ i, z (Sum.inr i) * v i = 0}

noncomputable def nullspaceEquation {n : ℕ} (u : Fin n → ℂ) :
    MvPolynomial (Cot n) ℂ :=
  ∑ i, C (u i) * X (Sum.inl i) * X (Sum.inr i)

noncomputable def coordinateProduct (n : ℕ) : MvPolynomial (Cot n) ℂ :=
  ∏ i : Fin n, X (Sum.inl i)

/-- Generators in the ambient coordinate ring with one extra inverse variable. -/
noncomputable def extendedEquations {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) :
    Set (MvPolynomial (Option (Cot n)) ℂ) :=
  (rename (some ∘ Sum.inl) '' latticeEquations L) ∪
    (fun u => rename some (nullspaceEquation u)) '' latticeNullspace L ∪
      {X none * rename some (coordinateProduct n) - 1}

theorem main :
    ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)),
      vanishingIdeal ℂ (torusConormal L) =
        (Ideal.span (extendedEquations L)).radical.comap
          (rename (R := ℂ) (some : Cot n → Option (Cot n))).toRingHom := by
  sorry

end OMA.S_mo_181048
