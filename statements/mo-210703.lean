import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# MathOverflow 210703 — Beauville's Integrable System with Singular Spectral Curves

This file formalizes the algebraic structure of Beauville's integrable system on the moduli space
`M_r(d) / PGL_r` of `r × r` matrix polynomials of degree `≤ d`, contrasting the regular nilpotent
leading-coefficient locus (Donagi–Markman / Kostant canonical slice) with the general nilpotent
locus:

1. **`PGL_r` conjugation on `M_r(d)`, leading-coefficient equivariance, and spectral-curve
   invariance**:
   - Conjugation `M(x) ↦ g M(x) g⁻¹` by `g ∈ GL_r(R)` acts trivially for scalar matrices (hence
     factors through `PGL_r(R)`), preserves the degree bound `natDegree ≤ d`, acts by conjugation
     on the leading coefficient `A_d`, and leaves the Beauville spectral curve `charpoly M`
     invariant.
2. **Regular nilpotent leading coefficient `J_r`: nilpotency and abelian Toeplitz centralizer**:
   - The single Jordan block `regNilp r R` satisfies `J_r ^ r = 0`, its centralizer consists
     precisely of upper-triangular Toeplitz matrices, and any two matrices commuting with `J_r`
     commute with each other.
3. **Canonical regular-nilpotent Beauville slice and exact spectral curve**:
   - For `1 ≤ r`, `1 ≤ d`, and lower-degree polynomials `c : Fin r → Polynomial R` (`natDegree < d`),
     the slice matrix `beauvilleSlice r d c` lies in `M_r(d)`, has leading coefficient equal to
     `regNilp r R`, has exact spectral curve
     `Y ^ r - ∑ j : Fin r, C (c j * (X ^ d) ^ (r - 1 - j)) * Y ^ j`,
     and over any integral domain `R` the spectral curve uniquely determines `c`.
4. **General nilpotent centralizer obstruction**:
   - For `2 ≤ r` and any nontrivial commutative ring `R`, there exists a nilpotent leading
     coefficient whose centralizer in `GL_r(R)` is non-abelian, contrasting with the abelian
     centralizer on the regular nilpotent locus.
-/

namespace OMA.S_mo_210703

open Matrix Polynomial

/-- Conjugation action of `GL_r(R)` on matrix polynomials `M_r(R[X])`. -/
noncomputable def conjPoly {r : ℕ} {R : Type*} [CommRing R] (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) : Matrix (Fin r) (Fin r) (Polynomial R) :=
  g.1.map Polynomial.C * M * (g⁻¹).1.map Polynomial.C

/-- The degree-`d` leading coefficient matrix `A_d ∈ M_r(R)` of a matrix polynomial `M ∈ M_r(R[X])`. -/
def leadingCoeffMatrix {r : ℕ} {R : Type*} [CommRing R] (d : ℕ)
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => (M i j).coeff d

/-- The regular nilpotent `r × r` Jordan block `J_r` with `1`s on the superdiagonal. -/
def regNilp (r : ℕ) (R : Type*) [CommRing R] : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if i.1 + 1 = j.1 then 1 else 0

/-- The canonical Beauville slice matrix in `M_r(d)` with regular nilpotent leading coefficient
`J_r` (`X ^ d` on the superdiagonal) and polynomial coefficients `c : Fin r → Polynomial R` along
the bottom row. -/
noncomputable def beauvilleSlice (r d : ℕ) {R : Type*} [CommRing R]
    (c : Fin r → Polynomial R) : Matrix (Fin r) (Fin r) (Polynomial R) :=
  Matrix.of fun i j =>
    if i.1 + 1 = r then c j
    else if i.1 + 1 = j.1 then Polynomial.X ^ d
    else 0

/-- Main theorem for MathOverflow 210703: `PGL_r`-invariance of Beauville's spectral curve on
`M_r(d)`, abelian Toeplitz centralizer and canonical spectral slice over the regular nilpotent
leading-coefficient locus, and non-abelian centralizer obstruction for general nilpotents. -/
theorem main :
    (∀ (R : Type) [CommRing R] (r d : ℕ) (g : GL (Fin r) R)
        (M : Matrix (Fin r) (Fin r) (Polynomial R)),
      ((∃ c : Rˣ, g.1 = (c : R) • 1) → conjPoly g M = M) ∧
      ((∀ i j, (M i j).natDegree ≤ d) → ∀ i j, (conjPoly g M i j).natDegree ≤ d) ∧
      leadingCoeffMatrix d (conjPoly g M) = g.1 * leadingCoeffMatrix d M * (g⁻¹).1 ∧
      (conjPoly g M).charpoly = M.charpoly) ∧
    (∀ (R : Type) [CommRing R] (r : ℕ),
      (regNilp r R) ^ r = 0 ∧
      (∀ A : Matrix (Fin r) (Fin r) R,
        A * regNilp r R = regNilp r R * A ↔
          ∃ c : Fin r → R, ∀ i j : Fin r,
            A i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0) ∧
      (∀ A B : Matrix (Fin r) (Fin r) R,
        A * regNilp r R = regNilp r R * A →
        B * regNilp r R = regNilp r R * B →
        A * B = B * A)) ∧
    ((∀ (R : Type) [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R),
        (∀ j, (c j).natDegree < d) →
          (∀ i j, (beauvilleSlice r d c i j).natDegree ≤ d) ∧
          leadingCoeffMatrix d (beauvilleSlice r d c) = regNilp r R) ∧
      (∀ (R : Type) [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R),
        (beauvilleSlice r d c).charpoly =
          Polynomial.X ^ r -
            ∑ j : Fin r,
              Polynomial.C (c j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) *
                Polynomial.X ^ j.1) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (r d : ℕ) (c₁ c₂ : Fin r → Polynomial R),
        (beauvilleSlice r d c₁).charpoly = (beauvilleSlice r d c₂).charpoly →
        c₁ = c₂)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (r : ℕ), 2 ≤ r →
      ∃ N : Matrix (Fin r) (Fin r) R,
        N ^ r = 0 ∧
        ∃ g₁ g₂ : GL (Fin r) R,
          g₁.1 * N = N * g₁.1 ∧ g₂.1 * N = N * g₂.1 ∧ g₁ * g₂ ≠ g₂ * g₁) := by
  sorry

end OMA.S_mo_210703
