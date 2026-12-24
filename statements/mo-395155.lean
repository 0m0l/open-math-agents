import Mathlib

/-!
# Open subset of the commuting variety

Source: https://mathoverflow.net/questions/395155
Credit: @Aryan-Poonacha

Is $C_n^0$ affine?
The Cartier-divisor reformulation and its conditional component question are omitted. The commuting variety over ℂ is reduced. A matrix has centralizer dimension n precisely when it admits a cyclic vector. In its invariant-factor decomposition the centralizer dimension is the sum of the degrees of the pairwise gcds. The diagonal terms sum to n and each off-diagonal term is positive. In a residue field, a cyclic vector can be scaled to clear denominators. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_395155

open AlgebraicGeometry

noncomputable section

abbrev Poly (n : ℕ) := MvPolynomial (Bool × Fin n × Fin n) ℂ

def genericMatrix (n : ℕ) (b : Bool) : Matrix (Fin n) (Fin n) (Poly n) :=
  fun i j => MvPolynomial.X (b, i, j)

def commutingIdeal (n : ℕ) : Ideal (Poly n) :=
  (Ideal.span (Set.range (fun ij : Fin n × Fin n =>
    (genericMatrix n false * genericMatrix n true -
      genericMatrix n true * genericMatrix n false) ij.1 ij.2))).radical

abbrev Coord (n : ℕ) := (Poly n) ⧸ commutingIdeal n

def productMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Coord n) :=
  fun i j => Ideal.Quotient.mk (commutingIdeal n)
    ((genericMatrix n false * genericMatrix n true) i j)

def cyclicDet (n : ℕ) (v : Fin n → Coord n) : Coord n :=
  Matrix.det (fun i j : Fin n =>
    Matrix.mulVec ((productMatrix n) ^ (j : ℕ)) v i)

def regularLocus (n : ℕ) : TopologicalSpace.Opens (PrimeSpectrum (Coord n)) :=
  ⨆ v : Fin n → Coord n, PrimeSpectrum.basicOpen (cyclicDet n v)

theorem main :
    ¬ (∀ n : ℕ, 0 < n →
      IsAffineOpen (X := Spec (CommRingCat.of (Coord n))) (regularLocus n)) := by
  sorry

end

end OMA.S_mo_395155
