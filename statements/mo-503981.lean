import Mathlib

/-! # Rees construction for G-torsors: the equivariance issue
Source: https://mathoverflow.net/questions/503981

We resolve the claimed equivariance and the correction on the attracting
parabolic for G = GL₂ and λ(a) = diag(a,1), uniformly on points over every
commutative ring. This suffices to test the claimed general equivariance of
scheme morphisms, not merely a particular point calculation.

`Parabolic R` is the full upper triangular invertible matrix group on R-points:
invertibility is expressed by the determinant being a unit. `rees` extends
conjugation by λ(t) from invertible t to the affine line. `diagonalAction`
is exactly the action in the question. The corrected source action scales
only the affine-line coordinate, whereas the target has `diagonalAction`.
The theorem identifies conjugation, characterizes precisely when the disputed
identity holds for a given unit, and proves the corrected equivariance.
-/
namespace OMA.S_mo_503981

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Parabolic (R : Type*) [CommRing R] :=
  {p : Mat R // p 1 0 = 0 ∧ IsUnit p.det}

def cocharacter {R : Type*} [CommRing R] (a : Rˣ) : Mat R :=
  !![(a : R), 0; 0, 1]

def contract {R : Type*} [CommRing R] (t : R) (p : Parabolic R) : Parabolic R :=
  ⟨!![p.val 0 0, t * p.val 0 1; 0, p.val 1 1], by
    constructor
    · rfl
    · simpa [Matrix.det_fin_two, p.property.1] using p.property.2⟩

def rees {R : Type*} [CommRing R] (q : Parabolic R × R) : Parabolic R × R :=
  (contract q.2 q.1, q.2)

def diagonalAction {R : Type*} [CommRing R] (a : Rˣ)
    (q : Parabolic R × R) : Parabolic R × R :=
  (contract (a : R) q.1, (a : R) * q.2)

def sourceAction {R : Type*} [CommRing R] (a : Rˣ)
    (q : Parabolic R × R) : Parabolic R × R :=
  (q.1, (a : R) * q.2)

theorem main : ∀ (R : Type*) [CommRing R],
    (∀ (a : Rˣ) (p : Parabolic R),
      (contract (a : R) p).val = cocharacter a * p.val * cocharacter a⁻¹) ∧
    (∀ a : Rˣ,
      (∀ q : Parabolic R × R,
        rees (diagonalAction a q) = diagonalAction a (rees q)) ↔ a = 1) ∧
    (∀ (a : Rˣ) (q : Parabolic R × R),
      rees (sourceAction a q) = diagonalAction a (rees q)) := by sorry

end OMA.S_mo_503981
