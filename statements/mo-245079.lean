import Mathlib

/-!
# Automorphisms of unipotent groups

Source: https://mathoverflow.net/questions/245079/automorphisms-of-unipotent-groups

This answers the first bullet. Over the algebraically closed field ℂ, take the product
of two Heisenberg groups, with the action of μ₂ that switches their factors. We use
affine points on commutative ℂ-algebras; a torus over ℂ is isomorphic to a finite
product of copies of the multiplicative group. The matrix morphism below certifies
that the six-dimensional affine group is a closed unitriangular subgroup.
-/

open AlgebraicGeometry
open scoped Matrix

namespace OMA.S_mo_245079

structure Heis (R : Type*) where
  x : R
  y : R
  z : R

namespace Heis

variable {R : Type*} [CommRing R]

instance : Group (Heis R) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, a.x * a.y - a.z⟩
  mul_assoc a b c := by
    change (⟨(a.x + b.x) + c.x, (a.y + b.y) + c.y,
      (a.z + b.z + a.x * b.y) + c.z + (a.x + b.x) * c.y⟩ : Heis R) =
      ⟨a.x + (b.x + c.x), a.y + (b.y + c.y),
        a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y)⟩
    congr 1 <;> ring
  one_mul a := by
    change (⟨0 + a.x, 0 + a.y, 0 + a.z + 0 * a.y⟩ : Heis R) = ⟨a.x, a.y, a.z⟩
    simp
  mul_one a := by
    change (⟨a.x + 0, a.y + 0, a.z + 0 + a.x * 0⟩ : Heis R) = ⟨a.x, a.y, a.z⟩
    simp
  inv_mul_cancel a := by
    change (⟨-a.x + a.x, -a.y + a.y, a.x * a.y - a.z + a.z + (-a.x) * a.y⟩ : Heis R) =
      ⟨0, 0, 0⟩
    congr 1 <;> ring

def map {S : Type*} [CommRing S] (f : R →+* S) : Heis R →* Heis S where
  toFun a := ⟨f a.x, f a.y, f a.z⟩
  map_one' := by
    change (⟨f 0, f 0, f 0⟩ : Heis S) = ⟨0, 0, 0⟩
    simp
  map_mul' a b := by
    change (⟨f (a.x + b.x), f (a.y + b.y), f (a.z + b.z + a.x * b.y)⟩ : Heis S) =
      ⟨f a.x + f b.x, f a.y + f b.y, f a.z + f b.z + f a.x * f b.y⟩
    simp

end Heis

abbrev U (R : Type*) [CommRing R] := Heis R × Heis R

def mapU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : U R →* U S :=
  (Heis.map f).prodMap (Heis.map f)

/-- A natural action on the points of the explicitly split algebraic torus. -/
structure SplitTorusAction (n : ℕ) where
  action (R : Type) [CommRing R] [Algebra ℂ R] : (Fin n → Rˣ) →* (U R ≃* U R)
  naturality {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (t : Fin n → Rˣ) (q : U R) :
      mapU f.toRingHom (action R t q) =
        action S (fun i => Units.map (f.toRingHom : R →* S) (t i)) (mapU f.toRingHom q)

def rootsTwo (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := {u | u ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change (u * v) ^ 2 = 1
    rw [mul_pow, show u ^ 2 = 1 from hu, show v ^ 2 = 1 from hv, mul_one]
  inv_mem' {u} hu := by
    change u⁻¹ ^ 2 = 1
    rw [inv_pow, show u ^ 2 = 1 from hu, inv_one]

variable {R : Type*} [CommRing R]

def rootsMap {S : Type*} [CommRing S] (f : R →+* S) : rootsTwo R →* rootsTwo S where
  toFun q := ⟨Units.map (f : R →* S) q.1, by
    change (Units.map (f : R →* S) q.1) ^ 2 = 1
    rw [← map_pow, show q.1 ^ 2 = 1 from q.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

namespace AffineModel

universe u v

abbrev Coord (K : Type u) [CommRing K] := MvPolynomial (Fin 6) K

/-- The block-unitriangular inclusion of the affine group into six-by-six matrices. -/
def blockMatrix {A : Type v} [CommRing A] (a : Fin 6 → A) : Matrix (Fin 6) (Fin 6) A :=
  !![1, a 0, a 2, 0, 0, 0;
     0, 1, a 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, a 3, a 5;
     0, 0, 0, 0, 1, a 4;
     0, 0, 0, 0, 0, 1]

end AffineModel

open AffineModel

noncomputable def matrixPullback :
    MvPolynomial (Fin 6 × Fin 6) ℂ →ₐ[ℂ] Coord ℂ :=
  MvPolynomial.aeval (fun ij => blockMatrix MvPolynomial.X ij.1 ij.2)

def coordPositions : Fin 6 → (Fin 6 × Fin 6) :=
  ![(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]

/-- A group-scheme map on the points of the fixed source into the explicitly split torus. -/
structure SplitTorusMap (n : ℕ) where
  points (R : Type) [CommRing R] [Algebra ℂ R] : rootsTwo R →* (Fin n → Rˣ)
  naturality {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (u : rootsTwo R) (i : Fin n) :
      Units.map (f.toRingHom : R →* S) (points R u i) =
        points S (rootsMap f.toRingHom u) i

/-- An action of μ₂ on the affine group, natural on the algebras of points. -/
structure DiagonalAction where
  points (R : Type) [CommRing R] [Algebra ℂ R] : rootsTwo R →* (U R ≃* U R)
  naturality {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : rootsTwo R) (q : U R) :
      mapU f.toRingHom (points R e q) =
        points S (rootsMap f.toRingHom e) (mapU f.toRingHom q)

/-- Equality with the action pulled back along a torus morphism. -/
def ExtendsToTorus (a : DiagonalAction) : Prop :=
  ∃ (n : ℕ) (A : SplitTorusAction n) (f : SplitTorusMap n),
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] (u : rootsTwo R),
      A.action R (f.points R u) = a.points R u

theorem main :
    ConnectedSpace (Spec (CommRingCat.of (Coord ℂ))) ∧
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Coord ℂ)))) ∧
    IsClosedImmersion (Spec.map (CommRingCat.ofHom matrixPullback.toRingHom)) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℂ R] (p : Coord ℂ →ₐ[ℂ] R),
      (∀ i j : Fin 6, j < i → p (matrixPullback (MvPolynomial.X (i, j))) = 0) ∧
      (∀ i : Fin 6, p (matrixPullback (MvPolynomial.X (i, i))) = 1)) ∧
    ∃ a : DiagonalAction, ¬ExtendsToTorus a := by
  sorry

end OMA.S_mo_245079
