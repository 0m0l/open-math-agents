import Mathlib

/-!
# The fixed-size clutching map for a C⋆-algebra

Source: https://mathoverflow.net/questions/137538
Credit: @kent234535

The main question asks whether two distinct homotopy classes of size-n
unitaries can have projections which are homotopic after adding zero blocks.
The two clauses cover a unital algebra and a nonunital algebra with its
unitization. The unital clause uses the usual C⋆ spectral order.
The equivalence tested is the finite matrix projection homotopy used
in the source. There is no stabilization of the input unitaries.
-/

namespace Mo137538Suspension

open scoped unitInterval ComplexOrder

noncomputable section

variable {k A B : Type*} [Fintype k] [DecidableEq k]

/-- Apply a unital star algebra homomorphism to each matrix entry. -/
def entryMap [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) :
    CStarMatrix k k A →⋆ₐ[ℂ] CStarMatrix k k B where
  toFun M := M.map φ
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [CStarMatrix.one_apply, h]
  map_mul' M N := by
    ext i j
    simp [CStarMatrix.mul_apply, map_sum]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    ext i j
    by_cases h : i = j
    · simpa only [CStarMatrix.algebraMap_apply, CStarMatrix.map_apply, if_pos h] using
        AlgHomClass.commutes φ c
    · simp [CStarMatrix.algebraMap_apply, h]
  map_star' M := by ext i j; simp [CStarMatrix.star_eq_conjTranspose, map_star]

/-- The inclusion of complex matrices as matrices with scalar entries in a unital algebra. -/
def scalarMatrices [CStarAlgebra B] : CStarMatrix k k ℂ →⋆ₐ[ℂ] CStarMatrix k k B :=
  entryMap
    { toAlgHom := Algebra.ofId ℂ B
      map_star' := fun c => by
        change algebraMap ℂ B (star c) = star (algebraMap ℂ B c)
        exact algebraMap_star_comm c }

section Paths

variable (k B) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Continuous paths in the actual C⋆-algebra of finite matrices over `B`. -/
abbrev MatrixPaths := C(I, CStarMatrix k k B)

/-- Evaluation at a specified point of a matrix path, as a star algebra map. -/
def evalPath (t : I) : MatrixPaths k B →⋆ₐ[ℂ] CStarMatrix k k B where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Matrix paths with equal endpoints whose common endpoint is a complex matrix. -/
def boundary : StarSubalgebra ℂ (MatrixPaths k B) :=
  StarAlgHom.equalizer (evalPath k B 0) (evalPath k B 1) ⊓
    (scalarMatrices (k := k) (B := B)).range.comap (evalPath k B 0)

/-- The matrix suspension with a common scalar-matrix boundary value. -/
abbrev Boundary := ↥(boundary k B)

end Paths

section NonUnital

variable (k A) [NonUnitalCStarAlgebra A]

/-- The matrix amplification of the quotient of a unitization onto its scalar summand. -/
def scalarPart : CStarMatrix k k (Unitization ℂ A) →⋆ₐ[ℂ] CStarMatrix k k ℂ :=
  entryMap
    { toAlgHom := Unitization.fstHom ℂ A
      map_star' := fun _ => rfl }

/-- The nonunital suspension model has constant scalar part everywhere. -/
def nonunitalBoundary : StarSubalgebra ℂ (MatrixPaths k (Unitization ℂ A)) :=
  boundary k (Unitization ℂ A) ⊓ ⨅ t : I,
    StarAlgHom.equalizer
      ((scalarPart k A).comp (evalPath k (Unitization ℂ A) t))
      ((scalarPart k A).comp (evalPath k (Unitization ℂ A) 0))

/-- Finite matrices over the unitization of the nonunital suspension. -/
abbrev NonunitalBoundary := ↥(nonunitalBoundary k A)

end NonUnital

end

end Mo137538Suspension
open scoped Matrix unitInterval
open Matrix


namespace MO137538

abbrev Mat (i B : Type*) := CStarMatrix i i B

open scoped MO137538

variable {i j B : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [CStarAlgebra B]

scoped instance matrixContinuousStar (k : Type*) : ContinuousStar (Mat k B) where
  continuous_star := by
    change Continuous (fun a : k → k → B => fun i j => star (a j i))
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

scoped instance matrixContinuousMul (k : Type*) [Fintype k] : ContinuousMul (Mat k B) where
  continuous_mul := by
    change Continuous (fun p : Matrix k k B × Matrix k k B => p.1 * p.2)
    exact continuous_mul

def diagonalBlocks (a : Mat i B) (b : Mat j B) : Mat (i ⊕ j) B :=
  CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a) 0 0
    (CStarMatrix.ofMatrix.symm b))

def upperBlock (a : Mat (i ⊕ j) B) : Mat i B :=
  CStarMatrix.ofMatrix (Matrix.toBlocks₁₁ (CStarMatrix.ofMatrix.symm a))

def cornerProjection : Mat (i ⊕ j) B := diagonalBlocks 1 0

end MO137538

open scoped Matrix unitInterval
open Matrix

namespace MO137538

noncomputable section

variable {i j k B : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

abbrev reindexStar (e : i ≃ j) : Mat i B ≃⋆ₐ[ℂ] Mat j B := CStarMatrix.reindexₐ ℂ B e


/-- Add zero on the unused coordinates of a projection, on the same common index set. -/
def padProjection (p : Mat (i ⊕ i) B) : Mat (i ⊕ (i ⊕ k)) B :=
  reindexStar (Equiv.sumAssoc i i k) (diagonalBlocks p 0)

end

end MO137538

open scoped Matrix unitInterval MO137538
open Mo137538Suspension

namespace MO137538

noncomputable section

variable {i k B : Type*} [Fintype i] [DecidableEq i] [Fintype k] [DecidableEq k]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

structure ClutchFrame (u : unitary (Mat i B)) where
  path : C(I, unitary (Mat (i ⊕ i) B))
  source : path 0 = 1
  target : (path 1 : Mat (i ⊕ i) B) = diagonalBlocks (u : Mat i B) (star (u : Mat i B))

def frameOrbit {l : Type*} [Fintype l] [DecidableEq l]
    (w : C(I, unitary (Mat (i ⊕ l) B))) : MatrixPaths (i ⊕ l) B where
  toFun t := (w t : Mat (i ⊕ l) B) * cornerProjection * star (w t : Mat (i ⊕ l) B)
  continuous_toFun := by
    have hc : Continuous (fun t => (w t : Mat (i ⊕ l) B)) :=
      continuous_subtype_val.comp w.continuous
    exact (hc.mul continuous_const).mul hc.star

end

end MO137538

open scoped unitInterval MO137538
open Mo137538Suspension

namespace MO137538

noncomputable section

universe u

/-- The finite stage obtained by adding a zero block of size k to a clutching projection. -/
def Realizes {n k : ℕ} {B : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {u : unitary (Mat (Fin n) B)} (F : ClutchFrame u)
    (f : MatrixPaths (Fin n ⊕ (Fin n ⊕ Fin k)) B) : Prop :=
  ∀ t, f t = padProjection (frameOrbit F.path t)

def UnitalClutching (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : Prop :=
  ∀ n k : ℕ,
    (∀ a : unitary (Mat (Fin n) B),
      ∃ (F : ClutchFrame a) (p : {p : Boundary (Fin n ⊕ (Fin n ⊕ Fin k)) B // IsStarProjection p}),
        Realizes F p.val.val) ∧
    ∀ (a b : unitary (Mat (Fin n) B)) (F : ClutchFrame a) (G : ClutchFrame b)
      (p q : {p : Boundary (Fin n ⊕ (Fin n ⊕ Fin k)) B // IsStarProjection p}),
        Realizes F p.val.val → Realizes G q.val.val → Joined p q → Joined a b

def NonunitalClutching (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ n k : ℕ,
    (∀ a : unitary (Mat (Fin n) (Unitization ℂ A)),
      ∃ (F : ClutchFrame a) (p : {p : NonunitalBoundary (Fin n ⊕ (Fin n ⊕ Fin k)) A //
        IsStarProjection p}), Realizes F p.val.val) ∧
    ∀ (a b : unitary (Mat (Fin n) (Unitization ℂ A))) (F : ClutchFrame a) (G : ClutchFrame b)
      (p q : {p : NonunitalBoundary (Fin n ⊕ (Fin n ⊕ Fin k)) A // IsStarProjection p}),
        Realizes F p.val.val → Realizes G q.val.val → Joined p q → Joined a b

end

end MO137538

namespace OMA.S_mo_137538

open MO137538

universe u

/-- The clutching construction is injective before stabilization of the input unitary. -/
theorem main :
    (∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], UnitalClutching B) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A], NonunitalClutching A) :=
  sorry

end OMA.S_mo_137538
