import Mathlib

/-!
# The scalar-kernel description of topological K₁

Source: https://mathoverflow.net/questions/365379
The proposed definition in the last image is
`K₁(A) = ker(π_* : K₁₁(A⁺) → K₁₁(ℂ))`, where
`K₁₁(B) = GL∞(B)/GL∞(B)₀` for a unital algebra `B`, and `π : A⁺ → ℂ`
is the quotient onto the scalar summand of the forced unitization.
The first image identifies the usual `K₁(A)` with `K₁₁(A⁺)`.
The question therefore asks whether the displayed kernel is all of `K₁₁(A⁺)`,
for every complex C⋆-algebra `A`, whether or not `A` is unital.

We use the abelian presentation of stable homotopy classes of invertibles.
Matrix homotopy preserves a class, the class of the identity is zero, and block
sum adds classes. In particular, adding any identity block preserves the class.
Paths use the finite product topology on matrix entries, which agrees with
the matrix norm topology in each finite size. Size zero supplies the empty
identity block and contributes only the zero class.
-/

namespace OMA.S_mo_365379

universe u

open Matrix

/-- The invertible matrices of a fixed size with the subspace topology. -/
abbrev MatUnit (R : Type u) [Ring R] (n : ℕ) :=
  { x : Matrix (Fin n) (Fin n) R // IsUnit x }

/-- A representative of a stable class, together with its matrix size. -/
abbrev Generator (R : Type u) [Ring R] := Σ n : ℕ, MatUnit R n

/-- The block diagonal matrix indexed by the first and second intervals of `Fin (m+n)`. -/
noncomputable def blockSum {R : Type u} [Ring R] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) R) (y : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)

inductive K11Relation (R : Type u) [Ring R] [TopologicalSpace R] :
    FreeAbelianGroup (Generator R) → Prop
  | homotopy {n : ℕ} (x y : MatUnit R n) (p : Path x y) :
      K11Relation R (FreeAbelianGroup.of ⟨n, x⟩ - FreeAbelianGroup.of ⟨n, y⟩)
  | identity (n : ℕ) :
      K11Relation R (FreeAbelianGroup.of ⟨n, ⟨1, isUnit_one⟩⟩)
  | addBlock {m n : ℕ} (x : MatUnit R m) (y : MatUnit R n) (z : MatUnit R (m + n))
      (h : z.val = blockSum x.val y.val) :
      K11Relation R
        (FreeAbelianGroup.of ⟨m + n, z⟩ - FreeAbelianGroup.of ⟨m, x⟩ -
          FreeAbelianGroup.of ⟨n, y⟩)

/-- The relations in the stable homotopy presentation. -/
def relations (R : Type u) [Ring R] [TopologicalSpace R] :
    AddSubgroup (FreeAbelianGroup (Generator R)) :=
  AddSubgroup.closure { r | K11Relation R r }

/-- The ordinary topological K₁ of a unital algebra, in the notation of the question. -/
abbrev K11 (R : Type u) [Ring R] [TopologicalSpace R] :=
  FreeAbelianGroup (Generator R) ⧸ relations R

/-- The class of an invertible matrix in the stable group. -/
def classOf {R : Type u} [Ring R] [TopologicalSpace R] (x : Generator R) : K11 R :=
  QuotientAddGroup.mk' (relations R) (FreeAbelianGroup.of x)

/-- Apply the scalar quotient of the forced unitization to all matrix entries. -/
def scalarMatrix {A : Type u} [NonUnitalCStarAlgebra A]
    (x : Generator (Unitization ℂ A)) : Generator ℂ :=
  let f : Matrix (Fin x.1) (Fin x.1) (Unitization ℂ A) →+*
      Matrix (Fin x.1) (Fin x.1) ℂ := (Unitization.fstHom ℂ A).toRingHom.mapMatrix
  ⟨x.1, ⟨f x.2.val, x.2.property.map f⟩⟩

/-- The entrywise scalar quotient induces a homomorphism whose kernel is all of K₁(A). -/
theorem main : ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    ∃ πstar : K11 (Unitization ℂ A) →+ K11 ℂ,
      (∀ x, πstar (classOf x) = classOf (scalarMatrix x)) ∧ πstar.ker = ⊤ := by
  sorry

end OMA.S_mo_365379
