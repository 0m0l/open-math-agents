import Mathlib

namespace OMA.S_mo_264528

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A chamber is the nonempty strict intersection obtained by pointing each chosen normal inward. -/
def chamber (S : Finset E) : Set E := {x | ∀ v ∈ S, 0 < ⟪v, x⟫_ℝ}

/-- Delete redundant inequalities before taking the Gram matrix. -/
def Reduced [DecidableEq E] (S T : Finset E) : Prop :=
  T ⊆ S ∧ chamber T = chamber S ∧
    ∀ v ∈ T, chamber (T.erase v) ≠ chamber T

/-- Equality of Gram matrices up to a simultaneous permutation of rows and columns. -/
def SameGram (T U : Finset E) : Prop :=
  ∃ f : (↥T) ≃ (↥U), ∀ v w : ↥T,
    ⟪(v : E), (w : E)⟫_ℝ = ⟪(f v : E), (f w : E)⟫_ℝ

/--
The hyperplanes normal to the vertices of the sign cube form the threshold arrangement
(Gutekunst, Mészáros, and Petersen, Root Cones and the Resonance Arrangement, Section 5).
Every inward sign normal has squared length equal to the ambient dimension.
The theorem allows any finite families of the same normal length, so it includes chambers
of arbitrary subarrangements of the threshold arrangement.

A complete invariant for the shape of a chamber is the Gram matrix of its irredundant
inward normals, considered up to simultaneous permutation. A shape is taken up to
an orthogonal change of coordinates in the ambient space.
-/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [DecidableEq E] (S R : Finset E) (q : ℝ),
    (∀ v ∈ S, ⟪v, v⟫_ℝ = q) → (∀ v ∈ R, ⟪v, v⟫_ℝ = q) →
    (chamber S).Nonempty → (chamber R).Nonempty →
    (∃ T, Reduced S T) ∧ (∃ U, Reduced R U) ∧
      ∀ T U, Reduced S T → Reduced R U →
        (SameGram T U ↔
          ∃ e : E ≃ₗᵢ[ℝ] E, ∀ x, x ∈ chamber S ↔ e x ∈ chamber R) := by sorry

end OMA.S_mo_264528
