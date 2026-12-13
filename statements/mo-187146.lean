import Mathlib

/-!
# Polytopes with few vertices and few facets

Source: https://mathoverflow.net/questions/187146
Reference: Arnau Padrol, *Polytopes with few vertices and few facets*, arXiv:1503.04129.

For fixed `α, β : ℕ`, the number of combinatorial types of `d`-dimensional convex polytopes
with at most `d + 1 + α` vertices and at most `d + 1 + β` facets is bounded by a constant
depending only on `α` and `β`, independent of the dimension `d`.
-/

namespace OMA.S_mo_187146

/-- A `d`-polytope in `ℝᵈ` (`Fin d → ℝ`) is the convex hull of a finite set of points whose
affine span is the whole space `ℝᵈ`. -/
def IsPolytope (d : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  (∃ S : Finset (Fin d → ℝ), P = convexHull ℝ (S : Set (Fin d → ℝ))) ∧
    affineSpan ℝ P = ⊤

/-- The face lattice (as a poset under inclusion) of a subset `P ⊆ ℝᵈ`: the exposed subsets
of `P` (which for a convex polytope coincide with all faces, including `∅` and `P`). -/
abbrev FaceLattice {d : ℕ} (P : Set (Fin d → ℝ)) : Type :=
  { F : Set (Fin d → ℝ) // IsExposed ℝ P F }

/-- Two subsets `P₁, P₂ ⊆ ℝᵈ` are combinatorially equivalent if their face lattices are
order-isomorphic. -/
def CombinatoriallyEquiv {d : ℕ} (P₁ P₂ : Set (Fin d → ℝ)) : Prop :=
  Nonempty (FaceLattice P₁ ≃o FaceLattice P₂)

/-- The set of vertices (extreme points) of `P ⊆ ℝᵈ`. -/
def vertices {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  P.extremePoints ℝ

/-- The set of facets (maximal proper faces) of `P ⊆ ℝᵈ`. -/
def facets {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Set (Fin d → ℝ)) :=
  { F | IsExposed ℝ P F ∧ F ≠ P ∧ ∀ G, IsExposed ℝ P G → F ⊂ G → G = P }

/-- The subtype of `d`-polytopes with at most `d + 1 + α` vertices and at most `d + 1 + β`
facets. -/
def BoundedPolytopes (d α β : ℕ) : Type :=
  { P : Set (Fin d → ℝ) //
      IsPolytope d P ∧
      (vertices P).ncard ≤ d + 1 + α ∧
      (facets P).ncard ≤ d + 1 + β }

/-- Combinatorial equivalence as a `Setoid` on `BoundedPolytopes d α β`. -/
def combEquivSetoid (d α β : ℕ) : Setoid (BoundedPolytopes d α β) where
  r P Q := CombinatoriallyEquiv P.1 Q.1
  iseqv :=
    ⟨fun _ => ⟨OrderIso.refl _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The type of combinatorial types of `d`-polytopes with at most `d + 1 + α` vertices and
at most `d + 1 + β` facets. -/
def CombTypes (d α β : ℕ) : Type :=
  Quotient (combEquivSetoid d α β)

/-- For fixed `α` and `β`, there is a constant `C` independent of `d` such that for every `d`,
the number of combinatorial types of `d`-polytopes with at most `d + 1 + α` vertices and at
most `d + 1 + β` facets is finite and at most `C`. -/
theorem main :
    ∀ α β : ℕ, ∃ C : ℕ, ∀ d : ℕ,
      Finite (CombTypes d α β) ∧ Nat.card (CombTypes d α β) ≤ C := by
  sorry

end OMA.S_mo_187146
