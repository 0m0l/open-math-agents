import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Groupoid.Basic

/-!
# Comparing a tile groupoid algebra and the global symmetry algebra

Source: https://mathoverflow.net/questions/445234
Credit: @samuelkahessay

The question asks for a comparison and suggests that the global algebra
is larger. We use the discrete groupoid **in the question**, whose objects
are tiles in one fixed tiling. The transversal on the entire hull, often
also used in tiling theory, has different objects.

Here is a comparison in the opposite direction to the suggested inclusion.
Use only the following elementary features of Penrose tilings: infinitely
many tiles, no translational period, and finitely many spanning within-tile
vertex differences. The latter follows from finitely many polygon shapes
in finitely many orientations and a nondegenerate tile. We allow any
ambient dimension and any symmetry subgroup, so markings are harmless.
Each tile is recorded by its finite set of vertices.

In the convolution algebra let u f be the point mass of an arrow f. Our
convention multiplies composable arrows in traversal order. We need only
the displayed multiplication laws and nonvanishing of point masses of
identities, so the result holds for **every** C*-norm completion and
independently of the particular allowed moves. A map into the symmetry
algebra can retain only a finite union of entire tile orbits. This
rules out even an algebra embedding without any continuity requirement.
-/

namespace OMA.S_mo_445234

open Set CategoryTheory

def Differences {V : Type*} [Sub V] (P : Set (Finset V)) : Set V :=
  {d | ∃ K ∈ P, ∃ x ∈ K, ∃ y ∈ K, x - y = d}

theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Set (Finset V)) (G : Subgroup (V ≃ᵃⁱ[ℝ] V)),
    P.Infinite → (Differences P).Finite → Submodule.span ℝ (Differences P) = ⊤ →
    (∀ (g : G) (K : Finset V), K ∈ P → ∃ L ∈ P, ∀ x ∈ K, g.val x ∈ L) →
    (∀ g : G, (∃ d : V, ∀ x, g.val x = x + d) → g = 1) →
    Finite G ∧ FiniteDimensional ℂ (MonoidAlgebra ℂ G) ∧
    ∀ [CategoryTheory.Groupoid P] (A : Type*) [NonUnitalCStarAlgebra A]
      (u : ∀ {x y : P}, (x ⟶ y) → A),
      (∀ x : P, u (𝟙 x) ≠ 0) →
      (∀ x y : P, x ≠ y → u (𝟙 x) * u (𝟙 y) = 0) →
      (∀ (x y z : P) (f : x ⟶ y) (g : y ⟶ z), u f * u g = u (f ≫ g)) →
      ∀ Φ : A →ₙₐ[ℂ] MonoidAlgebra ℂ G,
        ¬ Function.Injective Φ ∧
        ∃ S : Set P, S.Finite ∧ ∀ (x y : P) (f : x ⟶ y),
          (x ∈ S ↔ y ∈ S) ∧ (Φ (u f) ≠ 0 ↔ x ∈ S) := by
  sorry

end OMA.S_mo_445234
