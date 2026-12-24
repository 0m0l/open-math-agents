import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Topology.Separation.Hausdorff

/-!
# Fiber dimension formula for compact Hausdorff spaces?

Source: https://mathoverflow.net/questions/265354

The proposed analogue of the algebraic fiber dimension formula uses Lebesgue covering
dimension, with the subspace topology on the subset, its image, and each fiber.
A coordinate projection is specified by an embedding of the retained coordinates into
the original coordinate set. The subset is nonempty so that the minimum is taken over a
nonempty image. The dimensions take values in `ℕ∞`, with infinity for spaces of no
finite covering dimension. In this order the infimum over a nonempty family is its
minimum. The question also suggests locally compact subsets as a possible sufficient
condition for the displayed equality.
-/

namespace OMA.S_mo_265354

open Set

universe u

/-- Every finite open cover has a finite open refinement of multiplicity at most `n + 1`. -/
def HasCoveringDimensionLE (Y : Type*) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ U : Set (Set Y), U.Finite → (∀ A ∈ U, IsOpen A) → ⋃₀ U = univ →
    ∃ V : Set (Set Y), V.Finite ∧ (∀ B ∈ V, IsOpen B) ∧ ⋃₀ V = univ ∧
      (∀ B ∈ V, ∃ A ∈ U, B ⊆ A) ∧
      ∀ y : Y, {B ∈ V | y ∈ B}.encard ≤ (n + 1 : ℕ)

/-- Lebesgue covering dimension on nonempty spaces. -/
noncomputable def coveringDimension (Y : Type*) [TopologicalSpace Y] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasCoveringDimensionLE Y n), (n : ℕ∞)

/-- Project to the coordinates specified by `ι`. -/
def coordinateProjection {X : Type*} {m n : ℕ} (ι : Fin m ↪ Fin n)
    (x : Fin n → X) : Fin m → X :=
  fun i => x (ι i)

/-- Does the fiber dimension formula hold for the coordinate projections in the question? -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (n m : ℕ) (ι : Fin m ↪ Fin n) (S : Set (Fin n → X)),
      S.Nonempty →
      coveringDimension S =
        coveringDimension (coordinateProjection ι '' S) +
          ⨅ a : (coordinateProjection ι '' S : Set (Fin m → X)),
            coveringDimension {x ∈ S | coordinateProjection ι x = a.val} := by
  sorry

end OMA.S_mo_265354
