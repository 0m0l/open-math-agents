import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.LocallyFinite

/-!
# Triangulating a manifold given by a piecewise-linear atlas

Vadim, MathOverflow 460627, Question 2
https://mathoverflow.net/questions/460627

The chart changes of a Hausdorff second-countable manifold without boundary are
affine on the simplices of locally finite triangulations of their overlap domains.
The statement asks for a global locally finite triangulation compatible with the
atlas. The global complex uses real coordinate functions to realize countably
many vertices, with the subspace topology on its carrier.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_460627

universe u

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Each point of the carrier has a neighborhood in the carrier meeting only finitely
many simplices. -/
def LocallyFiniteFaces {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Geometry.SimplicialComplex ℝ E) : Prop :=
  LocallyFinite (fun s : ↥K.faces =>
    {x : ↥K.space | (x : E) ∈ convexHull ℝ (s.val : Set E)})

def PiecewiseAffineOn {n : ℕ} (f : Model n → Model n) (U : Set (Model n)) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ (Model n),
    K.space = U ∧ LocallyFiniteFaces K ∧
      ∀ s ∈ K.faces, ∃ a : Model n →ᵃ[ℝ] Model n,
        Set.EqOn f a (convexHull ℝ (s : Set (Model n)))

def PiecewiseLinearAtlas (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Model n) M] : Prop :=
  ∀ e ∈ atlas (Model n) M, ∀ f ∈ atlas (Model n) M,
    PiecewiseAffineOn (e.symm.trans f) (e.symm.trans f).source

theorem main : ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Model n) M],
    PiecewiseLinearAtlas n M →
      ∃ (K : Geometry.SimplicialComplex ℝ (ℕ → ℝ)) (h : ↥K.space ≃ₜ M),
        LocallyFiniteFaces K ∧
          ∀ s ∈ K.faces, ∃ e ∈ atlas (Model n) M, ∃ a : (ℕ → ℝ) →ᵃ[ℝ] Model n,
            ∀ x : ↥K.space, (x : ℕ → ℝ) ∈ convexHull ℝ (s : Set (ℕ → ℝ)) →
              h x ∈ e.source ∧ e (h x) = a x := by
  sorry

end OMA.S_mo_460627
