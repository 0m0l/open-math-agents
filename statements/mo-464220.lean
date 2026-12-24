import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A split tangent sequence without a holomorphic neighborhood retraction

Source: https://mathoverflow.net/questions/464220/splitting-of-normal-bundle-exact-sequence-and-holomorphic-neighbourhood-retract
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

This states the question's counterexample alternative. A holomorphic left
inverse to the tangent inclusion is equivalent to a holomorphic splitting
of the normal bundle sequence. Holomorphicity of the left inverse is
tested in tangent bundle coordinates in the ambient and embedded manifolds.
-/

namespace OMA.S_mo_464220

open Function Manifold Set
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := Fin n → ℂ
abbrev complexModel (n : ℕ) := modelWithCornersSelf ℂ (Coordinates n)

variable {m n : ℕ} {X Y : Type u}
  [TopologicalSpace X] [ChartedSpace (Coordinates m) X]
  [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]

def IsHolomorphicEmbedding (i : Y → X) : Prop :=
  Topology.IsEmbedding i ∧ ContMDiff (complexModel n) (complexModel m) ω i ∧
    ∀ y : Y, Injective (mfderiv (complexModel n) (complexModel m) i y)

def HasSplitTangentSequence (i : Y → X) : Prop :=
  ∃ L : (y : Y) → TangentSpace (complexModel m) (i y) →L[ℂ]
      TangentSpace (complexModel n) y,
    (∀ (y : Y) (v : TangentSpace (complexModel n) y),
      L y (mfderiv (complexModel n) (complexModel m) i y v) = v) ∧
    ∀ (x₀ : X) (y₀ : Y),
      let cX := chartAt (Coordinates m) x₀
      let cY := chartAt (Coordinates n) y₀
      ContDiffOn ℂ ω (fun z : Coordinates n =>
        let y := cY.symm z
        let D₁ : Coordinates m →L[ℂ] TangentSpace (complexModel m) (i y) :=
          mfderiv (complexModel m) (complexModel m) cX.symm (cX (i y))
        let D₂ : TangentSpace (complexModel n) y →L[ℂ] Coordinates n :=
          mfderiv (complexModel n) (complexModel n) cY y
        (D₂.comp ((L y).comp D₁) : Coordinates m →L[ℂ] Coordinates n))
        {z ∈ cY.target | i (cY.symm z) ∈ cX.source}

def HasHolomorphicNeighborhoodRetraction (i : Y → X) : Prop :=
  ∃ (U : Set X) (r : X → Y), IsOpen U ∧ range i ⊆ U ∧
    ContMDiffOn (complexModel m) (complexModel n) ω r U ∧ ∀ y : Y, r (i y) = y

theorem main :
    ∃ (m n : ℕ) (X Y : Type u)
      (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : SecondCountableTopology X) (_ : ChartedSpace (Coordinates m) X)
      (_ : IsManifold (complexModel m) ω X)
      (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : SecondCountableTopology Y) (_ : ChartedSpace (Coordinates n) Y)
      (_ : IsManifold (complexModel n) ω Y) (i : Y → X),
      IsHolomorphicEmbedding (m := m) (n := n) i ∧
        HasSplitTangentSequence (m := m) (n := n) i ∧
        ¬ HasHolomorphicNeighborhoodRetraction (m := m) (n := n) i := by
  sorry

end

end OMA.S_mo_464220
