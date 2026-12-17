import Mathlib

/- Source: https://mathoverflow.net/questions/259966
   The Grauert–Röhrl theorem gives a single holomorphic trivialization
   for any holomorphic vector bundle of finite rank on an open Riemann
   surface. In particular the isomorphism class at each rank is unique,
   including when the base has infinite genus. -/

namespace OMA.S_mo_259966

open Bundle
open scoped Manifold ContDiff

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X],
      ¬ IsCompact (Set.univ : Set X) →
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
        (V : X → Type) [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
        [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
        [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ, ℂ)],
        ∃ e : Trivialization F (TotalSpace.proj : TotalSpace F V → X),
          e.baseSet = Set.univ ∧
          ∃ h : e.IsLinear ℂ,
            letI := h
            ∀ (e' : Trivialization F (TotalSpace.proj : TotalSpace F V → X))
              [MemTrivializationAtlas e'],
              ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
                (fun b => (e'.coordChangeL ℂ e b : F →L[ℂ] F)) e'.baseSet ∧
              ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
                (fun b => (e.coordChangeL ℂ e' b : F →L[ℂ] F)) e'.baseSet := by
  sorry

end OMA.S_mo_259966
