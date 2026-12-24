import OMAReductions.R_mo_514128_R1

namespace OMA.R_mo_514128_R1_H2_R1

open scoped Manifold ContDiff
open OMA.S_mo_514128 (V IsProjective TrivialCanonical Cochain δ cup)

/-- Diagonal case: fourth powers of a single degree-two cocycle (`a = d`). -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    (∃ a : Cochain X 2, δ a = 0 ∧ ¬ ∃ t : Cochain X 3, cup a a = δ t) →
    ∀ a : Cochain X 2, δ a = 0 →
      ∃ b : Cochain X 7, cup (cup a a) (cup a a) = δ b

/-- Off-diagonal case: cup products of squares of distinct degree-two cocycles (`a ≠ d`). -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    (∃ a : Cochain X 2, δ a = 0 ∧ ¬ ∃ t : Cochain X 3, cup a a = δ t) →
    ∀ a d : Cochain X 2, a ≠ d → δ a = 0 → δ d = 0 →
      ∃ b : Cochain X 7, cup (cup a a) (cup d d) = δ b

theorem main : H1 → H2 → OMA.R_mo_514128_R1.H2 := by
  intro h1 h2 X _ _ _ _ _ _ _ hp hk hex a d ha hd
  by_cases had : a = d
  · subst had
    exact h1 X hp hk hex a ha
  · exact h2 X hp hk hex a d had ha hd

end OMA.R_mo_514128_R1_H2_R1
