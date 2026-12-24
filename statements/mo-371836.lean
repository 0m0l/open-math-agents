import Mathlib

namespace OMA.S_mo_371836

open Set Topology

/-- One bit per subspace A. Arbitrarily small open neighbourhoods U of A
have only constant classes in [U, Bool]. Refinement indexes the local
question. No transition maps enter the homotopy test on U. -/
def Profile {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ V : Set X, IsOpen V → A ⊆ V →
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ U ⊆ V ∧
      ∀ f : C(U, Bool), ∃ b : Bool, f.Homotopic (ContinuousMap.const U b)

/-- The comparison takes only the Boolean profile. No topology on X is
an argument. The model is a compact Hausdorff CW space on the same set. -/
def CWProfile {X : Type} (p : Set X → Prop) : Prop :=
  ∃ t : TopologicalSpace X, @CompactSpace X t ∧ @T2Space X t ∧
    Nonempty (@CWComplex X t univ) ∧ ∀ A : Set X, p A ↔ @Profile X t A

/-- Dimension independent, hence in particular for covering dimension at most three. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X],
    Nonempty (CWComplex (univ : Set X)) ↔ CWProfile (Profile (X := X)) := by sorry

end OMA.S_mo_371836
