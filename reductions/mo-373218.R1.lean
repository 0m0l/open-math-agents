import OMAStatements.S_mo_373218

/- Credit: @bigdegenenergy

For the affine-chart case, identify the two copies of the complex affine
line by matching their chart coordinates. Compactness and Hausdorffness
identify both carriers with the one-point compactification of that line,
so the identification extends to a homeomorphism matching the omitted
points. In local coordinates the map and its inverse are holomorphic away
from those points by the transition law. At the omitted points the
coordinate expressions are continuous, so removability yields holomorphicity
there too, and hence real smoothness in both directions.

The second hypothesis covers precisely the cases not covered by this argument.
-/

namespace OMA.R_mo_373218_R1

open OMA.S_mo_373218 (Atlas Fano SmoothMap)

/-- Affine-chart case for Fano curves (the model `Fin 1 → ℂ` is the complex line). -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas 1 X),
    Fano A → Fano B →
    (∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) →
    (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ) →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

/-- The complementary Fano pairs: another dimension, or a missing affine chart. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas n X),
    Fano A → Fano B →
    ¬ (n = 1 ∧
      (∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) ∧
      (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ)) →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_373218.main := by
  classical
  intro h₁ h₂ n X instTop instT2 instCompact instConnected A B hA hB
  by_cases hc : n = 1 ∧
      (∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) ∧
      (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ)
  · obtain ⟨hn, ha, hb⟩ := hc
    subst n
    exact h₁ X A B hA hB ha hb
  · exact h₂ n X A B hA hB hc

end OMA.R_mo_373218_R1
