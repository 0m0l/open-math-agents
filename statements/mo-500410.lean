import Mathlib

/-!
# The two notions of ends agree (Freudenthal ends versus proper rays)
Source: https://mathoverflow.net/questions/500410
The asker compares (1) an end as a nested system of neighbourhoods of infinity (Freudenthal, Siebenmann)
with (2) the geometric group theory notion via proper rays. Here `X` is a proper metric space that is connected
and locally path connected (for example a proper geodesic space such as a Cayley graph).
(1) An end is a compatible choice, for each compact `K`, of a connected component `e K` of the complement of `K`
(compatible: `K ⊆ L` implies `e L ⊆ e K`).
(2) A proper ray is a continuous map `[0, ∞) → X` tending to infinity; two proper rays are equivalent when for
every compact `K` they eventually lie in the same component of the complement of `K`.
The theorem shows: every proper ray determines an end (a), every end is determined by a proper ray (b),
rays representing a given end are exactly the equivalent ones (c), and a ray determines its end uniquely (d).
Hence the two notions give the same set of ends.
-/

namespace OMA.S_mo_500410

/-- A Freudenthal end: for each compact `K` a component of `Kᶜ`, compatible under inclusion. -/
def IsEnd {X : Type*} [TopologicalSpace X] (e : Set X → Set X) : Prop :=
  (∀ K : Set X, IsCompact K → ∃ x ∈ Kᶜ, e K = connectedComponentIn Kᶜ x) ∧
  (∀ K L : Set X, IsCompact K → IsCompact L → K ⊆ L → e L ⊆ e K)

/-- A proper ray `[0, ∞) → X`. -/
def IsProperRay {X : Type*} [TopologicalSpace X] (r : ℝ → X) : Prop :=
  ContinuousOn r (Set.Ici 0) ∧ Filter.Tendsto r Filter.atTop (Filter.cocompact X)

/-- The ray `r` converges to the end `e`: it eventually stays in `e K` for every compact `K`. -/
def Represents {X : Type*} [TopologicalSpace X] (r : ℝ → X) (e : Set X → Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ T : ℝ, ∀ t ≥ T, r t ∈ e K

/-- Equivalence of rays: for every compact `K` they eventually lie in a common component of `Kᶜ`. -/
def RayEquiv {X : Type*} [TopologicalSpace X] (r r' : ℝ → X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ T : ℝ, ∀ s ≥ T, ∀ t ≥ T, r s ∈ connectedComponentIn Kᶜ (r' t)

theorem main : ∀ (X : Type) [MetricSpace X] [ProperSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X],
    (∀ r : ℝ → X, IsProperRay r → ∃ e : Set X → Set X, IsEnd e ∧ Represents r e) ∧
    (∀ e : Set X → Set X, IsEnd e → ∃ r : ℝ → X, IsProperRay r ∧ Represents r e) ∧
    (∀ (r r' : ℝ → X) (e : Set X → Set X), IsProperRay r → IsProperRay r' → IsEnd e →
      Represents r e → (Represents r' e ↔ RayEquiv r r')) ∧
    (∀ (r : ℝ → X) (e e' : Set X → Set X), IsEnd e → IsEnd e' →
      Represents r e → Represents r e' → ∀ K : Set X, IsCompact K → e K = e' K) := by
  sorry

end OMA.S_mo_500410
