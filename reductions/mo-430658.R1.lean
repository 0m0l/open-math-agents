import OMAStatements.S_mo_430658
import Mathlib.Topology.GDelta.Basic

namespace OMA.R_mo_430658_R1

open Cardinal

/-- Complements that are countable intersections of open sets, including complements of
countable subsets. The hypothesis on the alphabet only needs infinitude in this case. -/
def H1 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [DiscreteTopology K], ℵ₀ ≤ #K →
    ∀ A : Set (ℕ → K), IsGδ (Aᶜ : Set (ℕ → K)) →
      ∃ (F : Set (ℕ → K)) (f : F → (Aᶜ : Set (ℕ → K))),
        IsClosed F ∧ Continuous f ∧ Function.Bijective f

/-- Complements that are not countable intersections of open sets. -/
def H2 : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [DiscreteTopology K], ℵ₁ ≤ #K → #K < 𝔠 →
    ∀ A : Set (ℕ → K), #A ≤ #K → ¬ IsGδ (Aᶜ : Set (ℕ → K)) →
      ∃ (F : Set (ℕ → K)) (f : F → (Aᶜ : Set (ℕ → K))),
        IsClosed F ∧ Continuous f ∧ Function.Bijective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_430658.main := by
  intro h₁ h₂ K _ _ hK₁ hKc A hA
  by_cases h : IsGδ (Aᶜ : Set (ℕ → K))
  · exact h₁ K (Cardinal.aleph0_lt_aleph_one.le.trans hK₁) A h
  · exact h₂ K hK₁ hKc A hA h

end OMA.R_mo_430658_R1
