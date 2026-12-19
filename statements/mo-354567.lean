import Mathlib

open Filter

namespace OMA.S_mo_354567

def Dominating (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, g ≤ᶠ[Filter.atTop] f

def Unbounded (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ f ≤ᶠ[Filter.atTop] g

def UDominating (U : Ultrafilter ℕ) (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, g ≤ᶠ[(U : Filter ℕ)] f

noncomputable def b : Cardinal :=
  sInf {c : Cardinal | ∃ F : Set (ℕ → ℕ), Unbounded F ∧ c = Cardinal.mk (F : Type)}

noncomputable def d : Cardinal :=
  sInf {c : Cardinal | ∃ F : Set (ℕ → ℕ), Dominating F ∧ c = Cardinal.mk (F : Type)}

noncomputable def cofGerm (U : Ultrafilter ℕ) : Cardinal :=
  sInf {c : Cardinal | ∃ F : Set (ℕ → ℕ), UDominating U F ∧ c = Cardinal.mk (F : Type)}

theorem main :
    ∀ (U : Ultrafilter ℕ),
      (∀ s : Finset ℕ, (s : Set ℕ) ∉ (U : Filter ℕ)) →
      b ≤ cofGerm U ∧ cofGerm U ≤ d := by
  sorry

end OMA.S_mo_354567
