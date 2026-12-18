import Mathlib
/-! # Is there an analytic P-ideal on ω which is not Σ⁰₂ and not Π⁰₃-complete?
Source: https://mathoverflow.net/questions/218510
The statement asks for a proper ideal on ℕ containing every finite set, such that
every sequence of its members has an upper bound in the ideal modulo finite sets.
The ideal is viewed as a subset of Cantor space via characteristic functions
and is a continuous image of Baire space. Both spaces use products of discrete topologies.
The ideal is neither Fσ nor Π⁰₃-complete. Completeness means membership in Π⁰₃
and continuous reducibility of every Π⁰₃ subset of Baire space to the ideal. -/
namespace OMA.S_mo_218510

def IsPi03 {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsGδ (F n)ᶜ) ∧ S = ⋂ n, F n

theorem main :
    letI : TopologicalSpace ℕ := ⊥
    letI : TopologicalSpace (Fin 2) := ⊥
    ∃ I : Order.Ideal (Set ℕ),
      let S : Set (ℕ → Fin 2) := {x | {n : ℕ | x n = 1} ∈ I}
      (Set.univ : Set ℕ) ∉ I ∧
        (∀ A : Set ℕ, A.Finite → A ∈ I) ∧
        (∀ A : ℕ → Set ℕ, (∀ n, A n ∈ I) →
          ∃ B : Set ℕ, B ∈ I ∧ ∀ n, (A n \ B).Finite) ∧
        (∃ f : (ℕ → ℕ) → (ℕ → Fin 2), Continuous f ∧ Set.range f = S) ∧
        ¬ IsGδ Sᶜ ∧
        ¬ (IsPi03 S ∧ ∀ A : Set (ℕ → ℕ), IsPi03 A →
          ∃ f : (ℕ → ℕ) → (ℕ → Fin 2), Continuous f ∧ f ⁻¹' S = A) := by
  sorry

end OMA.S_mo_218510