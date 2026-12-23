import Mathlib

namespace OMA.S_mo_512703

def doubleCosetSetoid {G : Type} [Group G] (A B : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ a ∈ A, ∃ b ∈ B, g₁ = a * g₂ * b
  iseqv :=
    ⟨fun g => ⟨1, A.one_mem, 1, B.one_mem, by simp⟩,
     fun ⟨a, ha, b, hb, h⟩ =>
       ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by
         rw [h]
         group⟩,
     fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ =>
       ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₂ * b₁, B.mul_mem hb₂ hb₁, by
         rw [h₁, h₂]
         group⟩⟩

abbrev DoubleCoset {G : Type} [Group G] (A B : Subgroup G) : Type :=
  Quotient (doubleCosetSetoid A B)

def swapDoubleCoset {G : Type} [Group G] (A B : Subgroup G) :
    DoubleCoset (A.prod A) (B.prod B) → DoubleCoset (A.prod A) (B.prod B) :=
  Quotient.map Prod.swap (by
    rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, h⟩
    cases h
    exact ⟨⟨a₂, a₁⟩, ⟨ha₂, ha₁⟩, ⟨b₂, b₁⟩, ⟨hb₂, hb₁⟩, rfl⟩)

def swapOrbitSetoid {G : Type} [Group G] (A B : Subgroup G) :
    Setoid (DoubleCoset (A.prod A) (B.prod B)) where
  r x y := x = y ∨ x = swapDoubleCoset A B y
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun {x y} h => by
       rcases h with rfl | rfl
       · exact Or.inl rfl
       · right
         refine Quotient.inductionOn y fun p => ?_
         cases p
         rfl,
     fun {x y z} h₁ h₂ => by
       rcases h₁ with rfl | rfl
       · exact h₂
       · rcases h₂ with rfl | rfl
         · exact Or.inr rfl
         · left
           refine Quotient.inductionOn z fun p => ?_
           cases p
           rfl⟩

abbrev SwapOrbit {G : Type} [Group G] (A B : Subgroup G) : Type :=
  Quotient (swapOrbitSetoid A B)

theorem main :
    ∀ (G : Type) [Group G] (A B : Subgroup G),
      Nat.card (DoubleCoset A B) = 2 →
      Nat.card (DoubleCoset (A.prod A) (B.prod B)) = 4 ∧
      Nat.card (SwapOrbit A B) = 3 := by
  sorry

end OMA.S_mo_512703
