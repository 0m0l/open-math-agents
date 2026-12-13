import Mathlib
/-! # Dual of idempotent semirings
https://mathoverflow.net/questions/91717

Use complex algebras: powersets equipped with setwise addition and multiplication and the two singleton constants. Arrows preserve arbitrary unions and complements and are lax for the two operations and constants. -/
namespace OMA.S_mo_91717
open scoped Pointwise
structure Arr (S R : Type*) [Semiring S] [Semiring R] where
  map : Set S → Set R
  unions : ∀ U : Set (Set S), map (⋃₀ U) = ⋃₀ (map '' U)
  compl : ∀ A, map Aᶜ = (map A)ᶜ
  plus : ∀ A B, map A + map B ⊆ map (A + B)
  times : ∀ A B, map A * map B ⊆ map (A * B)
  zero : (0 : Set R) ⊆ map 0
  one : (1 : Set R) ⊆ map 1

def inv {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) : Arr S R where
  map := Set.preimage f
  unions := fun U => by ext; simp
  compl := fun _ => rfl
  plus := fun _ _ _ ⟨a,ha,b,hb,e⟩ => e ▸ ⟨f a,ha,f b,hb,(f.map_add a b).symm⟩
  times := fun _ _ _ ⟨a,ha,b,hb,e⟩ => e ▸ ⟨f a,ha,f b,hb,(f.map_mul a b).symm⟩
  zero := fun _ h => by obtain rfl := Set.mem_singleton_iff.mp h; exact f.map_zero
  one := fun _ h => by obtain rfl := Set.mem_singleton_iff.mp h; exact f.map_one

def AtomsGenerate (R : Type*) [Semiring R] : Prop := ∃ F : Finset R, ∀ C : Set (Set R),
  (∀ x ∈ F, ({x} : Set R) ∈ C) → (0 : Set R) ∈ C → (1 : Set R) ∈ C →
  (∀ A ∈ C, ∀ B ∈ C, A + B ∈ C ∧ A * B ∈ C) → ∀ x : R, ({x} : Set R) ∈ C

theorem main : ∀ (R S T : Type*) [Semiring R] [Semiring S] [Semiring T],
  (∀ x : R, x+x=x) → (∀ x : S, x+x=x) → (∀ x : T, x+x=x) →
  Function.Bijective (@inv R S _ _) ∧ (inv (RingHom.id R)).map = id ∧
  (∀ (f : R →+* S) (g : S →+* T), (inv (g.comp f)).map = (inv f).map ∘ (inv g).map) ∧
  ((∃ F : Finset R, Subsemiring.closure (F : Set R) = ⊤) ↔ AtomsGenerate R) := by sorry
end OMA.S_mo_91717
