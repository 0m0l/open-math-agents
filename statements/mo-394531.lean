import Mathlib
namespace OMA.S_mo_394531

open scoped commutatorElement

def surf {G : Type} [Group G] {m : ℕ} (x : Fin m × Bool → G) : G :=
  (List.ofFn fun i : Fin m => ⁅x (i,true), x (i,false)⁆).prod

def step {α : Type} (n : ℕ) : FreeGroup α →* FreeGroup (α × (Fin n × Bool)) :=
  FreeGroup.lift fun a => surf (fun i : Fin n × Bool => FreeGroup.of (a,i))

/-- Handle curves at the successive stages, starting with the initial surface. -/
def Curves (n : ℕ) : ℕ → Type
  | 0 => Fin n × Bool
  | k+1 => Curves n k × (Fin n × Bool)

/-- Increasing union model of the fundamental group in the question.
Each handle curve is identified with the boundary of its own new surface. -/
structure Grope (n : ℕ) (G : Type) [Group G] where
  inc : ∀ k, FreeGroup (Curves n k) →* G
  inj : ∀ k, Function.Injective (inc k)
  glue : ∀ k (w : FreeGroup (Curves n k)), inc (k+1) (step n w) = inc k w
  cover : ∀ g, ∃ k, g ∈ (inc k).range

def LengthTwo {G : Type} [Group G] (g : G) : Prop :=
  (∃ a b c d : G, g = ⁅a,b⁆ * ⁅c,d⁆) ∧ ∀ a b : G, g ≠ ⁅a,b⁆

theorem main :
    (∀ (G : Type) [Group G], Grope 3 G →
      ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, LengthTwo g) ∧
    (∀ (m n : ℕ), 0 < m → 0 < n → m ≠ n →
      ∀ (G H : Type) [Group G] [Group H], Grope m G → Grope n H →
        ¬ Nonempty (G ≃* H)) := by sorry

end OMA.S_mo_394531
