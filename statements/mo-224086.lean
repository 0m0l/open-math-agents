import Mathlib

namespace OMA.S_mo_224086

open scoped commutatorElement
namespace WordTest
noncomputable section
variable {G : Type} [Group G]

open Classical in
/-- Probability that the product of n independent commutators belongs to A.
Each step appends [x,y] with x and y independent uniform samples from S.
We only test nonempty S. -/
def prob (S : Finset G) : ℕ → Set G → ℝ
  | 0, A => if (1 : G) ∈ A then 1 else 0
  | n + 1, A =>
      (∑ p ∈ S ×ˢ S, prob S n {g | g * ⁅p.1, p.2⁆ ∈ A}) /
        ((S ×ˢ S).card : ℝ)

/-- A uniform lower bound for all word lengths on a fixed sampling set. -/
def passes (S : Finset G) (K : Subgroup G) : Prop :=
  ∃ c : ℝ, 1 / 2 < c ∧ ∀ n : ℕ, c ≤ prob S n K

def step (H : Subgroup G) : Subgroup G :=
  sInf {K : Subgroup G | ∀ S : Finset G, S.Nonempty → (↑S : Set G) ⊆ H → passes S K}

/-- Start at G and take intersections at limit ordinals. -/
def series (f : Subgroup G → Subgroup G) (a : Ordinal.{0}) : Subgroup G :=
  Ordinal.limitRecOn (motive := fun _ => Subgroup G) a ⊤ (fun _ H => f H)
    (fun b _ prev => ⨅ i : Set.Iio b, prev i.val i.property)

def derived (G : Type) [Group G] := series (fun H : Subgroup G => ⁅H, H⁆)

def hypoabelian (G : Type) [Group G] : Prop :=
  ∃ a : Ordinal.{0}, derived G a = ⊥

end
end WordTest

open WordTest

/-- The probabilistic criterion detects hypoabelian groups and recovers
the full ordinal filtration, hence also its first trivial stage. -/
theorem main : ∀ (G : Type) [Group G],
    (∀ (S : Finset G), S.Nonempty → ∀ K : Subgroup G,
      passes S K ↔ ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ K) ∧
    (∀ a : Ordinal.{0}, series (step (G := G)) a = derived G a) ∧
    (hypoabelian G ↔ ∃ a : Ordinal.{0}, series (step (G := G)) a = ⊥) := by sorry

end OMA.S_mo_224086
