import Mathlib
namespace OMA.S_mo_462290

namespace Compression

/-- Words of length at most n in the finite symmetric alphabet S. -/
def Ball {G : Type} [Group G] (S : Finset G) (n : ℕ) (g : G) : Prop :=
  ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g ∧ l.length ≤ n

/-- The group under consideration is H = ⟨S⟩, presented inside G.
The two estimates are the Lipschitz and compression inequalities for the
word metric. A lower bound at distance zero is unnecessary. -/
def Bounded {G : Type} [Group G] (S : Finset G) (β : ℝ) : Prop :=
  ∀ (p : ℝ), 1 ≤ p → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Subgroup.closure (S : Set G) → MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ)
    (α C c : ℝ), 0 < α → α ≤ 1 → 0 < C → 0 < c →
    (∀ x y : Subgroup.closure (S : Set G), ∀ n : ℕ,
      Ball S n ((x : G)⁻¹ * y) → ‖f y - f x‖ ≤ C * n) →
    (∀ x y : Subgroup.closure (S : Set G), ∀ n : ℕ,
      ¬ Ball S n ((x : G)⁻¹ * y) → c * ((n : ℝ) + 1) ^ α ≤ ‖f y - f x‖) →
    α ≤ β

end Compression

/-- MO 462290. A uniform gap for arbitrary maps, hence also for
equivariant maps. Commuting commutators express metabelianity. -/
theorem main : ∃ (G : Type) (_ : Group G) (S : Finset G),
    (∀ x ∈ S, x⁻¹ ∈ S) ∧ Infinite (Subgroup.closure (S : Set G)) ∧
    (∀ x y z w : G, Commute (x*y*x⁻¹*y⁻¹) (z*w*z⁻¹*w⁻¹)) ∧
    ∃ ε : ℝ, 0 < ε ∧ Compression.Bounded S (1 - ε) := by sorry
end OMA.S_mo_462290
