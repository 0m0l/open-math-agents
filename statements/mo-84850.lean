import Mathlib

/-! # Cohomology of a space with coefficients in a Lie group?
https://mathoverflow.net/questions/84850

The proposed orbit construction has an algebraic obstruction, independent of smoothness.
On a connected ordered graph having an edge, its displayed formula is a group action
exactly for abelian coefficient groups. Store each edge with the higher vertex first
(the zeroth face of the increasing 1-simplex).
-/
namespace OMA.S_mo_84850

abbrev Edge {V : Type*} [LinearOrder V] (Γ : SimpleGraph V) :=
  {e : V × V // e.2 < e.1 ∧ Γ.Adj e.1 e.2}

def shift {V G : Type*} [LinearOrder V] [Group G] (Γ : SimpleGraph V)
    (g : V → G) (f : Edge Γ → G) (e : Edge Γ) : G :=
  g e.val.1 * (g e.val.2)⁻¹ * f e

theorem main : ∀ {V G : Type*} [LinearOrder V] [Group G] (Γ : SimpleGraph V),
    Γ.Connected → Nonempty (Edge Γ) →
    (((∀ f : Edge Γ → G, shift Γ 1 f = f) ∧
       (∀ (g h : V → G) (f : Edge Γ → G), shift Γ (g*h) f = shift Γ g (shift Γ h f))) ↔
       ∀ a b : G, a*b = b*a) := by sorry
end OMA.S_mo_84850
