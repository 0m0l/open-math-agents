import Mathlib

/-!
# Large discrete families of normal measures
Source: https://mathoverflow.net/questions/227709

The post asks whether there can be a discrete family of κ⁺ normal measures
with smaller intersections but no almost disjoint discretizing family, and
whether there can be κ⁺ normal measures without such a discrete family.

Every discrete family of size κ⁺ has an almost disjoint discretizing family.
If there are at least κ⁺ normal measures, such a family exists. Both proposed
separations are therefore impossible, including the first one in the
canonical model mentioned in the question.

We use the initial ordinal of cardinal κ and index the families by the
initial ordinal of the successor cardinal. A normal measure is an ultrafilter
containing the final segments and closed under diagonal intersection.
Membership gives the basic Stone neighborhoods used to test discretization.
The page contains no proof of either conclusion.
-/

namespace OMA.S_mo_227709

open Filter Cardinal Set

universe u

structure NormalMeasure (α : Type u) [LinearOrder α] where
  ultrafilter : Ultrafilter α
  tails : ∀ a : α, Ioi a ∈ ultrafilter
  diagonal : ∀ f : α → Set α, (∀ a, f a ∈ ultrafilter) →
    {b | ∀ a < b, b ∈ f a} ∈ ultrafilter

def Discretizes {α β : Type u} [LinearOrder α]
    (e : β ↪ NormalMeasure α) (x : β → Set α) : Prop :=
  ∀ i, x i ∈ (e i).ultrafilter ∧ ∀ j, j ≠ i → x i ∉ (e j).ultrafilter

def BoundedIntersections {α β : Type u} [LinearOrder α] (x : β → Set α) : Prop :=
  ∀ i j, i ≠ j → ∃ a : α, x i ∩ x j ⊆ Iic a

theorem main :
    ∀ κ : Cardinal.{u}, ℵ₀ < κ →
      let α := κ.ord.ToType
      let β := (Order.succ κ).ord.ToType
      (∀ (e : β ↪ NormalMeasure α) (x : β → Set α), Discretizes e x →
        ∃ y : β → Set α, Discretizes e y ∧ BoundedIntersections y) ∧
      (Order.succ κ ≤ #(NormalMeasure α) →
        ∃ (e : β ↪ NormalMeasure α) (x : β → Set α),
          Discretizes e x ∧ BoundedIntersections x) := by
  sorry

end OMA.S_mo_227709
