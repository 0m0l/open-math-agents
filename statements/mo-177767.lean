import Mathlib

/-!
# A twisted self-dual subgroup lattice

Source: https://mathoverflow.net/questions/177767
Credit: @lightsmite

Question (Minimus Heximus, MathOverflow 177767, 2014-08-04): "A lattice `(X, ≤)` is twisted
self-dual iff it is self-dual but there is not any self-duality `f : X → X` with `f ∘ f = 1_X`.
Is there any group with lattice of all its subgroups twisted self-dual?" The question has no
answers on MathOverflow.

Formalization notes:
* `main` states the affirmative alternative: some group has a twisted self-dual subgroup lattice.
  No `answer(...)` is used.
* A self-duality of a lattice `X` is an order isomorphism `f : X ≃o Xᵒᵈ` (an order-reversing
  bijection `X → X`). Viewed as a map `X → X` it is `x ↦ ofDual (f x)`, so `f ∘ f = 1_X` reads
  `ofDual (f (ofDual (f x))) = x` for all `x`.
* "Group" is any group, finite or infinite; the lattice is Mathlib's `Subgroup G` ordered by
  inclusion. The group is taken in `Type`.
* Sanity check of the definitions (brute force over the subgroup lattices, Python): `C₁₂`,
  `C₂ × C₄`, `C₂³` and `S₃` have self-dual subgroup lattices with an involutive self-duality (so
  they are not twisted), while `D₈` and `Q₈` have subgroup lattices that are not self-dual.
-/

namespace OMA.S_mo_177767

/-- A partial order is twisted self-dual: it admits an order-reversing bijection onto itself, but
no such bijection is an involution. -/
def IsTwistedSelfDual (α : Type*) [PartialOrder α] : Prop :=
  Nonempty (α ≃o αᵒᵈ) ∧
    ∀ f : α ≃o αᵒᵈ, ¬ ∀ x : α, OrderDual.ofDual (f (OrderDual.ofDual (f x))) = x

theorem main : ∃ (G : Type) (_ : Group G), IsTwistedSelfDual (Subgroup G) := by
  sorry

end OMA.S_mo_177767
