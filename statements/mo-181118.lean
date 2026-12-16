import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# The converse of Rinot's Fact 2.5 on weak diamond

Source: https://mathoverflow.net/questions/181118 (Thomas Benjamin).
Definitions: https://arxiv.org/abs/0911.2151, §2, Definitions 2.1 and 2.3.
Credit: @mbilenko03

Work below the initial ordinal of an infinite successor cardinal. As usual,
a ladder is an order-cofinal subset of the initial segment below its index,
of order type the cofinality of that index. Uniformization is required at
limit indices only, as in Definition 2.1.
-/

namespace OMA.S_mo_181118

open Order
open scoped Ordinal

universe u

abbrev Prefix {κ : Ordinal.{u}} (α : κ.ToType) := {β : κ.ToType // β < α}

abbrev Ladders {κ : Ordinal.{u}} (S : Set κ.ToType) :=
  (α : S) → Set (Prefix α.val)

/-- Definition 2.1: each ladder is cofinal and has the least possible order type. -/
def IsLadderSystem {κ : Ordinal.{u}} {S : Set κ.ToType} (L : Ladders S) : Prop :=
  ∀ α : S, IsCofinal (L α) ∧
    typeLT (L α) = (Ordinal.cof (Ordinal.ToType.toOrd α.val).val).ord

/-- Every local two-colouring agrees with a single global colouring on a tail of
each ladder whose index is a limit ordinal. -/
def Uniformizes {κ : Ordinal.{u}} {S : Set κ.ToType} (L : Ladders S) : Prop :=
  ∀ F : (α : S) → (L α) → Bool,
    ∃ f : κ.ToType → Bool, ∀ α : S,
      IsSuccLimit (Ordinal.ToType.toOrd α.val).val →
      ∃ γ : Prefix α.val, ∀ β : L α, γ ≤ β.val → F α β = f β.val.val

/-- Definition 2.3, viewing the colouring on the disjoint union of all binary
initial segments as an indexed family on those segments. -/
def WeakDiamond {κ : Ordinal.{u}} (S : Set κ.ToType) : Prop :=
  ∀ F : (α : κ.ToType) → (Prefix α → Bool) → Bool,
    ∃ g : κ.ToType → Bool, ∀ f : κ.ToType → Bool,
      IsStationary {α | α ∈ S ∧ F α (fun β => f β.val) = g α}

/-- Is the obstruction to two-colour ladder uniformization sufficient for weak diamond? -/
theorem main : ∀ lam : Cardinal.{u}, Cardinal.aleph0 ≤ lam →
    ∀ S : Set ((Order.succ lam).ord).ToType, IsStationary S →
      (∀ L : Ladders S, IsLadderSystem L → ¬ Uniformizes L) → WeakDiamond S := by
  sorry

end OMA.S_mo_181118
