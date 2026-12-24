import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Isomorphisms modulo the nonstationary ideal after adding a Cohen subset of ω₁

Source: https://mathoverflow.net/questions/368240 (skew).
Formalization: accorneroluca, with Codex (gpt-6).

Use the Boolean-valued interpretation of forcing (Jech, *Set Theory*, ch. 14).
`Add(ω₁)` has countable partial binary functions as conditions and preserves
ω₁ by countable closure. No assumption on the continuum is needed. A subset
of ω₁ in the extension has a name assigning to each ordinal its Boolean
membership value. This applies also to the clubs witnessing nonstationarity.
-/

namespace OMA.S_mo_368240

abbrev Index := (Ordinal.omega 1 : Ordinal.{0}).ToType

/-- A condition specifies bits on a countable subset of ω₁. -/
structure Condition where
  bits : Index → Option Bool
  countable : {α | bits α ≠ none}.Countable

def extendsCondition (p q : Condition) : Prop :=
  ∀ α b, q.bits α = some b → p.bits α = some b

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Any dense embedding into the nonzero part of a complete Boolean algebra
presents the Boolean completion. Stronger conditions have smaller values. -/
def presentsCompletion (e : Condition → B) : Prop :=
  (∀ p, e p ≠ ⊥) ∧ (∀ p q, e p ≤ e q ↔ extendsCondition p q) ∧
  ∀ b : B, b ≠ ⊥ → ∃ p, e p ≤ b

abbrev SubsetName (B : Type) := Index → B

noncomputable section

/-- Boolean membership in the generic color class with bit `b`. -/
def color (e : Condition → B) (b : Bool) : SubsetName B := fun α =>
  ⨆ p : {p : Condition // p.bits α = some b}, e p.val

/-- Boolean truth of cofinality of `C` below the nonzero ordinal `δ`.
Strict inequalities ensure successors cannot be accumulation points. -/
def cofinalBelow (C : SubsetName B) (δ : Index) : B :=
  ⨅ α : {α : Index // α < δ},
    ⨆ β : {β : Index // α.val < β ∧ β < δ}, C β.val

/-- Unboundedness in ω₁ and closure at every nonzero limit point. -/
def clubValue (C : SubsetName B) : B :=
  (⨅ α : Index, ⨆ β : {β : Index // α < β}, C β.val) ⊓
    (⨅ δ : {δ : Index // ∃ α, α < δ}, (cofinalBelow C δ.val)ᶜ ⊔ C δ.val)

/-- Some club in the extension is disjoint from this subset. -/
def nonstationaryValue (A : SubsetName B) : B :=
  ⨆ C : SubsetName B, clubValue C ⊓ (⨅ α : Index, (A α ⊓ C α)ᶜ)

/-- Inclusion modulo NS, after intersecting both representatives with `X`. -/
def quotientLE (X A D : SubsetName B) : B :=
  nonstationaryValue (fun α => X α ⊓ A α ⊓ (D α)ᶜ)

/-- An internal order isomorphism of the two quotients. The map on names
preserves and reflects the Boolean truth of order, so it respects equality
of classes on every condition. The last clause gives a preimage up to
equality with truth value one. Conversely, for a forced isomorphism one
can select such representatives of its values by the forcing maximum
principle. A Boolean algebra isomorphism is equivalent to an order
isomorphism because the Boolean operations are determined by the order. -/
def quotientsIsomorphic (X Y : SubsetName B) : Prop :=
  ∃ F : SubsetName B → SubsetName B,
    (∀ A D, quotientLE X A D = quotientLE Y (F A) (F D)) ∧
    ∀ D, ∃ A, quotientLE Y (F A) D = ⊤ ∧ quotientLE Y D (F A) = ⊤

/-- Is the isomorphism forced by `Add(ω₁)`? -/
theorem main : ∀ (B : Type) [CompleteBooleanAlgebra B] (e : Condition → B),
    presentsCompletion e → quotientsIsomorphic (color e false) (color e true) := by
  sorry

end

end OMA.S_mo_368240
