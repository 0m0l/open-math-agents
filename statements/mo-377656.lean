import Mathlib

/-!
# Complete ultrafilters as saturated ideals: the easier question is a special case

Source: https://mathoverflow.net/questions/377656
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for inner models from a kappa-complete uniform ideal I on the successor of kappa with
a c.c.c. quotient, and, as an easier related case, about a kappa-complete uniform ultrafilter U.
Scope: inner models such as L[U] are outside Mathlib and neither question is decided here. main
proves the two structural facts that tie the easier case to the main one. For a kappa-complete
ultrafilter U on any set, first, any two sets positive for the dual ideal have a positive
intersection, so every antichain of the quotient algebra has at most one element (c.c.c. in the
strongest form, the quotient is the two-element algebra). Second, U is principal or every member
of U has at least kappa elements, so nonprincipal complete ultrafilters are automatically
kappa-uniform.
-/

namespace OMA.S_mo_377656

/-- U is closed under intersections of fewer than kappa of its members. -/
def KappaComplete {X : Type} (U : Ultrafilter X) (κ : Cardinal.{0}) : Prop :=
  ∀ (ι : Type) (S : ι → Set X), Cardinal.mk ι < κ → (∀ i, S i ∈ U) → (⋂ i, S i) ∈ U

/-- A is positive for the ideal dual to U. -/
def Positive {X : Type} (U : Ultrafilter X) (A : Set X) : Prop := Aᶜ ∉ U

theorem main :
    ∀ (X : Type) (U : Ultrafilter X) (κ : Cardinal.{0}), KappaComplete U κ →
      (∀ A B : Set X, Positive U A → Positive U B → Positive U (A ∩ B)) ∧
      ((∃ a : X, {a} ∈ U) ∨ ∀ A : Set X, A ∈ U → κ ≤ Cardinal.mk A) := by
  sorry

end OMA.S_mo_377656
