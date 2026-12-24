import Mathlib

/-!
# Ultrafilters: existence from choice, and primeness

Source: https://mathoverflow.net/questions/249885
Credit: @vince-gonzalez

The post asks for which partial orders the Axiom of Choice is needed to prove that an ultrafilter
exists, noting that under AC every partial order has one, while for particular orders (atomic ones,
or the tree of finite integer sequences) an ultrafilter can be produced in ZF alone.

Formalized here are the two facts the question is posed against, for ultrafilters on a type. First,
the AC-backed existence statement: every filter that is not the trivial one extends to an
ultrafilter. Second, the primeness property that makes ultrafilters what they are: a union belongs
to the ultrafilter exactly when one of the two sets does.

NOT captured: the independence question itself, which asks whether "there exists an ultrafilter on
P" can fail in a model of ZF. Lean's ambient type theory has choice available, so no statement here
distinguishes ZF from ZFC, and the partial-order setting of the post is replaced by the filter-on-a-
type setting Mathlib provides.
-/

namespace OMA.S_mo_249885

theorem main :
    (∀ (α : Type) (f : Filter α), f.NeBot → ∃ u : Ultrafilter α, (u : Filter α) ≤ f) ∧
      (∀ (α : Type) (u : Ultrafilter α) (s t : Set α), s ∪ t ∈ u ↔ s ∈ u ∨ t ∈ u) := by
  sorry

end OMA.S_mo_249885
