import Mathlib

/-!
# Can forcing make every ordinal recursive?

Source: https://mathoverflow.net/questions/216225

The explicit yes-or-no question is whether every ground-model ordinal can
become recursive in some set-forcing extension. A recursive ordinal is the
order type of a strict well-order on a computable subset of the natural
numbers with a computable comparison. This includes finite ordinals and zero.
The source also asks more broadly about other downward-closed classes.

We use complete Boolean algebras, the regular open completions of set forcing
notions. The natural numbers and the outputs of ordinary programs on natural
inputs are absolute. Thus, below a stronger nonzero condition, a witness to
recursiveness can be given by fixed ground-model programs. The possible
isomorphism from the computable presentation to the ordinal is still a
forcing name. Its Boolean truth values for individual graph entries form
a matrix. Each row and column has join equal to the chosen condition.
Compatible entries must agree on equality and strict comparison.
-/

namespace OMA.S_mo_216225

universe u v

/-- Membership and strict comparison given by total computable Boolean functions. -/
structure ComputableOrderData where
  contains : ℕ → Bool
  precedes : ℕ × ℕ → Bool
  containsComputable : Computable contains
  precedesComputable : Computable precedes

def ComputableOrderData.Domain (D : ComputableOrderData) :=
  {n : ℕ // D.contains n = true}

def ComputableOrderData.lt (D : ComputableOrderData) (a b : D.Domain) : Prop :=
  D.precedes (a.val, b.val) = true

/-- The graph of an isomorphism with Boolean truth values below a condition.
Well-foundedness of the source comparison is allowed to follow from the
forced isomorphism. -/
structure IsIsoName {B : Type v} [CompleteBooleanAlgebra B] (D : ComputableOrderData)
    (o : Ordinal.{u}) (p : B) (w : D.Domain → o.ToType → B) : Prop where
  rows (a : D.Domain) : (⨆ b, w a b) = p
  columns (b : o.ToType) : (⨆ a, w a b) = p
  compatible {a a' : D.Domain} {b b' : o.ToType} :
    w a b ⊓ w a' b' ≠ ⊥ → (a = a' ↔ b = b') ∧ (D.lt a a' ↔ b < b')

/-- Some nonzero condition forces that the ground-model ordinal has a recursive presentation. -/
def ForceableRecursive {B : Type v} [CompleteBooleanAlgebra B] (o : Ordinal.{u}) : Prop :=
  ∃ (D : ComputableOrderData) (p : B) (w : D.Domain → o.ToType → B),
    p ≠ ⊥ ∧ IsIsoName D o p w

theorem main :
    ∀ o : Ordinal.{u}, ∃ (B : Type v) (alg : CompleteBooleanAlgebra B),
      @ForceableRecursive B alg o := by
  sorry

end OMA.S_mo_216225
