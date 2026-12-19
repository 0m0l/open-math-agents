import Mathlib

/-!
# Generating functions and maximal subword order types

Source: https://mathoverflow.net/questions/237188
Credit: @AlexxRussell

Comment 1 asks whether the maximal order type of a rational language under scattered
subword inclusion is determined by its ordinary length generating function, or conversely.
The coefficients of that series are the numbers of words of each length. The two
questions below concern languages over a common finite alphabet.
-/

namespace OMA.S_mo_237188

/-- The coefficients of the ordinary word-length generating function. -/
noncomputable def lengthProfile {α : Type} (L : Language α) (n : ℕ) : ℕ :=
  Nat.card {w : List α // w ∈ L ∧ w.length = n}

abbrev Words {α : Type} (L : Language α) := {w : List α // w ∈ L}

/-- Order types of well-orders extending the strict scattered subword order. -/
def extensionTypes {α : Type} (L : Language α) : Set Ordinal.{0} :=
  {o | ∃ (r : Words L → Words L → Prop) (hr : IsWellOrder (Words L) r),
    (∀ a b, a.val.Sublist b.val → a ≠ b → r a b) ∧ @Ordinal.type (Words L) r hr = o}

/-- The least upper bound of all such extension types. -/
noncomputable def maximalType {α : Type} (L : Language α) : Ordinal.{0} :=
  sSup (extensionTypes L)

theorem main :
    (¬ ∀ (α : Type) [Fintype α] (L M : Language α),
      L.IsRegular → M.IsRegular → lengthProfile L = lengthProfile M →
      maximalType L = maximalType M) ∧
    (¬ ∀ (α : Type) [Fintype α] (L M : Language α),
      L.IsRegular → M.IsRegular → maximalType L = maximalType M →
      lengthProfile L = lengthProfile M) := by
  sorry

end OMA.S_mo_237188
