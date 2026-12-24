import Mathlib

/-!
Source: https://mathoverflow.net/questions/222958
Credit: @Kay0k1

Critical-sequence obstruction for the ordinal action, applicable to either
rank height when the action below lambda has the indicated properties.
For a strictly increasing map moving k upward and continuous at existing
omega-chain suprema, absence of a fixed point above k is equivalent to
cofinality of the iterates, provided bounded chains have suprema. In that
case even a finite cofinal set is impossible. This isolates the cofinality
obstruction; it does not derive fixed-point exclusion from elementarity
or establish forcing consistency.
-/

namespace OMA.S_mo_222958

def CofinalSeq {A : Type} [LinearOrder A] (s : ℕ → A) : Prop :=
  ∀ a, ∃ n, a ≤ s n

theorem main :
    ∀ (A : Type) [LinearOrder A] (j : A → A) (k : A),
      StrictMono j → k < j k →
      (∀ s : ℕ → A, StrictMono s → BddAbove (Set.range s) →
        ∃ a, IsLUB (Set.range s) a) →
      (∀ (s : ℕ → A) a, StrictMono s → IsLUB (Set.range s) a →
        IsLUB (Set.range (j ∘ s)) (j a)) →
      ((¬ ∃ a, k < a ∧ j a = a) ↔
        CofinalSeq (fun n => j^[n] k) ∧
        ∀ F : Finset A, ∃ n : ℕ, ∀ a ∈ F, a < j^[n] k) := by
  sorry

end OMA.S_mo_222958
