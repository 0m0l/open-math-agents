import Mathlib

/-!
Source: https://mathoverflow.net/questions/298826

For each first-order theory T, is there a countable ordinal α such that every strictly
increasing elementary chain of models of T indexed by α has an expanded union
elementarily equivalent to an ω₁-like structure? The expansion uses one fresh binary
relation, with x ≤ y when every stage containing y also contains x. In the target model
the carrier has cardinality ℵ₁ and each weak initial segment has cardinality ℵ₀.

The index ordinal is nonzero because a chain of length zero has no nonempty union
structure. The stages are nonempty models. We describe them as elementary substructures
of their union, using the elementary chain theorem. The size bound in the source applies
to the motivating uncountable-regular-cardinal theorem. The countable-ordinal question
does not require a size bound on the stages.
-/

namespace OMA.S_mo_298826

open FirstOrder Language
open scoped FirstOrder Cardinal

/-- Add the chain relation to the base structure. -/
def expand (L : FirstOrder.Language.{0, 0}) (M : Type) (s : L.Structure M)
    (r : M → M → Prop) : (L.sum Language.order).Structure M where
  funMap := fun f v => f.elim (fun g => s.funMap g v) Empty.elim
  RelMap := fun p v =>
    match p with
    | .inl g => s.RelMap g v
    | .inr .le => r (v 0) (v 1)

/-- Interpret the added relation in an expanded structure. -/
def rankLE {L : FirstOrder.Language.{0, 0}} {M : Type} (s : (L.sum Language.order).Structure M)
    (x y : M) : Prop :=
  s.RelMap (.inr Language.orderRel.le) ![x, y]

theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory),
      ∃ α : Ordinal.{0}, α ≠ 0 ∧ Countable α.ToType ∧
        ∀ (M : Type) (s : L.Structure M)
          (A : α.ToType → @Language.ElementarySubstructure L M s),
          StrictMono A →
          (∀ i, Nonempty (A i)) →
          (∀ x : M, ∃ i, x ∈ A i) →
          @Language.Theory.Model L M s T →
          let sStar := expand L M s (fun x y => ∀ i, y ∈ A i → x ∈ A i)
          ∃ (B : Type) (sB : (L.sum Language.order).Structure B),
            @Language.ElementarilyEquivalent (L.sum Language.order) M B sStar sB ∧
            Cardinal.mk B = ℵ₁ ∧
            ∀ b : B, Cardinal.mk {x : B // rankLE sB x b} = ℵ₀ := by
  sorry

end OMA.S_mo_298826
