import Mathlib

/-!
# Compactness for computability of the natural order

MathOverflow question by Noah Schweber. <https://mathoverflow.net/questions/342116>

The concrete question concerns the structure `(ℕ, <)`. Every order automorphism of this
structure is the identity, so all relations satisfy the source's automorphism-invariance
condition. An equivalence `e` from a copy's domain `ℕ` to the standard `ℕ` presents the copy by
pulling back the strict order. The order and each transported relation use Mathlib's
`ComputablePred` on pairs or finite tuples of naturals. The presenting equivalence is arbitrary.

The sequence may contain relations of different finite arities. Computability is required for
each relation separately, matching the source's allowance for nonuniform computability. The
left side asks for a computable copy for each finite prefix, and the right side asks for a
single computable copy for the entire sequence.
-/

namespace OMA.S_mo_342116

def PresentsOrder (e : ℕ ≃ ℕ) : Prop :=
  ComputablePred (fun xy : ℕ × ℕ => e xy.1 < e xy.2)

def PresentsRelation {r : ℕ} (e : ℕ ≃ ℕ) (R : (Fin r → ℕ) → Prop) : Prop :=
  ComputablePred (fun x : Fin r → ℕ => R (e ∘ x))

theorem main :
    ∀ (arity : ℕ → ℕ) (R : (i : ℕ) → (Fin (arity i) → ℕ) → Prop),
      (∀ n : ℕ, ∃ e : ℕ ≃ ℕ, PresentsOrder e ∧ ∀ i < n, PresentsRelation e (R i)) ↔
        (∃ e : ℕ ≃ ℕ, PresentsOrder e ∧ ∀ i, PresentsRelation e (R i)) := by
  sorry

end OMA.S_mo_342116
