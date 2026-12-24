import Mathlib

/-!
Source: https://mathoverflow.net/questions/283644
Credit: @Kay0k1

Sharp conditional hierarchy bound. For the traces of levels on the
power set of K assume the usual level-size estimate and that every
subset occurs at some height of cardinality at most max(kappa,mu).
Then max(kappa,mu) successor suffices and no height below kappa
successor suffices. For mu at most kappa this gives the exact cutoff
and GCH at kappa. The small-height hypothesis is the condensation
input, not a proof of condensation for Mitchell models.
-/

namespace OMA.S_mo_283644

def CoversAll {K : Type} (L : Ordinal.{0} → Set (Set K)) (a : Ordinal.{0}) :=
  ∀ X : Set K, X ∈ L a

theorem main :
    ∀ (K : Type) (μ : Cardinal.{0}) (L : Ordinal.{0} → Set (Set K)),
      Monotone L →
      (∀ a, Cardinal.mk ↥(L a) ≤ max (Cardinal.mk K) a.card) →
      (∀ X : Set K, ∃ a, X ∈ L a ∧ a.card ≤ max (Cardinal.mk K) μ) →
      CoversAll L (Order.succ (max (Cardinal.mk K) μ)).ord ∧
      (∀ a, CoversAll L a → (Order.succ (Cardinal.mk K)).ord ≤ a) ∧
      (μ ≤ Cardinal.mk K →
        IsLeast {a | CoversAll L a} (Order.succ (Cardinal.mk K)).ord ∧
        2 ^ Cardinal.mk K = Order.succ (Cardinal.mk K)) := by
  sorry

end OMA.S_mo_283644
