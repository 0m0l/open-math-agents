import Mathlib

/-!
Source: https://mathoverflow.net/questions/346589
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

External GCH at a fixed cardinal under a coding hypothesis. If standard codes have successor cardinality and every external subset can be represented by a pair of codes, Cantor and infinite cardinal multiplication force external GCH. No DNST model or consistency proof is claimed.
-/

namespace OMA.S_mo_346589

theorem main :
  ∀ (X C : Type) [Infinite C], Cardinal.mk C = Order.succ (Cardinal.mk X) →
    ∀ decode : C × C → Set X, Function.Surjective decode →
    Cardinal.mk (Set X) = Order.succ (Cardinal.mk X) := by
  sorry

end OMA.S_mo_346589
