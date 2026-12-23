import Mathlib

/-!
# Preimage-size matrices determine the cycle length of a connected functional digraph
Source: https://mathoverflow.net/questions/355698
For a self-map `f` of `Fin n` the preimage-size matrix has entries
`Sigma f i j = #{x | f^[j] x = i}` for `1 ≤ j ≤ n` (the size of the j-th preimage of `i`).
The asker suspects that two functions with the same matrix cannot have different cycle sizes
once the digraph is connected (the asker's example with a disconnected function shows that
connectedness is needed).  Claim: if `f` and `g` are both connected (their functional digraphs have
one weak component) and have the same preimage-size matrix, then every periodic point of `f`
and every periodic point of `g` have the same minimal period (so the unique cycles have equal length).
-/

namespace OMA.S_mo_355698

theorem main : ∀ (n : ℕ) (f g : Fin n → Fin n),
    (∀ x y : Fin n, Relation.EqvGen (fun a b => f a = b) x y) →
    (∀ x y : Fin n, Relation.EqvGen (fun a b => g a = b) x y) →
    (∀ (i : Fin n) (j : ℕ), 1 ≤ j → j ≤ n →
      (Finset.univ.filter (fun x : Fin n => f^[j] x = i)).card =
      (Finset.univ.filter (fun x : Fin n => g^[j] x = i)).card) →
    ∀ x y : Fin n, x ∈ Function.periodicPts f → y ∈ Function.periodicPts g →
      Function.minimalPeriod f x = Function.minimalPeriod g y := by
  sorry

end OMA.S_mo_355698
