import Mathlib

/-!
# Infinite trees whose spectrum has more than 3 connected components

Source: https://mathoverflow.net/questions/347447
Credit: @kent234535

Question: Does there exist an infinite tree `T` such that the action of `Aut(T)` on the set of
vertices `V = V(T)` has finitely many orbits, and whose spectrum `σ(T)` (the spectrum of the
adjacency operator acting on `ℓ²(V)`) has strictly more than 3 connected components?

Formalization notes:
- `T : SimpleGraph V` is a tree on an infinite vertex type `V : Type` (`Infinite V ∧ T.IsTree`).
- `T ≃g T` is the automorphism group of `T`, acting on `V`; finitely many orbits is
  `Finite (MulAction.orbitRel.Quotient (T ≃g T) V)`.
- `A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2` is the bounded adjacency operator on
  `ℓ²(V)`, satisfying `(A f) v = ∑' w : T.neighborSet v, f w.1` for every `f` and `v`.
- `3 < ENat.card (ConnectedComponents (spectrum ℂ A))` states that `σ(T)` has strictly more
  than 3 connected components.
-/

namespace OMA.S_mo_347447

/-- There exists an infinite tree `T` whose automorphism group acts on `V` with finitely many
orbits and whose adjacency operator on `ℓ²(V)` has spectrum with more than 3 connected
components. -/
theorem main :
    ∃ (V : Type) (T : SimpleGraph V)
      (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2),
      Infinite V ∧
      T.IsTree ∧
      Finite (MulAction.orbitRel.Quotient (T ≃g T) V) ∧
      (∀ (f : lp (fun _ : V => ℂ) 2) (v : V),
        (A f) v = ∑' w : T.neighborSet v, f w.1) ∧
      (3 < ENat.card (ConnectedComponents (spectrum ℂ A))) := by
  sorry

end OMA.S_mo_347447
