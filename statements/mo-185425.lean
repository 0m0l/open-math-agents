import Mathlib

/-!
# Navigation in a graph
Source: https://mathoverflow.net/questions/185425

A uniform router takes just the current and destination addresses. For any
nonempty finite landmark set, it can attain the best single-landmark detour
bound. No randomness, global distance table or later local queries are needed.
-/

namespace OMA.S_mo_185425

theorem main : ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
    (T : Finset V), T.Nonempty →
    ∃ route : (x y : V) → ((a : T) → G.Walk x a.val) →
      ((a : T) → G.Walk y a.val) → G.Walk x y,
    ∀ (x y : V) (X : (a : T) → G.Walk x a.val) (Y : (a : T) → G.Walk y a.val),
      (∀ a, (X a).length = G.dist x a.val) →
      (∀ a, (Y a).length = G.dist y a.val) →
      ∀ a : T, (route x y X Y).length ≤ G.dist x a.val + G.dist y a.val := by
  sorry

end OMA.S_mo_185425
