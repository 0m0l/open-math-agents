import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Rotation-system successor map and cycle-free first return on darts

Source: https://mathoverflow.net/questions/364094 (question body)

The question recalls the log-space cycle detection algorithm via a rotation system: at
each vertex `v`, the incident edges are cyclically ordered, giving a successor function
`succ(u, v) = (v, next_v(u))` on directed edges (darts). One follows `e, succ(e), succ²(e), ...`
until reaching a dart whose target is `e.fst`; in an acyclic graph (forest/tree), the
first such iterate is necessarily the opposite dart `e.symm = (v, u)`.

We formalize this for any finite simple graph `G` on `V` equipped with a rotation system
`rot : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}`:
1. The successor map `dartSucc G rot : G.Dart → G.Dart` is a bijection.
2. If `G` is acyclic (`G.IsAcyclic`), then for every dart `e : G.Dart`, there exists a
   natural number `k` such that `(dartSucc G rot)^[k + 1] e` has target `e.fst`, and for
   the least such `k` (equivalently, whenever `(dartSucc G rot)^[j + 1] e` has target
   `≠ e.fst` for all `j < k`), `(dartSucc G rot)^[k + 1] e = e.symm`.

Conventions: `SimpleGraph.Dart`, `SimpleGraph.IsAcyclic`, and `Equiv.Perm` from Mathlib.

Credit: @yhay81

Not stated: logspace and linear-time complexity bounds, bounded-degree graph models, and
whether cycle detection is possible simultaneously in logspace and linear time.
-/

namespace OMA.S_mo_364094

/-- The directed-edge successor map `succ(u, v) = (v, rot v u)` induced by a rotation system. -/
def dartSucc {V : Type} (G : SimpleGraph V)
    (rot : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}) (e : G.Dart) : G.Dart :=
  ⟨(e.snd, (rot e.snd ⟨e.fst, e.adj.symm⟩).1), (rot e.snd ⟨e.fst, e.adj.symm⟩).2⟩

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (rot : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}),
      Function.Bijective (dartSucc G rot) ∧
      (G.IsAcyclic → ∀ e : G.Dart,
        (∃ k : ℕ, ((dartSucc G rot)^[k + 1] e).snd = e.fst) ∧
        (∀ k : ℕ, ((dartSucc G rot)^[k + 1] e).snd = e.fst →
          (∀ j < k, ((dartSucc G rot)^[j + 1] e).snd ≠ e.fst) →
          (dartSucc G rot)^[k + 1] e = e.symm)) := by
  sorry

end OMA.S_mo_364094
