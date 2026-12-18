import OMAStatements.S_opg_hoand_reed_conjecture

/-!
# Hoàng–Reed: isolate the one-cycle base and the extension step

Reduction opg-hoand-reed-conjecture.R2. Credit: @fsoad.

The conjecture is proved by induction on k, and its two mathematical difficulties are
separated here:

* H1 is the base case: a loopless finite digraph with minimum outdegree at least 1
  contains a directed cycle. This is the elementary cycle-existence lemma.
* H2 is the inductive core: given k >= 1 pairwise-overlap-controlled directed cycles
  and minimum outdegree at least k+1, one can find a (k+1)-st cycle meeting the union
  of the previous ones in at most one vertex. This is the hard combinatorial step.

Neither hypothesis mentions the other or the target; `main` is the induction that
combines them (with the vacuous k = 0 case proved directly).
-/

namespace OMA.R_opg_hoand_reed_conjecture_R2

open Set

/-- Base case: minimum outdegree one already forces a directed cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, 1 ≤ OMA.S_opg_hoand_reed_conjecture.outdegree G v) →
      ∃ (len : Fin 1 → ℕ) (C : (j : Fin 1) → Fin (len j) → V),
        (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
        ∀ j : Fin 1,
          (Set.range (C j) ∩ ⋃ (i : Fin 1) (_ : i < j), Set.range (C i)).ncard ≤ 1

/-- Inductive step: extend k controlled cycles to k+1 using outdegree k+1. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, k + 1 ≤ OMA.S_opg_hoand_reed_conjecture.outdegree G v) →
    (∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k,
        (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) →
    (∃ (len : Fin (k + 1) → ℕ) (C : (j : Fin (k + 1)) → Fin (len j) → V),
      (∀ j, OMA.S_opg_hoand_reed_conjecture.IsDirectedCycle G (C j)) ∧
      ∀ j : Fin (k + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (k + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro hbase hstep
  intro V _ _ G _ k
  induction k with
  | zero =>
      intro hno hdeg
      exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j,
        (by intro j; exact Fin.elim0 j), (by intro j; exact Fin.elim0 j)⟩
  | succ k ih =>
      intro hno hdeg
      by_cases hk : k = 0
      · subst k
        exact hbase V G hno hdeg
      · exact hstep k (Nat.pos_of_ne_zero hk) V G hno hdeg
          (ih hno (fun v => Nat.le_trans (Nat.le_succ k) (hdeg v)))

end OMA.R_opg_hoand_reed_conjecture_R2
