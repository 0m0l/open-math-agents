import Mathlib

/-!
# Finite-memory determinacy of prioritized Borel games (k = 3)

Source: https://arxiv.org/abs/2611.10136
Reference: M. Bojańczyk, A. Casares, S. Manthe, and P. Parys,
"Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches",
LICS 2026 (LIPIcs 380, 21:1–21:24).
Credit: @sbkoth

Following Definitions 1 and 18 and Remark 20 of arXiv:2611.10136:
* A prioritized Borel game with finite state set `Q` and `k` priorities has positions
  `2* × Q` (`List Bool × Q`).
* Every edge goes from `(v, q)` to `(v ++ [b], p)` for some `b : Bool`, `p : Q`, carrying a
  priority in `Fin k`. Every position has at least one outgoing edge (`total`).
* Each position belongs to Eve (`eve v q`) or Adam (`¬ eve v q`).
* The winning condition is given by `k` Borel subsets `W i : Set (ℕ → Bool)` of Cantor space
  (`MeasurableSet (W i)` with Mathlib's product topology / Borel σ-algebra on `ℕ → Bool`).
  Eve wins an infinite play iff the branch `β ∈ 2^ω` belongs to `W i`, where `i` is the
  largest priority appearing infinitely often along the play's edges.
* A finite-memory strategy with `m ≥ 1` memory states starts at `init : Fin m`, updates its
  memory on every traversed edge `(v, q) → (v ++ [b], p)`, and chooses a legal outgoing edge
  whenever it is its owner's turn.

Conjecture (first open case `k = 3`): there exists a computable memory bound `c : ℕ → ℕ` such
that in every 3-priority Borel game with `q ≥ 1` states, the winner from any starting state
`s : Fin q` has a winning strategy using at most `c q` memory states.
(A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_prioritized_borel_games_finite_memory

/-- A prioritized Borel game on `2* × Q` with `k` priorities. -/
structure PBGame (Q : Type) (k : ℕ) : Type where
  /-- Edge relation from `(v, q)` to `(v ++ [b], p)`. -/
  edge : List Bool → Q → Bool → Q → Prop
  /-- Every position has at least one outgoing edge (no deadlocks). -/
  total : ∀ (v : List Bool) (q : Q), ∃ (b : Bool) (p : Q), edge v q b p
  /-- Priority label in `Fin k` on each edge. -/
  prio : List Bool → Q → Bool → Q → Fin k
  /-- Ownership: `true` means Eve moves at `(v, q)`; `false` means Adam moves. -/
  eve : List Bool → Q → Prop
  /-- Borel winning set associated with each priority. -/
  W : Fin k → Set (ℕ → Bool)
  /-- Each winning set is Borel (measurable in Cantor space `ℕ → Bool`). -/
  hW : ∀ i : Fin k, MeasurableSet (W i)

/-- Length-`t` prefix of an infinite branch `b : ℕ → Bool`. -/
def branchPrefix (b : ℕ → Bool) (t : ℕ) : List Bool :=
  List.ofFn (fun i : Fin t => b i.val)

/-- Priority of the `t`-th edge traversed by play `(b, q)`. -/
def prioAt {Q : Type} {k : ℕ} (G : PBGame Q k) (b : ℕ → Bool) (q : ℕ → Q) (t : ℕ) : Fin k :=
  G.prio (branchPrefix b t) (q t) (b t) (q (t + 1))

/-- Element `a` appears infinitely often in sequence `f`. -/
def InfOften {α : Type} (f : ℕ → α) (a : α) : Prop :=
  Set.Infinite {t : ℕ | f t = a}

/-- Eve wins play `(b, q)` iff the branch `b` belongs to `G.W i`, where `i` is the
maximum priority occurring infinitely often along the play. -/
def EveWinsPlay {Q : Type} {k : ℕ} (G : PBGame Q k) (b : ℕ → Bool) (q : ℕ → Q) : Prop :=
  ∃ i : Fin k,
    InfOften (prioAt G b q) i ∧
    (∀ j : Fin k, i < j → ¬ InfOften (prioAt G b q) j) ∧
    b ∈ G.W i

/-- A finite-memory strategy with `m` memory states `Fin m`. -/
structure FinMemStrategy (Q : Type) (m : ℕ) : Type where
  /-- Initial memory state. -/
  init : Fin m
  /-- Memory transition after traversing edge `(v, q) → (v ++ [b], p)`. -/
  update : Fin m → List Bool → Q → Bool → Q → Fin m
  /-- Move choice `(b, p)` from memory state `mem` and position `(v, q)`. -/
  move : Fin m → List Bool → Q → Bool × Q

/-- Sequence of memory states along play `(b, q)` induced by strategy `σ`. -/
def memSeq {Q : Type} {m : ℕ} (σ : FinMemStrategy Q m)
    (b : ℕ → Bool) (q : ℕ → Q) : ℕ → Fin m
  | 0 => σ.init
  | t + 1 =>
      σ.update (memSeq σ b q t) (branchPrefix b t) (q t) (b t) (q (t + 1))

/-- Eve has a winning strategy in `G` from initial position `([], s)` with `m` memory
states. -/
def EveWinsWithMem {Q : Type} {k : ℕ} (G : PBGame Q k) (s : Q) (m : ℕ) : Prop :=
  ∃ σ : FinMemStrategy Q m,
    (∀ (mem : Fin m) (v : List Bool) (q : Q),
      G.eve v q → G.edge v q (σ.move mem v q).1 (σ.move mem v q).2) ∧
    ∀ (b : ℕ → Bool) (q : ℕ → Q),
      q 0 = s →
      (∀ t : ℕ,
        let v := branchPrefix b t
        G.edge v (q t) (b t) (q (t + 1)) ∧
        (G.eve v (q t) → σ.move (memSeq σ b q t) v (q t) = (b t, q (t + 1)))) →
      EveWinsPlay G b q

/-- Adam has a winning strategy in `G` from initial position `([], s)` with `m` memory
states. -/
def AdamWinsWithMem {Q : Type} {k : ℕ} (G : PBGame Q k) (s : Q) (m : ℕ) : Prop :=
  ∃ σ : FinMemStrategy Q m,
    (∀ (mem : Fin m) (v : List Bool) (q : Q),
      ¬ G.eve v q → G.edge v q (σ.move mem v q).1 (σ.move mem v q).2) ∧
    ∀ (b : ℕ → Bool) (q : ℕ → Q),
      q 0 = s →
      (∀ t : ℕ,
        let v := branchPrefix b t
        G.edge v (q t) (b t) (q (t + 1)) ∧
        (¬ G.eve v (q t) → σ.move (memSeq σ b q t) v (q t) = (b t, q (t + 1)))) →
      ¬ EveWinsPlay G b q

/-- Bojańczyk–Casares–Manthe–Parys conjecture for `k = 3` priorities: there is a computable
memory bound `c : ℕ → ℕ` such that in every 3-priority Borel game with `q ≥ 1` states, the
winner from any starting state has a winning strategy using at most `c q` memory states.
(A proof of either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ q : ℕ, 1 ≤ q →
        ∀ (G : PBGame (Fin q) 3) (s : Fin q),
          (∃ m : ℕ, 1 ≤ m ∧ m ≤ c q ∧ EveWinsWithMem G s m) ∨
          (∃ m : ℕ, 1 ≤ m ∧ m ≤ c q ∧ AdamWinsWithMem G s m) := by
  sorry

end OMA.S_prioritized_borel_games_finite_memory
