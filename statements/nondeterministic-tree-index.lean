import Mathlib

/-!
# Is the nondeterministic index of a tree automaton computable?

Source: https://arxiv.org/abs/2601.04739
Credit: @nlhoahiep

Question, as the problem states it: "Given a nondeterministic parity automaton on infinite binary
trees and a finite interval J of priorities, decide whether some nondeterministic parity automaton
using only priorities in J accepts the same trees. Is there an algorithm?"

Conventions:
* An infinite binary tree over the alphabet `Fin s` is `t : List Bool → Fin s` (a node is the list
  of directions from the root).
* A nondeterministic parity automaton has states `Fin n`, an initial state, a priority
  `prio : Fin n → ℕ` and a transition relation `δ` given as a `Finset` of
  `(q, a, q₀, q₁)`: in state `q` at a node labelled `a`, the two children may be read in states
  `q₀` and `q₁`. A run is a labelling `ρ : List Bool → Fin n` of the nodes by states with
  `ρ [] = init` and every node's triple in `δ`; it is accepting when on every infinite branch the
  largest priority seen infinitely often is even. (A branch is `x : ℕ → Bool`, and its nodes are
  the prefixes `List.ofFn`.) The automaton accepts `t` when some accepting run exists.
* Priorities are restricted to the interval `J = [lo, hi]` by asking `prio q ∈ Finset.Icc lo hi`.
* "Is there an algorithm" is: some computable function of the automaton (states, initial state,
  priorities and transitions, all encoded by `Primcodable` data) and the interval decides whether
  an equivalent automaton with priorities in `J` exists. The number of states of the equivalent
  automaton is not bounded.

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_nondeterministic_tree_index

/-- A nondeterministic parity tree automaton over the alphabet `Fin s` with `n` states, given as
`Primcodable` data: the initial state, the priorities and the transitions. -/
abbrev Aut (s n : ℕ) := Fin n × (Fin n → ℕ) × List (Fin n × Fin s × Fin n × Fin n)

/-- `ρ` is a run of the automaton on the tree `t`. -/
def IsRun {s n : ℕ} (M : Aut s n) (t : List Bool → Fin s) (ρ : List Bool → Fin n) : Prop :=
  ρ [] = M.1 ∧ ∀ v, (ρ v, t v, ρ (v ++ [false]), ρ (v ++ [true])) ∈ M.2.2

/-- The run is accepting: on every branch the largest priority seen infinitely often is even. -/
def IsAccepting {s n : ℕ} (M : Aut s n) (ρ : List Bool → Fin n) : Prop :=
  ∀ x : ℕ → Bool, ∃ c : ℕ, Even c ∧
    (∀ᶠ k in Filter.atTop, M.2.1 (ρ (List.ofFn fun i : Fin k => x i)) ≤ c) ∧
    ∃ᶠ k in Filter.atTop, M.2.1 (ρ (List.ofFn fun i : Fin k => x i)) = c

/-- The automaton accepts the tree `t`. -/
def Accepts {s n : ℕ} (M : Aut s n) (t : List Bool → Fin s) : Prop :=
  ∃ ρ, IsRun M t ρ ∧ IsAccepting M ρ

/-- Some automaton with priorities in `[lo, hi]` accepts the same trees as `M`. -/
def HasIndex {s n : ℕ} (M : Aut s n) (lo hi : ℕ) : Prop :=
  ∃ (m : ℕ) (N : Aut s m), (∀ q, N.2.1 q ∈ Finset.Icc lo hi) ∧
    ∀ t : List Bool → Fin s, Accepts N t ↔ Accepts M t

/-- The nondeterministic index of a parity tree automaton is computable. -/
theorem main : ∀ s n : ℕ, ∃ d : Aut s n × ℕ × ℕ → Bool, Computable d ∧
    ∀ (M : Aut s n) (lo hi : ℕ), (d (M, lo, hi) = true ↔ HasIndex M lo hi) := by
  sorry

end OMA.S_nondeterministic_tree_index
