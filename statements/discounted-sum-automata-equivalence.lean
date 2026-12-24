import Mathlib

/-!
# Equivalence of nondeterministic discounted-sum automata

Source: https://doi.org/10.1145/3661814.3662090
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_discounted_sum_automata_equivalence

/-- An automaton: its number of states `s` (states `0, …, s - 1`, initial state `0`) and its
transitions `(q, a, weight, q')`. -/
abbrev Aut := ℕ × List (ℕ × ℕ × ℚ × ℕ)

/-- A run from state `q` on the word `w` with value `v = Σᵢ weightᵢ / λ^i`. -/
inductive RunVal (T : List (ℕ × ℕ × ℚ × ℕ)) (lam : ℚ) : ℕ → List ℕ → ℚ → Prop where
  | nil (q : ℕ) : RunVal T lam q [] 0
  | cons {q a q' : ℕ} {wt v : ℚ} {w : List ℕ} :
      (q, a, wt, q') ∈ T → RunVal T lam q' w v → RunVal T lam q (a :: w) (wt + v / lam)

/-- A valid complete automaton over the letters `0, …, k - 1`: at least one state, transitions between
states on letters, and a transition for every state and letter. -/
def Valid (k : ℕ) (A : Aut) : Prop :=
  0 < A.1 ∧ (∀ t ∈ A.2, t.1 < A.1 ∧ t.2.1 < k ∧ t.2.2.2 < A.1) ∧
    ∀ q < A.1, ∀ a < k, ∃ t ∈ A.2, t.1 = q ∧ t.2.1 = a

/-- The value of `w` is the least value of a run from the initial state. -/
def HasValue (lam : ℚ) (A : Aut) (w : List ℕ) (v : ℚ) : Prop :=
  IsLeast {u | RunVal A.2 lam 0 w u} v

/-- The instance `(λ, k, A, B)`: `λ > 1` rational, `A` and `B` complete automata over `k` letters, and
they give every finite word the same value. Invalid inputs are rejected, which is decidable. -/
def Equiv (x : ℚ × ℕ × Aut × Aut) : Prop :=
  1 < x.1 ∧ Valid x.2.1 x.2.2.1 ∧ Valid x.2.1 x.2.2.2 ∧
    ∀ w : List ℕ, (∀ a ∈ w, a < x.2.1) → ∀ v, HasValue x.1 x.2.2.1 w v ↔ HasValue x.1 x.2.2.2 w v

/-- Equivalence of nondeterministic discounted-sum automata with a rational discount factor is
decidable. -/
theorem main : ComputablePred Equiv := by
  sorry

end OMA.S_discounted_sum_automata_equivalence
