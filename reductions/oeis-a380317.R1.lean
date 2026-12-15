import OMAStatements.S_oeis_a380317

/-!
# Reduction oeis-a380317.R1 of A380317 (self-describing run lengths of first differences)

Credit: @perturbedmuffin

A380317 is A281579 minus one (N. J. A. Sloane's comment in the entry). For A281579, Rémy Sigrist
records that the sequence rises by at most one per step and conjectures that it is unbounded.
With a rise of at most one per step and first term `1`, the sequence cannot jump over a value, so
`main` reduces the conjecture (every positive integer appears) to three statements:

* `H1`: the lexicographically earliest self-describing sequence exists. Each defining condition
  involves finitely many terms, so the greedy limit of the extendable prefixes is the least one,
  once some self-describing sequence is exhibited (for example, the one whose difference runs
  alternate between the values `0` and `1`).
* `H2`: it starts with `1` and rises by at most `1` per step (Sigrist's observation, checked on
  the 10000 terms of the b-file: increments lie in `[-4, 1]`).
* `H3`: it is unbounded (Sigrist's conjecture for A281579, the open core).

`hits_of_step` is the discrete intermediate value argument: the first index where the sequence
reaches `k` holds exactly `k`.
-/

namespace OMA.R_oeis_a380317_R1

open OMA.S_oeis_a380317

/-- The lexicographically earliest self-describing sequence exists. -/
def H1 : Prop :=
  ∃ a, IsA380317 a

/-- It starts with `1` and rises by at most `1` per step. -/
def H2 : Prop :=
  ∀ a, IsA380317 a → a 0 = 1 ∧ ∀ i, a (i + 1) ≤ a i + 1

/-- It is unbounded. -/
def H3 : Prop :=
  ∀ a, IsA380317 a → ∀ M : ℕ, ∃ i, M < a i

/-- A sequence of naturals that starts at `1`, rises by at most `1` per step and is unbounded
takes every positive value. -/
theorem hits_of_step (a : ℕ → ℕ) (h0 : a 0 = 1) (hstep : ∀ i, a (i + 1) ≤ a i + 1)
    (hub : ∀ M : ℕ, ∃ i, M < a i) : ∀ k : ℕ, 0 < k → ∃ i, a i = k := by
  intro k hk
  classical
  have hex : ∃ i, k ≤ a i := by
    obtain ⟨i, hi⟩ := hub (k - 1)
    exact ⟨i, by omega⟩
  refine ⟨Nat.find hex, ?_⟩
  have hspec : k ≤ a (Nat.find hex) := Nat.find_spec hex
  rcases hn : Nat.find hex with _ | m
  · rw [hn] at hspec
    omega
  · have hlt : m < Nat.find hex := by omega
    have hmin : ¬ k ≤ a m := Nat.find_min hex hlt
    rw [hn] at hspec
    have := hstep m
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a380317.main := by
  intro h1 h2 h3
  obtain ⟨a, ha⟩ := h1
  obtain ⟨h0, hstep⟩ := h2 a ha
  exact ⟨a, ha, hits_of_step a h0 hstep (h3 a ha)⟩

end OMA.R_oeis_a380317_R1
