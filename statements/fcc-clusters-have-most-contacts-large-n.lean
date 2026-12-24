import Mathlib

/-!
# Do fcc clusters have the most contacts for large n?

Source: Strachan; Bezdek; Bezdek and Reid, via https://lefttosolve.com/chem/p/fcc-clusters-have-most-contacts-large-n
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_fcc_clusters_have_most_contacts_large_n

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(n)`: the largest number of contacts among `n` balls of diameter 1 with disjoint interiors. -/
noncomputable def c (n : ℕ) : ℕ := sSup {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}

/-- The face-centred cubic lattice `{(a, b, c)/√2 : a + b + c even}`, shortest vectors of length 1. -/
def A : Set (Fin 3 → ℝ) := {x | ∃ v : Fin 3 → ℤ, Even (v 0 + v 1 + v 2) ∧ ∀ i, x i = v i / Real.sqrt 2}

/-- `c_A(n)`: the same maximum with all centres in `A`. -/
noncomputable def cA (n : ℕ) : ℕ :=
  sSup {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}

/-- There is `n₀` with `c(n) = c_A(n)` for every `n ≥ n₀`. -/
theorem main : ∃ n₀ : ℕ, ∀ n ≥ n₀, c n = cA n := by
  sorry

end OMA.S_fcc_clusters_have_most_contacts_large_n
