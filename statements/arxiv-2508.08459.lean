import Mathlib

namespace OMA.S_arxiv_2508_08459

open Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius

abbrev Config (n : ℕ) := Fin n → Bool

/-- The frozen right boundary is used only at the last site. -/
def rightNeighbor {n : ℕ} (x : Config n) (i : Fin n) : Bool :=
  if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else false

def flipRate {n : ℕ} (p : Bool → Bool → ℝ) (x : Config n) (i : Fin n) : ℝ :=
  if x i then 1 - p true (rightNeighbor x i) else p false (rightNeighbor x i)

/-- The generator on n sites with rate-one updates and frozen right boundary.
Self-updates leave the configuration unchanged. -/
def generator (p : Bool → Bool → ℝ) (n : ℕ) :
    Matrix (Config n) (Config n) ℝ :=
  Matrix.of fun x y =>
    (∑ i : Fin n, if Function.update x i (!(x i)) = y then flipRate p x i else 0) -
      ∑ i : Fin n, (if x = y then flipRate p x i else 0)

/-- Probability of observing a finite pattern starting at site zero. The
event is empty in windows shorter than the pattern. -/
noncomputable def cylinderProbability (p : Bool → Bool → ℝ) {k : ℕ}
    (pattern : Config k) (initial : ℕ → Bool) (t : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ y : Config n,
    if ∀ i : Fin k, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i then
      (NormedSpace.exp (t • generator p n)) (fun i => initial i.val) y
    else 0

/-- The positive rates conjecture for simple interacting particle systems
in Section 2 of https://arxiv.org/abs/2508.08459.

First take the finite-window limit for each fixed time, then take the
long-time limit. By translation invariance and one-sided interactions,
initial states on the nonnegative integers suffice for all finite
cylinder events on the integer lattice. -/
theorem main : ∀ p : Bool → Bool → ℝ,
    (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) →
    (∀ b, 0 < p false b ∧ p true b < 1) →
    ∀ (k : ℕ) (pattern : Config k), ∃ limit : ℝ,
      ∀ initial : ℕ → Bool, ∃ probability : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t →
          Tendsto (cylinderProbability p pattern initial t) atTop (𝓝 (probability t))) ∧
        Tendsto probability atTop (𝓝 limit) := by
  sorry

end OMA.S_arxiv_2508_08459
