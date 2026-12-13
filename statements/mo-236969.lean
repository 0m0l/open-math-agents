import Mathlib

/-!
# Convergence of a combinatorial smoothing of iterated logarithm

Source: https://mathoverflow.net/questions/236969
Credit: @shingokmg

The ground set `Fin n` indexes the points of the interval. A covering family
may contain arbitrary subsets of it. For each subinterval, the union of at most
four members must equal that subinterval.
-/

namespace OMA.S_mo_236969

open Filter

def CoversIntervals {n : ℕ} (family : Finset (Finset (Fin n))) : Prop :=
  ∀ a b : Fin n, a ≤ b →
    ∃ pieces : Finset (Finset (Fin n)), pieces ⊆ family ∧ pieces.card ≤ 4 ∧
      pieces.biUnion id = Finset.Icc a b

noncomputable def minCoverSize (n : ℕ) : ℕ :=
  sInf {k | ∃ family : Finset (Finset (Fin n)), family.card = k ∧ CoversIntervals family}

def tower (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => 2 ^ tower n k

theorem main : ∀ n : ℕ, 0 < n → ∃ limit : ℝ,
    Tendsto (fun k : ℕ => (minCoverSize (tower n k) : ℝ) / (tower n k : ℝ) - (k : ℝ))
      atTop (nhds limit) := by
  sorry

end OMA.S_mo_236969
