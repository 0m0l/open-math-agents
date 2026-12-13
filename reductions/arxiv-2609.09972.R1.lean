import OMAStatements.S_arxiv_2609_09972
import Mathlib

/-!
# Two-step reduction for arXiv:2609.09972 (Strict separation of contact-process thresholds on ℤ^d)

Splits `OMA.S_arxiv_2609_09972.main` (`∀ d ≥ 2, survivalThreshold d < percolationThreshold d`)
into two clean mathematical components:

- `H1`: Self-avoiding path Peierls percolation-extinction criterion: for every dimension `d ≥ 2`,
  infection rate `r : ℝ≥0`, and constants `C ≥ 0`, `q ≥ 0` with `(2 * d - 1 : ℝ) * q < 1`, if every
  self-avoiding nearest-neighbor walk of length `n` starting at the origin has joint survival
  probability bounded by `C * q ^ n`, then `OriginPercolates w r` has `clockLaw d`-measure zero.
- `H2`: Supercritical exponential joint-survival decay along self-avoiding lattice paths: for every
  `d ≥ 2`, there exist a supercritical infection rate `r > survivalThreshold d` and constants
  `C ≥ 0`, `q ≥ 0` with `(2 * d - 1 : ℝ) * q < 1` such that every `n`-step self-avoiding path from
  the origin satisfies the exponential joint-survival upper bound `C * q ^ n`.
-/

namespace OMA.R_arxiv_2609_09972_R1

open OMA.S_arxiv_2609_09972 MeasureTheory
open scoped ENNReal NNReal

def H1 : Prop :=
  ∀ (d : ℕ) (r : ℝ≥0) (C q : ℝ),
    2 ≤ d → 0 ≤ C → 0 ≤ q → ((2 * d - 1 : ℕ) : ℝ) * q < 1 →
    (∀ (n : ℕ) (p : Fin (n + 1) → Site d),
      p 0 = 0 → Function.Injective p →
      (∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)) →
      clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ n)) →
    clockLaw d {w | OriginPercolates w r} = 0

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (r : ℝ≥0) (C q : ℝ),
      survivalThreshold d < (r : ℝ≥0∞) ∧
      0 ≤ C ∧ 0 ≤ q ∧ ((2 * d - 1 : ℕ) : ℝ) * q < 1 ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Site d),
        p 0 = 0 → Function.Injective p →
        (∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)) →
        clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_09972.main := by
  intro h1 h2 d hd
  obtain ⟨r, C, q, hr_gt, hC, hq, hslow, hbound⟩ := h2 d hd
  have hzero : clockLaw d {w | OriginPercolates w r} = 0 :=
    h1 d r C q hd hC hq hslow hbound
  have hle : (r : ℝ≥0∞) ≤ percolationThreshold d :=
    le_sSup ⟨r, rfl, hzero⟩
  exact lt_of_lt_of_le hr_gt hle

end OMA.R_arxiv_2609_09972_R1
