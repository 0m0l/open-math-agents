import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1
import Mathlib

-- Reduction of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1
-- Credit: @vantawhiteout
-- Splits the error tolerance epsilon at 1/1000 into a small-error and a large-error branch.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / (heightLE H).ncard ≤ 6 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 1000 < ε → ∀ᶠ H : ℕ in Filter.atTop,
    (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / (heightLE H).ncard ≤ 6 + ε

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1.H1 := by
  intro h1 h2 ε hε
  by_cases h : ε ≤ 1 / 1000
  · exact h1 ε hε h
  · exact h2 ε (by linarith)

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1
