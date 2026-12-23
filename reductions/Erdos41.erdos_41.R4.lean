import FormalConjectures.ErdosProblems.«41»

-- Reduction Erdos41.erdos_41.R4 of Erdos Problem 41 (B_3 sequences)
-- Credit: @meat-daemon-404
-- Splits into arbitrarily small density along a subsequence (H1) and nonnegative real liminf = 0 criterion (H2).

namespace OMA.R_Erdos41_erdos_41_R4

open Filter Set Erdos41

-- H1: Every infinite B_3 set A has arbitrarily small counting ratio |A cap [1, N]| / N^(1/3) infinitely often.
def H1 : Prop :=
  ∀ (A : Set ℕ), NtupleCondition A 3 → A.Infinite →
    ∀ δ > (0 : ℝ), ∃ᶠ N : ℕ in atTop,
      ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ δ

-- H2: A nonnegative real sequence frequently below every positive delta has liminf equal to 0.
def H2 : Prop :=
  ∀ (f : ℕ → ℝ), (∀ N : ℕ, 0 ≤ f N) →
    (∀ δ > (0 : ℝ), ∃ᶠ N : ℕ in atTop, f N ≤ δ) →
    Filter.atTop.liminf f = 0

theorem main : H1 → H2 → type_of% @Erdos41.erdos_41 := by
  intro h1 h2 A htriple hinf
  refine h2 (fun N : ℕ => ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) ?_ (h1 A htriple hinf)
  intro N
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_Erdos41_erdos_41_R4
