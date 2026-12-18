import OMAReductions.R_opg_kneser_poulsen_conjecture_R1

-- Reduction opg-kneser-poulsen-conjecture.R1.H2.R1 of step opg-kneser-poulsen-conjecture.R1.H2
-- Credit: @zxcipo753

/-!
# Kneser–Poulsen in dimension `n ≥ 3`: split at `m = n + 4` balls

Splits `opg-kneser-poulsen-conjecture.R1.H2` (`n ≥ 3`, `m ≥ 2`) at `m = n + 4`:

* `H1`: `2 ≤ m ≤ n + 4` unit balls in `ℝⁿ`.
* `H2`: `m ≥ n + 5` unit balls in `ℝⁿ`.
-/

namespace OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1

open MeasureTheory Metric

/-- Kneser–Poulsen in dimension at least three for at most `n + 4` unit balls. -/
def H1 : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → 2 ≤ m → m ≤ n + 4 →
    ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

/-- Kneser–Poulsen in dimension at least three for at least `n + 5` unit balls. -/
def H2 : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → n + 5 ≤ m →
    ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

theorem main : H1 → H2 → OMA.R_opg_kneser_poulsen_conjecture_R1.H2 := by
  intro h1 h2 n m hn hm p q hpq
  by_cases h : m ≤ n + 4
  · exact h1 n m hn hm h p q hpq
  · exact h2 n m hn (by omega) p q hpq

end OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1
