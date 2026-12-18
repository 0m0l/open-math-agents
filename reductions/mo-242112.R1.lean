import OMAStatements.S_mo_242112

namespace OMA.R_mo_242112_R1

open MeasureTheory
open OMA.S_mo_242112

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ μ : Fin n → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i)) →
      (∀ i, NullSingletonClass (μ i)) →
      (∀ i, μ i (Set.Icc 0 1) = 1) →
      ∀ p : Fin n → ℕ, (∀ i, 0 < p i) →
        ∀ ε : ℝ, 0 < ε →
          ∃ c : Fin ((2 * n - 2) + 2) → ℝ,
            ∃ owner : Fin ((2 * n - 2) + 1) → Fin n,
              Monotone c ∧ c 0 = 0 ∧ c (Fin.last ((2 * n - 2) + 1)) = 1 ∧
                ∀ i : Fin n,
                  ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
                    μ i (⋃ j ∈ {j : Fin ((2 * n - 2) + 1) | owner j = i},
                      Set.Icc (c j.castSucc) (c j.succ)) + ENNReal.ofReal ε

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ μ : Fin n → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i)) →
      (∀ i, NullSingletonClass (μ i)) →
      (∀ i, μ i (Set.Icc 0 1) = 1) →
      ∀ p : Fin n → ℕ, (∀ i, 0 < p i) →
        (∀ ε : ℝ, 0 < ε →
          ∃ c : Fin ((2 * n - 2) + 2) → ℝ,
            ∃ owner : Fin ((2 * n - 2) + 1) → Fin n,
              Monotone c ∧ c 0 = 0 ∧ c (Fin.last ((2 * n - 2) + 1)) = 1 ∧
                ∀ i : Fin n,
                  ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
                    μ i (⋃ j ∈ {j : Fin ((2 * n - 2) + 1) | owner j = i},
                      Set.Icc (c j.castSucc) (c j.succ)) + ENNReal.ofReal ε) →
          ∃ c : Fin ((2 * n - 2) + 2) → ℝ,
            ∃ owner : Fin ((2 * n - 2) + 1) → Fin n,
              Monotone c ∧ c 0 = 0 ∧ c (Fin.last ((2 * n - 2) + 1)) = 1 ∧
                ∀ i : Fin n,
                  ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
                    μ i (⋃ j ∈ {j : Fin ((2 * n - 2) + 1) | owner j = i},
                      Set.Icc (c j.castSucc) (c j.succ))

theorem main :
    H1 → H2 →
      type_of% @OMA.S_mo_242112.main := by
  intro approximate compactness
  intro n hn μ probability atomless normalized p positive
  obtain ⟨c, owner, monotone, first, last, fair⟩ :=
    compactness n hn μ probability atomless normalized p positive
      (approximate n hn μ probability atomless normalized p positive)
  exact ⟨c, owner, monotone, first, last, fair⟩

end OMA.R_mo_242112_R1
