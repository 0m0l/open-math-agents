import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1

-- Reduction Erdos654.erdos_654.parts.ii.R1.H2.R1 of step Erdos654.erdos_654.parts.ii.R1.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1

open scoped Classical BigOperators

/-- A positive linear improvement for the average number of distances from a vertex. -/
def H1 : Prop :=
  ∃ d N : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (Finset.univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      (∑ _i : Fin n, (d + 3) * n) <
        ∑ i : Fin n, 3 * d * ((Finset.univ.erase i).image fun j : Fin n =>
          (x j - x i) ^ 2 + (y j - y i) ^ 2).card

/-- A strict inequality between finite sums holds at some index. -/
def H2 : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ℕ) (f : ι → ℕ),
    (∑ _i : ι, a) < ∑ i, f i → ∃ i, a < f i

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_parts_ii_R1.H2 := by
  rintro ⟨d, N, hd, h1⟩ h2
  refine ⟨d, N, hd, ?_⟩
  intro n hn x y hxy hcircle
  exact h2 _ _ (h1 n hn x y hxy hcircle)

end OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1
