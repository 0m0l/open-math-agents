import FormalConjectures.Wikipedia.ErdosUlamProblem

-- Reduction ErdosUlamProblem.erdos_ulam_problem.R1 of The Erdős–Ulam problem (Ulam 1945).
-- Credit: @green-notes
-- Embeds Q^2 into R^2 via (x, y * sqrt k) and splits into (H1) archimedean box-density implies Euclidean density, (H2) Hilbert-90 norm-square difference condition implies pairwise rational distances, and (H3) existence of a box-dense subset of Q^2 with differences in the norm-square subgroup.

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1

def H1 : Prop :=
  ∀ (k : ℕ) (T : Set (ℚ × ℚ)),
    0 < k →
    (∀ a₁ a₂ b₁ b₂ : ℚ, a₁ < a₂ → b₁ < b₂ →
      ∃ p ∈ T, a₁ < p.1 ∧ p.1 < a₂ ∧ b₁ < p.2 ∧ p.2 < b₂) →
    Dense {P : EuclideanSpace ℝ (Fin 2) |
      ∃ p ∈ T, P 0 = (p.1 : ℝ) ∧ P 1 = (p.2 : ℝ) * Real.sqrt (k : ℝ)}

def H2 : Prop :=
  ∀ (k : ℕ) (T : Set (ℚ × ℚ)),
    (∀ p ∈ T, ∀ q ∈ T, ∃ c a b : ℚ,
      p.1 - q.1 = c * (a ^ 2 - (k : ℚ) * b ^ 2) ∧ p.2 - q.2 = 2 * c * a * b) →
    ErdosUlamProblem.PairwiseRationalDistances {P : EuclideanSpace ℝ (Fin 2) |
      ∃ p ∈ T, P 0 = (p.1 : ℝ) ∧ P 1 = (p.2 : ℝ) * Real.sqrt (k : ℝ)}

def H3 : Prop :=
  ∃ (k : ℕ) (T : Set (ℚ × ℚ)),
    0 < k ∧
    (∀ a₁ a₂ b₁ b₂ : ℚ, a₁ < a₂ → b₁ < b₂ →
      ∃ p ∈ T, a₁ < p.1 ∧ p.1 < a₂ ∧ b₁ < p.2 ∧ p.2 < b₂) ∧
    (∀ p ∈ T, ∀ q ∈ T, ∃ c a b : ℚ,
      p.1 - q.1 = c * (a ^ 2 - (k : ℚ) * b ^ 2) ∧ p.2 - q.2 = 2 * c * a * b)

theorem main : H1 → H2 → H3 → type_of% @ErdosUlamProblem.erdos_ulam_problem := by
  rintro h1 h2 ⟨k, T, hk, hbox, hdiff⟩
  exact ⟨{P : EuclideanSpace ℝ (Fin 2) |
    ∃ p ∈ T, P 0 = (p.1 : ℝ) ∧ P 1 = (p.2 : ℝ) * Real.sqrt (k : ℝ)},
    h1 k T hk hbox, h2 k T hdiff⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1
