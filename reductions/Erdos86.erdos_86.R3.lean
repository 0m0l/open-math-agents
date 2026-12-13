import FormalConjectures.ErdosProblems.«86»

/-!
Reduction Erdos86.erdos_86.R3 of Erdős Problem 86.

Splits the open range 0 < ε < 13 / 100 into two degree-variance regimes,
after settling every ε ≥ 13 / 100 by a uniform 63 / 100 density threshold.
The 63 / 100 threshold is the proved Q_3 cubic-Jensen bound of the R2
line (every C4-free subgraph of Q_n has average degree below 63n/100 for
large n); here it is taken as the first hypothesis so that this file stays
short, while the two variance regimes remain the open steps. Concretely:

- H1 is the uniform large-density threshold used for ε ≥ 13 / 100.
- H2 is the near-regular (low variance) regime.
- H3 is the irregular (high variance) regime.

Given ε, large ε follows from H1 by density monotonicity, and small ε
follows from H2 or H3 by case split on the degree variance.
-/

namespace OMA.R_Erdos86_erdos_86_R3

open Filter SimpleGraph Finset
open scoped Classical BigOperators

-- Uniform density threshold: at density 63 / 100 a C4 is unavoidable.
-- This is the proved R2 cubic-Jensen step, taken as a hypothesis here.
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
    (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
    cycleGraph 4 ⊑ H

-- Near-regular regime: small degree variance forces a C4.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (∑ v : Fin n → Bool, ((H.degree v : ℝ) - 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n) ^ 2) <
        (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ H

-- Irregular regime: large degree variance forces a C4.
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤
        (∑ v : Fin n → Bool, ((H.degree v : ℝ) - 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n) ^ 2) →
      cycleGraph 4 ⊑ H

theorem main : H1 → H2 → H3 → type_of% @Erdos86.erdos_86 := by
  intro h1 h2 h3 ε hε
  by_cases hbig : (13 / 100 : ℝ) ≤ ε
  · filter_upwards [h1] with n hn H hH he
    have hpos : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
    have h63 : (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤
        (H.edgeSet.ncard : ℝ) := by
      nlinarith only [hbig, he, hpos]
    exact hn H hH h63
  · push_neg at hbig
    filter_upwards [(h2 ε hε hbig).and (h3 ε hε hbig)] with n ⟨hn2, hn3⟩ H hH he
    by_cases hlow : (∑ v : Fin n → Bool,
        ((H.degree v : ℝ) - 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n) ^ 2) <
        (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n
    · exact hn2 H hH he hlow
    · exact hn3 H hH he (le_of_not_gt hlow)

end OMA.R_Erdos86_erdos_86_R3
