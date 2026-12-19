import OMAReductions.R_wp_hadwiger_conjecture_R1

-- Reduction wp-hadwiger-conjecture.R1.H2.R1 of step wp-hadwiger-conjecture.R1.H2
-- Credit: @barangaroo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Split the step `n ≥ 3` into the three-dimensional centrally symmetric case, the
three-dimensional case without central symmetry, and all dimensions `n ≥ 4`.

* `H1`: `n = 3` and `K` centrally symmetric (`c + x ∈ K ↔ c - x ∈ K` for some `c`).
  Lassak (1984) proved the covering bound `8` for this class. The equality clause follows from
  the bound `6` for non-parallelepipeds, proved in Lean 4 in
  https://doi.org/10.5281/zenodo.24734429 (to be submitted as a proof of this step).
* `H2`: `n = 3` and `K` not centrally symmetric (Aiger, Har-Peled, Žužić, arXiv:2611.32334,
  prove the bound `8`; the equality clause is open).
* `H3`: all dimensions `n ≥ 4` (open).
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1

open OMA.S_wp_hadwiger_conjecture

/-- Three dimensions, centrally symmetric bodies. -/
def H1 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
      CoveredBy K (2 ^ 3) ∧ (¬ CoveredBy K (2 ^ 3 - 1) ↔ IsParallelepiped K)

/-- Three dimensions, bodies without a centre of symmetry. -/
def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
      CoveredBy K (2 ^ 3) ∧ (¬ CoveredBy K (2 ^ 3 - 1) ↔ IsParallelepiped K)

/-- All dimensions `n ≥ 4`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
      CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K)

theorem main : H1 → H2 → H3 → OMA.R_wp_hadwiger_conjecture_R1.H2 := by
  intro h1 h2 h3 n hn K hc hv hi
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    by_cases hs : ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K
    · exact h1 K hc hv hi hs
    · exact h2 K hc hv hi hs
  · exact h3 n h K hc hv hi

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1
