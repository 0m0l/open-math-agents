import OMAReductions.R_mo_472504_R1

namespace OMA.R_mo_472504_R1_H2_R1

open OMA.S_mo_472504 (IsBig nextSubfield tower)

/-- Case where the second step `tower 2` is finite-dimensional over `ℚ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K],
    IsBig K → ¬ FiniteDimensional ℚ (tower (K := K) 1) →
    FiniteDimensional ℚ (tower (K := K) 2) →
    ∃ n : ℕ, tower (K := K) (n + 1) = tower n

/-- Case where the second step `tower 2` remains infinite-dimensional over `ℚ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K],
    IsBig K → ¬ FiniteDimensional ℚ (tower (K := K) 1) →
    ¬ FiniteDimensional ℚ (tower (K := K) 2) →
    ∃ n : ℕ, tower (K := K) (n + 1) = tower n

theorem main : H1 → H2 → OMA.R_mo_472504_R1.H2 := by
  intro h1 h2 K _ _ _ hbig hinf1
  classical
  by_cases hfin2 : FiniteDimensional ℚ (tower (K := K) 2)
  · exact h1 K hbig hinf1 hfin2
  · exact h2 K hbig hinf1 hfin2

end OMA.R_mo_472504_R1_H2_R1
