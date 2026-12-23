import OMAStatements.S_oeis_a267488

-- Reduction oeis-a267488.R1 of A267488: Smallest b > 1 such that there exists an odd prime p with p < b such that b^(p-1) == 1 (mod p^n).
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a267488_R1

open OMA.S_oeis_a267488

/-- The exact formula for all n > 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → a n = 3 ^ n - 1

/-- The asymptotic equivalence a n ~ 3^n. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (3 : ℝ) ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267488.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267488_R1
