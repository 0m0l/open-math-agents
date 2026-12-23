import OMAStatements.S_oeis_a019335

-- Reduction oeis-a019335.R1 of A019335: primes with primitive root 5
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two residue classes of A019335

The conjecture states an asymptotic equivalence for the residue class 2 mod 5
and the same equivalence for the residue class 3 mod 5. Each class is one step.
-/

namespace OMA.R_oeis_a019335_R1

open OMA.S_oeis_a019335

/-- Residue class 2 mod 5: primes `p ≡ 2 (mod 5)` with primitive root 5 are
asymptotic to `(20 / 19) * Artin's constant` times the number of primes in the class. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (qMod5 N 2 : ℝ) / ((20 / 19 : ℝ) * artinConst * (piMod5 N 2 : ℝ)))
    Filter.atTop (nhds 1)

/-- Residue class 3 mod 5: the same asymptotic equivalence. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (qMod5 N 3 : ℝ) / ((20 / 19 : ℝ) * artinConst * (piMod5 N 3 : ℝ)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019335.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a019335_R1
