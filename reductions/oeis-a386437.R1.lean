import OMAStatements.S_oeis_a386437

/-!
# Reduction of OEIS A386437

Splits the conjunction into the two independent prime density limits.
-/

namespace OMA.R_oeis_a386437_R1

open OMA.S_oeis_a386437

/-- The ratio of repeated primes to distinct primes tends to `11 / 100`. -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((Q n).ncard : ℝ) / ((P n).ncard : ℝ))
    Filter.atTop (nhds (11 / 100))

/-- The density of distinct primes among `a(1..n)` tends to `0`. -/
def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((P n).ncard : ℝ) / (n : ℝ))
    Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386437.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a386437_R1
