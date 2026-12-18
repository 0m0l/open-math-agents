import OMAStatements.S_oeis_a213537

/-!
# Reduction of OEIS A213537

Record first differences of a cousin-prime recurrence sequence. The target asserts two primality properties of
two different integers, for every record difference `v`:

  `∀ v, IsRecordDiff v → v.Prime ∧ (v + 4).Prime`

`v` and `v + 4` are distinct numbers; primality of one neither implies nor is implied by primality of the
other. Both claims are guarded by the same predicate `IsRecordDiff`, so the split is clean and `main` pairs
them pointwise.
-/

namespace OMA.R_oeis_a213537_R1

open OMA.S_oeis_a213537

/-- Every record difference is prime. -/
def H1 : Prop := ∀ v : ℕ, IsRecordDiff v → v.Prime

/-- Four above every record difference is prime. -/
def H2 : Prop := ∀ v : ℕ, IsRecordDiff v → (v + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213537.main := by
  intro h1 h2 v hv
  exact ⟨h1 v hv, h2 v hv⟩

end OMA.R_oeis_a213537_R1
