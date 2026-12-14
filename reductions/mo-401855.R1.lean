import OMAStatements.S_mo_401855

/-!
# Reduction of `mo-401855`

Splits the average of `alpha` over all positive integers from the existence of the limit over primes.
-/

namespace OMA.R_mo_401855_R1

open Filter OMA.S_mo_401855
open scoped Topology

/-- Average over all positive integers converges to `π² / 3`. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, alpha n) / ((N : ℝ) * Real.log N))
    atTop (𝓝 (Real.pi ^ 2 / 3))

/-- Average over primes has a finite limit. -/
def H2 : Prop :=
  ∃ A : ℝ, Tendsto (fun N : ℕ =>
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p) / (Nat.primeCounting N : ℝ))
    atTop (𝓝 A)

theorem main : H1 → H2 → type_of% @OMA.S_mo_401855.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_401855_R1
