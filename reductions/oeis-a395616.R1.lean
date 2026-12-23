import OMAStatements.S_oeis_a395616

/-!
# Reduction of OEIS A395616

Splits the target into its two independent conjectures:
1. `∀ n ≥ 1, 0 < a n` — existence of a valid cyclic doubling permutation of `ZMod (2 ^ n)` for every `n ≥ 1`.
2. `a n / A016031 n → 1` — asymptotic equivalence to the binary de Bruijn sequence count `A016031 n`.
-/

namespace OMA.R_oeis_a395616_R1

open OMA.S_oeis_a395616

/-- Every order `n ≥ 1` admits at least one valid cyclic doubling permutation. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n

/-- The count `a n` is asymptotically equivalent to `A016031 n`. -/
def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (A016031 n : ℝ)) Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395616.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a395616_R1
