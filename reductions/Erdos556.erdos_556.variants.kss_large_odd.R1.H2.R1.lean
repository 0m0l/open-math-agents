import OMAReductions.R_Erdos556_erdos_556_variants_kss_large_odd_R1

/-!
# Reduction of the odd lower-bound step of `kss_large_odd.R1` to the all-`n` bound
Credit: @

Step `H2` of the merged reduction `Erdos556.erdos_556.variants.kss_large_odd.R1` asks for
eventually all odd `n`,
`4n − 3 ≤ multicolourRamsey (cycleGraph n) 3`.
The solved theorem `erdos_556.variants.odd_lower_bound` proves this for **every** odd
`n ≥ 3`, so it is strictly stronger and implies the eventual step.

`H1` is the all-`n` lower bound, `H2` its eventual consequence.
-/

open Filter SimpleGraph

namespace OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1_H2_R1

/-- The solved all-`n` odd lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3

/-- The eventual odd lower bound follows from the all-`n` version. -/
def H2 : Prop :=
  (∀ n : ℕ, 3 ≤ n → Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3) →
  ∀ᶠ n : ℕ in atTop, Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3

theorem main : H1 → H2 →
    OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1_H2_R1
