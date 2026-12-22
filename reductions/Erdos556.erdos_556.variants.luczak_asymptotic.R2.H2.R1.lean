import OMAReductions.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2

/-!
# Reduction of the odd-cycle step of `luczak_asymptotic.R2` to Kohayakawa–Simonovits–Skokan
Credit: @

Step `H2` of the merged reduction `Erdos556.erdos_556.variants.luczak_asymptotic.R2` asks
`multicolourRamsey (cycleGraph n) 3 ≤ 4n` for eventually all odd `n`.  The sharp solved
theorem `kss_large_odd` gives the exact value `4n − 3` for eventually all odd `n`, so it is
strictly stronger.

`H1` is the exact odd-cycle theorem, `H2` its `≤ 4n` consequence.
-/

open Filter SimpleGraph

namespace OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H2_R1

/-- Kohayakawa–Simonovits–Skokan: the odd-cycle Ramsey number is eventually `4n − 3`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 = 4 * n - 3

/-- The exact value `4n − 3` gives the weaker bound `≤ 4n`. -/
def H2 : Prop :=
  (∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 = 4 * n - 3) →
  ∀ᶠ n : ℕ in atTop, Odd n → multicolourRamsey (cycleGraph n) 3 ≤ 4 * n

theorem main : H1 → H2 →
    OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H2_R1
