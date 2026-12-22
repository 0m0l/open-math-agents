import OMAReductions.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2

/-!
# Reduction of the even-cycle step of `luczak_asymptotic.R2` to Benevides–Skokan
Credit: @

Step `H1` of the merged reduction `Erdos556.erdos_556.variants.luczak_asymptotic.R2` asks
`multicolourRamsey (cycleGraph n) 3 ≤ 4n` for eventually all even `n`.  The sharp solved
theorem `benevides_skokan_large_even` gives the exact value `2n` for eventually all even
`n`, so it is strictly stronger.

`H1` is the exact even-cycle theorem, `H2` its `≤ 4n` consequence.
-/

open Filter SimpleGraph

namespace OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H1_R1

/-- Benevides–Skokan: the even-cycle Ramsey number is eventually `2n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → multicolourRamsey (cycleGraph n) 3 = 2 * n

/-- The exact value `2n` gives the weaker bound `≤ 4n`. -/
def H2 : Prop :=
  (∀ᶠ n : ℕ in atTop, Even n → multicolourRamsey (cycleGraph n) 3 = 2 * n) →
  ∀ᶠ n : ℕ in atTop, Even n → multicolourRamsey (cycleGraph n) 3 ≤ 4 * n

theorem main : H1 → H2 →
    OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos556_erdos_556_variants_luczak_asymptotic_R2_H1_R1
