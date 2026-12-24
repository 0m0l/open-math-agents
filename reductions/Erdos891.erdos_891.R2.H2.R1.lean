import OMAReductions.R_Erdos891_erdos_891_R2

/-!
# Reduction of the primorial-lifting step of `erdos_891.R2` to Schinzel's theorem
Credit: @

Step `H2` of the merged reduction `Erdos891.erdos_891.R2` lifts the eventual statement at
parameter `k` to parameter `k + 1`.  The solved theorem `erdos_891.variants.schinzel` gives
the conclusion directly for every `k ≥ 2`, with a *smaller* interval for `m` (its length
omits the factor `(k-1)`-th prime), hence in particular in the larger interval used by the
step.

`H1` is Schinzel's statement, `H2` its consequence for the lifting step.
-/

open Filter
open scoped ArithmeticFunction.omega

namespace OMA.R_Erdos891_erdos_891_R2_H2_R1

/-- Schinzel's theorem: for every `k ≥ 2`, eventually some `m` in the stated interval has
`k < ω m`. -/
def H1 : Prop :=
  ∀ k ≥ 2, ∀ᶠ n in atTop,
    ∃ m ∈ Finset.Ico n (n + (∏ i ∈ Finset.range (k - 1), i.nth Nat.Prime) *
      k.nth Nat.Prime), k < ω m

/-- Schinzel at `k + 1` gives the lifting step directly. -/
def H2 : Prop :=
  (∀ k ≥ 2, ∀ᶠ n in atTop,
    ∃ m ∈ Finset.Ico n (n + (∏ i ∈ Finset.range (k - 1), i.nth Nat.Prime) *
      k.nth Nat.Prime), k < ω m) →
  ∀ k : ℕ, 2 ≤ k →
    (∀ᶠ n in atTop,
      ∃ m ∈ Finset.Ico n (n + ∏ i ∈ Finset.range k, i.nth Nat.Prime), k < ω m) →
    ∀ᶠ n in atTop,
      ∃ m ∈ Finset.Ico n (n + ∏ i ∈ Finset.range (k + 1), i.nth Nat.Prime), k + 1 < ω m

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_R2.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos891_erdos_891_R2_H2_R1
