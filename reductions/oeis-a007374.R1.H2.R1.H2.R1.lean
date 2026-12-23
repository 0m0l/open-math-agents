import OMAReductions.R_oeis_a007374_R1_H2_R1
import Mathlib

/-!
# oeis-a007374.R1.H2.R1.H2.R1: split off the case `¬ 27 ∣ x`, `¬ 13 ∣ x`
Source of the `36 → 13` switch: `reductions/oeis-a007374.R1.H2.R2.lean`.

Target: step `oeis-a007374.R1.H2.R1.H2`, i.e. for `x` with `1806² ∣ x`, `8 ∤ x`, and every prime of
`[5, 13, 17, 19, 29, ..., 257]` dividing `x` dividing it at least squared, there is `y ≠ x` with
`y.totient = x.totient`.

This reduction separates the sub-case `¬ 27 ∣ x` and `¬ 13 ∣ x`, where the block switch
`36 = 4 · 9 → 13` applies: the hypotheses give `v₂(x) = 2` and `v₃(x) = 2`, so `36` and `x / 36` are
coprime, `13 ∤ x`, and

  `y = 13 * (x / 36)`  satisfies  `φ y = φ 13 * φ (x/36) = 12 φ (x/36) = φ 36 * φ (x/36) = φ x`.

`H1` is that sub-case (a genuine construction, no uniqueness hypothesis), `H2` is the residual
`27 ∣ x ∨ 13 ∣ x`, and `main` is the case split.
-/

-- Credit: @MBimrose

namespace OMA.R_oeis_a007374_R1_H2_R1_H2_R1

/-- The block switch `36 → 13` in the sub-case `27 ∤ x`, `13 ∤ x`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x → ¬ 13 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- The residual case `27 ∣ x ∨ 13 ∣ x`. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → (27 ∣ x ∨ 13 ∣ x) →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1_H2_R1.H2 := by
  intro h1 h2 x hx hd h8 hlist
  by_cases h27 : 27 ∣ x
  · exact h2 x hx hd h8 (Or.inl h27) hlist
  · by_cases h13 : 13 ∣ x
    · exact h2 x hx hd h8 (Or.inr h13) hlist
    · exact h1 x hx hd h8 h27 h13 hlist

end OMA.R_oeis_a007374_R1_H2_R1_H2_R1
