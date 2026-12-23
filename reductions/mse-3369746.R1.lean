import OMAStatements.S_mse_3369746

-- Reduction mse-3369746.R1 of the rare-gaps totient conjecture
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two comparison families of the totient-gap claim

In every window of six consecutive positive `k`, the number of `n` with
`φ(n) = φ(n + k)` is eventually strictly smallest at the position `k ≡ 3 (mod 6)`
and strictly largest at the position `k ≡ 0 (mod 6)`. Each of the two
families of comparisons is one step.
-/

namespace OMA.R_mse_3369746_R1

open OMA.S_mse_3369746 Filter

/-- The minimum class: at the position `k ≡ 3 (mod 6)` of every window of six
consecutive positive `k`, the count is eventually strictly below the count at
every other position of the window. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 3 → count k x < count k' x

/-- The maximum class: at the position `k ≡ 0 (mod 6)` of every window of six
consecutive positive `k`, the count is eventually strictly above the count at
every other position of the window. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

theorem main : H1 → H2 → type_of% @OMA.S_mse_3369746.main := by
  intro h1 h2 j hj k hk k' hk' hne
  exact eventually_and.mpr ⟨h1 j hj k hk k' hk' hne, h2 j hj k hk k' hk' hne⟩

end OMA.R_mse_3369746_R1
