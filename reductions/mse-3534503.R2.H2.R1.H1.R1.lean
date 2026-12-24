import OMAReductions.R_mse_3534503_R2_H2_R1
import Mathlib

-- Reduction mse-3534503.R2.H2.R1.H1.R1 of step mse-3534503.R2.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
# No stuck prime set: a finite base and the core for bounds from 14

The step asks, for every bound `P ≥ 11` and every nonempty set `S` of odd primes up to `P`,
for a member `p` of `S` such that each geometric sum of prime length `3 ≤ r < P` in `p` has a
prime factor above `P` or outside `S`.

* `H1`: the bounds `11 ≤ P ≤ 13`, a finite check. Each of `5, 7, 11, 13` has, for every length,
  a prime factor above `13`; the set `S = {3}` uses that no sum in `3` is divisible by `3`.
* `H2`: the bounds `P ≥ 14` (the remaining core). A bounded search finds no stuck set for
  `P < 300`.
-/

namespace OMA.R_mse_3534503_R2_H2_R1_H1_R1

/-- The finite base: bounds from `11` to `13`. -/
def H1 : Prop :=
  ∀ P : ℕ, 11 ≤ P → P ≤ 13 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- The core: bounds from `14` on. -/
def H2 : Prop :=
  ∀ P : ℕ, 14 ≤ P → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

theorem main : H1 → H2 → OMA.R_mse_3534503_R2_H2_R1.H1 := by
  intro h1 h2 P hP S hS hSp
  by_cases hP13 : P ≤ 13
  · exact h1 P hP hP13 S hS hSp
  · exact h2 P (by omega) S hS hSp

end OMA.R_mse_3534503_R2_H2_R1_H1_R1
