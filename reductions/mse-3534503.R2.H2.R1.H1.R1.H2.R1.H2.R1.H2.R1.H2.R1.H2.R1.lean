import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-3534503.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-3534503.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# No stuck prime set: a fifth kernel-checked range and the core beyond it

The step asks, for every bound `P > 6000` and every nonempty set `S` of odd primes up to `P`,
for a member `p` of `S` such that each geometric sum of prime length `3 ≤ r < P` in `p` has a
prime factor above `P` or outside `S`.

* `H1`: the bounds `6000 < P ≤ 6500`, a finite check. One elimination order of the odd primes
  up to `6500` works for every such bound: each sum either has a prime factor above `6500`, or
  has a prime factor earlier in the order. A kernel computation checks this.
* `H2`: the bounds `P > 6500` (the remaining core). A stuck set for such a bound gives an odd
  square counterexample to the root problem, so this core is the root problem itself.
-/

namespace OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite range: bounds from `6001` to `6500`. -/
def H1 : Prop :=
  ∀ P : ℕ, 6000 < P → P ≤ 6500 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- The core: bounds above `6500`. -/
def H2 : Prop :=
  ∀ P : ℕ, 6500 < P → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

theorem main : H1 → H2 → OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 P hP S hS hSp
  by_cases hPX : P ≤ 6500
  · exact h1 P hP hPX S hS hSp
  · exact h2 P (by omega) S hS hSp

end OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
