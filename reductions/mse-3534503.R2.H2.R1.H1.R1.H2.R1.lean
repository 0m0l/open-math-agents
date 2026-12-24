import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1
import Mathlib

-- Reduction mse-3534503.R2.H2.R1.H1.R1.H2.R1 of step mse-3534503.R2.H2.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
# No stuck prime set: a kernel-checked range and the core beyond it

The step asks, for every bound `P ≥ 14` and every nonempty set `S` of odd primes up to `P`,
for a member `p` of `S` such that each geometric sum of prime length `3 ≤ r < P` in `p` has a
prime factor above `P` or outside `S`.

* `H1`: the bounds `14 ≤ P ≤ 2000`, a finite check. One elimination order of the odd primes up
  to `2000` works for every such bound: each sum either has a prime factor above `2000`, or has a
  prime factor earlier in the order. A kernel computation checks this.
* `H2`: the bounds `P > 2000` (the remaining core). A bounded search finds no stuck set for
  `P ≤ 4000`.
-/

namespace OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1

/-- The finite range: bounds from `14` to `2000`. -/
def H1 : Prop :=
  ∀ P : ℕ, 14 ≤ P → P ≤ 2000 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- The core: bounds above `2000`. -/
def H2 : Prop :=
  ∀ P : ℕ, 2000 < P → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

theorem main : H1 → H2 → OMA.R_mse_3534503_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 P hP S hS hSp
  by_cases hPX : P ≤ 2000
  · exact h1 P hP hPX S hS hSp
  · exact h2 P (by omega) S hS hSp

end OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1
