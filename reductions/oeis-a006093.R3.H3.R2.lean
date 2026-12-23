import OMAReductions.R_oeis_a006093_R3

/-!
# OEIS A006093, R3.H3: 2-adic parity obstruction and unit-shift split

Splits `OMA.R_oeis_a006093_R3.H3` into three cases:
- `H1`: even shift `d ≥ 2` with `i = 1`, where `b(1) = 2 + d` is even while all `b(k)` for
  `k ≥ 2` are odd, making `intervalSum d m 1 j ≠ intervalSum d m s t` unconditionally provable.
- `H2`: unit shifts `d = -1` or `d = 1`.
- `H3`: larger shifts `d ≥ 2` excluding `i = 1 ∧ Even d`.
-/

open scoped BigOperators
open Finset OMA.S_oeis_a006093

namespace OMA.R_oeis_a006093_R3_H3_R2

/-- Even shift `d ≥ 2` with `i = 1`: unconditionally impossible by 2-adic parity. -/
def H1 : Prop :=
  ∀ (d : ℤ) (m j s t : ℕ), -1 ≤ d → d ≠ 0 → Even d →
    0 < m → 1 ≤ j → j < s → s ≤ t →
    intervalSum d m 1 j ≠ intervalSum d m s t

/-- Unit-shift sub-case: `d = -1` or `d = 1`. -/
def H2 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), (d = -1 ∨ d = 1) → 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
    let b (k : ℕ) := ((p k : ℤ) + d).toNat
    let A := Icc i j
    let B := Icc s t
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s) ^ (B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    intervalSum d m i j ≠ intervalSum d m s t

/-- Larger-shift sub-case: `d ≥ 2`, excluding the solved `i = 1 ∧ Even d` branch. -/
def H3 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), 2 ≤ d → ¬ (i = 1 ∧ Even d) → 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
    let b (k : ℕ) := ((p k : ℤ) + d).toNat
    let A := Icc i j
    let B := Icc s t
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s) ^ (B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    intervalSum d m i j ≠ intervalSum d m s t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006093_R3.H3 := by
  intro h1 h2 h3 d m i j s t hd hd0 hm hi hij hjs hst hlen hcase p b A B hdiv hceil
  by_cases hu : d = -1 ∨ d = 1
  · exact h2 d m i j s t hu hm hi hij hjs hst hlen hcase hdiv hceil
  · have hd2 : 2 ≤ d := by omega
    by_cases hpar : i = 1 ∧ Even d
    · rcases hpar with ⟨rfl, hev⟩
      exact h1 d m j s t hd hd0 hev hm hij hjs (by omega)
    · exact h3 d m i j s t hd2 hpar hm hi hij hjs hst hlen hcase hdiv hceil

end OMA.R_oeis_a006093_R3_H3_R2
