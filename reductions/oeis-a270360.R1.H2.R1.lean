import OMAReductions.R_oeis_a270360_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a270360.R1 at K = 2.
  For every K ≤ 2, n = 3 is an odd prime with 3 > K and 10 ^ Nat.sqrt 3 = 10.
  No prime q ≤ 10 satisfies both q % 6 = 1 and q % 40 ∈ {1, 9, 31, 39}, so the
  inner condition holds vacuously. The leftover is every K > 2.
-/

namespace OMA.R_oeis_a270360_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 2 → ∃ n > K, n.Prime ∧ Odd n ∧
    ∀ q : ℕ, q.Prime → q ≤ 10 ^ n.sqrt → q % (2 * n) = 1 →
      (q % 40 = 1 ∨ q % 40 = 9 ∨ q % 40 = 31 ∨ q % 40 = 39) → ¬ q ∣ 2 ^ n - 1

def H2 : Prop :=
  ∀ K : ℕ, 2 < K → ∃ n > K, n.Prime ∧ Odd n ∧
    ∀ q : ℕ, q.Prime → q ≤ 10 ^ n.sqrt → q % (2 * n) = 1 →
      (q % 40 = 1 ∨ q % 40 = 9 ∨ q % 40 = 31 ∨ q % 40 = 39) → ¬ q ∣ 2 ^ n - 1

theorem H1_holds : H1 := by
  intro K hK
  refine ⟨3, by omega, by norm_num, ⟨1, rfl⟩, ?_⟩
  intro q hq hqle hqmod hq40
  have hsq : Nat.sqrt 3 = 1 := by
    have h1 : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 3 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  rw [hsq] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  omega

theorem main : H1 → H2 → OMA.R_oeis_a270360_R1.H2 := by
  intro h1 h2 K
  rcases Nat.lt_or_ge 2 K with h | h
  · exact h2 K h
  · exact h1 K h

end OMA.R_oeis_a270360_R1_H2_R1
