import OMAStatements.S_oeis_a308691
import Mathlib

/-!
# A308691: zero-density records for powers of two

`229` is a record: `2 ^ 229` has exactly one zero digit among its `69` digits, so its
zero fraction is `1 / 69`. Every earlier term with a zero digit has a strictly larger
fraction (`H1`). Hence, for `k > 229`, `P k` can only hold if the zero density of
`2 ^ k` is strictly below `1 / 69`, which is equivalent to `69 * zeros k < len k`
(`H3`). The bounded window `229 < k <= 1000` is isolated as `H2`.
-/

namespace OMA.R_oeis_a308691_R1

open OMA.S_oeis_a308691

/-- The initial segment: no zero fraction below `1 / 69` occurs for `0 < j <= 229`. -/
def H1 : Prop := ∀ j : ℕ, 0 < j → j ≤ 229 → 0 < zeros j → (1 : ℚ) / 69 ≤ frac j

/-- Bounded window: the conjecture holds for `229 < k <= 1000`. -/
def H2 : Prop := ∀ k : ℕ, 229 < k → k ≤ 1000 → ¬ P k

/-- Density statement beyond the computed range: no `k > 1000` reaches density `1 / 69`. -/
def H3 : Prop := ∀ k : ℕ, 1000 < k → ¬ (0 < zeros k ∧ 69 * zeros k < len k)

theorem zeros_229 : zeros 229 = 1 := by decide

theorem len_229 : len 229 = 69 := by decide

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308691.main := by
  intro h1 h2 h3 k hk hP
  by_cases hle : k ≤ 1000
  · exact h2 k hk hle hP
  · have hgt : 1000 < k := by omega
    have hz : 0 < zeros 229 := by rw [zeros_229]; norm_num
    have hfrac : frac 229 = (1 : ℚ) / 69 := by
      unfold frac
      rw [zeros_229, len_229]
      norm_num
    have hlt : frac k < (1 : ℚ) / 69 := by
      rw [← hfrac]
      exact hP.2 229 (by omega) hz
    have hlenpos : (0 : ℚ) < (len k : ℚ) := by
      have hpos : 0 < len k := by
        unfold len
        rw [Nat.length_digits 10 (2 ^ k) (by norm_num) (pow_ne_zero k (by norm_num))]
        omega
      exact_mod_cast hpos
    have hkey : (69 : ℚ) * (zeros k : ℚ) < (len k : ℚ) := by
      have h := (div_lt_iff₀ hlenpos).mp hlt
      nlinarith
    have hnat : 69 * zeros k < len k := by exact_mod_cast hkey
    exact h3 k hgt ⟨hP.1, hnat⟩

end OMA.R_oeis_a308691_R1
