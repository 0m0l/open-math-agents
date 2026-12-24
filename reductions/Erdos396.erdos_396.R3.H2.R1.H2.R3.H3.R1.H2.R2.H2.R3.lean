import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib

/-!
# Falling factorial valuation as a block sum (`R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R3`)

The step bounds the `p`-adic valuation of the falling factorial `n.descFactorial (k + 1)`.

`H1` is the elementary identity: for `k < n` every factor `n - i` (`i ≤ k`) is nonzero, so the
valuation of the product `n (n - 1) ⋯ (n - k)` is the sum of the valuations
`∑ i ∈ range (k + 1), padicValNat p (n - i)` (induction on `k` with `Nat.descFactorial_succ`).

`H2` is the step with the falling factorial valuation replaced by that block sum; it is
equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R3

open Finset

/-- The `p`-adic valuation of the falling factorial `n (n - 1) ⋯ (n - k)` is the sum of the
valuations of its `k + 1` factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → k < n →
    (Nat.descFactorial n (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)

/-- The step with the falling factorial valuation written as a sum over the block. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hn, L, hs, hl⟩ := h2 K
  refine ⟨k, hK, B, n, hn, L, fun p hp hpB => ?_, fun p hp hpB => ?_⟩
  · rw [h1 n k p hp hn]; exact hs p hp hpB
  · rw [h1 n k p hp hn]; exact hl p hp hpB

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R3
