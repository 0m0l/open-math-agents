import Mathlib

/-!
# Exact value of the logarithmic-probability game

Source: https://mathoverflow.net/questions/292417/what-is-the-value-of-this-simple-game-with-primes
Credit: @kent234535

This addresses the independently asked question at the end of the post.
Alice chooses an integer in [1,b] and Bob chooses one in (a,b].
The payoff at (n,m) is 1/log(m-n) for m-n > 2 and zero otherwise.
A mixed strategy is a nonnegative vector on the respective interval with
sum one. The value is the largest expected payoff that a single Alice
strategy guarantees against all Bob strategies. The intervals have
nonnegative integer endpoints a < b.
-/

namespace OMA.S_mo_292417

noncomputable section

def kernel (d : ℕ) : ℝ := (Real.log ((d + 3 : ℕ) : ℝ))⁻¹

def payoff (n m : ℕ) : ℝ :=
  if n + 3 ≤ m then kernel (m - n - 3) else 0

def distribution (domain : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n ∈ domain, 0 ≤ w n) ∧ (∑ n ∈ domain, w n) = 1

def guaranteed (a b : ℕ) : Set ℝ :=
  { v | ∃ w : ℕ → ℝ, distribution (Finset.Icc 1 b) w ∧
    ∀ m ∈ Finset.Icc (a + 1) b, v ≤ ∑ n ∈ Finset.Icc 1 b, w n * payoff n m }

def mixedGuaranteed (a b : ℕ) : Set ℝ :=
  { v | ∃ w : ℕ → ℝ, distribution (Finset.Icc 1 b) w ∧
    ∀ q : ℕ → ℝ, distribution (Finset.Icc (a + 1) b) q →
      v ≤ ∑ m ∈ Finset.Icc (a + 1) b,
        q m * ∑ n ∈ Finset.Icc 1 b, w n * payoff n m }

def weight (j : ℕ) : ℝ :=
  (1 - ∑ i : Fin j, weight i.val * kernel (j - i.val)) / kernel 0
termination_by j
decreasing_by exact i.isLt

theorem main : ∀ (a b : ℕ), a < b →
    IsGreatest (mixedGuaranteed a b)
      (if 3 ≤ a then (∑ i ∈ Finset.range (b - a), weight i)⁻¹ else 0) := by
  sorry

end

end OMA.S_mo_292417
