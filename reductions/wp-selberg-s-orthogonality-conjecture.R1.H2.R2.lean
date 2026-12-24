import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1
import Mathlib

/-!
# A nonresonant Dirichlet twist and partial summation
For a pair of distinct primitive Selberg series, H1 approximates the mixed
prime coefficients in partial sums by a scalar multiple of a single
nonresonant character twist. The remainder saves two powers of the logarithm.
H2 controls the twist at the harmonic weight. H3 controls the remainder there
by partial summation, giving the desired bounded sharp prime correlations.
-/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2

open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators

/-- A sufficient prime-sum estimate for mixed coefficients after removing an oscillatory term. -/
def H1 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    ∃ (q : ℕ) (_hq : 0 < q) (χ : DirichletCharacter ℂ q) (u : ℝ) (c : ℂ) (K : ℝ),
      (χ ≠ 1 ∨ u ≠ 0) ∧ 0 ≤ K ∧ ∀ x : ℕ, 2 ≤ x →
        ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          (F.coefficient p * star (G.coefficient p) -
            c * (χ p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)))‖ ≤
          K * (x : ℝ) / (Real.log x)^2

/-- Sharp reciprocal-prime sums of a Dirichlet character with a nonresonant imaginary shift. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ), (χ ≠ 1 ∨ u ≠ 0) →
    ∃ M : ℝ, ∀ x : ℕ, 2 ≤ x →
      ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        χ p * (p : ℂ) ^ (-(u : ℂ) * Complex.I) / (p : ℂ)‖ ≤ M

/-- Two logarithmic powers of cancellation in prefix sums suffice for bounded harmonic sums. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℂ) (C : ℝ), 0 ≤ C → b 0 = 0 →
    (∀ n : ℕ, 2 ≤ n → ‖∑ k ∈ Finset.range (n + 1), b k‖ ≤ C * (n : ℝ) / (Real.log n)^2) →
    ∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → ‖∑ k ∈ Finset.range (n + 1), b k / (k : ℂ)‖ ≤ M

theorem main : H1 → H2 → H3 → OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H2 := by
  classical
  intro modelBound twistBound partialSum F G hF hG hFG
  obtain ⟨q, hq, χ, u, c, K, hχ, hK, hmodel⟩ := modelBound F G hF hG hFG
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨T, ht⟩ := twistBound q χ u hχ
  let twist (p : ℕ) : ℂ := χ p * (p : ℂ) ^ (-(u : ℂ) * Complex.I)
  let residual (p : ℕ) : ℂ :=
    if p.Prime then F.coefficient p * star (G.coefficient p) - c * twist p else 0
  have hpref (n : ℕ) (hn : 2 ≤ n) :
      ‖∑ k ∈ Finset.range (n + 1), residual k‖ ≤ K * (n : ℝ) / (Real.log n)^2 := by
    simpa only [residual, twist, Finset.sum_filter] using hmodel n hn
  obtain ⟨R, hr⟩ := partialSum residual K hK (by simp [residual, Nat.not_prime_zero]) hpref
  refine ⟨R + ‖c‖ * T, ?_⟩
  intro x hx
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  have herr : (∑ k ∈ Finset.range (x + 1), residual k / (k : ℂ)) =
      ∑ p ∈ primes, (F.coefficient p * star (G.coefficient p) - c * twist p) / (p : ℂ) := by
    simp only [primes, Finset.sum_filter, residual]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [hp]
  have hsplit : primeCorrelation F G x =
      (∑ k ∈ Finset.range (x + 1), residual k / (k : ℂ)) +
        c * (∑ p ∈ primes, twist p / (p : ℂ)) := by
    rw [herr, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold primeCorrelation
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hr x hx)
    (le_trans (by rw [norm_mul]) (mul_le_mul_of_nonneg_left (ht x hx) (norm_nonneg c))))

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2
