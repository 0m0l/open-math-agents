import OMAReductions.R_wpc_omv_conjecture_R1
import Mathlib

/-!
# Elimination of Real Powers into Pure Natural-Number Polynomial Bounds for the OMv Conjecture

Refines `wpc-omv-conjecture.R1.H2` by eliminating real exponentiation `Real.rpow` completely:
1. For `k = 0` and every `n ≥ 1`, `3 - 1 / ((0 : ℝ) + 1) = 2`, so the real bound
   `(T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((0 : ℝ) + 1))` is equivalent to the pure natural-number
   quadratic bound `T n ≤ n ^ 2` (`H1`).
2. For every `k ≥ 1` and `n ≥ 1`, raising `(T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))` to the
   `(k + 1)`-th power yields the exact pure natural-number polynomial bound
   `(T n) ^ (k + 1) ≤ n ^ (3 * k + 2)` (`H2`).
-/

open OMA.S_wpc_omv_conjecture

namespace OMA.R_wpc_omv_conjecture_R1_H2_R1

private lemma nat_pow_bound_of_rpow_bound {T n k : ℕ}
    (h : (T : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) :
    T ^ (k + 1) ≤ n ^ (3 * k + 2) := by
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : ((T : ℝ)) ^ (k + 1) ≤ ((n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ^ (k + 1) :=
    pow_le_pow_left₀ hTnn h (k + 1)
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hexp : (3 - 1 / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) = ((3 * k + 2 : ℕ) : ℝ) := by
    push_cast
    field_simp [hk_ne]
    ring
  have hrhs : ((n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ^ (k + 1) = ((n ^ (3 * k + 2) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) (k + 1),
      ← Real.rpow_mul hn_nn, hexp, Real.rpow_natCast]
    push_cast
    rfl
  rw [hrhs] at hpow
  exact_mod_cast hpow

/-- Quadratic-time impossibility (`k = 0`): no `OnlineWordRAM` solves OMv in time `T n ≤ n ^ 2`
for all sufficiently large `n`. -/
def H1 : Prop :=
  ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),
    (∀ n : ℕ, N₀ ≤ n → T n ≤ n ^ 2) ∧
    SolvesOMvInTime alg T

/-- Truly subcubic impossibility (`1 ≤ k`) in pure natural-number polynomial form:
no `OnlineWordRAM` solves OMv with `(T n) ^ (k + 1) ≤ n ^ (3 * k + 2)` for all `n ≥ N₀`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),
      (∀ n : ℕ, N₀ ≤ n → (T n) ^ (k + 1) ≤ n ^ (3 * k + 2)) ∧
      SolvesOMvInTime alg T

theorem main : H1 → H2 → OMA.R_wpc_omv_conjecture_R1.H2 := by
  intro h1 h2 k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rintro ⟨alg, T, N₀, hT, hsol⟩
    refine h1 ⟨alg, T, max N₀ 1, fun n hn => ?_, hsol⟩
    have hTn := hT n (le_trans (le_max_left N₀ 1) hn)
    have hpow := nat_pow_bound_of_rpow_bound hTn
    simpa using hpow
  · rintro ⟨alg, T, N₀, hT, hsol⟩
    refine h2 k hkpos ⟨alg, T, max N₀ 1, fun n hn => ?_, hsol⟩
    have hTn := hT n (le_trans (le_max_left N₀ 1) hn)
    exact nat_pow_bound_of_rpow_bound hTn

end OMA.R_wpc_omv_conjecture_R1_H2_R1
