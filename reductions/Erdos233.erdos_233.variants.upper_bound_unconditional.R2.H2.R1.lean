import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
import Mathlib

/-!
# Erdős 233: the integer core from Cramér's conditional bound

Step `Erdos233.erdos_233.variants.upper_bound_unconditional.R2.H2`, the integer core

    ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∑ n < N, primeGap n ^ 2 ≤ C * N * (Nat.log 2 N) ^ 4

of the unconditional `O(N log⁴ N)` bound.

`H1` is the Riemann hypothesis, the input on which Cramér's estimate rests; the
catalogue notes that [Al26] proves it, which is what makes the final bound
unconditional. It is kept as a hypothesis, as [Cra36] states its theorem.

`H2` is Cramér's conditional theorem, the catalogue's
`erdos_233.variants.upper_bound`: under the Riemann hypothesis the squared
prime gaps sum to `O(N (log N)⁴)`, with the real logarithm.

`main` is the quantitative bridge: unwrap the `IsBigO`, replace the real
logarithm by the integer one via `N < 2 ^ (Nat.log 2 N + 1)` (which gives
`Nat.log 2 N ≥ 2`, hence `log N ≤ 2 * Nat.log 2 N * log 2`, once `N ≥ 4`),
and absorb the constant `|c| * (2 log 2)⁴` with `Nat.ceil`.
-/

namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R1

open Filter Real Asymptotics

/-- The Riemann hypothesis, the input of Cramér's conditional bound [Cra36]. -/
def H1 : Prop := RiemannHypothesis

/-- Cramér's bound under the Riemann hypothesis (catalogue
`erdos_233.variants.upper_bound`): the squared prime gaps sum to `O(N log⁴ N)`
with the real logarithm. -/
def H2 : Prop :=
  RiemannHypothesis →
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H2 := by
  intro rh cram
  obtain ⟨c, hc⟩ := isBigO_iff.1 (cram rh)
  have hEv : ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2) ≤ |c| * ((N : ℝ) * (log (N : ℝ)) ^ 4) := by
    filter_upwards [hc, eventually_ge_atTop 4] with N hN hN4
    have hg : (0 : ℝ) ≤ (N : ℝ) * (log (N : ℝ)) ^ 4 := by positivity
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2),
      Real.norm_of_nonneg hg] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hg)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hEv
  refine ⟨Nat.ceil (|c| * (2 * log 2) ^ 4), max N₁ 4, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have two : 0 < log 2 := log_pos (by norm_num)
  have hl2 : 2 ≤ Nat.log 2 N := by
    by_contra h
    have hle : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    norm_num at hle
    omega
  have hlogN : 0 ≤ log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog : log (N : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) * log 2 := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h1 : log (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 :=
      calc log (N : ℝ) < log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
            Real.log_lt_log (by positivity) hlt
        _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 := log_pow ..
    have h2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 ≤ (2 * (Nat.log 2 N : ℝ)) * log 2 := by
      have hl2R : (2 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hl2
      have hstep : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by
        push_cast
        linarith
      exact mul_le_mul_of_nonneg_right hstep two.le
    linarith
  have hceil : |c| * (2 * log 2) ^ 4 ≤ (Nat.ceil (|c| * (2 * log 2) ^ 4) : ℝ) := by
    by_contra h
    exact Nat.lt_irrefl _ (Nat.lt_ceil.2 (not_le.mp h))
  have hmain : (∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2)
      ≤ (Nat.ceil (|c| * (2 * log 2) ^ 4) : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by
    calc (∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2)
        ≤ |c| * ((N : ℝ) * (log (N : ℝ)) ^ 4) := hN₁ N hN1
      _ ≤ |c| * ((N : ℝ) * ((2 * (Nat.log 2 N : ℝ) * log 2) ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogN hlog 4) (by positivity))
            (abs_nonneg c)
      _ = (|c| * (2 * log 2) ^ 4) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by ring
      _ ≤ (Nat.ceil (|c| * (2 * log 2) ^ 4) : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hceil (by positivity)) le_rfl
            (by positivity) (by positivity)
  exact_mod_cast hmain

end OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R1