import OMAReductions.R_Erdos30_erdos_30_R4

namespace OMA.R_Erdos30_erdos_30_R4_H1_R1

open Finset Filter
open scoped ArithmeticFunction

/-- Small divisors. Counting multiples costs at most one per divisor, so the
rounding loss is O(√n log n). The main coefficient is the classical partial
sum of μ(d) log(d) / d, tending to -1. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∑ m ∈ (Ioc ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ n), ∑ d ∈ m.divisors with d ≤ Nat.sqrt n, ((ArithmeticFunction.moebius d : ℝ) * Real.log d)) ≤
      -(3 * ((n : ℝ) ^ ((21 : ℝ) / 40)) / 4)

/-- Large divisors. The complementary factor is at most √n. This part
requires cancellation of Möbius weights in short intervals. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∑ m ∈ (Ioc ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ n), ∑ d ∈ m.divisors with Nat.sqrt n < d, ((ArithmeticFunction.moebius d : ℝ) * Real.log d)) ≤
      ((n : ℝ) ^ ((21 : ℝ) / 40)) / 4

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H1 := by
  intro hs hl
  unfold H1 at hs
  unfold H2 at hl
  unfold OMA.R_Erdos30_erdos_30_R4.H1
  filter_upwards [hs, hl] with n hsmall hlarge
  have hsplit := add_le_add hsmall hlarge
  rw [← sum_add_distrib] at hsplit
  have hid (m : ℕ) :
      (∑ d ∈ m.divisors with d ≤ Nat.sqrt n, ((ArithmeticFunction.moebius d : ℝ) * Real.log d)) +
      (∑ d ∈ m.divisors with Nat.sqrt n < d, ((ArithmeticFunction.moebius d : ℝ) * Real.log d)) =
      -ArithmeticFunction.vonMangoldt m := by
    simpa only [not_le, ArithmeticFunction.log_apply] using
      (sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ Nat.sqrt n) (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log d)).trans
        (ArithmeticFunction.sum_moebius_mul_log_eq (n := m))
  simp only [hid, sum_neg_distrib] at hsplit
  have hw : 0 ≤ ((n : ℝ) ^ ((21 : ℝ) / 40)) := by positivity
  have hle : ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ ≤ n := by
    simpa using Nat.floor_mono (sub_le_self (n : ℝ) hw)
  have hsub : Ioc 0 ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ ⊆ Ioc 0 n :=
    Ioc_subset_Ioc_right hle
  have hd : Ioc 0 n \ Ioc 0 ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ = (Ioc ⌊(n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40))⌋₊ n) := by
    ext m
    simp only [Finset.mem_sdiff, mem_Ioc]
    omega
  change ((n : ℝ) ^ ((21 : ℝ) / 40)) / 2 ≤ Chebyshev.psi n - Chebyshev.psi ((n : ℝ) - ((n : ℝ) ^ ((21 : ℝ) / 40)))
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, ← sum_sdiff_eq_sub hsub, hd]
  linarith

end OMA.R_Erdos30_erdos_30_R4_H1_R1
