import OMAReductions.R_PrimeTriplets_prime_triplets_R1
import Mathlib

-- Credit: @longvvy
-- Negligible composite-prime-power contribution to the triple von Mangoldt sum.
-- Uses the Mathlib Chebyshev estimate and logarithm versus power asymptotics.
-- The finite bound is 6 sqrt(N + 6) log(N + 6)^3, hence o(N).
-- Credit: @green-notes for the canonical prime-triplet reduction.

open scoped BigOperators
open Finset Filter ArithmeticFunction
open Real

namespace PrimeTripletsNegligiblePrimePowers

private noncomputable def badWeight (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

private lemma badWeight_nonneg (n : ℕ) : 0 ≤ badWeight n := by
  unfold badWeight
  split_ifs <;> positivity

private lemma badWeight_sum (M : ℕ) :
    ∑ n ∈ range (M + 1), badWeight n = Chebyshev.psi M - Chebyshev.theta M := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast]
  rw [sum_filter]
  have h := Finset.sum_Ioc_add_eq_sum_Icc (f := badWeight) (Nat.zero_le M)
  have hz : badWeight 0 = 0 := by simp [badWeight]
  rw [hz, add_zero] at h
  calc
    _ = ∑ n ∈ Icc 0 M, badWeight n := by
      congr 1
      ext n
      simp
    _ = ∑ n ∈ Ioc 0 M, badWeight n := h.symm
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp only [badWeight]
      split_ifs <;> simp_all

private lemma shifted_bad_sum (N j : ℕ) (hj : j ≤ 6) :
    ∑ n ∈ range N, badWeight (n + j) ≤ Chebyshev.psi (N + 6) - Chebyshev.theta (N + 6) := by
  have hs := badWeight_sum (N + 6)
  push_cast at hs
  rw [← hs]
  have he : ∑ n ∈ range N, badWeight (n + j) =
      ∑ n ∈ (range N).image (fun n => n + j), badWeight n := by
    rw [sum_image]
    intro a ha b hb hab
    exact Nat.add_right_cancel hab
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases mem_image.mp hn with ⟨m, hm, rfl⟩
    simp only [mem_range] at *
    omega
  · intro n hn hn'
    exact badWeight_nonneg n

private lemma mangoldt_bound (N n : ℕ) (hn : n ≤ N + 6) :
    vonMangoldt n ≤ log (N + 6 : ℝ) := by
  by_cases hz : n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero]
    apply log_nonneg
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  · exact vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hn))

private lemma point_bound (N n : ℕ) (hn : n < N)
    (hbad : ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)) :
    vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6) ≤
      log (N + 6 : ℝ) ^ 2 * (badWeight n + badWeight (n + 2) + badWeight (n + 6)) := by
  let L : ℝ := log (N + 6 : ℝ)
  have hL : 0 ≤ L := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  have ha := mangoldt_bound N n (by omega)
  have hb := mangoldt_bound N (n + 2) (by omega)
  have hc := mangoldt_bound N (n + 6) (by omega)
  have hw (m : ℕ) (h : ¬ m.Prime) : badWeight m = vonMangoldt m := by
    simp [badWeight, h]
  have z (m : ℕ) := mul_nonneg (sq_nonneg L) (badWeight_nonneg m)
  have pair (x y t : ℕ) (hx : vonMangoldt x ≤ L) (hy : vonMangoldt y ≤ L)
      (ht : ¬ t.Prime) :
      vonMangoldt x * vonMangoldt y * vonMangoldt t ≤ L ^ 2 * badWeight t := by
    rw [sq, hw t ht]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hx hy vonMangoldt_nonneg hL) vonMangoldt_nonneg
  simp only [not_and_or] at hbad
  change _ ≤ L ^ 2 * _
  rcases hbad with h|h|h
  · linarith only [pair _ _ _ hb hc h, z (n+2), z (n+6)]
  · linarith only [pair _ _ _ ha hc h, z n, z (n+6)]
  · linarith only [pair _ _ _ ha hb h, z n, z (n+2)]

private lemma finite_bound (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n => ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)),
      vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6) ≤
      6 * sqrt (N + 6 : ℝ) * log (N + 6 : ℝ) ^ 3 := by
  let L : ℝ := log (N + 6 : ℝ)
  let W : ℝ := Chebyshev.psi (N + 6) - Chebyshev.theta (N + 6)
  have h1 := shifted_bad_sum N 0 (by omega)
  have h2 := shifted_bad_sum N 2 (by omega)
  have h6 := shifted_bad_sum N 6 (by omega)
  simp only [Nat.add_zero] at h1
  have hb : ∑ n ∈ (range N).filter (fun n => ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)),
      vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6) ≤
      3 * L ^ 2 * W := by
    calc
      _ ≤ ∑ n ∈ (range N).filter (fun n => ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)),
          L ^ 2 * (badWeight n + badWeight (n + 2) + badWeight (n + 6)) := by
        apply sum_le_sum
        intro n hn
        exact point_bound N n (mem_range.mp (mem_filter.mp hn).1) (mem_filter.mp hn).2
      _ ≤ ∑ n ∈ range N, L ^ 2 * (badWeight n + badWeight (n + 2) + badWeight (n + 6)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro n hn hn'
        exact mul_nonneg (sq_nonneg L) (add_nonneg (add_nonneg (badWeight_nonneg n) (badWeight_nonneg _)) (badWeight_nonneg _))
      _ = L ^ 2 * ((∑ n ∈ range N, badWeight n) +
          (∑ n ∈ range N, badWeight (n + 2)) + (∑ n ∈ range N, badWeight (n + 6))) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      _ ≤ 3 * L ^ 2 * W := by dsimp [W] at *; nlinarith [sq_nonneg L]
  have hW := Chebyshev.psi_sub_theta_le (x := (N + 6 : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  calc
    _ ≤ 3 * L ^ 2 * W := hb
    _ ≤ 3 * L ^ 2 * (2 * sqrt (N + 6 : ℝ) * L) := by
      exact mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by dsimp [L]; ring

private lemma analytic_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      6 * sqrt (N + 6 : ℝ) * log (N + 6 : ℝ) ^ 3 ≤ ε * (N : ℝ) := by
  have ho := isLittleO_log_rpow_rpow_atTop (r := 3) (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := ho.bound (show 0 < ε / 12 by positivity)
  rcases eventually_atTop.1 hb with ⟨B, hB⟩
  obtain ⟨K : ℕ, hK⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop (max K 6)] with N hN
  have hNK : K ≤ N := (le_max_left K 6).trans hN
  have hN6 : 6 ≤ N := (le_max_right K 6).trans hN
  have hNK' : (K : ℝ) ≤ N := by exact_mod_cast hNK
  have hN6' : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hx : 0 ≤ (N + 6 : ℝ) := by positivity
  have hx1 : 1 ≤ (N + 6 : ℝ) := by linarith
  have hlog : 0 ≤ log (N + 6 : ℝ) := log_nonneg hx1
  have hsqrt := sqrt_nonneg (N + 6 : ℝ)
  have hsquare := sq_sqrt hx
  have hbN := hB (N + 6 : ℝ) (by linarith)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sqrt_eq_rpow] at hbN
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog 3), abs_of_nonneg hsqrt] at hbN
  have hmul := mul_le_mul_of_nonneg_left hbN hsqrt
  nlinarith

theorem result : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ (range N).filter (fun n => ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)),
      vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6) ≤ ε * (N : ℝ) := by
  intro ε hε
  filter_upwards [analytic_bound ε hε] with N hN
  exact (finite_bound N).trans hN

end PrimeTripletsNegligiblePrimePowers


theorem OMA.solution : OMA.R_PrimeTriplets_prime_triplets_R1.H2 :=
  PrimeTripletsNegligiblePrimePowers.result
