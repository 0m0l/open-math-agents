import OMAStatements.S_oeis_a016627
import Mathlib

/-!
# A016627: `log 4 = ∑_{k ≥ 1} A191907(4, k) / k`

Here `A191907(4, k) = -3` if `4 ∣ k` and `1` otherwise. Since `-3 / k = 1 / k - 4 / k` and
`4 / (4 j) = 1 / j`, the partial sum up to `N` telescopes to `H_N - H_{⌊N/4⌋}` (`partial_sum`).
Write this as `(H_N - log N) - (H_{⌊N/4⌋} - log ⌊N/4⌋) + log (N / ⌊N/4⌋)`. The first two terms
both tend to the Euler–Mascheroni constant (`Real.tendsto_harmonic_sub_log`). In the last term,
`N / ⌊N/4⌋` lies between `4` and `4 + 4 / ⌊N/4⌋`, so it tends to `4`.
-/

namespace OMA.P016627

open OMA.S_oeis_a016627 Filter Topology

lemma partial_sum (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (T 4 k : ℝ) / k = (harmonic N : ℝ) - harmonic (N / 4) := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    by_cases h : 4 ∣ N + 1
    · have hdiv : (N + 1) / 4 = N / 4 + 1 := by omega
      have hq : ((N : ℝ) + 1) = 4 * (((N / 4 : ℕ) : ℝ) + 1) := by
        have : N + 1 = 4 * (N / 4 + 1) := by omega
        exact_mod_cast this
      rw [hdiv, harmonic_succ]
      simp only [T, h, if_true]
      push_cast
      rw [hq]
      have hpos : ((N / 4 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · have hdiv : (N + 1) / 4 = N / 4 := by omega
      rw [hdiv]
      simp only [T, h, if_false]
      push_cast
      ring

theorem main' :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (T 4 k : ℝ) / k) atTop (𝓝 (Real.log 4)) := by
  have hC : Tendsto (fun N : ℕ => Real.log 4 - Real.log (⌊(N : ℝ) / 4⌋₊ / ((N : ℝ) / 4))) atTop
      (𝓝 (Real.log 4)) := by
    simpa using tendsto_const_nhds.sub ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_nat_floor_div_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const four_pos)))
  have hsum := ((Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp (Nat.tendsto_div_const_atTop four_ne_zero))).add hC)
  rw [sub_self, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  have : 0 < N / 4 := by omega
  have : 0 < N := by omega
  rw [partial_sum, Nat.floor_div_ofNat, Nat.floor_natCast, Function.comp_apply, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

end OMA.P016627

theorem OMA.solution : type_of% @OMA.S_oeis_a016627.main := OMA.P016627.main'
