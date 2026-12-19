import OMAStatements.S_arxiv_1903_03869
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  set t := (r % 4).toNat with ht
  have htc : (t : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  simp only [map_sum, coeff_mk, coeff_C_mul, coeff_rescale]
  have hsum : ∀ k ∈ Finset.range 4,
      Complex.I ^ (k * t) / 4 * ((Complex.I ^ k) ^ n * coeff n f) =
        (Complex.I ^ ((t + n) % 4)) ^ k / 4 * coeff n f := by
    intro k _
    have h1 : Complex.I ^ (t + n) = Complex.I ^ ((t + n) % 4) := by
      conv_lhs => rw [← Nat.mod_add_div (t + n) 4, pow_add, pow_mul, Complex.I_pow_four, one_pow,
        mul_one]
    rw [← h1, ← pow_mul, ← pow_mul]
    have h2 : Complex.I ^ (k * t) * Complex.I ^ (k * n) = Complex.I ^ ((t + n) * k) := by
      rw [← pow_add]; ring_nf
    rw [← h2]
    ring
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul, ← Finset.sum_div]
  have hiff : ((n : ℤ) + r) % 4 = 0 ↔ (t + n) % 4 = 0 := by omega
  have hlt : (t + n) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hc : (t + n) % 4 = 0
  · rw [if_pos (hiff.2 hc), hc]
    simp [Finset.sum_range_succ]
  · rw [if_neg (fun h => hc (hiff.1 h))]
    interval_cases h : (t + n) % 4
    · exact absurd rfl hc
    all_goals simp [Finset.sum_range_succ, pow_succ, pow_two]
