import OMAReductions.R_oeis_a248186_R1
import Mathlib

-- Step oeis-a248186.R1.H1: tail k = 1/(3(k+1)(k+2)(k+3)) and t^3 - t = n^3/3 + 1/(9 n^3) for t = threshold n.

namespace OMA_A248186

open OMA.S_oeis_a248186

lemma tail_eq (k : ℕ) : tail k = 1 / (3 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  induction k with
  | zero => unfold tail; norm_num
  | succ k ih =>
    have h : tail (k + 1) = tail k - 1 / (((k : ℝ) + 1) * (k + 2) * (k + 3) * (k + 4)) := by
      unfold tail
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rw [h, ih]
    push_cast
    field_simp
    ring

lemma r_pos : 0 < r := by unfold r; positivity

lemma r_cube : r ^ 3 = 1 / 3 := by
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

lemma key (n : ℕ) (hn : 2 < n) :
    (threshold n ^ 3 - threshold n) * (n : ℝ) ^ 3 = (n : ℝ) ^ 6 / 3 + 1 / 9 := by
  have hN : (0 : ℝ) < n := by positivity
  have ht : threshold n * (n : ℝ) = r * (n : ℝ) ^ 2 + r ^ 2 := by
    unfold threshold; field_simp
  set t := threshold n with htdef
  set N : ℝ := (n : ℝ) with hNdef
  have hr3 := r_cube
  set u := t * N
  set v := r * N ^ 2 + r ^ 2
  have : (t ^ 3 - t) * N ^ 3 = u ^ 3 - u * N ^ 2 := by ring
  rw [this]
  linear_combination (u ^ 2 + u * v + v ^ 2 - N ^ 2) * ht +
    (N ^ 6 + 3 * r * N ^ 4 + 3 * r ^ 2 * N ^ 2 + r ^ 3 + 1 / 3) * hr3

lemma t_gt_two (n : ℕ) (hn : 2 < n) : 2 < threshold n := by
  have hk := key n hn
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < threshold n := by
    unfold threshold; have := r_pos; positivity
  by_contra h
  push Not at h
  set t := threshold n
  set N : ℝ := (n : ℝ) with hNdef
  have h1 : t ^ 3 - t ≤ 8 := by
    have := pow_le_pow_left₀ ht0.le h 3
    nlinarith
  have h3 : (27 : ℝ) ≤ N ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hN 3
    norm_num at this; linarith
  nlinarith

lemma cube_mono {x t : ℝ} (ht : 1 ≤ t) (hxt : t < x) : t ^ 3 - t < x ^ 3 - x := by
  nlinarith [mul_pos (sub_pos.mpr hxt) (by nlinarith : (0:ℝ) < x ^ 2 + x * t + t ^ 2 - 1)]

lemma cube_mono' {x t : ℝ} (hx : 1 ≤ x) (hxt : x ≤ t) : x ^ 3 - x ≤ t ^ 3 - t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (by nlinarith : (0:ℝ) ≤ x ^ 2 + x * t + t ^ 2 - 1)]

lemma cond_iff (n k : ℕ) (hn : 2 < n) :
    tail k < 1 / (n : ℝ) ^ 3 ↔ (n : ℝ) ^ 3 < 3 * (((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 2)) := by
  rw [tail_eq]
  have hN : (0 : ℝ) < n := by positivity
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

end OMA_A248186

open OMA_A248186 OMA.S_oeis_a248186 in
theorem OMA.solution : OMA.R_oeis_a248186_R1.H1 := by
  intro n hn
  have hk := key n hn
  have h2 := t_gt_two n hn
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_⟩
  show tail _ < _
  rw [cond_iff n _ hn]
  have hlt := Nat.lt_floor_add_one (threshold n - 1)
  have hx : threshold n < (⌊threshold n - 1⌋₊ : ℝ) + 2 := by linarith
  have hm := cube_mono (by linarith) hx
  set t := threshold n
  set N : ℝ := (n : ℝ) with hNdef
  have h3 : (27 : ℝ) ≤ N ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hN 3
    norm_num at this; linarith
  have : N ^ 3 < 3 * (t ^ 3 - t) := by
    by_contra hc; push Not at hc
    nlinarith
  linarith
