import OMAReductions.R_oeis_a248186_R1
import Mathlib

-- Step oeis-a248186.R1.H2: every admissible m satisfies m + 2 > threshold n, hence floor(threshold n - 1) <= m.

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
theorem OMA.solution : OMA.R_oeis_a248186_R1.H2 := by
  intro n hn m hm
  obtain ⟨hm0, hmt⟩ := hm
  have hk := key n hn
  have h2 := t_gt_two n hn
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cond_iff n m hn] at hmt
  have hnat : n ^ 3 + 1 ≤ 3 * ((m + 2) ^ 3 - (m + 2)) := by
    have e : (3 * (((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2))) = ((3 * ((m + 1) * (m + 2) * (m + 3)) : ℕ) : ℝ) := by
      push_cast; ring
    rw [e] at hmt
    have hlt : n ^ 3 < 3 * ((m + 1) * (m + 2) * (m + 3)) := by exact_mod_cast hmt
    have e2 : (m + 2) ^ 3 - (m + 2) = (m + 1) * (m + 2) * (m + 3) := by
      have : (m + 1) * (m + 2) * (m + 3) + (m + 2) = (m + 2) ^ 3 := by ring
      omega
    rw [e2]; omega
  have hreal : (n : ℝ) ^ 3 + 1 ≤ 3 * (((m : ℝ) + 2) ^ 3 - ((m : ℝ) + 2)) := by
    have e2 : ((m + 2) ^ 3 - (m + 2) : ℕ) = ((m + 1) * (m + 2) * (m + 3) : ℕ) := by
      have : (m + 1) * (m + 2) * (m + 3) + (m + 2) = (m + 2) ^ 3 := by ring
      omega
    rw [e2] at hnat
    have : ((n ^ 3 + 1 : ℕ) : ℝ) ≤ ((3 * ((m + 1) * (m + 2) * (m + 3)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this
    nlinarith
  have hx : threshold n < (m : ℝ) + 2 := by
    by_contra hc
    push Not at hc
    have hmono := cube_mono' (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hc
    set t := threshold n
    set N : ℝ := (n : ℝ) with hNdef
    have h3 : (27 : ℝ) ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hN 3
      norm_num at this; linarith
    nlinarith
  have : ⌊threshold n - 1⌋₊ < m + 1 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast; linarith
  omega
