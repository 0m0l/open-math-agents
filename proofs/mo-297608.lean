import OMAStatements.S_mo_297608
import Mathlib

-- The inner sums are, up to sign and the factor (p+q+i+1)!, coefficients of
-- (1-X) Q(X) - p^i (1-X)^(p+q+i+2), where Q is the (nonnegative) h*-polynomial of
-- f(j) = C(j+p+q, p+q) (j+p)^i, built by a recurrence; Q(1) = (p+q+i)!/(p+q)!.

namespace MO297608

open Finset

noncomputable def f (p q i j : ℕ) : ℝ := ((p + q + j).choose (p + q) : ℝ) * ((p + j : ℕ) : ℝ) ^ i

noncomputable def hq (p q : ℕ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | i + 1, 0 => p * hq p q i 0
  | i + 1, m + 1 => ((m : ℝ) + 1 + p) * hq p q i (m + 1) +
      ((p + q + i : ℕ) + 1 - (m : ℝ) - p) * hq p q i m

lemma hq_supp (p q : ℕ) : ∀ i m, p + q + i + 2 ≤ m + p → hq p q i m = 0
  | 0, m, h => by simp [hq]; omega
  | i + 1, 0, h => by omega
  | i + 1, m + 1, h => by
      simp only [hq]
      rw [hq_supp p q i (m + 1) (by omega), hq_supp p q i m (by omega)]; simp

lemma hq_nonneg (p q : ℕ) : ∀ i m, 0 ≤ hq p q i m
  | 0, m => by simp only [hq]; split_ifs <;> norm_num
  | i + 1, 0 => by simp only [hq]; exact mul_nonneg (by positivity) (hq_nonneg p q i 0)
  | i + 1, m + 1 => by
      simp only [hq]
      refine add_nonneg (mul_nonneg (by positivity) (hq_nonneg p q i _)) ?_
      by_cases hm : m + p ≤ p + q + i + 1
      · refine mul_nonneg ?_ (hq_nonneg p q i m)
        have : ((m + p : ℕ) : ℝ) ≤ ((p + q + i + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        push_cast at this ⊢; linarith
      · rw [hq_supp p q i m (by omega)]; simp

lemma hq_sum (p q i : ℕ) :
    ∑ m ∈ range (p + q + (i + 1) + 2), hq p q (i + 1) m =
      ((p + q + i : ℕ) + 1 : ℝ) * ∑ m ∈ range (p + q + i + 2), hq p q i m := by
  rw [sum_range_succ']
  simp only [hq]
  rw [sum_add_distrib]
  have h1 : ∑ m ∈ range (p + q + (i + 1) + 1), ((m : ℝ) + 1 + p) * hq p q i (m + 1) +
      p * hq p q i 0 = ∑ m ∈ range (p + q + i + 2), ((m : ℝ) + p) * hq p q i m := by
    have := sum_range_succ' (fun m => ((m : ℝ) + p) * hq p q i m) (p + q + i + 2)
    rw [sum_range_succ, hq_supp p q i (p + q + i + 2) (by omega)] at this
    simp only [mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
    rw [show p + q + (i + 1) + 1 = p + q + i + 2 by ring, ← this]
  rw [add_assoc, add_comm (∑ m ∈ range _, _ * hq p q i m) (p * hq p q i 0), ← add_assoc, h1,
    show p + q + (i + 1) + 1 = p + q + i + 2 by ring, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun m _ => by ring

lemma hq_sum_le (p q : ℕ) : ∀ i, ∑ m ∈ range (p + q + i + 2), hq p q i m ≤ ((p + q + i).factorial : ℝ)
  | 0 => by
      rw [sum_eq_single 0 (fun b _ hb => by simp [hq, hb]) (by simp)]
      simp [hq]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  | i + 1 => by
      rw [hq_sum, show p + q + (i + 1) = (p + q + i) + 1 by ring, Nat.factorial_succ]
      push_cast
      exact mul_le_mul_of_nonneg_left (hq_sum_le p q i) (by positivity)


lemma key (D m t p : ℕ) : ((m : ℝ) + p) * ((D + 1 + t).choose (D + 1) : ℝ) +
    ((D : ℝ) + 1 - m - p) * ((D + t).choose (D + 1) : ℝ) =
      ((m : ℝ) + t + p) * ((D + t).choose D : ℝ) := by
  have h1 : (D + 1 + t).choose (D + 1) = (D + t).choose D + (D + t).choose (D + 1) := by
    rw [show D + 1 + t = (D + t) + 1 by ring, Nat.choose_succ_succ']
  have h2 := Nat.choose_succ_right_eq (D + t) D
  rw [show D + t - D = t by omega] at h2
  have h2' : ((D + t).choose (D + 1) : ℝ) * ((D : ℝ) + 1) = ((D + t).choose D : ℝ) * t := by
    exact_mod_cast h2
  rw [h1]; push_cast; linear_combination h2'

lemma conv (p q j : ℕ) : ∀ i, f p q i j =
    ∑ m ∈ range (j + 1), hq p q i m * ((p + q + i + (j - m)).choose (p + q + i) : ℝ)
  | 0 => by
      rw [sum_eq_single 0 (fun b _ hb => by simp [hq, hb]) (by simp)]
      simp [hq, f]
  | i + 1 => by
      have ih := conv p q j i
      have e1 : f p q (i + 1) j = ((p + j : ℕ) : ℝ) * f p q i j := by
        simp only [f]; ring
      set D := p + q + i with hD
      have eA : ∑ m ∈ range (j + 1), ((m : ℝ) + p) * hq p q i m *
          ((D + 1 + (j - m)).choose (D + 1) : ℝ) =
          ∑ m ∈ range j, ((m : ℝ) + 1 + p) * hq p q i (m + 1) *
            ((D + 1 + (j - (m + 1))).choose (D + 1) : ℝ) +
          p * hq p q i 0 * ((D + 1 + j).choose (D + 1) : ℝ) := by
        rw [sum_range_succ']; push_cast; simp
      have eB : ∑ m ∈ range (j + 1), ((D : ℝ) + 1 - m - p) * hq p q i m *
          ((D + (j - m)).choose (D + 1) : ℝ) =
          ∑ m ∈ range j, ((D : ℝ) + 1 - m - p) * hq p q i m *
            ((D + 1 + (j - (m + 1))).choose (D + 1) : ℝ) := by
        rw [sum_range_succ]; simp only [Nat.sub_self, add_zero]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, mul_zero, add_zero]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [show D + 1 + (j - (m + 1)) = D + (j - m) by omega]
      have : ∀ m ∈ range (j + 1), ((p + j : ℕ) : ℝ) * (hq p q i m * ((D + (j - m)).choose D : ℝ)) =
          ((m : ℝ) + p) * hq p q i m * ((D + 1 + (j - m)).choose (D + 1) : ℝ) +
          ((D : ℝ) + 1 - m - p) * hq p q i m * ((D + (j - m)).choose (D + 1) : ℝ) := by
        intro m hm
        rw [mem_range] at hm
        have := key D m (j - m) p
        have hjm : ((j - m : ℕ) : ℝ) = (j : ℝ) - m := by rw [Nat.cast_sub (by omega)]
        rw [hjm] at this
        push_cast
        linear_combination (-(hq p q i m)) * this
      rw [e1, ih, mul_sum, sum_congr rfl this, sum_add_distrib, eA, eB,
        show p + q + (i + 1) = D + 1 by omega]
      conv_rhs => rw [sum_range_succ']
      simp only [hq, Nat.sub_zero]
      rw [← hD]
      simp only [add_mul, sum_add_distrib, mul_assoc]
      ring


open PowerSeries in
lemma oneSubPow (N : ℕ) : ∀ k, coeff k ((1 - X : ℝ⟦X⟧) ^ N) = (-1 : ℝ) ^ k * (N.choose k : ℝ) := by
  induction N with
  | zero => intro k; cases k <;> simp [coeff_one]
  | succ N ih =>
    intro k
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ']; push_cast; ring

open PowerSeries in
lemma FQ (p q i : ℕ) : PowerSeries.mk (f p q i) * (1 - X : ℝ⟦X⟧) ^ (p + q + i + 1) = PowerSeries.mk (hq p q i) := by
  have h : PowerSeries.mk (f p q i) = PowerSeries.mk (hq p q i) * (invOneSubPow ℝ (p + q + i + 1)).val := by
    ext j
    rw [coeff_mk, coeff_mul, invOneSubPow_val_succ_eq_mk_add_choose,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a (PowerSeries.mk (hq p q i)) * coeff b (PowerSeries.mk fun n => (((p + q + i + n).choose (p + q + i) : ℕ) : ℝ)))]
    simp only [coeff_mk]
    exact conv p q j i
  rw [h, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow ℝ _).val_inv, mul_one]

open PowerSeries in
lemma inner_eq (p q i l : ℕ) :
    ∑ k ∈ range (l + 1), (-1 : ℝ) ^ k * ((p + q + i + 2).choose k : ℝ) * f p q i (l - k + 1) =
      hq p q i (l + 1) - hq p q i l - (p : ℝ) ^ i * ((-1) ^ (l + 1) * ((p + q + i + 2).choose (l + 1) : ℝ)) := by
  set G : ℝ⟦X⟧ := PowerSeries.mk fun j => f p q i (j + 1) with hG
  have hL : ∑ k ∈ range (l + 1), (-1 : ℝ) ^ k * ((p + q + i + 2).choose k : ℝ) * f p q i (l - k + 1) =
      coeff l ((1 - X : ℝ⟦X⟧) ^ (p + q + i + 2) * G) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a ((1 - X : ℝ⟦X⟧) ^ (p + q + i + 2)) * coeff b G)]
    simp only [oneSubPow, hG, coeff_mk]
  have hX : (1 - X : ℝ⟦X⟧) ^ (p + q + i + 2) * PowerSeries.mk (f p q i) = (1 - X) * PowerSeries.mk (hq p q i) := by
    rw [← FQ]; ring
  have hc := congrArg (coeff (l + 1)) hX
  rw [eq_X_mul_shift_add_const (PowerSeries.mk (f p q i))] at hc
  simp only [coeff_mk] at hc
  rw [← hG, mul_add, map_add, mul_left_comm, coeff_succ_X_mul, coeff_mul_C, oneSubPow,
    sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk] at hc
  have h0 : constantCoeff (PowerSeries.mk (f p q i)) = (p : ℝ) ^ i := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [f]
  rw [h0] at hc
  rw [hL]; linear_combination hc


lemma inner_bound (p q i l : ℕ) :
    |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ)| ≤
      (hq p q i (l + 1) + hq p q i l + (p : ℝ) ^ i * ((p + q + i + 2).choose (l + 1) : ℝ)) /
        ((p + q + i + 1).factorial : ℝ) := by
  have e : ∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ) =
      -(∑ k ∈ range (l + 1), (-1 : ℝ) ^ k * ((p + q + i + 2).choose k : ℝ) * f p q i (l - k + 1)) /
        ((p + q + i + 1).factorial : ℝ) := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [f]
    rw [show p + q + (l - k + 1) = p + q + (l - k) + 1 by ring,
      show p + (l - k + 1) = p + 1 + (l - k) by ring]
    ring
  have hF : (0 : ℝ) < ((p + q + i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [e, inner_eq, abs_div, abs_of_pos hF]
  refine div_le_div_of_nonneg_right ?_ hF.le
  have h1 := hq_nonneg p q i (l + 1)
  have h2 := hq_nonneg p q i l
  have h3 : (0 : ℝ) ≤ (p : ℝ) ^ i * ((p + q + i + 2).choose (l + 1) : ℝ) := by positivity
  rcases neg_one_pow_eq_or ℝ (l + 1) with h | h <;> rw [h] <;>
    rw [abs_le] <;> constructor <;> nlinarith

lemma total_bound (p q i : ℕ) :
    ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ)| ≤
      (2 * ((p + q + i).factorial : ℝ) + (p : ℝ) ^ i * 2 ^ (p + q + i + 2)) /
        ((p + q + i + 1).factorial : ℝ) := by
  refine (sum_le_sum fun l _ => inner_bound p q i l).trans ?_
  rw [← sum_div]
  have hF : (0 : ℝ) < ((p + q + i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine div_le_div_of_nonneg_right ?_ hF.le
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hS := hq_sum_le p q i
  have hsub : ∑ m ∈ range (i + 1), hq p q i m ≤ ∑ m ∈ range (p + q + i + 2), hq p q i m :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun m _ _ => hq_nonneg p q i m)
  have hA : ∑ l ∈ range i, hq p q i (l + 1) ≤ ∑ m ∈ range (i + 1), hq p q i m := by
    rw [sum_range_succ' (fun m => hq p q i m)]; linarith [hq_nonneg p q i 0]
  have hB : ∑ l ∈ range i, hq p q i l ≤ ∑ m ∈ range (i + 1), hq p q i m := by
    rw [sum_range_succ]; linarith [hq_nonneg p q i i]
  have hC : ∑ l ∈ range i, ((p + q + i + 2).choose (l + 1) : ℝ) ≤ 2 ^ (p + q + i + 2) := by
    have h2 : ∑ m ∈ range (p + q + i + 2 + 1), ((p + q + i + 2).choose m : ℝ) = 2 ^ (p + q + i + 2) := by
      exact_mod_cast Nat.sum_range_choose (p + q + i + 2)
    have h4 : ∑ m ∈ range (i + 1), ((p + q + i + 2).choose m : ℝ) ≤
        ∑ m ∈ range (p + q + i + 2 + 1), ((p + q + i + 2).choose m : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun m _ _ => by positivity)
    rw [sum_range_succ'] at h4
    have : (0 : ℝ) ≤ ((p + q + i + 2).choose 0 : ℝ) := by positivity
    linarith
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ i := by positivity
  nlinarith

theorem result : ∀ p q : ℕ,
    Filter.Tendsto
      (fun i : ℕ => ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ)|)
      Filter.atTop (nhds 0) := by
  intro p q
  have hlim : Filter.Tendsto (fun i : ℕ => 2 * (1 / ((i : ℝ) + 1)) +
      2 ^ (p + q + 2) * ((2 * p : ℝ) ^ i / (i.factorial : ℝ))) Filter.atTop (nhds 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).add
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * p : ℝ)).const_mul (2 ^ (p + q + 2)))
    simpa using this
  refine squeeze_zero (fun i => sum_nonneg fun l _ => abs_nonneg _) (fun i => ?_) hlim
  refine (total_bound p q i).trans ?_
  have hF : (0 : ℝ) < ((p + q + i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfs : ((p + q + i + 1).factorial : ℝ) = ((p + q + i : ℕ) + 1 : ℝ) * ((p + q + i).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hi : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hile : (i.factorial : ℝ) ≤ ((p + q + i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [hfs, mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  · have e : (p : ℝ) ^ i * 2 ^ (p + q + i + 2) = 2 ^ (p + q + 2) * (2 * p : ℝ) ^ i := by
      rw [mul_pow, show p + q + i + 2 = (p + q + 2) + i by ring, pow_add]; ring
    rw [e, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hi hile

end MO297608

theorem OMA.solution : type_of% @OMA.S_mo_297608.main := MO297608.result
