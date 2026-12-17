import OMAStatements.S_mo_331466
import Mathlib

namespace OMA.Aux331466

open OMA.S_mo_331466

theorem R1_eq : R 1 = fun t : ℝ => ((t - 1) / (t * (t + 1))) ^ 2 := by
  funext t
  simp [R, Finset.prod_range_succ]

theorem hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => ((t - 1) / (t * (t + 1))) ^ 2)
      (2 * (x - 1) * (-(x ^ 2) + 2 * x + 1) / (x * (x + 1)) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => t * (t + 1)) (1 * (x + 1) + x * 1) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 1)
  have hne : x * (x + 1) ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := by positivity
  have h3 := (h1.fun_div h2 hne).fun_pow 2
  have hval : (2 * (x - 1) * (-(x ^ 2) + 2 * x + 1) / (x * (x + 1)) ^ 3) =
      ((2 : ℕ) : ℝ) * ((x - 1) / (x * (x + 1))) ^ (2 - 1) *
        ((1 * (x * (x + 1)) - (x - 1) * (1 * (x + 1) + x * 1)) / (x * (x + 1)) ^ 2) := by
    norm_num
    field_simp
    ring
  rw [hval]
  exact h3

theorem derivR1 (m : ℕ) :
    deriv (R 1) ((m + 1 : ℕ) : ℝ) =
      2 * ((m : ℝ) + 1 - 1) * (-(((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) + 1) /
        (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) ^ 3 := by
  rw [R1_eq]
  have h := (hasDeriv ((m : ℝ) + 1) (by positivity)).deriv
  push_cast
  exact h

theorem tsum_le_zero_aux (g : ℕ → ℝ) (h0 : g 0 + g 1 + g 2 + g 3 ≤ 0)
    (hrest : ∀ i, g (i + 4) ≤ 0) : ∑' t, g t ≤ 0 := by
  by_cases hs : Summable g
  · rw [← hs.sum_add_tsum_nat_add 4]
    have h1 : ∑' i, g (i + 4) ≤ 0 := tsum_nonpos hrest
    have h2 : ∑ i ∈ Finset.range 4, g i = g 0 + g 1 + g 2 + g 3 := by
      simp [Finset.sum_range_succ]
    linarith
  · rw [tsum_eq_zero_of_not_summable hs]

theorem A1_nonpos : A 1 ≤ 0 := by
  unfold A
  apply tsum_le_zero_aux
  · simp only [derivR1]
    norm_num
  · intro i
    simp only [derivR1]
    push_cast
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [hi, mul_nonneg hi hi, mul_nonneg (mul_nonneg hi hi) hi]
    · positivity

theorem B1_eq : B 1 = ∑' t : ℕ, ((2 * (t : ℝ) + 3) * (t : ℝ) * ((t : ℝ) + 3)) /
    ((((t : ℝ) + 1) * ((t : ℝ) + 2)) ^ 4) := by
  unfold B
  congr 1
  funext t
  simp [Finset.prod_range_succ]
  ring

theorem bound (t : ℕ) : ((2 * (t : ℝ) + 3) * (t : ℝ) * ((t : ℝ) + 3)) /
    ((((t : ℝ) + 1) * ((t : ℝ) + 2)) ^ 4) ≤ 9 / ((t : ℝ) + 1) ^ 2 := by
  have hy : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hy, pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5,
    pow_nonneg hy 6, pow_nonneg hy 7, pow_nonneg hy 8]

theorem summable9 : Summable (fun t : ℕ => 9 / ((t : ℝ) + 1) ^ 2) := by
  have h := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left 9
  refine h.congr (fun t => ?_)
  push_cast
  ring

theorem B1_pos : 0 < B 1 := by
  rw [B1_eq]
  have hs : Summable (fun t : ℕ => ((2 * (t : ℝ) + 3) * (t : ℝ) * ((t : ℝ) + 3)) /
      ((((t : ℝ) + 1) * ((t : ℝ) + 2)) ^ 4)) :=
    Summable.of_nonneg_of_le (fun t => by positivity) bound summable9
  exact hs.tsum_pos (fun t => by positivity) 1 (by norm_num)

end OMA.Aux331466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331466.main) := by
  intro h
  have h1 := h 1 one_pos
  have h2 := OMA.Aux331466.A1_nonpos
  have h3 := OMA.Aux331466.B1_pos
  linarith
