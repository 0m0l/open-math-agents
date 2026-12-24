import OMAStatements.S_mo_331466
import Mathlib

open OMA.S_mo_331466

private theorem interval_one : Finset.Icc (1 : ℕ) 1 = {1} := by decide

private theorem r_one (x : ℝ) : R 1 x = ((x - 1) / (x * (x + 1))) ^ 2 := by
  norm_num [R, interval_one, Finset.prod_range_succ]

private theorem d_one (x : ℝ) (hx : 0 < x) :
    deriv (R 1) x = 2 * (x - 1) * (1 + 2*x - x^2) / (x * (x+1))^3 := by
  have h : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hq := (h.sub_const 1).div (h.mul (h.add_const 1))
    (show x * (x+1) ≠ 0 by positivity)
  have hp := hq.fun_pow 2
  have he : R 1 = (fun y : ℝ => ((y - 1) / (y * (y+1)))^2) := funext r_one
  change HasDerivAt (fun y : ℝ => ((y - 1) / (y * (y+1)))^2)
    ((2 : ℝ) * ((x-1)/(x*(x+1)))^1 *
      ((1*(x*(x+1)) - (x-1)*(1*(x+1)+x*1))/(x*(x+1))^2)) x at hp
  rw [he, hp.deriv]
  field_simp
  <;> ring

private noncomputable def b (t : ℕ) : ℝ :=
  let x : ℝ := (t : ℝ) + 1
  (2*x+1) * (x-1) * (x+2) / (x*(x+1))^4

private theorem b_one : B 1 = ∑' t : ℕ, b t := by
  unfold B b
  congr 1
  funext t
  norm_num [interval_one, Finset.prod_range_succ]
  <;> ring

private theorem b_nonneg (t : ℕ) : 0 ≤ b t := by
  unfold b
  dsimp
  simp only [add_sub_cancel_right]
  positivity

private theorem b_summable : Summable b := by
  have hs : Summable (fun t : ℕ => 1 / ((t : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun t : ℕ => 1 / (t : ℝ)^2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  refine Summable.of_nonneg_of_le b_nonneg (fun t => ?_) (hs.mul_left 9)
  unfold b
  dsimp
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem a_nonpos : A 1 ≤ 0 := by
  let f : ℕ → ℝ := fun t => deriv (R 1) ((t + 1 : ℕ) : ℝ)
  change (∑' t, f t) ≤ 0
  by_cases hs : Summable f
  · have ht : ∀ t : ℕ, f (t+4) ≤ 0 := by
      intro t
      have hx : (5 : ℝ) ≤ ((t + 4 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) t]
      unfold f
      rw [d_one _ (by linarith)]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      nlinarith [sq_nonneg (((t+4+1 : ℕ) : ℝ)-5)]
    have htail : (∑' t : ℕ, f (t+4)) ≤ 0 :=
      tsum_nonpos ht
    have hsum : (∑ t ∈ Finset.range 4, f t) ≤ 0 := by
      norm_num [Finset.sum_range_succ, f, d_one]
    rw [← hs.sum_add_tsum_nat_add 4]
    linarith
  · rw [tsum_eq_zero_of_not_summable hs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331466.main) := by
  intro h
  have hb : 0 < B 1 := by
    rw [b_one]
    apply b_summable.tsum_pos b_nonneg 1
    norm_num [b]
  have ha := a_nonpos
  rw [h 1 (by norm_num)] at ha
  linarith
