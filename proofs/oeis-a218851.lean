import OMAStatements.S_oeis_a218851

-- Problem: A218851: a(n) = 2*floor((n + sin(n)/(2*sin(1/2))) * log(n)) + 1.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a218851.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A218851

open Real

lemma real_gap (x : ℝ) (h1 : exp (3 / (2 * (1 - cos (1 / 2)))) ≤ x)
    (h2 : 1 / (2 * sin (1 / 2)) ≤ x) :
    (x + sin x / (2 * sin (1 / 2))) * log x + 3 ≤
      (x + 2 + sin (x + 2) / (2 * sin (1 / 2))) * log (x + 2) := by
  have hs : 0 < sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hC0 : 0 < cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hC1 : cos (1 / 2) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0 : ℝ))
      (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ π / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using this
  have hsin1 : sin 1 = 2 * sin (1 / 2) * cos (1 / 2) := by
    have := Real.sin_two_mul (1 / 2 : ℝ)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
    exact this
  have hc : 0 < 2 * (1 - cos (1 / 2)) := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) h1
  have hL : 3 / (2 * (1 - cos (1 / 2))) ≤ log x := (Real.le_log_iff_exp_le hx0).mpr h1
  have hL0 : 0 < log x := lt_of_lt_of_le (by positivity) hL
  have hL2 : log x ≤ log (x + 2) := Real.log_le_log hx0 (by linarith)
  have hdiff : sin (x + 2) - sin x = 2 * sin 1 * cos (x + 1) := by
    rw [Real.sin_sub_sin, show (x + 2 - x) / 2 = 1 by ring, show (x + 2 + x) / 2 = x + 1 by ring]
  have hsx : sin (x + 2) = sin x + 2 * (2 * sin (1 / 2) * cos (1 / 2)) * cos (x + 1) := by
    rw [← hsin1]; linarith
  have hG : (x + 2 + sin (x + 2) / (2 * sin (1 / 2))) - (x + sin x / (2 * sin (1 / 2)))
      = 2 + 2 * cos (1 / 2) * cos (x + 1) := by
    rw [hsx]; field_simp; ring
  have hcos : -1 ≤ cos (x + 1) := Real.neg_one_le_cos _
  have hGc : (x + sin x / (2 * sin (1 / 2))) + 2 * (1 - cos (1 / 2)) ≤
      (x + 2 + sin (x + 2) / (2 * sin (1 / 2))) := by nlinarith
  have hG0 : 0 ≤ x + sin x / (2 * sin (1 / 2)) := by
    have h3 : (-1) / (2 * sin (1 / 2)) ≤ sin x / (2 * sin (1 / 2)) :=
      div_le_div_of_nonneg_right (Real.neg_one_le_sin x) (by positivity)
    have h4 : (-1) / (2 * sin (1 / 2)) = -(1 / (2 * sin (1 / 2))) := by ring
    linarith
  have hcL : 3 ≤ 2 * (1 - cos (1 / 2)) * log x := by
    rw [div_le_iff₀ hc] at hL; linarith
  have hg2 : 0 ≤ x + 2 + sin (x + 2) / (2 * sin (1 / 2)) := by linarith
  have m1 := mul_le_mul_of_nonneg_left hL2 hg2
  have m2 := mul_le_mul_of_nonneg_right hGc hL0.le
  nlinarith

lemma gap (n : ℕ) (h1 : exp (3 / (2 * (1 - cos (1 / 2)))) ≤ n)
    (h2 : 1 / (2 * sin (1 / 2)) ≤ n) :
    OMA.S_oeis_a218851.sequence (n + 2) ≠ OMA.S_oeis_a218851.sequence n + 4 := by
  intro heq
  unfold OMA.S_oeis_a218851.sequence at heq
  have heqR := congrArg (fun z : ℤ => (z : ℝ)) heq
  push_cast at heqR
  have f1 := Int.lt_floor_add_one
    (((n : ℝ) + 2 + sin ((n : ℝ) + 2) / (2 * sin (1 / 2))) * log ((n : ℝ) + 2))
  have f2 := Int.floor_le (((n : ℝ) + sin (n : ℝ) / (2 * sin (1 / 2))) * log (n : ℝ))
  have f3 := real_gap (n : ℝ) h1 h2
  linarith

end A218851

open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  have hfin := h 2 ![1, 2] (by norm_num)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i; fin_cases i <;> simp)
  apply hfin
  apply Set.Finite.subset (Set.finite_lt_nat
    (⌈exp (3 / (2 * (1 - cos (1 / 2))))⌉₊ + ⌈1 / (2 * sin (1 / 2))⌉₊ + 1))
  rintro n ⟨-, hn⟩
  have h2 : OMA.S_oeis_a218851.sequence (n + 2) = OMA.S_oeis_a218851.sequence n + 4 := hn 1
  by_contra hlt
  simp only [Set.mem_setOf_eq, not_lt] at hlt
  refine A218851.gap n ?_ ?_ h2
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
