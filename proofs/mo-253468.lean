import OMAStatements.S_mo_253468
import Mathlib

open OMA.S_mo_253468

/-!
False without a bound on the subgradients. Take `f x = x ^ 4` (convex, unique minimizer `0`),
steps `γ n = 1 / (n + 1)` (positive, decreasing, harmonic sum diverges, squares summable), start
`x 0 = 2` and the subgradient `4 x ^ 3`, so `x (n + 1) = x n (1 - 4 γ n x n ^ 2)`. By induction
`|x n| ≥ n + 2`: if `a = |x n| ≥ n + 2` then `4 γ n a ^ 2 ≥ 4 a`, so
`|x (n + 1)| ≥ a (4 a - 1) ≥ 7 a ≥ n + 3`. Hence the iterates do not converge to `0`.
-/

namespace OMA.S_mo_253468

noncomputable def it : ℕ → ℝ
  | 0 => 2
  | n + 1 => it n - 1 / ((n : ℝ) + 1) * (4 * it n ^ 3)

lemma it_big (n : ℕ) : (n : ℝ) + 2 ≤ |it n| := by
  induction n with
  | zero => norm_num [it]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set a := it n with ha
    have hrec : it (n + 1) = a * (1 - 4 * a ^ 2 / ((n : ℝ) + 1)) := by
      simp only [it, ← ha]
      field_simp
    rw [hrec, abs_mul]
    have ha2 : (n : ℝ) + 2 ≤ |a| := ih
    have hq : 4 * |a| ≤ 4 * a ^ 2 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn, ← sq_abs]
      nlinarith [abs_nonneg a]
    have h1 : 4 * a ^ 2 / ((n : ℝ) + 1) - 1 ≤ |1 - 4 * a ^ 2 / ((n : ℝ) + 1)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    push_cast
    nlinarith [abs_nonneg a]

end OMA.S_mo_253468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253468.main) := by
  intro h
  have hconv := h (fun x => x ^ 4) (fun n => 1 / ((n : ℝ) + 1)) it 0
    (Even.convexOn_pow (by decide)) (fun y => by simpa using Even.pow_nonneg (show Even 4 by decide) y)
    (fun y hy => by simpa using hy) (fun n => by positivity)
    (fun a b hab => by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    Real.tendsto_sum_range_one_div_nat_succ_atTop
    (by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine this.congr fun n => ?_
      push_cast
      rw [one_div_pow])
    (fun n => ⟨4 * it n ^ 3, fun y => by
      nlinarith [sq_nonneg (y - it n), sq_nonneg (y + it n), sq_nonneg y, sq_nonneg (it n),
        mul_nonneg (sq_nonneg (y - it n)) (add_nonneg (sq_nonneg (y + it n)) (sq_nonneg (it n)))],
      rfl⟩)
  have hev := (hconv.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have h1 := hN N le_rfl
  have h2 := it_big N
  have : (0 : ℝ) ≤ N := by positivity
  linarith
