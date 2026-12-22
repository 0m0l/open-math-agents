import OMAStatements.S_mo_414249
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_414249.main := by
  intro f K hK ε hε
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  set g : ℝ → ℝ := fun u => f (Real.log u / 2) * Real.exp ((Real.log u / 2) ^ 2) with hg
  have hpos : ∀ u ∈ Set.Icc (Real.exp (-2 * M)) (Real.exp (2 * M)), u ≠ 0 :=
    fun u hu => (lt_of_lt_of_le (Real.exp_pos _) hu.1).ne'
  have hlog : ContinuousOn (fun u => Real.log u / 2)
      (Set.Icc (Real.exp (-2 * M)) (Real.exp (2 * M))) :=
    (Real.continuousOn_log.mono (fun u hu => hpos u hu)).div_const 2
  have hgc : ContinuousOn g (Set.Icc (Real.exp (-2 * M)) (Real.exp (2 * M))) :=
    (f.continuous.comp_continuousOn hlog).mul
      (Real.continuous_exp.comp_continuousOn (hlog.pow 2))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn _ _ g hgc ε hε
  refine ⟨p.natDegree + 1, fun n => p.coeff n * Real.exp ((n : ℝ) ^ 2), ?_⟩
  intro x hx
  have hxM : |x| ≤ M := by
    have := hM hx
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  have hu : Real.exp (2 * x) ∈ Set.Icc (Real.exp (-2 * M)) (Real.exp (2 * M)) := by
    rw [abs_le] at hxM
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [hxM.1, hxM.2]
  have hsum : (∑ n ∈ Finset.range (p.natDegree + 1),
      p.coeff n * Real.exp ((n : ℝ) ^ 2) * OMA.S_mo_414249.gaussian (x - n)) =
      Real.exp (-(x ^ 2)) * p.eval (Real.exp (2 * x)) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold OMA.S_mo_414249.gaussian
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    rw [mul_comm (Real.exp (-(x ^ 2))), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfx : f x = Real.exp (-(x ^ 2)) * g (Real.exp (2 * x)) := by
    simp only [hg, Real.log_exp]
    rw [show 2 * x / 2 = x by ring, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
      ← Real.exp_add, show -(x ^ 2) + x ^ 2 = 0 by ring, Real.exp_zero, mul_one]
  rw [hsum, hfx, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc Real.exp (-(x ^ 2)) * |p.eval (Real.exp (2 * x)) - g (Real.exp (2 * x))|
      ≤ 1 * |p.eval (Real.exp (2 * x)) - g (Real.exp (2 * x))| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ < ε := by rw [one_mul]; exact hp _ hu
