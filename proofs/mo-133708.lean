import OMAStatements.S_mo_133708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  set a : ℕ → ℝ := fun n => 1 / (n.factorial : ℝ) ^ s
  set r : ℝ := (1 / 2 : ℝ) ^ s
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 :=
    (Real.rpow_lt_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hs).trans_eq (by simp)
  have hgeom : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0.le hr1
  have htail : Summable fun n : ℕ => a (n + 1) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hgeom
    intro n
    induction n with
    | zero =>
      dsimp [a, r]; simp
    | succ n ih =>
      have hstep : a (n + 1 + 1) = a (n + 1) * (1 / (n + 1 + 1 : ℝ)) ^ s := by
        dsimp [a]
        have hfac : ((n + 1 + 1).factorial : ℝ) =
            (n + 1 + 1 : ℝ) * ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac, Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
          one_div_mul_one_div]
        congr 1; rw [mul_comm]
      have hratio : (1 / (n + 1 + 1 : ℝ)) ^ s ≤ r := by
        refine Real.rpow_le_rpow (by positivity) ?_ hs.le
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc
        a (n + 1 + 1) = a (n + 1) * (1 / (n + 1 + 1 : ℝ)) ^ s := hstep
        _ ≤ a (n + 1) * r := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ r ^ n * r := mul_le_mul_of_nonneg_right ih hr0.le
        _ = r ^ (n + 1) := (pow_succ _ _).symm
  exact (summable_nat_add_iff (f := a) 1).1 htail
