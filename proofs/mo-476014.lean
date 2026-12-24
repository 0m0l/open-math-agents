import OMAStatements.S_mo_476014
open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476014.main) := fun h => by
  have hc : ConvexOn ℝ (Set.Ioi 0) fun x => 1 + x + √x :=
    h (1 / 2) (fun x => 1 + x + √x) (fun x => 1 + x) 1 2 (by norm_num) (by norm_num)
      (fun _ _ => by positivity)
      (fun x hx y hy u hu0 hu1 => by
        rw [← sqrt_eq_rpow u, ← sqrt_eq_rpow (1 - u)]
        have := le_sqrt_self_iff.2 hu1.le
        have : 1 - u ≤ √(1 - u) := le_sqrt_self_iff.2 (by linarith)
        have : √(u * x + (1 - u) * y) ≤ √u * √x + √(1 - u) * √y := by
          rw [← sqrt_mul hu0.le, ← sqrt_mul (sub_nonneg.2 hu1.le), sqrt_le_iff]
          exact ⟨by positivity, by nlinarith [sq_sqrt (mul_nonneg hu0.le hx.le), sq_sqrt (mul_nonneg (sub_nonneg.2 hu1.le) hy.le), mul_nonneg (sqrt_nonneg (u * x)) (sqrt_nonneg ((1 - u) * y))]⟩
        nlinarith)
      (fun _ hx => by linarith)
      ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ hab => by dsimp; nlinarith⟩
      (by norm_num) (by norm_num) (fun x hx => ⟨by nlinarith [sqrt_nonneg x], by nlinarith [sq_sqrt hx.le]⟩)
  have hi := hc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (9 : ℝ) ∈ Set.Ioi 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; simp] at hi
  linarith [lt_sqrt_of_sq_lt (show (2 : ℝ) ^ 2 < 5 by norm_num)]
