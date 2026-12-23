import OMAStatements.S_mo_261818
open Filter Real
open scoped goldenRatio
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := fun x hx => by
  let a n := (1 + 1 / ·)^[n + 1] x
  have g : 1 < φ := one_lt_goldenRatio
  have hb : ∀ n, 1 ≤ a n ∧ |a n - φ| ≤ φ⁻¹ ^ n * |a 0 - φ| :=
    Nat.rec ⟨by simp [a]; positivity, by simp⟩ fun n ⟨h1, h2⟩ => by
      have ha : a (n + 1) = 1 + 1 / a n := Function.iterate_succ_apply' _ _ _
      have p : φ ≤ a n * φ := by nlinarith
      refine ⟨by rw [ha]; simp; positivity, ?_⟩
      rw [show a (n + 1) - φ = -(a n - φ) / (a n * φ) by
        rw [ha, eq_div_iff (by linarith)]
        nlinarith [one_div_mul_cancel (by linarith : a n ≠ 0), goldenRatio_sq],
        abs_div, abs_neg, abs_of_pos (by linarith : 0 < a n * φ), div_eq_inv_mul, pow_succ', mul_assoc]
      gcongr
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hb n).2)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ g)).mul_const _)
