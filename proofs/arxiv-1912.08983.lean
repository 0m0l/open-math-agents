import OMAStatements.S_arxiv_1912_08983

open OMA.S_arxiv_1912_08983

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08983.main := by
  intro p q N α κ d hq hN hp ha hk hd
  have hp1 : 0 < p - 1 := by linarith
  have hα : α < 1 := by
    rw [ha, div_lt_iff₀ hp1]
    linarith
  have hd' : d - 1 = α * (q - 1) := by
    rw [hd, ha]
    ring
  have hv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ => s ^ (1 - α) / (1 - α)) (r ^ (-α)) r := by
    intro r hr
    have H := (Real.hasDerivAt_rpow_const (x := r) (p := 1 - α)
      (Or.inl hr.ne')).div_const (1 - α)
    have hn : 1 - α ≠ 0 := by linarith
    rw [show 1 - α - 1 = -α by ring, mul_comm (1 - α), mul_div_cancel_right₀ _ hn] at H
    exact H
  refine ⟨hv, ?_, ?_⟩
  · rw [show -α * q + d - 1 = -α by linarith only [hd']]
    linarith
  · intro R hR φ hφ h0 hRφ
    calc
      _ = ∫ r in (0 : ℝ)..R, κ * deriv φ r := by
        apply intervalIntegral.integral_congr_Ioo_of_le hR.le
        intro r hr
        have hr' := hr.1
        dsimp
        rw [(hv r hr').deriv, abs_of_pos (Real.rpow_pos_of_pos hr' _),
          ← Real.rpow_mul hr'.le]
        calc
          _ = κ * deriv φ r *
              (r ^ (-α * (q - 2)) * r ^ (-α) * r ^ (d - 1)) := by ring
          _ = κ * deriv φ r := by
            rw [← Real.rpow_add hr', ← Real.rpow_add hr']
            have he : -α * (q - 2) + -α + (d - 1) = 0 := by
              rw [hd']
              ring
            rw [he, Real.rpow_zero, mul_one]
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ => (hφ.differentiable (by norm_num)).differentiableAt)
            (hφ.continuous_deriv_one.intervalIntegrable 0 R),
          hRφ, h0, sub_self, mul_zero]
