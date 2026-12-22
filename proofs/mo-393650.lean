import OMAStatements.S_mo_393650

-- Problem: the plane and the disk (MathOverflow 393650)
-- Upstream: formal-conjectures statements/mo-393650.lean (declaration OMA.S_mo_393650.main)
-- Credit: @yhay81
-- Liouville for the first part; h z = z / √(1 + ‖z‖²), k w = w / √(1 - ‖w‖²) for the second.

namespace OMA.P393650

noncomputable def h (z : ℂ) : ℂ := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z

noncomputable def k (w : ℂ) : ℂ := (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ • w

theorem s_pos (z : ℂ) : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem norm_h (z : ℂ) : ‖h z‖ = (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * ‖z‖ := by
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (s_pos z))]

theorem h_mem (z : ℂ) : h z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_h, inv_mul_lt_iff₀ (s_pos z), mul_one]
  rw [Real.lt_sqrt (norm_nonneg z)]
  linarith

theorem k_h (z : ℂ) : k (h z) = z := by
  have hs := s_pos z
  have hs2 : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have e : 1 - ‖h z‖ ^ 2 = ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) ^ 2 := by
    rw [norm_h]
    field_simp
    rw [hs2]
    ring
  rw [k, e, Real.sqrt_sq (inv_nonneg.mpr hs.le), inv_inv, h, smul_smul,
    mul_inv_cancel₀ hs.ne', one_smul]

theorem h_k (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : h (k w) = w := by
  rw [mem_ball_zero_iff] at hw
  have hb : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have ht := Real.sqrt_pos.mpr hb
  have ht2 : Real.sqrt (1 - ‖w‖ ^ 2) ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt hb.le
  have nk : ‖k w‖ = (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * ‖w‖ := by
    rw [k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have e : 1 + ‖k w‖ ^ 2 = ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) ^ 2 := by
    rw [nk]
    field_simp
    rw [ht2]
    ring
  rw [h, e, Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_inv, k, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]

theorem h_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => 1 + ‖z‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2) :=
    h1.sqrt fun z => by positivity
  exact (h2.inv fun z => (s_pos z).ne').smul contDiff_id

theorem k_smooth : ContDiffOn ℝ (⊤ : ℕ∞) k (Metric.ball 0 1) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ => 1 - ‖w‖ ^ 2) (Metric.ball 0 1) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < 1 - ‖w‖ ^ 2 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    nlinarith [norm_nonneg w]
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ => Real.sqrt (1 - ‖w‖ ^ 2)) (Metric.ball 0 1) :=
    h1.sqrt fun w hw => (pos w hw).ne'
  exact (h2.inv fun w hw => (Real.sqrt_pos.mpr (pos w hw)).ne').smul contDiffOn_id

end OMA.P393650

open OMA.P393650 in
theorem OMA.solution : type_of% @OMA.S_mo_393650.main := by
  refine ⟨fun f hf hball z w => ?_, h, k, h_smooth, k_smooth, h_mem, k_h, h_k⟩
  refine hf.apply_eq_apply_of_bounded ?_ z w
  refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact hball x
