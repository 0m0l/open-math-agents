import OMAStatements.S_mo_404110
import Mathlib

theorem liou_404110 (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Continuous G)
    (h : ∀ z : ℂ, z ≠ 0 → F z = G z⁻¹) : ∀ z, F z = F 0 := by
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hG.continuousOn
  have hb : Bornology.IsBounded (Set.range F) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max C1 C2, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hC1 z (by simpa using hz)).trans (le_max_left _ _)
    · have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
      rw [h z hz0]
      refine (hC2 z⁻¹ ?_).trans (le_max_right _ _)
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
      push Not at hz
      exact inv_le_one_of_one_le₀ hz.le
  intro z
  exact hF.apply_eq_apply_of_bounded hb z 0

theorem OMA.solution : type_of% @OMA.S_mo_404110.main := by
  rintro ⟨a, b, f, g, ha, hb, hf, hg, h⟩
  have e1 : ∀ z : ℂ, z ≠ 0 → (fun z => -z * a z) z = b z⁻¹ := by
    intro z hz
    have h1 := (h z hz).1
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
    have : b z⁻¹ = b z⁻¹ * (z ^ 3)⁻¹ * z ^ 3 := by field_simp
    rw [this, h1]; field_simp
  have L1 := liou_404110 (fun z => -z * a z) b (by fun_prop) hb.continuous e1
  have ha0 : ∀ z : ℂ, z ≠ 0 → a z = 0 := by
    intro z hz
    have := L1 z
    simp only [neg_zero, zero_mul, neg_mul, neg_eq_zero, mul_eq_zero] at this
    rcases this with h' | h'
    · exact absurd h' hz
    · exact h'
  have e2 : ∀ z : ℂ, z ≠ 0 → (fun z => z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2) z = g z⁻¹ := by
    intro z hz
    have h2 := (h z hz).2
    have hz6 : z ^ 6 ≠ 0 := pow_ne_zero 6 hz
    have : g z⁻¹ = z ^ 6 * ((z ^ 6)⁻¹ * g z⁻¹) := by field_simp
    rw [this, h2]; field_simp
  have L2 := liou_404110 (fun z => z ^ 3 * f z - 3 * z ^ 2 * a z + z ^ 2) g (by fun_prop)
    hg.continuous e2
  have hzf : ∀ z : ℂ, z ∈ ({0}ᶜ : Set ℂ) → (fun z => z * f z) z = (fun _ => (-1 : ℂ)) z := by
    intro z hz
    have hz0 : z ≠ 0 := hz
    have := L2 z
    simp only [ha0 z hz0] at this
    simp only
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have : z ^ 2 * (z * f z + 1) = 0 := by
      have t := this; simp at t; linear_combination t
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hz2
    · linear_combination h'
  have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (continuous_id.mul hf.continuous) continuous_const hzf
  have h0 := congrFun this 0
  simp at h0
