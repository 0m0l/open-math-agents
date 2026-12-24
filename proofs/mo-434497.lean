import OMAStatements.S_mo_434497
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set

noncomputable def x214w2_B {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R M : ℝ) (Bz : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hint : ∀ u v : V, IntervalIntegrable (fun z : ℝ => Bz z u v) volume (-R) R)
    (hbd : ∀ z ∈ Icc (-R) R, ∀ u v : V, |Bz z u v| ≤ M * ‖u‖ * ‖v‖) (hRR : -R ≤ R) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v => ∫ z in (-R)..R, Bz z u v)
      (fun u₁ u₂ v => by
        simp only [map_add, ContinuousLinearMap.add_apply]
        exact intervalIntegral.integral_add (hint u₁ v) (hint u₂ v))
      (fun c u v => by
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul c _)
      (fun u v₁ v₂ => by
        simp only [map_add]
        exact intervalIntegral.integral_add (hint u v₁) (hint u v₂))
      (fun c u v => by
        simp only [map_smul, smul_eq_mul]
        exact intervalIntegral.integral_const_mul c _))
    (M * |R - -R|)
    (fun u v => by
      simp only [LinearMap.mk₂_apply]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (C := M * ‖u‖ * ‖v‖) (f := fun z => Bz z u v) (by
          intro z hz
          rw [Real.norm_eq_abs]
          apply hbd z
          rw [uIoc_of_le hRR] at hz
          exact Ioc_subset_Icc_self hz)
      calc ‖∫ z in (-R)..R, Bz z u v‖ ≤ M * ‖u‖ * ‖v‖ * |R - -R| := this
        _ = M * |R - -R| * ‖u‖ * ‖v‖ := by ring)

theorem x214w2_B_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R M : ℝ) (Bz : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hint : ∀ u v : V, IntervalIntegrable (fun z : ℝ => Bz z u v) volume (-R) R)
    (hbd : ∀ z ∈ Icc (-R) R, ∀ u v : V, |Bz z u v| ≤ M * ‖u‖ * ‖v‖) (hRR : -R ≤ R) (u v : V) :
    x214w2_B R M Bz hint hbd hRR u v = ∫ z in (-R)..R, Bz z u v := rfl

theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro V _ _ _ R M α Bz hR hM hα hint hbd hcoer f
  have hRR : -R ≤ R := by linarith
  set B := x214w2_B R M Bz hint hbd hRR with hB
  have hc : IsCoercive B := by
    refine ⟨2 * R * α, by positivity, fun u => ?_⟩
    rw [hB, x214w2_B_apply]
    have := intervalIntegral.integral_mono_on hRR intervalIntegrable_const (hint u u)
      (fun z hz => hcoer z hz u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    calc 2 * R * α * ‖u‖ * ‖u‖ = (R - -R) * (α * ‖u‖ * ‖u‖) := by ring
      _ ≤ _ := this
  obtain ⟨C, hC, hCB⟩ := hc
  have hc' : IsCoercive B := ⟨C, hC, hCB⟩
  set w := (InnerProductSpace.toDual ℝ V).symm f
  refine ⟨hc'.continuousLinearEquivOfBilin.symm w, fun v => ?_, fun u hu => ?_⟩
  · have := hc'.continuousLinearEquivOfBilin_apply (hc'.continuousLinearEquivOfBilin.symm w) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    rw [← x214w2_B_apply R M Bz hint hbd hRR, ← hB, ← this]
    exact InnerProductSpace.toDual_symm_apply
  · set u₀ := hc'.continuousLinearEquivOfBilin.symm w
    have hu₀ : ∀ v, B u₀ v = f v := by
      intro v
      have := hc'.continuousLinearEquivOfBilin_apply u₀ v
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      rw [← this]
      exact InnerProductSpace.toDual_symm_apply
    have hu' : ∀ v, B u v = f v := fun v => by rw [hB, x214w2_B_apply]; exact hu v
    have hd : B (u - u₀) (u - u₀) = 0 := by
      rw [map_sub B u u₀, ContinuousLinearMap.sub_apply, hu', hu₀, sub_self]
    have h1 := hCB (u - u₀)
    rw [hd] at h1
    have h2 : ‖u - u₀‖ * ‖u - u₀‖ ≤ 0 := by
      by_contra hneg
      push Not at hneg
      have := mul_pos hC hneg
      linarith [mul_assoc C ‖u - u₀‖ ‖u - u₀‖]
    have h3 : ‖u - u₀‖ = 0 := by nlinarith [norm_nonneg (u - u₀)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
