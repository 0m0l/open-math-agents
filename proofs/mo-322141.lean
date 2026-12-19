import OMAStatements.S_mo_322141
import Mathlib

open OMA.S_mo_322141 in
theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M
  dsimp only
  have hN : normSquare n = fun x => ‖x‖ ^ 2 := rfl
  have hS : {x : Space n | normSquare n x = 1} = Metric.sphere 0 1 := by
    ext x
    simp only [hN, Set.mem_setOf_eq, mem_sphere_zero_iff_norm]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero
  have hqc : ContDiff ℝ 1 (quartic n m M) := by
    unfold quartic
    fun_prop
  set e : Space n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨?_, ?_⟩
  · intro hconv
    have h1 : e ∈ {x : Space n | normSquare n x = 1} := by simp [hN, he]
    have h2 : -e ∈ {x : Space n | normSquare n x = 1} := by simp [hN, he]
    have h3 := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h4 : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • -e = 0 := by rw [smul_neg]; abel
    rw [h4] at h3
    simp [hN] at h3
  · rw [hS]
    have hne : (Metric.sphere (0 : Space n) 1).Nonempty := ⟨e, by simp [he]⟩
    obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : Space n) 1).exists_isMaxOn hne
      hqc.continuous.continuousOn
    have hxn : ‖x‖ = 1 := by simpa using hx
    refine ⟨x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    · have hextr : IsLocalExtrOn (quartic n m M) {y | normSquare n y = normSquare n x} x := by
        have : {y | normSquare n y = normSquare n x} = Metric.sphere (0 : Space n) 1 := by
          rw [← hS]; simp only [hN, hxn, one_pow]
        rw [this]
        exact Or.inr hmax.localize
      have hq' := hqc.contDiffAt.hasStrictFDerivAt (x := x) one_ne_zero
      have hN' : HasStrictFDerivAt (normSquare n) (2 • innerSL ℝ x) x := by
        rw [hN]; exact hasStrictFDerivAt_norm_sq x
      obtain ⟨a, b, hab, h⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d hN' hq'
      have hfN : fderiv ℝ (normSquare n) x = 2 • innerSL ℝ x := hN'.hasFDerivAt.fderiv
      have hb : b ≠ 0 := by
        rintro rfl
        have ha : a ≠ 0 := by
          intro ha; exact hab (by simp [ha])
        have := congrArg (fun L : StrongDual ℝ (Space n) => L x) h
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, zero_smul,
          add_zero, ContinuousLinearMap.zero_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_self_eq_norm_sq, hxn] at this
        norm_num at this
        exact ha this
      refine ⟨-a / b, ?_⟩
      rw [hfN]
      ext v
      have := congrArg (fun L : StrongDual ℝ (Space n) => L v) h
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply, smul_eq_mul] at this ⊢
      field_simp
      linarith
    · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
      exact hmax hy
