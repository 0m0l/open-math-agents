import OMAStatements.S_mo_381048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hJ hTS
  have hinj : (S : Y →ₗ[ℝ] StrongDual ℝ X).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro f
    have h1 : T (T.symm f) y = 0 := by
      rw [hTS]
      have := congrArg (fun g : StrongDual ℝ X => g (T.symm f)) hy
      simpa using this
    simpa using h1
  have hsurj : (S : Y →ₗ[ℝ] StrongDual ℝ X).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro φ
    obtain ⟨y, hy⟩ := hJ (φ.comp T.symm.toContinuousLinearMap)
    refine ⟨y, ?_⟩
    ext x
    change S y x = φ x
    rw [← hTS]
    have := congrArg (fun g : StrongDual ℝ (StrongDual ℝ Y) => g (T x)) hy
    simpa using this
  exact ⟨ContinuousLinearEquiv.ofBijective S hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective S hinj hsurj⟩
