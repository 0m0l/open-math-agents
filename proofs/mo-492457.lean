import OMAStatements.S_mo_492457
namespace OMA.P_mo_492457
open OMA.S_mo_492457

theorem proj_sqrt_two_ne : projection (Real.sqrt 2) ≠ 0 := by
  intro h
  have : Real.sqrt 2 ∈ rationalSubgroup := (QuotientAddGroup.eq_zero_iff _).1 h
  obtain ⟨q, hq⟩ := this
  exact irrational_sqrt_two ⟨q, hq⟩

theorem proj_rat (q : ℚ) : projection (q : ℝ) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨q, rfl⟩

end OMA.P_mo_492457

open OMA.S_mo_492457 OMA.P_mo_492457 in
/-- Constant family at 0 with endpoint characters [sqrt 2] distinct from it; a continuous projection to a Hausdorff space vanishes on dense Q, hence everywhere. -/
theorem OMA.solution : type_of% @OMA.S_mo_492457.main := by
  refine ⟨⟨projection (Real.sqrt 2), projection (Real.sqrt 2), 0, 0, fun _ => 0, 0, fun _ => 0,
    contDiffOn_const, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, tendsto_const_nhds,
    tendsto_const_nhds, fun h => proj_sqrt_two_ne h.symm, fun h => proj_sqrt_two_ne h.symm⟩, ?_⟩
  intro τ hc hT
  have hd : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  let _ := τ
  have := Continuous.ext_on (f := projection) (g := fun _ => (0 : Character)) hd hc continuous_const (by rintro _ ⟨q, rfl⟩; exact proj_rat q)
  exact proj_sqrt_two_ne (congrFun this _)
