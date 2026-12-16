import OMAStatements.S_mo_501090
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_501090 in
noncomputable def OMA.sol_iota_501090 : C(Sphere2, Complement) where
  toFun := fun x => ⟨((Circle.exp Real.pi, 1), x), by
    intro h
    have h1 := congrArg Prod.fst h
    exact Circle.exp_pi_ne_one h1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_id

open OMA.S_mo_501090 in
def OMA.sol_r_501090 : C(Complement, Sphere2) where
  toFun := fun p => p.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val

open OMA.S_mo_501090 in
noncomputable def OMA.sol_H_501090 :
    ContinuousMap.Homotopy genSphere
      (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ OMA.sol_iota_501090) where
  toFun := fun p => ((Circle.exp (Real.pi * (p.1 : ℝ)), 1), p.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ continuous_const) continuous_snd
    exact Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  map_zero_left := by
    intro x
    simp [genSphere, Circle.exp_zero]
  map_one_left := by
    intro x
    simp [OMA.sol_iota_501090]

open OMA.S_mo_501090 in
theorem OMA.sol_ri_501090 :
    OMA.sol_r_501090.comp OMA.sol_iota_501090 = ContinuousMap.id Sphere2 := by
  ext x
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  refine ⟨OMA.sol_iota_501090, OMA.sol_r_501090, OMA.sol_ri_501090,
    ContinuousMap.Homotopic.symm ⟨OMA.sol_H_501090⟩, ?_, ?_⟩
  · intro Y _ g₁ g₂ hg
    have := (ContinuousMap.Homotopic.refl OMA.sol_r_501090).comp hg
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, OMA.sol_ri_501090,
      ContinuousMap.id_comp, ContinuousMap.id_comp] at this
    exact this
  · intro x₀ hx
    have := (ContinuousMap.Homotopic.refl OMA.sol_r_501090).comp hx
    rw [OMA.sol_ri_501090, ContinuousMap.comp_const] at this
    exact this
