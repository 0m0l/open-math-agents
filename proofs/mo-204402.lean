import OMAStatements.S_mo_204402

open OMA.S_mo_204402
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_204402.main := by
  rintro M _ _ _ _ _ g p m hm ⟨T, hT, h⟩
  let f : Test M := ⟨fun _ => 1, contMDiff_const⟩
  let df : Test M := ⟨fun _ => 0, contMDiff_const⟩
  have hd : (df : M → ℝ) = laplace g f := by
    funext x
    simp [df, f, laplace, Function.comp_def, fderiv_const_apply]
  have hzero : T df = 0 := hT
  have he := h f df hd
  change T df = 4 * Real.pi * m * 1 at he
  rw [hzero, mul_one] at he
  exact hm (by rcases mul_eq_zero.mp he.symm with hz | hz
               · exact False.elim ((mul_ne_zero (by norm_num) Real.pi_ne_zero) hz)
               · exact hz)
