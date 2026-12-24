import OMAStatements.S_mo_172931
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hdim U hU hconn ω hω s hs hw p hp q hq
  refine hU.is_const_of_fderiv_eq_zero hconn hs ?_ hp hq
  intro a ha
  ext x
  change fderiv ℝ s a x = 0
  by_contra hx
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => ω a ![y, x]
      map_add' := fun y z => (ω a).map_vecCons_add ![x] y z
      map_smul' := fun c y => (ω a).map_vecCons_smul ![x] c y }
  let F := (fderiv ℝ s a).toLinearMap.prod L
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).2
    intro y hy
    have dy : fderiv ℝ s a y = 0 := congrArg Prod.fst hy
    have wy : ω a ![y, x] = 0 := congrArg Prod.snd hy
    have wxy : ω a ![x, y] = 0 := by
      have h := hw a ha x y x
      rw [wy, dy, mul_zero, zero_mul, add_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hx
    apply hω a ha y
    intro z
    have h := hw a ha x y z
    rw [dy, wxy, zero_mul, mul_zero, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
    Module.finrank_prod, Module.finrank_self] at h
  omega
